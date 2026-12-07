module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Carley, "Closed-form evaluation of
   potential integrals in the Boundary Element Method", arXiv:1902.05501,
   https://arxiv.org/abs/1902.05501. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.OrientedArea
public import PaperLib.Geometry.Polygon.SignedArea
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Mathlib.Geometry.Euclidean.Projection
public import Mathlib.Geometry.Euclidean.Volume.Triangle
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Planar Element Coordinate Transformation in `ℝ³`

Formalization of the 3D element-plane rigid transformation from Michael Carley's *Closed-form
evaluation of potential integrals in the Boundary Element Method* (`arXiv:1902.05501`):

* **Element-plane rigid transformation in `ℝ³`**: given any nondegenerate planar triangular element
  `T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3))` and any field point `x`, constructs an
  orientation-preserving affine isometry `elementPlaneIsometry T x` mapping the element plane onto
  `{q | q 2 = 0}`, the unit normal onto `+e₂`, the orthogonal projection of `x` onto `0`, and `x`
  onto `(0, 0, z)` with `z = ⟪x - T.points 0, elementNormal T⟫`, preserving Euclidean distances and
  triangular area (`volume.real`).

## Main declarations

* `cross3`, `embedXY`, `projXY`, `elementTangentU`, `elementNormal`, `elementTangentV`,
  `elementFrameBasis`, `fieldPlaneHeight`, `fieldPlaneProj`,
  `fieldPlaneProj_eq_starProjection`, `elementPlaneIsometry`,
  `det_elementPlaneIsometry_linear`, `elementPlaneIsometry_image_affineSpan`,
  `projectedTriangle2D`, `projectedTriangle2D_areaForm_pos`,
  `measureReal_convexHull_projectedTriangle2D_eq_volume`, `norm_sub_fieldPoint_eq_sqrt`.

## Source correspondence

* `Manuscript.tex` (`arXiv:1902.05501v1`), Section 3 (`sec:analysis`, `fig:analysis:basic`,
  lines 445–467) and Section 3.4 (`sec:analysis:summary`, lines 856–880).
-/

public section

open EuclideanGeometry MeasureTheory Module Set
open scoped Matrix Real RealInnerProductSpace

namespace Papers.arxiv_1902_05501

/-! ### Section 1: 3D Triangular Element Frame and Rigid Element-Plane Transformation -/

section ElementPlaneTransform

/-- Cross product on `EuclideanSpace ℝ (Fin 3)` lifted from `crossProduct`. -/
noncomputable def cross3 (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp u) (WithLp.ofLp v))

/-- Definitional unfolding of `cross3`. -/
theorem cross3_def (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v = WithLp.toLp 2 (crossProduct (WithLp.ofLp u) (WithLp.ofLp v)) := by rfl

/-- Coordinate evaluation of `cross3`. -/
@[simp, grind =]
theorem cross3_apply (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v =
      !₂[u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] := by
  ext i; fin_cases i <;> simp [cross3_def, cross_apply]

private lemma real_inner_fin3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = WithLp.ofLp u ⬝ᵥ WithLp.ofLp v := by
  rw [PiLp.inner_apply, Matrix.vec3_dotProduct, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma inner_cross3_left (u v : EuclideanSpace ℝ (Fin 3)) : ⟪u, cross3 u v⟫ = 0 := by
  rw [real_inner_fin3]; exact dot_self_cross (WithLp.ofLp u) (WithLp.ofLp v)

private lemma inner_cross3_right (u v : EuclideanSpace ℝ (Fin 3)) : ⟪v, cross3 u v⟫ = 0 := by
  rw [real_inner_fin3]; exact dot_cross_self (WithLp.ofLp u) (WithLp.ofLp v)

private lemma norm_cross3_sq (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖cross3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq u,
    ← real_inner_self_eq_norm_sq v, real_inner_fin3, real_inner_fin3, real_inner_fin3,
    real_inner_fin3]
  have hdc : WithLp.ofLp v ⬝ᵥ WithLp.ofLp u = WithLp.ofLp u ⬝ᵥ WithLp.ofLp v := dotProduct_comm _ _
  rw [cross3_def, WithLp.ofLp_toLp, cross_dot_cross, hdc]; ring

private lemma cross3_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 (c • u) v = c • cross3 u v := by
  ext i; fin_cases i <;> simp [cross3_apply] <;> ring

private lemma cross3_cross3_right (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (cross3 v w) = ⟪u, w⟫ • v - ⟪v, u⟫ • w := by
  ext i
  have h := congr_fun (cross_cross_eq_smul_sub_smul'
    (WithLp.ofLp u) (WithLp.ofLp v) (WithLp.ofLp w)) i
  rw [cross3_def, cross3_def, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
  simpa [real_inner_fin3] using h

private lemma cross3_ne_zero_of_linearIndependent {u v : EuclideanSpace ℝ (Fin 3)}
    (h : LinearIndependent ℝ ![u, v]) : cross3 u v ≠ 0 := by
  intro h0
  have h0' : crossProduct (WithLp.ofLp u) (WithLp.ofLp v) = 0 :=
    congrArg WithLp.ofLp h0
  have hli : LinearIndependent ℝ ![WithLp.ofLp u, WithLp.ofLp v] := by
    have hmap := h.map' (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap
      (LinearMap.ker_eq_bot.mpr (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).injective)
    convert hmap using 1
    ext i; fin_cases i <;> rfl
  exact (crossProduct_ne_zero_iff_linearIndependent.mpr hli) h0'

/-- Isometric embedding `p ↦ !₂[p 0, p 1, 0]` of `ℝ²` as the `z = 0` plane in `ℝ³`. -/
noncomputable def embedXY : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[p 0, p 1, 0]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
    simp

/-- Definitional unfolding of `embedXY`. -/
theorem embedXY_def (p : EuclideanSpace ℝ (Fin 2)) : embedXY p = !₂[p 0, p 1, 0] := by rfl

/-- Coordinate evaluation of `embedXY` at `0`. -/
@[simp, grind =] theorem embedXY_zero (p : EuclideanSpace ℝ (Fin 2)) : embedXY p 0 = p 0 := by rfl

/-- Coordinate evaluation of `embedXY` at `1`. -/
@[simp, grind =] theorem embedXY_one (p : EuclideanSpace ℝ (Fin 2)) : embedXY p 1 = p 1 := by rfl

/-- Coordinate evaluation of `embedXY` at `2`. -/
@[simp, grind =] theorem embedXY_two (p : EuclideanSpace ℝ (Fin 2)) : embedXY p 2 = 0 := by rfl

/-- Coordinate projection `q ↦ !₂[q 0, q 1]` from `ℝ³` onto `ℝ²`. -/
noncomputable def projXY : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun q := !₂[q 0, q 1]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp

/-- Definitional unfolding of `projXY`. -/
theorem projXY_def (q : EuclideanSpace ℝ (Fin 3)) : projXY q = !₂[q 0, q 1] := by rfl

/-- Coordinate evaluation of `projXY` at `0`. -/
@[simp, grind =] theorem projXY_zero (q : EuclideanSpace ℝ (Fin 3)) : projXY q 0 = q 0 := by rfl

/-- Coordinate evaluation of `projXY` at `1`. -/
@[simp, grind =] theorem projXY_one (q : EuclideanSpace ℝ (Fin 3)) : projXY q 1 = q 1 := by rfl

/-- `projXY` is a left inverse of `embedXY`. -/
@[simp, grind =] theorem projXY_embedXY (p : EuclideanSpace ℝ (Fin 2)) :
    projXY (embedXY p) = p := by
  ext i; fin_cases i <;> rfl

/-- On the plane `{q | q 2 = 0}`, `embedXY (projXY q) = q`. -/
theorem embedXY_projXY_of_coord_two_eq_zero {q : EuclideanSpace ℝ (Fin 3)} (hq : q 2 = 0) :
    embedXY (projXY q) = q := by
  ext i; fin_cases i <;> simp [hq]

/-- Distance from `!₂[y 0, y 1, 0]` to `!₂[0, 0, z]` equals `√(‖y‖ ^ 2 + z ^ 2)`. -/
theorem norm_embedXY_sub_zAxis (y : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    ‖embedXY y - !₂[0, 0, z]‖ = √(‖y‖ ^ 2 + z ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
  simp [sub_zero, zero_sub]

/-- First in-plane unit tangent vector along edge `T.points 0 → T.points 1`. -/
noncomputable def elementTangentU (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3))) :
    EuclideanSpace ℝ (Fin 3) :=
  ‖T.points 1 - T.points 0‖⁻¹ • (T.points 1 - T.points 0)

/-- Definitional unfolding of `elementTangentU`. -/
theorem elementTangentU_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3))) :
    elementTangentU T = ‖T.points 1 - T.points 0‖⁻¹ • (T.points 1 - T.points 0) := by rfl

/-- Unit normal vector to a nondegenerate 3D triangular element `T`. -/
noncomputable def elementNormal (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3))) :
    EuclideanSpace ℝ (Fin 3) :=
  let w := cross3 (T.points 1 - T.points 0) (T.points 2 - T.points 0)
  ‖w‖⁻¹ • w

/-- Definitional unfolding of `elementNormal`. -/
theorem elementNormal_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3))) :
    elementNormal T =
      ‖cross3 (T.points 1 - T.points 0) (T.points 2 - T.points 0)‖⁻¹ •
        cross3 (T.points 1 - T.points 0) (T.points 2 - T.points 0) := by rfl

/-- Second in-plane unit tangent vector `elementNormal T ⨯₃ elementTangentU T`. -/
noncomputable def elementTangentV (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3))) :
    EuclideanSpace ℝ (Fin 3) :=
  cross3 (elementNormal T) (elementTangentU T)

/-- Definitional unfolding of `elementTangentV`. -/
theorem elementTangentV_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3))) :
    elementTangentV T = cross3 (elementNormal T) (elementTangentU T) := by rfl

private lemma linearIndependent_edgeVecs
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3))) :
    LinearIndependent ℝ ![T.points 1 - T.points 0, T.points 2 - T.points 0] := by
  have h := (affineIndependent_iff_linearIndependent_vsub ℝ T.points 0).mp T.independent
  have hcomp := h.comp (fun j : Fin 2 ↦ (⟨j.succ, Fin.succ_ne_zero j⟩ : {k : Fin 3 // k ≠ 0}))
    (fun i j hij ↦ Fin.succ_injective _ (Subtype.ext_iff.mp hij))
  have heq : (fun j : Fin 2 ↦ T.points j.succ -ᵥ T.points 0) =
      ![T.points 1 - T.points 0, T.points 2 - T.points 0] := by
    ext j k; fin_cases j <;> rfl
  rwa [← heq]

private lemma edgeOne_ne_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3))) :
    T.points 1 - T.points 0 ≠ 0 :=
  (linearIndependent_edgeVecs T).ne_zero 0

private lemma cross_edges_ne_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3))) :
    cross3 (T.points 1 - T.points 0) (T.points 2 - T.points 0) ≠ 0 :=
  cross3_ne_zero_of_linearIndependent (linearIndependent_edgeVecs T)

/-- Orthonormality of the element frame
`(elementTangentU T, elementTangentV T, elementNormal T)`. -/
theorem elementFrame_orthonormal (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3))) :
    Orthonormal ℝ ![elementTangentU T, elementTangentV T, elementNormal T] := by
  set u := elementTangentU T
  set v := elementTangentV T
  set n := elementNormal T
  have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm (edgeOne_ne_zero T)
  have hn_norm : ‖n‖ = 1 := norm_smul_inv_norm (cross_edges_ne_zero T)
  have hun : ⟪u, n⟫ = 0 := by
    simp only [u, n, elementTangentU_def, elementNormal_def, real_inner_smul_left,
      real_inner_smul_right, inner_cross3_left, mul_zero]
  have hnv : ⟪n, v⟫ = 0 := inner_cross3_left n u
  have huv : ⟪u, v⟫ = 0 := inner_cross3_right n u
  have hv_norm : ‖v‖ = 1 := by
    have hvsq : ‖v‖ ^ 2 = 1 := by
      dsimp [v]; rw [elementTangentV_def, norm_cross3_sq, hn_norm, hu_norm, real_inner_comm, hun]
      ring
    have hnn : 0 ≤ ‖v‖ := norm_nonneg v
    exact (sq_eq_one_iff.mp hvsq).resolve_right (fun hneg ↦ by linarith)
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.reduceEq, one_ne_zero,
      zero_ne_one, ↓reduceIte, real_inner_self_eq_norm_sq, one_pow,
      hu_norm, hv_norm, hn_norm, hun, hnv, huv] <;>
    (rwa [real_inner_comm])

/-- Right-handed orthonormal basis associated with a 3D triangular element `T`. -/
noncomputable def elementFrameBasis (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3))) :
    OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  OrthonormalBasis.mk (elementFrame_orthonormal T) <| by
    refine (Submodule.eq_top_of_finrank_eq ?_).ge
    rw [finrank_span_eq_card (elementFrame_orthonormal T).linearIndependent,
      Fintype.card_fin, finrank_euclideanSpace_fin]

/-- Definitional unfolding of `elementFrameBasis`. -/
theorem elementFrameBasis_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3))) :
    elementFrameBasis T = OrthonormalBasis.mk (elementFrame_orthonormal T)
      ((Submodule.eq_top_of_finrank_eq
        (by rw [finrank_span_eq_card (elementFrame_orthonormal T).linearIndependent,
          Fintype.card_fin, finrank_euclideanSpace_fin])).ge) := by rfl

/-- Evaluation of `elementFrameBasis T` on the three basis indices. -/
@[simp, grind =]
theorem elementFrameBasis_apply (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3))) :
    ⇑(elementFrameBasis T) = ![elementTangentU T, elementTangentV T, elementNormal T] :=
  OrthonormalBasis.coe_mk _ _

private lemma elementNormal_inner_edges (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3))) :
    ⟪T.points 1 - T.points 0, elementNormal T⟫ = 0 ∧
      ⟪T.points 2 - T.points 0, elementNormal T⟫ = 0 := by
  simp only [elementNormal_def, real_inner_smul_right, inner_cross3_left, inner_cross3_right,
    mul_zero, and_self]

/-- The element plane direction equals the orthogonal complement of `elementNormal T`. -/
theorem elementNormal_inner_sub_eq_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ affineSpan ℝ (Set.range T.points)) :
    ⟪p - T.points 0, elementNormal T⟫ = 0 := by
  have hmem : p - T.points 0 ∈ (affineSpan ℝ (Set.range T.points)).direction :=
    AffineSubspace.vsub_mem_direction hp (mem_affineSpan ℝ (Set.mem_range_self 0))
  rw [direction_affineSpan, vectorSpan_range_eq_span_range_vsub_right ℝ T.points 0] at hmem
  refine Submodule.span_induction (fun y hy ↦ ?_) (inner_zero_left _)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [inner_add_left, h₁, h₂, add_zero])
    (fun r _ _ h₁ ↦ by rw [real_inner_smul_left, h₁, mul_zero]) hmem
  obtain ⟨i, rfl⟩ := hy
  fin_cases i
  · simp
  · exact (elementNormal_inner_edges T).1
  · exact (elementNormal_inner_edges T).2

private lemma span_uv_eq_direction (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3))) :
    Submodule.span ℝ {elementTangentU T, elementTangentV T} =
      (affineSpan ℝ (Set.range T.points)).direction := by
  have hle : Submodule.span ℝ {elementTangentU T, elementTangentV T} ≤
      (affineSpan ℝ (Set.range T.points)).direction := by
    rw [Submodule.span_le, Set.pair_subset_iff]
    have hdir : (affineSpan ℝ (Set.range T.points)).direction =
        Submodule.span ℝ (Set.range fun i : Fin 3 ↦ T.points i - T.points 0) := by
      rw [direction_affineSpan, vectorSpan_range_eq_span_range_vsub_right ℝ T.points 0]
      simp only [vsub_eq_sub]
    have hu_mem : elementTangentU T ∈ (affineSpan ℝ (Set.range T.points)).direction := by
      rw [hdir]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
    refine ⟨hu_mem, ?_⟩
    set a := T.points 1 - T.points 0
    set b := T.points 2 - T.points 0
    set c := ‖cross3 a b‖⁻¹
    set d := ‖a‖⁻¹
    have hneg : cross3 (cross3 a b) a = -cross3 a (cross3 a b) := by
      ext i; fin_cases i <;> simp [cross3_apply] <;> ring
    have hsl : cross3 (c • cross3 a b) (d • a) = (c * d) • cross3 (cross3 a b) a := by
      ext i; fin_cases i <;> simp [cross3_apply] <;> ring
    have hv_eq : elementTangentV T =
        (c * d) • (⟪a, a⟫ • b - ⟪b, a⟫ • a) := by
      rw [elementTangentV_def, elementNormal_def, elementTangentU_def]
      change cross3 (c • cross3 a b) (d • a) = _
      rw [hsl, hneg, cross3_cross3_right]
      ext i; fin_cases i <;> simp [real_inner_comm]
    rw [hv_eq, hdir]
    exact Submodule.smul_mem _ (c * d) (Submodule.sub_mem _
      (Submodule.smul_mem _ ⟪a, a⟫ (Submodule.subset_span ⟨2, rfl⟩))
      (Submodule.smul_mem _ ⟪b, a⟫ (Submodule.subset_span ⟨1, rfl⟩)))
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hli : LinearIndependent ℝ ![elementTangentU T, elementTangentV T] := by
    have hcomp := (elementFrame_orthonormal T).linearIndependent.comp
      (![0, 1] : Fin 2 → Fin 3) (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    convert hcomp using 1
    ext i; fin_cases i <;> rfl
  have hr : Set.range ![elementTangentU T, elementTangentV T] =
      {elementTangentU T, elementTangentV T} := by
    ext x; simp [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rw [← hr, finrank_span_eq_card hli, Fintype.card_fin, direction_affineSpan,
    T.independent.finrank_vectorSpan (Fintype.card_fin 3)]

/-- Signed normal height `z = ⟪x - T.points 0, elementNormal T⟫` of `x` above the element plane. -/
noncomputable def fieldPlaneHeight (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ⟪x - T.points 0, elementNormal T⟫

/-- Definitional unfolding of `fieldPlaneHeight`. -/
theorem fieldPlaneHeight_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) :
    fieldPlaneHeight T x = ⟪x - T.points 0, elementNormal T⟫ := by rfl

/-- Orthogonal foot `x - z • n` of the field point `x` onto the plane of `T`. -/
noncomputable def fieldPlaneProj (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  x - fieldPlaneHeight T x • elementNormal T

/-- Definitional unfolding of `fieldPlaneProj`. -/
theorem fieldPlaneProj_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) :
    fieldPlaneProj T x = x - fieldPlaneHeight T x • elementNormal T := by rfl

/-- `fieldPlaneProj T x` lies in `affineSpan ℝ (Set.range T.points)`. -/
theorem fieldPlaneProj_mem_affineSpan (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) :
    fieldPlaneProj T x ∈ affineSpan ℝ (Set.range T.points) := by
  have hrepr := (elementFrameBasis T).sum_repr' (x - T.points 0)
  rw [Fin.sum_univ_three] at hrepr
  have h0 : elementFrameBasis T 0 = elementTangentU T := by simp
  have h1 : elementFrameBasis T 1 = elementTangentV T := by simp
  have h2 : elementFrameBasis T 2 = elementNormal T := by simp
  rw [h0, h1, h2] at hrepr
  have hsub : fieldPlaneProj T x - T.points 0 =
      ⟪elementTangentU T, x - T.points 0⟫ • elementTangentU T +
        ⟪elementTangentV T, x - T.points 0⟫ • elementTangentV T := by
    rw [fieldPlaneProj_def, fieldPlaneHeight_def]
    calc x - ⟪x - T.points 0, elementNormal T⟫ • elementNormal T - T.points 0
        = (x - T.points 0) - ⟪elementNormal T, x - T.points 0⟫ • elementNormal T := by
          rw [real_inner_comm]; abel
      _ = (⟪elementTangentU T, x - T.points 0⟫ • elementTangentU T +
            ⟪elementTangentV T, x - T.points 0⟫ • elementTangentV T +
            ⟪elementNormal T, x - T.points 0⟫ • elementNormal T) -
          ⟪elementNormal T, x - T.points 0⟫ • elementNormal T := by rw [hrepr]
      _ = ⟪elementTangentU T, x - T.points 0⟫ • elementTangentU T +
            ⟪elementTangentV T, x - T.points 0⟫ • elementTangentV T := by abel
  have hmem : fieldPlaneProj T x - T.points 0 ∈ (affineSpan ℝ (Set.range T.points)).direction := by
    rw [← span_uv_eq_direction, hsub]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  simpa [vsub_eq_sub] using
    AffineSubspace.vadd_mem_of_mem_direction hmem (mem_affineSpan ℝ (Set.mem_range_self 0))

/-- `fieldPlaneProj T x` coincides with the affine orthogonal projection
`T.points 0 + s.direction.starProjection (x - T.points 0)` onto the element plane. -/
theorem fieldPlaneProj_eq_starProjection
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3))) (x : EuclideanSpace ℝ (Fin 3)) :
    fieldPlaneProj T x =
      T.points 0 +
        (affineSpan ℝ (Set.range T.points)).direction.starProjection (x - T.points 0) := by
  let s := affineSpan ℝ (Set.range T.points)
  have hmem : fieldPlaneProj T x - T.points 0 ∈ s.direction := by
    simpa [vsub_eq_sub] using
      AffineSubspace.vsub_mem_direction (fieldPlaneProj_mem_affineSpan T x)
        (mem_affineSpan ℝ (Set.mem_range_self 0))
  have horth : (x - T.points 0) - (fieldPlaneProj T x - T.points 0) ∈ s.directionᗮ := by
    rw [sub_sub_sub_cancel_right, Submodule.mem_orthogonal]
    intro w hw
    rw [← span_uv_eq_direction] at hw
    rw [fieldPlaneProj_def, sub_sub_cancel, real_inner_smul_right]
    have hwn : ⟪w, elementNormal T⟫ = 0 := by
      refine Submodule.span_induction (fun y hy ↦ ?_) (inner_zero_left _)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [inner_add_left, h₁, h₂, add_zero])
        (fun r _ _ h₁ ↦ by rw [real_inner_smul_left, h₁, mul_zero]) hw
      have hon := orthonormal_iff_ite.mp (elementFrame_orthonormal T)
      rcases hy with rfl | rfl
      · simpa using hon 0 2
      · simpa using hon 1 2
    rw [hwn, mul_zero]
  have heq : s.direction.starProjection (x - T.points 0) = fieldPlaneProj T x - T.points 0 :=
    s.direction.eq_starProjection_of_mem_orthogonal hmem horth
  rw [heq, add_sub_cancel]

/-- Explicit orientation-preserving rigid motion mapping the plane of `T` onto `{q | q 2 = 0}`,
the projection of `x` onto `0`, and `x` onto `(0, 0, fieldPlaneHeight T x)`. -/
noncomputable def elementPlaneIsometry (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (AffineIsometryEquiv.vaddConst ℝ (fieldPlaneProj T x)).symm.trans
    (elementFrameBasis T).repr.toAffineIsometryEquiv

/-- Definitional unfolding of `elementPlaneIsometry`. -/
theorem elementPlaneIsometry_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) :
    elementPlaneIsometry T x =
      (AffineIsometryEquiv.vaddConst ℝ (fieldPlaneProj T x)).symm.trans
        (elementFrameBasis T).repr.toAffineIsometryEquiv := by rfl

/-- Evaluation of `elementPlaneIsometry T x` at `p`. -/
@[simp, grind =]
theorem elementPlaneIsometry_apply (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)))
    (x p : EuclideanSpace ℝ (Fin 3)) :
    elementPlaneIsometry T x p = (elementFrameBasis T).repr (p - fieldPlaneProj T x) := by rfl

/-- `elementPlaneIsometry T x` sends the orthogonal projection of `x` to `0`. -/
@[grind =]
theorem elementPlaneIsometry_fieldPlaneProj (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) :
    elementPlaneIsometry T x (fieldPlaneProj T x) = 0 := by
  simp

/-- `elementPlaneIsometry T x` sends the field point `x` to `(0, 0, z)`. -/
@[grind =]
theorem elementPlaneIsometry_fieldPoint (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) :
    elementPlaneIsometry T x x = !₂[0, 0, fieldPlaneHeight T x] := by
  rw [elementPlaneIsometry_apply, fieldPlaneProj_def, sub_sub_cancel]
  ext i
  change ((elementFrameBasis T).repr (fieldPlaneHeight T x • elementNormal T)) i =
    (!₂[0, 0, fieldPlaneHeight T x] : EuclideanSpace ℝ (Fin 3)) i
  rw [map_smul, PiLp.smul_apply, smul_eq_mul, OrthonormalBasis.repr_apply_apply,
    elementFrameBasis_apply]
  have hon := orthonormal_iff_ite.mp (elementFrame_orthonormal T)
  fin_cases i
  · simpa using congrArg (fieldPlaneHeight T x * ·) (hon 0 2)
  · simpa using congrArg (fieldPlaneHeight T x * ·) (hon 1 2)
  · simpa using congrArg (fieldPlaneHeight T x * ·) (hon 2 2)

/-- The linear part of `elementPlaneIsometry T x` maps `elementNormal T` to `+e₂`. -/
@[grind =]
theorem elementPlaneIsometry_linear_normal (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) :
    (elementPlaneIsometry T x).linear (elementNormal T) = !₂[0, 0, 1] := by
  ext i
  change (elementFrameBasis T).repr (elementNormal T) i =
    (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) i
  rw [OrthonormalBasis.repr_apply_apply, elementFrameBasis_apply]
  have hon := orthonormal_iff_ite.mp (elementFrame_orthonormal T)
  fin_cases i
  · simpa using hon 0 2
  · simpa using hon 1 2
  · simpa using hon 2 2

/-- `elementPlaneIsometry T x` has linear determinant `+1` (orientation-preserving). -/
theorem det_elementPlaneIsometry_linear (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) :
    LinearMap.det ((elementPlaneIsometry T x).linear :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 1 := by
  let b₀ := EuclideanSpace.basisFun (Fin 3) ℝ
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (elementPlaneIsometry T x).linear
  have hL : L = (elementFrameBasis T).repr.toLinearMap := by ext p i; rfl
  have hcomp : L.comp ((elementFrameBasis T).repr.symm.toLinearMap) = LinearMap.id := by
    ext p i; simp [hL]
  have hdet_mul : LinearMap.det L * LinearMap.det
      ((elementFrameBasis T).repr.symm.toLinearMap) = 1 := by
    rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![WithLp.ofLp (elementTangentU T), WithLp.ofLp (elementTangentV T),
      WithLp.ofLp (elementNormal T)]
  have hsymm : LinearMap.det ((elementFrameBasis T).repr.symm.toLinearMap) = Matrix.det M := by
    rw [← LinearMap.det_toMatrix b₀.toBasis, ← Matrix.det_transpose]
    congr 1
    ext i j
    simp only [Matrix.transpose_apply, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, b₀, M, Matrix.of_apply]
    change ((elementFrameBasis T).repr.symm (b₀ i)) j = _
    have hbi : (elementFrameBasis T).repr.symm (b₀ i) = elementFrameBasis T i := by
      apply (elementFrameBasis T).repr.injective
      ext k
      simp [b₀]
    rw [hbi, elementFrameBasis_apply]
    fin_cases i <;> rfl
  have htriple : Matrix.det M = 1 := by
    have hdet_eq : Matrix.det M =
        WithLp.ofLp (elementTangentU T) ⬝ᵥ
          crossProduct (WithLp.ofLp (elementTangentV T)) (WithLp.ofLp (elementNormal T)) := by
      change Matrix.det ![WithLp.ofLp (elementTangentU T), WithLp.ofLp (elementTangentV T),
        WithLp.ofLp (elementNormal T)] = _
      rw [← triple_product_eq_det]
    rw [hdet_eq, triple_product_permutation, triple_product_permutation]
    have hcross : cross3 (elementTangentU T) (elementTangentV T) = elementNormal T := by
      rw [elementTangentV_def, cross3_cross3_right]
      have hon := orthonormal_iff_ite.mp (elementFrame_orthonormal T)
      have hun : ⟪elementNormal T, elementTangentU T⟫ = 0 := by simpa using hon 2 0
      have huu : ⟪elementTangentU T, elementTangentU T⟫ = 1 := by simpa using hon 0 0
      rw [huu, one_smul, hun, zero_smul, sub_zero]
    have hdot := congrArg (fun v ↦ ⟪elementNormal T, v⟫) hcross
    have hnn : ⟪elementNormal T, elementNormal T⟫ = 1 := by
      simpa using (orthonormal_iff_ite.mp (elementFrame_orthonormal T)) 2 2
    rw [hnn, real_inner_fin3] at hdot
    exact hdot
  rw [hsymm, htriple, mul_one] at hdet_mul
  exact hdet_mul

/-- Under `elementPlaneIsometry T x`, the affine span of `T` maps onto `{q | q 2 = 0}`. -/
theorem elementPlaneIsometry_image_affineSpan
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3))) (x : EuclideanSpace ℝ (Fin 3)) :
    elementPlaneIsometry T x '' (affineSpan ℝ (Set.range T.points) : Set _) = {q | q 2 = 0} := by
  ext q
  simp only [Set.mem_image, SetLike.mem_coe, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [elementPlaneIsometry_apply, OrthonormalBasis.repr_apply_apply, elementFrameBasis_apply]
    have hdiff : ⟪p - fieldPlaneProj T x, elementNormal T⟫ = 0 := by
      have hp0 := elementNormal_inner_sub_eq_zero T hp
      have hproj0 := elementNormal_inner_sub_eq_zero T (fieldPlaneProj_mem_affineSpan T x)
      rw [show p - fieldPlaneProj T x = (p - T.points 0) - (fieldPlaneProj T x - T.points 0) by
        abel, inner_sub_left, hp0, hproj0, sub_zero]
    simpa [real_inner_comm] using hdiff
  · intro hq2
    refine ⟨(elementPlaneIsometry T x).symm q, ?_, (elementPlaneIsometry T x).apply_symm_apply q⟩
    have hrepr := (elementFrameBasis T).sum_repr' ((elementFrameBasis T).repr.symm q)
    rw [Fin.sum_univ_three] at hrepr
    have hq_sub : (elementPlaneIsometry T x).symm q - fieldPlaneProj T x =
        q 0 • elementTangentU T + q 1 • elementTangentV T := by
      have hsymm : (elementPlaneIsometry T x).symm q =
          (elementFrameBasis T).repr.symm q + fieldPlaneProj T x := by
        apply (elementPlaneIsometry T x).injective
        simp
      rw [hsymm, add_sub_cancel_right]
      have hcoord : ∀ k : Fin 3,
          ⟪elementFrameBasis T k, (elementFrameBasis T).repr.symm q⟫ = q k := fun k ↦ by
        rw [← OrthonormalBasis.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
      have hrepr' : (elementFrameBasis T).repr.symm q =
          q 0 • elementTangentU T + q 1 • elementTangentV T + q 2 • elementNormal T := by
        rw [← hrepr, hcoord 0, hcoord 1, hcoord 2]
        simp only [elementFrameBasis_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rw [hrepr', hq2, zero_smul, add_zero]
    have hmem : (elementPlaneIsometry T x).symm q - fieldPlaneProj T x ∈
        (affineSpan ℝ (Set.range T.points)).direction := by
      rw [← span_uv_eq_direction, hq_sub]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
    simpa [vsub_eq_sub] using
      AffineSubspace.vadd_mem_of_mem_direction hmem (fieldPlaneProj_mem_affineSpan T x)

/-- Each vertex of `T` maps to height `0` under `elementPlaneIsometry T x`. -/
@[grind =]
theorem elementPlaneIsometry_vertex_coord_two (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    elementPlaneIsometry T x (T.points i) 2 = 0 := by
  have hmem : elementPlaneIsometry T x (T.points i) ∈ {q : EuclideanSpace ℝ (Fin 3) | q 2 = 0} :=
    elementPlaneIsometry_image_affineSpan T x ▸
      Set.mem_image_of_mem _ (mem_affineSpan ℝ (Set.mem_range_self i))
  exact hmem

/-- `elementPlaneIsometry T x` preserves Euclidean distances. -/
theorem elementPlaneIsometry_dist_eq (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)))
    (x p q : EuclideanSpace ℝ (Fin 3)) :
    ‖elementPlaneIsometry T x p - elementPlaneIsometry T x q‖ = ‖p - q‖ :=
  (elementPlaneIsometry T x).isometry.dist_eq p q

/-- Planar 2D triangle in `ℝ²` obtained from `T` in the element-plane frame centered at the
orthogonal projection of `x`. -/
noncomputable def projectedTriangle2D (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) where
  points i := projXY (elementPlaneIsometry T x (T.points i))
  independent := by
    have h3 : AffineIndependent ℝ (fun i ↦ elementPlaneIsometry T x (T.points i)) :=
      T.independent.map' (elementPlaneIsometry T x).toAffineMap
        (elementPlaneIsometry T x).injective
    have heq : (fun i ↦ embedXY (projXY (elementPlaneIsometry T x (T.points i)))) =
        (fun i ↦ elementPlaneIsometry T x (T.points i)) :=
      funext fun i ↦
        embedXY_projXY_of_coord_two_eq_zero (elementPlaneIsometry_vertex_coord_two T x i)
    rw [← heq] at h3
    exact AffineIndependent.of_comp embedXY.toLinearMap.toAffineMap h3

/-- Definitional unfolding of `projectedTriangle2D`. -/
theorem projectedTriangle2D_points (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (projectedTriangle2D T x).points i = projXY (elementPlaneIsometry T x (T.points i)) := by rfl

/-- `projectedTriangle2D T x` is positively oriented in `ℝ²`, with signed determinant equal to
`‖(T.points 1 - T.points 0) ⨯₃ (T.points 2 - T.points 0)‖`. -/
theorem projectedTriangle2D_areaForm_pos (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) :
    0 < stdPlaneOrientation.areaForm
      ((projectedTriangle2D T x).points 1 - (projectedTriangle2D T x).points 0)
      ((projectedTriangle2D T x).points 2 - (projectedTriangle2D T x).points 0) := by
  set a := T.points 1 - T.points 0
  set b := T.points 2 - T.points 0
  have ha_eq : a = ‖a‖ • elementTangentU T := by
    rw [elementTangentU_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (edgeOne_ne_zero T)),
      one_smul]
  have he1 : (projectedTriangle2D T x).points 1 - (projectedTriangle2D T x).points 0 =
      !₂[‖a‖, 0] := by
    ext i
    simp only [projectedTriangle2D_points, elementPlaneIsometry_apply, ← map_sub,
      sub_sub_sub_cancel_right]
    fin_cases i
    · change ((elementFrameBasis T).repr a) 0 = (!₂[‖a‖, 0] : EuclideanSpace ℝ (Fin 2)) 0
      rw [OrthonormalBasis.repr_apply_apply, elementFrameBasis_apply]
      conv_lhs => rw [ha_eq]
      have hu1 : ‖elementTangentU T‖ = 1 := by
        simpa using (elementFrame_orthonormal T).1 0
      rw [Matrix.cons_val_zero, real_inner_smul_right, real_inner_self_eq_norm_sq, hu1]
      simp
    · change ((elementFrameBasis T).repr a) 1 = (!₂[‖a‖, 0] : EuclideanSpace ℝ (Fin 2)) 1
      rw [OrthonormalBasis.repr_apply_apply, elementFrameBasis_apply]
      conv_lhs => rw [ha_eq]
      rw [Matrix.cons_val_one, real_inner_smul_right]
      have h01 := (orthonormal_iff_ite.mp (elementFrame_orthonormal T)) 1 0
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h01
      simp [h01]
  have he2 : ((projectedTriangle2D T x).points 2 - (projectedTriangle2D T x).points 0) 1 =
      ‖cross3 a b‖ / ‖a‖ := by
    simp only [projectedTriangle2D_points, elementPlaneIsometry_apply, ← map_sub,
      sub_sub_sub_cancel_right]
    change ((elementFrameBasis T).repr b) 1 = ‖cross3 a b‖ / ‖a‖
    rw [OrthonormalBasis.repr_apply_apply, elementFrameBasis_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    have htriple : ⟪elementTangentV T, b⟫ =
        Matrix.det ![WithLp.ofLp (elementNormal T), WithLp.ofLp (elementTangentU T),
          WithLp.ofLp b] := by
      have h1 : ⟪elementTangentV T, b⟫ =
          WithLp.ofLp b ⬝ᵥ crossProduct (WithLp.ofLp (elementNormal T))
            (WithLp.ofLp (elementTangentU T)) := by
        rw [elementTangentV_def, real_inner_fin3, dotProduct_comm]
        simp [cross_apply]
      rw [h1, ← triple_product_eq_det, triple_product_permutation, triple_product_permutation]
    have htriple2 : Matrix.det ![WithLp.ofLp (elementNormal T), WithLp.ofLp (elementTangentU T),
        WithLp.ofLp b] = ⟪elementNormal T, cross3 (elementTangentU T) b⟫ := by
      rw [← triple_product_eq_det, real_inner_fin3]
      simp [cross_apply]
    rw [htriple, htriple2, elementNormal_def, elementTangentU_def, cross3_smul_left,
      inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
    simp only [starRingEnd_apply, star_trivial]
    have hpos_cr : 0 < ‖cross3 a b‖ := norm_pos_iff.mpr (cross_edges_ne_zero T)
    have hpos_a : 0 < ‖a‖ := norm_pos_iff.mpr (edgeOne_ne_zero T)
    change ‖cross3 a b‖⁻¹ * (‖a‖⁻¹ * ‖cross3 a b‖ ^ 2) = ‖cross3 a b‖ / ‖a‖
    field_simp [hpos_cr.ne', hpos_a.ne']
  rw [he1, stdPlaneOrientation_areaForm_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, sub_zero, he2]
  rw [mul_div_cancel₀ _ (norm_ne_zero_iff.mpr (edgeOne_ne_zero T))]
  exact norm_pos_iff.mpr (cross_edges_ne_zero T)

/-- The 2D projected triangle has the exact same Lebesgue area as the 3D triangle `T`. -/
theorem measureReal_convexHull_projectedTriangle2D_eq_volume
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3))) (x : EuclideanSpace ℝ (Fin 3)) :
    volume.real (convexHull ℝ (Set.range (projectedTriangle2D T x).points)) = T.volume := by
  rw [Affine.Triangle.measureReal_convexHull_eq_abs_signedArea,
    Affine.Triangle.abs_signedArea_toPolygon_eq_volume,
    (projectedTriangle2D T x).volume_eq_mul_sin (i₁ := 1) (i₂ := 0) (i₃ := 2)
      (by decide) (by decide) (by decide),
    T.volume_eq_mul_sin (i₁ := 1) (i₂ := 0) (i₃ := 2) (by decide) (by decide) (by decide)]
  have hdist : ∀ i j : Fin 3,
      dist ((projectedTriangle2D T x).points i) ((projectedTriangle2D T x).points j) =
        dist (T.points i) (T.points j) := fun i j ↦ by
    rw [← (embedXY).isometry.dist_eq, projectedTriangle2D_points, projectedTriangle2D_points,
      embedXY_projXY_of_coord_two_eq_zero (elementPlaneIsometry_vertex_coord_two T x i),
      embedXY_projXY_of_coord_two_eq_zero (elementPlaneIsometry_vertex_coord_two T x j),
      (elementPlaneIsometry T x).isometry.dist_eq]
  have hang : ∠ ((projectedTriangle2D T x).points 1) ((projectedTriangle2D T x).points 0)
      ((projectedTriangle2D T x).points 2) = ∠ (T.points 1) (T.points 0) (T.points 2) := by
    simp only [EuclideanGeometry.angle, vsub_eq_sub, InnerProductGeometry.angle]
    congr 2
    · have hmap : ∀ i : Fin 3,
          embedXY ((projectedTriangle2D T x).points i) = elementPlaneIsometry T x (T.points i) :=
        fun i ↦ embedXY_projXY_of_coord_two_eq_zero (elementPlaneIsometry_vertex_coord_two T x i)
      have hdiff : ∀ i j : Fin 3,
          embedXY ((projectedTriangle2D T x).points i - (projectedTriangle2D T x).points j) =
            (elementPlaneIsometry T x).linearIsometryEquiv (T.points i - T.points j) :=
        fun i j ↦ by
          rw [map_sub, hmap i, hmap j, elementPlaneIsometry_apply, elementPlaneIsometry_apply,
            ← map_sub, sub_sub_sub_cancel_right]
          rfl
      have h10_in := embedXY.inner_map_map
        ((projectedTriangle2D T x).points 1 - (projectedTriangle2D T x).points 0)
        ((projectedTriangle2D T x).points 2 - (projectedTriangle2D T x).points 0)
      rw [hdiff 1 0, hdiff 2 0, LinearIsometryEquiv.inner_map_map] at h10_in
      exact h10_in.symm
    · have hmap : ∀ i : Fin 3,
          embedXY ((projectedTriangle2D T x).points i) = elementPlaneIsometry T x (T.points i) :=
        fun i ↦ embedXY_projXY_of_coord_two_eq_zero (elementPlaneIsometry_vertex_coord_two T x i)
      have hdiff : ∀ i j : Fin 3,
          embedXY ((projectedTriangle2D T x).points i - (projectedTriangle2D T x).points j) =
            (elementPlaneIsometry T x).linearIsometryEquiv (T.points i - T.points j) :=
        fun i j ↦ by
          rw [map_sub, hmap i, hmap j, elementPlaneIsometry_apply, elementPlaneIsometry_apply,
            ← map_sub, sub_sub_sub_cancel_right]
          rfl
      have hn1 := embedXY.norm_map
        ((projectedTriangle2D T x).points 1 - (projectedTriangle2D T x).points 0)
      rw [hdiff 1 0, LinearIsometryEquiv.norm_map] at hn1
      have hn2 := embedXY.norm_map
        ((projectedTriangle2D T x).points 2 - (projectedTriangle2D T x).points 0)
      rw [hdiff 2 0, LinearIsometryEquiv.norm_map] at hn2
      rw [hn1, hn2]
  rw [hdist 1 0, hdist 0 2, hang]

/-- Distance from any point `y ∈ convexHull ℝ (Set.range T.points)` to the field point `x` equals
`√(‖projXY (elementPlaneIsometry T x y)‖ ^ 2 + (fieldPlaneHeight T x) ^ 2)`. -/
theorem norm_sub_fieldPoint_eq_sqrt (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)))
    (x y : EuclideanSpace ℝ (Fin 3)) (hy : y ∈ convexHull ℝ (Set.range T.points)) :
    ‖y - x‖ =
      √(‖projXY (elementPlaneIsometry T x y)‖ ^ 2 + (fieldPlaneHeight T x) ^ 2) := by
  have hy_span : y ∈ affineSpan ℝ (Set.range T.points) :=
    convexHull_subset_affineSpan (Set.range T.points) hy
  have hy2 : (elementPlaneIsometry T x y) 2 = 0 := by
    have hmem : elementPlaneIsometry T x y ∈ {q : EuclideanSpace ℝ (Fin 3) | q 2 = 0} :=
      elementPlaneIsometry_image_affineSpan T x ▸ Set.mem_image_of_mem _ hy_span
    exact hmem
  rw [← elementPlaneIsometry_dist_eq T x y x, elementPlaneIsometry_fieldPoint,
    ← embedXY_projXY_of_coord_two_eq_zero hy2]
  exact norm_embedXY_sub_zAxis _ _

end ElementPlaneTransform

end Papers.arxiv_1902_05501
