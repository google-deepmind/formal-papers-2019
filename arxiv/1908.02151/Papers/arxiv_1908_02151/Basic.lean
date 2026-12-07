module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanley Rabinowitz, "Relationships Between
   Six Incircles", arXiv:1908.02151 (v2), https://arxiv.org/abs/1908.02151v2. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.CevianSimplex.Basic
public import PaperLib.Geometry.Euclidean.CevianSimplex.Volume
public import PaperLib.Geometry.Euclidean.Tetrahedron
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Simplex
public import Mathlib.Geometry.Euclidean.Angle.Sphere
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Geometry.Euclidean.Volume.Def
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic

import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.Triangle

/-!
# Six Cevian Subtriangles and Basic Inradius/Area Identities

This module sets up the geometric configuration of Stanley Rabinowitz, *Relationships Between Six
Incircles* (`arXiv:1908.02151v2`, Sections 2 and 7): given a Euclidean triangle `T` with vertices
`A = T.points 0`, `B = T.points 1`, `C = T.points 2` and an interior point `M ∈ T.interior`,
the cevians through `M` meet the opposite sides at `D = T.cevianPoint M 0`,
`E = T.cevianPoint M 1`, and `F = T.cevianPoint M 2`, partitioning `T` counterclockwise into six
cevian subtriangles `T_1, ..., T_6`.

## Main definitions

* `Papers.arxiv_1908_02151.semiperimeter`: the semiperimeter `(AB + BC + CA) / 2` of an
  `Affine.Triangle ℝ P`.
* `Papers.arxiv_1908_02151.cevianSubtriangle1`, ...,
  `Papers.arxiv_1908_02151.cevianSubtriangle6`: the six counterclockwise cevian subtriangles
  `(B, M, D)`, `(M, D, C)`, `(C, M, E)`, `(M, E, A)`, `(A, M, F)`, and `(M, F, B)`.
* `Papers.arxiv_1908_02151.subInradius1`, ..., `Papers.arxiv_1908_02151.subInradius6`,
  `Papers.arxiv_1908_02151.subSemiperimeter1`, ...,
  `Papers.arxiv_1908_02151.subSemiperimeter6`,
  `Papers.arxiv_1908_02151.subCircumradius1`, ...,
  `Papers.arxiv_1908_02151.subCircumradius6`,
  `Papers.arxiv_1908_02151.subArea1`, ..., `Papers.arxiv_1908_02151.subArea6`: the inradii
  `r_i`, semiperimeters `s_i`, circumradii `R_i`, and areas `K_i` of `T_1, ..., T_6`.

## Main statements

* `Papers.arxiv_1908_02151.inradius_eq_volume_div_semiperimeter`: `t.inradius = t.volume / s`
  for every `Affine.Triangle ℝ P`.
* `Papers.arxiv_1908_02151.subArea1_eq`, ..., `Papers.arxiv_1908_02151.subArea6_eq`: exact
  barycentric area formulas for `K_1, ..., K_6`.
* `Papers.arxiv_1908_02151.prod_odd_subArea_eq_prod_even`: `K_1 * K_3 * K_5 = K_2 * K_4 * K_6`
  for any interior point `M ∈ T.interior` (Section 7, unlabelled theorem).
* `Papers.arxiv_1908_02151.sum_inv_odd_subArea_eq_sum_inv_even`:
  `1 / K_1 + 1 / K_3 + 1 / K_5 = 1 / K_2 + 1 / K_4 + 1 / K_6` for any interior point
  `M ∈ T.interior` (Section 7, ).

## Source correspondence

* `sixIncircles.tex`:
  - Section 2 (`Notation`, lines 109–127) and Figure
  - Section 7 unlabelled theorem (lines 633–635) and Theorem
    (lines 666–670).

## Formalization Notes

None.
-/

public section

namespace Affine.Simplex
export PaperLib.Affine.Simplex (barycentricCoord barycentricCoord_pos_of_mem_interior
  barycentricCoord_lt_one_of_mem_interior barycentricCoord_points sum_barycentricCoord_eq_one
  barycentricCoord_affineCombination replaceVertex replaceVertex_points_self
  replaceVertex_points_of_ne notMem_affineSpan_faceOpposite_of_barycentric
  notMem_affineSpan_faceOpposite_lineMap volume_replaceVertex_of_pos volume_replaceVertex_lineMap
  cevianPoint cevianPoint_def cevianPoint_mem_affineSpan_faceOpposite lineMap_cevianPoint_self
  cevianPoint_unique)
end Affine.Simplex

namespace Papers.arxiv_1908_02151

open Affine Affine.Simplex EuclideanGeometry

section TriangleBasics

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- The semiperimeter `(AB + BC + CA) / 2` of a Euclidean triangle `t`. -/
noncomputable def semiperimeter (t : Affine.Triangle ℝ P) : ℝ :=
  (dist (t.points 0) (t.points 1) + dist (t.points 1) (t.points 2) +
    dist (t.points 2) (t.points 0)) / 2

/-- Definitional unfolding of `semiperimeter`. -/
theorem semiperimeter_def (t : Affine.Triangle ℝ P) :
    semiperimeter t =
      (dist (t.points 0) (t.points 1) + dist (t.points 1) (t.points 2) +
        dist (t.points 2) (t.points 0)) / 2 := by
  unfold semiperimeter
  rfl

/-- Twice the semiperimeter of a triangle `t` equals the sum of its three side lengths. -/
theorem two_mul_semiperimeter (t : Affine.Triangle ℝ P) :
    2 * semiperimeter t =
      dist (t.points 0) (t.points 1) + dist (t.points 1) (t.points 2) +
        dist (t.points 2) (t.points 0) := by
  rw [semiperimeter_def]
  ring

/-- The sum of the lengths of the three opposite faces of a triangle equals twice its
semiperimeter. -/
theorem sum_faceOpposite_volume_eq_two_mul_semiperimeter (t : Affine.Triangle ℝ P) :
    (∑ i : Fin 3, (t.faceOpposite i).volume) = 2 * semiperimeter t := by
  rw [Fin.sum_univ_three, two_mul_semiperimeter]
  simp only [volume_eq_dist, faceOpposite_point_eq_point_succAbove, Fin.cast_eq_self,
    Fin.succAbove]
  simp [dist_comm (t.points 0) (t.points 2)]
  ring

/-- The semiperimeter of any nondegenerate triangle is strictly positive. -/
theorem semiperimeter_pos (t : Affine.Triangle ℝ P) : 0 < semiperimeter t := by
  have h01 : 0 < dist (t.points 0) (t.points 1) :=
    dist_pos.mpr (t.independent.injective.ne (by decide))
  have h12 : 0 ≤ dist (t.points 1) (t.points 2) := dist_nonneg
  have h20 : 0 ≤ dist (t.points 2) (t.points 0) := dist_nonneg
  rw [semiperimeter_def]
  linarith

/-- The inradius of any Euclidean triangle equals its area divided by its semiperimeter:
`r = K / s`. -/
theorem inradius_eq_volume_div_semiperimeter (t : Affine.Triangle ℝ P) :
    t.inradius = t.volume / semiperimeter t := by
  rw [t.inradius_eq_mul_volume_div_sum_faceVolume,
    sum_faceOpposite_volume_eq_two_mul_semiperimeter]
  have hs : semiperimeter t ≠ 0 := (semiperimeter_pos t).ne'
  simp only [Nat.cast_ofNat]
  field_simp [hs]

/-- The reciprocal of the inradius of any Euclidean triangle equals `s / K`. -/
theorem inv_inradius_eq_semiperimeter_div_volume (t : Affine.Triangle ℝ P) :
    (t.inradius)⁻¹ = semiperimeter t / t.volume := by
  rw [inradius_eq_volume_div_semiperimeter, inv_div]

end TriangleBasics

section CevianSubtriangles

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private noncomputable def apexReplacedTriangle (T : Affine.Triangle ℝ P) {M : P}
    (hM : M ∈ T.interior) (i : Fin 3) : Affine.Triangle ℝ P :=
  T.replaceVertex i M
    (T.notMem_affineSpan_faceOpposite_of_barycentric i
      (T.closedInterior_subset_affineSpan (T.interior_subset_closedInterior hM))
      (T.barycentricCoord_pos_of_mem_interior hM i).ne')

private lemma volume_apexReplacedTriangle (T : Affine.Triangle ℝ P) {M : P}
    (hM : M ∈ T.interior) (i : Fin 3) :
    (apexReplacedTriangle T hM i).volume = T.barycentricCoord M i * T.volume :=
  T.volume_replaceVertex_of_pos i M _
    (T.closedInterior_subset_affineSpan (T.interior_subset_closedInterior hM))
    (T.barycentricCoord_pos_of_mem_interior hM i)

private lemma cevianPoint_eq_lineMap_vertices (T : Affine.Triangle ℝ P) {M : P}
    (hM : M ∈ T.interior) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    T.cevianPoint M i =
      AffineMap.lineMap (T.points j) (T.points k)
        (T.barycentricCoord M k / (1 - T.barycentricCoord M i)) := by
  have hM_span : M ∈ affineSpan ℝ (Set.range T.points) :=
    T.closedInterior_subset_affineSpan (T.interior_subset_closedInterior hM)
  have hsum : ∑ t : Fin 3, T.barycentricCoord M t = 1 := T.sum_barycentricCoord_eq_one hM_span
  have hne : 1 - T.barycentricCoord M i ≠ 0 :=
    sub_ne_zero.mpr (T.barycentricCoord_lt_one_of_mem_interior hM i).ne'
  have hjk_sum : T.barycentricCoord M j + T.barycentricCoord M k = 1 - T.barycentricCoord M i := by
    rw [Fin.sum_univ_three] at hsum
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hjk <;> dsimp <;> linarith
  rw [T.cevianPoint_def M i,
    ← Finset.univ.affineCombination_affineCombinationLineMapWeights T.points
      (Finset.mem_univ j) (Finset.mem_univ k)
      (T.barycentricCoord M k / (1 - T.barycentricCoord M i))]
  congr 1
  ext t
  have ht : t = i ∨ t = j ∨ t = k := by
    fin_cases t <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hjk ⊢
  rcases ht with rfl | rfl | rfl
  · simp [hij, hik]
  · rw [ite_eq_right hij.symm, Finset.affineCombinationLineMapWeights_apply_left hjk]
    field_simp [hne]
    linarith
  · rw [ite_eq_right hik.symm, Finset.affineCombinationLineMapWeights_apply_right hjk]

private noncomputable def cevianWingTriangle (T : Affine.Triangle ℝ P) {M : P}
    (hM : M ∈ T.interior) (i : Fin 3) {j k : Fin 3} (hjk : j ≠ k) :
    Affine.Triangle ℝ P :=
  let sA := apexReplacedTriangle T hM i
  let c := T.barycentricCoord M k / (1 - T.barycentricCoord M i)
  have hc : c ≠ 0 := (div_pos (T.barycentricCoord_pos_of_mem_interior hM k)
    (sub_pos.mpr (T.barycentricCoord_lt_one_of_mem_interior hM i))).ne'
  sA.replaceVertex k (AffineMap.lineMap (sA.points j) (sA.points k) c)
    (sA.notMem_affineSpan_faceOpposite_lineMap hjk hc)

private lemma volume_cevianWingTriangle (T : Affine.Triangle ℝ P) {M : P}
    (hM : M ∈ T.interior) (i : Fin 3) {j k : Fin 3} (hjk : j ≠ k) :
    (cevianWingTriangle T hM i hjk).volume =
      (T.barycentricCoord M i * T.barycentricCoord M k / (1 - T.barycentricCoord M i)) *
        T.volume := by
  let sA := apexReplacedTriangle T hM i
  let c := T.barycentricCoord M k / (1 - T.barycentricCoord M i)
  have hc_pos : 0 < c := div_pos (T.barycentricCoord_pos_of_mem_interior hM k)
    (sub_pos.mpr (T.barycentricCoord_lt_one_of_mem_interior hM i))
  have hvol := sA.volume_replaceVertex_lineMap hjk hc_pos.ne'
  rw [cevianWingTriangle, hvol, abs_of_pos hc_pos, volume_apexReplacedTriangle]
  dsimp only [c]
  ring

private def triPerm (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Equiv.Perm (Fin 3) where
  toFun
    | 0 => a
    | 1 => b
    | 2 => c
  invFun t := if t = a then 0 else if t = b then 1 else 2
  left_inv t := by fin_cases t <;> simp [hab.symm, hac.symm, hbc.symm]
  right_inv t := by
    have ht : t = a ∨ t = b ∨ t = c := by
      fin_cases t <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at hab hac hbc ⊢
    rcases ht with rfl | rfl | rfl <;> simp [hab.symm, hac.symm, hbc.symm]

/-- First cevian subtriangle `T_1 = △BMD`, formed by `BP`, `AP`, and `BC`. -/
noncomputable def cevianSubtriangle1 (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    Affine.Triangle ℝ P :=
  (cevianWingTriangle T hM 0 (by decide : (1 : Fin 3) ≠ 2)).reindex
    (triPerm 1 0 2 (by decide) (by decide) (by decide))

/-- Second cevian subtriangle `T_2 = △MDC`, formed by `AP`, `CP`, and `BC`. -/
noncomputable def cevianSubtriangle2 (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    Affine.Triangle ℝ P :=
  (cevianWingTriangle T hM 0 (by decide : (2 : Fin 3) ≠ 1)).reindex
    (triPerm 0 1 2 (by decide) (by decide) (by decide))

/-- Third cevian subtriangle `T_3 = △CME`, formed by `BP`, `CP`, and `CA`. -/
noncomputable def cevianSubtriangle3 (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    Affine.Triangle ℝ P :=
  (cevianWingTriangle T hM 1 (by decide : (2 : Fin 3) ≠ 0)).reindex
    (triPerm 2 1 0 (by decide) (by decide) (by decide))

/-- Fourth cevian subtriangle `T_4 = △MEA`, formed by `AP`, `BP`, and `CA`. -/
noncomputable def cevianSubtriangle4 (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    Affine.Triangle ℝ P :=
  (cevianWingTriangle T hM 1 (by decide : (0 : Fin 3) ≠ 2)).reindex
    (triPerm 2 0 1 (by decide) (by decide) (by decide))

/-- Fifth cevian subtriangle `T_5 = △AMF`, formed by `AP`, `CP`, and `AB`. -/
noncomputable def cevianSubtriangle5 (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    Affine.Triangle ℝ P :=
  (cevianWingTriangle T hM 2 (by decide : (0 : Fin 3) ≠ 1)).reindex
    (triPerm 0 2 1 (by decide) (by decide) (by decide))

/-- Sixth cevian subtriangle `T_6 = △MFB`, formed by `BP`, `CP`, and `AB`. -/
noncomputable def cevianSubtriangle6 (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    Affine.Triangle ℝ P :=
  (cevianWingTriangle T hM 2 (by decide : (1 : Fin 3) ≠ 0)).reindex
    (triPerm 1 2 0 (by decide) (by decide) (by decide))

private lemma cevianWingTriangle_points (T : Affine.Triangle ℝ P) {M : P}
    (hM : M ∈ T.interior) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (cevianWingTriangle T hM i hjk).points i = M ∧
    (cevianWingTriangle T hM i hjk).points j = T.points j ∧
    (cevianWingTriangle T hM i hjk).points k = T.cevianPoint M i := by
  dsimp only [cevianWingTriangle]
  refine ⟨?_, ?_, ?_⟩
  · rw [replaceVertex_points_of_ne _ _ _ _ hik, apexReplacedTriangle, replaceVertex_points_self]
  · rw [replaceVertex_points_of_ne _ _ _ _ hjk, apexReplacedTriangle,
      replaceVertex_points_of_ne _ _ _ _ hij.symm]
  · rw [replaceVertex_points_self, apexReplacedTriangle,
      replaceVertex_points_of_ne _ _ _ _ hij.symm, replaceVertex_points_of_ne _ _ _ _ hik.symm,
      cevianPoint_eq_lineMap_vertices T hM hij hik hjk]

/-- Vertices of `T_1` are `(B, M, D)`. -/
@[simp]
theorem cevianSubtriangle1_points (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    (cevianSubtriangle1 T hM).points 0 = T.points 1 ∧
    (cevianSubtriangle1 T hM).points 1 = M ∧
    (cevianSubtriangle1 T hM).points 2 = T.cevianPoint M 0 := by
  obtain ⟨h0, h1, h2⟩ := cevianWingTriangle_points T hM
    (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
  simp only [cevianSubtriangle1, reindex_points, Function.comp_apply, triPerm]
  exact ⟨h1, h0, h2⟩

/-- Vertices of `T_2` are `(M, D, C)`. -/
@[simp]
theorem cevianSubtriangle2_points (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    (cevianSubtriangle2 T hM).points 0 = M ∧
    (cevianSubtriangle2 T hM).points 1 = T.cevianPoint M 0 ∧
    (cevianSubtriangle2 T hM).points 2 = T.points 2 := by
  obtain ⟨h0, h2, h1⟩ := cevianWingTriangle_points T hM
    (by decide : (0 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 1)
  simp only [cevianSubtriangle2, reindex_points, Function.comp_apply, triPerm]
  exact ⟨h0, h1, h2⟩

/-- Vertices of `T_3` are `(C, M, E)`. -/
@[simp]
theorem cevianSubtriangle3_points (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    (cevianSubtriangle3 T hM).points 0 = T.points 2 ∧
    (cevianSubtriangle3 T hM).points 1 = M ∧
    (cevianSubtriangle3 T hM).points 2 = T.cevianPoint M 1 := by
  obtain ⟨h1, h2, h0⟩ := cevianWingTriangle_points T hM
    (by decide : (1 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 0)
  simp only [cevianSubtriangle3, reindex_points, Function.comp_apply, triPerm]
  exact ⟨h2, h1, h0⟩

/-- Vertices of `T_4` are `(M, E, A)`. -/
@[simp]
theorem cevianSubtriangle4_points (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    (cevianSubtriangle4 T hM).points 0 = M ∧
    (cevianSubtriangle4 T hM).points 1 = T.cevianPoint M 1 ∧
    (cevianSubtriangle4 T hM).points 2 = T.points 0 := by
  obtain ⟨h1, h0, h2⟩ := cevianWingTriangle_points T hM
    (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2)
  simp only [cevianSubtriangle4, reindex_points, Function.comp_apply, Equiv.symm_mk,
    Equiv.coe_fn_mk, triPerm]
  simp only [Fin.reduceEq, ↓reduceIte]
  exact ⟨h1, h2, h0⟩

/-- Vertices of `T_5` are `(A, M, F)`. -/
@[simp]
theorem cevianSubtriangle5_points (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    (cevianSubtriangle5 T hM).points 0 = T.points 0 ∧
    (cevianSubtriangle5 T hM).points 1 = M ∧
    (cevianSubtriangle5 T hM).points 2 = T.cevianPoint M 2 := by
  obtain ⟨h2, h0, h1⟩ := cevianWingTriangle_points T hM
    (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 1)
  simp only [cevianSubtriangle5, reindex_points, Function.comp_apply, Equiv.symm_mk,
    Equiv.coe_fn_mk, triPerm]
  exact ⟨h0, h2, h1⟩

/-- Vertices of `T_6` are `(M, F, B)`. -/
@[simp]
theorem cevianSubtriangle6_points (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    (cevianSubtriangle6 T hM).points 0 = M ∧
    (cevianSubtriangle6 T hM).points 1 = T.cevianPoint M 2 ∧
    (cevianSubtriangle6 T hM).points 2 = T.points 1 := by
  obtain ⟨h2, h1, h0⟩ := cevianWingTriangle_points T hM
    (by decide : (2 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 0)
  simp only [cevianSubtriangle6, reindex_points, Function.comp_apply, Equiv.symm_mk,
    Equiv.coe_fn_mk, triPerm]
  simp only [Fin.reduceEq, ↓reduceIte]
  exact ⟨h2, h0, h1⟩

/-- Inradius `r_1` of the first cevian subtriangle `T_1`. -/
noncomputable def subInradius1 (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) : ℝ :=
  (cevianSubtriangle1 T hM).inradius

/-- Inradius `r_2` of the second cevian subtriangle `T_2`. -/
noncomputable def subInradius2 (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) : ℝ :=
  (cevianSubtriangle2 T hM).inradius

/-- Inradius `r_3` of the third cevian subtriangle `T_3`. -/
noncomputable def subInradius3 (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) : ℝ :=
  (cevianSubtriangle3 T hM).inradius

/-- Inradius `r_4` of the fourth cevian subtriangle `T_4`. -/
noncomputable def subInradius4 (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) : ℝ :=
  (cevianSubtriangle4 T hM).inradius

/-- Inradius `r_5` of the fifth cevian subtriangle `T_5`. -/
noncomputable def subInradius5 (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) : ℝ :=
  (cevianSubtriangle5 T hM).inradius

/-- Inradius `r_6` of the sixth cevian subtriangle `T_6`. -/
noncomputable def subInradius6 (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) : ℝ :=
  (cevianSubtriangle6 T hM).inradius

/-- Semiperimeter `s_1` of the first cevian subtriangle `T_1`. -/
noncomputable def subSemiperimeter1 (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) : ℝ :=
  semiperimeter (cevianSubtriangle1 T hM)

/-- Semiperimeter `s_2` of the second cevian subtriangle `T_2`. -/
noncomputable def subSemiperimeter2 (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) : ℝ :=
  semiperimeter (cevianSubtriangle2 T hM)

/-- Semiperimeter `s_3` of the third cevian subtriangle `T_3`. -/
noncomputable def subSemiperimeter3 (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) : ℝ :=
  semiperimeter (cevianSubtriangle3 T hM)

/-- Semiperimeter `s_4` of the fourth cevian subtriangle `T_4`. -/
noncomputable def subSemiperimeter4 (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) : ℝ :=
  semiperimeter (cevianSubtriangle4 T hM)

/-- Semiperimeter `s_5` of the fifth cevian subtriangle `T_5`. -/
noncomputable def subSemiperimeter5 (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) : ℝ :=
  semiperimeter (cevianSubtriangle5 T hM)

/-- Semiperimeter `s_6` of the sixth cevian subtriangle `T_6`. -/
noncomputable def subSemiperimeter6 (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) : ℝ :=
  semiperimeter (cevianSubtriangle6 T hM)

/-- Circumradius `R_1` of the first cevian subtriangle `T_1`. -/
noncomputable def subCircumradius1 (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) : ℝ :=
  (cevianSubtriangle1 T hM).circumradius

/-- Circumradius `R_2` of the second cevian subtriangle `T_2`. -/
noncomputable def subCircumradius2 (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) : ℝ :=
  (cevianSubtriangle2 T hM).circumradius

/-- Circumradius `R_3` of the third cevian subtriangle `T_3`. -/
noncomputable def subCircumradius3 (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) : ℝ :=
  (cevianSubtriangle3 T hM).circumradius

/-- Circumradius `R_4` of the fourth cevian subtriangle `T_4`. -/
noncomputable def subCircumradius4 (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) : ℝ :=
  (cevianSubtriangle4 T hM).circumradius

/-- Circumradius `R_5` of the fifth cevian subtriangle `T_5`. -/
noncomputable def subCircumradius5 (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) : ℝ :=
  (cevianSubtriangle5 T hM).circumradius

/-- Circumradius `R_6` of the sixth cevian subtriangle `T_6`. -/
noncomputable def subCircumradius6 (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) : ℝ :=
  (cevianSubtriangle6 T hM).circumradius

/-- Area `K_1` of the first cevian subtriangle `T_1`. -/
noncomputable def subArea1 (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) : ℝ :=
  (cevianSubtriangle1 T hM).volume

/-- Area `K_2` of the second cevian subtriangle `T_2`. -/
noncomputable def subArea2 (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) : ℝ :=
  (cevianSubtriangle2 T hM).volume

/-- Area `K_3` of the third cevian subtriangle `T_3`. -/
noncomputable def subArea3 (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) : ℝ :=
  (cevianSubtriangle3 T hM).volume

/-- Area `K_4` of the fourth cevian subtriangle `T_4`. -/
noncomputable def subArea4 (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) : ℝ :=
  (cevianSubtriangle4 T hM).volume

/-- Area `K_5` of the fifth cevian subtriangle `T_5`. -/
noncomputable def subArea5 (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) : ℝ :=
  (cevianSubtriangle5 T hM).volume

/-- Area `K_6` of the sixth cevian subtriangle `T_6`. -/
noncomputable def subArea6 (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) : ℝ :=
  (cevianSubtriangle6 T hM).volume

/-- Barycentric formula `K_1 = (λ_0 * λ_2 / (1 - λ_0)) * K`. -/
theorem subArea1_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    subArea1 T hM =
      (T.barycentricCoord M 0 * T.barycentricCoord M 2 / (1 - T.barycentricCoord M 0)) *
        T.volume := by
  rw [subArea1, cevianSubtriangle1, volume_reindex, volume_cevianWingTriangle]

/-- Barycentric formula `K_2 = (λ_0 * λ_1 / (1 - λ_0)) * K`. -/
theorem subArea2_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    subArea2 T hM =
      (T.barycentricCoord M 0 * T.barycentricCoord M 1 / (1 - T.barycentricCoord M 0)) *
        T.volume := by
  rw [subArea2, cevianSubtriangle2, volume_reindex, volume_cevianWingTriangle]

/-- Barycentric formula `K_3 = (λ_1 * λ_0 / (1 - λ_1)) * K`. -/
theorem subArea3_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    subArea3 T hM =
      (T.barycentricCoord M 1 * T.barycentricCoord M 0 / (1 - T.barycentricCoord M 1)) *
        T.volume := by
  rw [subArea3, cevianSubtriangle3, volume_reindex, volume_cevianWingTriangle]

/-- Barycentric formula `K_4 = (λ_1 * λ_2 / (1 - λ_1)) * K`. -/
theorem subArea4_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    subArea4 T hM =
      (T.barycentricCoord M 1 * T.barycentricCoord M 2 / (1 - T.barycentricCoord M 1)) *
        T.volume := by
  rw [subArea4, cevianSubtriangle4, volume_reindex, volume_cevianWingTriangle]

/-- Barycentric formula `K_5 = (λ_2 * λ_1 / (1 - λ_2)) * K`. -/
theorem subArea5_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    subArea5 T hM =
      (T.barycentricCoord M 2 * T.barycentricCoord M 1 / (1 - T.barycentricCoord M 2)) *
        T.volume := by
  rw [subArea5, cevianSubtriangle5, volume_reindex, volume_cevianWingTriangle]

/-- Barycentric formula `K_6 = (λ_2 * λ_0 / (1 - λ_2)) * K`. -/
theorem subArea6_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    subArea6 T hM =
      (T.barycentricCoord M 2 * T.barycentricCoord M 0 / (1 - T.barycentricCoord M 2)) *
        T.volume := by
  rw [subArea6, cevianSubtriangle6, volume_reindex, volume_cevianWingTriangle]

/-- Positivity of `K_1, ..., K_6` for any interior point `M ∈ T.interior`. -/
theorem subArea_pos (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    0 < subArea1 T hM ∧ 0 < subArea2 T hM ∧ 0 < subArea3 T hM ∧
    0 < subArea4 T hM ∧ 0 < subArea5 T hM ∧ 0 < subArea6 T hM :=
  ⟨(cevianSubtriangle1 T hM).volume_pos, (cevianSubtriangle2 T hM).volume_pos,
   (cevianSubtriangle3 T hM).volume_pos, (cevianSubtriangle4 T hM).volume_pos,
   (cevianSubtriangle5 T hM).volume_pos, (cevianSubtriangle6 T hM).volume_pos⟩

/-- Positivity of `r_1, ..., r_6` for any interior point `M ∈ T.interior`. -/
theorem subInradius_pos (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    0 < subInradius1 T hM ∧ 0 < subInradius2 T hM ∧ 0 < subInradius3 T hM ∧
    0 < subInradius4 T hM ∧ 0 < subInradius5 T hM ∧ 0 < subInradius6 T hM :=
  ⟨(cevianSubtriangle1 T hM).inradius_pos, (cevianSubtriangle2 T hM).inradius_pos,
   (cevianSubtriangle3 T hM).inradius_pos, (cevianSubtriangle4 T hM).inradius_pos,
   (cevianSubtriangle5 T hM).inradius_pos, (cevianSubtriangle6 T hM).inradius_pos⟩

/-- **Section 7 (Unlabelled Theorem)**: For any point `M` in the interior of `△ABC`,
the products of alternating subtriangle areas are equal: `K_1 * K_3 * K_5 = K_2 * K_4 * K_6`. -/
theorem prod_odd_subArea_eq_prod_even (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    subArea1 T hM * subArea3 T hM * subArea5 T hM =
      subArea2 T hM * subArea4 T hM * subArea6 T hM := by
  rw [subArea1_eq, subArea2_eq, subArea3_eq, subArea4_eq, subArea5_eq, subArea6_eq]
  ring

/-- **Section 7**: For any point `M` in the interior of `△ABC`,
the alternating sums of reciprocals of the subtriangle areas are equal:
`1 / K_1 + 1 / K_3 + 1 / K_5 = 1 / K_2 + 1 / K_4 + 1 / K_6`. -/
theorem sum_inv_odd_subArea_eq_sum_inv_even (T : Affine.Triangle ℝ P) {M : P}
    (hM : M ∈ T.interior) :
    1 / subArea1 T hM + 1 / subArea3 T hM + 1 / subArea5 T hM =
      1 / subArea2 T hM + 1 / subArea4 T hM + 1 / subArea6 T hM := by
  have hM_span : M ∈ affineSpan ℝ (Set.range T.points) :=
    T.closedInterior_subset_affineSpan (T.interior_subset_closedInterior hM)
  have hsum : T.barycentricCoord M 0 + T.barycentricCoord M 1 + T.barycentricCoord M 2 = 1 := by
    simpa [Fin.sum_univ_three] using T.sum_barycentricCoord_eq_one hM_span
  have hl0 : T.barycentricCoord M 0 ≠ 0 := (T.barycentricCoord_pos_of_mem_interior hM 0).ne'
  have hl1 : T.barycentricCoord M 1 ≠ 0 := (T.barycentricCoord_pos_of_mem_interior hM 1).ne'
  have hl2 : T.barycentricCoord M 2 ≠ 0 := (T.barycentricCoord_pos_of_mem_interior hM 2).ne'
  have hK : T.volume ≠ 0 := T.volume_pos.ne'
  have h0 : T.barycentricCoord M 0 = 1 - T.barycentricCoord M 1 - T.barycentricCoord M 2 := by
    linarith
  rw [subArea1_eq, subArea2_eq, subArea3_eq, subArea4_eq, subArea5_eq, subArea6_eq]
  field_simp [hl0, hl1, hl2, hK]
  rw [h0]
  ring

end CevianSubtriangles

end Papers.arxiv_1908_02151
