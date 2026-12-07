module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Zander, Jürgen Beyerer, "The Mueller
   matrix cone and its application to filtering", arXiv:1910.12653 (v2),
   https://arxiv.org/abs/1910.12653v2. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import Mathlib.Analysis.Complex.Circle
public import Papers.arxiv_1910_12653.OptimalFiltering

import PaperLib.Analysis.Matrix.Cholesky
import TauCeti.Analysis.Matrix.GramFactorization.Uniqueness
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Complex.Conjugation
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Geometry of the Hermitian Semidefinite and Mueller Cones (Zander–Beyerer, Section 4)

Formalizes Section 4 (*Geometry of the semidefinite cone*) of *The Mueller matrix cone and its
application to filtering* (`arXiv:1910.12653v2`):

- **Convex cone, interior, and boundary (L342–348)**: closure under positive linear combinations,
  bundled `muellerProperCone : ProperCone ℝ (Matrix (Fin 4) (Fin 4) ℝ)`, interior (`PosDef`) and
  boundary/frontier (singular `PosSemidef`) characterizations.
- **Affine-invariant Riemannian metric & geometric mean (L348, L383–384, L415–433)**:
  `riemannianMetricPSD` (`Re Tr(P⁻¹ U P⁻¹ V)`) and `muellerRiemannianMetric` on the cone interior
  (bilinearity, symmetry, strict positivity, congruence invariance) and `muellerGeometricMean` via
  `TauCeti.geometricMean`.
- **Rank-`k` outer-product factorization, `U(k)` quotient & Cholesky uniqueness (L369–387)**:
  `Y * Yᴴ` rank preservation, existence of full-rank `4 × k` factor `Y` for rank-`k` Mueller/PSD
  matrices, unitary equivalence `Y * Yᴴ = Y' * Y'ᴴ ↔ ∃ U ∈ U(k), Y' = Y * U`, positive-definite
  Cholesky existence and uniqueness (`posDef_existsUnique_cholesky` and `bijOn_cholesky_posDef`),
  real dimension `8 * k - k ^ 2` (`7` for `k = 1`, `16` for `k = 4`), and unique `k = 1` phase
  representative.
- **Rank stratification & product structure (L392–400)**: disjoint partition of `muellerCone` into
  `{0}` and rank-`k` (`1 ≤ k ≤ 4`) strata, and exact bijection (`Equiv`) between
  rank-1-plus-positive-depolariser Mueller matrices and `{P // IsNonDepolarising P ∧ P ≠ 0} × ℝ₊`.
- **Quadratic homogeneous map `F` & physical witnesses (L402–412)**: `realToComplexMat` and
  `quadraticMuellerMap`, degree-2 homogeneity, exact `(0, 0)` formula `(1 / 2) * ‖x‖²`,
  normalization onto `normalizedMuellerSet`, and concrete physical Mueller witnesses
  (`idealDepolariser 2`, `1`, `1 + idealDepolariser 2`).
-/

noncomputable section

namespace Papers.arxiv_1910_12653

public section

open Matrix Complex Module
open scoped ComplexConjugate ComplexOrder Matrix.Norms.Frobenius MatrixOrder

/-! ### 1. Convex Cone Structure, Interior, and Boundary -/

theorem posDef_smul_add_smul {n : Type*} [Finite n] {H₁ H₂ : Matrix n n ℂ}
    (hH₁ : H₁.PosDef) (hH₂ : H₂.PosDef) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (α • H₁ + β • H₂).PosDef := by
  let : Fintype n := Fintype.ofFinite n
  have hHerm : (α • H₁ + β • H₂).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, RCLike.star_def, starRingEnd_apply, star_trivial,
      starRingEnd_apply, star_trivial, hH₁.isHermitian.eq, hH₂.isHermitian.eq]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
    Matrix.smul_mulVec, dotProduct_smul]
  have h1 : (0 : ℂ) < (α : ℂ) * (star x ⬝ᵥ H₁ *ᵥ x) := by
    have hαc : (0 : ℂ) < (α : ℂ) := RCLike.ofReal_pos.mpr hα
    exact mul_pos hαc (hH₁.dotProduct_mulVec_pos hx)
  have h2 : (0 : ℂ) < (β : ℂ) * (star x ⬝ᵥ H₂ *ᵥ x) := by
    have hβc : (0 : ℂ) < (β : ℂ) := RCLike.ofReal_pos.mpr hβ
    exact mul_pos hβc (hH₂.dotProduct_mulVec_pos hx)
  simpa [Complex.real_smul, smul_eq_mul] using add_pos h1 h2

theorem posSemidef_smul_add_smul {n : Type*} [Finite n] {H₁ H₂ : Matrix n n ℂ}
    (hH₁ : H₁.PosSemidef) (hH₂ : H₂.PosSemidef) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (α • H₁ + β • H₂).PosSemidef := by
  let : Fintype n := Fintype.ofFinite n
  exact (hH₁.smul hα).add (hH₂.smul hβ)

theorem isMuellerMatrix_smul_add_smul {M₁ M₂ : Matrix (Fin 4) (Fin 4) ℝ}
    (hM₁ : IsMuellerMatrix M₁) (hM₂ : IsMuellerMatrix M₂) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) : IsMuellerMatrix (α • M₁ + β • M₂) := by
  rw [isMuellerMatrix_iff_posSemidef] at hM₁ hM₂ ⊢
  rw [map_add, map_smul, map_smul]
  exact posSemidef_smul_add_smul hM₁ hM₂ hα hβ

/-- The cone of physical `4 × 4` Mueller matrices bundled as a closed convex `ProperCone ℝ M₄(ℝ)`.
-/
def muellerProperCone : ProperCone ℝ (Matrix (Fin 4) (Fin 4) ℝ) where
  carrier := muellerCone
  add_mem' {M₁ M₂} h₁ h₂ := by
    change M₁ ∈ muellerCone at h₁
    change M₂ ∈ muellerCone at h₂
    change M₁ + M₂ ∈ muellerCone
    rw [mem_muellerCone_iff] at h₁ h₂ ⊢
    simpa only [one_smul] using isMuellerMatrix_smul_add_smul h₁ h₂ zero_le_one zero_le_one
  zero_mem' := by
    change (0 : Matrix (Fin 4) (Fin 4) ℝ) ∈ muellerCone
    rw [mem_muellerCone_iff, isMuellerMatrix_iff_posSemidef, map_zero]
    exact Matrix.PosSemidef.zero
  smul_mem' c {M} hM := by
    change M ∈ muellerCone at hM
    change (c : ℝ) • M ∈ muellerCone
    rw [mem_muellerCone_iff, isMuellerMatrix_iff_posSemidef] at hM ⊢
    rw [map_smul]
    exact hM.smul c.2
  isClosed' := by
    have hpre : muellerCone = cloudeTransformHermEquiv ⁻¹'
        (ProperCone.hermPsdCone (Fin 4) : Set (Matrix.HermFrobenius (Fin 4))) := by
      ext M
      rw [Set.mem_preimage, SetLike.mem_coe, ProperCone.mem_hermPsdCone_iff,
        cloudeTransformHermEquiv_apply, toMatrix_cloudeTransformHerm, mem_muellerCone_iff,
        isMuellerMatrix_iff_posSemidef]
    rw [hpre]
    exact (ProperCone.hermPsdCone (Fin 4)).isClosed.preimage cloudeTransformHermEquiv.continuous

@[simp]
theorem coe_muellerProperCone :
    (muellerProperCone : Set (Matrix (Fin 4) (Fin 4) ℝ)) = muellerCone := by
  rfl

theorem isClosed_muellerCone : IsClosed muellerCone :=
  muellerProperCone.isClosed

theorem frontier_hermPsdCone (n : Type*) [Fintype n] :
    frontier (ProperCone.hermPsdCone n : Set (Matrix.HermFrobenius n)) =
      {X : Matrix.HermFrobenius n | X.toMatrix.PosSemidef ∧ ¬X.toMatrix.PosDef} := by
  rw [(ProperCone.hermPsdCone n).isClosed.frontier_eq]
  ext X
  simp only [Set.mem_sdiff, SetLike.mem_coe, ProperCone.mem_hermPsdCone_iff,
    ProperCone.mem_interior_hermPsdCone_iff, Set.mem_ofPred_eq]

/-- **Interior of the Mueller cone** (Section 4, L347): `M ∈ interior muellerCone` iff
`cloudeTransform M` is positive definite. -/
theorem interior_muellerCone :
    interior muellerCone = {M : Matrix (Fin 4) (Fin 4) ℝ | (cloudeTransform M).PosDef} := by
  let e := cloudeTransformHermEquiv.toHomeomorph
  have hpre : muellerCone =
      e ⁻¹' (ProperCone.hermPsdCone (Fin 4) : Set (Matrix.HermFrobenius (Fin 4))) := by
    ext M
    simp only [e, Set.mem_preimage, LinearIsometryEquiv.coe_toHomeomorph,
      cloudeTransformHermEquiv_apply, SetLike.mem_coe, ProperCone.mem_hermPsdCone_iff,
      toMatrix_cloudeTransformHerm, mem_muellerCone_iff, isMuellerMatrix_iff_posSemidef]
  have hpre_int : interior (e ⁻¹' (ProperCone.hermPsdCone (Fin 4) :
      Set (Matrix.HermFrobenius (Fin 4)))) =
      e ⁻¹' interior (ProperCone.hermPsdCone (Fin 4) : Set (Matrix.HermFrobenius (Fin 4))) :=
    (e.preimage_interior _).symm
  rw [hpre, hpre_int]
  ext M
  simp only [e, Set.mem_preimage, LinearIsometryEquiv.coe_toHomeomorph,
    cloudeTransformHermEquiv_apply, ProperCone.mem_interior_hermPsdCone_iff,
    toMatrix_cloudeTransformHerm, Set.mem_ofPred_eq]

theorem mem_interior_muellerCone_iff {M : Matrix (Fin 4) (Fin 4) ℝ} :
    M ∈ interior muellerCone ↔ (cloudeTransform M).PosDef := by
  rw [interior_muellerCone, Set.mem_ofPred_eq]

/-- **Boundary (`frontier`) of the Mueller cone** (Section 4, L347): singular positive
semidefinite coherency matrices. -/
theorem frontier_muellerCone :
    frontier muellerCone =
      {M : Matrix (Fin 4) (Fin 4) ℝ |
        (cloudeTransform M).PosSemidef ∧ ¬(cloudeTransform M).PosDef} := by
  rw [isClosed_muellerCone.frontier_eq, interior_muellerCone]
  ext M
  simp only [Set.mem_sdiff, mem_muellerCone_iff, isMuellerMatrix_iff_posSemidef, Set.mem_ofPred_eq]

theorem mem_frontier_muellerCone_iff_det_eq_zero {M : Matrix (Fin 4) (Fin 4) ℝ} :
    M ∈ frontier muellerCone ↔ IsMuellerMatrix M ∧ (cloudeTransform M).det = 0 := by
  rw [frontier_muellerCone, Set.mem_ofPred_eq, isMuellerMatrix_iff_posSemidef]
  refine ⟨fun ⟨hPSD, hnot⟩ ↦ ⟨hPSD, ?_⟩, fun ⟨hPSD, hdet⟩ ↦ ⟨hPSD, ?_⟩⟩
  · by_contra hne
    exact hnot (hPSD.posDef_iff_det_ne_zero.mpr hne)
  · intro hPD
    exact absurd hdet (hPSD.posDef_iff_det_ne_zero.mp hPD)

/-! ### 2. Affine-Invariant Riemannian Metric Tensor and Geometric Mean -/

/-- Affine-invariant Riemannian metric tensor `g_P(U, V) = Re Tr(P⁻¹ U P⁻¹ V)` on the open cone
of `n × n` Hermitian positive definite matrices (Section 4, L348, L383–384). -/
@[irreducible]
def riemannianMetricPSD {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℂ) (U V : Matrix.HermFrobenius n) : ℝ :=
  ((P⁻¹ * U.toMatrix * P⁻¹ * V.toMatrix).trace).re

theorem riemannianMetricPSD_apply {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℂ) (U V : Matrix.HermFrobenius n) :
    riemannianMetricPSD P U V = ((P⁻¹ * U.toMatrix * P⁻¹ * V.toMatrix).trace).re := by
  unfold riemannianMetricPSD
  rfl

theorem riemannianMetricPSD_one {n : Type*} [Fintype n] [DecidableEq n]
    (U V : Matrix.HermFrobenius n) :
    riemannianMetricPSD (1 : Matrix n n ℂ) U V = inner ℝ U V := by
  simp only [riemannianMetricPSD_apply, inv_one, Matrix.one_mul, Matrix.mul_one]
  exact (Matrix.HermFrobenius.inner_eq_re_trace_mul U V).symm

theorem riemannianMetricPSD_symm {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : P.PosDef) (U V : Matrix.HermFrobenius n) :
    riemannianMetricPSD P U V = riemannianMetricPSD P V U := by
  simp only [riemannianMetricPSD_apply]
  have hPinv : P⁻¹.IsHermitian := hP.inv.isHermitian
  have hconj : star (P⁻¹ * U.toMatrix * P⁻¹ * V.toMatrix).trace =
      (P⁻¹ * V.toMatrix * P⁻¹ * U.toMatrix).trace := by
    rw [← Matrix.trace_conjTranspose]
    simp only [Matrix.conjTranspose_mul, hPinv.eq, U.conjTranspose_toMatrix,
      V.conjTranspose_toMatrix, ← Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]
    simp only [← Matrix.mul_assoc]
  have hre : (star (P⁻¹ * U.toMatrix * P⁻¹ * V.toMatrix).trace).re =
      ((P⁻¹ * U.toMatrix * P⁻¹ * V.toMatrix).trace).re := Complex.conj_re _
  rw [← hre, hconj]

theorem riemannianMetricPSD_add_left {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℂ) (U₁ U₂ V : Matrix.HermFrobenius n) :
    riemannianMetricPSD P (U₁ + U₂) V =
      riemannianMetricPSD P U₁ V + riemannianMetricPSD P U₂ V := by
  simp only [riemannianMetricPSD_apply, map_add, Matrix.mul_add, Matrix.add_mul,
    Matrix.trace_add, Complex.add_re]

theorem riemannianMetricPSD_smul_left {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℂ) (r : ℝ) (U V : Matrix.HermFrobenius n) :
    riemannianMetricPSD P (r • U) V = r * riemannianMetricPSD P U V := by
  have hs : (r • U).toMatrix = (r : ℂ) • U.toMatrix := by
    rw [map_smul]; ext i j; simp [Complex.real_smul]
  simp only [riemannianMetricPSD_apply, hs, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, Complex.re_ofReal_mul]

theorem riemannianMetricPSD_add_right {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℂ) (U V₁ V₂ : Matrix.HermFrobenius n) :
    riemannianMetricPSD P U (V₁ + V₂) =
      riemannianMetricPSD P U V₁ + riemannianMetricPSD P U V₂ := by
  simp only [riemannianMetricPSD_apply, map_add, Matrix.mul_add, Matrix.trace_add, Complex.add_re]

theorem riemannianMetricPSD_smul_right {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℂ) (r : ℝ) (U V : Matrix.HermFrobenius n) :
    riemannianMetricPSD P U (r • V) = r * riemannianMetricPSD P U V := by
  have hs : (r • V).toMatrix = (r : ℂ) • V.toMatrix := by
    rw [map_smul]; ext i j; simp [Complex.real_smul]
  simp only [riemannianMetricPSD_apply, hs, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul]

theorem riemannianMetricPSD_pos {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : P.PosDef) {U : Matrix.HermFrobenius n} (hU : U ≠ 0) :
    0 < riemannianMetricPSD P U U := by
  have hPinv : P⁻¹.PosDef := hP.inv
  let R : Matrix n n ℂ := CFC.sqrt P⁻¹
  let W : Matrix n n ℂ := R * U.toMatrix * R
  have hW_herm : W.IsHermitian := Matrix.isHermitian_sqrt_mul_mul_sqrt P⁻¹ U.isHermitian_toMatrix
  let WH : Matrix.HermFrobenius n := Matrix.HermFrobenius.ofIsHermitian W hW_herm
  have htr : ((P⁻¹ * U.toMatrix * P⁻¹ * U.toMatrix).trace).re = ‖WH‖ ^ 2 := by
    have hcyc : (P⁻¹ * U.toMatrix * P⁻¹ * U.toMatrix).trace =
        (U.toMatrix * P⁻¹ * U.toMatrix * P⁻¹).trace := by
      rw [Matrix.trace_mul_comm]
      simp only [← Matrix.mul_assoc]
    have hsqrt := hPinv.posSemidef.trace_sqrt_mul_mul_sqrt_mul_self U.toMatrix
    rw [Matrix.HermFrobenius.norm_sq_eq_re_trace_sq, Matrix.HermFrobenius.toMatrix_ofIsHermitian,
      hcyc, ← hsqrt]
  have hR_unit : IsUnit R := by
    have hRR : R * R = P⁻¹ := CFC.sqrt_mul_sqrt_self P⁻¹ hPinv.posSemidef.nonneg
    have hdet : R.det * R.det ≠ 0 := by
      rw [← Matrix.det_mul, hRR]
      exact hPinv.det_pos.ne'
    exact (Matrix.isUnit_iff_isUnit_det R).mpr (Ne.isUnit (left_ne_zero_of_mul hdet))
  have hW_ne : WH ≠ 0 := by
    intro h0
    have hW0 : W = 0 := by
      simpa [WH] using congrArg Matrix.HermFrobenius.toMatrix h0
    rcases hR_unit with ⟨Ru, hRu⟩
    have hU0 : U.toMatrix = 0 := by
      have h1 : (↑Ru⁻¹ : Matrix n n ℂ) * W * (↑Ru⁻¹ : Matrix n n ℂ) = U.toMatrix := by
        dsimp [W]
        rw [← hRu]
        simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
        rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      rw [← h1, hW0, Matrix.mul_zero, Matrix.zero_mul]
    exact hU (Matrix.HermFrobenius.toMatrix_eq_zero_iff.mp hU0)
  rw [riemannianMetricPSD_apply, htr]
  exact sq_pos_of_pos (norm_pos_iff.mpr hW_ne)

theorem riemannianMetricPSD_congr {n : Type*} [Fintype n] [DecidableEq n]
    {P G : Matrix n n ℂ} (hP : P.PosDef) (hG : IsUnit G) (U V : Matrix.HermFrobenius n) :
    let GUG := Matrix.HermFrobenius.ofIsHermitian (G * U.toMatrix * Gᴴ)
      (Matrix.isHermitian_mul_mul_conjTranspose G U.isHermitian_toMatrix)
    let GVG := Matrix.HermFrobenius.ofIsHermitian (G * V.toMatrix * Gᴴ)
      (Matrix.isHermitian_mul_mul_conjTranspose G V.isHermitian_toMatrix)
    riemannianMetricPSD (G * P * Gᴴ) GUG GVG = riemannianMetricPSD P U V := by
  intro GUG GVG
  have hGdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  have hGh : IsUnit Gᴴ :=
    (Matrix.isUnit_iff_isUnit_det Gᴴ).mpr (by rw [Matrix.det_conjTranspose]; exact hGdet.star)
  have hPunit : IsUnit P := hP.isUnit
  have hGinv1 : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hGdet
  have hGinv2 : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hGdet
  have hGh_det : IsUnit Gᴴ.det := (Matrix.isUnit_iff_isUnit_det Gᴴ).mp hGh
  have hGhinv2 : Gᴴ * Gᴴ⁻¹ = 1 := Matrix.mul_nonsing_inv Gᴴ hGh_det
  have hinv : (G * P * Gᴴ)⁻¹ = Gᴴ⁻¹ * P⁻¹ * G⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc (G * P * Gᴴ) * (Gᴴ⁻¹ * P⁻¹ * G⁻¹)
        = G * P * (Gᴴ * Gᴴ⁻¹) * P⁻¹ * G⁻¹ := by simp only [Matrix.mul_assoc]
      _ = G * (P * P⁻¹) * G⁻¹ := by rw [hGhinv2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv P (Matrix.isUnit_iff_isUnit_det P |>.mp hPunit),
            Matrix.mul_one, hGinv2]
  simp only [riemannianMetricPSD_apply, GUG, GVG, Matrix.HermFrobenius.toMatrix_ofIsHermitian, hinv]
  have hprod : (Gᴴ⁻¹ * P⁻¹ * G⁻¹) * (G * U.toMatrix * Gᴴ) *
      (Gᴴ⁻¹ * P⁻¹ * G⁻¹) * (G * V.toMatrix * Gᴴ) =
      Gᴴ⁻¹ * (P⁻¹ * U.toMatrix * P⁻¹ * V.toMatrix) * Gᴴ := by
    calc (Gᴴ⁻¹ * P⁻¹ * G⁻¹) * (G * U.toMatrix * Gᴴ) *
          (Gᴴ⁻¹ * P⁻¹ * G⁻¹) * (G * V.toMatrix * Gᴴ)
        = Gᴴ⁻¹ * P⁻¹ * (G⁻¹ * G) * U.toMatrix * (Gᴴ * Gᴴ⁻¹) * P⁻¹ *
            (G⁻¹ * G) * V.toMatrix * Gᴴ := by simp only [Matrix.mul_assoc]
      _ = Gᴴ⁻¹ * (P⁻¹ * U.toMatrix * P⁻¹ * V.toMatrix) * Gᴴ := by
            rw [hGinv1, hGhinv2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [hprod, Matrix.trace_mul_cycle, hGhinv2, Matrix.one_mul]

/-- Induced affine-invariant Riemannian metric on the interior of `muellerCone` transferred via the
Cloude transform `T`. -/
@[irreducible]
def muellerRiemannianMetric (M U V : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  riemannianMetricPSD (cloudeTransform M) (cloudeTransformHerm U) (cloudeTransformHerm V)

theorem muellerRiemannianMetric_apply (M U V : Matrix (Fin 4) (Fin 4) ℝ) :
    muellerRiemannianMetric M U V =
      riemannianMetricPSD (cloudeTransform M) (cloudeTransformHerm U) (cloudeTransformHerm V) := by
  unfold muellerRiemannianMetric
  rfl

theorem muellerRiemannianMetric_pos {M U : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : M ∈ interior muellerCone) (hU : U ≠ 0) :
    0 < muellerRiemannianMetric M U U := by
  have hU' : cloudeTransformHerm U ≠ 0 := by
    intro h0
    exact hU (cloudeTransformHermEquiv.injective
      (by simpa [cloudeTransformHermEquiv_apply] using h0))
  rw [muellerRiemannianMetric_apply]
  exact riemannianMetricPSD_pos (mem_interior_muellerCone_iff.mp hM) hU'

theorem muellerRiemannianMetric_symm {M U V : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : M ∈ interior muellerCone) :
    muellerRiemannianMetric M U V = muellerRiemannianMetric M V U := by
  simp only [muellerRiemannianMetric_apply]
  exact riemannianMetricPSD_symm (mem_interior_muellerCone_iff.mp hM) _ _

/-- The Riemannian geometric mean `M₁ # M₂ = T⁻¹(T(M₁) # T(M₂))` of two Mueller matrices
(Section 4, L415–433). -/
def muellerGeometricMean (M₁ M₂ : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  invCloudeTransformHerm
    (Matrix.HermFrobenius.ofIsHermitian
      (TauCeti.geometricMean (cloudeTransform M₁) (cloudeTransform M₂))
      Matrix.isHermitian_geometricMean)

theorem cloudeTransform_muellerGeometricMean (M₁ M₂ : Matrix (Fin 4) (Fin 4) ℝ) :
    cloudeTransform (muellerGeometricMean M₁ M₂) =
      TauCeti.geometricMean (cloudeTransform M₁) (cloudeTransform M₂) := by
  rw [muellerGeometricMean, ← toMatrix_cloudeTransformHerm,
    cloudeTransformHerm_invCloudeTransformHerm, Matrix.HermFrobenius.toMatrix_ofIsHermitian]

theorem muellerGeometricMean_mem_interior {M₁ M₂ : Matrix (Fin 4) (Fin 4) ℝ}
    (hM₁ : M₁ ∈ interior muellerCone) (hM₂ : M₂ ∈ interior muellerCone) :
    muellerGeometricMean M₁ M₂ ∈ interior muellerCone := by
  rw [mem_interior_muellerCone_iff, cloudeTransform_muellerGeometricMean]
  have h1 : (cloudeTransform M₁).PosDef := mem_interior_muellerCone_iff.mp hM₁
  have h2 : (cloudeTransform M₂).PosDef := mem_interior_muellerCone_iff.mp hM₂
  have hinv_eq : Ring.inverse (cloudeTransform M₁)⁻¹ = cloudeTransform M₁ := by
    let u : (Matrix (Fin 4) (Fin 4) ℂ)ˣ := h1.isUnit.unit
    have hu : (u : Matrix (Fin 4) (Fin 4) ℂ) = cloudeTransform M₁ := rfl
    have hinv_u : (cloudeTransform M₁)⁻¹ = (u⁻¹ : (Matrix (Fin 4) (Fin 4) ℂ)ˣ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [← hu]
      exact u.mul_inv
    rw [hinv_u, Ring.inverse_unit, inv_inv, hu]
  have hpd := Matrix.PosDef.posDef_geometricMean_ringInverse h1.inv h2
  change (TauCeti.geometricMean (Ring.inverse (cloudeTransform M₁)⁻¹)
    (cloudeTransform M₂)).PosDef at hpd
  rwa [hinv_eq] at hpd

theorem cloudeTransform_muellerGeometricMean_le_half_add {M₁ M₂ : Matrix (Fin 4) (Fin 4) ℝ}
    (hM₁ : M₁ ∈ interior muellerCone) (hM₂ : M₂ ∈ interior muellerCone) :
    cloudeTransform (muellerGeometricMean M₁ M₂) ≤
      (1 / 2 : ℝ) • cloudeTransform (M₁ + M₂) := by
  rw [cloudeTransform_muellerGeometricMean, map_add]
  exact Matrix.PosDef.geometricMean_le_half_smul_add
    (mem_interior_muellerCone_iff.mp hM₁) (mem_interior_muellerCone_iff.mp hM₂)

/-! ### 3. Rank-`k` Factorization, `U(k)` Equivalence, Dimension `8k - k²`, and `k = 1` Phase -/

theorem posSemidef_and_rank_of_outer {n k : ℕ} (Y : Matrix (Fin n) (Fin k) ℂ) :
    (Y * Yᴴ).PosSemidef ∧ (Y * Yᴴ).rank = Y.rank :=
  ⟨Matrix.posSemidef_self_mul_conjTranspose Y, Matrix.rank_self_mul_conjTranspose Y⟩

private lemma isUnit_coe_unitary {n : ℕ} (U : unitaryGroup (Fin n) ℂ) :
    IsUnit (U : Matrix (Fin n) (Fin n) ℂ) := by
  refine ⟨⟨(U : Matrix (Fin n) (Fin n) ℂ), star (U : Matrix (Fin n) (Fin n) ℂ),
    Unitary.coe_mul_star_self U, Unitary.coe_star_mul_self U⟩, rfl⟩

/-- **Rank-`k` outer-product factorization** (Section 4, L369–371): every `n × n` complex
positive semidefinite matrix `H` of rank `k ≤ n` factors as `H = Y * Yᴴ` with `Y ∈ ℂ^{n × k}`
of full column rank `Y.rank = k`. -/
theorem exists_fullRank_factor_of_posSemidef_rank {n k : ℕ} (hk : k ≤ n)
    {H : Matrix (Fin n) (Fin n) ℂ} (hPSD : H.PosSemidef) (hrank : H.rank = k) :
    ∃ Y : Matrix (Fin n) (Fin k) ℂ, Y.rank = k ∧ H = Y * Yᴴ := by
  obtain ⟨U, a, ha, hH⟩ := exists_unitary_conj_diagonal_antitone hPSD.isHermitian
  let Um : Matrix (Fin n) (Fin n) ℂ := (U : Matrix (Fin n) (Fin n) ℂ)
  have hU_unit : IsUnit Um := isUnit_coe_unitary U
  have hU_det : IsUnit Um.det := (Matrix.isUnit_iff_isUnit_det Um).mp hU_unit
  have hUs_det : IsUnit (star Um).det := (Matrix.isUnit_iff_isUnit_det (star Um)).mp hU_unit.star
  have hdiag_psd : (diagonal fun i : Fin n ↦ (a i : ℂ)).PosSemidef := by
    have h1 : (star Um * diagonal (fun i : Fin n ↦ (a i : ℂ)) * Um).PosSemidef := hH ▸ hPSD
    exact (hU_unit.posSemidef_star_left_conjugate_iff).mp h1
  have ha_nn : ∀ i : Fin n, 0 ≤ a i := fun i ↦ by
    have h := (Matrix.posSemidef_diagonal_iff.mp hdiag_psd) i
    exact RCLike.ofReal_nonneg.mp h
  have hdiag_rank : (diagonal fun i : Fin n ↦ (a i : ℂ)).rank = k := by
    rw [← hrank, hH, Matrix.rank_mul_eq_left_of_isUnit_det Um _ hU_det,
      Matrix.rank_mul_eq_right_of_isUnit_det (star Um) _ hUs_det]
  have hcard : Fintype.card {i : Fin n // (a i : ℂ) ≠ 0} = k := by
    rwa [Matrix.rank_diagonal] at hdiag_rank
  have ha_zero_ge : ∀ i : Fin n, k ≤ (i : ℕ) → a i = 0 := fun i hi ↦ by
    by_contra hne
    have hsub : Finset.Iic i ⊆ Finset.univ.filter fun j : Fin n ↦ (a j : ℂ) ≠ 0 := by
      intro j hj
      rw [Finset.mem_Iic] at hj
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ j, ?_⟩
      have hpos : 0 < a j := lt_of_lt_of_le (lt_of_le_of_ne (ha_nn i) (Ne.symm hne)) (ha hj)
      exact Complex.ofReal_ne_zero.mpr hpos.ne'
    have hle := Finset.card_le_card hsub
    rw [Fin.card_Iic, ← Fintype.card_subtype, hcard] at hle
    omega
  let Y : Matrix (Fin n) (Fin k) ℂ := Matrix.of fun i j ↦
    star Um i ⟨j.1, lt_of_lt_of_le j.2 hk⟩ * (Real.sqrt (a ⟨j.1, lt_of_lt_of_le j.2 hk⟩) : ℂ)
  have hHY : H = Y * Yᴴ := by
    rw [hH]
    ext r c
    have hLHS : (star Um * diagonal (fun i : Fin n ↦ (a i : ℂ)) * Um) r c =
        ∑ i : Fin n, star Um r i * (a i : ℂ) * Um i c := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mul_diagonal]
    have hRHS : (Y * Yᴴ) r c =
        ∑ j : Fin k, star Um r ⟨j.1, lt_of_lt_of_le j.2 hk⟩ *
          (a ⟨j.1, lt_of_lt_of_le j.2 hk⟩ : ℂ) * Um ⟨j.1, lt_of_lt_of_le j.2 hk⟩ c := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Y, Matrix.of_apply, star_mul',
        RCLike.star_def, Complex.conj_ofReal]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hstar : starRingEnd ℂ (star Um c ⟨j.1, lt_of_lt_of_le j.2 hk⟩) =
          Um ⟨j.1, lt_of_lt_of_le j.2 hk⟩ c := by
        rw [← RCLike.star_def, star_eq_conjTranspose, Matrix.conjTranspose_apply, star_star]
      have hsq : ((Real.sqrt (a ⟨j.1, lt_of_lt_of_le j.2 hk⟩) : ℝ) : ℂ) *
          ((Real.sqrt (a ⟨j.1, lt_of_lt_of_le j.2 hk⟩) : ℝ) : ℂ) =
          (a ⟨j.1, lt_of_lt_of_le j.2 hk⟩ : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (ha_nn _)
      rw [hstar]
      calc star Um r ⟨j.1, lt_of_lt_of_le j.2 hk⟩ *
            (Real.sqrt (a ⟨j.1, lt_of_lt_of_le j.2 hk⟩) : ℂ) *
            (Um ⟨j.1, lt_of_lt_of_le j.2 hk⟩ c *
              (Real.sqrt (a ⟨j.1, lt_of_lt_of_le j.2 hk⟩) : ℂ))
          = star Um r ⟨j.1, lt_of_lt_of_le j.2 hk⟩ *
              ((Real.sqrt (a ⟨j.1, lt_of_lt_of_le j.2 hk⟩) : ℂ) *
                (Real.sqrt (a ⟨j.1, lt_of_lt_of_le j.2 hk⟩) : ℂ)) *
              Um ⟨j.1, lt_of_lt_of_le j.2 hk⟩ c := by ring
        _ = star Um r ⟨j.1, lt_of_lt_of_le j.2 hk⟩ *
              (a ⟨j.1, lt_of_lt_of_le j.2 hk⟩ : ℂ) * Um ⟨j.1, lt_of_lt_of_le j.2 hk⟩ c := by
            rw [hsq]
    rw [hLHS, hRHS]
    let f : Fin n → ℂ := fun i ↦ star Um r i * (a i : ℂ) * Um i c
    change ∑ i : Fin n, f i = ∑ j : Fin k, f ⟨j.1, lt_of_lt_of_le j.2 hk⟩
    have hsplit : ∑ i : Fin n, f i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), f i := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun i : Fin n ↦ (i : ℕ) < k) Finset.univ)]
      intro i _ hi
      rw [Finset.mem_filter, not_and] at hi
      have hge : k ≤ (i : ℕ) := Nat.le_of_not_lt (hi (Finset.mem_univ i))
      simp [f, ha_zero_ge i hge]
    rw [hsplit]
    refine Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  refine ⟨Y, ?_, hHY⟩
  rw [← Matrix.rank_self_mul_conjTranspose Y, ← hHY, hrank]

/-- **Unitary quotient equivalence** (Section 4, L372–376): `Y * Yᴴ = Y' * Y'ᴴ` if and only if
`Y' = Y * U` for some unitary `U ∈ U(k)`. -/
theorem mul_conjTranspose_eq_iff_exists_mul_unitary {m k : ℕ}
    (Y Y' : Matrix (Fin m) (Fin k) ℂ) :
    Y * Yᴴ = Y' * Y'ᴴ ↔
      ∃ U : unitaryGroup (Fin k) ℂ, Y' = Y * (U : Matrix (Fin k) (Fin k) ℂ) := by
  have heq : (Yᴴ)ᴴ * Yᴴ = (Y'ᴴ)ᴴ * Y'ᴴ ↔ Y * Yᴴ = Y' * Y'ᴴ := by
    simp only [Matrix.conjTranspose_conjTranspose]
  rw [← heq, TauCeti.conjTranspose_mul_self_eq_iff_exists_unitary_mul]
  refine ⟨?_, ?_⟩
  · rintro ⟨U, hU⟩
    refine ⟨star U, ?_⟩
    have hconj := congrArg Matrix.conjTranspose hU
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, star_eq_conjTranspose]
      using hconj
  · rintro ⟨U, rfl⟩
    refine ⟨star U, ?_⟩
    simp [Matrix.conjTranspose_mul, star_eq_conjTranspose]

/-- The manifold `C_{4k}` of full-rank `4 × k` complex matrices (Section 4, L374). -/
def FullRankComplexMat (k : ℕ) : Type :=
  {Y : Matrix (Fin 4) (Fin k) ℂ // Y.rank = k}

/-- Right `U(k)`-action equivalence relation on `FullRankComplexMat k`. -/
def unitaryQuotientSetoid (k : ℕ) : Setoid (FullRankComplexMat k) where
  r Y Y' := ∃ U : unitaryGroup (Fin k) ℂ,
    Y'.1 = Y.1 * (U : Matrix (Fin k) (Fin k) ℂ)
  iseqv :=
    { refl := fun _ ↦ ⟨1, by simp⟩
      symm := fun ⟨U, hU⟩ ↦ ⟨star U, by
        rw [hU, Matrix.mul_assoc, Unitary.coe_mul_star_self U, Matrix.mul_one]⟩
      trans := fun ⟨U₁, h₁⟩ ⟨U₂, h₂⟩ ↦ ⟨U₁ * U₂, by rw [h₂, h₁, Matrix.mul_assoc]; rfl⟩ }

/-- Quotient-manifold bijection `C_{4k} / U(k) ≃ {M ∈ muellerCone // rank T(M) = k}` for
`k ≤ 4` (Section 4, L375–377, L392–395). -/
def muellerRankStratumEquivQuotient {k : ℕ} (hk : k ≤ 4) :
    Quotient (unitaryQuotientSetoid k) ≃
      {M : Matrix (Fin 4) (Fin 4) ℝ // IsMuellerMatrix M ∧ (cloudeTransform M).rank = k} :=
  Equiv.symm <| Equiv.ofBijective
    (fun M ↦
      let H := cloudeTransform M.1
      let hPSD : H.PosSemidef := (isMuellerMatrix_iff_posSemidef M.1).mp M.2.1
      let Y := Classical.choose (exists_fullRank_factor_of_posSemidef_rank hk hPSD M.2.2)
      let hY := Classical.choose_spec (exists_fullRank_factor_of_posSemidef_rank hk hPSD M.2.2)
      Quotient.mk (unitaryQuotientSetoid k) (⟨Y, hY.1⟩ : FullRankComplexMat k))
    (by
      have hspec : ∀ M : {M : Matrix (Fin 4) (Fin 4) ℝ //
          IsMuellerMatrix M ∧ (cloudeTransform M).rank = k},
          let Y := Classical.choose (exists_fullRank_factor_of_posSemidef_rank hk
            ((isMuellerMatrix_iff_posSemidef M.1).mp M.2.1) M.2.2)
          Y * Yᴴ = cloudeTransform M.1 := fun M ↦
        (Classical.choose_spec (exists_fullRank_factor_of_posSemidef_rank hk
          ((isMuellerMatrix_iff_posSemidef M.1).mp M.2.1) M.2.2)).2.symm
      constructor
      · intro M₁ M₂ hq
        have hrel : ∃ U : unitaryGroup (Fin k) ℂ, _ := Quotient.exact hq
        rw [← mul_conjTranspose_eq_iff_exists_mul_unitary, hspec M₁, hspec M₂] at hrel
        exact Subtype.ext <| cloudeTransformHermEquiv.injective <|
          Matrix.HermFrobenius.toMatrix_injective <| by
            simpa only [cloudeTransformHermEquiv_apply, toMatrix_cloudeTransformHerm] using hrel
      · intro q
        refine Quotient.inductionOn q fun ⟨Y, hY⟩ ↦ ?_
        have hPSD : (Y * Yᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose Y
        let M : Matrix (Fin 4) (Fin 4) ℝ :=
          invCloudeTransformHerm (Matrix.HermFrobenius.ofIsHermitian (Y * Yᴴ) hPSD.isHermitian)
        have hTM : cloudeTransform M = Y * Yᴴ := by
          rw [← toMatrix_cloudeTransformHerm, cloudeTransformHerm_invCloudeTransformHerm,
            Matrix.HermFrobenius.toMatrix_ofIsHermitian]
        have hM_mueller : IsMuellerMatrix M :=
          (isMuellerMatrix_iff_posSemidef M).mpr (hTM ▸ hPSD)
        have hM_rank : (cloudeTransform M).rank = k := by
          rw [hTM, Matrix.rank_self_mul_conjTranspose, hY]
        refine ⟨⟨M, hM_mueller, hM_rank⟩, Quotient.sound ?_⟩
        change ∃ U : unitaryGroup (Fin k) ℂ, _
        rw [← mul_conjTranspose_eq_iff_exists_mul_unitary, hspec ⟨M, hM_mueller, hM_rank⟩, hTM])

private lemma isLowerTriangular_eq_one_of_mul_conjTranspose_self_eq_one
    {n : Type*} [Fintype n] [LinearOrder n] {Q : Matrix n n ℂ}
    (hQ : Q.IsLowerTriangular) (hQnonneg : ∀ i, 0 ≤ Q i i) (hQorth : Q * Qᴴ = 1) :
    Q = 1 := by
  let _ : Invertible Q := invertibleOfRightInverse Q Qᴴ hQorth
  have hQHtri : Qᴴ.IsLowerTriangular := by
    rw [← Matrix.inv_eq_right_inv hQorth]
    exact Matrix.blockTriangular_inv_of_blockTriangular hQ
  have hQupper : Q.IsUpperTriangular := fun i j hij ↦ by
    have h0 : Qᴴ j i = 0 := hQHtri hij
    simpa [Matrix.conjTranspose_apply] using congrArg star h0
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [hQ hij, Matrix.one_apply_ne hij.ne]
  · have hQ_conj : Qᴴ.IsUpperTriangular := fun a b hab ↦ by
      have h0 : Q b a = 0 := hQ hab
      simp [Matrix.conjTranspose_apply, h0]
    have hii : Q i i * star (Q i i) = 1 := by
      have hmul := Matrix.mul_apply_diag_of_isUpperTriangular hQupper hQ_conj i
      calc Q i i * star (Q i i) = Q i i * Qᴴ i i := rfl
        _ = (Q * Qᴴ) i i := hmul.symm
        _ = 1 := by rw [hQorth, Matrix.one_apply_eq]
    rw [Matrix.one_apply_eq]
    have hnn := RCLike.nonneg_iff.mp (hQnonneg i)
    have hre_nn : 0 ≤ (Q i i).re := hnn.1
    have him : (Q i i).im = 0 := hnn.2
    have hstar : star (Q i i) = Q i i := RCLike.conj_eq_iff_im.mpr him
    rw [hstar] at hii
    have hre_sq : (Q i i).re * (Q i i).re = 1 := by
      have hre := congrArg Complex.re hii
      simpa [Complex.mul_re, him] using hre
    have hre_one : (Q i i).re = 1 := by nlinarith
    exact Complex.ext hre_one him
  · rw [Matrix.one_apply_ne hij.ne']
    exact hQupper hij

private lemma isLowerTriangular_eq_of_mul_conjTranspose_self_eq
    {n : Type*} [Fintype n] [LinearOrder n] {L M : Matrix n n ℂ}
    (hL : L.IsLowerTriangular) (hM : M.IsLowerTriangular)
    (hLpos : ∀ i, 0 < L i i) (hMpos : ∀ i, 0 < M i i)
    (hgram : L * Lᴴ = M * Mᴴ) : L = M := by
  have hLdet : IsUnit L.det := by
    rw [Matrix.det_of_isLowerTriangular L hL, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hLpos i).ne'
  let _ : Invertible L := Matrix.invertibleOfIsUnitDet L hLdet
  have hLinv : L⁻¹.IsLowerTriangular := Matrix.blockTriangular_inv_of_blockTriangular hL
  have hQtri : (L⁻¹ * M).IsLowerTriangular := hLinv.mul hM
  have hQdiag : ∀ i, 0 < (L⁻¹ * M) i i := fun i ↦ by
    rw [Matrix.mul_apply_diag_of_isLowerTriangular hLinv hM]
    have hinvdiag : L⁻¹ i i * L i i = 1 := by
      rw [← Matrix.mul_apply_diag_of_isLowerTriangular hLinv hL,
        Matrix.nonsing_inv_mul L hLdet, Matrix.one_apply_eq]
    have hLinv_i : L⁻¹ i i = (L i i)⁻¹ := eq_inv_of_mul_eq_one_left hinvdiag
    have hLi := RCLike.pos_iff.mp (hLpos i)
    have hMi := RCLike.pos_iff.mp (hMpos i)
    have hLi_re : 0 < (L i i).re := hLi.1
    have hLi_im : (L i i).im = 0 := hLi.2
    have hMi_re : 0 < (M i i).re := hMi.1
    have hMi_im : (M i i).im = 0 := hMi.2
    have hL_eq : L i i = ((L i i).re : ℂ) := Complex.ext rfl hLi_im
    have hM_eq : M i i = ((M i i).re : ℂ) := Complex.ext rfl hMi_im
    rw [hLinv_i, hL_eq, hM_eq, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    exact RCLike.ofReal_pos.mpr (mul_pos (inv_pos.mpr hLi_re) hMi_re)
  have hLinvH_right : Lᴴ * (L⁻¹)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Matrix.nonsing_inv_mul L hLdet, Matrix.conjTranspose_one]
  have hQorth : (L⁻¹ * M) * (L⁻¹ * M)ᴴ = 1 := by
    rw [Matrix.conjTranspose_mul]
    calc (L⁻¹ * M) * (Mᴴ * (L⁻¹)ᴴ)
        = L⁻¹ * (M * Mᴴ) * (L⁻¹)ᴴ := by simp only [Matrix.mul_assoc]
      _ = L⁻¹ * (L * Lᴴ) * (L⁻¹)ᴴ := by rw [← hgram]
      _ = (L⁻¹ * L) * (Lᴴ * (L⁻¹)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul L hLdet, hLinvH_right, one_mul]
  have hQone : L⁻¹ * M = 1 :=
    isLowerTriangular_eq_one_of_mul_conjTranspose_self_eq_one hQtri (fun i ↦ (hQdiag i).le) hQorth
  calc L = L * 1 := (Matrix.mul_one L).symm
    _ = L * (L⁻¹ * M) := by rw [hQone]
    _ = M := by rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv L hLdet, Matrix.one_mul]

/-- **Positive-definite Cholesky existence and uniqueness** (Section 4, L378–380): every
positive-definite Hermitian matrix `H : Mₙ(ℂ)` admits a unique lower-triangular Cholesky factor
`L` with strictly positive real diagonal entries (`∀ i, 0 < L i i`) satisfying `H = L * Lᴴ`. -/
theorem posDef_existsUnique_cholesky {n : Type*} [Fintype n] [LinearOrder n]
    {H : Matrix n n ℂ} (hH : H.PosDef) :
    ∃! L : Matrix n n ℂ, L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ H = L * Lᴴ := by
  obtain ⟨L, hL, hdiag, hfac⟩ := hH.posSemidef.exists_isLowerTriangular_mul_conjTranspose_self
  have hdet_ne : H.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit).ne_zero
  have hdet_eq : H.det = (∏ i : n, L i i) ^ 2 := by
    have hstar : ∀ i : n, star (L i i) = L i i := fun i ↦
      RCLike.conj_eq_iff_im.mpr (RCLike.nonneg_iff.mp (hdiag i)).2
    rw [hfac, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_of_isLowerTriangular L hL,
      star_prod, Finset.prod_congr rfl fun i _ ↦ hstar i, sq]
  have hprod_ne : ∏ i : n, L i i ≠ 0 := fun h0 ↦ hdet_ne (by rw [hdet_eq, h0, zero_pow two_ne_zero])
  have hpos : ∀ i, 0 < L i i := fun i ↦
    lt_of_le_of_ne (hdiag i) (Finset.prod_ne_zero_iff.mp hprod_ne i (Finset.mem_univ i)).symm
  exact ⟨L, ⟨hL, hpos, hfac⟩, fun L' ⟨hL', hpos', hfac'⟩ ↦
    isLowerTriangular_eq_of_mul_conjTranspose_self_eq hL' hL hpos' hpos (hfac'.symm.trans hfac)⟩

/-- Positive-definite Cholesky correspondence (Section 4, L378–380): `L ↦ L * Lᴴ` is a bijection
from lower-triangular matrices with strictly positive real diagonal entries onto the
positive-definite cone `{H : Matrix n n ℂ | H.PosDef}`. -/
theorem bijOn_cholesky_posDef (n : Type*) [Fintype n] [LinearOrder n] :
    Set.BijOn (fun L : Matrix n n ℂ ↦ L * Lᴴ)
      {L : Matrix n n ℂ | L.IsLowerTriangular ∧ ∀ i, 0 < L i i}
      {H : Matrix n n ℂ | H.PosDef} := by
  refine ⟨?_, ?_, ?_⟩
  · intro L ⟨hL, hpos⟩
    have hLdet : IsUnit L.det := by
      rw [Matrix.det_of_isLowerTriangular L hL, isUnit_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hpos i).ne'
    have hLHdet : IsUnit Lᴴ.det := by
      rw [Matrix.det_conjTranspose]
      exact hLdet.star
    have hHerm : (L * Lᴴ).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
    have hLx_ne : Lᴴ *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
      calc x = (Lᴴ⁻¹ * Lᴴ) *ᵥ x := by rw [Matrix.nonsing_inv_mul Lᴴ hLHdet, Matrix.one_mulVec]
        _ = Lᴴ⁻¹ *ᵥ (Lᴴ *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hdot : star x ⬝ᵥ (L * Lᴴ) *ᵥ x = star (Lᴴ *ᵥ x) ⬝ᵥ 1 *ᵥ (Lᴴ *ᵥ x) := by
      rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      congr 1
      ext j
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    rw [hdot]
    exact (Matrix.PosDef.one : (1 : Matrix n n ℂ).PosDef).dotProduct_mulVec_pos hLx_ne
  · intro L₁ h₁ L₂ h₂ heq
    exact isLowerTriangular_eq_of_mul_conjTranspose_self_eq h₁.1 h₂.1 h₁.2 h₂.2 heq
  · intro H hH
    obtain ⟨L, hL, _⟩ := posDef_existsUnique_cholesky hH
    exact ⟨L, ⟨hL.1, hL.2.1⟩, hL.2.2.symm⟩

/-- For every `M ∈ interior muellerCone`, `cloudeTransform M` admits a unique lower-triangular
Cholesky factor `L : M₄(ℂ)` with strictly positive real diagonal entries (`0 < L i i`). -/
theorem interior_muellerCone_existsUnique_cholesky {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : M ∈ interior muellerCone) :
    ∃! L : Matrix (Fin 4) (Fin 4) ℂ,
      L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ cloudeTransform M = L * Lᴴ :=
  posDef_existsUnique_cholesky (mem_interior_muellerCone_iff.mp hM)

/-- Real dimension of `Matrix.HermFrobenius n` is `|n| ^ 2`. -/
theorem finrank_hermFrobenius (n : Type*) [Fintype n] :
    Module.finrank ℝ (Matrix.HermFrobenius n) = (Fintype.card n) ^ 2 := by
  classical
  let e : Matrix.HermFrobenius n ≃ₗ[ℝ] selfAdjoint.submodule ℝ (Matrix n n ℂ) :=
    { toFun := Matrix.HermFrobenius.toSubmodule
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := Matrix.HermFrobenius.mk
      left_inv := fun ⟨_⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [e.finrank_eq, TauCeti.finrank_selfAdjoint_submodule, Module.finrank_matrix, finrank_self,
    mul_one, sq]

/-- Lie algebra `u(k)` of skew-Hermitian `k × k` complex matrices as a real subspace. -/
def skewHermitianSubmodule (k : ℕ) : Submodule ℝ (Matrix (Fin k) (Fin k) ℂ) where
  carrier := {A | Aᴴ = -A}
  add_mem' {A B} hA hB := by
    rw [Set.mem_ofPred_eq] at hA hB ⊢
    rw [Matrix.conjTranspose_add, hA, hB, neg_add]
  zero_mem' := by simp
  smul_mem' r A hA := by
    rw [Set.mem_ofPred_eq] at hA ⊢
    rw [Matrix.conjTranspose_smul, RCLike.star_def, starRingEnd_apply, star_trivial, hA, smul_neg]

/-- The real dimension of the unitary Lie algebra `u(k)` is `k ^ 2`. -/
theorem finrank_skewHermitianSubmodule (k : ℕ) :
    Module.finrank ℝ (skewHermitianSubmodule k) = k ^ 2 := by
  let e : Matrix.HermFrobenius (Fin k) ≃ₗ[ℝ] skewHermitianSubmodule k :=
    { toFun := fun X ↦ ⟨I • X.toMatrix, by
        change (I • X.toMatrix)ᴴ = -(I • X.toMatrix)
        rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_I,
          X.conjTranspose_toMatrix, neg_smul]⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [smul_add])
      map_smul' := fun r X ↦ Subtype.ext (by
        change I • (r • X).toMatrix = r • (I • X.toMatrix)
        rw [map_smul, smul_comm])
      invFun := fun A ↦ Matrix.HermFrobenius.ofIsHermitian ((-I) • A.1) (by
        have hA : A.1ᴴ = -A.1 := A.2
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def, map_neg,
          Complex.conj_I, hA, neg_smul, smul_neg, neg_neg])
      left_inv := fun X ↦ Matrix.HermFrobenius.toMatrix_injective (by
        change (-I) • (I • X.toMatrix) = X.toMatrix
        rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul])
      right_inv := fun A ↦ Subtype.ext (by
        change I • ((-I) • A.1) = A.1
        rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]) }
  rw [← e.finrank_eq, finrank_hermFrobenius, Fintype.card_fin]

/-- **Quotient-manifold real dimension `8 * k - k ^ 2`** (Section 4, L387–391): real dimension
of `ℂ^{4 × k}` minus real dimension of `u(k)` is `8 * k - k ^ 2` (`7` for `k = 1`, `16` for
`k = 4`, correcting the printed `4 * k - k^2` at L391). -/
theorem finrank_real_complex_mat_sub_skewHermitian (k : ℕ) :
    Module.finrank ℝ (Matrix (Fin 4) (Fin k) ℂ) - Module.finrank ℝ (skewHermitianSubmodule k) =
      8 * k - k ^ 2 := by
  have hrc : Module.finrank ℝ ℂ = 2 := by
    rw [Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]
  have hmat : Module.finrank ℝ (Matrix (Fin 4) (Fin k) ℂ) = 8 * k := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (Matrix (Fin 4) (Fin k) ℂ), hrc,
      Module.finrank_matrix, finrank_self, mul_one, Fintype.card_fin, Fintype.card_fin]
    ring
  rw [hmat, finrank_skewHermitianSubmodule]

/-- **Canonical `k = 1` phase representative** (Section 4, L385–387): for any nonzero vector
`v : Fin 4 → ℂ`, let `i₀` be its first nonzero coordinate; there is a unique unit complex phase
`u : Circle` rotating `u • v i₀` onto the positive real ray `(0, ∞)`. -/
theorem exists_unique_phase_first_nonzero_pos {v : Fin 4 → ℂ} (hv : v ≠ 0) :
    ∃! u : Circle,
      ∀ i₀ : Fin 4, (∀ j < i₀, v j = 0) → v i₀ ≠ 0 →
        ((u : ℂ) * v i₀).im = 0 ∧ 0 < ((u : ℂ) * v i₀).re := by
  have hex : ∃ i₀ : Fin 4, (∀ j < i₀, v j = 0) ∧ v i₀ ≠ 0 := by
    let S := Finset.univ.filter fun i : Fin 4 ↦ v i ≠ 0
    have hSne : S.Nonempty := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    refine ⟨S.min' hSne, fun j hj ↦ ?_, (Finset.mem_filter.mp (S.min'_mem hSne)).2⟩
    by_contra hjne
    have hle := S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne⟩)
    exact (not_le_of_gt hj) hle
  rcases hex with ⟨i₀, hmin, hi₀⟩
  have hnorm_pos : 0 < ‖v i₀‖ := norm_pos_iff.mpr hi₀
  let z : ℂ := star (v i₀) / (‖v i₀‖ : ℂ)
  have hz_norm : ‖z‖ = 1 := by
    rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le,
      div_self hnorm_pos.ne']
  let u₀ : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz_norm⟩
  have hcheck : ∀ j₀ : Fin 4, (∀ j < j₀, v j = 0) → v j₀ ≠ 0 →
      ((u₀ : ℂ) * v j₀).im = 0 ∧ 0 < ((u₀ : ℂ) * v j₀).re := fun j₀ hjmin hj₀ ↦ by
    have hj_eq : j₀ = i₀ := by
      rcases lt_trichotomy j₀ i₀ with hlt | heq | hgt
      · exact absurd (hmin j₀ hlt) hj₀
      · exact heq
      · exact absurd (hjmin i₀ hgt) hi₀
    subst hj_eq
    have hmul : (u₀ : ℂ) * v j₀ = (‖v j₀‖ : ℂ) := by
      change (star (v j₀) / (‖v j₀‖ : ℂ)) * v j₀ = (‖v j₀‖ : ℂ)
      rw [div_mul_eq_mul_div, RCLike.star_def, Complex.conj_mul']
      have hne : (‖v j₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
      rw [sq, mul_div_cancel_right₀ _ hne]
    rw [hmul, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, hnorm_pos⟩
  refine ⟨u₀, hcheck, fun u hu ↦ ?_⟩
  have h1 := hu i₀ hmin hi₀
  have h2 := hcheck i₀ hmin hi₀
  have heq_mul : (u : ℂ) * v i₀ = (u₀ : ℂ) * v i₀ := by
    have hu_norm : ‖(u : ℂ) * v i₀‖ = ‖v i₀‖ := by
      rw [norm_mul, Circle.norm_coe, one_mul]
    have hu₀_norm : ‖(u₀ : ℂ) * v i₀‖ = ‖v i₀‖ := by
      rw [norm_mul, Circle.norm_coe, one_mul]
    have hre1 : ((u : ℂ) * v i₀).re = ‖v i₀‖ := by
      have hn : ((u : ℂ) * v i₀) = (((u : ℂ) * v i₀).re : ℂ) :=
        Complex.ext rfl (by simp [h1.1])
      have habs : |((u : ℂ) * v i₀).re| = ‖v i₀‖ := by
        calc |((u : ℂ) * v i₀).re| = ‖(((u : ℂ) * v i₀).re : ℂ)‖ :=
              (Complex.norm_real _).symm
          _ = ‖(u : ℂ) * v i₀‖ := by rw [← hn]
          _ = ‖v i₀‖ := hu_norm
      rwa [abs_of_pos h1.2] at habs
    have hre2 : ((u₀ : ℂ) * v i₀).re = ‖v i₀‖ := by
      have hn : ((u₀ : ℂ) * v i₀) = (((u₀ : ℂ) * v i₀).re : ℂ) :=
        Complex.ext rfl (by simp [h2.1])
      have habs : |((u₀ : ℂ) * v i₀).re| = ‖v i₀‖ := by
        calc |((u₀ : ℂ) * v i₀).re| = ‖(((u₀ : ℂ) * v i₀).re : ℂ)‖ :=
              (Complex.norm_real _).symm
          _ = ‖(u₀ : ℂ) * v i₀‖ := by rw [← hn]
          _ = ‖v i₀‖ := hu₀_norm
      rwa [abs_of_pos h2.2] at habs
    exact Complex.ext (hre1.trans hre2.symm) (h1.1.trans h2.1.symm)
  exact Subtype.ext (mul_right_cancel₀ hi₀ heq_mul)

/-! ### 4. Rank Stratification and Product Structure for `P + D` -/

/-- The rank-`k` stratum inside `muellerCone`. -/
def muellerRankStratum (k : ℕ) : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
  {M | IsMuellerMatrix M ∧ (cloudeTransform M).rank = k}

theorem muellerRankStratum_zero :
    muellerRankStratum 0 = ({0} : Set (Matrix (Fin 4) (Fin 4) ℝ)) := by
  ext M
  simp only [muellerRankStratum, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hr⟩ ↦ ?_, fun hM ↦ ?_⟩
  · have hH : cloudeTransform M = 0 := by
      by_contra hne
      have h1 : 0 < (cloudeTransform M).rank := by
        rw [Matrix.rank, Module.finrank_pos_iff]
        obtain ⟨i, j, hij⟩ : ∃ i j : Fin 4, cloudeTransform M i j ≠ 0 := by
          by_contra! hall; exact hne (Matrix.ext hall)
        refine nontrivial_iff.mpr ⟨⟨(cloudeTransform M) *ᵥ Pi.single j 1, ⟨Pi.single j 1, rfl⟩⟩,
          0, ?_⟩
        intro h0
        have hi : ((cloudeTransform M) *ᵥ Pi.single j 1) i = 0 :=
          congrFun (congrArg Subtype.val h0) i
        simp [Matrix.mulVec_single, hij] at hi
      omega
    exact cloudeTransformHermEquiv.injective <| Matrix.HermFrobenius.toMatrix_injective <| by
      simpa [cloudeTransformHermEquiv_apply] using hH
  · subst hM
    rw [isMuellerMatrix_iff_posSemidef, map_zero, Matrix.rank_zero]
    exact ⟨Matrix.PosSemidef.zero, rfl⟩

theorem muellerRankStratum_one :
    muellerRankStratum 1 = {M : Matrix (Fin 4) (Fin 4) ℝ | IsNonDepolarising M ∧ M ≠ 0} := by
  ext M
  simp only [muellerRankStratum, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hM, hr⟩ ↦ ⟨isNonDepolarising_of_posSemidef_rank_le_one
      ((isMuellerMatrix_iff_posSemidef M).mp hM) hr.le, fun h0 ↦ by
        rw [h0, map_zero, Matrix.rank_zero] at hr; omega⟩,
    fun ⟨hND, hne⟩ ↦ ⟨?_, ?_⟩⟩
  · rcases (isNonDepolarising_iff).mp hND with ⟨J, rfl⟩
    exact (isMuellerMatrix_iff_posSemidef _).mpr (posSemidef_cloudeTransform_muellerOfJones J)
  · rcases (isNonDepolarising_iff).mp hND with ⟨J, rfl⟩
    have hle : (cloudeTransform (muellerOfJones J)).rank ≤ 1 := by
      rw [cloudeTransform_muellerOfJones]
      exact Matrix.rank_vecMulVec_le _ _
    have hpos : 0 < (cloudeTransform (muellerOfJones J)).rank := by
      have hTne : cloudeTransform (muellerOfJones J) ≠ 0 := fun h0 ↦ hne <|
        cloudeTransformHermEquiv.injective <| Matrix.HermFrobenius.toMatrix_injective <| by
          simpa [cloudeTransformHermEquiv_apply] using h0
      rw [Matrix.rank, Module.finrank_pos_iff]
      obtain ⟨i, j, hij⟩ : ∃ i j : Fin 4, cloudeTransform (muellerOfJones J) i j ≠ 0 := by
        by_contra! hall; exact hTne (Matrix.ext hall)
      refine nontrivial_iff.mpr
        ⟨⟨cloudeTransform (muellerOfJones J) *ᵥ Pi.single j 1, ⟨Pi.single j 1, rfl⟩⟩, 0, ?_⟩
      intro h0
      have hi : (cloudeTransform (muellerOfJones J) *ᵥ Pi.single j 1) i = 0 :=
        congrFun (congrArg Subtype.val h0) i
      simp [Matrix.mulVec_single, hij] at hi
    omega

/-- **Rank stratification of the Mueller cone** (Section 4, L392–395): `muellerCone` is the
disjoint union of `{0}` and the rank-`k` strata `muellerRankStratum k` (`1 ≤ k ≤ 4`). -/
theorem muellerCone_eq_rank_partition :
    muellerCone = ({0} : Set (Matrix (Fin 4) (Fin 4) ℝ)) ∪
      ⋃ k ∈ ({1, 2, 3, 4} : Set ℕ), muellerRankStratum k := by
  ext M
  simp only [mem_muellerCone_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion,
    Set.mem_insert_iff, muellerRankStratum, Set.mem_ofPred_eq]
  refine ⟨fun hM ↦ ?_, ?_⟩
  · by_cases h0 : M = 0
    · exact Or.inl h0
    · refine Or.inr ⟨(cloudeTransform M).rank, ?_, hM, rfl⟩
      have hpos : 0 < (cloudeTransform M).rank := by
        have hTne : cloudeTransform M ≠ 0 := fun h0' ↦ h0 <|
          cloudeTransformHermEquiv.injective <| Matrix.HermFrobenius.toMatrix_injective <| by
            simpa [cloudeTransformHermEquiv_apply] using h0'
        rw [Matrix.rank, Module.finrank_pos_iff]
        obtain ⟨i, j, hij⟩ : ∃ i j : Fin 4, cloudeTransform M i j ≠ 0 := by
          by_contra! hall; exact hTne (Matrix.ext hall)
        refine nontrivial_iff.mpr
          ⟨⟨cloudeTransform M *ᵥ Pi.single j 1, ⟨Pi.single j 1, rfl⟩⟩, 0, ?_⟩
        intro h0'
        have hi : (cloudeTransform M *ᵥ Pi.single j 1) i = 0 :=
          congrFun (congrArg Subtype.val h0') i
        simp [Matrix.mulVec_single, hij] at hi
      have hle4 : (cloudeTransform M).rank ≤ 4 := (cloudeTransform M).rank_le_width
      omega
  · rintro (rfl | ⟨_, _, hM, _⟩)
    · rw [isMuellerMatrix_iff_posSemidef, map_zero]; exact Matrix.PosSemidef.zero
    · exact hM

theorem pairwise_disjoint_muellerRankStratum :
    Pairwise (fun k₁ k₂ : ℕ ↦ Disjoint (muellerRankStratum k₁) (muellerRankStratum k₂)) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)

/-- Open stratum of Mueller matrices decomposing as `P + D` with `P` nonzero non-depolarising and
`D` a strictly positive ideal depolariser (Section 4, L396–400). -/
def depolNondepolPosSet : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
  {M | ∃ P D : Matrix (Fin 4) (Fin 4) ℝ,
    IsNonDepolarising P ∧ P ≠ 0 ∧ IsIdealDepolariser D ∧ 0 < D 0 0 ∧ M = P + D}

/-- **Product manifold bijection** (Section 4, L396–400): `depolNondepolPosSet` is canonically
equivalent to the product `{P // IsNonDepolarising P ∧ P ≠ 0} × {d : ℝ // 0 < d}`. -/
def depolNondepolPosEquivProd :
    {P : Matrix (Fin 4) (Fin 4) ℝ // IsNonDepolarising P ∧ P ≠ 0} × {d : ℝ // 0 < d} ≃
      {M : Matrix (Fin 4) (Fin 4) ℝ // M ∈ depolNondepolPosSet} :=
  Equiv.ofBijective
    (fun ⟨P, d⟩ ↦ ⟨P.1 + idealDepolariser d.1, P.1, idealDepolariser d.1, P.2.1, P.2.2,
      isIdealDepolariser_idealDepolariser d.1, by simp [d.2], rfl⟩)
    (by
      have heigs : ∀ (P : Matrix (Fin 4) (Fin 4) ℝ) (d : ℝ),
          IsNonDepolarising P → P ≠ 0 → 0 < d →
          ∃ p₀ : ℝ, 0 < p₀ ∧
            ((isHermitian_cloudeTransform (P + idealDepolariser d)).eigenvalues₀ 0 = p₀ + d / 2) ∧
            ((isHermitian_cloudeTransform (P + idealDepolariser d)).eigenvalues₀ 1 = d / 2) := by
        intro P d hP hPne _
        have hP_mem : P ∈ muellerSpectrumSet nonDepolSpectrumSet := by
          rw [muellerSpectrumSet_nonDepolSpectrumSet]; exact hP
        have hP_spec := (mem_muellerSpectrumSet_iff.mp hP_mem)
        rw [mem_unitarySpectrumSet_iff] at hP_spec
        rcases hP_spec with ⟨V, p, hp, hTP⟩
        rw [mem_nonDepolSpectrumSet_iff] at hp
        have hPpos : 0 < p 0 := by
          rcases eq_or_lt_of_le hp.2.1 with hp0 | hpos
          · have hTp0 : cloudeTransform P = 0 := by
              rw [hTP]
              have hdiag0 : (diagonal fun i : Fin 4 ↦ (p i : ℂ)) = 0 := by
                ext i j
                by_cases hij : i = j
                · subst hij
                  fin_cases i
                  · simp [← hp0]
                  · simp [hp.2.2.1]
                  · simp [hp.2.2.2.1]
                  · simp [hp.2.2.2.2]
                · simp [hij]
              simp [hdiag0]
            exfalso; exact hPne <| cloudeTransformHermEquiv.injective <|
              Matrix.HermFrobenius.toMatrix_injective <| by
                simpa [cloudeTransformHermEquiv_apply] using hTp0
          · exact hpos
        let H := cloudeTransform (P + idealDepolariser d)
        have hH_eq : H = star (V : Matrix (Fin 4) (Fin 4) ℂ) *
            diagonal (fun i : Fin 4 ↦ (![p 0 + d / 2, d / 2, d / 2, d / 2] i : ℂ)) *
            (V : Matrix (Fin 4) (Fin 4) ℂ) := by
          change cloudeTransform (P + idealDepolariser d) = _
          rw [map_add, hTP, cloudeTransform_idealDepolariser]
          have hdiag_d : ((d / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) =
              star (V : Matrix (Fin 4) (Fin 4) ℂ) *
                diagonal (fun _ : Fin 4 ↦ ((d / 2 : ℝ) : ℂ)) *
                (V : Matrix (Fin 4) (Fin 4) ℂ) := by
            calc ((d / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)
                = ((d / 2 : ℝ) : ℂ) • (star (V : Matrix (Fin 4) (Fin 4) ℂ) *
                    (V : Matrix (Fin 4) (Fin 4) ℂ)) := by rw [Unitary.coe_star_mul_self V]
              _ = (star (V : Matrix (Fin 4) (Fin 4) ℂ) * (((d / 2 : ℝ) : ℂ) • 1)) *
                    (V : Matrix (Fin 4) (Fin 4) ℂ) := by
                  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
              _ = star (V : Matrix (Fin 4) (Fin 4) ℂ) *
                    diagonal (fun _ : Fin 4 ↦ ((d / 2 : ℝ) : ℂ)) *
                    (V : Matrix (Fin 4) (Fin 4) ℂ) := by rw [Matrix.smul_one_eq_diagonal]
          rw [hdiag_d, ← add_mul, ← mul_add, diagonal_add]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij
            fin_cases i
            · simp
            · simp [hp.2.2.1]
            · simp [hp.2.2.2.1]
            · simp [hp.2.2.2.2]
          · simp [hij]
        have he0 : ∀ i : Fin (Fintype.card (Fin 4)),
            (isHermitian_cloudeTransform (P + idealDepolariser d)).eigenvalues₀ i =
              ![p 0 + d / 2, d / 2, d / 2, d / 2] (finCongr (Fintype.card_fin 4) i) := by
          intro i
          let eU := Matrix.UnitaryGroup.toLinearIsometryEquiv V⁻¹
          let b : OrthonormalBasis (Fin (Fintype.card (Fin 4))) ℂ (EuclideanSpace ℂ (Fin 4)) :=
            ((EuclideanSpace.basisFun (Fin 4) ℂ).map eU).reindex
              (finCongr (Fintype.card_fin 4)).symm
          have hcoe_inv : ((V⁻¹ : unitaryGroup (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ) =
              star (V : Matrix (Fin 4) (Fin 4) ℂ) := by
            have h1 : (V : Matrix (Fin 4) (Fin 4) ℂ) *
                ((V⁻¹ : unitaryGroup (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ) = 1 := by
              change ((V * V⁻¹ : unitaryGroup (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ) = 1
              rw [mul_inv_cancel, OneMemClass.coe_one]
            calc ((V⁻¹ : unitaryGroup (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ)
                = 1 * ((V⁻¹ : unitaryGroup (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ) :=
                  (one_mul _).symm
              _ = (star (V : Matrix (Fin 4) (Fin 4) ℂ) * (V : Matrix (Fin 4) (Fin 4) ℂ)) *
                    ((V⁻¹ : unitaryGroup (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ) := by
                  rw [Unitary.coe_star_mul_self V]
              _ = star (V : Matrix (Fin 4) (Fin 4) ℂ) := by rw [mul_assoc, h1, mul_one]
          have hb_eig : ∀ k : Fin (Fintype.card (Fin 4)),
              Matrix.toEuclideanLin H (b k) =
                (![p 0 + d / 2, d / 2, d / 2, d / 2] (finCongr (Fintype.card_fin 4) k) : ℂ) •
                  b k := fun k ↦ by
            let j := finCongr (Fintype.card_fin 4) k
            have hbk : b k = eU (EuclideanSpace.basisFun (Fin 4) ℂ j) := by simp [b, j]
            rw [hbk]
            apply PiLp.ext
            intro r
            have hUe : (eU (EuclideanSpace.basisFun (Fin 4) ℂ j)).ofLp =
                star (V : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ
                  (EuclideanSpace.basisFun (Fin 4) ℂ j).ofLp := by
              rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, hcoe_inv]
            have hHmul : H * star (V : Matrix (Fin 4) (Fin 4) ℂ) =
                star (V : Matrix (Fin 4) (Fin 4) ℂ) *
                  diagonal (fun x ↦ (![p 0 + d / 2, d / 2, d / 2, d / 2] x : ℂ)) := by
              rw [hH_eq, mul_assoc, ← Unitary.coe_star, Unitary.coe_mul_star_self V, mul_one]
            have hdiag_mv : diagonal (fun x ↦ (![p 0 + d / 2, d / 2, d / 2, d / 2] x : ℂ)) *ᵥ
                  (EuclideanSpace.basisFun (Fin 4) ℂ j).ofLp =
                (![p 0 + d / 2, d / 2, d / 2, d / 2] j : ℂ) •
                  (EuclideanSpace.basisFun (Fin 4) ℂ j).ofLp := by
              ext l
              simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
                EuclideanSpace.basisFun_apply]
              by_cases hlj : l = j <;> simp [hlj]
            have hmv : H *ᵥ (eU (EuclideanSpace.basisFun (Fin 4) ℂ j)).ofLp =
                (![p 0 + d / 2, d / 2, d / 2, d / 2] j : ℂ) •
                  (eU (EuclideanSpace.basisFun (Fin 4) ℂ j)).ofLp := by
              rw [hUe, mulVec_mulVec, hHmul, ← mulVec_mulVec, hdiag_mv, mulVec_smul]
            change (H *ᵥ (eU (EuclideanSpace.basisFun (Fin 4) ℂ j)).ofLp) r =
              ((![p 0 + d / 2, d / 2, d / 2, d / 2] j : ℂ) •
                eU (EuclideanSpace.basisFun (Fin 4) ℂ j)).ofLp r
            rw [hmv]; rfl
          have hfa : Antitone (fun k : Fin 4 ↦ ![p 0 + d / 2, d / 2, d / 2, d / 2] k) := by
            intro a b hab
            fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> linarith
          have hanti : Antitone (fun k : Fin (Fintype.card (Fin 4)) ↦
              ![p 0 + d / 2, d / 2, d / 2, d / 2] (finCongr (Fintype.card_fin 4) k)) :=
            fun _ _ hab ↦ hfa hab
          have hsymm := isSymmetric_toEuclideanLin_iff.mpr
            (isHermitian_cloudeTransform (P + idealDepolariser d))
          exact congrFun
            (hsymm.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace b hanti hb_eig) i
        refine ⟨p 0, hPpos, ?_, ?_⟩
        · have he00 := he0 0
          have h0 : finCongr (Fintype.card_fin 4) 0 = 0 := by ext; simp
          rw [h0] at he00
          simpa using he00
        · have he01 := he0 1
          have h1 : finCongr (Fintype.card_fin 4) 1 = 1 := by ext; simp
          rw [h1] at he01
          simpa using he01
      constructor
      · rintro ⟨P₁, d₁⟩ ⟨P₂, d₂⟩ h
        have hm : P₁.1 + idealDepolariser d₁.1 = P₂.1 + idealDepolariser d₂.1 :=
          congrArg Subtype.val h
        obtain ⟨_, _, _, h11⟩ := heigs P₁.1 d₁.1 P₁.2.1 P₁.2.2 d₁.2
        obtain ⟨_, _, _, h21⟩ := heigs P₂.1 d₂.1 P₂.2.1 P₂.2.2 d₂.2
        have heq_eig : (isHermitian_cloudeTransform (P₁.1 + idealDepolariser d₁.1)).eigenvalues₀ 1 =
            (isHermitian_cloudeTransform (P₂.1 + idealDepolariser d₂.1)).eigenvalues₀ 1 := by
          simp only [hm]
        have hd_eq : d₁.1 = d₂.1 := by linarith
        have hP_eq : P₁.1 = P₂.1 := by
          rw [hd_eq] at hm
          exact add_right_cancel hm
        exact Prod.ext (Subtype.ext hP_eq) (Subtype.ext hd_eq)
      · rintro ⟨M, P, D, hP, hPne, hD, hD0, rfl⟩
        have hDeq : D = idealDepolariser (D 0 0) := eq_idealDepolariser_of_isIdealDepolariser hD
        refine ⟨(⟨P, hP, hPne⟩, ⟨D 0 0, hD0⟩), Subtype.ext ?_⟩
        dsimp only
        rw [← hDeq])

/-! ### 5. Quadratic Homogeneous Map `F` and Concrete Physical Witnesses -/

/-- Canonical real-to-complex identification `ℝ^{2 × 4 × k} ≃ₗ[ℝ] ℂ^{4 × k}` (Section 4, Eq. (5)).
-/
def realToComplexMat (k : ℕ) :
    (Fin 2 → Fin 4 → Fin k → ℝ) ≃ₗ[ℝ] Matrix (Fin 4) (Fin k) ℂ where
  toFun x := Matrix.of fun i j ↦ ⟨x 0 i j, x 1 i j⟩
  map_add' _ _ := by ext i j; apply Complex.ext <;> simp
  map_smul' _ _ := by ext i j; apply Complex.ext <;> simp [Complex.real_smul]
  invFun Y s i j := if s = 0 then (Y i j).re else (Y i j).im
  left_inv x := by
    ext s i j
    fin_cases s <;> simp
  right_inv Y := by
    ext i j
    simp

/-- Composite quadratic map `F : ℝ^{2 × 4 × k} → ℳ` sending `x ↦ Y ↦ Y Yᴴ ↦ T⁻¹(Y Yᴴ)`
(Section 4, Eq. (5)). -/
def quadraticMuellerMap (k : ℕ) (x : Fin 2 → Fin 4 → Fin k → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let Y := realToComplexMat k x
  invCloudeTransformHerm
    (Matrix.HermFrobenius.ofIsHermitian (Y * Yᴴ)
      (Matrix.posSemidef_self_mul_conjTranspose Y).isHermitian)

theorem cloudeTransform_quadraticMuellerMap (k : ℕ) (x : Fin 2 → Fin 4 → Fin k → ℝ) :
    cloudeTransform (quadraticMuellerMap k x) =
      realToComplexMat k x * (realToComplexMat k x)ᴴ := by
  rw [quadraticMuellerMap, ← toMatrix_cloudeTransformHerm,
    cloudeTransformHerm_invCloudeTransformHerm, Matrix.HermFrobenius.toMatrix_ofIsHermitian]

theorem quadraticMuellerMap_mem_muellerCone (k : ℕ) (x : Fin 2 → Fin 4 → Fin k → ℝ) :
    quadraticMuellerMap k x ∈ muellerCone := by
  rw [mem_muellerCone_iff, isMuellerMatrix_iff_posSemidef, cloudeTransform_quadraticMuellerMap]
  exact Matrix.posSemidef_self_mul_conjTranspose _

theorem quadraticMuellerMap_smul (k : ℕ) (r : ℝ) (x : Fin 2 → Fin 4 → Fin k → ℝ) :
    quadraticMuellerMap k (r • x) = (r ^ 2) • quadraticMuellerMap k x := by
  apply cloudeTransformHermEquiv.injective
  apply Matrix.HermFrobenius.toMatrix_injective
  rw [cloudeTransformHermEquiv_apply, cloudeTransformHermEquiv_apply,
    toMatrix_cloudeTransformHerm, toMatrix_cloudeTransformHerm, map_smul,
    cloudeTransform_quadraticMuellerMap, cloudeTransform_quadraticMuellerMap, map_smul,
    Matrix.conjTranspose_smul, RCLike.star_def, starRingEnd_apply, star_trivial,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]

/-- Exact `(0, 0)` upper-left entry of `quadraticMuellerMap`:
`F(x)_{0,0} = (1 / 2) * ∑ s i j, x s i j ^ 2` (correcting the missing factor `1/2` at L409). -/
theorem quadraticMuellerMap_zero_zero (k : ℕ) (x : Fin 2 → Fin 4 → Fin k → ℝ) :
    quadraticMuellerMap k x 0 0 =
      (1 / 2 : ℝ) * ∑ s : Fin 2, ∑ i : Fin 4, ∑ j : Fin k, x s i j ^ 2 := by
  let Y := realToComplexMat k x
  have hY : (Y * Yᴴ).trace =
      ((∑ s : Fin 2, ∑ i : Fin 4, ∑ j : Fin k, x s i j ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Y,
      realToComplexMat, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      RCLike.star_def]
    have hterm : ∀ i : Fin 4, ∀ j : Fin k,
        (⟨x 0 i j, x 1 i j⟩ : ℂ) * starRingEnd ℂ ⟨x 0 i j, x 1 i j⟩ =
          ((x 0 i j ^ 2 : ℝ) : ℂ) + ((x 1 i j ^ 2 : ℝ) : ℂ) := fun i j ↦ by
      apply Complex.ext <;> simp [sq]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    push_cast
    rw [Fin.sum_univ_two]
  have h00 : quadraticMuellerMap k x 0 0 = ((1 / 2 : ℝ) * (Y * Yᴴ).trace.re) := by
    rw [quadraticMuellerMap, invCloudeTransformHerm_apply,
      Matrix.HermFrobenius.toMatrix_ofIsHermitian, cloudeTransformC_apply]
    have hsum : ∑ i : Fin 4, ∑ j : Fin 4,
          (Y * Yᴴ) i j * (pauliBasis 0 * pauliBasis i * pauliBasis 0 * pauliBasis j).trace =
        (2 : ℂ) * (Y * Yᴴ).trace := by
      have hinner : ∀ i : Fin 4, ∑ j : Fin 4,
            (Y * Yᴴ) i j * (pauliBasis 0 * pauliBasis i * pauliBasis 0 * pauliBasis j).trace =
          (2 : ℂ) * (Y * Yᴴ) i i := fun i ↦ by
        simp only [pauliBasis_zero, Matrix.one_mul, Matrix.mul_one]
        rw [Finset.sum_eq_single i
          (fun j _ hij ↦ by simp [trace_pauliBasis_mul_pauliBasis, hij.symm])
          (by simp)]
        rw [trace_pauliBasis_mul_pauliBasis]
        simp [mul_comm]
      simp_rw [hinner, ← Finset.mul_sum, Matrix.trace, Matrix.diag_apply]
    change ((1 / 4 : ℂ) * ∑ i : Fin 4, ∑ j : Fin 4,
      (Y * Yᴴ) i j * (pauliBasis 0 * pauliBasis i * pauliBasis 0 * pauliBasis j).trace).re =
      (1 / 2 : ℝ) * (Y * Yᴴ).trace.re
    rw [hsum]
    have heq : (1 / 4 : ℂ) * ((2 : ℂ) * (Y * Yᴴ).trace) = ((1 / 2 : ℝ) : ℂ) * (Y * Yᴴ).trace := by
      push_cast; ring
    rw [heq]
    simp
  rw [h00, hY, Complex.ofReal_re]

theorem quadraticMuellerMap_normalized_mem {k : ℕ} {x : Fin 2 → Fin 4 → Fin k → ℝ}
    (hx : x ≠ 0) :
    let r : ℝ := Real.sqrt (2 / ∑ s : Fin 2, ∑ i : Fin 4, ∑ j : Fin k, x s i j ^ 2)
    quadraticMuellerMap k (r • x) ∈ normalizedMuellerSet := by
  intro r
  have hsum_pos : 0 < ∑ s : Fin 2, ∑ i : Fin 4, ∑ j : Fin k, x s i j ^ 2 := by
    obtain ⟨s₀, i₀, j₀, hne⟩ : ∃ s i j, x s i j ≠ 0 := by
      by_contra! hall
      exact hx (funext fun s ↦ funext fun i ↦ funext fun j ↦ hall s i j)
    have hnonneg : ∀ s ∈ Finset.univ, 0 ≤ ∑ i : Fin 4, ∑ j : Fin k, x s i j ^ 2 :=
      fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    refine Finset.sum_pos' hnonneg ⟨s₀, Finset.mem_univ s₀,
      Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        ⟨i₀, Finset.mem_univ i₀,
          Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
            ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hne⟩⟩⟩
  rw [mem_normalizedMuellerSet_iff]
  refine ⟨mem_muellerCone_iff.mp (quadraticMuellerMap_mem_muellerCone k (r • x)), ?_⟩
  rw [quadraticMuellerMap_smul, Matrix.smul_apply, smul_eq_mul, quadraticMuellerMap_zero_zero]
  have hr2 : r ^ 2 = 2 / ∑ s : Fin 2, ∑ i : Fin 4, ∑ j : Fin k, x s i j ^ 2 :=
    Real.sq_sqrt (by positivity)
  rw [hr2]
  field_simp [hsum_pos.ne']

/-- Physical non-vacuity witnesses:
1. `idealDepolariser 2 ∈ interior muellerCone` (maximal-rank strictly positive definite coherency).
2. `1 : M₄(ℝ)` is non-depolarising (`muellerOfJones 1`) and lies on `frontier muellerCone`.
3. `1 + idealDepolariser 2 ∈ depolNondepolPosSet ∩ interior muellerCone` (joint witness for the
   rank-1 + positive ideal depolariser product manifold and interior Riemannian metric). -/
theorem idealDepolariser_two_mem_interior :
    idealDepolariser 2 ∈ interior muellerCone := by
  rw [mem_interior_muellerCone_iff, cloudeTransform_idealDepolariser]
  norm_num
  exact Matrix.PosDef.one

theorem one_mem_frontier_muellerCone :
    (1 : Matrix (Fin 4) (Fin 4) ℝ) ∈ frontier muellerCone ∧
      IsNonDepolarising (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  have h1_jones : muellerOfJones (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    ext i j
    rw [muellerOfJones_apply, Matrix.mul_one, Matrix.conjTranspose_one, Matrix.mul_one,
      trace_pauliBasis_mul_pauliBasis]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hND : IsNonDepolarising (1 : Matrix (Fin 4) (Fin 4) ℝ) :=
    (isNonDepolarising_iff).mpr ⟨1, h1_jones.symm⟩
  have hT1 : cloudeTransform (1 : Matrix (Fin 4) (Fin 4) ℝ) =
      diagonal ![2, 0, 0, 0] := by
    rw [← h1_jones, cloudeTransform_muellerOfJones]
    ext a b
    simp only [Matrix.vecMulVec_apply, jonesVector_apply, Pi.star_apply, Matrix.mul_one,
      diagonal_apply]
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    fin_cases a <;> fin_cases b <;> simp
    field_simp [hne]
    rw [hsq]
  refine ⟨?_, hND⟩
  rw [mem_frontier_muellerCone_iff_det_eq_zero]
  refine ⟨(isMuellerMatrix_iff_posSemidef _).mpr ?_, ?_⟩
  · rw [hT1, Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  · rw [hT1, Matrix.det_diagonal, Fin.prod_univ_four]
    norm_num

theorem one_add_idealDepolariser_two_witness :
    ((1 : Matrix (Fin 4) (Fin 4) ℝ) + idealDepolariser 2) ∈
      depolNondepolPosSet ∩ interior muellerCone := by
  refine ⟨⟨1, idealDepolariser 2, one_mem_frontier_muellerCone.2, one_ne_zero,
      isIdealDepolariser_idealDepolariser 2, by simp, rfl⟩, ?_⟩
  rw [mem_interior_muellerCone_iff, map_add]
  have h1 : (cloudeTransform (1 : Matrix (Fin 4) (Fin 4) ℝ)).PosSemidef :=
    (isMuellerMatrix_iff_posSemidef _).mp <|
      (mem_frontier_muellerCone_iff_det_eq_zero.mp one_mem_frontier_muellerCone.1).1
  have h2 : (cloudeTransform (idealDepolariser 2)).PosDef :=
    mem_interior_muellerCone_iff.mp idealDepolariser_two_mem_interior
  exact h2.posSemidef_add h1

end

end Papers.arxiv_1910_12653

end
