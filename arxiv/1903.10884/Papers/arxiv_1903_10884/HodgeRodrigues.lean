module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naeem M. Desai, William R. B. Lionheart,
   Morten Sales, Markus Strobl, Søren Schmidt, "Polarimetric Neutron Tomography of Magnetic
   Fields: Uniqueness of Solution and Reconstruction", arXiv:1903.10884v2,
   https://arxiv.org/abs/1903.10884, DOI: https://doi.org/10.1088/1361-6420/ab44e0. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialOrthogonal
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import TauCeti.Algebra.Lie.Orthogonal.CrossProduct
import TauCeti.Analysis.ODE.DysonSeries

/-!
# Three-Dimensional Hodge Star Matrices, Rodrigues Rotations, and Constant-Field Larmor Precession

This module develops the three-dimensional Euclidean cross product, skew-symmetric Hodge star
matrices in $\mathfrak{so}(3)$, complexified Larmor spectra and nullspaces, Rodrigues' rotation
formula as a matrix exponential in $\mathrm{SO}(3)$, and constant-field Larmor precession
propagation formulas for polarimetric neutron tomography of magnetic fields.

## Main declarations

- **Euclidean cross product (`namespace Papers.arxiv_1903_10884`)**:
  `cross3`, `cross3_anticomm`, `cross3_self`,
  `inner_cross3_left`, `inner_cross3_right`,
  `cross3_cross3_self_right`, `norm_cross3_sq`,
  `norm_cross3_le`, `norm_cross3_of_inner_eq_zero`.
- **Skew-symmetric Hodge star matrix (`namespace Papers.arxiv_1903_10884`)**:
  `hodgeStar3`, `hodgeStar3_eq_of`, `hodgeStar3Linear`,
  `hodgeStar3CLM`, `hasDerivAt_hodgeStar3`, `hodgeStar3_injective`,
  `trace_transpose_hodgeStar3_mul_hodgeStar3`, `norm_hodgeStar3`,
  `hodgeStar3_mulVec`, `toLp_hodgeStar3_mulVec`, `transpose_hodgeStar3`,
  `hodgeStar3_mem_so`, `hodgeStar3_mulVec_self`, `hodgeStar3_sq_mulVec`,
  `toLp_hodgeStar3_sq_mulVec`, `hodgeStar3_pow_three`,
  `hodgeStar3_pow_three_of_norm_eq_one`,
  `mul_hodgeStar3_mul_transpose_of_mem_specialOrthogonalGroup`,
  `transpose_mul_hodgeStar3_mul_of_mem_specialOrthogonalGroup`.
- **Spectrum and nullspace of $(\gamma_N / v) H(B)$ (`namespace Papers.arxiv_1903_10884`)**:
  `charpoly_map_ofReal_smul_hodgeStar3`, `charpoly_map_ofReal_div_smul_hodgeStar3`,
  `hasEigenvalue_map_ofReal_smul_hodgeStar3_iff`,
  `hasEigenvalue_map_ofReal_div_smul_hodgeStar3_iff`,
  `nodup_eigenvalues_div_smul_hodgeStar3`,
  `setOf_div_smul_hodgeStar3_mulVec_eq_zero`,
  `ker_toEuclideanLin_div_smul_hodgeStar3`.
- **Rodrigues' rotation formula and constant-field Larmor precession**:
  `rodriguesRotation`, `exp_smul_hodgeStar3_eq_rodriguesRotation`,
  `rodriguesRotation_mem_specialOrthogonalGroup`, `transpose_rodriguesRotation`,
  `inv_rodriguesRotation`, `rodriguesRotation_neg_axis`,
  `rodriguesRotation_add`, `rodriguesRotation_mulVec_self`,
  `toLp_rodriguesRotation_mulVec`, `trace_rodriguesRotation`,
  `sum_sq_sub_rodriguesRotation`, `exp_div_smul_hodgeStar3`,
  `hasDerivAt_larmor_iff_eq_rodriguesRotation`,
  `eq_orthogonal_decomp_of_hasDerivAt_larmor`,
  `exists_orthogonal_decomp_of_hasDerivAt_larmor`,
  `inner_eq_of_hasDerivAt_larmor`, `norm_eq_of_hasDerivAt_larmor`,
  `eq_rodriguesRotation_mul_of_hasDerivWithinAt`.

## Source correspondence

Read against `arXiv:1903.10884v2` (`neutronSpin.tex`):
- Eq. (1) and Eq. (4): `cross3`,
  `toLp_hodgeStar3_mulVec`, `hasDerivAt_larmor_iff_eq_rodriguesRotation`.
- Eq. (3) and Eq. (5): `hodgeStar3`,
  `hodgeStar3_eq_of`, `transpose_hodgeStar3`, `hodgeStar3_mem_so`,
  `hodgeStar3Linear`, `hodgeStar3CLM`, `hasDerivAt_hodgeStar3`,
  `hodgeStar3_injective`, `trace_transpose_hodgeStar3_mul_hodgeStar3`,
  `norm_hodgeStar3`.
- Section 6 (Eq. (13), line 381): `transpose_mul_hodgeStar3_mul_of_mem_specialOrthogonalGroup`,
  `mul_hodgeStar3_mul_transpose_of_mem_specialOrthogonalGroup`.
- Eq. (15): `charpoly_map_ofReal_div_smul_hodgeStar3`,
  `hasEigenvalue_map_ofReal_div_smul_hodgeStar3_iff`,
  `nodup_eigenvalues_div_smul_hodgeStar3`,
  `setOf_div_smul_hodgeStar3_mulVec_eq_zero`,
  `ker_toEuclideanLin_div_smul_hodgeStar3`.
- Eq. (16): `hasDerivAt_larmor_iff_eq_rodriguesRotation`,
  `eq_orthogonal_decomp_of_hasDerivAt_larmor`,
  `exists_orthogonal_decomp_of_hasDerivAt_larmor`,
  `inner_eq_of_hasDerivAt_larmor`, `norm_eq_of_hasDerivAt_larmor`.
- Eq. (17): `rodriguesRotation`,
  `exp_smul_hodgeStar3_eq_rodriguesRotation`,
  `rodriguesRotation_mem_specialOrthogonalGroup`,
  `toLp_rodriguesRotation_mulVec`, `sum_sq_sub_rodriguesRotation`,
  `exp_div_smul_hodgeStar3`, `eq_rodriguesRotation_mul_of_hasDerivWithinAt`.

-/

public section

noncomputable section

namespace Papers.arxiv_1903_10884

open Polynomial Matrix
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. Three-dimensional Euclidean cross product -/

private lemma inner_fin3_eq (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_sq_fin3_eq (u : EuclideanSpace ℝ (Fin 3)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin3_eq]
  ring

/-- The three-dimensional Euclidean cross product on `EuclideanSpace ℝ (Fin 3)`, lifting
`Matrix.crossProduct` (`⨯₃`) across `WithLp.toLp 2` and `WithLp.ofLp`. -/
@[expose] def cross3 (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)

theorem cross3_def (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v = WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp) := rfl

@[simp, grind =] theorem ofLp_cross3 (u v : EuclideanSpace ℝ (Fin 3)) :
    (cross3 u v).ofLp = u.ofLp ⨯₃ v.ofLp := rfl

theorem cross3_apply (u v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    cross3 u v i = (u.ofLp ⨯₃ v.ofLp) i := rfl

@[simp, grind =] theorem cross3_apply_zero (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v 0 = u 1 * v 2 - u 2 * v 1 := by simp [cross3_apply, cross_apply]

@[simp, grind =] theorem cross3_apply_one (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v 1 = u 2 * v 0 - u 0 * v 2 := by simp [cross3_apply, cross_apply]

@[simp, grind =] theorem cross3_apply_two (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v 2 = u 0 * v 1 - u 1 * v 0 := by simp [cross3_apply, cross_apply]

@[simp, grind =] theorem cross3_zero_left (v : EuclideanSpace ℝ (Fin 3)) : cross3 0 v = 0 := by
  ext i; fin_cases i <;> simp

@[simp, grind =] theorem cross3_zero_right (u : EuclideanSpace ℝ (Fin 3)) : cross3 u 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- Left additivity of the Euclidean cross product. -/
theorem cross3_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    cross3 (u₁ + u₂) v = cross3 u₁ v + cross3 u₂ v := by
  ext i; fin_cases i <;> simp <;> ring

/-- Right additivity of the Euclidean cross product. -/
theorem cross3_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (v₁ + v₂) = cross3 u v₁ + cross3 u v₂ := by
  ext i; fin_cases i <;> simp <;> ring

/-- Left subtractivity of the Euclidean cross product. -/
theorem cross3_sub_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    cross3 (u₁ - u₂) v = cross3 u₁ v - cross3 u₂ v := by
  ext i; fin_cases i <;> simp <;> ring

/-- Right subtractivity of the Euclidean cross product. -/
theorem cross3_sub_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (v₁ - v₂) = cross3 u v₁ - cross3 u v₂ := by
  ext i; fin_cases i <;> simp <;> ring

@[simp, grind =] theorem cross3_neg_left (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 (-u) v = -cross3 u v := by ext i; fin_cases i <;> simp <;> ring

@[simp, grind =] theorem cross3_neg_right (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (-v) = -cross3 u v := by ext i; fin_cases i <;> simp <;> ring

@[simp, grind =] theorem cross3_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 (c • u) v = c • cross3 u v := by ext i; fin_cases i <;> simp <;> ring

@[simp, grind =] theorem cross3_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (c • v) = c • cross3 u v := by ext i; fin_cases i <;> simp <;> ring

/-- Skew-symmetry of the three-dimensional Euclidean cross product: `u × v = -(v × u)`. -/
theorem cross3_anticomm (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v = -cross3 v u := by ext i; fin_cases i <;> simp <;> ring

@[simp, grind =] theorem cross3_self (u : EuclideanSpace ℝ (Fin 3)) : cross3 u u = 0 := by
  ext i; fin_cases i <;> simp <;> ring

@[simp, grind =] theorem inner_cross3_left (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪cross3 u v, u⟫_ℝ = 0 := by
  rw [inner_fin3_eq]
  simp only [cross3_apply_zero, cross3_apply_one, cross3_apply_two]
  ring

@[simp, grind =] theorem inner_cross3_right (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪cross3 u v, v⟫_ℝ = 0 := by
  rw [inner_fin3_eq]
  simp only [cross3_apply_zero, cross3_apply_one, cross3_apply_two]
  ring

@[simp, grind =] theorem inner_left_cross3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, cross3 u v⟫_ℝ = 0 := by rw [real_inner_comm, inner_cross3_left]

@[simp, grind =] theorem inner_right_cross3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, cross3 u v⟫_ℝ = 0 := by rw [real_inner_comm, inner_cross3_right]

/-- Vector triple product `(σ × B) × B = ⟪σ, B⟫_ℝ • B - ‖B‖ ^ 2 • σ`. -/
theorem cross3_cross3_self_right (σ B : EuclideanSpace ℝ (Fin 3)) :
    cross3 (cross3 σ B) B = ⟪σ, B⟫_ℝ • B - ‖B‖ ^ 2 • σ := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, inner_fin3_eq, norm_sq_fin3_eq, cross3_apply_zero, cross3_apply_one,
      cross3_apply_two] <;>
    ring

/-- Lagrange's identity for the Euclidean cross product:
`‖u × v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2`. -/
theorem norm_cross3_sq (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖cross3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 := by
  rw [norm_sq_fin3_eq, norm_sq_fin3_eq, norm_sq_fin3_eq, inner_fin3_eq]
  simp only [cross3_apply_zero, cross3_apply_one, cross3_apply_two]
  ring

/-- Submultiplicativity of the Euclidean cross product norm: `‖u × v‖ ≤ ‖u‖ * ‖v‖`. -/
theorem norm_cross3_le (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖cross3 u v‖ ≤ ‖u‖ * ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, norm_cross3_sq]
  linarith [sq_nonneg ⟪u, v⟫_ℝ]

/-- When `u` and `v` are orthogonal, `‖u × v‖ = ‖u‖ * ‖v‖`. -/
theorem norm_cross3_of_inner_eq_zero {u v : EuclideanSpace ℝ (Fin 3)} (h : ⟪u, v⟫_ℝ = 0) :
    ‖cross3 u v‖ = ‖u‖ * ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, norm_cross3_sq, h]
  ring

/-- Every vector in `EuclideanSpace ℝ (Fin 3)` admits a unit vector orthogonal to it. -/
theorem exists_norm_eq_one_and_inner_eq_zero (B : EuclideanSpace ℝ (Fin 3)) :
    ∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 ∧ ⟪u, B⟫_ℝ = 0 := by
  by_cases h01 : B 0 = 0 ∧ B 1 = 0
  · refine ⟨WithLp.toLp 2 ![1, 0, 0], ?_, ?_⟩
    · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [norm_sq_fin3_eq]
      norm_num
    · rw [inner_fin3_eq, h01.1, h01.2]
      norm_num
  · let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-B 1, B 0, 0]
    have hw_sq : ‖w‖ ^ 2 = B 0 ^ 2 + B 1 ^ 2 := by
      rw [norm_sq_fin3_eq]
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
      ring
    have hw_ne : ‖w‖ ≠ 0 := by
      intro hzero
      rw [hzero] at hw_sq
      have hB0 : B 0 = 0 := by nlinarith [sq_nonneg (B 0), sq_nonneg (B 1)]
      have hB1 : B 1 = 0 := by nlinarith [sq_nonneg (B 0), sq_nonneg (B 1)]
      exact h01 ⟨hB0, hB1⟩
    refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
    · rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ hw_ne]
    · rw [inner_smul_left, RCLike.conj_to_real, inner_fin3_eq]
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
      ring


/-! ### 2. Three-dimensional Hodge star matrix and `SO(3)` equivariance -/


attribute [local instance 100] LieRing.ofAssociativeRing

/-- The skew-symmetric `3 × 3` Hodge star matrix `H(B)` associated with a vector
`B : EuclideanSpace ℝ (Fin 3)`, defined as `-TauCeti.crossProductMatrix ℝ B.ofLp` so that
`H(B) σ = σ × B`. -/
@[expose] def hodgeStar3 (B : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  -TauCeti.crossProductMatrix ℝ B.ofLp

theorem hodgeStar3_def (B : EuclideanSpace ℝ (Fin 3)) :
    hodgeStar3 B = -TauCeti.crossProductMatrix ℝ B.ofLp := rfl

/-- Explicit `3 × 3` entrywise formula for the Hodge star matrix `H(B)`:
`![![0, B 2, -B 1], ![-B 2, 0, B 0], ![B 1, -B 0, 0]]`. -/
theorem hodgeStar3_eq_of (B : EuclideanSpace ℝ (Fin 3)) :
    hodgeStar3 B = Matrix.of ![![0, B 2, -B 1], ![-B 2, 0, B 0], ![B 1, -B 0, 0]] := by
  rw [hodgeStar3_def, TauCeti.crossProductMatrix_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp, grind =]
theorem hodgeStar3_apply_same (B : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    hodgeStar3 B i i = 0 := by
  rw [hodgeStar3_eq_of]
  fin_cases i <;> rfl

@[simp, grind =]
theorem hodgeStar3_zero : hodgeStar3 0 = 0 := by
  rw [hodgeStar3_def, WithLp.ofLp_zero, map_zero, neg_zero]

/-- Additivity of the Hodge star map `B ↦ H(B)`. -/
theorem hodgeStar3_add (B₁ B₂ : EuclideanSpace ℝ (Fin 3)) :
    hodgeStar3 (B₁ + B₂) = hodgeStar3 B₁ + hodgeStar3 B₂ := by
  rw [hodgeStar3_def, hodgeStar3_def, hodgeStar3_def, WithLp.ofLp_add, map_add, neg_add]

@[simp, grind =]
theorem hodgeStar3_neg (B : EuclideanSpace ℝ (Fin 3)) :
    hodgeStar3 (-B) = -hodgeStar3 B := by
  rw [hodgeStar3_def, hodgeStar3_def, WithLp.ofLp_neg, map_neg, neg_neg]

/-- Subtractivity of the Hodge star map `B ↦ H(B)`. -/
theorem hodgeStar3_sub (B₁ B₂ : EuclideanSpace ℝ (Fin 3)) :
    hodgeStar3 (B₁ - B₂) = hodgeStar3 B₁ - hodgeStar3 B₂ := by
  rw [sub_eq_add_neg, hodgeStar3_add, hodgeStar3_neg, sub_eq_add_neg]

@[simp, grind =]
theorem hodgeStar3_smul (c : ℝ) (B : EuclideanSpace ℝ (Fin 3)) :
    hodgeStar3 (c • B) = c • hodgeStar3 B := by
  rw [hodgeStar3_def, hodgeStar3_def, WithLp.ofLp_smul, map_smul, smul_neg]

/-- Bundled `ℝ`-linear map `B ↦ H(B)` from `EuclideanSpace ℝ (Fin 3)` to
`Matrix (Fin 3) (Fin 3) ℝ`. -/
@[expose] def hodgeStar3Linear : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun := hodgeStar3
  map_add' := hodgeStar3_add
  map_smul' := hodgeStar3_smul

theorem hodgeStar3Linear_def :
    (hodgeStar3Linear : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ) = hodgeStar3 := rfl

@[simp, grind =]
theorem hodgeStar3Linear_apply (B : EuclideanSpace ℝ (Fin 3)) :
    hodgeStar3Linear B = hodgeStar3 B := rfl

/-- Bundled continuous `ℝ`-linear map `B ↦ H(B)` from `EuclideanSpace ℝ (Fin 3)` to
`Matrix (Fin 3) (Fin 3) ℝ` equipped with the `L²` operator norm. -/
@[expose] def hodgeStar3CLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  hodgeStar3Linear.toContinuousLinearMap

theorem hodgeStar3CLM_def :
    hodgeStar3CLM = hodgeStar3Linear.toContinuousLinearMap := rfl

@[simp, grind =]
theorem hodgeStar3CLM_apply (B : EuclideanSpace ℝ (Fin 3)) :
    hodgeStar3CLM B = hodgeStar3 B := rfl

/-- Chain rule for differentiating `s ↦ H(B s)` along a curve `B : ℝ → EuclideanSpace ℝ (Fin 3)`. -/
theorem hasDerivAt_hodgeStar3 {B : ℝ → EuclideanSpace ℝ (Fin 3)}
    {B' : EuclideanSpace ℝ (Fin 3)} {s : ℝ} (hB : HasDerivAt B B' s) :
    HasDerivAt (fun t ↦ hodgeStar3 (B t)) (hodgeStar3 B') s :=
  hodgeStar3CLM.hasFDerivAt.comp_hasDerivAt s hB

/-- Injectivity of the Hodge star map `B ↦ H(B)`. -/
theorem hodgeStar3_injective : Function.Injective hodgeStar3 := by
  intro B₁ B₂ h
  have h12 := congrFun (congrFun h 1) 2
  have h20 := congrFun (congrFun h 2) 0
  have h01 := congrFun (congrFun h 0) 1
  rw [hodgeStar3_eq_of, hodgeStar3_eq_of] at h12 h20 h01
  ext i
  fin_cases i
  · simpa using h12
  · simpa using h20
  · simpa using h01

@[simp, grind =]
theorem hodgeStar3_inj {B₁ B₂ : EuclideanSpace ℝ (Fin 3)} :
    hodgeStar3 B₁ = hodgeStar3 B₂ ↔ B₁ = B₂ :=
  hodgeStar3_injective.eq_iff

@[simp, grind =]
theorem hodgeStar3_eq_zero {B : EuclideanSpace ℝ (Fin 3)} :
    hodgeStar3 B = 0 ↔ B = 0 := by
  rw [← hodgeStar3_zero, hodgeStar3_inj]

/-- Skew-symmetry of the Hodge star matrix: `H(B)ᵀ = -H(B)`. -/
@[simp, grind =]
theorem transpose_hodgeStar3 (B : EuclideanSpace ℝ (Fin 3)) :
    (hodgeStar3 B)ᵀ = -hodgeStar3 B := by
  rw [hodgeStar3_def, transpose_neg, TauCeti.transpose_crossProductMatrix, neg_neg]

/-- For every `B : EuclideanSpace ℝ (Fin 3)`, `H(B)` belongs to the real orthogonal Lie algebra
`so(3)`. -/
theorem hodgeStar3_mem_so (B : EuclideanSpace ℝ (Fin 3)) :
    hodgeStar3 B ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ :=
  (LieAlgebra.Orthogonal.mem_so (Fin 3) ℝ (hodgeStar3 B)).mpr (transpose_hodgeStar3 B)

@[simp, grind =]
theorem trace_hodgeStar3 (B : EuclideanSpace ℝ (Fin 3)) :
    Matrix.trace (hodgeStar3 B) = 0 := by
  simp [Matrix.trace]

/-- Frobenius trace pairing of Hodge star matrices:
`trace (H(B₁)ᵀ * H(B₂)) = 2 * ⟪B₁, B₂⟫_ℝ`. -/
theorem trace_transpose_hodgeStar3_mul_hodgeStar3 (B₁ B₂ : EuclideanSpace ℝ (Fin 3)) :
    Matrix.trace ((hodgeStar3 B₁)ᵀ * hodgeStar3 B₂) = 2 * ⟪B₁, B₂⟫_ℝ := by
  rw [hodgeStar3_eq_of B₁, hodgeStar3_eq_of B₂, PiLp.inner_apply, Fin.sum_univ_three,
    Matrix.trace_fin_three]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, RCLike.inner_apply, conj_trivial]
  ring

/-- Matrix–vector action of `H(B)`: `H(B) *ᵥ v = v ⨯₃ B.ofLp`. -/
@[simp, grind =]
theorem hodgeStar3_mulVec (B : EuclideanSpace ℝ (Fin 3)) (v : Fin 3 → ℝ) :
    hodgeStar3 B *ᵥ v = v ⨯₃ B.ofLp := by
  rw [hodgeStar3_def, neg_mulVec, TauCeti.crossProductMatrix_mulVec, ← cross_anticomm, neg_neg]

/-- Euclidean cross-product bridge: `WithLp.toLp 2 (H(B) *ᵥ σ.ofLp) = σ × B`. -/
@[grind =]
theorem toLp_hodgeStar3_mulVec (B σ : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 (hodgeStar3 B *ᵥ σ.ofLp) = cross3 σ B := by
  rw [hodgeStar3_mulVec, cross3_def]

@[simp, grind =]
theorem toEuclideanCLM_hodgeStar3_apply (B σ : EuclideanSpace ℝ (Fin 3)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3) (hodgeStar3 B) σ =
      cross3 σ B := by
  ext i
  simp [cross3_apply]

/-- Exact `L²` operator norm of `H(B)`: `‖hodgeStar3 B‖ = ‖B‖`. -/
@[simp, grind =]
theorem norm_hodgeStar3 (B : EuclideanSpace ℝ (Fin 3)) :
    ‖hodgeStar3 B‖ = ‖B‖ := by
  rw [cstar_norm_def]
  refine le_antisymm ?_ ?_
  · refine (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3) (hodgeStar3 B)).opNorm_le_bound
      (norm_nonneg B) fun σ ↦ ?_
    rw [toEuclideanCLM_hodgeStar3_apply, mul_comm]
    exact norm_cross3_le σ B
  · obtain ⟨u, hu_norm, hu_orth⟩ := exists_norm_eq_one_and_inner_eq_zero B
    calc
      ‖B‖ = ‖u‖ * ‖B‖ := by rw [hu_norm, one_mul]
      _ = ‖cross3 u B‖ := (norm_cross3_of_inner_eq_zero hu_orth).symm
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3) (hodgeStar3 B) u‖ := by
        rw [toEuclideanCLM_hodgeStar3_apply]
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3) (hodgeStar3 B)‖ * ‖u‖ :=
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3) (hodgeStar3 B)).le_opNorm u
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3) (hodgeStar3 B)‖ := by rw [hu_norm, mul_one]

/-- `H(B)` annihilates its own axis vector `B`. -/
@[grind =]
theorem hodgeStar3_mulVec_self (B : EuclideanSpace ℝ (Fin 3)) :
    hodgeStar3 B *ᵥ B.ofLp = 0 := by
  rw [hodgeStar3_mulVec, cross_self]

/-- Quadratic action of `H(B)`:
`(H(B) ^ 2) *ᵥ σ.ofLp = ⟪σ, B⟫_ℝ • B.ofLp - ‖B‖ ^ 2 • σ.ofLp`. -/
theorem hodgeStar3_sq_mulVec (B σ : EuclideanSpace ℝ (Fin 3)) :
    (hodgeStar3 B ^ 2) *ᵥ σ.ofLp = ⟪σ, B⟫_ℝ • B.ofLp - ‖B‖ ^ 2 • σ.ofLp := by
  have h := congrArg WithLp.ofLp (cross3_cross3_self_right σ B)
  simpa [pow_two, ← mulVec_mulVec] using h

/-- Euclidean quadratic action of `H(B)`:
`WithLp.toLp 2 ((H(B) ^ 2) *ᵥ σ.ofLp) = ⟪σ, B⟫_ℝ • B - ‖B‖ ^ 2 • σ`. -/
theorem toLp_hodgeStar3_sq_mulVec (B σ : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 ((hodgeStar3 B ^ 2) *ᵥ σ.ofLp) = ⟪σ, B⟫_ℝ • B - ‖B‖ ^ 2 • σ := by
  rw [hodgeStar3_sq_mulVec]
  rfl

/-- Cubic polynomial identity for `H(B)`: `H(B) ^ 3 = -‖B‖ ^ 2 • H(B)`. -/
theorem hodgeStar3_pow_three (B : EuclideanSpace ℝ (Fin 3)) :
    hodgeStar3 B ^ 3 = -‖B‖ ^ 2 • hodgeStar3 B := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)
  let σ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 v
  have hv : v = σ.ofLp := rfl
  rw [hv, toLin'_apply, toLin'_apply, pow_succ', ← mulVec_mulVec, hodgeStar3_sq_mulVec,
    mulVec_sub, mulVec_smul, mulVec_smul, hodgeStar3_mulVec_self, smul_zero, zero_sub,
    neg_smul, neg_mulVec, smul_mulVec]

/-- For a unit vector `k` (`‖k‖ = 1`), `H(k) ^ 3 = -H(k)`. -/
theorem hodgeStar3_pow_three_of_norm_eq_one {k : EuclideanSpace ℝ (Fin 3)} (hk : ‖k‖ = 1) :
    hodgeStar3 k ^ 3 = -hodgeStar3 k := by
  rw [hodgeStar3_pow_three, hk, one_pow, neg_one_smul]

/-- Left `SO(3)` conjugation equivariance of `H(B)`: for `R ∈ SO(3)`,
`R * H(B) * Rᵀ = H(R B)`. -/
theorem mul_hodgeStar3_mul_transpose_of_mem_specialOrthogonalGroup
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (B : EuclideanSpace ℝ (Fin 3)) :
    R * hodgeStar3 B * Rᵀ = hodgeStar3 (WithLp.toLp 2 (R *ᵥ B.ofLp)) := by
  have hRRt : R * Rᵀ = 1 :=
    Unitary.mul_star_self_of_mem (mem_specialOrthogonalGroup_iff.mp hR).1
  refine Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)
  simp only [toLin'_apply, ← mulVec_mulVec, hodgeStar3_mulVec]
  rw [← Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup hR (Rᵀ *ᵥ v) B.ofLp,
    mulVec_mulVec, hRRt, one_mulVec]

/-- Transpose `SO(3)` conjugation equivariance of `H(B)`: for `R ∈ SO(3)`,
`Rᵀ * H(B) * R = H(Rᵀ B)`. -/
theorem transpose_mul_hodgeStar3_mul_of_mem_specialOrthogonalGroup
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (B : EuclideanSpace ℝ (Fin 3)) :
    Rᵀ * hodgeStar3 B * R = hodgeStar3 (WithLp.toLp 2 (Rᵀ *ᵥ B.ofLp)) := by
  have hRt : Rᵀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    obtain ⟨horth, hdet⟩ := mem_specialOrthogonalGroup_iff.mp hR
    exact mem_specialOrthogonalGroup_iff.mpr ⟨Unitary.star_mem horth, by rw [det_transpose, hdet]⟩
  simpa only [transpose_transpose] using
    mul_hodgeStar3_mul_transpose_of_mem_specialOrthogonalGroup hRt B

/-! ### 3. Spectrum and nullspace of the Larmor generator `(γ_N / v) H(B)` -/

private lemma charmatrix_map_ofReal_smul_hodgeStar3 (c : ℝ) (B : EuclideanSpace ℝ (Fin 3)) :
    Matrix.charmatrix ((c • hodgeStar3 B).map Complex.ofReal) =
      Matrix.of ![![X, -C (↑(c * B 2) : ℂ), C (↑(c * B 1) : ℂ)],
        ![C (↑(c * B 2) : ℂ), X, -C (↑(c * B 0) : ℂ)],
        ![-C (↑(c * B 1) : ℂ), C (↑(c * B 0) : ℂ), X]] := by
  rw [hodgeStar3_eq_of]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.charmatrix, Matrix.scalar_apply]

/-- Characteristic polynomial of the complexified scalar multiple `(c • H(B)).map Complex.ofReal`:
`X * (X - C (I * ↑(c * ‖B‖))) * (X + C (I * ↑(c * ‖B‖)))`. -/
theorem charpoly_map_ofReal_smul_hodgeStar3 (c : ℝ) (B : EuclideanSpace ℝ (Fin 3)) :
    ((c • hodgeStar3 B).map Complex.ofReal).charpoly =
      X * (X - C (Complex.I * ↑(c * ‖B‖))) * (X + C (Complex.I * ↑(c * ‖B‖))) := by
  have hnorm : (‖B‖ : ℂ) ^ 2 = (B 0 : ℂ) ^ 2 + (B 1 : ℂ) ^ 2 + (B 2 : ℂ) ^ 2 := by
    have hR : ‖B‖ ^ 2 = B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    exact_mod_cast hR
  have hI : (Complex.I * ↑(c * ‖B‖)) ^ 2 = -((c : ℂ) ^ 2 * (‖B‖ : ℂ) ^ 2) := by
    push_cast
    rw [mul_pow, Complex.I_sq]
    ring
  have hrhs : X * (X - C (Complex.I * ↑(c * ‖B‖))) * (X + C (Complex.I * ↑(c * ‖B‖))) =
      X ^ 3 + (C (↑(c * B 0) : ℂ) ^ 2 + C (↑(c * B 1) : ℂ) ^ 2 +
        C (↑(c * B 2) : ℂ) ^ 2) * X := by
    calc
      X * (X - C (Complex.I * ↑(c * ‖B‖))) * (X + C (Complex.I * ↑(c * ‖B‖)))
        = X * (X ^ 2 - C (Complex.I * ↑(c * ‖B‖)) ^ 2) := by ring
      _ = X * (X ^ 2 - C ((Complex.I * ↑(c * ‖B‖)) ^ 2)) := by rw [C_pow]
      _ = X ^ 3 + (C (↑(c * B 0) : ℂ) ^ 2 + C (↑(c * B 1) : ℂ) ^ 2 +
            C (↑(c * B 2) : ℂ) ^ 2) * X := by
          rw [hI, hnorm, map_neg]
          push_cast
          simp only [map_mul, map_add, map_pow]
          ring
  rw [hrhs, Matrix.charpoly, charmatrix_map_ofReal_smul_hodgeStar3, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  ring

/-- Characteristic polynomial of the complexified Larmor matrix
`(((γ_N / v) • H(B)).map Complex.ofReal)`:
`X * (X - C (I * ↑(γ_N / v * ‖B‖))) * (X + C (I * ↑(γ_N / v * ‖B‖)))`. -/
theorem charpoly_map_ofReal_div_smul_hodgeStar3 (γ_N v : ℝ) (B : EuclideanSpace ℝ (Fin 3)) :
    (((γ_N / v) • hodgeStar3 B).map Complex.ofReal).charpoly =
      X * (X - C (Complex.I * ↑(γ_N / v * ‖B‖))) *
        (X + C (Complex.I * ↑(γ_N / v * ‖B‖))) :=
  charpoly_map_ofReal_smul_hodgeStar3 (γ_N / v) B

/-- Exact eigenvalues of `(c • H(B)).map Complex.ofReal` over `ℂ`: `0`, `I * ↑(c * ‖B‖)`, and
`-I * ↑(c * ‖B‖)`. -/
theorem hasEigenvalue_map_ofReal_smul_hodgeStar3_iff (c : ℝ) (B : EuclideanSpace ℝ (Fin 3))
    (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' ((c • hodgeStar3 B).map Complex.ofReal)) μ ↔
      μ = 0 ∨ μ = Complex.I * ↑(c * ‖B‖) ∨ μ = -(Complex.I * ↑(c * ‖B‖)) := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',
    charpoly_map_ofReal_smul_hodgeStar3, Polynomial.IsRoot.def]
  simp only [eval_mul, eval_add, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero,
    add_eq_zero_iff_eq_neg, or_assoc]

/-- Exact eigenvalues of the complexified Larmor matrix `((γ_N / v) • H(B)).map Complex.ofReal`
over `ℂ`: `0`, `I * ↑(γ_N / v * ‖B‖)`, and `-I * ↑(γ_N / v * ‖B‖)`. -/
theorem hasEigenvalue_map_ofReal_div_smul_hodgeStar3_iff (γ_N v : ℝ)
    (B : EuclideanSpace ℝ (Fin 3)) (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' (((γ_N / v) • hodgeStar3 B).map Complex.ofReal)) μ ↔
      μ = 0 ∨ μ = Complex.I * ↑(γ_N / v * ‖B‖) ∨ μ = -Complex.I * ↑(γ_N / v * ‖B‖) := by
  simpa only [neg_mul] using hasEigenvalue_map_ofReal_smul_hodgeStar3_iff (γ_N / v) B μ

/-- When `γ_N ≠ 0`, `v ≠ 0`, and `B ≠ 0`, the three complex eigenvalues `0`,
`I * ↑(γ_N / v * ‖B‖)`, and `-I * ↑(γ_N / v * ‖B‖)` of `((γ_N / v) • H(B)).map Complex.ofReal`
are pairwise distinct. -/
theorem nodup_eigenvalues_div_smul_hodgeStar3 {γ_N v : ℝ} (hγ : γ_N ≠ 0) (hv : v ≠ 0)
    {B : EuclideanSpace ℝ (Fin 3)} (hB : B ≠ 0) :
    ([0, Complex.I * ↑(γ_N / v * ‖B‖), -Complex.I * ↑(γ_N / v * ‖B‖)] : List ℂ).Nodup := by
  have hω : (↑(γ_N / v * ‖B‖) : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (div_ne_zero hγ hv) (norm_ne_zero_iff.mpr hB)
  have hIω : Complex.I * ↑(γ_N / v * ‖B‖) ≠ 0 := mul_ne_zero Complex.I_ne_zero hω
  rw [List.nodup_cons, List.nodup_cons]
  refine ⟨?_, ?_, List.nodup_singleton _⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨hIω.symm, by simpa only [neg_mul, eq_neg_iff_add_eq_zero, zero_add] using hIω⟩
  · simp only [List.mem_singleton, neg_mul]
    intro h_eq
    have h2 : (2 : ℂ) * (Complex.I * ↑(γ_N / v * ‖B‖)) = 0 := by linear_combination h_eq
    exact hIω ((mul_eq_zero.mp h2).resolve_left two_ne_zero)

/-- For `γ_N ≠ 0`, `v ≠ 0`, and `B ≠ 0`, the real nullspace of `(γ_N / v) • H(B)` is the
one-dimensional line `ℝ ∙ B`. -/
theorem setOf_div_smul_hodgeStar3_mulVec_eq_zero {γ_N v : ℝ} (hγ : γ_N ≠ 0) (hv : v ≠ 0)
    {B : EuclideanSpace ℝ (Fin 3)} (hB : B ≠ 0) :
    {σ : EuclideanSpace ℝ (Fin 3) | ((γ_N / v) • hodgeStar3 B) *ᵥ σ.ofLp = 0} =
      (ℝ ∙ B : Set (EuclideanSpace ℝ (Fin 3))) := by
  have hc : γ_N / v ≠ 0 := div_ne_zero hγ hv
  have hBo : B.ofLp ≠ 0 := fun h ↦ hB (WithLp.ofLp_injective 2 h)
  ext σ
  simp only [Set.mem_ofPred_eq, smul_mulVec, smul_eq_zero, hc, false_or, hodgeStar3_mulVec,
    SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · intro hcross
    have hdep : ¬ LinearIndependent ℝ ![B.ofLp, σ.ofLp] := by
      rw [← crossProduct_ne_zero_iff_linearIndependent]
      rw [← cross_anticomm, hcross, neg_zero]
      exact not_not.mpr rfl
    rw [LinearIndependent.pair_iff' hBo, not_forall] at hdep
    obtain ⟨a, ha⟩ := hdep
    refine ⟨a, WithLp.ofLp_injective 2 ?_⟩
    simpa using not_ne_iff.mp ha
  · rintro ⟨a, rfl⟩
    have hz : cross3 (a • B) B = 0 := by simp
    exact congrArg WithLp.ofLp hz

/-- Submodule kernel formulation of the nullspace of `(γ_N / v) • H(B)`: for `γ_N ≠ 0`, `v ≠ 0`,
and `B ≠ 0`, `LinearMap.ker (Matrix.toEuclideanLin ((γ_N / v) • hodgeStar3 B)) = ℝ ∙ B`. -/
theorem ker_toEuclideanLin_div_smul_hodgeStar3 {γ_N v : ℝ} (hγ : γ_N ≠ 0) (hv : v ≠ 0)
    {B : EuclideanSpace ℝ (Fin 3)} (hB : B ≠ 0) :
    LinearMap.ker (Matrix.toEuclideanLin ((γ_N / v) • hodgeStar3 B)) = ℝ ∙ B := by
  refine SetLike.ext' ?_
  rw [← setOf_div_smul_hodgeStar3_mulVec_eq_zero hγ hv hB]
  ext σ
  simp only [SetLike.mem_coe, LinearMap.mem_ker, Set.mem_ofPred_eq]
  change WithLp.toLp 2 (((γ_N / v) • hodgeStar3 B) *ᵥ σ.ofLp) = 0 ↔ _
  exact ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ by rw [h]; rfl⟩

/-! ### 4. Rodrigues' rotation formula and properties on `SO(3)` -/

/-- Rodrigues' rotation matrix `R(k, ϕ) = I + sin ϕ • H(k) + (1 - cos ϕ) • H(k)²` associated with
axis vector `k : EuclideanSpace ℝ (Fin 3)` and rotation angle `ϕ : ℝ`. -/
@[expose]
def rodriguesRotation (k : EuclideanSpace ℝ (Fin 3)) (ϕ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 + Real.sin ϕ • hodgeStar3 k + (1 - Real.cos ϕ) • (hodgeStar3 k ^ 2)

theorem rodriguesRotation_def (k : EuclideanSpace ℝ (Fin 3)) (ϕ : ℝ) :
    rodriguesRotation k ϕ =
      1 + Real.sin ϕ • hodgeStar3 k + (1 - Real.cos ϕ) • (hodgeStar3 k ^ 2) := rfl

@[simp, grind =] theorem rodriguesRotation_zero (k : EuclideanSpace ℝ (Fin 3)) :
    rodriguesRotation k 0 = 1 := by simp [rodriguesRotation_def]

@[simp, grind =] theorem rodriguesRotation_zero_axis (ϕ : ℝ) :
    rodriguesRotation 0 ϕ = 1 := by simp [rodriguesRotation_def]

@[simp, grind =] theorem rodriguesRotation_add_two_pi (k : EuclideanSpace ℝ (Fin 3)) (ϕ : ℝ) :
    rodriguesRotation k (ϕ + 2 * Real.pi) = rodriguesRotation k ϕ := by
  simp [rodriguesRotation_def, Real.sin_add_two_pi, Real.cos_add_two_pi]

@[simp, grind =] theorem rodriguesRotation_sub_two_pi (k : EuclideanSpace ℝ (Fin 3)) (ϕ : ℝ) :
    rodriguesRotation k (ϕ - 2 * Real.pi) = rodriguesRotation k ϕ := by
  simp [rodriguesRotation_def, Real.sin_sub_two_pi, Real.cos_sub_two_pi]

@[simp, grind =] theorem rodriguesRotation_two_pi (k : EuclideanSpace ℝ (Fin 3)) :
    rodriguesRotation k (2 * Real.pi) = 1 := by simpa using rodriguesRotation_add_two_pi k 0

/-- Transpose of a Rodrigues matrix negates the rotation angle:
`(rodriguesRotation k ϕ)ᵀ = rodriguesRotation k (-ϕ)`. -/
@[simp, grind =]
theorem transpose_rodriguesRotation (k : EuclideanSpace ℝ (Fin 3)) (ϕ : ℝ) :
    (rodriguesRotation k ϕ)ᵀ = rodriguesRotation k (-ϕ) := by
  rw [rodriguesRotation_def, rodriguesRotation_def, transpose_add, transpose_add, transpose_one,
    transpose_smul, transpose_smul, transpose_pow, transpose_hodgeStar3, neg_sq, Real.sin_neg,
    Real.cos_neg, neg_smul, smul_neg]

/-- Reversing the rotation axis negates the rotation angle:
`rodriguesRotation (-k) ϕ = rodriguesRotation k (-ϕ)`. -/
@[simp, grind =]
theorem rodriguesRotation_neg_axis (k : EuclideanSpace ℝ (Fin 3)) (ϕ : ℝ) :
    rodriguesRotation (-k) ϕ = rodriguesRotation k (-ϕ) := by
  rw [rodriguesRotation_def, rodriguesRotation_def, hodgeStar3_neg, neg_sq, Real.sin_neg,
    Real.cos_neg, neg_smul, smul_neg]

/-- Axis fixation: `rodriguesRotation k ϕ` fixes `k` for every `ϕ : ℝ`. -/
@[simp, grind =]
theorem rodriguesRotation_mulVec_self (k : EuclideanSpace ℝ (Fin 3)) (ϕ : ℝ) :
    rodriguesRotation k ϕ *ᵥ k.ofLp = k.ofLp := by
  simp [rodriguesRotation_def, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]

private lemma hasDerivAt_rodriguesRotation_of_norm_eq_one {k : EuclideanSpace ℝ (Fin 3)}
    (hk : ‖k‖ = 1) (ϕ : ℝ) :
    HasDerivAt (rodriguesRotation k) (hodgeStar3 k * rodriguesRotation k ϕ) ϕ := by
  have hd1 : HasDerivAt (fun _ : ℝ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 ϕ :=
    hasDerivAt_const ϕ 1
  have hd2 : HasDerivAt (fun t : ℝ ↦ Real.sin t • hodgeStar3 k)
      (Real.cos ϕ • hodgeStar3 k) ϕ :=
    (Real.hasDerivAt_sin ϕ).smul_const (hodgeStar3 k)
  have hd3 : HasDerivAt (fun t : ℝ ↦ (1 - Real.cos t) • (hodgeStar3 k ^ 2))
      (Real.sin ϕ • (hodgeStar3 k ^ 2)) ϕ := by
    simpa only [neg_neg] using
      (HasDerivAt.const_sub 1 (Real.hasDerivAt_cos ϕ)).smul_const (hodgeStar3 k ^ 2)
  refine ((hd1.add hd2).add hd3).congr_deriv ?_
  rw [zero_add, rodriguesRotation_def, mul_add, mul_add, mul_one, mul_smul_comm, mul_smul_comm,
    ← pow_two, ← pow_succ', hodgeStar3_pow_three_of_norm_eq_one hk, smul_neg, sub_smul, one_smul,
    neg_sub]
  abel

/-- **Matrix exponential form of Rodrigues' rotation formula.** For any unit vector `k`
(`‖k‖ = 1`) and angle `ϕ : ℝ`, `exp (ϕ • H(k)) = rodriguesRotation k ϕ`. -/
theorem exp_smul_hodgeStar3_eq_rodriguesRotation {k : EuclideanSpace ℝ (Fin 3)}
    (hk : ‖k‖ = 1) (ϕ : ℝ) :
    NormedSpace.exp (ϕ • hodgeStar3 k) = rodriguesRotation k ϕ := by
  have h := TauCeti.eq_dysonSeriesLeft_mul continuous_const
    (hasDerivAt_rodriguesRotation_of_norm_eq_one hk) ϕ
  rw [TauCeti.dysonSeriesLeft_const, rodriguesRotation_zero, mul_one] at h
  exact h.symm

/-- For a unit vector `k` (`‖k‖ = 1`), `rodriguesRotation k ϕ` lies in `SO(3)`. -/
theorem rodriguesRotation_mem_specialOrthogonalGroup {k : EuclideanSpace ℝ (Fin 3)}
    (hk : ‖k‖ = 1) (ϕ : ℝ) :
    rodriguesRotation k ϕ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [← exp_smul_hodgeStar3_eq_rodriguesRotation hk, ← hodgeStar3_smul]
  exact Matrix.exp_mem_specialOrthogonalGroup_of_mem_so _ (hodgeStar3_mem_so (ϕ • k))

/-- Angle addition law for Rodrigues rotations around a unit axis `k` (`‖k‖ = 1`):
`rodriguesRotation k (ϕ₁ + ϕ₂) = rodriguesRotation k ϕ₁ * rodriguesRotation k ϕ₂`. -/
theorem rodriguesRotation_add {k : EuclideanSpace ℝ (Fin 3)} (hk : ‖k‖ = 1) (ϕ₁ ϕ₂ : ℝ) :
    rodriguesRotation k (ϕ₁ + ϕ₂) = rodriguesRotation k ϕ₁ * rodriguesRotation k ϕ₂ := by
  rw [← exp_smul_hodgeStar3_eq_rodriguesRotation hk,
    ← exp_smul_hodgeStar3_eq_rodriguesRotation hk,
    ← exp_smul_hodgeStar3_eq_rodriguesRotation hk, add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl (hodgeStar3 k)).smul_left ϕ₁).smul_right ϕ₂)

/-- Matrix inverse of a Rodrigues rotation around a unit axis `k` (`‖k‖ = 1`):
`(rodriguesRotation k ϕ)⁻¹ = rodriguesRotation k (-ϕ)`. -/
@[simp, grind =]
theorem inv_rodriguesRotation {k : EuclideanSpace ℝ (Fin 3)} (hk : ‖k‖ = 1) (ϕ : ℝ) :
    (rodriguesRotation k ϕ)⁻¹ = rodriguesRotation k (-ϕ) := by
  rw [← exp_smul_hodgeStar3_eq_rodriguesRotation hk,
    ← exp_smul_hodgeStar3_eq_rodriguesRotation hk, neg_smul, Matrix.exp_neg]

/-- Action of `rodriguesRotation k ϕ` (`‖k‖ = 1`) on a vector `σ : EuclideanSpace ℝ (Fin 3)`
decomposed into its component along `k` and rotated orthogonal components. -/
theorem toLp_rodriguesRotation_mulVec {k : EuclideanSpace ℝ (Fin 3)} (hk : ‖k‖ = 1) (ϕ : ℝ)
    (σ : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 (rodriguesRotation k ϕ *ᵥ σ.ofLp) =
      ⟪σ, k⟫_ℝ • k + Real.cos ϕ • (σ - ⟪σ, k⟫_ℝ • k) +
        Real.sin ϕ • cross3 (σ - ⟪σ, k⟫_ℝ • k) k := by
  have hcross : cross3 (σ - ⟪σ, k⟫_ℝ • k) k = cross3 σ k := by
    rw [cross3_sub_left, cross3_smul_left,
      cross3_self, smul_zero, sub_zero]
  rw [hcross, rodriguesRotation_def, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, smul_mulVec]
  change σ + Real.sin ϕ • WithLp.toLp 2 (hodgeStar3 k *ᵥ σ.ofLp) +
      (1 - Real.cos ϕ) • WithLp.toLp 2 ((hodgeStar3 k ^ 2) *ᵥ σ.ofLp) = _
  rw [toLp_hodgeStar3_mulVec, toLp_hodgeStar3_sq_mulVec, hk, one_pow, one_smul]
  module

/-- Trace of a Rodrigues rotation around a unit axis `k` (`‖k‖ = 1`):
`trace (rodriguesRotation k ϕ) = 1 + 2 * cos ϕ`. -/
theorem trace_rodriguesRotation {k : EuclideanSpace ℝ (Fin 3)} (hk : ‖k‖ = 1) (ϕ : ℝ) :
    Matrix.trace (rodriguesRotation k ϕ) = 1 + 2 * Real.cos ϕ := by
  have htr_sq : Matrix.trace (hodgeStar3 k ^ 2) = -2 := by
    have hpair := trace_transpose_hodgeStar3_mul_hodgeStar3 k k
    rw [transpose_hodgeStar3, neg_mul, trace_neg, ← pow_two, real_inner_self_eq_norm_sq, hk,
      one_pow, mul_one] at hpair
    linarith
  rw [rodriguesRotation_def, trace_add, trace_add, trace_one, Fintype.card_fin, Nat.cast_ofNat,
    trace_smul, trace_hodgeStar3, smul_zero, add_zero, trace_smul, htr_sq, smul_eq_mul]
  ring

/-- Exact squared Frobenius distance between two coaxial Rodrigues rotations (`‖k‖ = 1`):
`∑ i, ∑ j, (rodriguesRotation k ϕ₁ i j - rodriguesRotation k ϕ₂ i j) ^ 2 =
4 * (1 - cos (ϕ₁ - ϕ₂))`. -/
theorem sum_sq_sub_rodriguesRotation {k : EuclideanSpace ℝ (Fin 3)} (hk : ‖k‖ = 1)
    (ϕ₁ ϕ₂ : ℝ) :
    ∑ i, ∑ j, (rodriguesRotation k ϕ₁ i j - rodriguesRotation k ϕ₂ i j) ^ 2 =
      4 * (1 - Real.cos (ϕ₁ - ϕ₂)) := by
  set R₁ := rodriguesRotation k ϕ₁
  set R₂ := rodriguesRotation k ϕ₂
  have h1 : R₁ᵀ * R₁ = 1 :=
    Unitary.star_mul_self_of_mem
      (mem_specialOrthogonalGroup_iff.mp (rodriguesRotation_mem_specialOrthogonalGroup hk ϕ₁)).1
  have h2 : R₂ᵀ * R₂ = 1 :=
    Unitary.star_mul_self_of_mem
      (mem_specialOrthogonalGroup_iff.mp (rodriguesRotation_mem_specialOrthogonalGroup hk ϕ₂)).1
  have h12 : R₁ᵀ * R₂ = rodriguesRotation k (ϕ₂ - ϕ₁) := by
    rw [transpose_rodriguesRotation, ← rodriguesRotation_add hk, neg_add_eq_sub]
  have htrace : ∑ i, ∑ j, (R₁ i j - R₂ i j) ^ 2 =
      Matrix.trace ((R₁ - R₂)ᵀ * (R₁ - R₂)) := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have h21 : Matrix.trace (R₂ᵀ * R₁) = Matrix.trace (R₁ᵀ * R₂) := by
    rw [← Matrix.trace_transpose (R₂ᵀ * R₁), transpose_mul, transpose_transpose]
  rw [htrace, transpose_sub, sub_mul, mul_sub, mul_sub, h1, h2, trace_sub, trace_sub, trace_sub,
    trace_one, Fintype.card_fin, Nat.cast_ofNat, h21, h12, trace_rodriguesRotation hk,
    ← Real.cos_neg (ϕ₂ - ϕ₁), neg_sub]
  ring

/-! ### 5. Constant-field Larmor ODE solution and orthogonal decomposition -/

/-- Matrix exponential of the constant-field Larmor generator `(γ_N * s / v) • H(B)` for a
nonzero magnetic field `B ≠ 0` and nonzero speed `v ≠ 0`. -/
theorem exp_div_smul_hodgeStar3 {B : EuclideanSpace ℝ (Fin 3)} (hB : B ≠ 0)
    {v : ℝ} (hv : v ≠ 0) (γ_N s : ℝ) :
    NormedSpace.exp ((γ_N * s / v) • hodgeStar3 B) =
      rodriguesRotation (‖B‖⁻¹ • B) (γ_N * ‖B‖ * s / v) := by
  have hBn : ‖B‖ ≠ 0 := norm_ne_zero_iff.mpr hB
  have hk : ‖‖B‖⁻¹ • B‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ hBn]
  rw [← exp_smul_hodgeStar3_eq_rodriguesRotation hk, hodgeStar3_smul, smul_smul]
  refine congrArg (fun c : ℝ ↦ NormedSpace.exp (c • hodgeStar3 B)) ?_
  rw [div_eq_iff hv, mul_right_comm, div_mul_cancel₀ _ hv, mul_right_comm (γ_N * ‖B‖) s ‖B‖⁻¹,
    mul_assoc γ_N ‖B‖ ‖B‖⁻¹, mul_inv_cancel₀ hBn, mul_one]

private lemma hasDerivAt_rodrigues_larmor_curve {B : EuclideanSpace ℝ (Fin 3)} (hB : B ≠ 0)
    {v : ℝ} (hv : v ≠ 0) (γ_N : ℝ) (σ₀ : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    HasDerivAt
      (fun t ↦ WithLp.toLp 2 (rodriguesRotation (‖B‖⁻¹ • B) (γ_N * ‖B‖ * t / v) *ᵥ σ₀.ofLp))
      ((γ_N / v) • cross3
        (WithLp.toLp 2 (rodriguesRotation (‖B‖⁻¹ • B) (γ_N * ‖B‖ * s / v) *ᵥ σ₀.ofLp)) B) s := by
  have hBn : ‖B‖ ≠ 0 := norm_ne_zero_iff.mpr hB
  have hk : ‖‖B‖⁻¹ • B‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ hBn]
  have hφ : HasDerivAt (fun t : ℝ ↦ γ_N * ‖B‖ * t / v) (γ_N * ‖B‖ / v) s :=
    (((hasDerivAt_id' s).const_mul (γ_N * ‖B‖)).div_const v).congr_deriv (by ring)
  have hR : HasDerivAt (fun t : ℝ ↦ rodriguesRotation (‖B‖⁻¹ • B) (γ_N * ‖B‖ * t / v))
      ((γ_N * ‖B‖ / v) •
        (hodgeStar3 (‖B‖⁻¹ • B) * rodriguesRotation (‖B‖⁻¹ • B) (γ_N * ‖B‖ * s / v))) s := by
    change HasDerivAt (rodriguesRotation (‖B‖⁻¹ • B) ∘ fun t ↦ γ_N * ‖B‖ * t / v) _ s
    exact (hasDerivAt_rodriguesRotation_of_norm_eq_one hk (γ_N * ‖B‖ * s / v)).scomp s hφ
  let evalCLM : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) σ₀).comp
      (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin 3) (n := Fin 3) ≪≫ₗ
        LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap
  have heval (A : Matrix (Fin 3) (Fin 3) ℝ) :
      evalCLM A = WithLp.toLp 2 (A *ᵥ σ₀.ofLp) := by
    ext i
    simp [evalCLM]
  have hcurve := evalCLM.hasFDerivAt.comp_hasDerivAt s hR
  have hscale : (γ_N * ‖B‖ / v) * ‖B‖⁻¹ = γ_N / v := by
    rw [eq_div_iff hv, mul_right_comm, div_mul_cancel₀ _ hv, mul_assoc, mul_inv_cancel₀ hBn,
      mul_one]
  refine (hcurve.congr_of_eventuallyEq (.of_forall fun t ↦ (heval _).symm)).congr_deriv ?_
  rw [heval, hodgeStar3_smul, smul_mul_assoc, smul_smul, hscale, smul_mulVec, ← mulVec_mulVec]
  change WithLp.toLp 2 ((γ_N / v) • (hodgeStar3 B *ᵥ
      (rodriguesRotation (‖B‖⁻¹ • B) (γ_N * ‖B‖ * s / v) *ᵥ σ₀.ofLp))) = _
  rw [WithLp.toLp_smul, ← toLp_hodgeStar3_mulVec]

/-- **Constant-field Larmor ODE solution via Rodrigues rotation.** For constant `B ≠ 0` and
`v ≠ 0`, a curve `σ : ℝ → EuclideanSpace ℝ (Fin 3)` solves
`∀ s, HasDerivAt σ ((γ_N / v) • (σ s × B)) s` if and only if
`∀ s, σ s = WithLp.toLp 2 (rodriguesRotation (‖B‖⁻¹ • B) (γ_N * ‖B‖ * s / v) *ᵥ (σ 0).ofLp)`. -/
theorem hasDerivAt_larmor_iff_eq_rodriguesRotation {B : EuclideanSpace ℝ (Fin 3)} (hB : B ≠ 0)
    {v : ℝ} (hv : v ≠ 0) (γ_N : ℝ) (σ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    (∀ s, HasDerivAt σ ((γ_N / v) • cross3 (σ s) B) s) ↔
      ∀ s, σ s =
        WithLp.toLp 2 (rodriguesRotation (‖B‖⁻¹ • B) (γ_N * ‖B‖ * s / v) *ᵥ (σ 0).ofLp) := by
  constructor
  · intro hσ s
    let M : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (γ_N / v) • Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3) (hodgeStar3 B)
    have hM_apply (x : EuclideanSpace ℝ (Fin 3)) :
        M x = (γ_N / v) • cross3 x B := by
      simp [M]
    let g : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
      WithLp.toLp 2 (rodriguesRotation (‖B‖⁻¹ • B) (γ_N * ‖B‖ * t / v) *ᵥ (σ 0).ofLp)
    have hσ' : ∀ t, HasDerivAt σ (M (σ t)) t := fun t ↦ by rw [hM_apply]; exact hσ t
    have hg' : ∀ t, HasDerivAt g (M (g t)) t := fun t ↦ by
      rw [hM_apply]
      exact hasDerivAt_rodrigues_larmor_curve hB hv γ_N (σ 0) t
    have hg0 : g 0 = σ 0 := by
      simp [g]
    calc
      σ s = TauCeti.dysonSeriesLeft (fun _ ↦ M) s (σ 0) :=
        TauCeti.eq_dysonSeriesLeft_apply continuous_const hσ' s
      _ = TauCeti.dysonSeriesLeft (fun _ ↦ M) s (g 0) := by rw [hg0]
      _ = g s := (TauCeti.eq_dysonSeriesLeft_apply continuous_const hg' s).symm
  · intro h_eq s
    have hd := hasDerivAt_rodrigues_larmor_curve hB hv γ_N (σ 0) s
    rw [← h_eq s] at hd
    exact hd.congr_of_eventuallyEq (.of_forall h_eq)

/-- Conservation of the longitudinal spin component `⟪σ s, B⟫_ℝ` along any solution of the
constant-field Larmor equation. -/
theorem inner_eq_of_hasDerivAt_larmor {B : EuclideanSpace ℝ (Fin 3)} {γ_N v : ℝ}
    {σ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : ∀ s, HasDerivAt σ ((γ_N / v) • cross3 (σ s) B) s) (s : ℝ) :
    ⟪σ s, B⟫_ℝ = ⟪σ 0, B⟫_ℝ := by
  have hd (t : ℝ) : HasDerivAt (fun r ↦ ⟪σ r, B⟫_ℝ) 0 t := by
    refine ((hσ t).inner ℝ (hasDerivAt_const t B)).congr_deriv ?_
    rw [inner_smul_left, RCLike.conj_to_real, inner_cross3_right, mul_zero,
      inner_zero_right, add_zero]
  exact is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) s 0

/-- Conservation of the Euclidean spin norm `‖σ s‖` along any solution of the Larmor equation. -/
theorem norm_eq_of_hasDerivAt_larmor {B : ℝ → EuclideanSpace ℝ (Fin 3)} {γ_N v : ℝ}
    {σ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : ∀ s, HasDerivAt σ ((γ_N / v) • cross3 (σ s) (B s)) s) (s : ℝ) :
    ‖σ s‖ = ‖σ 0‖ := by
  have hd (t : ℝ) : HasDerivAt (fun r ↦ ⟪σ r, σ r⟫_ℝ) 0 t := by
    refine ((hσ t).inner ℝ (hσ t)).congr_deriv ?_
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_cross3_left,
      inner_left_cross3, mul_zero, add_zero]
  have hconst :=
    is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) s 0
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hconst
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hconst

/-- Explicit orthogonal harmonic decomposition of a constant-field Larmor solution (`B ≠ 0`,
`v ≠ 0`) into its fixed parallel projection `(⟪σ 0, B⟫_ℝ / ‖B‖ ^ 2) • B` and rotating orthogonal
vectors `wPos = σ 0 - (⟪σ 0, B⟫_ℝ / ‖B‖ ^ 2) • B` and `wNeg = wPos × (‖B‖⁻¹ • B)`. -/
theorem eq_orthogonal_decomp_of_hasDerivAt_larmor {B : EuclideanSpace ℝ (Fin 3)} (hB : B ≠ 0)
    {v : ℝ} (hv : v ≠ 0) (γ_N : ℝ) {σ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : ∀ s, HasDerivAt σ ((γ_N / v) • cross3 (σ s) B) s) :
    let c₁ : ℝ := ⟪σ 0, B⟫_ℝ / ‖B‖ ^ 2;
    let wPos : EuclideanSpace ℝ (Fin 3) := σ 0 - c₁ • B;
    let wNeg : EuclideanSpace ℝ (Fin 3) := cross3 wPos (‖B‖⁻¹ • B);
    ⟪wPos, B⟫_ℝ = 0 ∧ ⟪wNeg, B⟫_ℝ = 0 ∧
      ∀ s, σ s = c₁ • B + Real.cos (γ_N * ‖B‖ * s / v) • wPos +
        Real.sin (γ_N * ‖B‖ * s / v) • wNeg := by
  have hBn : ‖B‖ ≠ 0 := norm_ne_zero_iff.mpr hB
  have hk : ‖‖B‖⁻¹ • B‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ hBn]
  dsimp only
  set c₁ : ℝ := ⟪σ 0, B⟫_ℝ / ‖B‖ ^ 2
  set wPos : EuclideanSpace ℝ (Fin 3) := σ 0 - c₁ • B
  set wNeg : EuclideanSpace ℝ (Fin 3) := cross3 wPos (‖B‖⁻¹ • B)
  have hproj : ⟪σ 0, ‖B‖⁻¹ • B⟫_ℝ • (‖B‖⁻¹ • B) = c₁ • B := by
    rw [inner_smul_right, smul_smul]
    congr 1
    dsimp only [c₁]
    field_simp
  refine ⟨?_, ?_, fun s ↦ ?_⟩
  · rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    dsimp only [c₁]
    field_simp
    ring
  · dsimp only [wNeg]
    rw [cross3_smul_right, inner_smul_left, RCLike.conj_to_real,
      inner_cross3_right, mul_zero]
  · rw [(hasDerivAt_larmor_iff_eq_rodriguesRotation hB hv γ_N σ).mp hσ s,
      toLp_rodriguesRotation_mulVec hk, hproj]

/-- **Harmonic orthogonal decomposition of constant-field Larmor solutions.** For constant
`B ≠ 0` and `v ≠ 0`, every solution `σ` of `∀ s, HasDerivAt σ ((γ_N / v) • (σ s × B)) s` admits
scalars `c₁, c₂, c₃ : ℝ` and vectors `wPos, wNeg` orthogonal to `B` such that
`σ s = c₁ • B + (c₂ * cos (γ_N * ‖B‖ * s / v)) • wPos + (c₃ * sin (γ_N * ‖B‖ * s / v)) • wNeg`
for all `s : ℝ`, with `⟪σ s, B⟫_ℝ = ⟪σ 0, B⟫_ℝ`. -/
theorem exists_orthogonal_decomp_of_hasDerivAt_larmor {B : EuclideanSpace ℝ (Fin 3)} (hB : B ≠ 0)
    {v : ℝ} (hv : v ≠ 0) (γ_N : ℝ) {σ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : ∀ s, HasDerivAt σ ((γ_N / v) • cross3 (σ s) B) s) :
    ∃ (c₁ c₂ c₃ : ℝ) (wPos wNeg : EuclideanSpace ℝ (Fin 3)),
      ⟪wPos, B⟫_ℝ = 0 ∧ ⟪wNeg, B⟫_ℝ = 0 ∧
      (∀ s, σ s = c₁ • B + (c₂ * Real.cos (γ_N * ‖B‖ * s / v)) • wPos +
        (c₃ * Real.sin (γ_N * ‖B‖ * s / v)) • wNeg) ∧
      ∀ s, ⟪σ s, B⟫_ℝ = ⟪σ 0, B⟫_ℝ := by
  obtain ⟨hwPos, hwNeg, hsol⟩ := eq_orthogonal_decomp_of_hasDerivAt_larmor hB hv γ_N hσ
  refine ⟨⟪σ 0, B⟫_ℝ / ‖B‖ ^ 2, 1, 1, _, _, hwPos, hwNeg, fun s ↦ ?_,
    inner_eq_of_hasDerivAt_larmor hσ⟩
  simpa only [one_mul] using hsol s

/-- **Voxel matrix propagation formula.** On a compact ray segment `[s₀, s₁]` (`s₀ ≤ s₁`) on which
`B ≠ 0` is constant and `v ≠ 0`, any matrix transport solution `Φ : ℝ → Matrix (Fin 3) (Fin 3) ℝ`
satisfying `HasDerivWithinAt Φ (((γ_N / v) • H(B)) * Φ s) (Set.Icc s₀ s₁) s` for all
`s ∈ Set.Icc s₀ s₁` propagates across the segment via
`Φ s₁ = rodriguesRotation (‖B‖⁻¹ • B) (γ_N * ‖B‖ * (s₁ - s₀) / v) * Φ s₀`. -/
theorem eq_rodriguesRotation_mul_of_hasDerivWithinAt {B : EuclideanSpace ℝ (Fin 3)} (hB : B ≠ 0)
    {v : ℝ} (hv : v ≠ 0) (γ_N : ℝ) {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁)
    {Φ : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hΦ : ∀ s ∈ Set.Icc s₀ s₁,
      HasDerivWithinAt Φ (((γ_N / v) • hodgeStar3 B) * Φ s) (Set.Icc s₀ s₁) s) :
    Φ s₁ = rodriguesRotation (‖B‖⁻¹ • B) (γ_N * ‖B‖ * (s₁ - s₀) / v) * Φ s₀ := by
  rcases eq_or_lt_of_le hs with rfl | hlt
  · simp
  let A : Matrix (Fin 3) (Fin 3) ℝ := (γ_N / v) • hodgeStar3 B
  let G : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ NormedSpace.exp (-(s - s₀) • A) * Φ s
  have hUD : UniqueDiffOn ℝ (Set.Icc s₀ s₁) := uniqueDiffOn_Icc hlt
  have hG_deriv : ∀ s ∈ Set.Icc s₀ s₁, HasDerivWithinAt G 0 (Set.Icc s₀ s₁) s := by
    intro s hs_mem
    have hlin : HasDerivAt (fun t : ℝ ↦ -(t - s₀)) (-1) s :=
      ((hasDerivAt_id' s).sub_const s₀).neg
    have hexp : HasDerivWithinAt (fun t : ℝ ↦ NormedSpace.exp (-(t - s₀) • A))
        (-(NormedSpace.exp (-(s - s₀) • A) * A)) (Set.Icc s₀ s₁) s := by
      have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) A (-(s - s₀))).scomp s hlin
      exact (h1.congr_deriv (by simp)).hasDerivWithinAt
    refine (hexp.mul (hΦ s hs_mem)).congr_deriv ?_
    simp only [A, neg_mul, mul_assoc, neg_add_cancel]
  have hconst : G s₁ = G s₀ :=
    (convex_Icc s₀ s₁).is_const_of_fderivWithin_eq_zero
      (fun s hs_mem ↦ (hG_deriv s hs_mem).differentiableWithinAt)
      (fun s hs_mem ↦ by
        rw [(hG_deriv s hs_mem).hasFDerivWithinAt.fderivWithin (hUD s hs_mem)]
        simp)
      ⟨hs, le_rfl⟩ ⟨le_rfl, hs⟩
  have hG0 : G s₀ = Φ s₀ := by
    simp [G]
  have hmul : NormedSpace.exp ((s₁ - s₀) • A) * G s₁ = Φ s₁ := by
    dsimp only [G]
    rw [← mul_assoc, ← Matrix.exp_add_of_commute _ _
      (((Commute.refl A).smul_left (s₁ - s₀)).smul_right (-(s₁ - s₀))),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero, one_mul]
  have hexp_eq : NormedSpace.exp ((s₁ - s₀) • A) =
      rodriguesRotation (‖B‖⁻¹ • B) (γ_N * ‖B‖ * (s₁ - s₀) / v) := by
    rw [← exp_div_smul_hodgeStar3 hB hv γ_N (s₁ - s₀)]
    dsimp only [A]
    rw [smul_smul, mul_comm (s₁ - s₀) (γ_N / v), div_mul_eq_mul_div]
  rw [← hmul, hconst, hG0, hexp_eq]

end Papers.arxiv_1903_10884
