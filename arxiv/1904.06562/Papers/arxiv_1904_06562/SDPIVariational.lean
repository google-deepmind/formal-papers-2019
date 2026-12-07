module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Cao, Jianfeng Lu, "Tensorization of the
   strong data processing inequality for quantum chi-square divergences", arXiv:1904.06562 (v2),
   https://arxiv.org/abs/1904.06562v2, DOI: https://doi.org/10.22331/q-2019-10-28-199. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1904_06562.DataProcessing

import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Eigenvalue Formalism of SDPI Constants (`arXiv:1904.06562`)

Variational and spectral characterization of the quantum $\chi^2_{\kappa}$ strong data
processing inequality (SDPI) constant $\eta_{\chi^2_{\kappa}}(\mathcal{E}, \sigma)$ from Yu Cao
and Jianfeng Lu, *Tensorization of the strong data processing inequality for quantum chi-square
divergences* (`arXiv:1904.06562v2`, §2.3 lines 678–775):

## Main declarations

- `opInner_omegaOp_symm_re`, `opInner_omegaOp_symm_real`, `opInner_omegaOp_add_im_mul`: reality,
  symmetry, and Hermitian/skew-Hermitian orthogonal splitting for `opInner (omegaOp κ σ)`.
- `opInner_omegaOp_upsilonOp`, `upsilonOp_symm`, `upsilonOp_posSemidef`, `upsilonOp_self`,
  `upsilonOp_isStarPreservingMap`, `IsHermitian.upsilonOp`, `upsilonOp_trace`,
  `opInner_omegaOp_upsilonOp_le`, `upsilonOp_eigenvalue_bounds`: self-adjointness, positivity,
  fixed-point, Hermiticity preservation, trace preservation, and $[0, 1]$ spectral bounds for
  `upsilonOp κ E σ`.
- `sdpiRatio_eq_upsilonOp`, `sdpiRatio_nonneg`, `sdpiRatio_le_one`, `sdpiRatio_smul`,
  `sdpiRatio_real_smul`, `sdpiConst_eq_sSup_sdpiRatio`, `sdpiConst_nonneg`, `sdpiConst_le_one`,
  `sdpiRatio_le_sdpiConst`, `re_hsInner_omegaOp_channel_le_sdpiConst`: variational rewrite of
  `sdpiConst` over nonzero traceless Hermitian matrices and complex traceless contraction bound.
- `exists_upsilonOp_eigenbasis`, `sdpi_variational_of_eigenbasis`, `sdpi_variational`,
  `exists_sdpiConst_eigenvector`: orthonormal eigenbasis of `upsilonOp κ E σ` and identification
  of `sdpiConst κ E σ` with the second largest eigenvalue
  $\lambda_2(\Upsilon_{\mathcal{E}, \sigma}^{\kappa})$.

## Source correspondence

Cites `main.tex` (`arXiv:1904.06562v2`, lines 684–774):
- : `sdpiRatio_eq_upsilonOp`.
- : `upsilonOp_posSemidef`, `upsilonOp_self`,
  `upsilonOp_isStarPreservingMap`, `opInner_omegaOp_upsilonOp_le`, `upsilonOp_eigenvalue_bounds`.
- : `sdpiConst_eq_sSup_sdpiRatio`,
  `re_hsInner_omegaOp_channel_le_sdpiConst`.
- : `exists_upsilonOp_eigenbasis`,
  `sdpi_variational_of_eigenbasis`, `sdpi_variational`, `exists_sdpiConst_eigenvector`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Matrix
open scoped ComplexOrder MatrixOrder InnerProductSpace

namespace Papers.arxiv_1904_06562

/-! ### 1. Symmetry and Reality of `opInner (omegaOp κ σ)` on Hermitian Matrices -/

section OpInnerHermitian

private lemma star_hsInner {m : Type*} [Fintype m] (A B : Matrix m m ℂ) :
    star (hsInner A B) = hsInner B A := by
  rw [hsInner_apply, hsInner_apply, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

private lemma star_opInner_omegaOp {m : Type*} [Fintype m] [DecidableEq m]
    (κ : ℝ → ℝ) (σ A B : Matrix m m ℂ) :
    star (opInner (omegaOp κ σ) A B) = opInner (omegaOp κ σ) B A := by
  rw [opInner_apply, opInner_apply, star_hsInner, hsInner_omegaOp_self_symm]

/-- For `κ ∈ K` and Hermitian `A, B`, the pairing `opInner (omegaOp κ σ) A B` is real. -/
theorem opInner_omegaOp_symm_re {m : Type*} [Fintype m] [DecidableEq m]
    {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ) (σ : Matrix m m ℂ)
    {A B : Matrix m m ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((RCLike.re (opInner (omegaOp κ σ) A B) : ℝ) : ℂ) = opInner (omegaOp κ σ) A B := by
  have hconj : star (opInner (omegaOp κ σ) A B) = opInner (omegaOp κ σ) A B := by
    rw [opInner_apply, hsInner_apply, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, ← omegaOp_isStarPreservingMap hκ σ B, hB.eq,
      Matrix.trace_mul_comm, hA.eq]
  simpa [RCLike.re_to_complex] using Complex.conj_eq_iff_re.mp hconj

/-- Symmetry of the real part of `opInner (omegaOp κ σ)`. -/
theorem opInner_omegaOp_symm_real {m : Type*} [Fintype m] [DecidableEq m]
    (κ : ℝ → ℝ) (σ A B : Matrix m m ℂ) :
    RCLike.re (opInner (omegaOp κ σ) A B) = RCLike.re (opInner (omegaOp κ σ) B A) := by
  rw [← star_opInner_omegaOp, Complex.star_def, RCLike.conj_re]

/-- Orthogonal decomposition of `RCLike.re (opInner (omegaOp κ σ) (A + I • B) (A + I • B))`
for Hermitian `A, B`: the imaginary cross terms vanish. -/
theorem opInner_omegaOp_add_im_mul {m : Type*} [Fintype m] [DecidableEq m]
    {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ) (σ : Matrix m m ℂ)
    {A B : Matrix m m ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    RCLike.re (opInner (omegaOp κ σ) (A + I • B) (A + I • B)) =
      RCLike.re (opInner (omegaOp κ σ) A A) + RCLike.re (opInner (omegaOp κ σ) B B) := by
  have hexp : opInner (omegaOp κ σ) (A + I • B) (A + I • B) =
      opInner (omegaOp κ σ) A A + I * opInner (omegaOp κ σ) A B -
        I * opInner (omegaOp κ σ) B A + opInner (omegaOp κ σ) B B := by
    simp only [opInner_apply, map_add, map_smul, hsInner_apply, Matrix.conjTranspose_add,
      Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    ring_nf
    simp [Complex.I_sq]
  have hcross : opInner (omegaOp κ σ) A B = opInner (omegaOp κ σ) B A := by
    rw [← opInner_omegaOp_symm_re hκ σ hA hB, ← opInner_omegaOp_symm_re hκ σ hB hA,
      opInner_omegaOp_symm_real]
  rw [hexp, hcross]
  simp only [add_sub_cancel_right, map_add]

end OpInnerHermitian

/-! ### 2. `opInner` Duality and Properties of `upsilonOp` (`lem::Upsilon_prop`) -/

section UpsilonProperties

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Adjoint duality for `upsilonOp κ E σ`:
`opInner (omegaOp κ σ) A (upsilonOp κ E σ B) = hsInner (E A) (omegaOp κ (E σ) (E B))`. -/
theorem opInner_omegaOp_upsilonOp {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : Matrix.IsQuantumChannel E)
    {σ : Matrix m m ℂ} (hσ : σ.PosDef) (A B : Matrix m m ℂ) :
    opInner (omegaOp κ σ) A (upsilonOp κ E σ B) = hsInner (E A) (omegaOp κ (E σ) (E B)) := by
  have hu : IsUnit (omegaOp κ σ) := omegaOp_isUnit_of_posDef hκ hσ
  have hcancel : omegaOp κ σ (Ring.inverse (omegaOp κ σ)
      (Matrix.adjointMap E (omegaOp κ (E σ) (E B)))) =
      Matrix.adjointMap E (omegaOp κ (E σ) (E B)) := by
    simpa [Module.End.mul_eq_comp] using
      LinearMap.congr_fun (Ring.mul_inverse_cancel (omegaOp κ σ) hu)
        (Matrix.adjointMap E (omegaOp κ (E σ) (E B)))
  rw [opInner_apply, upsilonOp_apply, hcancel, hsInner_apply, hsInner_apply,
    Matrix.trace_mul_comm Aᴴ _, Matrix.trace_mul_adjointMap_eq,
    Matrix.trace_mul_comm _ (E Aᴴ), hE.isStarPreservingMap A]

/-- Symmetry of `upsilonOp κ E σ` with respect to `opInner (omegaOp κ σ)`. -/
theorem upsilonOp_symm {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : Matrix.IsQuantumChannel E)
    {σ : Matrix m m ℂ} (hσ : σ.PosDef) (A B : Matrix m m ℂ) :
    opInner (omegaOp κ σ) A (upsilonOp κ E σ B) =
      opInner (omegaOp κ σ) (upsilonOp κ E σ A) B := by
  rw [opInner_omegaOp_upsilonOp hκ hE hσ A B, hsInner_omegaOp_self_symm,
    ← star_hsInner (E B) (omegaOp κ (E σ) (E A)), ← opInner_omegaOp_upsilonOp hκ hE hσ B A,
    star_opInner_omegaOp]

/-- `lem::Upsilon_prop` (i): `upsilonOp κ E σ` is positive semidefinite with respect to
`opInner (omegaOp κ σ)`. -/
theorem upsilonOp_posSemidef {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : Matrix.IsQuantumChannel E)
    {σ : Matrix m m ℂ} (hσ : σ.PosDef) (hEσ : (E σ).PosSemidef) (A : Matrix m m ℂ) :
    0 ≤ RCLike.re (opInner (omegaOp κ σ) A (upsilonOp κ E σ A)) := by
  rw [opInner_omegaOp_upsilonOp hκ hE hσ]
  exact hsInner_omegaOp_nonneg hκ hEσ (E A)

/-- `lem::Upsilon_prop` (ii): `σ` is a fixed point of `upsilonOp κ E σ`. -/
theorem upsilonOp_self {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : Matrix.IsQuantumChannel E)
    {σ : Matrix m m ℂ} (hσ : σ.PosDef) (hEσ : (E σ).PosDef) :
    upsilonOp κ E σ σ = σ := by
  have hu : IsUnit (omegaOp κ σ) := omegaOp_isUnit_of_posDef hκ hσ
  rw [upsilonOp_apply, omegaOp_self hκ hEσ, hE.isTracePreservingMap.adjointMap_one,
    ← omegaOp_self hκ hσ]
  simpa [Module.End.mul_eq_comp] using
    LinearMap.congr_fun (Ring.inverse_mul_cancel (omegaOp κ σ) hu) σ

/-- `lem::Upsilon_prop` (iii): `upsilonOp κ E σ` is star-preserving (`(upsilonOp ... Aᴴ) =
(upsilonOp ... A)ᴴ`). -/
theorem upsilonOp_isStarPreservingMap {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : Matrix.IsQuantumChannel E)
    {σ : Matrix m m ℂ} (hσ : σ.PosDef) :
    Matrix.IsStarPreservingMap (upsilonOp κ E σ) := by
  intro A
  simp only [upsilonOp_apply]
  rw [hE.isStarPreservingMap A, omegaOp_isStarPreservingMap hκ (E σ),
    hE.isPositiveMap.adjointMap.isStarPreservingMap, omegaOp_inv_isStarPreservingMap hκ hσ]

/-- `upsilonOp κ E σ` maps Hermitian matrices to Hermitian matrices. -/
theorem IsHermitian.upsilonOp {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : Matrix.IsQuantumChannel E)
    {σ : Matrix m m ℂ} (hσ : σ.PosDef) {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    (upsilonOp κ E σ A).IsHermitian :=
  (upsilonOp_isStarPreservingMap hκ hE hσ).isHermitian hA

/-- `upsilonOp κ E σ` is trace-preserving. -/
theorem upsilonOp_trace {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : Matrix.IsQuantumChannel E)
    {σ : Matrix m m ℂ} (hσ : σ.PosDef) (hEσ : (E σ).PosDef) (A : Matrix m m ℂ) :
    (upsilonOp κ E σ A).trace = A.trace := by
  rw [← hsInner_omegaOp_unit_left hκ hσ (upsilonOp κ E σ A), ← opInner_apply,
    upsilonOp_symm hκ hE hσ, upsilonOp_self hκ hE hσ hEσ, opInner_apply,
    hsInner_omegaOp_unit_left hκ hσ]

/-- `lem::Upsilon_prop` (iv): `upsilonOp κ E σ` is a contraction in the `opInner (omegaOp κ σ)`
quadratic form. -/
theorem opInner_omegaOp_upsilonOp_le {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : Matrix.IsQuantumChannel E)
    {σ : Matrix m m ℂ} (hσ : σ.PosDef) (hEσ : (E σ).PosDef) (A : Matrix m m ℂ) :
    RCLike.re (opInner (omegaOp κ σ) A (upsilonOp κ E σ A)) ≤
      RCLike.re (opInner (omegaOp κ σ) A A) := by
  rw [opInner_omegaOp_upsilonOp hκ hE hσ, opInner_apply]
  exact hsInner_omegaOp_channel_le hκ hE hσ hEσ A

/-- Every real eigenvalue `θ` of `upsilonOp κ E σ` satisfies `0 ≤ θ ≤ 1`. -/
theorem upsilonOp_eigenvalue_bounds {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : Matrix.IsQuantumChannel E)
    {σ : Matrix m m ℂ} (hσ : σ.PosDef) (hEσ : (E σ).PosDef) {V : Matrix m m ℂ} (hV : V ≠ 0)
    {θ : ℝ} (heig : upsilonOp κ E σ V = (θ : ℂ) • V) :
    0 ≤ θ ∧ θ ≤ 1 := by
  have hd_pos : 0 < RCLike.re (opInner (omegaOp κ σ) V V) := by
    rw [opInner_apply]
    exact hsInner_omegaOp_pos hκ hσ hV
  have hval : RCLike.re (opInner (omegaOp κ σ) V (upsilonOp κ E σ V)) =
      θ * RCLike.re (opInner (omegaOp κ σ) V V) := by
    rw [heig, opInner_apply, map_smul, hsInner_apply, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, RCLike.re_to_complex, Complex.re_ofReal_mul, ← hsInner_apply, ← opInner_apply]
    rfl
  have hnonneg : 0 ≤ θ * RCLike.re (opInner (omegaOp κ σ) V V) :=
    hval ▸ upsilonOp_posSemidef hκ hE hσ hEσ.posSemidef V
  have hle : θ * RCLike.re (opInner (omegaOp κ σ) V V) ≤
      1 * RCLike.re (opInner (omegaOp κ σ) V V) := by
    rw [← hval, one_mul]
    exact opInner_omegaOp_upsilonOp_le hκ hE hσ hEσ V
  exact ⟨nonneg_of_mul_nonneg_left hnonneg hd_pos, le_of_mul_le_mul_right hle hd_pos⟩

end UpsilonProperties

/-! ### 3. Variational Rewrite (`eqn::sdpi_ratio` and `eqn::sdpi_const_rewrite_3`) -/

section VariationalRewrite

private lemma re_hsInner_omegaOp_smul {p : Type*} [Fintype p] [DecidableEq p]
    (κ : ℝ → ℝ) (τ X : Matrix p p ℂ) (c : ℂ) :
    RCLike.re (hsInner (c • X) (omegaOp κ τ (c • X))) =
      ‖c‖ ^ 2 * RCLike.re (hsInner X (omegaOp κ τ X)) := by
  rw [map_smul, hsInner_apply, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, RCLike.re_to_complex,
    Complex.re_ofReal_mul, ← hsInner_apply]
  rfl

private lemma hermPart_isHermitian {p : Type*} (A : Matrix p p ℂ) :
    ((2⁻¹ : ℂ) • (A + Aᴴ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose, add_comm Aᴴ A]
  have hs : star (2⁻¹ : ℂ) = 2⁻¹ := by simp
  rw [hs]

private lemma skewHermPart_isHermitian {p : Type*} (A : Matrix p p ℂ) :
    ((-(I / 2)) • (A - Aᴴ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_conjTranspose]
  have hs : star (-(I / 2)) = I / 2 := by simp [neg_div]
  rw [hs, ← neg_sub A Aᴴ, smul_neg, ← neg_smul]

private lemma hermPart_add_I_skewHermPart {p : Type*} (A : Matrix p p ℂ) :
    (2⁻¹ : ℂ) • (A + Aᴴ) + I • (-(I / 2)) • (A - Aᴴ) = A := by
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring_nf
  simp [Complex.I_sq]
  ring

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Eq. `eqn::sdpi_ratio`: `sdpiRatio κ E σ A` rewritten using `upsilonOp κ E σ`. -/
theorem sdpiRatio_eq_upsilonOp {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : Matrix.IsQuantumChannel E)
    {σ : Matrix m m ℂ} (hσ : σ.PosDef) (A : Matrix m m ℂ) :
    sdpiRatio κ E σ A =
      RCLike.re (opInner (omegaOp κ σ) A (upsilonOp κ E σ A)) /
        RCLike.re (opInner (omegaOp κ σ) A A) := by
  rw [sdpiRatio_def, opInner_omegaOp_upsilonOp hκ hE hσ, opInner_apply]

/-- `sdpiRatio κ E σ A` is nonnegative for all `A`. -/
theorem sdpiRatio_nonneg {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) {σ : Matrix m m ℂ}
    (hσ : σ.PosSemidef) (hEσ : (E σ).PosSemidef) (A : Matrix m m ℂ) :
    0 ≤ sdpiRatio κ E σ A := by
  rw [sdpiRatio_def]
  exact div_nonneg (hsInner_omegaOp_nonneg hκ hEσ (E A)) (hsInner_omegaOp_nonneg hκ hσ A)

/-- `sdpiRatio κ E σ A ≤ 1` for all `A`. -/
theorem sdpiRatio_le_one {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : Matrix.IsQuantumChannel E)
    {σ : Matrix m m ℂ} (hσ : σ.PosDef) (hEσ : (E σ).PosDef) (A : Matrix m m ℂ) :
    sdpiRatio κ E σ A ≤ 1 := by
  rw [sdpiRatio_def]
  by_cases hA : A = 0
  · simp [hA]
  · exact div_le_one_of_le₀ (hsInner_omegaOp_channel_le hκ hE hσ hEσ A)
      (hsInner_omegaOp_pos hκ hσ hA).le

/-- `sdpiRatio` is invariant under nonzero complex scalar multiplication. -/
theorem sdpiRatio_smul (κ : ℝ → ℝ) (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (σ : Matrix m m ℂ) {c : ℂ} (hc : c ≠ 0) (A : Matrix m m ℂ) :
    sdpiRatio κ E σ (c • A) = sdpiRatio κ E σ A := by
  rw [sdpiRatio_def, sdpiRatio_def, map_smul, re_hsInner_omegaOp_smul, re_hsInner_omegaOp_smul]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))

/-- `sdpiRatio` is invariant under nonzero real scalar multiplication. -/
theorem sdpiRatio_real_smul (κ : ℝ → ℝ) (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (σ : Matrix m m ℂ) {c : ℝ} (hc : c ≠ 0) (A : Matrix m m ℂ) :
    sdpiRatio κ E σ (c • A) = sdpiRatio κ E σ A := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact sdpiRatio_smul κ E σ (Complex.ofReal_ne_zero.mpr hc) A

private lemma exists_pos_smul_add_posDef {p : Type*} [Finite p] {σ A : Matrix p p ℂ}
    (hσ : σ.PosDef) (hA : A.IsHermitian) : ∃ ε : ℝ, 0 < ε ∧ (σ + ε • A).PosDef := by
  have := Fintype.ofFinite p
  classical
  let S := CFC.sqrt σ
  have hS_sq : S * S = σ := CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg
  have hS_h : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian
  have hS_det : IsUnit S.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_of_mul_isUnit_left (by rw [hS_sq]; exact hσ.isUnit))
  let B : Matrix p p ℂ := S⁻¹ * A * S⁻¹
  have hB : B.IsHermitian := by
    dsimp only [B]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hS_h.inv.eq,
      hA.eq, Matrix.mul_assoc]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hB.eventually_posDef_one_sub_smul
  let ε : ℝ := δ / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  have hε_dist : dist (-ε) (0 : ℝ) < δ := by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hε_pos]
    exact half_lt_self hδ_pos
  have h1B : (1 + ε • B).PosDef := by
    simpa [sub_eq_add_neg, neg_smul] using hδ hε_dist
  have hconj : S * (1 + ε • B) * Sᴴ = σ + ε • A := by
    rw [hS_h.eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hS_sq, Matrix.mul_smul,
      Matrix.smul_mul]
    congr 2
    calc
      S * B * S = (S * S⁻¹) * A * (S⁻¹ * S) := by simp only [B, Matrix.mul_assoc]
      _ = A := by
        rw [Matrix.mul_nonsing_inv _ hS_det, Matrix.nonsing_inv_mul _ hS_det, Matrix.one_mul,
          Matrix.mul_one]
  have hS_inj : Function.Injective fun v ↦ v ᵥ* S := by
    intro v₁ v₂ h
    have hmul := congrArg (fun w ↦ w ᵥ* S⁻¹) h
    simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hS_det] using hmul
  exact ⟨ε, hε_pos, hconj ▸ h1B.mul_mul_conjTranspose_same hS_inj⟩

/-- Eq. `eqn::sdpi_const_rewrite_3`: `sdpiConst κ E σ` equals the supremum of `sdpiRatio κ E σ A`
over nonzero traceless Hermitian matrices `A`. -/
theorem sdpiConst_eq_sSup_sdpiRatio {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) {σ : Matrix m m ℂ}
    (hσ_dm : σ.IsDensityMatrix) (hσ : σ.PosDef) (hEσ : (E σ).PosDef) :
    sdpiConst κ E σ =
      sSup {r : ℝ | ∃ A : Matrix m m ℂ,
        A.IsHermitian ∧ A.trace = 0 ∧ A ≠ 0 ∧ r = sdpiRatio κ E σ A} := by
  rw [sdpiConst_eq_sSup_of_posDef κ E hσ hEσ]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ρ, hρ, hne, rfl⟩
    refine ⟨ρ - σ, hρ.isHermitian.sub hσ.isHermitian,
      by rw [Matrix.trace_sub, hρ.trace, hσ_dm.trace, sub_self], sub_ne_zero.mpr hne, ?_⟩
    rw [sdpiRatio_def, chiSquareDivReal_def, chiSquareDivReal_def,
      chiSquareDiv_of_posDef κ (E ρ) hEσ, chiSquareDiv_of_posDef κ ρ hσ,
      ENNReal.toReal_ofReal (hsInner_omegaOp_nonneg hκ hEσ.posSemidef _),
      ENNReal.toReal_ofReal (hsInner_omegaOp_nonneg hκ hσ.posSemidef _), ← map_sub]
  · rintro ⟨A, hA, hAtr, hAne, rfl⟩
    obtain ⟨ε, hε_pos, hpd⟩ := exists_pos_smul_add_posDef hσ hA
    let ρ : Matrix m m ℂ := σ + ε • A
    have hρ_dm : ρ.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr ⟨hpd.posSemidef, by
      rw [Matrix.trace_add, Matrix.trace_smul, hσ_dm.trace, hAtr, smul_zero, add_zero]⟩
    have hρ_ne : ρ ≠ σ := fun heq ↦ hAne <|
      (smul_eq_zero.mp (by simpa [ρ] using congrArg (fun M ↦ M - σ) heq)).resolve_left hε_pos.ne'
    refine ⟨ρ, hρ_dm, hρ_ne, ?_⟩
    have hdiff : ρ - σ = ε • A := by simp [ρ]
    rw [chiSquareDivReal_def, chiSquareDivReal_def, chiSquareDiv_of_posDef κ (E ρ) hEσ,
      chiSquareDiv_of_posDef κ ρ hσ,
      ENNReal.toReal_ofReal (hsInner_omegaOp_nonneg hκ hEσ.posSemidef _),
      ENNReal.toReal_ofReal (hsInner_omegaOp_nonneg hκ hσ.posSemidef _), ← map_sub, hdiff,
      ← sdpiRatio_def, sdpiRatio_real_smul κ E σ hε_pos.ne']

/-- Nonnegativity of `sdpiConst κ E σ`. -/
theorem sdpiConst_nonneg {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) {σ : Matrix m m ℂ}
    (hσ_dm : σ.IsDensityMatrix) (hσ : σ.PosDef) (hEσ : (E σ).PosDef) :
    0 ≤ sdpiConst κ E σ := by
  rw [sdpiConst_eq_sSup_sdpiRatio hκ E hσ_dm hσ hEσ]
  refine Real.sSup_nonneg ?_
  rintro r ⟨A, -, -, -, rfl⟩
  exact sdpiRatio_nonneg hκ E hσ.posSemidef hEσ.posSemidef A

/-- Upper bound `sdpiConst κ E σ ≤ 1`. -/
theorem sdpiConst_le_one {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : Matrix.IsQuantumChannel E)
    {σ : Matrix m m ℂ} (hσ_dm : σ.IsDensityMatrix) (hσ : σ.PosDef) (hEσ : (E σ).PosDef) :
    sdpiConst κ E σ ≤ 1 := by
  rw [sdpiConst_eq_sSup_sdpiRatio hκ E hσ_dm hσ hEσ]
  set S : Set ℝ := {r : ℝ | ∃ A : Matrix m m ℂ,
    A.IsHermitian ∧ A.trace = 0 ∧ A ≠ 0 ∧ r = sdpiRatio κ E σ A}
  by_cases hS : S.Nonempty
  · exact csSup_le hS (by rintro r ⟨A, -, -, -, rfl⟩; exact sdpiRatio_le_one hκ hE hσ hEσ A)
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Real.sSup_empty]
    exact zero_le_one

/-- Every nonzero traceless Hermitian matrix `A` has `sdpiRatio κ E σ A ≤ sdpiConst κ E σ`. -/
theorem sdpiRatio_le_sdpiConst {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : Matrix.IsQuantumChannel E)
    {σ : Matrix m m ℂ} (hσ_dm : σ.IsDensityMatrix) (hσ : σ.PosDef) (hEσ : (E σ).PosDef)
    {A : Matrix m m ℂ} (hA : A.IsHermitian) (hAtr : A.trace = 0) (hAne : A ≠ 0) :
    sdpiRatio κ E σ A ≤ sdpiConst κ E σ := by
  rw [sdpiConst_eq_sSup_sdpiRatio hκ E hσ_dm hσ hEσ]
  exact le_csSup ⟨1, by rintro r ⟨B, -, -, -, rfl⟩; exact sdpiRatio_le_one hκ hE hσ hEσ B⟩
    ⟨A, hA, hAtr, hAne, rfl⟩

/-- Contraction inequality with factor `sdpiConst κ E σ` for every complex traceless matrix `A`
(not necessarily Hermitian or nonzero). -/
theorem re_hsInner_omegaOp_channel_le_sdpiConst {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : Matrix.IsQuantumChannel E)
    {σ : Matrix m m ℂ} (hσ_dm : σ.IsDensityMatrix) (hσ : σ.PosDef) (hEσ : (E σ).PosDef)
    {A : Matrix m m ℂ} (hAtr : A.trace = 0) :
    RCLike.re (hsInner (E A) (omegaOp κ (E σ) (E A))) ≤
      sdpiConst κ E σ * RCLike.re (hsInner A (omegaOp κ σ A)) := by
  let H₁ : Matrix m m ℂ := (2⁻¹ : ℂ) • (A + Aᴴ)
  let H₂ : Matrix m m ℂ := (-(I / 2)) • (A - Aᴴ)
  have hH₁ : H₁.IsHermitian := hermPart_isHermitian A
  have hH₂ : H₂.IsHermitian := skewHermPart_isHermitian A
  have hA_conj_tr : (Aᴴ).trace = 0 := by rw [Matrix.trace_conjTranspose, hAtr, star_zero]
  have hH₁_tr : H₁.trace = 0 := by simp [H₁, Matrix.trace_smul, Matrix.trace_add, hAtr, hA_conj_tr]
  have hH₂_tr : H₂.trace = 0 := by simp [H₂, Matrix.trace_smul, Matrix.trace_sub, hAtr, hA_conj_tr]
  have hA_eq : A = H₁ + I • H₂ := (hermPart_add_I_skewHermPart A).symm
  have hbound (H : Matrix m m ℂ) (hH : H.IsHermitian) (hHtr : H.trace = 0) :
      RCLike.re (hsInner (E H) (omegaOp κ (E σ) (E H))) ≤
        sdpiConst κ E σ * RCLike.re (hsInner H (omegaOp κ σ H)) := by
    by_cases hH0 : H = 0
    · simp [hH0]
    · have hrat := sdpiRatio_le_sdpiConst hκ hE hσ_dm hσ hEσ hH hHtr hH0
      rwa [sdpiRatio_def, div_le_iff₀ (hsInner_omegaOp_pos hκ hσ hH0)] at hrat
  have hEA_eq : E A = E H₁ + I • E H₂ := by
    simpa only [map_add, map_smul] using congrArg E hA_eq
  rw [hEA_eq, ← opInner_apply,
    opInner_omegaOp_add_im_mul hκ (E σ) (hE.isHermitian hH₁) (hE.isHermitian hH₂)]
  conv_rhs => rw [hA_eq, ← opInner_apply, opInner_omegaOp_add_im_mul hκ σ hH₁ hH₂]
  rw [mul_add]
  simp only [opInner_apply]
  exact add_le_add (hbound H₁ hH₁ hH₁_tr) (hbound H₂ hH₂ hH₂_tr)

end VariationalRewrite

/-! ### 4. Eigenbasis and Spectral Characterization (`lem::sdpi_variational`) -/

section VariationalEigenbasis

private def hermSubmodule (m : Type*) : Submodule ℝ (Matrix m m ℂ) where
  carrier := {A : Matrix m m ℂ | A.IsHermitian}
  zero_mem' := Matrix.isHermitian_zero
  add_mem' ha hb := ha.add hb
  smul_mem' c _ ha := by
    rw [Set.mem_ofPred_eq, Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, ha.eq]

private def hermComplexEquiv (m : Type*) :
    (hermSubmodule m × hermSubmodule m) ≃ₗ[ℝ] Matrix m m ℂ where
  toFun p := p.1.1 + I • p.2.1
  invFun A := (⟨(2⁻¹ : ℂ) • (A + Aᴴ), hermPart_isHermitian A⟩,
    ⟨(-(I / 2)) • (A - Aᴴ), skewHermPart_isHermitian A⟩)
  left_inv p := by
    ext1 <;> ext i j
    · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.conjTranspose_apply, smul_eq_mul,
        star_add, star_mul', Complex.star_def, Complex.conj_I, p.1.2.apply i j, p.2.2.apply i j]
      ring
    · simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
        smul_eq_mul, star_add, star_mul', Complex.star_def, Complex.conj_I, p.1.2.apply i j,
        p.2.2.apply i j]
      ring_nf
      simp [Complex.I_sq]
  right_inv A := hermPart_add_I_skewHermPart A
  map_add' p q := by ext i j; simp [smul_eq_mul]; ring
  map_smul' r p := by ext i j; simp [smul_eq_mul]; ring

private lemma finrank_hermSubmodule (m : Type*) [Fintype m] :
    Module.finrank ℝ (hermSubmodule m) = Fintype.card m ^ 2 := by
  have : FiniteDimensional ℝ (Matrix m m ℂ) := Module.Finite.trans ℂ (Matrix m m ℂ)
  have h2 : 2 * Module.finrank ℝ (hermSubmodule m) = 2 * Fintype.card m ^ 2 := by
    calc
      2 * Module.finrank ℝ (hermSubmodule m)
          = Module.finrank ℝ (hermSubmodule m) + Module.finrank ℝ (hermSubmodule m) := by ring
      _ = Module.finrank ℝ (hermSubmodule m × hermSubmodule m) :=
            (Module.finrank_prod (R := ℝ)).symm
      _ = Module.finrank ℝ (Matrix m m ℂ) := LinearEquiv.finrank_eq (hermComplexEquiv m)
      _ = Module.finrank ℝ ℂ * Module.finrank ℂ (Matrix m m ℂ) :=
            (Module.finrank_mul_finrank ℝ ℂ (Matrix m m ℂ)).symm
      _ = 2 * Fintype.card m ^ 2 := by
            rw [Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin,
              Module.finrank_matrix, Module.finrank_self, mul_one, sq]
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) h2

private def realTraceMap (m : Type*) [Fintype m] : hermSubmodule m →ₗ[ℝ] ℝ where
  toFun H := RCLike.re H.1.trace
  map_add' H₁ H₂ := by simp
  map_smul' c H := by simp

private lemma trace_eq_zero_iff_realTraceMap_eq_zero {m : Type*} [Fintype m]
    (H : hermSubmodule m) : H.1.trace = 0 ↔ realTraceMap m H = 0 := by
  have him : H.1.trace.im = 0 :=
    Complex.conj_eq_iff_im.mp (by rw [← Complex.star_def, ← Matrix.trace_conjTranspose, H.2.eq])
  exact ⟨fun h ↦ by simp [realTraceMap, h],
    fun h ↦ Complex.ext (by simpa [realTraceMap] using h) him⟩

@[instance_reducible]
private def omegaOpInnerCore {m : Type*} [Fintype m] [DecidableEq m]
    {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ) {σ : Matrix m m ℂ} (hσ : σ.PosDef) :
    InnerProductSpace.Core ℝ (hermSubmodule m) where
  inner x y := RCLike.re (opInner (omegaOp κ σ) x.1 y.1)
  conj_inner_symm x y := by
    simp only [starRingEnd_apply, star_trivial]
    exact opInner_omegaOp_symm_real κ σ y.1 x.1
  re_inner_nonneg x := by
    rw [RCLike.re_to_real, opInner_apply]
    exact hsInner_omegaOp_nonneg hκ hσ.posSemidef x.1
  add_left x y z := by
    simp only [Submodule.coe_add, opInner_apply, hsInner_apply, Matrix.conjTranspose_add,
      Matrix.add_mul, Matrix.trace_add, map_add]
  smul_left x y r := by
    simp only [SetLike.val_smul, opInner_apply, hsInner_apply, Matrix.conjTranspose_smul,
      star_trivial, Matrix.smul_mul, Matrix.trace_smul, starRingEnd_apply]
    simp
  definite x hx := by
    by_contra hne
    have hx1 : x.1 ≠ 0 := fun h0 ↦ hne (Subtype.ext h0)
    rw [opInner_apply] at hx
    exact (hsInner_omegaOp_pos hκ hσ hx1).ne' hx

/-- Spectral decomposition of `upsilonOp κ E σ` on Hermitian matrices: produces an
`opInner (omegaOp κ σ)`-orthonormal eigenbasis of Hermitian matrices with descending eigenvalues in
`[0, 1]`, starting with `V 0 = σ` and `θ 0 = 1`. -/
theorem exists_upsilonOp_eigenbasis {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : Matrix.IsQuantumChannel E)
    {σ : Matrix m m ℂ} (hσ_dm : σ.IsDensityMatrix) (hσ : σ.PosDef) (hEσ : (E σ).PosDef) :
    ∃ (V : Fin (Fintype.card m ^ 2) → Matrix m m ℂ) (θ : Fin (Fintype.card m ^ 2) → ℝ),
      Antitone θ ∧
      θ ⟨0, pow_pos (Fintype.card_pos_iff.mpr hσ_dm.nonempty) 2⟩ = 1 ∧
      V ⟨0, pow_pos (Fintype.card_pos_iff.mpr hσ_dm.nonempty) 2⟩ = σ ∧
      (∀ j, (V j).IsHermitian) ∧
      (∀ j k, opInner (omegaOp κ σ) (V j) (V k) = if j = k then 1 else 0) ∧
      (∀ j, upsilonOp κ E σ (V j) = (θ j : ℂ) • V j) ∧
      (∀ j, 0 ≤ θ j ∧ θ j ≤ 1) := by
  let cd : InnerProductSpace.Core ℝ (hermSubmodule m) := omegaOpInnerCore hκ hσ
  let : NormedAddCommGroup (hermSubmodule m) := cd.toNormedAddCommGroup
  let : InnerProductSpace ℝ (hermSubmodule m) := InnerProductSpace.ofCore cd.toCore
  let H₀ := LinearMap.ker (realTraceMap m)
  have : FiniteDimensional ℝ (hermSubmodule m) := by
    have : FiniteDimensional ℝ (Matrix m m ℂ) := Module.Finite.trans ℂ (Matrix m m ℂ)
    infer_instance
  have hrange : LinearMap.range (realTraceMap m) = ⊤ := by
    rw [eq_top_iff]
    intro r _
    exact ⟨r • ⟨σ, hσ.isHermitian⟩, by simp [realTraceMap, hσ_dm.trace]⟩
  have hdim_add : Module.finrank ℝ H₀ + 1 = Fintype.card m ^ 2 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker (realTraceMap m)
    rw [hrange, finrank_top, Module.finrank_self, finrank_hermSubmodule, add_comm] at hrk
    exact hrk
  have hdim : Module.finrank ℝ H₀ = Fintype.card m ^ 2 - 1 := by omega
  let T₀ : H₀ →ₗ[ℝ] H₀ :=
    { toFun := fun x ↦
        ⟨⟨upsilonOp κ E σ x.1.1, IsHermitian.upsilonOp hκ hE hσ x.1.2⟩, by
          rw [LinearMap.mem_ker, ← trace_eq_zero_iff_realTraceMap_eq_zero]
          exact (upsilonOp_trace hκ hE hσ hEσ x.1.1).trans
            ((trace_eq_zero_iff_realTraceMap_eq_zero x.1).mpr x.2)⟩
      map_add' := fun x y ↦ Subtype.ext (Subtype.ext (map_add _ x.1.1 y.1.1))
      map_smul' := fun r x ↦ Subtype.ext (Subtype.ext (by
        change upsilonOp κ E σ (r • x.1.1) = r • upsilonOp κ E σ x.1.1
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul,
          RCLike.real_smul_eq_coe_smul (K := ℂ)])) }
  have hT₀ : T₀.IsSymmetric := fun x y ↦ by
    change RCLike.re (opInner (omegaOp κ σ) (upsilonOp κ E σ x.1.1) y.1.1) =
      RCLike.re (opInner (omegaOp κ σ) x.1.1 (upsilonOp κ E σ y.1.1))
    rw [upsilonOp_symm hκ hE hσ]
  let b := hT₀.eigenvectorBasis hdim
  let μ := hT₀.eigenvalues hdim
  have hμ_anti : Antitone μ := hT₀.eigenvalues_antitone hdim
  have hμ_bnd (i : Fin (Fintype.card m ^ 2 - 1)) : 0 ≤ μ i ∧ μ i ≤ 1 := by
    have hbi0 : (b i).1.1 ≠ 0 := fun h0 ↦ b.orthonormal.ne_zero i (Subtype.ext (Subtype.ext h0))
    have heig : upsilonOp κ E σ (b i).1.1 = (μ i : ℂ) • (b i).1.1 := by
      have h := congrArg (fun x : H₀ ↦ x.1.1) (hT₀.apply_eigenvectorBasis hdim i)
      simp only [T₀, RCLike.ofReal_real_eq_id, id_eq, SetLike.val_smul] at h
      rwa [Complex.coe_smul]
    exact upsilonOp_eigenvalue_bounds hκ hE hσ hEσ hbi0 heig
  let V : Fin (Fintype.card m ^ 2) → Matrix m m ℂ := fun j ↦
    if hj : j.val = 0 then σ else (b ⟨j.val - 1, by have := j.isLt; omega⟩).1.1
  let θ : Fin (Fintype.card m ^ 2) → ℝ := fun j ↦
    if hj : j.val = 0 then 1 else μ ⟨j.val - 1, by have := j.isLt; omega⟩
  refine ⟨V, θ, ?_, by simp [θ], by simp [V], ?_, ?_, ?_, ?_⟩
  · intro j k hjk
    by_cases hj : j.val = 0
    · by_cases hk : k.val = 0
      · simp [θ, hj, hk]
      · simp only [θ, hj, ↓reduceDIte, hk]
        exact (hμ_bnd _).2
    · have hk : k.val ≠ 0 := by have : j.val ≤ k.val := hjk; omega
      simp only [θ, hj, ↓reduceDIte, hk]
      exact hμ_anti (Fin.mk_le_mk.mpr (by have : j.val ≤ k.val := hjk; omega))
  · intro j
    by_cases hj : j.val = 0
    · simp [V, hj, hσ.isHermitian]
    · simp only [V, hj, ↓reduceDIte]; exact (b _).1.2
  · intro j k
    by_cases hj : j.val = 0 <;> by_cases hk : k.val = 0
    · have hjk : j = k := Fin.ext (by omega)
      simp only [V, hk, ↓reduceDIte, hjk, ↓reduceIte, opInner_apply]
      rw [hsInner_omegaOp_unit_left hκ hσ, hσ_dm.trace]
    · have hjk : j ≠ k := fun h ↦ hk (h ▸ hj)
      simp only [V, hj, hk, ↓reduceDIte, hjk, ↓reduceIte, opInner_apply]
      rw [hsInner_omegaOp_unit_left hκ hσ, (trace_eq_zero_iff_realTraceMap_eq_zero _).mpr (b _).2]
    · have hjk : j ≠ k := fun h ↦ hj (h ▸ hk)
      simp only [V, hj, hk, ↓reduceDIte, hjk, ↓reduceIte, opInner_apply]
      rw [hsInner_omegaOp_unit_right hκ hσ, (b _).1.2.eq,
        (trace_eq_zero_iff_realTraceMap_eq_zero _).mpr (b _).2]
    · simp only [V, hj, hk, ↓reduceDIte]
      let j' : Fin (Fintype.card m ^ 2 - 1) := ⟨j.val - 1, by have := j.isLt; omega⟩
      let k' : Fin (Fintype.card m ^ 2 - 1) := ⟨k.val - 1, by have := k.isLt; omega⟩
      rw [← opInner_omegaOp_symm_re hκ σ (b j').1.2 (b k').1.2]
      have hinner : RCLike.re (opInner (omegaOp κ σ) (b j').1.1 (b k').1.1) =
          ⟪b j', b k'⟫_ℝ := rfl
      rw [hinner, orthonormal_iff_ite.mp b.orthonormal j' k']
      by_cases hjk : j = k
      · have he : j' = k' := Fin.ext (by simp [j', k', hjk])
        simp [he, hjk]
      · have hne : j' ≠ k' := fun h ↦ hjk (Fin.ext (by
          have hv := congrArg Fin.val h; dsimp [j', k'] at hv; omega))
        simp [hne, hjk]
  · intro j
    by_cases hj : j.val = 0
    · simp only [V, θ, hj, ↓reduceDIte, Complex.ofReal_one, one_smul]
      exact upsilonOp_self hκ hE hσ hEσ
    · simp only [V, θ, hj, ↓reduceDIte]
      have h := congrArg (fun x : H₀ ↦ x.1.1)
        (hT₀.apply_eigenvectorBasis hdim ⟨j.val - 1, by have := j.isLt; omega⟩)
      simp only [T₀, RCLike.ofReal_real_eq_id, id_eq, SetLike.val_smul] at h
      rwa [Complex.coe_smul]
  · intro j
    by_cases hj : j.val = 0
    · simp [θ, hj]
    · simp only [θ, hj, ↓reduceDIte]; exact hμ_bnd _

/-- Variational equality `sdpiConst κ E σ = θ ⟨1, _⟩` for any descending Hermitian orthonormal
eigenbasis `(V, θ)` of `upsilonOp κ E σ` with `V 0 = σ`. -/
theorem sdpi_variational_of_eigenbasis {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Nontrivial m] {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : Matrix.IsQuantumChannel E)
    {σ : Matrix m m ℂ} (hσ_dm : σ.IsDensityMatrix) (hσ : σ.PosDef) (hEσ : (E σ).PosDef)
    (V : Fin (Fintype.card m ^ 2) → Matrix m m ℂ) (θ : Fin (Fintype.card m ^ 2) → ℝ)
    (hθ_anti : Antitone θ)
    (hV0 : V ⟨0, pow_pos Fintype.card_pos 2⟩ = σ)
    (hVh : ∀ j, (V j).IsHermitian)
    (hV_orth : ∀ j k, opInner (omegaOp κ σ) (V j) (V k) = if j = k then 1 else 0)
    (hV_eig : ∀ j, upsilonOp κ E σ (V j) = (θ j : ℂ) • V j) :
    sdpiConst κ E σ = θ ⟨1, one_lt_pow₀ Fintype.one_lt_card two_ne_zero⟩ := by
  let i₀ : Fin (Fintype.card m ^ 2) := ⟨0, pow_pos Fintype.card_pos 2⟩
  let i₁ : Fin (Fintype.card m ^ 2) := ⟨1, one_lt_pow₀ Fintype.one_lt_card two_ne_zero⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hV1_tr : (V i₁).trace = 0 := by
    have h01 : opInner (omegaOp κ σ) σ (V i₁) = 0 := by
      nth_rw 2 [← hV0]; rw [hV_orth i₀ i₁, ite_eq_right (by exact fun h ↦ absurd h hi01)]
    rwa [← hsInner_omegaOp_unit_left hκ hσ (V i₁), ← opInner_apply]
  have hV1_ne : V i₁ ≠ 0 := fun h0 ↦ by have h1 := hV_orth i₁ i₁; simp [h0] at h1
  have hrat_eq : sdpiRatio κ E σ (V i₁) = θ i₁ := by
    have hsm : opInner (omegaOp κ σ) (V i₁) ((θ i₁ : ℂ) • V i₁) =
        (θ i₁ : ℂ) * opInner (omegaOp κ σ) (V i₁) (V i₁) := by
      simp [opInner_apply, hsInner_apply]
    rw [sdpiRatio_eq_upsilonOp hκ hE hσ, hV_eig i₁, hsm, hV_orth i₁ i₁, ite_eq_left rfl, mul_one]
    simp
  have hlower : θ i₁ ≤ sdpiConst κ E σ :=
    hrat_eq ▸ sdpiRatio_le_sdpiConst hκ hE hσ_dm hσ hEσ (hVh i₁) hV1_tr hV1_ne
  have hupper : sdpiConst κ E σ ≤ θ i₁ := by
    let cd : InnerProductSpace.Core ℝ (hermSubmodule m) := omegaOpInnerCore hκ hσ
    let : NormedAddCommGroup (hermSubmodule m) := cd.toNormedAddCommGroup
    let : InnerProductSpace ℝ (hermSubmodule m) := InnerProductSpace.ofCore cd.toCore
    let v : Fin (Fintype.card m ^ 2) → hermSubmodule m := fun j ↦ ⟨V j, hVh j⟩
    have hon : Orthonormal ℝ v := by
      rw [orthonormal_iff_ite]
      intro j k
      change RCLike.re (opInner (omegaOp κ σ) (V j) (V k)) = if j = k then 1 else 0
      rw [hV_orth j k]
      split_ifs <;> simp
    have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) :=
      (hon.linearIndependent.span_eq_top_of_card_eq_finrank
        (by rw [Fintype.card_fin, finrank_hermSubmodule])).ge
    let b := OrthonormalBasis.mk hon hsp
    have hb_coe (j : Fin (Fintype.card m ^ 2)) : b j = v j := by rw [OrthonormalBasis.coe_mk]
    rw [sdpiConst_eq_sSup_sdpiRatio hκ E hσ_dm hσ hEσ]
    refine csSup_le ⟨θ i₁, ⟨V i₁, hVh i₁, hV1_tr, hV1_ne, hrat_eq.symm⟩⟩ ?_
    rintro r ⟨A, hA, hAtr, hAne, rfl⟩
    let x : hermSubmodule m := ⟨A, hA⟩
    let c : Fin (Fintype.card m ^ 2) → ℝ := fun j ↦ ⟪b j, x⟫_ℝ
    have hx_repr : x = ∑ j, c j • b j := (b.sum_repr' x).symm
    have hA_repr : A = ∑ j, (c j : ℂ) • V j := by
      simpa [b, hb_coe, v, RCLike.real_smul_eq_coe_smul] using congrArg Subtype.val hx_repr
    have hc0 : c i₀ = 0 := by
      change RCLike.re (opInner (omegaOp κ σ) (b i₀).1 A) = 0
      rw [hb_coe]
      dsimp only [v]
      rw [hV0, opInner_apply, hsInner_omegaOp_unit_left hκ hσ A, hAtr, map_zero]
    have hnorm_sq : RCLike.re (opInner (omegaOp κ σ) A A) = ∑ j, c j ^ 2 := by
      have h : RCLike.re (opInner (omegaOp κ σ) A A) = ⟪x, x⟫_ℝ := rfl
      rw [h, hx_repr, b.orthonormal.inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [starRingEnd_apply, star_trivial, sq]
    have hnum_eq : RCLike.re (opInner (omegaOp κ σ) A (upsilonOp κ E σ A)) =
        ∑ j, θ j * c j ^ 2 := by
      let y : hermSubmodule m := ⟨upsilonOp κ E σ A, IsHermitian.upsilonOp hκ hE hσ hA⟩
      have hy_eq : y = ∑ k, (c k * θ k) • b k := by
        apply Subtype.ext
        have hT_A : upsilonOp κ E σ A = ∑ k, ((c k * θ k : ℝ) : ℂ) • V k := by
          conv_lhs => rw [hA_repr]
          simp only [map_sum, map_smul, hV_eig, smul_smul, ← Complex.ofReal_mul]
        simpa [y, b, hb_coe, v, RCLike.real_smul_eq_coe_smul (K := ℂ)] using hT_A
      have h : RCLike.re (opInner (omegaOp κ σ) A (upsilonOp κ E σ A)) = ⟪x, y⟫_ℝ := rfl
      rw [h, hx_repr, hy_eq, sum_inner]
      simp_rw [inner_sum, inner_smul_left, inner_smul_right,
        orthonormal_iff_ite.mp b.orthonormal]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · simp; ring
      · intro k _ hjk; simp [hjk.symm]
      · simp
    have hsum_le : ∑ j, θ j * c j ^ 2 ≤ θ i₁ * ∑ j, c j ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hj : j = i₀
      · subst hj; simp [hc0]
      · refine mul_le_mul_of_nonneg_right (hθ_anti (Fin.mk_le_mk.mpr ?_)) (sq_nonneg _)
        have hne : j.val ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
        change 1 ≤ j.val
        omega
    rw [sdpiRatio_eq_upsilonOp hκ hE hσ,
      div_le_iff₀ (by rw [opInner_apply]; exact hsInner_omegaOp_pos hκ hσ hAne), hnum_eq, hnorm_sq]
    exact hsum_le
  exact le_antisymm hupper hlower

/-- `lem::sdpi_variational`: for `[Nontrivial m]`, `σ, E σ > 0` with `σ.IsDensityMatrix`,
there exists an orthonormal eigenbasis `(V, θ)` of `upsilonOp κ E σ` with descending eigenvalues
in `[0, 1]`, `V 0 = σ`, `θ 0 = 1`, and `sdpiConst κ E σ = θ 1`. -/
theorem sdpi_variational {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Nontrivial m] {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : Matrix.IsQuantumChannel E)
    {σ : Matrix m m ℂ} (hσ_dm : σ.IsDensityMatrix) (hσ : σ.PosDef) (hEσ : (E σ).PosDef) :
    ∃ (V : Fin (Fintype.card m ^ 2) → Matrix m m ℂ) (θ : Fin (Fintype.card m ^ 2) → ℝ),
      Antitone θ ∧
      θ ⟨0, pow_pos Fintype.card_pos 2⟩ = 1 ∧
      V ⟨0, pow_pos Fintype.card_pos 2⟩ = σ ∧
      (∀ j, (V j).IsHermitian) ∧
      (∀ j k, opInner (omegaOp κ σ) (V j) (V k) = if j = k then 1 else 0) ∧
      (∀ j, upsilonOp κ E σ (V j) = (θ j : ℂ) • V j) ∧
      (∀ j, 0 ≤ θ j ∧ θ j ≤ 1) ∧
      sdpiConst κ E σ = θ ⟨1, one_lt_pow₀ Fintype.one_lt_card two_ne_zero⟩ := by
  obtain ⟨V, θ, hθ_anti, hθ0, hV0, hVh, hV_orth, hV_eig, hθ_bnd⟩ :=
    exists_upsilonOp_eigenbasis hκ hE hσ_dm hσ hEσ
  exact ⟨V, θ, hθ_anti, hθ0, hV0, hVh, hV_orth, hV_eig, hθ_bnd,
    sdpi_variational_of_eigenbasis hκ hE hσ_dm hσ hEσ V θ hθ_anti hV0 hVh hV_orth hV_eig⟩

/-- Existence of a nonzero traceless Hermitian eigenvector `V` of `upsilonOp κ E σ` with
eigenvalue `sdpiConst κ E σ`. -/
theorem exists_sdpiConst_eigenvector {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Nontrivial m] {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : Matrix.IsQuantumChannel E)
    {σ : Matrix m m ℂ} (hσ_dm : σ.IsDensityMatrix) (hσ : σ.PosDef) (hEσ : (E σ).PosDef) :
    ∃ V : Matrix m m ℂ,
      V.IsHermitian ∧ V.trace = 0 ∧ V ≠ 0 ∧ upsilonOp κ E σ V = (sdpiConst κ E σ : ℂ) • V := by
  obtain ⟨V, θ, -, -, hV0, hVh, hV_orth, hV_eig, -, hη⟩ :=
    sdpi_variational hκ hE hσ_dm hσ hEσ
  let i₀ : Fin (Fintype.card m ^ 2) := ⟨0, pow_pos Fintype.card_pos 2⟩
  let i₁ : Fin (Fintype.card m ^ 2) := ⟨1, one_lt_pow₀ Fintype.one_lt_card two_ne_zero⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  refine ⟨V i₁, hVh i₁, ?_, fun h0 ↦ by have h1 := hV_orth i₁ i₁; simp [h0] at h1,
    by rw [hV_eig i₁, hη]⟩
  have h01 : opInner (omegaOp κ σ) σ (V i₁) = 0 := by
    nth_rw 2 [← hV0]; rw [hV_orth i₀ i₁, ite_eq_right fun h ↦ absurd h hi01]
  rwa [← hsInner_omegaOp_unit_left hκ hσ (V i₁), ← opInner_apply]

end VariationalEigenbasis

end Papers.arxiv_1904_06562
