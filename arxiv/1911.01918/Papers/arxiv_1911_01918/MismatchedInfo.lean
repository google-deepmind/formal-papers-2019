module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hu Qiang, Gao Feifei, Zhang Hao, Jin Shi,
   Li Geoffrey Ye, "Deep Learning for MIMO Channel Estimation: Interpretation, Performance, and
   Comparison", arXiv:1911.01918 (v3), https://arxiv.org/abs/1911.01918. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_1911_01918.ActivationRegions
public import Papers.arxiv_1911_01918.Defs
public import Papers.arxiv_1911_01918.ParamBallAndAffine
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
import PaperLib.NumericalAnalysis.NeuralNetwork.PseudoDimension
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Robustness to Mismatched Statistics and Training Distributions

This module formalizes Section 4 of
`inference.tex` (`arXiv:1911.01918v3`) under standard Lean axioms:

- **Section 4.1 (Mismatched LMMSE)**: `lmmseMismatchedEstimator` (`\eqref{estimate}` with the
  pilot symbol `\tau`), `lmmse_mismatched_mse_eq` (`\eqref{lmmse}`), repaired
  `lmmse1_repaired_spectral` (`\eqref{lmmse1}`), `lmmse1_mismatched_literal_counterexample`
  (refuting the spurious factor `d` in literal `\eqref{lmmse1}` — named separately from
  `Defs.lean`'s `\eqref{mmse1}` counterexample `lmmse1_literal_counterexample`),
  `lmmse1_sign_reversal_counterexample` (refuting `inference.tex:567`),
  `lmmse_mismatched_ge_lmmse` (`J_{\mathrm{LM-ER}} \ge J_{\mathrm{LMMSE}}`), and global stability
  `lmmse_mismatched_mse_le_trace_add` (`inference.tex:652`).
- **Section 4.2.1 (Case I Mismatched DL)**: `mmseMismatchedEstimator` (`\eqref{error}`), repaired
  `dlerr_repaired` (`\eqref{dlerr}`), `dlerr_literal_counterexample` (missing outer expectation),
  `dlerr_spectral_eq` (`\eqref{DL-ER}`), `multivariateGaussian_density_ratio_le_of_posDef_le`, and
  `caseI_deployment_risk_convergence`.
- **Section 4.2.2 (Case II Mismatched DL)**: `caseII_empty_region_invariance_unbounded_mse`
  (`inference.tex:591, 645`), `gaussian_caseII_tail_prob_pos`, and
  `gaussian_caseII_tail_gt_caseI`.

## Formalization Notes

- `\eqref{lmmse1}` (`inference.tex:563`) has a spurious factor `d` inside the summand
  (`lmmse1_mismatched_literal_counterexample`).
- `inference.tex:567` claims `\eqref{lmmse1}` is unchanged under `R = R_1 + \Omega`, reversing the
  sign of `\Omega` (`lmmse1_sign_reversal_counterexample`).
- `\eqref{dlerr}` (`inference.tex:621`) omits the outer expectation `\mathbb{E}\{\cdot\}`
  (`dlerr_literal_counterexample`).
-/

public section

open MeasureTheory ProbabilityTheory NeuralNetwork
open scoped BigOperators Matrix RealInnerProductSpace NNReal ENNReal

namespace Papers.arxiv_1911_01918

section MismatchedLMMSE

variable {d : ℕ}

/-- Mismatched LMMSE channel estimator `\mathbf{h}_{\mathrm{LM-ER}}(\mathbf{x}) =
\tau \mathbf{R}_1 (\mathbf{R}_1 + \sigma_n^2 \mathbf{I}_d)^{-1} \mathbf{x}` (`\eqref{estimate}`,
with pilot factor `\tau`). -/
@[expose] noncomputable def lmmseMismatchedEstimator (τ σnSq : ℝ) (R₁ : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  lmmseEstimator τ σnSq R₁ x

lemma lmmseMismatchedEstimator_def (τ σnSq : ℝ) (R₁ : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    lmmseMismatchedEstimator τ σnSq R₁ x = lmmseEstimator τ σnSq R₁ x := rfl

@[simp, grind =]
lemma lmmseMismatchedEstimator_apply (τ σnSq : ℝ) (R₁ : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    lmmseMismatchedEstimator τ σnSq R₁ x = (lmmseMatrix τ σnSq R₁).toEuclideanLin x := rfl

lemma measurable_lmmseMismatchedEstimator (τ σnSq : ℝ) (R₁ : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (lmmseMismatchedEstimator τ σnSq R₁) := measurable_lmmseEstimator τ σnSq R₁

private lemma lmmseMismatchedEstimator_eq (τ σnSq : ℝ) (R₁ : Matrix (Fin d) (Fin d) ℝ) :
    lmmseMismatchedEstimator τ σnSq R₁ = (lmmseMatrix τ σnSq R₁).toEuclideanLin := by ext x i; rfl

private lemma lmmseMatrix_mul_self_add (τ σnSq : ℝ) {R : Matrix (Fin d) (Fin d) ℝ}
    (hM_unit : IsUnit (R + σnSq • (1 : Matrix (Fin d) (Fin d) ℝ)).det) :
    lmmseMatrix τ σnSq R * (R + σnSq • (1 : Matrix (Fin d) (Fin d) ℝ)) = τ • R := by
  rw [lmmseMatrix_def, Matrix.smul_mul, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hM_unit, Matrix.mul_one]

private lemma unitaryGroup_mul_transpose {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℝ) : U * Uᵀ = 1 ∧ Uᵀ * U = 1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    ⟨Matrix.mem_unitaryGroup_iff.mp hU, Matrix.mem_unitaryGroup_iff'.mp hU⟩

private lemma orthogonal_diag_scalar {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℝ) (c : ℝ) :
    c • (1 : Matrix (Fin d) (Fin d) ℝ) = U * Matrix.diagonal (fun _ ↦ c) * Uᵀ := by
  have hdiag : Matrix.diagonal (fun _ : Fin d ↦ c) = c • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, (unitaryGroup_mul_transpose hU).1]

private lemma orthogonal_diag_inv {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℝ) (eig : Fin d → ℝ) (heig : ∀ i, eig i ≠ 0) :
    (U * Matrix.diagonal eig * Uᵀ)⁻¹ = U * Matrix.diagonal (fun i ↦ (eig i)⁻¹) * Uᵀ := by
  obtain ⟨hU1, hU2⟩ := unitaryGroup_mul_transpose hU
  have h1 : Matrix.diagonal (fun i ↦ eig i * (eig i)⁻¹) = 1 := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, heig]
  refine Matrix.inv_eq_right_inv ?_
  calc (U * Matrix.diagonal eig * Uᵀ) * (U * Matrix.diagonal (fun i ↦ (eig i)⁻¹) * Uᵀ)
      = U * (Matrix.diagonal eig * (Uᵀ * U) * Matrix.diagonal (fun i ↦ (eig i)⁻¹)) * Uᵀ := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hU2, Matrix.mul_one, Matrix.diagonal_mul_diagonal, h1, Matrix.mul_one, hU1]

private lemma trace_conj_orthogonal {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    (U * A * Uᵀ).trace = A.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, (unitaryGroup_mul_transpose hU).2,
    Matrix.one_mul]

/-- Spectral expressions for the bias and noise trace terms of a mismatched LMMSE estimator
when `R₁ = U * diagonal lam * Uᵀ` with `0 ≤ lam i`. -/
private lemma lmmseMatrix_spectral_terms {τ σnSq : ℝ} (hτ : τ ^ 2 = 1) (hσ : 0 < σnSq)
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U ∈ Matrix.unitaryGroup (Fin d) ℝ)
    (lam : Fin d → ℝ) (hlam : ∀ i, 0 ≤ lam i) {R₁ : Matrix (Fin d) (Fin d) ℝ}
    (hR₁_diag : R₁ = U * Matrix.diagonal lam * Uᵀ) :
    (σnSq • (lmmseMatrix τ σnSq R₁ * (lmmseMatrix τ σnSq R₁)ᵀ)).trace =
        ∑ i : Fin d, σnSq * (lam i / (lam i + σnSq)) ^ 2 ∧
      ∀ R : Matrix (Fin d) (Fin d) ℝ,
        ((τ • lmmseMatrix τ σnSq R₁ - 1) * R * (τ • lmmseMatrix τ σnSq R₁ - 1)ᵀ).trace =
          ∑ i : Fin d, (σnSq / (lam i + σnSq)) ^ 2 * (Uᵀ * R * U) i i := by
  obtain ⟨_, hU2⟩ := unitaryGroup_mul_transpose hU
  have hM₁_pos : ∀ i : Fin d, 0 < lam i + σnSq := fun i ↦ add_pos_of_nonneg_of_pos (hlam i) hσ
  have hM₁_diag : R₁ + σnSq • (1 : Matrix (Fin d) (Fin d) ℝ) =
      U * Matrix.diagonal (fun i ↦ lam i + σnSq) * Uᵀ := by
    rw [hR₁_diag, orthogonal_diag_scalar hU σnSq, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j; simp only [Matrix.add_apply, Matrix.diagonal_apply]; split_ifs <;> simp
  have hM₁_inv : (R₁ + σnSq • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
      U * Matrix.diagonal (fun i ↦ (lam i + σnSq)⁻¹) * Uᵀ :=
    hM₁_diag ▸ orthogonal_diag_inv hU _ fun i ↦ (hM₁_pos i).ne'
  let g : Fin d → ℝ := fun i ↦ lam i / (lam i + σnSq)
  let p : Fin d → ℝ := fun i ↦ σnSq / (lam i + σnSq)
  have hG₁_diag : lmmseMatrix τ σnSq R₁ = U * (τ • Matrix.diagonal g) * Uᵀ := by
    rw [lmmseMatrix_def, hM₁_inv, hR₁_diag]
    calc τ • (U * Matrix.diagonal lam * Uᵀ *
          (U * Matrix.diagonal (fun i ↦ (lam i + σnSq)⁻¹) * Uᵀ))
        = U * (τ • (Matrix.diagonal lam * (Uᵀ * U) *
            Matrix.diagonal (fun i ↦ (lam i + σnSq)⁻¹))) * Uᵀ := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = U * (τ • Matrix.diagonal g) * Uᵀ := by
          rw [hU2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]; simp only [g, div_eq_mul_inv]
  have hPi_diag : τ • lmmseMatrix τ σnSq R₁ - 1 = U * (-Matrix.diagonal p) * Uᵀ := by
    rw [hG₁_diag, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← sq, hτ, one_smul]
    have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) = U * Matrix.diagonal (fun _ ↦ (1 : ℝ)) * Uᵀ := by
      simpa only [one_smul] using orthogonal_diag_scalar hU 1
    conv_lhs => rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.diagonal_apply, g, p]
    split_ifs with hij
    · field_simp [(hM₁_pos i).ne']; ring
    · simp
  refine ⟨?_, fun R ↦ ?_⟩
  · have hT : (U * (τ • Matrix.diagonal g) * Uᵀ)ᵀ = U * (τ • Matrix.diagonal g) * Uᵀ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_smul,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
    have hmul : U * (τ • Matrix.diagonal g) * Uᵀ * (U * (τ • Matrix.diagonal g) * Uᵀ) =
        U * (Matrix.diagonal g * Matrix.diagonal g) * Uᵀ := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
      rw [← sq, hτ, one_smul, ← Matrix.mul_assoc Uᵀ, hU2, Matrix.one_mul]
    rw [hG₁_diag, hT, hmul, Matrix.trace_smul, trace_conj_orthogonal hU, smul_eq_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply_eq, Finset.mul_sum, sq, g]
  · have hT : (U * (-Matrix.diagonal p) * Uᵀ)ᵀ = U * (-Matrix.diagonal p) * Uᵀ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_neg,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
    have hconj : (U * (-Matrix.diagonal p) * Uᵀ) * R * (U * (-Matrix.diagonal p) * Uᵀ) =
        U * (Matrix.diagonal p * (Uᵀ * R * U) * Matrix.diagonal p) * Uᵀ := by
      simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [hPi_diag, hT, hconj, trace_conj_orthogonal hU, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      Matrix.diagonal_mul_diagonal]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [p]; ring

/-- **Mismatched LMMSE MSE trace identity** (`\eqref{lmmse}`, `inference.tex:549`):
under `R₁ = R + Ω` with `R₁.PosDef`, `0 < σnSq`, `τ^2 = 1`, and
`Pimat = I_d - \tau \mathbf{G}_1`,
`J_{\mathrm{LM-ER}} = \mathrm{tr}\{(\mathbf{R}_1^{-1} + \sigma_n^{-2}\mathbf{I}_d)^{-1} -
\mathbf{\Pi}\mathbf{\Omega}\mathbf{\Pi}^T\}`. -/
theorem lmmse_mismatched_mse_eq {Ω_s : Type*} [MeasurableSpace Ω_s] {P : Measure Ω_s}
    {h n : Ω_s → EuclideanSpace ℝ (Fin d)} (hh : MemLp h 2 P) (hn : MemLp n 2 P)
    {τ σnSq : ℝ} (hτ : τ ^ 2 = 1) (hσ : 0 < σnSq)
    {R Ω R₁ : Matrix (Fin d) (Fin d) ℝ} (hR₁_eq : R₁ = R + Ω) (hR₁ : R₁.PosDef)
    (hh_cov : ∀ i j : Fin d, ∫ ω, h ω i * h ω j ∂P = R i j)
    (hn_cov : ∀ i j : Fin d, ∫ ω, n ω i * n ω j ∂P = if i = j then σnSq else 0)
    (hhn_unc : ∀ i j : Fin d, ∫ ω, h ω i * n ω j ∂P = 0) :
    let Pimat : Matrix (Fin d) (Fin d) ℝ := 1 - τ • lmmseMatrix τ σnSq R₁
    mseLoss P (fun ω ↦ τ • h ω + n ω) h (lmmseMismatchedEstimator τ σnSq R₁) =
      ((R₁⁻¹ + σnSq⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ - Pimat * Ω * Pimatᵀ).trace := by
  dsimp only; let G₁ := lmmseMatrix τ σnSq R₁; let Pimat := 1 - τ • G₁; let M₁ := R₁ + σnSq • 1
  have hM₁_pd : M₁.PosDef := posDef_cov_add_noise hR₁.posSemidef hσ
  have hM₁_inv : M₁ * M₁⁻¹ = 1 := Matrix.mul_nonsing_inv M₁ hM₁_pd.det_pos.ne'.isUnit
  have hinv_M₁ : M₁⁻¹ * M₁ = 1 := Matrix.nonsing_inv_mul M₁ hM₁_pd.det_pos.ne'.isUnit
  have hM₁inv_symm : (M₁⁻¹)ᵀ = M₁⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      hM₁_pd.isHermitian.eq]
  have hR₁_comm : R₁ * M₁⁻¹ = M₁⁻¹ * R₁ := by
    have hMR : M₁ * R₁ = R₁ * M₁ := by simp [M₁, add_mul, mul_add]
    calc R₁ * M₁⁻¹ = M₁⁻¹ * (M₁ * R₁) * M₁⁻¹ := by
          rw [← Matrix.mul_assoc, hinv_M₁, Matrix.one_mul]
      _ = M₁⁻¹ * R₁ := by rw [hMR, Matrix.mul_assoc, Matrix.mul_assoc, hM₁_inv, Matrix.mul_one]
  have hPi_eq : Pimat = σnSq • M₁⁻¹ := by
    have h1 : τ • G₁ = R₁ * M₁⁻¹ := by
      rw [show G₁ = lmmseMatrix τ σnSq R₁ from rfl, lmmseMatrix_def,
        smul_smul, ← sq, hτ, one_smul]
    calc Pimat = (M₁ - R₁) * M₁⁻¹ := by rw [Matrix.sub_mul, hM₁_inv]; simp [Pimat, h1]
      _ = σnSq • M₁⁻¹ := by simp [M₁]
  have hPi_symm : Pimatᵀ = Pimat := by rw [hPi_eq, Matrix.transpose_smul, hM₁inv_symm]
  have hG₁_prod : G₁ * G₁ᵀ = (R₁ * M₁⁻¹) * (M₁⁻¹ * R₁) := by
    rw [show G₁ = lmmseMatrix τ σnSq R₁ from rfl, lmmseMatrix_def, Matrix.transpose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hτ, one_smul, Matrix.transpose_mul,
      hM₁inv_symm, ← Matrix.conjTranspose_eq_transpose_of_trivial, hR₁.isHermitian.eq]
  have hbase : Pimat * R₁ * Pimatᵀ + σnSq • (G₁ * G₁ᵀ) = σnSq • (R₁ * M₁⁻¹) := by
    rw [hPi_symm, hPi_eq, hG₁_prod]
    calc (σnSq • M₁⁻¹) * R₁ * (σnSq • M₁⁻¹) + σnSq • (R₁ * M₁⁻¹ * (M₁⁻¹ * R₁))
        = σnSq • (M₁⁻¹ * R₁ * (σnSq • M₁⁻¹ + R₁ * M₁⁻¹)) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, hR₁_comm, smul_add]
      _ = σnSq • (M₁⁻¹ * R₁ * (M₁ * M₁⁻¹)) := by
          congr 2; simp only [M₁, add_mul, Matrix.smul_mul, Matrix.one_mul, add_comm]
      _ = σnSq • (R₁ * M₁⁻¹) := by rw [hM₁_inv, Matrix.mul_one, hR₁_comm]
  have hinv_id : (R₁⁻¹ + σnSq⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = σnSq • (R₁ * M₁⁻¹) := by
    have hR₁_inv : R₁⁻¹ * R₁ = 1 := Matrix.nonsing_inv_mul R₁ hR₁.det_pos.ne'.isUnit
    refine Matrix.inv_eq_right_inv ?_
    calc (R₁⁻¹ + σnSq⁻¹ • 1) * (σnSq • (R₁ * M₁⁻¹))
        = σnSq • (M₁⁻¹ + σnSq⁻¹ • (R₁ * M₁⁻¹)) := by
          rw [Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
            ← Matrix.mul_assoc, hR₁_inv, Matrix.one_mul]
      _ = (σnSq • 1 + R₁) * M₁⁻¹ := by
          rw [smul_add, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul, Matrix.add_mul,
            Matrix.smul_mul, Matrix.one_mul]
      _ = 1 := by simpa only [M₁, add_comm] using hM₁_inv
  have hAG : τ • G₁ - 1 = -Pimat := by simp only [Pimat]; abel
  rw [lmmseMismatchedEstimator_eq, linearEstimator_mse_eq_trace hh hn hh_cov hn_cov hhn_unc, hAG,
    Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
    eq_sub_of_add_eq hR₁_eq.symm, Matrix.mul_sub, Matrix.sub_mul]
  have hrearr : (Pimat * R₁ * Pimatᵀ - Pimat * Ω * Pimatᵀ) + σnSq • (G₁ * G₁ᵀ) =
      (Pimat * R₁ * Pimatᵀ + σnSq • (G₁ * G₁ᵀ)) - Pimat * Ω * Pimatᵀ := by abel
  rw [hrearr, hbase, hinv_id]

private lemma lmmse_scalar_mse_eq_sum {Ω_s : Type*} [MeasurableSpace Ω_s] {P : Measure Ω_s}
    {h n : Ω_s → EuclideanSpace ℝ (Fin d)} (hh : MemLp h 2 P) (hn : MemLp n 2 P)
    {τ σnSq σSq : ℝ} (hτ : τ ^ 2 = 1) (hσ : 0 < σnSq) (hσSq : 0 ≤ σSq)
    (hh_cov : ∀ i j : Fin d,
      ∫ ω, h ω i * h ω j ∂P = (σSq • (1 : Matrix (Fin d) (Fin d) ℝ)) i j)
    (hn_cov : ∀ i j : Fin d, ∫ ω, n ω i * n ω j ∂P = if i = j then σnSq else 0)
    (hhn_unc : ∀ i j : Fin d, ∫ ω, h ω i * n ω j ∂P = 0) :
    mseLoss P (fun ω ↦ τ • h ω + n ω) h
        (lmmseEstimator τ σnSq (σSq • (1 : Matrix (Fin d) (Fin d) ℝ))) =
      ∑ _i : Fin d, σSq * σnSq / (σSq + σnSq) := by
  have hR := (Matrix.PosDef.one (R := ℝ) (n := Fin d)).posSemidef.smul hσSq
  rw [(lmmseEstimator_mse_eq_trace hh hn hτ hσ hR hh_cov hn_cov hhn_unc).1]
  have h1pos : 0 < 1 + σnSq⁻¹ * σSq := by positivity
  have heq : (1 : Matrix (Fin d) (Fin d) ℝ) + σnSq⁻¹ • (σSq • 1) = (1 + σnSq⁻¹ * σSq) • 1 := by
    rw [add_smul, one_smul, smul_smul]
  have hinv : ((1 : Matrix (Fin d) (Fin d) ℝ) + σnSq⁻¹ • (σSq • 1))⁻¹ =
      (1 + σnSq⁻¹ * σSq)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [heq]; refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ h1pos.ne',
      one_smul]
  rw [hinv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, smul_eq_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_comm (d : ℝ)]
  congr 1; field_simp [hσ.ne', (add_pos_of_nonneg_of_pos hσSq hσ).ne', h1pos.ne']; ring

/-- **Repaired `\eqref{lmmse1}` (`inference.tex:563`)**: when `R = σSq • I_d`,
`Ω = U * diagonal eig * Uᵀ` with orthogonal `U`, and `R₁ = R + Ω` is positive semidefinite,
`J_{LM-ER} = J_{LMMSE} + ∑ i, (eig i)^2 * σnSq^2 / ((σSq + eig i + σnSq)^2 * (σSq + σnSq))`
(without the spurious factor `d` in literal `\eqref{lmmse1}`). -/
theorem lmmse1_repaired_spectral {Ω_s : Type*} [MeasurableSpace Ω_s] {P : Measure Ω_s}
    {h n : Ω_s → EuclideanSpace ℝ (Fin d)} (hh : MemLp h 2 P) (hn : MemLp n 2 P)
    {τ σnSq σSq : ℝ} (hτ : τ ^ 2 = 1) (hσ : 0 < σnSq) (hσSq : 0 ≤ σSq)
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U ∈ Matrix.unitaryGroup (Fin d) ℝ)
    (eig : Fin d → ℝ) {Ω R₁ : Matrix (Fin d) (Fin d) ℝ}
    (hΩ : Ω = U * Matrix.diagonal eig * Uᵀ)
    (hR₁_eq : R₁ = σSq • (1 : Matrix (Fin d) (Fin d) ℝ) + Ω) (hR₁ : R₁.PosSemidef)
    (hh_cov : ∀ i j : Fin d,
      ∫ ω, h ω i * h ω j ∂P = (σSq • (1 : Matrix (Fin d) (Fin d) ℝ)) i j)
    (hn_cov : ∀ i j : Fin d, ∫ ω, n ω i * n ω j ∂P = if i = j then σnSq else 0)
    (hhn_unc : ∀ i j : Fin d, ∫ ω, h ω i * n ω j ∂P = 0) :
    mseLoss P (fun ω ↦ τ • h ω + n ω) h (lmmseMismatchedEstimator τ σnSq R₁) =
      mseLoss P (fun ω ↦ τ • h ω + n ω) h
          (lmmseEstimator τ σnSq (σSq • (1 : Matrix (Fin d) (Fin d) ℝ))) +
        ∑ i : Fin d,
          (eig i) ^ 2 * σnSq ^ 2 / ((σSq + eig i + σnSq) ^ 2 * (σSq + σnSq)) := by
  obtain ⟨_, hU2⟩ := unitaryGroup_mul_transpose hU
  have hR₁_diag : R₁ = U * Matrix.diagonal (fun i ↦ σSq + eig i) * Uᵀ := by
    rw [hR₁_eq, hΩ, orthogonal_diag_scalar hU σSq, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j; simp only [Matrix.add_apply, Matrix.diagonal_apply]; split_ifs <;> simp
  have heig_nonneg : ∀ i : Fin d, 0 ≤ σSq + eig i := fun i ↦ by
    have hconj : Uᵀ * R₁ * U = Matrix.diagonal (fun j ↦ σSq + eig j) := by
      rw [hR₁_diag]; simp only [Matrix.mul_assoc, hU2, Matrix.mul_one]
      rw [← Matrix.mul_assoc, hU2, Matrix.one_mul]
    have hdiag_psd : (Matrix.diagonal (fun j ↦ σSq + eig j)).PosSemidef := hconj ▸ by simpa only
      [Matrix.conjTranspose_eq_transpose_of_trivial] using hR₁.conjTranspose_mul_mul_same U
    simpa only [Matrix.diagonal_apply_eq] using hdiag_psd.diag_nonneg (i := i)
  obtain ⟨hnoise_tr, hbias_tr⟩ :=
    lmmseMatrix_spectral_terms hτ hσ hU (fun i ↦ σSq + eig i) heig_nonneg hR₁_diag
  rw [lmmseMismatchedEstimator_eq, linearEstimator_mse_eq_trace hh hn hh_cov hn_cov hhn_unc,
    Matrix.trace_add, hbias_tr (σSq • 1), hnoise_tr,
    lmmse_scalar_mse_eq_sum hh hn hτ hσ hσSq hh_cov hn_cov hhn_unc,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hU_entry : (Uᵀ * (σSq • (1 : Matrix (Fin d) (Fin d) ℝ)) * U) i i = σSq := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU2]; simp
  rw [hU_entry]
  field_simp [(add_pos_of_nonneg_of_pos hσSq hσ).ne',
    (add_pos_of_nonneg_of_pos (heig_nonneg i) hσ).ne']
  ring

private lemma memLp_two_of_hasLaw_gaussian {Ω_s : Type*} [MeasurableSpace Ω_s] {P : Measure Ω_s}
    {u : Ω_s → EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin d) (Fin d) ℝ}
    (hu : HasLaw u (multivariateGaussian 0 S) P) : MemLp u 2 P :=
  (have h : MemLp id 2 (P.map u) := hu.map_eq.symm ▸ IsGaussian.memLp_two_id
  h).comp_of_map hu.aemeasurable

private lemma scalar_gaussian_counterexample_setup (d : ℕ) {σSq σnSq : ℝ}
    (hσSq : 0 ≤ σSq) (hσ : 0 < σnSq) :
    let R : Matrix (Fin d) (Fin d) ℝ := σSq • 1
    let N : Matrix (Fin d) (Fin d) ℝ := σnSq • 1
    let P : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      (multivariateGaussian 0 R).prod (multivariateGaussian 0 N)
    HasLaw Prod.fst (multivariateGaussian 0 R) P ∧ HasLaw Prod.snd (multivariateGaussian 0 N) P ∧
      IndepFun (Prod.fst : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → _)
        Prod.snd P ∧
      MemLp (Prod.fst : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → _) 2 P ∧
      MemLp (Prod.snd : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → _) 2 P ∧
      (∀ i j : Fin d, ∫ ω, ω.1 i * ω.1 j ∂P = R i j) ∧
      (∀ i j : Fin d, ∫ ω, ω.2 i * ω.2 j ∂P = if i = j then σnSq else 0) ∧
      (∀ i j : Fin d, ∫ ω, ω.1 i * ω.2 j ∂P = 0) ∧
      mseLoss P (fun ω ↦ (1 : ℝ) • ω.1 + ω.2) Prod.fst (lmmseEstimator 1 σnSq R) =
        (d : ℝ) * (σSq * σnSq / (σSq + σnSq)) := by
  dsimp only; let R : Matrix (Fin d) (Fin d) ℝ := σSq • 1
  let N : Matrix (Fin d) (Fin d) ℝ := σnSq • 1
  let P : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    (multivariateGaussian 0 R).prod (multivariateGaussian 0 N)
  have h1 := (Matrix.PosDef.one (R := ℝ) (n := Fin d)).posSemidef
  have hfst : HasLaw Prod.fst (multivariateGaussian 0 R) P :=
    ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
  have hsnd : HasLaw Prod.snd (multivariateGaussian 0 N) P :=
    ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩
  have hind := (indepFun_iff_hasLaw_prodMk_prod hfst hsnd).mpr HasLaw.id
  have hm1 := memLp_two_of_hasLaw_gaussian hfst; have hm2 := memLp_two_of_hasLaw_gaussian hsnd
  have hc1 := secondMoment_eq_of_hasLaw_multivariateGaussian_zero (h1.smul hσSq) hfst
  have hc2' : ∀ i j : Fin d, ∫ ω, ω.2 i * ω.2 j ∂P = if i = j then σnSq else 0 := fun i j ↦ by
    rw [secondMoment_eq_of_hasLaw_multivariateGaussian_zero (h1.smul hσ.le) hsnd i j]
    simp [Matrix.smul_apply, Matrix.one_apply]
  have hunc := uncorr_of_indepFun_hasLaw_multivariateGaussian_zero hfst hsnd hind
  have hlmmse := lmmse_scalar_mse_eq_sum hm1 hm2 (τ := 1) (by norm_num) hσ hσSq hc1 hc2' hunc
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlmmse
  exact ⟨hfst, hsnd, hind, hm1, hm2, hc1, hc2', hunc, hlmmse⟩

/-- **Counterexample to literal `\eqref{lmmse1}` (`inference.tex:563`)**: for `d = 2`, `\tau = 1`,
`R = I_2`, `\Omega = I_2` (`R_1 = 2 I_2`), and `\sigma_n^2 = 1`, the true mismatched LMMSE MSE is
`10 / 9` whereas literal `\eqref{lmmse1}` with the extra factor `d = 2` in the summand evaluates
to `1 + 2 / 9 = 11 / 9`. -/
theorem lmmse1_mismatched_literal_counterexample :
    ∃ (Ω_s : Type) (_ : MeasurableSpace Ω_s) (P : Measure Ω_s) (_ : IsProbabilityMeasure P)
      (h n : Ω_s → EuclideanSpace ℝ (Fin 2)),
      HasLaw h (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) P ∧
      HasLaw n (multivariateGaussian 0 ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) P ∧
      IndepFun h n P ∧
      mseLoss P (fun ω ↦ (1 : ℝ) • h ω + n ω) h
        (lmmseMismatchedEstimator 1 1 ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) = 10 / 9 ∧
      mseLoss P (fun ω ↦ (1 : ℝ) • h ω + n ω) h
          (lmmseEstimator 1 1 (1 : Matrix (Fin 2) (Fin 2) ℝ)) +
        ∑ _i : Fin 2, (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * (2 : ℝ) /
          ((1 + 1 + 1) ^ 2 * (1 + 1)) = 11 / 9 ∧
      (10 / 9 : ℝ) ≠ 11 / 9 := by
  have hpsd1 := (Matrix.PosDef.one (R := ℝ) (n := Fin 2)).posSemidef
  obtain ⟨hfst, hsnd, hind, hm_h, hm_n, hh_cov, hn_cov, hunc, hlmmse⟩ :=
    scalar_gaussian_counterexample_setup 2 zero_le_one zero_lt_one
  have hspec := lmmse1_repaired_spectral hm_h hm_n (by norm_num : (1 : ℝ) ^ 2 = 1) zero_lt_one
    zero_le_one (one_mem (Matrix.unitaryGroup (Fin 2) ℝ)) (fun _ ↦ (1 : ℝ))
    (Ω := (1 : Matrix (Fin 2) (Fin 2) ℝ)) (R₁ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (by simp [Matrix.diagonal_one])
    (by rw [one_smul, ← two_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ)])
    (hpsd1.smul (by norm_num)) hh_cov hn_cov hunc
  let P0 : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    (multivariateGaussian 0 ((1 : ℝ) • 1)).prod (multivariateGaussian 0 ((1 : ℝ) • 1))
  have hfst1 : HasLaw Prod.fst (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) P0 :=
    (congrArg (fun S : Matrix (Fin 2) (Fin 2) ℝ ↦
      HasLaw Prod.fst (multivariateGaussian 0 S) P0) (one_smul ℝ 1)).mp hfst
  refine ⟨_, inferInstance, _, inferInstance, Prod.fst, Prod.snd, hfst1, hsnd, hind, ?_, ?_,
    by norm_num⟩
  · rw [hspec, hlmmse]; norm_num
  · rw [show lmmseEstimator (d := 2) 1 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      lmmseEstimator 1 1 ((1 : ℝ) • 1) by simp only [one_smul], hlmmse]; norm_num

/-- **Counterexample to `inference.tex:567` (sign reversal `R = R_1 + \Omega`)**:
for `d = 1`, `\tau = 1`, `\sigma_n^2 = 1`, `R = 2`, `\Omega = 1`, and `R_1 = 1`
(`R = R_1 + \Omega`), true `J_{\mathrm{LM-ER}} = 3 / 4` (excess `1 / 12` over
`J_{\mathrm{LMMSE}} = 2 / 3`), whereas `inference.tex:567`'s formula yields
`2 / 3 + 1 / 48 = 11 / 16` (excess `1 / 48`). -/
theorem lmmse1_sign_reversal_counterexample :
    ∃ (Ω_s : Type) (_ : MeasurableSpace Ω_s) (P : Measure Ω_s) (_ : IsProbabilityMeasure P)
      (h n : Ω_s → EuclideanSpace ℝ (Fin 1)),
      HasLaw h (multivariateGaussian 0 ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) P ∧
      HasLaw n (multivariateGaussian 0 ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) P ∧
      IndepFun h n P ∧
      mseLoss P (fun ω ↦ (1 : ℝ) • h ω + n ω) h
        (lmmseMismatchedEstimator 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 3 / 4 ∧
      mseLoss P (fun ω ↦ (1 : ℝ) • h ω + n ω) h
        (lmmseEstimator 1 1 ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) = 2 / 3 ∧
      mseLoss P (fun ω ↦ (1 : ℝ) • h ω + n ω) h
          (lmmseEstimator 1 1 ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) +
        ∑ _i : Fin 1, (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * (1 : ℝ) /
          ((2 + 1 + 1) ^ 2 * (2 + 1)) = 11 / 16 ∧
      (3 / 4 : ℝ) ≠ 11 / 16 := by
  have hpsd1 := (Matrix.PosDef.one (R := ℝ) (n := Fin 1)).posSemidef
  obtain ⟨hfst, hsnd, hind, hm_h, hm_n, hh_cov, hn_cov, hunc, hlmmse⟩ :=
    scalar_gaussian_counterexample_setup 1 (by norm_num : (0 : ℝ) ≤ 2) zero_lt_one
  have hspec := lmmse1_repaired_spectral hm_h hm_n (by norm_num : (1 : ℝ) ^ 2 = 1) zero_lt_one
    (by norm_num : (0 : ℝ) ≤ 2) (one_mem (Matrix.unitaryGroup (Fin 1) ℝ)) (fun _ ↦ (-1 : ℝ))
    (Ω := -(1 : Matrix (Fin 1) (Fin 1) ℝ)) (R₁ := (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (by ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp)
    (by ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp; norm_num)
    hpsd1 hh_cov hn_cov hunc
  refine ⟨_, inferInstance, _, inferInstance, Prod.fst, Prod.snd, hfst, hsnd, hind, ?_, ?_, ?_,
    by norm_num⟩
  · rw [hspec, hlmmse]; norm_num
  all_goals (rw [hlmmse]; norm_num)

/-- **Optimality of LMMSE among all linear estimators**: under uncorrelated second moments `R`
and `\sigma_n^2 I_d`, any linear estimator `G x` has MSE at least `J_{\mathrm{LMMSE}}`. -/
theorem lmmseEstimator_mse_le_linearEstimator {Ω_s : Type*} [MeasurableSpace Ω_s]
    {P : Measure Ω_s} {h n : Ω_s → EuclideanSpace ℝ (Fin d)} (hh : MemLp h 2 P)
    (hn : MemLp n 2 P) {τ σnSq : ℝ} (hτ : τ ^ 2 = 1) (hσ : 0 < σnSq)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.PosSemidef)
    (hh_cov : ∀ i j : Fin d, ∫ ω, h ω i * h ω j ∂P = R i j)
    (hn_cov : ∀ i j : Fin d, ∫ ω, n ω i * n ω j ∂P = if i = j then σnSq else 0)
    (hhn_unc : ∀ i j : Fin d, ∫ ω, h ω i * n ω j ∂P = 0)
    (G : Matrix (Fin d) (Fin d) ℝ) :
    mseLoss P (fun ω ↦ τ • h ω + n ω) h (lmmseEstimator τ σnSq R) ≤
      mseLoss P (fun ω ↦ τ • h ω + n ω) h G.toEuclideanLin := by
  let G₀ := lmmseMatrix τ σnSq R; let Δ := G - G₀; let M := R + σnSq • 1
  have hM_pd : M.PosDef := posDef_cov_add_noise hR hσ
  have hG₀M : G₀ * M = τ • R := lmmseMatrix_mul_self_add τ σnSq hM_pd.det_pos.ne'.isUnit
  have hlmmse_fn : lmmseEstimator τ σnSq R = G₀.toEuclideanLin := by ext x i; rfl
  have hcross : (τ • G₀ - 1) * R * (τ • Δ)ᵀ + σnSq • (G₀ * Δᵀ) = 0 := by
    have h1 : τ • (τ • G₀ - 1) * R + σnSq • G₀ = 0 := by
      have hexp : τ • (τ • G₀ - 1) * R + σnSq • G₀ = G₀ * M - τ • R := by
        simp only [smul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul, ← sq, hτ,
          one_smul, M, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]; abel
      exact hexp.trans (sub_eq_zero.mpr hG₀M)
    rw [Matrix.transpose_smul, Matrix.mul_smul, ← Matrix.smul_mul τ, ← Matrix.smul_mul σnSq,
      ← Matrix.add_mul, ← Matrix.smul_mul τ, h1, Matrix.zero_mul]
  have hcrossT : (τ • Δ) * R * (τ • G₀ - 1)ᵀ + σnSq • (Δ * G₀ᵀ) = 0 := by
    have hRT : Rᵀ = R := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hR.isHermitian.eq]
    simpa only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_smul,
      Matrix.transpose_transpose, hRT, Matrix.mul_assoc, Matrix.transpose_zero]
      using congrArg Matrix.transpose hcross
  have hquad : (τ • Δ) * R * (τ • Δ)ᵀ + σnSq • (Δ * Δᵀ) = Δ * M * Δᵀ := by
    simp only [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← sq, hτ,
      one_smul, M, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
  have hdiff_mat : ((τ • G - 1) * R * (τ • G - 1)ᵀ + σnSq • (G * Gᵀ)) -
      ((τ • G₀ - 1) * R * (τ • G₀ - 1)ᵀ + σnSq • (G₀ * G₀ᵀ)) = Δ * M * Δᵀ := by
    have hG_eq : G = G₀ + Δ := by simp [Δ]
    have hA : τ • G - 1 = (τ • G₀ - 1) + τ • Δ := by rw [hG_eq, smul_add]; abel
    rw [hA, Matrix.transpose_add, hG_eq, Matrix.transpose_add]
    calc (((τ • G₀ - 1) + τ • Δ) * R * ((τ • G₀ - 1)ᵀ + (τ • Δ)ᵀ) +
          σnSq • ((G₀ + Δ) * (G₀ᵀ + Δᵀ))) -
          ((τ • G₀ - 1) * R * (τ • G₀ - 1)ᵀ + σnSq • (G₀ * G₀ᵀ))
        = ((τ • G₀ - 1) * R * (τ • Δ)ᵀ + σnSq • (G₀ * Δᵀ)) +
            ((τ • Δ) * R * (τ • G₀ - 1)ᵀ + σnSq • (Δ * G₀ᵀ)) +
            ((τ • Δ) * R * (τ • Δ)ᵀ + σnSq • (Δ * Δᵀ)) := by
          simp only [Matrix.add_mul, Matrix.mul_add, smul_add]; abel
      _ = Δ * M * Δᵀ := by rw [hcross, hcrossT, zero_add, zero_add, hquad]
  have hpsd : (Δ * M * Δᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hM_pd.posSemidef.mul_mul_conjTranspose_same Δ
  rw [hlmmse_fn, linearEstimator_mse_eq_trace hh hn hh_cov hn_cov hhn_unc,
    linearEstimator_mse_eq_trace hh hn hh_cov hn_cov hhn_unc, ← sub_nonneg, ← Matrix.trace_sub,
    hdiff_mat]
  exact Finset.sum_nonneg fun i _ ↦ hpsd.diag_nonneg

/-- **Mismatched LMMSE MSE dominates true LMMSE MSE**
(`J_{\mathrm{LM-ER}} \ge J_{\mathrm{LMMSE}}`): for any covariance matrix `R₁`,
`mseLoss ... (lmmseEstimator τ σnSq R) ≤ mseLoss ... (lmmseMismatchedEstimator τ σnSq R₁)`. -/
theorem lmmse_mismatched_ge_lmmse {Ω_s : Type*} [MeasurableSpace Ω_s] {P : Measure Ω_s}
    {h n : Ω_s → EuclideanSpace ℝ (Fin d)} (hh : MemLp h 2 P) (hn : MemLp n 2 P)
    {τ σnSq : ℝ} (hτ : τ ^ 2 = 1) (hσ : 0 < σnSq)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.PosSemidef) (R₁ : Matrix (Fin d) (Fin d) ℝ)
    (hh_cov : ∀ i j : Fin d, ∫ ω, h ω i * h ω j ∂P = R i j)
    (hn_cov : ∀ i j : Fin d, ∫ ω, n ω i * n ω j ∂P = if i = j then σnSq else 0)
    (hhn_unc : ∀ i j : Fin d, ∫ ω, h ω i * n ω j ∂P = 0) :
    mseLoss P (fun ω ↦ τ • h ω + n ω) h (lmmseEstimator τ σnSq R) ≤
      mseLoss P (fun ω ↦ τ • h ω + n ω) h (lmmseMismatchedEstimator τ σnSq R₁) :=
  lmmseEstimator_mse_le_linearEstimator hh hn hτ hσ hR hh_cov hn_cov hhn_unc
    (lmmseMatrix τ σnSq R₁)

/-- **LMMSE global stability bound** (`inference.tex:652`): for ANY positive semidefinite
true covariance `R` and ANY positive semidefinite assumed covariance `R₁`,
`J_{\mathrm{LM-ER}} \le \mathrm{tr}(R) + d \sigma_n^2`, uniformly in the mismatch `\Omega`. -/
theorem lmmse_mismatched_mse_le_trace_add {Ω_s : Type*} [MeasurableSpace Ω_s] {P : Measure Ω_s}
    {h n : Ω_s → EuclideanSpace ℝ (Fin d)} (hh : MemLp h 2 P) (hn : MemLp n 2 P)
    {τ σnSq : ℝ} (hτ : τ ^ 2 = 1) (hσ : 0 < σnSq)
    {R R₁ : Matrix (Fin d) (Fin d) ℝ} (hR : R.PosSemidef) (hR₁ : R₁.PosSemidef)
    (hh_cov : ∀ i j : Fin d, ∫ ω, h ω i * h ω j ∂P = R i j)
    (hn_cov : ∀ i j : Fin d, ∫ ω, n ω i * n ω j ∂P = if i = j then σnSq else 0)
    (hhn_unc : ∀ i j : Fin d, ∫ ω, h ω i * n ω j ∂P = 0) :
    mseLoss P (fun ω ↦ τ • h ω + n ω) h (lmmseMismatchedEstimator τ σnSq R₁) ≤
      R.trace + (d : ℝ) * σnSq := by
  let U : Matrix (Fin d) (Fin d) ℝ := hR₁.isHermitian.eigenvectorUnitary
  have hU : U ∈ Matrix.unitaryGroup (Fin d) ℝ := hR₁.isHermitian.eigenvectorUnitary.prop
  let lam : Fin d → ℝ := hR₁.isHermitian.eigenvalues
  have hlam : ∀ i, 0 ≤ lam i := hR₁.eigenvalues_nonneg
  have hR₁_diag : R₁ = U * Matrix.diagonal lam * Uᵀ := by
    simpa only [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp]
      using hR₁.isHermitian.spectral_theorem
  obtain ⟨hnoise_tr, hbias_tr⟩ := lmmseMatrix_spectral_terms hτ hσ hU lam hlam hR₁_diag
  rw [lmmseMismatchedEstimator_eq, linearEstimator_mse_eq_trace hh hn hh_cov hn_cov hhn_unc,
    Matrix.trace_add, hbias_tr R, hnoise_tr]
  have hG_bound : ∑ i : Fin d, σnSq * (lam i / (lam i + σnSq)) ^ 2 ≤ (d : ℝ) * σnSq := by
    refine (Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right hσ.le ?_).trans_eq (by simp)
    have hpos := add_pos_of_nonneg_of_pos (hlam i) hσ
    have hg0 : 0 ≤ lam i / (lam i + σnSq) := div_nonneg (hlam i) hpos.le
    have hg1 : lam i / (lam i + σnSq) ≤ 1 := (div_le_one hpos).mpr (by linarith); nlinarith
  have hS_psd : (Uᵀ * R * U).PosSemidef := by simpa only
    [Matrix.conjTranspose_eq_transpose_of_trivial] using hR.conjTranspose_mul_mul_same U
  have hR_bound : ∑ i : Fin d, (σnSq / (lam i + σnSq)) ^ 2 * (Uᵀ * R * U) i i ≤ R.trace := by
    refine (Finset.sum_le_sum (g := fun i ↦ (Uᵀ * R * U) i i) fun i _ ↦ ?_).trans_eq ?_
    · have hpos := add_pos_of_nonneg_of_pos (hlam i) hσ
      have hp0 : 0 ≤ σnSq / (lam i + σnSq) := div_nonneg hσ.le hpos.le
      have hp1 : σnSq / (lam i + σnSq) ≤ 1 := (div_le_one hpos).mpr (by linarith [hlam i])
      exact mul_le_of_le_one_left (hS_psd.diag_nonneg (i := i)) (by nlinarith)
    · change (Uᵀ * R * U).trace = R.trace
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, (unitaryGroup_mul_transpose hU).1,
        Matrix.one_mul]
  exact add_le_add hR_bound hG_bound

end MismatchedLMMSE

section CaseIMismatchedDL

open scoped MatrixOrder

variable {d : ℕ}

/-- Mismatched MMSE target estimator `\mathbf{h}_{\mathrm{MM-ER}}(\mathbf{x}) =
\mathbf{C}_{\mathbf{h}_{\mathrm{er}}\mathbf{x}_{\mathrm{er}}}
\mathbf{C}_{\mathbf{x}_{\mathrm{er}}\mathbf{x}_{\mathrm{er}}}^{-1} \mathbf{x}` (`\eqref{error}`,
`inference.tex:613`), equal to `lmmseEstimator \tau \sigma_n^2 (R + \Omega_\zeta)` under the
Case I Gaussian training model `\mathbf{h}_{\mathrm{er}} = \mathbf{h} + \boldsymbol{\zeta}`,
`\mathbf{x}_{\mathrm{er}} = \tau \mathbf{h}_{\mathrm{er}} + \mathbf{n}`. -/
@[expose] noncomputable def mmseMismatchedEstimator (τ σnSq : ℝ) (R Ωζ : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  lmmseEstimator τ σnSq (R + Ωζ) x

lemma mmseMismatchedEstimator_def (τ σnSq : ℝ) (R Ωζ : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    mmseMismatchedEstimator τ σnSq R Ωζ x = lmmseEstimator τ σnSq (R + Ωζ) x := rfl

@[simp, grind =]
lemma mmseMismatchedEstimator_apply (τ σnSq : ℝ) (R Ωζ : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    mmseMismatchedEstimator τ σnSq R Ωζ x =
      (lmmseMatrix τ σnSq (R + Ωζ)).toEuclideanLin x := rfl

lemma measurable_mmseMismatchedEstimator (τ σnSq : ℝ) (R Ωζ : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (mmseMismatchedEstimator τ σnSq R Ωζ) := measurable_lmmseEstimator _ _ _

private lemma memLp_linear_comp {Ω_s : Type*} [MeasurableSpace Ω_s] {P : Measure Ω_s}
    {x : Ω_s → EuclideanSpace ℝ (Fin d)} (hx : MemLp x 2 P) (M : Matrix (Fin d) (Fin d) ℝ) :
    MemLp (fun ω ↦ M.toEuclideanLin (x ω)) 2 P := by
  have hfn : (fun ω ↦ M.toEuclideanLin (x ω)) = Matrix.toEuclideanCLM (𝕜 := ℝ) M ∘ x := by
    funext ω; exact congrArg (fun f : _ →ₗ[ℝ] _ ↦ f (x ω))
      (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (𝕜 := ℝ) M).symm
  rw [hfn]; exact (Matrix.toEuclideanCLM (𝕜 := ℝ) M).comp_memLp' hx

private lemma memLp_dnnFun_of_mem_paramBall {Ω_s : Type*} [MeasurableSpace Ω_s] {P : Measure Ω_s}
    [IsFiniteMeasure P] (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = d) {B : ℝ}
    {x : Ω_s → EuclideanSpace ℝ (Fin d)} (hx_m : Measurable x) (hx_mem : MemLp x 2 P)
    {θ : Fin Φ.chain.paramCount → ℝ} (hθ : θ ∈ paramBall Φ B) :
    MemLp (fun ω ↦ dnnFun Φ hin hout θ (x ω)) 2 P := by
  obtain ⟨Cg, _, hlin⟩ := exists_linearGrowth_paramBall Φ hin hout B
  exact ((hx_mem.norm.add (memLp_const (1 : ℝ))).const_mul Cg).mono'
    ((measurable_dnnFun Φ hin hout θ).comp hx_m).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ hlin θ hθ (x ω))

private lemma hasLaw_add_of_indepFun_multivariateGaussian_zero {Ω_s : Type*} [MeasurableSpace Ω_s]
    {P : Measure Ω_s} {u v : Ω_s → EuclideanSpace ℝ (Fin d)}
    {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (hu : HasLaw u (multivariateGaussian 0 S₁) P)
    (hv : HasLaw v (multivariateGaussian 0 S₂) P) (hind : IndepFun u v P) :
    HasLaw (fun ω ↦ u ω + v ω) (multivariateGaussian 0 (S₁ + S₂)) P := by
  have hadd := hind.hasLaw_fun_add hu hv
  rwa [TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0 hS₁ hS₂,
    add_zero] at hadd

private lemma hasLaw_smul_add_of_indepFun_multivariateGaussian_zero {Ω_s : Type*}
    [MeasurableSpace Ω_s] {P : Measure Ω_s} {h n : Ω_s → EuclideanSpace ℝ (Fin d)}
    {τ σnSq : ℝ} (hτ : τ ^ 2 = 1) (hσ : 0 < σnSq) {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R.PosSemidef) (hh : HasLaw h (multivariateGaussian 0 R) P)
    (hn : HasLaw n (multivariateGaussian 0 (σnSq • (1 : Matrix (Fin d) (Fin d) ℝ))) P)
    (hind : IndepFun h n P) :
    HasLaw (fun ω ↦ τ • h ω + n ω)
      (multivariateGaussian 0 (R + σnSq • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  have hS₂ := ((Matrix.PosDef.one (R := ℝ) (n := Fin d)).smul hσ).posSemidef
  have hmap : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) R).map (fun z ↦ 0 + τ • z) =
      multivariateGaussian 0 R := by
    rw [TauCeti.Probability.map_add_smul_multivariateGaussian 0 hR 0 τ, smul_zero, add_zero, hτ,
      one_smul]
  have hcomp : HasLaw (fun z : EuclideanSpace ℝ (Fin d) ↦ τ • z) (multivariateGaussian 0 R)
      (multivariateGaussian 0 R) := ⟨by fun_prop, by simpa only [zero_add] using hmap⟩
  exact hasLaw_add_of_indepFun_multivariateGaussian_zero hR hS₂ (hcomp.fun_comp hh) hn
    (hind.comp (by fun_prop) measurable_id)

/-- **Case I training MMSE characterization** (`\eqref{error}`, `inference.tex:611–614`):
under `\mathbf{h}_{\mathrm{er}} = \mathbf{h} + \boldsymbol{\zeta}` and
`\mathbf{x}_{\mathrm{er}} = \tau \mathbf{h}_{\mathrm{er}} + \mathbf{n}` with independent centered
Gaussians, `\mathbb{E}\{\mathbf{h}_{\mathrm{er}} \mid \mathbf{x}_{\mathrm{er}}\}` equals
`mmseMismatchedEstimator \tau \sigma_n^2 R \Omega_\zeta(\mathbf{x}_{\mathrm{er}})` almost
everywhere. -/
theorem caseI_training_mmse_eq_mmseMismatchedEstimator {Ω_s : Type*} [MeasurableSpace Ω_s]
    {P : Measure Ω_s} [IsProbabilityMeasure P] {h ζ n : Ω_s → EuclideanSpace ℝ (Fin d)}
    {τ σnSq : ℝ} (hτ : τ ^ 2 = 1) (hσ : 0 < σnSq) {R Ωζ : Matrix (Fin d) (Fin d) ℝ}
    (hR : R.PosSemidef) (hΩζ : Ωζ.PosSemidef)
    (hh : HasLaw h (multivariateGaussian 0 R) P)
    (hζ : HasLaw ζ (multivariateGaussian 0 Ωζ) P)
    (hn : HasLaw n (multivariateGaussian 0 (σnSq • (1 : Matrix (Fin d) (Fin d) ℝ))) P)
    (hhζ : IndepFun h ζ P) (hhζn : IndepFun (fun ω ↦ h ω + ζ ω) n P)
    (hhm : Measurable h) (hζm : Measurable ζ) (hnm : Measurable n) :
    let h_er := fun ω ↦ h ω + ζ ω
    let x_er := fun ω ↦ τ • h_er ω + n ω
    (fun ω ↦ mmseMismatchedEstimator τ σnSq R Ωζ (x_er ω)) =ᵐ[P]
        P[h_er | MeasurableSpace.comap x_er inferInstance] ∧
      mseLoss P x_er h_er (mmseMismatchedEstimator τ σnSq R Ωζ) =
        ((R + Ωζ) * (1 + σnSq⁻¹ • (R + Ωζ))⁻¹).trace ∧
      mseLoss P x_er h_er (mmseEstimator P x_er h_er) =
        mseLoss P x_er h_er (mmseMismatchedEstimator τ σnSq R Ωζ) := by
  have hh_er := hasLaw_add_of_indepFun_multivariateGaussian_zero hR hΩζ hh hζ hhζ
  rw [show mmseMismatchedEstimator τ σnSq R Ωζ = lmmseEstimator τ σnSq (R + Ωζ) from
    funext fun _ ↦ rfl]
  exact gaussian_condExp_eq_lmmse hτ hσ (hR.add hΩζ) hh_er hn hhζn (hhm.add hζm) hnm

/-- **Repaired `\eqref{dlerr}` (`inference.tex:621`)**: restoring the outer expectation
`\mathbb{E}\{\cdot\}` omitted in literal `\eqref{dlerr}`, the deployment MSE of
`mmseMismatchedEstimator` under `(h, n)` decomposes as `J_{\mathrm{LMMSE}} +
\mathbb{E}\{\|(\mathbf{G}_{\mathrm{MM-ER}} - \mathbf{G}_{\mathrm{LMMSE}})\mathbf{x}\|_2^2\}`. -/
theorem dlerr_repaired {Ω_s : Type*} [MeasurableSpace Ω_s] {P : Measure Ω_s}
    [IsProbabilityMeasure P] {h n : Ω_s → EuclideanSpace ℝ (Fin d)}
    {τ σnSq : ℝ} (hτ : τ ^ 2 = 1) (hσ : 0 < σnSq)
    {R : Matrix (Fin d) (Fin d) ℝ} (Ωζ : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosSemidef)
    (hh : HasLaw h (multivariateGaussian 0 R) P)
    (hn : HasLaw n (multivariateGaussian 0 (σnSq • (1 : Matrix (Fin d) (Fin d) ℝ))) P)
    (hind : IndepFun h n P) (hhm : Measurable h) (hnm : Measurable n) :
    let x := fun ω ↦ τ • h ω + n ω
    mseLoss P x h (mmseMismatchedEstimator τ σnSq R Ωζ) =
      mseLoss P x h (lmmseEstimator τ σnSq R) +
        ∫ ω, ‖mmseMismatchedEstimator τ σnSq R Ωζ (x ω) -
          lmmseEstimator τ σnSq R (x ω)‖ ^ 2 ∂P := by
  dsimp only; let x : Ω_s → EuclideanSpace ℝ (Fin d) := fun ω ↦ τ • h ω + n ω
  have hx_mem : MemLp x 2 P :=
    ((memLp_two_of_hasLaw_gaussian hh).const_smul τ).add (memLp_two_of_hasLaw_gaussian hn)
  have hfx_mem : MemLp (fun ω ↦ mmseMismatchedEstimator τ σnSq R Ωζ (x ω)) 2 P := by
    simpa only [mmseMismatchedEstimator_apply] using
      memLp_linear_comp hx_mem (lmmseMatrix τ σnSq (R + Ωζ))
  rw [add_comm]
  exact orthogonal_principle_of_ae_eq_condExp ((hhm.const_smul τ).add hnm)
    (memLp_two_of_hasLaw_gaussian hh)
    (gaussian_condExp_eq_lmmse hτ hσ hR hh hn hind hhm hnm).1
    (measurable_mmseMismatchedEstimator τ σnSq R Ωζ) hfx_mem

/-- **Counterexample to literal `\eqref{dlerr}` (`inference.tex:621`)**: without the outer
expectation `\mathbb{E}\{\cdot\}`, the RHS is a random variable of `x`; at `d = 1`, `\tau = 1`,
`R = 1`, `\Omega_\zeta = 1`, `\sigma_n^2 = 1`, evaluating at `x = 0` yields `1 / 2`, whereas the
true `J_{\mathrm{DL-ER}} = 5 / 9`. -/
theorem dlerr_literal_counterexample :
    ∃ (Ω_s : Type) (_ : MeasurableSpace Ω_s) (P : Measure Ω_s) (_ : IsProbabilityMeasure P)
      (h n : Ω_s → EuclideanSpace ℝ (Fin 1)),
      HasLaw h (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) P ∧
      HasLaw n (multivariateGaussian 0 ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) P ∧
      IndepFun h n P ∧
      mseLoss P (fun ω ↦ (1 : ℝ) • h ω + n ω) h
        (mmseMismatchedEstimator 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) 1) = 5 / 9 ∧
      mseLoss P (fun ω ↦ (1 : ℝ) • h ω + n ω) h
          (lmmseEstimator 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ)) +
        ‖mmseMismatchedEstimator 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 -
          lmmseEstimator 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) 0‖ ^ 2 = 1 / 2 ∧
      (5 / 9 : ℝ) ≠ 1 / 2 := by
  have hpsd1 := (Matrix.PosDef.one (R := ℝ) (n := Fin 1)).posSemidef
  obtain ⟨hfst, hsnd, hind, hm_h, hm_n, hh_cov, hn_cov, hunc, hlmmse⟩ :=
    scalar_gaussian_counterexample_setup 1 zero_le_one zero_lt_one
  have hspec := lmmse1_repaired_spectral hm_h hm_n (by norm_num : (1 : ℝ) ^ 2 = 1) zero_lt_one
    zero_le_one (1 : Matrix.unitaryGroup (Fin 1) ℝ).prop (fun _ ↦ (1 : ℝ))
    (Ω := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (R₁ := (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (by simp [Matrix.diagonal_one])
    (by rw [one_smul, ← two_smul ℝ (1 : Matrix (Fin 1) (Fin 1) ℝ)])
    (hpsd1.smul (by norm_num)) hh_cov hn_cov hunc
  let P0 : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    (multivariateGaussian 0 ((1 : ℝ) • 1)).prod (multivariateGaussian 0 ((1 : ℝ) • 1))
  have hfst1 : HasLaw Prod.fst (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) P0 :=
    (congrArg (fun S : Matrix (Fin 1) (Fin 1) ℝ ↦
      HasLaw Prod.fst (multivariateGaussian 0 S) P0) (one_smul ℝ 1)).mp hfst
  refine ⟨_, inferInstance, _, inferInstance, Prod.fst, Prod.snd, hfst1, hsnd, hind, ?_, ?_,
    by norm_num⟩
  · rw [show mmseMismatchedEstimator 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 =
        lmmseMismatchedEstimator 1 1 ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) from
      funext fun z ↦ by rw [mmseMismatchedEstimator_def, lmmseMismatchedEstimator_def,
        ← two_smul ℝ (1 : Matrix (Fin 1) (Fin 1) ℝ)], hspec, hlmmse]; norm_num
  · simp only [mmseMismatchedEstimator_apply, lmmseEstimator_apply, map_zero, sub_self, norm_zero,
      zero_pow two_ne_zero, add_zero]
    rw [show lmmseEstimator (d := 1) 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      lmmseEstimator 1 1 ((1 : ℝ) • 1) by simp only [one_smul], hlmmse]; norm_num

/-- **Spectral excess-MSE identity for Case I Mismatched DL** (`\eqref{DL-ER}`,
`inference.tex:632`): when `R = \sigma^2 I_d` and
`\Omega_\zeta = U \mathrm{diag}(\sigma_{\zeta, i}^2) U^T`,
`J_{\mathrm{DL-ER}} = J_{\mathrm{LMMSE}} +
\sum_i \sigma_{\zeta,i}^4 \sigma_n^4 / ((\sigma^2 + \sigma_{\zeta,i}^2 + \sigma_n^2)^2
(\sigma^2 + \sigma_n^2))`. -/
theorem dlerr_spectral_eq {Ω_s : Type*} [MeasurableSpace Ω_s] {P : Measure Ω_s}
    {h n : Ω_s → EuclideanSpace ℝ (Fin d)} (hh : MemLp h 2 P) (hn : MemLp n 2 P)
    {τ σnSq σSq : ℝ} (hτ : τ ^ 2 = 1) (hσ : 0 < σnSq) (hσSq : 0 ≤ σSq)
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U ∈ Matrix.unitaryGroup (Fin d) ℝ)
    (σζSq : Fin d → ℝ) (hσζ : ∀ i, 0 ≤ σζSq i) {Ωζ : Matrix (Fin d) (Fin d) ℝ}
    (hΩζ : Ωζ = U * Matrix.diagonal σζSq * Uᵀ)
    (hh_cov : ∀ i j : Fin d,
      ∫ ω, h ω i * h ω j ∂P = (σSq • (1 : Matrix (Fin d) (Fin d) ℝ)) i j)
    (hn_cov : ∀ i j : Fin d, ∫ ω, n ω i * n ω j ∂P = if i = j then σnSq else 0)
    (hhn_unc : ∀ i j : Fin d, ∫ ω, h ω i * n ω j ∂P = 0) :
    mseLoss P (fun ω ↦ τ • h ω + n ω) h
        (mmseMismatchedEstimator τ σnSq (σSq • (1 : Matrix (Fin d) (Fin d) ℝ)) Ωζ) =
      mseLoss P (fun ω ↦ τ • h ω + n ω) h
          (lmmseEstimator τ σnSq (σSq • (1 : Matrix (Fin d) (Fin d) ℝ))) +
        ∑ i : Fin d,
          (σζSq i) ^ 2 * σnSq ^ 2 / ((σSq + σζSq i + σnSq) ^ 2 * (σSq + σnSq)) := by
  have hR_psd := (Matrix.PosDef.one (R := ℝ) (n := Fin d)).posSemidef.smul hσSq
  have hΩζ_psd : Ωζ.PosSemidef := hΩζ ▸ by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosSemidef.diagonal hσζ).mul_mul_conjTranspose_same U
  rw [show mmseMismatchedEstimator τ σnSq (σSq • (1 : Matrix (Fin d) (Fin d) ℝ)) Ωζ =
      lmmseMismatchedEstimator τ σnSq (σSq • (1 : Matrix (Fin d) (Fin d) ℝ) + Ωζ) from
    funext fun _ ↦ rfl]
  exact lmmse1_repaired_spectral hh hn hτ hσ hσSq hU σζSq hΩζ rfl (hR_psd.add hΩζ_psd)
    hh_cov hn_cov hhn_unc

/-- **Spectral Radon–Nikodym domination for Loewner-ordered centered Gaussians**: whenever
`0 < S₁` and `S₁ ≤ S₂`, the density of `\mathcal{N}(0, S_1)` is bounded everywhere by
`\sqrt{\det(S_2) / \det(S_1)}` times the density of `\mathcal{N}(0, S_2)`, yielding
measure domination and integral comparison for all nonnegative `L^1(\mathcal{N}(0, S_2))`
functions. -/
theorem multivariateGaussian_density_ratio_le_of_posDef_le
    {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁.PosDef) (hS₁₂ : S₁ ≤ S₂) :
    let C : ℝ := Real.sqrt (S₂.det / S₁.det)
    0 < C ∧
      (∀ z : EuclideanSpace ℝ (Fin d),
        TauCeti.Probability.multivariateGaussianPDF 0 S₁ z ≤
          ENNReal.ofReal C * TauCeti.Probability.multivariateGaussianPDF 0 S₂ z) ∧
      multivariateGaussian 0 S₁ ≤ ENNReal.ofReal C • multivariateGaussian 0 S₂ ∧
      ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ}, (∀ z, 0 ≤ g z) →
        Integrable g (multivariateGaussian 0 S₂) →
        Integrable g (multivariateGaussian 0 S₁) ∧
          ∫ z, g z ∂(multivariateGaussian 0 S₁) ≤ C * ∫ z, g z ∂(multivariateGaussian 0 S₂) := by
  dsimp only
  have hS₂ : S₂.PosDef := by
    simpa only [add_sub_cancel] using hS₁.add_posSemidef (Matrix.le_iff.mp hS₁₂)
  let C : ℝ := Real.sqrt (S₂.det / S₁.det)
  have hC : 0 < C := Real.sqrt_pos.mpr (div_pos hS₂.det_pos hS₁.det_pos)
  have hquad : ∀ z : EuclideanSpace ℝ (Fin d),
      ⟪z, S₂⁻¹.toEuclideanLin z⟫ ≤ ⟪z, S₁⁻¹.toEuclideanLin z⟫ := fun z ↦ by
    have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
      (Matrix.le_iff.mp (hS₁.inv_le_inv hS₁₂))).2 z.ofLp
    have hinner : ∀ A : Matrix (Fin d) (Fin d) ℝ,
        ⟪z, A.toEuclideanLin z⟫ = star z.ofLp ⬝ᵥ A *ᵥ z.ofLp := fun A ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp [Matrix.toLpLin_apply]
    rw [hinner S₂⁻¹, hinner S₁⁻¹]
    simpa only [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] using hpsd
  have hpdf : ∀ z : EuclideanSpace ℝ (Fin d),
      TauCeti.Probability.multivariateGaussianPDF 0 S₁ z ≤
        ENNReal.ofReal C * TauCeti.Probability.multivariateGaussianPDF 0 S₂ z := fun z ↦ by
    rw [TauCeti.Probability.multivariateGaussianPDF_def,
      TauCeti.Probability.multivariateGaussianPDF_def, ← ENNReal.ofReal_mul hC.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
      TauCeti.Probability.multivariateGaussianPDFReal_def]
    simp only [sub_zero]
    have hexp : Real.exp (-⟪z, S₁⁻¹.toEuclideanLin z⟫ / 2) ≤
        Real.exp (-⟪z, S₂⁻¹.toEuclideanLin z⟫ / 2) := Real.exp_le_exp.mpr (by linarith [hquad z])
    have hrpow : ∀ {a : ℝ}, 0 < a → a ^ (-(1 : ℝ) / 2) = (Real.sqrt a)⁻¹ := fun {a} ha ↦ by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ha.le]; congr 1; ring
    have hdet_eq : C * S₂.det ^ (-(1 : ℝ) / 2) = S₁.det ^ (-(1 : ℝ) / 2) := by
      rw [hrpow hS₂.det_pos, hrpow hS₁.det_pos, show C = Real.sqrt (S₂.det / S₁.det) from rfl,
        Real.sqrt_div hS₂.det_pos.le]
      field_simp [(Real.sqrt_pos.mpr hS₁.det_pos).ne', (Real.sqrt_pos.mpr hS₂.det_pos).ne']
    have hcoef :
        0 ≤ (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S₂.det ^ (-(1 : ℝ) / 2) :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hS₂.det_pos.le _)
    calc (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S₁.det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪z, S₁⁻¹.toEuclideanLin z⟫ / 2)
        = C * ((2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S₂.det ^ (-(1 : ℝ) / 2) *
            Real.exp (-⟪z, S₁⁻¹.toEuclideanLin z⟫ / 2)) := by rw [← hdet_eq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hcoef) hC.le
  have hmeas : multivariateGaussian 0 S₁ ≤ ENNReal.ofReal C • multivariateGaussian 0 S₂ := by
    rw [Measure.le_iff]; intro s hs
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS₁,
      TauCeti.Probability.multivariateGaussian_eq_withDensity hS₂, smul_apply, smul_eq_mul,
      withDensity_apply _ hs, withDensity_apply _ hs,
      ← lintegral_const_mul _ (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S₂)]
    exact lintegral_mono hpdf
  refine ⟨hC, hpdf, hmeas, fun {g} hg_nonneg hg_int ↦
    ⟨hg_int.of_measure_le_smul ENNReal.ofReal_ne_top hmeas, ?_⟩⟩
  have h1 := integral_mono_measure hmeas (Filter.Eventually.of_forall hg_nonneg)
    (hg_int.smul_measure ENNReal.ofReal_ne_top)
  rwa [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hC.le] at h1

/-- **Arbitrary-depth realizability of `mmseMismatchedEstimator`**: for every depth `L ≥ 2` and
hidden-layer width profile `w` with `∀ k, 2 * d ≤ w k`, there exist a parameter ball
`paramBall Φ₀ B` and parameter vector `θ₀ ∈ paramBall Φ₀ B` whose ReLU DNN exactly realizes
`mmseMismatchedEstimator \tau \sigma_n^2 R \Omega_\zeta`. -/
theorem exists_paramBall_realizing_mmseMismatched (L : ℕ) (hL : 2 ≤ L)
    (w : Fin (L - 1) → ℕ) (hw : ∀ k, 2 * d ≤ w k) (τ σnSq : ℝ)
    (R Ωζ : Matrix (Fin d) (Fin d) ℝ) :
    ∃ (Φ₀ : ANN) (hin : Φ₀.inDim = d) (hout : Φ₀.outDim = d) (B : ℝ)
      (θ₀ : Fin Φ₀.chain.paramCount → ℝ),
      0 ≤ B ∧ Φ₀.length = L ∧ (∀ k : Fin (L - 1), Φ₀.dimAt (k.val + 1) = w k) ∧
        θ₀ ∈ paramBall Φ₀ B ∧
        ∀ x : EuclideanSpace ℝ (Fin d),
          dnnFun Φ₀ hin hout θ₀ x = mmseMismatchedEstimator τ σnSq R Ωζ x := by
  let Φ₀ : ANN := affineReluNetDeep (lmmseMatrix τ σnSq (R + Ωζ)) 0 L hL w
  have hin : Φ₀.inDim = d := inDim_affineReluNetDeep _ _ L hL w
  have hout : Φ₀.outDim = d := outDim_affineReluNetDeep _ _ L hL w
  obtain ⟨θ₀, hθ₀⟩ := Φ₀.chain.exists_ofParams_eq_of_dims_eq Φ₀.chain rfl
  refine ⟨Φ₀, hin, hout, Real.sqrt (∑ p, θ₀ p ^ 2), θ₀, Real.sqrt_nonneg _,
    length_affineReluNetDeep _ _ L hL w, dimAt_affineReluNetDeep _ _ L hL w, ?_, fun x ↦ ?_⟩
  · rw [mem_paramBall_iff, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  · have hreal : dnnFun Φ₀ hin hout θ₀ x = Φ₀.realizeEuclidVec relu hin hout x := by
      apply PiLp.ext; intro i
      simp only [dnnFun_def, ANN.realizeEuclidVec_apply, ANN.realizeAt_apply, ANN.realize_mk, hθ₀]
      rfl
    rw [hreal, realizeEuclidVec_affineReluNetDeep _ _ L hL w hw x, add_zero,
      mmseMismatchedEstimator_apply]

private lemma mseLoss_abs_sub_le {Ω_s : Type*} [MeasurableSpace Ω_s] {P : Measure Ω_s}
    {x h : Ω_s → EuclideanSpace ℝ (Fin d)} (hh : MemLp h 2 P)
    {f g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : MemLp (fun ω ↦ f (x ω)) 2 P) (hg : MemLp (fun ω ↦ g (x ω)) 2 P) :
    let Δ : ℝ := ∫ ω, ‖f (x ω) - g (x ω)‖ ^ 2 ∂P
    let M₀ : ℝ := mseLoss P x h g
    |mseLoss P x h f - M₀| ≤ Δ + 2 * Real.sqrt (Δ * M₀) := by
  dsimp only; let u := fun ω ↦ f (x ω) - g (x ω); let v := fun ω ↦ g (x ω) - h ω
  have hu : MemLp u 2 P := hf.sub hg; have hv : MemLp v 2 P := hg.sub hh
  have hint_u : Integrable (fun ω ↦ ‖u ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hint_v : Integrable (fun ω ↦ ‖v ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have hint_f : Integrable (fun ω ↦ ‖f (x ω) - h ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (hf.sub hh).aestronglyMeasurable).mp (hf.sub hh)
  have hint_uv : Integrable (fun ω ↦ ⟪u ω, v ω⟫) P :=
    Integrable.mono' (hint_u.add hint_v) (continuous_inner.comp_aestronglyMeasurable
      (hu.aestronglyMeasurable.prodMk hv.aestronglyMeasurable)) (Filter.Eventually.of_forall
      fun ω ↦ by
        have := abs_real_inner_le_norm (u ω) (v ω)
        rw [Real.norm_eq_abs, Pi.add_apply]; nlinarith [sq_nonneg (‖u ω‖ - ‖v ω‖)])
  set Δ : ℝ := ∫ ω, ‖u ω‖ ^ 2 ∂P; set M₀ : ℝ := mseLoss P x h g
  have hΔ : 0 ≤ Δ := integral_nonneg fun _ ↦ sq_nonneg _
  have hM₀ : 0 ≤ M₀ := mseLoss_nonneg P x h g
  rcases eq_or_lt_of_le hΔ with hΔ0 | hΔ_pos
  · have hzero := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_u).mp hΔ0.symm
    have heq : mseLoss P x h f = M₀ := by
      rw [mseLoss_def, show M₀ = mseLoss P x h g from rfl, mseLoss_def]
      refine integral_congr_ae ?_; filter_upwards [hzero] with ω hω
      rw [sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))]
    rw [heq, sub_self, abs_zero]; positivity
  · rcases eq_or_lt_of_le hM₀ with hM0 | hM₀_pos
    · have hzero := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_v).mp
        (by simpa only [M₀, mseLoss_def] using hM0.symm)
      have heq : mseLoss P x h f = Δ := by
        rw [mseLoss_def]; refine integral_congr_ae ?_; filter_upwards [hzero] with ω hω
        simp [u, sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))]
      rw [heq, ← hM0, sub_zero, abs_of_nonneg hΔ, mul_zero, Real.sqrt_zero, mul_zero, add_zero]
    · let t : ℝ := Real.sqrt (M₀ / Δ)
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hM₀_pos hΔ_pos)
      have hsub_eq : mseLoss P x h f - M₀ = ∫ ω, (‖u ω‖ ^ 2 + 2 * ⟪u ω, v ω⟫) ∂P := by
        rw [mseLoss_def, show M₀ = mseLoss P x h g from rfl, mseLoss_def,
          ← integral_sub hint_f hint_v]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        dsimp only; rw [show f (x ω) - h ω = u ω + v ω by simp [u, v], norm_add_sq_real]; ring
      have hbound : ∀ ω, |‖u ω‖ ^ 2 + 2 * ⟪u ω, v ω⟫| ≤
          (1 + t) * ‖u ω‖ ^ 2 + t⁻¹ * ‖v ω‖ ^ 2 := fun ω ↦ by
        have h1 : |‖u ω‖ ^ 2 + 2 * ⟪u ω, v ω⟫| ≤ ‖u ω‖ ^ 2 + 2 * |⟪u ω, v ω⟫| :=
          (abs_add_le _ _).trans_eq
            (by rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_pos two_pos])
        have h2 := abs_real_inner_le_norm (u ω) (v ω)
        have hmul := mul_le_mul_of_nonneg_left (show 2 * t * (‖u ω‖ * ‖v ω‖) ≤
          t ^ 2 * ‖u ω‖ ^ 2 + ‖v ω‖ ^ 2 by nlinarith [sq_nonneg (t * ‖u ω‖ - ‖v ω‖)])
          (inv_nonneg.mpr ht_pos.le)
        rw [show t⁻¹ * (2 * t * (‖u ω‖ * ‖v ω‖)) = 2 * (‖u ω‖ * ‖v ω‖) by field_simp [ht_pos.ne'],
          show t⁻¹ * (t ^ 2 * ‖u ω‖ ^ 2 + ‖v ω‖ ^ 2) = t * ‖u ω‖ ^ 2 + t⁻¹ * ‖v ω‖ ^ 2 by
          field_simp [ht_pos.ne']] at hmul
        linarith
      have hint_rhs : Integrable (fun ω ↦ (1 + t) * ‖u ω‖ ^ 2 + t⁻¹ * ‖v ω‖ ^ 2) P :=
        (hint_u.const_mul (1 + t)).add (hint_v.const_mul t⁻¹)
      have hint_abs : |mseLoss P x h f - M₀| ≤ (1 + t) * Δ + t⁻¹ * M₀ := by
        rw [hsub_eq, ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ((integral_mono
          (hint_u.add (hint_uv.const_mul 2)).norm hint_rhs fun ω ↦ by
            rw [Real.norm_eq_abs]; exact hbound ω).trans_eq ?_)
        rw [integral_add (hint_u.const_mul (1 + t)) (hint_v.const_mul t⁻¹),
          integral_const_mul, integral_const_mul]; rfl
      refine hint_abs.trans_eq ?_
      dsimp only [t]; rw [Real.sqrt_div hM₀_pos.le Δ, Real.sqrt_mul hΔ_pos.le M₀, inv_div]
      have hsΔ := (Real.sqrt_pos.mpr hΔ_pos).ne'; have hsM := (Real.sqrt_pos.mpr hM₀_pos).ne'
      have h1 : Δ / Real.sqrt Δ = Real.sqrt Δ := by
        rw [div_eq_iff hsΔ]; exact (Real.mul_self_sqrt hΔ_pos.le).symm
      have h2 : M₀ / Real.sqrt M₀ = Real.sqrt M₀ := by
        rw [div_eq_iff hsM]; exact (Real.mul_self_sqrt hM₀_pos.le).symm
      calc (1 + Real.sqrt M₀ / Real.sqrt Δ) * Δ + Real.sqrt Δ / Real.sqrt M₀ * M₀
          = Δ + Real.sqrt M₀ * (Δ / Real.sqrt Δ) + Real.sqrt Δ * (M₀ / Real.sqrt M₀) := by ring
        _ = Δ + 2 * (Real.sqrt Δ * Real.sqrt M₀) := by rw [h1, h2]; ring

private lemma denseSeq_abs_le_iSup_of_continuousOn {k : ℕ} {K : Set (Fin k → ℝ)}
    (s : ℕ → ↥K) (hs : DenseRange s) {g : (Fin k → ℝ) → ℝ} (hg : ContinuousOn g K)
    {M : ℝ≥0∞} (hM : M = ⨆ n : ℕ, ENNReal.ofReal |g (s n).1|) (hM_top : M ≠ ⊤)
    {θ : Fin k → ℝ} (hθ : θ ∈ K) :
    |g θ| ≤ M.toReal := by
  rw [← ENNReal.ofReal_le_iff_le_toReal hM_top, hM]
  have huniv : Set.univ ⊆
      {q : ↥K | ENNReal.ofReal |g q.1| ≤ ⨆ n : ℕ, ENNReal.ofReal |g (s n).1|} := by
    rw [← hs.closure_range]
    refine (isClosed_le (ENNReal.continuous_ofReal.comp hg.abs.domRestrict)
      continuous_const).closure_subset_iff.mpr ?_
    rintro _ ⟨n, rfl⟩; exact le_iSup (fun n ↦ ENNReal.ofReal |g (s n).1|) n
  exact huniv (Set.mem_univ ⟨θ, hθ⟩)

private lemma exists_emp_unif_err_bound {Ω_tr Ω_s : Type*} [MeasurableSpace Ω_tr]
    [MeasurableSpace Ω_s] {P_tr : Measure Ω_tr} [IsProbabilityMeasure P_tr] {μ : Measure Ω_s}
    (Φ₀ : ANN) (hin : Φ₀.inDim = d) (hout : Φ₀.outDim = d) (B : ℝ)
    {x_er h_er : Ω_tr → EuclideanSpace ℝ (Fin d)} (hx_er_m : Measurable x_er)
    (hh_er_m : Measurable h_er) (hx_er_mem : MemLp x_er 2 P_tr) (hh_er_mem : MemLp h_er 2 P_tr)
    {X H : ℕ → Ω_s → EuclideanSpace ℝ (Fin d)}
    (hXH_meas : ∀ m, Measurable (fun ω ↦ (X m ω, H m ω)))
    (hXH_law : ∀ m, μ.map (fun ω ↦ (X m ω, H m ω)) = P_tr.map (fun ω ↦ (x_er ω, h_er ω)))
    (hXH_ind : Pairwise fun i j ↦ (fun ω ↦ (X i ω, H i ω)) ⟂ᵢ[μ] (fun ω ↦ (X j ω, H j ω))) :
    ∃ B_err : ℕ → Ω_s → ℝ,
      (∀ N, Measurable (B_err N)) ∧ (∀ N ω, 0 ≤ B_err N ω) ∧
      (∀ N ω, ∀ θ ∈ paramBall Φ₀ B,
        |empiricalLoss (fun m : Fin N ↦ (X m.val ω, H m.val ω)) (dnnFun Φ₀ hin hout θ) -
          mseLoss P_tr x_er h_er (dnnFun Φ₀ hin hout θ)| ≤ B_err N ω) ∧
      (∀ᵐ ω ∂μ, Filter.Tendsto (fun N ↦ B_err N ω) Filter.atTop (nhds 0)) := by
  have : Nonempty ↥(paramBall Φ₀ B) := ⟨⟨0, zero_mem_paramBall Φ₀ B⟩⟩
  obtain ⟨s, hs_dense⟩ := TopologicalSpace.exists_dense_seq ↥(paramBall Φ₀ B)
  let emp : ℕ → Ω_s → (Fin Φ₀.chain.paramCount → ℝ) → ℝ := fun N ω θ ↦
    empiricalLoss (fun m : Fin N ↦ (X m.val ω, H m.val ω)) (dnnFun Φ₀ hin hout θ)
  let L_tr : (Fin Φ₀.chain.paramCount → ℝ) → ℝ :=
    fun θ ↦ mseLoss P_tr x_er h_er (dnnFun Φ₀ hin hout θ)
  let e : ℕ → Ω_s → ℝ≥0∞ := fun N ω ↦ ⨆ n : ℕ, ENNReal.ofReal |emp N ω (s n).1 - L_tr (s n).1|
  let B_err : ℕ → Ω_s → ℝ := fun N ω ↦ (e N ω).toReal
  have he_meas : ∀ N, Measurable (e N) := fun N ↦ Measurable.iSup fun n ↦
    Measurable.ennreal_ofReal (continuous_abs.measurable.comp <| by
      refine (Measurable.sub ?_ measurable_const)
      simp only [emp, empiricalLoss_def]
      exact (Finset.measurable_sum _ fun m _ ↦ (((measurable_dnnFun Φ₀ hin hout (s n).1).comp
        (measurable_fst.comp (hXH_meas m.val))).sub
        (measurable_snd.comp (hXH_meas m.val))).norm.pow_const 2).const_mul _)
  have hL_tr_cont :=
    continuousOn_mseLoss_paramBall Φ₀ hin hout B hx_er_m hh_er_m hx_er_mem hh_er_mem
  have he_ne_top : ∀ N ω, e N ω ≠ ⊤ := fun N ω ↦ by
    obtain ⟨K, hK⟩ := (isCompact_paramBall Φ₀ B).bddAbove_image
      (((continuous_empiricalLoss Φ₀ hin hout _).continuousOn.sub hL_tr_cont).abs)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le fun n ↦
      ENNReal.ofReal_le_ofReal (hK (Set.mem_image_of_mem _ (s n).2)))
  have hB_unif : ∀ N ω, ∀ θ ∈ paramBall Φ₀ B, |emp N ω θ - L_tr θ| ≤ B_err N ω :=
    fun N ω θ hθ ↦ denseSeq_abs_le_iSup_of_continuousOn s hs_dense
      ((continuous_empiricalLoss Φ₀ hin hout _).continuousOn.sub hL_tr_cont) rfl
      (he_ne_top N ω) hθ
  have hulln := ae_tendstoUniformlyOn_empiricalLoss_paramBall Φ₀ hin hout B hx_er_m hh_er_m
    hx_er_mem hh_er_mem hXH_meas hXH_law hXH_ind
  have hB_ae : ∀ᵐ ω ∂μ, Filter.Tendsto (fun N ↦ B_err N ω) Filter.atTop (nhds 0) := by
    filter_upwards [hulln] with ω hω
    rw [Metric.tendstoUniformlyOn_iff] at hω; rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hω (ε / 2) (half_pos hε))
    refine ⟨N₀, fun N hN ↦ ?_⟩; have he_le : e N ω ≤ ENNReal.ofReal (ε / 2) :=
      iSup_le fun n ↦ ENNReal.ofReal_le_ofReal <| by
        have hdist := hN₀ N hN (s n).1 (s n).2
        rw [dist_comm, Real.dist_eq] at hdist; exact hdist.le
    have hB_le := ENNReal.toReal_le_of_le_ofReal (half_pos hε).le he_le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]; linarith
  exact ⟨B_err, fun N ↦ (he_meas N).ennreal_toReal, fun _ _ ↦ ENNReal.toReal_nonneg, hB_unif,
    hB_ae⟩

/-- **Case I deployment risk convergence** (`inference.tex:611–623, 650`): under Case I Gaussian
training shift `\mathbf{h}_{\mathrm{er}} = \mathbf{h} + \boldsymbol{\zeta}`,
`\mathbf{x}_{\mathrm{er}} = \tau \mathbf{h}_{\mathrm{er}} + \mathbf{n}`, any sequence of
parameter-ball empirical risk minimizers `θZ N ω ∈ paramBall Φ₀ B` on i.i.d. training samples
`(X_m, H_m)` achieves deployment MSE converging almost surely and in measure to
`mseLoss P_dep x_dep h_dep (mmseMismatchedEstimator \tau \sigma_n^2 R \Omega_\zeta)`, without
requiring measurability of `θZ N`. -/
theorem caseI_deployment_risk_convergence {Ω_dep Ω_tr Ω_s : Type*}
    [MeasurableSpace Ω_dep] [MeasurableSpace Ω_tr] [MeasurableSpace Ω_s]
    {P_dep : Measure Ω_dep} [IsProbabilityMeasure P_dep]
    {P_tr : Measure Ω_tr} [IsProbabilityMeasure P_tr]
    {μ : Measure Ω_s} [IsProbabilityMeasure μ]
    {τ σnSq : ℝ} (hτ : τ ^ 2 = 1) (hσ : 0 < σnSq)
    {R Ωζ : Matrix (Fin d) (Fin d) ℝ} (hR : R.PosSemidef) (hΩζ : Ωζ.PosSemidef)
    {h_dep n_dep : Ω_dep → EuclideanSpace ℝ (Fin d)}
    (hh_dep_m : Measurable h_dep) (hn_dep_m : Measurable n_dep)
    (hh_dep_law : HasLaw h_dep (multivariateGaussian 0 R) P_dep)
    (hn_dep_law :
      HasLaw n_dep (multivariateGaussian 0 (σnSq • (1 : Matrix (Fin d) (Fin d) ℝ))) P_dep)
    (hind_dep : IndepFun h_dep n_dep P_dep)
    {h_tr ζ n_tr : Ω_tr → EuclideanSpace ℝ (Fin d)}
    (hh_tr_m : Measurable h_tr) (hζ_m : Measurable ζ) (hn_tr_m : Measurable n_tr)
    (hh_tr_law : HasLaw h_tr (multivariateGaussian 0 R) P_tr)
    (hζ_law : HasLaw ζ (multivariateGaussian 0 Ωζ) P_tr)
    (hn_tr_law :
      HasLaw n_tr (multivariateGaussian 0 (σnSq • (1 : Matrix (Fin d) (Fin d) ℝ))) P_tr)
    (hind_hζ : IndepFun h_tr ζ P_tr) (hind_hζn : IndepFun (fun ω ↦ h_tr ω + ζ ω) n_tr P_tr)
    (Φ₀ : ANN) (hin : Φ₀.inDim = d) (hout : Φ₀.outDim = d) (B : ℝ)
    (hrealize : ∃ θ₀ ∈ paramBall Φ₀ B, ∀ z : EuclideanSpace ℝ (Fin d),
      dnnFun Φ₀ hin hout θ₀ z = mmseMismatchedEstimator τ σnSq R Ωζ z)
    {X H : ℕ → Ω_s → EuclideanSpace ℝ (Fin d)}
    (hXH_meas : ∀ m, Measurable (fun ω ↦ (X m ω, H m ω)))
    (hXH_law : ∀ m, μ.map (fun ω ↦ (X m ω, H m ω)) =
      P_tr.map (fun ω ↦ (τ • (h_tr ω + ζ ω) + n_tr ω, h_tr ω + ζ ω)))
    (hXH_ind :
      Pairwise fun i j ↦ (fun ω ↦ (X i ω, H i ω)) ⟂ᵢ[μ] (fun ω ↦ (X j ω, H j ω)))
    (θZ : ℕ → Ω_s → Fin Φ₀.chain.paramCount → ℝ)
    (hθZ_mem : ∀ N ω, θZ N ω ∈ paramBall Φ₀ B)
    (hθZ_min : ∀ N ω, IsMinOn
      (fun θ ↦ empiricalLoss (fun m : Fin N ↦ (X m.val ω, H m.val ω)) (dnnFun Φ₀ hin hout θ))
      (paramBall Φ₀ B) (θZ N ω)) :
    let x_dep : Ω_dep → EuclideanSpace ℝ (Fin d) := fun ω ↦ τ • h_dep ω + n_dep ω
    let f_mm := mmseMismatchedEstimator τ σnSq R Ωζ
    (∀ᵐ ω ∂μ, Filter.Tendsto
      (fun N ↦ mseLoss P_dep x_dep h_dep (dnnFun Φ₀ hin hout (θZ N ω)))
      Filter.atTop (nhds (mseLoss P_dep x_dep h_dep f_mm))) ∧
    TendstoInMeasure μ
      (fun N ω ↦ mseLoss P_dep x_dep h_dep (dnnFun Φ₀ hin hout (θZ N ω)))
      Filter.atTop (fun _ ↦ mseLoss P_dep x_dep h_dep f_mm) := by
  dsimp only; let x_dep := fun ω ↦ τ • h_dep ω + n_dep ω
  let h_er := fun ω ↦ h_tr ω + ζ ω; let x_er := fun ω ↦ τ • h_er ω + n_tr ω
  let f_mm := mmseMismatchedEstimator τ σnSq R Ωζ
  let Sx := R + σnSq • (1 : Matrix (Fin d) (Fin d) ℝ)
  let Ser := R + Ωζ + σnSq • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hS_le : Sx ≤ Ser := by
    rw [Matrix.le_iff]
    simpa only [Sx, Ser, add_assoc, add_sub_add_left_eq_sub, add_sub_cancel_right] using hΩζ
  obtain ⟨hC, _, _, hdom⟩ :=
    multivariateGaussian_density_ratio_le_of_posDef_le (posDef_cov_add_noise hR hσ) hS_le
  let C : ℝ := Real.sqrt (Ser.det / Sx.det)
  have hx_dep_law := hasLaw_smul_add_of_indepFun_multivariateGaussian_zero hτ hσ hR hh_dep_law
    hn_dep_law hind_dep
  have hh_er_law :=
    hasLaw_add_of_indepFun_multivariateGaussian_zero hR hΩζ hh_tr_law hζ_law hind_hζ
  have hx_er_law := hasLaw_smul_add_of_indepFun_multivariateGaussian_zero hτ hσ (hR.add hΩζ)
    hh_er_law hn_tr_law hind_hζn
  have hx_dep_m : Measurable x_dep := (hh_dep_m.const_smul τ).add hn_dep_m
  have hh_er_m : Measurable h_er := hh_tr_m.add hζ_m
  have hx_er_m : Measurable x_er := (hh_er_m.const_smul τ).add hn_tr_m
  have hx_dep_mem := memLp_two_of_hasLaw_gaussian hx_dep_law
  have hh_er_mem := memLp_two_of_hasLaw_gaussian hh_er_law
  have hx_er_mem := memLp_two_of_hasLaw_gaussian hx_er_law
  have hmem_fmm_dep : MemLp (fun ω ↦ f_mm (x_dep ω)) 2 P_dep := by
    simpa only [f_mm, mmseMismatchedEstimator_apply] using
      memLp_linear_comp hx_dep_mem (lmmseMatrix τ σnSq (R + Ωζ))
  have hmem_fmm_er : MemLp (fun ω ↦ f_mm (x_er ω)) 2 P_tr := by
    simpa only [f_mm, mmseMismatchedEstimator_apply] using
      memLp_linear_comp hx_er_mem (lmmseMatrix τ σnSq (R + Ωζ))
  have htr_ce := (caseI_training_mmse_eq_mmseMismatchedEstimator hτ hσ hR hΩζ hh_tr_law hζ_law
    hn_tr_law hind_hζ hind_hζn hh_tr_m hζ_m hn_tr_m).1
  have hΔ_bound : ∀ θ ∈ paramBall Φ₀ B,
      ∫ ω, ‖dnnFun Φ₀ hin hout θ (x_dep ω) - f_mm (x_dep ω)‖ ^ 2 ∂P_dep ≤
        C * (mseLoss P_tr x_er h_er (dnnFun Φ₀ hin hout θ) - mseLoss P_tr x_er h_er f_mm) :=
    fun θ hθ ↦ by
      let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ‖dnnFun Φ₀ hin hout θ z - f_mm z‖ ^ 2
      have hg_m : Measurable g := ((measurable_dnnFun Φ₀ hin hout θ).sub
        (measurable_mmseMismatchedEstimator τ σnSq R Ωζ)).norm.pow_const 2
      have hmem_tr := memLp_dnnFun_of_mem_paramBall Φ₀ hin hout hx_er_m hx_er_mem hθ
      have hg_int_er : Integrable g (multivariateGaussian 0 Ser) := by
        rw [← hx_er_law.map_eq, integrable_map_measure hg_m.aestronglyMeasurable
          hx_er_m.aemeasurable]
        exact (memLp_two_iff_integrable_sq_norm (hmem_tr.sub hmem_fmm_er).aestronglyMeasurable).mp
          (hmem_tr.sub hmem_fmm_er)
      have horth := orthogonal_principle_of_ae_eq_condExp hx_er_m hh_er_mem htr_ce
        (measurable_dnnFun Φ₀ hin hout θ) hmem_tr
      rw [← integral_map hx_dep_m.aemeasurable hg_m.aestronglyMeasurable, hx_dep_law.map_eq]
      rw [show mseLoss P_tr x_er h_er (dnnFun Φ₀ hin hout θ) - mseLoss P_tr x_er h_er f_mm =
          ∫ z, g z ∂(multivariateGaussian 0 Ser) by
        rw [← hx_er_law.map_eq, integral_map hx_er_m.aemeasurable hg_m.aestronglyMeasurable]
        linarith]
      exact (hdom (fun _ ↦ sq_nonneg _) hg_int_er).2
  obtain ⟨B_err, hB_meas, hB_nonneg, hB_unif, hB_ae⟩ := exists_emp_unif_err_bound Φ₀ hin hout B
    hx_er_m hh_er_m hx_er_mem hh_er_mem hXH_meas hXH_law hXH_ind
  obtain ⟨θ₀, hθ₀_mem, hθ₀_eq⟩ := hrealize
  let M₀ : ℝ := mseLoss P_dep x_dep h_dep f_mm
  let U : ℕ → Ω_s → ℝ := fun N ω ↦ C * (2 * B_err N ω) + 2 * Real.sqrt (C * (2 * B_err N ω) * M₀)
  have hM₀ : 0 ≤ M₀ := mseLoss_nonneg P_dep x_dep h_dep f_mm
  have hU_nonneg : ∀ N ω, 0 ≤ U N ω := fun N ω ↦ by
    dsimp only [U]; have := hB_nonneg N ω; positivity
  have hU_meas : ∀ N, Measurable (U N) := fun N ↦ (by fun_prop : Continuous fun z : ℝ ↦
    C * (2 * z) + 2 * Real.sqrt (C * (2 * z) * M₀)).measurable.comp (hB_meas N)
  have hU_ae : ∀ᵐ ω ∂μ, Filter.Tendsto (fun N ↦ U N ω) Filter.atTop (nhds 0) := by
    have hcont : ContinuousAt (fun z : ℝ ↦ C * (2 * z) + 2 * Real.sqrt (C * (2 * z) * M₀)) 0 := by
      fun_prop
    filter_upwards [hB_ae] with ω hω
    simpa only [U, Function.comp_def, mul_zero, zero_mul, Real.sqrt_zero, add_zero] using
      hcont.tendsto.comp hω
  have hθZ_bound : ∀ N ω,
      |mseLoss P_dep x_dep h_dep (dnnFun Φ₀ hin hout (θZ N ω)) - M₀| ≤ U N ω := fun N ω ↦ by
    have hmin := (hθZ_min N ω) hθ₀_mem
    have hb1 := abs_le.mp (hB_unif N ω (θZ N ω) (hθZ_mem N ω))
    have hb2 := abs_le.mp (hB_unif N ω θ₀ hθ₀_mem)
    have hL₀ : mseLoss P_tr x_er h_er (dnnFun Φ₀ hin hout θ₀) = mseLoss P_tr x_er h_er f_mm := by
      simp only [mseLoss_def, hθ₀_eq, f_mm]
    have htr_ex : mseLoss P_tr x_er h_er (dnnFun Φ₀ hin hout (θZ N ω)) -
        mseLoss P_tr x_er h_er f_mm ≤ 2 * B_err N ω := by
      simp only [Set.mem_ofPred_eq] at hmin; rw [← hL₀]; linarith
    have hΔ_le := (hΔ_bound (θZ N ω) (hθZ_mem N ω)).trans (mul_le_mul_of_nonneg_left htr_ex hC.le)
    have hsub := mseLoss_abs_sub_le (memLp_two_of_hasLaw_gaussian hh_dep_law)
      (memLp_dnnFun_of_mem_paramBall Φ₀ hin hout hx_dep_m hx_dep_mem (hθZ_mem N ω)) hmem_fmm_dep
    have hsqrt_le := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hΔ_le hM₀)
    dsimp only [U, M₀]; linarith
  refine ⟨?_, ?_⟩
  · filter_upwards [hU_ae] with ω hω
    rw [Metric.tendsto_atTop] at hω ⊢; intro ε hε
    obtain ⟨N₀, hN₀⟩ := hω ε hε; refine ⟨N₀, fun N hN ↦ ?_⟩
    have hdist := hN₀ N hN; rw [Real.dist_eq, sub_zero, abs_of_nonneg (hU_nonneg N ω)] at hdist
    rw [Real.dist_eq]; exact lt_of_le_of_lt (hθZ_bound N ω) hdist
  · have hUm := (tendstoInMeasure_iff_dist).mp
      (tendstoInMeasure_of_tendsto_ae (fun N ↦ (hU_meas N).aestronglyMeasurable) hU_ae)
    rw [tendstoInMeasure_iff_dist]; intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hUm ε hε)
      (fun _ ↦ _root_.zero_le) (fun N ↦ measure_mono fun ω hω ↦ ?_)
    rw [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
    rw [sub_zero, abs_of_nonneg (hU_nonneg N ω)]; exact hω.trans (hθZ_bound N ω)

end CaseIMismatchedDL

section CaseIIMismatchedDL

variable {d : ℕ}

private noncomputable def caseII_head (W : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (R₀ : ℝ) : AffineLayer d (2 * d + 1) where
  weight := Matrix.of fun j c ↦ if hj : j.val < d then W ⟨j.val, hj⟩ c else
    if _hj2 : j.val < 2 * d then -W ⟨j.val - d, by omega⟩ c else if c.val = 0 then 1 else 0
  bias := fun j ↦ if hj : j.val < d then b ⟨j.val, hj⟩ else
    if _hj2 : j.val < 2 * d then -b ⟨j.val - d, by omega⟩ else -(R₀ + 1)

private noncomputable def caseII_tail (c : ℝ) : AffineLayer (2 * d + 1) d where
  weight := Matrix.of fun i k ↦ if k.val = i.val then 1 else
    if k.val = d + i.val then -1 else if k.val = 2 * d ∧ i.val = 0 then c else 0
  bias := 0

private noncomputable def caseII_chain (W : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (R₀ c : ℝ) : ANNChain d d :=
  ANNChain.cons (caseII_head W b R₀) (ANNChain.single (caseII_tail c))

private noncomputable def caseII_net (W : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (R₀ c : ℝ) : ANN :=
  ANN.mk d d (caseII_chain W b R₀ c)

private lemma eval_caseII_tail (hd : 0 < d) (c : ℝ) (u : Fin (2 * d + 1) → ℝ) (i : Fin d) :
    (caseII_tail c).eval u i =
      u ⟨i.val, by omega⟩ - u ⟨d + i.val, by omega⟩ +
        (if i = ⟨0, hd⟩ then c * u ⟨2 * d, by omega⟩ else 0) := by
  have hk_split : ∀ k : Fin (2 * d + 1), (caseII_tail c).weight i k * u k =
      (if k = ⟨i.val, by omega⟩ then u k else 0) + (if k = ⟨d + i.val, by omega⟩ then -u k else 0)
        + (if k = ⟨2 * d, by omega⟩ then (if i = ⟨0, hd⟩ then c * u k else 0) else 0) := by
    intro k; simp only [caseII_tail, Matrix.of_apply]
    split_ifs <;> simp only [Fin.ext_iff] at * <;> first | omega | ring
  simp only [AffineLayer.eval_apply, caseII_tail, Pi.zero_apply, add_zero, Matrix.mulVec,
    dotProduct]
  change (∑ k : Fin (2 * d + 1), (caseII_tail c).weight i k * u k) = _
  simp_rw [hk_split, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]; ring

private lemma eval_caseII_head_tailCoord (hd : 0 < d) (W : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (R₀ : ℝ) (z : Fin d → ℝ) :
    (caseII_head W b R₀).eval z ⟨2 * d, by omega⟩ = z ⟨0, hd⟩ - (R₀ + 1) := by
  simp only [AffineLayer.eval_apply, caseII_head, Matrix.mulVec, dotProduct, Matrix.of_apply,
    show ¬ 2 * d < d by omega, show ¬ 2 * d < 2 * d by omega, ↓reduceDIte]
  have h1 : ∀ col : Fin d, (if col.val = 0 then (1 : ℝ) else 0) * z col =
      if col = ⟨0, hd⟩ then z col else 0 := fun col ↦ by
    split_ifs <;> simp only [Fin.ext_iff] at * <;> first | omega | ring
  simp_rw [h1, Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]; ring

private lemma realizeEuclidVec_caseII_net (hd : 0 < d) (W : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (R₀ c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (caseII_net W b R₀ c).realizeEuclidVec relu (d := d) rfl rfl x =
      (W.toEuclideanLin x + b) +
        (c * relu (x ⟨0, hd⟩ - (R₀ + 1))) • PiLp.single 2 ⟨0, hd⟩ (1 : ℝ) := by
  refine PiLp.ext fun (i : Fin d) ↦ ?_
  let u : Fin (2 * d + 1) → ℝ := multidimAct relu ((caseII_head W b R₀).eval x.ofLp)
  have hup : u ⟨i.val, by omega⟩ = relu ((W.toEuclideanLin x + b) i) := by
    simp only [u, multidimAct_apply, AffineLayer.eval_apply, caseII_head, Matrix.mulVec,
      dotProduct, Matrix.of_apply, i.isLt, ↓reduceDIte, Fin.eta, PiLp.add_apply,
      Matrix.toLpLin_apply]
  have hun : u ⟨d + i.val, by omega⟩ = relu (-((W.toEuclideanLin x + b) i)) := by
    simp only [u, multidimAct_apply, AffineLayer.eval_apply, caseII_head, Matrix.mulVec,
      dotProduct, Matrix.of_apply, show ¬ d + i.val < d by omega, ↓reduceDIte,
      show d + i.val < 2 * d by omega, Nat.add_sub_cancel_left, Fin.eta, PiLp.add_apply,
      Matrix.toLpLin_apply]
    have hneg : ∑ col : Fin d, -W i col * x.ofLp col = -∑ col : Fin d, W i col * x.ofLp col := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun col _ ↦ by ring
    rw [hneg, neg_add]
  have hux : u ⟨2 * d, by omega⟩ = relu (x ⟨0, hd⟩ - (R₀ + 1)) := by
    simpa only [u, multidimAct_apply] using
      congrArg relu (eval_caseII_head_tailCoord hd W b R₀ x.ofLp)
  change (caseII_tail c).eval u i = _
  rw [eval_caseII_tail hd c u i, hup, hun, hux, relu_sub_relu_neg]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  by_cases h0 : i = ⟨0, hd⟩ <;> simp [h0]

private lemma exists_params_caseII_net (hd : 0 < d) (W : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (R₀ c : ℝ) :
    ∃ θ : Fin (caseII_net W b R₀ 0).chain.paramCount → ℝ,
      ∀ (hin : (caseII_net W b R₀ 0).inDim = d)
        (hout : (caseII_net W b R₀ 0).outDim = d) (x : EuclideanSpace ℝ (Fin d)),
        dnnFun (caseII_net W b R₀ 0) hin hout θ x =
          (W.toEuclideanLin x + b) +
            (c * relu (x ⟨0, hd⟩ - (R₀ + 1))) • PiLp.single 2 ⟨0, hd⟩ (1 : ℝ) := by
  have hex : ∃ θ : Fin (caseII_net W b R₀ 0).chain.paramCount → ℝ,
      (caseII_chain W b R₀ 0).ofParams θ = caseII_chain W b R₀ c :=
    (caseII_chain W b R₀ 0).exists_ofParams_eq_of_dims_eq (caseII_chain W b R₀ c) rfl
  obtain ⟨θ, hθ⟩ := hex
  refine ⟨θ, fun hin hout x ↦ ?_⟩
  refine Eq.trans ?_ (realizeEuclidVec_caseII_net hd W b R₀ c x)
  apply PiLp.ext; intro i
  have h1 : (dnnFun (caseII_net W b R₀ 0) hin hout θ x).ofLp i =
      ((caseII_chain W b R₀ 0).ofParams θ).realize relu x.ofLp i := rfl
  have h2 : ((caseII_net W b R₀ c).realizeEuclidVec relu (d := d) rfl rfl x).ofLp i =
      (caseII_chain W b R₀ c).realize relu x.ofLp i := rfl
  have h3 : ((caseII_chain W b R₀ 0).ofParams θ).realize relu x.ofLp i =
      (caseII_chain W b R₀ c).realize relu x.ofLp i :=
    congrFun (congrArg (fun ch : ANNChain d d ↦ ch.realize relu x.ofLp) hθ) i
  exact h1.trans (h3.trans h2.symm)

private lemma caseII_net_preAct_tailCoord (hd : 0 < d) (W : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (R₀ : ℝ) (hin : (caseII_net W b R₀ 0).inDim = d)
    (z : EuclideanSpace ℝ (Fin d)) :
    preAct (caseII_net W b R₀ 0).chain 0 (castVec hin z.ofLp)
        ⟨2 * d, by change 2 * d < 2 * d + 1; omega⟩ =
      z ⟨0, hd⟩ - (R₀ + 1) := by
  have hcast : castVec hin z.ofLp = z.ofLp := by ext j; rw [castVec_apply]; rfl
  rw [hcast]; exact eval_caseII_head_tailCoord hd W b R₀ z.ofLp

/-- **Case II empty-region empirical invariance & unbounded deployment MSE**
(`inference.tex:591, 645`): given any finite training sample `Z` bounded in `closedBall 0 R₀`, any
base affine estimator `x ↦ W x + b`, and any nondegenerate Gaussian deployment input law
`x ~ \mathcal{N}(0, S_x)` (`S_x > 0`), for every `M : ℝ` there is a depth-2 ReLU architecture `Φ`
with two parameter vectors `θ₀` (realizing `W x + b`) and `θ` that agree on `closedBall 0 R₀`
(yielding identical `empiricalLoss Z`) and leave a nonempty active region `pat ∈ activePatterns`
lying in `{z | R₀ + 1 ≤ z 0}` with zero training samples in both `euclidLinearRegion` and
`euclidDisjointRegion`, while `M ≤ mseLoss P x h (dnnFun Φ hin hout θ)`. -/
theorem caseII_empty_region_invariance_unbounded_mse {Ω_s : Type*} [MeasurableSpace Ω_s]
    {P : Measure Ω_s} [IsProbabilityMeasure P] {d N : ℕ} (hd : 0 < d) (R₀ : ℝ)
    (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (hZ : ∀ m : Fin N, ‖(Z m).1‖ ≤ R₀)
    (W : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d))
    {x h : Ω_s → EuclideanSpace ℝ (Fin d)} (hx_m : Measurable x) (hh_mem : MemLp h 2 P)
    {Sx : Matrix (Fin d) (Fin d) ℝ} (hSx : Sx.PosDef)
    (hx_law : HasLaw x (multivariateGaussian 0 Sx) P) (M : ℝ) :
    ∃ (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = d)
      (θ₀ θ : Fin Φ.chain.paramCount → ℝ) (pat : Pattern Φ.chain),
      Φ.length = 2 ∧ Φ.dimAt 1 = 2 * d + 1 ∧
      (∀ z : EuclideanSpace ℝ (Fin d), dnnFun Φ hin hout θ₀ z = W.toEuclideanLin z + b) ∧
      (∀ z : EuclideanSpace ℝ (Fin d), z ⟨0, hd⟩ ≤ R₀ + 1 →
        dnnFun Φ hin hout θ z = W.toEuclideanLin z + b) ∧
      (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀,
        dnnFun Φ hin hout θ z = W.toEuclideanLin z + b) ∧
      empiricalLoss Z (dnnFun Φ hin hout θ) = empiricalLoss Z (dnnFun Φ hin hout θ₀) ∧
      (euclidLinearRegion Φ hin pat).Nonempty ∧
      pat ∈ activePatterns Φ.chain ∧
      (∀ m : Fin N, (Z m).1 ∉ euclidLinearRegion Φ hin pat) ∧
      (∀ m : Fin N, (Z m).1 ∉ euclidDisjointRegion Φ hin pat) ∧
      (∀ z ∈ euclidLinearRegion Φ hin pat, R₀ + 1 ≤ z ⟨0, hd⟩) ∧
      M ≤ mseLoss P x h (dnnFun Φ hin hout θ) := by
  let i₀ : Fin d := ⟨0, hd⟩
  let E : Set (EuclideanSpace ℝ (Fin d)) := {z | R₀ + 2 < z i₀}
  have hE_open : IsOpen E :=
    isOpen_lt continuous_const ((continuous_apply i₀).comp (PiLp.continuous_ofLp 2 _))
  let z_e : EuclideanSpace ℝ (Fin d) := (R₀ + 3) • PiLp.single 2 i₀ (1 : ℝ)
  have hE_ne : E.Nonempty := ⟨z_e, by
    change R₀ + 2 < z_e i₀
    simp only [z_e, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte, mul_one]
    linarith⟩
  have hE_gauss_pos : 0 < (multivariateGaussian 0 Sx) E := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hSx 0]
    have hac := withDensity_absolutelyContinuous' (μ := volume)
      (TauCeti.Probability.measurable_multivariateGaussianPDF 0 Sx).aemeasurable
      (Filter.Eventually.of_forall fun z ↦
        (TauCeti.Probability.multivariateGaussianPDF_pos hSx.det_pos 0 z).ne')
    exact pos_iff_ne_zero.mpr fun h0 ↦ (hE_open.measure_pos volume hE_ne).ne' (hac h0)
  let p : ℝ := (multivariateGaussian 0 Sx).real E
  have hp_pos : 0 < p := ENNReal.toReal_pos hE_gauss_pos.ne' (measure_ne_top _ E)
  let f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z ↦ W.toEuclideanLin z + b
  let J₀ : ℝ := mseLoss P x h f₀
  let c : ℝ := Real.sqrt (2 * (max M 0 + J₀) / p)
  have hc_nonneg : 0 ≤ c := Real.sqrt_nonneg _
  have hc_sq : c ^ 2 * p = 2 * (max M 0 + J₀) := by
    have hnum : 0 ≤ 2 * (max M 0 + J₀) :=
      mul_nonneg zero_le_two (add_nonneg (le_max_right M 0) (mseLoss_nonneg P x h f₀))
    rw [Real.sq_sqrt (div_nonneg hnum hp_pos.le), div_mul_cancel₀ _ hp_pos.ne']
  let Φ : ANN := caseII_net W b R₀ 0
  have hin : Φ.inDim = d := rfl; have hout : Φ.outDim = d := rfl
  obtain ⟨θ₀, hθ₀_all⟩ := exists_params_caseII_net hd W b R₀ 0
  obtain ⟨θ, hθ_all⟩ := exists_params_caseII_net hd W b R₀ c
  have hθ₀_eq : ∀ z, dnnFun Φ hin hout θ₀ z = f₀ z := fun z ↦ by
    rw [hθ₀_all hin hout z, zero_mul, zero_smul, add_zero]
  have hθ_eq : ∀ z, dnnFun Φ hin hout θ z =
      f₀ z + (c * relu (z i₀ - (R₀ + 1))) • PiLp.single 2 i₀ (1 : ℝ) := hθ_all hin hout
  have hθ_le : ∀ z, z i₀ ≤ R₀ + 1 → dnnFun Φ hin hout θ z = f₀ z := fun z hz ↦ by
    rw [hθ_eq, relu_eq_zero_of_nonpos (sub_nonpos.mpr hz), mul_zero, zero_smul, add_zero]
  have hθ_ball : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀,
      dnnFun Φ hin hout θ z = f₀ z := fun z hz ↦ hθ_le z <| by
    have hle : z i₀ ≤ ‖z‖ := le_trans (le_abs_self _) (by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i₀)
    linarith [mem_closedBall_zero_iff.mp hz]
  have hemp_eq : empiricalLoss Z (dnnFun Φ hin hout θ) =
      empiricalLoss Z (dnnFun Φ hin hout θ₀) := by
    rw [empiricalLoss_def, empiricalLoss_def]; congr 1
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [hθ₀_eq, hθ_ball (Z m).1 (mem_closedBall_zero_iff.mpr (hZ m))]
  let z_test : EuclideanSpace ℝ (Fin d) := (R₀ + 2) • PiLp.single 2 i₀ (1 : ℝ)
  have hz_union : z_test ∈ ⋃ p ∈ activePatterns Φ.chain, euclidLinearRegion Φ hin p := by
    rw [iUnion_activePatterns_euclidLinearRegion Φ hin]; exact Set.mem_univ z_test
  simp only [Set.mem_iUnion, exists_prop] at hz_union
  obtain ⟨pat, hpat_active, hz_test_mem⟩ := hz_union
  let k₀ : Fin Φ.chain.hiddenLength := ⟨0, by change 0 < 1; omega⟩
  let j₀ : Fin (Φ.chain.dimAt (k₀.val + 1)) := ⟨2 * d, by change 2 * d < 2 * d + 1; omega⟩
  have hpat_true : pat k₀ j₀ = true := by
    have hpre : preAct Φ.chain k₀.val (castVec hin z_test.ofLp) j₀ = 1 := by
      rw [caseII_net_preAct_tailCoord hd W b R₀ hin z_test,
        show z_test i₀ = R₀ + 2 by simp [z_test, i₀]]; ring
    have hmem := (mem_linearRegion_iff Φ.chain pat _).mp
      ((mem_euclidLinearRegion_iff Φ hin pat z_test).mp hz_test_mem) k₀ j₀
    cases hpat : pat k₀ j₀
    · simp only [hpat, Bool.false_eq_true, ↓reduceIte, hpre] at hmem; linarith
    · rfl
  have hreg_ge : ∀ z ∈ euclidLinearRegion Φ hin pat, R₀ + 1 ≤ z i₀ := fun z hz ↦ by
    have hmem := (mem_linearRegion_iff Φ.chain pat _).mp
      ((mem_euclidLinearRegion_iff Φ hin pat z).mp hz) k₀ j₀
    simp only [hpat_true, ↓reduceIte] at hmem; dsimp only [Φ, k₀, j₀] at hmem
    rw [caseII_net_preAct_tailCoord hd W b R₀ hin z] at hmem; linarith
  have hm_notin : ∀ m : Fin N, (Z m).1 ∉ euclidLinearRegion Φ hin pat := fun m hm ↦ by
    have hle : (Z m).1 i₀ ≤ R₀ := le_trans (le_abs_self _) (by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (Z m).1 i₀).trans (hZ m))
    linarith [hreg_ge (Z m).1 hm]
  have hm_notin_disj : ∀ m : Fin N, (Z m).1 ∉ euclidDisjointRegion Φ hin pat :=
    fun m hm ↦ hm_notin m (euclidDisjointRegion_subset_euclidLinearRegion Φ hin pat hm)
  have hx_mem : MemLp x 2 P := memLp_two_of_hasLaw_gaussian hx_law
  have hmem_f0 : MemLp (fun ω ↦ f₀ (x ω)) 2 P :=
    (memLp_linear_comp hx_mem W).add (memLp_const b)
  have hmem_fc : MemLp (fun ω ↦ dnnFun Φ hin hout θ (x ω)) 2 P :=
    memLp_dnnFun_of_mem_paramBall Φ hin hout hx_m hx_mem (B := Real.sqrt (∑ p, θ p ^ 2))
      (by rw [mem_paramBall_iff, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)])
  let δ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ (c * relu (z i₀ - (R₀ + 1))) • PiLp.single 2 i₀ (1 : ℝ)
  have hδ_meas : Measurable δ := ((continuous_const.mul (continuous_relu.comp
    (((continuous_apply i₀).comp (PiLp.continuous_ofLp 2 _)).sub continuous_const))).smul
    continuous_const).measurable
  have hsq_int : ∀ {u : Ω_s → EuclideanSpace ℝ (Fin d)}, MemLp u 2 P →
      Integrable (fun ω ↦ ‖u ω‖ ^ 2) P := fun hu ↦
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hint_δ : Integrable (fun ω ↦ ‖δ (x ω)‖ ^ 2) P := hsq_int <| by
    have hfn : (fun ω ↦ δ (x ω)) = fun ω ↦ dnnFun Φ hin hout θ (x ω) - f₀ (x ω) := by
      ext ω i; simp [δ, hθ_eq]
    rw [hfn]; exact hmem_fc.sub hmem_f0
  have hint_fc : Integrable (fun ω ↦ ‖dnnFun Φ hin hout θ (x ω) - h ω‖ ^ 2) P :=
    hsq_int (hmem_fc.sub hh_mem)
  have hint_f0 : Integrable (fun ω ↦ ‖f₀ (x ω) - h ω‖ ^ 2) P := hsq_int (hmem_f0.sub hh_mem)
  have hint_rhs : Integrable
      (fun ω ↦ 2 * ‖dnnFun Φ hin hout θ (x ω) - h ω‖ ^ 2 + 2 * ‖f₀ (x ω) - h ω‖ ^ 2) P :=
    (hint_fc.const_mul 2).add (hint_f0.const_mul 2)
  have hint_le : ∫ ω, ‖δ (x ω)‖ ^ 2 ∂P ≤ 2 * mseLoss P x h (dnnFun Φ hin hout θ) + 2 * J₀ := by
    refine (integral_mono hint_δ hint_rhs fun ω ↦ ?_).trans_eq ?_
    · have htri : ‖δ (x ω)‖ ≤ ‖dnnFun Φ hin hout θ (x ω) - h ω‖ + ‖f₀ (x ω) - h ω‖ := by
        rw [show δ (x ω) = (dnnFun Φ hin hout θ (x ω) - h ω) - (f₀ (x ω) - h ω) by
          simp [δ, hθ_eq]]; exact norm_sub_le _ _
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖dnnFun Φ hin hout θ (x ω) - h ω‖ - ‖f₀ (x ω) - h ω‖)]
    · rw [integral_add (hint_fc.const_mul 2) (hint_f0.const_mul 2),
        integral_const_mul, integral_const_mul, mseLoss_def]; rfl
  have htail_lb : c ^ 2 * p ≤ ∫ ω, ‖δ (x ω)‖ ^ 2 ∂P := by
    have hint_δ_gauss : Integrable (fun z ↦ ‖δ z‖ ^ 2) (multivariateGaussian 0 Sx) := by
      rw [← hx_law.map_eq, integrable_map_measure (hδ_meas.norm.pow_const 2).aestronglyMeasurable
        hx_m.aemeasurable]; exact hint_δ
    have hset : c ^ 2 * p ≤ ∫ z in E, ‖δ z‖ ^ 2 ∂(multivariateGaussian 0 Sx) := by
      rw [← show ∫ _ in E, c ^ 2 ∂(multivariateGaussian 0 Sx) = c ^ 2 * p by
        rw [setIntegral_const, smul_eq_mul, mul_comm]]
      refine setIntegral_mono_on (integrable_const _) hint_δ_gauss.restrict hE_open.measurableSet
        fun z hz ↦ ?_
      have hz_ge : 1 ≤ relu (z i₀ - (R₀ + 1)) := by
        have hgt : R₀ + 2 < z i₀ := hz; rw [relu_eq_self_of_nonneg (by linarith)]; linarith
      rw [show ‖δ z‖ = c * relu (z i₀ - (R₀ + 1)) by
        simp only [δ, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg hc_nonneg (relu_nonneg _))]]
      exact pow_le_pow_left₀ hc_nonneg (le_mul_of_one_le_right hc_nonneg hz_ge) 2
    rw [← integral_map hx_m.aemeasurable (hδ_meas.norm.pow_const 2).aestronglyMeasurable,
      hx_law.map_eq]
    exact hset.trans (setIntegral_le_integral hint_δ_gauss (Filter.Eventually.of_forall fun _ ↦
      sq_nonneg _))
  refine ⟨Φ, hin, hout, θ₀, θ, pat, rfl, rfl, hθ₀_eq, hθ_le, hθ_ball, hemp_eq,
    ⟨z_test, hz_test_mem⟩, hpat_active, hm_notin, hm_notin_disj, hreg_ge, ?_⟩
  linarith [le_max_left M 0, hc_sq, htail_lb, hint_le]

/-- **Positivity of Gaussian tail probabilities** (`inference.tex:591, 645`): every nondegenerate
centered real Gaussian (`0 < v`) assigns strictly positive probability to `\{y \mid R < |y|\}`. -/
theorem gaussian_caseII_tail_prob_pos {v : ℝ≥0} (hv : 0 < v) (R : ℝ) :
    0 < (gaussianReal 0 v) {y : ℝ | R < |y|} := by
  have hopen : IsOpen {y : ℝ | R < |y|} := isOpen_lt continuous_const continuous_abs
  have hne : ({y : ℝ | R < |y|} : Set ℝ).Nonempty := ⟨|R| + 1, by
    simp only [Set.mem_ofPred_eq, abs_of_nonneg (by positivity : 0 ≤ |R| + 1)]
    linarith [le_abs_self R]⟩
  exact pos_iff_ne_zero.mpr fun h0 ↦
    (hopen.measure_pos volume hne).ne' ((gaussianReal_absolutelyContinuous' 0 hv.ne') h0)

/-- **Strict Case II vs. Case I tail domination** (`inference.tex:645`): when
`v_{\mathrm{er}} < v` and `0 < R`, the Case II narrower-training tail probability
`(gaussianReal 0 v_er) {y | R < |y|}` is strictly smaller than the deployment tail probability
`(gaussianReal 0 v) {y | R < |y|}`, so deployment samples fall into empty outer regions strictly
more often under Case II than Case I. -/
theorem gaussian_caseII_tail_gt_caseI {v_er v : ℝ≥0} (hver : v_er < v) {R : ℝ} (hR : 0 < R) :
    (gaussianReal 0 v_er) {y : ℝ | R < |y|} < (gaussianReal 0 v) {y : ℝ | R < |y|} := by
  let T : Set ℝ := {y : ℝ | R < |y|}
  have hT_open : IsOpen T := isOpen_lt continuous_const continuous_abs
  rcases eq_zero_or_pos v_er with rfl | hv_pos
  · rw [gaussianReal_zero_var, Measure.dirac_apply' _ hT_open.measurableSet,
      Set.indicator_of_notMem (by simp [T, hR.le])]
    exact gaussian_caseII_tail_prob_pos hver R
  · have hv : 0 < v := hv_pos.trans hver
    let s : ℝ := Real.sqrt (v_er : ℝ) / Real.sqrt (v : ℝ)
    have hs_pos : 0 < s := div_pos (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hv_pos))
      (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hv))
    have hs_lt : s < 1 := (div_lt_one (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hv))).mpr
      (Real.sqrt_lt_sqrt (NNReal.coe_nonneg _) (NNReal.coe_lt_coe.mpr hver))
    have hvar : NNReal.mk (s ^ 2) (sq_nonneg s) * v = v_er := by
      ext; simp only [NNReal.coe_mul, NNReal.coe_mk, s, div_pow,
        Real.sq_sqrt (NNReal.coe_nonneg _)]; field_simp [(NNReal.coe_pos.mpr hv).ne']
    have hmap : gaussianReal 0 v_er = (gaussianReal 0 v).map (s * ·) := by
      rw [gaussianReal_map_const_mul, mul_zero, hvar]
    let A : Set ℝ := (s * ·) ⁻¹' T
    have hA_sub : A ⊆ T := fun y hy ↦ by
      simp only [A, Set.mem_preimage, Set.mem_ofPred_eq, T, abs_mul, abs_of_pos hs_pos] at hy ⊢
      nlinarith [abs_nonneg y]
    have hIoo_sub : Set.Ioo R (R / s) ⊆ T \ A := fun y hy ↦ by
      have hy_pos : 0 < y := hR.trans hy.1
      refine ⟨by simpa [T, abs_of_pos hy_pos] using hy.1, ?_⟩
      simp only [A, Set.mem_preimage, Set.mem_ofPred_eq, T, abs_mul, abs_of_pos hs_pos,
        abs_of_pos hy_pos, not_lt]
      exact (lt_div_iff₀' hs_pos).mp hy.2 |>.le
    have hR_lt : R < R / s := (lt_div_iff₀ hs_pos).mpr (by nlinarith)
    have hIoo_pos : 0 < (gaussianReal 0 v) (Set.Ioo R (R / s)) := pos_iff_ne_zero.mpr fun h0 ↦
      (isOpen_Ioo.measure_pos volume ⟨(R + R / s) / 2, by linarith, by linarith⟩).ne'
        ((gaussianReal_absolutelyContinuous' 0 hv.ne') h0)
    have hA_meas : MeasurableSet A :=
      hT_open.measurableSet.preimage (continuous_const_mul s).measurable
    have hTA_pos : 0 < (gaussianReal 0 v) (T \ A) := hIoo_pos.trans_le (measure_mono hIoo_sub)
    have hadd : (gaussianReal 0 v) T = (gaussianReal 0 v) A + (gaussianReal 0 v) (T \ A) := by
      rw [← measure_union disjoint_sdiff_self_right (hT_open.measurableSet.diff hA_meas),
        Set.union_sdiff_cancel hA_sub]
    rw [hmap, Measure.map_apply (continuous_const_mul s).measurable hT_open.measurableSet, hadd]
    exact ENNReal.lt_add_right (measure_ne_top _ A) hTA_pos.ne'

end CaseIIMismatchedDL

end Papers.arxiv_1911_01918
