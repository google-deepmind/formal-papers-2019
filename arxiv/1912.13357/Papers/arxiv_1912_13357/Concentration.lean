module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Bahamou, Donald Goldfarb, "A Dynamic
   Sampling Adaptive-SGD Method for Machine Learning", arXiv:1912.13357 (v2),
   https://arxiv.org/abs/1912.13357. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1912_13357.Defs
public import PaperLib.Probability.Concentration.VectorBernstein
public import PaperLib.Probability.Concentration.MatrixBernstein.Classic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import PaperLib.Optimization.SelfConcordant.MatrixBounds

/-!
# Concentration Inequalities for Sub-Sampled Hessians, Gradients, and Batch Tests

Formalizes the probabilistic concentration bounds and Markov tail estimates from Achraf Bahamou
and Donald Goldfarb, *A Dynamic Sampling Adaptive-SGD Method for Machine Learning*
(`arXiv:1912.13357v2`):

1. **Hessian sub-sampling concentration** (`hessian_subsampling_concentration`): under uniform
   positive-semidefinite bounds `0 ≼ H_j ≼ M I` on independent sub-sampled Hessians and
   `m I ≼ H_true ≼ M I` on their common expectation, classic two-sided Matrix Bernstein yields
   `‖(1 / B) ∑ j, H_j - H_true‖ ≤ ε m` with probability at least `1 - p` once
   `B ≥ 16 κ² log(2 n / p) / ε²`.
2. **Gradient sub-sampling concentration** (`gradient_subsampling_concentration`): under
   uniform Euclidean norm bounds `‖g_j‖ ≤ G` on independent sub-sampled gradients with nonzero
   common expectation `g_true`, Pinelis–Gross Hilbert-space vector Bernstein yields
   `‖g_true - (1 / B) ∑ j, g_j‖ ≤ ν ‖(1 / B) ∑ j, g_j‖` with probability at least `1 - δ`
   once `B ≥ 4 (G / (ν' ‖g_true‖))² (1 + √(8 log(1 / δ)))²` for `ν' = ν / (1 + ν)`.
3. **Markov tail bounds for adaptive batch-size tests** (`markov_acuteAngle_prob`,
   `markov_hessianCurvature_prob`): high-probability curvature and acute-angle guarantees implied
   by the exact acute-angle expectation test and the exact Hessian sub-sampling expectation test.

## Main declarations

* `Papers.arxiv_1912_13357.hessian_subsampling_concentration`.
* `Papers.arxiv_1912_13357.gradient_subsampling_concentration`.
* `Papers.arxiv_1912_13357.markov_acuteAngle_prob`.
* `Papers.arxiv_1912_13357.markov_hessianCurvature_prob`.

## Source correspondence

Read against `main.tex` (`arXiv:1912.13357v2`):

* Section 4.3, Lemma 2 and Equation `(5)` (`main.tex:370-381`, citing Roosta-Khorasani and
  Mahoney 2019, Lemma 2): `hessian_subsampling_concentration`.
* Section 4.3, Lemma 3 (`main.tex:383-390`, citing Roosta-Khorasani and Mahoney 2019, Lemma 3,
  stated in deterministic-gradient form): `gradient_subsampling_concentration`.
* Appendix I, Lemma 4 and Equation `(17)` (`main.tex:835-842`): `markov_acuteAngle_prob`.
* Appendix I, Lemma 4 (`main.tex:853-856`): `markov_hessianCurvature_prob`.

## Formalization notes

See `README.md` (`## Formalization Notes`) regarding Lemma 3.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_1912_13357

/-! ### 1. Markov tail bounds for exact gradient and Hessian batch tests -/

section MarkovBatchTests

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma aemeasurable_finset_sum {E : Type*} [AddCommMonoid E] [MeasurableSpace E]
    [MeasurableAdd₂ E] {B : ℕ} {μ : Measure Ω} {f : Fin B → Ω → E}
    (hf : ∀ j, AEMeasurable (f j) μ) :
    AEMeasurable (fun ω ↦ ∑ j : Fin B, f j ω) μ := by
  induction (Finset.univ : Finset (Fin B)) using Finset.induction_on with
  | empty => simp [aemeasurable_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a).add ih

private lemma one_sub_le_measureReal_of_compl_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Set Ω} (hS : NullMeasurableSet S μ) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hcompl : μ.real Sᶜ ≤ p) :
    1 - p ≤ μ.real S := by
  have hcompl_enn : μ Sᶜ ≤ ENNReal.ofReal p := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hcompl
  have h_one_le : (1 : ℝ≥0∞) ≤ μ S + ENNReal.ofReal p := by
    calc
      (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
      _ = μ S + μ Sᶜ := (measure_add_measure_compl₀ hS).symm
      _ ≤ μ S + ENNReal.ofReal p := add_le_add_right hcompl_enn _
  have h_toReal := ENNReal.toReal_mono (measure_ne_top μ S) (tsub_le_iff_right.mpr h_one_le)
  rwa [ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr hp₁) ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_ofReal hp₀] at h_toReal

private lemma markov_nonneg_prob {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX_nonneg : ∀ ω, 0 ≤ X ω) (hX_int : Integrable X μ)
    {a p : ℝ} (ha : 0 < a) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (h_expect : ∫ ω, X ω ∂μ ≤ p * a) :
    1 - p ≤ μ.real {ω | X ω ≤ a} := by
  have hS_meas : NullMeasurableSet {ω | X ω ≤ a} μ :=
    hX_int.aemeasurable.nullMeasurable measurableSet_Iic
  have h_ge_le : μ {ω | a ≤ X ω} ≤ ENNReal.ofReal p := by
    have hmul : ENNReal.ofReal a * μ {ω | a ≤ X ω} ≤ ENNReal.ofReal p * ENNReal.ofReal a := by
      calc
        ENNReal.ofReal a * μ {ω | a ≤ X ω}
            ≤ ENNReal.ofReal a * μ {ω | ENNReal.ofReal a ≤ ENNReal.ofReal (X ω)} :=
              mul_le_mul_of_nonneg_left
                (measure_mono fun _ hω ↦ ENNReal.ofReal_le_ofReal hω) zero_le
        _ ≤ ∫⁻ ω, ENNReal.ofReal (X ω) ∂μ :=
              mul_meas_ge_le_lintegral₀ hX_int.aemeasurable.ennreal_ofReal (ENNReal.ofReal a)
        _ = ENNReal.ofReal (∫ ω, X ω ∂μ) :=
              (ofReal_integral_eq_lintegral_ofReal hX_int (Eventually.of_forall hX_nonneg)).symm
        _ ≤ ENNReal.ofReal (p * a) := ENNReal.ofReal_le_ofReal h_expect
        _ = ENNReal.ofReal p * ENNReal.ofReal a := ENNReal.ofReal_mul hp₀.le
    rw [mul_comm (ENNReal.ofReal p)] at hmul
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr ha).ne'
      ENNReal.ofReal_ne_top).mp hmul
  have h_compl_real : μ.real {ω | X ω ≤ a}ᶜ ≤ p := by
    have h_enn : μ {ω | X ω ≤ a}ᶜ ≤ ENNReal.ofReal p :=
      (measure_mono fun _ hω ↦ by
        simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hω ⊢; exact hω.le).trans h_ge_le
    simpa [Measure.real, ENNReal.toReal_ofReal hp₀.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h_enn
  exact one_sub_le_measureReal_of_compl_le hS_meas hp₀.le hp₁ h_compl_real

/-- Markov's inequality applied to the exact acute-angle test: if
`𝔼[‖g_k / ‖g_k‖ - ((g_kᵀ g) / (‖g_k‖ ‖g‖²)) g‖²] ≤ p ν²`, then
`‖g_k / ‖g_k‖ - ((g_kᵀ g) / (‖g_k‖ ‖g‖²)) g‖² ≤ ν²` holds with probability at least `1 - p`. -/
theorem markov_acuteAngle_prob {ι : Type*} [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g_k : Ω → EuclideanSpace ℝ ι} {g : EuclideanSpace ℝ ι} {p ν : ℝ}
    (hint : Integrable (fun ω ↦ acuteAngleResidualSq (g_k ω) g) μ)
    (hν : 0 < ν) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (htest : exactAcuteAngleTest μ g_k g p ν) :
    1 - p ≤ μ.real {ω | acuteAngleResidualSq (g_k ω) g ≤ ν ^ 2} := by
  rw [exactAcuteAngleTest_def] at htest
  exact markov_nonneg_prob (fun ω ↦ acuteAngleResidualSq_nonneg (g_k ω) g) hint
    (sq_pos_of_pos hν) hp₀ hp₁ htest

/-- Markov's inequality applied to the exact Hessian sub-sampling test: if
`𝔼[(δ̂² - δ²)²] ≤ p ε² δ⁴`, then `(δ̂² - δ²)² ≤ ε² δ⁴` holds with probability at least
`1 - p`. -/
theorem markov_hessianCurvature_prob
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {δ_hat : Ω → ℝ} {δ p ε : ℝ}
    (hint : Integrable (fun ω ↦ (δ_hat ω ^ 2 - δ ^ 2) ^ 2) μ)
    (hε : 0 < ε) (hδ : 0 < δ) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (htest : exactHessianSubsamplingTest μ δ_hat δ p ε) :
    1 - p ≤ μ.real {ω | (δ_hat ω ^ 2 - δ ^ 2) ^ 2 ≤ ε ^ 2 * δ ^ 4} := by
  rw [exactHessianSubsamplingTest_def] at htest
  have ha : 0 < ε ^ 2 * δ ^ 4 := mul_pos (sq_pos_of_pos hε) (pow_pos hδ 4)
  exact markov_nonneg_prob (fun _ ↦ sq_nonneg _) hint ha hp₀ hp₁ (by linarith)

end MarkovBatchTests

/-! ### 2. Hessian sub-sampling matrix concentration (Lemma 2) -/

section HessianHelpers

private lemma isSymm_of_smul_one_le {ι : Type*} [DecidableEq ι]
    {A : Matrix ι ι ℝ} {c : ℝ}
    (hA : c • (1 : Matrix ι ι ℝ) ≤ A) : A.IsSymm := by
  have hsub : (A - c • (1 : Matrix ι ι ℝ)).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (Matrix.le_iff.mp hA).isHermitian
  simpa only [sub_add_cancel] using hsub.add (Matrix.isSymm_one.smul c)

private lemma norm_le_of_loewner_bounds {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} {M : ℝ}
    (hA : A.IsSymm) (hlow : -(M • (1 : Matrix ι ι ℝ)) ≤ A)
    (hhigh : A ≤ M • (1 : Matrix ι ι ℝ)) :
    ‖A‖ ≤ M := by
  rw [hA.norm_le_iff_lambdaMax_le M, hA.lambdaMax_le_iff_le_smul_one M,
    hA.neg.lambdaMax_le_iff_le_smul_one M]
  exact ⟨hhigh, neg_le.mp hlow⟩

private lemma norm_sub_le_of_psd_le_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A B : Matrix ι ι ℝ} {M : ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm)
    (hA₀ : (0 : Matrix ι ι ℝ) ≤ A) (hAM : A ≤ M • (1 : Matrix ι ι ℝ))
    (hB₀ : (0 : Matrix ι ι ℝ) ≤ B) (hBM : B ≤ M • (1 : Matrix ι ι ℝ)) :
    ‖A - B‖ ≤ M := by
  refine norm_le_of_loewner_bounds (hA.sub hB) ?_ ?_
  · have h2 : -B ≤ A - B := by
      simpa only [zero_sub, ← sub_eq_add_neg] using add_le_add_left hA₀ (-B)
    exact (neg_le_neg hBM).trans h2
  · exact ((sub_le_sub_left hB₀ A).trans_eq (sub_zero A)).trans hAM

private lemma norm_sum_integral_sq_le {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {B : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Fin B → Ω → Matrix ι ι ℝ} (hZ_meas : ∀ j, AEMeasurable (Z j) μ)
    {r : ℝ} (hZ_bdd : ∀ j, ∀ᵐ ω ∂μ, ‖Z j ω‖ ≤ r) :
    ‖∑ j : Fin B, ∫ ω, (Z j ω) ^ 2 ∂μ‖ ≤ (B : ℝ) * r ^ 2 := by
  have h_each (j : Fin B) : ‖∫ ω, (Z j ω) ^ 2 ∂μ‖ ≤ r ^ 2 := by
    have hsq_bdd : ∀ᵐ ω ∂μ, ‖(Z j ω) ^ 2‖ ≤ r ^ 2 := by
      filter_upwards [hZ_bdd j] with ω hω
      exact (norm_pow_le' _ (by decide : 0 < 2)).trans (pow_le_pow_left₀ (norm_nonneg _) hω 2)
    have hsq_int : Integrable (fun ω ↦ (Z j ω) ^ 2) μ :=
      Integrable.of_bound ((hZ_meas j).pow_const 2).aestronglyMeasurable (r ^ 2) hsq_bdd
    calc
      ‖∫ ω, (Z j ω) ^ 2 ∂μ‖ ≤ ∫ ω, ‖(Z j ω) ^ 2‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Ω, r ^ 2 ∂μ := integral_mono_ae hsq_int.norm (integrable_const (r ^ 2)) hsq_bdd
      _ = r ^ 2 := by simp [measureReal_def]
  calc
    ‖∑ j : Fin B, ∫ ω, (Z j ω) ^ 2 ∂μ‖
        ≤ ∑ j : Fin B, ‖∫ ω, (Z j ω) ^ 2 ∂μ‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin B, r ^ 2 := Finset.sum_le_sum fun j _ ↦ h_each j
    _ = (B : ℝ) * r ^ 2 := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma matrix_bernstein_tail_le_of_sample_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    {m M ε p v_norm : ℝ} {B : ℕ} (hB : 0 < B)
    (hm : 0 < m) (hmM : m ≤ M) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hp₀ : 0 < p) (hp₁ : p < 1)
    (hv_nonneg : 0 ≤ v_norm) (hv_le : v_norm ≤ M ^ 2 / (B : ℝ))
    (hB_size : 16 * conditionNumber m M ^ 2 * Real.log (2 * (Fintype.card ι : ℝ) / p) / ε ^ 2 ≤
      (B : ℝ)) :
    2 * (Fintype.card ι : ℝ) *
      Real.exp (-((ε * m) ^ 2 / 2) / (v_norm + (M / (B : ℝ)) * (ε * m) / 3)) ≤ p := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hM_pos : 0 < M := lt_of_lt_of_le hm hmM
  have hκ_pos : 0 < conditionNumber m M := conditionNumber_pos hm hM_pos
  have hcard_ge : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hlog_pos : 0 < Real.log (2 * (Fintype.card ι : ℝ) / p) :=
    Real.log_pos ((one_lt_div hp₀).mpr (by linarith))
  have hdenom_pos : 0 < v_norm + (M / (B : ℝ)) * (ε * m) / 3 := by positivity
  have hdenom_le : v_norm + (M / (B : ℝ)) * (ε * m) / 3 ≤ 8 * M ^ 2 / (B : ℝ) := by
    have hεm : ε * m ≤ M := by nlinarith
    have h1 : M * (ε * m) ≤ M ^ 2 := by nlinarith
    have h2 : (M / (B : ℝ)) * (ε * m) / 3 ≤ M ^ 2 / (3 * (B : ℝ)) := by
      rw [div_mul_eq_mul_div, div_div, mul_comm (B : ℝ) 3]
      exact div_le_div_of_nonneg_right h1 (by positivity)
    have hsum : M ^ 2 / (B : ℝ) + M ^ 2 / (3 * (B : ℝ)) = (4 / 3) * (M ^ 2 / (B : ℝ)) := by ring
    have h8 : 8 * M ^ 2 / (B : ℝ) = 8 * (M ^ 2 / (B : ℝ)) := by ring
    have hpos_div : 0 ≤ M ^ 2 / (B : ℝ) := by positivity
    linarith
  have hlog_le : Real.log (2 * (Fintype.card ι : ℝ) / p) ≤
      ((ε * m) ^ 2 / 2) / (v_norm + (M / (B : ℝ)) * (ε * m) / 3) := by
    have hB_mul := mul_le_mul_of_nonneg_left hB_size
      (by positivity : 0 ≤ ε ^ 2 / ((16 : ℝ) * conditionNumber m M ^ 2))
    have h_lhs :
        (ε ^ 2 / ((16 : ℝ) * conditionNumber m M ^ 2)) *
          (16 * conditionNumber m M ^ 2 * Real.log (2 * (Fintype.card ι : ℝ) / p) / ε ^ 2) =
          Real.log (2 * (Fintype.card ι : ℝ) / p) := by
      field_simp [hε₀.ne', hκ_pos.ne']
    have h_rhs :
        (ε ^ 2 / ((16 : ℝ) * conditionNumber m M ^ 2)) * (B : ℝ) =
          ((ε * m) ^ 2 / 2) / (8 * M ^ 2 / (B : ℝ)) := by
      rw [conditionNumber_def]; field_simp [hm.ne', hM_pos.ne', hB_pos.ne']; ring
    have h1 : Real.log (2 * (Fintype.card ι : ℝ) / p) ≤
        ((ε * m) ^ 2 / 2) / (8 * M ^ 2 / (B : ℝ)) := by linarith
    exact h1.trans (div_le_div_of_nonneg_left (by positivity) hdenom_pos hdenom_le)
  have hexp_le : Real.exp (-((ε * m) ^ 2 / 2) / (v_norm + (M / (B : ℝ)) * (ε * m) / 3)) ≤
      p / (2 * (Fintype.card ι : ℝ)) := by
    rw [neg_div, ← Real.exp_log (div_pos hp₀ (by positivity))]
    refine Real.exp_le_exp.mpr ?_
    have hinv : Real.log (p / (2 * (Fintype.card ι : ℝ))) =
        -Real.log (2 * (Fintype.card ι : ℝ) / p) := by rw [← Real.log_inv, inv_div]
    linarith
  calc
    2 * (Fintype.card ι : ℝ) *
        Real.exp (-((ε * m) ^ 2 / 2) / (v_norm + (M / (B : ℝ)) * (ε * m) / 3))
        ≤ 2 * (Fintype.card ι : ℝ) * (p / (2 * (Fintype.card ι : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = p := by field_simp [(by positivity : 2 * (Fintype.card ι : ℝ) ≠ 0)]

end HessianHelpers

section HessianConcentration

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace Ω]

/-- **Hessian sub-sampling concentration** (Section 4.3, Lemma 2, Equation `(5)`, citing
Roosta-Khorasani and Mahoney 2019, Lemma 2): for `B > 0` mutually independent symmetric sub-sampled
Hessian matrices `H_sample j` with `0 ≼ H_sample j ≼ M I` a.s. and common expectation `H_true`
satisfying `m I ≼ H_true ≼ M I` (`0 < m ≤ M`), if `B ≥ 16 κ² log(2 n / p) / ε²`, then
`‖(1 / B) ∑ j, H_sample j - H_true‖ ≤ ε m` holds with probability at least `1 - p`. -/
theorem hessian_subsampling_concentration
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℕ} (hB : 0 < B)
    {H_sample : Fin B → Ω → Matrix ι ι ℝ} {H_true : Matrix ι ι ℝ}
    {m M ε p : ℝ}
    (h_indep : iIndepFun H_sample μ)
    (h_meas : ∀ j, AEMeasurable (H_sample j) μ)
    (h_symm : ∀ j, ∀ᵐ ω ∂μ, (H_sample j ω).IsSymm)
    (h_sample_bounds : ∀ j, ∀ᵐ ω ∂μ,
      (0 : Matrix ι ι ℝ) ≤ H_sample j ω ∧ H_sample j ω ≤ M • (1 : Matrix ι ι ℝ))
    (h_mean : ∀ j, ∫ ω, H_sample j ω ∂μ = H_true)
    (hm : 0 < m) (hmM : m ≤ M)
    (h_true_bounds : (m • (1 : Matrix ι ι ℝ)) ≤ H_true ∧ H_true ≤ (M • (1 : Matrix ι ι ℝ)))
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hB_size : 16 * conditionNumber m M ^ 2 * Real.log (2 * (Fintype.card ι : ℝ) / p) / ε ^ 2 ≤
      (B : ℝ)) :
    1 - p ≤ μ.real {ω | ‖(1 / (B : ℝ)) • (∑ j : Fin B, H_sample j ω) - H_true‖ ≤ ε * m} := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hM_pos : 0 < M := lt_of_lt_of_le hm hmM
  have hH_true_symm : H_true.IsSymm := isSymm_of_smul_one_le h_true_bounds.1
  have hH_true_nonneg : (0 : Matrix ι ι ℝ) ≤ H_true :=
    ((Matrix.le_iff.mpr (by simpa only [sub_zero] using Matrix.PosSemidef.one.smul hm.le)) :
      (0 : Matrix ι ι ℝ) ≤ m • (1 : Matrix ι ι ℝ)).trans h_true_bounds.1
  let Z : Fin B → Ω → Matrix ι ι ℝ := fun j ω ↦ (1 / (B : ℝ)) • (H_sample j ω - H_true)
  have hZ_ind : iIndepFun Z μ :=
    h_indep.comp (fun _ A ↦ (1 / (B : ℝ)) • (A - H_true))
      (fun _ ↦ ((continuous_const_smul _).comp (continuous_id.sub continuous_const)).measurable)
  have hZ_meas : ∀ j, AEMeasurable (Z j) μ := fun j ↦
    ((continuous_const_smul (1 / (B : ℝ))).comp
      (continuous_id.sub continuous_const)).measurable.comp_aemeasurable (h_meas j)
  have hZ_symm : ∀ j ∈ (Finset.univ : Finset (Fin B)), ∀ᵐ ω ∂μ, (Z j ω).IsSymm := by
    intro j _; filter_upwards [h_symm j] with ω hω; exact (hω.sub hH_true_symm).smul _
  have hH_sample_int (j : Fin B) : Integrable (H_sample j) μ := by
    refine Integrable.of_bound (h_meas j).aestronglyMeasurable M ?_
    filter_upwards [h_symm j, h_sample_bounds j] with ω hω_s hω_b
    simpa only [sub_zero] using norm_sub_le_of_psd_le_smul_one hω_s Matrix.isSymm_zero hω_b.1 hω_b.2
      le_rfl (by rw [Matrix.le_iff, sub_zero]; exact Matrix.PosSemidef.one.smul hM_pos.le)
  have hZ_mean : ∀ j ∈ (Finset.univ : Finset (Fin B)), ∫ ω, Z j ω ∂μ = 0 := by
    intro j _
    change ∫ ω, (1 / (B : ℝ)) • (H_sample j ω - H_true) ∂μ = 0
    rw [integral_smul, integral_sub (hH_sample_int j) (integrable_const H_true),
      h_mean j, integral_const, probReal_univ, one_smul, sub_self, smul_zero]
  have hZ_bdd : ∀ j ∈ (Finset.univ : Finset (Fin B)), ∀ᵐ ω ∂μ, ‖Z j ω‖ ≤ M / (B : ℝ) := by
    intro j _
    filter_upwards [h_symm j, h_sample_bounds j] with ω hω_s hω_b
    have hdiff := norm_sub_le_of_psd_le_smul_one hω_s hH_true_symm hω_b.1 hω_b.2
      hH_true_nonneg h_true_bounds.2
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hdiff hB_pos.le
  have hbern := Matrix.matrix_bernstein_norm_eq hZ_ind hZ_meas (s := Finset.univ)
    (M := M / (B : ℝ)) (by positivity) hZ_symm hZ_mean hZ_bdd (t := ε * m) (by positivity)
  have hsum_eq (ω : Ω) :
      ∑ j : Fin B, Z j ω = (1 / (B : ℝ)) • (∑ j : Fin B, H_sample j ω) - H_true := by
    calc
      ∑ j : Fin B, (1 / (B : ℝ)) • (H_sample j ω - H_true)
          = (1 / (B : ℝ)) • ((∑ j : Fin B, H_sample j ω) - ∑ _j : Fin B, H_true) := by
            rw [← Finset.smul_sum, Finset.sum_sub_distrib]
      _ = (1 / (B : ℝ)) • (∑ j : Fin B, H_sample j ω) - H_true := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
              smul_sub, smul_smul, one_div_mul_cancel hB_pos.ne', one_smul]
  rw [show {ω | ε * m ≤ ‖∑ j : Fin B, Z j ω‖} =
      {ω | ε * m ≤ ‖(1 / (B : ℝ)) • (∑ j : Fin B, H_sample j ω) - H_true‖} by
    ext ω; simp only [mem_ofPred_eq, hsum_eq ω]] at hbern
  have hV_norm_le : ‖∑ j : Fin B, ∫ ω, (Z j ω) ^ 2 ∂μ‖ ≤ M ^ 2 / (B : ℝ) := by
    have h := norm_sum_integral_sq_le hZ_meas (fun j ↦ hZ_bdd j (Finset.mem_univ j))
    rwa [show (B : ℝ) * (M / (B : ℝ)) ^ 2 = M ^ 2 / (B : ℝ) by field_simp [hB_pos.ne']] at h
  have htail : μ.real {ω | ε * m ≤ ‖(1 / (B : ℝ)) • (∑ j : Fin B, H_sample j ω) - H_true‖} ≤ p :=
    hbern.trans (matrix_bernstein_tail_le_of_sample_bound hB hm hmM hε₀ hε₁ hp₀ hp₁
      (norm_nonneg _) hV_norm_le hB_size)
  set Y : Ω → Matrix ι ι ℝ := fun ω ↦ (1 / (B : ℝ)) • (∑ j : Fin B, H_sample j ω) - H_true
  have hY_meas : AEMeasurable Y μ :=
    ((aemeasurable_finset_sum h_meas).const_smul (1 / (B : ℝ))).sub
      (aemeasurable_const : AEMeasurable (fun _ : Ω ↦ H_true) μ)
  have hS_meas : NullMeasurableSet {ω | ‖Y ω‖ ≤ ε * m} μ :=
    nullMeasurableSet_le hY_meas.norm aemeasurable_const
  exact one_sub_le_measureReal_of_compl_le hS_meas hp₀.le hp₁.le
    ((measureReal_mono fun _ hω ↦ by
      simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hω ⊢; exact hω.le).trans htail)

end HessianConcentration

/-! ### 3. Gradient sub-sampling vector concentration (Lemma 3) -/

section GradientConcentration

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

private lemma unit_ball_average_dev_le_of_sample_size
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℕ} (hB : 0 < B)
    {w : Fin B → Ω → EuclideanSpace ℝ ι} {mw : EuclideanSpace ℝ ι}
    (hw_indep : iIndepFun w μ) (hw_meas : ∀ j, AEMeasurable (w j) μ)
    (hw_mean : ∀ j, ∫ ω, w j ω ∂μ = mw)
    (hw_bound : ∀ j, ∀ᵐ ω ∂μ, ‖w j ω‖ ≤ 1)
    {t δ : ℝ} (ht₀ : 0 < t) (ht₁ : t < 2) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hB_size : 4 / t ^ 2 * (1 + Real.sqrt (8 * Real.log (1 / δ))) ^ 2 ≤ (B : ℝ)) :
    μ.real {ω | t ≤ ‖(B : ℝ)⁻¹ • (∑ j : Fin B, w j ω) - mw‖} ≤ δ := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  let X : Fin B → Ω → EuclideanSpace ℝ ι := fun j ω ↦ w j ω - mw
  have hX_indep : iIndepFun X μ :=
    hw_indep.comp (fun _ x ↦ x - mw) (fun _ ↦ (continuous_id.sub continuous_const).measurable)
  have hX_meas : ∀ j, AEMeasurable (X j) μ := fun j ↦
    (continuous_id.sub continuous_const).measurable.comp_aemeasurable (hw_meas j)
  have hw_int (j : Fin B) : Integrable (w j) μ :=
    Integrable.of_bound (hw_meas j).aestronglyMeasurable 1 (hw_bound j)
  have hX_mean : ∀ j ∈ (Finset.univ : Finset (Fin B)), ∫ ω, X j ω ∂μ = 0 := by
    intro j _
    change ∫ ω, (w j ω - mw) ∂μ = 0
    rw [integral_sub (hw_int j) (integrable_const mw), hw_mean j, integral_const,
      probReal_univ, one_smul, sub_self]
  have hmw_norm : ‖mw‖ ≤ 1 := by
    let j₀ : Fin B := ⟨0, hB⟩
    rw [← hw_mean j₀]
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae (hw_int j₀).norm (integrable_const (1 : ℝ)) (hw_bound j₀)).trans
        (by simp [measureReal_def]))
  have hX_bound : ∀ j ∈ (Finset.univ : Finset (Fin B)), ∀ᵐ ω ∂μ, ‖X j ω‖ ≤ 2 := by
    intro j _; filter_upwards [hw_bound j] with ω hω; linarith [norm_sub_le (w j ω) mw]
  have hX_sq : ∀ j ∈ (Finset.univ : Finset (Fin B)), ∫ ω, ‖X j ω‖ ^ 2 ∂μ ≤ 2 ^ 2 := by
    intro j _
    have hsq_le : ∀ᵐ ω ∂μ, ‖X j ω‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
      filter_upwards [hX_bound j (Finset.mem_univ j)] with ω hω
      nlinarith [norm_nonneg (X j ω)]
    have hsq_bdd : ∀ᵐ ω ∂μ, ‖‖X j ω‖ ^ 2‖ ≤ (2 : ℝ) ^ 2 := by
      filter_upwards [hsq_le] with ω hω; rwa [Real.norm_of_nonneg (sq_nonneg _)]
    have hsq_int : Integrable (fun ω ↦ ‖X j ω‖ ^ 2) μ :=
      Integrable.of_bound ((hX_meas j).norm.pow_const 2).aestronglyMeasurable
        (C := (2 : ℝ) ^ 2) hsq_bdd
    exact (integral_mono_ae hsq_int (integrable_const ((2 : ℝ) ^ 2)) hsq_le).trans
      (by simp [measureReal_def])
  set V : ℝ := (#(Finset.univ : Finset (Fin B)) : ℝ) * (2 : ℝ) ^ 2
  have hV_eq : V = 4 * (B : ℝ) := by simp [V, Finset.card_univ]; ring
  have hV_pos : 0 < V := by rw [hV_eq]; positivity
  set L : ℝ := Real.log (1 / δ)
  have hL_pos : 0 < L := Real.log_pos ((one_lt_div hδ₀).mpr hδ₁)
  set u : ℝ := (B : ℝ) * t - Real.sqrt V
  have hsqrtV_eq : Real.sqrt V = 2 * Real.sqrt (B : ℝ) := by
    rw [hV_eq, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hu_lower : 2 * Real.sqrt (B : ℝ) * Real.sqrt (8 * L) ≤ u := by
    have hmul := mul_le_mul_of_nonneg_left hB_size (sq_pos_of_pos ht₀).le
    rw [show t ^ 2 * (4 / t ^ 2 * (1 + Real.sqrt (8 * L)) ^ 2) =
      (2 * (1 + Real.sqrt (8 * L))) ^ 2 by field_simp [ht₀.ne']; ring] at hmul
    have hsqrt := Real.sqrt_le_sqrt hmul
    rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht₀.le] at hsqrt
    have hmul_sqrtB := mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg (B : ℝ))
    have hBB : Real.sqrt (B : ℝ) * (t * Real.sqrt (B : ℝ)) = (B : ℝ) * t := by
      rw [← mul_assoc, mul_comm (Real.sqrt (B : ℝ)) t, mul_assoc, Real.mul_self_sqrt hB_pos.le]
      ring
    dsimp only [u]; rw [hsqrtV_eq]
    linarith [show Real.sqrt (B : ℝ) * (2 * (1 + Real.sqrt (8 * L))) =
      2 * Real.sqrt (B : ℝ) + 2 * Real.sqrt (B : ℝ) * Real.sqrt (8 * L) by ring]
  have hu₀ : 0 ≤ u := le_trans (by positivity) hu_lower
  have hu₁ : u * 2 ≤ 2 * V := by
    have hBt : (B : ℝ) * t ≤ (B : ℝ) * 2 := mul_le_mul_of_nonneg_left ht₁.le hB_pos.le
    dsimp only [u]; rw [hV_eq]
    linarith [Real.sqrt_nonneg (4 * (B : ℝ))]
  have hpg := PaperLib.ProbabilityTheory.iIndepFun.measureReal_norm_sum_ge_sqrt_add_le
    hX_indep hX_meas (s := Finset.univ) (μ := 2) (σ := 2) (u := u)
    hX_mean hX_bound hX_sq hV_pos hu₀ hu₁
  have hset_eq : {ω | Real.sqrt V + u ≤ ‖∑ j : Fin B, X j ω‖} =
      {ω | t ≤ ‖(B : ℝ)⁻¹ • (∑ j : Fin B, w j ω) - mw‖} := by
    ext ω
    have hsumX : ∑ j : Fin B, X j ω = (B : ℝ) • ((B : ℝ)⁻¹ • (∑ j : Fin B, w j ω) - mw) := by
      simp only [X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, mul_inv_cancel₀ hB_pos.ne', one_smul]
    simp only [mem_ofPred_eq, u, add_sub_cancel, hsumX, norm_smul,
      Real.norm_of_nonneg hB_pos.le, mul_le_mul_iff_right₀ hB_pos]
  rw [hset_eq] at hpg
  have hexp_le : Real.exp (-(u ^ 2) / (4 * V)) ≤ δ := by
    have husq : 32 * (B : ℝ) * L ≤ u ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hu_lower 2
      have hlhs : (2 * Real.sqrt (B : ℝ) * Real.sqrt (8 * L)) ^ 2 = 32 * (B : ℝ) * L := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hB_pos.le, Real.sq_sqrt (by positivity)]; ring
      linarith
    have hdiv_ge : 2 * L ≤ u ^ 2 / (4 * V) := by rw [hV_eq, le_div_iff₀ (by positivity)]; linarith
    rw [neg_div, ← Real.exp_log hδ₀]
    refine Real.exp_le_exp.mpr ?_
    have hlog_inv : Real.log δ = -L := by dsimp only [L]; rw [one_div, Real.log_inv, neg_neg]
    linarith
  exact hpg.trans hexp_le

/-- **Gradient sub-sampling concentration** (Section 4.3, Lemma 3, citing Roosta-Khorasani and
Mahoney 2019, Lemma 3, in deterministic-gradient form): for `B > 0` mutually independent
sub-sampled gradients `g_sample j` with `‖g_sample j‖ ≤ G` a.s. and nonzero common expectation
`g_true`, letting `ν' = ν / (1 + ν)`, if `ν' ‖g_true‖ < 2 G` and
`B ≥ 4 (G / (ν' ‖g_true‖))² (1 + √(8 log(1 / δ)))²`, then
`‖g_true - (1 / B) ∑ j, g_sample j‖ ≤ ν ‖(1 / B) ∑ j, g_sample j‖` holds with probability at
least `1 - δ`. -/
theorem gradient_subsampling_concentration
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℕ} (hB : 0 < B)
    {g_sample : Fin B → Ω → EuclideanSpace ℝ ι} {g_true : EuclideanSpace ℝ ι}
    {G ν δ : ℝ}
    (h_indep : iIndepFun g_sample μ)
    (h_meas : ∀ j, AEMeasurable (g_sample j) μ)
    (hG : 0 < G)
    (h_bound : ∀ j, ∀ᵐ ω ∂μ, ‖g_sample j ω‖ ≤ G)
    (h_mean : ∀ j, ∫ ω, g_sample j ω ∂μ = g_true)
    (hg_true : g_true ≠ 0)
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (ht_small : (ν / (1 + ν)) * ‖g_true‖ < 2 * G)
    (hB_size :
      4 * (G / ((ν / (1 + ν)) * ‖g_true‖)) ^ 2 * (1 + Real.sqrt (8 * Real.log (1 / δ))) ^ 2 ≤
        (B : ℝ)) :
    1 - δ ≤ μ.real {ω |
      ‖g_true - (1 / (B : ℝ)) • ∑ j : Fin B, g_sample j ω‖ ≤
        ν * ‖(1 / (B : ℝ)) • ∑ j : Fin B, g_sample j ω‖} := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  set ν' : ℝ := ν / (1 + ν)
  have hν'_pos : 0 < ν' := div_pos hν₀ (by linarith)
  have hν'_lt : ν' < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hg_pos : 0 < ‖g_true‖ := norm_pos_iff.mpr hg_true
  set t : ℝ := ν' * ‖g_true‖ / G
  have ht₀ : 0 < t := div_pos (mul_pos hν'_pos hg_pos) hG
  have ht₁ : t < 2 := (div_lt_iff₀ hG).mpr ht_small
  let w : Fin B → Ω → EuclideanSpace ℝ ι := fun j ω ↦ (1 / G) • g_sample j ω
  have hw_indep : iIndepFun w μ :=
    h_indep.comp (fun _ x ↦ (1 / G) • x) (fun _ ↦ (continuous_const_smul _).measurable)
  have hw_meas : ∀ j, AEMeasurable (w j) μ := fun j ↦
    (continuous_const_smul (1 / G)).measurable.comp_aemeasurable (h_meas j)
  have hw_mean : ∀ j, ∫ ω, w j ω ∂μ = (1 / G) • g_true := fun j ↦ by
    change ∫ ω, (1 / G) • g_sample j ω ∂μ = (1 / G) • g_true; rw [integral_smul, h_mean j]
  have hw_bound : ∀ j, ∀ᵐ ω ∂μ, ‖w j ω‖ ≤ 1 := by
    intro j; filter_upwards [h_bound j] with ω hω
    change ‖(1 / G) • g_sample j ω‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div]
    exact (div_le_one hG).mpr hω
  have hB_size' : 4 / t ^ 2 * (1 + Real.sqrt (8 * Real.log (1 / δ))) ^ 2 ≤ (B : ℝ) := by
    rwa [show 4 / t ^ 2 = 4 * (G / (ν' * ‖g_true‖)) ^ 2 by
      dsimp only [t]; field_simp [hν'_pos.ne', hg_pos.ne', hG.ne']]
  have hconc := unit_ball_average_dev_le_of_sample_size hB hw_indep hw_meas hw_mean hw_bound
    ht₀ ht₁ hδ₀ hδ₁ hB_size'
  set g_avg : Ω → EuclideanSpace ℝ ι := fun ω ↦ (1 / (B : ℝ)) • ∑ j : Fin B, g_sample j ω
  have hset_dev : {ω | t ≤ ‖(B : ℝ)⁻¹ • (∑ j : Fin B, w j ω) - (1 / G) • g_true‖} =
      {ω | ν' * ‖g_true‖ ≤ ‖g_true - g_avg ω‖} := by
    ext ω
    have hdiff_eq : (B : ℝ)⁻¹ • (∑ j : Fin B, w j ω) - (1 / G) • g_true =
        (1 / G) • (g_avg ω - g_true) := by
      simp only [w, g_avg, ← Finset.smul_sum, smul_sub, smul_smul, one_div]; ring_nf
    simp only [mem_ofPred_eq, hdiff_eq, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / G),
      norm_sub_rev (g_avg ω) g_true, t, one_div_mul_eq_div, div_le_div_iff_of_pos_right hG]
  rw [hset_dev] at hconc
  have hg_avg_meas : AEMeasurable g_avg μ :=
    (continuous_const_smul (1 / (B : ℝ))).measurable.comp_aemeasurable
      (aemeasurable_finset_sum h_meas)
  have hS_meas : NullMeasurableSet {ω | ‖g_true - g_avg ω‖ ≤ ν * ‖g_avg ω‖} μ :=
    nullMeasurableSet_le (aemeasurable_const.sub hg_avg_meas).norm
      (hg_avg_meas.norm.const_mul ν)
  have hcompl_sub : {ω | ‖g_true - g_avg ω‖ ≤ ν * ‖g_avg ω‖}ᶜ ⊆
      {ω | ν' * ‖g_true‖ ≤ ‖g_true - g_avg ω‖} := by
    intro ω hω
    simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hω ⊢
    by_contra! hlt
    have htri : ‖g_true‖ - ‖g_avg ω‖ ≤ ‖g_true - g_avg ω‖ := norm_sub_norm_le g_true (g_avg ω)
    have h1sub : (1 - ν') * ‖g_true‖ ≤ ‖g_avg ω‖ := by nlinarith
    have hν'_eq : ν' = ν * (1 - ν') := by
      dsimp only [ν']; field_simp [(by linarith : 1 + ν ≠ 0)]; ring
    have hbound_rel : ν' * ‖g_true‖ ≤ ν * ‖g_avg ω‖ := by
      rw [hν'_eq, mul_assoc]; exact mul_le_mul_of_nonneg_left h1sub hν₀.le
    linarith [hν'_lt]
  exact one_sub_le_measureReal_of_compl_le hS_meas hδ₀.le hδ₁.le
    ((measureReal_mono hcompl_sub).trans hconc)

end GradientConcentration

end Papers.arxiv_1912_13357
