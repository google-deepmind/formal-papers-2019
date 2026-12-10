module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bienstock, Minchan Jeong, Apurv
   Shukla, Se-Young Yun, "Robust Streaming PCA", arXiv:1902.03223 (v4),
   https://arxiv.org/abs/1902.03223. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Minchan Jeong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import PaperLib.Statistics.Minimax.LowerBounds.FanoYangBarron

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Lemma 12: the distinction between alternatives and tested hypotheses

The paper defines its testing risk over the `M` alternatives numbered `1,…,M`,
excluding the reference measure `P₀`. The quoted Tsybakov prefactor belongs to a
test of `M+1` hypotheses including the reference. This distinction matters: at
`M=2`, three identical uniform measures satisfy the paper's KL assumption, but
the two-alternative minimax error is at most `1/2`, below the displayed bound.

`lemma12_as_written_counterexample` proves this failure for the exact canonical
minimax risk of measurable tests on a genuine two-point probability space. The
complete PCA lower bound in `MinimaxLowerBound` instead uses the valid canonical
reference-KL Fano bound and its explicitly constructed family of at least four
alternatives.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Statistics.MinimaxBounds
open scoped ENNReal

/-- The zero-one loss of a finite hypothesis test. -/
def hypothesisTestingLoss {M : ℕ} (j a : Fin M) : ℝ≥0∞ := if a = j then 0 else 1

theorem hypothesisTestingLoss_def {M : ℕ} (j a : Fin M) :
    hypothesisTestingLoss j a = if a = j then 0 else 1 := by rfl

/-- The genuine minimax error over measurable tests with exactly `M` labels. -/
def hypothesisTestingMinimaxError {X : Type*} [MeasurableSpace X] {M : ℕ}
    (P : Fin M → Measure X) : ℝ≥0∞ :=
  Statistics.MinimaxBounds.minimaxRisk P hypothesisTestingLoss

/-- This specialization of canonical minimax risk is exactly the probability-of-error
infimum used to define `p_{e,M}` in the paper. -/
theorem hypothesisTestingMinimaxError_eq {X : Type*} [MeasurableSpace X] {M : ℕ}
    (P : Fin M → Measure X) :
    hypothesisTestingMinimaxError P =
      ⨅ (ξ : X → Fin M) (_ : Measurable ξ), ⨆ j : Fin M, P j {x | ξ x ≠ j} := by
  unfold hypothesisTestingMinimaxError
  rw [Statistics.MinimaxBounds.minimaxRisk_def]
  congr 1
  funext ξ
  congr 1
  funext hξ
  rw [maxRisk_def]
  congr 1
  funext j
  rw [estimatorRisk_def]
  have heq : (fun x ↦ hypothesisTestingLoss j (ξ x)) =
      Set.indicator {x | ξ x ≠ j} (fun _ ↦ (1 : ℝ≥0∞)) := by
    funext x
    by_cases hx : ξ x = j <;> simp [hypothesisTestingLoss_def, hx]
  have hset : MeasurableSet {x | ξ x ≠ j} :=
    (hξ (measurableSet_singleton j)).compl
  rw [heq, lintegral_indicator hset]
  simp

/-- The numerical factor displayed in Lemma 12, before the minimax comparison. -/
def tsybakovFactor (M : ℕ) (α : ℝ) : ℝ :=
  Real.sqrt M / (1 + Real.sqrt M) * (1 - 2 * α - Real.sqrt (2 * α / Real.log M))

theorem tsybakovFactor_def (M : ℕ) (α : ℝ) :
    tsybakovFactor M α =
      Real.sqrt M / (1 + Real.sqrt M) *
        (1 - 2 * α - Real.sqrt (2 * α / Real.log M)) := by rfl

/-- At the concrete valid information constant `α=1/10000`, the quoted factor for
two alternatives is strictly larger than one half. -/
theorem tsybakovFactor_two_gt_half : (1 : ℝ) / 2 < tsybakovFactor 2 (1 / 10000) := by
  have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    linarith
  have hlogpos : 0 < Real.log 2 := by linarith
  have hsqrt : (7 : ℝ) / 5 ≤ Real.sqrt 2 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hden : 0 < 1 + Real.sqrt 2 := by positivity
  have hratio : (7 : ℝ) / 12 ≤ Real.sqrt 2 / (1 + Real.sqrt 2) := by
    apply (le_div_iff₀ hden).mpr
    linarith
  have hsmall : 2 * (1 / 10000 : ℝ) / Real.log 2 ≤ (1 / 50 : ℝ) ^ 2 := by
    apply (div_le_iff₀ hlogpos).mpr
    nlinarith
  have hroot : Real.sqrt (2 * (1 / 10000 : ℝ) / Real.log 2) ≤ 1 / 50 := by
    exact (Real.sqrt_le_sqrt hsmall).trans_eq (Real.sqrt_sq (by norm_num))
  have hbracket : (4899 : ℝ) / 5000 ≤
      1 - 2 * (1 / 10000 : ℝ) - Real.sqrt (2 * (1 / 10000 : ℝ) / Real.log 2) := by
    linarith
  rw [tsybakovFactor_def]
  -- Evaluate the natural label count `2` as a real number in the factor.
  change (1 : ℝ) / 2 < Real.sqrt 2 / (1 + Real.sqrt 2) *
    (1 - 2 * (1 / 10000 : ℝ) - Real.sqrt (2 * (1 / 10000 : ℝ) / Real.log 2))
  calc
    (1 : ℝ) / 2 < (7 / 12 : ℝ) * (4899 / 5000) := by norm_num
    _ ≤ _ := mul_le_mul hratio hbracket (by norm_num) (by positivity)

/-- An identity test on two equally likely observations has error exactly `1/2`
under either of two identical uniform laws. -/
theorem identical_uniform_two_testing_error_le_half :
    hypothesisTestingMinimaxError (fun _ : Fin 2 ↦ uniformFinMeasure 2) ≤
      ENNReal.ofReal (1 / 2 : ℝ) := by
  rw [hypothesisTestingMinimaxError_eq]
  apply le_trans (iInf₂_le id measurable_id)
  apply iSup_le
  intro j
  fin_cases j <;>
    norm_num [uniformFinMeasure_apply, Fin.sum_univ_two, ENNReal.ofReal_div_of_pos]

/-- **Counterexample to Lemma 12 with the paper's `M`-alternative definition.**
All measures are genuine probability measures and satisfy the stated average-KL
condition with `0<α<1/8`, but the displayed lower bound exceeds the minimax error. -/
theorem lemma12_as_written_counterexample :
    ∃ (P₀ : Measure (Fin 2)) (P : Fin 2 → Measure (Fin 2)) (α : ℝ),
      IsProbabilityMeasure P₀ ∧ (∀ j, IsProbabilityMeasure (P j)) ∧
      0 < α ∧ α < 1 / 8 ∧
      (∀ j, klDiv (P j) P₀ ≠ ⊤) ∧
      (1 / (2 : ℝ)) * ∑ j : Fin 2, (klDiv (P j) P₀).toReal ≤ α * Real.log 2 ∧
      hypothesisTestingMinimaxError P < ENNReal.ofReal (tsybakovFactor 2 α) := by
  let ν := uniformFinMeasure 2
  have : IsProbabilityMeasure ν := isProbabilityMeasure_uniformFinMeasure 2
  refine ⟨ν, fun _ ↦ ν, 1 / 10000, inferInstance, fun _ ↦ inferInstance,
    by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro j
    simp
  · simp only [klDiv_self, ENNReal.toReal_zero, Finset.sum_const_zero, mul_zero]
    positivity
  · exact identical_uniform_two_testing_error_le_half.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by linarith [tsybakovFactor_two_gt_half])).mpr
        tsybakovFactor_two_gt_half)

end

end

end Papers.arxiv_1902_03223
