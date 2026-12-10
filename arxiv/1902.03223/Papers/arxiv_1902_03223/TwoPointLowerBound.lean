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

public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.NormNum

/-!
# Two-point lower bounds from a common submeasure

These inequalities use the actual laws of observations and arbitrary randomized estimators,
represented by Markov kernels. They are the statistical step used with the atomic coordinate
distribution in the short active-window case of Appendix C.
-/

namespace Papers.arxiv_1902_03223

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- Restricting the underlying experiment to an event on which two observation maps agree
constructs a common submeasure of their actual pushforward laws. -/
theorem exists_common_submeasure_of_map_eq_on
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) {f g : Ω → X} (hf : Measurable f) (hg : Measurable g)
    {s : Set Ω} (hs : MeasurableSet s) (hfg : Set.EqOn f g s) :
    ∃ ν : Measure X, ν ≤ μ.map f ∧ ν ≤ μ.map g ∧ ν Set.univ = μ s := by
  refine ⟨(μ.restrict s).map f, Measure.map_mono Measure.restrict_le_self hf, ?_, ?_⟩
  · have heq : (μ.restrict s).map f = (μ.restrict s).map g := by
      apply Measure.map_congr
      filter_upwards [ae_restrict_mem hs] with x hx using hfg hx
    rw [heq]
    exact Measure.map_mono Measure.restrict_le_self hg
  · rw [Measure.map_apply hf MeasurableSet.univ]
    simp

/-- A common part of two observation laws forces the sum of the two randomized estimation risks.
The loss is the actual extended metric distance between the target and the reported estimate. -/
theorem common_submeasure_mul_edist_le_risks
    {Ω E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (P₀ P₁ ν : Measure Ω) (hν₀ : ν ≤ P₀) (hν₁ : ν ≤ P₁)
    (K : Kernel Ω E) [IsMarkovKernel K] (θ₀ θ₁ : E) :
    ν Set.univ * edist θ₀ θ₁ ≤
      (∫⁻ x, ∫⁻ y, edist θ₀ y ∂K x ∂P₀) +
        (∫⁻ x, ∫⁻ y, edist θ₁ y ∂K x ∂P₁) := by
  have h₀ : Measurable (fun y : E ↦ edist θ₀ y) :=
    (continuous_const.edist continuous_id).measurable
  have hp (x : Ω) : edist θ₀ θ₁ ≤
      (∫⁻ y, edist θ₀ y ∂K x) + (∫⁻ y, edist θ₁ y ∂K x) := by
    calc
      edist θ₀ θ₁ = ∫⁻ _ : E, edist θ₀ θ₁ ∂K x := by simp
      _ ≤ ∫⁻ y, edist θ₀ y + edist θ₁ y ∂K x := by
        apply lintegral_mono
        intro y
        simpa only [edist_comm θ₁ y] using (edist_triangle θ₀ y θ₁)
      _ = _ := lintegral_add_left h₀ _
  calc
    ν Set.univ * edist θ₀ θ₁ = ∫⁻ _ : Ω, edist θ₀ θ₁ ∂ν := by simp [mul_comm]
    _ ≤ ∫⁻ x, (∫⁻ y, edist θ₀ y ∂K x) + (∫⁻ y, edist θ₁ y ∂K x) ∂ν :=
      lintegral_mono hp
    _ = (∫⁻ x, ∫⁻ y, edist θ₀ y ∂K x ∂ν) +
        (∫⁻ x, ∫⁻ y, edist θ₁ y ∂K x ∂ν) :=
      lintegral_add_left h₀.lintegral_kernel _
    _ ≤ _ := add_le_add (lintegral_mono' hν₀ le_rfl) (lintegral_mono' hν₁ le_rfl)

/-- Common observation mass one quarter gives a one-eighth separation lower bound for at least
one of the two randomized risks. -/
theorem eighth_edist_le_max_risk_of_common_quarter
    {Ω E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (P₀ P₁ ν : Measure Ω) (hν₀ : ν ≤ P₀) (hν₁ : ν ≤ P₁)
    (hν : ν Set.univ = (1 / 4 : ℝ≥0∞))
    (K : Kernel Ω E) [IsMarkovKernel K] (θ₀ θ₁ : E) :
    (1 / 8 : ℝ≥0∞) * edist θ₀ θ₁ ≤
      max (∫⁻ x, ∫⁻ y, edist θ₀ y ∂K x ∂P₀)
        (∫⁻ x, ∫⁻ y, edist θ₁ y ∂K x ∂P₁) := by
  let r₀ := ∫⁻ x, ∫⁻ y, edist θ₀ y ∂K x ∂P₀
  let r₁ := ∫⁻ x, ∫⁻ y, edist θ₁ y ∂K x ∂P₁
  have hsum : (1 / 4 : ℝ≥0∞) * edist θ₀ θ₁ ≤ r₀ + r₁ := by
    simpa only [hν] using common_submeasure_mul_edist_le_risks P₀ P₁ ν hν₀ hν₁ K θ₀ θ₁
  calc
    (1 / 8 : ℝ≥0∞) * edist θ₀ θ₁ =
        (1 / 2 : ℝ≥0∞) * ((1 / 4 : ℝ≥0∞) * edist θ₀ θ₁) := by
      rw [← mul_assoc]
      congr 1
      apply (ENNReal.toReal_eq_toReal_iff' (by simp)
        (ENNReal.mul_ne_top (by simp) (by simp))).mp
      norm_num [ENNReal.toReal_mul, ENNReal.toReal_div]
    _ ≤ (1 / 2 : ℝ≥0∞) * (r₀ + r₁) := mul_le_mul_right hsum _
    _ ≤ (1 / 2 : ℝ≥0∞) * (max r₀ r₁ + max r₀ r₁) :=
      mul_le_mul_right (add_le_add (le_max_left _ _) (le_max_right _ _)) _
    _ = max r₀ r₁ := by
      rw [← two_mul, ← mul_assoc]
      rw [one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

end

end Papers.arxiv_1902_03223
