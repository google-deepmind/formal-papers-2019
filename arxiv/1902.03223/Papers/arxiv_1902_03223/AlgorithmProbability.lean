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

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Combining observation and initialization failure probabilities

The estimator uses independent observations and Gaussian initialization. A
conditional initialization bound on a good-data event gives an actual product-law
bound, with the data failure and initialization failure added explicitly.
-/

namespace Papers.arxiv_1902_03223

public section

open MeasureTheory Set
open scoped ENNReal

/-- Almost-sure event containment preserves real-valued probabilities. -/
theorem probabilityReal_mono_ae {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] {s t : Set X}
    (h : ∀ᵐ x ∂P, x ∈ s → x ∈ t) : P.real s ≤ P.real t := by
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

/-- An actual joint event has probability at most the sum of the data and
conditional-initialization failure budgets. -/
theorem product_failure_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (γ : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure γ]
    {E : Set X} {B : Set (X × Y)} (hE : MeasurableSet E) (hB : MeasurableSet B)
    {α β : ℝ≥0∞} (hdata : P Eᶜ ≤ α)
    (hinit : ∀ x ∈ E, γ {y | (x, y) ∈ B} ≤ β) :
    P.prod γ B ≤ α + β := by
  let C := B ∩ (E ×ˢ (Set.univ : Set Y))
  have hC : MeasurableSet C := hB.inter (hE.prod MeasurableSet.univ)
  have hsection (x : X) : γ (Prod.mk x ⁻¹' C) ≤ β := by
    by_cases hx : x ∈ E
    · have hsubset : Prod.mk x ⁻¹' C ⊆ {y | (x, y) ∈ B} := by
        intro y hy
        exact hy.left
      exact (measure_mono hsubset).trans (hinit x hx)
    · have hempty : Prod.mk x ⁻¹' C = ∅ := by
        ext y
        simp [C, hx]
      rw [hempty, measure_empty]
      exact zero_le
  have hgood : P.prod γ C ≤ β := by
    rw [Measure.prod_apply hC]
    calc
      _ ≤ ∫⁻ _ : X, β ∂P := lintegral_mono hsection
      _ = β := by simp
  have hsubset : B ⊆ (Eᶜ ×ˢ (Set.univ : Set Y)) ∪ C := by
    intro xy hxy
    by_cases hx : xy.fst ∈ E
    · exact Or.inr ⟨hxy, hx, Set.mem_univ _⟩
    · exact Or.inl ⟨hx, Set.mem_univ _⟩
  calc
    _ ≤ P.prod γ ((Eᶜ ×ˢ (Set.univ : Set Y)) ∪ C) := measure_mono hsubset
    _ ≤ P.prod γ (Eᶜ ×ˢ (Set.univ : Set Y)) + P.prod γ C := measure_union_le _ _
    _ = P Eᶜ + P.prod γ C := by rw [Measure.prod_prod]; simp
    _ ≤ α + β := add_le_add hdata hgood

/-- The real-valued probability version used by both algorithmic guarantees. -/
theorem product_failure_real_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (γ : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure γ]
    {E : Set X} {B : Set (X × Y)} (hE : MeasurableSet E) (hB : MeasurableSet B)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hdata : P.real Eᶜ ≤ α)
    (hinit : ∀ x ∈ E, γ.real {y | (x, y) ∈ B} ≤ β) :
    (P.prod γ).real B ≤ α + β := by
  have hd : P Eᶜ ≤ ENNReal.ofReal α := by
    rw [← ofReal_measureReal (μ := P) (s := Eᶜ)]
    exact ENNReal.ofReal_le_ofReal hdata
  have hi (x : X) (hx : x ∈ E) : γ {y | (x, y) ∈ B} ≤ ENNReal.ofReal β := by
    rw [← ofReal_measureReal (μ := γ) (s := {y | (x, y) ∈ B})]
    exact ENNReal.ofReal_le_ofReal (hinit x hx)
  have h := product_failure_le P γ hE hB hd hi
  have ht := ENNReal.toReal_mono (by finiteness) h
  simpa only [measureReal_def, ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hα, ENNReal.toReal_ofReal hβ] using ht

/-- A measurable loss in `[0,1]` has expectation at most a nonnegative threshold
plus the probability of exceeding that threshold. Integrability is derived. -/
theorem bounded_loss_expectation_le {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] {f : X → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) {a : ℝ} (ha : 0 ≤ a) :
    (∫ x, f x ∂P) ≤ a + P.real {x | a < f x} := by
  let E := {x | a < f x}
  have hE : MeasurableSet E := measurableSet_lt measurable_const hf
  have hfi : Integrable f P := (integrable_const (1 : ℝ)).mono'
    hf.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hf0 x)] using hf1 x)
  have hIi : Integrable (E.indicator (fun _ : X ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hE
  have hpoint (x : X) : f x ≤ a + E.indicator (fun _ : X ↦ (1 : ℝ)) x := by
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      linarith [hf1 x]
    · rw [Set.indicator_of_notMem hx, add_zero]
      exact not_lt.mp hx
  calc
    _ ≤ ∫ x, a + E.indicator (fun _ : X ↦ (1 : ℝ)) x ∂P :=
      integral_mono hfi ((integrable_const a).add hIi) hpoint
    _ = a + P.real E := by
      rw [integral_add (integrable_const a) hIi, integral_const,
        integral_indicator_const (1 : ℝ) hE]
      simp

/-- Tail-to-expectation conversion with an explicit failure budget. -/
theorem bounded_loss_expectation_le_of_tail {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] {f : X → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) {a b : ℝ} (ha : 0 ≤ a)
    (htail : P.real {x | a < f x} ≤ b) : (∫ x, f x ∂P) ≤ a + b := by
  have h := bounded_loss_expectation_le P hf hf0 hf1 ha
  linarith

end

end Papers.arxiv_1902_03223
