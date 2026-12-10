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

public import Papers.arxiv_1902_03223.TsybakovFano
public import PaperLib.InformationTheory.KullbackLeibler.AbsLogRatio

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The corrected reference-inclusive Tsybakov bound

The testing problem here has `M+1` labels, including the reference measure. The
average information constraint uses the other `M` measures. Unlike the source's
`M`-alternative statement, this indexing supports the stated square-root factor.
The proof uses actual log-likelihood ratios and the canonical KL negative-part
bound, with no tail probability or information conclusion assumed as a premise.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Statistics.MinimaxBounds
open scoped ENNReal

/-- The positive part of the log-likelihood ratio is controlled by genuine KL
and its square root; the negative part is bounded by Pinsker's inequality. -/
theorem integral_positive_llr_le {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hfin : klDiv P Q ≠ ⊤) :
    ∫ x, max (llr P Q x) 0 ∂P ≤
      (klDiv P Q).toReal + Real.sqrt (2 * (klDiv P Q).toReal) / 2 := by
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.mp hfin
  have hnegative := integrable_max_neg_llr_zero hac
  have heq : (fun x ↦ max (llr P Q x) 0) =
      fun x ↦ llr P Q x + max (-llr P Q x) 0 := by
    funext x
    rcases le_total 0 (llr P Q x) with h | h
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  rw [heq, integral_add hint hnegative,
    ← toReal_klDiv_of_measure_eq hac (by simp)]
  linarith [two_mul_integral_max_neg_llr_zero_le_sqrt_two_mul_toReal_klDiv hfin]

/-- A direct Markov bound for the upper log-likelihood tail. -/
theorem llr_tail_probability_le {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hfin : klDiv P Q ≠ ⊤) {t : ℝ} (ht : 0 < t) :
    P.real {x | t ≤ llr P Q x} ≤
      ((klDiv P Q).toReal + Real.sqrt (2 * (klDiv P Q).toReal) / 2) / t := by
  obtain ⟨hac, hllr⟩ := klDiv_ne_top_iff.mp hfin
  have hint : Integrable (fun x ↦ max (llr P Q x) 0) P := by
    have heq : (fun x ↦ max (llr P Q x) 0) =
        fun x ↦ llr P Q x + max (-llr P Q x) 0 := by
      funext x
      rcases le_total 0 (llr P Q x) with h | h
      · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    rw [heq]
    exact hllr.add (integrable_max_neg_llr_zero hac)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun x ↦ le_max_right (llr P Q x) 0)) hint t
  have heq : {x | t ≤ max (llr P Q x) 0} = {x | t ≤ llr P Q x} := by
    ext x
    simp only [Set.mem_ofPred_eq, le_max_iff]
    exact or_iff_left (not_le.mpr ht)
  rw [heq] at hmarkov
  apply (le_div_iff₀ ht).mpr
  calc
    P.real {x | t ≤ llr P Q x} * t = t * P.real {x | t ≤ llr P Q x} := mul_comm _ _
    _ ≤ _ := hmarkov
    _ ≤ _ := integral_positive_llr_le hfin

/-- Likelihood comparison on an actual measurable decision event. The reference
need not be absolutely continuous with respect to the alternative. -/
theorem exp_neg_mul_correct_probability_le_reference {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hac : P ≪ Q) {A : Set X} (hA : MeasurableSet A) (t : ℝ) :
    Real.exp (-t) * (1 - P.real {x | t ≤ llr P Q x} - P.real Aᶜ) ≤ Q.real A := by
  let F := {x | llr P Q x < t}
  have hF : MeasurableSet F := measurableSet_lt (measurable_llr P Q) measurable_const
  have hcover : F ⊆ (A ∩ F) ∪ Aᶜ := by
    intro x hx
    by_cases hxA : x ∈ A
    · exact Or.inl ⟨hxA, hx⟩
    · exact Or.inr hxA
  have hFle : P.real F ≤ P.real (A ∩ F) + P.real Aᶜ :=
    (measureReal_mono hcover).trans (measureReal_union_le _ _)
  have hFcompl : Fᶜ = {x | t ≤ llr P Q x} := by
    ext x
    simp [F, not_lt]
  have hprob : 1 - P.real {x | t ≤ llr P Q x} - P.real Aᶜ ≤ P.real (A ∩ F) := by
    have hc := measureReal_compl (μ := P) hF
    rw [probReal_univ, hFcompl] at hc
    linarith
  have hRN : ∀ᵐ x ∂P.restrict (A ∩ F),
      Real.exp (-t) ≤ (Q.rnDeriv P x).toReal := by
    filter_upwards [ae_restrict_of_ae (exp_neg_llr hac), ae_restrict_mem (hA.inter hF)]
      with x hx hxF
    obtain ⟨_, hxlt⟩ := hxF
    rw [← hx]
    exact Real.exp_le_exp.mpr (neg_le_neg hxlt.le)
  calc
    _ ≤ Real.exp (-t) * P.real (A ∩ F) :=
      mul_le_mul_of_nonneg_left hprob (Real.exp_nonneg _)
    _ = ∫ _x in A ∩ F, Real.exp (-t) ∂P := by simp [mul_comm]
    _ ≤ ∫ x in A ∩ F, (Q.rnDeriv P x).toReal ∂P :=
      integral_mono_ae (integrable_const _) Measure.integrable_toReal_rnDeriv.integrableOn hRN
    _ ≤ Q.real (A ∩ F) := Measure.setIntegral_toReal_rnDeriv_le (measure_ne_top _ _)
    _ ≤ Q.real A := measureReal_mono Set.inter_subset_left

/-- Cauchy-Schwarz converts a finite average KL budget into the exact square-root
correction needed by the reference-inclusive theorem. -/
theorem sum_sqrt_two_le_of_average {M : ℕ} {d : Fin M → ℝ}
    (hd : ∀ j, 0 ≤ d j) {B : ℝ} (hB : 0 ≤ B)
    (hsum : ∑ j : Fin M, d j ≤ M * B) :
    ∑ j : Fin M, Real.sqrt (2 * d j) ≤ M * Real.sqrt (2 * B) := by
  have hC := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin M ↦ (1 : ℝ)) (fun j ↦ Real.sqrt (2 * d j))
  have hsquares (j : Fin M) : Real.sqrt (2 * d j) ^ 2 = 2 * d j :=
    Real.sq_sqrt (mul_nonneg (by norm_num) (hd j))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, hsquares] at hC
  rw [← Finset.mul_sum] at hC
  have hbound : (∑ j : Fin M, Real.sqrt (2 * d j)) ^ 2 ≤ (M * Real.sqrt (2 * B)) ^ 2 := by
    calc
      _ ≤ (M : ℝ) * (2 * ∑ j : Fin M, d j) := hC
      _ ≤ (M : ℝ) * (2 * (M * B)) := by gcongr
      _ = _ := by rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) hB)]; ring
  have hnonneg : 0 ≤ (M : ℝ) * Real.sqrt (2 * B) := by positivity
  nlinarith [sq_nonneg ((∑ j : Fin M, Real.sqrt (2 * d j)) + M * Real.sqrt (2 * B))]

/-- The average KL hypothesis controls the sum of the actual likelihood tails. -/
theorem sum_llr_tails_le {X : Type*} [MeasurableSpace X] {M : ℕ} (hM : 2 ≤ M)
    (P : Fin M → Measure X) (Q : Measure X)
    [∀ j, IsProbabilityMeasure (P j)] [IsProbabilityMeasure Q]
    (hfin : ∀ j, klDiv (P j) Q ≠ ⊤) {α : ℝ} (hα : 0 ≤ α)
    (hbudget : (1 / (M : ℝ)) * ∑ j : Fin M, (klDiv (P j) Q).toReal ≤ α * Real.log M) :
    ∑ j : Fin M, (P j).real {x | Real.log M / 2 ≤ llr (P j) Q x} ≤
      M * (2 * α + Real.sqrt (2 * α / Real.log M)) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hL : 0 < Real.log M := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hsum : ∑ j : Fin M, (klDiv (P j) Q).toReal ≤ M * (α * Real.log M) := by
    have hdiv : (∑ j : Fin M, (klDiv (P j) Q).toReal) / M ≤ α * Real.log M := by
      simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using hbudget
    have h := (div_le_iff₀ hMpos).mp hdiv
    nlinarith
  have hroots := sum_sqrt_two_le_of_average (fun j ↦ ENNReal.toReal_nonneg)
    (mul_nonneg hα hL.le) hsum
  have hroot_eq : Real.sqrt (2 * (α * Real.log M)) =
      Real.log M * Real.sqrt (2 * α / Real.log M) := by
    have hrad : 2 * (α * Real.log M) = (Real.log M) ^ 2 * (2 * α / Real.log M) := by
      field_simp
    rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hL.le]
  calc
    _ ≤ ∑ j : Fin M, ((klDiv (P j) Q).toReal +
        Real.sqrt (2 * (klDiv (P j) Q).toReal) / 2) / (Real.log M / 2) :=
      Finset.sum_le_sum fun j _ ↦ llr_tail_probability_le (hfin j) (by positivity)
    _ = ((∑ j : Fin M, (klDiv (P j) Q).toReal) +
        (∑ j : Fin M, Real.sqrt (2 * (klDiv (P j) Q).toReal)) / 2) /
          (Real.log M / 2) := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_div]
    _ ≤ (M * (α * Real.log M) + M * Real.sqrt (2 * (α * Real.log M)) / 2) /
        (Real.log M / 2) := by gcongr
    _ = _ := by rw [hroot_eq]; field_simp

/-- Under the reference law, the disjoint nonreference decisions together are bounded
by the probability of missing the reference label. -/
private theorem sum_reference_label_probabilities_le {X : Type*} [MeasurableSpace X]
    {M : ℕ} (Q : Measure X) [IsFiniteMeasure Q]
    (ξ : X → Fin (M + 1)) (hξ : Measurable ξ) :
    ∑ j : Fin M, Q.real {x | ξ x = j.succ} ≤ Q.real {x | ξ x ≠ 0} := by
  let A : Fin (M + 1) → Set X := fun j ↦ {x | ξ x = j}
  have hA (j : Fin (M + 1)) : MeasurableSet (A j) :=
    measurableSet_eq_fun hξ measurable_const
  have hdisj : ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint
      (fun j ↦ A j.succ) := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    exact hij (Fin.succ_inj.mp (hxi.symm.trans hxj))
  have hcover : (⋃ j ∈ (Finset.univ : Finset (Fin M)), A j.succ) ⊆ (A 0)ᶜ := by
    intro x hx
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion] at hx
    obtain ⟨j, hj⟩ := hx
    exact fun h0 ↦ Fin.succ_ne_zero j (hj.symm.trans h0)
  have hmeasure : ∑ j : Fin M, Q (A j.succ) ≤ Q (A 0)ᶜ := by
    calc
      _ = Q (⋃ j ∈ (Finset.univ : Finset (Fin M)), A j.succ) :=
        (measure_biUnion_finset hdisj (fun j _ ↦ hA j.succ)).symm
      _ ≤ _ := measure_mono hcover
  have hreal := ENNReal.toReal_mono (measure_ne_top Q (A 0)ᶜ) hmeasure
  rw [ENNReal.toReal_sum (fun j _ ↦ measure_ne_top Q (A j.succ))] at hreal
  exact hreal

/-- The likelihood threshold `log M / 2` yields the stated square-root prefactor. -/
private theorem tsybakovFactor_le_of_exp_scaled {M : ℕ} (hM : 0 < M) {α r : ℝ}
    (hpre : Real.exp (-(Real.log M / 2)) * ((M : ℝ) * (1 - r) -
      M * (2 * α + Real.sqrt (2 * α / Real.log M))) ≤ r) :
    tsybakovFactor M α ≤ r := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  let τ := Real.exp (-(Real.log M / 2))
  have hτeq : τ = (Real.sqrt M)⁻¹ := by
    dsimp [τ]
    rw [← Real.log_sqrt hMpos.le, Real.exp_neg, Real.exp_log (Real.sqrt_pos.mpr hMpos)]
  have hMτ : (M : ℝ) * τ = Real.sqrt M := by
    rw [hτeq]
    nth_rw 1 [← Real.sq_sqrt hMpos.le]
    field_simp
  have hscaled : Real.sqrt M *
      (1 - 2 * α - Real.sqrt (2 * α / Real.log M) - r) ≤ r := by
    calc
      _ = τ * ((M : ℝ) * (1 - r) -
          M * (2 * α + Real.sqrt (2 * α / Real.log M))) := by rw [← hMτ]; ring
      _ ≤ _ := hpre
  rw [tsybakovFactor_def, div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < 1 + Real.sqrt M)).mpr
  nlinarith

/-- **Corrected Lemma 12, individual-test form.** There are `M+1` tested labels,
including the reference. Only the other `M` laws enter the average KL bound. -/
theorem lemma12_reference_inclusive_for_test {X : Type*} [MeasurableSpace X]
    {M : ℕ} (hM : 2 ≤ M) (P : Fin (M + 1) → Measure X)
    [∀ j, IsProbabilityMeasure (P j)]
    (hfin : ∀ j : Fin M, klDiv (P j.succ) (P 0) ≠ ⊤)
    {α : ℝ} (hα : 0 ≤ α)
    (hbudget : (1 / (M : ℝ)) * ∑ j : Fin M, (klDiv (P j.succ) (P 0)).toReal ≤
      α * Real.log M)
    (ξ : X → Fin (M + 1)) (hξ : Measurable ξ) :
    ENNReal.ofReal (tsybakovFactor M α) ≤ ⨆ j : Fin (M + 1), P j {x | ξ x ≠ j} := by
  let A : Fin (M + 1) → Set X := fun j ↦ {x | ξ x = j}
  let v : ℝ≥0∞ := ⨆ j : Fin (M + 1), P j (A j)ᶜ
  let pMax := v.toReal
  have hA (j : Fin (M + 1)) : MeasurableSet (A j) :=
    measurableSet_eq_fun hξ measurable_const
  have hv1 : v ≤ 1 := iSup_le fun j ↦
    (measure_mono (Set.subset_univ _)).trans_eq (measure_univ (μ := P j))
  have hvtop : v ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hv1
  have hmiss (j : Fin (M + 1)) : (P j).real (A j)ᶜ ≤ pMax :=
    ENNReal.toReal_mono hvtop (le_iSup (fun j ↦ P j (A j)ᶜ) j)
  let t := Real.log M / 2
  let τ := Real.exp (-t)
  let tail : Fin M → ℝ := fun j ↦ (P j.succ).real {x | t ≤ llr (P j.succ) (P 0) x}
  have hτ : 0 < τ := Real.exp_pos _
  have hterm (j : Fin M) : τ * (1 - tail j - pMax) ≤ (P 0).real (A j.succ) := by
    obtain ⟨hac, _⟩ := klDiv_ne_top_iff.mp (hfin j)
    have h := exp_neg_mul_correct_probability_le_reference
      hac (hA j.succ) t
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (hmiss j.succ) _) hτ.le).trans h
  have hsumRef : ∑ j : Fin M, (P 0).real (A j.succ) ≤ pMax :=
    (sum_reference_label_probabilities_le (P 0) ξ hξ).trans (hmiss 0)
  have hraw : τ * ((M : ℝ) * (1 - pMax) - ∑ j : Fin M, tail j) ≤ pMax := by
    calc
      _ = ∑ j : Fin M, τ * (1 - tail j - pMax) := by
        simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ ≤ ∑ j : Fin M, (P 0).real (A j.succ) := Finset.sum_le_sum fun j _ ↦ hterm j
      _ ≤ _ := hsumRef
  have htails : ∑ j : Fin M, tail j ≤ M * (2 * α + Real.sqrt (2 * α / Real.log M)) :=
    sum_llr_tails_le hM (fun j ↦ P j.succ) (P 0) hfin hα hbudget
  have hpre : τ * ((M : ℝ) * (1 - pMax) -
      M * (2 * α + Real.sqrt (2 * α / Real.log M))) ≤ pMax :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left htails _) hτ.le).trans hraw
  have hbound : tsybakovFactor M α ≤ pMax :=
    tsybakovFactor_le_of_exp_scaled (by omega) hpre
  have hfinal : ENNReal.ofReal (tsybakovFactor M α) ≤ v :=
    (ENNReal.ofReal_le_ofReal hbound).trans_eq (ENNReal.ofReal_toReal hvtop)
  exact hfinal

/-- **Corrected Lemma 12, minimax form.** Its parameter `M` counts alternatives,
while the actual minimax test includes all `M+1` probability measures. -/
theorem lemma12_reference_inclusive {X : Type*} [MeasurableSpace X]
    {M : ℕ} (hM : 2 ≤ M) (P : Fin (M + 1) → Measure X)
    [∀ j, IsProbabilityMeasure (P j)]
    (hfin : ∀ j : Fin M, klDiv (P j.succ) (P 0) ≠ ⊤)
    {α : ℝ} (hα : 0 ≤ α)
    (hbudget : (1 / (M : ℝ)) * ∑ j : Fin M, (klDiv (P j.succ) (P 0)).toReal ≤
      α * Real.log M) :
    ENNReal.ofReal (tsybakovFactor M α) ≤ hypothesisTestingMinimaxError P := by
  rw [hypothesisTestingMinimaxError_eq]
  apply le_iInf₂
  intro ξ hξ
  exact lemma12_reference_inclusive_for_test hM P hfin hα hbudget ξ hξ

/-- **Lemma 12 with corrected indexing and its original information hypothesis.**
The extended-nonnegative average KL bound itself implies every required finiteness
guard, so infinite relative entropies cannot disappear through `toReal`. -/
theorem lemma12_corrected {X : Type*} [MeasurableSpace X] {M : ℕ} (hM : 2 ≤ M)
    (P : Fin (M + 1) → Measure X) [∀ j, IsProbabilityMeasure (P j)]
    {α : ℝ} (hα : 0 < α) (_hαsmall : α < 1 / 8)
    (hbudget : (M : ℝ≥0∞)⁻¹ * ∑ j : Fin M, klDiv (P j.succ) (P 0) ≤
      ENNReal.ofReal (α * Real.log M)) :
    ENNReal.ofReal (tsybakovFactor M α) ≤ hypothesisTestingMinimaxError P := by
  have hMzero : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hsum : ∑ j : Fin M, klDiv (P j.succ) (P 0) ≤
      (M : ℝ≥0∞) * ENNReal.ofReal (α * Real.log M) := by
    have h := mul_le_mul_of_nonneg_left hbudget (show (0 : ℝ≥0∞) ≤ M from zero_le)
    simpa only [← mul_assoc, ENNReal.mul_inv_cancel hMzero (ENNReal.natCast_ne_top M),
      one_mul] using h
  have hsumfin : (∑ j : Fin M, klDiv (P j.succ) (P 0)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top M)
      ENNReal.ofReal_ne_top) hsum
  have hfin (j : Fin M) : klDiv (P j.succ) (P 0) ≠ ⊤ :=
    (ENNReal.sum_ne_top.mp hsumfin) j (Finset.mem_univ j)
  have hL : 0 < Real.log M := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbudget
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun j _ ↦ hfin j),
    ENNReal.toReal_ofReal (mul_nonneg hα.le hL.le)] at hreal
  apply lemma12_reference_inclusive hM P hfin hα.le
  simpa only [one_div] using hreal

end

end

end Papers.arxiv_1902_03223
