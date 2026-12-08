/-
Copyright (c) 2026 Minchan Jeong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1902_03223.OjaWitness

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bienstock, Minchan Jeong, Apurv
   Shukla, Se-Young Yun, "Robust Streaming PCA", arXiv:1902.03223 (v4),
   https://arxiv.org/abs/1902.03223. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Simultaneous nonvacuity of the actual finite Oja theorem

For any fixed universal concentration constant, the original finite hypotheses
hold simultaneously on an actual admissible i.i.d. model. The resulting theorem
has both error and failure thresholds strictly below one half.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- All numerical conditions of the concrete family, to be proved eventually below. -/
structure OjaWitnessFiniteRegime (K : ℝ) (n : ℕ) : Prop where
  large : 2 ≤ n
  drift_pos : 0 < 1 / (n : ℝ) ^ 2
  product_size : 2 * ojaCenteredNormScale 3 1 (n ^ 2) K 2 1 1 0 ^ 2 *
    Real.log ((3 : ℝ) * ((n ^ 2 : ℕ) : ℝ) ^ 2) ≤ (n : ℝ)
  budget : ojaBudget 1 (ojaBiasScale 3 1 (n ^ 2) K 2 1 1 0)
    (ojaVarianceScale 3 1 (n ^ 2) K 2 1 1 0) (1 / (n : ℝ) ^ 2) n ≤ 1 / 16
  error_nontrivial : ojaWitnessRadius K n < 1 / 2
  probability_nontrivial : 3 / ((n ^ 2 : ℕ) : ℝ) + Real.exp (-(3 : ℝ) / 2) < 1 / 2

/-- The actual variance scale of this nondegenerate model is positive. -/
theorem ojaWitness_variance_pos (K : ℝ) {n : ℕ} (hn : 0 < n) :
    0 < ojaVarianceScale 3 1 (n ^ 2) K 2 1 1 0 := by
  have hM := ojaCenteredNormScale_pos (p := 3) (k := 1) (T := n ^ 2) (K := K) (κ := 2)
    (σ := 0) (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 1)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (1 : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) ^ 2 := by
    rw [Nat.cast_pow]
    exact one_le_pow₀ (one_le_pow₀ hn1)
  have hlog : 0 < Real.log ((3 : ℝ) * ((n ^ 2 : ℕ) : ℝ) ^ 2) :=
    Real.log_pos (by nlinarith)
  rw [ojaVarianceScale_def]
  norm_num only [Nat.cast_ofNat]
  positivity

/-- Every fixed constant admits arbitrarily large simultaneous finite instances. -/
theorem eventually_ojaWitness_finite_regime (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, OjaWitnessFiniteRegime K n := by
  have he : Real.exp (-(3 : ℝ) / 2) < 1 / 2 := by
    rw [show -(3 : ℝ) / 2 = -(3 / 2) by ring, Real.exp_neg, ← one_div]
    apply (div_lt_iff₀ (Real.exp_pos _)).mpr
    have h := Real.add_one_le_exp (3 / 2)
    linarith
  have hprob : Tendsto (fun n : ℕ ↦ 3 / ((n ^ 2 : ℕ) : ℝ) +
      Real.exp (-(3 : ℝ) / 2)) atTop (𝓝 (Real.exp (-(3 : ℝ) / 2))) := by
    simpa only [Nat.cast_pow, zero_add] using
      (tendsto_const_div_pow 3 2 (by decide)).add_const (Real.exp (-(3 : ℝ) / 2))
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_ojaWitness_variance_ratio K).eventually_lt_const
      (by positivity : (0 : ℝ) < Real.exp 1 ^ 2),
    (tendsto_ojaWitness_budget K).eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 16),
    (tendsto_ojaWitness_radius K).eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2),
    hprob.eventually_lt_const he] with n hn hvar hbudget herror hfailure
  have hnpos : 0 < n := by omega
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hnpos
  refine ⟨hn, by positivity, ?_, hbudget.le, herror, hfailure⟩
  have h := (div_lt_iff₀ hnreal).mp hvar
  rw [ojaVarianceScale_def] at h
  norm_num only [Nat.cast_ofNat] at h
  have hmul : Real.exp 1 ^ 2 *
      (2 * ojaCenteredNormScale 3 1 (n ^ 2) K 2 1 1 0 ^ 2 *
        Real.log ((3 : ℝ) * ((n ^ 2 : ℕ) : ℝ) ^ 2)) < Real.exp 1 ^ 2 * n := by
    nlinarith [h]
  exact ((mul_lt_mul_iff_right₀ (by positivity : (0 : ℝ) < Real.exp 1 ^ 2)).mp hmul).le

/-- The finite amplification conditions are jointly derived for the actual witness. -/
theorem ojaWitness_amplification_regime {K : ℝ} {n : ℕ} (h : OjaWitnessFiniteRegime K n) :
    let b := ojaBiasScale 3 1 (n ^ 2) K 2 1 1 0
    let w := ojaVarianceScale 3 1 (n ^ 2) K 2 1 1 0
    let Γ := 1 / (n : ℝ) ^ 2
    let Λ := ojaBudget 1 b w Γ n
    AmplificationRegime (ojaSpectralGap n 1 0) (ojaNoiseLevel n 0) Λ
      (4 * Λ / ojaSpectralGap n 1 0) (2 * ((n : ℝ) * Γ) / 1) := by
  dsimp only
  have hn : 0 < n := by have := h.large; omega
  have hb : 0 ≤ ojaBiasScale 3 1 (n ^ 2) K 2 1 1 0 := by
    rw [ojaBiasScale_def]
    exact ojaTruncationBias_nonneg (by norm_num) 3 (n ^ 2)
  have hgap := ojaSpectralGap_bounds hn (σ := 0) (by norm_num : (0 : ℝ) ≤ 1)
  have hupper : ojaSpectralGap n 1 0 ≤
      1 * Real.exp (1 + ojaBiasScale 3 1 (n ^ 2) K 2 1 1 0) := by
    apply hgap.2.trans
    gcongr
    norm_num
    exact hb
  have hnoise : ojaNoiseLevel n 0 = 1 := by rw [ojaNoiseLevel_def]; simp
  apply ojaBudget_amplification_regime (by norm_num) hn hb
    (ojaWitness_variance_pos K hn) h.drift_pos.le hgap.1 hupper
  · rw [hnoise]
    norm_num
  · rw [hnoise]
    linarith [hgap.1]
  · exact h.budget

/-- A nontrivial probability guarantee for the genuine terminal Oja output.
The witness has a positive drift allowance and admissible i.i.d. coordinate noise. -/
theorem exists_nonvacuous_oja_instance :
    ∃ K : ℝ, 0 < K ∧ ∃ (n : ℕ) (hn : 2 ≤ n), OjaWitnessFiniteRegime K n ∧
      let hT : 0 < n ^ 2 := by
        have hn0 : 0 < n := by omega
        exact pow_pos hn0 _
      let θ := npmWitnessParameter (n ^ 2) (1 / (n : ℝ) ^ 2) (by positivity)
      (1 / 2 : ℝ) ≤ (initializedObservationLaw θ.1 0).real {z |
        ojaLoss (by decide : 1 ≤ 3) n (by norm_num : (0 : ℝ) < 1) hT θ.1 z ≤ 1 / 2} := by
  obtain ⟨K, hK, hfull⟩ := exists_oja_full_horizon_bound
  obtain ⟨n, hfinite⟩ := (eventually_ojaWitness_finite_regime K).exists
  refine ⟨K, hK, n, hfinite.large, hfinite, ?_⟩
  dsimp only
  have hn : 0 < n := by have := hfinite.large; omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hT : 0 < n ^ 2 := pow_pos hn _
  have hT2 : 2 ≤ n ^ 2 := by have := hfinite.large; nlinarith
  have hquot : n ^ 2 / n = n := by rw [pow_two, Nat.mul_div_left n hn]
  have hL : 0 < n ^ 2 / n := by rw [hquot]; exact hn
  let Γ := 1 / (n : ℝ) ^ 2
  let b := ojaBiasScale 3 1 (n ^ 2) K 2 1 1 0
  let w := ojaVarianceScale 3 1 (n ^ 2) K 2 1 1 0
  let Λ := ojaBudget 1 b w Γ n
  let g := ojaSpectralGap n 1 0
  let noise := ojaNoiseLevel n 0
  let ε := 4 * Λ / g
  let η := 2 * ((n : ℝ) * Γ) / 1
  let θ := npmWitnessParameter (n ^ 2) Γ hfinite.drift_pos.le
  let f := ojaLoss (by decide : 1 ≤ 3) n (by norm_num : (0 : ℝ) < 1) hT θ.1
  have hb : 0 ≤ b := by
    dsimp only [b]
    rw [ojaBiasScale_def]
    exact ojaTruncationBias_nonneg (by norm_num) 3 (n ^ 2)
  have hw : 0 < w := ojaWitness_variance_pos K hn
  have hreg : AmplificationRegime g noise Λ ε η := ojaWitness_amplification_regime hfinite
  have hsmall : (n : ℝ) * Γ ≤ 1 / 4 :=
    ojaBudget_block_drift_le (by norm_num : (0 : ℝ) ≤ 1) hb hfinite.drift_pos.le hfinite.budget
  have hradius : ojaBlockErrorRadius 3 1 (n ^ 2) n K 2 1 Γ 1 0 ≤ Λ := by
    have h := ojaBlockErrorRadius_le_ojaBudget 3 1 (n ^ 2) n K 2 1 1 0
      (by norm_num) hfinite.drift_pos.le
    norm_num at h
    simpa only [Λ, b, w, Γ, one_div] using h
  have hprob := hfull (by decide : 3 ≤ 3) (by decide : 1 < 3) hT2 (by norm_num)
    hn (by norm_num) (by norm_num) hfinite.drift_pos.le hL hsmall θ.1 0
    hfinite.product_size hradius hreg (le_refl η)
  have hgap : 1 ≤ g := (ojaSpectralGap_bounds hn (σ := 0) (by norm_num)).1
  have hΛ : 0 < Λ := ojaBudget_pos hb hw hfinite.drift_pos.le hn
  have heps : ε ≤ 4 * Λ := by
    have h := div_le_div_of_nonneg_left (by positivity : 0 ≤ 4 * Λ)
      (by norm_num : (0 : ℝ) < 1) hgap
    simpa only [div_one] using h
  have hinv : (amplificationGain g noise Λ ε η)⁻¹ ≤ (625 / 904 : ℝ) := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 904 / 625)
      (amplificationGain_lower hreg)
    norm_num only [one_div_div] at h
    simpa only [one_div] using h
  have hpow := pow_le_pow_left₀
    (inv_nonneg.mpr (by linarith [amplificationGain_gt_ten_sevenths hreg])) hinv n
  have htail : 6 * Real.exp 1 * (amplificationGain g noise Λ ε η)⁻¹ ^ n *
      (n : ℝ) ^ 2 * Real.sqrt 3 ≤
        6 * Real.exp 1 * (625 / 904 : ℝ) ^ n * (n : ℝ) ^ 2 * Real.sqrt 3 := by
    gcongr
  have hdrift : 2 * ((n : ℝ) * Γ) / 1 = 2 / (n : ℝ) := by
    dsimp only [Γ]
    field_simp
  have hthreshold : 4 * (Real.exp (1 * 1 + (0 : ℝ) ^ 2) *
      (ε + 2 * ((n : ℝ) * Γ) / 1 + 6 * Real.exp 1 *
        (amplificationGain g noise Λ ε η)⁻¹ ^ (n ^ 2 / n) * (n ^ 2 : ℕ) *
          Real.sqrt ((3 : ℝ) * 1)) + Λ) ≤ ojaWitnessRadius K n := by
    rw [hquot, hdrift, ojaWitnessRadius_def]
    norm_num only [one_mul, zero_pow, OfNat.ofNat_ne_zero, add_zero, Nat.cast_pow, mul_one]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add heps le_rfl) htail)
        (Real.exp_pos 1).le) le_rfl) (by norm_num)
  have hbad : (initializedObservationLaw θ.1 0).real {z | 1 / 2 < f z} < 1 / 2 := by
    calc
      _ ≤ (initializedObservationLaw θ.1 0).real {z |
          4 * (Real.exp (1 * 1 + (0 : ℝ) ^ 2) *
            (ε + 2 * ((n : ℝ) * Γ) / 1 + 6 * Real.exp 1 *
              (amplificationGain g noise Λ ε η)⁻¹ ^ (n ^ 2 / n) * (n ^ 2 : ℕ) *
                Real.sqrt ((3 : ℝ) * 1)) + Λ) < f z} :=
        measureReal_mono fun _ hz ↦ hthreshold.trans_lt (lt_trans hfinite.error_nontrivial hz)
      _ ≤ 3 / ((n ^ 2 : ℕ) : ℝ) + Real.exp (-(3 : ℝ) / 2) := by
        simpa only [Nat.cast_ofNat, Nat.cast_one] using hprob
      _ < 1 / 2 := hfinite.probability_nontrivial
  have hf : Measurable f := measurable_ojaLoss _ n _ hT θ.1
  have hmeas := measurableSet_le hf (measurable_const (a := (1 / 2 : ℝ)))
  have hsum := measureReal_add_measureReal_compl (μ := initializedObservationLaw θ.1 0) hmeas
  have hcompl : {z | f z ≤ 1 / 2}ᶜ = {z | 1 / 2 < f z} := by ext z; simp
  rw [hcompl, probReal_univ] at hsum
  change (1 / 2 : ℝ) ≤ (initializedObservationLaw θ.1 0).real {z | f z ≤ 1 / 2}
  linarith

end

end

end Papers.arxiv_1902_03223
