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

public import Papers.arxiv_1902_03223.NPMWitness

import Mathlib.Tactic.Positivity

/-!
# Simultaneous nonvacuity of the actual finite NPM theorem

The witness regime below is proved, not assumed: it follows from elementary logarithmic and
geometric limits for any fixed positive universal concentration constants. It supplies a real
i.i.d. observation model, strictly positive drift budget, every scalar theorem hypothesis,
and error and failure thresholds both strictly below one half.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix Matrix.Norms.L2Operator Topology

/-- Simultaneous finite numerical conditions along the explicit witness sequence. -/
structure NPMWitnessFiniteRegime (C K D : ℝ) (n : ℕ) : Prop where
  large : 2 ≤ n
  drift_pos : 0 < 1 / (n : ℝ) ^ 2
  bernstein : (npmMaxNormScale 3 1 (n ^ 2) D K 2 1 1 0) ^ 2 *
    Real.log (2 * (3 : ℝ) * ((n ^ 2 : ℕ) : ℝ) ^ 2) ≤
      (n : ℝ) * npmVarianceScale 3 1 K 2 1 1 0
  budget : npmErrorBudget 3 1 (n ^ 2) n C K 2 1 (1 / (n : ℝ) ^ 2) 1 0 ≤ 1 / 16
  error_nontrivial : npmFiniteRadius 3 1 (n ^ 2) n C K 2 1
    (1 / (n : ℝ) ^ 2) 1 0 (n ^ 2) < 1 / 2
  probability_nontrivial : 2 / ((n ^ 2 : ℕ) : ℝ) + Real.exp (-(3 : ℝ) / 2) < 1 / 2

/-- Every fixed positive variance constant admits arbitrarily large simultaneous instances. -/
theorem eventually_npmWitness_finite_regime (C K D : ℝ) (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop, NPMWitnessFiniteRegime C K D n := by
  have hv : 0 < npmVarianceScale 3 1 K 2 1 1 0 :=
    npmVarianceScale_pos (by decide) hK (by norm_num) (by norm_num) (by norm_num)
  have he : Real.exp (-(3 : ℝ) / 2) < 1 / 2 := by
    rw [show -(3 : ℝ) / 2 = -(3 / 2) by ring, Real.exp_neg, ← one_div]
    apply (div_lt_iff₀ (Real.exp_pos _)).mpr
    have h := Real.add_one_le_exp (3 / 2)
    linarith
  have hprob : Tendsto (fun n : ℕ ↦ 2 / ((n ^ 2 : ℕ) : ℝ) +
      Real.exp (-(3 : ℝ) / 2)) atTop (𝓝 (Real.exp (-(3 : ℝ) / 2))) := by
    simpa only [Nat.cast_pow, zero_add] using
      (tendsto_const_div_pow 2 2 (by decide)).add_const (Real.exp (-(3 : ℝ) / 2))
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_witness_bernstein_ratio D K).eventually_lt_const hv,
    (tendsto_witness_budget C K).eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 16),
    (tendsto_witness_radius C K).eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2),
    hprob.eventually_lt_const he] with n hn hbern hbudget herror hfailure
  have hnpos : 0 < n := by omega
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hnpos
  refine ⟨hn, by positivity, ?_, hbudget.le, herror, hfailure⟩
  have h := (div_lt_iff₀ hnreal).mp hbern
  simpa only [mul_comm] using h.le

/-- A fully instantiated application of the finite theorem with a genuine data distribution,
positive drift budget, nontrivial error threshold, and nontrivial success probability. -/
theorem exists_nonvacuous_npm_instance :
    ∃ K C D : ℝ, 0 < K ∧ 0 < C ∧ 0 < D ∧
      ∃ (n : ℕ) (hn : 2 ≤ n), NPMWitnessFiniteRegime C K D n ∧
        let hT : 0 < n ^ 2 := by
          have hn0 : 0 < n := by omega
          exact pow_pos hn0 _
        let hL : 0 < n ^ 2 / n := by
          rw [pow_two, Nat.mul_div_left n (by omega : 0 < n)]
          omega
        let θ := npmWitnessParameter (n ^ 2) (1 / (n : ℝ) ^ 2) (by positivity)
        (1 / 2 : ℝ) ≤ (initializedObservationLaw θ.val 0).real {z |
          npmLoss (by decide : 1 ≤ 3) n hL (by norm_num : (0 : ℝ) < 1) hT θ.val z ≤ 1 / 2} := by
  obtain ⟨K, C, D, hK, hC, hD, hfinite⟩ := theoremThree_finite_failure
  obtain ⟨n, hreg⟩ := (eventually_npmWitness_finite_regime C K D hK).exists
  refine ⟨K, C, D, hK, hC, hD, n, hreg.large, hreg, ?_⟩
  dsimp only
  have hn : 0 < n := by have := hreg.large; omega
  have hT : 0 < n ^ 2 := pow_pos hn _
  have hL : 0 < n ^ 2 / n := by rw [pow_two, Nat.mul_div_left n hn]; exact hn
  let θ := npmWitnessParameter (n ^ 2) (1 / (n : ℝ) ^ 2) hreg.drift_pos.le
  let f := npmLoss (by decide : 1 ≤ 3) n hL (by norm_num : (0 : ℝ) < 1) hT θ.val
  have hτ : 0 < ((n ^ 2 : ℕ) : ℝ) := by exact_mod_cast hT
  have hfailure := hfinite (by decide : 0 < 1) (by decide : 1 < 3) hT (by norm_num)
    (by norm_num) hreg.drift_pos.le (by norm_num) hn hL θ.val 0 (by norm_num)
    hreg.bernstein hreg.budget hτ
  have hbad : (initializedObservationLaw θ.val 0).real {z | 1 / 2 < f z} < 1 / 2 := by
    calc
      _ ≤ (initializedObservationLaw θ.val 0).real {z |
          npmFiniteRadius 3 1 (n ^ 2) n C K 2 1 (1 / (n : ℝ) ^ 2) 1 0 (n ^ 2) < f z} :=
        measureReal_mono fun _ hz ↦ lt_trans hreg.error_nontrivial hz
      _ ≤ 1 / ((n ^ 2 : ℕ) : ℝ) +
          (((n ^ 2 : ℕ) : ℝ)⁻¹ + Real.exp (-(3 : ℝ) / 2)) := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hfailure
      _ = 2 / ((n ^ 2 : ℕ) : ℝ) + Real.exp (-(3 : ℝ) / 2) := by rw [one_div]; ring
      _ < 1 / 2 := hreg.probability_nontrivial
  have hf : Measurable f := measurable_npmLoss _ n hL _ hT θ.val
  have hmeas := measurableSet_le hf (measurable_const (a := (1 / 2 : ℝ)))
  have hsum := measureReal_add_measureReal_compl (μ := initializedObservationLaw θ.val 0) hmeas
  have hcompl : {z | f z ≤ 1 / 2}ᶜ = {z | 1 / 2 < f z} := by ext z; simp
  rw [hcompl, probReal_univ] at hsum
  -- Unfold the chosen witness and the local loss abbreviation `f` in the success event.
  change (1 / 2 : ℝ) ≤ (initializedObservationLaw θ.val 0).real {z | f z ≤ 1 / 2}
  linarith

end

end

end Papers.arxiv_1902_03223
