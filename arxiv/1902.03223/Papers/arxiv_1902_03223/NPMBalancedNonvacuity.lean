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

public import Papers.arxiv_1902_03223.NPMRisk
public import Papers.arxiv_1902_03223.SyntheticRotation
public import Papers.arxiv_1902_03223.BalancedRegimeNonvacuity

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonvacuity of the balanced NPM theorem on continuously rotating signals

After choosing the universal constants, take the actual synthetic Gaussian model with
`p = 100`, `k = 5`, `δ = μ = 1`, `κ = 2`, `σ = 3/20`, and an arbitrarily large member of
`Γ = 1/n`, `T = n²`. Every finite premise is derived for the exact balanced integer block.
The general model and headline theorem retain independent drift and horizon.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

/-- The exact dimension-100 confidence level at the square horizon. -/
theorem npmSynthetic_log_level (n : ℕ) (hn : 0 < n) :
    Real.log (2 * (100 : ℝ) * ((n ^ 2 : ℕ) : ℝ) ^ 2) =
      Real.log 200 + 4 * Real.log (n : ℝ) := by
  simpa only [show (2 : ℝ) * 100 = 200 by norm_num] using
    squareHorizon_log_level 200 (by norm_num) n hn

/-- The maximum-norm scale grows logarithmically for the original synthetic parameters. -/
theorem npmSynthetic_maxNorm_formula (D K : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    npmMaxNormScale 100 5 (n ^ 2) D K 2 1 1 (3 / 20) =
      (2 * D * (29 * K ^ 2 + (409 / 400) / Real.log 2)) * Real.log (n : ℝ) := by
  have hn2 : 2 ≤ n ^ 2 := by nlinarith
  rw [npmMaxNormScale_def, max_eq_left hn2, Nat.cast_pow, Real.log_pow]
  norm_num
  ring

/-- The variance-confidence weight is sublinear in the witness index. -/
theorem tendsto_npmSynthetic_weight_div (K : ℝ) :
    Tendsto (fun n : ℕ ↦ npmVarianceScale 100 5 K 2 1 1 (3 / 20) *
      Real.log (2 * (100 : ℝ) * ((n ^ 2 : ℕ) : ℝ) ^ 2) / n) atTop (𝓝 0) := by
  let v := npmVarianceScale 100 5 K 2 1 1 (3 / 20)
  have h := ((tendsto_log_pow_nat_div 0).const_mul (v * Real.log 200)).add
    ((tendsto_log_pow_nat_div 1).const_mul (4 * v))
  simp only [mul_zero, zero_add, pow_zero, pow_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [npmSynthetic_log_level n hn]
  dsimp only [v]
  ring

/-- The exact Bernstein compatibility expression tends to zero. -/
theorem tendsto_npmSynthetic_bernstein_ratio (D K : ℝ) :
    Tendsto (fun n : ℕ ↦ (npmMaxNormScale 100 5 (n ^ 2) D K 2 1 1 (3 / 20)) ^ 3 *
      Real.log (2 * (100 : ℝ) * ((n ^ 2 : ℕ) : ℝ) ^ 2) / n) atTop (𝓝 0) := by
  let A := 2 * D * (29 * K ^ 2 + (409 / 400) / Real.log 2)
  have h := ((tendsto_log_pow_nat_div 3).const_mul (A ^ 3 * Real.log 200)).add
    ((tendsto_log_pow_nat_div 4).const_mul (4 * A ^ 3))
  simp only [mul_zero, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [npmSynthetic_maxNorm_formula D K n hn, npmSynthetic_log_level n (by omega)]
  dsimp only [A]
  ring

/-- The balanced statistical radius and geometric remainder both vanish. -/
theorem tendsto_npmSynthetic_balanced_radius (C K : ℝ) :
    Tendsto (fun n : ℕ ↦ (8 * C + 28) * Real.signedCbrt
      (1 / (n : ℝ) * (npmVarianceScale 100 5 K 2 1 1 (3 / 20) *
        Real.log (2 * (100 : ℝ) * ((n ^ 2 : ℕ) : ℝ) ^ 2))) +
          (7 / 10 : ℝ) ^ n) atTop (𝓝 0) := by
  have hw := tendsto_npmSynthetic_weight_div K
  have hr := (Real.continuous_signedCbrt.tendsto 0).comp hw
  have hg := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 7 / 10) (by norm_num : (7 / 10 : ℝ) < 1)
  have h := (hr.const_mul (8 * C + 28)).add hg
  simpa only [Function.comp_def, Real.signedCbrt_zero, mul_zero, zero_add,
    one_div_mul_eq_div] using h

/-- All balanced-block premises hold together on arbitrarily large actual synthetic models. -/
theorem eventually_npmSynthetic_balanced_regime (K C D : ℝ) (hK : 0 < K)
    (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop,
      let Γ := 1 / (n : ℝ)
      let v := npmVarianceScale 100 5 K 2 1 1 (3 / 20)
      let q := Real.log (2 * (100 : ℝ) * ((n ^ 2 : ℕ) : ℝ) ^ 2)
      let M := npmMaxNormScale 100 5 (n ^ 2) D K 2 1 1 (3 / 20)
      let B := balancedBlockLength (v * q) Γ
      2 ≤ n ∧ 0 < Γ ∧ Γ < 1 ∧ Γ ^ 2 ≤ v * q ∧
        Γ ^ 2 * M ^ 6 * q ^ 2 ≤ v ^ 4 ∧
        Γ * (v * q) ≤ (1 / (16 * (2 * C + 6))) ^ 3 ∧
        0 < B ∧ B ≤ n ∧ 0 < n ^ 2 / B ∧
        Real.log (6 * Real.exp 1 * (n ^ 2 : ℕ) * Real.sqrt ((100 : ℝ) * 5)) /
          Real.log ((7 / 10 : ℝ) * (904 / 625)) ≤ ((n ^ 2 / B : ℕ) : ℝ) ∧
        (8 * C + 28) * Real.signedCbrt (Γ * (v * q)) +
          (7 / 10 : ℝ) ^ (n ^ 2 / B) < 1 / 4 ∧
        2 / ((n ^ 2 : ℕ) : ℝ) + Real.exp (-(100 : ℝ) / 2) < 1 / 4 := by
  let v := npmVarianceScale 100 5 K 2 1 1 (3 / 20)
  have hv : 0 < v := npmVarianceScale_pos
    (by decide) hK (by norm_num) (by norm_num) (by norm_num)
  have hq0 : 0 < Real.log 200 := Real.log_pos (by norm_num)
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [pow_zero] using tendsto_log_pow_nat_div 0
  have hsq : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0)] using hinv.pow 2
  have hrnd := hsq.eventually_lt_const (mul_pos hv hq0)
  have hbernsq := (tendsto_npmSynthetic_bernstein_ratio D K).pow 2
  simp only [zero_pow (by decide : 2 ≠ 0)] at hbernsq
  have hbern := hbernsq.eventually_lt_const (pow_pos hv 4)
  have hsmall := (tendsto_npmSynthetic_weight_div K).eventually_lt_const
    (show (0 : ℝ) < (1 / (16 * (2 * C + 6))) ^ 3 by positivity)
  have hlinear := (tendsto_npmSynthetic_weight_div K).eventually_lt_const
    (by norm_num : (0 : ℝ) < 1)
  have herr := (tendsto_npmSynthetic_balanced_radius C K).eventually_lt_const
    (by norm_num : (0 : ℝ) < 1 / 4)
  filter_upwards [eventually_ge_atTop 2, hrnd, hbern, hsmall, hlinear, herr,
    eventually_squareHorizon_burnin 100 5 (by decide) (by decide),
    eventually_synthetic_failure_lt_quarter 2] with n hn hrnd hbern hsmall hlinear herr
      hburn hprob
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hΓ : 0 < 1 / (n : ℝ) := by positivity
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1.le
  have hq : 0 < Real.log (2 * (100 : ℝ) * ((n ^ 2 : ℕ) : ℝ) ^ 2) := by
    rw [npmSynthetic_log_level n (by omega)]
    linarith
  have hw : 0 < v * Real.log (2 * (100 : ℝ) * ((n ^ 2 : ℕ) : ℝ) ^ 2) :=
    mul_pos hv hq
  have hBn := balancedBlockLength_one_div_le (show 0 < n by omega)
    (le_of_lt ((div_lt_one hnR).mp hlinear))
  have hB := balancedBlockLength_pos hw hΓ
  have hnL := square_div_ge_of_block_le hB hBn
  refine ⟨hn, hΓ, (div_lt_one hnR).mpr hn1, ?_, ?_, ?_, hB, hBn,
    lt_of_lt_of_le (by omega : 0 < n) hnL, ?_, ?_, hprob⟩
  · rw [npmSynthetic_log_level n (by omega)]
    exact hrnd.le.trans (mul_le_mul_of_nonneg_left (by linarith) hv.le)
  · convert hbern.le using 1
    ring
  · simpa only [one_div_mul_eq_div] using hsmall.le
  · exact hburn.trans (by exact_mod_cast hnL)
  · exact lt_of_le_of_lt
      (add_le_add (le_refl _) (balanced_geometric_le hB hBn)) herr

/-- A direct nontrivial Theorem 3 guarantee on continuously rotating Gaussian models. -/
theorem exists_nonvacuous_balanced_npm_synthetic :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, ∃ (n : ℕ) (hn : 2 ≤ n), N ≤ n ∧
      let θ := syntheticRotationParameter (n ^ 2) (1 / (n : ℝ))
        (balancedWitness_drift_pos hn) (balancedWitness_drift_lt_one hn)
      let v := npmVarianceScale 100 5 K 2 1 1 (3 / 20)
      let q := Real.log (2 * (100 : ℝ) * ((n ^ 2 : ℕ) : ℝ) ^ 2)
      let B := balancedBlockLength (v * q) (1 / (n : ℝ))
      ∃ hL : 0 < n ^ 2 / B,
        (3 / 4 : ℝ) ≤ (initializedObservationLaw θ (3 / 20)).real {z |
          npmLoss (by decide : 5 ≤ 100) B hL (by norm_num : (0 : ℝ) < 1)
            (pow_pos (by omega : 0 < n) 2) θ z ≤ 1 / 4} := by
  obtain ⟨K, C, D, hK, hC, _hD, hmain⟩ := theoremThree
  refine ⟨K, hK, fun N ↦ ?_⟩
  obtain ⟨n, hnN, hreg⟩ := ((eventually_ge_atTop N).and
    (eventually_npmSynthetic_balanced_regime K C D hK hC)).exists
  rcases hreg with ⟨hn, hΓ, hΓlt, hrnd, hbern, hsmall, _hB, _hBn, hL, hburn,
    herr, hprob⟩
  refine ⟨n, hn, hnN, hL, ?_⟩
  let θ := syntheticRotationParameter (n ^ 2) (1 / (n : ℝ)) hΓ hΓlt
  have hT : 0 < n ^ 2 := pow_pos (by omega : 0 < n) 2
  have hgood := hmain (by decide : 0 < 5) (by decide : 5 < 100) hT
    (by norm_num) (by norm_num) hΓ (by norm_num) θ (3 / 20) (by norm_num)
    hrnd hbern hsmall hL hburn
  simp only [div_one, Nat.cast_ofNat] at hgood
  have hlarge : (3 / 4 : ℝ) ≤
      1 - 2 / ((n ^ 2 : ℕ) : ℝ) - Real.exp (-(100 : ℝ) / 2) := by linarith
  exact hlarge.trans (hgood.trans (measureReal_mono (fun _ hz ↦ hz.trans herr.le)))

/-- The expectation endpoint is nonvacuous on the same actual rotating Gaussian models. -/
theorem exists_nonvacuous_balanced_npm_expectation_synthetic :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, ∃ (n : ℕ) (hn : 2 ≤ n), N ≤ n ∧
      let θ := syntheticRotationParameter (n ^ 2) (1 / (n : ℝ))
        (balancedWitness_drift_pos hn) (balancedWitness_drift_lt_one hn)
      let v := npmVarianceScale 100 5 K 2 1 1 (3 / 20)
      let q := Real.log (2 * (100 : ℝ) * ((n ^ 2 : ℕ) : ℝ) ^ 2)
      let B := balancedBlockLength (v * q) (1 / (n : ℝ))
      ∃ hL : 0 < n ^ 2 / B,
        let f := npmLoss (by decide : 5 ≤ 100) B hL (by norm_num : (0 : ℝ) < 1)
          (pow_pos (by omega : 0 < n) 2) θ
        Integrable f (initializedObservationLaw θ (3 / 20)) ∧
          (∫ z, f z ∂initializedObservationLaw θ (3 / 20)) < 1 / 2 := by
  obtain ⟨K, C, D, hK, hC, _hD, hmain⟩ := theoremThree_expectation
  refine ⟨K, hK, fun N ↦ ?_⟩
  obtain ⟨n, hnN, hreg⟩ := ((eventually_ge_atTop N).and
    (eventually_npmSynthetic_balanced_regime K C D hK hC)).exists
  rcases hreg with ⟨hn, hΓ, hΓlt, hrnd, hbern, hsmall, _hB, _hBn, hL, hburn,
    herr, hprob⟩
  refine ⟨n, hn, hnN, hL, ?_⟩
  let θ := syntheticRotationParameter (n ^ 2) (1 / (n : ℝ)) hΓ hΓlt
  have hT : 0 < n ^ 2 := pow_pos (by omega : 0 < n) 2
  have hbound := hmain (by decide : 0 < 5) (by decide : 5 < 100) hT
    (by norm_num) (by norm_num) hΓ (by norm_num) θ (3 / 20) (by norm_num)
    hrnd hbern hsmall hL hburn
  simp only [div_one, Nat.cast_ofNat] at hbound
  refine ⟨integrable_npmLoss (by decide) _ hL (by norm_num) hT θ (3 / 20), ?_⟩
  exact lt_of_le_of_lt hbound (by linarith)

end

end

end Papers.arxiv_1902_03223
