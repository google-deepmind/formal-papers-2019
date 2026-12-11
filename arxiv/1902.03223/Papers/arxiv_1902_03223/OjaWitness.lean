/-
Copyright (c) 2026 Minchan Jeong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1902_03223.OjaTheoremFive
public import Papers.arxiv_1902_03223.NPMWitness
public import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bienstock, Minchan Jeong, Apurv
   Shukla, Se-Young Yun, "Robust Streaming PCA", arXiv:1902.03223 (v4),
   https://arxiv.org/abs/1902.03223. Original paper copyright (c) 2019 the author(s), licensed
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Nonvacuous finite Oja instances

The witness uses the actual stationary unit spike and admissible i.i.d. atomic
noise with `κ = 2`, rather than shrinking the sub-Gaussian parameter below the
unit-variance constraint. Along `T = n²`, `B = n`, `Γ = 1/n²`, the finite stochastic
budget and the initialization contribution both tend to zero.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- Exact retained bias in the unit-spike witness family. -/
theorem ojaWitness_bias_formula (K : ℝ) (n : ℕ) :
    ojaBiasScale 3 1 (n ^ 2) K 2 1 1 0 =
      2 * (Real.sqrt (2 * (K * 2) ^ 4) * Real.sqrt (1 / (6 * (n : ℝ) ^ 6)) +
        1 / (6 * (n : ℝ) ^ 6)) := by
  norm_num [ojaBiasScale_def, ojaTruncationBias_def, Nat.cast_pow, ← pow_mul]

/-- The actual finite truncation bias vanishes along increasing horizons. -/
theorem tendsto_ojaWitness_bias (K : ℝ) :
    Tendsto (fun n : ℕ ↦ ojaBiasScale 3 1 (n ^ 2) K 2 1 1 0) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [pow_zero] using tendsto_log_pow_nat_div 0
  have hd : Tendsto (fun n : ℕ ↦ 1 / (6 * (n : ℝ) ^ 6)) atTop (𝓝 0) := by
    convert (hinv.pow 6).const_mul (1 / 6) using 1
    · funext n
      simp [div_eq_mul_inv, mul_comm]
    · norm_num
  have h := ((hd.sqrt.const_mul (Real.sqrt (2 * (K * 2) ^ 4))).add hd).const_mul 2
  simp only [Real.sqrt_zero, mul_zero, zero_add] at h
  simpa only [ojaWitness_bias_formula] using h

/-- Exact centered norm bound on the genuine unit-spike witness family. -/
theorem ojaWitness_centeredNorm_formula (K : ℝ) (n : ℕ) (hn : 0 < n) :
    ojaCenteredNormScale 3 1 (n ^ 2) K 2 1 1 0 =
      96 * Real.log (n : ℝ) +
        (24 * Real.log 6 + 1 + ojaBiasScale 3 1 (n ^ 2) K 2 1 1 0) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hlog6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  rw [ojaCenteredNormScale_def, truncationRadius_def]
  simp only [Nat.cast_ofNat]
  rw [npmWitness_log_level n hn,
    mul_pow, Real.sq_sqrt (by positivity)]
  norm_num only [Nat.cast_ofNat, one_mul, mul_one, zero_pow, OfNat.ofNat_ne_zero,
    add_zero]
  ring

/-- The logarithm in the Oja product concentration for the same genuine horizon. -/
theorem ojaWitness_log_level (n : ℕ) (hn : 0 < n) :
    Real.log ((3 : ℝ) * ((n ^ 2 : ℕ) : ℝ) ^ 2) =
      Real.log 3 + 4 * Real.log (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Nat.cast_pow, show (3 : ℝ) * ((n : ℝ) ^ 2) ^ 2 = 3 * (n : ℝ) ^ 4 by ring,
    Real.log_mul (by norm_num) (pow_ne_zero 4 hn0), Real.log_pow]
  norm_num

private theorem tendsto_log_cubic_polynomial_div {u : ℕ → ℝ} {v : ℝ}
    (hu : Tendsto u atTop (𝓝 v)) (A C D : ℝ) :
    Tendsto (fun n : ℕ ↦ ((A * Real.log (n : ℝ) + u n) ^ 2 *
      (C * Real.log (n : ℝ) + D)) / n) atTop (𝓝 0) := by
  have h2 := ((hu.const_mul (2 * A * C)).add_const (A ^ 2 * D)).mul
    (tendsto_log_pow_nat_div 2)
  have h1 := ((hu.const_mul (2 * A * D)).add ((hu.pow 2).const_mul C)).mul
    (tendsto_log_pow_nat_div 1)
  have h0 := ((hu.pow 2).const_mul D).mul (tendsto_log_pow_nat_div 0)
  have h := ((((tendsto_log_pow_nat_div 3).const_mul (A ^ 2 * C)).add h2).add h1).add h0
  simp only [mul_zero, zero_add] at h
  apply h.congr
  intro n
  ring

/-- Despite the growing logarithmic truncation threshold, the actual variance scale
divided by the block size tends to zero. -/
theorem tendsto_ojaWitness_variance_ratio (K : ℝ) :
    Tendsto (fun n : ℕ ↦ ojaVarianceScale 3 1 (n ^ 2) K 2 1 1 0 / n) atTop (𝓝 0) := by
  let u (n : ℕ) := 24 * Real.log 6 + 1 + ojaBiasScale 3 1 (n ^ 2) K 2 1 1 0
  have hu : Tendsto u atTop (𝓝 (24 * Real.log 6 + 1)) := by
    simpa only [add_zero] using (tendsto_ojaWitness_bias K).const_add (24 * Real.log 6 + 1)
  have h := (tendsto_log_cubic_polynomial_div hu 96 4 (Real.log 3)).const_mul
    (2 * Real.exp 1 ^ 2)
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [ojaVarianceScale_def, ojaWitness_centeredNorm_formula K n hn]
  simp only [Nat.cast_ofNat]
  rw [ojaWitness_log_level n hn]
  dsimp only [u]
  ring

/-- The padded budget for the true Oja experiment tends to zero at `B=n,T=n²`. -/
theorem tendsto_ojaWitness_budget (K : ℝ) :
    Tendsto (fun n : ℕ ↦ ojaBudget 1 (ojaBiasScale 3 1 (n ^ 2) K 2 1 1 0)
      (ojaVarianceScale 3 1 (n ^ 2) K 2 1 1 0) (1 / (n : ℝ) ^ 2) n) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [pow_zero] using tendsto_log_pow_nat_div 0
  have hsum := (((tendsto_ojaWitness_variance_ratio K).sqrt.const_mul 2).add
    (hinv.const_mul 3)).add ((tendsto_ojaWitness_bias K).const_mul 2)
  have hbase := (tendsto_ojaWitness_bias K).const_add 1
  simp only [add_zero] at hbase
  have h := ((Real.continuous_exp.tendsto 1).comp hbase).mul hsum
  simp only [Real.sqrt_zero, mul_zero, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [ojaBudget_def]
  congr 1
  field_simp

/-- A concrete radius dominating the actual finite Oja theorem for the witness family. -/
def ojaWitnessRadius (K : ℝ) (n : ℕ) : ℝ :=
  let Λ := ojaBudget 1 (ojaBiasScale 3 1 (n ^ 2) K 2 1 1 0)
    (ojaVarianceScale 3 1 (n ^ 2) K 2 1 1 0) (1 / (n : ℝ) ^ 2) n
  4 * (Real.exp 1 * (4 * Λ + 2 / (n : ℝ) +
    6 * Real.exp 1 * (625 / 904 : ℝ) ^ n * (n : ℝ) ^ 2 * Real.sqrt 3) + Λ)

theorem ojaWitnessRadius_def (K : ℝ) (n : ℕ) :
    ojaWitnessRadius K n =
      let Λ := ojaBudget 1 (ojaBiasScale 3 1 (n ^ 2) K 2 1 1 0)
        (ojaVarianceScale 3 1 (n ^ 2) K 2 1 1 0) (1 / (n : ℝ) ^ 2) n
      4 * (Real.exp 1 * (4 * Λ + 2 / (n : ℝ) +
        6 * Real.exp 1 * (625 / 904 : ℝ) ^ n * (n : ℝ) ^ 2 * Real.sqrt 3) + Λ) := by rfl

/-- The full finite radius, including Gaussian initialization, tends to zero. -/
theorem tendsto_ojaWitness_radius (K : ℝ) :
    Tendsto (ojaWitnessRadius K) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [pow_zero] using tendsto_log_pow_nat_div 0
  have hgeo := tendsto_pow_const_mul_const_pow_of_lt_one 2
    (by norm_num : (0 : ℝ) ≤ 625 / 904) (by norm_num : (625 / 904 : ℝ) < 1)
  have h := (((((tendsto_ojaWitness_budget K).const_mul 4).add (hinv.const_mul 2)).add
    (hgeo.const_mul (6 * Real.exp 1 * Real.sqrt 3))).const_mul (Real.exp 1)).add
    (tendsto_ojaWitness_budget K)
  have h' := h.const_mul 4
  simp only [mul_zero, zero_add] at h'
  apply h'.congr
  intro n
  rw [ojaWitnessRadius_def]
  ring

end

end

end Papers.arxiv_1902_03223
