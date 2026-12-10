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

public import Papers.arxiv_1902_03223.UpperBoundRates
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar estimates for balanced, continuously rotating witness families

The general model has independent drift and horizon. These auxiliary estimates concern only
the existence family `Γ = 1/n`, `T = n²`: the balanced integer block eventually fits inside
`n`, while the full observed rotation grows without bound.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open Filter
open scoped Topology

/-- Every fixed logarithmic power is negligible compared with the witness index. -/
theorem tendsto_log_pow_nat_div (j : ℕ) :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) ^ j / n) atTop (𝓝 0) := by
  simpa only [Function.comp_def, one_mul, add_zero] using
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 j one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))

/-- A logarithmic cubic with convergent lower-order coefficients is sublinear. -/
theorem tendsto_balanced_log_cubic_div {u : ℕ → ℝ} {v : ℝ}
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

/-- The confidence logarithm at the square horizon, with the exact dimension factor. -/
theorem squareHorizon_log_level (c : ℝ) (hc : 0 < c) (n : ℕ) (hn : 0 < n) :
    Real.log (c * ((n ^ 2 : ℕ) : ℝ) ^ 2) = Real.log c + 4 * Real.log (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Nat.cast_pow, show c * ((n : ℝ) ^ 2) ^ 2 = c * (n : ℝ) ^ 4 by ring,
    Real.log_mul hc.ne' (pow_ne_zero 4 hn0), Real.log_pow]
  norm_num

/-- A sublinear stochastic weight makes the exact rounded block at most `n`. -/
theorem balancedBlockLength_one_div_le {w : ℝ} {n : ℕ} (hn : 0 < n)
    (hw : w ≤ n) : balancedBlockLength w (1 / (n : ℝ)) ≤ n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hprod : 1 / (n : ℝ) * w ≤ 1 := by
    rw [one_div_mul_eq_div]
    exact (div_le_one hnR).mpr hw
  have hroot : Real.signedCbrt (1 / (n : ℝ) * w) ≤ 1 := by
    simpa only [Real.signedCbrt_cube] using
      Real.strictMono_signedCbrt.monotone
        (show 1 / (n : ℝ) * w ≤ (1 : ℝ) ^ 3 by simpa using hprod)
  rw [balancedBlockLength_def]
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 1 / (n : ℝ))).mpr
  convert hroot using 1; field_simp

/-- If the block is at most `n`, the square horizon has at least `n` complete blocks. -/
theorem square_div_ge_of_block_le {n B : ℕ} (hB : 0 < B) (hBn : B ≤ n) :
    n ≤ n ^ 2 / B := by
  apply (Nat.le_div_iff_mul_le hB).mpr
  simpa only [pow_two] using Nat.mul_le_mul_left n hBn

/-- The complete-block geometric tail is bounded by the simpler index tail. -/
theorem balanced_geometric_le {n B : ℕ} (hB : 0 < B) (hBn : B ≤ n) :
    (7 / 10 : ℝ) ^ (n ^ 2 / B) ≤ (7 / 10 : ℝ) ^ n := by
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (square_div_ge_of_block_le hB hBn)

/-- The logarithmic Gaussian burn-in is eventually below the witness index. -/
theorem eventually_squareHorizon_burnin (p k : ℕ) (hp : 0 < p) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop,
      Real.log (6 * Real.exp 1 * (n ^ 2 : ℕ) * Real.sqrt ((p : ℝ) * k)) /
        Real.log ((7 / 10 : ℝ) * (904 / 625)) ≤ (n : ℝ) := by
  let c := 6 * Real.exp 1 * Real.sqrt ((p : ℝ) * k)
  let d := Real.log ((7 / 10 : ℝ) * (904 / 625))
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hc : 0 < c := by dsimp only [c]; positivity
  have h := (((tendsto_log_pow_nat_div 0).const_mul (Real.log c)).add
    ((tendsto_log_pow_nat_div 1).const_mul 2)).div_const d
  simp only [pow_zero, pow_one, mul_zero, zero_add, zero_div] at h
  have hlim : Tendsto (fun n : ℕ ↦
      (Real.log (6 * Real.exp 1 * (n ^ 2 : ℕ) * Real.sqrt ((p : ℝ) * k)) / d) / n)
      atTop (𝓝 0) := by
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [show 6 * Real.exp 1 * (n ^ 2 : ℕ) * Real.sqrt ((p : ℝ) * k) =
      c * (n : ℝ) ^ 2 by dsimp only [c]; push_cast; ring,
      Real.log_mul hc.ne' (pow_ne_zero 2 hn0), Real.log_pow]
    ring
  filter_upwards [eventually_gt_atTop 0,
    hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with n hn hbound
  exact ((div_lt_one (by exact_mod_cast hn : (0 : ℝ) < n)).mp hbound).le

/-- The actual dimension-100 finite failure budget is eventually below one quarter. -/
theorem eventually_synthetic_failure_lt_quarter (c : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      c / ((n ^ 2 : ℕ) : ℝ) + Real.exp (-(100 : ℝ) / 2) < 1 / 4 := by
  have he : Real.exp (-(100 : ℝ) / 2) < 1 / 4 := by
    rw [show -(100 : ℝ) / 2 = -(50 : ℝ) by norm_num, Real.exp_neg, ← one_div]
    apply (div_lt_iff₀ (Real.exp_pos _)).mpr
    have h := Real.add_one_le_exp (50 : ℝ)
    linarith
  have hprob : Tendsto (fun n : ℕ ↦ c / ((n ^ 2 : ℕ) : ℝ) +
      Real.exp (-(100 : ℝ) / 2)) atTop (𝓝 (Real.exp (-(100 : ℝ) / 2))) := by
    simpa only [Nat.cast_pow, zero_add] using
      (tendsto_const_div_pow c 2 (by decide)).add_const (Real.exp (-(100 : ℝ) / 2))
  exact hprob.eventually_lt_const he

/-- Each member of the existence family has strictly positive drift. -/
theorem balancedWitness_drift_pos {n : ℕ} (hn : 2 ≤ n) : 0 < 1 / (n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  positivity

/-- The witness drift lies below its unit eigengap. -/
theorem balancedWitness_drift_lt_one {n : ℕ} (hn : 2 ≤ n) : 1 / (n : ℝ) < 1 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact (div_lt_one hnR).mpr (by exact_mod_cast (show 1 < n by omega))

/-- The observed accumulated rotation grows at least linearly in the witness index. -/
theorem balancedWitness_observed_rotation_lower {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) / 2 ≤ ((n ^ 2 - 1 : ℕ) : ℝ) * Real.arcsin (1 / (n : ℝ)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hΓ := balancedWitness_drift_pos hn
  have hΓlt := balancedWitness_drift_lt_one hn
  have hangle : 1 / (n : ℝ) ≤ Real.arcsin (1 / (n : ℝ)) := by
    have hs := Real.sin_le (Real.arcsin_nonneg.mpr hΓ.le)
    rwa [Real.sin_arcsin (by linarith) hΓlt.le] at hs
  have hcount : ((n ^ 2 - 1 : ℕ) : ℝ) = (n : ℝ) ^ 2 - 1 := by
    rw [Nat.cast_sub (by nlinarith : 1 ≤ n ^ 2), Nat.cast_pow, Nat.cast_one]
  rw [hcount]
  calc
    (n : ℝ) / 2 ≤ ((n : ℝ) ^ 2 - 1) / n :=
      (le_div_iff₀ hnR).mpr (by nlinarith)
    _ = ((n : ℝ) ^ 2 - 1) * (1 / n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hangle (by nlinarith)

end

end

end Papers.arxiv_1902_03223
