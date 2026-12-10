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

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import PaperLib.Analysis.Real.CardanoCubic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar budgets for the corrected lower-bound proof

The Gaussian budget retains both the cubic term and the quadratic rounding term.
The short-window comparison is separated from the probability construction that supplies
a lower bound proportional to the drift ratio.
-/

namespace Papers.arxiv_1902_03223

public section

/-- The normalized rate in Theorem 1, with a genuine real cube root. -/
noncomputable def lowerBoundRate (T : ℕ) (g b : ℝ) : ℝ :=
  min 1 (Real.signedCbrt (g * b) + Real.sqrt (b / T))

/-- A small universal separation for the drift-limited Gaussian packing. -/
noncomputable def driftTolerance (g b : ℝ) : ℝ :=
  (1 / 100 : ℝ) * min 1 (Real.signedCbrt (g * b))

/-- A small universal separation for the stationary Gaussian packing. -/
noncomputable def stationaryTolerance (T : ℕ) (b : ℝ) : ℝ :=
  (1 / 100 : ℝ) * min 1 (Real.sqrt (b / T))

/-- The KL-to-log-packing-size budget after preserving the rounding term. -/
noncomputable def roundedGaussianBudget (g b s : ℝ) : ℝ :=
  (36 / Real.log (3 / 2)) * (6 * s ^ 3 / (g * b) + s ^ 2 / b)

/-- The stationary Gaussian KL-to-log-packing-size budget. -/
noncomputable def stationaryGaussianBudget (T : ℕ) (b s : ℝ) : ℝ :=
  (36 / Real.log (3 / 2)) * ((T : ℝ) * s ^ 2 / b)

theorem lowerBoundRate_def (T : ℕ) (g b : ℝ) :
    lowerBoundRate T g b = min 1 (Real.signedCbrt (g * b) + Real.sqrt (b / T)) := by rfl

theorem driftTolerance_def (g b : ℝ) :
    driftTolerance g b = (1 / 100 : ℝ) * min 1 (Real.signedCbrt (g * b)) := by rfl

theorem stationaryTolerance_def (T : ℕ) (b : ℝ) :
    stationaryTolerance T b = (1 / 100 : ℝ) * min 1 (Real.sqrt (b / T)) := by rfl

theorem roundedGaussianBudget_def (g b s : ℝ) :
    roundedGaussianBudget g b s =
      (36 / Real.log (3 / 2)) * (6 * s ^ 3 / (g * b) + s ^ 2 / b) := by rfl

theorem stationaryGaussianBudget_def (T : ℕ) (b s : ℝ) :
    stationaryGaussianBudget T b s = (36 / Real.log (3 / 2)) * ((T : ℝ) * s ^ 2 / b) :=
  by rfl

/-- On the source's nonnegative domain, this cube root is exactly the real one-third power. -/
theorem driftRate_eq_rpow {g b : ℝ} (hg : 0 ≤ g) (hb : 0 ≤ b) :
    Real.signedCbrt (g * b) = g ^ ((1 : ℝ) / 3) * b ^ ((1 : ℝ) / 3) := by
  rw [Real.signedCbrt_mul, Real.signedCbrt_of_nonneg hg, Real.signedCbrt_of_nonneg hb]

/-- The separation is positive for positive normalized noise and drift. -/
theorem driftTolerance_pos {g b : ℝ} (hg : 0 < g) (hb : 0 < b) :
    0 < driftTolerance g b := by
  have hr : 0 < Real.signedCbrt (g * b) :=
    Real.signedCbrt_pos_iff.mpr (mul_pos hg hb)
  unfold driftTolerance
  positivity

/-- The separation stays in the small-radius packing domain. -/
theorem driftTolerance_le_hundredth (g b : ℝ) :
    driftTolerance g b ≤ 1 / 100 := by
  unfold driftTolerance
  have h := mul_le_mul_of_nonneg_left
    (min_le_left 1 (Real.signedCbrt (g * b))) (by norm_num : (0 : ℝ) ≤ 1 / 100)
  simpa only [mul_one] using h

/-- The cubic part of the Gaussian budget is controlled by the cube-root separation. -/
theorem driftTolerance_cube_le {g b : ℝ} (hg : 0 ≤ g) (hb : 0 ≤ b) :
    driftTolerance g b ^ 3 ≤ (1 / 100 : ℝ) ^ 3 * (g * b) := by
  have hr : 0 ≤ Real.signedCbrt (g * b) :=
    Real.signedCbrt_nonneg_iff.mpr (mul_nonneg hg hb)
  have hmin : 0 ≤ min 1 (Real.signedCbrt (g * b)) := le_min (by norm_num) hr
  have hp := pow_le_pow_left₀ hmin (min_le_right 1 (Real.signedCbrt (g * b))) 3
  rw [Real.signedCbrt_pow_three] at hp
  unfold driftTolerance
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hp (by norm_num)

/-- In the long-window regime, the square of the cube root is bounded by normalized noise. -/
theorem driftRoot_sq_le_noise {g b : ℝ} (hregime : g ^ 2 ≤ b) :
    Real.signedCbrt (g * b) ^ 2 ≤ b := by
  have hmul := mul_le_mul_of_nonneg_right hregime (sq_nonneg b)
  calc
    Real.signedCbrt (g * b) ^ 2 = Real.signedCbrt ((g * b) ^ 2) :=
      (Real.signedCbrt_pow (g * b) 2).symm
    _ ≤ Real.signedCbrt (b ^ 3) := Real.strictMono_signedCbrt.monotone (by nlinarith)
    _ = b := Real.signedCbrt_cube b

/-- The extra quadratic term from integer rounding is bounded in the long-window regime. -/
theorem driftTolerance_sq_le {g b : ℝ} (hg : 0 ≤ g) (hb : 0 ≤ b)
    (hregime : g ^ 2 ≤ b) :
    driftTolerance g b ^ 2 ≤ (1 / 100 : ℝ) ^ 2 * b := by
  have hr : 0 ≤ Real.signedCbrt (g * b) :=
    Real.signedCbrt_nonneg_iff.mpr (mul_nonneg hg hb)
  have hmin : 0 ≤ min 1 (Real.signedCbrt (g * b)) := le_min (by norm_num) hr
  have hp := pow_le_pow_left₀ hmin (min_le_right 1 (Real.signedCbrt (g * b))) 2
  have hsq := hp.trans (driftRoot_sq_le_noise hregime)
  unfold driftTolerance
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hsq (by norm_num)

/-- An elementary logarithm lower bound suffices for the explicit Fano constant. -/
theorem log_three_halves_lower : (1 / 3 : ℝ) ≤ Real.log (3 / 2) := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
  norm_num at h ⊢
  exact h

/-- The Gaussian normalization constant is finite and bounded. -/
theorem gaussianBudget_factor_le : 36 / Real.log (3 / 2) ≤ (108 : ℝ) := by
  have hpos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  apply (div_le_iff₀ hpos).mpr
  nlinarith [log_three_halves_lower]

/-- Both terms of the corrected Gaussian budget fit inside the source's Fano threshold. -/
theorem roundedGaussianBudget_le_tenth {g b : ℝ} (hg : 0 < g) (hb : 0 < b)
    (hregime : g ^ 2 ≤ b) :
    roundedGaussianBudget g b (driftTolerance g b) ≤ 1 / 10 := by
  have hs := (driftTolerance_pos hg hb).le
  have hc := driftTolerance_cube_le hg.le hb.le
  have hq := driftTolerance_sq_le hg.le hb.le hregime
  have h1 : 6 * driftTolerance g b ^ 3 / (g * b) ≤
      6 * (1 / 100 : ℝ) ^ 3 := by
    apply (div_le_iff₀ (mul_pos hg hb)).mpr
    nlinarith
  have h2 : driftTolerance g b ^ 2 / b ≤ (1 / 100 : ℝ) ^ 2 :=
    (div_le_iff₀ hb).mpr hq
  unfold roundedGaussianBudget
  calc
    (36 / Real.log (3 / 2)) *
        (6 * driftTolerance g b ^ 3 / (g * b) + driftTolerance g b ^ 2 / b)
      ≤ 108 * (6 * (1 / 100 : ℝ) ^ 3 + (1 / 100 : ℝ) ^ 2) := by
        apply mul_le_mul gaussianBudget_factor_le (add_le_add h1 h2)
        · positivity
        · norm_num
    _ ≤ 1 / 10 := by norm_num

/-- Squaring the stationary separation preserves the finite-sample budget. -/
theorem stationaryTolerance_sq_le (T : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    stationaryTolerance T b ^ 2 ≤ (1 / 100 : ℝ) ^ 2 * (b / T) := by
  have hr := Real.sqrt_nonneg (b / T)
  have hmin : 0 ≤ min 1 (Real.sqrt (b / T)) := le_min (by norm_num) hr
  have hp := pow_le_pow_left₀ hmin (min_le_right 1 (Real.sqrt (b / T))) 2
  rw [Real.sq_sqrt (div_nonneg hb (Nat.cast_nonneg T))] at hp
  unfold stationaryTolerance
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hp (by norm_num)

/-- The stationary packing also fits inside the source's Fano threshold. -/
theorem stationaryGaussianBudget_le_tenth (T : ℕ) (hT : 1 ≤ T)
    {b : ℝ} (hb : 0 < b) :
    stationaryGaussianBudget T b (stationaryTolerance T b) ≤ 1 / 10 := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hs := stationaryTolerance_sq_le T hb.le
  have hm := mul_le_mul_of_nonneg_left hs hTpos.le
  have heq : (T : ℝ) * ((1 / 100 : ℝ) ^ 2 * (b / T)) =
      (1 / 100 : ℝ) ^ 2 * b := by
    field_simp
  have hq : (T : ℝ) * stationaryTolerance T b ^ 2 / b ≤ (1 / 100 : ℝ) ^ 2 := by
    apply (div_le_iff₀ hb).mpr
    rw [heq] at hm
    exact hm
  unfold stationaryGaussianBudget
  calc
    (36 / Real.log (3 / 2)) * ((T : ℝ) * stationaryTolerance T b ^ 2 / b)
      ≤ 108 * (1 / 100 : ℝ) ^ 2 := by
        apply mul_le_mul gaussianBudget_factor_le hq
        · positivity
        · norm_num
    _ ≤ 1 / 10 := by norm_num

/-- The desired rate is no larger than twice the drift ratio in the short-window regime. -/
theorem lowerBoundRate_le_twice_drift (T : ℕ) (hT : 1 ≤ T)
    {g b : ℝ} (hg : 0 ≤ g) (_hb : 0 ≤ b) (hregime : b ≤ g ^ 2) :
    lowerBoundRate T g b ≤ 2 * g := by
  have hTreal : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := lt_of_lt_of_le (by norm_num) hTreal
  have hc : g * b ≤ g ^ 3 := by
    have h := mul_le_mul_of_nonneg_left hregime hg
    nlinarith
  have hr : Real.signedCbrt (g * b) ≤ g := by
    calc
      Real.signedCbrt (g * b) ≤ Real.signedCbrt (g ^ 3) :=
        Real.strictMono_signedCbrt.monotone hc
      _ = g := Real.signedCbrt_cube g
  have hdiv : b / T ≤ g ^ 2 := by
    apply (div_le_iff₀ hTpos).mpr
    have h := mul_le_mul_of_nonneg_left hTreal (sq_nonneg g)
    nlinarith
  have hroot : Real.sqrt (b / T) ≤ g := (Real.sqrt_le_iff).mpr ⟨hg, hdiv⟩
  have hmin := min_le_right 1 (Real.signedCbrt (g * b) + Real.sqrt (b / T))
  unfold lowerBoundRate
  linarith

/-- A two-point lower bound of g/8 supplies the target rate with constant 1/16. -/
theorem shortWindow_rate_comparison (T : ℕ) (hT : 1 ≤ T)
    {g b : ℝ} (hg : 0 ≤ g) (hb : 0 ≤ b) (hregime : b ≤ g ^ 2) :
    lowerBoundRate T g b / 16 ≤ g / 8 := by
  have h := lowerBoundRate_le_twice_drift T hT hg hb hregime
  linarith

/-- Separate stationary and drift lower bounds combine into the saturated sum rate. -/
theorem saturated_sum_le_twice_max {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min 1 (a + b) ≤ 2 * max (min 1 a) (min 1 b) := by
  have hsum : min 1 (a + b) ≤ min 1 a + min 1 b := by
    by_cases ha1 : a ≤ 1
    · by_cases hb1 : b ≤ 1
      · rw [min_eq_right ha1, min_eq_right hb1]
        exact min_le_right _ _
      · rw [min_eq_left (le_of_not_ge hb1), min_eq_right ha1]
        exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_left (le_of_not_ge ha1)]
      have hbmin : 0 ≤ min 1 b := le_min (by norm_num) hb
      exact (min_le_left _ _).trans (by linarith)
  have hleft := le_max_left (min 1 a) (min 1 b)
  have hright := le_max_right (min 1 a) (min 1 b)
  linarith

/-- A positive, nondegenerate witness for the long-window scalar regime. -/
theorem longWindow_witness :
    (0 : ℝ) < 1 / 2 ∧ (0 : ℝ) < 1 ∧ (1 / 2 : ℝ) ^ 2 ≤ 1 ∧
      roundedGaussianBudget (1 / 2) 1 (driftTolerance (1 / 2) 1) ≤ 1 / 10 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  exact roundedGaussianBudget_le_tenth (by norm_num) (by norm_num) (by norm_num)

end

end Papers.arxiv_1902_03223
