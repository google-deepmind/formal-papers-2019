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

public import Papers.arxiv_1902_03223.GaussianLowerBound
public import Papers.arxiv_1902_03223.LowerBoundRates

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalization of the genuine Gaussian information budget

These algebraic and packing-cardinality bridges connect the exact Gaussian path
likelihood to the corrected scalar rate, retaining the extra rounding term.
-/

namespace Papers.arxiv_1902_03223

public section

/-- The stationary separation is positive for positive sample size and noise scale. -/
theorem stationaryTolerance_pos (T : ℕ) (hT : 0 < T) {b : ℝ} (hb : 0 < b) :
    0 < stationaryTolerance T b := by
  have hTreal : (0 : ℝ) < T := by exact_mod_cast hT
  have hsqrt : 0 < Real.sqrt (b / T) := Real.sqrt_pos.mpr (div_pos hb hTreal)
  rw [stationaryTolerance_def]
  positivity

/-- The stationary separation is uniformly inside the chart radius. -/
theorem stationaryTolerance_le_hundredth (T : ℕ) (b : ℝ) :
    stationaryTolerance T b ≤ 1 / 100 := by
  rw [stationaryTolerance_def]
  have h := mul_le_mul_of_nonneg_left (min_le_left 1 (Real.sqrt (b / T)))
    (by norm_num : (0 : ℝ) ≤ 1 / 100)
  simpa only [mul_one] using h

/-- The corrected drift information budget fits the actual exponential packing. -/
theorem driftGaussian_information_fits {p m N : ℕ} {g b : ℝ}
    (hN : 2 ^ m ≤ N) (hpm : p ≤ 2 * m) (hg : 0 < g) (hb : 0 < b)
    (hregime : g ^ 2 ≤ b) :
    ((p : ℝ) / 2) *
      (6 * driftTolerance g b ^ 3 / (g * b) + driftTolerance g b ^ 2 / b) ≤
      Real.log N / 4 := by
  apply normalized_information_le_log_packing hN hpm
  · have hs := (driftTolerance_pos hg hb).le
    positivity
  · rw [← roundedGaussianBudget_def]
    exact roundedGaussianBudget_le_tenth hg hb hregime

/-- The stationary information budget fits the same genuine exponential packing. -/
theorem stationaryGaussian_information_fits {p m N T : ℕ} {b : ℝ}
    (hN : 2 ^ m ≤ N) (hpm : p ≤ 2 * m) (hT : 1 ≤ T) (hb : 0 < b) :
    ((p : ℝ) / 2) * ((T : ℝ) * stationaryTolerance T b ^ 2 / b) ≤
      Real.log N / 4 := by
  apply normalized_information_le_log_packing hN hpm
  · positivity
  · rw [← stationaryGaussianBudget_def]
    exact stationaryGaussianBudget_le_tenth T hT hb

/-- The physical noise scale in Theorem 1 is positive on its nondegenerate domain. -/
theorem pca_noise_scale_pos (p : ℕ) (hp : 0 < p) {δ σ : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) :
    0 < (p : ℝ) * σ ^ 2 * (σ ^ 2 + δ) / δ ^ 2 := by
  have hpreal : (0 : ℝ) < p := by exact_mod_cast hp
  positivity

/-- Algebraic normalization of the rounded-window KL bound, with all denominators
guarded and the quadratic rounding contribution preserved. -/
theorem drift_information_normalize (p : ℕ) (hp : 0 < p) {δ σ g ε : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hg : 0 < g) :
    (δ ^ 2 / (4 * σ ^ 2 * (σ ^ 2 + δ))) * (2 * ε ^ 2 * (6 * ε / g + 1)) =
      ((p : ℝ) / 2) *
        (6 * ε ^ 3 / (g * ((p : ℝ) * σ ^ 2 * (σ ^ 2 + δ) / δ ^ 2)) +
          ε ^ 2 / ((p : ℝ) * σ ^ 2 * (σ ^ 2 + δ) / δ ^ 2)) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hδ0 := hδ.ne'
  have hσ0 := hσ.ne'
  have hg0 := hg.ne'
  have had : σ ^ 2 + δ ≠ 0 := ne_of_gt (by positivity)
  field_simp
  ring

/-- The stationary full-path KL bound has the same normalized noise scale. -/
theorem stationary_information_normalize (p T : ℕ) (hp : 0 < p) {δ σ ε : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) :
    (δ ^ 2 / (4 * σ ^ 2 * (σ ^ 2 + δ))) * ((T : ℝ) * (2 * ε ^ 2)) =
      ((p : ℝ) / 2) *
        ((T : ℝ) * ε ^ 2 / ((p : ℝ) * σ ^ 2 * (σ ^ 2 + δ) / δ ^ 2)) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hδ0 := hδ.ne'
  have hσ0 := hσ.ne'
  have had : σ ^ 2 + δ ≠ 0 := ne_of_gt (by positivity)
  field_simp
  ring

end

end Papers.arxiv_1902_03223
