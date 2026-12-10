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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The integer active window in Appendix C

The observation count is kept integral. The real upper bound retains the additive one.
The sum lemmas apply to the actual last observations, including the terminal observation.
-/

namespace Papers.arxiv_1902_03223

public section

/-- Number of observed times in a terminal window of rounded duration. -/
noncomputable def roundedWindow (T : ℕ) (duration : ℝ) : ℕ :=
  min T ⌈duration⌉₊

/-- The source's duration, with the ceiling and horizon truncation preserved. -/
noncomputable def discreteWindow (T : ℕ) (s δ Γ : ℝ) : ℕ :=
  roundedWindow T (3 * s * δ / Γ)

/-- A rounded terminal window never exceeds the full observation horizon. -/
theorem roundedWindow_le_horizon (T : ℕ) (duration : ℝ) :
    roundedWindow T duration ≤ T :=
  Nat.min_le_left _ _

/-- The sharp integer count has a valid real upper bound with an additive one. -/
theorem roundedWindow_cast_upper_bound (T : ℕ) {duration : ℝ} (h : 0 ≤ duration) :
    (roundedWindow T duration : ℝ) ≤ min (T : ℝ) (duration + 1) := by
  have hT : (roundedWindow T duration : ℝ) ≤ T := by
    exact_mod_cast roundedWindow_le_horizon T duration
  have hceil : (roundedWindow T duration : ℝ) ≤ (⌈duration⌉₊ : ℝ) := by
    exact_mod_cast (Nat.min_le_right T ⌈duration⌉₊)
  exact le_min hT (hceil.trans (Nat.ceil_lt_add_one h).le)

/-- Equation (19)'s count coefficient with the rounding correction included. -/
theorem discreteWindow_cast_upper_bound (T : ℕ) {s δ Γ : ℝ}
    (hs : 0 ≤ s) (hδ : 0 ≤ δ) (hΓ : 0 < Γ) :
    (discreteWindow T s δ Γ : ℝ) ≤ min (T : ℝ) (3 * s * δ / Γ + 1) := by
  apply roundedWindow_cast_upper_bound
  positivity

/-- Nonnegative per-step bounds can be multiplied by the corrected count coefficient. -/
theorem discreteWindow_weighted_upper_bound (T : ℕ) {s δ Γ K : ℝ}
    (hs : 0 ≤ s) (hδ : 0 ≤ δ) (hΓ : 0 < Γ) (hK : 0 ≤ K) :
    (discreteWindow T s δ Γ : ℝ) * K ≤
      min (T : ℝ) (3 * s * δ / Γ + 1) * K :=
  mul_le_mul_of_nonneg_right (discreteWindow_cast_upper_bound T hs hδ hΓ) hK

/-- The number of integer observation indices in the terminal interval. -/
theorem terminalInterval_card (T n : ℕ) :
    (Finset.Ico (T - n) T).card = min T n := by
  rw [Nat.card_Ico]
  omega

/-- A sum over the rounded active interval is bounded by the corrected count times a bound. -/
theorem terminalInterval_sum_le (T : ℕ) {duration K : ℝ} (h : 0 ≤ duration)
    (hK : 0 ≤ K) (f : ℕ → ℝ)
    (hf : ∀ t ∈ Finset.Ico (T - ⌈duration⌉₊) T, f t ≤ K) :
    ∑ t ∈ Finset.Ico (T - ⌈duration⌉₊) T, f t ≤
      min (T : ℝ) (duration + 1) * K := by
  calc
    ∑ t ∈ Finset.Ico (T - ⌈duration⌉₊) T, f t
        ≤ ∑ _t ∈ Finset.Ico (T - ⌈duration⌉₊) T, K :=
      Finset.sum_le_sum hf
    _ = (roundedWindow T duration : ℝ) * K := by
      rw [Finset.sum_const, terminalInterval_card]
      simp only [nsmul_eq_mul, roundedWindow]
    _ ≤ min (T : ℝ) (duration + 1) * K :=
      mul_le_mul_of_nonneg_right (roundedWindow_cast_upper_bound T h) hK

/-- Full path sums with an identical initial segment obey the corrected active-window bound. -/
theorem fullPath_sum_le (T : ℕ) {duration K : ℝ} (h : 0 ≤ duration)
    (hK : 0 ≤ K) (f : ℕ → ℝ)
    (hzero : ∀ t < T - ⌈duration⌉₊, f t = 0)
    (hbound : ∀ t < T, f t ≤ K) :
    ∑ t ∈ Finset.range T, f t ≤ min (T : ℝ) (duration + 1) * K := by
  have heq :
      ∑ t ∈ Finset.Ico (T - ⌈duration⌉₊) T, f t = ∑ t ∈ Finset.range T, f t := by
    apply Finset.sum_subset
    · intro t ht
      exact Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2
    · intro t ht hnot
      apply hzero
      have ht' := Finset.mem_range.mp ht
      simp only [Finset.mem_Ico, not_and] at hnot
      omega
  rw [← heq]
  exact terminalInterval_sum_le T h hK f fun t ht ↦
    hbound t (Finset.mem_Ico.mp ht).2

/-- If the unrounded duration is at least one, the correction costs only a factor of two. -/
theorem roundedWindow_le_twice (T : ℕ) {duration : ℝ} (h : 1 ≤ duration) :
    (roundedWindow T duration : ℝ) ≤ 2 * duration := by
  have hc := roundedWindow_cast_upper_bound T (show 0 ≤ duration by linarith)
  have hm : min (T : ℝ) (duration + 1) ≤ duration + 1 := min_le_right _ _
  linarith

/-- A genuinely positive sub-unit duration still contributes one observation. -/
theorem roundedWindow_subunit (T : ℕ) (hT : 1 ≤ T) {duration : ℝ}
    (hpos : 0 < duration) (hle : duration ≤ 1) :
    roundedWindow T duration = 1 := by
  have hc : ⌈duration⌉₊ = 1 := by
    apply Nat.le_antisymm
    · exact Nat.ceil_le.mpr (by simpa using hle)
    · exact Nat.one_le_ceil_iff.mpr hpos
  simp [roundedWindow, hc, Nat.min_eq_right hT]

/-- Positive per-observation information cannot be upper-bounded by a sub-unit count. -/
theorem subunit_count_cannot_bound (T : ℕ) (hT : 1 ≤ T) {duration K : ℝ}
    (hpos : 0 < duration) (hlt : duration < 1) (hK : 0 < K) :
    duration * K < (roundedWindow T duration : ℝ) * K := by
  rw [roundedWindow_subunit T hT hpos hlt.le]
  norm_num
  nlinarith

/-- The numerical witness used to locate the discrepancy in equation (19). -/
theorem discreteWindow_example :
    discreteWindow 2 (1 / 12 : ℝ) 1 (1 / 2) = 1 := by
  unfold discreteWindow
  apply roundedWindow_subunit
  · norm_num
  · norm_num
  · norm_num

end

end Papers.arxiv_1902_03223
