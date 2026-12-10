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

public import Papers.arxiv_1902_03223.DiscreteWindow
public import Mathlib.Algebra.Order.Group.MinMax

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A clipped terminal ramp on the integer observation times

The ramp reaches one at the terminal observation, is zero before the rounded
window, and changes by at most the reciprocal real duration at each step.
No real interval is substituted for the number of integer observations.
-/

namespace Papers.arxiv_1902_03223

public section

/-- A terminal linear ramp, clipped at zero, at the integer observation index `t`. -/
noncomputable def terminalRamp (T : ℕ) (duration : ℝ) (t : ℕ) : ℝ :=
  max 0 (1 - ((T - 1 - t : ℕ) : ℝ) / duration)

theorem terminalRamp_nonneg (T : ℕ) (duration : ℝ) (t : ℕ) :
    0 ≤ terminalRamp T duration t := le_max_left _ _

/-- The ramp stays in the closed unit interval. -/
theorem terminalRamp_le_one (T : ℕ) {duration : ℝ} (hd : 0 < duration) (t : ℕ) :
    terminalRamp T duration t ≤ 1 := by
  unfold terminalRamp
  apply max_le (by norm_num)
  have h : 0 ≤ ((T - 1 - t : ℕ) : ℝ) / duration := by positivity
  linarith

/-- The final observation has the full packing separation. -/
theorem terminalRamp_terminal (T : ℕ) (duration : ℝ) :
    terminalRamp T duration (T - 1) = 1 := by
  simp [terminalRamp]

/-- Before the actual rounded terminal window the signal is exactly at the anchor. -/
theorem terminalRamp_eq_zero (T : ℕ) {duration : ℝ} (hd : 0 < duration)
    {t : ℕ} (ht : t < T - ⌈duration⌉₊) : terminalRamp T duration t = 0 := by
  have hn : ⌈duration⌉₊ ≤ T - 1 - t := by omega
  have hcast : duration ≤ ((T - 1 - t : ℕ) : ℝ) :=
    (Nat.le_ceil duration).trans (by exact_mod_cast hn)
  have hdiv : 1 ≤ ((T - 1 - t : ℕ) : ℝ) / duration :=
    (le_div_iff₀ hd).mpr (by simpa using hcast)
  exact max_eq_left (by linarith)

/-- Consecutive observed ramp values differ by at most the reciprocal duration. -/
theorem terminalRamp_step (T : ℕ) {duration : ℝ} (hd : 0 < duration)
    {t u : ℕ} (hu : u < T) (htu : t + 1 = u) :
    |terminalRamp T duration u - terminalRamp T duration t| ≤ 1 / duration := by
  have hage : T - 1 - t = (T - 1 - u) + 1 := by omega
  have hraw :
      (1 - ((T - 1 - u : ℕ) : ℝ) / duration) -
        (1 - ((T - 1 - t : ℕ) : ℝ) / duration) = 1 / duration := by
    rw [hage, Nat.cast_add, Nat.cast_one]
    ring
  have h := abs_max_sub_max_le_abs
    (1 - ((T - 1 - u : ℕ) : ℝ) / duration)
    (1 - ((T - 1 - t : ℕ) : ℝ) / duration) (0 : ℝ)
  unfold terminalRamp
  rw [max_comm (0 : ℝ) (1 - ((T - 1 - u : ℕ) : ℝ) / duration),
    max_comm (0 : ℝ) (1 - ((T - 1 - t : ℕ) : ℝ) / duration)]
  simpa only [hraw, abs_of_pos (one_div_pos.mpr hd)] using h

end

end Papers.arxiv_1902_03223
