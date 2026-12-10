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

public import Papers.arxiv_1902_03223.LowerBoundRates
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact integer block choices for the upper bounds

The stochastic variance/logarithm scale is `v`. The real optimizer is rounded
up to an actual positive number of observations. Both the square-root stochastic
error and the rounding contribution to the drift error are retained explicitly.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

/-- The rounded block choice for balancing square-root concentration against linear drift. -/
def balancedBlockLength (v Γ : ℝ) : ℕ := ⌈Real.signedCbrt (Γ * v) / Γ⌉₊

theorem balancedBlockLength_def (v Γ : ℝ) :
    balancedBlockLength v Γ = ⌈Real.signedCbrt (Γ * v) / Γ⌉₊ := by rfl

/-- The logarithmic burn-in needed to absorb a prefactor while retaining a specified
geometric rate. The denominator is the logarithm of the ratio of the two rates. -/
theorem geometric_prefactor_absorbed {c q r : ℝ} (hc : 0 < c) (hq : 0 < q)
    (hratio : 1 < r / q) (L : ℕ)
    (hL : Real.log c / Real.log (r / q) ≤ (L : ℝ)) : c * q ^ L ≤ r ^ L := by
  have hratio0 : 0 < r / q := lt_trans zero_lt_one hratio
  have hlog : 0 < Real.log (r / q) := Real.log_pos hratio
  have hpower : c ≤ (r / q) ^ L := by
    apply (Real.log_le_log_iff hc (pow_pos hratio0 L)).mp
    rw [Real.log_pow]
    exact (div_le_iff₀ hlog).mp hL
  have h := mul_le_mul_of_nonneg_right hpower (pow_nonneg hq.le L)
  rwa [div_pow, div_mul_cancel₀ _ (pow_ne_zero L hq.ne')] at h

/-- The actual gain `904/625` has enough strict margin to absorb the Gaussian
initialization prefactor and leave the paper's `0.7^L` rate. -/
theorem npm_initialization_tail_absorbed {c : ℝ} (hc : 0 < c) (L : ℕ)
    (hL : Real.log c / Real.log ((7 / 10 : ℝ) * (904 / 625)) ≤ (L : ℝ)) :
    c * (625 / 904 : ℝ) ^ L ≤ (7 / 10 : ℝ) ^ L := by
  apply geometric_prefactor_absorbed hc (by norm_num) (by norm_num) L
  convert hL using 1
  congr 2
  norm_num

/-- Positive variance and drift yield a genuinely nonempty block. -/
theorem balancedBlockLength_pos {v Γ : ℝ} (hv : 0 < v) (hΓ : 0 < Γ) :
    0 < balancedBlockLength v Γ := by
  exact Nat.ceil_pos.mpr (div_pos (Real.signedCbrt_pos_iff.mpr (mul_pos hΓ hv)) hΓ)

/-- Exact lower and upper real bounds on the rounded block size. -/
theorem balancedBlockLength_bounds {v Γ : ℝ} (hv : 0 < v) (hΓ : 0 < Γ) :
    Real.signedCbrt (Γ * v) / Γ ≤ (balancedBlockLength v Γ : ℝ) ∧
      (balancedBlockLength v Γ : ℝ) < Real.signedCbrt (Γ * v) / Γ + 1 := by
  exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one
    (div_nonneg (Real.signedCbrt_nonneg_iff.mpr (mul_nonneg hΓ.le hv.le)) hΓ.le)⟩

/-- Rounding up can only improve the stochastic error. -/
theorem balancedBlockLength_sqrt_le {v Γ : ℝ} (hv : 0 < v) (hΓ : 0 < Γ) :
    Real.sqrt (v / balancedBlockLength v Γ) ≤ Real.signedCbrt (Γ * v) := by
  let r := Real.signedCbrt (Γ * v)
  have hr : 0 < r := Real.signedCbrt_pos_iff.mpr (mul_pos hΓ hv)
  have hB : 0 < (balancedBlockLength v Γ : ℝ) := by
    exact_mod_cast balancedBlockLength_pos hv hΓ
  have hc : r ^ 3 = Γ * v := Real.signedCbrt_pow_three _
  have hlen := (balancedBlockLength_bounds hv hΓ).1
  have hlarge : r ≤ (balancedBlockLength v Γ : ℝ) * Γ :=
    (div_le_iff₀ hΓ).mp hlen
  have hprod := mul_le_mul_of_nonneg_left hlarge (sq_nonneg r)
  have hvar : v ≤ r ^ 2 * (balancedBlockLength v Γ : ℝ) := by
    apply (mul_le_mul_iff_right₀ hΓ).mp
    nlinarith [hc]
  apply (Real.sqrt_le_left hr.le).mpr
  exact (div_le_iff₀ hB).mpr hvar

/-- The rounding cost in drift is at most one extra observation. -/
theorem balancedBlockLength_drift_le {v Γ : ℝ} (hv : 0 < v) (hΓ : 0 < Γ) :
    (balancedBlockLength v Γ : ℝ) * Γ ≤ Real.signedCbrt (Γ * v) + Γ := by
  have h := mul_le_mul_of_nonneg_right (balancedBlockLength_bounds hv hΓ).2.le hΓ.le
  simpa only [add_mul, div_mul_cancel₀ _ hΓ.ne', one_mul] using h

/-- The full stochastic-plus-drift budget with its explicit integer correction. -/
theorem balancedBlockLength_budget {v Γ C : ℝ} (hv : 0 < v) (hΓ : 0 < Γ)
    (hC : 0 ≤ C) :
    C * Real.sqrt (v / balancedBlockLength v Γ) +
        (balancedBlockLength v Γ : ℝ) * Γ / 2 ≤
      (C + 1 / 2) * Real.signedCbrt (Γ * v) + Γ / 2 := by
  have hs := mul_le_mul_of_nonneg_left (balancedBlockLength_sqrt_le hv hΓ) hC
  have hd := balancedBlockLength_drift_le hv hΓ
  linarith

/-- The real cube-root budget absorbs the extra observation in the nontrivial block regime. -/
theorem balancedBlockLength_budget_simplified {v Γ C : ℝ}
    (hv : 0 < v) (hΓ : 0 < Γ) (hC : 0 ≤ C) (hregime : Γ ^ 2 ≤ v) :
    C * Real.sqrt (v / balancedBlockLength v Γ) +
        (balancedBlockLength v Γ : ℝ) * Γ / 2 ≤
      (C + 1) * Real.signedCbrt (Γ * v) := by
  have hr : Γ ≤ Real.signedCbrt (Γ * v) := by
    calc
      Γ = Real.signedCbrt (Γ ^ 3) := (Real.signedCbrt_cube Γ).symm
      _ ≤ _ := Real.strictMono_signedCbrt.monotone (by nlinarith)
  have h := balancedBlockLength_budget hv hΓ hC
  nlinarith

/-- The block choice is at most twice the unrounded optimizer when it is at least one. -/
theorem balancedBlockLength_le_twice {v Γ : ℝ} (hv : 0 < v) (hΓ : 0 < Γ)
    (hregime : Γ ^ 2 ≤ v) :
    (balancedBlockLength v Γ : ℝ) ≤ 2 * (Real.signedCbrt (Γ * v) / Γ) := by
  have hr : Γ ≤ Real.signedCbrt (Γ * v) := by
    calc
      Γ = Real.signedCbrt (Γ ^ 3) := (Real.signedCbrt_cube Γ).symm
      _ ≤ _ := Real.strictMono_signedCbrt.monotone (by nlinarith)
  have hone : 1 ≤ Real.signedCbrt (Γ * v) / Γ := (le_div_iff₀ hΓ).mpr (by simpa)
  have h := (balancedBlockLength_bounds hv hΓ).2.le
  linarith

/-- In the nontrivial rounding regime, the block drift costs at most twice the cube root. -/
theorem balancedBlockLength_drift_le_twice {v Γ : ℝ} (hv : 0 < v) (hΓ : 0 < Γ)
    (hround : Γ ^ 2 ≤ v) :
    (balancedBlockLength v Γ : ℝ) * Γ ≤ 2 * Real.signedCbrt (Γ * v) := by
  have h := mul_le_mul_of_nonneg_right
    (balancedBlockLength_le_twice hv hΓ hround) hΓ.le
  simpa only [mul_assoc, div_mul_cancel₀ _ hΓ.ne'] using h

/-- Choosing the learning rate after the integer block gives an exact reciprocal relation. -/
theorem balancedBlockLength_reciprocal {v Γ : ℝ} (hv : 0 < v) (hΓ : 0 < Γ) :
    0 < (1 / (balancedBlockLength v Γ : ℝ)) ∧
      (1 / (balancedBlockLength v Γ : ℝ)) * balancedBlockLength v Γ = 1 := by
  have hB : 0 < (balancedBlockLength v Γ : ℝ) := by
    exact_mod_cast balancedBlockLength_pos hv hΓ
  exact ⟨one_div_pos.mpr hB, one_div_mul_cancel hB.ne'⟩

/-- An explicit scalar drift condition makes the rounded optimizer satisfy the
matrix Bernstein block-size condition. No concentration event is assumed. -/
theorem balancedBlockLength_bernstein_condition {v M q Γ : ℝ}
    (hv : 0 < v) (hq : 0 < q) (hΓ : 0 < Γ)
    (hregime : Γ ^ 2 * M ^ 6 * q ^ 2 ≤ v ^ 4) :
    M ^ 2 * q ≤ (balancedBlockLength (v * q) Γ : ℝ) * v := by
  let r := Real.signedCbrt (Γ * (v * q))
  have hr : 0 < r := Real.signedCbrt_pos_iff.mpr (mul_pos hΓ (mul_pos hv hq))
  have hcube : (Γ * M ^ 2 * q) ^ 3 ≤ (r * v) ^ 3 := by
    calc
      _ = (Γ ^ 2 * M ^ 6 * q ^ 2) * (Γ * q) := by ring
      _ ≤ v ^ 4 * (Γ * q) :=
        mul_le_mul_of_nonneg_right hregime (mul_nonneg hΓ.le hq.le)
      _ = (r * v) ^ 3 := by
        rw [mul_pow, show r ^ 3 = Γ * (v * q) from Real.signedCbrt_pow_three _]
        ring
  have hcmp : Γ * M ^ 2 * q ≤ r * v :=
    le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (mul_nonneg hr.le hv.le) hcube
  have hB : r ≤ (balancedBlockLength (v * q) Γ : ℝ) * Γ :=
    (div_le_iff₀ hΓ).mp (balancedBlockLength_bounds (mul_pos hv hq) hΓ).1
  have hBv := mul_le_mul_of_nonneg_right hB hv.le
  apply (mul_le_mul_iff_right₀ hΓ).mp
  nlinarith

/-- The NPM budget reserves three block-drift units, enough for the common
amplification theorem, and still has the source cube-root rate after rounding. -/
theorem balancedBlockLength_npm_budget {w Γ C : ℝ}
    (hw : 0 < w) (hΓ : 0 < Γ) (hC : 0 ≤ C) (hround : Γ ^ 2 ≤ w) :
    2 * C * Real.sqrt (w / balancedBlockLength w Γ) +
        3 * (balancedBlockLength w Γ : ℝ) * Γ ≤
      (2 * C + 6) * Real.signedCbrt (Γ * w) := by
  have hs := mul_le_mul_of_nonneg_left (balancedBlockLength_sqrt_le hw hΓ)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC)
  have hd := balancedBlockLength_drift_le_twice hw hΓ hround
  nlinarith

/-- An explicit cubic condition on the original scalar parameters discharges the
small-error amplification budget for the chosen integer block. -/
theorem balancedBlockLength_npm_budget_le {w Γ C δ : ℝ}
    (hw : 0 < w) (hΓ : 0 < Γ) (hC : 0 ≤ C) (hround : Γ ^ 2 ≤ w)
    (hsmall : Γ * w ≤ (δ / (16 * (2 * C + 6))) ^ 3) :
    2 * C * Real.sqrt (w / balancedBlockLength w Γ) +
        3 * (balancedBlockLength w Γ : ℝ) * Γ ≤ δ / 16 := by
  have hr : Real.signedCbrt (Γ * w) ≤ δ / (16 * (2 * C + 6)) := by
    simpa only [Real.signedCbrt_cube] using Real.strictMono_signedCbrt.monotone hsmall
  have hden : 0 < 16 * (2 * C + 6) := by positivity
  have hprod := (le_div_iff₀ hden).mp hr
  apply (balancedBlockLength_npm_budget hw hΓ hC hround).trans
  nlinarith

/-- The unprocessed suffix in a block algorithm has strictly fewer than `B` observations. -/
theorem blockRemainder_lt (T B : ℕ) (hB : 0 < B) : T - (T / B) * B < B := by
  have h := Nat.mod_add_div T B
  rw [Nat.mul_comm B (T / B)] at h
  have hm := Nat.mod_lt T hB
  omega

end

end

end Papers.arxiv_1902_03223
