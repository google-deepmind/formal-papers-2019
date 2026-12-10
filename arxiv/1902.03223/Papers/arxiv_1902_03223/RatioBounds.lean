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

public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar amplification inequalities for Robust Streaming PCA

This module proves all three parts of Lemma 17 of arXiv:1902.03223v4 under the
standing assumptions of Appendix E. The variable `noise` denotes the paper's `σ²`.
In parts (ii) and (iii), `a` denotes `s_k(M)` and only `δ + noise ≤ a` is assumed.
-/

namespace Papers.arxiv_1902_03223

public section

/-- The gap and tolerance are positive; noise and drift may vanish. These are the
standing inequalities of Appendix E.1 and (29), extended to their valid endpoints. -/
structure AmplificationRegime (δ noise Λ ε η : ℝ) : Prop where
  gap_pos : 0 < δ
  noise_nonneg : 0 ≤ noise
  epsilon_pos : 0 < ε
  eta_nonneg : 0 ≤ η
  epsilon_eq : ε = 4 * Λ / δ
  budget_le : Λ ≤ δ / 16
  drift_le : η ≤ ε / 5
  gap_noise : (12 / 17 : ℝ) * noise ≤ δ

namespace AmplificationRegime

variable {δ noise Λ ε η : ℝ} (h : AmplificationRegime δ noise Λ ε η)

include h

/-- The perturbation budget expressed without division by the spectral gap. -/
theorem budget_eq : Λ = δ * ε / 4 := by
  have he := (eq_div_iff h.gap_pos.ne').mp h.epsilon_eq
  nlinarith

/-- The standing positive tolerance forces a positive perturbation budget. -/
theorem budget_pos : 0 < Λ := by
  rw [h.budget_eq]
  exact div_pos (mul_pos h.gap_pos h.epsilon_pos) (by norm_num)

/-- The tolerance is at most one quarter. -/
theorem epsilon_le : ε ≤ 1 / 4 := by
  have hb := h.budget_le
  rw [h.budget_eq] at hb
  nlinarith [h.gap_pos]

/-- The combined post-drift tolerance is bounded by six fifths of the tolerance. -/
theorem combined_le : ε + η ≤ (6 / 5 : ℝ) * ε := by
  linarith [h.drift_le]

/-- The combined tolerance is at most three tenths. -/
theorem combined_le_three_tenths : ε + η ≤ 3 / 10 := by
  linarith [h.combined_le, h.epsilon_le]

/-- The noise-to-gap relation without division. -/
theorem noise_le : noise ≤ (17 / 12 : ℝ) * δ := by
  linarith [h.gap_noise]

/-- The tolerance square root is positive. -/
theorem sqrt_epsilon_pos : 0 < Real.sqrt (1 - ε ^ 2) := by
  apply Real.sqrt_pos.mpr
  nlinarith [h.epsilon_le, h.epsilon_pos]

/-- The combined-tolerance square root is positive. -/
theorem sqrt_combined_pos : 0 < Real.sqrt (1 - (ε + η) ^ 2) := by
  apply Real.sqrt_pos.mpr
  nlinarith [h.combined_le_three_tenths, h.epsilon_pos, h.eta_nonneg]

/-- A rational lower bound for the cosine of the combined tolerance. -/
theorem sqrt_combined_lower : (19 / 20 : ℝ) ≤ Real.sqrt (1 - (ε + η) ^ 2) := by
  have hp := h.sqrt_combined_pos
  have hs := Real.sq_sqrt (by
    nlinarith [h.combined_le_three_tenths, h.epsilon_pos, h.eta_nonneg] :
    0 ≤ 1 - (ε + η) ^ 2)
  nlinarith [h.combined_le_three_tenths, h.epsilon_pos, h.eta_nonneg]

/-- The tolerance cosine is at most one. -/
theorem sqrt_epsilon_le_one : Real.sqrt (1 - ε ^ 2) ≤ 1 := by
  have hs := Real.sq_sqrt (by
    nlinarith [h.epsilon_le, h.epsilon_pos] : 0 ≤ 1 - ε ^ 2)
  nlinarith [Real.sqrt_nonneg (1 - ε ^ 2), sq_nonneg ε]

/-- The combined-tolerance cosine is at most one. -/
theorem sqrt_combined_le_one : Real.sqrt (1 - (ε + η) ^ 2) ≤ 1 := by
  have hs := Real.sq_sqrt (by
    nlinarith [h.combined_le_three_tenths, h.epsilon_pos, h.eta_nonneg] :
    0 ≤ 1 - (ε + η) ^ 2)
  nlinarith [Real.sqrt_nonneg (1 - (ε + η) ^ 2), sq_nonneg (ε + η)]

/-- Dividing the budget by the tolerance recovers one quarter of the gap. -/
theorem budget_div_epsilon : Λ / ε = δ / 4 := by
  rw [h.budget_eq]
  field_simp [h.epsilon_pos.ne']

/-- Any positive denominator at least the tolerance bounds this budget ratio. -/
theorem budget_div_le {x : ℝ} (hx : ε ≤ x) (hxpos : 0 < x) : Λ / x ≤ δ / 4 := by
  apply (div_le_iff₀ hxpos).mpr
  rw [h.budget_eq]
  have hm := mul_le_mul_of_nonneg_left hx h.gap_pos.le
  nlinarith

private theorem angular_margin :
    (ε + η) * Real.sqrt (1 - ε ^ 2) <
      (13 / 10 : ℝ) * ε * Real.sqrt (1 - (ε + η) ^ 2) := by
  have hleft := mul_le_mul_of_nonneg_left h.sqrt_epsilon_le_one
    (by linarith [h.epsilon_pos, h.eta_nonneg] : 0 ≤ ε + η)
  have hright := mul_le_mul_of_nonneg_right h.sqrt_combined_lower h.epsilon_pos.le
  nlinarith [h.combined_le, h.epsilon_pos]

end AmplificationRegime

/-- The exact net amplification factor from Lemma 17(i). -/
noncomputable def amplificationGain (δ noise Λ ε η : ℝ) : ℝ :=
  (1 - (ε + η) ^ 2) *
    (δ + noise - Λ / Real.sqrt (1 - (ε + η) ^ 2)) / (noise + Λ)

/-- Lemma 17(i): the printed decimal is the exact rational `904 / 625`. -/
theorem amplificationGain_lower {δ noise Λ ε η : ℝ}
    (h : AmplificationRegime δ noise Λ ε η) :
    (904 / 625 : ℝ) ≤ amplificationGain δ noise Λ ε η := by
  let q := Real.sqrt (1 - (ε + η) ^ 2)
  have hqpos : 0 < q := h.sqrt_combined_pos
  have hqle : q ≤ 1 := h.sqrt_combined_le_one
  have hrad : 0 ≤ 1 - (ε + η) ^ 2 := by
    nlinarith [h.combined_le_three_tenths, h.epsilon_pos, h.eta_nonneg]
  have hqsq : q ^ 2 = 1 - (ε + η) ^ 2 := Real.sq_sqrt hrad
  have hqlo : (95393 / 100000 : ℝ) ≤ q := by
    nlinarith [h.combined_le_three_tenths, h.epsilon_pos, h.eta_nonneg]
  have hpoly : 0 ≤ 116 * q ^ 2 - 3 * q - 71 * (904 / 625 : ℝ) := by
    have hp := mul_nonneg (sub_nonneg.mpr hqlo)
      (by linarith : 0 ≤ 116 * (q + (95393 / 100000 : ℝ)) - 3)
    nlinarith
  have hb := mul_le_mul_of_nonneg_left h.budget_le
    (by linarith : 0 ≤ q + (904 / 625 : ℝ))
  have hn := mul_le_mul_of_nonneg_right h.noise_le
    (by nlinarith : 0 ≤ (904 / 625 : ℝ) - q ^ 2)
  have hd := mul_nonneg h.gap_pos.le hpoly
  have hmarg : (904 / 625 : ℝ) * (noise + Λ) ≤ q ^ 2 * (δ + noise) - q * Λ := by
    nlinarith
  have hden : 0 < noise + Λ := add_pos_of_nonneg_of_pos h.noise_nonneg h.budget_pos
  -- Unfold the amplification gain and name its combined-tolerance square root `q`.
  change (904 / 625 : ℝ) ≤
    (1 - (ε + η) ^ 2) * (δ + noise - Λ / q) / (noise + Λ)
  rw [← hqsq]
  apply (le_div_iff₀ hden).mpr
  calc
    (904 / 625 : ℝ) * (noise + Λ) ≤ q ^ 2 * (δ + noise) - q * Λ := hmarg
    _ = q ^ 2 * (δ + noise - Λ / q) := by field_simp [hqpos.ne']

/-- Lemma 17(i): the gain is strictly larger than the reciprocal of `0.7`. -/
theorem amplificationGain_gt_ten_sevenths {δ noise Λ ε η : ℝ}
    (h : AmplificationRegime δ noise Λ ε η) :
    (10 / 7 : ℝ) < amplificationGain δ noise Λ ε η := by
  have hb := amplificationGain_lower h
  norm_num at *
  linarith

/-- Lemma 17(i): the inverse gain contracts strictly faster than `0.7`. -/
theorem amplificationGain_inv_lt {δ noise Λ ε η : ℝ}
    (h : AmplificationRegime δ noise Λ ε η) :
    (amplificationGain δ noise Λ ε η)⁻¹ < 7 / 10 := by
  have hb := amplificationGain_gt_ten_sevenths h
  have hp : 0 < amplificationGain δ noise Λ ε η := by linarith
  rw [inv_eq_one_div]
  apply (div_lt_iff₀ hp).mpr
  linarith

/-- Lemma 17(ii), first comparison, retaining `a ≥ δ + noise`. -/
theorem complement_ratio_comparison {δ noise Λ ε η a : ℝ}
    (h : AmplificationRegime δ noise Λ ε η) (ha : δ + noise ≤ a) :
    ε / Real.sqrt (1 - ε ^ 2) *
        (((3 / 4 : ℝ) * a + (1 / 4 : ℝ) * noise) /
          ((1 / 4 : ℝ) * a + (3 / 4 : ℝ) * noise)) ≤
      ε / Real.sqrt (1 - ε ^ 2) *
        ((a - Λ / ε) / (noise + Λ / Real.sqrt (1 - ε ^ 2))) := by
  have hav : 0 < a := by linarith [h.gap_pos, h.noise_nonneg]
  have hvpos := h.sqrt_epsilon_pos
  have hvlo : ε ≤ Real.sqrt (1 - ε ^ 2) := by
    have hs := Real.sq_sqrt (by nlinarith [h.epsilon_le, h.epsilon_pos] : 0 ≤ 1 - ε ^ 2)
    nlinarith [h.epsilon_le, h.epsilon_pos]
  have hquot := h.budget_div_le hvlo hvpos
  have hd1 : 0 < (1 / 4 : ℝ) * a + (3 / 4 : ℝ) * noise := by
    linarith [h.noise_nonneg]
  have hd2 : 0 < noise + Λ / Real.sqrt (1 - ε ^ 2) :=
    add_pos_of_nonneg_of_pos h.noise_nonneg (div_pos h.budget_pos hvpos)
  apply mul_le_mul_of_nonneg_left _ (div_pos h.epsilon_pos hvpos).le
  apply (div_le_div_iff₀ hd1 hd2).mpr
  rw [h.budget_div_epsilon]
  have hm := mul_le_mul_of_nonneg_left hquot
    (by linarith [h.noise_nonneg] : 0 ≤ (3 / 4 : ℝ) * a + (1 / 4 : ℝ) * noise)
  have hg := mul_nonneg (by linarith [h.noise_nonneg] : 0 ≤ a + noise)
    (by linarith : 0 ≤ a - noise - δ)
  nlinarith

/-- Lemma 17(ii), strict margin beyond the post-drift tangent. -/
theorem complement_ratio_margin {δ noise Λ ε η a : ℝ}
    (h : AmplificationRegime δ noise Λ ε η) (ha : δ + noise ≤ a) :
    (ε + η) / Real.sqrt (1 - (ε + η) ^ 2) <
      ε / Real.sqrt (1 - ε ^ 2) *
        (((3 / 4 : ℝ) * a + (1 / 4 : ℝ) * noise) /
          ((1 / 4 : ℝ) * a + (3 / 4 : ℝ) * noise)) := by
  have hav : 0 < a := by linarith [h.gap_pos, h.noise_nonneg]
  have hden : 0 < (1 / 4 : ℝ) * a + (3 / 4 : ℝ) * noise := by
    linarith [h.noise_nonneg]
  have hratio : (13 / 10 : ℝ) ≤
      ((3 / 4 : ℝ) * a + (1 / 4 : ℝ) * noise) /
        ((1 / 4 : ℝ) * a + (3 / 4 : ℝ) * noise) := by
    apply (le_div_iff₀ hden).mpr
    linarith [h.gap_noise]
  calc
    (ε + η) / Real.sqrt (1 - (ε + η) ^ 2) <
        ((13 / 10 : ℝ) * ε) / Real.sqrt (1 - ε ^ 2) :=
      (div_lt_div_iff₀ h.sqrt_combined_pos h.sqrt_epsilon_pos).mpr h.angular_margin
    _ = ε / Real.sqrt (1 - ε ^ 2) * (13 / 10 : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hratio
      (div_pos h.epsilon_pos h.sqrt_epsilon_pos).le

/-- Lemma 17(iii): signal amplification tightens the angular tolerance. -/
theorem signal_ratio_margin {δ noise Λ ε η a : ℝ}
    (h : AmplificationRegime δ noise Λ ε η) (ha : δ + noise ≤ a) :
    Real.sqrt (1 - ε ^ 2) / ε <
      ((a - Λ / Real.sqrt (1 - (ε + η) ^ 2)) / (noise + Λ / (ε + η))) *
        (Real.sqrt (1 - (ε + η) ^ 2) / (ε + η)) := by
  have hrpos : 0 < ε + η := add_pos_of_pos_of_nonneg h.epsilon_pos h.eta_nonneg
  have hr : ε ≤ ε + η := by linarith [h.eta_nonneg]
  have hq : ε ≤ Real.sqrt (1 - (ε + η) ^ 2) := by
    linarith [h.epsilon_le, h.sqrt_combined_lower]
  have hbr := h.budget_div_le hr hrpos
  have hbq := h.budget_div_le hq h.sqrt_combined_pos
  have hden : 0 < noise + Λ / (ε + η) :=
    add_pos_of_nonneg_of_pos h.noise_nonneg (div_pos h.budget_pos hrpos)
  have hratio : (13 / 10 : ℝ) ≤
      (a - Λ / Real.sqrt (1 - (ε + η) ^ 2)) / (noise + Λ / (ε + η)) := by
    apply (le_div_iff₀ hden).mpr
    linarith [h.gap_noise]
  calc
    Real.sqrt (1 - ε ^ 2) / ε <
        ((13 / 10 : ℝ) * Real.sqrt (1 - (ε + η) ^ 2)) / (ε + η) := by
      apply (div_lt_div_iff₀ h.epsilon_pos hrpos).mpr
      nlinarith [h.angular_margin]
    _ = (13 / 10 : ℝ) * (Real.sqrt (1 - (ε + η) ^ 2) / (ε + η)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hratio
      (div_pos h.sqrt_combined_pos hrpos).le

/-- The signal floor used in Proposition 19 is strictly positive. -/
theorem signal_floor_pos {δ noise Λ ε η : ℝ}
    (h : AmplificationRegime δ noise Λ ε η) :
    0 < Real.sqrt (1 - (ε + η) ^ 2) * (δ + noise) - Λ := by
  have hlower := mul_le_mul_of_nonneg_right h.sqrt_combined_lower
    (add_pos_of_pos_of_nonneg h.gap_pos h.noise_nonneg).le
  linarith [h.budget_le, h.gap_pos, h.noise_nonneg]

/-- Denominator-free form of Lemma 17(iii), for the genuine vector cone argument. -/
theorem signal_cross_margin {δ noise Λ ε η a : ℝ}
    (h : AmplificationRegime δ noise Λ ε η) (ha : δ + noise ≤ a) :
    (noise * (ε + η) + Λ) * Real.sqrt (1 - ε ^ 2) <
      (a * Real.sqrt (1 - (ε + η) ^ 2) - Λ) * ε := by
  have hr : 0 < ε + η := add_pos_of_pos_of_nonneg h.epsilon_pos h.eta_nonneg
  have hden : 0 < noise * (ε + η) + Λ :=
    add_pos_of_nonneg_of_pos (mul_nonneg h.noise_nonneg hr.le) h.budget_pos
  have hden' : 0 < noise + Λ / (ε + η) :=
    add_pos_of_nonneg_of_pos h.noise_nonneg (div_pos h.budget_pos hr)
  have hquot :
      ((a - Λ / Real.sqrt (1 - (ε + η) ^ 2)) / (noise + Λ / (ε + η))) *
          (Real.sqrt (1 - (ε + η) ^ 2) / (ε + η)) =
        (a * Real.sqrt (1 - (ε + η) ^ 2) - Λ) / (noise * (ε + η) + Λ) := by
    field_simp [h.sqrt_combined_pos.ne', hr.ne', hden.ne', hden'.ne']
  have hmargin := signal_ratio_margin h ha
  rw [hquot] at hmargin
  have hcross := (div_lt_div_iff₀ h.epsilon_pos hden).mp hmargin
  nlinarith

/-- Denominator-free form of Lemma 17(ii), used for the complement preimage. -/
theorem complement_cross_margin {δ noise Λ ε η a : ℝ}
    (h : AmplificationRegime δ noise Λ ε η) (ha : δ + noise ≤ a) :
    (noise * Real.sqrt (1 - ε ^ 2) + Λ) * (ε + η) <
      (a * ε - Λ) * Real.sqrt (1 - (ε + η) ^ 2) := by
  have hden : 0 < noise * Real.sqrt (1 - ε ^ 2) + Λ :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg h.noise_nonneg h.sqrt_epsilon_pos.le) h.budget_pos
  have hden' : 0 < noise + Λ / Real.sqrt (1 - ε ^ 2) :=
    add_pos_of_nonneg_of_pos h.noise_nonneg (div_pos h.budget_pos h.sqrt_epsilon_pos)
  have hquot :
      ε / Real.sqrt (1 - ε ^ 2) *
          ((a - Λ / ε) / (noise + Λ / Real.sqrt (1 - ε ^ 2))) =
        (a * ε - Λ) / (noise * Real.sqrt (1 - ε ^ 2) + Λ) := by
    field_simp [h.sqrt_epsilon_pos.ne', h.epsilon_pos.ne', hden.ne', hden'.ne']
  have hmargin := (complement_ratio_margin h ha).trans_le (complement_ratio_comparison h ha)
  rw [hquot] at hmargin
  have hcross := (div_lt_div_iff₀ h.sqrt_combined_pos hden).mp hmargin
  nlinarith

/-- The source's net gain is exactly the signal floor divided by the complement
ceiling; this connects Lemma 17 to the two actual matrix-product bounds. -/
theorem amplificationGain_eq_floor_div_ceiling {δ noise Λ ε η : ℝ}
    (h : AmplificationRegime δ noise Λ ε η) :
    amplificationGain δ noise Λ ε η =
      (Real.sqrt (1 - (ε + η) ^ 2) * (δ + noise) - Λ) /
        ((noise + Λ) / Real.sqrt (1 - (ε + η) ^ 2)) := by
  let q := Real.sqrt (1 - (ε + η) ^ 2)
  have hq : q ≠ 0 := h.sqrt_combined_pos.ne'
  have hden : noise + Λ ≠ 0 := (add_pos_of_nonneg_of_pos h.noise_nonneg h.budget_pos).ne'
  have hsq : 1 - (ε + η) ^ 2 = q ^ 2 :=
    (Real.sq_sqrt (by nlinarith [h.combined_le_three_tenths,
      h.epsilon_pos, h.eta_nonneg] : 0 ≤ 1 - (ε + η) ^ 2)).symm
  -- Unfold the amplification gain and use the local square root `q` on both sides.
  change (1 - (ε + η) ^ 2) * (δ + noise - Λ / q) / (noise + Λ) =
    (q * (δ + noise) - Λ) / ((noise + Λ) / q)
  rw [hsq]
  field_simp [hq, hden]

/-- A positive joint witness for every standing scalar assumption in Appendix E. -/
theorem amplificationRegime_witness :
    AmplificationRegime 1 1 (1 / 16) (1 / 4) (1 / 20) := by
  constructor <;> norm_num

/-- Zero observation noise and a stationary subspace satisfy the same amplification
inequalities; positivity of the tolerance still supplies a positive budget. -/
theorem amplificationRegime_zero_noise_drift_witness :
    AmplificationRegime 1 0 (1 / 16) (1 / 4) 0 := by
  constructor <;> norm_num

end

end Papers.arxiv_1902_03223
