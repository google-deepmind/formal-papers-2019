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

public import Papers.arxiv_1902_03223.OjaTheoremFive
public import Papers.arxiv_1902_03223.SyntheticRotation
public import Papers.arxiv_1902_03223.BalancedRegimeNonvacuity

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonvacuity of balanced Oja on continuously rotating Gaussian signals

The original experimental dimensions and positive observation noise give actual admissible
models. For arbitrary fixed theorem constants, the existence family `Γ = 1/n`, `T = n²`
satisfies all finite conditions together at the exact balanced integer block. The general
signal model keeps its drift and horizon independent.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

/-- The synthetic unit eigengap exceeds the powered-gap threshold. -/
theorem synthetic_oja_gap : Real.log (29 / 17 : ℝ) < 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 29 / 17)
  linarith

/-- The exact finite conditioning bias for the original synthetic parameters. -/
theorem ojaSynthetic_bias_formula (K : ℝ) (n : ℕ) :
    ojaBiasScale 100 5 (n ^ 2) K 2 1 1 (3 / 20) =
      2 * (Real.sqrt (2 * (K * 2) ^ 4 * (29 / 4 : ℝ) ^ 2) *
        Real.sqrt (1 / (200 * (n : ℝ) ^ 6)) +
          (1 / (200 * (n : ℝ) ^ 6)) * (409 / 400)) := by
  norm_num [ojaBiasScale_def, ojaTruncationBias_def, Nat.cast_pow, ← pow_mul]

/-- The retained bias is a fixed combination of inverse cubic and sixth powers. -/
theorem ojaSynthetic_bias_inverse_formula (K : ℝ) (n : ℕ) :
    ojaBiasScale 100 5 (n ^ 2) K 2 1 1 (3 / 20) =
      (2 * Real.sqrt (2 * (K * 2) ^ 4 * (29 / 4 : ℝ) ^ 2) / Real.sqrt 200) *
        (1 / (n : ℝ)) ^ 3 + (409 / 40000) * (1 / (n : ℝ)) ^ 6 := by
  have hs : Real.sqrt (1 / (200 * (n : ℝ) ^ 6)) =
      (1 / Real.sqrt 200) * (1 / (n : ℝ)) ^ 3 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_mul (by norm_num),
      show (n : ℝ) ^ 6 = ((n : ℝ) ^ 3) ^ 2 by ring,
      Real.sqrt_sq (pow_nonneg (Nat.cast_nonneg n) 3)]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_pow, one_mul]
    ring
  rw [ojaSynthetic_bias_formula, hs]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_pow, one_mul]
  ring

/-- The bias tends to zero on the actual square-horizon Gaussian family. -/
theorem tendsto_ojaSynthetic_bias (K : ℝ) :
    Tendsto (fun n : ℕ ↦ ojaBiasScale 100 5 (n ^ 2) K 2 1 1 (3 / 20))
      atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [pow_zero] using tendsto_log_pow_nat_div 0
  have h := ((hinv.pow 3).const_mul
    (2 * Real.sqrt (2 * (K * 2) ^ 4 * (29 / 4 : ℝ) ^ 2) / Real.sqrt 200)).add
      ((hinv.pow 6).const_mul (409 / 40000))
  simp only [zero_pow (by decide : (3 : ℕ) ≠ 0), zero_pow (by decide : (6 : ℕ) ≠ 0),
    mul_zero, zero_add] at h
  simpa only [ojaSynthetic_bias_inverse_formula] using h

/-- The bias is smaller even than the per-step drift for sufficiently large indices. -/
theorem eventually_ojaSynthetic_bias_le_drift (K : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      ojaBiasScale 100 5 (n ^ 2) K 2 1 1 (3 / 20) ≤ 1 / (n : ℝ) := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [pow_zero] using tendsto_log_pow_nat_div 0
  have h := ((hinv.pow 2).const_mul
    (2 * Real.sqrt (2 * (K * 2) ^ 4 * (29 / 4 : ℝ) ^ 2) / Real.sqrt 200)).add
      ((hinv.pow 5).const_mul (409 / 40000))
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_pow (by decide : (5 : ℕ) ≠ 0),
    mul_zero, zero_add] at h
  have hlim : Tendsto (fun n : ℕ ↦
      ojaBiasScale 100 5 (n ^ 2) K 2 1 1 (3 / 20) * n) atTop (𝓝 0) := by
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have h200 : Real.sqrt 200 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [ojaSynthetic_bias_inverse_formula]
    field_simp
  filter_upwards [eventually_gt_atTop 0,
    hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with n hn hb
  exact (le_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mpr hb.le

/-- The exact centered norm is logarithmic, with the finite bias retained. -/
theorem ojaSynthetic_centeredNorm_formula (K : ℝ) (n : ℕ) (hn : 0 < n) :
    ojaCenteredNormScale 100 5 (n ^ 2) K 2 1 1 (3 / 20) =
      3272 * Real.log (n : ℝ) + (818 * Real.log 200 + 409 / 400 +
        ojaBiasScale 100 5 (n ^ 2) K 2 1 1 (3 / 20)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hlog200 : 0 ≤ Real.log 200 := Real.log_nonneg (by norm_num)
  rw [ojaCenteredNormScale_def, truncationRadius_def]
  norm_num only [Nat.cast_ofNat]
  rw [squareHorizon_log_level 200 (by norm_num) n hn,
    mul_pow, Real.sq_sqrt (by positivity)]
  norm_num only [one_mul, mul_one]
  ring

/-- A fixed positive lower bound on the genuine Oja stochastic weight. -/
theorem ojaSynthetic_variance_lower (K : ℝ) (n : ℕ) (hn : 0 < n) :
    2 * Real.exp 1 ^ 2 * Real.log 100 ≤
      ojaVarianceScale 100 5 (n ^ 2) K 2 1 1 (3 / 20) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hb : 0 ≤ ojaBiasScale 100 5 (n ^ 2) K 2 1 1 (3 / 20) := by
    rw [ojaBiasScale_def]
    exact ojaTruncationBias_nonneg (by norm_num) 100 (n ^ 2)
  have hM : 1 ≤ ojaCenteredNormScale 100 5 (n ^ 2) K 2 1 1 (3 / 20) := by
    rw [ojaSynthetic_centeredNorm_formula K n hn]
    have hlog200 : 0 ≤ Real.log 200 := Real.log_nonneg (by norm_num)
    nlinarith
  have hq : Real.log 100 ≤ Real.log ((100 : ℝ) * ((n ^ 2 : ℕ) : ℝ) ^ 2) := by
    rw [squareHorizon_log_level 100 (by norm_num) n hn]
    linarith
  have hM2 : 1 ≤ ojaCenteredNormScale 100 5 (n ^ 2) K 2 1 1 (3 / 20) ^ 2 := by
    nlinarith
  rw [ojaVarianceScale_def]
  have hfirst := mul_le_mul_of_nonneg_left hM2
    (by positivity : (0 : ℝ) ≤ 2 * Real.exp 1 ^ 2)
  simpa only [mul_one, Nat.cast_ofNat] using mul_le_mul hfirst hq
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 100)) (by positivity)

/-- The exact Oja weight is sublinear, despite logarithmic coordinate truncation. -/
theorem tendsto_ojaSynthetic_weight_div (K : ℝ) :
    Tendsto (fun n : ℕ ↦ ojaVarianceScale 100 5 (n ^ 2) K 2 1 1 (3 / 20) / n)
      atTop (𝓝 0) := by
  let u (n : ℕ) := 818 * Real.log 200 + 409 / 400 +
    ojaBiasScale 100 5 (n ^ 2) K 2 1 1 (3 / 20)
  have hu : Tendsto u atTop (𝓝 (818 * Real.log 200 + 409 / 400)) := by
    simpa only [add_zero] using
      (tendsto_ojaSynthetic_bias K).const_add (818 * Real.log 200 + 409 / 400)
  have h := (tendsto_balanced_log_cubic_div hu 3272 4 (Real.log 100)).const_mul
    (2 * Real.exp 1 ^ 2)
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [ojaVarianceScale_def, ojaSynthetic_centeredNorm_formula K n hn]
  norm_num only [Nat.cast_ofNat]
  rw [squareHorizon_log_level 100 (by norm_num) n hn]
  dsimp only [u]
  ring

/-- The varying exponential bias coefficient still permits the exact cubic smallness bound. -/
theorem eventually_ojaSynthetic_exponential_smallness (K : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      (1 / (n : ℝ)) * ojaVarianceScale 100 5 (n ^ 2) K 2 1 1 (3 / 20) ≤
        (1 / (160 * Real.exp (409 / 400 +
          ojaBiasScale 100 5 (n ^ 2) K 2 1 1 (3 / 20)))) ^ 3 := by
  have hb : Tendsto (fun n : ℕ ↦ 409 / 400 +
      ojaBiasScale 100 5 (n ^ 2) K 2 1 1 (3 / 20)) atTop (𝓝 (409 / 400)) := by
    simpa only [add_zero] using (tendsto_ojaSynthetic_bias K).const_add (409 / 400)
  have he := ((Real.continuous_exp.tendsto (409 / 400)).comp hb).const_mul 160
  have h := (tendsto_ojaSynthetic_weight_div K).mul (he.pow 3)
  simp only [zero_mul] at h
  filter_upwards [h.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with n hn
  rw [div_pow, one_pow]
  apply (le_div_iff₀ (by positivity)).mpr
  simpa only [one_div_mul_eq_div, Function.comp_def] using hn.le

/-- The complete balanced Oja radius vanishes on the actual synthetic family. -/
theorem tendsto_ojaSynthetic_balanced_radius (K : ℝ) :
    Tendsto (fun n : ℕ ↦
      ojaRateCoefficient (409 / 400)
        (ojaBiasScale 100 5 (n ^ 2) K 2 1 1 (3 / 20)) 1 *
          Real.signedCbrt ((1 / (n : ℝ)) *
            ojaVarianceScale 100 5 (n ^ 2) K 2 1 1 (3 / 20)) +
              4 * Real.exp (409 / 400) * (7 / 10 : ℝ) ^ n) atTop (𝓝 0) := by
  have hc : Continuous (fun b : ℝ ↦ ojaRateCoefficient (409 / 400) b 1) := by
    simp only [ojaRateCoefficient_def]
    fun_prop
  have hcoef := (hc.tendsto 0).comp (tendsto_ojaSynthetic_bias K)
  have hroot := (Real.continuous_signedCbrt.tendsto 0).comp
    (tendsto_ojaSynthetic_weight_div K)
  have hgeo := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 7 / 10) (by norm_num : (7 / 10 : ℝ) < 1)
  have h := (hcoef.mul hroot).add (hgeo.const_mul (4 * Real.exp (409 / 400)))
  simpa only [Function.comp_def, Real.signedCbrt_zero, mul_zero, zero_add,
    one_div_mul_eq_div] using h

/-- The rounding regime makes the cube-root scale dominate the per-step drift. -/
private theorem drift_le_balanced_root {Γ w : ℝ} (hΓ : 0 < Γ) (hrnd : Γ ^ 2 ≤ w) :
    Γ ≤ Real.signedCbrt (Γ * w) := by
  calc
    Γ = Real.signedCbrt (Γ ^ 3) := (Real.signedCbrt_cube Γ).symm
    _ ≤ _ := Real.strictMono_signedCbrt.monotone (by nlinarith)

/-- Every numerical premise of balanced Oja holds jointly for sufficiently large indices. -/
theorem eventually_ojaSynthetic_balanced_regime (K : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let Γ := 1 / (n : ℝ)
      let b := ojaBiasScale 100 5 (n ^ 2) K 2 1 1 (3 / 20)
      let w := ojaVarianceScale 100 5 (n ^ 2) K 2 1 1 (3 / 20)
      let B := balancedBlockLength w Γ
      2 ≤ n ∧ 0 < Γ ∧ Γ < 1 ∧ Γ ^ 2 ≤ w ∧ b ≤ Real.signedCbrt (Γ * w) ∧
        Γ ^ 2 * w ^ 2 ≤ Real.exp 1 ^ 6 ∧
        Γ * w ≤ (1 / (160 * Real.exp (409 / 400 + b))) ^ 3 ∧
        Γ ^ 2 * (Real.log (29 / 17 : ℝ) * (409 / 400) /
          (1 - Real.log (29 / 17 : ℝ))) ^ 3 ≤ w ∧
        0 < B ∧ B ≤ n ∧ 0 < n ^ 2 / B ∧
        Real.log (6 * Real.exp 1 * (n ^ 2 : ℕ) * Real.sqrt ((100 : ℝ) * 5)) /
          Real.log ((7 / 10 : ℝ) * (904 / 625)) ≤ ((n ^ 2 / B : ℕ) : ℝ) ∧
        ojaRateCoefficient (409 / 400) b 1 * Real.signedCbrt (Γ * w) +
          4 * Real.exp (409 / 400) * (7 / 10 : ℝ) ^ (n ^ 2 / B) < 1 / 4 ∧
        3 / ((n ^ 2 : ℕ) : ℝ) + Real.exp (-(100 : ℝ) / 2) < 1 / 4 := by
  let c := 2 * Real.exp 1 ^ 2 * Real.log 100
  have hc : 0 < c := by dsimp only [c]; positivity
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [pow_zero] using tendsto_log_pow_nat_div 0
  have hsq := hinv.pow 2
  norm_num only [zero_pow] at hsq
  have hspectralLimit := hsq.const_mul ((Real.log (29 / 17 : ℝ) * (409 / 400) /
    (1 - Real.log (29 / 17 : ℝ))) ^ 3)
  simp only [mul_zero] at hspectralLimit
  have hspectral := hspectralLimit.eventually_lt_const hc
  have horder := (tendsto_ojaSynthetic_weight_div K).pow 2
  norm_num only [zero_pow] at horder
  filter_upwards [eventually_ge_atTop 2, hsq.eventually_lt_const hc, hspectral,
    horder.eventually_lt_const (by positivity : (0 : ℝ) < Real.exp 1 ^ 6),
    (tendsto_ojaSynthetic_weight_div K).eventually_lt_const (by norm_num : (0 : ℝ) < 1),
    eventually_ojaSynthetic_bias_le_drift K, eventually_ojaSynthetic_exponential_smallness K,
    (tendsto_ojaSynthetic_balanced_radius K).eventually_lt_const
      (by norm_num : (0 : ℝ) < 1 / 4),
    eventually_squareHorizon_burnin 100 5 (by decide) (by decide),
    eventually_synthetic_failure_lt_quarter 3] with n hn hrnd hspec hord hlinear hbias
      hsmall herr hburn hprob
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hfloor := ojaSynthetic_variance_lower K n hn0
  have hw := hc.trans_le hfloor
  have hΓ := balancedWitness_drift_pos hn
  have hrnd' := hrnd.le.trans hfloor
  have hB := balancedBlockLength_pos hw hΓ
  have hBn := balancedBlockLength_one_div_le hn0 ((div_lt_one hnR).mp hlinear).le
  have hnL := square_div_ge_of_block_le hB hBn
  refine ⟨hn, hΓ, balancedWitness_drift_lt_one hn, hrnd',
    hbias.trans (drift_le_balanced_root hΓ hrnd'), ?_, hsmall, ?_, hB, hBn,
    lt_of_lt_of_le hn0 hnL, hburn.trans (by exact_mod_cast hnL), ?_, hprob⟩
  · convert hord.le using 1
    ring
  · convert hspec.le.trans hfloor using 1
    ring
  · exact lt_of_le_of_lt (add_le_add (le_refl _)
      (mul_le_mul_of_nonneg_left (balanced_geometric_le hB hBn) (by positivity))) herr

/-- A direct nontrivial Theorem 5 bound for actual continuously rotating Gaussian models. -/
theorem exists_nonvacuous_balanced_oja_synthetic :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, ∃ (n : ℕ) (hn : 2 ≤ n), N ≤ n ∧
      let θ := syntheticRotationParameter (n ^ 2) (1 / (n : ℝ))
        (balancedWitness_drift_pos hn) (balancedWitness_drift_lt_one hn)
      let w := ojaVarianceScale 100 5 (n ^ 2) K 2 1 1 (3 / 20)
      let B := balancedBlockLength w (1 / (n : ℝ))
      0 < n ^ 2 / B ∧
        (initializedObservationLaw θ (3 / 20)).real {z |
          (1 / 4 : ℝ) < ojaLoss (by decide : 5 ≤ 100) B
            (by norm_num : (0 : ℝ) < 1) (pow_pos (by omega : 0 < n) 2) θ z} < 1 / 4 := by
  obtain ⟨K, hK, hmain⟩ := theoremFive_balanced
  refine ⟨K, hK, fun N ↦ ?_⟩
  obtain ⟨n, hnN, hreg⟩ := ((eventually_ge_atTop N).and
    (eventually_ojaSynthetic_balanced_regime K)).exists
  rcases hreg with ⟨hn, hΓ, hΓlt, hrnd, hbias, horder, hsmall, hspec, _hB, _hBn,
    hL, hburn, herr, hprob⟩
  refine ⟨n, hn, hnN, hL, ?_⟩
  let θ := syntheticRotationParameter (n ^ 2) (1 / (n : ℝ)) hΓ hΓlt
  have hT : 2 ≤ n ^ 2 := by nlinarith
  have hinstance := hmain (by decide : 3 ≤ 100) (by decide : 5 < 100) hT
    (by norm_num) (by norm_num) (by norm_num) hΓ synthetic_oja_gap θ (3 / 20)
  simp only [show (1 : ℝ) * 1 + (3 / 20) ^ 2 = 409 / 400 by norm_num,
    show (1 : ℝ) + (3 / 20) ^ 2 = 409 / 400 by norm_num] at hinstance
  have hbound := hinstance hrnd hbias horder hsmall hspec hL hburn
  simp only [div_one, Nat.cast_ofNat] at hbound
  exact lt_of_le_of_lt
    ((measureReal_mono (fun _ hz ↦ lt_trans herr hz)).trans hbound) hprob


end

end

end Papers.arxiv_1902_03223
