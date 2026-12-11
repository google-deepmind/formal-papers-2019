/-
Copyright (c) 2026 Minchan Jeong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1902_03223.NPMUpperBound
public import Papers.arxiv_1902_03223.AtomicObservation
public import Papers.arxiv_1902_03223.CoordinateRotation

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bienstock, Minchan Jeong, Apurv
   Shukla, Se-Young Yun, "Robust Streaming PCA", arXiv:1902.03223 (v4),
   https://arxiv.org/abs/1902.03223. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Nonvacuous actual-model instances of the finite NPM theorem

A constant coordinate spike and genuine independent three-point standardized noise supply
an explicit statistical model. For arbitrary fixed concentration constants, the sequence
`T = n²`, `B = n`, `Γ = n⁻²` satisfies every finite theorem hypothesis for all sufficiently
large `n`. Both its finite error threshold and its finite failure budget are below one half.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix Matrix.Norms.L2Operator Topology

/-- A stationary unit coordinate spike with the actual admissible i.i.d. atomic noise. -/
def npmWitnessParameter (T : ℕ) (Γ : ℝ) (hΓ : 0 ≤ Γ) :
    IidPCAParameter 3 1 T 1 Γ 1 2 := by
  let U : SignalMatrix 3 1 := coordinateFrame (Fin.castLEEmb (by decide : 1 ≤ 3))
  have hU : U.IsOrthonormalCols := coordinateFrame_isOrthonormalCols _
  have hA : InTemporalUncertainty 1 Γ 1 (fun _ : Fin T ↦ U) := by
    have h := isotropic_inTemporalUncertainty (fun _ : Fin T ↦ hU)
      (by decide : 0 < 1) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 1)
      (fun _ _ _ ↦ by simpa [Matrix.spectralNorm_eq_l2OpNorm] using hΓ)
    simpa only [Real.sqrt_one, one_smul] using h
  let θ : PCAParameter 3 1 T 1 Γ 1 2 :=
    ⟨fun _ ↦ U, hA, fun _ _ ↦ atomicCoordinateNoise 2 (by norm_num) (by norm_num)⟩
  refine ⟨θ, ?_⟩
  rw [hasCommonCoordinateLaw_iff]
  exact ⟨atomicCoordinateNoise 2 (by norm_num) (by norm_num), fun _ _ ↦ rfl⟩

theorem npmWitnessParameter_signal (T : ℕ) (Γ : ℝ) (hΓ : 0 ≤ Γ) (t : Fin T) :
    (npmWitnessParameter T Γ hΓ).1.signal t =
      coordinateFrame (Fin.castLEEmb (by decide : 1 ≤ 3)) := by rfl

theorem npmWitness_log_level (n : ℕ) (hn : 0 < n) :
    Real.log (2 * (3 : ℝ) * ((n ^ 2 : ℕ) : ℝ) ^ 2) =
      Real.log 6 + 4 * Real.log (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Nat.cast_pow, show 2 * (3 : ℝ) * ((n : ℝ) ^ 2) ^ 2 = 6 * (n : ℝ) ^ 4 by ring,
    Real.log_mul (by norm_num) (pow_ne_zero 4 hn0), Real.log_pow]
  norm_num

private theorem witness_max_norm (D K : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    npmMaxNormScale 3 1 (n ^ 2) D K 2 1 1 0 =
      (2 * D * ((K * 2) ^ 2 + 1 / Real.log 2)) * Real.log (n : ℝ) := by
  have hn2 : 2 ≤ n ^ 2 := by nlinarith
  rw [npmMaxNormScale_def, max_eq_left hn2, Nat.cast_pow, Real.log_pow]
  norm_num
  ring

theorem tendsto_log_pow_nat_div (j : ℕ) :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) ^ j / n) atTop (𝓝 0) := by
  simpa only [Function.comp_def, one_mul, add_zero] using
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 j one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))

theorem tendsto_witness_bernstein_ratio (D K : ℝ) :
    Tendsto (fun n : ℕ ↦ (npmMaxNormScale 3 1 (n ^ 2) D K 2 1 1 0) ^ 2 *
      Real.log (2 * (3 : ℝ) * ((n ^ 2 : ℕ) : ℝ) ^ 2) / n) atTop (𝓝 0) := by
  let a := 2 * D * ((K * 2) ^ 2 + 1 / Real.log 2)
  have h := ((tendsto_log_pow_nat_div 2).const_mul (a ^ 2 * Real.log 6)).add
    ((tendsto_log_pow_nat_div 3).const_mul (4 * a ^ 2))
  simp only [mul_zero, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [witness_max_norm D K n hn, npmWitness_log_level n (by omega)]
  dsimp only [a]
  ring

theorem tendsto_witness_variance_ratio (K : ℝ) :
    Tendsto (fun n : ℕ ↦ npmVarianceScale 3 1 K 2 1 1 0 *
      Real.log (2 * (3 : ℝ) * ((n ^ 2 : ℕ) : ℝ) ^ 2) / n) atTop (𝓝 0) := by
  let v := npmVarianceScale 3 1 K 2 1 1 0
  have h := ((tendsto_log_pow_nat_div 0).const_mul (v * Real.log 6)).add
    ((tendsto_log_pow_nat_div 1).const_mul (4 * v))
  simp only [mul_zero, zero_add, pow_zero, pow_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [npmWitness_log_level n hn]
  dsimp only [v]
  ring

theorem tendsto_witness_budget (C K : ℝ) :
    Tendsto (fun n : ℕ ↦ npmErrorBudget 3 1 (n ^ 2) n C K 2 1
      (1 / (n : ℝ) ^ 2) 1 0) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [pow_zero] using tendsto_log_pow_nat_div 0
  have h := ((tendsto_witness_variance_ratio K).sqrt.const_mul (2 * C)).add
    (hinv.const_mul 3)
  simp only [Real.sqrt_zero, mul_zero, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [npmErrorBudget_def]
  congr 1
  field_simp

theorem tendsto_witness_radius (C K : ℝ) :
    Tendsto (fun n : ℕ ↦ npmFiniteRadius 3 1 (n ^ 2) n C K 2 1
      (1 / (n : ℝ) ^ 2) 1 0 (n ^ 2)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [pow_zero] using tendsto_log_pow_nat_div 0
  have hgeo := tendsto_pow_const_mul_const_pow_of_lt_one 2
    (by norm_num : (0 : ℝ) ≤ 625 / 904) (by norm_num : (625 / 904 : ℝ) < 1)
  have h := (((tendsto_witness_budget C K).const_mul 4).add (hinv.const_mul 2)).add
    (hgeo.const_mul (6 * Real.exp 1 * Real.sqrt 3))
  simp only [mul_zero, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hquot : n ^ 2 / n = n := by rw [pow_two, Nat.mul_div_left n hn]
  rw [npmFiniteRadius_def, hquot]
  norm_num only [Nat.cast_ofNat, Nat.cast_one, mul_one, Nat.cast_pow, div_one]
  field_simp

end

end

end Papers.arxiv_1902_03223
