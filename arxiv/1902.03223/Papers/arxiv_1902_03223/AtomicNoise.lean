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

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# An admissible atomic coordinate law

This distribution is used for the short active-window case of the repaired Appendix C argument.
It is an actual probability measure on the real line: mass `1/2` at zero and mass `1/4` at
each of `±sqrt 2`. Its first two moments and exponential-square moment are computed exactly.
-/

namespace Papers.arxiv_1902_03223

public section

open MeasureTheory Real Set
open scoped NNReal ENNReal

/-- A centered, unit-variance coordinate distribution with an atom of mass one half at zero. -/
noncomputable def atomicNoise : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 +
    (1 / 4 : ℝ≥0∞) • Measure.dirac (Real.sqrt 2) +
    (1 / 4 : ℝ≥0∞) • Measure.dirac (-Real.sqrt 2)

/-- The three nonnegative atom weights sum to one. -/
instance atomicNoise_isProbabilityMeasure : IsProbabilityMeasure atomicNoise := by
  constructor
  norm_num [atomicNoise]
  apply (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp
  norm_num [ENNReal.toReal_add, ENNReal.toReal_inv]

/-- Every real-valued observable is integrable for this finite-support probability measure. -/
theorem integrable_atomicNoise (f : ℝ → ℝ) : Integrable f atomicNoise := by
  have hi (x : ℝ) : Integrable f (Measure.dirac x) := integrable_dirac (by simp)
  exact ((hi 0).smul_measure (by norm_num) |>.add_measure
    ((hi (Real.sqrt 2)).smul_measure (by norm_num))).add_measure
    ((hi (-Real.sqrt 2)).smul_measure (by norm_num))

/-- Integration against the atomic coordinate law is its weighted three-point sum. -/
theorem integral_atomicNoise (f : ℝ → ℝ) :
    ∫ x, f x ∂atomicNoise =
      (1 / 2 : ℝ) * f 0 + (1 / 4 : ℝ) * f (Real.sqrt 2) +
        (1 / 4 : ℝ) * f (-Real.sqrt 2) := by
  have hi (x : ℝ) : Integrable f (Measure.dirac x) := integrable_dirac (by simp)
  have hs (x : ℝ) (c : ℝ≥0∞) (hc : c ≠ ∞) :
      Integrable f (c • Measure.dirac x) := (hi x).smul_measure hc
  rw [atomicNoise, integral_add_measure
    ((hs 0 (1 / 2) (by norm_num)).add_measure (hs _ (1 / 4) (by norm_num)))
    (hs _ (1 / 4) (by norm_num)), integral_add_measure
    (hs 0 (1 / 2) (by norm_num)) (hs _ (1 / 4) (by norm_num))]
  norm_num [integral_smul_measure, integral_dirac]

/-- The standardized coordinate has mean zero. -/
theorem atomicNoise_mean : ∫ x : ℝ, x ∂atomicNoise = 0 := by
  rw [integral_atomicNoise]
  ring

/-- The standardized coordinate has second moment one. -/
theorem atomicNoise_second_moment : ∫ x : ℝ, x ^ 2 ∂atomicNoise = 1 := by
  rw [integral_atomicNoise]
  norm_num [sq_sqrt]

/-- The zero atom has exactly one half of the total mass. -/
theorem atomicNoise_zero_mass : atomicNoise {0} = (1 / 2 : ℝ≥0∞) := by
  have hr : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  simp [atomicNoise, hr]

/-- Under independent atomic coordinates, any two distinct coordinates vanish together with
probability one quarter, independently of the ambient dimension. -/
theorem atomicNoise_pi_pair_zero_mass {ι : Type*} [Fintype ι]
    (i j : ι) (hij : i ≠ j) :
    (Measure.pi fun _ : ι ↦ atomicNoise) {z | z i = 0 ∧ z j = 0} =
      (1 / 4 : ℝ≥0∞) := by
  classical
  have hs : {z : ι → ℝ | z i = 0 ∧ z j = 0} =
      (({i, j} : Finset ι) : Set ι).pi (fun _ ↦ ({0} : Set ℝ)) := by
    ext z
    simp
  rw [hs, Measure.pi_pi_finset]
  norm_num [hij, atomicNoise_zero_mass]
  apply (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp
  norm_num [ENNReal.toReal_pow, ENNReal.toReal_inv]

/-- Exact exponential-square moment, including the normalization by `κ`. -/
theorem atomicNoise_exp_square_moment (κ : ℝ) :
    ∫ x : ℝ, Real.exp ((x / κ) ^ 2) ∂atomicNoise =
      (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.exp (2 / κ ^ 2) := by
  rw [integral_atomicNoise]
  simp only [zero_div, zero_pow (by decide : 2 ≠ 0), Real.exp_zero, mul_one,
    div_pow, neg_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- An absolute exponential-square bound for the atomic coordinate law. -/
theorem atomicNoise_exp_square_le_two {κ : ℝ} (hκ : 0 < κ) (hκsq : 2 ≤ κ ^ 2) :
    ∫ x : ℝ, Real.exp ((x / κ) ^ 2) ∂atomicNoise ≤ 2 := by
  rw [atomicNoise_exp_square_moment]
  have hdiv : 2 / κ ^ 2 ≤ (1 : ℝ) := (div_le_one (sq_pos_of_pos hκ)).2 hκsq
  have he : Real.exp (2 / κ ^ 2) < 3 :=
    (Real.exp_le_exp.mpr hdiv).trans_lt Real.exp_one_lt_three
  linarith

end

end Papers.arxiv_1902_03223
