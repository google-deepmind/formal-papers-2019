module

/-
Copyright (c) 2026 Minchan Jeong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bienstock, Minchan Jeong, Apurv
   Shukla, Se-Young Yun, "Robust Streaming PCA", arXiv:1902.03223 (v4),
   https://arxiv.org/abs/1902.03223. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1902_03223.GaussianInitializationBounds
public import Papers.arxiv_1902_03223.AlgorithmInitialization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The drifting power method

Theorem 20 of arXiv:1902.03223v4 with explicit universal constants and the actual
Gaussian initializer. The per-block error hypotheses are deterministic here;
the sampling and multiplicative concentration bounds establish their event
separately. The QR-normalized product represents the genuine output subspace.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory TauCeti.Probability
open scoped Matrix ENNReal

/-- Positive signal singular value forces the whole square multiplier to have
rank at least the target dimension. -/
theorem rank_ge_of_signal_singularValue_pos {p k : ℕ} (hk : 0 < k)
    {P : Matrix (Fin p) (Fin p) ℝ} {W : Matrix (Fin p) (Fin k) ℝ}
    (hpos : 0 < (P * W).singularValue (k - 1)) : k ≤ P.rank := by
  have hlt := (Matrix.singularValue_pos_iff (P * W) (k - 1)).mp hpos
  have hmul := Matrix.rank_mul_le_left P W
  omega

/-- Theorem 20: after `n + 1` genuine blocks, the QR-normalized Gaussian product
has projector error at most `ε + 6 e β^{-(n+1)} τ √(p k)`, except with probability
at most `τ⁻¹ + exp(-p/2)`. The frames and blocks are fixed before initialization. -/
theorem drifting_power_method {p k : ℕ} (hk : 0 < k) (hkp : k < p)
    (M Q E : ℕ → Matrix (Fin p) (Fin p) ℝ) (d : ℕ → Fin p → ℝ)
    {δ noise Λ ε η : ℝ} (hreg : AmplificationRegime δ noise Λ ε η) (n : ℕ)
    (hQ : ∀ i ≤ n, Matrix.IsAbsSortedEigendecomp (M i) (Q i) (d i))
    (hgap : ∀ i ≤ n, δ + noise ≤ (M i).singularValue (k - 1))
    (htail : ∀ i ≤ n, (M i).singularValue k = noise)
    (hE : ∀ i ≤ n, Matrix.spectralNorm (E i) ≤ Λ)
    (hdrift : ∀ i, i + 1 ≤ n → Matrix.spectralNorm
      ((Matrix.complCols k hkp.le (Q (i + 1)))ᵀ * Matrix.topCols k hkp.le (Q i)) ≤ η)
    {τ : ℝ} (hτ : 0 < τ) :
    (stdGaussianMatrix p k).real {G |
      ε + 6 * Real.exp 1 * (amplificationGain δ noise Λ ε η)⁻¹ ^ (n + 1) * τ *
          Real.sqrt ((p : ℝ) * k) <
        Matrix.spectralNorm
          (Matrix.topCols k hkp.le (Q n) * (Matrix.topCols k hkp.le (Q n))ᵀ -
            normalizeFrame hkp.le (Matrix.reverseProd (fun i ↦ M i + E i) (n + 1) * G) *
              (normalizeFrame hkp.le
                (Matrix.reverseProd (fun i ↦ M i + E i) (n + 1) * G))ᵀ)} ≤
      τ⁻¹ + Real.exp (-(p : ℝ) / 2) := by
  obtain ⟨N, W₀, hN, hW₀, _, _, hP, hdet⟩ :=
    deterministic_power_method_bound hk hkp M Q E d hreg n hQ hgap htail hE hdrift
  let P := Matrix.reverseProd (fun i ↦ M i + E i) (n + 1)
  let U := Matrix.topCols k hkp.le (Q n)
  have hrank : k ≤ P.rank := rank_ge_of_signal_singularValue_pos hk hP
  have hgain : 0 ≤ (amplificationGain δ noise Λ ε η)⁻¹ ^ (n + 1) := by
    apply pow_nonneg
    exact inv_nonneg.mpr (by linarith [amplificationGain_gt_ten_sevenths hreg])
  have hsub : ∀ᵐ G : SignalMatrix p k ∂stdGaussianMatrix p k,
      (ε + 6 * Real.exp 1 * (amplificationGain δ noise Λ ε η)⁻¹ ^ (n + 1) * τ *
          Real.sqrt ((p : ℝ) * k) <
        Matrix.spectralNorm (U * Uᵀ - normalizeFrame hkp.le (P * G) *
          (normalizeFrame hkp.le (P * G))ᵀ)) →
      ¬(0 < (W₀ᵀ * G).singularValue (k - 1) ∧
        Matrix.spectralNorm (Nᵀ * G) / (W₀ᵀ * G).singularValue (k - 1) ≤
          3 * Real.exp 1 * τ * Real.sqrt ((p : ℝ) * k)) := by
    filter_upwards [ae_fullRank_mul_stdGaussianMatrix P hrank] with G hG
    intro hbad hgood
    have hbound := hdet G (normalizeFrame hkp.le (P * G))
      (normalizeFrame_isOrthonormalCols hkp.le _) (range_normalizeFrame hkp.le hG) hgood.1
    have hscale := mul_le_mul_of_nonneg_left hgood.2 (mul_nonneg zero_le_two hgain)
    have hupper : Matrix.spectralNorm (U * Uᵀ - normalizeFrame hkp.le (P * G) *
        (normalizeFrame hkp.le (P * G))ᵀ) ≤
        ε + 6 * Real.exp 1 * (amplificationGain δ noise Λ ε η)⁻¹ ^ (n + 1) * τ *
          Real.sqrt ((p : ℝ) * k) := by
      calc
        _ ≤ ε + min 1 (2 * (amplificationGain δ noise Λ ε η)⁻¹ ^ (n + 1) *
            (Matrix.spectralNorm (Nᵀ * G) / (W₀ᵀ * G).singularValue (k - 1))) := hbound
        _ ≤ ε + 2 * (amplificationGain δ noise Λ ε η)⁻¹ ^ (n + 1) *
            (Matrix.spectralNorm (Nᵀ * G) / (W₀ᵀ * G).singularValue (k - 1)) :=
          add_le_add le_rfl (min_le_right _ _)
        _ ≤ ε + (2 * (amplificationGain δ noise Λ ε η)⁻¹ ^ (n + 1)) *
            (3 * Real.exp 1 * τ * Real.sqrt ((p : ℝ) * k)) := add_le_add le_rfl hscale
        _ = _ := by ring
    exact (not_lt_of_ge hupper) hbad
  have hmeasure := measure_mono_ae (μ := stdGaussianMatrix p k)
    (s := {G | ε + 6 * Real.exp 1 * (amplificationGain δ noise Λ ε η)⁻¹ ^ (n + 1) * τ *
      Real.sqrt ((p : ℝ) * k) < Matrix.spectralNorm
        (U * Uᵀ - normalizeFrame hkp.le (P * G) * (normalizeFrame hkp.le (P * G))ᵀ)})
    (t := {G : SignalMatrix p k | ¬(0 < (W₀ᵀ * G).singularValue (k - 1) ∧
      Matrix.spectralNorm (Nᵀ * G) / (W₀ᵀ * G).singularValue (k - 1) ≤
        3 * Real.exp 1 * τ * Real.sqrt ((p : ℝ) * k))}) (by
      filter_upwards [hsub] with G hG
      exact hG)
  exact (ENNReal.toReal_mono (measure_ne_top _ _) hmeasure).trans
    (gaussian_initialization_ratio_failure hk hkp.le hN hW₀ hτ)

end

end

end Papers.arxiv_1902_03223
