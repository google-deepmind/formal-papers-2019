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

public import Papers.arxiv_1902_03223.NPMOutput
public import Papers.arxiv_1902_03223.DriftingPowerMethod
public import Papers.arxiv_1902_03223.OjaGrouping
public import Papers.arxiv_1902_03223.NPMGeometry

import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Convergence of the actual NPM iteration

The deterministic product analysis is transferred to the implemented sequence of Gram–Schmidt
updates using almost-sure rank of the true Gaussian product and equality of their actual ranges.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Matrix Matrix.Norms.L2Operator

/-- For fixed observations satisfying the deterministic matrix conditions, the actual NPM
iterate has the same initialization guarantee as the normalized chronological product. -/
theorem npm_fixed_data_failure_bound {p k T : ℕ} (hk : 0 < k) (hkp : k < p)
    (B : ℕ) (x : ObservationPath p T)
    (M Q E : ℕ → Matrix (Fin p) (Fin p) ℝ) (d : ℕ → Fin p → ℝ)
    {δ noise Λ ε η : ℝ} (hreg : AmplificationRegime δ noise Λ ε η) (n : ℕ)
    (hQ : ∀ i ≤ n, Matrix.IsAbsSortedEigendecomp (M i) (Q i) (d i))
    (hgap : ∀ i ≤ n, δ + noise ≤ (M i).singularValue (k - 1))
    (htail : ∀ i ≤ n, (M i).singularValue k = noise)
    (hE : ∀ i ≤ n, Matrix.spectralNorm (E i) ≤ Λ)
    (hdrift : ∀ i, i + 1 ≤ n → Matrix.spectralNorm
      ((Matrix.complCols k hkp.le (Q (i + 1)))ᵀ * Matrix.topCols k hkp.le (Q i)) ≤ η)
    (hblock : ∀ i, M i + E i = npmBlock B x i) {τ : ℝ} (hτ : 0 < τ) :
    (stdGaussianMatrix p k).real {G |
      ε + 6 * Real.exp 1 * (amplificationGain δ noise Λ ε η)⁻¹ ^ (n + 1) * τ *
          Real.sqrt ((p : ℝ) * k) <
        Matrix.spectralNorm (Matrix.topCols k hkp.le (Q n) *
          (Matrix.topCols k hkp.le (Q n))ᵀ -
            npmIterate hkp.le B x G (n + 1) * (npmIterate hkp.le B x G (n + 1))ᵀ)} ≤
      τ⁻¹ + Real.exp (-(p : ℝ) / 2) := by
  have hblocks : (fun i ↦ M i + E i) = npmBlock B x := funext hblock
  have hprevious := drifting_power_method hk hkp M Q E d hreg n hQ hgap htail hE hdrift hτ
  rw [hblocks] at hprevious
  obtain ⟨_, W, _, _, _, _, hpositive, _⟩ :=
    deterministic_power_method_bound hk hkp M Q E d hreg n hQ hgap htail hE hdrift
  rw [hblocks] at hpositive
  have hrank : k ≤ (Matrix.reverseProd (npmBlock B x) (n + 1)).rank :=
    rank_ge_of_signal_singularValue_pos hk hpositive
  have hprojection : ∀ᵐ G : SignalMatrix p k ∂stdGaussianMatrix p k,
      npmIterate hkp.le B x G (n + 1) * (npmIterate hkp.le B x G (n + 1))ᵀ =
        normalizeFrame hkp.le (Matrix.reverseProd (npmBlock B x) (n + 1) * G) *
          (normalizeFrame hkp.le (Matrix.reverseProd (npmBlock B x) (n + 1) * G))ᵀ := by
    filter_upwards [ae_fullRank_mul_stdGaussianMatrix _ hrank] with G hG
    exact orthonormal_projectors_eq_of_range_eq
      (npmIterate_succ_isOrthonormalCols hkp.le B x G n)
      (normalizeFrame_isOrthonormalCols hkp.le _)
      ((range_npmIterate_of_product_fullRank hkp.le B x G (n + 1) hG).trans
        (range_normalizeFrame hkp.le hG).symm)
  refine (measureReal_congr ?_).trans_le hprevious
  filter_upwards [hprojection] with G hG
  simp only [hG]

/-- A rational uniform contraction coefficient, retaining the full finite initialization
prefactor before the source's logarithmic burn-in simplification. -/
theorem npm_fixed_data_failure_rational {p k T : ℕ} (hk : 0 < k) (hkp : k < p)
    (B : ℕ) (x : ObservationPath p T)
    (M Q E : ℕ → Matrix (Fin p) (Fin p) ℝ) (d : ℕ → Fin p → ℝ)
    {δ noise Λ ε η : ℝ} (hreg : AmplificationRegime δ noise Λ ε η) (n : ℕ)
    (hQ : ∀ i ≤ n, Matrix.IsAbsSortedEigendecomp (M i) (Q i) (d i))
    (hgap : ∀ i ≤ n, δ + noise ≤ (M i).singularValue (k - 1))
    (htail : ∀ i ≤ n, (M i).singularValue k = noise)
    (hE : ∀ i ≤ n, Matrix.spectralNorm (E i) ≤ Λ)
    (hdrift : ∀ i, i + 1 ≤ n → Matrix.spectralNorm
      ((Matrix.complCols k hkp.le (Q (i + 1)))ᵀ * Matrix.topCols k hkp.le (Q i)) ≤ η)
    (hblock : ∀ i, M i + E i = npmBlock B x i) {τ : ℝ} (hτ : 0 < τ) :
    (stdGaussianMatrix p k).real {G |
      ε + 6 * Real.exp 1 * (625 / 904 : ℝ) ^ (n + 1) * τ * Real.sqrt ((p : ℝ) * k) <
        Matrix.spectralNorm (Matrix.topCols k hkp.le (Q n) *
          (Matrix.topCols k hkp.le (Q n))ᵀ -
            npmIterate hkp.le B x G (n + 1) * (npmIterate hkp.le B x G (n + 1))ᵀ)} ≤
      τ⁻¹ + Real.exp (-(p : ℝ) / 2) := by
  have hinv : (amplificationGain δ noise Λ ε η)⁻¹ ≤ (625 / 904 : ℝ) := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 904 / 625)
      (amplificationGain_lower hreg)
    norm_num only [one_div_div] at h
    simpa only [one_div] using h
  have hpow := pow_le_pow_left₀
    (inv_nonneg.mpr (by linarith [amplificationGain_gt_ten_sevenths hreg])) hinv (n + 1)
  have hthreshold :
      ε + 6 * Real.exp 1 * (amplificationGain δ noise Λ ε η)⁻¹ ^ (n + 1) * τ *
          Real.sqrt ((p : ℝ) * k) ≤
        ε + 6 * Real.exp 1 * (625 / 904 : ℝ) ^ (n + 1) * τ * Real.sqrt ((p : ℝ) * k) := by
    gcongr
  exact (measureReal_mono fun _ h ↦ hthreshold.trans_lt h).trans
    (npm_fixed_data_failure_bound hk hkp B x M Q E d hreg n hQ hgap htail hE hdrift hblock hτ)

end

end

end Papers.arxiv_1902_03223
