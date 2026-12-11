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

public import Papers.arxiv_1902_03223.OjaTrajectory
public import Papers.arxiv_1902_03223.OjaOutput
public import Papers.arxiv_1902_03223.OjaSegments
public import Papers.arxiv_1902_03223.OjaSuffixStability
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Continuing Oja's estimate through its final incomplete block

The algorithm processes all observations. This module combines the actual suffix
range identity, its covariance comparison, and the terminal movement of the
signal projector. It makes no divisibility assumption on the horizon.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

/-- The exact action of the final incomplete block on the actual prefix iterate. -/
theorem range_ojaIterate_suffix {p k T B : ℕ} (hkp : k ≤ p)
    (x : ObservationPath p T) {G : SignalMatrix p k}
    (hG : G ∈ Matrix.fullColRankMatrixSet p k) :
    LinearMap.range (ojaIterate hkp (B : ℝ)⁻¹ x G T).toEuclideanLin =
      LinearMap.range (ojaSuffix B x *
        ojaIterate hkp (B : ℝ)⁻¹ x G ((T / B) * B)).toEuclideanLin := by
  have hsplit : (T / B) * B + T % B = T := by
    have h := Nat.mod_add_div T B
    rw [Nat.mul_comm B (T / B)] at h
    omega
  have h := range_ojaIterate_add hkp (by positivity : 0 ≤ (B : ℝ)⁻¹) x hG
    ((T / B) * B) (T % B)
  simpa only [hsplit, ojaSuffix_def] using h

/-- An actual suffix error bound transports the complete-block estimate to the
true terminal estimator. Population expansion, its invariant signal subspace,
and terminal drift are all derived from the full PCA model. -/
theorem oja_suffix_loss_le {p k T B n : ℕ} {δ Γ μ κ Λ : ℝ}
    (hkp : k < p) (hB : 0 < B) (hδ : 0 < δ) (hT : 0 < T) (hΓ : 0 ≤ Γ)
    (hblocks : T / B = n + 1) (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ)
    (hsmall : (B : ℝ) * Γ ≤ δ / 4) (x : ObservationPath p T)
    {G : SignalMatrix p k} (hG : G ∈ Matrix.fullColRankMatrixSet p k)
    (herror : ‖ojaSuffixError θ σ hB hT x‖ ≤ Λ) :
    ojaLoss hkp.le B hδ hT θ (x, G) ≤
      4 * (Real.exp (μ * δ + σ ^ 2) *
        (‖signalProjection (θ.signal (completeBlockLast hB (completeBlockAt hblocks n))) -
            Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)
              (ojaIterate hkp.le (B : ℝ)⁻¹ x G ((T / B) * B) *
                (ojaIterate hkp.le (B : ℝ)⁻¹ x G ((T / B) * B))ᵀ)‖ +
          2 * ((B : ℝ) * Γ) / δ) + Λ) := by
  have htemporal := (inTemporalUncertainty_iff δ Γ μ θ.signal).mp θ.temporal
  let t := terminalIndex T hT
  let s := completeBlockLast hB (completeBlockAt hblocks n)
  obtain ⟨R, d, hR, _, _, hprojection⟩ :=
    exists_observation_eigendecomp htemporal.1 hkp hδ (θ.signal t) (htemporal.2.1 t) σ
  have hMa := θ.temporal.observationCovariance_spectralNorm_le σ t
  have ha : 0 ≤ μ * δ + σ ^ 2 := (Matrix.spectralNorm_nonneg _).trans hMa
  have hprefix : 0 < (T / B) * B := Nat.mul_pos (by omega) hB
  have hsuffix : Matrix.spectralNorm
      (ojaSuffix B x - (1 + (B : ℝ)⁻¹ • observationCovariance (θ.signal t) σ) ^ (T % B))
        ≤ Λ := by
    simpa only [ojaSuffixError_def, ojaSuffixPopulation_def,
      Matrix.spectralNorm_eq_l2OpNorm, t] using herror
  have hbound := positive_affine_power_suffix_stability htemporal.1 hkp hB
    (Nat.mod_lt T hB).le hR (observationCovariance_posSemidef (θ.signal t) σ)
    (ojaIterate_isOrthonormalCols_of_pos hkp.le _ x G hprefix)
    (ojaIterate_isOrthonormalCols_of_pos hkp.le _ x G hT)
    (ojaSuffix B x) (range_ojaIterate_suffix hkp.le x hG) ha hMa hsuffix
  have hlag := completeBlockAt_terminal_lag hB hblocks hT
  have hD : (((terminalIndex T hT).val -
      (completeBlockLast hB (completeBlockAt hblocks n)).val : ℕ) : ℝ) * Γ ≤
        (B : ℝ) * Γ := by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlag.2) hΓ
  have hdrift := θ.temporal.projection_drift_le htemporal.1 hkp hδ s t hlag.1 hD hsmall
  have hprior : Matrix.spectralNorm
      (Matrix.topCols k hkp.le R * (Matrix.topCols k hkp.le R)ᵀ -
        ojaIterate hkp.le (B : ℝ)⁻¹ x G ((T / B) * B) *
          (ojaIterate hkp.le (B : ℝ)⁻¹ x G ((T / B) * B))ᵀ) ≤
      ‖signalProjection (θ.signal s) - Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)
        (ojaIterate hkp.le (B : ℝ)⁻¹ x G ((T / B) * B) *
          (ojaIterate hkp.le (B : ℝ)⁻¹ x G ((T / B) * B))ᵀ)‖ + 2 * ((B : ℝ) * Γ) / δ := by
    rw [← norm_toEuclideanCLM_sub_eq_spectralNorm, hprojection]
    have hs : signalProjection (θ.signal t) - Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)
        (ojaIterate hkp.le (B : ℝ)⁻¹ x G ((T / B) * B) *
          (ojaIterate hkp.le (B : ℝ)⁻¹ x G ((T / B) * B))ᵀ) =
      (signalProjection (θ.signal t) - signalProjection (θ.signal s)) +
        (signalProjection (θ.signal s) - Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)
          (ojaIterate hkp.le (B : ℝ)⁻¹ x G ((T / B) * B) *
            (ojaIterate hkp.le (B : ℝ)⁻¹ x G ((T / B) * B))ᵀ)) := by abel
    rw [hs]
    exact (norm_add_le _ _).trans ((add_le_add hdrift le_rfl).trans_eq (add_comm _ _))
  rw [ojaLoss_eq_norm, ← hprojection, norm_toEuclideanCLM_sub_eq_spectralNorm]
  exact hbound.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hprior (Real.exp_pos _).le) le_rfl) (by norm_num))

end

end

end Papers.arxiv_1902_03223
