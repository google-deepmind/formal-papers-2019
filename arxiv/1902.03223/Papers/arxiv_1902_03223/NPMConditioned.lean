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

public import Papers.arxiv_1902_03223.NPMTracking
public import Papers.arxiv_1902_03223.NPMConcentration

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-!
# Actual-model NPM initialization guarantee on its sampling event

Endpoint eigenspaces, spectral gaps, and inter-block drift are derived from the actual finite
signal trajectory. The only conditional input is the sampling event proved in Lemma 2.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Matrix Matrix.Norms.L2Operator

/-- The index of the final complete NPM block in a nonempty sequence of complete blocks. -/
def lastCompleteBlock {T B : ℕ} (hL : 0 < T / B) : Fin (T / B) :=
  ⟨T / B - 1, Nat.sub_lt hL (by decide)⟩

theorem lastCompleteBlock_val {T B : ℕ} (hL : 0 < T / B) :
    (lastCompleteBlock hL).val = T / B - 1 := by rfl

/-- The last observation actually consumed by NPM, before any incomplete remainder. -/
def lastSampledIndex {T B : ℕ} (hB : 0 < B) (hL : 0 < T / B) : Fin T :=
  completeBlockLast hB (lastCompleteBlock hL)

theorem lastSampledIndex_val {T B : ℕ} (hB : 0 < B) (hL : 0 < T / B) :
    (lastSampledIndex hB hL).val = T / B * B - 1 := by
  rw [lastSampledIndex, completeBlockLast_val, lastCompleteBlock_val]
  have hLone : 1 ≤ T / B := hL
  calc
    (T / B - 1) * B + B - 1 = ((T / B - 1) + 1) * B - 1 := by
      rw [Nat.add_mul, Nat.one_mul]
    _ = T / B * B - 1 := by rw [Nat.sub_add_cancel hLone]

/-- Successive complete blocks have ordered endpoints separated by exactly one block. -/
theorem completeBlockLast_succ_spacing {T B : ℕ} (hB : 0 < B)
    (ℓ ℓ' : Fin (T / B)) (hnext : ℓ'.val = ℓ.val + 1) :
    (completeBlockLast hB ℓ).val ≤ (completeBlockLast hB ℓ').val ∧
      (completeBlockLast hB ℓ').val - (completeBlockLast hB ℓ).val = B := by
  rw [completeBlockLast_val, completeBlockLast_val, hnext, Nat.add_mul, Nat.one_mul]
  omega

/-- Temporal covariance control gives the corresponding bound between actual noise-shifted
leading eigenframes, with the original positive eigengap and explicit perturbation guard. -/
theorem InTemporalUncertainty.observation_eigenframe_drift_le
    {p k T : ℕ} {δ Γ μ D : ℝ} {A : Fin T → SignalMatrix p k}
    (hA : InTemporalUncertainty δ Γ μ A) (hk : 0 < k) (hkp : k < p) (hδ : 0 < δ)
    (σ : ℝ) (s t : Fin T) (hst : s.val ≤ t.val)
    {Q R : Matrix (Fin p) (Fin p) ℝ} {d e : Fin p → ℝ}
    (hQ : Matrix.IsAbsSortedEigendecomp (observationCovariance (A s) σ) Q d)
    (hR : Matrix.IsAbsSortedEigendecomp (observationCovariance (A t) σ) R e)
    (hD : (((t.val - s.val : ℕ) : ℝ) * Γ) ≤ D) (hsmall : D ≤ δ / 4) :
    Matrix.spectralNorm ((Matrix.complCols k hkp.le R)ᵀ * Matrix.topCols k hkp.le Q) ≤
      2 * D / δ := by
  obtain ⟨_, _, _, hgap, htail, _⟩ :=
    exists_observation_eigendecomp hk hkp hδ (A s) (hA.gap s) σ
  have hgap' : δ ≤ (observationCovariance (A s) σ).singularValue (k - 1) -
      (observationCovariance (A s) σ).singularValue k := by rw [htail]; linarith
  have hcov : Matrix.spectralNorm (observationCovariance (A s) σ -
      observationCovariance (A t) σ) ≤ D := by
    rw [Matrix.spectralNorm_sub_rev]
    exact (hA.observationCovariance_drift_le σ s t hst).trans hD
  exact covariance_eigenframe_drift hk hkp hQ hR hδ hgap' hcov hsmall

/-- The actual Gaussian initialization guarantee on the high-probability block event. -/
theorem npm_conditional_initialization_failure {p k T B : ℕ} {δ Γ μ κ Λ : ℝ}
    (hk : 0 < k) (hkp : k < p) (hδ : 0 < δ) (hΓ : 0 ≤ Γ) (hΛ : 0 < Λ)
    (hbudget : Λ ≤ δ / 16) (hdrift : (5 / 2 : ℝ) * ((B : ℝ) * Γ) ≤ Λ)
    (hB : 0 < B) (hL : 0 < T / B) (θ : PCAParameter p k T δ Γ μ κ)
    (σ : ℝ) (hgapnoise : (12 / 17 : ℝ) * σ ^ 2 ≤ δ)
    (x : ObservationPath p T) (hgood : ∀ ℓ : Fin (T / B), ‖npmBlockError θ σ hB ℓ x‖ ≤ Λ)
    {τ : ℝ} (hτ : 0 < τ) :
    (stdGaussianMatrix p k).real {G |
      4 * Λ / δ + 6 * Real.exp 1 * (625 / 904 : ℝ) ^ (T / B) * τ *
          Real.sqrt ((p : ℝ) * k) <
        ‖signalProjection (θ.signal (lastSampledIndex hB hL)) -
          Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)
            (npmIterate hkp.le B x G (T / B) * (npmIterate hkp.le B x G (T / B))ᵀ)‖} ≤
      τ⁻¹ + Real.exp (-(p : ℝ) / 2) := by
  let n := T / B - 1
  have hn : T / B = n + 1 := by dsimp only [n]; omega
  let block (i : ℕ) : Fin (T / B) := ⟨min i n, by rw [hn]; omega⟩
  let endpoint (i : ℕ) : Fin T := completeBlockLast hB (block i)
  have hblockval (i : ℕ) (hi : i ≤ n) : (block i).val = i := min_eq_left hi
  have hframes (t : Fin T) := exists_observation_eigendecomp hk hkp hδ (θ.signal t)
    (θ.temporal.gap t) σ
  choose Q d hQ hgap htail hprojection using hframes
  let M (i : ℕ) := observationCovariance (θ.signal (endpoint i)) σ
  let Qm (i : ℕ) := Q (endpoint i)
  let dm (i : ℕ) := d (endpoint i)
  let E (i : ℕ) := npmBlock B x i - M i
  have hreg := npm_amplification_regime_nonneg hδ (sq_nonneg σ) hΛ
    (mul_nonneg (Nat.cast_nonneg B) hΓ) hbudget hdrift hgapnoise
  have hsmall : (B : ℝ) * Γ ≤ δ / 4 := by linarith
  have hE (i : ℕ) (hi : i ≤ n) : Matrix.spectralNorm (E i) ≤ Λ := by
    have h := hgood (block i)
    rw [npmBlockError_def, npmBlockPopulation_def, hblockval i hi] at h
    simpa only [Matrix.spectralNorm_eq_l2OpNorm] using h
  have hshift (i : ℕ) (hi : i + 1 ≤ n) :
      Matrix.spectralNorm ((Matrix.complCols k hkp.le (Qm (i + 1)))ᵀ *
        Matrix.topCols k hkp.le (Qm i)) ≤ 2 * ((B : ℝ) * Γ) / δ := by
    have hi' : i ≤ n := by omega
    have hspacing := completeBlockLast_succ_spacing hB (block i) (block (i + 1))
      (by rw [hblockval i hi', hblockval (i + 1) hi])
    apply θ.temporal.observation_eigenframe_drift_le hk hkp hδ σ
      (endpoint i) (endpoint (i + 1)) hspacing.1 (hQ _) (hQ _) ?_ hsmall
    simpa only [endpoint, hspacing.2] using (le_refl ((B : ℝ) * Γ))
  have hsum (i : ℕ) : M i + E i = npmBlock B x i := by dsimp only [E]; abel
  have hprevious := npm_fixed_data_failure_rational hk hkp B x M Qm E dm hreg n
    (fun i _ ↦ hQ (endpoint i)) (fun i _ ↦ hgap (endpoint i))
    (fun i _ ↦ htail (endpoint i)) hE hshift hsum hτ
  rw [← hn] at hprevious
  have hlast : endpoint n = lastSampledIndex hB hL := by
    apply congrArg (completeBlockLast hB)
    apply Fin.ext
    simp only [block, min_self, lastCompleteBlock_val]
    rfl
  have herror (G : SignalMatrix p k) :
      Matrix.spectralNorm (Matrix.topCols k hkp.le (Qm n) *
        (Matrix.topCols k hkp.le (Qm n))ᵀ -
          npmIterate hkp.le B x G (T / B) * (npmIterate hkp.le B x G (T / B))ᵀ) =
        ‖signalProjection (θ.signal (lastSampledIndex hB hL)) -
          Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)
            (npmIterate hkp.le B x G (T / B) * (npmIterate hkp.le B x G (T / B))ᵀ)‖ := by
    rw [← norm_toEuclideanCLM_sub_eq_spectralNorm]
    dsimp only [Qm]
    rw [hprojection, hlast]
  simpa only [herror] using hprevious

/-- NPM's last consumed sample precedes the terminal observation. -/
theorem lastSampledIndex_le_terminal {T B : ℕ} (hB : 0 < B) (hL : 0 < T / B)
    (hT : 0 < T) : (lastSampledIndex hB hL).val ≤ (terminalIndex T hT).val := by
  rw [lastSampledIndex_val, terminalIndex_val]
  exact Nat.sub_le_sub_right (Nat.div_mul_le_self T B) 1

/-- The discarded suffix contains fewer than one complete block of observations. -/
theorem lastSampledIndex_gap_lt {T B : ℕ} (hB : 0 < B) (hL : 0 < T / B)
    (hT : 0 < T) :
    (terminalIndex T hT).val - (lastSampledIndex hB hL).val < B := by
  rw [lastSampledIndex_val, terminalIndex_val]
  have hprod : 0 < T / B * B := Nat.mul_pos hL hB
  have hmod := Nat.mod_lt T hB
  have hdecomp := Nat.mod_add_div T B
  rw [Nat.mul_comm B (T / B)] at hdecomp
  omega

/-- At the true terminal time, the unconsumed suffix costs at most `2 B Γ / δ`. -/
theorem npm_conditional_terminal_failure {p k T B : ℕ} {δ Γ μ κ Λ : ℝ}
    (hk : 0 < k) (hkp : k < p) (hδ : 0 < δ) (hΓ : 0 ≤ Γ) (hΛ : 0 < Λ)
    (hbudget : Λ ≤ δ / 16) (hdrift : (5 / 2 : ℝ) * ((B : ℝ) * Γ) ≤ Λ)
    (hB : 0 < B) (hL : 0 < T / B) (hT : 0 < T)
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ)
    (hgapnoise : (12 / 17 : ℝ) * σ ^ 2 ≤ δ)
    (x : ObservationPath p T) (hgood : ∀ ℓ : Fin (T / B), ‖npmBlockError θ σ hB ℓ x‖ ≤ Λ)
    {τ : ℝ} (hτ : 0 < τ) :
    (stdGaussianMatrix p k).real {G |
      4 * Λ / δ + 2 * ((B : ℝ) * Γ) / δ +
          6 * Real.exp 1 * (625 / 904 : ℝ) ^ (T / B) * τ *
            Real.sqrt ((p : ℝ) * k) < npmLoss hkp.le B hL hδ hT θ (x, G)} ≤
      τ⁻¹ + Real.exp (-(p : ℝ) / 2) := by
  have hsmall : (B : ℝ) * Γ ≤ δ / 4 := by linarith
  have hD : (((terminalIndex T hT).val - (lastSampledIndex hB hL).val : ℕ) : ℝ) * Γ ≤
      (B : ℝ) * Γ := by
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (lastSampledIndex_gap_lt hB hL hT).le) hΓ
  have hprojection := θ.temporal.projection_drift_le hk hkp hδ
    (lastSampledIndex hB hL) (terminalIndex T hT)
    (lastSampledIndex_le_terminal hB hL hT) hD hsmall
  have hprevious := npm_conditional_initialization_failure hk hkp hδ hΓ hΛ hbudget
    hdrift hB hL θ σ hgapnoise x hgood hτ
  refine (measureReal_mono fun G hG ↦ ?_).trans hprevious
  -- Unfold membership in the terminal-error event.
  change 4 * Λ / δ + 2 * ((B : ℝ) * Γ) / δ +
    6 * Real.exp 1 * (625 / 904 : ℝ) ^ (T / B) * τ *
      Real.sqrt ((p : ℝ) * k) < npmLoss hkp.le B hL hδ hT θ (x, G) at hG
  rw [npmLoss_eq_norm] at hG
  have htriangle := norm_add_le
    (signalProjection (θ.signal (terminalIndex T hT)) -
      signalProjection (θ.signal (lastSampledIndex hB hL)))
    (signalProjection (θ.signal (lastSampledIndex hB hL)) -
      Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)
        (npmIterate hkp.le B x G (T / B) * (npmIterate hkp.le B x G (T / B))ᵀ))
  rw [sub_add_sub_cancel] at htriangle
  -- Unfold the earlier-time failure event before applying the triangle bound.
  change 4 * Λ / δ +
    6 * Real.exp 1 * (625 / 904 : ℝ) ^ (T / B) * τ *
      Real.sqrt ((p : ℝ) * k) < _
  dsimp only [Prod.fst, Prod.snd] at hG
  linarith

end

end

end Papers.arxiv_1902_03223
