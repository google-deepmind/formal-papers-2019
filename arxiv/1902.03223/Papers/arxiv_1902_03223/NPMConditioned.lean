/-
Copyright (c) 2026 Minchan Jeong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1902_03223.NPMTracking
public import Papers.arxiv_1902_03223.NPMConcentration

import Mathlib.Tactic.FunProp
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
  have hendval (i : ℕ) (hi : i ≤ n) : (endpoint i).val = i * B + B - 1 := by
    change (completeBlockLast hB (block i)).val = _
    rw [completeBlockLast_val, hblockval i hi]
  have hframes (t : Fin T) := exists_observation_eigendecomp hk hkp hδ (θ.signal t)
    (((inTemporalUncertainty_iff δ Γ μ θ.signal).mp θ.temporal).2.1 t) σ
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
    have horder : (endpoint i).val ≤ (endpoint (i + 1)).val := by
      rw [hendval i hi', hendval (i + 1) hi, Nat.add_mul, Nat.one_mul]
      omega
    have hdiff : (endpoint (i + 1)).val - (endpoint i).val = B := by
      rw [hendval i hi', hendval (i + 1) hi, Nat.add_mul, Nat.one_mul]
      omega
    have hD : Matrix.spectralNorm (M i - M (i + 1)) ≤ (B : ℝ) * Γ := by
      rw [Matrix.spectralNorm_sub_rev]
      have h := θ.temporal.observationCovariance_drift_le σ (endpoint i) (endpoint (i + 1))
        horder
      simpa only [hdiff] using h
    have hgap' : δ ≤ (M i).singularValue (k - 1) - (M i).singularValue k := by
      have h := hgap (endpoint i)
      rw [show (M i).singularValue k = σ ^ 2 from htail (endpoint i)]
      linarith
    exact covariance_eigenframe_drift hk hkp (hQ (endpoint i)) (hQ (endpoint (i + 1)))
      hδ hgap' hD hsmall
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
  change 4 * Λ / δ +
    6 * Real.exp 1 * (625 / 904 : ℝ) ^ (T / B) * τ *
      Real.sqrt ((p : ℝ) * k) < _
  dsimp only [Prod.fst, Prod.snd] at hG
  linarith

end

end

end Papers.arxiv_1902_03223
