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

public import Papers.arxiv_1902_03223.GaussianHardFamily
public import Papers.arxiv_1902_03223.GaussianBudget
public import Papers.arxiv_1902_03223.AtomicLowerBound

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The minimax lower bound of Theorem 1

This file combines concrete Gaussian packing families, the corrected integer
window information budget, and the actual atomic short-window construction.
The final theorem applies to the source's genuine Euclidean observation model
and Grassmannian loss, even under the stricter i.i.d. coordinate-noise condition.
The Gaussian-subclass assumption is explicit as `κ² ≥ 8/3`.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The normalized target rate is nonnegative on the source's domain. -/
theorem lowerBoundRate_nonneg (T : ℕ) {g b : ℝ} (hg : 0 ≤ g) (hb : 0 ≤ b) :
    0 ≤ lowerBoundRate T g b := by
  rw [lowerBoundRate_def]
  apply le_min (by norm_num)
  exact add_nonneg (Real.signedCbrt_nonneg_iff.mpr (mul_nonneg hg hb)) (Real.sqrt_nonneg _)

/-- The stationary Gaussian family proves the finite-sample component in the
original dimensions `p,k`, for every nonnegative drift budget. -/
theorem theoremOne_stationary_component {p k T : ℕ}
    (hk : 0 < k) (hpk : 2 * k < p) (hT : 0 < T) {δ Γ μ κ σ : ℝ}
    (hδ : 0 < δ) (hΓ : 0 ≤ Γ) (hμ : 1 ≤ μ) (hκ : 0 < κ)
    (hκsq : (8 : ℝ) / 3 ≤ κ ^ 2) (hσ : 0 < σ) :
    ENNReal.ofReal ((3 : ℝ) / 12800 *
      min 1 (Real.sqrt (((p : ℝ) * σ ^ 2 * (σ ^ 2 + δ) / δ ^ 2) / T))) ≤
      iidPcaMinimaxRisk p k T δ Γ μ κ σ hT := by
  let b := (p : ℝ) * σ ^ 2 * (σ ^ 2 + δ) / δ ^ 2
  let ε := stationaryTolerance T b
  have hp : 0 < p := by omega
  have hb : 0 < b := pca_noise_scale_pos p hp hδ hσ
  have hε0 : 0 < ε := stationaryTolerance_pos T hT hb
  have hε : ε ≤ 1 / 4 := by
    have h := stationaryTolerance_le_hundredth T b
    dsimp [ε]
    linarith
  have hm : 2 ≤ p - k := by omega
  have hpm : p ≤ 2 * (p - k) := by omega
  have hinfo := stationaryGaussian_information_fits
    (N := 2 ^ (p - k)) (le_refl _) hpm hT hb
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hinfo
  have hbudget : δ ^ 2 / (4 * σ ^ 2 * (σ ^ 2 + δ)) * (T : ℝ) * (2 * ε ^ 2) ≤
      Real.log ((2 : ℝ) ^ (p - k)) / 4 := by
    calc
      _ = (δ ^ 2 / (4 * σ ^ 2 * (σ ^ 2 + δ))) * ((T : ℝ) * (2 * ε ^ 2)) :=
        by ring
      _ = ((p : ℝ) / 2) * ((T : ℝ) * ε ^ 2 / b) :=
        stationary_information_normalize p T hp hδ hσ
      _ ≤ _ := hinfo
  have h := stationary_gaussian_packing_lower_bound (p - k) (k - 1) T hm hT
    hε0 hε hδ hΓ hμ hκ hκsq hσ hbudget
  have hpdim : (1 + (p - k)) + (k - 1) = p := by omega
  have hkdim : 1 + (k - 1) = k := by omega
  rw [hpdim, hkdim] at h
  have hconst : 3 * ε / 128 = (3 : ℝ) / 12800 * min 1 (Real.sqrt (b / T)) := by
    dsimp [ε]
    rw [stationaryTolerance_def]
    ring
  rw [hconst] at h
  exact h

/-- In the long-window noise regime, the rounded Gaussian family proves the
cube-root drift component, with the source's exact normalized noise scale. -/
theorem theoremOne_drift_component {p k T : ℕ}
    (hk : 0 < k) (hpk : 2 * k < p) (hT : 0 < T) {δ Γ μ κ σ : ℝ}
    (hδ : 0 < δ) (hΓ : 0 < Γ) (hμ : 1 ≤ μ) (hκ : 0 < κ)
    (hκsq : (8 : ℝ) / 3 ≤ κ ^ 2) (hσ : 0 < σ)
    (hregime : (Γ / δ) ^ 2 ≤ (p : ℝ) * σ ^ 2 * (σ ^ 2 + δ) / δ ^ 2) :
    ENNReal.ofReal ((3 : ℝ) / 12800 *
      min 1 (Real.signedCbrt ((Γ / δ) *
        ((p : ℝ) * σ ^ 2 * (σ ^ 2 + δ) / δ ^ 2)))) ≤
      iidPcaMinimaxRisk p k T δ Γ μ κ σ hT := by
  let g := Γ / δ
  let b := (p : ℝ) * σ ^ 2 * (σ ^ 2 + δ) / δ ^ 2
  let ε := driftTolerance g b
  let duration := 6 * ε / g
  have hp : 0 < p := by omega
  have hg : 0 < g := div_pos hΓ hδ
  have hb : 0 < b := pca_noise_scale_pos p hp hδ hσ
  have hε0 : 0 < ε := driftTolerance_pos hg hb
  have hε : ε ≤ 1 / 4 := by
    have h := driftTolerance_le_hundredth g b
    dsimp [ε]
    linarith
  have hd : 0 < duration := by dsimp [duration]; positivity
  have hdrift : δ * (6 * ε / duration) ≤ Γ := by
    have hs : 6 * ε / duration = g := by dsimp [duration]; field_simp
    rw [hs]
    dsimp [g]
    rw [mul_comm δ, div_mul_cancel₀ Γ hδ.ne']
  have hm : 2 ≤ p - k := by omega
  have hpm : p ≤ 2 * (p - k) := by omega
  have hinfo := driftGaussian_information_fits
    (N := 2 ^ (p - k)) (le_refl _) hpm hg hb hregime
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hinfo
  have hcoeff : 0 ≤ δ ^ 2 / (4 * σ ^ 2 * (σ ^ 2 + δ)) := by positivity
  have hbudget : δ ^ 2 / (4 * σ ^ 2 * (σ ^ 2 + δ)) *
      min (T : ℝ) (duration + 1) * (2 * ε ^ 2) ≤
      Real.log ((2 : ℝ) ^ (p - k)) / 4 := by
    calc
      _ ≤ δ ^ 2 / (4 * σ ^ 2 * (σ ^ 2 + δ)) * (duration + 1) * (2 * ε ^ 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hcoeff) (by positivity)
      _ = (δ ^ 2 / (4 * σ ^ 2 * (σ ^ 2 + δ))) * (2 * ε ^ 2 * (6 * ε / g + 1)) :=
        by dsimp [duration]; ring
      _ = ((p : ℝ) / 2) * (6 * ε ^ 3 / (g * b) + ε ^ 2 / b) :=
        drift_information_normalize p hp hδ hσ hg
      _ ≤ _ := hinfo
  have h := terminal_gaussian_packing_lower_bound (p - k) (k - 1) T hm hT
    hε0 hε hd hδ hΓ.le hμ hκ hκsq hσ hdrift hbudget
  have hpdim : (1 + (p - k)) + (k - 1) = p := by omega
  have hkdim : 1 + (k - 1) = k := by omega
  rw [hpdim, hkdim] at h
  have hconst : 3 * ε / 128 = (3 : ℝ) / 12800 * min 1 (Real.signedCbrt (g * b)) := by
    dsimp [ε]
    rw [driftTolerance_def]
    ring
  rw [hconst] at h
  exact h

/-- **Theorem 1, normalized form.** The genuine i.i.d. statistical model has minimax
risk at least `1/10000` times the saturated sum of the drift and sampling rates.
The proof covers zero noise, zero drift, and both integer-window regimes. -/
theorem theoremOne_iid {p k T : ℕ}
    (hk : 0 < k) (hpk : 2 * k < p) (hT : 0 < T) {δ Γ μ κ σ : ℝ}
    (hδ : 0 < δ) (hΓ : 0 ≤ Γ) (hΓδ : Γ < δ) (hμ : 1 ≤ μ)
    (hκ : 0 < κ) (hκsq : (8 : ℝ) / 3 ≤ κ ^ 2) (hσ : 0 ≤ σ) :
    ENNReal.ofReal
      (lowerBoundRate T (Γ / δ) ((p : ℝ) * σ ^ 2 * (σ ^ 2 + δ) / δ ^ 2) / 10000) ≤
      iidPcaMinimaxRisk p k T δ Γ μ κ σ hT := by
  by_cases hσ0 : σ = 0
  · subst σ
    simp [lowerBoundRate_def]
  have hσpos : 0 < σ := lt_of_le_of_ne hσ (Ne.symm hσ0)
  let g := Γ / δ
  let b := (p : ℝ) * σ ^ 2 * (σ ^ 2 + δ) / δ ^ 2
  have hg : 0 ≤ g := div_nonneg hΓ hδ.le
  have hb : 0 < b := pca_noise_scale_pos p (by omega) hδ hσpos
  have hrate0 : 0 ≤ lowerBoundRate T g b := lowerBoundRate_nonneg T hg hb.le
  by_cases hregime : b ≤ g ^ 2
  · have hatomic := theoremOne_shortWindow_iid hk (by omega) hT hδ hΓ hΓδ.le hμ
      hκ (by linarith : 2 ≤ κ ^ 2) hregime
    apply (ENNReal.ofReal_le_ofReal ?_).trans hatomic
    -- Use the drift ratio `g` and noise budget `b` in the atomic rate comparison.
    change lowerBoundRate T g b / 10000 ≤ lowerBoundRate T g b / 16
    nlinarith
  have hstationary := theoremOne_stationary_component hk hpk hT hδ hΓ hμ hκ hκsq hσpos
  by_cases hΓ0 : Γ = 0
  · have hg0 : g = 0 := by simp [g, hΓ0]
    apply (ENNReal.ofReal_le_ofReal ?_).trans hstationary
    -- Use the local drift ratio `g` and noise budget `b` in the stationary comparison.
    change lowerBoundRate T g b / 10000 ≤ (3 : ℝ) / 12800 * min 1 (Real.sqrt (b / T))
    rw [hg0, lowerBoundRate_def]
    simp only [zero_mul, Real.signedCbrt_zero, zero_add]
    have hs0 : 0 ≤ min 1 (Real.sqrt (b / T)) := le_min (by norm_num) (Real.sqrt_nonneg _)
    nlinarith
  have hΓpos : 0 < Γ := lt_of_le_of_ne hΓ (Ne.symm hΓ0)
  have hdrift := theoremOne_drift_component hk hpk hT hδ hΓpos hμ hκ hκsq hσpos
    (le_of_not_ge hregime)
  have hc0 : 0 ≤ Real.signedCbrt (g * b) :=
    Real.signedCbrt_nonneg_iff.mpr (mul_nonneg hg hb.le)
  have hs0 : 0 ≤ Real.sqrt (b / T) := Real.sqrt_nonneg _
  have hsum := saturated_sum_le_twice_max hc0 hs0
  have hd0 : 0 ≤ min 1 (Real.signedCbrt (g * b)) := le_min (by norm_num) hc0
  have ht0 : 0 ≤ min 1 (Real.sqrt (b / T)) := le_min (by norm_num) hs0
  rcases le_total (min 1 (Real.signedCbrt (g * b))) (min 1 (Real.sqrt (b / T))) with hle | hle
  · rw [max_eq_right hle] at hsum
    apply (ENNReal.ofReal_le_ofReal ?_).trans hstationary
    -- Use the local drift ratio `g` and noise budget `b` in the stationary comparison.
    change lowerBoundRate T g b / 10000 ≤ (3 : ℝ) / 12800 * min 1 (Real.sqrt (b / T))
    rw [lowerBoundRate_def]
    nlinarith
  · rw [max_eq_left hle] at hsum
    apply (ENNReal.ofReal_le_ofReal ?_).trans hdrift
    -- Use the local drift ratio `g` and noise budget `b` in the drifting comparison.
    change lowerBoundRate T g b / 10000 ≤ (3 : ℝ) / 12800 * min 1 (Real.signedCbrt (g * b))
    rw [lowerBoundRate_def]
    nlinarith

/-- The same explicit lower bound holds for the larger independent-coordinate model. -/
theorem theoremOne {p k T : ℕ}
    (hk : 0 < k) (hpk : 2 * k < p) (hT : 0 < T) {δ Γ μ κ σ : ℝ}
    (hδ : 0 < δ) (hΓ : 0 ≤ Γ) (hΓδ : Γ < δ) (hμ : 1 ≤ μ)
    (hκ : 0 < κ) (hκsq : (8 : ℝ) / 3 ≤ κ ^ 2) (hσ : 0 ≤ σ) :
    ENNReal.ofReal
      (lowerBoundRate T (Γ / δ) ((p : ℝ) * σ ^ 2 * (σ ^ 2 + δ) / δ ^ 2) / 10000) ≤
      pcaMinimaxRisk p k T δ Γ μ κ σ hT :=
  (theoremOne_iid hk hpk hT hδ hΓ hΓδ hμ hκ hκsq hσ).trans
    (iidPcaMinimaxRisk_le p k T δ Γ μ κ σ hT)

/-- The normalized cube-root/square-root expression is exactly the displayed rate
in the source theorem, including its `1/√T` factor. -/
theorem lowerBoundRate_eq_source (T : ℕ) {g b : ℝ} (hg : 0 ≤ g) (hb : 0 ≤ b) :
    lowerBoundRate T g b =
      min 1 (g ^ ((1 : ℝ) / 3) * b ^ ((1 : ℝ) / 3) +
        (1 / Real.sqrt T) * b ^ ((1 : ℝ) / 2)) := by
  rw [lowerBoundRate_def, driftRate_eq_rpow hg hb, Real.sqrt_div hb]
  congr 2
  rw [Real.sqrt_eq_rpow]
  ring

/-- Theorem 1 with the exact rate expression displayed in the paper. -/
theorem theoremOne_source_iid {p k T : ℕ}
    (hk : 0 < k) (hpk : 2 * k < p) (hT : 0 < T) {δ Γ μ κ σ : ℝ}
    (hδ : 0 < δ) (hΓ : 0 ≤ Γ) (hΓδ : Γ < δ) (hμ : 1 ≤ μ)
    (hκ : 0 < κ) (hκsq : (8 : ℝ) / 3 ≤ κ ^ 2) (hσ : 0 ≤ σ) :
    ENNReal.ofReal ((min 1 ((Γ / δ) ^ ((1 : ℝ) / 3) *
      ((p : ℝ) * σ ^ 2 * (σ ^ 2 + δ) / δ ^ 2) ^ ((1 : ℝ) / 3) +
      (1 / Real.sqrt T) *
        ((p : ℝ) * σ ^ 2 * (σ ^ 2 + δ) / δ ^ 2) ^ ((1 : ℝ) / 2))) / 10000) ≤
      iidPcaMinimaxRisk p k T δ Γ μ κ σ hT := by
  rw [← lowerBoundRate_eq_source T (div_nonneg hΓ hδ.le) (by positivity)]
  exact theoremOne_iid hk hpk hT hδ hΓ hΓδ hμ hκ hκsq hσ

/-- **Theorem 1, per-estimator form.** Every randomized measurable estimator has
an actual admissible i.i.d. parameter at which its expected subspace loss is at
least the displayed rate with universal constant `1/20000`.

The half-constant obtains an actual parameter from the supremum without assuming
that a worst-case parameter exists by compactness. The zero-rate case is supplied
by the concrete atomic parameter construction. -/
theorem theoremOne_for_estimator {p k T : ℕ}
    (hk : 0 < k) (hpk : 2 * k < p) (hT : 0 < T) {δ Γ μ κ σ : ℝ}
    (hδ : 0 < δ) (hΓ : 0 ≤ Γ) (hΓδ : Γ < δ) (hμ : 1 ≤ μ)
    (hκ : 0 < κ) (hκsq : (8 : ℝ) / 3 ≤ κ ^ 2) (hσ : 0 ≤ σ)
    (K : Kernel (ObservationPath p T) (PrincipalSubspace p k)) [IsMarkovKernel K] :
    ∃ θ : IidPCAParameter p k T δ Γ μ κ,
      ENNReal.ofReal
        (lowerBoundRate T (Γ / δ) ((p : ℝ) * σ ^ 2 * (σ ^ 2 + δ) / δ ^ 2) / 20000) ≤
        ∫⁻ Q, terminalLoss hT θ.val Q ∂(K ∘ₘ θ.val.law σ) := by
  let r := lowerBoundRate T (Γ / δ) ((p : ℝ) * σ ^ 2 * (σ ^ 2 + δ) / δ ^ 2)
  have hr : 0 ≤ r := lowerBoundRate_nonneg T (div_nonneg hΓ hδ.le) (by positivity)
  by_cases hr0 : r = 0
  · obtain ⟨θ₀, _⟩ := exists_atomic_pca_pair (p := p) (k := k) (T := T) (Γ := Γ)
      hk (by omega) hT hδ hμ hκ
      (by linarith : 2 ≤ κ ^ 2) (g := 0) (by norm_num) (by norm_num)
      (by simpa using hΓ) σ
    refine ⟨θ₀, ?_⟩
    -- Use the local scalar `r` for the full lower-bound rate.
    change ENNReal.ofReal (r / 20000) ≤ _
    simp [hr0]
  have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  have hmain := theoremOne_iid hk hpk hT hδ hΓ hΓδ hμ hκ hκsq hσ
  rw [iidPcaMinimaxRisk_def, Statistics.MinimaxBounds.randomizedMinimaxRisk_def] at hmain
  have hsup : ENNReal.ofReal (r / 10000) ≤
      ⨆ θ : IidPCAParameter p k T δ Γ μ κ,
        Statistics.MinimaxBounds.randomizedRisk
          (fun η : IidPCAParameter p k T δ Γ μ κ ↦ η.val.law σ)
          (fun η ↦ terminalLoss hT η.val) K θ :=
    hmain.trans (iInf₂_le K (inferInstance : IsMarkovKernel K))
  have hstrict : ENNReal.ofReal (r / 20000) < ENNReal.ofReal (r / 10000) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  obtain ⟨θ, hθ⟩ := lt_iSup_iff.mp (hstrict.trans_le hsup)
  refine ⟨θ, ?_⟩
  simpa only [Statistics.MinimaxBounds.randomizedRisk_def] using hθ.le

/-- A concrete nondegenerate instance of the complete minimax theorem:
`p=3,k=1,T=1,δ=1,Γ=1/2,μ=1,κ=2,σ=1`. Its saturated rate equals one. -/
theorem theoremOne_nonvacuous_witness :
    ENNReal.ofReal (1 / 10000 : ℝ) ≤
      iidPcaMinimaxRisk 3 1 1 1 (1 / 2) 1 2 1 (by decide) := by
  have h := theoremOne_iid (p := 3) (k := 1) (T := 1)
    (by norm_num) (by norm_num) (by norm_num)
    (δ := 1) (Γ := 1 / 2) (μ := 1) (κ := 2) (σ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hroot : (1 : ℝ) ≤ Real.sqrt 6 :=
    (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 6)).mpr (by norm_num)
  have hc : 0 ≤ Real.signedCbrt 3 := Real.signedCbrt_nonneg_iff.mpr (by norm_num)
  have hrate : lowerBoundRate 1 (1 / 2) 6 = 1 := by
    rw [lowerBoundRate_def]
    norm_num only [Nat.cast_one, div_one]
    apply min_eq_left
    linarith
  norm_num at h
  rwa [hrate] at h

end

end

end Papers.arxiv_1902_03223
