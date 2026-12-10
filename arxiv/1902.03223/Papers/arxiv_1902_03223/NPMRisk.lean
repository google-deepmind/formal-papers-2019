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

public import Papers.arxiv_1902_03223.NPMTheoremThree

import TauCeti.Analysis.InnerProductSpace.Projection.Gap
import Mathlib.Tactic.Positivity

/-!
# Expected error of the actual NPM estimator

Every execution returns a genuine subspace. Its loss is bounded by one, so the source's
high-probability estimate gives a finite expected-error bound without any moment assumption
on the algorithm itself.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix Matrix.Norms.L2Operator

theorem npmLoss_nonneg {p k T : ℕ} {δ Γ μ κ : ℝ} (hkp : k ≤ p)
    (B : ℕ) (hL : 0 < T / B) (hδ : 0 < δ) (hT : 0 < T)
    (θ : PCAParameter p k T δ Γ μ κ) (z : ObservationPath p T × SignalMatrix p k) :
    0 ≤ npmLoss hkp B hL hδ hT θ z := by
  rw [npmLoss_eq_norm]
  exact norm_nonneg _

theorem npmLoss_le_one {p k T : ℕ} {δ Γ μ κ : ℝ} (hkp : k ≤ p)
    (B : ℕ) (hL : 0 < T / B) (hδ : 0 < δ) (hT : 0 < T)
    (θ : PCAParameter p k T δ Γ μ κ) (z : ObservationPath p T × SignalMatrix p k) :
    npmLoss hkp B hL hδ hT θ z ≤ 1 := by
  have hQ := npmIterate_isOrthonormalCols_of_pos hkp B z.fst z.snd hL
  rw [npmLoss_eq_norm, ← signalProjection_eq_frameProjection hQ,
    signalProjection_def, signalProjection_def, ← Submodule.projectionGap_def]
  exact Submodule.projectionGap_le_one _ _

theorem integrable_npmLoss {p k T : ℕ} {δ Γ μ κ : ℝ} (hkp : k ≤ p)
    (B : ℕ) (hL : 0 < T / B) (hδ : 0 < δ) (hT : 0 < T)
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ) :
    Integrable (npmLoss hkp B hL hδ hT θ) (initializedObservationLaw θ σ) := by
  apply (integrable_const (1 : ℝ)).mono'
    (measurable_npmLoss hkp B hL hδ hT θ).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun z ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (npmLoss_nonneg hkp B hL hδ hT θ z)]
    exact npmLoss_le_one hkp B hL hδ hT θ z

/-- The source's tail-to-expectation consequence, with all finite failure terms retained. -/
theorem theoremThree_expectation :
    ∃ K C D : ℝ, 0 < K ∧ 0 < C ∧ 0 < D ∧
      ∀ {p k T : ℕ} {δ Γ μ κ : ℝ},
        ∀ (_hk : 0 < k) (hkp : k < p) (hT : 0 < T) (hδ : 0 < δ),
          0 < κ → 0 < Γ → 1 ≤ μ →
          ∀ (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ),
            (12 / 17 : ℝ) * σ ^ 2 ≤ δ →
            let v := npmVarianceScale p k K κ δ μ σ
            let q := Real.log (2 * p * (T : ℝ) ^ 2)
            let M := npmMaxNormScale p k T D K κ δ μ σ
            let B := balancedBlockLength (v * q) Γ
            Γ ^ 2 ≤ v * q →
            Γ ^ 2 * M ^ 6 * q ^ 2 ≤ v ^ 4 →
            Γ * (v * q) ≤ (δ / (16 * (2 * C + 6))) ^ 3 →
            ∀ (hL : 0 < T / B),
              Real.log (6 * Real.exp 1 * T * Real.sqrt ((p : ℝ) * k)) /
                Real.log ((7 / 10 : ℝ) * (904 / 625)) ≤ ((T / B : ℕ) : ℝ) →
              (∫ z, npmLoss hkp.le B hL hδ hT θ z ∂initializedObservationLaw θ σ) ≤
                (8 * C + 28) * Real.signedCbrt (Γ * (v * q)) / δ +
                  (7 / 10 : ℝ) ^ (T / B) + 2 / (T : ℝ) + Real.exp (-(p : ℝ) / 2) := by
  obtain ⟨K, C, D, hK, hC, hD, htheorem⟩ := theoremThree
  refine ⟨K, C, D, hK, hC, hD, fun {p k T} {δ Γ μ κ} hk hkp hT hδ hκ hΓ hμ
    θ σ hgapnoise ↦ ?_⟩
  dsimp only
  intro hround hbernstein hsmall hL hburnin
  let v := npmVarianceScale p k K κ δ μ σ
  let q := Real.log (2 * p * (T : ℝ) ^ 2)
  let B := balancedBlockLength (v * q) Γ
  let R := (8 * C + 28) * Real.signedCbrt (Γ * (v * q)) / δ +
    (7 / 10 : ℝ) ^ (T / B)
  have hgood := htheorem hk hkp hT hδ hκ hΓ hμ θ σ hgapnoise
    hround hbernstein hsmall hL hburnin
  have hμpos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ
  have hv : 0 < v := npmVarianceScale_pos hk hK hκ hδ hμpos
  have hq : 0 < q := npm_log_level_pos (lt_trans hk hkp) hT
  have hr : 0 ≤ Real.signedCbrt (Γ * (v * q)) :=
    Real.signedCbrt_nonneg_iff.mpr (by positivity)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hmeas := measurableSet_le (measurable_npmLoss hkp.le B hL hδ hT θ)
    (measurable_const (a := R))
  have hsum := measureReal_add_measureReal_compl (μ := initializedObservationLaw θ σ) hmeas
  have hcompl : {z | npmLoss hkp.le B hL hδ hT θ z ≤ R}ᶜ =
      {z | R < npmLoss hkp.le B hL hδ hT θ z} := by ext z; simp
  rw [hcompl, probReal_univ] at hsum
  have htail : (initializedObservationLaw θ σ).real {z | R < npmLoss hkp.le B hL hδ hT θ z} ≤
      2 / (T : ℝ) + Real.exp (-(p : ℝ) / 2) := by
    -- Use the local finite-sample radius `R` in the theorem's success guarantee.
    change 1 - 2 / (T : ℝ) - Real.exp (-(p : ℝ) / 2) ≤
      (initializedObservationLaw θ σ).real {z | npmLoss hkp.le B hL hδ hT θ z ≤ R} at hgood
    linarith
  have h := bounded_loss_expectation_le_of_tail (initializedObservationLaw θ σ)
    (measurable_npmLoss hkp.le B hL hδ hT θ) (npmLoss_nonneg hkp.le B hL hδ hT θ)
    (npmLoss_le_one hkp.le B hL hδ hT θ) hR htail
  -- Use the local finite-sample radius `R` in the expected-loss bound.
  change (∫ z, npmLoss hkp.le B hL hδ hT θ z ∂initializedObservationLaw θ σ) ≤
    R + 2 / (T : ℝ) + Real.exp (-(p : ℝ) / 2)
  linarith

end

end

end Papers.arxiv_1902_03223
