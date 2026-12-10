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

public import Papers.arxiv_1902_03223.OjaConvergence
public import Papers.arxiv_1902_03223.OjaRates
public import Papers.arxiv_1902_03223.OjaSpectralRates

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 5 with explicit finite parameter conditions

The implemented Oja iterate processes all `T` observations, including an incomplete
final block at the original reciprocal-integer learning rate. The theorem chooses
the balanced integer block and derives every probabilistic and amplification
hypothesis. The finite conditioning bias and logarithmic burn-in are explicit.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory

/-- The strict rational gain margin absorbs the full initialization prefactor. -/
theorem amplification_initialization_tail_burnin {δ noise Λ ε η c : ℝ}
    (hreg : AmplificationRegime δ noise Λ ε η) (hc : 0 < c) (L : ℕ)
    (hL : Real.log c / Real.log ((7 / 10 : ℝ) * (904 / 625)) ≤ (L : ℝ)) :
    c * (amplificationGain δ noise Λ ε η)⁻¹ ^ L ≤ (7 / 10 : ℝ) ^ L := by
  have hinv : (amplificationGain δ noise Λ ε η)⁻¹ ≤ (625 / 904 : ℝ) := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 904 / 625)
      (amplificationGain_lower hreg)
    norm_num only [one_div_div] at h
    simpa only [one_div] using h
  have hpow := pow_le_pow_left₀
    (inv_nonneg.mpr (by linarith [amplificationGain_gt_ten_sevenths hreg])) hinv L
  exact (mul_le_mul_of_nonneg_left hpow hc.le).trans
    (npm_initialization_tail_absorbed hc L hL)

/-- The explicit finite coefficient multiplying the cube-root statistical term. -/
def ojaRateCoefficient (a b δ : ℝ) : ℝ :=
  4 * (Real.exp a * (40 * Real.exp (a + b) + 4) + 10 * Real.exp (a + b) * δ)

theorem ojaRateCoefficient_def (a b δ : ℝ) :
    ojaRateCoefficient a b δ =
      4 * (Real.exp a * (40 * Real.exp (a + b) + 4) + 10 * Real.exp (a + b) * δ) := by rfl

/-- The powered signal gap is bounded by the total population scale, including retained bias. -/
theorem ojaSpectralGap_le_total_scale {B : ℕ} {δ μ σ b : ℝ} (hB : 0 < B)
    (hδ : 0 ≤ δ) (hμ : 1 ≤ μ) (hb : 0 ≤ b) :
    ojaSpectralGap B δ σ ≤ δ * Real.exp (μ * δ + σ ^ 2 + b) := by
  apply (ojaSpectralGap_bounds hB (σ := σ) hδ).2.trans
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hδ
  have hmul := mul_le_mul_of_nonneg_right hμ hδ
  nlinarith

/-- Budget, drift, and burn-in bounds control the actual terminal Oja radius. -/
theorem oja_terminal_radius_le_of_budget {p k T B : ℕ} {a b δ Γ w g noise Λ η : ℝ}
    (hp : 0 < p) (hk : 0 < k) (hT : 0 < T) (hδ : 0 < δ) (hΛ : 0 < Λ)
    (hgap : δ ≤ g) (hreg : AmplificationRegime g noise Λ (4 * Λ / g) η)
    (hbudget : Λ ≤ 10 * Real.exp (a + b) * Real.signedCbrt (Γ * w))
    (hdrift : (B : ℝ) * Γ ≤ 2 * Real.signedCbrt (Γ * w))
    (hburn : Real.log (6 * Real.exp 1 * T * Real.sqrt ((p : ℝ) * k)) /
      Real.log ((7 / 10 : ℝ) * (904 / 625)) ≤ ((T / B : ℕ) : ℝ)) :
    4 * (Real.exp a * (4 * Λ / g + 2 * ((B : ℝ) * Γ) / δ +
      6 * Real.exp 1 * (amplificationGain g noise Λ (4 * Λ / g) η)⁻¹ ^ (T / B) * T *
        Real.sqrt ((p : ℝ) * k)) + Λ) ≤
      ojaRateCoefficient a b δ * Real.signedCbrt (Γ * w) / δ +
        4 * Real.exp a * (7 / 10 : ℝ) ^ (T / B) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hc : 0 < 6 * Real.exp 1 * T * Real.sqrt ((p : ℝ) * k) := by positivity
  have htail : 6 * Real.exp 1 *
      (amplificationGain g noise Λ (4 * Λ / g) η)⁻¹ ^ (T / B) * T *
        Real.sqrt ((p : ℝ) * k) ≤ (7 / 10 : ℝ) ^ (T / B) := by
    have h := amplification_initialization_tail_burnin hreg hc (T / B) hburn
    convert h using 1
    ring
  have hepsilon : 4 * Λ / g ≤
      40 * Real.exp (a + b) * Real.signedCbrt (Γ * w) / δ := by
    calc
      _ ≤ 4 * Λ / δ := div_le_div_of_nonneg_left (by positivity) hδ hgap
      _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith) hδ.le
  have hDriftRate : 2 * ((B : ℝ) * Γ) / δ ≤
      4 * Real.signedCbrt (Γ * w) / δ :=
    div_le_div_of_nonneg_right (by linarith) hδ.le
  calc
    _ ≤ 4 * (Real.exp a *
        (40 * Real.exp (a + b) * Real.signedCbrt (Γ * w) / δ +
          4 * Real.signedCbrt (Γ * w) / δ + (7 / 10 : ℝ) ^ (T / B)) +
        10 * Real.exp (a + b) * Real.signedCbrt (Γ * w)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add hepsilon hDriftRate) htail) (Real.exp_pos a).le) hbudget)
        (by norm_num)
    _ = _ := by
      rw [ojaRateCoefficient_def]
      field_simp
      ring

/-- Theorem 5 for the actual terminal estimator, with the source's balanced integer
block, the cube-root rate, and a genuine `0.7` geometric tail. Every premise is an
explicit original-parameter condition; no error event or spectral decomposition
is assumed. The constant is chosen before all dimensions, parameters, and laws. -/
theorem theoremFive_balanced :
    ∃ K : ℝ, 0 < K ∧ ∀ {p k T : ℕ} {δ Γ μ κ : ℝ},
      3 ≤ p → ∀ (hkp : k < p) (hT : 2 ≤ T), 0 < κ → ∀ (hδ : 0 < δ),
      1 ≤ μ → 0 < Γ → Real.log (29 / 17 : ℝ) < δ →
      ∀ (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ),
      let a := μ * δ + σ ^ 2
      let b := ojaBiasScale p k T K κ δ μ σ
      let w := ojaVarianceScale p k T K κ δ μ σ
      let B := balancedBlockLength w Γ
      Γ ^ 2 ≤ w → b ≤ Real.signedCbrt (Γ * w) →
      Γ ^ 2 * w ^ 2 ≤ Real.exp 1 ^ 6 →
      Γ * w ≤ (δ / (160 * Real.exp (a + b))) ^ 3 →
      Γ ^ 2 * (Real.log (29 / 17 : ℝ) * (δ + σ ^ 2) /
        (δ - Real.log (29 / 17 : ℝ))) ^ 3 ≤ w →
      0 < T / B →
      Real.log (6 * Real.exp 1 * T * Real.sqrt ((p : ℝ) * k)) /
        Real.log ((7 / 10 : ℝ) * (904 / 625)) ≤ ((T / B : ℕ) : ℝ) →
      (initializedObservationLaw θ σ).real {z |
        ojaRateCoefficient a b δ * Real.signedCbrt (Γ * w) / δ +
          4 * Real.exp a * (7 / 10 : ℝ) ^ (T / B) <
            ojaLoss hkp.le B hδ (by omega) θ z} ≤
              3 / (T : ℝ) + Real.exp (-(p : ℝ) / 2) := by
  obtain ⟨K, hK, hfull⟩ := exists_oja_full_horizon_bound
  refine ⟨K, hK, ?_⟩
  intro p k T δ Γ μ κ hp hkp hT hκ hδ hμ hΓ hδlog θ σ a b w B
    hround hbias hsize hsmall hspectral hL hburn
  have ha : 0 ≤ a := add_nonneg (mul_nonneg (by linarith) hδ.le) (sq_nonneg σ)
  have hb : 0 ≤ b := by
    dsimp only [b]
    rw [ojaBiasScale_def]
    exact ojaTruncationBias_nonneg ha p T
  have hw : 0 < w := ojaVarianceScale_pos (by omega) (by omega) hδ hμ
  have hB : 0 < B := balancedBlockLength_pos hw hΓ
  let Λ := ojaBudget a b w Γ B
  let g := ojaSpectralGap B δ σ
  let noise := ojaNoiseLevel B σ
  let ε := 4 * Λ / g
  let η := 2 * ((B : ℝ) * Γ) / δ
  have hΛpos : 0 < Λ := ojaBudget_pos hb hw hΓ.le hB
  have hΛbound : Λ ≤ 10 * Real.exp (a + b) * Real.signedCbrt (Γ * w) :=
    balancedBlockLength_oja_budget_simplified hw hΓ hround hbias
  have hΛsmall : Λ ≤ δ / 16 :=
    balancedBlockLength_oja_budget_le hw hΓ hround hbias hsmall
  have hblockDrift : (B : ℝ) * Γ ≤ δ / 4 := ojaBudget_block_drift_le ha hb hΓ.le hΛsmall
  have hBsize : 2 * ojaCenteredNormScale p k T K κ δ μ σ ^ 2 *
      Real.log ((p : ℝ) * (T : ℝ) ^ 2) ≤ (B : ℝ) :=
    balancedBlockLength_oja_model_size hw hΓ hsize
  have hBthreshold : Real.log (29 / 17 : ℝ) * (δ + σ ^ 2) /
      (δ - Real.log (29 / 17 : ℝ)) ≤ (B : ℝ) :=
    balancedBlockLength_ge_of_cubic hw hΓ hspectral
  have hgbounds := ojaSpectralGap_bounds hB (σ := σ) hδ.le
  have hgUpper : g ≤ δ * Real.exp (a + b) :=
    ojaSpectralGap_le_total_scale hB hδ.le hμ hb
  have hreg : AmplificationRegime g noise Λ ε η :=
    ojaBudget_amplification_regime hδ hB hb hw hΓ.le hgbounds.1 hgUpper
      (ojaNoiseLevel_pos B σ).le (ojaSpectralGap_gap_noise hB hδlog hBthreshold) hΛsmall
  have hradius : ojaBlockErrorRadius p k T B K κ δ Γ μ σ ≤ Λ :=
    ojaBlockErrorRadius_le_ojaBudget p k T B K κ δ μ σ ha hΓ.le
  have hprob := hfull hp hkp hT hκ hB hδ hμ hΓ.le hL hblockDrift θ σ hBsize
    hradius hreg (le_refl η)
  have hthreshold : 4 * (Real.exp a *
      (ε + 2 * ((B : ℝ) * Γ) / δ + 6 * Real.exp 1 *
        (amplificationGain g noise Λ ε η)⁻¹ ^ (T / B) * T * Real.sqrt ((p : ℝ) * k)) + Λ) ≤
      ojaRateCoefficient a b δ * Real.signedCbrt (Γ * w) / δ +
        4 * Real.exp a * (7 / 10 : ℝ) ^ (T / B) :=
    oja_terminal_radius_le_of_budget (by omega) θ.temporal.rank_pos (by omega)
      hδ hΛpos hgbounds.1 hreg hΛbound
      (balancedBlockLength_drift_le_twice hw hΓ hround) hburn
  apply (measureReal_mono (μ := initializedObservationLaw θ σ) ?_).trans hprob
  intro z hz
  exact hthreshold.trans_lt hz

end

end

end Papers.arxiv_1902_03223
