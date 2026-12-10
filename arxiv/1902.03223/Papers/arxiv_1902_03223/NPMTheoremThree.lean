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

public import Papers.arxiv_1902_03223.NPMUpperBound
public import Papers.arxiv_1902_03223.UpperBoundRates

import Mathlib.Tactic.Positivity

/-!
# Theorem 3 with the chosen integer block length

The block length is the ceiling of the actual stochastic-drift optimizer. Explicit conditions
on the original scalar parameters discharge Bernstein's size condition and the power-method
regime. The logarithmic burn-in absorbs the genuine Gaussian initialization prefactor.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix Matrix.Norms.L2Operator

/-- Rounding and logarithmic burn-in convert the full NPM radius to the balanced source rate. -/
theorem npmFiniteRadius_balanced_le {p k T : ℕ} {C K κ δ Γ μ σ : ℝ}
    (hp : 0 < p) (hk : 0 < k) (hT : 0 < T) (hδ : 0 < δ) (hΓ : 0 < Γ)
    (hC : 0 ≤ C) :
    let w := npmVarianceScale p k K κ δ μ σ * Real.log (2 * p * (T : ℝ) ^ 2)
    let B := balancedBlockLength w Γ
    let r := Real.signedCbrt (Γ * w)
    0 < w → Γ ^ 2 ≤ w →
      Real.log (6 * Real.exp 1 * T * Real.sqrt ((p : ℝ) * k)) /
        Real.log ((7 / 10 : ℝ) * (904 / 625)) ≤ ((T / B : ℕ) : ℝ) →
      npmFiniteRadius p k T B C K κ δ Γ μ σ T ≤
        (8 * C + 28) * r / δ + (7 / 10 : ℝ) ^ (T / B) := by
  intro w B r hw hround hburnin
  have hpcast : (0 : ℝ) < p := by exact_mod_cast hp
  have hkcast : (0 : ℝ) < k := by exact_mod_cast hk
  have hTcast : (0 : ℝ) < T := by exact_mod_cast hT
  have hbudgetRate : npmErrorBudget p k T B C K κ δ Γ μ σ ≤ (2 * C + 6) * r := by
    rw [npmErrorBudget_def]
    exact balancedBlockLength_npm_budget hw hΓ hC hround
  have hdriftRate := balancedBlockLength_drift_le_twice hw hΓ hround
  have hprefactor : 0 < 6 * Real.exp 1 * T * Real.sqrt ((p : ℝ) * k) := by positivity
  have htail := npm_initialization_tail_absorbed hprefactor (T / B) hburnin
  have hnum : 4 * npmErrorBudget p k T B C K κ δ Γ μ σ + 2 * ((B : ℝ) * Γ) ≤
      (8 * C + 28) * r := by nlinarith
  calc
    npmFiniteRadius p k T B C K κ δ Γ μ σ T =
        (4 * npmErrorBudget p k T B C K κ δ Γ μ σ + 2 * ((B : ℝ) * Γ)) / δ +
          (6 * Real.exp 1 * T * Real.sqrt ((p : ℝ) * k)) *
            (625 / 904 : ℝ) ^ (T / B) := by rw [npmFiniteRadius_def]; ring
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_right hnum hδ.le) htail

/-- The exact finite version of the source's balanced NPM theorem.

The source's suppressed logarithmic factors and small-drift regime are explicit, and the
Gaussian initialization is independent of the actual full-model observations. -/
theorem theoremThree :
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
              1 - 2 / (T : ℝ) - Real.exp (-(p : ℝ) / 2) ≤
                (initializedObservationLaw θ σ).real {z |
                  npmLoss hkp.le B hL hδ hT θ z ≤
                    (8 * C + 28) * Real.signedCbrt (Γ * (v * q)) / δ +
                      (7 / 10 : ℝ) ^ (T / B)} := by
  obtain ⟨K, C, D, hK, hC, hD, hfinite⟩ := theoremThree_finite_failure
  refine ⟨K, C, D, hK, hC, hD, fun {p k T} {δ Γ μ κ} hk hkp hT hδ hκ hΓ hμ
    θ σ hgapnoise ↦ ?_⟩
  dsimp only
  intro hround hbernstein hsmall hL hburnin
  let v := npmVarianceScale p k K κ δ μ σ
  let q := Real.log (2 * p * (T : ℝ) ^ 2)
  let M := npmMaxNormScale p k T D K κ δ μ σ
  let B := balancedBlockLength (v * q) Γ
  let r := Real.signedCbrt (Γ * (v * q))
  let R := (8 * C + 28) * r / δ + (7 / 10 : ℝ) ^ (T / B)
  have hp : 0 < p := lt_trans hk hkp
  have hTcast : 0 < (T : ℝ) := by exact_mod_cast hT
  have hμpos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ
  have hv : 0 < v := npmVarianceScale_pos hk hK hκ hδ hμpos
  have hq : 0 < q := npm_log_level_pos hp hT
  have hw : 0 < v * q := mul_pos hv hq
  have hB : 0 < B := balancedBlockLength_pos hw hΓ
  have hsize : M ^ 2 * q ≤ (B : ℝ) * v :=
    balancedBlockLength_bernstein_condition hv hq hΓ hbernstein
  have hbudget : npmErrorBudget p k T B C K κ δ Γ μ σ ≤ δ / 16 := by
    rw [npmErrorBudget_def]
    exact balancedBlockLength_npm_budget_le hw hΓ hC.le hround hsmall
  have hfailure := hfinite hk hkp hT hδ hκ hΓ.le hμ hB hL θ σ hgapnoise
    hsize hbudget hTcast
  have hthreshold : npmFiniteRadius p k T B C K κ δ Γ μ σ T ≤ R :=
    npmFiniteRadius_balanced_le hp hk hT hδ hΓ hC.le hw hround hburnin
  have hbad : (initializedObservationLaw θ σ).real {z | R < npmLoss hkp.le B hL hδ hT θ z} ≤
      2 / (T : ℝ) + Real.exp (-(p : ℝ) / 2) := by
    calc
      _ ≤ (initializedObservationLaw θ σ).real {z |
          npmFiniteRadius p k T B C K κ δ Γ μ σ T < npmLoss hkp.le B hL hδ hT θ z} :=
        measureReal_mono fun _ hz ↦ lt_of_le_of_lt hthreshold hz
      _ ≤ 1 / (T : ℝ) + ((T : ℝ)⁻¹ + Real.exp (-(p : ℝ) / 2)) := hfailure
      _ = 2 / (T : ℝ) + Real.exp (-(p : ℝ) / 2) := by rw [one_div]; ring
  have hmeas := measurableSet_le (measurable_npmLoss hkp.le B hL hδ hT θ)
    (measurable_const (a := R))
  have hsum := measureReal_add_measureReal_compl (μ := initializedObservationLaw θ σ) hmeas
  have hcompl : {z | npmLoss hkp.le B hL hδ hT θ z ≤ R}ᶜ =
      {z | R < npmLoss hkp.le B hL hδ hT θ z} := by ext z; simp
  rw [hcompl, probReal_univ] at hsum
  -- Use the local radius abbreviation in the success event.
  change 1 - 2 / (T : ℝ) - Real.exp (-(p : ℝ) / 2) ≤
    (initializedObservationLaw θ σ).real {z | npmLoss hkp.le B hL hδ hT θ z ≤ R}
  linarith

end

end

end Papers.arxiv_1902_03223
