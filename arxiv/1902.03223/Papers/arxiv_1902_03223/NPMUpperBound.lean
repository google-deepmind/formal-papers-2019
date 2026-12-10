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

public import Papers.arxiv_1902_03223.NPMConditioned
public import Papers.arxiv_1902_03223.NPMBlockBound
public import Papers.arxiv_1902_03223.AlgorithmProbability

import Mathlib.Tactic.Positivity

/-!
# The actual NPM algorithm under the full observation law

The sampling and initialization bounds are combined under their genuine independent product
law. The theorem controls the actual terminal subspace, including an incomplete final block.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Matrix Matrix.Norms.L2Operator

/-- An error budget reserving enough drift margin for the deterministic power theorem. -/
def npmErrorBudget (p k T B : ℕ) (C K κ δ Γ μ σ : ℝ) : ℝ :=
  2 * C * Real.sqrt (npmVarianceScale p k K κ δ μ σ *
    Real.log (2 * p * (T : ℝ) ^ 2) / B) + 3 * (B : ℝ) * Γ

theorem npmErrorBudget_def (p k T B : ℕ) (C K κ δ Γ μ σ : ℝ) :
    npmErrorBudget p k T B C K κ δ Γ μ σ =
      2 * C * Real.sqrt (npmVarianceScale p k K κ δ μ σ *
        Real.log (2 * p * (T : ℝ) ^ 2) / B) + 3 * (B : ℝ) * Γ := by rfl

/-- Explicit finite error, including the Gaussian initialization prefactor. -/
def npmFiniteRadius (p k T B : ℕ) (C K κ δ Γ μ σ τ : ℝ) : ℝ :=
  4 * npmErrorBudget p k T B C K κ δ Γ μ σ / δ + 2 * ((B : ℝ) * Γ) / δ +
    6 * Real.exp 1 * (625 / 904 : ℝ) ^ (T / B) * τ * Real.sqrt ((p : ℝ) * k)

theorem npmFiniteRadius_def (p k T B : ℕ) (C K κ δ Γ μ σ τ : ℝ) :
    npmFiniteRadius p k T B C K κ δ Γ μ σ τ =
      4 * npmErrorBudget p k T B C K κ δ Γ μ σ / δ + 2 * ((B : ℝ) * Γ) / δ +
        6 * Real.exp 1 * (625 / 904 : ℝ) ^ (T / B) * τ * Real.sqrt ((p : ℝ) * k) := by rfl

theorem npm_log_level_pos {p T : ℕ} (hp : 0 < p) (hT : 0 < T) :
    0 < Real.log (2 * p * (T : ℝ) ^ 2) := by
  apply Real.log_pos
  have hpone : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  have hTone : 1 ≤ (T : ℝ) := by exact_mod_cast hT
  have hsq : 1 ≤ (T : ℝ) ^ 2 := by nlinarith
  have hprod := mul_le_mul_of_nonneg_right hpone (sq_nonneg (T : ℝ))
  nlinarith

theorem npmVarianceScale_pos {p k : ℕ} {K κ δ μ σ : ℝ}
    (hk : 0 < k) (hK : 0 < K) (hκ : 0 < κ) (hδ : 0 < δ) (hμ : 0 < μ) :
    0 < npmVarianceScale p k K κ δ μ σ := by
  have hkreal : 0 < (k : ℝ) := by exact_mod_cast hk
  rw [npmVarianceScale_def]
  positivity

theorem npmErrorBudget_pos {p k T B : ℕ} {C K κ δ Γ μ σ : ℝ}
    (hk : 0 < k) (hp : 0 < p) (hT : 0 < T) (hB : 0 < B)
    (hC : 0 < C) (hK : 0 < K) (hκ : 0 < κ) (hδ : 0 < δ)
    (hΓ : 0 ≤ Γ) (hμ : 0 < μ) : 0 < npmErrorBudget p k T B C K κ δ Γ μ σ := by
  have hv := npmVarianceScale_pos (p := p) (σ := σ) hk hK hκ hδ hμ
  have hq := npm_log_level_pos hp hT
  have hBreal : 0 < (B : ℝ) := by exact_mod_cast hB
  rw [npmErrorBudget_def]
  positivity

/-- The NPM budget covers both block sampling error and the required temporal drift reserve. -/
theorem npmErrorBudget_controls (p k T B : ℕ) (C K κ δ Γ μ σ : ℝ)
    (hC : 0 ≤ C) (hΓ : 0 ≤ Γ) :
    2 * C * Real.sqrt (npmVarianceScale p k K κ δ μ σ *
      Real.log (2 * p * (T : ℝ) ^ 2) / B) + (B : ℝ) * Γ / 2 ≤
        npmErrorBudget p k T B C K κ δ Γ μ σ ∧
      (5 / 2 : ℝ) * ((B : ℝ) * Γ) ≤ npmErrorBudget p k T B C K κ δ Γ μ σ := by
  have hBG : 0 ≤ (B : ℝ) * Γ := mul_nonneg (Nat.cast_nonneg B) hΓ
  have hs : 0 ≤ 2 * C * Real.sqrt (npmVarianceScale p k K κ δ μ σ *
      Real.log (2 * p * (T : ℝ) ^ 2) / B) := by positivity
  rw [npmErrorBudget_def]
  constructor <;> nlinarith

/-- The finite-probability version of Theorem 3, for the actual iterates and full noise class.
All hypotheses beyond the source model concern explicit scalar block and signal scales. -/
theorem theoremThree_finite_failure :
    ∃ K C D : ℝ, 0 < K ∧ 0 < C ∧ 0 < D ∧
      ∀ {p k T B : ℕ} {δ Γ μ κ : ℝ},
        ∀ (_hk : 0 < k) (hkp : k < p) (hT : 0 < T) (hδ : 0 < δ),
          0 < κ → 0 ≤ Γ → 1 ≤ μ →
          ∀ (_hB : 0 < B) (hL : 0 < T / B) (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ),
            (12 / 17 : ℝ) * σ ^ 2 ≤ δ →
            (npmMaxNormScale p k T D K κ δ μ σ) ^ 2 * Real.log (2 * p * (T : ℝ) ^ 2) ≤
              (B : ℝ) * npmVarianceScale p k K κ δ μ σ →
            npmErrorBudget p k T B C K κ δ Γ μ σ ≤ δ / 16 →
            ∀ {τ : ℝ}, 0 < τ →
              (initializedObservationLaw θ σ).real {z |
                npmFiniteRadius p k T B C K κ δ Γ μ σ τ < npmLoss hkp.le B hL hδ hT θ z} ≤
                1 / (T : ℝ) + (τ⁻¹ + Real.exp (-(p : ℝ) / 2)) := by
  obtain ⟨K, C, D, hK, hC, hD, hlemma⟩ := lemmaTwo
  refine ⟨K, C, D, hK, hC, hD, fun {p k T B} {δ Γ μ κ} hk hkp hT hδ hκ hΓ hμ
    hB hL θ σ hgapnoise hsize hbudget {τ} hτ ↦ ?_⟩
  have hp : 0 < p := lt_trans hk hkp
  have hμpos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ
  have hΛ := npmErrorBudget_pos (σ := σ) hk hp hT hB hC hK hκ hδ hΓ hμpos
  let a := 2 * C * Real.sqrt (npmVarianceScale p k K κ δ μ σ *
    Real.log (2 * p * (T : ℝ) ^ 2) / B) + (B : ℝ) * Γ / 2
  let E : Set (ObservationPath p T) := {x | ∀ ℓ : Fin (T / B),
    ‖npmBlockError θ σ hB ℓ x‖ ≤ a}
  let F : Set (ObservationPath p T × SignalMatrix p k) := {z |
    npmFiniteRadius p k T B C K κ δ Γ μ σ τ < npmLoss hkp.le B hL hδ hT θ z}
  have hE : MeasurableSet E := by
    dsimp only [E]
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun ℓ ↦ measurableSet_le
      (continuous_npmBlockError θ σ hB ℓ).norm.measurable measurable_const
  have hF : MeasurableSet F :=
    measurableSet_lt measurable_const (measurable_npmLoss hkp.le B hL hδ hT θ)
  have hdata : (θ.law σ).real Eᶜ ≤ 1 / (T : ℝ) := by
    have hgood := hlemma hp hT hκ hΓ hB θ σ hsize
    -- The local event E is the simultaneous block concentration event.
    change 1 - 1 / (T : ℝ) ≤ (θ.law σ).real E at hgood
    have hsum := measureReal_add_measureReal_compl (μ := θ.law σ) hE
    rw [probReal_univ] at hsum
    linarith
  obtain ⟨hsmall, hdrift⟩ := npmErrorBudget_controls p k T B C K κ δ Γ μ σ hC.le hΓ
  have hinit (x : ObservationPath p T) (hx : x ∈ E) :
      (stdGaussianMatrix p k).real {G | (x, G) ∈ F} ≤
        τ⁻¹ + Real.exp (-(p : ℝ) / 2) := by
    have hgood (ℓ : Fin (T / B)) : ‖npmBlockError θ σ hB ℓ x‖ ≤
        npmErrorBudget p k T B C K κ δ Γ μ σ := (hx ℓ).trans hsmall
    simpa only [F, Set.mem_ofPred_eq, npmFiniteRadius_def] using
      npm_conditional_terminal_failure hk hkp
      hδ hΓ hΛ hbudget hdrift hB hL hT θ σ hgapnoise x hgood hτ
  rw [initializedObservationLaw_def]
  exact product_failure_real_le (θ.law σ) (stdGaussianMatrix p k) hE hF
    (by positivity) (by positivity) hdata hinit

end

end

end Papers.arxiv_1902_03223
