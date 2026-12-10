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

public import Papers.arxiv_1902_03223.NPMConcentration

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-!
# Lemma 2: simultaneous block covariance concentration

The statement includes the actual independent sampling law, all complete blocks, and the
paper's block-size condition. Universal matrix-concentration constants remain explicit.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix MatrixOrder Matrix.Norms.L2Operator

/-- Simultaneous covariance concentration for all genuine complete NPM blocks, before
absorbing the linear Bernstein term. -/
theorem exists_npm_block_error_bound :
    ∃ K C D : ℝ, 0 < K ∧ 0 < C ∧ 0 < D ∧
      ∀ {p k T B : ℕ} {δ Γ μ κ : ℝ}, 0 < p → 0 < T → 0 < κ →
        ∀ (hB : 0 < B) (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ),
          1 - 1 / (T : ℝ) ≤ (θ.law σ).real {x | ∀ ℓ : Fin (T / B),
            ‖npmBlockError θ σ hB ℓ x‖ ≤ npmStochasticRadius p k T B C D K κ δ μ σ +
              ((B - 1 : ℕ) : ℝ) * Γ / 2} := by
  obtain ⟨K, C, D, hK, hC, hD, hfailure⟩ := exists_pca_subset_covariance_failure
  refine ⟨K, C, D, hK, hC, hD, fun {p k T B} {δ Γ μ κ} hp hT hκ hB θ σ ↦ ?_⟩
  by_cases hT1 : T = 1
  · subst T
    simp only [Nat.cast_one, div_one, sub_self]
    exact measureReal_nonneg
  have hTtwo : 1 < T := by omega
  let r : ℝ := npmStochasticRadius p k T B C D K κ δ μ σ +
    ((B - 1 : ℕ) : ℝ) * Γ / 2
  let E : Set (ObservationPath p T) := {x | ∀ ℓ : Fin (T / B),
    ‖npmBlockError θ σ hB ℓ x‖ ≤ r}
  have hmeas : MeasurableSet E := by
    dsimp only [E]
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun ℓ ↦ measurableSet_le
      (continuous_npmBlockError θ σ hB ℓ).norm.measurable measurable_const
  have hbad (ℓ : Fin (T / B)) :
      (θ.law σ).real {x | r < ‖npmBlockError θ σ hB ℓ x‖} ≤ 1 / (T : ℝ) ^ 2 := by
    refine (measureReal_mono fun x hx ↦ ?_).trans
      (hfailure hp hTtwo hκ hB θ σ (completeBlockIndex hB ℓ))
    have hpoint := norm_npmBlockError_le θ σ hB ℓ x
    -- Read block-failure membership using the local combined radius `r`.
    change r < ‖npmBlockError θ σ hB ℓ x‖ at hx
    -- Unfold the comparison failure event to its stochastic-radius inequality.
    change npmStochasticRadius p k T B C D K κ δ μ σ < _
    dsimp only [r] at hx
    linarith
  have hcompl : Eᶜ = ⋃ ℓ : Fin (T / B), {x | r < ‖npmBlockError θ σ hB ℓ x‖} := by
    ext x
    simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le, Set.mem_iUnion]
  have hTpos : 0 < (T : ℝ) := by exact_mod_cast hT
  have hblocks : ((T / B : ℕ) : ℝ) ≤ T := by exact_mod_cast Nat.div_le_self T B
  have hbadall : (θ.law σ).real Eᶜ ≤ 1 / (T : ℝ) := by
    rw [hcompl]
    calc
      _ ≤ ∑ ℓ : Fin (T / B),
          (θ.law σ).real {x | r < ‖npmBlockError θ σ hB ℓ x‖} :=
        measureReal_iUnion_fintype_le _
      _ ≤ ∑ _ℓ : Fin (T / B), 1 / (T : ℝ) ^ 2 := Finset.sum_le_sum fun ℓ _ ↦ hbad ℓ
      _ = ((T / B : ℕ) : ℝ) * (1 / (T : ℝ) ^ 2) := by simp
      _ ≤ (T : ℝ) * (1 / (T : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hblocks (by positivity)
      _ = 1 / (T : ℝ) := by field_simp
  have hsum := measureReal_add_measureReal_compl (μ := θ.law σ) hmeas
  rw [probReal_univ] at hsum
  -- Use `E` for the simultaneous success event over every complete block.
  change 1 - 1 / (T : ℝ) ≤ (θ.law σ).real E
  linarith

/-- The source block-size condition absorbs the linear Bernstein term into the square-root
term; the denominator-cleared hypothesis remains meaningful at zero variance. -/
theorem bernstein_linear_le_sqrt {B M v s : ℝ} (hB : 0 < B) (hv : 0 ≤ v) (hs : 0 ≤ s)
    (hsize : M ^ 2 * s ≤ B * v) : M * s / B ≤ Real.sqrt (v * s / B) := by
  have hsq : (M * s / B) ^ 2 ≤ v * s / B := by
    calc
      _ = (M ^ 2 * s) * s / B ^ 2 := by ring
      _ ≤ (B * v) * s / B ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsize hs) (sq_nonneg B)
      _ = v * s / B := by field_simp
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rwa [Real.sq_sqrt (by positivity : 0 ≤ v * s / B)]

/-- Lemma 2 of the source, on the full coordinate-noise model and the actual algorithm's
blocks. The source's unspecified universal Bernstein constant is `2 C` here. -/
theorem lemmaTwo :
    ∃ K C D : ℝ, 0 < K ∧ 0 < C ∧ 0 < D ∧
      ∀ {p k T B : ℕ} {δ Γ μ κ : ℝ}, 0 < p → 0 < T → 0 < κ → 0 ≤ Γ →
        ∀ (hB : 0 < B) (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ),
          (npmMaxNormScale p k T D K κ δ μ σ) ^ 2 * Real.log (2 * p * (T : ℝ) ^ 2) ≤
            (B : ℝ) * npmVarianceScale p k K κ δ μ σ →
          1 - 1 / (T : ℝ) ≤ (θ.law σ).real {x | ∀ ℓ : Fin (T / B),
            ‖npmBlockError θ σ hB ℓ x‖ ≤
              2 * C * Real.sqrt (npmVarianceScale p k K κ δ μ σ *
                Real.log (2 * p * (T : ℝ) ^ 2) / B) + (B : ℝ) * Γ / 2} := by
  obtain ⟨K, C, D, hK, hC, hD, hblock⟩ := exists_npm_block_error_bound
  refine ⟨K, C, D, hK, hC, hD, fun {p k T B} {δ Γ μ κ} hp hT hκ hΓ hB θ σ hsize ↦ ?_⟩
  have hμδ : 0 ≤ μ * δ := (Matrix.spectralNorm_nonneg _).trans
    (θ.temporal.signalCovariance_spectralNorm_le ⟨0, hT⟩)
  have hv : 0 ≤ npmVarianceScale p k K κ δ μ σ := by rw [npmVarianceScale_def]; positivity
  have hpone : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  have hTone : 1 ≤ (T : ℝ) := by exact_mod_cast hT
  have hs : 0 ≤ Real.log (2 * p * (T : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
  have hBreal : 0 < (B : ℝ) := by exact_mod_cast hB
  have hlinear := bernstein_linear_le_sqrt hBreal hv hs hsize
  have hradius : npmStochasticRadius p k T B C D K κ δ μ σ ≤
      2 * C * Real.sqrt (npmVarianceScale p k K κ δ μ σ *
        Real.log (2 * p * (T : ℝ) ^ 2) / B) := by
    rw [npmStochasticRadius_def]
    nlinarith
  have hdrift : ((B - 1 : ℕ) : ℝ) * Γ / 2 ≤ (B : ℝ) * Γ / 2 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le B 1) hΓ
  refine (hblock hp hT hκ hB θ σ).trans (measureReal_mono fun x hx ℓ ↦ ?_)
  exact (hx ℓ).trans (add_le_add hradius hdrift)

end

end

end Papers.arxiv_1902_03223
