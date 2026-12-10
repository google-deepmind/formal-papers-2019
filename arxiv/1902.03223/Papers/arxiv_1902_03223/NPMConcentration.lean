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

public import Papers.arxiv_1902_03223.Algorithms
public import Papers.arxiv_1902_03223.CovarianceConcentration
public import Papers.arxiv_1902_03223.CovarianceScale

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Block covariance concentration under the complete PCA experiment

The concentration theorem below applies to every admissible coordinate law. Its matrix
variance, Orlicz scale, and block drift are all derived from the source model.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix MatrixOrder Matrix.Norms.L2Operator

/-- The source's effective-rank matrix variance scale, with the universal scalar-to-vector
sub-Gaussian constant displayed. -/
def npmVarianceScale (p k : ℕ) (K κ δ μ σ : ℝ) : ℝ :=
  2 * (K * κ) ^ 4 * ((k : ℝ) * (μ * δ) + p * σ ^ 2) * (μ * δ + σ ^ 2)

theorem npmVarianceScale_def (p k : ℕ) (K κ δ μ σ : ℝ) :
    npmVarianceScale p k K κ δ μ σ =
      2 * (K * κ) ^ 4 * ((k : ℝ) * (μ * δ) + p * σ ^ 2) * (μ * δ + σ ^ 2) := by rfl

/-- The maximum centered-observation norm scale. `max T 2` also covers a single observation. -/
def npmMaxNormScale (p k T : ℕ) (D K κ δ μ σ : ℝ) : ℝ :=
  D * ((K * κ) ^ 2 * ((k : ℝ) * (μ * δ) + p * σ ^ 2) +
    (μ * δ + σ ^ 2) / Real.log 2) * Real.log ((max T 2 : ℕ) : ℝ)

theorem npmMaxNormScale_def (p k T : ℕ) (D K κ δ μ σ : ℝ) :
    npmMaxNormScale p k T D K κ δ μ σ =
      D * ((K * κ) ^ 2 * ((k : ℝ) * (μ * δ) + p * σ ^ 2) +
        (μ * δ + σ ^ 2) / Real.log 2) * Real.log ((max T 2 : ℕ) : ℝ) := by rfl

/-- Stochastic radius before using the source's block-size condition to absorb the linear
Bernstein term. -/
def npmStochasticRadius (p k T B : ℕ) (C D K κ δ μ σ : ℝ) : ℝ :=
  C * (Real.sqrt (npmVarianceScale p k K κ δ μ σ * Real.log (2 * p * (T : ℝ) ^ 2) / B) +
    npmMaxNormScale p k T D K κ δ μ σ * Real.log (2 * p * (T : ℝ) ^ 2) / B)

theorem npmStochasticRadius_def (p k T B : ℕ) (C D K κ δ μ σ : ℝ) :
    npmStochasticRadius p k T B C D K κ δ μ σ =
      C * (Real.sqrt (npmVarianceScale p k K κ δ μ σ * Real.log (2 * p * (T : ℝ) ^ 2) / B) +
        npmMaxNormScale p k T D K κ δ μ σ * Real.log (2 * p * (T : ℝ) ^ 2) / B) := by rfl

/-- The actual chronological indices of a complete NPM block. -/
def completeBlockIndex {T B : ℕ} (hB : 0 < B) (ℓ : Fin (T / B)) : Fin B ↪ Fin T where
  toFun j := ⟨ℓ.val * B + j.val, by
    have hblock := (Nat.le_div_iff_mul_le hB).mp (Nat.succ_le_of_lt ℓ.isLt)
    rw [Nat.succ_mul] at hblock
    have hj := j.isLt
    omega⟩
  inj' := by
    intro i j hij
    apply Fin.ext
    have hval := congrArg Fin.val hij
    simp only at hval
    omega

theorem completeBlockIndex_val {T B : ℕ} (hB : 0 < B) (ℓ : Fin (T / B)) (j : Fin B) :
    (completeBlockIndex hB ℓ j).val = ℓ.val * B + j.val := by rfl

/-- The genuine last observation used by a complete block. -/
def completeBlockLast {T B : ℕ} (hB : 0 < B) (ℓ : Fin (T / B)) : Fin T :=
  completeBlockIndex hB ℓ ⟨B - 1, Nat.sub_lt hB (by decide)⟩

theorem completeBlockLast_val {T B : ℕ} (hB : 0 < B) (ℓ : Fin (T / B)) :
    (completeBlockLast hB ℓ).val = ℓ.val * B + B - 1 := by
  rw [completeBlockLast, completeBlockIndex_val]
  -- Evaluate the last Fin index of the block as the natural number `B - 1`.
  change ℓ.val * B + (B - 1) = ℓ.val * B + B - 1
  omega

/-- Every genuine subset of observations has the derived covariance concentration bound.
The universal constants are selected before all dimensions, parameter values, and laws. -/
theorem exists_pca_subset_covariance_concentration :
    ∃ K C D : ℝ, 0 < K ∧ 0 < C ∧ 0 < D ∧
      ∀ {p k T B : ℕ} {δ Γ μ κ : ℝ}, 0 < κ → 0 < B →
        ∀ (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ) (index : Fin B ↪ Fin T),
          ∀ t : ℝ, 0 < t →
            1 - Real.exp (-t) ≤ (θ.law σ).real {x |
              ‖(B : ℝ)⁻¹ • ∑ i : Fin B, (observationOuter (x (index i)) -
                observationCovariance (θ.signal (index i)) σ)‖ ≤
              C * (Real.sqrt (npmVarianceScale p k K κ δ μ σ *
                  (t + Real.log (max 2 (p : ℝ))) / B) +
                npmMaxNormScale p k T D K κ δ μ σ *
                  (t + Real.log (max 2 (p : ℝ))) / B)} := by
  obtain ⟨K, hK, hsubg⟩ := exists_isSubgaussianCovVec_singleObservationLaw
  obtain ⟨C, D, hC, hD, hconcentration⟩ := exists_covariance_average_concentration
  refine ⟨K, C, D, hK, hC, hD, fun {p k T B} {δ Γ μ κ} hκ hB θ σ index t ht ↦ ?_⟩
  let X (i : Fin B) (x : ObservationPath p T) := x (index i)
  have hBT : B ≤ T := by
    simpa using Fintype.card_le_of_injective index index.injective
  have hμδ : 0 ≤ μ * δ :=
    (Matrix.spectralNorm_nonneg _).trans (θ.temporal.signalCovariance_spectralNorm_le
      (index ⟨0, hB⟩))
  have hR : 0 ≤ (k : ℝ) * (μ * δ) + p * σ ^ 2 := by positivity
  have hS : 0 ≤ μ * δ + σ ^ 2 := by positivity
  have hcov (i : Fin B) :
      TauCeti.covMatrix ((θ.law σ).map (X i)) =
        observationCovariance (θ.signal (index i)) σ := by
    rw [PCAParameter.law_def,
      (hasLaw_observationPath_eval θ.signal σ θ.noise (index i)).map_eq,
      covMatrix_singleObservationLaw]
  have hXsubg (i : Fin B) : IsSubgaussianCovVec (X i) (θ.law σ) (K * κ) := by
    apply isSubgaussianCovVec_of_map (measurable_pi_apply (index i))
    rw [PCAParameter.law_def,
      (hasLaw_observationPath_eval θ.signal σ θ.noise (index i)).map_eq]
    exact hsubg hκ _ _ _
  have hind : iIndepFun X (θ.law σ) := by
    rw [PCAParameter.law_def]
    exact iIndepFun.precomp index.injective
      (iIndepFun_observationPath_eval θ.signal σ θ.noise)
  have hp := hconcentration X hB hR hS hind
    (fun i ↦ (measurable_pi_apply (index i)).aemeasurable) hXsubg
    (fun i ↦ by rw [hcov]; exact θ.temporal.observationCovariance_trace_le σ (index i))
    (fun i ↦ by
      rw [hcov, ← Matrix.spectralNorm_eq_l2OpNorm]
      exact θ.temporal.observationCovariance_spectralNorm_le σ (index i)) t ht
  simp only [hcov] at hp
  refine hp.trans (measureReal_mono fun x hx ↦ ?_)
  -- Unfold event membership and identify the sampled observations with `X`.
  change ‖(B : ℝ)⁻¹ • ∑ i : Fin B,
    (observationOuter (X i x) - observationCovariance (θ.signal (index i)) σ)‖ ≤ _ at hx ⊢
  apply hx.trans
  rw [npmVarianceScale_def, npmMaxNormScale_def]
  have hlog : Real.log ((max B 2 : ℕ) : ℝ) ≤ Real.log ((max T 2 : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < max B 2 by omega))
      (by exact_mod_cast (max_le_max_right 2 hBT))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htlog : 0 ≤ t + Real.log (max 2 (p : ℝ)) :=
    add_nonneg ht.le (Real.log_nonneg (by linarith [le_max_left (2 : ℝ) (p : ℝ)]))
  gcongr

/-- The source confidence allocation gives failure at most `T⁻²` for every actual block. -/
theorem exists_pca_subset_covariance_failure :
    ∃ K C D : ℝ, 0 < K ∧ 0 < C ∧ 0 < D ∧
      ∀ {p k T B : ℕ} {δ Γ μ κ : ℝ}, 0 < p → 1 < T → 0 < κ → 0 < B →
        ∀ (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ) (index : Fin B ↪ Fin T),
          (θ.law σ).real {x | npmStochasticRadius p k T B C D K κ δ μ σ <
            ‖(B : ℝ)⁻¹ • ∑ i : Fin B, (observationOuter (x (index i)) -
              observationCovariance (θ.signal (index i)) σ)‖} ≤ 1 / (T : ℝ) ^ 2 := by
  obtain ⟨K, C, D, hK, hC, hD, hconcentration⟩ := exists_pca_subset_covariance_concentration
  refine ⟨K, C, D, hK, hC, hD, fun {p k T B} {δ Γ μ κ} hp hT hκ hB θ σ index ↦ ?_⟩
  have hTreal : 1 < (T : ℝ) := by exact_mod_cast hT
  have hTpos : 0 < (T : ℝ) := by linarith
  have hpreal : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  have ht : 0 < Real.log ((T : ℝ) ^ 2) := Real.log_pos (by nlinarith)
  have hμδ : 0 ≤ μ * δ :=
    (Matrix.spectralNorm_nonneg _).trans (θ.temporal.signalCovariance_spectralNorm_le
      (index ⟨0, hB⟩))
  have hv : 0 ≤ npmVarianceScale p k K κ δ μ σ := by rw [npmVarianceScale_def]; positivity
  have hM : 0 ≤ npmMaxNormScale p k T D K κ δ μ σ := by
    rw [npmMaxNormScale_def]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogT : 0 ≤ Real.log ((max T 2 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ max T 2 by omega))
    positivity
  have hmaxpos : 0 < max 2 (p : ℝ) := by linarith [le_max_left (2 : ℝ) (p : ℝ)]
  have hmax : max 2 (p : ℝ) ≤ 2 * p := max_le (by linarith) (by linarith)
  have hlevel : Real.log ((T : ℝ) ^ 2) + Real.log (max 2 (p : ℝ)) ≤
      Real.log (2 * p * (T : ℝ) ^ 2) := by
    rw [← Real.log_mul (sq_pos_of_pos hTpos).ne' hmaxpos.ne']
    apply Real.log_le_log (mul_pos (sq_pos_of_pos hTpos) hmaxpos)
    nlinarith [mul_le_mul_of_nonneg_left hmax (sq_nonneg (T : ℝ))]
  let F (x : ObservationPath p T) : ℝ := ‖(B : ℝ)⁻¹ • ∑ i : Fin B,
    (observationOuter (x (index i)) - observationCovariance (θ.signal (index i)) σ)‖
  have hF : Continuous F := by
    apply Continuous.norm
    exact (continuous_const : Continuous (fun _ : ObservationPath p T ↦ (B : ℝ)⁻¹)).smul
      (continuous_finsetSum Finset.univ fun i _ ↦
        ((continuous_observationOuter p).comp (continuous_apply (index i))).sub continuous_const)
  have hbase := hconcentration hκ hB θ σ index (Real.log ((T : ℝ) ^ 2)) ht
  have hgood : 1 - Real.exp (-Real.log ((T : ℝ) ^ 2)) ≤
      (θ.law σ).real {x | F x ≤ npmStochasticRadius p k T B C D K κ δ μ σ} := by
    refine hbase.trans (measureReal_mono fun x hx ↦ ?_)
    -- Express both events using the local centered block-error norm `F`.
    change F x ≤ _ at hx ⊢
    apply hx.trans
    rw [npmStochasticRadius_def]
    gcongr
  have hexp : Real.exp (-Real.log ((T : ℝ) ^ 2)) = 1 / (T : ℝ) ^ 2 := by
    rw [Real.exp_neg, Real.exp_log (sq_pos_of_pos hTpos), one_div]
  -- Use the local norm function `F` in the bad event.
  change (θ.law σ).real {x | npmStochasticRadius p k T B C D K κ δ μ σ < F x} ≤ _
  rw [show {x | npmStochasticRadius p k T B C D K κ δ μ σ < F x} =
    {x | F x ≤ npmStochasticRadius p k T B C D K κ δ μ σ}ᶜ by ext x; simp,
    probReal_compl_eq_one_sub (measurableSet_le hF.measurable measurable_const)]
  rw [hexp] at hgood
  linarith

/-- The population covariance at the actual final observation of a complete block. -/
def npmBlockPopulation {p k T B : ℕ} {δ Γ μ κ : ℝ}
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ) (hB : 0 < B) (ℓ : Fin (T / B)) :
    Matrix (Fin p) (Fin p) ℝ := observationCovariance (θ.signal (completeBlockLast hB ℓ)) σ

theorem npmBlockPopulation_def {p k T B : ℕ} {δ Γ μ κ : ℝ}
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ) (hB : 0 < B) (ℓ : Fin (T / B)) :
    npmBlockPopulation θ σ hB ℓ =
      observationCovariance (θ.signal (completeBlockLast hB ℓ)) σ := by rfl

/-- The error matrix used in the paper's block decomposition of the actual NPM update. -/
def npmBlockError {p k T B : ℕ} {δ Γ μ κ : ℝ}
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ) (hB : 0 < B) (ℓ : Fin (T / B))
    (x : ObservationPath p T) : Matrix (Fin p) (Fin p) ℝ :=
  npmBlock B x ℓ.val - npmBlockPopulation θ σ hB ℓ

theorem npmBlockError_def {p k T B : ℕ} {δ Γ μ κ : ℝ}
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ) (hB : 0 < B) (ℓ : Fin (T / B))
    (x : ObservationPath p T) : npmBlockError θ σ hB ℓ x =
      npmBlock B x ℓ.val - npmBlockPopulation θ σ hB ℓ := by rfl

theorem continuous_npmBlockError {p k T B : ℕ} {δ Γ μ κ : ℝ}
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ) (hB : 0 < B) (ℓ : Fin (T / B)) :
    Continuous (npmBlockError θ σ hB ℓ) :=
  (continuous_npmBlock B ℓ.val).sub continuous_const

/-- Stochastic covariance fluctuations and deterministic within-block drift add in operator
norm, with the exact finite block drift coefficient. -/
theorem norm_npmBlockError_le {p k T B : ℕ} {δ Γ μ κ : ℝ}
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ) (hB : 0 < B) (ℓ : Fin (T / B))
    (x : ObservationPath p T) :
    ‖npmBlockError θ σ hB ℓ x‖ ≤
      ‖(B : ℝ)⁻¹ • ∑ j : Fin B, (observationOuter (x (completeBlockIndex hB ℓ j)) -
        observationCovariance (θ.signal (completeBlockIndex hB ℓ j)) σ)‖ +
          ((B - 1 : ℕ) : ℝ) * Γ / 2 := by
  have hblock : npmBlock B x ℓ.val = (B : ℝ)⁻¹ • ∑ j : Fin B,
      observationOuter (x (completeBlockIndex hB ℓ j)) := by
    rw [npmBlock_eq_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [← completeBlockIndex_val hB ℓ j, streamAt_eq, observationOuter_def]
  have hdecomp : npmBlockError θ σ hB ℓ x =
      (B : ℝ)⁻¹ • ∑ j : Fin B, (observationOuter (x (completeBlockIndex hB ℓ j)) -
        observationCovariance (θ.signal (completeBlockIndex hB ℓ j)) σ) +
      ((B : ℝ)⁻¹ • ∑ j : Fin B,
        observationCovariance (θ.signal (completeBlockIndex hB ℓ j)) σ -
          observationCovariance (θ.signal (completeBlockLast hB ℓ)) σ) := by
    rw [npmBlockError_def, npmBlockPopulation_def, hblock, Finset.sum_sub_distrib, smul_sub]
    abel
  rw [hdecomp]
  apply (norm_add_le _ _).trans
  apply add_le_add le_rfl
  rw [← Matrix.spectralNorm_eq_l2OpNorm]
  exact θ.temporal.block_covariance_drift_le σ hB (ℓ.val * B) (completeBlockIndex hB ℓ)
    (completeBlockLast hB ℓ) (completeBlockIndex_val hB ℓ) (completeBlockLast_val hB ℓ)

end

end

end Papers.arxiv_1902_03223
