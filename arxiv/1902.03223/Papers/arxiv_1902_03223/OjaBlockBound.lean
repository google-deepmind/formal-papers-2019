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

public import Papers.arxiv_1902_03223.OjaConcentration
public import Papers.arxiv_1902_03223.OjaPopulation

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform Oja block approximation

Lemma 4 for the actual model and actual ordered Oja products. The finite error
radius retains the conditional covariance bias. The learning rate is the reciprocal
of the positive integer block length, so the asserted block identity is exact.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix Matrix.Norms.L2Operator

/-- The actual Oja product of one consecutive block of observations. -/
def ojaBlock {p T : ℕ} (B : ℕ) (x : ObservationPath p T) (ℓ : ℕ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.reverseProd (fun i ↦ ojaMultiplier (B : ℝ)⁻¹ (streamAt x (ℓ * B + i))) B

theorem ojaBlock_def {p T : ℕ} (B : ℕ) (x : ObservationPath p T) (ℓ : ℕ) :
    ojaBlock B x ℓ =
      Matrix.reverseProd (fun i ↦ ojaMultiplier (B : ℝ)⁻¹ (streamAt x (ℓ * B + i))) B := by
  rfl

theorem continuous_ojaBlock {p T : ℕ} (B ℓ : ℕ) :
    Continuous (fun x : ObservationPath p T ↦ ojaBlock B x ℓ) := by
  have h (n : ℕ) : Continuous (fun x : ObservationPath p T ↦
      Matrix.reverseProd
        (fun i ↦ ojaMultiplier (B : ℝ)⁻¹ (streamAt x (ℓ * B + i))) n) := by
    induction n with
    | zero => simpa only [Matrix.reverseProd_zero] using continuous_const
    | succ n ih =>
      simp only [Matrix.reverseProd_succ]
      exact ((continuous_ojaMultiplier _).comp (continuous_streamAt _)).mul ih
  exact h B

theorem ojaBlock_eq_subsetProduct {p T B : ℕ} (hB : 0 < B) (ℓ : Fin (T / B))
    (x : ObservationPath p T) :
    ojaBlock B x ℓ.val = ojaSubsetProduct (completeBlockIndex hB ℓ) x := by
  rw [ojaBlock_def, ojaSubsetProduct_def]
  apply reverseProd_congr_lt
  intro i hi
  rw [selectedObservationOuter_of_lt _ hi,
    ← completeBlockIndex_val hB ℓ ⟨i, hi⟩, streamAt_eq,
    ojaMultiplier_def, observationOuter_def]

/-- The powered covariance at the block's actual final observation. -/
def ojaBlockPopulation {p k T B : ℕ} {δ Γ μ κ : ℝ}
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ) (hB : 0 < B) (ℓ : Fin (T / B)) :
    Matrix (Fin p) (Fin p) ℝ :=
  (1 + (B : ℝ)⁻¹ • observationCovariance (θ.signal (completeBlockLast hB ℓ)) σ) ^ B

theorem ojaBlockPopulation_def {p k T B : ℕ} {δ Γ μ κ : ℝ}
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ) (hB : 0 < B) (ℓ : Fin (T / B)) :
    ojaBlockPopulation θ σ hB ℓ =
      (1 + (B : ℝ)⁻¹ • observationCovariance (θ.signal (completeBlockLast hB ℓ)) σ) ^ B := by
  rfl

/-- Exact conditional expectation factorization of the selected actual Oja product. -/
theorem integral_conditional_ojaSubsetProduct_eq {p k T B : ℕ} {κ : ℝ}
    (hp : 0 < p) (hT : 2 ≤ T) (hκ : 0 < κ)
    (A : Fin T → SignalMatrix p k) (σ : ℝ)
    (ν : Fin T → Fin p → CoordinateNoise κ) (index : Fin B ↪ Fin T) :
    (∫ z, ojaSubsetProduct index (samplingPathMap A σ z)
      ∂conditionalPathLaw ν (truncationRadius κ p T)) =
      Matrix.reverseProd (fun i ↦ 1 + (B : ℝ)⁻¹ •
        ∫ z, selectedObservationOuter index i (samplingPathMap A σ z)
          ∂conditionalPathLaw ν (truncationRadius κ p T)) B := by
  have hbox := (pathCoordinateBox_pos hp hT hκ ν).ne'
  have := isProbabilityMeasure_conditionalPathLaw ν hbox
  let Z (i : ℕ) (z : Fin T → Fin p → ℝ) :=
    selectedObservationOuter index i (samplingPathMap A σ z)
  have hind : iIndepFun (fun i : Fin B ↦ Z i)
      (conditionalPathLaw ν (truncationRadius κ p T)) := by
    have h := iIndepFun.precomp index.injective
      (iIndepFun_conditional_observationOuter A σ ν hbox)
    simpa only [Z, selectedObservationOuter_fin] using h
  have hint : ∀ i < B, Integrable (Z i)
      (conditionalPathLaw ν (truncationRadius κ p T)) := by
    intro i hi
    simpa only [Z, selectedObservationOuter_of_lt index hi] using
      integrable_conditional_observationOuter A σ ν (index ⟨i, hi⟩)
  simpa only [ojaSubsetProduct_def, Z] using
    integral_affine_reverseProd Z hind hint (B : ℝ)⁻¹

/-- The exact lag within a complete block controls its covariance displacement. -/
theorem completeBlock_covariance_drift_le {p k T B : ℕ} {δ Γ μ κ : ℝ}
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ) (hB : 0 < B)
    (ℓ : Fin (T / B)) (i : Fin B) :
    ‖observationCovariance (θ.signal (completeBlockIndex hB ℓ i)) σ -
        observationCovariance (θ.signal (completeBlockLast hB ℓ)) σ‖ ≤
      Γ * ((B - 1 - i.val : ℕ) : ℝ) := by
  rw [norm_sub_rev, ← Matrix.spectralNorm_eq_l2OpNorm]
  have hord : (completeBlockIndex hB ℓ i).val ≤ (completeBlockLast hB ℓ).val := by
    rw [completeBlockIndex_val, completeBlockLast_val]
    omega
  have hlag : (completeBlockLast hB ℓ).val - (completeBlockIndex hB ℓ i).val =
      B - 1 - i.val := by
    rw [completeBlockIndex_val, completeBlockLast_val]
    omega
  simpa only [hlag, mul_comm] using
    θ.temporal.observationCovariance_drift_le σ (completeBlockIndex hB ℓ i)
      (completeBlockLast hB ℓ) hord

/-- The actual conditional Oja block mean differs from the endpoint population
power by the temporal drift and the retained truncation bias. -/
theorem conditional_ojaBlock_mean_sub_le {p k T B : ℕ} {δ Γ μ κ K : ℝ}
    (hp : 0 < p) (hT : 2 ≤ T) (hκ : 0 < κ) (hB : 0 < B) (hΓ : 0 ≤ Γ)
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ)
    (hsubg : ∀ t, IsSubgaussianCovVec (fun x : Observation p ↦ x)
      (singleObservationLaw (θ.signal t) σ (θ.noise t)) (K * κ)) (ℓ : Fin (T / B)) :
    ‖(∫ z, ojaBlock B (samplingPathMap θ.signal σ z) ℓ.val
        ∂conditionalPathLaw θ.noise (truncationRadius κ p T)) -
      ojaBlockPopulation θ σ hB ℓ‖ ≤
        Real.exp (μ * δ + σ ^ 2 + ojaBiasScale p k T K κ δ μ σ) *
          ((B : ℝ) * Γ / 2 + ojaBiasScale p k T K κ δ μ σ) := by
  let index := completeBlockIndex hB ℓ
  let C (i : ℕ) := ∫ z, selectedObservationOuter index i (samplingPathMap θ.signal σ z)
    ∂conditionalPathLaw θ.noise (truncationRadius κ p T)
  let S (i : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
    if hi : i < B then observationCovariance (θ.signal (index ⟨i, hi⟩)) σ else 0
  have hC (i : ℕ) (hi : i < B) : C i =
      conditionalObservationMean θ.signal σ θ.noise (truncationRadius κ p T)
        (index ⟨i, hi⟩) := by
    simp only [C, selectedObservationOuter_of_lt index hi, conditionalObservationMean_def]
  have hS (i : ℕ) (hi : i < B) : S i =
      observationCovariance (θ.signal (index ⟨i, hi⟩)) σ := by
    simp only [S, dite_eq_left hi]
  have ha : 0 ≤ μ * δ + σ ^ 2 :=
    (Matrix.spectralNorm_nonneg _).trans
      (θ.temporal.observationCovariance_spectralNorm_le σ (completeBlockLast hB ℓ))
  have hb : 0 ≤ ojaBiasScale p k T K κ δ μ σ := by
    rw [ojaBiasScale_def]
    exact ojaTruncationBias_nonneg ha p T
  have hnorm (t : Fin T) : ‖observationCovariance (θ.signal t) σ‖ ≤ μ * δ + σ ^ 2 := by
    rw [← Matrix.spectralNorm_eq_l2OpNorm]
    exact θ.temporal.observationCovariance_spectralNorm_le σ t
  have hdrift (i : ℕ) (hi : i < B) :
      ‖S i - observationCovariance (θ.signal (completeBlockLast hB ℓ)) σ‖ ≤
        Γ * ((B - 1 - i : ℕ) : ℝ) := by
    rw [hS i hi]
    exact completeBlock_covariance_drift_le θ σ hB ℓ ⟨i, hi⟩
  simp only [ojaBlock_eq_subsetProduct hB ℓ]
  rw [integral_conditional_ojaSubsetProduct_eq hp hT hκ, ojaBlockPopulation_def]
  apply oja_population_product_perturbation hB C S _ ha hb hΓ
  · intro i hi
    rw [hC i hi, hS i hi]
    exact pca_conditionalObservationMean_sub_le hp hT hκ θ σ hsubg (index ⟨i, hi⟩)
  · intro i hi
    rw [hS i hi]
    exact hnorm _
  · exact hdrift
  · exact hnorm _

/-- The actual block error relative to its powered endpoint covariance. -/
def ojaBlockError {p k T B : ℕ} {δ Γ μ κ : ℝ}
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ) (hB : 0 < B) (ℓ : Fin (T / B))
    (x : ObservationPath p T) : Matrix (Fin p) (Fin p) ℝ :=
  ojaBlock B x ℓ.val - ojaBlockPopulation θ σ hB ℓ

theorem ojaBlockError_def {p k T B : ℕ} {δ Γ μ κ : ℝ}
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ) (hB : 0 < B) (ℓ : Fin (T / B))
    (x : ObservationPath p T) : ojaBlockError θ σ hB ℓ x =
      ojaBlock B x ℓ.val - ojaBlockPopulation θ σ hB ℓ := by rfl

theorem continuous_ojaBlockError {p k T B : ℕ} {δ Γ μ κ : ℝ}
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ) (hB : 0 < B) (ℓ : Fin (T / B)) :
    Continuous (ojaBlockError θ σ hB ℓ) :=
  (continuous_ojaBlock B ℓ.val).sub continuous_const

/-- Explicit finite radius: product fluctuations plus temporal drift and conditioning bias. -/
def ojaBlockErrorRadius (p k T B : ℕ) (K κ δ Γ μ σ : ℝ) : ℝ :=
  ojaStochasticRadius p k T B K κ δ μ σ (1 / (T : ℝ) ^ 2) +
    Real.exp (μ * δ + σ ^ 2 + ojaBiasScale p k T K κ δ μ σ) *
      ((B : ℝ) * Γ / 2 + ojaBiasScale p k T K κ δ μ σ)

theorem ojaBlockErrorRadius_def (p k T B : ℕ) (K κ δ Γ μ σ : ℝ) :
    ojaBlockErrorRadius p k T B K κ δ Γ μ σ =
      ojaStochasticRadius p k T B K κ δ μ σ (1 / (T : ℝ) ^ 2) +
        Real.exp (μ * δ + σ ^ 2 + ojaBiasScale p k T K κ δ μ σ) *
          ((B : ℝ) * Γ / 2 + ojaBiasScale p k T K κ δ μ σ) := by rfl

/-- One actual complete block obeys the explicit finite error bound under conditioning. -/
theorem conditional_ojaBlockError_failure {p k T B : ℕ} {δ Γ μ κ K : ℝ}
    (hp : 3 ≤ p) (hT : 2 ≤ T) (hκ : 0 < κ) (hB : 0 < B)
    (hδ : 0 < δ) (hμ : 1 ≤ μ) (hΓ : 0 ≤ Γ)
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ)
    (hsubg : ∀ t, IsSubgaussianCovVec (fun x : Observation p ↦ x)
      (singleObservationLaw (θ.signal t) σ (θ.noise t)) (K * κ))
    (hπ : (p : ℝ) * Real.exp (-(B : ℝ) /
      (2 * ojaCenteredNormScale p k T K κ δ μ σ ^ 2)) ≤ 1 / (T : ℝ) ^ 2)
    (ℓ : Fin (T / B)) :
    (conditionalPathLaw θ.noise (truncationRadius κ p T)).real {z |
      ojaBlockErrorRadius p k T B K κ δ Γ μ σ <
        ‖ojaBlockError θ σ hB ℓ (samplingPathMap θ.signal σ z)‖} ≤
          1 / (T : ℝ) ^ 2 := by
  have hbox := (pathCoordinateBox_pos (by omega) hT hκ θ.noise).ne'
  have := isProbabilityMeasure_conditionalPathLaw θ.noise hbox
  have htail := conditional_pca_oja_subset_product_failure hp hT hκ hB hδ hμ θ σ
    (completeBlockIndex hB ℓ) hsubg hπ
  simp only [← ojaBlock_eq_subsetProduct hB ℓ] at htail
  have hmean := conditional_ojaBlock_mean_sub_le (by omega) hT hκ hB hΓ θ σ hsubg ℓ
  apply le_trans (measureReal_mono (μ := conditionalPathLaw θ.noise
    (truncationRadius κ p T)) ?_) htail
  simpa only [ojaBlockError_def, ojaBlockErrorRadius_def] using
    norm_sub_failure_subset
      (fun z ↦ ojaBlock B (samplingPathMap θ.signal σ z) ℓ.val)
      (∫ z', ojaBlock B (samplingPathMap θ.signal σ z') ℓ.val
        ∂conditionalPathLaw θ.noise (truncationRadius κ p T))
      (ojaBlockPopulation θ σ hB ℓ)
      (r := ojaStochasticRadius p k T B K κ δ μ σ (1 / (T : ℝ) ^ 2)) hmean

/-- The source's block-size condition supplies the actual tail-probability condition. -/
theorem oja_block_size_tail_condition {p T B : ℕ} {M : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hM : 0 < M)
    (hsize : 2 * M ^ 2 * Real.log ((p : ℝ) * (T : ℝ) ^ 2) ≤ (B : ℝ)) :
    (p : ℝ) * Real.exp (-(B : ℝ) / (2 * M ^ 2)) ≤ 1 / (T : ℝ) ^ 2 := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hden : 0 < 2 * M ^ 2 := by positivity
  have harg : -(B : ℝ) / (2 * M ^ 2) ≤
      -Real.log ((p : ℝ) * (T : ℝ) ^ 2) := by
    rw [neg_div]
    apply neg_le_neg
    exact (le_div_iff₀ hden).mpr (by nlinarith [hsize])
  calc
    _ ≤ (p : ℝ) * Real.exp (-Real.log ((p : ℝ) * (T : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hpR.le
    _ = _ := by
      rw [Real.exp_neg, Real.exp_log (by positivity)]
      field_simp

/-- Counting the actual complete blocks before the union bound. -/
theorem conditional_ojaBlocks_failure_card {p k T B : ℕ} {δ Γ μ κ K : ℝ}
    (hp : 3 ≤ p) (hT : 2 ≤ T) (hκ : 0 < κ) (hB : 0 < B)
    (hδ : 0 < δ) (hμ : 1 ≤ μ) (hΓ : 0 ≤ Γ)
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ)
    (hsubg : ∀ t, IsSubgaussianCovVec (fun x : Observation p ↦ x)
      (singleObservationLaw (θ.signal t) σ (θ.noise t)) (K * κ))
    (hπ : (p : ℝ) * Real.exp (-(B : ℝ) /
      (2 * ojaCenteredNormScale p k T K κ δ μ σ ^ 2)) ≤ 1 / (T : ℝ) ^ 2) :
    (conditionalPathLaw θ.noise (truncationRadius κ p T)).real {z |
      ∃ ℓ : Fin (T / B), ojaBlockErrorRadius p k T B K κ δ Γ μ σ <
        ‖ojaBlockError θ σ hB ℓ (samplingPathMap θ.signal σ z)‖} ≤
          ((T / B : ℕ) : ℝ) * (1 / (T : ℝ) ^ 2) := by
  have hbox := (pathCoordinateBox_pos (by omega) hT hκ θ.noise).ne'
  have := isProbabilityMeasure_conditionalPathLaw θ.noise hbox
  simp only [Set.ofPred_exists]
  apply (measureReal_iUnion_fintype_le _).trans
  calc
    _ ≤ ∑ _ : Fin (T / B), 1 / (T : ℝ) ^ 2 := Finset.sum_le_sum fun ℓ _ ↦
      conditional_ojaBlockError_failure hp hT hκ hB hδ hμ hΓ θ σ hsubg hπ ℓ
    _ = _ := by simp

/-- Union over the actual complete blocks under the genuine conditional path law. -/
theorem conditional_ojaBlocks_failure {p k T B : ℕ} {δ Γ μ κ K : ℝ}
    (hp : 3 ≤ p) (hT : 2 ≤ T) (hκ : 0 < κ) (hB : 0 < B)
    (hδ : 0 < δ) (hμ : 1 ≤ μ) (hΓ : 0 ≤ Γ)
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ)
    (hsubg : ∀ t, IsSubgaussianCovVec (fun x : Observation p ↦ x)
      (singleObservationLaw (θ.signal t) σ (θ.noise t)) (K * κ))
    (hπ : (p : ℝ) * Real.exp (-(B : ℝ) /
      (2 * ojaCenteredNormScale p k T K κ δ μ σ ^ 2)) ≤ 1 / (T : ℝ) ^ 2) :
    (conditionalPathLaw θ.noise (truncationRadius κ p T)).real {z |
      ∃ ℓ : Fin (T / B), ojaBlockErrorRadius p k T B K κ δ Γ μ σ <
        ‖ojaBlockError θ σ hB ℓ (samplingPathMap θ.signal σ z)‖} ≤ 1 / (T : ℝ) := by
  have hTR : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  apply (conditional_ojaBlocks_failure_card hp hT hκ hB hδ hμ hΓ θ σ hsubg hπ).trans
  calc
    _ ≤ (T : ℝ) * (1 / (T : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_le_self T B) (by positivity)
    _ = 1 / (T : ℝ) := by field_simp

/-- Measurability of a uniform upper bound on all actual complete-block errors. -/
theorem measurableSet_ojaBlocks_bound {p k T B : ℕ} {δ Γ μ κ : ℝ}
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ) (hB : 0 < B) (r : ℝ) :
    MeasurableSet {x | ∀ ℓ : Fin (T / B), ‖ojaBlockError θ σ hB ℓ x‖ ≤ r} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun ℓ ↦ measurableSet_le
    (continuous_ojaBlockError θ σ hB ℓ).norm.measurable measurable_const

/-- Measurability of the simultaneous bad-block event for the actual observation stream. -/
theorem measurableSet_ojaBlocks_failure {p k T B : ℕ} {δ Γ μ κ : ℝ}
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ) (hB : 0 < B) (Λ : ℝ) :
    MeasurableSet {x | ∃ ℓ : Fin (T / B), Λ < ‖ojaBlockError θ σ hB ℓ x‖} := by
  simp only [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun ℓ ↦
    measurableSet_lt measurable_const (continuous_ojaBlockError θ σ hB ℓ).norm.measurable

/-- Actual finite-stream Lemma 4, after removing the coordinate conditioning. -/
theorem pca_ojaBlocks_failure {p k T B : ℕ} {δ Γ μ κ K : ℝ}
    (hp : 3 ≤ p) (hT : 2 ≤ T) (hκ : 0 < κ) (hB : 0 < B)
    (hδ : 0 < δ) (hμ : 1 ≤ μ) (hΓ : 0 ≤ Γ)
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ)
    (hsubg : ∀ t, IsSubgaussianCovVec (fun x : Observation p ↦ x)
      (singleObservationLaw (θ.signal t) σ (θ.noise t)) (K * κ))
    (hπ : (p : ℝ) * Real.exp (-(B : ℝ) /
      (2 * ojaCenteredNormScale p k T K κ δ μ σ ^ 2)) ≤ 1 / (T : ℝ) ^ 2) :
    (θ.law σ).real {x | ∃ ℓ : Fin (T / B),
      ojaBlockErrorRadius p k T B K κ δ Γ μ σ < ‖ojaBlockError θ σ hB ℓ x‖} ≤
        2 / (T : ℝ) := by
  have hcond := conditional_ojaBlocks_failure hp hT hκ hB hδ hμ hΓ θ σ hsubg hπ
  have hs := measurableSet_pathCoordinateBox p T (truncationRadius κ p T)
  have hgood : 1 - 1 / (T : ℝ) ≤ (standardizedPathLaw θ.noise).real
      (pathCoordinateBox p T (truncationRadius κ p T)) := by
    simpa only [pathCoordinateBox_def] using
      lemmaTwentyOne (by omega) (by omega) hκ θ.noise
  have hmass := measureReal_add_measureReal_compl (μ := standardizedPathLaw θ.noise) hs
  rw [probReal_univ] at hmass
  have hbad : (standardizedPathLaw θ.noise).real
      (pathCoordinateBox p T (truncationRadius κ p T))ᶜ ≤ 1 / (T : ℝ) := by linarith
  have htransfer := measureReal_le_cond_add_compl (standardizedPathLaw θ.noise) hs
    {z | ∃ ℓ : Fin (T / B), ojaBlockErrorRadius p k T B K κ δ Γ μ σ <
      ‖ojaBlockError θ σ hB ℓ (samplingPathMap θ.signal σ z)‖}
  rw [← conditionalPathLaw_def] at htransfer
  have hresult := htransfer.trans (add_le_add hcond hbad)
  rw [PCAParameter.law_def, observationPathLaw_eq_sampling_map, Measure.real,
    Measure.map_apply (measurable_samplingPathMap θ.signal σ)
      (measurableSet_ojaBlocks_failure θ σ hB _)]
  -- Fold `Measure.real` and the map preimage into the sampling-path event.
  change (standardizedPathLaw θ.noise).real {z | ∃ ℓ : Fin (T / B),
    ojaBlockErrorRadius p k T B K κ δ Γ μ σ <
      ‖ojaBlockError θ σ hB ℓ (samplingPathMap θ.signal σ z)‖} ≤ 2 / (T : ℝ)
  exact hresult.trans_eq (by ring)

/-- A universal noise constant gives a finite, uniform block bound over the full
temporal PCA model. In particular, all second-moment bias terms are derived and
retained, and the theorem also permits stationary signals and zero observation noise. -/
theorem exists_pca_oja_block_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ {p k T B : ℕ} {δ Γ μ κ : ℝ},
      3 ≤ p → 2 ≤ T → 0 < κ → ∀ (hB : 0 < B), 0 < δ → 1 ≤ μ → 0 ≤ Γ →
      ∀ (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ),
        2 * ojaCenteredNormScale p k T K κ δ μ σ ^ 2 *
          Real.log ((p : ℝ) * (T : ℝ) ^ 2) ≤ (B : ℝ) →
        (θ.law σ).real {x | ∃ ℓ : Fin (T / B),
          ojaBlockErrorRadius p k T B K κ δ Γ μ σ < ‖ojaBlockError θ σ hB ℓ x‖} ≤
            2 / (T : ℝ) := by
  obtain ⟨K, hK, hsubg⟩ := exists_isSubgaussianCovVec_singleObservationLaw
  refine ⟨K, hK, ?_⟩
  intro p k T B δ Γ μ κ hp hT hκ hB hδ hμ hΓ θ σ hsize
  exact pca_ojaBlocks_failure hp hT hκ hB hδ hμ hΓ θ σ
    (fun t ↦ hsubg hκ (θ.signal t) σ (θ.noise t))
    (oja_block_size_tail_condition (by omega) (by omega)
      (ojaCenteredNormScale_pos hδ hμ) hsize)

end

end

end Papers.arxiv_1902_03223
