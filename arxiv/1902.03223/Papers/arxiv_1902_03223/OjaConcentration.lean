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

public import Papers.arxiv_1902_03223.OjaTruncationBias
public import Papers.arxiv_1902_03223.MatrixProductTailBound
public import Papers.arxiv_1902_03223.NPMConcentration

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Oja concentration for the actual finite observation stream

The finite bound retains the bias of coordinate truncation. The probability law,
independence, almost-sure bounds, conditional matrix means, and product means are
derived from the model. The integer block size is used with learning rate `1/B`.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix Matrix.Norms.L2Operator

/-- A selected observation's actual rank-one matrix, extended by zero past its finite list. -/
def selectedObservationOuter {p T B : ℕ} (index : Fin B ↪ Fin T) (i : ℕ)
    (x : ObservationPath p T) : Matrix (Fin p) (Fin p) ℝ :=
  if hi : i < B then observationOuter (x (index ⟨i, hi⟩)) else 0

theorem selectedObservationOuter_of_lt {p T B : ℕ} (index : Fin B ↪ Fin T)
    {i : ℕ} (hi : i < B) (x : ObservationPath p T) :
    selectedObservationOuter index i x = observationOuter (x (index ⟨i, hi⟩)) := by
  simp only [selectedObservationOuter, dite_eq_left hi]

theorem selectedObservationOuter_fin {p T B : ℕ} (index : Fin B ↪ Fin T)
    (i : Fin B) (x : ObservationPath p T) :
    selectedObservationOuter index i.val x = observationOuter (x (index i)) := by
  exact selectedObservationOuter_of_lt index i.isLt x

theorem continuous_selectedObservationOuter {p T B : ℕ} (index : Fin B ↪ Fin T)
    (i : ℕ) : Continuous (selectedObservationOuter (p := p) index i) := by
  unfold selectedObservationOuter
  split_ifs
  · exact (continuous_observationOuter p).comp (continuous_apply _)
  · exact continuous_const

/-- The actual Oja product over an injectively selected finite observation list. -/
def ojaSubsetProduct {p T B : ℕ} (index : Fin B ↪ Fin T)
    (x : ObservationPath p T) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.reverseProd (fun i ↦ 1 + (B : ℝ)⁻¹ • selectedObservationOuter index i x) B

theorem ojaSubsetProduct_def {p T B : ℕ} (index : Fin B ↪ Fin T)
    (x : ObservationPath p T) :
    ojaSubsetProduct index x =
      Matrix.reverseProd (fun i ↦ 1 + (B : ℝ)⁻¹ • selectedObservationOuter index i x) B := by rfl

theorem continuous_ojaSubsetProduct {p T B : ℕ} (index : Fin B ↪ Fin T) :
    Continuous (ojaSubsetProduct (p := p) index) := by
  have h (n : ℕ) : Continuous (fun x : ObservationPath p T ↦
      Matrix.reverseProd (fun i ↦ 1 + (B : ℝ)⁻¹ • selectedObservationOuter index i x) n) := by
    induction n with
    | zero => simpa only [Matrix.reverseProd_zero] using continuous_const
    | succ n ih =>
      simp only [Matrix.reverseProd_succ]
      exact (continuous_const.add
        ((continuous_selectedObservationOuter index n).const_smul ((B : ℝ)⁻¹))).mul ih
  exact h B

/-- Uniform retained truncation bias over the paper's temporal parameter class. -/
def ojaBiasScale (p k T : ℕ) (K κ δ μ σ : ℝ) : ℝ :=
  ojaTruncationBias (K * κ) (μ * δ + σ ^ 2) ((k : ℝ) * (μ * δ) + p * σ ^ 2) p T

theorem ojaBiasScale_def (p k T : ℕ) (K κ δ μ σ : ℝ) :
    ojaBiasScale p k T K κ δ μ σ =
      ojaTruncationBias (K * κ) (μ * δ + σ ^ 2)
        ((k : ℝ) * (μ * δ) + p * σ ^ 2) p T := by rfl

/-- Almost-sure centered matrix bound, including the finite conditional bias. -/
def ojaCenteredNormScale (p k T : ℕ) (K κ δ μ σ : ℝ) : ℝ :=
  (μ * δ + σ ^ 2) * ((p : ℝ) * truncationRadius κ p T ^ 2 + 1) +
    ojaBiasScale p k T K κ δ μ σ

theorem ojaCenteredNormScale_def (p k T : ℕ) (K κ δ μ σ : ℝ) :
    ojaCenteredNormScale p k T K κ δ μ σ =
      (μ * δ + σ ^ 2) * ((p : ℝ) * truncationRadius κ p T ^ 2 + 1) +
        ojaBiasScale p k T K κ δ μ σ := by rfl

/-- Positivity of the derived matrix bound needs no positive observation noise. -/
theorem ojaCenteredNormScale_pos {p k T : ℕ} {K κ δ μ σ : ℝ}
    (hδ : 0 < δ) (hμ : 1 ≤ μ) : 0 < ojaCenteredNormScale p k T K κ δ μ σ := by
  have ha : 0 < μ * δ + σ ^ 2 :=
    add_pos_of_pos_of_nonneg (mul_pos (lt_of_lt_of_le zero_lt_one hμ) hδ) (sq_nonneg σ)
  have hb : 0 ≤ ojaBiasScale p k T K κ δ μ σ := by
    rw [ojaBiasScale_def]
    exact ojaTruncationBias_nonneg ha.le p T
  rw [ojaCenteredNormScale_def]
  have hraw : 0 ≤ (p : ℝ) * truncationRadius κ p T ^ 2 := by positivity
  positivity

/-- The explicit conditional product-concentration radius at failure probability `π₀`. -/
def ojaStochasticRadius (p k T B : ℕ) (K κ δ μ σ π₀ : ℝ) : ℝ :=
  Real.exp (μ * δ + σ ^ 2 + ojaBiasScale p k T K κ δ μ σ) *
    Real.sqrt ((2 * Real.exp 1 ^ 2 * ojaCenteredNormScale p k T K κ δ μ σ ^ 2 / B) *
      Real.log ((p : ℝ) / π₀))

theorem ojaStochasticRadius_def (p k T B : ℕ) (K κ δ μ σ π₀ : ℝ) :
    ojaStochasticRadius p k T B K κ δ μ σ π₀ =
      Real.exp (μ * δ + σ ^ 2 + ojaBiasScale p k T K κ δ μ σ) *
        Real.sqrt ((2 * Real.exp 1 ^ 2 * ojaCenteredNormScale p k T K κ δ μ σ ^ 2 / B) *
          Real.log ((p : ℝ) / π₀)) := by rfl

/-- Full-model uniform control of the actual finite conditioning bias. -/
theorem pca_conditionalObservationMean_sub_le {p k T : ℕ} {δ Γ μ κ K : ℝ}
    (hp : 0 < p) (hT : 2 ≤ T) (hκ : 0 < κ)
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ)
    (hsubg : ∀ t, IsSubgaussianCovVec (fun x : Observation p ↦ x)
      (singleObservationLaw (θ.signal t) σ (θ.noise t)) (K * κ)) (t : Fin T) :
    ‖conditionalObservationMean θ.signal σ θ.noise (truncationRadius κ p T) t -
        observationCovariance (θ.signal t) σ‖ ≤ ojaBiasScale p k T K κ δ μ σ := by
  apply (conditionalObservationMean_sub_le hp hT hκ θ.signal σ θ.noise t (hsubg t)).trans
  rw [ojaBiasScale_def]
  apply ojaTruncationBias_mono
  · rw [← Matrix.spectralNorm_eq_l2OpNorm]
    exact θ.temporal.observationCovariance_spectralNorm_le σ t
  · exact (observationCovariance_posSemidef (θ.signal t) σ).trace_nonneg
  · exact θ.temporal.observationCovariance_trace_le σ t

/-- Uniform norm control of the actual conditional means, with their bias retained. -/
theorem pca_conditionalObservationMean_norm_le {p k T : ℕ} {δ Γ μ κ K : ℝ}
    (hp : 0 < p) (hT : 2 ≤ T) (hκ : 0 < κ)
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ)
    (hsubg : ∀ t, IsSubgaussianCovVec (fun x : Observation p ↦ x)
      (singleObservationLaw (θ.signal t) σ (θ.noise t)) (K * κ)) (t : Fin T) :
    ‖conditionalObservationMean θ.signal σ θ.noise (truncationRadius κ p T) t‖ ≤
      μ * δ + σ ^ 2 + ojaBiasScale p k T K κ δ μ σ := by
  have hnorm : ‖observationCovariance (θ.signal t) σ‖ ≤ μ * δ + σ ^ 2 := by
    rw [← Matrix.spectralNorm_eq_l2OpNorm]
    exact θ.temporal.observationCovariance_spectralNorm_le σ t
  have htri : ‖conditionalObservationMean θ.signal σ θ.noise (truncationRadius κ p T) t‖ ≤
      ‖conditionalObservationMean θ.signal σ θ.noise (truncationRadius κ p T) t -
        observationCovariance (θ.signal t) σ‖ + ‖observationCovariance (θ.signal t) σ‖ := by
    simpa only [sub_add_cancel] using norm_add_le
      (conditionalObservationMean θ.signal σ θ.noise (truncationRadius κ p T) t -
        observationCovariance (θ.signal t) σ) (observationCovariance (θ.signal t) σ)
  have h := htri.trans
    (add_le_add (pca_conditionalObservationMean_sub_le hp hT hκ θ σ hsubg t) hnorm)
  simpa only [add_comm] using h

/-- The centered matrix bound used by Lemma 22 is derived almost surely under the box law. -/
theorem pca_ae_conditional_outer_deviation_le {p k T : ℕ} {δ Γ μ κ K : ℝ}
    (hp : 0 < p) (hT : 2 ≤ T) (hκ : 0 < κ)
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ)
    (hsubg : ∀ t, IsSubgaussianCovVec (fun x : Observation p ↦ x)
      (singleObservationLaw (θ.signal t) σ (θ.noise t)) (K * κ)) (t : Fin T) :
    ∀ᵐ z ∂conditionalPathLaw θ.noise (truncationRadius κ p T),
      ‖observationOuter (samplingPathMap θ.signal σ z t) -
        conditionalObservationMean θ.signal σ θ.noise (truncationRadius κ p T) t‖ ≤
          ojaCenteredNormScale p k T K κ δ μ σ := by
  have hnorm : ‖observationCovariance (θ.signal t) σ‖ ≤ μ * δ + σ ^ 2 := by
    rw [← Matrix.spectralNorm_eq_l2OpNorm]
    exact θ.temporal.observationCovariance_spectralNorm_le σ t
  filter_upwards [ae_conditional_observationOuter_norm_le θ.signal σ θ.noise t] with z hz
  apply (norm_sub_le _ _).trans
  apply (add_le_add hz
    (pca_conditionalObservationMean_norm_le hp hT hκ θ σ hsubg t)).trans
  rw [ojaCenteredNormScale_def]
  have hmul := mul_le_mul_of_nonneg_right hnorm
    (show 0 ≤ (p : ℝ) * truncationRadius κ p T ^ 2 by positivity)
  nlinarith

/-- Actual independent conditional outer products satisfy the source product tail. -/
theorem conditional_pca_oja_subset_product_failure
    {p k T B : ℕ} {δ Γ μ κ K π₀ : ℝ}
    (hp : 3 ≤ p) (hT : 2 ≤ T) (hκ : 0 < κ) (hB : 0 < B)
    (hδ : 0 < δ) (hμ : 1 ≤ μ)
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ) (index : Fin B ↪ Fin T)
    (hsubg : ∀ t, IsSubgaussianCovVec (fun x : Observation p ↦ x)
      (singleObservationLaw (θ.signal t) σ (θ.noise t)) (K * κ))
    (hπ : (p : ℝ) * Real.exp (-(B : ℝ) /
      (2 * ojaCenteredNormScale p k T K κ δ μ σ ^ 2)) ≤ π₀) :
    (conditionalPathLaw θ.noise (truncationRadius κ p T)).real {z |
      ojaStochasticRadius p k T B K κ δ μ σ π₀ <
        ‖ojaSubsetProduct index (samplingPathMap θ.signal σ z) -
          ∫ z', ojaSubsetProduct index (samplingPathMap θ.signal σ z')
            ∂conditionalPathLaw θ.noise (truncationRadius κ p T)‖} ≤ π₀ := by
  have hp0 : 0 < p := by omega
  have hbox := (pathCoordinateBox_pos hp0 hT hκ θ.noise).ne'
  have := isProbabilityMeasure_conditionalPathLaw θ.noise hbox
  let Z (i : ℕ) (z : Fin T → Fin p → ℝ) :=
    selectedObservationOuter index i (samplingPathMap θ.signal σ z)
  have hind : iIndepFun (fun i : Fin B ↦ Z i) (conditionalPathLaw θ.noise
      (truncationRadius κ p T)) := by
    have h := iIndepFun.precomp index.injective
      (iIndepFun_conditional_observationOuter θ.signal σ θ.noise hbox)
    simpa only [Z, selectedObservationOuter_fin] using h
  have hint : ∀ i < B, Integrable (Z i)
      (conditionalPathLaw θ.noise (truncationRadius κ p T)) := by
    intro i hi
    simpa only [Z, selectedObservationOuter_of_lt index hi] using
      integrable_conditional_observationOuter θ.signal σ θ.noise (index ⟨i, hi⟩)
  have hmean (i : ℕ) (hi : i < B) :
      (∫ z, Z i z ∂conditionalPathLaw θ.noise (truncationRadius κ p T)) =
        conditionalObservationMean θ.signal σ θ.noise (truncationRadius κ p T)
          (index ⟨i, hi⟩) := by
    simp only [Z, selectedObservationOuter_of_lt index hi, conditionalObservationMean_def]
  have ha : 0 ≤ μ * δ + σ ^ 2 :=
    (Matrix.spectralNorm_nonneg _).trans
      (θ.temporal.observationCovariance_spectralNorm_le σ (index ⟨0, hB⟩))
  have hb : 0 ≤ ojaBiasScale p k T K κ δ μ σ := by
    rw [ojaBiasScale_def]
    exact ojaTruncationBias_nonneg ha p T
  have h := near_identity_product_failure hp hB Z hind hint (add_nonneg ha hb)
    (ojaCenteredNormScale_pos hδ hμ)
    (fun i hi ↦ by
      rw [hmean i hi]
      exact pca_conditionalObservationMean_norm_le hp0 hT hκ θ σ hsubg (index ⟨i, hi⟩))
    (fun i hi ↦ by
      rw [hmean i hi]
      simpa only [Z, selectedObservationOuter_of_lt index hi] using
        pca_ae_conditional_outer_deviation_le hp0 hT hκ θ σ hsubg (index ⟨i, hi⟩)) hπ
  simpa only [ojaStochasticRadius_def, ojaSubsetProduct_def, Z] using h

/-- Returning from a conditional probability costs only the actual discarded mass. -/
theorem measureReal_le_cond_add_compl {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s)
    (e : Set Ω) : μ.real e ≤ (cond μ s).real e + μ.real sᶜ := by
  have hcover : e ⊆ (s ∩ e) ∪ sᶜ := by intro x hx; by_cases hxs : x ∈ s <;> simp [hx, hxs]
  have hle := (measureReal_mono (μ := μ) hcover).trans (measureReal_union_le _ _)
  have hmul := congrArg ENNReal.toReal (cond_mul_eq_inter hs e μ)
  have hmass : μ.real s ≤ 1 := measureReal_le_one
  simp only [ENNReal.toReal_mul, ← measureReal_def] at hmul
  rw [← hmul] at hle
  exact hle.trans (add_le_add
    (mul_le_of_le_one_right (measureReal_nonneg (μ := cond μ s) (s := e)) hmass) le_rfl)

end

end

end Papers.arxiv_1902_03223
