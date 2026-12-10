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

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.MeasureTheory.Geometric.ProjectionGrassmannian
public import PaperLib.Statistics.Minimax.LowerBounds.LeCamMixture
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Tactic.FunProp

/-!
# Statistical model for robust streaming PCA

This file implements model (1) and Definitions 1--2 of arXiv:1902.03223v4.
The output space is the canonical rank-k orthogonal projection Grassmannian.
The signal class contains all matrices satisfying the stated spectral and drift
bounds, including non-isotropic spikes. Coordinates and observation times are
independent by construction of the finite product measures.

The distributional index suppressed by the source's notation `X ∼ A` is explicit:
Appendix C.3 invokes inclusion of the Gaussian subclass in the sub-Gaussian class.
Risk is the canonical randomized decision-theoretic risk. A lower bound over all
Markov estimators implies the same bound for any streaming subclass.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

/-- The genuine Euclidean observation space. -/
abbrev Observation (p : ℕ) := EuclideanSpace ℝ (Fin p)

/-- A finite observation history, with chronological indices `0, ..., T-1`. -/
abbrev ObservationPath (p T : ℕ) := Fin T → Observation p

/-- The paper's rectangular signal matrices. -/
abbrev SignalMatrix (p k : ℕ) := Matrix (Fin p) (Fin k) ℝ

/-- The canonical Grassmannian represented by rank-k orthogonal projections. -/
abbrev PrincipalSubspace (p k : ℕ) := projectionGrassmannian (Observation p) k

/-- The noise-free covariance `A Aᵀ`. -/
def signalCovariance {p k : ℕ} (A : SignalMatrix p k) : Matrix (Fin p) (Fin p) ℝ :=
  A * Aᵀ

theorem signalCovariance_def {p k : ℕ} (A : SignalMatrix p k) :
    signalCovariance A = A * Aᵀ := by rfl

/-- Every signal covariance is genuinely positive semidefinite. -/
theorem signalCovariance_posSemidef {p k : ℕ} (A : SignalMatrix p k) :
    (signalCovariance A).PosSemidef := by
  simpa [signalCovariance] using Matrix.posSemidef_self_mul_conjTranspose A

/-- The observed spiked covariance `A Aᵀ + σ² I`. -/
def observationCovariance {p k : ℕ} (A : SignalMatrix p k) (σ : ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  signalCovariance A + σ ^ 2 • 1

theorem observationCovariance_def {p k : ℕ} (A : SignalMatrix p k) (σ : ℝ) :
    observationCovariance A σ = signalCovariance A + σ ^ 2 • 1 := by rfl

/-- The square root used by the model always has a positive-semidefinite input. -/
theorem observationCovariance_posSemidef {p k : ℕ} (A : SignalMatrix p k) (σ : ℝ) :
    (observationCovariance A σ).PosSemidef :=
  (signalCovariance_posSemidef A).add (Matrix.PosSemidef.one.smul (sq_nonneg σ))

/-- Positive observation noise makes the covariance nondegenerate. -/
theorem observationCovariance_posDef {p k : ℕ} (A : SignalMatrix p k) {σ : ℝ}
    (hσ : 0 < σ) : (observationCovariance A σ).PosDef :=
  Matrix.PosDef.posSemidef_add (signalCovariance_posSemidef A)
    (Matrix.PosDef.one.smul (sq_pos_of_pos hσ))

/-- Orthogonal projection onto the actual column space of `A`. -/
def signalProjection {p k : ℕ} (A : SignalMatrix p k) :
    Observation p →L[ℝ] Observation p :=
  (LinearMap.range A.toEuclideanLin).starProjection

theorem signalProjection_def {p k : ℕ} (A : SignalMatrix p k) :
    signalProjection A = (LinearMap.range A.toEuclideanLin).starProjection := by rfl

/-- The temporal uncertainty set of Definition 1, with `k > 0` guarding the source's
one-based singular-value index. No isotropic-spike assumption is imposed. -/
structure InTemporalUncertainty {p k T : ℕ} (δ Γ μ : ℝ)
    (A : Fin T → SignalMatrix p k) : Prop where
  /-- The signal has a positive target rank. -/
  rank_pos : 0 < k
  /-- The last signal singular value is bounded below by the gap. -/
  gap : ∀ t, δ ≤ (signalCovariance (A t)).singularValue (k - 1)
  /-- The leading signal singular value has the source's upper bound. -/
  spectral_bound : ∀ t, (signalCovariance (A t)).singularValue 0 ≤ μ * δ
  /-- Adjacent covariances obey the per-observation drift budget. -/
  step_drift : ∀ t u : Fin T, t.val + 1 = u.val →
    Matrix.spectralNorm (signalCovariance (A u) - signalCovariance (A t)) ≤ Γ

theorem inTemporalUncertainty_iff {p k T : ℕ} (δ Γ μ : ℝ)
    (A : Fin T → SignalMatrix p k) :
    InTemporalUncertainty δ Γ μ A ↔ 0 < k ∧
      (∀ t, δ ≤ (signalCovariance (A t)).singularValue (k - 1)) ∧
      (∀ t, (signalCovariance (A t)).singularValue 0 ≤ μ * δ) ∧
      ∀ t u : Fin T, t.val + 1 = u.val →
        Matrix.spectralNorm (signalCovariance (A u) - signalCovariance (A t)) ≤ Γ := by
  constructor
  · intro h
    exact ⟨h.rank_pos, h.gap, h.spectral_bound, h.step_drift⟩
  · rintro ⟨hk, hgap, hupper, hdrift⟩
    exact ⟨hk, hgap, hupper, hdrift⟩

/-- The positive spectral gap forces every signal matrix to have exactly `k` columns
in its range; thus the loss targets a genuine point of the rank-`k` Grassmannian. -/
theorem InTemporalUncertainty.rank_eq {p k T : ℕ} {δ Γ μ : ℝ}
    {A : Fin T → SignalMatrix p k} (hA : InTemporalUncertainty δ Γ μ A)
    (hδ : 0 < δ) (t : Fin T) : (A t).rank = k := by
  have hpos := lt_of_lt_of_le hδ (hA.gap t)
  have hlow := (Matrix.singularValue_pos_iff (signalCovariance (A t)) (k - 1)).mp hpos
  rw [signalCovariance, Matrix.rank_self_mul_transpose] at hlow
  have hupp : (A t).rank ≤ k := by simpa using Matrix.rank_le_card_width (A t)
  have hk := hA.rank_pos
  omega

/-- The actual signal projection has rank `k` under the model's gap assumption. -/
theorem InTemporalUncertainty.projection_mem {p k T : ℕ} {δ Γ μ : ℝ}
    {A : Fin T → SignalMatrix p k} (hA : InTemporalUncertainty δ Γ μ A)
    (hδ : 0 < δ) (t : Fin T) :
    signalProjection (A t) ∈ projectionGrassmannian (Observation p) k := by
  apply starProjection_mem_projectionGrassmannian_iff.mpr
  rw [← Matrix.rank_eq_finrank_range_toEuclideanLin]
  exact hA.rank_eq hδ t

/-- A standardized scalar coordinate law with a positive exponential-square bound.
The last two fields state the usual `ψ₂` bound without a totalized integral.
Moment integrability is recorded explicitly for the same reason. -/
structure StandardCoordinateLaw (κ : ℝ) (ν : Measure ℝ) : Prop where
  positive_bound : 0 < κ
  probability : IsProbabilityMeasure ν
  integrable_id : Integrable (fun x : ℝ ↦ x) ν
  integrable_sq : Integrable (fun x : ℝ ↦ x ^ 2) ν
  centered : (∫ x : ℝ, x ∂ν) = 0
  unit_second_moment : (∫ x : ℝ, x ^ 2 ∂ν) = 1
  integrable_exp_sq : Integrable (fun x : ℝ ↦ Real.exp ((x / κ) ^ 2)) ν
  exp_sq_le_two : (∫ x : ℝ, Real.exp ((x / κ) ^ 2) ∂ν) ≤ 2

/-- An admissible coordinate distribution, including its actual probability measure. -/
structure CoordinateNoise (κ : ℝ) where
  /-- The probability law of one standardized scalar coordinate. -/
  law : Measure ℝ
  standard : StandardCoordinateLaw κ law

instance {κ : ℝ} (ν : CoordinateNoise κ) : IsProbabilityMeasure ν.law :=
  ν.standard.probability

/-- The coordinate identification preserves measurability. -/
theorem measurable_coordinates_toEuclidean (p : ℕ) :
    Measurable (WithLp.toLp 2 : (Fin p → ℝ) → Observation p) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).measurable

/-- Independent standardized coordinates as a measure on Euclidean space. -/
def coordinateNoiseLaw {p : ℕ} {κ : ℝ} (ν : Fin p → CoordinateNoise κ) :
    Measure (Observation p) :=
  (Measure.pi fun i ↦ (ν i).law).map (WithLp.toLp 2)

theorem coordinateNoiseLaw_def {p : ℕ} {κ : ℝ} (ν : Fin p → CoordinateNoise κ) :
    coordinateNoiseLaw ν = (Measure.pi fun i ↦ (ν i).law).map (WithLp.toLp 2) := by rfl

instance {p : ℕ} {κ : ℝ} (ν : Fin p → CoordinateNoise κ) :
    IsProbabilityMeasure (coordinateNoiseLaw ν) := by
  unfold coordinateNoiseLaw
  infer_instance

/-- The genuine positive-semidefinite matrix square-root transformation in model (1). -/
def observationMap {p k : ℕ} (A : SignalMatrix p k) (σ : ℝ) :
    Observation p → Observation p :=
  (CFC.sqrt (observationCovariance A σ)).toEuclideanLin

theorem observationMap_def {p k : ℕ} (A : SignalMatrix p k) (σ : ℝ) :
    observationMap A σ =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (observationCovariance A σ))) := by rfl

/-- The observation map is measurable; the model does not rely on the fallback branch
of the measure pushforward definition. -/
theorem measurable_observationMap {p k : ℕ} (A : SignalMatrix p k) (σ : ℝ) :
    Measurable (observationMap A σ) :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ)
    (CFC.sqrt (observationCovariance A σ))).continuous.measurable

/-- The distribution of one observation under model (1). -/
def singleObservationLaw {p k : ℕ} {κ : ℝ} (A : SignalMatrix p k) (σ : ℝ)
    (ν : Fin p → CoordinateNoise κ) : Measure (Observation p) :=
  (coordinateNoiseLaw ν).map (observationMap A σ)

theorem singleObservationLaw_def {p k : ℕ} {κ : ℝ} (A : SignalMatrix p k) (σ : ℝ)
    (ν : Fin p → CoordinateNoise κ) :
    singleObservationLaw A σ ν = (coordinateNoiseLaw ν).map (observationMap A σ) := by rfl

instance {p k : ℕ} {κ : ℝ} (A : SignalMatrix p k) (σ : ℝ)
    (ν : Fin p → CoordinateNoise κ) : IsProbabilityMeasure (singleObservationLaw A σ ν) := by
  unfold singleObservationLaw
  infer_instance

/-- Independent observations over time, each with its actual time-dependent covariance. -/
def observationPathLaw {p k T : ℕ} {κ : ℝ} (A : Fin T → SignalMatrix p k) (σ : ℝ)
    (ν : Fin T → Fin p → CoordinateNoise κ) : Measure (ObservationPath p T) :=
  Measure.pi fun t ↦ singleObservationLaw (A t) σ (ν t)

theorem observationPathLaw_def {p k T : ℕ} {κ : ℝ}
    (A : Fin T → SignalMatrix p k) (σ : ℝ)
    (ν : Fin T → Fin p → CoordinateNoise κ) :
    observationPathLaw A σ ν =
      Measure.pi (fun t ↦ singleObservationLaw (A t) σ (ν t)) := by rfl

instance {p k T : ℕ} {κ : ℝ} (A : Fin T → SignalMatrix p k) (σ : ℝ)
    (ν : Fin T → Fin p → CoordinateNoise κ) :
    IsProbabilityMeasure (observationPathLaw A σ ν) := by
  unfold observationPathLaw
  infer_instance

/-- The final observed index; positivity prevents natural-subtraction totalization. -/
def terminalIndex (T : ℕ) (hT : 0 < T) : Fin T :=
  ⟨T - 1, Nat.sub_lt hT (by decide)⟩

theorem terminalIndex_val (T : ℕ) (hT : 0 < T) :
    (terminalIndex T hT).val = T - 1 := by rfl

/-- A full statistical parameter consists of a signal trajectory and admissible noise laws. -/
structure PCAParameter (p k T : ℕ) (δ Γ μ κ : ℝ) where
  /-- The time-indexed signal loading matrices. -/
  signal : Fin T → SignalMatrix p k
  temporal : InTemporalUncertainty δ Γ μ signal
  /-- The independent standardized coordinate laws at each observation time. -/
  noise : Fin T → Fin p → CoordinateNoise κ

/-- The observation distribution at a full statistical parameter. -/
def PCAParameter.law {p k T : ℕ} {δ Γ μ κ : ℝ}
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ) : Measure (ObservationPath p T) :=
  observationPathLaw θ.signal σ θ.noise

theorem PCAParameter.law_def {p k T : ℕ} {δ Γ μ κ : ℝ}
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ) :
    θ.law σ = observationPathLaw θ.signal σ θ.noise := by rfl

instance {p k T : ℕ} {δ Γ μ κ : ℝ}
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ) : IsProbabilityMeasure (θ.law σ) := by
  unfold PCAParameter.law
  infer_instance

/-- The terminal estimand as a point of the canonical Grassmannian. -/
def PCAParameter.target {p k T : ℕ} {δ Γ μ κ : ℝ}
    (θ : PCAParameter p k T δ Γ μ κ) (hδ : 0 < δ) (hT : 0 < T) :
    PrincipalSubspace p k :=
  ⟨signalProjection (θ.signal (terminalIndex T hT)),
    θ.temporal.projection_mem hδ (terminalIndex T hT)⟩

theorem PCAParameter.target_val {p k T : ℕ} {δ Γ μ κ : ℝ}
    (θ : PCAParameter p k T δ Γ μ κ) (hδ : 0 < δ) (hT : 0 < T) :
    (θ.target hδ hT).1 = signalProjection (θ.signal (terminalIndex T hT)) := by rfl

/-- The exact operator-norm subspace loss at the terminal signal. -/
def terminalLoss {p k T : ℕ} {δ Γ μ κ : ℝ} (hT : 0 < T)
    (θ : PCAParameter p k T δ Γ μ κ) (Q : PrincipalSubspace p k) : ℝ≥0∞ :=
  ENNReal.ofReal ‖signalProjection (θ.signal (terminalIndex T hT)) - Q.1‖

theorem terminalLoss_def {p k T : ℕ} {δ Γ μ κ : ℝ} (hT : 0 < T)
    (θ : PCAParameter p k T δ Γ μ κ) (Q : PrincipalSubspace p k) :
    terminalLoss hT θ Q =
      ENNReal.ofReal ‖signalProjection (θ.signal (terminalIndex T hT)) - Q.1‖ := by rfl

/-- Definition 2's minimax risk with the observation-law index explicit, allowing all
randomized estimators. Every streaming estimator is included in this larger estimator class. -/
def pcaMinimaxRisk (p k T : ℕ) (δ Γ μ κ σ : ℝ) (hT : 0 < T) : ℝ≥0∞ :=
  Statistics.MinimaxBounds.randomizedMinimaxRisk
    (fun θ : PCAParameter p k T δ Γ μ κ ↦ θ.law σ) (terminalLoss hT)

theorem pcaMinimaxRisk_def (p k T : ℕ) (δ Γ μ κ σ : ℝ) (hT : 0 < T) :
    pcaMinimaxRisk p k T δ Γ μ κ σ hT =
      Statistics.MinimaxBounds.randomizedMinimaxRisk
        (fun θ : PCAParameter p k T δ Γ μ κ ↦ θ.law σ) (terminalLoss hT) := by rfl

/-- The stricter subclass in which every standardized coordinate at every time has
one common scalar law. Independence already follows from the product construction. -/
def HasCommonCoordinateLaw {p k T : ℕ} {δ Γ μ κ : ℝ}
    (θ : PCAParameter p k T δ Γ μ κ) : Prop :=
  ∃ ν : CoordinateNoise κ, ∀ t i, (θ.noise t i).law = ν.law

theorem hasCommonCoordinateLaw_iff {p k T : ℕ} {δ Γ μ κ : ℝ}
    (θ : PCAParameter p k T δ Γ μ κ) :
    HasCommonCoordinateLaw θ ↔
      ∃ ν : CoordinateNoise κ, ∀ t i, (θ.noise t i).law = ν.law := by rfl

/-- Parameters with genuinely independent and identically distributed standardized
noise entries, preserving the source's explicit i.i.d. assumption. -/
abbrev IidPCAParameter (p k T : ℕ) (δ Γ μ κ : ℝ) :=
  {θ : PCAParameter p k T δ Γ μ κ // HasCommonCoordinateLaw θ}

/-- Minimax risk already over the stricter i.i.d. noise subclass. Lower bounds for
this risk cannot depend on allowing different noise distributions across times. -/
def iidPcaMinimaxRisk (p k T : ℕ) (δ Γ μ κ σ : ℝ) (hT : 0 < T) : ℝ≥0∞ :=
  Statistics.MinimaxBounds.randomizedMinimaxRisk
    (fun θ : IidPCAParameter p k T δ Γ μ κ ↦ θ.1.law σ)
    (fun θ ↦ terminalLoss hT θ.1)

theorem iidPcaMinimaxRisk_def (p k T : ℕ) (δ Γ μ κ σ : ℝ) (hT : 0 < T) :
    iidPcaMinimaxRisk p k T δ Γ μ κ σ hT =
      Statistics.MinimaxBounds.randomizedMinimaxRisk
        (fun θ : IidPCAParameter p k T δ Γ μ κ ↦ θ.1.law σ)
        (fun θ ↦ terminalLoss hT θ.1) := by rfl

/-- Restricting the adversary to a common coordinate-noise law decreases minimax
risk. Thus a bound proved for the i.i.d. subclass also holds for the general class. -/
theorem iidPcaMinimaxRisk_le (p k T : ℕ) (δ Γ μ κ σ : ℝ) (hT : 0 < T) :
    iidPcaMinimaxRisk p k T δ Γ μ κ σ hT ≤ pcaMinimaxRisk p k T δ Γ μ κ σ hT := by
  rw [iidPcaMinimaxRisk_def, pcaMinimaxRisk_def,
    Statistics.MinimaxBounds.randomizedMinimaxRisk_def,
    Statistics.MinimaxBounds.randomizedMinimaxRisk_def]
  refine iInf_mono fun K ↦ iInf_mono fun _ ↦ iSup_le fun θ ↦ ?_
  simpa only [Statistics.MinimaxBounds.randomizedRisk_def] using
    le_iSup (fun η ↦ Statistics.MinimaxBounds.randomizedRisk
      (fun θ : PCAParameter p k T δ Γ μ κ ↦ θ.law σ) (terminalLoss hT) K η) θ.1

/-- The terminal loss is measurable in the reported subspace. -/
theorem measurable_terminalLoss {p k T : ℕ} {δ Γ μ κ : ℝ} (hT : 0 < T)
    (θ : PCAParameter p k T δ Γ μ κ) : Measurable (terminalLoss hT θ) := by
  unfold terminalLoss
  fun_prop

/-- The paper's loss is exactly the extended distance on the canonical projection
Grassmannian, not a surrogate scalar loss. -/
theorem terminalLoss_eq_edist {p k T : ℕ} {δ Γ μ κ : ℝ} (hT : 0 < T)
    (hδ : 0 < δ) (θ : PCAParameter p k T δ Γ μ κ) (Q : PrincipalSubspace p k) :
    terminalLoss hT θ Q = edist (θ.target hδ hT) Q := by
  simp [terminalLoss, PCAParameter.target, edist_dist, Subtype.dist_eq, dist_eq_norm]

/-- Deterministic measurable estimators form a subclass of the randomized estimator class. -/
theorem pcaMinimaxRisk_le_deterministic (p k T : ℕ) (δ Γ μ κ σ : ℝ) (hT : 0 < T) :
    pcaMinimaxRisk p k T δ Γ μ κ σ hT ≤
      Statistics.MinimaxBounds.minimaxRisk
        (fun θ : PCAParameter p k T δ Γ μ κ ↦ θ.law σ) (terminalLoss hT) :=
  Statistics.MinimaxBounds.randomizedMinimaxRisk_le_minimaxRisk _ _
    (fun θ ↦ measurable_terminalLoss hT θ)

end

end

end Papers.arxiv_1902_03223
