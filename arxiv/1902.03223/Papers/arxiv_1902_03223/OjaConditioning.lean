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

public import Papers.arxiv_1902_03223.NoiseInterop
public import Papers.arxiv_1902_03223.CovarianceMoments
public import Mathlib.Probability.ConditionalProbability

import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The actual conditional experiment for Oja's iteration

Conditioning the independent coordinate array on its coordinate box yields the
product of the individually truncated laws. Those laws need not be centered.
All matrix means below are their actual second moments; no symmetry assumption
or substitution of a population covariance is made.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-- Conditioning a finite product on a rectangle gives the product conditional law. -/
theorem cond_pi_rectangle {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, MeasurableSpace (E i)] (μ : ∀ i, Measure (E i))
    [∀ i, IsProbabilityMeasure (μ i)] (s : ∀ i, Set (E i))
    (hs : ∀ i, MeasurableSet (s i)) :
    cond (Measure.pi μ) (Set.univ.pi s) = Measure.pi (fun i ↦ cond (μ i) (s i)) := by
  classical
  symm
  apply Measure.pi_eq
  intro t ht
  simp_rw [cond_apply (MeasurableSet.univ_pi hs), cond_apply (hs _),
    ← Set.pi_inter_distrib, Measure.pi_pi]
  rw [Finset.prod_mul_distrib, ENNReal.prod_inv_distrib]
  exact fun _ _ i _ _ ↦ .inr (measure_ne_top (μ i) _)

/-- The closed coordinate box in a single standardized observation. -/
def coordinateBox (p : ℕ) (ρ : ℝ) : Set (Fin p → ℝ) := {z | ∀ i, |z i| ≤ ρ}

theorem coordinateBox_def (p : ℕ) (ρ : ℝ) :
    coordinateBox p ρ = {z | ∀ i, |z i| ≤ ρ} := by rfl

theorem coordinateBox_eq_pi (p : ℕ) (ρ : ℝ) :
    coordinateBox p ρ = Set.univ.pi (fun _ : Fin p ↦ {x : ℝ | |x| ≤ ρ}) := by
  ext z
  simp [coordinateBox_def]

theorem measurableSet_coordinateBox (p : ℕ) (ρ : ℝ) :
    MeasurableSet (coordinateBox p ρ) := by
  rw [coordinateBox_eq_pi]
  exact MeasurableSet.univ_pi fun _ ↦
    measurableSet_le continuous_abs.measurable measurable_const

/-- The source's simultaneous truncation event for the complete standardized stream. -/
def pathCoordinateBox (p T : ℕ) (ρ : ℝ) : Set (Fin T → Fin p → ℝ) :=
  {z | ∀ t i, |z t i| ≤ ρ}

theorem pathCoordinateBox_def (p T : ℕ) (ρ : ℝ) :
    pathCoordinateBox p T ρ = {z | ∀ t i, |z t i| ≤ ρ} := by rfl

theorem pathCoordinateBox_eq_pi (p T : ℕ) (ρ : ℝ) :
    pathCoordinateBox p T ρ = Set.univ.pi (fun _ : Fin T ↦ coordinateBox p ρ) := by
  ext z
  simp [pathCoordinateBox_def, coordinateBox_def]

theorem measurableSet_pathCoordinateBox (p T : ℕ) (ρ : ℝ) :
    MeasurableSet (pathCoordinateBox p T ρ) := by
  rw [pathCoordinateBox_eq_pi]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_coordinateBox p ρ

/-- The actual standardized experiment conditioned on the complete coordinate box. -/
def conditionalPathLaw {p T : ℕ} {κ : ℝ}
    (ν : Fin T → Fin p → CoordinateNoise κ) (ρ : ℝ) :
    Measure (Fin T → Fin p → ℝ) :=
  cond (standardizedPathLaw ν) (pathCoordinateBox p T ρ)

theorem conditionalPathLaw_def {p T : ℕ} {κ : ℝ}
    (ν : Fin T → Fin p → CoordinateNoise κ) (ρ : ℝ) :
    conditionalPathLaw ν ρ = cond (standardizedPathLaw ν) (pathCoordinateBox p T ρ) := by rfl

/-- The full conditional law has the exact product structure claimed in the source. -/
theorem conditionalPathLaw_eq_pi {p T : ℕ} {κ : ℝ}
    (ν : Fin T → Fin p → CoordinateNoise κ) (ρ : ℝ) :
    conditionalPathLaw ν ρ =
      Measure.pi (fun t ↦ Measure.pi (fun i ↦ cond (ν t i).law {x : ℝ | |x| ≤ ρ})) := by
  rw [conditionalPathLaw_def, standardizedPathLaw_def, pathCoordinateBox_eq_pi,
    cond_pi_rectangle _ _ (fun _ ↦ measurableSet_coordinateBox p ρ)]
  congr 1
  funext t
  rw [coordinateBox_eq_pi, cond_pi_rectangle _ _
    (fun _ ↦ measurableSet_le continuous_abs.measurable measurable_const)]

/-- The conditioning event holds almost surely under the actual conditional law. -/
theorem ae_mem_pathCoordinateBox {p T : ℕ} {κ : ℝ}
    (ν : Fin T → Fin p → CoordinateNoise κ) (ρ : ℝ) :
    ∀ᵐ z ∂conditionalPathLaw ν ρ, z ∈ pathCoordinateBox p T ρ := by
  rw [conditionalPathLaw_def, ae_iff,
    cond_apply (measurableSet_pathCoordinateBox p T ρ)]
  have he : pathCoordinateBox p T ρ ∩ {a | a ∉ pathCoordinateBox p T ρ} = ∅ := by
    ext z
    simp
  rw [he, measure_empty, mul_zero]

/-- The source threshold has positive event mass whenever at least two observations are used. -/
theorem pathCoordinateBox_pos {p T : ℕ} {κ : ℝ}
    (hp : 0 < p) (hT : 2 ≤ T) (hκ : 0 < κ)
    (ν : Fin T → Fin p → CoordinateNoise κ) :
    0 < standardizedPathLaw ν (pathCoordinateBox p T (truncationRadius κ p T)) := by
  have hTr : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hTl : 0 < (T : ℝ) := by linarith
  have hfloor : 0 < 1 - 1 / (T : ℝ) := by
    have : 1 / (T : ℝ) < 1 := (div_lt_one hTl).mpr (by linarith)
    linarith
  have hgood := lemmaTwentyOne hp (by omega) hκ ν
  have hpos : 0 <
      (standardizedPathLaw ν).real (pathCoordinateBox p T (truncationRadius κ p T)) :=
    hfloor.trans_le hgood
  exact ENNReal.toReal_pos_iff.mp hpos |>.1

/-- The model's exponential-square convention gives a sharper finite complement
probability than the `1/T` bound needed in Lemma 21. -/
theorem pathCoordinateBox_compl_le {p T : ℕ} {κ : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hκ : 0 < κ)
    (ν : Fin T → Fin p → CoordinateNoise κ) :
    (standardizedPathLaw ν).real
        (pathCoordinateBox p T (truncationRadius κ p T))ᶜ ≤
      1 / (2 * (p : ℝ) * (T : ℝ) ^ 3) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.succ_le_iff.mpr hp)
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (Nat.succ_le_iff.mpr hT)
  have ha0 : (0 : ℝ) < 2 * p * (T : ℝ) ^ 2 := by positivity
  have ha1 : (1 : ℝ) ≤ 2 * p * (T : ℝ) ^ 2 := by nlinarith
  have hlog := Real.log_nonneg ha1
  have hρ : 0 ≤ truncationRadius κ p T := by rw [truncationRadius_def]; positivity
  have hsq : (truncationRadius κ p T / κ) ^ 2 =
      2 * Real.log (2 * (p : ℝ) * (T : ℝ) ^ 2) := by
    rw [truncationRadius_def, mul_div_cancel_left₀ _ hκ.ne', Real.sq_sqrt (by positivity)]
  have hexp : Real.exp (-((truncationRadius κ p T / κ) ^ 2)) =
      (2 * (p : ℝ) * (T : ℝ) ^ 2)⁻¹ ^ 2 := by
    rw [hsq, show -(2 * Real.log (2 * (p : ℝ) * (T : ℝ) ^ 2)) =
      -Real.log (2 * (p : ℝ) * (T : ℝ) ^ 2) +
        -Real.log (2 * (p : ℝ) * (T : ℝ) ^ 2) by ring,
      Real.exp_add, Real.exp_neg, Real.exp_log ha0, pow_two]
    ring
  have hsub : (pathCoordinateBox p T (truncationRadius κ p T))ᶜ ⊆
      {z | ∃ t i, truncationRadius κ p T ≤ |z t i|} := by
    intro z hz
    simp only [pathCoordinateBox_def, Set.mem_compl_iff, Set.mem_ofPred_eq,
      not_forall, not_le] at hz
    obtain ⟨t, i, hi⟩ := hz
    exact ⟨t, i, hi.le⟩
  calc
    _ ≤ (standardizedPathLaw ν).real
        {z | ∃ t i, truncationRadius κ p T ≤ |z t i|} := measureReal_mono hsub
    _ ≤ (T : ℝ) * p * (2 * Real.exp (-((truncationRadius κ p T / κ) ^ 2))) :=
      standardizedPathLaw_truncation_tail ν hρ
    _ = _ := by rw [hexp]; field_simp

/-- Nonzero whole-box probability forces every scalar truncation event to have positive mass. -/
theorem scalar_box_ne_zero_of_path {p T : ℕ} {κ ρ : ℝ}
    (ν : Fin T → Fin p → CoordinateNoise κ)
    (hbox : standardizedPathLaw ν (pathCoordinateBox p T ρ) ≠ 0)
    (t : Fin T) (i : Fin p) : (ν t i).law {x : ℝ | |x| ≤ ρ} ≠ 0 := by
  have hsub : pathCoordinateBox p T ρ ⊆
      (fun z : Fin T → Fin p → ℝ ↦ z t i) ⁻¹' {x : ℝ | |x| ≤ ρ} := by
    intro z hz
    exact hz t i
  have hle := measure_mono (μ := standardizedPathLaw ν) hsub
  rw [(measurePreserving_standardizedPath_eval ν t i).measure_preimage
    (measurableSet_le continuous_abs.measurable measurable_const).nullMeasurableSet] at hle
  exact ne_zero_of_lt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hbox) hle)

/-- The actual conditional path law is a probability law, with no centering claim. -/
theorem isProbabilityMeasure_conditionalPathLaw {p T : ℕ} {κ ρ : ℝ}
    (ν : Fin T → Fin p → CoordinateNoise κ)
    (hbox : standardizedPathLaw ν (pathCoordinateBox p T ρ) ≠ 0) :
    IsProbabilityMeasure (conditionalPathLaw ν ρ) := by
  rw [conditionalPathLaw_def]
  exact cond_isProbabilityMeasure hbox

/-- Conditioning on the coordinate box preserves independence across time. -/
theorem iIndepFun_conditionalPath_eval {p T : ℕ} {κ ρ : ℝ}
    (ν : Fin T → Fin p → CoordinateNoise κ)
    (hbox : standardizedPathLaw ν (pathCoordinateBox p T ρ) ≠ 0) :
    iIndepFun (fun t (z : Fin T → Fin p → ℝ) ↦ z t) (conditionalPathLaw ν ρ) := by
  have (t : Fin T) (i : Fin p) :
      IsProbabilityMeasure (cond (ν t i).law {x : ℝ | |x| ≤ ρ}) :=
    cond_isProbabilityMeasure (scalar_box_ne_zero_of_path ν hbox t i)
  rw [conditionalPathLaw_eq_pi]
  exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable

/-- The exact conditional marginal at one time is the product of its scalar truncations. -/
theorem measurePreserving_conditionalPath_eval {p T : ℕ} {κ ρ : ℝ}
    (ν : Fin T → Fin p → CoordinateNoise κ)
    (hbox : standardizedPathLaw ν (pathCoordinateBox p T ρ) ≠ 0) (t : Fin T) :
    MeasurePreserving (fun z : Fin T → Fin p → ℝ ↦ z t) (conditionalPathLaw ν ρ)
      (Measure.pi (fun i ↦ cond (ν t i).law {x : ℝ | |x| ≤ ρ})) := by
  have (t : Fin T) (i : Fin p) :
      IsProbabilityMeasure (cond (ν t i).law {x : ℝ | |x| ≤ ρ}) :=
    cond_isProbabilityMeasure (scalar_box_ne_zero_of_path ν hbox t i)
  rw [conditionalPathLaw_eq_pi]
  exact measurePreserving_eval _ t

/-- The matrices used by Oja after conditioning are independent actual outer products. -/
theorem iIndepFun_conditional_observationOuter {p k T : ℕ} {κ ρ : ℝ}
    (A : Fin T → SignalMatrix p k) (σ : ℝ) (ν : Fin T → Fin p → CoordinateNoise κ)
    (hbox : standardizedPathLaw ν (pathCoordinateBox p T ρ) ≠ 0) :
    iIndepFun (fun t z ↦ observationOuter (samplingPathMap A σ z t))
      (conditionalPathLaw ν ρ) := by
  have h := (iIndepFun_conditionalPath_eval ν hbox).comp
    (fun t z ↦ observationOuter (observationMap (A t) σ (WithLp.toLp 2 z)))
    (fun t ↦ (continuous_observationOuter p).measurable.comp
      ((measurable_observationMap (A t) σ).comp (measurable_coordinates_toEuclidean p)))
  simpa only [samplingPathMap_apply, Function.comp_def] using h

/-- The actual conditional second moment; it generally includes nonzero coordinate-mean terms. -/
def conditionalObservationMean {p k T : ℕ} {κ : ℝ}
    (A : Fin T → SignalMatrix p k) (σ : ℝ)
    (ν : Fin T → Fin p → CoordinateNoise κ) (ρ : ℝ) (t : Fin T) :
    Matrix (Fin p) (Fin p) ℝ :=
  ∫ z, observationOuter (samplingPathMap A σ z t) ∂conditionalPathLaw ν ρ

theorem conditionalObservationMean_def {p k T : ℕ} {κ : ℝ}
    (A : Fin T → SignalMatrix p k) (σ : ℝ)
    (ν : Fin T → Fin p → CoordinateNoise κ) (ρ : ℝ) (t : Fin T) :
    conditionalObservationMean A σ ν ρ t =
      ∫ z, observationOuter (samplingPathMap A σ z t) ∂conditionalPathLaw ν ρ := by rfl

/-- A coordinate box bounds the actual Euclidean squared norm by `pρ²`. -/
theorem norm_sq_coordinates_le {p : ℕ} {z : Fin p → ℝ} {ρ : ℝ}
    (hz : ∀ i, |z i| ≤ ρ) : ‖WithLp.toLp 2 z‖ ^ 2 ≤ (p : ℝ) * ρ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    ∑ i : Fin p, ‖(WithLp.toLp 2 z) i‖ ^ 2 ≤ ∑ _ : Fin p, ρ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact pow_le_pow_left₀ (abs_nonneg (z i)) (hz i) 2
    _ = _ := by simp

/-- The observation square root colors the bounded standardized coordinates with
the actual covariance operator norm, without introducing an ambient trace factor. -/
theorem observationOuter_norm_le_on_box {p k : ℕ} (A : SignalMatrix p k) (σ : ℝ)
    {z : Fin p → ℝ} {ρ : ℝ} (hz : ∀ i, |z i| ≤ ρ) :
    ‖observationOuter (observationMap A σ (WithLp.toLp 2 z))‖ ≤
      ‖observationCovariance A σ‖ * (p : ℝ) * ρ ^ 2 := by
  let S := CFC.sqrt (observationCovariance A σ)
  have hS : Matrix.spectralNorm S ^ 2 = ‖observationCovariance A σ‖ := by
    have h := Matrix.spectralNorm_transpose_mul_self Sᵀ
    dsimp only [S] at h ⊢
    rw [Matrix.transpose_transpose, Matrix.spectralNorm_transpose,
      (observationCovariance_posSemidef A σ).sqrt_mul_transpose_sqrt,
      Matrix.spectralNorm_eq_l2OpNorm] at h
    exact h.symm
  have hnorm : ‖observationMap A σ (WithLp.toLp 2 z)‖ ≤
      Matrix.spectralNorm S * ‖WithLp.toLp 2 z‖ := by
    have h := (Matrix.toEuclideanCLM (𝕜 := ℝ) S).le_opNorm (WithLp.toLp 2 z)
    rw [Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.spectralNorm_eq_l2OpNorm] at h
    simpa only [observationMap_def] using h
  rw [norm_observationOuter]
  calc
    _ ≤ (Matrix.spectralNorm S * ‖WithLp.toLp 2 z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = ‖observationCovariance A σ‖ * ‖WithLp.toLp 2 z‖ ^ 2 := by rw [mul_pow, hS]
    _ ≤ ‖observationCovariance A σ‖ * ((p : ℝ) * ρ ^ 2) :=
      mul_le_mul_of_nonneg_left (norm_sq_coordinates_le hz) (norm_nonneg _)
    _ = _ := by ring

/-- Almost-sure boundedness is a theorem of the conditional experiment, not an assumption. -/
theorem ae_conditional_observationOuter_norm_le {p k T : ℕ} {κ ρ : ℝ}
    (A : Fin T → SignalMatrix p k) (σ : ℝ) (ν : Fin T → Fin p → CoordinateNoise κ)
    (t : Fin T) :
    ∀ᵐ z ∂conditionalPathLaw ν ρ,
      ‖observationOuter (samplingPathMap A σ z t)‖ ≤
        ‖observationCovariance (A t) σ‖ * (p : ℝ) * ρ ^ 2 := by
  filter_upwards [ae_mem_pathCoordinateBox ν ρ] with z hz
  rw [samplingPathMap_apply]
  exact observationOuter_norm_le_on_box (A t) σ (hz t)

/-- All conditional observation matrices are Bochner integrable. -/
theorem integrable_conditional_observationOuter {p k T : ℕ} {κ ρ : ℝ}
    (A : Fin T → SignalMatrix p k) (σ : ℝ) (ν : Fin T → Fin p → CoordinateNoise κ)
    (t : Fin T) :
    Integrable (fun z ↦ observationOuter (samplingPathMap A σ z t))
      (conditionalPathLaw ν ρ) := by
  have : IsFiniteMeasure (conditionalPathLaw ν ρ) := by
    rw [conditionalPathLaw_def]
    infer_instance
  exact (integrable_const _).mono'
    ((continuous_observationOuter p).measurable.comp
      ((measurable_pi_apply t).comp (measurable_samplingPathMap A σ))).aestronglyMeasurable
    (ae_conditional_observationOuter_norm_le A σ ν t)

end

end

end Papers.arxiv_1902_03223
