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

public import Papers.arxiv_1902_03223.OjaConditioning
public import Papers.arxiv_1902_03223.SubGaussianModel

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The finite covariance bias caused by truncation

A coordinate truncation can change both means and second moments. We retain
that change explicitly. A general conditional-expectation inequality bounds
it by an unconditional second moment and the discarded probability, and the
PCA application uses the genuine fourth moment of the colored observation.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix Matrix.Norms.L2Operator

/-- Cauchy--Schwarz on a restricted measure, for the actual Bochner set integral. -/
theorem norm_setIntegral_le_sqrt_second_mul_sqrt_measure
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {F : Ω → E} (hF : MemLp F 2 μ) (s : Set Ω) :
    ‖∫ ω in s, F ω ∂μ‖ ≤
      Real.sqrt (∫ ω, ‖F ω‖ ^ 2 ∂μ) * Real.sqrt (μ.real s) := by
  have hmul := integral_mul_norm_le_Lp_mul_Lq (μ := μ.restrict s)
    (f := fun ω ↦ ‖F ω‖) (g := fun _ ↦ (1 : ℝ))
    (show Real.HolderConjugate 2 2 by norm_num [Real.holderConjugate_iff])
    (by simpa using hF.norm.restrict s) (by simpa using memLp_const (1 : ℝ))
  have hsch : (∫ ω in s, ‖F ω‖ ∂μ) ≤
      Real.sqrt (∫ ω in s, ‖F ω‖ ^ 2 ∂μ) * Real.sqrt (μ.real s) := by
    simpa only [norm_norm, norm_one, mul_one, Real.rpow_two, one_pow,
      integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ,
      ← Real.sqrt_eq_rpow] using hmul
  have hsecond : (∫ ω in s, ‖F ω‖ ^ 2 ∂μ) ≤ ∫ ω, ‖F ω‖ ^ 2 ∂μ :=
    integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hF.norm.integrable_sq
  exact (norm_integral_le_integral_norm _).trans (hsch.trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsecond) (Real.sqrt_nonneg _)))

/-- Conditional integration is the normalized Bochner integral over the event. -/
theorem integral_cond_eq_inv_smul {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure Ω) (s : Set Ω) (F : Ω → E) :
    (∫ ω, F ω ∂cond μ s) = (μ.real s)⁻¹ • ∫ ω in s, F ω ∂μ := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, measureReal_def]

/-- A general finite conditioning-bias bound. No conditional mean-zero premise is used. -/
theorem norm_integral_cond_sub_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Ω → E} (hF : MemLp F 2 μ)
    {s : Set Ω} (hs : MeasurableSet s) (hq : (1 : ℝ) / 2 ≤ μ.real s)
    {d M : ℝ} (hd : μ.real sᶜ ≤ d) (hM : (∫ ω, ‖F ω‖ ^ 2 ∂μ) ≤ M) :
    ‖(∫ ω, F ω ∂cond μ s) - ∫ ω, F ω ∂μ‖ ≤
      2 * (Real.sqrt M * Real.sqrt d + d * ‖∫ ω, F ω ∂μ‖) := by
  have hq0 : 0 < μ.real s := by linarith
  have hr0 : 0 ≤ μ.real sᶜ := measureReal_nonneg
  have hd0 : 0 ≤ d := hr0.trans hd
  have hmass := measureReal_add_measureReal_compl (μ := μ) hs
  rw [probReal_univ] at hmass
  have hsum := integral_add_compl hs (hF.integrable one_le_two)
  have hset : (∫ ω in s, F ω ∂μ) =
      (∫ ω, F ω ∂μ) - ∫ ω in sᶜ, F ω ∂μ := eq_sub_iff_add_eq.mpr hsum
  have hcoeff : (μ.real s)⁻¹ * μ.real sᶜ = (μ.real s)⁻¹ - 1 := by
    field_simp
    linarith
  have heq : (∫ ω, F ω ∂cond μ s) - ∫ ω, F ω ∂μ =
      (μ.real s)⁻¹ • ((μ.real sᶜ) • (∫ ω, F ω ∂μ) - ∫ ω in sᶜ, F ω ∂μ) := by
    rw [integral_cond_eq_inv_smul, hset, smul_sub, smul_sub, smul_smul, hcoeff,
      sub_smul, one_smul]
    abel
  have htail := (norm_setIntegral_le_sqrt_second_mul_sqrt_measure hF sᶜ).trans
    (mul_le_mul (Real.sqrt_le_sqrt hM) (Real.sqrt_le_sqrt hd)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hqi : (μ.real s)⁻¹ ≤ 2 := by
    apply (inv_le_iff_one_le_mul₀ hq0).mpr
    linarith
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq0)]
  calc
    _ ≤ (μ.real s)⁻¹ *
        (‖(μ.real sᶜ) • (∫ ω, F ω ∂μ)‖ + ‖∫ ω in sᶜ, F ω ∂μ‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hq0.le)
    _ = (μ.real s)⁻¹ *
        (μ.real sᶜ * ‖∫ ω, F ω ∂μ‖ + ‖∫ ω in sᶜ, F ω ∂μ‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0]
    _ ≤ 2 * (d * ‖∫ ω, F ω ∂μ‖ + Real.sqrt M * Real.sqrt d) :=
      mul_le_mul hqi
        (add_le_add (mul_le_mul_of_nonneg_right hd (norm_nonneg _)) htail)
        (by positivity) (by norm_num)
    _ = _ := by ring

/-- A truncated centered coordinate has the negative discarded first moment,
divided by the retained mass. The expression is retained, not set to zero. -/
theorem conditionalCoordinateMean_eq_tail {κ ρ : ℝ} {ν : Measure ℝ}
    (hν : StandardCoordinateLaw κ ν) :
    (∫ x : ℝ, x ∂cond ν {x : ℝ | |x| ≤ ρ}) =
      -(ν.real {x : ℝ | |x| ≤ ρ})⁻¹ * ∫ x : ℝ in {x : ℝ | ρ < |x|}, x ∂ν := by
  have hs : MeasurableSet {x : ℝ | |x| ≤ ρ} :=
    measurableSet_le continuous_abs.measurable measurable_const
  have hsum := integral_add_compl hs hν.integrable_id
  rw [hν.centered] at hsum
  have hcomp : {x : ℝ | |x| ≤ ρ}ᶜ = {x : ℝ | ρ < |x|} := by ext x; simp
  rw [hcomp] at hsum
  have hset : (∫ x : ℝ in {x : ℝ | |x| ≤ ρ}, x ∂ν) =
      -(∫ x : ℝ in {x : ℝ | ρ < |x|}, x ∂ν) := eq_neg_of_add_eq_zero_left hsum
  rw [integral_cond_eq_inv_smul, hset, smul_eq_mul]
  ring

/-- Sampling at one actual time has its stipulated model law. -/
theorem measurePreserving_samplingPath_eval {p k T : ℕ} {κ : ℝ}
    (A : Fin T → SignalMatrix p k) (σ : ℝ) (ν : Fin T → Fin p → CoordinateNoise κ)
    (t : Fin T) :
    MeasurePreserving (fun z ↦ samplingPathMap A σ z t) (standardizedPathLaw ν)
      (singleObservationLaw (A t) σ (ν t)) := by
  have hpath : MeasurePreserving (samplingPathMap A σ) (standardizedPathLaw ν)
      (observationPathLaw A σ ν) :=
    ⟨measurable_samplingPathMap A σ, (observationPathLaw_eq_sampling_map A σ ν).symm⟩
  have ht : MeasurePreserving (fun x : ObservationPath p T ↦ x t)
      (observationPathLaw A σ ν) (singleObservationLaw (A t) σ (ν t)) :=
    ⟨measurable_pi_apply t, (hasLaw_observationPath_eval A σ ν t).map_eq⟩
  exact ht.comp hpath

/-- The conditional experiment keeps at least half its mass at the source radius. -/
theorem pathCoordinateBox_real_ge_half {p T : ℕ} {κ : ℝ}
    (hp : 0 < p) (hT : 2 ≤ T) (hκ : 0 < κ)
    (ν : Fin T → Fin p → CoordinateNoise κ) :
    (1 : ℝ) / 2 ≤
      (standardizedPathLaw ν).real (pathCoordinateBox p T (truncationRadius κ p T)) := by
  have hTr : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hi : 1 / (T : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hTr
  apply (by linarith : (1 : ℝ) / 2 ≤ 1 - 1 / (T : ℝ)).trans
  simpa only [pathCoordinateBox_def] using lemmaTwentyOne hp (by omega) hκ ν

/-- The outer product of a sub-Gaussian vector has a genuine finite second norm moment. -/
theorem memLp_two_observationOuter {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℕ} {X : Ω → Observation p} {K : ℝ}
    (hX : IsSubgaussianCovVec X μ K) :
    MemLp (fun ω ↦ observationOuter (X ω)) 2 μ := by
  have hproperties := hX
  obtain ⟨_, hLp, _, _⟩ := hproperties
  have hm := (continuous_observationOuter p).comp_aestronglyMeasurable
    hLp.aestronglyMeasurable
  have hsq_m : AEStronglyMeasurable (fun ω ↦ ‖X ω‖ ^ 2) μ :=
    (continuous_pow 2).comp_aestronglyMeasurable hLp.aestronglyMeasurable.norm
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  simpa only [norm_observationOuter] using
    (hX.memOrliczPsi_one_norm_sq.memLp zero_lt_one hsq_m 2).integrable_sq

/-- An explicit finite bound for the covariance change caused by the actual coordinate box. -/
def ojaTruncationBias (K a R : ℝ) (p T : ℕ) : ℝ :=
  2 * (Real.sqrt (2 * K ^ 4 * R ^ 2) * Real.sqrt (1 / (2 * (p : ℝ) * (T : ℝ) ^ 3)) +
    (1 / (2 * (p : ℝ) * (T : ℝ) ^ 3)) * a)

theorem ojaTruncationBias_def (K a R : ℝ) (p T : ℕ) :
    ojaTruncationBias K a R p T =
      2 * (Real.sqrt (2 * K ^ 4 * R ^ 2) *
        Real.sqrt (1 / (2 * (p : ℝ) * (T : ℝ) ^ 3)) +
        (1 / (2 * (p : ℝ) * (T : ℝ) ^ 3)) * a) := by rfl

theorem ojaTruncationBias_nonneg {K a R : ℝ} (ha : 0 ≤ a) (p T : ℕ) :
    0 ≤ ojaTruncationBias K a R p T := by rw [ojaTruncationBias_def]; positivity

/-- The retained bias bound is monotone in the covariance norm and trace envelopes. -/
theorem ojaTruncationBias_mono {K a a' R R' : ℝ} (ha : a ≤ a')
    (hR0 : 0 ≤ R) (hR : R ≤ R') (p T : ℕ) :
    ojaTruncationBias K a R p T ≤ ojaTruncationBias K a' R' p T := by
  rw [ojaTruncationBias_def, ojaTruncationBias_def]
  gcongr

/-- Covariance bias under the actual experiment, including all conditional coordinate means.
The covariance-relative sub-Gaussian premise is supplied uniformly by `SubGaussianModel`. -/
theorem conditionalObservationMean_sub_le {p k T : ℕ} {κ K : ℝ}
    (hp : 0 < p) (hT : 2 ≤ T) (hκ : 0 < κ)
    (A : Fin T → SignalMatrix p k) (σ : ℝ) (ν : Fin T → Fin p → CoordinateNoise κ)
    (t : Fin T)
    (hX : IsSubgaussianCovVec (fun x : Observation p ↦ x)
      (singleObservationLaw (A t) σ (ν t)) K) :
    ‖conditionalObservationMean A σ ν (truncationRadius κ p T) t -
        observationCovariance (A t) σ‖ ≤
      ojaTruncationBias K ‖observationCovariance (A t) σ‖
        (observationCovariance (A t) σ).trace p T := by
  let X := fun z ↦ samplingPathMap A σ z t
  have hmp := measurePreserving_samplingPath_eval A σ ν t
  have hY : IsSubgaussianCovVec X (standardizedPathLaw ν) K := by
    apply isSubgaussianCovVec_of_map hmp.measurable
    rw [hmp.map_eq]
    exact hX
  have hproperties := hY
  obtain ⟨_, hYLp, hYmean, _⟩ := hproperties
  have hcov : TauCeti.covMatrix ((standardizedPathLaw ν).map X) =
      observationCovariance (A t) σ := by
    rw [hmp.map_eq, covMatrix_singleObservationLaw]
  have hmean : (∫ z, observationOuter (X z) ∂standardizedPathLaw ν) =
      observationCovariance (A t) σ := by
    rw [integral_observationOuter hYLp hYmean, hcov]
  have hfour : (∫ z, ‖observationOuter (X z)‖ ^ 2 ∂standardizedPathLaw ν) ≤
      2 * K ^ 4 * (observationCovariance (A t) σ).trace ^ 2 := by
    have h := hY.integral_norm_pow_four_le
    rw [hcov] at h
    simpa only [norm_observationOuter, ← pow_mul, Nat.reduceMul] using h
  have h := norm_integral_cond_sub_le (memLp_two_observationOuter hY)
    (measurableSet_pathCoordinateBox p T (truncationRadius κ p T))
    (pathCoordinateBox_real_ge_half hp hT hκ ν)
    (pathCoordinateBox_compl_le hp (by omega) hκ ν) hfour
  simpa only [conditionalObservationMean_def, conditionalPathLaw_def,
    ojaTruncationBias_def, hmean] using h

end

end

end Papers.arxiv_1902_03223
