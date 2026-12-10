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

public import Papers.arxiv_1902_03223.Models
public import PaperLib.Probability.Concentration.HansonWright.Orlicz

import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sub-Gaussian coordinates and the truncation event

The model's exponential-square condition is connected to the canonical Orlicz and MGF APIs.
The complete standardized-coordinate experiment is a finite product measure, and its image is
proved equal to the actual observation law. Lemma 21 is obtained directly from these laws.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- The source's exponential-square definition is the canonical Luxemburg `ψ₂` bound. -/
theorem StandardCoordinateLaw.eOrliczPsiNorm_le {κ : ℝ} {ν : Measure ℝ}
    (hν : StandardCoordinateLaw κ ν) :
    eOrliczPsiNorm 2 (fun x : ℝ ↦ x) ν ≤ ENNReal.ofReal κ := by
  let : IsProbabilityMeasure ν := hν.probability
  apply (eOrliczPsiNorm_two_le_ofReal_iff
    (Y := fun x : ℝ ↦ x) measurable_id.aemeasurable hν.positive_bound).mpr
  simp only [← div_pow]
  rw [← ofReal_integral_eq_lintegral_ofReal hν.integrable_exp_sq
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
  exact (ENNReal.ofReal_le_ofReal hν.exp_sq_le_two).trans_eq (by norm_num)

/-- Genuine Orlicz membership and the numerical norm bound for every admissible coordinate. -/
theorem StandardCoordinateLaw.memOrliczPsi_and_norm_le {κ : ℝ} {ν : Measure ℝ}
    (hν : StandardCoordinateLaw κ ν) :
    MemOrliczPsi 2 (fun x : ℝ ↦ x) ν ∧ psiOrliczNorm 2 (fun x : ℝ ↦ x) ν ≤ κ :=
  (eOrliczPsiNorm_le_ofReal_iff_memOrliczPsi hν.positive_bound.le).mp hν.eOrliczPsiNorm_le

/-- Each model coordinate has a centered sub-Gaussian MGF with an absolute constant times
the square of its stated `ψ₂` scale. -/
theorem StandardCoordinateLaw.hasSubgaussianMGF {κ : ℝ} {ν : Measure ℝ}
    (hν : StandardCoordinateLaw κ ν) :
    HasSubgaussianMGF (fun x : ℝ ↦ x) (2 * Real.toNNReal (κ ^ 2)) ν := by
  let : IsProbabilityMeasure ν := hν.probability
  exact hasSubgaussianMGF_of_eOrliczPsiNorm_le measurable_id.aemeasurable hν.centered
    hν.positive_bound.le hν.eOrliczPsiNorm_le

/-- The exponential-square moment gives its direct two-sided tail bound. -/
theorem StandardCoordinateLaw.abs_tail {κ : ℝ} {ν : Measure ℝ}
    (hν : StandardCoordinateLaw κ ν) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ν.real {x : ℝ | ρ ≤ |x|} ≤ 2 * Real.exp (-((ρ / κ) ^ 2)) := by
  let : IsProbabilityMeasure ν := hν.probability
  have hsub : {x : ℝ | ρ ≤ |x|} ⊆
      {x : ℝ | Real.exp ((ρ / κ) ^ 2) ≤ Real.exp ((x / κ) ^ 2)} := by
    intro x hx
    apply Real.exp_le_exp.mpr
    have hdiv : ρ / κ ≤ |x| / κ := div_le_div_of_nonneg_right hx hν.positive_bound.le
    simpa only [div_pow, sq_abs] using pow_le_pow_left₀
      (div_nonneg hρ hν.positive_bound.le) hdiv 2
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun x : ℝ ↦ (Real.exp_pos ((x / κ) ^ 2)).le)
    hν.integrable_exp_sq (Real.exp ((ρ / κ) ^ 2))
  have hbound : Real.exp ((ρ / κ) ^ 2) * ν.real {x : ℝ | ρ ≤ |x|} ≤ 2 :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
      (hmarkov.trans hν.exp_sq_le_two)
  exact ((le_div_iff₀' (Real.exp_pos _)).mpr hbound).trans_eq
    (by rw [div_eq_mul_inv, ← Real.exp_neg])

/-- The genuine independent standardized-coordinate sampling experiment for the entire stream. -/
def standardizedPathLaw {p T : ℕ} {κ : ℝ}
    (ν : Fin T → Fin p → CoordinateNoise κ) : Measure (Fin T → Fin p → ℝ) :=
  Measure.pi fun t ↦ Measure.pi fun i ↦ (ν t i).law

theorem standardizedPathLaw_def {p T : ℕ} {κ : ℝ}
    (ν : Fin T → Fin p → CoordinateNoise κ) :
    standardizedPathLaw ν = Measure.pi (fun t ↦ Measure.pi fun i ↦ (ν t i).law) := by rfl

instance {p T : ℕ} {κ : ℝ} (ν : Fin T → Fin p → CoordinateNoise κ) :
    IsProbabilityMeasure (standardizedPathLaw ν) := by
  unfold standardizedPathLaw
  infer_instance

/-- Evaluation at a given time and coordinate has the stipulated scalar law. -/
theorem measurePreserving_standardizedPath_eval {p T : ℕ} {κ : ℝ}
    (ν : Fin T → Fin p → CoordinateNoise κ) (t : Fin T) (i : Fin p) :
    MeasurePreserving (fun z : Fin T → Fin p → ℝ ↦ z t i)
      (standardizedPathLaw ν) (ν t i).law := by
  exact (measurePreserving_eval (fun j ↦ (ν t j).law) i).comp
    (measurePreserving_eval (fun u ↦ Measure.pi fun j ↦ (ν u j).law) t)

/-- The covariance-square-root transformation from standardized coordinates to observations. -/
def samplingPathMap {p k T : ℕ} (A : Fin T → SignalMatrix p k) (σ : ℝ) :
    (Fin T → Fin p → ℝ) → ObservationPath p T :=
  fun z t ↦ observationMap (A t) σ (WithLp.toLp 2 (z t))

theorem samplingPathMap_apply {p k T : ℕ} (A : Fin T → SignalMatrix p k) (σ : ℝ)
    (z : Fin T → Fin p → ℝ) (t : Fin T) :
    samplingPathMap A σ z t = observationMap (A t) σ (WithLp.toLp 2 (z t)) := by rfl

theorem measurable_samplingPathMap {p k T : ℕ} (A : Fin T → SignalMatrix p k) (σ : ℝ) :
    Measurable (samplingPathMap A σ) :=
  Measurable.of_eval fun t ↦ (measurable_observationMap (A t) σ).comp
    ((measurable_coordinates_toEuclidean p).comp (measurable_pi_apply t))

/-- The model observation law is the actual pushforward of the standardized sampling experiment. -/
theorem observationPathLaw_eq_sampling_map {p k T : ℕ} {κ : ℝ}
    (A : Fin T → SignalMatrix p k) (σ : ℝ) (ν : Fin T → Fin p → CoordinateNoise κ) :
    observationPathLaw A σ ν = (standardizedPathLaw ν).map (samplingPathMap A σ) := by
  have hf (t : Fin T) :
      Measurable (fun z : Fin p → ℝ ↦ observationMap (A t) σ (WithLp.toLp 2 z)) :=
    (measurable_observationMap (A t) σ).comp (measurable_coordinates_toEuclidean p)
  symm
  unfold standardizedPathLaw samplingPathMap
  rw [observationPathLaw_def, Measure.pi_map_pi (fun t ↦ (hf t).aemeasurable)]
  congr 1
  funext t
  rw [singleObservationLaw_def, coordinateNoiseLaw_def,
    Measure.map_map (measurable_observationMap (A t) σ) (measurable_coordinates_toEuclidean p)]
  rfl

/-- Union bound for the coordinate truncation event under the entire actual product experiment. -/
theorem standardizedPathLaw_truncation_tail {p T : ℕ} {κ : ℝ}
    (ν : Fin T → Fin p → CoordinateNoise κ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (standardizedPathLaw ν).real {z | ∃ t i, ρ ≤ |z t i|} ≤
      (T : ℝ) * p * (2 * Real.exp (-((ρ / κ) ^ 2))) := by
  have htail (t : Fin T) (i : Fin p) :
      (standardizedPathLaw ν).real {z | ρ ≤ |z t i|} ≤
        2 * Real.exp (-((ρ / κ) ^ 2)) := by
    have hmp := measurePreserving_standardizedPath_eval ν t i
    have hs : MeasurableSet {x : ℝ | ρ ≤ |x|} :=
      measurableSet_le measurable_const continuous_abs.measurable
    have heq : (standardizedPathLaw ν).real {z | ρ ≤ |z t i|} =
        (ν t i).law.real {x : ℝ | ρ ≤ |x|} := by
      simp only [measureReal_def]
      rw [← hmp.map_eq, Measure.map_apply hmp.measurable hs]
      rfl
    rw [heq]
    exact (ν t i).standard.abs_tail hρ
  have hevent : {z : Fin T → Fin p → ℝ | ∃ t i, ρ ≤ |z t i|} =
      ⋃ j : Fin T × Fin p, {z | ρ ≤ |z j.fst j.snd|} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Prod.exists]
  rw [hevent]
  calc
    (standardizedPathLaw ν).real (⋃ j : Fin T × Fin p, {z | ρ ≤ |z j.fst j.snd|})
        ≤ ∑ j : Fin T × Fin p, (standardizedPathLaw ν).real {z | ρ ≤ |z j.fst j.snd|} :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Fin T × Fin p, 2 * Real.exp (-((ρ / κ) ^ 2)) :=
      Finset.sum_le_sum fun j _ ↦ htail j.fst j.snd
    _ = _ := by simp [mul_assoc]

/-- The source's coordinate truncation radius. -/
def truncationRadius (κ : ℝ) (p T : ℕ) : ℝ :=
  κ * Real.sqrt (2 * Real.log (2 * (p : ℝ) * (T : ℝ) ^ 2))

theorem truncationRadius_def (κ : ℝ) (p T : ℕ) :
    truncationRadius κ p T = κ * Real.sqrt (2 * Real.log (2 * (p : ℝ) * (T : ℝ) ^ 2)) := by rfl

/-- At the radius used in the paper, the probability that any standardized coordinate reaches
the truncation threshold is at most `1/T`. -/
theorem standardizedPathLaw_truncation_bad_le {p T : ℕ} {κ : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hκ : 0 < κ)
    (ν : Fin T → Fin p → CoordinateNoise κ) :
    (standardizedPathLaw ν).real {z | ∃ t i, truncationRadius κ p T ≤ |z t i|} ≤
      1 / (T : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.succ_le_iff.mpr hp)
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (Nat.succ_le_iff.mpr hT)
  have ha0 : (0 : ℝ) < 2 * p * (T : ℝ) ^ 2 := by positivity
  have ha1 : (1 : ℝ) ≤ 2 * p * (T : ℝ) ^ 2 := by nlinarith
  have hlog : 0 ≤ Real.log (2 * (p : ℝ) * (T : ℝ) ^ 2) := Real.log_nonneg ha1
  have hρ : 0 ≤ truncationRadius κ p T := by rw [truncationRadius_def]; positivity
  have hsq : (truncationRadius κ p T / κ) ^ 2 =
      2 * Real.log (2 * (p : ℝ) * (T : ℝ) ^ 2) := by
    rw [truncationRadius_def, mul_div_cancel_left₀ _ hκ.ne', Real.sq_sqrt (by positivity)]
  have hexp : Real.exp (-((truncationRadius κ p T / κ) ^ 2)) ≤
      (2 * (p : ℝ) * (T : ℝ) ^ 2)⁻¹ := by
    rw [hsq]
    calc
      Real.exp (-(2 * Real.log (2 * (p : ℝ) * (T : ℝ) ^ 2)))
          ≤ Real.exp (-Real.log (2 * (p : ℝ) * (T : ℝ) ^ 2)) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_neg, Real.exp_log ha0]
  calc
    (standardizedPathLaw ν).real {z | ∃ t i, truncationRadius κ p T ≤ |z t i|}
        ≤ (T : ℝ) * p * (2 * Real.exp (-((truncationRadius κ p T / κ) ^ 2))) :=
      standardizedPathLaw_truncation_tail ν hρ
    _ ≤ (T : ℝ) * p * (2 * (2 * (p : ℝ) * (T : ℝ) ^ 2)⁻¹) := by gcongr
    _ = 1 / (T : ℝ) := by field_simp

/-- **Lemma 21.** All standardized coordinates of the actual sampling experiment are bounded
by the source's truncation radius with probability at least `1 - 1/T`. -/
theorem lemmaTwentyOne {p T : ℕ} {κ : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hκ : 0 < κ)
    (ν : Fin T → Fin p → CoordinateNoise κ) :
    1 - 1 / (T : ℝ) ≤
      (standardizedPathLaw ν).real {z | ∀ t i, |z t i| ≤ truncationRadius κ p T} := by
  have hmeas : MeasurableSet {z : Fin T → Fin p → ℝ |
      ∀ t i, |z t i| ≤ truncationRadius κ p T} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun i ↦
      measurableSet_le ?_ measurable_const
    exact (show Continuous (fun z : Fin T → Fin p → ℝ ↦ |z t i|) by fun_prop).measurable
  have hsub : {z : Fin T → Fin p → ℝ |
      ∀ t i, |z t i| ≤ truncationRadius κ p T}ᶜ ⊆
      {z | ∃ t i, truncationRadius κ p T ≤ |z t i|} := by
    intro z hz
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hz
    obtain ⟨t, i, hi⟩ := hz
    exact ⟨t, i, hi.le⟩
  have hbad := (measureReal_mono hsub).trans
    (standardizedPathLaw_truncation_bad_le hp hT hκ ν)
  have hsum := measureReal_add_measureReal_compl (μ := standardizedPathLaw ν) hmeas
  rw [probReal_univ] at hsum
  linarith

end

end

end Papers.arxiv_1902_03223
