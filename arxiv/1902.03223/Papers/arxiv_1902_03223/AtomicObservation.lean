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

public import Papers.arxiv_1902_03223.AtomicNoise
public import Papers.arxiv_1902_03223.Models
public import Papers.arxiv_1902_03223.TwoPointLowerBound

/-!
# Atomic observations in the spiked covariance model

The three-point coordinate law is instantiated in the paper's actual covariance-square-root
observation model. An event fixing two final coordinates to zero has probability exactly `1/4`.
If two signal paths differ only in the corresponding final two-dimensional block, restricting
to that event constructs a common submeasure of their observation laws.
-/

namespace Papers.arxiv_1902_03223

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The atomic law satisfies every standardized-coordinate requirement of model (1). -/
theorem atomicNoise_standard {κ : ℝ} (hκ : 0 < κ) (hκsq : 2 ≤ κ ^ 2) :
    StandardCoordinateLaw κ atomicNoise where
  positive_bound := hκ
  probability := inferInstance
  integrable_id := integrable_atomicNoise _
  integrable_sq := integrable_atomicNoise _
  centered := atomicNoise_mean
  unit_second_moment := atomicNoise_second_moment
  integrable_exp_sq := integrable_atomicNoise _
  exp_sq_le_two := atomicNoise_exp_square_le_two hκ hκsq

/-- The three-point coordinate measure as a bundled admissible noise law. -/
noncomputable def atomicCoordinateNoise (κ : ℝ) (hκ : 0 < κ) (hκsq : 2 ≤ κ ^ 2) :
    CoordinateNoise κ :=
  ⟨atomicNoise, atomicNoise_standard hκ hκsq⟩

/-- Independent atomic coordinates and independent observation times before applying covariance
square roots. This is the product probability measure of the actual sampling experiment. -/
noncomputable def atomicRawPathLaw (p T : ℕ) : Measure (Fin T → Fin p → ℝ) :=
  Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin p ↦ atomicNoise

instance (p T : ℕ) : IsProbabilityMeasure (atomicRawPathLaw p T) := by
  unfold atomicRawPathLaw
  infer_instance

/-- The deterministic sampling map from standardized coordinates to observations. -/
noncomputable def atomicPathMap {p k T : ℕ} (A : Fin T → SignalMatrix p k) (σ : ℝ) :
    (Fin T → Fin p → ℝ) → ObservationPath p T :=
  fun z t ↦ observationMap (A t) σ (WithLp.toLp 2 (z t))

/-- The covariance-square-root sampling map is measurable. -/
theorem measurable_atomicPathMap {p k T : ℕ} (A : Fin T → SignalMatrix p k) (σ : ℝ) :
    Measurable (atomicPathMap A σ) :=
  Measurable.of_eval fun t ↦ (measurable_observationMap (A t) σ).comp
    ((measurable_coordinates_toEuclidean p).comp (measurable_pi_apply t))

/-- Equality between the model's independent observation laws and the pushforward of the
independent atomic-coordinate experiment. -/
theorem atomic_observationPathLaw_eq_map {p k T : ℕ} {κ : ℝ}
    (hκ : 0 < κ) (hκsq : 2 ≤ κ ^ 2) (A : Fin T → SignalMatrix p k) (σ : ℝ) :
    observationPathLaw A σ (fun _ _ ↦ atomicCoordinateNoise κ hκ hκsq) =
      (atomicRawPathLaw p T).map (atomicPathMap A σ) := by
  have hf (t : Fin T) :
      Measurable (fun z : Fin p → ℝ ↦ observationMap (A t) σ (WithLp.toLp 2 z)) :=
    (measurable_observationMap (A t) σ).comp (measurable_coordinates_toEuclidean p)
  symm
  unfold atomicRawPathLaw atomicPathMap
  rw [observationPathLaw_def]
  rw [Measure.pi_map_pi (fun t ↦ (hf t).aemeasurable)]
  congr 1
  funext t
  rw [singleObservationLaw_def, coordinateNoiseLaw_def]
  rw [Measure.map_map (measurable_observationMap (A t) σ)
    (measurable_coordinates_toEuclidean p)]
  rfl

/-- Two distinct coordinates at a chosen time are zero with probability one quarter. -/
theorem atomicRawPathLaw_pair_zero_mass {p T : ℕ} (t : Fin T)
    (i j : Fin p) (hij : i ≠ j) :
    atomicRawPathLaw p T {z | z t i = 0 ∧ z t j = 0} = (1 / 4 : ℝ≥0∞) := by
  have hs : MeasurableSet {z : Fin p → ℝ | z i = 0 ∧ z j = 0} :=
    (isClosed_eq (continuous_apply i) continuous_const).measurableSet.inter
      (isClosed_eq (continuous_apply j) continuous_const).measurableSet
  -- Unfold the product path law and express the event as a time-evaluation preimage.
  change (Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin p ↦ atomicNoise)
    (Function.eval t ⁻¹' {z : Fin p → ℝ | z i = 0 ∧ z j = 0}) = _
  rw [← Measure.map_apply (measurable_pi_apply t) hs,
    (measurePreserving_eval (fun _ : Fin T ↦ Measure.pi fun _ : Fin p ↦ atomicNoise) t).map_eq]
  exact atomicNoise_pi_pair_zero_mass i j hij

/-- A shared coordinate event gives a common submeasure of two genuine PCA observation laws.
The displayed observation-map identity is later discharged for the explicit terminal rotation. -/
theorem atomic_path_common_submeasure {p k T : ℕ} {κ : ℝ}
    (hκ : 0 < κ) (hκsq : 2 ≤ κ ^ 2)
    (A₀ A₁ : Fin T → SignalMatrix p k) (σ : ℝ) (t : Fin T)
    (i j : Fin p) (hij : i ≠ j)
    (hbefore : ∀ u : Fin T, u ≠ t → A₀ u = A₁ u)
    (hplane : ∀ z : Observation p, z i = 0 → z j = 0 →
      observationMap (A₀ t) σ z = observationMap (A₁ t) σ z) :
    ∃ ν : Measure (ObservationPath p T),
      ν ≤ observationPathLaw A₀ σ (fun _ _ ↦ atomicCoordinateNoise κ hκ hκsq) ∧
      ν ≤ observationPathLaw A₁ σ (fun _ _ ↦ atomicCoordinateNoise κ hκ hκsq) ∧
      ν Set.univ = (1 / 4 : ℝ≥0∞) := by
  have hs : MeasurableSet {z : Fin T → Fin p → ℝ | z t i = 0 ∧ z t j = 0} :=
    (isClosed_eq ((continuous_apply i).comp (continuous_apply t))
      continuous_const).measurableSet.inter
      (isClosed_eq ((continuous_apply j).comp (continuous_apply t))
        continuous_const).measurableSet
  have heq : Set.EqOn (atomicPathMap A₀ σ) (atomicPathMap A₁ σ)
      {z : Fin T → Fin p → ℝ | z t i = 0 ∧ z t j = 0} := by
    intro z hz
    funext u
    by_cases hu : u = t
    · subst u
      obtain ⟨hzi, hzj⟩ := hz
      exact hplane (WithLp.toLp 2 (z t)) hzi hzj
    · simp only [atomicPathMap, hbefore u hu]
  obtain ⟨ν, hν₀, hν₁, hmass⟩ := exists_common_submeasure_of_map_eq_on
    (atomicRawPathLaw p T) (measurable_atomicPathMap A₀ σ)
    (measurable_atomicPathMap A₁ σ) hs heq
  refine ⟨ν, ?_, ?_, ?_⟩
  · simpa only [atomic_observationPathLaw_eq_map hκ hκsq] using hν₀
  · simpa only [atomic_observationPathLaw_eq_map hκ hκsq] using hν₁
  · simpa only [atomicRawPathLaw_pair_zero_mass t i j hij] using hmass

end

end Papers.arxiv_1902_03223
