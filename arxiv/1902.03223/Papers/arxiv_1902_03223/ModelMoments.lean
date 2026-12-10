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
public import PaperLib.Probability.Moments.SubgaussianCovariance
public import PaperLib.Probability.Moments.OrliczCondExp
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FunProp

/-!
# Actual moments of the spiked covariance observation law

These results derive independence, moments, and covariance from the standardized coordinate
laws and the genuine covariance-square-root sampling map. No moment condition is assumed of
the transformed observations.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix MatrixOrder Matrix.Norms.L2Operator

/-- Coordinate evaluation under the Euclidean noise law has its stipulated scalar distribution. -/
theorem hasLaw_coordinateNoise_eval {p : ℕ} {κ : ℝ}
    (ν : Fin p → CoordinateNoise κ) (i : Fin p) :
    HasLaw (fun z : Observation p ↦ z i) (ν i).law (coordinateNoiseLaw ν) := by
  have hi : Measurable (fun z : Observation p ↦ z i) :=
    (PiLp.continuous_apply 2 _ i).measurable
  refine ⟨hi.aemeasurable, ?_⟩
  rw [coordinateNoiseLaw_def, Measure.map_map hi (measurable_coordinates_toEuclidean p)]
  exact (measurePreserving_eval (fun j ↦ (ν j).law) i).map_eq

/-- The coordinates remain mutually independent after their canonical Euclidean identification. -/
theorem iIndepFun_coordinateNoise_eval {p : ℕ} {κ : ℝ}
    (ν : Fin p → CoordinateNoise κ) :
    iIndepFun (fun i (z : Observation p) ↦ z i) (coordinateNoiseLaw ν) := by
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (fun i ↦ (hasLaw_coordinateNoise_eval ν i).aemeasurable)).mpr
  simp_rw [(hasLaw_coordinateNoise_eval ν _).map_eq]
  rw [coordinateNoiseLaw_def,
    Measure.map_map (PiLp.continuous_ofLp 2 _).measurable (measurable_coordinates_toEuclidean p)]
  exact Measure.map_id

/-- Every coordinate of the Euclidean noise vector satisfies the scalar sub-Gaussian MGF. -/
theorem hasSubgaussianMGF_coordinateNoise_eval {p : ℕ} {κ : ℝ}
    (ν : Fin p → CoordinateNoise κ) (i : Fin p) :
    HasSubgaussianMGF (fun z : Observation p ↦ z i)
      (2 * Real.toNNReal (κ ^ 2)) (coordinateNoiseLaw ν) := by
  have hlaw := hasLaw_coordinateNoise_eval ν i
  apply (HasSubgaussianMGF.id_map_iff hlaw.aemeasurable).mp
  rw [hlaw.map_eq]
  exact (ν i).standard.hasSubgaussianMGF

/-- Every finite moment of the standardized Euclidean vector exists. -/
theorem memLp_coordinateNoiseLaw {p : ℕ} {κ : ℝ}
    (ν : Fin p → CoordinateNoise κ) (q : ℝ≥0) :
    MemLp (fun z : Observation p ↦ z) q (coordinateNoiseLaw ν) :=
  MemLp.of_eval_piLp fun i ↦ (hasSubgaussianMGF_coordinateNoise_eval ν i).memLp q

theorem integral_coordinateNoise_eval {p : ℕ} {κ : ℝ}
    (ν : Fin p → CoordinateNoise κ) (i : Fin p) :
    (∫ z : Observation p, z i ∂coordinateNoiseLaw ν) = 0 := by
  have h := (hasLaw_coordinateNoise_eval ν i).integral_comp measurable_id.aestronglyMeasurable
  simpa only [Function.comp_def, id_eq, (ν i).standard.centered] using h

/-- The standardized Euclidean vector is exactly centered. -/
theorem integral_coordinateNoiseLaw {p : ℕ} {κ : ℝ} (ν : Fin p → CoordinateNoise κ) :
    (∫ z : Observation p, z ∂coordinateNoiseLaw ν) = 0 := by
  ext i
  rw [eval_integral_piLp
    (fun j ↦ (hasSubgaussianMGF_coordinateNoise_eval ν j).integrable) i,
    integral_coordinateNoise_eval]
  rfl

/-- The second scalar moment remains exactly one under the Euclidean-coordinate law. -/
theorem integral_coordinateNoise_eval_sq {p : ℕ} {κ : ℝ}
    (ν : Fin p → CoordinateNoise κ) (i : Fin p) :
    (∫ z : Observation p, (z i) ^ 2 ∂coordinateNoiseLaw ν) = 1 := by
  have h := (hasLaw_coordinateNoise_eval ν i).integral_comp
    (show AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) (ν i).law from by fun_prop)
  simpa only [Function.comp_def, (ν i).standard.unit_second_moment] using h

/-- The standardized-coordinate covariance matrix is the identity, for every admissible law. -/
theorem covMatrix_coordinateNoiseLaw {p : ℕ} {κ : ℝ} (ν : Fin p → CoordinateNoise κ) :
    TauCeti.covMatrix (coordinateNoiseLaw ν) = 1 := by
  ext i j
  rw [TauCeti.covMatrix_apply]
  by_cases hij : i = j
  · subst j
    rw [covariance_eq_sub ((hasSubgaussianMGF_coordinateNoise_eval ν i).memLp 2)
      ((hasSubgaussianMGF_coordinateNoise_eval ν i).memLp 2)]
    simp only [Pi.mul_apply, Matrix.one_apply_eq]
    -- Unfold the pointwise products of coordinate random variables in the covariance.
    change (∫ z : Observation p, z i * z i ∂coordinateNoiseLaw ν) -
      (∫ z : Observation p, z i ∂coordinateNoiseLaw ν) *
      (∫ z : Observation p, z i ∂coordinateNoiseLaw ν) = 1
    simp only [← pow_two, integral_coordinateNoise_eval_sq, integral_coordinateNoise_eval,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  · rw [(iIndepFun_coordinateNoise_eval ν).indepFun hij |>.covariance_eq_zero
      ((hasSubgaussianMGF_coordinateNoise_eval ν i).memLp 2)
      ((hasSubgaussianMGF_coordinateNoise_eval ν j).memLp 2), Matrix.one_apply_ne hij]

/-- Matrix coloring transforms the actual covariance by `C Σ Cᵀ`. -/
theorem covMatrix_map_matrix {p : ℕ} {μ : Measure (Observation p)} [IsProbabilityMeasure μ]
    (hμ : MemLp (fun z : Observation p ↦ z) 2 μ) (C : Matrix (Fin p) (Fin p) ℝ) :
    TauCeti.covMatrix (μ.map C.toEuclideanLin) = C * TauCeti.covMatrix μ * Cᵀ := by
  have hm : Measurable C.toEuclideanLin :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) C).continuous.measurable
  ext i j
  rw [TauCeti.covMatrix_apply, covariance_map_fun
    (PiLp.continuous_apply 2 _ i).aestronglyMeasurable
    (PiLp.continuous_apply 2 _ j).aestronglyMeasurable hm.aemeasurable]
  -- Evaluate the matrix linear map coordinatewise as finite row sums.
  change cov[fun z : Observation p ↦ ∑ a, C i a * z a,
    fun z : Observation p ↦ ∑ b, C j b * z b; μ] = _
  rw [covariance_fun_sum_fun_sum
    (fun a ↦ (hμ.eval_piLp a).const_mul (C i a))
    (fun b ↦ (hμ.eval_piLp b).const_mul (C j b))]
  simp only [covariance_const_mul_left, covariance_const_mul_right, ← TauCeti.covMatrix_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- The model's observation law has every finite moment, including the fourth moments used by
matrix Bernstein. -/
theorem memLp_singleObservationLaw {p k : ℕ} {κ : ℝ}
    (A : SignalMatrix p k) (σ : ℝ) (ν : Fin p → CoordinateNoise κ) (q : ℝ≥0) :
    MemLp (fun x : Observation p ↦ x) q (singleObservationLaw A σ ν) := by
  rw [singleObservationLaw_def, observationMap_def]
  exact (memLp_map_measure_iff (by fun_prop) (by fun_prop)).mpr
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (observationCovariance A σ))).comp_memLp'
      (memLp_coordinateNoiseLaw ν q))

/-- The observation model is exactly centered. -/
theorem integral_singleObservationLaw {p k : ℕ} {κ : ℝ}
    (A : SignalMatrix p k) (σ : ℝ) (ν : Fin p → CoordinateNoise κ) :
    (∫ x : Observation p, x ∂singleObservationLaw A σ ν) = 0 := by
  rw [singleObservationLaw_def, observationMap_def,
    integral_map (by fun_prop) (by fun_prop)]
  rw [(Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (observationCovariance A σ))).integral_comp_comm
    ((memLp_coordinateNoiseLaw ν 2).integrable one_le_two), integral_coordinateNoiseLaw, map_zero]

/-- The symbol `observationCovariance A σ` is indeed the covariance of the actual law. -/
theorem covMatrix_singleObservationLaw {p k : ℕ} {κ : ℝ}
    (A : SignalMatrix p k) (σ : ℝ) (ν : Fin p → CoordinateNoise κ) :
    TauCeti.covMatrix (singleObservationLaw A σ ν) = observationCovariance A σ := by
  rw [singleObservationLaw_def, observationMap_def]
  -- Identify the observation map with the linear map of the covariance square root.
  change TauCeti.covMatrix ((coordinateNoiseLaw ν).map
    (CFC.sqrt (observationCovariance A σ)).toEuclideanLin) = _
  rw [covMatrix_map_matrix (memLp_coordinateNoiseLaw ν 2), covMatrix_coordinateNoiseLaw,
    Matrix.mul_one]
  exact (observationCovariance_posSemidef A σ).sqrt_mul_transpose_sqrt

end

end

end Papers.arxiv_1902_03223
