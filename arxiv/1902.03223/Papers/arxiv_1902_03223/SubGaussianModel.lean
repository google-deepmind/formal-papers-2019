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

public import Papers.arxiv_1902_03223.ModelMoments

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-!
# Covariance-adaptive sub-Gaussian bounds for the complete observation model

Independent `ψ₂`-bounded standardized coordinates give a dimension-independent bound on every
linear combination. Linear coloring preserves the bound relative to each direction's genuine
variance, including singular covariance matrices.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

/-- Independent standardized coordinates give the correct squared-Euclidean-scale MGF for
every linear functional; the bound does not acquire a factor of the ambient dimension. -/
theorem hasSubgaussianMGF_coordinateNoise_inner {p : ℕ} {κ : ℝ}
    (ν : Fin p → CoordinateNoise κ) (u : Observation p) :
    HasSubgaussianMGF (fun z : Observation p ↦ ⟪z, u⟫)
      ((2 * Real.toNNReal (κ ^ 2)) * Real.toNNReal (‖u‖ ^ 2)) (coordinateNoiseLaw ν) := by
  have hind : iIndepFun (fun i (z : Observation p) ↦ u i * z i) (coordinateNoiseLaw ν) :=
    (iIndepFun_coordinateNoise_eval ν).comp (fun i x ↦ u i * x) (fun _ ↦ by fun_prop)
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun (s := Finset.univ) hind
    (fun i _ ↦ (hasSubgaussianMGF_coordinateNoise_eval ν i).const_mul (u i))
  have hparam : (∑ i : Fin p, NNReal.mk ((u i) ^ 2) (sq_nonneg _) *
      (2 * Real.toNNReal (κ ^ 2))) =
      (2 * Real.toNNReal (κ ^ 2)) * Real.toNNReal (‖u‖ ^ 2) := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_ofNat]
    rw [Real.coe_toNNReal _ (sq_nonneg κ), Real.coe_toNNReal _ (sq_nonneg ‖u‖)]
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [← hparam]
  exact hsum

/-- The exact variance of a linear functional of the standardized coordinates is its squared
Euclidean norm. -/
theorem integral_coordinateNoise_inner_sq {p : ℕ} {κ : ℝ}
    (ν : Fin p → CoordinateNoise κ) (u : Observation p) :
    (∫ z : Observation p, ⟪z, u⟫ ^ 2 ∂coordinateNoiseLaw ν) = ‖u‖ ^ 2 := by
  rw [integral_inner_sq_eq_quadForm_covMatrix (memLp_coordinateNoiseLaw ν 2)
    (integral_coordinateNoiseLaw ν) u, Measure.map_id', covMatrix_coordinateNoiseLaw]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
    real_inner_self_eq_norm_sq]

/-- Every standardized noise vector is covariance-adaptively sub-Gaussian with an absolute
constant times the coordinate `ψ₂` bound. -/
theorem exists_isSubgaussianCovVec_coordinateNoiseLaw :
    ∃ K : ℝ, 0 < K ∧ ∀ {p : ℕ} {κ : ℝ}, 0 < κ →
      ∀ ν : Fin p → CoordinateNoise κ,
        IsSubgaussianCovVec (fun z : Observation p ↦ z) (coordinateNoiseLaw ν) (K * κ) := by
  obtain ⟨K₀, hK₀, hmgf⟩ := exists_psiOrliczNorm_two_le_of_hasSubgaussianMGF
  refine ⟨K₀ * Real.sqrt 2, mul_pos hK₀ (Real.sqrt_pos.mpr (by norm_num)), ?_⟩
  intro p κ hκ ν
  rw [isSubgaussianCovVec_iff]
  refine ⟨by positivity, memLp_coordinateNoiseLaw ν 2, integral_coordinateNoiseLaw ν, ?_⟩
  intro u
  obtain ⟨hmem, hnorm⟩ := hmgf (hasSubgaussianMGF_coordinateNoise_inner ν u)
  refine ⟨hmem, hnorm.trans_eq ?_⟩
  rw [integral_coordinateNoise_inner_sq]
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ (sq_nonneg κ),
    Real.coe_toNNReal _ (sq_nonneg ‖u‖)]
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * κ ^ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_sq hκ.le, Real.sqrt_sq (norm_nonneg u)]
  ring

/-- Orlicz norms commute with a measurable pushforward, with the original function pulled back. -/
theorem eOrliczPsiNorm_map_comp {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) {F : Ω → Ω'} (hF : Measurable F) {f : Ω' → ℝ} (hf : Measurable f)
    (α : ℝ) : eOrliczPsiNorm α f (μ.map F) = eOrliczPsiNorm α (f ∘ F) μ := by
  calc
    eOrliczPsiNorm α f (μ.map F) = eOrliczPsiNorm α id ((μ.map F).map f) :=
      (hasLaw_map hf.aemeasurable).eOrliczPsiNorm_eq α
    _ = eOrliczPsiNorm α id (μ.map (f ∘ F)) := by rw [Measure.map_map hf hF]
    _ = eOrliczPsiNorm α (f ∘ F) μ :=
      ((hasLaw_map (hf.comp hF).aemeasurable).eOrliczPsiNorm_eq α).symm

/-- Linear maps preserve covariance-relative sub-Gaussianity, including on singular images. -/
theorem isSubgaussianCovVec_map_linear {p : ℕ} {μ : Measure (Observation p)}
    [IsProbabilityMeasure μ] {K : ℝ}
    (hμ : IsSubgaussianCovVec (fun z : Observation p ↦ z) μ K)
    (L : Observation p →L[ℝ] Observation p) :
    IsSubgaussianCovVec (fun z : Observation p ↦ z) (μ.map L) K := by
  rw [isSubgaussianCovVec_iff] at hμ ⊢
  obtain ⟨hK, hLp, hmean, hdirectional⟩ := hμ
  refine ⟨hK, ?_, ?_, ?_⟩
  · exact (memLp_map_measure_iff (by fun_prop) (by fun_prop)).mpr (L.comp_memLp' hLp)
  · rw [integral_map (by fun_prop) (by fun_prop), L.integral_comp_comm
      (hLp.integrable one_le_two), hmean, map_zero]
  · intro u
    have hbase := hdirectional (L.adjoint u)
    have hfun : (fun x : Observation p ↦ ⟪x, u⟫) ∘ L =
        (fun z : Observation p ↦ ⟪z, L.adjoint u⟫) := by
      funext z
      exact (L.adjoint_inner_right z u).symm
    have hnorm : eOrliczPsiNorm 2 (fun x : Observation p ↦ ⟪x, u⟫) (μ.map L) =
        eOrliczPsiNorm 2 (fun z : Observation p ↦ ⟪z, L.adjoint u⟫) μ := by
      rw [eOrliczPsiNorm_map_comp μ L.continuous.measurable (by fun_prop), hfun]
    have hsecond : (∫ x : Observation p, ⟪x, u⟫ ^ 2 ∂μ.map L) =
        ∫ z : Observation p, ⟪z, L.adjoint u⟫ ^ 2 ∂μ := by
      rw [integral_map (by fun_prop) (by fun_prop)]
      simp only [← L.adjoint_inner_right]
    simpa only [memOrliczPsi_iff, psiOrliczNorm_def, hnorm, hsecond] using hbase

/-- All admissible laws in the paper's full covariance-square-root model obey a uniform,
dimension-independent covariance-relative sub-Gaussian bound. -/
theorem exists_isSubgaussianCovVec_singleObservationLaw :
    ∃ K : ℝ, 0 < K ∧ ∀ {p k : ℕ} {κ : ℝ}, 0 < κ →
      ∀ (A : SignalMatrix p k) (σ : ℝ) (ν : Fin p → CoordinateNoise κ),
        IsSubgaussianCovVec (fun x : Observation p ↦ x) (singleObservationLaw A σ ν) (K * κ) := by
  obtain ⟨K, hK, hnoise⟩ := exists_isSubgaussianCovVec_coordinateNoiseLaw
  refine ⟨K, hK, fun {p k κ} hκ A σ ν ↦ ?_⟩
  rw [singleObservationLaw_def, observationMap_def]
  exact isSubgaussianCovVec_map_linear (hnoise hκ ν)
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (observationCovariance A σ)))

/-- Covariance-relative sub-Gaussian bounds pull back along an actual measurable random vector. -/
theorem isSubgaussianCovVec_of_map {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℕ} {X : Ω → Observation p} (hX : Measurable X) {K : ℝ}
    (h : IsSubgaussianCovVec (fun x : Observation p ↦ x) (μ.map X) K) :
    IsSubgaussianCovVec X μ K := by
  rw [isSubgaussianCovVec_iff] at h ⊢
  obtain ⟨hK, hLp, hmean, hdirectional⟩ := h
  refine ⟨hK, ?_, ?_, ?_⟩
  · exact (memLp_map_measure_iff (by fun_prop) hX.aemeasurable).mp hLp
  · rw [integral_map hX.aemeasurable
      (show AEStronglyMeasurable (fun x : Observation p ↦ x) (μ.map X) from
        measurable_id.aestronglyMeasurable)] at hmean
    exact hmean
  · intro u
    have hnorm := eOrliczPsiNorm_map_comp μ hX
      (show Measurable (fun x : Observation p ↦ ⟪x, u⟫) from by fun_prop) 2
    have hsecond : (∫ x : Observation p, ⟪x, u⟫ ^ 2 ∂μ.map X) =
        ∫ ω, ⟪X ω, u⟫ ^ 2 ∂μ := integral_map hX.aemeasurable (by fun_prop)
    simpa only [memOrliczPsi_iff, psiOrliczNorm_def, hnorm, hsecond,
      Function.comp_def] using hdirectional u

/-- Time evaluation under the full sampling law has the prescribed actual observation law. -/
theorem hasLaw_observationPath_eval {p k T : ℕ} {κ : ℝ}
    (A : Fin T → SignalMatrix p k) (σ : ℝ) (ν : Fin T → Fin p → CoordinateNoise κ)
    (t : Fin T) :
    HasLaw (fun x : ObservationPath p T ↦ x t) (singleObservationLaw (A t) σ (ν t))
      (observationPathLaw A σ ν) := by
  rw [observationPathLaw_def]
  exact ⟨(measurable_pi_apply t).aemeasurable,
    (measurePreserving_eval (fun s ↦ singleObservationLaw (A s) σ (ν s)) t).map_eq⟩

/-- Observations are independent across time under the actual product experiment. -/
theorem iIndepFun_observationPath_eval {p k T : ℕ} {κ : ℝ}
    (A : Fin T → SignalMatrix p k) (σ : ℝ) (ν : Fin T → Fin p → CoordinateNoise κ) :
    iIndepFun (fun t (x : ObservationPath p T) ↦ x t) (observationPathLaw A σ ν) := by
  rw [observationPathLaw_def]
  exact iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)

end

end

end Papers.arxiv_1902_03223
