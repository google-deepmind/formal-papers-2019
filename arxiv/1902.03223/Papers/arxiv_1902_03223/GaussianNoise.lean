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
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The genuine Gaussian subclass

The standard Gaussian has the exact exponential-square threshold `κ² ≥ 8/3`.
This file proves its membership in the paper's full noise class and identifies
the resulting observation law with the canonical multivariate Gaussian.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

/-- The exact second moment of a standard Gaussian. -/
theorem integral_sq_standardGaussian :
    (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at h
  simpa only [sub_zero, NNReal.coe_one] using h

/-- The positive-domain guard for the standard Gaussian's exponential-square moment. -/
private theorem gaussian_exp_sq_domain {κ : ℝ} (hκsq : (8 : ℝ) / 3 ≤ κ ^ 2) :
    2 * 1 * (κ ^ 2)⁻¹ < 1 := by
  have hpos : 0 < κ ^ 2 := by linarith
  have hlt : (2 : ℝ) / κ ^ 2 < 1 := (div_lt_one hpos).mpr (by linarith)
  simpa [div_eq_mul_inv] using hlt

/-- Explicit integrability of the exponential-square function under a standard Gaussian. -/
theorem integrable_exp_sq_standardGaussian {κ : ℝ} (hκsq : (8 : ℝ) / 3 ≤ κ ^ 2) :
    Integrable (fun x : ℝ ↦ Real.exp ((x / κ) ^ 2)) (gaussianReal 0 1) := by
  have hint :=
    (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff (κ ^ 2)⁻¹ 1).mpr
      (gaussian_exp_sq_domain hκsq)
  simpa [integrableExpSet, div_pow, div_eq_inv_mul, mul_pow, inv_pow] using hint

/-- A standard Gaussian has exponential-square moment at most two at the exact threshold. -/
theorem integral_exp_sq_standardGaussian_le_two {κ : ℝ}
    (hκsq : (8 : ℝ) / 3 ≤ κ ^ 2) :
    (∫ x : ℝ, Real.exp ((x / κ) ^ 2) ∂gaussianReal 0 1) ≤ 2 := by
  have hpos : 0 < κ ^ 2 := by linarith
  have hmgf := TauCeti.Probability.mgf_mul_sq_gaussianReal
    (w := (κ ^ 2)⁻¹) (t := 1) (gaussian_exp_sq_domain hκsq)
  simp only [mgf, one_mul, mul_one, ← div_eq_inv_mul] at hmgf
  simp only [div_pow]
  rw [hmgf]
  have hquot : (2 : ℝ) / κ ^ 2 ≤ 3 / 4 := by
    apply (div_le_iff₀ hpos).mpr
    linarith
  have ha : (1 : ℝ) / 4 ≤ 1 - 2 * (κ ^ 2)⁻¹ := by
    simpa only [div_eq_mul_inv] using (show (1 : ℝ) / 4 ≤ 1 - 2 / κ ^ 2 by linarith)
  have ha0 : 0 < 1 - 2 * (κ ^ 2)⁻¹ := lt_of_lt_of_le (by norm_num) ha
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg ha0.le,
    ← Real.sqrt_eq_rpow]
  have hsqrt : (1 : ℝ) / 2 ≤ Real.sqrt (1 - 2 * (κ ^ 2)⁻¹) := by
    have hs := Real.sq_sqrt ha0.le
    have hn := Real.sqrt_nonneg (1 - 2 * (κ ^ 2)⁻¹)
    nlinarith
  apply (inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr ha0)).mpr
  linarith

/-- The actual standard Gaussian belongs to the full coordinate-noise class. -/
theorem gaussian_standardCoordinateLaw {κ : ℝ} (hκ : 0 < κ)
    (hκsq : (8 : ℝ) / 3 ≤ κ ^ 2) : StandardCoordinateLaw κ (gaussianReal 0 1) where
  positive_bound := hκ
  probability := inferInstance
  integrable_id := (memLp_id_gaussianReal 2).integrable (by norm_num)
  integrable_sq := (memLp_id_gaussianReal 2).integrable_sq
  centered := integral_id_gaussianReal
  unit_second_moment := integral_sq_standardGaussian
  integrable_exp_sq := integrable_exp_sq_standardGaussian hκsq
  exp_sq_le_two := integral_exp_sq_standardGaussian_le_two hκsq

/-- The Gaussian member of the coordinate-noise class, with no new distribution axioms. -/
def gaussianCoordinateNoise {κ : ℝ} (hκ : 0 < κ) (hκsq : (8 : ℝ) / 3 ≤ κ ^ 2) :
    CoordinateNoise κ :=
  ⟨gaussianReal 0 1, gaussian_standardCoordinateLaw hκ hκsq⟩

/-- Independent real Gaussian coordinates are the canonical Euclidean standard Gaussian. -/
theorem coordinateNoiseLaw_gaussian {p : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (hκsq : (8 : ℝ) / 3 ≤ κ ^ 2) :
    coordinateNoiseLaw (fun _ : Fin p ↦ gaussianCoordinateNoise hκ hκsq) =
      stdGaussian (Observation p) := by
  rw [coordinateNoiseLaw_def]
  exact map_pi_eq_stdGaussian (ι := Fin p)

/-- Model (1), instantiated with standard Gaussian coordinates, has precisely the
canonical centered multivariate Gaussian law with covariance `AAᵀ + σ²I`. -/
theorem singleObservationLaw_gaussian {p k : ℕ} {κ : ℝ} (A : SignalMatrix p k) (σ : ℝ)
    (hκ : 0 < κ) (hκsq : (8 : ℝ) / 3 ≤ κ ^ 2) :
    singleObservationLaw A σ (fun _ ↦ gaussianCoordinateNoise hκ hκsq) =
      multivariateGaussian 0 (observationCovariance A σ) := by
  rw [singleObservationLaw_def, coordinateNoiseLaw_gaussian hκ hκsq,
    TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt]
  rw [observationMap_def]

/-- Gaussian signal trajectories embed into the full statistical parameter space.
The temporal assumptions are exactly the paper's original ones. -/
def gaussianPCAParameter {p k T : ℕ} {δ Γ μ κ : ℝ}
    (A : Fin T → SignalMatrix p k) (hA : InTemporalUncertainty δ Γ μ A)
    (hκ : 0 < κ) (hκsq : (8 : ℝ) / 3 ≤ κ ^ 2) : PCAParameter p k T δ Γ μ κ where
  signal := A
  temporal := hA
  noise := fun _ _ ↦ gaussianCoordinateNoise hκ hκsq

theorem gaussianPCAParameter_signal {p k T : ℕ} {δ Γ μ κ : ℝ}
    (A : Fin T → SignalMatrix p k) (hA : InTemporalUncertainty δ Γ μ A)
    (hκ : 0 < κ) (hκsq : (8 : ℝ) / 3 ≤ κ ^ 2) :
    (gaussianPCAParameter A hA hκ hκsq).signal = A := by rfl

/-- The Gaussian hard family satisfies even the stricter common-coordinate-law
i.i.d. assumption, rather than relying on heterogeneous coordinate noise. -/
theorem gaussianPCAParameter_hasCommonCoordinateLaw {p k T : ℕ} {δ Γ μ κ : ℝ}
    (A : Fin T → SignalMatrix p k) (hA : InTemporalUncertainty δ Γ μ A)
    (hκ : 0 < κ) (hκsq : (8 : ℝ) / 3 ≤ κ ^ 2) :
    HasCommonCoordinateLaw (gaussianPCAParameter A hA hκ hκsq) := by
  rw [hasCommonCoordinateLaw_iff]
  exact ⟨gaussianCoordinateNoise hκ hκsq, fun _ _ ↦ rfl⟩

/-- The genuine Gaussian member of the stricter i.i.d. parameter class. -/
def gaussianIidPCAParameter {p k T : ℕ} {δ Γ μ κ : ℝ}
    (A : Fin T → SignalMatrix p k) (hA : InTemporalUncertainty δ Γ μ A)
    (hκ : 0 < κ) (hκsq : (8 : ℝ) / 3 ≤ κ ^ 2) : IidPCAParameter p k T δ Γ μ κ :=
  ⟨gaussianPCAParameter A hA hκ hκsq,
    gaussianPCAParameter_hasCommonCoordinateLaw A hA hκ hκsq⟩

theorem gaussianIidPCAParameter_val {p k T : ℕ} {δ Γ μ κ : ℝ}
    (A : Fin T → SignalMatrix p k) (hA : InTemporalUncertainty δ Γ μ A)
    (hκ : 0 < κ) (hκsq : (8 : ℝ) / 3 ≤ κ ^ 2) :
    (gaussianIidPCAParameter A hA hκ hκsq).1 =
      gaussianPCAParameter A hA hκ hκsq := by rfl

/-- The full-path law of the embedded Gaussian parameter is the finite product of
its time-dependent Gaussian observations. -/
theorem gaussianPCAParameter_law {p k T : ℕ} {δ Γ μ κ : ℝ}
    (A : Fin T → SignalMatrix p k) (hA : InTemporalUncertainty δ Γ μ A)
    (hκ : 0 < κ) (hκsq : (8 : ℝ) / 3 ≤ κ ^ 2) (σ : ℝ) :
    (gaussianPCAParameter A hA hκ hκsq).law σ =
      Measure.pi (fun t ↦ multivariateGaussian 0 (observationCovariance (A t) σ)) := by
  rw [PCAParameter.law_def, observationPathLaw_def]
  congr 1
  funext t
  exact singleObservationLaw_gaussian (A t) σ hκ hκsq

end

end

end Papers.arxiv_1902_03223
