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

public import Papers.arxiv_1902_03223.GaussianNoise
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.InformationTheory.KullbackLeibler.FanoMethod
public import PaperLib.Statistics.HighDimensional.MetricFano

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Gaussian path likelihoods and the Fano reduction

This file computes relative entropy for the actual finite observation paths and
connects genuine finite families in the paper's full model to its minimax risk.
The finite-family theorem is a reduction: its separation and likelihood premises
must be supplied by a concrete admissible packing.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

/-- The Gaussian KL contribution of a single genuine PCA observation. Positive noise
is required at the theorems using this expression, so inverses and log determinants
are never interpreted at singular covariance matrices. -/
def gaussianStepDivergence {p k : ℕ} (A B : SignalMatrix p k) (σ : ℝ) : ℝ :=
  2⁻¹ * (Real.log ((observationCovariance B σ).det / (observationCovariance A σ).det) -
    p + ((observationCovariance B σ)⁻¹ * observationCovariance A σ).trace)

theorem gaussianStepDivergence_def {p k : ℕ} (A B : SignalMatrix p k) (σ : ℝ) :
    gaussianStepDivergence A B σ =
      2⁻¹ * (Real.log ((observationCovariance B σ).det /
        (observationCovariance A σ).det) - p +
        ((observationCovariance B σ)⁻¹ * observationCovariance A σ).trace) := by rfl

/-- The single-observation relative entropy is finite for positive noise. -/
theorem klDiv_singleObservationLaw_gaussian_ne_top {p k : ℕ} {κ σ : ℝ}
    (A B : SignalMatrix p k) (hσ : 0 < σ) (hκ : 0 < κ)
    (hκsq : (8 : ℝ) / 3 ≤ κ ^ 2) :
    klDiv (singleObservationLaw A σ (fun _ ↦ gaussianCoordinateNoise hκ hκsq))
      (singleObservationLaw B σ (fun _ ↦ gaussianCoordinateNoise hκ hκsq)) ≠ ⊤ := by
  rw [singleObservationLaw_gaussian, singleObservationLaw_gaussian]
  exact klDiv_multivariateGaussian_ne_top
    (observationCovariance_posDef A hσ) (observationCovariance_posDef B hσ)

/-- Exact KL divergence for one observation, including the determinant term for
the full, possibly anisotropic signal class. -/
theorem klDiv_singleObservationLaw_gaussian {p k : ℕ} {κ σ : ℝ}
    (A B : SignalMatrix p k) (hσ : 0 < σ) (hκ : 0 < κ)
    (hκsq : (8 : ℝ) / 3 ≤ κ ^ 2) :
    klDiv (singleObservationLaw A σ (fun _ ↦ gaussianCoordinateNoise hκ hκsq))
      (singleObservationLaw B σ (fun _ ↦ gaussianCoordinateNoise hκ hκsq)) =
      ENNReal.ofReal (gaussianStepDivergence A B σ) := by
  rw [singleObservationLaw_gaussian, singleObservationLaw_gaussian]
  simpa [gaussianStepDivergence] using
    klDiv_multivariateGaussian_same_mean (0 : Observation p)
      (observationCovariance_posDef A hσ) (observationCovariance_posDef B hσ)

/-- Independent observations yield an exact finite sum of actual Gaussian KL
contributions. All `T` observed times, including the terminal one, occur in this sum. -/
theorem klDiv_gaussianPCAParameter_eq_sum {p k T : ℕ} {δ Γ μ κ σ : ℝ}
    (A B : Fin T → SignalMatrix p k)
    (hA : InTemporalUncertainty δ Γ μ A) (hB : InTemporalUncertainty δ Γ μ B)
    (hσ : 0 < σ) (hκ : 0 < κ) (hκsq : (8 : ℝ) / 3 ≤ κ ^ 2) :
    klDiv ((gaussianPCAParameter A hA hκ hκsq).law σ)
      ((gaussianPCAParameter B hB hκ hκsq).law σ) =
      ∑ t : Fin T, ENNReal.ofReal (gaussianStepDivergence (A t) (B t) σ) := by
  rw [gaussianPCAParameter_law, gaussianPCAParameter_law, klDiv_pi_fin_eq_sum]
  apply Finset.sum_congr rfl
  intro t _
  simpa [gaussianStepDivergence] using
    klDiv_multivariateGaussian_same_mean (0 : Observation p)
      (observationCovariance_posDef (A t) hσ) (observationCovariance_posDef (B t) hσ)

/-- A real per-time KL budget bounds the full actual observation-path divergence. -/
theorem klDiv_gaussianPCAParameter_le_sum {p k T : ℕ} {δ Γ μ κ σ : ℝ}
    (A B : Fin T → SignalMatrix p k)
    (hA : InTemporalUncertainty δ Γ μ A) (hB : InTemporalUncertainty δ Γ μ B)
    (hσ : 0 < σ) (hκ : 0 < κ) (hκsq : (8 : ℝ) / 3 ≤ κ ^ 2)
    (c : Fin T → ℝ) (hc : ∀ t, 0 ≤ c t)
    (hstep : ∀ t, gaussianStepDivergence (A t) (B t) σ ≤ c t) :
    klDiv ((gaussianPCAParameter A hA hκ hκsq).law σ)
      ((gaussianPCAParameter B hB hκ hκsq).law σ) ≤ ENNReal.ofReal (∑ t, c t) := by
  rw [klDiv_gaussianPCAParameter_eq_sum A B hA hB hσ hκ hκsq,
    ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ hc t)]
  exact Finset.sum_le_sum (fun t _ ↦ ENNReal.ofReal_le_ofReal (hstep t))

/-- Any separated finite family of admissible PCA parameters with bounded actual
relative entropy gives a lower bound for the full randomized minimax risk. -/
theorem pcaMinimaxRisk_ge_of_finite_family {p k T r : ℕ} {δ Γ μ κ σ α β : ℝ}
    (hT : 0 < T) (hδ : 0 < δ) (hr : 2 ≤ r)
    (θ : Fin r → PCAParameter p k T δ Γ μ κ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hsep : ∀ i j, i ≠ j → α ≤
      ‖signalProjection ((θ i).signal (terminalIndex T hT)) -
        signalProjection ((θ j).signal (terminalIndex T hT))‖)
    (Q : Measure (ObservationPath p T)) [IsProbabilityMeasure Q]
    (hkl : ∀ i, klDiv ((θ i).law σ) Q ≤ ENNReal.ofReal β) :
    ENNReal.ofReal ((α / 2) * max (1 - (β + Real.log 2) / Real.log r) 0) ≤
      pcaMinimaxRisk p k T δ Γ μ κ σ hT := by
  rw [pcaMinimaxRisk_def, Statistics.MinimaxBounds.randomizedMinimaxRisk_def]
  refine le_iInf fun K ↦ le_iInf fun hK ↦ ?_
  let : IsMarkovKernel K := hK
  have hsep' : ∀ i j, i ≠ j → ENNReal.ofReal α ≤
      edist ((θ i).target hδ hT) ((θ j).target hδ hT) := by
    intro i j hij
    simpa [edist_dist, Subtype.dist_eq, dist_eq_norm, PCAParameter.target_val] using
      ENNReal.ofReal_le_ofReal (hsep i j hij)
  have hfano := fano_fin_anchor_kernel_max_erisk_ge
    (ν := fun i ↦ (θ i).law σ) (θ := fun i ↦ (θ i).target hδ hT) (ρ := edist)
    hr (fun x y ↦ edist_comm x y) (fun x y z ↦ edist_triangle x y z)
    (fun _ ↦ by fun_prop) hα hβ hsep' Q hkl K
  apply hfano.trans
  refine iSup_le fun i ↦ ?_
  have hmeas : Measurable fun y : PrincipalSubspace p k ↦
      edist ((θ i).target hδ hT) y := by fun_prop
  rw [← Measure.lintegral_bind K.aemeasurable hmeas.aemeasurable]
  -- Identify binding the observation law through `K` with the composed measure.
  change (∫⁻ y, edist ((θ i).target hδ hT) y ∂(K ∘ₘ (θ i).law σ)) ≤ _
  simp_rw [← terminalLoss_eq_edist hT hδ (θ i)]
  simpa only [Statistics.MinimaxBounds.randomizedRisk_def] using
    le_iSup (fun η ↦ Statistics.MinimaxBounds.randomizedRisk
      (fun θ : PCAParameter p k T δ Γ μ κ ↦ θ.law σ) (terminalLoss hT) K η) (θ i)

/-- The same finite-family Fano bound already holds for the stricter i.i.d. model.
This is the version used by hard instances with a common scalar noise law. -/
theorem iidPcaMinimaxRisk_ge_of_finite_family {p k T r : ℕ} {δ Γ μ κ σ α β : ℝ}
    (hT : 0 < T) (hδ : 0 < δ) (hr : 2 ≤ r)
    (θ : Fin r → IidPCAParameter p k T δ Γ μ κ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hsep : ∀ i j, i ≠ j → α ≤
      ‖signalProjection ((θ i).val.signal (terminalIndex T hT)) -
        signalProjection ((θ j).val.signal (terminalIndex T hT))‖)
    (Q : Measure (ObservationPath p T)) [IsProbabilityMeasure Q]
    (hkl : ∀ i, klDiv ((θ i).val.law σ) Q ≤ ENNReal.ofReal β) :
    ENNReal.ofReal ((α / 2) * max (1 - (β + Real.log 2) / Real.log r) 0) ≤
      iidPcaMinimaxRisk p k T δ Γ μ κ σ hT := by
  rw [iidPcaMinimaxRisk_def, Statistics.MinimaxBounds.randomizedMinimaxRisk_def]
  refine le_iInf fun K ↦ le_iInf fun hK ↦ ?_
  let : IsMarkovKernel K := hK
  have hsep' : ∀ i j, i ≠ j → ENNReal.ofReal α ≤
      edist ((θ i).val.target hδ hT) ((θ j).val.target hδ hT) := by
    intro i j hij
    simpa [edist_dist, Subtype.dist_eq, dist_eq_norm, PCAParameter.target_val] using
      ENNReal.ofReal_le_ofReal (hsep i j hij)
  have hfano := fano_fin_anchor_kernel_max_erisk_ge
    (ν := fun i ↦ (θ i).val.law σ) (θ := fun i ↦ (θ i).val.target hδ hT) (ρ := edist)
    hr (fun x y ↦ edist_comm x y) (fun x y z ↦ edist_triangle x y z)
    (fun _ ↦ by fun_prop) hα hβ hsep' Q hkl K
  apply hfano.trans
  refine iSup_le fun i ↦ ?_
  have hmeas : Measurable fun y : PrincipalSubspace p k ↦
      edist ((θ i).val.target hδ hT) y := by fun_prop
  rw [← Measure.lintegral_bind K.aemeasurable hmeas.aemeasurable]
  -- Identify binding the observation law through `K` with the composed measure.
  change (∫⁻ y, edist ((θ i).val.target hδ hT) y ∂(K ∘ₘ (θ i).val.law σ)) ≤ _
  simp_rw [← terminalLoss_eq_edist hT hδ (θ i).val]
  simpa only [Statistics.MinimaxBounds.randomizedRisk_def] using
    le_iSup (fun η ↦ Statistics.MinimaxBounds.randomizedRisk
      (fun θ : IidPCAParameter p k T δ Γ μ κ ↦ θ.val.law σ)
      (fun θ ↦ terminalLoss hT θ.val) K η) (θ i)

/-- A four-point-or-larger packing and a quarter-log KL budget leave a fixed
positive Fano factor. -/
theorem fano_factor_ge_quarter {r : ℕ} {β : ℝ} (hr : 4 ≤ r)
    (hβ : β ≤ Real.log r / 4) :
    (1 : ℝ) / 4 ≤ max (1 - (β + Real.log 2) / Real.log r) 0 := by
  have hrreal : (4 : ℝ) ≤ r := by exact_mod_cast hr
  have hlog : 0 < Real.log r := Real.log_pos (by linarith)
  have hlogtwo : 2 * Real.log 2 ≤ Real.log r := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hrreal
    have hfour : Real.log 4 = 2 * Real.log 2 := by
      calc
        Real.log 4 = Real.log ((2 : ℝ) ^ 2) := by norm_num
        _ = 2 * Real.log 2 := Real.log_pow (2 : ℝ) 2
    rwa [hfour] at h
  have hquot : (β + Real.log 2) / Real.log r ≤ (3 : ℝ) / 4 :=
    (div_le_iff₀ hlog).mpr (by linarith)
  exact le_trans (by linarith : (1 : ℝ) / 4 ≤
    1 - (β + Real.log 2) / Real.log r) (le_max_left _ _)

/-- Exponential packing cardinality gives its actual logarithmic information budget. -/
theorem exponential_packing_log_lower {m N : ℕ} (hN : 2 ^ m ≤ N) :
    (m : ℝ) * Real.log 2 ≤ Real.log N := by
  have hNreal : (2 : ℝ) ^ m ≤ N := by exact_mod_cast hN
  calc
    (m : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ m) := (Real.log_pow 2 m).symm
    _ ≤ Real.log N := Real.log_le_log (by positivity) hNreal

/-- At least two varying ambient directions give at least four actual hypotheses. -/
theorem exponential_packing_four_le {m N : ℕ} (hm : 2 ≤ m) (hN : 2 ^ m ≤ N) :
    4 ≤ N := by
  calc
    4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    _ ≤ N := hN

/-- The conservative normalized Gaussian budget is sufficient for the genuine
packing cardinality, whenever the varying dimension is at least half the ambient one. -/
theorem normalized_information_le_log_packing {p m N : ℕ} {q : ℝ}
    (hN : 2 ^ m ≤ N) (hpm : p ≤ 2 * m) (hq : 0 ≤ q)
    (hbudget : (36 / Real.log (3 / 2)) * q ≤ 1 / 10) :
    ((p : ℝ) / 2) * q ≤ Real.log N / 4 := by
  have hL : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hLup : Real.log (3 / 2) ≤ (1 : ℝ) / 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    linarith
  have hfac : 1 ≤ 36 / Real.log (3 / 2) := (one_le_div hL).mpr (by linarith)
  have hqsmall : q ≤ 1 / 8 := by
    have hmul := le_mul_of_one_le_left hq hfac
    linarith
  have hlogtwo : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hpmreal : (p : ℝ) ≤ 2 * m := by exact_mod_cast hpm
  have hlogN := exponential_packing_log_lower hN
  calc
    ((p : ℝ) / 2) * q ≤ (m : ℝ) * q :=
      mul_le_mul_of_nonneg_right (by linarith) hq
    _ ≤ (m : ℝ) * (1 / 8) :=
      mul_le_mul_of_nonneg_left hqsmall (Nat.cast_nonneg m)
    _ ≤ (m : ℝ) * Real.log 2 / 4 := by
      have hmul := mul_le_mul_of_nonneg_left hlogtwo (Nat.cast_nonneg m)
      linarith
    _ ≤ Real.log N / 4 := by linarith

/-- Convenient positive-constant form of the genuine i.i.d. minimax Fano bound. -/
theorem iidPcaMinimaxRisk_ge_separation_div_eight {p k T r : ℕ}
    {δ Γ μ κ σ α β : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hr : 4 ≤ r)
    (θ : Fin r → IidPCAParameter p k T δ Γ μ κ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hbudget : β ≤ Real.log r / 4)
    (hsep : ∀ i j, i ≠ j → α ≤
      ‖signalProjection ((θ i).val.signal (terminalIndex T hT)) -
        signalProjection ((θ j).val.signal (terminalIndex T hT))‖)
    (Q : Measure (ObservationPath p T)) [IsProbabilityMeasure Q]
    (hkl : ∀ i, klDiv ((θ i).val.law σ) Q ≤ ENNReal.ofReal β) :
    ENNReal.ofReal (α / 8) ≤ iidPcaMinimaxRisk p k T δ Γ μ κ σ hT := by
  have hfactor := fano_factor_ge_quarter hr hbudget
  apply le_trans (ENNReal.ofReal_le_ofReal ?_)
    (iidPcaMinimaxRisk_ge_of_finite_family hT hδ (by omega) θ hα hβ hsep Q hkl)
  nlinarith

end

end

end Papers.arxiv_1902_03223
