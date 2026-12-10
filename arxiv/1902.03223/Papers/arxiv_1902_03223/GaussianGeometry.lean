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

public import Papers.arxiv_1902_03223.GaussianLowerBound
public import Papers.arxiv_1902_03223.IsotropicSignal

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.Frobenius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Relative entropy of isotropic spiked covariances

The equal determinant and explicit inverse identities below derive the exact
Gaussian relative-entropy coefficient in Appendix C from genuine matrix algebra.
The matrices remain arbitrary orthonormal frames of the source's dimensions.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

/-- Every column-orthonormal frame gives an idempotent matrix projector. -/
theorem frame_projector_mul_self {p k : ℕ} {U : SignalMatrix p k}
    (hU : U.IsOrthonormalCols) : (U * Uᵀ) * (U * Uᵀ) = U * Uᵀ := by
  calc
    (U * Uᵀ) * (U * Uᵀ) = U * (Uᵀ * U) * Uᵀ := by simp [Matrix.mul_assoc]
    _ = U * Uᵀ := by rw [Matrix.isOrthonormalCols_iff.mp hU]; simp

/-- The trace of a genuine frame projector is its number of columns. -/
theorem frame_projector_trace {p k : ℕ} {U : SignalMatrix p k}
    (hU : U.IsOrthonormalCols) : (U * Uᵀ).trace = k := by
  rw [Matrix.trace_mul_comm, Matrix.isOrthonormalCols_iff.mp hU, Matrix.trace_one]
  simp

/-- Sylvester's determinant identity shows that the determinant of a spiked
covariance depends only on its spike and noise sizes, not on its subspace. -/
theorem spiked_covariance_det {p k : ℕ} {U : SignalMatrix p k}
    (hU : U.IsOrthonormalCols) {a δ : ℝ} (ha : a ≠ 0) :
    (a • (1 : Matrix (Fin p) (Fin p) ℝ) + δ • (U * Uᵀ)).det =
      a ^ p * (1 + δ / a) ^ k := by
  have hscale : a * (δ / a) = δ := by field_simp
  have hfactor : a • (1 : Matrix (Fin p) (Fin p) ℝ) + δ • (U * Uᵀ) =
      a • (1 + ((δ / a) • U) * Uᵀ) := by
    simp only [Matrix.smul_mul, smul_add, smul_smul, hscale]
  rw [hfactor, Matrix.det_smul, Matrix.det_one_add_mul_comm, Matrix.mul_smul,
    Matrix.isOrthonormalCols_iff.mp hU]
  have hidentity : (1 : Matrix (Fin k) (Fin k) ℝ) + (δ / a) • 1 =
      (1 + δ / a) • 1 := by module
  rw [hidentity, Matrix.det_smul, Matrix.det_one]
  simp

/-- The inverse of a positive-noise spiked projector covariance. Both possible
eigenvalues have explicit nonzero guards. -/
theorem spiked_covariance_inv {p : ℕ} {P : Matrix (Fin p) (Fin p) ℝ}
    (hP : P * P = P) {a δ : ℝ} (ha : a ≠ 0) (had : a + δ ≠ 0) :
    (a • 1 + δ • P)⁻¹ = a⁻¹ • 1 - (δ / (a * (a + δ))) • P := by
  let b := δ / (a * (a + δ))
  -- Use the local scalar `b` for the projector coefficient in the proposed inverse.
  change (a • 1 + δ • P)⁻¹ = a⁻¹ • 1 - b • P
  have hcoef : a⁻¹ * δ - b * a - b * δ = 0 := by dsimp [b]; field_simp; ring
  apply Matrix.inv_eq_left_inv
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, hP]
  calc
    _ = (a⁻¹ * a) • (1 : Matrix (Fin p) (Fin p) ℝ) +
        (a⁻¹ * δ - b * a - b * δ) • P := by module
    _ = 1 := by rw [inv_mul_cancel₀ ha, hcoef]; simp

open scoped Matrix.Norms.Frobenius in
/-- Squared Frobenius distance of equal-rank frame projectors, expressed through
their actual matrix overlap. -/
theorem frame_projector_frobenius_sq {p k : ℕ} {U V : SignalMatrix p k}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) :
    ‖U * Uᵀ - V * Vᵀ‖ ^ 2 = 2 * (k - ((V * Vᵀ) * (U * Uᵀ)).trace) := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_transpose, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
    frame_projector_mul_self hU, frame_projector_mul_self hV,
    frame_projector_trace hU, frame_projector_trace hV, Matrix.trace_mul_comm (U * Uᵀ)]
  ring

/-- The trace term in the equal-rank spiked Gaussian likelihood ratio. -/
theorem spiked_covariance_trace_inverse_mul {p k : ℕ} {U V : SignalMatrix p k}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) {a δ : ℝ}
    (ha : a ≠ 0) (had : a + δ ≠ 0) :
    ((a • (1 : Matrix (Fin p) (Fin p) ℝ) + δ • (V * Vᵀ))⁻¹ *
      (a • 1 + δ • (U * Uᵀ))).trace =
      p + δ ^ 2 / (a * (a + δ)) * (k - ((V * Vᵀ) * (U * Uᵀ)).trace) := by
  rw [spiked_covariance_inv (frame_projector_mul_self hV) ha had]
  simp only [sub_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, frame_projector_trace hU, frame_projector_trace hV,
    Matrix.trace_one, Fintype.card_fin]
  field_simp
  ring

open scoped Matrix.Norms.Frobenius in
/-- The exact Gaussian relative-entropy coefficient for the genuine isotropic
signal subclass. The distance is the Frobenius norm of actual orthogonal projectors. -/
theorem gaussianStepDivergence_isotropic {p k : ℕ} {U V : SignalMatrix p k}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) {δ σ : ℝ}
    (hδ : 0 ≤ δ) (hσ : 0 < σ) :
    gaussianStepDivergence (Real.sqrt δ • U) (Real.sqrt δ • V) σ =
      δ ^ 2 / (4 * σ ^ 2 * (σ ^ 2 + δ)) * ‖U * Uᵀ - V * Vᵀ‖ ^ 2 := by
  have ha : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  have had : σ ^ 2 + δ ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos hσ) hδ)
  have hUcov : observationCovariance (Real.sqrt δ • U) σ =
      σ ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ) + δ • (U * Uᵀ) := by
    rw [observationCovariance_def, signalCovariance_sqrt_smul U hδ, add_comm]
  have hVcov : observationCovariance (Real.sqrt δ • V) σ =
      σ ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ) + δ • (V * Vᵀ) := by
    rw [observationCovariance_def, signalCovariance_sqrt_smul V hδ, add_comm]
  have hdet : (σ ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ) + δ • (V * Vᵀ)).det =
      (σ ^ 2 • 1 + δ • (U * Uᵀ)).det := by
    rw [spiked_covariance_det hU ha, spiked_covariance_det hV ha]
  have hdet0 : (σ ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ) + δ • (U * Uᵀ)).det ≠ 0 := by
    rw [← hUcov]
    exact (observationCovariance_posDef (Real.sqrt δ • U) hσ).det_pos.ne'
  rw [gaussianStepDivergence_def, hUcov, hVcov, hdet, div_self hdet0, Real.log_one,
    spiked_covariance_trace_inverse_mul hU hV ha had, frame_projector_frobenius_sq hU hV]
  field_simp
  ring

open scoped Matrix.Norms.Frobenius in
/-- Exact relative entropy of the full observed Gaussian paths for isotropic
signals, with every time index represented in the finite sum. -/
theorem klDiv_isotropic_gaussian_paths {p k T : ℕ} {δ Γ μ κ σ : ℝ}
    (U V : Fin T → SignalMatrix p k)
    (hU : ∀ t, (U t).IsOrthonormalCols) (hV : ∀ t, (V t).IsOrthonormalCols)
    (hA : InTemporalUncertainty δ Γ μ (fun t ↦ Real.sqrt δ • U t))
    (hB : InTemporalUncertainty δ Γ μ (fun t ↦ Real.sqrt δ • V t))
    (hδ : 0 ≤ δ) (hσ : 0 < σ) (hκ : 0 < κ) (hκsq : (8 : ℝ) / 3 ≤ κ ^ 2) :
    klDiv ((gaussianPCAParameter (fun t ↦ Real.sqrt δ • U t) hA hκ hκsq).law σ)
      ((gaussianPCAParameter (fun t ↦ Real.sqrt δ • V t) hB hκ hκsq).law σ) =
      ENNReal.ofReal (δ ^ 2 / (4 * σ ^ 2 * (σ ^ 2 + δ)) *
        ∑ t : Fin T, ‖U t * (U t)ᵀ - V t * (V t)ᵀ‖ ^ 2) := by
  rw [klDiv_gaussianPCAParameter_eq_sum _ _ hA hB hσ hκ hκsq]
  simp_rw [gaussianStepDivergence_isotropic (hU _) (hV _) hδ hσ]
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
  intro t _
  positivity

end

end

end Papers.arxiv_1902_03223
