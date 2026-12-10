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

public import Papers.arxiv_1902_03223.GaussianGeometry

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lemma 10: general shared-spectrum spiked Gaussian relative entropy

The common positive diagonal spectrum is arbitrary. The exact inverse and
determinant identities are derived here, so anisotropic spikes are included.
The positive noise guard makes every inverse, determinant ratio, and logarithm
in the actual multivariate Gaussian likelihood formula nondegenerate.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

/-- A shared-spectrum spiked covariance with noise variance `a`. -/
def diagonalSpikedCovariance {p k : ℕ} (a : ℝ) (U : SignalMatrix p k)
    (d : Fin k → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  a • 1 + U * Matrix.diagonal d * Uᵀ

theorem diagonalSpikedCovariance_def {p k : ℕ} (a : ℝ) (U : SignalMatrix p k)
    (d : Fin k → ℝ) :
    diagonalSpikedCovariance a U d = a • 1 + U * Matrix.diagonal d * Uᵀ := by rfl

/-- Positive noise makes the full covariance positive definite, even for zero spikes. -/
theorem diagonalSpikedCovariance_posDef {p k : ℕ} (U : SignalMatrix p k)
    {a : ℝ} (ha : 0 < a) {d : Fin k → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (diagonalSpikedCovariance a U d).PosDef := by
  apply (Matrix.PosDef.one.smul ha).add_posSemidef
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosSemidef.diagonal hd).mul_mul_conjTranspose_same U

/-- The determinant depends only on the common spectrum and noise variance. -/
theorem diagonalSpikedCovariance_det {p k : ℕ} {U : SignalMatrix p k}
    (hU : U.IsOrthonormalCols) {a : ℝ} (ha : a ≠ 0) (d : Fin k → ℝ) :
    (diagonalSpikedCovariance a U d).det =
      a ^ p * (1 + a⁻¹ • Matrix.diagonal d).det := by
  rw [diagonalSpikedCovariance_def]
  have hfactor : a • (1 : Matrix (Fin p) (Fin p) ℝ) + U * Matrix.diagonal d * Uᵀ =
      a • (1 + (((a⁻¹ • U) * Matrix.diagonal d) * Uᵀ)) := by
    simp only [Matrix.smul_mul, smul_add, smul_smul, mul_inv_cancel₀ ha, one_smul]
  have hgram : Uᵀ * ((a⁻¹ • U) * Matrix.diagonal d) = a⁻¹ • Matrix.diagonal d := by
    rw [← Matrix.mul_assoc, Matrix.mul_smul, Matrix.isOrthonormalCols_iff.mp hU]
    simp
  rw [hfactor, Matrix.det_smul, Matrix.det_one_add_mul_comm, hgram, Fintype.card_fin]

/-- The exact Woodbury inverse used in the source proof, with arbitrary diagonal spikes. -/
theorem diagonalSpikedCovariance_inv {p k : ℕ} {U : SignalMatrix p k}
    (hU : U.IsOrthonormalCols) {a : ℝ} (ha : 0 < a) {d : Fin k → ℝ}
    (hd : ∀ i, 0 ≤ d i) :
    (diagonalSpikedCovariance a U d)⁻¹ =
      a⁻¹ • (1 - U * Matrix.diagonal (fun i ↦ d i / (a + d i)) * Uᵀ) := by
  let D := Matrix.diagonal d
  let C := Matrix.diagonal (fun i ↦ d i / (a + d i))
  have had (i : Fin k) : a + d i ≠ 0 := (add_pos_of_pos_of_nonneg ha (hd i)).ne'
  have hzero : D - a • C - C * D = 0 := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [D, C, Matrix.diagonal_mul_diagonal, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.diagonal_apply_eq, Matrix.zero_apply, smul_eq_mul]
      field_simp [had i]
      ring
    · simp [D, C, Matrix.diagonal_mul_diagonal, hij]
  have hcross : (U * C * Uᵀ) * (U * D * Uᵀ) = U * (C * D) * Uᵀ := by
    calc
      _ = U * C * (Uᵀ * U) * D * Uᵀ := by simp [Matrix.mul_assoc]
      _ = U * (C * D) * Uᵀ := by
        rw [Matrix.isOrthonormalCols_iff.mp hU]
        simp [Matrix.mul_assoc]
  have hproduct : (1 - U * C * Uᵀ) * (a • 1 + U * D * Uᵀ) = a • 1 := by
    calc
      _ = a • 1 + U * (D - a • C - C * D) * Uᵀ := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_smul,
          Matrix.mul_one, hcross]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
        abel
      _ = a • 1 := by rw [hzero]; simp
  apply Matrix.inv_eq_left_inv
  -- Unfold the spiked covariance and the two local diagonal matrices.
  change (a⁻¹ • (1 - U * C * Uᵀ)) * (a • 1 + U * D * Uᵀ) = 1
  rw [Matrix.smul_mul, hproduct, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]

/-- Trace is unchanged when a small matrix is embedded in an orthonormal frame. -/
theorem orthonormal_frame_trace {p k : ℕ} {U : SignalMatrix p k}
    (hU : U.IsOrthonormalCols) (D : Matrix (Fin k) (Fin k) ℝ) :
    (U * D * Uᵀ).trace = D.trace := by
  rw [Matrix.trace_mul_cycle, Matrix.isOrthonormalCols_iff.mp hU, Matrix.one_mul]

/-- The cross-covariance trace reduces to the actual overlap matrix `VᵀU`. -/
theorem frame_cross_trace {p k : ℕ} (U V : SignalMatrix p k)
    (D C : Matrix (Fin k) (Fin k) ℝ) :
    ((V * C * Vᵀ) * (U * D * Uᵀ)).trace =
      (C * ((Vᵀ * U) * D * (Vᵀ * U)ᵀ)).trace := by
  calc
    _ = (V * ((C * Vᵀ) * (U * D * Uᵀ))).trace := by
      congr 1
      simp [Matrix.mul_assoc]
    _ = (((C * Vᵀ) * (U * D * Uᵀ)) * V).trace := Matrix.trace_mul_comm _ _
    _ = _ := by
      congr 1
      simp [Matrix.transpose_mul, Matrix.mul_assoc]

/-- The trace of the likelihood-ratio covariance product for an arbitrary common
diagonal spectrum, expressed through the actual overlap of the two frames. -/
theorem diagonalSpikedCovariance_trace_inverse_mul {p k : ℕ}
    {U V : SignalMatrix p k} (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    {a : ℝ} (ha : 0 < a) {d : Fin k → ℝ} (hd : ∀ i, 0 ≤ d i) :
    ((diagonalSpikedCovariance a V d)⁻¹ * diagonalSpikedCovariance a U d).trace =
      p + a⁻¹ * ∑ i : Fin k, d i / (a + d i) *
        (d i - ((Vᵀ * U) * Matrix.diagonal d * (Vᵀ * U)ᵀ) i i) := by
  let D := Matrix.diagonal d
  let C := Matrix.diagonal (fun i ↦ d i / (a + d i))
  let Y := (Vᵀ * U) * D * (Vᵀ * U)ᵀ
  have had (i : Fin k) : a + d i ≠ 0 := (add_pos_of_pos_of_nonneg ha (hd i)).ne'
  have hentry (i : Fin k) : d i - a * (d i / (a + d i)) =
      d i / (a + d i) * d i := by
    field_simp [had i]
    ring
  have hbalance : D.trace - a * C.trace - (C * Y).trace =
      ∑ i : Fin k, d i / (a + d i) * (d i - Y i i) := by
    simp only [D, C, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq,
      Matrix.diagonal_mul]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hentry i]
    ring
  rw [diagonalSpikedCovariance_inv hV ha hd, diagonalSpikedCovariance_def]
  -- Express the two covariance factors through the local diagonal spike matrices.
  change ((a⁻¹ • (1 - V * C * Vᵀ)) * (a • 1 + U * D * Uᵀ)).trace =
    p + a⁻¹ * ∑ i : Fin k, d i / (a + d i) * (d i - Y i i)
  simp only [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add,
    Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_sub,
    Matrix.trace_add, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
    orthonormal_frame_trace hU, orthonormal_frame_trace hV, frame_cross_trace]
  -- Scalar multiplication of real traces is ordinary multiplication.
  change a * (a⁻¹ * (p - C.trace)) + a⁻¹ * (D.trace - (C * Y).trace) = _
  rw [← hbalance]
  field_simp [ha.ne']
  ring

/-- **Lemma 10, real-valued form.** Exact relative entropy for two genuine
Gaussian measures with arbitrary shared nonnegative diagonal spikes. -/
theorem toReal_klDiv_diagonalSpikedGaussian {p k : ℕ} {U V : SignalMatrix p k}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    {a : ℝ} (ha : 0 < a) {d : Fin k → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (klDiv (multivariateGaussian (0 : Observation p) (diagonalSpikedCovariance a U d))
      (multivariateGaussian 0 (diagonalSpikedCovariance a V d))).toReal =
      (1 / (2 * a)) * ∑ i : Fin k, d i / (a + d i) *
        (d i - ((Vᵀ * U) * Matrix.diagonal d * (Vᵀ * U)ᵀ) i i) := by
  have hSU := diagonalSpikedCovariance_posDef U ha hd
  have hSV := diagonalSpikedCovariance_posDef V ha hd
  have hdet : (diagonalSpikedCovariance a V d).det =
      (diagonalSpikedCovariance a U d).det := by
    rw [diagonalSpikedCovariance_det hV ha.ne' d,
      diagonalSpikedCovariance_det hU ha.ne' d]
  rw [toReal_klDiv_multivariateGaussian_same_mean 0 hSU hSV,
    hdet, div_self hSU.det_pos.ne', Real.log_one, Fintype.card_fin,
    diagonalSpikedCovariance_trace_inverse_mul hU hV ha hd]
  ring

/-- **Lemma 10.** The extended nonnegative relative entropy has the exact source
formula. Positive observation noise explicitly guards the inverse covariance. -/
theorem lemma10_spikedGaussian_klDiv {p k : ℕ} {U V : SignalMatrix p k}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    {σ : ℝ} (hσ : 0 < σ) {d : Fin k → ℝ} (hd : ∀ i, 0 < d i) :
    klDiv (multivariateGaussian (0 : Observation p) (diagonalSpikedCovariance (σ ^ 2) U d))
      (multivariateGaussian 0 (diagonalSpikedCovariance (σ ^ 2) V d)) =
      ENNReal.ofReal ((1 / (2 * σ ^ 2)) * ∑ i : Fin k, d i / (σ ^ 2 + d i) *
        (d i - ((Vᵀ * U) * Matrix.diagonal d * (Vᵀ * U)ᵀ) i i)) := by
  have ha : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hd0 : ∀ i, 0 ≤ d i := fun i ↦ (hd i).le
  rw [← ENNReal.ofReal_toReal (klDiv_multivariateGaussian_ne_top
    (diagonalSpikedCovariance_posDef U ha hd0) (diagonalSpikedCovariance_posDef V ha hd0)),
    toReal_klDiv_diagonalSpikedGaussian hU hV ha hd0]

end

end

end Papers.arxiv_1902_03223
