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

public import PaperLib.Topology.Grassmannian.StiefelPacking
public import PaperLib.Analysis.Matrix.SubmatrixNorms
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Frobenius
public import Mathlib.Data.Matrix.Block

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Padding a varying signal frame by fixed orthogonal directions

The lower bound can vary a single signal direction and append `k - 1` fixed
directions. This retains exponentially many hypotheses without a rank factor
in the information budget. These are actual rectangular frames and projectors.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius

private theorem transpose_submatrix_eq {m n a b : Type*} (U : Matrix m n ℝ)
    (e : a → m) (f : b → n) : (U.submatrix e f)ᵀ = Uᵀ.submatrix f e := by
  ext i j
  rfl

/-- Append `q` fixed coordinate directions to a rectangular signal frame. -/
def padFrame {n r : ℕ} (q : ℕ) (U : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin (n + q)) (Fin (r + q)) ℝ :=
  (Matrix.fromBlocks U 0 0 (1 : Matrix (Fin q) (Fin q) ℝ)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

theorem padFrame_def {n r : ℕ} (q : ℕ) (U : Matrix (Fin n) (Fin r) ℝ) :
    padFrame q U =
      (Matrix.fromBlocks U 0 0 (1 : Matrix (Fin q) (Fin q) ℝ)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by rfl

/-- Appending fixed directions preserves orthonormality. -/
theorem padFrame_transpose_mul {n r : ℕ} (q : ℕ) (U : Matrix (Fin n) (Fin r) ℝ)
    (hU : Uᵀ * U = 1) : (padFrame q U)ᵀ * padFrame q U = 1 := by
  unfold padFrame
  rw [transpose_submatrix_eq, Matrix.submatrix_mul_equiv]
  simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hU,
    Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

/-- The padded projection is the direct sum of the original projection and the identity. -/
theorem padFrame_projector {n r : ℕ} (q : ℕ) (U : Matrix (Fin n) (Fin r) ℝ) :
    padFrame q U * (padFrame q U)ᵀ =
      (Matrix.fromBlocks (U * Uᵀ) 0 0 (1 : Matrix (Fin q) (Fin q) ℝ)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  unfold padFrame
  rw [transpose_submatrix_eq, Matrix.submatrix_mul_equiv]
  simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]

/-- The fixed projection cancels when two padded projectors are subtracted. -/
theorem padFrame_projector_sub {n r : ℕ} (q : ℕ) (U V : Matrix (Fin n) (Fin r) ℝ) :
    padFrame q U * (padFrame q U)ᵀ - padFrame q V * (padFrame q V)ᵀ =
      (Matrix.fromBlocks (U * Uᵀ - V * Vᵀ) 0 0 (0 : Matrix (Fin q) (Fin q) ℝ)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  rw [padFrame_projector, padFrame_projector]
  -- Move the common coordinate reindexing outside the difference of padded projectors.
  change ((Matrix.fromBlocks (U * Uᵀ) 0 0 (1 : Matrix (Fin q) (Fin q) ℝ)) -
    Matrix.fromBlocks (V * Vᵀ) 0 0 1).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm = _
  congr 1
  ext i j
  cases i <;> cases j <;> simp

private theorem frobenius_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [pow_two]

/-- Padding leaves every projector Frobenius distance unchanged. -/
theorem padFrame_projector_frobenius {n r : ℕ} (q : ℕ)
    (U V : Matrix (Fin n) (Fin r) ℝ) :
    ‖padFrame q U * (padFrame q U)ᵀ - padFrame q V * (padFrame q V)ᵀ‖ =
      ‖U * Uᵀ - V * Vᵀ‖ := by
  rw [padFrame_projector_sub, Matrix.frobenius_norm_submatrix_equiv]
  have hs :
      ‖Matrix.fromBlocks (U * Uᵀ - V * Vᵀ) 0 0
        (0 : Matrix (Fin q) (Fin q) ℝ)‖ ^ 2 = ‖U * Uᵀ - V * Vᵀ‖ ^ 2 := by
    simp [frobenius_sq_eq_sum_sq, Fintype.sum_sum_type]
  nlinarith [norm_nonneg (Matrix.fromBlocks (U * Uᵀ - V * Vᵀ) 0 0
    (0 : Matrix (Fin q) (Fin q) ℝ)), norm_nonneg (U * Uᵀ - V * Vᵀ)]

/-- Padding cannot shrink the operator distance between projectors. -/
theorem padFrame_projector_spectral_ge {n r : ℕ} (q : ℕ)
    (U V : Matrix (Fin n) (Fin r) ℝ) :
    Matrix.spectralNorm (U * Uᵀ - V * Vᵀ) ≤
      Matrix.spectralNorm
        (padFrame q U * (padFrame q U)ᵀ - padFrame q V * (padFrame q V)ᵀ) := by
  rw [padFrame_projector_sub, Matrix.spectralNorm_eq_l2OpNorm,
    Matrix.spectralNorm_eq_l2OpNorm, Matrix.l2_opNorm_submatrix_equiv]
  have h := Matrix.l2_opNorm_submatrix_le
    (Matrix.fromBlocks (U * Uᵀ - V * Vᵀ) 0 0
      (0 : Matrix (Fin q) (Fin q) ℝ)) Sum.inl_injective Sum.inl_injective
  have he : (Matrix.fromBlocks (U * Uᵀ - V * Vᵀ) 0 0
      (0 : Matrix (Fin q) (Fin q) ℝ)).submatrix Sum.inl Sum.inl =
      U * Uᵀ - V * Vᵀ := by
    ext i j
    rfl
  rw [he] at h
  exact h

end

end

end Papers.arxiv_1902_03223
