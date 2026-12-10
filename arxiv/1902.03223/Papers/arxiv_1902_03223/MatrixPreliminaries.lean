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

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation

import Mathlib.Tactic.Linarith
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Matrix preliminaries for Robust Streaming PCA

This module formalizes Lemmas 6, 8, and 9 of arXiv:1902.03223v4.
Singular-value indices are zero-based: index `i` denotes the paper's `s_(i+1)`.
-/

namespace Papers.arxiv_1902_03223

public section

open Matrix

/-- Lemma 6: equal-dimensional projector distance equals either complementary cross norm. -/
theorem projector_distance_eq_cross_norms {p k : ℕ} (_hk : k ≤ p)
    (U V : Matrix (Fin p) (Fin k) ℝ)
    (Up Vp : Matrix (Fin p) (Fin (p - k)) ℝ)
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    (hUp : Up.IsOrthonormalCols) (hVp : Vp.IsOrthonormalCols)
    (hUsum : U * Uᵀ + Up * Upᵀ = 1) (hVsum : V * Vᵀ + Vp * Vpᵀ = 1) :
    Matrix.spectralNorm (U * Uᵀ - V * Vᵀ) = Matrix.spectralNorm (Uᵀ * Vp) ∧
      Matrix.spectralNorm (U * Uᵀ - V * Vᵀ) = Matrix.spectralNorm (Upᵀ * V) := by
  constructor
  · calc
      Matrix.spectralNorm (U * Uᵀ - V * Vᵀ) = Matrix.spectralNorm (Vpᵀ * U) :=
        Matrix.spectralNorm_proj_sub_eq_spectralNorm_compl_transpose_mul hU hV hVp hVsum
      _ = Matrix.spectralNorm ((Vpᵀ * U)ᵀ) := (Matrix.spectralNorm_transpose _).symm
      _ = Matrix.spectralNorm (Uᵀ * Vp) := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  · rw [Matrix.spectralNorm_sub_rev]
    exact Matrix.spectralNorm_proj_sub_eq_spectralNorm_compl_transpose_mul hV hU hUp hUsum

/-- Lemma 8: Weyl's inequality, with the paper's one-based index represented by `i.val + 1`. -/
theorem singularValue_add_le {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin (min m n)) :
    (M + N).singularValue i.val ≤ M.singularValue i.val + N.singularValue 0 := by
  have h := (abs_le.mp (Matrix.abs_singularValue_sub_le (M + N) M i.val)).2
  rw [add_sub_cancel_left, ← Matrix.singularValue_zero_eq_spectralNorm] at h
  linarith

/-- Lemma 9: rank is subadditive for rectangular real matrices. -/
theorem rank_add_le {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℝ) :
    (M + N).rank ≤ M.rank + N.rank := Matrix.rank_add_le M N

end

end Papers.arxiv_1902_03223
