module

/-
Copyright (c) 2026 Minchan Jeong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bienstock, Minchan Jeong, Apurv
   Shukla, Se-Young Yun, "Robust Streaming PCA", arXiv:1902.03223 (v4),
   https://arxiv.org/abs/1902.03223. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1902_03223.ComplementAmplification
public import PaperLib.Probability.Concentration.MatrixProduct
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix products and the two evolving frames

Deterministic matrix-product ingredients for Theorem 20 of arXiv:1902.03223v4.
Chronological multiplication uses the canonical `Matrix.reverseProd`.
The range and norm transports preserve the actual Euclidean column spaces.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open scoped Matrix InnerProductSpace

private theorem euclidean_mul_apply {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

/-- The Euclidean column-range inclusion gives the exact orthonormal-coordinate
factorization used in both product chains. -/
theorem frame_factorization_of_range_le {p k r : ℕ}
    {Y : Matrix (Fin p) (Fin k) ℝ} (hY : Y.IsOrthonormalCols)
    {X : Matrix (Fin p) (Fin r) ℝ}
    (hrange : LinearMap.range X.toEuclideanLin ≤ LinearMap.range Y.toEuclideanLin) :
    X = Y * (Yᵀ * X) := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro z
  have hproj := congrArg
    (fun f : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) ↦
      f (X.toEuclideanLin z)) hY.toEuclideanLin_mul_transpose_eq_starProjection
  have hmem := hrange (show X.toEuclideanLin z ∈ LinearMap.range X.toEuclideanLin from ⟨z, rfl⟩)
  have hself := (Submodule.starProjection_eq_self_iff (K := LinearMap.range Y.toEuclideanLin)).mpr
    hmem
  have hvec : (Y * Yᵀ).toEuclideanLin (X.toEuclideanLin z) = X.toEuclideanLin z :=
    hproj.trans hself
  simpa only [euclidean_mul_apply] using hvec.symm

/-- A block's operator bound on an orthonormal frame controls its action on every
matrix whose columns lie in that frame's range. -/
theorem frame_image_norm_le {p k r : ℕ} (F : Matrix (Fin p) (Fin p) ℝ)
    {Y : Matrix (Fin p) (Fin k) ℝ} (hY : Y.IsOrthonormalCols)
    {X : Matrix (Fin p) (Fin r) ℝ}
    (hrange : LinearMap.range X.toEuclideanLin ≤ LinearMap.range Y.toEuclideanLin) :
    Matrix.spectralNorm (F * X) ≤ Matrix.spectralNorm (F * Y) * Matrix.spectralNorm X := by
  have hfactor := frame_factorization_of_range_le hY hrange
  have hFX := congrArg (fun A ↦ F * A) hfactor
  rw [← Matrix.mul_assoc] at hFX
  have hcoords := hY.spectralNorm_mul_left (Yᵀ * X)
  rw [← hfactor] at hcoords
  calc
    Matrix.spectralNorm (F * X) = Matrix.spectralNorm ((F * Y) * (Yᵀ * X)) :=
      congrArg Matrix.spectralNorm hFX
    _ ≤ Matrix.spectralNorm (F * Y) * Matrix.spectralNorm (Yᵀ * X) :=
      Matrix.spectralNorm_mul_le _ _
    _ = Matrix.spectralNorm (F * Y) * Matrix.spectralNorm X := by rw [← hcoords]

/-- Image-range inclusions compose through an arbitrary square matrix. -/
theorem matrix_range_transport {p k r s : ℕ} (F : Matrix (Fin p) (Fin p) ℝ)
    {X : Matrix (Fin p) (Fin r) ℝ} {Y : Matrix (Fin p) (Fin k) ℝ}
    {Z : Matrix (Fin p) (Fin s) ℝ}
    (hXY : LinearMap.range X.toEuclideanLin ≤ LinearMap.range Y.toEuclideanLin)
    (hYZ : LinearMap.range (F * Y).toEuclideanLin ≤ LinearMap.range Z.toEuclideanLin) :
    LinearMap.range (F * X).toEuclideanLin ≤ LinearMap.range Z.toEuclideanLin := by
  rintro _ ⟨x, rfl⟩
  have hmem := hXY (show X.toEuclideanLin x ∈ LinearMap.range X.toEuclideanLin from ⟨x, rfl⟩)
  obtain ⟨y, hy⟩ := hmem
  rw [euclidean_mul_apply, ← hy, ← euclidean_mul_apply]
  exact hYZ ⟨y, rfl⟩

/-- The projector distance satisfies the triangle inequality on the actual matrices. -/
theorem projector_distance_triangle {p k : ℕ} (U V W : Matrix (Fin p) (Fin k) ℝ) :
    Matrix.spectralNorm (U * Uᵀ - W * Wᵀ) ≤
      Matrix.spectralNorm (U * Uᵀ - V * Vᵀ) + Matrix.spectralNorm (V * Vᵀ - W * Wᵀ) := by
  have hsplit : U * Uᵀ - W * Wᵀ = (U * Uᵀ - V * Vᵀ) + (V * Vᵀ - W * Wᵀ) := by abel
  rw [hsplit]
  exact Matrix.spectralNorm_add_le _ _

/-- Leading overlap changes by at most the projector drift of the leading frame. -/
theorem leading_overlap_transport {p k r : ℕ} {U V : Matrix (Fin p) (Fin k) ℝ}
    {N : Matrix (Fin p) (Fin r) ℝ} (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    (hN : N.IsOrthonormalCols) :
    Matrix.spectralNorm (Uᵀ * N) ≤ Matrix.spectralNorm (U * Uᵀ - V * Vᵀ) +
      Matrix.spectralNorm (Vᵀ * N) := by
  have hsplit : U * (Uᵀ * N) = (U * Uᵀ - V * Vᵀ) * N + V * (Vᵀ * N) := by
    simp [Matrix.sub_mul, Matrix.mul_assoc]
  calc
    Matrix.spectralNorm (Uᵀ * N) = Matrix.spectralNorm (U * (Uᵀ * N)) :=
      (hU.spectralNorm_mul_left _).symm
    _ = Matrix.spectralNorm ((U * Uᵀ - V * Vᵀ) * N + V * (Vᵀ * N)) :=
      congrArg Matrix.spectralNorm hsplit
    _ ≤ Matrix.spectralNorm ((U * Uᵀ - V * Vᵀ) * N) +
        Matrix.spectralNorm (V * (Vᵀ * N)) := Matrix.spectralNorm_add_le _ _
    _ ≤ Matrix.spectralNorm (U * Uᵀ - V * Vᵀ) * Matrix.spectralNorm N +
        Matrix.spectralNorm (Vᵀ * N) := by
      rw [hV.spectralNorm_mul_left]
      exact add_le_add (Matrix.spectralNorm_mul_le _ _) le_rfl
    _ ≤ Matrix.spectralNorm (U * Uᵀ - V * Vᵀ) + Matrix.spectralNorm (Vᵀ * N) := by
      have h := mul_le_mul_of_nonneg_left hN.spectralNorm_le_one
        (Matrix.spectralNorm_nonneg (U * Uᵀ - V * Vᵀ))
      nlinarith

end

end

end Papers.arxiv_1902_03223
