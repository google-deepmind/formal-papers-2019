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
public import PaperLib.Analysis.Matrix.PrincipalAngles

import Mathlib.Tactic.Linarith

/-!
# Grassmannian carriers, principal angles, and projection distance

Definitions 3--5 use the existing projection Grassmannian and matrix principal
angles. The equivalence below identifies the loss's carrier with exactly the
rank-`k` subspaces. The final theorem gives the maximum-sine distance formula.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory
open scoped Matrix

/-- Definition 3: the projection carrier is exactly the set of rank-`k` subspaces. -/
def principalSubspaceEquiv (p k : ℕ) :
    {W : Submodule ℝ (Observation p) // Module.finrank ℝ W = k} ≃ PrincipalSubspace p k :=
  submoduleEquivProjectionGrassmannian (Observation p) k

/-- The equivalence represents a subspace by its actual orthogonal projection. -/
theorem principalSubspaceEquiv_apply (p k : ℕ)
    (W : {W : Submodule ℝ (Observation p) // Module.finrank ℝ W = k}) :
    (principalSubspaceEquiv p k W).val = W.val.starProjection := by rfl

/-- The Grassmannian in the statistical model is compact. -/
theorem principalSubspace_isCompact (p k : ℕ) :
    IsCompact (projectionGrassmannian (Observation p) k) := isCompact_projectionGrassmannian

/-- Definition 4: principal-angle cosines are the singular values of the frame inner product. -/
theorem principalAngle_cosine {p k : ℕ} {U V : SignalMatrix p k}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) (i : Fin k) :
    Real.cos (Matrix.principalAngle U V i.val) = (Uᵀ * V).singularValue i.val :=
  Matrix.cos_principalAngle (Matrix.mem_stiefelMatrixSet_iff.mpr hU)
    (Matrix.mem_stiefelMatrixSet_iff.mpr hV) i.val

/-- Principal angles are independent of the chosen orthonormal bases for each subspace. -/
theorem principalAngle_frame_independent {p k : ℕ} {U U' V V' : SignalMatrix p k}
    (hU : U.IsOrthonormalCols) (hU' : U'.IsOrthonormalCols)
    (hV : V.IsOrthonormalCols) (hV' : V'.IsOrthonormalCols)
    (hPU : U * Uᵀ = U' * U'ᵀ) (hPV : V * Vᵀ = V' * V'ᵀ) (i : Fin k) :
    Matrix.principalAngle U V i.val = Matrix.principalAngle U' V' i.val :=
  Matrix.principalAngle_eq_of_orthonormalProjMat_eq
    (Matrix.mem_stiefelMatrixSet_iff.mpr hU) (Matrix.mem_stiefelMatrixSet_iff.mpr hU')
    (Matrix.mem_stiefelMatrixSet_iff.mpr hV) (Matrix.mem_stiefelMatrixSet_iff.mpr hV')
    hPU hPV i.val

/-- Definition 5: projector operator distance is the sine of the largest principal angle. -/
theorem projectionDistance_eq_largest_sine {p k : ℕ} (hk : 0 < k)
    {U V : SignalMatrix p k} (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) :
    Matrix.spectralNorm (U * Uᵀ - V * Vᵀ) =
      Real.sin (Matrix.principalAngle U V (k - 1)) :=
  Matrix.spectralNorm_grassmannProjDiff_fin_eq_sin_principalAngle hk
    (Matrix.mem_stiefelMatrixSet_iff.mpr hU) (Matrix.mem_stiefelMatrixSet_iff.mpr hV)

/-- Every principal-angle sine is bounded by the projection distance, and one attains it. -/
theorem projectionDistance_is_maximum_sine {p k : ℕ} (hk : 0 < k)
    {U V : SignalMatrix p k} (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) :
    (∀ i : Fin k, Real.sin (Matrix.principalAngle U V i.val) ≤
      Matrix.spectralNorm (U * Uᵀ - V * Vᵀ)) ∧
    ∃ i : Fin k, Matrix.spectralNorm (U * Uᵀ - V * Vᵀ) =
      Real.sin (Matrix.principalAngle U V i.val) := by
  rw [projectionDistance_eq_largest_sine hk hU hV]
  refine ⟨?_, ⟨⟨k - 1, by omega⟩, rfl⟩⟩
  intro i
  apply Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Matrix.principalAngle_nonneg U V i.val, Real.pi_pos])
    (Matrix.principalAngle_le_pi_div_two U V (k - 1))
  exact Matrix.principalAngle_monotone U V (by omega)

end

end

end Papers.arxiv_1902_03223
