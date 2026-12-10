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

public import Papers.arxiv_1902_03223.MatrixPreliminaries
public import PaperLib.Analysis.Matrix.PrincipalAngles
import TauCeti.Analysis.Matrix.EuclideanLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subspace geometry

Lemma 14 of arXiv:1902.03223v4, on the actual Euclidean column spaces and their
spectral projector distance. The two coordinate blocks partition the identity,
exactly as the leading and trailing blocks of an orthogonal matrix do.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open scoped Matrix InnerProductSpace

/-- Matrix multiplication acts by composition on Euclidean vectors. -/
theorem euclidean_mul_apply {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private theorem one_toEuclideanLin_apply {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) :
    (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin x = x := by
  ext i
  exact congrFun (Matrix.one_mulVec x.ofLp) i

private theorem norm_transpose_apply_sq {p k : ℕ} (U : Matrix (Fin p) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    ‖Uᵀ.toEuclideanLin x‖ ^ 2 = ⟪x, (U * Uᵀ).toEuclideanLin x⟫_ℝ := by
  have h := Matrix.inner_toEuclideanLin_toEuclideanLin Uᵀ 1 x
  have hstar : (Uᵀ)ᴴ = U := by ext i j; simp
  rw [one_toEuclideanLin_apply, real_inner_self_eq_norm_sq, hstar, Matrix.mul_one] at h
  exact h

/-- Lemma 14(i): the squared coordinate norms split along complementary blocks. -/
theorem subspace_pythagoras {p k r : ℕ} (U : Matrix (Fin p) (Fin k) ℝ)
    (Up : Matrix (Fin p) (Fin r) ℝ) (hsum : U * Uᵀ + Up * Upᵀ = 1)
    (x : EuclideanSpace ℝ (Fin p)) :
    ‖Uᵀ.toEuclideanLin x‖ ^ 2 + ‖Upᵀ.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [norm_transpose_apply_sq, norm_transpose_apply_sq]
  calc
    ⟪x, (U * Uᵀ).toEuclideanLin x⟫_ℝ + ⟪x, (Up * Upᵀ).toEuclideanLin x⟫_ℝ =
        ⟪x, (U * Uᵀ + Up * Upᵀ).toEuclideanLin x⟫_ℝ := by
          rw [map_add, LinearMap.add_apply, inner_add_right]
    _ = ‖x‖ ^ 2 := by rw [hsum, one_toEuclideanLin_apply, real_inner_self_eq_norm_sq]

/-- Lemma 14(ii): a direction with a small leading component is controlled by its
trailing component, with the exact tilt denominator. -/
theorem subspace_tilt_bound {p k r : ℕ} (U : Matrix (Fin p) (Fin k) ℝ)
    (Up : Matrix (Fin p) (Fin r) ℝ) (hsum : U * Uᵀ + Up * Upᵀ = 1)
    (x : EuclideanSpace ℝ (Fin p)) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρone : ρ < 1)
    (hsmall : ‖Uᵀ.toEuclideanLin x‖ ≤ ρ * ‖x‖) :
    ‖x‖ ≤ ‖Upᵀ.toEuclideanLin x‖ / Real.sqrt (1 - ρ ^ 2) := by
  have hrad : 0 < 1 - ρ ^ 2 := by nlinarith
  have hsqrt : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr hrad
  have hsplit := subspace_pythagoras U Up hsum x
  have hsmall_sq := mul_self_le_mul_self (norm_nonneg (Uᵀ.toEuclideanLin x)) hsmall
  have hsq : (‖x‖ * Real.sqrt (1 - ρ ^ 2)) ^ 2 ≤ ‖Upᵀ.toEuclideanLin x‖ ^ 2 := by
    calc
      (‖x‖ * Real.sqrt (1 - ρ ^ 2)) ^ 2 = ‖x‖ ^ 2 * (1 - ρ ^ 2) := by
        rw [mul_pow, Real.sq_sqrt hrad.le]
      _ ≤ ‖Upᵀ.toEuclideanLin x‖ ^ 2 := by nlinarith
  apply (le_div_iff₀ hsqrt).mpr
  exact (sq_le_sq₀ (mul_nonneg (norm_nonneg x) hsqrt.le)
    (norm_nonneg (Upᵀ.toEuclideanLin x))).mp hsq

/-- Lemma 14(iii): the projector distance is determined by the smallest cross-Gram
singular value, without replacing the ambient matrix distance by a scalar model. -/
theorem projector_distance_eq_sqrt_cross_singularValue {p k : ℕ} (hk : 0 < k)
    {U V : Matrix (Fin p) (Fin k) ℝ} (hU : U.IsOrthonormalCols)
    (hV : V.IsOrthonormalCols) :
    Matrix.spectralNorm (U * Uᵀ - V * Vᵀ) =
      Real.sqrt (1 - (Uᵀ * V).singularValue (k - 1) ^ 2) := by
  have hUs : U ∈ Matrix.stiefelMatrixSet (Fin p) (Fin k) :=
    Matrix.mem_stiefelMatrixSet_iff.mpr hU
  have hVs : V ∈ Matrix.stiefelMatrixSet (Fin p) (Fin k) :=
    Matrix.mem_stiefelMatrixSet_iff.mpr hV
  have h := Matrix.spectralNorm_grassmannProjDiff_fin_eq_sin_principalAngle hk hUs hVs
  rw [Matrix.sin_principalAngle hUs hVs] at h
  simpa only [Matrix.grassmannProjDiff_def] using h

end

end

end Papers.arxiv_1902_03223
