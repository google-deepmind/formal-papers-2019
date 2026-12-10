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

public import Papers.arxiv_1902_03223.GrassmannModel

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Principal rotation

Definition 6 is realized by the canonical cosine--sine decomposition. Zero
principal angles have zero horizontal columns; no division by their sine is used.
The cross Gram matrix is exactly the diagonal cosine of the angle differences.
Its singular values therefore encode those differences as an unordered set.
The projector distance formula does not require an arbitrary ordering convention.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open scoped Matrix

/-- A frame rotated independently in its mutually orthogonal principal planes. -/
def principalRotationFrame {p k : ℕ} (B W : SignalMatrix p k) (θ : Fin k → ℝ) :
    SignalMatrix p k :=
  B * Matrix.diagonal (fun i ↦ Real.cos (θ i)) +
    W * Matrix.diagonal (fun i ↦ Real.sin (θ i))

theorem principalRotationFrame_def {p k : ℕ} (B W : SignalMatrix p k)
    (θ : Fin k → ℝ) :
    principalRotationFrame B W θ = B * Matrix.diagonal (fun i ↦ Real.cos (θ i)) +
      W * Matrix.diagonal (fun i ↦ Real.sin (θ i)) := by rfl

/-- The angle-zero endpoint is exactly the initial frame. -/
theorem principalRotationFrame_zero {p k : ℕ} (B W : SignalMatrix p k) :
    principalRotationFrame B W (fun _ ↦ 0) = B := by
  simp [principalRotationFrame]

/-- Exact cross Gram identity, including inactive zero-angle columns. -/
theorem principalRotationFrame_cross {p k : ℕ} {B W : SignalMatrix p k}
    {ψ θ φ : Fin k → ℝ} (hB : B.IsOrthonormalCols) (hBW : Bᵀ * W = 0)
    (hW : ∀ i j, (Wᵀ * W) i j = if i = j ∧ 0 < ψ i then 1 else 0)
    (hθ : ∀ i, ¬0 < ψ i → θ i = 0) (hφ : ∀ i, ¬0 < ψ i → φ i = 0) :
    (principalRotationFrame B W θ)ᵀ * principalRotationFrame B W φ =
      Matrix.diagonal (fun i ↦ Real.cos (θ i - φ i)) := by
  have hBB := Matrix.isOrthonormalCols_iff.mp hB
  have hWB : Wᵀ * B = 0 := by
    simpa using congrArg Matrix.transpose hBW
  have hexpand : (principalRotationFrame B W θ)ᵀ * principalRotationFrame B W φ =
      Matrix.diagonal (fun i ↦ Real.cos (θ i)) * (Bᵀ * B) *
        Matrix.diagonal (fun i ↦ Real.cos (φ i)) +
      Matrix.diagonal (fun i ↦ Real.cos (θ i)) * (Bᵀ * W) *
        Matrix.diagonal (fun i ↦ Real.sin (φ i)) +
      Matrix.diagonal (fun i ↦ Real.sin (θ i)) * (Wᵀ * B) *
        Matrix.diagonal (fun i ↦ Real.cos (φ i)) +
      Matrix.diagonal (fun i ↦ Real.sin (θ i)) * (Wᵀ * W) *
        Matrix.diagonal (fun i ↦ Real.sin (φ i)) := by
    simp only [principalRotationFrame, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.diagonal_transpose, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  rw [hexpand, hBB, hBW, hWB]
  simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hi : 0 < ψ i
    · simp [Matrix.mul_diagonal, Matrix.diagonal_mul, hW, hi, Real.cos_sub]
    · simp [Matrix.mul_diagonal, Matrix.diagonal_mul, hW, hi, hθ i hi, hφ i hi]
  · simp [Matrix.mul_diagonal, Matrix.diagonal_mul, hW, hij]

/-- Every permitted angle configuration yields an orthonormal frame. -/
theorem principalRotationFrame_orthonormal {p k : ℕ} {B W : SignalMatrix p k}
    {ψ θ : Fin k → ℝ} (hB : B.IsOrthonormalCols) (hBW : Bᵀ * W = 0)
    (hW : ∀ i j, (Wᵀ * W) i j = if i = j ∧ 0 < ψ i then 1 else 0)
    (hθ : ∀ i, ¬0 < ψ i → θ i = 0) :
    (principalRotationFrame B W θ).IsOrthonormalCols := by
  apply Matrix.isOrthonormalCols_iff.mpr
  simpa using principalRotationFrame_cross hB hBW hW hθ hθ

/-- A diagonal cross Gram matrix gives the exact sine-norm projector distance. -/
theorem projectionDistance_of_diagonal_cosine {p k : ℕ} {A B : SignalMatrix p k}
    (hA : A.IsOrthonormalCols) (hB : B.IsOrthonormalCols) (θ : Fin k → ℝ)
    (hcross : Aᵀ * B = Matrix.diagonal (fun i ↦ Real.cos (θ i))) :
    Matrix.spectralNorm (A * Aᵀ - B * Bᵀ) =
      Matrix.spectralNorm (Matrix.diagonal (fun i ↦ Real.sin (θ i))) := by
  have hAA := Matrix.isOrthonormalCols_iff.mp hA
  have hBB := Matrix.isOrthonormalCols_iff.mp hB
  let X := (1 - A * Aᵀ) * B
  let D := Matrix.diagonal (fun i ↦ Real.sin (θ i))
  have hgram : Xᵀ * X = Dᵀ * D := by
    have hcalc : Xᵀ * X = 1 - (Aᵀ * B)ᵀ * (Aᵀ * B) := by
      dsimp [X]
      simp only [Matrix.transpose_mul, Matrix.transpose_sub,
        Matrix.transpose_transpose, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Aᵀ A, hAA, Matrix.one_mul, hBB]
      abel
    rw [hcalc, hcross]
    dsimp [D]
    rw [Matrix.diagonal_transpose, Matrix.diagonal_transpose,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
      nlinarith [Real.sin_sq_add_cos_sq (θ i)]
    · simp [hij]
  have hnorm : Matrix.spectralNorm X = Matrix.spectralNorm D := by
    have hsquare := congrArg Matrix.spectralNorm hgram
    rw [Matrix.spectralNorm_transpose_mul_self, Matrix.spectralNorm_transpose_mul_self]
      at hsquare
    nlinarith [Matrix.spectralNorm_nonneg X, Matrix.spectralNorm_nonneg D]
  obtain ⟨Ap, hAp, _, hAsum⟩ := Matrix.exists_isOrthonormalCols_compl_of_fintype hA
  have hdistance : Matrix.spectralNorm (A * Aᵀ - B * Bᵀ) = Matrix.spectralNorm X := by
    dsimp [X]
    rw [show (1 : Matrix (Fin p) (Fin p) ℝ) - A * Aᵀ = Ap * Apᵀ from
      (eq_sub_of_add_eq' hAsum).symm, Matrix.mul_assoc, hAp.spectralNorm_mul_left,
      Matrix.spectralNorm_sub_rev]
    exact Matrix.spectralNorm_proj_sub_eq_spectralNorm_compl_transpose_mul hB hA hAp hAsum
  exact hdistance.trans hnorm

open scoped Matrix.Norms.L2Operator in
/-- Definition 6: a genuine family of frames for the principal rotation, with both
endpoints, orthonormality, the exact cross Gram matrix, and exact projector distance. -/
theorem exists_principalRotation {p k : ℕ} {U V : SignalMatrix p k}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) :
    ∃ G : (Fin k → ℝ) → SignalMatrix p k,
      G (fun _ ↦ 0) * (G (fun _ ↦ 0))ᵀ = U * Uᵀ ∧
      G (fun i ↦ Matrix.principalAngle U V i) *
        (G (fun i ↦ Matrix.principalAngle U V i))ᵀ = V * Vᵀ ∧
      (∀ θ, (∀ i : Fin k, 0 ≤ θ i ∧ θ i ≤ Matrix.principalAngle U V i) →
        (G θ).IsOrthonormalCols) ∧
      ∀ θ φ, (∀ i : Fin k, 0 ≤ θ i ∧ θ i ≤ Matrix.principalAngle U V i) →
        (∀ i : Fin k, 0 ≤ φ i ∧ φ i ≤ Matrix.principalAngle U V i) →
        (G θ)ᵀ * G φ = Matrix.diagonal (fun i ↦ Real.cos (θ i - φ i)) ∧
        Matrix.spectralNorm (G θ * (G θ)ᵀ - G φ * (G φ)ᵀ) =
          ‖fun i ↦ Real.sin (θ i - φ i)‖ := by
  obtain ⟨Q, R, W, hQQ, hQQ', _, hRR', hUW, hW, hfinish⟩ :=
    Matrix.exists_grassmann_geodesic_frame (Matrix.mem_stiefelMatrixSet_iff.mpr hU)
      (Matrix.mem_stiefelMatrixSet_iff.mpr hV)
  have hB : (U * Q).IsOrthonormalCols := by
    apply Matrix.isOrthonormalCols_iff.mpr
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U,
      Matrix.isOrthonormalCols_iff.mp hU, Matrix.one_mul, hQQ]
  have hBW : (U * Q)ᵀ * W = 0 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, hUW, Matrix.mul_zero]
  have hzero (θ : Fin k → ℝ)
      (hθ : ∀ i : Fin k, 0 ≤ θ i ∧ θ i ≤ Matrix.principalAngle U V i) :
      ∀ i : Fin k, ¬0 < Matrix.principalAngle U V i → θ i = 0 := by
    intro i hi
    have hi' := le_of_not_gt hi
    obtain ⟨hθlower, hθupper⟩ := hθ i
    exact le_antisymm (hθupper.trans hi') hθlower
  let G := principalRotationFrame (U * Q) W
  have horth (θ : Fin k → ℝ)
      (hθ : ∀ i : Fin k, 0 ≤ θ i ∧ θ i ≤ Matrix.principalAngle U V i) :
      (G θ).IsOrthonormalCols :=
    principalRotationFrame_orthonormal hB hBW hW (hzero θ hθ)
  refine ⟨G, ?_, ?_, horth, ?_⟩
  · -- Unfold the local frame-family abbreviation `G` at the zero-angle endpoint.
    change principalRotationFrame (U * Q) W (fun _ ↦ 0) *
        (principalRotationFrame (U * Q) W (fun _ ↦ 0))ᵀ = _
    rw [principalRotationFrame_zero, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q Qᵀ, hQQ', Matrix.one_mul]
  · -- Unfold `G` at the endpoint whose angles are the principal angles of `U` and `V`.
    change principalRotationFrame (U * Q) W (fun i ↦ Matrix.principalAngle U V i) *
        (principalRotationFrame (U * Q) W (fun i ↦ Matrix.principalAngle U V i))ᵀ = _
    rw [principalRotationFrame_def, ← hfinish, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R Rᵀ, hRR', Matrix.one_mul]
  · intro θ φ hθ hφ
    have hcross := principalRotationFrame_cross hB hBW hW (hzero θ hθ) (hzero φ hφ)
    refine ⟨hcross, ?_⟩
    rw [projectionDistance_of_diagonal_cosine (horth θ hθ) (horth φ hφ)
      (fun i ↦ θ i - φ i) hcross, Matrix.spectralNorm_eq_l2OpNorm, Matrix.l2_opNorm_diagonal]

end

end

end Papers.arxiv_1902_03223
