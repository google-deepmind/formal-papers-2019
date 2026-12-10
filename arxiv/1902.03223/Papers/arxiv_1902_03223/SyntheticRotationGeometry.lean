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

public import Papers.arxiv_1902_03223.CoordinateRotation
public import Papers.arxiv_1902_03223.PrincipalRotation

import Mathlib.Tactic.Linarith

/-!
# Geometry of the synthetic experiment's continuing rotation

Appendix I.1 rotates one signal coordinate into the last ambient coordinate. The angle is
unrestricted, so these frames describe arbitrarily many complete turns. Their exact projector
distance depends on the sine of the angle difference. This calculation reuses the genuine
coordinate frames and subspace-distance API.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

private theorem rotatingCoordinateFrame_cross {p k : ℕ} (e : Fin k ↪ Fin p)
    (a : Fin k) (b : Fin p) (houtside : ∀ j, e j ≠ b) (θ φ : ℝ) :
    (rotatedCoordinateFrame e a b (Real.cos θ) (Real.sin θ))ᵀ *
      rotatedCoordinateFrame e a b (Real.cos φ) (Real.sin φ) =
        Matrix.diagonal (fun i ↦ Real.cos (if i = a then θ - φ else 0)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  by_cases hi : i = a <;> by_cases hj : j = a
  · subst i
    subst j
    simp only [Matrix.diagonal_apply_eq, rotatedCoordinateFrame_apply, ite_true]
    -- Matrix multiplication here is the dot product of the two explicit frame columns.
    change ((Pi.single (e a) (Real.cos θ) : Fin p → ℝ) + Pi.single b (Real.sin θ)) ⬝ᵥ
      ((Pi.single (e a) (Real.cos φ) : Fin p → ℝ) + Pi.single b (Real.sin φ)) = _
    simp [dotProduct_add, houtside, Ne.symm (houtside a), Real.cos_sub]
  · subst i
    simp only [Matrix.diagonal_apply_ne _ (Ne.symm hj), rotatedCoordinateFrame_apply,
      ite_true, ite_eq_right hj, coordinateFrame_apply]
    -- The rotated column is a sum of two coordinate vectors; the other column is unchanged.
    change ((Pi.single (e a) (Real.cos θ) : Fin p → ℝ) + Pi.single b (Real.sin θ)) ⬝ᵥ
      Pi.single (e j) 1 = 0
    simp [e.injective.eq_iff, houtside, hj]
  · subst j
    simp only [Matrix.diagonal_apply_ne _ hi, rotatedCoordinateFrame_apply,
      ite_eq_right hi, ite_true, coordinateFrame_apply]
    -- This is the same coordinate-column identity with the factors interchanged.
    change (Pi.single (e i) (1 : ℝ)) ⬝ᵥ
      ((Pi.single (e a) (Real.cos φ) : Fin p → ℝ) + Pi.single b (Real.sin φ)) = 0
    simp [dotProduct_add, dotProduct_single, e.injective.eq_iff,
      Ne.symm (houtside i), hi]
  · -- Both columns are unchanged coordinate columns, so their Gram entry is a Kronecker delta.
    simp only [rotatedCoordinateFrame_apply, ite_eq_right hi, ite_eq_right hj,
      coordinateFrame_apply]
    -- The remaining matrix entry is the dot product of the unchanged coordinate columns.
    change (Pi.single (e i) (1 : ℝ)) ⬝ᵥ Pi.single (e j) 1 =
      Matrix.diagonal (fun l ↦ Real.cos (if l = a then θ - φ else 0)) i j
    simp [Pi.single_apply, e.injective.eq_iff, Matrix.diagonal_apply, Ne.symm hi, eq_comm]

private theorem rotatingCoordinateFrame_distance {p k : ℕ} (e : Fin k ↪ Fin p)
    (a : Fin k) (b : Fin p) (houtside : ∀ j, e j ≠ b) (θ φ : ℝ) :
    Matrix.spectralNorm
      (rotatedCoordinateFrame e a b (Real.cos θ) (Real.sin θ) *
          (rotatedCoordinateFrame e a b (Real.cos θ) (Real.sin θ))ᵀ -
        rotatedCoordinateFrame e a b (Real.cos φ) (Real.sin φ) *
          (rotatedCoordinateFrame e a b (Real.cos φ) (Real.sin φ))ᵀ) =
      |Real.sin (θ - φ)| := by
  have hframe (ψ : ℝ) :
      (rotatedCoordinateFrame e a b (Real.cos ψ) (Real.sin ψ)).IsOrthonormalCols :=
    rotatedCoordinateFrame_isOrthonormalCols e a b houtside _ _
      (by nlinarith [Real.sin_sq_add_cos_sq ψ])
  rw [projectionDistance_of_diagonal_cosine (hframe θ) (hframe φ)
    (fun i ↦ if i = a then θ - φ else 0)
    (rotatingCoordinateFrame_cross e a b houtside θ φ),
    Matrix.spectralNorm_eq_l2OpNorm, Matrix.l2_opNorm_diagonal]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (abs_nonneg (Real.sin (θ - φ)))).mpr
    intro i
    by_cases hi : i = a
    · simp only [ite_eq_left hi, Real.norm_eq_abs, le_refl]
    · simp only [ite_eq_right hi, Real.sin_zero, norm_zero]
      exact abs_nonneg _
  · simpa only [ite_true, Real.norm_eq_abs] using
      norm_le_pi_norm (fun i : Fin k ↦ Real.sin (if i = a then θ - φ else 0)) a

private theorem syntheticRotation_outside {p k : ℕ} (hkp : k < p) (j : Fin k) :
    (Fin.castLEEmb hkp.le) j ≠ (⟨p - 1, by omega⟩ : Fin p) := by
  intro h
  have hval : j.val = p - 1 := congrArg Fin.val h
  have hj := j.isLt
  omega

/-- The first signal coordinate rotates into the last ambient coordinate by any real angle. -/
def syntheticRotationFrame {p k : ℕ} (hk : 0 < k) (hkp : k < p) (θ : ℝ) :
    SignalMatrix p k :=
  rotatedCoordinateFrame (Fin.castLEEmb hkp.le) ⟨0, hk⟩ ⟨p - 1, by omega⟩
    (Real.cos θ) (Real.sin θ)

theorem syntheticRotationFrame_def {p k : ℕ} (hk : 0 < k) (hkp : k < p) (θ : ℝ) :
    syntheticRotationFrame hk hkp θ =
      rotatedCoordinateFrame (Fin.castLEEmb hkp.le) ⟨0, hk⟩ ⟨p - 1, by omega⟩
        (Real.cos θ) (Real.sin θ) := by rfl

/-- The experimental rotating frame remains orthonormal through every complete turn. -/
theorem syntheticRotationFrame_orthonormal {p k : ℕ} (hk : 0 < k) (hkp : k < p)
    (θ : ℝ) : (syntheticRotationFrame hk hkp θ).IsOrthonormalCols := by
  exact rotatedCoordinateFrame_isOrthonormalCols _ _ _ (syntheticRotation_outside hkp) _ _
    (by nlinarith [Real.sin_sq_add_cos_sq θ])

/-- Exact projector distance for arbitrary angles, including differences beyond one period. -/
theorem syntheticRotationFrame_projector_distance {p k : ℕ} (hk : 0 < k) (hkp : k < p)
    (θ φ : ℝ) :
    Matrix.spectralNorm
      (syntheticRotationFrame hk hkp θ * (syntheticRotationFrame hk hkp θ)ᵀ -
        syntheticRotationFrame hk hkp φ * (syntheticRotationFrame hk hkp φ)ᵀ) =
      |Real.sin (θ - φ)| := by
  exact rotatingCoordinateFrame_distance _ _ _ (syntheticRotation_outside hkp) θ φ

end

end

end Papers.arxiv_1902_03223
