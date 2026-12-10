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

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Data.Matrix.Basis

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit rotation of one coordinate direction

The frames here are actual rectangular real matrices. One column of a coordinate frame is
rotated into an unused coordinate, preserving all other columns. The difference of their
orthogonal projectors has the prescribed operator norm and vanishes off that coordinate plane.
-/

namespace Papers.arxiv_1902_03223

public section

open Matrix
open scoped Matrix.Norms.L2Operator

/-- A coordinate frame selected by an embedding of its column indices. -/
def coordinateFrame {p k : ℕ} (e : Fin k ↪ Fin p) : Matrix (Fin p) (Fin k) ℝ :=
  fun i j ↦ (Pi.single (e j) 1 : Fin p → ℝ) i

theorem coordinateFrame_apply {p k : ℕ} (e : Fin k ↪ Fin p) (i : Fin p) (j : Fin k) :
    coordinateFrame e i j = (Pi.single (e j) 1 : Fin p → ℝ) i := by rfl

/-- Replace one frame column by `c eₐ + g e_b`, where `b` is an unused coordinate. -/
def rotatedCoordinateFrame {p k : ℕ} (e : Fin k ↪ Fin p) (a : Fin k)
    (b : Fin p) (c g : ℝ) : Matrix (Fin p) (Fin k) ℝ :=
  fun i j ↦ if j = a then
    (Pi.single (e a) c : Fin p → ℝ) i + (Pi.single b g : Fin p → ℝ) i
    else coordinateFrame e i j

theorem rotatedCoordinateFrame_apply {p k : ℕ} (e : Fin k ↪ Fin p) (a : Fin k)
    (b : Fin p) (c g : ℝ) (i : Fin p) (j : Fin k) :
    rotatedCoordinateFrame e a b c g i j =
      if j = a then
        (Pi.single (e a) c : Fin p → ℝ) i + (Pi.single b g : Fin p → ℝ) i
      else coordinateFrame e i j := by rfl

/-- The coordinate frame has orthonormal columns. -/
theorem coordinateFrame_isOrthonormalCols {p k : ℕ} (e : Fin k ↪ Fin p) :
    (coordinateFrame e).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext i j
  -- The Gram entry is the dot product of two unchanged coordinate columns.
  change (Pi.single (e i) (1 : ℝ)) ⬝ᵥ Pi.single (e j) 1 = (1 : Matrix _ _ ℝ) i j
  simp [Pi.single_apply, Matrix.one_apply, e.injective.eq_iff, eq_comm]

/-- A unit rotation into a coordinate outside the frame preserves orthonormal columns. -/
theorem rotatedCoordinateFrame_isOrthonormalCols {p k : ℕ} (e : Fin k ↪ Fin p)
    (a : Fin k) (b : Fin p) (houtside : ∀ j, e j ≠ b) (c g : ℝ)
    (hunit : c ^ 2 + g ^ 2 = 1) :
    (rotatedCoordinateFrame e a b c g).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext i j
  -- Expand the Gram entry into its two column functions.
  change ((fun l ↦ rotatedCoordinateFrame e a b c g l i) ⬝ᵥ
    (fun l ↦ rotatedCoordinateFrame e a b c g l j)) = (1 : Matrix _ _ ℝ) i j
  by_cases hi : i = a <;> by_cases hj : j = a
  · subst i
    subst j
    simp only [rotatedCoordinateFrame, ite_true, Matrix.one_apply_eq]
    -- The rotated column is supported on the selected coordinate plane.
    change ((Pi.single (e a) c : Fin p → ℝ) + Pi.single b g) ⬝ᵥ
      ((Pi.single (e a) c : Fin p → ℝ) + Pi.single b g) = 1
    simp only [add_dotProduct, dotProduct_add, single_dotProduct]
    simp [houtside, Ne.symm (houtside a)]
    nlinarith [hunit]
  · subst i
    simp only [rotatedCoordinateFrame, ite_true, ite_eq_right hj]
    -- The rotated column is supported on the selected coordinate plane.
    change ((Pi.single (e a) c : Fin p → ℝ) + Pi.single b g) ⬝ᵥ
      Pi.single (e j) 1 = (1 : Matrix _ _ ℝ) a j
    rw [add_dotProduct, single_dotProduct, single_dotProduct]
    simp [e.injective.eq_iff, Ne.symm (houtside j), Ne.symm hj]
  · subst j
    simp only [rotatedCoordinateFrame, ite_true, ite_eq_right hi]
    -- Express the unchanged coordinate column and rotated column explicitly.
    change (Pi.single (e i) 1 : Fin p → ℝ) ⬝ᵥ
      ((Pi.single (e a) c : Fin p → ℝ) + Pi.single b g) = (1 : Matrix _ _ ℝ) i a
    rw [dotProduct_add, dotProduct_single, dotProduct_single]
    simp [e.injective.eq_iff, Ne.symm (houtside i), hi]
  · simp only [rotatedCoordinateFrame, ite_eq_right hi, ite_eq_right hj]
    -- The Gram entry is the dot product of two unchanged coordinate columns.
    change (Pi.single (e i) (1 : ℝ)) ⬝ᵥ Pi.single (e j) 1 = (1 : Matrix _ _ ℝ) i j
    simp [Pi.single_apply, Matrix.one_apply, e.injective.eq_iff, eq_comm]

/-- The four nonzero entries of the difference of the two rank-one projectors. -/
def planeProjectorDifference {p : ℕ} (a b : Fin p) (c g : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.single a a (g ^ 2) + Matrix.single a b (-c * g) +
    Matrix.single b a (-c * g) + Matrix.single b b (-g ^ 2)

/-- The coordinate-plane projector is the diagonal indicator of its two coordinates. -/
def coordinatePlaneProjector {p : ℕ} (a b : Fin p) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.diagonal (fun i ↦ if i = a ∨ i = b then 1 else 0)

/-- The explicit projector difference is self-adjoint. -/
theorem planeProjectorDifference_isSelfAdjoint {p : ℕ} (a b : Fin p) (c g : ℝ) :
    IsSelfAdjoint (planeProjectorDifference a b c g) := by
  -- The matrix star operation is conjugate transpose.
  change (planeProjectorDifference a b c g).conjTranspose = _
  simp only [planeProjectorDifference, Matrix.conjTranspose_add, Matrix.conjTranspose_single,
    star_trivial]
  abel

/-- Squaring the two-plane projector difference gives `g²` times the plane projector. -/
theorem planeProjectorDifference_sq {p : ℕ} (a b : Fin p) (hab : a ≠ b)
    (c g : ℝ) (hunit : c ^ 2 + g ^ 2 = 1) :
    planeProjectorDifference a b c g * planeProjectorDifference a b c g =
      g ^ 2 • coordinatePlaneProjector a b := by
  have hpoly : c ^ 2 * g ^ 2 + g ^ 4 = g ^ 2 := by
    calc
      _ = g ^ 2 * (c ^ 2 + g ^ 2) := by ring
      _ = _ := by rw [hunit]; ring
  simp only [planeProjectorDifference, mul_add, add_mul,
    Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hab,
    Matrix.single_mul_single_of_ne _ _ _ _ hab.symm, zero_add, add_zero]
  ext i j
  by_cases hia : i = a <;> by_cases hib : i = b <;>
    by_cases hja : j = a <;> by_cases hjb : j = b
  all_goals subst_vars
  all_goals have hba := hab.symm
  all_goals simp_all only [ne_eq, not_true_eq_false, not_false_eq_true, neg_mul, mul_neg, neg_neg,
    Matrix.add_apply, Matrix.single_apply_same, and_true, Matrix.single_apply_of_ne, add_zero,
    and_false, and_self, coordinatePlaneProjector, Matrix.smul_apply, Matrix.diagonal_apply_eq,
    or_false, ↓reduceIte, smul_eq_mul, mul_one, zero_add, Matrix.diagonal_apply_ne, mul_zero,
    Matrix.single_apply, true_and, false_and, Matrix.diagonal_apply, mul_ite, or_true, or_self,
    ite_self]
  all_goals try split_ifs
  all_goals try simp_all only [not_true_eq_false, not_false_eq_true, add_zero, not_and]
  all_goals nlinarith [hpoly]

/-- A nonempty coordinate-plane projector has operator norm exactly one. -/
theorem coordinatePlaneProjector_norm {p : ℕ} (a b : Fin p) :
    ‖coordinatePlaneProjector a b‖ = 1 := by
  rw [coordinatePlaneProjector, Matrix.l2_opNorm_diagonal]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2
    intro i
    split_ifs <;> norm_num
  · simpa using norm_le_pi_norm (fun i : Fin p ↦ if i = a ∨ i = b then (1 : ℝ) else 0) a

/-- The projector distance of the explicit one-direction rotation is its sine parameter. -/
theorem planeProjectorDifference_spectralNorm {p : ℕ} (a b : Fin p) (hab : a ≠ b)
    (c g : ℝ) (hunit : c ^ 2 + g ^ 2 = 1) (hg : 0 ≤ g) :
    Matrix.spectralNorm (planeProjectorDifference a b c g) = g := by
  rw [Matrix.spectralNorm_eq_l2OpNorm]
  have hs : ‖planeProjectorDifference a b c g‖ ^ 2 = g ^ 2 := by
    calc
      _ = ‖star (planeProjectorDifference a b c g) * planeProjectorDifference a b c g‖ := by
        rw [CStarRing.norm_star_mul_self]
        ring
      _ = ‖planeProjectorDifference a b c g * planeProjectorDifference a b c g‖ := by
        rw [(planeProjectorDifference_isSelfAdjoint a b c g).star_eq]
      _ = ‖g ^ 2 • coordinatePlaneProjector a b‖ := by
        rw [planeProjectorDifference_sq a b hab c g hunit]
      _ = g ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg g),
          coordinatePlaneProjector_norm, mul_one]
  nlinarith [norm_nonneg (planeProjectorDifference a b c g)]

/-- All unchanged frame columns cancel, leaving the explicit two-plane projector difference. -/
theorem coordinateFrame_projector_sub_rotated {p k : ℕ} (e : Fin k ↪ Fin p)
    (a : Fin k) (b : Fin p) (houtside : ∀ j, e j ≠ b) (c g : ℝ)
    (hunit : c ^ 2 + g ^ 2 = 1) :
    coordinateFrame e * (coordinateFrame e)ᵀ -
      rotatedCoordinateFrame e a b c g * (rotatedCoordinateFrame e a b c g)ᵀ =
      planeProjectorDifference (e a) b c g := by
  have hab := houtside a
  have hba := hab.symm
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single a]
  · by_cases hia : i = e a <;> by_cases hib : i = b <;>
      by_cases hja : j = e a <;> by_cases hjb : j = b
    all_goals subst_vars
    all_goals simp_all only [ne_eq, EmbeddingLike.apply_eq_iff_eq, forall_eq, not_false_eq_true,
      coordinateFrame, Pi.single_eq_same, mul_one, rotatedCoordinateFrame, ↓reduceIte,
      Pi.single_eq_of_ne, add_zero, planeProjectorDifference, neg_mul, Matrix.add_apply,
      Matrix.single_apply_same, and_false, Matrix.single_apply_of_ne, and_true, and_self, mul_zero,
      zero_add, zero_sub, sub_self, Matrix.single_apply, true_and, false_and, not_true_eq_false,
      neg_inj, zero_mul]
    all_goals try split_ifs
    all_goals try simp_all only [not_true_eq_false, not_false_eq_true, add_zero, not_and]
    all_goals nlinarith [hunit]
  · intro l _ hla
    simp [rotatedCoordinateFrame, hla]
  · simp

/-- The two frame projectors have exactly the selected separation. -/
theorem coordinateFrame_projector_distance {p k : ℕ} (e : Fin k ↪ Fin p)
    (a : Fin k) (b : Fin p) (houtside : ∀ j, e j ≠ b) (c g : ℝ)
    (hunit : c ^ 2 + g ^ 2 = 1) (hg : 0 ≤ g) :
    Matrix.spectralNorm (coordinateFrame e * (coordinateFrame e)ᵀ -
      rotatedCoordinateFrame e a b c g * (rotatedCoordinateFrame e a b c g)ᵀ) = g := by
  rw [coordinateFrame_projector_sub_rotated e a b houtside c g hunit]
  exact planeProjectorDifference_spectralNorm (e a) b (houtside a) c g hunit hg

/-- The projector difference annihilates any vector vanishing on the rotated plane. -/
theorem planeProjectorDifference_mulVec_eq_zero {p : ℕ} (a b : Fin p) (c g : ℝ)
    (z : Fin p → ℝ) (ha : z a = 0) (hb : z b = 0) :
    planeProjectorDifference a b c g *ᵥ z = 0 := by
  simp [planeProjectorDifference, Matrix.add_mulVec, Matrix.single_mulVec_eq, ha, hb]

/-- The actual frame projectors agree on the common zero-coordinate event. -/
theorem coordinateFrame_projector_mulVec_eq {p k : ℕ} (e : Fin k ↪ Fin p)
    (a : Fin k) (b : Fin p) (houtside : ∀ j, e j ≠ b) (c g : ℝ)
    (hunit : c ^ 2 + g ^ 2 = 1) (z : Fin p → ℝ) (ha : z (e a) = 0) (hb : z b = 0) :
    (coordinateFrame e * (coordinateFrame e)ᵀ) *ᵥ z =
      (rotatedCoordinateFrame e a b c g * (rotatedCoordinateFrame e a b c g)ᵀ) *ᵥ z := by
  apply sub_eq_zero.mp
  rw [← Matrix.sub_mulVec, coordinateFrame_projector_sub_rotated e a b houtside c g hunit]
  exact planeProjectorDifference_mulVec_eq_zero (e a) b c g z ha hb

end

end Papers.arxiv_1902_03223
