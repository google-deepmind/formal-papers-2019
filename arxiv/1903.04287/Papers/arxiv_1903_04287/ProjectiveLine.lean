module

public import PaperLib.Combinatorics.Configuration.AffinePlane
public import PaperLib.LinearAlgebra.Matrix.LowerTriangularSubring
public import Mathlib.LinearAlgebra.Unimodular

import Mathlib.Tactic.LinearCombination

/-!
# Projective Lines over Lower-Triangular Matrix Rings and Slope–Intercept Plane Bridges

This module formalizes Section 2 (`Preliminaries`), Remark 1, Definition 1, and the general
$T_n(q)$ projective-line cardinality and outlier theorems from Edyta Bartnicka and Metod Saniga,
*Affine and Projective Planes Linked with Projective Lines over Certain Rings of Lower Triangular
Matrices* (`arXiv:1903.04287v2`), under standard Lean axioms, together with ergonomic `Fin 2` /
`Fin 3` lower-triangular constructors and reusable slope–intercept affine and projective
coordinatization bridges.

## Main declarations
* **Lower-triangular carriers and `Fin 2` / `Fin 3` builders**:
  `TernionRing`, `mkLower2`, `mkLower2_def`,
  `mkLower2_apply_00`..`mkLower2_apply_11`, `eq_mkLower2`,
  `mkLower2_inj`, `mkLower2_zero`, `mkLower2_one`, `mkLower2_add`,
  `mkLower2_neg`, `mkLower2_sub`, `mkLower2_mul`,
  `isUnit_mkLower2_iff`, `mem_jacobson_mkLower2_iff`, and the `mkLower3`
  family.
* **Left cyclic submodules and freeness**:
  `cyclicSubmodule`, `cyclicSubmodule_def`, `mem_cyclicSubmodule_iff`,
  `self_mem_cyclicSubmodule`, `cyclicSubmodule_le_iff`,
  `cyclicSubmodule_unit_mul`, `IsFreeCyclicSubmodule`,
  `isFreeCyclicSubmodule_def`, `isFreeCyclicSubmodule_iff`,
  `sum_range_add_one`, `cyclicSubmoduleLinearEquiv`,
  `isFreeCyclicSubmodule_tfae`, `cyclicSubmodule_eq_iff_of_isFreeCyclicSubmodule`,
  `card_generators_of_isFreeCyclicSubmodule`.
* **Unimodular pairs, projective line, and outliers**:
  `IsUnimodularPair`, `isUnimodularPair_def`, `isUnimodularPair_iff`,
  `isUnimodularPair_iff_exists_left_comb`, `isUnimodularPair_iff_isUnimodular`,
  `IsUnimodularPair.eq_zero_of_mul_eq_zero`, `IsUnimodularPair.isFreeCyclicSubmodule`,
  `IsUnimodularPair.unit_mul_iff`, `cyclicSubmodule_eq_iff_of_isUnimodularPair`,
  `diag_proportional_of_cyclicSubmodule_eq`, `LowerTriangularProjectiveLine`,
  `LowerTriangularProjectiveLine.mkPoint`,
  `LowerTriangularProjectiveLine.mkPoint_eq_mkPoint_iff`,
  `card_lowerTriangularProjectiveLine`, `IsOutlier`, `isOutlier_def`,
  `isOutlier_iff`, `IsOutlier.not_isUnimodularPair`, `not_isOutlier_zero`,
  `IsFreeCyclicSubmodule.isOutlier_iff_not_isUnimodularPair`,
  `IsFreeCyclicSubmodule.exists_isOutlier_iff_exists_not_isUnimodularPair`.
* **Concrete `ZMod 2` intended-domain and sharpness witnesses**:
  `card_lowerTriangularProjectiveLine_two_zmodTwo`,
  `card_lowerTriangularProjectiveLine_three_zmodTwo`,
  `exists_isFreeCyclicSubmodule_isOutlier_zmodTwo`,
  `not_isOutlier_zero_two_zmodTwo`.
* **Slope–intercept affine and projective coordinatization bridges**:
  `slopeInterceptLineEquiv`, `mem_slopeInterceptLineEquiv_inl`,
  `mem_slopeInterceptLineEquiv_inr`, `slopeInterceptDirectionEquiv`,
  `isoCoordAffinePlaneOfSlopeIntercept`,
  `affinePlane_of_slopeIntercept`, `affineOrder_of_slopeIntercept`,
  `isoCompletionProjectivePlaneOfSlopeIntercept`,
  `isoCompletionOfSlopeIntercept`, `projectivePlaneOfSlopeIntercept`,
  `projectiveOrder_of_slopeIntercept`.

## Source correspondence
* Source TeX (`arXiv:1903.04287`):
  * Section 2 (`Preliminaries`, lines 53–104): `TernionRing`, `cyclicSubmodule`,
    `IsFreeCyclicSubmodule`, `IsUnimodularPair`,
    `LowerTriangularProjectiveLine`.
  * Remark 1 (, lines 59–63): `sum_range_add_one`,
    `isFreeCyclicSubmodule_tfae`, `cyclicSubmodule_eq_iff_of_isFreeCyclicSubmodule`,
    `card_generators_of_isFreeCyclicSubmodule`.
  * Definition 1 & projective completion (, lines 75–104): bridged directly to
    `Configuration.AffinePlane.of_playfair`, `Configuration.Parallel`,
    `Configuration.AffinePlane.order`, `Configuration.AffinePlane.pointCount_eq`,
    `Configuration.instProjectivePlaneCompletion`, `Configuration.projectiveOrder_completion_eq`,
    and `isoCoordAffinePlaneOfSlopeIntercept` /
    `isoCompletionProjectivePlaneOfSlopeIntercept` /
    `isoCompletionOfSlopeIntercept`.
  * Bartnicka–Matraś projective-line cardinality (`\cite[Corollary 1]{graph}`, line 916):
    `card_lowerTriangularProjectiveLine` (and diagonal proportionality lines 918–919:
    `diag_proportional_of_cyclicSubmodule_eq`).
  * Outliers & Bartnicka–Matraś outlier theorem (`\cite[Theorem 1.2]{fcs}`, lines 108, 121, 603):
    `IsOutlier`, `IsFreeCyclicSubmodule.isOutlier_iff_not_isUnimodularPair`,
    `IsFreeCyclicSubmodule.exists_isOutlier_iff_exists_not_isUnimodularPair`.

## Formalization Notes
None.
-/
public section
namespace Papers.arxiv_1903_04287
section MatrixPart
open Matrix
/-! ### 1. Ternion ring and ergonomic `Fin 2` / `Fin 3` lower-triangular builders -/
section LowerBuilders
/-- The ring `T_2(R)` of `2 × 2` lower-triangular matrices over `R` (the ternion ring). -/
abbrev TernionRing (R : Type*) [Ring R] : Subring (Matrix (Fin 2) (Fin 2) R) :=
  Matrix.lowerTriangularSubring (Fin 2) R
section Fin2
variable {R : Type*} [Ring R]
/-- Construct a `2 × 2` lower-triangular matrix in `Matrix.lowerTriangularSubring (Fin 2) R`
from its three entries on and below the main diagonal. -/
@[expose] def mkLower2 (a₁₁ a₂₁ a₂₂ : R) : lowerTriangularSubring (Fin 2) R :=
  ⟨Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then a₁₁ else 0) else (if j = 0 then a₂₁ else a₂₂),
    mem_lowerTriangularSubring.mpr fun i j hij ↦ by
      have hlt : i < j := OrderDual.toDual_lt_toDual.mp hij
      fin_cases i <;> fin_cases j <;> simp_all⟩
/-- Definitional matrix underlying `mkLower2`. -/
theorem mkLower2_def (a₁₁ a₂₁ a₂₂ : R) :
    (mkLower2 a₁₁ a₂₁ a₂₂ : Matrix (Fin 2) (Fin 2) R) = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then a₁₁ else 0) else (if j = 0 then a₂₁ else a₂₂) := rfl
@[simp, grind =] theorem mkLower2_apply_00 (a₁₁ a₂₁ a₂₂ : R) :
    (mkLower2 a₁₁ a₂₁ a₂₂).1 0 0 = a₁₁ := rfl
@[simp, grind =] theorem mkLower2_apply_01 (a₁₁ a₂₁ a₂₂ : R) :
    (mkLower2 a₁₁ a₂₁ a₂₂).1 0 1 = 0 := rfl
@[simp, grind =] theorem mkLower2_apply_10 (a₁₁ a₂₁ a₂₂ : R) :
    (mkLower2 a₁₁ a₂₁ a₂₂).1 1 0 = a₂₁ := rfl
@[simp, grind =] theorem mkLower2_apply_11 (a₁₁ a₂₁ a₂₂ : R) :
    (mkLower2 a₁₁ a₂₁ a₂₂).1 1 1 = a₂₂ := rfl
/-- Every element of `Matrix.lowerTriangularSubring (Fin 2) R` is uniquely represented by
`mkLower2`. -/
theorem eq_mkLower2 (X : lowerTriangularSubring (Fin 2) R) :
    X = mkLower2 (X.1 0 0) (X.1 1 0) (X.1 1 1) := by
  ext i j; fin_cases i <;> fin_cases j
  · rfl
  · exact (mem_lowerTriangularSubring.mp X.2)
      (by decide : (OrderDual.toDual (1 : Fin 2)) < OrderDual.toDual (0 : Fin 2))
  · rfl
  · rfl
@[simp, grind =] theorem mkLower2_inj {a₁₁ a₂₁ a₂₂ b₁₁ b₂₁ b₂₂ : R} :
    mkLower2 a₁₁ a₂₁ a₂₂ = mkLower2 b₁₁ b₂₁ b₂₂ ↔ a₁₁ = b₁₁ ∧ a₂₁ = b₂₁ ∧ a₂₂ = b₂₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨h₁, h₂, h₃⟩ ↦ by subst h₁ h₂ h₃; rfl⟩
  · exact congrFun (congrFun (congrArg Subtype.val h) 0) 0
  · exact congrFun (congrFun (congrArg Subtype.val h) 1) 0
  · exact congrFun (congrFun (congrArg Subtype.val h) 1) 1
private lemma mkLower2_ext {X Y : lowerTriangularSubring (Fin 2) R}
    (h00 : X.1 0 0 = Y.1 0 0) (h10 : X.1 1 0 = Y.1 1 0) (h11 : X.1 1 1 = Y.1 1 1) : X = Y := by
  rw [eq_mkLower2 X, eq_mkLower2 Y, mkLower2_inj]; exact ⟨h00, h10, h11⟩
@[simp] theorem mkLower2_zero : mkLower2 (0 : R) 0 0 = 0 := by apply mkLower2_ext <;> simp
@[simp] theorem mkLower2_one : mkLower2 (1 : R) 0 1 = 1 := by apply mkLower2_ext <;> simp

@[simp] theorem mkLower2_add (a₁₁ a₂₁ a₂₂ b₁₁ b₂₁ b₂₂ : R) :
    mkLower2 a₁₁ a₂₁ a₂₂ + mkLower2 b₁₁ b₂₁ b₂₂ =
      mkLower2 (a₁₁ + b₁₁) (a₂₁ + b₂₁) (a₂₂ + b₂₂) := by apply mkLower2_ext <;> simp

@[simp] theorem mkLower2_neg (a₁₁ a₂₁ a₂₂ : R) :
    -mkLower2 a₁₁ a₂₁ a₂₂ = mkLower2 (-a₁₁) (-a₂₁) (-a₂₂) := by apply mkLower2_ext <;> simp

@[simp] theorem mkLower2_sub (a₁₁ a₂₁ a₂₂ b₁₁ b₂₁ b₂₂ : R) :
    mkLower2 a₁₁ a₂₁ a₂₂ - mkLower2 b₁₁ b₂₁ b₂₂ =
      mkLower2 (a₁₁ - b₁₁) (a₂₁ - b₂₁) (a₂₂ - b₂₂) := by apply mkLower2_ext <;> simp

@[simp] theorem mkLower2_mul (a₁₁ a₂₁ a₂₂ b₁₁ b₂₁ b₂₂ : R) :
    mkLower2 a₁₁ a₂₁ a₂₂ * mkLower2 b₁₁ b₂₁ b₂₂ =
      mkLower2 (a₁₁ * b₁₁) (a₂₁ * b₁₁ + a₂₂ * b₂₁) (a₂₂ * b₂₂) := by
  apply mkLower2_ext <;> simp [Subring.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem isUnit_mkLower2_iff {a₁₁ a₂₁ a₂₂ : R} :
    IsUnit (mkLower2 a₁₁ a₂₁ a₂₂) ↔ IsUnit a₁₁ ∧ IsUnit a₂₂ := by
  rw [isUnit_lowerTriangularSubring_iff, Fin.forall_fin_two]; simp

/-- Membership of `mkLower2 a₁₁ a₂₁ a₂₂` in the Jacobson radical over a division ring. -/
@[simp] theorem mem_jacobson_mkLower2_iff {F : Type*} [DivisionRing F] {a₁₁ a₂₁ a₂₂ : F} :
    mkLower2 a₁₁ a₂₁ a₂₂ ∈ Ring.jacobson (lowerTriangularSubring (Fin 2) F) ↔
      a₁₁ = 0 ∧ a₂₂ = 0 := by
  rw [jacobson_lowerTriangularSubring_eq_strictLowerIdeal, mem_strictLowerIdeal_iff,
    Fin.forall_fin_two]; simp

end Fin2

section Fin3

variable {R : Type*} [Ring R]

/-- Construct a `3 × 3` lower-triangular matrix in `Matrix.lowerTriangularSubring (Fin 3) R`
from its six entries on and below the main diagonal. -/
@[expose] def mkLower3 (a₁₁ a₂₁ a₂₂ a₃₁ a₃₂ a₃₃ : R) : lowerTriangularSubring (Fin 3) R :=
  ⟨Matrix.of fun i j : Fin 3 ↦
      if i = 0 then (if j = 0 then a₁₁ else 0)
      else if i = 1 then (if j = 0 then a₂₁ else if j = 1 then a₂₂ else 0)
      else (if j = 0 then a₃₁ else if j = 1 then a₃₂ else a₃₃),
    mem_lowerTriangularSubring.mpr fun i j hij ↦ by
      have hlt : i < j := OrderDual.toDual_lt_toDual.mp hij
      fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Definitional matrix underlying `mkLower3`. -/
theorem mkLower3_def (a₁₁ a₂₁ a₂₂ a₃₁ a₃₂ a₃₃ : R) :
    (mkLower3 a₁₁ a₂₁ a₂₂ a₃₁ a₃₂ a₃₃ : Matrix (Fin 3) (Fin 3) R) =
      Matrix.of fun i j : Fin 3 ↦
        if i = 0 then (if j = 0 then a₁₁ else 0)
        else if i = 1 then (if j = 0 then a₂₁ else if j = 1 then a₂₂ else 0)
        else (if j = 0 then a₃₁ else if j = 1 then a₃₂ else a₃₃) := rfl

@[simp, grind =] theorem mkLower3_apply_00 (a₁₁ a₂₁ a₂₂ a₃₁ a₃₂ a₃₃ : R) :
    (mkLower3 a₁₁ a₂₁ a₂₂ a₃₁ a₃₂ a₃₃).1 0 0 = a₁₁ := rfl
@[simp, grind =] theorem mkLower3_apply_01 (a₁₁ a₂₁ a₂₂ a₃₁ a₃₂ a₃₃ : R) :
    (mkLower3 a₁₁ a₂₁ a₂₂ a₃₁ a₃₂ a₃₃).1 0 1 = 0 := rfl
@[simp, grind =] theorem mkLower3_apply_02 (a₁₁ a₂₁ a₂₂ a₃₁ a₃₂ a₃₃ : R) :
    (mkLower3 a₁₁ a₂₁ a₂₂ a₃₁ a₃₂ a₃₃).1 0 2 = 0 := rfl
@[simp, grind =] theorem mkLower3_apply_10 (a₁₁ a₂₁ a₂₂ a₃₁ a₃₂ a₃₃ : R) :
    (mkLower3 a₁₁ a₂₁ a₂₂ a₃₁ a₃₂ a₃₃).1 1 0 = a₂₁ := rfl
@[simp, grind =] theorem mkLower3_apply_11 (a₁₁ a₂₁ a₂₂ a₃₁ a₃₂ a₃₃ : R) :
    (mkLower3 a₁₁ a₂₁ a₂₂ a₃₁ a₃₂ a₃₃).1 1 1 = a₂₂ := rfl
@[simp, grind =] theorem mkLower3_apply_12 (a₁₁ a₂₁ a₂₂ a₃₁ a₃₂ a₃₃ : R) :
    (mkLower3 a₁₁ a₂₁ a₂₂ a₃₁ a₃₂ a₃₃).1 1 2 = 0 := rfl
@[simp, grind =] theorem mkLower3_apply_20 (a₁₁ a₂₁ a₂₂ a₃₁ a₃₂ a₃₃ : R) :
    (mkLower3 a₁₁ a₂₁ a₂₂ a₃₁ a₃₂ a₃₃).1 2 0 = a₃₁ := rfl
@[simp, grind =] theorem mkLower3_apply_21 (a₁₁ a₂₁ a₂₂ a₃₁ a₃₂ a₃₃ : R) :
    (mkLower3 a₁₁ a₂₁ a₂₂ a₃₁ a₃₂ a₃₃).1 2 1 = a₃₂ := rfl
@[simp, grind =] theorem mkLower3_apply_22 (a₁₁ a₂₁ a₂₂ a₃₁ a₃₂ a₃₃ : R) :
    (mkLower3 a₁₁ a₂₁ a₂₂ a₃₁ a₃₂ a₃₃).1 2 2 = a₃₃ := rfl

/-- Every element of `Matrix.lowerTriangularSubring (Fin 3) R` is uniquely represented by
`mkLower3`. -/
theorem eq_mkLower3 (X : lowerTriangularSubring (Fin 3) R) :
    X = mkLower3 (X.1 0 0) (X.1 1 0) (X.1 1 1) (X.1 2 0) (X.1 2 1) (X.1 2 2) := by
  have hX := mem_lowerTriangularSubring.mp X.2
  ext i j; fin_cases i <;> fin_cases j
  · rfl
  · exact hX (by decide : (OrderDual.toDual (1 : Fin 3)) < OrderDual.toDual (0 : Fin 3))
  · exact hX (by decide : (OrderDual.toDual (2 : Fin 3)) < OrderDual.toDual (0 : Fin 3))
  · rfl
  · rfl
  · exact hX (by decide : (OrderDual.toDual (2 : Fin 3)) < OrderDual.toDual (1 : Fin 3))
  · rfl
  · rfl
  · rfl

@[simp, grind =] theorem mkLower3_inj {a₁₁ a₂₁ a₂₂ a₃₁ a₃₂ a₃₃ b₁₁ b₂₁ b₂₂ b₃₁ b₃₂ b₃₃ : R} :
    mkLower3 a₁₁ a₂₁ a₂₂ a₃₁ a₃₂ a₃₃ = mkLower3 b₁₁ b₂₁ b₂₂ b₃₁ b₃₂ b₃₃ ↔
      a₁₁ = b₁₁ ∧ a₂₁ = b₂₁ ∧ a₂₂ = b₂₂ ∧ a₃₁ = b₃₁ ∧ a₃₂ = b₃₂ ∧ a₃₃ = b₃₃ := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ ↦ by subst h₁ h₂ h₃ h₄ h₅ h₆; rfl⟩
  · exact congrFun (congrFun (congrArg Subtype.val h) 0) 0
  · exact congrFun (congrFun (congrArg Subtype.val h) 1) 0
  · exact congrFun (congrFun (congrArg Subtype.val h) 1) 1
  · exact congrFun (congrFun (congrArg Subtype.val h) 2) 0
  · exact congrFun (congrFun (congrArg Subtype.val h) 2) 1
  · exact congrFun (congrFun (congrArg Subtype.val h) 2) 2

private lemma mkLower3_ext {X Y : lowerTriangularSubring (Fin 3) R}
    (h00 : X.1 0 0 = Y.1 0 0) (h10 : X.1 1 0 = Y.1 1 0) (h11 : X.1 1 1 = Y.1 1 1)
    (h20 : X.1 2 0 = Y.1 2 0) (h21 : X.1 2 1 = Y.1 2 1) (h22 : X.1 2 2 = Y.1 2 2) : X = Y := by
  rw [eq_mkLower3 X, eq_mkLower3 Y, mkLower3_inj]; exact ⟨h00, h10, h11, h20, h21, h22⟩

@[simp] theorem mkLower3_zero : mkLower3 (0 : R) 0 0 0 0 0 = 0 := by apply mkLower3_ext <;> simp
@[simp] theorem mkLower3_one : mkLower3 (1 : R) 0 1 0 0 1 = 1 := by apply mkLower3_ext <;> simp

@[simp] theorem mkLower3_add (a₁₁ a₂₁ a₂₂ a₃₁ a₃₂ a₃₃ b₁₁ b₂₁ b₂₂ b₃₁ b₃₂ b₃₃ : R) :
    mkLower3 a₁₁ a₂₁ a₂₂ a₃₁ a₃₂ a₃₃ + mkLower3 b₁₁ b₂₁ b₂₂ b₃₁ b₃₂ b₃₃ =
      mkLower3 (a₁₁ + b₁₁) (a₂₁ + b₂₁) (a₂₂ + b₂₂) (a₃₁ + b₃₁) (a₃₂ + b₃₂) (a₃₃ + b₃₃) := by
  apply mkLower3_ext <;> simp

@[simp] theorem mkLower3_neg (a₁₁ a₂₁ a₂₂ a₃₁ a₃₂ a₃₃ : R) :
    -mkLower3 a₁₁ a₂₁ a₂₂ a₃₁ a₃₂ a₃₃ = mkLower3 (-a₁₁) (-a₂₁) (-a₂₂) (-a₃₁) (-a₃₂) (-a₃₃) := by
  apply mkLower3_ext <;> simp

@[simp] theorem mkLower3_sub (a₁₁ a₂₁ a₂₂ a₃₁ a₃₂ a₃₃ b₁₁ b₂₁ b₂₂ b₃₁ b₃₂ b₃₃ : R) :
    mkLower3 a₁₁ a₂₁ a₂₂ a₃₁ a₃₂ a₃₃ - mkLower3 b₁₁ b₂₁ b₂₂ b₃₁ b₃₂ b₃₃ =
      mkLower3 (a₁₁ - b₁₁) (a₂₁ - b₂₁) (a₂₂ - b₂₂) (a₃₁ - b₃₁) (a₃₂ - b₃₂) (a₃₃ - b₃₃) := by
  apply mkLower3_ext <;> simp

@[simp] theorem mkLower3_mul (a₁₁ a₂₁ a₂₂ a₃₁ a₃₂ a₃₃ b₁₁ b₂₁ b₂₂ b₃₁ b₃₂ b₃₃ : R) :
    mkLower3 a₁₁ a₂₁ a₂₂ a₃₁ a₃₂ a₃₃ * mkLower3 b₁₁ b₂₁ b₂₂ b₃₁ b₃₂ b₃₃ =
      mkLower3 (a₁₁ * b₁₁) (a₂₁ * b₁₁ + a₂₂ * b₂₁) (a₂₂ * b₂₂)
        (a₃₁ * b₁₁ + a₃₂ * b₂₁ + a₃₃ * b₃₁) (a₃₂ * b₂₂ + a₃₃ * b₃₂) (a₃₃ * b₃₃) := by
  apply mkLower3_ext <;> simp [Subring.coe_mul, Matrix.mul_apply, Fin.sum_univ_three, add_assoc]

private lemma forall_fin_three_iff (P : Fin 3 → Prop) : (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

@[simp] theorem isUnit_mkLower3_iff {a₁₁ a₂₁ a₂₂ a₃₁ a₃₂ a₃₃ : R} :
    IsUnit (mkLower3 a₁₁ a₂₁ a₂₂ a₃₁ a₃₂ a₃₃) ↔ IsUnit a₁₁ ∧ IsUnit a₂₂ ∧ IsUnit a₃₃ := by
  rw [isUnit_lowerTriangularSubring_iff, forall_fin_three_iff]; simp

/-- Membership of `mkLower3 a₁₁ a₂₁ a₂₂ a₃₁ a₃₂ a₃₃` in the Jacobson radical over a
division ring. -/
@[simp] theorem mem_jacobson_mkLower3_iff {F : Type*} [DivisionRing F]
    {a₁₁ a₂₁ a₂₂ a₃₁ a₃₂ a₃₃ : F} :
    mkLower3 a₁₁ a₂₁ a₂₂ a₃₁ a₃₂ a₃₃ ∈ Ring.jacobson (lowerTriangularSubring (Fin 3) F) ↔
      a₁₁ = 0 ∧ a₂₂ = 0 ∧ a₃₃ = 0 := by
  rw [jacobson_lowerTriangularSubring_eq_strictLowerIdeal, mem_strictLowerIdeal_iff,
    forall_fin_three_iff]; simp

end Fin3

end LowerBuilders

/-! ### 2. Left cyclic submodules, freeness, and generator counts -/

section CyclicSubmodules

section RingBase

variable {n : ℕ} {R : Type*} [Ring R]

/-- The left cyclic `lowerTriangularSubring (Fin n) R`-submodule generated by `(X, Y)` inside the
free rank-two left module `T_n(R) × T_n(R)`. -/
@[expose] def cyclicSubmodule (X Y : lowerTriangularSubring (Fin n) R) :
    Submodule (lowerTriangularSubring (Fin n) R)
      (lowerTriangularSubring (Fin n) R × lowerTriangularSubring (Fin n) R) :=
  Submodule.span (lowerTriangularSubring (Fin n) R) {(X, Y)}

/-- Definitional unfolding of `cyclicSubmodule`. -/
theorem cyclicSubmodule_def (X Y : lowerTriangularSubring (Fin n) R) :
    cyclicSubmodule X Y = Submodule.span (lowerTriangularSubring (Fin n) R) {(X, Y)} := rfl

@[simp, grind =] theorem mem_cyclicSubmodule_iff {X Y : lowerTriangularSubring (Fin n) R}
    {p : lowerTriangularSubring (Fin n) R × lowerTriangularSubring (Fin n) R} :
    p ∈ cyclicSubmodule X Y ↔ ∃ A : lowerTriangularSubring (Fin n) R, (A * X, A * Y) = p := by
  rw [cyclicSubmodule_def, Submodule.mem_span_singleton]; rfl

/-- A generating pair `(X, Y)` always belongs to `cyclicSubmodule X Y`. -/
theorem self_mem_cyclicSubmodule (X Y : lowerTriangularSubring (Fin n) R) :
    (X, Y) ∈ cyclicSubmodule X Y := mem_cyclicSubmodule_iff.mpr ⟨1, by simp⟩

/-- Inclusion `cyclicSubmodule P Q ≤ cyclicSubmodule X Y` holds if and only if `(P, Q)` is a left
multiple of `(X, Y)`. -/
theorem cyclicSubmodule_le_iff {P Q X Y : lowerTriangularSubring (Fin n) R} :
    cyclicSubmodule P Q ≤ cyclicSubmodule X Y ↔
      ∃ A : lowerTriangularSubring (Fin n) R, A * X = P ∧ A * Y = Q := by
  rw [cyclicSubmodule_def, Submodule.span_singleton_le_iff_mem, mem_cyclicSubmodule_iff]
  simp [Prod.ext_iff]

/-- Left multiplication by a unit of `lowerTriangularSubring (Fin n) R` preserves the generated
cyclic submodule. -/
theorem cyclicSubmodule_unit_mul (u : (lowerTriangularSubring (Fin n) R)ˣ)
    (X Y : lowerTriangularSubring (Fin n) R) :
    cyclicSubmodule (u.1 * X) (u.1 * Y) = cyclicSubmodule X Y :=
  le_antisymm (cyclicSubmodule_le_iff.mpr ⟨u.1, rfl, rfl⟩)
    (cyclicSubmodule_le_iff.mpr ⟨u⁻¹.1, by simp [← mul_assoc]⟩)

/-- A submodule `M` of `T_n(R) × T_n(R)` is a *free cyclic submodule* (of rank `1`) if it is
cyclic, free over `T_n(R)`, and nontrivial. -/
@[expose] def IsFreeCyclicSubmodule
    (M : Submodule (lowerTriangularSubring (Fin n) R)
      (lowerTriangularSubring (Fin n) R × lowerTriangularSubring (Fin n) R)) : Prop :=
  (∃ X Y, M = cyclicSubmodule X Y) ∧
    Module.Free (lowerTriangularSubring (Fin n) R) M ∧ Nontrivial M

/-- Definitional unfolding of `IsFreeCyclicSubmodule`. -/
theorem isFreeCyclicSubmodule_def
    (M : Submodule (lowerTriangularSubring (Fin n) R)
      (lowerTriangularSubring (Fin n) R × lowerTriangularSubring (Fin n) R)) :
    IsFreeCyclicSubmodule M = ((∃ X Y, M = cyclicSubmodule X Y) ∧
      Module.Free (lowerTriangularSubring (Fin n) R) M ∧ Nontrivial M) := rfl

/-- Characterization of `IsFreeCyclicSubmodule`. -/
theorem isFreeCyclicSubmodule_iff
    {M : Submodule (lowerTriangularSubring (Fin n) R)
      (lowerTriangularSubring (Fin n) R × lowerTriangularSubring (Fin n) R)} :
    IsFreeCyclicSubmodule M ↔ (∃ X Y, M = cyclicSubmodule X Y) ∧
      Module.Free (lowerTriangularSubring (Fin n) R) M ∧ Nontrivial M := Iff.rfl

/-- Explicit formula for the triangular sum `1 + 2 + ... + n = n * (n + 1) / 2`. -/
theorem sum_range_add_one (m : ℕ) : ∑ i ∈ Finset.range m, (i + 1) = m * (m + 1) / 2 := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, show (k + 1) * (k + 2) = k * (k + 1) + (k + 1) * 2 by ring,
      Nat.add_mul_div_right _ _ (by positivity)]

private lemma nontrivial_lowerTriangularSubring [NeZero n] [Nontrivial R] :
    Nontrivial (lowerTriangularSubring (Fin n) R) := by
  refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
  have h00 : (1 : lowerTriangularSubring (Fin n) R).1 0 0 =
      (0 : lowerTriangularSubring (Fin n) R).1 0 0 :=
    congrFun (congrFun (congrArg Subtype.val h) 0) 0
  simp at h00

private def cyclicSubmoduleSurjMap (X Y : lowerTriangularSubring (Fin n) R) :
    lowerTriangularSubring (Fin n) R →ₗ[lowerTriangularSubring (Fin n) R]
      cyclicSubmodule X Y where
  toFun A := ⟨(A * X, A * Y), mem_cyclicSubmodule_iff.mpr ⟨A, rfl⟩⟩
  map_add' A B := Subtype.ext (Prod.ext (add_mul A B X) (add_mul A B Y))
  map_smul' A B := Subtype.ext (Prod.ext (mul_assoc A B X) (mul_assoc A B Y))

private lemma cyclicSubmoduleSurjMap_surjective (X Y : lowerTriangularSubring (Fin n) R) :
    Function.Surjective (cyclicSubmoduleSurjMap X Y) := by
  rintro ⟨p, hp⟩; obtain ⟨A, rfl⟩ := mem_cyclicSubmodule_iff.mp hp; exact ⟨A, rfl⟩

/-- If `(A * X, A * Y) = (0, 0)` implies `A = 0`, then `T_n(R)` is linearly equivalent to
`cyclicSubmodule X Y`. -/
noncomputable def cyclicSubmoduleLinearEquiv
    {X Y : lowerTriangularSubring (Fin n) R}
    (hfree : ∀ A : lowerTriangularSubring (Fin n) R, A * X = 0 → A * Y = 0 → A = 0) :
    lowerTriangularSubring (Fin n) R ≃ₗ[lowerTriangularSubring (Fin n) R]
      cyclicSubmodule X Y := by
  refine LinearEquiv.ofBijective (cyclicSubmoduleSurjMap X Y) ⟨fun A B hab ↦ ?_,
    cyclicSubmoduleSurjMap_surjective X Y⟩
  have hval := Prod.ext_iff.mp (congrArg Subtype.val hab)
  dsimp only [cyclicSubmoduleSurjMap, LinearMap.coe_mk, AddHom.coe_mk] at hval
  exact sub_eq_zero.mp (hfree (A - B) (by rw [sub_mul, hval.1, sub_self])
    (by rw [sub_mul, hval.2, sub_self]))

end RingBase

section FiniteFieldFree

variable {n : ℕ} [NeZero n] {F : Type*} [Field F] [Finite F]

/-- **Four-way characterization of free cyclic submodules of `T_n(F) × T_n(F)`.** Over a finite
field `F` and `n ≠ 0`, being free cyclic of rank `1`, linear equivalence to `T_n(F)`, trivial
left-annihilator, and having cardinality `|F| ^ (n * (n + 1) / 2)` are all equivalent. -/
theorem isFreeCyclicSubmodule_tfae (X Y : lowerTriangularSubring (Fin n) F) :
    List.TFAE [
      IsFreeCyclicSubmodule (cyclicSubmodule X Y),
      Nonempty (lowerTriangularSubring (Fin n) F ≃ₗ[lowerTriangularSubring (Fin n) F]
        cyclicSubmodule X Y),
      (∀ A : lowerTriangularSubring (Fin n) F, A * X = 0 → A * Y = 0 → A = 0),
      Nat.card (cyclicSubmodule X Y) = Nat.card F ^ (n * (n + 1) / 2)
    ] := by
  tfae_have 1 → 4 := by
    rintro ⟨-, hfree, hnt⟩; classical
    let _ : Fintype (lowerTriangularSubring (Fin n) F) := Fintype.ofFinite _
    have hfin : Finite (cyclicSubmodule X Y) :=
      Finite.of_surjective _ (cyclicSubmoduleSurjMap_surjective X Y)
    let _ : Fintype (cyclicSubmodule X Y) := Fintype.ofFinite _
    have hle₁ : Nat.card (cyclicSubmodule X Y) ≤ Nat.card (lowerTriangularSubring (Fin n) F) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_surjective _ (cyclicSubmoduleSurjMap_surjective X Y)
    let b := Module.Free.chooseBasis (lowerTriangularSubring (Fin n) F) (cyclicSubmodule X Y)
    have hne_idx : Nonempty (Module.Free.ChooseBasisIndex (lowerTriangularSubring (Fin n) F)
        (cyclicSubmodule X Y)) := by
      by_contra hempty; rw [not_nonempty_iff] at hempty
      have hsub : Subsingleton (cyclicSubmodule X Y) :=
        ⟨fun x y ↦ b.repr.injective (by ext i; exact False.elim (hempty.false i))⟩
      exact false_of_nontrivial_of_subsingleton (cyclicSubmodule X Y)
    obtain ⟨i₀⟩ := hne_idx
    let ψ : lowerTriangularSubring (Fin n) F → cyclicSubmodule X Y := fun t ↦ t • b i₀
    have hψ_inj : Function.Injective ψ := fun t₁ t₂ ht ↦ by
      simpa [ψ, map_smul, Finsupp.smul_apply, b.repr_self, smul_eq_mul] using
        congrArg (fun z ↦ b.repr z i₀) ht
    have hle₂ : Nat.card (lowerTriangularSubring (Fin n) F) ≤ Nat.card (cyclicSubmodule X Y) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective ψ hψ_inj
    exact (le_antisymm hle₁ hle₂).trans (card_lowerTriangularSubring n F)
  tfae_have 4 → 3 := by
    intro hcard A hAX hAY
    let _ : Fintype (lowerTriangularSubring (Fin n) F) := Fintype.ofFinite _
    have hfin : Finite (cyclicSubmodule X Y) :=
      Finite.of_surjective _ (cyclicSubmoduleSurjMap_surjective X Y)
    let _ : Fintype (cyclicSubmodule X Y) := Fintype.ofFinite _
    have hfc : Fintype.card (lowerTriangularSubring (Fin n) F) =
        Fintype.card (cyclicSubmodule X Y) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard,
        card_lowerTriangularSubring n F]
    have hbij := (Fintype.bijective_iff_surjective_and_card (cyclicSubmoduleSurjMap X Y)).mpr
      ⟨cyclicSubmoduleSurjMap_surjective X Y, hfc⟩
    exact hbij.1 (Subtype.ext (by change (A * X, A * Y) = (0 * X, 0 * Y); simp [hAX, hAY]))
  tfae_have 3 → 2 := fun h ↦ ⟨cyclicSubmoduleLinearEquiv h⟩
  tfae_have 2 → 1 := by
    rintro ⟨e⟩
    exact ⟨⟨X, Y, rfl⟩, Module.Free.of_equiv e,
      @Equiv.nontrivial _ _ e.symm.toEquiv nontrivial_lowerTriangularSubring⟩
  tfae_finish

/-- A cyclic submodule is free if and only if its left annihilator in `T_n(F)` is trivial. -/
theorem isFreeCyclicSubmodule_iff_forall_mul_eq_zero (X Y : lowerTriangularSubring (Fin n) F) :
    IsFreeCyclicSubmodule (cyclicSubmodule X Y) ↔
      ∀ A : lowerTriangularSubring (Fin n) F, A * X = 0 → A * Y = 0 → A = 0 :=
  (isFreeCyclicSubmodule_tfae X Y).out 1 3

/-- A cyclic submodule is free if and only if its cardinality equals `|F| ^ (n * (n + 1) / 2)`. -/
theorem isFreeCyclicSubmodule_iff_card (X Y : lowerTriangularSubring (Fin n) F) :
    IsFreeCyclicSubmodule (cyclicSubmodule X Y) ↔
      Nat.card (cyclicSubmodule X Y) = Nat.card F ^ (n * (n + 1) / 2) :=
  (isFreeCyclicSubmodule_tfae X Y).out 1 4

/-- A free cyclic submodule `T_n(F)(X, Y)` is generated by `(W, Z)` if and only if
`(W, Z) = U • (X, Y)` for some unit `U ∈ (T_n(F))ˣ`. -/
theorem cyclicSubmodule_eq_iff_of_isFreeCyclicSubmodule
    {W Z X Y : lowerTriangularSubring (Fin n) F}
    (hfree : IsFreeCyclicSubmodule (cyclicSubmodule X Y)) :
    cyclicSubmodule W Z = cyclicSubmodule X Y ↔
      ∃ u : (lowerTriangularSubring (Fin n) F)ˣ, W = u.1 * X ∧ Z = u.1 * Y := by
  refine ⟨fun heq ↦ ?_, fun ⟨u, huW, huZ⟩ ↦ by rw [huW, huZ, cyclicSubmodule_unit_mul]⟩
  have hX := (isFreeCyclicSubmodule_iff_forall_mul_eq_zero X Y).mp hfree
  have hW := (isFreeCyclicSubmodule_iff_forall_mul_eq_zero W Z).mp (heq ▸ hfree)
  obtain ⟨U, hUX, hUY⟩ := cyclicSubmodule_le_iff.mp heq.le
  obtain ⟨V, hVW, hVZ⟩ := cyclicSubmodule_le_iff.mp heq.symm.le
  have hVU : V * U = 1 := sub_eq_zero.mp (hX (V * U - 1)
    (by rw [sub_mul, mul_assoc, hUX, hVW, one_mul, sub_self])
    (by rw [sub_mul, mul_assoc, hUY, hVZ, one_mul, sub_self]))
  have hUV : U * V = 1 := sub_eq_zero.mp (hW (U * V - 1)
    (by rw [sub_mul, mul_assoc, hVW, hUX, one_mul, sub_self])
    (by rw [sub_mul, mul_assoc, hVZ, hUY, one_mul, sub_self]))
  exact ⟨⟨U, V, hUV, hVU⟩, hUX.symm, hUY.symm⟩

/-- **Remark 1 (generator count).** Every free cyclic submodule `T_n(F)(X, Y)` has exactly
`|(T_n(F))ˣ| = (|F| - 1) ^ n * |F| ^ (n * (n - 1) / 2)` generating pairs. -/
theorem card_generators_of_isFreeCyclicSubmodule
    {X Y : lowerTriangularSubring (Fin n) F}
    (hfree : IsFreeCyclicSubmodule (cyclicSubmodule X Y)) :
    Nat.card {p : lowerTriangularSubring (Fin n) F × lowerTriangularSubring (Fin n) F //
        cyclicSubmodule p.1 p.2 = cyclicSubmodule X Y} =
      Nat.card (lowerTriangularSubring (Fin n) F)ˣ ∧
    Nat.card {p : lowerTriangularSubring (Fin n) F × lowerTriangularSubring (Fin n) F //
        cyclicSubmodule p.1 p.2 = cyclicSubmodule X Y} =
      (Nat.card F - 1) ^ n * Nat.card F ^ (n * (n - 1) / 2) := by
  classical
  have hX := (isFreeCyclicSubmodule_iff_forall_mul_eq_zero X Y).mp hfree
  let f : (lowerTriangularSubring (Fin n) F)ˣ →
      {p : lowerTriangularSubring (Fin n) F × lowerTriangularSubring (Fin n) F //
        cyclicSubmodule p.1 p.2 = cyclicSubmodule X Y} :=
    fun u ↦ ⟨(u.1 * X, u.1 * Y), cyclicSubmodule_unit_mul u X Y⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun u₁ u₂ hu ↦ ?_, fun ⟨⟨W, Z⟩, hWZ⟩ ↦ ?_⟩
    · have hpair := Prod.ext_iff.mp (congrArg Subtype.val hu)
      dsimp only [f] at hpair
      exact Units.ext (sub_eq_zero.mp (hX (u₁.1 - u₂.1)
        (by rw [sub_mul, hpair.1, sub_self]) (by rw [sub_mul, hpair.2, sub_self])))
    · obtain ⟨u, rfl, rfl⟩ := (cyclicSubmodule_eq_iff_of_isFreeCyclicSubmodule hfree).mp hWZ
      exact ⟨u, rfl⟩
  have hcard₁ : Nat.card
      {p : lowerTriangularSubring (Fin n) F × lowerTriangularSubring (Fin n) F //
        cyclicSubmodule p.1 p.2 = cyclicSubmodule X Y} =
      Nat.card (lowerTriangularSubring (Fin n) F)ˣ :=
    (Nat.card_congr (Equiv.ofBijective f hbij)).symm
  let _ : Fintype F := Fintype.ofFinite F
  have hF_units : Nat.card Fˣ = Nat.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]
  exact ⟨hcard₁, by rw [hcard₁, card_units_lowerTriangularSubring n F, hF_units]⟩

end FiniteFieldFree

end CyclicSubmodules

/-! ### 3. Unimodular pairs, projective line `ℙ(T_n(q))`, and outliers -/

section UnimodularAndProjectiveLine

section RingDefs

variable {n : ℕ} {R : Type*} [Ring R]

/-- A pair `(X, Y)` of `n × n` lower-triangular matrices is *unimodular* if at every diagonal
index `i : Fin n`, `X i i ≠ 0` or `Y i i ≠ 0`. -/
@[expose] def IsUnimodularPair (X Y : lowerTriangularSubring (Fin n) R) : Prop :=
  ∀ i : Fin n, X.1 i i ≠ 0 ∨ Y.1 i i ≠ 0

/-- Definitional unfolding of `IsUnimodularPair`. -/
theorem isUnimodularPair_def (X Y : lowerTriangularSubring (Fin n) R) :
    IsUnimodularPair X Y = ∀ i : Fin n, X.1 i i ≠ 0 ∨ Y.1 i i ≠ 0 := rfl

/-- Explicit characterization of `IsUnimodularPair`. -/
@[simp, grind =] theorem isUnimodularPair_iff {X Y : lowerTriangularSubring (Fin n) R} :
    IsUnimodularPair X Y ↔ ∀ i : Fin n, X.1 i i ≠ 0 ∨ Y.1 i i ≠ 0 := Iff.rfl

/-- Unimodularity of `(X, Y)` is invariant under left multiplication by any unit of `T_n(R)`. -/
theorem IsUnimodularPair.unit_mul_iff (u : (lowerTriangularSubring (Fin n) R)ˣ)
    {X Y : lowerTriangularSubring (Fin n) R} :
    IsUnimodularPair (u.1 * X) (u.1 * Y) ↔ IsUnimodularPair X Y := by
  have hu : ∀ i : Fin n, IsUnit (u.1.1 i i) := isUnit_lowerTriangularSubring_iff.mp u.isUnit
  have hmul_ne (i : Fin n) (r : R) : u.1.1 i i * r ≠ 0 ↔ r ≠ 0 := by
    obtain ⟨v, hv⟩ := hu i
    refine not_congr ⟨fun h ↦ ?_, fun h ↦ by rw [h, mul_zero]⟩
    calc r = 1 * r := (one_mul r).symm
      _ = (v.inv * v.val) * r := by rw [v.inv_val]
      _ = v.inv * (u.1.1 i i * r) := by rw [mul_assoc, hv]
      _ = 0 := by rw [h, mul_zero]
  simp only [isUnimodularPair_iff]
  refine forall_congr' fun i ↦ ?_
  have hX := mul_apply_diag_of_isLowerTriangular (mem_lowerTriangularSubring.mp u.1.2)
    (mem_lowerTriangularSubring.mp X.2) i
  have hY := mul_apply_diag_of_isLowerTriangular (mem_lowerTriangularSubring.mp u.1.2)
    (mem_lowerTriangularSubring.mp Y.2) i
  rw [show (u.1 * X).1 i i = u.1.1 i i * X.1 i i from hX,
    show (u.1 * Y).1 i i = u.1.1 i i * Y.1 i i from hY,
    hmul_ne i (X.1 i i), hmul_ne i (Y.1 i i)]

end RingDefs

section DivisionRingProps

variable {n : ℕ} {D : Type*} [DivisionRing D]

private lemma mul_diag_eq_of_eq {A B C : lowerTriangularSubring (Fin n) D}
    (h : A * B = C) (i : Fin n) : A.1 i i * B.1 i i = C.1 i i := by
  rw [← mul_apply_diag_of_isLowerTriangular (mem_lowerTriangularSubring.mp A.2)
    (mem_lowerTriangularSubring.mp B.2) i]
  exact congrFun (congrFun (congrArg Subtype.val h) i) i

private lemma add_mul_diag_eq {A B X Y : lowerTriangularSubring (Fin n) D} (i : Fin n) :
    (A * X + B * Y).1 i i = A.1 i i * X.1 i i + B.1 i i * Y.1 i i := by
  change (A.1 * X.1 + B.1 * Y.1) i i = _
  rw [Matrix.add_apply,
    mul_apply_diag_of_isLowerTriangular (mem_lowerTriangularSubring.mp A.2)
      (mem_lowerTriangularSubring.mp X.2) i,
    mul_apply_diag_of_isLowerTriangular (mem_lowerTriangularSubring.mp B.2)
      (mem_lowerTriangularSubring.mp Y.2) i]

private lemma diag_mul_diag_eq_one {X Y : lowerTriangularSubring (Fin n) D}
    (h : IsUnimodularPair X Y) (rightSide : Bool) :
    ∃ D₁ D₂ : lowerTriangularSubring (Fin n) D,
      IsUnit (if rightSide then X * D₁ + Y * D₂ else D₁ * X + D₂ * Y) := by
  classical
  let d₁ : Fin n → D := fun i ↦ if X.1 i i ≠ 0 then (X.1 i i)⁻¹ else 0
  let d₂ : Fin n → D := fun i ↦ if X.1 i i ≠ 0 then 0 else (Y.1 i i)⁻¹
  let D₁ : lowerTriangularSubring (Fin n) D :=
    ⟨diagonal d₁, diagonal_mem_lowerTriangularSubring d₁⟩
  let D₂ : lowerTriangularSubring (Fin n) D :=
    ⟨diagonal d₂, diagonal_mem_lowerTriangularSubring d₂⟩
  refine ⟨D₁, D₂, isUnit_lowerTriangularSubring_iff.mpr fun i ↦ ?_⟩
  cases rightSide
  · have h1 : (D₁ * X + D₂ * Y).1 i i = 1 := by
      rw [add_mul_diag_eq]
      by_cases hXi : X.1 i i = 0
      · have hYi : Y.1 i i ≠ 0 := (h i).resolve_left (not_not.mpr hXi)
        simp [D₁, D₂, d₁, d₂, hXi, inv_mul_cancel₀ hYi]
      · simp [D₁, D₂, d₁, d₂, hXi]
    simp [h1]
  · have h1 : (X * D₁ + Y * D₂).1 i i = 1 := by
      rw [add_mul_diag_eq]
      by_cases hXi : X.1 i i = 0
      · have hYi : Y.1 i i ≠ 0 := (h i).resolve_left (not_not.mpr hXi)
        simp [D₁, D₂, d₁, d₂, hXi, mul_inv_cancel₀ hYi]
      · simp [D₁, D₂, d₁, d₂, hXi]
    simp [h1]

private lemma exists_right_comb_of_isUnimodularPair
    {X Y : lowerTriangularSubring (Fin n) D} (h : IsUnimodularPair X Y) :
    ∃ A B : lowerTriangularSubring (Fin n) D, X * A + Y * B = 1 := by
  obtain ⟨D₁, D₂, hM⟩ := diag_mul_diag_eq_one h true
  simp only [↓reduceIte] at hM
  refine ⟨D₁ * hM.unit⁻¹.1, D₂ * hM.unit⁻¹.1, ?_⟩
  calc X * (D₁ * hM.unit⁻¹.1) + Y * (D₂ * hM.unit⁻¹.1)
      = (X * D₁ + Y * D₂) * hM.unit⁻¹.1 := by rw [← mul_assoc, ← mul_assoc, add_mul]
    _ = hM.unit.1 * hM.unit⁻¹.1 := rfl
    _ = 1 := hM.unit.mul_inv

/-- Over any division ring `D`, a pair `(X, Y)` is unimodular if and only if some left
combination `A * X + B * Y` equals `1`. -/
theorem isUnimodularPair_iff_exists_left_comb {X Y : lowerTriangularSubring (Fin n) D} :
    IsUnimodularPair X Y ↔ ∃ A B : lowerTriangularSubring (Fin n) D, A * X + B * Y = 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨A, B, hAB⟩ i ↦ ?_⟩
  · obtain ⟨D₁, D₂, hM⟩ := diag_mul_diag_eq_one h false
    simp only [Bool.false_eq_true, ↓reduceIte] at hM
    refine ⟨hM.unit⁻¹.1 * D₁, hM.unit⁻¹.1 * D₂, ?_⟩
    calc hM.unit⁻¹.1 * D₁ * X + hM.unit⁻¹.1 * D₂ * Y
        = hM.unit⁻¹.1 * (D₁ * X + D₂ * Y) := by rw [mul_assoc, mul_assoc, mul_add]
      _ = hM.unit⁻¹.1 * hM.unit.1 := rfl
      _ = 1 := hM.unit.inv_mul
  · by_contra hzero; push Not at hzero
    have hdiag : (A * X + B * Y).1 i i = (1 : lowerTriangularSubring (Fin n) D).1 i i :=
      congrFun (congrFun (congrArg Subtype.val hAB) i) i
    rw [add_mul_diag_eq, hzero.1, hzero.2, mul_zero, mul_zero, add_zero] at hdiag
    change (0 : D) = (1 : Matrix (Fin n) (Fin n) D) i i at hdiag; simp at hdiag

/-- Over any division ring `D`, diagonal unimodularity `IsUnimodularPair X Y` coincides
with `Module.IsUnimodular` in the free left module `T_n(D) × T_n(D)`. -/
theorem isUnimodularPair_iff_isUnimodular {X Y : lowerTriangularSubring (Fin n) D} :
    IsUnimodularPair X Y ↔ Module.IsUnimodular (lowerTriangularSubring (Fin n) D) (X, Y) := by
  rw [Module.isUnimodular_iff]
  refine ⟨fun h ↦ ?_, fun ⟨f, hf⟩ i ↦ ?_⟩
  · obtain ⟨C₁, C₂, hC⟩ := exists_right_comb_of_isUnimodularPair h
    exact ⟨{
      toFun := fun p ↦ p.1 * C₁ + p.2 * C₂
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, add_mul]; exact add_add_add_comm _ _ _ _
      map_smul' := fun A p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
        rw [mul_assoc, mul_assoc, mul_add] }, hC⟩
  · have hXY : (X, Y) =
        X • (1, (0 : lowerTriangularSubring (Fin n) D)) +
          Y • ((0 : lowerTriangularSubring (Fin n) D), 1) := by ext <;> simp
    have hcomb : X * f (1, 0) + Y * f (0, 1) = 1 := by
      have h1 := hf
      rw [hXY, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1; exact h1
    by_contra hzero; push Not at hzero
    have hdiag : (X * f (1, 0) + Y * f (0, 1)).1 i i =
        (1 : lowerTriangularSubring (Fin n) D).1 i i :=
      congrFun (congrFun (congrArg Subtype.val hcomb) i) i
    rw [add_mul_diag_eq, hzero.1, hzero.2, zero_mul, zero_mul, add_zero] at hdiag
    change (0 : D) = (1 : Matrix (Fin n) (Fin n) D) i i at hdiag; simp at hdiag

/-- Any unimodular pair over a division ring has trivial left annihilator in `T_n(D)`. -/
theorem IsUnimodularPair.eq_zero_of_mul_eq_zero {X Y : lowerTriangularSubring (Fin n) D}
    (h : IsUnimodularPair X Y) {A : lowerTriangularSubring (Fin n) D}
    (hAX : A * X = 0) (hAY : A * Y = 0) : A = 0 := by
  obtain ⟨C₁, C₂, hC⟩ := exists_right_comb_of_isUnimodularPair h
  calc A = A * 1 := (mul_one A).symm
    _ = A * (X * C₁ + Y * C₂) := by rw [hC]
    _ = (A * X) * C₁ + (A * Y) * C₂ := by rw [mul_add, mul_assoc, mul_assoc]
    _ = 0 := by rw [hAX, hAY, zero_mul, zero_mul, add_zero]

/-- Two pairs `(W, Z)` and `(X, Y)` with `(X, Y)` unimodular generate the same cyclic submodule if
and only if `(W, Z) = u • (X, Y)` for a unit `u ∈ (T_n(D))ˣ`. -/
theorem cyclicSubmodule_eq_iff_of_isUnimodularPair {W Z X Y : lowerTriangularSubring (Fin n) D}
    (hXY : IsUnimodularPair X Y) :
    cyclicSubmodule W Z = cyclicSubmodule X Y ↔
      ∃ u : (lowerTriangularSubring (Fin n) D)ˣ, W = u.1 * X ∧ Z = u.1 * Y := by
  refine ⟨fun heq ↦ ?_, fun ⟨u, huW, huZ⟩ ↦ by rw [huW, huZ, cyclicSubmodule_unit_mul]⟩
  obtain ⟨U, hUX, hUY⟩ := cyclicSubmodule_le_iff.mp heq.le
  obtain ⟨V, hVW, hVZ⟩ := cyclicSubmodule_le_iff.mp heq.symm.le
  have hWZ : IsUnimodularPair W Z := fun i ↦ by
    have hdX := mul_diag_eq_of_eq hVW i; have hdY := mul_diag_eq_of_eq hVZ i
    rcases hXY i with hXi | hYi
    · exact Or.inl fun hWi ↦ hXi (by rw [← hdX, hWi, mul_zero])
    · exact Or.inr fun hZi ↦ hYi (by rw [← hdY, hZi, mul_zero])
  have hVU : V * U = 1 := sub_eq_zero.mp (hXY.eq_zero_of_mul_eq_zero
    (by rw [sub_mul, mul_assoc, hUX, hVW, one_mul, sub_self])
    (by rw [sub_mul, mul_assoc, hUY, hVZ, one_mul, sub_self]))
  have hUV : U * V = 1 := sub_eq_zero.mp (hWZ.eq_zero_of_mul_eq_zero
    (by rw [sub_mul, mul_assoc, hVW, hUX, one_mul, sub_self])
    (by rw [sub_mul, mul_assoc, hVZ, hUY, one_mul, sub_self]))
  exact ⟨⟨U, V, hUV, hVU⟩, hUX.symm, hUY.symm⟩

/-- If `cyclicSubmodule X Y = cyclicSubmodule W Z`, then at every diagonal index `i`, the
diagonal entries `(W i i, Z i i)` are a nonzero scalar multiple of `(X i i, Y i i)`. -/
theorem diag_proportional_of_cyclicSubmodule_eq {X Y W Z : lowerTriangularSubring (Fin n) D}
    (heq : cyclicSubmodule X Y = cyclicSubmodule W Z) :
    ∀ i : Fin n, ∃ u : Dˣ, W.1 i i = u * X.1 i i ∧ Z.1 i i = u * Y.1 i i := by
  obtain ⟨A, hAX, hAY⟩ := cyclicSubmodule_le_iff.mp heq.symm.le
  obtain ⟨B, hBW, hBZ⟩ := cyclicSubmodule_le_iff.mp heq.le
  intro i
  have hdAX := mul_diag_eq_of_eq hAX i; have hdAY := mul_diag_eq_of_eq hAY i
  by_cases hAi : A.1 i i = 0
  · have hdBW := mul_diag_eq_of_eq hBW i; have hdBZ := mul_diag_eq_of_eq hBZ i
    have hWi : W.1 i i = 0 := by rw [← hdAX, hAi, zero_mul]
    have hZi : Z.1 i i = 0 := by rw [← hdAY, hAi, zero_mul]
    have hXi : X.1 i i = 0 := by rw [← hdBW, hWi, mul_zero]
    have hYi : Y.1 i i = 0 := by rw [← hdBZ, hZi, mul_zero]
    exact ⟨1, by simp [hWi, hXi], by simp [hZi, hYi]⟩
  · exact ⟨Units.mk0 (A.1 i i) hAi, hdAX.symm, hdAY.symm⟩

end DivisionRingProps

/-- Every unimodular pair over a finite field (`n ≠ 0`) generates a free cyclic submodule. -/
theorem IsUnimodularPair.isFreeCyclicSubmodule {n : ℕ} [NeZero n] {F : Type*} [Field F] [Finite F]
    {X Y : lowerTriangularSubring (Fin n) F} (h : IsUnimodularPair X Y) :
    IsFreeCyclicSubmodule (cyclicSubmodule X Y) :=
  (isFreeCyclicSubmodule_iff_forall_mul_eq_zero X Y).mpr fun _ hX hY ↦
    h.eq_zero_of_mul_eq_zero hX hY

/-- The projective line `ℙ(T_n(R))` over `lowerTriangularSubring (Fin n) R`, consisting of all
cyclic submodules generated by unimodular pairs. -/
@[expose] def LowerTriangularProjectiveLine (n : ℕ) (R : Type*) [Ring R] : Type _ :=
  {M : Submodule (lowerTriangularSubring (Fin n) R)
      (lowerTriangularSubring (Fin n) R × lowerTriangularSubring (Fin n) R) //
    ∃ X Y, IsUnimodularPair X Y ∧ M = cyclicSubmodule X Y}

namespace LowerTriangularProjectiveLine

/-- Extensionality for points of `LowerTriangularProjectiveLine`. -/
@[ext] theorem ext {n : ℕ} {R : Type*} [Ring R] {P Q : LowerTriangularProjectiveLine n R}
    (h : P.1 = Q.1) : P = Q := Subtype.ext h

/-- Construct a point of `LowerTriangularProjectiveLine n R` from a unimodular pair. -/
@[expose] def mkPoint {n : ℕ} {R : Type*} [Ring R] {X Y : lowerTriangularSubring (Fin n) R}
    (h : IsUnimodularPair X Y) : LowerTriangularProjectiveLine n R :=
  ⟨cyclicSubmodule X Y, X, Y, h, rfl⟩

/-- Definitional submodule underlying `LowerTriangularProjectiveLine.mkPoint`. -/
@[simp, grind =] theorem coe_mkPoint {n : ℕ} {R : Type*} [Ring R]
    {X Y : lowerTriangularSubring (Fin n) R} (h : IsUnimodularPair X Y) :
    (mkPoint h).1 = cyclicSubmodule X Y := rfl

/-- Every point of `LowerTriangularProjectiveLine n R` is of the form `mkPoint h`. -/
theorem exists_rep {n : ℕ} {R : Type*} [Ring R] (P : LowerTriangularProjectiveLine n R) :
    ∃ X Y, ∃ h : IsUnimodularPair X Y, P = mkPoint h := by
  rcases P with ⟨M, X, Y, h, rfl⟩; exact ⟨X, Y, h, rfl⟩

/-- Left multiplication by a unit of `T_n(R)` leaves `mkPoint h` unchanged. -/
theorem mkPoint_unit_mul {n : ℕ} {R : Type*} [Ring R]
    (u : (lowerTriangularSubring (Fin n) R)ˣ) {X Y : lowerTriangularSubring (Fin n) R}
    (h : IsUnimodularPair X Y) :
    mkPoint ((IsUnimodularPair.unit_mul_iff u).mpr h) = mkPoint h :=
  ext (cyclicSubmodule_unit_mul u X Y)

/-- Over any division ring `D`, two unimodular pairs define the same projective-line point if and
only if they differ by left multiplication by a unit of `T_n(D)`. -/
theorem mkPoint_eq_mkPoint_iff {n : ℕ} {D : Type*} [DivisionRing D]
    {X₁ Y₁ X₂ Y₂ : lowerTriangularSubring (Fin n) D}
    (h₁ : IsUnimodularPair X₁ Y₁) (h₂ : IsUnimodularPair X₂ Y₂) :
    mkPoint h₁ = mkPoint h₂ ↔
      ∃ u : (lowerTriangularSubring (Fin n) D)ˣ, X₂ = u.1 * X₁ ∧ Y₂ = u.1 * Y₁ :=
  ⟨fun h ↦ (cyclicSubmodule_eq_iff_of_isUnimodularPair h₁).mp
      (by simpa only [coe_mkPoint, eq_comm] using congrArg Subtype.val h),
   fun ⟨u, huX, huY⟩ ↦ by subst huX huY; exact (mkPoint_unit_mul u h₁).symm⟩

end LowerTriangularProjectiveLine

section ProjectiveLineCardinality

private noncomputable def unimodularPairDecomp (n : ℕ) (F : Type*) [Ring F] :
    {p : lowerTriangularSubring (Fin n) F × lowerTriangularSubring (Fin n) F //
      IsUnimodularPair p.1 p.2} ≃
    (Fin n → {ab : F × F // ab.1 ≠ 0 ∨ ab.2 ≠ 0}) ×
      ({ij : Fin n × Fin n // ij.2 < ij.1} → F × F) where
  toFun := fun ⟨⟨X, Y⟩, h⟩ ↦
    (fun i ↦ ⟨(X.1 i i, Y.1 i i), h i⟩, fun ij ↦ (X.1 ij.1.1 ij.1.2, Y.1 ij.1.1 ij.1.2))
  invFun := fun ⟨d, s⟩ ↦
    ⟨(⟨Matrix.of fun i j ↦
        if i = j then (d i).1.1 else if hLt : j < i then (s ⟨(i, j), hLt⟩).1 else 0,
      mem_lowerTriangularSubring.mpr fun i j hij ↦ by
        have hlt : i < j := OrderDual.toDual_lt_toDual.mp hij
        simp [hlt.ne, not_lt_of_gt hlt]⟩,
      ⟨Matrix.of fun i j ↦
        if i = j then (d i).1.2 else if hLt : j < i then (s ⟨(i, j), hLt⟩).2 else 0,
      mem_lowerTriangularSubring.mpr fun i j hij ↦ by
        have hlt : i < j := OrderDual.toDual_lt_toDual.mp hij
        simp [hlt.ne, not_lt_of_gt hlt]⟩),
     fun i ↦ by simpa using (d i).2⟩
  left_inv := fun ⟨⟨X, Y⟩, h⟩ ↦ by
    refine Subtype.ext (Prod.ext (Subtype.ext (Matrix.ext fun i j ↦ ?_))
      (Subtype.ext (Matrix.ext fun i j ↦ ?_)))
    · rcases lt_trichotomy j i with hlt | rfl | hgt
      · simp [ne_of_gt hlt, hlt]
      · simp
      · simp only [dite_eq_ite, of_apply]; split_ifs with h1 h2
        · exact ((ne_of_lt hgt) h1).elim
        · exact ((not_lt_of_gt hgt) h2).elim
        · exact ((mem_lowerTriangularSubring.mp X.2) (OrderDual.toDual_lt_toDual.mpr hgt)).symm
    · rcases lt_trichotomy j i with hlt | rfl | hgt
      · simp [ne_of_gt hlt, hlt]
      · simp
      · simp only [dite_eq_ite, of_apply]; split_ifs with h1 h2
        · exact ((ne_of_lt hgt) h1).elim
        · exact ((not_lt_of_gt hgt) h2).elim
        · exact ((mem_lowerTriangularSubring.mp Y.2) (OrderDual.toDual_lt_toDual.mpr hgt)).symm
  right_inv := fun ⟨d, s⟩ ↦ by
    refine Prod.ext (funext fun i ↦ Subtype.ext (by simp))
      (funext fun ⟨⟨i, j⟩, h⟩ ↦ Prod.ext ?_ ?_)
    · simp [ne_of_gt h, h]
    · simp [ne_of_gt h, h]

private lemma card_strictLowerPairs (n : ℕ) :
    Nat.card {ij : Fin n × Fin n // ij.2 < ij.1} = n * (n - 1) / 2 := by
  let e : {ij : Fin n × Fin n // ij.2 < ij.1} ≃ Σ i : Fin n, Fin i.1 :=
    { toFun := fun ⟨⟨i, j⟩, h⟩ ↦ ⟨i, ⟨j.1, h⟩⟩
      invFun := fun ⟨i, ⟨k, hk⟩⟩ ↦ ⟨(i, ⟨k, hk.trans i.2⟩), hk⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ k) n, Finset.sum_range_id]

private lemma card_nonzeroProdPairs (F : Type*) [Field F] [Finite F] :
    Nat.card {ab : F × F // ab.1 ≠ 0 ∨ ab.2 ≠ 0} = (Nat.card F - 1) * (Nat.card F + 1) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have e₁ : {ab : F × F // ab.1 ≠ 0 ∨ ab.2 ≠ 0} ≃ {ab : F × F // ab ≠ (0, 0)} :=
    { toFun := fun ⟨⟨a, b⟩, h⟩ ↦ ⟨(a, b), fun hab ↦ h.elim
        (fun ha ↦ ha (congrArg Prod.fst hab)) (fun hb ↦ hb (congrArg Prod.snd hab))⟩
      invFun := fun ⟨⟨a, b⟩, h⟩ ↦ ⟨(a, b), by_contra fun hnot ↦ by
        rw [not_or, not_not, not_not] at hnot; exact h (Prod.ext hnot.1 hnot.2)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hprod : Fintype.card F ^ 2 = Fintype.card {ab : F × F // ab ≠ (0, 0)} + 1 := by
    rw [sq, ← Fintype.card_prod,
      ← Fintype.card_congr (Equiv.optionSubtypeNe ((0 : F), (0 : F))), Fintype.card_option]
  have hcard : Nat.card {ab : F × F // ab.1 ≠ 0 ∨ ab.2 ≠ 0} = Nat.card F ^ 2 - 1 := by
    rw [Nat.card_congr e₁, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    omega
  have hq : 1 ≤ Nat.card F := Nat.succ_le_of_lt (Nat.card_pos (α := F))
  have hq2 : 1 ≤ Nat.card F ^ 2 := Nat.one_le_pow 2 _ (Nat.card_pos (α := F))
  rw [hcard]; zify [hq, hq2]; ring

/-- **Bartnicka–Matraś projective-line cardinality.** For any `n : ℕ` and finite field `F`,
`Nat.card (LowerTriangularProjectiveLine n F) = |F| ^ (n * (n - 1) / 2) * (|F| + 1) ^ n`. -/
theorem card_lowerTriangularProjectiveLine (n : ℕ) (F : Type*) [Field F] [Finite F] :
    Nat.card (LowerTriangularProjectiveLine n F) =
      Nat.card F ^ (n * (n - 1) / 2) * (Nat.card F + 1) ^ n := by
  classical
  let T := lowerTriangularSubring (Fin n) F
  let U := {p : T × T // IsUnimodularPair p.1 p.2}
  let π : U → LowerTriangularProjectiveLine n F := fun p ↦ LowerTriangularProjectiveLine.mkPoint p.2
  have hfib (P : LowerTriangularProjectiveLine n F) : Nonempty (Tˣ ≃ {p : U // π p = P}) := by
    obtain ⟨X, Y, hXY, rfl⟩ := P.exists_rep
    let f : Tˣ → {p : U // π p = LowerTriangularProjectiveLine.mkPoint hXY} :=
      fun u ↦ ⟨⟨(u.1 * X, u.1 * Y), (IsUnimodularPair.unit_mul_iff u).mpr hXY⟩,
        LowerTriangularProjectiveLine.mkPoint_unit_mul u hXY⟩
    refine ⟨Equiv.ofBijective f ⟨fun u₁ u₂ hu ↦ ?_, fun ⟨⟨⟨W, Z⟩, hWZ⟩, hEq⟩ ↦ ?_⟩⟩
    · have hpair := Prod.ext_iff.mp (congrArg (fun z ↦ z.1.1) hu)
      dsimp only [f] at hpair
      exact Units.ext (sub_eq_zero.mp (hXY.eq_zero_of_mul_eq_zero
        (by rw [sub_mul, hpair.1, sub_self]) (by rw [sub_mul, hpair.2, sub_self])))
    · have hEq' : LowerTriangularProjectiveLine.mkPoint hXY =
          LowerTriangularProjectiveLine.mkPoint hWZ := hEq.symm
      rw [LowerTriangularProjectiveLine.mkPoint_eq_mkPoint_iff] at hEq'
      obtain ⟨u, rfl, rfl⟩ := hEq'; exact ⟨u, rfl⟩
  let e_fib (P : LowerTriangularProjectiveLine n F) : {p : U // π p = P} ≃ Tˣ :=
    (Classical.choice (hfib P)).symm
  have hU_equiv : U ≃ LowerTriangularProjectiveLine n F × Tˣ :=
    (Equiv.sigmaFiberEquiv π).symm.trans
      ((Equiv.sigmaCongrRight e_fib).trans (Equiv.sigmaEquivProd _ _))
  have hU_card₁ : Nat.card U = Nat.card (LowerTriangularProjectiveLine n F) * Nat.card Tˣ := by
    rw [Nat.card_congr hU_equiv, Nat.card_prod]
  let _ : Fintype F := Fintype.ofFinite F
  have hF_units : Nat.card Fˣ = Nat.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]
  have hT_units : Nat.card Tˣ = (Nat.card F - 1) ^ n * Nat.card F ^ (n * (n - 1) / 2) := by
    rw [card_units_lowerTriangularSubring n F, hF_units]
  have hU_card₂ : Nat.card U =
      Nat.card Tˣ * (Nat.card F ^ (n * (n - 1) / 2) * (Nat.card F + 1) ^ n) := by
    rw [Nat.card_congr (unimodularPairDecomp n F), Nat.card_prod, Nat.card_fun,
      Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin, card_nonzeroProdPairs F,
      Nat.card_fun, card_strictLowerPairs n, Nat.card_prod, ← sq, mul_pow, ← pow_mul, hT_units,
      show 2 * (n * (n - 1) / 2) = n * (n - 1) / 2 + n * (n - 1) / 2 by ring, pow_add]
    ring
  have hpos : 0 < Nat.card Tˣ := Nat.card_pos (α := Tˣ)
  exact Nat.eq_of_mul_eq_mul_right hpos (hU_card₁.symm.trans (hU_card₂.trans (mul_comm _ _)))

end ProjectiveLineCardinality

section Outliers

/-- A pair `(X, Y)` of `n × n` lower-triangular matrices is an *outlier* if it does not lie in
any point of `LowerTriangularProjectiveLine n R`. -/
@[expose] def IsOutlier {n : ℕ} {R : Type*} [Ring R]
    (X Y : lowerTriangularSubring (Fin n) R) : Prop :=
  ¬ ∃ P : LowerTriangularProjectiveLine n R, (X, Y) ∈ P.1

/-- Definitional unfolding of `IsOutlier`. -/
theorem isOutlier_def {n : ℕ} {R : Type*} [Ring R] (X Y : lowerTriangularSubring (Fin n) R) :
    IsOutlier X Y = ¬ ∃ P : LowerTriangularProjectiveLine n R, (X, Y) ∈ P.1 := rfl

/-- Explicit characterization of `IsOutlier`. -/
@[simp, grind =] theorem isOutlier_iff {n : ℕ} {R : Type*} [Ring R]
    {X Y : lowerTriangularSubring (Fin n) R} :
    IsOutlier X Y ↔ ¬ ∃ P : LowerTriangularProjectiveLine n R, (X, Y) ∈ P.1 := Iff.rfl

/-- Every outlier pair is non-unimodular. -/
theorem IsOutlier.not_isUnimodularPair {n : ℕ} {R : Type*} [Ring R]
    {X Y : lowerTriangularSubring (Fin n) R} (h : IsOutlier X Y) : ¬ IsUnimodularPair X Y :=
  fun hunim ↦ h ⟨LowerTriangularProjectiveLine.mkPoint hunim, self_mem_cyclicSubmodule X Y⟩

/-- Over any division ring, `(0, 0)` is never an outlier (it lies on every projective line
point, e.g. `T_n(D)(1, 0)`). -/
theorem not_isOutlier_zero (n : ℕ) (D : Type*) [DivisionRing D] :
    ¬ IsOutlier (0 : lowerTriangularSubring (Fin n) D) 0 := by
  have h10 : IsUnimodularPair (1 : lowerTriangularSubring (Fin n) D) 0 := fun i ↦ by
    left; change (1 : Matrix (Fin n) (Fin n) D) i i ≠ 0; simp
  exact fun hout ↦ hout ⟨LowerTriangularProjectiveLine.mkPoint h10, Submodule.zero_mem _⟩

/-- **Bartnicka–Matraś outlier theorem.** For a pair `(X, Y)` generating a free cyclic submodule
over a finite field `F` (`n ≠ 0`), `(X, Y)` is an outlier if and only if `(X, Y)` is
non-unimodular. -/
theorem IsFreeCyclicSubmodule.isOutlier_iff_not_isUnimodularPair {n : ℕ} [NeZero n]
    {F : Type*} [Field F] [Finite F] {X Y : lowerTriangularSubring (Fin n) F}
    (hfree : IsFreeCyclicSubmodule (cyclicSubmodule X Y)) :
    IsOutlier X Y ↔ ¬ IsUnimodularPair X Y := by
  refine ⟨IsOutlier.not_isUnimodularPair, fun hnot hout ↦ ?_⟩
  obtain ⟨P, hmem⟩ := hout
  obtain ⟨W, Z, hWZ, rfl⟩ := P.exists_rep
  rw [LowerTriangularProjectiveLine.coe_mkPoint] at hmem
  have hle : cyclicSubmodule X Y ≤ cyclicSubmodule W Z :=
    cyclicSubmodule_le_iff.mpr (by simpa [Prod.ext_iff] using mem_cyclicSubmodule_iff.mp hmem)
  have hcardX : Nat.card (cyclicSubmodule X Y) = Nat.card F ^ (n * (n + 1) / 2) :=
    (isFreeCyclicSubmodule_iff_card X Y).mp hfree
  have hcardW : Nat.card (cyclicSubmodule W Z) = Nat.card F ^ (n * (n + 1) / 2) :=
    (isFreeCyclicSubmodule_iff_card W Z).mp hWZ.isFreeCyclicSubmodule
  have hfinX : Finite (cyclicSubmodule X Y) :=
    Finite.of_surjective _ (cyclicSubmoduleSurjMap_surjective X Y)
  have hfinW : Finite (cyclicSubmodule W Z) :=
    Finite.of_surjective _ (cyclicSubmoduleSurjMap_surjective W Z)
  let _ : Fintype (cyclicSubmodule X Y) := Fintype.ofFinite _
  let _ : Fintype (cyclicSubmodule W Z) := Fintype.ofFinite _
  let ι : cyclicSubmodule X Y → cyclicSubmodule W Z := fun x ↦ ⟨x.1, hle x.2⟩
  have hbij : Function.Bijective ι :=
    (Fintype.bijective_iff_injective_and_card ι).mpr
      ⟨fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : cyclicSubmodule W Z → _) h), by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcardX, hcardW]⟩
  have heq : cyclicSubmodule X Y = cyclicSubmodule W Z := le_antisymm hle fun z hz ↦ by
    obtain ⟨x, hx⟩ := hbij.2 ⟨z, hz⟩
    have hzx : z = x.1 := (congrArg (Subtype.val : cyclicSubmodule W Z → _) hx).symm
    rw [hzx]; exact x.2
  obtain ⟨u, rfl, rfl⟩ := (cyclicSubmodule_eq_iff_of_isUnimodularPair hWZ).mp heq
  exact hnot ((IsUnimodularPair.unit_mul_iff u).mpr hWZ)

/-- A free cyclic submodule `M` is generated by a non-unimodular pair if and only if it is
generated by an outlier. -/
theorem IsFreeCyclicSubmodule.exists_isOutlier_iff_exists_not_isUnimodularPair
    {n : ℕ} [NeZero n] {F : Type*} [Field F] [Finite F]
    {M : Submodule (lowerTriangularSubring (Fin n) F)
      (lowerTriangularSubring (Fin n) F × lowerTriangularSubring (Fin n) F)}
    (hfree : IsFreeCyclicSubmodule M) :
    (∃ X Y, ¬ IsUnimodularPair X Y ∧ M = cyclicSubmodule X Y) ↔
      (∃ X Y, IsOutlier X Y ∧ M = cyclicSubmodule X Y) :=
  ⟨fun ⟨X, Y, hnot, hM⟩ ↦ ⟨X, Y, (hM ▸ hfree).isOutlier_iff_not_isUnimodularPair.mpr hnot, hM⟩,
   fun ⟨X, Y, hout, hM⟩ ↦ ⟨X, Y, hout.not_isUnimodularPair, hM⟩⟩

end Outliers

end UnimodularAndProjectiveLine

/-! ### 4. Concrete `ZMod 2` intended-domain and sharpness witnesses -/

section Witnesses

/-- Intended-domain cardinality witness: `|ℙ(T_2(F_2))| = 18`. -/
theorem card_lowerTriangularProjectiveLine_two_zmodTwo :
    Nat.card (LowerTriangularProjectiveLine 2 (ZMod 2)) = 18 := by
  rw [card_lowerTriangularProjectiveLine 2 (ZMod 2), Nat.card_zmod 2]; norm_num

/-- Intended-domain cardinality witness: `|ℙ(T_3(F_2))| = 216`. -/
theorem card_lowerTriangularProjectiveLine_three_zmodTwo :
    Nat.card (LowerTriangularProjectiveLine 3 (ZMod 2)) = 216 := by
  rw [card_lowerTriangularProjectiveLine 3 (ZMod 2), Nat.card_zmod 2]; norm_num

/-- Non-vacuity witness on `T_2(F_2)`: `(mkLower2 1 0 0, mkLower2 0 1 0)` generates a free cyclic
submodule, is non-unimodular, and is an outlier. -/
theorem exists_isFreeCyclicSubmodule_isOutlier_zmodTwo :
    ∃ X Y : lowerTriangularSubring (Fin 2) (ZMod 2),
      IsFreeCyclicSubmodule (cyclicSubmodule X Y) ∧ ¬ IsUnimodularPair X Y ∧ IsOutlier X Y := by
  let X : lowerTriangularSubring (Fin 2) (ZMod 2) := mkLower2 1 0 0
  let Y : lowerTriangularSubring (Fin 2) (ZMod 2) := mkLower2 0 1 0
  have hfree : IsFreeCyclicSubmodule (cyclicSubmodule X Y) := by
    rw [isFreeCyclicSubmodule_iff_forall_mul_eq_zero]
    intro A hAX hAY
    rw [eq_mkLower2 A] at hAX hAY ⊢
    simp only [X, Y, mkLower2_mul, mul_one, mul_zero, add_zero, zero_add] at hAX hAY
    have h1 : A.1 0 0 = 0 ∧ A.1 1 0 = 0 := by
      have h00 : (mkLower2 (A.1 0 0) (A.1 1 0) 0 : lowerTriangularSubring (Fin 2) (ZMod 2)) =
          mkLower2 0 0 0 := by simpa using hAX
      rw [mkLower2_inj] at h00; exact ⟨h00.1, h00.2.1⟩
    have h2 : A.1 1 1 = 0 := by
      have h10 : (mkLower2 0 (A.1 1 1) 0 : lowerTriangularSubring (Fin 2) (ZMod 2)) =
          mkLower2 0 0 0 := by simpa using hAY
      rw [mkLower2_inj] at h10; exact h10.2.1
    simp [h1.1, h1.2, h2]
  have hnot : ¬ IsUnimodularPair X Y := fun hunim ↦ by
    rcases hunim 1 with h1 | h1 <;> simp [X, Y] at h1
  exact ⟨X, Y, hfree, hnot, (hfree.isOutlier_iff_not_isUnimodularPair).mpr hnot⟩

/-- Sharpness witness for `IsFreeCyclicSubmodule` in the outlier theorem: `(0, 0)` in
`T_2(F_2)` is non-unimodular yet not an outlier. -/
theorem not_isOutlier_zero_two_zmodTwo :
    ¬ IsUnimodularPair (0 : lowerTriangularSubring (Fin 2) (ZMod 2)) 0 ∧
      ¬ IsOutlier (0 : lowerTriangularSubring (Fin 2) (ZMod 2)) 0 :=
  ⟨fun h ↦ by rcases h 0 with h0 | h0 <;> simp at h0, not_isOutlier_zero 2 (ZMod 2)⟩

end Witnesses

end MatrixPart

/-! ### 5. Definition 1 and reusable slope–intercept coordinatization bridges -/

section ConfigPart
open Configuration

section SlopeIntercept

variable (F : Type*) [Field F]

private def nonVerticalAffineLine (m b : F) : AffineSubspace F (F × F) where
  carrier := {p : F × F | p.2 = p.1 * m + b}
  smul_vsub_vadd_mem' c p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    simp only [Set.mem_ofPred_eq] at hp₁ hp₂ hp₃ ⊢
    change c * (p₁.2 - p₂.2) + p₃.2 = (c * (p₁.1 - p₂.1) + p₃.1) * m + b
    linear_combination c * hp₁ - c * hp₂ + hp₃

private def verticalAffineLine (c : F) : AffineSubspace F (F × F) where
  carrier := {p : F × F | p.1 = c}
  smul_vsub_vadd_mem' k p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    simp only [Set.mem_ofPred_eq] at hp₁ hp₂ hp₃ ⊢
    change k * (p₁.1 - p₂.1) + p₃.1 = c; linear_combination k * hp₁ - k * hp₂ + hp₃

private lemma direction_nonVerticalAffineLine (m b : F) :
    (nonVerticalAffineLine F m b).direction = Submodule.span F {((1, m) : F × F)} := by
  have hp₀ : ((0, b) : F × F) ∈ nonVerticalAffineLine F m b := by change b = 0 * m + b; ring
  ext v; rw [AffineSubspace.mem_direction_iff_eq_vsub_right hp₀, Submodule.mem_span_singleton]
  refine ⟨fun ⟨p, hp, hv⟩ ↦ ⟨p.1, ?_⟩,
    fun ⟨c, hc⟩ ↦ ⟨(c, c * m + b), show c * m + b = c * m + b from rfl, ?_⟩⟩
  · have hp' : p.2 = p.1 * m + b := hp; rw [hv]; ext <;> simp [vsub_eq_sub, hp']
  · rw [← hc]; ext <;> simp [vsub_eq_sub]

private lemma direction_verticalAffineLine (c : F) :
    (verticalAffineLine F c).direction = Submodule.span F {((0, 1) : F × F)} := by
  have hp₀ : ((c, 0) : F × F) ∈ verticalAffineLine F c := rfl
  ext v; rw [AffineSubspace.mem_direction_iff_eq_vsub_right hp₀, Submodule.mem_span_singleton]
  refine ⟨fun ⟨p, hp, hv⟩ ↦ ⟨p.2, ?_⟩,
    fun ⟨k, hk⟩ ↦ ⟨(c, k), show c = c from rfl, ?_⟩⟩
  · have hp' : p.1 = c := hp; rw [hv]; ext <;> simp [vsub_eq_sub, hp']
  · rw [← hk]; ext <;> simp [vsub_eq_sub]

private lemma finrank_nonVerticalAffineLine (m b : F) :
    Module.finrank F (nonVerticalAffineLine F m b).direction = 1 := by
  rw [direction_nonVerticalAffineLine]; exact finrank_span_singleton (by simp)

private lemma finrank_verticalAffineLine (c : F) :
    Module.finrank F (verticalAffineLine F c).direction = 1 := by
  rw [direction_verticalAffineLine]; exact finrank_span_singleton (by simp)

private def slopeInterceptToLine : (F × F) ⊕ F → AffinePlaneLine F
  | Sum.inl (m, b) => ⟨nonVerticalAffineLine F m b, finrank_nonVerticalAffineLine F m b⟩
  | Sum.inr c => ⟨verticalAffineLine F c, finrank_verticalAffineLine F c⟩

private lemma slopeInterceptToLine_bijective : Function.Bijective (slopeInterceptToLine F) := by
  constructor
  · rintro (⟨m₁, b₁⟩ | c₁) (⟨m₂, b₂⟩ | c₂) h
    · have h0 : ((0, b₁) : F × F) ∈ (slopeInterceptToLine F (Sum.inl (m₂, b₂))).1 := by
        rw [← h]; change b₁ = 0 * m₁ + b₁; ring
      have hb : b₁ = b₂ := by change b₁ = 0 * m₂ + b₂ at h0; linear_combination h0
      have h1 : ((1, m₁ + b₁) : F × F) ∈ (slopeInterceptToLine F (Sum.inl (m₂, b₂))).1 := by
        rw [← h]; change m₁ + b₁ = 1 * m₁ + b₁; ring
      have hm : m₁ = m₂ := by change m₁ + b₁ = 1 * m₂ + b₂ at h1; linear_combination h1 - hb
      simp [hm, hb]
    · have hmem : ((c₂ + 1, (c₂ + 1) * m₁ + b₁) : F × F) ∈
          (slopeInterceptToLine F (Sum.inr c₂)).1 := by rw [← h]; rfl
      change c₂ + 1 = c₂ at hmem; exact False.elim (one_ne_zero (by linear_combination hmem))
    · have hmem : ((c₁ + 1, (c₁ + 1) * m₂ + b₂) : F × F) ∈
          (slopeInterceptToLine F (Sum.inr c₁)).1 := by rw [h]; rfl
      change c₁ + 1 = c₁ at hmem; exact False.elim (one_ne_zero (by linear_combination hmem))
    · have hmem : ((c₁, 0) : F × F) ∈ (slopeInterceptToLine F (Sum.inr c₂)).1 := by rw [← h]; rfl
      exact congrArg Sum.inr hmem
  · intro s
    have hs_ne_bot : s.1 ≠ ⊥ := fun hbot ↦ by
      have hd := s.2; rw [hbot, AffineSubspace.direction_bot, finrank_bot] at hd
      exact zero_ne_one hd
    obtain ⟨p₀, hp₀⟩ := (AffineSubspace.nonempty_iff_ne_bot s.1).mpr hs_ne_bot
    obtain ⟨⟨v, hv_mem⟩, hv₀, hv_span⟩ := finrank_eq_one_iff'.mp s.2
    have hdir : s.1.direction = Submodule.span F {v} := by
      ext x; rw [Submodule.mem_span_singleton]
      exact ⟨fun hx ↦ let ⟨c, hc⟩ := hv_span ⟨x, hx⟩; ⟨c, congrArg Subtype.val hc⟩,
        fun ⟨c, hc⟩ ↦ hc ▸ s.1.direction.smul_mem c hv_mem⟩
    by_cases hv1 : v.1 = 0
    · have hv2 : v.2 ≠ 0 := fun h2 ↦ hv₀ (Subtype.ext (Prod.ext hv1 h2))
      refine ⟨Sum.inr p₀.1, Subtype.ext (AffineSubspace.ext_of_direction_eq ?_
        ⟨p₀, show p₀ ∈ (slopeInterceptToLine F (Sum.inr p₀.1)).1 from rfl, hp₀⟩)⟩
      dsimp [slopeInterceptToLine]; rw [hdir, direction_verticalAffineLine]
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · intro x hx; rw [Set.mem_singleton_iff] at hx
        rw [hx, SetLike.mem_coe, Submodule.mem_span_singleton]
        exact ⟨(v.2)⁻¹, by ext <;> simp [hv1, inv_mul_cancel₀ hv2]⟩
      · intro x hx; rw [Set.mem_singleton_iff] at hx
        rw [hx, SetLike.mem_coe, Submodule.mem_span_singleton]
        exact ⟨v.2, by ext <;> simp [hv1]⟩
    · refine ⟨Sum.inl ((v.1)⁻¹ * v.2, p₀.2 - p₀.1 * ((v.1)⁻¹ * v.2)), Subtype.ext ?_⟩
      refine AffineSubspace.ext_of_direction_eq ?_
        ⟨p₀, show p₀ ∈ (slopeInterceptToLine F _).1 from
          show p₀.2 = p₀.1 * ((v.1)⁻¹ * v.2) + (p₀.2 - p₀.1 * ((v.1)⁻¹ * v.2)) by ring, hp₀⟩
      dsimp [slopeInterceptToLine]; rw [hdir, direction_nonVerticalAffineLine]
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · intro x hx; rw [Set.mem_singleton_iff] at hx
        rw [hx, SetLike.mem_coe, Submodule.mem_span_singleton]
        exact ⟨(v.1)⁻¹, by ext <;> simp [inv_mul_cancel₀ hv1]⟩
      · intro x hx; rw [Set.mem_singleton_iff] at hx
        rw [hx, SetLike.mem_coe, Submodule.mem_span_singleton]
        exact ⟨v.1, by ext <;> simp [mul_inv_cancel_left₀ hv1]⟩

/-- Equivalence between slope–intercept/vertical line parameters `(F × F) ⊕ F` and `1`-dimensional
affine subspaces `Configuration.AffinePlaneLine F`. -/
noncomputable def slopeInterceptLineEquiv : (F × F) ⊕ F ≃ AffinePlaneLine F :=
  Equiv.ofBijective (slopeInterceptToLine F) (slopeInterceptToLine_bijective F)

variable {F}

/-- Membership on a non-vertical coordinate line `Sum.inl (m, b)` is `p.2 = p.1 * m + b`. -/
@[grind =] theorem mem_slopeInterceptLineEquiv_inl (p : F × F) (m b : F) :
    p ∈ slopeInterceptLineEquiv F (Sum.inl (m, b)) ↔ p.2 = p.1 * m + b := Iff.rfl

/-- Membership on a vertical coordinate line `Sum.inr c` is `p.1 = c`. -/
@[grind =] theorem mem_slopeInterceptLineEquiv_inr (p : F × F) (c : F) :
    p ∈ slopeInterceptLineEquiv F (Sum.inr c) ↔ p.1 = c := Iff.rfl

/-- Two non-vertical coordinate lines are parallel if and only if they have the same slope. -/
theorem parallel_slopeIntercept_inl_inl_iff (m₁ b₁ m₂ b₂ : F) :
    Parallel (F × F) (slopeInterceptLineEquiv F (Sum.inl (m₁, b₁)))
      (slopeInterceptLineEquiv F (Sum.inl (m₂, b₂))) ↔ m₁ = m₂ := by
  rw [parallel_iff]; constructor
  · rintro (heq | hdisj)
    · exact (Prod.ext_iff.mp (Sum.inl.inj ((slopeInterceptLineEquiv F).injective heq))).1
    · by_contra hm
      have hne : m₁ - m₂ ≠ 0 := sub_ne_zero.mpr hm
      let u : F := (b₂ - b₁) * (m₁ - m₂)⁻¹
      refine hdisj (u, u * m₁ + b₁) ⟨rfl, ?_⟩
      change u * m₁ + b₁ = u * m₂ + b₂
      have hdiff : u * (m₁ - m₂) = b₂ - b₁ := by simp [u, inv_mul_cancel_right₀ hne]
      linear_combination hdiff
  · rintro rfl
    by_cases hb : b₁ = b₂
    · exact Or.inl (by rw [hb])
    · refine Or.inr fun p ⟨hp₁, hp₂⟩ ↦ hb ?_
      change p.2 = p.1 * m₁ + b₁ at hp₁; change p.2 = p.1 * m₁ + b₂ at hp₂
      linear_combination hp₂ - hp₁

/-- A non-vertical coordinate line and a vertical coordinate line are never parallel. -/
theorem not_parallel_slopeIntercept_inl_inr (m b c : F) :
    ¬ Parallel (F × F) (slopeInterceptLineEquiv F (Sum.inl (m, b)))
      (slopeInterceptLineEquiv F (Sum.inr c)) := by
  rw [parallel_iff]; push Not
  refine ⟨fun h ↦ ?_, ⟨(c, c * m + b), rfl, rfl⟩⟩
  cases (slopeInterceptLineEquiv F).injective h

/-- Any two vertical coordinate lines are parallel. -/
theorem parallel_slopeIntercept_inr_inr (c₁ c₂ : F) :
    Parallel (F × F) (slopeInterceptLineEquiv F (Sum.inr c₁))
      (slopeInterceptLineEquiv F (Sum.inr c₂)) := by
  rw [parallel_iff]
  by_cases hc : c₁ = c₂
  · exact Or.inl (by rw [hc])
  · refine Or.inr fun p ⟨hp₁, hp₂⟩ ↦ hc ?_
    change p.1 = c₁ at hp₁; change p.1 = c₂ at hp₂; exact hp₁.symm.trans hp₂

variable (F) in
private noncomputable def slopeInterceptToDirection :
    F ⊕ Unit → Direction (F × F) (AffinePlaneLine F)
  | Sum.inl m => directionOf (F × F) (slopeInterceptLineEquiv F (Sum.inl (m, 0)))
  | Sum.inr () => directionOf (F × F) (slopeInterceptLineEquiv F (Sum.inr 0))

private lemma slopeInterceptToDirection_bijective :
    Function.Bijective (slopeInterceptToDirection F) := by
  constructor
  · rintro (m₁ | ⟨⟩) (m₂ | ⟨⟩) h
    · simp only [slopeInterceptToDirection, directionOf_eq_iff,
        parallel_slopeIntercept_inl_inl_iff] at h
      exact congrArg Sum.inl h
    · exfalso; simp only [slopeInterceptToDirection, directionOf_eq_iff] at h
      exact not_parallel_slopeIntercept_inl_inr m₁ 0 0 h
    · exfalso; simp only [slopeInterceptToDirection, directionOf_eq_iff] at h
      exact not_parallel_slopeIntercept_inl_inr m₂ 0 0 h.symm
    · rfl
  · intro d
    obtain ⟨l, rfl⟩ := directionOf_surjective (P := F × F) d
    obtain ⟨k, rfl⟩ := (slopeInterceptLineEquiv F).surjective l
    rcases k with ⟨m, b⟩ | c
    · exact ⟨Sum.inl m, by simp only [slopeInterceptToDirection, directionOf_eq_iff,
        parallel_slopeIntercept_inl_inl_iff]⟩
    · refine ⟨Sum.inr (), ?_⟩
      simp only [slopeInterceptToDirection, directionOf_eq_iff]
      exact parallel_slopeIntercept_inr_inr 0 c

variable (F) in
/-- Bijection between `F ⊕ Unit` (finite slopes `m` plus the vertical direction `()`) and the
directions of `(F × F, Configuration.AffinePlaneLine F)`. -/
noncomputable def slopeInterceptDirectionEquiv :
    F ⊕ Unit ≃ Direction (F × F) (AffinePlaneLine F) :=
  Equiv.ofBijective (slopeInterceptToDirection F) (slopeInterceptToDirection_bijective (F := F))

@[simp, grind =] theorem directionOf_slopeInterceptLineEquiv_inl (m b : F) :
    directionOf (F × F) (slopeInterceptLineEquiv F (Sum.inl (m, b))) =
      slopeInterceptDirectionEquiv F (Sum.inl m) := by
  simp only [slopeInterceptDirectionEquiv, Equiv.ofBijective_apply, slopeInterceptToDirection,
    directionOf_eq_iff, parallel_slopeIntercept_inl_inl_iff]

@[simp, grind =] theorem directionOf_slopeInterceptLineEquiv_inr (c : F) :
    directionOf (F × F) (slopeInterceptLineEquiv F (Sum.inr c)) =
      slopeInterceptDirectionEquiv F (Sum.inr ()) := by
  simp only [slopeInterceptDirectionEquiv, Equiv.ofBijective_apply, slopeInterceptToDirection,
    directionOf_eq_iff]
  exact parallel_slopeIntercept_inr_inr c 0

end SlopeIntercept

section AffineBridge

variable {F P L : Type*} [Field F] [Membership P L]

/-- **Slope–intercept affine coordinatization bridge.** Any configuration `(P, L)` parameterized
by `eP : F × F ≃ P` and `eL : (F × F) ⊕ F ≃ L` with the standard slope–intercept incidences is
isomorphic to the coordinate affine plane `(F × F, Configuration.AffinePlaneLine F)`. -/
noncomputable def isoCoordAffinePlaneOfSlopeIntercept
    (eP : F × F ≃ P) (eL : (F × F) ⊕ F ≃ L)
    (h_inl : ∀ u v m b : F, eP (u, v) ∈ eL (Sum.inl (m, b)) ↔ v = u * m + b)
    (h_inr : ∀ u v c : F, eP (u, v) ∈ eL (Sum.inr c) ↔ u = c) :
    Iso P L (F × F) (AffinePlaneLine F) where
  pointEquiv := eP.symm
  lineEquiv := eL.symm.trans (slopeInterceptLineEquiv F)
  mem_iff' {p l} := by
    obtain ⟨⟨u, v⟩, rfl⟩ := eP.surjective p
    obtain ⟨k, rfl⟩ := eL.surjective l
    simp only [Equiv.symm_apply_apply, Equiv.trans_apply]
    rcases k with ⟨m, b⟩ | c
    · simp only [mem_affinePlaneLine_iff, h_inl]; rfl
    · simp only [mem_affinePlaneLine_iff, h_inr]; rfl

/-- Point bijection underlying `isoCoordAffinePlaneOfSlopeIntercept`. -/
@[simp] theorem isoCoordAffinePlaneOfSlopeIntercept_pointEquiv
    (eP : F × F ≃ P) (eL : (F × F) ⊕ F ≃ L)
    (h_inl : ∀ u v m b : F, eP (u, v) ∈ eL (Sum.inl (m, b)) ↔ v = u * m + b)
    (h_inr : ∀ u v c : F, eP (u, v) ∈ eL (Sum.inr c) ↔ u = c) :
    (isoCoordAffinePlaneOfSlopeIntercept eP eL h_inl h_inr).pointEquiv = eP.symm := by
  simp only [isoCoordAffinePlaneOfSlopeIntercept]

/-- Line bijection underlying `isoCoordAffinePlaneOfSlopeIntercept`. -/
@[simp] theorem isoCoordAffinePlaneOfSlopeIntercept_lineEquiv
    (eP : F × F ≃ P) (eL : (F × F) ⊕ F ≃ L)
    (h_inl : ∀ u v m b : F, eP (u, v) ∈ eL (Sum.inl (m, b)) ↔ v = u * m + b)
    (h_inr : ∀ u v c : F, eP (u, v) ∈ eL (Sum.inr c) ↔ u = c) :
    (isoCoordAffinePlaneOfSlopeIntercept eP eL h_inl h_inr).lineEquiv =
      eL.symm.trans (slopeInterceptLineEquiv F) := by
  simp only [isoCoordAffinePlaneOfSlopeIntercept]

/-- **Definition 1 affine-plane theorem from slope–intercept coordinates.** Any configuration
`(P, L)` satisfying the slope–intercept incidence axioms over a field `F` is a combinatorial
`Configuration.AffinePlane`. -/
theorem affinePlane_of_slopeIntercept
    (eP : F × F ≃ P) (eL : (F × F) ⊕ F ≃ L)
    (h_inl : ∀ u v m b : F, eP (u, v) ∈ eL (Sum.inl (m, b)) ↔ v = u * m + b)
    (h_inr : ∀ u v c : F, eP (u, v) ∈ eL (Sum.inr c) ↔ u = c) : AffinePlane P L :=
  (isoCoordAffinePlaneOfSlopeIntercept eP eL h_inl h_inr).symm.affinePlane

/-- Over any finite field `F`, an affine plane coordinatized by slope–intercept coordinates has
affine order `Nat.card F`. -/
theorem affineOrder_of_slopeIntercept [Finite F] [AffinePlane P L]
    (eP : F × F ≃ P) (eL : (F × F) ⊕ F ≃ L)
    (h_inl : ∀ u v m b : F, eP (u, v) ∈ eL (Sum.inl (m, b)) ↔ v = u * m + b)
    (h_inr : ∀ u v c : F, eP (u, v) ∈ eL (Sum.inr c) ↔ u = c) :
    AffinePlane.order P L = Nat.card F := by
  have _ : Finite L := Finite.of_equiv _ eL
  have e := isoCoordAffinePlaneOfSlopeIntercept eP eL h_inl h_inr
  exact e.affineOrder_eq.symm.trans (affineOrder_coord_eq_card F)

end AffineBridge

section ProjectiveBridge

variable {F P' L' : Type*} [Field F] [Membership P' L']

private noncomputable def completionLineEquivOfSlopeIntercept :
    ((F × F) ⊕ F) ⊕ Unit ≃ CompletionLine (AffinePlaneLine F) where
  toFun
    | Sum.inl k => some (slopeInterceptLineEquiv F k)
    | Sum.inr () => none
  invFun
    | some l => Sum.inl ((slopeInterceptLineEquiv F).symm l)
    | none => Sum.inr ()
  left_inv | Sum.inl _ => by simp | Sum.inr () => rfl
  right_inv | some _ => by simp | none => rfl

private def completionIsoOfAffineIso {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
    [AffinePlane P₁ L₁] [AffinePlane P₂ L₂] (e : Iso P₁ L₁ P₂ L₂) :
    Iso (CompletionPoint P₁ L₁) (CompletionLine L₁)
      (CompletionPoint P₂ L₂) (CompletionLine L₂) :=
  let dirEquiv : Direction P₁ L₁ ≃ Direction P₂ L₂ :=
    { toFun := Quotient.map' e.lineEquiv (fun _ _ h ↦ e.parallel_iff.mpr h)
      invFun := Quotient.map' e.lineEquiv.symm (fun _ _ h ↦ e.symm.parallel_iff.mpr h)
      left_inv := fun d ↦ by
        obtain ⟨l, rfl⟩ := directionOf_surjective (P := P₁) d
        change directionOf P₁ (e.lineEquiv.symm (e.lineEquiv l)) = directionOf P₁ l
        rw [e.lineEquiv.symm_apply_apply]
      right_inv := fun d ↦ by
        obtain ⟨l, rfl⟩ := directionOf_surjective (P := P₂) d
        change directionOf P₂ (e.lineEquiv (e.lineEquiv.symm l)) = directionOf P₂ l
        rw [e.lineEquiv.apply_symm_apply] }
  { pointEquiv := e.pointEquiv.sumCongr dirEquiv
    lineEquiv := Equiv.optionCongr e.lineEquiv
    mem_iff' := fun {p l} ↦ by
      rcases p with p | d <;> rcases l with _ | l
      · exact Iff.rfl
      · exact e.mem_iff
      · exact Iff.rfl
      · change directionOf P₂ (e.lineEquiv l) = dirEquiv d ↔ directionOf P₁ l = d
        have hdir : dirEquiv (directionOf P₁ l) = directionOf P₂ (e.lineEquiv l) := rfl
        rw [← hdir, dirEquiv.injective.eq_iff] }

/-- **Slope–intercept projective completion bridge.** Any configuration `(P', L')` parameterized by
`eP' : (F × F) ⊕ (F ⊕ Unit) ≃ P'` and `eL' : ((F × F) ⊕ F) ⊕ Unit ≃ L'` satisfying the standard
projective completion incidences is isomorphic to the projective completion of
`(F × F, Configuration.AffinePlaneLine F)`. -/
noncomputable def isoCompletionProjectivePlaneOfSlopeIntercept
    (eP' : (F × F) ⊕ (F ⊕ Unit) ≃ P') (eL' : ((F × F) ⊕ F) ⊕ Unit ≃ L')
    (h_aff_inl : ∀ u v m b : F,
      eP' (Sum.inl (u, v)) ∈ eL' (Sum.inl (Sum.inl (m, b))) ↔ v = u * m + b)
    (h_aff_inr : ∀ u v c : F,
      eP' (Sum.inl (u, v)) ∈ eL' (Sum.inl (Sum.inr c)) ↔ u = c)
    (h_aff_inf : ∀ u v : F, ¬ (eP' (Sum.inl (u, v)) ∈ eL' (Sum.inr ())))
    (h_dir_inl_inl : ∀ m' m b : F,
      eP' (Sum.inr (Sum.inl m')) ∈ eL' (Sum.inl (Sum.inl (m, b))) ↔ m' = m)
    (h_dir_inl_inr : ∀ m' c : F, ¬ (eP' (Sum.inr (Sum.inl m')) ∈ eL' (Sum.inl (Sum.inr c))))
    (h_dir_inl_inf : ∀ m' : F, eP' (Sum.inr (Sum.inl m')) ∈ eL' (Sum.inr ()))
    (h_dir_inr_inl : ∀ m b : F,
      ¬ (eP' (Sum.inr (Sum.inr ())) ∈ eL' (Sum.inl (Sum.inl (m, b)))))
    (h_dir_inr_inr : ∀ c : F, eP' (Sum.inr (Sum.inr ())) ∈ eL' (Sum.inl (Sum.inr c)))
    (h_dir_inr_inf : eP' (Sum.inr (Sum.inr ())) ∈ eL' (Sum.inr ())) :
    Iso P' L' (CompletionPoint (F × F) (AffinePlaneLine F))
      (CompletionLine (AffinePlaneLine F)) where
  pointEquiv :=
    eP'.symm.trans (Equiv.sumCongr (Equiv.refl (F × F)) (slopeInterceptDirectionEquiv F))
  lineEquiv := eL'.symm.trans (completionLineEquivOfSlopeIntercept (F := F))
  mem_iff' {p l} := by
    obtain ⟨p₀, rfl⟩ := eP'.surjective p
    obtain ⟨l₀, rfl⟩ := eL'.surjective l
    simp only [Equiv.symm_apply_apply, Equiv.trans_apply, Equiv.sumCongr_apply]
    rcases p₀ with ⟨u, v⟩ | (m' | ⟨⟩) <;> rcases l₀ with (⟨m, b⟩ | c) | ⟨⟩
    · change Sum.inl (u, v) ∈ some (slopeInterceptLineEquiv F (Sum.inl (m, b))) ↔ _
      rw [inl_mem_some_iff, mem_slopeInterceptLineEquiv_inl, h_aff_inl]
    · change Sum.inl (u, v) ∈ some (slopeInterceptLineEquiv F (Sum.inr c)) ↔ _
      rw [inl_mem_some_iff, mem_slopeInterceptLineEquiv_inr, h_aff_inr]
    · change Sum.inl (u, v) ∈ (none : CompletionLine (AffinePlaneLine F)) ↔ _
      simp [h_aff_inf]
    · change Sum.inr (slopeInterceptDirectionEquiv F (Sum.inl m')) ∈
          some (slopeInterceptLineEquiv F (Sum.inl (m, b))) ↔ _
      simp [inr_mem_some_iff, eq_comm, h_dir_inl_inl]
    · change Sum.inr (slopeInterceptDirectionEquiv F (Sum.inl m')) ∈
          some (slopeInterceptLineEquiv F (Sum.inr c)) ↔ _
      simp [inr_mem_some_iff, h_dir_inl_inr]
    · change Sum.inr (slopeInterceptDirectionEquiv F (Sum.inl m')) ∈
          (none : CompletionLine (AffinePlaneLine F)) ↔ _
      simp [h_dir_inl_inf]
    · change Sum.inr (slopeInterceptDirectionEquiv F (Sum.inr ())) ∈
          some (slopeInterceptLineEquiv F (Sum.inl (m, b))) ↔ _
      simp [inr_mem_some_iff, h_dir_inr_inl]
    · change Sum.inr (slopeInterceptDirectionEquiv F (Sum.inr ())) ∈
          some (slopeInterceptLineEquiv F (Sum.inr c)) ↔ _
      simp [inr_mem_some_iff, h_dir_inr_inr]
    · change Sum.inr (slopeInterceptDirectionEquiv F (Sum.inr ())) ∈
          (none : CompletionLine (AffinePlaneLine F)) ↔ _
      simp [h_dir_inr_inf]

/-- Given an affine plane `(P, L)` coordinatized by `(eP, eL)` and a projective plane `(P', L')`
satisfying the standard projective completion incidences over `F`, construct an explicit incidence
isomorphism from `(P', L')` to the projective completion `(CompletionPoint P L, CompletionLine L)`
of `(P, L)`. -/
noncomputable def isoCompletionOfSlopeIntercept {P L : Type*} [Membership P L] [AffinePlane P L]
    (eP : F × F ≃ P) (eL : (F × F) ⊕ F ≃ L)
    (h_inl : ∀ u v m b : F, eP (u, v) ∈ eL (Sum.inl (m, b)) ↔ v = u * m + b)
    (h_inr : ∀ u v c : F, eP (u, v) ∈ eL (Sum.inr c) ↔ u = c)
    (eP' : (F × F) ⊕ (F ⊕ Unit) ≃ P') (eL' : ((F × F) ⊕ F) ⊕ Unit ≃ L')
    (h_aff_inl : ∀ u v m b : F,
      eP' (Sum.inl (u, v)) ∈ eL' (Sum.inl (Sum.inl (m, b))) ↔ v = u * m + b)
    (h_aff_inr : ∀ u v c : F,
      eP' (Sum.inl (u, v)) ∈ eL' (Sum.inl (Sum.inr c)) ↔ u = c)
    (h_aff_inf : ∀ u v : F, ¬ (eP' (Sum.inl (u, v)) ∈ eL' (Sum.inr ())))
    (h_dir_inl_inl : ∀ m' m b : F,
      eP' (Sum.inr (Sum.inl m')) ∈ eL' (Sum.inl (Sum.inl (m, b))) ↔ m' = m)
    (h_dir_inl_inr : ∀ m' c : F, ¬ (eP' (Sum.inr (Sum.inl m')) ∈ eL' (Sum.inl (Sum.inr c))))
    (h_dir_inl_inf : ∀ m' : F, eP' (Sum.inr (Sum.inl m')) ∈ eL' (Sum.inr ()))
    (h_dir_inr_inl : ∀ m b : F,
      ¬ (eP' (Sum.inr (Sum.inr ())) ∈ eL' (Sum.inl (Sum.inl (m, b)))))
    (h_dir_inr_inr : ∀ c : F, eP' (Sum.inr (Sum.inr ())) ∈ eL' (Sum.inl (Sum.inr c)))
    (h_dir_inr_inf : eP' (Sum.inr (Sum.inr ())) ∈ eL' (Sum.inr ())) :
    Iso P' L' (CompletionPoint P L) (CompletionLine L) :=
  (isoCompletionProjectivePlaneOfSlopeIntercept eP' eL' h_aff_inl h_aff_inr h_aff_inf
    h_dir_inl_inl h_dir_inl_inr h_dir_inl_inf h_dir_inr_inl h_dir_inr_inr h_dir_inr_inf).trans
    (completionIsoOfAffineIso (isoCoordAffinePlaneOfSlopeIntercept eP eL h_inl h_inr).symm)

/-- Any configuration `(P', L')` satisfying the projective slope–intercept completion incidences
over a field `F` is a combinatorial `Configuration.ProjectivePlane`. -/
@[instance_reducible]
noncomputable def projectivePlaneOfSlopeIntercept
    (eP' : (F × F) ⊕ (F ⊕ Unit) ≃ P') (eL' : ((F × F) ⊕ F) ⊕ Unit ≃ L')
    (h_aff_inl : ∀ u v m b : F,
      eP' (Sum.inl (u, v)) ∈ eL' (Sum.inl (Sum.inl (m, b))) ↔ v = u * m + b)
    (h_aff_inr : ∀ u v c : F,
      eP' (Sum.inl (u, v)) ∈ eL' (Sum.inl (Sum.inr c)) ↔ u = c)
    (h_aff_inf : ∀ u v : F, ¬ (eP' (Sum.inl (u, v)) ∈ eL' (Sum.inr ())))
    (h_dir_inl_inl : ∀ m' m b : F,
      eP' (Sum.inr (Sum.inl m')) ∈ eL' (Sum.inl (Sum.inl (m, b))) ↔ m' = m)
    (h_dir_inl_inr : ∀ m' c : F, ¬ (eP' (Sum.inr (Sum.inl m')) ∈ eL' (Sum.inl (Sum.inr c))))
    (h_dir_inl_inf : ∀ m' : F, eP' (Sum.inr (Sum.inl m')) ∈ eL' (Sum.inr ()))
    (h_dir_inr_inl : ∀ m b : F,
      ¬ (eP' (Sum.inr (Sum.inr ())) ∈ eL' (Sum.inl (Sum.inl (m, b)))))
    (h_dir_inr_inr : ∀ c : F, eP' (Sum.inr (Sum.inr ())) ∈ eL' (Sum.inl (Sum.inr c)))
    (h_dir_inr_inf : eP' (Sum.inr (Sum.inr ())) ∈ eL' (Sum.inr ())) :
    ProjectivePlane P' L' :=
  (isoCompletionProjectivePlaneOfSlopeIntercept eP' eL' h_aff_inl h_aff_inr h_aff_inf
    h_dir_inl_inl h_dir_inl_inr h_dir_inl_inf h_dir_inr_inl h_dir_inr_inr
    h_dir_inr_inf).symm.projectivePlane

/-- Over any finite field `F`, a projective plane satisfying the projective slope–intercept
completion incidences has projective order `Nat.card F`. -/
theorem projectiveOrder_of_slopeIntercept [Finite F] [ProjectivePlane P' L']
    (eP' : (F × F) ⊕ (F ⊕ Unit) ≃ P') (eL' : ((F × F) ⊕ F) ⊕ Unit ≃ L')
    (h_aff_inl : ∀ u v m b : F,
      eP' (Sum.inl (u, v)) ∈ eL' (Sum.inl (Sum.inl (m, b))) ↔ v = u * m + b)
    (h_aff_inr : ∀ u v c : F,
      eP' (Sum.inl (u, v)) ∈ eL' (Sum.inl (Sum.inr c)) ↔ u = c)
    (h_aff_inf : ∀ u v : F, ¬ (eP' (Sum.inl (u, v)) ∈ eL' (Sum.inr ())))
    (h_dir_inl_inl : ∀ m' m b : F,
      eP' (Sum.inr (Sum.inl m')) ∈ eL' (Sum.inl (Sum.inl (m, b))) ↔ m' = m)
    (h_dir_inl_inr : ∀ m' c : F, ¬ (eP' (Sum.inr (Sum.inl m')) ∈ eL' (Sum.inl (Sum.inr c))))
    (h_dir_inl_inf : ∀ m' : F, eP' (Sum.inr (Sum.inl m')) ∈ eL' (Sum.inr ()))
    (h_dir_inr_inl : ∀ m b : F,
      ¬ (eP' (Sum.inr (Sum.inr ())) ∈ eL' (Sum.inl (Sum.inl (m, b)))))
    (h_dir_inr_inr : ∀ c : F, eP' (Sum.inr (Sum.inr ())) ∈ eL' (Sum.inl (Sum.inr c)))
    (h_dir_inr_inf : eP' (Sum.inr (Sum.inr ())) ∈ eL' (Sum.inr ())) :
    ProjectivePlane.order P' L' = Nat.card F := by
  have _ : Finite P' := Finite.of_equiv _ eP'
  have _ : Finite L' := Finite.of_equiv _ eL'
  have _ : Finite (AffinePlaneLine F) := Finite.of_equiv _ (slopeInterceptLineEquiv F)
  have _ : Finite (CompletionPoint (F × F) (AffinePlaneLine F)) := inferInstance
  have _ : Finite (CompletionLine (AffinePlaneLine F)) := inferInstance
  have e := isoCompletionProjectivePlaneOfSlopeIntercept eP' eL' h_aff_inl h_aff_inr h_aff_inf
    h_dir_inl_inl h_dir_inl_inr h_dir_inl_inf h_dir_inr_inl h_dir_inr_inr h_dir_inr_inf
  rw [← e.order_eq, projectiveOrder_completion_eq, affineOrder_coord_eq_card F]

end ProjectiveBridge

end ConfigPart
end Papers.arxiv_1903_04287
