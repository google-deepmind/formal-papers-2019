module

public import Papers.arxiv_1903_04287.TernionSubmodules

import Mathlib.Tactic.LinearCombination

/-!
# Lower-Right `2 × 2` Block Bridge and Outlier-Avoiding Non-Free Submodules of `²T₃(q)`

This module formalizes the lower-right `2 × 2` block bridge for `OrderThreeRing R` and the
classification and enumeration of all outlier-avoiding non-free cyclic submodules of
`OrderThreeRing F × OrderThreeRing F` (Proposition 3, lines 639–870 of Edyta Bartnicka and Metod
Saniga, *Affine and Projective Planes Linked with Projective Lines over Certain Rings of Lower
Triangular Matrices*, `arXiv:1903.04287v2`), under standard Lean axioms.

## Main declarations

* **Order-`3` lower-triangular carrier and lower-right `2 × 2` block bridge**:
  `OrderThreeRing`, `lowerRight2RingHom`, `lowerRight2RingHom_def`,
  `lowerRight2RingHom_mkLower3`, `embedLowerRight2`, `embedLowerRight2_def`,
  `embedLowerRight2_mkLower2`, `embedLowerRight2_one`, `embedLowerRight2_mul`,
  `lowerRight2RingHom_embedLowerRight2`, `embedLowerRight2_mul_mkLower3_zero`,
  `embedLowerRight2Unit`, `coe_embedLowerRight2Unit`.
* **Outlier-avoiding non-free cyclic submodules of `²T₃(F)`**:
  `IsOrderThreeOutlierAvoidingNonFree`, `isOrderThreeOutlierAvoidingNonFree_def`,
  `isOrderThreeOutlierAvoidingNonFree_iff`,
  `isOrderThreeOutlierAvoidingNonFree_iff_not_le_outlier`,
  `orderThreeAffineFirstSubset1`, `orderThreeAffineFirstSubset2`,
  `orderThreeAffineParamSubset1`, `orderThreeAffineParamSubset2`,
  `orderThreeAffineFirstSet`, `orderThreeAffineParamSet`,
  `IsOrderThreeCanonicalAffinePair`, `isOrderThreeCanonicalAffinePair_def`,
  `isOrderThreeCanonicalAffinePair_iff`,
  `cyclicSubmodule_eq_iff_of_isOrderThreeCanonicalAffinePair`,
  `isOrderThreeOutlierAvoidingNonFree_iff_lowerRight2`,
  `orderThreeAffineFirstSubset1Equiv`, `orderThreeAffineFirstSubset2Equiv`,
  `orderThreeAffineParamSubset1Equiv`, `orderThreeAffineParamSubset2Equiv`,
  `card_orderThreeAffineFirstSubset1`, `card_orderThreeAffineFirstSubset2`,
  `card_orderThreeAffineParamSubset1`, `card_orderThreeAffineParamSubset2`,
  `orderThreeAffineSubset`, `pairwise_disjoint_orderThreeAffineSubset`,
  `disjoint_orderThreeAffineFirstSet_orderThreeAffineParamSet`,
  `pairwise_disjoint_orderThreeAffineParamSet`,
  `setOf_isOrderThreeOutlierAvoidingNonFree_eq`,
  `card_isOrderThreeOutlierAvoidingNonFree`,
  `card_isOrderThreeOutlierAvoidingNonFree_zmodTwo`.

## Source correspondence

* `arXiv:1903.04287` (lines 639–870):
  `IsOrderThreeOutlierAvoidingNonFree`,
  `isOrderThreeOutlierAvoidingNonFree_iff_not_le_outlier`,
  `orderThreeAffineFirstSubset1`, `orderThreeAffineFirstSubset2`,
  `orderThreeAffineParamSubset1`, `orderThreeAffineParamSubset2`,
  `orderThreeAffineFirstSet`, `orderThreeAffineParamSet`,
  `IsOrderThreeCanonicalAffinePair`,
  `isOrderThreeOutlierAvoidingNonFree_iff_lowerRight2`,
  `orderThreeAffineFirstSubset1Equiv`, `orderThreeAffineFirstSubset2Equiv`,
  `orderThreeAffineParamSubset1Equiv`, `orderThreeAffineParamSubset2Equiv`,
  `pairwise_disjoint_orderThreeAffineSubset`,
  `setOf_isOrderThreeOutlierAvoidingNonFree_eq`,
  `card_isOrderThreeOutlierAvoidingNonFree`.

## Formalization Notes

* Line 713 (case `1.1.2`): the `(3, 2)` entry of `A` is written `-r_{31}p_{11}^{-1}r_{11}+r_{31}`
  instead of `-p_{31}p_{11}^{-1}r_{11}+r_{31}`; line 721 writes `y_{33}=0` for `r_{33}=0`;
  line 860 misnumbers `3.3.2` as `3.2.2`.
-/

public section

namespace Papers.arxiv_1903_04287
open Matrix

/-! ### 1. Order-`3` lower-triangular carrier and lower-right `2 × 2` ring projection -/

/-- The ring `T_3(R)` of `3 × 3` lower-triangular matrices over `R`. -/
abbrev OrderThreeRing (R : Type*) [Ring R] : Subring (Matrix (Fin 3) (Fin 3) R) :=
  Matrix.lowerTriangularSubring (Fin 3) R

local notation "OrderThreeSub " F =>
  Submodule (OrderThreeRing F) (OrderThreeRing F × OrderThreeRing F)

section LowerRight2

/-- Ring homomorphism `OrderThreeRing R →+* TernionRing R` extracting the lower-right `2 × 2`
lower-triangular block. -/
@[expose] def lowerRight2RingHom (R : Type*) [Ring R] : OrderThreeRing R →+* TernionRing R where
  toFun X := mkLower2 (X.1 1 1) (X.1 2 1) (X.1 2 2)
  map_one' := by rw [← mkLower3_one, ← mkLower2_one]; rfl
  map_mul' X Y := by
    have hmul : X * Y = mkLower3 (X.1 0 0) (X.1 1 0) (X.1 1 1) (X.1 2 0) (X.1 2 1) (X.1 2 2) *
        mkLower3 (Y.1 0 0) (Y.1 1 0) (Y.1 1 1) (Y.1 2 0) (Y.1 2 1) (Y.1 2 2) := by
      rw [← eq_mkLower3 X, ← eq_mkLower3 Y]
    rw [hmul, mkLower3_mul, mkLower2_mul]; rfl
  map_zero' := by rw [← mkLower3_zero, ← mkLower2_zero]; rfl
  map_add' X Y := by
    have hadd : X + Y = mkLower3 (X.1 0 0) (X.1 1 0) (X.1 1 1) (X.1 2 0) (X.1 2 1) (X.1 2 2) +
        mkLower3 (Y.1 0 0) (Y.1 1 0) (Y.1 1 1) (Y.1 2 0) (Y.1 2 1) (Y.1 2 2) := by
      rw [← eq_mkLower3 X, ← eq_mkLower3 Y]
    rw [hadd, mkLower3_add, mkLower2_add]; rfl

/-- Definitional unfolding of `lowerRight2RingHom`. -/
theorem lowerRight2RingHom_def (R : Type*) [Ring R] (X : OrderThreeRing R) :
    lowerRight2RingHom R X = mkLower2 (X.1 1 1) (X.1 2 1) (X.1 2 2) := rfl

variable {R : Type*} [Ring R]

@[simp, grind =] theorem lowerRight2RingHom_mkLower3 (a₁₁ a₂₁ a₂₂ a₃₁ a₃₂ a₃₃ : R) :
    lowerRight2RingHom R (mkLower3 a₁₁ a₂₁ a₂₂ a₃₁ a₃₂ a₃₃) = mkLower2 a₂₂ a₃₂ a₃₃ := rfl
@[simp, grind =] theorem lowerRight2RingHom_apply_00 (X : OrderThreeRing R) :
    (lowerRight2RingHom R X).1 0 0 = X.1 1 1 := rfl
@[simp, grind =] theorem lowerRight2RingHom_apply_10 (X : OrderThreeRing R) :
    (lowerRight2RingHom R X).1 1 0 = X.1 2 1 := rfl
@[simp, grind =] theorem lowerRight2RingHom_apply_11 (X : OrderThreeRing R) :
    (lowerRight2RingHom R X).1 1 1 = X.1 2 2 := rfl

/-- Block-diagonal embedding `1 ⊕ B` of `B : TernionRing R` into `OrderThreeRing R`. -/
@[expose] def embedLowerRight2 (B : TernionRing R) : OrderThreeRing R :=
  mkLower3 1 0 (B.1 0 0) 0 (B.1 1 0) (B.1 1 1)

/-- Definitional unfolding of `embedLowerRight2`. -/
theorem embedLowerRight2_def (B : TernionRing R) :
    embedLowerRight2 B = mkLower3 1 0 (B.1 0 0) 0 (B.1 1 0) (B.1 1 1) := rfl

@[simp, grind =] theorem embedLowerRight2_mkLower2 (b₁₁ b₂₁ b₂₂ : R) :
    embedLowerRight2 (mkLower2 b₁₁ b₂₁ b₂₂) = mkLower3 1 0 b₁₁ 0 b₂₁ b₂₂ := rfl

@[simp] theorem embedLowerRight2_one : embedLowerRight2 (1 : TernionRing R) = 1 := by
  rw [← mkLower2_one, embedLowerRight2_mkLower2, mkLower3_one]

@[simp] theorem embedLowerRight2_mul (B C : TernionRing R) :
    embedLowerRight2 (B * C) = embedLowerRight2 B * embedLowerRight2 C := by
  conv_lhs => rw [eq_mkLower2 B, eq_mkLower2 C]
  conv_rhs => rw [eq_mkLower2 B, eq_mkLower2 C]
  simp

@[simp, grind =] theorem lowerRight2RingHom_embedLowerRight2 (B : TernionRing R) :
    lowerRight2RingHom R (embedLowerRight2 B) = B :=
  (eq_mkLower2 B).symm

/-- Left multiplication by `embedLowerRight2 B` on `mkLower3 0 p₂₁ p₂₂ p₃₁ p₃₂ p₃₃` acts on
`(p₂₁, p₃₁)` and on the lower-right `2 × 2` block via `B`. -/
@[simp] theorem embedLowerRight2_mul_mkLower3_zero (B : TernionRing R)
    (p₂₁ p₂₂ p₃₁ p₃₂ p₃₃ : R) :
    embedLowerRight2 B * mkLower3 0 p₂₁ p₂₂ p₃₁ p₃₂ p₃₃ =
      mkLower3 0 (B.1 0 0 * p₂₁) ((B * mkLower2 p₂₂ p₃₂ p₃₃).1 0 0)
        (B.1 1 0 * p₂₁ + B.1 1 1 * p₃₁) ((B * mkLower2 p₂₂ p₃₂ p₃₃).1 1 0)
        ((B * mkLower2 p₂₂ p₃₂ p₃₃).1 1 1) := by
  conv_lhs => rw [eq_mkLower2 B]
  conv_rhs => rw [eq_mkLower2 B]
  simp

/-- Lift a unit `u : (TernionRing R)ˣ` to `(OrderThreeRing R)ˣ` via `embedLowerRight2`. -/
@[expose] def embedLowerRight2Unit (u : (TernionRing R)ˣ) : (OrderThreeRing R)ˣ where
  val := embedLowerRight2 u.1
  inv := embedLowerRight2 u⁻¹.1
  val_inv := by rw [← embedLowerRight2_mul, Units.mul_inv, embedLowerRight2_one]
  inv_val := by rw [← embedLowerRight2_mul, Units.inv_mul, embedLowerRight2_one]

@[simp, grind =] theorem coe_embedLowerRight2Unit (u : (TernionRing R)ˣ) :
    (embedLowerRight2Unit u : OrderThreeRing R) = embedLowerRight2 u.1 := rfl

end LowerRight2

/-! ### 2. Outlier-avoiding non-free cyclic submodules of `²T₃(F)` -/

/-- A submodule `M` of `OrderThreeRing F × OrderThreeRing F` is *outlier-avoiding non-free*
if it is cyclic, non-free, and not contained in any non-unimodular free cyclic submodule. -/
@[expose] def IsOrderThreeOutlierAvoidingNonFree {F : Type*} [Ring F]
    (M : OrderThreeSub F) : Prop :=
  (∃ P R, M = cyclicSubmodule P R) ∧ ¬ IsFreeCyclicSubmodule M ∧
    ∀ N, IsFreeCyclicSubmodule N → (∃ X Y, ¬ IsUnimodularPair X Y ∧ N = cyclicSubmodule X Y) →
      ¬ (M ≤ N)

/-- Definitional unfolding of `IsOrderThreeOutlierAvoidingNonFree`. -/
theorem isOrderThreeOutlierAvoidingNonFree_def {F : Type*} [Ring F] (M : OrderThreeSub F) :
    IsOrderThreeOutlierAvoidingNonFree M = ((∃ P R, M = cyclicSubmodule P R) ∧
      ¬ IsFreeCyclicSubmodule M ∧
      ∀ N, IsFreeCyclicSubmodule N → (∃ X Y, ¬ IsUnimodularPair X Y ∧ N = cyclicSubmodule X Y) →
        ¬ (M ≤ N)) := rfl

@[simp, grind =] theorem isOrderThreeOutlierAvoidingNonFree_iff {F : Type*} [Ring F]
    {M : OrderThreeSub F} :
    IsOrderThreeOutlierAvoidingNonFree M ↔ (∃ P R, M = cyclicSubmodule P R) ∧
      ¬ IsFreeCyclicSubmodule M ∧
      ∀ N, IsFreeCyclicSubmodule N → (∃ X Y, ¬ IsUnimodularPair X Y ∧ N = cyclicSubmodule X Y) →
        ¬ (M ≤ N) := Iff.rfl

/-- Over a finite field `F`, `IsOrderThreeOutlierAvoidingNonFree M` is equivalent to being a
non-free cyclic submodule not contained in any free cyclic submodule generated by an outlier. -/
theorem isOrderThreeOutlierAvoidingNonFree_iff_not_le_outlier {F : Type*} [Field F] [Finite F]
    {M : OrderThreeSub F} :
    IsOrderThreeOutlierAvoidingNonFree M ↔ (∃ P R, M = cyclicSubmodule P R) ∧
      ¬ IsFreeCyclicSubmodule M ∧
      ∀ N, IsFreeCyclicSubmodule N → (∃ X Y, IsOutlier X Y ∧ N = cyclicSubmodule X Y) →
        ¬ (M ≤ N) := by
  rw [isOrderThreeOutlierAvoidingNonFree_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun N hfree ↦ ?_
  rw [hfree.exists_isOutlier_iff_exists_not_isUnimodularPair]

/-- First-type `q²` subset family of outlier-avoiding non-free cyclic submodules parameterized by
`(r₃₂, r₃₃)`. -/
@[expose] def orderThreeAffineFirstSubset1 {F : Type*} [Ring F] (r₃₂ r₃₃ : F) :
    Set (OrderThreeSub F) :=
  {M | ∃ p₂₁ p₃₁ r₂₁ r₃₁ : F,
    M = cyclicSubmodule (mkLower3 0 p₂₁ 1 p₃₁ 0 1) (mkLower3 0 r₂₁ 0 r₃₁ r₃₂ r₃₃)}

/-- First-type `q` subset family of outlier-avoiding non-free cyclic submodules parameterized by
`r₃₂`. -/
@[expose] def orderThreeAffineFirstSubset2 {F : Type*} [Ring F] (r₃₂ : F) :
    Set (OrderThreeSub F) :=
  {M | ∃ p₂₁ p₃₁ r₂₁ r₃₁ : F,
    M = cyclicSubmodule (mkLower3 0 p₂₁ 1 p₃₁ 0 0) (mkLower3 0 r₂₁ 0 r₃₁ r₃₂ 1)}

/-- `k`-parameterized `q²` subset family of outlier-avoiding non-free cyclic submodules
parameterized by `(p₃₂, p₃₃)`. -/
@[expose] def orderThreeAffineParamSubset1 {F : Type*} [Ring F] (k p₃₂ p₃₃ : F) :
    Set (OrderThreeSub F) :=
  {M | ∃ p₂₁ p₃₁ r₂₁ r₃₁ : F,
    M = cyclicSubmodule (mkLower3 0 p₂₁ k p₃₁ p₃₂ p₃₃) (mkLower3 0 r₂₁ 1 r₃₁ 0 1)}

/-- `k`-parameterized `q` subset family of outlier-avoiding non-free cyclic submodules
parameterized by `p₃₂`. -/
@[expose] def orderThreeAffineParamSubset2 {F : Type*} [Ring F] (k p₃₂ : F) :
    Set (OrderThreeSub F) :=
  {M | ∃ p₂₁ p₃₁ r₂₁ r₃₁ : F,
    M = cyclicSubmodule (mkLower3 0 p₂₁ k p₃₁ p₃₂ 1) (mkLower3 0 r₂₁ 1 r₃₁ 0 0)}

/-- The first set of `q² + q` subsets of outlier-avoiding non-free cyclic submodules. -/
@[expose] def orderThreeAffineFirstSet (F : Type*) [Ring F] : Set (OrderThreeSub F) :=
  (⋃ r : F × F, orderThreeAffineFirstSubset1 r.1 r.2) ∪
    ⋃ r₃₂ : F, orderThreeAffineFirstSubset2 r₃₂

/-- The `k`-set of `q² + q` subsets of outlier-avoiding non-free cyclic submodules. -/
@[expose] def orderThreeAffineParamSet {F : Type*} [Ring F] (k : F) : Set (OrderThreeSub F) :=
  (⋃ p : F × F, orderThreeAffineParamSubset1 k p.1 p.2) ∪
    ⋃ p₃₂ : F, orderThreeAffineParamSubset2 k p₃₂

/-- Unified indexed family of the `(q + 1)(q² + q)` subsets of outlier-avoiding non-free
cyclic submodules. -/
@[expose] def orderThreeAffineSubset {F : Type*} [Ring F] :
    (Unit ⊕ F) × ((F × F) ⊕ F) → Set (OrderThreeSub F)
  | (Sum.inl (), Sum.inl (r₃₂, r₃₃)) => orderThreeAffineFirstSubset1 r₃₂ r₃₃
  | (Sum.inl (), Sum.inr r₃₂) => orderThreeAffineFirstSubset2 r₃₂
  | (Sum.inr k, Sum.inl (p₃₂, p₃₃)) => orderThreeAffineParamSubset1 k p₃₂ p₃₃
  | (Sum.inr k, Sum.inr p₃₂) => orderThreeAffineParamSubset2 k p₃₂

private def affineSubsetPair {F : Type*} [Ring F]
    (s : (Unit ⊕ F) × ((F × F) ⊕ F)) (t : F × F × F × F) :
    OrderThreeRing F × OrderThreeRing F :=
  match s with
  | (Sum.inl (), Sum.inl (r₃₂, r₃₃)) =>
      (mkLower3 0 t.1 1 t.2.1 0 1, mkLower3 0 t.2.2.1 0 t.2.2.2 r₃₂ r₃₃)
  | (Sum.inl (), Sum.inr r₃₂) =>
      (mkLower3 0 t.1 1 t.2.1 0 0, mkLower3 0 t.2.2.1 0 t.2.2.2 r₃₂ 1)
  | (Sum.inr k, Sum.inl (p₃₂, p₃₃)) =>
      (mkLower3 0 t.1 k t.2.1 p₃₂ p₃₃, mkLower3 0 t.2.2.1 1 t.2.2.2 0 1)
  | (Sum.inr k, Sum.inr p₃₂) =>
      (mkLower3 0 t.1 k t.2.1 p₃₂ 1, mkLower3 0 t.2.2.1 1 t.2.2.2 0 0)

/-- Canonical pair predicate matching the four explicit generator shapes of outlier-avoiding
non-free cyclic submodules. -/
@[expose] def IsOrderThreeCanonicalAffinePair {F : Type*} [Ring F]
    (P R : OrderThreeRing F) : Prop :=
  (∃ p₂₁ p₃₁ r₂₁ r₃₁ r₃₂ r₃₃ : F,
    P = mkLower3 0 p₂₁ 1 p₃₁ 0 1 ∧ R = mkLower3 0 r₂₁ 0 r₃₁ r₃₂ r₃₃) ∨
  (∃ p₂₁ p₃₁ r₂₁ r₃₁ r₃₂ : F,
    P = mkLower3 0 p₂₁ 1 p₃₁ 0 0 ∧ R = mkLower3 0 r₂₁ 0 r₃₁ r₃₂ 1) ∨
  (∃ k p₂₁ p₃₁ p₃₂ p₃₃ r₂₁ r₃₁ : F,
    P = mkLower3 0 p₂₁ k p₃₁ p₃₂ p₃₃ ∧ R = mkLower3 0 r₂₁ 1 r₃₁ 0 1) ∨
  (∃ k p₂₁ p₃₁ p₃₂ r₂₁ r₃₁ : F,
    P = mkLower3 0 p₂₁ k p₃₁ p₃₂ 1 ∧ R = mkLower3 0 r₂₁ 1 r₃₁ 0 0)

/-- Definitional unfolding of `IsOrderThreeCanonicalAffinePair`. -/
theorem isOrderThreeCanonicalAffinePair_def {F : Type*} [Ring F] (P R : OrderThreeRing F) :
    IsOrderThreeCanonicalAffinePair P R =
      ((∃ p₂₁ p₃₁ r₂₁ r₃₁ r₃₂ r₃₃ : F,
        P = mkLower3 0 p₂₁ 1 p₃₁ 0 1 ∧ R = mkLower3 0 r₂₁ 0 r₃₁ r₃₂ r₃₃) ∨
      (∃ p₂₁ p₃₁ r₂₁ r₃₁ r₃₂ : F,
        P = mkLower3 0 p₂₁ 1 p₃₁ 0 0 ∧ R = mkLower3 0 r₂₁ 0 r₃₁ r₃₂ 1) ∨
      (∃ k p₂₁ p₃₁ p₃₂ p₃₃ r₂₁ r₃₁ : F,
        P = mkLower3 0 p₂₁ k p₃₁ p₃₂ p₃₃ ∧ R = mkLower3 0 r₂₁ 1 r₃₁ 0 1) ∨
      (∃ k p₂₁ p₃₁ p₃₂ r₂₁ r₃₁ : F,
        P = mkLower3 0 p₂₁ k p₃₁ p₃₂ 1 ∧ R = mkLower3 0 r₂₁ 1 r₃₁ 0 0)) := rfl

@[simp, grind =] theorem isOrderThreeCanonicalAffinePair_iff {F : Type*} [Ring F]
    {P R : OrderThreeRing F} :
    IsOrderThreeCanonicalAffinePair P R ↔
      (∃ p₂₁ p₃₁ r₂₁ r₃₁ r₃₂ r₃₃ : F,
        P = mkLower3 0 p₂₁ 1 p₃₁ 0 1 ∧ R = mkLower3 0 r₂₁ 0 r₃₁ r₃₂ r₃₃) ∨
      (∃ p₂₁ p₃₁ r₂₁ r₃₁ r₃₂ : F,
        P = mkLower3 0 p₂₁ 1 p₃₁ 0 0 ∧ R = mkLower3 0 r₂₁ 0 r₃₁ r₃₂ 1) ∨
      (∃ k p₂₁ p₃₁ p₃₂ p₃₃ r₂₁ r₃₁ : F,
        P = mkLower3 0 p₂₁ k p₃₁ p₃₂ p₃₃ ∧ R = mkLower3 0 r₂₁ 1 r₃₁ 0 1) ∨
      (∃ k p₂₁ p₃₁ p₃₂ r₂₁ r₃₁ : F,
        P = mkLower3 0 p₂₁ k p₃₁ p₃₂ 1 ∧ R = mkLower3 0 r₂₁ 1 r₃₁ 0 0) := Iff.rfl

section OutlierAvoidingField

variable {F : Type*} [Field F]

private lemma lowerRight2_cyclicSubmodule_le {A P R X Y : OrderThreeRing F}
    (hAX : A * X = P) (hAY : A * Y = R) :
    lowerRight2RingHom F A * lowerRight2RingHom F X = lowerRight2RingHom F P ∧
      lowerRight2RingHom F A * lowerRight2RingHom F Y = lowerRight2RingHom F R :=
  ⟨by rw [← map_mul, hAX], by rw [← map_mul, hAY]⟩

private lemma canonicalAffinePair_lowerRight2_unimodular {P R : OrderThreeRing F}
    (h : IsOrderThreeCanonicalAffinePair P R) :
    P.1 0 0 = 0 ∧ R.1 0 0 = 0 ∧
      IsUnimodularPair (lowerRight2RingHom F P) (lowerRight2RingHom F R) := by
  rcases h with ⟨p₂₁, p₃₁, r₂₁, r₃₁, r₃₂, r₃₃, rfl, rfl⟩ |
      ⟨p₂₁, p₃₁, r₂₁, r₃₁, r₃₂, rfl, rfl⟩ |
      ⟨k, p₂₁, p₃₁, p₃₂, p₃₃, r₂₁, r₃₁, rfl, rfl⟩ |
      ⟨k, p₂₁, p₃₁, p₃₂, r₂₁, r₃₁, rfl, rfl⟩ <;>
    refine ⟨rfl, rfl, ?_⟩ <;>
    rw [lowerRight2RingHom_mkLower3, lowerRight2RingHom_mkLower3, isUnimodularPair_iff,
      Fin.forall_fin_two] <;>
    simp

private lemma mul_embedLowerRight2_eq_of_lowerRight2_eq {A P P' : OrderThreeRing F}
    {u : (TernionRing F)ˣ} (hAP' : A * P' = P) (hP'0 : P'.1 0 0 = 0)
    (hu2A : lowerRight2RingHom F A = u.1) : P = embedLowerRight2 u.1 * P' := by
  calc P = A * P' := hAP'.symm
    _ = embedLowerRight2 u.1 * P' := by
      have hu00 : A.1 1 1 = u.1.1 0 0 := congrFun (congrFun (congrArg Subtype.val hu2A) 0) 0
      have hu10 : A.1 2 1 = u.1.1 1 0 := congrFun (congrFun (congrArg Subtype.val hu2A) 1) 0
      have hu11 : A.1 2 2 = u.1.1 1 1 := congrFun (congrFun (congrArg Subtype.val hu2A) 1) 1
      conv_lhs => rw [eq_mkLower3 A, eq_mkLower3 P', hP'0]
      conv_rhs => rw [eq_mkLower2 u.1, embedLowerRight2_mkLower2, eq_mkLower3 P', hP'0]
      simp [hu00, hu10, hu11]

private lemma canonicalAffinePair_eq_imp
    {P R P' R' : OrderThreeRing F}
    (hPR' : P'.1 0 0 = 0 ∧ R'.1 0 0 = 0 ∧
      IsUnimodularPair (lowerRight2RingHom F P') (lowerRight2RingHom F R'))
    (heq : cyclicSubmodule P R = cyclicSubmodule P' R') :
    ∃ u : (TernionRing F)ˣ, P = embedLowerRight2 u.1 * P' ∧ R = embedLowerRight2 u.1 * R' := by
  obtain ⟨A, hAP', hAR'⟩ := cyclicSubmodule_le_iff.mp heq.le
  obtain ⟨B, hBP, hBR⟩ := cyclicSubmodule_le_iff.mp heq.symm.le
  obtain ⟨hA2X, hA2Y⟩ := lowerRight2_cyclicSubmodule_le hAP' hAR'
  obtain ⟨hB2X, hB2Y⟩ := lowerRight2_cyclicSubmodule_le hBP hBR
  have heq2 : cyclicSubmodule (lowerRight2RingHom F P) (lowerRight2RingHom F R) =
      cyclicSubmodule (lowerRight2RingHom F P') (lowerRight2RingHom F R') :=
    le_antisymm (cyclicSubmodule_le_iff.mpr ⟨lowerRight2RingHom F A, hA2X, hA2Y⟩)
      (cyclicSubmodule_le_iff.mpr ⟨lowerRight2RingHom F B, hB2X, hB2Y⟩)
  obtain ⟨u, huP, huR⟩ := (cyclicSubmodule_eq_iff_of_isUnimodularPair hPR'.2.2).mp heq2
  have hu2A : lowerRight2RingHom F A = u.1 := sub_eq_zero.mp (hPR'.2.2.eq_zero_of_mul_eq_zero
    (by rw [sub_mul, hA2X, huP, sub_self]) (by rw [sub_mul, hA2Y, huR, sub_self]))
  exact ⟨u, mul_embedLowerRight2_eq_of_lowerRight2_eq hAP' hPR'.1 hu2A,
    mul_embedLowerRight2_eq_of_lowerRight2_eq hAR' hPR'.2.1 hu2A⟩

private lemma unit_eq_one_of_canonicalAffinePair_lowerRight2 {u : (TernionRing F)ˣ}
    {A B A' B' : OrderThreeRing F}
    (hc : IsOrderThreeCanonicalAffinePair A B) (hc' : IsOrderThreeCanonicalAffinePair A' B')
    (hA : lowerRight2RingHom F A = u.1 * lowerRight2RingHom F A')
    (hB : lowerRight2RingHom F B = u.1 * lowerRight2RingHom F B') : u.1 = 1 := by
  have h00 : u.1.1 0 0 ≠ 0 :=
    ((isUnit_mkLower2_iff.mp (by rw [← eq_mkLower2 u.1]; exact u.isUnit)).1).ne_zero
  have h11 : u.1.1 1 1 ≠ 0 :=
    ((isUnit_mkLower2_iff.mp (by rw [← eq_mkLower2 u.1]; exact u.isUnit)).2).ne_zero
  rcases hc with ⟨_, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, rfl, rfl⟩ |
      ⟨k, _, _, _, _, _, _, rfl, rfl⟩ | ⟨k, _, _, _, _, _, rfl, rfl⟩ <;>
    rcases hc' with ⟨_, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, rfl, rfl⟩ |
      ⟨k', _, _, _, _, _, _, rfl, rfl⟩ | ⟨k', _, _, _, _, _, rfl, rfl⟩ <;>
    rw [lowerRight2RingHom_mkLower3, lowerRight2RingHom_mkLower3] at hA hB <;>
    rw [eq_mkLower2 u.1, mkLower2_mul, mkLower2_inj] at hA hB
  · rw [eq_mkLower2 u.1, show u.1.1 0 0 = 1 by simpa using hA.1.symm,
      show u.1.1 1 0 = 0 by simpa using hA.2.1.symm,
      show u.1.1 1 1 = 1 by simpa using hA.2.2.symm, mkLower2_one]
  · exfalso; exact one_ne_zero (α := F) (by simpa using hA.2.2)
  · exfalso; exact h00 (by simpa using hB.1.symm)
  · exfalso; exact h00 (by simpa using hB.1.symm)
  · exfalso; exact h11 (by simpa using hA.2.2.symm)
  · rw [eq_mkLower2 u.1, show u.1.1 0 0 = 1 by simpa using hA.1.symm,
      show u.1.1 1 0 = 0 by simpa using hA.2.1.symm,
      show u.1.1 1 1 = 1 by simpa using hB.2.2.symm, mkLower2_one]
  · exfalso; exact h00 (by simpa using hB.1.symm)
  · exfalso; exact one_ne_zero (α := F) (by simpa using hB.2.2)
  · exfalso; exact one_ne_zero (α := F) (by simpa using hB.1)
  · exfalso; exact one_ne_zero (α := F) (by simpa using hB.1)
  · rw [eq_mkLower2 u.1, show u.1.1 0 0 = 1 by simpa using hB.1.symm,
      show u.1.1 1 0 = 0 by simpa using hB.2.1.symm,
      show u.1.1 1 1 = 1 by simpa using hB.2.2.symm, mkLower2_one]
  · exfalso; exact one_ne_zero (α := F) (by simpa using hB.2.2)
  · exfalso; exact one_ne_zero (α := F) (by simpa using hB.1)
  · exfalso; exact one_ne_zero (α := F) (by simpa using hB.1)
  · exfalso; exact h11 (by simpa using hB.2.2.symm)
  · rw [eq_mkLower2 u.1, show u.1.1 0 0 = 1 by simpa using hB.1.symm,
      show u.1.1 1 0 = 0 by simpa using hB.2.1.symm,
      show u.1.1 1 1 = 1 by simpa using hA.2.2.symm, mkLower2_one]

/-- Two canonical affine pairs generate the same cyclic submodule if and only if they are
equal as pairs. -/
theorem cyclicSubmodule_eq_iff_of_isOrderThreeCanonicalAffinePair
    {P R P' R' : OrderThreeRing F}
    (hPR : IsOrderThreeCanonicalAffinePair P R) (hPR' : IsOrderThreeCanonicalAffinePair P' R') :
    cyclicSubmodule P R = cyclicSubmodule P' R' ↔ P = P' ∧ R = R' := by
  refine ⟨fun heq ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  obtain ⟨u, hPu, hRu⟩ := canonicalAffinePair_eq_imp
    (canonicalAffinePair_lowerRight2_unimodular hPR') heq
  have hu1 : u.1 = 1 := unit_eq_one_of_canonicalAffinePair_lowerRight2 hPR hPR'
    (by rw [hPu, map_mul, lowerRight2RingHom_embedLowerRight2])
    (by rw [hRu, map_mul, lowerRight2RingHom_embedLowerRight2])
  rw [hu1, embedLowerRight2_one, one_mul] at hPu hRu
  exact ⟨hPu, hRu⟩

private lemma exists_canonicalAffinePair_of_lowerRight2 {P R : OrderThreeRing F}
    (hP0 : P.1 0 0 = 0) (hR0 : R.1 0 0 = 0)
    (hunim : IsUnimodularPair (lowerRight2RingHom F P) (lowerRight2RingHom F R)) :
    ∃ P' R' : OrderThreeRing F,
      IsOrderThreeCanonicalAffinePair P' R' ∧ cyclicSubmodule P R = cyclicSubmodule P' R' := by
  have hrep : ∃ P₂ R₂ : TernionRing F,
      ((∃ r₃₂ r₃₃ : F, P₂ = 1 ∧ R₂ = mkLower2 0 r₃₂ r₃₃) ∨
       (∃ r₃₂ : F, P₂ = mkLower2 1 0 0 ∧ R₂ = mkLower2 0 r₃₂ 1) ∨
       (∃ k p₃₂ p₃₃ : F, P₂ = mkLower2 k p₃₂ p₃₃ ∧ R₂ = 1) ∨
       (∃ k p₃₂ : F, P₂ = mkLower2 k p₃₂ 1 ∧ R₂ = mkLower2 1 0 0)) ∧
      cyclicSubmodule (lowerRight2RingHom F P) (lowerRight2RingHom F R) =
        cyclicSubmodule P₂ R₂ := by
    let Q₁ := lowerRight2RingHom F P
    let Q₂ := lowerRight2RingHom F R
    have h0 := hunim 0; have h1 := hunim 1
    by_cases hq20 : Q₂.1 0 0 = 0
    · have hq10 : Q₁.1 0 0 ≠ 0 := h0.resolve_right (not_not.mpr hq20)
      by_cases hq11 : Q₁.1 1 1 ≠ 0
      · let U : TernionRing F :=
          mkLower2 (Q₁.1 0 0)⁻¹ (-(Q₁.1 1 1)⁻¹ * Q₁.1 1 0 * (Q₁.1 0 0)⁻¹) (Q₁.1 1 1)⁻¹
        have hu : IsUnit U :=
          isUnit_mkLower2_iff.mpr ⟨(inv_ne_zero hq10).isUnit, (inv_ne_zero hq11).isUnit⟩
        refine ⟨1, mkLower2 0 ((Q₁.1 1 1)⁻¹ * Q₂.1 1 0) ((Q₁.1 1 1)⁻¹ * Q₂.1 1 1),
          Or.inl ⟨_, _, rfl, rfl⟩, ?_⟩
        rw [← cyclicSubmodule_unit_mul hu.unit Q₁ Q₂]
        congr 1
        · change U * Q₁ = 1
          conv_lhs => rw [eq_mkLower2 Q₁]; dsimp [U]
          rw [mkLower2_mul, ← mkLower2_one, mkLower2_inj]
          refine ⟨inv_mul_cancel₀ hq10, ?_, inv_mul_cancel₀ hq11⟩
          calc -(Q₁.1 1 1)⁻¹ * Q₁.1 1 0 * (Q₁.1 0 0)⁻¹ * Q₁.1 0 0 + (Q₁.1 1 1)⁻¹ * Q₁.1 1 0
              = -(Q₁.1 1 1)⁻¹ * Q₁.1 1 0 * ((Q₁.1 0 0)⁻¹ * Q₁.1 0 0) +
                  (Q₁.1 1 1)⁻¹ * Q₁.1 1 0 := by ring
            _ = 0 := by rw [inv_mul_cancel₀ hq10]; ring
        · change U * Q₂ = _
          conv_lhs => rw [eq_mkLower2 Q₂, hq20]; dsimp [U]
          rw [mkLower2_mul]; simp
      · push Not at hq11
        have hq21 : Q₂.1 1 1 ≠ 0 := h1.resolve_left (not_not.mpr hq11)
        let U : TernionRing F :=
          mkLower2 (Q₁.1 0 0)⁻¹ (-(Q₂.1 1 1)⁻¹ * Q₁.1 1 0 * (Q₁.1 0 0)⁻¹) (Q₂.1 1 1)⁻¹
        have hu : IsUnit U :=
          isUnit_mkLower2_iff.mpr ⟨(inv_ne_zero hq10).isUnit, (inv_ne_zero hq21).isUnit⟩
        refine ⟨mkLower2 1 0 0, mkLower2 0 ((Q₂.1 1 1)⁻¹ * Q₂.1 1 0) 1,
          Or.inr (Or.inl ⟨_, rfl, rfl⟩), ?_⟩
        rw [← cyclicSubmodule_unit_mul hu.unit Q₁ Q₂]
        congr 1
        · change U * Q₁ = _
          conv_lhs => rw [eq_mkLower2 Q₁, hq11]; dsimp [U]
          rw [mkLower2_mul, mkLower2_inj]
          refine ⟨inv_mul_cancel₀ hq10, ?_, mul_zero _⟩
          calc -(Q₂.1 1 1)⁻¹ * Q₁.1 1 0 * (Q₁.1 0 0)⁻¹ * Q₁.1 0 0 + (Q₂.1 1 1)⁻¹ * Q₁.1 1 0
              = -(Q₂.1 1 1)⁻¹ * Q₁.1 1 0 * ((Q₁.1 0 0)⁻¹ * Q₁.1 0 0) +
                  (Q₂.1 1 1)⁻¹ * Q₁.1 1 0 := by ring
            _ = 0 := by rw [inv_mul_cancel₀ hq10]; ring
        · change U * Q₂ = _
          conv_lhs => rw [eq_mkLower2 Q₂, hq20]; dsimp [U]
          rw [mkLower2_mul, mkLower2_inj]
          exact ⟨mul_zero _, by ring, inv_mul_cancel₀ hq21⟩
    · by_cases hq21 : Q₂.1 1 1 ≠ 0
      · let U : TernionRing F :=
          mkLower2 (Q₂.1 0 0)⁻¹ (-(Q₂.1 1 1)⁻¹ * Q₂.1 1 0 * (Q₂.1 0 0)⁻¹) (Q₂.1 1 1)⁻¹
        have hu : IsUnit U :=
          isUnit_mkLower2_iff.mpr ⟨(inv_ne_zero hq20).isUnit, (inv_ne_zero hq21).isUnit⟩
        refine ⟨mkLower2 ((Q₂.1 0 0)⁻¹ * Q₁.1 0 0)
            (-(Q₂.1 1 1)⁻¹ * Q₂.1 1 0 * (Q₂.1 0 0)⁻¹ * Q₁.1 0 0 + (Q₂.1 1 1)⁻¹ * Q₁.1 1 0)
            ((Q₂.1 1 1)⁻¹ * Q₁.1 1 1), 1, Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl, rfl⟩)), ?_⟩
        rw [← cyclicSubmodule_unit_mul hu.unit Q₁ Q₂]
        congr 1
        · change U * Q₁ = _
          conv_lhs => rw [eq_mkLower2 Q₁]; dsimp [U]
          rw [mkLower2_mul]
        · change U * Q₂ = 1
          conv_lhs => rw [eq_mkLower2 Q₂]; dsimp [U]
          rw [mkLower2_mul, ← mkLower2_one, mkLower2_inj]
          refine ⟨inv_mul_cancel₀ hq20, ?_, inv_mul_cancel₀ hq21⟩
          calc -(Q₂.1 1 1)⁻¹ * Q₂.1 1 0 * (Q₂.1 0 0)⁻¹ * Q₂.1 0 0 + (Q₂.1 1 1)⁻¹ * Q₂.1 1 0
              = -(Q₂.1 1 1)⁻¹ * Q₂.1 1 0 * ((Q₂.1 0 0)⁻¹ * Q₂.1 0 0) +
                  (Q₂.1 1 1)⁻¹ * Q₂.1 1 0 := by ring
            _ = 0 := by rw [inv_mul_cancel₀ hq20]; ring
      · push Not at hq21
        have hq11 : Q₁.1 1 1 ≠ 0 := h1.resolve_right (not_not.mpr hq21)
        let U : TernionRing F :=
          mkLower2 (Q₂.1 0 0)⁻¹ (-(Q₁.1 1 1)⁻¹ * Q₂.1 1 0 * (Q₂.1 0 0)⁻¹) (Q₁.1 1 1)⁻¹
        have hu : IsUnit U :=
          isUnit_mkLower2_iff.mpr ⟨(inv_ne_zero hq20).isUnit, (inv_ne_zero hq11).isUnit⟩
        refine ⟨mkLower2 ((Q₂.1 0 0)⁻¹ * Q₁.1 0 0)
            (-(Q₁.1 1 1)⁻¹ * Q₂.1 1 0 * (Q₂.1 0 0)⁻¹ * Q₁.1 0 0 + (Q₁.1 1 1)⁻¹ * Q₁.1 1 0) 1,
          mkLower2 1 0 0, Or.inr (Or.inr (Or.inr ⟨_, _, rfl, rfl⟩)), ?_⟩
        rw [← cyclicSubmodule_unit_mul hu.unit Q₁ Q₂]
        congr 1
        · change U * Q₁ = _
          conv_lhs => rw [eq_mkLower2 Q₁]; dsimp [U]
          rw [mkLower2_mul, mkLower2_inj]
          exact ⟨rfl, rfl, inv_mul_cancel₀ hq11⟩
        · change U * Q₂ = _
          conv_lhs => rw [eq_mkLower2 Q₂, hq21]; dsimp [U]
          rw [mkLower2_mul, mkLower2_inj]
          refine ⟨inv_mul_cancel₀ hq20, ?_, mul_zero _⟩
          calc -(Q₁.1 1 1)⁻¹ * Q₂.1 1 0 * (Q₂.1 0 0)⁻¹ * Q₂.1 0 0 + (Q₁.1 1 1)⁻¹ * Q₂.1 1 0
              = -(Q₁.1 1 1)⁻¹ * Q₂.1 1 0 * ((Q₂.1 0 0)⁻¹ * Q₂.1 0 0) +
                  (Q₁.1 1 1)⁻¹ * Q₂.1 1 0 := by ring
            _ = 0 := by rw [inv_mul_cancel₀ hq20]; ring
  obtain ⟨P₂, R₂, hcan2, heq2⟩ := hrep
  have hunim2 : IsUnimodularPair P₂ R₂ := by
    rcases hcan2 with ⟨_, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ <;>
      exact fun i ↦ by fin_cases i <;> simp
  obtain ⟨u, hP2, hR2⟩ := (cyclicSubmodule_eq_iff_of_isUnimodularPair hunim2).mp heq2
  let P' : OrderThreeRing F := embedLowerRight2 u⁻¹.1 * P
  let R' : OrderThreeRing F := embedLowerRight2 u⁻¹.1 * R
  have hP'0 : P'.1 0 0 = 0 := by
    have hmul : P' = embedLowerRight2 u⁻¹.1 * mkLower3 0 (P.1 1 0) (P.1 1 1) (P.1 2 0) (P.1 2 1)
        (P.1 2 2) := by
      dsimp [P']; conv_lhs => rw [eq_mkLower3 P, hP0]
    rw [hmul, embedLowerRight2_mul_mkLower3_zero]; rfl
  have hR'0 : R'.1 0 0 = 0 := by
    have hmul : R' = embedLowerRight2 u⁻¹.1 * mkLower3 0 (R.1 1 0) (R.1 1 1) (R.1 2 0) (R.1 2 1)
        (R.1 2 2) := by
      dsimp [R']; conv_lhs => rw [eq_mkLower3 R, hR0]
    rw [hmul, embedLowerRight2_mul_mkLower3_zero]; rfl
  have hP'2 : lowerRight2RingHom F P' = P₂ := by
    dsimp [P']; rw [map_mul, lowerRight2RingHom_embedLowerRight2, hP2, ← mul_assoc, u.inv_mul,
      one_mul]
  have hR'2 : lowerRight2RingHom F R' = R₂ := by
    dsimp [R']; rw [map_mul, lowerRight2RingHom_embedLowerRight2, hR2, ← mul_assoc, u.inv_mul,
      one_mul]
  have hcyc : cyclicSubmodule P R = cyclicSubmodule P' R' := by
    change cyclicSubmodule P R = cyclicSubmodule ((embedLowerRight2Unit u⁻¹).1 * P)
      ((embedLowerRight2Unit u⁻¹).1 * R)
    exact (cyclicSubmodule_unit_mul (embedLowerRight2Unit u⁻¹) P R).symm
  refine ⟨P', R', ?_, hcyc⟩
  have hP00' : P' = mkLower3 0 (P'.1 1 0) (P₂.1 0 0) (P'.1 2 0) (P₂.1 1 0) (P₂.1 1 1) := by
    rw [eq_mkLower3 P', hP'0, ← hP'2]; rfl
  have hR00' : R' = mkLower3 0 (R'.1 1 0) (R₂.1 0 0) (R'.1 2 0) (R₂.1 1 0) (R₂.1 1 1) := by
    rw [eq_mkLower3 R', hR'0, ← hR'2]; rfl
  rcases hcan2 with ⟨r₃₂, r₃₃, hrP, hrR⟩ | ⟨r₃₂, hrP, hrR⟩ | ⟨k, p₃₂, p₃₃, hrP, hrR⟩ |
      ⟨k, p₃₂, hrP, hrR⟩
  · refine Or.inl ⟨P'.1 1 0, P'.1 2 0, R'.1 1 0, R'.1 2 0, r₃₂, r₃₃, ?_, ?_⟩
    · conv_lhs => rw [hP00', hrP, ← mkLower2_one]
      simp
    · conv_lhs => rw [hR00', hrR]
      simp
  · refine Or.inr (Or.inl ⟨P'.1 1 0, P'.1 2 0, R'.1 1 0, R'.1 2 0, r₃₂, ?_, ?_⟩)
    · conv_lhs => rw [hP00', hrP]
      simp
    · conv_lhs => rw [hR00', hrR]
      simp
  · refine Or.inr (Or.inr (Or.inl ⟨k, P'.1 1 0, P'.1 2 0, p₃₂, p₃₃, R'.1 1 0, R'.1 2 0, ?_, ?_⟩))
    · conv_lhs => rw [hP00', hrP]
      simp
    · conv_lhs => rw [hR00', hrR, ← mkLower2_one]
      simp
  · refine Or.inr (Or.inr (Or.inr ⟨k, P'.1 1 0, P'.1 2 0, p₃₂, R'.1 1 0, R'.1 2 0, ?_, ?_⟩))
    · conv_lhs => rw [hP00', hrP]
      simp
    · conv_lhs => rw [hR00', hrR]
      simp

end OutlierAvoidingField

section OutlierAvoidingFiniteField

variable {F : Type*} [Field F] [Finite F]

private lemma orderThree_avoiding_forward {P R : OrderThreeRing F}
    (hP0 : P.1 0 0 = 0) (hR0 : R.1 0 0 = 0)
    (hunim : IsUnimodularPair (lowerRight2RingHom F P) (lowerRight2RingHom F R)) :
    IsOrderThreeOutlierAvoidingNonFree (cyclicSubmodule P R) := by
  refine ⟨⟨P, R, rfl⟩, ?_, ?_⟩
  · intro hfree
    have hann := (isFreeCyclicSubmodule_iff_forall_mul_eq_zero P R).mp hfree
    have hA := hann (mkLower3 1 0 0 0 0 0)
      (by conv_lhs => rw [eq_mkLower3 P, hP0]; simp)
      (by conv_lhs => rw [eq_mkLower3 R, hR0]; simp)
    exact one_ne_zero (α := F)
      (by simpa [← mkLower3_zero] using congrFun (congrFun (congrArg Subtype.val hA) 0) 0)
  · intro N hfree ⟨X, Y, hnot, hN⟩ hle
    subst hN
    have hannXY := (isFreeCyclicSubmodule_iff_forall_mul_eq_zero X Y).mp hfree
    have htop : X.1 0 0 ≠ 0 ∨ Y.1 0 0 ≠ 0 := by
      by_contra h0; push Not at h0
      have hA := hannXY (mkLower3 1 0 0 0 0 0)
        (by conv_lhs => rw [eq_mkLower3 X, h0.1]; simp)
        (by conv_lhs => rw [eq_mkLower3 Y, h0.2]; simp)
      exact one_ne_zero (α := F)
        (by simpa [← mkLower3_zero] using congrFun (congrFun (congrArg Subtype.val hA) 0) 0)
    obtain ⟨A, hAX, hAY⟩ := cyclicSubmodule_le_iff.mp hle
    obtain ⟨h2X, h2Y⟩ := lowerRight2_cyclicSubmodule_le hAX hAY
    have h2unim : IsUnimodularPair (lowerRight2RingHom F X) (lowerRight2RingHom F Y) := fun i ↦ by
      have hmX : ((lowerRight2RingHom F A) * (lowerRight2RingHom F X)).1 i i =
          (lowerRight2RingHom F A).1 i i * (lowerRight2RingHom F X).1 i i :=
        mul_apply_diag_of_isLowerTriangular (mem_lowerTriangularSubring.mp
          (lowerRight2RingHom F A).2) (mem_lowerTriangularSubring.mp (lowerRight2RingHom F X).2) i
      have hmY : ((lowerRight2RingHom F A) * (lowerRight2RingHom F Y)).1 i i =
          (lowerRight2RingHom F A).1 i i * (lowerRight2RingHom F Y).1 i i :=
        mul_apply_diag_of_isLowerTriangular (mem_lowerTriangularSubring.mp
          (lowerRight2RingHom F A).2) (mem_lowerTriangularSubring.mp (lowerRight2RingHom F Y).2) i
      have hPX : (lowerRight2RingHom F A * lowerRight2RingHom F X).1 i i =
          (lowerRight2RingHom F P).1 i i := congrFun (congrFun (congrArg Subtype.val h2X) i) i
      have hRY : (lowerRight2RingHom F A * lowerRight2RingHom F Y).1 i i =
          (lowerRight2RingHom F R).1 i i := congrFun (congrFun (congrArg Subtype.val h2Y) i) i
      rcases hunim i with hPi | hRi
      · exact Or.inl fun hXi ↦ hPi (by rw [← hPX, hmX, hXi, mul_zero])
      · exact Or.inr fun hYi ↦ hRi (by rw [← hRY, hmY, hYi, mul_zero])
    exact hnot (fun i ↦ by
      fin_cases i
      · exact htop
      · exact h2unim 0
      · exact h2unim 1)

omit [Finite F] in
private lemma isUnimodularPair_mkLower3_iff
    {x₁₁ x₂₁ x₂₂ x₃₁ x₃₂ x₃₃ y₁₁ y₂₁ y₂₂ y₃₁ y₃₂ y₃₃ : F} :
    IsUnimodularPair (mkLower3 x₁₁ x₂₁ x₂₂ x₃₁ x₃₂ x₃₃) (mkLower3 y₁₁ y₂₁ y₂₂ y₃₁ y₃₂ y₃₃) ↔
      (x₁₁ ≠ 0 ∨ y₁₁ ≠ 0) ∧ (x₂₂ ≠ 0 ∨ y₂₂ ≠ 0) ∧ (x₃₃ ≠ 0 ∨ y₃₃ ≠ 0) := by
  rw [isUnimodularPair_iff]
  exact ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2⟩,
    fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> simpa⟩

private lemma free_nonunimodular_of_annihilator
    {A X Y P R : OrderThreeRing F} (hann : ∀ B : OrderThreeRing F, B * X = 0 → B * Y = 0 → B = 0)
    (hnot : ¬ IsUnimodularPair X Y) (hAX : A * X = P) (hAY : A * Y = R) :
    ∃ X' Y' : OrderThreeRing F,
      IsFreeCyclicSubmodule (cyclicSubmodule X' Y') ∧ ¬ IsUnimodularPair X' Y' ∧
      cyclicSubmodule P R ≤ cyclicSubmodule X' Y' :=
  ⟨X, Y, (isFreeCyclicSubmodule_iff_forall_mul_eq_zero X Y).mpr hann, hnot,
    cyclicSubmodule_le_iff.mpr ⟨A, hAX, hAY⟩⟩

omit [Finite F] in
private lemma not_unimodular_of_bot_zero {X Y : OrderThreeRing F}
    (hx : X.1 2 2 = 0) (hy : Y.1 2 2 = 0) : ¬ IsUnimodularPair X Y := fun h ↦ by
  rcases h 2 with h' | h'
  · exact h' hx
  · exact h' hy

private lemma exists_outlier_le_of_not_avoiding_aux {P R : OrderThreeRing F}
    (hp11 : P.1 0 0 ≠ 0)
    (hdeg : (P.1 1 1 = 0 ∧ R.1 1 1 = 0) ∨ (P.1 2 2 = 0 ∧ R.1 2 2 = 0)) :
    ∃ X Y : OrderThreeRing F,
      IsFreeCyclicSubmodule (cyclicSubmodule X Y) ∧ ¬ IsUnimodularPair X Y ∧
      cyclicSubmodule P R ≤ cyclicSubmodule X Y := by
  let p₁₁ := P.1 0 0; let p₂₁ := P.1 1 0; let p₂₂ := P.1 1 1
  let p₃₁ := P.1 2 0; let p₃₂ := P.1 2 1; let p₃₃ := P.1 2 2
  let r₁₁ := R.1 0 0; let r₂₁ := R.1 1 0; let r₂₂ := R.1 1 1
  let r₃₁ := R.1 2 0; let r₃₂ := R.1 2 1; let r₃₃ := R.1 2 2
  have hPmk : P = mkLower3 p₁₁ p₂₁ p₂₂ p₃₁ p₃₂ p₃₃ := eq_mkLower3 P
  have hRmk : R = mkLower3 r₁₁ r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ := eq_mkLower3 R
  let q := p₁₁⁻¹ * r₁₁
  have hpq : p₁₁ * q = r₁₁ := mul_inv_cancel_left₀ hp11 r₁₁
  by_cases hp22 : p₂₂ = 0
  · by_cases hr22 : r₂₂ = 0
    · by_cases hor : p₃₂ ≠ 0 ∨ p₃₃ ≠ 0 ∨ r₃₂ ≠ 0 ∨ r₃₃ ≠ 0
      · let A := mkLower3 p₁₁ p₂₁ (-p₂₁ * q + r₂₁) p₃₁ (-p₃₁ * q + r₃₁) 1
        let X : OrderThreeRing F := mkLower3 1 0 0 0 p₃₂ p₃₃
        let Y : OrderThreeRing F := mkLower3 q 1 0 0 r₃₂ r₃₃
        refine free_nonunimodular_of_annihilator (A := A) (fun B hBX hBY ↦ ?_) (fun h ↦ by
          have hm := (isUnimodularPair_mkLower3_iff (x₁₁ := (1 : F)) (x₂₁ := 0) (x₂₂ := 0)
            (x₃₁ := 0) (x₃₂ := p₃₂) (x₃₃ := p₃₃) (y₁₁ := q) (y₂₁ := 1) (y₂₂ := 0)
            (y₃₁ := 0) (y₃₂ := r₃₂) (y₃₃ := r₃₃)).mp h
          simp at hm) ?_ ?_
        · rw [eq_mkLower3 B] at hBX hBY ⊢
          rw [mkLower3_mul, ← mkLower3_zero, mkLower3_inj] at hBX hBY
          have hb10 : B.1 1 0 = 0 := by simpa using hBX.2.1
          have hb20 : B.1 2 0 = 0 := by simpa using hBX.2.2.2.1
          have hb11 : B.1 1 1 = 0 := by simpa [hb10] using hBY.2.1
          have hb21 : B.1 2 1 = 0 := by simpa [hb20, hb11] using hBY.2.2.2.1
          have hbx := hBX.2.2.2.2.1; have hby := hBY.2.2.2.2.1
          rw [hb21, zero_mul, zero_add] at hbx hby
          have hb22 : B.1 2 2 = 0 :=
            hor.elim (fun h ↦ (mul_eq_zero.mp hbx).resolve_right h)
              fun h ↦ h.elim (fun h ↦ (mul_eq_zero.mp hBX.2.2.2.2.2).resolve_right h)
              fun h ↦ h.elim (fun h ↦ (mul_eq_zero.mp hby).resolve_right h)
                fun h ↦ (mul_eq_zero.mp hBY.2.2.2.2.2).resolve_right h
          rw [show B.1 0 0 = 0 by simpa using hBX.1, hb10, hb11, hb20, hb21, hb22, mkLower3_zero]
        · rw [hPmk, hp22]; dsimp [A, X]; rw [mkLower3_mul, mkLower3_inj]
          exact ⟨mul_one _, by ring, by ring, by ring, by ring, by ring⟩
        · rw [hRmk, hr22]; dsimp [A, Y]; rw [mkLower3_mul, mkLower3_inj]
          refine ⟨hpq, ?_, by ring, ?_, by ring, by ring⟩ <;> ring
      · push Not at hor
        let A := mkLower3 p₁₁ p₂₁ (-p₂₁ * q + r₂₁) p₃₁ (-p₃₁ * q + r₃₁) 0
        let X : OrderThreeRing F := mkLower3 1 0 0 0 1 0
        let Y : OrderThreeRing F := mkLower3 q 1 0 0 0 0
        refine free_nonunimodular_of_annihilator (A := A) (fun B hBX hBY ↦ ?_)
          (not_unimodular_of_bot_zero (X := X) (Y := Y) rfl rfl) ?_ ?_
        · rw [eq_mkLower3 B] at hBX hBY ⊢
          rw [mkLower3_mul, ← mkLower3_zero, mkLower3_inj] at hBX hBY
          have hb10 : B.1 1 0 = 0 := by simpa using hBX.2.1
          have hb20 : B.1 2 0 = 0 := by simpa using hBX.2.2.2.1
          have hb11 : B.1 1 1 = 0 := by simpa [hb10] using hBY.2.1
          have hb21 : B.1 2 1 = 0 := by simpa [hb20, hb11] using hBY.2.2.2.1
          rw [show B.1 0 0 = 0 by simpa using hBX.1, hb10, hb11, hb20, hb21,
            show B.1 2 2 = 0 by simpa [hb21] using hBX.2.2.2.2.1, mkLower3_zero]
        · rw [hPmk, hp22, hor.1, hor.2.1]; dsimp [A, X]; rw [mkLower3_mul]; simp
        · rw [hRmk, hr22, hor.2.2.1, hor.2.2.2]; dsimp [A, Y]; rw [mkLower3_mul, mkLower3_inj]
          refine ⟨hpq, ?_, by ring, ?_, by ring, by ring⟩ <;> ring
    · obtain ⟨hp33, hr33⟩ : p₃₃ = 0 ∧ r₃₃ = 0 := hdeg.resolve_left (by tauto)
      let y'₂₁ := -p₂₁ * q + r₂₁
      let y'₃₁ := r₃₁ - p₃₁ * q - r₃₂ * r₂₂⁻¹ * y'₂₁
      by_cases hor : p₃₂ ≠ 0 ∨ y'₃₁ ≠ 0
      · let A := mkLower3 p₁₁ p₂₁ 1 p₃₁ (r₃₂ * r₂₂⁻¹) 1
        let X : OrderThreeRing F := mkLower3 1 0 0 0 p₃₂ 0
        let Y : OrderThreeRing F := mkLower3 q y'₂₁ r₂₂ y'₃₁ 0 0
        refine free_nonunimodular_of_annihilator (A := A) (fun B hBX hBY ↦ ?_)
          (not_unimodular_of_bot_zero (X := X) (Y := Y) rfl rfl) ?_ ?_
        · rw [eq_mkLower3 B] at hBX hBY ⊢
          rw [mkLower3_mul, ← mkLower3_zero, mkLower3_inj] at hBX hBY
          have hb20 : B.1 2 0 = 0 := by simpa using hBX.2.2.2.1
          have hb21 : B.1 2 1 = 0 :=
            (mul_eq_zero.mp (by simpa using hBY.2.2.2.2.1)).resolve_right hr22
          have hbx := hBX.2.2.2.2.1; have hby := hBY.2.2.2.1
          rw [hb21, zero_mul, zero_add] at hbx
          rw [hb20, hb21] at hby; simp only [zero_mul, zero_add] at hby
          have hb22 : B.1 2 2 = 0 := hor.elim (fun h ↦ (mul_eq_zero.mp hbx).resolve_right h)
            fun h ↦ (mul_eq_zero.mp hby).resolve_right h
          rw [show B.1 0 0 = 0 by simpa using hBX.1, show B.1 1 0 = 0 by simpa using hBX.2.1,
            (mul_eq_zero.mp hBY.2.2.1).resolve_right hr22, hb20, hb21, hb22, mkLower3_zero]
        · rw [hPmk, hp22, hp33]; dsimp [A, X]; rw [mkLower3_mul]; simp
        · rw [hRmk, hr33]; dsimp [A, Y]; rw [mkLower3_mul, mkLower3_inj]
          refine ⟨hpq, ?_, one_mul _, ?_, ?_, by ring⟩
          · dsimp [y'₂₁]; ring
          · dsimp [y'₃₁, y'₂₁]; ring
          · rw [mul_assoc, inv_mul_cancel₀ hr22, mul_one]; ring
      · push Not at hor
        let A := mkLower3 p₁₁ p₂₁ 1 p₃₁ (r₃₂ * r₂₂⁻¹) 0
        let X : OrderThreeRing F := mkLower3 1 0 0 0 1 0
        let Y : OrderThreeRing F := mkLower3 q y'₂₁ r₂₂ 0 0 0
        refine free_nonunimodular_of_annihilator (A := A) (fun B hBX hBY ↦ ?_)
          (not_unimodular_of_bot_zero (X := X) (Y := Y) rfl rfl) ?_ ?_
        · rw [eq_mkLower3 B] at hBX hBY ⊢
          rw [mkLower3_mul, ← mkLower3_zero, mkLower3_inj] at hBX hBY
          have hb21 : B.1 2 1 = 0 :=
            (mul_eq_zero.mp (by simpa using hBY.2.2.2.2.1)).resolve_right hr22
          rw [show B.1 0 0 = 0 by simpa using hBX.1, show B.1 1 0 = 0 by simpa using hBX.2.1,
            (mul_eq_zero.mp hBY.2.2.1).resolve_right hr22,
            show B.1 2 0 = 0 by simpa using hBX.2.2.2.1, hb21,
            show B.1 2 2 = 0 by simpa [hb21] using hBX.2.2.2.2.1, mkLower3_zero]
        · rw [hPmk, hp22, hp33, hor.1]; dsimp [A, X]; rw [mkLower3_mul]; simp
        · rw [hRmk, hr33]; dsimp [A, Y]; rw [mkLower3_mul, mkLower3_inj]
          refine ⟨hpq, ?_, one_mul _, ?_, ?_, by ring⟩
          · dsimp [y'₂₁]; ring
          · have hy' : r₃₁ = p₃₁ * q + r₃₂ * r₂₂⁻¹ * y'₂₁ := by linear_combination hor.2
            rw [mul_zero, add_zero, hy']
          · rw [mul_assoc, inv_mul_cancel₀ hr22, mul_one]; ring
  · obtain ⟨hp33, hr33⟩ : p₃₃ = 0 ∧ r₃₃ = 0 := hdeg.resolve_left (by tauto)
    let y'₂₁ := -p₂₁ * q + r₂₁
    let y'₃₁ := r₃₁ - p₃₁ * q - p₃₂ * p₂₂⁻¹ * y'₂₁
    let y'₃₂ := r₃₂ - p₃₂ * p₂₂⁻¹ * r₂₂
    by_cases hor : y'₃₁ ≠ 0 ∨ y'₃₂ ≠ 0
    · let A := mkLower3 p₁₁ p₂₁ 1 p₃₁ (p₃₂ * p₂₂⁻¹) 1
      let X : OrderThreeRing F := mkLower3 1 0 p₂₂ 0 0 0
      let Y : OrderThreeRing F := mkLower3 q y'₂₁ r₂₂ y'₃₁ y'₃₂ 0
      refine free_nonunimodular_of_annihilator (A := A) (fun B hBX hBY ↦ ?_)
        (not_unimodular_of_bot_zero (X := X) (Y := Y) rfl rfl) ?_ ?_
      · rw [eq_mkLower3 B] at hBX hBY ⊢
        rw [mkLower3_mul, ← mkLower3_zero, mkLower3_inj] at hBX hBY
        have hb20 : B.1 2 0 = 0 := by simpa using hBX.2.2.2.1
        have hb21 : B.1 2 1 = 0 :=
          (mul_eq_zero.mp (by simpa using hBX.2.2.2.2.1)).resolve_right hp22
        have h1 := hBY.2.2.2.1; have h2 := hBY.2.2.2.2.1
        rw [hb20, hb21] at h1; rw [hb21] at h2; simp only [zero_mul, zero_add, add_zero] at h1 h2
        have hb22 : B.1 2 2 = 0 := hor.elim (fun h ↦ (mul_eq_zero.mp h1).resolve_right h)
          fun h ↦ (mul_eq_zero.mp h2).resolve_right h
        rw [show B.1 0 0 = 0 by simpa using hBX.1, show B.1 1 0 = 0 by simpa using hBX.2.1,
          (mul_eq_zero.mp hBX.2.2.1).resolve_right hp22, hb20, hb21, hb22, mkLower3_zero]
      · rw [hPmk, hp33]; dsimp [A, X]; rw [mkLower3_mul, mkLower3_inj]
        exact ⟨mul_one _, by ring, one_mul _, by ring,
          by rw [mul_assoc, inv_mul_cancel₀ hp22]; ring, by ring⟩
      · rw [hRmk, hr33]; dsimp [A, Y]; rw [mkLower3_mul, mkLower3_inj]
        refine ⟨hpq, ?_, one_mul _, ?_, ?_, by ring⟩
        · dsimp [y'₂₁]; ring
        · dsimp [y'₃₁, y'₂₁]; ring
        · dsimp [y'₃₂]; ring
    · push Not at hor
      let A := mkLower3 p₁₁ p₂₁ 1 p₃₁ (p₃₂ * p₂₂⁻¹) 0
      let X : OrderThreeRing F := mkLower3 1 0 p₂₂ 0 0 0
      let Y : OrderThreeRing F := mkLower3 q y'₂₁ r₂₂ 0 1 0
      refine free_nonunimodular_of_annihilator (A := A) (fun B hBX hBY ↦ ?_)
        (not_unimodular_of_bot_zero (X := X) (Y := Y) rfl rfl) ?_ ?_
      · rw [eq_mkLower3 B] at hBX hBY ⊢
        rw [mkLower3_mul, ← mkLower3_zero, mkLower3_inj] at hBX hBY
        have hb21 : B.1 2 1 = 0 :=
          (mul_eq_zero.mp (by simpa using hBX.2.2.2.2.1)).resolve_right hp22
        rw [show B.1 0 0 = 0 by simpa using hBX.1, show B.1 1 0 = 0 by simpa using hBX.2.1,
          (mul_eq_zero.mp hBX.2.2.1).resolve_right hp22,
          show B.1 2 0 = 0 by simpa using hBX.2.2.2.1, hb21,
          show B.1 2 2 = 0 by simpa [hb21] using hBY.2.2.2.2.1, mkLower3_zero]
      · rw [hPmk, hp33]; dsimp [A, X]; rw [mkLower3_mul, mkLower3_inj]
        exact ⟨mul_one _, by ring, one_mul _, by ring,
          by rw [mul_assoc, inv_mul_cancel₀ hp22]; ring, by ring⟩
      · rw [hRmk, hr33]; dsimp [A, Y]; rw [mkLower3_mul, mkLower3_inj]
        refine ⟨hpq, ?_, one_mul _, ?_, ?_, by ring⟩
        · dsimp [y'₂₁]; ring
        · have hy' : r₃₁ = p₃₁ * q + p₃₂ * p₂₂⁻¹ * y'₂₁ := by linear_combination hor.1
          rw [mul_zero, add_zero, hy']
        · have hy'' : r₃₂ = p₃₂ * p₂₂⁻¹ * r₂₂ := by linear_combination hor.2
          rw [hy'']; ring

private lemma exists_outlier_le_of_not_avoiding_case1 {P R : OrderThreeRing F}
    (hp11 : P.1 0 0 ≠ 0)
    (hdeg : (P.1 1 1 = 0 ∧ R.1 1 1 = 0) ∨ (P.1 2 2 = 0 ∧ R.1 2 2 = 0)) :
    ∃ X Y : OrderThreeRing F,
      IsFreeCyclicSubmodule (cyclicSubmodule X Y) ∧ ¬ IsUnimodularPair X Y ∧
      cyclicSubmodule P R ≤ cyclicSubmodule X Y :=
  exists_outlier_le_of_not_avoiding_aux hp11 hdeg

private lemma exists_outlier_le_of_not_avoiding_case3 {P R : OrderThreeRing F}
    (hp11 : P.1 0 0 = 0) (hr11 : R.1 0 0 = 0)
    (hdeg : (P.1 1 1 = 0 ∧ R.1 1 1 = 0) ∨ (P.1 2 2 = 0 ∧ R.1 2 2 = 0)) :
    ∃ X Y : OrderThreeRing F,
      IsFreeCyclicSubmodule (cyclicSubmodule X Y) ∧ ¬ IsUnimodularPair X Y ∧
      cyclicSubmodule P R ≤ cyclicSubmodule X Y := by
  let P' : OrderThreeRing F := mkLower3 1 (P.1 1 0) (P.1 1 1) (P.1 2 0) (P.1 2 1) (P.1 2 2)
  obtain ⟨X, Y, hfree, hnot, hle⟩ := exists_outlier_le_of_not_avoiding_aux
    (P := P') (R := R) (one_ne_zero (α := F)) hdeg
  refine ⟨X, Y, hfree, hnot, ?_⟩
  obtain ⟨A, hAX, hAY⟩ := cyclicSubmodule_le_iff.mp hle
  refine cyclicSubmodule_le_iff.mpr ⟨mkLower3 0 0 1 0 0 1 * A, ?_, ?_⟩
  · rw [mul_assoc, hAX]
    conv_rhs => rw [eq_mkLower3 P, hp11]
    dsimp [P']; rw [mkLower3_mul]; simp
  · rw [mul_assoc, hAY]
    conv_lhs => rw [eq_mkLower3 R, hr11]
    conv_rhs => rw [eq_mkLower3 R, hr11]
    rw [mkLower3_mul]; simp

/-- **Structural characterization of outlier-avoiding non-free cyclic submodules.** Over a finite
field `F`, `IsOrderThreeOutlierAvoidingNonFree M` holds if and only if `M = cyclicSubmodule P R`
where the top-left `(0, 0)` entries of `P` and `R` vanish and `(lowerRight2 P, lowerRight2 R)` is
unimodular. -/
theorem isOrderThreeOutlierAvoidingNonFree_iff_lowerRight2 {M : OrderThreeSub F} :
    IsOrderThreeOutlierAvoidingNonFree M ↔
      ∃ P R : OrderThreeRing F, P.1 0 0 = 0 ∧ R.1 0 0 = 0 ∧
        IsUnimodularPair (lowerRight2RingHom F P) (lowerRight2RingHom F R) ∧
        M = cyclicSubmodule P R := by
  refine ⟨fun ⟨⟨P, R, hM⟩, hnotfree, hnotle⟩ ↦ ?_,
    fun ⟨P, R, hP0, hR0, hunim, hM⟩ ↦ hM ▸ orderThree_avoiding_forward hP0 hR0 hunim⟩
  subst hM
  have hnot_unim : ¬ IsUnimodularPair P R := fun h ↦ hnotfree h.isFreeCyclicSubmodule
  by_cases hp11 : P.1 0 0 ≠ 0
  · exfalso
    have hdeg : (P.1 1 1 = 0 ∧ R.1 1 1 = 0) ∨ (P.1 2 2 = 0 ∧ R.1 2 2 = 0) := by
      rw [eq_mkLower3 P, eq_mkLower3 R, isUnimodularPair_mkLower3_iff] at hnot_unim
      by_contra h0; push Not at h0; exact hnot_unim ⟨Or.inl hp11, by tauto, by tauto⟩
    obtain ⟨X, Y, hfree, hnotXY, hle⟩ := exists_outlier_le_of_not_avoiding_case1 hp11 hdeg
    exact hnotle _ hfree ⟨X, Y, hnotXY, rfl⟩ hle
  · push Not at hp11
    by_cases hr11 : R.1 0 0 ≠ 0
    · exfalso
      have hdeg : (R.1 1 1 = 0 ∧ P.1 1 1 = 0) ∨ (R.1 2 2 = 0 ∧ P.1 2 2 = 0) := by
        rw [eq_mkLower3 P, eq_mkLower3 R, isUnimodularPair_mkLower3_iff] at hnot_unim
        by_contra h0; push Not at h0; exact hnot_unim ⟨Or.inr hr11, by tauto, by tauto⟩
      obtain ⟨X, Y, hfree, hnotXY, hle⟩ := exists_outlier_le_of_not_avoiding_case1 hr11 hdeg
      have hfree' : IsFreeCyclicSubmodule (cyclicSubmodule Y X) := by
        have hann := (isFreeCyclicSubmodule_iff_forall_mul_eq_zero X Y).mp hfree
        exact (isFreeCyclicSubmodule_iff_forall_mul_eq_zero Y X).mpr fun A h1 h2 ↦ hann A h2 h1
      have hnotYX : ¬ IsUnimodularPair Y X := fun h ↦ hnotXY fun i ↦ (h i).symm
      obtain ⟨A, hAX, hAY⟩ := cyclicSubmodule_le_iff.mp hle
      exact hnotle _ hfree' ⟨Y, X, hnotYX, rfl⟩ (cyclicSubmodule_le_iff.mpr ⟨A, hAY, hAX⟩)
    · push Not at hr11
      by_cases hunim : IsUnimodularPair (lowerRight2RingHom F P) (lowerRight2RingHom F R)
      · exact ⟨P, R, hp11, hr11, hunim, rfl⟩
      · exfalso
        have hdeg : (P.1 1 1 = 0 ∧ R.1 1 1 = 0) ∨ (P.1 2 2 = 0 ∧ R.1 2 2 = 0) := by
          rw [isUnimodularPair_iff, Fin.forall_fin_two] at hunim
          simp only [lowerRight2RingHom_apply_00, lowerRight2RingHom_apply_11] at hunim
          by_contra h0; push Not at h0; exact hunim ⟨by tauto, by tauto⟩
        obtain ⟨X, Y, hfree, hnotXY, hle⟩ := exists_outlier_le_of_not_avoiding_case3 hp11 hr11 hdeg
        exact hnotle _ hfree ⟨X, Y, hnotXY, rfl⟩ hle

end OutlierAvoidingFiniteField

section OutlierAvoidingEnumerative

variable {F : Type*} [Field F]

/-- Explicit `F × F × F × F ≃ orderThreeAffineFirstSubset1 r₃₂ r₃₃` bijection. -/
noncomputable def orderThreeAffineFirstSubset1Equiv (r₃₂ r₃₃ : F) :
    F × F × F × F ≃ orderThreeAffineFirstSubset1 r₃₂ r₃₃ :=
  Equiv.ofBijective
    (fun t ↦ ⟨cyclicSubmodule (mkLower3 0 t.1 1 t.2.1 0 1)
        (mkLower3 0 t.2.2.1 0 t.2.2.2 r₃₂ r₃₃), t.1, t.2.1, t.2.2.1, t.2.2.2, rfl⟩)
    ⟨fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h ↦ by
      have hval := congrArg Subtype.val h; dsimp only at hval
      obtain ⟨hP, hR⟩ := (cyclicSubmodule_eq_iff_of_isOrderThreeCanonicalAffinePair
        (Or.inl ⟨_, _, _, _, r₃₂, r₃₃, rfl, rfl⟩)
        (Or.inl ⟨_, _, _, _, r₃₂, r₃₃, rfl, rfl⟩)).mp hval
      rw [mkLower3_inj] at hP hR; simp [hP.2.1, hP.2.2.2.1, hR.2.1, hR.2.2.2.1],
     fun ⟨_, p₂₁, p₃₁, r₂₁, r₃₁, hM⟩ ↦ ⟨(p₂₁, p₃₁, r₂₁, r₃₁), Subtype.ext hM.symm⟩⟩

/-- Explicit `F × F × F × F ≃ orderThreeAffineFirstSubset2 r₃₂` bijection. -/
noncomputable def orderThreeAffineFirstSubset2Equiv (r₃₂ : F) :
    F × F × F × F ≃ orderThreeAffineFirstSubset2 r₃₂ :=
  Equiv.ofBijective
    (fun t ↦ ⟨cyclicSubmodule (mkLower3 0 t.1 1 t.2.1 0 0)
        (mkLower3 0 t.2.2.1 0 t.2.2.2 r₃₂ 1), t.1, t.2.1, t.2.2.1, t.2.2.2, rfl⟩)
    ⟨fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h ↦ by
      have hval := congrArg Subtype.val h; dsimp only at hval
      obtain ⟨hP, hR⟩ := (cyclicSubmodule_eq_iff_of_isOrderThreeCanonicalAffinePair
        (Or.inr (Or.inl ⟨_, _, _, _, r₃₂, rfl, rfl⟩))
        (Or.inr (Or.inl ⟨_, _, _, _, r₃₂, rfl, rfl⟩))).mp hval
      rw [mkLower3_inj] at hP hR; simp [hP.2.1, hP.2.2.2.1, hR.2.1, hR.2.2.2.1],
     fun ⟨_, p₂₁, p₃₁, r₂₁, r₃₁, hM⟩ ↦ ⟨(p₂₁, p₃₁, r₂₁, r₃₁), Subtype.ext hM.symm⟩⟩

/-- Explicit `F × F × F × F ≃ orderThreeAffineParamSubset1 k p₃₂ p₃₃` bijection. -/
noncomputable def orderThreeAffineParamSubset1Equiv (k p₃₂ p₃₃ : F) :
    F × F × F × F ≃ orderThreeAffineParamSubset1 k p₃₂ p₃₃ :=
  Equiv.ofBijective
    (fun t ↦ ⟨cyclicSubmodule (mkLower3 0 t.1 k t.2.1 p₃₂ p₃₃)
        (mkLower3 0 t.2.2.1 1 t.2.2.2 0 1), t.1, t.2.1, t.2.2.1, t.2.2.2, rfl⟩)
    ⟨fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h ↦ by
      have hval := congrArg Subtype.val h; dsimp only at hval
      obtain ⟨hP, hR⟩ := (cyclicSubmodule_eq_iff_of_isOrderThreeCanonicalAffinePair
        (Or.inr (Or.inr (Or.inl ⟨k, _, _, p₃₂, p₃₃, _, _, rfl, rfl⟩)))
        (Or.inr (Or.inr (Or.inl ⟨k, _, _, p₃₂, p₃₃, _, _, rfl, rfl⟩)))).mp hval
      rw [mkLower3_inj] at hP hR; simp [hP.2.1, hP.2.2.2.1, hR.2.1, hR.2.2.2.1],
     fun ⟨_, p₂₁, p₃₁, r₂₁, r₃₁, hM⟩ ↦ ⟨(p₂₁, p₃₁, r₂₁, r₃₁), Subtype.ext hM.symm⟩⟩

/-- Explicit `F × F × F × F ≃ orderThreeAffineParamSubset2 k p₃₂` bijection. -/
noncomputable def orderThreeAffineParamSubset2Equiv (k p₃₂ : F) :
    F × F × F × F ≃ orderThreeAffineParamSubset2 k p₃₂ :=
  Equiv.ofBijective
    (fun t ↦ ⟨cyclicSubmodule (mkLower3 0 t.1 k t.2.1 p₃₂ 1)
        (mkLower3 0 t.2.2.1 1 t.2.2.2 0 0), t.1, t.2.1, t.2.2.1, t.2.2.2, rfl⟩)
    ⟨fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h ↦ by
      have hval := congrArg Subtype.val h; dsimp only at hval
      obtain ⟨hP, hR⟩ := (cyclicSubmodule_eq_iff_of_isOrderThreeCanonicalAffinePair
        (Or.inr (Or.inr (Or.inr ⟨k, _, _, p₃₂, _, _, rfl, rfl⟩)))
        (Or.inr (Or.inr (Or.inr ⟨k, _, _, p₃₂, _, _, rfl, rfl⟩)))).mp hval
      rw [mkLower3_inj] at hP hR; simp [hP.2.1, hP.2.2.2.1, hR.2.1, hR.2.2.2.1],
     fun ⟨_, p₂₁, p₃₁, r₂₁, r₃₁, hM⟩ ↦ ⟨(p₂₁, p₃₁, r₂₁, r₃₁), Subtype.ext hM.symm⟩⟩

/-- Over any field `F`, `orderThreeAffineFirstSubset1 r₃₂ r₃₃` has cardinality
`Nat.card F ^ 4`. -/
theorem card_orderThreeAffineFirstSubset1 (r₃₂ r₃₃ : F) :
    Nat.card (orderThreeAffineFirstSubset1 r₃₂ r₃₃) = Nat.card F ^ 4 := by
  rw [← Nat.card_congr (orderThreeAffineFirstSubset1Equiv r₃₂ r₃₃)]; simp [Nat.card_prod]; ring

/-- Over any field `F`, `orderThreeAffineFirstSubset2 r₃₂` has cardinality
`Nat.card F ^ 4`. -/
theorem card_orderThreeAffineFirstSubset2 (r₃₂ : F) :
    Nat.card (orderThreeAffineFirstSubset2 r₃₂) = Nat.card F ^ 4 := by
  rw [← Nat.card_congr (orderThreeAffineFirstSubset2Equiv r₃₂)]; simp [Nat.card_prod]; ring

/-- Over any field `F`, `orderThreeAffineParamSubset1 k p₃₂ p₃₃` has cardinality
`Nat.card F ^ 4`. -/
theorem card_orderThreeAffineParamSubset1 (k p₃₂ p₃₃ : F) :
    Nat.card (orderThreeAffineParamSubset1 k p₃₂ p₃₃) = Nat.card F ^ 4 := by
  rw [← Nat.card_congr (orderThreeAffineParamSubset1Equiv k p₃₂ p₃₃)]
  simp [Nat.card_prod]; ring

/-- Over any field `F`, `orderThreeAffineParamSubset2 k p₃₂` has cardinality
`Nat.card F ^ 4`. -/
theorem card_orderThreeAffineParamSubset2 (k p₃₂ : F) :
    Nat.card (orderThreeAffineParamSubset2 k p₃₂) = Nat.card F ^ 4 := by
  rw [← Nat.card_congr (orderThreeAffineParamSubset2Equiv k p₃₂)]
  simp [Nat.card_prod]; ring

private lemma affineSubsetPair_canonical (s : (Unit ⊕ F) × ((F × F) ⊕ F)) (t : F × F × F × F) :
    IsOrderThreeCanonicalAffinePair (affineSubsetPair s t).1 (affineSubsetPair s t).2 := by
  rcases s with ⟨⟨⟩ | k, ⟨a, b⟩ | a⟩
  · exact Or.inl ⟨t.1, t.2.1, t.2.2.1, t.2.2.2, a, b, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨t.1, t.2.1, t.2.2.1, t.2.2.2, a, rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨k, t.1, t.2.1, a, b, t.2.2.1, t.2.2.2, rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨k, t.1, t.2.1, a, t.2.2.1, t.2.2.2, rfl, rfl⟩))

private lemma mem_orderThreeAffineSubset_iff (s : (Unit ⊕ F) × ((F × F) ⊕ F))
    (M : OrderThreeSub F) :
    M ∈ orderThreeAffineSubset s ↔
      ∃ t : F × F × F × F,
        M = cyclicSubmodule (affineSubsetPair s t).1 (affineSubsetPair s t).2 := by
  rcases s with ⟨⟨⟩ | k, ⟨a, b⟩ | a⟩ <;>
    exact ⟨fun ⟨p₂₁, p₃₁, r₂₁, r₃₁, h⟩ ↦ ⟨(p₂₁, p₃₁, r₂₁, r₃₁), h⟩,
      fun ⟨t, h⟩ ↦ ⟨t.1, t.2.1, t.2.2.1, t.2.2.2, h⟩⟩

/-- All `(q + 1)(q² + q)` subsets `orderThreeAffineSubset s` are pairwise disjoint. -/
theorem pairwise_disjoint_orderThreeAffineSubset :
    Pairwise (Function.onFun Disjoint (orderThreeAffineSubset (F := F))) := by
  intro s₁ s₂ hne; change Disjoint _ _; rw [Set.disjoint_left]; intro M hm₁ hm₂
  obtain ⟨t₁, rfl⟩ := (mem_orderThreeAffineSubset_iff s₁ M).mp hm₁
  obtain ⟨t₂, heq⟩ := (mem_orderThreeAffineSubset_iff s₂ _).mp hm₂
  obtain ⟨hP, hR⟩ := (cyclicSubmodule_eq_iff_of_isOrderThreeCanonicalAffinePair
    (affineSubsetPair_canonical s₁ t₁) (affineSubsetPair_canonical s₂ t₂)).mp heq
  rcases s₁ with ⟨⟨⟩ | k₁, ⟨a₁, b₁⟩ | a₁⟩ <;> rcases s₂ with ⟨⟨⟩ | k₂, ⟨a₂, b₂⟩ | a₂⟩ <;>
    dsimp [affineSubsetPair] at hP hR <;> rw [mkLower3_inj] at hP hR
  · exact hne (by simp [hR.2.2.2.2.1, hR.2.2.2.2.2])
  · exact one_ne_zero (α := F) hP.2.2.2.2.2
  · exact one_ne_zero (α := F) hR.2.2.1.symm
  · exact one_ne_zero (α := F) hR.2.2.1.symm
  · exact zero_ne_one (α := F) hP.2.2.2.2.2
  · exact hne (by simp [hR.2.2.2.2.1])
  · exact one_ne_zero (α := F) hR.2.2.1.symm
  · exact one_ne_zero (α := F) hR.2.2.1.symm
  · exact zero_ne_one (α := F) hR.2.2.1.symm
  · exact zero_ne_one (α := F) hR.2.2.1.symm
  · exact hne (by simp [hP.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2])
  · exact one_ne_zero (α := F) hR.2.2.2.2.2
  · exact zero_ne_one (α := F) hR.2.2.1.symm
  · exact zero_ne_one (α := F) hR.2.2.1.symm
  · exact zero_ne_one (α := F) hR.2.2.2.2.2
  · exact hne (by simp [hP.2.2.1, hP.2.2.2.2.1])

/-- `orderThreeAffineFirstSet F` and `orderThreeAffineParamSet k` are disjoint. -/
theorem disjoint_orderThreeAffineFirstSet_orderThreeAffineParamSet (k : F) :
    Disjoint (orderThreeAffineFirstSet F) (orderThreeAffineParamSet k) := by
  rw [Set.disjoint_left]; intro M hm₁ hmk
  have hs₁ : ∃ s₁ : (F × F) ⊕ F, M ∈ orderThreeAffineSubset (Sum.inl (), s₁) := by
    rcases hm₁ with hm | hm
    · obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hm; exact ⟨Sum.inl r, hr⟩
    · obtain ⟨r₃₂, hr⟩ := Set.mem_iUnion.mp hm; exact ⟨Sum.inr r₃₂, hr⟩
  have hsk : ∃ sk : (F × F) ⊕ F, M ∈ orderThreeAffineSubset (Sum.inr k, sk) := by
    rcases hmk with hm | hm
    · obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hm; exact ⟨Sum.inl p, hp⟩
    · obtain ⟨p₃₂, hp⟩ := Set.mem_iUnion.mp hm; exact ⟨Sum.inr p₃₂, hp⟩
  obtain ⟨s₁, hs₁'⟩ := hs₁; obtain ⟨sk, hsk'⟩ := hsk
  exact Set.disjoint_left.mp
    (pairwise_disjoint_orderThreeAffineSubset (by simp : (Sum.inl (), s₁) ≠ (Sum.inr k, sk)))
    hs₁' hsk'

/-- The `k`-sets `orderThreeAffineParamSet k` are pairwise disjoint across `k : F`. -/
theorem pairwise_disjoint_orderThreeAffineParamSet :
    Pairwise (Function.onFun Disjoint (orderThreeAffineParamSet (F := F))) := by
  intro k₁ k₂ hne; change Disjoint _ _; rw [Set.disjoint_left]; intro M h₁ h₂
  have hs₁ : ∃ s₁ : (F × F) ⊕ F, M ∈ orderThreeAffineSubset (Sum.inr k₁, s₁) := by
    rcases h₁ with hm | hm
    · obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hm; exact ⟨Sum.inl p, hp⟩
    · obtain ⟨p₃₂, hp⟩ := Set.mem_iUnion.mp hm; exact ⟨Sum.inr p₃₂, hp⟩
  have hs₂ : ∃ s₂ : (F × F) ⊕ F, M ∈ orderThreeAffineSubset (Sum.inr k₂, s₂) := by
    rcases h₂ with hm | hm
    · obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hm; exact ⟨Sum.inl p, hp⟩
    · obtain ⟨p₃₂, hp⟩ := Set.mem_iUnion.mp hm; exact ⟨Sum.inr p₃₂, hp⟩
  obtain ⟨s₁, hs₁'⟩ := hs₁; obtain ⟨s₂, hs₂'⟩ := hs₂
  exact Set.disjoint_left.mp
    (pairwise_disjoint_orderThreeAffineSubset (fun heq ↦ hne (Sum.inr.inj (congrArg Prod.fst heq))))
    hs₁' hs₂'

end OutlierAvoidingEnumerative

section OutlierAvoidingMain

variable {F : Type*} [Field F] [Finite F]

variable (F) in
/-- **Classification of outlier-avoiding non-free cyclic submodules of `²T₃(q)`.** Over a finite
field `F`, the set of outlier-avoiding non-free cyclic submodules equals
`orderThreeAffineFirstSet F ∪ ⋃ k : F, orderThreeAffineParamSet k`. -/
theorem setOf_isOrderThreeOutlierAvoidingNonFree_eq :
    {M : OrderThreeSub F | IsOrderThreeOutlierAvoidingNonFree M} =
      orderThreeAffineFirstSet F ∪ ⋃ k : F, orderThreeAffineParamSet k := by
  ext M; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion]
  constructor
  · intro hM
    obtain ⟨P, R, hP0, hR0, hunim, rfl⟩ := isOrderThreeOutlierAvoidingNonFree_iff_lowerRight2.mp hM
    obtain ⟨P', R', hcan, heq⟩ := exists_canonicalAffinePair_of_lowerRight2 hP0 hR0 hunim
    rw [heq]
    rcases hcan with ⟨p₂₁, p₃₁, r₂₁, r₃₁, r₃₂, r₃₃, rfl, rfl⟩ |
        ⟨p₂₁, p₃₁, r₂₁, r₃₁, r₃₂, rfl, rfl⟩ |
        ⟨k, p₂₁, p₃₁, p₃₂, p₃₃, r₂₁, r₃₁, rfl, rfl⟩ |
        ⟨k, p₂₁, p₃₁, p₃₂, r₂₁, r₃₁, rfl, rfl⟩
    · exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨(r₃₂, r₃₃), p₂₁, p₃₁, r₂₁, r₃₁, rfl⟩))
    · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨r₃₂, p₂₁, p₃₁, r₂₁, r₃₁, rfl⟩))
    · exact Or.inr ⟨k, Or.inl (Set.mem_iUnion.mpr ⟨(p₃₂, p₃₃), p₂₁, p₃₁, r₂₁, r₃₁, rfl⟩)⟩
    · exact Or.inr ⟨k, Or.inr (Set.mem_iUnion.mpr ⟨p₃₂, p₂₁, p₃₁, r₂₁, r₃₁, rfl⟩)⟩
  · intro hm
    have hmem : ∃ s t, M = cyclicSubmodule (affineSubsetPair s t).1 (affineSubsetPair s t).2 := by
      rcases hm with (h1 | h2) | ⟨k, h1 | h2⟩
      · obtain ⟨r, p₂₁, p₃₁, r₂₁, r₃₁, rfl⟩ := Set.mem_iUnion.mp h1
        exact ⟨(Sum.inl (), Sum.inl r), (p₂₁, p₃₁, r₂₁, r₃₁), rfl⟩
      · obtain ⟨r₃₂, p₂₁, p₃₁, r₂₁, r₃₁, rfl⟩ := Set.mem_iUnion.mp h2
        exact ⟨(Sum.inl (), Sum.inr r₃₂), (p₂₁, p₃₁, r₂₁, r₃₁), rfl⟩
      · obtain ⟨p, p₂₁, p₃₁, r₂₁, r₃₁, rfl⟩ := Set.mem_iUnion.mp h1
        exact ⟨(Sum.inr k, Sum.inl p), (p₂₁, p₃₁, r₂₁, r₃₁), rfl⟩
      · obtain ⟨p₃₂, p₂₁, p₃₁, r₂₁, r₃₁, rfl⟩ := Set.mem_iUnion.mp h2
        exact ⟨(Sum.inr k, Sum.inr p₃₂), (p₂₁, p₃₁, r₂₁, r₃₁), rfl⟩
    obtain ⟨s, t, rfl⟩ := hmem
    obtain ⟨hP0, hR0, hunim⟩ :=
      canonicalAffinePair_lowerRight2_unimodular (affineSubsetPair_canonical s t)
    exact isOrderThreeOutlierAvoidingNonFree_iff_lowerRight2.mpr ⟨_, _, hP0, hR0, hunim, rfl⟩

variable (F) in
/-- Over a finite field `F`, there are `(Nat.card F + 1) ^ 2 * Nat.card F ^ 5` outlier-avoiding
non-free cyclic submodules of `OrderThreeRing F × OrderThreeRing F`. -/
theorem card_isOrderThreeOutlierAvoidingNonFree :
    Nat.card {M : OrderThreeSub F // IsOrderThreeOutlierAvoidingNonFree M} =
      (Nat.card F + 1) ^ 2 * Nat.card F ^ 5 := by
  classical
  let AffSub := {M : OrderThreeSub F // IsOrderThreeOutlierAvoidingNonFree M}
  let Idx := ((Unit ⊕ F) × ((F × F) ⊕ F)) × (F × F × F × F)
  let f : Idx → AffSub := fun x ↦
    ⟨cyclicSubmodule (affineSubsetPair x.1 x.2).1 (affineSubsetPair x.1 x.2).2,
      by
        obtain ⟨hP0, hR0, hunim⟩ :=
          canonicalAffinePair_lowerRight2_unimodular (affineSubsetPair_canonical x.1 x.2)
        exact isOrderThreeOutlierAvoidingNonFree_iff_lowerRight2.mpr ⟨_, _, hP0, hR0, hunim, rfl⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨s₁, t₁⟩ ⟨s₂, t₂⟩ h
      have hval := congrArg Subtype.val h; dsimp only [f] at hval
      have hm₁ : cyclicSubmodule (affineSubsetPair s₁ t₁).1 (affineSubsetPair s₁ t₁).2 ∈
          orderThreeAffineSubset s₁ :=
        (mem_orderThreeAffineSubset_iff s₁ _).mpr ⟨t₁, rfl⟩
      have hm₂ : cyclicSubmodule (affineSubsetPair s₁ t₁).1 (affineSubsetPair s₁ t₁).2 ∈
          orderThreeAffineSubset s₂ :=
        (mem_orderThreeAffineSubset_iff s₂ _).mpr ⟨t₂, hval⟩
      have hs : s₁ = s₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (pairwise_disjoint_orderThreeAffineSubset hne) hm₁ hm₂
      subst hs
      obtain ⟨hP, hR⟩ := (cyclicSubmodule_eq_iff_of_isOrderThreeCanonicalAffinePair
        (affineSubsetPair_canonical s₁ t₁) (affineSubsetPair_canonical s₁ t₂)).mp hval
      rcases s₁ with ⟨⟨⟩ | k, ⟨a, b⟩ | a⟩ <;>
        dsimp [affineSubsetPair] at hP hR <;> rw [mkLower3_inj] at hP hR <;>
        exact Prod.ext rfl (Prod.ext hP.2.1 (Prod.ext hP.2.2.2.1 (Prod.ext hR.2.1 hR.2.2.2.1)))
    · rintro ⟨M, hM⟩
      have hm : M ∈ orderThreeAffineFirstSet F ∪ ⋃ k : F, orderThreeAffineParamSet k := by
        rw [← setOf_isOrderThreeOutlierAvoidingNonFree_eq]; exact hM
      rcases hm with (h1 | h2) | hm'
      · obtain ⟨r, p₂₁, p₃₁, r₂₁, r₃₁, rfl⟩ := Set.mem_iUnion.mp h1
        exact ⟨((Sum.inl (), Sum.inl r), (p₂₁, p₃₁, r₂₁, r₃₁)), rfl⟩
      · obtain ⟨r₃₂, p₂₁, p₃₁, r₂₁, r₃₁, rfl⟩ := Set.mem_iUnion.mp h2
        exact ⟨((Sum.inl (), Sum.inr r₃₂), (p₂₁, p₃₁, r₂₁, r₃₁)), rfl⟩
      · obtain ⟨k, h1 | h2⟩ := Set.mem_iUnion.mp hm'
        · obtain ⟨p, p₂₁, p₃₁, r₂₁, r₃₁, rfl⟩ := Set.mem_iUnion.mp h1
          exact ⟨((Sum.inr k, Sum.inl p), (p₂₁, p₃₁, r₂₁, r₃₁)), rfl⟩
        · obtain ⟨p₃₂, p₂₁, p₃₁, r₂₁, r₃₁, rfl⟩ := Set.mem_iUnion.mp h2
          exact ⟨((Sum.inr k, Sum.inr p₃₂), (p₂₁, p₃₁, r₂₁, r₃₁)), rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij)]
  simp only [Idx, Nat.card_prod, Nat.card_sum, Nat.card_unique]
  ring

end OutlierAvoidingMain

/-- Intended-domain witness on `²T₃(𝔽₂)`: there are `288` outlier-avoiding non-free cyclic
submodules. -/
theorem card_isOrderThreeOutlierAvoidingNonFree_zmodTwo :
    Nat.card {M : OrderThreeSub (ZMod 2) // IsOrderThreeOutlierAvoidingNonFree M} = 288 := by
  rw [card_isOrderThreeOutlierAvoidingNonFree, Nat.card_zmod 2]; norm_num

end Papers.arxiv_1903_04287
