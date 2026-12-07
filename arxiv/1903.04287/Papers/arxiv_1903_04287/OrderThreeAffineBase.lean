module

public import Papers.arxiv_1903_04287.OrderThreeContainment

import Mathlib.Tactic.LinearCombination

/-!
# Affine Planes of Order `q` Linked with `ℙ(T_3(q))`

Order-`3` affine point and line carriers, left-unit normalization invariance, canonical affine
plane parameterization, unimodular line characterizations, slope–intercept coordinatizations, and
Theorem 7 affine plane isomorphisms over `3 × 3` lower-triangular matrices from Section 4
(lines 1036–1119) of Edyta Bartnicka and Metod Saniga, *Affine and Projective Planes Linked with
Projective Lines over Certain Rings of Lower Triangular Matrices* (`arXiv:1903.04287v2`), under
standard Lean axioms.

## Main declarations
* **Order-`3` affine carriers**: `orderThreeAffinePointSet`, `orderThreeAffineLineSet`,
  `OrderThreeAffinePoint`, `OrderThreeAffineLine`, `instMembershipOrderThreeAffine`.
* **Normalization invariance & line characterizations**: `isUnimodularPair_mkLower2_iff`,
  `orderThreeAffinePointSet_unit_mul`, `orderThreeAffineLineSet_unit_mul`,
  `orderThreeCanonicalLowerRightPair`, `orderThreeCanonicalAffinePointSet`,
  `orderThreeCanonicalAffinePointSet_subset_affineSubset`, `orderThreeCanonicalAffinePointSet_inj`,
  `existsUnique_orderThreeCanonicalAffinePointSet`,
  `orderThreeAffinePointSet_subset_outlierAvoiding_iff`,
  `exists_mem_orderThreeProjLineSubsetFamily_of_mem_affineLineSet`,
  `exists_projLinePoint_of_mem_orderThreeAffineLineSet`,
  `mem_orderThreeAffineLineSet_of_lowerRight2_eq_iff`, `mem_orderThreeAffineLineSet_canonical_iff`,
  `OrderThreeAffineLine.ofUnimodularOn`, `OrderThreeAffineLine.ofUnimodular`.
* **Slope–intercept coordinatization & Theorem 7**:
  `orderThreeAffinePointEquiv`, `orderThreeAffineLineEquiv`, `orderThreeAffinePointEquiv_mem_inl`,
  `orderThreeAffinePointEquiv_mem_inr`, `orderThreeAffinePlaneIso`, `orderThreeAffinePlane`,
  `orderThreeAffinePlane_order`, `card_orderThreeAffinePoint`, `card_orderThreeAffineLine`,
  `orderThreeAffinePointEquivOfSubset`, `orderThreeAffineLineEquivOfSubset`,
  `orderThreeAffinePointEquivOfSubset_mem_inl`, `orderThreeAffinePointEquivOfSubset_mem_inr`,
  `orderThreeAffinePlaneIsoOfSubset`, `orderThreeAffinePlane_of_subset`,
  `orderThreeAffinePlane_order_of_subset`.

## Source correspondence
* `arXiv:1903.04287`: Theorem 7 (, lines 1036–1119).

## Formalization Notes
None.
-/
public section
namespace Papers.arxiv_1903_04287
open Matrix
local notation "OrderThreeSub " F =>
  Submodule (OrderThreeRing F) (OrderThreeRing F × OrderThreeRing F)
local notation "OrderThreeProj " F => LowerTriangularProjectiveLine 3 F
/-! ### 1. Point and line sets and carriers for order-`3` affine planes -/
section Carriers
/-- Cyclic submodules parameterized by varying `(3, 1)` entries `(p₃₁, r₃₁)` over a ring `R`. -/
@[expose] def orderThreeAffinePointSet {R : Type*} [Ring R]
    (p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : R) : Set (OrderThreeSub R) :=
  {M | ∃ p₃₁ r₃₁ : R,
    M = cyclicSubmodule (mkLower3 0 p₂₁ x₂₂ p₃₁ x₃₂ x₃₃) (mkLower3 0 r₂₁ y₂₂ r₃₁ y₃₂ y₃₃)}
/-- Definitional unfolding of `orderThreeAffinePointSet`. -/
theorem orderThreeAffinePointSet_def {R : Type*} [Ring R]
    (p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : R) :
    orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ =
      {M | ∃ p₃₁ r₃₁ : R, M = cyclicSubmodule (mkLower3 0 p₂₁ x₂₂ p₃₁ x₃₂ x₃₃)
        (mkLower3 0 r₂₁ y₂₂ r₃₁ y₃₂ y₃₃)} := rfl
/-- Membership characterization for `orderThreeAffinePointSet`. -/
@[simp, grind =] theorem mem_orderThreeAffinePointSet_iff {R : Type*} [Ring R]
    {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : R} {M : OrderThreeSub R} :
    M ∈ orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ ↔
      ∃ p₃₁ r₃₁ : R, M = cyclicSubmodule (mkLower3 0 p₂₁ x₂₂ p₃₁ x₃₂ x₃₃)
        (mkLower3 0 r₂₁ y₂₂ r₃₁ y₃₂ y₃₃) := Iff.rfl
/-- Free cyclic submodules containing at least one member of `orderThreeAffinePointSet`. -/
@[expose] def orderThreeAffineLineSet {R : Type*} [Ring R]
    (p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : R) : Set (OrderThreeSub R) :=
  {L | IsFreeCyclicSubmodule L ∧
    ∃ M ∈ orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃, M ≤ L}
/-- Definitional unfolding of `orderThreeAffineLineSet`. -/
theorem orderThreeAffineLineSet_def {R : Type*} [Ring R]
    (p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : R) :
    orderThreeAffineLineSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ =
      {L | IsFreeCyclicSubmodule L ∧
        ∃ M ∈ orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃, M ≤ L} := rfl
/-- Membership characterization for `orderThreeAffineLineSet`. -/
@[simp, grind =] theorem mem_orderThreeAffineLineSet_iff {R : Type*} [Ring R]
    {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : R} {L : OrderThreeSub R} :
    L ∈ orderThreeAffineLineSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ ↔
      IsFreeCyclicSubmodule L ∧
        ∃ M ∈ orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃, M ≤ L := Iff.rfl
/-- Point carrier of the order-`3` affine plane for `(p₂₁, x₂₂, x₃₂, x₃₃, r₂₁, y₂₂, y₃₂, y₃₃)`. -/
@[expose] def OrderThreeAffinePoint {F : Type*} [Ring F]
    (p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F) : Type _ :=
  {M : OrderThreeSub F // M ∈ orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃}
/-- Extensionality for `OrderThreeAffinePoint`. -/
@[ext] theorem OrderThreeAffinePoint.ext {F : Type*} [Ring F] {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F}
    {M₁ M₂ : OrderThreeAffinePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃}
    (h : M₁.1 = M₂.1) : M₁ = M₂ := Subtype.ext h
/-- Line carrier of the order-`3` affine plane for `(p₂₁, x₂₂, x₃₂, x₃₃, r₂₁, y₂₂, y₃₂, y₃₃)`. -/
@[expose] def OrderThreeAffineLine {F : Type*} [Ring F]
    (p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F) : Type _ :=
  {L : OrderThreeSub F // L ∈ orderThreeAffineLineSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃}
/-- Extensionality for `OrderThreeAffineLine`. -/
@[ext] theorem OrderThreeAffineLine.ext {F : Type*} [Ring F] {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F}
    {L₁ L₂ : OrderThreeAffineLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃}
    (h : L₁.1 = L₂.1) : L₁ = L₂ := Subtype.ext h
/-- Point-line incidence on `(OrderThreeAffinePoint, OrderThreeAffineLine)` via `M.1 ≤ L.1`. -/
instance instMembershipOrderThreeAffine {F : Type*} [Ring F]
    (p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F) :
    Membership (OrderThreeAffinePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
      (OrderThreeAffineLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃) := ⟨fun L M ↦ M.1 ≤ L.1⟩
/-- Unfolding of point-line incidence on `OrderThreeAffineLine`. -/
@[simp, grind =] theorem mem_orderThreeAffineLine_iff {F : Type*} [Ring F]
    {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F}
    {M : OrderThreeAffinePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃}
    {L : OrderThreeAffineLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃} : M ∈ L ↔ M.1 ≤ L.1 := Iff.rfl
end Carriers
/-! ### 2. Hypothesis equivalence, normalization invariance, and line characterizations -/
section NormalizationAndLines
/-- Diagonal criterion for `IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)`. -/
theorem isUnimodularPair_mkLower2_iff {R : Type*} [Ring R] {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : R} :
    IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃) ↔
      (x₂₂ ≠ 0 ∨ y₂₂ ≠ 0) ∧ (x₃₃ ≠ 0 ∨ y₃₃ ≠ 0) := by
  rw [isUnimodularPair_iff, Fin.forall_fin_two]; simp
private lemma orderThreeAffinePointSet_subset_unit_mul {R : Type*} [Ring R]
    (u : (TernionRing R)ˣ) (p₂₁ : R) (B : TernionRing R) (r₂₁ : R) (C : TernionRing R) :
    orderThreeAffinePointSet p₂₁ (B.1 0 0) (B.1 1 0) (B.1 1 1)
        r₂₁ (C.1 0 0) (C.1 1 0) (C.1 1 1) ⊆
      orderThreeAffinePointSet (u.1.1 0 0 * p₂₁)
        ((u.1 * B).1 0 0) ((u.1 * B).1 1 0) ((u.1 * B).1 1 1) (u.1.1 0 0 * r₂₁)
        ((u.1 * C).1 0 0) ((u.1 * C).1 1 0) ((u.1 * C).1 1 1) := by
  rintro M ⟨p₃₁, r₃₁, rfl⟩
  refine ⟨u.1.1 1 0 * p₂₁ + u.1.1 1 1 * p₃₁, u.1.1 1 0 * r₂₁ + u.1.1 1 1 * r₃₁, ?_⟩
  rw [← cyclicSubmodule_unit_mul (embedLowerRight2Unit u)]; congr 1
  · rw [coe_embedLowerRight2Unit, embedLowerRight2_mul_mkLower3_zero, ← eq_mkLower2 B]
  · rw [coe_embedLowerRight2Unit, embedLowerRight2_mul_mkLower3_zero, ← eq_mkLower2 C]
/-- **Left-unit normalization invariance of `orderThreeAffinePointSet`.** Left-multiplying the
lower-right blocks by `u : (TernionRing R)ˣ` and `(p₂₁, r₂₁)` by `u.1.1 0 0` preserves the set. -/
theorem orderThreeAffinePointSet_unit_mul {R : Type*} [Ring R]
    (u : (TernionRing R)ˣ) (p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : R) :
    orderThreeAffinePointSet (u.1.1 0 0 * p₂₁)
        ((u.1 * mkLower2 x₂₂ x₃₂ x₃₃).1 0 0) ((u.1 * mkLower2 x₂₂ x₃₂ x₃₃).1 1 0)
        ((u.1 * mkLower2 x₂₂ x₃₂ x₃₃).1 1 1) (u.1.1 0 0 * r₂₁)
        ((u.1 * mkLower2 y₂₂ y₃₂ y₃₃).1 0 0) ((u.1 * mkLower2 y₂₂ y₃₂ y₃₃).1 1 0)
        ((u.1 * mkLower2 y₂₂ y₃₂ y₃₃).1 1 1) =
      orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ := by
  let B : TernionRing R := mkLower2 x₂₂ x₃₂ x₃₃; let C : TernionRing R := mkLower2 y₂₂ y₃₂ y₃₃
  apply Set.Subset.antisymm
  · have hu00 : u⁻¹.1.1 0 0 * u.1.1 0 0 = 1 := by
      have h1 : (u⁻¹.1 * u.1).1 0 0 = (1 : TernionRing R).1 0 0 := by rw [u.inv_mul]
      (conv_lhs at h1 => rw [eq_mkLower2 u⁻¹.1, eq_mkLower2 u.1]); simpa [← mkLower2_one] using h1
    simpa only [B, C, ← mul_assoc, hu00, u.inv_mul, one_mul, mkLower2_apply_00, mkLower2_apply_10,
      mkLower2_apply_11] using orderThreeAffinePointSet_subset_unit_mul u⁻¹
        (u.1.1 0 0 * p₂₁) (u.1 * B) (u.1.1 0 0 * r₂₁) (u.1 * C)
  · exact orderThreeAffinePointSet_subset_unit_mul u p₂₁ B r₂₁ C
/-- **Left-unit normalization invariance of `orderThreeAffineLineSet`.** Left-multiplying the
lower-right blocks by `u : (TernionRing R)ˣ` and `(p₂₁, r₂₁)` by `u.1.1 0 0` preserves the set. -/
theorem orderThreeAffineLineSet_unit_mul {R : Type*} [Ring R]
    (u : (TernionRing R)ˣ) (p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : R) :
    orderThreeAffineLineSet (u.1.1 0 0 * p₂₁)
        ((u.1 * mkLower2 x₂₂ x₃₂ x₃₃).1 0 0) ((u.1 * mkLower2 x₂₂ x₃₂ x₃₃).1 1 0)
        ((u.1 * mkLower2 x₂₂ x₃₂ x₃₃).1 1 1) (u.1.1 0 0 * r₂₁)
        ((u.1 * mkLower2 y₂₂ y₃₂ y₃₃).1 0 0) ((u.1 * mkLower2 y₂₂ y₃₂ y₃₃).1 1 0)
        ((u.1 * mkLower2 y₂₂ y₃₂ y₃₃).1 1 1) =
      orderThreeAffineLineSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ := by
  simp only [orderThreeAffineLineSet_def, orderThreeAffinePointSet_unit_mul]
/-- The four canonical lower-right `2 × 2` pairs indexed by `(Unit ⊕ F) × ((F × F) ⊕ F)`. -/
@[expose] def orderThreeCanonicalLowerRightPair {F : Type*} [Ring F] :
    (Unit ⊕ F) × ((F × F) ⊕ F) → TernionRing F × TernionRing F
  | (Sum.inl (), Sum.inl (r₃₂, r₃₃)) => (mkLower2 1 0 1, mkLower2 0 r₃₂ r₃₃)
  | (Sum.inl (), Sum.inr r₃₂) => (mkLower2 1 0 0, mkLower2 0 r₃₂ 1)
  | (Sum.inr k, Sum.inl (p₃₂, p₃₃)) => (mkLower2 k p₃₂ p₃₃, mkLower2 1 0 1)
  | (Sum.inr k, Sum.inr p₃₂) => (mkLower2 k p₃₂ 1, mkLower2 1 0 0)
/-- Evaluation of `orderThreeCanonicalLowerRightPair` on `(Sum.inl (), Sum.inl (r₃₂, r₃₃))`. -/
@[simp, grind =] theorem orderThreeCanonicalLowerRightPair_inl_inl {F : Type*} [Ring F]
    (r₃₂ r₃₃ : F) : orderThreeCanonicalLowerRightPair (Sum.inl (), Sum.inl (r₃₂, r₃₃)) =
      (mkLower2 1 0 1, mkLower2 0 r₃₂ r₃₃) := rfl
/-- Evaluation of `orderThreeCanonicalLowerRightPair` on `(Sum.inl (), Sum.inr r₃₂)`. -/
@[simp, grind =] theorem orderThreeCanonicalLowerRightPair_inl_inr {F : Type*} [Ring F]
    (r₃₂ : F) : orderThreeCanonicalLowerRightPair (Sum.inl (), Sum.inr r₃₂) =
      (mkLower2 1 0 0, mkLower2 0 r₃₂ 1) := rfl
/-- Evaluation of `orderThreeCanonicalLowerRightPair` on `(Sum.inr k, Sum.inl (p₃₂, p₃₃))`. -/
@[simp, grind =] theorem orderThreeCanonicalLowerRightPair_inr_inl {F : Type*} [Ring F]
    (k p₃₂ p₃₃ : F) : orderThreeCanonicalLowerRightPair (Sum.inr k, Sum.inl (p₃₂, p₃₃)) =
      (mkLower2 k p₃₂ p₃₃, mkLower2 1 0 1) := rfl
/-- Evaluation of `orderThreeCanonicalLowerRightPair` on `(Sum.inr k, Sum.inr p₃₂)`. -/
@[simp, grind =] theorem orderThreeCanonicalLowerRightPair_inr_inr {F : Type*} [Ring F]
    (k p₃₂ : F) : orderThreeCanonicalLowerRightPair (Sum.inr k, Sum.inr p₃₂) =
      (mkLower2 k p₃₂ 1, mkLower2 1 0 0) := rfl
/-- Canonical affine point set indexed by subset parameter `s` and `(p₂₁, r₂₁) : F × F`. -/
@[expose] def orderThreeCanonicalAffinePointSet {F : Type*} [Ring F]
    (s : (Unit ⊕ F) × ((F × F) ⊕ F)) (pr₂₁ : F × F) : Set (OrderThreeSub F) :=
  orderThreeAffinePointSet pr₂₁.1 ((orderThreeCanonicalLowerRightPair s).1.1 0 0)
    ((orderThreeCanonicalLowerRightPair s).1.1 1 0) ((orderThreeCanonicalLowerRightPair s).1.1 1 1)
    pr₂₁.2 ((orderThreeCanonicalLowerRightPair s).2.1 0 0)
    ((orderThreeCanonicalLowerRightPair s).2.1 1 0) ((orderThreeCanonicalLowerRightPair s).2.1 1 1)
/-- Definitional unfolding of `orderThreeCanonicalAffinePointSet`. -/
theorem orderThreeCanonicalAffinePointSet_def {F : Type*} [Ring F]
    (s : (Unit ⊕ F) × ((F × F) ⊕ F)) (pr₂₁ : F × F) :
    orderThreeCanonicalAffinePointSet s pr₂₁ = orderThreeAffinePointSet pr₂₁.1
      ((orderThreeCanonicalLowerRightPair s).1.1 0 0)
      ((orderThreeCanonicalLowerRightPair s).1.1 1 0)
      ((orderThreeCanonicalLowerRightPair s).1.1 1 1) pr₂₁.2
      ((orderThreeCanonicalLowerRightPair s).2.1 0 0)
      ((orderThreeCanonicalLowerRightPair s).2.1 1 0)
      ((orderThreeCanonicalLowerRightPair s).2.1 1 1) := rfl
/-- Every `orderThreeCanonicalAffinePointSet s pr₂₁` is contained in `orderThreeAffineSubset s`. -/
theorem orderThreeCanonicalAffinePointSet_subset_affineSubset {F : Type*} [Ring F]
    (s : (Unit ⊕ F) × ((F × F) ⊕ F)) (pr₂₁ : F × F) :
    orderThreeCanonicalAffinePointSet s pr₂₁ ⊆ orderThreeAffineSubset s := by
  rintro M ⟨p₃₁, r₃₁, rfl⟩
  rcases s with ⟨⟨⟩ | k, ⟨a, b⟩ | a⟩ <;> exact ⟨pr₂₁.1, p₃₁, pr₂₁.2, r₃₁, rfl⟩
section FieldNormalization
variable {F : Type*} [Field F]
private lemma lowerRight2_eq_one_entries {A X Y : OrderThreeRing F} {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃))
    (hXbot : lowerRight2RingHom F X = mkLower2 x₂₂ x₃₂ x₃₃)
    (hYbot : lowerRight2RingHom F Y = mkLower2 y₂₂ y₃₂ y₃₃)
    (hAX : lowerRight2RingHom F (A * X) = mkLower2 x₂₂ x₃₂ x₃₃)
    (hAY : lowerRight2RingHom F (A * Y) = mkLower2 y₂₂ y₃₂ y₃₃) :
    A.1 1 1 = 1 ∧ A.1 2 1 = 0 ∧ A.1 2 2 = 1 := by
  have hA2 : lowerRight2RingHom F A = 1 :=
    sub_eq_zero.mp (hbot.eq_zero_of_mul_eq_zero
      (by rw [sub_mul, one_mul, ← hXbot, ← map_mul, hAX, hXbot, sub_self])
      (by rw [sub_mul, one_mul, ← hYbot, ← map_mul, hAY, hYbot, sub_self]))
  exact ⟨by simpa [← mkLower2_one] using congrFun (congrFun (congrArg Subtype.val hA2) 0) 0,
    by simpa [← mkLower2_one] using congrFun (congrFun (congrArg Subtype.val hA2) 1) 0,
    by simpa [← mkLower2_one] using congrFun (congrFun (congrArg Subtype.val hA2) 1) 1⟩
private lemma isCanonicalAffinePair_of_canonicalLowerRight
    (s : (Unit ⊕ F) × ((F × F) ⊕ F)) (p₂₁ p₃₁ r₂₁ r₃₁ : F) :
    IsOrderThreeCanonicalAffinePair
      (mkLower3 0 p₂₁ ((orderThreeCanonicalLowerRightPair s).1.1 0 0) p₃₁
        ((orderThreeCanonicalLowerRightPair s).1.1 1 0)
        ((orderThreeCanonicalLowerRightPair s).1.1 1 1))
      (mkLower3 0 r₂₁ ((orderThreeCanonicalLowerRightPair s).2.1 0 0) r₃₁
        ((orderThreeCanonicalLowerRightPair s).2.1 1 0)
        ((orderThreeCanonicalLowerRightPair s).2.1 1 1)) := by
  rw [isOrderThreeCanonicalAffinePair_iff]; rcases s with ⟨⟨⟩ | k, ⟨a, b⟩ | a⟩
  · exact Or.inl ⟨p₂₁, p₃₁, r₂₁, r₃₁, a, b, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨p₂₁, p₃₁, r₂₁, r₃₁, a, rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨k, p₂₁, p₃₁, a, b, r₂₁, r₃₁, rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨k, p₂₁, p₃₁, a, r₂₁, r₃₁, rfl, rfl⟩))
/-- Injectivity of `orderThreeCanonicalAffinePointSet`. -/
theorem orderThreeCanonicalAffinePointSet_inj
    {s₁ s₂ : (Unit ⊕ F) × ((F × F) ⊕ F)} {pr₁ pr₂ : F × F} :
    orderThreeCanonicalAffinePointSet s₁ pr₁ = orderThreeCanonicalAffinePointSet s₂ pr₂ ↔
      s₁ = s₂ ∧ pr₁ = pr₂ := by
  refine ⟨fun heq ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  let q := orderThreeCanonicalLowerRightPair s₁
  let M₀ := cyclicSubmodule (mkLower3 0 pr₁.1 (q.1.1 0 0) 0 (q.1.1 1 0) (q.1.1 1 1))
    (mkLower3 0 pr₁.2 (q.2.1 0 0) 0 (q.2.1 1 0) (q.2.1 1 1))
  have hm₁ : M₀ ∈ orderThreeCanonicalAffinePointSet s₁ pr₁ := ⟨0, 0, rfl⟩
  have hm₂ : M₀ ∈ orderThreeCanonicalAffinePointSet s₂ pr₂ := heq ▸ hm₁
  have hs : s₁ = s₂ := by
    by_contra hne; exact Set.disjoint_left.mp (pairwise_disjoint_orderThreeAffineSubset hne)
      (orderThreeCanonicalAffinePointSet_subset_affineSubset s₁ pr₁ hm₁)
      (orderThreeCanonicalAffinePointSet_subset_affineSubset s₂ pr₂ hm₂)
  subst hs; obtain ⟨p₃₁, r₃₁, hM₀⟩ := hm₂
  obtain ⟨hP, hR⟩ := (cyclicSubmodule_eq_iff_of_isOrderThreeCanonicalAffinePair
    (isCanonicalAffinePair_of_canonicalLowerRight s₁ pr₁.1 0 pr₁.2 0)
    (isCanonicalAffinePair_of_canonicalLowerRight s₁ pr₂.1 p₃₁ pr₂.2 r₃₁)).mp hM₀
  rw [mkLower3_inj] at hP hR; exact ⟨rfl, Prod.ext hP.2.1 hR.2.1⟩
/-- **Unique canonical parameterization of every valid `orderThreeAffinePointSet`.** Under
lower-right unimodularity, `orderThreeAffinePointSet ...` equals a unique canonical point set. -/
theorem existsUnique_orderThreeCanonicalAffinePointSet {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) :
    ∃! sp : ((Unit ⊕ F) × ((F × F) ⊕ F)) × (F × F),
      orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ =
        orderThreeCanonicalAffinePointSet sp.1 sp.2 := by
  let P₀ := mkLower3 0 p₂₁ x₂₂ 0 x₃₂ x₃₃; let R₀ := mkLower3 0 r₂₁ y₂₂ 0 y₃₂ y₃₃
  obtain ⟨⟨P', R'⟩, ⟨hcan', hcyc'⟩, -⟩ :=
    existsUnique_isOrderThreeCanonicalAffinePair_of_lowerRight2 (P := P₀) (R := R₀) rfl rfl hbot
  obtain ⟨A, hAP₀, hAR₀⟩ := cyclicSubmodule_le_iff.mp hcyc'.symm.le
  obtain ⟨B, hBP', hBR'⟩ := cyclicSubmodule_le_iff.mp hcyc'.le
  have h2eq : cyclicSubmodule (lowerRight2RingHom F P') (lowerRight2RingHom F R') =
      cyclicSubmodule (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃) :=
    le_antisymm
      (cyclicSubmodule_le_iff.mpr ⟨lowerRight2RingHom F A,
        by simpa [P₀] using congrArg (lowerRight2RingHom F) hAP₀,
        by simpa [R₀] using congrArg (lowerRight2RingHom F) hAR₀⟩)
      (cyclicSubmodule_le_iff.mpr ⟨lowerRight2RingHom F B,
        by simpa [P₀] using congrArg (lowerRight2RingHom F) hBP',
        by simpa [R₀] using congrArg (lowerRight2RingHom F) hBR'⟩)
  obtain ⟨u, huP, huR⟩ := (cyclicSubmodule_eq_iff_of_isUnimodularPair hbot).mp h2eq
  obtain ⟨s, hs⟩ : ∃ s : (Unit ⊕ F) × ((F × F) ⊕ F),
      (lowerRight2RingHom F P', lowerRight2RingHom F R') = orderThreeCanonicalLowerRightPair s := by
    rcases isOrderThreeCanonicalAffinePair_iff.mp hcan' with
        ⟨_, _, _, _, r₃₂, r₃₃, rfl, rfl⟩ | ⟨_, _, _, _, r₃₂, rfl, rfl⟩ |
        ⟨k, _, _, p₃₂, p₃₃, _, _, rfl, rfl⟩ | ⟨k, _, _, p₃₂, _, _, rfl, rfl⟩
    · exact ⟨(Sum.inl (), Sum.inl (r₃₂, r₃₃)), rfl⟩
    · exact ⟨(Sum.inl (), Sum.inr r₃₂), rfl⟩
    · exact ⟨(Sum.inr k, Sum.inl (p₃₂, p₃₃)), rfl⟩
    · exact ⟨(Sum.inr k, Sum.inr p₃₂), rfl⟩
  rcases Prod.ext_iff.mp hs with ⟨hsP, hsR⟩; dsimp only at hsP hsR
  have heq_set : orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ =
      orderThreeCanonicalAffinePointSet s (u.1.1 0 0 * p₂₁, u.1.1 0 0 * r₂₁) := by
    rw [← orderThreeAffinePointSet_unit_mul u p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃,
      ← huP, ← huR, hsP, hsR]; rfl
  exact ⟨(s, (u.1.1 0 0 * p₂₁, u.1.1 0 0 * r₂₁)), heq_set, fun ⟨_, _⟩ h' ↦
    Prod.ext_iff.mpr (orderThreeCanonicalAffinePointSet_inj.mp (h'.symm.trans heq_set))⟩
end FieldNormalization
section FiniteFieldLines
variable {F : Type*} [Field F] [Finite F]
/-- **Equivalence of the outlier-avoiding subset hypothesis and lower-right unimodularity.** -/
theorem orderThreeAffinePointSet_subset_outlierAvoiding_iff {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F} :
    orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ ⊆
        {M | IsOrderThreeOutlierAvoidingNonFree M} ↔
      IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃) := by
  refine ⟨fun h ↦ (isOrderThreeOutlierAvoidingNonFree_cyclicSubmodule_iff.mp
      (h (mem_orderThreeAffinePointSet_iff.mpr ⟨0, 0, rfl⟩))).2.2, ?_⟩
  rintro hbot _ ⟨_, _, rfl⟩
  exact isOrderThreeOutlierAvoidingNonFree_cyclicSubmodule_iff.mpr ⟨rfl, rfl, hbot⟩
/-- Every line `L` of a canonical affine plane comes from `orderThreeProjLineSubsetFamily`. -/
theorem exists_mem_orderThreeProjLineSubsetFamily_of_mem_affineLineSet
    {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F} {s : (Unit ⊕ F) × ((F × F) ⊕ F)} {pr₂₁ : F × F}
    (heq : orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ =
      orderThreeCanonicalAffinePointSet s pr₂₁) {L : OrderThreeSub F}
    (hL : L ∈ orderThreeAffineLineSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃) :
    ∃ Q ∈ orderThreeProjLineSubsetFamily (orderThreeSubsetIndexEquiv F s), L = Q.1 := by
  obtain ⟨hfree, M, hM, hML⟩ := hL; rw [heq] at hM
  exact exists_mem_orderThreeProjLineSubsetFamily_of_isFreeCyclicSubmodule
    (orderThreeCanonicalAffinePointSet_subset_affineSubset s pr₂₁ hM) hfree hML
/-- Every `L ∈ orderThreeAffineLineSet ...` under lower-right unimodularity is a point of
`ℙ(T_3(F))`. -/
theorem exists_projLinePoint_of_mem_orderThreeAffineLineSet {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) {L : OrderThreeSub F}
    (hL : L ∈ orderThreeAffineLineSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃) :
    ∃ Q : OrderThreeProj F, L = Q.1 := by
  obtain ⟨⟨s, pr⟩, heq, -⟩ :=
    existsUnique_orderThreeCanonicalAffinePointSet (p₂₁ := p₂₁) (r₂₁ := r₂₁) hbot
  exact (exists_mem_orderThreeProjLineSubsetFamily_of_mem_affineLineSet heq hL).imp fun _ h ↦ h.2
/-- **Characterization of affine lines with matching lower-right `2 × 2` blocks.** -/
theorem mem_orderThreeAffineLineSet_of_lowerRight2_eq_iff
    {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F} {X Y : OrderThreeRing F} (hXY : IsUnimodularPair X Y)
    (hXbot : lowerRight2RingHom F X = mkLower2 x₂₂ x₃₂ x₃₃)
    (hYbot : lowerRight2RingHom F Y = mkLower2 y₂₂ y₃₂ y₃₃) :
    cyclicSubmodule X Y ∈ orderThreeAffineLineSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ ↔
      ∃ a : F, p₂₁ = a * X.1 0 0 + X.1 1 0 ∧ r₂₁ = a * Y.1 0 0 + Y.1 1 0 := by
  have hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃) := by
    rw [isUnimodularPair_iff]; intro i; fin_cases i
    exacts [by simpa [← hXbot, ← hYbot] using hXY 1, by simpa [← hXbot, ← hYbot] using hXY 2]
  rw [mem_orderThreeAffineLineSet_iff]; constructor
  · rintro ⟨_, _, ⟨p₃₁, r₃₁, rfl⟩, hle⟩
    obtain ⟨A, hAX, hAY⟩ := cyclicSubmodule_le_iff.mp hle
    obtain ⟨hA11, -, -⟩ := lowerRight2_eq_one_entries hbot hXbot hYbot
      (by rw [hAX, lowerRight2RingHom_mkLower3]) (by rw [hAY, lowerRight2RingHom_mkLower3])
    have hp : (A * X).1 1 0 = p₂₁ := by rw [hAX]; rfl
    have hr : (A * Y).1 1 0 = r₂₁ := by rw [hAY]; rfl
    (conv_lhs at hp => rw [eq_mkLower3 A, eq_mkLower3 X, hA11]); simp at hp
    (conv_lhs at hr => rw [eq_mkLower3 A, eq_mkLower3 Y, hA11]); simp at hr
    exact ⟨A.1 1 0, hp.symm, hr.symm⟩
  · rintro ⟨a, hp₂₁, hr₂₁⟩
    refine ⟨hXY.isFreeCyclicSubmodule,
      cyclicSubmodule (mkLower3 0 p₂₁ x₂₂ (X.1 2 0) x₃₂ x₃₃)
        (mkLower3 0 r₂₁ y₂₂ (Y.1 2 0) y₃₂ y₃₃), ⟨X.1 2 0, Y.1 2 0, rfl⟩,
      cyclicSubmodule_le_iff.mpr ⟨mkLower3 0 a 1 0 0 1, ?_, ?_⟩⟩
    · rw [lowerRight2RingHom_def, mkLower2_inj] at hXbot
      conv_lhs => rw [eq_mkLower3 X, hXbot.1, hXbot.2.1, hXbot.2.2]
      rw [mkLower3_mul, hp₂₁, mkLower3_inj]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · rw [lowerRight2RingHom_def, mkLower2_inj] at hYbot
      conv_lhs => rw [eq_mkLower3 Y, hYbot.1, hYbot.2.1, hYbot.2.2]
      rw [mkLower3_mul, hr₂₁, mkLower3_inj]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
/-- **Characterization of canonical projective-line points as affine lines.** -/
theorem mem_orderThreeAffineLineSet_canonical_iff
    {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F} {s : (Unit ⊕ F) × ((F × F) ⊕ F)}
    (hs : (mkLower2 x₂₂ x₃₂ x₃₃, mkLower2 y₂₂ y₃₂ y₃₃) = orderThreeCanonicalLowerRightPair s)
    {X Y : OrderThreeRing F} (hXY : IsOrderThreeCanonicalUnimodularPair X Y) :
    cyclicSubmodule X Y ∈ orderThreeAffineLineSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ ↔
      (X.1 1 1 = x₂₂ ∧ X.1 2 1 = x₃₂ ∧ X.1 2 2 = x₃₃ ∧
        Y.1 1 1 = y₂₂ ∧ Y.1 2 1 = y₃₂ ∧ Y.1 2 2 = y₃₃) ∧
      (Y.1 0 0 = 1 ∧ Y.1 1 0 = 0 ∧ Y.1 2 0 = 0 → X.1 1 0 = p₂₁ - r₂₁ * X.1 0 0) ∧
      (X.1 0 0 = 1 ∧ X.1 1 0 = 0 ∧ X.1 2 0 = 0 → Y.1 1 0 = r₂₁ - p₂₁ * Y.1 0 0) := by
  rcases Prod.ext_iff.mp hs with ⟨hsX, hsY⟩; dsimp only at hsX hsY
  have hcan_pr (p₃₁ r₃₁ : F) : IsOrderThreeCanonicalAffinePair
      (mkLower3 0 p₂₁ x₂₂ p₃₁ x₃₂ x₃₃) (mkLower3 0 r₂₁ y₂₂ r₃₁ y₃₂ y₃₃) := by
    simpa [← hsX, ← hsY] using isCanonicalAffinePair_of_canonicalLowerRight s p₂₁ p₃₁ r₂₁ r₃₁
  rw [mem_orderThreeAffineLineSet_iff]; constructor
  · rintro ⟨_, _, ⟨p₃₁, r₃₁, rfl⟩, hle⟩
    obtain ⟨hb, hY, hX⟩ := (orderThreeCanonicalAffine_le_iff (hcan_pr p₃₁ r₃₁) hXY).mp hle
    exact ⟨hb, fun h ↦ (hY h).1, fun h ↦ (hX h).1⟩
  · rintro ⟨hb, hYcol, hXcol⟩
    have hXY_props : IsUnimodularPair X Y ∧
        ((X.1 0 0 = 1 ∧ X.1 1 0 = 0 ∧ X.1 2 0 = 0) ∨
          (Y.1 0 0 = 1 ∧ Y.1 1 0 = 0 ∧ Y.1 2 0 = 0)) := by
      rcases isOrderThreeCanonicalUnimodularPair_iff.mp hXY with
          ⟨_, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl⟩ |
          ⟨_, _, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ |
          ⟨_, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, rfl, rfl⟩ |
          ⟨_, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl⟩ <;>
        exact ⟨by rw [isUnimodularPair_iff]; intro i; fin_cases i <;> simp [← mkLower3_one],
          by simp [← mkLower3_one]⟩
    refine ⟨hXY_props.1.isFreeCyclicSubmodule, ?_⟩
    rcases hXY_props.2 with hX | hY
    · refine ⟨_, ⟨0, Y.1 2 0, rfl⟩, (orderThreeCanonicalAffine_le_iff (hcan_pr 0 (Y.1 2 0)) hXY).mpr
        ⟨hb, fun hY ↦ ⟨hYcol hY, by simp [hX.2.2, hY.2.2]⟩, fun _ ↦ ⟨hXcol hX, by simp⟩⟩⟩
    · refine ⟨_, ⟨X.1 2 0, 0, rfl⟩, (orderThreeCanonicalAffine_le_iff (hcan_pr (X.1 2 0) 0) hXY).mpr
        ⟨hb, fun _ ↦ ⟨hYcol hY, by simp⟩, fun hX ↦ ⟨hXcol hX, by simp [hY.2.2, hX.2.2]⟩⟩⟩
/-- Construct an `OrderThreeAffineLine` from a unimodular pair with matching lower-right blocks. -/
@[expose] def OrderThreeAffineLine.ofUnimodularOn {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F}
    {X Y : OrderThreeRing F} (hXY : IsUnimodularPair X Y)
    (hXbot : lowerRight2RingHom F X = mkLower2 x₂₂ x₃₂ x₃₃)
    (hYbot : lowerRight2RingHom F Y = mkLower2 y₂₂ y₃₂ y₃₃)
    (hcol : ∃ a : F, p₂₁ = a * X.1 0 0 + X.1 1 0 ∧ r₂₁ = a * Y.1 0 0 + Y.1 1 0) :
    OrderThreeAffineLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ :=
  ⟨cyclicSubmodule X Y,
    (mem_orderThreeAffineLineSet_of_lowerRight2_eq_iff hXY hXbot hYbot).mpr hcol⟩
/-- Construct an `OrderThreeAffineLine` in the plane determined by `(X, Y)`. -/
@[expose] def OrderThreeAffineLine.ofUnimodular {X Y : OrderThreeRing F}
    (hXY : IsUnimodularPair X Y) :
    OrderThreeAffineLine (X.1 1 0) (X.1 1 1) (X.1 2 1) (X.1 2 2)
      (Y.1 1 0) (Y.1 1 1) (Y.1 2 1) (Y.1 2 2) :=
  OrderThreeAffineLine.ofUnimodularOn hXY rfl rfl ⟨0, by simp, by simp⟩
/-- Underlying submodule of `OrderThreeAffineLine.ofUnimodularOn`. -/
@[simp, grind =] theorem OrderThreeAffineLine.coe_ofUnimodularOn
    {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F} {X Y : OrderThreeRing F} (hXY : IsUnimodularPair X Y)
    (hXbot : lowerRight2RingHom F X = mkLower2 x₂₂ x₃₂ x₃₃)
    (hYbot : lowerRight2RingHom F Y = mkLower2 y₂₂ y₃₂ y₃₃)
    (hcol : ∃ a : F, p₂₁ = a * X.1 0 0 + X.1 1 0 ∧ r₂₁ = a * Y.1 0 0 + Y.1 1 0) :
    (OrderThreeAffineLine.ofUnimodularOn hXY hXbot hYbot hcol).1 = cyclicSubmodule X Y := rfl
/-- Underlying submodule of `OrderThreeAffineLine.ofUnimodular`. -/
@[simp, grind =] theorem OrderThreeAffineLine.coe_ofUnimodular {X Y : OrderThreeRing F}
    (hXY : IsUnimodularPair X Y) :
    (OrderThreeAffineLine.ofUnimodular hXY).1 = cyclicSubmodule X Y := rfl
end FiniteFieldLines
end NormalizationAndLines
/-! ### 3. Explicit slope–intercept coordinatization and affine plane structure -/
section SlopeInterceptAndTheoremSeven
section PointBijection
variable {F : Type*} [Field F]
/-- **Coordinate bijection for `OrderThreeAffinePoint`.** Under lower-right unimodularity `hbot`,
`(u, v) ↦ T_3(F)(mkLower3 0 p₂₁ x₂₂ u x₃₂ x₃₃, mkLower3 0 r₂₁ y₂₂ v y₃₂ y₃₃)` is a bijection. -/
noncomputable def orderThreeAffinePointEquiv (p₂₁ r₂₁ : F) {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) :
    F × F ≃ OrderThreeAffinePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ :=
  Equiv.ofBijective
    (fun uv ↦ ⟨cyclicSubmodule (mkLower3 0 p₂₁ x₂₂ uv.1 x₃₂ x₃₃)
        (mkLower3 0 r₂₁ y₂₂ uv.2 y₃₂ y₃₃), uv.1, uv.2, rfl⟩)
    ⟨fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h ↦ by
      have heq := congrArg Subtype.val h; dsimp only at heq
      obtain ⟨A, hAX, hAY⟩ := cyclicSubmodule_le_iff.mp heq.le
      obtain ⟨-, ha10, ha11⟩ := lowerRight2_eq_one_entries hbot
        (lowerRight2RingHom_mkLower3 0 p₂₁ x₂₂ u₂ x₃₂ x₃₃)
        (lowerRight2RingHom_mkLower3 0 r₂₁ y₂₂ v₂ y₃₂ y₃₃)
        (by rw [hAX, lowerRight2RingHom_mkLower3]) (by rw [hAY, lowerRight2RingHom_mkLower3])
      have hu : u₂ = u₁ := by
        have hp := congrFun (congrFun (congrArg Subtype.val hAX) 2) 0
        (conv_lhs at hp => rw [eq_mkLower3 A, ha10, ha11]); simpa using hp
      have hv : v₂ = v₁ := by
        have hr := congrFun (congrFun (congrArg Subtype.val hAY) 2) 0
        (conv_lhs at hr => rw [eq_mkLower3 A, ha10, ha11]); simpa using hr
      exact Prod.ext hu.symm hv.symm,
     fun ⟨_, p₃₁, r₃₁, hM⟩ ↦ ⟨(p₃₁, r₃₁), Subtype.ext hM.symm⟩⟩
/-- Underlying submodule of `orderThreeAffinePointEquiv p₂₁ r₂₁ hbot uv`. -/
@[simp, grind =] theorem coe_orderThreeAffinePointEquiv_apply (p₂₁ r₂₁ : F)
    {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) (uv : F × F) :
    (orderThreeAffinePointEquiv p₂₁ r₂₁ hbot uv).1 =
      cyclicSubmodule (mkLower3 0 p₂₁ x₂₂ uv.1 x₃₂ x₃₃) (mkLower3 0 r₂₁ y₂₂ uv.2 y₃₂ y₃₃) := by
  rfl
private lemma point_le_sloped_iff {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) (u v m b : F) :
    cyclicSubmodule (mkLower3 0 p₂₁ x₂₂ u x₃₂ x₃₃) (mkLower3 0 r₂₁ y₂₂ v y₃₂ y₃₃) ≤
        cyclicSubmodule (mkLower3 1 0 x₂₂ 0 x₃₂ x₃₃)
          (mkLower3 m (r₂₁ - p₂₁ * m) y₂₂ b y₃₂ y₃₃) ↔ v = u * m + b := by
  rw [cyclicSubmodule_le_iff]; constructor
  · rintro ⟨A, hAX, hAY⟩
    obtain ⟨-, ha10, ha11⟩ := lowerRight2_eq_one_entries hbot
      (lowerRight2RingHom_mkLower3 1 0 x₂₂ 0 x₃₂ x₃₃)
      (lowerRight2RingHom_mkLower3 m (r₂₁ - p₂₁ * m) y₂₂ b y₃₂ y₃₃)
      (by rw [hAX, lowerRight2RingHom_mkLower3]) (by rw [hAY, lowerRight2RingHom_mkLower3])
    have hu : A.1 2 0 = u := by
      have h := congrFun (congrFun (congrArg Subtype.val hAX) 2) 0
      (conv_lhs at h => rw [eq_mkLower3 A, ha10, ha11]); simpa using h
    have hv := congrFun (congrFun (congrArg Subtype.val hAY) 2) 0
    (conv_lhs at hv => rw [eq_mkLower3 A, hu, ha10, ha11]); simpa using hv.symm
  · rintro rfl; refine ⟨mkLower3 0 p₂₁ 1 u 0 1, ?_, ?_⟩
    · rw [mkLower3_mul, mkLower3_inj]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · rw [mkLower3_mul, mkLower3_inj]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
private lemma point_le_vertical_iff {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) (u v c : F) :
    cyclicSubmodule (mkLower3 0 p₂₁ x₂₂ u x₃₂ x₃₃) (mkLower3 0 r₂₁ y₂₂ v y₃₂ y₃₃) ≤
        cyclicSubmodule (mkLower3 0 p₂₁ x₂₂ c x₃₂ x₃₃) (mkLower3 1 0 y₂₂ 0 y₃₂ y₃₃) ↔ u = c := by
  rw [cyclicSubmodule_le_iff]; constructor
  · rintro ⟨A, hAX, hAY⟩
    obtain ⟨-, ha10, ha11⟩ := lowerRight2_eq_one_entries hbot
      (lowerRight2RingHom_mkLower3 0 p₂₁ x₂₂ c x₃₂ x₃₃)
      (lowerRight2RingHom_mkLower3 1 0 y₂₂ 0 y₃₂ y₃₃)
      (by rw [hAX, lowerRight2RingHom_mkLower3]) (by rw [hAY, lowerRight2RingHom_mkLower3])
    have hu := congrFun (congrFun (congrArg Subtype.val hAX) 2) 0
    (conv_lhs at hu => rw [eq_mkLower3 A, ha10, ha11]); simpa using hu.symm
  · rintro rfl; refine ⟨mkLower3 0 r₂₁ 1 v 0 1, ?_, ?_⟩
    · rw [mkLower3_mul, mkLower3_inj]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · rw [mkLower3_mul, mkLower3_inj]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
private lemma unimod_sloped {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) (m b : F) :
    IsUnimodularPair (mkLower3 1 0 x₂₂ 0 x₃₂ x₃₃)
      (mkLower3 m (r₂₁ - p₂₁ * m) y₂₂ b y₃₂ y₃₃) := by
  obtain ⟨h0, h1⟩ := isUnimodularPair_mkLower2_iff.mp hbot
  rw [isUnimodularPair_iff]; intro i; fin_cases i
  exacts [Or.inl one_ne_zero, h0, h1]
private lemma unimod_vertical {p₂₁ x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) (c : F) :
    IsUnimodularPair (mkLower3 0 p₂₁ x₂₂ c x₃₂ x₃₃) (mkLower3 1 0 y₂₂ 0 y₃₂ y₃₃) := by
  obtain ⟨h0, h1⟩ := isUnimodularPair_mkLower2_iff.mp hbot
  rw [isUnimodularPair_iff]; intro i; fin_cases i
  exacts [Or.inr one_ne_zero, h0, h1]
private noncomputable def col0NormUnit {Q : OrderThreeRing F} (hq : Q.1 0 0 ≠ 0) :
    (OrderThreeRing F)ˣ :=
  (isUnit_mkLower3_iff.mpr ⟨(inv_ne_zero hq).isUnit, isUnit_one, isUnit_one⟩ :
    IsUnit (mkLower3 (Q.1 0 0)⁻¹ (-Q.1 1 0 * (Q.1 0 0)⁻¹) 1 (-Q.1 2 0 * (Q.1 0 0)⁻¹) 0 1)).unit
private lemma col0NormUnit_mul {Q : OrderThreeRing F} (hq : Q.1 0 0 ≠ 0) (S : OrderThreeRing F) :
    (col0NormUnit hq).1 * S =
      mkLower3 ((Q.1 0 0)⁻¹ * S.1 0 0) (-Q.1 1 0 * (Q.1 0 0)⁻¹ * S.1 0 0 + S.1 1 0) (S.1 1 1)
        (-Q.1 2 0 * (Q.1 0 0)⁻¹ * S.1 0 0 + S.1 2 0) (S.1 2 1) (S.1 2 2) := by
  change mkLower3 _ _ _ _ _ _ * S = _; conv_lhs => rw [eq_mkLower3 S]
  rw [mkLower3_mul, mkLower3_inj]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
private lemma col0NormUnit_self {Q : OrderThreeRing F} {b₀ b₁ b₂ : F} (hq : Q.1 0 0 ≠ 0)
    (hbotQ : lowerRight2RingHom F Q = mkLower2 b₀ b₁ b₂) :
    (col0NormUnit hq).1 * Q = mkLower3 1 0 b₀ 0 b₁ b₂ := by
  rw [lowerRight2RingHom_def, mkLower2_inj] at hbotQ; rw [col0NormUnit_mul, mkLower3_inj]
  have hi : (Q.1 0 0)⁻¹ * Q.1 0 0 = 1 := inv_mul_cancel₀ hq
  exact ⟨hi, by linear_combination -Q.1 1 0 * hi, hbotQ.1,
    by linear_combination -Q.1 2 0 * hi, hbotQ.2.1, hbotQ.2.2⟩
end PointBijection
section LineBijectionAndPlanes
variable {F : Type*} [Field F] [Finite F]
/-- **Slope–intercept bijection for `OrderThreeAffineLine`.** Over a finite field `F`, `(F × F) ⊕ F`
parameterizes all sloped (`Sum.inl (m, b)`) and vertical (`Sum.inr c`) affine lines. -/
noncomputable def orderThreeAffineLineEquiv (p₂₁ r₂₁ : F) {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) :
    (F × F) ⊕ F ≃ OrderThreeAffineLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ :=
  Equiv.ofBijective
    (Sum.elim
      (fun mb ↦ OrderThreeAffineLine.ofUnimodularOn (p₂₁ := p₂₁) (r₂₁ := r₂₁)
        (unimod_sloped (p₂₁ := p₂₁) (r₂₁ := r₂₁) hbot mb.1 mb.2)
        (lowerRight2RingHom_mkLower3 _ _ _ _ _ _) (lowerRight2RingHom_mkLower3 _ _ _ _ _ _)
        ⟨p₂₁, by simp, by simp⟩)
      (fun c ↦ OrderThreeAffineLine.ofUnimodularOn (p₂₁ := p₂₁) (r₂₁ := r₂₁)
        (unimod_vertical (p₂₁ := p₂₁) hbot c)
        (lowerRight2RingHom_mkLower3 _ _ _ _ _ _) (lowerRight2RingHom_mkLower3 _ _ _ _ _ _)
        ⟨r₂₁, by simp, by simp⟩))
    ⟨by
      rintro (⟨m₁, b₁⟩ | c₁) (⟨m₂, b₂⟩ | c₂) h
      · have heq : ∀ u v : F, v = u * m₁ + b₁ ↔ v = u * m₂ + b₂ := fun u v ↦ by
          rw [← point_le_sloped_iff (p₂₁ := p₂₁) (r₂₁ := r₂₁) hbot u v m₁ b₁,
            ← point_le_sloped_iff (p₂₁ := p₂₁) (r₂₁ := r₂₁) hbot u v m₂ b₂]
          exact Eq.to_iff (congrArg (fun L ↦ _ ≤ L.1) h)
        have hb : b₁ = b₂ := by simpa using (heq 0 b₁).mp (by ring)
        have hm : m₁ = m₂ := by
          have h1 := (heq 1 (m₁ + b₁)).mp (by ring); linear_combination h1 - hb
        exact congrArg Sum.inl (Prod.ext hm hb)
      · exfalso
        have hiff : (c₂ * m₁ + b₁ + 1 = c₂ * m₁ + b₁) ↔ (c₂ = c₂) := by
          rw [← point_le_sloped_iff (p₂₁ := p₂₁) (r₂₁ := r₂₁) hbot c₂ (c₂ * m₁ + b₁ + 1) m₁ b₁,
            ← point_le_vertical_iff (p₂₁ := p₂₁) (r₂₁ := r₂₁) hbot c₂ (c₂ * m₁ + b₁ + 1) c₂]
          exact Eq.to_iff (congrArg (fun L ↦ _ ≤ L.1) h)
        exact one_ne_zero (α := F) (by linear_combination hiff.mpr rfl)
      · exfalso
        have hiff : (c₁ = c₁) ↔ (c₁ * m₂ + b₂ + 1 = c₁ * m₂ + b₂) := by
          rw [← point_le_vertical_iff (p₂₁ := p₂₁) (r₂₁ := r₂₁) hbot c₁ (c₁ * m₂ + b₂ + 1) c₁,
            ← point_le_sloped_iff (p₂₁ := p₂₁) (r₂₁ := r₂₁) hbot c₁ (c₁ * m₂ + b₂ + 1) m₂ b₂]
          exact Eq.to_iff (congrArg (fun L ↦ _ ≤ L.1) h)
        exact one_ne_zero (α := F) (by linear_combination hiff.mp rfl)
      · have hiff : (c₁ = c₁) ↔ (c₁ = c₂) := by
          rw [← point_le_vertical_iff (p₂₁ := p₂₁) (r₂₁ := r₂₁) hbot c₁ (0 : F) c₁,
            ← point_le_vertical_iff (p₂₁ := p₂₁) (r₂₁ := r₂₁) hbot c₁ (0 : F) c₂]
          exact Eq.to_iff (congrArg (fun L ↦ _ ≤ L.1) h)
        exact congrArg Sum.inr (hiff.mp rfl),
     fun ⟨L, hL⟩ ↦ by
      obtain ⟨Q, hLQ⟩ := exists_projLinePoint_of_mem_orderThreeAffineLineSet hbot hL
      obtain ⟨W, Z, hWZ, rfl⟩ := Q.exists_rep
      rw [LowerTriangularProjectiveLine.coe_mkPoint] at hLQ; subst hLQ
      have hL_mem := hL
      obtain ⟨_, M, ⟨u₀, v₀, rfl⟩, hle⟩ := hL
      obtain ⟨A, hAW, hAZ⟩ := cyclicSubmodule_le_iff.mp hle
      have hA2_W : lowerRight2RingHom F A * lowerRight2RingHom F W = mkLower2 x₂₂ x₃₂ x₃₃ := by
        simpa [map_mul] using congrArg (lowerRight2RingHom F) hAW
      have hA2_Z : lowerRight2RingHom F A * lowerRight2RingHom F Z = mkLower2 y₂₂ y₃₂ y₃₃ := by
        simpa [map_mul] using congrArg (lowerRight2RingHom F) hAZ
      have huA : IsUnit (lowerRight2RingHom F A) := by
        obtain ⟨hx0, hx1⟩ := isUnimodularPair_mkLower2_iff.mp hbot
        have hw := hA2_W; have hz := hA2_Z
        conv_lhs at hw =>
          rw [eq_mkLower2 (lowerRight2RingHom F A), eq_mkLower2 (lowerRight2RingHom F W)]
        conv_lhs at hz =>
          rw [eq_mkLower2 (lowerRight2RingHom F A), eq_mkLower2 (lowerRight2RingHom F Z)]
        rw [mkLower2_mul, mkLower2_inj] at hw hz
        have ha0 : (lowerRight2RingHom F A).1 0 0 ≠ 0 := fun h0 ↦
          hx0.elim (fun h ↦ h (by rw [← hw.1, h0, zero_mul]))
            (fun h ↦ h (by rw [← hz.1, h0, zero_mul]))
        have ha1 : (lowerRight2RingHom F A).1 1 1 ≠ 0 := fun h1 ↦
          hx1.elim (fun h ↦ h (by rw [← hw.2.2, h1, zero_mul]))
            (fun h ↦ h (by rw [← hz.2.2, h1, zero_mul]))
        rw [eq_mkLower2 (lowerRight2RingHom F A), isUnit_mkLower2_iff]
        exact ⟨ha0.isUnit, ha1.isUnit⟩
      let v : (TernionRing F)ˣ := huA.unit
      let W₁ := (embedLowerRight2Unit v).1 * W; let Z₁ := (embedLowerRight2Unit v).1 * Z
      have hcyc₁ : cyclicSubmodule W₁ Z₁ = cyclicSubmodule W Z :=
        cyclicSubmodule_unit_mul (embedLowerRight2Unit v) W Z
      have hWZ₁ : IsUnimodularPair W₁ Z₁ :=
        (IsUnimodularPair.unit_mul_iff (embedLowerRight2Unit v)).mpr hWZ
      have hW₁b : lowerRight2RingHom F W₁ = mkLower2 x₂₂ x₃₂ x₃₃ := by
        rw [show lowerRight2RingHom F W₁ = v.1 * lowerRight2RingHom F W by
          simp [W₁, coe_embedLowerRight2Unit]]
        exact huA.unit_spec.symm ▸ hA2_W
      have hZ₁b : lowerRight2RingHom F Z₁ = mkLower2 y₂₂ y₃₂ y₃₃ := by
        rw [show lowerRight2RingHom F Z₁ = v.1 * lowerRight2RingHom F Z by
          simp [Z₁, coe_embedLowerRight2Unit]]
        exact huA.unit_spec.symm ▸ hA2_Z
      have hL₁ : cyclicSubmodule W₁ Z₁ ∈
          orderThreeAffineLineSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ := hcyc₁.symm ▸ hL_mem
      obtain ⟨a, hp₂₁, hr₂₁⟩ := (mem_orderThreeAffineLineSet_of_lowerRight2_eq_iff
        (p₂₁ := p₂₁) (r₂₁ := r₂₁) hWZ₁ hW₁b hZ₁b).mp hL₁
      by_cases hw : W₁.1 0 0 ≠ 0
      · let m := (W₁.1 0 0)⁻¹ * Z₁.1 0 0
        let b := -W₁.1 2 0 * (W₁.1 0 0)⁻¹ * Z₁.1 0 0 + Z₁.1 2 0
        refine ⟨Sum.inl (m, b), Subtype.ext ?_⟩
        dsimp only [Sum.elim_inl, OrderThreeAffineLine.coe_ofUnimodularOn]
        rw [← hcyc₁, ← cyclicSubmodule_unit_mul (col0NormUnit hw) W₁ Z₁]; congr 1
        · exact (col0NormUnit_self hw hW₁b).symm
        · have hm : W₁.1 0 0 * m = Z₁.1 0 0 := mul_inv_cancel_left₀ hw (Z₁.1 0 0)
          have hZ₁b' := hZ₁b; rw [lowerRight2RingHom_def, mkLower2_inj] at hZ₁b'
          symm; rw [col0NormUnit_mul, mkLower3_inj]
          exact ⟨rfl, by linear_combination m * hp₂₁ - hr₂₁ + a * hm,
            hZ₁b'.1, rfl, hZ₁b'.2.1, hZ₁b'.2.2⟩
      · have hw0 : W₁.1 0 0 = 0 := not_not.mp hw
        have hz : Z₁.1 0 0 ≠ 0 := (hWZ₁ 0).resolve_left hw
        refine ⟨Sum.inr (W₁.1 2 0), Subtype.ext ?_⟩
        dsimp only [Sum.elim_inr, OrderThreeAffineLine.coe_ofUnimodularOn]
        rw [← hcyc₁, ← cyclicSubmodule_unit_mul (col0NormUnit hz) W₁ Z₁]; congr 1
        · have hW₁b' := hW₁b; rw [lowerRight2RingHom_def, mkLower2_inj] at hW₁b'
          symm; rw [col0NormUnit_mul, hw0, mkLower3_inj]
          exact ⟨mul_zero _, by linear_combination -hp₂₁ - a * hw0,
            hW₁b'.1, by ring, hW₁b'.2.1, hW₁b'.2.2⟩
        · exact (col0NormUnit_self hz hZ₁b).symm⟩
/-- Underlying submodule of a sloped line `orderThreeAffineLineEquiv p₂₁ r₂₁ hbot (Sum.inl _)`. -/
@[simp, grind =] theorem coe_orderThreeAffineLineEquiv_inl (p₂₁ r₂₁ : F)
    {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) (m b : F) :
    (orderThreeAffineLineEquiv p₂₁ r₂₁ hbot (Sum.inl (m, b))).1 =
      cyclicSubmodule (mkLower3 1 0 x₂₂ 0 x₃₂ x₃₃)
        (mkLower3 m (r₂₁ - p₂₁ * m) y₂₂ b y₃₂ y₃₃) := by
  rfl
/-- Underlying submodule of a vertical line `orderThreeAffineLineEquiv p₂₁ r₂₁ hbot (Sum.inr c)`. -/
@[simp, grind =] theorem coe_orderThreeAffineLineEquiv_inr (p₂₁ r₂₁ : F)
    {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) (c : F) :
    (orderThreeAffineLineEquiv p₂₁ r₂₁ hbot (Sum.inr c)).1 =
      cyclicSubmodule (mkLower3 0 p₂₁ x₂₂ c x₃₂ x₃₃) (mkLower3 1 0 y₂₂ 0 y₃₂ y₃₃) := by
  rfl
/-- Slope–intercept incidence for `orderThreeAffinePointEquiv` and sloped lines. -/
theorem orderThreeAffinePointEquiv_mem_inl (p₂₁ r₂₁ : F) {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) (u v m b : F) :
    orderThreeAffinePointEquiv p₂₁ r₂₁ hbot (u, v) ∈
      orderThreeAffineLineEquiv p₂₁ r₂₁ hbot (Sum.inl (m, b)) ↔ v = u * m + b := by
  rw [mem_orderThreeAffineLine_iff, coe_orderThreeAffinePointEquiv_apply,
    coe_orderThreeAffineLineEquiv_inl]; exact point_le_sloped_iff hbot u v m b
/-- Vertical-line incidence for `orderThreeAffinePointEquiv` and vertical lines. -/
theorem orderThreeAffinePointEquiv_mem_inr (p₂₁ r₂₁ : F) {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) (u v c : F) :
    orderThreeAffinePointEquiv p₂₁ r₂₁ hbot (u, v) ∈
      orderThreeAffineLineEquiv p₂₁ r₂₁ hbot (Sum.inr c) ↔ u = c := by
  rw [mem_orderThreeAffineLine_iff, coe_orderThreeAffinePointEquiv_apply,
    coe_orderThreeAffineLineEquiv_inr]; exact point_le_vertical_iff hbot u v c
/-- **Coordinatization isomorphism for order-`3` affine planes.** -/
noncomputable def orderThreeAffinePlaneIso (p₂₁ r₂₁ : F) {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) :
    Configuration.Iso (OrderThreeAffinePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
      (OrderThreeAffineLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
      (F × F) (Configuration.AffinePlaneLine F) :=
  isoCoordAffinePlaneOfSlopeIntercept (orderThreeAffinePointEquiv p₂₁ r₂₁ hbot)
    (orderThreeAffineLineEquiv p₂₁ r₂₁ hbot) (orderThreeAffinePointEquiv_mem_inl p₂₁ r₂₁ hbot)
    (orderThreeAffinePointEquiv_mem_inr p₂₁ r₂₁ hbot)
/-- **Affine plane structure on `(OrderThreeAffinePoint ..., OrderThreeAffineLine ...)`.** -/
theorem orderThreeAffinePlane (p₂₁ r₂₁ : F) {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) :
    Configuration.AffinePlane (OrderThreeAffinePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
      (OrderThreeAffineLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃) :=
  affinePlane_of_slopeIntercept (orderThreeAffinePointEquiv p₂₁ r₂₁ hbot)
    (orderThreeAffineLineEquiv p₂₁ r₂₁ hbot) (orderThreeAffinePointEquiv_mem_inl p₂₁ r₂₁ hbot)
    (orderThreeAffinePointEquiv_mem_inr p₂₁ r₂₁ hbot)
/-- **Affine order `q` of `(OrderThreeAffinePoint ..., OrderThreeAffineLine ...)`.** -/
theorem orderThreeAffinePlane_order (p₂₁ r₂₁ : F) {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) :
    (let _ := orderThreeAffinePlane p₂₁ r₂₁ hbot
     Configuration.AffinePlane.order
       (OrderThreeAffinePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
       (OrderThreeAffineLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)) = Nat.card F := by
  let _ := orderThreeAffinePlane p₂₁ r₂₁ hbot
  exact affineOrder_of_slopeIntercept (orderThreeAffinePointEquiv p₂₁ r₂₁ hbot)
    (orderThreeAffineLineEquiv p₂₁ r₂₁ hbot) (orderThreeAffinePointEquiv_mem_inl p₂₁ r₂₁ hbot)
    (orderThreeAffinePointEquiv_mem_inr p₂₁ r₂₁ hbot)
/-- Every valid `OrderThreeAffinePoint` carrier has `Nat.card F ^ 2` points. -/
theorem card_orderThreeAffinePoint (p₂₁ r₂₁ : F) {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) :
    Nat.card (OrderThreeAffinePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃) = Nat.card F ^ 2 := by
  rw [Nat.card_congr (orderThreeAffinePlaneIso p₂₁ r₂₁ hbot).pointEquiv, Nat.card_prod, sq]
/-- Every valid `OrderThreeAffineLine` carrier has `Nat.card F * (Nat.card F + 1)` lines. -/
theorem card_orderThreeAffineLine (p₂₁ r₂₁ : F) {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) :
    Nat.card (OrderThreeAffineLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃) =
      Nat.card F * (Nat.card F + 1) := by
  rw [Nat.card_congr (orderThreeAffineLineEquiv p₂₁ r₂₁ hbot).symm, Nat.card_sum, Nat.card_prod]
  ring
/-- Coordinate bijection for `OrderThreeAffinePoint` from the outlier-avoiding subset hypothesis. -/
noncomputable def orderThreeAffinePointEquivOfSubset {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F}
    (hsub : orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ ⊆
      {M | IsOrderThreeOutlierAvoidingNonFree M}) :
    F × F ≃ OrderThreeAffinePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ :=
  orderThreeAffinePointEquiv p₂₁ r₂₁ (orderThreeAffinePointSet_subset_outlierAvoiding_iff.mp hsub)
/-- Slope–intercept bijection for `OrderThreeAffineLine` from the subset hypothesis. -/
noncomputable def orderThreeAffineLineEquivOfSubset {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F}
    (hsub : orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ ⊆
      {M | IsOrderThreeOutlierAvoidingNonFree M}) :
    (F × F) ⊕ F ≃ OrderThreeAffineLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ :=
  orderThreeAffineLineEquiv p₂₁ r₂₁ (orderThreeAffinePointSet_subset_outlierAvoiding_iff.mp hsub)
/-- Slope–intercept incidence for `orderThreeAffinePointEquivOfSubset` and sloped lines. -/
theorem orderThreeAffinePointEquivOfSubset_mem_inl {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F}
    (hsub : orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ ⊆
      {M | IsOrderThreeOutlierAvoidingNonFree M}) (u v m b : F) :
    orderThreeAffinePointEquivOfSubset hsub (u, v) ∈
      orderThreeAffineLineEquivOfSubset hsub (Sum.inl (m, b)) ↔ v = u * m + b :=
  orderThreeAffinePointEquiv_mem_inl p₂₁ r₂₁
    (orderThreeAffinePointSet_subset_outlierAvoiding_iff.mp hsub) u v m b
/-- Vertical-line incidence for `orderThreeAffinePointEquivOfSubset` and vertical lines. -/
theorem orderThreeAffinePointEquivOfSubset_mem_inr {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F}
    (hsub : orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ ⊆
      {M | IsOrderThreeOutlierAvoidingNonFree M}) (u v c : F) :
    orderThreeAffinePointEquivOfSubset hsub (u, v) ∈
      orderThreeAffineLineEquivOfSubset hsub (Sum.inr c) ↔ u = c :=
  orderThreeAffinePointEquiv_mem_inr p₂₁ r₂₁
    (orderThreeAffinePointSet_subset_outlierAvoiding_iff.mp hsub) u v c
/-- Coordinatization isomorphism from the outlier-avoiding subset hypothesis. -/
noncomputable def orderThreeAffinePlaneIsoOfSubset {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F}
    (hsub : orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ ⊆
      {M | IsOrderThreeOutlierAvoidingNonFree M}) :
    Configuration.Iso (OrderThreeAffinePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
      (OrderThreeAffineLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
      (F × F) (Configuration.AffinePlaneLine F) :=
  orderThreeAffinePlaneIso p₂₁ r₂₁ (orderThreeAffinePointSet_subset_outlierAvoiding_iff.mp hsub)
/-- Affine plane structure from the outlier-avoiding subset hypothesis. -/
theorem orderThreeAffinePlane_of_subset {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F}
    (hsub : orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ ⊆
      {M | IsOrderThreeOutlierAvoidingNonFree M}) :
    Configuration.AffinePlane (OrderThreeAffinePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
      (OrderThreeAffineLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃) :=
  orderThreeAffinePlane p₂₁ r₂₁ (orderThreeAffinePointSet_subset_outlierAvoiding_iff.mp hsub)
/-- Affine order `q` from the outlier-avoiding subset hypothesis. -/
theorem orderThreeAffinePlane_order_of_subset {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F}
    (hsub : orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ ⊆
      {M | IsOrderThreeOutlierAvoidingNonFree M}) :
    (let _ := orderThreeAffinePlane_of_subset hsub
     Configuration.AffinePlane.order
       (OrderThreeAffinePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
       (OrderThreeAffineLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)) = Nat.card F :=
  orderThreeAffinePlane_order p₂₁ r₂₁ (orderThreeAffinePointSet_subset_outlierAvoiding_iff.mp hsub)
end LineBijectionAndPlanes
end SlopeInterceptAndTheoremSeven
end Papers.arxiv_1903_04287
