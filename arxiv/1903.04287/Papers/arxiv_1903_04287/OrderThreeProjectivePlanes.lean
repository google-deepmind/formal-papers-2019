module

public import Papers.arxiv_1903_04287.OrderThreeAffineBase
public import Papers.arxiv_1903_04287.OrderThreeOutlierFree

import Mathlib.Tactic.LinearCombination

/-!
# Projective Planes of Order `q` Linked with `ℙ(T_3(q))`

This module formalizes Theorem 8 (lines 1172–1215) of Edyta Bartnicka and Metod Saniga,
*Affine and Projective Planes Linked with Projective Lines over Certain Rings of Lower Triangular
Matrices* (`arXiv:1903.04287v2`), extending every order-`3` affine plane associated with `ℙ(T_3(q))`
to a combinatorial projective plane of order `q` under standard Lean axioms by adjoining the
`q + 1` points at infinity `orderThreeInfinityPoint x₁₁ y₁₁` and the outlier free cyclic line at
infinity `orderThreeInfinityLine x₂₂ y₂₂`.

## Main declarations
* **Points and line at infinity**: `orderThreeInfinityPoint`, `orderThreeInfinityPoint_def`,
  `orderThreeInfinityLine`, `orderThreeInfinityLine_def`, `orderThreeInfinityPointSet`,
  `orderThreeInfinityPointSet_def`, `mem_orderThreeInfinityPointSet_iff`.
* **Incidence & outlier properties**: `orderThreeInfinityPoint_le_cyclicSubmodule`,
  `orderThreeInfinityPoint_eq_iff`, `card_orderThreeInfinityPoint`,
  `orderThreeInfinityPoint_le_unimodular_iff`, `orderThreeInfinityPointEquiv`,
  `card_orderThreeInfinityPointSet`, `parallel_ofUnimodularOn_iff_orderThreeInfinityPoint_eq`,
  `orderThreeInfinityLine_mem_orderThreeOutlierFirstSet`,
  `orderThreeInfinityLine_mem_orderThreeOutlierParamSet`,
  `orderThreeInfinityLine_isFree_and_outlier`, `not_le_outlier_of_mem_orderThreeAffinePointSet`,
  `orderThreeInfinityPoint_le_orderThreeInfinityLine`,
  `not_le_orderThreeInfinityLine_of_mem_orderThreeAffinePointSet`,
  `orderThreeInfinityLine_notMem_orderThreeAffineLineSet`,
  `disjoint_orderThreeAffinePointSet_orderThreeInfinityPointSet`,
  `orderThreeInfinityPointSet_eq_of_affineLineSet`.
* **Projective carriers and projective completion**: `OrderThreeProjectivePoint`,
  `OrderThreeClosureLine`, `OrderThreeProjectiveLine`, `instMembershipOrderThreeClosure`,
  `mem_orderThreeClosureLine_iff`, `instMembershipOrderThreeProjective`,
  `orderThreeProjectivePlaneIso`, `orderThreeProjectivePlane`, `orderThreeProjectivePlane_order`,
  `card_orderThreeProjectivePoint`, `card_orderThreeProjectiveLine`,
  `orderThreeProjectivePlaneIsoOfSubset`, `orderThreeProjectivePlaneOfSubset`,
  `orderThreeProjectivePlane_order_of_subset`, `card_orderThreeProjectivePoint_of_subset`,
  `card_orderThreeProjectiveLine_of_subset`.
* **Witnesses (`ZMod 2`, `ZMod 3`)**: `card_orderThreeProjectivePoint_zmodTwo`,
  `card_orderThreeProjectiveLine_zmodTwo`, `orderThreeProjectivePlane_order_zmodTwo`,
  `card_orderThreeProjectivePoint_zmodThree`, `card_orderThreeProjectiveLine_zmodThree`,
  `orderThreeProjectivePlane_order_zmodThree`.

## Source correspondence
* `arXiv:1903.04287`: Theorem 8 (lines 1172–1215).

## Formalization Notes
None.
-/
public section
namespace Papers.arxiv_1903_04287
open Matrix
local notation "OrderThreeSub " F =>
  Submodule (OrderThreeRing F) (OrderThreeRing F × OrderThreeRing F)
/-! ### 1. Points and line at infinity, unimodular incidence, and parallelism -/
section InfinityPointsAndLine
/-- Cyclic submodule `T_3(R)(x₁₁ E₃₁, y₁₁ E₃₁)` for parallel class `(x₁₁, y₁₁)`. -/
@[expose] def orderThreeInfinityPoint {R : Type*} [Ring R] (x₁₁ y₁₁ : R) : OrderThreeSub R :=
  cyclicSubmodule (mkLower3 0 0 0 x₁₁ 0 0) (mkLower3 0 0 0 y₁₁ 0 0)
/-- Definitional unfolding of `orderThreeInfinityPoint`. -/
theorem orderThreeInfinityPoint_def {R : Type*} [Ring R] (x₁₁ y₁₁ : R) :
    orderThreeInfinityPoint x₁₁ y₁₁ =
      cyclicSubmodule (mkLower3 0 0 0 x₁₁ 0 0) (mkLower3 0 0 0 y₁₁ 0 0) := rfl
/-- Outlier free cyclic submodule representing the line at infinity for `(x₂₂, y₂₂)`. -/
@[expose] noncomputable def orderThreeInfinityLine {R : Type*} [Ring R] (x₂₂ y₂₂ : R) :
    OrderThreeSub R := by
  classical
  exact cyclicSubmodule (mkLower3 x₂₂ y₂₂ 0 0 (if y₂₂ = 0 then 1 else 0) 0)
    (mkLower3 y₂₂ (if y₂₂ = 0 then 1 else 0) 0 0 y₂₂ 0)
/-- Definitional unfolding of `orderThreeInfinityLine`. -/
theorem orderThreeInfinityLine_def {R : Type*} [Ring R] (x₂₂ y₂₂ : R) :
    orderThreeInfinityLine x₂₂ y₂₂ = let _ := Classical.decEq R
      cyclicSubmodule (mkLower3 x₂₂ y₂₂ 0 0 (if y₂₂ = 0 then 1 else 0) 0)
        (mkLower3 y₂₂ (if y₂₂ = 0 then 1 else 0) 0 0 y₂₂ 0) := rfl
/-- Set of all nondegenerate points at infinity `orderThreeInfinityPoint x₁₁ y₁₁`. -/
@[expose] def orderThreeInfinityPointSet (R : Type*) [Ring R] : Set (OrderThreeSub R) :=
  {M | ∃ x₁₁ y₁₁ : R, (x₁₁ ≠ 0 ∨ y₁₁ ≠ 0) ∧ M = orderThreeInfinityPoint x₁₁ y₁₁}
/-- Definitional unfolding of `orderThreeInfinityPointSet`. -/
theorem orderThreeInfinityPointSet_def (R : Type*) [Ring R] : orderThreeInfinityPointSet R =
    {M | ∃ x₁₁ y₁₁ : R, (x₁₁ ≠ 0 ∨ y₁₁ ≠ 0) ∧ M = orderThreeInfinityPoint x₁₁ y₁₁} := rfl
/-- Membership characterization for `orderThreeInfinityPointSet`. -/
@[simp, grind =] theorem mem_orderThreeInfinityPointSet_iff {R : Type*} [Ring R]
    {M : OrderThreeSub R} : M ∈ orderThreeInfinityPointSet R ↔
      ∃ x₁₁ y₁₁ : R, (x₁₁ ≠ 0 ∨ y₁₁ ≠ 0) ∧ M = orderThreeInfinityPoint x₁₁ y₁₁ := Iff.rfl
private lemma mkLower3_corner_mul {R : Type*} [Ring R] (c : R) (Q : OrderThreeRing R) :
    mkLower3 0 0 0 c 0 0 * Q = mkLower3 0 0 0 (c * Q.1 0 0) 0 0 := by
  conv_lhs => rw [eq_mkLower3 Q]
  simp
private lemma mul_mkLower3_corner {R : Type*} [Ring R] (A : OrderThreeRing R) (c : R) :
    A * mkLower3 0 0 0 c 0 0 = mkLower3 0 0 0 (A.1 2 2 * c) 0 0 := by
  conv_lhs => rw [eq_mkLower3 A]
  simp
/-- Over any ring `R`, `cyclicSubmodule X Y` contains `orderThreeInfinityPoint` of `(0, 0)`. -/
theorem orderThreeInfinityPoint_le_cyclicSubmodule {R : Type*} [Ring R] (X Y : OrderThreeRing R) :
    orderThreeInfinityPoint (X.1 0 0) (Y.1 0 0) ≤ cyclicSubmodule X Y := by
  rw [orderThreeInfinityPoint_def, cyclicSubmodule_le_iff]
  exact ⟨mkLower3 0 0 0 1 0 0, by simp [mkLower3_corner_mul], by simp [mkLower3_corner_mul]⟩
section InfinityField
variable {F : Type*} [Field F]
/-- Two nondegenerate points at infinity over `F` coincide iff unit-proportional. -/
theorem orderThreeInfinityPoint_eq_iff {x₁₁ y₁₁ w₁₁ z₁₁ : F} (hx : x₁₁ ≠ 0 ∨ y₁₁ ≠ 0) :
    orderThreeInfinityPoint x₁₁ y₁₁ = orderThreeInfinityPoint w₁₁ z₁₁ ↔
      ∃ u : Fˣ, w₁₁ = u * x₁₁ ∧ z₁₁ = u * y₁₁ := by
  rw [orderThreeInfinityPoint_def, orderThreeInfinityPoint_def]; constructor
  · intro heq; obtain ⟨A, hAX, hAY⟩ := cyclicSubmodule_le_iff.mp heq.symm.le
    obtain ⟨B, hBW, hBZ⟩ := cyclicSubmodule_le_iff.mp heq.le
    rw [mul_mkLower3_corner, mkLower3_inj] at hAX hAY hBW hBZ
    have ha : A.1 2 2 ≠ 0 := fun h0 ↦ by
      have hw : w₁₁ = 0 := by simpa [h0] using hAX.2.2.2.1.symm
      have hz : z₁₁ = 0 := by simpa [h0] using hAY.2.2.2.1.symm
      exact hx.elim (fun h ↦ h (by simpa [hw] using hBW.2.2.2.1.symm))
        (fun h ↦ h (by simpa [hz] using hBZ.2.2.2.1.symm))
    exact ⟨Units.mk0 (A.1 2 2) ha, hAX.2.2.2.1.symm, hAY.2.2.2.1.symm⟩
  · rintro ⟨u, rfl, rfl⟩; exact le_antisymm
      (cyclicSubmodule_le_iff.mpr ⟨mkLower3 0 0 0 0 0 u⁻¹.1,
        by simp [mul_mkLower3_corner], by simp [mul_mkLower3_corner]⟩)
      (cyclicSubmodule_le_iff.mpr ⟨mkLower3 0 0 0 0 0 u.1,
        by simp [mul_mkLower3_corner], by simp [mul_mkLower3_corner]⟩)
/-- Every nondegenerate `orderThreeInfinityPoint x₁₁ y₁₁` over `F` has size `Nat.card F`. -/
theorem card_orderThreeInfinityPoint {x₁₁ y₁₁ : F} (hx : x₁₁ ≠ 0 ∨ y₁₁ ≠ 0) :
    Nat.card (orderThreeInfinityPoint x₁₁ y₁₁) = Nat.card F := by
  let f : F → orderThreeInfinityPoint x₁₁ y₁₁ := fun t ↦
    ⟨(mkLower3 0 0 0 (t * x₁₁) 0 0, mkLower3 0 0 0 (t * y₁₁) 0 0), by
      rw [orderThreeInfinityPoint_def, mem_cyclicSubmodule_iff]
      exact ⟨mkLower3 0 0 0 0 0 t, by simp [mul_mkLower3_corner]⟩⟩
  refine (Nat.card_congr (Equiv.ofBijective f ⟨fun t₁ t₂ h ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩)).symm
  · have hp := Prod.ext_iff.mp (congrArg Subtype.val h); dsimp only [f] at hp
    rw [mkLower3_inj, mkLower3_inj] at hp
    exact sub_eq_zero.mp (hx.elim
      (fun hx0 ↦ (mul_eq_zero.mp (by linear_combination hp.1.2.2.2.1 :
        (t₁ - t₂) * x₁₁ = 0)).resolve_right hx0)
      (fun hy0 ↦ (mul_eq_zero.mp (by linear_combination hp.2.2.2.2.1 :
        (t₁ - t₂) * y₁₁ = 0)).resolve_right hy0))
  · rw [orderThreeInfinityPoint_def, mem_cyclicSubmodule_iff] at hp; obtain ⟨A, rfl⟩ := hp
    exact ⟨A.1 2 2, Subtype.ext (by simp [f, mul_mkLower3_corner])⟩
/-- Exact incidence between `orderThreeInfinityPoint x'₁₁ y'₁₁` and a unimodular submodule. -/
theorem orderThreeInfinityPoint_le_unimodular_iff {X Y : OrderThreeRing F}
    (hXY : IsUnimodularPair X Y) {x'₁₁ y'₁₁ : F} (hx' : x'₁₁ ≠ 0 ∨ y'₁₁ ≠ 0) :
    orderThreeInfinityPoint x'₁₁ y'₁₁ ≤ cyclicSubmodule X Y ↔
      ∃ u : Fˣ, x'₁₁ = u * X.1 0 0 ∧ y'₁₁ = u * Y.1 0 0 := by
  rw [orderThreeInfinityPoint_def, cyclicSubmodule_le_iff]; constructor
  · rintro ⟨A, hAX, hAY⟩
    conv_lhs at hAX => rw [eq_mkLower3 A, eq_mkLower3 X]
    conv_lhs at hAY => rw [eq_mkLower3 A, eq_mkLower3 Y]
    rw [mkLower3_mul, mkLower3_inj] at hAX hAY
    have ha33 : A.1 2 2 = 0 := (hXY 2).elim
      (fun h ↦ (mul_eq_zero.mp hAX.2.2.2.2.2).resolve_right h)
      (fun h ↦ (mul_eq_zero.mp hAY.2.2.2.2.2).resolve_right h)
    have hx32 := hAX.2.2.2.2.1; have hy32 := hAY.2.2.2.2.1
    simp only [ha33, zero_mul, add_zero] at hx32 hy32
    have ha32 : A.1 2 1 = 0 := (hXY 1).elim (fun h ↦ (mul_eq_zero.mp hx32).resolve_right h)
      (fun h ↦ (mul_eq_zero.mp hy32).resolve_right h)
    have hx31 := hAX.2.2.2.1; have hy31 := hAY.2.2.2.1
    simp only [ha32, ha33, zero_mul, add_zero] at hx31 hy31
    have ha31 : A.1 2 0 ≠ 0 := fun h0' ↦ hx'.elim
      (fun h ↦ h (by rw [← hx31, h0', zero_mul])) (fun h ↦ h (by rw [← hy31, h0', zero_mul]))
    exact ⟨Units.mk0 (A.1 2 0) ha31, hx31.symm, hy31.symm⟩
  · rintro ⟨u, rfl, rfl⟩
    exact ⟨mkLower3 0 0 0 u.1 0 0, mkLower3_corner_mul u.1 X, mkLower3_corner_mul u.1 Y⟩
private lemma orderThreeInfinityPoint_le_unimodular_iff_eq {X Y : OrderThreeRing F}
    (hXY : IsUnimodularPair X Y) {x'₁₁ y'₁₁ : F} (hx' : x'₁₁ ≠ 0 ∨ y'₁₁ ≠ 0) :
    orderThreeInfinityPoint x'₁₁ y'₁₁ ≤ cyclicSubmodule X Y ↔
      orderThreeInfinityPoint x'₁₁ y'₁₁ = orderThreeInfinityPoint (X.1 0 0) (Y.1 0 0) := by
  rw [orderThreeInfinityPoint_le_unimodular_iff hXY hx', eq_comm,
    orderThreeInfinityPoint_eq_iff (hXY 0)]
private lemma unimod_sloped' {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) (m b : F) :
    IsUnimodularPair (mkLower3 1 0 x₂₂ 0 x₃₂ x₃₃)
      (mkLower3 m (r₂₁ - p₂₁ * m) y₂₂ b y₃₂ y₃₃) := by
  obtain ⟨h0, h1⟩ := isUnimodularPair_mkLower2_iff.mp hbot
  rw [isUnimodularPair_iff]; intro i; fin_cases i; exacts [Or.inl one_ne_zero, h0, h1]
private lemma unimod_vertical' {p₂₁ x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) (c : F) :
    IsUnimodularPair (mkLower3 0 p₂₁ x₂₂ c x₃₂ x₃₃) (mkLower3 1 0 y₂₂ 0 y₃₂ y₃₃) := by
  obtain ⟨h0, h1⟩ := isUnimodularPair_mkLower2_iff.mp hbot
  rw [isUnimodularPair_iff]; intro i; fin_cases i; exacts [Or.inr one_ne_zero, h0, h1]
variable (F) in
/-- Bijection between `F ⊕ Unit` and the subtype of `orderThreeInfinityPointSet F`. -/
noncomputable def orderThreeInfinityPointEquiv :
    F ⊕ Unit ≃ {M : OrderThreeSub F // M ∈ orderThreeInfinityPointSet F} :=
  Equiv.ofBijective
    (Sum.elim (fun m ↦ ⟨orderThreeInfinityPoint 1 m, 1, m, Or.inl one_ne_zero, rfl⟩)
      (fun _ ↦ ⟨orderThreeInfinityPoint 0 1, 0, 1, Or.inr one_ne_zero, rfl⟩))
    ⟨by rintro (m₁ | ⟨⟩) (m₂ | ⟨⟩) h
        · have heq : orderThreeInfinityPoint 1 m₁ = orderThreeInfinityPoint 1 m₂ :=
            congrArg (·.1) h
          obtain ⟨u, hu1, hum⟩ := (orderThreeInfinityPoint_eq_iff (Or.inl one_ne_zero)).mp heq
          have hu : (u : F) = 1 := by simpa using hu1.symm
          exact congrArg Sum.inl (by simpa [hu] using hum.symm)
        · have heq : orderThreeInfinityPoint 1 m₁ = orderThreeInfinityPoint 0 1 :=
            congrArg (·.1) h
          obtain ⟨u, hu0, -⟩ := (orderThreeInfinityPoint_eq_iff (Or.inl one_ne_zero)).mp heq
          exact False.elim (u.ne_zero (by simpa using hu0.symm))
        · have heq : orderThreeInfinityPoint 1 m₂ = orderThreeInfinityPoint 0 1 :=
            (congrArg (·.1) h).symm
          obtain ⟨u, hu0, -⟩ := (orderThreeInfinityPoint_eq_iff (Or.inl one_ne_zero)).mp heq
          exact False.elim (u.ne_zero (by simpa using hu0.symm))
        · rfl,
     fun ⟨_, x₁₁, y₁₁, hxy, hM⟩ ↦ by
      by_cases hx0 : x₁₁ = 0
      · refine ⟨Sum.inr (), Subtype.ext ?_⟩; dsimp only [Sum.elim_inr]
        rw [hM, hx0, orderThreeInfinityPoint_eq_iff (Or.inr one_ne_zero)]
        exact ⟨Units.mk0 y₁₁ (hxy.resolve_left (not_not.mpr hx0)), by simp, by simp⟩
      · refine ⟨Sum.inl (x₁₁⁻¹ * y₁₁), Subtype.ext ?_⟩; dsimp only [Sum.elim_inl]
        rw [hM, orderThreeInfinityPoint_eq_iff (Or.inl one_ne_zero)]
        exact ⟨Units.mk0 x₁₁ hx0, by simp, by simp [mul_inv_cancel_left₀ hx0]⟩⟩
/-- Underlying submodule of `orderThreeInfinityPointEquiv F (Sum.inl m)`. -/
@[simp, grind =] theorem coe_orderThreeInfinityPointEquiv_inl (m : F) :
    (orderThreeInfinityPointEquiv F (Sum.inl m)).1 = orderThreeInfinityPoint 1 m := by rfl
/-- Underlying submodule of `orderThreeInfinityPointEquiv F (Sum.inr ())`. -/
@[simp, grind =] theorem coe_orderThreeInfinityPointEquiv_inr :
    (orderThreeInfinityPointEquiv F (Sum.inr ())).1 = orderThreeInfinityPoint 0 1 := by rfl
private lemma orderThreeInfinityLine_zero_eq {x₂₂ : F} (hx : x₂₂ ≠ 0) :
    orderThreeInfinityLine x₂₂ 0 =
      cyclicSubmodule (mkLower3 1 0 0 0 1 0) (mkLower3 0 1 0 0 0 0) := by
  classical
  rw [orderThreeInfinityLine_def]; simp only [↓reduceIte]
  have hu : IsUnit (mkLower3 x₂₂⁻¹ 0 1 0 0 1) :=
    isUnit_mkLower3_iff.mpr ⟨(inv_ne_zero hx).isUnit, isUnit_one, isUnit_one⟩
  rw [← cyclicSubmodule_unit_mul hu.unit (mkLower3 x₂₂ 0 0 0 1 0) (mkLower3 0 1 0 0 0 0)]; congr 1
  · change mkLower3 x₂₂⁻¹ 0 1 0 0 1 * mkLower3 x₂₂ 0 0 0 1 0 = _
    rw [mkLower3_mul]; simp [inv_mul_cancel₀ hx]
  · change mkLower3 x₂₂⁻¹ 0 1 0 0 1 * mkLower3 0 1 0 0 0 0 = _; rw [mkLower3_mul]; simp
/-- When `y₂₂ = 0` and `x₂₂ ≠ 0`, `orderThreeInfinityLine x₂₂ 0 ∈ orderThreeOutlierFirstSet F`. -/
theorem orderThreeInfinityLine_mem_orderThreeOutlierFirstSet {x₂₂ : F} (hx : x₂₂ ≠ 0) :
    orderThreeInfinityLine x₂₂ 0 ∈ orderThreeOutlierFirstSet F := by
  rw [orderThreeInfinityLine_zero_eq hx]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
private lemma orderThreeInfinityLine_ne_zero_eq {x₂₂ y₂₂ : F} (hy : y₂₂ ≠ 0) :
    orderThreeInfinityLine x₂₂ y₂₂ =
      cyclicSubmodule (mkLower3 (x₂₂ * y₂₂⁻¹) 1 0 0 0 0) (mkLower3 1 0 0 0 1 0) := by
  classical
  rw [orderThreeInfinityLine_def]
  change cyclicSubmodule (mkLower3 x₂₂ y₂₂ 0 0 (if y₂₂ = 0 then (1 : F) else 0) 0)
    (mkLower3 y₂₂ (if y₂₂ = 0 then (1 : F) else 0) 0 0 y₂₂ 0) = _
  split_ifs with h; · exact absurd h hy
  · have hu : IsUnit (mkLower3 y₂₂⁻¹ 0 y₂₂⁻¹ 0 0 y₂₂⁻¹) := isUnit_mkLower3_iff.mpr
      ⟨(inv_ne_zero hy).isUnit, (inv_ne_zero hy).isUnit, (inv_ne_zero hy).isUnit⟩
    rw [← cyclicSubmodule_unit_mul hu.unit (mkLower3 x₂₂ y₂₂ 0 0 0 0) (mkLower3 y₂₂ 0 0 0 y₂₂ 0)]
    congr 1
    · change mkLower3 y₂₂⁻¹ 0 y₂₂⁻¹ 0 0 y₂₂⁻¹ * mkLower3 x₂₂ y₂₂ 0 0 0 0 = _
      rw [mkLower3_mul]; simp [inv_mul_cancel₀ hy, mul_comm y₂₂⁻¹ x₂₂]
    · change mkLower3 y₂₂⁻¹ 0 y₂₂⁻¹ 0 0 y₂₂⁻¹ * mkLower3 y₂₂ 0 0 0 y₂₂ 0 = _
      rw [mkLower3_mul]; simp [inv_mul_cancel₀ hy]
/-- When `y₂₂ ≠ 0`, `orderThreeInfinityLine x₂₂ y₂₂ ∈ orderThreeOutlierParamSet (x₂₂ * y₂₂⁻¹)`. -/
theorem orderThreeInfinityLine_mem_orderThreeOutlierParamSet {x₂₂ y₂₂ : F} (hy : y₂₂ ≠ 0) :
    orderThreeInfinityLine x₂₂ y₂₂ ∈ orderThreeOutlierParamSet (x₂₂ * y₂₂⁻¹) := by
  rw [orderThreeInfinityLine_ne_zero_eq hy]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
/-- Over a field `F`, whenever `x₂₂ ≠ 0 ∨ y₂₂ ≠ 0`, `orderThreeInfinityLine x₂₂ y₂₂` contains
`orderThreeInfinityPoint x₁₁ y₁₁` for all `x₁₁, y₁₁ : F`. -/
theorem orderThreeInfinityPoint_le_orderThreeInfinityLine {x₂₂ y₂₂ : F}
    (hx : x₂₂ ≠ 0 ∨ y₂₂ ≠ 0) (x₁₁ y₁₁ : F) :
    orderThreeInfinityPoint x₁₁ y₁₁ ≤ orderThreeInfinityLine x₂₂ y₂₂ := by
  by_cases hy : y₂₂ = 0
  · subst hy; rw [orderThreeInfinityPoint_def,
      orderThreeInfinityLine_zero_eq (hx.resolve_right (not_not.mpr rfl)), cyclicSubmodule_le_iff]
    exact ⟨mkLower3 0 0 0 x₁₁ y₁₁ 0, by simp, by simp⟩
  · rw [orderThreeInfinityPoint_def, orderThreeInfinityLine_ne_zero_eq hy, cyclicSubmodule_le_iff]
    refine ⟨mkLower3 0 0 0 y₁₁ (x₁₁ - y₁₁ * (x₂₂ * y₂₂⁻¹)) 0, ?_, by simp⟩
    rw [mkLower3_mul, mkLower3_inj]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
end InfinityField
section InfinityFiniteField
variable {F : Type*} [Field F] [Finite F]
variable (F) in
/-- Over a finite field `F`, `orderThreeInfinityPointSet F` has size `Nat.card F + 1`. -/
theorem card_orderThreeInfinityPointSet :
    Nat.card (orderThreeInfinityPointSet F) = Nat.card F + 1 := by
  rw [← Nat.card_congr (orderThreeInfinityPointEquiv F), Nat.card_sum,
    Nat.card_unique (α := Unit)]
private lemma infinityPoint_eq_of_lineEquiv {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃))
    {X Y : OrderThreeRing F} (hXY : IsUnimodularPair X Y) {k : (F × F) ⊕ F}
    (hk : (orderThreeAffineLineEquiv p₂₁ r₂₁ hbot k).1 = cyclicSubmodule X Y) :
    orderThreeInfinityPoint (X.1 0 0) (Y.1 0 0) =
      (orderThreeInfinityPointEquiv F (Sum.map Prod.fst (fun _ ↦ ()) k)).1 := by
  rcases k with ⟨m, b⟩ | c
  · rw [coe_orderThreeAffineLineEquiv_inl] at hk
    symm; rw [Sum.map_inl, coe_orderThreeInfinityPointEquiv_inl,
      ← orderThreeInfinityPoint_le_unimodular_iff_eq hXY (Or.inl one_ne_zero), ← hk]
    exact orderThreeInfinityPoint_le_cyclicSubmodule
      (mkLower3 1 0 x₂₂ 0 x₃₂ x₃₃) (mkLower3 m (r₂₁ - p₂₁ * m) y₂₂ b y₃₂ y₃₃)
  · rw [coe_orderThreeAffineLineEquiv_inr] at hk
    symm; rw [Sum.map_inr, coe_orderThreeInfinityPointEquiv_inr,
      ← orderThreeInfinityPoint_le_unimodular_iff_eq hXY (Or.inr one_ne_zero), ← hk]
    exact orderThreeInfinityPoint_le_cyclicSubmodule
      (mkLower3 0 p₂₁ x₂₂ c x₃₂ x₃₃) (mkLower3 1 0 y₂₂ 0 y₃₂ y₃₃)
/-- Two unimodular lines in `OrderThreeAffineLine ...` are parallel iff their points at infinity
`orderThreeInfinityPoint (X.1 0 0) (Y.1 0 0)` and `(W.1 0 0) (Z.1 0 0)` coincide. -/
theorem parallel_ofUnimodularOn_iff_orderThreeInfinityPoint_eq
    {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F} {X Y W Z : OrderThreeRing F}
    (hXY : IsUnimodularPair X Y) (hXbot : lowerRight2RingHom F X = mkLower2 x₂₂ x₃₂ x₃₃)
    (hYbot : lowerRight2RingHom F Y = mkLower2 y₂₂ y₃₂ y₃₃)
    (hcol₁ : ∃ a : F, p₂₁ = a * X.1 0 0 + X.1 1 0 ∧ r₂₁ = a * Y.1 0 0 + Y.1 1 0)
    (hWZ : IsUnimodularPair W Z) (hWbot : lowerRight2RingHom F W = mkLower2 x₂₂ x₃₂ x₃₃)
    (hZbot : lowerRight2RingHom F Z = mkLower2 y₂₂ y₃₂ y₃₃)
    (hcol₂ : ∃ a : F, p₂₁ = a * W.1 0 0 + W.1 1 0 ∧ r₂₁ = a * Z.1 0 0 + Z.1 1 0) :
    Configuration.Parallel (OrderThreeAffinePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
        (OrderThreeAffineLine.ofUnimodularOn hXY hXbot hYbot hcol₁)
        (OrderThreeAffineLine.ofUnimodularOn hWZ hWbot hZbot hcol₂) ↔
      orderThreeInfinityPoint (X.1 0 0) (Y.1 0 0) =
        orderThreeInfinityPoint (W.1 0 0) (Z.1 0 0) := by
  have hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃) := by
    rw [isUnimodularPair_iff]; intro i; fin_cases i
    exacts [by simpa [← hXbot, ← hYbot] using hXY 1, by simpa [← hXbot, ← hYbot] using hXY 2]
  obtain ⟨k₁, hk₁⟩ := (orderThreeAffineLineEquiv p₂₁ r₂₁ hbot).surjective
    (OrderThreeAffineLine.ofUnimodularOn hXY hXbot hYbot hcol₁)
  obtain ⟨k₂, hk₂⟩ := (orderThreeAffineLineEquiv p₂₁ r₂₁ hbot).surjective
    (OrderThreeAffineLine.ofUnimodularOn hWZ hWbot hZbot hcol₂)
  let e := isoCoordAffinePlaneOfSlopeIntercept (orderThreeAffinePointEquiv p₂₁ r₂₁ hbot)
    (orderThreeAffineLineEquiv p₂₁ r₂₁ hbot) (orderThreeAffinePointEquiv_mem_inl p₂₁ r₂₁ hbot)
    (orderThreeAffinePointEquiv_mem_inr p₂₁ r₂₁ hbot)
  rw [infinityPoint_eq_of_lineEquiv hbot hXY (congrArg Subtype.val hk₁),
    infinityPoint_eq_of_lineEquiv hbot hWZ (congrArg Subtype.val hk₂),
    Subtype.ext_iff.symm, (orderThreeInfinityPointEquiv F).injective.eq_iff,
    ← e.parallel_iff, ← hk₁, ← hk₂]
  simp only [e, isoCoordAffinePlaneOfSlopeIntercept_lineEquiv, Equiv.trans_apply,
    Equiv.symm_apply_apply]
  rcases k₁ with ⟨m₁, b₁⟩ | c₁ <;> rcases k₂ with ⟨m₂, b₂⟩ | c₂
  · exact (parallel_slopeIntercept_inl_inl_iff m₁ b₁ m₂ b₂).trans
      ⟨fun h ↦ by simp [h], fun h ↦ by simpa using h⟩
  · exact iff_of_false (not_parallel_slopeIntercept_inl_inr m₁ b₁ c₂) (by simp)
  · exact iff_of_false (fun h ↦ not_parallel_slopeIntercept_inl_inr m₂ b₂ c₁ h.symm) (by simp)
  · exact iff_of_true (parallel_slopeIntercept_inr_inr c₁ c₂) (by simp)
/-- Whenever `x₂₂ ≠ 0 ∨ y₂₂ ≠ 0`, `orderThreeInfinityLine x₂₂ y₂₂` is an outlier free line. -/
theorem orderThreeInfinityLine_isFree_and_outlier {x₂₂ y₂₂ : F} (hx : x₂₂ ≠ 0 ∨ y₂₂ ≠ 0) :
    IsFreeCyclicSubmodule (orderThreeInfinityLine x₂₂ y₂₂) ∧
      ∃ A B, IsOutlier A B ∧ orderThreeInfinityLine x₂₂ y₂₂ = cyclicSubmodule A B := by
  have hout := setOf_isFreeCyclicSubmodule_isOutlier_three_eq F
  by_cases hy : y₂₂ = 0
  · subst hy; exact (Set.ext_iff.mp hout _).mpr (Or.inl
      (orderThreeInfinityLine_mem_orderThreeOutlierFirstSet (hx.resolve_right (not_not.mpr rfl))))
  · exact (Set.ext_iff.mp hout _).mpr (Or.inr (Set.mem_iUnion.mpr
      ⟨x₂₂ * y₂₂⁻¹, orderThreeInfinityLine_mem_orderThreeOutlierParamSet hy⟩))
/-- Under `hbot`, no `M ∈ orderThreeAffinePointSet ...` lies in any outlier free line. -/
theorem not_le_outlier_of_mem_orderThreeAffinePointSet {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃))
    {M L : OrderThreeSub F} (hM : M ∈ orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
    (hfree : IsFreeCyclicSubmodule L) (hout : ∃ A B, IsOutlier A B ∧ L = cyclicSubmodule A B) :
    ¬ (M ≤ L) :=
  (isOrderThreeOutlierAvoidingNonFree_iff_not_le_outlier.mp
    (orderThreeAffinePointSet_subset_outlierAvoiding_iff.mpr hbot hM)).2.2 L hfree hout
/-- Under `hbot`, no `M ∈ orderThreeAffinePointSet ...` lies in `orderThreeInfinityLine`. -/
theorem not_le_orderThreeInfinityLine_of_mem_orderThreeAffinePointSet
    {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) {M : OrderThreeSub F}
    (hM : M ∈ orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃) :
    ¬ (M ≤ orderThreeInfinityLine x₂₂ y₂₂) := by
  obtain ⟨hfree, A, B, hout, hL⟩ :=
    orderThreeInfinityLine_isFree_and_outlier (isUnimodularPair_mkLower2_iff.mp hbot).1
  exact not_le_outlier_of_mem_orderThreeAffinePointSet hbot hM hfree ⟨A, B, hout, hL⟩
/-- Under lower-right unimodularity, `orderThreeInfinityLine x₂₂ y₂₂` is not an affine line. -/
theorem orderThreeInfinityLine_notMem_orderThreeAffineLineSet
    {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) :
    orderThreeInfinityLine x₂₂ y₂₂ ∉ orderThreeAffineLineSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ := by
  rintro ⟨-, M, hM, hML⟩
  exact not_le_orderThreeInfinityLine_of_mem_orderThreeAffinePointSet hbot hM hML
/-- Under lower-right unimodularity, affine points and points at infinity are disjoint. -/
theorem disjoint_orderThreeAffinePointSet_orderThreeInfinityPointSet
    {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) :
    Disjoint (orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
      (orderThreeInfinityPointSet F) := by
  rw [Set.disjoint_left]; rintro M hM ⟨x₁₁, y₁₁, -, rfl⟩
  exact not_le_orderThreeInfinityLine_of_mem_orderThreeAffinePointSet hbot hM
    (orderThreeInfinityPoint_le_orderThreeInfinityLine
      (isUnimodularPair_mkLower2_iff.mp hbot).1 x₁₁ y₁₁)
/-- Under `hbot`, `orderThreeInfinityPointSet F` equals the infinity points of affine lines. -/
theorem orderThreeInfinityPointSet_eq_of_affineLineSet {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) :
    {M : OrderThreeSub F | ∃ X Y : OrderThreeRing F, IsUnimodularPair X Y ∧
        cyclicSubmodule X Y ∈ orderThreeAffineLineSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ ∧
        M = orderThreeInfinityPoint (X.1 0 0) (Y.1 0 0)} = orderThreeInfinityPointSet F := by
  ext M; simp only [Set.mem_ofPred_eq, mem_orderThreeInfinityPointSet_iff]; constructor
  · rintro ⟨X, Y, hXY, -, rfl⟩; exact ⟨X.1 0 0, Y.1 0 0, hXY 0, rfl⟩
  · rintro ⟨x₁₁, y₁₁, hx, rfl⟩
    obtain ⟨h1, h2⟩ := isUnimodularPair_mkLower2_iff.mp hbot
    let X := mkLower3 x₁₁ p₂₁ x₂₂ 0 x₃₂ x₃₃; let Y := mkLower3 y₁₁ r₂₁ y₂₂ 0 y₃₂ y₃₃
    have hXY : IsUnimodularPair X Y := by
      rw [isUnimodularPair_iff]; intro i; fin_cases i; exacts [hx, h1, h2]
    exact ⟨X, Y, hXY, (mem_orderThreeAffineLineSet_of_lowerRight2_eq_iff hXY rfl rfl).mpr
      ⟨0, by simp [X], by simp [Y]⟩, rfl⟩
end InfinityFiniteField
end InfinityPointsAndLine
/-! ### 2. Projective point and line carriers with submodule-inclusion incidence -/
section ProjectiveCarriers
/-- Point carrier extending `orderThreeAffinePointSet ...` by `orderThreeInfinityPointSet R`. -/
@[expose] def OrderThreeProjectivePoint {R : Type*} [Ring R]
    (p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : R) : Type _ :=
  {M : OrderThreeSub R // M ∈ orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ ∪
    orderThreeInfinityPointSet R}
/-- Extensionality for `OrderThreeProjectivePoint`. -/
@[ext] theorem OrderThreeProjectivePoint.ext {R : Type*} [Ring R]
    {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : R}
    {M₁ M₂ : OrderThreeProjectivePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃} (h : M₁.1 = M₂.1) :
    M₁ = M₂ := Subtype.ext h
/-- Generalized projective line carrier appending `Linf` to `orderThreeAffineLineSet ...`. -/
@[expose] def OrderThreeClosureLine {R : Type*} [Ring R] (p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : R)
    (Linf : OrderThreeSub R) : Type _ :=
  {L : OrderThreeSub R // L ∈ orderThreeAffineLineSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ ∨ L = Linf}
/-- Extensionality for `OrderThreeClosureLine`. -/
@[ext] theorem OrderThreeClosureLine.ext {R : Type*} [Ring R]
    {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : R} {Linf : OrderThreeSub R}
    {L₁ L₂ : OrderThreeClosureLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ Linf} (h : L₁.1 = L₂.1) :
    L₁ = L₂ := Subtype.ext h
/-- Point-line incidence on `(OrderThreeProjectivePoint, OrderThreeClosureLine)` via inclusion. -/
instance instMembershipOrderThreeClosure {R : Type*} [Ring R]
    (p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : R) (Linf : OrderThreeSub R) :
    Membership (OrderThreeProjectivePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
      (OrderThreeClosureLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ Linf) := ⟨fun L M ↦ M.1 ≤ L.1⟩
/-- Unfolding of point-line incidence on `OrderThreeClosureLine`. -/
@[simp, grind =] theorem mem_orderThreeClosureLine_iff {R : Type*} [Ring R]
    {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : R} {Linf : OrderThreeSub R}
    {M : OrderThreeProjectivePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃}
    {L : OrderThreeClosureLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ Linf} :
    M ∈ L ↔ M.1 ≤ L.1 := Iff.rfl
/-- Canonical projective line carrier appending `orderThreeInfinityLine x₂₂ y₂₂`. -/
@[expose] noncomputable def OrderThreeProjectiveLine {R : Type*} [Ring R]
    (p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : R) : Type _ :=
  OrderThreeClosureLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ (orderThreeInfinityLine x₂₂ y₂₂)
/-- Point-line incidence on `(OrderThreeProjectivePoint, OrderThreeProjectiveLine)` via `≤`. -/
noncomputable instance instMembershipOrderThreeProjective {R : Type*} [Ring R]
    (p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : R) :
    Membership (OrderThreeProjectivePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
      (OrderThreeProjectiveLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃) :=
  instMembershipOrderThreeClosure p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ (orderThreeInfinityLine x₂₂ y₂₂)
end ProjectiveCarriers
/-! ### 3. Projective completion isomorphism and projective plane structure -/
section ProjectiveCompletion
variable {F : Type*} [Field F] [Finite F]
private noncomputable def orderThreeProjectivePointEquiv (p₂₁ r₂₁ : F)
    {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) :
    (F × F) ⊕ (F ⊕ Unit) ≃ OrderThreeProjectivePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ :=
  let eA := orderThreeAffinePointEquiv p₂₁ r₂₁ hbot; let eI := orderThreeInfinityPointEquiv F
  let toFun : (F × F) ⊕ (F ⊕ Unit) → OrderThreeProjectivePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃
    | Sum.inl uv => ⟨(eA uv).1, Or.inl (eA uv).2⟩
    | Sum.inr d => ⟨(eI d).1, Or.inr (eI d).2⟩
  Equiv.ofBijective toFun
    ⟨by have hdisj := Set.disjoint_left.mp
          (disjoint_orderThreeAffinePointSet_orderThreeInfinityPointSet (p₂₁ := p₂₁) (r₂₁ := r₂₁)
            hbot)
        rintro (uv₁ | d₁) (uv₂ | d₂) h
        · exact congrArg Sum.inl
            (eA.injective (Subtype.ext (by simpa [toFun] using congrArg (·.1) h)))
        · exact False.elim (hdisj (eA uv₁).2 ((by simpa [toFun] using congrArg (·.1) h :
            (eA uv₁).1 = (eI d₂).1) ▸ (eI d₂).2))
        · exact False.elim (hdisj (eA uv₂).2 ((by simpa [toFun] using (congrArg (·.1) h).symm :
            (eA uv₂).1 = (eI d₁).1) ▸ (eI d₁).2))
        · exact congrArg Sum.inr
            (eI.injective (Subtype.ext (by simpa [toFun] using congrArg (·.1) h))),
     by rintro ⟨M, hM | hM⟩
        · obtain ⟨uv, huv⟩ := eA.surjective ⟨M, hM⟩
          exact ⟨Sum.inl uv, Subtype.ext (by simpa [toFun] using congrArg (·.1) huv)⟩
        · obtain ⟨d, hd⟩ := eI.surjective ⟨M, hM⟩
          exact ⟨Sum.inr d, Subtype.ext (by simpa [toFun] using congrArg (·.1) hd)⟩⟩
private noncomputable def orderThreeProjectiveLineEquiv (p₂₁ r₂₁ : F)
    {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) :
    ((F × F) ⊕ F) ⊕ Unit ≃ OrderThreeProjectiveLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ :=
  let eL := orderThreeAffineLineEquiv p₂₁ r₂₁ hbot
  let toFun : ((F × F) ⊕ F) ⊕ Unit → OrderThreeProjectiveLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃
    | Sum.inl k => ⟨(eL k).1, Or.inl (eL k).2⟩
    | Sum.inr () => ⟨orderThreeInfinityLine x₂₂ y₂₂, Or.inr rfl⟩
  Equiv.ofBijective toFun
    ⟨by have hnot :=
          orderThreeInfinityLine_notMem_orderThreeAffineLineSet (p₂₁ := p₂₁) (r₂₁ := r₂₁) hbot
        rintro (k₁ | ⟨⟩) (k₂ | ⟨⟩) h
        · exact congrArg Sum.inl
            (eL.injective (Subtype.ext (by simpa [toFun] using congrArg (·.1) h)))
        · exact False.elim (hnot ((by simpa [toFun] using congrArg (·.1) h :
            (eL k₁).1 = orderThreeInfinityLine x₂₂ y₂₂) ▸ (eL k₁).2))
        · exact False.elim (hnot ((by simpa [toFun] using (congrArg (·.1) h).symm :
            (eL k₂).1 = orderThreeInfinityLine x₂₂ y₂₂) ▸ (eL k₂).2))
        · rfl,
     by rintro ⟨L, hL | rfl⟩
        · obtain ⟨k, hk⟩ := eL.surjective ⟨L, hL⟩
          exact ⟨Sum.inl k, Subtype.ext (by simpa [toFun] using congrArg (·.1) hk)⟩
        · exact ⟨Sum.inr (), rfl⟩⟩
/-- **Projective completion isomorphism for order-`3` affine planes.** -/
noncomputable def orderThreeProjectivePlaneIso (p₂₁ r₂₁ : F) {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) :
    let _ := orderThreeAffinePlane p₂₁ r₂₁ hbot
    Configuration.Iso (OrderThreeProjectivePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
      (OrderThreeProjectiveLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
      (Configuration.CompletionPoint (OrderThreeAffinePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
        (OrderThreeAffineLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃))
      (Configuration.CompletionLine (OrderThreeAffineLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)) :=
  let _ := orderThreeAffinePlane p₂₁ r₂₁ hbot
  have hx := (isUnimodularPair_mkLower2_iff.mp hbot).1
  isoCompletionOfSlopeIntercept (orderThreeAffinePointEquiv p₂₁ r₂₁ hbot)
    (orderThreeAffineLineEquiv p₂₁ r₂₁ hbot) (orderThreeAffinePointEquiv_mem_inl p₂₁ r₂₁ hbot)
    (orderThreeAffinePointEquiv_mem_inr p₂₁ r₂₁ hbot)
    (orderThreeProjectivePointEquiv p₂₁ r₂₁ hbot) (orderThreeProjectiveLineEquiv p₂₁ r₂₁ hbot)
    (fun u v m b ↦ orderThreeAffinePointEquiv_mem_inl p₂₁ r₂₁ hbot u v m b)
    (fun u v c ↦ orderThreeAffinePointEquiv_mem_inr p₂₁ r₂₁ hbot u v c)
    (fun u v ↦ not_le_orderThreeInfinityLine_of_mem_orderThreeAffinePointSet hbot
      (orderThreeAffinePointEquiv p₂₁ r₂₁ hbot (u, v)).2)
    (fun m' m b ↦ by
      change (orderThreeInfinityPointEquiv F (Sum.inl m')).1 ≤
        (orderThreeAffineLineEquiv p₂₁ r₂₁ hbot (Sum.inl (m, b))).1 ↔ m' = m
      rw [coe_orderThreeInfinityPointEquiv_inl, coe_orderThreeAffineLineEquiv_inl,
        orderThreeInfinityPoint_le_unimodular_iff (unimod_sloped' hbot m b) (Or.inl one_ne_zero)]
      refine ⟨fun ⟨u, hu1, hum⟩ ↦ ?_, fun hm ↦ ⟨1, by simp, by simp [hm]⟩⟩
      have hu : (u : F) = 1 := by simpa using hu1.symm
      simpa [hu] using hum)
    (fun m' c ↦ by
      change ¬ ((orderThreeInfinityPointEquiv F (Sum.inl m')).1 ≤
        (orderThreeAffineLineEquiv p₂₁ r₂₁ hbot (Sum.inr c)).1)
      rw [coe_orderThreeInfinityPointEquiv_inl, coe_orderThreeAffineLineEquiv_inr,
        orderThreeInfinityPoint_le_unimodular_iff (unimod_vertical' hbot c) (Or.inl one_ne_zero)]
      rintro ⟨_, hu0, -⟩; simp at hu0)
    (fun m' ↦ orderThreeInfinityPoint_le_orderThreeInfinityLine hx 1 m')
    (fun m b ↦ by
      change ¬ ((orderThreeInfinityPointEquiv F (Sum.inr ())).1 ≤
        (orderThreeAffineLineEquiv p₂₁ r₂₁ hbot (Sum.inl (m, b))).1)
      rw [coe_orderThreeInfinityPointEquiv_inr, coe_orderThreeAffineLineEquiv_inl,
        orderThreeInfinityPoint_le_unimodular_iff (unimod_sloped' hbot m b) (Or.inr one_ne_zero)]
      rintro ⟨u, hu0, -⟩; exact u.ne_zero (by simpa using hu0.symm))
    (fun c ↦ by
      change (orderThreeInfinityPointEquiv F (Sum.inr ())).1 ≤
        (orderThreeAffineLineEquiv p₂₁ r₂₁ hbot (Sum.inr c)).1
      rw [coe_orderThreeInfinityPointEquiv_inr, coe_orderThreeAffineLineEquiv_inr,
        orderThreeInfinityPoint_le_unimodular_iff (unimod_vertical' hbot c) (Or.inr one_ne_zero)]
      exact ⟨1, by simp, by simp⟩)
    (orderThreeInfinityPoint_le_orderThreeInfinityLine hx 0 1)
/-- **Projective plane structure on `(OrderThreeProjectivePoint, OrderThreeProjectiveLine)`.** -/
@[instance_reducible] noncomputable def orderThreeProjectivePlane (p₂₁ r₂₁ : F)
    {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) :
    Configuration.ProjectivePlane (OrderThreeProjectivePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
      (OrderThreeProjectiveLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃) :=
  let _ := orderThreeAffinePlane p₂₁ r₂₁ hbot
  (orderThreeProjectivePlaneIso p₂₁ r₂₁ hbot).symm.projectivePlane
/-- **Projective order `q` of `(OrderThreeProjectivePoint ..., OrderThreeProjectiveLine)`.** -/
theorem orderThreeProjectivePlane_order (p₂₁ r₂₁ : F) {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) :
    (let _ := orderThreeProjectivePlane p₂₁ r₂₁ hbot
     Configuration.ProjectivePlane.order
       (OrderThreeProjectivePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
       (OrderThreeProjectiveLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)) = Nat.card F := by
  let _ := orderThreeAffinePlane p₂₁ r₂₁ hbot; let _ := orderThreeProjectivePlane p₂₁ r₂₁ hbot
  have _ := Finite.of_equiv _ (orderThreeAffinePointEquiv p₂₁ r₂₁ hbot)
  have _ := Finite.of_equiv _ (orderThreeAffineLineEquiv p₂₁ r₂₁ hbot)
  have _ := Finite.of_equiv _ (orderThreeProjectivePointEquiv p₂₁ r₂₁ hbot)
  have _ := Finite.of_equiv _ (orderThreeProjectiveLineEquiv p₂₁ r₂₁ hbot)
  rw [(orderThreeProjectivePlaneIso p₂₁ r₂₁ hbot).symm.order_eq,
    Configuration.projectiveOrder_completion_eq, orderThreeAffinePlane_order p₂₁ r₂₁ hbot]
/-- Every valid `OrderThreeProjectivePoint` carrier has `q² + q + 1` points. -/
theorem card_orderThreeProjectivePoint (p₂₁ r₂₁ : F) {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) :
    Nat.card (OrderThreeProjectivePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃) =
      Nat.card F ^ 2 + Nat.card F + 1 := by
  rw [Nat.card_congr (orderThreeProjectivePointEquiv p₂₁ r₂₁ hbot).symm, Nat.card_sum,
    Nat.card_prod, Nat.card_sum, Nat.card_unique (α := Unit), sq, add_assoc]
/-- Every valid `OrderThreeProjectiveLine` carrier has `Nat.card F ^ 2 + Nat.card F + 1` lines. -/
theorem card_orderThreeProjectiveLine (p₂₁ r₂₁ : F) {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) :
    Nat.card (OrderThreeProjectiveLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃) =
      Nat.card F ^ 2 + Nat.card F + 1 := by
  have h1 := Nat.card_congr (orderThreeProjectiveLineEquiv p₂₁ r₂₁ hbot).symm
  rw [h1, Nat.card_sum, Nat.card_sum, Nat.card_prod, Nat.card_unique (α := Unit), sq, add_assoc]
/-- Projective completion isomorphism from the outlier-avoiding subset hypothesis. -/
noncomputable def orderThreeProjectivePlaneIsoOfSubset {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F}
    (hsub : orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ ⊆
      {M | IsOrderThreeOutlierAvoidingNonFree M}) :
    let _ := orderThreeAffinePlane_of_subset hsub
    Configuration.Iso (OrderThreeProjectivePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
      (OrderThreeProjectiveLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
      (Configuration.CompletionPoint (OrderThreeAffinePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
        (OrderThreeAffineLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃))
      (Configuration.CompletionLine (OrderThreeAffineLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)) :=
  orderThreeProjectivePlaneIso p₂₁ r₂₁
    (orderThreeAffinePointSet_subset_outlierAvoiding_iff.mp hsub)
/-- Projective plane structure from the outlier-avoiding subset hypothesis. -/
@[instance_reducible] noncomputable def orderThreeProjectivePlaneOfSubset
    {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F}
    (hsub : orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ ⊆
      {M | IsOrderThreeOutlierAvoidingNonFree M}) :
    Configuration.ProjectivePlane (OrderThreeProjectivePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
      (OrderThreeProjectiveLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃) :=
  orderThreeProjectivePlane p₂₁ r₂₁ (orderThreeAffinePointSet_subset_outlierAvoiding_iff.mp hsub)
/-- Projective order `q` from the outlier-avoiding subset hypothesis. -/
theorem orderThreeProjectivePlane_order_of_subset {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F}
    (hsub : orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ ⊆
      {M | IsOrderThreeOutlierAvoidingNonFree M}) :
    (let _ := orderThreeProjectivePlaneOfSubset hsub
     Configuration.ProjectivePlane.order
       (OrderThreeProjectivePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
       (OrderThreeProjectiveLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)) = Nat.card F :=
  orderThreeProjectivePlane_order p₂₁ r₂₁
    (orderThreeAffinePointSet_subset_outlierAvoiding_iff.mp hsub)
/-- Point cardinality `q² + q + 1` from the outlier-avoiding subset hypothesis. -/
theorem card_orderThreeProjectivePoint_of_subset {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F}
    (hsub : orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ ⊆
      {M | IsOrderThreeOutlierAvoidingNonFree M}) :
    Nat.card (OrderThreeProjectivePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃) =
      Nat.card F ^ 2 + Nat.card F + 1 :=
  card_orderThreeProjectivePoint p₂₁ r₂₁
    (orderThreeAffinePointSet_subset_outlierAvoiding_iff.mp hsub)
/-- Line cardinality `q² + q + 1` from the outlier-avoiding subset hypothesis. -/
theorem card_orderThreeProjectiveLine_of_subset {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F}
    (hsub : orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ ⊆
      {M | IsOrderThreeOutlierAvoidingNonFree M}) :
    Nat.card (OrderThreeProjectiveLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃) =
      Nat.card F ^ 2 + Nat.card F + 1 :=
  card_orderThreeProjectiveLine p₂₁ r₂₁
    (orderThreeAffinePointSet_subset_outlierAvoiding_iff.mp hsub)
end ProjectiveCompletion
/-! ### 4. Intended-domain witnesses over `ZMod 2` and `ZMod 3` -/
section Witnesses
/-- Intended-domain witness over `ZMod 2`: the Fano projective completion has `7` points. -/
theorem card_orderThreeProjectivePoint_zmodTwo :
    Nat.card (OrderThreeProjectivePoint (0 : ZMod 2) 1 0 1 0 0 0 0) = 7 := by
  rw [card_orderThreeProjectivePoint 0 0 (isUnimodularPair_mkLower2_iff.mpr
    ⟨Or.inl one_ne_zero, Or.inl one_ne_zero⟩), Nat.card_zmod 2]; norm_num
/-- Intended-domain witness over `ZMod 2`: the Fano projective completion has `7` lines. -/
theorem card_orderThreeProjectiveLine_zmodTwo :
    Nat.card (OrderThreeProjectiveLine (0 : ZMod 2) 1 0 1 0 0 0 0) = 7 := by
  rw [card_orderThreeProjectiveLine 0 0 (isUnimodularPair_mkLower2_iff.mpr
    ⟨Or.inl one_ne_zero, Or.inl one_ne_zero⟩), Nat.card_zmod 2]; norm_num
/-- Intended-domain witness over `ZMod 2`: the projective completion has order `2`. -/
theorem orderThreeProjectivePlane_order_zmodTwo : @Configuration.ProjectivePlane.order
    (OrderThreeProjectivePoint (0 : ZMod 2) 1 0 1 0 0 0 0)
    (OrderThreeProjectiveLine (0 : ZMod 2) 1 0 1 0 0 0 0) _ (orderThreeProjectivePlane 0 0
      (isUnimodularPair_mkLower2_iff.mpr ⟨Or.inl one_ne_zero, Or.inl one_ne_zero⟩)) = 2 :=
  (orderThreeProjectivePlane_order 0 0 (isUnimodularPair_mkLower2_iff.mpr
    ⟨Or.inl one_ne_zero, Or.inl one_ne_zero⟩)).trans (Nat.card_zmod 2)
/-- Intended-domain witness over `ZMod 3` (`y₂₂ ≠ 0` branch): `13` projective points. -/
theorem card_orderThreeProjectivePoint_zmodThree :
    Nat.card (OrderThreeProjectivePoint (1 : ZMod 3) 2 1 0 2 1 0 1) = 13 := by
  rw [card_orderThreeProjectivePoint 1 2 (isUnimodularPair_mkLower2_iff.mpr
    ⟨Or.inr one_ne_zero, Or.inr one_ne_zero⟩), Nat.card_zmod 3]; norm_num
/-- Intended-domain witness over `ZMod 3` (`y₂₂ ≠ 0` branch): `13` projective lines. -/
theorem card_orderThreeProjectiveLine_zmodThree :
    Nat.card (OrderThreeProjectiveLine (1 : ZMod 3) 2 1 0 2 1 0 1) = 13 := by
  rw [card_orderThreeProjectiveLine 1 2 (isUnimodularPair_mkLower2_iff.mpr
    ⟨Or.inr one_ne_zero, Or.inr one_ne_zero⟩), Nat.card_zmod 3]; norm_num
/-- Intended-domain witness over `ZMod 3` (`y₂₂ ≠ 0` branch): projective order `3`. -/
theorem orderThreeProjectivePlane_order_zmodThree : @Configuration.ProjectivePlane.order
    (OrderThreeProjectivePoint (1 : ZMod 3) 2 1 0 2 1 0 1)
    (OrderThreeProjectiveLine (1 : ZMod 3) 2 1 0 2 1 0 1) _ (orderThreeProjectivePlane 1 2
      (isUnimodularPair_mkLower2_iff.mpr ⟨Or.inr one_ne_zero, Or.inr one_ne_zero⟩)) = 3 :=
  (orderThreeProjectivePlane_order 1 2 (isUnimodularPair_mkLower2_iff.mpr
    ⟨Or.inr one_ne_zero, Or.inr one_ne_zero⟩)).trans (Nat.card_zmod 3)
end Witnesses
end Papers.arxiv_1903_04287
