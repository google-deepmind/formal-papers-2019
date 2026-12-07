module

public import Papers.arxiv_1903_04287.ProjectiveLine

import Mathlib.Tactic.LinearCombination

/-!
# Submodules of the Free Rank-Two Module over the Ring of Ternions

This module formalizes Section 3 (up to Example 1) of Edyta Bartnicka and Metod Saniga,
*Affine and Projective Planes Linked with Projective Lines over Certain Rings of Lower Triangular
Matrices* (`arXiv:1903.04287v2`), under standard Lean axioms, classifying all free and non-free left
cyclic submodules of `TernionRing F × TernionRing F`, partitioning `ℙ(T(q))` into `q + 1` canonical
point sets, resolving the Corollary 1 erratum, and establishing the incidence equations of
Example 1.

## Main declarations
* **Outliers**: `not_isUnimodularPair_and_annihilator_eq_zero_iff`,
  `det_ne_zero_iff_four_cases`, `isOutlier_and_isFreeCyclicSubmodule_mkLower2_iff`,
  `not_isUnimodularPair_and_annihilator_eq_zero_iff_four_cases`,
  `ternionOutlierFirst`, `ternionOutlierParam`, `ternionOutlierEquiv`,
  `card_ternionOutlierFreePairs`, `setOf_isFreeCyclicSubmodule_isOutlier_eq`,
  `card_isFreeCyclicSubmodule_isOutlier`.
* **Non-free trichotomy**: `not_isFreeCyclicSubmodule_card_trichotomy`,
  `card_cyclicSubmodule_eq_one_iff`, `card_cyclicSubmodule_eq_card_iff`,
  `card_cyclicSubmodule_eq_card_sq_iff`, `ternionOrderQ2First`,
  `ternionOrderQ2Param`, `ternionOrderQ2Equiv`,
  `card_cyclicSubmodule_order_card_sq`.
* **Order-`q` submodules**:
  `cyclicSubmodule_bottomRow_eq_iff`, `IsTernionJacobsonOrderQSubmodule`,
  `card_generators_of_card_cyclicSubmodule_eq_card`, `IsTernionAffineOrderQSubmodule`,
  `card_eq_card_iff_jacobson_xor_affine`, `ternionJacobsonFirst`,
  `ternionJacobsonParam`, `ternionJacobsonOrderQEquiv`,
  `card_ternionJacobsonOrderQSubmodule`, `ternionAffineFirstSet`,
  `ternionAffineParamSet`, `ternionAffineFirstEquiv`,
  `ternionAffineParamEquiv`, `setOf_isTernionAffineOrderQSubmodule_eq`,
  `card_ternionAffineOrderQSubmodule`,
  `IsTernionJacobsonOrderQSubmodule.le_of_isFreeCyclicSubmodule_not_unimodular`,
  `isTernionAffineOrderQSubmodule_iff_not_le_outlier`.
* **`ℙ(T(q))` partition, Corollary 1 & Example 1**: `ternionProjLineFirstSet`,
  `ternionProjLineParamSet`, `ternionProjLineFirstEquiv`,
  `ternionProjLineParamEquiv`, `iUnion_ternionProjLineSet_eq_univ`,
  `exists_mem_ternionProjLineFirstSet_and_exclusive`,
  `exists_mem_ternionProjLineParamSet_and_exclusive`, `TernionSamePointSet`,
  `IsTernionCanonicalUnimodularPair`,
  `not_forall_ternionSamePointSet_iff_diag_eq_zmodThree`,
  `ternionSamePointSet_mkPoint_iff_of_canonical`,
  `ternionSamePointSet_mkPoint_iff_exists_unit`,
  `ternionAffineFirst_le_projLineFirst_inl_iff`,
  `ternionAffineFirst_le_projLineFirst_inr_iff`,
  `ternionAffineParam_le_projLineParam_inl_iff`,
  `ternionAffineParam_le_projLineParam_inr_iff`.

## Source correspondence
* `arXiv:1903.04287`:  (111–136),  (139–172, 249–256),
   /  (176–229),  (232–265),
  (267–320),  (322–328),  (330–363).

## Formalization Notes
*  (Corollary 1, lines 322–328): Left multiplication by `diag(1, u)`
  (`u ∈ Fˣ`, `u ≠ 1` when `|F| ≥ 3`) preserves `T(q)(X, Y)` while scaling `(x₂₂, y₂₂)` to
  `(u x₂₂, u y₂₂)`. Over `𝔽₃`, `(I, 0)` and `(diag(2, 2), 0)` generate the same point in the first
  set yet `(1, 0) ≠ (2, 0)` (`not_forall_ternionSamePointSet_iff_diag_eq_zmodThree`). We
  prove both `ternionSamePointSet_mkPoint_iff_of_canonical` and
  `ternionSamePointSet_mkPoint_iff_exists_unit`.
-/
public section
namespace Papers.arxiv_1903_04287
open Matrix
local notation "TernionSub " F => Submodule (TernionRing F) (TernionRing F × TernionRing F)
local notation "TernionProj " F => LowerTriangularProjectiveLine 2 F
/-! ### 1. Outlier free cyclic submodules of `TernionRing F × TernionRing F` -/
/-- The first canonical outlier free cyclic submodule `T(F)(E₁₁, E₂₁)`. -/
@[expose] def ternionOutlierFirst (F : Type*) [Ring F] : TernionSub F :=
  cyclicSubmodule (mkLower2 (1 : F) 0 0) (mkLower2 0 1 0)
theorem ternionOutlierFirst_def (F : Type*) [Ring F] :
    ternionOutlierFirst F = cyclicSubmodule (mkLower2 (1 : F) 0 0) (mkLower2 0 1 0) := rfl
/-- The `k`-parameterized canonical outlier free cyclic submodule `T(F)(k E₁₁ + E₂₁, E₁₁)`. -/
@[expose] def ternionOutlierParam {F : Type*} [Ring F] (k : F) : TernionSub F :=
  cyclicSubmodule (mkLower2 k 1 0) (mkLower2 1 0 0)
theorem ternionOutlierParam_def {F : Type*} [Ring F] (k : F) :
    ternionOutlierParam k = cyclicSubmodule (mkLower2 k 1 0) (mkLower2 1 0 0) := rfl
section OutlierField
variable {F : Type*} [Field F]
private lemma isUnimodularPair_mkLower2_iff {x₁₁ x₂₁ x₂₂ y₁₁ y₂₁ y₂₂ : F} :
    IsUnimodularPair (mkLower2 x₁₁ x₂₁ x₂₂) (mkLower2 y₁₁ y₂₁ y₂₂) ↔
      (x₁₁ ≠ 0 ∨ y₁₁ ≠ 0) ∧ (x₂₂ ≠ 0 ∨ y₂₂ ≠ 0) := by
  rw [isUnimodularPair_iff, Fin.forall_fin_two]; simp
private lemma cyclicSubmodule_eq_of_unit_mkLower2 {a c : F} (ha : a ≠ 0) (b : F) (hc : c ≠ 0)
    {X Y X₀ Y₀ : TernionRing F} (hX : mkLower2 a b c * X₀ = X) (hY : mkLower2 a b c * Y₀ = Y) :
    cyclicSubmodule X Y = cyclicSubmodule X₀ Y₀ := by
  have hu : IsUnit (mkLower2 a b c) := isUnit_mkLower2_iff.mpr ⟨ha.isUnit, hc.isUnit⟩
  rw [← hX, ← hY]; exact cyclicSubmodule_unit_mul hu.unit X₀ Y₀
private lemma mul_zero_of_det_eq_zero {a b c d : F} (ha : a ≠ 0) (hdet : a * d - b * c = 0) :
    mkLower2 0 (-b * a⁻¹) 1 * mkLower2 a b 0 = 0 ∧
      mkLower2 0 (-b * a⁻¹) 1 * mkLower2 c d 0 = 0 := by
  refine ⟨?_, ?_⟩ <;> rw [mkLower2_mul, ← mkLower2_zero, mkLower2_inj]
  · refine ⟨by ring, ?_, by ring⟩
    calc -b * a⁻¹ * a + 1 * b = -b * (a⁻¹ * a) + b := by ring
      _ = 0 := by rw [inv_mul_cancel₀ ha]; ring
  · refine ⟨by ring, ?_, by ring⟩
    calc -b * a⁻¹ * c + 1 * d = a⁻¹ * a * d - a⁻¹ * b * c := by rw [inv_mul_cancel₀ ha]; ring
      _ = a⁻¹ * (a * d - b * c) := by ring
      _ = 0 := by rw [hdet, mul_zero]

/-- Over any field `F`, `(mkLower2 x₁₁ x₂₁ x₂₂, mkLower2 y₁₁ y₂₁ y₂₂)` is non-unimodular with
trivial left annihilator iff `x₂₂ = 0`, `y₂₂ = 0`, and `x₁₁ * y₂₁ - x₂₁ * y₁₁ ≠ 0`. -/
theorem not_isUnimodularPair_and_annihilator_eq_zero_iff {x₁₁ x₂₁ x₂₂ y₁₁ y₂₁ y₂₂ : F} :
    (¬ IsUnimodularPair (mkLower2 x₁₁ x₂₁ x₂₂) (mkLower2 y₁₁ y₂₁ y₂₂) ∧
      ∀ A : TernionRing F,
        A * mkLower2 x₁₁ x₂₁ x₂₂ = 0 → A * mkLower2 y₁₁ y₂₁ y₂₂ = 0 → A = 0) ↔
      x₂₂ = 0 ∧ y₂₂ = 0 ∧ x₁₁ * y₂₁ - x₂₁ * y₁₁ ≠ 0 := by
  rw [isUnimodularPair_mkLower2_iff]
  constructor
  · rintro ⟨hnot, hann⟩
    have htop : x₁₁ ≠ 0 ∨ y₁₁ ≠ 0 := by
      by_contra hzero; push Not at hzero
      have hA := hann (mkLower2 1 0 0) (by simp [hzero.1]) (by simp [hzero.2])
      rw [← mkLower2_zero, mkLower2_inj] at hA; exact one_ne_zero hA.1
    have hbot : ¬ (x₂₂ ≠ 0 ∨ y₂₂ ≠ 0) := fun hb ↦ hnot ⟨htop, hb⟩
    push Not at hbot; rcases hbot with ⟨rfl, rfl⟩; refine ⟨rfl, rfl, fun hdet ↦ ?_⟩
    rcases htop with hx | hy
    · obtain ⟨h1, h2⟩ := mul_zero_of_det_eq_zero hx hdet
      have hA := hann _ h1 h2; rw [← mkLower2_zero, mkLower2_inj] at hA; exact one_ne_zero hA.2.2
    · obtain ⟨h1, h2⟩ := mul_zero_of_det_eq_zero hy (by linear_combination -hdet :
        y₁₁ * x₂₁ - y₂₁ * x₁₁ = 0)
      have hA := hann _ h2 h1; rw [← mkLower2_zero, mkLower2_inj] at hA; exact one_ne_zero hA.2.2
  · rintro ⟨rfl, rfl, hdet⟩; refine ⟨fun h ↦ by simp at h, fun A hAX hAY ↦ ?_⟩
    rw [eq_mkLower2 A] at hAX hAY ⊢; rw [mkLower2_mul, ← mkLower2_zero, mkLower2_inj] at hAX hAY
    have htop : x₁₁ ≠ 0 ∨ y₁₁ ≠ 0 := by
      by_contra hzero; push Not at hzero; exact hdet (by simp [hzero.1, hzero.2])
    have ha00 : A.1 0 0 = 0 := htop.elim (fun hx ↦ (mul_eq_zero.mp hAX.1).resolve_right hx)
      (fun hy ↦ (mul_eq_zero.mp hAY.1).resolve_right hy)
    have hlinX := hAX.2.1; have hlinY := hAY.2.1
    have ha11 : A.1 1 1 = 0 := (mul_eq_zero.mp (by linear_combination x₁₁ * hlinY - y₁₁ * hlinX :
      A.1 1 1 * (x₁₁ * y₂₁ - x₂₁ * y₁₁) = 0)).resolve_right hdet
    rw [ha11, zero_mul, add_zero] at hlinX hlinY
    have ha10 : A.1 1 0 = 0 := htop.elim (fun hx ↦ (mul_eq_zero.mp hlinX).resolve_right hx)
      (fun hy ↦ (mul_eq_zero.mp hlinY).resolve_right hy)
    rw [ha00, ha10, ha11, mkLower2_zero]

/-- Equivalence between `x₁₁ * y₂₁ - x₂₁ * y₁₁ ≠ 0` and the explicit four-case disjunction. -/
theorem det_ne_zero_iff_four_cases {x₁₁ x₂₁ y₁₁ y₂₁ : F} :
    x₁₁ * y₂₁ - x₂₁ * y₁₁ ≠ 0 ↔
      (x₁₁ = 0 ∧ y₁₁ ≠ 0 ∧ x₂₁ ≠ 0) ∨ (x₁₁ ≠ 0 ∧ y₁₁ = 0 ∧ y₂₁ ≠ 0) ∨
      (x₁₁ ≠ 0 ∧ y₁₁ ≠ 0 ∧ x₂₁ = 0 ∧ y₂₁ ≠ 0) ∨
      (x₁₁ ≠ 0 ∧ y₁₁ ≠ 0 ∧ x₂₁ ≠ 0 ∧ y₂₁ ≠ x₁₁⁻¹ * x₂₁ * y₁₁) := by
  by_cases hx₁₁ : x₁₁ = 0
  · subst hx₁₁; simp [mul_eq_zero, not_or]; tauto
  · by_cases hy₁₁ : y₁₁ = 0
    · subst hy₁₁; simp [hx₁₁, mul_eq_zero]
    · by_cases hx₂₁ : x₂₁ = 0
      · subst hx₂₁; simp [hx₁₁, hy₁₁, mul_eq_zero]
      · have hiff : x₁₁ * y₂₁ - x₂₁ * y₁₁ ≠ 0 ↔ y₂₁ ≠ x₁₁⁻¹ * x₂₁ * y₁₁ :=
          not_congr ⟨fun h ↦ by
            rw [← inv_mul_cancel_left₀ hx₁₁ y₂₁, sub_eq_zero.mp h, mul_assoc], fun h ↦ by
            rw [h]; calc x₁₁ * (x₁₁⁻¹ * x₂₁ * y₁₁) - x₂₁ * y₁₁
                = (x₁₁ * x₁₁⁻¹) * x₂₁ * y₁₁ - x₂₁ * y₁₁ := by ring
              _ = 0 := by rw [mul_inv_cancel₀ hx₁₁]; ring⟩
        simp [hx₁₁, hy₁₁, hx₂₁, hiff]

/-- Four-case characterization of non-unimodular pairs with trivial left annihilator. -/
theorem not_isUnimodularPair_and_annihilator_eq_zero_iff_four_cases {x₁₁ x₂₁ x₂₂ y₁₁ y₂₁ y₂₂ : F} :
    (¬ IsUnimodularPair (mkLower2 x₁₁ x₂₁ x₂₂) (mkLower2 y₁₁ y₂₁ y₂₂) ∧
      ∀ A : TernionRing F,
        A * mkLower2 x₁₁ x₂₁ x₂₂ = 0 → A * mkLower2 y₁₁ y₂₁ y₂₂ = 0 → A = 0) ↔
      x₂₂ = 0 ∧ y₂₂ = 0 ∧
        ((x₁₁ = 0 ∧ y₁₁ ≠ 0 ∧ x₂₁ ≠ 0) ∨ (x₁₁ ≠ 0 ∧ y₁₁ = 0 ∧ y₂₁ ≠ 0) ∨
         (x₁₁ ≠ 0 ∧ y₁₁ ≠ 0 ∧ x₂₁ = 0 ∧ y₂₁ ≠ 0) ∨
         (x₁₁ ≠ 0 ∧ y₁₁ ≠ 0 ∧ x₂₁ ≠ 0 ∧ y₂₁ ≠ x₁₁⁻¹ * x₂₁ * y₁₁)) := by
  rw [not_isUnimodularPair_and_annihilator_eq_zero_iff, det_ne_zero_iff_four_cases]

private lemma ternionOutlierFirst_ne_param (k : F) :
    ternionOutlierFirst F ≠ ternionOutlierParam k := fun heq ↦ by
  obtain ⟨A, _, hAY⟩ := cyclicSubmodule_le_iff.mp heq.symm.le
  rw [eq_mkLower2 A, mkLower2_mul, mkLower2_inj] at hAY
  exact zero_ne_one (by simpa using hAY.1 : (0 : F) = 1)
private lemma ternionOutlierParam_injective :
    Function.Injective (ternionOutlierParam (F := F)) := fun k₁ k₂ heq ↦ by
  obtain ⟨A, hAX, hAY⟩ := cyclicSubmodule_le_iff.mp heq.le
  rw [eq_mkLower2 A, mkLower2_mul, mkLower2_inj] at hAX hAY
  have ha00 : A.1 0 0 = 1 := by simpa using hAY.1
  have hk := hAX.1; rw [ha00, one_mul] at hk; exact hk.symm
end OutlierField

section OutlierFiniteField
variable {F : Type*} [Field F] [Finite F]

/-- Over a finite field `F`, `(mkLower2 x₁₁ x₂₁ x₂₂, mkLower2 y₁₁ y₂₁ y₂₂)` is an outlier
generating a free cyclic submodule iff `x₂₂ = 0`, `y₂₂ = 0`, and `x₁₁ * y₂₁ - x₂₁ * y₁₁ ≠ 0`. -/
theorem isOutlier_and_isFreeCyclicSubmodule_mkLower2_iff {x₁₁ x₂₁ x₂₂ y₁₁ y₂₁ y₂₂ : F} :
    (IsOutlier (mkLower2 x₁₁ x₂₁ x₂₂) (mkLower2 y₁₁ y₂₁ y₂₂) ∧
      IsFreeCyclicSubmodule (cyclicSubmodule (mkLower2 x₁₁ x₂₁ x₂₂) (mkLower2 y₁₁ y₂₁ y₂₂))) ↔
      x₂₂ = 0 ∧ y₂₂ = 0 ∧ x₁₁ * y₂₁ - x₂₁ * y₁₁ ≠ 0 := by
  rw [← not_isUnimodularPair_and_annihilator_eq_zero_iff,
    ← isFreeCyclicSubmodule_iff_forall_mul_eq_zero]
  exact ⟨fun ⟨hout, hfree⟩ ↦ ⟨hout.not_isUnimodularPair, hfree⟩,
    fun ⟨hnot, hfree⟩ ↦ ⟨hfree.isOutlier_iff_not_isUnimodularPair.mpr hnot, hfree⟩⟩

private lemma nonUnimodular_free_bot_zero {X Y : TernionRing F}
    (hnot : ¬ IsUnimodularPair X Y) (hfree : IsFreeCyclicSubmodule (cyclicSubmodule X Y)) :
    X = mkLower2 (X.1 0 0) (X.1 1 0) 0 ∧ Y = mkLower2 (Y.1 0 0) (Y.1 1 0) 0 ∧
      X.1 0 0 * Y.1 1 0 - X.1 1 0 * Y.1 0 0 ≠ 0 := by
  have hp : ¬ IsUnimodularPair (mkLower2 (X.1 0 0) (X.1 1 0) (X.1 1 1))
        (mkLower2 (Y.1 0 0) (Y.1 1 0) (Y.1 1 1)) ∧
      ∀ A, A * mkLower2 (X.1 0 0) (X.1 1 0) (X.1 1 1) = 0 →
        A * mkLower2 (Y.1 0 0) (Y.1 1 0) (Y.1 1 1) = 0 → A = 0 := by
    rw [← eq_mkLower2 X, ← eq_mkLower2 Y]
    exact ⟨hnot, (isFreeCyclicSubmodule_iff_forall_mul_eq_zero X Y).mp hfree⟩
  obtain ⟨hx, hy, hdet⟩ := not_isUnimodularPair_and_annihilator_eq_zero_iff.mp hp
  exact ⟨by conv_lhs => rw [eq_mkLower2 X, hx], by conv_lhs => rw [eq_mkLower2 Y, hy], hdet⟩

private lemma ternionOutlierFirst_isFree_and_outlier : IsFreeCyclicSubmodule (ternionOutlierFirst F)
    ∧ ∃ X Y, IsOutlier X Y ∧ ternionOutlierFirst F = cyclicSubmodule X Y := by
  have h := isOutlier_and_isFreeCyclicSubmodule_mkLower2_iff.mpr
    ⟨rfl, rfl, show (1 : F) * 1 - 0 * 0 ≠ 0 by simp⟩
  exact ⟨h.2, mkLower2 1 0 0, mkLower2 0 1 0, h.1, rfl⟩
private lemma ternionOutlierParam_isFree_and_outlier (k : F) :
    IsFreeCyclicSubmodule (ternionOutlierParam k) ∧
      ∃ X Y, IsOutlier X Y ∧ ternionOutlierParam k = cyclicSubmodule X Y := by
  have h := isOutlier_and_isFreeCyclicSubmodule_mkLower2_iff.mpr
    ⟨rfl, rfl, show k * 0 - 1 * 1 ≠ 0 by simp⟩
  exact ⟨h.2, mkLower2 k 1 0, mkLower2 1 0 0, h.1, rfl⟩

variable (F) in
/-- Explicit equivalence between `Unit ⊕ F` and the free cyclic submodules generated by outliers. -/
noncomputable def ternionOutlierEquiv :
    Unit ⊕ F ≃ {M : TernionSub F //
      IsFreeCyclicSubmodule M ∧ ∃ X Y, IsOutlier X Y ∧ M = cyclicSubmodule X Y} :=
  Equiv.ofBijective
    (Sum.elim (fun _ ↦ ⟨ternionOutlierFirst F, ternionOutlierFirst_isFree_and_outlier⟩)
      (fun k ↦ ⟨ternionOutlierParam k, ternionOutlierParam_isFree_and_outlier k⟩))
    ⟨by
      rintro (⟨⟩ | k₁) (⟨⟩ | k₂) h
      · rfl
      · exact False.elim (ternionOutlierFirst_ne_param k₂ (congrArg Subtype.val h))
      · exact False.elim (ternionOutlierFirst_ne_param k₁ (congrArg Subtype.val h).symm)
      · exact congrArg Sum.inr (ternionOutlierParam_injective (congrArg Subtype.val h)),
     by
      rintro ⟨M, hfree, X, Y, hout, hM⟩
      obtain ⟨hXe, hYe, hdet⟩ := nonUnimodular_free_bot_zero hout.not_isUnimodularPair (hM ▸ hfree)
      by_cases hy00 : Y.1 0 0 = 0
      · have hx00 : X.1 0 0 ≠ 0 := fun hx ↦ hdet (by rw [hx, hy00]; ring)
        have hy10 : Y.1 1 0 ≠ 0 := fun hy ↦ hdet (by rw [hy00, hy]; ring)
        refine ⟨Sum.inl (), Subtype.ext ?_⟩; dsimp
        rw [ternionOutlierFirst_def, hM, hXe, hYe, hy00]
        exact (cyclicSubmodule_eq_of_unit_mkLower2 hx00 (X.1 1 0) hy10 (by simp) (by simp)).symm
      · let k : F := X.1 0 0 * (Y.1 0 0)⁻¹
        have ha22 : X.1 1 0 - Y.1 1 0 * k ≠ 0 := by
          intro hzero; apply hdet
          have h1 : (X.1 1 0 - Y.1 1 0 * k) * Y.1 0 0 = 0 := by rw [hzero, zero_mul]
          have h2 : Y.1 1 0 * k * Y.1 0 0 = X.1 0 0 * Y.1 1 0 := by
            dsimp [k]
            calc Y.1 1 0 * (X.1 0 0 * (Y.1 0 0)⁻¹) * Y.1 0 0
                = X.1 0 0 * Y.1 1 0 * ((Y.1 0 0)⁻¹ * Y.1 0 0) := by ring
              _ = X.1 0 0 * Y.1 1 0 := by rw [inv_mul_cancel₀ hy00, mul_one]
          linear_combination -h1 - h2
        refine ⟨Sum.inr k, Subtype.ext ?_⟩; dsimp
        rw [ternionOutlierParam_def, hM, hXe, hYe]
        refine (cyclicSubmodule_eq_of_unit_mkLower2 hy00 (Y.1 1 0) ha22 ?_ (by simp)).symm
        rw [mkLower2_mul, mkLower2_inj]
        exact ⟨by dsimp [k]; rw [mul_comm (X.1 0 0), mul_inv_cancel_left₀ hy00], by ring, by ring⟩⟩

@[simp, grind =] theorem coe_ternionOutlierEquiv_inl :
    ((ternionOutlierEquiv F (Sum.inl ())) : TernionSub F) = ternionOutlierFirst F := by rfl
@[simp, grind =] theorem coe_ternionOutlierEquiv_inr (k : F) :
    ((ternionOutlierEquiv F (Sum.inr k)) : TernionSub F) = ternionOutlierParam k := by rfl

variable (F) in
/-- The set of outlier free cyclic submodules equals
`{ternionOutlierFirst F} ∪ Set.range ternionOutlierParam`. -/
theorem setOf_isFreeCyclicSubmodule_isOutlier_eq :
    {M : TernionSub F | IsFreeCyclicSubmodule M ∧ ∃ X Y, IsOutlier X Y ∧ M = cyclicSubmodule X Y} =
      {ternionOutlierFirst F} ∪ Set.range (ternionOutlierParam (F := F)) := by
  ext M; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, Set.mem_range]
  refine ⟨fun hM ↦ ?_, fun h ↦ h.elim (fun e ↦ e ▸ ternionOutlierFirst_isFree_and_outlier)
    fun ⟨k, e⟩ ↦ e ▸ ternionOutlierParam_isFree_and_outlier k⟩
  obtain ⟨⟨⟩ | k, hs⟩ := (ternionOutlierEquiv F).surjective ⟨M, hM⟩
  · exact Or.inl (congrArg Subtype.val hs).symm
  · exact Or.inr ⟨k, congrArg Subtype.val hs⟩

variable (F) in
/-- Over a finite field `F`, there are `Nat.card F + 1` outlier free cyclic submodules. -/
theorem card_isFreeCyclicSubmodule_isOutlier :
    Nat.card {M : TernionSub F //
        IsFreeCyclicSubmodule M ∧ ∃ X Y, IsOutlier X Y ∧ M = cyclicSubmodule X Y} =
      Nat.card F + 1 := by
  rw [← Nat.card_congr (ternionOutlierEquiv F), Nat.card_sum, Nat.card_unique, add_comm]

variable (F) in
/-- Over a finite field `F`, the number of outlier pairs `(X, Y)` generating free cyclic submodules
is `(Nat.card F - 1) ^ 2 * (Nat.card F + 1) * Nat.card F`. -/
theorem card_ternionOutlierFreePairs :
    Nat.card {p : TernionRing F × TernionRing F //
        IsOutlier p.1 p.2 ∧ IsFreeCyclicSubmodule (cyclicSubmodule p.1 p.2)} =
      (Nat.card F - 1) ^ 2 * (Nat.card F + 1) * Nat.card F := by
  classical
  let OutSub := {M : TernionSub F //
    IsFreeCyclicSubmodule M ∧ ∃ X Y, IsOutlier X Y ∧ M = cyclicSubmodule X Y}
  let OutPair := {p : TernionRing F × TernionRing F //
    IsOutlier p.1 p.2 ∧ IsFreeCyclicSubmodule (cyclicSubmodule p.1 p.2)}
  let π : OutPair → OutSub := fun p ↦ ⟨cyclicSubmodule p.1.1 p.1.2, p.2.2, p.1.1, p.1.2, p.2.1, rfl⟩
  have hfib (M : OutSub) : Nonempty ({p : OutPair // π p = M} ≃ (TernionRing F)ˣ) := by
    obtain ⟨hfree, X, Y, hout, hM⟩ := M.2
    have hfreeXY : IsFreeCyclicSubmodule (cyclicSubmodule X Y) := hM ▸ hfree
    have hbij : Function.Bijective (fun p : {p : OutPair // π p = M} ↦
        (⟨p.1.1, (congrArg Subtype.val p.2).trans hM⟩ :
          {q : TernionRing F × TernionRing F // cyclicSubmodule q.1 q.2 = cyclicSubmodule X Y})) :=
      ⟨fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦
        Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h)),
       fun ⟨q, hq⟩ ↦ by
        have hfreeQ : IsFreeCyclicSubmodule (cyclicSubmodule q.1 q.2) := hq ▸ hfreeXY
        obtain ⟨u, hq1, hq2⟩ := (cyclicSubmodule_eq_iff_of_isFreeCyclicSubmodule hfreeXY).mp hq
        have houtQ := hfreeQ.isOutlier_iff_not_isUnimodularPair.mpr
          (by rw [hq1, hq2, IsUnimodularPair.unit_mul_iff]; exact hout.not_isUnimodularPair)
        exact ⟨⟨⟨q, houtQ, hfreeQ⟩, Subtype.ext (hq.trans hM.symm)⟩, rfl⟩⟩
    have hcard := (card_generators_of_isFreeCyclicSubmodule hfreeXY).1
    let _ : Fintype {q : TernionRing F × TernionRing F //
      cyclicSubmodule q.1 q.2 = cyclicSubmodule X Y} := Fintype.ofFinite _
    let _ : Fintype (TernionRing F)ˣ := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
    exact ⟨(Equiv.ofBijective _ hbij).trans (Fintype.equivOfCardEq hcard)⟩
  have hEquiv : OutPair ≃ OutSub × (TernionRing F)ˣ :=
    (Equiv.sigmaFiberEquiv π).symm.trans
      ((Equiv.sigmaCongrRight fun M ↦ Classical.choice (hfib M)).trans (Equiv.sigmaEquivProd _ _))
  let _ : Fintype F := Fintype.ofFinite F
  have hUnits : Nat.card (TernionRing F)ˣ = (Nat.card F - 1) ^ 2 * Nat.card F := by
    rw [card_units_lowerTriangularSubring 2 F, Nat.card_eq_fintype_card (α := Fˣ),
      Nat.card_eq_fintype_card (α := F), Fintype.card_units]; simp
  rw [Nat.card_congr hEquiv, Nat.card_prod, card_isFreeCyclicSubmodule_isOutlier, hUnits]; ring

end OutlierFiniteField

/-! ### 2. Non-free cyclic submodules and order trichotomy -/

/-- The first canonical cyclic submodule `T(F)(E₁₁, 0)` of order `|F| ^ 2`. -/
@[expose] def ternionOrderQ2First (F : Type*) [Ring F] : TernionSub F :=
  cyclicSubmodule (mkLower2 (1 : F) 0 0) 0
theorem ternionOrderQ2First_def (F : Type*) [Ring F] :
    ternionOrderQ2First F = cyclicSubmodule (mkLower2 (1 : F) 0 0) 0 := rfl

/-- The `k`-parameterized canonical cyclic submodule `T(F)(k E₁₁, E₁₁)` of order `|F| ^ 2`. -/
@[expose] def ternionOrderQ2Param {F : Type*} [Ring F] (k : F) : TernionSub F :=
  cyclicSubmodule (mkLower2 k 0 0) (mkLower2 1 0 0)
theorem ternionOrderQ2Param_def {F : Type*} [Ring F] (k : F) :
    ternionOrderQ2Param k = cyclicSubmodule (mkLower2 k 0 0) (mkLower2 1 0 0) := rfl

section NonFreeField

variable {F : Type*} [Field F]

private noncomputable def bottomRowEquiv {p₂₁ p₂₂ r₂₁ r₂₂ : F}
    (h : p₂₁ ≠ 0 ∨ p₂₂ ≠ 0 ∨ r₂₁ ≠ 0 ∨ r₂₂ ≠ 0) :
    F ≃ cyclicSubmodule (mkLower2 0 p₂₁ p₂₂) (mkLower2 0 r₂₁ r₂₂) :=
  Equiv.ofBijective
    (fun c ↦ ⟨(mkLower2 0 (c * p₂₁) (c * p₂₂), mkLower2 0 (c * r₂₁) (c * r₂₂)),
      mem_cyclicSubmodule_iff.mpr ⟨mkLower2 0 0 c, by simp⟩⟩)
    ⟨fun c₁ c₂ heq ↦ by
      have hp := Prod.ext_iff.mp (congrArg Subtype.val heq)
      have hp' := mkLower2_inj.mp hp.1; have hr' := mkLower2_inj.mp hp.2
      exact h.elim (fun h ↦ mul_right_cancel₀ h hp'.2.1) fun h ↦
        h.elim (fun h ↦ mul_right_cancel₀ h hp'.2.2) fun h ↦
          h.elim (fun h ↦ mul_right_cancel₀ h hr'.2.1) fun h ↦ mul_right_cancel₀ h hr'.2.2,
     fun ⟨_, hx⟩ ↦ by
      obtain ⟨A, hA⟩ := mem_cyclicSubmodule_iff.mp hx
      exact ⟨A.1 1 1, Subtype.ext (by dsimp only; rw [← hA, eq_mkLower2 A]; simp)⟩⟩

private noncomputable def topDiagEquiv {a b : F} (h : a ≠ 0 ∨ b ≠ 0) :
    F × F ≃ cyclicSubmodule (mkLower2 a 0 0) (mkLower2 b 0 0) :=
  Equiv.ofBijective
    (fun uv ↦ ⟨(mkLower2 (uv.1 * a) (uv.2 * a) 0, mkLower2 (uv.1 * b) (uv.2 * b) 0),
      mem_cyclicSubmodule_iff.mpr ⟨mkLower2 uv.1 uv.2 0, by simp⟩⟩)
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ heq ↦ by
      have hp := Prod.ext_iff.mp (congrArg Subtype.val heq)
      rcases h with ha | hb
      · have hp' := mkLower2_inj.mp hp.1
        exact Prod.ext (mul_right_cancel₀ ha hp'.1) (mul_right_cancel₀ ha hp'.2.1)
      · have hr' := mkLower2_inj.mp hp.2
        exact Prod.ext (mul_right_cancel₀ hb hr'.1) (mul_right_cancel₀ hb hr'.2.1),
     fun ⟨_, hx⟩ ↦ by
      obtain ⟨A, hA⟩ := mem_cyclicSubmodule_iff.mp hx
      exact ⟨(A.1 0 0, A.1 1 0), Subtype.ext (by dsimp only; rw [← hA, eq_mkLower2 A]; simp)⟩⟩

private lemma ternionOrderQ2First_ne_param (k : F) :
    ternionOrderQ2First F ≠ ternionOrderQ2Param k := fun heq ↦ by
  obtain ⟨A, _, hAY⟩ := cyclicSubmodule_le_iff.mp heq.symm.le
  rw [mul_zero, ← mkLower2_zero, mkLower2_inj] at hAY; exact zero_ne_one hAY.1

private lemma ternionOrderQ2Param_injective :
    Function.Injective (ternionOrderQ2Param (F := F)) := fun k₁ k₂ heq ↦ by
  obtain ⟨A, hAX, hAY⟩ := cyclicSubmodule_le_iff.mp heq.le
  rw [eq_mkLower2 A, mkLower2_mul, mkLower2_inj] at hAX hAY
  have ha00 : A.1 0 0 = 1 := by simpa using hAY.1
  have hk := hAX.1; rw [ha00, one_mul] at hk; exact hk.symm

private lemma deg_four_cases_iff {p₁₁ p₂₁ r₁₁ r₂₁ : F} :
    ((p₁₁ ≠ 0 ∨ r₁₁ ≠ 0) ∧ p₁₁ * r₂₁ - p₂₁ * r₁₁ = 0) ↔
      (p₁₁ = 0 ∧ p₂₁ = 0 ∧ r₁₁ ≠ 0) ∨ (p₁₁ ≠ 0 ∧ p₂₁ = 0 ∧ r₂₁ = 0) ∨
      (p₁₁ ≠ 0 ∧ p₂₁ ≠ 0 ∧ r₁₁ = 0 ∧ r₂₁ = 0) ∨
      (p₁₁ ≠ 0 ∧ p₂₁ ≠ 0 ∧ r₂₁ ≠ 0 ∧ r₁₁ = p₁₁ * r₂₁ * p₂₁⁻¹) := by
  by_cases hp11 : p₁₁ = 0
  · subst hp11; simp [mul_eq_zero]; tauto
  · by_cases hp21 : p₂₁ = 0
    · subst hp21; simp [hp11, mul_eq_zero]
    · by_cases hr21 : r₂₁ = 0
      · subst hr21; simp [hp11, hp21, mul_eq_zero]
      · have hiff : p₁₁ * r₂₁ - p₂₁ * r₁₁ = 0 ↔ r₁₁ = p₁₁ * r₂₁ * p₂₁⁻¹ :=
          ⟨fun h ↦ by
            have h1 : p₂₁ * r₁₁ = p₁₁ * r₂₁ := by linear_combination -h
            calc r₁₁ = (p₂₁ * r₁₁) * p₂₁⁻¹ := by rw [mul_comm p₂₁, mul_inv_cancel_right₀ hp21]
              _ = p₁₁ * r₂₁ * p₂₁⁻¹ := by rw [h1],
           fun h ↦ by
            rw [h]; calc p₁₁ * r₂₁ - p₂₁ * (p₁₁ * r₂₁ * p₂₁⁻¹)
                = p₁₁ * r₂₁ - p₁₁ * r₂₁ * (p₂₁ * p₂₁⁻¹) := by ring
              _ = 0 := by rw [mul_inv_cancel₀ hp21]; ring⟩
        simp [hp11, hp21, hr21, hiff]

private lemma degPair_eq_first_or_param {p₁₁ p₂₁ r₁₁ r₂₁ : F}
    (htop : p₁₁ ≠ 0 ∨ r₁₁ ≠ 0) (hdet : p₁₁ * r₂₁ - p₂₁ * r₁₁ = 0) :
    cyclicSubmodule (mkLower2 p₁₁ p₂₁ 0) (mkLower2 r₁₁ r₂₁ 0) = ternionOrderQ2First F ∨
      ∃ k : F, cyclicSubmodule (mkLower2 p₁₁ p₂₁ 0) (mkLower2 r₁₁ r₂₁ 0) =
        ternionOrderQ2Param k := by
  by_cases hr11 : r₁₁ = 0
  · have hp11 : p₁₁ ≠ 0 := htop.resolve_right (not_not.mpr hr11)
    have hr21 : r₂₁ = 0 := (mul_eq_zero.mp (by linear_combination hdet + p₂₁ * hr11 :
      p₁₁ * r₂₁ = 0)).resolve_left hp11
    left; rw [hr11, hr21, mkLower2_zero, ternionOrderQ2First_def]
    exact cyclicSubmodule_eq_of_unit_mkLower2 hp11 p₂₁ one_ne_zero (by simp) (mul_zero _)
  · let k : F := p₁₁ * r₁₁⁻¹
    have hkr21 : r₂₁ * k = p₂₁ := by
      have h1 : p₂₁ * r₁₁ = p₁₁ * r₂₁ := by linear_combination -hdet
      dsimp [k]; calc r₂₁ * (p₁₁ * r₁₁⁻¹) = (p₁₁ * r₂₁) * r₁₁⁻¹ := by ring
        _ = (p₂₁ * r₁₁) * r₁₁⁻¹ := by rw [← h1]
        _ = p₂₁ := mul_inv_cancel_right₀ hr11 p₂₁
    refine Or.inr ⟨k, ?_⟩; rw [ternionOrderQ2Param_def]
    refine cyclicSubmodule_eq_of_unit_mkLower2 hr11 r₂₁ one_ne_zero ?_ (by simp)
    rw [mkLower2_mul, mkLower2_inj]
    exact ⟨by dsimp [k]; rw [mul_comm p₁₁, mul_inv_cancel_left₀ hr11], by simp [hkr21], by ring⟩

private lemma card_ternionOrderQ2First : Nat.card (ternionOrderQ2First F) = Nat.card F ^ 2 := by
  rw [ternionOrderQ2First_def, ← mkLower2_zero (R := F),
    ← Nat.card_congr (topDiagEquiv (Or.inl one_ne_zero)), Nat.card_prod, sq]
private lemma card_ternionOrderQ2Param (k : F) :
    Nat.card (ternionOrderQ2Param k) = Nat.card F ^ 2 := by
  rw [ternionOrderQ2Param_def,
    ← Nat.card_congr (topDiagEquiv (Or.inr one_ne_zero)), Nat.card_prod, sq]

private lemma card_degPair_eq_card_sq {p₁₁ p₂₁ r₁₁ r₂₁ : F}
    (htop : p₁₁ ≠ 0 ∨ r₁₁ ≠ 0) (hdet : p₁₁ * r₂₁ - p₂₁ * r₁₁ = 0) :
    Nat.card (cyclicSubmodule (mkLower2 p₁₁ p₂₁ 0) (mkLower2 r₁₁ r₂₁ 0)) = Nat.card F ^ 2 := by
  rcases degPair_eq_first_or_param htop hdet with hEq | ⟨k, hEq⟩
  · rw [hEq, card_ternionOrderQ2First]
  · rw [hEq, card_ternionOrderQ2Param]

private lemma subsingleton_cyclicSubmodule_zero :
    Subsingleton (cyclicSubmodule (0 : TernionRing F) 0) :=
  ⟨fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ Subtype.ext <| by
    obtain ⟨A, rfl⟩ := mem_cyclicSubmodule_iff.mp hx
    obtain ⟨B, rfl⟩ := mem_cyclicSubmodule_iff.mp hy; simp⟩

end NonFreeField

section NonFreeFiniteField

variable {F : Type*} [Field F] [Finite F]

private lemma card_lt_sq_lt_cube :
    1 < Nat.card F ∧ Nat.card F < Nat.card F ^ 2 ∧ Nat.card F ^ 2 < Nat.card F ^ 3 := by
  have hq : 2 ≤ Nat.card F := by
    let _ : Fintype F := Fintype.ofFinite F
    rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  exact ⟨by omega, by nlinarith, by
    calc Nat.card F ^ 2 = Nat.card F ^ 2 * 1 := (mul_one _).symm
      _ < Nat.card F ^ 2 * Nat.card F := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      _ = Nat.card F ^ 3 := by ring⟩

private lemma bot_zero_and_card_sq_of_not_free_top {P R : TernionRing F}
    (hnotfree : ¬ IsFreeCyclicSubmodule (cyclicSubmodule P R)) (htop : P.1 0 0 ≠ 0 ∨ R.1 0 0 ≠ 0) :
    P.1 1 1 = 0 ∧ R.1 1 1 = 0 ∧ P.1 0 0 * R.1 1 0 - P.1 1 0 * R.1 0 0 = 0 ∧
      Nat.card (cyclicSubmodule P R) = Nat.card F ^ 2 := by
  have hbot : ¬ (P.1 1 1 ≠ 0 ∨ R.1 1 1 ≠ 0) := fun hb ↦ hnotfree
    (IsUnimodularPair.isFreeCyclicSubmodule (by
      rw [eq_mkLower2 P, eq_mkLower2 R]; exact isUnimodularPair_mkLower2_iff.mpr ⟨htop, hb⟩))
  push Not at hbot
  have hP0 : P = mkLower2 (P.1 0 0) (P.1 1 0) 0 := by conv_lhs => rw [eq_mkLower2 P, hbot.1]
  have hR0 : R = mkLower2 (R.1 0 0) (R.1 1 0) 0 := by conv_lhs => rw [eq_mkLower2 R, hbot.2]
  have hdet : P.1 0 0 * R.1 1 0 - P.1 1 0 * R.1 0 0 = 0 := by
    by_contra hne
    have hfree' : IsFreeCyclicSubmodule
        (cyclicSubmodule (mkLower2 (P.1 0 0) (P.1 1 0) 0) (mkLower2 (R.1 0 0) (R.1 1 0) 0)) :=
      (isFreeCyclicSubmodule_iff_forall_mul_eq_zero _ _).mpr
        (not_isUnimodularPair_and_annihilator_eq_zero_iff.mpr ⟨rfl, rfl, hne⟩).2
    rw [← hP0, ← hR0] at hfree'; exact hnotfree hfree'
  exact ⟨hbot.1, hbot.2, hdet, by rw [hP0, hR0]; exact card_degPair_eq_card_sq htop hdet⟩

omit [Finite F] in private lemma card_eq_one_or_card_of_top_zero {P R : TernionRing F}
    (hP : P.1 0 0 = 0) (hR : R.1 0 0 = 0) :
    Nat.card (cyclicSubmodule P R) = 1 ∨ Nat.card (cyclicSubmodule P R) = Nat.card F := by
  have hPR : cyclicSubmodule P R =
      cyclicSubmodule (mkLower2 0 (P.1 1 0) (P.1 1 1)) (mkLower2 0 (R.1 1 0) (R.1 1 1)) := by
    conv_lhs => rw [eq_mkLower2 P, eq_mkLower2 R, hP, hR]
  rw [hPR]
  by_cases hzero : P.1 1 0 = 0 ∧ P.1 1 1 = 0 ∧ R.1 1 0 = 0 ∧ R.1 1 1 = 0
  · left; rw [hzero.1, hzero.2.1, hzero.2.2.1, hzero.2.2.2, mkLower2_zero]
    have _ := subsingleton_cyclicSubmodule_zero (F := F); exact Nat.card_unique
  · exact Or.inr (Nat.card_congr (bottomRowEquiv (by tauto))).symm

/-- **Order trichotomy for non-free cyclic submodules.** Over a finite field `F`, every non-free
cyclic submodule `M = cyclicSubmodule P R` has cardinality `1`, `Nat.card F`, or
`Nat.card F ^ 2`. -/
theorem not_isFreeCyclicSubmodule_card_trichotomy {M : TernionSub F}
    (hcyc : ∃ P R, M = cyclicSubmodule P R) (hnot : ¬ IsFreeCyclicSubmodule M) :
    Nat.card M = 1 ∨ Nat.card M = Nat.card F ∨ Nat.card M = Nat.card F ^ 2 := by
  obtain ⟨P, R, rfl⟩ := hcyc
  by_cases htop : P.1 0 0 ≠ 0 ∨ R.1 0 0 ≠ 0
  · exact Or.inr (Or.inr (bot_zero_and_card_sq_of_not_free_top hnot htop).2.2.2)
  · push Not at htop
    exact (card_eq_one_or_card_of_top_zero htop.1 htop.2).elim Or.inl (Or.inr ∘ Or.inl)

/-- A cyclic submodule `M` over a finite field `F` has cardinality `1` iff
`M = cyclicSubmodule 0 0`. -/
theorem card_cyclicSubmodule_eq_one_iff {M : TernionSub F}
    (hcyc : ∃ P R, M = cyclicSubmodule P R) :
    Nat.card M = 1 ↔ M = cyclicSubmodule 0 0 := by
  refine ⟨fun h1 ↦ ?_, fun hM ↦ by
    rw [hM]; have _ := subsingleton_cyclicSubmodule_zero (F := F); exact Nat.card_unique⟩
  obtain ⟨P, R, rfl⟩ := hcyc
  have _ : Finite (cyclicSubmodule P R) := by
    let _ : Fintype (TernionRing F × TernionRing F) := Fintype.ofFinite _; exact Subtype.finite
  let _ : Fintype (cyclicSubmodule P R) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff] at h1; obtain ⟨x₀, hx₀⟩ := h1
  have hpair := Prod.ext_iff.mp (congrArg Subtype.val ((hx₀ ⟨(P, R), self_mem_cyclicSubmodule P R⟩
    ).trans (hx₀ ⟨0, Submodule.zero_mem _⟩).symm))
  dsimp only [Prod.fst_zero, Prod.snd_zero] at hpair; rw [hpair.1, hpair.2]

/-- A cyclic submodule `M` over a finite field `F` has cardinality `Nat.card F` iff it is generated
by a nonzero pair of matrices whose first rows vanish. -/
theorem card_cyclicSubmodule_eq_card_iff {M : TernionSub F}
    (hcyc : ∃ P R, M = cyclicSubmodule P R) :
    Nat.card M = Nat.card F ↔
      ∃ p₂₁ p₂₂ r₂₁ r₂₂ : F, (p₂₁ ≠ 0 ∨ p₂₂ ≠ 0 ∨ r₂₁ ≠ 0 ∨ r₂₂ ≠ 0) ∧
        M = cyclicSubmodule (mkLower2 0 p₂₁ p₂₂) (mkLower2 0 r₂₁ r₂₂) := by
  obtain ⟨hq1, hq2, _⟩ := card_lt_sq_lt_cube (F := F)
  refine ⟨fun hcard ↦ ?_, fun ⟨p₂₁, p₂₂, r₂₁, r₂₂, hor, hM⟩ ↦ by
    rw [hM]; exact (Nat.card_congr (bottomRowEquiv hor)).symm⟩
  obtain ⟨P, R, rfl⟩ := hcyc
  have hnotfree : ¬ IsFreeCyclicSubmodule (cyclicSubmodule P R) := by
    rw [isFreeCyclicSubmodule_iff_card, hcard]; change Nat.card F ≠ Nat.card F ^ 3; omega
  have htop : ¬ (P.1 0 0 ≠ 0 ∨ R.1 0 0 ≠ 0) := fun ht ↦
    (ne_of_lt hq2) (hcard.symm.trans (bot_zero_and_card_sq_of_not_free_top hnotfree ht).2.2.2)
  push Not at htop
  refine ⟨P.1 1 0, P.1 1 1, R.1 1 0, R.1 1 1, ?_,
    by conv_lhs => rw [eq_mkLower2 P, eq_mkLower2 R, htop.1, htop.2]⟩
  by_contra hzero; push Not at hzero
  exact (ne_of_gt hq1) (hcard.symm.trans ((card_cyclicSubmodule_eq_one_iff ⟨P, R, rfl⟩).mpr (by
    rw [eq_mkLower2 P, eq_mkLower2 R, htop.1, htop.2, hzero.1, hzero.2.1, hzero.2.2.1,
      hzero.2.2.2, mkLower2_zero])))

private lemma degPair_of_card_eq_sq {P R : TernionRing F}
    (hcard : Nat.card (cyclicSubmodule P R) = Nat.card F ^ 2) :
    P.1 1 1 = 0 ∧ R.1 1 1 = 0 ∧ (P.1 0 0 ≠ 0 ∨ R.1 0 0 ≠ 0) ∧
      P.1 0 0 * R.1 1 0 - P.1 1 0 * R.1 0 0 = 0 := by
  obtain ⟨hq1, hq2, _⟩ := card_lt_sq_lt_cube (F := F)
  have hnotfree : ¬ IsFreeCyclicSubmodule (cyclicSubmodule P R) := by
    rw [isFreeCyclicSubmodule_iff_card, hcard]; change Nat.card F ^ 2 ≠ Nat.card F ^ 3; omega
  have htop : P.1 0 0 ≠ 0 ∨ R.1 0 0 ≠ 0 := by
    by_contra hnt; push Not at hnt
    rcases card_eq_one_or_card_of_top_zero hnt.1 hnt.2 with h1 | hq
    · exact (ne_of_gt (hq1.trans hq2)) (hcard.symm.trans h1)
    · exact (ne_of_gt hq2) (hcard.symm.trans hq)
  obtain ⟨hb1, hb2, hdet, _⟩ := bot_zero_and_card_sq_of_not_free_top hnotfree htop
  exact ⟨hb1, hb2, htop, hdet⟩

/-- Over a finite field `F`, `Nat.card (cyclicSubmodule P R) = Nat.card F ^ 2` holds iff `(P, R)`
belongs to one of the four explicit families of degenerate top-row pairs. -/
theorem card_cyclicSubmodule_eq_card_sq_iff (P R : TernionRing F) :
    Nat.card (cyclicSubmodule P R) = Nat.card F ^ 2 ↔
      (∃ r₁₁ r₂₁ : F, r₁₁ ≠ 0 ∧ P = 0 ∧ R = mkLower2 r₁₁ r₂₁ 0) ∨
      (∃ p₁₁ r₁₁ : F, p₁₁ ≠ 0 ∧ P = mkLower2 p₁₁ 0 0 ∧ R = mkLower2 r₁₁ 0 0) ∨
      (∃ p₁₁ p₂₁ : F, p₁₁ ≠ 0 ∧ p₂₁ ≠ 0 ∧ P = mkLower2 p₁₁ p₂₁ 0 ∧ R = 0) ∨
      (∃ p₁₁ p₂₁ r₂₁ : F, p₁₁ ≠ 0 ∧ p₂₁ ≠ 0 ∧ r₂₁ ≠ 0 ∧
        P = mkLower2 p₁₁ p₂₁ 0 ∧ R = mkLower2 (p₁₁ * r₂₁ * p₂₁⁻¹) r₂₁ 0) := by
  constructor
  · intro hcard
    obtain ⟨hp22, hr22, htop, hdet⟩ := degPair_of_card_eq_sq hcard
    have hP0 : P = mkLower2 (P.1 0 0) (P.1 1 0) 0 := by conv_lhs => rw [eq_mkLower2 P, hp22]
    have hR0 : R = mkLower2 (R.1 0 0) (R.1 1 0) 0 := by conv_lhs => rw [eq_mkLower2 R, hr22]
    rcases deg_four_cases_iff.mp ⟨htop, hdet⟩ with ⟨hp11, hp21, hr11⟩ |
      ⟨hp11, hp21, hr21⟩ | ⟨hp11, hp21, hr11, hr21⟩ | ⟨hp11, hp21, hr21, hr11_eq⟩
    · exact Or.inl ⟨R.1 0 0, R.1 1 0, hr11, hP0.trans (by rw [hp11, hp21, mkLower2_zero]), hR0⟩
    · exact Or.inr (Or.inl ⟨P.1 0 0, R.1 0 0, hp11,
        hP0.trans (by rw [hp21]), hR0.trans (by rw [hr21])⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨P.1 0 0, P.1 1 0, hp11, hp21, hP0,
        hR0.trans (by rw [hr11, hr21, mkLower2_zero])⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨P.1 0 0, P.1 1 0, R.1 1 0, hp11, hp21, hr21, hP0,
        hR0.trans (by rw [hr11_eq])⟩))
  · rintro (⟨r₁₁, r₂₁, hr11, rfl, rfl⟩ | ⟨p₁₁, r₁₁, hp11, rfl, rfl⟩ |
      ⟨p₁₁, p₂₁, hp11, hp21, rfl, rfl⟩ | ⟨p₁₁, p₂₁, r₂₁, hp11, hp21, hr21, rfl, rfl⟩)
    · rw [← mkLower2_zero (R := F)]; exact card_degPair_eq_card_sq (Or.inr hr11) (by ring)
    · exact card_degPair_eq_card_sq (Or.inl hp11) (by ring)
    · rw [← mkLower2_zero (R := F)]; exact card_degPair_eq_card_sq (Or.inl hp11) (by ring)
    · exact card_degPair_eq_card_sq (Or.inl hp11) (by
        calc p₁₁ * r₂₁ - p₂₁ * (p₁₁ * r₂₁ * p₂₁⁻¹)
            = p₁₁ * r₂₁ - p₁₁ * r₂₁ * (p₂₁ * p₂₁⁻¹) := by ring
          _ = 0 := by rw [mul_inv_cancel₀ hp21]; ring)

variable (F) in
/-- Explicit equivalence `Unit ⊕ F ≃` cyclic submodules of cardinality `Nat.card F ^ 2`. -/
noncomputable def ternionOrderQ2Equiv : Unit ⊕ F ≃
    {M : TernionSub F // (∃ P R, M = cyclicSubmodule P R) ∧ Nat.card M = Nat.card F ^ 2} :=
  Equiv.ofBijective (Sum.elim
      (fun _ ↦ ⟨ternionOrderQ2First F, ⟨⟨mkLower2 1 0 0, 0, rfl⟩, card_ternionOrderQ2First⟩⟩)
      (fun k ↦ ⟨ternionOrderQ2Param k, ⟨⟨mkLower2 k 0 0, mkLower2 1 0 0, rfl⟩,
        card_ternionOrderQ2Param k⟩⟩))
    ⟨by
      rintro (⟨⟩ | k₁) (⟨⟩ | k₂) h
      · rfl
      · exact False.elim (ternionOrderQ2First_ne_param k₂ (congrArg Subtype.val h))
      · exact False.elim (ternionOrderQ2First_ne_param k₁ (congrArg Subtype.val h).symm)
      · exact congrArg Sum.inr (ternionOrderQ2Param_injective (congrArg Subtype.val h)),
     by
      rintro ⟨M, ⟨P, R, hM⟩, hcard⟩
      obtain ⟨hp22, hr22, htop, hdet⟩ := degPair_of_card_eq_sq (hM ▸ hcard)
      have hP0 : P = mkLower2 (P.1 0 0) (P.1 1 0) 0 := by conv_lhs => rw [eq_mkLower2 P, hp22]
      have hR0 : R = mkLower2 (R.1 0 0) (R.1 1 0) 0 := by conv_lhs => rw [eq_mkLower2 R, hr22]
      rcases degPair_eq_first_or_param htop hdet with hEq | ⟨k, hEq⟩
      · exact ⟨Sum.inl (), Subtype.ext (by dsimp; rw [hM, hP0, hR0, hEq])⟩
      · exact ⟨Sum.inr k, Subtype.ext (by dsimp; rw [hM, hP0, hR0, hEq])⟩⟩
@[simp, grind =] theorem coe_ternionOrderQ2Equiv_inl :
    ((ternionOrderQ2Equiv F (Sum.inl ())) : TernionSub F) = ternionOrderQ2First F := by rfl
@[simp, grind =] theorem coe_ternionOrderQ2Equiv_inr (k : F) :
    ((ternionOrderQ2Equiv F (Sum.inr k)) : TernionSub F) = ternionOrderQ2Param k := by rfl

variable (F) in
/-- Over a finite field `F`, there are `Nat.card F + 1` cyclic submodules of order `|F| ^ 2`. -/
theorem card_cyclicSubmodule_order_card_sq :
    Nat.card {M : TernionSub F // (∃ P R, M = cyclicSubmodule P R) ∧ Nat.card M = Nat.card F ^ 2} =
      Nat.card F + 1 := by
  rw [← Nat.card_congr (ternionOrderQ2Equiv F), Nat.card_sum, Nat.card_unique, add_comm]
end NonFreeFiniteField

/-! ### 3. Order-`q` cyclic submodules: Jacobson and affine types -/

/-- A submodule `M` is a *Jacobson order-`q` cyclic submodule* (Type (a)) if
`Nat.card M = Nat.card F` and `M = cyclicSubmodule P R` with both generators in the Jacobson
radical. -/
@[expose] def IsTernionJacobsonOrderQSubmodule {F : Type*} [Ring F] (M : TernionSub F) : Prop :=
  Nat.card M = Nat.card F ∧ ∃ P R, P ∈ Ring.jacobson (TernionRing F) ∧
    R ∈ Ring.jacobson (TernionRing F) ∧ M = cyclicSubmodule P R
theorem isTernionJacobsonOrderQSubmodule_def {F : Type*} [Ring F] (M : TernionSub F) :
    IsTernionJacobsonOrderQSubmodule M = (Nat.card M = Nat.card F ∧
      ∃ P R, P ∈ Ring.jacobson (TernionRing F) ∧ R ∈ Ring.jacobson (TernionRing F) ∧
        M = cyclicSubmodule P R) := rfl
@[simp, grind =] theorem isTernionJacobsonOrderQSubmodule_iff {F : Type*} [Ring F]
    {M : TernionSub F} :
    IsTernionJacobsonOrderQSubmodule M ↔ Nat.card M = Nat.card F ∧
      ∃ P R, P ∈ Ring.jacobson (TernionRing F) ∧ R ∈ Ring.jacobson (TernionRing F) ∧
        M = cyclicSubmodule P R := Iff.rfl

/-- A submodule `M` is an *affine order-`q` cyclic submodule* (Type (b)) if
`Nat.card M = Nat.card F` and `M = cyclicSubmodule P R` with `P` or `R` outside the Jacobson
radical. -/
@[expose] def IsTernionAffineOrderQSubmodule {F : Type*} [Ring F] (M : TernionSub F) : Prop :=
  Nat.card M = Nat.card F ∧ ∃ P R, (P ∉ Ring.jacobson (TernionRing F) ∨
    R ∉ Ring.jacobson (TernionRing F)) ∧ M = cyclicSubmodule P R
theorem isTernionAffineOrderQSubmodule_def {F : Type*} [Ring F] (M : TernionSub F) :
    IsTernionAffineOrderQSubmodule M = (Nat.card M = Nat.card F ∧
      ∃ P R, (P ∉ Ring.jacobson (TernionRing F) ∨ R ∉ Ring.jacobson (TernionRing F)) ∧
        M = cyclicSubmodule P R) := rfl
@[simp, grind =] theorem isTernionAffineOrderQSubmodule_iff {F : Type*} [Ring F]
    {M : TernionSub F} :
    IsTernionAffineOrderQSubmodule M ↔ Nat.card M = Nat.card F ∧
      ∃ P R, (P ∉ Ring.jacobson (TernionRing F) ∨ R ∉ Ring.jacobson (TernionRing F)) ∧
        M = cyclicSubmodule P R := Iff.rfl

/-- Equivalence between `IsTernionJacobsonOrderQSubmodule` and universal Jacobson radical
membership of all elements of `M`. -/
theorem isTernionJacobsonOrderQSubmodule_iff_forall_mem {F : Type*} [Ring F] {M : TernionSub F} :
    IsTernionJacobsonOrderQSubmodule M ↔ (∃ P R, M = cyclicSubmodule P R) ∧
      Nat.card M = Nat.card F ∧
      ∀ p ∈ M, p.1 ∈ Ring.jacobson (TernionRing F) ∧ p.2 ∈ Ring.jacobson (TernionRing F) := by
  rw [isTernionJacobsonOrderQSubmodule_iff]
  refine ⟨fun ⟨hcard, P, R, hPJ, hRJ, hM⟩ ↦ ⟨⟨P, R, hM⟩, hcard, fun p hp ↦ ?_⟩,
    fun ⟨⟨P, R, hM⟩, hcard, hmem⟩ ↦ ?_⟩
  · rw [hM] at hp; obtain ⟨A, rfl⟩ := mem_cyclicSubmodule_iff.mp hp
    exact ⟨Ideal.mul_mem_left _ A hPJ, Ideal.mul_mem_left _ A hRJ⟩
  · obtain ⟨hPJ, hRJ⟩ := hmem (P, R) (hM ▸ self_mem_cyclicSubmodule P R)
    exact ⟨hcard, P, R, hPJ, hRJ, hM⟩

/-- Every cyclic submodule of cardinality `Nat.card F` satisfies exclusively
`IsTernionJacobsonOrderQSubmodule` or `IsTernionAffineOrderQSubmodule`. -/
theorem card_eq_card_iff_jacobson_xor_affine {F : Type*} [Ring F] {M : TernionSub F}
    (hcyc : ∃ P R, M = cyclicSubmodule P R) :
    (Nat.card M = Nat.card F ↔
      Xor (IsTernionJacobsonOrderQSubmodule M) (IsTernionAffineOrderQSubmodule M)) ∧
    ¬ (IsTernionJacobsonOrderQSubmodule M ∧ IsTernionAffineOrderQSubmodule M) := by
  have hnotboth : ¬ (IsTernionJacobsonOrderQSubmodule M ∧ IsTernionAffineOrderQSubmodule M) := by
    rintro ⟨hJ, _, P, R, hnotJ, hM⟩
    obtain ⟨_, _, hmem⟩ := isTernionJacobsonOrderQSubmodule_iff_forall_mem.mp hJ
    obtain ⟨hPJ, hRJ⟩ := hmem (P, R) (hM ▸ self_mem_cyclicSubmodule P R)
    exact hnotJ.elim (fun h ↦ h hPJ) (fun h ↦ h hRJ)
  refine ⟨⟨fun hcard ↦ ?_, fun hxor ↦ hxor.elim (fun h ↦ h.1.1) (fun h ↦ h.1.1)⟩, hnotboth⟩
  obtain ⟨P, R, hM⟩ := hcyc
  by_cases hJ : P ∈ Ring.jacobson (TernionRing F) ∧ R ∈ Ring.jacobson (TernionRing F)
  · have hJa : IsTernionJacobsonOrderQSubmodule M := ⟨hcard, P, R, hJ.1, hJ.2, hM⟩
    exact Or.inl ⟨hJa, fun hAf ↦ hnotboth ⟨hJa, hAf⟩⟩
  · have hAf : IsTernionAffineOrderQSubmodule M := ⟨hcard, P, R, by tauto, hM⟩
    exact Or.inr ⟨hAf, fun hJa ↦ hnotboth ⟨hJa, hAf⟩⟩

/-- The first canonical Jacobson order-`q` cyclic submodule `T(F)(E₂₁, 0)`. -/
@[expose] def ternionJacobsonFirst (F : Type*) [Ring F] : TernionSub F :=
  cyclicSubmodule (mkLower2 (0 : F) 1 0) 0
theorem ternionJacobsonFirst_def (F : Type*) [Ring F] :
    ternionJacobsonFirst F = cyclicSubmodule (mkLower2 (0 : F) 1 0) 0 := rfl

/-- The `k`-parameterized canonical Jacobson order-`q` cyclic submodule `T(F)(k E₂₁, E₂₁)`. -/
@[expose] def ternionJacobsonParam {F : Type*} [Ring F] (k : F) : TernionSub F :=
  cyclicSubmodule (mkLower2 0 k 0) (mkLower2 0 1 0)
theorem ternionJacobsonParam_def {F : Type*} [Ring F] (k : F) :
    ternionJacobsonParam k = cyclicSubmodule (mkLower2 0 k 0) (mkLower2 0 1 0) := rfl

/-- The first set of affine order-`q` cyclic submodules `{T(F)(p₂₁ E₂₁ + E₂₂, r₂₁ E₂₁)}`. -/
@[expose] def ternionAffineFirstSet (F : Type*) [Ring F] : Set (TernionSub F) :=
  {M | ∃ p₂₁ r₂₁ : F, M = cyclicSubmodule (mkLower2 0 p₂₁ 1) (mkLower2 0 r₂₁ 0)}
theorem ternionAffineFirstSet_def (F : Type*) [Ring F] :
    ternionAffineFirstSet F =
      {M | ∃ p₂₁ r₂₁ : F, M = cyclicSubmodule (mkLower2 0 p₂₁ 1) (mkLower2 0 r₂₁ 0)} := rfl
@[simp, grind =] theorem mem_ternionAffineFirstSet_iff {F : Type*} [Ring F] {M : TernionSub F} :
    M ∈ ternionAffineFirstSet F ↔
      ∃ p₂₁ r₂₁ : F, M = cyclicSubmodule (mkLower2 0 p₂₁ 1) (mkLower2 0 r₂₁ 0) := Iff.rfl

/-- The `k`-set of affine order-`q` cyclic submodules `{T(F)(p₂₁ E₂₁ + k E₂₂, r₂₁ E₂₁ + E₂₂)}`. -/
@[expose] def ternionAffineParamSet {F : Type*} [Ring F] (k : F) : Set (TernionSub F) :=
  {M | ∃ p₂₁ r₂₁ : F, M = cyclicSubmodule (mkLower2 0 p₂₁ k) (mkLower2 0 r₂₁ 1)}
theorem ternionAffineParamSet_def {F : Type*} [Ring F] (k : F) :
    ternionAffineParamSet k =
      {M | ∃ p₂₁ r₂₁ : F, M = cyclicSubmodule (mkLower2 0 p₂₁ k) (mkLower2 0 r₂₁ 1)} := rfl
@[simp, grind =] theorem mem_ternionAffineParamSet_iff {F : Type*} [Ring F] {k : F}
    {M : TernionSub F} :
    M ∈ ternionAffineParamSet k ↔
      ∃ p₂₁ r₂₁ : F, M = cyclicSubmodule (mkLower2 0 p₂₁ k) (mkLower2 0 r₂₁ 1) := Iff.rfl

section OrderQField

variable {F : Type*} [Field F]

/-- Over a field `F`, two bottom-row pairs with `(p₂₁, p₂₂, r₂₁, r₂₂) ≠ 0` generate the same cyclic
submodule iff they differ by a nonzero scalar `u : Fˣ`. -/
theorem cyclicSubmodule_bottomRow_eq_iff {p₂₁ p₂₂ r₂₁ r₂₂ s₂₁ s₂₂ t₂₁ t₂₂ : F}
    (hor : p₂₁ ≠ 0 ∨ p₂₂ ≠ 0 ∨ r₂₁ ≠ 0 ∨ r₂₂ ≠ 0) :
    cyclicSubmodule (mkLower2 0 s₂₁ s₂₂) (mkLower2 0 t₂₁ t₂₂) =
      cyclicSubmodule (mkLower2 0 p₂₁ p₂₂) (mkLower2 0 r₂₁ r₂₂) ↔
      ∃ u : Fˣ, s₂₁ = u * p₂₁ ∧ s₂₂ = u * p₂₂ ∧ t₂₁ = u * r₂₁ ∧ t₂₂ = u * r₂₂ := by
  constructor
  · intro heq
    obtain ⟨A, hAP, hAR⟩ := cyclicSubmodule_le_iff.mp heq.le
    obtain ⟨B, hBS, hBT⟩ := cyclicSubmodule_le_iff.mp heq.symm.le
    rw [eq_mkLower2 A, mkLower2_mul, mkLower2_inj] at hAP hAR
    rw [eq_mkLower2 B, mkLower2_mul, mkLower2_inj] at hBS hBT
    have ha11 : A.1 1 1 ≠ 0 := fun ha0 ↦ by
      have hs21 : s₂₁ = 0 := by linear_combination -hAP.2.1 + p₂₁ * ha0
      have hs22 : s₂₂ = 0 := by linear_combination -hAP.2.2 + p₂₂ * ha0
      have ht21 : t₂₁ = 0 := by linear_combination -hAR.2.1 + r₂₁ * ha0
      have ht22 : t₂₂ = 0 := by linear_combination -hAR.2.2 + r₂₂ * ha0
      rw [hs21, hs22] at hBS; rw [ht21, ht22] at hBT; simp only [mul_zero, add_zero] at hBS hBT
      exact hor.elim (fun h ↦ h hBS.2.1.symm) fun h ↦ h.elim (fun h ↦ h hBS.2.2.symm)
        fun h ↦ h.elim (fun h ↦ h hBT.2.1.symm) fun h ↦ h hBT.2.2.symm
    exact ⟨Units.mk0 (A.1 1 1) ha11, by simpa using hAP.2.1.symm, hAP.2.2.symm,
      by simpa using hAR.2.1.symm, hAR.2.2.symm⟩
  · rintro ⟨u, rfl, rfl, rfl, rfl⟩
    exact cyclicSubmodule_eq_of_unit_mkLower2 one_ne_zero 0 u.ne_zero (by simp) (by simp)

private lemma ternionJacobsonFirst_spec :
    IsTernionJacobsonOrderQSubmodule (ternionJacobsonFirst F) := by
  refine ⟨?_, mkLower2 0 1 0, 0, by simp, Submodule.zero_mem _, rfl⟩
  rw [ternionJacobsonFirst_def, ← mkLower2_zero (R := F)]
  exact (Nat.card_congr (bottomRowEquiv (Or.inl one_ne_zero))).symm
private lemma ternionJacobsonParam_spec (k : F) :
    IsTernionJacobsonOrderQSubmodule (ternionJacobsonParam k) :=
  ⟨(Nat.card_congr (bottomRowEquiv (Or.inr (Or.inr (Or.inl one_ne_zero))))).symm,
    mkLower2 0 k 0, mkLower2 0 1 0, by simp, by simp, rfl⟩
private lemma ternionJacobsonFirst_ne_param (k : F) :
    ternionJacobsonFirst F ≠ ternionJacobsonParam k := fun heq ↦ by
  rw [ternionJacobsonFirst_def, ternionJacobsonParam_def, ← mkLower2_zero] at heq
  obtain ⟨_, _, _, ht, _⟩ := (cyclicSubmodule_bottomRow_eq_iff (Or.inl one_ne_zero)).mp heq.symm
  simp at ht

variable (F) in
/-- Explicit equivalence `F × F ≃ ternionAffineFirstSet F` over any field `F`. -/
noncomputable def ternionAffineFirstEquiv : F × F ≃ ternionAffineFirstSet F :=
  Equiv.ofBijective (fun pr ↦ ⟨cyclicSubmodule (mkLower2 0 pr.1 1) (mkLower2 0 pr.2 0),
      pr.1, pr.2, rfl⟩)
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
      obtain ⟨u, hp, hu1, hr, _⟩ := (cyclicSubmodule_bottomRow_eq_iff
        (Or.inr (Or.inl one_ne_zero))).mp (congrArg Subtype.val h)
      have hu : (u : F) = 1 := by simpa using hu1.symm
      dsimp only at hp hr; rw [hu, one_mul] at hp hr; exact Prod.ext hp hr,
     fun ⟨_, p₂₁, r₂₁, hM⟩ ↦ ⟨(p₂₁, r₂₁), Subtype.ext hM.symm⟩⟩
@[simp, grind =] theorem coe_ternionAffineFirstEquiv_apply (pr : F × F) :
    ((ternionAffineFirstEquiv F pr) : TernionSub F) =
      cyclicSubmodule (mkLower2 0 pr.1 1) (mkLower2 0 pr.2 0) := by rfl

/-- Explicit equivalence `F × F ≃ ternionAffineParamSet k` over any field `F`. -/
noncomputable def ternionAffineParamEquiv (k : F) : F × F ≃ ternionAffineParamSet k :=
  Equiv.ofBijective (fun pr ↦ ⟨cyclicSubmodule (mkLower2 0 pr.1 k) (mkLower2 0 pr.2 1),
      pr.1, pr.2, rfl⟩)
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
      obtain ⟨u, hp, _, hr, hu1⟩ := (cyclicSubmodule_bottomRow_eq_iff
        (Or.inr (Or.inr (Or.inr one_ne_zero)))).mp (congrArg Subtype.val h)
      have hu : (u : F) = 1 := by simpa using hu1.symm
      dsimp only at hp hr; rw [hu, one_mul] at hp hr; exact Prod.ext hp hr,
     fun ⟨_, p₂₁, r₂₁, hM⟩ ↦ ⟨(p₂₁, r₂₁), Subtype.ext hM.symm⟩⟩
@[simp, grind =] theorem coe_ternionAffineParamEquiv_apply (k : F) (pr : F × F) :
    ((ternionAffineParamEquiv k pr) : TernionSub F) =
      cyclicSubmodule (mkLower2 0 pr.1 k) (mkLower2 0 pr.2 1) := by rfl

variable (F) in
/-- Over any field `F`, `ternionAffineFirstSet F` has cardinality `Nat.card F ^ 2`. -/
theorem card_ternionAffineFirstSet : Nat.card (ternionAffineFirstSet F) = Nat.card F ^ 2 := by
  rw [← Nat.card_congr (ternionAffineFirstEquiv F), Nat.card_prod, sq]
/-- Over any field `F`, `ternionAffineParamSet k` has cardinality `Nat.card F ^ 2`. -/
theorem card_ternionAffineParamSet (k : F) :
    Nat.card (ternionAffineParamSet k) = Nat.card F ^ 2 := by
  rw [← Nat.card_congr (ternionAffineParamEquiv k), Nat.card_prod, sq]
/-- `ternionAffineFirstSet F` and `ternionAffineParamSet k` are disjoint. -/
theorem disjoint_ternionAffineFirstSet_ternionAffineParamSet (k : F) :
    Disjoint (ternionAffineFirstSet F) (ternionAffineParamSet k) := by
  rw [Set.disjoint_left]; rintro M ⟨p₂₁, r₂₁, rfl⟩ ⟨s₂₁, t₂₁, heq⟩
  obtain ⟨_, _, _, _, ht⟩ := (cyclicSubmodule_bottomRow_eq_iff
    (Or.inr (Or.inl one_ne_zero))).mp heq.symm; simp at ht
/-- The `k`-sets `ternionAffineParamSet k` are pairwise disjoint across `k : F`. -/
theorem pairwise_disjoint_ternionAffineParamSet :
    Pairwise (Function.onFun Disjoint (ternionAffineParamSet (F := F))) := by
  intro k₁ k₂ hne; change Disjoint _ _; rw [Set.disjoint_left]
  rintro M ⟨p₁, r₁, rfl⟩ ⟨p₂, r₂, heq⟩
  obtain ⟨u, _, hk, _, hu1⟩ := (cyclicSubmodule_bottomRow_eq_iff
    (Or.inr (Or.inr (Or.inr one_ne_zero)))).mp heq.symm
  have hu : (u : F) = 1 := by simpa using hu1.symm
  rw [hu, one_mul] at hk; exact hne hk.symm
end OrderQField

section OrderQFiniteField

variable {F : Type*} [Field F] [Finite F]

/-- Over a finite field `F`, every cyclic submodule `M` of cardinality `Nat.card F` has exactly
`Nat.card F - 1` generating pairs. -/
theorem card_generators_of_card_cyclicSubmodule_eq_card {M : TernionSub F}
    (hcyc : ∃ P R, M = cyclicSubmodule P R) (hcard : Nat.card M = Nat.card F) :
    Nat.card {q : TernionRing F × TernionRing F // cyclicSubmodule q.1 q.2 = M} =
      Nat.card F - 1 := by
  classical
  obtain ⟨p₂₁, p₂₂, r₂₁, r₂₂, hor, rfl⟩ := (card_cyclicSubmodule_eq_card_iff hcyc).mp hcard
  let f : Fˣ → {q : TernionRing F × TernionRing F //
      cyclicSubmodule q.1 q.2 = cyclicSubmodule (mkLower2 0 p₂₁ p₂₂) (mkLower2 0 r₂₁ r₂₂)} :=
    fun u ↦ ⟨(mkLower2 0 (u * p₂₁) (u * p₂₂), mkLower2 0 (u * r₂₁) (u * r₂₂)),
      (cyclicSubmodule_bottomRow_eq_iff hor).mpr ⟨u, rfl, rfl, rfl, rfl⟩⟩
  have hbij : Function.Bijective f :=
    ⟨fun u₁ u₂ hu ↦ by
      have hp := Prod.ext_iff.mp (congrArg Subtype.val hu)
      have hp' := mkLower2_inj.mp hp.1; have hr' := mkLower2_inj.mp hp.2
      exact Units.ext <| hor.elim (fun h ↦ mul_right_cancel₀ h hp'.2.1) fun h ↦
        h.elim (fun h ↦ mul_right_cancel₀ h hp'.2.2) fun h ↦
          h.elim (fun h ↦ mul_right_cancel₀ h hr'.2.1) fun h ↦ mul_right_cancel₀ h hr'.2.2,
     fun ⟨⟨S, T⟩, hST⟩ ↦ by
      dsimp only at hST; obtain ⟨A, hAS, hAT⟩ := cyclicSubmodule_le_iff.mp hST.le
      have hS00 : S.1 0 0 = 0 := by rw [← hAS, eq_mkLower2 A, mkLower2_mul]; simp
      have hT00 : T.1 0 0 = 0 := by rw [← hAT, eq_mkLower2 A, mkLower2_mul]; simp
      have hSe : S = mkLower2 0 (S.1 1 0) (S.1 1 1) := by conv_lhs => rw [eq_mkLower2 S, hS00]
      have hTe : T = mkLower2 0 (T.1 1 0) (T.1 1 1) := by conv_lhs => rw [eq_mkLower2 T, hT00]
      rw [hSe, hTe] at hST
      obtain ⟨u, hs21, hs22, ht21, ht22⟩ := (cyclicSubmodule_bottomRow_eq_iff hor).mp hST
      exact ⟨u, Subtype.ext (Prod.ext (by dsimp [f]; rw [hSe, hs21, hs22])
        (by dsimp [f]; rw [hTe, ht21, ht22]))⟩⟩
  let _ : Fintype F := Fintype.ofFinite F
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card (α := Fˣ),
    Nat.card_eq_fintype_card (α := F), Fintype.card_units]

variable (F) in
/-- Explicit equivalence between `Unit ⊕ F` and the Jacobson order-`q` cyclic submodules. -/
noncomputable def ternionJacobsonOrderQEquiv :
    Unit ⊕ F ≃ {M : TernionSub F // IsTernionJacobsonOrderQSubmodule M} :=
  Equiv.ofBijective
    (Sum.elim (fun _ ↦ ⟨ternionJacobsonFirst F, ternionJacobsonFirst_spec⟩)
      (fun k ↦ ⟨ternionJacobsonParam k, ternionJacobsonParam_spec k⟩))
    ⟨by
      rintro (⟨⟩ | k₁) (⟨⟩ | k₂) h
      · rfl
      · exact False.elim (ternionJacobsonFirst_ne_param k₂ (congrArg Subtype.val h))
      · exact False.elim (ternionJacobsonFirst_ne_param k₁ (congrArg Subtype.val h).symm)
      · obtain ⟨u, hk, _, hu1, _⟩ := (cyclicSubmodule_bottomRow_eq_iff
          (Or.inr (Or.inr (Or.inl (one_ne_zero (α := F)))))).mp (congrArg Subtype.val h)
        have hu : (u : F) = 1 := by simpa using hu1.symm
        rw [hu, one_mul] at hk; exact congrArg Sum.inr hk,
     by
      rintro ⟨M, hM⟩
      obtain ⟨⟨P, R, hcyc⟩, hcard, hmem⟩ := isTernionJacobsonOrderQSubmodule_iff_forall_mem.mp hM
      obtain ⟨p₂₁, p₂₂, r₂₁, r₂₂, hor, hEq⟩ :=
        (card_cyclicSubmodule_eq_card_iff ⟨P, R, hcyc⟩).mp hcard
      obtain ⟨hPJ, hRJ⟩ := hmem (mkLower2 0 p₂₁ p₂₂, mkLower2 0 r₂₁ r₂₂)
        (hEq ▸ self_mem_cyclicSubmodule _ _)
      have hp22 : p₂₂ = 0 := (mem_jacobson_mkLower2_iff.mp hPJ).2
      have hr22 : r₂₂ = 0 := (mem_jacobson_mkLower2_iff.mp hRJ).2
      rw [hp22, hr22] at hor hEq
      by_cases hr21 : r₂₁ = 0
      · have hp21 : p₂₁ ≠ 0 := by rcases hor with h | h | h | h <;> simp_all
        refine ⟨Sum.inl (), Subtype.ext ?_⟩
        dsimp; rw [ternionJacobsonFirst_def, hEq, hr21, ← mkLower2_zero]
        exact (cyclicSubmodule_bottomRow_eq_iff (Or.inl hp21)).mpr ⟨Units.mk0 p₂₁⁻¹
          (inv_ne_zero hp21), (inv_mul_cancel₀ hp21).symm, by simp, by simp, by simp⟩
      · refine ⟨Sum.inr (r₂₁⁻¹ * p₂₁), Subtype.ext ?_⟩
        dsimp; rw [ternionJacobsonParam_def, hEq]
        exact (cyclicSubmodule_bottomRow_eq_iff (Or.inr (Or.inr (Or.inl hr21)))).mpr
          ⟨Units.mk0 r₂₁⁻¹ (inv_ne_zero hr21), rfl, by simp, (inv_mul_cancel₀ hr21).symm, by simp⟩⟩

@[simp, grind =] theorem coe_ternionJacobsonOrderQEquiv_inl :
    ((ternionJacobsonOrderQEquiv F (Sum.inl ())) : TernionSub F) = ternionJacobsonFirst F := by rfl
@[simp, grind =] theorem coe_ternionJacobsonOrderQEquiv_inr (k : F) :
    ((ternionJacobsonOrderQEquiv F (Sum.inr k)) : TernionSub F) = ternionJacobsonParam k := by rfl

variable (F) in
/-- Over a finite field `F`, there are `Nat.card F + 1` Jacobson order-`q` cyclic submodules. -/
theorem card_ternionJacobsonOrderQSubmodule :
    Nat.card {M : TernionSub F // IsTernionJacobsonOrderQSubmodule M} = Nat.card F + 1 := by
  rw [← Nat.card_congr (ternionJacobsonOrderQEquiv F), Nat.card_sum, Nat.card_unique, add_comm]

variable (F) in
/-- The set of affine order-`q` cyclic submodules equals `ternionAffineFirstSet F ∪ ⋃ k, ...`. -/
theorem setOf_isTernionAffineOrderQSubmodule_eq :
    {M : TernionSub F | IsTernionAffineOrderQSubmodule M} =
      ternionAffineFirstSet F ∪ ⋃ k : F, ternionAffineParamSet k := by
  ext M; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, mem_ternionAffineFirstSet_iff,
    mem_ternionAffineParamSet_iff]
  constructor
  · rintro ⟨hcard, P, R, hnotJ, hM⟩
    obtain ⟨p₂₁, p₂₂, r₂₁, r₂₂, hor, hEq⟩ := (card_cyclicSubmodule_eq_card_iff ⟨P, R, hM⟩).mp hcard
    have hbot : p₂₂ ≠ 0 ∨ r₂₂ ≠ 0 := by
      by_contra hzero; push Not at hzero
      exact (card_eq_card_iff_jacobson_xor_affine ⟨P, R, hM⟩).2 ⟨⟨hcard, mkLower2 0 p₂₁ 0,
        mkLower2 0 r₂₁ 0, by simp, by simp, by rw [hEq, hzero.1, hzero.2]⟩, hcard, P, R, hnotJ, hM⟩
    by_cases hr22 : r₂₂ = 0
    · have hp22 : p₂₂ ≠ 0 := hbot.resolve_right (not_not.mpr hr22)
      refine Or.inl ⟨p₂₂⁻¹ * p₂₁, p₂₂⁻¹ * r₂₁, ?_⟩; rw [hEq, hr22]
      exact ((cyclicSubmodule_bottomRow_eq_iff (Or.inr (Or.inl hp22))).mpr
        ⟨Units.mk0 p₂₂⁻¹ (inv_ne_zero hp22), rfl, (inv_mul_cancel₀ hp22).symm, rfl, by simp⟩).symm
    · exact Or.inr ⟨r₂₂⁻¹ * p₂₂, r₂₂⁻¹ * p₂₁, r₂₂⁻¹ * r₂₁, hEq.trans
        ((cyclicSubmodule_bottomRow_eq_iff hor).mpr ⟨Units.mk0 r₂₂⁻¹ (inv_ne_zero hr22),
          rfl, rfl, rfl, (inv_mul_cancel₀ hr22).symm⟩).symm⟩
  · rintro (⟨p₂₁, r₂₁, rfl⟩ | ⟨k, p₂₁, r₂₁, rfl⟩)
    · exact ⟨(Nat.card_congr (bottomRowEquiv (Or.inr (Or.inl one_ne_zero)))).symm,
        mkLower2 0 p₂₁ 1, mkLower2 0 r₂₁ 0, Or.inl (by simp), rfl⟩
    · exact ⟨(Nat.card_congr (bottomRowEquiv (Or.inr (Or.inr (Or.inr one_ne_zero))))).symm,
        mkLower2 0 p₂₁ k, mkLower2 0 r₂₁ 1, Or.inr (by simp), rfl⟩

variable (F) in
/-- Over a finite field `F`, there are `Nat.card F ^ 2 * (Nat.card F + 1)` affine order-`q` cyclic
submodules. -/
theorem card_ternionAffineOrderQSubmodule :
    Nat.card {M : TernionSub F // IsTernionAffineOrderQSubmodule M} =
      Nat.card F ^ 2 * (Nat.card F + 1) := by
  have hmem1 (pr : F × F) : IsTernionAffineOrderQSubmodule (ternionAffineFirstEquiv F pr).1 :=
    (Set.ext_iff.mp (setOf_isTernionAffineOrderQSubmodule_eq F) _).mpr
      (Or.inl (ternionAffineFirstEquiv F pr).2)
  have hmemk (k : F) (pr : F × F) :
      IsTernionAffineOrderQSubmodule (ternionAffineParamEquiv k pr).1 :=
    (Set.ext_iff.mp (setOf_isTernionAffineOrderQSubmodule_eq F) _).mpr
      (Or.inr (Set.mem_iUnion.mpr ⟨k, (ternionAffineParamEquiv k pr).2⟩))
  let f : (Unit ⊕ F) × (F × F) → {M : TernionSub F // IsTernionAffineOrderQSubmodule M}
    | (Sum.inl (), pr) => ⟨(ternionAffineFirstEquiv F pr).1, hmem1 pr⟩
    | (Sum.inr k, pr) => ⟨(ternionAffineParamEquiv k pr).1, hmemk k pr⟩
  have hbij : Function.Bijective f :=
    ⟨by
      rintro (⟨⟨⟩ | k₁, pr₁⟩) (⟨⟨⟩ | k₂, pr₂⟩) h <;>
        (have hval := congrArg Subtype.val h; dsimp [f] at hval)
      · exact Prod.ext rfl ((ternionAffineFirstEquiv F).injective (Subtype.ext hval))
      · exact False.elim (Set.disjoint_left.mp (disjoint_ternionAffineFirstSet_ternionAffineParamSet
          k₂) (ternionAffineFirstEquiv F pr₁).2 (hval ▸ (ternionAffineParamEquiv k₂ pr₂).2))
      · exact False.elim (Set.disjoint_left.mp (disjoint_ternionAffineFirstSet_ternionAffineParamSet
          k₁) (hval ▸ (ternionAffineFirstEquiv F pr₂).2) (ternionAffineParamEquiv k₁ pr₁).2)
      · by_cases hk : k₁ = k₂
        · subst hk; exact Prod.ext rfl ((ternionAffineParamEquiv k₁).injective (Subtype.ext hval))
        · exact False.elim (Set.disjoint_left.mp (pairwise_disjoint_ternionAffineParamSet hk)
            (ternionAffineParamEquiv k₁ pr₁).2 (hval ▸ (ternionAffineParamEquiv k₂ pr₂).2)),
     fun ⟨M, hM⟩ ↦ by
      have hm : M ∈ {N | IsTernionAffineOrderQSubmodule N} := hM
      rw [setOf_isTernionAffineOrderQSubmodule_eq] at hm
      rcases hm with h1 | hk
      · obtain ⟨pr, hpr⟩ := (ternionAffineFirstEquiv F).surjective ⟨M, h1⟩
        exact ⟨(Sum.inl (), pr), Subtype.ext (by dsimp [f]; exact congrArg Subtype.val hpr)⟩
      · obtain ⟨k, hk'⟩ := Set.mem_iUnion.mp hk
        obtain ⟨pr, hpr⟩ := (ternionAffineParamEquiv k).surjective ⟨M, hk'⟩
        exact ⟨(Sum.inr k, pr), Subtype.ext (by dsimp [f]; exact congrArg Subtype.val hpr)⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_prod, Nat.card_sum, Nat.card_unique,
    Nat.card_prod]; ring

/-! ### 4. Outlier-avoidance characterization of affine order-`q` submodules -/

/-- Every Jacobson order-`q` cyclic submodule `M` is contained in every non-unimodular free cyclic
submodule `N`. -/
theorem IsTernionJacobsonOrderQSubmodule.le_of_isFreeCyclicSubmodule_not_unimodular
    {M N : TernionSub F} (hM : IsTernionJacobsonOrderQSubmodule M) (hfree : IsFreeCyclicSubmodule N)
    (hnot : ∃ X Y, ¬ IsUnimodularPair X Y ∧ N = cyclicSubmodule X Y) : M ≤ N := by
  obtain ⟨X, Y, hnotXY, rfl⟩ := hnot
  obtain ⟨⟨P, R, hcyc⟩, hcard, hmem⟩ := isTernionJacobsonOrderQSubmodule_iff_forall_mem.mp hM
  obtain ⟨p₂₁, p₂₂, r₂₁, r₂₂, _, hEq⟩ := (card_cyclicSubmodule_eq_card_iff ⟨P, R, hcyc⟩).mp hcard
  obtain ⟨hPJ, hRJ⟩ := hmem (mkLower2 0 p₂₁ p₂₂, mkLower2 0 r₂₁ r₂₂)
    (hEq ▸ self_mem_cyclicSubmodule _ _)
  have hp22 : p₂₂ = 0 := (mem_jacobson_mkLower2_iff.mp hPJ).2
  have hr22 : r₂₂ = 0 := (mem_jacobson_mkLower2_iff.mp hRJ).2
  obtain ⟨hXe, hYe, hdet⟩ := nonUnimodular_free_bot_zero hnotXY hfree
  let d := X.1 0 0 * Y.1 1 0 - X.1 1 0 * Y.1 0 0
  rw [hEq, hp22, hr22, hXe, hYe, cyclicSubmodule_le_iff]
  refine ⟨mkLower2 0 ((p₂₁ * Y.1 1 0 - r₂₁ * X.1 1 0) * d⁻¹)
    ((X.1 0 0 * r₂₁ - Y.1 0 0 * p₂₁) * d⁻¹), ?_, ?_⟩ <;>
    (rw [mkLower2_mul, mkLower2_inj]; refine ⟨by ring, ?_, by ring⟩)
  · calc _ = p₂₁ * (d * d⁻¹) := by dsimp [d]; ring
      _ = p₂₁ := by rw [mul_inv_cancel₀ hdet, mul_one]
  · calc _ = r₂₁ * (d * d⁻¹) := by dsimp [d]; ring
      _ = r₂₁ := by rw [mul_inv_cancel₀ hdet, mul_one]

/-- **Outlier-avoidance characterization of affine order-`q` submodules.** Over a finite field `F`,
`IsTernionAffineOrderQSubmodule M` holds iff `M` is a non-free cyclic submodule not contained in any
free cyclic submodule generated by an outlier. -/
theorem isTernionAffineOrderQSubmodule_iff_not_le_outlier {M : TernionSub F} :
    IsTernionAffineOrderQSubmodule M ↔ (∃ P R, M = cyclicSubmodule P R) ∧ ¬ IsFreeCyclicSubmodule M
      ∧ ∀ N, IsFreeCyclicSubmodule N → (∃ X Y, IsOutlier X Y ∧ N = cyclicSubmodule X Y) →
        ¬ (M ≤ N) := by
  obtain ⟨_, _, hq3⟩ := card_lt_sq_lt_cube (F := F)
  refine ⟨fun hAf ↦ ?_, fun ⟨hcyc, hnotfree, hnotle⟩ ↦ ?_⟩
  · have hmem_set : M ∈ ternionAffineFirstSet F ∪ ⋃ k : F, ternionAffineParamSet k := by
      rw [← setOf_isTernionAffineOrderQSubmodule_eq]; exact hAf
    obtain ⟨hcard, P, R, _, hM⟩ := hAf
    have hnotfree : ¬ IsFreeCyclicSubmodule M := by
      rw [hM, isFreeCyclicSubmodule_iff_card]
      have hcard' : Nat.card (cyclicSubmodule P R) = Nat.card F := hM ▸ hcard
      rw [hcard']; change Nat.card F ≠ Nat.card F ^ 3; omega
    refine ⟨⟨P, R, hM⟩, hnotfree, fun N hfreeN ⟨X, Y, hout, hN⟩ hle ↦ ?_⟩
    obtain ⟨hXe, hYe, _⟩ := nonUnimodular_free_bot_zero hout.not_isUnimodularPair (hN ▸ hfreeN)
    simp only [Set.mem_union, Set.mem_iUnion, mem_ternionAffineFirstSet_iff,
      mem_ternionAffineParamSet_iff] at hmem_set
    rcases hmem_set with ⟨p₂₁, r₂₁, rfl⟩ | ⟨k, p₂₁, r₂₁, rfl⟩ <;>
      (rw [hN, hXe, hYe, cyclicSubmodule_le_iff] at hle; obtain ⟨A, hAX, hAY⟩ := hle)
    · rw [eq_mkLower2 A, mkLower2_mul, mkLower2_inj] at hAX
      exact zero_ne_one (by simpa using hAX.2.2 : (0 : F) = 1)
    · rw [eq_mkLower2 A, mkLower2_mul, mkLower2_inj] at hAY
      exact zero_ne_one (by simpa using hAY.2.2 : (0 : F) = 1)
  · rcases not_isFreeCyclicSubmodule_card_trichotomy hcyc hnotfree with h1 | hq | hq2_card
    · obtain ⟨hfree1, hout1⟩ := ternionOutlierFirst_isFree_and_outlier (F := F)
      exact False.elim (hnotle (ternionOutlierFirst F) hfree1 hout1 (by
        rw [(card_cyclicSubmodule_eq_one_iff hcyc).mp h1, ternionOutlierFirst_def,
          cyclicSubmodule_le_iff]; exact ⟨0, by simp, by simp⟩))
    · rcases ((card_eq_card_iff_jacobson_xor_affine hcyc).1.mp hq) with ⟨hJa, _⟩ | ⟨hAf, _⟩
      · obtain ⟨hfree1, X, Y, hout1, h1⟩ := ternionOutlierFirst_isFree_and_outlier (F := F)
        exact False.elim (hnotle (ternionOutlierFirst F) hfree1 ⟨X, Y, hout1, h1⟩
          (hJa.le_of_isFreeCyclicSubmodule_not_unimodular hfree1
            ⟨X, Y, hout1.not_isUnimodularPair, h1⟩))
      · exact hAf
    · exfalso; obtain ⟨⟨⟩ | k, hs⟩ := (ternionOrderQ2Equiv F).surjective ⟨M, hcyc, hq2_card⟩
      · have hval : M = (ternionOrderQ2Equiv F (Sum.inl ())).1 := (congrArg Subtype.val hs).symm
        obtain ⟨hfree1, hout1⟩ := ternionOutlierFirst_isFree_and_outlier (F := F)
        refine hnotle (ternionOutlierFirst F) hfree1 hout1 ?_
        rw [hval, coe_ternionOrderQ2Equiv_inl, ternionOrderQ2First_def, ternionOutlierFirst_def,
          cyclicSubmodule_le_iff]; exact ⟨mkLower2 1 0 0, by simp, by simp⟩
      · have hval : M = (ternionOrderQ2Equiv F (Sum.inr k)).1 := (congrArg Subtype.val hs).symm
        obtain ⟨hfreek, houtk⟩ := ternionOutlierParam_isFree_and_outlier (F := F) k
        refine hnotle (ternionOutlierParam k) hfreek houtk ?_
        rw [hval, coe_ternionOrderQ2Equiv_inr, ternionOrderQ2Param_def, ternionOutlierParam_def,
          cyclicSubmodule_le_iff]; exact ⟨mkLower2 1 0 0, by simp, by simp⟩
end OrderQFiniteField

/-! ### 5. Canonical `q + 1` partition of `ℙ(T(q))` and exclusive containment -/

/-- The first canonical point set of `ℙ(T(F))`. -/
@[expose] def ternionProjLineFirstSet (F : Type*) [Ring F] : Set (TernionProj F) :=
  {P | (∃ y₁₁ y₂₁ : F, P.1 = cyclicSubmodule 1 (mkLower2 y₁₁ y₂₁ 0)) ∨
    ∃ x₂₁ : F, P.1 = cyclicSubmodule (mkLower2 0 x₂₁ 1) (mkLower2 1 0 0)}
theorem ternionProjLineFirstSet_def (F : Type*) [Ring F] : ternionProjLineFirstSet F =
    {P | (∃ y₁₁ y₂₁ : F, P.1 = cyclicSubmodule 1 (mkLower2 y₁₁ y₂₁ 0)) ∨
      ∃ x₂₁ : F, P.1 = cyclicSubmodule (mkLower2 0 x₂₁ 1) (mkLower2 1 0 0)} := rfl
@[simp, grind =] theorem mem_ternionProjLineFirstSet_iff {F : Type*} [Ring F] {P : TernionProj F} :
    P ∈ ternionProjLineFirstSet F ↔ (∃ y₁₁ y₂₁ : F, P.1 = cyclicSubmodule 1 (mkLower2 y₁₁ y₂₁ 0)) ∨
      ∃ x₂₁ : F, P.1 = cyclicSubmodule (mkLower2 0 x₂₁ 1) (mkLower2 1 0 0) := Iff.rfl

/-- The `k`-parameterized canonical point set of `ℙ(T(F))`. -/
@[expose] def ternionProjLineParamSet {F : Type*} [Ring F] (k : F) : Set (TernionProj F) :=
  {P | (∃ x₁₁ x₂₁ : F, P.1 = cyclicSubmodule (mkLower2 x₁₁ x₂₁ k) 1) ∨
    ∃ y₂₁ : F, P.1 = cyclicSubmodule (mkLower2 1 0 k) (mkLower2 0 y₂₁ 1)}
theorem ternionProjLineParamSet_def {F : Type*} [Ring F] (k : F) : ternionProjLineParamSet k =
    {P | (∃ x₁₁ x₂₁ : F, P.1 = cyclicSubmodule (mkLower2 x₁₁ x₂₁ k) 1) ∨
      ∃ y₂₁ : F, P.1 = cyclicSubmodule (mkLower2 1 0 k) (mkLower2 0 y₂₁ 1)} := rfl
@[simp, grind =] theorem mem_ternionProjLineParamSet_iff {F : Type*} [Ring F] {k : F}
    {P : TernionProj F} : P ∈ ternionProjLineParamSet k ↔
      (∃ x₁₁ x₂₁ : F, P.1 = cyclicSubmodule (mkLower2 x₁₁ x₂₁ k) 1) ∨
        ∃ y₂₁ : F, P.1 = cyclicSubmodule (mkLower2 1 0 k) (mkLower2 0 y₂₁ 1) := Iff.rfl

/-- Relation on `ℙ(T(F))` stating that two points belong to the same canonical point set. -/
@[expose] def TernionSamePointSet {F : Type*} [Ring F] (P Q : TernionProj F) : Prop :=
  (P ∈ ternionProjLineFirstSet F ∧ Q ∈ ternionProjLineFirstSet F) ∨
    ∃ k : F, P ∈ ternionProjLineParamSet k ∧ Q ∈ ternionProjLineParamSet k
theorem ternionSamePointSet_def {F : Type*} [Ring F] (P Q : TernionProj F) :
    TernionSamePointSet P Q = ((P ∈ ternionProjLineFirstSet F ∧ Q ∈ ternionProjLineFirstSet F) ∨
      ∃ k : F, P ∈ ternionProjLineParamSet k ∧ Q ∈ ternionProjLineParamSet k) := rfl
@[simp, grind =] theorem ternionSamePointSet_iff {F : Type*} [Ring F] {P Q : TernionProj F} :
    TernionSamePointSet P Q ↔ (P ∈ ternionProjLineFirstSet F ∧ Q ∈ ternionProjLineFirstSet F) ∨
      ∃ k : F, P ∈ ternionProjLineParamSet k ∧ Q ∈ ternionProjLineParamSet k := Iff.rfl

/-- Canonical representative predicate from Theorem 2 on a pair `(X, Y)` in `TernionRing F`. -/
@[expose] def IsTernionCanonicalUnimodularPair {F : Type*} [Ring F] (X Y : TernionRing F) : Prop :=
  (∃ y₁₁ y₂₁ : F, X = 1 ∧ Y = mkLower2 y₁₁ y₂₁ 0) ∨
  (∃ x₂₁ : F, X = mkLower2 0 x₂₁ 1 ∧ Y = mkLower2 1 0 0) ∨
  (∃ x₁₁ x₂₁ k : F, X = mkLower2 x₁₁ x₂₁ k ∧ Y = 1) ∨
  (∃ y₂₁ k : F, X = mkLower2 1 0 k ∧ Y = mkLower2 0 y₂₁ 1)
theorem isTernionCanonicalUnimodularPair_def {F : Type*} [Ring F] (X Y : TernionRing F) :
    IsTernionCanonicalUnimodularPair X Y = ((∃ y₁₁ y₂₁ : F, X = 1 ∧ Y = mkLower2 y₁₁ y₂₁ 0) ∨
      (∃ x₂₁ : F, X = mkLower2 0 x₂₁ 1 ∧ Y = mkLower2 1 0 0) ∨
      (∃ x₁₁ x₂₁ k : F, X = mkLower2 x₁₁ x₂₁ k ∧ Y = 1) ∨
      (∃ y₂₁ k : F, X = mkLower2 1 0 k ∧ Y = mkLower2 0 y₂₁ 1)) := rfl
@[simp, grind =] theorem isTernionCanonicalUnimodularPair_iff {F : Type*} [Ring F]
    {X Y : TernionRing F} : IsTernionCanonicalUnimodularPair X Y ↔
      (∃ y₁₁ y₂₁ : F, X = 1 ∧ Y = mkLower2 y₁₁ y₂₁ 0) ∨
      (∃ x₂₁ : F, X = mkLower2 0 x₂₁ 1 ∧ Y = mkLower2 1 0 0) ∨
      (∃ x₁₁ x₂₁ k : F, X = mkLower2 x₁₁ x₂₁ k ∧ Y = 1) ∨
      (∃ y₂₁ k : F, X = mkLower2 1 0 k ∧ Y = mkLower2 0 y₂₁ 1) := Iff.rfl
section ProjLineField

variable {F : Type*} [Field F]

private lemma unimod_first_inl (y₁₁ y₂₁ : F) :
    IsUnimodularPair (1 : TernionRing F) (mkLower2 y₁₁ y₂₁ 0) := by
  rw [← mkLower2_one, isUnimodularPair_mkLower2_iff]; exact ⟨Or.inl one_ne_zero, Or.inl one_ne_zero⟩
private lemma unimod_first_inr (x₂₁ : F) :
    IsUnimodularPair (mkLower2 (0 : F) x₂₁ 1) (mkLower2 1 0 0) :=
  isUnimodularPair_mkLower2_iff.mpr ⟨Or.inr one_ne_zero, Or.inl one_ne_zero⟩
private lemma unimod_param_inl (k x₁₁ x₂₁ : F) :
    IsUnimodularPair (mkLower2 x₁₁ x₂₁ k) (1 : TernionRing F) := by
  rw [← mkLower2_one, isUnimodularPair_mkLower2_iff]; exact ⟨Or.inr one_ne_zero, Or.inr one_ne_zero⟩
private lemma unimod_param_inr (k y₂₁ : F) :
    IsUnimodularPair (mkLower2 (1 : F) 0 k) (mkLower2 0 y₂₁ 1) :=
  isUnimodularPair_mkLower2_iff.mpr ⟨Or.inl one_ne_zero, Or.inr one_ne_zero⟩

private lemma mkPoint_mem_firstSet_iff {X Y : TernionRing F} (hXY : IsUnimodularPair X Y) :
    LowerTriangularProjectiveLine.mkPoint hXY ∈ ternionProjLineFirstSet F ↔ Y.1 1 1 = 0 := by
  rw [mem_ternionProjLineFirstSet_iff, LowerTriangularProjectiveLine.coe_mkPoint]
  refine ⟨?_, fun hy11 ↦ ?_⟩
  · rintro (⟨y₁₁, y₂₁, heq⟩ | ⟨x₂₁, heq⟩) <;>
      { obtain ⟨_, _, huY⟩ := diag_proportional_of_cyclicSubmodule_eq heq.symm 1; simpa using huY }
  · have hpair : IsUnimodularPair (mkLower2 (X.1 0 0) (X.1 1 0) (X.1 1 1))
        (mkLower2 (Y.1 0 0) (Y.1 1 0) (Y.1 1 1)) := by
      rw [← eq_mkLower2 X, ← eq_mkLower2 Y]; exact hXY
    obtain ⟨htop, hbot⟩ := isUnimodularPair_mkLower2_iff.mp hpair
    have hx11 : X.1 1 1 ≠ 0 := hbot.resolve_right (not_not.mpr hy11)
    by_cases hx00 : X.1 0 0 = 0
    · have hy00 : Y.1 0 0 ≠ 0 := htop.resolve_left (not_not.mpr hx00)
      refine Or.inr ⟨(X.1 1 1)⁻¹ * X.1 1 0, cyclicSubmodule_eq_of_unit_mkLower2 hy00 (Y.1 1 0)
        hx11 ?_ (by rw [mkLower2_mul]; conv_rhs => rw [eq_mkLower2 Y, hy11]
                    simp)⟩
      conv_rhs => rw [eq_mkLower2 X, hx00]
      rw [mkLower2_mul, mkLower2_inj]
      exact ⟨by ring, by rw [mul_zero, zero_add, mul_inv_cancel_left₀ hx11], mul_one _⟩
    · let y₁₁ := (X.1 0 0)⁻¹ * Y.1 0 0
      refine Or.inl ⟨y₁₁, (X.1 1 1)⁻¹ * (Y.1 1 0 - X.1 1 0 * y₁₁),
        cyclicSubmodule_eq_of_unit_mkLower2 hx00 (X.1 1 0) hx11
          (by rw [mul_one, ← eq_mkLower2 X]) ?_⟩
      conv_rhs => rw [eq_mkLower2 Y, hy11]
      rw [mkLower2_mul, mkLower2_inj]
      exact ⟨mul_inv_cancel_left₀ hx00 _, by rw [mul_inv_cancel_left₀ hx11]; ring, by ring⟩

private lemma mkPoint_mem_paramSet_iff {X Y : TernionRing F} (hXY : IsUnimodularPair X Y) (k : F) :
    LowerTriangularProjectiveLine.mkPoint hXY ∈ ternionProjLineParamSet k ↔
      Y.1 1 1 ≠ 0 ∧ X.1 1 1 = k * Y.1 1 1 := by
  rw [mem_ternionProjLineParamSet_iff, LowerTriangularProjectiveLine.coe_mkPoint]
  refine ⟨?_, fun ⟨hy11, hxk⟩ ↦ ?_⟩
  · rintro (⟨x₁₁, x₂₁, heq⟩ | ⟨y₂₁, heq⟩) <;>
      (obtain ⟨u, huX, huY⟩ := diag_proportional_of_cyclicSubmodule_eq heq.symm 1
       have hy : Y.1 1 1 = u := by simpa [← mkLower2_one] using huY
       have hx : X.1 1 1 = u * k := by simpa using huX
       exact ⟨hy ▸ u.ne_zero, by rw [hx, hy, mul_comm]⟩)
  · have hpair : IsUnimodularPair (mkLower2 (X.1 0 0) (X.1 1 0) (X.1 1 1))
        (mkLower2 (Y.1 0 0) (Y.1 1 0) (Y.1 1 1)) := by
      rw [← eq_mkLower2 X, ← eq_mkLower2 Y]; exact hXY
    obtain ⟨htop, _⟩ := isUnimodularPair_mkLower2_iff.mp hpair
    by_cases hy00 : Y.1 0 0 = 0
    · have hx00 : X.1 0 0 ≠ 0 := htop.resolve_right (not_not.mpr hy00)
      refine Or.inr ⟨(Y.1 1 1)⁻¹ * Y.1 1 0, cyclicSubmodule_eq_of_unit_mkLower2 hx00 (X.1 1 0)
        hy11 ?_ ?_⟩
      · conv_rhs => rw [eq_mkLower2 X]
        rw [mkLower2_mul, mkLower2_inj]; exact ⟨mul_one _, by ring, by rw [mul_comm, hxk]⟩
      · conv_rhs => rw [eq_mkLower2 Y, hy00]
        rw [mkLower2_mul, mkLower2_inj]
        exact ⟨by ring, by rw [mul_zero, zero_add, mul_inv_cancel_left₀ hy11], mul_one _⟩
    · let x₁₁ := (Y.1 0 0)⁻¹ * X.1 0 0
      refine Or.inl ⟨x₁₁, (Y.1 1 1)⁻¹ * (X.1 1 0 - Y.1 1 0 * x₁₁),
        cyclicSubmodule_eq_of_unit_mkLower2 hy00 (Y.1 1 0) hy11 ?_
          (by rw [mul_one, ← eq_mkLower2 Y])⟩
      conv_rhs => rw [eq_mkLower2 X]
      rw [mkLower2_mul, mkLower2_inj]
      exact ⟨mul_inv_cancel_left₀ hy00 _, by rw [mul_inv_cancel_left₀ hy11]; ring,
        by rw [mul_comm, hxk]⟩

variable (F) in
/-- Explicit equivalence `(F × F) ⊕ F ≃ ternionProjLineFirstSet F` over any field `F`. -/
noncomputable def ternionProjLineFirstEquiv : (F × F) ⊕ F ≃ ternionProjLineFirstSet F :=
  Equiv.ofBijective
    (Sum.elim (fun y ↦ ⟨LowerTriangularProjectiveLine.mkPoint (unimod_first_inl y.1 y.2),
        Or.inl ⟨y.1, y.2, rfl⟩⟩)
      (fun x₂₁ ↦ ⟨LowerTriangularProjectiveLine.mkPoint (unimod_first_inr x₂₁),
        Or.inr ⟨x₂₁, rfl⟩⟩))
    ⟨by
      rintro (⟨y₁, y₂⟩ | x₁) (⟨y₁', y₂'⟩ | x₂) h
      · obtain ⟨u, hu1, huY⟩ := (cyclicSubmodule_eq_iff_of_isUnimodularPair
          (unimod_first_inl y₁' y₂')).mp (congrArg (fun x ↦ x.1.1) h)
        rw [mul_one] at hu1; rw [← hu1, one_mul, mkLower2_inj] at huY
        exact congrArg Sum.inl (Prod.ext huY.1 huY.2.1)
      · obtain ⟨_, huX, _⟩ := diag_proportional_of_cyclicSubmodule_eq (congrArg (fun x ↦ x.1.1) h) 0
        exact False.elim (one_ne_zero (α := F) (by simpa [← mkLower2_one] using huX.symm))
      · obtain ⟨_, huX, _⟩ := diag_proportional_of_cyclicSubmodule_eq
          (congrArg (fun x ↦ x.1.1) h).symm 0
        exact False.elim (one_ne_zero (α := F) (by simpa [← mkLower2_one] using huX.symm))
      · obtain ⟨u, huX, _⟩ := (cyclicSubmodule_eq_iff_of_isUnimodularPair
          (unimod_first_inr x₂)).mp (congrArg (fun x ↦ x.1.1) h)
        rw [eq_mkLower2 u.1, mkLower2_mul, mkLower2_inj] at huX
        exact congrArg Sum.inr (by linear_combination huX.2.1 - x₂ * huX.2.2),
     fun ⟨_, hP⟩ ↦ hP.elim (fun ⟨y₁, y₂, e⟩ ↦ ⟨Sum.inl (y₁, y₂), Subtype.ext (Subtype.ext e.symm)⟩)
      fun ⟨x₂₁, e⟩ ↦ ⟨Sum.inr x₂₁, Subtype.ext (Subtype.ext e.symm)⟩⟩
@[simp, grind =] theorem coe_ternionProjLineFirstEquiv_inl (y : F × F) :
    ((ternionProjLineFirstEquiv F (Sum.inl y)).1).1 =
      cyclicSubmodule 1 (mkLower2 y.1 y.2 0) := by rfl
@[simp, grind =] theorem coe_ternionProjLineFirstEquiv_inr (x₂₁ : F) :
    ((ternionProjLineFirstEquiv F (Sum.inr x₂₁)).1).1 =
      cyclicSubmodule (mkLower2 0 x₂₁ 1) (mkLower2 1 0 0) := by rfl

/-- Explicit equivalence `(F × F) ⊕ F ≃ ternionProjLineParamSet k` over any field `F`. -/
noncomputable def ternionProjLineParamEquiv (k : F) : (F × F) ⊕ F ≃ ternionProjLineParamSet k :=
  Equiv.ofBijective
    (Sum.elim (fun x ↦ ⟨LowerTriangularProjectiveLine.mkPoint (unimod_param_inl k x.1 x.2),
        Or.inl ⟨x.1, x.2, rfl⟩⟩)
      (fun y₂₁ ↦ ⟨LowerTriangularProjectiveLine.mkPoint (unimod_param_inr k y₂₁),
        Or.inr ⟨y₂₁, rfl⟩⟩))
    ⟨by
      rintro (⟨x₁, x₂⟩ | y₁) (⟨x₁', x₂'⟩ | y₂) h
      · obtain ⟨u, huX, hu1⟩ := (cyclicSubmodule_eq_iff_of_isUnimodularPair
          (unimod_param_inl k x₁' x₂')).mp (congrArg (fun x ↦ x.1.1) h)
        rw [mul_one] at hu1; rw [← hu1, one_mul, mkLower2_inj] at huX
        exact congrArg Sum.inl (Prod.ext huX.1 huX.2.1)
      · obtain ⟨_, _, huY⟩ := diag_proportional_of_cyclicSubmodule_eq (congrArg (fun x ↦ x.1.1) h) 0
        exact False.elim (one_ne_zero (α := F) (by simpa [← mkLower2_one] using huY.symm))
      · obtain ⟨_, _, huY⟩ := diag_proportional_of_cyclicSubmodule_eq
          (congrArg (fun x ↦ x.1.1) h).symm 0
        exact False.elim (one_ne_zero (α := F) (by simpa [← mkLower2_one] using huY.symm))
      · obtain ⟨u, _, huY⟩ := (cyclicSubmodule_eq_iff_of_isUnimodularPair
          (unimod_param_inr k y₂)).mp (congrArg (fun x ↦ x.1.1) h)
        rw [eq_mkLower2 u.1, mkLower2_mul, mkLower2_inj] at huY
        exact congrArg Sum.inr (by linear_combination huY.2.1 - y₂ * huY.2.2),
     fun ⟨_, hP⟩ ↦ hP.elim (fun ⟨x₁, x₂, e⟩ ↦ ⟨Sum.inl (x₁, x₂), Subtype.ext (Subtype.ext e.symm)⟩)
      fun ⟨y₂₁, e⟩ ↦ ⟨Sum.inr y₂₁, Subtype.ext (Subtype.ext e.symm)⟩⟩
@[simp, grind =] theorem coe_ternionProjLineParamEquiv_inl (k : F) (x : F × F) :
    ((ternionProjLineParamEquiv k (Sum.inl x)).1).1 =
      cyclicSubmodule (mkLower2 x.1 x.2 k) 1 := by rfl
@[simp, grind =] theorem coe_ternionProjLineParamEquiv_inr (k y₂₁ : F) :
    ((ternionProjLineParamEquiv k (Sum.inr y₂₁)).1).1 =
      cyclicSubmodule (mkLower2 1 0 k) (mkLower2 0 y₂₁ 1) := by rfl

/-- `ternionProjLineFirstSet F` and `ternionProjLineParamSet k` are disjoint. -/
theorem disjoint_ternionProjLineFirstSet_ternionProjLineParamSet (k : F) :
    Disjoint (ternionProjLineFirstSet F) (ternionProjLineParamSet k) := by
  rw [Set.disjoint_left]; intro P h1 hk; obtain ⟨X, Y, hXY, hP⟩ := P.2
  have hPeq : P = LowerTriangularProjectiveLine.mkPoint hXY := Subtype.ext hP
  rw [hPeq, mkPoint_mem_firstSet_iff] at h1; rw [hPeq, mkPoint_mem_paramSet_iff] at hk
  exact hk.1 h1
/-- The `k`-sets `ternionProjLineParamSet k` are pairwise disjoint across `k : F`. -/
theorem pairwise_disjoint_ternionProjLineParamSet :
    Pairwise (Function.onFun Disjoint (ternionProjLineParamSet (F := F))) := by
  intro k₁ k₂ hne; change Disjoint _ _; rw [Set.disjoint_left]; intro P hk1 hk2
  obtain ⟨X, Y, hXY, hP⟩ := P.2
  have hPeq : P = LowerTriangularProjectiveLine.mkPoint hXY := Subtype.ext hP
  rw [hPeq, mkPoint_mem_paramSet_iff] at hk1 hk2
  exact hne (mul_right_cancel₀ hk1.1 (hk1.2.symm.trans hk2.2))

variable (F) in
/-- `ternionProjLineFirstSet F` and `ternionProjLineParamSet k` cover `ℙ(T(F))`. -/
theorem iUnion_ternionProjLineSet_eq_univ :
    ternionProjLineFirstSet F ∪ (⋃ k : F, ternionProjLineParamSet k) = Set.univ := by
  ext P; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨X, Y, hXY, hP⟩ := P.2
  rw [show P = LowerTriangularProjectiveLine.mkPoint hXY from Subtype.ext hP]
  by_cases hy11 : Y.1 1 1 = 0
  · exact Or.inl ((mkPoint_mem_firstSet_iff hXY).mpr hy11)
  · exact Or.inr ⟨X.1 1 1 * (Y.1 1 1)⁻¹,
      (mkPoint_mem_paramSet_iff hXY _).mpr ⟨hy11, (inv_mul_cancel_right₀ hy11 _).symm⟩⟩

variable (F) in
/-- Over a finite field `F`, `ternionProjLineFirstSet F` has size `Nat.card F ^ 2 + Nat.card F`. -/
theorem card_ternionProjLineFirstSet [Finite F] :
    Nat.card (ternionProjLineFirstSet F) = Nat.card F ^ 2 + Nat.card F := by
  rw [← Nat.card_congr (ternionProjLineFirstEquiv F), Nat.card_sum, Nat.card_prod, sq]

/-- Over a finite field `F`, `ternionProjLineParamSet k` has size `Nat.card F ^ 2 + Nat.card F`. -/
theorem card_ternionProjLineParamSet [Finite F] (k : F) :
    Nat.card (ternionProjLineParamSet k) = Nat.card F ^ 2 + Nat.card F := by
  rw [← Nat.card_congr (ternionProjLineParamEquiv k), Nat.card_sum, Nat.card_prod, sq]

variable (F) in
/-- Over a finite field `F`, `#ℙ(T(F)) = (Nat.card F + 1) * Nat.card F * (Nat.card F + 1)`. -/
theorem card_ternionProjLine [Finite F] :
    Nat.card (LowerTriangularProjectiveLine 2 F) =
      (Nat.card F + 1) * Nat.card F * (Nat.card F + 1) := by
  rw [card_lowerTriangularProjectiveLine 2 F]; norm_num; ring

private lemma isUnimodularPair_of_affine_le [Finite F] {X Y : TernionRing F} {M : TernionSub F}
    (hAf : IsTernionAffineOrderQSubmodule M) (hfree : IsFreeCyclicSubmodule (cyclicSubmodule X Y))
    (hle : M ≤ cyclicSubmodule X Y) : IsUnimodularPair X Y := by
  by_contra hnot; exact (isTernionAffineOrderQSubmodule_iff_not_le_outlier.mp hAf).2.2 _ hfree
    ⟨X, Y, hfree.isOutlier_iff_not_isUnimodularPair.mpr hnot, rfl⟩ hle

/-- **Exclusive containment for the first set.** Every `M ∈ ternionAffineFirstSet F` lies in some
point of `ternionProjLineFirstSet F`, and every free cyclic submodule containing `M` belongs to
`ternionProjLineFirstSet F`. -/
theorem exists_mem_ternionProjLineFirstSet_and_exclusive [Finite F] {M : TernionSub F}
    (hM : M ∈ ternionAffineFirstSet F) :
    (∃ P ∈ ternionProjLineFirstSet F, M ≤ P.1) ∧ ∀ L : TernionSub F, IsFreeCyclicSubmodule L →
      M ≤ L → ∃ P ∈ ternionProjLineFirstSet F, L = P.1 := by
  obtain ⟨p₂₁, r₂₁, rfl⟩ := hM
  refine ⟨⟨LowerTriangularProjectiveLine.mkPoint (unimod_first_inr p₂₁), Or.inr ⟨p₂₁, rfl⟩,
    cyclicSubmodule_le_iff.mpr ⟨mkLower2 0 r₂₁ 1, by simp, by simp⟩⟩, fun L hfreeL hle ↦ ?_⟩
  obtain ⟨X, Y, rfl⟩ := hfreeL.1
  have hXY := isUnimodularPair_of_affine_le ((Set.ext_iff.mp
    (setOf_isTernionAffineOrderQSubmodule_eq F) _).mpr (Or.inl ⟨p₂₁, r₂₁, rfl⟩)) hfreeL hle
  obtain ⟨A, hAX, hAY⟩ := cyclicSubmodule_le_iff.mp hle
  rw [eq_mkLower2 A, eq_mkLower2 X, mkLower2_mul, mkLower2_inj] at hAX
  rw [eq_mkLower2 A, eq_mkLower2 Y, mkLower2_mul, mkLower2_inj] at hAY
  have ha11 : A.1 1 1 ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hAX.2.2, h0, zero_mul])
  exact ⟨LowerTriangularProjectiveLine.mkPoint hXY,
    (mkPoint_mem_firstSet_iff hXY).mpr ((mul_eq_zero.mp hAY.2.2).resolve_left ha11), rfl⟩

/-- **Exclusive containment for the `k`-set.** Every `M ∈ ternionAffineParamSet k` lies in some
point of `ternionProjLineParamSet k`, and every free cyclic submodule containing `M` belongs to
`ternionProjLineParamSet k`. -/
theorem exists_mem_ternionProjLineParamSet_and_exclusive [Finite F] {k : F} {M : TernionSub F}
    (hM : M ∈ ternionAffineParamSet k) :
    (∃ P ∈ ternionProjLineParamSet k, M ≤ P.1) ∧ ∀ L : TernionSub F, IsFreeCyclicSubmodule L →
      M ≤ L → ∃ P ∈ ternionProjLineParamSet k, L = P.1 := by
  obtain ⟨p₂₁, r₂₁, rfl⟩ := hM
  refine ⟨⟨LowerTriangularProjectiveLine.mkPoint (unimod_param_inl k 0 p₂₁), Or.inl ⟨0, p₂₁, rfl⟩,
    cyclicSubmodule_le_iff.mpr ⟨mkLower2 0 r₂₁ 1, by simp, by simp [← mkLower2_one]⟩⟩,
    fun L hfreeL hle ↦ ?_⟩
  obtain ⟨X, Y, rfl⟩ := hfreeL.1
  have hXY := isUnimodularPair_of_affine_le ((Set.ext_iff.mp
    (setOf_isTernionAffineOrderQSubmodule_eq F) _).mpr
      (Or.inr (Set.mem_iUnion.mpr ⟨k, p₂₁, r₂₁, rfl⟩))) hfreeL hle
  obtain ⟨A, hAX, hAY⟩ := cyclicSubmodule_le_iff.mp hle
  rw [eq_mkLower2 A, eq_mkLower2 X, mkLower2_mul, mkLower2_inj] at hAX
  rw [eq_mkLower2 A, eq_mkLower2 Y, mkLower2_mul, mkLower2_inj] at hAY
  have hy11 : Y.1 1 1 ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hAY.2.2, h0, mul_zero])
  have hxk : X.1 1 1 = k * Y.1 1 1 := by linear_combination -X.1 1 1 * hAY.2.2 + Y.1 1 1 * hAX.2.2
  exact ⟨LowerTriangularProjectiveLine.mkPoint hXY,
    (mkPoint_mem_paramSet_iff hXY k).mpr ⟨hy11, hxk⟩, rfl⟩

/-! ### 6. Same-point-set relation: errata disproof and sharp repairs -/

/-- **General unnormalized Corollary 1.** Over any field `F`, two unimodular pairs `(X, Y)` and
`(W, Z)` generate points in the same canonical point set of `ℙ(T(F))` iff their `(2, 2)` entries
are proportional by a unit `u : Fˣ`. -/
theorem ternionSamePointSet_mkPoint_iff_exists_unit
    {X Y W Z : TernionRing F} (hXY : IsUnimodularPair X Y) (hWZ : IsUnimodularPair W Z) :
    TernionSamePointSet (LowerTriangularProjectiveLine.mkPoint hXY)
      (LowerTriangularProjectiveLine.mkPoint hWZ) ↔
      ∃ u : Fˣ, W.1 1 1 = u * X.1 1 1 ∧ Z.1 1 1 = u * Y.1 1 1 := by
  rw [ternionSamePointSet_iff]; simp only [mkPoint_mem_firstSet_iff, mkPoint_mem_paramSet_iff]
  refine ⟨?_, fun ⟨u, hw, hz⟩ ↦ ?_⟩
  · rintro (⟨hy0, hz0⟩ | ⟨k, ⟨hy, hxk⟩, ⟨hz, hwk⟩⟩)
    · have hx : X.1 1 1 ≠ 0 := (hXY 1).resolve_right (not_not.mpr hy0)
      have hw : W.1 1 1 ≠ 0 := (hWZ 1).resolve_right (not_not.mpr hz0)
      exact ⟨Units.mk0 (W.1 1 1 * (X.1 1 1)⁻¹) (mul_ne_zero hw (inv_ne_zero hx)),
        (inv_mul_cancel_right₀ hx _).symm, by simp [hy0, hz0]⟩
    · refine ⟨Units.mk0 (Z.1 1 1 * (Y.1 1 1)⁻¹) (mul_ne_zero hz (inv_ne_zero hy)), ?_,
        (inv_mul_cancel_right₀ hy _).symm⟩
      rw [hwk, hxk]
      calc k * Z.1 1 1 = Z.1 1 1 * ((Y.1 1 1)⁻¹ * Y.1 1 1) * k := by rw [inv_mul_cancel₀ hy]; ring
        _ = Z.1 1 1 * (Y.1 1 1)⁻¹ * (k * Y.1 1 1) := by ring
  · by_cases hy0 : Y.1 1 1 = 0
    · exact Or.inl ⟨hy0, by rw [hz, hy0, mul_zero]⟩
    · refine Or.inr ⟨X.1 1 1 * (Y.1 1 1)⁻¹, ⟨hy0, (inv_mul_cancel_right₀ hy0 _).symm⟩,
        ⟨hz ▸ mul_ne_zero u.ne_zero hy0, ?_⟩⟩
      rw [hw, hz]
      calc (u : F) * X.1 1 1 = u * X.1 1 1 * ((Y.1 1 1)⁻¹ * Y.1 1 1) := by
            rw [inv_mul_cancel₀ hy0, mul_one]
        _ = X.1 1 1 * (Y.1 1 1)⁻¹ * (u * Y.1 1 1) := by ring

/-- **Canonical-representative Corollary 1.** Under `IsTernionCanonicalUnimodularPair`, two
unimodular pairs `(X, Y)` and `(W, Z)` generate points in the same canonical point set of `ℙ(T(F))`
iff `X.1 1 1 = W.1 1 1` and `Y.1 1 1 = Z.1 1 1`. -/
theorem ternionSamePointSet_mkPoint_iff_of_canonical
    {X Y W Z : TernionRing F} (hXY : IsUnimodularPair X Y) (hWZ : IsUnimodularPair W Z)
    (hcanXY : IsTernionCanonicalUnimodularPair X Y)
    (hcanWZ : IsTernionCanonicalUnimodularPair W Z) :
    TernionSamePointSet (LowerTriangularProjectiveLine.mkPoint hXY)
      (LowerTriangularProjectiveLine.mkPoint hWZ) ↔
      X.1 1 1 = W.1 1 1 ∧ Y.1 1 1 = Z.1 1 1 := by
  rw [ternionSamePointSet_mkPoint_iff_exists_unit hXY hWZ]
  refine ⟨fun ⟨u, hw, hz⟩ ↦ ?_, fun ⟨hx, hy⟩ ↦ ⟨1, by simp [hx], by simp [hy]⟩⟩
  have hnorm {A B : TernionRing F} (hc : IsTernionCanonicalUnimodularPair A B) :
      (A.1 1 1 = 1 ∧ B.1 1 1 = 0) ∨ B.1 1 1 = 1 := by
    rcases hc with ⟨_, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ <;>
      simp
  rcases hnorm hcanXY with ⟨hx1, hy0⟩ | hy1 <;> rcases hnorm hcanWZ with ⟨hw1, hz0⟩ | hz1
  · exact ⟨hx1.trans hw1.symm, hy0.trans hz0.symm⟩
  · exact False.elim (one_ne_zero (hz1.symm.trans (by rw [hy0, mul_zero] at hz; exact hz)))
  · exact False.elim (u.ne_zero (by rw [hy1, mul_one, hz0] at hz; exact hz.symm))
  · have hu1 : (u : F) = 1 := by rw [hy1, mul_one, hz1] at hz; exact hz.symm
    rw [hu1, one_mul] at hw hz; exact ⟨hw.symm, hz.symm⟩

end ProjLineField

/-- **Counterexample to literal Corollary 1 over `𝔽₃`.** Unnormalized unimodular pairs `(I, 0)` and
`(diag(2, 2), 0)` over `ZMod 3` generate the same point in `ternionProjLineFirstSet (ZMod 3)`, yet
their `(2, 2)` entries `(1, 0)` and `(2, 0)` differ. -/
theorem not_forall_ternionSamePointSet_iff_diag_eq_zmodThree :
    ¬ (∀ (X Y W Z : TernionRing (ZMod 3)) (hXY : IsUnimodularPair X Y)
        (hWZ : IsUnimodularPair W Z),
        TernionSamePointSet (LowerTriangularProjectiveLine.mkPoint hXY)
          (LowerTriangularProjectiveLine.mkPoint hWZ) ↔
          X.1 1 1 = W.1 1 1 ∧ Y.1 1 1 = Z.1 1 1) := by
  intro hall
  have hXY : IsUnimodularPair (1 : TernionRing (ZMod 3)) (mkLower2 0 0 0) := unimod_first_inl 0 0
  have htwo : (2 : ZMod 3) ≠ 0 := by decide
  have hWZ : IsUnimodularPair (mkLower2 (2 : ZMod 3) 0 2) (mkLower2 0 0 0) :=
    isUnimodularPair_mkLower2_iff.mpr ⟨Or.inl htwo, Or.inl htwo⟩
  have hsame := (ternionSamePointSet_mkPoint_iff_exists_unit hXY hWZ).mpr
    ⟨Units.mk0 2 htwo, by simp [← mkLower2_one], by simp⟩
  exact absurd (((hall _ _ _ _ hXY hWZ).mp hsame).1 : (1 : ZMod 3) = 2) (by decide)

/-! ### 7. Slope–intercept incidence equations in canonical point sets -/

section IncidenceEquations

variable {F : Type*} [Field F]

/-- **First-set finite-slope incidence (Example 1).** `T(F)(p₂₁ E₂₁ + E₂₂, r₂₁ E₂₁)` is contained
in `T(F)(I, y₁₁ E₁₁ + y₂₁ E₂₁)` iff `r₂₁ = p₂₁ * y₁₁ + y₂₁`. -/
theorem ternionAffineFirst_le_projLineFirst_inl_iff (p₂₁ r₂₁ y₁₁ y₂₁ : F) :
    cyclicSubmodule (mkLower2 0 p₂₁ 1) (mkLower2 0 r₂₁ 0) ≤
      cyclicSubmodule 1 (mkLower2 y₁₁ y₂₁ 0) ↔ r₂₁ = p₂₁ * y₁₁ + y₂₁ := by
  rw [cyclicSubmodule_le_iff]
  refine ⟨fun ⟨A, hAX, hAY⟩ ↦ ?_, fun h ↦ ⟨mkLower2 0 p₂₁ 1, mul_one _, ?_⟩⟩
  · rw [mul_one] at hAX; rw [hAX, mkLower2_mul, mkLower2_inj] at hAY; linear_combination -hAY.2.1
  · subst h; rw [mkLower2_mul, mkLower2_inj]; exact ⟨by ring, by ring, by ring⟩

/-- **First-set vertical-line incidence (Example 1).** `T(F)(p₂₁ E₂₁ + E₂₂, r₂₁ E₂₁)` is contained
in `T(F)(x₂₁ E₂₁ + E₂₂, E₁₁)` iff `p₂₁ = x₂₁`. -/
theorem ternionAffineFirst_le_projLineFirst_inr_iff (p₂₁ r₂₁ x₂₁ : F) :
    cyclicSubmodule (mkLower2 0 p₂₁ 1) (mkLower2 0 r₂₁ 0) ≤
      cyclicSubmodule (mkLower2 0 x₂₁ 1) (mkLower2 1 0 0) ↔ p₂₁ = x₂₁ := by
  rw [cyclicSubmodule_le_iff]
  refine ⟨fun ⟨A, hAX, _⟩ ↦ ?_, fun h ↦ ⟨mkLower2 0 r₂₁ 1, by subst h; simp, by simp⟩⟩
  rw [eq_mkLower2 A, mkLower2_mul, mkLower2_inj] at hAX
  linear_combination -hAX.2.1 + x₂₁ * hAX.2.2

/-- **`k`-set finite-slope incidence.** `T(F)(p₂₁ E₂₁ + k E₂₂, r₂₁ E₂₁ + E₂₂)` is contained in
`T(F)(x₁₁ E₁₁ + x₂₁ E₂₁ + k E₂₂, I)` iff `p₂₁ = r₂₁ * x₁₁ + x₂₁`. -/
theorem ternionAffineParam_le_projLineParam_inl_iff (k p₂₁ r₂₁ x₁₁ x₂₁ : F) :
    cyclicSubmodule (mkLower2 0 p₂₁ k) (mkLower2 0 r₂₁ 1) ≤
      cyclicSubmodule (mkLower2 x₁₁ x₂₁ k) 1 ↔ p₂₁ = r₂₁ * x₁₁ + x₂₁ := by
  rw [cyclicSubmodule_le_iff]
  refine ⟨fun ⟨A, hAX, hAY⟩ ↦ ?_, fun h ↦ ⟨mkLower2 0 r₂₁ 1, ?_, mul_one _⟩⟩
  · rw [mul_one] at hAY; rw [hAY, mkLower2_mul, mkLower2_inj] at hAX; linear_combination -hAX.2.1
  · subst h; rw [mkLower2_mul, mkLower2_inj]; exact ⟨by ring, by ring, by ring⟩

/-- **`k`-set vertical-line incidence.** `T(F)(p₂₁ E₂₁ + k E₂₂, r₂₁ E₂₁ + E₂₂)` is contained in
`T(F)(E₁₁ + k E₂₂, y₂₁ E₂₁ + E₂₂)` iff `r₂₁ = y₂₁`. -/
theorem ternionAffineParam_le_projLineParam_inr_iff (k p₂₁ r₂₁ y₂₁ : F) :
    cyclicSubmodule (mkLower2 0 p₂₁ k) (mkLower2 0 r₂₁ 1) ≤
      cyclicSubmodule (mkLower2 1 0 k) (mkLower2 0 y₂₁ 1) ↔ r₂₁ = y₂₁ := by
  rw [cyclicSubmodule_le_iff]
  refine ⟨fun ⟨A, _, hAY⟩ ↦ ?_, fun h ↦ ⟨mkLower2 0 p₂₁ 1, ?_, by subst h; simp⟩⟩
  · rw [eq_mkLower2 A, mkLower2_mul, mkLower2_inj] at hAY
    linear_combination -hAY.2.1 + y₂₁ * hAY.2.2
  · rw [mkLower2_mul, mkLower2_inj]; exact ⟨by ring, by ring, by ring⟩

end IncidenceEquations

end Papers.arxiv_1903_04287
