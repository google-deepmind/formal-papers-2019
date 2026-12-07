module

public import Papers.arxiv_1903_04287.TernionSubmodules

import Mathlib.Tactic.LinearCombination

/-!
# Affine and Projective Planes Linked with the Projective Line over Ternions

This module formalizes Section 3 (Theorem 3, Corollary 2 with errata, Theorem 4, Figure 1 `ZMod 2`
and `ZMod 3` witnesses) of Bartnicka–Saniga, *Affine and Projective Planes Linked with Projective
Lines over Certain Rings of Lower Triangular Matrices* (`arXiv:1903.04287v2`), under standard Lean
axioms.

## Main declarations
* **Ternion affine carriers**: `ternionAffinePointSet`, `ternionAffineLineSet`,
  `TernionAffinePoint`, `TernionAffineLine`, `instMembershipTernionAffine`,
  `TernionAffineLine.ofUnimodular`.
* **Theorem 3**: `ternionAffinePlaneIso`, `ternionAffinePlane`,
  `ternionAffinePlane_order`, `card_ternionAffinePoint`, `card_ternionAffineLine`,
  `card_ternionAffinePointSet_eq`, `ternionAffinePlaneMutualIso`,
  `nonempty_iso_ternionAffinePlane`.
* **Corollary 2 and errata**:
  `exists_mem_ternionAffineLineSet_iff_ternionSamePointSet`,
  `exists_mem_ternionAffineLineSet_iff_exists_unit`,
  `exists_mem_ternionAffineLineSet_iff_of_canonical`,
  `not_forall_same_ternionAffinePlane_iff_diag_eq_zmodThree`,
  `parallel_ofUnimodular_iff_exists_unit`, `parallel_ofUnimodular_iff_of_canonical`,
  `not_forall_parallel_ofUnimodular_iff_diag_eq_zmodThree`, `ne_and_parallel_ofUnimodular_iff`,
  `ne_and_parallel_ofUnimodular_iff_of_canonical`,
  `not_forall_ne_and_parallel_ofUnimodular_iff_subdiag_ne_zmodTwo`.
* **Theorem 4**: `ternionInfinityPoint`, `ternionInfinityLine`,
  `ternionInfinityPoint_le_cyclicSubmodule`, `parallel_ofUnimodular_iff_ternionInfinityPoint_eq`,
  `ternionInfinityLine_isFree_and_outlier`, `ternionInfinityPoint_le_ternionInfinityLine`,
  `not_le_ternionInfinityLine_of_mem_ternionAffinePointSet`, `TernionProjectivePoint`,
  `setOf_ternionProjectivePoint_eq`, `TernionClosureLine`, `TernionProjectiveLine`,
  `ternionClosurePlaneIso`, `ternionClosurePlane`, `ternionClosurePlane_order`,
  `ternionProjectivePlaneIso`, `ternionProjectivePlane`, `ternionProjectivePlane_order`,
  `card_ternionProjectivePoint`, `card_ternionProjectiveLine`.
* **Intended-domain witnesses**: `*_zmodTwo` (`q = 2`, Figure 1) and `*_zmodThree` (`q = 3`).

## Source correspondence
* `arXiv:1903.04287`: Theorem 3 (, 366–464), Corollary 2
  (, 466–485), Theorem 4 (, 487–530),
  Figure 1 (`q = 2`, 530–536).

## Formalization Notes
*  (Corollary 2(1), 468–472): Left multiplication by `diag(1, u)` preserves
  `T(F)(X, Y)` while scaling `(x₂₂, y₂₂) ↦ (u x₂₂, u y₂₂)` (`ZMod 3` counterexample
  `not_forall_same_ternionAffinePlane_iff_diag_eq_zmodThree`).
*  (Corollary 2(2), 473–478): Left multiplication by `diag(u, 1)` preserves
  `T(F)(X, Y)` and `(x₂₂, y₂₂)` while scaling `(x₁₁, y₁₁) ↦ (u x₁₁, u y₁₁)` (`ZMod 3`
  counterexample `not_forall_parallel_ofUnimodular_iff_diag_eq_zmodThree`).
*  (Corollary 2(3), 479–483): Left multiplication by `mkLower2 1 b 1` fixes all
  four corner entries while shifting `(x₂₁, y₂₁)` (`ZMod 2` counterexample
  `not_forall_ne_and_parallel_ofUnimodular_iff_subdiag_ne_zmodTwo`).
-/
public section
namespace Papers.arxiv_1903_04287
open Matrix
local notation "TernionSub " F => Submodule (TernionRing F) (TernionRing F × TernionRing F)
local notation "TernionProj " F => LowerTriangularProjectiveLine 2 F
/-! ### 1. Point and line sets for ternion affine planes -/
/-- The set of affine order-`q` cyclic submodules parameterized by fixed `(2, 2)` entries
`(p₂₂, r₂₂)` over a ring `R`. -/
@[expose] def ternionAffinePointSet {R : Type*} [Ring R] (p₂₂ r₂₂ : R) : Set (TernionSub R) :=
  {M | ∃ p₂₁ r₂₁ : R, M = cyclicSubmodule (mkLower2 0 p₂₁ p₂₂) (mkLower2 0 r₂₁ r₂₂)}
/-- Definitional unfolding of `ternionAffinePointSet`. -/
theorem ternionAffinePointSet_def {R : Type*} [Ring R] (p₂₂ r₂₂ : R) :
    ternionAffinePointSet p₂₂ r₂₂ =
      {M | ∃ p₂₁ r₂₁ : R, M = cyclicSubmodule (mkLower2 0 p₂₁ p₂₂) (mkLower2 0 r₂₁ r₂₂)} := rfl
@[simp, grind =] theorem mem_ternionAffinePointSet_iff {R : Type*} [Ring R] {p₂₂ r₂₂ : R}
    {M : TernionSub R} : M ∈ ternionAffinePointSet p₂₂ r₂₂ ↔
      ∃ p₂₁ r₂₁ : R, M = cyclicSubmodule (mkLower2 0 p₂₁ p₂₂) (mkLower2 0 r₂₁ r₂₂) := Iff.rfl
/-- The set of free cyclic submodules containing at least one submodule from
`ternionAffinePointSet p₂₂ r₂₂`. -/
@[expose] def ternionAffineLineSet {R : Type*} [Ring R] (p₂₂ r₂₂ : R) : Set (TernionSub R) :=
  {L | IsFreeCyclicSubmodule L ∧ ∃ M ∈ ternionAffinePointSet p₂₂ r₂₂, M ≤ L}
/-- Definitional unfolding of `ternionAffineLineSet`. -/
theorem ternionAffineLineSet_def {R : Type*} [Ring R] (p₂₂ r₂₂ : R) :
    ternionAffineLineSet p₂₂ r₂₂ =
      {L | IsFreeCyclicSubmodule L ∧ ∃ M ∈ ternionAffinePointSet p₂₂ r₂₂, M ≤ L} := rfl
@[simp, grind =] theorem mem_ternionAffineLineSet_iff {R : Type*} [Ring R] {p₂₂ r₂₂ : R}
    {L : TernionSub R} : L ∈ ternionAffineLineSet p₂₂ r₂₂ ↔
      IsFreeCyclicSubmodule L ∧ ∃ M ∈ ternionAffinePointSet p₂₂ r₂₂, M ≤ L := Iff.rfl
/-- Point carrier of the ternion affine plane associated with `(p₂₂, r₂₂)`. -/
@[expose] def TernionAffinePoint {F : Type*} [Ring F] (p₂₂ r₂₂ : F) : Type _ :=
  {M : TernionSub F // M ∈ ternionAffinePointSet p₂₂ r₂₂}
/-- Extensionality for `TernionAffinePoint`. -/
@[ext] theorem TernionAffinePoint.ext {F : Type*} [Ring F] {p₂₂ r₂₂ : F}
    {M₁ M₂ : TernionAffinePoint p₂₂ r₂₂} (h : M₁.1 = M₂.1) : M₁ = M₂ := Subtype.ext h
/-- Line carrier of the ternion affine plane associated with `(p₂₂, r₂₂)`. -/
@[expose] def TernionAffineLine {F : Type*} [Ring F] (p₂₂ r₂₂ : F) : Type _ :=
  {L : TernionSub F // L ∈ ternionAffineLineSet p₂₂ r₂₂}
/-- Extensionality for `TernionAffineLine`. -/
@[ext] theorem TernionAffineLine.ext {F : Type*} [Ring F] {p₂₂ r₂₂ : F}
    {L₁ L₂ : TernionAffineLine p₂₂ r₂₂} (h : L₁.1 = L₂.1) : L₁ = L₂ := Subtype.ext h
/-- Point-line incidence on `(TernionAffinePoint p₂₂ r₂₂, TernionAffineLine p₂₂ r₂₂)`, given by
submodule inclusion `M.1 ≤ L.1`. -/
instance instMembershipTernionAffine {F : Type*} [Ring F] (p₂₂ r₂₂ : F) :
    Membership (TernionAffinePoint p₂₂ r₂₂) (TernionAffineLine p₂₂ r₂₂) := ⟨fun L M ↦ M.1 ≤ L.1⟩
@[simp, grind =] theorem mem_ternionAffineLine_iff {F : Type*} [Ring F] {p₂₂ r₂₂ : F}
    {M : TernionAffinePoint p₂₂ r₂₂} {L : TernionAffineLine p₂₂ r₂₂} : M ∈ L ↔ M.1 ≤ L.1 := Iff.rfl

section AffineField
variable {F : Type*} [Field F]
/-- Over a field `F`, when `r₂₂ = 0` and `p₂₂ ≠ 0`, `ternionAffinePointSet p₂₂ 0` coincides with
`ternionAffineFirstSet F`. -/
theorem ternionAffinePointSet_eq_firstSet {p₂₂ : F} (hp : p₂₂ ≠ 0) :
    ternionAffinePointSet p₂₂ 0 = ternionAffineFirstSet F := by
  ext M; simp only [mem_ternionAffinePointSet_iff, mem_ternionAffineFirstSet_iff]
  refine ⟨fun ⟨p₂₁, r₂₁, hM⟩ ↦ ⟨p₂₂⁻¹ * p₂₁, p₂₂⁻¹ * r₂₁, hM.trans ?_⟩,
    fun ⟨p₂₁, r₂₁, hM⟩ ↦ ⟨p₂₂ * p₂₁, p₂₂ * r₂₁, hM.trans ?_⟩⟩
  · exact (cyclicSubmodule_bottomRow_eq_iff (Or.inr (Or.inl one_ne_zero))).mpr
      ⟨Units.mk0 p₂₂ hp, by simp [mul_inv_cancel_left₀ hp], by simp,
        by simp [mul_inv_cancel_left₀ hp], by simp⟩
  · exact (cyclicSubmodule_bottomRow_eq_iff (Or.inr (Or.inl hp))).mpr
      ⟨Units.mk0 p₂₂⁻¹ (inv_ne_zero hp), by simp [inv_mul_cancel_left₀ hp],
        by simp [inv_mul_cancel₀ hp], by simp [inv_mul_cancel_left₀ hp], by simp⟩

/-- Over a field `F`, when `r₂₂ ≠ 0`, `ternionAffinePointSet p₂₂ r₂₂` coincides with
`ternionAffineParamSet (r₂₂⁻¹ * p₂₂)`. -/
theorem ternionAffinePointSet_eq_paramSet {p₂₂ r₂₂ : F} (hr : r₂₂ ≠ 0) :
    ternionAffinePointSet p₂₂ r₂₂ = ternionAffineParamSet (r₂₂⁻¹ * p₂₂) := by
  ext M; simp only [mem_ternionAffinePointSet_iff, mem_ternionAffineParamSet_iff]
  refine ⟨fun ⟨p₂₁, r₂₁, hM⟩ ↦ ⟨r₂₂⁻¹ * p₂₁, r₂₂⁻¹ * r₂₁, hM.trans ?_⟩,
    fun ⟨p₂₁, r₂₁, hM⟩ ↦ ⟨r₂₂ * p₂₁, r₂₂ * r₂₁, hM.trans ?_⟩⟩
  · exact (cyclicSubmodule_bottomRow_eq_iff (Or.inr (Or.inr (Or.inr one_ne_zero)))).mpr
      ⟨Units.mk0 r₂₂ hr, by simp [mul_inv_cancel_left₀ hr], by simp [mul_inv_cancel_left₀ hr],
        by simp [mul_inv_cancel_left₀ hr], by simp⟩
  · exact (cyclicSubmodule_bottomRow_eq_iff (Or.inr (Or.inr (Or.inr hr)))).mpr
      ⟨Units.mk0 r₂₂⁻¹ (inv_ne_zero hr), by simp [inv_mul_cancel_left₀ hr], by simp,
        by simp [inv_mul_cancel_left₀ hr], by simp [inv_mul_cancel₀ hr]⟩
end AffineField

section AffineFiniteField
variable {F : Type*} [Field F] [Finite F]
/-- Over a finite field `F`, when `p₂₂ ≠ 0`, `L ∈ ternionAffineLineSet p₂₂ 0` holds iff `L = P.1`
for some `P ∈ ternionProjLineFirstSet F`. -/
theorem mem_ternionAffineLineSet_zero_iff {p₂₂ : F} (hp : p₂₂ ≠ 0) {L : TernionSub F} :
    L ∈ ternionAffineLineSet p₂₂ 0 ↔ ∃ P ∈ ternionProjLineFirstSet F, L = P.1 := by
  rw [mem_ternionAffineLineSet_iff, ternionAffinePointSet_eq_firstSet hp]
  refine ⟨fun ⟨hfree, M, hM, hML⟩ ↦
      (exists_mem_ternionProjLineFirstSet_and_exclusive hM).2 L hfree hML,
    fun ⟨P, hP, hLP⟩ ↦ ?_⟩
  obtain ⟨X, Y, hXY, hPX⟩ := P.2; refine ⟨by rw [hLP, hPX]; exact hXY.isFreeCyclicSubmodule, ?_⟩
  rw [mem_ternionProjLineFirstSet_iff] at hP; rcases hP with ⟨y₁₁, y₂₁, hPy⟩ | ⟨x₂₁, hPx⟩
  · refine ⟨cyclicSubmodule (mkLower2 0 0 1) (mkLower2 0 y₂₁ 0), ⟨0, y₂₁, rfl⟩, ?_⟩
    rw [hLP, hPy]; exact (ternionAffineFirst_le_projLineFirst_inl_iff 0 y₂₁ y₁₁ y₂₁).mpr (by ring)
  · refine ⟨cyclicSubmodule (mkLower2 0 x₂₁ 1) (mkLower2 0 0 0), ⟨x₂₁, 0, rfl⟩, ?_⟩
    rw [hLP, hPx]; exact (ternionAffineFirst_le_projLineFirst_inr_iff x₂₁ 0 x₂₁).mpr rfl

/-- Over a finite field `F`, when `r₂₂ ≠ 0`, `L ∈ ternionAffineLineSet p₂₂ r₂₂` holds iff
`L = P.1` for some `P ∈ ternionProjLineParamSet (r₂₂⁻¹ * p₂₂)`. -/
theorem mem_ternionAffineLineSet_ne_zero_iff {p₂₂ r₂₂ : F} (hr : r₂₂ ≠ 0) {L : TernionSub F} :
    L ∈ ternionAffineLineSet p₂₂ r₂₂ ↔
      ∃ P ∈ ternionProjLineParamSet (r₂₂⁻¹ * p₂₂), L = P.1 := by
  rw [mem_ternionAffineLineSet_iff, ternionAffinePointSet_eq_paramSet hr]
  refine ⟨fun ⟨hfree, M, hM, hML⟩ ↦
      (exists_mem_ternionProjLineParamSet_and_exclusive hM).2 L hfree hML,
    fun ⟨P, hP, hLP⟩ ↦ ?_⟩
  obtain ⟨X, Y, hXY, hPX⟩ := P.2; refine ⟨by rw [hLP, hPX]; exact hXY.isFreeCyclicSubmodule, ?_⟩
  rw [mem_ternionProjLineParamSet_iff] at hP; rcases hP with ⟨x₁₁, x₂₁, hPx⟩ | ⟨y₂₁, hPy⟩
  · refine ⟨cyclicSubmodule (mkLower2 0 x₂₁ (r₂₂⁻¹ * p₂₂)) (mkLower2 0 0 1), ⟨x₂₁, 0, rfl⟩, ?_⟩
    rw [hLP, hPx]; exact (ternionAffineParam_le_projLineParam_inl_iff _ x₂₁ 0 x₁₁ x₂₁).mpr (by ring)
  · refine ⟨cyclicSubmodule (mkLower2 0 0 (r₂₂⁻¹ * p₂₂)) (mkLower2 0 y₂₁ 1), ⟨0, y₂₁, rfl⟩, ?_⟩
    rw [hLP, hPy]; exact (ternionAffineParam_le_projLineParam_inr_iff _ 0 y₂₁ y₂₁).mpr rfl

/-- Characterization of `ternionAffineLineSet p₂₂ r₂₂` over a finite field `F` when
`p₂₂ ≠ 0 ∨ r₂₂ ≠ 0` in terms of `ternionProjLineFirstSet` and `ternionProjLineParamSet`. -/
theorem mem_ternionAffineLineSet_iff_projLine {p₂₂ r₂₂ : F} (hp : p₂₂ ≠ 0 ∨ r₂₂ ≠ 0)
    {L : TernionSub F} :
    L ∈ ternionAffineLineSet p₂₂ r₂₂ ↔
      (r₂₂ = 0 ∧ ∃ P ∈ ternionProjLineFirstSet F, L = P.1) ∨
        (r₂₂ ≠ 0 ∧ ∃ P ∈ ternionProjLineParamSet (r₂₂⁻¹ * p₂₂), L = P.1) := by
  by_cases hr : r₂₂ = 0
  · subst hr; simp [mem_ternionAffineLineSet_zero_iff (hp.resolve_right (not_not.mpr rfl))]
  · simp [hr, mem_ternionAffineLineSet_ne_zero_iff hr]
end AffineFiniteField

section UnimodularLineBuilders
private lemma mkLower2_0a1_mul {R : Type*} [Ring R] (a : R) (X : TernionRing R) :
    mkLower2 0 a 1 * X = mkLower2 0 (a * X.1 0 0 + X.1 1 0) (X.1 1 1) := by
  conv_lhs => rw [eq_mkLower2 X]
  rw [mkLower2_mul]; simp
private lemma mkLower2_010_mul {R : Type*} [Ring R] (X : TernionRing R) :
    mkLower2 (0 : R) 1 0 * X = mkLower2 0 (X.1 0 0) 0 := by
  conv_lhs => rw [eq_mkLower2 X]
  rw [mkLower2_mul]; simp
private lemma isFreeCyclicSubmodule_of_isUnimodularPair {D : Type*} [DivisionRing D]
    {X Y : TernionRing D} (hXY : IsUnimodularPair X Y) :
    IsFreeCyclicSubmodule (cyclicSubmodule X Y) := by
  let e : TernionRing D ≃ₗ[TernionRing D] cyclicSubmodule X Y :=
    cyclicSubmoduleLinearEquiv (fun A hAX hAY ↦ hXY.eq_zero_of_mul_eq_zero hAX hAY)
  have hnt : Nontrivial (TernionRing D) := ⟨⟨1, 0, fun h ↦ by
    have h00 : (1 : TernionRing D).1 0 0 = (0 : TernionRing D).1 0 0 :=
      congrFun (congrFun (congrArg Subtype.val h) 0) 0
    simp at h00⟩⟩
  exact (isFreeCyclicSubmodule_iff).mpr
    ⟨⟨X, Y, rfl⟩, Module.Free.of_equiv e, @Equiv.nontrivial _ _ e.symm.toEquiv hnt⟩

/-- Every unimodular pair `(X, Y)` over a division ring `D` generates a free cyclic submodule in
`ternionAffineLineSet (X.1 1 1) (Y.1 1 1)`. -/
theorem isUnimodularPair_mem_ternionAffineLineSet {D : Type*} [DivisionRing D]
    {X Y : TernionRing D} (hXY : IsUnimodularPair X Y) :
    cyclicSubmodule X Y ∈ ternionAffineLineSet (X.1 1 1) (Y.1 1 1) := by
  refine (mem_ternionAffineLineSet_iff).mpr ⟨isFreeCyclicSubmodule_of_isUnimodularPair hXY,
    cyclicSubmodule (mkLower2 0 (X.1 1 0) (X.1 1 1)) (mkLower2 0 (Y.1 1 0) (Y.1 1 1)),
    ⟨X.1 1 0, Y.1 1 0, rfl⟩, cyclicSubmodule_le_iff.mpr ⟨mkLower2 0 0 1, ?_, ?_⟩⟩
  · simpa using mkLower2_0a1_mul (0 : D) X
  · simpa using mkLower2_0a1_mul (0 : D) Y

/-- Construct an affine line in `TernionAffineLine p₂₂ r₂₂` from a unimodular pair `(X, Y)`
whose `(2, 2)` entries match `(p₂₂, r₂₂)`. -/
@[expose] def TernionAffineLine.ofUnimodularOn {D : Type*} [DivisionRing D] {p₂₂ r₂₂ : D}
    {X Y : TernionRing D} (hXY : IsUnimodularPair X Y)
    (hX : X.1 1 1 = p₂₂) (hY : Y.1 1 1 = r₂₂) : TernionAffineLine p₂₂ r₂₂ :=
  ⟨cyclicSubmodule X Y, hX ▸ hY ▸ isUnimodularPair_mem_ternionAffineLineSet hXY⟩
/-- Construct an affine line in `TernionAffineLine (X.1 1 1) (Y.1 1 1)` from a unimodular
pair `(X, Y)`. -/
@[expose] def TernionAffineLine.ofUnimodular {D : Type*} [DivisionRing D]
    {X Y : TernionRing D} (hXY : IsUnimodularPair X Y) :
    TernionAffineLine (X.1 1 1) (Y.1 1 1) := TernionAffineLine.ofUnimodularOn hXY rfl rfl
@[simp, grind =] theorem TernionAffineLine.coe_ofUnimodularOn {D : Type*} [DivisionRing D]
    {p₂₂ r₂₂ : D} {X Y : TernionRing D} (hXY : IsUnimodularPair X Y)
    (hX : X.1 1 1 = p₂₂) (hY : Y.1 1 1 = r₂₂) :
    (TernionAffineLine.ofUnimodularOn hXY hX hY).1 = cyclicSubmodule X Y := rfl
@[simp, grind =] theorem TernionAffineLine.coe_ofUnimodular {D : Type*} [DivisionRing D]
    {X Y : TernionRing D} (hXY : IsUnimodularPair X Y) :
    (TernionAffineLine.ofUnimodular hXY).1 = cyclicSubmodule X Y := rfl
end UnimodularLineBuilders

/-! ### 2. Theorem 3: Ternion affine planes of order `q` -/

section TheoremThree
variable {F : Type*} [Field F] [Finite F]
private noncomputable def ternionAffinePointEquivFirst {p₂₂ : F} (hp : p₂₂ ≠ 0) :
    F × F ≃ TernionAffinePoint p₂₂ 0 :=
  (ternionAffineFirstEquiv F).trans
    (Equiv.subtypeEquivRight fun _ ↦ by rw [ternionAffinePointSet_eq_firstSet hp])
private noncomputable def ternionAffinePointEquivParam {p₂₂ r₂₂ : F} (hr : r₂₂ ≠ 0) :
    F × F ≃ TernionAffinePoint p₂₂ r₂₂ :=
  ((Equiv.prodComm F F).trans (ternionAffineParamEquiv (r₂₂⁻¹ * p₂₂))).trans
    (Equiv.subtypeEquivRight fun _ ↦ by rw [ternionAffinePointSet_eq_paramSet hr])
private noncomputable def ternionAffinePointEquiv {p₂₂ r₂₂ : F} (hp : p₂₂ ≠ 0 ∨ r₂₂ ≠ 0) :
    F × F ≃ TernionAffinePoint p₂₂ r₂₂ := by
  classical
  exact if hr : r₂₂ = 0 then
    (ternionAffinePointEquivFirst (hp.resolve_right (not_not.mpr hr))).trans
      (Equiv.subtypeEquivRight fun _ ↦ by rw [hr])
  else ternionAffinePointEquivParam hr
private noncomputable def ternionAffineLineEquivFirst {p₂₂ : F} (hp : p₂₂ ≠ 0) :
    (F × F) ⊕ F ≃ TernionAffineLine p₂₂ 0 :=
  (ternionProjLineFirstEquiv F).trans (Equiv.ofBijective
    (fun P ↦ ⟨P.1.1, (mem_ternionAffineLineSet_zero_iff hp).mpr ⟨P.1, P.2, rfl⟩⟩)
    ⟨fun _ _ h ↦ Subtype.ext (LowerTriangularProjectiveLine.ext
        (by simpa using congrArg Subtype.val h)),
     fun ⟨_, hL⟩ ↦ let ⟨P, hP, hLP⟩ := (mem_ternionAffineLineSet_zero_iff hp).mp hL
       ⟨⟨P, hP⟩, Subtype.ext hLP.symm⟩⟩)
private noncomputable def ternionAffineLineEquivParam {p₂₂ r₂₂ : F} (hr : r₂₂ ≠ 0) :
    (F × F) ⊕ F ≃ TernionAffineLine p₂₂ r₂₂ :=
  (ternionProjLineParamEquiv (r₂₂⁻¹ * p₂₂)).trans (Equiv.ofBijective
    (fun P ↦ ⟨P.1.1, (mem_ternionAffineLineSet_ne_zero_iff hr).mpr ⟨P.1, P.2, rfl⟩⟩)
    ⟨fun _ _ h ↦ Subtype.ext (LowerTriangularProjectiveLine.ext
        (by simpa using congrArg Subtype.val h)),
     fun ⟨_, hL⟩ ↦ let ⟨P, hP, hLP⟩ := (mem_ternionAffineLineSet_ne_zero_iff hr).mp hL
       ⟨⟨P, hP⟩, Subtype.ext hLP.symm⟩⟩)
private noncomputable def ternionAffineLineEquiv {p₂₂ r₂₂ : F} (hp : p₂₂ ≠ 0 ∨ r₂₂ ≠ 0) :
    (F × F) ⊕ F ≃ TernionAffineLine p₂₂ r₂₂ := by
  classical
  exact if hr : r₂₂ = 0 then (ternionAffineLineEquivFirst (hp.resolve_right (not_not.mpr hr))).trans
    (Equiv.subtypeEquivRight fun _ ↦ by rw [hr]) else ternionAffineLineEquivParam hr
omit [Finite F] in
private lemma coe_ternionAffinePointEquiv_zero {p₂₂ r₂₂ : F} (hp : p₂₂ ≠ 0 ∨ r₂₂ ≠ 0)
    (hr : r₂₂ = 0) (uv : F × F) :
    (ternionAffinePointEquiv hp uv).1 = (ternionAffineFirstEquiv F uv).1 := by
  classical
  have h1 : ternionAffinePointEquiv hp = (ternionAffinePointEquivFirst
      (hp.resolve_right (not_not.mpr hr))).trans (Equiv.subtypeEquivRight fun _ ↦ by rw [hr]) := by
    unfold ternionAffinePointEquiv; exact dite_eq_left_of_eq_true (eq_true hr)
  rw [h1]; rfl
omit [Finite F] in
private lemma coe_ternionAffinePointEquiv_ne_zero {p₂₂ r₂₂ : F} (hp : p₂₂ ≠ 0 ∨ r₂₂ ≠ 0)
    (hr : r₂₂ ≠ 0) (uv : F × F) :
    (ternionAffinePointEquiv hp uv).1 = (ternionAffineParamEquiv (r₂₂⁻¹ * p₂₂) (uv.2, uv.1)).1 := by
  classical
  have h1 : ternionAffinePointEquiv hp = ternionAffinePointEquivParam hr := by
    unfold ternionAffinePointEquiv; exact dite_eq_right_of_eq_false (eq_false hr)
  rw [h1]; rfl
private lemma coe_ternionAffineLineEquiv_zero {p₂₂ r₂₂ : F} (hp : p₂₂ ≠ 0 ∨ r₂₂ ≠ 0)
    (hr : r₂₂ = 0) (k : (F × F) ⊕ F) :
    (ternionAffineLineEquiv hp k).1 = (ternionProjLineFirstEquiv F k).1.1 := by
  classical
  have h1 : ternionAffineLineEquiv hp = (ternionAffineLineEquivFirst
      (hp.resolve_right (not_not.mpr hr))).trans (Equiv.subtypeEquivRight fun _ ↦ by rw [hr]) := by
    unfold ternionAffineLineEquiv; exact dite_eq_left_of_eq_true (eq_true hr)
  rw [h1]; rfl
private lemma coe_ternionAffineLineEquiv_ne_zero {p₂₂ r₂₂ : F} (hp : p₂₂ ≠ 0 ∨ r₂₂ ≠ 0)
    (hr : r₂₂ ≠ 0) (k : (F × F) ⊕ F) :
    (ternionAffineLineEquiv hp k).1 = (ternionProjLineParamEquiv (r₂₂⁻¹ * p₂₂) k).1.1 := by
  classical
  have h1 : ternionAffineLineEquiv hp = ternionAffineLineEquivParam hr := by
    unfold ternionAffineLineEquiv; exact dite_eq_right_of_eq_false (eq_false hr)
  rw [h1]; rfl
private lemma ternionAffinePointEquiv_mem_inl {p₂₂ r₂₂ : F} (hp : p₂₂ ≠ 0 ∨ r₂₂ ≠ 0) (u v m b : F) :
    ternionAffinePointEquiv hp (u, v) ∈ ternionAffineLineEquiv hp (Sum.inl (m, b)) ↔
      v = u * m + b := by
  rw [mem_ternionAffineLine_iff]; by_cases hr : r₂₂ = 0
  · rw [coe_ternionAffinePointEquiv_zero hp hr, coe_ternionAffineLineEquiv_zero hp hr,
      coe_ternionAffineFirstEquiv_apply, coe_ternionProjLineFirstEquiv_inl]
    exact ternionAffineFirst_le_projLineFirst_inl_iff u v m b
  · rw [coe_ternionAffinePointEquiv_ne_zero hp hr, coe_ternionAffineLineEquiv_ne_zero hp hr,
      coe_ternionAffineParamEquiv_apply, coe_ternionProjLineParamEquiv_inl]
    exact ternionAffineParam_le_projLineParam_inl_iff (r₂₂⁻¹ * p₂₂) v u m b
private lemma ternionAffinePointEquiv_mem_inr {p₂₂ r₂₂ : F} (hp : p₂₂ ≠ 0 ∨ r₂₂ ≠ 0) (u v c : F) :
    ternionAffinePointEquiv hp (u, v) ∈ ternionAffineLineEquiv hp (Sum.inr c) ↔ u = c := by
  rw [mem_ternionAffineLine_iff]; by_cases hr : r₂₂ = 0
  · rw [coe_ternionAffinePointEquiv_zero hp hr, coe_ternionAffineLineEquiv_zero hp hr,
      coe_ternionAffineFirstEquiv_apply, coe_ternionProjLineFirstEquiv_inr]
    exact ternionAffineFirst_le_projLineFirst_inr_iff u v c
  · rw [coe_ternionAffinePointEquiv_ne_zero hp hr, coe_ternionAffineLineEquiv_ne_zero hp hr,
      coe_ternionAffineParamEquiv_apply, coe_ternionProjLineParamEquiv_inr]
    exact ternionAffineParam_le_projLineParam_inr_iff (r₂₂⁻¹ * p₂₂) v u c

/-- **Theorem 3 (coordinatization isomorphism).** Over a finite field `F`, for any fixed
`p₂₂, r₂₂ : F` with `p₂₂ ≠ 0 ∨ r₂₂ ≠ 0`, the ternion affine configuration
`(TernionAffinePoint p₂₂ r₂₂, TernionAffineLine p₂₂ r₂₂)` is isomorphic to the coordinate affine
plane `(F × F, Configuration.AffinePlaneLine F)`. -/
noncomputable def ternionAffinePlaneIso {p₂₂ r₂₂ : F} (hp : p₂₂ ≠ 0 ∨ r₂₂ ≠ 0) :
    Configuration.Iso (TernionAffinePoint p₂₂ r₂₂) (TernionAffineLine p₂₂ r₂₂)
      (F × F) (Configuration.AffinePlaneLine F) :=
  isoCoordAffinePlaneOfSlopeIntercept (ternionAffinePointEquiv hp)
    (ternionAffineLineEquiv hp) (ternionAffinePointEquiv_mem_inl hp)
    (ternionAffinePointEquiv_mem_inr hp)
/-- **Theorem 3 (affine plane structure).** Over a finite field `F`, for any `p₂₂, r₂₂ : F` with
`p₂₂ ≠ 0 ∨ r₂₂ ≠ 0`, `(TernionAffinePoint p₂₂ r₂₂, TernionAffineLine p₂₂ r₂₂)` forms a
combinatorial `Configuration.AffinePlane`. -/
theorem ternionAffinePlane {p₂₂ r₂₂ : F} (hp : p₂₂ ≠ 0 ∨ r₂₂ ≠ 0) :
    Configuration.AffinePlane (TernionAffinePoint p₂₂ r₂₂) (TernionAffineLine p₂₂ r₂₂) :=
  affinePlane_of_slopeIntercept (ternionAffinePointEquiv hp)
    (ternionAffineLineEquiv hp) (ternionAffinePointEquiv_mem_inl hp)
    (ternionAffinePointEquiv_mem_inr hp)
/-- **Theorem 3 (order `q`).** The ternion affine plane associated with `(p₂₂, r₂₂)` has affine
order `Nat.card F`. -/
theorem ternionAffinePlane_order {p₂₂ r₂₂ : F} (hp : p₂₂ ≠ 0 ∨ r₂₂ ≠ 0) :
    (let _ := ternionAffinePlane hp
     Configuration.AffinePlane.order (TernionAffinePoint p₂₂ r₂₂)
       (TernionAffineLine p₂₂ r₂₂)) = Nat.card F := by
  let _ := ternionAffinePlane hp
  exact affineOrder_of_slopeIntercept (ternionAffinePointEquiv hp)
    (ternionAffineLineEquiv hp) (ternionAffinePointEquiv_mem_inl hp)
    (ternionAffinePointEquiv_mem_inr hp)
/-- Every ternion affine plane over a finite field `F` has `Nat.card F ^ 2` points. -/
theorem card_ternionAffinePoint {p₂₂ r₂₂ : F} (hp : p₂₂ ≠ 0 ∨ r₂₂ ≠ 0) :
    Nat.card (TernionAffinePoint p₂₂ r₂₂) = Nat.card F ^ 2 := by
  have h : Nat.card (TernionAffinePoint p₂₂ r₂₂) = Nat.card (F × F) :=
    Nat.card_congr (ternionAffinePlaneIso hp).pointEquiv
  rw [h, Nat.card_prod, sq]
/-- Every ternion affine plane over a finite field `F` has `Nat.card F * (Nat.card F + 1)`
lines. -/
theorem card_ternionAffineLine {p₂₂ r₂₂ : F} (hp : p₂₂ ≠ 0 ∨ r₂₂ ≠ 0) :
    Nat.card (TernionAffineLine p₂₂ r₂₂) = Nat.card F * (Nat.card F + 1) := by
  let _ := ternionAffinePlane hp
  have _ : Finite (TernionAffinePoint p₂₂ r₂₂) :=
    Finite.of_equiv _ (ternionAffinePlaneIso hp).pointEquiv.symm
  have _ : Finite (TernionAffineLine p₂₂ r₂₂) :=
    Finite.of_equiv _ (ternionAffinePlaneIso hp).lineEquiv.symm
  rw [Configuration.AffinePlane.card_lines_eq, ternionAffinePlane_order hp]
/-- Any two ternion affine planes associated with `(p₂₂, r₂₂)` and `(p₂₂', r₂₂')` over a finite
field `F` are mutually isomorphic. -/
noncomputable def ternionAffinePlaneMutualIso {p₂₂ r₂₂ p₂₂' r₂₂' : F}
    (hp : p₂₂ ≠ 0 ∨ r₂₂ ≠ 0) (hp' : p₂₂' ≠ 0 ∨ r₂₂' ≠ 0) :
    Configuration.Iso (TernionAffinePoint p₂₂ r₂₂) (TernionAffineLine p₂₂ r₂₂)
      (TernionAffinePoint p₂₂' r₂₂') (TernionAffineLine p₂₂' r₂₂') :=
  (ternionAffinePlaneIso hp).trans (ternionAffinePlaneIso hp').symm
/-- Existence phrasing of mutual isomorphism between any two ternion affine planes over `F`. -/
theorem nonempty_iso_ternionAffinePlane {p₂₂ r₂₂ p₂₂' r₂₂' : F}
    (hp : p₂₂ ≠ 0 ∨ r₂₂ ≠ 0) (hp' : p₂₂' ≠ 0 ∨ r₂₂' ≠ 0) :
    Nonempty (Configuration.Iso (TernionAffinePoint p₂₂ r₂₂) (TernionAffineLine p₂₂ r₂₂)
      (TernionAffinePoint p₂₂' r₂₂') (TernionAffineLine p₂₂' r₂₂')) :=
  ⟨ternionAffinePlaneMutualIso hp hp'⟩

variable (F) in
/-- **Theorem 3 (count of affine planes).** Over a finite field `F`, there are `Nat.card F + 1`
distinct ternion affine point sets `ternionAffinePointSet p₂₂ r₂₂` (`p₂₂ ≠ 0 ∨ r₂₂ ≠ 0`). -/
theorem card_ternionAffinePointSet_eq :
    Nat.card {S : Set (TernionSub F) //
      ∃ p₂₂ r₂₂ : F, (p₂₂ ≠ 0 ∨ r₂₂ ≠ 0) ∧ S = ternionAffinePointSet p₂₂ r₂₂} =
      Nat.card F + 1 := by
  let f : Unit ⊕ F → {S : Set (TernionSub F) //
      ∃ p₂₂ r₂₂ : F, (p₂₂ ≠ 0 ∨ r₂₂ ≠ 0) ∧ S = ternionAffinePointSet p₂₂ r₂₂}
    | Sum.inl () => ⟨ternionAffineFirstSet F, 1, 0, Or.inl one_ne_zero,
        (ternionAffinePointSet_eq_firstSet one_ne_zero).symm⟩
    | Sum.inr k => ⟨ternionAffineParamSet k, k, 1, Or.inr one_ne_zero,
        by rw [ternionAffinePointSet_eq_paramSet one_ne_zero, inv_one, one_mul]⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro (⟨⟩ | k₁) (⟨⟩ | k₂) h
      · rfl
      · exfalso
        have heq : ternionAffineFirstSet F = ternionAffineParamSet k₂ := congrArg Subtype.val h
        exact Set.disjoint_left.mp (disjoint_ternionAffineFirstSet_ternionAffineParamSet k₂)
          (ternionAffineFirstEquiv F (0, 0)).2 (heq ▸ (ternionAffineFirstEquiv F (0, 0)).2)
      · exfalso
        have heq : ternionAffineParamSet k₁ = ternionAffineFirstSet F := congrArg Subtype.val h
        exact Set.disjoint_left.mp (disjoint_ternionAffineFirstSet_ternionAffineParamSet k₁)
          (heq ▸ (ternionAffineParamEquiv k₁ (0, 0)).2) (ternionAffineParamEquiv k₁ (0, 0)).2
      · by_contra hne
        have heq : ternionAffineParamSet k₁ = ternionAffineParamSet k₂ := congrArg Subtype.val h
        exact Set.disjoint_left.mp
          (pairwise_disjoint_ternionAffineParamSet fun h' ↦ hne (congrArg Sum.inr h'))
          (ternionAffineParamEquiv k₁ (0, 0)).2 (heq ▸ (ternionAffineParamEquiv k₁ (0, 0)).2)
    · rintro ⟨S, p₂₂, r₂₂, hp, rfl⟩
      by_cases hr : r₂₂ = 0
      · exact ⟨Sum.inl (), Subtype.ext (by
          dsimp [f]
          rw [hr, ternionAffinePointSet_eq_firstSet (hp.resolve_right (not_not.mpr hr))])⟩
      · exact ⟨Sum.inr (r₂₂⁻¹ * p₂₂), Subtype.ext (by
          dsimp [f]; rw [ternionAffinePointSet_eq_paramSet hr])⟩
  have hcard : Nat.card {S : Set (TernionSub F) //
      ∃ p₂₂ r₂₂ : F, (p₂₂ ≠ 0 ∨ r₂₂ ≠ 0) ∧ S = ternionAffinePointSet p₂₂ r₂₂} =
      Nat.card (Unit ⊕ F) := Nat.card_congr (Equiv.ofBijective f hbij).symm
  rw [hcard, Nat.card_sum, Nat.card_unique, add_comm]
end TheoremThree

/-! ### 3. Corollary 2: planes, parallel classes, distinct parallel lines, and errata -/
section CorollaryTwo
section CorTwoField
variable {F : Type*} [Field F] [Finite F]
/-- **Corollary 2(1), point-set equivalence.** Two unimodular free cyclic submodules represent lines
of the same ternion affine plane iff their projective-line points satisfy
`TernionSamePointSet`. -/
theorem exists_mem_ternionAffineLineSet_iff_ternionSamePointSet {X Y W Z : TernionRing F}
    (hXY : IsUnimodularPair X Y) (hWZ : IsUnimodularPair W Z) :
    (∃ p₂₂ r₂₂ : F, (p₂₂ ≠ 0 ∨ r₂₂ ≠ 0) ∧
      (LowerTriangularProjectiveLine.mkPoint hXY).1 ∈ ternionAffineLineSet p₂₂ r₂₂ ∧
      (LowerTriangularProjectiveLine.mkPoint hWZ).1 ∈ ternionAffineLineSet p₂₂ r₂₂) ↔
      TernionSamePointSet (LowerTriangularProjectiveLine.mkPoint hXY)
        (LowerTriangularProjectiveLine.mkPoint hWZ) := by
  rw [ternionSamePointSet_iff]; constructor
  · rintro ⟨p₂₂, r₂₂, hp, hL1, hL2⟩; rw [mem_ternionAffineLineSet_iff_projLine hp] at hL1 hL2
    rcases hL1 with ⟨rfl, P₁, hP₁, hEq₁⟩ | ⟨hr, P₁, hP₁, hEq₁⟩
    · rcases hL2 with ⟨-, P₂, hP₂, hEq₂⟩ | ⟨hr0, -⟩
      · have h1 : P₁ = LowerTriangularProjectiveLine.mkPoint hXY :=
          LowerTriangularProjectiveLine.ext
            (hEq₁.symm.trans (LowerTriangularProjectiveLine.coe_mkPoint hXY))
        have h2 : P₂ = LowerTriangularProjectiveLine.mkPoint hWZ :=
          LowerTriangularProjectiveLine.ext
            (hEq₂.symm.trans (LowerTriangularProjectiveLine.coe_mkPoint hWZ))
        exact Or.inl ⟨h1 ▸ hP₁, h2 ▸ hP₂⟩
      · exact False.elim (hr0 rfl)
    · rcases hL2 with ⟨rfl, -⟩ | ⟨-, P₂, hP₂, hEq₂⟩
      · exact False.elim (hr rfl)
      · have h1 : P₁ = LowerTriangularProjectiveLine.mkPoint hXY :=
          LowerTriangularProjectiveLine.ext
            (hEq₁.symm.trans (LowerTriangularProjectiveLine.coe_mkPoint hXY))
        have h2 : P₂ = LowerTriangularProjectiveLine.mkPoint hWZ :=
          LowerTriangularProjectiveLine.ext
            (hEq₂.symm.trans (LowerTriangularProjectiveLine.coe_mkPoint hWZ))
        exact Or.inr ⟨r₂₂⁻¹ * p₂₂, h1 ▸ hP₁, h2 ▸ hP₂⟩
  · rintro (⟨h1, h2⟩ | ⟨k, h1, h2⟩)
    · refine ⟨1, 0, Or.inl one_ne_zero, ?_, ?_⟩ <;>
        rw [mem_ternionAffineLineSet_zero_iff one_ne_zero]
      · exact ⟨_, h1, rfl⟩
      · exact ⟨_, h2, rfl⟩
    · refine ⟨k, 1, Or.inr one_ne_zero, ?_, ?_⟩ <;>
        rw [mem_ternionAffineLineSet_ne_zero_iff (p₂₂ := k) one_ne_zero, inv_one, one_mul]
      · exact ⟨_, h1, rfl⟩
      · exact ⟨_, h2, rfl⟩
/-- **General unnormalized Corollary 2(1).** Two unimodular pairs `(X, Y)` and `(W, Z)` represent
lines of the same ternion affine plane iff `(W.1 1 1, Z.1 1 1) = u • (X.1 1 1, Y.1 1 1)` for some
unit `u : Fˣ`. -/
theorem exists_mem_ternionAffineLineSet_iff_exists_unit {X Y W Z : TernionRing F}
    (hXY : IsUnimodularPair X Y) (hWZ : IsUnimodularPair W Z) :
    (∃ p₂₂ r₂₂ : F, (p₂₂ ≠ 0 ∨ r₂₂ ≠ 0) ∧
      (LowerTriangularProjectiveLine.mkPoint hXY).1 ∈ ternionAffineLineSet p₂₂ r₂₂ ∧
      (LowerTriangularProjectiveLine.mkPoint hWZ).1 ∈ ternionAffineLineSet p₂₂ r₂₂) ↔
      ∃ u : Fˣ, W.1 1 1 = u * X.1 1 1 ∧ Z.1 1 1 = u * Y.1 1 1 :=
  (exists_mem_ternionAffineLineSet_iff_ternionSamePointSet hXY hWZ).trans
    (ternionSamePointSet_mkPoint_iff_exists_unit hXY hWZ)
/-- **Canonical-representative Corollary 2(1).** Under `IsTernionCanonicalUnimodularPair`, two
unimodular pairs `(X, Y)` and `(W, Z)` represent lines of the same ternion affine plane iff
`X.1 1 1 = W.1 1 1 ∧ Y.1 1 1 = Z.1 1 1`. -/
theorem exists_mem_ternionAffineLineSet_iff_of_canonical {X Y W Z : TernionRing F}
    (hXY : IsUnimodularPair X Y) (hWZ : IsUnimodularPair W Z)
    (hcanXY : IsTernionCanonicalUnimodularPair X Y)
    (hcanWZ : IsTernionCanonicalUnimodularPair W Z) :
    (∃ p₂₂ r₂₂ : F, (p₂₂ ≠ 0 ∨ r₂₂ ≠ 0) ∧
      (LowerTriangularProjectiveLine.mkPoint hXY).1 ∈ ternionAffineLineSet p₂₂ r₂₂ ∧
      (LowerTriangularProjectiveLine.mkPoint hWZ).1 ∈ ternionAffineLineSet p₂₂ r₂₂) ↔
      X.1 1 1 = W.1 1 1 ∧ Y.1 1 1 = Z.1 1 1 :=
  (exists_mem_ternionAffineLineSet_iff_ternionSamePointSet hXY hWZ).trans
    (ternionSamePointSet_mkPoint_iff_of_canonical hXY hWZ hcanXY hcanWZ)
omit [Finite F] in
private lemma not_parallel_of_topDiag_nonprop {X Y W Z : TernionRing F}
    (hXY : IsUnimodularPair X Y) (hWZ : IsUnimodularPair W Z)
    (hWbot : W.1 1 1 = X.1 1 1) (hZbot : Z.1 1 1 = Y.1 1 1)
    (hnp : ¬ ∃ u : Fˣ, W.1 0 0 = u * X.1 0 0 ∧ Z.1 0 0 = u * Y.1 0 0) :
    ¬ Configuration.Parallel (TernionAffinePoint (X.1 1 1) (Y.1 1 1))
        (TernionAffineLine.ofUnimodular hXY)
        (TernionAffineLine.ofUnimodularOn hWZ hWbot hZbot) := by
  have hdet : X.1 0 0 * Z.1 0 0 - Y.1 0 0 * W.1 0 0 ≠ 0 := by
    intro hdet0; apply hnp
    rcases (isUnimodularPair_iff.mp hXY) 0 with hx00 | hy00
    · have hX0 : X.1 0 0 ≠ 0 := by simpa using hx00
      have hW0 : W.1 0 0 ≠ 0 := fun hw0 ↦ ((isUnimodularPair_iff.mp hWZ) 0).elim (· hw0)
        (· ((mul_eq_zero.mp (by linear_combination hdet0 + Y.1 0 0 * hw0 :
          X.1 0 0 * Z.1 0 0 = 0)).resolve_left hX0))
      refine ⟨Units.mk0 (W.1 0 0 * (X.1 0 0)⁻¹) (mul_ne_zero hW0 (inv_ne_zero hX0)),
        (inv_mul_cancel_right₀ hX0 _).symm, ?_⟩
      calc Z.1 0 0 = (X.1 0 0 * Z.1 0 0) * (X.1 0 0)⁻¹ :=
            by rw [mul_comm (X.1 0 0), mul_inv_cancel_right₀ hX0]
        _ = (Y.1 0 0 * W.1 0 0) * (X.1 0 0)⁻¹ := by rw [sub_eq_zero.mp hdet0]
        _ = W.1 0 0 * (X.1 0 0)⁻¹ * Y.1 0 0 := by ring
    · have hY0 : Y.1 0 0 ≠ 0 := by simpa using hy00
      have hZ0 : Z.1 0 0 ≠ 0 := fun hz0 ↦ ((isUnimodularPair_iff.mp hWZ) 0).elim
        (· ((mul_eq_zero.mp (by linear_combination -hdet0 + X.1 0 0 * hz0 :
          Y.1 0 0 * W.1 0 0 = 0)).resolve_left hY0)) (· hz0)
      refine ⟨Units.mk0 (Z.1 0 0 * (Y.1 0 0)⁻¹) (mul_ne_zero hZ0 (inv_ne_zero hY0)),
        ?_, (inv_mul_cancel_right₀ hY0 _).symm⟩
      calc W.1 0 0 = (Y.1 0 0 * W.1 0 0) * (Y.1 0 0)⁻¹ :=
            by rw [mul_comm (Y.1 0 0), mul_inv_cancel_right₀ hY0]
        _ = (X.1 0 0 * Z.1 0 0) * (Y.1 0 0)⁻¹ := by rw [← sub_eq_zero.mp hdet0]
        _ = Z.1 0 0 * (Y.1 0 0)⁻¹ * X.1 0 0 := by ring
  let d : F := X.1 0 0 * Z.1 0 0 - Y.1 0 0 * W.1 0 0
  let t₁ : F := (W.1 1 0 - X.1 1 0) * Z.1 0 0 - (Z.1 1 0 - Y.1 1 0) * W.1 0 0
  let t₂ : F := (W.1 1 0 - X.1 1 0) * Y.1 0 0 - (Z.1 1 0 - Y.1 1 0) * X.1 0 0
  let a : F := t₁ * d⁻¹; let b : F := t₂ * d⁻¹
  let p₂₁ : F := a * X.1 0 0 + X.1 1 0; let r₂₁ : F := a * Y.1 0 0 + Y.1 1 0
  have had : a * d = t₁ := inv_mul_cancel_right₀ hdet t₁
  have hbd : b * d = t₂ := inv_mul_cancel_right₀ hdet t₂
  have hp₂₁_eq : b * W.1 0 0 + W.1 1 0 = p₂₁ := sub_eq_zero.mp ((mul_eq_zero.mp (by
    dsimp [d, t₁, t₂, p₂₁] at had hbd ⊢
    linear_combination W.1 0 0 * hbd - X.1 0 0 * had)).resolve_right hdet)
  have hr₂₁_eq : b * Z.1 0 0 + Z.1 1 0 = r₂₁ := sub_eq_zero.mp ((mul_eq_zero.mp (by
    dsimp [d, t₁, t₂, r₂₁] at had hbd ⊢
    linear_combination Z.1 0 0 * hbd - Y.1 0 0 * had)).resolve_right hdet)
  let P : TernionAffinePoint (X.1 1 1) (Y.1 1 1) :=
    ⟨cyclicSubmodule (mkLower2 0 p₂₁ (X.1 1 1)) (mkLower2 0 r₂₁ (Y.1 1 1)), p₂₁, r₂₁, rfl⟩
  have hP1 : P ∈ TernionAffineLine.ofUnimodular hXY := by
    rw [mem_ternionAffineLine_iff, TernionAffineLine.coe_ofUnimodular, cyclicSubmodule_le_iff]
    exact ⟨mkLower2 0 a 1, mkLower2_0a1_mul a X, mkLower2_0a1_mul a Y⟩
  have hP2 : P ∈ TernionAffineLine.ofUnimodularOn hWZ hWbot hZbot := by
    rw [mem_ternionAffineLine_iff, TernionAffineLine.coe_ofUnimodularOn, cyclicSubmodule_le_iff]
    refine ⟨mkLower2 0 b 1, by rw [mkLower2_0a1_mul]; simp [hp₂₁_eq, hWbot],
      by rw [mkLower2_0a1_mul]; simp [hr₂₁_eq, hZbot]⟩
  rw [Configuration.parallel_iff]; rintro (heq | hdisj)
  · obtain ⟨u, huW, huZ⟩ := diag_proportional_of_cyclicSubmodule_eq (congrArg Subtype.val heq) 0
    exact hnp ⟨u, huW, huZ⟩
  · exact hdisj P ⟨hP1, hP2⟩
omit [Finite F] in
private lemma parallel_of_topDiag_prop {X Y W Z : TernionRing F}
    (hXY : IsUnimodularPair X Y) (hWZ : IsUnimodularPair W Z)
    (hWbot : W.1 1 1 = X.1 1 1) (hZbot : Z.1 1 1 = Y.1 1 1)
    (hprop : ∃ u : Fˣ, W.1 0 0 = u * X.1 0 0 ∧ Z.1 0 0 = u * Y.1 0 0) :
    Configuration.Parallel (TernionAffinePoint (X.1 1 1) (Y.1 1 1))
      (TernionAffineLine.ofUnimodular hXY) (TernionAffineLine.ofUnimodularOn hWZ hWbot hZbot) := by
  obtain ⟨u, huW, huZ⟩ := hprop
  let l₁ := TernionAffineLine.ofUnimodular hXY
  let l₂ := TernionAffineLine.ofUnimodularOn hWZ hWbot hZbot
  by_cases heq : l₁ = l₂
  · exact Or.inl heq
  · refine Or.inr fun P ⟨hP1, hP2⟩ ↦ heq ?_; obtain ⟨p₂₁, r₂₁, hP⟩ := P.2
    rw [mem_ternionAffineLine_iff, hP, TernionAffineLine.coe_ofUnimodular,
      cyclicSubmodule_le_iff] at hP1
    rw [mem_ternionAffineLine_iff, hP, TernionAffineLine.coe_ofUnimodularOn,
      cyclicSubmodule_le_iff] at hP2
    obtain ⟨A, hAX, hAY⟩ := hP1; obtain ⟨B, hBW, hBZ⟩ := hP2
    rw [eq_mkLower2 A, eq_mkLower2 X, mkLower2_mul, mkLower2_inj] at hAX
    rw [eq_mkLower2 A, eq_mkLower2 Y, mkLower2_mul, mkLower2_inj] at hAY
    rw [eq_mkLower2 B, eq_mkLower2 W, mkLower2_mul, mkLower2_inj] at hBW
    rw [eq_mkLower2 B, eq_mkLower2 Z, mkLower2_mul, mkLower2_inj] at hBZ
    have hbot := (isUnimodularPair_iff.mp hXY) 1
    have hb11 : B.1 1 1 ≠ 0 := fun hb0 ↦ hbot.elim
      (fun hx11 ↦ hx11 (by simpa [hb0, hWbot] using hBW.2.2.symm))
      (fun hy11 ↦ hy11 (by simpa [hb0, hZbot] using hBZ.2.2.symm))
    have hab11 : A.1 1 1 = B.1 1 1 := hbot.elim
      (fun hx11 ↦ mul_right_cancel₀ hx11 (hAX.2.2.trans (hWbot ▸ hBW.2.2).symm))
      (fun hy11 ↦ mul_right_cancel₀ hy11 (hAY.2.2.trans (hZbot ▸ hBZ.2.2).symm))
    let c : F := (B.1 1 1)⁻¹ * (A.1 1 0 - u * B.1 1 0)
    let U : TernionRing F := mkLower2 (u : F) c 1
    have hU : IsUnit U := isUnit_mkLower2_iff.mpr ⟨u.isUnit, isUnit_one⟩
    have hc_mul : B.1 1 1 * c = A.1 1 0 - u * B.1 1 0 := mul_inv_cancel_left₀ hb11 _
    have solve_row {X₀ W₀ : TernionRing F} {p₀ : F} (hW0 : W₀.1 0 0 = u * X₀.1 0 0)
        (hWbot0 : W₀.1 1 1 = X₀.1 1 1) (hA0 : A.1 1 0 * X₀.1 0 0 + A.1 1 1 * X₀.1 1 0 = p₀)
        (hB0 : B.1 1 0 * W₀.1 0 0 + B.1 1 1 * W₀.1 1 0 = p₀) : W₀ = U * X₀ := by
      rw [eq_mkLower2 W₀, eq_mkLower2 X₀, mkLower2_mul, mkLower2_inj]
      refine ⟨by rw [hW0, mul_comm (u : F)], ?_, by rw [hWbot0, one_mul]⟩
      have hlin : B.1 1 1 * (W₀.1 1 0 - (c * X₀.1 0 0 + 1 * X₀.1 1 0)) = 0 := by
        calc B.1 1 1 * (W₀.1 1 0 - (c * X₀.1 0 0 + 1 * X₀.1 1 0))
            = (B.1 1 1 * W₀.1 1 0 - B.1 1 1 * X₀.1 1 0) - (B.1 1 1 * c) * X₀.1 0 0 := by ring
          _ = ((p₀ - B.1 1 0 * W₀.1 0 0) - (p₀ - A.1 1 0 * X₀.1 0 0)) -
                (A.1 1 0 - u * B.1 1 0) * X₀.1 0 0 := by
              rw [hc_mul,
                show B.1 1 1 * W₀.1 1 0 = p₀ - B.1 1 0 * W₀.1 0 0 by linear_combination hB0,
                show B.1 1 1 * X₀.1 1 0 = p₀ - A.1 1 0 * X₀.1 0 0 by
                  rw [← hab11]; linear_combination hA0]
          _ = B.1 1 0 * (u * X₀.1 0 0 - W₀.1 0 0) := by ring
          _ = 0 := by rw [hW0, sub_self, mul_zero]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left hb11)
    have hUX := solve_row (p₀ := p₂₁) huW hWbot
      (by linear_combination hAX.2.1) (by linear_combination hBW.2.1)
    have hUY := solve_row (p₀ := r₂₁) huZ hZbot
      (by linear_combination hAY.2.1) (by linear_combination hBZ.2.1)
    exact TernionAffineLine.ext (by
      change cyclicSubmodule X Y = cyclicSubmodule W Z
      rw [hUX, hUY]; exact (cyclicSubmodule_unit_mul hU.unit X Y).symm)
omit [Finite F] in
/-- **General unnormalized Corollary 2(2).** Two unimodular pairs `(X, Y)` and `(W, Z)` sharing
the same `(2, 2)` entries generate parallel lines in `TernionAffineLine (X.1 1 1) (Y.1 1 1)` iff
`(W.1 0 0, Z.1 0 0) = u • (X.1 0 0, Y.1 0 0)` for some `u : Fˣ`. -/
theorem parallel_ofUnimodular_iff_exists_unit {X Y W Z : TernionRing F}
    (hXY : IsUnimodularPair X Y) (hWZ : IsUnimodularPair W Z)
    (hWbot : W.1 1 1 = X.1 1 1) (hZbot : Z.1 1 1 = Y.1 1 1) :
    Configuration.Parallel (TernionAffinePoint (X.1 1 1) (Y.1 1 1))
      (TernionAffineLine.ofUnimodular hXY) (TernionAffineLine.ofUnimodularOn hWZ hWbot hZbot) ↔
      ∃ u : Fˣ, W.1 0 0 = u * X.1 0 0 ∧ Z.1 0 0 = u * Y.1 0 0 :=
  ⟨fun hpar ↦ by by_contra hnp; exact not_parallel_of_topDiag_nonprop hXY hWZ hWbot hZbot hnp hpar,
    parallel_of_topDiag_prop hXY hWZ hWbot hZbot⟩
omit [Finite F] in
private lemma topDiag_eq_of_canonical_prop {X Y W Z : TernionRing F}
    (hcanXY : IsTernionCanonicalUnimodularPair X Y) (hcanWZ : IsTernionCanonicalUnimodularPair W Z)
    (hWbot : W.1 1 1 = X.1 1 1) (hZbot : Z.1 1 1 = Y.1 1 1)
    {u : Fˣ} (huW : W.1 0 0 = u * X.1 0 0) (huZ : Z.1 0 0 = u * Y.1 0 0) :
    X.1 0 0 = W.1 0 0 ∧ Y.1 0 0 = Z.1 0 0 := by
  rcases hcanXY with ⟨y₁₁, y₂₁, rfl, rfl⟩ | ⟨x₂₁, rfl, rfl⟩ | ⟨x₁₁, x₂₁, k, rfl, rfl⟩ |
      ⟨y₂₁, k, rfl, rfl⟩ <;>
    rcases hcanWZ with ⟨z₁₁, z₂₁, rfl, rfl⟩ | ⟨w₂₁, rfl, rfl⟩ | ⟨w₁₁, w₂₁, k', rfl, rfl⟩ |
      ⟨z₂₁, k', rfl, rfl⟩ <;>
    simp only [mkLower2_apply_00, mkLower2_apply_11, ← mkLower2_one] at huW huZ hWbot hZbot ⊢
  all_goals try first | exact False.elim (one_ne_zero hZbot) |
    exact False.elim (one_ne_zero hZbot.symm)
  · have hu1 : (u : F) = 1 := by simpa using huW.symm
    rw [hu1, one_mul] at huZ; exact ⟨by simp, huZ.symm⟩
  · exfalso; rw [mul_one] at huW; exact u.ne_zero huW.symm
  · exfalso; rw [mul_zero] at huW; exact one_ne_zero huW
  · have hu1 : (u : F) = 1 := by simpa using huZ.symm
    rw [hu1, one_mul] at huW; exact ⟨by simp, by simp⟩
  · have hu1 : (u : F) = 1 := by simpa using huZ.symm
    rw [hu1, one_mul] at huW; exact ⟨huW.symm, by simp⟩
  · exfalso; rw [mul_one] at huZ; exact u.ne_zero huZ.symm
  · exfalso; rw [mul_zero] at huZ; exact one_ne_zero huZ
  · have hu1 : (u : F) = 1 := by simpa using huW.symm
    rw [hu1, one_mul] at huZ; exact ⟨by simp, by simp⟩
omit [Finite F] in
/-- **Canonical-representative Corollary 2(2).** Under `IsTernionCanonicalUnimodularPair`, two
unimodular pairs `(X, Y)` and `(W, Z)` sharing `(2, 2)` entries generate parallel lines iff
`X.1 0 0 = W.1 0 0 ∧ Y.1 0 0 = Z.1 0 0`. -/
theorem parallel_ofUnimodular_iff_of_canonical {X Y W Z : TernionRing F}
    (hXY : IsUnimodularPair X Y) (hWZ : IsUnimodularPair W Z)
    (hWbot : W.1 1 1 = X.1 1 1) (hZbot : Z.1 1 1 = Y.1 1 1)
    (hcanXY : IsTernionCanonicalUnimodularPair X Y)
    (hcanWZ : IsTernionCanonicalUnimodularPair W Z) :
    Configuration.Parallel (TernionAffinePoint (X.1 1 1) (Y.1 1 1))
      (TernionAffineLine.ofUnimodular hXY) (TernionAffineLine.ofUnimodularOn hWZ hWbot hZbot) ↔
      X.1 0 0 = W.1 0 0 ∧ Y.1 0 0 = Z.1 0 0 := by
  rw [parallel_ofUnimodular_iff_exists_unit hXY hWZ hWbot hZbot]
  exact ⟨fun ⟨_, huW, huZ⟩ ↦ topDiag_eq_of_canonical_prop hcanXY hcanWZ hWbot hZbot huW huZ,
    fun ⟨hx, hy⟩ ↦ ⟨1, by simp [hx], by simp [hy]⟩⟩
omit [Finite F] in
/-- **General unnormalized Corollary 2(3).** Two unimodular pairs `(X, Y)` and `(W, Z)` sharing
all four corner entries `(x₁₁, y₁₁, x₂₂, y₂₂)` generate distinct parallel lines iff
`(W.1 1 0 - X.1 1 0) * Y.1 0 0 ≠ (Z.1 1 0 - Y.1 1 0) * X.1 0 0`. -/
theorem ne_and_parallel_ofUnimodular_iff {X Y W Z : TernionRing F}
    (hXY : IsUnimodularPair X Y) (hWZ : IsUnimodularPair W Z)
    (hWtop : W.1 0 0 = X.1 0 0) (hZtop : Z.1 0 0 = Y.1 0 0)
    (hWbot : W.1 1 1 = X.1 1 1) (hZbot : Z.1 1 1 = Y.1 1 1) :
    (TernionAffineLine.ofUnimodular hXY ≠ TernionAffineLine.ofUnimodularOn hWZ hWbot hZbot ∧
      Configuration.Parallel (TernionAffinePoint (X.1 1 1) (Y.1 1 1))
        (TernionAffineLine.ofUnimodular hXY) (TernionAffineLine.ofUnimodularOn hWZ hWbot hZbot)) ↔
      (W.1 1 0 - X.1 1 0) * Y.1 0 0 ≠ (Z.1 1 0 - Y.1 1 0) * X.1 0 0 := by
  have hpar : Configuration.Parallel (TernionAffinePoint (X.1 1 1) (Y.1 1 1))
      (TernionAffineLine.ofUnimodular hXY) (TernionAffineLine.ofUnimodularOn hWZ hWbot hZbot) :=
    (parallel_ofUnimodular_iff_exists_unit hXY hWZ hWbot hZbot).mpr
      ⟨1, by simp [hWtop], by simp [hZtop]⟩
  simp only [hpar, and_true, ne_eq, not_iff_not, TernionAffineLine.ext_iff,
    TernionAffineLine.coe_ofUnimodular, TernionAffineLine.coe_ofUnimodularOn]
  rw [eq_comm, cyclicSubmodule_eq_iff_of_isUnimodularPair hXY]; constructor
  · rintro ⟨u, huW, huZ⟩
    rw [eq_mkLower2 u.1, eq_mkLower2 X, eq_mkLower2 W, mkLower2_mul, mkLower2_inj] at huW
    rw [eq_mkLower2 u.1, eq_mkLower2 Y, eq_mkLower2 Z, mkLower2_mul, mkLower2_inj] at huZ
    have hu1 : u.1.1 0 0 = 1 := ((isUnimodularPair_iff.mp hXY) 0).elim
      (fun hx ↦ mul_right_cancel₀ hx (by rw [huW.1.symm, hWtop, one_mul]))
      (fun hy ↦ mul_right_cancel₀ hy (by rw [huZ.1.symm, hZtop, one_mul]))
    have hu2 : u.1.1 1 1 = 1 := ((isUnimodularPair_iff.mp hXY) 1).elim
      (fun hx ↦ mul_right_cancel₀ hx (by rw [huW.2.2.symm, hWbot, one_mul]))
      (fun hy ↦ mul_right_cancel₀ hy (by rw [huZ.2.2.symm, hZbot, one_mul]))
    have hw10 : W.1 1 0 = u.1.1 1 0 * X.1 0 0 + X.1 1 0 := by
      have h : W.1 1 0 = u.1.1 1 0 * X.1 0 0 + u.1.1 1 1 * X.1 1 0 := huW.2.1
      rw [hu2, one_mul] at h; exact h
    have hz10 : Z.1 1 0 = u.1.1 1 0 * Y.1 0 0 + Y.1 1 0 := by
      have h : Z.1 1 0 = u.1.1 1 0 * Y.1 0 0 + u.1.1 1 1 * Y.1 1 0 := huZ.2.1
      rw [hu2, one_mul] at h; exact h
    rw [hw10, hz10]; ring
  · intro heq
    have build_unit (b : F) (hbX : b * X.1 0 0 = W.1 1 0 - X.1 1 0)
        (hbY : b * Y.1 0 0 = Z.1 1 0 - Y.1 1 0) :
        ∃ u : (TernionRing F)ˣ, W = u.1 * X ∧ Z = u.1 * Y := by
      let U : TernionRing F := mkLower2 1 b 1
      have hU : IsUnit U := isUnit_mkLower2_iff.mpr ⟨isUnit_one, isUnit_one⟩
      refine ⟨hU.unit, ?_, ?_⟩
      · conv_lhs => rw [eq_mkLower2 W, hWtop, hWbot]
        conv_rhs => rw [eq_mkLower2 X]
        rw [IsUnit.unit_spec, mkLower2_mul, mkLower2_inj]
        exact ⟨by ring, by rw [one_mul, hbX]; ring, by ring⟩
      · conv_lhs => rw [eq_mkLower2 Z, hZtop, hZbot]
        conv_rhs => rw [eq_mkLower2 Y]
        rw [IsUnit.unit_spec, mkLower2_mul, mkLower2_inj]
        exact ⟨by ring, by rw [one_mul, hbY]; ring, by ring⟩
    rcases (isUnimodularPair_iff.mp hXY) 0 with hx | hy
    · refine build_unit ((W.1 1 0 - X.1 1 0) * (X.1 0 0)⁻¹) (inv_mul_cancel_right₀ hx _) ?_
      calc (W.1 1 0 - X.1 1 0) * (X.1 0 0)⁻¹ * Y.1 0 0
          = ((W.1 1 0 - X.1 1 0) * Y.1 0 0) * (X.1 0 0)⁻¹ := by ring
        _ = ((Z.1 1 0 - Y.1 1 0) * X.1 0 0) * (X.1 0 0)⁻¹ := by rw [heq]
        _ = Z.1 1 0 - Y.1 1 0 := mul_inv_cancel_right₀ hx _
    · refine build_unit ((Z.1 1 0 - Y.1 1 0) * (Y.1 0 0)⁻¹) ?_ (inv_mul_cancel_right₀ hy _)
      calc (Z.1 1 0 - Y.1 1 0) * (Y.1 0 0)⁻¹ * X.1 0 0
          = ((Z.1 1 0 - Y.1 1 0) * X.1 0 0) * (Y.1 0 0)⁻¹ := by ring
        _ = ((W.1 1 0 - X.1 1 0) * Y.1 0 0) * (Y.1 0 0)⁻¹ := by rw [heq]
        _ = W.1 1 0 - X.1 1 0 := mul_inv_cancel_right₀ hy _
omit [Finite F] in
/-- **Canonical-representative Corollary 2(3).** Under `IsTernionCanonicalUnimodularPair`, two
unimodular pairs `(X, Y)` and `(W, Z)` sharing all four corner entries generate distinct parallel
lines iff `X.1 1 0 ≠ W.1 1 0 ∨ Y.1 1 0 ≠ Z.1 1 0`. -/
theorem ne_and_parallel_ofUnimodular_iff_of_canonical {X Y W Z : TernionRing F}
    (hXY : IsUnimodularPair X Y) (hWZ : IsUnimodularPair W Z)
    (hWtop : W.1 0 0 = X.1 0 0) (hZtop : Z.1 0 0 = Y.1 0 0)
    (hWbot : W.1 1 1 = X.1 1 1) (hZbot : Z.1 1 1 = Y.1 1 1)
    (hcanXY : IsTernionCanonicalUnimodularPair X Y)
    (hcanWZ : IsTernionCanonicalUnimodularPair W Z) :
    (TernionAffineLine.ofUnimodular hXY ≠ TernionAffineLine.ofUnimodularOn hWZ hWbot hZbot ∧
      Configuration.Parallel (TernionAffinePoint (X.1 1 1) (Y.1 1 1))
        (TernionAffineLine.ofUnimodular hXY) (TernionAffineLine.ofUnimodularOn hWZ hWbot hZbot)) ↔
      X.1 1 0 ≠ W.1 1 0 ∨ Y.1 1 0 ≠ Z.1 1 0 := by
  rw [ne_and_parallel_ofUnimodular_iff hXY hWZ hWtop hZtop hWbot hZbot]
  rcases hcanXY with ⟨y₁₁, y₂₁, rfl, rfl⟩ | ⟨x₂₁, rfl, rfl⟩ | ⟨x₁₁, x₂₁, k, rfl, rfl⟩ |
      ⟨y₂₁, k, rfl, rfl⟩ <;>
    rcases hcanWZ with ⟨z₁₁, z₂₁, rfl, rfl⟩ | ⟨w₂₁, rfl, rfl⟩ | ⟨w₁₁, w₂₁, k', rfl, rfl⟩ |
      ⟨z₂₁, k', rfl, rfl⟩ <;>
    simp only [mkLower2_apply_00, mkLower2_apply_10, mkLower2_apply_11, ← mkLower2_one,
      sub_zero, sub_self, mul_zero, zero_mul, mul_one, ne_eq] at hWtop hZtop hWbot hZbot ⊢
  all_goals try first | exact False.elim (one_ne_zero hZtop) |
    exact False.elim (one_ne_zero hWtop) | exact False.elim (one_ne_zero hZbot) |
    exact False.elim (one_ne_zero hZtop.symm) | exact False.elim (one_ne_zero hWtop.symm) |
    exact False.elim (one_ne_zero hZbot.symm)
  all_goals simp [sub_eq_zero, eq_comm]
end CorTwoField

section CorTwoErrata
private lemma unimod_zmodThree_one_zero : IsUnimodularPair (1 : TernionRing (ZMod 3)) 0 := by
  rw [← mkLower2_one, ← mkLower2_zero, isUnimodularPair_iff, Fin.forall_fin_two]; simp
private lemma unimod_zmodThree_two_two_zero :
    IsUnimodularPair (mkLower2 (2 : ZMod 3) 0 2) 0 := by
  rw [← mkLower2_zero, isUnimodularPair_iff, Fin.forall_fin_two]
  simp [show (2 : ZMod 3) ≠ 0 by decide]
private lemma unimod_zmodThree_two_one_zero :
    IsUnimodularPair (mkLower2 (2 : ZMod 3) 0 1) 0 := by
  rw [← mkLower2_zero, isUnimodularPair_iff, Fin.forall_fin_two]
  simp [show (2 : ZMod 3) ≠ 0 by decide]
private lemma unimod_zmodTwo_one_zero : IsUnimodularPair (1 : TernionRing (ZMod 2)) 0 := by
  rw [← mkLower2_one, ← mkLower2_zero, isUnimodularPair_iff, Fin.forall_fin_two]; simp
private lemma unimod_zmodTwo_lower_one_one_zero :
    IsUnimodularPair (mkLower2 (1 : ZMod 2) 1 1) 0 := by
  rw [← mkLower2_zero, isUnimodularPair_iff, Fin.forall_fin_two]; simp
/-- **Counterexample to literal Corollary 2(1) over `ZMod 3`.** Over `ZMod 3`, `(1, 0)` and
`(mkLower2 2 0 2, 0)` generate the same line of `ternionAffineLineSet 1 0`, yet their `(2, 2)`
entries `1` and `2` differ. -/
theorem not_forall_same_ternionAffinePlane_iff_diag_eq_zmodThree :
    ¬ (∀ (X Y W Z : TernionRing (ZMod 3)) (hXY : IsUnimodularPair X Y)
        (hWZ : IsUnimodularPair W Z),
        (∃ p₂₂ r₂₂ : ZMod 3, (p₂₂ ≠ 0 ∨ r₂₂ ≠ 0) ∧
          (LowerTriangularProjectiveLine.mkPoint hXY).1 ∈ ternionAffineLineSet p₂₂ r₂₂ ∧
          (LowerTriangularProjectiveLine.mkPoint hWZ).1 ∈ ternionAffineLineSet p₂₂ r₂₂) ↔
          X.1 1 1 = W.1 1 1 ∧ Y.1 1 1 = Z.1 1 1) := by
  intro hall
  have hiff := (hall _ _ _ _ unimod_zmodThree_one_zero unimod_zmodThree_two_two_zero).mp
    ((exists_mem_ternionAffineLineSet_iff_exists_unit
      unimod_zmodThree_one_zero unimod_zmodThree_two_two_zero).mpr
        ⟨Units.mk0 2 (by decide), by simp [← mkLower2_one], by simp⟩)
  exact absurd (by simpa [← mkLower2_one] using hiff.1 : (1 : ZMod 3) = 2) (by decide)
/-- **Counterexample to literal Corollary 2(2) over `ZMod 3`.** Over `ZMod 3`, `(1, 0)` and
`(mkLower2 2 0 1, 0)` share `(2, 2)` entries `(1, 0)` and represent parallel lines in
`TernionAffineLine 1 0`, yet their `(1, 1)` entries `1` and `2` differ. -/
theorem not_forall_parallel_ofUnimodular_iff_diag_eq_zmodThree :
    ¬ (∀ (X Y W Z : TernionRing (ZMod 3)) (hXY : IsUnimodularPair X Y)
        (hWZ : IsUnimodularPair W Z) (hWbot : W.1 1 1 = X.1 1 1) (hZbot : Z.1 1 1 = Y.1 1 1),
        Configuration.Parallel (TernionAffinePoint (X.1 1 1) (Y.1 1 1))
          (TernionAffineLine.ofUnimodular hXY) (TernionAffineLine.ofUnimodularOn hWZ hWbot hZbot) ↔
          X.1 0 0 = W.1 0 0 ∧ Y.1 0 0 = Z.1 0 0) := by
  intro hall
  have hiff := (hall _ _ _ _ unimod_zmodThree_one_zero unimod_zmodThree_two_one_zero
    rfl rfl).mp ((parallel_ofUnimodular_iff_exists_unit
      unimod_zmodThree_one_zero unimod_zmodThree_two_one_zero rfl rfl).mpr
        ⟨Units.mk0 2 (by decide), by simp [← mkLower2_one], by simp⟩)
  exact absurd (by simpa [← mkLower2_one] using hiff.1 : (1 : ZMod 3) = 2) (by decide)
/-- **Counterexample to literal Corollary 2(3) over `ZMod 2`.** Over `ZMod 2`, `(1, 0)` and
`(mkLower2 1 1 1, 0)` share all four corner entries and differ in `(2, 1)` entries `0 ≠ 1`, yet
generate the exact same line in `TernionAffineLine 1 0`. -/
theorem not_forall_ne_and_parallel_ofUnimodular_iff_subdiag_ne_zmodTwo :
    ¬ (∀ (X Y W Z : TernionRing (ZMod 2)) (hXY : IsUnimodularPair X Y)
        (hWZ : IsUnimodularPair W Z) (_hWtop : W.1 0 0 = X.1 0 0) (_hZtop : Z.1 0 0 = Y.1 0 0)
        (hWbot : W.1 1 1 = X.1 1 1) (hZbot : Z.1 1 1 = Y.1 1 1),
        (TernionAffineLine.ofUnimodular hXY ≠ TernionAffineLine.ofUnimodularOn hWZ hWbot hZbot ∧
          Configuration.Parallel (TernionAffinePoint (X.1 1 1) (Y.1 1 1))
            (TernionAffineLine.ofUnimodular hXY)
            (TernionAffineLine.ofUnimodularOn hWZ hWbot hZbot)) ↔
          X.1 1 0 ≠ W.1 1 0 ∨ Y.1 1 0 ≠ Z.1 1 0) := by
  intro hall
  have hres := (hall _ _ _ _ unimod_zmodTwo_one_zero unimod_zmodTwo_lower_one_one_zero
    (by simp [← mkLower2_one]) rfl (by simp [← mkLower2_one]) rfl).mpr
    (Or.inl (by simp [← mkLower2_one]))
  apply hres.1; ext1
  change cyclicSubmodule (1 : TernionRing (ZMod 2)) 0 = cyclicSubmodule (mkLower2 1 1 1) 0
  have hu : IsUnit (mkLower2 (1 : ZMod 2) 1 1) := isUnit_mkLower2_iff.mpr ⟨isUnit_one, isUnit_one⟩
  simpa using (cyclicSubmodule_unit_mul hu.unit (1 : TernionRing (ZMod 2)) 0).symm
end CorTwoErrata
end CorollaryTwo

/-! ### 4. Theorem 4: Projective completion via Jacobson points and outlier line at infinity -/

section TheoremFour
/-- Point at infinity `T(R)(x₁₁ E₂₁, y₁₁ E₂₁)` associated with parallel class `(x₁₁, y₁₁)`. -/
@[expose] def ternionInfinityPoint {R : Type*} [Ring R] (x₁₁ y₁₁ : R) : TernionSub R :=
  cyclicSubmodule (mkLower2 0 x₁₁ 0) (mkLower2 0 y₁₁ 0)
/-- Definitional unfolding of `ternionInfinityPoint`. -/
theorem ternionInfinityPoint_def {R : Type*} [Ring R] (x₁₁ y₁₁ : R) :
    ternionInfinityPoint x₁₁ y₁₁ = cyclicSubmodule (mkLower2 0 x₁₁ 0) (mkLower2 0 y₁₁ 0) := rfl
/-- The outlier line at infinity `T(R)(x₂₂ E₁₁ + y₂₂ E₂₁, y₂₂ E₁₁ + δ_{y₂₂,0} E₂₁)` associated
with the ternion affine plane `(x₂₂, y₂₂)`. -/
@[expose] noncomputable def ternionInfinityLine {R : Type*} [Ring R] (x₂₂ y₂₂ : R) :
    TernionSub R := by
  classical
  exact cyclicSubmodule (mkLower2 x₂₂ y₂₂ 0) (mkLower2 y₂₂ (if y₂₂ = 0 then 1 else 0) 0)
/-- Definitional unfolding of `ternionInfinityLine`. -/
theorem ternionInfinityLine_def {R : Type*} [Ring R] (x₂₂ y₂₂ : R) :
    ternionInfinityLine x₂₂ y₂₂ =
      let _ := Classical.decEq R
      cyclicSubmodule (mkLower2 x₂₂ y₂₂ 0) (mkLower2 y₂₂ (if y₂₂ = 0 then 1 else 0) 0) := rfl
/-- **Theorem 4(1) inclusion.** For all `X, Y : TernionRing R`, `ternionInfinityPoint (X.1 0 0)
(Y.1 0 0) ≤ cyclicSubmodule X Y`. -/
theorem ternionInfinityPoint_le_cyclicSubmodule {R : Type*} [Ring R] (X Y : TernionRing R) :
    ternionInfinityPoint (X.1 0 0) (Y.1 0 0) ≤ cyclicSubmodule X Y := by
  rw [ternionInfinityPoint_def, cyclicSubmodule_le_iff]
  exact ⟨mkLower2 0 1 0, mkLower2_010_mul X, mkLower2_010_mul Y⟩
/-- Over a field `F`, when `y₂₂ = 0` and `x₂₂ ≠ 0`, `ternionInfinityLine x₂₂ 0` equals
`ternionOutlierFirst F`. -/
theorem ternionInfinityLine_eq_ternionOutlierFirst {F : Type*} [Field F] {x₂₂ : F} (hx : x₂₂ ≠ 0) :
    ternionInfinityLine x₂₂ 0 = ternionOutlierFirst F := by
  classical
  rw [ternionInfinityLine_def, ternionOutlierFirst_def]; simp only [↓reduceIte]
  exact le_antisymm
    (cyclicSubmodule_le_iff.mpr ⟨mkLower2 x₂₂ 0 1, by simp, by simp⟩)
    (cyclicSubmodule_le_iff.mpr ⟨mkLower2 x₂₂⁻¹ 0 1, by simp [inv_mul_cancel₀ hx], by simp⟩)
/-- Over a field `F`, when `y₂₂ ≠ 0`, `ternionInfinityLine x₂₂ y₂₂` equals
`ternionOutlierParam (x₂₂ * y₂₂⁻¹)`. -/
theorem ternionInfinityLine_eq_ternionOutlierParam {F : Type*} [Field F] {x₂₂ y₂₂ : F}
    (hy : y₂₂ ≠ 0) :
    ternionInfinityLine x₂₂ y₂₂ = ternionOutlierParam (x₂₂ * y₂₂⁻¹) := by
  classical
  rw [ternionInfinityLine_def, ternionOutlierParam_def]
  change cyclicSubmodule (mkLower2 x₂₂ y₂₂ 0)
    (mkLower2 y₂₂ (if y₂₂ = 0 then (1 : F) else 0) 0) = _
  split_ifs with h
  · exact absurd h hy
  · refine le_antisymm
      (cyclicSubmodule_le_iff.mpr ⟨mkLower2 y₂₂ 0 y₂₂, ?_, by simp⟩)
      (cyclicSubmodule_le_iff.mpr ⟨mkLower2 y₂₂⁻¹ 0 y₂₂⁻¹, ?_,
        by rw [mkLower2_mul]; simp [inv_mul_cancel₀ hy]⟩)
    · rw [mkLower2_mul, mkLower2_inj]
      exact ⟨by rw [mul_comm x₂₂ _, ← mul_assoc, mul_inv_cancel₀ hy, one_mul], by ring, by ring⟩
    · rw [mkLower2_mul, mkLower2_inj]
      exact ⟨by rw [mul_comm y₂₂⁻¹ x₂₂], by rw [inv_mul_cancel₀ hy]; ring, by ring⟩
section TheoremFourField
variable {F : Type*} [Field F] [Finite F]
omit [Finite F] in
/-- Over a finite field `F`, two unimodular lines in `TernionAffineLine (X.1 1 1) (Y.1 1 1)` are
parallel iff they contain the same Jacobson order-`q` point
`ternionInfinityPoint (X.1 0 0) (Y.1 0 0)`. -/
theorem parallel_ofUnimodular_iff_ternionInfinityPoint_eq {X Y W Z : TernionRing F}
    (hXY : IsUnimodularPair X Y) (hWZ : IsUnimodularPair W Z)
    (hWbot : W.1 1 1 = X.1 1 1) (hZbot : Z.1 1 1 = Y.1 1 1) :
    Configuration.Parallel (TernionAffinePoint (X.1 1 1) (Y.1 1 1))
      (TernionAffineLine.ofUnimodular hXY) (TernionAffineLine.ofUnimodularOn hWZ hWbot hZbot) ↔
      ternionInfinityPoint (X.1 0 0) (Y.1 0 0) = ternionInfinityPoint (W.1 0 0) (Z.1 0 0) := by
  rw [parallel_ofUnimodular_iff_exists_unit hXY hWZ hWbot hZbot,
    ternionInfinityPoint_def, ternionInfinityPoint_def, eq_comm]
  have hor : X.1 0 0 ≠ 0 ∨ (0 : F) ≠ 0 ∨ Y.1 0 0 ≠ 0 ∨ (0 : F) ≠ 0 :=
    ((isUnimodularPair_iff.mp hXY) 0).elim Or.inl (Or.inr ∘ Or.inr ∘ Or.inl)
  rw [cyclicSubmodule_bottomRow_eq_iff hor]
  exact ⟨fun ⟨u, hw, hz⟩ ↦ ⟨u, hw, mul_zero _ |>.symm, hz, mul_zero _ |>.symm⟩,
    fun h ↦ by obtain ⟨u, hw, -, hz, -⟩ := h; exact ⟨u, hw, hz⟩⟩
/-- **Theorem 4(2), outlier property.** For `hx : x₂₂ ≠ 0 ∨ y₂₂ ≠ 0`, `ternionInfinityLine x₂₂ y₂₂`
is a free cyclic submodule generated by an outlier. -/
theorem ternionInfinityLine_isFree_and_outlier {x₂₂ y₂₂ : F} (hx : x₂₂ ≠ 0 ∨ y₂₂ ≠ 0) :
    IsFreeCyclicSubmodule (ternionInfinityLine x₂₂ y₂₂) ∧
      ∃ A B, IsOutlier A B ∧ ternionInfinityLine x₂₂ y₂₂ = cyclicSubmodule A B := by
  have hout := setOf_isFreeCyclicSubmodule_isOutlier_eq F
  by_cases hy : y₂₂ = 0
  · subst hy; rw [ternionInfinityLine_eq_ternionOutlierFirst (hx.resolve_right (not_not.mpr rfl))]
    exact (Set.ext_iff.mp hout _).mpr (Or.inl rfl)
  · rw [ternionInfinityLine_eq_ternionOutlierParam hy]
    exact (Set.ext_iff.mp hout _).mpr (Or.inr ⟨x₂₂ * y₂₂⁻¹, rfl⟩)
/-- Every Jacobson order-`q` cyclic submodule `M` is contained in `ternionInfinityLine x₂₂ y₂₂`
when `x₂₂ ≠ 0 ∨ y₂₂ ≠ 0`. -/
theorem isTernionJacobsonOrderQSubmodule_le_ternionInfinityLine {x₂₂ y₂₂ : F}
    (hx : x₂₂ ≠ 0 ∨ y₂₂ ≠ 0) {M : TernionSub F} (hM : IsTernionJacobsonOrderQSubmodule M) :
    M ≤ ternionInfinityLine x₂₂ y₂₂ := by
  obtain ⟨hfree, A, B, hout, hL⟩ := ternionInfinityLine_isFree_and_outlier hx
  exact hM.le_of_isFreeCyclicSubmodule_not_unimodular hfree ⟨A, B, hout.not_isUnimodularPair, hL⟩
/-- In particular, every `ternionInfinityPoint x₁₁ y₁₁` (`x₁₁ ≠ 0 ∨ y₁₁ ≠ 0`) lies in
`ternionInfinityLine x₂₂ y₂₂` when `x₂₂ ≠ 0 ∨ y₂₂ ≠ 0`. -/
theorem ternionInfinityPoint_le_ternionInfinityLine {x₂₂ y₂₂ x₁₁ y₁₁ : F}
    (hx : x₂₂ ≠ 0 ∨ y₂₂ ≠ 0) (h11 : x₁₁ ≠ 0 ∨ y₁₁ ≠ 0) :
    ternionInfinityPoint x₁₁ y₁₁ ≤ ternionInfinityLine x₂₂ y₂₂ := by
  have hJ : IsTernionJacobsonOrderQSubmodule (ternionInfinityPoint x₁₁ y₁₁) := by
    by_cases hy : y₁₁ = 0
    · have hx1 : x₁₁ ≠ 0 := h11.resolve_right (not_not.mpr hy)
      have heq : ternionInfinityPoint x₁₁ y₁₁ = ternionJacobsonFirst F := by
        rw [ternionInfinityPoint_def, hy, ternionJacobsonFirst_def, ← mkLower2_zero]
        exact (cyclicSubmodule_bottomRow_eq_iff (Or.inl one_ne_zero)).mpr
          ⟨Units.mk0 x₁₁ hx1, by simp, by simp, by simp, by simp⟩
      rw [heq, ← coe_ternionJacobsonOrderQEquiv_inl]
      exact (ternionJacobsonOrderQEquiv F (Sum.inl ())).2
    · have heq : ternionInfinityPoint x₁₁ y₁₁ = ternionJacobsonParam (y₁₁⁻¹ * x₁₁) := by
        rw [ternionInfinityPoint_def, ternionJacobsonParam_def]
        exact (cyclicSubmodule_bottomRow_eq_iff (Or.inr (Or.inr (Or.inl one_ne_zero)))).mpr
          ⟨Units.mk0 y₁₁ hy, by simp [mul_inv_cancel_left₀ hy], by simp, by simp, by simp⟩
      rw [heq, ← coe_ternionJacobsonOrderQEquiv_inr]
      exact (ternionJacobsonOrderQEquiv F (Sum.inr (y₁₁⁻¹ * x₁₁))).2
  exact isTernionJacobsonOrderQSubmodule_le_ternionInfinityLine hx hJ
private lemma isTernionAffineOrderQSubmodule_of_mem_ternionAffinePointSet {x₂₂ y₂₂ : F}
    (hx : x₂₂ ≠ 0 ∨ y₂₂ ≠ 0) {M : TernionSub F} (hM : M ∈ ternionAffinePointSet x₂₂ y₂₂) :
    IsTernionAffineOrderQSubmodule M := by
  have hmem : M ∈ ternionAffineFirstSet F ∪ ⋃ k : F, ternionAffineParamSet k := by
    by_cases hy : y₂₂ = 0
    · rw [hy, ternionAffinePointSet_eq_firstSet (hx.resolve_right (not_not.mpr hy))] at hM
      exact Or.inl hM
    · rw [ternionAffinePointSet_eq_paramSet hy] at hM
      exact Or.inr (Set.mem_iUnion.mpr ⟨y₂₂⁻¹ * x₂₂, hM⟩)
  rwa [← setOf_isTernionAffineOrderQSubmodule_eq] at hmem
/-- No submodule in `ternionAffinePointSet x₂₂ y₂₂` is contained in any outlier free cyclic
submodule (in particular `ternionInfinityLine x₂₂ y₂₂`). -/
theorem not_le_outlier_of_mem_ternionAffinePointSet {x₂₂ y₂₂ : F} (hx : x₂₂ ≠ 0 ∨ y₂₂ ≠ 0)
    {M L : TernionSub F} (hM : M ∈ ternionAffinePointSet x₂₂ y₂₂)
    (hfree : IsFreeCyclicSubmodule L) (hout : ∃ A B, IsOutlier A B ∧ L = cyclicSubmodule A B) :
    ¬ (M ≤ L) :=
  (isTernionAffineOrderQSubmodule_iff_not_le_outlier.mp
    (isTernionAffineOrderQSubmodule_of_mem_ternionAffinePointSet hx hM)).2.2 L hfree hout
/-- No submodule in `ternionAffinePointSet x₂₂ y₂₂` is contained in
`ternionInfinityLine x₂₂ y₂₂`. -/
theorem not_le_ternionInfinityLine_of_mem_ternionAffinePointSet {x₂₂ y₂₂ : F}
    (hx : x₂₂ ≠ 0 ∨ y₂₂ ≠ 0) {M : TernionSub F} (hM : M ∈ ternionAffinePointSet x₂₂ y₂₂) :
    ¬ (M ≤ ternionInfinityLine x₂₂ y₂₂) := by
  obtain ⟨hfree, A, B, hout, hL⟩ := ternionInfinityLine_isFree_and_outlier hx
  exact not_le_outlier_of_mem_ternionAffinePointSet hx hM hfree ⟨A, B, hout, hL⟩
end TheoremFourField

/-- Point carrier of the Theorem 4 projective closure: cyclic submodules of order `|F|` contained
in some line of `ternionAffineLineSet x₂₂ y₂₂`. -/
@[expose] def TernionProjectivePoint {R : Type*} [Ring R] (x₂₂ y₂₂ : R) : Type _ :=
  {M : TernionSub R // (∃ P R', M = cyclicSubmodule P R') ∧ Nat.card M = Nat.card R ∧
    ∃ L ∈ ternionAffineLineSet x₂₂ y₂₂, M ≤ L}
/-- Extensionality for `TernionProjectivePoint`. -/
@[ext] theorem TernionProjectivePoint.ext {R : Type*} [Ring R] {x₂₂ y₂₂ : R}
    {M₁ M₂ : TernionProjectivePoint x₂₂ y₂₂} (h : M₁.1 = M₂.1) : M₁ = M₂ := Subtype.ext h
/-- Generalized projective line carrier for Theorem 4 (and line 529 remark), appending an arbitrary
line at infinity `Linf` to `ternionAffineLineSet x₂₂ y₂₂`. -/
@[expose] def TernionClosureLine {R : Type*} [Ring R] (x₂₂ y₂₂ : R) (Linf : TernionSub R) :
    Type _ := {L : TernionSub R // L ∈ ternionAffineLineSet x₂₂ y₂₂ ∨ L = Linf}
/-- Extensionality for `TernionClosureLine`. -/
@[ext] theorem TernionClosureLine.ext {R : Type*} [Ring R] {x₂₂ y₂₂ : R} {Linf : TernionSub R}
    {L₁ L₂ : TernionClosureLine x₂₂ y₂₂ Linf} (h : L₁.1 = L₂.1) : L₁ = L₂ := Subtype.ext h
/-- Point-line incidence on `(TernionProjectivePoint x₂₂ y₂₂, TernionClosureLine x₂₂ y₂₂ Linf)`
given by submodule inclusion `M.1 ≤ L.1`. -/
instance instMembershipTernionClosure {R : Type*} [Ring R] (x₂₂ y₂₂ : R) (Linf : TernionSub R) :
    Membership (TernionProjectivePoint x₂₂ y₂₂) (TernionClosureLine x₂₂ y₂₂ Linf) :=
  ⟨fun L M ↦ M.1 ≤ L.1⟩
@[simp, grind =] theorem mem_ternionClosureLine_iff {R : Type*} [Ring R] {x₂₂ y₂₂ : R}
    {Linf : TernionSub R} {M : TernionProjectivePoint x₂₂ y₂₂}
    {L : TernionClosureLine x₂₂ y₂₂ Linf} : M ∈ L ↔ M.1 ≤ L.1 := Iff.rfl
/-- Canonical projective line carrier of Theorem 4, appending `ternionInfinityLine x₂₂ y₂₂`
to `ternionAffineLineSet x₂₂ y₂₂`. -/
@[expose] noncomputable def TernionProjectiveLine {R : Type*} [Ring R] (x₂₂ y₂₂ : R) : Type _ :=
  TernionClosureLine x₂₂ y₂₂ (ternionInfinityLine x₂₂ y₂₂)
/-- `Membership` on `(TernionProjectivePoint x₂₂ y₂₂, TernionProjectiveLine x₂₂ y₂₂)` given by
submodule inclusion `M.1 ≤ L.1`. -/
noncomputable instance instMembershipTernionProjective {R : Type*} [Ring R] (x₂₂ y₂₂ : R) :
    Membership (TernionProjectivePoint x₂₂ y₂₂) (TernionProjectiveLine x₂₂ y₂₂) :=
  instMembershipTernionClosure x₂₂ y₂₂ (ternionInfinityLine x₂₂ y₂₂)

section TheoremFourProof
variable {F : Type*} [Field F] [Finite F]

/-- Over a finite field `F`, for `x₂₂ ≠ 0 ∨ y₂₂ ≠ 0`, the projective point set of Theorem 4
equals `ternionAffinePointSet x₂₂ y₂₂ ∪ {M | IsTernionJacobsonOrderQSubmodule M}`. -/
theorem setOf_ternionProjectivePoint_eq {x₂₂ y₂₂ : F} (hx : x₂₂ ≠ 0 ∨ y₂₂ ≠ 0) :
    {M : TernionSub F | (∃ P R', M = cyclicSubmodule P R') ∧ Nat.card M = Nat.card F ∧
      ∃ L ∈ ternionAffineLineSet x₂₂ y₂₂, M ≤ L} =
      ternionAffinePointSet x₂₂ y₂₂ ∪ {M : TernionSub F | IsTernionJacobsonOrderQSubmodule M} := by
  ext M; simp only [Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨hcyc, hcard, L, hL, hML⟩
    rcases ((card_eq_card_iff_jacobson_xor_affine hcyc).1.mp hcard) with ⟨hJ, -⟩ | ⟨hAf, -⟩
    · exact Or.inr hJ
    · left; have hfreeL : IsFreeCyclicSubmodule L := hL.1
      have hMset : M ∈ ternionAffineFirstSet F ∪ ⋃ k : F, ternionAffineParamSet k := by
        rw [← setOf_isTernionAffineOrderQSubmodule_eq]; exact hAf
      by_cases hy : y₂₂ = 0
      · rw [hy, mem_ternionAffineLineSet_zero_iff (hx.resolve_right (not_not.mpr hy))] at hL
        obtain ⟨P, hP, rfl⟩ := hL
        rw [hy, ternionAffinePointSet_eq_firstSet (hx.resolve_right (not_not.mpr hy))]
        rcases hMset with h1 | hk
        · exact h1
        · obtain ⟨k, hk'⟩ := Set.mem_iUnion.mp hk
          obtain ⟨Q, hQ, hPQ⟩ :=
            (exists_mem_ternionProjLineParamSet_and_exclusive hk').2 P.1 hfreeL hML
          exact False.elim (Set.disjoint_left.mp
            (disjoint_ternionProjLineFirstSet_ternionProjLineParamSet k) hP (Subtype.ext hPQ ▸ hQ))
      · rw [mem_ternionAffineLineSet_ne_zero_iff hy] at hL; obtain ⟨P, hP, rfl⟩ := hL
        rw [ternionAffinePointSet_eq_paramSet hy]
        rcases hMset with h1 | hk
        · obtain ⟨Q, hQ, hPQ⟩ :=
            (exists_mem_ternionProjLineFirstSet_and_exclusive h1).2 P.1 hfreeL hML
          exact False.elim (Set.disjoint_left.mp
            (disjoint_ternionProjLineFirstSet_ternionProjLineParamSet (y₂₂⁻¹ * x₂₂)) hQ
            (Subtype.ext hPQ ▸ hP))
        · obtain ⟨k, hk'⟩ := Set.mem_iUnion.mp hk
          by_cases hkeq : k = y₂₂⁻¹ * x₂₂
          · exact hkeq ▸ hk'
          · obtain ⟨Q, hQ, hPQ⟩ :=
              (exists_mem_ternionProjLineParamSet_and_exclusive hk').2 P.1 hfreeL hML
            exact False.elim (Set.disjoint_left.mp
              (pairwise_disjoint_ternionProjLineParamSet hkeq) (Subtype.ext hPQ ▸ hQ) hP)
  · rintro (hM | hJ)
    · obtain ⟨hcard, P, R', -, hcyc⟩ :=
        isTernionAffineOrderQSubmodule_of_mem_ternionAffinePointSet hx hM
      refine ⟨⟨P, R', hcyc⟩, hcard, ?_⟩
      by_cases hy : y₂₂ = 0
      · subst hy; have hM1 : M ∈ ternionAffineFirstSet F := by
          rwa [← ternionAffinePointSet_eq_firstSet (hx.resolve_right (not_not.mpr rfl))]
        obtain ⟨Q, hQ, hMQ⟩ := (exists_mem_ternionProjLineFirstSet_and_exclusive hM1).1
        exact ⟨Q.1, (mem_ternionAffineLineSet_zero_iff (hx.resolve_right (not_not.mpr rfl))).mpr
          ⟨Q, hQ, rfl⟩, hMQ⟩
      · have hMk : M ∈ ternionAffineParamSet (y₂₂⁻¹ * x₂₂) := by
          rwa [← ternionAffinePointSet_eq_paramSet hy]
        obtain ⟨Q, hQ, hMQ⟩ := (exists_mem_ternionProjLineParamSet_and_exclusive hMk).1
        exact ⟨Q.1, (mem_ternionAffineLineSet_ne_zero_iff hy).mpr ⟨Q, hQ, rfl⟩, hMQ⟩
    · obtain ⟨⟨P, R', hcyc⟩, hcard, -⟩ := isTernionJacobsonOrderQSubmodule_iff_forall_mem.mp hJ
      refine ⟨⟨P, R', hcyc⟩, hcard, ?_⟩
      obtain ⟨⟨⟩ | m', hm'⟩ := (ternionJacobsonOrderQEquiv F).surjective ⟨M, hJ⟩
      · have hMeq : M = ternionJacobsonFirst F :=
            (congrArg Subtype.val hm').symm.trans coe_ternionJacobsonOrderQEquiv_inl
        rw [hMeq, ternionJacobsonFirst_def]; by_cases hy : y₂₂ = 0
        · subst hy; have hunim : IsUnimodularPair (1 : TernionRing F) 0 := by
            rw [← mkLower2_one, ← mkLower2_zero, isUnimodularPair_iff, Fin.forall_fin_two]; simp
          exact ⟨cyclicSubmodule 1 0, (mem_ternionAffineLineSet_zero_iff
            (hx.resolve_right (not_not.mpr rfl))).mpr ⟨LowerTriangularProjectiveLine.mkPoint hunim,
              Or.inl ⟨0, 0, by simp [mkLower2_zero]⟩, rfl⟩,
            cyclicSubmodule_le_iff.mpr ⟨mkLower2 0 1 0, by simp [← mkLower2_one], by simp⟩⟩
        · have hunim : IsUnimodularPair (mkLower2 1 0 (y₂₂⁻¹ * x₂₂)) (mkLower2 0 0 1) := by
            rw [isUnimodularPair_iff, Fin.forall_fin_two]; simp
          exact ⟨cyclicSubmodule (mkLower2 1 0 (y₂₂⁻¹ * x₂₂)) (mkLower2 0 0 1),
            (mem_ternionAffineLineSet_ne_zero_iff hy).mpr
              ⟨LowerTriangularProjectiveLine.mkPoint hunim, Or.inr ⟨0, rfl⟩, rfl⟩,
            cyclicSubmodule_le_iff.mpr ⟨mkLower2 0 1 0, by rw [mkLower2_mul, mkLower2_inj]; simp,
              by rw [← mkLower2_zero, mkLower2_mul, mkLower2_inj]; simp⟩⟩
      · have hMeq : M = ternionJacobsonParam m' :=
            (congrArg Subtype.val hm').symm.trans (coe_ternionJacobsonOrderQEquiv_inr m')
        rw [hMeq, ternionJacobsonParam_def]; by_cases hy : y₂₂ = 0
        · subst hy; by_cases hm0 : m' = 0
          · subst hm0; have hunim : IsUnimodularPair (mkLower2 (0 : F) 0 1) (mkLower2 1 0 0) := by
              rw [isUnimodularPair_iff, Fin.forall_fin_two]; simp
            exact ⟨cyclicSubmodule (mkLower2 0 0 1) (mkLower2 1 0 0),
              (mem_ternionAffineLineSet_zero_iff (hx.resolve_right (not_not.mpr rfl))).mpr
                ⟨LowerTriangularProjectiveLine.mkPoint hunim, Or.inr ⟨0, rfl⟩, rfl⟩,
              cyclicSubmodule_le_iff.mpr ⟨mkLower2 0 1 0,
                by rw [mkLower2_mul, mkLower2_inj]; simp,
                by rw [mkLower2_mul, mkLower2_inj]; simp⟩⟩
          · have hunim : IsUnimodularPair (1 : TernionRing F) (mkLower2 m'⁻¹ 0 0) := by
              rw [← mkLower2_one, isUnimodularPair_iff, Fin.forall_fin_two]; simp
            exact ⟨cyclicSubmodule 1 (mkLower2 m'⁻¹ 0 0),
              (mem_ternionAffineLineSet_zero_iff (hx.resolve_right (not_not.mpr rfl))).mpr
                ⟨LowerTriangularProjectiveLine.mkPoint hunim, Or.inl ⟨m'⁻¹, 0, rfl⟩, rfl⟩,
              cyclicSubmodule_le_iff.mpr ⟨mkLower2 0 m' 0,
                by rw [← mkLower2_one, mkLower2_mul, mkLower2_inj]; simp,
                by rw [mkLower2_mul, mkLower2_inj]; simp [mul_inv_cancel₀ hm0]⟩⟩
        · have hunim : IsUnimodularPair (mkLower2 m' 0 (y₂₂⁻¹ * x₂₂)) 1 := by
            rw [← mkLower2_one, isUnimodularPair_iff, Fin.forall_fin_two]; simp
          exact ⟨cyclicSubmodule (mkLower2 m' 0 (y₂₂⁻¹ * x₂₂)) 1,
            (mem_ternionAffineLineSet_ne_zero_iff hy).mpr
              ⟨LowerTriangularProjectiveLine.mkPoint hunim, Or.inl ⟨m', 0, rfl⟩, rfl⟩,
            cyclicSubmodule_le_iff.mpr ⟨mkLower2 0 1 0,
              by rw [mkLower2_mul, mkLower2_inj]; simp,
              by rw [← mkLower2_one, mkLower2_mul, mkLower2_inj]; simp⟩⟩
private noncomputable def ternionClosureDirTo [DecidableEq F] (y₂₂ : F) :
    F ⊕ Unit → {M : TernionSub F // IsTernionJacobsonOrderQSubmodule M}
  | Sum.inl m => if y₂₂ = 0 then if m = 0 then ternionJacobsonOrderQEquiv F (Sum.inl ())
      else ternionJacobsonOrderQEquiv F (Sum.inr m⁻¹) else ternionJacobsonOrderQEquiv F (Sum.inr m)
  | Sum.inr () => if y₂₂ = 0 then ternionJacobsonOrderQEquiv F (Sum.inr 0)
      else ternionJacobsonOrderQEquiv F (Sum.inl ())
private noncomputable def ternionClosureDirInv [DecidableEq F] (y₂₂ : F)
    (j : {M : TernionSub F // IsTernionJacobsonOrderQSubmodule M}) : F ⊕ Unit :=
  if y₂₂ = 0 then match (ternionJacobsonOrderQEquiv F).symm j with
    | Sum.inl () => Sum.inl 0 | Sum.inr k => if k = 0 then Sum.inr () else Sum.inl k⁻¹
  else match (ternionJacobsonOrderQEquiv F).symm j with
    | Sum.inl () => Sum.inr () | Sum.inr m => Sum.inl m
private noncomputable def ternionClosureDirEquiv {y₂₂ : F} :
    F ⊕ Unit ≃ {M : TernionSub F // IsTernionJacobsonOrderQSubmodule M} :=
  let _ := Classical.decEq F
  { toFun := ternionClosureDirTo y₂₂, invFun := ternionClosureDirInv y₂₂
    left_inv := fun s ↦ by
      rcases s with m | ⟨⟩ <;> dsimp [ternionClosureDirTo, ternionClosureDirInv]
      · by_cases hy : y₂₂ = 0
        · by_cases hm : m = 0 <;> simp [hy, hm, inv_inv]
        · simp [hy]
      · by_cases hy : y₂₂ = 0 <;> simp [hy]
    right_inv := fun j ↦ by
      obtain ⟨s, hs⟩ := (ternionJacobsonOrderQEquiv F).surjective j
      rw [← hs]; dsimp [ternionClosureDirTo, ternionClosureDirInv]
      rcases s with ⟨⟩ | k
      · by_cases hy : y₂₂ = 0 <;> simp [hy]
      · by_cases hy : y₂₂ = 0
        · by_cases hk : k = 0 <;> simp [hy, hk, inv_inv]
        · simp [hy] }
private lemma coe_ternionClosureDirEquiv_inl_zero_zero {y₂₂ m : F} (hy : y₂₂ = 0) (hm : m = 0) :
    (ternionClosureDirEquiv (y₂₂ := y₂₂) (Sum.inl m) : TernionSub F) = ternionJacobsonFirst F := by
  let _ := Classical.decEq F; change (ternionClosureDirTo y₂₂ (Sum.inl m) : TernionSub F) = _
  dsimp [ternionClosureDirTo]; simp [hy, hm]
private lemma coe_ternionClosureDirEquiv_inl_zero_ne {y₂₂ m : F} (hy : y₂₂ = 0) (hm : m ≠ 0) :
    (ternionClosureDirEquiv (y₂₂ := y₂₂) (Sum.inl m) : TernionSub F) =
      ternionJacobsonParam m⁻¹ := by
  let _ := Classical.decEq F; change (ternionClosureDirTo y₂₂ (Sum.inl m) : TernionSub F) = _
  dsimp [ternionClosureDirTo]; simp [hy, hm]
private lemma coe_ternionClosureDirEquiv_inl_ne_zero {y₂₂ : F} (hy : y₂₂ ≠ 0) (m : F) :
    (ternionClosureDirEquiv (y₂₂ := y₂₂) (Sum.inl m) : TernionSub F) = ternionJacobsonParam m := by
  let _ := Classical.decEq F; change (ternionClosureDirTo y₂₂ (Sum.inl m) : TernionSub F) = _
  dsimp [ternionClosureDirTo]; simp [hy]
private lemma coe_ternionClosureDirEquiv_inr_zero {y₂₂ : F} (hy : y₂₂ = 0) :
    (ternionClosureDirEquiv (y₂₂ := y₂₂) (Sum.inr ()) : TernionSub F) = ternionJacobsonParam 0 := by
  let _ := Classical.decEq F; change (ternionClosureDirTo y₂₂ (Sum.inr ()) : TernionSub F) = _
  dsimp [ternionClosureDirTo]; simp [hy]
private lemma coe_ternionClosureDirEquiv_inr_ne_zero {y₂₂ : F} (hy : y₂₂ ≠ 0) :
    (ternionClosureDirEquiv (y₂₂ := y₂₂) (Sum.inr ()) : TernionSub F) = ternionJacobsonFirst F := by
  let _ := Classical.decEq F; change (ternionClosureDirTo y₂₂ (Sum.inr ()) : TernionSub F) = _
  dsimp [ternionClosureDirTo]; simp [hy]
private noncomputable def ternionClosurePointEquiv {x₂₂ y₂₂ : F} (hx : x₂₂ ≠ 0 ∨ y₂₂ ≠ 0) :
    (F × F) ⊕ (F ⊕ Unit) ≃ TernionProjectivePoint x₂₂ y₂₂ :=
  let hset := setOf_ternionProjectivePoint_eq hx
  have memAff (p : TernionAffinePoint x₂₂ y₂₂) : p.1 ∈ {M : TernionSub F | (∃ P R', M =
      cyclicSubmodule P R') ∧ Nat.card M = Nat.card F ∧ ∃ L ∈ ternionAffineLineSet x₂₂ y₂₂,
      M ≤ L} := (Set.ext_iff.mp hset p.1).mpr (Or.inl p.2)
  have memJac (j : {M : TernionSub F // IsTernionJacobsonOrderQSubmodule M}) :
      j.1 ∈ {M : TernionSub F | (∃ P R', M = cyclicSubmodule P R') ∧ Nat.card M = Nat.card F ∧
        ∃ L ∈ ternionAffineLineSet x₂₂ y₂₂, M ≤ L} := (Set.ext_iff.mp hset j.1).mpr (Or.inr j.2)
  have hdisj : Disjoint (ternionAffinePointSet x₂₂ y₂₂)
      {M : TernionSub F | IsTernionJacobsonOrderQSubmodule M} := by
    rw [Set.disjoint_left]; intro M hM hJ
    obtain ⟨hfree, A, B, hout, hL⟩ := ternionInfinityLine_isFree_and_outlier hx
    exact not_le_outlier_of_mem_ternionAffinePointSet hx hM hfree ⟨A, B, hout, hL⟩
      (hJ.le_of_isFreeCyclicSubmodule_not_unimodular hfree ⟨A, B, hout.not_isUnimodularPair, hL⟩)
  let toFun : (F × F) ⊕ (F ⊕ Unit) → TernionProjectivePoint x₂₂ y₂₂
    | Sum.inl uv => ⟨(ternionAffinePointEquiv hx uv).1, memAff (ternionAffinePointEquiv hx uv)⟩
    | Sum.inr d => ⟨(ternionClosureDirEquiv (y₂₂ := y₂₂) d).1,
        memJac (ternionClosureDirEquiv (y₂₂ := y₂₂) d)⟩
  Equiv.ofBijective toFun
    ⟨by rintro (uv₁ | d₁) (uv₂ | d₂) h
        · exact congrArg Sum.inl ((ternionAffinePointEquiv hx).injective
            (Subtype.ext (by simpa [toFun] using congrArg Subtype.val h)))
        · exact False.elim (Set.disjoint_left.mp hdisj (ternionAffinePointEquiv hx uv₁).2
            ((by simpa [toFun] using congrArg Subtype.val h :
              (ternionAffinePointEquiv hx uv₁).1 = (ternionClosureDirEquiv (y₂₂ := y₂₂) d₂).1) ▸
              (ternionClosureDirEquiv (y₂₂ := y₂₂) d₂).2))
        · exact False.elim (Set.disjoint_left.mp hdisj (ternionAffinePointEquiv hx uv₂).2
            ((by simpa [toFun] using (congrArg Subtype.val h).symm :
              (ternionAffinePointEquiv hx uv₂).1 = (ternionClosureDirEquiv (y₂₂ := y₂₂) d₁).1) ▸
              (ternionClosureDirEquiv (y₂₂ := y₂₂) d₁).2))
        · exact congrArg Sum.inr (ternionClosureDirEquiv.injective
            (Subtype.ext (by simpa [toFun] using congrArg Subtype.val h))),
     by rintro ⟨M, hM⟩; rcases (Set.ext_iff.mp hset M).mp hM with hA | hJ
        · obtain ⟨uv, huv⟩ := (ternionAffinePointEquiv hx).surjective ⟨M, hA⟩
          exact ⟨Sum.inl uv, Subtype.ext (by simpa [toFun] using congrArg Subtype.val huv)⟩
        · obtain ⟨d, hd⟩ := (ternionClosureDirEquiv (y₂₂ := y₂₂)).surjective ⟨M, hJ⟩
          exact ⟨Sum.inr d, Subtype.ext (by simpa [toFun] using congrArg Subtype.val hd)⟩⟩
private lemma ternionAffineLineSet_disjoint_outlier {x₂₂ y₂₂ : F} (hx : x₂₂ ≠ 0 ∨ y₂₂ ≠ 0)
    {Linf : TernionSub F} (hfree : IsFreeCyclicSubmodule Linf)
    (hout : ∃ A B, IsOutlier A B ∧ Linf = cyclicSubmodule A B) :
    Linf ∉ ternionAffineLineSet x₂₂ y₂₂ := by
  rintro ⟨-, M, hM, hML⟩
  exact not_le_outlier_of_mem_ternionAffinePointSet hx hM hfree hout hML
private noncomputable def ternionClosureLineEquiv {x₂₂ y₂₂ : F} (hx : x₂₂ ≠ 0 ∨ y₂₂ ≠ 0)
    {Linf : TernionSub F} (hfree : IsFreeCyclicSubmodule Linf)
    (hout : ∃ A B, IsOutlier A B ∧ Linf = cyclicSubmodule A B) :
    ((F × F) ⊕ F) ⊕ Unit ≃ TernionClosureLine x₂₂ y₂₂ Linf :=
  let toFun : ((F × F) ⊕ F) ⊕ Unit → TernionClosureLine x₂₂ y₂₂ Linf
    | Sum.inl k => ⟨(ternionAffineLineEquiv hx k).1, Or.inl (ternionAffineLineEquiv hx k).2⟩
    | Sum.inr () => ⟨Linf, Or.inr rfl⟩
  Equiv.ofBijective toFun
    ⟨by rintro (k₁ | ⟨⟩) (k₂ | ⟨⟩) h
        · exact congrArg Sum.inl ((ternionAffineLineEquiv hx).injective
            (Subtype.ext (by simpa [toFun] using congrArg Subtype.val h)))
        · exact False.elim (ternionAffineLineSet_disjoint_outlier hx hfree hout
            ((by simpa [toFun] using congrArg Subtype.val h :
              (ternionAffineLineEquiv hx k₁).1 = Linf) ▸ (ternionAffineLineEquiv hx k₁).2))
        · exact False.elim (ternionAffineLineSet_disjoint_outlier hx hfree hout
            ((by simpa [toFun] using (congrArg Subtype.val h).symm :
              (ternionAffineLineEquiv hx k₂).1 = Linf) ▸ (ternionAffineLineEquiv hx k₂).2))
        · rfl,
     by rintro ⟨L, hL | rfl⟩
        · obtain ⟨k, hk⟩ := (ternionAffineLineEquiv hx).surjective ⟨L, hL⟩
          exact ⟨Sum.inl k, Subtype.ext (by simpa [toFun] using congrArg Subtype.val hk)⟩
        · exact ⟨Sum.inr (), rfl⟩⟩
private lemma ternionClosure_dir_inl_inl {x₂₂ y₂₂ : F} (hx : x₂₂ ≠ 0 ∨ y₂₂ ≠ 0)
    {Linf : TernionSub F} (hfree : IsFreeCyclicSubmodule Linf)
    (hout : ∃ A B, IsOutlier A B ∧ Linf = cyclicSubmodule A B) (m' m b : F) :
    ternionClosurePointEquiv hx (Sum.inr (Sum.inl m')) ∈
      ternionClosureLineEquiv hx hfree hout (Sum.inl (Sum.inl (m, b))) ↔ m' = m := by
  change (ternionClosureDirEquiv (y₂₂ := y₂₂) (Sum.inl m')).1 ≤
    (ternionAffineLineEquiv hx (Sum.inl (m, b))).1 ↔ m' = m
  by_cases hy : y₂₂ = 0
  · rw [coe_ternionAffineLineEquiv_zero hx hy, coe_ternionProjLineFirstEquiv_inl]
    by_cases hm' : m' = 0
    · subst hm'; rw [coe_ternionClosureDirEquiv_inl_zero_zero hy rfl, ternionJacobsonFirst_def,
        cyclicSubmodule_le_iff]
      refine ⟨fun ⟨A, hAX, hAY⟩ ↦ ?_, fun hm ↦ ?_⟩
      · rw [mul_one] at hAX; rw [hAX, mkLower2_mul] at hAY
        by_contra hne
        exact hne (by simpa using (congrFun (congrFun (congrArg Subtype.val hAY) 1) 0).symm)
      · subst hm; exact ⟨mkLower2 0 1 0, by simp [← mkLower2_one], by simp⟩
    · rw [coe_ternionClosureDirEquiv_inl_zero_ne hy hm', ternionJacobsonParam_def,
        cyclicSubmodule_le_iff]
      refine ⟨fun ⟨A, hAX, hAY⟩ ↦ ?_, fun hm ↦ ?_⟩
      · rw [mul_one] at hAX; rw [hAX, mkLower2_mul, mkLower2_inj] at hAY
        have hmul : m'⁻¹ * m = 1 := by simpa using hAY.2.1
        calc m' = m' * (m'⁻¹ * m) := by rw [hmul, mul_one]
          _ = m := mul_inv_cancel_left₀ hm' m
      · subst hm; exact ⟨mkLower2 0 m'⁻¹ 0, by simp [← mkLower2_one], by simp [inv_mul_cancel₀ hm']⟩
  · rw [coe_ternionClosureDirEquiv_inl_ne_zero hy, coe_ternionAffineLineEquiv_ne_zero hx hy,
      coe_ternionProjLineParamEquiv_inl, ternionJacobsonParam_def, cyclicSubmodule_le_iff]
    refine ⟨fun ⟨A, hAX, hAY⟩ ↦ ?_, fun hm ↦ ?_⟩
    · rw [mul_one] at hAY; rw [hAY, mkLower2_mul, mkLower2_inj] at hAX; simpa using hAX.2.1.symm
    · subst hm; exact ⟨mkLower2 0 1 0, by simp, by simp [← mkLower2_one]⟩
private lemma ternionClosure_dir_inl_inr {x₂₂ y₂₂ : F} (hx : x₂₂ ≠ 0 ∨ y₂₂ ≠ 0)
    {Linf : TernionSub F} (hfree : IsFreeCyclicSubmodule Linf)
    (hout : ∃ A B, IsOutlier A B ∧ Linf = cyclicSubmodule A B) (m' c : F) :
    ¬ (ternionClosurePointEquiv hx (Sum.inr (Sum.inl m')) ∈
      ternionClosureLineEquiv hx hfree hout (Sum.inl (Sum.inr c))) := by
  change ¬ ((ternionClosureDirEquiv (y₂₂ := y₂₂) (Sum.inl m')).1 ≤
    (ternionAffineLineEquiv hx (Sum.inr c)).1)
  by_cases hy : y₂₂ = 0
  · rw [coe_ternionAffineLineEquiv_zero hx hy, coe_ternionProjLineFirstEquiv_inr]
    by_cases hm' : m' = 0
    · rw [coe_ternionClosureDirEquiv_inl_zero_zero hy hm', ternionJacobsonFirst_def,
        cyclicSubmodule_le_iff]
      rintro ⟨A, hAX, hAY⟩
      rw [eq_mkLower2 A, mkLower2_mul, mkLower2_inj] at hAX
      rw [eq_mkLower2 A, ← mkLower2_zero, mkLower2_mul, mkLower2_inj] at hAY
      have h1 : A.1 1 0 * 0 + A.1 1 1 * c = 1 := hAX.2.1
      rw [show A.1 1 0 = 0 by simpa using hAY.2.1, show A.1 1 1 = 0 by simpa using hAX.2.2,
        zero_mul, zero_mul, add_zero] at h1; exact zero_ne_one h1
    · rw [coe_ternionClosureDirEquiv_inl_zero_ne hy hm', ternionJacobsonParam_def,
        cyclicSubmodule_le_iff]
      rintro ⟨A, hAX, hAY⟩; rw [eq_mkLower2 A, mkLower2_mul, mkLower2_inj] at hAX hAY
      have ha : A.1 1 0 = 1 := by simpa using hAY.2.1
      have h0 : A.1 1 1 = 0 := by simpa using hAX.2.2
      rw [ha, h0, zero_mul, add_zero, mul_zero] at hAX
      exact hm' (inv_eq_zero.mp (by simpa using hAX.2.1.symm))
  · rw [coe_ternionClosureDirEquiv_inl_ne_zero hy, coe_ternionAffineLineEquiv_ne_zero hx hy,
      coe_ternionProjLineParamEquiv_inr, ternionJacobsonParam_def, cyclicSubmodule_le_iff]
    rintro ⟨A, _, hAY⟩; rw [eq_mkLower2 A, mkLower2_mul, mkLower2_inj] at hAY
    have h1 : A.1 1 0 * 0 + A.1 1 1 * c = 1 := hAY.2.1
    rw [show A.1 1 1 = 0 by simpa using hAY.2.2, mul_zero, zero_mul, add_zero] at h1
    exact zero_ne_one h1
private lemma ternionClosure_dir_inr_inl {x₂₂ y₂₂ : F} (hx : x₂₂ ≠ 0 ∨ y₂₂ ≠ 0)
    {Linf : TernionSub F} (hfree : IsFreeCyclicSubmodule Linf)
    (hout : ∃ A B, IsOutlier A B ∧ Linf = cyclicSubmodule A B) (m b : F) :
    ¬ (ternionClosurePointEquiv hx (Sum.inr (Sum.inr ())) ∈
      ternionClosureLineEquiv hx hfree hout (Sum.inl (Sum.inl (m, b)))) := by
  change ¬ ((ternionClosureDirEquiv (y₂₂ := y₂₂) (Sum.inr ())).1 ≤
    (ternionAffineLineEquiv hx (Sum.inl (m, b))).1)
  by_cases hy : y₂₂ = 0
  · rw [coe_ternionClosureDirEquiv_inr_zero hy, coe_ternionAffineLineEquiv_zero hx hy,
      coe_ternionProjLineFirstEquiv_inl, ternionJacobsonParam_def, cyclicSubmodule_le_iff]
    rintro ⟨A, hAX, hAY⟩; rw [mul_one] at hAX; rw [hAX, mkLower2_mul, mkLower2_inj] at hAY
    exact zero_ne_one (α := F) (by simpa using hAY.2.1)
  · rw [coe_ternionClosureDirEquiv_inr_ne_zero hy, coe_ternionAffineLineEquiv_ne_zero hx hy,
      coe_ternionProjLineParamEquiv_inl, ternionJacobsonFirst_def, cyclicSubmodule_le_iff]
    rintro ⟨A, hAX, hAY⟩; rw [mul_one] at hAY
    rw [hAY, zero_mul, ← mkLower2_zero, mkLower2_inj] at hAX
    exact one_ne_zero (α := F) hAX.2.1.symm
private lemma ternionClosure_dir_inr_inr {x₂₂ y₂₂ : F} (hx : x₂₂ ≠ 0 ∨ y₂₂ ≠ 0)
    {Linf : TernionSub F} (hfree : IsFreeCyclicSubmodule Linf)
    (hout : ∃ A B, IsOutlier A B ∧ Linf = cyclicSubmodule A B) (c : F) :
    ternionClosurePointEquiv hx (Sum.inr (Sum.inr ())) ∈
      ternionClosureLineEquiv hx hfree hout (Sum.inl (Sum.inr c)) := by
  change (ternionClosureDirEquiv (y₂₂ := y₂₂) (Sum.inr ())).1 ≤
    (ternionAffineLineEquiv hx (Sum.inr c)).1
  by_cases hy : y₂₂ = 0
  · rw [coe_ternionClosureDirEquiv_inr_zero hy, coe_ternionAffineLineEquiv_zero hx hy,
      coe_ternionProjLineFirstEquiv_inr, ternionJacobsonParam_def, cyclicSubmodule_le_iff]
    exact ⟨mkLower2 0 1 0, by simp, by simp⟩
  · rw [coe_ternionClosureDirEquiv_inr_ne_zero hy, coe_ternionAffineLineEquiv_ne_zero hx hy,
      coe_ternionProjLineParamEquiv_inr, ternionJacobsonFirst_def, cyclicSubmodule_le_iff]
    exact ⟨mkLower2 0 1 0, by simp, by simp⟩
private lemma ternionClosure_dir_inf {y₂₂ : F} {Linf : TernionSub F}
    (hfree : IsFreeCyclicSubmodule Linf) (hout : ∃ A B, IsOutlier A B ∧ Linf = cyclicSubmodule A B)
    (d : F ⊕ Unit) : (ternionClosureDirEquiv (y₂₂ := y₂₂) d).1 ≤ Linf :=
  (ternionClosureDirEquiv (y₂₂ := y₂₂) d).2.le_of_isFreeCyclicSubmodule_not_unimodular
    hfree (let ⟨A, B, hO, hL⟩ := hout; ⟨A, B, hO.not_isUnimodularPair, hL⟩)

private noncomputable def ternionClosurePlaneData {x₂₂ y₂₂ : F} (hx : x₂₂ ≠ 0 ∨ y₂₂ ≠ 0)
    {Linf : TernionSub F} (hfree : IsFreeCyclicSubmodule Linf)
    (hout : ∃ A B, IsOutlier A B ∧ Linf = cyclicSubmodule A B) :
    let _ := ternionAffinePlane hx
    Configuration.Iso (TernionProjectivePoint x₂₂ y₂₂) (TernionClosureLine x₂₂ y₂₂ Linf)
      (Configuration.CompletionPoint (TernionAffinePoint x₂₂ y₂₂) (TernionAffineLine x₂₂ y₂₂))
      (Configuration.CompletionLine (TernionAffineLine x₂₂ y₂₂)) :=
  let _ := ternionAffinePlane hx
  isoCompletionOfSlopeIntercept (ternionAffinePointEquiv hx)
    (ternionAffineLineEquiv hx) (ternionAffinePointEquiv_mem_inl hx)
    (ternionAffinePointEquiv_mem_inr hx) (ternionClosurePointEquiv hx)
    (ternionClosureLineEquiv hx hfree hout)
    (fun u v m b ↦ ternionAffinePointEquiv_mem_inl hx u v m b)
    (fun u v c ↦ ternionAffinePointEquiv_mem_inr hx u v c)
    (fun u v ↦ not_le_outlier_of_mem_ternionAffinePointSet hx
      (ternionAffinePointEquiv hx (u, v)).2 hfree hout)
    (ternionClosure_dir_inl_inl hx hfree hout) (ternionClosure_dir_inl_inr hx hfree hout)
    (fun m' ↦ ternionClosure_dir_inf hfree hout (Sum.inl m'))
    (ternionClosure_dir_inr_inl hx hfree hout) (ternionClosure_dir_inr_inr hx hfree hout)
    (ternionClosure_dir_inf hfree hout (Sum.inr ()))

/-- **Theorem 4 (generalized closure isomorphism, line 529 remark).** Replacing
`ternionInfinityLine x₂₂ y₂₂` by any outlier free cyclic submodule `Linf` produces a configuration
isomorphic to the projective completion of
`(TernionAffinePoint x₂₂ y₂₂, TernionAffineLine x₂₂ y₂₂)`. -/
noncomputable def ternionClosurePlaneIso {x₂₂ y₂₂ : F} (hx : x₂₂ ≠ 0 ∨ y₂₂ ≠ 0)
    {Linf : TernionSub F} (hfree : IsFreeCyclicSubmodule Linf)
    (hout : ∃ A B, IsOutlier A B ∧ Linf = cyclicSubmodule A B) :
    let _ := ternionAffinePlane hx
    Configuration.Iso (TernionProjectivePoint x₂₂ y₂₂) (TernionClosureLine x₂₂ y₂₂ Linf)
      (Configuration.CompletionPoint (TernionAffinePoint x₂₂ y₂₂) (TernionAffineLine x₂₂ y₂₂))
      (Configuration.CompletionLine (TernionAffineLine x₂₂ y₂₂)) :=
  ternionClosurePlaneData hx hfree hout
/-- **Theorem 4 (generalized closure projective plane, line 529 remark).** For any outlier free
cyclic submodule `Linf`, `(TernionProjectivePoint x₂₂ y₂₂, TernionClosureLine x₂₂ y₂₂ Linf)`
forms a combinatorial `Configuration.ProjectivePlane`. -/
@[instance_reducible]
noncomputable def ternionClosurePlane {x₂₂ y₂₂ : F} (hx : x₂₂ ≠ 0 ∨ y₂₂ ≠ 0)
    {Linf : TernionSub F} (hfree : IsFreeCyclicSubmodule Linf)
    (hout : ∃ A B, IsOutlier A B ∧ Linf = cyclicSubmodule A B) :
    Configuration.ProjectivePlane (TernionProjectivePoint x₂₂ y₂₂)
      (TernionClosureLine x₂₂ y₂₂ Linf) :=
  let _ := ternionAffinePlane hx
  (ternionClosurePlaneData hx hfree hout).symm.projectivePlane
/-- **Theorem 4 (generalized closure order `q`).** The generalized projective closure
`(TernionProjectivePoint x₂₂ y₂₂, TernionClosureLine x₂₂ y₂₂ Linf)` has projective order
`Nat.card F`. -/
theorem ternionClosurePlane_order {x₂₂ y₂₂ : F} (hx : x₂₂ ≠ 0 ∨ y₂₂ ≠ 0)
    {Linf : TernionSub F} (hfree : IsFreeCyclicSubmodule Linf)
    (hout : ∃ A B, IsOutlier A B ∧ Linf = cyclicSubmodule A B) :
    (let _ := ternionClosurePlane hx hfree hout
     Configuration.ProjectivePlane.order (TernionProjectivePoint x₂₂ y₂₂)
       (TernionClosureLine x₂₂ y₂₂ Linf)) = Nat.card F := by
  let _ := ternionAffinePlane hx
  let _ := ternionClosurePlane hx hfree hout
  have _ : Finite (TernionAffinePoint x₂₂ y₂₂) := Finite.of_equiv _ (ternionAffinePointEquiv hx)
  have _ : Finite (TernionAffineLine x₂₂ y₂₂) := Finite.of_equiv _ (ternionAffineLineEquiv hx)
  have _ : Finite (TernionProjectivePoint x₂₂ y₂₂) :=
    Finite.of_equiv _ (ternionClosurePointEquiv hx)
  have _ : Finite (TernionClosureLine x₂₂ y₂₂ Linf) :=
    Finite.of_equiv _ (ternionClosureLineEquiv hx hfree hout)
  rw [(ternionClosurePlaneData hx hfree hout).symm.order_eq,
    Configuration.projectiveOrder_completion_eq, ternionAffinePlane_order hx]
/-- **Theorem 4 (completion isomorphism).** Over a finite field `F`, for `hx : x₂₂ ≠ 0 ∨ y₂₂ ≠ 0`,
`(TernionProjectivePoint x₂₂ y₂₂, TernionProjectiveLine x₂₂ y₂₂)` is isomorphic to the projective
completion of `(TernionAffinePoint x₂₂ y₂₂, TernionAffineLine x₂₂ y₂₂)`. -/
noncomputable def ternionProjectivePlaneIso {x₂₂ y₂₂ : F} (hx : x₂₂ ≠ 0 ∨ y₂₂ ≠ 0) :
    let _ := ternionAffinePlane hx
    Configuration.Iso (TernionProjectivePoint x₂₂ y₂₂) (TernionProjectiveLine x₂₂ y₂₂)
      (Configuration.CompletionPoint (TernionAffinePoint x₂₂ y₂₂) (TernionAffineLine x₂₂ y₂₂))
      (Configuration.CompletionLine (TernionAffineLine x₂₂ y₂₂)) :=
  have h := ternionInfinityLine_isFree_and_outlier hx; ternionClosurePlaneIso hx h.1 h.2
/-- **Theorem 4 (projective plane structure).** Over a finite field `F`, for `hx : x₂₂ ≠ 0 ∨
y₂₂ ≠ 0`, `(TernionProjectivePoint x₂₂ y₂₂, TernionProjectiveLine x₂₂ y₂₂)` is a combinatorial
`Configuration.ProjectivePlane`. -/
@[instance_reducible]
noncomputable def ternionProjectivePlane {x₂₂ y₂₂ : F} (hx : x₂₂ ≠ 0 ∨ y₂₂ ≠ 0) :
    Configuration.ProjectivePlane (TernionProjectivePoint x₂₂ y₂₂)
      (TernionProjectiveLine x₂₂ y₂₂) :=
  have h := ternionInfinityLine_isFree_and_outlier hx; ternionClosurePlane hx h.1 h.2
/-- **Theorem 4 (order `q`).** The ternion projective plane `(TernionProjectivePoint x₂₂ y₂₂,
TernionProjectiveLine x₂₂ y₂₂)` has projective order `Nat.card F`. -/
theorem ternionProjectivePlane_order {x₂₂ y₂₂ : F} (hx : x₂₂ ≠ 0 ∨ y₂₂ ≠ 0) :
    (let _ := ternionProjectivePlane hx
     Configuration.ProjectivePlane.order (TernionProjectivePoint x₂₂ y₂₂)
       (TernionProjectiveLine x₂₂ y₂₂)) = Nat.card F :=
  have h := ternionInfinityLine_isFree_and_outlier hx; ternionClosurePlane_order hx h.1 h.2
/-- Every ternion projective plane over a finite field `F` has `Nat.card F ^ 2 + Nat.card F + 1`
points. -/
theorem card_ternionProjectivePoint {x₂₂ y₂₂ : F} (hx : x₂₂ ≠ 0 ∨ y₂₂ ≠ 0) :
    Nat.card (TernionProjectivePoint x₂₂ y₂₂) = Nat.card F ^ 2 + Nat.card F + 1 := by
  have _ : Finite (TernionProjectivePoint x₂₂ y₂₂) :=
    Finite.of_equiv _ (ternionClosurePointEquiv hx)
  have h1 : Nat.card (TernionProjectivePoint x₂₂ y₂₂) = Nat.card ((F × F) ⊕ (F ⊕ Unit)) :=
    Nat.card_congr (ternionClosurePointEquiv hx).symm
  rw [h1, Nat.card_sum, Nat.card_prod, Nat.card_sum, Nat.card_unique (α := Unit), sq, add_assoc]
/-- Every ternion projective plane over a finite field `F` has `Nat.card F ^ 2 + Nat.card F + 1`
lines. -/
theorem card_ternionProjectiveLine {x₂₂ y₂₂ : F} (hx : x₂₂ ≠ 0 ∨ y₂₂ ≠ 0) :
    Nat.card (TernionProjectiveLine x₂₂ y₂₂) = Nat.card F ^ 2 + Nat.card F + 1 := by
  have h := ternionInfinityLine_isFree_and_outlier hx
  have _ : Finite (TernionProjectiveLine x₂₂ y₂₂) :=
    Finite.of_equiv _ (ternionClosureLineEquiv hx h.1 h.2)
  have h1 : Nat.card (TernionProjectiveLine x₂₂ y₂₂) = Nat.card (((F × F) ⊕ F) ⊕ Unit) :=
    Nat.card_congr (ternionClosureLineEquiv hx h.1 h.2).symm
  rw [h1, Nat.card_sum, Nat.card_sum, Nat.card_prod, Nat.card_unique (α := Unit), sq, add_assoc]
end TheoremFourProof
end TheoremFour

/-! ### 5. Intended-domain witnesses over `ZMod 2` (Figure 1) and `ZMod 3` -/
section Witnesses
/-- Figure 1 (`q = 2`, `(x₂₂, y₂₂) = (1, 0)`): the ternion affine plane has `4` points. -/
theorem card_ternionAffinePoint_zmodTwo : Nat.card (TernionAffinePoint (1 : ZMod 2) 0) = 4 := by
  rw [card_ternionAffinePoint (p₂₂ := 1) (r₂₂ := 0) (Or.inl one_ne_zero), Nat.card_zmod 2]; norm_num
/-- Figure 1 (`q = 2`, `(x₂₂, y₂₂) = (1, 0)`): the ternion affine plane has `6` lines. -/
theorem card_ternionAffineLine_zmodTwo : Nat.card (TernionAffineLine (1 : ZMod 2) 0) = 6 := by
  rw [card_ternionAffineLine (p₂₂ := 1) (r₂₂ := 0) (Or.inl one_ne_zero), Nat.card_zmod 2]
/-- Figure 1 (`q = 2`, `(x₂₂, y₂₂) = (1, 0)`): the ternion affine plane has affine order `2`. -/
theorem ternionAffinePlane_order_zmodTwo : @Configuration.AffinePlane.order
    (TernionAffinePoint (1 : ZMod 2) 0) (TernionAffineLine (1 : ZMod 2) 0) _
    (ternionAffinePlane (F := ZMod 2) (p₂₂ := 1) (r₂₂ := 0) (Or.inl one_ne_zero)) = 2 :=
  (ternionAffinePlane_order (F := ZMod 2) (p₂₂ := 1) (r₂₂ := 0) (Or.inl one_ne_zero)).trans
    (Nat.card_zmod 2)
/-- Figure 1 (`q = 2`, `(x₂₂, y₂₂) = (1, 0)`): the ternion projective plane has `7` points. -/
theorem card_ternionProjectivePoint_zmodTwo :
    Nat.card (TernionProjectivePoint (1 : ZMod 2) 0) = 7 := by
  rw [card_ternionProjectivePoint (x₂₂ := 1) (y₂₂ := 0) (Or.inl one_ne_zero), Nat.card_zmod 2]
  norm_num
/-- Figure 1 (`q = 2`, `(x₂₂, y₂₂) = (1, 0)`): the ternion projective plane has `7` lines. -/
theorem card_ternionProjectiveLine_zmodTwo :
    Nat.card (TernionProjectiveLine (1 : ZMod 2) 0) = 7 := by
  rw [card_ternionProjectiveLine (x₂₂ := 1) (y₂₂ := 0) (Or.inl one_ne_zero), Nat.card_zmod 2]
  norm_num
/-- Figure 1 (`q = 2`, `(x₂₂, y₂₂) = (1, 0)`): the ternion projective plane has order `2`. -/
theorem ternionProjectivePlane_order_zmodTwo : @Configuration.ProjectivePlane.order
    (TernionProjectivePoint (1 : ZMod 2) 0) (TernionProjectiveLine (1 : ZMod 2) 0) _
    (ternionProjectivePlane (F := ZMod 2) (x₂₂ := 1) (y₂₂ := 0) (Or.inl one_ne_zero)) = 2 :=
  (ternionProjectivePlane_order (F := ZMod 2) (x₂₂ := 1) (y₂₂ := 0) (Or.inl one_ne_zero)).trans
    (Nat.card_zmod 2)
/-- Figure 1 (`q = 2`): there are `3` distinct ternion affine planes in `ℙ(T(2))`. -/
theorem card_ternionAffinePointSet_zmodTwo : Nat.card {S : Set (TernionSub (ZMod 2)) //
    ∃ p₂₂ r₂₂ : ZMod 2, (p₂₂ ≠ 0 ∨ r₂₂ ≠ 0) ∧ S = ternionAffinePointSet p₂₂ r₂₂} = 3 := by
  rw [card_ternionAffinePointSet_eq (ZMod 2), Nat.card_zmod 2]
/-- Intended-domain witness (`q = 3`, `(x₂₂, y₂₂) = (1, 0)`): `9` affine points. -/
theorem card_ternionAffinePoint_zmodThree : Nat.card (TernionAffinePoint (1 : ZMod 3) 0) = 9 := by
  rw [card_ternionAffinePoint (p₂₂ := 1) (r₂₂ := 0) (Or.inl one_ne_zero), Nat.card_zmod 3]; norm_num
/-- Intended-domain witness (`q = 3`, `(x₂₂, y₂₂) = (1, 0)`): `12` affine lines. -/
theorem card_ternionAffineLine_zmodThree : Nat.card (TernionAffineLine (1 : ZMod 3) 0) = 12 := by
  rw [card_ternionAffineLine (p₂₂ := 1) (r₂₂ := 0) (Or.inl one_ne_zero), Nat.card_zmod 3]
/-- Intended-domain witness (`q = 3`, `(x₂₂, y₂₂) = (1, 0)`): affine order `3`. -/
theorem ternionAffinePlane_order_zmodThree : @Configuration.AffinePlane.order
    (TernionAffinePoint (1 : ZMod 3) 0) (TernionAffineLine (1 : ZMod 3) 0) _
    (ternionAffinePlane (F := ZMod 3) (p₂₂ := 1) (r₂₂ := 0) (Or.inl one_ne_zero)) = 3 :=
  (ternionAffinePlane_order (F := ZMod 3) (p₂₂ := 1) (r₂₂ := 0) (Or.inl one_ne_zero)).trans
    (Nat.card_zmod 3)
/-- Intended-domain witness (`q = 3`, `(x₂₂, y₂₂) = (1, 0)`): `13` projective points. -/
theorem card_ternionProjectivePoint_zmodThree :
    Nat.card (TernionProjectivePoint (1 : ZMod 3) 0) = 13 := by
  rw [card_ternionProjectivePoint (x₂₂ := 1) (y₂₂ := 0) (Or.inl one_ne_zero), Nat.card_zmod 3]
  norm_num
/-- Intended-domain witness (`q = 3`, `(x₂₂, y₂₂) = (1, 0)`): `13` projective lines. -/
theorem card_ternionProjectiveLine_zmodThree :
    Nat.card (TernionProjectiveLine (1 : ZMod 3) 0) = 13 := by
  rw [card_ternionProjectiveLine (x₂₂ := 1) (y₂₂ := 0) (Or.inl one_ne_zero), Nat.card_zmod 3]
  norm_num
/-- Intended-domain witness (`q = 3`, `(x₂₂, y₂₂) = (1, 0)`): projective order `3`. -/
theorem ternionProjectivePlane_order_zmodThree : @Configuration.ProjectivePlane.order
    (TernionProjectivePoint (1 : ZMod 3) 0) (TernionProjectiveLine (1 : ZMod 3) 0) _
    (ternionProjectivePlane (F := ZMod 3) (x₂₂ := 1) (y₂₂ := 0) (Or.inl one_ne_zero)) = 3 :=
  (ternionProjectivePlane_order (F := ZMod 3) (x₂₂ := 1) (y₂₂ := 0) (Or.inl one_ne_zero)).trans
    (Nat.card_zmod 3)
/-- Intended-domain witness (`q = 3`): there are `4` distinct ternion affine planes in `ℙ(T(3))`. -/
theorem card_ternionAffinePointSet_zmodThree : Nat.card {S : Set (TernionSub (ZMod 3)) //
    ∃ p₂₂ r₂₂ : ZMod 3, (p₂₂ ≠ 0 ∨ r₂₂ ≠ 0) ∧ S = ternionAffinePointSet p₂₂ r₂₂} = 4 := by
  rw [card_ternionAffinePointSet_eq (ZMod 3), Nat.card_zmod 3]
end Witnesses
end Papers.arxiv_1903_04287
