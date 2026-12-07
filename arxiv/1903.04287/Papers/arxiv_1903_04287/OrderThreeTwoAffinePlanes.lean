module

public import Papers.arxiv_1903_04287.OrderThreeAffineBase

import Mathlib.Tactic.LinearCombination

/-!
# `2`-Affine Planes of Order `q` Linked with `ℙ(T_3(q))`

Set-of-submodules point and line carriers, subset-indexed `2`-affine plane characterizations,
parallel-class line decompositions, reciprocal generator equivalences, slope–intercept
coordinatizations, Theorem 9 affine plane structures and enumeration of all `q(q + 1)²` distinct
`2`-affine planes, and Figure 2 (`𝔽₃`) and `𝔽₂` intended-domain witnesses from Section 4
(lines 1217–1379) of Edyta Bartnicka and Metod Saniga, *Affine and Projective Planes Linked with
Projective Lines over Certain Rings of Lower Triangular Matrices* (`arXiv:1903.04287v2`).

## Main declarations
* **`2`-affine carriers**: `orderThreeTwoAffinePointSet`, `orderThreeTwoAffineLineSet`,
  `OrderThreeTwoAffinePoint`, `OrderThreeTwoAffineLine`, `instMembershipOrderThreeTwoAffine`,
  `orderThreeSubsetTwoAffinePointSet`, `orderThreeSubsetTwoAffineLineSet`,
  `OrderThreeSubsetTwoAffinePoint`, `OrderThreeSubsetTwoAffineLine`,
  `orderThreeSubsetTwoAffinePointSet_eq_validPlanes`.
* **Line characterization & reciprocity**: `orderThreeTwoAffinePoint_pointSet_eq_iff`,
  `mem_orderThreeTwoAffineLineSet_iff_sloped_or_vertical`,
  `sloped_orderThreeTwoAffineLine_eq_reciprocal`,
  `mem_orderThreeTwoAffineLineSet_iff_param_or_zero`.
* **Coordinatization, Theorem 9 & enumeration**: `orderThreeTwoAffinePointEquiv`,
  `orderThreeTwoAffineLineEquiv`, `mem_orderThreeTwoAffineLine_iff_exists`,
  `orderThreeTwoAffinePointEquiv_mem_inl`, `orderThreeTwoAffinePointEquiv_mem_inr`,
  `orderThreeTwoAffinePlaneIso`, `orderThreeTwoAffinePlane`, `orderThreeTwoAffinePlane_order`,
  `card_orderThreeTwoAffinePoint`, `card_orderThreeTwoAffineLine`,
  `card_points_on_orderThreeTwoAffineLine`, `card_submodules_in_orderThreeTwoAffineLine`,
  `card_submodules_in_orderThreeTwoAffinePoint`, `orderThreeTwoAffinePlaneMutualIso`,
  `orderThreeSubsetTwoAffinePlaneIso`, `orderThreeSubsetTwoAffinePlane`,
  `orderThreeSubsetTwoAffinePlane_order`, `card_orderThreeSubsetTwoAffinePoint`,
  `card_orderThreeSubsetTwoAffineLine`, `orderThreeSubsetTwoAffinePointSet_inj`,
  `orderThreeSubsetTwoAffinePointSetEquiv`, `card_orderThreeSubsetTwoAffinePointSet_eq`.
* **Figure 2 (`ZMod 3`) & `ZMod 2` witnesses**: `card_orderThreeSubsetTwoAffinePoint_zmodThree`,
  `card_submodules_in_orderThreeSubsetTwoAffinePoint_zmodThree`,
  `card_orderThreeSubsetTwoAffineLine_zmodThree`,
  `card_submodules_in_orderThreeSubsetTwoAffineLine_zmodThree`,
  `card_points_on_orderThreeSubsetTwoAffineLine_zmodThree`,
  `orderThreeSubsetTwoAffinePlane_order_zmodThree`,
  `card_orderThreeSubsetTwoAffinePointSet_zmodThree`,
  `card_orderThreeSubsetTwoAffinePoint_zmodTwo`, `card_orderThreeSubsetTwoAffineLine_zmodTwo`,
  `orderThreeSubsetTwoAffinePlane_order_zmodTwo`, `card_orderThreeSubsetTwoAffinePointSet_zmodTwo`.

## Source correspondence
* `arXiv:1903.04287`: Theorem 9 (lines 1217–1369) and Figure 2 (lines 1370–1379).

## Formalization Notes
* Proof-text typo only (Theorem 9 in lines 1217–1220 is exact): line 1339 writes
  `$y'_{21}\neq r_{21}-p_{21}y_{11}$` where `$y'_{21}=r_{21}-p_{21}y_{11}$` is meant.
-/
public section
namespace Papers.arxiv_1903_04287
open Matrix
local notation:max "OrderThreeSub " F:arg =>
  Submodule (OrderThreeRing F) (OrderThreeRing F × OrderThreeRing F)
local notation:max "SubsetIdx " F:arg => ((F × F) ⊕ F) ⊕ ((F × F × F) ⊕ (F × F))
/-! ### 1. Genuine set-of-submodules carriers and subset-indexed `2`-affine planes -/
section Carriers
/-- Point set of the `2`-affine plane for lower-right entries `(x₂₂, x₃₂, x₃₃, y₂₂, y₃₂, y₃₃)`. -/
@[expose] def orderThreeTwoAffinePointSet {R : Type*} [Ring R]
    (x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : R) : Set (Set (OrderThreeSub R)) :=
  {P | ∃ p₂₁ r₂₁ : R, P = orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃}
/-- Definitional unfolding of `orderThreeTwoAffinePointSet`. -/
theorem orderThreeTwoAffinePointSet_def {R : Type*} [Ring R] (x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : R) :
    orderThreeTwoAffinePointSet x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ =
      {P | ∃ p₂₁ r₂₁ : R, P = orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃} := rfl
/-- Membership characterization for `orderThreeTwoAffinePointSet`. -/
@[simp, grind =] theorem mem_orderThreeTwoAffinePointSet_iff {R : Type*} [Ring R]
    {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : R} {P : Set (OrderThreeSub R)} :
    P ∈ orderThreeTwoAffinePointSet x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ ↔
      ∃ p₂₁ r₂₁ : R, P = orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ := Iff.rfl
/-- Line set of the `2`-affine plane for `(x₂₂, x₃₂, x₃₃, y₂₂, y₃₂, y₃₃)` via parallel classes. -/
@[expose] def orderThreeTwoAffineLineSet {F : Type*} [Ring F]
    (x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F) : Set (Set (OrderThreeSub F)) :=
  {l | ∃ p₂₁ r₂₁ : F, ∃ L₀ : OrderThreeAffineLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃,
    l = Subtype.val '' {L : OrderThreeAffineLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ |
      Configuration.Parallel (OrderThreeAffinePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃) L₀ L}}
/-- Definitional unfolding of `orderThreeTwoAffineLineSet`. -/
theorem orderThreeTwoAffineLineSet_def {F : Type*} [Ring F] (x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F) :
    orderThreeTwoAffineLineSet x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ =
      {l | ∃ p₂₁ r₂₁ : F, ∃ L₀ : OrderThreeAffineLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃,
        l = Subtype.val '' {L : OrderThreeAffineLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ |
          Configuration.Parallel
            (OrderThreeAffinePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃) L₀ L}} := rfl
/-- Membership characterization for `orderThreeTwoAffineLineSet`. -/
@[simp, grind =] theorem mem_orderThreeTwoAffineLineSet_iff {F : Type*} [Ring F]
    {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F} {l : Set (OrderThreeSub F)} :
    l ∈ orderThreeTwoAffineLineSet x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ ↔
      ∃ p₂₁ r₂₁ : F, ∃ L₀ : OrderThreeAffineLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃,
        l = Subtype.val '' {L : OrderThreeAffineLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ |
          Configuration.Parallel
            (OrderThreeAffinePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃) L₀ L} := Iff.rfl
/-- Point carrier of the `2`-affine plane for `(x₂₂, x₃₂, x₃₃, y₂₂, y₃₂, y₃₃)`. -/
@[expose] def OrderThreeTwoAffinePoint {F : Type*} [Ring F]
    (x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F) : Type _ :=
  {P : Set (OrderThreeSub F) // P ∈ orderThreeTwoAffinePointSet x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃}
/-- Extensionality for `OrderThreeTwoAffinePoint`. -/
@[ext] theorem OrderThreeTwoAffinePoint.ext {F : Type*} [Ring F] {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    {P₁ P₂ : OrderThreeTwoAffinePoint x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃} (h : P₁.1 = P₂.1) : P₁ = P₂ :=
  Subtype.ext h
/-- Line carrier of the `2`-affine plane for `(x₂₂, x₃₂, x₃₃, y₂₂, y₃₂, y₃₃)`. -/
@[expose] def OrderThreeTwoAffineLine {F : Type*} [Ring F]
    (x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F) : Type _ :=
  {l : Set (OrderThreeSub F) // l ∈ orderThreeTwoAffineLineSet x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃}
/-- Extensionality for `OrderThreeTwoAffineLine`. -/
@[ext] theorem OrderThreeTwoAffineLine.ext {F : Type*} [Ring F] {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    {l₁ l₂ : OrderThreeTwoAffineLine x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃} (h : l₁.1 = l₂.1) : l₁ = l₂ :=
  Subtype.ext h
/-- Point-line incidence on `(OrderThreeTwoAffinePoint, OrderThreeTwoAffineLine)`. -/
instance instMembershipOrderThreeTwoAffine {F : Type*} [Ring F] (x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F) :
    Membership (OrderThreeTwoAffinePoint x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃)
      (OrderThreeTwoAffineLine x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃) := ⟨fun l P ↦ ∀ M ∈ P.1, ∃ L ∈ l.1, M ≤ L⟩
/-- Unfolding of point-line incidence on `OrderThreeTwoAffineLine`. -/
@[simp, grind =] theorem mem_orderThreeTwoAffineLine_iff {F : Type*} [Ring F]
    {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F} {P : OrderThreeTwoAffinePoint x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃}
    {l : OrderThreeTwoAffineLine x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃} :
    P ∈ l ↔ ∀ M ∈ P.1, ∃ L ∈ l.1, M ≤ L := Iff.rfl
/-- Point set of the `2`-affine plane associated with canonical subset `t` of `ℙ(T_3(F))`. -/
@[expose] def orderThreeSubsetTwoAffinePointSet {F : Type*} [Ring F]
    (t : SubsetIdx F) : Set (Set (OrderThreeSub F)) :=
  let B := orderThreeCanonicalLowerRightPair ((orderThreeSubsetIndexEquiv F).symm t)
  orderThreeTwoAffinePointSet (B.1.1 0 0) (B.1.1 1 0) (B.1.1 1 1)
    (B.2.1 0 0) (B.2.1 1 0) (B.2.1 1 1)
/-- Definitional unfolding of `orderThreeSubsetTwoAffinePointSet`. -/
theorem orderThreeSubsetTwoAffinePointSet_def {F : Type*} [Ring F] (t : SubsetIdx F) :
    orderThreeSubsetTwoAffinePointSet t =
      let B := orderThreeCanonicalLowerRightPair ((orderThreeSubsetIndexEquiv F).symm t)
      orderThreeTwoAffinePointSet (B.1.1 0 0) (B.1.1 1 0) (B.1.1 1 1)
        (B.2.1 0 0) (B.2.1 1 0) (B.2.1 1 1) := rfl
/-- Membership characterization for `orderThreeSubsetTwoAffinePointSet`. -/
@[simp, grind =] theorem mem_orderThreeSubsetTwoAffinePointSet_iff {F : Type*} [Ring F]
    {t : SubsetIdx F} {P : Set (OrderThreeSub F)} :
    P ∈ orderThreeSubsetTwoAffinePointSet t ↔ ∃ p₂₁ r₂₁ : F,
      P = orderThreeCanonicalAffinePointSet ((orderThreeSubsetIndexEquiv F).symm t) (p₂₁, r₂₁) := by
  rfl
/-- Line set of the `2`-affine plane associated with canonical subset `t` of `ℙ(T_3(F))`. -/
@[expose] def orderThreeSubsetTwoAffineLineSet {F : Type*} [Ring F]
    (t : SubsetIdx F) : Set (Set (OrderThreeSub F)) :=
  let B := orderThreeCanonicalLowerRightPair ((orderThreeSubsetIndexEquiv F).symm t)
  orderThreeTwoAffineLineSet (B.1.1 0 0) (B.1.1 1 0) (B.1.1 1 1)
    (B.2.1 0 0) (B.2.1 1 0) (B.2.1 1 1)
/-- Definitional unfolding of `orderThreeSubsetTwoAffineLineSet`. -/
theorem orderThreeSubsetTwoAffineLineSet_def {F : Type*} [Ring F] (t : SubsetIdx F) :
    orderThreeSubsetTwoAffineLineSet t =
      let B := orderThreeCanonicalLowerRightPair ((orderThreeSubsetIndexEquiv F).symm t)
      orderThreeTwoAffineLineSet (B.1.1 0 0) (B.1.1 1 0) (B.1.1 1 1)
        (B.2.1 0 0) (B.2.1 1 0) (B.2.1 1 1) := rfl
/-- Membership characterization for `orderThreeSubsetTwoAffineLineSet`. -/
@[simp, grind =] theorem mem_orderThreeSubsetTwoAffineLineSet_iff {F : Type*} [Ring F]
    {t : SubsetIdx F} {l : Set (OrderThreeSub F)} :
    l ∈ orderThreeSubsetTwoAffineLineSet t ↔
      let B := orderThreeCanonicalLowerRightPair ((orderThreeSubsetIndexEquiv F).symm t)
      l ∈ orderThreeTwoAffineLineSet (B.1.1 0 0) (B.1.1 1 0) (B.1.1 1 1)
        (B.2.1 0 0) (B.2.1 1 0) (B.2.1 1 1) := Iff.rfl
/-- Point carrier of the `2`-affine plane associated with canonical subset `t` of `ℙ(T_3(F))`. -/
abbrev OrderThreeSubsetTwoAffinePoint {F : Type*} [Ring F] (t : SubsetIdx F) : Type _ :=
  let B := orderThreeCanonicalLowerRightPair ((orderThreeSubsetIndexEquiv F).symm t)
  OrderThreeTwoAffinePoint (B.1.1 0 0) (B.1.1 1 0) (B.1.1 1 1) (B.2.1 0 0) (B.2.1 1 0) (B.2.1 1 1)
/-- Line carrier of the `2`-affine plane associated with canonical subset `t` of `ℙ(T_3(F))`. -/
abbrev OrderThreeSubsetTwoAffineLine {F : Type*} [Ring F] (t : SubsetIdx F) : Type _ :=
  let B := orderThreeCanonicalLowerRightPair ((orderThreeSubsetIndexEquiv F).symm t)
  OrderThreeTwoAffineLine (B.1.1 0 0) (B.1.1 1 0) (B.1.1 1 1) (B.2.1 0 0) (B.2.1 1 0) (B.2.1 1 1)
private lemma isUnimodularPair_canonicalLowerRight {F : Type*} [Field F]
    (s : (Unit ⊕ F) × ((F × F) ⊕ F)) :
    let B := orderThreeCanonicalLowerRightPair s
    IsUnimodularPair (mkLower2 (B.1.1 0 0) (B.1.1 1 0) (B.1.1 1 1))
      (mkLower2 (B.2.1 0 0) (B.2.1 1 0) (B.2.1 1 1)) := by
  rcases s with ⟨u | k, ⟨a, b⟩ | a⟩ <;> (try cases u) <;>
    rw [isUnimodularPair_mkLower2_iff] <;> simp
/-- **Characterization of `orderThreeSubsetTwoAffinePointSet t` via valid affine planes.** -/
theorem orderThreeSubsetTwoAffinePointSet_eq_validPlanes {F : Type*} [Field F] [Finite F]
    (t : SubsetIdx F) :
    orderThreeSubsetTwoAffinePointSet t = {P | ∃ p₂₁ x'₂₂ x'₃₂ x'₃₃ r₂₁ y'₂₂ y'₃₂ y'₃₃ : F,
      P ⊆ {M | IsOrderThreeOutlierAvoidingNonFree M} ∧
      P = orderThreeAffinePointSet p₂₁ x'₂₂ x'₃₂ x'₃₃ r₂₁ y'₂₂ y'₃₂ y'₃₃ ∧
      orderThreeAffineLineSet p₂₁ x'₂₂ x'₃₂ x'₃₃ r₂₁ y'₂₂ y'₃₂ y'₃₃ ⊆
        Subtype.val '' orderThreeProjLineSubsetFamily t} := by
  let s := (orderThreeSubsetIndexEquiv F).symm t
  have hst : orderThreeSubsetIndexEquiv F s = t := (orderThreeSubsetIndexEquiv F).apply_symm_apply t
  ext P; rw [mem_orderThreeSubsetTwoAffinePointSet_iff]; constructor
  · rintro ⟨p₂₁, r₂₁, rfl⟩
    have hcan := orderThreeCanonicalAffinePointSet_def s (p₂₁, r₂₁)
    refine ⟨p₂₁, _, _, _, r₂₁, _, _, _, ?_, hcan, fun L hL ↦ ?_⟩
    · rw [hcan, orderThreeAffinePointSet_subset_outlierAvoiding_iff]
      exact isUnimodularPair_canonicalLowerRight s
    · obtain ⟨Q, hQt, rfl⟩ :=
        exists_mem_orderThreeProjLineSubsetFamily_of_mem_affineLineSet hcan.symm hL
      exact ⟨Q, hst ▸ hQt, rfl⟩
  · rintro ⟨p₂₁, x'₂₂, x'₃₂, x'₃₃, r₂₁, y'₂₂, y'₃₂, y'₃₃, hsub, rfl, hlines⟩
    have hbot := orderThreeAffinePointSet_subset_outlierAvoiding_iff.mp hsub
    obtain ⟨⟨s', pr'⟩, heq, -⟩ :=
      existsUnique_orderThreeCanonicalAffinePointSet (p₂₁ := p₂₁) (r₂₁ := r₂₁) hbot
    have hL₀ := (orderThreeAffineLineEquiv p₂₁ r₂₁ hbot (Sum.inr 0)).2
    obtain ⟨Q₁, hQ₁, hLQ₁⟩ := exists_mem_orderThreeProjLineSubsetFamily_of_mem_affineLineSet heq hL₀
    obtain ⟨Q₂, hQ₂, hLQ₂⟩ := hlines hL₀
    have hQeq : Q₁ = Q₂ := LowerTriangularProjectiveLine.ext (hLQ₁.symm.trans hLQ₂.symm)
    have hs' : s' = s := by
      by_contra hne
      have htne : orderThreeSubsetIndexEquiv F s' ≠ t := fun h ↦
        hne ((orderThreeSubsetIndexEquiv F).injective (h.trans hst.symm))
      exact Set.disjoint_left.mp (pairwise_disjoint_orderThreeProjLineSubsetFamily htne)
        hQ₁ (hQeq ▸ hQ₂)
    rw [hs'] at heq; exact ⟨pr'.1, pr'.2, heq⟩
end Carriers
/-! ### 2. Parallel-class line characterization, reciprocity, and incidence -/
section ParallelClassCharacterization
section FieldNormalization
variable {F : Type*} [Field F]
private lemma mul_mkLower3_entry11_eq_one {A : OrderThreeRing F}
    {a₁ b₁ c₁ a₂ b₂ c₂ d₁ e₁ f₁ d₂ e₂ f₂ x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃))
    (hAX : A * mkLower3 a₁ b₁ x₂₂ c₁ x₃₂ x₃₃ = mkLower3 a₂ b₂ x₂₂ c₂ x₃₂ x₃₃)
    (hAY : A * mkLower3 d₁ e₁ y₂₂ f₁ y₃₂ y₃₃ = mkLower3 d₂ e₂ y₂₂ f₂ y₃₂ y₃₃) : A.1 1 1 = 1 := by
  have hA2 : lowerRight2RingHom F A = 1 := sub_eq_zero.mp (hbot.eq_zero_of_mul_eq_zero
    (by rw [sub_mul, one_mul, ← lowerRight2RingHom_mkLower3 a₁ b₁ x₂₂ c₁ x₃₂ x₃₃, ← map_mul, hAX];
        simp)
    (by rw [sub_mul, one_mul, ← lowerRight2RingHom_mkLower3 d₁ e₁ y₂₂ f₁ y₃₂ y₃₃, ← map_mul, hAY];
        simp))
  simpa [← mkLower2_one] using congrFun (congrFun (congrArg Subtype.val hA2) 0) 0
/-- Two `2`-points sharing unimodular lower-right blocks agree iff their `(2, 1)` entries agree. -/
theorem orderThreeTwoAffinePoint_pointSet_eq_iff
    {p₁ r₁ p₂ r₂ x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) :
    orderThreeAffinePointSet p₁ x₂₂ x₃₂ x₃₃ r₁ y₂₂ y₃₂ y₃₃ =
      orderThreeAffinePointSet p₂ x₂₂ x₃₂ x₃₃ r₂ y₂₂ y₃₂ y₃₃ ↔ p₁ = p₂ ∧ r₁ = r₂ := by
  refine ⟨fun heq ↦ ?_, fun ⟨hp, hr⟩ ↦ by rw [hp, hr]⟩
  obtain ⟨p₃₁, r₃₁, hM⟩ : cyclicSubmodule (mkLower3 0 p₁ x₂₂ 0 x₃₂ x₃₃)
      (mkLower3 0 r₁ y₂₂ 0 y₃₂ y₃₃) ∈ orderThreeAffinePointSet p₂ x₂₂ x₃₂ x₃₃ r₂ y₂₂ y₃₂ y₃₃ :=
    heq ▸ ⟨0, 0, rfl⟩
  obtain ⟨A, hAX, hAY⟩ := cyclicSubmodule_le_iff.mp hM.le
  have hA11 := mul_mkLower3_entry11_eq_one hbot hAX hAY
  have hp := congrFun (congrFun (congrArg Subtype.val hAX) 1) 0
  have hr := congrFun (congrFun (congrArg Subtype.val hAY) 1) 0
  (conv_lhs at hp => rw [eq_mkLower3 A, hA11]); (conv_lhs at hr => rw [eq_mkLower3 A, hA11])
  exact ⟨by simpa using hp.symm, by simpa using hr.symm⟩
/-- **Reciprocal generator identity for nonzero-slope `2`-lines.** -/
theorem sloped_orderThreeTwoAffineLine_eq_reciprocal {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ m : F} (hm : m ≠ 0)
    (y₂₁ : F) :
    {L : OrderThreeSub F | ∃ y₃₁ : F,
      L = cyclicSubmodule (mkLower3 1 0 x₂₂ 0 x₃₂ x₃₃) (mkLower3 m y₂₁ y₂₂ y₃₁ y₃₂ y₃₃)} =
    {L : OrderThreeSub F | ∃ x₃₁ : F,
      L = cyclicSubmodule (mkLower3 m⁻¹ (-y₂₁ * m⁻¹) x₂₂ x₃₁ x₃₂ x₃₃)
        (mkLower3 1 0 y₂₂ 0 y₃₂ y₃₃)} := by
  have hmi : m⁻¹ * m = 1 := inv_mul_cancel₀ hm
  have hmr : m * m⁻¹ = 1 := mul_inv_cancel₀ hm
  ext L; constructor
  · rintro ⟨y₃₁, rfl⟩
    let u : (OrderThreeRing F)ˣ := (isUnit_mkLower3_iff.mpr
      ⟨(inv_ne_zero hm).isUnit, isUnit_one, isUnit_one⟩ :
      IsUnit (mkLower3 m⁻¹ (-y₂₁ * m⁻¹) 1 (-y₃₁ * m⁻¹) 0 1)).unit
    refine ⟨-y₃₁ * m⁻¹, ?_⟩; rw [← cyclicSubmodule_unit_mul u]; congr 1
    · change mkLower3 _ _ _ _ _ _ * _ = _; rw [mkLower3_mul, mkLower3_inj]
      exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
    · change mkLower3 _ _ _ _ _ _ * _ = _; rw [mkLower3_mul, mkLower3_inj]
      exact ⟨hmi, by linear_combination -y₂₁ * hmi, by ring,
        by linear_combination -y₃₁ * hmi, by ring, by ring⟩
  · rintro ⟨x₃₁, rfl⟩
    let v : (OrderThreeRing F)ˣ := (isUnit_mkLower3_iff.mpr ⟨hm.isUnit, isUnit_one, isUnit_one⟩ :
      IsUnit (mkLower3 m y₂₁ 1 (-x₃₁ * m) 0 1)).unit
    refine ⟨-x₃₁ * m, ?_⟩; rw [← cyclicSubmodule_unit_mul v]; congr 1
    · change mkLower3 _ _ _ _ _ _ * _ = _; rw [mkLower3_mul, mkLower3_inj]
      exact ⟨hmr, by ring, by ring, by linear_combination -x₃₁ * hmr, by ring, by ring⟩
    · change mkLower3 _ _ _ _ _ _ * _ = _; rw [mkLower3_mul, mkLower3_inj]
      exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
private lemma point_le_sloped_of_eq {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ u m b : F} (p₃₁ r₃₁ : F) :
    cyclicSubmodule (mkLower3 0 u x₂₂ p₃₁ x₃₂ x₃₃) (mkLower3 0 (u * m + b) y₂₂ r₃₁ y₃₂ y₃₃) ≤
      cyclicSubmodule (mkLower3 1 0 x₂₂ 0 x₃₂ x₃₃)
        (mkLower3 m b y₂₂ (r₃₁ - p₃₁ * m) y₃₂ y₃₃) := by
  refine cyclicSubmodule_le_iff.mpr ⟨mkLower3 0 u 1 p₃₁ 0 1, ?_, ?_⟩ <;>
    (rw [mkLower3_mul, mkLower3_inj]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring)
private lemma point_le_vertical_of_eq {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ v c : F} (p₃₁ r₃₁ : F) :
    cyclicSubmodule (mkLower3 0 c x₂₂ p₃₁ x₃₂ x₃₃) (mkLower3 0 v y₂₂ r₃₁ y₃₂ y₃₃) ≤
      cyclicSubmodule (mkLower3 0 c x₂₂ p₃₁ x₃₂ x₃₃) (mkLower3 1 0 y₂₂ 0 y₃₂ y₃₃) := by
  refine cyclicSubmodule_le_iff.mpr ⟨mkLower3 0 v 1 r₃₁ 0 1, ?_, ?_⟩ <;>
    (rw [mkLower3_mul, mkLower3_inj]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring)
private lemma twoPoint_exists_sloped_iff {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) (u v m b : F) :
    (∃ M ∈ orderThreeAffinePointSet u x₂₂ x₃₂ x₃₃ v y₂₂ y₃₂ y₃₃,
      ∃ L ∈ {L : OrderThreeSub F | ∃ y₃₁ : F,
        L = cyclicSubmodule (mkLower3 1 0 x₂₂ 0 x₃₂ x₃₃) (mkLower3 m b y₂₂ y₃₁ y₃₂ y₃₃)},
      M ≤ L) ↔ v = u * m + b := by
  refine ⟨?_, fun h ↦ by subst h; exact ⟨_, ⟨0, 0, rfl⟩, _, ⟨0 - 0 * m, rfl⟩,
    point_le_sloped_of_eq 0 0⟩⟩
  rintro ⟨_, ⟨p₃₁, r₃₁, rfl⟩, _, ⟨y₃₁, rfl⟩, hle⟩
  obtain ⟨A, hAX, hAY⟩ := cyclicSubmodule_le_iff.mp hle
  have hA11 := mul_mkLower3_entry11_eq_one hbot hAX hAY
  have hu : A.1 1 0 = u := by
    have h := congrFun (congrFun (congrArg Subtype.val hAX) 1) 0
    (conv_lhs at h => rw [eq_mkLower3 A, hA11]); simpa using h
  have hv := congrFun (congrFun (congrArg Subtype.val hAY) 1) 0
  (conv_lhs at hv => rw [eq_mkLower3 A, hu, hA11]); simpa using hv.symm
private lemma twoPoint_forall_sloped_iff {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) (u v m b : F) :
    (∀ M ∈ orderThreeAffinePointSet u x₂₂ x₃₂ x₃₃ v y₂₂ y₃₂ y₃₃,
      ∃ L ∈ {L : OrderThreeSub F | ∃ y₃₁ : F,
        L = cyclicSubmodule (mkLower3 1 0 x₂₂ 0 x₃₂ x₃₃) (mkLower3 m b y₂₂ y₃₁ y₃₂ y₃₃)},
      M ≤ L) ↔ v = u * m + b :=
  ⟨fun hall ↦ (twoPoint_exists_sloped_iff hbot u v m b).mp
    (let ⟨L, hL, hle⟩ := hall _ ⟨0, 0, rfl⟩; ⟨_, ⟨0, 0, rfl⟩, L, hL, hle⟩),
   fun h _ ⟨p₃₁, r₃₁, hm⟩ ↦ by subst h hm; exact ⟨_, ⟨r₃₁ - p₃₁ * m, rfl⟩,
    point_le_sloped_of_eq p₃₁ r₃₁⟩⟩
private lemma twoPoint_exists_vertical_iff {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) (u v c : F) :
    (∃ M ∈ orderThreeAffinePointSet u x₂₂ x₃₂ x₃₃ v y₂₂ y₃₂ y₃₃,
      ∃ L ∈ {L : OrderThreeSub F | ∃ x₃₁ : F,
        L = cyclicSubmodule (mkLower3 0 c x₂₂ x₃₁ x₃₂ x₃₃) (mkLower3 1 0 y₂₂ 0 y₃₂ y₃₃)},
      M ≤ L) ↔ u = c := by
  refine ⟨?_, fun h ↦ by subst h; exact ⟨_, ⟨0, 0, rfl⟩, _, ⟨0, rfl⟩, point_le_vertical_of_eq 0 0⟩⟩
  rintro ⟨_, ⟨p₃₁, r₃₁, rfl⟩, _, ⟨x₃₁, rfl⟩, hle⟩
  obtain ⟨A, hAX, hAY⟩ := cyclicSubmodule_le_iff.mp hle
  have hA11 := mul_mkLower3_entry11_eq_one hbot hAX hAY
  have hu := congrFun (congrFun (congrArg Subtype.val hAX) 1) 0
  (conv_lhs at hu => rw [eq_mkLower3 A, hA11]); simpa using hu.symm
private lemma twoPoint_forall_vertical_iff {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) (u v c : F) :
    (∀ M ∈ orderThreeAffinePointSet u x₂₂ x₃₂ x₃₃ v y₂₂ y₃₂ y₃₃,
      ∃ L ∈ {L : OrderThreeSub F | ∃ x₃₁ : F,
        L = cyclicSubmodule (mkLower3 0 c x₂₂ x₃₁ x₃₂ x₃₃) (mkLower3 1 0 y₂₂ 0 y₃₂ y₃₃)},
      M ≤ L) ↔ u = c :=
  ⟨fun hall ↦ (twoPoint_exists_vertical_iff hbot u v c).mp
    (let ⟨L, hL, hle⟩ := hall _ ⟨0, 0, rfl⟩; ⟨_, ⟨0, 0, rfl⟩, L, hL, hle⟩),
   fun h _ ⟨p₃₁, r₃₁, hm⟩ ↦ by subst h hm; exact ⟨_, ⟨p₃₁, rfl⟩, point_le_vertical_of_eq p₃₁ r₃₁⟩⟩
end FieldNormalization
section FiniteFieldLines
variable {F : Type*} [Field F] [Finite F]
private lemma parallel_orderThreeAffineLineEquiv_iff (p₂₁ r₂₁ : F) {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃))
    (k₁ k₂ : (F × F) ⊕ F) :
    Configuration.Parallel (OrderThreeAffinePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
        (orderThreeAffineLineEquiv p₂₁ r₂₁ hbot k₁) (orderThreeAffineLineEquiv p₂₁ r₂₁ hbot k₂) ↔
      Configuration.Parallel (F × F)
        (slopeInterceptLineEquiv F k₁) (slopeInterceptLineEquiv F k₂) := by
  let eIso := isoCoordAffinePlaneOfSlopeIntercept (orderThreeAffinePointEquiv p₂₁ r₂₁ hbot)
    (orderThreeAffineLineEquiv p₂₁ r₂₁ hbot) (orderThreeAffinePointEquiv_mem_inl p₂₁ r₂₁ hbot)
    (orderThreeAffinePointEquiv_mem_inr p₂₁ r₂₁ hbot)
  simpa [eIso] using (eIso.parallel_iff (l₁ := orderThreeAffineLineEquiv p₂₁ r₂₁ hbot k₁)
    (l₂ := orderThreeAffineLineEquiv p₂₁ r₂₁ hbot k₂)).symm
private lemma image_parallel_inl_eq (p₂₁ r₂₁ : F) {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) (m b₀ : F) :
    Subtype.val '' {L : OrderThreeAffineLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ |
      Configuration.Parallel (OrderThreeAffinePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
        (orderThreeAffineLineEquiv p₂₁ r₂₁ hbot (Sum.inl (m, b₀))) L} =
    {L | ∃ y₃₁ : F, L = cyclicSubmodule (mkLower3 1 0 x₂₂ 0 x₃₂ x₃₃)
      (mkLower3 m (r₂₁ - p₂₁ * m) y₂₂ y₃₁ y₃₂ y₃₃)} := by
  ext L; constructor
  · rintro ⟨L', hpar, rfl⟩
    obtain ⟨⟨m', y₃₁⟩ | c, rfl⟩ := (orderThreeAffineLineEquiv p₂₁ r₂₁ hbot).surjective L'
    · change Configuration.Parallel _ _ _ at hpar
      rw [parallel_orderThreeAffineLineEquiv_iff, parallel_slopeIntercept_inl_inl_iff] at hpar
      subst hpar; exact ⟨y₃₁, coe_orderThreeAffineLineEquiv_inl p₂₁ r₂₁ hbot m y₃₁⟩
    · change Configuration.Parallel _ _ _ at hpar
      rw [parallel_orderThreeAffineLineEquiv_iff] at hpar
      exact absurd hpar (not_parallel_slopeIntercept_inl_inr m b₀ c)
  · rintro ⟨y₃₁, rfl⟩
    refine ⟨orderThreeAffineLineEquiv p₂₁ r₂₁ hbot (Sum.inl (m, y₃₁)), ?_,
      coe_orderThreeAffineLineEquiv_inl p₂₁ r₂₁ hbot m y₃₁⟩
    change Configuration.Parallel _ _ _
    rw [parallel_orderThreeAffineLineEquiv_iff, parallel_slopeIntercept_inl_inl_iff]
private lemma image_parallel_inr_eq (p₂₁ r₂₁ : F) {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) (c₀ : F) :
    Subtype.val '' {L : OrderThreeAffineLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ |
      Configuration.Parallel (OrderThreeAffinePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
        (orderThreeAffineLineEquiv p₂₁ r₂₁ hbot (Sum.inr c₀)) L} =
    {L | ∃ x₃₁ : F, L = cyclicSubmodule (mkLower3 0 p₂₁ x₂₂ x₃₁ x₃₂ x₃₃)
      (mkLower3 1 0 y₂₂ 0 y₃₂ y₃₃)} := by
  ext L; constructor
  · rintro ⟨L', hpar, rfl⟩
    obtain ⟨⟨m', b'⟩ | x₃₁, rfl⟩ := (orderThreeAffineLineEquiv p₂₁ r₂₁ hbot).surjective L'
    · change Configuration.Parallel _ _ _ at hpar
      rw [parallel_orderThreeAffineLineEquiv_iff] at hpar
      exact absurd hpar.symm (not_parallel_slopeIntercept_inl_inr m' b' c₀)
    · exact ⟨x₃₁, coe_orderThreeAffineLineEquiv_inr p₂₁ r₂₁ hbot x₃₁⟩
  · rintro ⟨x₃₁, rfl⟩
    refine ⟨orderThreeAffineLineEquiv p₂₁ r₂₁ hbot (Sum.inr x₃₁), ?_,
      coe_orderThreeAffineLineEquiv_inr p₂₁ r₂₁ hbot x₃₁⟩
    change Configuration.Parallel _ _ _; rw [parallel_orderThreeAffineLineEquiv_iff]
    exact parallel_slopeIntercept_inr_inr c₀ x₃₁
/-- **Explicit parallel-class characterization of `orderThreeTwoAffineLineSet`.** -/
theorem mem_orderThreeTwoAffineLineSet_iff_sloped_or_vertical {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃))
    {l : Set (OrderThreeSub F)} :
    l ∈ orderThreeTwoAffineLineSet x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ ↔
      (∃ m y₂₁ : F, l = {L | ∃ y₃₁ : F,
        L = cyclicSubmodule (mkLower3 1 0 x₂₂ 0 x₃₂ x₃₃) (mkLower3 m y₂₁ y₂₂ y₃₁ y₃₂ y₃₃)}) ∨
      (∃ x₂₁ : F, l = {L | ∃ x₃₁ : F,
        L = cyclicSubmodule (mkLower3 0 x₂₁ x₂₂ x₃₁ x₃₂ x₃₃) (mkLower3 1 0 y₂₂ 0 y₃₂ y₃₃)}) := by
  rw [mem_orderThreeTwoAffineLineSet_iff]; constructor
  · rintro ⟨p₂₁, r₂₁, L₀, rfl⟩
    obtain ⟨⟨m, b₀⟩ | c₀, rfl⟩ := (orderThreeAffineLineEquiv p₂₁ r₂₁ hbot).surjective L₀
    · exact Or.inl ⟨m, r₂₁ - p₂₁ * m, image_parallel_inl_eq p₂₁ r₂₁ hbot m b₀⟩
    · exact Or.inr ⟨p₂₁, image_parallel_inr_eq p₂₁ r₂₁ hbot c₀⟩
  · rintro (⟨m, y₂₁, rfl⟩ | ⟨x₂₁, rfl⟩)
    · refine ⟨0, y₂₁, orderThreeAffineLineEquiv 0 y₂₁ hbot (Sum.inl (m, 0)), ?_⟩
      simpa using (image_parallel_inl_eq 0 y₂₁ hbot m 0).symm
    · exact ⟨x₂₁, 0, orderThreeAffineLineEquiv x₂₁ 0 hbot (Sum.inr 0),
        (image_parallel_inr_eq x₂₁ 0 hbot 0).symm⟩
/-- **Dual `x₁₁`-parameterized characterization of `orderThreeTwoAffineLineSet`.** -/
theorem mem_orderThreeTwoAffineLineSet_iff_param_or_zero {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃))
    {l : Set (OrderThreeSub F)} :
    l ∈ orderThreeTwoAffineLineSet x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ ↔
      (∃ x₁₁ x₂₁ : F, l = {L | ∃ x₃₁ : F,
        L = cyclicSubmodule (mkLower3 x₁₁ x₂₁ x₂₂ x₃₁ x₃₂ x₃₃) (mkLower3 1 0 y₂₂ 0 y₃₂ y₃₃)}) ∨
      (∃ y₂₁ : F, l = {L | ∃ y₃₁ : F,
        L = cyclicSubmodule (mkLower3 1 0 x₂₂ 0 x₃₂ x₃₃) (mkLower3 0 y₂₁ y₂₂ y₃₁ y₃₂ y₃₃)}) := by
  rw [mem_orderThreeTwoAffineLineSet_iff_sloped_or_vertical hbot]; constructor
  · rintro (⟨m, y₂₁, rfl⟩ | ⟨x₂₁, rfl⟩)
    · by_cases hm : m = 0
      · subst hm; exact Or.inr ⟨y₂₁, rfl⟩
      · exact Or.inl ⟨m⁻¹, -y₂₁ * m⁻¹, sloped_orderThreeTwoAffineLine_eq_reciprocal hm y₂₁⟩
    · exact Or.inl ⟨0, x₂₁, rfl⟩
  · rintro (⟨x₁₁, x₂₁, rfl⟩ | ⟨y₂₁, rfl⟩)
    · by_cases hx : x₁₁ = 0
      · subst hx; exact Or.inr ⟨x₂₁, rfl⟩
      · refine Or.inl ⟨x₁₁⁻¹, -x₂₁ * x₁₁⁻¹, ?_⟩
        simpa [inv_inv, neg_neg, mul_assoc, inv_mul_cancel₀ hx] using
          (sloped_orderThreeTwoAffineLine_eq_reciprocal (x₂₂ := x₂₂) (x₃₂ := x₃₂) (x₃₃ := x₃₃)
            (y₂₂ := y₂₂) (y₃₂ := y₃₂) (y₃₃ := y₃₃) (inv_ne_zero hx) (-x₂₁ * x₁₁⁻¹)).symm
    · exact Or.inl ⟨0, y₂₁, rfl⟩
end FiniteFieldLines
end ParallelClassCharacterization
/-! ### 3. Coordinatization, Theorem 9 affine plane structure, and enumeration -/
section CoordinatizationAndTheoremNine
section PointBijection
variable {F : Type*} [Field F]
/-- **Coordinate bijection for `OrderThreeTwoAffinePoint`.** -/
noncomputable def orderThreeTwoAffinePointEquiv {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) :
    F × F ≃ OrderThreeTwoAffinePoint x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ :=
  Equiv.ofBijective
    (fun uv ↦ ⟨orderThreeAffinePointSet uv.1 x₂₂ x₃₂ x₃₃ uv.2 y₂₂ y₃₂ y₃₃, uv.1, uv.2, rfl⟩)
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ h ↦
      let ⟨hp, hr⟩ := (orderThreeTwoAffinePoint_pointSet_eq_iff hbot).mp (congrArg Subtype.val h)
      Prod.ext hp hr,
     fun ⟨_, p₂₁, r₂₁, hP⟩ ↦ ⟨(p₂₁, r₂₁), Subtype.ext hP.symm⟩⟩
/-- Underlying set of submodules of `orderThreeTwoAffinePointEquiv hbot uv`. -/
@[simp, grind =] theorem coe_orderThreeTwoAffinePointEquiv_apply {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) (uv : F × F) :
    (orderThreeTwoAffinePointEquiv hbot uv).1 =
      orderThreeAffinePointSet uv.1 x₂₂ x₃₂ x₃₃ uv.2 y₂₂ y₃₂ y₃₃ := by rfl
/-- Every valid `OrderThreeTwoAffinePoint` carrier has `Nat.card F ^ 2` `2`-points. -/
theorem card_orderThreeTwoAffinePoint {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) :
    Nat.card (OrderThreeTwoAffinePoint x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃) = Nat.card F ^ 2 := by
  rw [Nat.card_congr (orderThreeTwoAffinePointEquiv hbot).symm, Nat.card_prod, sq]
/-- Every canonical subset-indexed `2`-affine plane has `Nat.card F ^ 2` `2`-points. -/
theorem card_orderThreeSubsetTwoAffinePoint (t : SubsetIdx F) :
    Nat.card (OrderThreeSubsetTwoAffinePoint t) = Nat.card F ^ 2 :=
  card_orderThreeTwoAffinePoint
    (isUnimodularPair_canonicalLowerRight ((orderThreeSubsetIndexEquiv F).symm t))
end PointBijection
section TheoremNinePlanes
variable {F : Type*} [Field F] [Finite F]
/-- **Slope–intercept bijection for `OrderThreeTwoAffineLine`.** -/
noncomputable def orderThreeTwoAffineLineEquiv {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) :
    (F × F) ⊕ F ≃ OrderThreeTwoAffineLine x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ :=
  Equiv.ofBijective
    (Sum.elim
      (fun mb ↦ ⟨{L | ∃ y₃₁ : F,
          L = cyclicSubmodule (mkLower3 1 0 x₂₂ 0 x₃₂ x₃₃) (mkLower3 mb.1 mb.2 y₂₂ y₃₁ y₃₂ y₃₃)},
        (mem_orderThreeTwoAffineLineSet_iff_sloped_or_vertical hbot).mpr
          (Or.inl ⟨mb.1, mb.2, rfl⟩)⟩)
      (fun c ↦ ⟨{L | ∃ x₃₁ : F,
          L = cyclicSubmodule (mkLower3 0 c x₂₂ x₃₁ x₃₂ x₃₃) (mkLower3 1 0 y₂₂ 0 y₃₂ y₃₃)},
        (mem_orderThreeTwoAffineLineSet_iff_sloped_or_vertical hbot).mpr (Or.inr ⟨c, rfl⟩)⟩))
    ⟨by
      have hne (m b c : F) (he : ({L | ∃ y₃₁ : F, L = cyclicSubmodule (mkLower3 1 0 x₂₂ 0 x₃₂ x₃₃)
            (mkLower3 m b y₂₂ y₃₁ y₃₂ y₃₃)} : Set (OrderThreeSub F)) =
          {L | ∃ x₃₁ : F, L = cyclicSubmodule (mkLower3 0 c x₂₂ x₃₁ x₃₂ x₃₃)
            (mkLower3 1 0 y₂₂ 0 y₃₂ y₃₃)}) : False := by
        have hiff : (c * m + b + 1 = c * m + b) ↔ (c = c) := by
          rw [← twoPoint_forall_sloped_iff hbot c (c * m + b + 1) m b,
            ← twoPoint_forall_vertical_iff hbot c (c * m + b + 1) c]
          exact Eq.to_iff (congrArg (fun S ↦ ∀ M ∈ _, ∃ L ∈ S, M ≤ L) he)
        exact one_ne_zero (α := F) (by linear_combination hiff.mpr rfl)
      rintro (⟨m₁, b₁⟩ | c₁) (⟨m₂, b₂⟩ | c₂) h
      · have heq (u v : F) : v = u * m₁ + b₁ ↔ v = u * m₂ + b₂ := by
          rw [← twoPoint_forall_sloped_iff hbot u v m₁ b₁,
            ← twoPoint_forall_sloped_iff hbot u v m₂ b₂]
          exact Eq.to_iff (congrArg (fun l ↦ ∀ M ∈ _, ∃ L ∈ l.1, M ≤ L) h)
        have hb : b₁ = b₂ := by simpa using (heq 0 b₁).mp (by ring)
        have h1 := (heq 1 (m₁ + b₁)).mp (by ring)
        exact congrArg Sum.inl (Prod.ext (by linear_combination h1 - hb) hb)
      · exact False.elim (hne m₁ b₁ c₂ (congrArg Subtype.val h))
      · exact False.elim (hne m₂ b₂ c₁ (congrArg Subtype.val h).symm)
      · have hiff : (c₁ = c₁) ↔ (c₁ = c₂) := by
          rw [← twoPoint_forall_vertical_iff hbot c₁ 0 c₁,
            ← twoPoint_forall_vertical_iff hbot c₁ 0 c₂]
          exact Eq.to_iff (congrArg (fun l ↦ ∀ M ∈ _, ∃ L ∈ l.1, M ≤ L) h)
        exact congrArg Sum.inr (hiff.mp rfl),
     fun ⟨_, hl⟩ ↦ ((mem_orderThreeTwoAffineLineSet_iff_sloped_or_vertical hbot).mp hl).elim
      (fun ⟨m, b, e⟩ ↦ ⟨Sum.inl (m, b), Subtype.ext e.symm⟩)
      fun ⟨c, e⟩ ↦ ⟨Sum.inr c, Subtype.ext e.symm⟩⟩
/-- Underlying set of submodules of `orderThreeTwoAffineLineEquiv hbot (Sum.inl (m, y₂₁))`. -/
@[simp, grind =] theorem coe_orderThreeTwoAffineLineEquiv_inl {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) (m y₂₁ : F) :
    (orderThreeTwoAffineLineEquiv hbot (Sum.inl (m, y₂₁))).1 = {L | ∃ y₃₁ : F,
      L = cyclicSubmodule (mkLower3 1 0 x₂₂ 0 x₃₂ x₃₃) (mkLower3 m y₂₁ y₂₂ y₃₁ y₃₂ y₃₃)} := by rfl
/-- Underlying set of submodules of `orderThreeTwoAffineLineEquiv hbot (Sum.inr x₂₁)`. -/
@[simp, grind =] theorem coe_orderThreeTwoAffineLineEquiv_inr {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) (x₂₁ : F) :
    (orderThreeTwoAffineLineEquiv hbot (Sum.inr x₂₁)).1 = {L | ∃ x₃₁ : F,
      L = cyclicSubmodule (mkLower3 0 x₂₁ x₂₂ x₃₁ x₃₂ x₃₃) (mkLower3 1 0 y₂₂ 0 y₃₂ y₃₃)} := by rfl
/-- **Equivalence of universal and existential `2`-affine incidence.** -/
theorem mem_orderThreeTwoAffineLine_iff_exists {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃))
    {P : OrderThreeTwoAffinePoint x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃}
    {l : OrderThreeTwoAffineLine x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃} :
    P ∈ l ↔ ∃ M ∈ P.1, ∃ L ∈ l.1, M ≤ L := by
  obtain ⟨⟨u, v⟩, rfl⟩ := (orderThreeTwoAffinePointEquiv hbot).surjective P
  obtain ⟨⟨m, b⟩ | c, rfl⟩ := (orderThreeTwoAffineLineEquiv hbot).surjective l
  · rw [mem_orderThreeTwoAffineLine_iff, coe_orderThreeTwoAffinePointEquiv_apply,
      coe_orderThreeTwoAffineLineEquiv_inl, twoPoint_forall_sloped_iff hbot,
      twoPoint_exists_sloped_iff hbot]
  · rw [mem_orderThreeTwoAffineLine_iff, coe_orderThreeTwoAffinePointEquiv_apply,
      coe_orderThreeTwoAffineLineEquiv_inr, twoPoint_forall_vertical_iff hbot,
      twoPoint_exists_vertical_iff hbot]
/-- Slope–intercept incidence for `orderThreeTwoAffinePointEquiv` and sloped `2`-lines. -/
theorem orderThreeTwoAffinePointEquiv_mem_inl {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) (u v m b : F) :
    orderThreeTwoAffinePointEquiv hbot (u, v) ∈
      orderThreeTwoAffineLineEquiv hbot (Sum.inl (m, b)) ↔ v = u * m + b :=
  twoPoint_forall_sloped_iff hbot u v m b
/-- Vertical-line incidence for `orderThreeTwoAffinePointEquiv` and vertical `2`-lines. -/
theorem orderThreeTwoAffinePointEquiv_mem_inr {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) (u v c : F) :
    orderThreeTwoAffinePointEquiv hbot (u, v) ∈
      orderThreeTwoAffineLineEquiv hbot (Sum.inr c) ↔ u = c :=
  twoPoint_forall_vertical_iff hbot u v c
/-- **Coordinatization isomorphism for `2`-affine planes over a finite field.** -/
noncomputable def orderThreeTwoAffinePlaneIso {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) :
    Configuration.Iso (OrderThreeTwoAffinePoint x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃)
      (OrderThreeTwoAffineLine x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃) (F × F) (Configuration.AffinePlaneLine F) :=
  isoCoordAffinePlaneOfSlopeIntercept (orderThreeTwoAffinePointEquiv hbot)
    (orderThreeTwoAffineLineEquiv hbot) (orderThreeTwoAffinePointEquiv_mem_inl hbot)
    (orderThreeTwoAffinePointEquiv_mem_inr hbot)
/-- **Affine plane structure on `(OrderThreeTwoAffinePoint ..., OrderThreeTwoAffineLine ...)`.** -/
theorem orderThreeTwoAffinePlane {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) :
    Configuration.AffinePlane (OrderThreeTwoAffinePoint x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃)
      (OrderThreeTwoAffineLine x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃) :=
  affinePlane_of_slopeIntercept (orderThreeTwoAffinePointEquiv hbot)
    (orderThreeTwoAffineLineEquiv hbot) (orderThreeTwoAffinePointEquiv_mem_inl hbot)
    (orderThreeTwoAffinePointEquiv_mem_inr hbot)
/-- **Affine order `Nat.card F` of `(OrderThreeTwoAffinePoint, OrderThreeTwoAffineLine)`.** -/
theorem orderThreeTwoAffinePlane_order {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) :
    (let _ := orderThreeTwoAffinePlane hbot
     Configuration.AffinePlane.order (OrderThreeTwoAffinePoint x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃)
       (OrderThreeTwoAffineLine x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃)) = Nat.card F := by
  let _ := orderThreeTwoAffinePlane hbot
  exact affineOrder_of_slopeIntercept (orderThreeTwoAffinePointEquiv hbot)
    (orderThreeTwoAffineLineEquiv hbot) (orderThreeTwoAffinePointEquiv_mem_inl hbot)
    (orderThreeTwoAffinePointEquiv_mem_inr hbot)
/-- Every valid `OrderThreeTwoAffineLine` carrier has `Nat.card F * (Nat.card F + 1)` `2`-lines. -/
theorem card_orderThreeTwoAffineLine {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃)) :
    Nat.card (OrderThreeTwoAffineLine x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃) =
      Nat.card F * (Nat.card F + 1) := by
  rw [Nat.card_congr (orderThreeTwoAffineLineEquiv hbot).symm, Nat.card_sum, Nat.card_prod]; ring
/-- Every `2`-line `l` of a valid `2`-affine plane is incident with `Nat.card F` `2`-points. -/
theorem card_points_on_orderThreeTwoAffineLine {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃))
    (l : OrderThreeTwoAffineLine x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃) :
    Nat.card {P : OrderThreeTwoAffinePoint x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ // P ∈ l} = Nat.card F := by
  obtain ⟨⟨m, b⟩ | c, rfl⟩ := (orderThreeTwoAffineLineEquiv hbot).surjective l
  · exact (Nat.card_congr
      { toFun := fun u : F ↦ ⟨orderThreeTwoAffinePointEquiv hbot (u, u * m + b),
          (orderThreeTwoAffinePointEquiv_mem_inl hbot u (u * m + b) m b).mpr rfl⟩
        invFun := fun P ↦ ((orderThreeTwoAffinePointEquiv hbot).symm P.1).1
        left_inv := fun _ ↦ by simp
        right_inv := fun ⟨P, hP⟩ ↦ by
          obtain ⟨⟨u, v⟩, rfl⟩ := (orderThreeTwoAffinePointEquiv hbot).surjective P
          obtain rfl := (orderThreeTwoAffinePointEquiv_mem_inl hbot u v m b).mp hP; simp }).symm
  · exact (Nat.card_congr
      { toFun := fun v : F ↦ ⟨orderThreeTwoAffinePointEquiv hbot (c, v),
          (orderThreeTwoAffinePointEquiv_mem_inr hbot c v c).mpr rfl⟩
        invFun := fun P ↦ ((orderThreeTwoAffinePointEquiv hbot).symm P.1).2
        left_inv := fun _ ↦ by simp
        right_inv := fun ⟨P, hP⟩ ↦ by
          obtain ⟨⟨u, v⟩, rfl⟩ := (orderThreeTwoAffinePointEquiv hbot).surjective P
          obtain rfl := (orderThreeTwoAffinePointEquiv_mem_inr hbot u v c).mp hP; simp }).symm
/-- Every `2`-line `l` of a valid `2`-affine plane consists of `Nat.card F` ordinary lines. -/
theorem card_submodules_in_orderThreeTwoAffineLine {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃))
    (l : OrderThreeTwoAffineLine x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃) : Nat.card l.1 = Nat.card F := by
  obtain ⟨⟨m, y₂₁⟩ | x₂₁, rfl⟩ := (orderThreeTwoAffineLineEquiv hbot).surjective l
  · refine (Nat.card_congr (Equiv.ofBijective
      (fun y₃₁ : F ↦ (⟨cyclicSubmodule (mkLower3 1 0 x₂₂ 0 x₃₂ x₃₃)
          (mkLower3 m y₂₁ y₂₂ y₃₁ y₃₂ y₃₃), y₃₁, rfl⟩ :
        (orderThreeTwoAffineLineEquiv hbot (Sum.inl (m, y₂₁))).1))
      ⟨fun b₁ b₂ h ↦ by
        have hl : orderThreeAffineLineEquiv 0 y₂₁ hbot (Sum.inl (m, b₁)) =
            orderThreeAffineLineEquiv 0 y₂₁ hbot (Sum.inl (m, b₂)) :=
          Subtype.ext (by simpa using congrArg Subtype.val h)
        exact (Prod.ext_iff.mp (Sum.inl.inj ((orderThreeAffineLineEquiv 0 y₂₁ hbot).injective
          hl))).2,
       fun ⟨_, y₃₁, hL⟩ ↦ ⟨y₃₁, Subtype.ext hL.symm⟩⟩)).symm
  · refine (Nat.card_congr (Equiv.ofBijective
      (fun x₃₁ : F ↦ (⟨cyclicSubmodule (mkLower3 0 x₂₁ x₂₂ x₃₁ x₃₂ x₃₃)
          (mkLower3 1 0 y₂₂ 0 y₃₂ y₃₃), x₃₁, rfl⟩ :
        (orderThreeTwoAffineLineEquiv hbot (Sum.inr x₂₁)).1))
      ⟨fun c₁ c₂ h ↦ by
        have hl : orderThreeAffineLineEquiv x₂₁ 0 hbot (Sum.inr c₁) =
            orderThreeAffineLineEquiv x₂₁ 0 hbot (Sum.inr c₂) :=
          Subtype.ext (by simpa using congrArg Subtype.val h)
        exact Sum.inr.inj ((orderThreeAffineLineEquiv x₂₁ 0 hbot).injective hl),
       fun ⟨_, x₃₁, hL⟩ ↦ ⟨x₃₁, Subtype.ext hL.symm⟩⟩)).symm
/-- Every `2`-point `P` of a valid `2`-affine plane consists of `Nat.card F ^ 2` submodules. -/
theorem card_submodules_in_orderThreeTwoAffinePoint {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃))
    (P : OrderThreeTwoAffinePoint x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃) : Nat.card P.1 = Nat.card F ^ 2 := by
  obtain ⟨p₂₁, r₂₁, hP⟩ := P.2; rw [hP]; exact card_orderThreeAffinePoint p₂₁ r₂₁ hbot
/-- **Mutual isomorphism between any two valid `2`-affine planes over `F`.** -/
noncomputable def orderThreeTwoAffinePlaneMutualIso
    {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ x'₂₂ x'₃₂ x'₃₃ y'₂₂ y'₃₂ y'₃₃ : F}
    (hbot₁ : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃))
    (hbot₂ : IsUnimodularPair (mkLower2 x'₂₂ x'₃₂ x'₃₃) (mkLower2 y'₂₂ y'₃₂ y'₃₃)) :
    Configuration.Iso (OrderThreeTwoAffinePoint x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃)
      (OrderThreeTwoAffineLine x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃)
      (OrderThreeTwoAffinePoint x'₂₂ x'₃₂ x'₃₃ y'₂₂ y'₃₂ y'₃₃)
      (OrderThreeTwoAffineLine x'₂₂ x'₃₂ x'₃₃ y'₂₂ y'₃₂ y'₃₃) :=
  (orderThreeTwoAffinePlaneIso hbot₁).trans (orderThreeTwoAffinePlaneIso hbot₂).symm
/-- Coordinatization isomorphism for the canonical subset-indexed `2`-affine plane `t`. -/
noncomputable def orderThreeSubsetTwoAffinePlaneIso (t : SubsetIdx F) :
    Configuration.Iso (OrderThreeSubsetTwoAffinePoint t) (OrderThreeSubsetTwoAffineLine t)
      (F × F) (Configuration.AffinePlaneLine F) :=
  orderThreeTwoAffinePlaneIso (isUnimodularPair_canonicalLowerRight _)
/-- Affine plane structure on `(OrderThreeSubsetTwoAffinePoint t, ...)`. -/
theorem orderThreeSubsetTwoAffinePlane (t : SubsetIdx F) :
    Configuration.AffinePlane (OrderThreeSubsetTwoAffinePoint t)
      (OrderThreeSubsetTwoAffineLine t) :=
  orderThreeTwoAffinePlane (isUnimodularPair_canonicalLowerRight _)
/-- Affine order `Nat.card F` of `(OrderThreeSubsetTwoAffinePoint t, ...)`. -/
theorem orderThreeSubsetTwoAffinePlane_order (t : SubsetIdx F) :
    (let _ := orderThreeSubsetTwoAffinePlane t
     Configuration.AffinePlane.order
       (OrderThreeSubsetTwoAffinePoint t) (OrderThreeSubsetTwoAffineLine t)) = Nat.card F :=
  orderThreeTwoAffinePlane_order (isUnimodularPair_canonicalLowerRight _)
/-- Every canonical subset-indexed `2`-affine plane has `Nat.card F * (Nat.card F + 1)` lines. -/
theorem card_orderThreeSubsetTwoAffineLine (t : SubsetIdx F) :
    Nat.card (OrderThreeSubsetTwoAffineLine t) = Nat.card F * (Nat.card F + 1) :=
  card_orderThreeTwoAffineLine (isUnimodularPair_canonicalLowerRight _)
end TheoremNinePlanes
section Enumeration
variable {F : Type*} [Field F]
/-- **Injectivity of `orderThreeSubsetTwoAffinePointSet`.** -/
@[simp, grind =] theorem orderThreeSubsetTwoAffinePointSet_inj {t₁ t₂ : SubsetIdx F} :
    orderThreeSubsetTwoAffinePointSet (F := F) t₁ =
      orderThreeSubsetTwoAffinePointSet (F := F) t₂ ↔ t₁ = t₂ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hm₁ : orderThreeCanonicalAffinePointSet ((orderThreeSubsetIndexEquiv F).symm t₁) (0, 0) ∈
      orderThreeSubsetTwoAffinePointSet t₁ :=
    mem_orderThreeSubsetTwoAffinePointSet_iff.mpr ⟨0, 0, rfl⟩
  obtain ⟨p₂₁, r₂₁, hcan⟩ := mem_orderThreeSubsetTwoAffinePointSet_iff.mp (heq ▸ hm₁)
  exact (orderThreeSubsetIndexEquiv F).symm.injective
    (orderThreeCanonicalAffinePointSet_inj.mp hcan).1
/-- Explicit bijection between `((F × F) ⊕ F) ⊕ ((F × F × F) ⊕ (F × F))` and canonical `2`-affine
point sets. -/
noncomputable def orderThreeSubsetTwoAffinePointSetEquiv :
    SubsetIdx F ≃
      {S : Set (Set (OrderThreeSub F)) // ∃ t, S = orderThreeSubsetTwoAffinePointSet t} :=
  Equiv.ofBijective (fun t ↦ ⟨orderThreeSubsetTwoAffinePointSet t, t, rfl⟩)
    ⟨fun _ _ h ↦ orderThreeSubsetTwoAffinePointSet_inj.mp (congrArg Subtype.val h),
     fun ⟨_, t, hS⟩ ↦ ⟨t, Subtype.ext hS.symm⟩⟩
/-- **Exact count `q(q + 1)²` of distinct canonical `2`-affine planes over a finite field `F`.** -/
theorem card_orderThreeSubsetTwoAffinePointSet_eq [Finite F] :
    Nat.card {S : Set (Set (OrderThreeSub F)) //
        ∃ t, S = orderThreeSubsetTwoAffinePointSet (F := F) t} =
      Nat.card F * (Nat.card F + 1) ^ 2 := by
  rw [Nat.card_congr orderThreeSubsetTwoAffinePointSetEquiv.symm]
  simp only [Nat.card_sum, Nat.card_prod]; ring
end Enumeration
end CoordinatizationAndTheoremNine
/-! ### 4. Figure 2 (`ZMod 3`) and `ZMod 2` intended-domain witnesses -/
section Witnesses
/-- Over `ZMod 3`, the canonical `2`-affine plane at `Sum.inl (Sum.inl (0, 0))` has `9` points. -/
theorem card_orderThreeSubsetTwoAffinePoint_zmodThree :
    Nat.card (OrderThreeSubsetTwoAffinePoint (Sum.inl (Sum.inl ((0 : ZMod 3), 0)))) = 9 := by
  rw [card_orderThreeSubsetTwoAffinePoint, Nat.card_zmod 3]; norm_num
/-- Over `ZMod 3`, every `2`-point at `Sum.inl (Sum.inl (0, 0))` consists of `9` submodules. -/
theorem card_submodules_in_orderThreeSubsetTwoAffinePoint_zmodThree
    (P : OrderThreeSubsetTwoAffinePoint (Sum.inl (Sum.inl ((0 : ZMod 3), 0)))) :
    Nat.card P.1 = 9 := by
  rw [card_submodules_in_orderThreeTwoAffinePoint (isUnimodularPair_canonicalLowerRight _) P,
    Nat.card_zmod 3]; norm_num
/-- Over `ZMod 3`, the canonical `2`-affine plane at `Sum.inl (Sum.inl (0, 0))` has `12` lines. -/
theorem card_orderThreeSubsetTwoAffineLine_zmodThree :
    Nat.card (OrderThreeSubsetTwoAffineLine (Sum.inl (Sum.inl ((0 : ZMod 3), 0)))) = 12 := by
  rw [card_orderThreeSubsetTwoAffineLine, Nat.card_zmod 3]
/-- Over `ZMod 3`, every `2`-line at `Sum.inl (Sum.inl (0, 0))` consists of `3` submodules. -/
theorem card_submodules_in_orderThreeSubsetTwoAffineLine_zmodThree
    (l : OrderThreeSubsetTwoAffineLine (Sum.inl (Sum.inl ((0 : ZMod 3), 0)))) :
    Nat.card l.1 = 3 := by
  rw [card_submodules_in_orderThreeTwoAffineLine (isUnimodularPair_canonicalLowerRight _) l,
    Nat.card_zmod 3]
/-- Over `ZMod 3`, every `2`-line at `Sum.inl (Sum.inl (0, 0))` is incident with `3` `2`-points. -/
theorem card_points_on_orderThreeSubsetTwoAffineLine_zmodThree
    (l : OrderThreeSubsetTwoAffineLine (Sum.inl (Sum.inl ((0 : ZMod 3), 0)))) :
    Nat.card {P : OrderThreeSubsetTwoAffinePoint (Sum.inl (Sum.inl ((0 : ZMod 3), 0))) //
      P ∈ l} = 3 := by
  rw [card_points_on_orderThreeTwoAffineLine (isUnimodularPair_canonicalLowerRight _) l,
    Nat.card_zmod 3]
/-- Over `ZMod 3`, the canonical `2`-affine plane at `Sum.inl (Sum.inl (0, 0))` has order `3`. -/
theorem orderThreeSubsetTwoAffinePlane_order_zmodThree :
    @Configuration.AffinePlane.order
      (OrderThreeSubsetTwoAffinePoint (Sum.inl (Sum.inl ((0 : ZMod 3), 0))))
      (OrderThreeSubsetTwoAffineLine (Sum.inl (Sum.inl ((0 : ZMod 3), 0)))) _
      (orderThreeSubsetTwoAffinePlane (Sum.inl (Sum.inl ((0 : ZMod 3), 0)))) = 3 :=
  (orderThreeSubsetTwoAffinePlane_order (Sum.inl (Sum.inl ((0 : ZMod 3), 0)))).trans
    (Nat.card_zmod 3)
/-- Over `ZMod 3`, there are `48` distinct canonical `2`-affine planes across `ℙ(T_3(ZMod 3))`. -/
theorem card_orderThreeSubsetTwoAffinePointSet_zmodThree :
    Nat.card {S : Set (Set (OrderThreeSub (ZMod 3))) //
      ∃ t, S = orderThreeSubsetTwoAffinePointSet t} = 48 := by
  rw [card_orderThreeSubsetTwoAffinePointSet_eq (F := ZMod 3), Nat.card_zmod 3]; norm_num
/-- Over `ZMod 2`, the canonical `2`-affine plane at `Sum.inl (Sum.inl (0, 0))` has `4` points. -/
theorem card_orderThreeSubsetTwoAffinePoint_zmodTwo :
    Nat.card (OrderThreeSubsetTwoAffinePoint (Sum.inl (Sum.inl ((0 : ZMod 2), 0)))) = 4 := by
  rw [card_orderThreeSubsetTwoAffinePoint, Nat.card_zmod 2]; norm_num
/-- Over `ZMod 2`, the canonical `2`-affine plane at `Sum.inl (Sum.inl (0, 0))` has `6` lines. -/
theorem card_orderThreeSubsetTwoAffineLine_zmodTwo :
    Nat.card (OrderThreeSubsetTwoAffineLine (Sum.inl (Sum.inl ((0 : ZMod 2), 0)))) = 6 := by
  rw [card_orderThreeSubsetTwoAffineLine, Nat.card_zmod 2]
/-- Over `ZMod 2`, the canonical `2`-affine plane at `Sum.inl (Sum.inl (0, 0))` has order `2`. -/
theorem orderThreeSubsetTwoAffinePlane_order_zmodTwo :
    @Configuration.AffinePlane.order
      (OrderThreeSubsetTwoAffinePoint (Sum.inl (Sum.inl ((0 : ZMod 2), 0))))
      (OrderThreeSubsetTwoAffineLine (Sum.inl (Sum.inl ((0 : ZMod 2), 0)))) _
      (orderThreeSubsetTwoAffinePlane (Sum.inl (Sum.inl ((0 : ZMod 2), 0)))) = 2 :=
  (orderThreeSubsetTwoAffinePlane_order (Sum.inl (Sum.inl ((0 : ZMod 2), 0)))).trans
    (Nat.card_zmod 2)
/-- Over `ZMod 2`, there are `18` distinct canonical `2`-affine planes across `ℙ(T_3(ZMod 2))`. -/
theorem card_orderThreeSubsetTwoAffinePointSet_zmodTwo :
    Nat.card {S : Set (Set (OrderThreeSub (ZMod 2))) //
      ∃ t, S = orderThreeSubsetTwoAffinePointSet t} = 18 := by
  rw [card_orderThreeSubsetTwoAffinePointSet_eq (F := ZMod 2), Nat.card_zmod 2]; norm_num
end Witnesses
end Papers.arxiv_1903_04287
