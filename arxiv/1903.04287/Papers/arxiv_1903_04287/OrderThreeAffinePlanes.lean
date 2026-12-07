module

public import Papers.arxiv_1903_04287.OrderThreeAffineBase

import Mathlib.Tactic.LinearCombination

/-!
# Enumeration, Mutual Isomorphism, and Line Criteria for Order-`3` Affine Planes

Completion of Theorem 7 (, 1113–1118) and Corollary 5
(, 1122–1170) of Edyta Bartnicka and Metod Saniga,
*Affine and Projective Planes Linked with Projective Lines over Certain Rings of Lower Triangular
Matrices* (`arXiv:1903.04287v2`), under standard Lean axioms, with `ZMod 2` and `ZMod 3` witnesses.

## Main declarations & errata
* **Theorem 7**: `card_points_on_orderThreeAffineLine` (`_of_subset`),
  `orderThreeAffinePointSetEquiv`, `card_orderThreeAffinePointSet_eq`,
  `orderThreeAffinePlaneMutualIso` (`OfSubset`), `nonempty_iso_orderThreeAffinePlane`
  (`_of_subset`).
* **Corollary 5**: `OrderThreeSameSubsetAffineLine`, `OrderThreeSameAffinePlaneLine`,
  `OrderThreeParallelAffineLine`, `exists_mem_orderThreeCanonicalAffineLineSet_iff`,
  `sameSubset_orderThreeAffineLine_iff_samePointSubset` (`_exists_unit`, `_of_canonical`),
  `sameAffinePlane_orderThreeAffineLine_iff` (`_of_canonical`), `ne_cyclicSubmodule_replace31_iff`,
  `parallel_orderThreeAffineLine_ofUnimodularOn_iff`, `parallel_orderThreeAffineLine_iff`,
  `ne_of_parallel_orderThreeAffineLine_iff_of_canonical`, `*_zmodTwo`, `*_zmodThree`.
* **Source discrepancies & notes**:  (1123–1131) entrywise equality requires
  canonical pairs (`not_forall_sameSubset_orderThreeAffineLine_iff_entries_eq_zmodTwo`);
   (1140–1153) writes `(s₂₁, s'₂₁, s₃₁, s'₃₁, v₃₁, v'₃₁)` in matrices vs
  `(p₂₁, r₂₁, p₃₁, r₃₁, s₃₁, v₃₁)` in equations;  (1157–1168) first
  sentence holds unnormalized (`parallel_orderThreeAffineLine_iff`), while `w₃₁ ≠ x₃₁ ∨ z₃₁ ≠ y₃₁`
  requires canonical pairs (`not_forall_ne_of_parallel_orderThreeAffineLine_iff_zmodTwo`).
-/
public section
namespace Papers.arxiv_1903_04287
open Matrix
local notation "OrderThreeSub " F =>
  Submodule (OrderThreeRing F) (OrderThreeRing F × OrderThreeRing F)
local notation "OrderThreeProj " F => LowerTriangularProjectiveLine 3 F
/-! ### 1. Line-point cardinality, `q^3 (q + 1)^2` plane enumeration, and mutual isomorphism -/
section TheoremSevenCompletion
private lemma unimod_orderThreeCanonicalLowerRightPair {R : Type*} [Ring R] [Nontrivial R]
    (s : (Unit ⊕ R) × ((R × R) ⊕ R)) :
    IsUnimodularPair (orderThreeCanonicalLowerRightPair s).1
      (orderThreeCanonicalLowerRightPair s).2 := by
  rcases s with ⟨u | k, ⟨a, b⟩ | a⟩
  · cases u; rw [orderThreeCanonicalLowerRightPair_inl_inl, isUnimodularPair_mkLower2_iff]; simp
  · cases u; rw [orderThreeCanonicalLowerRightPair_inl_inr, isUnimodularPair_mkLower2_iff]; simp
  · rw [orderThreeCanonicalLowerRightPair_inr_inl, isUnimodularPair_mkLower2_iff]; simp
  · rw [orderThreeCanonicalLowerRightPair_inr_inr, isUnimodularPair_mkLower2_iff]; simp
variable {F : Type*} [Field F] [Finite F]
/-- Every line of `OrderThreeAffineLine` under lower-right unimodularity contains `Nat.card F`
points. -/
theorem card_points_on_orderThreeAffineLine (p₂₁ r₂₁ : F) {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃))
    (l : OrderThreeAffineLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃) :
    Nat.card {p : OrderThreeAffinePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ // p ∈ l} = Nat.card F := by
  let ep := orderThreeAffinePointEquiv p₂₁ r₂₁ hbot
  obtain ⟨⟨m, b⟩ | c, rfl⟩ := (orderThreeAffineLineEquiv p₂₁ r₂₁ hbot).surjective l
  · symm; refine Nat.card_congr (Equiv.ofBijective (fun u : F ↦ ⟨ep (u, u * m + b),
        (orderThreeAffinePointEquiv_mem_inl p₂₁ r₂₁ hbot u (u * m + b) m b).mpr rfl⟩)
      ⟨fun _ _ h ↦ (Prod.ext_iff.mp (ep.injective (congrArg Subtype.val h))).1, fun ⟨p, hp⟩ ↦ by
        obtain ⟨⟨u, v⟩, rfl⟩ := ep.surjective p; exact ⟨u, Subtype.ext (by
          simp [ep, (orderThreeAffinePointEquiv_mem_inl p₂₁ r₂₁ hbot u v m b).mp hp])⟩⟩)
  · symm; refine Nat.card_congr (Equiv.ofBijective (fun v : F ↦ ⟨ep (c, v),
        (orderThreeAffinePointEquiv_mem_inr p₂₁ r₂₁ hbot c v c).mpr rfl⟩)
      ⟨fun _ _ h ↦ (Prod.ext_iff.mp (ep.injective (congrArg Subtype.val h))).2, fun ⟨p, hp⟩ ↦ by
        obtain ⟨⟨u, v⟩, rfl⟩ := ep.surjective p; exact ⟨v, Subtype.ext (by
          simp [ep, (orderThreeAffinePointEquiv_mem_inr p₂₁ r₂₁ hbot u v c).mp hp])⟩⟩)
/-- Every line of `OrderThreeAffineLine` under the outlier-avoiding subset hypothesis contains
`Nat.card F` points. -/
theorem card_points_on_orderThreeAffineLine_of_subset {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F}
    (hsub : orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ ⊆
      {M | IsOrderThreeOutlierAvoidingNonFree M})
    (l : OrderThreeAffineLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃) :
    Nat.card {p : OrderThreeAffinePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ // p ∈ l} = Nat.card F :=
  card_points_on_orderThreeAffineLine p₂₁ r₂₁
    (orderThreeAffinePointSet_subset_outlierAvoiding_iff.mp hsub) l
variable (F) in
/-- Bijection between canonical affine parameters and distinct outlier-avoiding
`orderThreeAffinePointSet` point sets over a finite field `F`. -/
noncomputable def orderThreeAffinePointSetEquiv :
    (((Unit ⊕ F) × ((F × F) ⊕ F)) × (F × F)) ≃
      {S : Set (OrderThreeSub F) // ∃ p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F,
        S ⊆ {M | IsOrderThreeOutlierAvoidingNonFree M} ∧
        S = orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃} :=
  Equiv.ofBijective
    (fun sp ↦ let q := orderThreeCanonicalLowerRightPair sp.1
      ⟨orderThreeCanonicalAffinePointSet sp.1 sp.2,
        sp.2.1, q.1.1 0 0, q.1.1 1 0, q.1.1 1 1, sp.2.2, q.2.1 0 0, q.2.1 1 0, q.2.1 1 1,
        orderThreeAffinePointSet_subset_outlierAvoiding_iff.mpr (by
          rw [← eq_mkLower2 q.1, ← eq_mkLower2 q.2]
          exact unimod_orderThreeCanonicalLowerRightPair sp.1), rfl⟩)
    ⟨fun _ _ h ↦ Prod.ext_iff.mpr (orderThreeCanonicalAffinePointSet_inj.mp
        (congrArg Subtype.val h)), fun ⟨_, p₂₁, _, _, _, r₂₁, _, _, _, hsub, rfl⟩ ↦
      let ⟨sp, heq, _⟩ := existsUnique_orderThreeCanonicalAffinePointSet (p₂₁ := p₂₁) (r₂₁ := r₂₁)
        (orderThreeAffinePointSet_subset_outlierAvoiding_iff.mp hsub)
      ⟨sp, Subtype.ext heq.symm⟩⟩
/-- Underlying set of `orderThreeAffinePointSetEquiv F sp`. -/
@[simp, grind =] theorem coe_orderThreeAffinePointSetEquiv_apply
    (sp : ((Unit ⊕ F) × ((F × F) ⊕ F)) × (F × F)) :
    (orderThreeAffinePointSetEquiv F sp).1 = orderThreeCanonicalAffinePointSet sp.1 sp.2 := by rfl
variable (F) in
/-- Over a finite field `F`, there are `Nat.card F ^ 3 * (Nat.card F + 1) ^ 2` distinct
outlier-avoiding `orderThreeAffinePointSet` affine point sets associated with `ℙ(T_3(F))`. -/
theorem card_orderThreeAffinePointSet_eq :
    Nat.card {S : Set (OrderThreeSub F) // ∃ p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F,
      S ⊆ {M | IsOrderThreeOutlierAvoidingNonFree M} ∧
      S = orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃} =
      Nat.card F ^ 3 * (Nat.card F + 1) ^ 2 := by
  rw [Nat.card_congr (orderThreeAffinePointSetEquiv F).symm]
  simp only [Nat.card_prod, Nat.card_sum, Nat.card_unique]; ring
/-- Configuration isomorphism between any two order-`3` affine planes under lower-right
unimodularity. -/
noncomputable def orderThreeAffinePlaneMutualIso (p₂₁ r₂₁ p'₂₁ r'₂₁ : F)
    {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ x'₂₂ x'₃₂ x'₃₃ y'₂₂ y'₃₂ y'₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃))
    (hbot' : IsUnimodularPair (mkLower2 x'₂₂ x'₃₂ x'₃₃) (mkLower2 y'₂₂ y'₃₂ y'₃₃)) :
    Configuration.Iso (OrderThreeAffinePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
      (OrderThreeAffineLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
      (OrderThreeAffinePoint p'₂₁ x'₂₂ x'₃₂ x'₃₃ r'₂₁ y'₂₂ y'₃₂ y'₃₃)
      (OrderThreeAffineLine p'₂₁ x'₂₂ x'₃₂ x'₃₃ r'₂₁ y'₂₂ y'₃₂ y'₃₃) :=
  (orderThreeAffinePlaneIso p₂₁ r₂₁ hbot).trans (orderThreeAffinePlaneIso p'₂₁ r'₂₁ hbot').symm
/-- Existence phrasing of mutual isomorphism under lower-right unimodularity. -/
theorem nonempty_iso_orderThreeAffinePlane (p₂₁ r₂₁ p'₂₁ r'₂₁ : F)
    {x₂₂ x₃₂ x₃₃ y₂₂ y₃₂ y₃₃ x'₂₂ x'₃₂ x'₃₃ y'₂₂ y'₃₂ y'₃₃ : F}
    (hbot : IsUnimodularPair (mkLower2 x₂₂ x₃₂ x₃₃) (mkLower2 y₂₂ y₃₂ y₃₃))
    (hbot' : IsUnimodularPair (mkLower2 x'₂₂ x'₃₂ x'₃₃) (mkLower2 y'₂₂ y'₃₂ y'₃₃)) :
    Nonempty (Configuration.Iso (OrderThreeAffinePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
      (OrderThreeAffineLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
      (OrderThreeAffinePoint p'₂₁ x'₂₂ x'₃₂ x'₃₃ r'₂₁ y'₂₂ y'₃₂ y'₃₃)
      (OrderThreeAffineLine p'₂₁ x'₂₂ x'₃₂ x'₃₃ r'₂₁ y'₂₂ y'₃₂ y'₃₃)) :=
  ⟨orderThreeAffinePlaneMutualIso p₂₁ r₂₁ p'₂₁ r'₂₁ hbot hbot'⟩
/-- Configuration isomorphism between any two order-`3` affine planes under subset hypotheses. -/
noncomputable def orderThreeAffinePlaneMutualIsoOfSubset
    {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ p'₂₁ x'₂₂ x'₃₂ x'₃₃ r'₂₁ y'₂₂ y'₃₂ y'₃₃ : F}
    (hsub : orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ ⊆
      {M | IsOrderThreeOutlierAvoidingNonFree M})
    (hsub' : orderThreeAffinePointSet p'₂₁ x'₂₂ x'₃₂ x'₃₃ r'₂₁ y'₂₂ y'₃₂ y'₃₃ ⊆
      {M | IsOrderThreeOutlierAvoidingNonFree M}) :
    Configuration.Iso (OrderThreeAffinePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
      (OrderThreeAffineLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
      (OrderThreeAffinePoint p'₂₁ x'₂₂ x'₃₂ x'₃₃ r'₂₁ y'₂₂ y'₃₂ y'₃₃)
      (OrderThreeAffineLine p'₂₁ x'₂₂ x'₃₂ x'₃₃ r'₂₁ y'₂₂ y'₃₂ y'₃₃) :=
  orderThreeAffinePlaneMutualIso p₂₁ r₂₁ p'₂₁ r'₂₁
    (orderThreeAffinePointSet_subset_outlierAvoiding_iff.mp hsub)
    (orderThreeAffinePointSet_subset_outlierAvoiding_iff.mp hsub')
/-- Existence phrasing of mutual isomorphism under the outlier-avoiding subset hypotheses. -/
theorem nonempty_iso_orderThreeAffinePlane_of_subset
    {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ p'₂₁ x'₂₂ x'₃₂ x'₃₃ r'₂₁ y'₂₂ y'₃₂ y'₃₃ : F}
    (hsub : orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ ⊆
      {M | IsOrderThreeOutlierAvoidingNonFree M})
    (hsub' : orderThreeAffinePointSet p'₂₁ x'₂₂ x'₃₂ x'₃₃ r'₂₁ y'₂₂ y'₃₂ y'₃₃ ⊆
      {M | IsOrderThreeOutlierAvoidingNonFree M}) :
    Nonempty (Configuration.Iso (OrderThreeAffinePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
      (OrderThreeAffineLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
      (OrderThreeAffinePoint p'₂₁ x'₂₂ x'₃₂ x'₃₃ r'₂₁ y'₂₂ y'₃₂ y'₃₃)
      (OrderThreeAffineLine p'₂₁ x'₂₂ x'₃₂ x'₃₃ r'₂₁ y'₂₂ y'₃₂ y'₃₃)) :=
  ⟨orderThreeAffinePlaneMutualIsoOfSubset hsub hsub'⟩
end TheoremSevenCompletion
/-! ### 2. Same-subset, same-plane, and parallel-line criteria for projective-line points -/
section CorollaryFive
/-- Relation that `L₁, L₂` represent lines of order-`3` affine planes in the same subset `s`. -/
def OrderThreeSameSubsetAffineLine {R : Type*} [Ring R] (L₁ L₂ : OrderThreeSub R) : Prop :=
  ∃ s : (Unit ⊕ R) × ((R × R) ⊕ R), (∃ p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : R,
      orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ ⊆ orderThreeAffineSubset s ∧
      L₁ ∈ orderThreeAffineLineSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃) ∧
    ∃ p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : R,
      orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ ⊆ orderThreeAffineSubset s ∧
      L₂ ∈ orderThreeAffineLineSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃
/-- Definitional unfolding of `OrderThreeSameSubsetAffineLine`. -/
theorem orderThreeSameSubsetAffineLine_def {R : Type*} [Ring R] (L₁ L₂ : OrderThreeSub R) :
    OrderThreeSameSubsetAffineLine L₁ L₂ = (∃ s : (Unit ⊕ R) × ((R × R) ⊕ R),
      (∃ p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : R,
        orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ ⊆ orderThreeAffineSubset s ∧
        L₁ ∈ orderThreeAffineLineSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃) ∧
      ∃ p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : R,
        orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ ⊆ orderThreeAffineSubset s ∧
        L₂ ∈ orderThreeAffineLineSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃) := by rfl
/-- Equivalence unfolding of `OrderThreeSameSubsetAffineLine`. -/
@[simp, grind =] theorem orderThreeSameSubsetAffineLine_iff {R : Type*} [Ring R]
    {L₁ L₂ : OrderThreeSub R} : OrderThreeSameSubsetAffineLine L₁ L₂ ↔
      ∃ s : (Unit ⊕ R) × ((R × R) ⊕ R), (∃ p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : R,
          orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ ⊆ orderThreeAffineSubset s ∧
          L₁ ∈ orderThreeAffineLineSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃) ∧
        ∃ p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : R,
          orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ ⊆ orderThreeAffineSubset s ∧
          L₂ ∈ orderThreeAffineLineSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ := by rfl
/-- Relation that `L₁, L₂` represent lines of the same outlier-avoiding order-`3` affine plane. -/
def OrderThreeSameAffinePlaneLine {F : Type*} [Field F] (L₁ L₂ : OrderThreeSub F) : Prop :=
  ∃ p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F,
    orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ ⊆
      {M | IsOrderThreeOutlierAvoidingNonFree M} ∧
    L₁ ∈ orderThreeAffineLineSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ ∧
    L₂ ∈ orderThreeAffineLineSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃
/-- Definitional unfolding of `OrderThreeSameAffinePlaneLine`. -/
theorem orderThreeSameAffinePlaneLine_def {F : Type*} [Field F] (L₁ L₂ : OrderThreeSub F) :
    OrderThreeSameAffinePlaneLine L₁ L₂ = (∃ p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F,
      orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ ⊆
        {M | IsOrderThreeOutlierAvoidingNonFree M} ∧
      L₁ ∈ orderThreeAffineLineSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ ∧
      L₂ ∈ orderThreeAffineLineSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃) := by rfl
/-- Equivalence unfolding of `OrderThreeSameAffinePlaneLine`. -/
@[simp, grind =] theorem orderThreeSameAffinePlaneLine_iff {F : Type*} [Field F]
    {L₁ L₂ : OrderThreeSub F} : OrderThreeSameAffinePlaneLine L₁ L₂ ↔
      ∃ p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F,
        orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ ⊆
          {M | IsOrderThreeOutlierAvoidingNonFree M} ∧
        L₁ ∈ orderThreeAffineLineSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ ∧
        L₂ ∈ orderThreeAffineLineSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ := by rfl
/-- Relation that `L₁, L₂` represent parallel lines of an order-`3` affine plane. -/
def OrderThreeParallelAffineLine {F : Type*} [Field F] (L₁ L₂ : OrderThreeSub F) : Prop :=
  ∃ p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F,
    orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ ⊆
      {M | IsOrderThreeOutlierAvoidingNonFree M} ∧
    ∃ (hL₁ : L₁ ∈ orderThreeAffineLineSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
      (hL₂ : L₂ ∈ orderThreeAffineLineSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃),
      Configuration.Parallel (L := OrderThreeAffineLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
        (OrderThreeAffinePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃) ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩
/-- Definitional unfolding of `OrderThreeParallelAffineLine`. -/
theorem orderThreeParallelAffineLine_def {F : Type*} [Field F] (L₁ L₂ : OrderThreeSub F) :
    OrderThreeParallelAffineLine L₁ L₂ = (∃ p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F,
      orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ ⊆
        {M | IsOrderThreeOutlierAvoidingNonFree M} ∧
      ∃ (hL₁ : L₁ ∈ orderThreeAffineLineSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
        (hL₂ : L₂ ∈ orderThreeAffineLineSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃),
        Configuration.Parallel (L := OrderThreeAffineLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
          (OrderThreeAffinePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃) ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩) := by rfl
/-- Equivalence unfolding of `OrderThreeParallelAffineLine`. -/
@[simp, grind =] theorem orderThreeParallelAffineLine_iff {F : Type*} [Field F]
    {L₁ L₂ : OrderThreeSub F} : OrderThreeParallelAffineLine L₁ L₂ ↔
      ∃ p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F,
        orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ ⊆
          {M | IsOrderThreeOutlierAvoidingNonFree M} ∧
        ∃ (hL₁ : L₁ ∈ orderThreeAffineLineSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
          (hL₂ : L₂ ∈ orderThreeAffineLineSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃),
          Configuration.Parallel (L := OrderThreeAffineLine p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
            (OrderThreeAffinePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃) ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩ := by rfl
section FieldGeneral
variable {F : Type*} [Field F]
private lemma isUnimodularPair_of_canonical {X Y : OrderThreeRing F}
    (hXY : IsOrderThreeCanonicalUnimodularPair X Y) : IsUnimodularPair X Y := by
  rcases isOrderThreeCanonicalUnimodularPair_iff.mp hXY with
      ⟨_, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl⟩ |
      ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, rfl, rfl⟩ |
      ⟨_, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl⟩ <;>
    (rw [isUnimodularPair_iff]; intro i; fin_cases i <;> simp [← mkLower3_one])
private lemma isUnimodularPair_lowerRight2_of_unimodular {X Y : OrderThreeRing F}
    (hXY : IsUnimodularPair X Y) :
    IsUnimodularPair (mkLower2 (X.1 1 1) (X.1 2 1) (X.1 2 2))
      (mkLower2 (Y.1 1 1) (Y.1 2 1) (Y.1 2 2)) :=
  isUnimodularPair_mkLower2_iff.mpr
    ⟨by simpa using (isUnimodularPair_iff.mp hXY) 1, by simpa using (isUnimodularPair_iff.mp hXY) 2⟩
private lemma mul_col0_matrix (u₁₁ u₂₁ u₃₁ : F) (X : OrderThreeRing F) :
    mkLower3 u₁₁ u₂₁ 1 u₃₁ 0 1 * X = mkLower3 (u₁₁ * X.1 0 0) (u₂₁ * X.1 0 0 + X.1 1 0)
      (X.1 1 1) (u₃₁ * X.1 0 0 + X.1 2 0) (X.1 2 1) (X.1 2 2) := by
  conv_lhs => rw [eq_mkLower3 X]
  rw [mkLower3_mul, mkLower3_inj]; exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
private lemma lowerRight2_eq_one_of_unimodular {A X Y : OrderThreeRing F}
    (hXY : IsUnimodularPair X Y)
    (hAX : lowerRight2RingHom F (A * X) = lowerRight2RingHom F X)
    (hAY : lowerRight2RingHom F (A * Y) = lowerRight2RingHom F Y) :
    A.1 1 1 = 1 ∧ A.1 2 1 = 0 ∧ A.1 2 2 = 1 := by
  have hA2 : lowerRight2RingHom F A = 1 := sub_eq_zero.mp
    ((isUnimodularPair_lowerRight2_of_unimodular hXY).eq_zero_of_mul_eq_zero
      (by rw [sub_mul, one_mul, ← lowerRight2RingHom_def F X, ← map_mul, hAX, sub_self])
      (by rw [sub_mul, one_mul, ← lowerRight2RingHom_def F Y, ← map_mul, hAY, sub_self]))
  exact ⟨by simpa [← mkLower2_one] using congrFun (congrFun (congrArg Subtype.val hA2) 0) 0,
    by simpa [← mkLower2_one] using congrFun (congrFun (congrArg Subtype.val hA2) 1) 0,
    by simpa [← mkLower2_one] using congrFun (congrFun (congrArg Subtype.val hA2) 1) 1⟩
private lemma isUnit_of_mul_unimodular {A X₂ Y₂ : TernionRing F} {b₀ b₁ b₂ c₀ c₁ c₂ : F}
    (hb : IsUnimodularPair (mkLower2 b₀ b₁ b₂) (mkLower2 c₀ c₁ c₂))
    (hX : A * X₂ = mkLower2 b₀ b₁ b₂) (hY : A * Y₂ = mkLower2 c₀ c₁ c₂) : IsUnit A := by
  obtain ⟨hx0, hx1⟩ := isUnimodularPair_mkLower2_iff.mp hb
  rw [eq_mkLower2 A, eq_mkLower2 X₂, mkLower2_mul, mkLower2_inj] at hX
  rw [eq_mkLower2 A, eq_mkLower2 Y₂, mkLower2_mul, mkLower2_inj] at hY
  rw [eq_mkLower2 A, isUnit_mkLower2_iff]
  exact ⟨Ne.isUnit fun z ↦ hx0.elim (· (by rw [← hX.1, z, zero_mul]))
      (· (by rw [← hY.1, z, zero_mul])),
    Ne.isUnit fun z ↦ hx1.elim (· (by rw [← hX.2.2, z, zero_mul]))
      (· (by rw [← hY.2.2, z, zero_mul]))⟩
private lemma eq_affinePointSet_of_mem_lineSet {p'₂₁ x'₂₂ x'₃₂ x'₃₃ r'₂₁ y'₂₂ y'₃₂ y'₃₃ : F}
    {X Y : OrderThreeRing F}
    (hbot' : IsUnimodularPair (mkLower2 x'₂₂ x'₃₂ x'₃₃) (mkLower2 y'₂₂ y'₃₂ y'₃₃))
    (hL : cyclicSubmodule X Y ∈ orderThreeAffineLineSet p'₂₁ x'₂₂ x'₃₂ x'₃₃ r'₂₁ y'₂₂ y'₃₂ y'₃₃) :
    ∃ p₂₁ r₂₁ : F, orderThreeAffinePointSet p'₂₁ x'₂₂ x'₃₂ x'₃₃ r'₂₁ y'₂₂ y'₃₂ y'₃₃ =
      orderThreeAffinePointSet p₂₁ (X.1 1 1) (X.1 2 1) (X.1 2 2)
        r₂₁ (Y.1 1 1) (Y.1 2 1) (Y.1 2 2) := by
  obtain ⟨_, _, ⟨_, _, rfl⟩, hle⟩ := hL; obtain ⟨A, hAX, hAY⟩ := cyclicSubmodule_le_iff.mp hle
  have hA2_X : lowerRight2RingHom F A * lowerRight2RingHom F X = mkLower2 x'₂₂ x'₃₂ x'₃₃ := by
    simpa [map_mul] using congrArg (lowerRight2RingHom F) hAX
  have hA2_Y : lowerRight2RingHom F A * lowerRight2RingHom F Y = mkLower2 y'₂₂ y'₃₂ y'₃₃ := by
    simpa [map_mul] using congrArg (lowerRight2RingHom F) hAY
  have huA := isUnit_of_mul_unimodular hbot' hA2_X hA2_Y; let v : (TernionRing F)ˣ := huA.unit
  have hvX : v⁻¹.1 * mkLower2 x'₂₂ x'₃₂ x'₃₃ = lowerRight2RingHom F X := by
    rw [← hA2_X, ← huA.unit_spec, ← mul_assoc, v.inv_mul, one_mul]
  have hvY : v⁻¹.1 * mkLower2 y'₂₂ y'₃₂ y'₃₃ = lowerRight2RingHom F Y := by
    rw [← hA2_Y, ← huA.unit_spec, ← mul_assoc, v.inv_mul, one_mul]
  exact ⟨v⁻¹.1.1 0 0 * p'₂₁, v⁻¹.1.1 0 0 * r'₂₁, by
    simpa only [hvX, hvY, lowerRight2RingHom_apply_00, lowerRight2RingHom_apply_10,
      lowerRight2RingHom_apply_11] using
      (orderThreeAffinePointSet_unit_mul v⁻¹ p'₂₁ x'₂₂ x'₃₂ x'₃₃ r'₂₁ y'₂₂ y'₃₂ y'₃₃).symm⟩
private lemma isCanonicalAffine_of_canonicalUnimodular {X Y : OrderThreeRing F}
    (hXY : IsOrderThreeCanonicalUnimodularPair X Y) (p₂₁ p₃₁ r₂₁ r₃₁ : F) :
    IsOrderThreeCanonicalAffinePair (mkLower3 0 p₂₁ (X.1 1 1) p₃₁ (X.1 2 1) (X.1 2 2))
      (mkLower3 0 r₂₁ (Y.1 1 1) r₃₁ (Y.1 2 1) (Y.1 2 2)) := by
  rw [isOrderThreeCanonicalAffinePair_iff]
  rcases isOrderThreeCanonicalUnimodularPair_iff.mp hXY with
      ⟨_, _, _, a, b, rfl, rfl⟩ | ⟨_, _, a, b, rfl, rfl⟩ | ⟨_, _, _, a, rfl, rfl⟩ |
      ⟨_, _, a, rfl, rfl⟩ | ⟨k, _, _, _, a, b, rfl, rfl⟩ | ⟨k, a, b, _, _, rfl, rfl⟩ |
      ⟨k, _, _, _, a, rfl, rfl⟩ | ⟨k, a, _, _, rfl, rfl⟩ <;>
    first
      | exact Or.inl ⟨p₂₁, p₃₁, r₂₁, r₃₁, a, b, by simp [← mkLower3_one], rfl⟩
      | exact Or.inr (Or.inl ⟨p₂₁, p₃₁, r₂₁, r₃₁, a, rfl, rfl⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨k, p₂₁, p₃₁, a, b, r₂₁, r₃₁, rfl, by simp [← mkLower3_one]⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨k, p₂₁, p₃₁, a, r₂₁, r₃₁, rfl, rfl⟩))
private lemma cyclicSubmodule_eq_replace31_of_unit_prop {X Y W Z : OrderThreeRing F}
    {p₂₁ r₂₁ a b : F} {u : Fˣ}
    (hWbot : lowerRight2RingHom F W = lowerRight2RingHom F X)
    (hZbot : lowerRight2RingHom F Z = lowerRight2RingHom F Y)
    (huW : W.1 0 0 = u * X.1 0 0) (huZ : Z.1 0 0 = u * Y.1 0 0)
    (haX : p₂₁ = a * X.1 0 0 + X.1 1 0) (haY : r₂₁ = a * Y.1 0 0 + Y.1 1 0)
    (hbW : p₂₁ = b * W.1 0 0 + W.1 1 0) (hbZ : r₂₁ = b * Z.1 0 0 + Z.1 1 0) :
    cyclicSubmodule W Z =
      cyclicSubmodule (mkLower3 (X.1 0 0) (X.1 1 0) (X.1 1 1) (W.1 2 0) (X.1 2 1) (X.1 2 2))
        (mkLower3 (Y.1 0 0) (Y.1 1 0) (Y.1 1 1) (Z.1 2 0) (Y.1 2 1) (Y.1 2 2)) := by
  have hU : IsUnit (mkLower3 (u : F) (a - b * u) 1 0 0 1) :=
    isUnit_mkLower3_iff.mpr ⟨u.isUnit, isUnit_one, isUnit_one⟩
  rw [lowerRight2RingHom_def, lowerRight2RingHom_def, mkLower2_inj] at hWbot hZbot
  rw [← cyclicSubmodule_unit_mul hU.unit (mkLower3 (X.1 0 0) (X.1 1 0) (X.1 1 1) (W.1 2 0)
      (X.1 2 1) (X.1 2 2)) (mkLower3 (Y.1 0 0) (Y.1 1 0) (Y.1 1 1) (Z.1 2 0) (Y.1 2 1) (Y.1 2 2))]
  congr 1
  · conv_lhs => rw [eq_mkLower3 W, hWbot.1, hWbot.2.1, hWbot.2.2]
    rw [hU.unit_spec, mkLower3_mul, mkLower3_inj]
    exact ⟨huW, by linear_combination haX - hbW - b * huW, by ring, by ring, by ring, by ring⟩
  · conv_lhs => rw [eq_mkLower3 Z, hZbot.1, hZbot.2.1, hZbot.2.2]
    rw [hU.unit_spec, mkLower3_mul, mkLower3_inj]
    exact ⟨huZ, by linear_combination haY - hbZ - b * huZ, by ring, by ring, by ring, by ring⟩
/-- General unnormalized distinctness criterion when replacing `(x₃₁, y₃₁)` by `(w₃₁, z₃₁)` in a
unimodular pair `(X, Y)`. -/
theorem ne_cyclicSubmodule_replace31_iff {X Y : OrderThreeRing F}
    (hXY : IsUnimodularPair X Y) (w₃₁ z₃₁ : F) :
    cyclicSubmodule X Y ≠
      cyclicSubmodule (mkLower3 (X.1 0 0) (X.1 1 0) (X.1 1 1) w₃₁ (X.1 2 1) (X.1 2 2))
        (mkLower3 (Y.1 0 0) (Y.1 1 0) (Y.1 1 1) z₃₁ (Y.1 2 1) (Y.1 2 2)) ↔
      (w₃₁ - X.1 2 0) * Y.1 0 0 ≠ (z₃₁ - Y.1 2 0) * X.1 0 0 := by
  rw [ne_eq, ne_eq, not_iff_not, eq_comm, cyclicSubmodule_eq_iff_of_isUnimodularPair hXY]
  constructor
  · rintro ⟨U, hUX, hUY⟩
    obtain ⟨-, hU21, hU22⟩ := lowerRight2_eq_one_of_unimodular hXY
      (by rw [← hUX]; rfl) (by rw [← hUY]; rfl)
    have hw := congrFun (congrFun (congrArg Subtype.val hUX) 2) 0
    have hz := congrFun (congrFun (congrArg Subtype.val hUY) 2) 0
    (conv_rhs at hw => rw [eq_mkLower3 U.1, eq_mkLower3 X, hU21, hU22])
    (conv_rhs at hz => rw [eq_mkLower3 U.1, eq_mkLower3 Y, hU21, hU22])
    simp only [mkLower3_apply_20, mkLower3_mul] at hw hz; rw [hw, hz]; ring
  · intro heq
    obtain ⟨c, hcX, hcY⟩ : ∃ c : F, c * X.1 0 0 = w₃₁ - X.1 2 0 ∧ c * Y.1 0 0 = z₃₁ - Y.1 2 0 := by
      rcases (isUnimodularPair_iff.mp hXY) 0 with hx | hy
      · have hx0 : X.1 0 0 ≠ 0 := by simpa using hx
        exact ⟨(w₃₁ - X.1 2 0) * (X.1 0 0)⁻¹, inv_mul_cancel_right₀ hx0 _, by
          rw [mul_right_comm, heq, mul_inv_cancel_right₀ hx0]⟩
      · have hy0 : Y.1 0 0 ≠ 0 := by simpa using hy
        exact ⟨(z₃₁ - Y.1 2 0) * (Y.1 0 0)⁻¹, by
          rw [mul_right_comm, ← heq, mul_inv_cancel_right₀ hy0], inv_mul_cancel_right₀ hy0 _⟩
    have hU : IsUnit (mkLower3 (1 : F) 0 1 c 0 1) :=
      isUnit_mkLower3_iff.mpr ⟨isUnit_one, isUnit_one, isUnit_one⟩
    exact ⟨hU.unit, by rw [hU.unit_spec, mul_col0_matrix, mkLower3_inj]; exact
        ⟨by ring, by ring, rfl, by linear_combination -hcX, rfl, rfl⟩,
      by rw [hU.unit_spec, mul_col0_matrix, mkLower3_inj]; exact
        ⟨by ring, by ring, rfl, by linear_combination -hcY, rfl, rfl⟩⟩
private lemma point_le_of_lowerRight2_eq_iff {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ p₃₁ r₃₁ a : F}
    {X Y : OrderThreeRing F} (hXY : IsUnimodularPair X Y)
    (hXbot : lowerRight2RingHom F X = mkLower2 x₂₂ x₃₂ x₃₃)
    (hYbot : lowerRight2RingHom F Y = mkLower2 y₂₂ y₃₂ y₃₃)
    (haX : p₂₁ = a * X.1 0 0 + X.1 1 0) (haY : r₂₁ = a * Y.1 0 0 + Y.1 1 0) :
    cyclicSubmodule (mkLower3 0 p₂₁ x₂₂ p₃₁ x₃₂ x₃₃) (mkLower3 0 r₂₁ y₂₂ r₃₁ y₃₂ y₃₃) ≤
      cyclicSubmodule X Y ↔
      ∃ c : F, p₃₁ = c * X.1 0 0 + X.1 2 0 ∧ r₃₁ = c * Y.1 0 0 + Y.1 2 0 := by
  rw [cyclicSubmodule_le_iff]; constructor
  · rintro ⟨A, hAX, hAY⟩
    obtain ⟨-, hA21, hA22⟩ := lowerRight2_eq_one_of_unimodular hXY
      (by rw [hAX, lowerRight2RingHom_mkLower3, hXbot])
      (by rw [hAY, lowerRight2RingHom_mkLower3, hYbot])
    have hp := congrFun (congrFun (congrArg Subtype.val hAX) 2) 0
    have hr := congrFun (congrFun (congrArg Subtype.val hAY) 2) 0
    (conv_lhs at hp => rw [eq_mkLower3 A, eq_mkLower3 X, hA21, hA22])
    (conv_lhs at hr => rw [eq_mkLower3 A, eq_mkLower3 Y, hA21, hA22])
    exact ⟨A.1 2 0, by simpa using hp.symm, by simpa using hr.symm⟩
  · rintro ⟨c, hp, hr⟩; rw [lowerRight2RingHom_def, mkLower2_inj] at hXbot hYbot
    exact ⟨mkLower3 0 a 1 c 0 1, by
      rw [mul_col0_matrix, mkLower3_inj]; exact ⟨by ring, haX.symm, hXbot.1, hp.symm, hXbot.2⟩, by
      rw [mul_col0_matrix, mkLower3_inj]; exact ⟨by ring, haY.symm, hYbot.1, hr.symm, hYbot.2⟩⟩
end FieldGeneral
section FiniteFieldResults
variable {F : Type*} [Field F] [Finite F]
/-- Over a finite field `F`, `cyclicSubmodule X Y` lies in the line set of some canonical affine
plane in subset `s` iff `mkPoint hXY` belongs to the corresponding projective-line subset. -/
theorem exists_mem_orderThreeCanonicalAffineLineSet_iff {X Y : OrderThreeRing F}
    (hXY : IsUnimodularPair X Y) (s : (Unit ⊕ F) × ((F × F) ⊕ F)) :
    (∃ pr : F × F, cyclicSubmodule X Y ∈ orderThreeAffineLineSet pr.1
      ((orderThreeCanonicalLowerRightPair s).1.1 0 0)
      ((orderThreeCanonicalLowerRightPair s).1.1 1 0)
      ((orderThreeCanonicalLowerRightPair s).1.1 1 1) pr.2
      ((orderThreeCanonicalLowerRightPair s).2.1 0 0)
      ((orderThreeCanonicalLowerRightPair s).2.1 1 0)
      ((orderThreeCanonicalLowerRightPair s).2.1 1 1)) ↔
      LowerTriangularProjectiveLine.mkPoint hXY ∈
        orderThreeProjLineSubsetFamily (orderThreeSubsetIndexEquiv F s) := by
  refine ⟨fun ⟨pr, _, M, hM, hle⟩ ↦ (exists_mem_orderThreeProjLineSubsetFamily_and_exclusive
      (orderThreeCanonicalAffinePointSet_subset_affineSubset s pr hM)).2
      (LowerTriangularProjectiveLine.mkPoint hXY) hle, fun hmem ↦ ?_⟩
  let q := orderThreeCanonicalLowerRightPair s
  have mem_of_eq {X₀ Y₀ : OrderThreeRing F} (h₀ : IsUnimodularPair X₀ Y₀)
      (heq : cyclicSubmodule X Y = cyclicSubmodule X₀ Y₀)
      (hb : (mkLower2 (X₀.1 1 1) (X₀.1 2 1) (X₀.1 2 2),
        mkLower2 (Y₀.1 1 1) (Y₀.1 2 1) (Y₀.1 2 2)) = q) :
      ∃ pr : F × F, cyclicSubmodule X Y ∈ orderThreeAffineLineSet pr.1
        (q.1.1 0 0) (q.1.1 1 0) (q.1.1 1 1) pr.2 (q.2.1 0 0) (q.2.1 1 0) (q.2.1 1 1) := by
    rcases Prod.ext_iff.mp hb with ⟨hbX, hbY⟩; dsimp only at hbX hbY
    exact ⟨(X₀.1 1 0, Y₀.1 1 0), by
      rw [← hbX, ← hbY, heq]; exact (OrderThreeAffineLine.ofUnimodular h₀).2⟩
  rcases s with ⟨u | k, ⟨a, b⟩ | a⟩
  · cases u; rcases mem_orderThreeProjLineFirstSubset1_iff.mp hmem with ⟨_, _, _, h⟩ | ⟨_, _, h⟩
    · exact mem_of_eq (by rw [isUnimodularPair_iff]; intro i; fin_cases i <;>
          simp [← mkLower3_one]) h (by simp [q, ← mkLower3_one])
    · exact mem_of_eq (by rw [isUnimodularPair_iff]; intro i; fin_cases i <;> simp) h (by simp [q])
  · cases u; rcases mem_orderThreeProjLineFirstSubset2_iff.mp hmem with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;>
      exact mem_of_eq (by rw [isUnimodularPair_iff]; intro i; fin_cases i <;> simp) h (by simp [q])
  · rcases mem_orderThreeProjLineParamSubset1_iff.mp hmem with ⟨_, _, _, h⟩ | ⟨_, _, h⟩
    · exact mem_of_eq (by rw [isUnimodularPair_iff]; intro i; fin_cases i <;>
          simp [← mkLower3_one]) h (by simp [q, ← mkLower3_one])
    · exact mem_of_eq (by rw [isUnimodularPair_iff]; intro i; fin_cases i <;> simp) h (by simp [q])
  · rcases mem_orderThreeProjLineParamSubset2_iff.mp hmem with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;>
      exact mem_of_eq (by rw [isUnimodularPair_iff]; intro i; fin_cases i <;> simp) h (by simp [q])
private lemma exists_affinePlane_in_subset_iff {X Y : OrderThreeRing F}
    (hXY : IsUnimodularPair X Y) (s : (Unit ⊕ F) × ((F × F) ⊕ F)) :
    (∃ p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F,
      orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ ⊆ orderThreeAffineSubset s ∧
      cyclicSubmodule X Y ∈ orderThreeAffineLineSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃) ↔
      LowerTriangularProjectiveLine.mkPoint hXY ∈
        orderThreeProjLineSubsetFamily (orderThreeSubsetIndexEquiv F s) :=
  ⟨fun ⟨_, _, _, _, _, _, _, _, hsub, _, _, hM, hle⟩ ↦
      (exists_mem_orderThreeProjLineSubsetFamily_and_exclusive (hsub hM)).2
        (LowerTriangularProjectiveLine.mkPoint hXY) hle,
   fun h ↦ let ⟨pr, hm⟩ := (exists_mem_orderThreeCanonicalAffineLineSet_iff hXY s).mpr h
      ⟨pr.1, _, _, _, pr.2, _, _, _, orderThreeCanonicalAffinePointSet_subset_affineSubset s pr,
        hm⟩⟩
/-- `OrderThreeSameSubsetAffineLine` on unimodular cyclic submodules agrees with
`OrderThreeSamePointSubset`. -/
theorem sameSubset_orderThreeAffineLine_iff_samePointSubset {X Y W Z : OrderThreeRing F}
    (hXY : IsUnimodularPair X Y) (hWZ : IsUnimodularPair W Z) :
    OrderThreeSameSubsetAffineLine (cyclicSubmodule X Y) (cyclicSubmodule W Z) ↔
      OrderThreeSamePointSubset (LowerTriangularProjectiveLine.mkPoint hXY)
        (LowerTriangularProjectiveLine.mkPoint hWZ) := by
  simp only [orderThreeSameSubsetAffineLine_iff, exists_affinePlane_in_subset_iff hXY,
    exists_affinePlane_in_subset_iff hWZ, orderThreeSamePointSubset_iff]; constructor
  · rintro ⟨⟨u | k, ⟨a, b⟩ | a⟩, h1, h2⟩
    · cases u; exact Or.inl ⟨a, b, h1, h2⟩
    · cases u; exact Or.inr (Or.inl ⟨a, h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨k, a, b, h1, h2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨k, a, h1, h2⟩))
  · rintro (⟨a, b, h1, h2⟩ | ⟨a, h1, h2⟩ | ⟨k, a, b, h1, h2⟩ | ⟨k, a, h1, h2⟩)
    exacts [⟨(Sum.inl (), Sum.inl (a, b)), h1, h2⟩, ⟨(Sum.inl (), Sum.inr a), h1, h2⟩,
      ⟨(Sum.inr k, Sum.inl (a, b)), h1, h2⟩, ⟨(Sum.inr k, Sum.inr a), h1, h2⟩]
/-- Two unimodular pairs represent lines of affine planes of the same subset iff their lower-right
`2 × 2` blocks differ by `(TernionRing F)ˣ`. -/
theorem sameSubset_orderThreeAffineLine_iff_exists_unit {X Y W Z : OrderThreeRing F}
    (hXY : IsUnimodularPair X Y) (hWZ : IsUnimodularPair W Z) :
    OrderThreeSameSubsetAffineLine (cyclicSubmodule X Y) (cyclicSubmodule W Z) ↔
      ∃ u : (TernionRing F)ˣ, lowerRight2RingHom F W = u.1 * lowerRight2RingHom F X ∧
        lowerRight2RingHom F Z = u.1 * lowerRight2RingHom F Y :=
  (sameSubset_orderThreeAffineLine_iff_samePointSubset hXY hWZ).trans
    (orderThreeSamePointSubset_mkPoint_iff_exists_unit hXY hWZ)
/-- Under `IsOrderThreeCanonicalUnimodularPair`, `(X, Y)` and `(W, Z)` represent lines of affine
planes of the same subset iff their lower-right `2 × 2` entries coincide. -/
theorem sameSubset_orderThreeAffineLine_iff_of_canonical {X Y W Z : OrderThreeRing F}
    (hXY : IsOrderThreeCanonicalUnimodularPair X Y)
    (hWZ : IsOrderThreeCanonicalUnimodularPair W Z) :
    OrderThreeSameSubsetAffineLine (cyclicSubmodule X Y) (cyclicSubmodule W Z) ↔
      W.1 1 1 = X.1 1 1 ∧ W.1 2 1 = X.1 2 1 ∧ W.1 2 2 = X.1 2 2 ∧
        Z.1 1 1 = Y.1 1 1 ∧ Z.1 2 1 = Y.1 2 1 ∧ Z.1 2 2 = Y.1 2 2 := by
  rw [sameSubset_orderThreeAffineLine_iff_samePointSubset
    (isUnimodularPair_of_canonical hXY) (isUnimodularPair_of_canonical hWZ),
    orderThreeSamePointSubset_mkPoint_iff_of_canonical
      (isUnimodularPair_of_canonical hXY) (isUnimodularPair_of_canonical hWZ) hXY hWZ]; tauto
/-- Unnormalized same-plane criterion for unimodular pairs sharing lower-right `2 × 2` blocks. -/
theorem sameAffinePlane_orderThreeAffineLine_iff {X Y W Z : OrderThreeRing F}
    (hXY : IsUnimodularPair X Y) (hWZ : IsUnimodularPair W Z)
    (hWbot : lowerRight2RingHom F W = lowerRight2RingHom F X)
    (hZbot : lowerRight2RingHom F Z = lowerRight2RingHom F Y) :
    OrderThreeSameAffinePlaneLine (cyclicSubmodule X Y) (cyclicSubmodule W Z) ↔
      ∃ p₂₁ r₂₁ a b : F, p₂₁ = a * X.1 0 0 + X.1 1 0 ∧ r₂₁ = a * Y.1 0 0 + Y.1 1 0 ∧
        p₂₁ = b * W.1 0 0 + W.1 1 0 ∧ r₂₁ = b * Z.1 0 0 + Z.1 1 0 := by
  rw [orderThreeSameAffinePlaneLine_iff]; constructor
  · rintro ⟨_, _, _, _, _, _, _, _, hsub, hL₁, hL₂⟩
    obtain ⟨p₂₁, r₂₁, heq_pt⟩ := eq_affinePointSet_of_mem_lineSet
      (orderThreeAffinePointSet_subset_outlierAvoiding_iff.mp hsub) hL₁
    rw [orderThreeAffineLineSet_def, heq_pt, ← orderThreeAffineLineSet_def] at hL₁ hL₂
    obtain ⟨a, haX, haY⟩ := (mem_orderThreeAffineLineSet_of_lowerRight2_eq_iff hXY rfl rfl).mp hL₁
    obtain ⟨b, hbW, hbZ⟩ :=
      (mem_orderThreeAffineLineSet_of_lowerRight2_eq_iff hWZ hWbot hZbot).mp hL₂
    exact ⟨p₂₁, r₂₁, a, b, haX, haY, hbW, hbZ⟩
  · rintro ⟨p₂₁, r₂₁, a, b, haX, haY, hbW, hbZ⟩
    exact ⟨p₂₁, X.1 1 1, X.1 2 1, X.1 2 2, r₂₁, Y.1 1 1, Y.1 2 1, Y.1 2 2,
      orderThreeAffinePointSet_subset_outlierAvoiding_iff.mpr
        (isUnimodularPair_lowerRight2_of_unimodular hXY),
      (mem_orderThreeAffineLineSet_of_lowerRight2_eq_iff hXY rfl rfl).mpr ⟨a, haX, haY⟩,
      (mem_orderThreeAffineLineSet_of_lowerRight2_eq_iff hWZ hWbot hZbot).mpr ⟨b, hbW, hbZ⟩⟩
/-- Canonical same-plane criterion via two outlier-avoiding non-free cyclic submodules and the four
conditional column-`1` incidence equations. -/
theorem sameAffinePlane_orderThreeAffineLine_iff_of_canonical {X Y W Z : OrderThreeRing F}
    (hXY : IsOrderThreeCanonicalUnimodularPair X Y)
    (hWZ : IsOrderThreeCanonicalUnimodularPair W Z)
    (hWbot : lowerRight2RingHom F W = lowerRight2RingHom F X)
    (hZbot : lowerRight2RingHom F Z = lowerRight2RingHom F Y) :
    OrderThreeSameAffinePlaneLine (cyclicSubmodule X Y) (cyclicSubmodule W Z) ↔
      ∃ p₂₁ p₃₁ r₂₁ r₃₁ s₃₁ v₃₁ : F,
        IsOrderThreeOutlierAvoidingNonFree
          (cyclicSubmodule (mkLower3 0 p₂₁ (X.1 1 1) p₃₁ (X.1 2 1) (X.1 2 2))
            (mkLower3 0 r₂₁ (Y.1 1 1) r₃₁ (Y.1 2 1) (Y.1 2 2))) ∧
        IsOrderThreeOutlierAvoidingNonFree
          (cyclicSubmodule (mkLower3 0 p₂₁ (X.1 1 1) s₃₁ (X.1 2 1) (X.1 2 2))
            (mkLower3 0 r₂₁ (Y.1 1 1) v₃₁ (Y.1 2 1) (Y.1 2 2))) ∧
        (Y.1 0 0 = 1 ∧ Y.1 1 0 = 0 ∧ Y.1 2 0 = 0 →
          X.1 1 0 = p₂₁ - r₂₁ * X.1 0 0 ∧ X.1 2 0 = p₃₁ - r₃₁ * X.1 0 0) ∧
        (X.1 0 0 = 1 ∧ X.1 1 0 = 0 ∧ X.1 2 0 = 0 →
          Y.1 1 0 = r₂₁ - p₂₁ * Y.1 0 0 ∧ Y.1 2 0 = r₃₁ - p₃₁ * Y.1 0 0) ∧
        (Z.1 0 0 = 1 ∧ Z.1 1 0 = 0 ∧ Z.1 2 0 = 0 →
          W.1 1 0 = p₂₁ - r₂₁ * W.1 0 0 ∧ W.1 2 0 = s₃₁ - v₃₁ * W.1 0 0) ∧
        (W.1 0 0 = 1 ∧ W.1 1 0 = 0 ∧ W.1 2 0 = 0 →
          Z.1 1 0 = r₂₁ - p₂₁ * Z.1 0 0 ∧ Z.1 2 0 = v₃₁ - s₃₁ * Z.1 0 0) := by
  have hXYu := isUnimodularPair_of_canonical hXY; have hWZu := isUnimodularPair_of_canonical hWZ
  have hbot := isUnimodularPair_lowerRight2_of_unimodular hXYu
  rw [orderThreeSameAffinePlaneLine_iff]; constructor
  · rintro ⟨_, _, _, _, _, _, _, _, hsub, hL₁, hL₂⟩
    obtain ⟨p₂₁, r₂₁, heq_pt⟩ := eq_affinePointSet_of_mem_lineSet
      (orderThreeAffinePointSet_subset_outlierAvoiding_iff.mp hsub) hL₁
    rw [orderThreeAffineLineSet_def, heq_pt] at hL₁ hL₂
    obtain ⟨-, _, ⟨p₃₁, r₃₁, rfl⟩, hle₁⟩ := hL₁; obtain ⟨-, _, ⟨s₃₁, v₃₁, rfl⟩, hle₂⟩ := hL₂
    obtain ⟨-, hY, hX⟩ := (orderThreeCanonicalAffine_le_iff
      (isCanonicalAffine_of_canonicalUnimodular hXY p₂₁ p₃₁ r₂₁ r₃₁) hXY).mp hle₁
    obtain ⟨-, hZ, hW⟩ := (orderThreeCanonicalAffine_le_iff
      (isCanonicalAffine_of_canonicalUnimodular hXY p₂₁ s₃₁ r₂₁ v₃₁) hWZ).mp hle₂
    exact ⟨p₂₁, p₃₁, r₂₁, r₃₁, s₃₁, v₃₁,
      isOrderThreeOutlierAvoidingNonFree_cyclicSubmodule_iff.mpr ⟨rfl, rfl, hbot⟩,
      isOrderThreeOutlierAvoidingNonFree_cyclicSubmodule_iff.mpr ⟨rfl, rfl, hbot⟩, hY, hX, hZ, hW⟩
  · rintro ⟨p₂₁, p₃₁, r₂₁, r₃₁, s₃₁, v₃₁, -, -, hY, hX, hZ, hW⟩
    rw [lowerRight2RingHom_def, lowerRight2RingHom_def, mkLower2_inj] at hWbot hZbot
    exact ⟨p₂₁, X.1 1 1, X.1 2 1, X.1 2 2, r₂₁, Y.1 1 1, Y.1 2 1, Y.1 2 2,
      orderThreeAffinePointSet_subset_outlierAvoiding_iff.mpr hbot,
      ⟨hXYu.isFreeCyclicSubmodule, _, ⟨p₃₁, r₃₁, rfl⟩, (orderThreeCanonicalAffine_le_iff
        (isCanonicalAffine_of_canonicalUnimodular hXY p₂₁ p₃₁ r₂₁ r₃₁) hXY).mpr ⟨by simp, hY, hX⟩⟩,
      ⟨hWZu.isFreeCyclicSubmodule, _, ⟨s₃₁, v₃₁, rfl⟩, (orderThreeCanonicalAffine_le_iff
        (isCanonicalAffine_of_canonicalUnimodular hXY p₂₁ s₃₁ r₂₁ v₃₁) hWZ).mpr
        ⟨⟨hWbot.1, hWbot.2.1, hWbot.2.2, hZbot.1, hZbot.2.1, hZbot.2.2⟩, hZ, hW⟩⟩⟩
/-- In-plane parallelism on `OrderThreeAffineLine.ofUnimodularOn` holds iff `(W.1 0 0, Z.1 0 0)` is
a unit multiple of `(X.1 0 0, Y.1 0 0)`. -/
theorem parallel_orderThreeAffineLine_ofUnimodularOn_iff
    {p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : F} {X Y W Z : OrderThreeRing F}
    (hXY : IsUnimodularPair X Y) (hXbot : lowerRight2RingHom F X = mkLower2 x₂₂ x₃₂ x₃₃)
    (hYbot : lowerRight2RingHom F Y = mkLower2 y₂₂ y₃₂ y₃₃)
    (hcolXY : ∃ a : F, p₂₁ = a * X.1 0 0 + X.1 1 0 ∧ r₂₁ = a * Y.1 0 0 + Y.1 1 0)
    (hWZ : IsUnimodularPair W Z) (hWbot : lowerRight2RingHom F W = mkLower2 x₂₂ x₃₂ x₃₃)
    (hZbot : lowerRight2RingHom F Z = mkLower2 y₂₂ y₃₂ y₃₃)
    (hcolWZ : ∃ b : F, p₂₁ = b * W.1 0 0 + W.1 1 0 ∧ r₂₁ = b * Z.1 0 0 + Z.1 1 0) :
    Configuration.Parallel (OrderThreeAffinePoint p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃)
      (OrderThreeAffineLine.ofUnimodularOn hXY hXbot hYbot hcolXY)
      (OrderThreeAffineLine.ofUnimodularOn hWZ hWbot hZbot hcolWZ) ↔
      ∃ u : Fˣ, W.1 0 0 = u * X.1 0 0 ∧ Z.1 0 0 = u * Y.1 0 0 := by
  let l₁ := OrderThreeAffineLine.ofUnimodularOn hXY hXbot hYbot hcolXY
  let l₂ := OrderThreeAffineLine.ofUnimodularOn hWZ hWbot hZbot hcolWZ
  obtain ⟨a, haX, haY⟩ := hcolXY; obtain ⟨b, hbW, hbZ⟩ := hcolWZ; constructor
  · intro hpar; by_contra hnp
    have hdet : X.1 0 0 * Z.1 0 0 - Y.1 0 0 * W.1 0 0 ≠ 0 := fun hdet0 ↦ hnp <| by
      have aux (x y w z : F) (hx : x ≠ 0) (hwz : w ≠ 0 ∨ z ≠ 0) (hd : x * z - y * w = 0) :
          ∃ u : Fˣ, w = u * x ∧ z = u * y := by
        have hw : w ≠ 0 := fun hw0 ↦ hwz.elim (· hw0)
          (· ((mul_eq_zero.mp (by linear_combination hd + y * hw0 : x * z = 0)).resolve_left hx))
        exact ⟨Units.mk0 (w * x⁻¹) (mul_ne_zero hw (inv_ne_zero hx)),
          (inv_mul_cancel_right₀ hx w).symm, by
            rw [Units.val_mk0, mul_right_comm, mul_comm w, ← sub_eq_zero.mp hd,
              mul_comm x, mul_inv_cancel_right₀ hx]⟩
      have hwz : W.1 0 0 ≠ 0 ∨ Z.1 0 0 ≠ 0 := by simpa using (isUnimodularPair_iff.mp hWZ) 0
      rcases (isUnimodularPair_iff.mp hXY) 0 with hx | hy
      · exact aux (X.1 0 0) (Y.1 0 0) (W.1 0 0) (Z.1 0 0) (by simpa using hx) hwz hdet0
      · obtain ⟨u, huZ, huW⟩ := aux (Y.1 0 0) (X.1 0 0) (Z.1 0 0) (W.1 0 0)
          (by simpa using hy) hwz.symm (by linear_combination -hdet0)
        exact ⟨u, huW, huZ⟩
    let d := X.1 0 0 * Z.1 0 0 - Y.1 0 0 * W.1 0 0
    let c₁ := ((W.1 2 0 - X.1 2 0) * Z.1 0 0 - (Z.1 2 0 - Y.1 2 0) * W.1 0 0) * d⁻¹
    let c₂ := ((W.1 2 0 - X.1 2 0) * Y.1 0 0 - (Z.1 2 0 - Y.1 2 0) * X.1 0 0) * d⁻¹
    have hc₁d := inv_mul_cancel_right₀ hdet
      ((W.1 2 0 - X.1 2 0) * Z.1 0 0 - (Z.1 2 0 - Y.1 2 0) * W.1 0 0)
    have hc₂d := inv_mul_cancel_right₀ hdet
      ((W.1 2 0 - X.1 2 0) * Y.1 0 0 - (Z.1 2 0 - Y.1 2 0) * X.1 0 0)
    have hp_eq : c₁ * X.1 0 0 + X.1 2 0 = c₂ * W.1 0 0 + W.1 2 0 := sub_eq_zero.mp ((mul_eq_zero.mp
      (by dsimp only [d, c₁, c₂] at hc₁d hc₂d ⊢
          linear_combination X.1 0 0 * hc₁d - W.1 0 0 * hc₂d)).resolve_right hdet)
    have hr_eq : c₁ * Y.1 0 0 + Y.1 2 0 = c₂ * Z.1 0 0 + Z.1 2 0 := sub_eq_zero.mp ((mul_eq_zero.mp
      (by dsimp only [d, c₁, c₂] at hc₁d hc₂d ⊢
          linear_combination Y.1 0 0 * hc₁d - Z.1 0 0 * hc₂d)).resolve_right hdet)
    rcases Configuration.parallel_iff.mp hpar with heq | hdisj
    · obtain ⟨u, huW, huZ⟩ := diag_proportional_of_cyclicSubmodule_eq (congrArg Subtype.val heq) 0
      exact hnp ⟨u, huW, huZ⟩
    · exact hdisj ⟨_, _, _, rfl⟩
        ⟨(point_le_of_lowerRight2_eq_iff hXY hXbot hYbot haX haY).mpr ⟨c₁, rfl, rfl⟩,
         (point_le_of_lowerRight2_eq_iff hWZ hWbot hZbot hbW hbZ).mpr ⟨c₂, hp_eq, hr_eq⟩⟩
  · rintro ⟨u, huW, huZ⟩
    let X' := mkLower3 (X.1 0 0) (X.1 1 0) (X.1 1 1) (W.1 2 0) (X.1 2 1) (X.1 2 2)
    let Y' := mkLower3 (Y.1 0 0) (Y.1 1 0) (Y.1 1 1) (Z.1 2 0) (Y.1 2 1) (Y.1 2 2)
    have hX'Y' : IsUnimodularPair X' Y' := by
      rw [isUnimodularPair_iff]; intro i; fin_cases i; exacts [hXY 0, hXY 1, hXY 2]
    have hWZrhs := cyclicSubmodule_eq_replace31_of_unit_prop (hWbot.trans hXbot.symm)
      (hZbot.trans hYbot.symm) huW huZ haX haY hbW hbZ
    by_cases heq : l₁ = l₂
    · exact Or.inl heq
    · refine Or.inr fun P ⟨hP1, hP2⟩ ↦ heq (OrderThreeAffineLine.ext ?_)
      change cyclicSubmodule X Y = cyclicSubmodule W Z; rw [hWZrhs]; obtain ⟨p₃₁, r₃₁, hP⟩ := P.2
      rw [mem_orderThreeAffineLine_iff, hP, OrderThreeAffineLine.coe_ofUnimodularOn] at hP1 hP2
      rw [hWZrhs] at hP2
      obtain ⟨c₁, hp₁, hr₁⟩ := (point_le_of_lowerRight2_eq_iff hXY hXbot hYbot haX haY).mp hP1
      obtain ⟨c₂, hp₂, hr₂⟩ := (point_le_of_lowerRight2_eq_iff hX'Y'
        (by rw [lowerRight2RingHom_mkLower3, ← hXbot]; rfl)
        (by rw [lowerRight2RingHom_mkLower3, ← hYbot]; rfl) haX haY).mp hP2
      exact not_not.mp ((ne_cyclicSubmodule_replace31_iff hXY (W.1 2 0) (Z.1 2 0)).not.mpr
        (not_not.mpr (by simp only [X', Y', mkLower3_apply_00, mkLower3_apply_20] at hp₂ hr₂
                         linear_combination (hp₁ - hp₂) * Y.1 0 0 - (hr₁ - hr₂) * X.1 0 0)))
/-- Any two unimodular pairs `(X, Y)` and `(W, Z)` sharing lower-right `2 × 2` blocks represent
parallel lines of an order-`3` affine plane iff `cyclicSubmodule W Z` replaces `(x₃₁, y₃₁)` by
`(w₃₁, z₃₁)`. -/
theorem parallel_orderThreeAffineLine_iff {X Y W Z : OrderThreeRing F}
    (hXY : IsUnimodularPair X Y) (hWZ : IsUnimodularPair W Z)
    (hWbot : lowerRight2RingHom F W = lowerRight2RingHom F X)
    (hZbot : lowerRight2RingHom F Z = lowerRight2RingHom F Y) :
    OrderThreeParallelAffineLine (cyclicSubmodule X Y) (cyclicSubmodule W Z) ↔
      cyclicSubmodule W Z =
        cyclicSubmodule (mkLower3 (X.1 0 0) (X.1 1 0) (X.1 1 1) (W.1 2 0) (X.1 2 1) (X.1 2 2))
          (mkLower3 (Y.1 0 0) (Y.1 1 0) (Y.1 1 1) (Z.1 2 0) (Y.1 2 1) (Y.1 2 2)) := by
  rw [orderThreeParallelAffineLine_iff]; constructor
  · rintro ⟨p'₂₁, x'₂₂, x'₃₂, x'₃₃, r'₂₁, y'₂₂, y'₃₂, y'₃₃, hsub, hL₁, hL₂, hpar⟩
    obtain ⟨p₂₁, r₂₁, heq_pt⟩ := eq_affinePointSet_of_mem_lineSet
      (orderThreeAffinePointSet_subset_outlierAvoiding_iff.mp hsub) hL₁
    have heq_ln : orderThreeAffineLineSet p'₂₁ x'₂₂ x'₃₂ x'₃₃ r'₂₁ y'₂₂ y'₃₂ y'₃₃ =
        orderThreeAffineLineSet p₂₁ (X.1 1 1) (X.1 2 1) (X.1 2 2)
          r₂₁ (Y.1 1 1) (Y.1 2 1) (Y.1 2 2) := by simp only [orderThreeAffineLineSet_def, heq_pt]
    have hcolXY := (mem_orderThreeAffineLineSet_of_lowerRight2_eq_iff hXY rfl rfl).mp (heq_ln ▸ hL₁)
    have hcolWZ :=
      (mem_orderThreeAffineLineSet_of_lowerRight2_eq_iff hWZ hWbot hZbot).mp (heq_ln ▸ hL₂)
    have hpar' : Configuration.Parallel
        (OrderThreeAffinePoint p₂₁ (X.1 1 1) (X.1 2 1) (X.1 2 2) r₂₁ (Y.1 1 1) (Y.1 2 1) (Y.1 2 2))
        (OrderThreeAffineLine.ofUnimodularOn hXY rfl rfl hcolXY)
        (OrderThreeAffineLine.ofUnimodularOn hWZ hWbot hZbot hcolWZ) := by
      rcases Configuration.parallel_iff.mp hpar with heq | hdisj
      · exact Or.inl (OrderThreeAffineLine.ext (congrArg Subtype.val heq :
          cyclicSubmodule X Y = cyclicSubmodule W Z))
      · exact Or.inr fun P hP ↦ hdisj ⟨P.1, heq_pt.symm ▸ P.2⟩ hP
    obtain ⟨u, huW, huZ⟩ := (parallel_orderThreeAffineLine_ofUnimodularOn_iff
      hXY rfl rfl hcolXY hWZ hWbot hZbot hcolWZ).mp hpar'
    obtain ⟨a, haX, haY⟩ := hcolXY; obtain ⟨b, hbW, hbZ⟩ := hcolWZ
    exact cyclicSubmodule_eq_replace31_of_unit_prop hWbot hZbot huW huZ haX haY hbW hbZ
  · intro hWZrhs
    let X' := mkLower3 (X.1 0 0) (X.1 1 0) (X.1 1 1) (W.1 2 0) (X.1 2 1) (X.1 2 2)
    let Y' := mkLower3 (Y.1 0 0) (Y.1 1 0) (Y.1 1 1) (Z.1 2 0) (Y.1 2 1) (Y.1 2 2)
    have hX'Y' : IsUnimodularPair X' Y' := by
      rw [isUnimodularPair_iff]; intro i; fin_cases i; exacts [hXY 0, hXY 1, hXY 2]
    have hcol : ∃ a : F, X.1 1 0 = a * X.1 0 0 + X.1 1 0 ∧ Y.1 1 0 = a * Y.1 0 0 + Y.1 1 0 :=
      ⟨0, by simp, by simp⟩
    let l₂' := OrderThreeAffineLine.ofUnimodularOn hX'Y'
      (lowerRight2RingHom_mkLower3 _ _ _ _ _ _) (lowerRight2RingHom_mkLower3 _ _ _ _ _ _) hcol
    have hpar' := (parallel_orderThreeAffineLine_ofUnimodularOn_iff hXY rfl rfl hcol hX'Y'
      (lowerRight2RingHom_mkLower3 _ _ _ _ _ _) (lowerRight2RingHom_mkLower3 _ _ _ _ _ _) hcol).mpr
      ⟨1, by simp [X'], by simp [Y']⟩
    have hline : (⟨cyclicSubmodule W Z, hWZrhs.symm ▸ l₂'.2⟩ : OrderThreeAffineLine (X.1 1 0)
        (X.1 1 1) (X.1 2 1) (X.1 2 2) (Y.1 1 0) (Y.1 1 1) (Y.1 2 1) (Y.1 2 2)) = l₂' :=
      OrderThreeAffineLine.ext hWZrhs
    exact ⟨_, _, _, _, _, _, _, _, orderThreeAffinePointSet_subset_outlierAvoiding_iff.mpr
      (isUnimodularPair_lowerRight2_of_unimodular hXY), (OrderThreeAffineLine.ofUnimodular hXY).2,
      hWZrhs.symm ▸ l₂'.2, hline.symm ▸ hpar'⟩
/-- Under `IsOrderThreeCanonicalUnimodularPair`, parallel lines sharing lower-right `2 × 2` blocks
are distinct if and only if `W.1 2 0 ≠ X.1 2 0 ∨ Z.1 2 0 ≠ Y.1 2 0`. -/
theorem ne_of_parallel_orderThreeAffineLine_iff_of_canonical {X Y W Z : OrderThreeRing F}
    (hXY : IsOrderThreeCanonicalUnimodularPair X Y) (hWZ : IsOrderThreeCanonicalUnimodularPair W Z)
    (hWbot : lowerRight2RingHom F W = lowerRight2RingHom F X)
    (hZbot : lowerRight2RingHom F Z = lowerRight2RingHom F Y)
    (hpar : OrderThreeParallelAffineLine (cyclicSubmodule X Y) (cyclicSubmodule W Z)) :
    cyclicSubmodule X Y ≠ cyclicSubmodule W Z ↔ W.1 2 0 ≠ X.1 2 0 ∨ Z.1 2 0 ≠ Y.1 2 0 := by
  have hXYu := isUnimodularPair_of_canonical hXY; have hWZu := isUnimodularPair_of_canonical hWZ
  rw [ne_eq, not_iff_comm, not_or, not_not, not_not]; constructor
  · rintro ⟨hw20, hz20⟩
    have hrhs := (parallel_orderThreeAffineLine_iff hXYu hWZu hWbot hZbot).mp hpar
    rw [hw20, hz20, ← eq_mkLower3 X, ← eq_mkLower3 Y] at hrhs; exact hrhs.symm
  · intro heq
    rcases Prod.ext_iff.mp ((existsUnique_orderThreeCanonicalUnimodularPair
      (LowerTriangularProjectiveLine.mkPoint hXYu)).unique (y₁ := (W, Z)) (y₂ := (X, Y))
      ⟨hWZ, (LowerTriangularProjectiveLine.coe_mkPoint hXYu).trans heq⟩
      ⟨hXY, LowerTriangularProjectiveLine.coe_mkPoint hXYu⟩) with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
end FiniteFieldResults
section ErrataZModTwo
private lemma unimod_one_zero_zmodTwo : IsUnimodularPair (1 : OrderThreeRing (ZMod 2)) 0 := by
  rw [isUnimodularPair_iff]; intro i; fin_cases i <;> simp [← mkLower3_one]
/-- `ZMod 2` counterexample showing `sameSubset_orderThreeAffineLine_iff_of_canonical` fails without
canonical normalization: `(1, 0)` and `(mkLower3 1 0 1 0 1 1, 0)` generate the same line. -/
theorem not_forall_sameSubset_orderThreeAffineLine_iff_entries_eq_zmodTwo :
    ¬ (∀ (X Y W Z : OrderThreeRing (ZMod 2)), IsUnimodularPair X Y → IsUnimodularPair W Z →
        (OrderThreeSameSubsetAffineLine (cyclicSubmodule X Y) (cyclicSubmodule W Z) ↔
          W.1 1 1 = X.1 1 1 ∧ W.1 2 1 = X.1 2 1 ∧ W.1 2 2 = X.1 2 2 ∧
            Z.1 1 1 = Y.1 1 1 ∧ Z.1 2 1 = Y.1 2 1 ∧ Z.1 2 2 = Y.1 2 2)) := by
  intro hall; let W : OrderThreeRing (ZMod 2) := mkLower3 1 0 1 0 1 1
  have hWZ : IsUnimodularPair W 0 := by rw [isUnimodularPair_iff]; intro i; fin_cases i <;> simp [W]
  have hu : IsUnit (mkLower2 (1 : ZMod 2) 1 1) := isUnit_mkLower2_iff.mpr ⟨isUnit_one, isUnit_one⟩
  have hsame : ∃ u : (TernionRing (ZMod 2))ˣ,
      lowerRight2RingHom (ZMod 2) W = u.1 * lowerRight2RingHom (ZMod 2) 1 ∧
      lowerRight2RingHom (ZMod 2) 0 = u.1 * lowerRight2RingHom (ZMod 2) 0 :=
    ⟨hu.unit, by change mkLower2 1 1 1 = mkLower2 1 1 1 * _; simp [← mkLower3_one], by simp⟩
  have hbad := ((hall 1 0 W 0 unimod_one_zero_zmodTwo hWZ).mp
    ((sameSubset_orderThreeAffineLine_iff_exists_unit unimod_one_zero_zmodTwo hWZ).mpr hsame)).2.1
  simp [W, ← mkLower3_one] at hbad
/-- `ZMod 2` counterexample showing `ne_of_parallel_orderThreeAffineLine_iff_of_canonical` fails
without canonical normalization: `(1, 0)` and `(mkLower3 1 0 1 1 0 1, 0)` generate the same line. -/
theorem not_forall_ne_of_parallel_orderThreeAffineLine_iff_zmodTwo :
    ¬ (∀ (X Y W Z : OrderThreeRing (ZMod 2)), IsUnimodularPair X Y → IsUnimodularPair W Z →
        lowerRight2RingHom (ZMod 2) W = lowerRight2RingHom (ZMod 2) X →
        lowerRight2RingHom (ZMod 2) Z = lowerRight2RingHom (ZMod 2) Y →
        OrderThreeParallelAffineLine (cyclicSubmodule X Y) (cyclicSubmodule W Z) →
        (cyclicSubmodule X Y ≠ cyclicSubmodule W Z ↔
          W.1 2 0 ≠ X.1 2 0 ∨ Z.1 2 0 ≠ Y.1 2 0)) := by
  intro hall; let W : OrderThreeRing (ZMod 2) := mkLower3 1 0 1 1 0 1
  have hWZ : IsUnimodularPair W 0 := by rw [isUnimodularPair_iff]; intro i; fin_cases i <;> simp [W]
  have hW_unit : IsUnit W := isUnit_mkLower3_iff.mpr ⟨isUnit_one, isUnit_one, isUnit_one⟩
  have hcyc : cyclicSubmodule (1 : OrderThreeRing (ZMod 2)) 0 = cyclicSubmodule W 0 := by
    simpa using (cyclicSubmodule_unit_mul hW_unit.unit (1 : OrderThreeRing (ZMod 2)) 0).symm
  have hL₁ : cyclicSubmodule (1 : OrderThreeRing (ZMod 2)) 0 ∈
      orderThreeAffineLineSet (0 : ZMod 2) 1 0 1 0 0 0 0 := by
    simpa [← mkLower3_one, ← mkLower3_zero] using
      (OrderThreeAffineLine.ofUnimodular unimod_one_zero_zmodTwo).2
  have hsub : orderThreeAffinePointSet (0 : ZMod 2) 1 0 1 0 0 0 0 ⊆
      {M | IsOrderThreeOutlierAvoidingNonFree M} :=
    orderThreeAffinePointSet_subset_outlierAvoiding_iff.mpr
      (by rw [isUnimodularPair_mkLower2_iff]; simp)
  have hpar : OrderThreeParallelAffineLine (cyclicSubmodule 1 0) (cyclicSubmodule W 0) :=
    ⟨0, 1, 0, 1, 0, 0, 0, 0, hsub, hL₁, hcyc ▸ hL₁, Or.inl (OrderThreeAffineLine.ext hcyc)⟩
  exact (hall 1 0 W 0 unimod_one_zero_zmodTwo hWZ (by simp [W, ← mkLower3_one]) rfl hpar).mpr
    (Or.inl (by simp [W, ← mkLower3_one])) hcyc
end ErrataZModTwo
end CorollaryFive
/-! ### 3. Concrete intended-domain witnesses over `ZMod 2` and `ZMod 3` -/
section Witnesses
private lemma unimod_std_bot {R : Type*} [Ring R] [Nontrivial R] :
    IsUnimodularPair (mkLower2 (1 : R) 0 1) (mkLower2 0 0 0) := by
  rw [isUnimodularPair_mkLower2_iff]; simp
/-- Over `ZMod 2`, there are `72` (`2^3 * 3^2`) distinct order-`3` affine point sets. -/
theorem card_orderThreeAffinePointSet_zmodTwo :
    Nat.card {S : Set (OrderThreeSub (ZMod 2)) // ∃ p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : ZMod 2,
      S ⊆ {M | IsOrderThreeOutlierAvoidingNonFree M} ∧
      S = orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃} = 72 := by
  rw [card_orderThreeAffinePointSet_eq (ZMod 2), Nat.card_zmod 2]; norm_num
/-- The concrete order-`3` affine plane `(0, 1, 0, 1, 0, 0, 0, 0)` over `ZMod 2` has `4` points. -/
theorem card_orderThreeAffinePoint_zmodTwo :
    Nat.card (OrderThreeAffinePoint (0 : ZMod 2) 1 0 1 0 0 0 0) = 4 := by
  rw [card_orderThreeAffinePoint 0 0 unimod_std_bot, Nat.card_zmod 2]; norm_num
/-- The concrete order-`3` affine plane `(0, 1, 0, 1, 0, 0, 0, 0)` over `ZMod 2` has `6` lines. -/
theorem card_orderThreeAffineLine_zmodTwo :
    Nat.card (OrderThreeAffineLine (0 : ZMod 2) 1 0 1 0 0 0 0) = 6 := by
  rw [card_orderThreeAffineLine 0 0 unimod_std_bot, Nat.card_zmod 2]
/-- The concrete order-`3` affine plane `(0, 1, 0, 1, 0, 0, 0, 0)` over `ZMod 2` has order `2`. -/
theorem orderThreeAffinePlane_order_zmodTwo :
    @Configuration.AffinePlane.order (OrderThreeAffinePoint (0 : ZMod 2) 1 0 1 0 0 0 0)
      (OrderThreeAffineLine (0 : ZMod 2) 1 0 1 0 0 0 0) _ (orderThreeAffinePlane (F := ZMod 2) 0 0
        (isUnimodularPair_mkLower2_iff.mpr ⟨Or.inl one_ne_zero, Or.inl one_ne_zero⟩)) = 2 :=
  (orderThreeAffinePlane_order (F := ZMod 2) 0 0
    (isUnimodularPair_mkLower2_iff.mpr ⟨Or.inl one_ne_zero, Or.inl one_ne_zero⟩)).trans
    (Nat.card_zmod 2)
/-- Over `ZMod 3`, there are `432` (`3^3 * 4^2`) distinct order-`3` affine point sets. -/
theorem card_orderThreeAffinePointSet_zmodThree :
    Nat.card {S : Set (OrderThreeSub (ZMod 3)) // ∃ p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃ : ZMod 3,
      S ⊆ {M | IsOrderThreeOutlierAvoidingNonFree M} ∧
      S = orderThreeAffinePointSet p₂₁ x₂₂ x₃₂ x₃₃ r₂₁ y₂₂ y₃₂ y₃₃} = 432 := by
  rw [card_orderThreeAffinePointSet_eq (ZMod 3), Nat.card_zmod 3]; norm_num
/-- The concrete order-`3` affine plane `(0, 1, 0, 1, 0, 0, 0, 0)` over `ZMod 3` has `9` points. -/
theorem card_orderThreeAffinePoint_zmodThree :
    Nat.card (OrderThreeAffinePoint (0 : ZMod 3) 1 0 1 0 0 0 0) = 9 := by
  rw [card_orderThreeAffinePoint 0 0 unimod_std_bot, Nat.card_zmod 3]; norm_num
/-- The concrete order-`3` affine plane `(0, 1, 0, 1, 0, 0, 0, 0)` over `ZMod 3` has `12` lines. -/
theorem card_orderThreeAffineLine_zmodThree :
    Nat.card (OrderThreeAffineLine (0 : ZMod 3) 1 0 1 0 0 0 0) = 12 := by
  rw [card_orderThreeAffineLine 0 0 unimod_std_bot, Nat.card_zmod 3]
/-- The concrete order-`3` affine plane `(0, 1, 0, 1, 0, 0, 0, 0)` over `ZMod 3` has order `3`. -/
theorem orderThreeAffinePlane_order_zmodThree :
    @Configuration.AffinePlane.order (OrderThreeAffinePoint (0 : ZMod 3) 1 0 1 0 0 0 0)
      (OrderThreeAffineLine (0 : ZMod 3) 1 0 1 0 0 0 0) _ (orderThreeAffinePlane (F := ZMod 3) 0 0
        (isUnimodularPair_mkLower2_iff.mpr ⟨Or.inl one_ne_zero, Or.inl one_ne_zero⟩)) = 3 :=
  (orderThreeAffinePlane_order (F := ZMod 3) 0 0
    (isUnimodularPair_mkLower2_iff.mpr ⟨Or.inl one_ne_zero, Or.inl one_ne_zero⟩)).trans
    (Nat.card_zmod 3)
end Witnesses
end Papers.arxiv_1903_04287
