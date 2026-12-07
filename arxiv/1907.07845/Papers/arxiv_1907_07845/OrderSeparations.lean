module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asahi Takaoka, "Linear-semiorders and their
   incomparability graphs", arXiv:1907.07845 (v2), https://arxiv.org/abs/1907.07845v2. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Fishburn.IntervalOrder
public import Papers.arxiv_1907_07845.RecognitionSetup
public import Papers.arxiv_1907_07845.ComparabilityInvariance

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Linear-Semiorders: Order-Class Separations and Minimal Forbidden Example (Section 6.2)

Formalization of Section 6.2 of Asahi Takaoka, *"Linear-semiorders and their incomparability
graphs"* (`arXiv:1907.07845v2`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Canonical bridge and order-class heredity**:
   - Equivalence between `IsIntervalOrder P` (`IntervalRepr V` into `ℝ`) and
     `Order.IsIntervalOrder` / `Order.IsTwoPlusTwoFree` from
     `PaperLib.Combinatorics.Fishburn.IntervalOrder` on finite ground sets
     (`isIntervalOrder_iff_order_isTwoPlusTwoFree`, `isIntervalOrder_iff_order_isIntervalOrder`).
   - Induced-suborder heredity (`IsIntervalOrder.induce`, `IsSemiorder.induce`,
     `IsLinearSemiorder.induce`), general class inclusions
     (`isLinearIntervalOrder_of_isIntervalOrder`, `isLinearSemiorder_of_isSemiorder`,
     `isSemiorder_of_isStrictLinearOrder`), and dimension-2 orders (`IsDimensionTwo`,
     `IsDimensionTwo.isLinearSemiorder`).
2. **Example (`example`, `figs/P_I/{order,representation}.tex`)**:
   - The 10-element interval order `orderPI` on `Fin 10`, its explicit interval representation
     `orderPIIntervalRepr`, verification of `Order.IsIntervalOrder`
     (`order_isIntervalOrder_orderPI`), non-membership in linear-semiorders
     (`not_isLinearSemiorder_orderPI`), and minimality under single-vertex and arbitrary
     proper-subset deletion (`isLinearSemiorder_orderPI_induce_compl`,
     `isMinimalForbidden_orderPI`).
3. **Algorithm 2 erratum counterexample (`lemma:recognition:2`)**:
   - `algoTwoOrientation_orderPI_eq_none`: `algoTwoOrientation orderPI = none`, showing that
     Algorithm 2 rejects a valid strict partial order (indeed an interval order) that is not a
     linear-semiorder.
4. **Order-class separations (Corollary)**:
   - Proof that `chevronOrder` has dimension greater than `2` (`not_isDimensionTwo_chevronOrder`),
     realization of `2 + 2` as a linear-semiorder that is not an interval order
     (`twoPlusTwoOrder`), and the full separation bundle (`orderClassSeparations`).

## Formalization Notes
- Lemma 10 in `arXiv:1907.07845v2`: `algoTwoOrientation` returns
  `none` on `orderPI`, witnessing the omitted satisfiability precondition.
-/

@[expose] public section

open Finset Function Relation PaperLib

namespace Papers.arxiv_1907_07845

/-! ### 1. Canonical Carrier Bridge, Heredity, and Order-Class Inclusions -/

section BridgeAndInclusions

variable {V : Type*}

/-- On a finite ground set `V`, a strict partial order `P` admits an `ℝ`-valued interval
representation if and only if `(V, hP.toPartialOrder)` is `(2 + 2)`-free. -/
theorem isIntervalOrder_iff_order_isTwoPlusTwoFree [Finite V] {P : Digraph V}
    (hP : IsStrictPartialOrder P) :
    IsIntervalOrder P ↔ @Order.IsTwoPlusTwoFree V hP.toPartialOrder := by
  let _ : PartialOrder V := hP.toPartialOrder
  constructor
  · rintro ⟨I, hI⟩
    rw [Order.isTwoPlusTwoFree_iff_forall]
    intro a b c d hab hcd
    have hab' : I.r a < I.l b := hI.adj_iff.mp hab
    have hcd' : I.r c < I.l d := hI.adj_iff.mp hcd
    rcases lt_or_ge (I.r a) (I.l d) with hlt | hge
    · exact .inl (.inr (hI.adj_iff.mpr hlt))
    · exact .inr (.inr (hI.adj_iff.mpr ((hcd'.trans_le hge).trans hab')))
  · intro h22
    have := Fintype.ofFinite V
    classical
    let I : IntervalRepr V :=
      { l := fun x ↦ ((Order.level V x).val : ℝ)
        r := fun x ↦ ((Order.uplevel h22 x).val : ℝ)
        le := fun x ↦ Nat.cast_le.mpr (Order.level_le_uplevel h22 x) }
    refine ⟨I, ?_⟩
    rw [IntervalRepr.isReprOf_iff]
    intro u v
    change u < v ↔ ((Order.uplevel h22 u).val : ℝ) < ((Order.level V v).val : ℝ)
    rw [Nat.cast_lt, ← Order.lt_iff_uplevel_lt_level h22 u v]

/-- Canonical bridge to `Order.IsIntervalOrder` on finite vertex types: a strict partial order
`P : Digraph V` satisfies `IsIntervalOrder P` if and only if `(V, hP.toPartialOrder)` satisfies
`Order.IsIntervalOrder V`. -/
theorem isIntervalOrder_iff_order_isIntervalOrder [Finite V] {P : Digraph V}
    (hP : IsStrictPartialOrder P) :
    IsIntervalOrder P ↔ @Order.IsIntervalOrder V hP.toPartialOrder :=
  let _ : PartialOrder V := hP.toPartialOrder
  (isIntervalOrder_iff_order_isTwoPlusTwoFree hP).trans
    Order.isIntervalOrder_iff_isTwoPlusTwoFree.symm

/-- Induced subdigraphs of interval orders are interval orders. -/
theorem IsIntervalOrder.induce {P : Digraph V} (h : IsIntervalOrder P) (S : Set V) :
    IsIntervalOrder (P.induce S) := by
  obtain ⟨I, hI⟩ := h
  refine ⟨⟨fun x ↦ I.l x.1, fun x ↦ I.r x.1, fun x ↦ I.le x.1⟩, ?_⟩
  rw [IntervalRepr.isReprOf_iff]
  intro u v
  exact Digraph.induce_adj.trans hI.adj_iff

/-- Pulling back a strict linear order along an injective map yields a strict linear order. -/
theorem IsStrictLinearOrder.pullback {W : Type*} {L : Digraph V} (hL : IsStrictLinearOrder L)
    {f : W → V} (hf : Injective f) :
    IsStrictLinearOrder (⟨fun u v ↦ L.Adj (f u) (f v)⟩ : Digraph W) :=
  ⟨⟨fun u hu ↦ hL.isLoopless (f u) hu, fun _ _ _ huv hvw ↦ hL.trans huv hvw⟩,
    fun _ _ hne ↦ hL.areComparable_of_ne (hf.ne hne)⟩

/-- Induced subdigraphs of strict linear orders are strict linear orders. -/
theorem IsStrictLinearOrder.induce {L : Digraph V} (hL : IsStrictLinearOrder L) (S : Set V) :
    IsStrictLinearOrder (L.induce S) :=
  ⟨hL.isStrictPartialOrder.induce S, fun a b hne ↦ by
    simp only [areComparable_iff, Digraph.induce_adj]
    exact hL.areComparable_of_ne (Subtype.coe_ne_coe.mpr hne)⟩

/-- Pulling back a semiorder along any vertex map yields a semiorder. -/
theorem IsSemiorder.pullback {W : Type*} {S : Digraph V} (hS : IsSemiorder S) (f : W → V) :
    IsSemiorder (⟨fun u v ↦ S.Adj (f u) (f v)⟩ : Digraph W) := by
  obtain ⟨I, hunit, hI⟩ := hS
  refine ⟨⟨fun x ↦ I.l (f x), fun x ↦ I.r (f x), fun x ↦ I.le (f x)⟩,
    fun x ↦ hunit (f x), IntervalRepr.isReprOf_iff.mpr fun _ _ ↦ hI.adj_iff⟩

/-- Induced subdigraphs of semiorders are semiorders. -/
theorem IsSemiorder.induce {S : Digraph V} (hS : IsSemiorder S) (U : Set V) :
    IsSemiorder (S.induce U) := by
  obtain ⟨I, hunit, hI⟩ := hS
  refine ⟨⟨fun x ↦ I.l x.1, fun x ↦ I.r x.1, fun x ↦ I.le x.1⟩, fun x ↦ hunit x.1,
    IntervalRepr.isReprOf_iff.mpr fun _ _ ↦ Digraph.induce_adj.trans hI.adj_iff⟩

/-- Pulling back a linear-semiorder along an injective order-preserving/reflecting map yields a
linear-semiorder. -/
theorem IsLinearSemiorder.pullback {W : Type*} {Q : Digraph W} {P : Digraph V}
    (hP : IsLinearSemiorder P) {f : W → V} (hf : Injective f)
    (hadj : ∀ u v : W, Q.Adj u v ↔ P.Adj (f u) (f v)) : IsLinearSemiorder Q := by
  obtain ⟨L, S, hL, hS, rfl⟩ := hP
  refine ⟨⟨fun u v ↦ L.Adj (f u) (f v)⟩, ⟨fun u v ↦ S.Adj (f u) (f v)⟩,
    hL.pullback hf, hS.pullback f, ?_⟩
  ext u v
  exact (hadj u v).symm

/-- Induced suborders of linear-semiorders are linear-semiorders. -/
theorem IsLinearSemiorder.induce {P : Digraph V} (hP : IsLinearSemiorder P) (S : Set V) :
    IsLinearSemiorder (P.induce S) :=
  hP.pullback Subtype.val_injective fun _ _ ↦ Digraph.induce_adj

/-- Every interval order is a linear-interval order. -/
theorem isLinearIntervalOrder_of_isIntervalOrder {P : Digraph V} (hP : IsIntervalOrder P) :
    IsLinearIntervalOrder P := by
  obtain ⟨L, hL⟩ := Digraph.IsAcyclic.exists_isLinearExtension hP.isStrictPartialOrder.isAcyclic
  exact ⟨L, P, hL.isStrictLinearOrder, hP, inf_eq_right.mpr hL.le⟩

/-- Every semiorder is a linear-semiorder. -/
theorem isLinearSemiorder_of_isSemiorder {S : Digraph V} (hS : IsSemiorder S) :
    IsLinearSemiorder S := by
  obtain ⟨L, hL⟩ := Digraph.IsAcyclic.exists_isLinearExtension hS.isStrictPartialOrder.isAcyclic
  exact ⟨L, S, hL.isStrictLinearOrder, hS, inf_eq_right.mpr hL.le⟩

/-- Every strict linear order on a finite set is a semiorder. -/
theorem isSemiorder_of_isStrictLinearOrder [Finite V] {L : Digraph V}
    (hL : IsStrictLinearOrder L) : IsSemiorder L := by
  cases nonempty_fintype V
  let linV : LinearOrder V := hL.toLinearOrder
  let iso : V ≃o Fin (Fintype.card V) := (@Fintype.orderIsoFinOfCardEq V linV _ _ rfl).symm
  let I : IntervalRepr V := IntervalRepr.ofUnitLeft fun v ↦ 2 * ((iso v).1 : ℝ)
  refine ⟨I, IntervalRepr.isUnit_ofUnitLeft _, IntervalRepr.isReprOf_iff.mpr fun u v ↦ ?_⟩
  have hlt : L.Adj u v ↔ (iso u).1 < (iso v).1 := by
    change @LT.lt V linV.toLT u v ↔ _
    rw [← Fin.lt_def, iso.lt_iff_lt]
  rw [hlt]
  simp only [I, IntervalRepr.ofUnitLeft_r, IntervalRepr.ofUnitLeft_l]
  constructor
  · intro huv
    have h1 : (iso u).1 + 1 ≤ (iso v).1 := huv
    have h2 : ((iso u).1 : ℝ) + 1 ≤ ((iso v).1 : ℝ) := by exact_mod_cast h1
    linarith
  · intro hreal
    by_contra hge
    push Not at hge
    have h2 : ((iso v).1 : ℝ) ≤ ((iso u).1 : ℝ) := Nat.cast_le.mpr hge
    linarith

/-- A digraph `P` has order dimension at most `2` if it is the intersection `L₁ ⊓ L₂` of two
strict linear orders on `V`. -/
def IsDimensionTwo (P : Digraph V) : Prop :=
  ∃ L₁ L₂ : Digraph V, IsStrictLinearOrder L₁ ∧ IsStrictLinearOrder L₂ ∧ L₁ ⊓ L₂ = P

/-- Definitional unfolding of `IsDimensionTwo`. -/
lemma isDimensionTwo_def (P : Digraph V) :
    IsDimensionTwo P =
      (∃ L₁ L₂ : Digraph V, IsStrictLinearOrder L₁ ∧ IsStrictLinearOrder L₂ ∧ L₁ ⊓ L₂ = P) :=
  rfl

/-- Equivalence unfolding `IsDimensionTwo`. -/
@[grind =] theorem isDimensionTwo_iff {P : Digraph V} :
    IsDimensionTwo P ↔
      ∃ L₁ L₂ : Digraph V, IsStrictLinearOrder L₁ ∧ IsStrictLinearOrder L₂ ∧ L₁ ⊓ L₂ = P :=
  .rfl

/-- Every digraph of dimension at most `2` is a strict partial order. -/
theorem IsDimensionTwo.isStrictPartialOrder {P : Digraph V} (h : IsDimensionTwo P) :
    IsStrictPartialOrder P := by
  obtain ⟨L₁, L₂, hL₁, hL₂, rfl⟩ := h
  exact hL₁.isStrictPartialOrder.inf hL₂.isStrictPartialOrder

/-- Every finite poset of dimension at most `2` is a linear-semiorder. -/
theorem IsDimensionTwo.isLinearSemiorder [Finite V] {P : Digraph V} (h : IsDimensionTwo P) :
    IsLinearSemiorder P := by
  obtain ⟨L₁, L₂, hL₁, hL₂, rfl⟩ := h
  exact ⟨L₁, L₂, hL₁, isSemiorder_of_isStrictLinearOrder hL₂, rfl⟩

end BridgeAndInclusions

/-! ### 2. Minimal Forbidden Interval Order $P_I$ and Lemma 10 Counterexample -/

section MinimalIntervalOrderPI

/-- The 10-element interval order $P_I$ on `Fin 10`, with index mapping
`0 = a₁, 1 = a₂, 2 = a₃, 3 = b₁, 4 = b₂, 5 = b₃, 6 = b₄, 7 = b₅, 8 = c₁, 9 = c₂`. -/
def orderPI : Digraph (Fin 10) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 6 ∨ v = 7)) ∨
    (u = 1 ∧ (v = 2 ∨ v = 6 ∨ v = 7)) ∨
    (u = 3 ∧ (v = 1 ∨ v = 2 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 9)) ∨
    (u = 4 ∧ (v = 1 ∨ v = 2 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 9)) ∨
    (u = 5 ∧ (v = 6 ∨ v = 7)) ∨
    (u = 6 ∧ v = 7) ∨
    (u = 8 ∧ (v = 6 ∨ v = 7))

/-- Adjacency characterization for `orderPI`. -/
@[simp, grind =] theorem orderPI_adj (u v : Fin 10) :
    orderPI.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 6 ∨ v = 7)) ∨
      (u = 1 ∧ (v = 2 ∨ v = 6 ∨ v = 7)) ∨
      (u = 3 ∧ (v = 1 ∨ v = 2 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 9)) ∨
      (u = 4 ∧ (v = 1 ∨ v = 2 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 9)) ∨
      (u = 5 ∧ (v = 6 ∨ v = 7)) ∨
      (u = 6 ∧ v = 7) ∨
      (u = 8 ∧ (v = 6 ∨ v = 7)) :=
  .rfl

/-- Decidable adjacency for `orderPI`. -/
instance instDecidableRelOrderPI : DecidableRel orderPI.Adj := fun u v ↦
  decidable_of_iff _ (orderPI_adj u v).symm

private def orderPIAdjBool (u v : Fin 10) : Bool :=
  match u with
  | 0 => v == 1 || v == 2 || v == 6 || v == 7
  | 1 => v == 2 || v == 6 || v == 7
  | 2 => false
  | 3 => v == 1 || v == 2 || v == 4 || v == 5 || v == 6 || v == 7 || v == 9
  | 4 => v == 1 || v == 2 || v == 5 || v == 6 || v == 7 || v == 9
  | 5 => v == 6 || v == 7
  | 6 => v == 7
  | 7 => false
  | 8 => v == 6 || v == 7
  | 9 => false

private lemma orderPI_adj_iff_bool (u v : Fin 10) :
    orderPI.Adj u v ↔ orderPIAdjBool u v = true := by
  fin_cases u <;> fin_cases v <;> decide

private def orderPILeftNum : Fin 10 → ℕ
  | 0 => 0 | 1 => 6 | 2 => 8 | 3 => 0 | 4 => 2
  | 5 => 4 | 6 => 10 | 7 => 12 | 8 => 0 | 9 => 4

private def orderPIRightNum : Fin 10 → ℕ
  | 0 => 5 | 1 => 7 | 2 => 13 | 3 => 1 | 4 => 3
  | 5 => 9 | 6 => 11 | 7 => 13 | 8 => 9 | 9 => 13

/-- Explicit integer-scaled interval representation of `orderPI` matching the interval figure
(`a₁=[0,5], a₂=[6,7], a₃=[8,13], b₁=[0,1], b₂=[2,3], b₃=[4,9], b₄=[10,11], b₅=[12,13],
c₁=[0,9], c₂=[4,13]`). -/
noncomputable def orderPIIntervalRepr : IntervalRepr (Fin 10) where
  l v := (match v with
    | 0 => (0 : ℝ) | 1 => 6 | 2 => 8 | 3 => 0 | 4 => 2
    | 5 => 4 | 6 => 10 | 7 => 12 | 8 => 0 | 9 => 4)
  r v := (match v with
    | 0 => (5 : ℝ) | 1 => 7 | 2 => 13 | 3 => 1 | 4 => 3
    | 5 => 9 | 6 => 11 | 7 => 13 | 8 => 9 | 9 => 13)
  le v := by fin_cases v <;> norm_num

private lemma orderPIIntervalRepr_l_eq (v : Fin 10) :
    orderPIIntervalRepr.l v = (orderPILeftNum v : ℝ) := by
  fin_cases v <;> simp [orderPIIntervalRepr, orderPILeftNum]

private lemma orderPIIntervalRepr_r_eq (v : Fin 10) :
    orderPIIntervalRepr.r v = (orderPIRightNum v : ℝ) := by
  fin_cases v <;> simp [orderPIIntervalRepr, orderPIRightNum]

/-- `orderPIIntervalRepr` represents `orderPI`. -/
theorem orderPIIntervalRepr_toOrder : orderPIIntervalRepr.toOrder = orderPI := by
  ext u v
  rw [IntervalRepr.toOrder_adj, orderPIIntervalRepr_r_eq, orderPIIntervalRepr_l_eq, Nat.cast_lt]
  fin_cases u <;> fin_cases v <;> decide

/-- `orderPI` is an interval order. -/
theorem isIntervalOrder_orderPI : IsIntervalOrder orderPI :=
  ⟨orderPIIntervalRepr, orderPIIntervalRepr_toOrder⟩

/-- `orderPI` is a strict partial order. -/
theorem isStrictPartialOrder_orderPI : IsStrictPartialOrder orderPI :=
  isIntervalOrder_orderPI.isStrictPartialOrder

/-- `orderPI` satisfies `PaperLib`'s canonical `Order.IsIntervalOrder` predicate. -/
theorem order_isIntervalOrder_orderPI :
    @Order.IsIntervalOrder (Fin 10) isStrictPartialOrder_orderPI.toPartialOrder :=
  (isIntervalOrder_iff_order_isIntervalOrder isStrictPartialOrder_orderPI).mp
    isIntervalOrder_orderPI

/-- `orderPI` is a linear-interval order. -/
theorem isLinearIntervalOrder_orderPI : IsLinearIntervalOrder orderPI :=
  isLinearIntervalOrder_of_isIntervalOrder isIntervalOrder_orderPI

private lemma orderPI_threePlusOne_parity_contradiction (D : Digraph (Fin 10))
    (hstep : ∀ x y z w : Fin 10, IsThreePlusOne orderPI x y z w →
      (D.Adj x w ↔ D.Adj z w) ∧ (D.Adj x w ↔ ¬ D.Adj w x) ∧ (D.Adj z w ↔ ¬ D.Adj w z)) :
    False := by
  have step : ∀ x y z w : Fin 10, IsThreePlusOne orderPI x y z w →
      (D.Adj x w ↔ D.Adj z w) ∧ (D.Adj w x ↔ D.Adj w z) := by
    intro x y z w h
    obtain ⟨h1, h2, h3⟩ := hstep x y z w h
    refine ⟨h1, ?_⟩
    rw [iff_not_comm.mp h2, iff_not_comm.mp h3, not_iff_not]
    exact h1
  have h31 : ∀ x y z w : Fin 10,
      (orderPIAdjBool x y && orderPIAdjBool y z && !orderPIAdjBool x w &&
        !orderPIAdjBool w x && !orderPIAdjBool w z && !orderPIAdjBool z w) = true →
      IsThreePlusOne orderPI x y z w := by
    intro x y z w h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [isThreePlusOne_iff, areComparable_iff, orderPI_adj_iff_bool, not_or,
      Bool.not_eq_true]
    exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, ⟨h.1.1.1.2, h.1.1.2⟩, ⟨h.1.2, h.2⟩⟩
  have h1 := (step 3 4 5 0 (h31 3 4 5 0 (by decide))).2
  have h2 := (step 0 1 2 5 (h31 0 1 2 5 (by decide))).1
  have h3 := (step 5 6 7 2 (h31 5 6 7 2 (by decide))).2
  have h4 := (step 3 4 9 0 (h31 3 4 9 0 (by decide))).2
  have h5 := (step 0 6 7 9 (h31 0 6 7 9 (by decide))).1
  have h6 := hstep 8 6 7 9 (h31 8 6 7 9 (by decide))
  have h7 := (step 8 6 7 2 (h31 8 6 7 2 (by decide))).2
  have h8 := (step 3 4 2 8 (h31 3 4 2 8 (by decide))).1
  have h9 := (step 3 4 9 8 (h31 3 4 9 8 (by decide))).1
  have heq : D.Adj 8 9 ↔ D.Adj 9 8 :=
    h6.1.trans h5.symm |>.trans h4.symm |>.trans h1 |>.trans h2 |>.trans h3 |>.trans
      h7.symm |>.trans h8.symm |>.trans h9
  exact iff_not_self (heq.symm.trans h6.2.1)

/-- `orderPI` is not a linear-semiorder (via the 9 parity equivalences of the $\mathbf{3+1}$
rule). -/
theorem not_isLinearSemiorder_orderPI : ¬ IsLinearSemiorder orderPI := by
  intro hlin
  obtain ⟨L, hL, -, h31⟩ := isLinearSemiorder_iff_exists_isLinearExtension_and_rules.mp hlin
  refine orderPI_threePlusOne_parity_contradiction L fun x y z w h ↦ ?_
  have hxw : L.Adj x w ↔ ¬ L.Adj w x :=
    ⟨hL.1.not_adj_symm, hL.1.adj_of_ne_of_not_adj (h.ne_xw isStrictPartialOrder_orderPI).symm⟩
  have hzw : L.Adj z w ↔ ¬ L.Adj w z :=
    ⟨hL.1.not_adj_symm, hL.1.adj_of_ne_of_not_adj (h.ne_zw isStrictPartialOrder_orderPI).symm⟩
  refine ⟨⟨fun hxwf ↦ (h31 h).resolve_left (hxw.mp hxwf), fun hzwf ↦ ?_⟩, hxw, hzw⟩
  exact hL.1.trans (hL.1.trans (hL.le h.adj_xy) (hL.le h.adj_yz)) hzwf

/-- **Erratum counterexample for `algoTwoOrientation`**: `algoTwoOrientation orderPI = none`
even though `orderPI` is a strict partial order (indeed an interval order). -/
theorem algoTwoOrientation_orderPI_eq_none : algoTwoOrientation orderPI = none := by
  by_contra hne
  have hsome : (algoTwoOrientation orderPI).isSome := Option.isSome_iff_ne_none.mpr hne
  obtain ⟨F, hF, -, hno31, hno21⟩ :=
    (algoTwoOrientation_isSome_iff isStrictPartialOrder_orderPI).mp hsome
  refine orderPI_threePlusOne_parity_contradiction F fun x y z w h ↦ ?_
  obtain ⟨hxw_eo, _, hzw_eo⟩ := mem_edgeSetEo_of_isClawWithCenter
    (h.isClawWithCenter_incomparabilityGraph isStrictPartialOrder_orderPI)
  have hxw : F.Adj x w ↔ ¬ F.Adj w x :=
    ⟨hF.isOriented.not_adj_symm, (hF.adj_or_adj_of_mem hxw_eo).resolve_right⟩
  have hzw : F.Adj z w ↔ ¬ F.Adj w z :=
    ⟨hF.isOriented.not_adj_symm, (hF.adj_or_adj_of_mem hzw_eo).resolve_right⟩
  refine ⟨⟨fun hxwf ↦ hzw.mpr fun hwzf ↦ hno31 x y z w ⟨h.adj_xy, h.adj_yz, hwzf, hxwf⟩,
    fun hzwf ↦ hxw.mpr fun hwxf ↦
      hno21 x z w ⟨h.adj_xz isStrictPartialOrder_orderPI, hzwf, hwxf⟩⟩, hxw, hzw⟩

/-- Direct semantic negation of literal Lemma 10 on `orderPI`: no orientation `F` of
`edgeSetEo orderPI` avoids forbidden $\mathbf{2+2}$, $\mathbf{3+1}$, and $\mathbf{2+1}$. -/
theorem not_exists_edgeSetEo_orientation_no_forbidden_orderPI :
    ¬ ∃ F : Digraph (Fin 10),
      IsEdgeSetOrientation F (edgeSetEo orderPI) ∧
        (∀ x y z w : Fin 10, ¬ IsForbiddenTwoPlusTwo orderPI F x y z w) ∧
        (∀ x y z w : Fin 10, ¬ IsForbiddenThreePlusOne orderPI F x y z w) ∧
        (∀ x y z : Fin 10, ¬ IsForbiddenTwoPlusOne orderPI F x y z) := by
  intro h
  have hsome := (algoTwoOrientation_isSome_iff isStrictPartialOrder_orderPI).mpr h
  simp [algoTwoOrientation_orderPI_eq_none] at hsome

private def orderPIDelRank (v x : Fin 10) : ℕ :=
  match v with
  | 0 => match x with
    | 0 => 9 | 1 => 3 | 2 => 4 | 3 => 0 | 4 => 1 | 5 => 5 | 6 => 7 | 7 => 8 | 8 => 6 | 9 => 2
  | 1 => match x with
    | 0 => 0 | 1 => 9 | 2 => 7 | 3 => 2 | 4 => 3 | 5 => 4 | 6 => 5 | 7 => 6 | 8 => 1 | 9 => 8
  | 2 => match x with
    | 0 => 0 | 1 => 4 | 2 => 9 | 3 => 2 | 4 => 3 | 5 => 5 | 6 => 6 | 7 => 7 | 8 => 1 | 9 => 8
  | 3 => match x with
    | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 9 | 4 => 1 | 5 => 4 | 6 => 6 | 7 => 7 | 8 => 5 | 9 => 8
  | 4 => match x with
    | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1 | 4 => 9 | 5 => 4 | 6 => 6 | 7 => 7 | 8 => 5 | 9 => 8
  | 5 => match x with
    | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | 5 => 9 | 6 => 7 | 7 => 8 | 8 => 6 | 9 => 2
  | 6 => match x with
    | 0 => 4 | 1 => 5 | 2 => 6 | 3 => 0 | 4 => 1 | 5 => 2 | 6 => 9 | 7 => 8 | 8 => 7 | 9 => 3
  | 7 => match x with
    | 0 => 4 | 1 => 5 | 2 => 6 | 3 => 0 | 4 => 1 | 5 => 2 | 6 => 8 | 7 => 9 | 8 => 7 | 9 => 3
  | 8 => match x with
    | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 1 | 4 => 2 | 5 => 5 | 6 => 6 | 7 => 7 | 8 => 9 | 9 => 8
  | 9 => match x with
    | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 1 | 4 => 2 | 5 => 5 | 6 => 7 | 7 => 8 | 8 => 6 | 9 => 9

private lemma orderPIDelRank_inj (v : Fin 10) : Injective (orderPIDelRank v) :=
  (by decide : ∀ v x y : Fin 10, orderPIDelRank v x = orderPIDelRank v y → x = y) v

private lemma orderPIDelRank_ext (v x y : Fin 10) (hx : x ≠ v) (hy : y ≠ v)
    (hxy : orderPI.Adj x y) : orderPIDelRank v x < orderPIDelRank v y :=
  (by decide : ∀ v x y : Fin 10, x ≠ v → y ≠ v → orderPIAdjBool x y = true →
    orderPIDelRank v x < orderPIDelRank v y) v x y hx hy ((orderPI_adj_iff_bool x y).mp hxy)

private def checkThreePlusOneChain (x y : Fin 10) : Bool :=
  !orderPIAdjBool x y ||
    (List.finRange 10).all fun z ↦
      !orderPIAdjBool y z ||
        (List.finRange 10).all fun w ↦
          !(!orderPIAdjBool x w && !orderPIAdjBool w x &&
              !orderPIAdjBool w z && !orderPIAdjBool z w) ||
            (List.finRange 10).all fun v ↦
              !(x != v && y != v && z != v && w != v) ||
                (decide (orderPIDelRank v w < orderPIDelRank v x) ||
                  decide (orderPIDelRank v z < orderPIDelRank v w))

private lemma orderPIDelRank_threePlusOne (v x y z w : Fin 10)
    (hx : x ≠ v) (hy : y ≠ v) (hz : z ≠ v) (hw : w ≠ v)
    (hxy : orderPI.Adj x y) (hyz : orderPI.Adj y z)
    (hxw : ¬ orderPI.Adj x w) (hwx : ¬ orderPI.Adj w x)
    (hwz : ¬ orderPI.Adj w z) (hzw : ¬ orderPI.Adj z w) :
    orderPIDelRank v w < orderPIDelRank v x ∨ orderPIDelRank v z < orderPIDelRank v w := by
  have hc := (by decide : ∀ x y : Fin 10, checkThreePlusOneChain x y = true) x y
  simp only [orderPI_adj_iff_bool, Bool.not_eq_true] at hxy hyz hxw hwx hwz hzw
  simp only [checkThreePlusOneChain, hxy, Bool.not_true, Bool.false_or, List.all_eq_true] at hc
  have hc1 := hc z (List.mem_finRange z)
  simp only [hyz, Bool.not_true, Bool.false_or, List.all_eq_true] at hc1
  have hc2 := hc1 w (List.mem_finRange w)
  simp only [hxw, hwx, hwz, hzw, Bool.not_false, Bool.and_self, Bool.not_true, Bool.false_or,
    List.all_eq_true] at hc2
  have hc3 := hc2 v (List.mem_finRange v)
  simp only [bne_iff_ne.mpr hx, bne_iff_ne.mpr hy, bne_iff_ne.mpr hz, bne_iff_ne.mpr hw,
    Bool.and_self, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hc3
  exact hc3

/-- Deleting any single vertex `v : Fin 10` from `orderPI` produces a linear-semiorder. -/
theorem isLinearSemiorder_orderPI_induce_compl (v : Fin 10) :
    IsLinearSemiorder (orderPI.induce ({v}ᶜ : Set (Fin 10))) := by
  let S : Set (Fin 10) := {v}ᶜ
  let L : Digraph S := ⟨fun a b ↦ orderPIDelRank v a.1 < orderPIDelRank v b.1⟩
  have hL_lin : IsStrictLinearOrder L := by
    refine ⟨⟨fun a h ↦ lt_irrefl _ h, fun _ _ _ hab hbc ↦ hab.trans hbc⟩, fun a b hne ↦ ?_⟩
    have hrne : orderPIDelRank v a.1 ≠ orderPIDelRank v b.1 := fun heq ↦
      hne (Subtype.ext (orderPIDelRank_inj v heq))
    exact lt_or_gt_of_ne hrne
  have hL_ext : IsLinearExtension L (orderPI.induce S) :=
    ⟨hL_lin, fun a b hab ↦ orderPIDelRank_ext v a.1 b.1 a.2 b.2 (Digraph.induce_adj.mp hab)⟩
  have hS_int : IsIntervalOrder (orderPI.induce S) := isIntervalOrder_orderPI.induce S
  refine isLinearSemiorder_iff_exists_isLinearExtension_and_rules.mpr ⟨L, hL_ext, ?_, ?_⟩
  · intro x y z w h22
    exact (hS_int.not_isTwoPlusTwo x y z w h22).elim
  · intro x y z w h31
    simp only [isThreePlusOne_iff, areComparable_iff, Digraph.induce_adj, not_or] at h31
    exact orderPIDelRank_threePlusOne v x.1 y.1 z.1 w.1 x.2 y.2 z.2 w.2
      h31.1 h31.2.1 h31.2.2.1.1 h31.2.2.1.2 h31.2.2.2.1 h31.2.2.2.2

/-- Minimality of `orderPI`: every proper induced suborder of `orderPI` is a linear-semiorder. -/
theorem isMinimalForbidden_orderPI :
    ∀ S : Set (Fin 10), S ≠ Set.univ → IsLinearSemiorder (orderPI.induce S) := by
  intro S hS
  have hex : ∃ v : Fin 10, v ∉ S := by
    by_contra hnot
    push Not at hnot
    exact hS (Set.eq_univ_iff_forall.mpr hnot)
  obtain ⟨v, hv⟩ := hex
  let f : S → ({v}ᶜ : Set (Fin 10)) := fun x ↦ ⟨x.1, fun hxv ↦ hv (hxv ▸ x.2)⟩
  have hf : Injective f := fun _ _ h ↦
    Subtype.ext (congrArg (fun a : ({v}ᶜ : Set (Fin 10)) ↦ a.1) h)
  exact (isLinearSemiorder_orderPI_induce_compl v).pullback hf fun _ _ ↦ by
    rw [Digraph.induce_adj, Digraph.induce_adj]

end MinimalIntervalOrderPI

/-! ### 3. Order-Class Separations (Corollary) -/

section ClassSeparations

private lemma chevron_dim2_aux {L₁ L₂ : Digraph (Fin 6)} (hL₁ : IsStrictLinearOrder L₁)
    (hL₂ : IsStrictLinearOrder L₂) (hinf : L₁ ⊓ L₂ = chevronOrder) (h20 : L₁.Adj 2 0) :
    False := by
  have h01 : L₁.Adj 0 1 := hinf ▸ (by simp : chevronOrder.Adj 0 1) |> And.left
  have h04 : L₁.Adj 0 4 := hinf ▸ (by simp : chevronOrder.Adj 0 4) |> And.left
  have h21₁ : L₁.Adj 2 1 := hL₁.trans h20 h01
  have h24₁ : L₁.Adj 2 4 := hL₁.trans h20 h04
  have hn21 : ¬ L₂.Adj 2 1 := fun h ↦ by
    have h' : chevronOrder.Adj 2 1 := hinf ▸ ⟨h21₁, h⟩
    simp at h'
  have hn24 : ¬ L₂.Adj 2 4 := fun h ↦ by
    have h' : chevronOrder.Adj 2 4 := hinf ▸ ⟨h24₁, h⟩
    simp at h'
  have h12₂ : L₂.Adj 1 2 := hL₂.adj_of_ne_of_not_adj (by decide) hn21
  have h42₂ : L₂.Adj 4 2 := hL₂.adj_of_ne_of_not_adj (by decide) hn24
  have h23₂ : L₂.Adj 2 3 := hinf ▸ (by simp : chevronOrder.Adj 2 3) |> And.right
  have h25₂ : L₂.Adj 2 5 := hinf ▸ (by simp : chevronOrder.Adj 2 5) |> And.right
  have h15₂ : L₂.Adj 1 5 := hL₂.trans h12₂ h25₂
  have h43₂ : L₂.Adj 4 3 := hL₂.trans h42₂ h23₂
  have hn15 : ¬ L₁.Adj 1 5 := fun h ↦ by
    have h' : chevronOrder.Adj 1 5 := hinf ▸ ⟨h, h15₂⟩
    simp at h'
  have h51₁ : L₁.Adj 5 1 := hL₁.adj_of_ne_of_not_adj (by decide) hn15
  have h45₁ : L₁.Adj 4 5 := hinf ▸ (by simp : chevronOrder.Adj 4 5) |> And.left
  have h13₁ : L₁.Adj 1 3 := hinf ▸ (by simp : chevronOrder.Adj 1 3) |> And.left
  have h43₁ : L₁.Adj 4 3 := hL₁.trans (hL₁.trans h45₁ h51₁) h13₁
  have h43 : chevronOrder.Adj 4 3 := hinf ▸ ⟨h43₁, h43₂⟩
  simp at h43

/-- The dual-chevron order `chevronOrder` does not have order dimension `≤ 2`. -/
theorem not_isDimensionTwo_chevronOrder : ¬ IsDimensionTwo chevronOrder := by
  rintro ⟨L₁, L₂, hL₁, hL₂, hinf⟩
  have hn02 : ¬ (L₁.Adj 0 2 ∧ L₂.Adj 0 2) := fun h ↦ by
    have h' : chevronOrder.Adj 0 2 := hinf ▸ h
    simp at h'
  rw [not_and_or] at hn02
  rcases hn02 with hn1 | hn2
  · exact chevron_dim2_aux hL₁ hL₂ hinf (hL₁.adj_of_ne_of_not_adj (by decide) hn1)
  · exact chevron_dim2_aux hL₂ hL₁ (by rw [inf_comm]; exact hinf)
      (hL₂.adj_of_ne_of_not_adj (by decide) hn2)

/-- `chevronOrder` is not an interval order (since it contains an induced $\mathbf{2+2}$). -/
theorem not_isIntervalOrder_chevronOrder : ¬ IsIntervalOrder chevronOrder :=
  fun h ↦ h.not_isTwoPlusTwo 1 3 4 5 chevronOrder_isTwoPlusTwo

/-- The 4-element poset $\mathbf{2+2}$ (`0 ≺ 1` and `2 ≺ 3`). -/
def twoPlusTwoOrder : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3)

/-- Adjacency characterization for `twoPlusTwoOrder`. -/
@[simp, grind =] theorem twoPlusTwoOrder_adj (u v : Fin 4) :
    twoPlusTwoOrder.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3) :=
  .rfl

/-- `twoPlusTwoOrder` is a linear-semiorder. -/
theorem isLinearSemiorder_twoPlusTwoOrder : IsLinearSemiorder twoPlusTwoOrder := by
  let L : Digraph (Fin 4) := strictLinearOrderOfLinearOrder (Fin 4)
  let I : IntervalRepr (Fin 4) :=
    IntervalRepr.ofUnitLeft fun v ↦ match v with | 0 => 1 | 1 => 3 | 2 => 0 | 3 => 2
  refine ⟨L, I.toOrder, isStrictLinearOrder_strictLinearOrderOfLinearOrder (Fin 4),
    ⟨I, IntervalRepr.isUnit_ofUnitLeft _, rfl⟩, ?_⟩
  ext u v
  rw [Digraph.inf_adj, strictLinearOrderOfLinearOrder_adj, IntervalRepr.toOrder_adj,
    twoPlusTwoOrder_adj]
  fin_cases u <;> fin_cases v <;> simp [I] <;> norm_num

/-- `twoPlusTwoOrder` is not an interval order. -/
theorem not_isIntervalOrder_twoPlusTwoOrder : ¬ IsIntervalOrder twoPlusTwoOrder := fun h ↦
  h.not_isTwoPlusTwo 0 1 2 3 (by simp [isTwoPlusTwo_iff, areComparable_iff])

/-- **Corollary (Order-Class Separations)**:
1. Interval orders are not a subclass of linear-semiorders (`orderPI`).
2. Linear-semiorders are not a subclass of interval orders (`twoPlusTwoOrder`).
3. Linear-semiorders form a proper subclass of linear-interval orders.
4. Semiorders form a proper subclass of linear-semiorders.
5. Orders of dimension at most `2` form a proper subclass of linear-semiorders. -/
theorem orderClassSeparations.{u} :
    (∃ P : Digraph (Fin 10), IsIntervalOrder P ∧ ¬ IsLinearSemiorder P) ∧
    (∃ P : Digraph (Fin 4), IsLinearSemiorder P ∧ ¬ IsIntervalOrder P) ∧
    ((∀ {V : Type u} {P : Digraph V}, IsLinearSemiorder P → IsLinearIntervalOrder P) ∧
      ∃ P : Digraph (Fin 10), IsLinearIntervalOrder P ∧ ¬ IsLinearSemiorder P) ∧
    ((∀ {V : Type u} {P : Digraph V}, IsSemiorder P → IsLinearSemiorder P) ∧
      ∃ P : Digraph (Fin 6), IsLinearSemiorder P ∧ ¬ IsSemiorder P) ∧
    ((∀ {V : Type u} [Finite V] {P : Digraph V}, IsDimensionTwo P → IsLinearSemiorder P) ∧
      ∃ P : Digraph (Fin 6), IsLinearSemiorder P ∧ ¬ IsDimensionTwo P) :=
  ⟨⟨orderPI, isIntervalOrder_orderPI, not_isLinearSemiorder_orderPI⟩,
   ⟨twoPlusTwoOrder, isLinearSemiorder_twoPlusTwoOrder, not_isIntervalOrder_twoPlusTwoOrder⟩,
   ⟨fun h ↦ h.isLinearIntervalOrder, orderPI, isLinearIntervalOrder_orderPI,
      not_isLinearSemiorder_orderPI⟩,
   ⟨fun h ↦ isLinearSemiorder_of_isSemiorder h, chevronOrder, isLinearSemiorder_chevronOrder,
      not_isSemiorder_chevronOrder⟩,
   ⟨fun h ↦ h.isLinearSemiorder, chevronOrder, isLinearSemiorder_chevronOrder,
      not_isDimensionTwo_chevronOrder⟩⟩

end ClassSeparations

end Papers.arxiv_1907_07845
