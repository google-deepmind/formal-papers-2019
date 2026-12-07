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

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.TransitiveOrientation
public import Mathlib.Basic.Real.Basic

import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Linear-Semiorders and Their Incomparability Graphs: Core Definitions and Preliminaries

Foundational order-theoretic, geometric, and graph-theoretic definitions and preliminary
propositions from Sections 1–5 of Asahi Takaoka, *"Linear-semiorders and their incomparability
graphs"* (`arXiv:1907.07845v2`), formalized under standard Lean axioms:

1. **Strict partial and linear orders**: `IsStrictPartialOrder`, `AreComparable`,
   `IsIncomparableOrEq`, `AreIncomparable`, `IsStrictLinearOrder`, and bridges to `IsStrictOrder`,
   `IsStrictTotalOrder`, `PartialOrder`, and `LinearOrder`.
2. **Interval representations, semiorders, linear-semiorders, and triangle representations**:
   `IntervalRepr`, `IsIntervalOrder`, `IsSemiorder`, `HasProperIntervalRepr`, monotone-threshold
   unit interval synthesis (`exists_unitIntervalRepr_of_monotone_threshold`), the finite
   Bogart–West equivalence (`isSemiorder_iff_hasProperIntervalRepr`,
   `isSemiorder_iff_exists_isUnit_hasDistinctEndpoints`), `IsLinearIntervalOrder`,
   `IsLinearSemiorder`, and `TriangleRepr` (`isLinearSemiorder_iff_exists_triangleRepr`).
3. **Comparability/incomparability graphs, quasi-transitive orientations, and subgraphs**:
   `comparabilityGraph`, `incomparabilityGraph`, `IsEdgeSetOrientation`,
   `IsQuasiTransitiveOrientation`, `isQuasiTransitiveOrientation_iff_p3`,
   `isTransitiveOrientationOf_iff_isQuasiTransitiveOrientation_and_isAcyclic`,
   `card_nonEdge_vertex_pairs`, `IsInducedC4`, `IsClaw`, `IsClawWithCenter`, `IsInducedP3`.
4. **Linear extensions, $\mathbf{2+2}$, $\mathbf{3+1}$, $\mathbf{2+1}$, rules, and forbidden
   configurations**: `IsLinearExtension`, `IsTwoPlusTwo`, `IsThreePlusOne`, `IsTwoPlusOne`,
   `FulfillsTwoPlusTwoRule`, `FulfillsThreePlusOneRule`, `IsForbiddenTwoPlusTwo`,
   `IsForbiddenThreePlusOne`, `IsForbiddenTwoPlusOne`, and their rule/forbidden equivalences.

## Main declarations

- `IsStrictPartialOrder`, `AreComparable`, `AreIncomparable`, `IsStrictLinearOrder`
- `IntervalRepr`, `IsIntervalOrder`, `IsSemiorder`, `HasProperIntervalRepr`,
  `exists_unitIntervalRepr_of_monotone_threshold`, `isSemiorder_iff_hasProperIntervalRepr`,
  `isSemiorder_iff_exists_isUnit_hasDistinctEndpoints`, `IsLinearIntervalOrder`,
  `IsLinearSemiorder`, `TriangleRepr`, `isLinearSemiorder_iff_exists_triangleRepr`
- `comparabilityGraph`, `incomparabilityGraph`, `IsEdgeSetOrientation`,
  `IsQuasiTransitiveOrientation`, `isQuasiTransitiveOrientation_iff_p3`,
  `isTransitiveOrientationOf_iff_isQuasiTransitiveOrientation_and_isAcyclic`,
  `card_nonEdge_vertex_pairs`, `IsInducedC4`, `IsClaw`, `IsClawWithCenter`, `IsInducedP3`
- `IsLinearExtension`, `IsTwoPlusTwo`, `IsThreePlusOne`, `IsTwoPlusOne`,
  `FulfillsTwoPlusTwoRule`, `FulfillsThreePlusOneRule`, `IsForbiddenTwoPlusTwo`,
  `IsForbiddenThreePlusOne`, `IsForbiddenTwoPlusOne`

## Source correspondence

- Section 1 & Section 5: `IsLinearIntervalOrder`, `IsLinearSemiorder`, `TriangleRepr`,
  `isLinearSemiorder_iff_exists_triangleRepr`.
- Section 2: `IsStrictPartialOrder`, `AreComparable`, `AreIncomparable`, `IsStrictLinearOrder`,
  `IntervalRepr`, `IsIntervalOrder`, `IsSemiorder`, `HasProperIntervalRepr`,
  `isSemiorder_iff_hasProperIntervalRepr`, `comparabilityGraph`, `incomparabilityGraph`,
  `IsEdgeSetOrientation`, `IsQuasiTransitiveOrientation`, Proposition 1
  (`instDecidableIsQuasiTransitiveOrientation`, `obtainTransitiveOrientation`,
  `card_nonEdge_vertex_pairs`), `IsInducedC4`, `IsClaw`, `IsClawWithCenter`, `IsInducedP3`.
- Section 3 & Section 4: `IsLinearExtension`, `IsTwoPlusTwo`, `IsThreePlusOne`, `IsTwoPlusOne`,
  `FulfillsTwoPlusTwoRule`, `FulfillsThreePlusOneRule`, `IsForbiddenTwoPlusTwo`,
  `IsForbiddenThreePlusOne`, `IsForbiddenTwoPlusOne`, Proposition 8 (`prop:for 2+2`,
  `IsTwoPlusTwo.isInducedC4_incomparabilityGraph`), Proposition 9 (`prop:for 3+1`,
  `IsThreePlusOne.isClawWithCenter_incomparabilityGraph`).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_1907_07845

/-! ### 1. Strict Partial Orders, Comparability, and Strict Linear Orders -/

section StrictOrders
variable {V : Type*} {P P₁ P₂ L : Digraph V}

/-- A digraph `P` on `V` is a strict partial order if it is irreflexive and transitive. -/
def IsStrictPartialOrder (P : Digraph V) : Prop := P.IsLoopless ∧ P.IsTransitive
/-- Definitional unfolding of `IsStrictPartialOrder`. -/
lemma isStrictPartialOrder_def (P : Digraph V) :
    IsStrictPartialOrder P = (P.IsLoopless ∧ P.IsTransitive) := rfl
/-- Equivalence unfolding `IsStrictPartialOrder`. -/
@[grind =] theorem isStrictPartialOrder_iff :
    IsStrictPartialOrder P ↔ P.IsLoopless ∧ P.IsTransitive := .rfl
/-- A strict partial order is loopless (irreflexive). -/
theorem IsStrictPartialOrder.isLoopless (h : IsStrictPartialOrder P) : P.IsLoopless := h.1
/-- A strict partial order is transitive. -/
theorem IsStrictPartialOrder.isTransitive (h : IsStrictPartialOrder P) : P.IsTransitive := h.2
/-- A strict partial order has no self-loops. -/
theorem IsStrictPartialOrder.not_adj_self (h : IsStrictPartialOrder P) (v : V) : ¬ P.Adj v v :=
  h.1 v
/-- Transitivity of a strict partial order. -/
theorem IsStrictPartialOrder.trans (h : IsStrictPartialOrder P) {u v w : V}
    (huv : P.Adj u v) (hvw : P.Adj v w) : P.Adj u w := h.2 huv hvw
/-- Every strict partial order is acyclic. -/
theorem IsStrictPartialOrder.isAcyclic (h : IsStrictPartialOrder P) : P.IsAcyclic :=
  h.2.isAcyclic_of_isLoopless h.1
/-- Every strict partial order is asymmetric (`IsOriented`). -/
theorem IsStrictPartialOrder.isOriented (h : IsStrictPartialOrder P) : P.IsOriented :=
  h.isAcyclic.isOriented
/-- Distinctness of comparable elements in a strict partial order. -/
theorem IsStrictPartialOrder.ne_of_adj (h : IsStrictPartialOrder P) {u v : V} (huv : P.Adj u v) :
    u ≠ v := h.1.ne_of_adj huv
/-- Asymmetry of adjacency in a strict partial order. -/
theorem IsStrictPartialOrder.not_adj_symm (h : IsStrictPartialOrder P) {u v : V}
    (huv : P.Adj u v) : ¬ P.Adj v u := h.isOriented.not_adj_symm huv
/-- Equivalence between `IsStrictPartialOrder P` and Mathlib's `IsStrictOrder V P.Adj`. -/
theorem isStrictPartialOrder_iff_isStrictOrder : IsStrictPartialOrder P ↔ IsStrictOrder V P.Adj :=
  ⟨fun h ↦ { irrefl := h.1, trans := fun _ _ _ hab hbc ↦ h.2 hab hbc },
    fun h ↦ ⟨h.irrefl, fun _ _ _ hab hbc ↦ h.trans _ _ _ hab hbc⟩⟩
/-- The empty digraph `⊥` is a strict partial order. -/
@[simp] theorem isStrictPartialOrder_bot : IsStrictPartialOrder (⊥ : Digraph V) :=
  ⟨Digraph.isLoopless_bot, Digraph.isTransitive_bot⟩
/-- The intersection `P₁ ⊓ P₂` of two strict partial orders on `V` is a strict partial order. -/
theorem IsStrictPartialOrder.inf (h₁ : IsStrictPartialOrder P₁) (h₂ : IsStrictPartialOrder P₂) :
    IsStrictPartialOrder (P₁ ⊓ P₂) :=
  ⟨h₁.1.anti inf_le_left, fun _ _ _ hab hbc ↦ ⟨h₁.2 hab.1 hbc.1, h₂.2 hab.2 hbc.2⟩⟩
/-- The dual (converse) `P.reverse` of a strict partial order is a strict partial order. -/
theorem IsStrictPartialOrder.reverse (h : IsStrictPartialOrder P) :
    IsStrictPartialOrder P.reverse := ⟨Digraph.isLoopless_reverse_iff.mpr h.1, h.2.reverse⟩
/-- Arc reversal preserves and reflects being a strict partial order. -/
@[simp] theorem isStrictPartialOrder_reverse_iff :
    IsStrictPartialOrder P.reverse ↔ IsStrictPartialOrder P :=
  ⟨fun h ↦ h.reverse, IsStrictPartialOrder.reverse⟩
/-- Every induced subdigraph `P.induce S` of a strict partial order is a strict partial order. -/
theorem IsStrictPartialOrder.induce (h : IsStrictPartialOrder P) (S : Set V) :
    IsStrictPartialOrder (P.induce S) := ⟨h.1.induce S, h.2.induce S⟩

/-- Package a strict partial order `P : Digraph V` as a Mathlib `PartialOrder V`. -/
@[instance_reducible]
def IsStrictPartialOrder.toPartialOrder (h : IsStrictPartialOrder P) : PartialOrder V where
  le u v := u = v ∨ P.Adj u v
  lt := P.Adj
  le_refl _ := .inl rfl
  le_trans _ _ _ hab hbc :=
    hab.elim (fun h1 ↦ h1 ▸ hbc) fun hab ↦ hbc.elim (fun h2 ↦ .inr (h2 ▸ hab)) (.inr ∘ h.trans hab)
  lt_iff_le_not_ge _ _ :=
    ⟨fun hab ↦ ⟨.inr hab, fun hba ↦ hba.elim (fun h1 ↦ h.not_adj_self _ (h1 ▸ hab))
      (h.not_adj_symm hab)⟩,
      fun ⟨h1, h2⟩ ↦ h1.resolve_left fun heq ↦ h2 (.inl heq.symm)⟩
  le_antisymm _ _ hab hba :=
    hab.elim id fun hab ↦ hba.elim Eq.symm fun hba ↦ (h.not_adj_symm hab hba).elim

/-- The strict partial order digraph associated to a `PartialOrder V`. -/
def strictPartialOrderOfPartialOrder (V : Type*) [PartialOrder V] : Digraph V where Adj u v := u < v
/-- Adjacency in `strictPartialOrderOfPartialOrder V` is strict inequality `<`. -/
@[simp, grind =] theorem strictPartialOrderOfPartialOrder_adj [PartialOrder V] (u v : V) :
    (strictPartialOrderOfPartialOrder V).Adj u v ↔ u < v := .rfl
/-- The strict digraph of any `PartialOrder V` satisfies `IsStrictPartialOrder`. -/
theorem isStrictPartialOrder_strictPartialOrderOfPartialOrder (V : Type*) [PartialOrder V] :
    IsStrictPartialOrder (strictPartialOrderOfPartialOrder V) :=
  ⟨fun _ ↦ lt_irrefl _, fun _ _ _ ↦ lt_trans⟩

/-- Two elements `u, v : V` are comparable in `P` if `P.Adj u v` or `P.Adj v u`. -/
def AreComparable (P : Digraph V) (u v : V) : Prop := P.Adj u v ∨ P.Adj v u
/-- Definitional unfolding of `AreComparable`. -/
lemma areComparable_def (P : Digraph V) (u v : V) :
    AreComparable P u v = (P.Adj u v ∨ P.Adj v u) := rfl
/-- Equivalence unfolding `AreComparable`. -/
@[simp, grind =] theorem areComparable_iff {u v : V} :
    AreComparable P u v ↔ P.Adj u v ∨ P.Adj v u := .rfl
/-- Symmetry of comparability. -/
@[symm] theorem AreComparable.symm {u v : V} (h : AreComparable P u v) : AreComparable P v u :=
  Or.symm h
/-- Comparability is symmetric in its vertex arguments. -/
theorem areComparable_comm {u v : V} : AreComparable P u v ↔ AreComparable P v u := or_comm
/-- Comparability is invariant under arc reversal. -/
theorem areComparable_reverse_iff {u v : V} :
    AreComparable P.reverse u v ↔ AreComparable P u v := or_comm
/-- Upward monotonicity of comparability with respect to spanning subdigraph inclusion. -/
theorem AreComparable.mono (hle : P₁ ≤ P₂) {u v : V} (h : AreComparable P₁ u v) :
    AreComparable P₂ u v := h.imp (fun huv ↦ hle huv) (fun hvu ↦ hle hvu)

/-- Two elements `u, v : V` satisfy neither `u \prec v` nor `v \prec u` in `P`. -/
def IsIncomparableOrEq (P : Digraph V) (u v : V) : Prop := ¬ P.Adj u v ∧ ¬ P.Adj v u
/-- Definitional unfolding of `IsIncomparableOrEq`. -/
lemma isIncomparableOrEq_def (P : Digraph V) (u v : V) :
    IsIncomparableOrEq P u v = (¬ P.Adj u v ∧ ¬ P.Adj v u) := rfl
/-- Equivalence unfolding `IsIncomparableOrEq`. -/
@[simp, grind =] theorem isIncomparableOrEq_iff {u v : V} :
    IsIncomparableOrEq P u v ↔ ¬ P.Adj u v ∧ ¬ P.Adj v u := .rfl
/-- `IsIncomparableOrEq P u v` holds if and only if `¬ AreComparable P u v`. -/
theorem isIncomparableOrEq_iff_not_areComparable {u v : V} :
    IsIncomparableOrEq P u v ↔ ¬ AreComparable P u v := not_or.symm

/-- Two distinct elements `u, v : V` are incomparable in `P` ($u \parallel v$ as an undirected edge
of the incomparability graph) if `u ≠ v`, `¬ P.Adj u v`, and `¬ P.Adj v u`. -/
def AreIncomparable (P : Digraph V) (u v : V) : Prop := u ≠ v ∧ ¬ P.Adj u v ∧ ¬ P.Adj v u
/-- Definitional unfolding of `AreIncomparable`. -/
lemma areIncomparable_def (P : Digraph V) (u v : V) :
    AreIncomparable P u v = (u ≠ v ∧ ¬ P.Adj u v ∧ ¬ P.Adj v u) := rfl
/-- Equivalence unfolding `AreIncomparable`. -/
@[simp, grind =] theorem areIncomparable_iff {u v : V} :
    AreIncomparable P u v ↔ u ≠ v ∧ ¬ P.Adj u v ∧ ¬ P.Adj v u := .rfl
/-- `AreIncomparable P u v` holds if and only if `u ≠ v` and `¬ AreComparable P u v`. -/
theorem areIncomparable_iff_ne_and_not_areComparable {u v : V} :
    AreIncomparable P u v ↔ u ≠ v ∧ ¬ AreComparable P u v := by
  rw [areIncomparable_iff, areComparable_iff, not_or]
/-- Symmetry of `AreIncomparable`. -/
@[symm] theorem AreIncomparable.symm {u v : V} (h : AreIncomparable P u v) :
    AreIncomparable P v u := ⟨h.1.symm, h.2.2, h.2.1⟩
/-- `AreIncomparable` is symmetric in its vertex arguments. -/
theorem areIncomparable_comm {u v : V} : AreIncomparable P u v ↔ AreIncomparable P v u :=
  ⟨AreIncomparable.symm, AreIncomparable.symm⟩
/-- `AreIncomparable` is invariant under arc reversal. -/
theorem areIncomparable_reverse_iff {u v : V} :
    AreIncomparable P.reverse u v ↔ AreIncomparable P u v := by
  simp only [areIncomparable_iff, Digraph.reverse_adj, and_congr_right_iff]; intro _; exact and_comm

/-- A digraph `L` on `V` is a strict linear order if it is a strict partial order in which every two
distinct elements are comparable. -/
def IsStrictLinearOrder (L : Digraph V) : Prop :=
  IsStrictPartialOrder L ∧ ∀ ⦃u v : V⦄, u ≠ v → AreComparable L u v
/-- Definitional unfolding of `IsStrictLinearOrder`. -/
lemma isStrictLinearOrder_def (L : Digraph V) :
    IsStrictLinearOrder L =
      (IsStrictPartialOrder L ∧ ∀ ⦃u v : V⦄, u ≠ v → AreComparable L u v) := rfl
/-- Equivalence unfolding `IsStrictLinearOrder`. -/
@[grind =] theorem isStrictLinearOrder_iff :
    IsStrictLinearOrder L ↔
      IsStrictPartialOrder L ∧ ∀ ⦃u v : V⦄, u ≠ v → AreComparable L u v := .rfl
/-- A strict linear order is a strict partial order. -/
theorem IsStrictLinearOrder.isStrictPartialOrder (h : IsStrictLinearOrder L) :
    IsStrictPartialOrder L := h.1
/-- A strict linear order is loopless. -/
theorem IsStrictLinearOrder.isLoopless (h : IsStrictLinearOrder L) : L.IsLoopless := h.1.isLoopless
/-- A strict linear order is transitive. -/
theorem IsStrictLinearOrder.isTransitive (h : IsStrictLinearOrder L) : L.IsTransitive :=
  h.1.isTransitive
/-- A strict linear order is acyclic. -/
theorem IsStrictLinearOrder.isAcyclic (h : IsStrictLinearOrder L) : L.IsAcyclic := h.1.isAcyclic
/-- A strict linear order is asymmetric (`IsOriented`). -/
theorem IsStrictLinearOrder.isOriented (h : IsStrictLinearOrder L) : L.IsOriented := h.1.isOriented
/-- Distinct vertices in a strict linear order are comparable. -/
theorem IsStrictLinearOrder.areComparable_of_ne (h : IsStrictLinearOrder L) {u v : V}
    (hne : u ≠ v) : AreComparable L u v := h.2 hne
/-- Distinct vertices in a strict linear order satisfy `L.Adj u v ∨ L.Adj v u`. -/
theorem IsStrictLinearOrder.adj_or_adj_of_ne (h : IsStrictLinearOrder L) {u v : V} (hne : u ≠ v) :
    L.Adj u v ∨ L.Adj v u := h.2 hne
/-- Transitivity of a strict linear order. -/
theorem IsStrictLinearOrder.trans (h : IsStrictLinearOrder L) {u v w : V}
    (huv : L.Adj u v) (hvw : L.Adj v w) : L.Adj u w := h.1.trans huv hvw
/-- Asymmetry of a strict linear order. -/
theorem IsStrictLinearOrder.not_adj_symm (h : IsStrictLinearOrder L) {u v : V} (huv : L.Adj u v) :
    ¬ L.Adj v u := h.1.not_adj_symm huv
/-- Distinctness of adjacent elements in a strict linear order. -/
theorem IsStrictLinearOrder.ne_of_adj (h : IsStrictLinearOrder L) {u v : V} (huv : L.Adj u v) :
    u ≠ v := h.1.ne_of_adj huv
/-- If `u ≠ v` and `¬ L.Adj u v` in a strict linear order `L`, then `L.Adj v u`. -/
theorem IsStrictLinearOrder.adj_of_ne_of_not_adj (h : IsStrictLinearOrder L) {u v : V}
    (hne : u ≠ v) (hnot : ¬ L.Adj u v) : L.Adj v u := (h.adj_or_adj_of_ne hne).resolve_left hnot
/-- Trichotomy law for a strict linear order `L`. -/
theorem IsStrictLinearOrder.trichotomy (h : IsStrictLinearOrder L) (u v : V) :
    L.Adj u v ∨ u = v ∨ L.Adj v u := by
  rcases eq_or_ne u v with rfl | hne; exacts [.inr (.inl rfl), (h.2 hne).imp id .inr]

/-- Equivalence between `IsStrictLinearOrder L` and Mathlib's `IsStrictTotalOrder V L.Adj`. -/
theorem isStrictLinearOrder_iff_isStrictTotalOrder :
    IsStrictLinearOrder L ↔ IsStrictTotalOrder V L.Adj :=
  ⟨fun h ↦ { toIsStrictOrder := isStrictPartialOrder_iff_isStrictOrder.mp h.1
             trichotomous := fun a b hab hba ↦
               ((h.trichotomy a b).resolve_left hab).resolve_right hba },
    fun h ↦ ⟨isStrictPartialOrder_iff_isStrictOrder.mpr h.toIsStrictOrder, fun u v hne ↦ by
      by_contra hnc; rw [areComparable_iff, not_or] at hnc
      exact hne (h.trichotomous u v hnc.1 hnc.2)⟩⟩

/-- The dual (converse) `L.reverse` of a strict linear order is a strict linear order. -/
theorem IsStrictLinearOrder.reverse (h : IsStrictLinearOrder L) : IsStrictLinearOrder L.reverse :=
  ⟨h.1.reverse, fun _ _ hne ↦ areComparable_reverse_iff.mpr (h.2 hne)⟩
/-- Arc reversal preserves and reflects being a strict linear order. -/
@[simp] theorem isStrictLinearOrder_reverse_iff :
    IsStrictLinearOrder L.reverse ↔ IsStrictLinearOrder L :=
  ⟨fun h ↦ h.reverse, IsStrictLinearOrder.reverse⟩

/-- Package a strict linear order `L : Digraph V` as a Mathlib `LinearOrder V`. -/
@[instance_reducible]
noncomputable def IsStrictLinearOrder.toLinearOrder (h : IsStrictLinearOrder L) :
    LinearOrder V := by
  classical
  let po : PartialOrder V := h.1.toPartialOrder
  exact { po with
    le_total := fun a b ↦ by
      rcases h.trichotomy a b with hab | rfl | hba
      exacts [.inl (.inr hab), .inl (.inl rfl), .inr (.inr hba)]
    toDecidableLE := Classical.decRel _ }

/-- The strict linear order digraph associated to a `LinearOrder V`. -/
def strictLinearOrderOfLinearOrder (V : Type*) [LinearOrder V] : Digraph V where Adj u v := u < v
/-- Adjacency in `strictLinearOrderOfLinearOrder V` is strict inequality `<`. -/
@[simp, grind =] theorem strictLinearOrderOfLinearOrder_adj [LinearOrder V] (u v : V) :
    (strictLinearOrderOfLinearOrder V).Adj u v ↔ u < v := .rfl
/-- The strict digraph of any `LinearOrder V` satisfies `IsStrictLinearOrder`. -/
theorem isStrictLinearOrder_strictLinearOrderOfLinearOrder (V : Type*) [LinearOrder V] :
    IsStrictLinearOrder (strictLinearOrderOfLinearOrder V) :=
  ⟨isStrictPartialOrder_strictPartialOrderOfPartialOrder V, fun _ _ hne ↦ lt_or_gt_of_ne hne⟩

/-- A digraph `L` is a strict linear order on `V` if and only if it is an acyclic orientation of the
complete simple graph `⊤ : SimpleGraph V`. -/
theorem isStrictLinearOrder_iff_isOrientationOf_top_and_isAcyclic :
    IsStrictLinearOrder L ↔ L.IsOrientationOf (⊤ : SimpleGraph V) ∧ L.IsAcyclic := by
  constructor
  · intro h
    refine ⟨⟨h.isOriented, ?_⟩, h.isAcyclic⟩
    ext u v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, SimpleGraph.top_adj, ne_eq,
      and_iff_left_iff_imp]
    exact fun hne ↦ h.adj_or_adj_of_ne hne
  · rintro ⟨hor, hacyc⟩
    have htrans : L.IsTransitive := by
      intro u v w huv hvw
      have huw_ne : (⊤ : SimpleGraph V).Adj u w := by
        rintro rfl; exact hacyc u ((TransGen.single huv).tail hvw)
      rcases hor.adj_or_adj_of_adj huw_ne with huw | hwu
      exacts [huw, (hacyc u (((TransGen.single huv).tail hvw).tail hwu)).elim]
    exact ⟨⟨hor.isLoopless, htrans⟩, fun _ _ hne ↦ hor.adj_or_adj_of_adj hne⟩

end StrictOrders

/-! ### 2. Interval Representations, Semiorders, Linear-Semiorders, and Triangle Representations -/

section IntervalAndTriangleRepresentations
variable {V : Type*} {P S : Digraph V}

/-- A family of closed intervals $\{[l(v), r(v)] \colon v \in V\}$ on the real line. -/
@[ext]
structure IntervalRepr (V : Type*) where
  /-- Left endpoint function $l : V \to \mathbb{R}$. -/
  l : V → ℝ
  /-- Right endpoint function $r : V \to \mathbb{R}$. -/
  r : V → ℝ
  /-- Well-formedness condition $l(v) \le r(v)$ for each $v \in V$. -/
  le : ∀ v : V, l v ≤ r v

namespace IntervalRepr

/-- An interval $I(u) = [l(u), r(u)]$ lies completely to the left of $I(v) = [l(v), r(v)]$
(written $I(u) \ll I(v)$) if $r(u) < l(v)$. -/
def StrictlyLeft (I : IntervalRepr V) (u v : V) : Prop := I.r u < I.l v
/-- Definitional unfolding of `IntervalRepr.StrictlyLeft`. -/
lemma strictlyLeft_def (I : IntervalRepr V) (u v : V) :
    I.StrictlyLeft u v = (I.r u < I.l v) := rfl
/-- Equivalence unfolding `IntervalRepr.StrictlyLeft`. -/
@[simp, grind =] theorem strictlyLeft_iff (I : IntervalRepr V) (u v : V) :
    I.StrictlyLeft u v ↔ I.r u < I.l v := .rfl
/-- The strict partial order on `V` defined by an interval representation `I`. -/
def toOrder (I : IntervalRepr V) : Digraph V where Adj u v := I.r u < I.l v
/-- Definitional unfolding of `IntervalRepr.toOrder`. -/
lemma toOrder_def (I : IntervalRepr V) : I.toOrder = ⟨fun u v ↦ I.r u < I.l v⟩ := rfl
/-- Adjacency in `I.toOrder` is `I.r u < I.l v`. -/
@[simp, grind =] theorem toOrder_adj (I : IntervalRepr V) (u v : V) :
    I.toOrder.Adj u v ↔ I.r u < I.l v := .rfl
/-- The digraph `I.toOrder` of any interval representation `I` is a strict partial order. -/
theorem isStrictPartialOrder_toOrder (I : IntervalRepr V) : IsStrictPartialOrder I.toOrder :=
  ⟨fun v hv ↦ lt_irrefl (I.l v) ((I.le v).trans_lt hv),
    fun _ v _ huv hvw ↦ (huv.trans_le (I.le v)).trans hvw⟩

/-- `I` is an interval representation of a digraph `P` if `I.toOrder = P`. -/
def IsReprOf (I : IntervalRepr V) (P : Digraph V) : Prop := I.toOrder = P
/-- Definitional unfolding of `IntervalRepr.IsReprOf`. -/
lemma isReprOf_def (I : IntervalRepr V) (P : Digraph V) : I.IsReprOf P = (I.toOrder = P) := rfl
/-- Equivalence unfolding `IntervalRepr.IsReprOf`. -/
@[grind =] theorem isReprOf_iff {I : IntervalRepr V} :
    I.IsReprOf P ↔ ∀ u v : V, P.Adj u v ↔ I.r u < I.l v :=
  ⟨fun h u v ↦ by subst h; rfl, fun h ↦ by ext u v; exact (h u v).symm⟩
/-- Pointwise adjacency equivalence for an interval representation `I` of `P`. -/
theorem IsReprOf.adj_iff {I : IntervalRepr V} (h : I.IsReprOf P) {u v : V} :
    P.Adj u v ↔ I.r u < I.l v := isReprOf_iff.mp h u v
/-- Any digraph admitting an interval representation is a strict partial order. -/
theorem IsReprOf.isStrictPartialOrder {I : IntervalRepr V} (h : I.IsReprOf P) :
    IsStrictPartialOrder P := h ▸ I.isStrictPartialOrder_toOrder

/-- An interval representation `I` is unit if every interval has unit length: $r(v) = l(v) + 1$. -/
def IsUnit (I : IntervalRepr V) : Prop := ∀ v : V, I.r v = I.l v + 1
/-- Definitional unfolding of `IntervalRepr.IsUnit`. -/
lemma isUnit_def (I : IntervalRepr V) : I.IsUnit = (∀ v : V, I.r v = I.l v + 1) := rfl
/-- Equivalence unfolding `IntervalRepr.IsUnit`. -/
@[grind =] theorem isUnit_iff {I : IntervalRepr V} : I.IsUnit ↔ ∀ v : V, I.r v = I.l v + 1 := .rfl
/-- Construct a unit `IntervalRepr V` directly from its left-endpoint map `l : V → ℝ`. -/
def ofUnitLeft (l : V → ℝ) : IntervalRepr V where
  l := l
  r v := l v + 1
  le _ := by linarith
@[simp, grind =] theorem ofUnitLeft_l (l : V → ℝ) (v : V) : (ofUnitLeft l).l v = l v := rfl
@[simp, grind =] theorem ofUnitLeft_r (l : V → ℝ) (v : V) : (ofUnitLeft l).r v = l v + 1 := rfl
/-- `IntervalRepr.ofUnitLeft l` is always a unit interval representation. -/
@[simp] theorem isUnit_ofUnitLeft (l : V → ℝ) : (ofUnitLeft l).IsUnit := fun _ ↦ rfl

/-- An interval representation `I` is proper if no interval properly contains another. -/
def IsProper (I : IntervalRepr V) : Prop :=
  ∀ ⦃u v : V⦄, ¬ (I.l u ≤ I.l v ∧ I.r v ≤ I.r u ∧ (I.l u < I.l v ∨ I.r v < I.r u))
/-- Definitional unfolding of `IntervalRepr.IsProper`. -/
lemma isProper_def (I : IntervalRepr V) :
    I.IsProper =
      (∀ ⦃u v : V⦄, ¬ (I.l u ≤ I.l v ∧ I.r v ≤ I.r u ∧ (I.l u < I.l v ∨ I.r v < I.r u))) := rfl
/-- Equivalence unfolding `IntervalRepr.IsProper`. -/
@[grind =] theorem isProper_iff {I : IntervalRepr V} :
    I.IsProper ↔
      ∀ ⦃u v : V⦄, ¬ (I.l u ≤ I.l v ∧ I.r v ≤ I.r u ∧ (I.l u < I.l v ∨ I.r v < I.r u)) := .rfl
/-- In a proper interval representation, `I.l u < I.l v` implies `I.r u < I.r v`. -/
theorem IsProper.lt_right_of_lt_left {I : IntervalRepr V} (h : I.IsProper) {u v : V}
    (hl : I.l u < I.l v) : I.r u < I.r v := by
  by_contra hge; push Not at hge; exact h ⟨hl.le, hge, .inl hl⟩
/-- In a proper interval representation, `I.r u < I.r v` implies `I.l u < I.l v`. -/
theorem IsProper.lt_left_of_lt_right {I : IntervalRepr V} (h : I.IsProper) {u v : V}
    (hr : I.r u < I.r v) : I.l u < I.l v := by
  by_contra hge; push Not at hge; exact h ⟨hge, hr.le, .inr hr⟩
/-- In a proper interval representation, no interval strictly contains another in both endpoints. -/
theorem IsProper.not_strict_contains {I : IntervalRepr V} (h : I.IsProper) {u v : V} :
    ¬ (I.l u < I.l v ∧ I.r v < I.r u) := fun ⟨hl, hr⟩ ↦ h ⟨hl.le, hr.le, .inl hl⟩
/-- Every unit interval representation is proper. -/
theorem IsUnit.isProper {I : IntervalRepr V} (h : I.IsUnit) : I.IsProper := by
  intro u v ⟨hl, hr, hlt⟩; have hu := h u; have hv := h v; rcases hlt with hlt | hlt <;> linarith

/-- An interval representation `I` has pairwise distinct endpoints if no two intervals share a
common left endpoint, right endpoint, or left-with-right endpoint. -/
def HasDistinctEndpoints (I : IntervalRepr V) : Prop :=
  Injective I.l ∧ Injective I.r ∧ ∀ u v : V, I.l u ≠ I.r v
/-- Definitional unfolding of `IntervalRepr.HasDistinctEndpoints`. -/
lemma hasDistinctEndpoints_def (I : IntervalRepr V) :
    I.HasDistinctEndpoints = (Injective I.l ∧ Injective I.r ∧ ∀ u v : V, I.l u ≠ I.r v) := rfl
/-- Equivalence unfolding `IntervalRepr.HasDistinctEndpoints`. -/
@[grind =] theorem hasDistinctEndpoints_iff {I : IntervalRepr V} :
    I.HasDistinctEndpoints ↔ Injective I.l ∧ Injective I.r ∧ ∀ u v : V, I.l u ≠ I.r v := .rfl

end IntervalRepr

/-- A digraph `P` is an interval order if it admits an interval representation. -/
def IsIntervalOrder (P : Digraph V) : Prop := ∃ I : IntervalRepr V, I.IsReprOf P
/-- Definitional unfolding of `IsIntervalOrder`. -/
lemma isIntervalOrder_def (P : Digraph V) :
    IsIntervalOrder P = (∃ I : IntervalRepr V, I.IsReprOf P) := rfl
/-- Equivalence unfolding `IsIntervalOrder`. -/
@[grind =] theorem isIntervalOrder_iff :
    IsIntervalOrder P ↔ ∃ I : IntervalRepr V, I.IsReprOf P := .rfl
/-- Every interval order is a strict partial order. -/
theorem IsIntervalOrder.isStrictPartialOrder (h : IsIntervalOrder P) : IsStrictPartialOrder P := by
  obtain ⟨I, hI⟩ := h; exact hI.isStrictPartialOrder

/-- A digraph `S` is a semiorder if it admits a unit interval representation. -/
def IsSemiorder (S : Digraph V) : Prop := ∃ I : IntervalRepr V, I.IsUnit ∧ I.IsReprOf S
/-- Definitional unfolding of `IsSemiorder`. -/
lemma isSemiorder_def (S : Digraph V) :
    IsSemiorder S = (∃ I : IntervalRepr V, I.IsUnit ∧ I.IsReprOf S) := rfl
/-- Equivalence unfolding `IsSemiorder`. -/
@[grind =] theorem isSemiorder_iff :
    IsSemiorder S ↔ ∃ I : IntervalRepr V, I.IsUnit ∧ I.IsReprOf S := .rfl
/-- Every semiorder is an interval order. -/
theorem IsSemiorder.isIntervalOrder (h : IsSemiorder S) : IsIntervalOrder S := by
  obtain ⟨I, -, hI⟩ := h; exact ⟨I, hI⟩
/-- Every semiorder is a strict partial order. -/
theorem IsSemiorder.isStrictPartialOrder (h : IsSemiorder S) : IsStrictPartialOrder S :=
  h.isIntervalOrder.isStrictPartialOrder

/-- A digraph `S` has a proper interval representation if some proper `I : IntervalRepr V`
represents `S`. -/
def HasProperIntervalRepr (S : Digraph V) : Prop :=
  ∃ I : IntervalRepr V, I.IsProper ∧ I.IsReprOf S
/-- Definitional unfolding of `HasProperIntervalRepr`. -/
lemma hasProperIntervalRepr_def (S : Digraph V) :
    HasProperIntervalRepr S = (∃ I : IntervalRepr V, I.IsProper ∧ I.IsReprOf S) := rfl
/-- Equivalence unfolding `HasProperIntervalRepr`. -/
@[grind =] theorem hasProperIntervalRepr_iff :
    HasProperIntervalRepr S ↔ ∃ I : IntervalRepr V, I.IsProper ∧ I.IsReprOf S := .rfl
/-- Every semiorder has a proper interval representation. -/
theorem IsSemiorder.hasProperIntervalRepr (h : IsSemiorder S) : HasProperIntervalRepr S := by
  obtain ⟨I, hunit, hrepr⟩ := h; exact ⟨I, hunit.isProper, hrepr⟩

/-- Recursive step choosing the next unit-interval left endpoint given previously placed left
endpoints `prev : ℕ → ℝ`, the index `n` of the last placed vertex, and the threshold `c`. -/
private noncomputable def nextUnitLeft (prev : ℕ → ℝ) (n c : ℕ) : ℝ :=
  if c = 0 then (prev n + (prev 0 + 1)) / 2
  else if c ≤ n then (max (prev n) (prev (c - 1) + 1) + (prev c + 1)) / 2
  else prev n + 2

/-- Finite-stage sequence of unit-interval left endpoints associated to a threshold `F : ℕ → ℕ`. -/
private noncomputable def unitLeftSeq (F : ℕ → ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, k => if k ≤ n then unitLeftSeq F n k else nextUnitLeft (unitLeftSeq F n) n (F (n + 1))

/-- Inductive invariant for `unitLeftSeq F n` when `F` is monotone and satisfies `F j ≤ j`. -/
private theorem unitLeftSeq_spec {F : ℕ → ℕ} (hF_le : ∀ j : ℕ, F j ≤ j) (hF_mono : Monotone F)
    (n : ℕ) :
    (∀ a b : ℕ, a < b → b ≤ n → unitLeftSeq F n a < unitLeftSeq F n b) ∧
      (∀ a b : ℕ, a ≤ n → b ≤ n →
        (a < F b → unitLeftSeq F n a + 1 < unitLeftSeq F n b) ∧
          (F b ≤ a → unitLeftSeq F n b < unitLeftSeq F n a + 1)) := by
  induction n with
  | zero =>
    refine ⟨fun a b hab hb ↦ by omega, fun a b ha hb ↦ ?_⟩
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    have hF0 : F 0 = 0 := Nat.eq_zero_of_le_zero (hF_le 0)
    subst ha0 hb0; exact ⟨fun _ ↦ by omega, fun _ ↦ by simp [unitLeftSeq]⟩
  | succ n ih =>
    rcases ih with ⟨hmono, hsep⟩; let prev := unitLeftSeq F n
    have hprev_le : ∀ a b : ℕ, a ≤ b → b ≤ n → prev a ≤ prev b := fun a b hab hb ↦
      (eq_or_lt_of_le hab).elim (fun h ↦ h ▸ le_rfl) (fun hlt ↦ (hmono a b hlt hb).le)
    have hEq_old : ∀ a : ℕ, a ≤ n → unitLeftSeq F (n + 1) a = prev a := fun a ha ↦ by
      simp [unitLeftSeq, ha, prev]
    have hEq_new : unitLeftSeq F (n + 1) (n + 1) = nextUnitLeft prev n (F (n + 1)) := by
      have hnot : ¬ (n + 1 ≤ n) := by omega
      simp [unitLeftSeq, hnot, prev]
    let c := F (n + 1); have hc_le : c ≤ n + 1 := hF_le (n + 1)
    have hFn_le : F n ≤ c := hF_mono (Nat.le_succ n)
    have hnew_gt : prev n < nextUnitLeft prev n c ∧ ∀ a : ℕ, a ≤ n →
        (a < c → prev a + 1 < nextUnitLeft prev n c) ∧
          (c ≤ a → nextUnitLeft prev n c < prev a + 1) := by
      by_cases hc0 : c = 0
      · have h0n : prev n < prev 0 + 1 := (hsep 0 n (Nat.zero_le n) le_rfl).2 (hc0 ▸ hFn_le)
        have hnext : nextUnitLeft prev n c = (prev n + (prev 0 + 1)) / 2 := by
          simp [nextUnitLeft, hc0]
        refine ⟨by linarith, fun a ha ↦ ⟨fun _ ↦ by omega, fun _ ↦ ?_⟩⟩
        have h0a : prev 0 ≤ prev a := hprev_le 0 a (Nat.zero_le a) ha; linarith
      · by_cases hcn : c ≤ n
        · have hnext : nextUnitLeft prev n c =
              (max (prev n) (prev (c - 1) + 1) + (prev c + 1)) / 2 := by
            simp [nextUnitLeft, hc0, hcn]
          have h1 : prev n < prev c + 1 := (hsep c n hcn le_rfl).2 hFn_le
          have h2 : prev (c - 1) < prev c := hmono (c - 1) c (by omega) hcn
          have hmax_lt : max (prev n) (prev (c - 1) + 1) < prev c + 1 := max_lt h1 (by linarith)
          have hle1 : prev n ≤ max (prev n) (prev (c - 1) + 1) := le_max_left _ _
          have hle2 : prev (c - 1) + 1 ≤ max (prev n) (prev (c - 1) + 1) := le_max_right _ _
          refine ⟨by linarith, fun a ha ↦ ⟨fun hlt ↦ ?_, fun hge ↦ ?_⟩⟩
          · have hac : prev a ≤ prev (c - 1) := hprev_le a (c - 1) (by omega) (by omega); linarith
          · have hca : prev c ≤ prev a := hprev_le c a hge ha; linarith
        · have hnext : nextUnitLeft prev n c = prev n + 2 := by simp [nextUnitLeft, hc0, hcn]
          refine ⟨by linarith, fun a ha ↦ ⟨fun _ ↦ ?_, fun _ ↦ by omega⟩⟩
          have han : prev a ≤ prev n := hprev_le a n ha le_rfl; linarith
    refine ⟨fun a b hab hb ↦ ?_, fun a b ha hb ↦ ?_⟩
    · rcases lt_or_eq_of_le hb with hbn | rfl
      · rw [hEq_old a (by omega), hEq_old b (by omega)]; exact hmono a b hab (by omega)
      · rw [hEq_old a (by omega), hEq_new]
        exact (hprev_le a n (by omega) le_rfl).trans_lt hnew_gt.1
    · rcases lt_or_eq_of_le ha with han | rfl
      · rcases lt_or_eq_of_le hb with hbn | rfl
        · rw [hEq_old a (by omega), hEq_old b (by omega)]; exact hsep a b (by omega) (by omega)
        · rw [hEq_old a (by omega), hEq_new]; exact hnew_gt.2 a (by omega)
      · have hFb_le : F b ≤ n + 1 := (hF_le b).trans hb
        refine ⟨fun _ ↦ by omega, fun _ ↦ ?_⟩
        rcases lt_or_eq_of_le hb with hbn | rfl
        · rw [hEq_old b (by omega), hEq_new]
          have hbn_le : prev b ≤ prev n := hprev_le b n (by omega) le_rfl
          have hgt := hnew_gt.1; linarith
        · linarith

/-- **Monotone-threshold unit interval synthesis**: given an indexing `σ : Fin n ≃ V` of a digraph
`S` and a monotone threshold `f : Fin n → ℕ` with `f j ≤ j.1` and
`S.Adj (σ i) (σ j) ↔ i.1 < f j`, there exists a unit interval representation `I` of `S` with
pairwise distinct endpoints and strictly increasing left endpoints along `σ`. -/
theorem exists_unitIntervalRepr_of_monotone_threshold {n : ℕ} (σ : Fin n ≃ V) (f : Fin n → ℕ)
    (hf_le : ∀ j : Fin n, f j ≤ j.1) (hf_mono : ∀ ⦃i j : Fin n⦄, i ≤ j → f i ≤ f j)
    (hS : ∀ i j : Fin n, S.Adj (σ i) (σ j) ↔ i.1 < f j) :
    ∃ I : IntervalRepr V, I.IsUnit ∧ I.HasDistinctEndpoints ∧ I.IsReprOf S ∧
      ∀ ⦃i j : Fin n⦄, i < j → I.l (σ i) < I.l (σ j) := by
  let F : ℕ → ℕ := fun k ↦ if hk : k < n then f ⟨k, hk⟩ else k
  have hF_le : ∀ k : ℕ, F k ≤ k := fun k ↦ by
    dsimp [F]; split_ifs with hk; exacts [hf_le ⟨k, hk⟩, le_rfl]
  have hF_mono : Monotone F := by
    intro a b hab; dsimp [F]; split_ifs with ha hb hb
    exacts [hf_mono (Fin.mk_le_mk.mpr hab), (hf_le ⟨a, ha⟩).trans hab, by omega, hab]
  obtain ⟨hmono, hsep⟩ := unitLeftSeq_spec hF_le hF_mono n; let g := unitLeftSeq F n
  let I : IntervalRepr V := IntervalRepr.ofUnitLeft (fun v ↦ g (σ.symm v).1)
  have hIl : ∀ i : Fin n, I.l (σ i) = g i.1 := fun i ↦ by simp [I]
  have hIr : ∀ i : Fin n, I.r (σ i) = g i.1 + 1 := fun i ↦ by simp [I]
  have hF_fin : ∀ j : Fin n, F j.1 = f j := fun j ↦ by simp [F, j.2]
  have hlt_l : ∀ ⦃i j : Fin n⦄, i < j → I.l (σ i) < I.l (σ j) := fun i j hij ↦ by
    rw [hIl i, hIl j]; exact hmono i.1 j.1 hij (le_of_lt j.2)
  have hinj_l : Injective I.l := by
    intro u v huv; obtain ⟨i, rfl⟩ := σ.surjective u; obtain ⟨j, rfl⟩ := σ.surjective v
    rcases lt_trichotomy i j with hij | rfl | hji
    exacts [(ne_of_lt (hlt_l hij) huv).elim, rfl, (ne_of_gt (hlt_l hji) huv).elim]
  have hinj_r : Injective I.r := fun u v huv ↦ hinj_l (by
    change I.l u + 1 = I.l v + 1 at huv; linarith)
  have hne_lr : ∀ u v : V, I.l u ≠ I.r v := by
    intro u v; obtain ⟨j, rfl⟩ := σ.surjective u; obtain ⟨i, rfl⟩ := σ.surjective v
    rw [hIl j, hIr i]; obtain ⟨h1, h2⟩ := hsep i.1 j.1 (le_of_lt i.2) (le_of_lt j.2)
    rcases lt_or_ge i.1 (F j.1) with hlt | hge; exacts [ne_of_gt (h1 hlt), ne_of_lt (h2 hge)]
  have hrepr : I.IsReprOf S := by
    rw [IntervalRepr.isReprOf_iff]; intro u v
    obtain ⟨i, rfl⟩ := σ.surjective u; obtain ⟨j, rfl⟩ := σ.surjective v
    rw [hS i j, hIr i, hIl j, ← hF_fin j]
    obtain ⟨h1, h2⟩ := hsep i.1 j.1 (le_of_lt i.2) (le_of_lt j.2)
    refine ⟨h1, fun hlt ↦ ?_⟩; by_contra hge; push Not at hge; exact lt_asymm hlt (h2 hge)
  exact ⟨I, IntervalRepr.isUnit_ofUnitLeft _, ⟨hinj_l, hinj_r, hne_lr⟩, hrepr, hlt_l⟩

/-- Given any proper interval representation `I₀` of a digraph `S` on a finite type `V`, there
exists a unit interval representation `I` of `S` with pairwise distinct endpoints. -/
theorem exists_isUnit_hasDistinctEndpoints_of_hasProperIntervalRepr [Finite V]
    (h : HasProperIntervalRepr S) :
    ∃ I : IntervalRepr V, I.IsUnit ∧ I.HasDistinctEndpoints ∧ I.IsReprOf S := by
  classical
  cases nonempty_fintype V; obtain ⟨I₀, hprop, hrepr₀⟩ := h
  let n := Fintype.card V; let e₀ : V ≃ Fin n := Fintype.equivFin V
  let key : V → ℝ ×ₗ (ℝ ×ₗ Fin n) := fun v ↦ toLex (I₀.l v, toLex (I₀.r v, e₀ v))
  have hkey_inj : Injective key := fun u v huv ↦ e₀.injective <|
    congrArg (fun p : ℝ × (ℝ ×ₗ Fin n) ↦ (ofLex p.2).2) (congrArg ofLex huv)
  let linV : LinearOrder V := LinearOrder.lift' key hkey_inj
  let iso : Fin n ≃o V := @Fintype.orderIsoFinOfCardEq V linV _ n rfl
  let σ : Fin n ≃ V := iso.toEquiv
  have hσ_mono : ∀ ⦃i j : Fin n⦄, i ≤ j → I₀.l (σ i) ≤ I₀.l (σ j) ∧ I₀.r (σ i) ≤ I₀.r (σ j) := by
    intro i j hij; rcases lt_or_eq_of_le (iso.monotone hij) with hlt | heq
    · have hlt' : key (σ i) < key (σ j) := hlt
      rcases Prod.Lex.lt_iff.mp hlt' with hll | ⟨hl_eq, hlt₂⟩
      · exact ⟨hll.le, (hprop.lt_right_of_lt_left hll).le⟩
      · rcases Prod.Lex.lt_iff.mp hlt₂ with hrr | ⟨hr_eq, _⟩
        exacts [⟨hl_eq.le, hrr.le⟩, ⟨hl_eq.le, hr_eq.le⟩]
    · have heq' : σ i = σ j := heq; rw [heq']; exact ⟨le_rfl, le_rfl⟩
  let A : Fin n → Finset (Fin n) := fun j ↦
    Finset.univ.filter (fun i : Fin n ↦ I₀.r (σ i) < I₀.l (σ j))
  let f : Fin n → ℕ := fun j ↦ (A j).card
  have hA_lt : ∀ j i : Fin n, i ∈ A j → i < j := by
    intro j i hi; rw [Finset.mem_filter] at hi; by_contra hge; push Not at hge
    linarith [(hσ_mono hge).1, I₀.le (σ i), hi.2]
  have hA_down : ∀ j i k : Fin n, k ∈ A j → i ≤ k → i ∈ A j := by
    intro j i k hk hik; rw [Finset.mem_filter] at hk ⊢
    exact ⟨Finset.mem_univ i, (hσ_mono hik).2.trans_lt hk.2⟩
  have hA_eq_Iio : ∀ j : Fin n, A j = Finset.univ.filter (fun i : Fin n ↦ i.1 < f j) := by
    intro j; by_cases hne : (A j).Nonempty
    · let m : Fin n := (A j).max' hne; have hm_mem : m ∈ A j := Finset.max'_mem (A j) hne
      have hA_Iic : A j = Finset.univ.filter (fun i : Fin n ↦ i ≤ m) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hi ↦ Finset.le_max' (A j) i hi, fun him ↦ hA_down j i m hm_mem him⟩
      have hcard : f j = m.1 + 1 := by
        change (A j).card = m.1 + 1
        have hIic : Finset.univ.filter (fun i : Fin n ↦ i ≤ m) = Finset.Iic m := by ext i; simp
        rw [hA_Iic, hIic, Fin.card_Iic]
      rw [hA_Iic, hcard]; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hf0 : f j = 0 := by change (A j).card = 0; rw [hne, Finset.card_empty]
      rw [hne, hf0]; ext i; simp
  have hf_le : ∀ j : Fin n, f j ≤ j.1 := fun j ↦
    (Finset.card_le_card fun i hi ↦ Finset.mem_Iio.mpr (hA_lt j i hi)).trans_eq (Fin.card_Iio j)
  have hf_mono : ∀ ⦃i j : Fin n⦄, i ≤ j → f i ≤ f j := fun _ _ hj ↦
    Finset.card_le_card fun i hi ↦ by
      rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ i, hi.2.trans_le (hσ_mono hj).1⟩
  have hS : ∀ i j : Fin n, S.Adj (σ i) (σ j) ↔ i.1 < f j := fun i j ↦ by
    have hmem : I₀.r (σ i) < I₀.l (σ j) ↔ i ∈ A j := by simp [A]
    rw [hrepr₀.adj_iff, hmem, hA_eq_Iio j]; simp
  obtain ⟨I, hunit, hdist, hrepr, -⟩ :=
    exists_unitIntervalRepr_of_monotone_threshold σ f hf_le hf_mono hS
  exact ⟨I, hunit, hdist, hrepr⟩

/-- **Bogart–West theorem**: on a finite ground set `V`, a digraph `S` is a semiorder (admits a
unit interval representation) if and only if it admits a proper interval representation. -/
theorem isSemiorder_iff_hasProperIntervalRepr [Finite V] :
    IsSemiorder S ↔ HasProperIntervalRepr S :=
  ⟨IsSemiorder.hasProperIntervalRepr, fun h ↦ by
    obtain ⟨I, hunit, -, hrepr⟩ := exists_isUnit_hasDistinctEndpoints_of_hasProperIntervalRepr h
    exact ⟨I, hunit, hrepr⟩⟩

/-- On a finite ground set `V`, a digraph `S` is a semiorder if and only if it admits a unit
interval representation whose endpoints are all pairwise distinct. -/
theorem isSemiorder_iff_exists_isUnit_hasDistinctEndpoints [Finite V] :
    IsSemiorder S ↔
      ∃ I : IntervalRepr V, I.IsUnit ∧ I.HasDistinctEndpoints ∧ I.IsReprOf S :=
  ⟨fun h ↦ exists_isUnit_hasDistinctEndpoints_of_hasProperIntervalRepr h.hasProperIntervalRepr,
    fun ⟨I, hunit, _, hrepr⟩ ↦ ⟨I, hunit, hrepr⟩⟩

/-- A digraph `P` is a linear-interval order (or up-triangle / PI order) if it is the intersection
`L ⊓ S` of a strict linear order `L` and an interval order `S`. -/
def IsLinearIntervalOrder (P : Digraph V) : Prop :=
  ∃ L S : Digraph V, IsStrictLinearOrder L ∧ IsIntervalOrder S ∧ L ⊓ S = P
/-- Definitional unfolding of `IsLinearIntervalOrder`. -/
lemma isLinearIntervalOrder_def (P : Digraph V) :
    IsLinearIntervalOrder P =
      (∃ L S : Digraph V, IsStrictLinearOrder L ∧ IsIntervalOrder S ∧ L ⊓ S = P) := rfl
/-- Equivalence unfolding `IsLinearIntervalOrder`. -/
@[grind =] theorem isLinearIntervalOrder_iff :
    IsLinearIntervalOrder P ↔
      ∃ L S : Digraph V, IsStrictLinearOrder L ∧ IsIntervalOrder S ∧ L ⊓ S = P := .rfl
/-- Every linear-interval order is a strict partial order. -/
theorem IsLinearIntervalOrder.isStrictPartialOrder (h : IsLinearIntervalOrder P) :
    IsStrictPartialOrder P := by
  obtain ⟨L, S, hL, hS, rfl⟩ := h; exact hL.isStrictPartialOrder.inf hS.isStrictPartialOrder

/-- A digraph `P` is a linear-semiorder if it is the intersection `L ⊓ S` of a strict linear order
`L` and a semiorder `S`. -/
def IsLinearSemiorder (P : Digraph V) : Prop :=
  ∃ L S : Digraph V, IsStrictLinearOrder L ∧ IsSemiorder S ∧ L ⊓ S = P
/-- Definitional unfolding of `IsLinearSemiorder`. -/
lemma isLinearSemiorder_def (P : Digraph V) :
    IsLinearSemiorder P =
      (∃ L S : Digraph V, IsStrictLinearOrder L ∧ IsSemiorder S ∧ L ⊓ S = P) := rfl
/-- Equivalence unfolding `IsLinearSemiorder`. -/
@[grind =] theorem isLinearSemiorder_iff :
    IsLinearSemiorder P ↔
      ∃ L S : Digraph V, IsStrictLinearOrder L ∧ IsSemiorder S ∧ L ⊓ S = P := .rfl
/-- Every linear-semiorder is a linear-interval order. -/
theorem IsLinearSemiorder.isLinearIntervalOrder (h : IsLinearSemiorder P) :
    IsLinearIntervalOrder P := by
  obtain ⟨L, S, hL, hS, hLS⟩ := h; exact ⟨L, S, hL, hS.isIntervalOrder, hLS⟩
/-- Every linear-semiorder is a strict partial order. -/
theorem IsLinearSemiorder.isStrictPartialOrder (h : IsLinearSemiorder P) : IsStrictPartialOrder P :=
  h.isLinearIntervalOrder.isStrictPartialOrder

/-- A triangle representation on `V`, assigning to each `v : V` a point `p v : ℝ` on the upper
horizontal line $L_1$ and a closed interval `[base.l v, base.r v]` on the lower horizontal line
$L_2$. -/
@[ext]
structure TriangleRepr (V : Type*) where
  /-- Point position $p(v) \in \mathbb{R}$ on the upper line $L_1$. -/
  p : V → ℝ
  /-- Base interval $I(v) = [l(v), r(v)]$ on the lower line $L_2$. -/
  base : IntervalRepr V

namespace TriangleRepr
/-- A triangle $T(u)$ lies completely to the left of $T(v)$ ($T(u) \ll T(v)$) if $p(u) < p(v)$ on
$L_1$ and $I(u) \ll I(v)$ ($r(u) < l(v)$) on $L_2$. -/
def StrictlyLeft (T : TriangleRepr V) (u v : V) : Prop :=
  T.p u < T.p v ∧ T.base.r u < T.base.l v
/-- Definitional unfolding of `TriangleRepr.StrictlyLeft`. -/
lemma strictlyLeft_def (T : TriangleRepr V) (u v : V) :
    T.StrictlyLeft u v = (T.p u < T.p v ∧ T.base.r u < T.base.l v) := rfl
/-- Equivalence unfolding `TriangleRepr.StrictlyLeft`. -/
@[simp, grind =] theorem strictlyLeft_iff (T : TriangleRepr V) (u v : V) :
    T.StrictlyLeft u v ↔ T.p u < T.p v ∧ T.base.r u < T.base.l v := .rfl
/-- The strict partial order on `V` defined by a triangle representation `T`. -/
def toOrder (T : TriangleRepr V) : Digraph V where
  Adj u v := T.p u < T.p v ∧ T.base.r u < T.base.l v
/-- Definitional unfolding of `TriangleRepr.toOrder`. -/
lemma toOrder_def (T : TriangleRepr V) :
    T.toOrder = ⟨fun u v ↦ T.p u < T.p v ∧ T.base.r u < T.base.l v⟩ := rfl
/-- Adjacency in `T.toOrder` is `T.p u < T.p v ∧ T.base.r u < T.base.l v`. -/
@[simp, grind =] theorem toOrder_adj (T : TriangleRepr V) (u v : V) :
    T.toOrder.Adj u v ↔ T.p u < T.p v ∧ T.base.r u < T.base.l v := .rfl
/-- `T` is a triangle representation of a digraph `P` if `T.toOrder = P`. -/
def IsReprOf (T : TriangleRepr V) (P : Digraph V) : Prop := T.toOrder = P
/-- Definitional unfolding of `TriangleRepr.IsReprOf`. -/
lemma isReprOf_def (T : TriangleRepr V) (P : Digraph V) : T.IsReprOf P = (T.toOrder = P) := rfl
/-- Equivalence unfolding `TriangleRepr.IsReprOf`. -/
@[grind =] theorem isReprOf_iff {T : TriangleRepr V} :
    T.IsReprOf P ↔ ∀ u v : V, P.Adj u v ↔ T.p u < T.p v ∧ T.base.r u < T.base.l v :=
  ⟨fun h u v ↦ by subst h; rfl, fun h ↦ by ext u v; exact (h u v).symm⟩
/-- A triangle representation `T` is unit if its base interval representation on $L_2$ is unit. -/
def IsUnit (T : TriangleRepr V) : Prop := T.base.IsUnit
/-- A triangle representation `T` is well-formed if all apex points `T.p v` on $L_1$ are distinct,
all base intervals on $L_2$ have unit length, and no two base intervals share a common endpoint. -/
def IsWellFormed (T : TriangleRepr V) : Prop :=
  Injective T.p ∧ T.base.IsUnit ∧ T.base.HasDistinctEndpoints
/-- Definitional unfolding of `TriangleRepr.IsWellFormed`. -/
lemma isWellFormed_def (T : TriangleRepr V) :
    T.IsWellFormed = (Injective T.p ∧ T.base.IsUnit ∧ T.base.HasDistinctEndpoints) := rfl
/-- Equivalence unfolding `TriangleRepr.IsWellFormed`. -/
@[grind =] theorem isWellFormed_iff {T : TriangleRepr V} :
    T.IsWellFormed ↔ Injective T.p ∧ T.base.IsUnit ∧ T.base.HasDistinctEndpoints := .rfl
end TriangleRepr

/-- On a finite ground set `V`, a digraph `P` is a linear-semiorder if and only if it admits a
well-formed unit triangle representation. -/
theorem isLinearSemiorder_iff_exists_triangleRepr [Finite V] :
    IsLinearSemiorder P ↔ ∃ T : TriangleRepr V, T.IsWellFormed ∧ T.toOrder = P := by
  cases nonempty_fintype V; constructor
  · rintro ⟨L, S, hL, hS, rfl⟩
    obtain ⟨I, hunit, hdist, hI⟩ := isSemiorder_iff_exists_isUnit_hasDistinctEndpoints.mp hS
    let linV : LinearOrder V := hL.toLinearOrder
    let iso : V ≃o Fin (Fintype.card V) := (@Fintype.orderIsoFinOfCardEq V linV _ _ rfl).symm
    let p : V → ℝ := fun v ↦ ((iso v).1 : ℝ)
    have hp_inj : Injective p := fun u v huv ↦ iso.injective (Fin.ext (Nat.cast_injective huv))
    have hp_lt : ∀ u v : V, L.Adj u v ↔ p u < p v := fun u v ↦ by
      change @LT.lt V linV.toLT u v ↔ ((iso u).1 : ℝ) < ((iso v).1 : ℝ)
      rw [Nat.cast_lt, ← Fin.lt_def, iso.lt_iff_lt]
    refine ⟨⟨p, I⟩, ⟨hp_inj, hunit, hdist⟩, ?_⟩
    ext u v; simp [TriangleRepr.toOrder_adj, hp_lt, hI.adj_iff]
  · rintro ⟨T, ⟨hp_inj, hunit, _⟩, rfl⟩
    let L : Digraph V := ⟨fun u v ↦ T.p u < T.p v⟩
    have hL : IsStrictLinearOrder L :=
      ⟨⟨fun v hv ↦ lt_irrefl (T.p v) hv, fun _ _ _ huv hvw ↦ huv.trans hvw⟩,
        fun _ _ hne ↦ lt_or_gt_of_ne (hp_inj.ne hne)⟩
    exact ⟨L, T.base.toOrder, hL, ⟨T.base, hunit, rfl⟩, rfl⟩

end IntervalAndTriangleRepresentations

/-! ### 3. Comparability Graphs, Incomparability Graphs, Orientations, and Proposition 1 -/

section GraphsAndOrientations
variable {V : Type*} {P F : Digraph V} {G : SimpleGraph V} {E : Set (Sym2 V)}

/-- The comparability graph of a digraph `P`, in which two distinct vertices `u ≠ v` are adjacent
if and only if they are comparable in `P` (`P.Adj u v ∨ P.Adj v u`). -/
def comparabilityGraph (P : Digraph V) : SimpleGraph V := P.toSimpleGraphInclusive
/-- Definitional unfolding of `comparabilityGraph`. -/
lemma comparabilityGraph_def (P : Digraph V) :
    comparabilityGraph P = P.toSimpleGraphInclusive := rfl
/-- Adjacency in `comparabilityGraph P` holds iff `u ≠ v` and `P.Adj u v ∨ P.Adj v u`. -/
@[simp, grind =] theorem comparabilityGraph_adj (P : Digraph V) (u v : V) :
    (comparabilityGraph P).Adj u v ↔ u ≠ v ∧ (P.Adj u v ∨ P.Adj v u) := .rfl
/-- For a loopless digraph `P`, adjacency in `comparabilityGraph P` coincides with
`AreComparable P u v`. -/
theorem comparabilityGraph_adj_of_isLoopless (h : P.IsLoopless) {u v : V} :
    (comparabilityGraph P).Adj u v ↔ AreComparable P u v :=
  ⟨fun huv ↦ huv.2, fun huv ↦ ⟨huv.elim h.ne_of_adj fun hvu ↦ (h.ne_of_adj hvu).symm, huv⟩⟩
/-- The comparability graph is invariant under arc reversal. -/
@[simp] theorem comparabilityGraph_reverse (P : Digraph V) :
    comparabilityGraph P.reverse = comparabilityGraph P := Digraph.toSimpleGraphInclusive_reverse P
/-- Every strict partial order `P` is a transitive orientation of its comparability graph. -/
theorem IsStrictPartialOrder.isTransitiveOrientationOf_comparabilityGraph
    (h : IsStrictPartialOrder P) : P.IsTransitiveOrientationOf (comparabilityGraph P) :=
  ⟨⟨h.isOriented, rfl⟩, h.isTransitive⟩
/-- Every transitive orientation `F` of `G` is a strict partial order with comparability graph `G`.
-/
theorem isStrictPartialOrder_of_isTransitiveOrientationOf (h : F.IsTransitiveOrientationOf G) :
    IsStrictPartialOrder F ∧ comparabilityGraph F = G :=
  ⟨⟨h.isLoopless, h.isTransitive⟩, h.1.2⟩

/-- The incomparability graph $\overline{G}$ of a digraph `P`, defined as `(comparabilityGraph P)ᶜ`.
-/
def incomparabilityGraph (P : Digraph V) : SimpleGraph V := (comparabilityGraph P)ᶜ
/-- Definitional unfolding of `incomparabilityGraph`. -/
lemma incomparabilityGraph_def (P : Digraph V) :
    incomparabilityGraph P = (comparabilityGraph P)ᶜ := rfl
/-- The incomparability graph of `P` is the complement of the comparability graph of `P`. -/
theorem incomparabilityGraph_eq_compl_comparabilityGraph (P : Digraph V) :
    incomparabilityGraph P = (comparabilityGraph P)ᶜ := rfl
/-- The complement of the incomparability graph of `P` is the comparability graph of `P`. -/
@[simp] theorem compl_incomparabilityGraph (P : Digraph V) :
    (incomparabilityGraph P)ᶜ = comparabilityGraph P := compl_compl (comparabilityGraph P)
/-- Adjacency in `incomparabilityGraph P` holds iff `u ≠ v`, `¬ P.Adj u v`, and `¬ P.Adj v u`. -/
@[simp, grind =] theorem incomparabilityGraph_adj (P : Digraph V) (u v : V) :
    (incomparabilityGraph P).Adj u v ↔ u ≠ v ∧ ¬ P.Adj u v ∧ ¬ P.Adj v u := by
  simp only [incomparabilityGraph, SimpleGraph.compl_adj, comparabilityGraph_adj, not_and, not_or]
  exact and_congr_right fun hne ↦ ⟨fun h ↦ h hne, fun h _ ↦ h⟩
/-- Adjacency in `incomparabilityGraph P` coincides with `AreIncomparable P u v`. -/
theorem incomparabilityGraph_adj_iff_areIncomparable (P : Digraph V) (u v : V) :
    (incomparabilityGraph P).Adj u v ↔ AreIncomparable P u v := incomparabilityGraph_adj P u v
/-- For distinct vertices `u ≠ v`, `¬ (incomparabilityGraph P).Adj u v` holds iff `u` and `v` are
comparable in `P`. -/
theorem not_incomparabilityGraph_adj_iff_areComparable {u v : V} (hne : u ≠ v) :
    ¬ (incomparabilityGraph P).Adj u v ↔ AreComparable P u v := by
  rw [incomparabilityGraph_adj_iff_areIncomparable, areIncomparable_iff_ne_and_not_areComparable,
    not_and, not_not]
  exact ⟨fun h ↦ h hne, fun h _ ↦ h⟩
/-- The incomparability graph is invariant under arc reversal. -/
@[simp] theorem incomparabilityGraph_reverse (P : Digraph V) :
    incomparabilityGraph P.reverse = incomparabilityGraph P := by
  rw [incomparabilityGraph_def, comparabilityGraph_reverse, incomparabilityGraph_def]

/-- A digraph `F` is an orientation of a set of undirected edges `E : Set (Sym2 V)` if `F` is
asymmetric (`IsOriented`) and its underlying unordered pairs are precisely the elements of `E`. -/
def IsEdgeSetOrientation (F : Digraph V) (E : Set (Sym2 V)) : Prop :=
  F.IsOriented ∧ ∀ ⦃u v : V⦄, s(u, v) ∈ E ↔ (F.Adj u v ∨ F.Adj v u)
/-- Definitional unfolding of `IsEdgeSetOrientation`. -/
lemma isEdgeSetOrientation_def (F : Digraph V) (E : Set (Sym2 V)) :
    IsEdgeSetOrientation F E =
      (F.IsOriented ∧ ∀ ⦃u v : V⦄, s(u, v) ∈ E ↔ (F.Adj u v ∨ F.Adj v u)) := rfl
/-- Equivalence unfolding `IsEdgeSetOrientation`. -/
@[grind =] theorem isEdgeSetOrientation_iff :
    IsEdgeSetOrientation F E ↔
      F.IsOriented ∧ ∀ ⦃u v : V⦄, s(u, v) ∈ E ↔ (F.Adj u v ∨ F.Adj v u) := .rfl
/-- An edge-set orientation is asymmetric (`IsOriented`). -/
theorem IsEdgeSetOrientation.isOriented (h : IsEdgeSetOrientation F E) : F.IsOriented := h.1
/-- An edge-set orientation is loopless (`IsLoopless`). -/
theorem IsEdgeSetOrientation.isLoopless (h : IsEdgeSetOrientation F E) : F.IsLoopless :=
  h.1.isLoopless
/-- Every arc of an orientation of `E` lies over an undirected edge in `E`. -/
theorem IsEdgeSetOrientation.mem_of_adj (h : IsEdgeSetOrientation F E) {u v : V} (huv : F.Adj u v) :
    s(u, v) ∈ E := (h.2).mpr (.inl huv)
/-- Every undirected edge in `E` is oriented in at least one direction by `F`. -/
theorem IsEdgeSetOrientation.adj_or_adj_of_mem (h : IsEdgeSetOrientation F E) {u v : V}
    (huv : s(u, v) ∈ E) : F.Adj u v ∨ F.Adj v u := (h.2).mp huv

/-- An orientation of the full edge set `G.edgeSet` of a simple graph `G` is equivalent to
`F.IsOrientationOf G`. -/
theorem isEdgeSetOrientation_edgeSet_iff :
    IsEdgeSetOrientation F G.edgeSet ↔ F.IsOrientationOf G := by
  rw [isEdgeSetOrientation_iff, Digraph.isOrientationOf_iff]
  refine and_congr_right fun hor ↦ ?_
  have hloop : F.IsLoopless := hor.isLoopless
  constructor
  · intro h; ext u v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, ← h]
    exact ⟨fun ⟨_, hm⟩ ↦ hm, fun hm ↦ ⟨G.ne_of_adj hm, hm⟩⟩
  · rintro rfl u v
    simp only [SimpleGraph.mem_edgeSet, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.elim hloop.ne_of_adj fun hvu ↦ (hloop.ne_of_adj hvu).symm, h⟩⟩

/-- If `E ⊆ (incomparabilityGraph P).edgeSet` and `F` is an orientation of `E`, then every arc of
`F` joins incomparable elements of `P`. -/
theorem IsEdgeSetOrientation.disjoint_of_subset_incomparabilityGraph
    (hE : E ⊆ (incomparabilityGraph P).edgeSet) (hF : IsEdgeSetOrientation F E) {u v : V}
    (huv : F.Adj u v) : AreIncomparable P u v :=
  (incomparabilityGraph_adj P u v).mp (hE (hF.mem_of_adj huv))

/-- A digraph `F` is a quasi-transitive orientation of a simple graph `G` if `F` is an orientation
of `G` and for any three vertices `u, v, w`, `F.Adj u v` and `F.Adj v w` imply `G.Adj u w`. -/
def IsQuasiTransitiveOrientation (F : Digraph V) (G : SimpleGraph V) : Prop :=
  F.IsOrientationOf G ∧ ∀ ⦃u v w : V⦄, F.Adj u v → F.Adj v w → G.Adj u w
/-- Definitional unfolding of `IsQuasiTransitiveOrientation`. -/
lemma isQuasiTransitiveOrientation_def (F : Digraph V) (G : SimpleGraph V) :
    IsQuasiTransitiveOrientation F G =
      (F.IsOrientationOf G ∧ ∀ ⦃u v w : V⦄, F.Adj u v → F.Adj v w → G.Adj u w) := rfl
/-- Equivalence unfolding `IsQuasiTransitiveOrientation`. -/
@[grind =] theorem isQuasiTransitiveOrientation_iff :
    IsQuasiTransitiveOrientation F G ↔
      F.IsOrientationOf G ∧ ∀ ⦃u v w : V⦄, F.Adj u v → F.Adj v w → G.Adj u w := .rfl

/-- Characterization of quasi-transitive orientations via induced $P_3$ triples. -/
theorem isQuasiTransitiveOrientation_iff_p3 :
    IsQuasiTransitiveOrientation F G ↔
      F.IsOrientationOf G ∧
        ∀ ⦃u v w : V⦄, G.Adj u v → G.Adj v w → ¬ G.Adj u w →
          (F.Adj u v ∧ F.Adj w v) ∨ (F.Adj v u ∧ F.Adj v w) := by
  refine and_congr_right fun hor ↦ ⟨fun hqt u v w huv hvw huw ↦ ?_, fun hp3 u v w huv hvw ↦ ?_⟩
  · rcases hor.adj_or_adj_of_adj huv with hfuv | hfvu <;>
      rcases hor.adj_or_adj_of_adj hvw with hfvw | hfwv
    exacts [(huw (hqt hfuv hfvw)).elim, .inl ⟨hfuv, hfwv⟩, .inr ⟨hfvu, hfvw⟩,
      (huw (hqt hfwv hfvu).symm).elim]
  · by_contra huw
    rcases hp3 (hor.adj_of_adj huv) (hor.adj_of_adj hvw) huw with ⟨_, hfwv⟩ | ⟨hfvu, _⟩
    exacts [hor.isOriented.not_adj_symm hvw hfwv, hor.isOriented.not_adj_symm huv hfvu]

/-- A digraph `F` is a transitive orientation of `G` if and only if `F` is a quasi-transitive
orientation of `G` and `F` is acyclic. -/
theorem isTransitiveOrientationOf_iff_isQuasiTransitiveOrientation_and_isAcyclic :
    F.IsTransitiveOrientationOf G ↔ IsQuasiTransitiveOrientation F G ∧ F.IsAcyclic := by
  refine ⟨fun h ↦ ⟨⟨h.1, fun _ _ _ huv hvw ↦ h.1.adj_of_adj (h.2 huv hvw)⟩, h.isAcyclic⟩, ?_⟩
  rintro ⟨⟨hor, hqt⟩, hacyc⟩
  refine ⟨hor, fun u v w huv hvw ↦ ?_⟩
  rcases hor.adj_or_adj_of_adj (hqt huv hvw) with huw | hwu
  exacts [huw, (hacyc u (((TransGen.single huv).tail hvw).tail hwu)).elim]

/-- Decidability of `IsQuasiTransitiveOrientation` on a finite vertex type. -/
instance instDecidableIsQuasiTransitiveOrientation [Fintype V] [DecidableEq V] (F : Digraph V)
    [DecidableRel F.Adj] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Decidable (IsQuasiTransitiveOrientation F G) := by
  refine decidable_of_iff
    (((∀ u v : V, F.Adj u v → ¬ F.Adj v u) ∧
      ∀ u v : V, u ≠ v ∧ (F.Adj u v ∨ F.Adj v u) ↔ G.Adj u v) ∧
      ∀ u v w : V, F.Adj u v → F.Adj v w → G.Adj u w) ?_
  rw [isQuasiTransitiveOrientation_iff, Digraph.isOrientationOf_iff, Digraph.isOriented_iff,
    SimpleGraph.ext_iff, funext_iff]
  simp [funext_iff, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
/-- Extraction of a transitive orientation of a comparability graph `G`. -/
noncomputable def obtainTransitiveOrientation (hG : G.IsComparabilityGraph) :
    G.TransitiveOrientation := Classical.choice hG
/-- `obtainTransitiveOrientation hG` is a transitive orientation of `G`. -/
theorem isTransitiveOrientationOf_obtainTransitiveOrientation (hG : G.IsComparabilityGraph) :
    (obtainTransitiveOrientation hG).toDigraph.IsTransitiveOrientationOf G :=
  (obtainTransitiveOrientation hG).isTransitiveOrientationOf
/-- The number of non-edge / vertex test pairs `(e, v) ∈ E(Gᶜ) × V` equals $n \bar{m}$. -/
theorem card_nonEdge_vertex_pairs [Fintype V] (G : SimpleGraph V) [DecidableRel Gᶜ.Adj] :
    Nat.card (Gᶜ.edgeSet × V) = Fintype.card V * Gᶜ.edgeFinset.card := by
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := V), mul_comm]
  congr 1; rw [← SimpleGraph.coe_edgeFinset Gᶜ, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- Four vertices `(v₀, v₁, v₂, v₃)` form an induced cycle of length 4 ($C_4$) in `G`. -/
def IsInducedC4 (G : SimpleGraph V) (v₀ v₁ v₂ v₃ : V) : Prop :=
  v₀ ≠ v₂ ∧ v₁ ≠ v₃ ∧
    G.Adj v₀ v₁ ∧ G.Adj v₁ v₂ ∧ G.Adj v₂ v₃ ∧ G.Adj v₃ v₀ ∧ ¬ G.Adj v₀ v₂ ∧ ¬ G.Adj v₁ v₃
/-- Definitional unfolding of `IsInducedC4`. -/
lemma isInducedC4_def (G : SimpleGraph V) (v₀ v₁ v₂ v₃ : V) :
    IsInducedC4 G v₀ v₁ v₂ v₃ = (v₀ ≠ v₂ ∧ v₁ ≠ v₃ ∧ G.Adj v₀ v₁ ∧ G.Adj v₁ v₂ ∧ G.Adj v₂ v₃ ∧
      G.Adj v₃ v₀ ∧ ¬ G.Adj v₀ v₂ ∧ ¬ G.Adj v₁ v₃) := rfl
/-- Equivalence unfolding `IsInducedC4`. -/
@[grind =] theorem isInducedC4_iff {v₀ v₁ v₂ v₃ : V} :
    IsInducedC4 G v₀ v₁ v₂ v₃ ↔ v₀ ≠ v₂ ∧ v₁ ≠ v₃ ∧ G.Adj v₀ v₁ ∧ G.Adj v₁ v₂ ∧ G.Adj v₂ v₃ ∧
      G.Adj v₃ v₀ ∧ ¬ G.Adj v₀ v₂ ∧ ¬ G.Adj v₁ v₃ := .rfl

namespace IsInducedC4
variable {v₀ v₁ v₂ v₃ : V}
/-- The four vertices of an induced $C_4$ are pairwise distinct. -/
theorem nodup (h : IsInducedC4 G v₀ v₁ v₂ v₃) : [v₀, v₁, v₂, v₃].Nodup := by
  rcases h with ⟨h02, h13, h01, h12, h23, h30, _, _⟩
  simp [h01.ne, h02, h30.ne.symm, h12.ne, h13, h23.ne]
/-- Cyclic rotation of an induced $C_4$. -/
theorem rotate (h : IsInducedC4 G v₀ v₁ v₂ v₃) : IsInducedC4 G v₁ v₂ v₃ v₀ := by
  rcases h with ⟨h02, h13, h01, h12, h23, h30, hn02, hn13⟩
  exact ⟨h13, h02.symm, h12, h23, h30, h01, hn13, fun h20 ↦ hn02 h20.symm⟩
/-- Reversal of an induced $C_4$ fixing `v₀`. -/
theorem symm (h : IsInducedC4 G v₀ v₁ v₂ v₃) : IsInducedC4 G v₀ v₃ v₂ v₁ := by
  rcases h with ⟨h02, h13, h01, h12, h23, h30, hn02, hn13⟩
  exact ⟨h02, h13.symm, h30.symm, h23.symm, h12.symm, h01.symm, hn02, fun h31 ↦ hn13 h31.symm⟩
/-- In the complement graph `Gᶜ`, the diagonals `v₀v₂` and `v₁v₃` of an induced $C_4$ are edges. -/
theorem compl_adj_diagonals (h : IsInducedC4 G v₀ v₁ v₂ v₃) : Gᶜ.Adj v₀ v₂ ∧ Gᶜ.Adj v₁ v₃ :=
  ⟨⟨h.1, h.2.2.2.2.2.2.1⟩, ⟨h.2.1, h.2.2.2.2.2.2.2⟩⟩
end IsInducedC4

/-- Four vertices `v₀, v₁, v₂, v₃` form a claw ($K_{1,3}$) in `G` with center `v₀` and leaves
`v₁, v₂, v₃`. -/
def IsClaw (G : SimpleGraph V) (v₀ v₁ v₂ v₃ : V) : Prop :=
  v₁ ≠ v₂ ∧ v₂ ≠ v₃ ∧ v₃ ≠ v₁ ∧
    G.Adj v₀ v₁ ∧ G.Adj v₀ v₂ ∧ G.Adj v₀ v₃ ∧ ¬ G.Adj v₁ v₂ ∧ ¬ G.Adj v₂ v₃ ∧ ¬ G.Adj v₃ v₁
/-- Definitional unfolding of `IsClaw`. -/
lemma isClaw_def (G : SimpleGraph V) (v₀ v₁ v₂ v₃ : V) :
    IsClaw G v₀ v₁ v₂ v₃ = (v₁ ≠ v₂ ∧ v₂ ≠ v₃ ∧ v₃ ≠ v₁ ∧ G.Adj v₀ v₁ ∧ G.Adj v₀ v₂ ∧
      G.Adj v₀ v₃ ∧ ¬ G.Adj v₁ v₂ ∧ ¬ G.Adj v₂ v₃ ∧ ¬ G.Adj v₃ v₁) := rfl
/-- Equivalence unfolding `IsClaw`. -/
@[grind =] theorem isClaw_iff {v₀ v₁ v₂ v₃ : V} :
    IsClaw G v₀ v₁ v₂ v₃ ↔ v₁ ≠ v₂ ∧ v₂ ≠ v₃ ∧ v₃ ≠ v₁ ∧ G.Adj v₀ v₁ ∧ G.Adj v₀ v₂ ∧
      G.Adj v₀ v₃ ∧ ¬ G.Adj v₁ v₂ ∧ ¬ G.Adj v₂ v₃ ∧ ¬ G.Adj v₃ v₁ := .rfl

/-- Four vertices induce a claw ($K_{1,3}$) in `G` with center `w` and leaves `x, y, z`. -/
def IsClawWithCenter (G : SimpleGraph V) (w x y z : V) : Prop :=
  x ≠ y ∧ y ≠ z ∧ z ≠ x ∧
    G.Adj x w ∧ G.Adj y w ∧ G.Adj z w ∧ ¬ G.Adj x y ∧ ¬ G.Adj y z ∧ ¬ G.Adj z x
/-- Definitional unfolding of `IsClawWithCenter`. -/
lemma isClawWithCenter_def (G : SimpleGraph V) (w x y z : V) :
    IsClawWithCenter G w x y z = (x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ G.Adj x w ∧ G.Adj y w ∧ G.Adj z w ∧
      ¬ G.Adj x y ∧ ¬ G.Adj y z ∧ ¬ G.Adj z x) := rfl
/-- Equivalence unfolding `IsClawWithCenter`. -/
@[grind =] theorem isClawWithCenter_iff {w x y z : V} :
    IsClawWithCenter G w x y z ↔ x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ G.Adj x w ∧ G.Adj y w ∧ G.Adj z w ∧
      ¬ G.Adj x y ∧ ¬ G.Adj y z ∧ ¬ G.Adj z x := .rfl
/-- `IsClawWithCenter G w x y z` is equivalent to `IsClaw G w x y z`. -/
theorem isClawWithCenter_iff_isClaw {w x y z : V} :
    IsClawWithCenter G w x y z ↔ IsClaw G w x y z := by
  simp only [isClawWithCenter_iff, isClaw_iff, SimpleGraph.adj_comm (u := w)]

namespace IsClawWithCenter
variable {w x y z : V}
/-- The four vertices of a claw are pairwise distinct. -/
theorem nodup (h : IsClawWithCenter G w x y z) : [w, x, y, z].Nodup := by
  rcases h with ⟨hxy, hyz, hzx, hxw, hyw, hzw, _, _, _⟩
  simp [hxw.ne.symm, hyw.ne.symm, hzw.ne.symm, hxy, hzx.symm, hyz]
/-- Cyclic permutation of the three leaves of a claw. -/
theorem rotate_leaves (h : IsClawWithCenter G w x y z) : IsClawWithCenter G w y z x := by
  rcases h with ⟨hxy, hyz, hzx, hxw, hyw, hzw, hnxy, hnyz, hnzx⟩
  exact ⟨hyz, hzx, hxy, hyw, hzw, hxw, hnyz, hnzx, hnxy⟩
/-- Swapping the first two leaves of a claw. -/
theorem swap_xy (h : IsClawWithCenter G w x y z) : IsClawWithCenter G w y x z := by
  rcases h with ⟨hxy, hyz, hzx, hxw, hyw, hzw, hnxy, hnyz, hnzx⟩
  exact ⟨hxy.symm, hzx.symm, hyz.symm, hyw, hxw, hzw, fun h ↦ hnxy h.symm, fun h ↦ hnzx h.symm,
    fun h ↦ hnyz h.symm⟩
/-- In the complement graph `Gᶜ`, the three leaves `x, y, z` of a claw of `G` form a triangle. -/
theorem compl_adj_leaves (h : IsClawWithCenter G w x y z) :
    Gᶜ.Adj x y ∧ Gᶜ.Adj y z ∧ Gᶜ.Adj z x := by
  rcases h with ⟨hxy, hyz, hzx, _, _, _, hnxy, hnyz, hnzx⟩
  exact ⟨⟨hxy, hnxy⟩, ⟨hyz, hnyz⟩, ⟨hzx, hnzx⟩⟩
end IsClawWithCenter

/-- Three vertices `(v₀, v₁, v₂)` form an induced path of length 2 ($P_3$) in `G`. -/
def IsInducedP3 (G : SimpleGraph V) (v₀ v₁ v₂ : V) : Prop :=
  v₀ ≠ v₂ ∧ G.Adj v₀ v₁ ∧ G.Adj v₁ v₂ ∧ ¬ G.Adj v₀ v₂
/-- Definitional unfolding of `IsInducedP3`. -/
lemma isInducedP3_def (G : SimpleGraph V) (v₀ v₁ v₂ : V) :
    IsInducedP3 G v₀ v₁ v₂ = (v₀ ≠ v₂ ∧ G.Adj v₀ v₁ ∧ G.Adj v₁ v₂ ∧ ¬ G.Adj v₀ v₂) := rfl
/-- Equivalence unfolding `IsInducedP3`. -/
@[grind =] theorem isInducedP3_iff {v₀ v₁ v₂ : V} :
    IsInducedP3 G v₀ v₁ v₂ ↔ v₀ ≠ v₂ ∧ G.Adj v₀ v₁ ∧ G.Adj v₁ v₂ ∧ ¬ G.Adj v₀ v₂ := .rfl
/-- The three vertices of an induced $P_3$ are pairwise distinct. -/
theorem IsInducedP3.nodup {v₀ v₁ v₂ : V} (h : IsInducedP3 G v₀ v₁ v₂) : [v₀, v₁, v₂].Nodup := by
  rcases h with ⟨h02, h01, h12, _⟩; simp [h01.ne, h02, h12.ne]
/-- Reversal of an induced $P_3$. -/
@[symm] theorem IsInducedP3.symm {v₀ v₁ v₂ : V} (h : IsInducedP3 G v₀ v₁ v₂) :
    IsInducedP3 G v₂ v₁ v₀ :=
  ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, fun h20 ↦ h.2.2.2 h20.symm⟩

end GraphsAndOrientations

/-! ### 4. Linear Extensions, $\mathbf{2+2}$, $\mathbf{3+1}$, $\mathbf{2+1}$, Rules, and Forbidden
Configurations -/

section LinearExtensionsAndForbiddenConfigs
variable {V : Type*} {P P₁ P₂ L S F F₁ F₂ D : Digraph V} {E : Set (Sym2 V)}

/-- A digraph `L` on `V` is a linear extension of `P` if `L` is a strict linear order and `P ≤ L`.
-/
def IsLinearExtension (L P : Digraph V) : Prop := IsStrictLinearOrder L ∧ P ≤ L
/-- Definitional unfolding of `IsLinearExtension`. -/
lemma isLinearExtension_def (L P : Digraph V) :
    IsLinearExtension L P = (IsStrictLinearOrder L ∧ P ≤ L) := rfl
/-- Equivalence unfolding `IsLinearExtension`. -/
@[grind =] theorem isLinearExtension_iff :
    IsLinearExtension L P ↔ IsStrictLinearOrder L ∧ P ≤ L := .rfl
/-- A linear extension is a strict linear order. -/
theorem IsLinearExtension.isStrictLinearOrder (h : IsLinearExtension L P) :
    IsStrictLinearOrder L := h.1
/-- A linear extension `L` of `P` contains every arc of `P`. -/
theorem IsLinearExtension.le (h : IsLinearExtension L P) : P ≤ L := h.2
/-- Monotonicity of arc inclusion `P.Adj u v → L.Adj u v` for a linear extension `L` of `P`. -/
theorem IsLinearExtension.adj_of_adj (h : IsLinearExtension L P) {u v : V} (huv : P.Adj u v) :
    L.Adj u v := h.2 huv
/-- If `L` is a linear extension of `P₁` and `P₂ ≤ P₁`, then `L` is a linear extension of `P₂`. -/
theorem IsLinearExtension.of_le (h : IsLinearExtension L P₁) (hle : P₂ ≤ P₁) :
    IsLinearExtension L P₂ := ⟨h.1, hle.trans h.2⟩
/-- Every acyclic digraph `D` on `V` admits a linear extension `L`. -/
theorem Digraph.IsAcyclic.exists_isLinearExtension (h : D.IsAcyclic) :
    ∃ L : Digraph V, IsLinearExtension L D := by
  obtain ⟨lin, hlin⟩ := Digraph.isAcyclic_iff_exists_linearOrder.mp h
  exact ⟨@strictLinearOrderOfLinearOrder V lin,
    @isStrictLinearOrder_strictLinearOrderOfLinearOrder V lin, fun _ _ huv ↦ hlin huv⟩
/-- If `L ⊓ S = P` and `IsStrictLinearOrder L`, then `L` is a linear extension of `P`. -/
theorem IsStrictLinearOrder.isLinearExtension_of_inf_eq (hL : IsStrictLinearOrder L)
    (h : L ⊓ S = P) : IsLinearExtension L P := ⟨hL, h ▸ inf_le_left⟩

/-- If `P` is a strict partial order and `F` is an orientation of `incomparabilityGraph P`, then
`P ⊔ F` is an orientation of the complete graph `⊤ : SimpleGraph V`, and `P ⊓ F = ⊥`. -/
theorem isOrientationOf_top_sup_of_isOrientationOf_incomparabilityGraph
    (hP : IsStrictPartialOrder P) (hF : F.IsOrientationOf (incomparabilityGraph P)) :
    (P ⊔ F).IsOrientationOf (⊤ : SimpleGraph V) ∧ P ⊓ F = ⊥ ∧ (P ⊔ F) \ P = F := by
  have hdisj : ∀ u v : V, P.Adj u v → ¬ F.Adj u v ∧ ¬ F.Adj v u := fun u v huv ↦
    ⟨fun hf ↦ ((incomparabilityGraph_adj P u v).mp (hF.adj_of_adj hf)).2.1 huv,
      fun hf ↦ ((incomparabilityGraph_adj P v u).mp (hF.adj_of_adj hf)).2.2 huv⟩
  have hor : (P ⊔ F).IsOriented := by
    intro u v huv hvu; rcases huv with hpuv | hfuv <;> rcases hvu with hpvu | hfvu
    exacts [hP.not_adj_symm hpuv hpvu, (hdisj u v hpuv).2 hfvu, (hdisj v u hpvu).2 hfuv,
      hF.isOriented.not_adj_symm hfuv hfvu]
  have htop : (P ⊔ F).toSimpleGraphInclusive = ⊤ := by
    ext u v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, Digraph.sup_adj,
      SimpleGraph.top_adj, ne_eq, and_iff_left_iff_imp]
    intro hne; by_cases hcomp : P.Adj u v ∨ P.Adj v u
    · exact hcomp.imp .inl .inl
    · have hinc : (incomparabilityGraph P).Adj u v := by
        rw [incomparabilityGraph_adj, ← not_or]; exact ⟨hne, hcomp⟩
      exact (hF.adj_or_adj_of_adj hinc).imp .inr .inr
  have hinf : P ⊓ F = ⊥ := by
    ext u v; simp only [Digraph.inf_adj, Digraph.bot_adj, iff_false, not_and]
    exact fun hp ↦ (hdisj u v hp).1
  have hsdiff : (P ⊔ F) \ P = F := by
    ext u v; simp only [Digraph.sdiff_adj, Digraph.sup_adj]
    exact ⟨fun ⟨h, hnp⟩ ↦ h.resolve_left hnp, fun hf ↦ ⟨.inr hf, fun hp ↦ (hdisj u v hp).1 hf⟩⟩
  exact ⟨⟨hor, htop⟩, hinf, hsdiff⟩

/-- If `P` is a strict partial order and `F` is an orientation of `incomparabilityGraph P`, then
`P ⊔ F` is a linear extension of `P` if and only if `P ⊔ F` is acyclic. -/
theorem isLinearExtension_sup_iff_isAcyclic (hP : IsStrictPartialOrder P)
    (hF : F.IsOrientationOf (incomparabilityGraph P)) :
    IsLinearExtension (P ⊔ F) P ↔ (P ⊔ F).IsAcyclic := by
  obtain ⟨hor_top, -, -⟩ := isOrientationOf_top_sup_of_isOrientationOf_incomparabilityGraph hP hF
  rw [isLinearExtension_iff, isStrictLinearOrder_iff_isOrientationOf_top_and_isAcyclic]
  exact ⟨fun h ↦ h.1.2, fun hacyc ↦ ⟨⟨hor_top, hacyc⟩, le_sup_left⟩⟩

/-- If `L` is a linear extension of `P`, then `L \ P` is an orientation of `incomparabilityGraph P`
and `P ⊔ (L \ P) = L`. -/
theorem IsLinearExtension.isOrientationOf_incomparabilityGraph_sdiff (hL : IsLinearExtension L P) :
    (L \ P).IsOrientationOf (incomparabilityGraph P) ∧ P ⊔ (L \ P) = L := by
  refine ⟨⟨hL.1.isOriented.anti sdiff_le, ?_⟩, sup_sdiff_cancel_right hL.2⟩; ext u v
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, Digraph.sdiff_adj,
    incomparabilityGraph_adj]
  refine ⟨fun ⟨hne, h⟩ ↦ ⟨hne, ?_⟩, fun ⟨hne, hnp₁, hnp₂⟩ ↦ ⟨hne, ?_⟩⟩
  · rcases h with ⟨hluv, hnp₁⟩ | ⟨hlvu, hnp₂⟩
    exacts [⟨hnp₁, fun hp₂ ↦ hL.1.not_adj_symm hluv (hL.2 hp₂)⟩,
      ⟨fun hp₁ ↦ hL.1.not_adj_symm hlvu (hL.2 hp₁), hnp₂⟩]
  · rcases hL.1.adj_or_adj_of_ne hne with hluv | hlvu
    exacts [.inl ⟨hluv, hnp₁⟩, .inr ⟨hlvu, hnp₂⟩]

/-- If `E ⊆ (incomparabilityGraph P).edgeSet`, `F` is an orientation of `E`, and `L` is a linear
extension of `P ⊔ F`, then `L` is a linear extension of `P` and `F ≤ L \ P`. -/
theorem IsEdgeSetOrientation.le_sdiff_of_isLinearExtension
    (hE : E ⊆ (incomparabilityGraph P).edgeSet) (hF : IsEdgeSetOrientation F E)
    (hL : IsLinearExtension L (P ⊔ F)) : IsLinearExtension L P ∧ F ≤ L \ P :=
  ⟨hL.of_le le_sup_left, fun _ _ hfuv ↦
    ⟨hL.2 (.inr hfuv), (hF.disjoint_of_subset_incomparabilityGraph hE hfuv).2.1⟩⟩

private theorem incomparabilityGraph_adj_of_ne_of_not_areComparable {u v : V} (hne : u ≠ v)
    (hnc : ¬ AreComparable P u v) : (incomparabilityGraph P).Adj u v :=
  (incomparabilityGraph_adj_iff_areIncomparable P u v).mpr
    (areIncomparable_iff_ne_and_not_areComparable.mpr ⟨hne, hnc⟩)

/-- Four vertices `(x, y, z, w)` form an induced $\mathbf{2+2}$ in `P` if $x \prec_P y$ and
$z \prec_P w$ whereas $x \parallel_P w$ and $z \parallel_P y$. -/
def IsTwoPlusTwo (P : Digraph V) (x y z w : V) : Prop :=
  P.Adj x y ∧ P.Adj z w ∧ ¬ AreComparable P x w ∧ ¬ AreComparable P z y
/-- Definitional unfolding of `IsTwoPlusTwo`. -/
lemma isTwoPlusTwo_def (P : Digraph V) (x y z w : V) :
    IsTwoPlusTwo P x y z w =
      (P.Adj x y ∧ P.Adj z w ∧ ¬ AreComparable P x w ∧ ¬ AreComparable P z y) := rfl
/-- Equivalence unfolding `IsTwoPlusTwo`. -/
@[grind =] theorem isTwoPlusTwo_iff {x y z w : V} :
    IsTwoPlusTwo P x y z w ↔
      P.Adj x y ∧ P.Adj z w ∧ ¬ AreComparable P x w ∧ ¬ AreComparable P z y := .rfl

namespace IsTwoPlusTwo
variable {x y z w : V}
theorem adj_xy (h : IsTwoPlusTwo P x y z w) : P.Adj x y := h.1
theorem adj_zw (h : IsTwoPlusTwo P x y z w) : P.Adj z w := h.2.1
theorem not_areComparable_xw (h : IsTwoPlusTwo P x y z w) : ¬ AreComparable P x w := h.2.2.1
theorem not_areComparable_zy (h : IsTwoPlusTwo P x y z w) : ¬ AreComparable P z y := h.2.2.2
theorem not_adj_xw (h : IsTwoPlusTwo P x y z w) : ¬ P.Adj x w := fun hxw ↦ h.2.2.1 (.inl hxw)
theorem not_adj_wx (h : IsTwoPlusTwo P x y z w) : ¬ P.Adj w x := fun hwx ↦ h.2.2.1 (.inr hwx)
theorem not_adj_zy (h : IsTwoPlusTwo P x y z w) : ¬ P.Adj z y := fun hzy ↦ h.2.2.2 (.inl hzy)
theorem not_adj_yz (h : IsTwoPlusTwo P x y z w) : ¬ P.Adj y z := fun hyz ↦ h.2.2.2 (.inr hyz)
/-- Swapping the two 2-chains $(x, y)$ and $(z, w)$ of a $\mathbf{2+2}$. -/
theorem swap (h : IsTwoPlusTwo P x y z w) : IsTwoPlusTwo P z w x y :=
  ⟨h.adj_zw, h.adj_xy, h.not_areComparable_zy, h.not_areComparable_xw⟩
/-- In a strict partial order `P`, if `(x, y, z, w)` is a $\mathbf{2+2}$, then $x \parallel_P z$. -/
theorem not_areComparable_xz (hP : IsStrictPartialOrder P) (h : IsTwoPlusTwo P x y z w) :
    ¬ AreComparable P x z :=
  fun hxz ↦ hxz.elim (fun h1 ↦ h.not_adj_xw (hP.trans h1 h.adj_zw))
    (fun h2 ↦ h.not_adj_zy (hP.trans h2 h.adj_xy))
/-- In a strict partial order `P`, if `(x, y, z, w)` is a $\mathbf{2+2}$, then $y \parallel_P w$. -/
theorem not_areComparable_yw (hP : IsStrictPartialOrder P) (h : IsTwoPlusTwo P x y z w) :
    ¬ AreComparable P y w :=
  fun hyw ↦ hyw.elim (fun h1 ↦ h.not_adj_xw (hP.trans h.adj_xy h1))
    (fun h2 ↦ h.not_adj_zy (hP.trans h.adj_zw h2))
theorem ne_xy (hP : IsStrictPartialOrder P) (h : IsTwoPlusTwo P x y z w) : x ≠ y :=
  hP.ne_of_adj h.adj_xy
theorem ne_zw (hP : IsStrictPartialOrder P) (h : IsTwoPlusTwo P x y z w) : z ≠ w :=
  hP.ne_of_adj h.adj_zw
theorem ne_xz (h : IsTwoPlusTwo P x y z w) : x ≠ z := fun hEq ↦ h.not_adj_xw (hEq ▸ h.adj_zw)
theorem ne_xw (hP : IsStrictPartialOrder P) (h : IsTwoPlusTwo P x y z w) : x ≠ w :=
  fun hEq ↦ h.not_adj_zy (hP.trans h.adj_zw (hEq ▸ h.adj_xy))
theorem ne_yz (hP : IsStrictPartialOrder P) (h : IsTwoPlusTwo P x y z w) : y ≠ z :=
  fun hEq ↦ h.not_adj_xw (hP.trans h.adj_xy (hEq ▸ h.adj_zw))
theorem ne_yw (h : IsTwoPlusTwo P x y z w) : y ≠ w := fun hEq ↦ h.not_adj_zy (hEq ▸ h.adj_zw)
/-- The four elements `x, y, z, w` of a $\mathbf{2+2}$ in a strict partial order `P` are
automatically pairwise distinct. -/
theorem nodup (hP : IsStrictPartialOrder P) (h : IsTwoPlusTwo P x y z w) : [x, y, z, w].Nodup := by
  simp [h.ne_xy hP, h.ne_xz, h.ne_xw hP, h.ne_yz hP, h.ne_yw, h.ne_zw hP]
/-- In a strict partial order `P`, if `(x, y, z, w)` is a $\mathbf{2+2}$ of `P`, then
`(x, z, y, w)` is an induced $C_4$ of `incomparabilityGraph P`. -/
theorem isInducedC4_incomparabilityGraph (hP : IsStrictPartialOrder P)
    (h : IsTwoPlusTwo P x y z w) : IsInducedC4 (incomparabilityGraph P) x z y w :=
  ⟨h.ne_xy hP, h.ne_zw hP,
    incomparabilityGraph_adj_of_ne_of_not_areComparable h.ne_xz (h.not_areComparable_xz hP),
    incomparabilityGraph_adj_of_ne_of_not_areComparable (h.ne_yz hP).symm h.not_areComparable_zy,
    incomparabilityGraph_adj_of_ne_of_not_areComparable h.ne_yw (h.not_areComparable_yw hP),
    incomparabilityGraph_adj_of_ne_of_not_areComparable (h.ne_xw hP).symm
      (fun hwx ↦ h.not_areComparable_xw hwx.symm),
    fun hxy ↦ ((incomparabilityGraph_adj P x y).mp hxy).2.1 h.adj_xy,
    fun hzw ↦ ((incomparabilityGraph_adj P z w).mp hzw).2.1 h.adj_zw⟩
end IsTwoPlusTwo

/-- Four vertices `(x, y, z, w)` form an induced $\mathbf{3+1}$ in `P` if $x \prec_P y \prec_P z$
whereas $x \parallel_P w$ and $w \parallel_P z$. -/
def IsThreePlusOne (P : Digraph V) (x y z w : V) : Prop :=
  P.Adj x y ∧ P.Adj y z ∧ ¬ AreComparable P x w ∧ ¬ AreComparable P w z
/-- Definitional unfolding of `IsThreePlusOne`. -/
lemma isThreePlusOne_def (P : Digraph V) (x y z w : V) :
    IsThreePlusOne P x y z w =
      (P.Adj x y ∧ P.Adj y z ∧ ¬ AreComparable P x w ∧ ¬ AreComparable P w z) := rfl
/-- Equivalence unfolding `IsThreePlusOne`. -/
@[grind =] theorem isThreePlusOne_iff {x y z w : V} :
    IsThreePlusOne P x y z w ↔
      P.Adj x y ∧ P.Adj y z ∧ ¬ AreComparable P x w ∧ ¬ AreComparable P w z := .rfl

namespace IsThreePlusOne
variable {x y z w : V}
theorem adj_xy (h : IsThreePlusOne P x y z w) : P.Adj x y := h.1
theorem adj_yz (h : IsThreePlusOne P x y z w) : P.Adj y z := h.2.1
theorem not_areComparable_xw (h : IsThreePlusOne P x y z w) : ¬ AreComparable P x w := h.2.2.1
theorem not_areComparable_wz (h : IsThreePlusOne P x y z w) : ¬ AreComparable P w z := h.2.2.2
theorem not_adj_xw (h : IsThreePlusOne P x y z w) : ¬ P.Adj x w := fun hxw ↦ h.2.2.1 (.inl hxw)
theorem not_adj_wx (h : IsThreePlusOne P x y z w) : ¬ P.Adj w x := fun hwx ↦ h.2.2.1 (.inr hwx)
theorem not_adj_wz (h : IsThreePlusOne P x y z w) : ¬ P.Adj w z := fun hwz ↦ h.2.2.2 (.inl hwz)
theorem not_adj_zw (h : IsThreePlusOne P x y z w) : ¬ P.Adj z w := fun hzw ↦ h.2.2.2 (.inr hzw)
/-- In a strict partial order `P`, if `(x, y, z, w)` is a $\mathbf{3+1}$, then $x \prec_P z$. -/
theorem adj_xz (hP : IsStrictPartialOrder P) (h : IsThreePlusOne P x y z w) : P.Adj x z :=
  hP.trans h.adj_xy h.adj_yz
/-- In a strict partial order `P`, if `(x, y, z, w)` is a $\mathbf{3+1}$, then $y \parallel_P w$. -/
theorem not_areComparable_yw (hP : IsStrictPartialOrder P) (h : IsThreePlusOne P x y z w) :
    ¬ AreComparable P y w :=
  fun hyw ↦ hyw.elim (fun h1 ↦ h.not_adj_xw (hP.trans h.adj_xy h1))
    (fun h2 ↦ h.not_adj_wz (hP.trans h2 h.adj_yz))
theorem ne_xy (hP : IsStrictPartialOrder P) (h : IsThreePlusOne P x y z w) : x ≠ y :=
  hP.ne_of_adj h.adj_xy
theorem ne_yz (hP : IsStrictPartialOrder P) (h : IsThreePlusOne P x y z w) : y ≠ z :=
  hP.ne_of_adj h.adj_yz
theorem ne_xz (hP : IsStrictPartialOrder P) (h : IsThreePlusOne P x y z w) : x ≠ z :=
  hP.ne_of_adj (h.adj_xz hP)
theorem ne_xw (hP : IsStrictPartialOrder P) (h : IsThreePlusOne P x y z w) : x ≠ w :=
  fun hEq ↦ h.not_adj_wz (hEq ▸ h.adj_xz hP)
theorem ne_yw (h : IsThreePlusOne P x y z w) : y ≠ w := fun hEq ↦ h.not_adj_xw (hEq ▸ h.adj_xy)
theorem ne_zw (hP : IsStrictPartialOrder P) (h : IsThreePlusOne P x y z w) : z ≠ w :=
  fun hEq ↦ h.not_adj_xw (hEq ▸ h.adj_xz hP)
/-- The four elements `x, y, z, w` of a $\mathbf{3+1}$ in a strict partial order `P` are
automatically pairwise distinct. -/
theorem nodup (hP : IsStrictPartialOrder P) (h : IsThreePlusOne P x y z w) :
    [x, y, z, w].Nodup := by
  simp [h.ne_xy hP, h.ne_xz hP, h.ne_xw hP, h.ne_yz hP, h.ne_yw, h.ne_zw hP]
/-- In a strict partial order `P`, if `(x, y, z, w)` is a $\mathbf{3+1}$ of `P`, then `x, y, z, w`
induce a claw ($K_{1,3}$) of `incomparabilityGraph P` with center `w` and leaves `x, y, z`. -/
theorem isClawWithCenter_incomparabilityGraph (hP : IsStrictPartialOrder P)
    (h : IsThreePlusOne P x y z w) : IsClawWithCenter (incomparabilityGraph P) w x y z :=
  ⟨h.ne_xy hP, h.ne_yz hP, (h.ne_xz hP).symm,
    incomparabilityGraph_adj_of_ne_of_not_areComparable (h.ne_xw hP) h.not_areComparable_xw,
    incomparabilityGraph_adj_of_ne_of_not_areComparable h.ne_yw (h.not_areComparable_yw hP),
    incomparabilityGraph_adj_of_ne_of_not_areComparable (h.ne_zw hP)
      (fun hzw ↦ h.not_areComparable_wz hzw.symm),
    fun hxy ↦ ((incomparabilityGraph_adj P x y).mp hxy).2.1 h.adj_xy,
    fun hyz ↦ ((incomparabilityGraph_adj P y z).mp hyz).2.1 h.adj_yz,
    fun hzx ↦ ((incomparabilityGraph_adj P z x).mp hzx).2.2 (h.adj_xz hP)⟩
end IsThreePlusOne

/-- Three vertices `(x, y, z)` form an induced $\mathbf{2+1}$ in `P` if $x \prec_P y$ whereas
$x \parallel_P z$ and $y \parallel_P z$. -/
def IsTwoPlusOne (P : Digraph V) (x y z : V) : Prop :=
  P.Adj x y ∧ ¬ AreComparable P x z ∧ ¬ AreComparable P y z
/-- Definitional unfolding of `IsTwoPlusOne`. -/
lemma isTwoPlusOne_def (P : Digraph V) (x y z : V) :
    IsTwoPlusOne P x y z = (P.Adj x y ∧ ¬ AreComparable P x z ∧ ¬ AreComparable P y z) := rfl
/-- Equivalence unfolding `IsTwoPlusOne`. -/
@[grind =] theorem isTwoPlusOne_iff {x y z : V} :
    IsTwoPlusOne P x y z ↔ P.Adj x y ∧ ¬ AreComparable P x z ∧ ¬ AreComparable P y z := .rfl

namespace IsTwoPlusOne
variable {x y z : V}
theorem adj_xy (h : IsTwoPlusOne P x y z) : P.Adj x y := h.1
theorem not_areComparable_xz (h : IsTwoPlusOne P x y z) : ¬ AreComparable P x z := h.2.1
theorem not_areComparable_yz (h : IsTwoPlusOne P x y z) : ¬ AreComparable P y z := h.2.2
theorem ne_xy (hP : P.IsLoopless) (h : IsTwoPlusOne P x y z) : x ≠ y := hP.ne_of_adj h.adj_xy
theorem ne_xz (h : IsTwoPlusOne P x y z) : x ≠ z :=
  fun hEq ↦ h.not_areComparable_yz (.inr (hEq ▸ h.adj_xy))
theorem ne_yz (h : IsTwoPlusOne P x y z) : y ≠ z :=
  fun hEq ↦ h.not_areComparable_xz (.inl (hEq ▸ h.adj_xy))
/-- The three elements `x, y, z` of a $\mathbf{2+1}$ in a loopless digraph `P` are automatically
pairwise distinct. -/
theorem nodup (hP : P.IsLoopless) (h : IsTwoPlusOne P x y z) : [x, y, z].Nodup := by
  simp [h.ne_xy hP, h.ne_xz, h.ne_yz]
/-- For a loopless digraph `P`, if `(x, y, z)` is a $\mathbf{2+1}$ of `P`, then `(x, z, y)` is an
induced $P_3$ of `incomparabilityGraph P`. -/
theorem isInducedP3_incomparabilityGraph (hP : P.IsLoopless) (h : IsTwoPlusOne P x y z) :
    IsInducedP3 (incomparabilityGraph P) x z y :=
  ⟨h.ne_xy hP, incomparabilityGraph_adj_of_ne_of_not_areComparable h.ne_xz h.not_areComparable_xz,
    (incomparabilityGraph_adj_of_ne_of_not_areComparable h.ne_yz h.not_areComparable_yz).symm,
    fun hxy ↦ ((incomparabilityGraph_adj P x y).mp hxy).2.1 h.adj_xy⟩
end IsTwoPlusOne

/-- A digraph `L` fulfills the $\mathbf{2+2}$ rule for `P` if `L.Adj y z ∨ L.Adj w x` for every
induced $\mathbf{2+2}$ `(x, y, z, w)` of `P`. -/
def FulfillsTwoPlusTwoRule (L P : Digraph V) : Prop :=
  ∀ ⦃x y z w : V⦄, IsTwoPlusTwo P x y z w → L.Adj y z ∨ L.Adj w x
/-- Definitional unfolding of `FulfillsTwoPlusTwoRule`. -/
lemma fulfillsTwoPlusTwoRule_def (L P : Digraph V) :
    FulfillsTwoPlusTwoRule L P =
      (∀ ⦃x y z w : V⦄, IsTwoPlusTwo P x y z w → L.Adj y z ∨ L.Adj w x) := rfl
/-- Equivalence unfolding `FulfillsTwoPlusTwoRule`. -/
@[grind =] theorem fulfillsTwoPlusTwoRule_iff :
    FulfillsTwoPlusTwoRule L P ↔
      ∀ ⦃x y z w : V⦄, IsTwoPlusTwo P x y z w → L.Adj y z ∨ L.Adj w x := .rfl

/-- A digraph `L` fulfills the $\mathbf{3+1}$ rule for `P` if `L.Adj w x ∨ L.Adj z w` for every
induced $\mathbf{3+1}$ `(x, y, z, w)` of `P`. -/
def FulfillsThreePlusOneRule (L P : Digraph V) : Prop :=
  ∀ ⦃x y z w : V⦄, IsThreePlusOne P x y z w → L.Adj w x ∨ L.Adj z w
/-- Definitional unfolding of `FulfillsThreePlusOneRule`. -/
lemma fulfillsThreePlusOneRule_def (L P : Digraph V) :
    FulfillsThreePlusOneRule L P =
      (∀ ⦃x y z w : V⦄, IsThreePlusOne P x y z w → L.Adj w x ∨ L.Adj z w) := rfl
/-- Equivalence unfolding `FulfillsThreePlusOneRule`. -/
@[grind =] theorem fulfillsThreePlusOneRule_iff :
    FulfillsThreePlusOneRule L P ↔
      ∀ ⦃x y z w : V⦄, IsThreePlusOne P x y z w → L.Adj w x ∨ L.Adj z w := .rfl

/-- A sequence of four vertices `(x, y, z, w)` is a forbidden configuration for $\mathbf{2+2}$ with
respect to `(P, F)` if `(x, y), (z, w) ∈ P` and `(z, y), (x, w) ∈ F`. -/
def IsForbiddenTwoPlusTwo (P F : Digraph V) (x y z w : V) : Prop :=
  P.Adj x y ∧ P.Adj z w ∧ F.Adj z y ∧ F.Adj x w
/-- Definitional unfolding of `IsForbiddenTwoPlusTwo`. -/
lemma isForbiddenTwoPlusTwo_def (P F : Digraph V) (x y z w : V) :
    IsForbiddenTwoPlusTwo P F x y z w = (P.Adj x y ∧ P.Adj z w ∧ F.Adj z y ∧ F.Adj x w) := rfl
/-- Equivalence unfolding `IsForbiddenTwoPlusTwo`. -/
@[grind =] theorem isForbiddenTwoPlusTwo_iff {x y z w : V} :
    IsForbiddenTwoPlusTwo P F x y z w ↔ P.Adj x y ∧ P.Adj z w ∧ F.Adj z y ∧ F.Adj x w := .rfl
/-- Monotonicity of `IsForbiddenTwoPlusTwo` in the orientation `F`. -/
theorem IsForbiddenTwoPlusTwo.mono (hle : F₁ ≤ F₂) {x y z w : V}
    (h : IsForbiddenTwoPlusTwo P F₁ x y z w) : IsForbiddenTwoPlusTwo P F₂ x y z w :=
  ⟨h.1, h.2.1, hle h.2.2.1, hle h.2.2.2⟩
/-- If `E ⊆ (incomparabilityGraph P).edgeSet` and `F` is an orientation of `E`, then every
`IsForbiddenTwoPlusTwo P F x y z w` is an induced $\mathbf{2+2}$ of `P`. -/
theorem IsForbiddenTwoPlusTwo.isTwoPlusTwo (hE : E ⊆ (incomparabilityGraph P).edgeSet)
    (hF : IsEdgeSetOrientation F E) {x y z w : V} (h : IsForbiddenTwoPlusTwo P F x y z w) :
    IsTwoPlusTwo P x y z w :=
  ⟨h.1, h.2.1,
    (areIncomparable_iff_ne_and_not_areComparable.mp
      (hF.disjoint_of_subset_incomparabilityGraph hE h.2.2.2)).2,
    (areIncomparable_iff_ne_and_not_areComparable.mp
      (hF.disjoint_of_subset_incomparabilityGraph hE h.2.2.1)).2⟩

/-- A sequence of four vertices `(x, y, z, w)` is a forbidden configuration for $\mathbf{3+1}$ with
respect to `(P, F)` if `(x, y), (y, z) ∈ P` and `(w, z), (x, w) ∈ F`. -/
def IsForbiddenThreePlusOne (P F : Digraph V) (x y z w : V) : Prop :=
  P.Adj x y ∧ P.Adj y z ∧ F.Adj w z ∧ F.Adj x w
/-- Definitional unfolding of `IsForbiddenThreePlusOne`. -/
lemma isForbiddenThreePlusOne_def (P F : Digraph V) (x y z w : V) :
    IsForbiddenThreePlusOne P F x y z w = (P.Adj x y ∧ P.Adj y z ∧ F.Adj w z ∧ F.Adj x w) := rfl
/-- Equivalence unfolding `IsForbiddenThreePlusOne`. -/
@[grind =] theorem isForbiddenThreePlusOne_iff {x y z w : V} :
    IsForbiddenThreePlusOne P F x y z w ↔ P.Adj x y ∧ P.Adj y z ∧ F.Adj w z ∧ F.Adj x w := .rfl
/-- Monotonicity of `IsForbiddenThreePlusOne` in the orientation `F`. -/
theorem IsForbiddenThreePlusOne.mono (hle : F₁ ≤ F₂) {x y z w : V}
    (h : IsForbiddenThreePlusOne P F₁ x y z w) : IsForbiddenThreePlusOne P F₂ x y z w :=
  ⟨h.1, h.2.1, hle h.2.2.1, hle h.2.2.2⟩
/-- If `E ⊆ (incomparabilityGraph P).edgeSet` and `F` is an orientation of `E`, then every
`IsForbiddenThreePlusOne P F x y z w` is an induced $\mathbf{3+1}$ of `P`. -/
theorem IsForbiddenThreePlusOne.isThreePlusOne (hE : E ⊆ (incomparabilityGraph P).edgeSet)
    (hF : IsEdgeSetOrientation F E) {x y z w : V} (h : IsForbiddenThreePlusOne P F x y z w) :
    IsThreePlusOne P x y z w :=
  ⟨h.1, h.2.1,
    (areIncomparable_iff_ne_and_not_areComparable.mp
      (hF.disjoint_of_subset_incomparabilityGraph hE h.2.2.2)).2,
    (areIncomparable_iff_ne_and_not_areComparable.mp
      (hF.disjoint_of_subset_incomparabilityGraph hE h.2.2.1)).2⟩

/-- A sequence of three vertices `(x, y, z)` is a forbidden configuration for $\mathbf{2+1}$ with
respect to `(P, F)` if `(x, y) ∈ P` and `(y, z), (z, x) ∈ F`. -/
def IsForbiddenTwoPlusOne (P F : Digraph V) (x y z : V) : Prop :=
  P.Adj x y ∧ F.Adj y z ∧ F.Adj z x
/-- Definitional unfolding of `IsForbiddenTwoPlusOne`. -/
lemma isForbiddenTwoPlusOne_def (P F : Digraph V) (x y z : V) :
    IsForbiddenTwoPlusOne P F x y z = (P.Adj x y ∧ F.Adj y z ∧ F.Adj z x) := rfl
/-- Equivalence unfolding `IsForbiddenTwoPlusOne`. -/
@[grind =] theorem isForbiddenTwoPlusOne_iff {x y z : V} :
    IsForbiddenTwoPlusOne P F x y z ↔ P.Adj x y ∧ F.Adj y z ∧ F.Adj z x := .rfl
/-- If `P ⊔ F` is acyclic, then `(P, F)` contains no forbidden configurations for $\mathbf{2+1}$.
-/
theorem not_isForbiddenTwoPlusOne_of_isAcyclic (hacyc : (P ⊔ F).IsAcyclic) (x y z : V) :
    ¬ IsForbiddenTwoPlusOne P F x y z := by
  rintro ⟨hxy, hyz, hzx⟩
  have h1 : (P ⊔ F).Adj x y := .inl hxy; have h2 : (P ⊔ F).Adj y z := .inr hyz
  exact hacyc x (((TransGen.single h1).tail h2).tail (.inr hzx))

/-- For a strict partial order `P` and a linear extension `L` of `P`, `L` fulfills the
$\mathbf{2+2}$ rule if and only if `(P, L \ P)` has no forbidden configuration for $\mathbf{2+2}$.
-/
theorem fulfillsTwoPlusTwoRule_iff_not_isForbiddenTwoPlusTwo (hP : IsStrictPartialOrder P)
    (hL : IsLinearExtension L P) :
    FulfillsTwoPlusTwoRule L P ↔ ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P (L \ P) x y z w := by
  have hFedge : IsEdgeSetOrientation (L \ P) (incomparabilityGraph P).edgeSet :=
    isEdgeSetOrientation_edgeSet_iff.mpr hL.isOrientationOf_incomparabilityGraph_sdiff.1
  constructor
  · intro hrule x y z w hforb
    rcases hrule (hforb.isTwoPlusTwo le_rfl hFedge) with hyz | hwx
    exacts [hL.1.not_adj_symm hyz hforb.2.2.1.1, hL.1.not_adj_symm hwx hforb.2.2.2.1]
  · intro hno x y z w h22
    by_contra hnot; push Not at hnot; rcases hnot with ⟨hnyz, hnwx⟩
    exact hno x y z w ⟨h22.adj_xy, h22.adj_zw,
      ⟨hL.1.adj_of_ne_of_not_adj (h22.ne_yz hP) hnyz, h22.not_adj_zy⟩,
      ⟨hL.1.adj_of_ne_of_not_adj (h22.ne_xw hP).symm hnwx, h22.not_adj_xw⟩⟩

/-- For a strict partial order `P` and a linear extension `L` of `P`, `L` fulfills the
$\mathbf{3+1}$ rule if and only if `(P, L \ P)` has no forbidden configuration for $\mathbf{3+1}$.
-/
theorem fulfillsThreePlusOneRule_iff_not_isForbiddenThreePlusOne (hP : IsStrictPartialOrder P)
    (hL : IsLinearExtension L P) :
    FulfillsThreePlusOneRule L P ↔
      ∀ x y z w : V, ¬ IsForbiddenThreePlusOne P (L \ P) x y z w := by
  have hFedge : IsEdgeSetOrientation (L \ P) (incomparabilityGraph P).edgeSet :=
    isEdgeSetOrientation_edgeSet_iff.mpr hL.isOrientationOf_incomparabilityGraph_sdiff.1
  constructor
  · intro hrule x y z w hforb
    rcases hrule (hforb.isThreePlusOne le_rfl hFedge) with hwx | hzw
    exacts [hL.1.not_adj_symm hwx hforb.2.2.2.1, hL.1.not_adj_symm hzw hforb.2.2.1.1]
  · intro hno x y z w h31
    by_contra hnot; push Not at hnot; rcases hnot with ⟨hnwx, hnzw⟩
    exact hno x y z w ⟨h31.adj_xy, h31.adj_yz,
      ⟨hL.1.adj_of_ne_of_not_adj (h31.ne_zw hP) hnzw, h31.not_adj_wz⟩,
      ⟨hL.1.adj_of_ne_of_not_adj (h31.ne_xw hP).symm hnwx, h31.not_adj_xw⟩⟩

end LinearExtensionsAndForbiddenConfigs

end Papers.arxiv_1907_07845
