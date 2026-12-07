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

public import Papers.arxiv_1907_07845.Defs

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Gallai's Autonomous Reversal Theorem (`arXiv:1907.07845v2`, Section 5)

Formalizes Section 5 (`sec:compa`) of Asahi Takaoka, *"Linear-semiorders and their
incomparability graphs"* (`arXiv:1907.07845v2`): autonomous sets (`IsAutonomous`), autonomous
reversals (`reverseAutonomous`), reversal reachability (`ReversalReachable`), Gallai's rainbow-free
3-edge-coloring connectivity theorem (`exists_not_connected_colorGraph`), and Theorem 21
(`comparabilityGraph_eq_iff_reversalReachable`, `comparabilityGraph_eq_iff_exists_reversalSeq`).
Source discrepancies: None.
-/

@[expose] public section

open Finset Function Relation
open SimpleGraph (ConnectedComponent)

namespace Papers.arxiv_1907_07845

/-! ### 1. Autonomous Sets -/

section Autonomous
variable {V : Type*} {P : Digraph V} {A : Set V}

/-- A nonempty subset `A ⊆ V` is autonomous in `P` if every external vertex `v ∉ A` has the same
incoming and outgoing adjacency relationships to all elements of `A`. -/
def IsAutonomous (P : Digraph V) (A : Set V) : Prop :=
  A.Nonempty ∧ ∀ ⦃v : V⦄, v ∉ A → ∀ ⦃a₁ a₂ : V⦄, a₁ ∈ A → a₂ ∈ A →
    (P.Adj v a₁ ↔ P.Adj v a₂) ∧ (P.Adj a₁ v ↔ P.Adj a₂ v)
/-- Definitional unfolding of `IsAutonomous`. -/
lemma isAutonomous_def (P : Digraph V) (A : Set V) : IsAutonomous P A = (A.Nonempty ∧
    ∀ ⦃v : V⦄, v ∉ A → ∀ ⦃a₁ a₂ : V⦄, a₁ ∈ A → a₂ ∈ A →
      (P.Adj v a₁ ↔ P.Adj v a₂) ∧ (P.Adj a₁ v ↔ P.Adj a₂ v)) := rfl
/-- Equivalence unfolding `IsAutonomous`. -/
@[simp, grind =] theorem isAutonomous_iff : IsAutonomous P A ↔ A.Nonempty ∧
    ∀ ⦃v : V⦄, v ∉ A → ∀ ⦃a₁ a₂ : V⦄, a₁ ∈ A → a₂ ∈ A →
      (P.Adj v a₁ ↔ P.Adj v a₂) ∧ (P.Adj a₁ v ↔ P.Adj a₂ v) := .rfl
/-- An autonomous set is nonempty. -/
theorem IsAutonomous.nonempty (h : IsAutonomous P A) : A.Nonempty := h.1
/-- An external vertex `v ∉ A` has an arc to `a₁ ∈ A` iff it has an arc to `a₂ ∈ A`. -/
theorem IsAutonomous.adj_left_iff (h : IsAutonomous P A) {v : V} (hv : v ∉ A)
    {a₁ a₂ : V} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) : P.Adj v a₁ ↔ P.Adj v a₂ := (h.2 hv ha₁ ha₂).1
/-- An element `a₁ ∈ A` has an arc to `v ∉ A` iff `a₂ ∈ A` has an arc to `v`. -/
theorem IsAutonomous.adj_right_iff (h : IsAutonomous P A) {v : V} (hv : v ∉ A)
    {a₁ a₂ : V} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) : P.Adj a₁ v ↔ P.Adj a₂ v := (h.2 hv ha₁ ha₂).2
/-- An external vertex `v ∉ A` is incomparable to `a₁ ∈ A` iff it is incomparable to `a₂ ∈ A`. -/
theorem IsAutonomous.areIncomparable_iff (h : IsAutonomous P A) {v : V} (hv : v ∉ A)
    {a₁ a₂ : V} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) :
    AreIncomparable P v a₁ ↔ AreIncomparable P v a₂ := by
  rw [areIncomparable_def, areIncomparable_def, h.adj_left_iff hv ha₁ ha₂,
    h.adj_right_iff hv ha₁ ha₂]
  exact ⟨fun h' ↦ ⟨fun heq ↦ hv (heq ▸ ha₂), h'.2⟩, fun h' ↦ ⟨fun heq ↦ hv (heq ▸ ha₁), h'.2⟩⟩
/-- On any nonempty vertex type `V`, `Set.univ` is autonomous in `P`. -/
theorem isAutonomous_univ [Nonempty V] (P : Digraph V) : IsAutonomous P Set.univ :=
  ⟨Set.univ_nonempty, fun _ hv _ _ _ _ ↦ (hv (Set.mem_univ _)).elim⟩
/-- Every singleton `{a}` is autonomous in `P`. -/
theorem isAutonomous_singleton (P : Digraph V) (a : V) : IsAutonomous P {a} :=
  ⟨Set.singleton_nonempty a, fun _ _ _ _ ha₁ ha₂ ↦ by
    rw [Set.mem_singleton_iff.mp ha₁, Set.mem_singleton_iff.mp ha₂]; exact ⟨.rfl, .rfl⟩⟩
/-- An autonomous set in `P` is also autonomous in the converse digraph `P.reverse`. -/
theorem IsAutonomous.reverse (h : IsAutonomous P A) : IsAutonomous P.reverse A :=
  ⟨h.1, fun _ hv _ _ ha₁ ha₂ ↦ ⟨(h.2 hv ha₁ ha₂).2, (h.2 hv ha₁ ha₂).1⟩⟩

private lemma IsAutonomous.induce_val_image {C : Set V} {B : Set C} (hC : IsAutonomous P C)
    (hB : IsAutonomous (P.induce C) B) : IsAutonomous P (Subtype.val '' B) := by
  refine ⟨hB.nonempty.image _, fun v hv a₁ a₂ ⟨b₁, hb₁, ha₁⟩ ⟨b₂, hb₂, ha₂⟩ ↦ ?_⟩
  subst ha₁ ha₂; by_cases hvC : v ∈ C
  · have hvB : (⟨v, hvC⟩ : C) ∉ B := fun hm ↦ hv ⟨⟨v, hvC⟩, hm, rfl⟩
    exact ⟨by simpa only [Digraph.induce_adj] using hB.adj_left_iff hvB hb₁ hb₂,
      by simpa only [Digraph.induce_adj] using hB.adj_right_iff hvB hb₁ hb₂⟩
  · exact ⟨hC.adj_left_iff hvC b₁.2 b₂.2, hC.adj_right_iff hvC b₁.2 b₂.2⟩

end Autonomous

/-! ### 2. Autonomous Reversal -/

section ReverseAutonomous
variable {V : Type*} {P : Digraph V} {A : Set V}

/-- The digraph `P | A` obtained from `P` by reversing all arcs with both endpoints in `A`. -/
def reverseAutonomous (P : Digraph V) (A : Set V) : Digraph V where
  Adj u v := (u ∈ A ∧ v ∈ A ∧ P.Adj v u) ∨ (¬ (u ∈ A ∧ v ∈ A) ∧ P.Adj u v)
/-- Definitional unfolding of `reverseAutonomous`. -/
lemma reverseAutonomous_def (P : Digraph V) (A : Set V) : reverseAutonomous P A =
    ⟨fun u v ↦ (u ∈ A ∧ v ∈ A ∧ P.Adj v u) ∨ (¬ (u ∈ A ∧ v ∈ A) ∧ P.Adj u v)⟩ := rfl
/-- Adjacency characterization for `reverseAutonomous P A`. -/
@[simp, grind =] theorem reverseAutonomous_adj (P : Digraph V) (A : Set V) (u v : V) :
    (reverseAutonomous P A).Adj u v ↔
      (u ∈ A ∧ v ∈ A ∧ P.Adj v u) ∨ (¬ (u ∈ A ∧ v ∈ A) ∧ P.Adj u v) := .rfl
/-- Conditional `if`-expression characterization of `reverseAutonomous P A` adjacency. -/
theorem reverseAutonomous_adj_ite (P : Digraph V) (A : Set V) (u v : V)
    [Decidable (u ∈ A ∧ v ∈ A)] :
    (reverseAutonomous P A).Adj u v ↔ if u ∈ A ∧ v ∈ A then P.Adj v u else P.Adj u v := by
  by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;> simp [hu, hv]
/-- Reversing `Set.univ` equals the global arc reversal `P.reverse`. -/
@[simp] theorem reverseAutonomous_univ (P : Digraph V) :
    reverseAutonomous P Set.univ = P.reverse := by ext u v; simp
/-- Reversing the same subset `A` twice recovers `P`. -/
@[simp] theorem reverseAutonomous_reverseAutonomous (P : Digraph V) (A : Set V) :
    reverseAutonomous (reverseAutonomous P A) A = P := by
  ext u v; by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;> simp [hu, hv]
/-- Reversing any subset `A` preserves the comparability graph of `P`. -/
theorem comparabilityGraph_reverseAutonomous (P : Digraph V) (A : Set V) :
    comparabilityGraph (reverseAutonomous P A) = comparabilityGraph P := by
  ext u v; simp only [comparabilityGraph_adj, reverseAutonomous_adj]
  by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;> simp [hu, hv, or_comm]
/-- An autonomous set `A` in `P` remains autonomous in `reverseAutonomous P A`. -/
theorem IsAutonomous.isAutonomous_reverseAutonomous (hA : IsAutonomous P A) :
    IsAutonomous (reverseAutonomous P A) A := by
  refine ⟨hA.nonempty, fun v hv a₁ a₂ ha₁ ha₂ ↦ ?_⟩
  simp only [reverseAutonomous_adj, hv, false_and, and_false, not_false_eq_true, true_and, false_or]
  exact ⟨hA.adj_left_iff hv ha₁ ha₂, hA.adj_right_iff hv ha₁ ha₂⟩
/-- Reversing an autonomous set `A` in a strict partial order `P` yields a strict partial order. -/
theorem IsAutonomous.isStrictPartialOrder_reverseAutonomous (hA : IsAutonomous P A)
    (hP : IsStrictPartialOrder P) : IsStrictPartialOrder (reverseAutonomous P A) := by
  rw [isStrictPartialOrder_iff]
  refine ⟨fun v hv ↦ by by_cases hvA : v ∈ A <;> simp_all [hP.not_adj_self],
    fun x y z hxy hyz ↦ ?_⟩
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> by_cases hz : z ∈ A <;>
    simp only [reverseAutonomous_adj, hx, hy, hz, and_true, and_false, not_true_eq_false,
      not_false_eq_true, false_and, true_and, false_or, or_false] at hxy hyz ⊢
  exacts [hP.trans hyz hxy, (hA.adj_right_iff hz hy hx).mp hyz,
    absurd (hP.trans ((hA.adj_right_iff hy hx hz).mp hxy) hyz) (hP.not_adj_self z),
    hP.trans hxy hyz, (hA.adj_left_iff hx hy hz).mp hxy,
    hP.trans hxy hyz, hP.trans hxy hyz, hP.trans hxy hyz]

end ReverseAutonomous

/-! ### 3. Reversal Reachability and Induced Lifting -/

section ReversalReachable
variable {V : Type*}

/-- `ReversalReachable P P'` holds if `P'` can be obtained from `P` by a finite sequence of
autonomous set reversals. -/
def ReversalReachable (P P' : Digraph V) : Prop :=
  Relation.ReflTransGen
    (fun Q₁ Q₂ : Digraph V ↦ ∃ A : Set V, IsAutonomous Q₁ A ∧ Q₂ = reverseAutonomous Q₁ A) P P'
/-- Definitional unfolding of `ReversalReachable`. -/
lemma reversalReachable_def (P P' : Digraph V) : ReversalReachable P P' =
    Relation.ReflTransGen (fun Q₁ Q₂ : Digraph V ↦
      ∃ A : Set V, IsAutonomous Q₁ A ∧ Q₂ = reverseAutonomous Q₁ A) P P' := rfl
/-- Equivalence unfolding `ReversalReachable`. -/
theorem reversalReachable_iff {P P' : Digraph V} : ReversalReachable P P' ↔
    Relation.ReflTransGen (fun Q₁ Q₂ : Digraph V ↦
      ∃ A : Set V, IsAutonomous Q₁ A ∧ Q₂ = reverseAutonomous Q₁ A) P P' := .rfl
/-- `ReversalReachable` is reflexive. -/
@[refl] theorem ReversalReachable.refl (P : Digraph V) : ReversalReachable P P :=
  Relation.ReflTransGen.refl
/-- `ReversalReachable` is transitive. -/
@[trans] theorem ReversalReachable.trans {P₁ P₂ P₃ : Digraph V}
    (h₁ : ReversalReachable P₁ P₂) (h₂ : ReversalReachable P₂ P₃) : ReversalReachable P₁ P₃ :=
  Relation.ReflTransGen.trans h₁ h₂
/-- A single autonomous reversal yields a one-step reachability relation. -/
theorem ReversalReachable.step {P : Digraph V} {A : Set V} (hA : IsAutonomous P A) :
    ReversalReachable P (reverseAutonomous P A) := .single ⟨A, hA, rfl⟩
/-- `ReversalReachable` is symmetric. -/
@[symm] theorem ReversalReachable.symm {P P' : Digraph V} (h : ReversalReachable P P') :
    ReversalReachable P' P := by
  induction h with
  | refl => exact .refl _
  | @tail _ _ _ hstep _ =>
    rcases hstep with ⟨_, hA, rfl⟩
    exact (ReversalReachable.step hA.isAutonomous_reverseAutonomous).trans
      (by rwa [reverseAutonomous_reverseAutonomous])
/-- Reversal reachability preserves being a strict partial order. -/
theorem ReversalReachable.isStrictPartialOrder {P P' : Digraph V}
    (h : ReversalReachable P P') (hP : IsStrictPartialOrder P) : IsStrictPartialOrder P' := by
  induction h with
  | refl => exact hP
  | @tail _ _ _ hstep ih =>
    rcases hstep with ⟨_, hA, rfl⟩; exact hA.isStrictPartialOrder_reverseAutonomous ih
/-- Reversal reachability preserves comparability graphs. -/
theorem ReversalReachable.comparabilityGraph_eq {P P' : Digraph V} (h : ReversalReachable P P') :
    comparabilityGraph P' = comparabilityGraph P := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    rcases hstep with ⟨A, _, rfl⟩; exact (comparabilityGraph_reverseAutonomous _ A).trans ih
/-- Characterization of `ReversalReachable P P'` by an explicit finite sequence of autonomous
reversals. -/
theorem reversalReachable_iff_exists_seq {P P' : Digraph V} :
    ReversalReachable P P' ↔
      ∃ k : ℕ, ∃ seq : Fin (k + 1) → Digraph V,
        seq 0 = P ∧ seq ⟨k, Nat.lt_succ_self k⟩ = P' ∧
          ∀ i : Fin k, ∃ A : Set V, IsAutonomous (seq i.castSucc) A ∧
            seq i.succ = reverseAutonomous (seq i.castSucc) A := by
  constructor
  · intro h; induction h with
    | refl => exact ⟨0, fun _ ↦ P, rfl, rfl, Fin.elim0⟩
    | @tail _ Q' _ hstep ih =>
      rcases ih with ⟨k, seq, h0, hk, hseq⟩
      refine ⟨k + 1, fun i ↦ if hi : i.1 ≤ k then seq ⟨i.1, Nat.lt_succ_of_le hi⟩ else Q',
        by simp [h0], by simp, fun i ↦ ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ i.2) with hi | heq
      · simp only [show i.castSucc.1 ≤ k by simp; omega, ↓reduceDIte,
          show i.succ.1 ≤ k by simp; omega]; exact hseq ⟨i.1, hi⟩
      · simp only [show i.castSucc.1 ≤ k by simp [heq], ↓reduceDIte,
          show ¬ (i.succ.1 ≤ k) by simp [heq]]
        rwa [show (⟨i.castSucc.1, Nat.lt_succ_of_le (by simp [heq])⟩ : Fin (k + 1)) =
          ⟨k, Nat.lt_succ_self k⟩ from Fin.ext heq, hk]
  · rintro ⟨k, seq, h0, hk, hseq⟩; induction k generalizing P with
    | zero => rw [← h0, ← hk]; exact .refl _
    | succ k ih =>
      obtain ⟨A, hA, h1⟩ := hseq 0
      rw [show (0 : Fin (k + 1)).castSucc = 0 from rfl, h0] at hA h1
      exact (ReversalReachable.step hA).trans
        (h1 ▸ ih (fun j ↦ seq j.succ) rfl hk (fun i ↦ hseq i.succ))

private def spliceDigraph (P : Digraph V) (C : Set V) (Q' : Digraph C) : Digraph V where
  Adj u v := (∃ (hu : u ∈ C) (hv : v ∈ C), Q'.Adj ⟨u, hu⟩ ⟨v, hv⟩) ∨
    (¬ (u ∈ C ∧ v ∈ C) ∧ P.Adj u v)
private lemma spliceDigraph_adj_of_mem {P : Digraph V} {C : Set V} {Q' : Digraph C}
    {u v : V} (hu : u ∈ C) (hv : v ∈ C) :
    (spliceDigraph P C Q').Adj u v ↔ Q'.Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
  ⟨fun h ↦ h.elim (fun ⟨_, _, hq⟩ ↦ hq) (fun h ↦ (h.1 ⟨hu, hv⟩).elim), (.inl ⟨hu, hv, ·⟩)⟩
private lemma spliceDigraph_adj_of_not_mem {P : Digraph V} {C : Set V} {Q' : Digraph C}
    {u v : V} (h : ¬ (u ∈ C ∧ v ∈ C)) : (spliceDigraph P C Q').Adj u v ↔ P.Adj u v :=
  ⟨fun h' ↦ h'.elim (fun ⟨hu, hv, _⟩ ↦ (h ⟨hu, hv⟩).elim) (·.2), (.inr ⟨h, ·⟩)⟩
private lemma spliceDigraph_induce (P : Digraph V) (C : Set V) (Q' : Digraph C) :
    (spliceDigraph P C Q').induce C = Q' := by
  ext ⟨u, hu⟩ ⟨v, hv⟩; exact (Digraph.induce_adj ..).trans (spliceDigraph_adj_of_mem hu hv)
private lemma reverseAutonomous_spliceDigraph (P : Digraph V) (C : Set V) (Q' : Digraph C)
    (B : Set C) : reverseAutonomous (spliceDigraph P C Q') (Subtype.val '' B) =
      spliceDigraph P C (reverseAutonomous Q' B) := by
  ext u v; by_cases hu : u ∈ C <;> by_cases hv : v ∈ C
  · have hmem : ∀ {x} (hx : x ∈ C), x ∈ Subtype.val '' B ↔ (⟨x, hx⟩ : C) ∈ B := fun hx ↦
      ⟨fun ⟨_, ha, heq⟩ ↦ heq ▸ ha, fun h ↦ ⟨⟨_, hx⟩, h, rfl⟩⟩
    simp [spliceDigraph_adj_of_mem hu hv, spliceDigraph_adj_of_mem hv hu, hmem hu, hmem hv]
  all_goals
    have hnotC : ¬ (u ∈ C ∧ v ∈ C) := by tauto
    have hnotB : ¬ (u ∈ Subtype.val '' B ∧ v ∈ Subtype.val '' B) := by
      rintro ⟨⟨a, _, rfl⟩, ⟨b, _, rfl⟩⟩; exact hnotC ⟨a.2, b.2⟩
    simp only [reverseAutonomous_adj, spliceDigraph_adj_of_not_mem hnotC]; tauto

/-- Lifting lemma: any autonomous-reversal sequence on `P.induce C` where `C` is autonomous in `P`
lifts to an autonomous-reversal sequence on `P` changing only arcs inside `C × C`. -/
theorem ReversalReachable.induce_lift {P : Digraph V} {C : Set V} {Q' : Digraph C}
    (hC : IsAutonomous P C) (hreach : ReversalReachable (P.induce C) Q') :
    ∃ P' : Digraph V, ReversalReachable P P' ∧ P'.induce C = Q' ∧
      ∀ ⦃u v : V⦄, ¬ (u ∈ C ∧ v ∈ C) → (P'.Adj u v ↔ P.Adj u v) := by
  refine ⟨spliceDigraph P C Q', ?_, spliceDigraph_induce P C Q',
    fun _ _ h ↦ spliceDigraph_adj_of_not_mem h⟩
  induction hreach with
  | refl => rw [show spliceDigraph P C (P.induce C) = P from by
      ext u v; by_cases hu : u ∈ C <;> by_cases hv : v ∈ C
      · simp [spliceDigraph_adj_of_mem hu hv]
      all_goals exact spliceDigraph_adj_of_not_mem (by tauto)]
  | @tail Q₁ Q₂ _ hstep ih =>
    rcases hstep with ⟨B, _, rfl⟩
    have hC₁ : IsAutonomous (spliceDigraph P C Q₁) C :=
      ⟨hC.nonempty, fun v hv a₁ a₂ ha₁ ha₂ ↦ by
        simp only [spliceDigraph_adj_of_not_mem (fun h ↦ hv h.1),
          spliceDigraph_adj_of_not_mem (fun h ↦ hv h.2)]
        exact ⟨hC.adj_left_iff hv ha₁ ha₂, hC.adj_right_iff hv ha₁ ha₂⟩⟩
    rw [← reverseAutonomous_spliceDigraph]
    exact ih.trans (.step (hC₁.induce_val_image (by rwa [spliceDigraph_induce])))

end ReversalReachable

/-! ### 4. Gallai's Rainbow-Free 3-Coloring Connectivity Theorem -/

section GallaiThreeColoring

/-- Three edge colors for Gallai's decomposition: `b` (same orientation), `r` (opposite
orientation), and `w` (incomparable). -/
inductive EdgeColor : Type
  | b | r | w
  deriving DecidableEq
/-- The monochromatic simple graph of edges assigned color `k` by `c`. -/
def colorGraph {V : Type*} (c : V → V → EdgeColor) (k : EdgeColor) : SimpleGraph V where
  Adj u v := u ≠ v ∧ c u v = k ∧ c v u = k
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
/-- Adjacency characterization for `colorGraph c k`. -/
@[simp, grind =] theorem colorGraph_adj {V : Type*} (c : V → V → EdgeColor) (k : EdgeColor)
    (u v : V) : (colorGraph c k).Adj u v ↔ u ≠ v ∧ c u v = k ∧ c v u = k := .rfl

private lemma color_eq_of_connectedComponentMk_eq {V : Type*} (c : V → V → EdgeColor)
    (hc_symm : ∀ u v : V, c u v = c v u)
    (hc_nr : ∀ ⦃x y z : V⦄, x ≠ y → y ≠ z → x ≠ z →
      c x y = c y z ∨ c y z = c x z ∨ c x y = c x z) {k : EdgeColor} {u₁ u₂ v : V}
    (hcomp : (colorGraph c k).connectedComponentMk u₁ = (colorGraph c k).connectedComponentMk u₂)
    (hne : (colorGraph c k).connectedComponentMk u₁ ≠ (colorGraph c k).connectedComponentMk v) :
    c u₁ v = c u₂ v := by
  have hne_col : ∀ {x}, (colorGraph c k).connectedComponentMk x ≠
      (colorGraph c k).connectedComponentMk v → c x v ≠ k := fun hx h ↦
    hx (ConnectedComponent.connectedComponentMk_eq_of_adj
      ⟨fun heq ↦ hx (congrArg _ heq), h, (hc_symm _ v).symm.trans h⟩)
  obtain ⟨p⟩ := ConnectedComponent.exact hcomp; induction p with
  | nil => rfl
  | @cons _ _ _ hadj q ih =>
    have hbv_ne := ConnectedComponent.connectedComponentMk_eq_of_adj hadj ▸ hne
    rcases hc_nr hadj.1 (fun heq ↦ hbv_ne (congrArg _ heq)) (fun heq ↦ hne (congrArg _ heq)) with
      h1 | h2 | h3
    exacts [absurd (h1.symm.trans hadj.2.1) (hne_col hbv_ne),
      h2.symm.trans (ih (ConnectedComponent.sound q.reachable) hbv_ne),
      absurd (h3.symm.trans hadj.2.1) (hne_col hne)]

private lemma exists_not_connected_colorGraph_aux :
    ∀ (n : ℕ) {W : Type*} [Fintype W], Fintype.card W = n → 2 ≤ n →
      ∀ (c : W → W → EdgeColor), (∀ u v : W, c u v = c v u) →
        (∀ ⦃x y z : W⦄, x ≠ y → y ≠ z → x ≠ z →
          c x y = c y z ∨ c y z = c x z ∨ c x y = c x z) →
        ∃ k : EdgeColor, ¬ (colorGraph c k).Connected := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W instFin hcard h2 c hc_symm hc_nr; classical
    rcases eq_or_lt_of_le h2 with rfl | hn3
    · obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card W)
      have : Nontrivial W := ⟨⟨x, y, hxy⟩⟩
      obtain ⟨k, hk_ne⟩ : ∃ k : EdgeColor, k ≠ c x y := by
        cases c x y <;> first | exact ⟨.r, by decide⟩ | exact ⟨.b, by decide⟩
      refine ⟨k, fun hconn ↦ ?_⟩
      obtain ⟨z, hz⟩ := hconn.preconnected.exists_adj_of_nontrivial x
      have hle : ({x, y, z} : Finset W).card ≤ Fintype.card W := card_le_univ _
      rw [card_insert_of_notMem (by simp [hxy, hz.1]),
        card_pair (fun (h : y = z) ↦ hk_ne (h ▸ hz.2.1.symm))] at hle; omega
    · by_contra hnot; push Not at hnot
      obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W)
      let W' := {u : W // u ≠ v}; let c' : W' → W' → EdgeColor := fun x y ↦ c x.1 y.1
      have hcard' : Fintype.card W' = n - 1 := by
        rw [show Fintype.card W' = Fintype.card {u : W // ¬ u = v} from rfl,
          Fintype.card_subtype_compl, show Fintype.card {u : W // u = v} = 1 from
            Fintype.card_eq_one_iff.mpr ⟨⟨v, rfl⟩, fun ⟨_, hu⟩ ↦ Subtype.ext hu⟩, hcard]
      have hc'_symm : ∀ x y : W', c' x y = c' y x := fun x y ↦ hc_symm x.1 y.1
      have hc'_nr : ∀ ⦃x y z : W'⦄, x ≠ y → y ≠ z → x ≠ z → c' x y = c' y z ∨
          c' y z = c' x z ∨ c' x y = c' x z := fun _ _ _ h1 h2 h3 ↦ hc_nr
        (Subtype.coe_ne_coe.mpr h1) (Subtype.coe_ne_coe.mpr h2) (Subtype.coe_ne_coe.mpr h3)
      obtain ⟨k₀, hk₀⟩ := ih (n - 1) (by omega) hcard' (by omega) c' hc'_symm hc'_nr
      let G₀ := colorGraph c' k₀
      have : Nonempty W' := Fintype.card_pos_iff.mp (by omega)
      have : Nontrivial G₀.ConnectedComponent := not_subsingleton_iff_nontrivial.mp
        fun hsub ↦ hk₀ ⟨SimpleGraph.subsingleton_connectedComponent_iff.mp hsub⟩
      have hreach_v : ∀ C : G₀.ConnectedComponent,
          ∃ w : W', G₀.connectedComponentMk w = C ∧ c v w.1 = k₀ := fun C ↦ by
        obtain ⟨x, rfl⟩ := C.exists_rep
        suffices ∀ {z w : W}, (colorGraph c k₀).Walk z w → w = x.1 →
            (∃ hz : z ≠ v, G₀.connectedComponentMk ⟨z, hz⟩ = G₀.connectedComponentMk x) ∨
              ∃ u : W', G₀.connectedComponentMk u = G₀.connectedComponentMk x ∧ c v u.1 = k₀ from
          (this ((hnot k₀).preconnected v x.1).some rfl).elim (fun ⟨h, _⟩ ↦ absurd rfl h) id
        intro _ _ q; induction q with
        | nil => rintro rfl; exact .inl ⟨x.2, rfl⟩
        | @cons a b _ hadj _ ihq =>
          intro h; rcases ihq h with ⟨hb, hcb⟩ | hw
          · exact if ha : a = v then .inr ⟨⟨b, hb⟩, hcb, ha ▸ hadj.2.1⟩ else
              .inl ⟨ha, (ConnectedComponent.connectedComponentMk_eq_of_adj
                (⟨Subtype.coe_ne_coe.mp hadj.1, hadj.2⟩ : G₀.Adj ⟨a, ha⟩ ⟨b, hb⟩)).trans hcb⟩
          · exact .inr hw
      have hbridge : ∀ ⦃x y : W'⦄ ⦃k : EdgeColor⦄,
          G₀.connectedComponentMk x ≠ G₀.connectedComponentMk y →
          c v x.1 = k₀ → c v y.1 = k → k ≠ k₀ → c x.1 y.1 = k := fun x y k hne hvx hvy hk_ne ↦ by
        have hxy : x.1 ≠ y.1 := fun h ↦ hne (congrArg G₀.connectedComponentMk (Subtype.ext h))
        have hnk : c x.1 y.1 ≠ k₀ := fun h ↦ hne <| ConnectedComponent.sound <|
          SimpleGraph.Adj.reachable (G := G₀)
            ⟨Subtype.coe_ne_coe.mp hxy, h, (hc_symm x.1 y.1).symm.trans h⟩
        rcases hc_nr x.2.symm hxy y.2.symm with h1 | h2 | h3
        exacts [absurd (h1.symm.trans hvx) hnk, h2.trans hvy,
          absurd (hvy.symm.trans (h3.symm.trans hvx)) hk_ne]
      obtain ⟨k₁, k₂, hk₁₀, hk₂₀, hk₁₂⟩ : ∃ k₁ k₂, k₁ ≠ k₀ ∧ k₂ ≠ k₀ ∧ k₁ ≠ k₂ := by
        cases k₀ <;> first
          | exact ⟨.r, .w, by decide⟩ | exact ⟨.b, .w, by decide⟩ | exact ⟨.b, .r, by decide⟩
      have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨u₁, hu₁⟩ := (hnot k₁).preconnected.exists_adj_of_nontrivial v
      obtain ⟨u₂, hu₂⟩ := (hnot k₂).preconnected.exists_adj_of_nontrivial v
      let a : W' := ⟨u₁, hu₁.1.symm⟩; let b : W' := ⟨u₂, hu₂.1.symm⟩
      let eqc := @color_eq_of_connectedComponentMk_eq W' c' hc'_symm hc'_nr k₀
      by_cases hab : G₀.connectedComponentMk a = G₀.connectedComponentMk b
      · obtain ⟨D, hD⟩ := exists_ne (G₀.connectedComponentMk a); obtain ⟨wd, h1, h2⟩ := hreach_v D
        exact hk₁₂ <| (hbridge (h1.symm ▸ hD) h2 hu₁.2.1 hk₁₀).symm.trans <|
          (hc_symm wd.1 a.1).trans <| (eqc hab (h1.symm ▸ hD.symm)).trans <|
            (hc_symm b.1 wd.1).trans (hbridge (h1.symm ▸ hab ▸ hD) h2 hu₂.2.1 hk₂₀)
      · obtain ⟨wa, h1a, h2a⟩ := hreach_v (G₀.connectedComponentMk a)
        obtain ⟨wb, h1b, h2b⟩ := hreach_v (G₀.connectedComponentMk b)
        exact hk₁₂ <| (hbridge (h1b.symm ▸ Ne.symm hab) h2b hu₁.2.1 hk₁₀).symm.trans <|
          (eqc h1b.symm (Ne.symm hab)).symm.trans <| (hc_symm b.1 a.1).trans <|
            (eqc h1a.symm hab).trans (hbridge (h1a.symm ▸ hab) h2a hu₂.2.1 hk₂₀)

/-- **Gallai's rainbow-free 3-coloring connectivity theorem**: for any finite type `V` with
`2 ≤ Fintype.card V` and any symmetric 3-edge-coloring `c : V → V → EdgeColor` without rainbow
triangles on distinct triples, at least one monochromatic subgraph `colorGraph c k` is
disconnected. -/
theorem exists_not_connected_colorGraph {V : Type*} [Fintype V] (hcard : 2 ≤ Fintype.card V)
    (c : V → V → EdgeColor) (hc_symm : ∀ u v : V, c u v = c v u)
    (hc_no_rainbow : ∀ ⦃x y z : V⦄, x ≠ y → y ≠ z → x ≠ z →
      c x y = c y z ∨ c y z = c x z ∨ c x y = c x z) :
    ∃ k : EdgeColor, ¬ (colorGraph c k).Connected :=
  exists_not_connected_colorGraph_aux (Fintype.card V) rfl hcard c hc_symm hc_no_rainbow

end GallaiThreeColoring

/-! ### 5. Theorem 21: Gallai's Autonomous Reversal Theorem -/

section GallaiTheorem21
variable {V : Type*}

private lemma areComparable_iff_of_comparabilityGraph_eq {P Q : Digraph V}
    (hP : IsStrictPartialOrder P) (hQ : IsStrictPartialOrder Q)
    (hcomp : comparabilityGraph P = comparabilityGraph Q) {u v : V} :
    AreComparable P u v ↔ AreComparable Q u v := by
  rw [← comparabilityGraph_adj_of_isLoopless hP.isLoopless, hcomp,
    comparabilityGraph_adj_of_isLoopless hQ.isLoopless]
private noncomputable def pairColor (P P' : Digraph V) (u v : V) : EdgeColor := by classical
  exact if (P.Adj u v ∧ P'.Adj u v) ∨ (P.Adj v u ∧ P'.Adj v u) then .b
    else if (P.Adj u v ∧ P'.Adj v u) ∨ (P.Adj v u ∧ P'.Adj u v) then .r else .w
private lemma pairColor_symm (P P' : Digraph V) (u v : V) :
    pairColor P P' u v = pairColor P P' v u := by
  classical simp only [pairColor]; split_ifs <;> first | rfl | exfalso; tauto
private lemma pairColor_eq_b_iff {P P' : Digraph V} (u v : V) :
    pairColor P P' u v = .b ↔ (P.Adj u v ∧ P'.Adj u v) ∨ (P.Adj v u ∧ P'.Adj v u) := by
  classical simp only [pairColor]; split_ifs with h1 <;> simp [h1]
private lemma pairColor_eq_r_iff {P P' : Digraph V}
    (hP : IsStrictPartialOrder P) (hP' : IsStrictPartialOrder P') (u v : V) :
    pairColor P P' u v = .r ↔ (P.Adj u v ∧ P'.Adj v u) ∨ (P.Adj v u ∧ P'.Adj u v) := by
  classical simp only [pairColor]; split_ifs with h1 h2
  · simp only [false_iff]; rintro (⟨huv, hvu'⟩ | ⟨hvu, huv'⟩) <;> rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    exacts [hP'.not_adj_symm hb hvu', hP.not_adj_symm huv ha,
      hP.not_adj_symm ha hvu, hP'.not_adj_symm huv' hb]
  all_goals simp [h2]
private lemma pairColor_eq_w_iff {P P' : Digraph V}
    (hP : IsStrictPartialOrder P) (hP' : IsStrictPartialOrder P')
    (hcomp : comparabilityGraph P = comparabilityGraph P') (u v : V) :
    pairColor P P' u v = .w ↔ ¬ AreComparable P u v := by
  classical simp only [pairColor]
  have hcp := areComparable_iff_of_comparabilityGraph_eq hP hP' hcomp (u := u) (v := v)
  simp only [areComparable_iff] at hcp ⊢; split_ifs <;> simp <;> tauto
private lemma pairColor_no_rainbow {P P' : Digraph V}
    (hP : IsStrictPartialOrder P) (hP' : IsStrictPartialOrder P')
    (hcomp : comparabilityGraph P = comparabilityGraph P') :
    ∀ ⦃x y z : V⦄, x ≠ y → y ≠ z → x ≠ z →
      pairColor P P' x y = pairColor P P' y z ∨ pairColor P P' y z = pairColor P P' x z ∨
        pairColor P P' x y = pairColor P P' x z := by
  have aux : ∀ a b d : V, pairColor P P' a b = .b → pairColor P P' b d = .r →
      pairColor P P' a d = .w → False := fun a b d hb hr hw ↦ by
    have hnw := (pairColor_eq_w_iff hP hP' hcomp a d).mp hw
    have hnw' := (areComparable_iff_of_comparabilityGraph_eq hP hP' hcomp).not.mp hnw
    rcases (pairColor_eq_b_iff a b).mp hb with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
      rcases (pairColor_eq_r_iff hP hP' b d).mp hr with ⟨h2, h2'⟩ | ⟨h2, h2'⟩
    exacts [hnw (.inl (hP.trans h1 h2)), hnw' (.inl (hP'.trans h1' h2')),
      hnw' (.inr (hP'.trans h2' h1')), hnw (.inr (hP.trans h2 h1))]
  intro x y z _ _ _; by_contra hnot; push Not at hnot; rcases hnot with ⟨h12, h23, h13⟩
  rcases h1 : pairColor P P' x y with _ | _ | _ <;>
    rcases h2 : pairColor P P' y z with _ | _ | _ <;>
    rcases h3 : pairColor P P' x z with _ | _ | _ <;> simp_all only [ne_eq, not_true_eq_false]
  exacts [aux x y z h1 h2 h3, aux y x z (by rwa [pairColor_symm]) h3 h2,
    aux z y x (by rwa [pairColor_symm]) (by rwa [pairColor_symm]) (by rwa [pairColor_symm]),
    aux z x y (by rwa [pairColor_symm]) h1 (by rwa [pairColor_symm]),
    aux y z x h2 (by rwa [pairColor_symm]) (by rwa [pairColor_symm]),
    aux x z y h3 (by rwa [pairColor_symm]) h1]

private lemma card_supp_lt_of_not_connected [Finite V]
    {G : SimpleGraph V} (hdisc : ¬ G.Connected) (c : G.ConnectedComponent) :
    Nat.card c.supp < Nat.card V := by
  obtain ⟨u, _⟩ := c.nonempty_supp; have : Nonempty V := ⟨u⟩
  have : Nontrivial G.ConnectedComponent := not_subsingleton_iff_nontrivial.mp fun hsub ↦
    hdisc ⟨SimpleGraph.subsingleton_connectedComponent_iff.mp hsub⟩
  obtain ⟨c', hc'⟩ := exists_ne c; obtain ⟨w, hw⟩ := c'.nonempty_supp
  have hlt := Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr fun (heq : c.supp = Set.univ) ↦
    hc' (ConnectedComponent.eq_of_common_vertex hw (heq ▸ Set.mem_univ w))) (Set.toFinite Set.univ)
  rwa [← Nat.card_coe_set_eq, Set.ncard_univ] at hlt

private lemma isAutonomous_supp_of_adj_step {G : SimpleGraph V} {Q : Digraph V}
    (c : G.ConnectedComponent)
    (hstep : ∀ ⦃v x z : V⦄, v ∉ c.supp → x ∈ c.supp → G.Adj x z →
      (Q.Adj v x ↔ Q.Adj v z) ∧ (Q.Adj x v ↔ Q.Adj z v)) : IsAutonomous Q c.supp := by
  refine ⟨c.nonempty_supp, fun v hv a₁ a₂ ha₁ ha₂ ↦ ?_⟩
  obtain ⟨p⟩ := ConnectedComponent.exact (ha₁.trans ha₂.symm)
  suffices ∀ {x y : V}, x ∈ c.supp → G.Walk x y →
      (Q.Adj v x ↔ Q.Adj v y) ∧ (Q.Adj x v ↔ Q.Adj y v) from this ha₁ p
  intro _ _ hx q; induction q with
  | nil => exact ⟨.rfl, .rfl⟩
  | @cons _ _ _ hadj _ ih =>
    have h1 := hstep hv hx hadj; have h2 := ih ((c.mem_supp_congr_adj hadj).mp hx)
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

private lemma patch_components [Finite V] {G : SimpleGraph V} {P' : Digraph V} :
    ∀ k : ℕ, ∀ {Q : Digraph V},
      (∀ c : G.ConnectedComponent, IsAutonomous Q c.supp) →
      (∀ u v : V, G.connectedComponentMk u ≠ G.connectedComponentMk v → (Q.Adj u v ↔ P'.Adj u v)) →
      (∀ c : G.ConnectedComponent, ReversalReachable (Q.induce c.supp) (P'.induce c.supp)) →
      {c : G.ConnectedComponent | Q.induce c.supp ≠ P'.induce c.supp}.ncard = k →
      ReversalReachable Q P' := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro Q hauto hbetween hIH hk; classical
    let diff : Set G.ConnectedComponent := {c | Q.induce c.supp ≠ P'.induce c.supp}
    rcases diff.eq_empty_or_nonempty with hne | ⟨c₀, hc₀⟩
    · rw [show Q = P' from by
        ext u v; by_cases hcomp : G.connectedComponentMk u = G.connectedComponentMk v
        · simpa [Digraph.induce_adj] using congrArg
            (fun D : Digraph _ ↦ D.Adj ⟨u, rfl⟩ ⟨v, hcomp.symm⟩)
            (by_contra fun hc ↦ (Set.eq_empty_iff_forall_notMem.mp hne _) hc)
        · exact hbetween u v hcomp]
    · obtain ⟨Q', hQQ', hQ'c₀, hQ'out⟩ := (hIH c₀).induce_lift (hauto c₀)
      have hauto' : ∀ c : G.ConnectedComponent, IsAutonomous Q' c.supp := fun c ↦
        ⟨c.nonempty_supp, fun v hv a₁ a₂ ha₁ ha₂ ↦ by
          have hnot : ∀ a ∈ c.supp, ¬ (v ∈ c₀.supp ∧ a ∈ c₀.supp) := fun a ha ⟨hv₀, ha₀⟩ ↦
            hv ((ConnectedComponent.eq_of_common_vertex ha ha₀).symm ▸ hv₀)
          rw [hQ'out (hnot a₁ ha₁), hQ'out (hnot a₂ ha₂),
            hQ'out (fun h ↦ hnot a₁ ha₁ ⟨h.2, h.1⟩), hQ'out (fun h ↦ hnot a₂ ha₂ ⟨h.2, h.1⟩)]
          exact ⟨(hauto c).adj_left_iff hv ha₁ ha₂, (hauto c).adj_right_iff hv ha₁ ha₂⟩⟩
      have hind_eq : ∀ c ≠ c₀, Q'.induce c.supp = Q.induce c.supp := fun c hc ↦ by
        ext ⟨x, hx⟩ ⟨y, _⟩; simp only [Digraph.induce_adj]
        exact hQ'out fun h ↦ Set.disjoint_left.mp
          (SimpleGraph.pairwise_disjoint_supp_connectedComponent G hc) hx h.1
      let diff' : Set G.ConnectedComponent := {c | Q'.induce c.supp ≠ P'.induce c.supp}
      have hssub : diff' ⊂ diff := ⟨fun c (hc : Q'.induce c.supp ≠ P'.induce c.supp) ↦
        if h : c = c₀ then (hc (h ▸ hQ'c₀)).elim else by rwa [hind_eq c h] at hc,
        fun hsub ↦ hsub hc₀ hQ'c₀⟩
      exact hQQ'.trans (ih diff'.ncard (hk ▸ Set.ncard_lt_ncard hssub (Set.toFinite _)) hauto'
        (fun u v hne ↦ (hQ'out fun ⟨hu₀, hv₀⟩ ↦ hne (hu₀.trans hv₀.symm)).trans
          (hbetween u v hne))
        (fun c ↦ if hc : c = c₀ then by subst hc; rw [hQ'c₀] else by rw [hind_eq c hc]; exact hIH c)
        rfl)

private lemma reversalReachable_of_not_connected_r [Finite V]
    {P P' : Digraph V} (hP : IsStrictPartialOrder P) (hP' : IsStrictPartialOrder P')
    (hcomp : comparabilityGraph P = comparabilityGraph P')
    (hIH : ∀ c : (colorGraph (pairColor P P') .r).ConnectedComponent,
      ReversalReachable (P.induce c.supp) (P'.induce c.supp)) : ReversalReachable P P' := by
  let Gr := colorGraph (pairColor P P') .r
  have hsymm := pairColor_symm P P'; have hnr := pairColor_no_rainbow hP hP' hcomp
  have hbetween : ∀ u v : V, Gr.connectedComponentMk u ≠ Gr.connectedComponentMk v →
      (P.Adj u v ↔ P'.Adj u v) := fun u v hne ↦ by
    cases hcol : pairColor P P' u v
    · rcases (pairColor_eq_b_iff u v).mp hcol with ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [iff_of_true h1 h2, iff_of_false (hP.not_adj_symm h1) (hP'.not_adj_symm h2)]
    · exact absurd (ConnectedComponent.connectedComponentMk_eq_of_adj (⟨fun heq ↦
        hne (congrArg _ heq), hcol, (hsymm u v).symm.trans hcol⟩ : Gr.Adj u v)) hne
    · have hnw := (pairColor_eq_w_iff hP hP' hcomp u v).mp hcol
      exact iff_of_false (hnw ∘ .inl)
        (((areComparable_iff_of_comparabilityGraph_eq hP hP' hcomp).not.mp hnw) ∘ .inl)
  refine patch_components _ (fun c ↦ isAutonomous_supp_of_adj_step c fun {v x z} hv hx hadj ↦ ?_)
    hbetween hIH rfl
  have hvx_eq := (hsymm v x).trans ((color_eq_of_connectedComponentMk_eq (pairColor P P') hsymm hnr
    (ConnectedComponent.connectedComponentMk_eq_of_adj hadj)
    (Ne.symm (by rw [hx]; exact hv))).trans (hsymm z v))
  cases hcol : pairColor P P' v x
  · have hr := (pairColor_eq_r_iff hP hP' x z).mp hadj.2.1
    rcases (pairColor_eq_b_iff v x).mp hcol with ⟨hvx, hvx'⟩ | ⟨hxv, hxv'⟩ <;>
      rcases (pairColor_eq_b_iff v z).mp (hvx_eq.symm.trans hcol) with ⟨hvz, hvz'⟩ | ⟨hzv, hzv'⟩
    · exact ⟨iff_of_true hvx hvz, iff_of_false (hP.not_adj_symm hvx) (hP.not_adj_symm hvz)⟩
    · exact (hr.elim (fun h ↦ hP.not_adj_symm h.1 (hP.trans hzv hvx))
        (fun h ↦ hP'.not_adj_symm h.2 (hP'.trans hzv' hvx'))).elim
    · exact (hr.elim (fun h ↦ hP'.not_adj_symm h.2 (hP'.trans hxv' hvz'))
        (fun h ↦ hP.not_adj_symm h.1 (hP.trans hxv hvz))).elim
    · exact ⟨iff_of_false (hP.not_adj_symm hxv) (hP.not_adj_symm hzv), iff_of_true hxv hzv⟩
  · exact absurd ((c.mem_supp_congr_adj ⟨fun (h : v = x) ↦ hv (h ▸ hx), hcol,
      (hsymm v x).symm.trans hcol⟩).mpr hx) hv
  · have hnx := (pairColor_eq_w_iff hP hP' hcomp v x).mp hcol
    have hnz := (pairColor_eq_w_iff hP hP' hcomp v z).mp (hvx_eq.symm.trans hcol)
    exact ⟨iff_of_false (hnx ∘ .inl) (hnz ∘ .inl), iff_of_false (hnx ∘ .inr) (hnz ∘ .inr)⟩

private def compOrder (G : SimpleGraph V) (Q : Digraph V) : Digraph G.ConnectedComponent where
  Adj c₁ c₂ := c₁ ≠ c₂ ∧ ∃ u ∈ c₁.supp, ∃ v ∈ c₂.supp, Q.Adj u v
private lemma w_comp_isAutonomous {P Q : Digraph V} (hP : IsStrictPartialOrder P)
    (hQ : IsStrictPartialOrder Q) (hcomp : comparabilityGraph Q = comparabilityGraph P)
    (c : (incomparabilityGraph P).ConnectedComponent) : IsAutonomous Q c.supp :=
  isAutonomous_supp_of_adj_step c fun {v x z} hv hx hadj ↦ by
    have hcmp : ∀ w ∈ c.supp, AreComparable Q v w := fun w hw ↦ by
      rw [areComparable_iff_of_comparabilityGraph_eq hQ hP hcomp,
        ← not_incomparabilityGraph_adj_iff_areComparable (fun (h : v = w) ↦ hv (h ▸ hw))]
      exact fun h ↦ hv ((c.mem_supp_congr_adj h).mpr hw)
    have hnxz : ¬ AreComparable Q x z := by
      rw [areComparable_iff_of_comparabilityGraph_eq hQ hP hcomp,
        ← not_incomparabilityGraph_adj_iff_areComparable hadj.ne, not_not]; exact hadj
    rcases hcmp x hx with hvx | hxv <;>
      rcases hcmp z ((c.mem_supp_congr_adj hadj).mp hx) with hvz | hzv
    exacts [⟨iff_of_true hvx hvz, iff_of_false (hQ.not_adj_symm hvx) (hQ.not_adj_symm hvz)⟩,
      absurd (.inr (hQ.trans hzv hvx)) hnxz, absurd (.inl (hQ.trans hxv hvz)) hnxz,
      ⟨iff_of_false (hQ.not_adj_symm hxv) (hQ.not_adj_symm hzv), iff_of_true hxv hzv⟩]
private lemma compOrder_adj_iff_forall {P Q : Digraph V}
    (hauto : ∀ c : (incomparabilityGraph P).ConnectedComponent, IsAutonomous Q c.supp)
    {c₁ c₂ : (incomparabilityGraph P).ConnectedComponent} (hne : c₁ ≠ c₂) :
    (compOrder (incomparabilityGraph P) Q).Adj c₁ c₂ ↔ ∀ u ∈ c₁.supp, ∀ v ∈ c₂.supp, Q.Adj u v := by
  refine ⟨fun ⟨_, _, hu₀, _, hv₀, hadj⟩ u hu v hv ↦ ?_, fun hall ↦ ?_⟩
  · exact ((hauto c₂).adj_left_iff (fun h ↦ hne (ConnectedComponent.eq_of_common_vertex hu h))
      hv₀ hv).mp (((hauto c₁).adj_right_iff
        (fun h ↦ hne (ConnectedComponent.eq_of_common_vertex h hv₀)) hu₀ hu).mp hadj)
  · obtain ⟨u, hu⟩ := c₁.nonempty_supp; obtain ⟨v, hv⟩ := c₂.nonempty_supp
    exact ⟨hne, u, hu, v, hv, hall u hu v hv⟩
private lemma isStrictLinearOrder_compOrder {P Q : Digraph V}
    (hP : IsStrictPartialOrder P) (hQ : IsStrictPartialOrder Q)
    (hcomp : comparabilityGraph Q = comparabilityGraph P) :
    IsStrictLinearOrder (compOrder (incomparabilityGraph P) Q) := by
  have hauto := w_comp_isAutonomous hP hQ hcomp
  refine ⟨⟨fun _ h ↦ h.1 rfl, fun c₁ c₂ c₃ h12 h23 ↦ ?_⟩, fun c₁ c₂ hne ↦ ?_⟩
  · obtain ⟨u₁, hu₁⟩ := c₁.nonempty_supp; obtain ⟨u₂, hu₂⟩ := c₂.nonempty_supp
    obtain ⟨u₃, hu₃⟩ := c₃.nonempty_supp
    have q12 := (compOrder_adj_iff_forall hauto h12.1).mp h12 u₁ hu₁ u₂ hu₂
    have q23 := (compOrder_adj_iff_forall hauto h23.1).mp h23 u₂ hu₂ u₃ hu₃
    exact ⟨fun heq ↦ hQ.not_adj_symm q12 ((compOrder_adj_iff_forall hauto h23.1).mp h23 u₂ hu₂ u₁
      (heq ▸ hu₁)), u₁, hu₁, u₃, hu₃, hQ.trans q12 q23⟩
  · obtain ⟨u, hu⟩ := c₁.nonempty_supp; obtain ⟨v, hv⟩ := c₂.nonempty_supp
    have hcmp : AreComparable Q u v := by
      rw [areComparable_iff_of_comparabilityGraph_eq hQ hP hcomp,
        ← not_incomparabilityGraph_adj_iff_areComparable
          (fun (heq : u = v) ↦ hne (ConnectedComponent.eq_of_common_vertex hu (heq ▸ hv)))]
      exact fun h ↦
        hne (ConnectedComponent.eq_of_common_vertex ((c₁.mem_supp_congr_adj h).mp hu) hv)
    exact hcmp.imp (⟨hne, u, hu, v, hv, ·⟩) (⟨hne.symm, v, hv, u, hu, ·⟩)

private lemma sort_components_aux [Finite V] {P P' : Digraph V}
    (hP : IsStrictPartialOrder P) (hP' : IsStrictPartialOrder P')
    (hcomp : comparabilityGraph P = comparabilityGraph P') :
    ∀ k : ℕ, ∀ {Q : Digraph V} (D : Set (incomparabilityGraph P).ConnectedComponent),
      IsStrictPartialOrder Q → comparabilityGraph Q = comparabilityGraph P →
      (∀ d ∈ D, ∀ u ∉ D, (compOrder (incomparabilityGraph P) P').Adj d u) →
      (∀ d ∈ D, ∀ c, (compOrder (incomparabilityGraph P) Q).Adj d c ↔
        (compOrder (incomparabilityGraph P) P').Adj d c) → (Set.univ \ D).ncard = k →
      ∃ Qs : Digraph V, ReversalReachable Q Qs ∧ IsStrictPartialOrder Qs ∧
        comparabilityGraph Qs = comparabilityGraph P ∧
        compOrder (incomparabilityGraph P) Qs = compOrder (incomparabilityGraph P) P' := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro Q D hQ hcompQ hD₂ hDeq hk; classical
    let Gw := incomparabilityGraph P; let L₁ := compOrder Gw Q; let L₂ := compOrder Gw P'
    have hL₁ := isStrictLinearOrder_compOrder hP hQ hcompQ
    have hL₂ := isStrictLinearOrder_compOrder hP hP' hcomp.symm
    by_cases hU : (Set.univ \ D).Nonempty
    · obtain ⟨c₀, hc₀U, hc₀_min⟩ := Finset.exists_min_image (Set.toFinite (Set.univ \ D)).toFinset
        (fun c ↦ ({x | L₂.Adj x c}).ncard) ⟨hU.some, (Set.Finite.mem_toFinset _).mpr hU.some_mem⟩
      have hc₀_not : c₀ ∉ D := ((Set.Finite.mem_toFinset _).mp hc₀U).2
      have hc₀_min' : ∀ c ∉ D, c ≠ c₀ → L₂.Adj c₀ c := fun c hc hne ↦ by_contra fun hnot ↦ by
        have hcc₀ := hL₂.adj_of_ne_of_not_adj hne.symm hnot
        have := Set.ncard_lt_ncard (⟨fun _ hx ↦ hL₂.trans hx hcc₀, fun hsub ↦ hL₂.ne_of_adj
          (hsub hcc₀) rfl⟩ : {x | L₂.Adj x c} ⊂ {x | L₂.Adj x c₀}) (Set.toFinite _)
        have := hc₀_min c ((Set.Finite.mem_toFinset _).mpr ⟨⟨⟩, hc⟩); omega
      let A : Set Gw.ConnectedComponent := {c | c ∉ D ∧ (L₁.Adj c c₀ ∨ c = c₀)}
      let SA : Set V := {v | Gw.connectedComponentMk v ∈ A}
      have memSA : ∀ {c : Gw.ConnectedComponent} {x : V}, x ∈ c.supp → c ∈ A → x ∈ SA :=
        fun {c x} hx hc ↦ (show Gw.connectedComponentMk x ∈ A from
          (show Gw.connectedComponentMk x = c from hx) ▸ hc)
      have hautoQ := w_comp_isAutonomous hP hQ hcompQ
      have hSA : IsAutonomous Q SA := by
        obtain ⟨u₀, hu₀⟩ := c₀.nonempty_supp
        refine ⟨⟨u₀, memSA hu₀ ⟨hc₀_not, .inr rfl⟩⟩, fun v hv a₁ a₂ ha₁ ha₂ ↦ ?_⟩
        by_cases hvD : Gw.connectedComponentMk v ∈ D
        · have hall : ∀ a ∈ SA, Q.Adj v a := fun a ha ↦ (compOrder_adj_iff_forall hautoQ
            fun (heq : Gw.connectedComponentMk v = Gw.connectedComponentMk a) ↦ ha.1
              (heq ▸ hvD)).mp ((hDeq _ hvD _).mpr (hD₂ _ hvD _ ha.1)) v rfl a rfl
          exact ⟨iff_of_true (hall _ ha₁) (hall _ ha₂),
            iff_of_false (hQ.not_adj_symm (hall _ ha₁)) (hQ.not_adj_symm (hall _ ha₂))⟩
        · have hcv0 := hL₁.adj_of_ne_of_not_adj
            (fun h ↦ hv ⟨hvD, .inr h⟩) (fun h ↦ hv ⟨hvD, .inl h⟩)
          have hall : ∀ a ∈ SA, Q.Adj a v := fun a ha ↦
            let hca := ha.2.elim (fun h ↦ hL₁.trans h hcv0) (· ▸ hcv0)
            (compOrder_adj_iff_forall hautoQ (hL₁.ne_of_adj hca)).mp hca a rfl v rfl
          exact ⟨iff_of_false (hQ.not_adj_symm (hall _ ha₁)) (hQ.not_adj_symm (hall _ ha₂)),
            iff_of_true (hall _ ha₁) (hall _ ha₂)⟩
      let Q' := reverseAutonomous Q SA; let L₁' := compOrder Gw Q'
      have hQ' := hSA.isStrictPartialOrder_reverseAutonomous hQ
      have hcompQ' := (comparabilityGraph_reverseAutonomous Q SA).trans hcompQ
      have hL₁' := isStrictLinearOrder_compOrder hP hQ' hcompQ'
      have hL_out : ∀ {c₁ c₂ : Gw.ConnectedComponent}, ¬ (c₁ ∈ A ∧ c₂ ∈ A) →
          (L₁'.Adj c₁ c₂ ↔ L₁.Adj c₁ c₂) := fun hnot ↦ and_congr_right fun _ ↦
        exists_congr fun u ↦ and_congr_right fun hu ↦ exists_congr fun v ↦
          and_congr_right fun hv ↦ by
            have : ¬ (u ∈ SA ∧ v ∈ SA) := fun h ↦ hnot ⟨hu ▸ h.1, hv ▸ h.2⟩
            simp only [Q', reverseAutonomous_adj]; tauto
      let D' := insert c₀ D
      have hDeq' : ∀ d ∈ D', ∀ c, L₁'.Adj d c ↔ L₂.Adj d c := fun d hd c ↦ by
        rcases hd with rfl | hdD
        · by_cases hcD : c ∈ D
          · have h2 := hD₂ c hcD d hc₀_not; exact iff_of_false (fun h ↦ hL₁'.not_adj_symm h
              ((hL_out (·.1.1 hcD)).mpr ((hDeq c hcD d).mpr h2))) (fun h ↦ hL₂.not_adj_symm h h2)
          · rcases eq_or_ne c d with rfl | hne
            · exact iff_of_false (fun h ↦ hL₁'.ne_of_adj h rfl) (fun h ↦ hL₂.ne_of_adj h rfl)
            · refine iff_of_true ?_ (hc₀_min' c hcD hne)
              by_cases hcA : c ∈ A
              · obtain ⟨u, hu⟩ := d.nonempty_supp; obtain ⟨v, hv⟩ := c.nonempty_supp
                exact ⟨hne.symm, u, hu, v, hv, (reverseAutonomous_adj Q SA u v).mpr (.inl
                  ⟨memSA hu ⟨hc₀_not, .inr rfl⟩, memSA hv hcA,
                    (compOrder_adj_iff_forall hautoQ hne).mp (hcA.2.resolve_right hne) v hv u hu⟩)⟩
              · exact (hL_out (fun h ↦ hcA h.2)).mpr
                  (hL₁.adj_of_ne_of_not_adj hne (fun h ↦ hcA ⟨hcD, .inl h⟩))
        · exact (hL_out (fun ⟨hA, _⟩ ↦ hA.1 hdD)).trans (hDeq d hdD c)
      obtain ⟨Qs, hQ'Qs, hQs, hcompQs, hL_eq⟩ := ih (Set.univ \ D').ncard
        (hk ▸ Set.ncard_lt_ncard (⟨fun _ hx ↦ ⟨hx.1, fun hm ↦ hx.2 (.inr hm)⟩, fun hsub ↦
          (hsub ⟨⟨⟩, hc₀_not⟩).2 (.inl rfl)⟩ : Set.univ \ D' ⊂ Set.univ \ D) (Set.toFinite _))
        D' hQ' hcompQ' (fun d hd u hu ↦ hd.elim (fun h ↦ h ▸ hc₀_min' u (hu ∘ .inr) (hu ∘ .inl))
          (fun hdD ↦ hD₂ d hdD u (hu ∘ .inr))) hDeq' rfl
      exact ⟨Qs, (ReversalReachable.step hSA).trans hQ'Qs, hQs, hcompQs, hL_eq⟩
    · refine ⟨Q, .refl Q, hQ, hcompQ, ?_⟩; ext c₁ c₂
      exact hDeq c₁ (by_contra fun hc ↦ hU ⟨c₁, ⟨⟨⟩, hc⟩⟩) c₂

private lemma reversalReachable_of_comparabilityGraph_eq_aux :
    ∀ (n : ℕ) {W : Type*} [Finite W], Nat.card W = n →
      ∀ {P P' : Digraph W}, IsStrictPartialOrder P → IsStrictPartialOrder P' →
        comparabilityGraph P = comparabilityGraph P' → ReversalReachable P P' := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W instFin hcard P P' hP hP' hcomp; classical cases nonempty_fintype W
    have hfc : Fintype.card W = n := Nat.card_eq_fintype_card.symm.trans hcard
    rcases le_or_gt n 1 with hle1 | hge2
    · have := Fintype.card_le_one_iff_subsingleton.mp (hfc ▸ hle1)
      rw [show P = P' from by
        ext u v; rw [Subsingleton.elim u v]
        exact iff_of_false (hP.not_adj_self v) (hP'.not_adj_self v)]
    · obtain ⟨k, hk⟩ := exists_not_connected_colorGraph (hfc ▸ hge2) (pairColor P P')
        (pairColor_symm P P') (pairColor_no_rainbow hP hP' hcomp)
      have hneW : Nonempty W := Fintype.card_pos_iff.mp (by omega)
      have hIH_comp : ∀ {G : SimpleGraph W} (hdisc : ¬ G.Connected) {Q : Digraph W}
          (hQ : IsStrictPartialOrder Q) (hcompQ : comparabilityGraph Q = comparabilityGraph P')
          (c : G.ConnectedComponent), ReversalReachable (Q.induce c.supp) (P'.induce c.supp) :=
        fun {G} hdisc {Q} hQ hcompQ c ↦ ih (Nat.card c.supp)
          (hcard ▸ card_supp_lt_of_not_connected hdisc c) rfl (hQ.induce c.supp) (hP'.induce c.supp)
          (by ext ⟨u, _⟩ ⟨v, _⟩; simpa only [comparabilityGraph_adj, Digraph.induce_adj, ne_eq,
                Subtype.mk.injEq] using (comparabilityGraph_adj Q u v).symm.trans
                  (hcompQ ▸ comparabilityGraph_adj P' u v))
      cases k with
      | r => exact reversalReachable_of_not_connected_r hP hP' hcomp (hIH_comp hk hP hcomp)
      | b =>
        have hcomp_rev := comparabilityGraph_reverse P ▸ hcomp
        have hk_rev : ¬ (colorGraph (pairColor P.reverse P') .r).Connected := by
          rwa [show colorGraph (pairColor P.reverse P') .r = colorGraph (pairColor P P') .b from by
            ext u v; simp [pairColor_eq_r_iff hP.reverse hP', pairColor_eq_b_iff]; tauto]
        exact (reverseAutonomous_univ P ▸ ReversalReachable.step (isAutonomous_univ P)).trans
          (reversalReachable_of_not_connected_r hP.reverse hP' hcomp_rev
            (hIH_comp hk_rev hP.reverse hcomp_rev))
      | w =>
        have hk_w : ¬ (incomparabilityGraph P).Connected := by
          rwa [show incomparabilityGraph P = colorGraph (pairColor P P') .w from by
            ext u v; simp only [colorGraph_adj, incomparabilityGraph_adj_iff_areIncomparable,
              areIncomparable_iff_ne_and_not_areComparable, pairColor_eq_w_iff hP hP' hcomp,
              areComparable_iff]; tauto]
        obtain ⟨Qs, hPQs, hQs, hcompQs, hL_eq⟩ :=
          sort_components_aux hP hP' hcomp _ ∅ hP rfl (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) rfl
        have hautoQs := w_comp_isAutonomous hP hQs hcompQs
        have hautoP' := w_comp_isAutonomous hP hP' hcomp.symm
        exact hPQs.trans (patch_components _ hautoQs (fun u v hne ↦
          ⟨fun huv ↦ (compOrder_adj_iff_forall hautoP' hne).mp
            (hL_eq ▸ ⟨hne, u, rfl, v, rfl, huv⟩) u rfl v rfl,
          fun huv ↦ (compOrder_adj_iff_forall hautoQs hne).mp
            (hL_eq.symm ▸ ⟨hne, u, rfl, v, rfl, huv⟩) u rfl v rfl⟩)
          (hIH_comp hk_w hQs (hcompQs.trans hcomp)) rfl)

/-- **Theorem 21 (Gallai's comparability reversal theorem)**: two finite strict partial orders `P`
and `P'` on `V` have the same comparability graph if and only if `P'` can be obtained from `P` by a
finite sequence of autonomous set reversals. -/
theorem comparabilityGraph_eq_iff_reversalReachable [Finite V] {P P' : Digraph V}
    (hP : IsStrictPartialOrder P) (hP' : IsStrictPartialOrder P') :
    comparabilityGraph P = comparabilityGraph P' ↔ ReversalReachable P P' :=
  ⟨fun hcomp ↦ reversalReachable_of_comparabilityGraph_eq_aux _ rfl hP hP' hcomp,
    fun h ↦ h.comparabilityGraph_eq.symm⟩

/-- **Theorem 21 (explicit sequence form)**: two finite strict partial orders `P` and `P'` on `V`
have the same comparability graph if and only if there is a finite sequence
`P = P₀, P₁, ..., Pₖ = P'` where each `P_{i+1}` is obtained from `P_i` by reversing an autonomous
set of `P_i`. -/
theorem comparabilityGraph_eq_iff_exists_reversalSeq [Finite V] {P P' : Digraph V}
    (hP : IsStrictPartialOrder P) (hP' : IsStrictPartialOrder P') :
    comparabilityGraph P = comparabilityGraph P' ↔
      ∃ k : ℕ, ∃ seq : Fin (k + 1) → Digraph V,
        seq 0 = P ∧ seq ⟨k, Nat.lt_succ_self k⟩ = P' ∧
          ∀ i : Fin k, ∃ A : Set V,
            IsAutonomous (seq i.castSucc) A ∧ seq i.succ = reverseAutonomous (seq i.castSucc) A :=
  (comparabilityGraph_eq_iff_reversalReachable hP hP').trans reversalReachable_iff_exists_seq

end GallaiTheorem21

end Papers.arxiv_1907_07845
