module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Belardo, Zoran Stanić, Thomas
   Zaslavsky, "Total graph of a signed graph", arXiv:1908.02001,
   https://arxiv.org/abs/1908.02001v3. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1908_02001.TotalImbalance

import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Frustration Index of Total Signed Graphs

This module formalizes Theorem 3.8(iii)–(iv) of
*"Total graph of a signed graph"* by Francesco Belardo, Zoran Stanić, and Thomas Zaslavsky
(`arXiv:1908.02001`) in Lean with standard axioms:

1. **Frustration index of total signed graphs (Theorem 3.8(iii))**:
   - General lower bounds $\ell(\mathcal{T}_*(\Sigma)) \ge m + \ell(\mathcal{L}_*(\Sigma))$.
   - Equality $\ell(\mathcal{T}_S(\Sigma)) = m + \ell(\mathcal{L}_S(\Sigma))$ for every finite
     signed graph via majority-vote root switching and reorientation minimality.
   - Equality $\ell(\mathcal{T}_C(\Sigma)) = m + \ell(\mathcal{L}_C(\Sigma))$ when every vertex
     has degree at most `2` (disjoint union of paths and cycles).
2. **Minimum frustration index characterization (Theorem 3.8(iv))**:
   - $\ell(\mathcal{T}_S(\Sigma)) = m \iff \Sigma$ is antibalanced.
   - $\ell(\mathcal{T}_C(\Sigma)) = m \iff \forall v, d(v) \le 2$ and $\Sigma$ is balanced.

## Main declarations

* `frustrationIndex_combTotalSignOf_ge`, `frustrationIndex_specTotalSignOf_ge`,
  `frustrationIndex_specTotalSignOf_eq`, `frustrationIndex_combTotalSignOf_eq_of_degree_le_two`.
* `frustrationIndex_specTotalSignOf_eq_card_iff`, `frustrationIndex_combTotalSignOf_eq_card_iff`.

## Source correspondence

* **Section 3.2 Theorem 3.8(iii)–(iv) (`main.tex` lines 515–518, 539–551, ,
  )**: all declarations in this module formalize Theorem 3.8(iii)–(iv).
  Theorem 3.8(v)–(vi) and the closing Section 3.2 remark are formalized in
  `TotalFrustrationNum`.

## Formalization Notes

None in Theorem 3.8(iii)–(iv).
-/

public section

open Finset Function SimpleGraph

namespace Papers.arxiv_1908_02001

/-! ### 1. Auxiliary Helpers and Theorem 3.8(iii) Lower Bounds -/

section Theorem35FrustrationIndex

variable {V : Type*}

private lemma units_sq_eq_one (x : ℤˣ) : x * x = 1 := by
  rcases Int.units_eq_one_or x with rfl | rfl <;> rfl

private lemma walk_sign_pullback {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (τ : H.EdgeLabeling ℤˣ) :
    ∀ {a b : V} (p : G.Walk a b), (p.map f).sign τ = p.sign (τ.pullback f)
  | _, _, .nil => rfl
  | _, _, .cons _ q => by simp only [Walk.map_cons, Walk.sign_cons, walk_sign_pullback f τ q]; rfl

private lemma edge_out_adj {G : SimpleGraph V} (e : G.edgeSet) : G.Adj e.1.out.1 e.1.out.2 := by
  have hm := e.2; rwa [← Sym2.mk_fst_out_snd_out e.1] at hm

private lemma edge_eq_mk_out {G : SimpleGraph V} (e : G.edgeSet) :
    e = ⟨s(e.1.out.1, e.1.out.2), edge_out_adj e⟩ :=
  Subtype.ext (Sym2.mk_fst_out_snd_out e.1).symm

private lemma card_edgeSet_eq_card_edgeFinset [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] : Fintype.card G.edgeSet = G.edgeFinset.card := by
  classical
  rw [← Finset.card_univ]
  exact Finset.card_bij (fun e _ ↦ e.1) (fun e _ ↦ mem_edgeFinset.mpr e.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun e he ↦ ⟨⟨e, mem_edgeFinset.mp he⟩, Finset.mem_univ _, rfl⟩)

private lemma sym2_mem_both_eq_edge {G : SimpleGraph V} {u v : V} (hne : u ≠ v)
    {e : G.edgeSet} (hu : u ∈ (e : Sym2 V)) (hv : v ∈ (e : Sym2 V)) : (e : Sym2 V) = s(u, v) := by
  rcases e with ⟨e₀, _⟩
  induction e₀ using Sym2.ind with | _ a b =>
  simp only [Sym2.mem_iff] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    first | exact (hne rfl).elim | rfl | exact Sym2.eq_swap

private noncomputable def otherVert [DecidableEq V] {G : SimpleGraph V}
    (v : V) (e : G.edgeSet) : V :=
  if v = e.1.out.1 then e.1.out.2 else e.1.out.1

private lemma sym2_mem_edge_cases {G : SimpleGraph V} [DecidableEq V] {v : V} {e : G.edgeSet}
    (hv : v ∈ (e : Sym2 V)) : G.Adj v (otherVert v e) ∧ (e : Sym2 V) = s(v, otherVert v e) := by
  have hout : s(e.1.out.1, e.1.out.2) = (e : Sym2 V) := Sym2.mk_fst_out_snd_out e.1
  have hadj : G.Adj e.1.out.1 e.1.out.2 := edge_out_adj e
  have hv' : v = e.1.out.1 ∨ v = e.1.out.2 := by rwa [← hout, Sym2.mem_iff] at hv
  dsimp only [otherVert]
  rcases hv' with rfl | rfl
  · simp only [↓reduceIte]; exact ⟨hadj, hout.symm⟩
  · simp only [hadj.ne.symm, ↓reduceIte]; exact ⟨hadj.symm, hout.symm.trans Sym2.eq_swap⟩

private lemma otherVert_eq_of_mem_eq {G : SimpleGraph V} [DecidableEq V]
    {a b : V} (hab : a ≠ b) {e : G.edgeSet} (he : (e : Sym2 V) = s(a, b)) :
    otherVert a e = b := by
  have hs : s(a, otherVert a e) = s(a, b) :=
    (sym2_mem_edge_cases (he ▸ Sym2.mem_mk_left a b)).2.symm.trans he
  rcases Sym2.eq_iff.mp hs with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact h2; exact (hab h1).elim]

private lemma totalGraph_tri_isCycle {H : SimpleGraph V} {x y z : V}
    (hxy : H.Adj x y) (hyz : H.Adj y z) (hzx : H.Adj z x) :
    let c : H.Walk x x := .cons hxy (.cons hyz (.cons hzx .nil))
    c.IsCycle := by
  intro c; rw [Walk.isCycle_def]
  refine ⟨?_, by simp [c], by simp [c, hyz.ne, hxy.ne.symm, hzx.ne]⟩
  rw [Walk.isTrail_def]
  simp only [c, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
    List.mem_nil_iff, or_false, List.nodup_nil, and_true, Sym2.eq_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, not_false⟩
  · rcases h with (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨_, rfl⟩) <;>
      first | exact hxy.ne rfl | exact hzx.ne rfl | exact hyz.ne rfl
  · rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hyz.ne rfl; exact hxy.ne rfl]

private lemma typeD_triangle_sign_neg_adj {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) (τ : G.totalGraph.EdgeLabeling ℤˣ)
    (h_inl : ∀ {u v : V} (h : G.Adj u v),
      τ.get (Sum.inl u) (Sum.inl v) (totalGraph_adj_inl_inl.mpr h) = σ.get u v h)
    (h_inc : ∀ {v : V} {e : G.edgeSet} (h : v ∈ (e : Sym2 V)),
      τ.get (Sum.inl v) (Sum.inr e) (totalGraph_adj_inl_inr.mpr h) = η.incUnit h)
    {u v : V} (huv : G.Adj u v) :
    let e : G.edgeSet := ⟨s(u, v), huv⟩
    let c : G.totalGraph.Walk (Sum.inl u) (Sum.inl u) :=
      .cons (totalGraph_adj_inl_inl.mpr huv)
        (.cons (totalGraph_adj_inl_inr.mpr (Sym2.mem_mk_right u v) :
            G.totalGraph.Adj (Sum.inl v) (Sum.inr e))
          (.cons (totalGraph_adj_inr_inl.mpr (Sym2.mem_mk_left u v) :
              G.totalGraph.Adj (Sum.inr e) (Sum.inl u)) .nil))
    c.IsCycle ∧ c.sign τ = -1 := by
  intro e c
  refine ⟨totalGraph_tri_isCycle (H := G.totalGraph)
    (totalGraph_adj_inl_inl.mpr huv) (totalGraph_adj_inl_inr.mpr (Sym2.mem_mk_right u v))
    (totalGraph_adj_inr_inl.mpr (Sym2.mem_mk_left u v)), ?_⟩
  change τ.get (Sum.inl u) (Sum.inl v) _ *
      (τ.get (Sum.inl v) (Sum.inr e) _ * (τ.get (Sum.inr e) (Sum.inl u) _ * 1)) = -1
  rw [h_inl huv, h_inc (Sym2.mem_mk_right u v), EdgeLabeling.get_comm (Sum.inl u) (Sum.inr e),
    h_inc (Sym2.mem_mk_left u v), mul_one, mul_comm (η.incUnit (Sym2.mem_mk_right u v)),
    η.incUnit_mul_incUnit huv, mul_neg, units_sq_eq_one]

private noncomputable def typeDEdgeTri {G : SimpleGraph V} [DecidableEq V] [DecidableEq G.edgeSet]
    (e : G.edgeSet) : Finset (Sym2 (V ⊕ G.edgeSet)) :=
  {s(Sum.inl e.1.out.1, Sum.inl e.1.out.2),
    s(Sum.inl e.1.out.1, Sum.inr e), s(Sum.inl e.1.out.2, Sum.inr e)}

private lemma typeDEdgeTri_pairwiseDisjoint {G : SimpleGraph V} [DecidableEq V]
    [DecidableEq G.edgeSet] : ((Set.univ : Set G.edgeSet)).PairwiseDisjoint typeDEdgeTri := by
  intro e₁ _ e₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro x hx₁ hx₂
  simp only [typeDEdgeTri, Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
  rcases hx₁ with rfl | rfl | rfl <;> rcases hx₂ with h | h | h <;>
    simp only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and, and_false,
      or_false] at h
  · apply hne; apply Subtype.ext
    rw [← Sym2.mk_fst_out_snd_out e₁.1, ← Sym2.mk_fst_out_snd_out e₂.1]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [h1, h2]; rw [h1, h2, Sym2.eq_swap]]
  all_goals exact hne h.2

private def fInr (V : Type*) {G : SimpleGraph V} : Sym2 G.edgeSet ↪ Sym2 (V ⊕ G.edgeSet) :=
  ⟨Sym2.map Sum.inr, Sym2.map.injective Sum.inr_injective⟩

private lemma typeDEdgeTri_disjoint_map_inr {G : SimpleGraph V} [DecidableEq V]
    [DecidableEq G.edgeSet] (e : G.edgeSet) (F_L : Finset (Sym2 G.edgeSet)) :
    Disjoint (F_L.map (fInr V)) (typeDEdgeTri e) := by
  rw [Finset.disjoint_left]; intro x hx₁ hx₂
  obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx₁; induction y using Sym2.ind with | _ a b =>
  simp only [fInr, Function.Embedding.coeFn_mk, Sym2.map_mk, typeDEdgeTri, Finset.mem_insert,
    Finset.mem_singleton, Sym2.eq_iff, reduceCtorEq, false_and, and_false, or_self] at hx₂

private lemma inter_triple_card_one {α : Type*} [DecidableEq α] (S : Finset α) (x y z : α)
    (h : (x ∈ S ∧ y ∉ S ∧ z ∉ S) ∨ (x ∉ S ∧ y ∈ S ∧ z ∉ S) ∨ (x ∉ S ∧ y ∉ S ∧ z ∈ S)) :
    (S ∩ {x, y, z}).card = 1 := by
  have h1 : ∀ a b c : α, a ∈ S → b ∉ S → c ∉ S → (S ∩ {a, b, c}).card = 1 := fun a b c ha hb hc ↦
    Finset.card_eq_one.mpr ⟨a, Finset.ext fun u ↦ by
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨huS, hu⟩ ↦ by rcases hu with rfl | rfl | rfl <;> [rfl; exact (hb huS).elim;
        exact (hc huS).elim], fun hu ↦ hu.symm ▸ ⟨ha, Or.inl rfl⟩⟩⟩
  rcases h with ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩
  · exact h1 x y z h1' h2' h3'
  · rw [Finset.insert_comm x y]; exact h1 y x z h2' h1' h3'
  · rw [show ({x, y, z} : Finset α) = {z, x, y} by ext; simp; tauto]; exact h1 z x y h3' h1' h2'

private lemma typeDEdgeTri_inter_card_one {G : SimpleGraph V} [DecidableEq V]
    [DecidableEq G.edgeSet] [DecidableRel G.totalGraph.Adj] [Fintype (V ⊕ G.edgeSet)]
    {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) (τ : G.totalGraph.EdgeLabeling ℤˣ)
    (h_inl : ∀ {u v : V} (h : G.Adj u v),
      τ.get (Sum.inl u) (Sum.inl v) (totalGraph_adj_inl_inl.mpr h) = σ.get u v h)
    (h_inc : ∀ {v : V} {e : G.edgeSet} (h : v ∈ (e : Sym2 V)),
      τ.get (Sum.inl v) (Sum.inr e) (totalGraph_adj_inl_inr.mpr h) = η.incUnit h)
    (e : G.edgeSet) (hnot : ¬ (η.val e.1.out.1 e = -1 ∧ η.val e.1.out.2 e = -1)) :
    (negEdgeFinset τ ∩ typeDEdgeTri e).card = 1 := by
  have huv : G.Adj e.1.out.1 e.1.out.2 := edge_out_adj e
  have hm : η.val e.1.out.1 e * η.val e.1.out.2 e = -(σ.get e.1.out.1 e.1.out.2 huv : ℤ) := by
    have h0 := η.mul_eq_neg_sign huv; rwa [(edge_eq_mk_out e).symm] at h0
  have h1 : s(Sum.inl e.1.out.1, Sum.inl e.1.out.2) ∈ negEdgeFinset τ ↔
      (σ.get e.1.out.1 e.1.out.2 huv : ℤ) = -1 := by
    rw [sym2_mem_negEdgeFinset_iff]
    exact ⟨fun ⟨_, h⟩ ↦ congrArg Units.val (h_inl huv ▸ h),
      fun h ↦ ⟨totalGraph_adj_inl_inl.mpr huv, (h_inl huv).trans (Units.ext h)⟩⟩
  have hinc : ∀ {w : V} (hw : w ∈ (e : Sym2 V)),
      s(Sum.inl w, Sum.inr e) ∈ negEdgeFinset τ ↔ η.val w e = -1 := fun hw ↦ by
    rw [sym2_mem_negEdgeFinset_iff]
    exact ⟨fun ⟨_, h⟩ ↦ congrArg Units.val (h_inc hw ▸ h),
      fun h ↦ ⟨totalGraph_adj_inl_inr.mpr hw, (h_inc hw).trans (Units.ext h)⟩⟩
  dsimp only [typeDEdgeTri]; refine inter_triple_card_one _ _ _ _ ?_
  rw [h1, hinc (Sym2.out_fst_mem e.1), hinc (Sym2.out_snd_mem e.1)]
  rcases Int.units_eq_one_or (σ.get e.1.out.1 e.1.out.2 huv) with hs | hs <;>
    rcases η.eq_one_or_neg_one_of_mem e.1.out.1 e (Sym2.out_fst_mem e.1) with hu | hu <;>
    rcases η.eq_one_or_neg_one_of_mem e.1.out.2 e (Sym2.out_snd_mem e.1) with hv | hv <;>
    simp [hs, hu, hv] at hm hnot ⊢

private lemma negEdgeCount_totalSign_eq_of_tri_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableEq V] [DecidableEq G.edgeSet] [DecidableRel G.lineGraph.Adj]
    [DecidableRel G.totalGraph.Adj] (τ : G.totalGraph.EdgeLabeling ℤˣ)
    (lineτ : G.lineGraph.EdgeLabeling ℤˣ)
    (h_inr : ∀ {e₁ e₂ : G.edgeSet} (h : G.totalGraph.Adj (Sum.inr e₁) (Sum.inr e₂)),
      τ.get (Sum.inr e₁) (Sum.inr e₂) h =
        lineτ.get e₁ e₂ (totalGraph_adj_inr_inr_iff_lineGraph.mp h))
    (htri : ∀ e : G.edgeSet, (negEdgeFinset τ ∩ typeDEdgeTri e).card = 1) :
    negEdgeCount τ = G.edgeFinset.card + negEdgeCount lineτ := by
  set negT := negEdgeFinset τ
  have hmem_inc : ∀ {w : V} {e : G.edgeSet}, w ∈ (e : Sym2 V) →
      s(Sum.inl w, Sum.inr e) ∈ typeDEdgeTri e := fun hw ↦ by
    rcases Sym2.mem_iff.mp (by rwa [Sym2.mk_fst_out_snd_out]) with rfl | rfl <;> simp [typeDEdgeTri]
  have hsub : negT ⊆ (Finset.univ.biUnion typeDEdgeTri) ∪ G.lineGraph.edgeFinset.map (fInr V) := by
    intro x hx; obtain ⟨hxG, _⟩ := mem_negEdgeFinset_iff.mp hx
    induction x using Sym2.ind with | _ a b =>
    rcases a with u | e <;> rcases b with v | e₂
    · let e : G.edgeSet := ⟨s(u, v), totalGraph_adj_inl_inl.mp hxG⟩
      refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, ?_⟩)
      rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out e.1) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact Finset.mem_insert_self _ _
      · rw [Sym2.eq_swap, ← h1, ← h2]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨e₂, Finset.mem_univ _, hmem_inc (totalGraph_adj_inl_inr.mp hxG)⟩)
    · rw [Sym2.eq_swap]; exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨e, Finset.mem_univ _, hmem_inc (totalGraph_adj_inr_inl.mp hxG)⟩)
    · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨s(e, e₂), mem_edgeFinset.mpr
        (totalGraph_adj_inr_inr_iff_lineGraph.mp hxG), rfl⟩)
  have hline : (negT ∩ G.lineGraph.edgeFinset.map (fInr V)).card = negEdgeCount lineτ := by
    rw [show negT ∩ G.lineGraph.edgeFinset.map (fInr V) = (negEdgeFinset lineτ).map (fInr V) by
      ext x; simp only [Finset.mem_inter, Finset.mem_map]; constructor
      · rintro ⟨hx, y, hy, rfl⟩; induction y using Sym2.ind with | _ e₁ e₂ =>
        exact ⟨s(e₁, e₂), sym2_mem_negEdgeFinset_iff.mpr ⟨mem_edgeFinset.mp hy, by
          rw [← h_inr]; exact (sym2_mem_negEdgeFinset_iff.mp hx).2⟩, rfl⟩
      · rintro ⟨y, hy, rfl⟩; induction y using Sym2.ind with | _ e₁ e₂ =>
        obtain ⟨hl, _⟩ := sym2_mem_negEdgeFinset_iff.mp hy
        exact ⟨sym2_mem_negEdgeFinset_iff.mpr ⟨totalGraph_adj_inr_inr_iff_lineGraph.mpr hl,
          by rwa [h_inr]⟩, ⟨s(e₁, e₂), mem_edgeFinset.mpr hl, rfl⟩⟩,
      Finset.card_map, negEdgeCount_def]
  have hpart : negT = (Finset.univ.biUnion fun e ↦ negT ∩ typeDEdgeTri e) ∪
      (negT ∩ G.lineGraph.edgeFinset.map (fInr V)) := by
    ext x; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_inter]
    refine ⟨fun hx ↦ ?_, fun h ↦ by rcases h with ⟨_, hx, _⟩ | ⟨hx, _⟩ <;> exact hx⟩
    rcases Finset.mem_union.mp (hsub hx) with hb | hm
    · obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp hb; exact Or.inl ⟨e, hx, he⟩
    · exact Or.inr ⟨hx, hm⟩
  change negT.card = G.edgeFinset.card + negEdgeCount lineτ
  rw [hpart, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp hx₁
      exact Finset.disjoint_left.mp (typeDEdgeTri_disjoint_map_inr e G.lineGraph.edgeFinset)
        (Finset.mem_inter.mp hx₂).2 (Finset.mem_inter.mp he).2),
    Finset.card_biUnion (fun _ _ _ _ hne ↦ (typeDEdgeTri_pairwiseDisjoint (Set.mem_univ _)
      (Set.mem_univ _) hne).mono Finset.inter_subset_right Finset.inter_subset_right), hline]
  simp_rw [htri, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    card_edgeSet_eq_card_edgeFinset]

private lemma frustrationIndex_totalSign_ge [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) (τ : G.totalGraph.EdgeLabeling ℤˣ)
    (lineτ : G.lineGraph.EdgeLabeling ℤˣ)
    (h_inl : ∀ {u v : V} (h : G.Adj u v),
      τ.get (Sum.inl u) (Sum.inl v) (totalGraph_adj_inl_inl.mpr h) = σ.get u v h)
    (h_inc : ∀ {v : V} {e : G.edgeSet} (h : v ∈ (e : Sym2 V)),
      τ.get (Sum.inl v) (Sum.inr e) (totalGraph_adj_inl_inr.mpr h) = η.incUnit h)
    (h_inr : ∀ {e₁ e₂ : G.edgeSet} (h : G.totalGraph.Adj (Sum.inr e₁) (Sum.inr e₂)),
      τ.get (Sum.inr e₁) (Sum.inr e₂) h =
        lineτ.get e₁ e₂ (totalGraph_adj_inr_inr_iff_lineGraph.mp h)) :
    G.edgeFinset.card + frustrationIndex lineτ ≤ frustrationIndex τ := by
  classical
  obtain ⟨F, _, hFbal, hFcard⟩ := exists_frustrationIndex τ; rw [← hFcard]
  let F_L : Finset (Sym2 G.edgeSet) := F.preimage (fInr V) (fInr V).injective.injOn
  have hbal_L :
      IsBalanced (restrictDeleteEdges lineτ (F_L : Set (Sym2 G.edgeSet))) := fun e₀ c hc ↦ by
    let hom : (G.lineGraph.deleteEdges (F_L : Set _)) →g (G.totalGraph.deleteEdges (F : Set _)) :=
      ⟨Sum.inr, fun hadj ↦ by
        rw [deleteEdges_adj] at hadj ⊢
        exact ⟨totalGraph_adj_inr_inr_iff_lineGraph.mpr hadj.1,
          fun hm ↦ hadj.2 (by simpa [F_L, fInr] using hm)⟩⟩
    have hsign_eq : ∀ {a b : G.edgeSet} (w : (G.lineGraph.deleteEdges (F_L : Set _)).Walk a b),
        (w.map hom).sign (restrictDeleteEdges τ (F : Set _)) =
          w.sign (restrictDeleteEdges lineτ (F_L : Set _)) := fun w ↦ by
      induction w with
      | nil => rfl
      | cons _ _ ih =>
        simp only [Walk.map_cons, Walk.sign_cons, restrictDeleteEdges_get]; rw [ih]
        exact congrArg (· * _) (h_inr _)
    rw [← hsign_eq c]
    exact hFbal (c.map hom) ((Walk.isCycle_map_iff_of_injective Sum.inr_injective).mpr hc)
  have htri_nonempty : ∀ e : G.edgeSet, 1 ≤ (F ∩ typeDEdgeTri e).card := fun e ↦ by
    rw [Finset.one_le_card]; by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hnot : ∀ x ∈ typeDEdgeTri e, x ∉ F := fun x hx hxF ↦
      Finset.notMem_empty x (hne ▸ Finset.mem_inter.mpr ⟨hxF, hx⟩)
    let u := e.1.out.1; let v := e.1.out.2; have huv : G.Adj u v := edge_out_adj e
    have he_eq : e = ⟨s(u, v), huv⟩ := edge_eq_mk_out e
    have h_uv := deleteEdges_adj.mpr
      ⟨totalGraph_adj_inl_inl.mpr huv, hnot _ (by simp [typeDEdgeTri, u, v])⟩
    have h_ve : (G.totalGraph.deleteEdges (F : Set _)).Adj (Sum.inl v) (Sum.inr e) :=
      deleteEdges_adj.mpr
        ⟨totalGraph_adj_inl_inr.mpr (Sym2.out_snd_mem e.1), hnot _ (by simp [typeDEdgeTri, v])⟩
    have h_eu : (G.totalGraph.deleteEdges (F : Set _)).Adj (Sum.inr e) (Sum.inl u) :=
      deleteEdges_adj.mpr
        ⟨totalGraph_adj_inr_inl.mpr (Sym2.out_fst_mem e.1), hnot _ (by simp [typeDEdgeTri, u])⟩
    have h1 := hFbal _ (totalGraph_tri_isCycle h_uv h_ve h_eu)
    have h2 := (typeD_triangle_sign_neg_adj η τ h_inl h_inc huv).2
    have h3 : (Walk.cons h_uv (Walk.cons h_ve (Walk.cons h_eu Walk.nil))).sign
        (restrictDeleteEdges τ (F : Set _)) = -1 := by
      rw [← h2]; simp only [Walk.sign_cons, Walk.sign_nil, restrictDeleteEdges_get, he_eq]
    rw [h3] at h1; exact absurd h1 (by decide)
  have hsum_le : G.edgeFinset.card ≤ (Finset.univ.biUnion fun e ↦ F ∩ typeDEdgeTri e).card := by
    rw [Finset.card_biUnion (fun _ _ _ _ hne ↦ (typeDEdgeTri_pairwiseDisjoint (Set.mem_univ _)
        (Set.mem_univ _) hne).mono Finset.inter_subset_right Finset.inter_subset_right),
      ← card_edgeSet_eq_card_edgeFinset, ← Finset.card_univ, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun e _ ↦ htri_nonempty e
  calc G.edgeFinset.card + frustrationIndex lineτ
      ≤ (Finset.univ.biUnion fun e ↦ F ∩ typeDEdgeTri e).card + (F_L.map (fInr V)).card := by
        rw [Finset.card_map]
        exact Nat.add_le_add hsum_le (frustrationIndex_le_of_isBalanced _ hbal_L)
    _ = ((Finset.univ.biUnion fun e ↦ F ∩ typeDEdgeTri e) ∪ F_L.map (fInr V)).card :=
        (Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
          obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp hx₁
          exact Finset.disjoint_left.mp (typeDEdgeTri_disjoint_map_inr e F_L)
            hx₂ (Finset.mem_inter.mp he).2)).symm
    _ ≤ F.card := Finset.card_le_card (Finset.union_subset
        (Finset.biUnion_subset_iff_forall_subset.mpr fun _ _ ↦ Finset.inter_subset_left)
        fun _ hx ↦ by obtain ⟨_, hy, rfl⟩ := Finset.mem_map.mp hx; exact Finset.mem_preimage.mp hy)

/-- **Theorem 3.8(iii) (Combinatorial Lower Bound)**: for any finite signed graph `(G, σ)` with
orientation `η`, $\ell(\mathcal{T}_C(\Sigma_\eta)) \ge m + \ell(\mathcal{L}_C(\Sigma_\eta))$. -/
theorem frustrationIndex_combTotalSignOf_ge [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) :
    G.edgeFinset.card + frustrationIndex (combLineSignOf η) ≤
      frustrationIndex (combTotalSignOf η) :=
  frustrationIndex_totalSign_ge η (combTotalSignOf η) (combLineSignOf η)
    (fun h ↦ combTotalSignOf_get_inl_inl η h) (fun h ↦ combTotalSignOf_get_inl_inr η h)
    (fun h ↦ combTotalSignOf_get_inr_inr η h)

/-- **Theorem 3.8(iii) (Canonical Combinatorial Lower Bound)**:
$\ell(\mathcal{T}_C(\Sigma)) \ge m + \ell(\mathcal{L}_C(\Sigma))$. -/
theorem frustrationIndex_combTotalSign_ge [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) :
    G.edgeFinset.card + frustrationIndex (combLineSign σ) ≤ frustrationIndex (combTotalSign σ) :=
  frustrationIndex_combTotalSignOf_ge (defaultOrientation σ)

/-- **Theorem 3.8(iii) (Spectral Lower Bound)**: for any finite signed graph `(G, σ)` with
orientation `η`, $\ell(\mathcal{T}_S(\Sigma_\eta)) \ge m + \ell(\mathcal{L}_S(\Sigma_\eta))$. -/
theorem frustrationIndex_specTotalSignOf_ge [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) :
    G.edgeFinset.card + frustrationIndex (specLineSignOf η) ≤
      frustrationIndex (specTotalSignOf η) :=
  frustrationIndex_totalSign_ge η (specTotalSignOf η) (specLineSignOf η)
    (fun h ↦ specTotalSignOf_get_inl_inl η h) (fun h ↦ specTotalSignOf_get_inl_inr η h)
    (fun h ↦ specTotalSignOf_get_inr_inr η h)

/-- **Theorem 3.8(iii) (Canonical Spectral Lower Bound)**:
$\ell(\mathcal{T}_S(\Sigma)) \ge m + \ell(\mathcal{L}_S(\Sigma))$. -/
theorem frustrationIndex_specTotalSign_ge [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) :
    G.edgeFinset.card + frustrationIndex (specLineSign σ) ≤ frustrationIndex (specTotalSign σ) :=
  frustrationIndex_specTotalSignOf_ge (defaultOrientation σ)

private lemma card_add_sdiff_eq_card_add_sdiff {α : Type*} [DecidableEq α] (A B : Finset α) :
    A.card + (B \ A).card = B.card + (A \ B).card := by
  have h1 := Finset.card_union_of_disjoint (Finset.sdiff_disjoint (s := B) (t := A)).symm
  have h2 := Finset.card_union_of_disjoint (Finset.sdiff_disjoint (s := A) (t := B)).symm
  rw [Finset.union_sdiff_self_eq_union] at h1
  rw [Finset.union_sdiff_self_eq_union, Finset.union_comm] at h2; omega

/-- **Theorem 3.8(iii) (Spectral Equality)**: for every finite signed graph `(G, σ)` with
orientation `η`, $\ell(\mathcal{T}_S(\Sigma_\eta)) = m + \ell(\mathcal{L}_S(\Sigma_\eta))$. -/
theorem frustrationIndex_specTotalSignOf_eq [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) :
    frustrationIndex (specTotalSignOf η) =
      G.edgeFinset.card + frustrationIndex (specLineSignOf η) := by
  classical
  refine le_antisymm ?_ (frustrationIndex_specTotalSignOf_ge η)
  obtain ⟨S_E, hS_E⟩ := exists_switchSet_negEdgeCount_eq_frustrationIndex (specLineSignOf η)
  let η₁ := η.reorient (S_E : Set G.edgeSet)
  have hη₁ : specLineSignOf η₁ = switchSet (specLineSignOf η) S_E := specLineSignOf_reorient η S_E
  let incSide : ∀ {τ : G.EdgeLabeling ℤˣ}, Orientation τ → ℤ → V → Finset G.edgeSet :=
    fun ξ s v ↦ Finset.univ.filter fun e ↦ v ∈ (e : Sym2 V) ∧ ξ.val v e = s
  let U_V : Finset V := Finset.univ.filter fun v ↦ (incSide η₁ 1 v).card < (incSide η₁ (-1) v).card
  let η₂ := η₁.switchSet U_V
  have hη₂_line : specLineSignOf η₂ = specLineSignOf η₁ := specLineSignOf_switchSet η₁ U_V
  have hbal_vote : ∀ v : V, (incSide η₂ (-1) v).card ≤ (incSide η₂ 1 v).card := fun v ↦ by
    have hsw : ∀ s : ℤ, incSide η₂ s v = incSide η₁ (if v ∈ U_V then -s else s) v := fun s ↦ by
      ext e; simp only [incSide, Finset.mem_filter, Finset.mem_univ, true_and, η₂,
        Orientation.switchSet_val]
      split_ifs <;> exact and_congr_right fun _ ↦ by omega
    rw [hsw (-1), hsw 1]
    by_cases hv : v ∈ U_V
    · simp only [hv, ↓reduceIte, neg_neg]; exact (Finset.mem_filter.mp hv).2.le
    · simp only [hv, ↓reduceIte]; dsimp only [U_V] at hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv; omega
  have hno_both_neg : ∀ e : G.edgeSet, ¬ (η₂.val e.1.out.1 e = -1 ∧ η₂.val e.1.out.2 e = -1) := by
    rintro e ⟨hu_neg, hv_neg⟩
    let A := negEdgeFinset (specLineSignOf η₂)
    let τ' := switchSet (specLineSignOf η₂) {e}; let B := negEdgeFinset τ'
    have hAB_le : A.card ≤ B.card := by
      have h1 : A.card = frustrationIndex (specLineSignOf η) := by
        change negEdgeCount (specLineSignOf η₂) = _; rw [hη₂_line, hη₁, hS_E]
      have hτ'_sw : τ' = switchSet (specLineSignOf η) (symmDiff S_E {e}) := by
        rw [← switchSet_switchSet, ← hη₁, ← hη₂_line]
      rw [h1, frustrationIndex_eq_sInf_negEdgeCount_switchSet]
      exact Nat.sInf_le ⟨symmDiff S_E {e}, by rw [← hτ'_sw]; rfl⟩
    let pairE : G.edgeSet → Sym2 G.edgeSet := fun e' ↦ s(e, e')
    have hpos_disj : Disjoint (incSide η₂ 1 e.1.out.1) (incSide η₂ 1 e.1.out.2) :=
      Finset.disjoint_left.mpr fun e' h1 h2 ↦ by
        simp only [incSide, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have heq := Subtype.ext ((sym2_mem_both_eq_edge (edge_out_adj e).ne h1.1 h2.1).trans
          (Sym2.mk_fst_out_snd_out e.1))
        rw [heq, hu_neg] at h1; omega
    have hpos_inj : Set.InjOn pairE
        ((incSide η₂ 1 e.1.out.1 ∪ incSide η₂ 1 e.1.out.2 : Finset G.edgeSet) : Set _) := by
      intro e₁ h₁ e₂ _ heq
      have hne1 : e₁ ≠ e := fun h ↦ by
        subst h; rcases Finset.mem_union.mp (Finset.mem_coe.mp h₁) with h1 | h1 <;>
          simp only [incSide, Finset.mem_filter, Finset.mem_univ, true_and] at h1 <;> omega
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact h2; exact (hne1 h2).elim]
    have hpos_sub : (incSide η₂ 1 e.1.out.1 ∪ incSide η₂ 1 e.1.out.2).image pairE ⊆ A \ B := by
      intro x hx; obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hx
      have hmk : ∀ {w : V}, w ∈ (e : Sym2 V) → η₂.val w e = -1 →
          e' ∈ incSide η₂ 1 w → s(e, e') ∈ A \ B := fun {w} hwe hw_neg hm ↦ by
        simp only [incSide, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        have hne' : e' ≠ e := fun h ↦ by rw [h, hw_neg] at hm; omega
        have hadj : G.lineGraph.Adj e e' := lineGraph_adj_iff_exists.mpr ⟨hne'.symm, w, hwe, hm.1⟩
        have hget : (specLineSignOf η₂).get e e' hadj = -1 := by
          rw [specLineSignOf_get_of_mem η₂ hadj hwe hm.1]
          exact Units.ext (by simp [Orientation.coe_incUnit, hw_neg, hm.2])
        refine Finset.mem_sdiff.mpr ⟨sym2_mem_negEdgeFinset_iff.mpr ⟨hadj, hget⟩, fun hm' ↦ ?_⟩
        obtain ⟨_, hget'⟩ := sym2_mem_negEdgeFinset_iff.mp hm'
        have hτ : τ'.get e e' hadj = 1 := by
          simp only [τ', switchSet_get, Finset.mem_singleton]; simp [hne', hget]
        rw [hτ] at hget'; exact absurd hget' (by decide)
      rcases Finset.mem_union.mp he' with h1 | h2
      · exact hmk (Sym2.out_fst_mem e.1) hu_neg h1
      · exact hmk (Sym2.out_snd_mem e.1) hv_neg h2
    have hAB_ge : (incSide η₂ 1 e.1.out.1).card + (incSide η₂ 1 e.1.out.2).card ≤ (A \ B).card := by
      rw [← Finset.card_union_of_disjoint hpos_disj, ← Finset.card_image_of_injOn hpos_inj]
      exact Finset.card_le_card hpos_sub
    have hBA_sub : B \ A ⊆ ((incSide η₂ (-1) e.1.out.1).erase e ∪
        (incSide η₂ (-1) e.1.out.2).erase e).image pairE := by
      intro x hx; rw [Finset.mem_sdiff] at hx; induction x using Sym2.ind with | _ e₁ e₂ =>
      obtain ⟨hadj, hget_τ⟩ := sym2_mem_negEdgeFinset_iff.mp hx.1
      have hget_pos : (specLineSignOf η₂).get e₁ e₂ hadj = 1 :=
        (Int.units_eq_one_or _).resolve_right fun h ↦
          hx.2 (sym2_mem_negEdgeFinset_iff.mpr ⟨hadj, h⟩)
      have hsw_ne : τ'.get e₁ e₂ hadj ≠ (specLineSignOf η₂).get e₁ e₂ hadj := by
        rw [hget_τ, hget_pos]; decide
      simp only [τ', switchSet_get, Finset.mem_singleton] at hsw_ne
      have hor : e₁ = e ∨ e₂ = e := by
        by_contra hnot; push Not at hnot; simp [hnot.1, hnot.2] at hsw_ne
      have h_pair : ∀ (e' : G.edgeSet) (hadj' : G.lineGraph.Adj e e'),
          (specLineSignOf η₂).get e e' hadj' = 1 →
          e' ∈ (incSide η₂ (-1) e.1.out.1).erase e ∪ (incSide η₂ (-1) e.1.out.2).erase e := by
        intro e' hadj' hget'
        have hw₁ := lineGraphCommonVert_mem_left hadj'
        have hw₂ := lineGraphCommonVert_mem_right hadj'
        have hmk_neg : ∀ {w : V}, w ∈ (e : Sym2 V) → η₂.val w e = -1 → w ∈ (e' : Sym2 V) →
            e' ∈ (incSide η₂ (-1) w).erase e := fun {w} hwe hw_neg hwe' ↦ by
          rw [specLineSignOf_get_of_mem η₂ hadj' hwe hwe'] at hget'
          have heq := congrArg Units.val hget'
          simp only [Units.val_mul, Units.val_one, Orientation.coe_incUnit, hw_neg] at heq
          exact Finset.mem_erase.mpr
            ⟨hadj'.ne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwe', by omega⟩⟩
        rcases Sym2.mem_iff.mp (by rwa [Sym2.mk_fst_out_snd_out e.1] :
            lineGraphCommonVert hadj' ∈ s(e.1.out.1, e.1.out.2)) with hwu | hwv
        · exact Finset.mem_union_left _ (hmk_neg (hwu ▸ hw₁) hu_neg (hwu ▸ hw₂))
        · exact Finset.mem_union_right _ (hmk_neg (hwv ▸ hw₁) hv_neg (hwv ▸ hw₂))
      rcases hor with rfl | rfl
      · exact Finset.mem_image.mpr ⟨e₂, h_pair e₂ hadj hget_pos, rfl⟩
      · exact Finset.mem_image.mpr
          ⟨e₁, h_pair e₁ hadj.symm ((EdgeLabeling.get_comm _ _ hadj).symm.trans hget_pos),
            Sym2.eq_swap⟩
    have hu_mem : e ∈ incSide η₂ (-1) e.1.out.1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.out_fst_mem e.1, hu_neg⟩
    have hv_mem : e ∈ incSide η₂ (-1) e.1.out.2 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.out_snd_mem e.1, hv_neg⟩
    have hBA_le : (B \ A).card ≤
        ((incSide η₂ (-1) e.1.out.1).card - 1) + ((incSide η₂ (-1) e.1.out.2).card - 1) := by
      refine (Finset.card_le_card hBA_sub).trans (Finset.card_image_le.trans ?_)
      simpa only [Finset.card_erase_of_mem hu_mem, Finset.card_erase_of_mem hv_mem] using
        Finset.card_union_le ((incSide η₂ (-1) e.1.out.1).erase e)
          ((incSide η₂ (-1) e.1.out.2).erase e)
    have := Finset.card_pos.mpr ⟨e, hu_mem⟩; have := Finset.card_pos.mpr ⟨e, hv_mem⟩
    have := hbal_vote e.1.out.1; have := hbal_vote e.1.out.2
    have := card_add_sdiff_eq_card_add_sdiff A B; omega
  have hnegT_card : negEdgeCount (specTotalSignOf η₂) =
      G.edgeFinset.card + negEdgeCount (specLineSignOf η₂) :=
    negEdgeCount_totalSign_eq_of_tri_one (specTotalSignOf η₂) (specLineSignOf η₂)
      (fun h ↦ specTotalSignOf_get_inr_inr η₂ h) fun e ↦ typeDEdgeTri_inter_card_one η₂
        (specTotalSignOf η₂) (fun h ↦ specTotalSignOf_get_inl_inl η₂ h)
        (fun h ↦ specTotalSignOf_get_inl_inr η₂ h) e (hno_both_neg e)
  have hsw_tot : IsSwitchingEquiv (specTotalSignOf η) (specTotalSignOf η₂) :=
    (isSwitchingEquiv_specTotalSignOf η η₁).trans (by
      rw [specTotalSignOf_switchSet η₁ U_V]
      exact isSwitchingEquiv_iff_exists_switchSet.mpr ⟨U_V.map ⟨Sum.inl, Sum.inl_injective⟩, rfl⟩)
  rw [IsSwitchingEquiv.frustrationIndex_eq hsw_tot, frustrationIndex_eq_sInf_negEdgeCount_switchSet]
  calc sInf {k : ℕ | ∃ U : Finset (V ⊕ G.edgeSet),
        negEdgeCount (switchSet (specTotalSignOf η₂) U) = k}
      ≤ negEdgeCount (specTotalSignOf η₂) := Nat.sInf_le ⟨∅, by rw [switchSet_empty]⟩
    _ = G.edgeFinset.card + frustrationIndex (specLineSignOf η) := by
      rw [hnegT_card, hη₂_line, hη₁, hS_E]

/-- **Theorem 3.8(iii) (Canonical Spectral Equality)**: for every finite signed graph `(G, σ)`,
$\ell(\mathcal{T}_S(\Sigma)) = m + \ell(\mathcal{L}_S(\Sigma))$. -/
theorem frustrationIndex_specTotalSign_eq [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) :
    frustrationIndex (specTotalSign σ) = G.edgeFinset.card + frustrationIndex (specLineSign σ) :=
  frustrationIndex_specTotalSignOf_eq (defaultOrientation σ)

private lemma eq_add_one_or_eq_add_one_of_cycleGraph_adj {n : ℕ} [NeZero n] {u v : Fin n}
    (h : (cycleGraph n).Adj u v) : v = u + 1 ∨ u = v + 1 := by
  have f : ∀ {a b : Fin n}, (a - b).val = 1 → a = b + 1 := fun {a b} h1 ↦
    (sub_eq_iff_eq_add.mp (Fin.ext (h1.trans (Nat.mod_eq_of_lt
      (lt_of_eq_of_lt h1.symm (a - b).isLt)).symm))).trans (add_comm 1 b)
  rw [cycleGraph_adj'] at h; rcases h with h | h <;> [exact Or.inr (f h); exact Or.inl (f h)]

private lemma cycleGraph_adj_step {n k : ℕ} (hk : k + 1 < n) :
    (cycleGraph n).Adj ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ :=
  pathGraph_le_cycleGraph (pathGraph_adj.mpr (Or.inl rfl))

private lemma cycleGraph_adj_close {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
  rw [cycleGraph_adj']; left; rw [Fin.coe_sub_iff_lt.mpr (by simp only [Fin.lt_def]; omega)]
  dsimp only; omega

private lemma cycleGraph_adj_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (cycleGraph n).Adj i (i + 1) := by
  have h1 : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < n)
  by_cases hi : i.1 + 1 < n
  · rw [show i + 1 = ⟨i.1 + 1, hi⟩ from Fin.ext (by rw [Fin.val_add, h1, Nat.mod_eq_of_lt hi])]
    exact cycleGraph_adj_step hi
  · have h0n : 0 < n := by omega
    rw [show i + 1 = ⟨0, h0n⟩ from Fin.ext (by
        rw [Fin.val_add, h1, show i.1 + 1 = n by have := i.isLt; omega, Nat.mod_self]),
      show i = ⟨n - 1, by omega⟩ from Fin.ext (by have := i.isLt; dsimp only; omega)]
    exact (cycleGraph_adj_close hn).symm

private def cycleGraphDescWalk (n : ℕ) (hn : 3 ≤ n) :
    ∀ k : ℕ, (hk : k < n) → (cycleGraph n).Walk ⟨k, hk⟩ ⟨0, by omega⟩
  | 0, _ => Walk.nil
  | k + 1, hk => Walk.cons (cycleGraph_adj_step hk).symm
      (cycleGraphDescWalk n hn k (Nat.lt_of_succ_lt hk))

private lemma cycleGraphDescWalk_props (n : ℕ) (hn : 3 ≤ n) :
    ∀ (k : ℕ) (hk : k < n), (cycleGraphDescWalk n hn k hk).length = k ∧
      (cycleGraphDescWalk n hn k hk).support.Nodup ∧
      ∀ {x : Fin n}, x ∈ (cycleGraphDescWalk n hn k hk).support → x.val ≤ k
  | 0, _ => ⟨rfl, by simp [cycleGraphDescWalk],
      fun hx ↦ by simp [cycleGraphDescWalk] at hx; simp [hx]⟩
  | k + 1, hk => by
    obtain ⟨hl, hnd, hle⟩ := cycleGraphDescWalk_props n hn k (Nat.lt_of_succ_lt hk)
    refine ⟨by simp [cycleGraphDescWalk, hl], ?_, fun {x} hx ↦ ?_⟩
    · rw [cycleGraphDescWalk, Walk.support_cons, List.nodup_cons]
      exact ⟨fun hm ↦ by have := hle hm; simp at this, hnd⟩
    · rw [cycleGraphDescWalk, Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx' <;> [exact le_rfl; exact Nat.le_succ_of_le (hle hx')]

private def cycleGraphSimpleCycle (n : ℕ) (hn : 3 ≤ n) :
    (cycleGraph n).Walk ⟨0, by omega⟩ ⟨0, by omega⟩ :=
  Walk.cons (cycleGraph_adj_close hn) (cycleGraphDescWalk n hn (n - 1) (by omega))

private lemma cycleGraphSimpleCycle_isCycle (n : ℕ) (hn : 3 ≤ n) :
    (cycleGraphSimpleCycle n hn).IsCycle := by
  obtain ⟨hl, hnd, _⟩ := cycleGraphDescWalk_props n hn (n - 1) (by omega)
  rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
  exact ⟨by simpa [cycleGraphSimpleCycle] using hnd, by simp [cycleGraphSimpleCycle, hl]; omega⟩

private lemma cycleGraphDescWalk_sign_one {n : ℕ} (hn : 3 ≤ n) (τ : (cycleGraph n).EdgeLabeling ℤˣ)
    (hstep : ∀ (k : ℕ) (hk : k + 1 < n),
      τ.get ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩ (cycleGraph_adj_step hk).symm = 1) :
    ∀ (k : ℕ) (hk : k < n), (cycleGraphDescWalk n hn k hk).sign τ = 1
  | 0, _ => rfl
  | k + 1, hk => by
    rw [cycleGraphDescWalk, Walk.sign_cons, hstep k hk, one_mul,
      cycleGraphDescWalk_sign_one hn τ hstep k _]

private lemma cycleGraphSimpleCycle_sign_of_step_one {n : ℕ} (hn : 3 ≤ n)
    (τ : (cycleGraph n).EdgeLabeling ℤˣ)
    (hstep : ∀ (k : ℕ) (hk : k + 1 < n),
      τ.get ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩ (cycleGraph_adj_step hk).symm = 1) :
    (cycleGraphSimpleCycle n hn).sign τ =
      τ.get ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (cycleGraph_adj_close hn) := by
  rw [cycleGraphSimpleCycle, Walk.sign_cons, cycleGraphDescWalk_sign_one hn τ hstep, mul_one]

private structure Deg2Data (G : SimpleGraph V) where
  isCyc : G.ConnectedComponent → Bool
  hcard3 : ∀ C, isCyc C = true → 3 ≤ Nat.card C
  coord : ∀ C : G.ConnectedComponent, C ≃ Fin (Nat.card C)
  hcoord_adj : ∀ {C : G.ConnectedComponent} (a b : C),
    C.toSimpleGraph.Adj a b ↔
      if isCyc C then (cycleGraph (Nat.card C)).Adj (coord C a) (coord C b)
      else (pathGraph (Nat.card C)).Adj (coord C a) (coord C b)

private noncomputable def mkDeg2Data [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hdeg : ∀ v : V, G.degree v ≤ 2) : Deg2Data G := by
  classical
  have hper : ∀ C : G.ConnectedComponent,
      ∃ (b : Bool) (e : C ≃ Fin (Nat.card C)), (b = true → 3 ≤ Nat.card C) ∧
        ∀ a₁ a₂ : C, C.toSimpleGraph.Adj a₁ a₂ ↔
          if b then (cycleGraph (Nat.card C)).Adj (e a₁) (e a₂)
          else (pathGraph (Nat.card C)).Adj (e a₁) (e a₂) := fun C ↦ by
    rcases degree_le_two_iff_connectedComponent_iso.mp hdeg C with ⟨⟨iso⟩⟩ | ⟨h3, ⟨iso⟩⟩
    · exact ⟨false, iso.toEquiv, (fun h ↦ by cases h), fun _ _ ↦ iso.map_rel_iff.symm⟩
    · exact ⟨true, iso.toEquiv, fun _ ↦ h3, fun _ _ ↦ iso.map_rel_iff.symm⟩
  exact ⟨fun C ↦ (hper C).choose, fun C hc ↦ (hper C).choose_spec.choose_spec.1 hc,
    fun C ↦ (hper C).choose_spec.choose, fun {C} a b ↦ (hper C).choose_spec.choose_spec.2 a b⟩

private noncomputable def Deg2Data.idx {G : SimpleGraph V} (d : Deg2Data G) (v : V) : ℕ :=
  (d.coord (G.connectedComponentMk v) ⟨v, rfl⟩).val

private noncomputable def Deg2Data.vert {G : SimpleGraph V} (d : Deg2Data G)
    (C : G.ConnectedComponent) (k : ℕ) (hk : k < Nat.card C) : V :=
  ((d.coord C).symm ⟨k, hk⟩).1

private lemma Deg2Data.coord_val {G : SimpleGraph V} (d : Deg2Data G)
    (C : G.ConnectedComponent) (x : C) : (d.coord C x).val = d.idx x.1 := by
  rcases x with ⟨v, rfl⟩; rfl

private lemma Deg2Data.vert_comp {G : SimpleGraph V} (d : Deg2Data G)
    (C : G.ConnectedComponent) (k : ℕ) (hk : k < Nat.card C) :
    G.connectedComponentMk (d.vert C k hk) = C := ((d.coord C).symm ⟨k, hk⟩).2

private lemma Deg2Data.vert_idx {G : SimpleGraph V} (d : Deg2Data G)
    (C : G.ConnectedComponent) (k : ℕ) (hk : k < Nat.card C) : d.idx (d.vert C k hk) = k := by
  have h1 := d.coord_val C ((d.coord C).symm ⟨k, hk⟩)
  rw [Equiv.apply_symm_apply] at h1; exact h1.symm

private lemma Deg2Data.vert_eq {G : SimpleGraph V} (d : Deg2Data G)
    {C : G.ConnectedComponent} {u : V} (hu : G.connectedComponentMk u = C)
    {k : ℕ} (hk : k < Nat.card C) (hidx : d.idx u = k) : u = d.vert C k hk :=
  congrArg Subtype.val ((d.coord C).eq_symm_apply.mpr
    (Fin.ext ((d.coord_val C ⟨u, hu⟩).trans hidx)))

private lemma Deg2Data.idx_lt {G : SimpleGraph V} (d : Deg2Data G)
    {C : G.ConnectedComponent} {u : V} (hu : G.connectedComponentMk u = C) :
    d.idx u < Nat.card C := (d.coord_val C ⟨u, hu⟩) ▸ (d.coord C ⟨u, hu⟩).isLt

private lemma Deg2Data.adj_step {G : SimpleGraph V} (d : Deg2Data G)
    (C : G.ConnectedComponent) (k : ℕ) (hk : k + 1 < Nat.card C) :
    G.Adj (d.vert C k (Nat.lt_of_succ_lt hk)) (d.vert C (k + 1) hk) := by
  change C.toSimpleGraph.Adj ((d.coord C).symm ⟨k, _⟩) ((d.coord C).symm ⟨k + 1, hk⟩)
  rw [d.hcoord_adj, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  split_ifs; exacts [cycleGraph_adj_step hk, pathGraph_adj.mpr (Or.inl rfl)]

private lemma Deg2Data.adj_close {G : SimpleGraph V} (d : Deg2Data G)
    (C : G.ConnectedComponent) (hc : d.isCyc C = true) :
    G.Adj (d.vert C (Nat.card C - 1) (by have := d.hcard3 C hc; omega))
      (d.vert C 0 (by have := d.hcard3 C hc; omega)) := by
  have h3 := d.hcard3 C hc
  change C.toSimpleGraph.Adj ((d.coord C).symm ⟨Nat.card C - 1, _⟩) ((d.coord C).symm ⟨0, _⟩)
  rw [d.hcoord_adj, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  simp only [hc, ↓reduceIte]; exact (cycleGraph_adj_close h3).symm

private lemma Deg2Data.adj_cases {G : SimpleGraph V} (d : Deg2Data G) {u v : V} (huv : G.Adj u v) :
    G.connectedComponentMk v = G.connectedComponentMk u ∧
      ((d.idx u + 1 = d.idx v ∨ d.idx v + 1 = d.idx u) ∨
        (d.isCyc (G.connectedComponentMk u) = true ∧
          (d.idx u = 0 ∧ d.idx v + 1 = Nat.card (G.connectedComponentMk u) ∨
            d.idx v = 0 ∧ d.idx u + 1 = Nat.card (G.connectedComponentMk u)))) := by
  let C := G.connectedComponentMk u
  have hvC : G.connectedComponentMk v = C := (ConnectedComponent.sound ⟨huv.toWalk⟩).symm
  refine ⟨hvC, ?_⟩
  have hc_adj : C.toSimpleGraph.Adj ⟨u, rfl⟩ ⟨v, hvC⟩ := huv; rw [d.hcoord_adj] at hc_adj
  have ha := d.coord_val C ⟨u, rfl⟩; have hb := d.coord_val C ⟨v, hvC⟩
  cases hc : d.isCyc C
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, pathGraph_adj] at hc_adj
    rw [ha, hb] at hc_adj; exact Or.inl hc_adj
  · simp only [hc, ↓reduceIte] at hc_adj
    have h3 := d.hcard3 C hc; have : NeZero (Nat.card C) := ⟨by omega⟩
    have h1val : (1 : Fin (Nat.card C)).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < Nat.card C)
    have hfin : ∀ a b : Fin (Nat.card C), a = b + 1 →
        b.val + 1 = a.val ∨ (a.val = 0 ∧ b.val + 1 = Nat.card C) := fun a b hab ↦ by
      have hva : a.val = (b.val + 1) % Nat.card C := by rw [hab, Fin.val_add, h1val]
      rcases eq_or_lt_of_le (show b.val + 1 ≤ Nat.card C from b.isLt) with heq | hlt1
      · right; rw [heq, Nat.mod_self] at hva; exact ⟨hva, heq⟩
      · left; rw [Nat.mod_eq_of_lt hlt1] at hva; exact hva.symm
    rcases eq_add_one_or_eq_add_one_of_cycleGraph_adj hc_adj with h | h <;>
      rcases hfin _ _ h with h1 | ⟨h1, h2⟩
    · exact Or.inl (Or.inl (by rw [← ha, ← hb]; exact h1))
    · exact Or.inr ⟨rfl, Or.inr ⟨by rw [← hb]; exact h1, by rw [← ha]; exact h2⟩⟩
    · exact Or.inl (Or.inr (by rw [← ha, ← hb]; exact h1))
    · exact Or.inr ⟨rfl, Or.inl ⟨by rw [← ha]; exact h1, by rw [← hb]; exact h2⟩⟩

private noncomputable def deg2PotRec {G : SimpleGraph V} (d : Deg2Data G) (σ : G.EdgeLabeling ℤˣ)
    (C : G.ConnectedComponent) : ℕ → ℤˣ
  | 0 => 1
  | k + 1 => if hk : k + 1 < Nat.card C then deg2PotRec d σ C k *
      σ.get (d.vert C k (Nat.lt_of_succ_lt hk)) (d.vert C (k + 1) hk) (d.adj_step C k hk) else 1

private noncomputable def Deg2Data.pot {G : SimpleGraph V} (d : Deg2Data G)
    (σ : G.EdgeLabeling ℤˣ) (v : V) : ℤˣ :=
  deg2PotRec d σ (G.connectedComponentMk v) (d.idx v)

private noncomputable def Deg2Data.switchedSign [Fintype V] {G : SimpleGraph V} (d : Deg2Data G)
    (σ : G.EdgeLabeling ℤˣ) : G.EdgeLabeling ℤˣ :=
  switchSet σ (Finset.univ.filter fun v ↦ d.pot σ v = -1)

private lemma Deg2Data.isSwitchingEquiv_switchedSign [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (d : Deg2Data G) (σ : G.EdgeLabeling ℤˣ) : IsSwitchingEquiv σ (d.switchedSign σ) :=
  isSwitchingEquiv_iff_exists_switchSet.mpr ⟨Finset.univ.filter fun v ↦ d.pot σ v = -1, rfl⟩

private lemma Deg2Data.switchedSign_step [Fintype V] {G : SimpleGraph V} (d : Deg2Data G)
    (σ : G.EdgeLabeling ℤˣ) {u v : V} (h : G.Adj u v)
    (hstep : d.idx u + 1 = d.idx v ∨ d.idx v + 1 = d.idx u) : (d.switchedSign σ).get u v h = 1 := by
  classical
  have hlt : ∀ {a b : V} (hab : G.Adj a b), d.idx a + 1 = d.idx b →
      (d.switchedSign σ).get a b hab = 1 := fun {a b} hab h1 ↦ by
    let C := G.connectedComponentMk a
    have hbC : G.connectedComponentMk b = C := (ConnectedComponent.sound ⟨hab.toWalk⟩).symm
    have hk : d.idx a + 1 < Nat.card C := h1 ▸ d.idx_lt hbC
    have ha_eq := d.vert_eq rfl (Nat.lt_of_succ_lt hk) rfl
    have hb_eq := d.vert_eq hbC hk h1.symm
    have hpot_v : ∀ (K : G.ConnectedComponent) (k : ℕ) (hk' : k < Nat.card K),
        d.pot σ (d.vert K k hk') = deg2PotRec d σ K k := fun K k hk' ↦ by
      dsimp only [Deg2Data.pot]; rw [d.vert_comp K k hk', d.vert_idx K k hk']
    have hpb : d.pot σ b = d.pot σ a * σ.get a b hab := by
      have ha1 : d.pot σ a = deg2PotRec d σ C (d.idx a) := by rw [congrArg (d.pot σ) ha_eq, hpot_v]
      have hge : σ.get (d.vert C (d.idx a) (Nat.lt_of_succ_lt hk))
          (d.vert C (d.idx a + 1) hk) (d.adj_step C (d.idx a) hk) = σ.get a b hab := by
        simp only [EdgeLabeling.get_eq]
        exact congrArg σ (Subtype.ext (congrArg₂ (fun x y ↦ s(x, y)) ha_eq.symm hb_eq.symm))
      rw [congrArg (d.pot σ) hb_eq, hpot_v, deg2PotRec]; simp only [hk, ↓reduceDIte, ← ha1, hge]
    have hget : (d.switchedSign σ).get a b hab = d.pot σ a * d.pot σ b * σ.get a b hab := by
      dsimp only [Deg2Data.switchedSign]; rw [switchSet_get]
      rcases Int.units_eq_one_or (d.pot σ a) with ha | ha <;>
        rcases Int.units_eq_one_or (d.pot σ b) with hb | hb <;> simp [Finset.mem_filter, ha, hb]
    rw [hget, hpb, show d.pot σ a * (d.pot σ a * σ.get a b hab) * σ.get a b hab =
      (d.pot σ a * d.pot σ a) * (σ.get a b hab * σ.get a b hab) by ac_rfl,
      units_sq_eq_one, units_sq_eq_one, mul_one]
  rcases hstep with h1 | h2
  · exact hlt h h1
  · rw [EdgeLabeling.get_comm v u h]; exact hlt h.symm h2

private noncomputable def Deg2Data.closeSign [Fintype V] {G : SimpleGraph V} (d : Deg2Data G)
    (σ : G.EdgeLabeling ℤˣ) (C : G.ConnectedComponent) : ℤˣ :=
  if hc : d.isCyc C = true then
    (d.switchedSign σ).get (d.vert C (Nat.card C - 1) (by have := d.hcard3 C hc; omega))
      (d.vert C 0 (by have := d.hcard3 C hc; omega)) (d.adj_close C hc)
  else 1

private def Deg2Data.fwdEdge {G : SimpleGraph V} (d : Deg2Data G) (v w : V) : Prop :=
  d.idx v + 1 = d.idx w ∨ (d.isCyc (G.connectedComponentMk v) = true ∧
    d.idx w = 0 ∧ d.idx v + 1 = Nat.card (G.connectedComponentMk v))

private def Deg2Data.isFlip [Fintype V] {G : SimpleGraph V} (d : Deg2Data G)
    (σ : G.EdgeLabeling ℤˣ) (v w : V) : Prop :=
  d.isCyc (G.connectedComponentMk v) = true ∧ d.idx v = 0 ∧
    d.idx w + 1 = Nat.card (G.connectedComponentMk v) ∧
    d.closeSign σ (G.connectedComponentMk v) = -1

private noncomputable def Deg2Data.orientVal [Fintype V] {G : SimpleGraph V} (d : Deg2Data G)
    (σ : G.EdgeLabeling ℤˣ) (v : V) (e : G.edgeSet) : ℤ := by
  classical
  exact if v ∈ (e : Sym2 V) then
    if d.isFlip σ v (otherVert v e) then 1 else if d.fwdEdge v (otherVert v e) then 1 else -1
  else 0

private lemma Deg2Data.orientVal_eq_one_iff [Fintype V] {G : SimpleGraph V} (d : Deg2Data G)
    (σ : G.EdgeLabeling ℤˣ) {a b : V} (hab : a ≠ b) {e : G.edgeSet} (he : (e : Sym2 V) = s(a, b)) :
    d.orientVal σ a e = 1 ↔ d.isFlip σ a b ∨ d.fwdEdge a b := by
  classical
  dsimp only [Deg2Data.orientVal]
  simp only [he ▸ Sym2.mem_mk_left a b, ↓reduceIte, otherVert_eq_of_mem_eq hab he]
  by_cases h1 : d.isFlip σ a b <;> by_cases h2 : d.fwdEdge a b <;> simp [h1, h2]

private lemma Deg2Data.orientVal_eq_neg_one [Fintype V] {G : SimpleGraph V} (d : Deg2Data G)
    (σ : G.EdgeLabeling ℤˣ) {a b : V} (hab : a ≠ b) {e : G.edgeSet} (he : (e : Sym2 V) = s(a, b))
    (hnf : ¬ d.isFlip σ a b) (hnfw : ¬ d.fwdEdge a b) : d.orientVal σ a e = -1 := by
  classical
  dsimp only [Deg2Data.orientVal]
  simp only [he ▸ Sym2.mem_mk_left a b, ↓reduceIte, otherVert_eq_of_mem_eq hab he, hnf, hnfw]

private lemma Deg2Data.orientVal_step [Fintype V] {G : SimpleGraph V} (d : Deg2Data G)
    (σ : G.EdgeLabeling ℤˣ) {a b : V} (hab : G.Adj a b) (hstep : d.idx a + 1 = d.idx b)
    {e : G.edgeSet} (he : (e : Sym2 V) = s(a, b)) :
    d.orientVal σ a e = 1 ∧ d.orientVal σ b e = -1 := by
  have hbC : G.connectedComponentMk b = G.connectedComponentMk a :=
    (ConnectedComponent.sound ⟨hab.toWalk⟩).symm
  have hblt := d.idx_lt hbC
  have hfwdb : ¬ d.fwdEdge b a := by
    rintro (h | ⟨hc, _, hl⟩) <;> [omega; (have := d.hcard3 _ (hbC ▸ hc); rw [hbC] at hl; omega)]
  exact ⟨(d.orientVal_eq_one_iff σ hab.ne he).mpr (Or.inr (Or.inl hstep)),
    d.orientVal_eq_neg_one σ hab.ne.symm (he.trans Sym2.eq_swap) (fun ⟨_, h0, _, _⟩ ↦ by omega)
      hfwdb⟩

private lemma Deg2Data.orientVal_close [Fintype V] {G : SimpleGraph V} (d : Deg2Data G)
    (σ : G.EdgeLabeling ℤˣ) (C : G.ConnectedComponent) (hc : d.isCyc C = true)
    {e : G.edgeSet} (he : (e : Sym2 V) =
      s(d.vert C (Nat.card C - 1) (by have := d.hcard3 C hc; omega),
        d.vert C 0 (by have := d.hcard3 C hc; omega))) :
    d.orientVal σ (d.vert C (Nat.card C - 1) (by have := d.hcard3 C hc; omega)) e = 1 ∧
      d.orientVal σ (d.vert C 0 (by have := d.hcard3 C hc; omega)) e =
        if d.closeSign σ C = -1 then 1 else -1 := by
  have h3 := d.hcard3 C hc
  have huC := d.vert_comp C (Nat.card C - 1) (by omega); have hvC := d.vert_comp C 0 (by omega)
  have hu_idx := d.vert_idx C (Nat.card C - 1) (by omega); have hv_idx := d.vert_idx C 0 (by omega)
  have hadj := d.adj_close C hc
  refine ⟨(d.orientVal_eq_one_iff σ hadj.ne he).mpr
      (Or.inr (Or.inr ⟨by rwa [huC], hv_idx, by rw [huC, hu_idx]; omega⟩)), ?_⟩
  by_cases hneg : d.closeSign σ C = -1
  · simp only [hneg, ↓reduceIte]
    exact (d.orientVal_eq_one_iff σ hadj.ne.symm (he.trans Sym2.eq_swap)).mpr
      (Or.inl ⟨by rwa [hvC], hv_idx, by rw [hvC, hu_idx]; omega, by rwa [hvC]⟩)
  · simp only [hneg, ↓reduceIte]
    exact d.orientVal_eq_neg_one σ hadj.ne.symm (he.trans Sym2.eq_swap)
      (fun ⟨_, _, _, hs⟩ ↦ hneg (by rwa [hvC] at hs))
      (by rintro (h | ⟨_, h0, _⟩) <;> [rw [hv_idx, hu_idx] at h; rw [hu_idx] at h0] <;> omega)

private lemma Deg2Data.close_endpoints {G : SimpleGraph V} (d : Deg2Data G) {u v : V}
    (hvC : G.connectedComponentMk v = G.connectedComponentMk u)
    (hc : d.isCyc (G.connectedComponentMk u) = true)
    (hcl : d.idx u = 0 ∧ d.idx v + 1 = Nat.card (G.connectedComponentMk u) ∨
      d.idx v = 0 ∧ d.idx u + 1 = Nat.card (G.connectedComponentMk u)) :
    let C := G.connectedComponentMk u; let h3 := d.hcard3 C hc
    (u = d.vert C 0 (by omega) ∧ v = d.vert C (Nat.card C - 1) (by omega)) ∨
      (u = d.vert C (Nat.card C - 1) (by omega) ∧ v = d.vert C 0 (by omega)) := by
  intro C h3; have hC : G.connectedComponentMk u = C := rfl
  rcases hcl with ⟨hu0, hv_last⟩ | ⟨hv0, hu_last⟩
  · exact Or.inl ⟨d.vert_eq hC (by omega) hu0,
      d.vert_eq (hvC.trans hC) (by omega) (Nat.eq_sub_of_add_eq (by rwa [← hC]))⟩
  · exact Or.inr ⟨d.vert_eq hC (by omega) (Nat.eq_sub_of_add_eq (by rwa [← hC])),
      d.vert_eq (hvC.trans hC) (by omega) hv0⟩

private noncomputable def Deg2Data.orient [Fintype V] {G : SimpleGraph V} (d : Deg2Data G)
    (σ : G.EdgeLabeling ℤˣ) : Orientation (d.switchedSign σ) := by
  classical
  refine ⟨d.orientVal σ, fun v e hv ↦ by simp [Deg2Data.orientVal, hv], fun v e hv ↦ by
    dsimp only [Deg2Data.orientVal]; split_ifs <;> simp_all, fun u v huv ↦ ?_⟩
  obtain ⟨hvC, hcases⟩ := d.adj_cases huv
  rcases hcases with (h1 | h2) | ⟨hc, hcl⟩
  · obtain ⟨ha, hb⟩ := d.orientVal_step σ huv h1 (e := ⟨s(u, v), huv⟩) rfl
    rw [ha, hb, d.switchedSign_step σ huv (Or.inl h1)]; norm_num
  · obtain ⟨hb, ha⟩ := d.orientVal_step σ huv.symm h2 (e := ⟨s(u, v), huv⟩) Sym2.eq_swap
    rw [ha, hb, d.switchedSign_step σ huv (Or.inr h2)]; norm_num
  · let C := G.connectedComponentMk u; have hc' : d.isCyc C = true := hc; have h3 := d.hcard3 C hc'
    have hrun : ∀ {a b : V}, a = d.vert C (Nat.card C - 1) (by omega) →
        b = d.vert C 0 (by omega) → (⟨s(u, v), huv⟩ : G.edgeSet).1 = s(a, b) →
        d.orientVal σ a ⟨s(u, v), huv⟩ * d.orientVal σ b ⟨s(u, v), huv⟩ =
          -((d.switchedSign σ).get u v huv : ℤ) := fun {a b} ha hb he_ab ↦ by
      have he_c := he_ab.trans (congrArg₂ (fun x y ↦ s(x, y)) ha hb)
      obtain ⟨h1, h2⟩ := d.orientVal_close σ C hc' he_c
      have hσc : (d.switchedSign σ).get u v huv = d.closeSign σ C := by
        simp only [Deg2Data.closeSign, hc', ↓reduceDIte, EdgeLabeling.get_eq]
        exact congrArg _ (Subtype.ext he_c)
      rw [← ha] at h1; rw [← hb] at h2; rw [h1, h2, hσc]
      rcases Int.units_eq_one_or (d.closeSign σ C) with hs | hs <;> simp [hs]
    rcases d.close_endpoints hvC hc hcl with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [mul_comm]; exact hrun hv hu Sym2.eq_swap
    · exact hrun hu hv rfl

private lemma walk_lift_deleteEdges {W : Type*} {H : SimpleGraph W} (τ : H.EdgeLabeling ℤˣ)
    (F : Set (Sym2 W)) :
    ∀ {a b : W} (p : H.Walk a b), (∀ x ∈ p.edges, x ∉ F) →
      ∃ q : (H.deleteEdges F).Walk a b,
        q.map ⟨id, fun h ↦ (deleteEdges_adj.mp h).1⟩ = p ∧
        q.sign (restrictDeleteEdges τ F) = p.sign τ
  | _, _, .nil, _ => ⟨Walk.nil, rfl, rfl⟩
  | _, _, .cons h₁₂ p₁, hp => by
    obtain ⟨q₁, hm, hs⟩ := walk_lift_deleteEdges τ F p₁ (fun x hx ↦ hp x (by simp [hx]))
    exact ⟨Walk.cons (deleteEdges_adj.mpr ⟨h₁₂, hp _ (by simp)⟩) q₁, by simp [hm], by
      rw [Walk.sign_cons, Walk.sign_cons, hs]; rfl⟩

private lemma Deg2Data.negCycComps_le [Fintype V] {G : SimpleGraph V}
    (d : Deg2Data G) {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ)
    (negCycComps : Finset G.ConnectedComponent)
    (hsub_cyc : ∀ C ∈ negCycComps, d.isCyc C = true ∧ d.closeSign σ C = -1) :
    negCycComps.card ≤ frustrationIndex (combLineSignOf η) := by
  classical
  obtain ⟨F_L, _, hFbal, hFcard⟩ := exists_frustrationIndex (combLineSignOf η); rw [← hFcard]
  let η' := d.orient σ
  have hcyc_hit : ∀ C ∈ negCycComps, ∃ x ∈ F_L, ∃ e₁ e₂ : G.edgeSet, x = s(e₁, e₂) ∧
      (∃ v₁ ∈ (e₁ : Sym2 V), G.connectedComponentMk v₁ = C) ∧
      (∃ v₂ ∈ (e₂ : Sym2 V), G.connectedComponentMk v₂ = C) := fun C hC ↦ by
    obtain ⟨hc, hsC⟩ := hsub_cyc C hC; have h3 := d.hcard3 C hc
    let n := Nat.card C; have : NeZero n := ⟨by omega⟩
    have h1val : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < n)
    let cycV (i : Fin n) : V := d.vert C i.1 i.2
    have hcycV_inj : Injective cycV := fun i j hij ↦ Fin.ext <| by
      dsimp only [cycV] at hij; rw [← d.vert_idx C i.1 i.2, hij, d.vert_idx C j.1 j.2]
    have hsucc : ∀ (k : ℕ) (hk : k + 1 < n), (⟨k, Nat.lt_of_succ_lt hk⟩ + 1 : Fin n) =
        ⟨k + 1, hk⟩ := fun k hk ↦ Fin.ext (by rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hk])
    have hlast : (⟨n - 1, by omega⟩ + 1 : Fin n) = ⟨0, by omega⟩ := Fin.ext <| by
      rw [Fin.val_add, h1val, show n - 1 + 1 = n by omega, Nat.mod_self]
    have hadj_fin : ∀ i : Fin n, G.Adj (cycV i) (cycV (i + 1)) := fun i ↦ by
      by_cases hi : i.1 + 1 < n
      · rw [hsucc i.1 hi]; exact d.adj_step C i.1 hi
      · rw [show i = ⟨n - 1, by omega⟩ from Fin.ext (by have := i.isLt; dsimp only [n] at *; omega),
          hlast]; exact d.adj_close C hc
    let lineV (i : Fin n) : G.edgeSet := ⟨s(cycV i, cycV (i + 1)), hadj_fin i⟩
    have hlineV_inj : Injective lineV := fun i j hij ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val hij) with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hcycV_inj h1
      · have hv := congrArg Fin.val <| calc (1 + 1 : Fin n)
            = j + (1 + 1) - j := (add_sub_cancel_left j (1 + 1)).symm
          _ = (i + 1) - j := by rw [← add_assoc, ← hcycV_inj h1]
          _ = 0 := by rw [hcycV_inj h2, sub_self]
        rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega : 2 < n), Fin.val_zero] at hv; omega
    let lineHom : cycleGraph n →g G.lineGraph := ⟨lineV, fun {i j} hij ↦ by
      have hne1 : ∀ b : Fin n, b ≠ b + 1 := fun b h ↦ by
        have hv := congrArg Fin.val
          (show (1 : Fin n) = 0 by simpa [add_comm] using sub_eq_zero.mpr h.symm)
        rw [h1val, Fin.val_zero] at hv; omega
      rcases eq_add_one_or_eq_add_one_of_cycleGraph_adj hij with rfl | rfl
      · exact lineGraph_adj_iff_exists.mpr ⟨hlineV_inj.ne (hne1 i), cycV (i + 1),
          Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
      · exact lineGraph_adj_iff_exists.mpr ⟨(hlineV_inj.ne (hne1 j)).symm, cycV (j + 1),
          Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩⟩
    let w := (cycleGraphSimpleCycle n h3).map lineHom
    have hstep_val : ∀ (k : ℕ) (hk : k + 1 < n),
        d.orientVal σ (cycV ⟨k, Nat.lt_of_succ_lt hk⟩) (lineV ⟨k, Nat.lt_of_succ_lt hk⟩) = 1 ∧
        d.orientVal σ (cycV ⟨k + 1, hk⟩) (lineV ⟨k, Nat.lt_of_succ_lt hk⟩) = -1 := fun k hk ↦
      d.orientVal_step σ (d.adj_step C k hk) (by rw [d.vert_idx C k _, d.vert_idx C (k + 1) _])
        (by dsimp only [lineV]; rw [hsucc k hk])
    have he_last : (lineV ⟨n - 1, by omega⟩ : Sym2 V) =
        s(cycV ⟨n - 1, by omega⟩, cycV ⟨0, by omega⟩) := by dsimp only [lineV]; rw [hlast]
    have hclose_val := d.orientVal_close σ C hc he_last
    have hw_sign_η' : w.sign (combLineSignOf η') = -1 := by
      rw [walk_sign_pullback lineHom (combLineSignOf η') (cycleGraphSimpleCycle n h3),
        cycleGraphSimpleCycle_sign_of_step_one h3]
      · have hadj_c : G.lineGraph.Adj (lineV ⟨0, by omega⟩) (lineV ⟨n - 1, by omega⟩) :=
          lineHom.map_rel (cycleGraph_adj_close h3)
        change (combLineSignOf η').get (lineV ⟨0, by omega⟩) (lineV ⟨n - 1, by omega⟩) hadj_c = -1
        rw [combLineSignOf_get_of_mem η' hadj_c (Sym2.mem_mk_left _ _)
          (he_last ▸ Sym2.mem_mk_right _ _)]
        apply Units.ext; simp only [Units.val_neg, Units.val_mul, Orientation.coe_incUnit]
        have hval2 := hclose_val.2; simp only [hsC, ↓reduceIte] at hval2
        rw [show η'.val = d.orientVal σ from rfl, (hstep_val 0 (by omega)).1, hval2]; norm_num
      · intro k hk
        have hadj_l : G.lineGraph.Adj (lineV ⟨k + 1, hk⟩) (lineV ⟨k, Nat.lt_of_succ_lt hk⟩) :=
          lineHom.map_rel (cycleGraph_adj_step hk).symm
        change (combLineSignOf η').get (lineV ⟨k + 1, hk⟩)
          (lineV ⟨k, Nat.lt_of_succ_lt hk⟩) hadj_l = 1
        rw [combLineSignOf_get_of_mem η' hadj_l (Sym2.mem_mk_left _ _)
          (by dsimp only [lineV]; rw [hsucc k hk]; exact Sym2.mem_mk_right _ _)]
        apply Units.ext
        simp only [Units.val_neg, Units.val_mul, Orientation.coe_incUnit, Units.val_one]
        have hval1 : d.orientVal σ (cycV ⟨k + 1, hk⟩) (lineV ⟨k + 1, hk⟩) = 1 := by
          by_cases hlast' : k + 1 = n - 1
          · rw [show (⟨k + 1, hk⟩ : Fin n) = ⟨n - 1, by omega⟩ from Fin.ext hlast']
            exact hclose_val.1
          · exact (hstep_val (k + 1) (by omega)).1
        rw [show η'.val = d.orientVal σ from rfl, hval1, (hstep_val k hk).2]; norm_num
    obtain ⟨S_L, hSL⟩ := isSwitchingEquiv_iff_exists_switchSet.mp
      (IsSwitchingEquiv.combLineSignOf (d.isSwitchingEquiv_switchedSign σ) η η')
    by_contra hnone
    have hw_v : ∀ e ∈ w.support, ∃ v ∈ (e : Sym2 V), G.connectedComponentMk v = C := fun e he ↦ by
      dsimp only [w] at he; rw [Walk.support_map, List.mem_map] at he
      obtain ⟨i, _, rfl⟩ := he; exact ⟨cycV i, Sym2.mem_mk_left _ _, d.vert_comp C i.1 i.2⟩
    obtain ⟨w', hw'_map, hw'_sign⟩ := walk_lift_deleteEdges (combLineSignOf η) _ w fun x hx hxF ↦ by
      induction x using Sym2.ind with | _ e₁ e₂ =>
      exact hnone ⟨s(e₁, e₂), hxF, e₁, e₂, rfl, hw_v e₁ (Walk.fst_mem_support_of_mem_edges w hx),
        hw_v e₂ (Walk.snd_mem_support_of_mem_edges w hx)⟩
    have hw_cyc := (Walk.isCycle_map_iff_of_injective (show Injective lineHom from hlineV_inj)).mpr
      (cycleGraphSimpleCycle_isCycle n h3)
    have h1 := hFbal w' ((Walk.isCycle_map_iff_of_injective (show Injective
      (⟨id, fun h ↦ (deleteEdges_adj.mp h).1⟩ : G.lineGraph.deleteEdges _ →g G.lineGraph) from
      injective_id)).mp (hw'_map.symm ▸ hw_cyc))
    rw [hw'_sign, ← Walk.sign_switchSet (combLineSignOf η) S_L w, hSL, hw_sign_η'] at h1
    exact absurd h1 (by decide)
  let pick (C : {C // C ∈ negCycComps}) : Sym2 G.edgeSet := (hcyc_hit C.1 C.2).choose
  have hpick_inj : Injective pick := fun ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ heq ↦ by
    obtain ⟨_, e₁, _, he₁, ⟨v₁, hv₁, hC₁⟩, _⟩ := (hcyc_hit C₁ h₁).choose_spec
    obtain ⟨_, e₂, e₂', he₂, ⟨v₂, hv₂, hC₂⟩, ⟨v₂', hv₂', hC₂'⟩⟩ := (hcyc_hit C₂ h₂).choose_spec
    have hv_same : ∀ {e : G.edgeSet} {a b : V}, a ∈ (e : Sym2 V) → b ∈ (e : Sym2 V) →
        G.connectedComponentMk a = G.connectedComponentMk b := fun {e a b} ha hb ↦ by
      have ⟨ha_adj, hs_a⟩ := sym2_mem_edge_cases ha
      rcases Sym2.mem_iff.mp (hs_a ▸ hb : b ∈ s(a, otherVert a e)) with rfl | rfl
      · rfl
      · exact ConnectedComponent.sound ⟨ha_adj.toWalk⟩
    apply Subtype.ext
    rcases Sym2.eq_iff.mp (he₁.symm.trans (heq.trans he₂)) with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hC₁.symm.trans ((hv_same hv₁ hv₂).trans hC₂)
    · exact hC₁.symm.trans ((hv_same hv₁ hv₂').trans hC₂')
  calc negCycComps.card = (negCycComps.attach.image pick).card := by
        rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_attach]
    _ ≤ F_L.card := Finset.card_le_card fun x hx ↦ by
        obtain ⟨⟨C, hC⟩, _, rfl⟩ := Finset.mem_image.mp hx; exact (hcyc_hit C hC).choose_spec.1

/-- **Theorem 3.8(iii) (Combinatorial Equality for Maximum Degree at most `2`)**: when every
vertex of `G` has degree at most `2`,
$\ell(\mathcal{T}_C(\Sigma_\eta)) = m + \ell(\mathcal{L}_C(\Sigma_\eta))$. -/
theorem frustrationIndex_combTotalSignOf_eq_of_degree_le_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ)
    (hdeg : ∀ v : V, G.degree v ≤ 2) :
    frustrationIndex (combTotalSignOf η) =
      G.edgeFinset.card + frustrationIndex (combLineSignOf η) := by
  classical
  refine le_antisymm ?_ (frustrationIndex_combTotalSignOf_ge η)
  let d := mkDeg2Data hdeg; let η' := d.orient σ
  let negCycComps : Finset G.ConnectedComponent :=
    Finset.univ.filter fun C ↦ d.isCyc C = true ∧ d.closeSign σ C = -1
  have hnegCyc_le := d.negCycComps_le η negCycComps fun _ hC ↦ (Finset.mem_filter.mp hC).2
  have htri_one : ∀ e : G.edgeSet,
      (negEdgeFinset (combTotalSignOf η') ∩ typeDEdgeTri e).card = 1 := fun e ↦
    typeDEdgeTri_inter_card_one η' (combTotalSignOf η')
      (fun h ↦ combTotalSignOf_get_inl_inl η' h) (fun h ↦ combTotalSignOf_get_inl_inr η' h) e
      (by rintro ⟨h1, h2⟩; have huv := edge_out_adj e
          have he_out : (e : Sym2 V) = s(e.1.out.1, e.1.out.2) :=
            (Sym2.mk_fst_out_snd_out e.1).symm
          obtain ⟨hvC, hcases⟩ := d.adj_cases huv
          rcases hcases with (h1c | h2c) | ⟨hc, hcl⟩
          · have := (d.orientVal_step σ huv h1c he_out).1
            change d.orientVal σ _ e = -1 at h1; omega
          · have := (d.orientVal_step σ huv.symm h2c (he_out.trans Sym2.eq_swap)).1
            change d.orientVal σ _ e = -1 at h2; omega
          · have h3 := d.hcard3 (G.connectedComponentMk e.1.out.1) hc
            rcases d.close_endpoints hvC hc hcl with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · have hl := (d.orientVal_close σ _ hc
                (he_out.trans (Sym2.eq_swap.trans (congrArg₂ (fun x y ↦ s(x, y)) hv hu)))).1
              rw [← hv] at hl; change d.orientVal σ _ e = -1 at h2; omega
            · have hl := (d.orientVal_close σ _ hc
                (he_out.trans (congrArg₂ (fun x y ↦ s(x, y)) hu hv))).1
              rw [← hu] at hl; change d.orientVal σ _ e = -1 at h1; omega)
  have hline_neg_le : negEdgeCount (combLineSignOf η') ≤ negCycComps.card := by
    let cycPair (C : {C // C ∈ negCycComps}) : Sym2 G.edgeSet :=
      let hc := (Finset.mem_filter.mp C.2).2.1; have h3 := d.hcard3 C.1 hc
      s(⟨s(d.vert C.1 (Nat.card C.1 - 1) (by omega), d.vert C.1 0 (by omega)), d.adj_close C.1 hc⟩,
        ⟨s(d.vert C.1 0 (by omega), d.vert C.1 1 (by omega)), d.adj_step C.1 0 (by omega)⟩)
    have hsub : negEdgeFinset (combLineSignOf η') ⊆ negCycComps.attach.image cycPair := by
      intro x hx; induction x using Sym2.ind with | _ e₁ e₂ =>
      obtain ⟨hadj, hget⟩ := sym2_mem_negEdgeFinset_iff.mp hx; set v := lineGraphCommonVert hadj
      have hv₁ : v ∈ (e₁ : Sym2 V) := lineGraphCommonVert_mem_left hadj
      have hv₂ : v ∈ (e₂ : Sym2 V) := lineGraphCommonVert_mem_right hadj
      rw [combLineSignOf_get_of_mem η' hadj hv₁ hv₂] at hget
      have hsame_sign : d.orientVal σ v e₁ = d.orientVal σ v e₂ := by
        have hv3 := congrArg Units.val (neg_inj.mp hget)
        simp only [Units.val_mul, Units.val_one, Orientation.coe_incUnit] at hv3
        rcases η'.eq_one_or_neg_one_of_mem v e₁ hv₁ with ha | ha <;>
          rcases η'.eq_one_or_neg_one_of_mem v e₂ hv₂ with hb | hb <;>
          simp only [show η'.val = d.orientVal σ from rfl] at ha hb <;>
          (change d.orientVal σ v e₁ * d.orientVal σ v e₂ = 1 at hv3; nlinarith)
      have hpm : d.orientVal σ v e₁ = 1 ∨ d.orientVal σ v e₁ = -1 :=
        η'.eq_one_or_neg_one_of_mem v e₁ hv₁
      have hw₁_c := sym2_mem_edge_cases hv₁; have hw₂_c := sym2_mem_edge_cases hv₂
      have hw_ne : otherVert v e₁ ≠ otherVert v e₂ := fun h ↦
        hadj.ne (Subtype.ext (hw₁_c.2.trans (by rw [h]; exact hw₂_c.2.symm)))
      obtain ⟨hw₁C, hcases₁⟩ := d.adj_cases hw₁_c.1; obtain ⟨hw₂C, hcases₂⟩ := d.adj_cases hw₂_c.1
      have hw_idx_ne : d.idx (otherVert v e₁) ≠ d.idx (otherVert v e₂) := fun h ↦
        hw_ne ((d.vert_eq hw₁C (d.idx_lt hw₁C) rfl).trans
          (d.vert_eq hw₂C (d.idx_lt hw₁C) h.symm).symm)
      have hflip_pair : ∀ {a b : V} {ea eb : G.edgeSet}, (ea : Sym2 V) = s(v, a) →
          (eb : Sym2 V) = s(v, b) → G.connectedComponentMk a = G.connectedComponentMk v →
          G.connectedComponentMk b = G.connectedComponentMk v → d.isFlip σ v a →
          ¬ d.isFlip σ v b → d.fwdEdge v b → s(ea, eb) ∈ negCycComps.attach.image cycPair := by
        intro a b ea eb hea heb haC hbC ⟨hc, hv0, ha_last, hsneg⟩ _ hfwdb
        have h3 := d.hcard3 (G.connectedComponentMk v) hc
        have hb1 : d.idx b = 1 := by rcases hfwdb with h | ⟨_, _, hl⟩ <;> omega
        refine Finset.mem_image.mpr
          ⟨⟨G.connectedComponentMk v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, hsneg⟩⟩,
            Finset.mem_attach _ _, ?_⟩
        dsimp only [cycPair]; exact congrArg₂ (fun x y ↦ s(x, y))
          (Subtype.ext (hea.trans (Sym2.eq_swap.trans (congrArg₂ (fun x y ↦ s(x, y))
            (d.vert_eq haC (k := Nat.card (G.connectedComponentMk v) - 1) (by omega) (by omega))
            (d.vert_eq rfl (k := 0) (by omega) hv0))))).symm
          (Subtype.ext (heb.trans (congrArg₂ (fun x y ↦ s(x, y))
            (d.vert_eq rfl (k := 0) (by omega) hv0)
            (d.vert_eq hbC (k := 1) (by omega) hb1)))).symm
      rcases hpm with h1 | h1
      · have h2 : d.orientVal σ v e₂ = 1 := hsame_sign.symm.trans h1
        rw [d.orientVal_eq_one_iff σ hw₁_c.1.ne hw₁_c.2] at h1
        rw [d.orientVal_eq_one_iff σ hw₂_c.1.ne hw₂_c.2] at h2
        by_cases hf1 : d.isFlip σ v (otherVert v e₁) <;>
          by_cases hf2 : d.isFlip σ v (otherVert v e₂)
        · obtain ⟨_, _, _, _⟩ := hf1; obtain ⟨_, _, _, _⟩ := hf2; exact (hw_idx_ne (by omega)).elim
        · exact hflip_pair hw₁_c.2 hw₂_c.2 hw₁C hw₂C hf1 hf2 (h2.resolve_left hf2)
        · rw [Sym2.eq_swap]
          exact hflip_pair hw₂_c.2 hw₁_c.2 hw₂C hw₁C hf2 hf1 (h1.resolve_left hf1)
        · rcases h1.resolve_left hf1 with _ | ⟨_, _, _⟩ <;>
            rcases h2.resolve_left hf2 with _ | ⟨_, _, _⟩ <;>
            (have := d.idx_lt hw₁C; have := d.idx_lt hw₂C; omega)
      · have hne1 : ¬ d.orientVal σ v e₁ = 1 := by omega
        have hne2 : ¬ d.orientVal σ v e₂ = 1 := by omega
        rw [d.orientVal_eq_one_iff σ hw₁_c.1.ne hw₁_c.2] at hne1
        rw [d.orientVal_eq_one_iff σ hw₂_c.1.ne hw₂_c.2] at hne2; push Not at hne1 hne2
        rcases hcases₁ with (h1 | h1) | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;>
          rcases hcases₂ with (h2 | h2) | ⟨_, ⟨h2, _⟩ | ⟨h2, _⟩⟩ <;>
          first | exact (hne1.2 (Or.inl h1)).elim | exact (hne2.2 (Or.inl h2)).elim |
            exact (hne1.2 (Or.inr ⟨‹_›, h1, ‹_›⟩)).elim |
            exact (hne2.2 (Or.inr ⟨‹_›, h2, ‹_›⟩)).elim | exact (hw_idx_ne (by omega)).elim
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans Finset.card_attach.le)
  have hsw_tot : IsSwitchingEquiv (combTotalSignOf η) (combTotalSignOf η') :=
    IsSwitchingEquiv.combTotalSignOf (d.isSwitchingEquiv_switchedSign σ) η η'
  rw [IsSwitchingEquiv.frustrationIndex_eq hsw_tot, frustrationIndex_eq_sInf_negEdgeCount_switchSet]
  calc sInf {k : ℕ | ∃ U : Finset (V ⊕ G.edgeSet),
        negEdgeCount (switchSet (combTotalSignOf η') U) = k}
      ≤ negEdgeCount (combTotalSignOf η') := Nat.sInf_le ⟨∅, by rw [switchSet_empty]⟩
    _ = G.edgeFinset.card + negEdgeCount (combLineSignOf η') :=
        negEdgeCount_totalSign_eq_of_tri_one (combTotalSignOf η') (combLineSignOf η')
          (fun h ↦ combTotalSignOf_get_inr_inr η' h) htri_one
    _ ≤ G.edgeFinset.card + frustrationIndex (combLineSignOf η) :=
        Nat.add_le_add_left (hline_neg_le.trans hnegCyc_le) _

/-- **Theorem 3.8(iii) (Canonical Combinatorial Equality for Maximum Degree at most `2`)**:
when every vertex of `G` has degree at most `2`,
$\ell(\mathcal{T}_C(\Sigma)) = m + \ell(\mathcal{L}_C(\Sigma))$. -/
theorem frustrationIndex_combTotalSign_eq_of_degree_le_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) (hdeg : ∀ v : V, G.degree v ≤ 2) :
    frustrationIndex (combTotalSign σ) = G.edgeFinset.card + frustrationIndex (combLineSign σ) :=
  frustrationIndex_combTotalSignOf_eq_of_degree_le_two (defaultOrientation σ) hdeg

/-- **Theorem 3.8(iv) (Minimum Spectral Frustration Index)**:
$\ell(\mathcal{T}_S(\Sigma_\eta)) = m$ if and only if $\Sigma$ is antibalanced. -/
theorem frustrationIndex_specTotalSignOf_eq_card_iff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) :
    frustrationIndex (specTotalSignOf η) = G.edgeFinset.card ↔ IsAntibalanced σ := by
  classical
  have hline_eq : frustrationIndex (specLineSignOf η) = frustrationIndex (specLineSign σ) :=
    IsSwitchingEquiv.frustrationIndex_eq (isSwitchingEquiv_specLineSignOf η (defaultOrientation σ))
  rw [frustrationIndex_specTotalSignOf_eq η, hline_eq, Nat.add_eq_left,
    frustrationIndex_eq_zero_iff, isBalanced_specLineSign_iff]

/-- **Theorem 3.8(iv) (Canonical Minimum Spectral Frustration Index)**:
$\ell(\mathcal{T}_S(\Sigma)) = m$ if and only if $\Sigma$ is antibalanced. -/
theorem frustrationIndex_specTotalSign_eq_card_iff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) :
    frustrationIndex (specTotalSign σ) = G.edgeFinset.card ↔ IsAntibalanced σ :=
  frustrationIndex_specTotalSignOf_eq_card_iff (defaultOrientation σ)

/-- **Theorem 3.8(iv) (Minimum Combinatorial Frustration Index)**:
$\ell(\mathcal{T}_C(\Sigma_\eta)) = m$ if and only if every vertex of `G` has degree at most `2`
and $\Sigma$ is balanced. -/
theorem frustrationIndex_combTotalSignOf_eq_card_iff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) :
    frustrationIndex (combTotalSignOf η) = G.edgeFinset.card ↔
      (∀ v : V, G.degree v ≤ 2) ∧ SimpleGraph.IsBalanced σ := by
  classical
  have hline_eq : frustrationIndex (combLineSignOf η) = frustrationIndex (combLineSign σ) :=
    IsSwitchingEquiv.frustrationIndex_eq (isSwitchingEquiv_combLineSignOf η (defaultOrientation σ))
  constructor
  · intro heq
    have hge := frustrationIndex_combTotalSignOf_ge η
    have h0 : frustrationIndex (combLineSign σ) = 0 := by omega
    rwa [frustrationIndex_eq_zero_iff, isBalanced_combLineSign_iff] at h0
  · rintro ⟨hdeg, hbal⟩
    have h0 : frustrationIndex (combLineSignOf η) = 0 := by
      rw [hline_eq, frustrationIndex_eq_zero_iff, isBalanced_combLineSign_iff]; exact ⟨hdeg, hbal⟩
    rw [frustrationIndex_combTotalSignOf_eq_of_degree_le_two η hdeg, h0, add_zero]

/-- **Theorem 3.8(iv) (Canonical Minimum Combinatorial Frustration Index)**:
$\ell(\mathcal{T}_C(\Sigma)) = m$ if and only if every vertex of `G` has degree at most `2` and
$\Sigma$ is balanced. -/
theorem frustrationIndex_combTotalSign_eq_card_iff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) :
    frustrationIndex (combTotalSign σ) = G.edgeFinset.card ↔
      (∀ v : V, G.degree v ≤ 2) ∧ SimpleGraph.IsBalanced σ :=
  frustrationIndex_combTotalSignOf_eq_card_iff (defaultOrientation σ)

end Theorem35FrustrationIndex

end Papers.arxiv_1908_02001
