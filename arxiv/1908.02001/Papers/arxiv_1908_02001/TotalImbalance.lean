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

public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Papers.arxiv_1908_02001.TotalTriangles

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.ENatToNat
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Balance, Antibalance, and Structural Remarks on Total Signed Graphs

This module formalizes the structural remarks in Sections 3.1–3.2, component classification for
maximum degree at most `2`, and Theorem 3.8(i)–(ii) of *"Total graph of a signed graph"* by
Francesco Belardo, Zoran Stanić, and
Thomas Zaslavsky (`arXiv:1908.02001`) in Lean with standard axioms:

1. **Switching invariance of triangle counts and structural remarks**:
   - `IsSwitchingEquiv.posTriangleCount_eq` and `IsSwitchingEquiv.negTriangleCount_eq`.
   - Non-balance of $\mathcal{T}_S(+K_2)$ (`not_isBalanced_specTotalSign_allPositive_fin2`) and
     switching-inequivalence of $\mathcal{T}_C(+P_3)$ with both $\mathcal{T}_S(+P_3)$ and
     $-\mathcal{T}_S(+P_3)$.
   - Component classification `degree_le_two_iff_connectedComponent_iso` for maximum degree at
     most `2`.
2. **Balance and antibalance of total signed graphs (Theorem 3.8(i)–(ii))**:
   - `isBalanced_combTotalSign_iff` and `isBalanced_specTotalSign_iff`: $\mathcal{T}_*(\Sigma)$ is
     balanced iff $G = \perp$.
   - `lineGraph_eq_bot_iff_forall_degree_le_one`, `isAntibalanced_specTotalSign_iff`
     ($\mathcal{T}_S(\Sigma)$ is antibalanced iff $\mathcal{L}(G) = \perp$), and
     `isAntibalanced_combTotalSign_iff` ($\mathcal{T}_C(\Sigma)$ is antibalanced iff $\Sigma$ is
     antibalanced).

## Main declarations

* `IsSwitchingEquiv.posTriangleCount_eq`, `IsSwitchingEquiv.negTriangleCount_eq`,
  `not_isBalanced_specTotalSign_allPositive_fin2`,
  `not_isSwitchingEquiv_specTotalSign_allPositive_fin2`,
  `not_isSwitchingEquiv_combTotalSign_specTotalSign_pathGraph3`,
  `not_isSwitchingEquiv_combTotalSign_neg_specTotalSign_pathGraph3`,
  `degree_le_two_iff_connectedComponent_iso`.
* `isBalanced_combTotalSignOf_iff`, `isBalanced_combTotalSign_iff`,
  `isBalanced_specTotalSignOf_iff`, `isBalanced_specTotalSign_iff`.
* `lineGraph_eq_bot_iff_forall_degree_le_one`, `isAntibalanced_specTotalSignOf_iff`,
  `isAntibalanced_specTotalSign_iff`, `isAntibalanced_combTotalSignOf_iff`,
  `isAntibalanced_combTotalSign_iff`.

## Source correspondence

* **Section 3.1 (`main.tex` lines 449–452, )**:
  `not_isBalanced_specTotalSign_allPositive_fin2`,
  `not_isSwitchingEquiv_specTotalSign_allPositive_fin2`.
* **Section 3.2 (`main.tex` lines 501–503)**:
  `IsSwitchingEquiv.posTriangleCount_eq`, `IsSwitchingEquiv.negTriangleCount_eq`,
  `not_isSwitchingEquiv_combTotalSign_specTotalSign_pathGraph3`,
  `not_isSwitchingEquiv_combTotalSign_neg_specTotalSign_pathGraph3`.
* **Section 3.2 Theorem 3.8(i)–(ii) (`main.tex` lines 508–513, ,
  , )**:
  `isBalanced_combTotalSign_iff`, `isBalanced_specTotalSign_iff`,
  `isAntibalanced_specTotalSign_iff`, `isAntibalanced_combTotalSign_iff`, and
  `degree_le_two_iff_connectedComponent_iso`.

## Formalization Notes

None in the remarks or Theorem 3.8(i)–(ii).
-/

public section

open Finset Function SimpleGraph

namespace Papers.arxiv_1908_02001

section HelpersAndRemarks

variable {V : Type*}

private lemma units_sq_eq_one (x : ℤˣ) : x * x = 1 := by
  rcases Int.units_eq_one_or x with rfl | rfl <;> rfl

private lemma isCycle_of_three {H : SimpleGraph V} {x y z : V}
    (hxy : H.Adj x y) (hyz : H.Adj y z) (hzx : H.Adj z x) :
    let c : H.Walk x x := .cons hxy (.cons hyz (.cons hzx .nil))
    c.IsCycle := by
  intro c
  rw [Walk.isCycle_def]
  refine ⟨?_, by simp [c], ?_⟩
  · rw [Walk.isTrail_def]
    simp only [c, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
      List.mem_nil_iff, or_false, List.nodup_nil, and_true, Sym2.eq_iff]
    refine ⟨?_, ?_, not_false⟩
    · intro h
      rcases h with (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨_, rfl⟩)
      · exact hxy.ne rfl
      · exact hzx.ne rfl
      · exact hzx.ne rfl
      · exact hyz.ne rfl
    · intro h
      rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hyz.ne rfl
      · exact hxy.ne rfl
  · simp [c, hyz.ne, hxy.ne.symm, hzx.ne]

private lemma local_posTriangleCount_eq [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) :
    posTriangleCount σ = ((G.cliqueFinset 3).filter fun t ↦
      if ht : G.IsNClique 3 t then triangleSign σ ht = 1 else False).card := rfl

private lemma local_negTriangleCount_eq [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) :
    negTriangleCount σ = ((G.cliqueFinset 3).filter fun t ↦
      if ht : G.IsNClique 3 t then triangleSign σ ht = -1 else False).card := rfl

private lemma triangleSign_switchSet {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) (U : Finset V)
    {t : Finset V} (ht : G.IsNClique 3 t) :
    triangleSign (SimpleGraph.switchSet σ U) ht = triangleSign σ ht := by
  obtain ⟨a, b, c, hab, hbc, hca, ha, hb, hc⟩ := exists_triple_of_isNClique3 ht
  rw [triangleSign_eq_mul_of_mem _ ht hab hbc hca ha hb hc,
    triangleSign_eq_mul_of_mem σ ht hab hbc hca ha hb hc]
  have hw := SimpleGraph.Walk.sign_switchSet σ U (u := a) (.cons hab (.cons hbc (.cons hca .nil)))
  simpa only [Walk.sign_cons, Walk.sign_nil, mul_one, mul_assoc] using hw

/-- Switching-equivalent signatures on a finite simple graph have the same number of positive
triangles. -/
theorem IsSwitchingEquiv.posTriangleCount_eq [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {σ σ' : G.EdgeLabeling ℤˣ} (h : SimpleGraph.IsSwitchingEquiv σ σ') :
    posTriangleCount σ = posTriangleCount σ' := by
  classical
  obtain ⟨U, rfl⟩ := SimpleGraph.isSwitchingEquiv_iff_exists_switchSet.mp h
  rw [local_posTriangleCount_eq, local_posTriangleCount_eq]
  congr 1
  ext t
  simp only [Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff]
  refine and_congr_right fun ht ↦ ?_
  simp only [triangleSign_switchSet]

/-- Switching-equivalent signatures on a finite simple graph have the same number of negative
triangles. -/
theorem IsSwitchingEquiv.negTriangleCount_eq [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {σ σ' : G.EdgeLabeling ℤˣ} (h : SimpleGraph.IsSwitchingEquiv σ σ') :
    negTriangleCount σ = negTriangleCount σ' := by
  have h1 := posTriangleCount_add_negTriangleCount σ
  have h2 := posTriangleCount_add_negTriangleCount σ'
  rw [IsSwitchingEquiv.posTriangleCount_eq h] at h1
  omega

private lemma posTriangleCount_negSignature [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) :
    posTriangleCount (negSignature σ) = negTriangleCount σ := by
  classical
  rw [local_posTriangleCount_eq, local_negTriangleCount_eq]
  congr 1
  ext t
  simp only [Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff]
  refine and_congr_right fun ht ↦ ?_
  obtain ⟨a, b, c, hab, hbc, hca, ha, hb, hc⟩ := exists_triple_of_isNClique3 ht
  have hneg : triangleSign (negSignature σ) ht = -triangleSign σ ht := by
    rw [triangleSign_eq_mul_of_mem _ ht hab hbc hca ha hb hc,
      triangleSign_eq_mul_of_mem σ ht hab hbc hca ha hb hc]
    simp only [negSignature_get]
    apply Units.ext
    simp only [Units.val_mul, Units.val_neg]
    ring
  simp only [ht, ↓reduceDIte, hneg]
  rcases Int.units_eq_one_or (triangleSign σ ht) with h | h <;> simp [h]

private lemma not_isBalanced_of_typeB {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) (τ : G.totalGraph.EdgeLabeling ℤˣ)
    (h_inl : ∀ {u v : V} (h : G.Adj u v),
      τ.get (Sum.inl u) (Sum.inl v) (SimpleGraph.totalGraph_adj_inl_inl.mpr h) = σ.get u v h)
    (h_inc : ∀ {v : V} {e : G.edgeSet} (h : v ∈ (e : Sym2 V)),
      τ.get (Sum.inl v) (Sum.inr e) (SimpleGraph.totalGraph_adj_inl_inr.mpr h) = η.incUnit h)
    {u v : V} (huv : G.Adj u v) :
    let e : G.edgeSet := ⟨s(u, v), huv⟩
    let c : G.totalGraph.Walk (Sum.inl u) (Sum.inl u) :=
      .cons (SimpleGraph.totalGraph_adj_inl_inl.mpr huv)
        (.cons (SimpleGraph.totalGraph_adj_inl_inr.mpr (Sym2.mem_mk_right u v) :
            G.totalGraph.Adj (Sum.inl v) (Sum.inr e))
          (.cons (SimpleGraph.totalGraph_adj_inr_inl.mpr (Sym2.mem_mk_left u v) :
              G.totalGraph.Adj (Sum.inr e) (Sum.inl u)) .nil))
    c.IsCycle ∧ c.sign τ = -1 := by
  intro e c
  have hc := isCycle_of_three (H := G.totalGraph)
    (SimpleGraph.totalGraph_adj_inl_inl.mpr huv)
    (SimpleGraph.totalGraph_adj_inl_inr.mpr (Sym2.mem_mk_right u v) :
      G.totalGraph.Adj (Sum.inl v) (Sum.inr e))
    (SimpleGraph.totalGraph_adj_inr_inl.mpr (Sym2.mem_mk_left u v) :
      G.totalGraph.Adj (Sum.inr e) (Sum.inl u))
  refine ⟨hc, ?_⟩
  change τ.get (Sum.inl u) (Sum.inl v) _ *
      (τ.get (Sum.inl v) (Sum.inr e) _ * (τ.get (Sum.inr e) (Sum.inl u) _ * 1)) = -1
  rw [h_inl huv, h_inc (e := e) (Sym2.mem_mk_right u v),
    EdgeLabeling.get_comm (Sum.inl u) (Sum.inr e),
    h_inc (e := e) (Sym2.mem_mk_left u v), mul_one,
    mul_comm (η.incUnit (e := e) (Sym2.mem_mk_right u v)), η.incUnit_mul_incUnit huv]
  rw [mul_neg, units_sq_eq_one]

/-- The spectral total signed graph of `+K_2` is not balanced. -/
theorem not_isBalanced_specTotalSign_allPositive_fin2 :
    ¬ SimpleGraph.IsBalanced
      (specTotalSign (SimpleGraph.allPositiveSignature (⊤ : SimpleGraph (Fin 2)))) := by
  intro hbal
  have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  obtain ⟨hc, hsign⟩ := not_isBalanced_of_typeB
    (defaultOrientation (SimpleGraph.allPositiveSignature (⊤ : SimpleGraph (Fin 2))))
    (specTotalSign (SimpleGraph.allPositiveSignature (⊤ : SimpleGraph (Fin 2))))
    (fun h ↦ specTotalSignOf_get_inl_inl _ h) (fun h ↦ specTotalSignOf_get_inl_inr _ h) hadj
  have h1 := hbal _ hc
  rw [hsign] at h1
  exact absurd h1 (by decide)

/-- The spectral total signed graph of `+K_2` is not switching equivalent to the all-positive
signature on `(⊤ : SimpleGraph (Fin 2)).totalGraph`. -/
theorem not_isSwitchingEquiv_specTotalSign_allPositive_fin2 :
    ¬ SimpleGraph.IsSwitchingEquiv
      (specTotalSign (SimpleGraph.allPositiveSignature (⊤ : SimpleGraph (Fin 2))))
      (SimpleGraph.allPositiveSignature (⊤ : SimpleGraph (Fin 2)).totalGraph) :=
  fun h ↦ not_isBalanced_specTotalSign_allPositive_fin2
    ((IsSwitchingEquiv.isBalanced_iff h).mpr (SimpleGraph.isBalanced_allPositive _))

private lemma pathGraph3_counts :
    triangleCount (pathGraph 3) = 0 ∧ (pathGraph 3).edgeFinset.card = 2 ∧
      ∑ v : Fin 3, ((pathGraph 3).degree v + 1).choose 3 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [triangleCount_def]; decide
  · decide
  · decide

/-- On `pathGraph 3` with the all-positive signature, the combinatorial total signed graph is not
switching equivalent to the spectral total signed graph. -/
theorem not_isSwitchingEquiv_combTotalSign_specTotalSign_pathGraph3 :
    ¬ SimpleGraph.IsSwitchingEquiv
      (combTotalSign (SimpleGraph.allPositiveSignature (pathGraph 3)))
      (specTotalSign (SimpleGraph.allPositiveSignature (pathGraph 3))) := by
  classical
  let _ : DecidableRel (pathGraph 3).totalGraph.Adj := Classical.decRel _
  intro hsw
  obtain ⟨ht, _, hs⟩ := pathGraph3_counts
  have hpos_comb : posTriangleCount
      (combTotalSign (SimpleGraph.allPositiveSignature (pathGraph 3))) = 0 := by
    rw [posTriangleCount_combTotalSign]
    have hsum := posTriangleCount_add_negTriangleCount
      (SimpleGraph.allPositiveSignature (pathGraph 3))
    omega
  have hpos_spec : posTriangleCount
      (specTotalSign (SimpleGraph.allPositiveSignature (pathGraph 3))) = 1 := by
    rw [posTriangleCount_specTotalSign, ht, hs]
  have heq := IsSwitchingEquiv.posTriangleCount_eq hsw
  omega

/-- On `pathGraph 3` with the all-positive signature, the combinatorial total signed graph is not
switching equivalent to the negation of the spectral total signed graph. -/
theorem not_isSwitchingEquiv_combTotalSign_neg_specTotalSign_pathGraph3 :
    ¬ SimpleGraph.IsSwitchingEquiv
      (combTotalSign (SimpleGraph.allPositiveSignature (pathGraph 3)))
      (negSignature (specTotalSign (SimpleGraph.allPositiveSignature (pathGraph 3)))) := by
  classical
  let _ : DecidableRel (pathGraph 3).totalGraph.Adj := Classical.decRel _
  intro hsw
  obtain ⟨ht, hm, _⟩ := pathGraph3_counts
  have hpos_comb : posTriangleCount
      (combTotalSign (SimpleGraph.allPositiveSignature (pathGraph 3))) = 0 := by
    rw [posTriangleCount_combTotalSign]
    have hsum := posTriangleCount_add_negTriangleCount
      (SimpleGraph.allPositiveSignature (pathGraph 3))
    omega
  have hpos_neg : posTriangleCount
      (negSignature (specTotalSign (SimpleGraph.allPositiveSignature (pathGraph 3)))) = 2 := by
    rw [posTriangleCount_negSignature, negTriangleCount_specTotalSign, ht, hm]
  have heq := IsSwitchingEquiv.posTriangleCount_eq hsw
  omega

private lemma degree_pathGraph_le_two (n : ℕ) (i : Fin n) : (pathGraph n).degree i ≤ 2 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Fintype.card_bool]
  refine Fintype.card_le_of_injective (fun j ↦ decide (i.val < j.1.val)) ?_
  intro j₁ j₂ heq
  have h₁ := SimpleGraph.pathGraph_adj.mp j₁.2
  have h₂ := SimpleGraph.pathGraph_adj.mp j₂.2
  by_cases hlt₁ : i.val < j₁.1.val <;> by_cases hlt₂ : i.val < j₂.1.val
  · exact Subtype.ext (Fin.ext (by omega))
  · simp [hlt₁, hlt₂] at heq
  · simp [hlt₁, hlt₂] at heq
  · exact Subtype.ext (Fin.ext (by omega))

/-- A finite graph has maximum degree at most `2` if and only if every connected component induces
a graph isomorphic to a path graph or a cycle graph of order at least `3`. -/
theorem degree_le_two_iff_connectedComponent_iso [Finite V] {G : SimpleGraph V}
    [instLF : G.LocallyFinite] :
    (∀ v : V, G.degree v ≤ 2) ↔
      ∀ C : G.ConnectedComponent,
        Nonempty (C.toSimpleGraph ≃g pathGraph (Nat.card C)) ∨
          (3 ≤ Nat.card C ∧ Nonempty (C.toSimpleGraph ≃g cycleGraph (Nat.card C))) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have _ : DecidableRel G.Adj := Classical.decRel G.Adj
  constructor
  · intro hdeg C
    refine C.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two fun v ↦ ?_
    calc
      @SimpleGraph.degree V G v (Subtype.fintype (· ∈ G.neighborSet v))
        = @SimpleGraph.degree V G v (instLF v) := by
          rw [← @SimpleGraph.card_neighborSet_eq_degree V G v (Subtype.fintype _),
            ← @SimpleGraph.card_neighborSet_eq_degree V G v (instLF v)]
          exact @Fintype.card_congr _ _ (Subtype.fintype _) (instLF v) (Equiv.refl _)
      _ ≤ 2 := hdeg v
  · intro hcomp v
    let C := G.connectedComponentMk v
    have hdeg_eq : G.degree v = C.toSimpleGraph.degree ⟨v, rfl⟩ := by
      rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
      refine Fintype.card_congr
        { toFun := fun w ↦ ⟨⟨w.1, C.mem_supp_of_adj_mem_supp rfl w.2⟩, w.2⟩
          invFun := fun w ↦ ⟨w.1.1, w.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hdeg_eq]
    rcases hcomp C with ⟨⟨iso⟩⟩ | ⟨hm3, ⟨iso⟩⟩
    · rw [← iso.degree_eq ⟨v, rfl⟩]
      exact degree_pathGraph_le_two (Nat.card C) (iso ⟨v, rfl⟩)
    · obtain ⟨k, hk⟩ : ∃ k, Nat.card C = k + 3 := ⟨Nat.card C - 3, by omega⟩
      have hdeg2 : (cycleGraph (Nat.card C)).degree (iso ⟨v, rfl⟩) = 2 := by
        have heq_f : ∀ n (hn : Nat.card C = n) (x : Fin (Nat.card C)),
            (cycleGraph (Nat.card C)).degree x = (cycleGraph n).degree (hn ▸ x) := by
          rintro n rfl x; rfl
        rw [heq_f (k + 3) hk _]
        exact SimpleGraph.cycleGraph_degree_three_le
      rw [← iso.degree_eq ⟨v, rfl⟩, hdeg2]

/-- Connected-component form of Theorem 2.4(i): for a finite signed graph `(G, σ)`,
`combLineSign σ` is balanced if and only if every connected component of `G` is isomorphic to a
path graph or a cycle graph of order at least `3`, and `σ` is balanced (so every cycle in `(G, σ)`
is positive). -/
theorem isBalanced_combLineSign_iff_connectedComponent [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] (σ : G.EdgeLabeling ℤˣ) :
    SimpleGraph.IsBalanced (combLineSign σ) ↔
      (∀ C : G.ConnectedComponent,
        Nonempty (C.toSimpleGraph ≃g pathGraph (Nat.card C)) ∨
          (3 ≤ Nat.card C ∧ Nonempty (C.toSimpleGraph ≃g cycleGraph (Nat.card C)))) ∧
      SimpleGraph.IsBalanced σ := by
  rw [isBalanced_combLineSign_iff, degree_le_two_iff_connectedComponent_iso]

end HelpersAndRemarks

section Theorem35BalanceAndAntibalance

variable {V : Type*}

/-- The combinatorial total signed graph of `(G, σ)` with orientation `η` is balanced if and only
if `G` is edgeless (`G = ⊥`). -/
theorem isBalanced_combTotalSignOf_iff {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) : SimpleGraph.IsBalanced (combTotalSignOf η) ↔ G = ⊥ := by
  refine ⟨fun hbal ↦ ?_, fun hbot ↦ ?_⟩
  · ext u v
    simp only [SimpleGraph.bot_adj, iff_false]
    intro huv
    obtain ⟨hc, hsign⟩ := not_isBalanced_of_typeB η (combTotalSignOf η)
      (fun h ↦ combTotalSignOf_get_inl_inl η h) (fun h ↦ combTotalSignOf_get_inl_inr η h) huv
    have h1 := hbal _ hc
    rw [hsign] at h1
    exact absurd h1 (by decide)
  · subst hbot
    intro x c hc
    cases c with
    | nil => exact (hc.ne_nil rfl).elim
    | cons h _ => simp at h

/-- The canonical combinatorial total signed graph of `(G, σ)` is balanced if and only if
`G = ⊥`. -/
theorem isBalanced_combTotalSign_iff {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) :
    SimpleGraph.IsBalanced (combTotalSign σ) ↔ G = ⊥ :=
  isBalanced_combTotalSignOf_iff (defaultOrientation σ)

/-- The spectral total signed graph of `(G, σ)` with orientation `η` is balanced if and only if
`G` is edgeless (`G = ⊥`). -/
theorem isBalanced_specTotalSignOf_iff {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) : SimpleGraph.IsBalanced (specTotalSignOf η) ↔ G = ⊥ := by
  refine ⟨fun hbal ↦ ?_, fun hbot ↦ ?_⟩
  · ext u v
    simp only [SimpleGraph.bot_adj, iff_false]
    intro huv
    obtain ⟨hc, hsign⟩ := not_isBalanced_of_typeB η (specTotalSignOf η)
      (fun h ↦ specTotalSignOf_get_inl_inl η h) (fun h ↦ specTotalSignOf_get_inl_inr η h) huv
    have h1 := hbal _ hc
    rw [hsign] at h1
    exact absurd h1 (by decide)
  · subst hbot
    intro x c hc
    cases c with
    | nil => exact (hc.ne_nil rfl).elim
    | cons h _ => simp at h

/-- The canonical spectral total signed graph of `(G, σ)` is balanced if and only if `G = ⊥`. -/
theorem isBalanced_specTotalSign_iff {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) :
    SimpleGraph.IsBalanced (specTotalSign σ) ↔ G = ⊥ :=
  isBalanced_specTotalSignOf_iff (defaultOrientation σ)

/-- The line graph `G.lineGraph` is edgeless if and only if every vertex of `G` has degree at most
`1`. -/
theorem lineGraph_eq_bot_iff_forall_degree_le_one {G : SimpleGraph V} [G.LocallyFinite] :
    G.lineGraph = ⊥ ↔ ∀ v : V, G.degree v ≤ 1 := by
  constructor
  · intro hbot v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_le_one]
    intro a ha b hb
    by_contra hne
    have hadj_a : G.Adj v a := (G.mem_neighborFinset v a).mp ha
    have hadj_b : G.Adj v b := (G.mem_neighborFinset v b).mp hb
    have he_ne : (⟨s(v, a), hadj_a⟩ : G.edgeSet) ≠ ⟨s(v, b), hadj_b⟩ := by
      intro heq
      have hs : s(v, a) = s(v, b) := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hs with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hne h2
      · exact hadj_b.ne h1
    have hadj_line : G.lineGraph.Adj ⟨s(v, a), hadj_a⟩ ⟨s(v, b), hadj_b⟩ :=
      SimpleGraph.lineGraph_adj_iff_exists.mpr
        ⟨he_ne, v, Sym2.mem_mk_left v a, Sym2.mem_mk_left v b⟩
    rw [hbot] at hadj_line
    exact hadj_line
  · intro hdeg
    classical
    ext e₁ e₂
    simp only [SimpleGraph.bot_adj, iff_false]
    intro hadj
    obtain ⟨hne, v, hv₁, hv₂⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj
    let other : ∀ (e : G.edgeSet), v ∈ (e : Sym2 V) → V := fun e _ ↦
      if v = e.1.out.1 then e.1.out.2 else e.1.out.1
    have hother : ∀ (e : G.edgeSet) (hv : v ∈ (e : Sym2 V)),
        G.Adj v (other e hv) ∧ (e : Sym2 V) = s(v, other e hv) := by
      intro e hv
      have hout : s(e.1.out.1, e.1.out.2) = (e : Sym2 V) := Sym2.mk_fst_out_snd_out e.1
      have hadj_out : G.Adj e.1.out.1 e.1.out.2 := by have hm := e.2; rwa [← hout] at hm
      have hv' : v = e.1.out.1 ∨ v = e.1.out.2 := by rwa [← hout, Sym2.mem_iff] at hv
      dsimp only [other]
      rcases hv' with rfl | rfl
      · simp only [↓reduceIte]; exact ⟨hadj_out, hout.symm⟩
      · simp only [hadj_out.ne.symm, ↓reduceIte]
        exact ⟨hadj_out.symm, hout.symm.trans Sym2.eq_swap⟩
    obtain ⟨hadj₁, hs₁⟩ := hother e₁ hv₁
    obtain ⟨hadj₂, hs₂⟩ := hother e₂ hv₂
    have hcard := hdeg v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_le_one] at hcard
    have heq_w : other e₁ hv₁ = other e₂ hv₂ :=
      hcard _ ((G.mem_neighborFinset v _).mpr hadj₁) _ ((G.mem_neighborFinset v _).mpr hadj₂)
    exact hne (Subtype.ext (hs₁.trans (heq_w ▸ hs₂.symm)))

private lemma unique_adj_of_lineGraph_eq_bot {G : SimpleGraph V} (hbot : G.lineGraph = ⊥)
    {u v₁ v₂ : V} (h₁ : G.Adj u v₁) (h₂ : G.Adj u v₂) : v₁ = v₂ := by
  by_contra hne
  have he_ne : (⟨s(u, v₁), h₁⟩ : G.edgeSet) ≠ ⟨s(u, v₂), h₂⟩ := by
    intro heq
    have hs : s(u, v₁) = s(u, v₂) := congrArg Subtype.val heq
    rcases Sym2.eq_iff.mp hs with ⟨_, h⟩ | ⟨h, _⟩
    · exact hne h
    · exact h₂.ne h
  have hadj : G.lineGraph.Adj ⟨s(u, v₁), h₁⟩ ⟨s(u, v₂), h₂⟩ :=
    SimpleGraph.lineGraph_adj_iff_exists.mpr
      ⟨he_ne, u, Sym2.mem_mk_left u v₁, Sym2.mem_mk_left u v₂⟩
  rw [hbot] at hadj
  exact hadj

private lemma mem_edgeSet_eq_of_lineGraph_eq_bot {G : SimpleGraph V} (hbot : G.lineGraph = ⊥)
    {u v : V} (huv : G.Adj u v) {e : G.edgeSet} (hu : u ∈ (e : Sym2 V)) :
    e = ⟨s(u, v), huv⟩ := by
  by_contra hne
  have hadj : G.lineGraph.Adj e ⟨s(u, v), huv⟩ :=
    SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hne, u, hu, Sym2.mem_mk_left u v⟩
  rw [hbot] at hadj
  exact hadj

private lemma mem_two_of_mem_three {α : Type*} {a b c p q r z : α}
    (hp : p = a ∨ p = b ∨ p = c) (hq : q = a ∨ q = b ∨ q = c)
    (hr : r = a ∨ r = b ∨ r = c) (hz : z = a ∨ z = b ∨ z = c)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hqz : q ≠ z) :
    z = p ∨ z = r := by
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
    rcases hr with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;>
    first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl hpq |
      exact absurd rfl hpr | exact absurd rfl hqr | exact absurd rfl hqz

/-- The spectral total signed graph of `(G, σ)` with orientation `η` is antibalanced if and only
if `G.lineGraph = ⊥` (equivalently, `G` has no adjacent edges). -/
theorem isAntibalanced_specTotalSignOf_iff {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) : IsAntibalanced (specTotalSignOf η) ↔ G.lineGraph = ⊥ := by
  rw [isAntibalanced_iff_cycle_sign]
  constructor
  · intro hanti
    ext e₁ e₂
    simp only [SimpleGraph.bot_adj, iff_false]
    intro hadj
    let v := lineGraphCommonVert hadj
    have hv₁ := lineGraphCommonVert_mem_left hadj
    have hv₂ := lineGraphCommonVert_mem_right hadj
    have hc := isCycle_of_three (H := G.totalGraph)
      (SimpleGraph.totalGraph_adj_inl_inr.mpr hv₁)
      (SimpleGraph.totalGraph_adj_inr_inr_iff_lineGraph.mpr hadj)
      (SimpleGraph.totalGraph_adj_inr_inl.mpr hv₂)
    have hsign := hanti _ hc
    have hpos : (Walk.cons (SimpleGraph.totalGraph_adj_inl_inr.mpr hv₁)
        (Walk.cons (SimpleGraph.totalGraph_adj_inr_inr_iff_lineGraph.mpr hadj)
          (Walk.cons (SimpleGraph.totalGraph_adj_inr_inl.mpr hv₂) Walk.nil))).sign
        (specTotalSignOf η) = 1 := by
      change (specTotalSignOf η).get (Sum.inl v) (Sum.inr e₁) hv₁ *
          ((specTotalSignOf η).get (Sum.inr e₁) (Sum.inr e₂)
              (SimpleGraph.totalGraph_adj_inr_inr_iff_lineGraph.mpr hadj) *
            ((specTotalSignOf η).get (Sum.inr e₂) (Sum.inl v) hv₂ * 1)) = 1
      rw [specTotalSignOf_get_inl_inr η hv₁, specTotalSignOf_get_inr_inr η,
        specTotalSignOf_get_inr_inl η hv₂, specLineSignOf_get_of_mem η hadj hv₁ hv₂, mul_one]
      apply Units.ext
      simp only [Units.val_mul, Orientation.coe_incUnit, Units.val_one]
      have h1 := η.val_mul_self_of_mem hv₁
      have h2 := η.val_mul_self_of_mem hv₂
      calc η.val v e₁ * (η.val v e₁ * η.val v e₂ * η.val v e₂)
          = (η.val v e₁ * η.val v e₁) * (η.val v e₂ * η.val v e₂) := by ring
        _ = 1 := by rw [h1, h2, mul_one]
    rw [hpos, Walk.length_cons, Walk.length_cons, Walk.length_cons, Walk.length_nil] at hsign
    exact absurd hsign (by decide)
  · intro hbot x c hc
    have hadj_closed : ∀ {p q r z : V ⊕ G.edgeSet}, q ≠ r →
        G.totalGraph.Adj p q → G.totalGraph.Adj p r → G.totalGraph.Adj q z →
        z = p ∨ z = r := by
      intro p q r z hqr hpq hpr hqz
      have h_in_tri : ∀ {u v : V} (huv : G.Adj u v) {a : V ⊕ G.edgeSet},
          (a = Sum.inl u ∨ a = Sum.inl v ∨ a = Sum.inr ⟨s(u, v), huv⟩) →
          ∀ {w : V ⊕ G.edgeSet}, G.totalGraph.Adj a w →
          w = Sum.inl u ∨ w = Sum.inl v ∨ w = Sum.inr ⟨s(u, v), huv⟩ := by
        intro u v huv a ha w haw
        rcases ha with rfl | rfl | rfl
        · rcases w with y | ew
          · exact Or.inr (Or.inl (congrArg Sum.inl (unique_adj_of_lineGraph_eq_bot hbot haw huv)))
          · exact Or.inr (Or.inr
              (congrArg Sum.inr (mem_edgeSet_eq_of_lineGraph_eq_bot hbot huv haw)))
        · rcases w with y | ew
          · exact Or.inl (congrArg Sum.inl
              (unique_adj_of_lineGraph_eq_bot hbot haw huv.symm))
          · exact Or.inr (Or.inr (congrArg Sum.inr
              ((mem_edgeSet_eq_of_lineGraph_eq_bot hbot huv.symm haw).trans
                (Subtype.ext Sym2.eq_swap))))
        · rcases w with y | ew
          · have hy : y ∈ s(u, v) := haw
            rw [Sym2.mem_iff] at hy
            rcases hy with rfl | rfl <;> simp
          · rw [SimpleGraph.totalGraph_adj_inr_inr_iff_lineGraph, hbot] at haw
            exact haw.elim
      have htri_mem : ∃ (u v : V) (huv : G.Adj u v),
          (p = Sum.inl u ∨ p = Sum.inl v ∨ p = Sum.inr ⟨s(u, v), huv⟩) ∧
          (q = Sum.inl u ∨ q = Sum.inl v ∨ q = Sum.inr ⟨s(u, v), huv⟩) ∧
          (r = Sum.inl u ∨ r = Sum.inl v ∨ r = Sum.inr ⟨s(u, v), huv⟩) := by
        rcases p with u | e
        · rcases q with u₁ | e₁ <;> rcases r with u₂ | e₂
          · exact absurd (unique_adj_of_lineGraph_eq_bot hbot hpq hpr) (fun h ↦ hqr (congrArg _ h))
          · have he2 := mem_edgeSet_eq_of_lineGraph_eq_bot hbot hpq hpr
            exact ⟨u, u₁, hpq, Or.inl rfl, Or.inr (Or.inl rfl),
              Or.inr (Or.inr (congrArg Sum.inr he2))⟩
          · have he1 := mem_edgeSet_eq_of_lineGraph_eq_bot hbot hpr hpq
            exact ⟨u, u₂, hpr, Or.inl rfl, Or.inr (Or.inr (congrArg Sum.inr he1)),
              Or.inr (Or.inl rfl)⟩
          · exfalso; apply hqr; congr 1
            by_contra hne
            have hl : G.lineGraph.Adj e₁ e₂ :=
              SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hne, u, hpq, hpr⟩
            rw [hbot] at hl; exact hl
        · rcases q with u₁ | e₁ <;> rcases r with u₂ | e₂
          · have h12 : u₁ ≠ u₂ := fun h ↦ hqr (congrArg Sum.inl h)
            have he_eq : (e : Sym2 V) = s(u₁, u₂) := by
              have h1 : u₁ ∈ (e : Sym2 V) := hpq
              have h2 : u₂ ∈ (e : Sym2 V) := hpr
              rcases e with ⟨s, hs⟩
              induction s using Sym2.ind with | _ a b =>
              simp only [Sym2.mem_iff] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
              · exact (h12 rfl).elim
              · rfl
              · exact Sym2.eq_swap
              · exact (h12 rfl).elim
            have hadj : G.Adj u₁ u₂ := by have hm := e.2; rwa [he_eq] at hm
            exact ⟨u₁, u₂, hadj, Or.inr (Or.inr (congrArg Sum.inr (Subtype.ext he_eq))),
              Or.inl rfl, Or.inr (Or.inl rfl)⟩
          · rw [SimpleGraph.totalGraph_adj_inr_inr_iff_lineGraph, hbot] at hpr; exact hpr.elim
          · rw [SimpleGraph.totalGraph_adj_inr_inr_iff_lineGraph, hbot] at hpq; exact hpq.elim
          · rw [SimpleGraph.totalGraph_adj_inr_inr_iff_lineGraph, hbot] at hpq; exact hpq.elim
      obtain ⟨u, v, huv, hp_m, hq_m, hr_m⟩ := htri_mem
      have hz_m := h_in_tri huv hq_m hqz
      exact mem_two_of_mem_three hp_m hq_m hr_m hz_m hpq.ne hpr.ne hqr hqz.ne
    have h3 : c.length = 3 := by
      by_contra hlen_ne
      have h4 : 4 ≤ c.length := by have := hc.three_le_length; omega
      have hadj01 : G.totalGraph.Adj (c.getVert 0) (c.getVert 1) := c.adj_getVert_succ (by omega)
      have hadj12 : G.totalGraph.Adj (c.getVert 1) (c.getVert 2) := c.adj_getVert_succ (by omega)
      have hadj0last : G.totalGraph.Adj (c.getVert 0) (c.getVert (c.length - 1)) := by
        rw [Walk.getVert_zero]; exact (c.adj_penultimate hc.not_nil).symm
      have hne_02 : c.getVert 0 ≠ c.getVert 2 := fun h ↦ by
        have h02 := hc.getVert_injOn' (show 0 ≤ c.length - 1 by omega)
          (show 2 ≤ c.length - 1 by omega) h
        omega
      have hne_1last : c.getVert 1 ≠ c.getVert (c.length - 1) := fun h ↦ by
        have h1l := hc.getVert_injOn' (show 1 ≤ c.length - 1 by omega)
          (show c.length - 1 ≤ c.length - 1 by omega) h
        omega
      have hne_2last : c.getVert 2 ≠ c.getVert (c.length - 1) := fun h ↦ by
        have h2l := hc.getVert_injOn' (show 2 ≤ c.length - 1 by omega)
          (show c.length - 1 ≤ c.length - 1 by omega) h
        omega
      rcases hadj_closed hne_1last hadj01 hadj0last hadj12 with h20 | h2last
      · exact hne_02 h20.symm
      · exact hne_2last h2last
    have htri_sign : ∀ (a b d : V ⊕ G.edgeSet) (hab : G.totalGraph.Adj a b)
        (hbd : G.totalGraph.Adj b d) (hda : G.totalGraph.Adj d a),
        (specTotalSignOf η).get a b hab * (specTotalSignOf η).get b d hbd *
          (specTotalSignOf η).get d a hda = -1 := by
      intro a b d hab hbd hda
      have h_uv_e : ∀ (u v : V) (huv : G.Adj u v),
          (specTotalSignOf η).get (Sum.inl u) (Sum.inl v) huv *
            (specTotalSignOf η).get (Sum.inl v) (Sum.inr ⟨s(u, v), huv⟩)
              (Sym2.mem_mk_right u v) *
            (specTotalSignOf η).get (Sum.inr ⟨s(u, v), huv⟩) (Sum.inl u)
              (Sym2.mem_mk_left u v) = -1 := by
        intro u v huv
        rw [specTotalSignOf_get_inl_inl, specTotalSignOf_get_inl_inr, specTotalSignOf_get_inr_inl,
          mul_assoc, mul_comm (η.incUnit (Sym2.mem_mk_right u v)), η.incUnit_mul_incUnit huv]
        apply Units.ext
        simp only [Units.val_mul, Units.val_neg, Units.val_one]
        have hsq := units_sq_eq_one (σ.get u v huv)
        have hsqz : (σ.get u v huv : ℤ) * (σ.get u v huv : ℤ) = 1 := by
          simp [← Units.val_mul, hsq]
        rw [mul_neg, hsqz]
      rcases a with u | e <;> rcases b with v | e₁ <;> rcases d with w | e₂
      · exfalso
        exact hbd.ne (congrArg Sum.inl (unique_adj_of_lineGraph_eq_bot hbot hab hda.symm))
      · have he2 : e₂ = ⟨s(u, v), hab⟩ := mem_edgeSet_eq_of_lineGraph_eq_bot hbot hab hda
        subst he2; exact h_uv_e u v hab
      · have he1 : e₁ = ⟨s(u, w), hda.symm⟩ :=
          mem_edgeSet_eq_of_lineGraph_eq_bot hbot hda.symm hab
        subst he1
        have h1 := h_uv_e w u hda
        have hstep : ∀ (e' : G.edgeSet), e' = ⟨s(w, u), hda⟩ →
            ∀ (hab' : G.totalGraph.Adj (Sum.inl u) (Sum.inr e'))
              (hbd' : G.totalGraph.Adj (Sum.inr e') (Sum.inl w)),
              (specTotalSignOf η).get (Sum.inl u) (Sum.inr e') hab' *
                (specTotalSignOf η).get (Sum.inr e') (Sum.inl w) hbd' *
                (specTotalSignOf η).get (Sum.inl w) (Sum.inl u) hda = -1 := by
          rintro e' rfl hab' hbd'
          apply Units.ext
          calc (((specTotalSignOf η).get (Sum.inl u) (Sum.inr ⟨s(w, u), hda⟩) hab' *
              (specTotalSignOf η).get (Sum.inr ⟨s(w, u), hda⟩) (Sum.inl w) hbd' *
              (specTotalSignOf η).get (Sum.inl w) (Sum.inl u) hda : ℤˣ) : ℤ)
              = (((specTotalSignOf η).get (Sum.inl w) (Sum.inl u) hda *
                  (specTotalSignOf η).get (Sum.inl u) (Sum.inr ⟨s(w, u), hda⟩) hab' *
                  (specTotalSignOf η).get (Sum.inr ⟨s(w, u), hda⟩) (Sum.inl w) hbd' : ℤˣ) : ℤ) := by
                simp only [Units.val_mul]; ring
            _ = -1 := congrArg Units.val h1
        exact hstep ⟨s(u, w), hda.symm⟩ (Subtype.ext Sym2.eq_swap) hab hbd
      · rw [SimpleGraph.totalGraph_adj_inr_inr_iff_lineGraph, hbot] at hbd; exact hbd.elim
      · have he : e = ⟨s(v, w), hbd⟩ := mem_edgeSet_eq_of_lineGraph_eq_bot hbot hbd hab
        subst he
        have h1 := h_uv_e v w hbd
        apply Units.ext
        calc (((specTotalSignOf η).get (Sum.inr ⟨s(v, w), hbd⟩) (Sum.inl v) hab *
            (specTotalSignOf η).get (Sum.inl v) (Sum.inl w) hbd *
            (specTotalSignOf η).get (Sum.inl w) (Sum.inr ⟨s(v, w), hbd⟩) hda : ℤˣ) : ℤ)
            = (((specTotalSignOf η).get (Sum.inl v) (Sum.inl w) hbd *
                (specTotalSignOf η).get (Sum.inl w) (Sum.inr ⟨s(v, w), hbd⟩) hda *
                (specTotalSignOf η).get (Sum.inr ⟨s(v, w), hbd⟩) (Sum.inl v) hab : ℤˣ) : ℤ) := by
              simp only [Units.val_mul]; ring
          _ = -1 := congrArg Units.val h1
      · rw [SimpleGraph.totalGraph_adj_inr_inr_iff_lineGraph, hbot] at hda; exact hda.elim
      · rw [SimpleGraph.totalGraph_adj_inr_inr_iff_lineGraph, hbot] at hab; exact hab.elim
      · rw [SimpleGraph.totalGraph_adj_inr_inr_iff_lineGraph, hbot] at hab; exact hab.elim
    cases c with
    | nil => exact (hc.ne_nil rfl).elim
    | cons hxy q =>
      cases q with
      | nil => simp at h3
      | cons hyz q' =>
        cases q' with
        | nil => simp at h3
        | cons hzx q'' =>
          cases q'' with
          | nil =>
            simp only [Walk.length_cons, Walk.length_nil, Walk.sign_cons, Walk.sign_nil, mul_one]
            have hmul := htri_sign _ _ _ hxy hyz hzx
            rw [← mul_assoc, hmul]
            decide
          | cons _ _ => simp at h3

/-- The canonical spectral total signed graph of `(G, σ)` is antibalanced if and only if
`G.lineGraph = ⊥`. -/
theorem isAntibalanced_specTotalSign_iff {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) :
    IsAntibalanced (specTotalSign σ) ↔ G.lineGraph = ⊥ :=
  isAntibalanced_specTotalSignOf_iff (defaultOrientation σ)

/-- The combinatorial total signed graph of `(G, σ)` with orientation `η` on a finite vertex
type is antibalanced if and only if `σ` is antibalanced. -/
theorem isAntibalanced_combTotalSignOf_iff [Finite V] {G : SimpleGraph V}
    {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) :
    IsAntibalanced (combTotalSignOf η) ↔ IsAntibalanced σ := by
  classical
  have _ : DecidableEq V := Classical.decEq V
  have _ : DecidableEq (V ⊕ G.edgeSet) := Classical.decEq _
  constructor
  · intro hanti
    rw [isAntibalanced_iff_cycle_sign]
    intro u c hc
    have hc' : (c.map G.totalGraphInlEmb.toHom).IsCycle :=
      (SimpleGraph.Walk.isCycle_map_iff_of_injective Sum.inl_injective).mpr hc
    have hsign := (isAntibalanced_iff_cycle_sign.mp hanti) _ hc'
    have hwalk : ∀ {a b : V} (p : G.Walk a b),
        (p.map G.totalGraphInlEmb.toHom).sign (combTotalSignOf η) = p.sign σ := by
      intro a b p
      induction p with
      | nil => rfl
      | cons h _ ih =>
        rw [Walk.map_cons, Walk.sign_cons, Walk.sign_cons, ih]
        exact congrArg (· * _) (combTotalSignOf_get_inl_inl η h)
    rw [← hwalk c]
    simpa only [Walk.length_map] using hsign
  · intro hanti
    have hsw1 : SimpleGraph.IsSwitchingEquiv (combTotalSignOf η) (combTotalSign σ) :=
      isSwitchingEquiv_combTotalSignOf η (defaultOrientation σ)
    have hsw2 : SimpleGraph.IsSwitchingEquiv σ (allNegativeSignature G) :=
      isAntibalanced_iff_isSwitchingEquiv_allNegative.mp hanti
    have hsw3 : SimpleGraph.IsSwitchingEquiv (combTotalSign σ)
        (combTotalSign (allNegativeSignature G)) := IsSwitchingEquiv.combTotalSign hsw2
    have hsw4 : SimpleGraph.IsSwitchingEquiv (combTotalSign (allNegativeSignature G))
        (allNegativeSignature G.totalGraph) := isSwitchingEquiv_combTotalSign_allNegative G
    exact (IsSwitchingEquiv.isAntibalanced_iff (hsw1.trans (hsw3.trans hsw4))).mpr
      (isAntibalanced_allNegative G.totalGraph)

/-- The canonical combinatorial total signed graph of `(G, σ)` on a finite vertex type is
antibalanced if and only if `σ` is antibalanced. -/
theorem isAntibalanced_combTotalSign_iff [Finite V] {G : SimpleGraph V}
    (σ : G.EdgeLabeling ℤˣ) : IsAntibalanced (combTotalSign σ) ↔ IsAntibalanced σ :=
  isAntibalanced_combTotalSignOf_iff (defaultOrientation σ)

end Theorem35BalanceAndAntibalance

end Papers.arxiv_1908_02001
