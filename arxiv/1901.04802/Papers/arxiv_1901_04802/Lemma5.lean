module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chula J. Jayawardene, "Star-critical Ramsey
   numbers for cycles versus the complete graph on 5 vertices", arXiv:1901.04802,
   https://arxiv.org/abs/1901.04802v2. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1901_04802.Defs

import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Minimum-Degree Bounds, Clique–Cycle Restrictions, and Cycle–Triangle Ramsey Numbers

This module formalizes the foundational cycle-avoidance lemmas and cycle-versus-triangle Ramsey
evaluations used in the study of $r_*(C_n, K_5)$ in Jayawardene (`arXiv:1901.04802`).

## Main declarations

- `minDegree_ge_sub_edgeRamseyNumber₂`, `lemma1`: minimum-degree lower bound
  $\delta(G) \ge |V| - r(C_m, K_{n-1})$ for $C_m$-free graphs with $\alpha(G) \le n - 1$.
- `clique_single_neighbor_le_one_of_cycleGraph_free`,
  `clique_walk_neighbor_le_one_of_cycleGraph_free`,
  `clique_adj_pair_neighbor_le_one_of_cycleGraph_free`, `clique_pair_cross_edge_unique`,
  `clique_pair_cross_edges_le_one`, `remark1_single`, `remark1_adj_pair`, `remark2_single`,
  `remark2_adj_pair`, `eq_of_reachable_induce_compl_adj`, `component_clique_neighbor_le_one`:
  clique-neighborhood bounds for $(n - 1)$-cliques in $C_n$-free graphs ($n \ge 4$), specializing
  to $K_4$ in $C_5$-free graphs and $K_5$ in $C_6$-free graphs.
- `lemma5a`, `lemma5b`, `lemma5c`: adjacency exclusions around an $(n - 1)$-cycle in a $C_n$-free
  graph.
- `lemma5dCounterexample`, `lemma5d_hypotheses_nonvacuous`, `lemma5d_disproof`,
  `lemma5d_repaired`: 10-vertex counterexample to the literal $m - 2$ bound at $(n, m) = (7, 5)$,
  joint non-vacuity of all standing and local hypotheses, formal disproof under standard Lean
  axioms, and the sharp repaired upper bound $< m - 1$.
- `edgeRamseyNumber₂_cycleGraph_five_top_three`, `edgeRamseyNumber₂_cycleGraph_top_three`: exact
  Ramsey values $r(C_5, K_3) = 9$ and $r(C_n, K_3) = 2n - 1$ for all $n \ge 5$.

## Source correspondence

Compiled source (`New_Star_critical_Ramsey_numbers_cycles_vs_K5_new.tex`, `arXiv:1901.04802v2`):

- : `minDegree_ge_sub_edgeRamseyNumber₂`, `lemma1`.
-  (parts (a)–(c)): `lemma5a`, `lemma5b`, `lemma5c`.
-  (part (d)): `lemma5d_disproof`, `lemma5d_hypotheses_nonvacuous`,
  `lemma5d_repaired`.
- Remark 1 and Remark 2 (inside the proofs of  and ):
  `remark1_single`, `remark1_adj_pair`, `remark2_single`, `remark2_adj_pair`.
- Standard $r(C_5, K_3) = 9$ and $r(C_n, K_3) = 2n - 1$ ($n \ge 5$):
  `edgeRamseyNumber₂_cycleGraph_five_top_three`, `edgeRamseyNumber₂_cycleGraph_top_three`.

## Formalization Notes

- In , part (d) asserts that no vertex of an $(m - 1)$-element independent set outside
  $C_{n-1}$ can have $m - 2$ or more neighbors on $C_{n-1}$ when $m \le (n + 3) / 2$ and
  $\alpha(G) = m - 1$. For $n = 7$ and $m = 5$, `lemma5dCounterexample` on `Fin 10` satisfies all
  standing and local hypotheses while vertex `6` has $3 = m - 2$ neighbors on $C_6$.
  `lemma5d_disproof` refutes the literal statement, and `lemma5d_repaired` proves the sharp
  bound $< m - 1`.
-/

namespace Papers.arxiv_1901_04802

open SimpleGraph
open scoped Finset

public section

private lemma cycleGraph_contradiction {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 4 ≤ n)
    (hfree : (cycleGraph n).Free G) {u : V} (w : G.Walk u u) (hw : w.IsCycle)
    (hlen : w.length = n) : False :=
  hfree ⟨((cycleGraph_isContained_iff (by omega)).mpr ⟨u, w, hw, hlen⟩).some⟩

private lemma cycleGraph_contradiction_of_chord_path {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (hn : 4 ≤ n) (hfree : (cycleGraph n).Free G) {x a b : V} {R : G.Walk b a} (hR : R.IsPath)
    (hxR : x ∉ R.support) (hxb : G.Adj x b) (hxa : G.Adj x a) (hab : a ≠ b)
    (hRlen : R.length = n - 2) : False := by
  have hne : s(x, b) ≠ s(a, x) := fun h ↦ by
    rw [Sym2.eq_iff] at h
    exact h.elim (fun h1 ↦ hxb.ne h1.2.symm) (fun h1 ↦ hab h1.2.symm)
  have hcyc := Walk.IsPath.nil.isCycle_cons_append_cons_reverse hR
    (by simpa using (List.disjoint_singleton.mpr hxR).symm) hxb hxa.symm hne
  exact cycleGraph_contradiction hn hfree
    (Walk.cons hxb (R.append (Walk.cons hxa.symm Walk.nil.reverse))) hcyc
    (by simp [hRlen]; omega)

private lemma not_indepSetFree_three {V : Type*} {G : SimpleGraph V} {x y z : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (nxy : ¬ G.Adj x y) (nxz : ¬ G.Adj x z) (nyz : ¬ G.Adj y z)
    (hind : G.IndepSetFree 3) : False := by
  classical
  let T : Finset V := {x, y, z}
  have hcard : #T = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
  refine hind T ⟨fun a ha b hb hab hadj ↦ ?_, hcard⟩
  simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  all_goals first
    | exact hab rfl | exact nxy hadj | exact nxz hadj | exact nyz hadj
    | exact nxy hadj.symm | exact nxz hadj.symm | exact nyz hadj.symm

private lemma not_cliqueFree_three {V : Type*} {G : SimpleGraph V} {x y z : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (axy : G.Adj x y) (axz : G.Adj x z) (ayz : G.Adj y z)
    (hclq : G.CliqueFree 3) : False := by
  classical
  let T : Finset V := {x, y, z}
  have hcard : #T = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
  refine hclq T ⟨fun a ha b hb hab ↦ ?_, hcard⟩
  simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hab | exact axy | exact axz | exact ayz
    | exact axy.symm | exact axz.symm | exact ayz.symm

private lemma exists_mem_not_or_of_card_filter_le_one {α : Type*}
    {S : Finset α} {P Q : α → Prop} [DecidablePred P] [DecidablePred Q]
    (hP : #(S.filter P) ≤ 1) (hQ : #(S.filter Q) ≤ 1) (hS : 2 < #S) :
    ∃ a ∈ S, ¬ P a ∧ ¬ Q a := by
  classical
  have hsub : S.filter (fun a ↦ P a ∨ Q a) ⊆ S.filter P ∪ S.filter Q := fun a ha ↦ by
    simp only [Finset.mem_filter, Finset.mem_union] at ha ⊢
    exact ha.2.elim (fun h ↦ Or.inl ⟨ha.1, h⟩) (fun h ↦ Or.inr ⟨ha.1, h⟩)
  have hlt : #(S.filter fun a ↦ P a ∨ Q a) < #S :=
    (Finset.card_le_card hsub).trans_lt ((Finset.card_union_le _ _).trans_lt (by omega))
  obtain ⟨a, haS, haF⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨a, haS, by simpa [haS] using haF⟩

/-! ### 1. Minimum-Degree Lower Bound -/

section Lemma1

/-- If a finite nonempty graph `G` avoids `cycleGraph m` (`3 ≤ m`) and has no independent set of
size `n` (`2 ≤ n`), then its minimum degree is at least `Fintype.card V - r(C_m, K_{n-1})`. -/
theorem minDegree_ge_sub_edgeRamseyNumber₂ {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m n : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n)
    (hcyc : (cycleGraph m).Free G) (hind : G.IndepSetFree n) :
    Fintype.card V - edgeRamseyNumber₂ (cycleGraph m) (⊤ : SimpleGraph (Fin (n - 1))) ≤
      G.minDegree := by
  classical
  have _ := hm
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  let S : Finset V := Finset.univ.filter fun w ↦ w ≠ v ∧ ¬ G.Adj v w
  let H : SimpleGraph S := G.induce (S : Set V)
  have hcycH : (cycleGraph m).Free H :=
    fun ⟨f⟩ ↦ hcyc ⟨(Copy.induce G (S : Set V)).comp f⟩
  have hindH : H.IndepSetFree (n - 1) := by
    intro T hT
    let U : Finset V := T.map ⟨Subtype.val, Subtype.val_injective⟩
    have hvU : v ∉ U := by
      simp only [U, Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists,
        Finset.mem_filter, Finset.mem_univ, true_and, S]
      rintro ⟨_, hw, _, rfl⟩
      exact hw.1 rfl
    refine hind (Finset.cons v U hvU) ⟨fun x hx y hy hxy ↦ ?_, ?_⟩
    · simp only [U, Finset.coe_cons, Set.mem_insert_iff, Finset.coe_map,
        Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe, Subtype.exists] at hx hy
      rcases hx with rfl | ⟨x', hx', hxT, rfl⟩
      · rcases hy with rfl | ⟨y', hy', _, rfl⟩
        · exact absurd rfl hxy
        · exact (Finset.mem_filter.mp hy').2.2
      · rcases hy with rfl | ⟨y', hy', hyT, rfl⟩
        · exact fun h ↦ (Finset.mem_filter.mp hx').2.2 h.symm
        · exact hT.isIndepSet hxT hyT (fun h ↦ hxy (congrArg Subtype.val h))
    · rw [Finset.card_cons, Finset.card_map, hT.card_eq]; omega
  have hlt := lt_edgeRamseyNumber₂_of_cycleGraph_free_indepSetFree hcycH hindH
  have hS_card : Nat.card S = #S := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have hcov : Finset.univ ⊆ insert v (G.neighborFinset v ∪ S) := fun w _ ↦ by
    by_cases hwv : w = v
    · exact hwv ▸ Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_union.mpr ?_)
      by_cases hadj : G.Adj v w
      · exact Or.inl ((G.mem_neighborFinset v w).mpr hadj)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwv, hadj⟩)
  have hle : Fintype.card V ≤ 1 + G.degree v + #S := by
    calc Fintype.card V = #(Finset.univ : Finset V) := Finset.card_univ.symm
      _ ≤ #(insert v (G.neighborFinset v ∪ S)) := Finset.card_le_card hcov
      _ ≤ #(G.neighborFinset v ∪ S) + 1 := Finset.card_insert_le _ _
      _ ≤ #(G.neighborFinset v) + #S + 1 := by grw [Finset.card_union_le]
      _ = 1 + G.degree v + #S := by rw [G.card_neighborFinset_eq_degree]; omega
  rw [hv]; omega

/-- Minimum-degree bound for graphs avoiding `cycleGraph m` (`3 ≤ m`) and independent sets of size
`n` (`2 ≤ n`). -/
theorem lemma1 {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {m n : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n) (hcyc : (cycleGraph m).Free G)
    (hind : G.IndepSetFree n) :
    Fintype.card V - edgeRamseyNumber₂ (cycleGraph m) (⊤ : SimpleGraph (Fin (n - 1))) ≤
      G.minDegree :=
  minDegree_ge_sub_edgeRamseyNumber₂ hm hn hcyc hind

end Lemma1

/-! ### 2. General Clique–Neighbor Bounds -/

section CliqueNeighbors

private abbrev listLast {V : Type*} (a : V) : List V → V
  | [] => a
  | c :: cs => listLast c cs

private lemma listLast_append_singleton {V : Type*} (a b : V) (l : List V) :
    listLast a (l ++ [b]) = b := by
  induction l generalizing a with
  | nil => rfl
  | cons c _ ih => exact ih c

private def cliqueWalkFrom {V : Type*} {G : SimpleGraph V} {K : Finset V}
    (hK : G.IsClique (K : Set V)) :
    (a : V) → (l : List V) → a ∈ K → (∀ v ∈ l, v ∈ K) → (a :: l).Nodup →
      { p : G.Walk a (listLast a l) // p.support = a :: l }
  | _, [], _, _, _ => ⟨Walk.nil, rfl⟩
  | a, c :: cs, ha, hmem, hnd =>
    have hac : a ≠ c := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
    have hc : c ∈ K := hmem c List.mem_cons_self
    have hadj : G.Adj a c := hK ha hc hac
    have hmem' : ∀ v ∈ cs, v ∈ K := fun v hv ↦ hmem v (List.mem_cons_of_mem c hv)
    have hnd' : (c :: cs).Nodup := (List.nodup_cons.mp hnd).2
    let w0 := cliqueWalkFrom hK c cs hc hmem' hnd'
    ⟨(Walk.cons hadj w0.1).copy rfl rfl, by rw [Walk.support_copy, Walk.support_cons, w0.2]⟩

private lemma exists_clique_isPath_length {V : Type*} {G : SimpleGraph V} {K : Finset V}
    (hK : G.IsClique (K : Set V)) {a b : V} (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ b)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ #K - 1) :
    ∃ p : G.Walk a b, p.IsPath ∧ p.length = k ∧ ∀ v ∈ p.support, v ∈ K := by
  classical
  let E : Finset V := (K.erase a).erase b
  have hEcard : #E = #K - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
      Finset.card_erase_of_mem ha]
    omega
  obtain ⟨M, hME, hMcard⟩ := Finset.exists_subset_card_eq (s := E) (n := k - 1) (by omega)
  let l : List V := M.toList ++ [b]
  have haM : a ∉ M := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hME h)).2).1 rfl
  have hbM : b ∉ M := fun h ↦ (Finset.mem_erase.mp (hME h)).1 rfl
  have hmem : ∀ v ∈ l, v ∈ K := fun v hv ↦ by
    simp only [l, List.mem_append, Finset.mem_toList, List.mem_singleton] at hv
    rcases hv with hvM | rfl
    · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hME hvM))
    · exact hb
  have hnd : (a :: l).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨M.nodup_toList,
      List.nodup_singleton b, fun x hxM y hyb h ↦ hbM ?_⟩⟩
    · simp only [l, List.mem_append, Finset.mem_toList, List.mem_singleton, not_or]
      exact ⟨haM, hab⟩
    · rw [List.mem_singleton] at hyb
      exact Finset.mem_toList.mp (hyb ▸ h ▸ hxM)
  let w0 := cliqueWalkFrom hK a l ha hmem hnd
  let p : G.Walk a b := w0.1.copy rfl (listLast_append_singleton a b M.toList)
  have hp_supp : p.support = a :: l := by rw [Walk.support_copy, w0.2]
  have hp_len : p.length = k := by
    have h1 := p.length_support
    rw [hp_supp, List.length_cons] at h1
    have hl : l.length = k := by simp [l, hMcard, hk1]
    omega
  refine ⟨p, by rw [Walk.isPath_def, hp_supp]; exact hnd, hp_len, fun v hv ↦ ?_⟩
  rw [hp_supp] at hv
  rcases List.mem_cons.mp hv with rfl | hvl
  · exact ha
  · exact hmem v hvl

/-- In a `cycleGraph n`-free graph (`4 ≤ n`), any vertex outside an `(n - 1)`-clique `K` is
adjacent to at most one vertex of `K`. -/
theorem clique_single_neighbor_le_one_of_cycleGraph_free {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (hn : 4 ≤ n) (hfree : (cycleGraph n).Free G)
    {K : Finset V} (hK : G.IsNClique (n - 1) K) {x : V} (hx : x ∉ K) :
    #(K.filter fun a ↦ G.Adj x a) ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
  rw [Finset.mem_filter] at ha hb
  by_contra hab
  obtain ⟨R, hR, hRlen, hRmem⟩ := exists_clique_isPath_length hK.isClique hb.1 ha.1
    (Ne.symm hab) (k := n - 2) (by omega) (by rw [hK.card_eq]; omega)
  exact cycleGraph_contradiction_of_chord_path hn hfree hR
    (fun h ↦ hx (hRmem _ h)) hb.2 ha.2 hab hRlen

/-- In a `cycleGraph n`-free graph (`4 ≤ n`), two vertices outside an `(n - 1)`-clique `K`
connected by a walk outside `K` of length at most `n - 3` can together be adjacent to at most one
vertex of `K`. -/
theorem clique_walk_neighbor_le_one_of_cycleGraph_free {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (hn : 4 ≤ n) (hfree : (cycleGraph n).Free G)
    {K : Finset V} (hK : G.IsNClique (n - 1) K) {x y : (Kᶜ : Set V)}
    (p : (G.induce (Kᶜ : Set V)).Walk x y) (hp : p.length ≤ n - 3) :
    #(K.filter fun a ↦ G.Adj x.1 a ∨ G.Adj y.1 a) ≤ 1 := by
  classical
  refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
  rw [Finset.mem_filter] at ha hb
  by_contra hab
  have hsingle : ∀ z ∈ (Kᶜ : Set V), ∀ a₁ ∈ K, ∀ a₂ ∈ K, G.Adj z a₁ → G.Adj z a₂ → a₁ = a₂ :=
    fun z hz a₁ ha₁ a₂ ha₂ hz₁ hz₂ ↦ Finset.card_le_one.mp
      (clique_single_neighbor_le_one_of_cycleGraph_free hn hfree hK hz)
      a₁ (Finset.mem_filter.mpr ⟨ha₁, hz₁⟩) a₂ (Finset.mem_filter.mpr ⟨ha₂, hz₂⟩)
  have hxy_case : ∀ {a b : V}, a ∈ K → b ∈ K → a ≠ b →
      G.Adj x.1 a → G.Adj y.1 b → False := by
    intro a b haK hbK hab' hxa hyb
    by_cases hxy : x = y
    · exact hab' (hsingle x.1 x.2 a haK b hbK hxa (hxy ▸ hyb))
    · let q := p.bypass
      have hq_len_le : q.length ≤ n - 3 := p.length_bypass_le_length.trans hp
      have hq_len_pos : 1 ≤ q.length :=
        Nat.pos_of_ne_zero fun h ↦ hxy (Walk.eq_of_length_eq_zero h)
      let P : G.Walk x.1 y.1 := q.map (Embedding.induce (Kᶜ : Set V)).toHom
      have hP_out : ∀ v ∈ P.support, v ∉ K := fun v hv ↦ by
        change v ∈ (q.map (Embedding.induce (Kᶜ : Set V)).toHom).support at hv
        rw [Walk.support_map, List.mem_map] at hv
        rcases hv with ⟨z, _, rfl⟩
        exact z.2
      obtain ⟨Q, hQ_path, hQ_len, hQ_mem⟩ := exists_clique_isPath_length hK.isClique haK hbK hab'
        (k := n - 2 - q.length) (by omega) (by rw [hK.card_eq]; omega)
      have hPQ_disj : P.support.Disjoint Q.support :=
        List.disjoint_left.mpr fun v hvP hvQ ↦ hP_out v hvP (hQ_mem v hvQ)
      have hedge_ne : s(x.1, a) ≠ s(b, y.1) := fun h ↦ by
        have ha_mem : a ∈ s(b, y.1) := h ▸ Sym2.mem_mk_right x.1 a
        simp only [Sym2.mem_iff] at ha_mem
        exact ha_mem.elim (fun h1 ↦ hab' h1) (fun h1 ↦ y.2 (h1 ▸ haK))
      have hP_len : P.length = q.length := q.length_map _
      have hcyc := (p.bypass_isPath.map Subtype.val_injective).isCycle_cons_append_cons_reverse
        hQ_path hPQ_disj hxa hyb.symm hedge_ne
      exact cycleGraph_contradiction hn hfree
        (Walk.cons hxa (Q.append (Walk.cons hyb.symm P.reverse))) hcyc
        (by simp [hQ_len, hP_len]; omega)
  rcases ha.2 with hxa | hya <;> rcases hb.2 with hxb | hyb
  · exact hab (hsingle x.1 x.2 a ha.1 b hb.1 hxa hxb)
  · exact hxy_case ha.1 hb.1 hab hxa hyb
  · exact hxy_case hb.1 ha.1 (Ne.symm hab) hxb hya
  · exact hab (hsingle y.1 y.2 a ha.1 b hb.1 hya hyb)

/-- In a `cycleGraph n`-free graph (`4 ≤ n`), any two adjacent vertices outside an
`(n - 1)`-clique `K` are together adjacent to at most one vertex of `K`. -/
theorem clique_adj_pair_neighbor_le_one_of_cycleGraph_free {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (hn : 4 ≤ n) (hfree : (cycleGraph n).Free G)
    {K : Finset V} (hK : G.IsNClique (n - 1) K) {x y : V} (hx : x ∉ K) (hy : y ∉ K)
    (hxy : G.Adj x y) :
    #(K.filter fun a ↦ G.Adj x a ∨ G.Adj y a) ≤ 1 :=
  clique_walk_neighbor_le_one_of_cycleGraph_free hn hfree hK (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
    (Walk.cons (induce_adj.mpr hxy) Walk.nil) (by simp; omega)

/-- Between any two vertex-disjoint `(n - 1)`-cliques in a `cycleGraph n`-free graph (`4 ≤ n`),
there can be at most one crossing edge (endpoints are uniquely determined). -/
theorem clique_pair_cross_edge_unique {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 4 ≤ n)
    (hfree : (cycleGraph n).Free G) {K₁ K₂ : Finset V} (hK₁ : G.IsNClique (n - 1) K₁)
    (hK₂ : G.IsNClique (n - 1) K₂) (hdisj : Disjoint K₁ K₂) {a₁ a₂ b₁ b₂ : V}
    (ha₁ : a₁ ∈ K₁) (ha₂ : a₂ ∈ K₁) (hb₁ : b₁ ∈ K₂) (hb₂ : b₂ ∈ K₂)
    (hadj₁ : G.Adj a₁ b₁) (hadj₂ : G.Adj a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  classical
  have ha₁_not : a₁ ∉ K₂ := Finset.disjoint_left.mp hdisj ha₁
  have ha₂_not : a₂ ∉ K₂ := Finset.disjoint_left.mp hdisj ha₂
  have hb₁_not : b₁ ∉ K₁ := Finset.disjoint_right.mp hdisj hb₁
  by_cases ha : a₁ = a₂
  · refine ⟨ha, Finset.card_le_one.mp
      (clique_single_neighbor_le_one_of_cycleGraph_free hn hfree hK₂ ha₁_not)
      b₁ (Finset.mem_filter.mpr ⟨hb₁, hadj₁⟩) b₂ (Finset.mem_filter.mpr ⟨hb₂, ha ▸ hadj₂⟩)⟩
  · have hb : b₁ = b₂ := Finset.card_le_one.mp
      (clique_adj_pair_neighbor_le_one_of_cycleGraph_free hn hfree hK₂ ha₁_not ha₂_not
        (hK₁.isClique ha₁ ha₂ ha))
      b₁ (Finset.mem_filter.mpr ⟨hb₁, Or.inl hadj₁⟩)
      b₂ (Finset.mem_filter.mpr ⟨hb₂, Or.inr hadj₂⟩)
    exact absurd (Finset.card_le_one.mp
      (clique_single_neighbor_le_one_of_cycleGraph_free hn hfree hK₁ hb₁_not)
      a₁ (Finset.mem_filter.mpr ⟨ha₁, hadj₁.symm⟩)
      a₂ (Finset.mem_filter.mpr ⟨ha₂, (hb ▸ hadj₂).symm⟩)) ha

/-- Between any two vertex-disjoint `(n - 1)`-cliques in a `cycleGraph n`-free graph (`4 ≤ n`),
at most one vertex pair forms an edge. -/
theorem clique_pair_cross_edges_le_one {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (hn : 4 ≤ n) (hfree : (cycleGraph n).Free G)
    {K₁ K₂ : Finset V} (hK₁ : G.IsNClique (n - 1) K₁) (hK₂ : G.IsNClique (n - 1) K₂)
    (hdisj : Disjoint K₁ K₂) :
    #((K₁ ×ˢ K₂).filter fun p ↦ G.Adj p.1 p.2) ≤ 1 := by
  refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
  obtain ⟨h1, h2⟩ := clique_pair_cross_edge_unique hn hfree hK₁ hK₂ hdisj
    hp₁.1.1 hp₂.1.1 hp₁.1.2 hp₂.1.2 hp₁.2 hp₂.2
  exact Prod.ext h1 h2

/-- Any vertex outside a `K₄` in a `C₅`-free graph is adjacent to at most one vertex of the `K₄`.
-/
theorem remark1_single {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : (cycleGraph 5).Free G) {K : Finset V} (hK : G.IsNClique 4 K) {x : V}
    (hx : x ∉ K) :
    #(K.filter fun a ↦ G.Adj x a) ≤ 1 :=
  clique_single_neighbor_le_one_of_cycleGraph_free (by omega) hfree hK hx

/-- Any two adjacent vertices outside a `K₄` in a `C₅`-free graph are together adjacent to at
most one vertex of the `K₄`. -/
theorem remark1_adj_pair {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : (cycleGraph 5).Free G) {K : Finset V} (hK : G.IsNClique 4 K) {x y : V}
    (hx : x ∉ K) (hy : y ∉ K) (hxy : G.Adj x y) :
    #(K.filter fun a ↦ G.Adj x a ∨ G.Adj y a) ≤ 1 :=
  clique_adj_pair_neighbor_le_one_of_cycleGraph_free (by omega) hfree hK hx hy hxy

/-- Any vertex outside a `K₅` in a `C₆`-free graph is adjacent to at most one vertex of the `K₅`.
-/
theorem remark2_single {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : (cycleGraph 6).Free G) {K : Finset V} (hK : G.IsNClique 5 K) {x : V}
    (hx : x ∉ K) :
    #(K.filter fun a ↦ G.Adj x a) ≤ 1 :=
  clique_single_neighbor_le_one_of_cycleGraph_free (by omega) hfree hK hx

/-- Any two adjacent vertices outside a `K₅` in a `C₆`-free graph are together adjacent to at
most one vertex of the `K₅`. -/
theorem remark2_adj_pair {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : (cycleGraph 6).Free G) {K : Finset V} (hK : G.IsNClique 5 K) {x y : V}
    (hx : x ∉ K) (hy : y ∉ K) (hxy : G.Adj x y) :
    #(K.filter fun a ↦ G.Adj x a ∨ G.Adj y a) ≤ 1 :=
  clique_adj_pair_neighbor_le_one_of_cycleGraph_free (by omega) hfree hK hx hy hxy

/-- In a `cycleGraph n`-free (`5 ≤ n`), `IndepSetFree 3` graph, vertices in the same connected
component outside an `(n - 1)`-clique `K` cannot be adjacent to distinct vertices of `K`. -/
theorem eq_of_reachable_induce_compl_adj {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 5 ≤ n)
    (hfree : (cycleGraph n).Free G) (hind : G.IndepSetFree 3) {K : Finset V}
    (hK : G.IsNClique (n - 1) K) {y₁ y₂ : (Kᶜ : Set V)}
    (hreach : (G.induce (Kᶜ : Set V)).Reachable y₁ y₂) {a₁ a₂ : V} (ha₁ : a₁ ∈ K)
    (ha₂ : a₂ ∈ K) (hadj₁ : G.Adj y₁.1 a₁) (hadj₂ : G.Adj y₂.1 a₂) :
    a₁ = a₂ := by
  classical
  let H := G.induce (Kᶜ : Set V)
  have hex : ∃ k : ℕ, ∃ w : H.Walk y₁ y₂, w.length = k :=
    let ⟨w⟩ := hreach; ⟨w.length, w, rfl⟩
  obtain ⟨q, hq_len⟩ := Nat.find_spec hex
  have hmin : ∀ w : H.Walk y₁ y₂, Nat.find hex ≤ w.length := fun w ↦ Nat.find_min' hex ⟨w, rfl⟩
  by_cases hle : q.length ≤ n - 3
  · exact Finset.card_le_one.mp
      (clique_walk_neighbor_le_one_of_cycleGraph_free (by omega) hfree hK q hle)
      a₁ (Finset.mem_filter.mpr ⟨ha₁, Or.inl hadj₁⟩)
      a₂ (Finset.mem_filter.mpr ⟨ha₂, Or.inr hadj₂⟩)
  · exfalso
    have hk3 : 3 ≤ q.length := by omega
    cases q with
    | nil => simp at hk3
    | cons e₁ q₁ =>
      cases q₁ with
      | nil => simp at hk3
      | cons e₂ q₂ =>
        rename_i z v₂
        have hne_yv : y₁ ≠ v₂ := fun heq ↦ by
          subst heq
          have hm := hmin q₂
          simp only [Walk.length_cons] at hq_len; omega
        have hnadj_yv : ¬ G.Adj y₁.1 v₂.1 := fun hadj ↦ by
          have hm := hmin (Walk.cons (induce_adj.mpr hadj) q₂)
          simp only [Walk.length_cons] at hq_len hm; omega
        obtain ⟨u, huK, hu_y1, hu_v2⟩ := exists_mem_not_or_of_card_filter_le_one
          (clique_single_neighbor_le_one_of_cycleGraph_free (by omega) hfree hK y₁.2)
          (clique_single_neighbor_le_one_of_cycleGraph_free (by omega) hfree hK v₂.2)
          (by rw [hK.card_eq]; omega)
        exact not_indepSetFree_three (fun h ↦ y₁.2 (by rwa [← h])) (fun h ↦ v₂.2 (by rwa [← h]))
          (fun h ↦ hne_yv (Subtype.ext h)) (fun h ↦ hu_y1 h.symm)
          (fun h ↦ hu_v2 h.symm) hnadj_yv hind

/-- In a `cycleGraph n`-free (`5 ≤ n`), `IndepSetFree 3` graph, each connected component outside
an `(n - 1)`-clique `K` is adjacent to at most one vertex of `K`. -/
theorem component_clique_neighbor_le_one {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 5 ≤ n)
    (hfree : (cycleGraph n).Free G) (hind : G.IndepSetFree 3) {K : Finset V}
    (hK : G.IsNClique (n - 1) K) (x : (Kᶜ : Set V)) :
    {a ∈ (K : Set V) | ∃ y : (Kᶜ : Set V),
      (G.induce (Kᶜ : Set V)).Reachable x y ∧ G.Adj y.1 a}.ncard ≤ 1 := by
  let S : Set V := {a ∈ (K : Set V) | ∃ y : (Kᶜ : Set V),
    (G.induce (Kᶜ : Set V)).Reachable x y ∧ G.Adj y.1 a}
  have hfin : S.Finite := K.finite_toSet.subset fun a ha ↦ ha.1
  refine (Set.ncard_le_one hfin).mpr ?_
  rintro a₁ ⟨ha₁K, y₁, hy₁, hadj₁⟩ a₂ ⟨ha₂K, y₂, hy₂, hadj₂⟩
  exact eq_of_reachable_induce_compl_adj hn hfree hind hK (hy₁.symm.trans hy₂)
    ha₁K ha₂K hadj₁ hadj₂

end CliqueNeighbors

/-! ### 3. Cycle Adjacency Exclusions (Parts (a)–(c)) -/

section Lemma5abc

private def finAddNat {k : ℕ} [NeZero k] (s : Fin k) (m : ℕ) : Fin k :=
  ⟨(s.val + m) % k, Nat.mod_lt _ (NeZero.pos k)⟩

private lemma finAddNat_zero {k : ℕ} [NeZero k] (s : Fin k) : finAddNat s 0 = s :=
  Fin.ext (by simp [finAddNat, Nat.mod_eq_of_lt s.isLt])

private lemma finAddNat_succ {k : ℕ} [NeZero k] (s : Fin k) (m : ℕ) :
    finAddNat s (m + 1) = finAddNat (s + 1) m := by
  refine Fin.ext ?_
  simp only [finAddNat, Fin.val_add]
  have h1 : (1 : Fin k).val = 1 % k := Fin.val_one' k
  rw [h1, Nat.add_mod_mod, Nat.mod_add_mod, add_assoc, add_comm 1 m, ← add_assoc]

private lemma finAddNat_add {k : ℕ} [NeZero k] (s : Fin k) (a b : ℕ) :
    finAddNat s (a + b) = finAddNat (finAddNat s a) b :=
  Fin.ext (by simp only [finAddNat, Nat.mod_add_mod, add_assoc])

private lemma finAddNat_eq_add_val {k : ℕ} [NeZero k] (s d : Fin k) :
    finAddNat s d.val = s + d :=
  Fin.ext (by simp [finAddNat, Fin.val_add])

private lemma finAddNat_one {k : ℕ} [NeZero k] (hk : 2 ≤ k) (s : Fin k) :
    s + 1 = finAddNat s 1 := by
  rw [← finAddNat_eq_add_val s 1, Fin.val_one_of_two_le hk]

private lemma finAddNat_self {k : ℕ} [NeZero k] (s : Fin k) : finAddNat s k = s :=
  Fin.ext (by simp [finAddNat, Nat.mod_eq_of_lt s.isLt])

private lemma fin_one_val_eq {k : ℕ} [NeZero k] (hk : 2 ≤ k) : (⟨1, by omega⟩ : Fin k) = 1 :=
  Fin.ext (by rw [Fin.val_one_of_two_le hk])

private lemma fin_two_val_eq {k : ℕ} [NeZero k] (hk : 3 ≤ k) : (⟨2, by omega⟩ : Fin k) = 1 + 1 :=
  Fin.ext (by rw [Fin.val_add, Fin.val_one_of_two_le (by omega), Nat.mod_eq_of_lt hk])

private lemma finAddNat_inj_of_lt {k : ℕ} [NeZero k] {s : Fin k} {m₁ m₂ : ℕ}
    (hm₁ : m₁ < k) (hm₂ : m₂ < k) (h : finAddNat s m₁ = finAddNat s m₂) : m₁ = m₂ := by
  have hv : (s.val + m₁) % k = (s.val + m₂) % k := congrArg Fin.val h
  rcases lt_or_ge (s.val + m₁) k with h1 | h1 <;>
    rcases lt_or_ge (s.val + m₂) k with h2 | h2
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)] at hv; omega
  · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hv; omega
  · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)] at hv; omega

private lemma cycleCopy_adj_add_one {V : Type*} {G : SimpleGraph V} {k : ℕ} [NeZero k]
    (hk : 3 ≤ k) (f : Copy (cycleGraph k) G) (r : Fin k) : G.Adj (f r) (f (r + 1)) :=
  f.toHom.map_adj (TauCeti.cycleGraph_adj_add_one hk r)

private def cycleArc {V : Type*} {G : SimpleGraph V} {k : ℕ} [NeZero k] (f : Fin k → V)
    (hf : ∀ i : Fin k, G.Adj (f i) (f (i + 1))) (s : Fin k) :
    (d : ℕ) → G.Walk (f s) (f (finAddNat s d))
  | 0 => Walk.nil.copy rfl (congrArg f (finAddNat_zero s).symm)
  | d + 1 =>
    (Walk.cons (hf s) (cycleArc f hf (s + 1) d)).copy rfl
      (congrArg f (finAddNat_succ s d).symm)

private lemma cycleArc_length {V : Type*} {G : SimpleGraph V} {k : ℕ} [NeZero k]
    (f : Fin k → V) (hf : ∀ i : Fin k, G.Adj (f i) (f (i + 1))) (s : Fin k) (d : ℕ) :
    (cycleArc f hf s d).length = d := by
  induction d generalizing s with
  | zero => simp [cycleArc]
  | succ d ih => simp [cycleArc, ih]

private lemma cycleArc_support {V : Type*} {G : SimpleGraph V} {k : ℕ} [NeZero k]
    (f : Fin k → V) (hf : ∀ i : Fin k, G.Adj (f i) (f (i + 1))) (s : Fin k) (d : ℕ) :
    (cycleArc f hf s d).support = (List.range (d + 1)).map fun m : ℕ ↦ f (finAddNat s m) := by
  induction d generalizing s with
  | zero => simp [cycleArc, finAddNat_zero]
  | succ d ih =>
    dsimp [cycleArc]
    rw [Walk.support_copy, Walk.support_cons, ih]
    conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · exact congrArg f (finAddNat_zero s).symm
    · exact List.map_congr_left fun m _ ↦ congrArg f (finAddNat_succ s m).symm

private lemma cycleArc_isPath {V : Type*} {G : SimpleGraph V} {k : ℕ} [NeZero k]
    (f : Fin k → V) (hf_inj : Function.Injective f)
    (hf : ∀ i : Fin k, G.Adj (f i) (f (i + 1))) (s : Fin k) {d : ℕ} (hd : d < k) :
    (cycleArc f hf s d).IsPath := by
  rw [Walk.isPath_def, cycleArc_support]
  refine List.Nodup.map_on (fun m₁ hm₁ m₂ hm₂ hfeq ↦ ?_) List.nodup_range
  rw [List.mem_range] at hm₁ hm₂
  exact finAddNat_inj_of_lt (by omega) (by omega) (hf_inj hfeq)

private lemma mem_cycleArc_support_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} [NeZero k]
    (f : Fin k → V) (hf : ∀ i : Fin k, G.Adj (f i) (f (i + 1))) (s : Fin k) (d : ℕ) (v : V) :
    v ∈ (cycleArc f hf s d).support ↔ ∃ m ≤ d, f (finAddNat s m) = v := by
  rw [cycleArc_support, List.mem_map]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m, Nat.lt_succ_iff.mp (List.mem_range.mp hm), rfl⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m, List.mem_range.mpr (Nat.lt_succ_iff.mpr hm), rfl⟩

private lemma cycleArc_copy_isPath {V : Type*} {G : SimpleGraph V} {k : ℕ} [NeZero k]
    (f : Fin k → V) (hf_inj : Function.Injective f)
    (hf : ∀ i : Fin k, G.Adj (f i) (f (i + 1))) (s : Fin k) {d : ℕ} (hd : d < k)
    {t : V} (ht : f (finAddNat s d) = t) :
    ((cycleArc f hf s d).copy rfl ht).IsPath := by
  rw [Walk.isPath_def, Walk.support_copy, ← Walk.isPath_def]
  exact cycleArc_isPath f hf_inj hf s hd

private lemma not_mem_cycleArc_of_not_range {V : Type*} {G : SimpleGraph V} {k : ℕ} [NeZero k]
    (f : Fin k → V) (hf : ∀ i : Fin k, G.Adj (f i) (f (i + 1))) (s : Fin k) (d : ℕ)
    {x : V} (hx : x ∉ Set.range f) : x ∉ (cycleArc f hf s d).support := by
  rw [mem_cycleArc_support_iff]
  rintro ⟨m, _, rfl⟩
  exact hx (Set.mem_range_self _)

private lemma not_mem_cycleArc_of_lt {V : Type*} {G : SimpleGraph V} {k : ℕ} [NeZero k]
    (f : Fin k → V) (hf_inj : Function.Injective f)
    (hf : ∀ i : Fin k, G.Adj (f i) (f (i + 1))) (s : Fin k) {d m : ℕ}
    (hdm : d < m) (hmk : m < k) :
    f (finAddNat s m) ∉ (cycleArc f hf s d).support := by
  rw [mem_cycleArc_support_iff]
  rintro ⟨m₁, hm₁, hfeq⟩
  have := finAddNat_inj_of_lt (by omega) hmk (hf_inj hfeq)
  omega

private lemma cycleArc_disjoint {V : Type*} {G : SimpleGraph V} {k : ℕ} [NeZero k]
    (f : Fin k → V) (hf_inj : Function.Injective f)
    (hf : ∀ i : Fin k, G.Adj (f i) (f (i + 1))) (s : Fin k)
    {d₁ a₂ d₂ : ℕ} (ha₂ : d₁ < a₂) (hsum : a₂ + d₂ < k) :
    (cycleArc f hf s d₁).support.Disjoint (cycleArc f hf (finAddNat s a₂) d₂).support := by
  refine List.disjoint_left.mpr fun v h1 h2 ↦ ?_
  rw [mem_cycleArc_support_iff] at h1 h2
  rcases h1 with ⟨m₁, hm₁, rfl⟩
  rcases h2 with ⟨m₂, hm₂, hfeq⟩
  rw [← finAddNat_add] at hfeq
  have := finAddNat_inj_of_lt (by omega) (by omega) (hf_inj hfeq.symm)
  omega

/-- In a `cycleGraph n`-free graph (`4 ≤ n`), no vertex outside a copy of `cycleGraph (n - 1)`
can be adjacent to two consecutive vertices on the cycle. -/
theorem lemma5a {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 4 ≤ n)
    (hfree : (cycleGraph n).Free G) (f : Copy (cycleGraph (n - 1)) G)
    {x : V} (hx : x ∉ Set.range f) (i : Fin (n - 1)) :
    ¬ (G.Adj x (f i) ∧ G.Adj x (f (i + ⟨1, by omega⟩))) := by
  rintro ⟨hxi, hxi1⟩
  have : NeZero (n - 1) := ⟨by omega⟩
  rw [fin_one_val_eq (by omega)] at hxi1
  have hf_adj := cycleCopy_adj_add_one (by omega) f
  have heq_end : finAddNat (i + 1) (n - 2) = i := by
    rw [← finAddNat_succ, show (n - 2) + 1 = n - 1 by omega, finAddNat_self]
  let R : G.Walk (f (i + 1)) (f i) :=
    (cycleArc f hf_adj (i + 1) (n - 2)).copy rfl (congrArg f heq_end)
  exact cycleGraph_contradiction_of_chord_path hn hfree (R := R)
    (cycleArc_copy_isPath f f.injective hf_adj (i + 1) (by omega) _)
    (by rw [Walk.support_copy]; exact not_mem_cycleArc_of_not_range f hf_adj _ _ hx)
    hxi1 hxi (hf_adj i).ne (by simp [R, cycleArc_length])

private lemma cycle_offset_bounds {k : ℕ} [NeZero k] (hk3 : 3 ≤ k) {i j : Fin k}
    (hij : i ≠ j) (hji1 : j ≠ i + 1) (hij1 : i ≠ j + 1) :
    let d := (j - (i + 1)).val
    1 ≤ d ∧ d ≤ k - 3 ∧ finAddNat (i + 1) d = j := by
  let d : ℕ := (j - (i + 1)).val
  have hj_eq : finAddNat (i + 1) d = j := by rw [finAddNat_eq_add_val, add_sub_cancel]
  have hd_lt : d < k := (j - (i + 1)).isLt
  have hd_pos : 1 ≤ d := by
    by_contra! hd0
    rw [show d = 0 by omega, finAddNat_zero] at hj_eq
    exact hji1 hj_eq.symm
  have hd_upper : d ≤ k - 3 := by
    by_contra! hgt
    rcases (by omega : d = k - 2 ∨ d = k - 1) with hd2 | hd1
    · have : j + 1 = i := by
        rw [finAddNat_one (by omega) j, ← hj_eq, ← finAddNat_add, ← finAddNat_succ,
          show d + 1 + 1 = k by omega, finAddNat_self]
      exact hij1 this.symm
    · have : j = i := by
        rw [← hj_eq, ← finAddNat_succ, show d + 1 = k by omega, finAddNat_self]
      exact hij this.symm
  exact ⟨hd_pos, hd_upper, hj_eq⟩

/-- In a `cycleGraph n`-free graph (`4 ≤ n`), if a vertex `x` outside a copy `f` of
`cycleGraph (n - 1)` is adjacent to `f i` and `f j`, then `f (i + 1)` and `f (j + 1)` cannot
be adjacent. -/
theorem lemma5b {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 4 ≤ n)
    (hfree : (cycleGraph n).Free G) (f : Copy (cycleGraph (n - 1)) G)
    {x : V} (hx : x ∉ Set.range f) {i j : Fin (n - 1)}
    (hi : G.Adj x (f i)) (hj : G.Adj x (f j)) :
    ¬ G.Adj (f (i + ⟨1, by omega⟩)) (f (j + ⟨1, by omega⟩)) := by
  intro hadj
  have : NeZero (n - 1) := ⟨by omega⟩
  rw [fin_one_val_eq (by omega)] at hadj
  have hf_adj := cycleCopy_adj_add_one (by omega) f
  have hij : i ≠ j := by rintro rfl; exact G.loopless.irrefl _ hadj
  have hji1 : j ≠ i + 1 := by
    rintro rfl; exact lemma5a hn hfree f hx i ⟨hi, by rwa [fin_one_val_eq (by omega)]⟩
  have hij1 : i ≠ j + 1 := by
    rintro rfl; exact lemma5a hn hfree f hx j ⟨hj, by rwa [fin_one_val_eq (by omega)]⟩
  let d : ℕ := (j - (i + 1)).val
  obtain ⟨hd_pos, hd_upper, hj_eq⟩ := cycle_offset_bounds (by omega) hij hji1 hij1
  have hj1_eq : j + 1 = finAddNat (i + 1) (d + 1) := by
    rw [finAddNat_one (by omega) j, ← hj_eq, ← finAddNat_add]
  have hi_sub : finAddNat (i + 1) (n - 2) = i := by
    rw [← finAddNat_succ, show n - 2 + 1 = n - 1 by omega, finAddNat_self]
  have hi_eq : finAddNat (j + 1) (n - 3 - d) = i := by
    rw [hj1_eq, ← finAddNat_add, ← finAddNat_succ,
      show d + 1 + (n - 3 - d) + 1 = n - 1 by omega, finAddNat_self]
  let P : G.Walk (f (i + 1)) (f j) :=
    (cycleArc f hf_adj (i + 1) d).copy rfl (congrArg f hj_eq)
  let B : G.Walk (f (j + 1)) (f i) :=
    (cycleArc f hf_adj (j + 1) (n - 3 - d)).copy rfl (congrArg f hi_eq)
  let Q : G.Walk (f (j + 1)) x := B.append (Walk.cons hi.symm Walk.nil)
  have hQ_path : Q.IsPath := by
    rw [Walk.isPath_append]
    refine ⟨cycleArc_copy_isPath f f.injective hf_adj (j + 1) (by omega) _, by simp,
      fun v hvB hvx ↦ ?_⟩
    simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at hvx
    rw [hvx, Walk.support_copy] at hvB
    exact not_mem_cycleArc_of_not_range f hf_adj _ _ hx hvB
  have hPQ_disj : P.support.Disjoint Q.support := by
    refine List.disjoint_left.mpr fun v hvP hvQ ↦ ?_
    rw [Walk.support_copy] at hvP
    simp only [Q, Walk.mem_support_append_iff, Walk.support_cons, Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hvQ
    rcases hvQ with hvB | rfl | rfl
    · rw [Walk.support_copy, hj1_eq] at hvB
      exact List.disjoint_left.mp
        (cycleArc_disjoint f f.injective hf_adj (i + 1) (by omega) (by omega)) hvP hvB
    · exact not_mem_cycleArc_of_lt f f.injective hf_adj (i + 1) (d := d) (m := n - 2)
        (by omega) (by omega) (by rwa [hi_sub])
    · exact not_mem_cycleArc_of_not_range f hf_adj _ _ hx hvP
  have hedge_ne : s(f (i + 1), f (j + 1)) ≠ s(x, f j) := fun h ↦ by
    have hx_mem : x ∈ s(f (i + 1), f (j + 1)) := h.symm ▸ Sym2.mem_mk_left x (f j)
    simp only [Sym2.mem_iff] at hx_mem
    exact hx_mem.elim (fun h1 ↦ hx ⟨_, h1.symm⟩) (fun h1 ↦ hx ⟨_, h1.symm⟩)
  have hcyc := (cycleArc_copy_isPath f f.injective hf_adj (i + 1) (by omega)
    (congrArg f hj_eq)).isCycle_cons_append_cons_reverse hQ_path hPQ_disj hadj hj hedge_ne
  exact cycleGraph_contradiction hn hfree
    (Walk.cons hadj (Q.append (Walk.cons hj P.reverse))) hcyc
    (by simp [P, Q, B, cycleArc_length]; omega)

/-- In a `cycleGraph n`-free graph (`4 ≤ n`), if `x` outside a copy `f` of `cycleGraph (n - 1)`
is adjacent to `f i` and `f j`, then no vertex `x'` outside `f` can be adjacent to both
`f (i + 1)` and `f (j + 2)`. -/
theorem lemma5c {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 4 ≤ n)
    (hfree : (cycleGraph n).Free G) (f : Copy (cycleGraph (n - 1)) G)
    {x x' : V} (hx : x ∉ Set.range f) (hx' : x' ∉ Set.range f) {i j : Fin (n - 1)}
    (hi : G.Adj x (f i)) (hj : G.Adj x (f j)) :
    ¬ (G.Adj x' (f (i + ⟨1, by omega⟩)) ∧ G.Adj x' (f (j + ⟨2, by omega⟩))) := by
  rintro ⟨hx'i1, hx'j2⟩
  have : NeZero (n - 1) := ⟨by omega⟩
  rw [fin_one_val_eq (by omega)] at hx'i1
  rw [fin_two_val_eq (by omega)] at hx'j2
  have hf_adj := cycleCopy_adj_add_one (by omega) f
  have hxx' : x ≠ x' := by
    rintro rfl; exact lemma5a hn hfree f hx i ⟨hi, by rwa [fin_one_val_eq (by omega)]⟩
  have hji1 : j ≠ i + 1 := by
    rintro rfl; exact lemma5a hn hfree f hx i ⟨hi, by rwa [fin_one_val_eq (by omega)]⟩
  have hij1 : i ≠ j + 1 := by
    rintro rfl; exact lemma5a hn hfree f hx j ⟨hj, by rwa [fin_one_val_eq (by omega)]⟩
  have hij : i ≠ j := by
    rintro rfl; rw [← add_assoc] at hx'j2
    exact lemma5a hn hfree f hx' (i + 1) ⟨hx'i1, by rwa [fin_one_val_eq (by omega)]⟩
  let d : ℕ := (j - (i + 1)).val
  obtain ⟨hd_pos, hd_upper, hj_eq⟩ := cycle_offset_bounds (by omega) hij hji1 hij1
  have hj2_eq : j + (1 + 1) = finAddNat (i + 1) (d + 2) := by
    rw [← add_assoc, finAddNat_one (by omega), finAddNat_one (by omega), ← finAddNat_add,
      ← hj_eq, ← finAddNat_add]
  have hi_eq : finAddNat (j + (1 + 1)) (n - 4 - d) = i := by
    rw [hj2_eq, ← finAddNat_add, ← finAddNat_succ,
      show d + 2 + (n - 4 - d) + 1 = n - 1 by omega, finAddNat_self]
  let P : G.Walk (f (i + 1)) (f j) :=
    (cycleArc f hf_adj (i + 1) d).copy rfl (congrArg f hj_eq)
  let B : G.Walk (f (j + (1 + 1))) (f i) :=
    (cycleArc f hf_adj (j + (1 + 1)) (n - 4 - d)).copy rfl (congrArg f hi_eq)
  let Q0 : G.Walk x x' := (Walk.cons hi B.reverse).append (Walk.cons hx'j2.symm Walk.nil)
  have hx_not_B : x ∉ B.support := by
    rw [Walk.support_copy]; exact not_mem_cycleArc_of_not_range f hf_adj _ _ hx
  have hx'_not_B : x' ∉ B.support := by
    rw [Walk.support_copy]; exact not_mem_cycleArc_of_not_range f hf_adj _ _ hx'
  have hQ0_path : Q0.IsPath := by
    rw [Walk.isPath_append]
    refine ⟨by rw [Walk.cons_isPath_iff]; exact
      ⟨(cycleArc_copy_isPath f f.injective hf_adj (j + (1 + 1)) (by omega) _).reverse,
        fun h ↦ hx_not_B (by simpa using h)⟩, by simp, fun v hv1 hv2 ↦ ?_⟩
    simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at hv2
    rw [hv2] at hv1
    simp only [Walk.support_cons, Walk.support_reverse, List.mem_cons, List.mem_reverse] at hv1
    exact hv1.elim (fun h ↦ absurd h.symm hxx') hx'_not_B
  have hPQ_disj : P.support.Disjoint Q0.reverse.support := by
    refine List.disjoint_left.mpr fun v hvP hvQ ↦ ?_
    rw [Walk.support_copy] at hvP
    have hvQ0 : v ∈ Q0.support := by simpa [Walk.support_reverse] using hvQ
    simp only [Q0, Walk.mem_support_append_iff, Walk.support_cons, Walk.support_reverse,
      Walk.support_nil, List.mem_cons, List.mem_reverse, List.not_mem_nil, or_false] at hvQ0
    rcases hvQ0 with (rfl | hvB) | rfl | rfl
    · exact not_mem_cycleArc_of_not_range f hf_adj _ _ hx hvP
    · rw [Walk.support_copy, hj2_eq] at hvB
      exact List.disjoint_left.mp
        (cycleArc_disjoint f f.injective hf_adj (i + 1) (by omega) (by omega)) hvP hvB
    · exact not_mem_cycleArc_of_lt f f.injective hf_adj (i + 1) (m := d + 2)
        (by omega) (by omega) (hj2_eq ▸ hvP)
    · exact not_mem_cycleArc_of_not_range f hf_adj _ _ hx' hvP
  have hedge_ne : s(f (i + 1), x') ≠ s(x, f j) := fun h ↦ by
    have hx_mem : x ∈ s(f (i + 1), x') := h.symm ▸ Sym2.mem_mk_left x (f j)
    simp only [Sym2.mem_iff] at hx_mem
    exact hx_mem.elim (fun h1 ↦ hx ⟨_, h1.symm⟩) hxx'
  have hcyc := (cycleArc_copy_isPath f f.injective hf_adj (i + 1) (by omega)
    (congrArg f hj_eq)).isCycle_cons_append_cons_reverse hQ0_path.reverse hPQ_disj
    hx'i1.symm hj hedge_ne
  exact cycleGraph_contradiction hn hfree
    (Walk.cons hx'i1.symm (Q0.reverse.append (Walk.cons hj P.reverse))) hcyc
    (by simp [P, Q0, B, cycleArc_length]; omega)

end Lemma5abc

/-! ### 4. Counterexample, Disproof, and Sharp Repair for Part (d) -/

section Lemma5d

/-- Edge list of the 10-vertex counterexample `lemma5dCounterexample` to the literal $m - 2$
bound at $(n, m) = (7, 5)$: a $6$-cycle `0..5` with chord triangle `{1, 3, 5}`, apex `6`
adjacent to `{1, 3, 5}`, and pendant vertices `7 ~ 0`, `8 ~ 2`, `9 ~ 4`. -/
@[expose] public def edgesLemma5dCounterexample : List (ℕ × ℕ) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0),
   (1, 3), (3, 5), (1, 5),
   (6, 1), (6, 3), (6, 5),
   (7, 0), (8, 2), (9, 4)]

/-- 10-vertex counterexample graph refuting the literal $m - 2$ bound in the `C_{n-1}` neighbor
statement at `n = 7`, `m = 5`. -/
@[expose] public def lemma5dCounterexample : SimpleGraph (Fin 10) :=
  mkEdgeListGraph 10 edgesLemma5dCounterexample

/-- Decidable adjacency instance for `lemma5dCounterexample`. -/
local instance instDecidableRelLemma5dCounterexampleAdj : DecidableRel lemma5dCounterexample.Adj :=
  instDecidableRelMkEdgeListGraphAdj 10 edgesLemma5dCounterexample

theorem lemma5dCounterexample_def :
    lemma5dCounterexample = mkEdgeListGraph 10 edgesLemma5dCounterexample := rfl

@[simp, grind =]
theorem lemma5dCounterexample_adj {i j : Fin 10} :
    lemma5dCounterexample.Adj i j ↔ i ≠ j ∧
      ((i.val, j.val) ∈ edgesLemma5dCounterexample ∨
        (j.val, i.val) ∈ edgesLemma5dCounterexample) :=
  mkEdgeListGraph_adj

private lemma exists_edge_start_of_not_nil {V : Type*} {G : SimpleGraph V} {s t : V}
    (p : G.Walk s t) (hp : ¬ p.Nil) : ∃ a : V, G.Adj s a ∧ s(s, a) ∈ p.edges := by
  cases p with
  | nil => exact absurd Walk.Nil.nil hp
  | @cons _ b _ hadj _ => exact ⟨b, hadj, List.mem_cons_self⟩

private lemma exists_two_edges_of_mem_isCycle_support {V : Type*} {G : SimpleGraph V}
    {u v : V} {w : G.Walk u u} (hw : w.IsCycle) (hv : v ∈ w.support) :
    ∃ a b : V, a ≠ b ∧ G.Adj v a ∧ G.Adj v b ∧
      s(v, a) ∈ w.edges ∧ s(v, b) ∈ w.edges := by
  classical
  have h3 : 3 ≤ w.length := hw.isCircuit.three_le_length
  cases w with
  | nil => simp at h3
  | @cons _ a₀ _ hadj₁ R =>
    have hRlen : 2 ≤ R.length := by simp at h3; omega
    have hRnotNil : ¬ R.Nil := fun h ↦ by simp [h.length_eq_zero] at hRlen
    have hw_nd : (s(u, a₀) :: R.edges).Nodup := by simpa using hw.edges_nodup
    have hR_nd : R.edges.Nodup := (List.nodup_cons.mp hw_nd).2
    by_cases hvu : v = u
    · subst hvu
      obtain ⟨b, hbu, hbe⟩ := exists_edge_start_of_not_nil R.reverse (by simpa)
      rw [Walk.edges_reverse, List.mem_reverse] at hbe
      have hne : s(v, a₀) ≠ s(v, b) := fun h ↦ (List.nodup_cons.mp hw_nd).1 (h ▸ hbe)
      exact ⟨a₀, b, fun h ↦ hne (congrArg (s(v, ·)) h), hadj₁, hbu,
        List.mem_cons_self, List.mem_cons_of_mem _ hbe⟩
    · have hvR : v ∈ R.support := (List.mem_cons.mp hv).resolve_left hvu
      by_cases hva : v = a₀
      · subst hva
        obtain ⟨b, hvb, hbe⟩ := exists_edge_start_of_not_nil R hRnotNil
        have hne : s(v, u) ≠ s(v, b) := fun h ↦
          (List.nodup_cons.mp hw_nd).1 ((Sym2.eq_swap (a := v) (b := u) ▸ h) ▸ hbe)
        exact ⟨u, b, fun h ↦ hne (congrArg (s(v, ·)) h), hadj₁.symm, hvb,
          by simp [Sym2.eq_swap], List.mem_cons_of_mem _ hbe⟩
      · have hR_edges : R.edges = (R.takeUntil v hvR).edges ++ (R.dropUntil v hvR).edges := by
          rw [← Walk.edges_append, R.take_spec hvR]
        have hR₁_notNil : ¬ (R.takeUntil v hvR).Nil := fun h ↦ hva (Walk.Nil.eq h).symm
        obtain ⟨a, hva_adj, ha_edge⟩ :=
          exists_edge_start_of_not_nil (R.takeUntil v hvR).reverse (by simpa using hR₁_notNil)
        rw [Walk.edges_reverse, List.mem_reverse] at ha_edge
        obtain ⟨b, hvb_adj, hb_edge⟩ :=
          exists_edge_start_of_not_nil (R.dropUntil v hvR) (fun h ↦ hvu (Walk.Nil.eq h))
        have hne : s(v, a) ≠ s(v, b) := fun h ↦
          List.disjoint_of_nodup_append (hR_edges ▸ hR_nd) ha_edge (h ▸ hb_edge)
        refine ⟨a, b, fun h ↦ hne (congrArg (s(v, ·)) h), hva_adj, hvb_adj, ?_, ?_⟩
        · rw [Walk.edges_cons, hR_edges]
          exact List.mem_cons_of_mem _ (List.mem_append_left _ ha_edge)
        · rw [Walk.edges_cons, hR_edges]
          exact List.mem_cons_of_mem _ (List.mem_append_right _ hb_edge)

/-- `lemma5dCounterexample` contains no cycle of length 7. -/
theorem lemma5dCounterexample_cycleGraph_seven_free :
    (cycleGraph 7).Free lemma5dCounterexample := by
  rintro ⟨f⟩
  obtain ⟨u, w, hw, hlen⟩ := (cycleGraph_isContained_iff (by omega)).mp ⟨f⟩
  have hpendant : (∀ a : Fin 10, lemma5dCounterexample.Adj 7 a → a = 0) ∧
      (∀ a : Fin 10, lemma5dCounterexample.Adj 8 a → a = 2) ∧
      (∀ a : Fin 10, lemma5dCounterexample.Adj 9 a → a = 4) := by decide
  have hv_not_mem : ∀ v ∈ ({7, 8, 9} : Finset (Fin 10)), v ∉ w.support := by
    intro v hv hsupp
    obtain ⟨a, b, hab, hadj1, hadj2, _, _⟩ := exists_two_edges_of_mem_isCycle_support hw hsupp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact hab ((hpendant.1 a hadj1).trans (hpendant.1 b hadj2).symm)
    · exact hab ((hpendant.2.1 a hadj1).trans (hpendant.2.1 b hadj2).symm)
    · exact hab ((hpendant.2.2 a hadj1).trans (hpendant.2.2 b hadj2).symm)
  let S : Finset (Fin 10) := w.support.tail.toFinset
  have hS_card : #S = 7 := by
    rw [List.toFinset_card_of_nodup hw.support_nodup, List.length_tail, w.length_support,
      Nat.add_sub_cancel, hlen]
  have hSC : S ⊆ ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 10)) := fun v hv ↦
    (by decide : ∀ x : Fin 10, x ∈ ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 10)) ∨
      x ∈ ({7, 8, 9} : Finset (Fin 10))) v |>.resolve_right fun h ↦
      hv_not_mem v h (List.mem_of_mem_tail (List.mem_toFinset.mp hv))
  have hS_eq : S = {0, 1, 2, 3, 4, 5, 6} :=
    Finset.eq_of_subset_of_card_le hSC (by rw [hS_card]; decide)
  let A : Finset (Fin 10) := {0, 2, 4, 6}
  have hA_indep : ∀ a ∈ A, ∀ b ∈ A, ¬ lemma5dCounterexample.Adj a b := by decide
  have hA_sub : A ⊆ S := by rw [hS_eq]; decide
  let E : Fin 10 → Finset (Sym2 (Fin 10)) := fun v ↦ w.edges.toFinset.filter fun e ↦ v ∈ e
  have hE_card : ∀ v ∈ A, 2 ≤ #(E v) := fun v hvA ↦ by
    obtain ⟨a, b, hab, _, _, hae, hbe⟩ := exists_two_edges_of_mem_isCycle_support hw
      (List.mem_of_mem_tail (List.mem_toFinset.mp (hA_sub hvA)))
    have hne : s(v, a) ≠ s(v, b) := fun h ↦ by
      rw [Sym2.eq_iff] at h
      exact h.elim (fun h1 ↦ hab h1.2) (fun h1 ↦ hab (h1.2.trans h1.1))
    exact Finset.one_lt_card.mpr ⟨s(v, a), Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hae,
      Sym2.mem_mk_left v a⟩, s(v, b), Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hbe,
      Sym2.mem_mk_left v b⟩, hne⟩
  have hE_disj : Set.PairwiseDisjoint (A : Set (Fin 10)) E := by
    change ∀ v₁ ∈ (A : Set _), ∀ v₂ ∈ (A : Set _), v₁ ≠ v₂ → Disjoint (E v₁) (E v₂)
    intro v₁ hv₁ v₂ hv₂ hne
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rw [Finset.mem_filter, List.mem_toFinset] at he₁ he₂
    have hedge : e ∈ lemma5dCounterexample.edgeSet := w.edges_subset_edgeSet he₁.1
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeSet] at hedge
      simp only [Sym2.mem_iff] at he₁ he₂
      rcases he₁.2 with rfl | rfl <;> rcases he₂.2 with rfl | rfl
      · exact hne rfl
      · exact hA_indep _ hv₁ _ hv₂ hedge
      · exact hA_indep _ hv₁ _ hv₂ hedge.symm
      · exact hne rfl
  have h8 : 8 ≤ #(A.biUnion E) := by
    rw [Finset.card_biUnion hE_disj]
    exact le_trans (by decide : 8 = ∑ _ ∈ A, 2).le (Finset.sum_le_sum hE_card)
  have hbi_sub : A.biUnion E ⊆ w.edges.toFinset := fun e he ↦ by
    rcases Finset.mem_biUnion.mp he with ⟨v, _, hv⟩
    exact (Finset.mem_filter.mp hv).1
  have h7 : #w.edges.toFinset ≤ 7 := by
    calc #w.edges.toFinset ≤ w.edges.length := List.toFinset_card_le _
      _ = w.length := Walk.length_edges _
      _ = 7 := hlen
  have := (h8.trans (Finset.card_le_card hbi_sub)).trans h7
  omega

/-- The independence number of `lemma5dCounterexample` is `4`. -/
theorem lemma5dCounterexample_indepNum : lemma5dCounterexample.indepNum = 4 := by
  let I : Finset (Fin 10) := {6, 7, 8, 9}
  have hI_ind : lemma5dCounterexample.IsIndepSet (I : Set (Fin 10)) :=
    fun a ha b hb _ ↦ (by decide : ∀ x ∈ I, ∀ y ∈ I, ¬ lemma5dCounterexample.Adj x y) a ha b hb
  have hle : 4 ≤ lemma5dCounterexample.indepNum := by simpa [I] using hI_ind.card_le_indepNum
  have hfree5 : lemma5dCounterexample.IndepSetFree 5 := by
    intro S hS
    let C : Fin 4 → Finset (Fin 10) := ![{1, 3, 5, 6}, {0, 7}, {2, 8}, {4, 9}]
    have hC : ∀ k : Fin 4, ∀ a ∈ C k, ∀ b ∈ C k, a ≠ b → lemma5dCounterexample.Adj a b := by
      decide
    have hcov : ∀ v : Fin 10, ∃ k : Fin 4, v ∈ C k := by decide
    have hle1 : ∀ k : Fin 4, #(S ∩ C k) ≤ 1 := fun k ↦
      Finset.card_le_one.mpr fun a ha b hb ↦ by
        rw [Finset.mem_inter] at ha hb
        by_contra hab
        exact hS.isIndepSet ha.1 hb.1 hab (hC k a ha.2 b hb.2 hab)
    have hsub : S ⊆ Finset.univ.biUnion fun k : Fin 4 ↦ S ∩ C k := fun v hv ↦ by
      obtain ⟨k, hk⟩ := hcov v
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_inter.mpr ⟨hv, hk⟩⟩
    have hcard : #S ≤ ∑ k : Fin 4, #(S ∩ C k) :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hsum : (∑ k : Fin 4, #(S ∩ C k)) ≤ 4 :=
      (Finset.sum_le_sum fun k _ ↦ hle1 k).trans (by decide)
    have h5 := hS.card_eq
    omega
  exact le_antisymm (hfree5.indepNum_le (by omega)) hle

private def lemma5dCycleCopy : Copy (cycleGraph 6) lemma5dCounterexample where
  toHom := ⟨Fin.castLE (by omega), fun {u v} huv ↦ by
    rw [cycleGraph_adj] at huv; revert u v huv; decide⟩
  injective' := Fin.castLE_injective (by omega)

private lemma lemma5d_indepSet_outside :
    lemma5dCounterexample.IsNIndepSet 4 ({6, 7, 8, 9} : Finset (Fin 10)) ∧
      (∀ x ∈ ({6, 7, 8, 9} : Finset (Fin 10)), x ∉ Set.range lemma5dCycleCopy) := by
  have hind : ∀ a ∈ ({6, 7, 8, 9} : Finset (Fin 10)),
      ∀ b ∈ ({6, 7, 8, 9} : Finset (Fin 10)), ¬ lemma5dCounterexample.Adj a b := by decide
  have hge6 : ∀ x ∈ ({6, 7, 8, 9} : Finset (Fin 10)), 6 ≤ x.val := by decide
  refine ⟨⟨fun a ha b hb _ ↦ hind a ha b hb, by decide⟩, fun x hx ⟨i, hi⟩ ↦ ?_⟩
  have h1 : x.val = i.val := congrArg Fin.val hi.symm
  have h2 := hge6 x hx
  have h3 := i.isLt
  omega

/-- All standing and local hypotheses of the neighbor-degree claim in Lemma 5(d) are jointly
satisfiable at `(n, m) = (7, 5)` on `lemma5dCounterexample`. -/
theorem lemma5d_hypotheses_nonvacuous :
    ∃ (n m : ℕ) (f : Copy (cycleGraph (n - 1)) lemma5dCounterexample) (I : Finset (Fin 10)),
      4 ≤ n ∧ 3 ≤ m ∧ m ≤ (n + 3) / 2 ∧
      (cycleGraph n).Free lemma5dCounterexample ∧
      lemma5dCounterexample.indepNum = m - 1 ∧
      lemma5dCounterexample.IsNIndepSet (m - 1) I ∧
      (∀ x ∈ I, x ∉ Set.range f) :=
  ⟨7, 5, lemma5dCycleCopy, {6, 7, 8, 9}, by omega, by omega, by omega,
    lemma5dCounterexample_cycleGraph_seven_free, lemma5dCounterexample_indepNum,
    lemma5d_indepSet_outside.1, lemma5d_indepSet_outside.2⟩

/-- Formal disproof of the literal statement of Lemma 5(d) under standard Lean axioms, retaining
all standing and local hypotheses (`n ≥ 4`, `3 ≤ m`, `m ≤ (n + 3) / 2`, `C_n`-freeness,
`C_{n-1}` copy, `α(G) = m - 1`, and `(m - 1)`-element independent set `I` outside `C_{n-1}`). -/
theorem lemma5d_disproof :
    ¬ ∀ {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
      {n m : ℕ}, 4 ≤ n → 3 ≤ m → m ≤ (n + 3) / 2 →
      (cycleGraph n).Free G →
      ∀ f : Copy (cycleGraph (n - 1)) G,
      G.indepNum = m - 1 →
      ∀ I : Finset V, G.IsNIndepSet (m - 1) I → (∀ x ∈ I, x ∉ Set.range f) →
      ∀ x ∈ I, ¬ m - 2 ≤ #(Finset.univ.filter fun i : Fin (n - 1) ↦ G.Adj x (f i)) := by
  intro h
  have hdeg := h (V := Fin 10) (G := lemma5dCounterexample) (n := 7) (m := 5)
    (by omega) (by omega) (by omega) lemma5dCounterexample_cycleGraph_seven_free
    lemma5dCycleCopy lemma5dCounterexample_indepNum {6, 7, 8, 9}
    lemma5d_indepSet_outside.1 lemma5d_indepSet_outside.2 6 (by simp)
  exact hdeg (by decide : 5 - 2 ≤ #(Finset.univ.filter fun i : Fin 6 ↦
    lemma5dCounterexample.Adj 6 (lemma5dCycleCopy i)))

/-- Sharp repaired neighbor bound for `x` outside `C_{n-1}` in a `(C_n, I_m)`-free graph
(`4 ≤ n`): `x` has strictly fewer than `m - 1` neighbors on `C_{n-1}`. -/
theorem lemma5d_repaired {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] {n m : ℕ}
    (hn : 4 ≤ n) (hfree : (cycleGraph n).Free G) (f : Copy (cycleGraph (n - 1)) G)
    (hind : G.IndepSetFree m) {x : V} (hx : x ∉ Set.range f) :
    #(Finset.univ.filter fun i : Fin (n - 1) ↦ G.Adj x (f i)) < m - 1 := by
  have : NeZero (n - 1) := ⟨by omega⟩
  have hone := fin_one_val_eq (k := n - 1) (by omega)
  let S : Finset (Fin (n - 1)) := Finset.univ.filter fun i ↦ G.Adj x (f i)
  let Splus : Finset V := S.map ⟨fun i ↦ f (i + 1), fun i j h ↦ add_right_cancel (f.injective h)⟩
  have hx_not : x ∉ Splus := fun h ↦ by
    rcases Finset.mem_map.mp h with ⟨i, _, hi⟩
    exact hx ⟨i + 1, hi⟩
  let T : Finset V := Finset.cons x Splus hx_not
  have hT_ind : G.IsIndepSet (T : Set V) := by
    intro a ha b hb hab
    simp only [T, Finset.coe_cons, Set.mem_insert_iff, Finset.coe_map, Set.mem_image,
      Finset.mem_coe, Splus] at ha hb
    rcases ha with rfl | ⟨i, hi, rfl⟩
    · rcases hb with rfl | ⟨j, hj, rfl⟩
      · exact absurd rfl hab
      · have hnot := lemma5a hn hfree f hx j
        rw [hone] at hnot
        exact fun h ↦ hnot ⟨(Finset.mem_filter.mp hj).2, h⟩
    · rcases hb with rfl | ⟨j, hj, rfl⟩
      · have hnot := lemma5a hn hfree f hx i
        rw [hone] at hnot
        exact fun h ↦ hnot ⟨(Finset.mem_filter.mp hi).2, h.symm⟩
      · have hnot :=
          lemma5b hn hfree f hx (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
        rwa [hone] at hnot
  have hT_card : #T = #S + 1 := by simp [T, Splus]
  by_contra! hge
  change m - 1 ≤ #S at hge
  obtain ⟨U, hUT, hUcard⟩ := Finset.exists_subset_card_eq (by omega : m ≤ #T)
  exact hind U ⟨hT_ind.mono (Finset.coe_subset.mpr hUT), hUcard⟩

end Lemma5d

/-! ### 5. Exact Cycle–Triangle Ramsey Numbers $r(C_5, K_3)$ and $r(C_n, K_3)$ -/

section CycleVsK3

private lemma copy_cycleGraph_of_isNClique {V : Type*} {G : SimpleGraph V} {n : ℕ}
    {K : Finset V} (hK : G.IsNClique n K) :
    Nonempty (Copy (cycleGraph n) G) := by
  let e : Fin n ≃ K := (Fintype.equivFinOfCardEq (by simp [hK.card_eq])).symm
  refine ⟨⟨⟨fun i ↦ (e i).1, fun {i j} hij ↦ ?_⟩, fun {i j} h ↦ e.injective (Subtype.ext h)⟩⟩
  exact hK.isClique (e i).2 (e j).2
    (fun h ↦ (cycleGraph n).ne_of_adj hij (e.injective (Subtype.ext h)))

private def twoDisjointCliques (m : ℕ) : SimpleGraph (Fin 2 × Fin m) where
  Adj u v := u.1 = v.1 ∧ u.2 ≠ v.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

private lemma two_mul_sub_one_le_edgeRamseyNumber₂_cycleGraph_top_three {n : ℕ} (hn : 3 ≤ n) :
    2 * n - 1 ≤ edgeRamseyNumber₂ (cycleGraph n) (⊤ : SimpleGraph (Fin 3)) := by
  let G := twoDisjointCliques (n - 1)
  have hcyc : (cycleGraph n).Free G := by
    rintro ⟨f⟩
    have : NeZero n := ⟨by omega⟩
    have hsame : ∀ d : ℕ, (f ⟨d % n, Nat.mod_lt _ (by omega)⟩).1 = (f 0).1 := fun d ↦ by
      induction d with
      | zero => simp
      | succ d ih =>
        let i : Fin n := ⟨d % n, Nat.mod_lt _ (by omega)⟩
        have hadj : G.Adj (f i) (f (i + 1)) :=
          f.toHom.map_adj (TauCeti.cycleGraph_adj_add_one hn i)
        have hsucc : i + 1 = ⟨(d + 1) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by
          rw [Fin.val_add, Fin.val_one_of_two_le (by omega), Nat.mod_add_mod])
        rw [← hsucc, ← hadj.1, ih]
    have hinj : Function.Injective fun i : Fin n ↦ (f i).2 := fun i j hij ↦
      f.injective (Prod.ext (by
        have hi := hsame i.val
        have hj := hsame j.val
        simp only [Nat.mod_eq_of_lt i.isLt] at hi
        simp only [Nat.mod_eq_of_lt j.isLt] at hj
        exact hi.trans hj.symm) hij)
    have hcard := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at hcard
    omega
  have hind : G.IndepSetFree 3 := by
    intro S hS
    have hinj : Set.InjOn Prod.fst (S : Set (Fin 2 × Fin (n - 1))) := fun u hu v hv hfst ↦ by
      by_contra huv
      exact hS.isIndepSet hu hv huv ⟨hfst, fun h2 ↦ huv (Prod.ext hfst h2)⟩
    have hcard : #S ≤ 2 :=
      (Finset.card_image_of_injOn hinj).symm.le.trans ((Finset.card_le_univ _).trans (by simp))
    have h3 := hS.card_eq
    omega
  have hlt := lt_edgeRamseyNumber₂_of_cycleGraph_free_indepSetFree hcyc hind
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin] at hlt
  omega

/-- Exact Ramsey number $r(C_5, K_3) = 9$. -/
theorem edgeRamseyNumber₂_cycleGraph_five_top_three :
    edgeRamseyNumber₂ (cycleGraph 5) (⊤ : SimpleGraph (Fin 3)) = 9 := by
  refine le_antisymm ?_ (by simpa using
    two_mul_sub_one_le_edgeRamseyNumber₂_cycleGraph_top_three (n := 5) (by omega))
  rw [edgeRamseyNumber₂_le_iff_forall_isContained_or_compl]
  intro G
  classical
  by_contra! hboth
  have hcyc : (cycleGraph 5).Free G := fun ⟨f⟩ ↦ hboth.1.false f
  have hind : G.IndepSetFree 3 := fun S hS ↦
    let ⟨f⟩ := (top_isContained_compl_iff_exists_isNIndepSet G 3).mpr ⟨S, hS⟩
    hboth.2.false f
  by_cases hK4 : ∃ K : Finset (Fin 9), G.IsNClique 4 K
  · rcases hK4 with ⟨K, hK⟩
    let Y : Finset (Fin 9) := Kᶜ
    have hnotClq : ¬ G.IsClique (Y : Set (Fin 9)) := fun hclq ↦
      let ⟨f⟩ := copy_cycleGraph_of_isNClique ⟨hclq, by simp [Y, Finset.card_compl, hK.card_eq]⟩
      hcyc ⟨f⟩
    simp only [SimpleGraph.IsClique, Set.Pairwise, Finset.mem_coe, not_forall] at hnotClq
    rcases hnotClq with ⟨x, hxY, y, hyY, hxy, hnadj⟩
    have hxK : x ∉ K := by simpa [Y] using hxY
    have hyK : y ∉ K := by simpa [Y] using hyY
    obtain ⟨u, huK, hux, huy⟩ := exists_mem_not_or_of_card_filter_le_one
      (remark1_single hcyc hK hxK) (remark1_single hcyc hK hyK) (by rw [hK.card_eq]; omega)
    exact not_indepSetFree_three hxy (fun h ↦ hxK (by rwa [h])) (fun h ↦ hyK (by rwa [h]))
      hnadj hux huy hind
  · have hnoK4 : ∀ K : Finset (Fin 9), ¬ G.IsNClique 4 K := fun K hK ↦ hK4 ⟨K, hK⟩
    let v : Fin 9 := 0
    let S : Finset (Fin 9) := Finset.univ.filter fun w ↦ w ≠ v ∧ ¬ G.Adj v w
    have hS_clq : G.IsClique (S : Set (Fin 9)) := fun w₁ hw₁ w₂ hw₂ hne ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at hw₁ hw₂
      by_contra hnadj
      exact not_indepSetFree_three hw₁.2.1.symm hw₂.2.1.symm hne hw₁.2.2 hw₂.2.2 hnadj hind
    have hS_le : #S ≤ 3 := by
      by_contra! hgt
      obtain ⟨K, hKS, hKcard⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ #S)
      exact hnoK4 K ⟨fun a ha b hb hab ↦ hS_clq (hKS ha) (hKS hb) hab, hKcard⟩
    let N : Finset (Fin 9) := G.neighborFinset v
    have hcov : Finset.univ ⊆ insert v (N ∪ S) := fun w _ ↦ by
      by_cases hwv : w = v
      · exact hwv ▸ Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_union.mpr ?_)
        by_cases hadj : G.Adj v w
        · exact Or.inl ((G.mem_neighborFinset v w).mpr hadj)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwv, hadj⟩)
    have hN_card : 5 ≤ #N := by
      have h9 : 9 ≤ #(insert v (N ∪ S)) := by simpa using Finset.card_le_card hcov
      have h9' : #(insert v (N ∪ S)) ≤ #N + #S + 1 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) 1)
      omega
    let H : SimpleGraph N := G.induce (N : Set (Fin 9))
    have hH_ind : H.IndepSetFree 3 := hind.induce (N : Set (Fin 9))
    have hH_clq3 : H.CliqueFree 3 := fun T hT ↦ by
      have hv_not : v ∉ T.map ⟨Subtype.val, Subtype.val_injective⟩ := by
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists]
        rintro ⟨w, hw, _, rfl⟩
        exact G.loopless.irrefl v ((G.mem_neighborFinset v v).mp hw)
      refine hnoK4 (Finset.cons v (T.map ⟨Subtype.val, Subtype.val_injective⟩) hv_not) ⟨?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.coe_cons, Set.mem_insert_iff, Finset.coe_map,
          Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe, Subtype.exists] at ha hb
        rcases ha with rfl | ⟨a', ha', haT, rfl⟩
        · rcases hb with rfl | ⟨b', hb', _, rfl⟩
          · exact absurd rfl hab
          · exact (G.mem_neighborFinset v b').mp hb'
        · rcases hb with rfl | ⟨b', hb', hbT, rfl⟩
          · exact ((G.mem_neighborFinset v a').mp ha').symm
          · exact hT.isClique haT hbT (fun h ↦ hab (congrArg Subtype.val h))
      · rw [Finset.card_cons, Finset.card_map, hT.card_eq]
    have hH_deg_le : ∀ x : N, H.degree x ≤ 2 := fun x ↦ by
      by_contra! hgt
      have hind_N : H.IsIndepSet ((H.neighborFinset x : Finset N) : Set N) :=
        fun a ha b hb hab hadj ↦ by
          rw [Finset.mem_coe, H.mem_neighborFinset] at ha hb
          exact not_cliqueFree_three ha.ne hb.ne hab ha hb hadj hH_clq3
      rw [← H.card_neighborFinset_eq_degree] at hgt
      obtain ⟨U, hUN, hUcard⟩ :=
        Finset.exists_subset_card_eq (by omega : 3 ≤ #(H.neighborFinset x))
      exact hH_ind U ⟨hind_N.mono (Finset.coe_subset.mpr hUN), hUcard⟩
    have hex_deg2 : ∃ u : N, 2 ≤ H.degree u := by
      by_contra! hle1
      have hcardN : 5 ≤ Fintype.card N := by simpa using hN_card
      obtain ⟨x⟩ : Nonempty N := Fintype.card_pos_iff.mp (by omega)
      let U₁ := insert x (H.neighborFinset x)
      have hU₁ : #U₁ ≤ 2 := (Finset.card_insert_le _ _).trans (by
        rw [H.card_neighborFinset_eq_degree]; have := hle1 x; omega)
      obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (by rw [Finset.card_univ]; omega : #U₁ < #(Finset.univ : Finset N))
      let U₂ := insert y (H.neighborFinset y)
      have hU₂ : #U₂ ≤ 2 := (Finset.card_insert_le _ _).trans (by
        rw [H.card_neighborFinset_eq_degree]; have := hle1 y; omega)
      have hlt2 : #(U₁ ∪ U₂) < #(Finset.univ : Finset N) :=
        (Finset.card_union_le _ _).trans_lt (by rw [Finset.card_univ]; omega)
      obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
      exact not_indepSetFree_three
        (fun h ↦ hy (by dsimp [U₁]; rw [h]; exact Finset.mem_insert_self _ _))
        (fun h ↦ hz (Finset.mem_union_left _
          (by dsimp [U₁]; rw [h]; exact Finset.mem_insert_self _ _)))
        (fun h ↦ hz (Finset.mem_union_right _
          (by dsimp [U₂]; rw [h]; exact Finset.mem_insert_self _ _)))
        (fun h ↦ hy (Finset.mem_insert_of_mem ((H.mem_neighborFinset x y).mpr h)))
        (fun h ↦ hz (Finset.mem_union_left _
          (Finset.mem_insert_of_mem ((H.mem_neighborFinset x z).mpr h))))
        (fun h ↦ hz (Finset.mem_union_right _
          (Finset.mem_insert_of_mem ((H.mem_neighborFinset y z).mpr h))))
        hH_ind
    obtain ⟨u, hu⟩ := hex_deg2
    rw [← H.card_neighborFinset_eq_degree] at hu
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #(H.neighborFinset u))
    rw [H.mem_neighborFinset] at ha hb
    have hnab : ¬ H.Adj a b := fun hadj ↦ not_cliqueFree_three ha.ne hb.ne hab ha hb hadj hH_clq3
    have hcardN : Fintype.card N = #N := Fintype.card_coe N
    have hlt3 : #({u, a, b} : Finset N) < #(Finset.univ : Finset N) := by
      have h3 : #({u, a, b} : Finset N) ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
      rw [Finset.card_univ, hcardN]; omega
    obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt3
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    have hca_or_hcb : H.Adj c a ∨ H.Adj c b := by
      by_contra! hnot
      exact not_indepSetFree_three hc.2.1 hc.2.2 hab hnot.1 hnot.2 hnab hH_ind
    have hfive_of : ∀ {p q : N}, p ≠ q → p ≠ u → p ≠ c → q ≠ u → q ≠ c →
        H.Adj c p → H.Adj u p → H.Adj u q → False := by
      intro p q hpq hpu hpc hqu hqc hcp hup huq
      have hvc : G.Adj v c.1 := (G.mem_neighborFinset v c.1).mp c.2
      have hvq : G.Adj v q.1 := (G.mem_neighborFinset v q.1).mp q.2
      have hv_not_N : v ∉ N := fun hvN ↦ G.loopless.irrefl v ((G.mem_neighborFinset v v).mp hvN)
      have hcp' : G.Adj c.1 p.1 := hcp
      have hup' : G.Adj u.1 p.1 := hup
      have huq' : G.Adj u.1 q.1 := huq
      let P : G.Walk c.1 q.1 := Walk.cons hcp' (Walk.cons hup'.symm (Walk.cons huq' Walk.nil))
      have hP_path : P.IsPath := by
        rw [Walk.isPath_def]
        exact (by simp [hpc.symm, hc.1, hqc.symm, hpu, hpq, hqu.symm] :
          ([c, p, u, q] : List N).Nodup).map Subtype.val_injective
      have hvP : v ∉ P.support := by
        change v ∉ [c.1, p.1, u.1, q.1]
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun h ↦ hv_not_N (h ▸ c.2), fun h ↦ hv_not_N (h ▸ p.2),
          fun h ↦ hv_not_N (h ▸ u.2), fun h ↦ hv_not_N (h ▸ q.2)⟩
      exact cycleGraph_contradiction_of_chord_path (by omega) hcyc hP_path hvP hvc hvq
        (fun h ↦ hqc (Subtype.ext h)) rfl
    rcases hca_or_hcb with hca | hcb
    · exact hfive_of hab ha.ne.symm (Ne.symm hc.2.1) hb.ne.symm (Ne.symm hc.2.2) hca ha hb
    · exact hfive_of hab.symm hb.ne.symm (Ne.symm hc.2.2) ha.ne.symm (Ne.symm hc.2.1) hcb hb ha

/-- Exact Ramsey number $r(C_n, K_3) = 2n - 1$ for all $n \ge 5$. -/
theorem edgeRamseyNumber₂_cycleGraph_top_three {n : ℕ} (hn : 5 ≤ n) :
    edgeRamseyNumber₂ (cycleGraph n) (⊤ : SimpleGraph (Fin 3)) = 2 * n - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  induction m with
  | zero => exact edgeRamseyNumber₂_cycleGraph_five_top_three
  | succ m ih =>
    have hIH := ih (by omega)
    refine le_antisymm ?_ (two_mul_sub_one_le_edgeRamseyNumber₂_cycleGraph_top_three (by omega))
    rw [edgeRamseyNumber₂_le_iff_forall_isContained_or_compl]
    intro G
    classical
    by_contra! hboth
    have hcyc : (cycleGraph (m + 6)).Free G := fun ⟨f⟩ ↦ hboth.1.false f
    have hind : G.IndepSetFree 3 := fun S hS ↦
      let ⟨f⟩ := (top_isContained_compl_iff_exists_isNIndepSet G 3).mpr ⟨S, hS⟩
      hboth.2.false f
    have hcard_le : edgeRamseyNumber₂ (cycleGraph (m + 5)) (⊤ : SimpleGraph (Fin 3)) ≤
        Nat.card (Fin (2 * (m + 6) - 1)) := by
      rw [hIH, Nat.card_fin]; omega
    rcases isContained_or_exists_isNIndepSet_of_edgeRamseyNumber₂_le (G := G) hcard_le with
      ⟨⟨f⟩⟩ | ⟨S, hS⟩
    · let X : Finset (Fin (2 * (m + 6) - 1)) := Finset.univ.image f
      let Y : Finset (Fin (2 * (m + 6) - 1)) := Xᶜ
      have hfinj : Function.Injective (f : Fin (m + 5) → _) := f.injective
      have hXcard : #X = m + 5 := by
        dsimp [X]
        rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
      have hYcard : #Y = m + 6 := by
        simp [Y, Finset.card_compl, hXcard, Fintype.card_fin]; omega
      have hnotClq : ¬ G.IsClique (Y : Set (Fin (2 * (m + 6) - 1))) := fun hclq ↦
        let ⟨g⟩ := copy_cycleGraph_of_isNClique ⟨hclq, hYcard⟩
        hcyc ⟨g⟩
      simp only [SimpleGraph.IsClique, Set.Pairwise, Finset.mem_coe, not_forall] at hnotClq
      rcases hnotClq with ⟨y₁, hy₁Y, y₂, hy₂Y, hy₁₂, hnadj⟩
      have hy₁_not : y₁ ∉ Set.range f := fun ⟨i, hi⟩ ↦
        (Finset.mem_compl.mp hy₁Y) (hi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have hy₂_not : y₂ ∉ Set.range f := fun ⟨i, hi⟩ ↦
        (Finset.mem_compl.mp hy₂Y) (hi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have hdeg1 : #(Finset.univ.filter fun i : Fin (m + 5) ↦ G.Adj y₁ (f i)) ≤ 1 :=
        Nat.lt_succ_iff.mp (by
          convert lemma5d_repaired (n := m + 6) (m := 3) (by omega) hcyc f hind hy₁_not
          omega)
      have hdeg2 : #(Finset.univ.filter fun i : Fin (m + 5) ↦ G.Adj y₂ (f i)) ≤ 1 :=
        Nat.lt_succ_iff.mp (by
          convert lemma5d_repaired (n := m + 6) (m := 3) (by omega) hcyc f hind hy₂_not
          omega)
      obtain ⟨i, -, hi₁, hi₂⟩ := exists_mem_not_or_of_card_filter_le_one hdeg1 hdeg2 (by simp)
      exact not_indepSetFree_three (fun h ↦ hy₁_not ⟨i, h⟩) (fun h ↦ hy₂_not ⟨i, h⟩)
        hy₁₂ (fun h ↦ hi₁ h.symm) (fun h ↦ hi₂ h.symm) hnadj hind
    · exact hind S hS

end CycleVsK3

end

end Papers.arxiv_1901_04802
