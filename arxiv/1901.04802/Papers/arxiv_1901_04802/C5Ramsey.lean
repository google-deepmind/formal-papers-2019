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
public import Papers.arxiv_1901_04802.Lemma5

/-!
# Ramsey Numbers $r(C_5, K_4) = 13$ and Spanning $2K_4 \cup K_3$ / $3K_4$ Decompositions

Formalizes the $(C_5, K_4)$-avoiding graph bounds, $K_4$-forcing, spanning decompositions, and
exact Ramsey number $r(C_5, K_4) = 13$ in Jayawardene (`arXiv:1901.04802`):

- Concrete critical families: `R11_cycleGraph_five_free`, `R11_indepSetFree_four`,
  `R12_cycleGraph_five_free`, `R12_indepSetFree_four`.
- $K_4$-forcing and partitions: `exists_isNClique_four_of_c5_i3_free` ($N \ge 7$),
  `exists_isNClique_four_of_c5_i4_free_eleven` ($N = 11$),
  `exists_containsDisjointCliques_2K4K3_of_eleven`,
  `exists_containsDisjointCliques_3K4_of_twelve`.
- Exact Ramsey number: `edgeRamseyNumber₂_cycleGraph_five_top_four` ($r(C_5, K_4) = 13$).
- Figure 1 TikZ errata (`graphl23.tex`): $P_{11,15}$ (`R11Fig15`) has a $4$-independent set
  (`R11Fig15_not_indepSetFree_four`), and $P_{11,16}$ (`R11Fig16`) has $10 \ne 11$ vertices
  (`R11Fig16_order_ne_eleven`, `R11Fig16_not_iso_fin_eleven`).
-/

namespace Papers.arxiv_1901_04802

open SimpleGraph
open scoped Finset

public section

/-! ### 1. Fast $C_5$-Freeness Checker and Concrete Families `R11`, `R12` -/

private def isCycle5FreeBool {n : ℕ} (adj : Fin n → Fin n → Bool) : Bool :=
  !((List.finRange n).any fun a ↦
    let na := (List.finRange n).filter (adj a)
    na.any fun b ↦ ((List.finRange n).filter (adj b)).any fun c ↦ decide (c ≠ a) &&
      ((List.finRange n).filter (adj c)).any fun d ↦ decide (d ≠ a ∧ d ≠ b) &&
        na.any fun e ↦ decide (e ≠ b ∧ e ≠ c ∧ e ≠ d) && adj d e)

/-- No five vertices `v₀, v₁, v₂, v₃, v₄` in a `C_5`-free graph form a 5-cycle. -/
theorem not_c5 {V : Type*} {G : SimpleGraph V} (hcyc : (cycleGraph 5).Free G)
    {v₀ v₁ v₂ v₃ v₄ : V} (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h13 : v₁ ≠ v₃)
    (h14 : v₁ ≠ v₄) (h24 : v₂ ≠ v₄) (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂)
    (h23 : G.Adj v₂ v₃) (h34 : G.Adj v₃ v₄) (h40 : G.Adj v₄ v₀) : False := by
  let v : Fin 5 → V := ![v₀, v₁, v₂, v₃, v₄]
  have hv_inj : Function.Injective v := fun i j hij ↦ by
    have h04 := h40.ne'; have h12n := h12.ne; have h23n := h23.ne
    have h34n := h34.ne; have h01n := h01.ne
    fin_cases i <;> fin_cases j <;> (try rfl) <;> dsimp [v] at hij <;> (have := hij.symm; tauto)
  refine hcyc ⟨⟨⟨v, fun {i j} hij ↦ ?_⟩, hv_inj⟩⟩
  fin_cases i <;> fin_cases j <;> dsimp [v] <;>
    (first | exact absurd hij (by decide) | exact h01 | exact h01.symm | exact h12 |
      exact h12.symm | exact h23 | exact h23.symm | exact h34 | exact h34.symm |
      exact h40 | exact h40.symm)

private lemma cycleGraph_five_free_of_isCycle5FreeBool {n : ℕ} {G : SimpleGraph (Fin n)}
    {adj : Fin n → Fin n → Bool} (hadj : ∀ i j, G.Adj i j → adj i j = true)
    (hchk : isCycle5FreeBool adj = true) : (cycleGraph 5).Free G := by
  rintro ⟨f⟩
  have hfalse : isCycle5FreeBool adj = false := by
    simp only [isCycle5FreeBool, Bool.not_eq_false', List.any_eq_true, List.mem_filter,
      List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
    have ha : ∀ a b : Fin 5, (cycleGraph 5).Adj a b → adj (f a) (f b) = true :=
      fun _ _ h ↦ hadj _ _ (f.toHom.map_rel h)
    have hn : ∀ a b : Fin 5, a ≠ b → f a ≠ f b := fun _ _ h ↦ f.injective.ne h
    exact ⟨f 0, f 1, ha 0 1 (by decide), f 2, ha 1 2 (by decide), hn 2 0 (by decide), f 3,
      ha 2 3 (by decide), ⟨hn 3 0 (by decide), hn 3 1 (by decide)⟩, f 4, ha 0 4 (by decide),
      ⟨hn 4 1 (by decide), hn 4 2 (by decide), hn 4 3 (by decide)⟩, ha 3 4 (by decide)⟩
  exact Bool.false_ne_true (hfalse.symm.trans hchk)

private lemma indepSetFree_four_of_div4 {n : ℕ} (hn : n ≤ 12) {G : SimpleGraph (Fin n)}
    (h : ∀ i j : Fin n, i ≠ j → i.val / 4 = j.val / 4 → G.Adj i j) : G.IndepSetFree 4 := by
  intro S hS
  obtain ⟨x, hx, y, hy, hxy, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (f := fun i : Fin n ↦ (⟨i.val / 4, by omega⟩ : Fin 3))
    (by rw [Finset.card_univ, Fintype.card_fin, hS.card_eq]; omega) (fun _ _ ↦ Finset.mem_univ _)
  exact hS.isIndepSet hx hy hxy (h x y hxy (congrArg Fin.val heq))

/-- Every graph `R11 k` (`k : Fin 19`) avoids `cycleGraph 5`. -/
theorem R11_cycleGraph_five_free : ∀ k : Fin 19, (cycleGraph 5).Free (R11 k) :=
  have hall : (List.finRange 19).all (fun k ↦
      isCycle5FreeBool (@listAdjBool 11 (baseEdges2K4K3 ++ crossEdgesR11 k))) = true := by decide
  fun k ↦ cycleGraph_five_free_of_isCycle5FreeBool (fun _ _ h ↦ h)
    (List.all_eq_true.mp hall k (List.mem_finRange k))

/-- Every graph `R11 k` (`k : Fin 19`) has no independent set of size 4. -/
theorem R11_indepSetFree_four : ∀ k : Fin 19, (R11 k).IndepSetFree 4 :=
  have hb : ∀ i j : Fin 11, i ≠ j ∧ i.val / 4 = j.val / 4 →
      (i.val, j.val) ∈ baseEdges2K4K3 ∨ (j.val, i.val) ∈ baseEdges2K4K3 := by decide
  fun k ↦ indepSetFree_four_of_div4 (by omega) fun i j hij hd ↦ R11_adj.mpr ⟨hij,
    (hb i j ⟨hij, hd⟩).elim (Or.inl ∘ List.mem_append_left _) (Or.inr ∘ List.mem_append_left _)⟩

/-- Every graph `R12 k` (`k : Fin 6`) avoids `cycleGraph 5`. -/
theorem R12_cycleGraph_five_free : ∀ k : Fin 6, (cycleGraph 5).Free (R12 k) :=
  have hall : (List.finRange 6).all (fun k ↦
      isCycle5FreeBool (@listAdjBool 12 (baseEdges3K4 ++ crossEdgesR12 k))) = true := by decide
  fun k ↦ cycleGraph_five_free_of_isCycle5FreeBool (fun _ _ h ↦ h)
    (List.all_eq_true.mp hall k (List.mem_finRange k))

/-- Every graph `R12 k` (`k : Fin 6`) has no independent set of size 4. -/
theorem R12_indepSetFree_four : ∀ k : Fin 6, (R12 k).IndepSetFree 4 :=
  have hb : ∀ i j : Fin 12, i ≠ j ∧ i.val / 4 = j.val / 4 →
      (i.val, j.val) ∈ baseEdges3K4 ∨ (j.val, i.val) ∈ baseEdges3K4 := by decide
  fun k ↦ indepSetFree_four_of_div4 (by omega) fun i j hij hd ↦ R12_adj.mpr ⟨hij,
    (hb i j ⟨hij, hd⟩).elim (Or.inl ∘ List.mem_append_left _) (Or.inr ∘ List.mem_append_left _)⟩

/-- The faulty TikZ panel `R11Fig15` from Figure 1 contains the 4-independent set
`{0, 5, 7, 10}`. -/
theorem R11Fig15_not_indepSetFree_four : ¬ R11Fig15.IndepSetFree 4 := fun h ↦
  h {0, 5, 7, 10} ⟨fun a ha b hb _ hadj ↦ by
    rw [R11Fig15_adj] at hadj
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      exact absurd hadj (by decide), by decide⟩

/-- The faulty TikZ panel `R11Fig16` from Figure 1 has order `10 ≠ 11`. -/
theorem R11Fig16_order_ne_eleven : Fintype.card (Fin 10) ≠ 11 := by simp

/-- The faulty TikZ panel `R11Fig16` is not isomorphic to any graph on `Fin 11`. -/
theorem R11Fig16_not_iso_fin_eleven (H : SimpleGraph (Fin 11)) :
    ¬ Nonempty (R11Fig16 ≃g H) := fun ⟨e⟩ ↦ by
  have hc := Fintype.card_congr e.toEquiv; simp at hc

/-! ### 2. Small Forbidden-Subgraph and $K_4$-Forcing Helpers -/

private lemma card_coe_eq {α : Type*} (s : Finset α) : Fintype.card (s : Set α) = #s := by simp

private lemma map_isNClique {V : Type*} {G : SimpleGraph V} {S : Set V} {n : ℕ}
    {K : Finset S} (hK : (G.induce S).IsNClique n K) :
    G.IsNClique n (K.map ⟨Subtype.val, Subtype.val_injective⟩) :=
  ⟨fun _ ha _ hb hab ↦ by
    rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
    rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
    exact hK.isClique ha' hb' (fun h ↦ hab (congrArg Subtype.val h)), by simp [hK.card_eq]⟩

private lemma not_indep3 {V : Type*} {G : SimpleGraph V} {x y z : V} (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) (nxy : ¬ G.Adj x y) (nxz : ¬ G.Adj x z) (nyz : ¬ G.Adj y z)
    (hind : G.IndepSetFree 3) : False := by
  classical
  refine hind {x, y, z} ⟨fun a ha b hb hab hadj ↦ ?_, by simp [hxy, hxz, hyz]⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first
    | exact hab rfl
    | exact nxy hadj | exact nxy hadj.symm
    | exact nxz hadj | exact nxz hadj.symm
    | exact nyz hadj | exact nyz hadj.symm

private lemma not_indep4 {V : Type*} {G : SimpleGraph V} {w x y z : V} (hwx : w ≠ x)
    (hwy : w ≠ y) (hwz : w ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (nwx : ¬ G.Adj w x) (nwy : ¬ G.Adj w y) (nwz : ¬ G.Adj w z) (nxy : ¬ G.Adj x y)
    (nxz : ¬ G.Adj x z) (nyz : ¬ G.Adj y z) (hind : G.IndepSetFree 4) : False := by
  classical
  refine hind {w, x, y, z} ⟨fun a ha b hb hab hadj ↦ ?_, by simp [hwx, hwy, hwz, hxy, hxz, hyz]⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    first
    | exact hab rfl
    | exact nwx hadj | exact nwx hadj.symm
    | exact nwy hadj | exact nwy hadj.symm
    | exact nwz hadj | exact nwz hadj.symm
    | exact nxy hadj | exact nxy hadj.symm
    | exact nxz hadj | exact nxz hadj.symm
    | exact nyz hadj | exact nyz hadj.symm

private lemma not_clique3 {V : Type*} {G : SimpleGraph V} {x y z : V} (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) (axy : G.Adj x y) (axz : G.Adj x z) (ayz : G.Adj y z)
    (hno : ∀ K : Finset V, ¬ G.IsNClique 3 K) : False := by
  classical
  refine hno {x, y, z} ⟨fun a ha b hb hab ↦ ?_, by simp [hxy, hxz, hyz]⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hab
    | exact axy | exact axy.symm
    | exact axz | exact axz.symm
    | exact ayz | exact ayz.symm

private lemma not_indep_cons_subtype {V : Type*} {G : SimpleGraph V} {S : Set V} {k : ℕ}
    (hind : G.IndepSetFree (k + 1)) {T : Finset S} (hT : (G.induce S).IsNIndepSet k T)
    {v : V} (hvS : v ∉ S) (hvT : ∀ x ∈ T, ¬ G.Adj v x.1) : False := by
  classical
  refine hind (Finset.cons v (T.map ⟨Subtype.val, Subtype.val_injective⟩) fun h ↦ by
      rcases Finset.mem_map.mp h with ⟨x, _, rfl⟩; exact hvS x.2)
    ⟨fun a ha b hb hab ↦ ?_, by rw [Finset.card_cons, Finset.card_map, hT.card_eq]⟩
  simp only [Finset.coe_cons, Set.mem_insert_iff, Finset.coe_map, Function.Embedding.coeFn_mk,
    Set.mem_image, Finset.mem_coe, Subtype.exists] at ha hb
  rcases ha with rfl | ⟨a', ha', haT, rfl⟩ <;> rcases hb with rfl | ⟨b', hb', hbT, rfl⟩
  exacts [absurd rfl hab, hvT ⟨b', hb'⟩ hbT, fun h ↦ hvT ⟨a', ha'⟩ haT h.symm,
    hT.isIndepSet haT hbT (fun h ↦ hab (congrArg Subtype.val h))]

private lemma adj_eq_of_deg_one {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {p q : V} (hpq : H.Adj p q) (hd : H.degree p = 1) {r : V} (hpr : H.Adj p r) : r = q :=
  Finset.mem_singleton.mp ((Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr ((H.mem_neighborFinset p q).mpr hpq))
    (by rw [H.card_neighborFinset_eq_degree, hd, Finset.card_singleton])) ▸
    (H.mem_neighborFinset p r).mpr hpr)

private noncomputable def nonNbrs {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    Finset V := by classical exact Finset.univ.filter fun w ↦ w ≠ v ∧ ¬ G.Adj v w

private lemma mem_nonNbrs {V : Type*} [Fintype V] {G : SimpleGraph V} {v w : V} :
    w ∈ nonNbrs G v ↔ w ≠ v ∧ ¬ G.Adj v w := by classical simp [nonNbrs]

private lemma nonNbrs_isClique {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hind : G.IndepSetFree 3) (v : V) : G.IsClique (nonNbrs G v : Set V) := fun _ hx _ hy hxy ↦ by
  rw [Finset.mem_coe, mem_nonNbrs] at hx hy
  by_contra hn; exact not_indep3 hx.1.symm hy.1.symm hxy hx.2 hy.2 hn hind

private lemma card_partition_vertex {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : Fintype.card V = 1 + G.degree v + #(nonNbrs G v) := by
  classical
  have hv : v ∉ G.neighborFinset v ∪ nonNbrs G v := by simp [G.mem_neighborFinset, mem_nonNbrs]
  have hdisj : Disjoint (G.neighborFinset v) (nonNbrs G v) := Finset.disjoint_left.mpr fun _ hwN
    hwS ↦ (mem_nonNbrs.mp hwS).2 ((G.mem_neighborFinset v _).mp hwN)
  have huniv : insert v (G.neighborFinset v ∪ nonNbrs G v) = Finset.univ := by
    ext w; simp only [Finset.mem_insert, Finset.mem_union, G.mem_neighborFinset, mem_nonNbrs,
      Finset.mem_univ, iff_true]; tauto
  rw [← Finset.card_univ, ← huniv, Finset.card_insert_of_notMem hv,
    Finset.card_union_of_disjoint hdisj, G.card_neighborFinset_eq_degree]; omega

private lemma induce_nonNbrs_indepSetFree_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hind : G.IndepSetFree 4) (v : V) : (G.induce (nonNbrs G v : Set V)).IndepSetFree 3 :=
  fun _ hT ↦ not_indep_cons_subtype hind hT (fun h ↦ (mem_nonNbrs.mp h).1 rfl)
    fun x _ ↦ (mem_nonNbrs.mp x.2).2

private lemma induce_nhbd_cliqueFree_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hnoK4 : ∀ K : Finset V, ¬ G.IsNClique 4 K) (v : V) :
    ∀ T : Finset (G.neighborFinset v),
      ¬ (G.induce (G.neighborFinset v : Set V)).IsNClique 3 T := fun T hT ↦ by
  refine hnoK4 (Finset.cons v (T.map ⟨Subtype.val, Subtype.val_injective⟩) fun h ↦ by
      rcases Finset.mem_map.mp h with ⟨w, _, hw⟩
      exact G.ne_of_adj ((G.mem_neighborFinset v w.1).mp w.2) hw.symm)
    ⟨fun a ha b hb hab ↦ ?_, by simp [hT.card_eq]⟩
  simp only [Finset.coe_cons, Set.mem_insert_iff, Finset.coe_map, Function.Embedding.coeFn_mk,
    Set.mem_image, Finset.mem_coe, Subtype.exists] at ha hb
  rcases ha with ha | ⟨a', ha', haT, rfl⟩ <;> rcases hb with hb | ⟨b', hb', hbT, rfl⟩
  exacts [absurd (ha.trans hb.symm) hab, by rw [ha]; exact (G.mem_neighborFinset v b').mp hb',
    by rw [hb]; exact ((G.mem_neighborFinset v a').mp ha').symm,
    hT.isClique haT hbT (fun h ↦ hab (congrArg Subtype.val h))]

private lemma degree_le_card_add_inter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v z : V) {T : Finset V}
    (hT : ∀ u, G.Adj z u → ¬ G.Adj v u → u ∈ T) :
    G.degree z ≤ #T + #(G.neighborFinset v ∩ G.neighborFinset z) := by
  have hsub : G.neighborFinset z ⊆ T ∪ (G.neighborFinset v ∩ G.neighborFinset z) := fun u hu ↦ by
    rw [G.mem_neighborFinset] at hu
    by_cases huv : G.Adj v u
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset v u).mpr huv, (G.mem_neighborFinset z u).mpr hu⟩)
    · exact Finset.mem_union_left _ (hT u hu huv)
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rwa [G.card_neighborFinset_eq_degree] at hc

private lemma c5_of_nonNbrs_inter {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcyc : (cycleGraph 5).Free G) (v : V) {x y : V}
    (hx : x ∈ nonNbrs G v) (hy : y ∈ nonNbrs G v) (hxy : G.Adj x y)
    (hx2 : 2 ≤ #(G.neighborFinset v ∩ G.neighborFinset x))
    (hy1 : 1 ≤ #(G.neighborFinset v ∩ G.neighborFinset y)) : False := by
  obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp hy1
  have hpe := Finset.pred_card_le_card_erase (s := G.neighborFinset v ∩ G.neighborFinset x)
    (a := u₂)
  obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp
    (by omega : 0 < #((G.neighborFinset v ∩ G.neighborFinset x).erase u₂))
  have hu₁' := Finset.mem_inter.mp (Finset.mem_erase.mp hu₁).2
  have hu₂' := Finset.mem_inter.mp hu₂
  have hxS := mem_nonNbrs.mp hx; have hyS := mem_nonNbrs.mp hy
  exact not_c5 hcyc hxS.1 (fun h ↦ hxS.2 (h ▸ (G.mem_neighborFinset v u₂).mp hu₂'.1))
    (Finset.mem_erase.mp hu₁).1
    (fun h ↦ hyS.2 (by rw [← h]; exact (G.mem_neighborFinset v u₁).mp hu₁'.1)) hyS.1.symm
    ((G.mem_neighborFinset x u₁).mp hu₁'.2) ((G.mem_neighborFinset v u₁).mp hu₁'.1).symm
    ((G.mem_neighborFinset v u₂).mp hu₂'.1) ((G.mem_neighborFinset y u₂).mp hu₂'.2).symm hxy.symm

private lemma induce_c5_i3_free_of_compl_k4 {V : Type*} {G : SimpleGraph V}
    (hcyc : (cycleGraph 5).Free G) (hind : G.IndepSetFree 4) {A : Finset V}
    (hA : G.IsNClique 4 A) :
    (cycleGraph 5).Free (G.induce (Aᶜ : Set V)) ∧ (G.induce (Aᶜ : Set V)).IndepSetFree 3 := by
  classical
  refine ⟨fun ⟨f⟩ ↦ hcyc ⟨(Copy.induce G (Aᶜ : Set V)).comp f⟩, fun S hS ↦ ?_⟩
  let S' : Finset V := S.map ⟨Subtype.val, Subtype.val_injective⟩
  have hlt : #(A.filter fun a ↦ ∃ x ∈ S', G.Adj x a) < #A := by
    have hsub : (A.filter fun a ↦ ∃ x ∈ S', G.Adj x a) ⊆
        S'.biUnion fun x ↦ A.filter (G.Adj x ·) := fun a ha ↦ by
      rcases Finset.mem_filter.mp ha with ⟨haA, x, hx, hxa⟩
      exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨haA, hxa⟩⟩
    have h2 : ∑ x ∈ S', #(A.filter (G.Adj x ·)) ≤ ∑ _x ∈ S', 1 := Finset.sum_le_sum fun x hx ↦
      remark1_single hcyc hA (by rcases Finset.mem_map.mp hx with ⟨x', _, rfl⟩; exact x'.2)
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h2
    have hS'c : #S' = 3 := by simp [S', hS.card_eq]
    have := (Finset.card_le_card hsub).trans Finset.card_biUnion_le; rw [hA.card_eq]; omega
  obtain ⟨a, haA, haF⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_filter, haA, true_and, not_exists, not_and] at haF
  exact not_indep_cons_subtype hind hS (fun h ↦ h haA) fun x hx hax ↦
    haF x.1 (Finset.mem_map.mpr ⟨x, hx, rfl⟩) hax.symm

private lemma deg_le_two_of_i3_k3_free {U : Type*} [Fintype U] {H : SimpleGraph U}
    [DecidableRel H.Adj] (hind : H.IndepSetFree 3) (hnoK3 : ∀ T : Finset U, ¬ H.IsNClique 3 T)
    (u : U) : H.degree u ≤ 2 := by
  by_contra! h3; rw [← H.card_neighborFinset_eq_degree] at h3
  obtain ⟨T, hTN, hT⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ #(H.neighborFinset u))
  exact hind T ⟨fun a ha b hb hab hadj ↦ not_clique3 ((H.mem_neighborFinset u a).mp (hTN ha)).ne
    ((H.mem_neighborFinset u b).mp (hTN hb)).ne hab
    ((H.mem_neighborFinset u a).mp (hTN ha)) ((H.mem_neighborFinset u b).mp (hTN hb))
    hadj hnoK3, hT⟩

private lemma k3_i3_free_card_le_four_of_c5_free {U : Type*} [Fintype U] {H : SimpleGraph U}
    (hcyc : (cycleGraph 5).Free H) (hind : H.IndepSetFree 3)
    (hnoK3 : ∀ T : Finset U, ¬ H.IsNClique 3 T) : Fintype.card U ≤ 4 := by
  classical
  by_contra! hgt
  have hnon_le : ∀ u : U, #(nonNbrs H u) ≤ 2 := fun u ↦ by
    by_contra! h3
    obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ #(nonNbrs H u))
    exact hnoK3 T ⟨fun _ ha _ hb hab ↦ nonNbrs_isClique hind u (hTS ha) (hTS hb) hab, hT⟩
  have hdeg2 : ∀ u : U, H.degree u = 2 := fun u ↦ by
    have := deg_le_two_of_i3_k3_free hind hnoK3 u
    have := card_partition_vertex H u; have := hnon_le u; omega
  obtain ⟨u₀⟩ : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u₁, u₄, hu₁₄, hN_eq⟩ := Finset.card_eq_two.mp
    (by rw [H.card_neighborFinset_eq_degree, hdeg2 u₀])
  have hu₀₁ := (H.mem_neighborFinset u₀ u₁).mp (by rw [hN_eq]; simp)
  have hu₀₄ := (H.mem_neighborFinset u₀ u₄).mp (by rw [hN_eq]; simp)
  have hn₁₄ : ¬ H.Adj u₁ u₄ := fun h ↦ not_clique3 hu₀₁.ne hu₀₄.ne hu₁₄ hu₀₁ hu₀₄ h hnoK3
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp (by
    rw [Finset.card_erase_of_mem ((H.mem_neighborFinset u₁ u₀).mpr hu₀₁.symm),
      H.card_neighborFinset_eq_degree, hdeg2 u₁] : #((H.neighborFinset u₁).erase u₀) = 1)
  have hx' := Finset.mem_erase.mp (hx_eq ▸ Finset.mem_singleton_self x)
  have h1x := (H.mem_neighborFinset u₁ x).mp hx'.2
  have hxS : x ∈ nonNbrs H u₀ := mem_nonNbrs.mpr ⟨hx'.1, fun h ↦ by
    have hm := (H.mem_neighborFinset u₀ x).mpr h
    rw [hN_eq, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl; exacts [h1x.ne rfl, hn₁₄ h1x]⟩
  have hS0_c : #(nonNbrs H u₀) = 2 := by
    have := card_partition_vertex H u₀; have := hnon_le u₀; have := hdeg2 u₀; omega
  obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_erase_of_mem hxS, hS0_c] : #((nonNbrs H u₀).erase x) = 1)
  have hy' := Finset.mem_erase.mp (hy_eq ▸ Finset.mem_singleton_self y)
  have hyS0 := mem_nonNbrs.mp hy'.2
  have hS0 : nonNbrs H u₀ = {x, y} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨hxS, Finset.singleton_subset_iff.mpr hy'.2⟩)
    (by rw [hS0_c, Finset.card_pair hy'.1.symm])).symm
  have hn1y : ¬ H.Adj u₁ y := fun hy1 ↦ by
    have h3 : #({u₀, x, y} : Finset U) ≤ #(H.neighborFinset u₁) := Finset.card_le_card fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> rw [H.mem_neighborFinset]; exacts [hu₀₁.symm, h1x, hy1]
    rw [Finset.card_insert_of_notMem (by simp [hx'.1.symm, hyS0.1.symm]),
      Finset.card_pair hy'.1.symm, H.card_neighborFinset_eq_degree, hdeg2 u₁] at h3; omega
  have hxy := nonNbrs_isClique hind u₀ hxS hy'.2 hy'.1.symm
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem ((H.mem_neighborFinset y x).mpr hxy.symm),
      H.card_neighborFinset_eq_degree, hdeg2 y]; omega : 0 < #((H.neighborFinset y).erase x))
  have hwx := (Finset.mem_erase.mp hw).1
  have hyw := (H.mem_neighborFinset y w).mp (Finset.mem_erase.mp hw).2
  have hwu4 : w = u₄ := by
    by_cases hwN : H.Adj u₀ w
    · exact ((H.mem_neighborFinset u₀ w).mpr hwN |> fun hm ↦ by
        rw [hN_eq, Finset.mem_insert, Finset.mem_singleton] at hm
        exact hm.resolve_left fun h ↦ hn1y (h ▸ hyw.symm))
    · have hwS := mem_nonNbrs.mpr ⟨fun h : w = u₀ ↦ hyS0.2 (h ▸ hyw.symm), hwN⟩
      rw [hS0, Finset.mem_insert, Finset.mem_singleton] at hwS
      exact False.elim (hwS.elim hwx hyw.ne')
  exact not_c5 hcyc hx'.1.symm hyS0.1.symm (fun h ↦ hyS0.2 (h ▸ hu₀₁)) hu₁₄
    (fun h ↦ (mem_nonNbrs.mp hxS).2 (h ▸ hu₀₄)) hu₀₁ h1x hxy (hwu4 ▸ hyw) hu₀₄.symm

/-- Every `(C_5, I_3)`-free graph on at least 7 vertices contains a `K_4`. -/
theorem exists_isNClique_four_of_c5_i3_free {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : 7 ≤ Fintype.card V) (hcyc : (cycleGraph 5).Free G) (hind : G.IndepSetFree 3) :
    ∃ K : Finset V, G.IsNClique 4 K := by
  classical
  have hlt9 : Fintype.card V < 9 := by
    have hlt := lt_edgeRamseyNumber₂_of_cycleGraph_free_indepSetFree hcyc hind
    rwa [edgeRamseyNumber₂_cycleGraph_five_top_three, Nat.card_eq_fintype_card] at hlt
  by_contra! hnoK4
  have hdeg_le : ∀ w : V, G.degree w ≤ 4 := fun w ↦ by
    have h := k3_i3_free_card_le_four_of_c5_free (H := G.induce (G.neighborFinset w : Set V))
      (fun ⟨f⟩ ↦ hcyc ⟨(Copy.induce G _).comp f⟩) (hind.induce _)
      (induce_nhbd_cliqueFree_three hnoK4 w)
    rwa [card_coe_eq, G.card_neighborFinset_eq_degree] at h
  have hdeg_ge : ∀ w : V, Fintype.card V - 4 ≤ G.degree w := fun w ↦ by
    have hS_le : #(nonNbrs G w) ≤ 3 := by
      by_contra! h4
      obtain ⟨K, hKS, hK⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ #(nonNbrs G w))
      exact hnoK4 K ⟨fun _ ha _ hb hab ↦ nonNbrs_isClique hind w (hKS ha) (hKS hb) hab, hK⟩
    have := card_partition_vertex G w; omega
  obtain ⟨w, hw4⟩ : ∃ w : V, G.degree w = 4 := by
    rcases (by omega : Fintype.card V = 7 ∨ Fintype.card V = 8) with h7 | h8
    · by_contra! hne4
      have h3 : ∀ v : V, G.degree v = 3 := fun v ↦ by
        have := hdeg_le v; have := hdeg_ge v; have := hne4 v; omega
      have hsum := G.sum_degrees_eq_twice_card_edges
      simp only [h3, Finset.sum_const, Finset.card_univ, h7, smul_eq_mul] at hsum; omega
    · obtain ⟨w⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      exact ⟨w, by have := hdeg_le w; have := hdeg_ge w; omega⟩
  have hS_card : #(nonNbrs G w) = Fintype.card V - 5 := by
    have := card_partition_vertex G w; omega
  obtain ⟨x, hxS, y, hyS, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < #(nonNbrs G w))
  have hinter_ge : ∀ z ∈ nonNbrs G w, 2 ≤ #(G.neighborFinset w ∩ G.neighborFinset z) :=
    fun z hzS ↦ by
      have hc := degree_le_card_add_inter G w z (T := (nonNbrs G w).erase z) fun u hzu hwu ↦
        Finset.mem_erase.mpr
          ⟨hzu.ne', mem_nonNbrs.mpr ⟨fun h ↦ (mem_nonNbrs.mp hzS).2 (h ▸ hzu.symm), hwu⟩⟩
      rw [Finset.card_erase_of_mem hzS, hS_card] at hc; have := hdeg_ge z; omega
  exact c5_of_nonNbrs_inter hcyc w hxS hyS (nonNbrs_isClique hind w hxS hyS hxy)
    (hinter_ge x hxS) (by have := hinter_ge y hyS; omega)

private lemma no_both_deg_ge_two_in_nhbd {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcyc : (cycleGraph 5).Free G)
    (hnoK4 : ∀ K : Finset V, ¬ G.IsNClique 4 K) (v : V) :
    let H := G.induce (G.neighborFinset v : Set V)
    ∀ a b : G.neighborFinset v, H.Adj a b → H.degree a = 1 ∨ H.degree b = 1 := by
  classical
  intro H a b hab; have hnoK3 := induce_nhbd_cliqueFree_three hnoK4 v; by_contra! hnot
  have hpos : ∀ p q : G.neighborFinset v, H.Adj p q → H.degree p ≠ 1 →
      0 < #((H.neighborFinset p).erase q) := fun p q hpq hp1 ↦ by
    have hc := Finset.card_erase_add_one ((H.mem_neighborFinset p q).mpr hpq)
    rw [H.card_neighborFinset_eq_degree] at hc; omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (hpos a b hab hnot.1)
  obtain ⟨d, hd⟩ := Finset.card_pos.mp (hpos b a hab.symm hnot.2)
  have hcb := (Finset.mem_erase.mp hc).1; have hda := (Finset.mem_erase.mp hd).1
  have hac := (H.mem_neighborFinset a c).mp (Finset.mem_erase.mp hc).2
  have hbd := (H.mem_neighborFinset b d).mp (Finset.mem_erase.mp hd).2
  by_cases hcd : c = d
  · subst hcd; exact not_clique3 hab.ne hac.ne hcb.symm hab hac hbd hnoK3
  · exact not_c5 hcyc (G.ne_of_adj ((G.mem_neighborFinset v a.1).mp a.2))
      (G.ne_of_adj ((G.mem_neighborFinset v b.1).mp b.2)) (Subtype.val_injective.ne hcb)
      (Subtype.val_injective.ne hcd) (Subtype.val_injective.ne hda.symm)
      ((G.mem_neighborFinset v c.1).mp c.2) hac.symm hab hbd
      ((G.mem_neighborFinset v d.1).mp d.2).symm

private lemma degree_le_six_of_c5_i4_k4_free {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcyc : (cycleGraph 5).Free G) (hind : G.IndepSetFree 4)
    (hnoK4 : ∀ K : Finset V, ¬ G.IsNClique 4 K) (v : V) : G.degree v ≤ 6 := by
  classical
  let H := G.induce (G.neighborFinset v : Set V)
  have hH_ind : H.IndepSetFree 4 := hind.induce _
  have hH_noK3 := induce_nhbd_cliqueFree_three hnoK4 v
  have hedge := no_both_deg_ge_two_in_nhbd hcyc hnoK4 v
  by_cases h3 : ∃ a : G.neighborFinset v, 3 ≤ H.degree a
  · obtain ⟨a, ha3⟩ := h3; rw [← H.card_neighborFinset_eq_degree] at ha3
    obtain ⟨T, hTN, hT⟩ := Finset.exists_subset_card_eq ha3
    obtain ⟨b₁, b₂, b₃, h12, h13, h23, hT_eq⟩ := Finset.card_eq_three.mp hT
    have ha1 := (H.mem_neighborFinset a b₁).mp (hTN (hT_eq ▸ by simp))
    have ha2 := (H.mem_neighborFinset a b₂).mp (hTN (hT_eq ▸ by simp))
    have ha3' := (H.mem_neighborFinset a b₃).mp (hTN (hT_eq ▸ by simp))
    have hdeg_a : H.degree a ≠ 1 := by
      rw [← H.card_neighborFinset_eq_degree]; have := Finset.card_le_card hTN; omega
    have hb_only : ∀ {b}, H.Adj a b → ∀ w, H.Adj b w → w = a := fun {b} hab w hbw ↦
      adj_eq_of_deg_one hab.symm ((hedge a b hab).resolve_left hdeg_a) hbw
    by_contra! h7; rw [← G.card_neighborFinset_eq_degree] at h7
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card (by
      have h4 : #({a, b₁, b₂, b₃} : Finset (G.neighborFinset v)) ≤ 4 := by
        grw [Finset.card_insert_le, Finset.card_insert_le, Finset.card_insert_le]; simp
      rw [Finset.card_univ, Fintype.card_coe]; omega :
      #({a, b₁, b₂, b₃} : Finset _) < #(Finset.univ : Finset (G.neighborFinset v)))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    exact not_indep4 (w := b₁) (x := b₂) (y := b₃) (z := w) h12 h13 (Ne.symm hw.2.1) h23
      (Ne.symm hw.2.2.1) (Ne.symm hw.2.2.2)
      (fun h ↦ not_clique3 ha1.ne ha2.ne h12 ha1 ha2 h hH_noK3)
      (fun h ↦ not_clique3 ha1.ne ha3'.ne h13 ha1 ha3' h hH_noK3)
      (fun h ↦ hw.1 (hb_only ha1 w h))
      (fun h ↦ not_clique3 ha2.ne ha3'.ne h23 ha2 ha3' h hH_noK3)
      (fun h ↦ hw.1 (hb_only ha2 w h)) (fun h ↦ hw.1 (hb_only ha3' w h)) hH_ind
  · push Not at h3
    have hcol : H.Colorable 2 := colorable_of_forall_nonempty_exists_ncard_lt (by omega)
      fun S ⟨a, haS⟩ ↦ by
        by_contra! hge2
        have hdeg2 : ∀ u ∈ S, H.degree u = 2 := fun u huS ↦ by
          have hnc := Set.ncard_le_ncard (fun _ hw ↦ (H.mem_neighborFinset u _).mpr hw.2 :
            {w | w ∈ S ∧ H.Adj u w} ⊆ (H.neighborFinset u : Set _))
          rw [Set.ncard_coe_finset, H.card_neighborFinset_eq_degree] at hnc
          have := hge2 u huS; have := h3 u; omega
        obtain ⟨b, hbS, hab⟩ := Set.nonempty_of_ncard_ne_zero
          (by have := hge2 a haS; omega : {w | w ∈ S ∧ H.Adj a w}.ncard ≠ 0)
        rcases hedge a b hab with h1 | h1
        exacts [absurd (h1.symm.trans (hdeg2 a haS)) (by decide),
          absurd (h1.symm.trans (hdeg2 b hbS)) (by decide)]
    have hle := hcol.natCard_le_mul_indepNum
    have hind3 : H.indepNum ≤ 3 := hH_ind.indepNum_le (by omega)
    rw [Nat.card_eq_fintype_card, card_coe_eq, G.card_neighborFinset_eq_degree] at hle; omega

private lemma six_vert_c5_k4_i3_free_adj_deg_le_two {U : Type*} [Fintype U] {W : SimpleGraph U}
    [DecidableRel W.Adj] (hcard : Fintype.card U = 6) (hcyc : (cycleGraph 5).Free W)
    (hind : W.IndepSetFree 3) (hnoK4 : ∀ K : Finset U, ¬ W.IsNClique 4 K) :
    ∃ x y : U, W.Adj x y ∧ W.degree x ≤ 2 ∧ W.degree y ≤ 2 := by
  classical
  have hdeg_le4 : ∀ x : U, W.degree x ≤ 4 := fun x ↦ by
    have h := k3_i3_free_card_le_four_of_c5_free (H := W.induce (W.neighborFinset x : Set U))
      (fun ⟨f⟩ ↦ hcyc ⟨(Copy.induce W _).comp f⟩) (hind.induce _)
      (induce_nhbd_cliqueFree_three hnoK4 x)
    rwa [card_coe_eq, W.card_neighborFinset_eq_degree] at h
  by_cases h4 : ∃ x : U, W.degree x = 4
  · obtain ⟨x, hx4⟩ := h4; let H := W.induce (W.neighborFinset x : Set U)
    have hH_ind : H.IndepSetFree 3 := hind.induce _
    have hH_noK3 := induce_nhbd_cliqueFree_three hnoK4 x
    have hedge := no_both_deg_ge_two_in_nhbd hcyc hnoK4 x
    have hH_deg1 : ∀ a : W.neighborFinset x, H.degree a = 1 := fun a ↦ by
      have hle2 := deg_le_two_of_i3_k3_free hH_ind hH_noK3 a
      have hge1 : 1 ≤ H.degree a := by
        by_contra! h0
        obtain ⟨b, c, d, hbc, hbd, hcd, h_eq⟩ := Finset.card_eq_three.mp (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_coe,
            W.card_neighborFinset_eq_degree, hx4] : #((Finset.univ : Finset _).erase a) = 3)
        have ha_no : ∀ u, ¬ H.Adj a u := fun u hu ↦ by
          have := Finset.card_pos.mpr ⟨u, (H.mem_neighborFinset a u).mpr hu⟩
          rw [H.card_neighborFinset_eq_degree] at this; omega
        have adj_p : ∀ {p q}, p ∈ ({b, c, d} : Finset _) → q ∈ ({b, c, d} : Finset _) →
            p ≠ q → H.Adj p q := fun hp hq hpq ↦ by_contra fun hn ↦ not_indep3
          (Finset.mem_erase.mp (h_eq ▸ hp)).1.symm (Finset.mem_erase.mp (h_eq ▸ hq)).1.symm hpq
          (ha_no _) (ha_no _) hn hH_ind
        exact not_clique3 hbc hbd hcd (adj_p (by simp) (by simp) hbc)
          (adj_p (by simp) (by simp) hbd) (adj_p (by simp) (by simp) hcd) hH_noK3
      by_contra hne1
      obtain ⟨b, c, hbc, hNa⟩ := Finset.card_eq_two.mp
        (by rw [H.card_neighborFinset_eq_degree]; omega : #(H.neighborFinset a) = 2)
      have hab := (H.mem_neighborFinset a b).mp (by rw [hNa]; simp)
      have hac := (H.mem_neighborFinset a c).mp (by rw [hNa]; simp)
      have h_only : ∀ {p}, H.Adj a p → ∀ q, H.Adj p q → q = a := fun {p} hap q hpq ↦
        adj_eq_of_deg_one hap.symm ((hedge a p hap).resolve_left hne1) hpq
      obtain ⟨d, _, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card (by
        have h3 : #({a, b, c} : Finset (W.neighborFinset x)) ≤ 3 := by
          grw [Finset.card_insert_le, Finset.card_insert_le]; simp
        rw [Finset.card_univ, Fintype.card_coe, W.card_neighborFinset_eq_degree, hx4]; omega :
        #({a, b, c} : Finset _) < #(Finset.univ : Finset (W.neighborFinset x)))
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
      exact not_indep3 hbc (Ne.symm hd.2.1) (Ne.symm hd.2.2) (fun h ↦ hac.ne' (h_only hab c h))
        (fun h ↦ hd.1 (h_only hab d h)) (fun h ↦ hd.1 (h_only hac d h)) hH_ind
    have huniq : ∀ p q : W.neighborFinset x, H.Adj p q → ∀ r, H.Adj p r → r = q :=
      fun p q hpq r hpr ↦ adj_eq_of_deg_one hpq (hH_deg1 p) hpr
    obtain ⟨a₁⟩ : Nonempty (W.neighborFinset x) := Fintype.card_pos_iff.mp
      (by rw [Fintype.card_coe, W.card_neighborFinset_eq_degree, hx4]; omega)
    obtain ⟨b₁, hb₁⟩ := Finset.card_pos.mp
      (by rw [H.card_neighborFinset_eq_degree, hH_deg1 a₁]; omega)
    have ha₁b₁ := (H.mem_neighborFinset a₁ b₁).mp hb₁
    obtain ⟨a₂, b₂, _, h_eq2⟩ := Finset.card_eq_two.mp (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_coe,
        W.card_neighborFinset_eq_degree, hx4, Finset.card_pair ha₁b₁.ne] :
      #((Finset.univ : Finset (W.neighborFinset x)) \ {a₁, b₁}) = 2)
    have ha₂_not := (Finset.mem_sdiff.mp (by rw [h_eq2]; simp : a₂ ∈ _ \ _)).2
    have hb₂_not := (Finset.mem_sdiff.mp (by rw [h_eq2]; simp : b₂ ∈ _ \ _)).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha₂_not hb₂_not
    have ha₂b₂ : H.Adj a₂ b₂ := by
      obtain ⟨r, hr⟩ := Finset.card_pos.mp
        (by rw [H.card_neighborFinset_eq_degree, hH_deg1 a₂]; omega)
      have har := (H.mem_neighborFinset a₂ r).mp hr
      have hr_mem : r ∈ ({a₂, b₂} : Finset _) := by
        rw [← h_eq2, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨Finset.mem_univ _, not_or.mpr
          ⟨fun h ↦ ha₂_not.2 (huniq a₁ b₁ ha₁b₁ a₂ (h ▸ har.symm)),
           fun h ↦ ha₂_not.1 (huniq b₁ a₁ ha₁b₁.symm a₂ (h ▸ har.symm))⟩⟩
      exact (Finset.mem_insert.mp hr_mem).elim (fun h ↦ absurd h har.ne')
        (fun h ↦ Finset.mem_singleton.mp h ▸ har)
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp
      (by have := card_partition_vertex W x; omega : #(nonNbrs W x) = 1)
    have hzS := mem_nonNbrs.mp (by rw [hz_eq]; simp : z ∈ nonNbrs W x)
    have hz_ne : ∀ r : W.neighborFinset x, z ≠ r.1 := fun r h ↦
      hzS.2 (h ▸ (W.mem_neighborFinset x r.1).mp r.2)
    have deg2_of_nz : ∀ {p q : W.neighborFinset x}, H.Adj p q → ¬ W.Adj z p.1 →
        W.degree p.1 ≤ 2 := fun {r s} hrs hnzr ↦ by
      have hsub : W.neighborFinset r.1 ⊆ {x, s.1} := fun w hw ↦ by
        rw [W.mem_neighborFinset] at hw
        by_cases hwx : w = x
        · simp [hwx]
        · by_cases hwz : w = z
          · exact absurd (hwz ▸ hw.symm) hnzr
          · have hwN : w ∈ W.neighborFinset x := by
              by_contra hnot
              have hwS := mem_nonNbrs.mpr ⟨hwx, fun h ↦ hnot ((W.mem_neighborFinset x w).mpr h)⟩
              rw [hz_eq, Finset.mem_singleton] at hwS; exact hwz hwS
            have hws : w = s.1 := congrArg Subtype.val (huniq r s hrs ⟨w, hwN⟩ hw)
            simp [hws]
      exact (W.card_neighborFinset_eq_degree r.1 ▸ Finset.card_le_card hsub).trans
        Finset.card_le_two
    have no_z : ∀ p₁ q₁ p₂ q₂ : W.neighborFinset x, H.Adj p₁ q₁ → H.Adj p₂ q₂ →
        p₁ ≠ p₂ → p₁ ≠ q₂ → q₁ ≠ p₂ → q₁ ≠ q₂ → W.Adj z p₁.1 → ¬ W.Adj z p₂.1 :=
      fun p₁ q₁ p₂ q₂ hpq1 hpq2 h12 h14 h32 h34 hzp1 hzp2 ↦ by
        have hc5 : ∀ a b c : W.neighborFinset x, H.Adj a b → a ≠ c → b ≠ c →
            W.Adj z a.1 → W.Adj z c.1 → False := fun a b c hab hac hbc hza hzc ↦
          not_c5 hcyc (hz_ne b) hzS.1 (W.ne_of_adj ((W.mem_neighborFinset x a.1).mp a.2)).symm
            (Subtype.val_injective.ne hac) (Subtype.val_injective.ne hbc) hza hab
            ((W.mem_neighborFinset x b.1).mp b.2).symm
            ((W.mem_neighborFinset x c.1).mp c.2) hzc.symm
        by_cases hzq1 : W.Adj z q₁.1; · exact hc5 q₁ p₁ p₂ hpq1.symm h32 h12 hzq1 hzp2
        · by_cases hzq2 : W.Adj z q₂.1; · exact hc5 q₂ p₂ p₁ hpq2.symm h14.symm h12.symm hzq2 hzp1
          · exact not_indep3 (hz_ne q₁) (hz_ne q₂) (Subtype.val_injective.ne h34) hzq1 hzq2
              (fun hadj ↦ absurd (huniq q₂ p₂ hpq2.symm _ hadj.symm) h32) hind
    have done : ∀ {p q : W.neighborFinset x}, H.Adj p q → ¬ W.Adj z p.1 → ¬ W.Adj z q.1 →
        ∃ a b : U, W.Adj a b ∧ W.degree a ≤ 2 ∧ W.degree b ≤ 2 :=
      fun hpq hp hq ↦ ⟨_, _, hpq, deg2_of_nz hpq hp, deg2_of_nz hpq.symm hq⟩
    have case_nz : ∀ {p₁ q₁ p₂ q₂ : W.neighborFinset x}, H.Adj p₁ q₁ → H.Adj p₂ q₂ →
        p₁ ≠ p₂ → p₁ ≠ q₂ → q₁ ≠ p₂ → q₁ ≠ q₂ → W.Adj z p₁.1 →
        ∃ a b : U, W.Adj a b ∧ W.degree a ≤ 2 ∧ W.degree b ≤ 2 :=
      fun hpq1 hpq2 h12 h14 h32 h34 hzp1 ↦ done hpq2
        (no_z _ _ _ _ hpq1 hpq2 h12 h14 h32 h34 hzp1)
        (no_z _ _ _ _ hpq1 hpq2.symm h14 h12 h34 h32 hzp1)
    by_cases hz1 : W.Adj z a₁.1
    · exact case_nz ha₁b₁ ha₂b₂ (Ne.symm ha₂_not.1) (Ne.symm hb₂_not.1)
        (Ne.symm ha₂_not.2) (Ne.symm hb₂_not.2) hz1
    · by_cases hz2 : W.Adj z b₁.1
      · exact case_nz ha₁b₁.symm ha₂b₂ (Ne.symm ha₂_not.2) (Ne.symm hb₂_not.2)
          (Ne.symm ha₂_not.1) (Ne.symm hb₂_not.1) hz2
      · exact done ha₁b₁ hz1 hz2
  · by_cases h3 : ∃ x : U, W.degree x = 3
    · obtain ⟨x, hx3⟩ := h3
      obtain ⟨y, z, hyz, hS_eq⟩ := Finset.card_eq_two.mp
        (by have := card_partition_vertex W x; omega : #(nonNbrs W x) = 2)
      have hnot_clq3 : ¬ W.IsClique (W.neighborFinset x : Set U) := fun hclq ↦
        hnoK4 (insert x (W.neighborFinset x)) ⟨fun a ha b hb hab ↦ by
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
            W.mem_neighborFinset] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          exacts [absurd rfl hab, hb, ha.symm, hclq ((W.mem_neighborFinset x a).mpr ha)
            ((W.mem_neighborFinset x b).mpr hb) hab],
          by rw [Finset.card_insert_of_notMem (fun h ↦ W.loopless.irrefl x
            ((W.mem_neighborFinset x x).mp h)), W.card_neighborFinset_eq_degree, hx3]⟩
      simp only [SimpleGraph.IsClique, Set.Pairwise, Finset.mem_coe, W.mem_neighborFinset,
        not_forall] at hnot_clq3
      rcases hnot_clq3 with ⟨a, ha, b, hb, hab, hnab⟩
      have hit : ∀ s ∈ nonNbrs W x, ∃ u ∈ W.neighborFinset x, W.Adj s u := fun s hs ↦ by
        by_contra! hno; have hs' := mem_nonNbrs.mp hs
        exact not_indep3 (x := s) (y := a) (z := b) (fun h ↦ hs'.2 (h ▸ ha))
          (fun h ↦ hs'.2 (h ▸ hb)) hab (hno a ((W.mem_neighborFinset x a).mpr ha))
          (hno b ((W.mem_neighborFinset x b).mpr hb)) hnab hind
      have hsame : ∀ s t : U, s ∈ nonNbrs W x → t ∈ nonNbrs W x → s ≠ t →
          ∀ u₁ ∈ W.neighborFinset x, ∀ u₂ ∈ W.neighborFinset x,
          W.Adj s u₁ → W.Adj t u₂ → u₁ = u₂ := fun s t hs ht hst u₁ hu₁ u₂ hu₂ hsu1 htu2 ↦ by
        by_contra hne; have hu1a := (W.mem_neighborFinset x u₁).mp hu₁
        have hu2a := (W.mem_neighborFinset x u₂).mp hu₂
        have hs_S := mem_nonNbrs.mp hs; have ht_S := mem_nonNbrs.mp ht
        exact not_c5 hcyc (v₀ := s) (v₁ := u₁) (v₂ := x) (v₃ := u₂) (v₄ := t) hs_S.1
          (fun h ↦ hs_S.2 (h ▸ hu2a)) hne (fun h ↦ ht_S.2 (h ▸ hu1a)) ht_S.1.symm
          hsu1 hu1a.symm hu2a htu2.symm (nonNbrs_isClique hind x hs ht hst).symm
      have deg_le2 : ∀ s t u₀ : U, s ∈ nonNbrs W x → t ∈ nonNbrs W x → s ≠ t →
          nonNbrs W x = {s, t} → u₀ ∈ W.neighborFinset x → W.Adj t u₀ → W.degree s ≤ 2 :=
        fun s t u₀ hs ht hst heq hu₀ htu₀ ↦ by
          have hsub : W.neighborFinset s ⊆ {u₀, t} := fun r hr ↦ by
            rw [W.mem_neighborFinset] at hr
            by_cases hrx : W.Adj x r
            · simp [hsame s t hs ht hst r ((W.mem_neighborFinset x r).mpr hrx) u₀ hu₀ hr htu₀]
            · have hrS := mem_nonNbrs.mpr
                ⟨fun h : r = x ↦ (mem_nonNbrs.mp hs).2 (h ▸ hr.symm), hrx⟩
              rw [heq, Finset.mem_insert, Finset.mem_singleton] at hrS
              rcases hrS with rfl | rfl
              · exact absurd rfl hr.ne
              · simp
          exact (W.card_neighborFinset_eq_degree s ▸ Finset.card_le_card hsub).trans
            Finset.card_le_two
      have hyS : y ∈ nonNbrs W x := by rw [hS_eq]; simp
      have hzS : z ∈ nonNbrs W x := by rw [hS_eq]; simp
      obtain ⟨u, huN, hyu⟩ := hit y hyS; obtain ⟨w, hwN, hzw⟩ := hit z hzS
      exact ⟨y, z, nonNbrs_isClique hind x hyS hzS hyz, deg_le2 y z w hyS hzS hyz hS_eq hwN hzw,
        deg_le2 z y u hzS hyS hyz.symm (hS_eq.trans (Finset.pair_comm y z)) huN hyu⟩
    · have hle2 : ∀ x : U, W.degree x ≤ 2 := fun x ↦ by
        have := hdeg_le4 x; have := not_exists.mp h4 x; have := not_exists.mp h3 x; omega
      obtain ⟨T, -, hT3⟩ := Finset.exists_subset_card_eq
        (by rw [Finset.card_univ, hcard]; omega : 3 ≤ #(Finset.univ : Finset U))
      obtain ⟨a, b, c, hab, hac, hbc, _⟩ := Finset.card_eq_three.mp hT3
      by_cases h1 : W.Adj a b; · exact ⟨a, b, h1, hle2 a, hle2 b⟩
      · by_cases h2 : W.Adj a c; · exact ⟨a, c, h2, hle2 a, hle2 c⟩
        · by_cases h3' : W.Adj b c; · exact ⟨b, c, h3', hle2 b, hle2 c⟩
          · exact False.elim (not_indep3 hab hac hbc h1 h2 h3' hind)

private lemma k4_free_minDegree_ge_five_contradiction {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcyc : (cycleGraph 5).Free G) (hind : G.IndepSetFree 4)
    (hnoK4 : ∀ K : Finset V, ¬ G.IsNClique 4 K) (v : V) (hmin : ∀ w : V, G.degree v ≤ G.degree w)
    (hdv4 : 4 ≤ G.degree v) (hW6 : #(nonNbrs G v) = 6) : False := by
  classical
  let S : Finset V := nonNbrs G v; let W := G.induce (S : Set V)
  obtain ⟨x, y, hxy, hdx, hdy⟩ := six_vert_c5_k4_i3_free_adj_deg_le_two
    (by rw [card_coe_eq]; exact hW6) (fun ⟨f⟩ ↦ hcyc ⟨(Copy.induce G (S : Set V)).comp f⟩)
    (induce_nonNbrs_indepSetFree_three hind v) (fun K hK ↦ hnoK4 _ (map_isNClique hK))
  have hN_ge2 : ∀ z : S, W.degree z ≤ 2 → 2 ≤ #(G.neighborFinset v ∩ G.neighborFinset z.1) :=
    fun z hdz ↦ by
      have hc := degree_le_card_add_inter G v z.1
        (T := (W.neighborFinset z).map ⟨Subtype.val, Subtype.val_injective⟩) fun u hzu hvu ↦ by
          have huS : u ∈ S := mem_nonNbrs.mpr ⟨fun h ↦ (mem_nonNbrs.mp z.2).2 (h ▸ hzu.symm), hvu⟩
          exact Finset.mem_map.mpr ⟨⟨u, huS⟩, (W.mem_neighborFinset z ⟨u, huS⟩).mpr hzu, rfl⟩
      rw [Finset.card_map, W.card_neighborFinset_eq_degree] at hc; have := hmin z.1; omega
  exact c5_of_nonNbrs_inter hcyc v x.2 y.2 hxy (hN_ge2 x hdx) (by have := hN_ge2 y hdy; omega)

private theorem exists_isNClique_four_of_c5_i4_free {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : 11 ≤ Fintype.card V) (hcyc : (cycleGraph 5).Free G) (hind : G.IndepSetFree 4) :
    ∃ K : Finset V, G.IsNClique 4 K := by
  classical
  by_contra! hnoK4
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v, hv_min⟩ := G.exists_minimal_degree_vertex
  have hmin : ∀ w : V, G.degree v ≤ G.degree w := fun w ↦ hv_min ▸ G.minDegree_le_degree w
  have hdv_le6 := degree_le_six_of_c5_i4_k4_free hcyc hind hnoK4 v
  have hpart := card_partition_vertex G v
  by_cases hS7 : 7 ≤ #(nonNbrs G v)
  · obtain ⟨K, hK⟩ := exists_isNClique_four_of_c5_i3_free (by rw [card_coe_eq]; exact hS7)
      (fun ⟨f⟩ ↦ hcyc ⟨(Copy.induce G (nonNbrs G v : Set V)).comp f⟩)
      (induce_nonNbrs_indepSetFree_three hind v)
    exact hnoK4 _ (map_isNClique hK)
  · have hS_inter_ge : ∀ z ∈ nonNbrs G v,
        G.degree v ≤ #((nonNbrs G v).erase z) + #(G.neighborFinset v ∩ G.neighborFinset z) :=
      fun z hz ↦ (hmin z).trans (degree_le_card_add_inter G v z fun u hzu hvu ↦
        Finset.mem_erase.mpr
          ⟨hzu.ne', mem_nonNbrs.mpr ⟨fun h ↦ (mem_nonNbrs.mp hz).2 (h ▸ hzu.symm), hvu⟩⟩)
    rcases (by omega : #(nonNbrs G v) = 6 ∨ #(nonNbrs G v) = 5 ∨ #(nonNbrs G v) = 4) with
        hS6 | hS5 | hS4
    · exact k4_free_minDegree_ge_five_contradiction hcyc hind hnoK4 v hmin (by omega) hS6
    · have hge1 : ∀ z ∈ nonNbrs G v, 1 ≤ #(G.neighborFinset v ∩ G.neighborFinset z) :=
        fun z hz ↦ by
          have := hS_inter_ge z hz; rw [Finset.card_erase_of_mem hz, hS5] at this; omega
      have hnot_clq5 : ¬ G.IsClique (nonNbrs G v : Set V) := fun hclq ↦ by
        obtain ⟨K, hKS, hK4⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ #(nonNbrs G v))
        exact hnoK4 K ⟨fun _ ha _ hb hab ↦ hclq (hKS ha) (hKS hb) hab, hK4⟩
      simp only [SimpleGraph.IsClique, Set.Pairwise, Finset.mem_coe, not_forall] at hnot_clq5
      rcases hnot_clq5 with ⟨x, hxS, y, hyS, hxy, hnxy⟩
      have hc_x := degree_le_card_add_inter G v x (T := ((nonNbrs G v).erase x).erase y)
        fun u hxu hvu ↦ Finset.mem_erase.mpr ⟨fun h ↦ hnxy (h ▸ hxu),
          Finset.mem_erase.mpr ⟨hxu.ne', mem_nonNbrs.mpr
            ⟨fun h ↦ (mem_nonNbrs.mp hxS).2 (h ▸ hxu.symm), hvu⟩⟩⟩
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hyS⟩),
        Finset.card_erase_of_mem hxS, hS5] at hc_x
      have hx2 : 2 ≤ #(G.neighborFinset v ∩ G.neighborFinset x) := by have := hmin x; omega
      obtain ⟨z, hz_er, hxz⟩ : ∃ z ∈ (nonNbrs G v).erase x, G.Adj x z := by
        by_contra! hno
        refine hnoK4 ((nonNbrs G v).erase x) ⟨fun a ha b hb hab ↦ ?_,
          by rw [Finset.card_erase_of_mem hxS, hS5]⟩
        by_contra hnab
        have hvx := mem_nonNbrs.mp hxS; have hva := mem_nonNbrs.mp (Finset.mem_of_mem_erase ha)
        have hvb := mem_nonNbrs.mp (Finset.mem_of_mem_erase hb)
        exact not_indep4 hvx.1.symm hva.1.symm hvb.1.symm (Finset.mem_erase.mp ha).1.symm
          (Finset.mem_erase.mp hb).1.symm hab hvx.2 hva.2 hvb.2 (hno a ha) (hno b hb) hnab hind
      exact c5_of_nonNbrs_inter hcyc v hxS (Finset.mem_of_mem_erase hz_er) hxz hx2
        (hge1 z (Finset.mem_of_mem_erase hz_er))
    · have hge2 : ∀ z ∈ nonNbrs G v, 2 ≤ #(G.neighborFinset v ∩ G.neighborFinset z) :=
        fun z hz ↦ by
          have := hS_inter_ge z hz; rw [Finset.card_erase_of_mem hz, hS4] at this; omega
      have hnot_ind : ¬ G.IsIndepSet (nonNbrs G v : Set V) := fun hindS ↦
        hind (nonNbrs G v) ⟨hindS, hS4⟩
      simp only [SimpleGraph.IsIndepSet, Set.Pairwise, Finset.mem_coe, not_forall,
        Classical.not_not] at hnot_ind
      rcases hnot_ind with ⟨a, haS, b, hbS, _, hab_adj⟩
      exact c5_of_nonNbrs_inter hcyc v haS hbS hab_adj (hge2 a haS) (by have := hge2 b hbS; omega)

/-- Every `(C_5, I_4)`-free graph on 11 vertices contains a `K_4`. -/
theorem exists_isNClique_four_of_c5_i4_free_eleven {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : Fintype.card V = 11) (hcyc : (cycleGraph 5).Free G) (hind : G.IndepSetFree 4) :
    ∃ K : Finset V, G.IsNClique 4 K :=
  exists_isNClique_four_of_c5_i4_free hcard.ge hcyc hind

/-! ### 3. Clique Partitions (`2K_4 ∪ K_3`, `3K_4`) and Exact Ramsey Number `r(C_5, K_4) = 13` -/

private lemma exists_disjoint_2K4_of_ge_eleven {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : 11 ≤ Fintype.card V) (hcyc : (cycleGraph 5).Free G) (hind : G.IndepSetFree 4) :
    ∃ A B : Finset V, G.IsNClique 4 A ∧ G.IsNClique 4 B ∧ Disjoint A B := by
  classical
  obtain ⟨A, hA⟩ := exists_isNClique_four_of_c5_i4_free hcard hcyc hind
  have ⟨hHcyc, hHind⟩ := induce_c5_i3_free_of_compl_k4 hcyc hind hA
  obtain ⟨K, hK⟩ := exists_isNClique_four_of_c5_i3_free
    (by rw [Fintype.card_compl_set, card_coe_eq, hA.card_eq]; omega) hHcyc hHind
  exact ⟨A, K.map ⟨Subtype.val, Subtype.val_injective⟩, hA, map_isNClique hK,
    Finset.disjoint_left.mpr fun _ hxA hxB ↦ by
      rcases Finset.mem_map.mp hxB with ⟨x', _, rfl⟩; exact x'.2 hxA⟩

private lemma compl_union_isClique_of_two_disjoint_k4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hcyc : (cycleGraph 5).Free G) (hind : G.IndepSetFree 4)
    {A B : Finset V} (hA : G.IsNClique 4 A) (hB : G.IsNClique 4 B) (hAB : Disjoint A B) :
    G.IsClique (((A ∪ B)ᶜ : Finset V) : Set V) := by
  classical
  intro x hx y hy hxy
  rw [Finset.mem_coe, Finset.mem_compl, Finset.mem_union, not_or] at hx hy; by_contra hnxy
  let Ux := A.filter (G.Adj x ·) ∪ A.filter (G.Adj y ·)
  obtain ⟨a, haA, ha_not⟩ := Finset.exists_mem_notMem_of_card_lt_card (by
    have := (Finset.card_union_le _ _).trans
      (Nat.add_le_add (remark1_single hcyc hA hx.1) (remark1_single hcyc hA hy.1))
    dsimp only [Ux]; rw [hA.card_eq]; omega : #Ux < #A)
  simp only [Ux, Finset.mem_union, Finset.mem_filter, haA, true_and, not_or] at ha_not
  have haB : a ∉ B := Finset.disjoint_left.mp hAB haA
  let Ub := B.filter (G.Adj a ·) ∪ B.filter (G.Adj x ·) ∪ B.filter (G.Adj y ·)
  obtain ⟨b, hbB, hb_not⟩ := Finset.exists_mem_notMem_of_card_lt_card (by
    have h1 := (Finset.card_union_le (B.filter (G.Adj a ·)) (B.filter (G.Adj x ·))).trans
      (Nat.add_le_add (remark1_single hcyc hB haB) (remark1_single hcyc hB hx.2))
    have := (Finset.card_union_le _ (B.filter (G.Adj y ·))).trans
      (Nat.add_le_add h1 (remark1_single hcyc hB hy.2))
    dsimp only [Ub]; rw [hB.card_eq]; omega : #Ub < #B)
  simp only [Ub, Finset.mem_union, Finset.mem_filter, hbB, true_and, not_or] at hb_not
  exact not_indep4 (w := a) (x := b) (y := x) (z := y) (fun h ↦ haB (h ▸ hbB))
    (fun h ↦ hx.1 (h.symm ▸ haA)) (fun h ↦ hy.1 (h.symm ▸ haA)) (fun h ↦ hx.2 (h.symm ▸ hbB))
    (fun h ↦ hy.2 (h.symm ▸ hbB)) hxy hb_not.1.1 (fun h ↦ ha_not.1 h.symm)
    (fun h ↦ ha_not.2 h.symm) (fun h ↦ hb_not.1.2 h.symm) (fun h ↦ hb_not.2 h.symm) hnxy hind

private lemma compl_k_of_two_k4 {V : Type*} [Fintype V] {G : SimpleGraph V} (m : ℕ)
    (hm : 11 ≤ 8 + m) (hcard : Fintype.card V = 8 + m) (hcyc : (cycleGraph 5).Free G)
    (hind : G.IndepSetFree 4) :
    ∃ A B C : Finset V, G.IsNClique 4 A ∧ G.IsNClique 4 B ∧ G.IsNClique m C ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C := by
  classical
  obtain ⟨A, B, hA, hB, hAB⟩ := exists_disjoint_2K4_of_ge_eleven (by omega) hcyc hind
  refine ⟨A, B, (A ∪ B)ᶜ, hA, hB, ⟨compl_union_isClique_of_two_disjoint_k4 hcyc hind hA hB hAB,
    by rw [Finset.card_compl, Finset.card_union_of_disjoint hAB, hA.card_eq, hB.card_eq, hcard]
       omega⟩,
    hAB, Finset.disjoint_left.mpr fun _ h1 h2 ↦ Finset.mem_compl.mp h2 (Finset.mem_union_left _ h1),
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ Finset.mem_compl.mp h2 (Finset.mem_union_right _ h1)⟩

/-- Every `(C_5, I_4)`-free graph on 11 vertices has a spanning `2K_4 ∪ K_3` decomposition. -/
theorem exists_containsDisjointCliques_2K4K3_of_eleven {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hcard : Fintype.card V = 11)
    (hcyc : (cycleGraph 5).Free G) (hind : G.IndepSetFree 4) :
    ∃ A B C : Finset V, G.IsNClique 4 A ∧ G.IsNClique 4 B ∧ G.IsNClique 3 C ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C :=
  compl_k_of_two_k4 3 (by omega) hcard hcyc hind

/-- Every `(C_5, I_4)`-free graph on 12 vertices has a spanning `3K_4` decomposition. -/
theorem exists_containsDisjointCliques_3K4_of_twelve {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hcard : Fintype.card V = 12)
    (hcyc : (cycleGraph 5).Free G) (hind : G.IndepSetFree 4) :
    ContainsDisjointCliques G 3 4 := by
  obtain ⟨A, B, C, hA, hB, hC, hAB, hAC, hBC⟩ := compl_k_of_two_k4 4 (by omega) hcard hcyc hind
  rw [containsDisjointCliques_iff]; refine ⟨![A, B, C], fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> assumption
  · fin_cases i <;> fin_cases j <;>
      (first | exact absurd rfl hij | assumption | exact Disjoint.symm ‹_›)

/-- Exact Ramsey number $r(C_5, K_4) = 13$. -/
theorem edgeRamseyNumber₂_cycleGraph_five_top_four :
    edgeRamseyNumber₂ (cycleGraph 5) (⊤ : SimpleGraph (Fin 4)) = 13 := by
  refine le_antisymm ?_ ?_
  · rw [edgeRamseyNumber₂_le_iff]; by_contra hnot
    obtain ⟨G, hcyc, hind⟩ := not_isEdgeRamsey₂_top_iff_exists.mp hnot
    classical
    let v : Fin 13 := 0; let S : Finset (Fin 13) := ({v} : Finset (Fin 13))ᶜ
    obtain ⟨f, hf, hdisj⟩ := containsDisjointCliques_iff.mp
      (exists_containsDisjointCliques_3K4_of_twelve (by rw [card_coe_eq, Finset.card_compl,
        Finset.card_singleton, Fintype.card_fin] : Fintype.card (S : Set (Fin 13)) = 12)
        (fun ⟨g⟩ ↦ hcyc ⟨(Copy.induce G (S : Set (Fin 13))).comp g⟩) (hind.induce _))
    let K : Fin 3 → Finset (Fin 13) := fun i ↦ (f i).map ⟨Subtype.val, Subtype.val_injective⟩
    have hK_clq : ∀ i, G.IsNClique 4 (K i) := fun i ↦ map_isNClique (hf i)
    have hK_disj : ∀ i j, i ≠ j → Disjoint (K i) (K j) := fun i j hij ↦
      Finset.disjoint_left.mpr fun _ ha1 ha2 ↦ by
        rcases Finset.mem_map.mp ha1 with ⟨a', ha', rfl⟩
        rcases Finset.mem_map.mp ha2 with ⟨b', hb', heq⟩
        exact Finset.disjoint_left.mp (hdisj i j hij) ha' (Subtype.ext heq ▸ hb')
    have hv_notK : ∀ i, v ∉ K i := fun i hv ↦ by
      rcases Finset.mem_map.mp hv with ⟨x', _, hx'⟩
      exact Finset.mem_compl.mp x'.2 (Finset.mem_singleton.mpr hx')
    let badPair (i j : Fin 3) : Finset (Fin 13) :=
      ((K i ×ˢ K j).filter fun p ↦ G.Adj p.1 p.2).image Prod.fst
    have hbad_le : ∀ {i j}, i ≠ j → #(badPair i j) ≤ 1 := fun {i j} hij ↦
      Finset.card_image_le.trans
        (clique_pair_cross_edges_le_one (by omega) hcyc (hK_clq i) (hK_clq j) (hK_disj i j hij))
    let B₀ := ((K 0).filter (G.Adj v ·)) ∪ badPair 0 1 ∪ badPair 0 2
    obtain ⟨a₀, ha₀, ha₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card (by
      have := (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (remark1_single hcyc (hK_clq 0) (hv_notK 0))
          (hbad_le (by decide : (0 : Fin 3) ≠ 1)))) (hbad_le (by decide : (0 : Fin 3) ≠ 2)))
      dsimp only [B₀]; rw [(hK_clq 0).card_eq]; omega : #B₀ < #(K 0))
    simp only [B₀, Finset.mem_union, Finset.mem_filter, ha₀, true_and, Finset.mem_image,
      Finset.mem_product, Prod.exists, not_or, not_exists, not_and, badPair] at ha₀_not
    let B₁ := ((K 1).filter (G.Adj v ·)) ∪ badPair 1 2
    obtain ⟨a₁, ha₁, ha₁_not⟩ := Finset.exists_mem_notMem_of_card_lt_card (by
      have := (Finset.card_union_le _ _).trans (Nat.add_le_add
        (remark1_single hcyc (hK_clq 1) (hv_notK 1)) (hbad_le (by decide : (1 : Fin 3) ≠ 2)))
      dsimp only [B₁]; rw [(hK_clq 1).card_eq]; omega : #B₁ < #(K 1))
    simp only [B₁, Finset.mem_union, Finset.mem_filter, ha₁, true_and, Finset.mem_image,
      Finset.mem_product, Prod.exists, not_or, not_exists, not_and, badPair] at ha₁_not
    obtain ⟨a₂, ha₂, ha₂_not⟩ := Finset.exists_mem_notMem_of_card_lt_card (by
      have := remark1_single hcyc (hK_clq 2) (hv_notK 2); rw [(hK_clq 2).card_eq]; omega :
      #((K 2).filter (G.Adj v ·)) < #(K 2))
    simp only [Finset.mem_filter, ha₂, true_and] at ha₂_not
    exact not_indep4 (w := v) (x := a₀) (y := a₁) (z := a₂) (fun h ↦ hv_notK 0 (h ▸ ha₀))
      (fun h ↦ hv_notK 1 (h ▸ ha₁)) (fun h ↦ hv_notK 2 (h ▸ ha₂))
      (fun h ↦ Finset.disjoint_left.mp (hK_disj 0 1 (by decide)) ha₀ (h ▸ ha₁))
      (fun h ↦ Finset.disjoint_left.mp (hK_disj 0 2 (by decide)) ha₀ (h ▸ ha₂))
      (fun h ↦ Finset.disjoint_left.mp (hK_disj 1 2 (by decide)) ha₁ (h ▸ ha₂))
      ha₀_not.1.1 ha₁_not.1 ha₂_not (fun h ↦ ha₀_not.1.2 a₀ a₁ ⟨⟨ha₀, ha₁⟩, h⟩ rfl)
      (fun h ↦ ha₀_not.2 a₀ a₂ ⟨⟨ha₀, ha₂⟩, h⟩ rfl) (fun h ↦ ha₁_not.2 a₁ a₂ ⟨⟨ha₁, ha₂⟩, h⟩ rfl)
      hind
  · have hlt := lt_edgeRamseyNumber₂_of_cycleGraph_free_indepSetFree
      (R12_cycleGraph_five_free 5) (R12_indepSetFree_four 5)
    rw [Nat.card_fin] at hlt; omega

end

end Papers.arxiv_1901_04802
