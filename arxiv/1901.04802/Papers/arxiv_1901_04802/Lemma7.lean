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

public import Papers.arxiv_1901_04802.C5Critical
public import Papers.arxiv_1901_04802.C6Classification
public import Papers.arxiv_1901_04802.CycleIndep4
public import Papers.arxiv_1901_04802.Defs
public import Papers.arxiv_1901_04802.Lemma5
public import Papers.arxiv_1901_04802.R4n4Cycles

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Lemma 7: $4K_5$ Containment in 20-Vertex $(C_6, I_5)$-Free Graphs

Formalizes Lemma 7 of Jayawardene (`arXiv:1901.04802`) and deduces
$r(C_6, K_5) = 21$.
-/

namespace Papers.arxiv_1901_04802

open SimpleGraph
open scoped Finset

public section

private lemma induce_compl_closedNbr_indepSetFree4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hind : G.IndepSetFree 5) (w : V) :
    (G.induce ((insert w (G.neighborFinset w))ᶜ : Finset V)).IndepSetFree 4 := by
  intro T hT
  let U : Finset V := T.map ⟨Subtype.val, Subtype.val_injective⟩
  have hwU : w ∉ U := fun h ↦ by
    rcases Finset.mem_map.mp h with ⟨x, _, hx⟩
    exact Finset.mem_compl.mp x.2 (Finset.mem_insert.mpr (Or.inl hx))
  refine hind (Finset.cons w U hwU) ⟨fun a ha b hb hab ↦ ?_, by
    rw [Finset.card_cons, Finset.card_map, hT.card_eq]⟩
  simp only [U, Finset.coe_cons, Set.mem_insert_iff, Finset.coe_map,
    Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe, Subtype.exists] at ha hb
  rcases ha with rfl | ⟨a', ha', haT, rfl⟩
  · rcases hb with rfl | ⟨b', hb', _, rfl⟩
    · exact absurd rfl hab
    · exact fun hadj ↦ Finset.mem_compl.mp hb'
        (Finset.mem_insert_of_mem ((G.mem_neighborFinset a b').mpr hadj))
  · rcases hb with rfl | ⟨b', hb', hbT, rfl⟩
    · exact fun hadj ↦ Finset.mem_compl.mp ha'
        (Finset.mem_insert_of_mem ((G.mem_neighborFinset b a').mpr hadj.symm))
    · exact hT.isIndepSet haT hbT (fun h ↦ hab (congrArg Subtype.val h))

private lemma lemma7_case1 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = 20) (hcyc : (cycleGraph 6).Free G) (hind : G.IndepSetFree 5)
    {w : V} (hdw : G.degree w = 4) :
    ContainsDisjointCliques G 4 5 := by
  classical
  let N := G.neighborFinset w
  let H := (insert w N)ᶜ
  have hwN : w ∉ N := G.notMem_neighborFinset_self w
  have hHcard : #H = 15 := by
    rw [Finset.card_compl, Finset.card_insert_of_notMem hwN,
      G.card_neighborFinset_eq_degree, hdw, hcard]
  obtain ⟨f, hf, hdisj⟩ := containsDisjointCliques_iff.mp
    (containsDisjointCliques_3_of_cycleGraph_free_indepSetFree_four (n := 6) (by omega)
      (by simp [hHcard]) (fun ⟨g⟩ ↦ hcyc ⟨(Copy.induce G (H : Set V)).comp g⟩)
      (induce_compl_closedNbr_indepSetFree4 hind w))
  let emb : (H : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let A := (f 0).map emb; let B := (f 1).map emb; let C := (f 2).map emb
  have hmap_clq {i : Fin 3} : G.IsNClique 5 ((f i).map emb) := ⟨fun _ hx _ hy hxy ↦ by
    rcases Finset.mem_map.mp hx with ⟨a', ha', rfl⟩
    rcases Finset.mem_map.mp hy with ⟨b', hb', rfl⟩
    exact (hf i).isClique ha' hb' (fun h ↦ hxy (congrArg Subtype.val h)),
    by simp [(hf i).card_eq]⟩
  have hA : G.IsNClique 5 A := hmap_clq
  have hB : G.IsNClique 5 B := hmap_clq
  have hC : G.IsNClique 5 C := hmap_clq
  have hAB : Disjoint A B := (Finset.disjoint_map emb).mpr (hdisj 0 1 (by decide))
  have hAC : Disjoint A C := (Finset.disjoint_map emb).mpr (hdisj 0 2 (by decide))
  have hBC : Disjoint B C := (Finset.disjoint_map emb).mpr (hdisj 1 2 (by decide))
  have hdisjW {i : Fin 3} : Disjoint (insert w N) ((f i).map emb) :=
    Finset.disjoint_left.mpr fun _ hzN hzK ↦ by
      rcases Finset.mem_map.mp hzK with ⟨x', _, rfl⟩; exact Finset.mem_compl.mp x'.2 hzN
  have hWA := hdisjW (i := 0); have hWB := hdisjW (i := 1); have hWC := hdisjW (i := 2)
  have hNclq : G.IsClique (N : Set V) := fun x hxN y hyN hxy ↦ by
    by_contra hnxy
    exact not_not_adj_outside_three_cliques (n := 6) (by omega) hcyc hind hA hB hC hAB hAC hBC
      (Finset.disjoint_left.mp hWA (Finset.mem_insert_of_mem hxN))
      (Finset.disjoint_left.mp hWA (Finset.mem_insert_of_mem hyN))
      (Finset.disjoint_left.mp hWB (Finset.mem_insert_of_mem hxN))
      (Finset.disjoint_left.mp hWB (Finset.mem_insert_of_mem hyN))
      (Finset.disjoint_left.mp hWC (Finset.mem_insert_of_mem hxN))
      (Finset.disjoint_left.mp hWC (Finset.mem_insert_of_mem hyN)) hxy hnxy
  have hWN_clq : G.IsNClique 5 (insert w N) := ⟨fun x hx y hy hxy ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hxN <;>
      rcases Finset.mem_insert.mp hy with rfl | hyN
    · exact absurd rfl hxy
    · exact (G.mem_neighborFinset x y).mp hyN
    · exact ((G.mem_neighborFinset y x).mp hxN).symm
    · exact hNclq hxN hyN hxy, by
    rw [Finset.card_insert_of_notMem hwN, G.card_neighborFinset_eq_degree, hdw]⟩
  rw [containsDisjointCliques_iff]
  refine ⟨![A, B, C, insert w N], fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i; exacts [hA, hB, hC, hWN_clq]
  · fin_cases i <;> fin_cases j <;> dsimp
    all_goals first
      | exact absurd rfl hij
      | exact hAB | exact hAC | exact hBC
      | exact hAB.symm | exact hAC.symm | exact hBC.symm
      | exact hWA | exact hWB | exact hWC
      | exact hWA.symm | exact hWB.symm | exact hWC.symm

private lemma cyc5_step {V : Type*} {G : SimpleGraph V} (f : Copy (cycleGraph 5) G) (i : Fin 5) :
    G.Adj (f i) (f (i + 1)) :=
  f.toHom.map_adj (TauCeti.cycleGraph_adj_add_one (by omega) i)

private lemma adj_iff_of_nbrList_eq {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {f : Copy (cycleGraph k) G} {w : V} {l : List (Fin k)} (hl : nbrList f w = l) (i : Fin k) :
    G.Adj w (f i) ↔ i ∈ l := by
  rw [← mem_nbrList_iff, hl]

private lemma f_ne_y {V : Type*} {k : ℕ} {f : Fin k → V} {y : V}
    (hy : y ∉ Set.range f) (i : Fin k) : f i ≠ y := fun e ↦ hy ⟨i, e⟩

private lemma y_ne_f {V : Type*} {k : ℕ} {f : Fin k → V} {y : V}
    (hy : y ∉ Set.range f) (i : Fin k) : y ≠ f i := fun e ↦ hy ⟨i, e.symm⟩

private lemma refute_fig5 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcyc : (cycleGraph 6).Free G) (hind : G.IndepSetFree 5)
    (hdeg : ∀ v, 5 ≤ G.degree v) (f : Copy (cycleGraph 5) G) (y : Fin 4 → V)
    (hy_out : ∀ r, y r ∉ Set.range f) (hy_inj : Function.Injective y)
    (hy_ind : ∀ a b, a ≠ b → ¬ G.Adj (y a) (y b))
    (h0 : nbrList f (y 0) = [0, 2]) (h1 : nbrList f (y 1) = [1])
    (h2 : nbrList f (y 2) = [3]) (h3 : nbrList f (y 3) = [4]) : False := by
  classical
  have hy0_0 : G.Adj (y 0) (f 0) := (adj_iff_of_nbrList_eq h0 0).mpr (by decide)
  have hy1_1 : G.Adj (y 1) (f 1) := (adj_iff_of_nbrList_eq h1 1).mpr (by decide)
  have hy2_3 : G.Adj (y 2) (f 3) := (adj_iff_of_nbrList_eq h2 3).mpr (by decide)
  have hy3_4 : G.Adj (y 3) (f 4) := (adj_iff_of_nbrList_eq h3 4).mpr (by decide)
  have n0_1 : ¬ G.Adj (y 0) (f 1) := (adj_iff_of_nbrList_eq h0 1).not.mpr (by decide)
  have n1_0 : ¬ G.Adj (y 1) (f 0) := (adj_iff_of_nbrList_eq h1 0).not.mpr (by decide)
  have n1_2 : ¬ G.Adj (y 1) (f 2) := (adj_iff_of_nbrList_eq h1 2).not.mpr (by decide)
  have n2_0 : ¬ G.Adj (y 2) (f 0) := (adj_iff_of_nbrList_eq h2 0).not.mpr (by decide)
  have n2_1 : ¬ G.Adj (y 2) (f 1) := (adj_iff_of_nbrList_eq h2 1).not.mpr (by decide)
  have n2_2 : ¬ G.Adj (y 2) (f 2) := (adj_iff_of_nbrList_eq h2 2).not.mpr (by decide)
  have n3_0 : ¬ G.Adj (y 3) (f 0) := (adj_iff_of_nbrList_eq h3 0).not.mpr (by decide)
  have n3_1 : ¬ G.Adj (y 3) (f 1) := (adj_iff_of_nbrList_eq h3 1).not.mpr (by decide)
  have n3_2 : ¬ G.Adj (y 3) (f 2) := (adj_iff_of_nbrList_eq h3 2).not.mpr (by decide)
  have h02_adj : G.Adj (f 0) (f 2) := by
    by_contra hn02
    exact not_indep5_vtx hind (hy_inj.ne (by decide)) (hy_inj.ne (by decide))
      (y_ne_f (hy_out 1) 0) (y_ne_f (hy_out 1) 2)
      (hy_inj.ne (by decide)) (y_ne_f (hy_out 2) 0) (y_ne_f (hy_out 2) 2)
      (y_ne_f (hy_out 3) 0) (y_ne_f (hy_out 3) 2)
      (f.injective.ne (by decide))
      (hy_ind 1 2 (by decide)) (hy_ind 1 3 (by decide)) n1_0 n1_2
      (hy_ind 2 3 (by decide)) n2_0 n2_2 n3_0 n3_2 hn02
  let XY : Finset V := Finset.univ.image f ∪ Finset.univ.image y
  have hsub : G.neighborFinset (y 1) ∩ XY ⊆ {f 1} := fun z hz ↦ by
    rcases Finset.mem_inter.mp hz with ⟨hzn, hzXY⟩
    have hadj := (G.mem_neighborFinset (y 1) z).mp hzn
    rcases Finset.mem_union.mp hzXY with hzf | hzy
    · rcases Finset.mem_image.mp hzf with ⟨i, _, rfl⟩
      have hi : i ∈ ([1] : List (Fin 5)) := (adj_iff_of_nbrList_eq h1 i).mp hadj
      simp only [List.mem_singleton] at hi; simp [hi]
    · rcases Finset.mem_image.mp hzy with ⟨r, _, rfl⟩
      by_cases hr : r = 1
      · exact False.elim (G.loopless.irrefl _ (hr ▸ hadj))
      · exact False.elim (hy_ind 1 r (Ne.symm hr) hadj)
  have h4le : 4 ≤ #(G.neighborFinset (y 1) \ XY) := by
    have hsp := Finset.sdiff_union_inter (G.neighborFinset (y 1)) XY
    have hle1 : #(G.neighborFinset (y 1) ∩ XY) ≤ 1 :=
      (Finset.card_le_card hsub).trans (by simp)
    have hdeg1 := hdeg (y 1)
    rw [← G.card_neighborFinset_eq_degree, ← hsp] at hdeg1
    have hu := Finset.card_union_le (G.neighborFinset (y 1) \ XY) (G.neighborFinset (y 1) ∩ XY)
    omega
  obtain ⟨W, hWsub, hWcard⟩ := Finset.exists_subset_card_eq h4le
  have hw_props : ∀ {w : V}, w ∈ W →
      (∀ i, w ≠ f i) ∧ (∀ r, w ≠ y r) ∧ G.Adj (y 1) w ∧
      ¬ G.Adj w (y 0) ∧ ¬ G.Adj w (y 2) ∧ ¬ G.Adj w (y 3) ∧ G.Adj w (f 1) := by
    intro w hwW
    rcases Finset.mem_sdiff.mp (hWsub hwW) with ⟨hwn, hwXY⟩
    have hwf : ∀ i, w ≠ f i := fun i e ↦ hwXY (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, e.symm⟩))
    have hwy : ∀ r, w ≠ y r := fun r e ↦ hwXY (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, e.symm⟩))
    have hy1w : G.Adj (y 1) w := (G.mem_neighborFinset (y 1) w).mp hwn
    have nwy0 : ¬ G.Adj w (y 0) := fun ha ↦
      not_c6 hcyc (v₀ := f 0) (v₁ := y 0) (v₂ := w) (v₃ := y 1) (v₄ := f 1) (v₅ := f 2)
        (hwf 0).symm (f_ne_y (hy_out 1) 0) (f.injective.ne (by decide))
        (hy_inj.ne (by decide)) (y_ne_f (hy_out 0) 1) (y_ne_f (hy_out 0) 2)
        (hwf 1) (hwf 2) (y_ne_f (hy_out 1) 2)
        hy0_0.symm ha.symm hy1w.symm hy1_1 (cyc5_step f 1) h02_adj.symm
    have nwy2 : ¬ G.Adj w (y 2) := fun ha ↦
      not_c6 hcyc (v₀ := f 1) (v₁ := y 1) (v₂ := w) (v₃ := y 2) (v₄ := f 3) (v₅ := f 2)
        (hwf 1).symm (f_ne_y (hy_out 2) 1) (f.injective.ne (by decide))
        (hy_inj.ne (by decide)) (y_ne_f (hy_out 1) 3) (y_ne_f (hy_out 1) 2)
        (hwf 3) (hwf 2) (y_ne_f (hy_out 2) 2)
        hy1_1.symm hy1w ha hy2_3 (cyc5_step f 2).symm (cyc5_step f 1).symm
    have nwy3 : ¬ G.Adj w (y 3) := fun ha ↦
      not_c6 hcyc (v₀ := f 0) (v₁ := f 4) (v₂ := y 3) (v₃ := w) (v₄ := y 1) (v₅ := f 1)
        (f_ne_y (hy_out 3) 0) (hwf 0).symm (f_ne_y (hy_out 1) 0)
        (hwf 4).symm (f_ne_y (hy_out 1) 4) (f.injective.ne (by decide))
        (hy_inj.ne (by decide)) (y_ne_f (hy_out 3) 1) (hwf 1)
        (cyc5_step f 4).symm hy3_4.symm ha.symm hy1w.symm hy1_1 (cyc5_step f 0).symm
    have hwf1 : G.Adj w (f 1) := by
      by_contra hnf1
      exact not_indep5_vtx hind (hwf 1) (hwy 0) (hwy 2) (hwy 3)
        (f_ne_y (hy_out 0) 1) (f_ne_y (hy_out 2) 1)
        (f_ne_y (hy_out 3) 1) (hy_inj.ne (by decide)) (hy_inj.ne (by decide))
        (hy_inj.ne (by decide)) hnf1 nwy0 nwy2 nwy3
        (fun h ↦ n0_1 h.symm) (fun h ↦ n2_1 h.symm) (fun h ↦ n3_1 h.symm)
        (hy_ind 0 2 (by decide)) (hy_ind 0 3 (by decide)) (hy_ind 2 3 (by decide))
    exact ⟨hwf, hwy, hy1w, nwy0, nwy2, nwy3, hwf1⟩
  have hW_clq : ∀ {a b : V}, a ∈ W → b ∈ W → a ≠ b → G.Adj a b := fun {a b} ha hb hab ↦ by
    by_contra hnab
    have pa := hw_props ha; have pb := hw_props hb
    exact not_indep5_vtx hind hab (pa.2.1 0) (pa.2.1 2) (pa.2.1 3)
      (pb.2.1 0) (pb.2.1 2) (pb.2.1 3)
      (hy_inj.ne (by decide)) (hy_inj.ne (by decide)) (hy_inj.ne (by decide))
      hnab pa.2.2.2.1 pa.2.2.2.2.1 pa.2.2.2.2.2.1
      pb.2.2.2.1 pb.2.2.2.2.1 pb.2.2.2.2.2.1
      (hy_ind 0 2 (by decide)) (hy_ind 0 3 (by decide)) (hy_ind 2 3 (by decide))
  let eW : Fin 4 ≃ W := (Fintype.equivFinOfCardEq (by simp [hWcard])).symm
  have hw_ne : ∀ i j : Fin 4, i ≠ j → (eW i).1 ≠ (eW j).1 :=
    fun i j hij h ↦ hij (eW.injective (Subtype.ext h))
  exact not_c6 hcyc
    (v₀ := y 1) (v₁ := (eW 0).1) (v₂ := (eW 1).1)
    (v₃ := (eW 2).1) (v₄ := (eW 3).1) (v₅ := f 1)
    ((hw_props (eW 1).2).2.1 1).symm ((hw_props (eW 2).2).2.1 1).symm
    ((hw_props (eW 3).2).2.1 1).symm (hw_ne 0 2 (by decide)) (hw_ne 0 3 (by decide))
    ((hw_props (eW 0).2).1 1) (hw_ne 1 3 (by decide)) ((hw_props (eW 1).2).1 1)
    ((hw_props (eW 2).2).1 1)
    (hw_props (eW 0).2).2.2.1 (hW_clq (eW 0).2 (eW 1).2 (hw_ne 0 1 (by decide)))
    (hW_clq (eW 1).2 (eW 2).2 (hw_ne 1 2 (by decide)))
    (hW_clq (eW 2).2 (eW 3).2 (hw_ne 2 3 (by decide)))
    (hw_props (eW 3).2).2.2.2.2.2.2 hy1_1.symm

private lemma refute_fig6 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcyc : (cycleGraph 6).Free G) (hind : G.IndepSetFree 5)
    (hdeg : ∀ v, 5 ≤ G.degree v) (f : Copy (cycleGraph 5) G) (y : Fin 4 → V)
    (hy_out : ∀ r, y r ∉ Set.range f) (hy_inj : Function.Injective y)
    (hy_ind : ∀ a b, a ≠ b → ¬ G.Adj (y a) (y b))
    (h0 : ∀ i : Fin 5, G.Adj (y 0) (f i) ↔ i ∈ ([0, 2] : List (Fin 5)))
    (h1 : ∀ i : Fin 5, G.Adj (y 1) (f i) ↔ i ∈ ([1] : List (Fin 5)))
    (h2 : ∀ i : Fin 5, G.Adj (y 2) (f i) ↔ i ∈ ([3] : List (Fin 5)))
    (h3 : ∀ i : Fin 5, G.Adj (y 3) (f i) ↔ i ∈ ([2, 4] : List (Fin 5))) : False := by
  classical
  have hy0_0 : G.Adj (y 0) (f 0) := (h0 0).mpr (by decide)
  have hy0_2 : G.Adj (y 0) (f 2) := (h0 2).mpr (by decide)
  have hy1_1 : G.Adj (y 1) (f 1) := (h1 1).mpr (by decide)
  have hy2_3 : G.Adj (y 2) (f 3) := (h2 3).mpr (by decide)
  have hy3_2 : G.Adj (y 3) (f 2) := (h3 2).mpr (by decide)
  have hy3_4 : G.Adj (y 3) (f 4) := (h3 4).mpr (by decide)
  have n0_4 : ¬ G.Adj (y 0) (f 4) := (h0 4).not.mpr (by decide)
  have n1_4 : ¬ G.Adj (y 1) (f 4) := (h1 4).not.mpr (by decide)
  have n2_4 : ¬ G.Adj (y 2) (f 4) := (h2 4).not.mpr (by decide)
  have hn14 : ¬ G.Adj (f 1) (f 4) := fun ha ↦
    not_c6 hcyc (v₀ := f 0) (v₁ := y 0) (v₂ := f 2) (v₃ := f 3) (v₄ := f 4) (v₅ := f 1)
      (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
      (y_ne_f (hy_out 0) 3) (y_ne_f (hy_out 0) 4) (y_ne_f (hy_out 0) 1)
      (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
      hy0_0.symm hy0_2 (cyc5_step f 2) (cyc5_step f 3) ha.symm (cyc5_step f 0).symm
  let XY : Finset V := Finset.univ.image f ∪ Finset.univ.image y
  let C4 : Finset V := {f 0, f 2, f 3, y 3}
  have hsub : G.neighborFinset (f 4) ∩ XY ⊆ C4 := fun z hz ↦ by
    rcases Finset.mem_inter.mp hz with ⟨hzn, hzXY⟩
    have hadj := (G.mem_neighborFinset (f 4) z).mp hzn
    rcases Finset.mem_union.mp hzXY with hzf | hzy
    · rcases Finset.mem_image.mp hzf with ⟨i, _, rfl⟩
      fin_cases i
      · simp [C4]
      · exact False.elim (hn14 hadj.symm)
      · simp [C4]
      · simp [C4]
      · exact False.elim (G.loopless.irrefl _ hadj)
    · rcases Finset.mem_image.mp hzy with ⟨r, _, rfl⟩
      fin_cases r
      · exact False.elim (n0_4 hadj.symm)
      · exact False.elim (n1_4 hadj.symm)
      · exact False.elim (n2_4 hadj.symm)
      · simp [C4]
  have hC4_le : #C4 ≤ 4 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)) 1)
  have hpos : 0 < #(G.neighborFinset (f 4) \ XY) := by
    have hsp := Finset.sdiff_union_inter (G.neighborFinset (f 4)) XY
    have hle4 : #(G.neighborFinset (f 4) ∩ XY) ≤ 4 := (Finset.card_le_card hsub).trans hC4_le
    have hdeg4 := hdeg (f 4)
    rw [← G.card_neighborFinset_eq_degree, ← hsp] at hdeg4
    have hu := Finset.card_union_le (G.neighborFinset (f 4) \ XY) (G.neighborFinset (f 4) ∩ XY)
    omega
  obtain ⟨w, hw_sdiff⟩ := Finset.card_pos.mp hpos
  rcases Finset.mem_sdiff.mp hw_sdiff with ⟨hwn, hwXY⟩
  have hwf : ∀ i, w ≠ f i := fun i e ↦ hwXY (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, e.symm⟩))
  have hwy : ∀ r, w ≠ y r := fun r e ↦ hwXY (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, e.symm⟩))
  have hf4w : G.Adj (f 4) w := (G.mem_neighborFinset (f 4) w).mp hwn
  have nwy0 : ¬ G.Adj w (y 0) := fun ha ↦
    not_c6 hcyc (v₀ := f 0) (v₁ := f 4) (v₂ := w) (v₃ := y 0) (v₄ := f 2) (v₅ := f 1)
      (hwf 0).symm (f_ne_y (hy_out 0) 0) (f.injective.ne (by decide))
      (f_ne_y (hy_out 0) 4) (f.injective.ne (by decide)) (f.injective.ne (by decide))
      (hwf 2) (hwf 1) (y_ne_f (hy_out 0) 1)
      (cyc5_step f 4).symm hf4w ha hy0_2 (cyc5_step f 1).symm (cyc5_step f 0).symm
  have nwy1 : ¬ G.Adj w (y 1) := fun ha ↦
    not_c6 hcyc (v₀ := f 1) (v₁ := y 1) (v₂ := w) (v₃ := f 4) (v₄ := f 3) (v₅ := f 2)
      (hwf 1).symm (f.injective.ne (by decide)) (f.injective.ne (by decide))
      (y_ne_f (hy_out 1) 4) (y_ne_f (hy_out 1) 3) (y_ne_f (hy_out 1) 2)
      (hwf 3) (hwf 2) (f.injective.ne (by decide))
      hy1_1.symm ha.symm hf4w.symm (cyc5_step f 3).symm (cyc5_step f 2).symm (cyc5_step f 1).symm
  have nwy2 : ¬ G.Adj w (y 2) := fun ha ↦
    not_c6 hcyc (v₀ := f 2) (v₁ := f 3) (v₂ := y 2) (v₃ := w) (v₄ := f 4) (v₅ := y 3)
      (f_ne_y (hy_out 2) 2) (hwf 2).symm (f.injective.ne (by decide))
      (hwf 3).symm (f.injective.ne (by decide)) (f_ne_y (hy_out 3) 3)
      (y_ne_f (hy_out 2) 4) (hy_inj.ne (by decide)) (hwy 3)
      (cyc5_step f 2) hy2_3.symm ha.symm hf4w.symm hy3_4.symm hy3_2
  have nwy3 : ¬ G.Adj w (y 3) := fun ha ↦
    not_c6 hcyc (v₀ := f 0) (v₁ := y 0) (v₂ := f 2) (v₃ := y 3) (v₄ := w) (v₅ := f 4)
      (f.injective.ne (by decide)) (f_ne_y (hy_out 3) 0) (hwf 0).symm
      (hy_inj.ne (by decide)) (hwy 0).symm (y_ne_f (hy_out 0) 4)
      (hwf 2).symm (f.injective.ne (by decide)) (y_ne_f (hy_out 3) 4)
      hy0_0.symm hy0_2 hy3_2.symm ha.symm hf4w.symm (cyc5_step f 4)
  exact not_indep5_vtx hind (hy_inj.ne (by decide)) (hy_inj.ne (by decide))
    (hy_inj.ne (by decide)) (hwy 0).symm (hy_inj.ne (by decide)) (hy_inj.ne (by decide))
    (hwy 1).symm (hy_inj.ne (by decide)) (hwy 2).symm (hwy 3).symm
    (hy_ind 0 1 (by decide)) (hy_ind 0 2 (by decide)) (hy_ind 0 3 (by decide))
    (fun h ↦ nwy0 h.symm) (hy_ind 1 2 (by decide)) (hy_ind 1 3 (by decide))
    (fun h ↦ nwy1 h.symm) (hy_ind 2 3 (by decide)) (fun h ↦ nwy2 h.symm) (fun h ↦ nwy3 h.symm)

private lemma lemma7_case2 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = 20) (hcyc : (cycleGraph 6).Free G) (hind : G.IndepSetFree 5)
    (hdeg : ∀ v, 5 ≤ G.degree v) :
    ContainsDisjointCliques G 4 5 := by
  classical
  have hhas_c5 : Nonempty (Copy (cycleGraph 5) G) := by
    by_contra hc5_free
    have hlt := lt_edgeRamseyNumber₂_of_cycleGraph_free_indepSetFree hc5_free hind
    rw [Nat.card_eq_fintype_card, hcard, edgeRamseyNumber₂_cycleGraph_five_top_five] at hlt
    omega
  obtain ⟨f⟩ := hhas_c5
  refine containsDisjointCliques_4_of_cycle_pred_indepSetFree_four (n := 6) (by omega) hcard
    hcyc hind f fun T hT ↦ ?_
  let e : Fin 4 ≃ T := (Fintype.equivFinOfCardEq (by simp [hT.card_eq])).symm
  let y : Fin 4 → V := fun r ↦ (e r).1.1
  have hy_out : ∀ r, y r ∉ Set.range f := fun r ↦ (e r).1.2
  have hy_inj : Function.Injective y := fun a b h ↦ e.injective (Subtype.ext (Subtype.ext h))
  have hy_ind : ∀ a b, a ≠ b → ¬ G.Adj (y a) (y b) := fun a b hab hadj ↦
    hT.isIndepSet (e a).2 (e b).2 (fun h ↦ hab (e.injective (Subtype.ext h))) hadj
  obtain ⟨f', y', _, hy'_out, hy'_inj, hy'_ind, h0, h1, hcases⟩ :=
    classify_i4_outside_c5 hcyc hind f y hy_out hy_inj hy_ind
  rcases hcases with ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact refute_fig5 hcyc hind hdeg f' y' hy'_out hy'_inj hy'_ind h0 h1 h2 h3
  · exact refute_fig6 hcyc hind hdeg f' y' hy'_out hy'_inj hy'_ind
      (adj_iff_of_nbrList_eq h0) (adj_iff_of_nbrList_eq h1)
      (adj_iff_of_nbrList_eq h2) (adj_iff_of_nbrList_eq h3)
  · let f'' : Copy (cycleGraph 5) G := rotateCycleCopy (reverseCycleCopy f') 3
    have hf''_app : ∀ i : Fin 5, f'' i = f' (2 - i) := fun i ↦ by
      change f' (-(3 + i)) = f' (2 - i)
      congr 1; fin_cases i <;> decide
    have hy''_out : ∀ r, y' r ∉ Set.range f'' := fun r ↦ by
      rw [range_rotateCycleCopy, range_reverseCycleCopy]; exact hy'_out r
    exact refute_fig6 hcyc hind hdeg f'' y' hy''_out hy'_inj hy'_ind
      (fun i ↦ by rw [hf''_app i, adj_iff_of_nbrList_eq h0]; revert i; decide)
      (fun i ↦ by rw [hf''_app i, adj_iff_of_nbrList_eq h1]; revert i; decide)
      (fun i ↦ by rw [hf''_app i, adj_iff_of_nbrList_eq h2]; revert i; decide)
      (fun i ↦ by rw [hf''_app i, adj_iff_of_nbrList_eq h3]; revert i; decide)

/-- Lemma 7: every `(C_6, I_5)`-free graph on 20 vertices contains four pairwise
vertex-disjoint copies of `K_5`. -/
theorem lemma7 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : Fintype.card V = 20) (hcyc : (cycleGraph 6).Free G) (hind : G.IndepSetFree 5) :
    ContainsDisjointCliques G 4 5 := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hmin : 4 ≤ G.minDegree := by
    have h1 := lemma1 (m := 6) (n := 5) (by omega) (by omega) hcyc hind
    rw [hcard, show 5 - 1 = 4 from rfl, edgeRamseyNumber₂_cycleGraph_top_four (by omega)] at h1
    omega
  obtain ⟨w, hw⟩ := G.exists_minimal_degree_vertex
  have hdw_ge : 4 ≤ G.degree w := hw ▸ hmin
  have hle : ∀ u : V, G.degree w ≤ G.degree u := fun u ↦ hw ▸ G.minDegree_le_degree u
  rcases eq_or_lt_of_le hdw_ge with h4 | h5
  · exact lemma7_case1 hcard hcyc hind h4.symm
  · exact lemma7_case2 hcard hcyc hind fun u ↦ by have := hle u; omega

/-- Exact Ramsey number $r(C_6, K_5) = 21$. -/
theorem edgeRamseyNumber₂_cycleGraph_six_top_five :
    edgeRamseyNumber₂ (cycleGraph 6) (⊤ : SimpleGraph (Fin 5)) = 21 :=
  le_antisymm
    (ramsey_k5_upper_of_4K (by omega) (fun hcyc hind ↦ lemma7 (by simp) hcyc hind))
    (four_mul_sub_three_le_edgeRamseyNumber₂_cycleGraph_top_five (n := 6) (by omega))

end

end Papers.arxiv_1901_04802
