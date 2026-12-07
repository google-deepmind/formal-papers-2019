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
public import Papers.arxiv_1901_04802.Defs
public import Papers.arxiv_1901_04802.Lemma5

import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import Papers.arxiv_1901_04802.CycleIndep4Certs

/-!
# Cycle–Complement $I_4$-Avoidance and $4K_{n-1}$ Reduction

Provides the shared inductive reduction from `(G.induce (Set.range f)ᶜ).IndepSetFree 4` to
`ContainsDisjointCliques G 4 (n - 1)` (`6 ≤ n`), the sharp `8 ≤ n` (`m = 5`) repair of Lemma 5(d),
and a verified finite-certificate refutation engine classifying 4-element independent sets outside
a copy of `cycleGraph k` for `k ∈ {5, 6, 7, 8}` (supporting Lemmas 7 and 8 of `arXiv:1901.04802`).
-/

namespace Papers.arxiv_1901_04802

open SimpleGraph
open scoped Finset

public section

/-! ### 1. Disjoint $3K_{n-1}$ Outside-Pair Independence Contradiction and $4K_{n-1}$ Step -/

/-- In a `(C_n, I_5)`-free graph (`6 ≤ n`), no two distinct vertices outside three pairwise
disjoint `(n - 1)`-cliques can be non-adjacent. -/
theorem not_not_adj_outside_three_cliques {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 6 ≤ n)
    (hcyc : (cycleGraph n).Free G) (hind : G.IndepSetFree 5) {A B C : Finset V}
    (hA : G.IsNClique (n - 1) A) (hB : G.IsNClique (n - 1) B) (hC : G.IsNClique (n - 1) C)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) {x y : V}
    (hxA : x ∉ A) (hyA : y ∉ A) (hxB : x ∉ B) (hyB : y ∉ B) (hxC : x ∉ C) (hyC : y ∉ C)
    (hxy : x ≠ y) (hnxy : ¬ G.Adj x y) : False := by
  classical
  let badPair (P Q : Finset V) : Finset V :=
    ((P ×ˢ Q).filter fun p ↦ G.Adj p.1 p.2).image Prod.fst
  have hbad {P Q : Finset V} (hP : G.IsNClique (n - 1) P) (hQ : G.IsNClique (n - 1) Q)
      (hd : Disjoint P Q) : #(badPair P Q) ≤ 1 :=
    Finset.card_image_le.trans (clique_pair_cross_edges_le_one (by omega) hcyc hP hQ hd)
  let badA := A.filter (G.Adj x ·) ∪ A.filter (G.Adj y ·) ∪ badPair A B ∪ badPair A C
  obtain ⟨a, haA, ha_not⟩ := Finset.exists_mem_notMem_of_card_lt_card (by
    have h1 := (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add
        ((Finset.card_union_le _ _).trans (Nat.add_le_add
          (clique_single_neighbor_le_one_of_cycleGraph_free (by omega) hcyc hA hxA)
          (clique_single_neighbor_le_one_of_cycleGraph_free (by omega) hcyc hA hyA)))
        (hbad hA hB hAB)))
      (hbad hA hC hAC))
    dsimp only [badA]; rw [hA.card_eq]; omega : #badA < #A)
  simp only [badA, Finset.mem_union, Finset.mem_filter, haA, true_and, Finset.mem_image,
    Finset.mem_product, Prod.exists, not_or, not_exists, not_and, badPair] at ha_not
  let badB := B.filter (G.Adj x ·) ∪ B.filter (G.Adj y ·) ∪ badPair B C
  obtain ⟨b, hbB, hb_not⟩ := Finset.exists_mem_notMem_of_card_lt_card (by
    have h1 := (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add
        (clique_single_neighbor_le_one_of_cycleGraph_free (by omega) hcyc hB hxB)
        (clique_single_neighbor_le_one_of_cycleGraph_free (by omega) hcyc hB hyB)))
      (hbad hB hC hBC))
    dsimp only [badB]; rw [hB.card_eq]; omega : #badB < #B)
  simp only [badB, Finset.mem_union, Finset.mem_filter, hbB, true_and, Finset.mem_image,
    Finset.mem_product, Prod.exists, not_or, not_exists, not_and, badPair] at hb_not
  let badC := C.filter (G.Adj x ·) ∪ C.filter (G.Adj y ·)
  obtain ⟨c, hcC, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card (by
    have h1 := (Finset.card_union_le _ _).trans (Nat.add_le_add
      (clique_single_neighbor_le_one_of_cycleGraph_free (by omega) hcyc hC hxC)
      (clique_single_neighbor_le_one_of_cycleGraph_free (by omega) hcyc hC hyC))
    dsimp only [badC]; rw [hC.card_eq]; omega : #badC < #C)
  simp only [badC, Finset.mem_union, Finset.mem_filter, hcC, true_and, not_or] at hc_not
  exact not_indep5_vtx hind hxy (fun h ↦ hxA (h ▸ haA)) (fun h ↦ hxB (h ▸ hbB))
    (fun h ↦ hxC (h ▸ hcC)) (fun h ↦ hyA (h ▸ haA)) (fun h ↦ hyB (h ▸ hbB))
    (fun h ↦ hyC (h ▸ hcC)) (fun h ↦ Finset.disjoint_left.mp hAB haA (h ▸ hbB))
    (fun h ↦ Finset.disjoint_left.mp hAC haA (h ▸ hcC))
    (fun h ↦ Finset.disjoint_left.mp hBC hbB (h ▸ hcC))
    hnxy ha_not.1.1.1 hb_not.1.1 hc_not.1 ha_not.1.1.2 hb_not.1.2 hc_not.2
    (fun h ↦ ha_not.1.2 a b ⟨⟨haA, hbB⟩, h⟩ rfl)
    (fun h ↦ ha_not.2 a c ⟨⟨haA, hcC⟩, h⟩ rfl)
    (fun h ↦ hb_not.2 b c ⟨⟨hbB, hcC⟩, h⟩ rfl)

/-- If a `(C_n, I_5)`-free graph (`6 ≤ n`) on `4 * (n - 1)` vertices contains a copy `f` of
`C_{n-1}` whose complement is `I_4`-free, then `G` contains `4K_{n-1}`. -/
theorem containsDisjointCliques_4_of_cycle_pred_indepSetFree_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n : ℕ} (hn : 6 ≤ n) (hcard : Fintype.card V = 4 * (n - 1))
    (hcyc : (cycleGraph n).Free G) (hind : G.IndepSetFree 5) (f : Copy (cycleGraph (n - 1)) G)
    (hH_ind : (G.induce (Set.range f)ᶜ).IndepSetFree 4) :
    ContainsDisjointCliques G 4 (n - 1) := by
  classical
  let H := G.induce (Set.range f)ᶜ
  have hH_c : Fintype.card ((Set.range f)ᶜ : Set V) = 3 * (n - 1) := by
    have hcard_range : Fintype.card (Set.range f) = n - 1 :=
      (Fintype.card_congr (Equiv.ofInjective f f.injective).symm).trans (Fintype.card_fin _)
    rw [Fintype.card_compl_set, hcard_range, hcard]; omega
  have hH_cyc : (cycleGraph n).Free H := fun ⟨g⟩ ↦ hcyc ⟨(Copy.induce G _).comp g⟩
  obtain ⟨g, hg, hdisj⟩ := containsDisjointCliques_iff.mp
    (containsDisjointCliques_3_of_cycleGraph_free_indepSetFree_four (by omega) hH_c hH_cyc hH_ind)
  let emb : ((Set.range f)ᶜ : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let A := (g 0).map emb; let B := (g 1).map emb; let C := (g 2).map emb
  let X : Finset V := Finset.univ.map ⟨f, f.injective⟩
  have hmap_clq {i : Fin 3} : G.IsNClique (n - 1) ((g i).map emb) := ⟨fun _ hx _ hy hxy ↦ by
    rcases Finset.mem_map.mp hx with ⟨a', ha', rfl⟩
    rcases Finset.mem_map.mp hy with ⟨b', hb', rfl⟩
    exact (hg i).isClique ha' hb' (fun h ↦ hxy (congrArg Subtype.val h)),
    by simp [(hg i).card_eq]⟩
  have hA : G.IsNClique (n - 1) A := hmap_clq
  have hB : G.IsNClique (n - 1) B := hmap_clq
  have hC : G.IsNClique (n - 1) C := hmap_clq
  have hAB : Disjoint A B := (Finset.disjoint_map emb).mpr (hdisj 0 1 (by decide))
  have hAC : Disjoint A C := (Finset.disjoint_map emb).mpr (hdisj 0 2 (by decide))
  have hBC : Disjoint B C := (Finset.disjoint_map emb).mpr (hdisj 1 2 (by decide))
  have hdisjX {i : Fin 3} : Disjoint ((g i).map emb) X := Finset.disjoint_left.mpr fun _ ha hx ↦ by
    rcases Finset.mem_map.mp ha with ⟨a', _, rfl⟩
    rcases Finset.mem_map.mp hx with ⟨j, _, hj⟩
    exact a'.2 ⟨j, hj⟩
  have hAX := hdisjX (i := 0); have hBX := hdisjX (i := 1); have hCX := hdisjX (i := 2)
  have hX_c : #X = n - 1 := by simp [X]
  have hX_clq : G.IsClique (X : Set V) := fun u hu v hv huv ↦ by
    by_contra hnuv
    exact not_not_adj_outside_three_cliques hn hcyc hind hA hB hC hAB hAC hBC
      (Finset.disjoint_right.mp hAX hu) (Finset.disjoint_right.mp hAX hv)
      (Finset.disjoint_right.mp hBX hu) (Finset.disjoint_right.mp hBX hv)
      (Finset.disjoint_right.mp hCX hu) (Finset.disjoint_right.mp hCX hv) huv hnuv
  rw [containsDisjointCliques_iff]
  refine ⟨![A, B, C, X], fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i; exacts [hA, hB, hC, ⟨hX_clq, hX_c⟩]
  · fin_cases i <;> fin_cases j <;> dsimp
    all_goals first
      | exact absurd rfl hij
      | exact hAB | exact hAC | exact hAX | exact hBC | exact hBX | exact hCX
      | exact hAB.symm | exact hAC.symm | exact hAX.symm
      | exact hBC.symm | exact hBX.symm | exact hCX.symm

/-! ### 2. Cycle Rotations, Reflections, and Sharp Repair of Lemma 5(d) (`8 ≤ n`) -/

/-- Rotate a copy `f` of `cycleGraph (m + 3)` by `s : Fin (m + 3)`. -/
@[expose] def rotateCycleCopy {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (f : Copy (cycleGraph (m + 3)) G) (s : Fin (m + 3)) : Copy (cycleGraph (m + 3)) G :=
  mkCycleCopy_of_inj (fun i ↦ f (s + i)) (fun _ _ h ↦ add_left_cancel (f.injective h)) fun i ↦ by
    have hadj := f.toHom.map_adj (TauCeti.cycleGraph_adj_add_one (by omega) (s + i))
    rwa [add_assoc] at hadj

@[simp]
theorem rotateCycleCopy_apply {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (f : Copy (cycleGraph (m + 3)) G) (s i : Fin (m + 3)) :
    rotateCycleCopy f s i = f (s + i) := rfl

@[simp]
theorem range_rotateCycleCopy {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (f : Copy (cycleGraph (m + 3)) G) (s : Fin (m + 3)) :
    Set.range (rotateCycleCopy f s) = Set.range f := by
  ext v; simp only [Set.mem_range, rotateCycleCopy_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨s + i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨j - s, by rwa [add_sub_cancel]⟩⟩

/-- Reverse orientation of a copy `f` of `cycleGraph (m + 3)` via `i ↦ f (-i)`. -/
@[expose] def reverseCycleCopy {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (f : Copy (cycleGraph (m + 3)) G) : Copy (cycleGraph (m + 3)) G :=
  mkCycleCopy_of_inj (fun i ↦ f (-i)) (fun _ _ h ↦ neg_inj.mp (f.injective h)) fun i ↦ by
    have hadj := f.toHom.map_adj (TauCeti.cycleGraph_adj_add_one (by omega) (-(i + 1)))
    have heq : -(i + 1) + 1 = -i := by
      rw [neg_add, add_assoc, neg_add_cancel, add_zero]
    exact (heq ▸ hadj).symm

@[simp]
theorem reverseCycleCopy_apply {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (f : Copy (cycleGraph (m + 3)) G) (i : Fin (m + 3)) :
    reverseCycleCopy f i = f (-i) := rfl

@[simp]
theorem range_reverseCycleCopy {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (f : Copy (cycleGraph (m + 3)) G) :
    Set.range (reverseCycleCopy f) = Set.range f := by
  ext v; simp only [Set.mem_range, reverseCycleCopy_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨-i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨-j, by rwa [neg_neg]⟩⟩

private lemma fin_one_eq_mk {k : ℕ} (hk : 2 ≤ k) :
    have : NeZero k := ⟨by omega⟩
    (1 : Fin k) = ⟨1, by omega⟩ := by
  have : NeZero k := ⟨by omega⟩
  exact Fin.ext (Fin.val_one_of_two_le hk)

private lemma fin_two_eq_mk {k : ℕ} (hk : 3 ≤ k) :
    have : NeZero k := ⟨by omega⟩
    (2 : Fin k) = ⟨2, by omega⟩ := by
  have : NeZero k := ⟨by omega⟩
  ext; exact Nat.mod_eq_of_lt hk

/-- Wrapper for `lemma5a` using `1 : Fin (m + 3)`. -/
theorem lemma5a_fin {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (hcyc : (cycleGraph (m + 4)).Free G) (f : Copy (cycleGraph (m + 3)) G)
    {x : V} (hx : x ∉ Set.range f) (i : Fin (m + 3)) :
    ¬ (G.Adj x (f i) ∧ G.Adj x (f (i + 1))) := by
  have h := lemma5a (n := m + 4) (by omega) hcyc f hx i
  have h1 : (1 : Fin (m + 3)) = ⟨1, by omega⟩ := fin_one_eq_mk (k := m + 3) (by omega)
  rwa [← h1] at h

/-- Wrapper for `lemma5b` using `1 : Fin (m + 3)`. -/
theorem lemma5b_fin {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (hcyc : (cycleGraph (m + 4)).Free G) (f : Copy (cycleGraph (m + 3)) G)
    {x : V} (hx : x ∉ Set.range f) {i j : Fin (m + 3)}
    (hi : G.Adj x (f i)) (hj : G.Adj x (f j)) :
    ¬ G.Adj (f (i + 1)) (f (j + 1)) := by
  have h := lemma5b (n := m + 4) (by omega) hcyc f hx hi hj
  have h1 : (1 : Fin (m + 3)) = ⟨1, by omega⟩ := fin_one_eq_mk (k := m + 3) (by omega)
  rwa [← h1] at h

/-- Wrapper for `lemma5c` using `1, 2 : Fin (m + 3)`. -/
theorem lemma5c_fin {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (hcyc : (cycleGraph (m + 4)).Free G) (f : Copy (cycleGraph (m + 3)) G)
    {x x' : V} (hx : x ∉ Set.range f) (hx' : x' ∉ Set.range f) {i j : Fin (m + 3)}
    (hi : G.Adj x (f i)) (hj : G.Adj x (f j)) :
    ¬ (G.Adj x' (f (i + 1)) ∧ G.Adj x' (f (j + 2))) := by
  have h := lemma5c (n := m + 4) (by omega) hcyc f hx hx' hi hj
  have h1 : (1 : Fin (m + 3)) = ⟨1, by omega⟩ := fin_one_eq_mk (k := m + 3) (by omega)
  have h2 : (2 : Fin (m + 3)) = ⟨2, by omega⟩ := fin_two_eq_mk (k := m + 3) (by omega)
  rwa [← h1, ← h2] at h

private lemma lemma5c_sub_fin {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (hcyc : (cycleGraph (m + 4)).Free G) (f : Copy (cycleGraph (m + 3)) G)
    {x x' : V} (hx : x ∉ Set.range f) (hx' : x' ∉ Set.range f) {i j : Fin (m + 3)}
    (hi : G.Adj x (f i)) (hj : G.Adj x (f j)) :
    ¬ (G.Adj x' (f (i - 1)) ∧ G.Adj x' (f (j - 2))) := by
  have h := lemma5c_fin (x := x) (x' := x') hcyc (reverseCycleCopy f)
    (by rwa [range_reverseCycleCopy]) (by rwa [range_reverseCycleCopy]) (i := -i) (j := -j)
    (by rw [reverseCycleCopy_apply, neg_neg]; exact hi)
    (by rw [reverseCycleCopy_apply, neg_neg]; exact hj)
  have h1 : -(-i + 1) = i - 1 := by rw [neg_add, neg_neg, sub_eq_add_neg]
  have h2 : -(-j + 2) = j - 2 := by rw [neg_add, neg_neg, sub_eq_add_neg]
  simpa [reverseCycleCopy_apply, h1, h2] using h

/-- Sharp repaired `m - 2` bound for Lemma 5(d) at `m = 5`: for `8 ≤ n` (`5 ≤ (n + 2) / 2`), if
`{y₀, y₁, y₂, y₃}` is a 4-element independent set outside `f : Copy (cycleGraph (n - 1)) G` in a
`(C_n, I_5)`-free graph, then each `y_r` has at most `2` neighbors on `f`. -/
theorem lemma5d_repaired_tight {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (hn : 8 ≤ n) (hcyc : (cycleGraph n).Free G) (hind : G.IndepSetFree 5)
    (f : Copy (cycleGraph (n - 1)) G) {y₀ y₁ y₂ y₃ : V}
    (h0 : y₀ ∉ Set.range f) (h1 : y₁ ∉ Set.range f)
    (h2 : y₂ ∉ Set.range f) (h3 : y₃ ∉ Set.range f)
    (h01 : y₀ ≠ y₁) (h02 : y₀ ≠ y₂) (h03 : y₀ ≠ y₃)
    (h12 : y₁ ≠ y₂) (h13 : y₁ ≠ y₃) (h23 : y₂ ≠ y₃)
    (n01 : ¬ G.Adj y₀ y₁) (n02 : ¬ G.Adj y₀ y₂) (n03 : ¬ G.Adj y₀ y₃)
    (n12 : ¬ G.Adj y₁ y₂) (n13 : ¬ G.Adj y₁ y₃) (n23 : ¬ G.Adj y₂ y₃) :
    #(Finset.univ.filter fun i : Fin (n - 1) ↦ G.Adj y₀ (f i)) ≤ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
  revert f h0 h1 h2 h3
  change ∀ (f : Copy (cycleGraph (m + 4 + 3)) G),
    y₀ ∉ Set.range f → y₁ ∉ Set.range f → y₂ ∉ Set.range f → y₃ ∉ Set.range f →
    #(Finset.univ.filter fun i : Fin (m + 4 + 3) ↦ G.Adj y₀ (f i)) ≤ 2
  intro f h0 h1 h2 h3
  let S₀ := Finset.univ.filter fun i : Fin (m + 4 + 3) ↦ G.Adj y₀ (f i)
  have hlt4 : #S₀ < 5 - 1 :=
    lemma5d_repaired (n := m + 4 + 4) (m := 5) (by omega) hcyc f hind h0
  by_contra! hgt2
  change 2 < #S₀ at hgt2
  have hc3 : #S₀ = 3 := by omega
  obtain ⟨a, b, c, hab, hac, hbc, hS₀_eq⟩ := Finset.card_eq_three.mp hc3
  have ha0 : a ∈ S₀ := hS₀_eq ▸ Finset.mem_insert_self a _
  have hb0 : b ∈ S₀ := hS₀_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self b _)
  have hc0 : c ∈ S₀ := hS₀_eq ▸ Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
  have ha : G.Adj y₀ (f a) := (Finset.mem_filter.mp ha0).2
  have hb : G.Adj y₀ (f b) := (Finset.mem_filter.mp hb0).2
  have hc : G.Adj y₀ (f c) := (Finset.mem_filter.mp hc0).2
  have hy0_n1 : ∀ u ∈ S₀, ¬ G.Adj y₀ (f (u + 1)) := fun u hu h ↦
    lemma5a_fin (m := m + 4) hcyc f h0 u ⟨(Finset.mem_filter.mp hu).2, h⟩
  have hhit1 : ∀ {w : V}, w ∉ Set.range f → w ≠ y₀ → ¬ G.Adj w y₀ →
      ∃ u ∈ S₀, G.Adj w (f (u + 1)) := fun {w} hw hwy0 hnw0 ↦ by
    by_contra! hall
    exact not_indep5_vtx hind hwy0 (fun h ↦ hw ⟨a + 1, h.symm⟩) (fun h ↦ hw ⟨b + 1, h.symm⟩)
      (fun h ↦ hw ⟨c + 1, h.symm⟩) (fun h ↦ h0 ⟨a + 1, h.symm⟩) (fun h ↦ h0 ⟨b + 1, h.symm⟩)
      (fun h ↦ h0 ⟨c + 1, h.symm⟩) (fun h ↦ hab (add_right_cancel (f.injective h)))
      (fun h ↦ hac (add_right_cancel (f.injective h)))
      (fun h ↦ hbc (add_right_cancel (f.injective h)))
      hnw0 (hall a ha0) (hall b hb0) (hall c hc0)
      (hy0_n1 a ha0) (hy0_n1 b hb0) (hy0_n1 c hc0)
      (lemma5b_fin (m := m + 4) hcyc f h0 ha hb)
      (lemma5b_fin (m := m + 4) hcyc f h0 ha hc)
      (lemma5b_fin (m := m + 4) hcyc f h0 hb hc)
  have h11_eq_2 : (1 : Fin (m + 4 + 3)) + 1 = 2 := by
    change Fin.ofNat (m + 4 + 3) 1 + Fin.ofNat (m + 4 + 3) 1 = Fin.ofNat (m + 4 + 3) 2
    ext
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < m + 4 + 3)]
  have hmiss2 : ∀ {w : V}, w ∉ Set.range f → (∃ u ∈ S₀, G.Adj w (f (u + 1))) →
      ∀ z ∈ S₀, ¬ G.Adj w (f (z + 2)) := by
    rintro w hw ⟨u, huS, hwu⟩ z hzS hwz
    by_cases huz : u = z
    · subst huz
      have h12' : u + 2 = (u + 1) + 1 :=
        ((add_assoc u 1 1).trans (congrArg (u + ·) h11_eq_2)).symm
      exact lemma5a_fin (m := m + 4) hcyc f hw (u + 1) ⟨hwu, h12' ▸ hwz⟩
    · exact lemma5c_fin (m := m + 4) hcyc f h0 hw (Finset.mem_filter.mp huS).2
        (Finset.mem_filter.mp hzS).2 ⟨hwu, hwz⟩
  have hshift2 : ∀ z ∈ S₀, z + 2 ∈ S₀ := fun z hz ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hnz
    exact not_indep5_vtx hind h01 h02 h03 (fun h ↦ h0 ⟨z + 2, h.symm⟩)
      h12 h13 (fun h ↦ h1 ⟨z + 2, h.symm⟩) h23 (fun h ↦ h2 ⟨z + 2, h.symm⟩)
      (fun h ↦ h3 ⟨z + 2, h.symm⟩) n01 n02 n03 hnz n12 n13
      (hmiss2 h1 (hhit1 h1 h01.symm fun h ↦ n01 h.symm) z hz) n23
      (hmiss2 h2 (hhit1 h2 h02.symm fun h ↦ n02 h.symm) z hz)
      (hmiss2 h3 (hhit1 h3 h03.symm fun h ↦ n03 h.symm) z hz)
  have ha2 : a + 2 ∈ S₀ := hshift2 a ha0
  have ha4 : a + 2 + 2 ∈ S₀ := hshift2 (a + 2) ha2
  have ha6 : a + 2 + 2 + 2 ∈ S₀ := hshift2 (a + 2 + 2) ha4
  let k := m + 4 + 3
  have hk7 : 7 ≤ k := by omega
  have hneq_add : ∀ (x : Fin k) (r : ℕ), 1 ≤ r → r < k → x + Fin.ofNat k r ≠ x :=
    fun x r hr1 hrk h ↦ by
      have hv := congrArg Fin.val (add_left_cancel (a := x) (b := Fin.ofNat k r) (c := 0)
        (by simpa using h))
      simp only [Fin.val_ofNat, Nat.mod_eq_of_lt hrk, Fin.val_zero] at hv; omega
  have h2eq : (2 : Fin k) = Fin.ofNat k 2 := rfl
  have h4eq : (2 : Fin k) + 2 = Fin.ofNat k 4 := by
    rw [h2eq]; ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 4 < k)]
  have h6eq : (2 : Fin k) + 2 + 2 = Fin.ofNat k 6 := by
    rw [h4eq, h2eq]; ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 6 < k)]
  let d : Fin 4 → Fin k := ![a, a + 2, a + 2 + 2, a + 2 + 2 + 2]
  have hd01 : d 0 ≠ d 1 := fun h ↦ hneq_add a 2 (by omega) (by omega)
    (by dsimp [d] at h; rw [← h2eq]; exact h.symm)
  have hd02 : d 0 ≠ d 2 := fun h ↦ hneq_add a 4 (by omega) (by omega)
    (by dsimp [d] at h; rw [← h4eq, ← add_assoc]; exact h.symm)
  have hd03 : d 0 ≠ d 3 := fun h ↦ hneq_add a 6 (by omega) (by omega)
    (by dsimp [d] at h; rw [← h6eq, ← add_assoc, ← add_assoc]; exact h.symm)
  have hd12 : d 1 ≠ d 2 := fun h ↦ hneq_add (a + 2) 2 (by omega) (by omega)
    (by dsimp [d] at h; rw [← h2eq]; exact h.symm)
  have hd13 : d 1 ≠ d 3 := fun h ↦ hneq_add (a + 2) 4 (by omega) (by omega)
    (by dsimp [d] at h; rw [← h4eq, ← add_assoc]; exact h.symm)
  have hd23 : d 2 ≠ d 3 := fun h ↦ hneq_add (a + 2 + 2) 2 (by omega) (by omega)
    (by dsimp [d] at h; rw [← h2eq]; exact h.symm)
  have hdinj : Function.Injective d := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      (first | rfl | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption))
  have h4le : 4 ≤ #S₀ := by
    calc 4 = #(Finset.univ.image d) := by
          rw [Finset.card_image_of_injective _ hdinj, Finset.card_univ, Fintype.card_fin]
      _ ≤ #S₀ := Finset.card_le_card fun x hx ↦ by
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          fin_cases i
          · exact ha0
          · exact ha2
          · exact ha4
          · exact ha6
  omega

/-! ### 3. Certified Finite-Neighborhood Refutation Engine (`k ∈ {5, 6, 7, 8}`) -/

/-- Sorted list of cycle indices `i : Fin k` adjacent to `w`. -/
def nbrList {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (f : Copy (cycleGraph k) G) (w : V) : List (Fin k) :=
  (List.finRange k).filter fun i ↦ decide (G.Adj w (f i))

@[simp]
theorem mem_nbrList_iff {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (f : Copy (cycleGraph k) G) (w : V) (i : Fin k) :
    i ∈ nbrList f w ↔ G.Adj w (f i) := by
  simp [nbrList]

theorem length_nbrList_eq_card {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (f : Copy (cycleGraph k) G) (w : V) :
    (nbrList f w).length = #(Finset.univ.filter fun i : Fin k ↦ G.Adj w (f i)) := by
  have hnodup : ((List.finRange k).filter fun i ↦ decide (G.Adj w (f i))).Nodup :=
    (List.nodup_finRange k).filter _
  unfold nbrList
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1; ext i; simp

private lemma mem_validNbrLists {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (hcyc : (cycleGraph (m + 4)).Free G) (f : Copy (cycleGraph (m + 3)) G)
    {w : V} (hw : w ∉ Set.range f) (hle2 : (nbrList f w).length ≤ 2) :
    nbrList f w ∈ validNbrLists m := by
  have hp : (nbrList f w).Pairwise (· < ·) := by
    refine List.Pairwise.filter _ ?_
    rw [List.pairwise_iff_getElem]
    intro i j _ _ hij; simp [hij]
  rcases h12 : nbrList f w with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · exact mem_validNbrLists_nil m
  · exact mem_validNbrLists_singleton m a
  · rw [h12] at hp
    have hab : a < b := (List.pairwise_cons.mp hp).1 b List.mem_cons_self
    have ha_adj : G.Adj w (f a) := (mem_nbrList_iff f w a).mp (h12 ▸ by simp)
    have hb_adj : G.Adj w (f b) := (mem_nbrList_iff f w b).mp (h12 ▸ by simp)
    have hb1 : b ≠ a + 1 := fun h ↦ lemma5a_fin hcyc f hw a ⟨ha_adj, h ▸ hb_adj⟩
    have ha1 : a ≠ b + 1 := fun h ↦ lemma5a_fin hcyc f hw b ⟨hb_adj, h ▸ ha_adj⟩
    exact mem_validNbrLists_pair hab hb1 ha1
  · rw [h12] at hle2; simp at hle2

private lemma pairOkBool_of_lemma5c {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (hcyc : (cycleGraph (m + 4)).Free G) (f : Copy (cycleGraph (m + 3)) G)
    {x x' : V} (hx : x ∉ Set.range f) (hx' : x' ∉ Set.range f) :
    pairOkBool m (nbrList f x) (nbrList f x') = true := by
  refine pairOkBool_eq_true_iff.mpr fun u hu v hv _ ↦ ?_
  have hxu := (mem_nbrList_iff f x u).mp hu
  have hxv := (mem_nbrList_iff f x v).mp hv
  exact ⟨fun ⟨h1, h2⟩ ↦ lemma5c_fin hcyc f hx hx' hxu hxv
      ⟨(mem_nbrList_iff f x' _).mp h1, (mem_nbrList_iff f x' _).mp h2⟩,
    fun ⟨h1, h2⟩ ↦ lemma5c_sub_fin hcyc f hx hx' hxu hxv
      ⟨(mem_nbrList_iff f x' _).mp h1, (mem_nbrList_iff f x' _).mp h2⟩⟩

private lemma coversAllBool_of_indepSetFree {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} (hind : G.IndepSetFree 5) (f : Copy (cycleGraph (m + 3)) G) (y : Fin 4 → V)
    (hy_out : ∀ r, y r ∉ Set.range f) (hy_inj : Function.Injective y)
    (hy_ind : ∀ a b, a ≠ b → ¬ G.Adj (y a) (y b)) :
    coversAllBool m (fun r ↦ nbrList f (y r)) = true := by
  refine coversAllBool_eq_true_iff.mpr fun i ↦ ?_
  by_contra! hall
  have hmiss : ∀ r : Fin 4, ¬ G.Adj (y r) (f i) := fun r h ↦
    hall r ((mem_nbrList_iff f (y r) i).mpr h)
  exact not_indep5_vtx hind (hy_inj.ne (by decide)) (hy_inj.ne (by decide))
    (hy_inj.ne (by decide)) (fun h ↦ hy_out 0 ⟨i, h.symm⟩) (hy_inj.ne (by decide))
    (hy_inj.ne (by decide)) (fun h ↦ hy_out 1 ⟨i, h.symm⟩) (hy_inj.ne (by decide))
    (fun h ↦ hy_out 2 ⟨i, h.symm⟩) (fun h ↦ hy_out 3 ⟨i, h.symm⟩)
    (hy_ind 0 1 (by decide)) (hy_ind 0 2 (by decide)) (hy_ind 0 3 (by decide)) (hmiss 0)
    (hy_ind 1 2 (by decide)) (hy_ind 1 3 (by decide)) (hmiss 1)
    (hy_ind 2 3 (by decide)) (hmiss 2) (hmiss 3)

private def vtxMap {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (f : Copy (cycleGraph (m + 3)) G) (y : Fin 4 → V) (a : Fin (m + 7)) : V :=
  if ha : a.val < m + 3 then f ⟨a.val, ha⟩ else y ⟨a.val - (m + 3), by omega⟩

private lemma vtxMap_injective {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (f : Copy (cycleGraph (m + 3)) G) (y : Fin 4 → V)
    (hy_out : ∀ r, y r ∉ Set.range f) (hy_inj : Function.Injective y) :
    Function.Injective (vtxMap f y) := fun a b hab ↦ by
  dsimp [vtxMap] at hab
  split_ifs at hab with ha hb hb
  · exact Fin.ext (Fin.mk.inj (f.injective hab))
  · exact False.elim (hy_out _ ⟨_, hab⟩)
  · exact False.elim (hy_out _ ⟨_, hab.symm⟩)
  · have hr := Fin.mk.inj (hy_inj hab); omega

private lemma adj_of_missedTripleBool {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (hind : G.IndepSetFree 5) (f : Copy (cycleGraph (m + 3)) G) (y : Fin 4 → V)
    (hy_out : ∀ r, y r ∉ Set.range f) (hy_inj : Function.Injective y)
    (hy_ind : ∀ a b, a ≠ b → ¬ G.Adj (y a) (y b)) {u v : Fin (m + 3)} (huv : u ≠ v)
    {r₁ r₂ r₃ : Fin 4} (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃)
    (hm : missedTripleBool (fun r ↦ nbrList f (y r)) u v r₁ r₂ r₃ = true) :
    G.Adj (f u) (f v) := by
  by_contra hnuv
  obtain ⟨h1u, h1v, h2u, h2v, h3u, h3v⟩ := missedTripleBool_eq_true_elim hm
  simp only [mem_nbrList_iff] at h1u h1v h2u h2v h3u h3v
  exact not_indep5_vtx hind (hy_inj.ne h12) (hy_inj.ne h13)
    (fun h ↦ hy_out r₁ ⟨u, h.symm⟩) (fun h ↦ hy_out r₁ ⟨v, h.symm⟩)
    (hy_inj.ne h23) (fun h ↦ hy_out r₂ ⟨u, h.symm⟩) (fun h ↦ hy_out r₂ ⟨v, h.symm⟩)
    (fun h ↦ hy_out r₃ ⟨u, h.symm⟩) (fun h ↦ hy_out r₃ ⟨v, h.symm⟩)
    (f.injective.ne huv)
    (hy_ind r₁ r₂ h12) (hy_ind r₁ r₃ h13) h1u h1v
    (hy_ind r₂ r₃ h23) h2u h2v h3u h3v hnuv

private lemma vtxMap_adj_of_baseAdjBool {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} (hind : G.IndepSetFree 5) (f : Copy (cycleGraph (m + 3)) G) (y : Fin 4 → V)
    (hy_out : ∀ r, y r ∉ Set.range f) (hy_inj : Function.Injective y)
    (hy_ind : ∀ a b, a ≠ b → ¬ G.Adj (y a) (y b))
    {extra : Option (Fin (m + 3) × Fin (m + 3))}
    (hextra : ∀ p q, extra = some (p, q) → G.Adj (f p) (f q))
    {a b : Fin (m + 7)}
    (hb_adj : baseAdjBool m (fun r ↦ nbrList f (y r)) extra a b = true) :
    G.Adj (vtxMap f y a) (vtxMap f y b) := by
  rcases baseAdjBool_eq_true_elim hb_adj with
    ⟨ha, hb, huv, hv1 | hu1 | hfc | ⟨p, q, hex, ⟨hp, hq⟩ | ⟨hq, hp⟩⟩⟩ |
    ⟨ha, hb, hmem⟩ | ⟨ha, hb, hmem⟩
  · have hadj : G.Adj (f ⟨a.val, ha⟩) (f ⟨b.val, hb⟩) := by
      rw [hv1]; exact f.toHom.map_adj (TauCeti.cycleGraph_adj_add_one (by omega) _)
    simpa [vtxMap, ha, hb] using hadj
  · have hadj : G.Adj (f ⟨a.val, ha⟩) (f ⟨b.val, hb⟩) := by
      rw [hu1]; exact (f.toHom.map_adj (TauCeti.cycleGraph_adj_add_one (by omega) _)).symm
    simpa [vtxMap, ha, hb] using hadj
  · obtain ⟨r₁, r₂, r₃, h12, h13, h23, hm⟩ := forcedChordBool_eq_true_elim hfc
    have hadj := adj_of_missedTripleBool hind f y hy_out hy_inj hy_ind huv h12 h13 h23 hm
    simpa [vtxMap, ha, hb] using hadj
  · have hadj : G.Adj (f ⟨a.val, ha⟩) (f ⟨b.val, hb⟩) := by
      rw [hp, hq]; exact hextra p q hex
    simpa [vtxMap, ha, hb] using hadj
  · have hadj : G.Adj (f ⟨a.val, ha⟩) (f ⟨b.val, hb⟩) := by
      rw [hq, hp]; exact (hextra p q hex).symm
    simpa [vtxMap, ha, hb] using hadj
  · have hnb : ¬ b.val < m + 3 := by omega
    have hadj : G.Adj (f ⟨a.val, ha⟩) (y ⟨b.val - (m + 3), by omega⟩) :=
      ((mem_nbrList_iff f _ _).mp hmem).symm
    simpa [vtxMap, ha, hnb] using hadj
  · have hna : ¬ a.val < m + 3 := by omega
    have hadj : G.Adj (y ⟨a.val - (m + 3), by omega⟩) (f ⟨b.val, hb⟩) :=
      (mem_nbrList_iff f _ _).mp hmem
    simpa [vtxMap, hna, hb] using hadj

private lemma false_of_isCycleWitnessBool {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} (hcyc : (cycleGraph (m + 4)).Free G) (hind : G.IndepSetFree 5)
    (f : Copy (cycleGraph (m + 3)) G) (y : Fin 4 → V)
    (hy_out : ∀ r, y r ∉ Set.range f) (hy_inj : Function.Injective y)
    (hy_ind : ∀ a b, a ≠ b → ¬ G.Adj (y a) (y b))
    {extra : Option (Fin (m + 3) × Fin (m + 3))}
    (hextra : ∀ p q, extra = some (p, q) → G.Adj (f p) (f q))
    {cyc : List ℕ}
    (hw : isCycleWitnessBool m (fun r ↦ nbrList f (y r)) extra cyc = true) : False := by
  obtain ⟨c, hcinj, hcstep⟩ := isCycleWitnessBool_eq_true_elim hw
  let g : Fin (m + 4) → V := fun i ↦ vtxMap f y (c i)
  have hginj : Function.Injective g := (vtxMap_injective f y hy_out hy_inj).comp hcinj
  have hgstep : ∀ i : Fin (m + 4), G.Adj (g i) (g (i + 1)) := fun i ↦
    vtxMap_adj_of_baseAdjBool hind f y hy_out hy_inj hy_ind hextra (hcstep i)
  exact hcyc ⟨mkCycleCopy_of_inj g hginj hgstep⟩

private lemma false_of_certRefutesBool {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} (hcyc : (cycleGraph (m + 4)).Free G) (hind : G.IndepSetFree 5)
    (f : Copy (cycleGraph (m + 3)) G) (y : Fin 4 → V)
    (hy_out : ∀ r, y r ∉ Set.range f) (hy_inj : Function.Injective y)
    (hy_ind : ∀ a b, a ≠ b → ¬ G.Adj (y a) (y b))
    {cert : CertWitness}
    (hc : certRefutesBool m (fun r ↦ nbrList f (y r)) cert = true) : False := by
  rcases certRefutesBool_eq_true_elim hc with
    ⟨_, hc_cyc⟩ |
    ⟨u, v, w, a, b, _, _, _, huv, huw, hvw, hab,
      nau, nav, naw, nbu, nbv, nbw, hc1, hc2, hc3⟩
  · exact false_of_isCycleWitnessBool hcyc hind f y hy_out hy_inj hy_ind
      (fun _ _ h ↦ by cases h) hc_cyc
  · simp only [mem_nbrList_iff] at nau nav naw nbu nbv nbw
    by_cases huv_adj : G.Adj (f u) (f v)
    · exact false_of_isCycleWitnessBool hcyc hind f y hy_out hy_inj hy_ind
        (fun p q hpq ↦ by cases hpq; exact huv_adj) hc1
    · by_cases huw_adj : G.Adj (f u) (f w)
      · exact false_of_isCycleWitnessBool hcyc hind f y hy_out hy_inj hy_ind
          (fun p q hpq ↦ by cases hpq; exact huw_adj) hc2
      · by_cases hvw_adj : G.Adj (f v) (f w)
        · exact false_of_isCycleWitnessBool hcyc hind f y hy_out hy_inj hy_ind
            (fun p q hpq ↦ by cases hpq; exact hvw_adj) hc3
        · exact not_indep5_vtx hind (hy_inj.ne hab)
            (fun e ↦ hy_out a ⟨u, e.symm⟩) (fun e ↦ hy_out a ⟨v, e.symm⟩)
            (fun e ↦ hy_out a ⟨w, e.symm⟩) (fun e ↦ hy_out b ⟨u, e.symm⟩)
            (fun e ↦ hy_out b ⟨v, e.symm⟩) (fun e ↦ hy_out b ⟨w, e.symm⟩)
            (f.injective.ne huv) (f.injective.ne huw) (f.injective.ne hvw)
            (hy_ind a b hab) nau nav naw nbu nbv nbw huv_adj huw_adj hvw_adj

private lemma exists_perm_fin3_sorted (key : Fin 3 → ℕ) :
    ∃ σ : Equiv.Perm (Fin 3), key (σ 0) ≤ key (σ 1) ∧ key (σ 1) ≤ key (σ 2) := by
  let p012 : Equiv.Perm (Fin 3) := Equiv.refl _
  let p021 : Equiv.Perm (Fin 3) :=
    ⟨![0, 2, 1], ![0, 2, 1], fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩
  let p102 : Equiv.Perm (Fin 3) :=
    ⟨![1, 0, 2], ![1, 0, 2], fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩
  let p120 : Equiv.Perm (Fin 3) :=
    ⟨![1, 2, 0], ![2, 0, 1], fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩
  let p201 : Equiv.Perm (Fin 3) :=
    ⟨![2, 0, 1], ![1, 2, 0], fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩
  let p210 : Equiv.Perm (Fin 3) :=
    ⟨![2, 1, 0], ![2, 1, 0], fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩
  by_cases h01 : key 0 ≤ key 1
  · by_cases h12 : key 1 ≤ key 2
    · exact ⟨p012, h01, h12⟩
    · by_cases h02 : key 0 ≤ key 2
      · exact ⟨p021, by dsimp [p021]; omega, by dsimp [p021]; omega⟩
      · exact ⟨p201, by dsimp [p201]; omega, by dsimp [p201]; omega⟩
  · by_cases h02 : key 0 ≤ key 2
    · exact ⟨p102, by dsimp [p102]; omega, by dsimp [p102]; omega⟩
    · by_cases h12 : key 1 ≤ key 2
      · exact ⟨p120, by dsimp [p120]; omega, by dsimp [p120]; omega⟩
      · exact ⟨p210, by dsimp [p210]; omega, by dsimp [p210]; omega⟩

private lemma normalize_i4_outside_cycle {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} (hm : 2 ≤ m) (hcyc : (cycleGraph (m + 4)).Free G) (hind : G.IndepSetFree 5)
    (f : Copy (cycleGraph (m + 3)) G) (y : Fin 4 → V)
    (hy_out : ∀ r, y r ∉ Set.range f) (hy_inj : Function.Injective y)
    (hy_ind : ∀ a b, a ≠ b → ¬ G.Adj (y a) (y b))
    (hle2 : ∀ r, (nbrList f (y r)).length ≤ 2) :
    ∃ (f' : Copy (cycleGraph (m + 3)) G) (y' : Fin 4 → V),
      Set.range f' = Set.range f ∧
      (∀ r, y' r ∉ Set.range f') ∧ Function.Injective y' ∧
      (∀ a b, a ≠ b → ¬ G.Adj (y' a) (y' b)) ∧
      nbrList f' (y' 0) ∈ m0Lists m ∧
      (∀ r : Fin 3, nbrList f' (y' r.succ) ∈ validNbrLists m) ∧
      nbrKey (m + 3) (nbrList f' (y' 1)) ≤ nbrKey (m + 3) (nbrList f' (y' 2)) ∧
      nbrKey (m + 3) (nbrList f' (y' 2)) ≤ nbrKey (m + 3) (nbrList f' (y' 3)) := by
  have hex2 : ∃ r₀ : Fin 4, (nbrList f (y r₀)).length = 2 := by
    by_contra! hall1
    have hcov := coversAllBool_of_indepSetFree hind f y hy_out hy_inj hy_ind
    let U := (nbrList f (y 0)) ++ (nbrList f (y 1)) ++ (nbrList f (y 2)) ++ (nbrList f (y 3))
    have hUlen : U.length ≤ 4 := by
      simp only [U, List.length_append]
      have h0 : (nbrList f (y 0)).length ≤ 1 := by have := hle2 0; have := hall1 0; omega
      have h1 : (nbrList f (y 1)).length ≤ 1 := by have := hle2 1; have := hall1 1; omega
      have h2 : (nbrList f (y 2)).length ≤ 1 := by have := hle2 2; have := hall1 2; omega
      have h3 : (nbrList f (y 3)).length ≤ 1 := by have := hle2 3; have := hall1 3; omega
      omega
    have hsub : ∀ i : Fin (m + 3), i ∈ U := fun i ↦ by
      rcases coversAllBool_eq_true_iff.mp hcov i with ⟨r, hmem⟩
      fin_cases r
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hmem))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hmem))
      · exact List.mem_append_left _ (List.mem_append_right _ hmem)
      · exact List.mem_append_right _ hmem
    have hsub_fin : (Finset.univ : Finset (Fin (m + 3))) ⊆ U.toFinset :=
      fun i _ ↦ List.mem_toFinset.mpr (hsub i)
    have hle_card : m + 3 ≤ U.length := by
      have h1 := (Finset.card_le_card hsub_fin).trans (List.toFinset_card_le U)
      rw [Finset.card_univ, Fintype.card_fin] at h1; exact h1
    omega
  obtain ⟨r₀, hr₀⟩ := hex2
  rcases h12 : nbrList f (y r₀) with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · simp [h12] at hr₀
  · simp [h12] at hr₀
  · have ha_adj : G.Adj (y r₀) (f a) := (mem_nbrList_iff f (y r₀) a).mp (h12 ▸ by simp)
    have hb_adj : G.Adj (y r₀) (f b) := (mem_nbrList_iff f (y r₀) b).mp (h12 ▸ by simp)
    have hab : a ≠ b := fun h ↦ by
      have hnd : (nbrList f (y r₀)).Nodup := (List.nodup_finRange _).filter _
      rw [h12, h] at hnd; simp at hnd
    have hb1 : b ≠ a + 1 := fun h ↦ lemma5a_fin hcyc f (hy_out r₀) a ⟨ha_adj, h ▸ hb_adj⟩
    have ha1 : a ≠ b + 1 := fun h ↦ lemma5a_fin hcyc f (hy_out r₀) b ⟨hb_adj, h ▸ ha_adj⟩
    have hrot : ∃ (s : Fin (m + 3)) (d : ℕ) (hd : d < m + 3),
        2 ≤ d ∧ d ≤ (m + 3) / 2 ∧
        G.Adj (y r₀) (rotateCycleCopy f s 0) ∧
        G.Adj (y r₀) (rotateCycleCopy f s ⟨d, hd⟩) := by
      by_cases hba : (b - a).val ≤ (m + 3) / 2
      · have hd2 : 2 ≤ (b - a).val := by
          by_contra! hlt
          rcases (by omega : (b - a).val = 0 ∨ (b - a).val = 1) with h0 | h1
          · exact hab (sub_eq_zero.mp (Fin.ext h0)).symm
          · exact hb1 ((eq_add_of_sub_eq (Fin.ext h1)).trans (add_comm _ _))
        refine ⟨a, (b - a).val, (b - a).isLt, hd2, hba, by simpa using ha_adj, ?_⟩
        have heq : a + ⟨(b - a).val, (b - a).isLt⟩ = b := add_sub_cancel a b
        simpa [heq] using hb_adj
      · have hsum : (b - a).val + (a - b).val = m + 3 := by
          have hz : (b - a) + (a - b) = 0 := by rw [sub_add_sub_cancel, sub_self]
          have hv := congrArg Fin.val hz
          rw [Fin.val_add, Fin.val_zero] at hv
          have hba_pos : 0 < (b - a).val :=
            Nat.pos_of_ne_zero fun h0 ↦ hab (sub_eq_zero.mp (Fin.ext h0)).symm
          have hab_pos : 0 < (a - b).val :=
            Nat.pos_of_ne_zero fun h0 ↦ hab (sub_eq_zero.mp (Fin.ext h0))
          have := (b - a).isLt; have := (a - b).isLt
          have hlt2 : (b - a).val + (a - b).val < 2 * (m + 3) := by omega
          rcases Nat.dvd_of_mod_eq_zero hv with ⟨_ | _ | q, hq⟩
          · omega
          · omega
          · rw [show q + 1 + 1 = q + 2 from rfl, Nat.mul_add] at hq
            omega
        have hab_le : (a - b).val ≤ (m + 3) / 2 := by omega
        have hd2 : 2 ≤ (a - b).val := by
          by_contra! hlt
          rcases (by omega : (a - b).val = 0 ∨ (a - b).val = 1) with h0 | h1
          · exact hab (sub_eq_zero.mp (Fin.ext h0))
          · exact ha1 ((eq_add_of_sub_eq (Fin.ext h1)).trans (add_comm _ _))
        refine ⟨b, (a - b).val, (a - b).isLt, hd2, hab_le, by simpa using hb_adj, ?_⟩
        have heq : b + ⟨(a - b).val, (a - b).isLt⟩ = a := add_sub_cancel b a
        simpa [heq] using ha_adj
    obtain ⟨s, d, hdlt, hd2, hdle, h0_adj, hd_adj⟩ := hrot
    let f' := rotateCycleCopy f s
    have hlen_eq : ∀ w, (nbrList f' w).length = (nbrList f w).length := fun w ↦ by
      rw [length_nbrList_eq_card, length_nbrList_eq_card]
      refine Finset.card_bij (fun i _ ↦ s + i)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h ↦ add_left_cancel h) fun j hj ↦
        ⟨j - s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [f', add_sub_cancel] using (Finset.mem_filter.mp hj).2⟩, add_sub_cancel s j⟩
    have hn0_eq : nbrList f' (y r₀) = [0, ⟨d, hdlt⟩] := by
      have hlen2 : (nbrList f' (y r₀)).length = 2 := (hlen_eq _).trans hr₀
      have hp' : (nbrList f' (y r₀)).Pairwise (· < ·) := by
        refine List.Pairwise.filter _ ?_
        rw [List.pairwise_iff_getElem]; intro i j _ _ hij; simp [hij]
      have hm0 : (0 : Fin (m + 3)) ∈ nbrList f' (y r₀) := (mem_nbrList_iff _ _ _).mpr h0_adj
      have hmd : (⟨d, hdlt⟩ : Fin (m + 3)) ∈ nbrList f' (y r₀) :=
        (mem_nbrList_iff _ _ _).mpr hd_adj
      rcases hlist : nbrList f' (y r₀) with _ | ⟨x, _ | ⟨z, _ | _⟩⟩
      · simp [hlist] at hlen2
      · simp [hlist] at hlen2
      · rw [hlist] at hp' hm0 hmd
        have hxz : x < z := (List.pairwise_cons.mp hp').1 z List.mem_cons_self
        have h0d : (0 : Fin (m + 3)) < ⟨d, hdlt⟩ :=
          Fin.lt_def.mpr (by rw [Fin.val_zero]; change 0 < d; omega)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm0 hmd
        rcases hm0 with rfl | rfl <;> rcases hmd with h1 | h1
        · exact absurd h1 h0d.ne'
        · rw [h1]
        · rw [← h1] at hxz; exact absurd (lt_trans h0d hxz) (lt_irrefl _)
        · exact absurd h1.symm h0d.ne
      · simp [hlist] at hlen2
    let τ₀ : Equiv.Perm (Fin 4) := Equiv.swap 0 r₀
    obtain ⟨σ, hσ01, hσ12⟩ := exists_perm_fin3_sorted
      fun j : Fin 3 ↦ nbrKey (m + 3) (nbrList f' (y (τ₀ j.succ)))
    let π : Fin 4 → Fin 4 := fun r ↦
      if hr : r = 0 then τ₀ 0 else τ₀ (σ ⟨r.val - 1, by omega⟩).succ
    have hπ_inj : Function.Injective π := fun i j hij ↦ by
      dsimp [π] at hij
      split_ifs at hij with hi hj hj
      · exact hi.trans hj.symm
      · exact absurd (τ₀.injective hij) (Fin.succ_ne_zero _).symm
      · exact absurd (τ₀.injective hij) (Fin.succ_ne_zero _)
      · have hs := σ.injective (Fin.succ_inj.mp (τ₀.injective hij))
        have hv := congrArg Fin.val hs; dsimp at hv; omega
    let y' : Fin 4 → V := fun r ↦ y (π r)
    have hy'_out : ∀ r, y' r ∉ Set.range f' := fun r ↦ by
      rw [range_rotateCycleCopy]; exact hy_out (π r)
    have hy'_inj : Function.Injective y' := hy_inj.comp hπ_inj
    have hy'_ind : ∀ p q, p ≠ q → ¬ G.Adj (y' p) (y' q) :=
      fun p q hpq ↦ hy_ind _ _ (hπ_inj.ne hpq)
    have hm0_mem : nbrList f' (y' 0) ∈ m0Lists m := by
      have hy0 : y' 0 = y r₀ := by simp [y', π, τ₀]
      rw [hy0, hn0_eq]
      exact mem_m0Lists_of_bounds hd2 hdle hdlt
    have hvalid_succ : ∀ r : Fin 3, nbrList f' (y' r.succ) ∈ validNbrLists m := fun r ↦
      mem_validNbrLists hcyc f' (hy'_out r.succ) ((hlen_eq _).trans_le (hle2 (π r.succ)))
    exact ⟨f', y', range_rotateCycleCopy f s, hy'_out, hy'_inj, hy'_ind, hm0_mem, hvalid_succ,
      hσ01, hσ12⟩
  · simp [h12] at hr₀

private lemma verifyAllConfigsBool_sound {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} (hm : 2 ≤ m) (hcyc : (cycleGraph (m + 4)).Free G) (hind : G.IndepSetFree 5)
    (f : Copy (cycleGraph (m + 3)) G) (y : Fin 4 → V)
    (hy_out : ∀ r, y r ∉ Set.range f) (hy_inj : Function.Injective y)
    (hy_ind : ∀ a b, a ≠ b → ¬ G.Adj (y a) (y b))
    (hle2 : ∀ r, (nbrList f (y r)).length ≤ 2)
    {certs : List CertWitness}
    {survivors : List (List (Fin (m + 3)) × List (Fin (m + 3)) ×
      List (Fin (m + 3)) × List (Fin (m + 3)))}
    (hver : verifyAllConfigsBool m certs survivors = true) :
    ∃ (f' : Copy (cycleGraph (m + 3)) G) (y' : Fin 4 → V),
      Set.range f' = Set.range f ∧
      (∀ r, y' r ∉ Set.range f') ∧ Function.Injective y' ∧
      (∀ a b, a ≠ b → ¬ G.Adj (y' a) (y' b)) ∧
      (nbrList f' (y' 0), nbrList f' (y' 1), nbrList f' (y' 2), nbrList f' (y' 3)) ∈ survivors := by
  obtain ⟨f', y', hrng, hy'_out, hy'_inj, hy'_ind, hm0, hval, hk12, hk23⟩ :=
    normalize_i4_outside_cycle hm hcyc hind f y hy_out hy_inj hy_ind hle2
  let l₀ := nbrList f' (y' 0); let l₁ := nbrList f' (y' 1)
  let l₂ := nbrList f' (y' 2); let l₃ := nbrList f' (y' 3)
  have htup : tuple4 l₀ l₁ l₂ l₃ = fun r ↦ nbrList f' (y' r) := by
    ext r; fin_cases r <;> simp [l₀, l₁, l₂, l₃]
  have hp : ∀ a b : Fin 4, a ≠ b →
      pairOkBool m (tuple4 l₀ l₁ l₂ l₃ a) (tuple4 l₀ l₁ l₂ l₃ b) = true := by
    rw [htup]
    exact fun a b _ ↦ pairOkBool_of_lemma5c hcyc f' (hy'_out a) (hy'_out b)
  have hcov : coversAllBool m (tuple4 l₀ l₁ l₂ l₃) = true := by
    rw [htup]
    exact coversAllBool_of_indepSetFree hind f' y' hy'_out hy'_inj hy'_ind
  rcases verifyAllConfigsBool_elim hver (l₀ := l₀) (l₁ := l₁) (l₂ := l₂) (l₃ := l₃)
      hm0 (hval 0) (hval 1) (hval 2) hk12 hk23 hcov hp with
    ⟨_, _, hrc⟩ | hsurv
  · rw [htup] at hrc
    exact False.elim (false_of_certRefutesBool hcyc hind f' y' hy'_out hy'_inj hy'_ind hrc)
  · exact ⟨f', y', hrng, hy'_out, hy'_inj, hy'_ind, hsurv⟩

/-! ### 4. Concrete Certificates for $k \in \{5, 6, 7, 8\}$ and `8 ≤ n` $I_4$-Avoidance -/

/-- Classification of any 4-element independent set outside `C_5` in a `(C_6, I_5)`-free graph up
to rotation of the 5-cycle and permutation of the 4 vertices (Figures 5 and 6 of Lemma 7). -/
theorem classify_i4_outside_c5 {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcyc : (cycleGraph 6).Free G) (hind : G.IndepSetFree 5) (f : Copy (cycleGraph 5) G)
    (y : Fin 4 → V) (hy_out : ∀ r, y r ∉ Set.range f) (hy_inj : Function.Injective y)
    (hy_ind : ∀ a b, a ≠ b → ¬ G.Adj (y a) (y b)) :
    ∃ (f' : Copy (cycleGraph 5) G) (y' : Fin 4 → V),
      Set.range f' = Set.range f ∧
      (∀ r, y' r ∉ Set.range f') ∧ Function.Injective y' ∧
      (∀ a b, a ≠ b → ¬ G.Adj (y' a) (y' b)) ∧
      nbrList f' (y' 0) = [0, 2] ∧ nbrList f' (y' 1) = [1] ∧
      ((nbrList f' (y' 2) = [3] ∧ nbrList f' (y' 3) = [4]) ∨
       (nbrList f' (y' 2) = [3] ∧ nbrList f' (y' 3) = [2, 4]) ∨
       (nbrList f' (y' 2) = [4] ∧ nbrList f' (y' 3) = [0, 3])) := by
  have hle2 : ∀ r, (nbrList f (y r)).length ≤ 2 := fun r ↦ by
    have hlt4 : (nbrList f (y r)).length < 4 := by
      rw [length_nbrList_eq_card]
      exact lemma5d_repaired (n := 6) (m := 5) (by omega) hcyc f hind (hy_out r)
    by_contra! hgt2
    have hlen3 : (nbrList f (y r)).length = 3 := by omega
    have hnd : (nbrList f (y r)).Nodup := (List.nodup_finRange 5).filter _
    rcases hl : nbrList f (y r) with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
    · simp [hl] at hlen3
    · simp [hl] at hlen3
    · simp [hl] at hlen3
    · rw [hl] at hnd
      have hab : a ≠ b := fun h ↦ by simp [h] at hnd
      have hac : a ≠ c := fun h ↦ by simp [h] at hnd
      have hbc : b ≠ c := fun h ↦ by simp [h] at hnd
      have ha : G.Adj (y r) (f a) := (mem_nbrList_iff _ _ _).mp (hl ▸ by simp)
      have hb : G.Adj (y r) (f b) := (mem_nbrList_iff _ _ _).mp (hl ▸ by simp)
      have hc : G.Adj (y r) (f c) := (mem_nbrList_iff _ _ _).mp (hl ▸ by simp)
      have hno : ∀ u v : Fin 5, G.Adj (y r) (f u) → G.Adj (y r) (f v) → v ≠ u + 1 :=
        fun u v hu hv h ↦ lemma5a_fin (m := 2) hcyc f (hy_out r) u ⟨hu, h ▸ hv⟩
      have hba1 := hno a b ha hb; have hab1 := hno b a hb ha
      have hca1 := hno a c ha hc; have hac1 := hno c a hc ha
      have hcb1 := hno b c hb hc; have hbc1 := hno c b hc hb
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
    · simp [hl] at hlen3
  obtain ⟨f', y', hrng, hy'_out, hy'_inj, hy'_ind, hmem⟩ :=
    verifyAllConfigsBool_sound (m := 2) (by omega) hcyc hind f y hy_out hy_inj hy_ind hle2
      verify_k5
  exact ⟨f', y', hrng, hy'_out, hy'_inj, hy'_ind, survivorsK5_elim hmem⟩

/-- Classification of any 4-element independent set outside `C_6` with at most 2 cycle neighbors
per vertex in a `(C_7, I_5)`-free graph up to rotation of `C_6` and permutation of the 4 vertices
(Figure 11 of Lemma 8). -/
theorem classify_i4_outside_c6_le2 {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcyc : (cycleGraph 7).Free G) (hind : G.IndepSetFree 5) (f : Copy (cycleGraph 6) G)
    (y : Fin 4 → V) (hy_out : ∀ r, y r ∉ Set.range f) (hy_inj : Function.Injective y)
    (hy_ind : ∀ a b, a ≠ b → ¬ G.Adj (y a) (y b))
    (hle2 : ∀ r, (nbrList f (y r)).length ≤ 2) :
    ∃ (f' : Copy (cycleGraph 6) G) (y' : Fin 4 → V),
      Set.range f' = Set.range f ∧
      (∀ r, y' r ∉ Set.range f') ∧ Function.Injective y' ∧
      (∀ a b, a ≠ b → ¬ G.Adj (y' a) (y' b)) ∧
      nbrList f' (y' 0) = [0, 2] ∧ nbrList f' (y' 1) = [1] ∧
      nbrList f' (y' 2) = [4] ∧ nbrList f' (y' 3) = [3, 5] := by
  obtain ⟨f', y', hrng, hy'_out, hy'_inj, hy'_ind, hmem⟩ :=
    verifyAllConfigsBool_sound (m := 3) (by omega) hcyc hind f y hy_out hy_inj hy_ind hle2
      verify_k6
  exact ⟨f', y', hrng, hy'_out, hy'_inj, hy'_ind, survivorsK6_elim hmem⟩

private lemma extract_y4_of_not_indepSetFree4 {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {f : Copy (cycleGraph k) G} {T : Finset ↑((Set.range f)ᶜ : Set V)}
    (hT : (G.induce ((Set.range f)ᶜ : Set V)).IsNIndepSet 4 T) :
    ∃ y : Fin 4 → V, (∀ r, y r ∉ Set.range f) ∧ Function.Injective y ∧
      (∀ a b, a ≠ b → ¬ G.Adj (y a) (y b)) := by
  let e : Fin 4 ≃ T := (Fintype.equivFinOfCardEq (by simp [hT.card_eq])).symm
  refine ⟨fun r ↦ (e r).1.1, fun r ↦ (e r).1.2,
    fun a b h ↦ e.injective (Subtype.ext (Subtype.ext h)), fun a b hab hadj ↦ ?_⟩
  exact hT.isIndepSet (e a).2 (e b).2 (fun h ↦ hab (e.injective (Subtype.ext h))) hadj

private lemma hle2_of_eight_le {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (hn : 8 ≤ n) (hcyc : (cycleGraph n).Free G) (hind : G.IndepSetFree 5)
    (f : Copy (cycleGraph (n - 1)) G) (y : Fin 4 → V)
    (hy_out : ∀ r, y r ∉ Set.range f) (hy_inj : Function.Injective y)
    (hy_ind : ∀ a b, a ≠ b → ¬ G.Adj (y a) (y b)) (r : Fin 4) :
    (nbrList f (y r)).length ≤ 2 := by
  rw [length_nbrList_eq_card]
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 r
  have h := lemma5d_repaired_tight hn hcyc hind f
    (hy_out (σ 0)) (hy_out (σ 1)) (hy_out (σ 2)) (hy_out (σ 3))
    (hy_inj.ne (σ.injective.ne (by decide))) (hy_inj.ne (σ.injective.ne (by decide)))
    (hy_inj.ne (σ.injective.ne (by decide))) (hy_inj.ne (σ.injective.ne (by decide)))
    (hy_inj.ne (σ.injective.ne (by decide))) (hy_inj.ne (σ.injective.ne (by decide)))
    (hy_ind _ _ (σ.injective.ne (by decide))) (hy_ind _ _ (σ.injective.ne (by decide)))
    (hy_ind _ _ (σ.injective.ne (by decide))) (hy_ind _ _ (σ.injective.ne (by decide)))
    (hy_ind _ _ (σ.injective.ne (by decide))) (hy_ind _ _ (σ.injective.ne (by decide)))
  simpa [σ] using h

/-- For every `n ≥ 8`, in any `(C_n, I_5)`-free graph `G`, the induced subgraph outside a copy of
`C_{n-1}` is `I_4`-free (Cases 1–3 of Lemma 8). -/
theorem indepSetFree_four_outside_cycle_of_eight_le {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (hn : 8 ≤ n) (hcyc : (cycleGraph n).Free G) (hind : G.IndepSetFree 5)
    (f : Copy (cycleGraph (n - 1)) G) :
    (G.induce (Set.range f)ᶜ).IndepSetFree 4 := by
  classical
  intro T hT
  obtain ⟨y, hy_out, hy_inj, hy_ind⟩ := extract_y4_of_not_indepSetFree4 hT
  have hle2 := hle2_of_eight_le hn hcyc hind f y hy_out hy_inj hy_ind
  rcases (by omega : n = 8 ∨ n = 9 ∨ 10 ≤ n) with rfl | rfl | hn10
  · obtain ⟨_, _, _, _, _, _, hmem⟩ :=
      verifyAllConfigsBool_sound (m := 4) (by omega) hcyc hind f y hy_out hy_inj hy_ind hle2
        verify_k7
    exact List.not_mem_nil hmem
  · obtain ⟨_, _, _, _, _, _, hmem⟩ :=
      verifyAllConfigsBool_sound (m := 5) (by omega) hcyc hind f y hy_out hy_inj hy_ind hle2
        verify_k8
    exact List.not_mem_nil hmem
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
    change Copy (cycleGraph (m + 6 + 3)) G at f
    have hcov := coversAllBool_of_indepSetFree (m := m + 6) hind f y hy_out hy_inj hy_ind
    let U := (nbrList f (y 0)) ++ (nbrList f (y 1)) ++ (nbrList f (y 2)) ++ (nbrList f (y 3))
    have hUlen : U.length ≤ 8 := by
      simp only [U, List.length_append]
      have h0 := hle2 0; have h1 := hle2 1; have h2 := hle2 2; have h3 := hle2 3; omega
    have hsub : ∀ i : Fin (m + 6 + 3), i ∈ U := fun i ↦ by
      rcases coversAllBool_eq_true_iff.mp hcov i with ⟨r, hmem⟩
      fin_cases r
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hmem))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hmem))
      · exact List.mem_append_left _ (List.mem_append_right _ hmem)
      · exact List.mem_append_right _ hmem
    have hsub_fin : (Finset.univ : Finset (Fin (m + 6 + 3))) ⊆ U.toFinset :=
      fun i _ ↦ List.mem_toFinset.mpr (hsub i)
    have hle_card : m + 6 + 3 ≤ U.length := by
      have h1 := (Finset.card_le_card hsub_fin).trans (List.toFinset_card_le U)
      rw [Finset.card_univ, Fintype.card_fin] at h1; exact h1
    omega

end

end Papers.arxiv_1901_04802
