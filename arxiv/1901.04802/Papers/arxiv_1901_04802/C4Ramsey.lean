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

/-!
# Ramsey Numbers $r(C_4, K_k)$ ($k \le 5$) and Star-Critical Lower Bound $r_*(C_4, K_5) \ge 13$

This module formalizes the small $(C_4, K_k)$ Ramsey numbers and uniqueness/criticality results
used for Theorem 1 ($n = 4$) and Lemma 9(a) of Jayawardene (`arXiv:1901.04802`):
- `c4_free_pairwise_disjoint_outside`, `c4_free_sum_choose_deg_le`, and
  `c4_free_neighbor_no_P3`: neighborhood disjointness, degree-choose-2 sum bound, and
  $P_3$-freeness of open neighborhoods in $C_4$-free graphs.
- `edgeRamseyNumber₂_cycleGraph_four_top_three`: $r(C_4, K_3) = 7$.
- `c4_free_indepSetFree_three_six` and `edgeRamseyNumber₂_cycleGraph_four_top_four`:
  $2K_3$/$2K_3 + e$ decomposition on $6$ vertices and $r(C_4, K_4) = 10$.
- `R13_cycleGraph_four_free`, `R13_indepSetFree_five`, and
  `edgeRamseyNumber₂_cycleGraph_four_top_five`: $r(C_4, K_5) = 14$.
- `iso_R13_of_cycleGraph_four_free_indepSetFree_five`: uniqueness of $R_{13}$.
- `R13Star_cycleGraph_four_free`, `R13Star_not_starCriticalHost_ramsey`, and
  `starCriticalRamseyNumber₂_cycleGraph_four_top_five_ge`: $r_*(C_4, K_5) \ge 13$.
-/

namespace Papers.arxiv_1901_04802

open SimpleGraph
open scoped Papers.arxiv_1901_04802

public section

/-! ### 1. Fast Decidable Checkers and Small Independent-Set Helpers -/

/-- Fast neighbor-filtered `Bool` checker detecting two vertices with `≥ 2` common neighbors. -/
private def hasCommonNeighborPair {n : ℕ} (adj : Fin n → Fin n → Bool) : Bool :=
  (List.finRange n).any fun a ↦
    let na := (List.finRange n).filter (adj a)
    (List.finRange n).any fun c ↦ decide (a.val < c.val) && (1 < na.countP (adj c))

private theorem cycleGraph_four_free_of_hasCommonNeighborPair_eq_false {n : ℕ}
    {G : SimpleGraph (Fin n)} {adj : Fin n → Fin n → Bool}
    (hadj : ∀ i j, G.Adj i j → adj i j = true)
    (hchk : hasCommonNeighborPair adj = false) : (cycleGraph 4).Free G := by
  rintro ⟨f⟩
  have h01 := f.toHom.map_rel (by decide : (cycleGraph 4).Adj 0 1)
  have h12 := f.toHom.map_rel (by decide : (cycleGraph 4).Adj 1 2)
  have h23 := f.toHom.map_rel (by decide : (cycleGraph 4).Adj 2 3)
  have h30 := f.toHom.map_rel (by decide : (cycleGraph 4).Adj 3 0)
  have h02 := f.injective.ne (by decide : (0 : Fin 4) ≠ 2)
  have h13 := f.injective.ne (by decide : (1 : Fin 4) ≠ 3)
  have key : ∀ a c : Fin n, a.val < c.val →
      ∀ b d : Fin n, b ≠ d → G.Adj a b → G.Adj a d → G.Adj c b → G.Adj c d → False := by
    intro a c hac b d hbd hab had hcb hcd
    have hle := (Finset.card_le_card (s := ({b, d} : Finset (Fin n)))
      (t := (((List.finRange n).filter (adj a)).filter (adj c)).toFinset) fun x hx ↦ by
        rw [List.mem_toFinset, List.mem_filter, List.mem_filter]
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ⟨⟨List.mem_finRange _, hadj a _ hab⟩, hadj c _ hcb⟩
        · rw [Finset.mem_singleton.mp hx]
          exact ⟨⟨List.mem_finRange _, hadj a _ had⟩, hadj c _ hcd⟩).trans
      (List.toFinset_card_le _)
    rw [Finset.card_pair hbd, ← List.countP_eq_length_filter] at hle
    exact Bool.false_ne_true (hchk ▸ by
      simp only [hasCommonNeighborPair, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨a, List.mem_finRange a, c, List.mem_finRange c, hac, by omega⟩)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h02) with h | h
  · exact key (f 0) (f 2) h (f 1) (f 3) h13 h01 h30.symm h12.symm h23
  · exact key (f 2) (f 0) h (f 1) (f 3) h13 h12.symm h23 h01 h30.symm

/-- Structural helper for `hasIndepSetAux`, pruning whenever `< k + 1` vertices remain. -/
private def hasIndepSetGo {n : ℕ} (adj : Fin n → Fin n → Bool)
    (sub : List (Fin n) → Bool) (k : ℕ) : List (Fin n) → Bool
  | [] => false
  | x :: xs =>
      if xs.length < k then false
      else sub (xs.filter fun y ↦ !adj x y) || hasIndepSetGo adj sub k xs

/-- Purely structural neighbor-filtered `Bool` checker for an independent set of size `k`. -/
private def hasIndepSetAux {n : ℕ} (adj : Fin n → Fin n → Bool) : ℕ → List (Fin n) → Bool
  | 0, _ => true
  | k + 1, xs => hasIndepSetGo adj (hasIndepSetAux adj k) k xs

private theorem hasIndepSetGo_eq_true {n : ℕ} {G : SimpleGraph (Fin n)}
    {adj : Fin n → Fin n → Bool} (hadj : ∀ i j, adj i j = true → G.Adj i j)
    {sub : List (Fin n) → Bool} {k : ℕ}
    (hsub_fn : ∀ (ys : List (Fin n)) (S' : Finset (Fin n)),
      G.IsNIndepSet k S' → (∀ v ∈ S', v ∈ ys) → sub ys = true) :
    ∀ (xs : List (Fin n)) (S : Finset (Fin n)),
      G.IsNIndepSet (k + 1) S → (∀ v ∈ S, v ∈ xs) → hasIndepSetGo adj sub k xs = true
  | [], S, hS, hsub => by
    rcases Finset.card_pos.mp (by rw [hS.card_eq]; omega) with ⟨v, hv⟩
    exact absurd (hsub v hv) (by simp)
  | x :: xs, S, hS, hsub => by
    have hle : k + 1 ≤ (x :: xs).length := hS.card_eq.symm.trans_le
      ((Finset.card_le_card fun v hv ↦ List.mem_toFinset.mpr (hsub v hv)).trans
        (List.toFinset_card_le _))
    have hnot : ¬ xs.length < k := by simp only [List.length_cons] at hle; omega
    simp only [hasIndepSetGo, hnot, ↓reduceIte, Bool.or_eq_true]
    by_cases hx : x ∈ S
    · left
      refine hsub_fn (xs.filter fun y ↦ !adj x y) (S.erase x) ⟨fun a ha b hb hab ↦
        hS.isIndepSet (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) hab, by
        rw [Finset.card_erase_of_mem hx, hS.card_eq]; simp⟩ fun v hv ↦ ?_
      rcases Finset.mem_erase.mp hv with ⟨hvne, hvS⟩
      refine List.mem_filter.mpr ⟨(List.mem_cons.mp (hsub v hvS)).resolve_left hvne, ?_⟩
      rw [Bool.not_eq_true', Bool.eq_false_iff]
      exact fun ht ↦ hS.isIndepSet hx hvS hvne.symm (hadj x v ht)
    · right; exact hasIndepSetGo_eq_true hadj hsub_fn xs S hS fun v hv ↦
        (List.mem_cons.mp (hsub v hv)).resolve_left (fun h ↦ hx (h ▸ hv))

private theorem hasIndepSetAux_eq_true_of_isNIndepSet {n : ℕ} {G : SimpleGraph (Fin n)}
    {adj : Fin n → Fin n → Bool} (hadj : ∀ i j, adj i j = true → G.Adj i j) :
    ∀ (k : ℕ) (xs : List (Fin n)) (S : Finset (Fin n)),
      G.IsNIndepSet k S → (∀ v ∈ S, v ∈ xs) → hasIndepSetAux adj k xs = true
  | 0, _, _, _, _ => rfl
  | k + 1, xs, S, hS, hsub => hasIndepSetGo_eq_true hadj
      (fun ys S' hS' hsub' ↦ hasIndepSetAux_eq_true_of_isNIndepSet hadj k ys S' hS' hsub')
      xs S hS hsub

private theorem indepSetFree_of_hasIndepSetAux_eq_false {n k : ℕ}
    {G : SimpleGraph (Fin n)} {adj : Fin n → Fin n → Bool}
    (hadj : ∀ i j, adj i j = true → G.Adj i j)
    (hchk : hasIndepSetAux adj k (List.finRange n) = false) : G.IndepSetFree k :=
  fun S hS ↦ Bool.false_ne_true <| hchk ▸
    hasIndepSetAux_eq_true_of_isNIndepSet hadj k (List.finRange n) S hS
      (fun v _ ↦ List.mem_finRange v)

private theorem isNIndepSet_insert {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (v : V) {S : Finset V} (hv : v ∉ S) (hno : ∀ x ∈ S, ¬ G.Adj v x)
    (hS : G.IsNIndepSet k S) : G.IsNIndepSet (k + 1) (insert v S) :=
  ⟨fun a ha b hb hab ↦ by
    simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
    rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
    · exact absurd rfl hab
    · exact hno b hb'
    · exact fun h ↦ hno a ha' h.symm
    · exact hS.isIndepSet ha' hb' hab, by rw [Finset.card_insert_of_notMem hv, hS.card_eq]⟩

private theorem isNIndepSet_two {V : Type*} [DecidableEq V] {G : SimpleGraph V} (a b : V)
    (hab : a ≠ b) (h : ¬ G.Adj a b) : G.IsNIndepSet 2 {a, b} := by
  refine ⟨fun x hx y hy hxy ↦ ?_, Finset.card_pair hab⟩
  have hm (z) (hz : z ∈ ({a, b} : Finset V)) : z = a ∨ z = b := by simpa using hz
  rcases hm x hx with rfl | rfl <;> rcases hm y hy with rfl | rfl <;>
    first | exact absurd rfl hxy | exact h | exact fun h' ↦ h h'.symm

private theorem false_of_indep3 {V : Type*} {G : SimpleGraph V} (hind : G.IndepSetFree 3)
    (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : ¬ G.Adj a b) (h2 : ¬ G.Adj a c) (h3 : ¬ G.Adj b c) : False := by
  classical
  exact hind _ (isNIndepSet_insert a (by simp [hab, hac])
    (fun x hx ↦ by rcases (by simpa using hx : x = b ∨ x = c) with rfl | rfl <;> assumption)
    (isNIndepSet_two b c hbc h3))

private theorem false_of_indep4 {V : Type*} {G : SimpleGraph V} (hind : G.IndepSetFree 4)
    (a b c d : V) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (h12 : ¬ G.Adj a b) (h13 : ¬ G.Adj a c) (h14 : ¬ G.Adj a d)
    (h23 : ¬ G.Adj b c) (h24 : ¬ G.Adj b d) (h34 : ¬ G.Adj c d) : False := by
  classical
  exact hind _ (isNIndepSet_insert a (by simp [hab, hac, had])
    (fun x hx ↦ by
      rcases (by simpa using hx : x = b ∨ x = c ∨ x = d) with rfl | rfl | rfl <;> assumption)
    (isNIndepSet_insert b (by simp [hbc, hbd])
      (fun x hx ↦ by rcases (by simpa using hx : x = c ∨ x = d) with rfl | rfl <;> assumption)
      (isNIndepSet_two c d hcd h34)))

/-! ### 2. $C_4$-Free Structural Lemmas -/

/-- In a $C_4$-free graph, no $4$-cycle `a - b - c - d - a` with `a ≠ c` and `b ≠ d` exists. -/
private theorem c4_free_no_four_cycle {V : Type*} {G : SimpleGraph V}
    (hG : (cycleGraph 4).Free G) {a b c d : V} (hac : a ≠ c) (hbd : b ≠ d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a) : False := by
  refine hG ⟨⟨⟨![a, b, c, d], fun {i j} hij ↦ ?_⟩, fun i j hij ↦ ?_⟩⟩
  · fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | exact hab | exact hab.symm | exact hbc |
        exact hbc.symm | exact hcd | exact hcd.symm | exact hda | exact hda.symm
  · fin_cases i <;> fin_cases j <;> dsimp at hij <;>
      first | rfl | exact absurd hij hac | exact absurd hij hac.symm | exact absurd hij hbd |
        exact absurd hij hbd.symm | exact absurd hij (G.ne_of_adj hab) |
        exact absurd hij (G.ne_of_adj hab).symm | exact absurd hij (G.ne_of_adj hbc) |
        exact absurd hij (G.ne_of_adj hbc).symm | exact absurd hij (G.ne_of_adj hcd) |
        exact absurd hij (G.ne_of_adj hcd).symm | exact absurd hij (G.ne_of_adj hda) |
        exact absurd hij (G.ne_of_adj hda).symm

private theorem c4_free_induce {V : Type*} {G : SimpleGraph V}
    (hcyc : (cycleGraph 4).Free G) (S : Set V) : (cycleGraph 4).Free (G.induce S) :=
  fun ⟨f⟩ ↦ hcyc ⟨⟨⟨fun i ↦ (f i : V), fun h ↦ f.toHom.map_rel h⟩,
    Subtype.val_injective.comp f.injective⟩⟩

/-- In a $C_4$-free graph, any two distinct vertices have at most one common neighbor. -/
public theorem c4_free_common_neighbor_eq {V : Type*} {G : SimpleGraph V}
    (hG : (cycleGraph 4).Free G) {u w a b : V} (huw : u ≠ w)
    (hua : G.Adj u a) (hwa : G.Adj w a) (hub : G.Adj u b) (hwb : G.Adj w b) : a = b :=
  by_contra fun hab ↦ c4_free_no_four_cycle hG huw hab hua hwa.symm hwb hub.symm

/-- In a $C_4$-free graph, distinct neighbors `w₁, w₂` of `v` have disjoint neighborhoods
outside `insert v (G.neighborSet v)`. -/
public theorem c4_free_pairwise_disjoint_outside {V : Type*} {G : SimpleGraph V}
    (hG : (cycleGraph 4).Free G) (v : V) :
    (G.neighborSet v).PairwiseDisjoint
      fun w ↦ G.neighborSet w \ insert v (G.neighborSet v) := by
  intro w₁ hw₁ w₂ hw₂ hne; rw [Function.onFun, Set.disjoint_left]; intro z hz₁ hz₂
  exact hz₁.2 (by simp [c4_free_common_neighbor_eq hG hne hz₁.1 hz₂.1 hw₁.symm hw₂.symm])

/-- In a finite $C_4$-free graph, `∑ v, (G.degree v).choose 2 ≤ (Fintype.card V).choose 2`. -/
public theorem c4_free_sum_choose_deg_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : (cycleGraph 4).Free G) :
    ∑ v : V, (G.degree v).choose 2 ≤ (Fintype.card V).choose 2 := by
  classical
  have hdisj : ∀ v₁ ∈ (Finset.univ : Finset V), ∀ v₂ ∈ (Finset.univ : Finset V), v₁ ≠ v₂ →
      Disjoint (G.neighborFinset v₁).offDiag (G.neighborFinset v₂).offDiag := by
    intro v₁ _ v₂ _ hne; rw [Finset.disjoint_left]; rintro ⟨x, y⟩ hx₁ hx₂
    simp only [Finset.mem_offDiag, mem_neighborFinset] at hx₁ hx₂
    exact hne (c4_free_common_neighbor_eq hG hx₁.2.2 hx₁.1.symm hx₁.2.1.symm
      hx₂.1.symm hx₂.2.1.symm)
  have hcard :
      ∑ v : V, (G.neighborFinset v).offDiag.card ≤ (Finset.univ : Finset V).offDiag.card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card fun ⟨x, y⟩ hxy ↦ by
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_offDiag, true_and] at hxy ⊢
      exact hxy.choose_spec.2.2
  have hmul (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  have hcard' : 2 * ∑ v : V, (G.degree v).choose 2 ≤ Fintype.card V * (Fintype.card V - 1) := by
    rw [Finset.mul_sum]; simp only [hmul]
    simpa only [Finset.offDiag_card, Nat.mul_sub_one, card_neighborFinset_eq_degree,
      Finset.card_univ] using hcard
  rw [← hmul (Fintype.card V)] at hcard'; omega

/-- Every vertex in `G.induce (G.neighborSet v)` of a $C_4$-free graph has degree at most `1`. -/
public theorem c4_free_neighbor_degree_le_one {V : Type*} {G : SimpleGraph V}
    (hG : (cycleGraph 4).Free G) (v : V) (w : G.neighborSet v)
    [Fintype ((G.induce (G.neighborSet v)).neighborSet w)] :
    (G.induce (G.neighborSet v)).degree w ≤ 1 := by
  classical
  rw [← card_neighborFinset_eq_degree, Finset.card_le_one]
  intro u₁ hu₁ u₂ hu₂; rw [mem_neighborFinset] at hu₁ hu₂
  exact Subtype.ext (c4_free_common_neighbor_eq hG
    (G.ne_of_adj ((G.mem_neighborSet v w.1).mp w.2))
    ((G.mem_neighborSet v u₁.1).mp u₁.2) hu₁ ((G.mem_neighborSet v u₂.1).mp u₂.2) hu₂)

/-- In a finite $C_4$-free graph, `2 * (G.induce (G.neighborSet v)).edgeFinset.card ≤ G.degree v`.
-/
public theorem c4_free_twice_card_edgeFinset_neighbor_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : (cycleGraph 4).Free G) (v : V) :
    2 * (G.induce (G.neighborSet v)).edgeFinset.card ≤ G.degree v := by
  classical
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (G := G.induce (G.neighborSet v))
  have hle := Finset.sum_le_sum fun (w : G.neighborSet v) (_ : w ∈ Finset.univ) ↦
    c4_free_neighbor_degree_le_one hG v w
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    G.card_neighborSet_eq_degree] at hle; omega

/-- In a $C_4$-free graph, the open neighborhood of any vertex contains no $P_3$. -/
public theorem c4_free_neighbor_no_P3 {V : Type*} {G : SimpleGraph V}
    (hG : (cycleGraph 4).Free G) (v : V) :
    (pathGraph 3).Free (G.induce (G.neighborSet v)) := by
  rintro ⟨f⟩
  exact f.injective.ne (by decide : (0 : Fin 3) ≠ 2) (Subtype.ext
    (c4_free_common_neighbor_eq hG (G.ne_of_adj ((G.mem_neighborSet v _).mp (f 1).2))
      ((G.mem_neighborSet v _).mp (f 0).2) (f.toHom.map_rel (by decide : (pathGraph 3).Adj 1 0))
      ((G.mem_neighborSet v _).mp (f 2).2) (f.toHom.map_rel (by decide : (pathGraph 3).Adj 1 2))))

/-- Non-neighbors of a vertex in an `I_{k+1}`-free graph contain no `k`-independent set. -/
public theorem indepSetFree_finset_of_nonneighbors {V : Type*} {G : SimpleGraph V}
    {k : ℕ} (hind : G.IndepSetFree (k + 1)) (v : V) {S : Finset V}
    (hvS : v ∉ S) (hno : ∀ x ∈ S, ¬ G.Adj v x) : ∀ T ⊆ S, ¬ G.IsNIndepSet k T := by
  classical
  exact fun T hTS hT ↦ hind _ (isNIndepSet_insert v (fun h ↦ hvS (hTS h))
    (fun x hx ↦ hno x (hTS hx)) hT)

private theorem c4_free_indepSetFree_nonneighbors {V : Type*} {G : SimpleGraph V}
    (hcyc : (cycleGraph 4).Free G) {k : ℕ} (hind : G.IndepSetFree (k + 1)) (v : V) :
    (cycleGraph 4).Free (G.induce (insert v (G.neighborSet v))ᶜ) ∧
      (G.induce (insert v (G.neighborSet v))ᶜ).IndepSetFree k := by
  classical
  refine ⟨c4_free_induce hcyc _, fun S hS ↦ ?_⟩
  let e := Function.Embedding.subtype (fun x ↦ x ∈ (insert v (G.neighborSet v))ᶜ)
  have hSm : G.IsNIndepSet k (S.map e) := ⟨fun _ hx _ hy hxy ↦ by
    rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
    rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
    exact hS.isIndepSet hx' hy' (fun h ↦ hxy (congrArg Subtype.val h)), by simp [hS.card_eq]⟩
  exact hind _ (isNIndepSet_insert v
    (fun h ↦ let ⟨x, _, hx⟩ := Finset.mem_map.mp h
      by dsimp [e] at hx; exact (hx ▸ x.2) (Set.mem_insert v _))
    (fun _ hx hadj ↦ let ⟨y, _, hy⟩ := Finset.mem_map.mp hx
      by dsimp [e] at hy; exact (hy ▸ y.2) (Set.mem_insert_of_mem _ hadj)) hSm)

/-- Degree-Ramsey inequality for $C_4$-free, $I_{k+1}$-free graphs. -/
public theorem card_le_degree_add_ramsey {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcyc : (cycleGraph 4).Free G) {k : ℕ}
    (hind : G.IndepSetFree (k + 1)) (v : V) :
    Fintype.card V ≤
      G.degree v + edgeRamseyNumber₂ (cycleGraph 4) (⊤ : SimpleGraph (Fin k)) := by
  classical
  have ⟨hcyc', hind'⟩ := c4_free_indepSetFree_nonneighbors hcyc hind v
  have hlt := lt_edgeRamseyNumber₂_of_cycleGraph_free_indepSetFree hcyc' hind'
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype (insert v (G.neighborFinset v))ᶜ
    (fun x ↦ by simp [Set.mem_compl_iff, Set.mem_insert_iff, mem_neighborFinset])] at hlt
  have h1 : (insert v (G.neighborFinset v)).card = 1 + G.degree v := by
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
      card_neighborFinset_eq_degree, add_comm]
  have := Finset.card_add_card_compl (insert v (G.neighborFinset v)); omega

/-- Neighborhood degree-sum bound in a $C_4$-free graph. -/
public theorem c4_free_sum_neighbor_degrees_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : (cycleGraph 4).Free G) (v : V) :
    ∑ w ∈ G.neighborFinset v, G.degree w + 1 ≤
      2 * (G.induce (G.neighborSet v)).edgeFinset.card + Fintype.card V := by
  classical
  let N := G.neighborFinset v
  have hdeg (w : G.neighborSet v) : G.degree w.1 =
      1 + (G.induce (G.neighborSet v)).degree w + (G.neighborFinset w.1 \ insert v N).card := by
    have hB : (N ∩ G.neighborFinset w.1).card = (G.induce (G.neighborSet v)).degree w := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_bij
        (fun x hx ↦ ⟨x, (G.mem_neighborFinset v x).mp (Finset.mem_inter.mp hx).1⟩)
        (fun x hx ↦ (SimpleGraph.mem_neighborFinset _ w _).mpr
          ((G.mem_neighborFinset w.1 x).mp (Finset.mem_inter.mp hx).2))
        (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun x hm ↦ ⟨x.1, Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset v x.1).mpr x.2, (G.mem_neighborFinset w.1 x.1).mpr
            ((SimpleGraph.mem_neighborFinset _ w x).mp hm)⟩, rfl⟩)
    have hsp := Finset.card_sdiff_add_card_inter (G.neighborFinset w.1) (insert v N)
    rw [Finset.inter_comm, Finset.insert_inter_of_mem ((G.mem_neighborFinset _ _).mpr w.2.symm),
      Finset.card_insert_of_notMem fun h ↦ G.notMem_neighborFinset_self v (Finset.mem_inter.mp h).1,
      hB, card_neighborFinset_eq_degree] at hsp; omega
  let e : G.neighborSet v ≃ N := Equiv.subtypeEquivRight fun x ↦ (G.mem_neighborFinset v x).symm
  have hcoe (f : V → ℕ) : ∑ w ∈ N, f w = ∑ w : G.neighborSet v, f w.1 :=
    (Finset.sum_coe_sort N f).symm.trans (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
  have hsum : ∑ w ∈ N, G.degree w = N.card + 2 * (G.induce (G.neighborSet v)).edgeFinset.card +
      ∑ w ∈ N, (G.neighborFinset w \ insert v N).card := by
    rw [hcoe, hcoe (fun w ↦ (G.neighborFinset w \ insert v N).card),
      Finset.sum_congr rfl fun w _ ↦ hdeg w, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, G.card_neighborSet_eq_degree,
      ← card_neighborFinset_eq_degree, smul_eq_mul, mul_one,
      SimpleGraph.sum_degrees_eq_twice_card_edges]
  have hbi : ∑ w ∈ N, (G.neighborFinset w \ insert v N).card ≤ (insert v N)ᶜ.card := by
    rw [← Finset.card_biUnion fun w₁ hw₁ w₂ hw₂ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      have hs := c4_free_pairwise_disjoint_outside hG v
        ((G.mem_neighborFinset v w₁).mp hw₁) ((G.mem_neighborFinset v w₂).mp hw₂) hne
      simp only [Finset.mem_sdiff, Finset.mem_insert, mem_neighborFinset, N] at hx₁ hx₂
      exact Set.disjoint_left.mp hs ⟨hx₁.1, by simp [hx₁.2]⟩ ⟨hx₂.1, by simp [hx₂.2]⟩]
    exact Finset.card_le_card fun z hz ↦ Finset.mem_compl.mpr
      (Finset.mem_sdiff.mp (Finset.mem_biUnion.mp hz).choose_spec.2).2
  have htot := Finset.card_add_card_compl (insert v N)
  rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v)] at htot
  dsimp only [N] at hsum hbi htot; omega

/-- Sum of induced neighborhood edge counts is divisible by 3 (double-counting triangles). -/
public theorem three_dvd_sum_neighbor_edges {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    3 ∣ ∑ v : V, (G.induce (G.neighborSet v)).edgeFinset.card := by
  classical
  let tris : Finset (Finset V) :=
    ((Finset.univ : Finset V).powersetCard 3).filter fun t ↦ G.IsClique (t : Set V)
  refine ⟨tris.card, ?_⟩
  have hlhs : 3 * tris.card = ∑ v : V, (tris.filter (v ∈ ·)).card := by
    have h2 : 3 * tris.card = ∑ t ∈ tris, ((Finset.univ : Finset V).filter (· ∈ t)).card := by
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun t ht ↦ by
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2.symm
    rw [h2]; simp only [Finset.card_eq_sum_ones, Finset.sum_filter]; exact Finset.sum_comm
  symm; rw [hlhs]; refine Finset.sum_congr rfl fun v _ ↦ Eq.symm ?_
  let f : Sym2 (G.neighborSet v) → Finset V :=
    Sym2.lift ⟨fun a b ↦ {v, a.1, b.1}, fun a b ↦ by ext x; simp; tauto⟩
  refine Finset.card_bij (fun e _ ↦ f e) ?_ ?_ ?_
  · rintro ⟨a, b⟩ he; rw [mem_edgeFinset] at he
    have hav := (G.mem_neighborSet v a.1).mp a.2; have hbv := (G.mem_neighborSet v b.1).mp b.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, ?_⟩, fun x hx y hy hxy ↦ ?_⟩, by simp [f]⟩
    · change ({v, a.1, b.1} : Finset V).card = 3
      rw [Finset.card_insert_of_notMem (by simp [G.ne_of_adj hav, G.ne_of_adj hbv]),
        Finset.card_pair (G.ne_of_adj he : a.1 ≠ b.1)]
    · simp only [f, Sym2.lift_mk, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all [G.adj_comm]
  · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq; rw [mem_edgeFinset] at h₁ h₂
    have hsub := congrArg (·.erase v) heq
    have hne (x : G.neighborSet v) : v ≠ x.1 := G.ne_of_adj ((G.mem_neighborSet v x.1).mp x.2)
    change ({v, a₁.1, b₁.1} : Finset V).erase v = ({v, a₂.1, b₂.1} : Finset V).erase v at hsub
    rw [Finset.erase_insert (by simp [hne a₁, hne b₁]),
      Finset.erase_insert (by simp [hne a₂, hne b₂])] at hsub
    have hm (x : G.neighborSet v) (hx : x.1 ∈ ({a₁.1, b₁.1} : Finset V)) : x = a₂ ∨ x = b₂ := by
      simpa [hsub, Subtype.ext_iff] using hx
    rcases hm a₁ (by simp) with rfl | rfl <;> rcases hm b₁ (by simp) with rfl | rfl <;>
      first | rfl | exact Sym2.eq_swap | exact absurd rfl ((G.induce _).ne_of_adj h₁)
  · intro t ht; simp only [tris, Finset.mem_filter, Finset.mem_powersetCard] at ht
    rcases ht with ⟨⟨⟨_, hcard⟩, hclq⟩, hvt⟩
    rcases Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hvt, hcard]) with ⟨a, b, hab, hte⟩
    have hae : a ∈ t.erase v := hte ▸ by simp
    have hbe : b ∈ t.erase v := hte ▸ by simp
    refine ⟨s(⟨a, (G.mem_neighborSet v a).mpr (hclq hvt (Finset.mem_of_mem_erase hae)
        (Finset.mem_erase.mp hae).1.symm)⟩,
      ⟨b, (G.mem_neighborSet v b).mpr (hclq hvt (Finset.mem_of_mem_erase hbe)
        (Finset.mem_erase.mp hbe).1.symm)⟩),
      mem_edgeFinset.mpr (hclq (Finset.mem_of_mem_erase hae) (Finset.mem_of_mem_erase hbe) hab),
      by change ({v, a, b} : Finset V) = t; rw [← hte, Finset.insert_erase hvt]⟩

/-! ### 3. Exact Ramsey Number $r(C_4, K_3) = 7$ -/

private theorem c4_free_indepSetFree_three_card_nonneighbors_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcyc : (cycleGraph 4).Free G)
    (hind : G.IndepSetFree 3) (v : V) : Fintype.card V ≤ G.degree v + 4 := by
  classical
  have ⟨hcyc', hind'⟩ := c4_free_indepSetFree_nonneighbors hcyc hind v
  have hle3 : (insert v (G.neighborFinset v))ᶜ.card ≤ 3 := by_contra fun hgt ↦ by
    have hlt : Fintype.card (Fin 4) ≤ Fintype.card ↑(insert v (G.neighborSet v))ᶜ := by
      rw [Fintype.card_fin, Fintype.card_of_subtype (insert v (G.neighborFinset v))ᶜ
        (fun x ↦ by simp [Set.mem_compl_iff, Set.mem_insert_iff, mem_neighborFinset])]; omega
    rcases Function.Embedding.nonempty_of_card_le hlt with ⟨emb⟩
    exact hcyc' ⟨⟨⟨emb, fun hij ↦ by_contra fun hnot ↦ hind' _ (isNIndepSet_two _ _
      (emb.injective.ne ((cycleGraph 4).ne_of_adj hij)) hnot)⟩, emb.injective⟩⟩
  have h1 : (insert v (G.neighborFinset v)).card = 1 + G.degree v := by
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
      card_neighborFinset_eq_degree, add_comm]
  have := Finset.card_add_card_compl (insert v (G.neighborFinset v)); omega

/-- Classical $(C_4, K_3)$ Ramsey number: $r(C_4, K_3) = 7$. -/
public theorem edgeRamseyNumber₂_cycleGraph_four_top_three :
    edgeRamseyNumber₂ (cycleGraph 4) (⊤ : SimpleGraph (Fin 3)) = 7 := by
  let es : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)]
  have hlb : 7 ≤ edgeRamseyNumber₂ (cycleGraph 4) (⊤ : SimpleGraph (Fin 3)) := by
    have hlt := lt_edgeRamseyNumber₂_of_cycleGraph_free_indepSetFree
      (cycleGraph_four_free_of_hasCommonNeighborPair_eq_false (G := mkEdgeListGraph 6 es)
        (adj := listAdjBool es) (fun _ _ ↦ mkEdgeListGraph_adj_iff_listAdjBool.mp) (by decide))
      (indepSetFree_of_hasIndepSetAux_eq_false (k := 3) (G := mkEdgeListGraph 6 es)
        (adj := listAdjBool es) (fun _ _ ↦ mkEdgeListGraph_adj_iff_listAdjBool.mpr) (by decide))
    rw [Nat.card_fin] at hlt; omega
  have hub : edgeRamseyNumber₂ (cycleGraph 4) (⊤ : SimpleGraph (Fin 3)) ≤ 7 := by
    rw [edgeRamseyNumber₂_le_iff]; by_contra hnot
    rcases not_isEdgeRamsey₂_top_iff_exists.mp hnot with ⟨G, hcyc, hind⟩; classical
    have hdeg3 (v : Fin 7) : 3 ≤ G.degree v := by
      have := c4_free_indepSetFree_three_card_nonneighbors_le hcyc hind v
      rw [Fintype.card_fin] at this; omega
    have hch_le : ∑ v : Fin 7, (G.degree v).choose 2 ≤ ∑ _v : Fin 7, 3 := by
      have h1 := c4_free_sum_choose_deg_le hcyc
      rw [Fintype.card_fin, show (7 : ℕ).choose 2 = 21 by decide] at h1
      simpa [Finset.sum_const, Finset.card_univ] using h1
    have hch_ge : ∀ v ∈ (Finset.univ : Finset (Fin 7)), 3 ≤ (G.degree v).choose 2 := fun v _ ↦
      le_trans (by decide : 3 ≤ Nat.choose 3 2) (Nat.choose_le_choose 2 (hdeg3 v))
    have hch_eq := (Finset.sum_eq_sum_iff_of_le hch_ge).mp
      (le_antisymm (Finset.sum_le_sum hch_ge) hch_le)
    have hdeg_eq : ∀ v : Fin 7, G.degree v = 3 := fun v ↦ by
      have hdv := hch_eq v (Finset.mem_univ v); have h3 := hdeg3 v; by_contra hne
      have h6 : 6 ≤ (G.degree v).choose 2 :=
        le_trans (by decide : 6 ≤ Nat.choose 4 2) (Nat.choose_le_choose 2 (by omega))
      omega
    have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (G := G)
    simp only [hdeg_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    omega
  omega

/-! ### 4. Classification of 6-Vertex $(C_4, I_3)$-Free Graphs and $r(C_4, K_4) = 10$ -/

/-- In a $C_4$-free graph, a vertex outside a triangle `T` has at most `1` neighbor in `T`. -/
private theorem c4_free_triangle_adj_unique {V : Type*} {G : SimpleGraph V}
    (hcyc : (cycleGraph 4).Free G) {T : Finset V} (hT : G.IsNClique 3 T)
    {w : V} (hwT : w ∉ T) {t₁ t₂ : V} (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T)
    (h1 : G.Adj w t₁) (h2 : G.Adj w t₂) : t₁ = t₂ := by
  classical
  have hle2 : (T ∩ {t₁, t₂}).card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
  have hs := Finset.card_sdiff_add_card_inter T {t₁, t₂}; have hcardT : T.card = 3 := hT.card_eq
  rcases Finset.card_pos.mp (by omega : 0 < (T \ {t₁, t₂}).card) with ⟨t₃, ht₃⟩
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at ht₃; push Not at ht₃
  exact c4_free_common_neighbor_eq hcyc (by intro h; subst h; exact hwT ht₃.1)
    h1 (hT.isClique ht₃.1 ht₁ ht₃.2.1) h2 (hT.isClique ht₃.1 ht₂ ht₃.2.2)

private theorem c4_free_card_inter_isNClique_three_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcyc : (cycleGraph 4).Free G)
    {T : Finset V} (hT : G.IsNClique 3 T) {w : V} (hwT : w ∉ T) :
    (G.neighborFinset w ∩ T).card ≤ 1 := by
  rw [Finset.card_le_one]; intro t₁ ht₁ t₂ ht₂
  simp only [Finset.mem_inter, mem_neighborFinset] at ht₁ ht₂
  exact c4_free_triangle_adj_unique hcyc hT hwT ht₁.2 ht₂.2 ht₁.1 ht₂.1

private theorem triangle_not_adj_of_adj {V : Type*} {G : SimpleGraph V}
    (hcyc : (cycleGraph 4).Free G) {T : Finset V} (hT : G.IsNClique 3 T)
    {w z z' : V} (hw : w ∉ T) (hz : z ∈ T) (hz' : z' ∈ T) (hzz' : z ≠ z')
    (hwz : G.Adj w z) : ¬ G.Adj w z' :=
  fun h ↦ hzz' (c4_free_triangle_adj_unique hcyc hT hw hz hz' hwz h)

private theorem triangle_split_two {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {T : Finset V} (hT : G.IsNClique 3 T) {u : V} (hu : u ∈ T) :
    ∃ p q : V, p ∈ T ∧ q ∈ T ∧ p ≠ q ∧ p ≠ u ∧ q ≠ u ∧ T = {u, p, q} := by
  rcases Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hu, hT.card_eq]) with
    ⟨p, q, hpq, hTe⟩
  have hp : p ∈ T.erase u := hTe ▸ by simp
  have hq : q ∈ T.erase u := hTe ▸ by simp
  exact ⟨p, q, Finset.mem_of_mem_erase hp, Finset.mem_of_mem_erase hq, hpq,
    (Finset.mem_erase.mp hp).1, (Finset.mem_erase.mp hq).1, by rw [← hTe, Finset.insert_erase hu]⟩

private theorem not_adj_of_common_v {V : Type*} {G : SimpleGraph V}
    (hcyc : (cycleGraph 4).Free G) {v p q z : V} (hpq : p ≠ q) (hvz : v ≠ z)
    (hvp : G.Adj v p) (hvq : G.Adj v q) (hpz : G.Adj p z) : ¬ G.Adj q z :=
  fun h ↦ hpq (c4_free_common_neighbor_eq hcyc hvz hvp hpz.symm hvq h.symm)

private theorem c4_free_disjoint_triangles_at_most_one_cross_edge {V : Type*} {G : SimpleGraph V}
    (hcyc : (cycleGraph 4).Free G) {A B : Finset V} (hA : G.IsNClique 3 A) (hB : G.IsNClique 3 B)
    (hAB : Disjoint A B) {x₁ x₂ y₁ y₂ : V} (hx₁ : x₁ ∈ A) (hx₂ : x₂ ∈ A)
    (hy₁ : y₁ ∈ B) (hy₂ : y₂ ∈ B) (h1 : G.Adj x₁ y₁) (h2 : G.Adj x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  classical
  by_cases hx : x₁ = x₂
  · subst hx; exact ⟨rfl, c4_free_triangle_adj_unique hcyc hB
      (fun h ↦ Finset.disjoint_left.mp hAB hx₁ h) hy₁ hy₂ h1 h2⟩
  · by_cases hy : y₁ = y₂
    · subst hy; exact ⟨c4_free_triangle_adj_unique hcyc hA
        (fun h ↦ Finset.disjoint_left.mp hAB h hy₁) hx₁ hx₂ h1.symm h2.symm, rfl⟩
    · exact absurd (c4_free_no_four_cycle hcyc
        (by intro h; subst h; exact Finset.disjoint_left.mp hAB hx₁ hy₂)
        (by intro h; subst h; exact Finset.disjoint_left.mp hAB hx₂ hy₁)
        h1 (hB.isClique hy₁ hy₂ hy) h2.symm (hA.isClique hx₂ hx₁ (Ne.symm hx))) False.elim

/-- Any $6$-vertex $C_4$-free, $I_3$-free graph partitions into two triangles $T_1, T_2$ with
at most one cross-edge between them (`2K_3` or `2K_3 + e`). -/
public theorem c4_free_indepSetFree_three_six {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hcard : Fintype.card V = 6)
    (hcyc : (cycleGraph 4).Free G) (hind : G.IndepSetFree 3) :
    ∃ T₁ T₂ : Finset V, Disjoint T₁ T₂ ∧ (∀ x : V, x ∈ T₁ ∨ x ∈ T₂) ∧
      G.IsNClique 3 T₁ ∧ G.IsNClique 3 T₂ ∧
      ∃ x₀ ∈ T₁, ∃ y₀ ∈ T₂, ∀ x ∈ T₁, ∀ y ∈ T₂, G.Adj x y → x = x₀ ∧ y = y₀ := by
  classical
  have hex2 : ∃ v : V, G.degree v = 2 := by_contra fun hno ↦ by
    have hdeg3 (v : V) : 3 ≤ G.degree v := Nat.lt_of_le_of_ne
      (by have := c4_free_indepSetFree_three_card_nonneighbors_le hcyc hind v; omega)
      fun h ↦ hno ⟨v, h.symm⟩
    rcases Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V) with ⟨v⟩
    have := c4_free_sum_neighbor_degrees_le hcyc v
    have := c4_free_twice_card_edgeFinset_neighbor_le hcyc v
    have : 3 * G.degree v ≤ ∑ w ∈ G.neighborFinset v, G.degree w := by
      simpa [Finset.sum_const, card_neighborFinset_eq_degree, mul_comm] using
        Finset.sum_le_sum fun w (_ : w ∈ G.neighborFinset v) ↦ hdeg3 w
    have := hdeg3 v; omega
  rcases hex2 with ⟨v, hv⟩; let N := G.neighborFinset v
  have hNc : N.card = 2 := by rw [← card_neighborFinset_eq_degree] at hv; exact hv
  rcases Finset.card_eq_two.mp hNc with ⟨a, b, hab, hNab⟩
  let T₁ : Finset V := insert v N; let T₂ : Finset V := T₁ᶜ
  have hT₁c : T₁.card = 3 := by
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v), hNc]
  have hT₂c : T₂.card = 3 := by
    have := Finset.card_add_card_compl T₁; change T₁.card + T₂.card = _ at this; omega
  have hT₂_clq : G.IsNClique 3 T₂ := ⟨fun x hx y hy hxy ↦ by_contra fun hnot ↦
    false_of_indep3 hind v x y
      (fun h ↦ (Finset.mem_compl.mp hx) (h ▸ Finset.mem_insert_self v N))
      (fun h ↦ (Finset.mem_compl.mp hy) (h ▸ Finset.mem_insert_self v N)) hxy
      (fun h ↦ (Finset.mem_compl.mp hx)
        (Finset.mem_insert_of_mem ((G.mem_neighborFinset v x).mpr h)))
      (fun h ↦ (Finset.mem_compl.mp hy)
        (Finset.mem_insert_of_mem ((G.mem_neighborFinset v y).mpr h)))
      hnot, hT₂c⟩
  have haT₁ : a ∈ T₁ := Finset.mem_insert_of_mem (hNab ▸ by simp)
  have hbT₁ : b ∈ T₁ := Finset.mem_insert_of_mem (hNab ▸ by simp)
  have ha_adj_b : G.Adj a b := by
    let U := G.neighborFinset a ∩ T₂ ∪ G.neighborFinset b ∩ T₂
    have hc1 (z) (hz : z ∈ T₁) :=
      c4_free_card_inter_isNClique_three_le_one hcyc hT₂_clq fun h ↦ (Finset.mem_compl.mp h) hz
    have := Finset.card_sdiff_add_card_inter T₂ U
    have : (T₂ ∩ U).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans
      ((Finset.card_union_le _ _).trans (add_le_add (hc1 a haT₁) (hc1 b hbT₁)))
    rcases Finset.card_pos.mp (by omega : 0 < (T₂ \ U).card) with ⟨w, hw⟩
    simp only [U, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, mem_neighborFinset] at hw
    push Not at hw
    exact by_contra fun hnab ↦ false_of_indep3 hind a b w hab
      (fun h ↦ (Finset.mem_compl.mp hw.1) (h ▸ haT₁))
      (fun h ↦ (Finset.mem_compl.mp hw.1) (h ▸ hbT₁))
      hnab (fun h ↦ hw.2.1 h hw.1) (fun h ↦ hw.2.2 h hw.1)
  have haN : G.Adj v a := (G.mem_neighborFinset v a).mp (by change a ∈ N; rw [hNab]; simp)
  have hbN : G.Adj v b := (G.mem_neighborFinset v b).mp (by change b ∈ N; rw [hNab]; simp)
  have hT₁_clq : G.IsNClique 3 T₁ := ⟨fun x hx y hy hxy ↦ by
    have hm (z) (hz : z ∈ T₁) : z = v ∨ z = a ∨ z = b := by simpa [T₁, hNab] using hz
    rcases hm x hx with rfl | rfl | rfl <;> rcases hm y hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | exact haN | exact haN.symm | exact hbN | exact hbN.symm |
        exact ha_adj_b | exact ha_adj_b.symm, hT₁c⟩
  refine ⟨T₁, T₂, disjoint_compl_right,
    fun x ↦ if hx : x ∈ T₁ then Or.inl hx else Or.inr (Finset.mem_compl.mpr hx),
    hT₁_clq, hT₂_clq, ?_⟩
  by_cases hex : ∃ x₀ ∈ T₁, ∃ y₀ ∈ T₂, G.Adj x₀ y₀
  · rcases hex with ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩
    exact ⟨x₀, hx₀, y₀, hy₀, fun x hx y hy hxy ↦
      c4_free_disjoint_triangles_at_most_one_cross_edge hcyc hT₁_clq hT₂_clq
        disjoint_compl_right hx hx₀ hy hy₀ hxy hxy₀⟩
  · rcases Finset.card_pos.mp (by omega : 0 < T₂.card) with ⟨y₀, hy₀⟩
    exact ⟨v, Finset.mem_insert_self v N, y₀, hy₀, fun x hx y hy hxy ↦
      absurd ⟨x, hx, y, hy, hxy⟩ hex⟩

/-- Finset version of `c4_free_indepSetFree_three_six`. -/
public theorem c4_free_indepSetFree_three_six_finset {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hcyc : (cycleGraph 4).Free G) {S : Finset V} (hcard : S.card = 6)
    (hind : ∀ T ⊆ S, ¬ G.IsNIndepSet 3 T) :
    ∃ T₁ T₂ : Finset V, T₁ ⊆ S ∧ T₂ ⊆ S ∧ Disjoint T₁ T₂ ∧ T₁ ∪ T₂ = S ∧
      G.IsNClique 3 T₁ ∧ G.IsNClique 3 T₂ ∧
      ∃ x₀ ∈ T₁, ∃ y₀ ∈ T₂, ∀ x ∈ T₁, ∀ y ∈ T₂, G.Adj x y → x = x₀ ∧ y = y₀ := by
  classical
  let e := Function.Embedding.subtype (fun x ↦ x ∈ (S : Set V))
  have hsub (T' : Finset ↑(S : Set V)) : T'.map e ⊆ S := fun _ hx ↦
    let ⟨x', _, hx'⟩ := Finset.mem_map.mp hx; hx' ▸ x'.2
  have hindS : (G.induce (S : Set V)).IndepSetFree 3 := fun T hT ↦ hind (T.map e) (hsub T)
    ⟨fun _ hx _ hy hxy ↦ by
      rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
      rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
      exact hT.isIndepSet hx' hy' (fun h ↦ hxy (congrArg Subtype.val h)), by simp [hT.card_eq]⟩
  rcases c4_free_indepSetFree_three_six (by simp [hcard]) (c4_free_induce hcyc _) hindS with
    ⟨T₁', T₂', hdisj', huniv', hT₁', hT₂', x₀', hx₀', y₀', hy₀', hcross'⟩
  have mk_clq (T' : Finset ↑(S : Set V)) (hT' : (G.induce (S : Set V)).IsNClique 3 T') :
      G.IsNClique 3 (T'.map e) := ⟨fun _ hx _ hy hxy ↦ by
    rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
    rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
    exact hT'.isClique hx' hy' (fun h ↦ hxy (congrArg Subtype.val h)), by simp [hT'.card_eq]⟩
  exact ⟨T₁'.map e, T₂'.map e, hsub T₁', hsub T₂', (Finset.disjoint_map e).mpr hdisj',
    Finset.ext fun z ↦ ⟨fun hz ↦ (Finset.mem_union.mp hz).elim (hsub T₁' ·) (hsub T₂' ·),
      fun hz ↦ (huniv' ⟨z, hz⟩).elim (fun h ↦ Finset.mem_union_left _
        (Finset.mem_map.mpr ⟨⟨z, hz⟩, h, rfl⟩))
        (fun h ↦ Finset.mem_union_right _ (Finset.mem_map.mpr ⟨⟨z, hz⟩, h, rfl⟩))⟩,
    mk_clq T₁' hT₁', mk_clq T₂' hT₂', x₀'.1, Finset.mem_map.mpr ⟨x₀', hx₀', rfl⟩,
    y₀'.1, Finset.mem_map.mpr ⟨y₀', hy₀', rfl⟩, fun _ hx _ hy hxy ↦ by
      rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
      rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
      exact ⟨congrArg Subtype.val (hcross' x' hx' y' hy' hxy).1,
        congrArg Subtype.val (hcross' x' hx' y' hy' hxy).2⟩⟩

/-- Every degree-3 vertex in a $C_4$-free graph has an isolated vertex in its open neighborhood. -/
public theorem exists_isolated_in_deg3_neighborhood {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcyc : (cycleGraph 4).Free G)
    {v : V} (hv : G.degree v = 3) :
    ∃ v₁ v₂ v₃ : V, v₁ ∈ G.neighborFinset v ∧ v₂ ∈ G.neighborFinset v ∧
      v₃ ∈ G.neighborFinset v ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
      (∀ z ∈ G.neighborFinset v, z = v₁ ∨ z = v₂ ∨ z = v₃) ∧
      (∀ w ∈ G.neighborFinset v, ¬ G.Adj v₃ w) := by
  classical
  have heN : (G.induce (G.neighborSet v)).edgeFinset.card ≤ 1 := by
    have := c4_free_twice_card_edgeFinset_neighbor_le hcyc v; omega
  have hex_iso : ∃ w₀ ∈ G.neighborFinset v, ∀ w ∈ G.neighborFinset v, ¬ G.Adj w₀ w := by
    by_contra hno; push Not at hno
    have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (G := G.induce (G.neighborSet v))
    have hle := Finset.sum_le_sum fun (w : G.neighborSet v) (_ : w ∈ Finset.univ) ↦
      (by rcases hno w.1 ((G.mem_neighborFinset v w.1).mpr w.2) with ⟨u, hu, hadj⟩
          exact Finset.card_pos.mpr ⟨⟨u, (G.mem_neighborFinset v u).mp hu⟩,
            (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩ :
        1 ≤ (G.induce (G.neighborSet v)).degree w)
    simp only [Finset.sum_const, Finset.card_univ, G.card_neighborSet_eq_degree, hv,
      smul_eq_mul, mul_one] at hle; omega
  rcases hex_iso with ⟨v₃, hv3, hv3_iso⟩
  rcases Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hv3,
      card_neighborFinset_eq_degree, hv]) with ⟨v₁, v₂, hv12, hNe⟩
  have hv1e : v₁ ∈ (G.neighborFinset v).erase v₃ := hNe ▸ by simp
  have hv2e : v₂ ∈ (G.neighborFinset v).erase v₃ := hNe ▸ by simp
  refine ⟨v₁, v₂, v₃, Finset.mem_of_mem_erase hv1e, Finset.mem_of_mem_erase hv2e, hv3, hv12,
    (Finset.mem_erase.mp hv1e).1, (Finset.mem_erase.mp hv2e).1, fun z hz ↦ ?_, hv3_iso⟩
  by_cases hz3 : z = v₃
  · exact Or.inr (Or.inr hz3)
  · have hz' := hNe ▸ Finset.mem_erase.mpr ⟨hz3, hz⟩; simp only [Finset.mem_insert,
      Finset.mem_singleton] at hz'; tauto

/-- Classical $(C_4, K_4)$ Ramsey number: $r(C_4, K_4) = 10$. -/
public theorem edgeRamseyNumber₂_cycleGraph_four_top_four :
    edgeRamseyNumber₂ (cycleGraph 4) (⊤ : SimpleGraph (Fin 4)) = 10 := by
  let es : List (ℕ × ℕ) :=
    [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 7), (6, 8), (7, 8)]
  have hlb : 10 ≤ edgeRamseyNumber₂ (cycleGraph 4) (⊤ : SimpleGraph (Fin 4)) := by
    have hlt := lt_edgeRamseyNumber₂_of_cycleGraph_free_indepSetFree
      (cycleGraph_four_free_of_hasCommonNeighborPair_eq_false (G := mkEdgeListGraph 9 es)
        (adj := listAdjBool es) (fun _ _ ↦ mkEdgeListGraph_adj_iff_listAdjBool.mp) (by decide))
      (indepSetFree_of_hasIndepSetAux_eq_false (k := 4) (G := mkEdgeListGraph 9 es)
        (adj := listAdjBool es) (fun _ _ ↦ mkEdgeListGraph_adj_iff_listAdjBool.mpr) (by decide))
    rw [Nat.card_fin] at hlt; omega
  have hub : edgeRamseyNumber₂ (cycleGraph 4) (⊤ : SimpleGraph (Fin 4)) ≤ 10 := by
    rw [edgeRamseyNumber₂_le_iff]; by_contra hnot
    rcases not_isEdgeRamsey₂_top_iff_exists.mp hnot with ⟨G, hcyc, hind⟩; classical
    have hdeg3 (v : Fin 10) : 3 ≤ G.degree v := by
      have := card_le_degree_add_ramsey hcyc hind v
      rw [Fintype.card_fin, edgeRamseyNumber₂_cycleGraph_four_top_three] at this; omega
    have hex3 : ∃ v : Fin 10, G.degree v = 3 := by_contra fun hno ↦ by
      have hdeg_eq4 (v : Fin 10) : G.degree v = 4 := by
        have hsum := c4_free_sum_neighbor_degrees_le hcyc v
        have he := c4_free_twice_card_edgeFinset_neighbor_le hcyc v
        have hge : 3 * G.degree v ≤ ∑ w ∈ G.neighborFinset v, G.degree w := by
          simpa [Finset.sum_const, card_neighborFinset_eq_degree, mul_comm] using
            Finset.sum_le_sum fun w (_ : w ∈ G.neighborFinset v) ↦ hdeg3 w
        have : G.degree v ≠ 3 := fun h ↦ hno ⟨v, h⟩
        rw [Fintype.card_fin] at hsum; have := hdeg3 v; omega
      have hsum := c4_free_sum_neighbor_degrees_le hcyc (0 : Fin 10)
      have he := c4_free_twice_card_edgeFinset_neighbor_le hcyc (0 : Fin 10)
      have hsum4 : ∑ w ∈ G.neighborFinset (0 : Fin 10), G.degree w = 16 := by
        simp [hdeg_eq4, Finset.sum_const, card_neighborFinset_eq_degree]
      rw [hsum4, Fintype.card_fin] at hsum; rw [hdeg_eq4 0] at he; omega
    rcases hex3 with ⟨v, hv⟩
    let N := G.neighborFinset v; let H : Finset (Fin 10) := (insert v N)ᶜ
    have hHcard : H.card = 6 := by
      have := Finset.card_add_card_compl (insert v N)
      rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
        card_neighborFinset_eq_degree, hv, Fintype.card_fin] at this
      change 4 + H.card = 10 at this; omega
    have hHind := indepSetFree_finset_of_nonneighbors hind v
      (fun h ↦ (Finset.mem_compl.mp h) (Finset.mem_insert_self v N)) fun x hx h ↦
      (Finset.mem_compl.mp hx) (Finset.mem_insert_of_mem ((G.mem_neighborFinset v x).mpr h))
    rcases c4_free_indepSetFree_three_six_finset hcyc hHcard hHind with
      ⟨T₁, T₂, hT₁H, hT₂H, hdisjT, hunivH, hT₁_clq, hT₂_clq, _, _, _, _, hcross⟩
    rcases exists_isolated_in_deg3_neighborhood hcyc hv with
      ⟨w₁, w₂, w₀, hw₁, hw₂, hw₀, hw12, hw01', hw02', _, hw₀_iso⟩
    have hw01 := hw01'.symm; have hw02 := hw02'.symm
    have hnot_T {T} (hTH : T ⊆ H) {w} (hw : w ∈ N) : w ∉ T := fun hwT ↦
      (Finset.mem_compl.mp (hTH hwT)) (Finset.mem_insert_of_mem hw)
    have hw₀_H : ∃ u₁ ∈ T₁, G.Adj w₀ u₁ ∧ ∃ u₂ ∈ T₂, G.Adj w₀ u₂ := by
      have hsub : G.neighborFinset w₀ ⊆
          insert v ((G.neighborFinset w₀ ∩ T₁) ∪ (G.neighborFinset w₀ ∩ T₂)) := fun x hx ↦ by
        rw [mem_neighborFinset] at hx; by_cases hxv : x = v
        · simp [hxv]
        · have hxH : x ∈ H := Finset.mem_compl.mpr fun h ↦
            (Finset.mem_insert.mp h).elim hxv (fun hN ↦ hw₀_iso x hN hx)
          rcases Finset.mem_union.mp (hunivH ▸ hxH) with h | h <;> simp [h, hx]
      have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have := Finset.card_union_le (G.neighborFinset w₀ ∩ T₁) (G.neighborFinset w₀ ∩ T₂)
      have := hdeg3 w₀; rw [card_neighborFinset_eq_degree] at *
      have := c4_free_card_inter_isNClique_three_le_one hcyc hT₁_clq (hnot_T hT₁H hw₀)
      have := c4_free_card_inter_isNClique_three_le_one hcyc hT₂_clq (hnot_T hT₂H hw₀)
      rcases Finset.card_pos.mp (by omega : 0 < (G.neighborFinset w₀ ∩ T₁).card) with ⟨u₁, hu₁⟩
      rcases Finset.card_pos.mp (by omega : 0 < (G.neighborFinset w₀ ∩ T₂).card) with ⟨u₂, hu₂⟩
      rw [Finset.mem_inter, mem_neighborFinset] at hu₁ hu₂
      exact ⟨u₁, hu₁.2, hu₁.1, u₂, hu₂.2, hu₂.1⟩
    rcases hw₀_H with ⟨u₁, hu₁T, hw₀u₁, u₂, hu₂T, hw₀u₂⟩
    have split_T {T} (hTH : T ⊆ H) (hT : G.IsNClique 3 T) (u : Fin 10) (hu : u ∈ T) :
        ∃ a b : Fin 10, a ∈ T ∧ b ∈ T ∧ a ≠ b ∧ a ≠ u ∧ b ≠ u ∧ ¬ G.Adj w₁ a := by
      rcases triangle_split_two hT hu with ⟨p, q, hpT, hqT, hpq, hpu, hqu, _⟩
      by_cases hwp : G.Adj w₁ p
      · exact ⟨q, p, hqT, hpT, hpq.symm, hqu, hpu,
          triangle_not_adj_of_adj hcyc hT (hnot_T hTH hw₁) hpT hqT hpq hwp⟩
      · exact ⟨p, q, hpT, hqT, hpq, hpu, hqu, hwp⟩
    rcases split_T hT₁H hT₁_clq u₁ hu₁T with ⟨a₁, b₁, ha₁T, hb₁T, hab₁, ha₁u, hb₁u, hw₁a₁⟩
    rcases split_T hT₂H hT₂_clq u₂ hu₂T with ⟨a₂, b₂, ha₂T, hb₂T, hab₂, ha₂u, hb₂u, hw₁a₂⟩
    have mk_I4 (w) (hw : w ∈ N) (hw0w : w₀ ≠ w) (hn0w : ¬ G.Adj w₀ w) {x y}
        (hx : x ∈ T₁) (hy : y ∈ T₂) (hxu : x ≠ u₁) (hyu : y ≠ u₂)
        (hnx : ¬ G.Adj w x) (hny : ¬ G.Adj w y) (hnxy : ¬ G.Adj x y) : False :=
      false_of_indep4 hind w₀ w x y hw0w (fun h ↦ hnot_T hT₁H hw₀ (h ▸ hx))
        (fun h ↦ hnot_T hT₂H hw₀ (h ▸ hy)) (fun h ↦ hnot_T hT₁H hw (h ▸ hx))
        (fun h ↦ hnot_T hT₂H hw (h ▸ hy)) (fun h ↦ Finset.disjoint_left.mp hdisjT hx (h ▸ hy))
        hn0w (triangle_not_adj_of_adj hcyc hT₁_clq (hnot_T hT₁H hw₀) hu₁T hx hxu.symm hw₀u₁)
        (triangle_not_adj_of_adj hcyc hT₂_clq (hnot_T hT₂H hw₀) hu₂T hy hyu.symm hw₀u₂)
        hnx hny hnxy
    by_cases ha : G.Adj a₁ a₂
    · have hxy := hcross a₁ ha₁T a₂ ha₂T ha
      have h12' : ¬ G.Adj a₁ b₂ := fun h ↦ hab₂ (hxy.2.trans (hcross a₁ ha₁T b₂ hb₂T h).2.symm)
      have h21' : ¬ G.Adj b₁ a₂ := fun h ↦ hab₁ (hxy.1.trans (hcross b₁ hb₁T a₂ ha₂T h).1.symm)
      have h22' : ¬ G.Adj b₁ b₂ := fun h ↦ hab₁ (hxy.1.trans (hcross b₁ hb₁T b₂ hb₂T h).1.symm)
      by_cases hb1 : G.Adj w₁ b₁ <;> by_cases hb2 : G.Adj w₁ b₂
      · have hvw1 := (G.mem_neighborFinset v w₁).mp hw₁
        have hvw2 := (G.mem_neighborFinset v w₂).mp hw₂
        exact mk_I4 w₂ hw₂ hw02 (hw₀_iso w₂ hw₂) hb₁T hb₂T hb₁u hb₂u
          (not_adj_of_common_v hcyc hw12 (fun e ↦ (Finset.mem_compl.mp (hT₁H hb₁T))
            (e ▸ Finset.mem_insert_self v N)) hvw1 hvw2 hb1)
          (not_adj_of_common_v hcyc hw12 (fun e ↦ (Finset.mem_compl.mp (hT₂H hb₂T))
            (e ▸ Finset.mem_insert_self v N)) hvw1 hvw2 hb2) h22'
      · exact mk_I4 w₁ hw₁ hw01 (hw₀_iso w₁ hw₁) ha₁T hb₂T ha₁u hb₂u hw₁a₁ hb2 h12'
      · exact mk_I4 w₁ hw₁ hw01 (hw₀_iso w₁ hw₁) hb₁T ha₂T hb₁u ha₂u hb1 hw₁a₂ h21'
      · exact mk_I4 w₁ hw₁ hw01 (hw₀_iso w₁ hw₁) hb₁T hb₂T hb₁u hb₂u hb1 hb2 h22'
    · exact mk_I4 w₁ hw₁ hw01 (hw₀_iso w₁ hw₁) ha₁T ha₂T ha₁u ha₂u hw₁a₁ hw₁a₂ ha
  exact le_antisymm hub hlb

/-! ### 5. Properties of $R_{13}$, $r(C_4, K_5) = 14$, and Uniqueness of $R_{13}$ -/

/-- $R_{13}$ is $C_4$-free. -/
public theorem R13_cycleGraph_four_free : (cycleGraph 4).Free R13 :=
  cycleGraph_four_free_of_hasCommonNeighborPair_eq_false (adj := listAdjBool edgesR13)
    (fun _ _ ↦ R13_adj_iff_listAdjBool.mp) (by decide)

/-- $R_{13}$ has no independent set of size `5`. -/
public theorem R13_indepSetFree_five : R13.IndepSetFree 5 :=
  indepSetFree_of_hasIndepSetAux_eq_false (adj := listAdjBool edgesR13)
    (fun _ _ ↦ R13_adj_iff_listAdjBool.mpr) (by decide)

/-- Classical $(C_4, K_5)$ Ramsey number: $r(C_4, K_5) = 14$. -/
public theorem edgeRamseyNumber₂_cycleGraph_four_top_five :
    edgeRamseyNumber₂ (cycleGraph 4) (⊤ : SimpleGraph (Fin 5)) = 14 := by
  have hlb : 14 ≤ edgeRamseyNumber₂ (cycleGraph 4) (⊤ : SimpleGraph (Fin 5)) := by
    have hlt := lt_edgeRamseyNumber₂_of_cycleGraph_free_indepSetFree
      R13_cycleGraph_four_free R13_indepSetFree_five
    rw [Nat.card_fin] at hlt; omega
  have hub : edgeRamseyNumber₂ (cycleGraph 4) (⊤ : SimpleGraph (Fin 5)) ≤ 14 := by
    rw [edgeRamseyNumber₂_le_iff]; by_contra hnot
    rcases not_isEdgeRamsey₂_top_iff_exists.mp hnot with ⟨G, hcyc, hind⟩; classical
    have hdeg4 (v : Fin 14) : 4 ≤ G.degree v := by
      have := card_le_degree_add_ramsey hcyc hind v
      rw [Fintype.card_fin, edgeRamseyNumber₂_cycleGraph_four_top_four] at this; omega
    have hdeg_eq4 (v : Fin 14) : G.degree v = 4 := by
      have hsum := c4_free_sum_neighbor_degrees_le hcyc v
      have he := c4_free_twice_card_edgeFinset_neighbor_le hcyc v
      have hge : 4 * G.degree v ≤ ∑ w ∈ G.neighborFinset v, G.degree w := by
        simpa [Finset.sum_const, card_neighborFinset_eq_degree, mul_comm] using
          Finset.sum_le_sum fun w (_ : w ∈ G.neighborFinset v) ↦ hdeg4 w
      rw [Fintype.card_fin] at hsum; have := hdeg4 v; omega
    have he_eq2 (v : Fin 14) : (G.induce (G.neighborSet v)).edgeFinset.card = 2 := by
      have hsum := c4_free_sum_neighbor_degrees_le hcyc v
      have he := c4_free_twice_card_edgeFinset_neighbor_le hcyc v
      have hsum4 : ∑ w ∈ G.neighborFinset v, G.degree w = 16 := by
        simp [hdeg_eq4, Finset.sum_const, card_neighborFinset_eq_degree]
      rw [hsum4, Fintype.card_fin] at hsum; rw [hdeg_eq4 v] at he; omega
    have htri := three_dvd_sum_neighbor_edges (G := G)
    simp only [he_eq2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at htri
    omega
  omega

private def r13HasP4 : Bool :=
  (List.finRange 13).all fun i ↦
    let ni := (List.finRange 13).filter (listAdjBool edgesR13 i)
    (List.finRange 13).all fun j ↦
      i == j || listAdjBool edgesR13 i j ||
        ni.any fun k ↦ ((List.finRange 13).filter (listAdjBool edgesR13 k)).any fun l ↦
          listAdjBool edgesR13 l j

private theorem r13_nonedge_has_p4 {i j : Fin 13} (hne : i ≠ j) (hnot : ¬ R13.Adj i j) :
    ∃ k l : Fin 13, R13.Adj i k ∧ R13.Adj k l ∧ R13.Adj l j := by
  have hchk : r13HasP4 = true := by decide
  simp only [r13HasP4, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.any_eq_true, List.mem_filter] at hchk
  rcases hchk i (List.mem_finRange i) j (List.mem_finRange j) with h | ⟨k, hk, l, hl, hlj⟩
  · rcases h with rfl | hadj
    · exact absurd rfl hne
    · exact absurd (R13_adj_iff_listAdjBool.mpr hadj) hnot
  · exact ⟨k, l, R13_adj_iff_listAdjBool.mpr hk.2,
      R13_adj_iff_listAdjBool.mpr hl.2, R13_adj_iff_listAdjBool.mpr hlj⟩

private theorem nonempty_iso_R13_of_edges {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : Fintype.card V = 13) (hcyc : (cycleGraph 4).Free G)
    (g : Fin 13 → V) (hsurj : Function.Surjective g)
    (h01 : G.Adj (g 0) (g 1)) (h05 : G.Adj (g 0) (g 5)) (h06 : G.Adj (g 0) (g 6))
    (h0_11 : G.Adj (g 0) (g 11)) (h12 : G.Adj (g 1) (g 2)) (h16 : G.Adj (g 1) (g 6))
    (h1_12 : G.Adj (g 1) (g 12)) (h23 : G.Adj (g 2) (g 3)) (h27 : G.Adj (g 2) (g 7))
    (h2_12 : G.Adj (g 2) (g 12)) (h34 : G.Adj (g 3) (g 4)) (h37 : G.Adj (g 3) (g 7))
    (h3_10 : G.Adj (g 3) (g 10)) (h45 : G.Adj (g 4) (g 5)) (h48 : G.Adj (g 4) (g 8))
    (h4_10 : G.Adj (g 4) (g 10)) (h58 : G.Adj (g 5) (g 8)) (h5_11 : G.Adj (g 5) (g 11))
    (h6_10 : G.Adj (g 6) (g 10)) (h7_11 : G.Adj (g 7) (g 11)) (h8_12 : G.Adj (g 8) (g 12))
    (h9_10 : G.Adj (g 9) (g 10)) (h9_11 : G.Adj (g 9) (g 11)) (h9_12 : G.Adj (g 9) (g 12)) :
    Nonempty (G ≃g R13) := by
  have hbij := (Fintype.bijective_iff_surjective_and_card g).mpr
    ⟨hsurj, by rw [Fintype.card_fin, hcard]⟩
  have hmem (a b : Fin 13) (hab : (a.val, b.val) ∈ edgesR13) : G.Adj (g a) (g b) := by
    let s {x y : Fin 13} (hx : a.val = x.val) (hy : b.val = y.val)
        (h : G.Adj (g x) (g y)) : G.Adj (g a) (g b) := (Fin.ext hx) ▸ (Fin.ext hy) ▸ h
    rw [edgesR13_def] at hab
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ |
      ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ |
      ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ |
      ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      first | exact s ha hb h01 | exact s ha hb h05 | exact s ha hb h06 | exact s ha hb h0_11 |
        exact s ha hb h12 | exact s ha hb h16 | exact s ha hb h1_12 | exact s ha hb h23 |
        exact s ha hb h27 | exact s ha hb h2_12 | exact s ha hb h34 | exact s ha hb h37 |
        exact s ha hb h3_10 | exact s ha hb h45 | exact s ha hb h48 | exact s ha hb h4_10 |
        exact s ha hb h58 | exact s ha hb h5_11 | exact s ha hb h6_10 | exact s ha hb h7_11 |
        exact s ha hb h8_12 | exact s ha hb h9_10 | exact s ha hb h9_11 | exact s ha hb h9_12
  have hm (i j : Fin 13) (hij : R13.Adj i j) : G.Adj (g i) (g j) :=
    ((R13_adj).mp hij).2.elim (hmem i j) (fun h ↦ (hmem j i h).symm)
  refine ⟨({ toEquiv := Equiv.ofBijective g hbij, map_rel_iff' := fun {i j} ↦
    ⟨fun hG ↦ by_contra fun hnot ↦ ?_, hm i j⟩ } : R13 ≃g G).symm⟩
  rcases r13_nonedge_has_p4 (fun h ↦ G.ne_of_adj hG (congrArg g h)) hnot with ⟨k, l, hik, hkl, hlj⟩
  exact c4_free_no_four_cycle hcyc (hbij.injective.ne (fun (h : i = l) ↦ hnot (h ▸ hlj)))
    (hbij.injective.ne (fun (h : k = j) ↦ hnot (h ▸ hik)))
    (hm i k hik) (hm k l hkl) (hm l j hlj) hG.symm

/-- No 4-vertex $C_4$-free graph has minimum degree at least 2. -/
public theorem c4_free_four_not_min_deg_two {W : Type*} [Fintype W] {K : SimpleGraph W}
    [DecidableRel K.Adj] (hcard : Fintype.card W = 4) (hcyc : (cycleGraph 4).Free K)
    (hdeg : ∀ x : W, 2 ≤ K.degree x) : False := by
  classical
  rcases Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W) with ⟨x⟩
  have hle3 : K.degree x ≤ 3 := by have := K.degree_lt_card_verts x; omega
  rcases (by have := hdeg x; omega : K.degree x = 2 ∨ K.degree x = 3) with hdx | hdx
  · have h3 : (insert x (K.neighborFinset x)).card = 3 := by
      rw [Finset.card_insert_of_notMem (K.notMem_neighborFinset_self x),
        card_neighborFinset_eq_degree, hdx]
    rcases Finset.card_pos.mp (by rw [Finset.card_compl, hcard, h3]; omega :
        0 < (insert x (K.neighborFinset x))ᶜ.card) with ⟨z, hz⟩
    rw [Finset.mem_compl] at hz
    have huniv := Finset.eq_univ_of_card (insert z (insert x (K.neighborFinset x)))
      (by rw [Finset.card_insert_of_notMem hz, h3, hcard])
    have hzeq : K.neighborFinset z = K.neighborFinset x := Finset.eq_of_subset_of_card_le
      (fun y hy ↦ by
        rcases Finset.mem_insert.mp (huniv ▸ Finset.mem_univ y) with rfl | hyu
        · exact absurd hy (K.notMem_neighborFinset_self _)
        · rcases Finset.mem_insert.mp hyu with hyx | hyu
          · exact absurd ((K.mem_neighborFinset z x).mp (hyx ▸ hy)).symm
              fun h ↦ hz (Finset.mem_insert_of_mem ((K.mem_neighborFinset x z).mpr h))
          · exact hyu)
      (by rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hdx]; exact hdeg z)
    rcases Finset.card_eq_two.mp (by rw [K.card_neighborFinset_eq_degree, hdx]) with
      ⟨y₁, y₂, hy, hN⟩
    exact hy (c4_free_common_neighbor_eq hcyc
      (fun h ↦ hz (by rw [← h]; exact Finset.mem_insert_self x _))
      ((K.mem_neighborFinset x y₁).mp (hN ▸ by simp))
      ((K.mem_neighborFinset z y₁).mp (hzeq ▸ hN ▸ by simp))
      ((K.mem_neighborFinset x y₂).mp (hN ▸ by simp))
      ((K.mem_neighborFinset z y₂).mp (hzeq ▸ hN ▸ by simp)))
  · have hsum := c4_free_sum_neighbor_degrees_le hcyc x
    have he := c4_free_twice_card_edgeFinset_neighbor_le hcyc x
    have hge : 6 ≤ ∑ w ∈ K.neighborFinset x, K.degree w := by
      simpa [Finset.sum_const, card_neighborFinset_eq_degree, hdx] using
        Finset.sum_le_sum fun w (_ : w ∈ K.neighborFinset x) ↦ hdeg w
    rw [hcard] at hsum; rw [hdx] at he; omega

private theorem false_of_indep5_nh {V : Type*} {G : SimpleGraph V} (hind : G.IndepSetFree 5)
    {N H : Finset V} (hNH : ∀ w ∈ N, ∀ z ∈ H, w ≠ z)
    (p q : V) (hp : p ∈ N) (hq : q ∈ N) (hpq : p ≠ q) (hnpq : ¬ G.Adj p q)
    (x y z : V) (hx : x ∈ H) (hy : y ∈ H) (hz : z ∈ H) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hpx : ¬ G.Adj p x) (hpy : ¬ G.Adj p y) (hpz : ¬ G.Adj p z) (hqx : ¬ G.Adj q x)
    (hqy : ¬ G.Adj q y) (hqz : ¬ G.Adj q z) (hnxy : ¬ G.Adj x y) (hnxz : ¬ G.Adj x z)
    (hnyz : ¬ G.Adj y z) : False := by
  classical
  refine hind _ (isNIndepSet_insert p (by simp [hpq, hNH p hp x hx, hNH p hp y hy, hNH p hp z hz])
    (fun w hw ↦ by
      rcases (by simpa using hw : w = q ∨ w = x ∨ w = y ∨ w = z) with rfl | rfl | rfl | rfl <;>
        assumption)
    (isNIndepSet_insert q (by simp [hNH q hq x hx, hNH q hq y hy, hNH q hq z hz])
      (fun w hw ↦ by
        rcases (by simpa using hw : w = x ∨ w = y ∨ w = z) with rfl | rfl | rfl <;> assumption)
      (isNIndepSet_insert x (by simp [hxy, hxz])
        (fun w hw ↦ by rcases (by simpa using hw : w = y ∨ w = z) with rfl | rfl <;> assumption)
        (isNIndepSet_two y z hyz hnyz))))

private theorem adj_or_three_of_indep5 {V : Type*} {G : SimpleGraph V} (hind : G.IndepSetFree 5)
    {N H : Finset V} (hNH : ∀ w ∈ N, ∀ z ∈ H, w ≠ z) (p q : V) (hp : p ∈ N) (hq : q ∈ N)
    (hpq : p ≠ q) (hnpq : ¬ G.Adj p q) (x y z : V) (hx : x ∈ H) (hy : y ∈ H) (hz : z ∈ H)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hpx : ¬ G.Adj p x) (hpy : ¬ G.Adj p y)
    (hpz : ¬ G.Adj p z) (hnxy : ¬ G.Adj x y) (hnxz : ¬ G.Adj x z) (hnyz : ¬ G.Adj y z) :
    G.Adj q x ∨ G.Adj q y ∨ G.Adj q z := by
  by_contra h; push Not at h
  exact false_of_indep5_nh hind hNH p q hp hq hpq hnpq x y z hx hy hz hxy hxz hyz
    hpx hpy hpz h.1 h.2.1 h.2.2 hnxy hnxz hnyz

private theorem triangles_trio_of_pair_cover {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hcyc : (cycleGraph 4).Free G) {p q : V} {T₁ T₂ : Finset V}
    (hT₁ : G.IsNClique 3 T₁) (hT₂ : G.IsNClique 3 T₂) (hp_not : p ∉ T₁ ∪ T₂)
    (hq_not : q ∉ T₁ ∪ T₂) {x₀ y₀ : V} (hx₀T : x₀ ∈ T₁) (hy₀T : y₀ ∈ T₂)
    (hcross : ∀ x ∈ T₁, ∀ y ∈ T₂, G.Adj x y → x = x₀ ∧ y = y₀)
    (hpair : ∀ x ∈ T₁, ∀ y ∈ T₂, ¬ G.Adj p x → ¬ G.Adj q x →
      ¬ G.Adj p y → ¬ G.Adj q y → G.Adj x y) :
    G.Adj x₀ y₀ ∧
      (∃ x₁ ∈ T₁, ∃ x₂ ∈ T₁, x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₁ ≠ x₂ ∧ G.Adj p x₁ ∧ G.Adj q x₂ ∧
        T₁ = {x₀, x₁, x₂} ∧ ¬ G.Adj p x₀ ∧ ¬ G.Adj p x₂ ∧ ¬ G.Adj q x₀ ∧ ¬ G.Adj q x₁) ∧
      (∃ y₁ ∈ T₂, ∃ y₂ ∈ T₂, y₀ ≠ y₁ ∧ y₀ ≠ y₂ ∧ y₁ ≠ y₂ ∧ G.Adj p y₁ ∧ G.Adj q y₂ ∧
        T₂ = {y₀, y₁, y₂} ∧ ¬ G.Adj p y₀ ∧ ¬ G.Adj p y₂ ∧ ¬ G.Adj q y₀ ∧ ¬ G.Adj q y₁) := by
  classical
  have one_w (w) (hw : w ∉ T₁ ∪ T₂) (T) (hT : G.IsNClique 3 T) (hsub : T ⊆ T₁ ∪ T₂)
      {u₁ u₂} (hu₁ : u₁ ∈ T) (hu₂ : u₂ ∈ T) (h1 : G.Adj w u₁) (h2 : G.Adj w u₂) :=
    c4_free_triangle_adj_unique hcyc hT (fun h ↦ hw (hsub h)) hu₁ hu₂ h1 h2
  have pick (T) (hT : G.IsNClique 3 T) (hsub : T ⊆ T₁ ∪ T₂) :
      ∃ m ∈ T, ¬ G.Adj p m ∧ ¬ G.Adj q m := by
    let U := T.filter (G.Adj p ·) ∪ T.filter (G.Adj q ·)
    have hc (w) (hw : w ∉ T₁ ∪ T₂) : (T.filter (G.Adj w ·)).card ≤ 1 := Finset.card_le_one.mpr
      fun a ha b hb ↦ one_w w hw T hT hsub (Finset.mem_filter.mp ha).1
        (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    have := Finset.card_sdiff_add_card_inter T U; have := hT.card_eq
    have : (T ∩ U).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans
      ((Finset.card_union_le _ _).trans (add_le_add (hc p hp_not) (hc q hq_not)))
    rcases Finset.card_pos.mp (by omega : 0 < (T \ U).card) with ⟨m, hm⟩
    simp only [U, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter] at hm
    push Not at hm; exact ⟨m, hm.1, fun h ↦ hm.2.1 hm.1 h, fun h ↦ hm.2.2 hm.1 h⟩
  rcases pick T₁ hT₁ Finset.subset_union_left with ⟨mx, hmx, hpmx, hqmx⟩
  rcases pick T₂ hT₂ Finset.subset_union_right with ⟨my, hmy, hpmy, hqmy⟩
  have hx0y0 : G.Adj x₀ y₀ := by
    have had := hpair mx hmx my hmy hpmx hqmx hpmy hqmy
    rcases hcross mx hmx my hmy had with ⟨rfl, rfl⟩; exact had
  have trio (T z₀) (hT : G.IsNClique 3 T) (hz₀ : z₀ ∈ T) (hsub : T ⊆ T₁ ∪ T₂)
      (hm : ∀ z ∈ T, ¬ G.Adj p z → ¬ G.Adj q z → z = z₀) :
      ∃ z₁ ∈ T, ∃ z₂ ∈ T, z₀ ≠ z₁ ∧ z₀ ≠ z₂ ∧ z₁ ≠ z₂ ∧ G.Adj p z₁ ∧ G.Adj q z₂ ∧
        T = {z₀, z₁, z₂} ∧ ¬ G.Adj p z₀ ∧ ¬ G.Adj p z₂ ∧ ¬ G.Adj q z₀ ∧ ¬ G.Adj q z₁ := by
    rcases triangle_split_two hT hz₀ with ⟨r₁, r₂, hr₁, hr₂, hr12, hr₁0, hr₂0, hTeq⟩
    have cov (r) (hr : r ∈ T) (hr0 : r ≠ z₀) : G.Adj p r ∨ G.Adj q r :=
      by_contra fun h ↦ by push Not at h; exact hr0 (hm r hr h.1 h.2)
    have mk (z₁ z₂) (hz₁ : z₁ ∈ T) (hz₂ : z₂ ∈ T) (hz01 : z₀ ≠ z₁) (hz02 : z₀ ≠ z₂)
        (hz12 : z₁ ≠ z₂) (hp1 : G.Adj p z₁) (hq2 : G.Adj q z₂) (heq : T = {z₀, z₁, z₂}) :
        ∃ w₁ ∈ T, ∃ w₂ ∈ T, z₀ ≠ w₁ ∧ z₀ ≠ w₂ ∧ w₁ ≠ w₂ ∧ G.Adj p w₁ ∧ G.Adj q w₂ ∧
          T = {z₀, w₁, w₂} ∧ ¬ G.Adj p z₀ ∧ ¬ G.Adj p w₂ ∧ ¬ G.Adj q z₀ ∧ ¬ G.Adj q w₁ :=
      ⟨z₁, hz₁, z₂, hz₂, hz01, hz02, hz12, hp1, hq2, heq,
        triangle_not_adj_of_adj hcyc hT (fun h ↦ hp_not (hsub h)) hz₁ hz₀ hz01.symm hp1,
        triangle_not_adj_of_adj hcyc hT (fun h ↦ hp_not (hsub h)) hz₁ hz₂ hz12 hp1,
        triangle_not_adj_of_adj hcyc hT (fun h ↦ hq_not (hsub h)) hz₂ hz₀ hz02.symm hq2,
        triangle_not_adj_of_adj hcyc hT (fun h ↦ hq_not (hsub h)) hz₂ hz₁ hz12.symm hq2⟩
    rcases cov r₁ hr₁ hr₁0 with hp1 | hq1 <;> rcases cov r₂ hr₂ hr₂0 with hp2 | hq2
    · exact absurd (one_w p hp_not T hT hsub hr₁ hr₂ hp1 hp2) hr12
    · exact mk r₁ r₂ hr₁ hr₂ hr₁0.symm hr₂0.symm hr12 hp1 hq2 hTeq
    · exact mk r₂ r₁ hr₂ hr₁ hr₂0.symm hr₁0.symm hr12.symm hp2 hq1 (by rw [hTeq, Finset.pair_comm])
    · exact absurd (one_w q hq_not T hT hsub hr₁ hr₂ hq1 hq2) hr12
  exact ⟨hx0y0, trio T₁ x₀ hT₁ hx₀T Finset.subset_union_left
      (fun x hx hpx hqx ↦ (hcross x hx my hmy (hpair x hx my hmy hpx hqx hpmy hqmy)).1),
    trio T₂ y₀ hT₂ hy₀T Finset.subset_union_right
      (fun y hy hpy hqy ↦ (hcross mx hmx y hy (hpair mx hmx y hy hpmx hqmx hpy hqy)).2)⟩

private theorem partition_cover_13 {V : Type*} [Fintype V] [DecidableEq V] {N H T₁ T₂ : Finset V}
    {v p₁ p₂ v₃ u a b : V} (hH : H = (insert v N)ᶜ)
    (hN : ∀ z ∈ N, z = p₁ ∨ z = p₂ ∨ z = v₃) (hS : T₁ ∪ T₂ = H \ {u, a, b}) (z : V) :
    z = p₁ ∨ z = p₂ ∨ z = v₃ ∨ z = v ∨ z = u ∨ z = a ∨ z = b ∨ z ∈ T₁ ∨ z ∈ T₂ := by
  by_cases hz : z ∈ insert v N
  · rcases Finset.mem_insert.mp hz with rfl | hzN; · simp
    rcases hN z hzN with rfl | rfl | rfl <;> simp
  · have hzH : z ∈ H := hH ▸ Finset.mem_compl.mpr hz
    by_cases hzu : z ∈ ({u, a, b} : Finset V)
    · rcases (by simpa using hzu : z = u ∨ z = a ∨ z = b) with rfl | rfl | rfl <;> simp
    · rcases Finset.mem_union.mp (hS ▸ Finset.mem_sdiff.mpr ⟨hzH, hzu⟩) with h | h <;> simp [h]

private theorem r13_finish_of_pair {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hcard : Fintype.card V = 13) (hcyc : (cycleGraph 4).Free G) (hind : G.IndepSetFree 5)
    {p₁ p₂ v a b u v₃ : V} {A B : Finset V} (hA : G.IsNClique 3 A) (hB : G.IsNClique 3 B)
    (hAB : Disjoint A B) {x₀' x₁' x₂' y₀' y₁' y₂' : V} (hAe : A = {x₀', x₁', x₂'})
    (hBe : B = {y₀', y₁', y₂'}) (hx01' : x₀' ≠ x₁') (hx02' : x₀' ≠ x₂') (hx12' : x₁' ≠ x₂')
    (hy01' : y₀' ≠ y₁') (hy02' : y₀' ≠ y₂') (hy12' : y₁' ≠ y₂')
    (hcross' : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y → x = x₀' ∧ y = y₀') (hx0y0' : G.Adj x₀' y₀')
    (hp12 : G.Adj p₁ p₂) (hvp1 : G.Adj v p₁) (hvp2 : G.Adj v p₂) (hvv3 : G.Adj v v₃)
    (hv3u : G.Adj v₃ u) (hua : G.Adj u a) (hub : G.Adj u b) (hp1a : G.Adj p₁ a)
    (hp2b : G.Adj p₂ b) (hnp1b : ¬ G.Adj p₁ b) (hnp2a : ¬ G.Adj p₂ a) (hp13 : p₁ ≠ v₃)
    (hp23 : p₂ ≠ v₃) (hnv3p1 : ¬ G.Adj v₃ p₁) (hnv3p2 : ¬ G.Adj v₃ p₂) (hnv3a : ¬ G.Adj v₃ a)
    (hnv3b : ¬ G.Adj v₃ b) (hno_v3' : ¬ G.Adj v₃ x₂' ∧ ¬ G.Adj v₃ y₁') (hax1' : G.Adj a x₁')
    (hay1' : G.Adj a y₁') (hbx2' : G.Adj b x₂') (hby2' : G.Adj b y₂') (hp1x1' : G.Adj p₁ x₁')
    (hp2y2' : G.Adj p₂ y₂')
    (hdisj : ∀ w, w = v₃ ∨ w = p₁ ∨ w = p₂ → ∀ z, z = a ∨ z = b ∨ z ∈ A ∪ B → w ≠ z)
    (ha_not' : a ∉ A ∪ B) (hb_not' : b ∉ A ∪ B)
    (hcov' : ∀ z : V, z = p₁ ∨ z = p₂ ∨ z = v₃ ∨ z = v ∨ z = u ∨ z = a ∨ z = b ∨
      z ∈ A ∨ z ∈ B) : Nonempty (G ≃g R13) := by
  classical
  have cyc4 := @c4_free_no_four_cycle V G hcyc; have tno := @triangle_not_adj_of_adj V G hcyc
  have ⟨hx₀', hx₁', hx₂'⟩ : x₀' ∈ A ∧ x₁' ∈ A ∧ x₂' ∈ A := by simp [hAe]
  have ⟨hy₀', hy₁', hy₂'⟩ : y₀' ∈ B ∧ y₁' ∈ B ∧ y₂' ∈ B := by simp [hBe]
  have hABne {x y} (hx : x ∈ A) (hy : y ∈ B) : x ≠ y :=
    fun h ↦ Finset.disjoint_left.mp hAB hx (h ▸ hy)
  let N' : Finset V := {v₃, p₁, p₂}; let H' : Finset V := insert a (insert b (A ∪ B))
  have hNH' : ∀ w ∈ N', ∀ z ∈ H', w ≠ z := fun w hw z hz ↦ by
    simp only [N', H', Finset.mem_insert, Finset.mem_singleton] at hw hz; exact hdisj w hw z hz
  have hv3x0 : G.Adj v₃ x₀' := by_contra fun hnot ↦
    false_of_indep5_nh hind hNH' v₃ p₁ (by simp [N']) (by simp [N']) hp13.symm hnv3p1
      b x₀' y₁' (by simp [H']) (by simp [H', hx₀']) (by simp [H', hy₁'])
      (fun e ↦ hb_not' (e ▸ Finset.mem_union_left _ hx₀'))
      (fun e ↦ hb_not' (e ▸ Finset.mem_union_right _ hy₁')) (hABne hx₀' hy₁')
      hnv3b hnot hno_v3'.2 hnp1b
      (tno hA (fun h ↦ hdisj p₁ (by simp) p₁ (by simp [h]) rfl) hx₁' hx₀' hx01'.symm hp1x1')
      (fun h ↦ cyc4 (hdisj p₁ (by simp) a (by simp)) (hABne hx₁' hy₁').symm
        h hay1'.symm hax1' hp1x1'.symm)
      (tno hA (fun h ↦ hb_not' (Finset.mem_union_left _ h)) hx₂' hx₀' hx02'.symm hbx2')
      (tno hB (fun h ↦ hb_not' (Finset.mem_union_right _ h)) hy₂' hy₁' hy12'.symm hby2')
      (fun h ↦ hy01' (hcross' x₀' hx₀' y₁' hy₁' h).2.symm)
  have hv3y0 : G.Adj v₃ y₀' := by_contra fun hnot ↦
    false_of_indep5_nh hind hNH' v₃ p₂ (by simp [N']) (by simp [N']) hp23.symm hnv3p2
      a x₂' y₀' (by simp [H']) (by simp [H', hx₂']) (by simp [H', hy₀'])
      (fun e ↦ ha_not' (e ▸ Finset.mem_union_left _ hx₂'))
      (fun e ↦ ha_not' (e ▸ Finset.mem_union_right _ hy₀')) (hABne hx₂' hy₀')
      hnv3a hno_v3'.1 hnot hnp2a
      (fun h ↦ cyc4 (hdisj p₂ (by simp) b (by simp)) (hABne hx₂' hy₂') h hbx2'.symm hby2'
        hp2y2'.symm)
      (tno hB (fun h ↦ hdisj p₂ (by simp) p₂ (by simp [h]) rfl) hy₂' hy₀' hy02'.symm hp2y2')
      (tno hA (fun h ↦ ha_not' (Finset.mem_union_left _ h)) hx₁' hx₂' hx12' hax1')
      (tno hB (fun h ↦ ha_not' (Finset.mem_union_right _ h)) hy₁' hy₀' hy01'.symm hay1')
      (fun h ↦ hx02' (hcross' x₂' hx₂' y₀' hy₀' h).1.symm)
  let g : Fin 13 → V := ![p₁, p₂, y₂', y₀', x₀', x₁', v, y₁', x₂', u, v₃, a, b]
  have hg_surj : Function.Surjective g := fun z ↦ by
    rcases hcov' z with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hz | hz
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨10, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨9, rfl⟩
    · exact ⟨11, rfl⟩
    · exact ⟨12, rfl⟩
    · simp only [hAe, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨8, rfl⟩
    · simp only [hBe, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨3, rfl⟩
      · exact ⟨7, rfl⟩
      · exact ⟨2, rfl⟩
  exact nonempty_iso_R13_of_edges hcard hcyc g hg_surj hp12 hp1x1' hvp1.symm hp1a
    hp2y2' hvp2.symm hp2b (hB.isClique hy₂' hy₀' hy02'.symm) (hB.isClique hy₂' hy₁' hy12'.symm)
    hby2'.symm hx0y0'.symm (hB.isClique hy₀' hy₁' hy01') hv3y0.symm
    (hA.isClique hx₀' hx₁' hx01') (hA.isClique hx₀' hx₂' hx02') hv3x0.symm
    (hA.isClique hx₁' hx₂' hx12') hax1'.symm hvv3 hay1'.symm hbx2'.symm hv3u.symm hua hub

/-- Structural isomorphism to `R13` when `H = (insert v N)ᶜ` has a degree-2 vertex `u` with two
non-adjacent neighbors `a, b`. -/
public theorem c4_r13_of_deg2_nonadj_in_H {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : Fintype.card V = 13) (hcyc : (cycleGraph 4).Free G)
    (hind : G.IndepSetFree 5) {v : V} (hv : G.degree v = 3)
    {N H : Finset V} (hN_def : N = G.neighborFinset v) (hH_def : H = (insert v N)ᶜ)
    (hH_ind : ∀ T ⊆ H, ¬ G.IsNIndepSet 4 T)
    {u a b : V} (huH : u ∈ H) (haH : a ∈ H) (hbH : b ∈ H) (hua : G.Adj u a) (hub : G.Adj u b)
    (hab : a ≠ b) (hnab : ¬ G.Adj a b) (hu_deg2 : ∀ z ∈ H, G.Adj u z → z = a ∨ z = b)
    {T₁ T₂ : Finset V} (hT₁H : T₁ ⊆ H \ {u, a, b}) (hT₂H : T₂ ⊆ H \ {u, a, b})
    (hdisjT : Disjoint T₁ T₂) (hunivS : T₁ ∪ T₂ = H \ {u, a, b})
    (hT₁ : G.IsNClique 3 T₁) (hT₂ : G.IsNClique 3 T₂) {x₀ y₀ : V} (hx₀T : x₀ ∈ T₁)
    (hy₀T : y₀ ∈ T₂) (hcross : ∀ x ∈ T₁, ∀ y ∈ T₂, G.Adj x y → x = x₀ ∧ y = y₀) :
    Nonempty (G ≃g R13) := by
  classical
  have cyc4 := @c4_free_no_four_cycle V G hcyc; have tno := @triangle_not_adj_of_adj V G hcyc
  have hT₁_H : T₁ ⊆ H := fun z hz ↦ (Finset.mem_sdiff.mp (hT₁H hz)).1
  have hT₂_H : T₂ ⊆ H := fun z hz ↦ (Finset.mem_sdiff.mp (hT₂H hz)).1
  have hT_H := Finset.union_subset hT₁_H hT₂_H
  have huab {z} (hz : z ∈ T₁ ∪ T₂) : u ≠ z ∧ a ≠ z ∧ b ≠ z := by
    have hzS := hunivS ▸ hz; simp only [Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton] at hzS; push Not at hzS
    exact ⟨hzS.2.1.symm, hzS.2.2.1.symm, hzS.2.2.2.symm⟩
  have ha_not : a ∉ T₁ ∪ T₂ := fun h ↦ (huab h).2.1 rfl
  have hb_not : b ∉ T₁ ∪ T₂ := fun h ↦ (huab h).2.2 rfl
  have hu_no : ∀ z ∈ T₁ ∪ T₂, ¬ G.Adj u z := fun z hz h ↦
    (hu_deg2 z (hT_H hz) h).elim (fun e ↦ (huab hz).2.1 e.symm) (fun e ↦ (huab hz).2.2 e.symm)
  have hI4_ab : ∀ x ∈ T₁, ∀ y ∈ T₂, ¬ G.Adj a x → ¬ G.Adj b x → ¬ G.Adj a y → ¬ G.Adj b y →
      G.Adj x y := fun x hx y hy hax hbx hay hby ↦ by_contra fun h ↦
    hH_ind {a, b, x, y} (fun z hz ↦ by
      rcases (by simpa using hz : z = a ∨ z = b ∨ z = x ∨ z = y) with rfl | rfl | rfl | rfl
      exacts [haH, hbH, hT₁_H hx, hT₂_H hy])
      (isNIndepSet_insert a (by simp [hab, (huab (Finset.mem_union_left _ hx)).2.1,
          (huab (Finset.mem_union_right _ hy)).2.1])
        (fun z hz ↦ by
          rcases (by simpa using hz : z = b ∨ z = x ∨ z = y) with rfl | rfl | rfl <;> assumption)
        (isNIndepSet_insert b (by simp [(huab (Finset.mem_union_left _ hx)).2.2,
            (huab (Finset.mem_union_right _ hy)).2.2])
          (fun z hz ↦ by rcases (by simpa using hz : z = x ∨ z = y) with rfl | rfl <;> assumption)
          (isNIndepSet_two x y (fun e ↦ Finset.disjoint_left.mp hdisjT hx (e ▸ hy)) h)))
  rcases triangles_trio_of_pair_cover hcyc hT₁ hT₂ ha_not hb_not hx₀T hy₀T hcross hI4_ab with
    ⟨hx0y0, ⟨x₁, hx₁T, x₂, hx₂T, hx01, hx02, hx12, hax1, hbx2, hT₁e, hnax0, hnax2, hnbx0, hnbx1⟩,
     ⟨y₁, hy₁T, y₂, hy₂T, hy01, hy02, hy12, hay1, hby2, hT₂e, hnay0, hnay2, hnby0, hnby1⟩⟩
  rcases exists_isolated_in_deg3_neighborhood hcyc hv with
    ⟨v₁, v₂, v₃, hv1N', hv2N', hv3N', hv12_ne, hv13_ne, hv23_ne, hNcov', hv3_iso'⟩
  have hv1N : v₁ ∈ N := hN_def ▸ hv1N'; have hv2N : v₂ ∈ N := hN_def ▸ hv2N'
  have hv3N : v₃ ∈ N := hN_def ▸ hv3N'
  have hNcov12 : ∀ z ∈ N, z = v₁ ∨ z = v₂ ∨ z = v₃ := fun z hz ↦ hNcov' z (hN_def ▸ hz)
  have hvv1 := (G.mem_neighborFinset v v₁).mp hv1N'
  have hvv2 := (G.mem_neighborFinset v v₂).mp hv2N'
  have hvv3 := (G.mem_neighborFinset v v₃).mp hv3N'
  have hnv13 := hv3_iso' v₁ hv1N'; have hnv23 := hv3_iso' v₂ hv2N'
  have hdisj_NH : ∀ w ∈ N, ∀ z ∈ H, w ≠ z := fun w hw z hz h ↦
    (Finset.mem_compl.mp (hH_def ▸ hz)) (Finset.mem_insert_of_mem (h ▸ hw))
  have hv_ne_H : ∀ z ∈ H, v ≠ z := fun z hz h ↦
    (Finset.mem_compl.mp (hH_def ▸ hz)) (h ▸ Finset.mem_insert_self v N)
  have hdisj12 {a' b'} (ha' : a' ∈ T₁) (hb' : b' ∈ T₂) : a' ≠ b' :=
    fun h ↦ Finset.disjoint_left.mp hdisjT ha' (h ▸ hb')
  have not_T {w T} (hw : w ∈ N) (hTH : T ⊆ H) : w ∉ T := fun h ↦ hdisj_NH w hw w (hTH h) rfl
  have hit {w T} (hw : w ∈ N) (hTH : T ⊆ H) (hT : G.IsNClique 3 T) {z₁ z₂} (hz₁ : z₁ ∈ T)
      (hz₂ : z₂ ∈ T) (h1 : G.Adj w z₁) (h2 : G.Adj w z₂) :=
    c4_free_triangle_adj_unique hcyc hT (not_T hw hTH) hz₁ hz₂ h1 h2
  have hno_pair (p q) (hpN : p ∈ N) (hqN : q ∈ N) (hpq : p ≠ q) (hnpq : ¬ G.Adj p q)
      (hpu : ¬ G.Adj p u) (hqu : ¬ G.Adj q u) : False := by
    have hit_cov {x} (hx : x ∈ T₁ ∪ T₂) {B} (hB : G.IsNClique 3 B) (hBsub : B ⊆ T₁ ∪ T₂)
        (hxB : x ∉ B) (hno_xy : ∀ y ∈ B, ¬ G.Adj x y) : G.Adj p x ∨ G.Adj q x := by
      by_contra hno; push Not at hno
      have hcov : B ⊆ B.filter (G.Adj p ·) ∪ B.filter (G.Adj q ·) := fun y hy ↦ by
        by_contra hm; simp only [Finset.mem_union, Finset.mem_filter] at hm; push Not at hm
        exact false_of_indep5_nh hind hdisj_NH p q hpN hqN hpq hnpq u x y huH (hT_H hx)
          (hT_H (hBsub hy)) (huab hx).1 (huab (hBsub hy)).1 (fun h ↦ hxB (h ▸ hy)) hpu hno.1
          (hm.1 hy) hqu hno.2 (hm.2 hy) (hu_no x hx) (hu_no y (hBsub hy)) (hno_xy y hy)
      have hc (w) (hw : w ∈ N) : (B.filter (G.Adj w ·)).card ≤ 1 := Finset.card_le_one.mpr
        fun y₁ hy₁ y₂ hy₂ ↦ hit hw (hBsub.trans hT_H) hB (Finset.mem_filter.mp hy₁).1
          (Finset.mem_filter.mp hy₂).1 (Finset.mem_filter.mp hy₁).2 (Finset.mem_filter.mp hy₂).2
      have := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
      have := hB.card_eq; have := hc p hpN; have := hc q hqN; omega
    have hits_x {x} (hxT : x ∈ T₁) (hx0 : x ≠ x₀) := hit_cov (Finset.mem_union_left _ hxT) hT₂
      Finset.subset_union_right (fun h ↦ Finset.disjoint_left.mp hdisjT hxT h)
      (fun y hy h ↦ hx0 (hcross _ hxT y hy h).1)
    have hits_y (y) (hyT : y ∈ T₂) (hy0 : y ≠ y₀) := hit_cov (Finset.mem_union_right _ hyT) hT₁
      Finset.subset_union_left (fun h ↦ Finset.disjoint_left.mp hdisjT h hyT)
      (fun x hx h ↦ hy0 (hcross x hx _ hyT h.symm).2)
    have kill (r s) (hrN : r ∈ N) (hsN : s ∈ N) (hrne : r ≠ s) (hnrs : ¬ G.Adj r s)
        (hy_rs : ∀ y ∈ T₂, y ≠ y₀ → G.Adj r y ∨ G.Adj s y)
        (hrx1 : G.Adj r x₁) (hsx2 : G.Adj s x₂) : False := by
      have hsy1 := (hy_rs y₁ hy₁T hy01.symm).resolve_left fun h ↦
        cyc4 (hdisj_NH r hrN a haH) (hdisj12 hx₁T hy₁T) hrx1 hax1.symm hay1 h.symm
      have hry2 := (hy_rs y₂ hy₂T hy02.symm).resolve_right
        (tno hT₂ (not_T hsN hT₂_H) hy₁T hy₂T hy12 hsy1)
      have hx12a := hT₁.isClique hx₁T hx₂T hx12; have hy12a := hT₂.isClique hy₁T hy₂T hy12
      exact false_of_indep5_nh hind hdisj_NH r s hrN hsN hrne hnrs a b x₀ haH hbH (hT₁_H hx₀T)
        hab (huab (Finset.mem_union_left _ hx₀T)).2.1 (huab (Finset.mem_union_left _ hx₀T)).2.2
        (fun h ↦ cyc4 (hdisj_NH r hrN y₁ (hT₂_H hy₁T))
          (huab (Finset.mem_union_right _ hy₂T)).2.1 h hay1 hy12a hry2.symm)
        (fun h ↦ cyc4 (hdisj_NH r hrN x₂ (hT₁_H hx₂T))
          (huab (Finset.mem_union_left _ hx₁T)).2.2 h hbx2 hx12a.symm hrx1.symm)
        (tno hT₁ (not_T hrN hT₁_H) hx₁T hx₀T hx01.symm hrx1)
        (fun h ↦ cyc4 (hdisj_NH s hsN x₁ (hT₁_H hx₁T))
          (huab (Finset.mem_union_left _ hx₂T)).2.1 h hax1 hx12a hsx2.symm)
        (fun h ↦ cyc4 (hdisj_NH s hsN y₂ (hT₂_H hy₂T))
          (huab (Finset.mem_union_right _ hy₁T)).2.2 h hby2 hy12a.symm hsy1.symm)
        (tno hT₁ (not_T hsN hT₁_H) hx₂T hx₀T hx02.symm hsx2) hnab hnax0 hnbx0
    rcases hits_x hx₁T hx01.symm with hpx1 | hqx1 <;>
      rcases hits_x hx₂T hx02.symm with hpx2 | hqx2
    · exact hx12 (hit hpN hT₁_H hT₁ hx₁T hx₂T hpx1 hpx2)
    · exact kill p q hpN hqN hpq hnpq hits_y hpx1 hqx2
    · exact kill q p hqN hpN hpq.symm (fun h ↦ hnpq h.symm)
        (fun y hy hy0 ↦ (hits_y y hy hy0).symm) hqx1 hpx2
    · exact hx12 (hit hqN hT₁_H hT₁ hx₁T hx₂T hqx1 hqx2)
  have hv3u : G.Adj v₃ u := by_contra fun hnv3u ↦ by
    by_cases hv1u : G.Adj v₁ u
    · exact hno_pair v₂ v₃ hv2N hv3N hv23_ne (fun h ↦ hnv23 h.symm)
        (not_adj_of_common_v hcyc hv12_ne (hv_ne_H u huH) hvv1 hvv2 hv1u) hnv3u
    · exact hno_pair v₁ v₃ hv1N hv3N hv13_ne (fun h ↦ hnv13 h.symm) hv1u hnv3u
  have hv12 : G.Adj v₁ v₂ := by_contra fun hnv12 ↦ hno_pair v₁ v₂ hv1N hv2N hv12_ne hnv12
    (not_adj_of_common_v hcyc hv13_ne.symm (hv_ne_H u huH) hvv3 hvv1 hv3u)
    (not_adj_of_common_v hcyc hv23_ne.symm (hv_ne_H u huH) hvv3 hvv2 hv3u)
  have hv3_miss {c z} (hc : c ∈ H) (hz : z ∈ T₁ ∪ T₂) (huc : G.Adj u c) (hcz : G.Adj c z) :
      ¬ G.Adj v₃ z := fun h ↦ cyc4 (hdisj_NH v₃ hv3N c hc) (huab hz).1 hv3u huc hcz h.symm
  have hv3x1 := hv3_miss haH (Finset.mem_union_left _ hx₁T) hua hax1
  have hv3y1 := hv3_miss haH (Finset.mem_union_right _ hy₁T) hua hay1
  have hv3x2 := hv3_miss hbH (Finset.mem_union_left _ hx₂T) hub hbx2
  have hv3y2 := hv3_miss hbH (Finset.mem_union_right _ hy₂T) hub hby2
  have hva : v ≠ a := hv_ne_H a haH; have hvb : v ≠ b := hv_ne_H b hbH
  have v3_not_adj (a' b' x₁' y₁' : V) (ha' : a' ∈ H) (hb' : b' ∈ H) (hab' : a' ≠ b')
      (hua' : G.Adj u a') (hub' : G.Adj u b') (hx₁' : x₁' ∈ T₁) (hy₁' : y₁' ∈ T₂)
      (hx01' : x₀ ≠ x₁') (hy01' : y₀ ≠ y₁') (ha'x1 : G.Adj a' x₁') (ha'y1 : G.Adj a' y₁')
      (hnb : ¬ G.Adj b' x₀ ∧ ¬ G.Adj b' x₁' ∧ ¬ G.Adj b' y₀ ∧ ¬ G.Adj b' y₁')
      (ha'_not : a' ∉ T₁ ∪ T₂) (hb'_not : b' ∉ T₁ ∪ T₂)
      (hv3x1' : ¬ G.Adj v₃ x₁') (hv3y1' : ¬ G.Adj v₃ y₁') : ¬ G.Adj v₃ a' := fun hv3a' ↦ by
    have hnb_or : ¬ G.Adj v₁ b' ∨ ¬ G.Adj v₂ b' := by_contra fun h ↦ by
      push Not at h
      exact hv12_ne (c4_free_common_neighbor_eq hcyc (hv_ne_H b' hb') hvv1 h.1.symm hvv2 h.2.symm)
    have hnv3b' : ¬ G.Adj v₃ b' := fun h ↦
      hab' (c4_free_common_neighbor_eq hcyc (G.ne_of_adj hv3u) hv3a' hua' h hub')
    have hnv3x0 : ¬ G.Adj v₃ x₀ := fun h ↦ cyc4 (hdisj_NH v₃ hv3N x₁' (hT₁_H hx₁'))
      (fun (e : a' = x₀) ↦ ha'_not (e ▸ by simp [hx₀T])) hv3a' ha'x1
      (hT₁.isClique hx₁' hx₀T hx01'.symm) h.symm
    have hnv3y0 : ¬ G.Adj v₃ y₀ := fun h ↦ cyc4 (hdisj_NH v₃ hv3N y₁' (hT₂_H hy₁'))
      (fun (e : a' = y₀) ↦ ha'_not (e ▸ by simp [hy₀T])) hv3a' ha'y1
      (hT₂.isClique hy₁' hy₀T hy01'.symm) h.symm
    have run (p) (hpN : p ∈ N) (hp3 : p ≠ v₃) (h3p : ¬ G.Adj v₃ p) (hpb : ¬ G.Adj p b') :
        False := by
      have hp_hit {x y} (hx : x ∈ T₁) (hy : y ∈ T₂) (h3x : ¬ G.Adj v₃ x) (h3y : ¬ G.Adj v₃ y)
          (hbx : ¬ G.Adj b' x) (hby : ¬ G.Adj b' y) (hxy : ¬ G.Adj x y) : G.Adj p x ∨ G.Adj p y :=
        (adj_or_three_of_indep5 hind hdisj_NH v₃ p hv3N hpN hp3.symm h3p b' x y hb' (hT₁_H hx)
          (hT₂_H hy) (fun e ↦ hb'_not (e ▸ Finset.mem_union_left _ hx))
          (fun e ↦ hb'_not (e ▸ Finset.mem_union_right _ hy))
          (hdisj12 hx hy) hnv3b' h3x h3y hbx hby hxy).resolve_left hpb
      have hhit1 : ¬ (G.Adj p x₀ ∧ G.Adj p x₁') := fun ⟨h0, h1⟩ ↦
        tno hT₁ (not_T hpN hT₁_H) hx₀T hx₁' hx01' h0 h1
      have hhit2 : ¬ (G.Adj p y₀ ∧ G.Adj p y₁') := fun ⟨h0, h1⟩ ↦
        tno hT₂ (not_T hpN hT₂_H) hy₀T hy₁' hy01' h0 h1
      have hpx1 : G.Adj p x₁' := by_contra fun hno ↦ hhit2
        ⟨(hp_hit hx₁' hy₀T hv3x1' hnv3y0 hnb.2.1 hnb.2.2.1
            (fun h ↦ hx01' (hcross _ hx₁' _ hy₀T h).1.symm)).resolve_left hno,
          (hp_hit hx₁' hy₁' hv3x1' hv3y1' hnb.2.1 hnb.2.2.2
            (fun h ↦ hx01' (hcross _ hx₁' _ hy₁' h).1.symm)).resolve_left hno⟩
      have hpy1 : G.Adj p y₁' := (hp_hit hx₀T hy₁' hnv3x0 hv3y1' hnb.1 hnb.2.2.2
        (fun h ↦ hy01' (hcross _ hx₀T _ hy₁' h).2.symm)).resolve_left (fun h0 ↦ hhit1 ⟨h0, hpx1⟩)
      exact cyc4 (hdisj_NH p hpN a' ha') (hdisj12 hx₁' hy₁') hpx1 ha'x1.symm ha'y1 hpy1.symm
    exact hnb_or.elim (run v₁ hv1N hv13_ne hnv13) (run v₂ hv2N hv23_ne hnv23)
  have hnv3a := v3_not_adj a b x₁ y₁ haH hbH hab hua hub hx₁T hy₁T hx01 hy01 hax1 hay1
    ⟨hnbx0, hnbx1, hnby0, hnby1⟩ ha_not hb_not hv3x1 hv3y1
  have hnv3b := v3_not_adj b a x₂ y₂ hbH haH hab.symm hub hua hx₂T hy₂T hx02 hy02 hbx2 hby2
    ⟨hnax0, hnax2, hnay0, hnay2⟩ hb_not ha_not hv3x2 hv3y2
  have hhit_ax2y2 {w} (hw : w ∈ N) (hw3 : w ≠ v₃) (hnv3w : ¬ G.Adj v₃ w) :
      G.Adj w a ∨ G.Adj w x₂ ∨ G.Adj w y₂ :=
    adj_or_three_of_indep5 hind hdisj_NH v₃ w hv3N hw hw3.symm hnv3w a x₂ y₂ haH (hT₁_H hx₂T)
      (hT₂_H hy₂T) (huab (Finset.mem_union_left _ hx₂T)).2.1
      (huab (Finset.mem_union_right _ hy₂T)).2.1 (hdisj12 hx₂T hy₂T) hnv3a hv3x2 hv3y2 hnax2 hnay2
      (fun h ↦ hx02 (hcross x₂ hx₂T y₂ hy₂T h).1.symm)
  have hhit_bx1y1 {w} (hw : w ∈ N) (hw3 : w ≠ v₃) (hnv3w : ¬ G.Adj v₃ w) :
      G.Adj w b ∨ G.Adj w x₁ ∨ G.Adj w y₁ :=
    adj_or_three_of_indep5 hind hdisj_NH v₃ w hv3N hw hw3.symm hnv3w b x₁ y₁ hbH (hT₁_H hx₁T)
      (hT₂_H hy₁T) (huab (Finset.mem_union_left _ hx₁T)).2.2
      (huab (Finset.mem_union_right _ hy₁T)).2.2 (hdisj12 hx₁T hy₁T) hnv3b hv3x1 hv3y1 hnbx1 hnby1
      (fun h ↦ hx01 (hcross x₁ hx₁T y₁ hy₁T h).1.symm)
  have h_miss_ab (p q) (hpN : p ∈ N) (hqN : q ∈ N) (hpq : p ≠ q) (hGpq : G.Adj p q)
      (hp3 : p ≠ v₃) (hq3 : q ≠ v₃) (hnv3p : ¬ G.Adj v₃ p) (hnv3q : ¬ G.Adj v₃ q)
      (hnpa : ¬ G.Adj p a) (hnpb : ¬ G.Adj p b) : False := by
    have hvp := (G.mem_neighborFinset v p).mp (hN_def ▸ hpN)
    have hvq := (G.mem_neighborFinset v q).mp (hN_def ▸ hqN)
    rcases (hhit_ax2y2 hpN hp3 hnv3p).resolve_left hnpa with hpx2 | hpy2 <;>
      rcases (hhit_bx1y1 hpN hp3 hnv3p).resolve_left hnpb with hpx1 | hpy1
    · exact tno hT₁ (not_T hpN hT₁_H) hx₁T hx₂T hx12 hpx1 hpx2
    · rcases hhit_ax2y2 hqN hq3 hnv3q with h | h | h
      · exact cyc4 (hdisj_NH q hqN y₁ (hT₂_H hy₁T)) (hdisj_NH p hpN a haH).symm
          h hay1 hpy1.symm hGpq
      · exact not_adj_of_common_v hcyc hpq (hv_ne_H x₂ (hT₁_H hx₂T)) hvp hvq hpx2 h
      · exact cyc4 (hdisj_NH q hqN y₁ (hT₂_H hy₁T)) (hdisj_NH p hpN y₂ (hT₂_H hy₂T)).symm
          h (hT₂.isClique hy₂T hy₁T hy12.symm) hpy1.symm hGpq
    · rcases hhit_bx1y1 hqN hq3 hnv3q with h | h | h
      · exact cyc4 (hdisj_NH q hqN y₂ (hT₂_H hy₂T)) (hdisj_NH p hpN b hbH).symm
          h hby2 hpy2.symm hGpq
      · exact not_adj_of_common_v hcyc hpq (hv_ne_H x₁ (hT₁_H hx₁T)) hvp hvq hpx1 h
      · exact cyc4 (hdisj_NH q hqN y₂ (hT₂_H hy₂T)) (hdisj_NH p hpN y₁ (hT₂_H hy₁T)).symm
          h (hT₂.isClique hy₁T hy₂T hy12) hpy2.symm hGpq
    · exact tno hT₂ (not_T hpN hT₂_H) hy₁T hy₂T hy12 hpy1 hpy2
  have hv1_ab : G.Adj v₁ a ∨ G.Adj v₁ b := by_contra fun h ↦ by
    push Not at h; exact h_miss_ab v₁ v₂ hv1N hv2N hv12_ne hv12 hv13_ne hv23_ne hnv13 hnv23 h.1 h.2
  have hv2_ab : G.Adj v₂ a ∨ G.Adj v₂ b := by_contra fun h ↦ by
    push Not at h
    exact h_miss_ab v₂ v₁ hv2N hv1N hv12_ne.symm hv12.symm hv23_ne hv13_ne hnv23 hnv13 h.1 h.2
  have run_ordered (p₁ p₂ : V) (hp1N : p₁ ∈ N) (hp2N : p₂ ∈ N) (hp12 : G.Adj p₁ p₂)
      (hp13 : p₁ ≠ v₃) (hp23 : p₂ ≠ v₃) (hnv3p1 : ¬ G.Adj v₃ p₁) (hnv3p2 : ¬ G.Adj v₃ p₂)
      (hNcov : ∀ z ∈ N, z = p₁ ∨ z = p₂ ∨ z = v₃) (hp1a : G.Adj p₁ a) (hp2b : G.Adj p₂ b) :
      Nonempty (G ≃g R13) := by
    have hvp1 := (G.mem_neighborFinset v p₁).mp (hN_def ▸ hp1N)
    have hvp2 := (G.mem_neighborFinset v p₂).mp (hN_def ▸ hp2N)
    have hnp1b := not_adj_of_common_v hcyc (G.ne_of_adj hp12).symm hvb hvp2 hvp1 hp2b
    have hnp2a := not_adj_of_common_v hcyc (G.ne_of_adj hp12) hva hvp1 hvp2 hp1a
    have hcov := partition_cover_13 hH_def hNcov hunivS
    have hdisj_top : ∀ w, w = v₃ ∨ w = p₁ ∨ w = p₂ →
        ∀ z, z = a ∨ z = b ∨ z ∈ T₁ ∪ T₂ → w ≠ z := fun w hw z hz ↦
      hdisj_NH w (hw.elim (· ▸ hv3N) (·.elim (· ▸ hp1N) (· ▸ hp2N))) z
        (hz.elim (· ▸ haH) (·.elim (· ▸ hbH) (hT_H ·)))
    rcases (hhit_bx1y1 hp1N hp13 hnv3p1).resolve_left hnp1b with hp1x1 | hp1y1 <;>
      rcases (hhit_ax2y2 hp2N hp23 hnv3p2).resolve_left hnp2a with hp2x2 | hp2y2
    · exact absurd (cyc4 (hdisj_NH p₁ hp1N x₂ (hT₁_H hx₂T))
        (hdisj_NH p₂ hp2N x₁ (hT₁_H hx₁T)).symm hp1x1 (hT₁.isClique hx₁T hx₂T hx12)
        hp2x2.symm hp12.symm) False.elim
    · exact r13_finish_of_pair hcard hcyc hind hT₁ hT₂ hdisjT hT₁e hT₂e hx01 hx02 hx12
        hy01 hy02 hy12 hcross hx0y0 hp12 hvp1 hvp2 hvv3 hv3u hua hub hp1a hp2b hnp1b hnp2a
        hp13 hp23 hnv3p1 hnv3p2 hnv3a hnv3b ⟨hv3x2, hv3y1⟩ hax1 hay1 hbx2 hby2 hp1x1 hp2y2
        hdisj_top ha_not hb_not hcov
    · exact r13_finish_of_pair hcard hcyc hind hT₂ hT₁ hdisjT.symm hT₂e hT₁e hy01 hy02 hy12
        hx01 hx02 hx12 (fun y hy x hx h ↦ (hcross x hx y hy h.symm).symm) hx0y0.symm hp12 hvp1
        hvp2 hvv3 hv3u hua hub hp1a hp2b hnp1b hnp2a hp13 hp23 hnv3p1 hnv3p2 hnv3a hnv3b
        ⟨hv3y2, hv3x1⟩ hay1 hax1 hby2 hbx2 hp1y1 hp2x2
        (fun w hw z hz ↦ hdisj_top w hw z (by rwa [Finset.union_comm]))
        (Finset.union_comm T₁ T₂ ▸ ha_not) (Finset.union_comm T₁ T₂ ▸ hb_not)
        (fun z ↦ by rcases hcov z with h | h | h | h | h | h | h | h | h <;> simp [h])
    · exact absurd (cyc4 (hdisj_NH p₁ hp1N y₂ (hT₂_H hy₂T))
        (hdisj_NH p₂ hp2N y₁ (hT₂_H hy₁T)).symm hp1y1 (hT₂.isClique hy₁T hy₂T hy12)
        hp2y2.symm hp12.symm) False.elim
  rcases hv1_ab with hv1a | hv1b <;> rcases hv2_ab with hv2a | hv2b
  · exact absurd (c4_free_common_neighbor_eq hcyc hva hvv1 hv1a.symm hvv2 hv2a.symm) hv12_ne
  · exact run_ordered v₁ v₂ hv1N hv2N hv12 hv13_ne hv23_ne hnv13 hnv23 hNcov12 hv1a hv2b
  · exact run_ordered v₂ v₁ hv2N hv1N hv12.symm hv23_ne hv13_ne hnv23 hnv13
      (fun z hz ↦ by rcases hNcov12 z hz with rfl | rfl | rfl <;> simp) hv2a hv1b
  · exact absurd (c4_free_common_neighbor_eq hcyc hvb hvv1 hv1b.symm hvv2 hv2b.symm) hv12_ne

/-! ### 6. Properties of $R_{13}^*$ and $r_*(C_4, K_5) \ge 13$ -/

private theorem r13Star_no_four_cycle_none {b c d : Option (Fin 13)} (hc : c ≠ none) (hbd : b ≠ d)
    (hnb : R13Star.Adj none b) (hbc : R13Star.Adj b c) (hcd : R13Star.Adj c d)
    (hdn : R13Star.Adj d none) : False := by
  rcases b with _ | j; · exact hnb
  rcases d with _ | l; · exact hdn
  rcases c with _ | k; · exact absurd rfl hc
  exact (by decide : ∀ x y z : Fin 13, x.val ∈ ([6, 7, 8] : List ℕ) →
      y.val ∈ ([6, 7, 8] : List ℕ) → x ≠ y → ¬ (R13.Adj x z ∧ R13.Adj y z))
    j l k hnb hdn (fun h ↦ hbd (congrArg some h)) ⟨hbc, hcd.symm⟩

/-- $R_{13}^*$ is $C_4$-free. -/
public theorem R13Star_cycleGraph_four_free : (cycleGraph 4).Free R13Star := by
  rintro ⟨f⟩
  have h01 := f.toHom.map_rel (by decide : (cycleGraph 4).Adj 0 1)
  have h12 := f.toHom.map_rel (by decide : (cycleGraph 4).Adj 1 2)
  have h23 := f.toHom.map_rel (by decide : (cycleGraph 4).Adj 2 3)
  have h30 := f.toHom.map_rel (by decide : (cycleGraph 4).Adj 3 0)
  have h02 := f.injective.ne (by decide : (0 : Fin 4) ≠ 2)
  have h13 := f.injective.ne (by decide : (1 : Fin 4) ≠ 3)
  have go {i j k l : Fin 4} (hi : f i = none) (hk : i ≠ k) (hjl : j ≠ l)
      (hij : R13Star.Adj (f i) (f j)) (hjk : R13Star.Adj (f j) (f k))
      (hkl : R13Star.Adj (f k) (f l)) (hli : R13Star.Adj (f l) (f i)) : False :=
    r13Star_no_four_cycle_none (fun h ↦ hk (f.injective (hi.trans h.symm)))
      (f.injective.ne hjl) (hi ▸ hij) hjk hkl (hi ▸ hli)
  rcases h0 : f 0 with _ | a; · exact go h0 (by decide) (by decide) h01 h12 h23 h30
  rcases h1 : f 1 with _ | b; · exact go h1 (by decide) (by decide) h12 h23 h30 h01
  rcases h2 : f 2 with _ | c; · exact go h2 (by decide) (by decide) h23 h30 h01 h12
  rcases h3 : f 3 with _ | d; · exact go h3 (by decide) (by decide) h30 h01 h12 h23
  exact c4_free_no_four_cycle R13_cycleGraph_four_free
    (fun h ↦ h02 (h0.trans ((congrArg some h).trans h2.symm)))
    (fun h ↦ h13 (h1.trans ((congrArg some h).trans h3.symm))) (by simpa [h0, h1] using h01)
    (by simpa [h1, h2] using h12) (by simpa [h2, h3] using h23) (by simpa [h3, h0] using h30)

/-- `starCriticalHost 13 12` is not `(C_4, K_5)`-Ramsey, witnessed by `R13Star`. -/
public theorem R13Star_not_starCriticalHost_ramsey :
    ¬ (starCriticalHost 13 12).IsEdgeRamsey₂ (cycleGraph 4) (⊤ : SimpleGraph (Fin 5)) := by
  have hiso := starCriticalHostSubOneIsoDeleteOne (by omega : 1 ≤ 13) (9 : Fin 13)
  rw [hiso.isEdgeRamsey₂_iff, isEdgeRamsey₂_iff]; push Not
  let redApex : Fin 13 → Prop := fun j ↦ j.val ∈ ([6, 7, 8] : List ℕ)
  let C := starCriticalDeleteOneEdgeLabeling 13 (9 : Fin 13) R13 redApex
  refine ⟨C, ?_, ⟨fun f ↦ ?_⟩⟩
  · have hlab0 : C.labelGraph 0 = R13Star := by
      ext u v; cases u <;> cases v <;> simp only [C]
      · simp
      · rw [starCriticalDeleteOneEdgeLabeling_labelGraph_zero_adj_none_some, R13Star_adj_none_some]
        exact ⟨And.right, fun h ↦ ⟨by rintro rfl; revert h; decide, h⟩⟩
      · rw [starCriticalDeleteOneEdgeLabeling_labelGraph_zero_adj_some_none, R13Star_adj_some_none]
        exact ⟨And.right, fun h ↦ ⟨by rintro rfl; revert h; decide, h⟩⟩
      · simp
    rw [hlab0]; exact ⟨fun f ↦ R13Star_cycleGraph_four_free ⟨f⟩⟩
  · let g : Fin 5 → Fin 13 := fun i ↦ (f i).getD 0
    have htop {a b : Fin 5} (hab : a ≠ b) : (C.labelGraph 1).Adj (f a) (f b) :=
      f.toHom.map_rel (show (⊤ : SimpleGraph (Fin 5)).Adj a b from hab)
    have hsome {i} (hi : f i ≠ none) : f i = some (g i) := by
      cases hfi : f i with | none => exact absurd hfi hi | some _ => simp [g, hfi]
    have indep_sub (U : Finset (Fin 5)) (hU : ∀ i ∈ U, f i ≠ none) :
        R13.IsNIndepSet U.card (U.image g) := ⟨fun x hx y hy hxy ↦ by
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
      have hadj := htop (fun h ↦ hxy (congrArg g h))
      rw [hsome (hU a ha), hsome (hU b hb),
        starCriticalDeleteOneEdgeLabeling_labelGraph_one_adj_some_some] at hadj; exact hadj.2,
      Finset.card_image_of_injOn fun a ha b hb hab ↦ f.injective
        ((hsome (hU a ha)).trans ((congrArg some hab).trans (hsome (hU b hb)).symm))⟩
    by_cases hnone : ∃ i₀ : Fin 5, f i₀ = none
    · rcases hnone with ⟨i₀, hi₀⟩
      have hind4 := indep_sub (Finset.univ.erase i₀) fun a ha h ↦
        (Finset.mem_erase.mp ha).1 (f.injective (h.trans hi₀.symm))
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        at hind4
      have hsub : ∀ v ∈ (Finset.univ.erase i₀).image g,
          v ∈ ([0, 1, 2, 3, 4, 5, 10, 11, 12] : List (Fin 13)) := fun v hv ↦ by
        rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
        have ha0 := (Finset.mem_erase.mp ha).1; have hadj := htop ha0.symm
        rw [hi₀, hsome fun h ↦ ha0 (f.injective (h.trans hi₀.symm)),
          starCriticalDeleteOneEdgeLabeling_labelGraph_one_adj_none_some] at hadj
        rcases hadj with ⟨h9, hnot678⟩
        generalize g a = x at h9 hnot678; fin_cases x <;> simp_all [redApex]
      exact Bool.false_ne_true
        ((by decide : hasIndepSetAux (listAdjBool edgesR13) 4
          ([0, 1, 2, 3, 4, 5, 10, 11, 12] : List (Fin 13)) = false) ▸
          hasIndepSetAux_eq_true_of_isNIndepSet (adj := listAdjBool edgesR13)
            (fun _ _ ↦ R13_adj_iff_listAdjBool.mpr) 4
            ([0, 1, 2, 3, 4, 5, 10, 11, 12] : List (Fin 13)) _ hind4 hsub)
    · push Not at hnone
      have hind5 := indep_sub Finset.univ fun a _ ↦ hnone a
      rw [Finset.card_univ, Fintype.card_fin] at hind5; exact R13_indepSetFree_five _ hind5

/-- Star-critical Ramsey lower bound for $(C_4, K_5)$: $r_*(C_4, K_5) \ge 13$. -/
public theorem starCriticalRamseyNumber₂_cycleGraph_four_top_five_ge :
    13 ≤ starCriticalRamseyNumber₂ (cycleGraph 4) (⊤ : SimpleGraph (Fin 5)) := by
  have hlt : 12 < starCriticalRamseyNumber₂ (cycleGraph 4) (⊤ : SimpleGraph (Fin 5)) := by
    rw [lt_starCriticalRamseyNumber₂_iff, edgeRamseyNumber₂_cycleGraph_four_top_five]
    exact R13Star_not_starCriticalHost_ramsey
  omega

end

end Papers.arxiv_1901_04802
