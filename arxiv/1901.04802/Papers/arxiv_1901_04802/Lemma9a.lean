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

public import Papers.arxiv_1901_04802.C4Ramsey
public import Papers.arxiv_1901_04802.C5Critical
public import Papers.arxiv_1901_04802.Defs
public import Papers.arxiv_1901_04802.Lemma5

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Lemma 9(a): Uniqueness of the $(C_4, K_5)$-Critical Graph $R_{13}$

Proves Lemma 9(a) of Jayawardene (`arXiv:1901.04802v2`), establishing that a graph
`G` is $r(C_4, K_5)$-critical (`IsCycleK5Critical G 4`) if and only if `G` is isomorphic to `R13`.
-/

namespace Papers.arxiv_1901_04802

open SimpleGraph
open scoped Finset

public section

/-! ### 0. Criticality Invariance and Witness Criticality -/

/-- Graph-isomorphism invariance of `IsCycleK5Critical`. -/
theorem isCycleK5Critical_iff_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (n : ℕ) : IsCycleK5Critical G n ↔ IsCycleK5Critical H n := by
  classical
  have hcard : Nat.card V = Nat.card W := Nat.card_congr e.toEquiv
  have hcyc : (cycleGraph n).Free G ↔ (cycleGraph n).Free H :=
    ⟨fun h ⟨f⟩ ↦ h ⟨e.symm.toEmbedding.toCopy.comp f⟩,
     fun h ⟨f⟩ ↦ h ⟨e.toEmbedding.toCopy.comp f⟩⟩
  have hind : G.IndepSetFree 5 ↔ H.IndepSetFree 5 := by
    constructor
    · intro h S hS
      refine h (S.map e.symm.toEquiv.toEmbedding)
        ⟨fun a ha b hb hab hadj ↦ ?_, by simp [hS.card_eq]⟩
      rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
      rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
      exact hS.isIndepSet ha' hb' (fun h' ↦ hab (congrArg e.symm h')) (e.symm.map_adj_iff.mp hadj)
    · intro h S hS
      refine h (S.map e.toEquiv.toEmbedding)
        ⟨fun a ha b hb hab hadj ↦ ?_, by simp [hS.card_eq]⟩
      rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
      rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
      exact hS.isIndepSet ha' hb' (fun h' ↦ hab (congrArg e h')) (e.map_adj_iff.mp hadj)
  simp only [isCycleK5Critical_iff, hcard, hcyc, hind]

/-- `R13` is an $r(C_4, K_5)$-critical graph. -/
theorem R13_isCycleK5Critical : IsCycleK5Critical R13 4 := by
  rw [isCycleK5Critical_iff, edgeRamseyNumber₂_cycleGraph_four_top_five, Nat.card_fin]
  exact ⟨rfl, R13_cycleGraph_four_free, R13_indepSetFree_five⟩


/-! ### 1. Part (a): Uniqueness of $R_{13}$ ($n = 4$) -/

private def codeHits (c : Fin 5) (s t : Fin 2) : Bool :=
  match c.val, s.val, t.val with
  | 1, 0, 0 => true
  | 2, 0, 1 => true
  | 3, 1, 0 => true
  | 4, 1, 1 => true
  | _, _, _ => false

private def adj8Bool (c01 c02 c03 c12 c13 c23 : Fin 5)
    (u v : Fin 4 × Fin 2) : Bool :=
  if u.1 = v.1 then u.2 != v.2
  else match u.1.val, v.1.val with
    | 0, 1 => codeHits c01 u.2 v.2
    | 1, 0 => codeHits c01 v.2 u.2
    | 0, 2 => codeHits c02 u.2 v.2
    | 2, 0 => codeHits c02 v.2 u.2
    | 0, 3 => codeHits c03 u.2 v.2
    | 3, 0 => codeHits c03 v.2 u.2
    | 1, 2 => codeHits c12 u.2 v.2
    | 2, 1 => codeHits c12 v.2 u.2
    | 1, 3 => codeHits c13 u.2 v.2
    | 3, 1 => codeHits c13 v.2 u.2
    | 2, 3 => codeHits c23 u.2 v.2
    | 3, 2 => codeHits c23 v.2 u.2
    | _, _ => false

private def allVerts8 : List (Fin 4 × Fin 2) :=
  (List.finRange 4).flatMap fun b ↦ (List.finRange 2).map fun s ↦ (b, s)

private def anyTransversalIndep (c01 c02 c03 c12 c13 c23 : Fin 5) : Bool :=
  (List.finRange 2).any fun s0 ↦ (List.finRange 2).any fun s1 ↦
    !codeHits c01 s0 s1 &&
    (List.finRange 2).any fun s2 ↦
      !codeHits c02 s0 s2 && !codeHits c12 s1 s2 &&
      (List.finRange 2).any fun s3 ↦
        !codeHits c03 s0 s3 && !codeHits c13 s1 s3 && !codeHits c23 s2 s3

private def hasCommonNbrPair8 (c01 c02 c03 c12 c13 c23 : Fin 5) : Bool :=
  let adj := adj8Bool c01 c02 c03 c12 c13 c23
  allVerts8.any fun u ↦ allVerts8.any fun v ↦
    u != v &&
    allVerts8.any fun w1 ↦ adj u w1 && adj v w1 &&
      allVerts8.any fun w2 ↦ w1 != w2 && adj u w2 && adj v w2

private lemma transversal_or_c4_on_4K2 :
    ∀ c01 c02 c03 c12 c13 c23 : Fin 5,
      (anyTransversalIndep c01 c02 c03 c12 c13 c23 ||
        hasCommonNbrPair8 c01 c02 c03 c12 c13 c23) = true := by decide

private lemma c4_free_triangle_at_most_one_cross {V : Type*} {G : SimpleGraph V}
    (hcyc : (cycleGraph 4).Free G) {A B : Finset V}
    (hA : G.IsNClique 3 A) (hB : G.IsNClique 3 B) (hAB : Disjoint A B)
    {x₁ x₂ y₁ y₂ : V} (hx₁ : x₁ ∈ A) (hx₂ : x₂ ∈ A) (hy₁ : y₁ ∈ B) (hy₂ : y₂ ∈ B)
    (h1 : G.Adj x₁ y₁) (h2 : G.Adj x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  classical
  have tri_uniq : ∀ {T : Finset V}, G.IsNClique 3 T → ∀ {w : V}, w ∉ T →
      ∀ {a b : V}, a ∈ T → b ∈ T → G.Adj w a → G.Adj w b → a = b := by
    intro T hT w hwT a b ha hb hwa hwb
    have hle2 : #(T ∩ {a, b}) ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
    have hs := Finset.card_sdiff_add_card_inter T {a, b}
    have hcT := hT.card_eq
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < #(T \ {a, b}))
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hc; push Not at hc
    exact c4_free_common_neighbor_eq hcyc (fun h ↦ hwT (by rw [h]; exact hc.1))
      hwa (hT.isClique hc.1 ha hc.2.1) hwb (hT.isClique hc.1 hb hc.2.2)
  by_cases hx : x₁ = x₂
  · subst hx
    exact ⟨rfl, tri_uniq hB (Finset.disjoint_left.mp hAB hx₁) hy₁ hy₂ h1 h2⟩
  · by_cases hy : y₁ = y₂
    · subst hy
      exact ⟨tri_uniq hA (Finset.disjoint_right.mp hAB hy₁) hx₁ hx₂ h1.symm h2.symm, rfl⟩
    · exfalso
      have hbd := hB.isClique hy₁ hy₂ hy
      have heq : x₂ = y₁ := c4_free_common_neighbor_eq hcyc
        (fun h ↦ Finset.disjoint_left.mp hAB hx₁ (by rw [h]; exact hy₂))
        (hA.isClique hx₁ hx₂ hx) h2.symm h1 hbd.symm
      exact Finset.disjoint_left.mp hAB hx₂ (by rw [heq]; exact hy₁)

private lemma exists_transversal_indep4_in_triangles {V : Type*} {G : SimpleGraph V}
    (hcyc : (cycleGraph 4).Free G) (T : Fin 4 → Finset V)
    (hT : ∀ i, G.IsNClique 3 (T i)) (hdisj : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (p : Fin 4 → Fin 2 → V) (hp_mem : ∀ i s, p i s ∈ T i)
    (hp_ne : ∀ i, p i 0 ≠ p i 1) :
    ∃ s : Fin 4 → Fin 2, ∀ i j, i ≠ j → ¬ G.Adj (p i (s i)) (p j (s j)) := by
  classical
  let pairCode (a b : Fin 4) : Fin 5 :=
    if G.Adj (p a 0) (p b 0) then 1
    else if G.Adj (p a 0) (p b 1) then 2
    else if G.Adj (p a 1) (p b 0) then 3
    else if G.Adj (p a 1) (p b 1) then 4
    else 0
  have hcode : ∀ {a b : Fin 4}, a ≠ b → ∀ s t : Fin 2,
      codeHits (pairCode a b) s t = true ↔ G.Adj (p a s) (p b t) := by
    intro a b hab s t
    have uniq : ∀ s1 t1 s2 t2 : Fin 2, G.Adj (p a s1) (p b t1) →
        G.Adj (p a s2) (p b t2) → s1 = s2 ∧ t1 = t2 := by
      intro s1 t1 s2 t2 h1 h2
      obtain ⟨hx, hy⟩ := c4_free_triangle_at_most_one_cross hcyc (hT a) (hT b) (hdisj a b hab)
        (hp_mem a s1) (hp_mem a s2) (hp_mem b t1) (hp_mem b t2) h1 h2
      have hinj : ∀ i, Function.Injective (p i) := fun i x y hxy ↦ by
        fin_cases x <;> fin_cases y
        exacts [rfl, absurd hxy (hp_ne i), absurd hxy.symm (hp_ne i), rfl]
      exact ⟨hinj a hx, hinj b hy⟩
    have hs01 : s = 0 ∨ s = 1 := by fin_cases s <;> simp
    have ht01 : t = 0 ∨ t = 1 := by fin_cases t <;> simp
    dsimp only [pairCode]
    split_ifs with h00 h01 h10 h11
    · rcases hs01 with rfl | rfl <;> rcases ht01 with rfl | rfl
      · exact iff_of_true rfl h00
      · exact iff_of_false Bool.false_ne_true fun h ↦ absurd (uniq 0 0 0 1 h00 h).2 (by decide)
      · exact iff_of_false Bool.false_ne_true fun h ↦ absurd (uniq 0 0 1 0 h00 h).1 (by decide)
      · exact iff_of_false Bool.false_ne_true fun h ↦ absurd (uniq 0 0 1 1 h00 h).1 (by decide)
    · rcases hs01 with rfl | rfl <;> rcases ht01 with rfl | rfl
      · exact iff_of_false Bool.false_ne_true h00
      · exact iff_of_true rfl h01
      · exact iff_of_false Bool.false_ne_true fun h ↦ absurd (uniq 0 1 1 0 h01 h).1 (by decide)
      · exact iff_of_false Bool.false_ne_true fun h ↦ absurd (uniq 0 1 1 1 h01 h).1 (by decide)
    · rcases hs01 with rfl | rfl <;> rcases ht01 with rfl | rfl
      · exact iff_of_false Bool.false_ne_true h00
      · exact iff_of_false Bool.false_ne_true h01
      · exact iff_of_true rfl h10
      · exact iff_of_false Bool.false_ne_true fun h ↦ absurd (uniq 1 0 1 1 h10 h).2 (by decide)
    · rcases hs01 with rfl | rfl <;> rcases ht01 with rfl | rfl
      exacts [iff_of_false Bool.false_ne_true h00, iff_of_false Bool.false_ne_true h01,
        iff_of_false Bool.false_ne_true h10, iff_of_true rfl h11]
    · rcases hs01 with rfl | rfl <;> rcases ht01 with rfl | rfl
      exacts [iff_of_false Bool.false_ne_true h00, iff_of_false Bool.false_ne_true h01,
        iff_of_false Bool.false_ne_true h10, iff_of_false Bool.false_ne_true h11]
  have hp_inj : Function.Injective (fun u : Fin 4 × Fin 2 ↦ p u.1 u.2) := by
    rintro ⟨i1, s1⟩ ⟨i2, s2⟩ h
    dsimp only at h
    have hi : i1 = i2 := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj i1 i2 hne) (hp_mem i1 s1) (by rw [h]; exact hp_mem i2 s2)
    subst hi
    fin_cases s1 <;> fin_cases s2
    exacts [rfl, absurd h (hp_ne i1), absurd h.symm (hp_ne i1), rfl]
  let c01 := pairCode 0 1; let c02 := pairCode 0 2; let c03 := pairCode 0 3
  let c12 := pairCode 1 2; let c13 := pairCode 1 3; let c23 := pairCode 2 3
  have hadj8 : ∀ u v : Fin 4 × Fin 2,
      adj8Bool c01 c02 c03 c12 c13 c23 u v = true → G.Adj (p u.1 u.2) (p v.1 v.2) := by
    rintro ⟨i, s⟩ ⟨j, t⟩ hadj
    dsimp only
    by_cases hij : i = j
    · subst hij
      simp only [adj8Bool, ↓reduceIte, bne_iff_ne] at hadj
      refine (hT i).isClique (hp_mem i s) (hp_mem i t) fun h ↦ ?_
      have heq : (fun u : Fin 4 × Fin 2 ↦ p u.1 u.2) (i, s) =
          (fun u : Fin 4 × Fin 2 ↦ p u.1 u.2) (i, t) := h
      exact hadj (congrArg Prod.snd (hp_inj heq))
    · have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
      have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
      rcases hi4 with rfl | rfl | rfl | rfl <;> rcases hj4 with rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hij
        | (simp only [adj8Bool, hij, ↓reduceIte] at hadj;
           first
             | exact (hcode hij s t).mp hadj
             | exact ((hcode (fun h ↦ hij h.symm) t s).mp hadj).symm)
  rcases Bool.or_eq_true_iff.mp (transversal_or_c4_on_4K2 c01 c02 c03 c12 c13 c23) with htr | hc4
  · simp only [anyTransversalIndep, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true, Bool.not_eq_true'] at htr
    obtain ⟨s0, s1, n01, s2, ⟨n02, n12⟩, s3, ⟨n03, n13⟩, n23⟩ := htr
    refine ⟨![s0, s1, s2, s3], fun i j hij hadj ↦ ?_⟩
    have sym_hit : ∀ {a b : Fin 4} {sa sb : Fin 2}, a ≠ b →
        codeHits (pairCode a b) sa sb = false → ¬ G.Adj (p a sa) (p b sb) :=
      fun {a b sa sb} hab hf h ↦ Bool.false_ne_true (hf.symm.trans ((hcode hab sa sb).mpr h))
    fin_cases i <;> fin_cases j <;> dsimp at hadj
    all_goals first
      | exact absurd rfl hij
      | exact sym_hit (by decide) n01 hadj
      | exact sym_hit (by decide) n01 hadj.symm
      | exact sym_hit (by decide) n02 hadj
      | exact sym_hit (by decide) n02 hadj.symm
      | exact sym_hit (by decide) n03 hadj
      | exact sym_hit (by decide) n03 hadj.symm
      | exact sym_hit (by decide) n12 hadj
      | exact sym_hit (by decide) n12 hadj.symm
      | exact sym_hit (by decide) n13 hadj
      | exact sym_hit (by decide) n13 hadj.symm
      | exact sym_hit (by decide) n23 hadj
      | exact sym_hit (by decide) n23 hadj.symm
  · exfalso
    simp only [hasCommonNbrPair8, List.any_eq_true, Bool.and_eq_true, bne_iff_ne] at hc4
    obtain ⟨u, _, v, _, ⟨huv, w1, _, ⟨⟨hu1, hv1⟩, w2, _, ⟨hw12, hu2⟩, hv2⟩⟩⟩ := hc4
    exact hw12 (hp_inj (c4_free_common_neighbor_eq hcyc (hp_inj.ne huv)
      (hadj8 u w1 hu1) (hadj8 v w1 hv1) (hadj8 u w2 hu2) (hadj8 v w2 hv2)))

private lemma exists_deg2_in_nine_c4_i4_free {W : Type*} [Fintype W] {K : SimpleGraph W}
    (hcard : Fintype.card W = 9) (hcyc : (cycleGraph 4).Free K) (hind : K.IndepSetFree 4) :
    ∃ u a b : W, a ≠ b ∧ K.Adj u a ∧ K.Adj u b ∧ ∀ z : W, K.Adj u z → z = a ∨ z = b := by
  classical
  have hdeg2 : ∀ u : W, 2 ≤ K.degree u := fun u ↦ by
    have h := card_le_degree_add_ramsey hcyc hind u
    rw [hcard, edgeRamseyNumber₂_cycleGraph_four_top_three] at h; omega
  have hex2 : ∃ u : W, K.degree u = 2 := by
    by_contra hno
    have hdeg3 : ∀ u : W, 3 ≤ K.degree u := fun u ↦
      Nat.lt_of_le_of_ne (hdeg2 u) fun h ↦ hno ⟨u, h.symm⟩
    have hdeg_le4 : ∀ u : W, K.degree u ≤ 4 := fun u ↦ by
      have hsum := c4_free_sum_neighbor_degrees_le hcyc u
      have he := c4_free_twice_card_edgeFinset_neighbor_le hcyc u
      have hge : 3 * K.degree u ≤ ∑ w ∈ K.neighborFinset u, K.degree w := by
        simpa [Finset.sum_const, card_neighborFinset_eq_degree, mul_comm] using
          Finset.sum_le_sum fun w (_ : w ∈ K.neighborFinset u) ↦ hdeg3 w
      rw [hcard] at hsum; omega
    let U3 := Finset.univ.filter fun u : W ↦ K.degree u = 3
    let U4 := Finset.univ.filter fun u : W ↦ K.degree u = 4
    have hpart_disj : Disjoint U3 U4 := Finset.disjoint_left.mpr fun u h3 h4 ↦ by
      have := (Finset.mem_filter.mp h3).2; have := (Finset.mem_filter.mp h4).2; omega
    have hpart_union : U3 ∪ U4 = Finset.univ := by
      ext u; simp only [U3, U4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      have := hdeg3 u; have := hdeg_le4 u; omega
    have hcard34 : #U3 + #U4 = 9 := by
      rw [← Finset.card_union_of_disjoint hpart_disj, hpart_union, Finset.card_univ, hcard]
    have he3 : ∀ u ∈ U3, (K.induce (K.neighborSet u)).edgeFinset.card = 1 := fun u hu ↦ by
      have hdu := (Finset.mem_filter.mp hu).2
      have hsum := c4_free_sum_neighbor_degrees_le hcyc u
      have he := c4_free_twice_card_edgeFinset_neighbor_le hcyc u
      have hge : 9 ≤ ∑ w ∈ K.neighborFinset u, K.degree w := by
        simpa [Finset.sum_const, card_neighborFinset_eq_degree, hdu] using
          Finset.sum_le_sum fun w (_ : w ∈ K.neighborFinset u) ↦ hdeg3 w
      rw [hcard] at hsum; rw [hdu] at he; omega
    have he4_and_nbr : ∀ u ∈ U4, (K.induce (K.neighborSet u)).edgeFinset.card = 2 ∧
        (∀ w ∈ K.neighborFinset u, K.degree w = 3) ∧
        (∀ w ∈ K.neighborFinset u, ∃ z ∈ K.neighborFinset u, K.Adj w z) := fun u hu ↦ by
      have hdu := (Finset.mem_filter.mp hu).2
      have hsum := c4_free_sum_neighbor_degrees_le hcyc u
      have he := c4_free_twice_card_edgeFinset_neighbor_le hcyc u
      have hge_fn : ∀ w ∈ K.neighborFinset u, 3 ≤ K.degree w := fun w _ ↦ hdeg3 w
      have hge : 12 ≤ ∑ w ∈ K.neighborFinset u, K.degree w := by
        simpa [Finset.sum_const, card_neighborFinset_eq_degree, hdu, mul_comm] using
          Finset.sum_le_sum hge_fn
      rw [hcard] at hsum; rw [hdu] at he
      have he2 : (K.induce (K.neighborSet u)).edgeFinset.card = 2 := by omega
      have hsum12 : ∑ w ∈ K.neighborFinset u, K.degree w = ∑ _w ∈ K.neighborFinset u, 3 := by
        simp only [Finset.sum_const, card_neighborFinset_eq_degree, hdu, smul_eq_mul]; omega
      have hall3 := (Finset.sum_eq_sum_iff_of_le hge_fn).mp hsum12.symm
      refine ⟨he2, fun w hw ↦ (hall3 w hw).symm, fun w hw ↦ ?_⟩
      let w' : K.neighborSet u := ⟨w, (K.mem_neighborFinset u w).mp hw⟩
      have hsum_ind := SimpleGraph.sum_degrees_eq_twice_card_edges
        (G := K.induce (K.neighborSet u))
      rw [he2] at hsum_ind
      have hle1 : ∀ x ∈ (Finset.univ : Finset (K.neighborSet u)),
          (K.induce (K.neighborSet u)).degree x ≤ 1 :=
        fun x _ ↦ c4_free_neighbor_degree_le_one hcyc u x
      have hsum4 : ∑ x : K.neighborSet u, (K.induce (K.neighborSet u)).degree x =
          ∑ _x : K.neighborSet u, 1 := by
        rw [hsum_ind, Finset.sum_const, Finset.card_univ, K.card_neighborSet_eq_degree, hdu]
        rfl
      have hdw1 := (Finset.sum_eq_sum_iff_of_le hle1).mp hsum4 w' (Finset.mem_univ w')
      rw [← card_neighborFinset_eq_degree] at hdw1
      obtain ⟨z', hz'⟩ := Finset.card_pos.mp
        (by omega : 0 < #((K.induce (K.neighborSet u)).neighborFinset w'))
      exact ⟨z'.1, (K.mem_neighborFinset u z'.1).mpr z'.2,
        (SimpleGraph.mem_neighborFinset _ w' z').mp hz'⟩
    have hdisj_U4 : ∀ u₁ ∈ U4, ∀ u₂ ∈ U4, u₁ ≠ u₂ →
        Disjoint (K.neighborFinset u₁) (K.neighborFinset u₂) := by
      intro u₁ hu₁ u₂ hu₂ hne
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      have hdw3 : K.degree w = 3 := (he4_and_nbr u₁ hu₁).2.1 w hw₁
      obtain ⟨z₁, hz₁N, hwz₁⟩ := (he4_and_nbr u₁ hu₁).2.2 w hw₁
      obtain ⟨z₂, hz₂N, hwz₂⟩ := (he4_and_nbr u₂ hu₂).2.2 w hw₂
      have hdz₁ : K.degree z₁ = 3 := (he4_and_nbr u₁ hu₁).2.1 z₁ hz₁N
      have hdz₂ : K.degree z₂ = 3 := (he4_and_nbr u₂ hu₂).2.1 z₂ hz₂N
      have hdu₁ : K.degree u₁ = 4 := (Finset.mem_filter.mp hu₁).2
      have hdu₂ : K.degree u₂ = 4 := (Finset.mem_filter.mp hu₂).2
      have hu₁z₁ : u₁ ≠ z₁ := fun h ↦ by rw [h] at hdu₁; omega
      have hu₂z₁ : u₂ ≠ z₁ := fun h ↦ by rw [h] at hdu₂; omega
      have hsub_w : ({u₁, u₂, z₁} : Finset W) ⊆ K.neighborFinset w := fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx' | hx' | hx' <;> rw [hx']
        · exact (K.mem_neighborFinset w u₁).mpr ((K.mem_neighborFinset u₁ w).mp hw₁).symm
        · exact (K.mem_neighborFinset w u₂).mpr ((K.mem_neighborFinset u₂ w).mp hw₂).symm
        · exact (K.mem_neighborFinset w z₁).mpr hwz₁
      have hc3 : #({u₁, u₂, z₁} : Finset W) = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne, hu₁z₁]), Finset.card_pair hu₂z₁]
      have hNw_eq : K.neighborFinset w = {u₁, u₂, z₁} :=
        (Finset.eq_of_subset_of_card_le hsub_w
          (by rw [card_neighborFinset_eq_degree, hdw3, hc3])).symm
      have hz₂_mem : z₂ ∈ ({u₁, u₂, z₁} : Finset W) := by
        rw [← hNw_eq]; exact (K.mem_neighborFinset w z₂).mpr hwz₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz₂_mem
      have hz_eq : z₂ = z₁ := by
        rcases hz₂_mem with hz' | hz' | hz'
        · rw [hz'] at hdz₂; omega
        · rw [hz'] at hdz₂; omega
        · exact hz'
      subst hz_eq
      exact (K.ne_of_adj hwz₁) (c4_free_common_neighbor_eq hcyc hne
        ((K.mem_neighborFinset u₁ w).mp hw₁) ((K.mem_neighborFinset u₂ w).mp hw₂)
        ((K.mem_neighborFinset u₁ z₂).mp hz₁N) ((K.mem_neighborFinset u₂ z₂).mp hz₂N))
    have h4U4_le : 4 * #U4 ≤ #U3 := by
      have hbi_sub : U4.biUnion (fun u ↦ K.neighborFinset u) ⊆ U3 := fun w hw ↦ by
        rcases Finset.mem_biUnion.mp hw with ⟨u, hu, hwu⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, (he4_and_nbr u hu).2.1 w hwu⟩
      have hbi_card : #(U4.biUnion (fun u ↦ K.neighborFinset u)) = 4 * #U4 := by
        rw [Finset.card_biUnion hdisj_U4]
        have hsum4 : ∑ u ∈ U4, #(K.neighborFinset u) = ∑ _u ∈ U4, 4 :=
          Finset.sum_congr rfl fun u hu ↦
            (K.card_neighborFinset_eq_degree u).trans (Finset.mem_filter.mp hu).2
        rw [hsum4, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [← hbi_card]; exact Finset.card_le_card hbi_sub
    have hU4_le1 : #U4 ≤ 1 := by omega
    have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges (G := K)
    rw [← hpart_union, Finset.sum_union hpart_disj] at hhand
    have hs3 : ∑ u ∈ U3, K.degree u = 3 * #U3 := by
      rw [Finset.sum_congr rfl fun u hu ↦ (Finset.mem_filter.mp hu).2,
        Finset.sum_const, smul_eq_mul, mul_comm]
    have hs4 : ∑ u ∈ U4, K.degree u = 4 * #U4 := by
      rw [Finset.sum_congr rfl fun u hu ↦ (Finset.mem_filter.mp hu).2,
        Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hs3, hs4] at hhand
    have hU4_eq1 : #U4 = 1 := by omega
    have hU3_eq8 : #U3 = 8 := by omega
    have htri := three_dvd_sum_neighbor_edges (G := K)
    rw [← hpart_union, Finset.sum_union hpart_disj,
      Finset.sum_congr rfl (fun u hu ↦ he3 u hu),
      Finset.sum_congr rfl (fun u hu ↦ (he4_and_nbr u hu).1),
      Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, hU3_eq8, hU4_eq1] at htri
    omega
  obtain ⟨u, hdu⟩ := hex2
  rw [← K.card_neighborFinset_eq_degree] at hdu
  obtain ⟨a, b, hab, hNab⟩ := Finset.card_eq_two.mp hdu
  have ha : K.Adj u a := (K.mem_neighborFinset u a).mp (hNab ▸ by simp)
  have hb : K.Adj u b := (K.mem_neighborFinset u b).mp (hNab ▸ by simp)
  exact ⟨u, a, b, hab, ha, hb, fun z hz ↦ by
    have hzN : z ∈ ({a, b} : Finset W) := hNab ▸ (K.mem_neighborFinset u z).mpr hz
    simpa using hzN⟩

private lemma r13_of_deg3_and_deg2_nonadj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = 13) (hcyc : (cycleGraph 4).Free G) (hind : G.IndepSetFree 5)
    {v u a b : V} (hv : G.degree v = 3)
    (huH : u ∈ (insert v (G.neighborFinset v))ᶜ)
    (haH : a ∈ (insert v (G.neighborFinset v))ᶜ)
    (hbH : b ∈ (insert v (G.neighborFinset v))ᶜ)
    (hua : G.Adj u a) (hub : G.Adj u b) (hab : a ≠ b) (hnab : ¬ G.Adj a b)
    (hu_deg2 : ∀ z ∈ (insert v (G.neighborFinset v))ᶜ, G.Adj u z → z = a ∨ z = b) :
    Nonempty (G ≃g R13) := by
  let N := G.neighborFinset v
  let H := (insert v N)ᶜ
  have hH_ind : ∀ T ⊆ H, ¬ G.IsNIndepSet 4 T :=
    indepSetFree_finset_of_nonneighbors hind v
      (fun h ↦ Finset.mem_compl.mp h (Finset.mem_insert_self v N))
      fun x hx hadj ↦ Finset.mem_compl.mp hx
        (Finset.mem_insert_of_mem ((G.mem_neighborFinset v x).mpr hadj))
  have hHcard : #H = 9 := by
    rw [Finset.card_compl, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
      G.card_neighborFinset_eq_degree, hv, hcard]
  have huab_sub : ({u, a, b} : Finset V) ⊆ H := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have huab_card : #({u, a, b} : Finset V) = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [G.ne_of_adj hua, G.ne_of_adj hub]),
      Finset.card_pair hab]
  have hScard : #(H \ {u, a, b}) = 6 := by
    rw [Finset.card_sdiff_of_subset huab_sub, hHcard, huab_card]
  have hS_ind : ∀ T ⊆ H \ {u, a, b}, ¬ G.IsNIndepSet 3 T := fun T hTS hT ↦ by
    have huT : u ∉ T := fun hm ↦ by
      have := hTS hm; simp at this
    refine hH_ind (Finset.cons u T huT) (fun x hx ↦ ?_) ⟨fun x hx y hy hxy ↦ ?_, ?_⟩
    · rcases Finset.mem_cons.mp hx with rfl | hxT
      · exact huH
      · exact (Finset.mem_sdiff.mp (hTS hxT)).1
    · simp only [Finset.coe_cons, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hxT
      · rcases hy with rfl | hyT
        · exact absurd rfl hxy
        · intro hadj
          have hyS := Finset.mem_sdiff.mp (hTS hyT)
          rcases hu_deg2 y hyS.1 hadj with rfl | rfl <;> simp at hyS
      · rcases hy with rfl | hyT
        · intro hadj
          have hxS := Finset.mem_sdiff.mp (hTS hxT)
          rcases hu_deg2 x hxS.1 hadj.symm with rfl | rfl <;> simp at hxS
        · exact hT.isIndepSet hxT hyT hxy
    · rw [Finset.card_cons, hT.card_eq]
  obtain ⟨T₁, T₂, hT₁S, hT₂S, hdisjT, hunivS, hT₁, hT₂, x₀, hx₀T, y₀, hy₀T, hcross⟩ :=
    c4_free_indepSetFree_three_six_finset hcyc hScard hS_ind
  exact c4_r13_of_deg2_nonadj_in_H hcard hcyc hind hv rfl rfl hH_ind
    huH haH hbH hua hub hab hnab hu_deg2 hT₁S hT₂S hdisjT hunivS hT₁ hT₂ hx₀T hy₀T hcross

private lemma iso_R13_of_thirteen_c4_i5_free {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : Fintype.card V = 13) (hcyc : (cycleGraph 4).Free G) (hind : G.IndepSetFree 5) :
    Nonempty (G ≃g R13) := by
  classical
  have hdeg3 : ∀ x : V, 3 ≤ G.degree x := fun x ↦ by
    have h := card_le_degree_add_ramsey hcyc hind x
    rw [hcard, edgeRamseyNumber₂_cycleGraph_four_top_four] at h; omega
  have hex3 : ∃ v : V, G.degree v = 3 := by
    by_contra hno
    have hdeg_ge4 : ∀ x : V, 4 ≤ G.degree x := fun x ↦
      Nat.lt_of_le_of_ne (hdeg3 x) fun h ↦ hno ⟨x, h.symm⟩
    have hdeg_eq4 : ∀ x : V, G.degree x = 4 := fun x ↦ by
      have hsum := c4_free_sum_neighbor_degrees_le hcyc x
      have he := c4_free_twice_card_edgeFinset_neighbor_le hcyc x
      have hge : 4 * G.degree x ≤ ∑ w ∈ G.neighborFinset x, G.degree w := by
        simpa [Finset.sum_const, card_neighborFinset_eq_degree, mul_comm] using
          Finset.sum_le_sum fun w (_ : w ∈ G.neighborFinset x) ↦ hdeg_ge4 w
      rw [hcard] at hsum; have := hdeg_ge4 x; omega
    have he_eq2 : ∀ x : V, (G.induce (G.neighborSet x)).edgeFinset.card = 2 := fun x ↦ by
      have hsum := c4_free_sum_neighbor_degrees_le hcyc x
      have he := c4_free_twice_card_edgeFinset_neighbor_le hcyc x
      have hsum4 : ∑ w ∈ G.neighborFinset x, G.degree w = 16 := by
        simp [hdeg_eq4, Finset.sum_const, card_neighborFinset_eq_degree]
      rw [hsum4, hcard] at hsum; rw [hdeg_eq4 x] at he; omega
    have htri := three_dvd_sum_neighbor_edges (G := G)
    simp only [he_eq2, Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul] at htri
    omega
  obtain ⟨v, hv⟩ := hex3
  let N := G.neighborFinset v
  let H := (insert v N)ᶜ
  have hHcard : #H = 9 := by
    rw [Finset.card_compl, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
      G.card_neighborFinset_eq_degree, hv, hcard]
  have hH_ind_sub : (G.induce (H : Set V)).IndepSetFree 4 := by
    intro T hT
    let emb : (H : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    refine indepSetFree_finset_of_nonneighbors hind v
      (fun h ↦ Finset.mem_compl.mp h (Finset.mem_insert_self v N))
      (fun x hx hadj ↦ Finset.mem_compl.mp hx
        (Finset.mem_insert_of_mem ((G.mem_neighborFinset v x).mpr hadj)))
      (T.map emb) (fun x hx ↦ by rcases Finset.mem_map.mp hx with ⟨x', _, rfl⟩; exact x'.2)
      ⟨fun x hx y hy hxy ↦ ?_, by simp [hT.card_eq]⟩
    rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
    rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
    exact hT.isIndepSet hx' hy' fun h ↦ hxy (congrArg Subtype.val h)
  have hH_cyc_sub : (cycleGraph 4).Free (G.induce (H : Set V)) :=
    fun ⟨f⟩ ↦ hcyc ⟨(Copy.induce G (H : Set V)).comp f⟩
  obtain ⟨u', a', b', hab', hua', hub', hu'_deg2⟩ :=
    exists_deg2_in_nine_c4_i4_free (by simp [hHcard]) hH_cyc_sub hH_ind_sub
  let u := u'.1; let a := a'.1; let b := b'.1
  have hua : G.Adj u a := hua'
  have hub : G.Adj u b := hub'
  have hab : a ≠ b := Subtype.val_injective.ne hab'
  have hu_deg2 : ∀ z ∈ H, G.Adj u z → z = a ∨ z = b := fun z hz hadj ↦ by
    rcases hu'_deg2 ⟨z, hz⟩ hadj with h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)
  by_cases h_ab : G.Adj a b
  · have hH_ind : ∀ T ⊆ H, ¬ G.IsNIndepSet 4 T :=
      indepSetFree_finset_of_nonneighbors hind v
        (fun h ↦ Finset.mem_compl.mp h (Finset.mem_insert_self v N))
        fun x hx hadj ↦ Finset.mem_compl.mp hx
          (Finset.mem_insert_of_mem ((G.mem_neighborFinset v x).mpr hadj))
    let T₀ : Finset V := {u, a, b}
    have hT₀_sub : T₀ ⊆ H := fun x hx ↦ by
      simp only [T₀, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl; exacts [u'.2, a'.2, b'.2]
    have hT₀_clq : G.IsNClique 3 T₀ := ⟨fun x hx y hy hxy ↦ by
      simp only [T₀, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hxy
        | exact hua | exact hua.symm
        | exact hub | exact hub.symm
        | exact h_ab | exact h_ab.symm,
      by rw [Finset.card_insert_of_notMem (by simp [G.ne_of_adj hua, G.ne_of_adj hub]),
           Finset.card_pair hab]⟩
    have hScard : #(H \ T₀) = 6 := by
      rw [Finset.card_sdiff_of_subset hT₀_sub, hHcard, hT₀_clq.card_eq]
    have hS_ind : ∀ T ⊆ H \ T₀, ¬ G.IsNIndepSet 3 T := fun T hTS hT ↦ by
      have huT : u ∉ T := fun hm ↦ (Finset.mem_sdiff.mp (hTS hm)).2 (by simp [T₀])
      refine hH_ind (Finset.cons u T huT) (fun x hx ↦ ?_) ⟨fun x hx y hy hxy ↦ ?_, ?_⟩
      · rcases Finset.mem_cons.mp hx with rfl | hxT
        · exact u'.2
        · exact (Finset.mem_sdiff.mp (hTS hxT)).1
      · simp only [Finset.coe_cons, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with rfl | hxT
        · rcases hy with rfl | hyT
          · exact absurd rfl hxy
          · intro hadj
            have hyS := Finset.mem_sdiff.mp (hTS hyT)
            rcases hu_deg2 y hyS.1 hadj with rfl | rfl <;> exact hyS.2 (by simp [T₀])
        · rcases hy with rfl | hyT
          · intro hadj
            have hxS := Finset.mem_sdiff.mp (hTS hxT)
            rcases hu_deg2 x hxS.1 hadj.symm with rfl | rfl <;> exact hxS.2 (by simp [T₀])
          · exact hT.isIndepSet hxT hyT hxy
      · rw [Finset.card_cons, hT.card_eq]
    obtain ⟨T₁, T₂, hT₁S, hT₂S, hdisj12, hunivS, hT₁_clq, hT₂_clq, -⟩ :=
      c4_free_indepSetFree_three_six_finset hcyc hScard hS_ind
    let tri : Fin 3 → Finset V := ![T₀, T₁, T₂]
    have htri_clq : ∀ m, G.IsNClique 3 (tri m) := fun m ↦ by
      fin_cases m; exacts [hT₀_clq, hT₁_clq, hT₂_clq]
    have htri_sub : ∀ m, tri m ⊆ H := fun m ↦ by
      fin_cases m
      · exact hT₀_sub
      · exact hT₁S.trans Finset.sdiff_subset
      · exact hT₂S.trans Finset.sdiff_subset
    have hdisj01 : Disjoint T₀ T₁ :=
      Finset.disjoint_left.mpr fun x hx0 hx1 ↦ (Finset.mem_sdiff.mp (hT₁S hx1)).2 hx0
    have hdisj02 : Disjoint T₀ T₂ :=
      Finset.disjoint_left.mpr fun x hx0 hx2 ↦ (Finset.mem_sdiff.mp (hT₂S hx2)).2 hx0
    have htri_disj : ∀ m₁ m₂, m₁ ≠ m₂ → Disjoint (tri m₁) (tri m₂) := fun m₁ m₂ hne ↦ by
      fin_cases m₁ <;> fin_cases m₂ <;> dsimp [tri]
      all_goals first
        | exact absurd rfl hne
        | exact hdisj01 | exact hdisj01.symm
        | exact hdisj02 | exact hdisj02.symm
        | exact hdisj12 | exact hdisj12.symm
    have hH_union : T₀ ∪ (T₁ ∪ T₂) = H := by
      rw [hunivS, Finset.union_sdiff_of_subset hT₀_sub]
    have hex_z : ∀ m : Fin 3, ∃ z ∈ tri m,
        (∀ y ∈ H \ tri m, ¬ G.Adj z y) ∧ G.degree z = 3 ∧
        ∃ p ∈ N, G.neighborFinset z = insert p ((tri m).erase z) := by
      intro m
      let m₁ : Fin 3 := m + 1
      let m₂ : Fin 3 := m + 2
      have hm1 : m ≠ m₁ := by fin_cases m <;> decide
      have hm2 : m ≠ m₂ := by fin_cases m <;> decide
      let B1 := (tri m).filter fun x ↦ ∃ y ∈ tri m₁, G.Adj x y
      let B2 := (tri m).filter fun x ↦ ∃ y ∈ tri m₂, G.Adj x y
      have hB1 : #B1 ≤ 1 := Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ ↦ by
        rcases Finset.mem_filter.mp hx₁ with ⟨hx₁T, y₁, hy₁T, h₁⟩
        rcases Finset.mem_filter.mp hx₂ with ⟨hx₂T, y₂, hy₂T, h₂⟩
        exact (c4_free_triangle_at_most_one_cross hcyc (htri_clq m) (htri_clq m₁)
          (htri_disj m m₁ hm1) hx₁T hx₂T hy₁T hy₂T h₁ h₂).1
      have hB2 : #B2 ≤ 1 := Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ ↦ by
        rcases Finset.mem_filter.mp hx₁ with ⟨hx₁T, y₁, hy₁T, h₁⟩
        rcases Finset.mem_filter.mp hx₂ with ⟨hx₂T, y₂, hy₂T, h₂⟩
        exact (c4_free_triangle_at_most_one_cross hcyc (htri_clq m) (htri_clq m₂)
          (htri_disj m m₂ hm2) hx₁T hx₂T hy₁T hy₂T h₁ h₂).1
      have hlt_tri : #(B1 ∪ B2) < #(tri m) := by
        have := (Finset.card_union_le B1 B2).trans (Nat.add_le_add hB1 hB2)
        rw [(htri_clq m).card_eq]; omega
      obtain ⟨z, hzT, hz_av⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_tri
      have hz_no_out : ∀ y ∈ H \ tri m, ¬ G.Adj z y := by
        intro y hy hadj
        rcases Finset.mem_sdiff.mp hy with ⟨hyH, hy_not⟩
        have hy3 : y ∈ tri m ∪ tri m₁ ∪ tri m₂ := by
          rw [← hH_union] at hyH
          dsimp only [m₁, m₂]
          rcases (by fin_cases m <;> decide : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
          · change y ∈ T₀ ∪ T₁ ∪ T₂; simp only [Finset.mem_union] at hyH ⊢; tauto
          · change y ∈ T₁ ∪ T₂ ∪ T₀; simp only [Finset.mem_union] at hyH ⊢; tauto
          · change y ∈ T₂ ∪ T₀ ∪ T₁; simp only [Finset.mem_union] at hyH ⊢; tauto
        rcases Finset.mem_union.mp hy3 with h01 | h2
        · rcases Finset.mem_union.mp h01 with h0 | h1
          · exact hy_not h0
          · exact hz_av (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzT, y, h1, hadj⟩))
        · exact hz_av (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzT, y, h2, hadj⟩))
      have hzH : z ∈ H := htri_sub m hzT
      have hzv : z ≠ v := fun h ↦
        Finset.mem_compl.mp hzH (by rw [h]; exact Finset.mem_insert_self v N)
      have hznv : ¬ G.Adj z v := fun hadj ↦ Finset.mem_compl.mp hzH
        (Finset.mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hadj.symm))
      have hN_inter_le1 : #(G.neighborFinset z ∩ N) ≤ 1 := Finset.card_le_one.mpr
        fun p₁ hp₁ p₂ hp₂ ↦ by
          rcases Finset.mem_inter.mp hp₁ with ⟨h1, h1N⟩
          rcases Finset.mem_inter.mp hp₂ with ⟨h2, h2N⟩
          exact c4_free_common_neighbor_eq hcyc hzv
            ((G.mem_neighborFinset z p₁).mp h1) ((G.mem_neighborFinset v p₁).mp h1N)
            ((G.mem_neighborFinset z p₂).mp h2) ((G.mem_neighborFinset v p₂).mp h2N)
      have hNz_eq : G.neighborFinset z = (G.neighborFinset z ∩ N) ∪ (tri m).erase z := by
        ext w; simp only [Finset.mem_union, Finset.mem_inter, G.mem_neighborFinset,
          Finset.mem_erase]
        constructor
        · intro hadj
          by_cases hwN : w ∈ N
          · exact Or.inl ⟨hadj, hwN⟩
          · have hwv : w ≠ v := fun h ↦ hznv (by rwa [h] at hadj)
            have hwH : w ∈ H := Finset.mem_compl.mpr fun hm ↦ by
              rcases Finset.mem_insert.mp hm with rfl | hN
              exacts [hwv rfl, hwN hN]
            by_cases hwT : w ∈ tri m
            · exact Or.inr ⟨(G.ne_of_adj hadj).symm, hwT⟩
            · exact False.elim (hz_no_out w (Finset.mem_sdiff.mpr ⟨hwH, hwT⟩) hadj)
        · rintro (⟨hadj, -⟩ | ⟨hne, hwT⟩)
          · exact hadj
          · exact (htri_clq m).isClique hzT hwT hne.symm
      have herase_card : #((tri m).erase z) = 2 := by
        rw [Finset.card_erase_of_mem hzT, (htri_clq m).card_eq]
      have hdisj_z : Disjoint (G.neighborFinset z ∩ N) ((tri m).erase z) :=
        Finset.disjoint_left.mpr fun w hw1 hw2 ↦
          Finset.mem_compl.mp (htri_sub m (Finset.mem_of_mem_erase hw2))
            (Finset.mem_insert_of_mem (Finset.mem_inter.mp hw1).2)
      have hdz_ge := hdeg3 z
      rw [← G.card_neighborFinset_eq_degree, hNz_eq,
        Finset.card_union_of_disjoint hdisj_z, herase_card] at hdz_ge
      have hcard_inter : #(G.neighborFinset z ∩ N) = 1 := by omega
      obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard_inter
      have hp_mem : p ∈ G.neighborFinset z ∩ N := hp_eq ▸ Finset.mem_singleton_self p
      have hNz_fin : G.neighborFinset z = insert p ((tri m).erase z) := by
        rw [hNz_eq, hp_eq, Finset.singleton_union]
      have hdz3 : G.degree z = 3 := by
        rw [← G.card_neighborFinset_eq_degree, hNz_fin,
          Finset.card_insert_of_notMem (fun h ↦ Finset.disjoint_left.mp hdisj_z hp_mem h),
          herase_card]
      exact ⟨z, hzT, hz_no_out, hdz3, p, (Finset.mem_inter.mp hp_mem).2, hNz_fin⟩
    choose z hzT hz_no_out hdz3 p hpN hNz_eq using hex_z
    by_cases hex_nonadj : ∃ m : Fin 3, ∃ q₁ ∈ N.erase (p m), ∃ q₂ ∈ N.erase (p m),
        q₁ ≠ q₂ ∧ ¬ G.Adj q₁ q₂
    · obtain ⟨m, q₁, hq₁, q₂, hq₂, hq12, hnq12⟩ := hex_nonadj
      have hN_er_card : #(N.erase (p m)) = 2 := by
        rw [Finset.card_erase_of_mem (hpN m), G.card_neighborFinset_eq_degree, hv]
      have hN_er_eq : N.erase (p m) = {q₁, q₂} :=
        (Finset.eq_of_subset_of_card_le (fun x hx ↦ by
          rcases (by simpa using hx : x = q₁ ∨ x = q₂) with rfl | rfl <;> assumption)
          (by rw [hN_er_card, Finset.card_pair hq12])).symm
      let H' := (insert (z m) (G.neighborFinset (z m)))ᶜ
      have hzH : z m ∈ H := htri_sub m (hzT m)
      have hvH' : v ∈ H' := Finset.mem_compl.mpr fun hm ↦ by
        rw [hNz_eq m] at hm
        rcases Finset.mem_insert.mp hm with hvz | hm'
        · exact Finset.mem_compl.mp hzH (by rw [← hvz]; exact Finset.mem_insert_self v N)
        · rcases Finset.mem_insert.mp hm' with hvp | hm''
          · have hpm : p m ∈ G.neighborFinset v := hpN m
            rw [← hvp] at hpm
            exact G.notMem_neighborFinset_self v hpm
          · exact Finset.mem_compl.mp (htri_sub m (Finset.mem_of_mem_erase hm''))
              (Finset.mem_insert_self v N)
      have hq_mem_H' : ∀ {q : V}, q ∈ N.erase (p m) → q ∈ H' := fun {q} hq ↦ by
        rcases Finset.mem_erase.mp hq with ⟨hqp, hqN⟩
        refine Finset.mem_compl.mpr fun hm ↦ ?_
        rw [hNz_eq m] at hm
        rcases Finset.mem_insert.mp hm with hqz | hm'
        · exact Finset.mem_compl.mp hzH (by rw [← hqz]; exact Finset.mem_insert_of_mem hqN)
        · rcases Finset.mem_insert.mp hm' with hqp' | hm''
          · exact hqp hqp'
          · exact Finset.mem_compl.mp (htri_sub m (Finset.mem_of_mem_erase hm''))
              (Finset.mem_insert_of_mem hqN)
      have hvq₁ : G.Adj v q₁ := (G.mem_neighborFinset v q₁).mp (Finset.mem_of_mem_erase hq₁)
      have hvq₂ : G.Adj v q₂ := (G.mem_neighborFinset v q₂).mp (Finset.mem_of_mem_erase hq₂)
      have hv_deg2_H' : ∀ w ∈ H', G.Adj v w → w = q₁ ∨ w = q₂ := fun w hwH' hvw ↦ by
        have hwN : w ∈ N := (G.mem_neighborFinset v w).mpr hvw
        have hwp : w ≠ p m := fun h ↦ Finset.mem_compl.mp hwH'
          (by rw [hNz_eq m, h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        have hw_er : w ∈ ({q₁, q₂} : Finset V) := by
          rw [← hN_er_eq]; exact Finset.mem_erase.mpr ⟨hwp, hwN⟩
        simpa using hw_er
      exact r13_of_deg3_and_deg2_nonadj hcard hcyc hind (hdz3 m)
        hvH' (hq_mem_H' hq₁) (hq_mem_H' hq₂) hvq₁ hvq₂ hq12 hnq12 hv_deg2_H'
    · exfalso
      push Not at hex_nonadj
      obtain ⟨v₁, v₂, v₃, hv1N, hv2N, hv3N, hv12, hv13, hv23, hNcov, hv3_iso⟩ :=
        exists_isolated_in_deg3_neighborhood hcyc hv
      have hp_eq_v3 : ∀ m : Fin 3, p m = v₃ := fun m ↦ by
        by_contra hne3
        have hv3_er : v₃ ∈ N.erase (p m) := Finset.mem_erase.mpr ⟨fun h ↦ hne3 h.symm, hv3N⟩
        have hcard_er : #(N.erase (p m)) = 2 := by
          rw [Finset.card_erase_of_mem (hpN m), G.card_neighborFinset_eq_degree, hv]
        obtain ⟨q, hq_er, hq_ne⟩ := Finset.exists_mem_ne (by omega : 1 < #(N.erase (p m))) v₃
        exact hv3_iso q (Finset.mem_of_mem_erase hq_er)
          (hex_nonadj m v₃ hv3_er q hq_er hq_ne.symm)
      have hv1_er : v₁ ∈ N.erase (p 0) :=
        Finset.mem_erase.mpr ⟨by rw [hp_eq_v3 0]; exact hv13, hv1N⟩
      have hv2_er : v₂ ∈ N.erase (p 0) :=
        Finset.mem_erase.mpr ⟨by rw [hp_eq_v3 0]; exact hv23, hv2N⟩
      have hadj_v12 : G.Adj v₁ v₂ := hex_nonadj 0 v₁ hv1_er v₂ hv2_er hv12
      have hvv1 : G.Adj v v₁ := (G.mem_neighborFinset v v₁).mp hv1N
      have hvv2 : G.Adj v v₂ := (G.mem_neighborFinset v v₂).mp hv2N
      have h0_clq : G.IsNClique 3 ({v, v₁, v₂} : Finset V) := by
        refine ⟨fun x hx y hy hxy ↦ ?_, ?_⟩
        · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx hy
          rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx, hy] at hxy ⊢
          all_goals first
            | exact absurd rfl hxy
            | exact hvv1 | exact hvv1.symm
            | exact hvv2 | exact hvv2.symm
            | exact hadj_v12 | exact hadj_v12.symm
        · rw [Finset.card_insert_of_notMem (by simp [G.ne_of_adj hvv1, G.ne_of_adj hvv2]),
            Finset.card_pair hv12]
      let T4 : Fin 4 → Finset V := ![{v, v₁, v₂}, tri 0, tri 1, tri 2]
      have hT4_clq : ∀ i, G.IsNClique 3 (T4 i) := fun i ↦ by
        fin_cases i <;> dsimp [T4]
        exacts [h0_clq, htri_clq 0, htri_clq 1, htri_clq 2]
      have h0_disj_H : ∀ m : Fin 3, Disjoint ({v, v₁, v₂} : Finset V) (tri m) := fun m ↦
        Finset.disjoint_left.mpr fun x hx0 hxm ↦ by
          have hxH := htri_sub m hxm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx0
          rcases hx0 with hx | hx | hx <;> rw [hx] at hxH
          · exact Finset.mem_compl.mp hxH (Finset.mem_insert_self v N)
          · exact Finset.mem_compl.mp hxH (Finset.mem_insert_of_mem hv1N)
          · exact Finset.mem_compl.mp hxH (Finset.mem_insert_of_mem hv2N)
      have hT4_disj : ∀ i j, i ≠ j → Disjoint (T4 i) (T4 j) := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> dsimp [T4]
        all_goals first
          | exact absurd rfl hij
          | exact h0_disj_H _
          | exact (h0_disj_H _).symm
          | exact htri_disj _ _ (by decide)
      have her_two : ∀ m : Fin 3, ∃ a₁ b₁ : V, a₁ ≠ b₁ ∧ (tri m).erase (z m) = {a₁, b₁} :=
        fun m ↦ Finset.card_eq_two.mp (by
          rw [Finset.card_erase_of_mem (hzT m), (htri_clq m).card_eq])
      choose ea eb he_ne he_eq using her_two
      let p2 : Fin 4 → Fin 2 → V := fun i s ↦
        match i.val with
        | 0 => if s = 0 then v₁ else v₂
        | 1 => if s = 0 then ea 0 else eb 0
        | 2 => if s = 0 then ea 1 else eb 1
        | _ => if s = 0 then ea 2 else eb 2
      have hp2_er : ∀ (m : Fin 3) (s : Fin 2),
          (if s = 0 then ea m else eb m) ∈ (tri m).erase (z m) := fun m s ↦ by
        rw [he_eq m]; fin_cases s <;> simp
      have hp2_mem : ∀ i s, p2 i s ∈ T4 i := fun i s ↦ by
        fin_cases i <;> fin_cases s <;> dsimp [p2, T4]
        · simp
        · simp
        · exact Finset.mem_of_mem_erase (hp2_er 0 0)
        · exact Finset.mem_of_mem_erase (hp2_er 0 1)
        · exact Finset.mem_of_mem_erase (hp2_er 1 0)
        · exact Finset.mem_of_mem_erase (hp2_er 1 1)
        · exact Finset.mem_of_mem_erase (hp2_er 2 0)
        · exact Finset.mem_of_mem_erase (hp2_er 2 1)
      have hp2_ne : ∀ i, p2 i 0 ≠ p2 i 1 := fun i ↦ by
        fin_cases i <;> dsimp [p2]
        exacts [hv12, he_ne 0, he_ne 1, he_ne 2]
      obtain ⟨s, hs_ind⟩ :=
        exists_transversal_indep4_in_triangles hcyc T4 hT4_clq hT4_disj p2 hp2_mem hp2_ne
      have hv3_not_T4 : ∀ i : Fin 4, v₃ ∉ T4 i := fun i hm ↦ by
        fin_cases i <;> dsimp [T4] at hm
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with hm | hm | hm
          · have hv3N' : v₃ ∈ G.neighborFinset v := hv3N
            rw [hm] at hv3N'
            exact G.notMem_neighborFinset_self v hv3N'
          · exact hv13 hm.symm
          · exact hv23 hm.symm
        · exact Finset.mem_compl.mp (htri_sub 0 hm) (Finset.mem_insert_of_mem hv3N)
        · exact Finset.mem_compl.mp (htri_sub 1 hm) (Finset.mem_insert_of_mem hv3N)
        · exact Finset.mem_compl.mp (htri_sub 2 hm) (Finset.mem_insert_of_mem hv3N)
      have v3_miss_er : ∀ (m : Fin 3) (t : Fin 2),
          ¬ G.Adj v₃ (if t = 0 then ea m else eb m) := by
        intro m t hadj
        have hv3_zm : G.Adj v₃ (z m) := by
          have hmem : p m ∈ G.neighborFinset (z m) := by
            rw [hNz_eq m]; exact Finset.mem_insert_self _ _
          have hadj_pm := (G.mem_neighborFinset (z m) (p m)).mp hmem
          rw [hp_eq_v3 m] at hadj_pm
          exact hadj_pm.symm
        let x := if t = 0 then ea m else eb m
        let y := if t = 0 then eb m else ea m
        have hx_er : x ∈ (tri m).erase (z m) := hp2_er m t
        have hy_er : y ∈ (tri m).erase (z m) := by
          dsimp [y]; rw [he_eq m]; fin_cases t <;> simp
        have hxy : x ≠ y := by dsimp [x, y]; fin_cases t; exacts [he_ne m, (he_ne m).symm]
        have hy_v3 : v₃ ≠ y := fun h ↦
          Finset.mem_compl.mp (htri_sub m (Finset.mem_of_mem_erase (by rwa [h])))
            (Finset.mem_insert_of_mem hv3N)
        exact (Finset.mem_erase.mp hx_er).1 (c4_free_common_neighbor_eq hcyc hy_v3
          hadj ((htri_clq m).isClique (Finset.mem_of_mem_erase hy_er)
            (Finset.mem_of_mem_erase hx_er) hxy.symm)
          hv3_zm ((htri_clq m).isClique (Finset.mem_of_mem_erase hy_er) (hzT m)
            (Finset.mem_erase.mp hy_er).1))
      have hv3_no_p2 : ∀ i : Fin 4, ¬ G.Adj v₃ (p2 i (s i)) := fun i ↦ by
        fin_cases i <;> dsimp [p2]
        · split_ifs
          · exact hv3_iso v₁ hv1N
          · exact hv3_iso v₂ hv2N
        · exact v3_miss_er 0 (s 1)
        · exact v3_miss_er 1 (s 2)
        · exact v3_miss_er 2 (s 3)
      have hv3_ne_p2 : ∀ i : Fin 4, v₃ ≠ p2 i (s i) :=
        fun i h ↦ hv3_not_T4 i (by rw [h]; exact hp2_mem i (s i))
      have hp2_pair_ne : ∀ i j : Fin 4, i ≠ j → p2 i (s i) ≠ p2 j (s j) := fun i j hij h ↦
        Finset.disjoint_left.mp (hT4_disj i j hij) (hp2_mem i (s i))
          (by rw [h]; exact hp2_mem j (s j))
      exact not_indep5_vtx hind
        (hv3_ne_p2 0) (hv3_ne_p2 1) (hv3_ne_p2 2) (hv3_ne_p2 3)
        (hp2_pair_ne 0 1 (by decide)) (hp2_pair_ne 0 2 (by decide)) (hp2_pair_ne 0 3 (by decide))
        (hp2_pair_ne 1 2 (by decide)) (hp2_pair_ne 1 3 (by decide)) (hp2_pair_ne 2 3 (by decide))
        (hv3_no_p2 0) (hv3_no_p2 1) (hv3_no_p2 2) (hv3_no_p2 3)
        (hs_ind 0 1 (by decide)) (hs_ind 0 2 (by decide)) (hs_ind 0 3 (by decide))
        (hs_ind 1 2 (by decide)) (hs_ind 1 3 (by decide)) (hs_ind 2 3 (by decide))
  · exact r13_of_deg3_and_deg2_nonadj hcard hcyc hind hv
      u'.2 a'.2 b'.2 hua hub hab h_ab hu_deg2

/-- Lemma 9(a): a graph `G` is $r(C_4, K_5)$-critical if and only if `G` is
isomorphic to `R13`. -/
theorem lemma9a {V : Type*} {G : SimpleGraph V} :
    IsCycleK5Critical G 4 ↔ Nonempty (G ≃g R13) := by
  constructor
  · intro hcrit
    rw [isCycleK5Critical_iff, edgeRamseyNumber₂_cycleGraph_four_top_five] at hcrit
    rcases hcrit with ⟨hcard, hcyc, hind⟩
    have : Finite V := Nat.finite_of_card_ne_zero (by omega)
    rcases nonempty_fintype V with ⟨_⟩
    rw [Nat.card_eq_fintype_card] at hcard
    exact iso_R13_of_thirteen_c4_i5_free hcard hcyc hind
  · rintro ⟨e⟩
    exact (isCycleK5Critical_iff_of_iso e 4).mpr R13_isCycleK5Critical


end

end Papers.arxiv_1901_04802
