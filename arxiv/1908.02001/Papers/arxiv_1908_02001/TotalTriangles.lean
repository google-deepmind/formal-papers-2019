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

public import Papers.arxiv_1908_02001.LineAndTriangles

import Mathlib.Tactic.FinCases

/-!
# Triangles and Signed Triangles of Total Graphs

This module formalizes the first half of Section 3.2 (triangle counts and signed triangle counts)
of *"Total graph of a signed graph"* by Francesco Belardo, Zoran Stanić, and Thomas Zaslavsky
(`arXiv:1908.02001`) in Lean with standard axioms:

1. **Triangles of line graphs and total graphs**:
   - `triangleCount_lineGraph`: $\mathcal{L}(G)$ has
     $t + \sum_{v \in V} \binom{d(v)}{3}$ triangles.
   - `triangleCount_totalGraph`: $\mathcal{T}_*(G)$ has
     $2t + m + \sum_{v \in V} \binom{d(v) + 1}{3}$ triangles, partitioned into types (a), (b),
     (c), and (d).
2. **Signed triangles of combinatorial and spectral total graphs**:
   - `posTriangleCount_combTotalSignOf` and `posTriangleCount_combTotalSign`:
     $\mathcal{T}_C(\Sigma)$ has exactly $2t^+$ positive triangles.
   - `negTriangleCount_specTotalSignOf` and `negTriangleCount_specTotalSign`:
     $\mathcal{T}_S(\Sigma)$ has exactly $t + m$ negative triangles.

## Main declarations

* `triangleCount_lineGraph`, `triangleCount_totalGraph`.
* `posTriangleCount_combTotalSignOf`, `posTriangleCount_combTotalSign`,
  `negTriangleCount_combTotalSign`, `negTriangleCount_specTotalSignOf`,
  `negTriangleCount_specTotalSign`, `posTriangleCount_specTotalSign`.

## Source correspondence

* **Section 3.2 (`main.tex` lines 456–503, , )**:
  `triangleCount_lineGraph`, `triangleCount_totalGraph`,
  `posTriangleCount_combTotalSign`, `negTriangleCount_specTotalSign`.

## Formalization Notes

None in Section 3.2 (triangles).
-/

@[expose] public section

open Finset Function SimpleGraph

namespace Papers.arxiv_1908_02001

section TotalTriangles

variable {V : Type*}

private lemma edgeSet_commonVert_of_triangle_in_lineGraph {G : SimpleGraph V}
    {e₁ e₂ e₃ : G.edgeSet} (h₁₂ : G.lineGraph.Adj e₁ e₂) (h₂₃ : G.lineGraph.Adj e₂ e₃)
    (h₃₁ : G.lineGraph.Adj e₃ e₁) :
    (∃ v : V, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V) ∧ v ∈ (e₃ : Sym2 V)) ∨
      (∃ a b c : V, ∃ (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a),
        e₁ = ⟨s(a, b), hab⟩ ∧ e₂ = ⟨s(b, c), hbc⟩ ∧ e₃ = ⟨s(c, a), hca⟩) := by
  let a := lineGraphCommonVert h₃₁
  let b := lineGraphCommonVert h₁₂
  let c := lineGraphCommonVert h₂₃
  have ha₁ : a ∈ (e₁ : Sym2 V) := lineGraphCommonVert_mem_right h₃₁
  have ha₃ : a ∈ (e₃ : Sym2 V) := lineGraphCommonVert_mem_left h₃₁
  have hb₁ : b ∈ (e₁ : Sym2 V) := lineGraphCommonVert_mem_left h₁₂
  have hb₂ : b ∈ (e₂ : Sym2 V) := lineGraphCommonVert_mem_right h₁₂
  have hc₂ : c ∈ (e₂ : Sym2 V) := lineGraphCommonVert_mem_left h₂₃
  have hc₃ : c ∈ (e₃ : Sym2 V) := lineGraphCommonVert_mem_right h₂₃
  by_cases hab : a = b
  · left
    refine ⟨a, ha₁, hab ▸ hb₂, ha₃⟩
  · by_cases hbc : b = c
    · left
      refine ⟨b, hb₁, hb₂, hbc ▸ hc₃⟩
    · by_cases hca : c = a
      · left
        refine ⟨a, ha₁, hca ▸ hc₂, ha₃⟩
      · right
        have heq : ∀ {e : G.edgeSet} {x y : V}, x ≠ y → x ∈ (e : Sym2 V) → y ∈ (e : Sym2 V) →
            (e : Sym2 V) = s(x, y) := by
          intro e x y hxy hx hy
          rcases e with ⟨s, _⟩
          induction s using Sym2.ind with | _ u v =>
          simp only [Sym2.mem_iff] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact (hxy rfl).elim
          · rfl
          · exact Sym2.eq_swap
          · exact (hxy rfl).elim
        have hs₁ : (e₁ : Sym2 V) = s(a, b) := heq hab ha₁ hb₁
        have hs₂ : (e₂ : Sym2 V) = s(b, c) := heq hbc hb₂ hc₂
        have hs₃ : (e₃ : Sym2 V) = s(c, a) := heq hca hc₃ ha₃
        have hadj_ab : G.Adj a b := by
          have hm : (e₁ : Sym2 V) ∈ G.edgeSet := e₁.2
          rwa [hs₁] at hm
        have hadj_bc : G.Adj b c := by
          have hm : (e₂ : Sym2 V) ∈ G.edgeSet := e₂.2
          rwa [hs₂] at hm
        have hadj_ca : G.Adj c a := by
          have hm : (e₃ : Sym2 V) ∈ G.edgeSet := e₃.2
          rwa [hs₃] at hm
        exact ⟨a, b, c, hadj_ab, hadj_bc, hadj_ca,
          Subtype.ext hs₁, Subtype.ext hs₂, Subtype.ext hs₃⟩

private lemma sym2_eq_pair_of_mem_of_ne {e : Sym2 V} {x y : V} (hxy : x ≠ y)
    (hx : x ∈ e) (hy : y ∈ e) : e = s(x, y) := by
  induction e using Sym2.ind with | _ u v =>
  simp only [Sym2.mem_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (hxy rfl).elim
  · rfl
  · exact Sym2.eq_swap
  · exact (hxy rfl).elim

private lemma exists_unique_vert_of_star_triple {G : SimpleGraph V} {e₁ e₂ e₃ : G.edgeSet}
    (h₁₂ : e₁ ≠ e₂) (hv : ∃ v : V, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V) ∧ v ∈ (e₃ : Sym2 V)) :
    ∃! v : V, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V) ∧ v ∈ (e₃ : Sym2 V) := by
  obtain ⟨v, hv₁, hv₂, hv₃⟩ := hv
  refine ⟨v, ⟨hv₁, hv₂, hv₃⟩, fun w ⟨hw₁, hw₂, _⟩ ↦ ?_⟩
  by_contra hne
  exact h₁₂ (Subtype.ext ((sym2_eq_pair_of_mem_of_ne hne hw₁ hv₁).trans
    (sym2_eq_pair_of_mem_of_ne hne hw₂ hv₂).symm))

private lemma triangle_edgeFinset_map [DecidableEq V] {G : SimpleGraph V}
    {t : Finset V} (ht : G.IsNClique 3 t) :
    ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧ t = {a, b, c} := by
  obtain ⟨a, b, c, hab, hbc, hca, ha, hb, hc⟩ := exists_triple_of_isNClique3 ht
  refine ⟨a, b, c, hab, hbc, hca, Finset.Subset.antisymm ?_ ?_⟩
  · intro w hw
    have hle : ∀ w ∈ t, w = a ∨ w = b ∨ w = c := by
      intro w hw
      by_contra hnot
      push Not at hnot
      have hcard : ({w, a, b, c} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hbc.ne]
        · simp [hab.ne, hca.ne.symm]
        · simp [hnot.1, hnot.2.1, hnot.2.2]
      have hle' : ({w, a, b, c} : Finset V).card ≤ t.card :=
        Finset.card_le_card fun u hu ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl <;> assumption
      have := ht.card_eq
      omega
    rcases hle w hw with rfl | rfl | rfl <;> simp
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption

private lemma sym2_mem_triple_of_eq [DecidableEq V] {G : SimpleGraph V} {a b c : V}
    {e : G.edgeSet} {x y : V} (h : (e : Sym2 V) = s(x, y))
    (hx : x ∈ ({a, b, c} : Finset V)) (hy : y ∈ ({a, b, c} : Finset V)) :
    ∀ u ∈ (e : Sym2 V), u = a ∨ u = b ∨ u = c := by
  intro u hu
  rw [h, Sym2.mem_iff] at hu
  rcases hu with rfl | rfl
  · simpa using hx
  · simpa using hy

/-- For a finite simple graph `G`, `G.lineGraph.cliqueFinset 3` splits bijectively into:
* `G.cliqueFinset 3` (triangles of `G`, mapped to their 3-element edge set), and
* $\Sigma_{v : V} \binom{N_G(v)}{3}$ (star triangles at each vertex `v`).
In particular, $\mathrm{triangleCount}(\mathcal{L}(G)) = \mathrm{triangleCount}(G) +
\sum_{v \in V} \binom{d(v)}{3}$. -/
theorem triangleCount_lineGraph [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype G.edgeSet] [DecidableEq G.edgeSet] [DecidableRel G.lineGraph.Adj] :
    triangleCount G.lineGraph = triangleCount G + ∑ v : V, (G.degree v).choose 3 := by
  classical
  let mapTri (t : Finset V) : Finset G.edgeSet :=
    Finset.univ.filter fun e : G.edgeSet ↦ ∀ u ∈ (e : Sym2 V), u ∈ t
  let mapStar (v : V) (s : Finset V) : Finset G.edgeSet :=
    Finset.univ.filter fun e : G.edgeSet ↦ ∃ w ∈ s, (e : Sym2 V) = s(v, w)
  have hmapTri_eq : ∀ {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a),
      mapTri {a, b, c} = {⟨s(a, b), hab⟩, ⟨s(b, c), hbc⟩, ⟨s(c, a), hca⟩} := by
    intro a b c hab hbc hca
    ext e
    simp only [mapTri, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with | _ u v =>
    have huv : u ≠ v := hs.ne
    constructor
    · intro hsub
      have hu : u = a ∨ u = b ∨ u = c := by simpa using hsub u (Sym2.mem_mk_left u v)
      have hv : v = a ∨ v = b ∨ v = c := by simpa using hsub v (Sym2.mem_mk_right u v)
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      all_goals first | exact (huv rfl).elim | simp [Subtype.ext_iff, Sym2.eq_swap]
    · rintro (heq | heq | heq)
      · exact sym2_mem_triple_of_eq (congrArg Subtype.val heq) (by simp) (by simp)
      · exact sym2_mem_triple_of_eq (congrArg Subtype.val heq) (by simp) (by simp)
      · exact sym2_mem_triple_of_eq (congrArg Subtype.val heq) (by simp) (by simp)
  have hmapTri_mem : ∀ {t : Finset V}, t ∈ G.cliqueFinset 3 →
      mapTri t ∈ G.lineGraph.cliqueFinset 3 := by
    intro t ht
    rw [SimpleGraph.mem_cliqueFinset_iff] at ht ⊢
    obtain ⟨a, b, c, hab, hbc, hca, rfl⟩ := triangle_edgeFinset_map ht
    let e₁ : G.edgeSet := ⟨s(a, b), hab⟩
    let e₂ : G.edgeSet := ⟨s(b, c), hbc⟩
    let e₃ : G.edgeSet := ⟨s(c, a), hca⟩
    have h₁₂ : e₁ ≠ e₂ := fun h ↦ by
      have ha : a ∈ (e₂ : Sym2 V) := (congrArg Subtype.val h) ▸ Sym2.mem_mk_left a b
      simp only [e₂, Sym2.mem_iff] at ha
      rcases ha with rfl | rfl
      · exact hab.ne rfl
      · exact hca.ne rfl
    have h₂₃ : e₂ ≠ e₃ := fun h ↦ by
      have hb : b ∈ (e₃ : Sym2 V) := (congrArg Subtype.val h) ▸ Sym2.mem_mk_left b c
      simp only [e₃, Sym2.mem_iff] at hb
      rcases hb with rfl | rfl
      · exact hbc.ne rfl
      · exact hab.ne rfl
    have h₃₁ : e₃ ≠ e₁ := fun h ↦ by
      have hc : c ∈ (e₁ : Sym2 V) := (congrArg Subtype.val h) ▸ Sym2.mem_mk_left c a
      simp only [e₁, Sym2.mem_iff] at hc
      rcases hc with rfl | rfl
      · exact hca.ne rfl
      · exact hbc.ne rfl
    rw [hmapTri_eq hab hbc hca, SimpleGraph.is3Clique_triple_iff]
    refine ⟨?_, ?_, ?_⟩
    · exact SimpleGraph.lineGraph_adj_iff_exists.mpr
        ⟨h₁₂, b, Sym2.mem_mk_right a b, Sym2.mem_mk_left b c⟩
    · exact SimpleGraph.lineGraph_adj_iff_exists.mpr
        ⟨h₃₁.symm, a, Sym2.mem_mk_left a b, Sym2.mem_mk_right c a⟩
    · exact SimpleGraph.lineGraph_adj_iff_exists.mpr
        ⟨h₂₃, c, Sym2.mem_mk_right b c, Sym2.mem_mk_left c a⟩
  have hmapTri_inj : Set.InjOn mapTri (G.cliqueFinset 3 : Set (Finset V)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_coe, SimpleGraph.mem_cliqueFinset_iff] at ht₁ ht₂
    obtain ⟨a, b, c, hab, hbc, hca, rfl⟩ := triangle_edgeFinset_map ht₁
    have he₁ : ⟨s(a, b), hab⟩ ∈ mapTri {a, b, c} := by simp [mapTri]
    have he₂ : ⟨s(b, c), hbc⟩ ∈ mapTri {a, b, c} := by simp [mapTri]
    rw [heq] at he₁ he₂
    simp only [mapTri, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    have ha : a ∈ t₂ := he₁ a (Sym2.mem_mk_left a b)
    have hb : b ∈ t₂ := he₁ b (Sym2.mem_mk_right a b)
    have hc : c ∈ t₂ := he₂ c (Sym2.mem_mk_right b c)
    have hsub : ({a, b, c} : Finset V) ⊆ t₂ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard_eq : ({a, b, c} : Finset V).card = t₂.card := by
      rw [ht₂.card_eq, Finset.card_insert_of_notMem, Finset.card_pair hbc.ne]
      simp [hab.ne, hca.ne.symm]
    exact Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
  have hmapStar_mem : ∀ v : V, ∀ s ∈ (G.neighborFinset v).powersetCard 3,
      mapStar v s ∈ G.lineGraph.cliqueFinset 3 := by
    intro v s hs
    rw [Finset.mem_powersetCard] at hs
    obtain ⟨hsub, hcard⟩ := hs
    obtain ⟨a, b, c, hab, hbc, hca, hs_eq⟩ := Finset.card_eq_three.mp hcard
    have ha_adj : G.Adj v a := (G.mem_neighborFinset v a).mp (hsub (hs_eq ▸ by simp))
    have hb_adj : G.Adj v b := (G.mem_neighborFinset v b).mp (hsub (hs_eq ▸ by simp))
    have hc_adj : G.Adj v c := (G.mem_neighborFinset v c).mp (hsub (hs_eq ▸ by simp))
    let e₁ : G.edgeSet := ⟨s(v, a), ha_adj⟩
    let e₂ : G.edgeSet := ⟨s(v, b), hb_adj⟩
    let e₃ : G.edgeSet := ⟨s(v, c), hc_adj⟩
    have h₁₂ : e₁ ≠ e₂ := fun h ↦ hab <| by
      have hb' : b ∈ (e₁ : Sym2 V) := (congrArg Subtype.val h) ▸ Sym2.mem_mk_right v b
      simp only [e₁, Sym2.mem_iff] at hb'
      exact hb'.elim (fun hv ↦ (hb_adj.ne hv.symm).elim) Eq.symm
    have h₂₃ : e₂ ≠ e₃ := fun h ↦ hca <| by
      have hc' : c ∈ (e₂ : Sym2 V) := (congrArg Subtype.val h) ▸ Sym2.mem_mk_right v c
      simp only [e₂, Sym2.mem_iff] at hc'
      exact hc'.elim (fun hv ↦ (hc_adj.ne hv.symm).elim) Eq.symm
    have h₃₁ : e₃ ≠ e₁ := fun h ↦ hbc <| by
      have ha' : a ∈ (e₃ : Sym2 V) := (congrArg Subtype.val h) ▸ Sym2.mem_mk_right v a
      simp only [e₃, Sym2.mem_iff] at ha'
      exact ha'.elim (fun hv ↦ (ha_adj.ne hv.symm).elim) id
    have hset : mapStar v s = {e₁, e₂, e₃} := by
      ext e
      simp only [mapStar, Finset.mem_filter, Finset.mem_univ, true_and, hs_eq, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨w, hw, hwe⟩
        rcases hw with rfl | rfl | rfl
        · left; exact Subtype.ext hwe
        · right; left; exact Subtype.ext hwe
        · right; right; exact Subtype.ext hwe
      · rintro (rfl | rfl | rfl)
        · exact ⟨a, Or.inl rfl, rfl⟩
        · exact ⟨b, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨c, Or.inr (Or.inr rfl), rfl⟩
    rw [SimpleGraph.mem_cliqueFinset_iff, hset, SimpleGraph.is3Clique_triple_iff]
    refine ⟨?_, ?_, ?_⟩
    · exact SimpleGraph.lineGraph_adj_iff_exists.mpr
        ⟨h₁₂, v, Sym2.mem_mk_left v a, Sym2.mem_mk_left v b⟩
    · exact SimpleGraph.lineGraph_adj_iff_exists.mpr
        ⟨h₃₁.symm, v, Sym2.mem_mk_left v a, Sym2.mem_mk_left v c⟩
    · exact SimpleGraph.lineGraph_adj_iff_exists.mpr
        ⟨h₂₃, v, Sym2.mem_mk_left v b, Sym2.mem_mk_left v c⟩
  let S_tri : Finset (Finset G.edgeSet) := (G.cliqueFinset 3).image mapTri
  let S_star (v : V) : Finset (Finset G.edgeSet) :=
    ((G.neighborFinset v).powersetCard 3).image (mapStar v)
  have htri_card : S_tri.card = triangleCount G := by
    rw [Finset.card_image_of_injOn hmapTri_inj, triangleCount_def]
  have hstar_inj : ∀ v : V,
      Set.InjOn (mapStar v) (((G.neighborFinset v).powersetCard 3 : Finset (Finset V)) :
        Set (Finset V)) := by
    intro v s₁ hs₁ s₂ hs₂ heq
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hs₁ hs₂
    ext w
    have hmem : ∀ s : Finset V, s ⊆ G.neighborFinset v →
        (w ∈ s ↔ ∃ e ∈ mapStar v s, w ∈ (e : Sym2 V) ∧ w ≠ v) := by
      intro s hs
      constructor
      · intro hw
        have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp (hs hw)
        refine ⟨⟨s(v, w), hadj⟩, ?_, Sym2.mem_mk_right v w, hadj.ne.symm⟩
        simp only [mapStar, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨w, hw, rfl⟩
      · rintro ⟨e, he, hwe, hwv⟩
        simp only [mapStar, Finset.mem_filter, Finset.mem_univ, true_and] at he
        obtain ⟨u, hu, heu⟩ := he
        rw [heu, Sym2.mem_iff] at hwe
        rcases hwe with rfl | rfl
        · exact (hwv rfl).elim
        · exact hu
    rw [hmem s₁ hs₁.1, heq, ← hmem s₂ hs₂.1]
  have hstar_card : ∀ v : V, (S_star v).card = (G.degree v).choose 3 := by
    intro v
    rw [Finset.card_image_of_injOn (hstar_inj v), Finset.card_powersetCard,
      G.card_neighborFinset_eq_degree]
  have hstar_disj : ((Finset.univ : Finset V) : Set V).PairwiseDisjoint S_star := by
    intro v₁ _ v₂ _ hne
    change Disjoint (S_star v₁) (S_star v₂)
    rw [Finset.disjoint_left]
    intro T hT₁ hT₂
    rw [Finset.mem_image] at hT₁ hT₂
    obtain ⟨s₁, hs₁, rfl⟩ := hT₁
    obtain ⟨s₂, hs₂, heq⟩ := hT₂
    rw [Finset.mem_powersetCard] at hs₁ hs₂
    obtain ⟨a, b, c, hab, -, -, hs₁_eq⟩ := Finset.card_eq_three.mp hs₁.2
    have ha_adj : G.Adj v₁ a := (G.mem_neighborFinset v₁ a).mp (hs₁.1 (hs₁_eq ▸ by simp))
    have hb_adj : G.Adj v₁ b := (G.mem_neighborFinset v₁ b).mp (hs₁.1 (hs₁_eq ▸ by simp))
    let e₁ : G.edgeSet := ⟨s(v₁, a), ha_adj⟩
    let e₂ : G.edgeSet := ⟨s(v₁, b), hb_adj⟩
    have he₁_in : e₁ ∈ mapStar v₁ s₁ := by simp [mapStar, e₁, hs₁_eq]
    have he₂_in : e₂ ∈ mapStar v₁ s₁ := by simp [mapStar, e₂, hs₁_eq]
    rw [← heq] at he₁_in he₂_in
    simp only [mapStar, Finset.mem_filter, Finset.mem_univ, true_and] at he₁_in he₂_in
    obtain ⟨u₁, -, hu₁⟩ := he₁_in
    obtain ⟨u₂, -, hu₂⟩ := he₂_in
    have hv₂_e₁ : v₂ ∈ (e₁ : Sym2 V) := by rw [hu₁]; exact Sym2.mem_mk_left _ _
    have hv₂_e₂ : v₂ ∈ (e₂ : Sym2 V) := by rw [hu₂]; exact Sym2.mem_mk_left _ _
    have h₁₂ : e₁ ≠ e₂ := fun h ↦ hab <| by
      have hb' : b ∈ (e₁ : Sym2 V) := (congrArg Subtype.val h) ▸ Sym2.mem_mk_right v₁ b
      simp only [e₁, Sym2.mem_iff] at hb'
      exact hb'.elim (fun hv ↦ (hb_adj.ne hv.symm).elim) Eq.symm
    have huniq := exists_unique_vert_of_star_triple (e₁ := e₁) (e₂ := e₂) (e₃ := e₁) h₁₂
      ⟨v₁, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
    have hv_eq : v₂ = v₁ :=
      huniq.unique ⟨hv₂_e₁, hv₂_e₂, hv₂_e₁⟩
        ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
    exact hne hv_eq.symm
  have htri_star_disj : Disjoint S_tri (Finset.univ.biUnion S_star) := by
    rw [Finset.disjoint_left]
    intro T hT_tri hT_star
    rw [Finset.mem_image] at hT_tri
    rw [Finset.mem_biUnion] at hT_star
    obtain ⟨t, ht, rfl⟩ := hT_tri
    obtain ⟨v, -, hT_v⟩ := hT_star
    rw [Finset.mem_image] at hT_v
    obtain ⟨s, hs, heq⟩ := hT_v
    rw [Finset.mem_powersetCard] at hs
    obtain ⟨a, b, c, hab, hbc, hca, hs_eq⟩ := Finset.card_eq_three.mp hs.2
    have ha_adj : G.Adj v a := (G.mem_neighborFinset v a).mp (hs.1 (hs_eq ▸ by simp))
    have hb_adj : G.Adj v b := (G.mem_neighborFinset v b).mp (hs.1 (hs_eq ▸ by simp))
    have hc_adj : G.Adj v c := (G.mem_neighborFinset v c).mp (hs.1 (hs_eq ▸ by simp))
    have he₁ : ⟨s(v, a), ha_adj⟩ ∈ mapStar v s := by simp [mapStar, hs_eq]
    have he₂ : ⟨s(v, b), hb_adj⟩ ∈ mapStar v s := by simp [mapStar, hs_eq]
    have he₃ : ⟨s(v, c), hc_adj⟩ ∈ mapStar v s := by simp [mapStar, hs_eq]
    rw [heq] at he₁ he₂ he₃
    simp only [mapTri, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂ he₃
    have hv_t : v ∈ t := he₁ v (Sym2.mem_mk_left _ _)
    have ha_t : a ∈ t := he₁ a (Sym2.mem_mk_right _ _)
    have hb_t : b ∈ t := he₂ b (Sym2.mem_mk_right _ _)
    have hc_t : c ∈ t := he₃ c (Sym2.mem_mk_right _ _)
    have h4 : ({v, a, b, c} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hca]
      · simp [hab, hbc]
      · simp [ha_adj.ne, hb_adj.ne, hc_adj.ne]
    have hle : ({v, a, b, c} : Finset V).card ≤ t.card :=
      Finset.card_le_card fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
    rw [SimpleGraph.mem_cliqueFinset_iff] at ht
    rw [h4, ht.card_eq] at hle
    omega
  have hunion : G.lineGraph.cliqueFinset 3 = S_tri ∪ Finset.univ.biUnion S_star := by
    ext T
    constructor
    · intro hT
      rw [SimpleGraph.mem_cliqueFinset_iff] at hT
      obtain ⟨e₁, e₂, e₃, h₁₂, h₃₁, h₂₃, rfl⟩ := SimpleGraph.is3Clique_iff.mp hT
      rcases edgeSet_commonVert_of_triangle_in_lineGraph h₁₂ h₂₃ h₃₁.symm with
          ⟨v, hv₁, hv₂, hv₃⟩ | ⟨a, b, c, hab, hbc, hca, rfl, rfl, rfl⟩
      · apply Finset.mem_union_right
        rw [Finset.mem_biUnion]
        let getOther := fun (e : G.edgeSet) (hv : v ∈ (e : Sym2 V)) ↦
          if v = e.1.out.1 then e.1.out.2 else e.1.out.1
        have hgetOther : ∀ (e : G.edgeSet) (hv : v ∈ (e : Sym2 V)),
            G.Adj v (getOther e hv) ∧ (e : Sym2 V) = s(v, getOther e hv) := by
          intro e hv
          have hout : s(e.1.out.1, e.1.out.2) = (e : Sym2 V) := Sym2.mk_fst_out_snd_out e.1
          have hadj_out : G.Adj e.1.out.1 e.1.out.2 := by
            have hm := e.2
            rwa [← hout] at hm
          have hv' : v = e.1.out.1 ∨ v = e.1.out.2 := by
            rwa [← hout, Sym2.mem_iff] at hv
          dsimp only [getOther]
          rcases hv' with rfl | rfl
          · simp only [↓reduceIte]
            exact ⟨hadj_out, hout.symm⟩
          · simp only [hadj_out.ne.symm, ↓reduceIte]
            exact ⟨hadj_out.symm, hout.symm.trans Sym2.eq_swap⟩
        let w₁ := getOther e₁ hv₁
        let w₂ := getOther e₂ hv₂
        let w₃ := getOther e₃ hv₃
        obtain ⟨hadj₁, hs₁⟩ := hgetOther e₁ hv₁
        obtain ⟨hadj₂, hs₂⟩ := hgetOther e₂ hv₂
        obtain ⟨hadj₃, hs₃⟩ := hgetOther e₃ hv₃
        have hw₁₂ : w₁ ≠ w₂ := fun h ↦
          h₁₂.ne (Subtype.ext (hs₁.trans ((congrArg (s(v, ·)) h).trans hs₂.symm)))
        have hw₂₃ : w₂ ≠ w₃ := fun h ↦
          h₂₃.ne (Subtype.ext (hs₂.trans ((congrArg (s(v, ·)) h).trans hs₃.symm)))
        have hw₃₁ : w₃ ≠ w₁ := fun h ↦
          h₃₁.symm.ne (Subtype.ext (hs₃.trans ((congrArg (s(v, ·)) h).trans hs₁.symm)))
        refine ⟨v, Finset.mem_univ v, Finset.mem_image.mpr ⟨{w₁, w₂, w₃}, ?_, ?_⟩⟩
        · rw [Finset.mem_powersetCard]
          refine ⟨fun w hw ↦ ?_, ?_⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rw [G.mem_neighborFinset]
            rcases hw with rfl | rfl | rfl <;> assumption
          · rw [Finset.card_insert_of_notMem, Finset.card_pair hw₂₃]
            simp [hw₁₂, hw₃₁.symm]
        · ext e
          simp only [mapStar, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨w, hw, hwe⟩
            rcases hw with rfl | rfl | rfl
            · left; exact Subtype.ext (hwe.trans hs₁.symm)
            · right; left; exact Subtype.ext (hwe.trans hs₂.symm)
            · right; right; exact Subtype.ext (hwe.trans hs₃.symm)
          · rintro (rfl | rfl | rfl)
            · exact ⟨w₁, Or.inl rfl, hs₁⟩
            · exact ⟨w₂, Or.inr (Or.inl rfl), hs₂⟩
            · exact ⟨w₃, Or.inr (Or.inr rfl), hs₃⟩
      · apply Finset.mem_union_left
        refine Finset.mem_image.mpr ⟨{a, b, c}, ?_, ?_⟩
        · rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_triple_iff]
          exact ⟨hab, hca.symm, hbc⟩
        · exact hmapTri_eq hab hbc hca
    · intro hT
      rcases Finset.mem_union.mp hT with h_tri | h_star
      · rw [Finset.mem_image] at h_tri
        obtain ⟨t, ht, rfl⟩ := h_tri
        exact hmapTri_mem ht
      · rw [Finset.mem_biUnion] at h_star
        obtain ⟨v, -, hT_v⟩ := h_star
        rw [Finset.mem_image] at hT_v
        obtain ⟨s, hs, rfl⟩ := hT_v
        exact hmapStar_mem v s hs
  rw [triangleCount_def, hunion, Finset.card_union_of_disjoint htri_star_disj, htri_card,
    Finset.card_biUnion
      (fun v₁ _ v₂ _ hne ↦ hstar_disj (Finset.mem_univ v₁) (Finset.mem_univ v₂) hne)]
  congr 1
  exact Finset.sum_congr rfl fun v _ ↦ hstar_card v

private lemma totalGraph_triangle_dichotomy [DecidableEq V] {G : SimpleGraph V}
    {T : Finset (V ⊕ G.edgeSet)} (hT : G.totalGraph.IsNClique 3 T) :
    (∃ t : Finset V, G.IsNClique 3 t ∧ T = t.image Sum.inl) ∨
      (∃ (e : G.edgeSet) (u v : V), u ≠ v ∧ (e : Sym2 V) = s(u, v) ∧
        T = {Sum.inl u, Sum.inl v, Sum.inr e}) ∨
      (∃ (v : V) (e₁ e₂ : G.edgeSet), e₁ ≠ e₂ ∧ v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V) ∧
        T = {Sum.inl v, Sum.inr e₁, Sum.inr e₂}) ∨
      (∃ t : Finset G.edgeSet, G.lineGraph.IsNClique 3 t ∧ T = t.image Sum.inr) := by
  classical
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := SimpleGraph.is3Clique_iff.mp hT
  rcases x with u₁ | e₁ <;> rcases y with u₂ | e₂ <;> rcases z with u₃ | e₃
  · -- (inl, inl, inl) -> type (a)
    refine Or.inl ⟨{u₁, u₂, u₃}, ?_, by simp [Finset.image_insert]⟩
    rw [SimpleGraph.is3Clique_triple_iff]
    exact ⟨hxy, hxz, hyz⟩
  · -- (inl u₁, inl u₂, inr e₃) -> type (b)
    have hne : u₁ ≠ u₂ := fun h ↦ hxy.ne (congrArg Sum.inl h)
    refine Or.inr (Or.inl ⟨e₃, u₁, u₂, hne, ?_, by simp⟩)
    exact sym2_eq_pair_of_mem_of_ne hne hxz hyz
  · -- (inl u₁, inr e₂, inl u₃) -> type (b)
    have hne : u₁ ≠ u₃ := fun h ↦ hxz.ne (congrArg Sum.inl h)
    refine Or.inr (Or.inl ⟨e₂, u₁, u₃, hne, ?_, ?_⟩)
    · exact sym2_eq_pair_of_mem_of_ne hne hxy hyz
    · ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · -- (inl u₁, inr e₂, inr e₃) -> type (c)
    refine Or.inr (Or.inr (Or.inl ⟨u₁, e₂, e₃, hyz.1, hxy, hxz, rfl⟩))
  · -- (inr e₁, inl u₂, inl u₃) -> type (b)
    have hne : u₂ ≠ u₃ := fun h ↦ hyz.ne (congrArg Sum.inl h)
    refine Or.inr (Or.inl ⟨e₁, u₂, u₃, hne, ?_, ?_⟩)
    · exact sym2_eq_pair_of_mem_of_ne hne hxy hxz
    · ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · -- (inr e₁, inl u₂, inr e₃) -> type (c)
    refine Or.inr (Or.inr (Or.inl ⟨u₂, e₁, e₃, hxz.1, hxy, hyz, ?_⟩))
    ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · -- (inr e₁, inr e₂, inl u₃) -> type (c)
    refine Or.inr (Or.inr (Or.inl ⟨u₃, e₁, e₂, hxy.1, hxz, hyz, ?_⟩))
    ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · -- (inr e₁, inr e₂, inr e₃) -> type (d)
    refine Or.inr (Or.inr (Or.inr ⟨{e₁, e₂, e₃}, ?_, by simp [Finset.image_insert]⟩))
    rw [SimpleGraph.is3Clique_triple_iff]
    exact ⟨(totalGraph_adj_inr_inr_iff_lineGraph).mp hxy,
      (totalGraph_adj_inr_inr_iff_lineGraph).mp hxz,
      (totalGraph_adj_inr_inr_iff_lineGraph).mp hyz⟩

private lemma sum_choose_two_add_choose_three (n : ℕ) :
    n.choose 2 + n.choose 3 = (n + 1).choose 3 :=
  (Nat.choose_succ_succ' n 2).symm.trans (by rw [add_comm])

/-- Triangle count of the total graph $\mathcal{T}_*(G)$: for a finite simple graph `G` with
`t = triangleCount G` triangles and `m = G.edgeFinset.card` edges, `G.totalGraph` has
$$2t + m + \sum_{v \in V(G)} \binom{d(v) + 1}{3}$$
triangles, arising from four disjoint families:
* (a) triangles of `G` in `V`, contributing $t$;
* (b) vertex-edge triangles `{u, v, uv}`, contributing $m$;
* (c) vertex-star triangles `{v, vw₁, vw₂}`, contributing $\sum_v \binom{d(v)}{2}$;
* (d) triangles of `G.lineGraph` in `E(G)`, contributing $t + \sum_v \binom{d(v)}{3}$. -/
theorem triangleCount_totalGraph [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [DecidableRel G.totalGraph.Adj] :
    triangleCount G.totalGraph =
      2 * triangleCount G + G.edgeFinset.card + ∑ v : V, (G.degree v + 1).choose 3 := by
  classical
  let _ : DecidableRel G.lineGraph.Adj := Classical.decRel _
  let mapA (t : Finset V) : Finset (V ⊕ G.edgeSet) := t.image Sum.inl
  let mapB (e : G.edgeSet) : Finset (V ⊕ G.edgeSet) :=
    {Sum.inl e.1.out.1, Sum.inl e.1.out.2, Sum.inr e}
  let mapC (v : V) (s : Finset V) : Finset (V ⊕ G.edgeSet) :=
    insert (Sum.inl v) (Finset.univ.filter (fun e : G.edgeSet ↦ ∃ w ∈ s, (e : Sym2 V) = s(v, w))
      |>.image Sum.inr)
  let mapD (T : Finset G.edgeSet) : Finset (V ⊕ G.edgeSet) := T.image Sum.inr
  let FA : Finset (Finset (V ⊕ G.edgeSet)) := (G.cliqueFinset 3).image mapA
  let FB : Finset (Finset (V ⊕ G.edgeSet)) := Finset.univ.image mapB
  let FC_v (v : V) : Finset (Finset (V ⊕ G.edgeSet)) :=
    ((G.neighborFinset v).powersetCard 2).image (mapC v)
  let FC : Finset (Finset (V ⊕ G.edgeSet)) := Finset.univ.biUnion FC_v
  let FD : Finset (Finset (V ⊕ G.edgeSet)) := (G.lineGraph.cliqueFinset 3).image mapD
  have hFA_inj : Set.InjOn mapA (G.cliqueFinset 3 : Set (Finset V)) := fun t₁ _ t₂ _ heq ↦
    Finset.image_injective Sum.inl_injective heq
  have hFB_inj : Function.Injective mapB := by
    intro e₁ e₂ heq
    have hmem : Sum.inr e₁ ∈ mapB e₂ := by rw [← heq]; simp [mapB]
    simp only [mapB, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Sum.inr.injEq,
      false_or] at hmem
    exact hmem
  have hFC_inj : ∀ v : V,
      Set.InjOn (mapC v) (((G.neighborFinset v).powersetCard 2 : Finset (Finset V)) :
        Set (Finset V)) := by
    intro v s₁ hs₁ s₂ hs₂ heq
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hs₁ hs₂
    ext w
    have hmem : ∀ s : Finset V, s ⊆ G.neighborFinset v →
        (w ∈ s ↔ ∃ e : G.edgeSet, Sum.inr e ∈ mapC v s ∧ w ∈ (e : Sym2 V) ∧ w ≠ v) := by
      intro s hs
      constructor
      · intro hw
        have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp (hs hw)
        refine ⟨⟨s(v, w), hadj⟩, ?_, Sym2.mem_mk_right v w, hadj.ne.symm⟩
        simp only [mapC, Finset.mem_insert, reduceCtorEq, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and, Sum.inr.injEq, exists_eq_right, false_or]
        exact ⟨w, hw, rfl⟩
      · rintro ⟨e, he, hwe, hwv⟩
        simp only [mapC, Finset.mem_insert, reduceCtorEq, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and, Sum.inr.injEq, exists_eq_right, false_or] at he
        obtain ⟨u, hu, heu⟩ := he
        rw [heu, Sym2.mem_iff] at hwe
        rcases hwe with rfl | rfl
        · exact (hwv rfl).elim
        · exact hu
    rw [hmem s₁ hs₁.1, heq, ← hmem s₂ hs₂.1]
  have hFD_inj : Set.InjOn mapD (G.lineGraph.cliqueFinset 3 : Set (Finset G.edgeSet)) :=
    fun T₁ _ T₂ _ heq ↦ Finset.image_injective Sum.inr_injective heq
  have hFC_disj : ((Finset.univ : Finset V) : Set V).PairwiseDisjoint FC_v := by
    intro v₁ _ v₂ _ hne
    change Disjoint (FC_v v₁) (FC_v v₂)
    rw [Finset.disjoint_left]
    intro T hT₁ hT₂
    rw [Finset.mem_image] at hT₁ hT₂
    obtain ⟨s₁, _, rfl⟩ := hT₁
    obtain ⟨s₂, hs₂, heq⟩ := hT₂
    have hv₁ : Sum.inl v₁ ∈ mapC v₂ s₂ := by rw [heq]; simp [mapC]
    simp only [mapC, Finset.mem_insert, Sum.inl.injEq, Finset.mem_image, reduceCtorEq,
      and_false, exists_false, or_false] at hv₁
    exact hne hv₁
  have hcard_FA : ∀ T ∈ FA, (T.filter fun x ↦ x.isLeft).card = 3 := by
    intro T hT
    rw [Finset.mem_image] at hT
    obtain ⟨t, ht, rfl⟩ := hT
    rw [Finset.filter_image]
    have hf : (t.filter (fun x ↦ (Sum.inl x : V ⊕ G.edgeSet).isLeft)) = t := by
      ext x; simp
    rw [hf, Finset.card_image_of_injective _ Sum.inl_injective]
    exact ((SimpleGraph.mem_cliqueFinset_iff).mp ht).card_eq
  have hcard_FB : ∀ T ∈ FB, (T.filter fun x ↦ x.isLeft).card = 2 := by
    intro T hT
    rw [Finset.mem_image] at hT
    obtain ⟨e, -, rfl⟩ := hT
    have hne12 : e.1.out.1 ≠ e.1.out.2 := by
      have hm : (e : Sym2 V) ∈ G.edgeSet := e.2
      rw [← Sym2.mk_fst_out_snd_out e.1] at hm
      exact hm.ne
    have hflt : (mapB e).filter (fun x ↦ x.isLeft) =
        {Sum.inl e.1.out.1, Sum.inl e.1.out.2} := by
      ext x
      simp only [mapB, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hx⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · simp at hx
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, rfl⟩
        · exact ⟨Or.inr (Or.inl rfl), rfl⟩
    rw [hflt, Finset.card_pair (Sum.inl_injective.ne hne12)]
  have hcard_FC : ∀ T ∈ FC, (T.filter fun x ↦ x.isLeft).card = 1 := by
    intro T hT
    rw [Finset.mem_biUnion] at hT
    obtain ⟨v, -, hT_v⟩ := hT
    rw [Finset.mem_image] at hT_v
    obtain ⟨s, -, rfl⟩ := hT_v
    have hflt : (mapC v s).filter (fun x ↦ x.isLeft) = {Sum.inl v} := by
      ext x
      simp only [mapC, Finset.mem_filter, Finset.mem_insert, Finset.mem_image,
        Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | ⟨e, _, rfl⟩, hx⟩
        · rfl
        · simp at hx
      · rintro rfl
        exact ⟨Or.inl rfl, rfl⟩
    rw [hflt, Finset.card_singleton]
  have hcard_FD : ∀ T ∈ FD, (T.filter fun x ↦ x.isLeft).card = 0 := by
    intro T hT
    rw [Finset.mem_image] at hT
    obtain ⟨t, -, rfl⟩ := hT
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    simp only [mapD, Finset.mem_filter, Finset.mem_image] at hx
    rcases hx with ⟨⟨e, _, rfl⟩, hx'⟩
    simp at hx'
  have hFA_card : FA.card = triangleCount G := by
    rw [Finset.card_image_of_injOn hFA_inj, triangleCount_def]
  have hFB_card : FB.card = G.edgeFinset.card := by
    rw [Finset.card_image_of_injective _ hFB_inj, Finset.card_univ, ← SimpleGraph.edgeFinset_card]
  have hFC_card : FC.card = ∑ v : V, (G.degree v).choose 2 := by
    rw [Finset.card_biUnion
      (fun v₁ _ v₂ _ hne ↦ hFC_disj (Finset.mem_univ v₁) (Finset.mem_univ v₂) hne)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.card_image_of_injOn (hFC_inj v), Finset.card_powersetCard,
      G.card_neighborFinset_eq_degree]
  have hFD_card : FD.card = triangleCount G.lineGraph := by
    rw [Finset.card_image_of_injOn hFD_inj, triangleCount_def]
  have hunion : G.totalGraph.cliqueFinset 3 = FA ∪ FB ∪ FC ∪ FD := by
    ext T
    constructor
    · intro hT
      rw [SimpleGraph.mem_cliqueFinset_iff] at hT
      rcases totalGraph_triangle_dichotomy hT with
        ⟨t, ht, rfl⟩ | ⟨e, u, v, huv, he_eq, rfl⟩ | ⟨v, e₁, e₂, hne, hv₁, hv₂, rfl⟩ |
          ⟨t, ht, rfl⟩
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
        refine Finset.mem_image.mpr ⟨t, (SimpleGraph.mem_cliqueFinset_iff).mpr ht, ?_⟩
        ext x; simp [mapA]
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
        refine Finset.mem_image.mpr ⟨e, Finset.mem_univ e, ?_⟩
        have hout : s(e.1.out.1, e.1.out.2) = s(u, v) :=
          (Sym2.mk_fst_out_snd_out e.1).trans he_eq
        rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · ext x; simp [mapB, h1, h2]
        · ext x; simp only [mapB, h1, h2, Finset.mem_insert, Finset.mem_singleton]; tauto
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        rw [Finset.mem_biUnion]
        let getOther := fun (e : G.edgeSet) (hv : v ∈ (e : Sym2 V)) ↦
          if v = e.1.out.1 then e.1.out.2 else e.1.out.1
        have hgetOther : ∀ (e : G.edgeSet) (hv : v ∈ (e : Sym2 V)),
            G.Adj v (getOther e hv) ∧ (e : Sym2 V) = s(v, getOther e hv) := by
          intro e hv
          have hout : s(e.1.out.1, e.1.out.2) = (e : Sym2 V) := Sym2.mk_fst_out_snd_out e.1
          have hadj_out : G.Adj e.1.out.1 e.1.out.2 := by
            have hm := e.2
            rwa [← hout] at hm
          have hv' : v = e.1.out.1 ∨ v = e.1.out.2 := by
            rwa [← hout, Sym2.mem_iff] at hv
          dsimp only [getOther]
          rcases hv' with rfl | rfl
          · simp only [↓reduceIte]
            exact ⟨hadj_out, hout.symm⟩
          · simp only [hadj_out.ne.symm, ↓reduceIte]
            exact ⟨hadj_out.symm, hout.symm.trans Sym2.eq_swap⟩
        let w₁ := getOther e₁ hv₁
        let w₂ := getOther e₂ hv₂
        obtain ⟨hadj₁, hs₁⟩ := hgetOther e₁ hv₁
        obtain ⟨hadj₂, hs₂⟩ := hgetOther e₂ hv₂
        have hw₁₂ : w₁ ≠ w₂ := fun h ↦
          hne (Subtype.ext (hs₁.trans ((congrArg (s(v, ·)) h).trans hs₂.symm)))
        refine ⟨v, Finset.mem_univ v, Finset.mem_image.mpr ⟨{w₁, w₂}, ?_, ?_⟩⟩
        · rw [Finset.mem_powersetCard]
          refine ⟨fun w hw ↦ ?_, Finset.card_pair hw₁₂⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rw [G.mem_neighborFinset]
          rcases hw with rfl | rfl <;> assumption
        · ext x
          simp only [mapC, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.mem_singleton]
          rcases x with u | e
          · simp
          · simp only [reduceCtorEq, Sum.inr.injEq, false_or, exists_eq_right]
            constructor
            · rintro ⟨w, rfl | rfl, hwe⟩
              · exact Or.inl (Subtype.ext (hwe.trans hs₁.symm))
              · exact Or.inr (Subtype.ext (hwe.trans hs₂.symm))
            · rintro (rfl | rfl)
              · exact ⟨w₁, Or.inl rfl, hs₁⟩
              · exact ⟨w₂, Or.inr rfl, hs₂⟩
      · refine Finset.mem_union_right _ ?_
        refine Finset.mem_image.mpr ⟨t, (SimpleGraph.mem_cliqueFinset_iff).mpr ht, ?_⟩
        ext x; simp [mapD]
    · intro hT
      rw [SimpleGraph.mem_cliqueFinset_iff]
      rcases Finset.mem_union.mp hT with hABC | hD
      · rcases Finset.mem_union.mp hABC with hAB | hC
        · rcases Finset.mem_union.mp hAB with hA | hB
          · rw [Finset.mem_image] at hA
            obtain ⟨t, ht, rfl⟩ := hA
            rw [SimpleGraph.mem_cliqueFinset_iff] at ht
            obtain ⟨a, b, c, hab, hbc, hca, rfl⟩ := triangle_edgeFinset_map ht
            simp only [mapA, Finset.image_insert, Finset.image_singleton,
              SimpleGraph.is3Clique_triple_iff, totalGraph_adj_inl_inl]
            exact ⟨hab, hca.symm, hbc⟩
          · rw [Finset.mem_image] at hB
            obtain ⟨e, -, rfl⟩ := hB
            have hout : s(e.1.out.1, e.1.out.2) = e.1 := Sym2.mk_fst_out_snd_out e.1
            have hadj : G.Adj e.1.out.1 e.1.out.2 := by
              have hm := e.2
              rwa [← hout] at hm
            dsimp only [mapB]
            rw [SimpleGraph.is3Clique_triple_iff]
            refine ⟨hadj, ?_, ?_⟩
            · change e.1.out.1 ∈ (e : Sym2 V)
              exact Sym2.out_fst_mem e.1
            · change e.1.out.2 ∈ (e : Sym2 V)
              exact Sym2.out_snd_mem e.1
        · rw [Finset.mem_biUnion] at hC
          obtain ⟨v, -, hCv⟩ := hC
          rw [Finset.mem_image] at hCv
          obtain ⟨s, hs, rfl⟩ := hCv
          rw [Finset.mem_powersetCard] at hs
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
          have hadj_a : G.Adj v a := (G.mem_neighborFinset v a).mp (hs.1 (by simp))
          have hadj_b : G.Adj v b := (G.mem_neighborFinset v b).mp (hs.1 (by simp))
          let e₁ : G.edgeSet := ⟨s(v, a), hadj_a⟩
          let e₂ : G.edgeSet := ⟨s(v, b), hadj_b⟩
          have h₁₂ : e₁ ≠ e₂ := fun h ↦ hab <| by
            have hb' : b ∈ (e₁ : Sym2 V) := (congrArg Subtype.val h) ▸ Sym2.mem_mk_right v b
            simp only [e₁, Sym2.mem_iff] at hb'
            exact hb'.elim (fun hv ↦ (hadj_b.ne hv.symm).elim) Eq.symm
          have hset : mapC v {a, b} = {Sum.inl v, Sum.inr e₁, Sum.inr e₂} := by
            ext x
            simp only [mapC, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and, Finset.mem_singleton]
            rcases x with u | e
            · simp
            · simp only [reduceCtorEq, Sum.inr.injEq, exists_eq_right, false_or]
              constructor
              · rintro ⟨w, rfl | rfl, hwe⟩
                · exact Or.inl (Subtype.ext hwe)
                · exact Or.inr (Subtype.ext hwe)
              · rintro (rfl | rfl)
                · exact ⟨a, Or.inl rfl, rfl⟩
                · exact ⟨b, Or.inr rfl, rfl⟩
          rw [hset, SimpleGraph.is3Clique_triple_iff]
          refine ⟨Sym2.mem_mk_left v a, Sym2.mem_mk_left v b, ?_⟩
          exact (totalGraph_adj_inr_inr_iff_lineGraph).mpr
            (SimpleGraph.lineGraph_adj_iff_exists.mpr
              ⟨h₁₂, v, Sym2.mem_mk_left v a, Sym2.mem_mk_left v b⟩)
      · rw [Finset.mem_image] at hD
        obtain ⟨t, ht, rfl⟩ := hD
        rw [SimpleGraph.mem_cliqueFinset_iff] at ht
        obtain ⟨e₁, e₂, e₃, h₁₂, h₁₃, h₂₃, rfl⟩ := SimpleGraph.is3Clique_iff.mp ht
        simp only [mapD, Finset.image_insert, Finset.image_singleton,
          SimpleGraph.is3Clique_triple_iff, totalGraph_adj_inr_inr_iff_lineGraph]
        exact ⟨h₁₂, h₁₃, h₂₃⟩
  have hdisj : Disjoint FA FB ∧ Disjoint (FA ∪ FB) FC ∧ Disjoint (FA ∪ FB ∪ FC) FD := by
    refine ⟨Finset.disjoint_left.mpr fun T h1 h2 ↦ ?_,
      Finset.disjoint_left.mpr fun T h1 h2 ↦ ?_,
      Finset.disjoint_left.mpr fun T h1 h2 ↦ ?_⟩
    · have := (hcard_FA T h1).symm.trans (hcard_FB T h2)
      omega
    · have hc := hcard_FC T h2
      rcases Finset.mem_union.mp h1 with h1 | h1
      · have := (hcard_FA T h1).symm.trans hc; omega
      · have := (hcard_FB T h1).symm.trans hc; omega
    · have hd := hcard_FD T h2
      rcases Finset.mem_union.mp h1 with h1 | h1
      · rcases Finset.mem_union.mp h1 with h1 | h1
        · have := (hcard_FA T h1).symm.trans hd; omega
        · have := (hcard_FB T h1).symm.trans hd; omega
      · have := (hcard_FC T h1).symm.trans hd; omega
  rw [triangleCount_def, hunion, Finset.card_union_of_disjoint hdisj.2.2,
    Finset.card_union_of_disjoint hdisj.2.1, Finset.card_union_of_disjoint hdisj.1,
    hFA_card, hFB_card, hFC_card, hFD_card, triangleCount_lineGraph]
  have hsum : ∑ v : V, (G.degree v).choose 2 + ∑ v : V, (G.degree v).choose 3 =
      ∑ v : V, (G.degree v + 1).choose 3 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ sum_choose_two_add_choose_three (G.degree v)
  omega

private lemma total_triangleSign_type_a {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (τ : G.totalGraph.EdgeLabeling ℤˣ)
    (h_inl : ∀ {u v : V} (h : G.Adj u v),
      τ.get (Sum.inl u) (Sum.inl v) (SimpleGraph.totalGraph_adj_inl_inl.mpr h) = σ.get u v h)
    {t : Finset V} (ht : G.IsNClique 3 t)
    {T : Finset (V ⊕ G.edgeSet)} (hT : G.totalGraph.IsNClique 3 T)
    {_ : DecidableEq (V ⊕ G.edgeSet)} (hTeq : T = t.image Sum.inl) :
    triangleSign τ hT = triangleSign σ ht := by
  classical
  obtain ⟨a, b, c, hab, hbc, hca, rfl⟩ := triangle_edgeFinset_map ht
  have ha : Sum.inl a ∈ T := hTeq ▸ Finset.mem_image_of_mem _ (by simp)
  have hb : Sum.inl b ∈ T := hTeq ▸ Finset.mem_image_of_mem _ (by simp)
  have hc : Sum.inl c ∈ T := hTeq ▸ Finset.mem_image_of_mem _ (by simp)
  rw [triangleSign_eq_mul_of_mem τ hT
      (SimpleGraph.totalGraph_adj_inl_inl.mpr hab)
      (SimpleGraph.totalGraph_adj_inl_inl.mpr hbc)
      (SimpleGraph.totalGraph_adj_inl_inl.mpr hca) ha hb hc,
    triangleSign_eq_mul_of_mem σ ht hab hbc hca (by simp) (by simp) (by simp),
    h_inl hab, h_inl hbc, h_inl hca]

private lemma total_triangleSign_type_b {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) (τ : G.totalGraph.EdgeLabeling ℤˣ)
    (h_inl : ∀ {u v : V} (h : G.Adj u v),
      τ.get (Sum.inl u) (Sum.inl v) (SimpleGraph.totalGraph_adj_inl_inl.mpr h) = σ.get u v h)
    (h_inc : ∀ {v : V} {e : G.edgeSet} (h : v ∈ (e : Sym2 V)),
      τ.get (Sum.inl v) (Sum.inr e) (SimpleGraph.totalGraph_adj_inl_inr.mpr h) = η.incUnit h)
    {e : G.edgeSet} {u v : V} (heq : (e : Sym2 V) = s(u, v))
    {T : Finset (V ⊕ G.edgeSet)} (hT : G.totalGraph.IsNClique 3 T)
    {_ : DecidableEq (V ⊕ G.edgeSet)} (hTeq : T = {Sum.inl u, Sum.inl v, Sum.inr e}) :
    triangleSign τ hT = -1 := by
  classical
  have hadj : G.Adj u v := by
    have hm : (e : Sym2 V) ∈ G.edgeSet := e.2
    rwa [heq] at hm
  have hue : u ∈ (e : Sym2 V) := heq ▸ Sym2.mem_mk_left u v
  have hve : v ∈ (e : Sym2 V) := heq ▸ Sym2.mem_mk_right u v
  have ha : Sum.inl u ∈ T := hTeq ▸ Finset.mem_insert_self _ _
  have hb : Sum.inl v ∈ T := hTeq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hc : Sum.inr e ∈ T :=
    hTeq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [triangleSign_eq_mul_of_mem τ hT
      (SimpleGraph.totalGraph_adj_inl_inl.mpr hadj)
      (SimpleGraph.totalGraph_adj_inl_inr.mpr hve)
      (SimpleGraph.totalGraph_adj_inl_inr.mpr hue).symm ha hb hc,
    h_inl hadj, h_inc hve, SimpleGraph.EdgeLabeling.get_comm (x := Sum.inl u) (y := Sum.inr e),
    h_inc hue]
  have hmul : η.val u e * η.val v e = -(σ.get u v hadj : ℤ) := by
    have he_eq : e = ⟨s(u, v), hadj⟩ := Subtype.ext heq
    subst he_eq; exact η.mul_eq_neg_sign hadj
  apply Units.ext
  have hsq : (σ.get u v hadj : ℤ) * (σ.get u v hadj : ℤ) = 1 := by
    rcases Int.units_eq_one_or (σ.get u v hadj) with h | h <;> simp [h]
  calc ((σ.get u v hadj * η.incUnit hve * η.incUnit hue : ℤˣ) : ℤ)
      = (σ.get u v hadj : ℤ) * (η.val u e * η.val v e) := by
        simp only [Units.val_mul, Orientation.coe_incUnit]; ring
    _ = -((σ.get u v hadj : ℤ) * (σ.get u v hadj : ℤ)) := by rw [hmul]; ring
    _ = -1 := by rw [hsq]

private lemma total_triangleSign_type_c {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) (τ : G.totalGraph.EdgeLabeling ℤˣ) (eps : ℤˣ)
    (h_inc : ∀ {v : V} {e : G.edgeSet} (h : v ∈ (e : Sym2 V)),
      τ.get (Sum.inl v) (Sum.inr e) (SimpleGraph.totalGraph_adj_inl_inr.mpr h) = η.incUnit h)
    (h_inr : ∀ {e₁ e₂ : G.edgeSet} {v : V} (h : G.lineGraph.Adj e₁ e₂)
      (hv₁ : v ∈ (e₁ : Sym2 V)) (hv₂ : v ∈ (e₂ : Sym2 V)),
      τ.get (Sum.inr e₁) (Sum.inr e₂) ((totalGraph_adj_inr_inr_iff_lineGraph).mpr h) =
        eps * (η.incUnit hv₁ * η.incUnit hv₂))
    {v : V} {e₁ e₂ : G.edgeSet} (hne : e₁ ≠ e₂)
    (hv₁ : v ∈ (e₁ : Sym2 V)) (hv₂ : v ∈ (e₂ : Sym2 V))
    {T : Finset (V ⊕ G.edgeSet)} (hT : G.totalGraph.IsNClique 3 T)
    {_ : DecidableEq (V ⊕ G.edgeSet)} (hTeq : T = {Sum.inl v, Sum.inr e₁, Sum.inr e₂}) :
    triangleSign τ hT = eps := by
  classical
  have hadj12 : G.lineGraph.Adj e₁ e₂ :=
    SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hne, v, hv₁, hv₂⟩
  have ha : Sum.inl v ∈ T := hTeq ▸ Finset.mem_insert_self _ _
  have hb : Sum.inr e₁ ∈ T := hTeq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hc : Sum.inr e₂ ∈ T :=
    hTeq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [triangleSign_eq_mul_of_mem τ hT
      (SimpleGraph.totalGraph_adj_inl_inr.mpr hv₁)
      ((totalGraph_adj_inr_inr_iff_lineGraph).mpr hadj12)
      (SimpleGraph.totalGraph_adj_inl_inr.mpr hv₂).symm ha hb hc,
    h_inc hv₁, h_inr hadj12 hv₁ hv₂, SimpleGraph.EdgeLabeling.get_comm, h_inc hv₂]
  apply Units.ext
  have h1sq : (η.incUnit hv₁ : ℤ) * (η.incUnit hv₁ : ℤ) = 1 := by
    rcases Int.units_eq_one_or (η.incUnit hv₁) with h | h <;> simp [h]
  have h2sq : (η.incUnit hv₂ : ℤ) * (η.incUnit hv₂ : ℤ) = 1 := by
    rcases Int.units_eq_one_or (η.incUnit hv₂) with h | h <;> simp [h]
  calc ((η.incUnit hv₁ * (eps * (η.incUnit hv₁ * η.incUnit hv₂)) * η.incUnit hv₂ : ℤˣ) : ℤ)
      = (eps : ℤ) * (((η.incUnit hv₁ : ℤ) * (η.incUnit hv₁ : ℤ)) *
          ((η.incUnit hv₂ : ℤ) * (η.incUnit hv₂ : ℤ))) := by
        simp only [Units.val_mul]; ring
    _ = (eps : ℤ) := by rw [h1sq, h2sq]; ring

private lemma total_triangleSign_type_d {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) (τ : G.totalGraph.EdgeLabeling ℤˣ) (eps : ℤˣ)
    (h_inr : ∀ {e₁ e₂ : G.edgeSet} {v : V} (h : G.lineGraph.Adj e₁ e₂)
      (hv₁ : v ∈ (e₁ : Sym2 V)) (hv₂ : v ∈ (e₂ : Sym2 V)),
      τ.get (Sum.inr e₁) (Sum.inr e₂) ((totalGraph_adj_inr_inr_iff_lineGraph).mpr h) =
        eps * (η.incUnit hv₁ * η.incUnit hv₂))
    {t_e : Finset G.edgeSet} (ht_e : G.lineGraph.IsNClique 3 t_e)
    {T : Finset (V ⊕ G.edgeSet)} (hT : G.totalGraph.IsNClique 3 T)
    (hTeq : ∀ x, x ∈ T ↔ ∃ e ∈ t_e, Sum.inr e = x) :
    (∃ v : V, ∀ e ∈ t_e, v ∈ (e : Sym2 V)) ∧ triangleSign τ hT = eps ∨
      ∃ (t : Finset V) (ht : G.IsNClique 3 t),
        (∀ e ∈ t_e, ∀ u ∈ (e : Sym2 V), u ∈ t) ∧
        triangleSign τ hT = (-eps) * triangleSign σ ht := by
  classical
  obtain ⟨e₁, e₂, e₃, h₁₂, h₁₃, h₂₃, rfl⟩ := SimpleGraph.is3Clique_iff.mp ht_e
  have hT_edges : Sum.inr e₁ ∈ T ∧ Sum.inr e₂ ∈ T ∧ Sum.inr e₃ ∈ T :=
    ⟨(hTeq _).mpr ⟨e₁, by simp, rfl⟩,
     (hTeq _).mpr ⟨e₂, by simp, rfl⟩,
     (hTeq _).mpr ⟨e₃, by simp, rfl⟩⟩
  have hsign_T : triangleSign τ hT =
      τ.get (Sum.inr e₁) (Sum.inr e₂) ((totalGraph_adj_inr_inr_iff_lineGraph).mpr h₁₂) *
      τ.get (Sum.inr e₂) (Sum.inr e₃) ((totalGraph_adj_inr_inr_iff_lineGraph).mpr h₂₃) *
      τ.get (Sum.inr e₃) (Sum.inr e₁) ((totalGraph_adj_inr_inr_iff_lineGraph).mpr h₁₃.symm) :=
    triangleSign_eq_mul_of_mem τ hT
      ((totalGraph_adj_inr_inr_iff_lineGraph).mpr h₁₂)
      ((totalGraph_adj_inr_inr_iff_lineGraph).mpr h₂₃)
      ((totalGraph_adj_inr_inr_iff_lineGraph).mpr h₁₃.symm)
      hT_edges.1 hT_edges.2.1 hT_edges.2.2
  have heps : (eps : ℤ) * (eps : ℤ) = 1 := by
    rcases Int.units_eq_one_or eps with h | h <;> simp [h]
  rcases edgeSet_commonVert_of_triangle_in_lineGraph h₁₂ h₂₃ h₁₃.symm with
      ⟨v, hv₁, hv₂, hv₃⟩ | ⟨a, b, c, hab, hbc, hca, he₁, he₂, he₃⟩
  · left
    refine ⟨⟨v, fun e he ↦ ?_⟩, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> assumption
    · rw [hsign_T, h_inr h₁₂ hv₁ hv₂, h_inr h₂₃ hv₂ hv₃, h_inr h₁₃.symm hv₃ hv₁]
      apply Units.ext
      have hsq : ∀ {e : G.edgeSet} (hv : v ∈ (e : Sym2 V)),
          (η.incUnit hv : ℤ) * (η.incUnit hv : ℤ) = 1 := fun hv ↦ by
        rcases Int.units_eq_one_or (η.incUnit hv) with h | h <;> simp [h]
      calc ((eps * (η.incUnit hv₁ * η.incUnit hv₂) *
              (eps * (η.incUnit hv₂ * η.incUnit hv₃)) *
              (eps * (η.incUnit hv₃ * η.incUnit hv₁)) : ℤˣ) : ℤ)
          = ((eps : ℤ) * (eps : ℤ)) * (eps : ℤ) *
              ((η.incUnit hv₁ : ℤ) * (η.incUnit hv₁ : ℤ)) *
              ((η.incUnit hv₂ : ℤ) * (η.incUnit hv₂ : ℤ)) *
              ((η.incUnit hv₃ : ℤ) * (η.incUnit hv₃ : ℤ)) := by
            simp only [Units.val_mul]; ring
        _ = (eps : ℤ) := by rw [heps, hsq hv₁, hsq hv₂, hsq hv₃]; ring
  · right
    have ht : G.IsNClique 3 ({a, b, c} : Finset V) :=
      (SimpleGraph.is3Clique_triple_iff).mpr ⟨hab, hca.symm, hbc⟩
    refine ⟨{a, b, c}, ht, ?_, ?_⟩
    · intro e he u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · rw [he₁, Sym2.mem_iff] at hu; rcases hu with rfl | rfl <;> simp
      · rw [he₂, Sym2.mem_iff] at hu; rcases hu with rfl | rfl <;> simp
      · rw [he₃, Sym2.mem_iff] at hu; rcases hu with rfl | rfl <;> simp
    · rw [hsign_T, triangleSign_eq_mul_of_mem σ ht hab hbc hca (by simp) (by simp) (by simp)]
      have hb1 : b ∈ (e₁ : Sym2 V) := by rw [he₁]; exact Sym2.mem_mk_right _ _
      have hb2 : b ∈ (e₂ : Sym2 V) := by rw [he₂]; exact Sym2.mem_mk_left _ _
      have hc2 : c ∈ (e₂ : Sym2 V) := by rw [he₂]; exact Sym2.mem_mk_right _ _
      have hc3 : c ∈ (e₃ : Sym2 V) := by rw [he₃]; exact Sym2.mem_mk_left _ _
      have ha3 : a ∈ (e₃ : Sym2 V) := by rw [he₃]; exact Sym2.mem_mk_right _ _
      have ha1 : a ∈ (e₁ : Sym2 V) := by rw [he₁]; exact Sym2.mem_mk_left _ _
      rw [h_inr h₁₂ hb1 hb2, h_inr h₂₃ hc2 hc3, h_inr h₁₃.symm ha3 ha1]
      have hed : ∀ (e : G.edgeSet) {u v : V} (hadj : G.Adj u v) (hs : e = ⟨s(u, v), hadj⟩)
          (hu : u ∈ (e : Sym2 V)) (hv : v ∈ (e : Sym2 V)),
          (η.incUnit hu : ℤ) * (η.incUnit hv : ℤ) = -(σ.get u v hadj : ℤ) := by
        intro e u v hadj hs hu hv; subst hs
        simpa only [Orientation.coe_incUnit] using η.mul_eq_neg_sign hadj
      have he1_prod := hed e₁ hab he₁ ha1 hb1
      have he2_prod := hed e₂ hbc he₂ hb2 hc2
      have he3_prod := hed e₃ hca he₃ hc3 ha3
      apply Units.ext
      calc ((eps * (η.incUnit hb1 * η.incUnit hb2) *
              (eps * (η.incUnit hc2 * η.incUnit hc3)) *
              (eps * (η.incUnit ha3 * η.incUnit ha1)) : ℤˣ) : ℤ)
          = ((eps : ℤ) * (eps : ℤ)) * (eps : ℤ) *
              (((η.incUnit ha1 : ℤ) * (η.incUnit hb1 : ℤ)) *
               ((η.incUnit hb2 : ℤ) * (η.incUnit hc2 : ℤ)) *
               ((η.incUnit hc3 : ℤ) * (η.incUnit ha3 : ℤ))) := by
            simp only [Units.val_mul]; ring
        _ = (eps : ℤ) * (-(σ.get a b hab : ℤ) * -(σ.get b c hbc : ℤ) * -(σ.get c a hca : ℤ)) := by
            rw [he1_prod, he2_prod, he3_prod, heps]; ring
        _ = ((-eps : ℤˣ) : ℤ) * ((σ.get a b hab * σ.get b c hbc * σ.get c a hca : ℤˣ) : ℤ) := by
            simp only [Units.val_neg, Units.val_mul]; ring

private noncomputable def triEdges (G : SimpleGraph V) [Fintype G.edgeSet]
    (t : Finset V) : Finset G.edgeSet := by
  classical
  exact Finset.univ.filter fun e : G.edgeSet ↦ ∀ u ∈ (e : Sym2 V), u ∈ t

private lemma triEdges_triple {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq V]
    [DecidableEq G.edgeSet] {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    triEdges G ({a, b, c} : Finset V) =
      ({⟨s(a, b), hab⟩, ⟨s(b, c), hbc⟩, ⟨s(c, a), hca⟩} : Finset G.edgeSet) := by
  classical
  ext e
  simp only [triEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with | _ u v =>
  have huv : u ≠ v := hs.ne
  constructor
  · intro hsub'
    have hu : u = a ∨ u = b ∨ u = c := by simpa using hsub' u (Sym2.mem_mk_left u v)
    have hv : v = a ∨ v = b ∨ v = c := by simpa using hsub' v (Sym2.mem_mk_right u v)
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    all_goals first | exact (huv rfl).elim | simp [Subtype.ext_iff, Sym2.eq_swap]
  · rintro (heq | heq | heq)
    · exact sym2_mem_triple_of_eq (congrArg Subtype.val heq) (by simp) (by simp)
    · exact sym2_mem_triple_of_eq (congrArg Subtype.val heq) (by simp) (by simp)
    · exact sym2_mem_triple_of_eq (congrArg Subtype.val heq) (by simp) (by simp)

private lemma triEdges_triple_card {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq V]
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    (triEdges G ({a, b, c} : Finset V) : Finset G.edgeSet).card = 3 := by
  classical
  rw [triEdges_triple hab hbc hca]
  have h₁₂ : (⟨s(a, b), hab⟩ : G.edgeSet) ≠ ⟨s(b, c), hbc⟩ := fun h ↦ by
    have ha' : a ∈ (⟨s(b, c), hbc⟩ : G.edgeSet).1 := by rw [← h]; exact Sym2.mem_mk_left a b
    simp only [Sym2.mem_iff] at ha'
    exact ha'.elim (fun h' ↦ hab.ne h') (fun h' ↦ hca.ne h'.symm)
  have h₂₃ : (⟨s(b, c), hbc⟩ : G.edgeSet) ≠ ⟨s(c, a), hca⟩ := fun h ↦ by
    have hb' : b ∈ (⟨s(c, a), hca⟩ : G.edgeSet).1 := by rw [← h]; exact Sym2.mem_mk_left b c
    simp only [Sym2.mem_iff] at hb'
    exact hb'.elim (fun h' ↦ hbc.ne h') (fun h' ↦ hab.ne h'.symm)
  have h₃₁ : (⟨s(c, a), hca⟩ : G.edgeSet) ≠ ⟨s(a, b), hab⟩ := fun h ↦ by
    have hc' : c ∈ (⟨s(a, b), hab⟩ : G.edgeSet).1 := by rw [← h]; exact Sym2.mem_mk_left c a
    simp only [Sym2.mem_iff] at hc'
    exact hc'.elim (fun h' ↦ hca.ne h') (fun h' ↦ hbc.ne h'.symm)
  rw [Finset.card_insert_of_notMem, Finset.card_pair h₂₃]
  simp [h₁₂, h₃₁.symm]

private lemma mapD_tri_injOn [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableEq G.edgeSet] (S : Finset (Finset V))
    (hS : ∀ t ∈ S, G.IsNClique 3 t) :
    Set.InjOn (fun t : Finset V ↦ (triEdges G t).image (Sum.inr : G.edgeSet → V ⊕ G.edgeSet))
      (S : Set (Finset V)) := by
  classical
  intro t₁ ht₁ t₂ ht₂ heq
  have ht₁' := hS t₁ (Finset.mem_coe.mp ht₁)
  have ht₂' := hS t₂ (Finset.mem_coe.mp ht₂)
  have heq' : triEdges G t₁ = triEdges G t₂ := Finset.image_injective Sum.inr_injective heq
  obtain ⟨a, b, c, hab, hbc, hca, rfl⟩ := triangle_edgeFinset_map ht₁'
  have he₁ : ⟨s(a, b), hab⟩ ∈ triEdges G ({a, b, c} : Finset V) := by simp [triEdges]
  have he₂ : ⟨s(b, c), hbc⟩ ∈ triEdges G ({a, b, c} : Finset V) := by simp [triEdges]
  rw [heq'] at he₁ he₂
  simp only [triEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
  have hsub : ({a, b, c} : Finset V) ⊆ t₂ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx | hx
    · rw [hx]; exact he₁ a (Sym2.mem_mk_left a b)
    · rw [hx]; exact he₁ b (Sym2.mem_mk_right a b)
    · rw [hx]; exact he₂ c (Sym2.mem_mk_right b c)
  have hcard_eq : ({a, b, c} : Finset V).card = t₂.card := by
    rw [ht₂'.card_eq, Finset.card_insert_of_notMem, Finset.card_pair hbc.ne]
    simp [hab.ne, hca.ne.symm]
  exact Finset.eq_of_subset_of_card_le hsub hcard_eq.ge

private lemma mapD_tri_isNClique_and_sign [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] [DecidableEq G.edgeSet] {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ)
    (τ : G.totalGraph.EdgeLabeling ℤˣ) (eps : ℤˣ)
    (h_inr : ∀ {e₁ e₂ : G.edgeSet} {v : V} (h : G.lineGraph.Adj e₁ e₂)
      (hv₁ : v ∈ (e₁ : Sym2 V)) (hv₂ : v ∈ (e₂ : Sym2 V)),
      τ.get (Sum.inr e₁) (Sum.inr e₂) ((totalGraph_adj_inr_inr_iff_lineGraph).mpr h) =
        eps * (η.incUnit hv₁ * η.incUnit hv₂))
    {t : Finset V} (ht : G.IsNClique 3 t) :
    ∃ hT : G.totalGraph.IsNClique 3
        ((triEdges G t).image (Sum.inr : G.edgeSet → V ⊕ G.edgeSet)),
      triangleSign τ hT = (-eps) * triangleSign σ ht := by
  classical
  obtain ⟨a, b, c, hab, hbc, hca, rfl⟩ := triangle_edgeFinset_map ht
  let e₁ : G.edgeSet := ⟨s(a, b), hab⟩
  let e₂ : G.edgeSet := ⟨s(b, c), hbc⟩
  let e₃ : G.edgeSet := ⟨s(c, a), hca⟩
  have hfilt := triEdges_triple hab hbc hca
  have h₁₂ : e₁ ≠ e₂ := fun h ↦ by
    have ha' : a ∈ (e₂ : Sym2 V) := by rw [← h]; exact Sym2.mem_mk_left a b
    simp only [e₂, Sym2.mem_iff] at ha'
    exact ha'.elim (fun h' ↦ hab.ne h') (fun h' ↦ hca.ne h'.symm)
  have h₂₃ : e₂ ≠ e₃ := fun h ↦ by
    have hb' : b ∈ (e₃ : Sym2 V) := by rw [← h]; exact Sym2.mem_mk_left b c
    simp only [e₃, Sym2.mem_iff] at hb'
    exact hb'.elim (fun h' ↦ hbc.ne h') (fun h' ↦ hab.ne h'.symm)
  have h₃₁ : e₃ ≠ e₁ := fun h ↦ by
    have hc' : c ∈ (e₁ : Sym2 V) := by rw [← h]; exact Sym2.mem_mk_left c a
    simp only [e₁, Sym2.mem_iff] at hc'
    exact hc'.elim (fun h' ↦ hca.ne h') (fun h' ↦ hbc.ne h'.symm)
  have hadj₁₂ : G.lineGraph.Adj e₁ e₂ :=
    SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨h₁₂, b, Sym2.mem_mk_right a b, Sym2.mem_mk_left b c⟩
  have hadj₂₃ : G.lineGraph.Adj e₂ e₃ :=
    SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨h₂₃, c, Sym2.mem_mk_right b c, Sym2.mem_mk_left c a⟩
  have hadj₁₃ : G.lineGraph.Adj e₁ e₃ :=
    SimpleGraph.lineGraph_adj_iff_exists.mpr
      ⟨h₃₁.symm, a, Sym2.mem_mk_left a b, Sym2.mem_mk_right c a⟩
  have ht_e : G.lineGraph.IsNClique 3 {e₁, e₂, e₃} :=
    (SimpleGraph.is3Clique_triple_iff).mpr ⟨hadj₁₂, hadj₁₃, hadj₂₃⟩
  have hT : G.totalGraph.IsNClique 3 ((triEdges G {a, b, c}).image Sum.inr) := by
    rw [hfilt, Finset.image_insert, Finset.image_insert, Finset.image_singleton,
      SimpleGraph.is3Clique_triple_iff, totalGraph_adj_inr_inr_iff_lineGraph,
      totalGraph_adj_inr_inr_iff_lineGraph, totalGraph_adj_inr_inr_iff_lineGraph]
    exact ⟨hadj₁₂, hadj₁₃, hadj₂₃⟩
  refine ⟨hT, ?_⟩
  have hsign := total_triangleSign_type_d η τ eps h_inr ht_e hT
    (fun x ↦ by simp [hfilt, e₁, e₂, e₃, eq_comm])
  rcases hsign with ⟨⟨v, hv⟩, _⟩ | ⟨t', ht', hsub, heq⟩
  · have hva := hv e₁ (by simp)
    have hvb := hv e₂ (by simp)
    have hvc := hv e₃ (by simp)
    simp only [e₁, e₂, e₃, Sym2.mem_iff] at hva hvb hvc
    rcases hva with rfl | rfl
    · rcases hvb with h | h <;> [exact absurd h hab.ne; exact absurd h hca.ne.symm]
    · rcases hvc with h | h <;> [exact absurd h hbc.ne; exact absurd h hab.ne.symm]
  · rw [heq]
    have hsame : t' = {a, b, c} := by
      have ha' : a ∈ t' := hsub e₁ (by simp) a (Sym2.mem_mk_left a b)
      have hb' : b ∈ t' := hsub e₁ (by simp) b (Sym2.mem_mk_right a b)
      have hc' : c ∈ t' := hsub e₂ (by simp) c (Sym2.mem_mk_right b c)
      refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [ht'.card_eq, Finset.card_insert_of_notMem, Finset.card_pair hbc.ne]
        simp [hab.ne, hca.ne.symm]
    subst hsame; rfl

private lemma combLineSign_inr_inr_formula {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) {e₁ e₂ : G.edgeSet} {v : V} (h : G.lineGraph.Adj e₁ e₂)
    (hv₁ : v ∈ (e₁ : Sym2 V)) (hv₂ : v ∈ (e₂ : Sym2 V)) :
    (combTotalSignOf η).get (Sum.inr e₁) (Sum.inr e₂)
        ((totalGraph_adj_inr_inr_iff_lineGraph).mpr h) =
      (-1 : ℤˣ) * (η.incUnit hv₁ * η.incUnit hv₂) := by
  rw [combTotalSignOf_get_inr_inr, combLineSignOf_get_of_mem η h hv₁ hv₂]
  apply Units.ext
  simp only [Units.val_neg, Units.val_mul, Units.val_one, Orientation.coe_incUnit]
  ring

private lemma specLineSign_inr_inr_formula {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) {e₁ e₂ : G.edgeSet} {v : V} (h : G.lineGraph.Adj e₁ e₂)
    (hv₁ : v ∈ (e₁ : Sym2 V)) (hv₂ : v ∈ (e₂ : Sym2 V)) :
    (specTotalSignOf η).get (Sum.inr e₁) (Sum.inr e₂)
        ((totalGraph_adj_inr_inr_iff_lineGraph).mpr h) =
      (1 : ℤˣ) * (η.incUnit hv₁ * η.incUnit hv₂) := by
  rw [specTotalSignOf_get_inr_inr, specLineSignOf_get_of_mem η h hv₁ hv₂, one_mul]

private lemma triEdges_eq_of_sub {G : SimpleGraph V}
    [Fintype G.edgeSet] {t : Finset V} (ht : G.IsNClique 3 t)
    {t_e : Finset G.edgeSet} (ht_e : G.lineGraph.IsNClique 3 t_e)
    (hsub : ∀ e ∈ t_e, ∀ u ∈ (e : Sym2 V), u ∈ t) :
    triEdges G t = t_e := by
  classical
  obtain ⟨a, b, c, hab, hbc, hca, rfl⟩ := triangle_edgeFinset_map ht
  have ht_e_sub : t_e ⊆ triEdges G {a, b, c} := fun e he ↦ by
    simp only [triEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hsub e he
  exact (Finset.eq_of_subset_of_card_le ht_e_sub
    (by rw [ht_e.card_eq, triEdges_triple_card hab hbc hca])).symm

/-- Signed triangles of $\mathcal{T}_C(\Sigma)$:
for every finite signed graph `(G, σ)` and orientation `η` of `σ`, the combinatorial total signed
graph `combTotalSignOf η` has exactly `2 * posTriangleCount σ` positive triangles:
every triangle of type (b), type (c), or star-type (d) is negative, while each positive triangle of
`G` produces two positive triangles (one in `V` and one in `E(G)`), and each negative triangle of
`G` produces two negative triangles. -/
theorem posTriangleCount_combTotalSignOf [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [DecidableRel G.totalGraph.Adj] {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) :
    posTriangleCount (combTotalSignOf η) = 2 * posTriangleCount σ := by
  classical
  let mapA (t : Finset V) : Finset (V ⊕ G.edgeSet) := t.image Sum.inl
  let mapD_tri (t : Finset V) : Finset (V ⊕ G.edgeSet) := (triEdges G t).image Sum.inr
  let P_pos : Finset (Finset V) := (G.cliqueFinset 3).filter fun t ↦
    if ht : G.IsNClique 3 t then triangleSign σ ht = 1 else False
  let FA_pos := P_pos.image mapA
  let FD_pos := P_pos.image mapD_tri
  have hFA_inj : Set.InjOn mapA (P_pos : Set (Finset V)) := fun t₁ _ t₂ _ heq ↦
    Finset.image_injective Sum.inl_injective heq
  have hFD_inj : Set.InjOn mapD_tri (P_pos : Set (Finset V)) :=
    mapD_tri_injOn G P_pos fun t ht ↦
      (SimpleGraph.mem_cliqueFinset_iff).mp (Finset.mem_filter.mp ht).1
  have hdisj : Disjoint FA_pos FD_pos := by
    rw [Finset.disjoint_left]
    intro T hA hD
    rw [Finset.mem_image] at hA hD
    obtain ⟨t₁, ht₁, rfl⟩ := hA
    obtain ⟨t₂, -, heq⟩ := hD
    rw [Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff] at ht₁
    obtain ⟨a, b, c, -, -, -, rfl⟩ := triangle_edgeFinset_map ht₁.1
    have ha : Sum.inl a ∈ mapA {a, b, c} := by simp [mapA]
    rw [← heq] at ha; simp [mapD_tri] at ha
  have hunion : ((G.totalGraph.cliqueFinset 3).filter fun T ↦
      if hT : G.totalGraph.IsNClique 3 T then triangleSign (combTotalSignOf η) hT = 1 else False) =
      FA_pos ∪ FD_pos := by
    ext T
    simp only [Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff, Finset.mem_union]
    constructor
    · rintro ⟨hT, hpos⟩
      have hpos' : triangleSign (combTotalSignOf η) hT = 1 := by simpa [hT] using hpos
      rcases totalGraph_triangle_dichotomy hT with
        ⟨t, ht, rfl⟩ | ⟨e, u, v, hne, he_eq, rfl⟩ | ⟨v, e₁, e₂, hne, hv₁, hv₂, rfl⟩ |
          ⟨t_e, ht_e, rfl⟩
      · left
        rw [total_triangleSign_type_a (combTotalSignOf η) (fun h ↦ combTotalSignOf_get_inl_inl η h)
          ht hT rfl] at hpos'
        refine Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr
          ⟨(SimpleGraph.mem_cliqueFinset_iff).mpr ht, by simp [ht, hpos']⟩, ?_⟩
        ext x; simp [mapA]
      · rw [total_triangleSign_type_b η (combTotalSignOf η)
          (fun h ↦ combTotalSignOf_get_inl_inl η h) (fun h ↦ combTotalSignOf_get_inl_inr η h)
          he_eq hT rfl] at hpos'
        exact absurd hpos' (by decide)
      · rw [total_triangleSign_type_c η (combTotalSignOf η) (-1)
          (fun h ↦ combTotalSignOf_get_inl_inr η h) (combLineSign_inr_inr_formula η)
          hne hv₁ hv₂ hT rfl] at hpos'
        exact absurd hpos' (by decide)
      · right
        rcases total_triangleSign_type_d η (combTotalSignOf η) (-1)
            (combLineSign_inr_inr_formula η) ht_e hT (fun x ↦ by simp) with
          ⟨-, hneg⟩ | ⟨t, ht, hsub, hsign⟩
        · rw [hneg] at hpos'; exact absurd hpos' (by decide)
        · simp only [neg_neg, one_mul] at hsign
          rw [hsign] at hpos'
          refine Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr
            ⟨(SimpleGraph.mem_cliqueFinset_iff).mpr ht, by simp [ht, hpos']⟩, ?_⟩
          ext x; simp only [mapD_tri, triEdges_eq_of_sub ht ht_e hsub, Finset.mem_image]
    · rintro (hA | hD)
      · rw [Finset.mem_image] at hA
        obtain ⟨t, ht_mem, rfl⟩ := hA
        rw [Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff] at ht_mem
        obtain ⟨ht, hpos⟩ := ht_mem
        have hpos' : triangleSign σ ht = 1 := by simpa [ht] using hpos
        obtain ⟨a, b, c, hab, hbc, hca, rfl⟩ := triangle_edgeFinset_map ht
        have hT : G.totalGraph.IsNClique 3 (mapA {a, b, c}) := by
          simp only [mapA, Finset.image_insert, Finset.image_singleton,
            SimpleGraph.is3Clique_triple_iff, totalGraph_adj_inl_inl]
          exact ⟨hab, hca.symm, hbc⟩
        refine ⟨hT, ?_⟩
        rw [dite_eq_left_of_eq_true (eq_true hT),
          total_triangleSign_type_a (combTotalSignOf η) (fun h ↦ combTotalSignOf_get_inl_inl η h)
            ht hT rfl,
          hpos']
      · rw [Finset.mem_image] at hD
        obtain ⟨t, ht_mem, rfl⟩ := hD
        rw [Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff] at ht_mem
        obtain ⟨ht, hpos⟩ := ht_mem
        have hpos' : triangleSign σ ht = 1 := by simpa [ht] using hpos
        obtain ⟨hT, hsign⟩ := mapD_tri_isNClique_and_sign η (combTotalSignOf η) (-1)
          (combLineSign_inr_inr_formula η) ht
        refine ⟨hT, ?_⟩
        rw [dite_eq_left_of_eq_true (eq_true hT), hsign, neg_neg, one_mul, hpos']
  change (Finset.filter _ (G.totalGraph.cliqueFinset 3)).card = 2 * P_pos.card
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injOn hFA_inj, Finset.card_image_of_injOn hFD_inj]
  omega

/-- Signed triangles of the default combinatorial total signed graph $\mathcal{T}_C(\Sigma)$:
`posTriangleCount (combTotalSign σ) = 2 * posTriangleCount σ`. -/
theorem posTriangleCount_combTotalSign [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [DecidableRel G.totalGraph.Adj] (σ : G.EdgeLabeling ℤˣ) :
    posTriangleCount (combTotalSign σ) = 2 * posTriangleCount σ :=
  posTriangleCount_combTotalSignOf (defaultOrientation σ)

/-- Negative triangle count of $\mathcal{T}_C(\Sigma)$:
$\mathrm{negTriangleCount}(\mathcal{T}_C(\Sigma)) =
2 t^- + m + \sum_{v \in V(G)} \binom{d(v) + 1}{3}$. -/
theorem negTriangleCount_combTotalSign [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [DecidableRel G.totalGraph.Adj] (σ : G.EdgeLabeling ℤˣ) :
    negTriangleCount (combTotalSign σ) =
      2 * negTriangleCount σ + G.edgeFinset.card + ∑ v : V, (G.degree v + 1).choose 3 := by
  have h1 := posTriangleCount_add_negTriangleCount (combTotalSign σ)
  have h2 := posTriangleCount_add_negTriangleCount σ
  rw [posTriangleCount_combTotalSign σ, triangleCount_totalGraph G] at h1
  omega

/-- Signed triangles of $\mathcal{T}_S(\Sigma)$:
for every finite signed graph `(G, σ)` and orientation `η` of `σ`, the spectral total signed graph
`specTotalSignOf η` has exactly `triangleCount G + G.edgeFinset.card` ($t + m$) negative
triangles: type (a) gives $t^-$ negative triangles, type (b) gives $m$ negative triangles,
type (c) and star-type (d) triangles are all positive, and triangle-type (d) gives $t^+$ negative
triangles. -/
theorem negTriangleCount_specTotalSignOf [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [DecidableRel G.totalGraph.Adj] {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) :
    negTriangleCount (specTotalSignOf η) = triangleCount G + G.edgeFinset.card := by
  classical
  let mapA (t : Finset V) : Finset (V ⊕ G.edgeSet) := t.image Sum.inl
  let mapB (e : G.edgeSet) : Finset (V ⊕ G.edgeSet) :=
    {Sum.inl e.1.out.1, Sum.inl e.1.out.2, Sum.inr e}
  let mapD_tri (t : Finset V) : Finset (V ⊕ G.edgeSet) := (triEdges G t).image Sum.inr
  let P_neg : Finset (Finset V) := (G.cliqueFinset 3).filter fun t ↦
    if ht : G.IsNClique 3 t then triangleSign σ ht = -1 else False
  let P_pos : Finset (Finset V) := (G.cliqueFinset 3).filter fun t ↦
    if ht : G.IsNClique 3 t then triangleSign σ ht = 1 else False
  let FA_neg := P_neg.image mapA
  let FB_all := (Finset.univ : Finset G.edgeSet).image mapB
  let FD_neg := P_pos.image mapD_tri
  have hFA_inj : Set.InjOn mapA (P_neg : Set (Finset V)) := fun t₁ _ t₂ _ heq ↦
    Finset.image_injective Sum.inl_injective heq
  have hFB_inj : Function.Injective mapB := fun e₁ e₂ heq ↦ by
    have hmem : Sum.inr e₁ ∈ mapB e₂ := by rw [← heq]; simp [mapB]
    simp only [mapB, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Sum.inr.injEq,
      false_or] at hmem
    exact hmem
  have hFD_inj : Set.InjOn mapD_tri (P_pos : Set (Finset V)) :=
    mapD_tri_injOn G P_pos fun t ht ↦
      (SimpleGraph.mem_cliqueFinset_iff).mp (Finset.mem_filter.mp ht).1
  have hdisj1 : Disjoint FA_neg FB_all := by
    rw [Finset.disjoint_left]
    intro T hA hB
    rw [Finset.mem_image] at hA hB
    obtain ⟨t, -, rfl⟩ := hA; obtain ⟨e, -, heq⟩ := hB
    have he : Sum.inr e ∈ mapA t := by rw [← heq]; simp [mapB]
    simp [mapA] at he
  have hdisj2 : Disjoint (FA_neg ∪ FB_all) FD_neg := by
    rw [Finset.disjoint_left]
    intro T hAB hD
    rw [Finset.mem_image] at hD; obtain ⟨t₂, ht₂, rfl⟩ := hD
    have hno_left : ∀ x ∈ mapD_tri t₂, x.isLeft = false := fun x hx ↦ by
      simp only [mapD_tri, Finset.mem_image] at hx; rcases hx with ⟨e, _, rfl⟩; rfl
    rcases Finset.mem_union.mp hAB with hA | hB
    · rw [Finset.mem_image] at hA; obtain ⟨t₁, ht₁, heq⟩ := hA
      rw [Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff] at ht₁
      obtain ⟨a, b, c, -, -, -, rfl⟩ := triangle_edgeFinset_map ht₁.1
      have ha : Sum.inl a ∈ mapD_tri t₂ := by rw [← heq]; simp [mapA]
      have hfalse := hno_left _ ha; simp at hfalse
    · rw [Finset.mem_image] at hB; obtain ⟨e, -, heq⟩ := hB
      have h1 : Sum.inl e.1.out.1 ∈ mapD_tri t₂ := by rw [← heq]; simp [mapB]
      have hfalse := hno_left _ h1; simp at hfalse
  have hunion : ((G.totalGraph.cliqueFinset 3).filter fun T ↦
      if hT : G.totalGraph.IsNClique 3 T then triangleSign (specTotalSignOf η) hT = -1 else False) =
      FA_neg ∪ FB_all ∪ FD_neg := by
    ext T
    simp only [Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff, Finset.mem_union]
    constructor
    · rintro ⟨hT, hneg⟩
      have hneg' : triangleSign (specTotalSignOf η) hT = -1 := by simpa [hT] using hneg
      rcases totalGraph_triangle_dichotomy hT with
        ⟨t, ht, rfl⟩ | ⟨e, u, v, hne, he_eq, rfl⟩ | ⟨v, e₁, e₂, hne, hv₁, hv₂, rfl⟩ |
          ⟨t_e, ht_e, rfl⟩
      · left; left
        rw [total_triangleSign_type_a (specTotalSignOf η) (fun h ↦ specTotalSignOf_get_inl_inl η h)
          ht hT rfl] at hneg'
        refine Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr
          ⟨(SimpleGraph.mem_cliqueFinset_iff).mpr ht, by simp [ht, hneg']⟩, ?_⟩
        ext x; simp [mapA]
      · left; right
        refine Finset.mem_image.mpr ⟨e, Finset.mem_univ e, ?_⟩
        have hout : s(e.1.out.1, e.1.out.2) = s(u, v) :=
          (Sym2.mk_fst_out_snd_out e.1).trans he_eq
        rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · ext x; simp [mapB, h1, h2]
        · ext x; simp only [mapB, h1, h2, Finset.mem_insert, Finset.mem_singleton]; tauto
      · rw [total_triangleSign_type_c η (specTotalSignOf η) 1
          (fun h ↦ specTotalSignOf_get_inl_inr η h) (specLineSign_inr_inr_formula η)
          hne hv₁ hv₂ hT rfl] at hneg'
        exact absurd hneg' (by decide)
      · right
        rcases total_triangleSign_type_d η (specTotalSignOf η) 1
            (specLineSign_inr_inr_formula η) ht_e hT (fun x ↦ by simp) with
          ⟨-, hpos⟩ | ⟨t, ht, hsub, hsign⟩
        · rw [hpos] at hneg'; exact absurd hneg' (by decide)
        · rw [hsign] at hneg'
          have hpos' : triangleSign σ ht = 1 := by
            rcases Int.units_eq_one_or (triangleSign σ ht) with h | h
            · exact h
            · rw [h] at hneg'; exact absurd hneg' (by decide)
          refine Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr
            ⟨(SimpleGraph.mem_cliqueFinset_iff).mpr ht, by simp [ht, hpos']⟩, ?_⟩
          ext x; simp only [mapD_tri, triEdges_eq_of_sub ht ht_e hsub, Finset.mem_image]
    · rintro ((hA | hB) | hD)
      · rw [Finset.mem_image] at hA
        obtain ⟨t, ht_mem, rfl⟩ := hA
        rw [Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff] at ht_mem
        obtain ⟨ht, hneg⟩ := ht_mem
        have hneg' : triangleSign σ ht = -1 := by simpa [ht] using hneg
        obtain ⟨a, b, c, hab, hbc, hca, rfl⟩ := triangle_edgeFinset_map ht
        have hT : G.totalGraph.IsNClique 3 (mapA {a, b, c}) := by
          simp only [mapA, Finset.image_insert, Finset.image_singleton,
            SimpleGraph.is3Clique_triple_iff, totalGraph_adj_inl_inl]
          exact ⟨hab, hca.symm, hbc⟩
        refine ⟨hT, ?_⟩
        rw [dite_eq_left_of_eq_true (eq_true hT),
          total_triangleSign_type_a (specTotalSignOf η) (fun h ↦ specTotalSignOf_get_inl_inl η h)
            ht hT rfl,
          hneg']
      · rw [Finset.mem_image] at hB
        obtain ⟨e, -, rfl⟩ := hB
        have hout : s(e.1.out.1, e.1.out.2) = e.1 := Sym2.mk_fst_out_snd_out e.1
        have hadj : G.Adj e.1.out.1 e.1.out.2 := by
          have hm := e.2; rwa [← hout] at hm
        have hT : G.totalGraph.IsNClique 3 (mapB e) := by
          dsimp only [mapB]
          rw [SimpleGraph.is3Clique_triple_iff]
          exact ⟨hadj, Sym2.out_fst_mem e.1, Sym2.out_snd_mem e.1⟩
        refine ⟨hT, ?_⟩
        rw [dite_eq_left_of_eq_true (eq_true hT)]
        exact total_triangleSign_type_b η (specTotalSignOf η)
          (fun h ↦ specTotalSignOf_get_inl_inl η h) (fun h ↦ specTotalSignOf_get_inl_inr η h)
          hout.symm hT rfl
      · rw [Finset.mem_image] at hD
        obtain ⟨t, ht_mem, rfl⟩ := hD
        rw [Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff] at ht_mem
        obtain ⟨ht, hpos⟩ := ht_mem
        have hpos' : triangleSign σ ht = 1 := by simpa [ht] using hpos
        obtain ⟨hT, hsign⟩ := mapD_tri_isNClique_and_sign η (specTotalSignOf η) 1
          (specLineSign_inr_inr_formula η) ht
        refine ⟨hT, ?_⟩
        rw [dite_eq_left_of_eq_true (eq_true hT), hsign, hpos']; decide
  change (Finset.filter _ (G.totalGraph.cliqueFinset 3)).card =
    triangleCount G + G.edgeFinset.card
  rw [hunion, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
    Finset.card_image_of_injOn hFA_inj, Finset.card_image_of_injective _ hFB_inj,
    Finset.card_image_of_injOn hFD_inj, Finset.card_univ, ← SimpleGraph.edgeFinset_card]
  have hsum := posTriangleCount_add_negTriangleCount σ
  have hpos_eq : P_pos.card = posTriangleCount σ := rfl
  have hneg_eq : P_neg.card = negTriangleCount σ := rfl
  omega

/-- Negative triangle count of the default spectral total signed graph $\mathcal{T}_S(\Sigma)$:
`negTriangleCount (specTotalSign σ) = triangleCount G + G.edgeFinset.card`. -/
theorem negTriangleCount_specTotalSign [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [DecidableRel G.totalGraph.Adj] (σ : G.EdgeLabeling ℤˣ) :
    negTriangleCount (specTotalSign σ) = triangleCount G + G.edgeFinset.card :=
  negTriangleCount_specTotalSignOf (defaultOrientation σ)

/-- Positive triangle count of $\mathcal{T}_S(\Sigma)$:
$\mathrm{posTriangleCount}(\mathcal{T}_S(\Sigma)) =
t + \sum_{v \in V(G)} \binom{d(v) + 1}{3}$. -/
theorem posTriangleCount_specTotalSign [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [DecidableRel G.totalGraph.Adj] (σ : G.EdgeLabeling ℤˣ) :
    posTriangleCount (specTotalSign σ) = triangleCount G + ∑ v : V, (G.degree v + 1).choose 3 := by
  have h1 := posTriangleCount_add_negTriangleCount (specTotalSign σ)
  rw [negTriangleCount_specTotalSign σ, triangleCount_totalGraph G] at h1
  omega

end TotalTriangles

end Papers.arxiv_1908_02001
