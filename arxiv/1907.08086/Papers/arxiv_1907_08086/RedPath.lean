module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Han, Yoshiharu Kohayakawa, Shoham
   Letzter, Guilherme Oliveira Mota, Olaf Parczyk, "The size-Ramsey number of 3-uniform tight
   paths", arXiv:1907.08086v3 (submitted 2019; published in Advances in Combinatorics, 2021:5),
   https://arxiv.org/abs/1907.08086, DOI: https://doi.org/10.19086/aic.24581. Original paper
   copyright (c) 2019–2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1907_08086.Defs

import Mathlib.Tactic.FinCases

/-!
# Red Tight Paths, End-Tuples, and Inductive Cluster Extension

This module formalizes the red tight-path construction along a connector-free cluster sequence for
*The size-Ramsey number of 3-uniform tight paths* by Han, Kohayakawa, Letzter, Mota, and Parczyk
(`arXiv:1907.08086v3`, *Advances in Combinatorics* 2021:5) under standard Lean axioms:

1. **$3$-uniform tight-path sequences and end-tuples**: `IsTightPathSeq`,
   `isTightPathSeq_iff_isEmbed`, `tightPathVertexSet`, `tightPathHypergraph`, `IsEndTuple`,
   `isEndTuple_rev_or_self`, and `IsEndTuple.append`.
2. **Connector-free cluster blocks, $Q_i$, and $Q'_i$**: `HasRedClusterHypotheses`, `blockUnion`,
   `PropertyQ`, `PropertyQStrong`, and `not_propertyQ_disjoint_from_other_end`.
3. **Base step, inductive step, and red tight path**: `exists_propertyQStrong_one`,
   `exists_propertyQStrong_succ`, `exists_propertyQStrong_all`, `fact_inductionStep`, and
   `exists_red_tightPath_of_clusterSequence`.

## Main declarations

- `Papers.arxiv_1907_08086.IsTightPathSeq`, `isTightPathSeq_iff_isEmbed`, `tightPathVertexSet`,
  `tightPathHypergraph`, `IsEndTuple`, `isEndTuple_last_two`, `isEndTuple_rev_or_self`,
  `IsEndTuple.append`, `HasRedClusterHypotheses`, `blockUnion`, `PropertyQ`, `PropertyQStrong`
- `Papers.arxiv_1907_08086.not_propertyQ_disjoint_from_other_end`, `exists_propertyQStrong_one`,
  `exists_propertyQ_one`, `exists_propertyQStrong_succ`, `exists_propertyQStrong_all`,
  `exists_propertyQ_all`, `fact_inductionStep`, `exists_red_tightPath_of_clusterSequence`

## Source correspondence

- `tight.tex` (`arXiv:1907.08086v3`):
  - Section 4 (lines 706–720): cleaned clusters $H^*(v_i)$ of size $\ge 5$ ($\ell = 17$, $k = 34$)
    and end-tuples of $3$-uniform tight paths (`HasRedClusterHypotheses`, `blockUnion`,
    `IsTightPathSeq`, `tightPathVertexSet`, `tightPathHypergraph`, `IsEndTuple`,
    `isEndTuple_rev_or_self`, `IsEndTuple.append`).
  - Section 4, Definition 8 (lines 722–746): property $Q_i$ (`PropertyQ`), strengthened $Q'_i$
    (`PropertyQStrong`), and Equation (4.1) (`exists_propertyQStrong_one`,
    `exists_propertyQ_one`).
  - Section 4, Fact 9 (lines 761–834) and Claim 7 (lines 678–682, 836–838):
    `exists_propertyQStrong_succ`, `exists_propertyQStrong_all`, `fact_inductionStep`,
    `exists_red_tightPath_of_clusterSequence`.

## Formalization notes

- In `arXiv:1907.08086v3` (`tight.tex`, Section 4, Definition 8, lines 722–734, and Fact 9,
  lines 774–776), literal $Q_{i-1}$ does not require the red tight path $P_1$ ending in
  $(u_1, u_2)$ to avoid $\{w_1, w_2\}$ (or $P_2$ ending in $(w_1, w_2)$ to avoid $\{u_1, u_2\}$).
  In Fact 9 (lines 774–776), appending $w_2$ to $P_1$ when $u_1 u_2 w_2$ is red repeats a vertex
  if $w_2 \in V(P_1)$. Theorem `not_propertyQ_disjoint_from_other_end` exhibits a $2$-colored
  complete $3$-graph on $4 \cdot 17$ clusters of size $5$ satisfying all standing cluster and
  monochromatic intra-cluster clique conditions and $(u_1, u_2, w_1, w_2)$ satisfying literal
  $Q_2$ with $u_1 u_2 w_2$ red where every red tight path of length $\ge 3$ ending in $(u_1, u_2)$
  contains $w_2$. Strengthening $Q_i$ to `PropertyQStrong` holds at $i = 1$ and is preserved
  inductively, establishing Fact 9 and Claim 7.
-/

public section

open Finset

namespace Papers.arxiv_1907_08086

private lemma triple_swap₁₂ {W : Type*} [DecidableEq W] (a b c : W) :
    ({a, b, c} : Finset W) = {b, a, c} := by ext x; simp only [mem_insert, mem_singleton]; tauto

private lemma triple_swap₂₃ {W : Type*} [DecidableEq W] (a b c : W) :
    ({a, b, c} : Finset W) = {a, c, b} := by ext x; simp only [mem_insert, mem_singleton]; tauto

private lemma triple_rot {W : Type*} [DecidableEq W] (a b c : W) :
    ({a, b, c} : Finset W) = {b, c, a} := by ext x; simp only [mem_insert, mem_singleton]; tauto

private lemma triple_rev {W : Type*} [DecidableEq W] (a b c : W) :
    ({a, b, c} : Finset W) = {c, b, a} := by ext x; simp only [mem_insert, mem_singleton]; tauto

/-! ### 1. Red Tight Paths and End-Tuples -/

section TightPathAndEndTuple

variable {W : Type*} [DecidableEq W]

/-- A vertex sequence `p : Fin m → W` is a **`3`-uniform tight-path sequence** in `G` if `p` is
injective and every consecutive triple `{p i, p (i + 1), p (i + 2)}` (`i + 2 < m`) is in `G`. -/
def IsTightPathSeq (G : TauCeti.UniformHypergraph 3 W) {m : ℕ} (p : Fin m → W) : Prop :=
  Function.Injective p ∧ ∀ i : Fin (m - 2),
    ({p ⟨i.1, by omega⟩, p ⟨i.1 + 1, by omega⟩, p ⟨i.1 + 2, by omega⟩} : Finset W) ∈ G.edges

/-- Definitional unfolding of `IsTightPathSeq`. -/
lemma isTightPathSeq_def (G : TauCeti.UniformHypergraph 3 W) {m : ℕ} (p : Fin m → W) :
    IsTightPathSeq G p = (Function.Injective p ∧ ∀ i : Fin (m - 2),
      ({p ⟨i.1, by omega⟩, p ⟨i.1 + 1, by omega⟩, p ⟨i.1 + 2, by omega⟩} : Finset W) ∈ G.edges) :=
  by rfl

/-- Characterization of `IsTightPathSeq G p`. -/
@[simp, grind =] lemma isTightPathSeq_iff {G : TauCeti.UniformHypergraph 3 W} {m : ℕ}
    {p : Fin m → W} :
    IsTightPathSeq G p ↔ Function.Injective p ∧ ∀ i : Fin (m - 2),
      ({p ⟨i.1, by omega⟩, p ⟨i.1 + 1, by omega⟩, p ⟨i.1 + 2, by omega⟩} : Finset W) ∈ G.edges :=
  by rfl

/-- Every tight-path sequence is injective. -/
lemma IsTightPathSeq.injective {G : TauCeti.UniformHypergraph 3 W} {m : ℕ} {p : Fin m → W}
    (hp : IsTightPathSeq G p) : Function.Injective p := hp.1

private lemma image_tightPathEdge_three {m i : ℕ} (hi : i + 3 ≤ m) (p : Fin m → W) :
    (tightPathEdge 3 m i).image p =
      {p ⟨i, by omega⟩, p ⟨i + 1, by omega⟩, p ⟨i + 2, by omega⟩} := by
  have hedge : tightPathEdge 3 m i =
      {⟨i, by omega⟩, ⟨i + 1, by omega⟩, ⟨i + 2, by omega⟩} := by
    ext j
    simp only [mem_tightPathEdge_iff, mem_insert, mem_singleton, Fin.ext_iff]
    omega
  rw [hedge, image_insert, image_insert, image_singleton]

/-- Equivalence between `IsTightPathSeq G p` and `IsEmbed (tightPath 3 m) G p`. -/
theorem isTightPathSeq_iff_isEmbed {G : TauCeti.UniformHypergraph 3 W} {m : ℕ} {p : Fin m → W} :
    IsTightPathSeq G p ↔ IsEmbed (tightPath 3 m) G p := by
  rw [isTightPathSeq_iff, isEmbed_iff, TauCeti.UniformHypergraph.isHom_iff]
  refine and_congr_right fun _ ↦ ⟨fun h e he ↦ ?_, fun h i ↦ ?_⟩
  · rcases mem_tightPath_edges_iff.mp he with ⟨i, hi, rfl⟩
    rw [image_tightPathEdge_three hi p]; exact h ⟨i, by omega⟩
  · have hi : i.1 + 3 ≤ m := by omega
    rw [← image_tightPathEdge_three hi p]
    exact h _ (mem_tightPath_edges_iff.mpr ⟨i.1, hi, rfl⟩)

/-- The finite set of vertices `{p j | j : Fin m}` visited by a sequence `p : Fin m → W`. -/
def tightPathVertexSet {m : ℕ} (p : Fin m → W) : Finset W := univ.image p

/-- Definitional unfolding of `tightPathVertexSet`. -/
lemma tightPathVertexSet_def {m : ℕ} (p : Fin m → W) :
    tightPathVertexSet p = univ.image p := by rfl

/-- Membership characterization of `tightPathVertexSet p`. -/
@[simp, grind =] lemma mem_tightPathVertexSet_iff {m : ℕ} {p : Fin m → W} {x : W} :
    x ∈ tightPathVertexSet p ↔ ∃ j : Fin m, p j = x := by
  rw [tightPathVertexSet_def, mem_image]; simp

/-- Every entry `p j` belongs to `tightPathVertexSet p`. -/
lemma apply_mem_tightPathVertexSet {m : ℕ} (p : Fin m → W) (j : Fin m) :
    p j ∈ tightPathVertexSet p := mem_tightPathVertexSet_iff.mpr ⟨j, rfl⟩

/-- The `3`-uniform hypergraph on `W` formed by pushing forward the edges of `tightPath 3 m` along
`p : Fin m → W` when `p` is injective (and empty otherwise). -/
def tightPathHypergraph {m : ℕ} (p : Fin m → W) : TauCeti.UniformHypergraph 3 W where
  edges := if Function.Injective p then
    (tightPath 3 m).edges.image (Finset.image p) else ∅
  edge_card e he := by
    split_ifs at he with hinj
    · rcases mem_image.mp he with ⟨e₀, he₀, rfl⟩
      rw [card_image_of_injective e₀ hinj]
      exact (tightPath 3 m).edge_card e₀ he₀
    · exact absurd he (notMem_empty e)

/-- Definitional unfolding of `(tightPathHypergraph p).edges`. -/
lemma edges_tightPathHypergraph {m : ℕ} (p : Fin m → W) :
    (tightPathHypergraph p).edges = if Function.Injective p then
      (tightPath 3 m).edges.image (Finset.image p) else ∅ := by rfl

/-- Edge membership characterization of `tightPathHypergraph p`. -/
@[simp, grind =] lemma mem_tightPathHypergraph_edges_iff {m : ℕ} {p : Fin m → W} {e : Finset W} :
    e ∈ (tightPathHypergraph p).edges ↔ Function.Injective p ∧
      ∃ e₀ ∈ (tightPath 3 m).edges, e₀.image p = e := by
  rw [edges_tightPathHypergraph]; split_ifs with hinj <;> simp [hinj]

/-- An ordered pair `(u, v)` is an **end-tuple** of a `3`-uniform tight path `p : Fin m → W` in `G`
if `2 ≤ m`, `p` is a tight-path sequence in `G`, `u` and `v` are distinct vertices of `p`, and:
for `m = 2` no further condition holds; for `m = 3`, `(u, v)` is `(p 0, p 1)` or `(p 1, p 2)`;
for `4 ≤ m`, `{u, v}` is consecutive along `p` with degrees `2, 1` in `tightPathHypergraph p`. -/
def IsEndTuple (G : TauCeti.UniformHypergraph 3 W) {m : ℕ} (p : Fin m → W) (u v : W) : Prop :=
  2 ≤ m ∧ IsTightPathSeq G p ∧ u ∈ tightPathVertexSet p ∧ v ∈ tightPathVertexSet p ∧ u ≠ v ∧
    if m = 2 then True
    else if hm3 : m = 3 then
      (u = p ⟨0, by omega⟩ ∧ v = p ⟨1, by omega⟩) ∨ (u = p ⟨1, by omega⟩ ∧ v = p ⟨2, by omega⟩)
    else
      (∃ j : Fin (m - 1), ({p ⟨j.1, by omega⟩, p ⟨j.1 + 1, by omega⟩} : Finset W) = {u, v}) ∧
        hypergraphDegree (tightPathHypergraph p) u = 2 ∧
        hypergraphDegree (tightPathHypergraph p) v = 1

/-- Definitional unfolding of `IsEndTuple`. -/
lemma isEndTuple_def (G : TauCeti.UniformHypergraph 3 W) {m : ℕ} (p : Fin m → W) (u v : W) :
    IsEndTuple G p u v = (2 ≤ m ∧ IsTightPathSeq G p ∧ u ∈ tightPathVertexSet p ∧
      v ∈ tightPathVertexSet p ∧ u ≠ v ∧ if m = 2 then True else if hm3 : m = 3 then
        (u = p ⟨0, by omega⟩ ∧ v = p ⟨1, by omega⟩) ∨ (u = p ⟨1, by omega⟩ ∧ v = p ⟨2, by omega⟩)
      else (∃ j : Fin (m - 1), ({p ⟨j.1, by omega⟩, p ⟨j.1 + 1, by omega⟩} : Finset W) = {u, v}) ∧
        hypergraphDegree (tightPathHypergraph p) u = 2 ∧
        hypergraphDegree (tightPathHypergraph p) v = 1) := by rfl

/-- Characterization of `IsEndTuple G p u v`. -/
@[simp, grind =] lemma isEndTuple_iff {G : TauCeti.UniformHypergraph 3 W} {m : ℕ}
    {p : Fin m → W} {u v : W} :
    IsEndTuple G p u v ↔ 2 ≤ m ∧ IsTightPathSeq G p ∧ u ∈ tightPathVertexSet p ∧
      v ∈ tightPathVertexSet p ∧ u ≠ v ∧ if m = 2 then True else if hm3 : m = 3 then
        (u = p ⟨0, by omega⟩ ∧ v = p ⟨1, by omega⟩) ∨ (u = p ⟨1, by omega⟩ ∧ v = p ⟨2, by omega⟩)
      else (∃ j : Fin (m - 1), ({p ⟨j.1, by omega⟩, p ⟨j.1 + 1, by omega⟩} : Finset W) = {u, v}) ∧
        hypergraphDegree (tightPathHypergraph p) u = 2 ∧
        hypergraphDegree (tightPathHypergraph p) v = 1 := by rfl

private lemma degree_tightPathHypergraph_apply {m : ℕ} {p : Fin m → W}
    (hinj : Function.Injective p) (k : Fin m) :
    hypergraphDegree (tightPathHypergraph p) (p k) =
      hypergraphDegree (tightPath 3 m) k := by
  rw [hypergraphDegree_def, hypergraphDegree_def]
  have hinc : incEdges (tightPathHypergraph p) (p k) =
      (incEdges (tightPath 3 m) k).image (Finset.image p) := by
    ext e
    simp only [mem_incEdges_iff, mem_tightPathHypergraph_edges_iff, hinj, true_and, mem_image]
    constructor
    · rintro ⟨⟨e₀, he₀, rfl⟩, hmem⟩
      rcases mem_image.mp hmem with ⟨k', hk', hk'eq⟩
      exact ⟨e₀, ⟨he₀, hinj hk'eq ▸ hk'⟩, rfl⟩
    · rintro ⟨e₀, ⟨he₀, hk⟩, rfl⟩; exact ⟨⟨e₀, he₀, rfl⟩, mem_image_of_mem p hk⟩
  rw [hinc, card_image_of_injective _ (Finset.image_injective hinj)]

private lemma degree_tightPath_three_eq_card_filter {m : ℕ} (hm : 3 ≤ m) (k : Fin m) :
    hypergraphDegree (tightPath 3 m) k =
      #((range (m - 2)).filter (fun i ↦ i ≤ k.1 ∧ k.1 < i + 3)) := by
  rw [hypergraphDegree_def]
  have hinc : incEdges (tightPath 3 m) k =
      ((range (m - 2)).filter (fun i ↦ i ≤ k.1 ∧ k.1 < i + 3)).image (tightPathEdge 3 m) := by
    ext e; simp only [mem_incEdges_iff, mem_tightPath_edges_iff, mem_image, mem_filter, mem_range]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hk⟩
      exact ⟨i, ⟨by omega, mem_tightPathEdge_iff.mp hk⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hk⟩, rfl⟩
      exact ⟨⟨i, by omega, rfl⟩, mem_tightPathEdge_iff.mpr hk⟩
  rw [hinc, card_image_of_injOn]; intro i₁ hi₁ i₂ hi₂ hEq
  rw [mem_coe, mem_filter, mem_range] at hi₁ hi₂
  exact tightPathEdge_injective (by decide) (by omega) (by omega) hEq

private lemma degree_tightPath_three_penultimate {m : ℕ} (hm : 4 ≤ m) :
    hypergraphDegree (tightPath 3 m) ⟨m - 2, by omega⟩ = 2 := by
  rw [degree_tightPath_three_eq_card_filter (by omega)]
  have hset : (range (m - 2)).filter (fun i ↦ i ≤ m - 2 ∧ m - 2 < i + 3) = {m - 4, m - 3} := by
    ext i; simp only [mem_filter, mem_range, mem_insert, mem_singleton]; omega
  rw [hset, card_pair (by omega)]

private lemma degree_tightPath_three_last {m : ℕ} (hm : 4 ≤ m) :
    hypergraphDegree (tightPath 3 m) ⟨m - 1, by omega⟩ = 1 := by
  rw [degree_tightPath_three_eq_card_filter (by omega)]
  have hset : (range (m - 2)).filter (fun i ↦ i ≤ m - 1 ∧ m - 1 < i + 3) = {m - 3} := by
    ext i; simp only [mem_filter, mem_range, mem_singleton]; omega
  rw [hset, card_singleton]

private lemma eq_zero_or_eq_last_of_degree_tightPath_eq_one {m : ℕ} (hm : 4 ≤ m) (k : Fin m)
    (hdeg : hypergraphDegree (tightPath 3 m) k = 1) : k.1 = 0 ∨ k.1 = m - 1 := by
  by_contra hne; push Not at hne; rcases hne with ⟨hk0, hkm⟩
  rw [degree_tightPath_three_eq_card_filter (by omega)] at hdeg
  have hgt : 1 < #((range (m - 2)).filter (fun i ↦ i ≤ k.1 ∧ k.1 < i + 3)) := by
    rw [one_lt_card_iff]; by_cases hk1 : k.1 = 1
    · exact ⟨0, 1, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩,
        mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩, by decide⟩
    · have hklt : k.1 < m := k.2
      exact ⟨k.1 - 2, k.1 - 1, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩,
        mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩, by omega⟩
  omega

/-- For every tight-path sequence `p : Fin m → W` of length `2 ≤ m`, the final two vertices
`(p (m - 2), p (m - 1))` form an end-tuple of `p`. -/
theorem isEndTuple_last_two {G : TauCeti.UniformHypergraph 3 W} {m : ℕ} {p : Fin m → W}
    (hm : 2 ≤ m) (hp : IsTightPathSeq G p) :
    IsEndTuple G p (p ⟨m - 2, by omega⟩) (p ⟨m - 1, by omega⟩) := by
  refine ⟨hm, hp, apply_mem_tightPathVertexSet p _, apply_mem_tightPathVertexSet p _,
    fun hEq ↦ ?_, ?_⟩
  · have := congrArg Fin.val (hp.injective hEq); dsimp at this; omega
  · split_ifs with hm2 hm3
    · exact Or.inr ⟨congrArg p (Fin.ext (by dsimp; omega)), congrArg p (Fin.ext (by dsimp; omega))⟩
    · have hm4 : 4 ≤ m := by omega
      refine ⟨⟨⟨m - 2, by omega⟩, ?_⟩, ?_, ?_⟩
      · rw [Fin.ext (by dsimp; omega : (⟨m - 2 + 1, _⟩ : Fin m).1 = (⟨m - 1, _⟩ : Fin m).1)]
      · rw [degree_tightPathHypergraph_apply hp.injective, degree_tightPath_three_penultimate hm4]
      · rw [degree_tightPathHypergraph_apply hp.injective, degree_tightPath_three_last hm4]

private def revSeq {m : ℕ} (p : Fin m → W) : Fin m → W := fun j ↦ p ⟨m - 1 - j.1, by omega⟩

private lemma isTightPathSeq_revSeq {G : TauCeti.UniformHypergraph 3 W} {m : ℕ} {p : Fin m → W}
    (hp : IsTightPathSeq G p) : IsTightPathSeq G (revSeq p) := by
  refine ⟨fun j₁ j₂ hEq ↦ ?_, fun i ↦ ?_⟩
  · have := congrArg Fin.val (hp.injective hEq); dsimp at this; exact Fin.ext (by omega)
  · let k : Fin (m - 2) := ⟨m - 3 - i.1, by omega⟩
    dsimp only [revSeq]
    rw [Fin.ext (by dsimp [k]; omega : (⟨m - 1 - i.1, _⟩ : Fin m).1 = (⟨k.1 + 2, _⟩ : Fin m).1),
      Fin.ext (by dsimp [k]; omega : (⟨m - 1 - (i.1 + 1), _⟩ : Fin m).1 = (⟨k.1 + 1, _⟩ : Fin m).1),
      Fin.ext (by dsimp [k]; omega : (⟨m - 1 - (i.1 + 2), _⟩ : Fin m).1 = (⟨k.1, _⟩ : Fin m).1),
      triple_rev]
    exact hp.2 k

private lemma tightPathVertexSet_revSeq {m : ℕ} (p : Fin m → W) :
    tightPathVertexSet (revSeq p) = tightPathVertexSet p := by
  ext x; simp only [mem_tightPathVertexSet_iff, revSeq]; constructor
  · rintro ⟨j, rfl⟩; exact ⟨⟨m - 1 - j.1, by omega⟩, rfl⟩
  · rintro ⟨j, rfl⟩; exact ⟨⟨m - 1 - j.1, by omega⟩, congrArg p (Fin.ext (by dsimp; omega))⟩

/-- Reorientation of a tight path at any end-tuple: if `(u, v)` is an end-tuple of `p : Fin m → W`
in `G`, there exists a tight-path sequence `q : Fin m → W` in `G` with the same vertex set and
final two vertices `q (m - 2) = u` and `q (m - 1) = v`. -/
theorem isEndTuple_rev_or_self {G : TauCeti.UniformHypergraph 3 W} {m : ℕ} {p : Fin m → W}
    {u v : W} (h : IsEndTuple G p u v) :
    ∃ q : Fin m → W, IsTightPathSeq G q ∧ tightPathVertexSet q = tightPathVertexSet p ∧
      q ⟨m - 2, by have := h.1; omega⟩ = u ∧ q ⟨m - 1, by have := h.1; omega⟩ = v := by
  rcases h with ⟨hm, hp, hu, hv, huv, hcond⟩
  rcases mem_tightPathVertexSet_iff.mp hu with ⟨ku, rfl⟩
  rcases mem_tightPathVertexSet_iff.mp hv with ⟨kv, rfl⟩
  have hne : ku.1 ≠ kv.1 := fun hEq ↦ huv (congrArg p (Fin.ext hEq))
  split_ifs at hcond with hm2 hm3
  · subst hm2
    rcases (by omega : (ku.1 = 0 ∧ kv.1 = 1) ∨ (ku.1 = 1 ∧ kv.1 = 0)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨p, hp, rfl, congrArg p (Fin.ext h1.symm), congrArg p (Fin.ext h2.symm)⟩
    · exact ⟨revSeq p, isTightPathSeq_revSeq hp, tightPathVertexSet_revSeq p,
        congrArg p (Fin.ext (by dsimp; omega)), congrArg p (Fin.ext (by dsimp; omega))⟩
  · subst hm3; rcases hcond with ⟨hu0, hv1⟩ | ⟨hu1, hv2⟩
    · let q : Fin 3 → W := fun j ↦
        if j.1 = 0 then p ⟨2, by decide⟩
        else if j.1 = 1 then p ⟨0, by decide⟩ else p ⟨1, by decide⟩
      have hq_inj : Function.Injective q := by
        intro j₁ j₂ hEq; by_contra hne'; fin_cases j₁ <;> fin_cases j₂ <;> dsimp [q] at hEq
        all_goals first | exact hne' rfl | (have := congrArg Fin.val (hp.injective hEq); omega)
      have hq_seq : IsTightPathSeq G q := ⟨hq_inj, fun i ↦ by
        fin_cases i
        change ({p ⟨2, by decide⟩, p ⟨0, by decide⟩, p ⟨1, by decide⟩} : Finset W) ∈ G.edges
        rw [triple_rot]; exact hp.2 ⟨0, by decide⟩⟩
      have hq_verts : tightPathVertexSet q = tightPathVertexSet p := by
        ext x; simp only [mem_tightPathVertexSet_iff]
        refine ⟨fun ⟨j, h⟩ ↦ ?_, fun ⟨j, h⟩ ↦ ?_⟩ <;> subst h <;> fin_cases j
        exacts [⟨⟨2, by decide⟩, rfl⟩, ⟨⟨0, by decide⟩, rfl⟩, ⟨⟨1, by decide⟩, rfl⟩,
          ⟨⟨1, by decide⟩, rfl⟩, ⟨⟨2, by decide⟩, rfl⟩, ⟨⟨0, by decide⟩, rfl⟩]
      exact ⟨q, hq_seq, hq_verts, hu0.symm, hv1.symm⟩
    · exact ⟨p, hp, rfl, hu1.symm, hv2.symm⟩
  · rcases hcond with ⟨⟨j, hj⟩, _, hdegv⟩
    rw [degree_tightPathHypergraph_apply hp.injective] at hdegv
    have hkv_end := eq_zero_or_eq_last_of_degree_tightPath_eq_one (by omega) kv hdegv
    have hmem_v : p kv ∈ ({p ⟨j.1, by omega⟩, p ⟨j.1 + 1, by omega⟩} : Finset W) := by rw [hj]; simp
    have hmem_u : p ku ∈ ({p ⟨j.1, by omega⟩, p ⟨j.1 + 1, by omega⟩} : Finset W) := by rw [hj]; simp
    simp only [mem_insert, mem_singleton, hp.injective.eq_iff, Fin.ext_iff] at hmem_v hmem_u
    rcases hkv_end with hkv0 | hkvm
    · exact ⟨revSeq p, isTightPathSeq_revSeq hp, tightPathVertexSet_revSeq p,
        congrArg p (Fin.ext (by dsimp; omega)), congrArg p (Fin.ext (by dsimp; omega))⟩
    · have := j.2; exact ⟨p, hp, rfl, congrArg p (Fin.ext (by dsimp; omega)),
        congrArg p (Fin.ext (by dsimp; omega))⟩

/-- Appending a fresh vertex `z` at an end-tuple `(u, v)` along `{u, v, z} ∈ G.edges` yields a
tight-path sequence of length `m + 1` with vertex set `insert z (tightPathVertexSet p)` and
end-tuple `(v, z)`. -/
theorem IsEndTuple.append {G : TauCeti.UniformHypergraph 3 W} {m : ℕ} {p : Fin m → W}
    {u v z : W} (hend : IsEndTuple G p u v) (hz : z ∉ tightPathVertexSet p)
    (hedge : ({u, v, z} : Finset W) ∈ G.edges) :
    ∃ q : Fin (m + 1) → W, IsTightPathSeq G q ∧
      tightPathVertexSet q = insert z (tightPathVertexSet p) ∧ IsEndTuple G q v z := by
  have hm : 2 ≤ m := hend.1
  obtain ⟨q₀, hq₀, hverts, hqu, hqv⟩ := isEndTuple_rev_or_self hend
  have hz' : z ∉ tightPathVertexSet q₀ := hverts ▸ hz
  let q : Fin (m + 1) → W := fun j ↦ if hj : j.1 < m then q₀ ⟨j.1, hj⟩ else z
  have hq_inj : Function.Injective q := by
    intro j₁ j₂ hEq
    by_cases h₁ : j₁.1 < m <;> by_cases h₂ : j₂.1 < m <;> simp only [q, h₁, h₂, ↓reduceDIte] at hEq
    · exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) (hq₀.injective hEq))
    · exact absurd (hEq ▸ apply_mem_tightPathVertexSet q₀ ⟨j₁.1, h₁⟩) hz'
    · exact absurd (hEq.symm ▸ apply_mem_tightPathVertexSet q₀ ⟨j₂.1, h₂⟩) hz'
    · exact Fin.ext (by omega)
  have hq_seq : IsTightPathSeq G q := by
    refine ⟨hq_inj, fun i ↦ ?_⟩
    by_cases hi : i.1 < m - 2
    · have h0 : i.1 < m := by omega
      have h1 : i.1 + 1 < m := by omega
      have h2 : i.1 + 2 < m := by omega
      have hEq : ({q ⟨i.1, by omega⟩, q ⟨i.1 + 1, by omega⟩, q ⟨i.1 + 2, by omega⟩} : Finset W) =
          {q₀ ⟨i.1, h0⟩, q₀ ⟨i.1 + 1, h1⟩, q₀ ⟨i.1 + 2, h2⟩} := by simp [q, h0, h1, h2]
      rw [hEq]; exact hq₀.2 ⟨i.1, hi⟩
    · have him : i.1 = m - 2 := by have := i.2; omega
      have h0 : i.1 < m := by omega
      have h1 : i.1 + 1 < m := by omega
      have h2 : ¬ (i.1 + 2 < m) := by omega
      have hEq0 : q ⟨i.1, by omega⟩ = u := by
        simp only [q, h0, ↓reduceDIte]; rw [← hqu]; exact congrArg q₀ (Fin.ext him)
      have hEq1 : q ⟨i.1 + 1, by omega⟩ = v := by
        simp only [q, h1, ↓reduceDIte]; rw [← hqv]; exact congrArg q₀ (Fin.ext (by dsimp; omega))
      rw [hEq0, hEq1, (by simp [q, h2] : q ⟨i.1 + 2, by omega⟩ = z)]; exact hedge
  have hq_verts : tightPathVertexSet q = insert z (tightPathVertexSet p) := by
    rw [← hverts]; ext x; simp only [mem_tightPathVertexSet_iff, mem_insert]
    refine ⟨fun ⟨j, h⟩ ↦ ?_, ?_⟩
    · subst h; dsimp [q]; split_ifs with hj
      exacts [Or.inr ⟨⟨j.1, hj⟩, rfl⟩, Or.inl rfl]
    · rintro (rfl | ⟨j, rfl⟩)
      exacts [⟨⟨m, by omega⟩, by simp [q]⟩, ⟨⟨j.1, by omega⟩, by simp [q, j.2]⟩]
  have hend_last := isEndTuple_last_two (m := m + 1) (by omega) hq_seq
  have hv_eq : q ⟨m + 1 - 2, by omega⟩ = v := by
    have hlt : m + 1 - 2 < m := by omega
    simp only [q, hlt, ↓reduceDIte]; rw [← hqv]; exact congrArg q₀ (Fin.ext (by dsimp; omega))
  rw [hv_eq, (by simp [q] : q ⟨m + 1 - 1, by omega⟩ = z)] at hend_last
  exact ⟨q, hq_seq, hq_verts, hend_last⟩

private theorem IsEndTuple.append₂ {G : TauCeti.UniformHypergraph 3 W} {m : ℕ} {p : Fin m → W}
    {u v z₁ z₂ : W} (hend : IsEndTuple G p u v) (hz₁ : z₁ ∉ tightPathVertexSet p)
    (hz₂ : z₂ ∉ tightPathVertexSet p) (hne : z₁ ≠ z₂)
    (he₁ : ({u, v, z₁} : Finset W) ∈ G.edges) (he₂ : ({v, z₁, z₂} : Finset W) ∈ G.edges) :
    ∃ q : Fin (m + 2) → W, IsTightPathSeq G q ∧
      tightPathVertexSet q = insert z₂ (insert z₁ (tightPathVertexSet p)) ∧
      IsEndTuple G q z₁ z₂ := by
  obtain ⟨q₁, _, hverts₁, hend₁⟩ := hend.append hz₁ he₁
  obtain ⟨q₂, hseq₂, hverts₂, hend₂⟩ :=
    hend₁.append (by rw [hverts₁, mem_insert]; push Not; exact ⟨hne.symm, hz₂⟩) he₂
  exact ⟨q₂, hseq₂, hverts₁ ▸ hverts₂, hend₂⟩

private theorem IsEndTuple.append₃ {G : TauCeti.UniformHypergraph 3 W} {m : ℕ} {p : Fin m → W}
    {u v z₁ z₂ z₃ : W} (hend : IsEndTuple G p u v) (hz₁ : z₁ ∉ tightPathVertexSet p)
    (hz₂ : z₂ ∉ tightPathVertexSet p) (hz₃ : z₃ ∉ tightPathVertexSet p)
    (hne₁₂ : z₁ ≠ z₂) (hne₁₃ : z₁ ≠ z₃) (hne₂₃ : z₂ ≠ z₃)
    (he₁ : ({u, v, z₁} : Finset W) ∈ G.edges) (he₂ : ({v, z₁, z₂} : Finset W) ∈ G.edges)
    (he₃ : ({z₁, z₂, z₃} : Finset W) ∈ G.edges) :
    ∃ q : Fin (m + 3) → W, IsTightPathSeq G q ∧
      tightPathVertexSet q = insert z₃ (insert z₂ (insert z₁ (tightPathVertexSet p))) ∧
      IsEndTuple G q z₂ z₃ := by
  obtain ⟨q₂, _, hverts₂, hend₂⟩ := hend.append₂ hz₁ hz₂ hne₁₂ he₁ he₂
  obtain ⟨q₃, hseq₃, hverts₃, hend₃⟩ := hend₂.append
    (by rw [hverts₂, mem_insert, mem_insert]; push Not; exact ⟨hne₂₃.symm, hne₁₃.symm, hz₃⟩) he₃
  exact ⟨q₃, hseq₃, hverts₂ ▸ hverts₃, hend₃⟩

end TightPathAndEndTuple

/-! ### 2. Cluster Block Conditions, Property $Q_i$, Strengthened $Q'_i$, and Counterexample -/

section ClusterBlocksAndPropertyQ

variable {W : Type*} [DecidableEq W]

/-- Standing hypotheses on `Hstar : Fin (17 * n) → Finset W` in a `2`-colored `3`-uniform
hypergraph `(H, c)`: pairwise disjoint clusters of size at least `5`, complete triples within index
distance `34`, and no color-`0` `(2, 2)`- or `(2, 1, 2)`-connectors within index distance `34`. -/
def HasRedClusterHypotheses (H : TauCeti.UniformHypergraph 3 W) (c : H.edges → Fin 2)
    (n : ℕ) (Hstar : Fin (17 * n) → Finset W) : Prop :=
  Pairwise (fun i j ↦ Disjoint (Hstar i) (Hstar j)) ∧ (∀ i : Fin (17 * n), 5 ≤ #(Hstar i)) ∧
    (∀ i j r : Fin (17 * n), i.1 ≤ j.1 + 34 → j.1 ≤ i.1 + 34 →
      i.1 ≤ r.1 + 34 → r.1 ≤ i.1 + 34 → j.1 ≤ r.1 + 34 → r.1 ≤ j.1 + 34 →
      ∀ x ∈ Hstar i, ∀ y ∈ Hstar j, ∀ z ∈ Hstar r,
        x ≠ y → x ≠ z → y ≠ z → ({x, y, z} : Finset W) ∈ H.edges) ∧
    (∀ i j : Fin (17 * n), i ≠ j → i.1 ≤ j.1 + 34 → j.1 ≤ i.1 + 34 →
      ¬ HasConn22 H c 0 (Hstar i) (Hstar j)) ∧
    (∀ i j r : Fin (17 * n), i ≠ j → i ≠ r → j ≠ r →
      i.1 ≤ j.1 + 34 → j.1 ≤ i.1 + 34 → i.1 ≤ r.1 + 34 → r.1 ≤ i.1 + 34 →
      j.1 ≤ r.1 + 34 → r.1 ≤ j.1 + 34 → ¬ HasConn212 H c 0 (Hstar i) (Hstar j) (Hstar r))

/-- Definitional unfolding of `HasRedClusterHypotheses`. -/
lemma hasRedClusterHypotheses_def (H : TauCeti.UniformHypergraph 3 W) (c : H.edges → Fin 2)
    (n : ℕ) (Hstar : Fin (17 * n) → Finset W) :
    HasRedClusterHypotheses H c n Hstar = (Pairwise (fun i j ↦ Disjoint (Hstar i) (Hstar j)) ∧
      (∀ i : Fin (17 * n), 5 ≤ #(Hstar i)) ∧
      (∀ i j r : Fin (17 * n), i.1 ≤ j.1 + 34 → j.1 ≤ i.1 + 34 →
        i.1 ≤ r.1 + 34 → r.1 ≤ i.1 + 34 → j.1 ≤ r.1 + 34 → r.1 ≤ j.1 + 34 →
        ∀ x ∈ Hstar i, ∀ y ∈ Hstar j, ∀ z ∈ Hstar r,
          x ≠ y → x ≠ z → y ≠ z → ({x, y, z} : Finset W) ∈ H.edges) ∧
      (∀ i j : Fin (17 * n), i ≠ j → i.1 ≤ j.1 + 34 → j.1 ≤ i.1 + 34 →
        ¬ HasConn22 H c 0 (Hstar i) (Hstar j)) ∧
      (∀ i j r : Fin (17 * n), i ≠ j → i ≠ r → j ≠ r →
        i.1 ≤ j.1 + 34 → j.1 ≤ i.1 + 34 → i.1 ≤ r.1 + 34 → r.1 ≤ i.1 + 34 →
        j.1 ≤ r.1 + 34 → r.1 ≤ j.1 + 34 → ¬ HasConn212 H c 0 (Hstar i) (Hstar j) (Hstar r))) :=
  by rfl

/-- Characterization of `HasRedClusterHypotheses`. -/
@[simp, grind =] lemma hasRedClusterHypotheses_iff {H : TauCeti.UniformHypergraph 3 W}
    {c : H.edges → Fin 2} {n : ℕ} {Hstar : Fin (17 * n) → Finset W} :
    HasRedClusterHypotheses H c n Hstar ↔ Pairwise (fun i j ↦ Disjoint (Hstar i) (Hstar j)) ∧
      (∀ i : Fin (17 * n), 5 ≤ #(Hstar i)) ∧
      (∀ i j r : Fin (17 * n), i.1 ≤ j.1 + 34 → j.1 ≤ i.1 + 34 →
        i.1 ≤ r.1 + 34 → r.1 ≤ i.1 + 34 → j.1 ≤ r.1 + 34 → r.1 ≤ j.1 + 34 →
        ∀ x ∈ Hstar i, ∀ y ∈ Hstar j, ∀ z ∈ Hstar r,
          x ≠ y → x ≠ z → y ≠ z → ({x, y, z} : Finset W) ∈ H.edges) ∧
      (∀ i j : Fin (17 * n), i ≠ j → i.1 ≤ j.1 + 34 → j.1 ≤ i.1 + 34 →
        ¬ HasConn22 H c 0 (Hstar i) (Hstar j)) ∧
      (∀ i j r : Fin (17 * n), i ≠ j → i ≠ r → j ≠ r →
        i.1 ≤ j.1 + 34 → j.1 ≤ i.1 + 34 → i.1 ≤ r.1 + 34 → r.1 ≤ i.1 + 34 →
        j.1 ≤ r.1 + 34 → r.1 ≤ j.1 + 34 → ¬ HasConn212 H c 0 (Hstar i) (Hstar j) (Hstar r)) :=
  by rfl

/-- The union `⋃_{t < i * 17} Hstar t` of all vertices in the first `i` blocks of `17` clusters. -/
def blockUnion {n : ℕ} (Hstar : Fin (17 * n) → Finset W) (i : ℕ) : Finset W :=
  (univ.filter (fun t : Fin (17 * n) ↦ t.1 < i * 17)).biUnion Hstar

/-- Definitional unfolding of `blockUnion`. -/
lemma blockUnion_def {n : ℕ} (Hstar : Fin (17 * n) → Finset W) (i : ℕ) :
    blockUnion Hstar i = (univ.filter (fun t : Fin (17 * n) ↦ t.1 < i * 17)).biUnion Hstar :=
  by rfl

/-- Membership characterization of `blockUnion Hstar i`. -/
@[simp, grind =] lemma mem_blockUnion_iff {n : ℕ} {Hstar : Fin (17 * n) → Finset W} {i : ℕ}
    {x : W} :
    x ∈ blockUnion Hstar i ↔ ∃ t : Fin (17 * n), t.1 < i * 17 ∧ x ∈ Hstar t := by
  rw [blockUnion_def, mem_biUnion]; simp

/-- Every cluster `Hstar t` with `t.1 < i * 17` is contained in `blockUnion Hstar i`. -/
lemma subset_blockUnion_of_lt {n : ℕ} (Hstar : Fin (17 * n) → Finset W) {i : ℕ}
    {t : Fin (17 * n)} (ht : t.1 < i * 17) : Hstar t ⊆ blockUnion Hstar i :=
  fun _ hx ↦ mem_blockUnion_iff.mpr ⟨t, ht, hx⟩

/-- Monotonicity of `blockUnion` in the block count `i`. -/
lemma blockUnion_mono {n : ℕ} (Hstar : Fin (17 * n) → Finset W) {i j : ℕ} (hij : i ≤ j) :
    blockUnion Hstar i ⊆ blockUnion Hstar j := fun _ hx ↦
  let ⟨t, ht, hxt⟩ := mem_blockUnion_iff.mp hx
  mem_blockUnion_iff.mpr ⟨t, lt_of_lt_of_le ht (Nat.mul_le_mul_right 17 hij), hxt⟩

private lemma notMem_blockUnion_of_ge {n : ℕ} {Hstar : Fin (17 * n) → Finset W}
    (hdisj : Pairwise (fun a b ↦ Disjoint (Hstar a) (Hstar b))) {i : ℕ} {t : Fin (17 * n)}
    (ht : i * 17 ≤ t.1) {x : W} (hx : x ∈ Hstar t) : x ∉ blockUnion Hstar i := fun hmem ↦
  let ⟨_, hs, hxs⟩ := mem_blockUnion_iff.mp hmem
  disjoint_left.mp (hdisj fun hEq ↦ by have := congrArg Fin.val hEq; omega) hxs hx

/-- Literal quadruple invariant `PropertyQ`: `u₁, u₂, w₁, w₂` are pairwise distinct vertices in
distinct clusters `r ≠ s` of block `i`, and each of `(u₁, u₂)` and `(w₁, w₂)` is an end-tuple of a
color-`1` tight path of length at least `i + 1` supported in `blockUnion Hstar i`. -/
def PropertyQ (H : TauCeti.UniformHypergraph 3 W) (c : H.edges → Fin 2) (n : ℕ)
    (Hstar : Fin (17 * n) → Finset W) (i : ℕ) (u₁ u₂ w₁ w₂ : W) : Prop :=
  u₁ ≠ u₂ ∧ u₁ ≠ w₁ ∧ u₁ ≠ w₂ ∧ u₂ ≠ w₁ ∧ u₂ ≠ w₂ ∧ w₁ ≠ w₂ ∧
    (∃ r s : Fin (17 * n), (i - 1) * 17 ≤ r.1 ∧ r.1 < i * 17 ∧ (i - 1) * 17 ≤ s.1 ∧
      s.1 < i * 17 ∧ r ≠ s ∧ u₁ ∈ Hstar r ∧ u₂ ∈ Hstar r ∧ w₁ ∈ Hstar s ∧ w₂ ∈ Hstar s) ∧
    (∃ (m₁ : ℕ) (p₁ : Fin m₁ → W), i + 1 ≤ m₁ ∧ IsEndTuple (colorSubhypergraph H c 1) p₁ u₁ u₂ ∧
      tightPathVertexSet p₁ ⊆ blockUnion Hstar i) ∧
    (∃ (m₂ : ℕ) (p₂ : Fin m₂ → W), i + 1 ≤ m₂ ∧ IsEndTuple (colorSubhypergraph H c 1) p₂ w₁ w₂ ∧
      tightPathVertexSet p₂ ⊆ blockUnion Hstar i)

/-- Definitional unfolding of `PropertyQ`. -/
lemma propertyQ_def (H : TauCeti.UniformHypergraph 3 W) (c : H.edges → Fin 2) (n : ℕ)
    (Hstar : Fin (17 * n) → Finset W) (i : ℕ) (u₁ u₂ w₁ w₂ : W) :
    PropertyQ H c n Hstar i u₁ u₂ w₁ w₂ = (u₁ ≠ u₂ ∧ u₁ ≠ w₁ ∧ u₁ ≠ w₂ ∧ u₂ ≠ w₁ ∧ u₂ ≠ w₂ ∧
      w₁ ≠ w₂ ∧ (∃ r s : Fin (17 * n), (i - 1) * 17 ≤ r.1 ∧ r.1 < i * 17 ∧ (i - 1) * 17 ≤ s.1 ∧
        s.1 < i * 17 ∧ r ≠ s ∧ u₁ ∈ Hstar r ∧ u₂ ∈ Hstar r ∧ w₁ ∈ Hstar s ∧ w₂ ∈ Hstar s) ∧
      (∃ (m₁ : ℕ) (p₁ : Fin m₁ → W), i + 1 ≤ m₁ ∧ IsEndTuple (colorSubhypergraph H c 1) p₁ u₁ u₂ ∧
        tightPathVertexSet p₁ ⊆ blockUnion Hstar i) ∧
      (∃ (m₂ : ℕ) (p₂ : Fin m₂ → W), i + 1 ≤ m₂ ∧ IsEndTuple (colorSubhypergraph H c 1) p₂ w₁ w₂ ∧
        tightPathVertexSet p₂ ⊆ blockUnion Hstar i)) := by rfl

/-- Characterization of `PropertyQ`. -/
@[simp, grind =] lemma propertyQ_iff {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2}
    {n : ℕ} {Hstar : Fin (17 * n) → Finset W} {i : ℕ} {u₁ u₂ w₁ w₂ : W} :
    PropertyQ H c n Hstar i u₁ u₂ w₁ w₂ ↔ u₁ ≠ u₂ ∧ u₁ ≠ w₁ ∧ u₁ ≠ w₂ ∧ u₂ ≠ w₁ ∧ u₂ ≠ w₂ ∧
      w₁ ≠ w₂ ∧ (∃ r s : Fin (17 * n), (i - 1) * 17 ≤ r.1 ∧ r.1 < i * 17 ∧ (i - 1) * 17 ≤ s.1 ∧
        s.1 < i * 17 ∧ r ≠ s ∧ u₁ ∈ Hstar r ∧ u₂ ∈ Hstar r ∧ w₁ ∈ Hstar s ∧ w₂ ∈ Hstar s) ∧
      (∃ (m₁ : ℕ) (p₁ : Fin m₁ → W), i + 1 ≤ m₁ ∧ IsEndTuple (colorSubhypergraph H c 1) p₁ u₁ u₂ ∧
        tightPathVertexSet p₁ ⊆ blockUnion Hstar i) ∧
      (∃ (m₂ : ℕ) (p₂ : Fin m₂ → W), i + 1 ≤ m₂ ∧ IsEndTuple (colorSubhypergraph H c 1) p₂ w₁ w₂ ∧
        tightPathVertexSet p₂ ⊆ blockUnion Hstar i) := by rfl

/-- Strengthened quadruple invariant `PropertyQStrong`: refines `PropertyQ` by requiring `p₁` to
avoid `{w₁, w₂}` and `p₂` to avoid `{u₁, u₂}`. -/
def PropertyQStrong (H : TauCeti.UniformHypergraph 3 W) (c : H.edges → Fin 2) (n : ℕ)
    (Hstar : Fin (17 * n) → Finset W) (i : ℕ) (u₁ u₂ w₁ w₂ : W) : Prop :=
  u₁ ≠ u₂ ∧ u₁ ≠ w₁ ∧ u₁ ≠ w₂ ∧ u₂ ≠ w₁ ∧ u₂ ≠ w₂ ∧ w₁ ≠ w₂ ∧
    (∃ r s : Fin (17 * n), (i - 1) * 17 ≤ r.1 ∧ r.1 < i * 17 ∧ (i - 1) * 17 ≤ s.1 ∧
      s.1 < i * 17 ∧ r ≠ s ∧ u₁ ∈ Hstar r ∧ u₂ ∈ Hstar r ∧ w₁ ∈ Hstar s ∧ w₂ ∈ Hstar s) ∧
    (∃ (m₁ : ℕ) (p₁ : Fin m₁ → W), i + 1 ≤ m₁ ∧ IsEndTuple (colorSubhypergraph H c 1) p₁ u₁ u₂ ∧
      tightPathVertexSet p₁ ⊆ blockUnion Hstar i ∧
      w₁ ∉ tightPathVertexSet p₁ ∧ w₂ ∉ tightPathVertexSet p₁) ∧
    (∃ (m₂ : ℕ) (p₂ : Fin m₂ → W), i + 1 ≤ m₂ ∧ IsEndTuple (colorSubhypergraph H c 1) p₂ w₁ w₂ ∧
      tightPathVertexSet p₂ ⊆ blockUnion Hstar i ∧
      u₁ ∉ tightPathVertexSet p₂ ∧ u₂ ∉ tightPathVertexSet p₂)

/-- Definitional unfolding of `PropertyQStrong`. -/
lemma propertyQStrong_def (H : TauCeti.UniformHypergraph 3 W) (c : H.edges → Fin 2) (n : ℕ)
    (Hstar : Fin (17 * n) → Finset W) (i : ℕ) (u₁ u₂ w₁ w₂ : W) :
    PropertyQStrong H c n Hstar i u₁ u₂ w₁ w₂ = (u₁ ≠ u₂ ∧ u₁ ≠ w₁ ∧ u₁ ≠ w₂ ∧ u₂ ≠ w₁ ∧
      u₂ ≠ w₂ ∧ w₁ ≠ w₂ ∧ (∃ r s : Fin (17 * n), (i - 1) * 17 ≤ r.1 ∧ r.1 < i * 17 ∧
        (i - 1) * 17 ≤ s.1 ∧ s.1 < i * 17 ∧ r ≠ s ∧ u₁ ∈ Hstar r ∧ u₂ ∈ Hstar r ∧
        w₁ ∈ Hstar s ∧ w₂ ∈ Hstar s) ∧
      (∃ (m₁ : ℕ) (p₁ : Fin m₁ → W), i + 1 ≤ m₁ ∧ IsEndTuple (colorSubhypergraph H c 1) p₁ u₁ u₂ ∧
        tightPathVertexSet p₁ ⊆ blockUnion Hstar i ∧
        w₁ ∉ tightPathVertexSet p₁ ∧ w₂ ∉ tightPathVertexSet p₁) ∧
      (∃ (m₂ : ℕ) (p₂ : Fin m₂ → W), i + 1 ≤ m₂ ∧ IsEndTuple (colorSubhypergraph H c 1) p₂ w₁ w₂ ∧
        tightPathVertexSet p₂ ⊆ blockUnion Hstar i ∧
        u₁ ∉ tightPathVertexSet p₂ ∧ u₂ ∉ tightPathVertexSet p₂)) := by rfl

/-- Characterization of `PropertyQStrong`. -/
@[simp, grind =] lemma propertyQStrong_iff {H : TauCeti.UniformHypergraph 3 W}
    {c : H.edges → Fin 2} {n : ℕ} {Hstar : Fin (17 * n) → Finset W} {i : ℕ} {u₁ u₂ w₁ w₂ : W} :
    PropertyQStrong H c n Hstar i u₁ u₂ w₁ w₂ ↔ u₁ ≠ u₂ ∧ u₁ ≠ w₁ ∧ u₁ ≠ w₂ ∧ u₂ ≠ w₁ ∧
      u₂ ≠ w₂ ∧ w₁ ≠ w₂ ∧ (∃ r s : Fin (17 * n), (i - 1) * 17 ≤ r.1 ∧ r.1 < i * 17 ∧
        (i - 1) * 17 ≤ s.1 ∧ s.1 < i * 17 ∧ r ≠ s ∧ u₁ ∈ Hstar r ∧ u₂ ∈ Hstar r ∧
        w₁ ∈ Hstar s ∧ w₂ ∈ Hstar s) ∧
      (∃ (m₁ : ℕ) (p₁ : Fin m₁ → W), i + 1 ≤ m₁ ∧ IsEndTuple (colorSubhypergraph H c 1) p₁ u₁ u₂ ∧
        tightPathVertexSet p₁ ⊆ blockUnion Hstar i ∧
        w₁ ∉ tightPathVertexSet p₁ ∧ w₂ ∉ tightPathVertexSet p₁) ∧
      (∃ (m₂ : ℕ) (p₂ : Fin m₂ → W), i + 1 ≤ m₂ ∧ IsEndTuple (colorSubhypergraph H c 1) p₂ w₁ w₂ ∧
        tightPathVertexSet p₂ ⊆ blockUnion Hstar i ∧
        u₁ ∉ tightPathVertexSet p₂ ∧ u₂ ∉ tightPathVertexSet p₂) := by rfl

/-- `PropertyQStrong` implies `PropertyQ`. -/
lemma PropertyQStrong.propertyQ {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2}
    {n : ℕ} {Hstar : Fin (17 * n) → Finset W} {i : ℕ} {u₁ u₂ w₁ w₂ : W}
    (h : PropertyQStrong H c n Hstar i u₁ u₂ w₁ w₂) :
    PropertyQ H c n Hstar i u₁ u₂ w₁ w₂ := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, hcl, ⟨m₁, p₁, hm₁, he₁, hv₁, _, _⟩,
    ⟨m₂, p₂, hm₂, he₂, hv₂, _, _⟩⟩
  exact ⟨h1, h2, h3, h4, h5, h6, hcl, ⟨m₁, p₁, hm₁, he₁, hv₁⟩, ⟨m₂, p₂, hm₂, he₂, hv₂⟩⟩

/-- Symmetry of `PropertyQStrong` under swapping `(u₁, u₂)` with `(w₁, w₂)`. -/
lemma PropertyQStrong.symm {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2}
    {n : ℕ} {Hstar : Fin (17 * n) → Finset W} {i : ℕ} {u₁ u₂ w₁ w₂ : W}
    (h : PropertyQStrong H c n Hstar i u₁ u₂ w₁ w₂) :
    PropertyQStrong H c n Hstar i w₁ w₂ u₁ u₂ := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, ⟨r, s, hr₁, hr₂, hs₁, hs₂, hrs, hu₁, hu₂, hw₁, hw₂⟩,
    hp₁, hp₂⟩
  exact ⟨h6, h2.symm, h4.symm, h3.symm, h5.symm, h1,
    ⟨s, r, hs₁, hs₂, hr₁, hr₂, hrs.symm, hw₁, hw₂, hu₁, hu₂⟩, hp₂, hp₁⟩

private lemma mk_len3_endTuple {G : TauCeti.UniformHypergraph 3 W} {a b d : W}
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (he : ({a, b, d} : Finset W) ∈ G.edges)
    (S : Finset W) (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S) :
    ∃ p : Fin 3 → W, IsEndTuple G p b d ∧ tightPathVertexSet p ⊆ S := by
  let p : Fin 3 → W := fun j ↦ if j.1 = 0 then a else if j.1 = 1 then b else d
  have hp_seq : IsTightPathSeq G p := by
    refine ⟨fun j₁ j₂ hEq ↦ ?_, fun i ↦ ?_⟩
    · by_contra hne; fin_cases j₁ <;> fin_cases j₂ <;> dsimp [p] at hEq
      all_goals first | exact hne rfl | exact hab hEq | exact had hEq | exact hbd hEq |
        exact hab hEq.symm | exact had hEq.symm | exact hbd hEq.symm
    · fin_cases i; exact he
  refine ⟨p, isEndTuple_last_two (m := 3) (by decide) hp_seq, fun v hv ↦ ?_⟩
  rcases mem_tightPathVertexSet_iff.mp hv with ⟨j, rfl⟩
  fin_cases j <;> [exact ha; exact hb; exact hd]

/-- Concrete disproof showing that literal `PropertyQ` at `i = 2` (`n = 4`) does not force the
witnessing path for `(u₁, u₂)` to avoid `w₂`: on `complete 3 (Fin (17 * 4) × Fin 5)`, there exist
`c`, `Hstar` satisfying `HasRedClusterHypotheses H c 4 Hstar` with monochromatic color-`0` cliques
on every cluster, and `(u₁, u₂, w₁, w₂)` satisfying `PropertyQ H c 4 Hstar 2 u₁ u₂ w₁ w₂` with
`{u₁, u₂, w₂}` of color `1` yet every color-`1` tight path of length `≥ 3` ending in `(u₁, u₂)`
already contains `w₂`. -/
theorem not_propertyQ_disjoint_from_other_end :
    ∃ (H : TauCeti.UniformHypergraph 3 (Fin (17 * 4) × Fin 5)) (c : H.edges → Fin 2)
      (Hstar : Fin (17 * 4) → Finset (Fin (17 * 4) × Fin 5))
      (u₁ u₂ w₁ w₂ : Fin (17 * 4) × Fin 5), HasRedClusterHypotheses H c 4 Hstar ∧
      (∀ t : Fin (17 * 4), ∀ e ∈ H.edges, e ⊆ Hstar t → e ∈ (colorSubhypergraph H c 0).edges) ∧
      PropertyQ H c 4 Hstar 2 u₁ u₂ w₁ w₂ ∧
      ({u₁, u₂, w₂} : Finset (Fin (17 * 4) × Fin 5)) ∈ (colorSubhypergraph H c 1).edges ∧
      (∀ (m : ℕ) (p₁ : Fin m → Fin (17 * 4) × Fin 5), 3 ≤ m →
        IsEndTuple (colorSubhypergraph H c 1) p₁ u₁ u₂ → w₂ ∈ tightPathVertexSet p₁) ∧
      ¬ PropertyQStrong H c 4 Hstar 2 u₁ u₂ w₁ w₂ := by
  let V := Fin (17 * 4) × Fin 5; let H := TauCeti.UniformHypergraph.complete 3 V
  let Hstar : Fin (17 * 4) → Finset V := fun t ↦
    univ.map ⟨fun b : Fin 5 ↦ (t, b), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let r₀ : Fin (17 * 4) := ⟨17, by decide⟩; let s₀ : Fin (17 * 4) := ⟨18, by decide⟩
  let z₀ : V := (⟨0, by decide⟩, ⟨0, by decide⟩)
  let u₁ : V := (r₀, ⟨0, by decide⟩); let u₂ : V := (r₀, ⟨1, by decide⟩)
  let w₁ : V := (s₀, ⟨0, by decide⟩); let w₂ : V := (s₀, ⟨1, by decide⟩)
  let isBluePred : Finset V → Prop := fun e ↦ (∃ t, e ⊆ Hstar t) ∨ (u₁ ∈ e ∧ u₂ ∈ e ∧ w₂ ∉ e)
  let c : H.edges → Fin 2 := fun e ↦ if isBluePred e.1 then 0 else 1
  have hmem_Hstar : ∀ {t : Fin (17 * 4)} {x : V}, x ∈ Hstar t ↔ x.1 = t := by
    intro t x; simp only [Hstar, mem_map, mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ ↦ (congrArg Prod.fst h).symm, fun h ↦ ⟨x.2, Prod.ext h.symm rfl⟩⟩
  have hnot_one_cl : ∀ {x y z : V}, x.1 ≠ z.1 → ¬ ∃ t, ({x, y, z} : Finset V) ⊆ Hstar t := by
    rintro x y z hxz ⟨t, ht⟩
    exact hxz ((hmem_Hstar.mp (ht (by simp))).trans (hmem_Hstar.mp (ht (by simp))).symm)
  have htr_complete : ∀ {x y z : V}, x ≠ y → x ≠ z → y ≠ z → ({x, y, z} : Finset V) ∈ H.edges :=
    fun hxy hxz hyz ↦ by
      rw [TauCeti.UniformHypergraph.mem_edges_complete,
        card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz]
  have hblue_cluster_eq_r₀ : ∀ {a b : Fin (17 * 4)} {x₁ x₂ y : V}, a ≠ b → x₁ ∈ Hstar a →
      x₂ ∈ Hstar a → y ∈ Hstar b → ({x₁, x₂, y} : Finset V) ∈ (colorSubhypergraph H c 0).edges →
      a = r₀ := by
    intro a b x₁ x₂ y hab hx₁ hx₂ hy hblue
    rcases mem_colorSubhypergraph_edges_iff.mp hblue with ⟨_, hc0⟩
    dsimp [c] at hc0; split_ifs at hc0 with hp; swap; · exact absurd hc0 (by decide)
    rcases hp with ⟨t, ht⟩ | ⟨hu₁e, hu₂e, _⟩
    · exact absurd ⟨t, ht⟩ (hnot_one_cl fun hEq ↦
        hab ((hmem_Hstar.mp hx₁).symm.trans (hEq.trans (hmem_Hstar.mp hy))))
    · simp only [mem_insert, mem_singleton] at hu₁e hu₂e
      rcases hu₁e with rfl | rfl | rfl
      · exact (hmem_Hstar.mp hx₁).symm
      · exact (hmem_Hstar.mp hx₂).symm
      · have hyr : b = r₀ := (hmem_Hstar.mp hy).symm
        rcases hu₂e with rfl | rfl | hEq
        exacts [absurd ((hmem_Hstar.mp hx₁).symm.trans hyr.symm) hab,
          absurd ((hmem_Hstar.mp hx₂).symm.trans hyr.symm) hab, absurd hEq (by decide)]
  have hH_hyp : HasRedClusterHypotheses H c 4 Hstar := by
    refine ⟨fun i j hij ↦ disjoint_left.mpr fun _ hxi hxj ↦
      hij ((hmem_Hstar.mp hxi).symm.trans (hmem_Hstar.mp hxj)), fun _ ↦ by simp [Hstar],
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hxy hxz hyz ↦ htr_complete hxy hxz hyz, ?_, ?_⟩
    · intro i j hij _ _ hconn; rcases hasConn22_iff.mp hconn with ⟨conn⟩
      exact hij ((hblue_cluster_eq_r₀ hij conn.hx₁ conn.hx₂ conn.hy₁ conn.hedge₁).trans
        (hblue_cluster_eq_r₀ hij.symm conn.hy₁ conn.hy₂ conn.hx₁ conn.hedge₂).symm)
    · intro i j r hij hir hjr _ _ _ _ _ _ hconn; rcases hasConn212_iff.mp hconn with ⟨conn⟩
      have he₃ := (triple_rot conn.z conn.y₁ conn.y₂) ▸ conn.hedge₃
      exact hij ((hblue_cluster_eq_r₀ hir conn.hx₁ conn.hx₂ conn.hz conn.hedge₁).trans
        (hblue_cluster_eq_r₀ hjr conn.hy₁ conn.hy₂ conn.hz he₃).symm)
  have hmono_cl : ∀ t : Fin (17 * 4), ∀ e ∈ H.edges, e ⊆ Hstar t →
      e ∈ (colorSubhypergraph H c 0).edges := fun t e he hsub ↦
    have hp : isBluePred e := Or.inl ⟨t, hsub⟩
    mem_colorSubhypergraph_edges_iff.mpr ⟨he, by simp [c, hp]⟩
  have hedge_u₁u₂w₂ : ({u₁, u₂, w₂} : Finset V) ∈ (colorSubhypergraph H c 1).edges := by
    refine mem_colorSubhypergraph_edges_iff.mpr ⟨htr_complete (by decide) (by decide) (by decide),
      ?_⟩
    have hnp : ¬ isBluePred ({u₁, u₂, w₂} : Finset V) :=
      fun h ↦ h.elim (hnot_one_cl (by decide)) (fun ⟨_, _, hw₂not⟩ ↦ hw₂not (by simp))
    simp [c, hnp]
  have hedge_z₀w₁w₂ : ({z₀, w₁, w₂} : Finset V) ∈ (colorSubhypergraph H c 1).edges := by
    refine mem_colorSubhypergraph_edges_iff.mpr ⟨htr_complete (by decide) (by decide) (by decide),
      ?_⟩
    have hnp : ¬ isBluePred ({z₀, w₁, w₂} : Finset V) := by
      rintro (hcl | ⟨hu₁in, _, _⟩)
      · exact hnot_one_cl (by decide) hcl
      · simp only [mem_insert, mem_singleton] at hu₁in
        rcases hu₁in with h | h | h <;> exact absurd h (by decide)
    simp [c, hnp]
  obtain ⟨p₁, hp₁_end, hp₁_verts⟩ := mk_len3_endTuple (by decide) (by decide) (by decide)
    ((triple_rot w₂ u₁ u₂).symm ▸ hedge_u₁u₂w₂) (blockUnion Hstar 2)
    (mem_blockUnion_iff.mpr ⟨s₀, by decide, hmem_Hstar.mpr rfl⟩)
    (mem_blockUnion_iff.mpr ⟨r₀, by decide, hmem_Hstar.mpr rfl⟩)
    (mem_blockUnion_iff.mpr ⟨r₀, by decide, hmem_Hstar.mpr rfl⟩)
  obtain ⟨p₂, hp₂_end, hp₂_verts⟩ := mk_len3_endTuple (by decide) (by decide) (by decide)
    hedge_z₀w₁w₂ (blockUnion Hstar 2)
    (mem_blockUnion_iff.mpr ⟨⟨0, by decide⟩, by decide, hmem_Hstar.mpr rfl⟩)
    (mem_blockUnion_iff.mpr ⟨s₀, by decide, hmem_Hstar.mpr rfl⟩)
    (mem_blockUnion_iff.mpr ⟨s₀, by decide, hmem_Hstar.mpr rfl⟩)
  have hQ : PropertyQ H c 4 Hstar 2 u₁ u₂ w₁ w₂ :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      ⟨r₀, s₀, by decide, by decide, by decide, by decide, by decide,
        hmem_Hstar.mpr rfl, hmem_Hstar.mpr rfl, hmem_Hstar.mpr rfl, hmem_Hstar.mpr rfl⟩,
      ⟨3, p₁, le_rfl, hp₁_end, hp₁_verts⟩, ⟨3, p₂, le_rfl, hp₂_end, hp₂_verts⟩⟩
  have hforce_w₂ : ∀ (m : ℕ) (q : Fin m → V), 3 ≤ m →
      IsEndTuple (colorSubhypergraph H c 1) q u₁ u₂ → w₂ ∈ tightPathVertexSet q := by
    intro m q hm3 hqend
    obtain ⟨q', hq'seq, hq'verts, hq'u₁, hq'u₂⟩ := isEndTuple_rev_or_self hqend
    have hlast_edge := hq'seq.2 ⟨m - 3, by omega⟩
    rw [Fin.ext (by dsimp; omega : (⟨m - 3 + 1, _⟩ : Fin m).1 = (⟨m - 2, by omega⟩ : Fin m).1),
      Fin.ext (by dsimp; omega : (⟨m - 3 + 2, _⟩ : Fin m).1 = (⟨m - 1, by omega⟩ : Fin m).1),
      hq'u₁, hq'u₂] at hlast_edge
    rcases mem_colorSubhypergraph_edges_iff.mp hlast_edge with ⟨_, hc1⟩
    have hnot_blue : ¬ isBluePred ({q' ⟨m - 3, by omega⟩, u₁, u₂} : Finset V) :=
      fun hp ↦ by dsimp [c] at hc1; simp [hp] at hc1
    by_contra hw₂not
    refine hnot_blue (Or.inr ⟨by simp, by simp, ?_⟩)
    simp only [mem_insert, mem_singleton]; rintro (hEq | hEq | hEq)
    exacts [hw₂not (hEq ▸ hq'verts ▸ apply_mem_tightPathVertexSet q' ⟨m - 3, by omega⟩),
      absurd hEq (by decide), absurd hEq (by decide)]
  exact ⟨H, c, Hstar, u₁, u₂, w₁, w₂, hH_hyp, hmono_cl, hQ, hedge_u₁u₂w₂, hforce_w₂,
    fun ⟨_, _, _, _, _, _, _, ⟨m₁, q₁, hm₁, hq₁end, _, _, hw₂not⟩, _⟩ ↦
      hw₂not (hforce_w₂ m₁ q₁ hm₁ hq₁end)⟩

end ClusterBlocksAndPropertyQ

/-! ### 3. Base Case, Inductive Extension Step, and Red Tight Path -/

section InductiveExtension

private lemma card_le_card_filter_add_card_filter {α : Type*} (S : Finset α)
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] (hPQ : ∀ x ∈ S, P x ∨ Q x) :
    #S ≤ #(S.filter P) + #(S.filter Q) := by
  classical
  have hsub : S ⊆ S.filter P ∪ S.filter Q := fun x hx ↦
    (hPQ x hx).elim (fun hP ↦ mem_union_left _ (mem_filter.mpr ⟨hx, hP⟩))
      (fun hQ ↦ mem_union_right _ (mem_filter.mpr ⟨hx, hQ⟩))
  exact (card_le_card hsub).trans (card_union_le _ _)

private lemma exists_fin_inj_mem {α : Type*} {T : Finset α} {k : ℕ} (hk : k ≤ #T) :
    ∃ f : Fin k → α, Function.Injective f ∧ ∀ j : Fin k, f j ∈ T := by
  obtain ⟨U, hUT, hUcard⟩ := exists_subset_card_eq hk
  let e : Fin k ≃ U := (U.equivFinOfCardEq hUcard).symm
  exact ⟨fun j ↦ (e j).1, Subtype.val_injective.comp e.injective, fun j ↦ hUT (e j).2⟩

private lemma edge_color_zero_or_one {W : Type*} {H : TauCeti.UniformHypergraph 3 W}
    (c : H.edges → Fin 2) {e : Finset W} (he : e ∈ H.edges) :
    e ∈ (colorSubhypergraph H c 0).edges ∨ e ∈ (colorSubhypergraph H c 1).edges := by
  have hlt : (c ⟨e, he⟩).1 < 2 := (c ⟨e, he⟩).2
  rcases (by omega : (c ⟨e, he⟩).1 = 0 ∨ (c ⟨e, he⟩).1 = 1) with h0 | h1
  · exact Or.inl (mem_colorSubhypergraph_edges_iff.mpr ⟨he, Fin.ext h0⟩)
  · exact Or.inr (mem_colorSubhypergraph_edges_iff.mpr ⟨he, Fin.ext h1⟩)

variable {W : Type*} [DecidableEq W]

private lemma HasRedClusterHypotheses.ne_of_mem {H : TauCeti.UniformHypergraph 3 W}
    {c : H.edges → Fin 2} {n : ℕ} {Hstar : Fin (17 * n) → Finset W}
    (hH : HasRedClusterHypotheses H c n Hstar) {a b : Fin (17 * n)} (hab : a ≠ b)
    {x y : W} (hx : x ∈ Hstar a) (hy : y ∈ Hstar b) : x ≠ y :=
  fun hEq ↦ disjoint_left.mp (hH.1 hab) hx (hEq ▸ hy)

private lemma mk_propertyQStrong {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2}
    {n i m₁ m₂ : ℕ} {Hstar : Fin (17 * n) → Finset W} (hH : HasRedClusterHypotheses H c n Hstar)
    {r s : Fin (17 * n)} (hr : (i - 1) * 17 ≤ r.1 ∧ r.1 < i * 17)
    (hs : (i - 1) * 17 ≤ s.1 ∧ s.1 < i * 17) (hrs : r ≠ s)
    {x₁ x₂ y₁ y₂ : W} (hx₁ : x₁ ∈ Hstar r) (hx₂ : x₂ ∈ Hstar r) (hx₁₂ : x₁ ≠ x₂)
    (hy₁ : y₁ ∈ Hstar s) (hy₂ : y₂ ∈ Hstar s) (hy₁₂ : y₁ ≠ y₂)
    {p₁ : Fin m₁ → W} (hm₁ : i + 1 ≤ m₁) (he₁ : IsEndTuple (colorSubhypergraph H c 1) p₁ x₁ x₂)
    (hv₁ : tightPathVertexSet p₁ ⊆ blockUnion Hstar i)
    (hav₁ : ∀ y ∈ Hstar s, y ∉ tightPathVertexSet p₁)
    {p₂ : Fin m₂ → W} (hm₂ : i + 1 ≤ m₂) (he₂ : IsEndTuple (colorSubhypergraph H c 1) p₂ y₁ y₂)
    (hv₂ : tightPathVertexSet p₂ ⊆ blockUnion Hstar i)
    (hav₂ : ∀ x ∈ Hstar r, x ∉ tightPathVertexSet p₂) :
    PropertyQStrong H c n Hstar i x₁ x₂ y₁ y₂ :=
  ⟨hx₁₂, hH.ne_of_mem hrs hx₁ hy₁, hH.ne_of_mem hrs hx₁ hy₂,
    hH.ne_of_mem hrs hx₂ hy₁, hH.ne_of_mem hrs hx₂ hy₂, hy₁₂,
    ⟨r, s, hr.1, hr.2, hs.1, hs.2, hrs, hx₁, hx₂, hy₁, hy₂⟩,
    ⟨m₁, p₁, hm₁, he₁, hv₁, hav₁ _ hy₁, hav₁ _ hy₂⟩,
    ⟨m₂, p₂, hm₂, he₂, hv₂, hav₂ _ hx₁, hav₂ _ hx₂⟩⟩

private lemma mem_edges_of_two_blocks {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2}
    {n i : ℕ} {Hstar : Fin (17 * n) → Finset W} (hH : HasRedClusterHypotheses H c n Hstar)
    {t₁ t₂ t₃ : Fin (17 * n)} (ht₁ : (i - 2) * 17 ≤ t₁.1 ∧ t₁.1 < i * 17)
    (ht₂ : (i - 2) * 17 ≤ t₂.1 ∧ t₂.1 < i * 17) (ht₃ : (i - 2) * 17 ≤ t₃.1 ∧ t₃.1 < i * 17)
    {x y z : W} (hx : x ∈ Hstar t₁) (hy : y ∈ Hstar t₂) (hz : z ∈ Hstar t₃)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : ({x, y, z} : Finset W) ∈ H.edges :=
  hH.2.2.1 t₁ t₂ t₃ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    x hx y hy z hz hxy hxz hyz

private lemma red_or_red_of_not_hasConn22 {H : TauCeti.UniformHypergraph 3 W}
    {c : H.edges → Fin 2} {n i : ℕ} {Hstar : Fin (17 * n) → Finset W}
    (hH : HasRedClusterHypotheses H c n Hstar) {a b : Fin (17 * n)} (hab : a ≠ b)
    (ha : (i - 2) * 17 ≤ a.1 ∧ a.1 < i * 17) (hb : (i - 2) * 17 ≤ b.1 ∧ b.1 < i * 17)
    {x₁ x₂ y₁ y₂ : W} (hx₁ : x₁ ∈ Hstar a) (hx₂ : x₂ ∈ Hstar a) (hx₁₂ : x₁ ≠ x₂)
    (hy₁ : y₁ ∈ Hstar b) (hy₂ : y₂ ∈ Hstar b) (hy₁₂ : y₁ ≠ y₂) :
    ({x₁, x₂, y₁} : Finset W) ∈ (colorSubhypergraph H c 1).edges ∨
      ({y₁, y₂, x₁} : Finset W) ∈ (colorSubhypergraph H c 1).edges := by
  have he₁ := mem_edges_of_two_blocks hH ha ha hb hx₁ hx₂ hy₁ hx₁₂
    (hH.ne_of_mem hab hx₁ hy₁) (hH.ne_of_mem hab hx₂ hy₁)
  have he₂ := mem_edges_of_two_blocks hH hb hb ha hy₁ hy₂ hx₁ hy₁₂
    (hH.ne_of_mem hab.symm hy₁ hx₁) (hH.ne_of_mem hab.symm hy₂ hx₁)
  rcases edge_color_zero_or_one c he₁ with hb₁ | hr₁
  · exact (edge_color_zero_or_one c he₂).elim
      (fun hb₂ ↦ absurd (hasConn22_iff.mpr ⟨⟨x₁, x₂, y₁, y₂, hx₁, hx₂, hy₁, hy₂, hb₁, hb₂⟩⟩)
        (hH.2.2.2.1 a b hab (by omega) (by omega))) Or.inr
  · exact Or.inl hr₁

/-- Base step: whenever `HasRedClusterHypotheses H c n Hstar` holds and `2 ≤ n`, there exists a
quadruple `(u₁, u₂, w₁, w₂)` satisfying `PropertyQStrong H c n Hstar 1 u₁ u₂ w₁ w₂`. -/
theorem exists_propertyQStrong_one {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2}
    {n : ℕ} {Hstar : Fin (17 * n) → Finset W} (hH : HasRedClusterHypotheses H c n Hstar)
    (hn : 2 ≤ n) : ∃ u₁ u₂ w₁ w₂ : W, PropertyQStrong H c n Hstar 1 u₁ u₂ w₁ w₂ := by
  let r : Fin (17 * n) := ⟨0, by omega⟩; let s : Fin (17 * n) := ⟨1, by omega⟩
  have hrs : r ≠ s := fun h ↦ by have := congrArg Fin.val h; dsimp [r, s] at this; omega
  obtain ⟨fu, hfu_inj, hfu_mem⟩ :=
    exists_fin_inj_mem (T := Hstar r) (k := 2) (by have := hH.2.1 r; omega)
  obtain ⟨fw, hfw_inj, hfw_mem⟩ :=
    exists_fin_inj_mem (T := Hstar s) (k := 2) (by have := hH.2.1 s; omega)
  have hfu_seq : IsTightPathSeq (colorSubhypergraph H c 1) fu :=
    ⟨hfu_inj, fun i ↦ by have := i.2; omega⟩
  have hfw_seq : IsTightPathSeq (colorSubhypergraph H c 1) fw :=
    ⟨hfw_inj, fun i ↦ by have := i.2; omega⟩
  have hfu_verts : tightPathVertexSet fu ⊆ Hstar r :=
    fun _ hx ↦ let ⟨j, hj⟩ := mem_tightPathVertexSet_iff.mp hx; hj ▸ hfu_mem j
  have hfw_verts : tightPathVertexSet fw ⊆ Hstar s :=
    fun _ hx ↦ let ⟨j, hj⟩ := mem_tightPathVertexSet_iff.mp hx; hj ▸ hfw_mem j
  exact ⟨fu 0, fu 1, fw 0, fw 1, mk_propertyQStrong hH
    ⟨by dsimp [r]; omega, by dsimp [r]; omega⟩ ⟨by dsimp [s]; omega, by dsimp [s]; omega⟩ hrs
    (hfu_mem 0) (hfu_mem 1) (fun h ↦ absurd (hfu_inj h) (by decide))
    (hfw_mem 0) (hfw_mem 1) (fun h ↦ absurd (hfw_inj h) (by decide))
    le_rfl (isEndTuple_last_two (by decide) hfu_seq)
    (hfu_verts.trans (subset_blockUnion_of_lt Hstar (by dsimp [r]; omega)))
    (fun _ hy h ↦ disjoint_left.mp (hH.1 hrs) (hfu_verts h) hy)
    le_rfl (isEndTuple_last_two (by decide) hfw_seq)
    (hfw_verts.trans (subset_blockUnion_of_lt Hstar (by dsimp [s]; omega)))
    (fun _ hx h ↦ disjoint_left.mp (hH.1 hrs.symm) (hfw_verts h) hx)⟩

/-- Base step for literal `PropertyQ`: under `HasRedClusterHypotheses H c n Hstar` and `2 ≤ n`,
there exists a quadruple satisfying `PropertyQ H c n Hstar 1 u₁ u₂ w₁ w₂`. -/
theorem exists_propertyQ_one {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2}
    {n : ℕ} {Hstar : Fin (17 * n) → Finset W} (hH : HasRedClusterHypotheses H c n Hstar)
    (hn : 2 ≤ n) : ∃ u₁ u₂ w₁ w₂ : W, PropertyQ H c n Hstar 1 u₁ u₂ w₁ w₂ :=
  let ⟨u₁, u₂, w₁, w₂, hQS⟩ := exists_propertyQStrong_one hH hn
  ⟨u₁, u₂, w₁, w₂, hQS.propertyQ⟩

private lemma extend_blue_pair_clusters {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2}
    {n i m : ℕ} {Hstar : Fin (17 * n) → Finset W} (hH : HasRedClusterHypotheses H c n Hstar)
    (hi₁ : 1 < i) {p : Fin m → W} {a b : W} {s₀ t₁ t₂ : Fin (17 * n)}
    (hm : i ≤ m) (hend : IsEndTuple (colorSubhypergraph H c 1) p a b)
    (hp_verts : tightPathVertexSet p ⊆ blockUnion Hstar (i - 1))
    (hs₀ : (i - 2) * 17 ≤ s₀.1 ∧ s₀.1 < (i - 1) * 17) (hb : b ∈ Hstar s₀)
    (ht₁ : (i - 1) * 17 ≤ t₁.1 ∧ t₁.1 < i * 17) (ht₂ : (i - 1) * 17 ≤ t₂.1 ∧ t₂.1 < i * 17)
    (ht₁₂ : t₁ ≠ t₂) {x₁ x₂ y₁ y₂ : W} (hx₁ : x₁ ∈ Hstar t₁) (hx₂ : x₂ ∈ Hstar t₁) (hx₁₂ : x₁ ≠ x₂)
    (hy₁ : y₁ ∈ Hstar t₂) (hy₂ : y₂ ∈ Hstar t₂) (hy₁₂ : y₁ ≠ y₂)
    (habx₁ : ({a, b, x₁} : Finset W) ∈ (colorSubhypergraph H c 1).edges)
    (haby₁ : ({a, b, y₁} : Finset W) ∈ (colorSubhypergraph H c 1).edges)
    (hbx : ({b, x₁, x₂} : Finset W) ∈ (colorSubhypergraph H c 0).edges)
    (hby : ({b, y₁, y₂} : Finset W) ∈ (colorSubhypergraph H c 0).edges) :
    ∃ (t : Fin (17 * n)) (z₁ z₂ : W) (m' : ℕ) (q : Fin m' → W),
      (t = t₁ ∨ t = t₂) ∧ z₁ ≠ z₂ ∧ z₁ ∈ Hstar t ∧ z₂ ∈ Hstar t ∧ i + 1 ≤ m' ∧
      IsEndTuple (colorSubhypergraph H c 1) q z₁ z₂ ∧
      tightPathVertexSet q ⊆ blockUnion Hstar (i - 1) ∪ Hstar t₁ ∪ Hstar t₂ := by
  have hs₀t₁ : s₀ ≠ t₁ := fun h ↦ by have := congrArg Fin.val h; omega
  have hs₀t₂ : s₀ ≠ t₂ := fun h ↦ by have := congrArg Fin.val h; omega
  have hbxy_edge := mem_edges_of_two_blocks hH ⟨hs₀.1, by omega⟩ ⟨by omega, ht₁.2⟩ ⟨by omega, ht₂.2⟩
    hb hx₁ hy₁ (hH.ne_of_mem hs₀t₁ hb hx₁) (hH.ne_of_mem hs₀t₂ hb hy₁) (hH.ne_of_mem ht₁₂ hx₁ hy₁)
  have hbxy_red : ({b, x₁, y₁} : Finset W) ∈ (colorSubhypergraph H c 1).edges :=
    (edge_color_zero_or_one c hbxy_edge).elim (fun hbxy_blue ↦ absurd
      (hasConn212_iff.mpr ⟨⟨x₁, x₂, b, y₁, y₂, hx₁, hx₂, hb, hy₁, hy₂,
        triple_rot b x₁ x₂ ▸ hbx, triple_swap₁₂ b x₁ y₁ ▸ hbxy_blue, hby⟩⟩)
      (hH.2.2.2.2 t₁ t₂ s₀ ht₁₂ hs₀t₁.symm hs₀t₂.symm (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega))) id
  have hnot_p : ∀ {t : Fin (17 * n)}, (i - 1) * 17 ≤ t.1 → ∀ z ∈ Hstar t,
      z ∉ tightPathVertexSet p :=
    fun ht z hz hpz ↦ notMem_blockUnion_of_ge hH.1 ht hz (hp_verts hpz)
  rcases red_or_red_of_not_hasConn22 hH ht₁₂ ⟨by omega, ht₁.2⟩ ⟨by omega, ht₂.2⟩
      hx₁ hx₂ hx₁₂ hy₁ hy₂ hy₁₂ with hxy_red | hyx_red
  · obtain ⟨q, _, hqv, hqend⟩ := hend.append₃ (hnot_p ht₂.1 y₁ hy₁) (hnot_p ht₁.1 x₁ hx₁)
      (hnot_p ht₁.1 x₂ hx₂) (hH.ne_of_mem ht₁₂.symm hy₁ hx₁) (hH.ne_of_mem ht₁₂.symm hy₁ hx₂)
      hx₁₂ haby₁ (triple_swap₂₃ b x₁ y₁ ▸ hbxy_red) ((triple_rot y₁ x₁ x₂).symm ▸ hxy_red)
    refine ⟨t₁, x₁, x₂, m + 3, q, Or.inl rfl, hx₁₂, hx₁, hx₂, by omega, hqend, ?_⟩
    rw [hqv]; intro v hv; simp only [mem_insert] at hv; rcases hv with rfl | rfl | rfl | hvp
    exacts [mem_union_left _ (mem_union_right _ hx₂), mem_union_left _ (mem_union_right _ hx₁),
      mem_union_right _ hy₁, mem_union_left _ (mem_union_left _ (hp_verts hvp))]
  · obtain ⟨q, _, hqv, hqend⟩ := hend.append₃ (hnot_p ht₁.1 x₁ hx₁) (hnot_p ht₂.1 y₁ hy₁)
      (hnot_p ht₂.1 y₂ hy₂) (hH.ne_of_mem ht₁₂ hx₁ hy₁) (hH.ne_of_mem ht₁₂ hx₁ hy₂)
      hy₁₂ habx₁ hbxy_red ((triple_rot x₁ y₁ y₂).symm ▸ hyx_red)
    refine ⟨t₂, y₁, y₂, m + 3, q, Or.inr rfl, hy₁₂, hy₁, hy₂, by omega, hqend, ?_⟩
    rw [hqv]; intro v hv; simp only [mem_insert] at hv; rcases hv with rfl | rfl | rfl | hvp
    exacts [mem_union_right _ hy₂, mem_union_right _ hy₁,
      mem_union_left _ (mem_union_right _ hx₁), mem_union_left _ (mem_union_left _ (hp_verts hvp))]

private lemma extend_from_five_clusters {H : TauCeti.UniformHypergraph 3 W}
    {c : H.edges → Fin 2} {n i m : ℕ} {Hstar : Fin (17 * n) → Finset W}
    (hH : HasRedClusterHypotheses H c n Hstar) (hi₁ : 1 < i) {p : Fin m → W} {a b : W}
    {s₀ : Fin (17 * n)} (hm : i ≤ m) (hend : IsEndTuple (colorSubhypergraph H c 1) p a b)
    (hp_verts : tightPathVertexSet p ⊆ blockUnion Hstar (i - 1))
    (hs₀ : (i - 2) * 17 ≤ s₀.1 ∧ s₀.1 < (i - 1) * 17) (hb : b ∈ Hstar s₀)
    {c_idx : Fin 5 → Fin (17 * n)} (hc_inj : Function.Injective c_idx)
    (hc_range : ∀ j : Fin 5, (i - 1) * 17 ≤ (c_idx j).1 ∧ (c_idx j).1 < i * 17)
    {X : Fin 5 → Finset W} (hX_sub : ∀ j : Fin 5, X j ⊆ Hstar (c_idx j))
    (hX_card : ∀ j : Fin 5, 2 ≤ #(X j))
    (hX_red : ∀ j : Fin 5, ∀ x ∈ X j, ({a, b, x} : Finset W) ∈ (colorSubhypergraph H c 1).edges) :
    ∃ x₁ x₂ y₁ y₂ : W, PropertyQStrong H c n Hstar i x₁ x₂ y₁ y₂ := by
  classical
  have hex_pair : ∀ j : Fin 5, ∃ v₁ v₂ : W, v₁ ≠ v₂ ∧ v₁ ∈ X j ∧ v₂ ∈ X j := fun j ↦
    let ⟨f, hfinj, hfmem⟩ := exists_fin_inj_mem (hX_card j)
    ⟨f 0, f 1, fun h ↦ absurd (hfinj h) (by decide), hfmem 0, hfmem 1⟩
  choose v₁ v₂ hv_ne hv₁_mem hv₂_mem using hex_pair
  have hv₁_cl : ∀ j : Fin 5, v₁ j ∈ Hstar (c_idx j) := fun j ↦ hX_sub j (hv₁_mem j)
  have hv₂_cl : ∀ j : Fin 5, v₂ j ∈ Hstar (c_idx j) := fun j ↦ hX_sub j (hv₂_mem j)
  have hbv_edge : ∀ j : Fin 5, ({b, v₁ j, v₂ j} : Finset W) ∈ H.edges := fun j ↦ by
    have hst : s₀ ≠ c_idx j := fun h ↦ by have := congrArg Fin.val h; have := hc_range j; omega
    exact mem_edges_of_two_blocks hH ⟨hs₀.1, by omega⟩
      ⟨by have := hc_range j; omega, (hc_range j).2⟩
      ⟨by have := hc_range j; omega, (hc_range j).2⟩ hb (hv₁_cl j) (hv₂_cl j)
      (hH.ne_of_mem hst hb (hv₁_cl j)) (hH.ne_of_mem hst hb (hv₂_cl j)) (hv_ne j)
  let R5 := (univ : Finset (Fin 5)).filter
    (fun j ↦ ({b, v₁ j, v₂ j} : Finset W) ∈ (colorSubhypergraph H c 1).edges)
  let B5 := (univ : Finset (Fin 5)).filter
    (fun j ↦ ({b, v₁ j, v₂ j} : Finset W) ∈ (colorSubhypergraph H c 0).edges)
  have h5_sum : 5 ≤ #R5 + #B5 := by
    have hsum : #(univ : Finset (Fin 5)) ≤ #R5 + #B5 :=
      card_le_card_filter_add_card_filter (univ : Finset (Fin 5))
        (fun j ↦ ({b, v₁ j, v₂ j} : Finset W) ∈ (colorSubhypergraph H c 1).edges)
        (fun j ↦ ({b, v₁ j, v₂ j} : Finset W) ∈ (colorSubhypergraph H c 0).edges)
        (fun j _ ↦ (edge_color_zero_or_one c (hbv_edge j)).symm)
    have hcard5 : #(univ : Finset (Fin 5)) = 5 := by simp
    omega
  by_cases hR2 : 2 ≤ #R5
  · obtain ⟨g, hginj, hgmem⟩ := exists_fin_inj_mem hR2
    let j₁ := g 0; let j₂ := g 1
    have hcj₁₂ : c_idx j₁ ≠ c_idx j₂ := fun h ↦ absurd (hginj (hc_inj h)) (by decide)
    have hnot_p : ∀ {j : Fin 5} {z : W}, z ∈ Hstar (c_idx j) → z ∉ tightPathVertexSet p :=
      fun {j} _ hz hpz ↦ notMem_blockUnion_of_ge hH.1 (hc_range j).1 hz (hp_verts hpz)
    obtain ⟨q₁, _, hq₁v, hq₁end⟩ := hend.append₂ (hnot_p (hv₁_cl j₁)) (hnot_p (hv₂_cl j₁))
      (hv_ne j₁) (hX_red j₁ _ (hv₁_mem j₁)) (mem_filter.mp (hgmem 0)).2
    obtain ⟨q₂, _, hq₂v, hq₂end⟩ := hend.append₂ (hnot_p (hv₁_cl j₂)) (hnot_p (hv₂_cl j₂))
      (hv_ne j₂) (hX_red j₂ _ (hv₁_mem j₂)) (mem_filter.mp (hgmem 1)).2
    have hsub_two : ∀ {j : Fin 5} {S : Finset W},
        S = insert (v₂ j) (insert (v₁ j) (tightPathVertexSet p)) →
        S ⊆ blockUnion Hstar (i - 1) ∪ Hstar (c_idx j) := by
      rintro j _ rfl w hw; simp only [mem_insert] at hw; rcases hw with rfl | rfl | hwp
      exacts [mem_union_right _ (hv₂_cl j), mem_union_right _ (hv₁_cl j),
        mem_union_left _ (hp_verts hwp)]
    exact ⟨v₁ j₁, v₂ j₁, v₁ j₂, v₂ j₂, mk_propertyQStrong hH (hc_range j₁) (hc_range j₂) hcj₁₂
      (hv₁_cl j₁) (hv₂_cl j₁) (hv_ne j₁) (hv₁_cl j₂) (hv₂_cl j₂) (hv_ne j₂) (by omega) hq₁end
      ((hsub_two hq₁v).trans (union_subset (blockUnion_mono Hstar (by omega))
        (subset_blockUnion_of_lt Hstar (hc_range j₁).2)))
      (fun y hy hmem ↦ (mem_union.mp (hsub_two hq₁v hmem)).elim
        (notMem_blockUnion_of_ge hH.1 (hc_range j₂).1 hy)
        (fun h1 ↦ disjoint_left.mp (hH.1 hcj₁₂) h1 hy))
      (by omega) hq₂end
      ((hsub_two hq₂v).trans (union_subset (blockUnion_mono Hstar (by omega))
        (subset_blockUnion_of_lt Hstar (hc_range j₂).2)))
      (fun x hx hmem ↦ (mem_union.mp (hsub_two hq₂v hmem)).elim
        (notMem_blockUnion_of_ge hH.1 (hc_range j₁).1 hx)
        (fun h2 ↦ disjoint_left.mp (hH.1 hcj₁₂.symm) h2 hx))⟩
  · obtain ⟨g, hginj, hgmem⟩ := exists_fin_inj_mem (k := 4) (T := B5) (by omega)
    have hg_blue : ∀ r : Fin 4,
        ({b, v₁ (g r), v₂ (g r)} : Finset W) ∈ (colorSubhypergraph H c 0).edges :=
      fun r ↦ (mem_filter.mp (hgmem r)).2
    have hcg_ne : ∀ r₁ r₂ : Fin 4, r₁ ≠ r₂ → c_idx (g r₁) ≠ c_idx (g r₂) :=
      fun r₁ r₂ hne hEq ↦ hne (hginj (hc_inj hEq))
    obtain ⟨tA, x₁, x₂, mA, qA, htA, hx₁₂, hx₁, hx₂, hmA, hqA_end, hqA_sub⟩ :=
      extend_blue_pair_clusters hH hi₁ hm hend hp_verts hs₀ hb (hc_range (g 0)) (hc_range (g 1))
        (hcg_ne 0 1 (by decide)) (hv₁_cl (g 0)) (hv₂_cl (g 0)) (hv_ne (g 0)) (hv₁_cl (g 1))
        (hv₂_cl (g 1)) (hv_ne (g 1)) (hX_red (g 0) _ (hv₁_mem (g 0)))
        (hX_red (g 1) _ (hv₁_mem (g 1))) (hg_blue 0) (hg_blue 1)
    obtain ⟨tB, y₁, y₂, mB, qB, htB, hy₁₂, hy₁, hy₂, hmB, hqB_end, hqB_sub⟩ :=
      extend_blue_pair_clusters hH hi₁ hm hend hp_verts hs₀ hb (hc_range (g 2)) (hc_range (g 3))
        (hcg_ne 2 3 (by decide)) (hv₁_cl (g 2)) (hv₂_cl (g 2)) (hv_ne (g 2)) (hv₁_cl (g 3))
        (hv₂_cl (g 3)) (hv_ne (g 3)) (hX_red (g 2) _ (hv₁_mem (g 2)))
        (hX_red (g 3) _ (hv₁_mem (g 3))) (hg_blue 2) (hg_blue 3)
    have htAB : tA ≠ tB := by
      rcases htA with rfl | rfl <;> rcases htB with rfl | rfl
      exacts [hcg_ne 0 2 (by decide), hcg_ne 0 3 (by decide),
        hcg_ne 1 2 (by decide), hcg_ne 1 3 (by decide)]
    have htA_range : (i - 1) * 17 ≤ tA.1 ∧ tA.1 < i * 17 := by
      rcases htA with rfl | rfl <;> [exact hc_range (g 0); exact hc_range (g 1)]
    have htB_range : (i - 1) * 17 ≤ tB.1 ∧ tB.1 < i * 17 := by
      rcases htB with rfl | rfl <;> [exact hc_range (g 2); exact hc_range (g 3)]
    have havoid_union : ∀ {t₀ u v : Fin (17 * n)} {S : Finset W},
        (i - 1) * 17 ≤ t₀.1 → u ≠ t₀ → v ≠ t₀ →
        S ⊆ blockUnion Hstar (i - 1) ∪ Hstar u ∪ Hstar v → ∀ z ∈ Hstar t₀, z ∉ S :=
      fun ht₀ hu hv hS z hz hzS ↦ (mem_union.mp (hS hzS)).elim
        (fun hl ↦ (mem_union.mp hl).elim (notMem_blockUnion_of_ge hH.1 ht₀ hz)
          (fun hclu ↦ disjoint_left.mp (hH.1 hu) hclu hz))
        (fun hclv ↦ disjoint_left.mp (hH.1 hv) hclv hz)
    have h0B : c_idx (g 0) ≠ tB := by
      rcases htB with rfl | rfl <;> [exact hcg_ne 0 2 (by decide); exact hcg_ne 0 3 (by decide)]
    have h1B : c_idx (g 1) ≠ tB := by
      rcases htB with rfl | rfl <;> [exact hcg_ne 1 2 (by decide); exact hcg_ne 1 3 (by decide)]
    have h2A : c_idx (g 2) ≠ tA := by
      rcases htA with rfl | rfl <;> [exact hcg_ne 2 0 (by decide); exact hcg_ne 2 1 (by decide)]
    have h3A : c_idx (g 3) ≠ tA := by
      rcases htA with rfl | rfl <;> [exact hcg_ne 3 0 (by decide); exact hcg_ne 3 1 (by decide)]
    exact ⟨x₁, x₂, y₁, y₂, mk_propertyQStrong hH htA_range htB_range htAB
      hx₁ hx₂ hx₁₂ hy₁ hy₂ hy₁₂ hmA hqA_end
      (hqA_sub.trans (union_subset (union_subset (blockUnion_mono Hstar (by omega))
        (subset_blockUnion_of_lt Hstar (hc_range (g 0)).2))
        (subset_blockUnion_of_lt Hstar (hc_range (g 1)).2)))
      (havoid_union htB_range.1 h0B h1B hqA_sub) hmB hqB_end
      (hqB_sub.trans (union_subset (union_subset (blockUnion_mono Hstar (by omega))
        (subset_blockUnion_of_lt Hstar (hc_range (g 2)).2))
        (subset_blockUnion_of_lt Hstar (hc_range (g 3)).2)))
      (havoid_union htA_range.1 h2A h3A hqB_sub)⟩

private lemma extend_from_nine_blue_clusters
    {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2} {n i m₁ m₂ : ℕ}
    {Hstar : Fin (17 * n) → Finset W} (hH : HasRedClusterHypotheses H c n Hstar) (hi₁ : 1 < i)
    {r s : Fin (17 * n)} (hr : (i - 2) * 17 ≤ r.1 ∧ r.1 < (i - 1) * 17)
    (hs : (i - 2) * 17 ≤ s.1 ∧ s.1 < (i - 1) * 17) (hrs : r ≠ s)
    {u₁ u₂ w₁ w₂ : W} (hu₁ : u₁ ∈ Hstar r) (hu₂ : u₂ ∈ Hstar r) (hu₁₂ : u₁ ≠ u₂)
    (hw₁ : w₁ ∈ Hstar s) (hw₂ : w₂ ∈ Hstar s) (hw₁₂ : w₁ ≠ w₂)
    {p₁ : Fin m₁ → W} (hm₁ : i ≤ m₁) (hp₁_end : IsEndTuple (colorSubhypergraph H c 1) p₁ u₁ u₂)
    (hp₁_verts : tightPathVertexSet p₁ ⊆ blockUnion Hstar (i - 1))
    {p₂ : Fin m₂ → W} (hm₂ : i ≤ m₂) (hp₂_end : IsEndTuple (colorSubhypergraph H c 1) p₂ w₁ w₂)
    (hp₂_verts : tightPathVertexSet p₂ ⊆ blockUnion Hstar (i - 1))
    {d : Fin 9 → Fin (17 * n)} (hd_inj : Function.Injective d)
    (hd_range : ∀ j : Fin 9, (i - 1) * 17 ≤ (d j).1 ∧ (d j).1 < i * 17)
    {Y : Fin 9 → Finset W} (hY_sub : ∀ j : Fin 9, Y j ⊆ Hstar (d j))
    (hY_card : ∀ j : Fin 9, 3 ≤ #(Y j))
    (hY_blue : ∀ j : Fin 9, ∀ x ∈ Y j,
      ({u₂, w₂, x} : Finset W) ∈ (colorSubhypergraph H c 0).edges) :
    ∃ x₁ x₂ y₁ y₂ : W, PropertyQStrong H c n Hstar i x₁ x₂ y₁ y₂ := by
  classical
  have hY_wu_or_uu : ∀ j : Fin 9, ∀ x ∈ Y j,
      ({w₁, w₂, x} : Finset W) ∈ (colorSubhypergraph H c 1).edges ∨
        ({u₁, u₂, x} : Finset W) ∈ (colorSubhypergraph H c 1).edges := by
    intro j x hx; have hdj := hd_range j; have hxd : x ∈ Hstar (d j) := hY_sub j hx
    have hrd : r ≠ d j := fun h ↦ by have := congrArg Fin.val h; omega
    have hsd : s ≠ d j := fun h ↦ by have := congrArg Fin.val h; omega
    have he_w := mem_edges_of_two_blocks hH ⟨hs.1, by omega⟩ ⟨hs.1, by omega⟩
      ⟨by omega, hdj.2⟩ hw₁ hw₂ hxd hw₁₂ (hH.ne_of_mem hsd hw₁ hxd) (hH.ne_of_mem hsd hw₂ hxd)
    have he_u := mem_edges_of_two_blocks hH ⟨hr.1, by omega⟩ ⟨hr.1, by omega⟩
      ⟨by omega, hdj.2⟩ hu₁ hu₂ hxd hu₁₂ (hH.ne_of_mem hrd hu₁ hxd) (hH.ne_of_mem hrd hu₂ hxd)
    rcases edge_color_zero_or_one c he_w with hbw | hrw
    · rcases edge_color_zero_or_one c he_u with hbu | hru
      · exfalso; rw [triple_swap₁₂] at hbu; rw [triple_rev] at hbw
        have h2 := triple_swap₂₃ u₂ w₂ x ▸ hY_blue j x hx
        exact hH.2.2.2.2 r s (d j) hrs hrd hsd
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (hasConn212_iff.mpr ⟨⟨u₂, u₁, x, w₂, w₁, hu₂, hu₁, hxd, hw₂, hw₁, hbu, h2, hbw⟩⟩)
      · exact Or.inr hru
    · exact Or.inl hrw
  let YW : Fin 9 → Finset W := fun j ↦
    (Y j).filter (fun x ↦ ({w₁, w₂, x} : Finset W) ∈ (colorSubhypergraph H c 1).edges)
  let YU : Fin 9 → Finset W := fun j ↦
    (Y j).filter (fun x ↦ ({u₁, u₂, x} : Finset W) ∈ (colorSubhypergraph H c 1).edges)
  have hYW_or_YU : ∀ j : Fin 9, 2 ≤ #(YW j) ∨ 2 ≤ #(YU j) := fun j ↦ by
    have hsum : #(Y j) ≤ #(YW j) + #(YU j) := card_le_card_filter_add_card_filter (Y j)
      (fun x ↦ ({w₁, w₂, x} : Finset W) ∈ (colorSubhypergraph H c 1).edges)
      (fun x ↦ ({u₁, u₂, x} : Finset W) ∈ (colorSubhypergraph H c 1).edges) (hY_wu_or_uu j)
    have h3 := hY_card j; omega
  let JW := (univ : Finset (Fin 9)).filter (fun j ↦ 2 ≤ #(YW j))
  let JU := (univ : Finset (Fin 9)).filter (fun j ↦ 2 ≤ #(YU j))
  have h9_sum : 9 ≤ #JW + #JU := by
    have hsum : #(univ : Finset (Fin 9)) ≤ #JW + #JU :=
      card_le_card_filter_add_card_filter (univ : Finset (Fin 9))
        (fun j ↦ 2 ≤ #(YW j)) (fun j ↦ 2 ≤ #(YU j)) (fun j _ ↦ hYW_or_YU j)
    have hcard9 : #(univ : Finset (Fin 9)) = 9 := by simp
    omega
  by_cases hJW5 : 5 ≤ #JW
  · obtain ⟨g5, hg5_inj, hg5_mem⟩ := exists_fin_inj_mem hJW5
    exact extend_from_five_clusters hH hi₁ hm₂ hp₂_end hp₂_verts hs hw₂
      (hd_inj.comp hg5_inj) (fun j ↦ hd_range (g5 j))
      (fun j ↦ (filter_subset _ _).trans (hY_sub (g5 j)))
      (fun j ↦ (mem_filter.mp (hg5_mem j)).2) (fun _ _ hx ↦ (mem_filter.mp hx).2)
  · obtain ⟨g5, hg5_inj, hg5_mem⟩ := exists_fin_inj_mem (k := 5) (T := JU) (by omega)
    exact extend_from_five_clusters hH hi₁ hm₁ hp₁_end hp₁_verts hr hu₂
      (hd_inj.comp hg5_inj) (fun j ↦ hd_range (g5 j))
      (fun j ↦ (filter_subset _ _).trans (hY_sub (g5 j)))
      (fun j ↦ (mem_filter.mp (hg5_mem j)).2) (fun _ _ hx ↦ (mem_filter.mp hx).2)

private lemma exists_propertyQStrong_succ_of_red_u₁u₂w₂
    {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2} {n i : ℕ}
    {Hstar : Fin (17 * n) → Finset W} {u₁ u₂ w₁ w₂ : W}
    (hH : HasRedClusterHypotheses H c n Hstar) (hi₁ : 1 < i) (hi₂ : i ≤ n - 1)
    (hQS : PropertyQStrong H c n Hstar (i - 1) u₁ u₂ w₁ w₂)
    (hred : ({u₁, u₂, w₂} : Finset W) ∈ (colorSubhypergraph H c 1).edges) :
    ∃ x₁ x₂ y₁ y₂ : W, PropertyQStrong H c n Hstar i x₁ x₂ y₁ y₂ := by
  classical
  rcases hQS with ⟨hu₁₂, _, _, _, hu₂w₂, hw₁₂,
    ⟨r, s, hr₁, hr₂, hs₁, hs₂, hrs, hu₁, hu₂, hw₁, hw₂⟩,
    ⟨m₁, p₁, hm₁, hp₁_end, hp₁_verts, _, hw₂_not_p₁⟩, ⟨m₂, p₂, hm₂, hp₂_end, hp₂_verts, _, _⟩⟩
  rw [(by omega : i - 1 - 1 = i - 2)] at hr₁ hs₁
  obtain ⟨p₁', _, hp₁'_verts, hp₁'_end⟩ := hp₁_end.append hw₂_not_p₁ hred
  have hp₁'_block : tightPathVertexSet p₁' ⊆ blockUnion Hstar (i - 1) :=
    hp₁'_verts ▸ insert_subset (subset_blockUnion_of_lt Hstar hs₂ hw₂) hp₁_verts
  let cl : Fin 17 → Fin (17 * n) := fun a ↦ ⟨(i - 1) * 17 + a.1, by omega⟩
  have hcl_inj : Function.Injective cl := fun a₁ a₂ hEq ↦ by
    have := congrArg Fin.val hEq; dsimp [cl] at this; exact Fin.ext (by omega)
  have hcl_range : ∀ a : Fin 17, (i - 1) * 17 ≤ (cl a).1 ∧ (cl a).1 < i * 17 :=
    fun a ↦ ⟨by dsimp [cl]; omega, by dsimp [cl]; omega⟩
  let Rcl : Fin 17 → Finset W := fun a ↦
    (Hstar (cl a)).filter (fun x ↦ ({u₂, w₂, x} : Finset W) ∈ (colorSubhypergraph H c 1).edges)
  let Bcl : Fin 17 → Finset W := fun a ↦
    (Hstar (cl a)).filter (fun x ↦ ({u₂, w₂, x} : Finset W) ∈ (colorSubhypergraph H c 0).edges)
  have hRB_three : ∀ a : Fin 17, 3 ≤ #(Rcl a) ∨ 3 ≤ #(Bcl a) := fun a ↦ by
    have hr_cl : r ≠ cl a := fun h ↦ by have := congrArg Fin.val h; have := (hcl_range a).1; omega
    have hs_cl : s ≠ cl a := fun h ↦ by have := congrArg Fin.val h; have := (hcl_range a).1; omega
    have hcard : #(Hstar (cl a)) ≤ #(Rcl a) + #(Bcl a) :=
      card_le_card_filter_add_card_filter (Hstar (cl a))
        (fun x ↦ ({u₂, w₂, x} : Finset W) ∈ (colorSubhypergraph H c 1).edges)
        (fun x ↦ ({u₂, w₂, x} : Finset W) ∈ (colorSubhypergraph H c 0).edges) fun x hx ↦
          (edge_color_zero_or_one c (mem_edges_of_two_blocks hH ⟨hr₁, by omega⟩ ⟨hs₁, by omega⟩
            ⟨by have := (hcl_range a).1; omega, (hcl_range a).2⟩ hu₂ hw₂ hx hu₂w₂
            (hH.ne_of_mem hr_cl hu₂ hx) (hH.ne_of_mem hs_cl hw₂ hx))).symm
    have h5 := hH.2.1 (cl a); omega
  let A_red := (univ : Finset (Fin 17)).filter (fun a ↦ 3 ≤ #(Rcl a))
  let A_blue := (univ : Finset (Fin 17)).filter (fun a ↦ 3 ≤ #(Bcl a))
  have h17_sum : 17 ≤ #A_red + #A_blue := by
    have hsum : #(univ : Finset (Fin 17)) ≤ #A_red + #A_blue :=
      card_le_card_filter_add_card_filter (univ : Finset (Fin 17))
        (fun a ↦ 3 ≤ #(Rcl a)) (fun a ↦ 3 ≤ #(Bcl a)) (fun a _ ↦ hRB_three a)
    have hcard17 : #(univ : Finset (Fin 17)) = 17 := by simp
    omega
  by_cases hCase1 : 9 ≤ #A_red
  · obtain ⟨f, hfinj, hfmem⟩ := exists_fin_inj_mem (k := 5) (T := A_red) (by omega)
    exact extend_from_five_clusters hH hi₁ (by omega : i ≤ m₁ + 1) hp₁'_end hp₁'_block
      ⟨hs₁, hs₂⟩ hw₂ (hcl_inj.comp hfinj) (fun j ↦ hcl_range (f j))
      (fun _ ↦ filter_subset _ _) (fun j ↦ le_trans (by decide) (mem_filter.mp (hfmem j)).2)
      (fun _ _ hx ↦ (mem_filter.mp hx).2)
  · obtain ⟨f9, hf9_inj, hf9_mem⟩ := exists_fin_inj_mem (k := 9) (T := A_blue) (by omega)
    exact extend_from_nine_blue_clusters hH hi₁ ⟨hr₁, hr₂⟩ ⟨hs₁, hs₂⟩ hrs
      hu₁ hu₂ hu₁₂ hw₁ hw₂ hw₁₂ (by omega) hp₁_end hp₁_verts (by omega) hp₂_end hp₂_verts
      (hcl_inj.comp hf9_inj) (fun j ↦ hcl_range (f9 j))
      (fun _ ↦ filter_subset _ _) (fun j ↦ (mem_filter.mp (hf9_mem j)).2)
      (fun _ _ hx ↦ (mem_filter.mp hx).2)

/-- Strengthened inductive step: for `1 < i ≤ n - 1`, any quadruple satisfying
`PropertyQStrong H c n Hstar (i - 1) u₁ u₂ w₁ w₂` yields one satisfying `PropertyQStrong` at `i`. -/
theorem exists_propertyQStrong_succ {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2}
    {n i : ℕ} {Hstar : Fin (17 * n) → Finset W} {u₁ u₂ w₁ w₂ : W}
    (hH : HasRedClusterHypotheses H c n Hstar) (hi₁ : 1 < i) (hi₂ : i ≤ n - 1)
    (hQS : PropertyQStrong H c n Hstar (i - 1) u₁ u₂ w₁ w₂) :
    ∃ x₁ x₂ y₁ y₂ : W, PropertyQStrong H c n Hstar i x₁ x₂ y₁ y₂ := by
  rcases hQS with ⟨hu₁₂, h2, h3, h4, h5, hw₁₂,
    ⟨r, s, hr₁, hr₂, hs₁, hs₂, hrs, hu₁, hu₂, hw₁, hw₂⟩, hp₁, hp₂⟩
  have hQS' : PropertyQStrong H c n Hstar (i - 1) u₁ u₂ w₁ w₂ :=
    ⟨hu₁₂, h2, h3, h4, h5, hw₁₂, ⟨r, s, hr₁, hr₂, hs₁, hs₂, hrs, hu₁, hu₂, hw₁, hw₂⟩, hp₁, hp₂⟩
  rcases red_or_red_of_not_hasConn22 hH hrs ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      hu₂ hu₁ hu₁₂.symm hw₂ hw₁ hw₁₂.symm with hred_u | hred_w
  · rw [triple_swap₁₂] at hred_u
    exact exists_propertyQStrong_succ_of_red_u₁u₂w₂ hH hi₁ hi₂ hQS' hred_u
  · rw [triple_swap₁₂] at hred_w
    exact exists_propertyQStrong_succ_of_red_u₁u₂w₂ hH hi₁ hi₂ hQS'.symm hred_w

/-- Induction across all block levels `1 ≤ i ≤ n - 1` for `PropertyQStrong`. -/
theorem exists_propertyQStrong_all {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2}
    {n i : ℕ} {Hstar : Fin (17 * n) → Finset W} (hH : HasRedClusterHypotheses H c n Hstar)
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ n - 1) :
    ∃ u₁ u₂ w₁ w₂ : W, PropertyQStrong H c n Hstar i u₁ u₂ w₁ w₂ := by
  induction i with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; exact exists_propertyQStrong_one hH (by omega)
    · obtain ⟨u₁, u₂, w₁, w₂, hQSk⟩ := ih (by omega) (by omega)
      exact exists_propertyQStrong_succ hH (by omega) hi₂ hQSk

/-- For every `1 ≤ i ≤ n - 1`, `HasRedClusterHypotheses H c n Hstar` yields `PropertyQ` at `i`. -/
theorem exists_propertyQ_all {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2}
    {n i : ℕ} {Hstar : Fin (17 * n) → Finset W} (hH : HasRedClusterHypotheses H c n Hstar)
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ n - 1) :
    ∃ u₁ u₂ w₁ w₂ : W, PropertyQ H c n Hstar i u₁ u₂ w₁ w₂ := by
  obtain ⟨u₁, u₂, w₁, w₂, hQS⟩ := exists_propertyQStrong_all hH hi₁ hi₂
  exact ⟨u₁, u₂, w₁, w₂, hQS.propertyQ⟩

/-- Inductive step for literal `PropertyQ`: assuming `HasRedClusterHypotheses H c n Hstar`,
`1 < i ≤ n - 1`, and `PropertyQ H c n Hstar (i - 1) u₁ u₂ w₁ w₂`, there exists `(x₁, x₂, y₁, y₂)`
satisfying `PropertyQ H c n Hstar i x₁ x₂ y₁ y₂`. -/
theorem fact_inductionStep {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2}
    {n i : ℕ} {Hstar : Fin (17 * n) → Finset W} {u₁ u₂ w₁ w₂ : W}
    (hH : HasRedClusterHypotheses H c n Hstar) (hi₁ : 1 < i) (hi₂ : i ≤ n - 1)
    (hQ : PropertyQ H c n Hstar (i - 1) u₁ u₂ w₁ w₂) :
    ∃ x₁ x₂ y₁ y₂ : W, PropertyQ H c n Hstar i x₁ x₂ y₁ y₂ := by
  rcases hQ with ⟨h1, h2, h3, h4, h5, h6, hcl, ⟨m₁, p₁, hm₁, he₁, hv₁⟩, ⟨m₂, p₂, hm₂, he₂, hv₂⟩⟩
  by_cases hdisj :
      (w₁ ∉ tightPathVertexSet p₁ ∧ w₂ ∉ tightPathVertexSet p₁) ∧
      (u₁ ∉ tightPathVertexSet p₂ ∧ u₂ ∉ tightPathVertexSet p₂)
  · obtain ⟨x₁, x₂, y₁, y₂, hQSi⟩ := exists_propertyQStrong_succ hH hi₁ hi₂
      ⟨h1, h2, h3, h4, h5, h6, hcl, ⟨m₁, p₁, hm₁, he₁, hv₁, hdisj.1.1, hdisj.1.2⟩,
        ⟨m₂, p₂, hm₂, he₂, hv₂, hdisj.2.1, hdisj.2.2⟩⟩
    exact ⟨x₁, x₂, y₁, y₂, hQSi.propertyQ⟩
  · exact exists_propertyQ_all hH (by omega) hi₂

private lemma isEmbed_tightPath_castLE {n m : ℕ} (hnm : n ≤ m) :
    IsEmbed (tightPath 3 n) (tightPath 3 m) (Fin.castLE hnm) := by
  refine isEmbed_iff.mpr
    ⟨Fin.castLE_injective hnm, TauCeti.UniformHypergraph.isHom_iff.mpr fun e he ↦ ?_⟩
  rcases mem_tightPath_edges_iff.mp he with ⟨i, hi, rfl⟩
  refine mem_tightPath_edges_iff.mpr ⟨i, by omega, ?_⟩
  ext k; simp only [mem_image, mem_tightPathEdge_iff]
  constructor
  · rintro ⟨j, ⟨hj₁, hj₂⟩, rfl⟩; exact ⟨hj₁, hj₂⟩
  · rintro ⟨hk₁, hk₂⟩; exact ⟨⟨k.1, by omega⟩, ⟨hk₁, hk₂⟩, Fin.ext rfl⟩

/-- **Red tight-path existence from a connector-free cluster sequence**: for every `n : ℕ` and
every `2`-colored `3`-uniform hypergraph `(H, c)` admitting `17 * n` clusters `Hstar` satisfying
`HasRedClusterHypotheses H c n Hstar`, the `3`-uniform tight path `tightPath 3 n` embeds into the
color-`1` subhypergraph `colorSubhypergraph H c 1`. -/
theorem exists_red_tightPath_of_clusterSequence {H : TauCeti.UniformHypergraph 3 W}
    {c : H.edges → Fin 2} {n : ℕ} {Hstar : Fin (17 * n) → Finset W}
    (hH : HasRedClusterHypotheses H c n Hstar) :
    Embeds (tightPath 3 n) (colorSubhypergraph H c 1) := by
  rcases n with _ | _ | n'
  · refine ((isEmbed_iff (f := Fin.elim0)).mpr
      ⟨fun i ↦ Fin.elim0 i, ?_⟩).embeds
    rw [tightPath_eq_empty_of_lt (by decide)]
    exact TauCeti.UniformHypergraph.isHom_empty_left
  · obtain ⟨w₀, _⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 5) (hH.2.1 ⟨0, by decide⟩))
    refine ((isEmbed_iff (f := fun _ : Fin 1 ↦ w₀)).mpr
      ⟨fun i j _ ↦ Subsingleton.elim i j, ?_⟩).embeds
    rw [tightPath_eq_empty_of_lt (by decide)]
    exact TauCeti.UniformHypergraph.isHom_empty_left
  · obtain ⟨_, _, _, _, hQS⟩ := exists_propertyQStrong_all (i := n' + 1) hH (by omega) (by omega)
    rcases hQS with ⟨_, _, _, _, _, _, _, ⟨m₁, p₁, hm₁, hp₁_end, _, _, _⟩, _⟩
    have hp₁_emb : IsEmbed (tightPath 3 m₁) (colorSubhypergraph H c 1) p₁ :=
      isTightPathSeq_iff_isEmbed.mp hp₁_end.2.1
    exact (hp₁_emb.comp (isEmbed_tightPath_castLE hm₁)).embeds

end InductiveExtension

end Papers.arxiv_1907_08086
