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

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Max
public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Lattice.Nat

/-!
# Hypergraph Degrees, Embeddings, Tight Paths, Graph Powers, and Hypergraph Ramsey Numbers

This module provides the self-contained foundational combinatorics definitions and lemmas on top of
canonical `TauCeti.UniformHypergraph` and Mathlib `SimpleGraph` carriers needed for the
formalization of *The size-Ramsey number of 3-uniform tight paths* (`arXiv:1907.08086v3`,
*Advances in Combinatorics* 2021:5) under standard Lean axioms:

1. **Hypergraph degrees, embeddings, and isomorphisms**: `incEdges`, `hypergraphDegree`,
   `hypergraphMaxDegree`, `sum_hypergraphDegree_eq_mul_card_edges`, `IsEmbed`, `Embeds`, and
   `HypergraphIso` on `TauCeti.UniformHypergraph`.
2. **`r`-uniform tight paths**: contiguous vertex windows `tightPathEdge r l i`, the tight-path
   hypergraph `tightPath r l`, and its edge count and injectivity lemmas.
3. **Graph distance powers**: `graphPower G k` on `SimpleGraph V`.
4. **Uniform hypergraph Ramsey numbers**: `IsUniformMono`, `IsHypergraphRamsey`,
   `IsHypergraphRamsey₂`, `hypergraphRamsey₂`, and the multicolor and two-color Erdős–Rado
   finiteness theorems (`exists_isHypergraphRamsey`, `exists_isHypergraphRamsey₂`).

## Main declarations

- `Papers.arxiv_1907_08086.incEdges`, `hypergraphDegree`, `hypergraphMaxDegree`,
  `maxDegree_le_of_forall_degree_le`, `sum_hypergraphDegree_eq_mul_card_edges`
- `Papers.arxiv_1907_08086.IsEmbed`, `Embeds`, `HypergraphIso`
- `Papers.arxiv_1907_08086.tightPathEdge`, `tightPath`, `card_tightPathEdge`,
  `tightPathEdge_injective`, `tightPath_eq_empty_of_lt`, `card_edges_tightPath`
- `Papers.arxiv_1907_08086.graphPower`, `graphPower_adj`
- `Papers.arxiv_1907_08086.IsUniformMono`, `IsHypergraphRamsey`, `IsHypergraphRamsey₂`,
  `hypergraphRamsey₂`, `exists_isHypergraphRamsey`, `exists_isHypergraphRamsey₂`,
  `isHypergraphRamsey₂_hypergraphRamsey₂`, `hypergraphRamsey₂_le_iff`

## Formalization notes

None.
-/

public section

open Finset

namespace Papers.arxiv_1907_08086

/-! ### 1. Hypergraph Degrees, Embeddings, and Isomorphisms -/

section HypergraphApi

variable {r : ℕ} {U V W : Type*}

/-- The finite set `{e ∈ H.edges | v ∈ e}` of hyperedges of `H` incident to `v`. -/
def incEdges [DecidableEq V] (H : TauCeti.UniformHypergraph r V) (v : V) :
    Finset (Finset V) :=
  H.edges.filter (v ∈ ·)

/-- Definitional unfolding of `incEdges`. -/
lemma incEdges_def [DecidableEq V] (H : TauCeti.UniformHypergraph r V) (v : V) :
    incEdges H v = H.edges.filter (v ∈ ·) := by rfl

/-- Membership characterization of `incEdges H v`. -/
@[simp, grind =]
lemma mem_incEdges_iff [DecidableEq V] {H : TauCeti.UniformHypergraph r V} {v : V}
    {e : Finset V} :
    e ∈ incEdges H v ↔ e ∈ H.edges ∧ v ∈ e := by
  rw [incEdges_def, mem_filter]

/-- The degree `d_H(v) = #(incEdges H v)` of a vertex `v` in `H`. -/
def hypergraphDegree [DecidableEq V] (H : TauCeti.UniformHypergraph r V) (v : V) : ℕ :=
  #(incEdges H v)

/-- Definitional unfolding of `hypergraphDegree`. -/
lemma hypergraphDegree_def [DecidableEq V] (H : TauCeti.UniformHypergraph r V) (v : V) :
    hypergraphDegree H v = #(incEdges H v) := by rfl

/-- The maximum vertex degree `Δ(H) = max_{v ∈ V} d_H(v)` on a nonempty finite vertex type `V`. -/
def hypergraphMaxDegree [Fintype V] [DecidableEq V] [Nonempty V]
    (H : TauCeti.UniformHypergraph r V) : ℕ :=
  (univ.image (hypergraphDegree H)).max' (univ_nonempty.image (hypergraphDegree H))

/-- Definitional unfolding of `hypergraphMaxDegree`. -/
lemma hypergraphMaxDegree_def [Fintype V] [DecidableEq V] [Nonempty V]
    (H : TauCeti.UniformHypergraph r V) :
    hypergraphMaxDegree H =
      (univ.image (hypergraphDegree H)).max' (univ_nonempty.image (hypergraphDegree H)) := by rfl

/-- If `hypergraphDegree H v ≤ k` for every vertex `v`, then `hypergraphMaxDegree H ≤ k`. -/
lemma maxDegree_le_of_forall_degree_le [Fintype V] [DecidableEq V] [Nonempty V]
    {H : TauCeti.UniformHypergraph r V} {k : ℕ} (h : ∀ v : V, hypergraphDegree H v ≤ k) :
    hypergraphMaxDegree H ≤ k := by
  rw [hypergraphMaxDegree_def]
  refine max'_le (univ.image (hypergraphDegree H)) (univ_nonempty.image (hypergraphDegree H))
    k fun d hd ↦ ?_
  rcases mem_image.mp hd with ⟨v, _, rfl⟩
  exact h v

/-- Handshaking identity for finite `r`-uniform hypergraphs:
`∑ v : V, hypergraphDegree H v = r * #H.edges`. -/
theorem sum_hypergraphDegree_eq_mul_card_edges [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) :
    ∑ v : V, hypergraphDegree H v = r * #H.edges := by
  have hdeg : ∀ v : V, hypergraphDegree H v = ∑ e ∈ H.edges, if v ∈ e then 1 else 0 := fun v ↦ by
    rw [hypergraphDegree_def, incEdges_def, card_eq_sum_ones, sum_filter]
  simp_rw [hdeg]
  rw [sum_comm]
  have he : ∀ e ∈ H.edges, (∑ v : V, if v ∈ e then 1 else 0) = r := fun e heH ↦ by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← card_eq_sum_ones, H.edge_card e heH]
  rw [sum_congr rfl he, sum_const, smul_eq_mul, mul_comm]

/-- A vertex map `f : U → V` is an embedding of `F` into `H` if `f` is injective and a
`TauCeti.UniformHypergraph.IsHom`. -/
def IsEmbed [DecidableEq V] (F : TauCeti.UniformHypergraph r U)
    (H : TauCeti.UniformHypergraph r V) (f : U → V) : Prop :=
  Function.Injective f ∧ F.IsHom H f

/-- Definitional unfolding of `IsEmbed`. -/
lemma isEmbed_def [DecidableEq V] (F : TauCeti.UniformHypergraph r U)
    (H : TauCeti.UniformHypergraph r V) (f : U → V) :
    IsEmbed F H f = (Function.Injective f ∧ F.IsHom H f) := by rfl

/-- Characterization of `IsEmbed F H f`. -/
lemma isEmbed_iff [DecidableEq V] {F : TauCeti.UniformHypergraph r U}
    {H : TauCeti.UniformHypergraph r V} {f : U → V} :
    IsEmbed F H f ↔ Function.Injective f ∧ F.IsHom H f := by rfl

/-- `F` embeds into `H` if there exists an injective homomorphism `f : U → V`. -/
def Embeds [DecidableEq V] (F : TauCeti.UniformHypergraph r U)
    (H : TauCeti.UniformHypergraph r V) : Prop :=
  ∃ f : U → V, IsEmbed F H f

/-- Definitional unfolding of `Embeds`. -/
lemma embeds_def [DecidableEq V] (F : TauCeti.UniformHypergraph r U)
    (H : TauCeti.UniformHypergraph r V) :
    Embeds F H = ∃ f : U → V, IsEmbed F H f := by rfl

/-- Characterization of `Embeds F H`. -/
lemma embeds_iff [DecidableEq V] {F : TauCeti.UniformHypergraph r U}
    {H : TauCeti.UniformHypergraph r V} :
    Embeds F H ↔ ∃ f : U → V, IsEmbed F H f := by rfl

/-- Every embedding witnesses `Embeds F H`. -/
lemma IsEmbed.embeds [DecidableEq V] {F : TauCeti.UniformHypergraph r U}
    {H : TauCeti.UniformHypergraph r V} {f : U → V} (hf : IsEmbed F H f) :
    Embeds F H := ⟨f, hf⟩

/-- Embeddings compose under function composition. -/
lemma IsEmbed.comp [DecidableEq V] [DecidableEq W] {F : TauCeti.UniformHypergraph r U}
    {H : TauCeti.UniformHypergraph r V} {K : TauCeti.UniformHypergraph r W}
    {f : U → V} {g : V → W} (hg : IsEmbed H K g) (hf : IsEmbed F H f) :
    IsEmbed F K (g ∘ f) :=
  isEmbed_iff.mpr ⟨hg.1.comp hf.1, hg.2.comp hf.2⟩

/-- An isomorphism between `r`-uniform hypergraphs `F` on `U` and `H` on `V`: a bijection `U ≃ V`
preserving and reflecting edge membership on all `r`-element vertex subsets. -/
@[ext]
structure HypergraphIso (F : TauCeti.UniformHypergraph r U)
    (H : TauCeti.UniformHypergraph r V) extends U ≃ V where
  /-- An `r`-element subset `e ⊆ U` is an edge of `F` iff its image under `toEquiv` is an edge of
  `H`. -/
  mem_edges_iff :
    ∀ ⦃e : Finset U⦄, #e = r → (e ∈ F.edges ↔ e.map toEquiv.toEmbedding ∈ H.edges)

/-- Unconditional edge-preservation equivalence for `φ : HypergraphIso F H`. -/
@[simp, grind =]
lemma HypergraphIso.map_mem_edges_iff {F : TauCeti.UniformHypergraph r U}
    {H : TauCeti.UniformHypergraph r V} (φ : HypergraphIso F H) {e : Finset U} :
    e.map φ.toEquiv.toEmbedding ∈ H.edges ↔ e ∈ F.edges := by
  by_cases her : #e = r
  · exact (φ.mem_edges_iff her).symm
  · refine ⟨fun h ↦ ?_, fun h ↦ absurd (F.edge_card e h) her⟩
    have hcard := H.edge_card _ h
    rw [card_map] at hcard
    exact absurd hcard her

/-- The inverse isomorphism `φ.symm : HypergraphIso H F`. -/
def HypergraphIso.symm {F : TauCeti.UniformHypergraph r U}
    {H : TauCeti.UniformHypergraph r V} (φ : HypergraphIso F H) : HypergraphIso H F where
  toEquiv := φ.toEquiv.symm
  mem_edges_iff e he := by
    have he' : #(e.map φ.toEquiv.symm.toEmbedding) = r := by simpa using he
    rw [φ.mem_edges_iff he']
    have hmap : (e.map φ.toEquiv.symm.toEmbedding).map φ.toEquiv.toEmbedding = e := by
      ext v
      simp
    rw [hmap]

/-- Pushforward of an `r`-uniform hypergraph along a bijection `φ : U ≃ V`. -/
def mapEquiv (φ : U ≃ V) (F : TauCeti.UniformHypergraph r U) : TauCeti.UniformHypergraph r V where
  edges := F.edges.map (Finset.mapEmbedding φ.toEmbedding).toEmbedding
  edge_card e he := by
    rcases mem_map.mp he with ⟨f, hf, rfl⟩
    simpa using F.edge_card f hf

/-- Pushing forward along a bijection preserves the number of hyperedges. -/
lemma card_edges_mapEquiv (φ : U ≃ V) (F : TauCeti.UniformHypergraph r U) :
    #(mapEquiv φ F).edges = #F.edges := by
  change #(F.edges.map (Finset.mapEmbedding φ.toEmbedding).toEmbedding) = #F.edges
  exact card_map _

/-- Canonical isomorphism between `F` and `mapEquiv φ F`. -/
def isoMapEquiv (φ : U ≃ V) (F : TauCeti.UniformHypergraph r U) :
    HypergraphIso F (mapEquiv φ F) where
  toEquiv := φ
  mem_edges_iff e _ := by
    change e ∈ F.edges ↔
      e.map φ.toEmbedding ∈ F.edges.map (Finset.mapEmbedding φ.toEmbedding).toEmbedding
    constructor
    · intro he
      exact mem_map.mpr ⟨e, he, rfl⟩
    · intro he
      rcases mem_map.mp he with ⟨f, hf, hEq⟩
      have hfe : f = e := Finset.map_injective φ.toEmbedding hEq
      exact hfe ▸ hf

end HypergraphApi

/-! ### 2. `r`-Uniform Tight Paths on `Fin l` -/

section TightPath

/-- The contiguous length-`r` vertex window `{j : Fin l | i ≤ j < i + r}` starting at index `i`. -/
def tightPathEdge (r l i : ℕ) : Finset (Fin l) :=
  univ.filter (fun j : Fin l ↦ i ≤ j.1 ∧ j.1 < i + r)

/-- Definitional unfolding of `tightPathEdge r l i`. -/
lemma tightPathEdge_def (r l i : ℕ) :
    tightPathEdge r l i = univ.filter (fun j : Fin l ↦ i ≤ j.1 ∧ j.1 < i + r) := by rfl

/-- Membership characterization of `tightPathEdge r l i`. -/
@[simp, grind =]
lemma mem_tightPathEdge_iff {r l i : ℕ} {j : Fin l} :
    j ∈ tightPathEdge r l i ↔ i ≤ j.1 ∧ j.1 < i + r := by
  simp [tightPathEdge_def]

/-- A tight-path window `tightPathEdge r l i` lying inside `Fin l` (`i + r ≤ l`) has cardinality
`r`. -/
theorem card_tightPathEdge {r l i : ℕ} (hi : i + r ≤ l) : #(tightPathEdge r l i) = r := by
  have hbij : #(tightPathEdge r l i) = #(range r) := by
    refine card_bij (fun j _ ↦ j.1 - i) ?_ ?_ ?_
    · intro j hj
      have hj' := mem_tightPathEdge_iff.mp hj
      exact mem_range.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ hEq
      have h1 := mem_tightPathEdge_iff.mp hj₁
      have h2 := mem_tightPathEdge_iff.mp hj₂
      exact Fin.ext (by omega)
    · intro k hk
      have hkr : k < r := mem_range.mp hk
      exact ⟨⟨i + k, by omega⟩, mem_tightPathEdge_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩,
        by simp⟩
  rw [hbij, card_range]

/-- For `1 ≤ r`, distinct starting positions within `Fin l` yield distinct tight-path edges. -/
theorem tightPathEdge_injective {r l i₁ i₂ : ℕ} (hr : 1 ≤ r) (hi₁ : i₁ + r ≤ l)
    (hi₂ : i₂ + r ≤ l) (h : tightPathEdge r l i₁ = tightPathEdge r l i₂) : i₁ = i₂ := by
  have h1 : (⟨i₁, by omega⟩ : Fin l) ∈ tightPathEdge r l i₂ :=
    h ▸ mem_tightPathEdge_iff.mpr ⟨le_rfl, by dsimp; omega⟩
  have h2 : (⟨i₂, by omega⟩ : Fin l) ∈ tightPathEdge r l i₁ :=
    h.symm ▸ mem_tightPathEdge_iff.mpr ⟨le_rfl, by dsimp; omega⟩
  have hle₁ : i₂ ≤ i₁ := (mem_tightPathEdge_iff.mp h1).1
  have hle₂ : i₁ ≤ i₂ := (mem_tightPathEdge_iff.mp h2).1
  omega

/-- The canonical `r`-uniform tight path $P_l^{(r)}$ on `Fin l`, whose hyperedges are the
contiguous `r`-element windows `tightPathEdge r l i` for `i + r ≤ l` (and empty when `l < r`). -/
def tightPath (r l : ℕ) : TauCeti.UniformHypergraph r (Fin l) where
  edges := if r ≤ l then (range (l + 1 - r)).image (tightPathEdge r l) else ∅
  edge_card e he := by
    split_ifs at he with hrl
    · rcases mem_image.mp he with ⟨i, hi, rfl⟩
      exact card_tightPathEdge (by rw [mem_range] at hi; omega)
    · exact absurd he (notMem_empty e)

/-- The hyperedge finset of `tightPath r l`. -/
lemma edges_tightPath (r l : ℕ) :
    (tightPath r l).edges =
      if r ≤ l then (range (l + 1 - r)).image (tightPathEdge r l) else ∅ := by rfl

/-- Membership characterization of `(tightPath r l).edges`. -/
lemma mem_tightPath_edges_iff {r l : ℕ} {e : Finset (Fin l)} :
    e ∈ (tightPath r l).edges ↔ ∃ i : ℕ, i + r ≤ l ∧ e = tightPathEdge r l i := by
  rw [edges_tightPath]
  split_ifs with hrl
  · rw [mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, by rw [mem_range] at hi; omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, mem_range.mpr (by omega), rfl⟩
  · simp only [notMem_empty, false_iff]
    rintro ⟨i, hi, _⟩
    omega

/-- When `l < r`, `tightPath r l` has no edges and equals `TauCeti.UniformHypergraph.empty`. -/
theorem tightPath_eq_empty_of_lt {r l : ℕ} (h : l < r) :
    tightPath r l = TauCeti.UniformHypergraph.empty r (Fin l) := by
  ext e
  rw [edges_tightPath, TauCeti.UniformHypergraph.edges_empty]
  split_ifs with hrl
  · omega
  · rfl

/-- For `1 ≤ r ≤ l`, the tight path `tightPath r l` has exactly `l + 1 - r` hyperedges. -/
theorem card_edges_tightPath {r l : ℕ} (hr : 1 ≤ r) (hrl : r ≤ l) :
    #(tightPath r l).edges = l + 1 - r := by
  rw [edges_tightPath]
  split_ifs
  rw [card_image_of_injOn, card_range]
  intro i₁ hi₁ i₂ hi₂ hEq
  rw [mem_coe, mem_range] at hi₁ hi₂
  exact tightPathEdge_injective hr (by omega) (by omega) hEq

end TightPath

/-! ### 3. Graph Distance Powers -/

section GraphPower

/-- Distance power $G^k$: $u \sim v \iff u \ne v \wedge \mathrm{edist}_G(u, v) \le k$. -/
def graphPower {V : Type*} (G : SimpleGraph V) (k : ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ G.edist u v ≤ k
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [SimpleGraph.edist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of adjacency in `graphPower`. -/
lemma graphPower_def {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    (graphPower G k).Adj = fun u v ↦ u ≠ v ∧ G.edist u v ≤ k := by rfl

/-- Adjacency characterization in `graphPower G k`. -/
@[simp, grind =]
theorem graphPower_adj {V : Type*} {G : SimpleGraph V} {k : ℕ} {u v : V} :
    (graphPower G k).Adj u v ↔ u ≠ v ∧ G.edist u v ≤ k := by rfl

end GraphPower

/-! ### 4. Uniform Hypergraph Ramsey Numbers -/

section HypergraphRamsey

/-- A finite subset `S : Finset V` is monochromatic of color `i : κ` under an `r`-uniform
hyperedge coloring `c : {e : Finset V // e.card = r} → κ` if every `r`-element subset `e ⊆ S`
has color `c ⟨e, he⟩ = i`. -/
def IsUniformMono {V κ : Type*} (r : ℕ) (c : {e : Finset V // e.card = r} → κ)
    (i : κ) (S : Finset V) : Prop :=
  ∀ (e : Finset V) (he : e.card = r), e ⊆ S → c ⟨e, he⟩ = i

/-- Characterization of `IsUniformMono`. -/
lemma isUniformMono_iff {V κ : Type*} {r : ℕ} {c : {e : Finset V // e.card = r} → κ}
    {i : κ} {S : Finset V} :
    IsUniformMono r c i S ↔ ∀ (e : Finset V) (he : e.card = r), e ⊆ S → c ⟨e, he⟩ = i := by rfl

/-- Pushforward of `IsUniformMono` along an injective embedding `f : V' ↪ V`. -/
theorem IsUniformMono.of_map {V V' κ : Type*} {r : ℕ} {c : {e : Finset V // e.card = r} → κ}
    {i : κ} {S : Finset V'} (f : V' ↪ V)
    (hS : IsUniformMono r (fun e ↦ c ⟨e.1.map f, (card_map f).trans e.2⟩) i S) :
    IsUniformMono r c i (S.map f) := by
  classical
  intro e he heS
  let e' : Finset V' := S.filter (fun x ↦ f x ∈ e)
  have hmap : e'.map f = e := by
    ext y
    simp only [e', mem_map, mem_filter]
    refine ⟨fun ⟨x, ⟨_, hfx⟩, hy⟩ ↦ hy ▸ hfx, fun hye ↦ ?_⟩
    obtain ⟨x, hxS, rfl⟩ := mem_map.mp (heS hye)
    exact ⟨x, ⟨hxS, hye⟩, rfl⟩
  have hcard' : e'.card = r := by rw [← card_map f, hmap, he]
  have hci : c ⟨e'.map f, (card_map f).trans hcard'⟩ = i := hS e' hcard' (filter_subset _ S)
  exact (congrArg c (Subtype.ext hmap.symm)).trans hci

/-- Any finite subset of cardinality strictly less than `r` is vacuously `r`-uniformly
monochromatic in every color. -/
theorem isUniformMono_of_card_lt {V κ : Type*} {r : ℕ} {c : {e : Finset V // e.card = r} → κ}
    {i : κ} {S : Finset V} (hS : S.card < r) : IsUniformMono r c i S :=
  fun _ he hsub ↦ absurd (he ▸ card_le_card hsub) (not_le_of_gt hS)

/-- Multicolor `r`-uniform hypergraph Ramsey predicate: every `κ`-coloring of the `r`-element
subsets of `V` admits a color `i : κ` and an `i`-monochromatic subset `S : Finset V` of
cardinality `k i`. -/
def IsHypergraphRamsey (r : ℕ) (V : Type*) {κ : Type*} (k : κ → ℕ) : Prop :=
  ∀ c : {e : Finset V // e.card = r} → κ,
    ∃ (i : κ) (S : Finset V), S.card = k i ∧ IsUniformMono r c i S

/-- Characterization of `IsHypergraphRamsey`. -/
lemma isHypergraphRamsey_iff {r : ℕ} {V : Type*} {κ : Type*} {k : κ → ℕ} :
    IsHypergraphRamsey r V k ↔
      ∀ c : {e : Finset V // e.card = r} → κ,
        ∃ (i : κ) (S : Finset V), S.card = k i ∧ IsUniformMono r c i S := by rfl

/-- Two-color `r`-uniform hypergraph Ramsey predicate on `V`. -/
def IsHypergraphRamsey₂ (r : ℕ) (V : Type*) (s t : ℕ) : Prop :=
  ∀ c : {e : Finset V // e.card = r} → Fin 2,
    (∃ S : Finset V, S.card = s ∧ IsUniformMono r c 0 S) ∨
    (∃ T : Finset V, T.card = t ∧ IsUniformMono r c 1 T)

/-- Characterization of `IsHypergraphRamsey₂`. -/
lemma isHypergraphRamsey₂_iff {r : ℕ} {V : Type*} {s t : ℕ} :
    IsHypergraphRamsey₂ r V s t ↔
      ∀ c : {e : Finset V // e.card = r} → Fin 2,
        (∃ S : Finset V, S.card = s ∧ IsUniformMono r c 0 S) ∨
        (∃ T : Finset V, T.card = t ∧ IsUniformMono r c 1 T) := by rfl

/-- Equivalence between `IsHypergraphRamsey` over `Fin 2` via `Fin.cases` and
`IsHypergraphRamsey₂`. -/
theorem isHypergraphRamsey_fin_two_iff {r : ℕ} {V : Type*} {s t : ℕ} :
    IsHypergraphRamsey r V (Fin.cases s (fun _ : Fin 1 ↦ t)) ↔
      IsHypergraphRamsey₂ r V s t := by
  rw [isHypergraphRamsey_iff, isHypergraphRamsey₂_iff]
  refine forall_congr' fun c ↦ ⟨?_, ?_⟩
  · rintro ⟨i, S, hS⟩
    refine Fin.cases (fun h ↦ Or.inl ⟨S, h⟩) (fun j h ↦ ?_) i hS
    rw [Subsingleton.elim j 0] at h
    exact Or.inr ⟨S, h⟩
  · rintro (⟨S, hS⟩ | ⟨T, hT⟩)
    exacts [⟨0, S, hS⟩, ⟨1, T, hT⟩]

/-- Two-color `r`-uniform hypergraph Ramsey number `R^{(r)}(s, t)`, defined as the least `N : ℕ`
for which `Fin N` satisfies `IsHypergraphRamsey₂ r (Fin N) s t`. -/
noncomputable def hypergraphRamsey₂ (r s t : ℕ) : ℕ :=
  sInf {N : ℕ | IsHypergraphRamsey₂ r (Fin N) s t}

/-- Definitional unfolding of `hypergraphRamsey₂`. -/
lemma hypergraphRamsey₂_def (r s t : ℕ) :
    hypergraphRamsey₂ r s t = sInf {N : ℕ | IsHypergraphRamsey₂ r (Fin N) s t} := by rfl

/-- Upward functoriality of `IsHypergraphRamsey` along an embedding `f : V ↪ V'`. -/
theorem IsHypergraphRamsey.of_embedding {r : ℕ} {V V' κ : Type*} {k : κ → ℕ}
    (f : V ↪ V') (h : IsHypergraphRamsey r V k) : IsHypergraphRamsey r V' k := by
  rw [isHypergraphRamsey_iff] at h ⊢
  intro c
  obtain ⟨i, S, hScard, hSmono⟩ := h (fun e ↦ c ⟨e.1.map f, (card_map f).trans e.2⟩)
  exact ⟨i, S.map f, (card_map f).trans hScard, hSmono.of_map f⟩

/-- Upward functoriality of `IsHypergraphRamsey₂` along an embedding `f : V ↪ V'`. -/
theorem IsHypergraphRamsey₂.of_embedding {r s t : ℕ} {V V' : Type*}
    (f : V ↪ V') (h : IsHypergraphRamsey₂ r V s t) : IsHypergraphRamsey₂ r V' s t := by
  rw [← isHypergraphRamsey_fin_two_iff] at h ⊢
  exact h.of_embedding f

private lemma equiv_isHypergraphRamsey_iff {r : ℕ} {V V' κ : Type*} {k : κ → ℕ}
    (e : V ≃ V') : IsHypergraphRamsey r V k ↔ IsHypergraphRamsey r V' k :=
  ⟨IsHypergraphRamsey.of_embedding e.toEmbedding,
    IsHypergraphRamsey.of_embedding e.symm.toEmbedding⟩

private def linkColoring {V κ : Type*} {r : ℕ} (v : V)
    (c : {e : Finset V // e.card = r + 1} → κ) :
    {f : Finset {u : V // u ≠ v} // f.card = r} → κ :=
  fun f ↦
    c ⟨(f.1.map (.subtype _)).cons v (by
        intro hv
        obtain ⟨u, -, huv⟩ := mem_map.mp hv
        exact u.2 huv),
      by rw [card_cons, card_map, f.2]⟩

private lemma cons_of_linkColoring {V κ : Type*} {r : ℕ} {v : V}
    {c : {e : Finset V // e.card = r + 1} → κ} {i : κ}
    {A : Finset {u : V // u ≠ v}} {T : Finset V}
    (hmono : IsUniformMono r (linkColoring v c) i A)
    (hTA : T ⊆ A.map (.subtype _))
    (hTmono : IsUniformMono (r + 1) c i T)
    (hv : v ∉ T) :
    IsUniformMono (r + 1) c i (T.cons v hv) := by
  classical
  intro e he hsub
  by_cases hve : v ∈ e
  · have herase_card : (e.erase v).card = r := by
      have h1 := card_erase_add_one hve
      omega
    have herase_subT : e.erase v ⊆ T := by
      intro x hx
      obtain ⟨hxne, hxe⟩ := mem_erase.mp hx
      rcases mem_cons.mp (hsub hxe) with rfl | hxT
      · exact (hxne rfl).elim
      · exact hxT
    have herase_subA : e.erase v ⊆ A.map (.subtype _) := herase_subT.trans hTA
    let f : Finset {u : V // u ≠ v} := A.filter (fun u ↦ u.1 ∈ e.erase v)
    have hfmap : f.map (.subtype _) = e.erase v := by
      ext x
      simp only [f, mem_map, mem_filter, Function.Embedding.coe_subtype, Subtype.exists]
      refine ⟨fun ⟨u, _, ⟨_, hue'⟩, hux⟩ ↦ hux ▸ hue', fun hxe' ↦ ?_⟩
      obtain ⟨u, huA, rfl⟩ := mem_map.mp (herase_subA hxe')
      exact ⟨u.1, u.2, ⟨huA, hxe'⟩, rfl⟩
    have hfcard : f.card = r := by rw [← card_map (.subtype _), hfmap, herase_card]
    have hlink := hmono f hfcard (filter_subset _ A)
    have hve' : v ∉ f.map (.subtype _) := by rw [hfmap]; exact notMem_erase v e
    have hcons : (f.map (.subtype _)).cons v hve' = e := by
      rw [cons_eq_insert, hfmap, insert_erase hve]
    exact (congrArg c (Subtype.ext hcons.symm)).trans hlink
  · refine hTmono e he fun x hx ↦ ?_
    rcases mem_cons.mp (hsub hx) with rfl | hxT
    · exact (hve hx).elim
    · exact hxT

private lemma isHypergraphRamsey_succ_of_link {r : ℕ} {V κ : Type*} [DecidableEq κ]
    {k M : κ → ℕ} (v : V) (hk : ∀ i, 1 ≤ k i)
    (hlink : IsHypergraphRamsey r {u : V // u ≠ v} M)
    (hstep : ∀ i, IsHypergraphRamsey (r + 1) (Fin (M i)) (Function.update k i (k i - 1))) :
    IsHypergraphRamsey (r + 1) V k := by
  rw [isHypergraphRamsey_iff]
  intro c
  obtain ⟨i, A, hAcard, hAmono⟩ := isHypergraphRamsey_iff.mp hlink (linkColoring v c)
  classical
  let eA : Fin (M i) ≃ A := (Fintype.equivFinOfCardEq (by simp [hAcard])).symm
  have hMi : IsHypergraphRamsey (r + 1) A (Function.update k i (k i - 1)) :=
    (equiv_isHypergraphRamsey_iff eA).mp (hstep i)
  have hV : IsHypergraphRamsey (r + 1) {x : V // x ∈ A.map (.subtype _)}
      (Function.update k i (k i - 1)) := by
    refine IsHypergraphRamsey.of_embedding
      ⟨fun u ↦ ⟨u.1.1, mem_map.mpr ⟨u.1, u.2, rfl⟩⟩, fun a b hab ↦ ?_⟩ hMi
    exact Subtype.ext (Subtype.ext (Subtype.mk.inj hab))
  obtain ⟨j, B, hBcard, hBmono⟩ := isHypergraphRamsey_iff.mp hV
    (fun e ↦ c ⟨e.1.map (.subtype _), (card_map _).trans e.2⟩)
  let T : Finset V := B.map (.subtype _)
  have hTsub : T ⊆ A.map (.subtype _) := by
    intro x hx
    obtain ⟨u, -, rfl⟩ := mem_map.mp hx
    exact u.2
  have hTmono : IsUniformMono (r + 1) c j T := hBmono.of_map (.subtype _)
  have hTcard : T.card = Function.update k i (k i - 1) j := (card_map _).trans hBcard
  by_cases hji : j = i
  · subst hji
    rw [Function.update_self] at hTcard
    have hvT : v ∉ T := by
      intro hv
      obtain ⟨u, -, huv⟩ := mem_map.mp (hTsub hv)
      exact u.2 huv
    refine ⟨j, T.cons v hvT, ?_, cons_of_linkColoring hAmono hTsub hTmono hvT⟩
    rw [card_cons, hTcard]
    exact Nat.sub_add_cancel (hk j)
  · rw [Function.update_of_ne hji] at hTcard
    exact ⟨j, T, hTcard, hTmono⟩

private lemma isHypergraphRamsey_of_lt {r N : ℕ} {κ : Type*} {k : κ → ℕ} {i : κ}
    (hlt : k i < r) (hle : k i ≤ N) : IsHypergraphRamsey r (Fin N) k := by
  rw [isHypergraphRamsey_iff]
  intro c
  obtain ⟨S, -, hScard⟩ := exists_subset_card_eq (s := (univ : Finset (Fin N)))
    (by simpa using hle)
  exact ⟨i, S, hScard, isUniformMono_of_card_lt (hScard.trans_lt hlt)⟩

private def finComplZeroEquiv (L : ℕ) : {u : Fin (L + 1) // u ≠ 0} ≃ Fin L where
  toFun u := u.1.pred u.2
  invFun x := ⟨x.succ, Fin.succ_ne_zero x⟩
  left_inv u := Subtype.ext (Fin.succ_pred u.1 u.2)
  right_inv x := Fin.pred_succ x

private lemma exists_isHypergraphRamsey_aux :
    ∀ (r : ℕ) {κ : Type*} [Finite κ] (k : κ → ℕ),
      ∃ N : ℕ, IsHypergraphRamsey r (Fin N) k
  | 0, κ, _, k => by
    cases nonempty_fintype κ
    refine ⟨univ.sup k, isHypergraphRamsey_iff.mpr fun c ↦ ?_⟩
    let i := c ⟨∅, card_empty⟩
    obtain ⟨S, -, hScard⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (univ.sup k))))
      (by simpa using le_sup (f := k) (mem_univ i))
    refine ⟨i, S, hScard, fun e he _ ↦ ?_⟩
    obtain rfl : e = ∅ := card_eq_zero.mp he
    rfl
  | r + 1, κ, _, k => by
    classical
    cases isEmpty_or_nonempty κ
    · refine ⟨r + 1, isHypergraphRamsey_iff.mpr fun c ↦ ?_⟩
      exact (IsEmpty.false (c ⟨univ, by simp⟩)).elim
    · cases nonempty_fintype κ
      suffices hmain : ∀ (S : ℕ) (k : κ → ℕ), ∑ i : κ, (k i - r) = S →
          ∃ N : ℕ, IsHypergraphRamsey (r + 1) (Fin N) k from
        hmain (∑ i : κ, (k i - r)) k rfl
      intro S
      induction S using Nat.strong_induction_on with
      | ind S ih =>
        intro k hS
        by_cases hex : ∃ i : κ, k i < r + 1
        · obtain ⟨i, hi⟩ := hex
          exact ⟨k i, isHypergraphRamsey_of_lt hi le_rfl⟩
        · push Not at hex
          have hstep : ∀ i : κ, ∃ M : ℕ,
              IsHypergraphRamsey (r + 1) (Fin M) (Function.update k i (k i - 1)) := by
            intro i
            have hlt : ∑ j : κ, (Function.update k i (k i - 1) j - r) < S := by
              rw [← hS]
              refine sum_lt_sum (fun j _ ↦ ?_) ⟨i, mem_univ i, ?_⟩
              · by_cases hji : j = i
                · subst hji; rw [Function.update_self]; omega
                · rw [Function.update_of_ne hji]
              · rw [Function.update_self]
                have hki := hex i
                omega
            exact ih _ hlt _ rfl
          choose M hM using hstep
          obtain ⟨L, hL⟩ := exists_isHypergraphRamsey_aux r M
          refine ⟨L + 1, ?_⟩
          exact isHypergraphRamsey_succ_of_link (0 : Fin (L + 1))
            (fun i ↦ by have := hex i; omega)
            ((equiv_isHypergraphRamsey_iff (finComplZeroEquiv L).symm).mp hL) hM

/-- Multicolor uniform hypergraph Ramsey theorem: for every arity `r : ℕ`, finite color type `κ`,
and target family `k : κ → ℕ`, there exists `N : ℕ` such that `Fin N` arrows `k` in arity `r`. -/
theorem exists_isHypergraphRamsey (r : ℕ) {κ : Type*} [Finite κ] (k : κ → ℕ) :
    ∃ N : ℕ, IsHypergraphRamsey r (Fin N) k :=
  exists_isHypergraphRamsey_aux r k

/-- Two-color uniform hypergraph Ramsey theorem. -/
theorem exists_isHypergraphRamsey₂ (r s t : ℕ) :
    ∃ N : ℕ, IsHypergraphRamsey₂ r (Fin N) s t := by
  obtain ⟨N, hN⟩ := exists_isHypergraphRamsey r (Fin.cases s (fun _ : Fin 1 ↦ t))
  exact ⟨N, isHypergraphRamsey_fin_two_iff.mp hN⟩

/-- Attainment of the two-color uniform hypergraph Ramsey number on
`Fin (hypergraphRamsey₂ r s t)`. -/
theorem isHypergraphRamsey₂_hypergraphRamsey₂ (r s t : ℕ) :
    IsHypergraphRamsey₂ r (Fin (hypergraphRamsey₂ r s t)) s t := by
  rw [hypergraphRamsey₂_def]
  exact Nat.sInf_mem (s := {N : ℕ | IsHypergraphRamsey₂ r (Fin N) s t})
    (exists_isHypergraphRamsey₂ r s t)

/-- Threshold characterization of `hypergraphRamsey₂`:
`hypergraphRamsey₂ r s t ≤ N` if and only if `IsHypergraphRamsey₂ r (Fin N) s t`. -/
theorem hypergraphRamsey₂_le_iff {r s t N : ℕ} :
    hypergraphRamsey₂ r s t ≤ N ↔ IsHypergraphRamsey₂ r (Fin N) s t := by
  refine ⟨fun hle ↦ ?_, fun h ↦ Nat.sInf_le h⟩
  exact IsHypergraphRamsey₂.of_embedding (Fin.castLEEmb hle)
    (isHypergraphRamsey₂_hypergraphRamsey₂ r s t)

end HypergraphRamsey

end Papers.arxiv_1907_08086
