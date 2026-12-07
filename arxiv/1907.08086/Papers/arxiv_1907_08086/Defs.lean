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

public import Papers.arxiv_1907_08086.Hypergraph

import Mathlib.Data.Fintype.EquivFin

/-!
# Hypergraph Size-Ramsey Numbers, $\ell$-Paths, Vertex Inflation, and Connectors

This module develops the foundational hypergraph definitions and reduction lemmas for the
formalization of *The size-Ramsey number of 3-uniform tight paths* by Han, Kohayakawa, Letzter,
Mota, and Parczyk (`arXiv:1907.08086v3`, *Advances in Combinatorics* 2021:5) under standard Lean
axioms:

1. **Hypergraph Ramsey arrow $G \to (H)_s$ and size-Ramsey number $\hat{r}_s(H)$**:
   monochromatic subhypergraphs `colorSubhypergraph`, the multicolor arrow relation
   `IsSizeRamsey`, the size-Ramsey number `sizeRamsey` on canonical `TauCeti.UniformHypergraph`
   carriers, finiteness and attainment via uniform hypergraph Ramsey theory, threshold
   equivalences, monotonicity along embeddings, isomorphism invariance, color symmetry, empty-edge
   evaluations, and the universal edge-count lower bound `#H.edges ≤ sizeRamsey s H` together with
   its tight-path specializations.
2. **$r$-uniform $\ell$-paths $P^{(r)}_{n,\ell}$ and vertex inflation**:
   the structural predicate `IsEllPath`, the canonical hypergraph `ellPath r l n`, exact agreement
   with `tightPath` at `l = r - 1`, `3`-to-`3q` vertex inflation `inflateHypergraph`, preservation
   of edge counts and size-Ramsey arrows from tight `3`-paths to `(3q)`-uniform `(2q)`-paths, and
   the resulting reduction bound `sizeRamsey_ellPath_two_thirds_le` for `3 ∣ r`.
3. **Cluster connectors in $2$-colored $3$-uniform hypergraphs**:
   `(2, 2)`-connectors `Conn22`, `(2, 1, 2)`-connectors `Conn212`, their vertex footprints and
   cluster-swap symmetries, and the existence predicates `HasConn22`, `HasConn212`, `HasConn66`,
   and `HasConn636` for single connectors and triples of vertex-disjoint connectors.

## Main declarations

- `Papers.arxiv_1907_08086.colorSubhypergraph`, `IsSizeRamsey`, `sizeRamsey`
- `Papers.arxiv_1907_08086.exists_complete_isSizeRamsey`,
  `exists_isSizeRamsey_card_edges_eq_sizeRamsey`, `sizeRamsey_le_card_edges`, `sizeRamsey_le_iff`,
  `le_sizeRamsey_iff`, `card_edges_le_sizeRamsey`, `sub_le_sizeRamsey_tightPath`,
  `sub_two_le_sizeRamsey_tightPath_three`
- `Papers.arxiv_1907_08086.IsEllPath`, `ellPath`, `ellPath_pred`, `isEllPath_ellPath`,
  `inflateHypergraph`, `card_edges_inflateHypergraph`, `IsSizeRamsey.inflateHypergraph_ellPath`,
  `sizeRamsey_ellPath_two_thirds_le`, `sizeRamsey_ellPath_zero`
- `Papers.arxiv_1907_08086.Conn22`, `Conn212`, `HasConn22`, `HasConn212`, `HasConn66`,
  `HasConn636`, `hasConn66_comm`, `hasConn636_comm`

## Source correspondence

- `tight.tex` (`arXiv:1907.08086v3`):
  - Section 1 (lines 151–158): hypergraph arrow $G \to (H)_s$ and size-Ramsey number $\hat{r}_s(H)$
    (`colorSubhypergraph`, `IsSizeRamsey`, `sizeRamsey`, finiteness, attainment, functoriality).
  - Section 1 (lines 176–182): $r$-uniform $\ell$-paths $P^{(r)}_{n,\ell}$ and tight-path
    specialization $\ell = r - 1$ (`IsEllPath`, `ellPath`, `ellPath_pred`, `isEllPath_ellPath`).
  - Section 1 (line 203): linear edge-count lower bound on $\hat{r}_s(P^{(r)}_n)$
    (`card_edges_le_sizeRamsey`, `sub_le_sizeRamsey_tightPath`,
    `sub_two_le_sizeRamsey_tightPath_three`).
  - Section 1, Corollary 2 reduction (lines 208–220): vertex inflation from $P^{(3)}_m$ to
    $P^{(r)}_{n, 2r/3}$ when $3 \mid r$ (`inflateHypergraph`, `card_edges_inflateHypergraph`,
    `IsSizeRamsey.inflateHypergraph_ellPath`, `sizeRamsey_ellPath_two_thirds_le`).
  - Section 4, Figure 1 (lines 566–578): $(2,2)$-, $(2,1,2)$-, $(6,6)$-, and $(6,3,6)$-connectors
    between clusters (`Conn22`, `Conn212`, `HasConn22`, `HasConn212`, `HasConn66`, `HasConn636`).

## Formalization notes

None.
-/

public section

open Finset

namespace Papers.arxiv_1907_08086

/-! ### 1. Hypergraph Ramsey Arrow and Size-Ramsey Number -/

section SizeRamsey

/-- The monochromatic `r`-uniform subhypergraph of `G` consisting of all hyperedges `e ∈ G.edges`
assigned color `i` under an edge coloring `c : G.edges → Fin s`. -/
def colorSubhypergraph {r s : ℕ} {V : Type*} (G : TauCeti.UniformHypergraph r V)
    (c : G.edges → Fin s) (i : Fin s) : TauCeti.UniformHypergraph r V where
  edges := (G.edges.attach.filter (fun e ↦ c e = i)).map ⟨Subtype.val, Subtype.val_injective⟩
  edge_card e he := by
    rcases mem_map.mp he with ⟨e', _, rfl⟩
    exact G.edge_card e'.1 e'.2

/-- Definitional unfolding of `colorSubhypergraph`. -/
lemma colorSubhypergraph_def {r s : ℕ} {V : Type*} (G : TauCeti.UniformHypergraph r V)
    (c : G.edges → Fin s) (i : Fin s) :
    colorSubhypergraph G c i =
      ⟨(G.edges.attach.filter (fun e ↦ c e = i)).map ⟨Subtype.val, Subtype.val_injective⟩,
        fun e he ↦ by
          rcases mem_map.mp he with ⟨e', _, rfl⟩
          exact G.edge_card e'.1 e'.2⟩ := by
  rfl

/-- Membership characterization of `(colorSubhypergraph G c i).edges`. -/
@[simp, grind =] lemma mem_colorSubhypergraph_edges_iff {r s : ℕ} {V : Type*}
    {G : TauCeti.UniformHypergraph r V} {c : G.edges → Fin s} {i : Fin s} {e : Finset V} :
    e ∈ (colorSubhypergraph G c i).edges ↔ ∃ he : e ∈ G.edges, c ⟨e, he⟩ = i := by
  rw [colorSubhypergraph_def]
  simp only [mem_map, mem_filter, mem_attach, true_and, Function.Embedding.coeFn_mk,
    Subtype.exists]
  exact ⟨fun ⟨e', he', hc, hEq⟩ ↦ hEq ▸ ⟨he', hc⟩, fun ⟨he, hc⟩ ↦ ⟨e, he, hc, rfl⟩⟩

/-- Every edge of `colorSubhypergraph G c i` is an edge of `G`. -/
lemma colorSubhypergraph_edges_subset {r s : ℕ} {V : Type*} (G : TauCeti.UniformHypergraph r V)
    (c : G.edges → Fin s) (i : Fin s) :
    (colorSubhypergraph G c i).edges ⊆ G.edges := by
  intro e he
  rcases mem_colorSubhypergraph_edges_iff.mp he with ⟨heG, _⟩
  exact heG

/-- Multicolor hypergraph Ramsey arrow `G → (H)_s`: for every `s`-coloring of `G.edges`, some
color class `colorSubhypergraph G c i` contains an isomorphic copy of `H` via an injective vertex
embedding `f : W ↪ V`. -/
def IsSizeRamsey {r : ℕ} {V W : Type*} (G : TauCeti.UniformHypergraph r V)
    (H : TauCeti.UniformHypergraph r W) (s : ℕ) : Prop :=
  ∀ c : G.edges → Fin s, ∃ (i : Fin s) (f : W ↪ V),
    ∀ e ∈ H.edges, e.map f ∈ (colorSubhypergraph G c i).edges

/-- Definitional unfolding of `IsSizeRamsey`. -/
lemma isSizeRamsey_def {r : ℕ} {V W : Type*} (G : TauCeti.UniformHypergraph r V)
    (H : TauCeti.UniformHypergraph r W) (s : ℕ) :
    IsSizeRamsey G H s =
      (∀ c : G.edges → Fin s, ∃ (i : Fin s) (f : W ↪ V),
        ∀ e ∈ H.edges, e.map f ∈ (colorSubhypergraph G c i).edges) := by
  rfl

/-- Characterization of `IsSizeRamsey G H s`. -/
@[simp, grind =] lemma isSizeRamsey_iff {r : ℕ} {V W : Type*}
    {G : TauCeti.UniformHypergraph r V} {H : TauCeti.UniformHypergraph r W} {s : ℕ} :
    IsSizeRamsey G H s ↔
      ∀ c : G.edges → Fin s, ∃ (i : Fin s) (f : W ↪ V),
        ∀ e ∈ H.edges, e.map f ∈ (colorSubhypergraph G c i).edges :=
  Iff.rfl

/-- Under `[DecidableEq V]`, `IsSizeRamsey G H s` is equivalent to every `s`-coloring of `G.edges`
admitting a monochromatic color class into which `H` embeds via `Embeds`. -/
theorem isSizeRamsey_iff_embeds {r : ℕ} {V W : Type*} [DecidableEq V]
    {G : TauCeti.UniformHypergraph r V} {H : TauCeti.UniformHypergraph r W} {s : ℕ} :
    IsSizeRamsey G H s ↔
      ∀ c : G.edges → Fin s, ∃ i : Fin s, Embeds H (colorSubhypergraph G c i) := by
  rw [isSizeRamsey_iff]
  refine forall_congr' fun c ↦ exists_congr fun i ↦ ?_
  rw [embeds_iff]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, isEmbed_iff.mpr
      ⟨f.injective, TauCeti.UniformHypergraph.isHom_iff.mpr fun e he ↦ ?_⟩⟩
    rw [← map_eq_image]
    exact hf e he
  · rintro ⟨f, hf⟩
    rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
    refine ⟨⟨f, hfinj⟩, fun e he ↦ ?_⟩
    rw [map_eq_image]
    exact TauCeti.UniformHypergraph.isHom_iff.mp hfhom e he

/-- The `s`-color size-Ramsey number `r̂_s(H)`, defined as the minimum edge count `#G.edges` over
all finite `r`-uniform hypergraphs `G` on `Fin N` satisfying `IsSizeRamsey G H s`. -/
noncomputable def sizeRamsey {r : ℕ} {W : Type*} (s : ℕ) (H : TauCeti.UniformHypergraph r W) :
    ℕ :=
  sInf {m : ℕ | ∃ (N : ℕ) (G : TauCeti.UniformHypergraph r (Fin N)),
    IsSizeRamsey G H s ∧ #G.edges = m}

/-- Definitional unfolding of `sizeRamsey`. -/
lemma sizeRamsey_def {r : ℕ} {W : Type*} (s : ℕ) (H : TauCeti.UniformHypergraph r W) :
    sizeRamsey s H =
      sInf {m : ℕ | ∃ (N : ℕ) (G : TauCeti.UniformHypergraph r (Fin N)),
        IsSizeRamsey G H s ∧ #G.edges = m} := by
  rfl

/-- Color-permutation invariance of monochromatic copy existence under a bijection
`σ : Fin s ≃ Fin s` of the color palette. -/
theorem exists_mono_copy_comp_equiv {r s : ℕ} {V W : Type*}
    {G : TauCeti.UniformHypergraph r V} {H : TauCeti.UniformHypergraph r W}
    (c : G.edges → Fin s) (σ : Fin s ≃ Fin s) :
    (∃ (i : Fin s) (f : W ↪ V), ∀ e ∈ H.edges, e.map f ∈ (colorSubhypergraph G (σ ∘ c) i).edges) ↔
      (∃ (i : Fin s) (f : W ↪ V), ∀ e ∈ H.edges, e.map f ∈ (colorSubhypergraph G c i).edges) := by
  constructor
  · rintro ⟨i, f, hf⟩
    refine ⟨σ.symm i, f, fun e he ↦ ?_⟩
    rcases mem_colorSubhypergraph_edges_iff.mp (hf e he) with ⟨heG, hc⟩
    exact mem_colorSubhypergraph_edges_iff.mpr ⟨heG, by simpa using congrArg σ.symm hc⟩
  · rintro ⟨i, f, hf⟩
    refine ⟨σ i, f, fun e he ↦ ?_⟩
    rcases mem_colorSubhypergraph_edges_iff.mp (hf e he) with ⟨heG, hc⟩
    exact mem_colorSubhypergraph_edges_iff.mpr ⟨heG, by simpa using congrArg σ hc⟩

/-- Two-color symmetry: swapping colors `0` and `1` via `Equiv.swap 0 1` preserves the existence of
a monochromatic copy of `H` in `G`. -/
theorem exists_mono_copy_swap_two {r : ℕ} {V W : Type*}
    {G : TauCeti.UniformHypergraph r V} {H : TauCeti.UniformHypergraph r W}
    (c : G.edges → Fin 2) :
    (∃ (i : Fin 2) (f : W ↪ V),
        ∀ e ∈ H.edges, e.map f ∈ (colorSubhypergraph G (Equiv.swap 0 1 ∘ c) i).edges) ↔
      (∃ (i : Fin 2) (f : W ↪ V), ∀ e ∈ H.edges, e.map f ∈ (colorSubhypergraph G c i).edges) :=
  exists_mono_copy_comp_equiv c (Equiv.swap 0 1)

/-- Contravariant monotonicity of `IsSizeRamsey` in the target hypergraph along an injective map
sending edges of `H'` into `H`. -/
theorem IsSizeRamsey.mono_right {r s : ℕ} {V W W' : Type*}
    {G : TauCeti.UniformHypergraph r V} {H : TauCeti.UniformHypergraph r W}
    {H' : TauCeti.UniformHypergraph r W'} (h : IsSizeRamsey G H s)
    (g : W' ↪ W) (hg : ∀ e ∈ H'.edges, e.map g ∈ H.edges) :
    IsSizeRamsey G H' s := by
  rw [isSizeRamsey_iff] at h ⊢
  intro c
  obtain ⟨i, f, hf⟩ := h c
  refine ⟨i, g.trans f, fun e he ↦ ?_⟩
  rw [← map_map]
  exact hf (e.map g) (hg e he)

/-- Covariant monotonicity of `IsSizeRamsey` in the host hypergraph along an injective map sending
edges of `G` into `G'`. -/
theorem IsSizeRamsey.mono_left {r s : ℕ} {V V' W : Type*}
    {G : TauCeti.UniformHypergraph r V} {G' : TauCeti.UniformHypergraph r V'}
    {H : TauCeti.UniformHypergraph r W} (h : IsSizeRamsey G H s)
    (g : V ↪ V') (hg : ∀ e ∈ G.edges, e.map g ∈ G'.edges) :
    IsSizeRamsey G' H s := by
  rw [isSizeRamsey_iff] at h ⊢
  intro c'
  let c : G.edges → Fin s := fun e ↦ c' ⟨e.1.map g, hg e.1 e.2⟩
  obtain ⟨i, f, hf⟩ := h c
  refine ⟨i, f.trans g, fun e he ↦ ?_⟩
  rcases mem_colorSubhypergraph_edges_iff.mp (hf e he) with ⟨heG, hc⟩
  rw [← map_map]
  exact mem_colorSubhypergraph_edges_iff.mpr ⟨hg (e.map f) heG, hc⟩

/-- Host-isomorphism invariance of `IsSizeRamsey`. -/
theorem HypergraphIso.isSizeRamsey_iff_left {r s : ℕ} {V V' W : Type*}
    {G : TauCeti.UniformHypergraph r V} {G' : TauCeti.UniformHypergraph r V'}
    {H : TauCeti.UniformHypergraph r W} (φ : HypergraphIso G G') :
    IsSizeRamsey G H s ↔ IsSizeRamsey G' H s :=
  ⟨fun h ↦ h.mono_left φ.toEquiv.toEmbedding fun _ he ↦ φ.map_mem_edges_iff.mpr he,
   fun h ↦ h.mono_left φ.symm.toEquiv.toEmbedding fun _ he ↦ φ.symm.map_mem_edges_iff.mpr he⟩

/-- Target-isomorphism invariance of `IsSizeRamsey`. -/
theorem HypergraphIso.isSizeRamsey_iff_right {r s : ℕ} {V W W' : Type*}
    {G : TauCeti.UniformHypergraph r V} {H : TauCeti.UniformHypergraph r W}
    {H' : TauCeti.UniformHypergraph r W'} (φ : HypergraphIso H H') :
    IsSizeRamsey G H s ↔ IsSizeRamsey G H' s :=
  ⟨fun h ↦ h.mono_right φ.symm.toEquiv.toEmbedding fun _ he ↦ φ.symm.map_mem_edges_iff.mpr he,
   fun h ↦ h.mono_right φ.toEquiv.toEmbedding fun _ he ↦ φ.map_mem_edges_iff.mpr he⟩

/-- Finiteness of size-Ramsey hosts: for every finite vertex type `W`, `1 ≤ s`, and `r`-uniform
hypergraph `H` on `W`, some complete `r`-uniform hypergraph on `Fin N` arrows `H` in `s` colors. -/
theorem exists_complete_isSizeRamsey {r s : ℕ} {W : Type*} [Finite W] (hs : 1 ≤ s)
    (H : TauCeti.UniformHypergraph r W) :
    ∃ N : ℕ, IsSizeRamsey (TauCeti.UniformHypergraph.complete r (Fin N)) H s := by
  cases nonempty_fintype W
  obtain ⟨N, hN⟩ := exists_isHypergraphRamsey r (fun _ : Fin s ↦ Fintype.card W)
  refine ⟨N, isSizeRamsey_iff.mpr fun c ↦ ?_⟩
  let c' : {e : Finset (Fin N) // e.card = r} → Fin s := fun e ↦
    c ⟨e.1, TauCeti.UniformHypergraph.mem_edges_complete.mpr e.2⟩
  obtain ⟨i, S, hScard, hSmono⟩ := isHypergraphRamsey_iff.mp hN c'
  have _ : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  let eqWS : W ≃ S := Fintype.equivOfCardEq (by simp [hScard])
  let f : W ↪ Fin N := eqWS.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨i, f, fun e he ↦ ?_⟩
  have hcard : (e.map f).card = r := (card_map f).trans (H.edge_card e he)
  have hsub : e.map f ⊆ S := by
    intro v hv
    rcases mem_map.mp hv with ⟨w, _, rfl⟩
    exact (eqWS w).2
  exact mem_colorSubhypergraph_edges_iff.mpr
    ⟨TauCeti.UniformHypergraph.mem_edges_complete.mpr hcard,
      isUniformMono_iff.mp hSmono (e.map f) hcard hsub⟩

/-- Attainment of `sizeRamsey s H`: when `W` is finite and `1 ≤ s`, there exist `N : ℕ` and an
`r`-uniform hypergraph `G` on `Fin N` with `IsSizeRamsey G H s` and `#G.edges = sizeRamsey s H`. -/
theorem exists_isSizeRamsey_card_edges_eq_sizeRamsey {r s : ℕ} {W : Type*} [Finite W]
    (hs : 1 ≤ s) (H : TauCeti.UniformHypergraph r W) :
    ∃ (N : ℕ) (G : TauCeti.UniformHypergraph r (Fin N)),
      IsSizeRamsey G H s ∧ #G.edges = sizeRamsey s H := by
  obtain ⟨N, hN⟩ := exists_complete_isSizeRamsey hs H
  rw [sizeRamsey_def]
  exact Nat.sInf_mem
    (s := {m : ℕ | ∃ (N : ℕ) (G : TauCeti.UniformHypergraph r (Fin N)),
      IsSizeRamsey G H s ∧ #G.edges = m})
    ⟨#(TauCeti.UniformHypergraph.complete r (Fin N)).edges, N,
      TauCeti.UniformHypergraph.complete r (Fin N), hN, rfl⟩

/-- Any finite `r`-uniform host hypergraph `G` satisfying `IsSizeRamsey G H s` has at least
`sizeRamsey s H` edges. -/
theorem sizeRamsey_le_card_edges {r s : ℕ} {V W : Type*} [Finite V]
    {G : TauCeti.UniformHypergraph r V} {H : TauCeti.UniformHypergraph r W}
    (h : IsSizeRamsey G H s) : sizeRamsey s H ≤ #G.edges := by
  cases nonempty_fintype V
  let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hG' : IsSizeRamsey (mapEquiv φ G) H s :=
    (HypergraphIso.isSizeRamsey_iff_left (isoMapEquiv φ G)).mp h
  rw [sizeRamsey_def]
  exact Nat.sInf_le ⟨Fintype.card V, mapEquiv φ G, hG', card_edges_mapEquiv φ G⟩

/-- Upper-bound characterization of `sizeRamsey s H` for finite `W` and `1 ≤ s`. -/
theorem sizeRamsey_le_iff {r s m : ℕ} {W : Type*} [Finite W] (hs : 1 ≤ s)
    {H : TauCeti.UniformHypergraph r W} :
    sizeRamsey s H ≤ m ↔
      ∃ (N : ℕ) (G : TauCeti.UniformHypergraph r (Fin N)),
        IsSizeRamsey G H s ∧ #G.edges ≤ m := by
  constructor
  · intro hle
    obtain ⟨N, G, hG, hcard⟩ := exists_isSizeRamsey_card_edges_eq_sizeRamsey hs H
    exact ⟨N, G, hG, hcard.trans_le hle⟩
  · rintro ⟨_, G, hG, hcard⟩
    exact (sizeRamsey_le_card_edges hG).trans hcard

/-- Lower-bound characterization of `sizeRamsey s H` for finite `W` and `1 ≤ s`. -/
theorem le_sizeRamsey_iff {r s m : ℕ} {W : Type*} [Finite W] (hs : 1 ≤ s)
    {H : TauCeti.UniformHypergraph r W} :
    m ≤ sizeRamsey s H ↔
      ∀ (N : ℕ) (G : TauCeti.UniformHypergraph r (Fin N)),
        IsSizeRamsey G H s → m ≤ #G.edges := by
  constructor
  · intro hm _ G hG
    exact hm.trans (sizeRamsey_le_card_edges hG)
  · intro h
    obtain ⟨N, G, hG, hcard⟩ := exists_isSizeRamsey_card_edges_eq_sizeRamsey hs H
    exact (h N G hG).trans_eq hcard

/-- Monotonicity of `sizeRamsey` along an embedding `Embeds H' H` for finite `W` and `1 ≤ s`. -/
theorem sizeRamsey_le_of_embeds {r s : ℕ} {W W' : Type*} [Finite W] [DecidableEq W]
    (hs : 1 ≤ s) {H : TauCeti.UniformHypergraph r W} {H' : TauCeti.UniformHypergraph r W'}
    (hemb : Embeds H' H) : sizeRamsey s H' ≤ sizeRamsey s H := by
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  obtain ⟨N, G, hG, hcard⟩ := exists_isSizeRamsey_card_edges_eq_sizeRamsey hs H
  have hG' : IsSizeRamsey G H' s := hG.mono_right ⟨f, hfinj⟩ fun e he ↦ by
    rw [map_eq_image]
    exact TauCeti.UniformHypergraph.isHom_iff.mp hfhom e he
  exact (sizeRamsey_le_card_edges hG').trans_eq hcard

/-- Isomorphism invariance of `sizeRamsey`: isomorphic `r`-uniform hypergraphs on finite vertex
types have equal `s`-color size-Ramsey numbers whenever `1 ≤ s`. -/
theorem HypergraphIso.sizeRamsey_eq {r s : ℕ} {W W' : Type*} [Finite W] [Finite W'] (hs : 1 ≤ s)
    {H : TauCeti.UniformHypergraph r W} {H' : TauCeti.UniformHypergraph r W'}
    (φ : HypergraphIso H H') :
    sizeRamsey s H = sizeRamsey s H' := by
  apply le_antisymm
  · obtain ⟨N, G, hG, hcard⟩ := exists_isSizeRamsey_card_edges_eq_sizeRamsey hs H'
    exact (sizeRamsey_le_card_edges ((HypergraphIso.isSizeRamsey_iff_right φ).mpr hG)).trans_eq
      hcard
  · obtain ⟨N, G, hG, hcard⟩ := exists_isSizeRamsey_card_edges_eq_sizeRamsey hs H
    exact (sizeRamsey_le_card_edges ((HypergraphIso.isSizeRamsey_iff_right φ).mp hG)).trans_eq
      hcard

/-- When `W` is finite, `1 ≤ s`, and `H` has no hyperedges, `sizeRamsey s H = 0`. -/
theorem sizeRamsey_eq_zero_of_edges_empty {r s : ℕ} {W : Type*} [Finite W] (hs : 1 ≤ s)
    {H : TauCeti.UniformHypergraph r W} (hH : H.edges = ∅) : sizeRamsey s H = 0 := by
  cases nonempty_fintype W
  have h0 : IsSizeRamsey (TauCeti.UniformHypergraph.empty r (Fin (Fintype.card W))) H s := by
    refine isSizeRamsey_iff.mpr fun _ ↦ ⟨⟨0, hs⟩, (Fintype.equivFin W).toEmbedding, ?_⟩
    intro e he
    rw [hH] at he
    exact absurd he (notMem_empty e)
  exact Nat.eq_zero_of_le_zero ((sizeRamsey_le_card_edges h0).trans_eq (by simp))

/-- Universal edge-count lower bound: for any finite vertex type `W` and `1 ≤ s`, every `s`-color
size-Ramsey host of `H` contains an isomorphic copy of `H` in one color class, so
`#H.edges ≤ sizeRamsey s H`. -/
theorem card_edges_le_sizeRamsey {r s : ℕ} {W : Type*} [Finite W] (hs : 1 ≤ s)
    (H : TauCeti.UniformHypergraph r W) : #H.edges ≤ sizeRamsey s H := by
  refine (le_sizeRamsey_iff hs).mpr fun N G hG ↦ ?_
  obtain ⟨i, f, hf⟩ := isSizeRamsey_iff.mp hG (fun _ ↦ ⟨0, hs⟩)
  have hsub : H.edges.map (Finset.mapEmbedding f).toEmbedding ⊆ G.edges := by
    intro e' he'
    rcases mem_map.mp he' with ⟨e, he, rfl⟩
    exact colorSubhypergraph_edges_subset G _ i (hf e he)
  calc #H.edges
      = #(H.edges.map (Finset.mapEmbedding f).toEmbedding) := (card_map _).symm
    _ ≤ #G.edges := card_le_card hsub

/-- Linear lower bound on the `s`-color size-Ramsey number of an `r`-uniform tight path: for
`1 ≤ r ≤ n` and `1 ≤ s`, `n + 1 - r ≤ sizeRamsey s (tightPath r n)`. -/
theorem sub_le_sizeRamsey_tightPath {r n s : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) (hs : 1 ≤ s) :
    n + 1 - r ≤ sizeRamsey s (tightPath r n) := by
  rw [← card_edges_tightPath hr hrn]
  exact card_edges_le_sizeRamsey hs (tightPath r n)

/-- Specialization to two-color `3`-uniform tight paths: for `3 ≤ n`,
`n - 2 ≤ sizeRamsey 2 (tightPath 3 n)`. -/
theorem sub_two_le_sizeRamsey_tightPath_three {n : ℕ} (hn : 3 ≤ n) :
    n - 2 ≤ sizeRamsey 2 (tightPath 3 n) := by
  have h := sub_le_sizeRamsey_tightPath (r := 3) (n := n) (s := 2) (by decide) hn (by decide)
  omega

end SizeRamsey

/-! ### 2. $r$-Uniform $\ell$-Paths and Vertex-Inflation Reduction -/

section EllPath

/-- An `r`-uniform hypergraph `H` on a finite vertex type `V` is an **`ℓ`-path** (`IsEllPath r l H`)
if `1 ≤ l < r` and there exist a vertex ordering `φ : Fin (Fintype.card V) ≃ V` and a positive edge
count `t ≥ 1` such that:
1. the hyperedges of `H` are precisely the `t` contiguous `r`-windows starting at `i * (r - l)`
   along `φ` for `0 ≤ i < t`,
2. consecutive windows `i` and `i + 1` (`i + 1 < t`) share `l` vertices, and
3. every vertex `v : V` belongs to at least one hyperedge of `H`. -/
def IsEllPath (r l : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) : Prop :=
  1 ≤ l ∧ l < r ∧
    ∃ (φ : Fin (Fintype.card V) ≃ V) (t : ℕ), 1 ≤ t ∧
      (t - 1) * (r - l) + r = Fintype.card V ∧
      H.edges = (range t).image (fun i ↦
        (tightPathEdge r (Fintype.card V) (i * (r - l))).map
          φ.toEmbedding) ∧
      (∀ i : ℕ, i + 1 < t →
        #(((tightPathEdge r (Fintype.card V) (i * (r - l))).map
            φ.toEmbedding) ∩
          ((tightPathEdge r (Fintype.card V) ((i + 1) * (r - l))).map
            φ.toEmbedding)) = l) ∧
      ∀ v : V, ∃ e ∈ H.edges, v ∈ e

/-- Definitional unfolding of `IsEllPath`. -/
lemma isEllPath_def (r l : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) :
    IsEllPath r l H =
      (1 ≤ l ∧ l < r ∧
        ∃ (φ : Fin (Fintype.card V) ≃ V) (t : ℕ), 1 ≤ t ∧
          (t - 1) * (r - l) + r = Fintype.card V ∧
          H.edges = (range t).image (fun i ↦
            (tightPathEdge r (Fintype.card V) (i * (r - l))).map
              φ.toEmbedding) ∧
          (∀ i : ℕ, i + 1 < t →
            #(((tightPathEdge r (Fintype.card V) (i * (r - l))).map
                φ.toEmbedding) ∩
              ((tightPathEdge r (Fintype.card V) ((i + 1) * (r - l))).map
                φ.toEmbedding)) = l) ∧
          ∀ v : V, ∃ e ∈ H.edges, v ∈ e) := by
  rfl

private lemma ellPath_window_bound {r l n i : ℕ} (hlr : l < r) (hrn : r ≤ n)
    (hi : i < (n - r) / (r - l) + 1) : i * (r - l) + r ≤ n := by
  have hpos : 0 < r - l := by omega
  have hle : i ≤ (n - r) / (r - l) := by omega
  have hmul : i * (r - l) ≤ n - r :=
    (Nat.mul_le_mul_right (r - l) hle).trans (Nat.div_mul_le_self (n - r) (r - l))
  omega

/-- The canonical **`r`-uniform `ℓ`-path** $P^{(r)}_{n,\ell}$ on `Fin n`: when `l < r` and `r ≤ n`,
its hyperedges are the contiguous `r`-windows starting at multiples `i * (r - l)` that fit inside
`Fin n`, and empty otherwise. -/
def ellPath (r l n : ℕ) : TauCeti.UniformHypergraph r (Fin n) where
  edges :=
    if l < r ∧ r ≤ n then
      (range ((n - r) / (r - l) + 1)).image
        (fun i ↦ tightPathEdge r n (i * (r - l)))
    else ∅
  edge_card e he := by
    split_ifs at he with h
    · rcases mem_image.mp he with ⟨i, hi, rfl⟩
      exact card_tightPathEdge
        (ellPath_window_bound h.1 h.2 (mem_range.mp hi))
    · exact absurd he (notMem_empty e)

/-- Definitional unfolding of `ellPath r l n`. -/
lemma ellPath_def (r l n : ℕ) :
    ellPath r l n =
      ⟨if l < r ∧ r ≤ n then
          (range ((n - r) / (r - l) + 1)).image
            (fun i ↦ tightPathEdge r n (i * (r - l)))
        else ∅,
        fun e he ↦ by
          split_ifs at he with h
          · rcases mem_image.mp he with ⟨i, hi, rfl⟩
            exact card_tightPathEdge
              (ellPath_window_bound h.1 h.2 (mem_range.mp hi))
          · exact absurd he (notMem_empty e)⟩ := by
  rfl

/-- The hyperedge finset of `ellPath r l n`. -/
lemma edges_ellPath (r l n : ℕ) :
    (ellPath r l n).edges =
      if l < r ∧ r ≤ n then
        (range ((n - r) / (r - l) + 1)).image
          (fun i ↦ tightPathEdge r n (i * (r - l)))
      else ∅ := by
  rfl

/-- Membership characterization of `(ellPath r l n).edges`. -/
@[simp, grind =] lemma mem_ellPath_edges_iff {r l n : ℕ} {e : Finset (Fin n)} :
    e ∈ (ellPath r l n).edges ↔
      l < r ∧ ∃ i : ℕ, i * (r - l) + r ≤ n ∧
        e = tightPathEdge r n (i * (r - l)) := by
  rw [edges_ellPath]
  split_ifs with h
  · rw [mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨h.1, i, ellPath_window_bound h.1 h.2 (mem_range.mp hi), rfl⟩
    · rintro ⟨_, i, hi, rfl⟩
      have hpos : 0 < r - l := by omega
      have hdiv : i ≤ (n - r) / (r - l) := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
      exact ⟨i, mem_range.mpr (by omega), rfl⟩
  · simp only [notMem_empty, false_iff]
    rintro ⟨hlr, i, hi, _⟩
    exact h ⟨hlr, by omega⟩

/-- When `n < r`, `ellPath r l n` has no edges and equals `empty r (Fin n)`. -/
theorem ellPath_eq_empty_of_lt {r l n : ℕ} (h : n < r) :
    ellPath r l n = TauCeti.UniformHypergraph.empty r (Fin n) := by
  ext e
  rw [edges_ellPath, TauCeti.UniformHypergraph.edges_empty]
  split_ifs with hcond
  · omega
  · rfl

/-- When `r ≤ l`, `ellPath r l n` has no edges and equals `empty r (Fin n)`. -/
theorem ellPath_eq_empty_of_ge {r l n : ℕ} (h : r ≤ l) :
    ellPath r l n = TauCeti.UniformHypergraph.empty r (Fin n) := by
  ext e
  rw [edges_ellPath, TauCeti.UniformHypergraph.edges_empty]
  split_ifs with hcond
  · omega
  · rfl

/-- For `1 ≤ r`, the `(r - 1)`-path `ellPath r (r - 1) n` agrees with the canonical tight path
`tightPath r n`. -/
@[simp] theorem ellPath_pred {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    ellPath r (r - 1) n = tightPath r n := by
  ext e
  rw [mem_ellPath_edges_iff, mem_tightPath_edges_iff]
  have hsub : r - (r - 1) = 1 := by omega
  have hlt : r - 1 < r := by omega
  simp [hsub, hlt]

/-- Consecutive windows of `ellPath` starting at `i * (r - l)` and `(i + 1) * (r - l)` overlap in
the shifted `l`-window starting at `(i + 1) * (r - l)` whenever `(i + 1) * (r - l) + r ≤ n` and
`l < r`. -/
lemma tightPathEdge_inter_step {r l n i : ℕ} (hlr : l < r) :
    tightPathEdge r n (i * (r - l)) ∩
        tightPathEdge r n ((i + 1) * (r - l)) =
      tightPathEdge l n ((i + 1) * (r - l)) := by
  ext j
  simp only [mem_inter, mem_tightPathEdge_iff]
  have hstep : (i + 1) * (r - l) = i * (r - l) + (r - l) := Nat.succ_mul i (r - l)
  omega

/-- Whenever `1 ≤ l < r ≤ n` and `(r - l) ∣ (n - r)`, the canonical hypergraph `ellPath r l n`
satisfies `IsEllPath r l (ellPath r l n)`. -/
theorem isEllPath_ellPath {r l n : ℕ} (hl : 1 ≤ l) (hlr : l < r) (hrn : r ≤ n)
    (hdvd : (r - l) ∣ (n - r)) : IsEllPath r l (ellPath r l n) := by
  refine ⟨hl, hlr, ?_⟩
  let φ : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
  have hφ_edge : ∀ k m : ℕ,
      (tightPathEdge m (Fintype.card (Fin n)) k).map φ.toEmbedding =
        tightPathEdge m n k := by
    intro k m
    ext j
    simp only [mem_map, Equiv.coe_toEmbedding, mem_tightPathEdge_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩
      simpa [φ] using hx
    · intro hj
      exact ⟨φ.symm j, by simpa [φ] using hj, φ.apply_symm_apply j⟩
  let q : ℕ := (n - r) / (r - l)
  have hmul : q * (r - l) = n - r := Nat.div_mul_cancel hdvd
  have ht_len : (q + 1 - 1) * (r - l) + r = Fintype.card (Fin n) := by
    rw [Fintype.card_fin, Nat.add_sub_cancel, hmul, Nat.sub_add_cancel hrn]
  refine ⟨φ, q + 1, Nat.le_add_left 1 q, ht_len, ?_, ?_, ?_⟩
  · rw [edges_ellPath]
    split_ifs with hcond
    · exact image_congr fun i _ ↦ (hφ_edge (i * (r - l)) r).symm
    · exact absurd ⟨hlr, hrn⟩ hcond
  · intro i hi
    rw [hφ_edge, hφ_edge, tightPathEdge_inter_step hlr]
    have hbound : (i + 1) * (r - l) + r ≤ n := ellPath_window_bound hlr hrn hi
    exact card_tightPathEdge (by omega)
  · intro v
    have hpos : 0 < r - l := by omega
    by_cases hcase : v.1 / (r - l) ≤ q
    · have hi_bound : (v.1 / (r - l)) * (r - l) + r ≤ n := by
        have := Nat.mul_le_mul_right (r - l) hcase
        omega
      refine ⟨tightPathEdge r n ((v.1 / (r - l)) * (r - l)),
        mem_ellPath_edges_iff.mpr ⟨hlr, v.1 / (r - l), hi_bound, rfl⟩, ?_⟩
      rw [mem_tightPathEdge_iff]
      have hdiv_le : (v.1 / (r - l)) * (r - l) ≤ v.1 := Nat.div_mul_le_self v.1 (r - l)
      have hlt_add : v.1 < (r - l) * (v.1 / (r - l) + 1) := Nat.lt_mul_div_succ v.1 hpos
      have hcomm : (r - l) * (v.1 / (r - l) + 1) = (v.1 / (r - l)) * (r - l) + (r - l) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm]
      omega
    · have hi_bound : q * (r - l) + r ≤ n := by omega
      refine ⟨tightPathEdge r n (q * (r - l)),
        mem_ellPath_edges_iff.mpr ⟨hlr, q, hi_bound, rfl⟩, ?_⟩
      rw [mem_tightPathEdge_iff]
      have hv_ge : n - r ≤ v.1 := by
        have hgt : q + 1 ≤ v.1 / (r - l) := by omega
        have hmul2 : (q + 1) * (r - l) ≤ (v.1 / (r - l)) * (r - l) :=
          Nat.mul_le_mul_right (r - l) hgt
        have hdiv_le : (v.1 / (r - l)) * (r - l) ≤ v.1 := Nat.div_mul_le_self v.1 (r - l)
        have hexpand : (q + 1) * (r - l) = q * (r - l) + (r - l) := Nat.succ_mul q (r - l)
        omega
      exact ⟨by omega, by have := v.2; omega⟩

/-- Vertex-inflation (`q`-blow-up of vertices into `(3q)`-edges) of a `3`-uniform hypergraph `G`,
replacing every vertex `v : V` by `{v} × Fin q` and every `3`-edge `e ∈ G.edges` by the product
`e ×ˢ Finset.univ` of cardinality `3 * q`. -/
def inflateHypergraph {V : Type*} [DecidableEq V] (q : ℕ) (_hq : 1 ≤ q)
    (G : TauCeti.UniformHypergraph 3 V) : TauCeti.UniformHypergraph (3 * q) (V × Fin q) where
  edges := G.edges.image (fun e ↦ e ×ˢ (univ : Finset (Fin q)))
  edge_card E hE := by
    rcases mem_image.mp hE with ⟨e, he, rfl⟩
    rw [card_product, G.edge_card e he, card_univ, Fintype.card_fin]

/-- Definitional unfolding of `inflateHypergraph`. -/
lemma inflateHypergraph_def {V : Type*} [DecidableEq V] (q : ℕ) (hq : 1 ≤ q)
    (G : TauCeti.UniformHypergraph 3 V) :
    inflateHypergraph q hq G =
      ⟨G.edges.image (fun e ↦ e ×ˢ (univ : Finset (Fin q))),
        fun E hE ↦ by
          rcases mem_image.mp hE with ⟨e, he, rfl⟩
          rw [card_product, G.edge_card e he, card_univ, Fintype.card_fin]⟩ := by
  rfl

/-- Membership characterization of `(inflateHypergraph q hq G).edges`. -/
@[simp, grind =] lemma mem_inflateHypergraph_edges_iff {V : Type*} [DecidableEq V]
    {q : ℕ} {hq : 1 ≤ q} {G : TauCeti.UniformHypergraph 3 V} {E : Finset (V × Fin q)} :
    E ∈ (inflateHypergraph q hq G).edges ↔
      ∃ e ∈ G.edges, E = e ×ˢ (univ : Finset (Fin q)) := by
  rw [inflateHypergraph_def, mem_image]
  exact ⟨fun ⟨e, he, hEq⟩ ↦ ⟨e, he, hEq.symm⟩, fun ⟨e, he, hEq⟩ ↦ ⟨e, he, hEq.symm⟩⟩

private lemma product_univ_fin_injective {V : Type*} {q : ℕ} (hq : 1 ≤ q) :
    Function.Injective (fun e : Finset V ↦ e ×ˢ (univ : Finset (Fin q))) := by
  intro e₁ e₂ hEq
  dsimp only at hEq
  ext v
  have hmem : ∀ e : Finset V, v ∈ e ↔ (v, (⟨0, hq⟩ : Fin q)) ∈ e ×ˢ (univ : Finset (Fin q)) :=
    fun e ↦ by simp
  rw [hmem e₁, hmem e₂, hEq]

/-- Vertex inflation preserves the exact number of hyperedges:
`#(inflateHypergraph q hq G).edges = #G.edges`. -/
@[simp] theorem card_edges_inflateHypergraph {V : Type*} [DecidableEq V] (q : ℕ) (hq : 1 ≤ q)
    (G : TauCeti.UniformHypergraph 3 V) :
    #(inflateHypergraph q hq G).edges = #G.edges := by
  rw [inflateHypergraph_def, card_image_of_injective _ (product_univ_fin_injective hq)]

/-- Vertex-inflation arrow transfer: if `G` arrows the `3`-uniform tight path `tightPath 3 m` in
`s` colors and `n ≤ q * m` (`1 ≤ q`), then `inflateHypergraph q hq G` arrows the `(3q)`-uniform
`(2q)`-path `ellPath (3 * q) (2 * q) n` in `s` colors. -/
theorem IsSizeRamsey.inflateHypergraph_ellPath {V : Type*} [DecidableEq V] {q m n s : ℕ}
    (hq : 1 ≤ q) {G : TauCeti.UniformHypergraph 3 V}
    (hG : IsSizeRamsey G (tightPath 3 m) s) (hnm : n ≤ q * m) :
    IsSizeRamsey (inflateHypergraph q hq G) (ellPath (3 * q) (2 * q) n) s := by
  rw [isSizeRamsey_iff] at hG ⊢
  intro c'
  let c : G.edges → Fin s := fun e ↦
    c' ⟨e.1 ×ˢ (univ : Finset (Fin q)), mem_inflateHypergraph_edges_iff.mpr ⟨e.1, e.2, rfl⟩⟩
  obtain ⟨col, f, hf⟩ := hG c
  have hdiv_lt : ∀ j : Fin n, j.1 / q < m := fun j ↦
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (lt_of_lt_of_le j.2 (by rw [Nat.mul_comm]; exact hnm))
  let g : Fin n ↪ V × Fin q :=
    ⟨fun j ↦ (f ⟨j.1 / q, hdiv_lt j⟩, ⟨j.1 % q, Nat.mod_lt j.1 (by omega)⟩), by
      intro j₁ j₂ hEq
      have h1 : (⟨j₁.1 / q, hdiv_lt j₁⟩ : Fin m) = ⟨j₂.1 / q, hdiv_lt j₂⟩ :=
        f.injective (Prod.mk.inj hEq).1
      have hdiv : j₁.1 / q = j₂.1 / q := congrArg Fin.val h1
      have hmod : j₁.1 % q = j₂.1 % q := congrArg Fin.val (Prod.mk.inj hEq).2
      exact Fin.ext (by
        rw [← Nat.div_add_mod j₁.1 q, ← Nat.div_add_mod j₂.1 q, hdiv, hmod])⟩
  refine ⟨col, g, fun E hE ↦ ?_⟩
  rcases mem_ellPath_edges_iff.mp hE with ⟨_, i, hi, rfl⟩
  have hsub : 3 * q - 2 * q = q := by omega
  rw [hsub] at hi ⊢
  have him : i + 3 ≤ m := by
    have hmul : (i + 3) * q ≤ m * q := by
      have : i * q + 3 * q = (i + 3) * q := (Nat.add_mul i 3 q).symm
      have : q * m = m * q := Nat.mul_comm q m
      omega
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  let e₀ : Finset (Fin m) := tightPathEdge 3 m i
  have he₀ : e₀ ∈ (tightPath 3 m).edges :=
    mem_tightPath_edges_iff.mpr ⟨i, him, rfl⟩
  rcases mem_colorSubhypergraph_edges_iff.mp (hf e₀ he₀) with ⟨heG, hcol⟩
  have hmap_eq : (tightPathEdge (3 * q) n (i * q)).map g =
      (e₀.map f) ×ˢ (univ : Finset (Fin q)) := by
    ext ⟨v, r⟩
    simp only [mem_map, mem_product, mem_univ, and_true,
      mem_tightPathEdge_iff, e₀, g]
    constructor
    · rintro ⟨j, ⟨hj₁, hj₂⟩, hEq⟩
      obtain ⟨rfl, _⟩ := Prod.mk.inj hEq
      refine ⟨⟨j.1 / q, hdiv_lt j⟩, ⟨?_, ?_⟩, rfl⟩
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr hj₁
      · refine (Nat.div_lt_iff_lt_mul (by omega)).mpr ?_
        have : (i + 3) * q = i * q + 3 * q := Nat.add_mul i 3 q
        omega
    · rintro ⟨⟨a, ha⟩, ⟨ha₁, ha₂⟩, rfl⟩
      dsimp only at ha₁ ha₂
      have hlt_n : a * q + r.1 < i * q + 3 * q := by
        have hr_lt := r.2
        have hstep : a + 1 ≤ i + 3 := by omega
        have hmul := Nat.mul_le_mul_right q hstep
        have : (a + 1) * q = a * q + q := Nat.succ_mul a q
        have : (i + 3) * q = i * q + 3 * q := Nat.add_mul i 3 q
        omega
      let j : Fin n := ⟨a * q + r.1, lt_of_lt_of_le hlt_n hi⟩
      have hj_div : j.1 / q = a := by
        dsimp [j]
        rw [Nat.mul_comm a q, Nat.mul_add_div (by omega), Nat.div_eq_zero_iff.mpr (Or.inr r.2),
          Nat.add_zero]
      have hj_mod : j.1 % q = r.1 := by
        dsimp [j]
        rw [Nat.mul_comm a q, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
      refine ⟨j, ⟨?_, hlt_n⟩, Prod.ext ?_ (Fin.ext hj_mod)⟩
      · dsimp [j]
        have hmul : i * q ≤ a * q := Nat.mul_le_mul_right q ha₁
        omega
      · exact congrArg f (Fin.ext hj_div)
  rw [hmap_eq]
  exact mem_colorSubhypergraph_edges_iff.mpr
    ⟨mem_inflateHypergraph_edges_iff.mpr ⟨e₀.map f, heG, rfl⟩, hcol⟩

/-- **Vertex-inflation size-Ramsey reduction**: for every uniformity `r ≥ 3` divisible by `3`,
`1 ≤ s`, and vertex count `n`,
`sizeRamsey s (ellPath r (2 * r / 3) n) ≤ sizeRamsey s (tightPath 3 (n / (r / 3) + 1))`. -/
theorem sizeRamsey_ellPath_two_thirds_le {r s : ℕ} (hr : 3 ≤ r) (hdvd : 3 ∣ r) (hs : 1 ≤ s)
    (n : ℕ) :
    sizeRamsey s (ellPath r (2 * r / 3) n) ≤
      sizeRamsey s (tightPath 3 (n / (r / 3) + 1)) := by
  rcases hdvd with ⟨q, rfl⟩
  have hq : 1 ≤ q := by omega
  have h2q : 2 * (3 * q) / 3 = 2 * q := by omega
  have hq3 : 3 * q / 3 = q := by omega
  rw [h2q, hq3]
  obtain ⟨N, G, hG, hcard⟩ := exists_isSizeRamsey_card_edges_eq_sizeRamsey hs
    (tightPath 3 (n / q + 1))
  have hnm : n ≤ q * (n / q + 1) := (Nat.lt_mul_div_succ n (by omega)).le
  have hinf := hG.inflateHypergraph_ellPath hq hnm
  calc sizeRamsey s (ellPath (3 * q) (2 * q) n)
      ≤ #(inflateHypergraph q hq G).edges := sizeRamsey_le_card_edges hinf
    _ = #G.edges := card_edges_inflateHypergraph q hq G
    _ = sizeRamsey s (tightPath 3 (n / q + 1)) := hcard

/-- Degenerate `r = 0` evaluation of `sizeRamsey s (ellPath 0 0 n)` when `1 ≤ s`. -/
@[simp] theorem sizeRamsey_ellPath_zero {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    sizeRamsey s (ellPath 0 0 n) = 0 := by
  apply sizeRamsey_eq_zero_of_edges_empty hs
  rw [ellPath_eq_empty_of_ge le_rfl, TauCeti.UniformHypergraph.edges_empty]

end EllPath

/-! ### 3. Connectors on $2$-Colored $3$-Uniform Hypergraphs -/

section Connectors

variable {W : Type*} [DecidableEq W]

/-- A **`(2, 2)`-connector** of color `col : Fin 2` between vertex clusters `A, B : Finset W` in a
`2`-colored `3`-uniform hypergraph `(H, c)`: four vertices `x₁, x₂ ∈ A` and `y₁, y₂ ∈ B` such that
both `{x₁, x₂, y₁}` and `{y₁, y₂, x₁}` are `col`-colored hyperedges of `H`. -/
structure Conn22 (H : TauCeti.UniformHypergraph 3 W) (c : H.edges → Fin 2) (col : Fin 2)
    (A B : Finset W) where
  /-- First and second vertices in cluster `A`, and first and second vertices in cluster `B`. -/
  (x₁ x₂ y₁ y₂ : W)
  /-- Cluster memberships `x₁ ∈ A`, `x₂ ∈ A`, `y₁ ∈ B`, `y₂ ∈ B`. -/
  (hx₁ : x₁ ∈ A) (hx₂ : x₂ ∈ A) (hy₁ : y₁ ∈ B) (hy₂ : y₂ ∈ B)
  /-- Monochromaticity of `{x₁, x₂, y₁}` and `{y₁, y₂, x₁}` in color `col`. -/
  (hedge₁ : ({x₁, x₂, y₁} : Finset W) ∈ (colorSubhypergraph H c col).edges)
  (hedge₂ : ({y₁, y₂, x₁} : Finset W) ∈ (colorSubhypergraph H c col).edges)

/-- The vertex footprint `{x₁, x₂, y₁, y₂}` of a `(2, 2)`-connector `conn`. -/
def Conn22.vertexSet {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2} {col : Fin 2}
    {A B : Finset W} (conn : Conn22 H c col A B) : Finset W :=
  {conn.x₁, conn.x₂, conn.y₁, conn.y₂}

/-- Definitional unfolding of `Conn22.vertexSet`. -/
lemma Conn22.vertexSet_def {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2}
    {col : Fin 2} {A B : Finset W} (conn : Conn22 H c col A B) :
    conn.vertexSet = {conn.x₁, conn.x₂, conn.y₁, conn.y₂} := by rfl

/-- Every vertex of a `(2, 2)`-connector between `A` and `B` lies in `A ∪ B`. -/
lemma Conn22.vertexSet_subset_union {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2}
    {col : Fin 2} {A B : Finset W} (conn : Conn22 H c col A B) :
    conn.vertexSet ⊆ A ∪ B := by
  intro w hw
  rw [Conn22.vertexSet_def] at hw
  simp only [mem_insert, mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl
  exacts [mem_union_left _ conn.hx₁, mem_union_left _ conn.hx₂,
    mem_union_right _ conn.hy₁, mem_union_right _ conn.hy₂]

/-- Distinctness `x₁ ≠ x₂` of the two `A`-vertices in any `(2, 2)`-connector. -/
lemma Conn22.x₁_ne_x₂ {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2} {col : Fin 2}
    {A B : Finset W} (conn : Conn22 H c col A B) : conn.x₁ ≠ conn.x₂ := by
  intro hEq
  have hcard := (colorSubhypergraph H c col).edge_card _ conn.hedge₁
  rw [hEq, insert_idem] at hcard
  have hle : #({conn.x₂, conn.y₁} : Finset W) ≤ 2 := card_le_two
  omega

/-- Distinctness `y₁ ≠ y₂` of the two `B`-vertices in any `(2, 2)`-connector. -/
lemma Conn22.y₁_ne_y₂ {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2} {col : Fin 2}
    {A B : Finset W} (conn : Conn22 H c col A B) : conn.y₁ ≠ conn.y₂ := by
  intro hEq
  have hcard := (colorSubhypergraph H c col).edge_card _ conn.hedge₂
  rw [hEq, insert_idem] at hcard
  have hle : #({conn.y₂, conn.x₁} : Finset W) ≤ 2 := card_le_two
  omega

/-- Symmetry of `(2, 2)`-connectors: swapping `(x₁, x₂)` with `(y₁, y₂)` turns a `(2, 2)`-connector
between `A` and `B` into a `(2, 2)`-connector between `B` and `A` with the same `vertexSet`. -/
def Conn22.symm {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2} {col : Fin 2}
    {A B : Finset W} (conn : Conn22 H c col A B) : Conn22 H c col B A :=
  ⟨conn.y₁, conn.y₂, conn.x₁, conn.x₂, conn.hy₁, conn.hy₂, conn.hx₁, conn.hx₂,
    conn.hedge₂, conn.hedge₁⟩

/-- `Conn22.symm` preserves `vertexSet`. -/
@[simp] lemma Conn22.vertexSet_symm {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2}
    {col : Fin 2} {A B : Finset W} (conn : Conn22 H c col A B) :
    conn.symm.vertexSet = conn.vertexSet := by
  ext w; simp only [Conn22.vertexSet_def, Conn22.symm, mem_insert, mem_singleton]; tauto

/-- A **`(2, 1, 2)`-connector** of color `col : Fin 2` between clusters `A` and `B` through `C` in
a `2`-colored `3`-uniform hypergraph `(H, c)`: five vertices `x₁, x₂ ∈ A`, `z ∈ C`, and
`y₁, y₂ ∈ B` such that `{x₁, x₂, z}`, `{x₁, z, y₁}`, and `{z, y₁, y₂}` are `col`-colored hyperedges
of `H`. -/
structure Conn212 (H : TauCeti.UniformHypergraph 3 W) (c : H.edges → Fin 2) (col : Fin 2)
    (A B C : Finset W) where
  /-- Endpoint vertices `x₁, x₂` in `A`, bridge vertex `z` in `C`, and `y₁, y₂` in `B`. -/
  (x₁ x₂ z y₁ y₂ : W)
  /-- Cluster memberships `x₁ ∈ A`, `x₂ ∈ A`, `z ∈ C`, `y₁ ∈ B`, `y₂ ∈ B`. -/
  (hx₁ : x₁ ∈ A) (hx₂ : x₂ ∈ A) (hz : z ∈ C) (hy₁ : y₁ ∈ B) (hy₂ : y₂ ∈ B)
  /-- Monochromaticity of `{x₁, x₂, z}`, `{x₁, z, y₁}`, and `{z, y₁, y₂}` in color `col`. -/
  (hedge₁ : ({x₁, x₂, z} : Finset W) ∈ (colorSubhypergraph H c col).edges)
  (hedge₂ : ({x₁, z, y₁} : Finset W) ∈ (colorSubhypergraph H c col).edges)
  (hedge₃ : ({z, y₁, y₂} : Finset W) ∈ (colorSubhypergraph H c col).edges)

/-- The vertex footprint `{x₁, x₂, z, y₁, y₂}` of a `(2, 1, 2)`-connector `conn`. -/
def Conn212.vertexSet {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2} {col : Fin 2}
    {A B C : Finset W} (conn : Conn212 H c col A B C) : Finset W :=
  {conn.x₁, conn.x₂, conn.z, conn.y₁, conn.y₂}

/-- Definitional unfolding of `Conn212.vertexSet`. -/
lemma Conn212.vertexSet_def {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2}
    {col : Fin 2} {A B C : Finset W} (conn : Conn212 H c col A B C) :
    conn.vertexSet = {conn.x₁, conn.x₂, conn.z, conn.y₁, conn.y₂} := by rfl

/-- Every vertex of a `(2, 1, 2)`-connector between `A` and `B` through `C` lies in `A ∪ B ∪ C`. -/
lemma Conn212.vertexSet_subset_union {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2}
    {col : Fin 2} {A B C : Finset W} (conn : Conn212 H c col A B C) :
    conn.vertexSet ⊆ A ∪ B ∪ C := by
  intro w hw
  rw [Conn212.vertexSet_def] at hw
  simp only [mem_insert, mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  exacts [mem_union_left _ (mem_union_left _ conn.hx₁),
    mem_union_left _ (mem_union_left _ conn.hx₂), mem_union_right _ conn.hz,
    mem_union_left _ (mem_union_right _ conn.hy₁), mem_union_left _ (mem_union_right _ conn.hy₂)]

/-- Distinctness `x₁ ≠ x₂` of the two `A`-vertices in any `(2, 1, 2)`-connector. -/
lemma Conn212.x₁_ne_x₂ {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2} {col : Fin 2}
    {A B C : Finset W} (conn : Conn212 H c col A B C) : conn.x₁ ≠ conn.x₂ := by
  intro hEq
  have hcard := (colorSubhypergraph H c col).edge_card _ conn.hedge₁
  rw [hEq, insert_idem] at hcard
  have hle : #({conn.x₂, conn.z} : Finset W) ≤ 2 := card_le_two
  omega

/-- Distinctness `y₁ ≠ y₂` of the two `B`-vertices in any `(2, 1, 2)`-connector. -/
lemma Conn212.y₁_ne_y₂ {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2} {col : Fin 2}
    {A B C : Finset W} (conn : Conn212 H c col A B C) : conn.y₁ ≠ conn.y₂ := by
  intro hEq
  have hcard := (colorSubhypergraph H c col).edge_card _ conn.hedge₃
  have hset : ({conn.z, conn.y₁, conn.y₂} : Finset W) = {conn.z, conn.y₂} := by
    rw [hEq]; ext w; simp only [mem_insert, mem_singleton]; tauto
  rw [hset] at hcard
  have hle : #({conn.z, conn.y₂} : Finset W) ≤ 2 := card_le_two
  omega

/-- Symmetry of `(2, 1, 2)`-connectors: swapping `(x₁, x₂)` with `(y₁, y₂)` while fixing `z` turns
a `(2, 1, 2)`-connector between `A` and `B` through `C` into one between `B` and `A` through `C`. -/
def Conn212.symm {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2} {col : Fin 2}
    {A B C : Finset W} (conn : Conn212 H c col A B C) : Conn212 H c col B A C where
  x₁ := conn.y₁
  x₂ := conn.y₂
  z := conn.z
  y₁ := conn.x₁
  y₂ := conn.x₂
  hx₁ := conn.hy₁
  hx₂ := conn.hy₂
  hz := conn.hz
  hy₁ := conn.hx₁
  hy₂ := conn.hx₂
  hedge₁ := by
    have hset : ({conn.y₁, conn.y₂, conn.z} : Finset W) = {conn.z, conn.y₁, conn.y₂} := by
      ext w; simp only [mem_insert, mem_singleton]; tauto
    rw [hset]; exact conn.hedge₃
  hedge₂ := by
    have hset : ({conn.y₁, conn.z, conn.x₁} : Finset W) = {conn.x₁, conn.z, conn.y₁} := by
      ext w; simp only [mem_insert, mem_singleton]; tauto
    rw [hset]; exact conn.hedge₂
  hedge₃ := by
    have hset : ({conn.z, conn.x₁, conn.x₂} : Finset W) = {conn.x₁, conn.x₂, conn.z} := by
      ext w; simp only [mem_insert, mem_singleton]; tauto
    rw [hset]; exact conn.hedge₁

/-- `Conn212.symm` preserves `vertexSet`. -/
@[simp] lemma Conn212.vertexSet_symm {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2}
    {col : Fin 2} {A B C : Finset W} (conn : Conn212 H c col A B C) :
    conn.symm.vertexSet = conn.vertexSet := by
  ext w; simp only [Conn212.vertexSet_def, Conn212.symm, mem_insert, mem_singleton]; tauto

/-- Existence of a `(2, 2)`-connector of color `col` between clusters `A` and `B`. -/
def HasConn22 (H : TauCeti.UniformHypergraph 3 W) (c : H.edges → Fin 2) (col : Fin 2)
    (A B : Finset W) : Prop :=
  Nonempty (Conn22 H c col A B)

/-- Definitional unfolding of `HasConn22`. -/
lemma hasConn22_def (H : TauCeti.UniformHypergraph 3 W) (c : H.edges → Fin 2) (col : Fin 2)
    (A B : Finset W) : HasConn22 H c col A B = Nonempty (Conn22 H c col A B) := by rfl

/-- Characterization of `HasConn22`. -/
@[simp, grind =] lemma hasConn22_iff {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2}
    {col : Fin 2} {A B : Finset W} :
    HasConn22 H c col A B ↔ Nonempty (Conn22 H c col A B) := Iff.rfl

/-- Symmetry of `HasConn22`. -/
theorem HasConn22.symm {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2} {col : Fin 2}
    {A B : Finset W} (h : HasConn22 H c col A B) : HasConn22 H c col B A :=
  let ⟨conn⟩ := h; ⟨conn.symm⟩

/-- Commutativity of `HasConn22` in the two clusters `A` and `B`. -/
theorem hasConn22_comm {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2} {col : Fin 2}
    {A B : Finset W} : HasConn22 H c col A B ↔ HasConn22 H c col B A :=
  ⟨HasConn22.symm, HasConn22.symm⟩

/-- Existence of a `(2, 1, 2)`-connector of color `col` between clusters `A` and `B` through `C`. -/
def HasConn212 (H : TauCeti.UniformHypergraph 3 W) (c : H.edges → Fin 2) (col : Fin 2)
    (A B C : Finset W) : Prop :=
  Nonempty (Conn212 H c col A B C)

/-- Definitional unfolding of `HasConn212`. -/
lemma hasConn212_def (H : TauCeti.UniformHypergraph 3 W) (c : H.edges → Fin 2) (col : Fin 2)
    (A B C : Finset W) : HasConn212 H c col A B C = Nonempty (Conn212 H c col A B C) := by rfl

/-- Characterization of `HasConn212`. -/
@[simp, grind =] lemma hasConn212_iff {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2}
    {col : Fin 2} {A B C : Finset W} :
    HasConn212 H c col A B C ↔ Nonempty (Conn212 H c col A B C) := Iff.rfl

/-- Symmetry of `HasConn212` under swapping the endpoint clusters `A` and `B`. -/
theorem HasConn212.symm {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2} {col : Fin 2}
    {A B C : Finset W} (h : HasConn212 H c col A B C) : HasConn212 H c col B A C :=
  let ⟨conn⟩ := h; ⟨conn.symm⟩

/-- Commutativity of `HasConn212` in the endpoint clusters `A` and `B`. -/
theorem hasConn212_comm {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2} {col : Fin 2}
    {A B C : Finset W} : HasConn212 H c col A B C ↔ HasConn212 H c col B A C :=
  ⟨HasConn212.symm, HasConn212.symm⟩

/-- Existence of a **`(6, 6)`-connector** of color `col` between clusters `A` and `B`: three
pairwise vertex-disjoint `(2, 2)`-connectors of color `col` between `A` and `B`. -/
def HasConn66 (H : TauCeti.UniformHypergraph 3 W) (c : H.edges → Fin 2) (col : Fin 2)
    (A B : Finset W) : Prop :=
  ∃ cs : Fin 3 → Conn22 H c col A B,
    Pairwise fun i j : Fin 3 ↦ Disjoint (cs i).vertexSet (cs j).vertexSet

/-- Definitional unfolding of `HasConn66`. -/
lemma hasConn66_def (H : TauCeti.UniformHypergraph 3 W) (c : H.edges → Fin 2) (col : Fin 2)
    (A B : Finset W) :
    HasConn66 H c col A B =
      ∃ cs : Fin 3 → Conn22 H c col A B,
        Pairwise fun i j : Fin 3 ↦ Disjoint (cs i).vertexSet (cs j).vertexSet := by rfl

/-- Characterization of `HasConn66`. -/
@[simp, grind =] lemma hasConn66_iff {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2}
    {col : Fin 2} {A B : Finset W} :
    HasConn66 H c col A B ↔
      ∃ cs : Fin 3 → Conn22 H c col A B,
        Pairwise fun i j : Fin 3 ↦ Disjoint (cs i).vertexSet (cs j).vertexSet := Iff.rfl

/-- Every `(6, 6)`-connector yields at least one `(2, 2)`-connector. -/
lemma HasConn66.hasConn22 {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2} {col : Fin 2}
    {A B : Finset W} (h : HasConn66 H c col A B) : HasConn22 H c col A B :=
  let ⟨cs, _⟩ := h; ⟨cs 0⟩

/-- Symmetry of `HasConn66` under swapping clusters `A` and `B`. -/
theorem HasConn66.symm {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2} {col : Fin 2}
    {A B : Finset W} (h : HasConn66 H c col A B) : HasConn66 H c col B A := by
  rcases h with ⟨cs, hdisj⟩
  exact ⟨fun i ↦ (cs i).symm, fun i j hij ↦ by simpa using hdisj hij⟩

/-- Commutativity of `HasConn66` in the two clusters `A` and `B`. -/
theorem hasConn66_comm {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2} {col : Fin 2}
    {A B : Finset W} : HasConn66 H c col A B ↔ HasConn66 H c col B A :=
  ⟨HasConn66.symm, HasConn66.symm⟩

/-- Existence of a **`(6, 3, 6)`-connector** of color `col` between clusters `A` and `B` through
`C`: three pairwise vertex-disjoint `(2, 1, 2)`-connectors of color `col` between `A` and `B`
through `C`. -/
def HasConn636 (H : TauCeti.UniformHypergraph 3 W) (c : H.edges → Fin 2) (col : Fin 2)
    (A B C : Finset W) : Prop :=
  ∃ cs : Fin 3 → Conn212 H c col A B C,
    Pairwise fun i j : Fin 3 ↦ Disjoint (cs i).vertexSet (cs j).vertexSet

/-- Definitional unfolding of `HasConn636`. -/
lemma hasConn636_def (H : TauCeti.UniformHypergraph 3 W) (c : H.edges → Fin 2) (col : Fin 2)
    (A B C : Finset W) :
    HasConn636 H c col A B C =
      ∃ cs : Fin 3 → Conn212 H c col A B C,
        Pairwise fun i j : Fin 3 ↦ Disjoint (cs i).vertexSet (cs j).vertexSet := by rfl

/-- Characterization of `HasConn636`. -/
@[simp, grind =] lemma hasConn636_iff {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2}
    {col : Fin 2} {A B C : Finset W} :
    HasConn636 H c col A B C ↔
      ∃ cs : Fin 3 → Conn212 H c col A B C,
        Pairwise fun i j : Fin 3 ↦ Disjoint (cs i).vertexSet (cs j).vertexSet := Iff.rfl

/-- Every `(6, 3, 6)`-connector yields at least one `(2, 1, 2)`-connector. -/
lemma HasConn636.hasConn212 {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2}
    {col : Fin 2} {A B C : Finset W} (h : HasConn636 H c col A B C) :
    HasConn212 H c col A B C :=
  let ⟨cs, _⟩ := h; ⟨cs 0⟩

/-- Symmetry of `HasConn636` under swapping endpoint clusters `A` and `B`. -/
theorem HasConn636.symm {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2} {col : Fin 2}
    {A B C : Finset W} (h : HasConn636 H c col A B C) : HasConn636 H c col B A C := by
  rcases h with ⟨cs, hdisj⟩
  exact ⟨fun i ↦ (cs i).symm, fun i j hij ↦ by simpa using hdisj hij⟩

/-- Commutativity of `HasConn636` in the endpoint clusters `A` and `B`. -/
theorem hasConn636_comm {H : TauCeti.UniformHypergraph 3 W} {c : H.edges → Fin 2} {col : Fin 2}
    {A B C : Finset W} : HasConn636 H c col A B C ↔ HasConn636 H c col B A C :=
  ⟨HasConn636.symm, HasConn636.symm⟩

/-- Non-vacuity witness on `Fin 3 × Fin 6`: in the monochromatic `3`-uniform complete hypergraph,
clusters `{0} ×ˢ univ` and `{1} ×ˢ univ` admit a `(6, 6)`-connector, and together with `{2} ×ˢ univ`
admit a `(6, 3, 6)`-connector. -/
theorem hasConn66_and_hasConn636_complete_witness :
    let H := TauCeti.UniformHypergraph.complete 3 (Fin 3 × Fin 6)
    let c : H.edges → Fin 2 := fun _ ↦ 0
    let cl : Fin 3 → Finset (Fin 3 × Fin 6) := fun a ↦ ({a} : Finset (Fin 3)) ×ˢ univ
    HasConn66 H c 0 (cl 0) (cl 1) ∧ HasConn636 H c 0 (cl 0) (cl 1) (cl 2) := by
  dsimp only
  have htr : ∀ {p q r : Fin 3 × Fin 6}, p ≠ q → p ≠ r → q ≠ r →
      ({p, q, r} : Finset (Fin 3 × Fin 6)) ∈
        (colorSubhypergraph (TauCeti.UniformHypergraph.complete 3 (Fin 3 × Fin 6))
          (fun _ ↦ (0 : Fin 2)) 0).edges := fun hpq hpr hqr ↦
    mem_colorSubhypergraph_edges_iff.mpr ⟨TauCeti.UniformHypergraph.mem_edges_complete.mpr
      (by rw [card_insert_of_notMem (by simp [hpq, hpr]), card_pair hqr]), rfl⟩
  have h1 : ∀ {a₁ a₂ : Fin 3} {b₁ b₂ : Fin 6}, a₁ ≠ a₂ → (a₁, b₁) ≠ (a₂, b₂) :=
    fun h hEq ↦ h (Prod.mk.inj hEq).1
  have h2 : ∀ {a : Fin 3} {b₁ b₂ : Fin 6}, b₁ ≠ b₂ → (a, b₁) ≠ (a, b₂) :=
    fun h hEq ↦ h (Prod.mk.inj hEq).2
  constructor
  · refine ⟨fun i ↦
      let b₀ : Fin 6 := ⟨2 * i.1, by omega⟩; let b₁ : Fin 6 := ⟨2 * i.1 + 1, by omega⟩
      ⟨(0, b₀), (0, b₁), (1, b₀), (1, b₁), by simp, by simp, by simp, by simp,
        htr (h2 (by intro h; have := congrArg Fin.val h; dsimp [b₀, b₁] at this; omega))
          (h1 (by decide)) (h1 (by decide)),
        htr (h2 (by intro h; have := congrArg Fin.val h; dsimp [b₀, b₁] at this; omega))
          (h1 (by decide)) (h1 (by decide))⟩, fun i j hij ↦ disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_⟩
    simp only [Conn22.vertexSet_def, mem_insert, mem_singleton] at hw₁ hw₂
    rcases hw₁ with rfl | rfl | rfl | rfl <;> rcases hw₂ with h | h | h | h <;>
      exact hij (Fin.ext
        (by have := congrArg (fun x : Fin 3 × Fin 6 ↦ x.2.1) h; dsimp at this; omega))
  · refine ⟨fun i ↦
      let b₀ : Fin 6 := ⟨2 * i.1, by omega⟩; let b₁ : Fin 6 := ⟨2 * i.1 + 1, by omega⟩
      ⟨(0, b₀), (0, b₁), (2, b₀), (1, b₀), (1, b₁), by simp, by simp, by simp, by simp, by simp,
        htr (h2 (by intro h; have := congrArg Fin.val h; dsimp [b₀, b₁] at this; omega))
          (h1 (by decide)) (h1 (by decide)),
        htr (h1 (by decide)) (h1 (by decide)) (h1 (by decide)),
        htr (h1 (by decide)) (h1 (by decide))
          (h2 (by intro h; have := congrArg Fin.val h; dsimp [b₀, b₁] at this; omega))⟩,
      fun i j hij ↦ disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_⟩
    simp only [Conn212.vertexSet_def, mem_insert, mem_singleton] at hw₁ hw₂
    rcases hw₁ with rfl | rfl | rfl | rfl | rfl <;> rcases hw₂ with h | h | h | h | h <;>
      exact hij (Fin.ext
        (by have := congrArg (fun x : Fin 3 × Fin 6 ↦ x.2.1) h; dsimp at this; omega))

end Connectors

end Papers.arxiv_1907_08086
