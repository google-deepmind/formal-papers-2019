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

public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Papers.arxiv_1907_08086.Defs
public import Papers.arxiv_1907_08086.PseudorandomGraph
public import Papers.arxiv_1907_08086.TwoThreeGraph

/-!
# Graph Powers, Blow-Up Triangle Hypergraphs, Auxiliary `(2,3)`-Graphs, and Connector Cleanup

This module formalizes the host hypergraph construction, monochromatic cluster extraction,
auxiliary `(2,3)`-graph tight-path embedding, and connector-deletion cleanup under standard Lean
axioms for *The size-Ramsey number of 3-uniform tight paths* by Han, Kohayakawa, Letzter, Mota,
and Parczyk (`arXiv:1907.08086v3`, *Advances in Combinatorics* 2021:5):
1. `graphPower` degree bounds, `graphBlowup`, `triangleHypergraph`, `clusterFinset`,
   and degree/edge bounds;
2. `exists_majority_mono_clusters_blowup` and `exists_majority_mono_clusters`;
3. `auxTwoThreeGraph`, `exists_tightPath_of_auxTwoThreePath`, and
   `not_hasConn_of_alternating_no_transversal`;
4. `exists_clean_cluster_sequence` and `pathGraph_four_connectors_witness`.

## Main declarations

- `Papers.arxiv_1907_08086.graphPower_degree_le_sum`, `graphPower_degree_le`, `graphBlowup`,
  `triangleHypergraph`, `clusterFinset`, `degree_triangleHypergraph_graphBlowup_le`,
  `maxDegree_triangleHypergraph_graphBlowup_le`, `card_edges_triangleHypergraph_graphBlowup_le`
- `Papers.arxiv_1907_08086.exists_majority_mono_clusters_blowup`, `exists_majority_mono_clusters`
- `Papers.arxiv_1907_08086.auxTwoThreeGraph`, `exists_tightPath_of_auxTwoThreePath`,
  `not_hasConn_of_alternating_no_transversal`, `exists_clean_cluster_sequence`

## Source correspondence

- `tight.tex` (`arXiv:1907.08086v3`), Section 4: host construction (lines 543–552),
  Ramsey clusters (lines 555–563), auxiliary $(2,3)$-graph $F$ (lines 631–648), and connector
  cleanup along $P_{\ell n}^k$ (lines 672–712).

## Formalization notes

None.
-/

public section

open Finset BigOperators

namespace Papers.arxiv_1907_08086

/-! ### 1. Graph Powers, Blow-Ups, and Triangle Hypergraphs -/

section HostHypergraph

/-- Any walk `w : G.Walk u v` of length at most `k` between distinct vertices `u ≠ v` witnesses
adjacency in `G.graphPower k`. -/
theorem graphPower_adj_of_walk {V : Type*} {G : SimpleGraph V} {k : ℕ} {u v : V}
    (huv : u ≠ v) (w : G.Walk u v) (hw : w.length ≤ k) : (graphPower G k).Adj u v :=
  graphPower_adj.mpr ⟨huv, (SimpleGraph.edist_le w).trans (Nat.cast_le.mpr hw)⟩

private lemma exists_walk_of_step_adj {V : Type*} {G : SimpleGraph V} {m : ℕ}
    {v : Fin m → V} (hstep : ∀ (i : Fin m) (h : i.1 + 1 < m), G.Adj (v i) (v ⟨i.1 + 1, h⟩)) :
    ∀ (d a : ℕ) (had : a + d < m), ∃ w : G.Walk (v ⟨a, by omega⟩) (v ⟨a + d, had⟩), w.length = d
  | 0, a, had => by
    have hEq : (⟨a + 0, had⟩ : Fin m) = ⟨a, by omega⟩ := Fin.ext (Nat.add_zero a)
    exact ⟨hEq ▸ SimpleGraph.Walk.nil, by cases hEq; rfl⟩
  | d + 1, a, had => by
    obtain ⟨w₀, hw₀⟩ := exists_walk_of_step_adj hstep d a (by omega)
    have hEq : (⟨a + (d + 1), had⟩ : Fin m) = ⟨a + d + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    exact ⟨hEq ▸ w₀.concat (hstep ⟨a + d, by omega⟩ (by omega)), by cases hEq; simp [hw₀]⟩

/-- Along an injective vertex sequence `v : Fin m → V` whose consecutive entries are adjacent in
`G`, any two distinct indices within distance at most `k` have adjacent images in
`G.graphPower k`. -/
theorem graphPower_adj_of_step_adj {V : Type*} {G : SimpleGraph V} {m k : ℕ}
    {v : Fin m → V} (hinj : Function.Injective v)
    (hstep : ∀ (i : Fin m) (h : i.1 + 1 < m), G.Adj (v i) (v ⟨i.1 + 1, h⟩))
    {i j : Fin m} (hij : i ≠ j) (hik : i.1 ≤ j.1 + k ∧ j.1 ≤ i.1 + k) :
    (graphPower G k).Adj (v i) (v j) := by
  rcases le_or_gt i.1 j.1 with hle | hgt
  · obtain ⟨w, hw⟩ := exists_walk_of_step_adj hstep (j.1 - i.1) i.1 (by omega)
    have hj : (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
    exact graphPower_adj_of_walk (hinj.ne hij) (w.copy rfl (congrArg v hj))
      (by rw [SimpleGraph.Walk.length_copy, hw]; omega)
  · obtain ⟨w, hw⟩ := exists_walk_of_step_adj hstep (i.1 - j.1) j.1 (by omega)
    have hi : (⟨j.1 + (i.1 - j.1), by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
    exact graphPower_adj_of_walk (hinj.ne hij) (w.copy rfl (congrArg v hi)).reverse
      (by rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_copy, hw]; omega)

/-- Any alternating path `IsAlternatingPath G A v` induces `G.graphPower k` edges between all
distinct indices within distance at most `k`. -/
theorem IsAlternatingPath.graphPower_adj {V : Type*} {G : SimpleGraph V} {r m k : ℕ}
    {A : Fin (r + 1) → Finset V} {v : Fin m → V} (hv : IsAlternatingPath G A v)
    {i j : Fin m} (hij : i ≠ j) (hik : i.1 ≤ j.1 + k ∧ j.1 ≤ i.1 + k) :
    (graphPower G k).Adj (v i) (v j) := graphPower_adj_of_step_adj hv.1 hv.2.1 hij hik

private def reachExact {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ → V → Finset V
  | 0, v => {v}
  | d + 1, v => (G.neighborFinset v).biUnion (reachExact G d)

private lemma mem_reachExact_of_walk {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    ∀ {d : ℕ} {v u : V} (w : G.Walk v u), w.length = d → u ∈ reachExact G d v
  | 0, _, _, w, hw => by cases w.eq_of_length_eq_zero hw; simp [reachExact]
  | d + 1, _, _, .cons hadj p, hw => by
    simp only [SimpleGraph.Walk.length_cons, Nat.add_right_cancel_iff] at hw
    exact mem_biUnion.mpr ⟨_, (G.mem_neighborFinset _ _).mpr hadj, mem_reachExact_of_walk p hw⟩

private lemma card_reachExact_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {b : ℕ} (hmax : G.maxDegree ≤ b) :
    ∀ (d : ℕ) (v : V), #(reachExact G d v) ≤ b ^ d
  | 0, v => by simp [reachExact]
  | d + 1, v => by
    calc #(reachExact G (d + 1) v)
        ≤ ∑ _x ∈ G.neighborFinset v, b ^ d :=
          card_biUnion_le.trans (sum_le_sum fun x _ ↦ card_reachExact_le hmax d x)
      _ ≤ b * b ^ d := by
          rw [sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul]
          exact Nat.mul_le_mul_right (b ^ d) ((G.degree_le_maxDegree v).trans hmax)
      _ = b ^ (d + 1) := (pow_succ' b d).symm

private lemma sum_pow_succ_le_pow_sub_one {b : ℕ} (hb : 2 ≤ b) :
    ∀ k : ℕ, (∑ i ∈ range k, b ^ (i + 1)) ≤ b ^ (k + 1) - 1
  | 0 => by simp
  | k + 1 => by
    have ih := sum_pow_succ_le_pow_sub_one hb k
    have hpos : 1 ≤ b ^ (k + 1) := Nat.one_le_pow (k + 1) b (by omega)
    have hmul : 2 * b ^ (k + 1) ≤ b * b ^ (k + 1) := Nat.mul_le_mul_right _ hb
    rw [sum_range_succ, pow_succ' b (k + 1)]; omega

/-- Geometric-sum degree bound for `G.graphPower k`: if `G.maxDegree ≤ b`, then every vertex `v`
has degree at most `∑ i ∈ range k, b ^ (i + 1)` in `G.graphPower k`. -/
theorem graphPower_degree_le_sum {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k b : ℕ}
    (hmax : G.maxDegree ≤ b) (v : V) [Fintype ((graphPower G k).neighborSet v)] :
    (graphPower G k).degree v ≤ ∑ i ∈ range k, b ^ (i + 1) := by
  classical
  have hsub : (graphPower G k).neighborFinset v ⊆
      (range k).biUnion (fun i ↦ reachExact G (i + 1) v) := by
    intro u hu
    rcases graphPower_adj.mp (((graphPower G k).mem_neighborFinset v u).mp hu) with
      ⟨hvu, hed⟩
    obtain ⟨w, hw⟩ := G.exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top k) hed)
    have hlen : w.length ≤ k := Nat.cast_le.mp (hw ▸ hed)
    have hpos := Nat.pos_of_ne_zero fun h0 ↦ hvu (w.eq_of_length_eq_zero h0)
    exact mem_biUnion.mpr ⟨w.length - 1, mem_range.mpr (by omega),
      mem_reachExact_of_walk w (by omega)⟩
  calc (graphPower G k).degree v
      = #((graphPower G k).neighborFinset v) :=
          ((graphPower G k).card_neighborFinset_eq_degree v).symm
    _ ≤ ∑ i ∈ range k, #(reachExact G (i + 1) v) := (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ i ∈ range k, b ^ (i + 1) := sum_le_sum fun i _ ↦ card_reachExact_le hmax (i + 1) v

/-- Closed-form degree bound for `G.graphPower k`: if `2 ≤ b` and `G.maxDegree ≤ b`, then every
vertex `v` has degree at most `b ^ (k + 1) - 1` in `G.graphPower k`. -/
theorem graphPower_degree_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k b : ℕ}
    (hb : 2 ≤ b) (hmax : G.maxDegree ≤ b) (v : V) [Fintype ((graphPower G k).neighborSet v)] :
    (graphPower G k).degree v ≤ b ^ (k + 1) - 1 :=
  (graphPower_degree_le_sum hmax v).trans (sum_pow_succ_le_pow_sub_one hb k)

/-- The `t'`-blow-up `G(t')` of a simple graph `G`, replacing every vertex `v : V` by a clique on
`{v} × Fin t'` and every edge `uv` of `G` by a complete bipartite graph between `{u} × Fin t'` and
`{v} × Fin t'`. -/
def graphBlowup {V : Type*} (G : SimpleGraph V) (t' : ℕ) : SimpleGraph (V × Fin t') where
  Adj x y := (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ G.Adj x.1 y.1
  symm := ⟨fun _ _ h ↦
    h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, h2.symm⟩) (fun hadj ↦ Or.inr hadj.symm)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨_, h2⟩ ↦ h2 rfl) (fun hadj ↦ hadj.ne rfl)⟩

/-- Definitional unfolding of `graphBlowup`. -/
lemma graphBlowup_def {V : Type*} (G : SimpleGraph V) (t' : ℕ) :
    graphBlowup G t' =
      ⟨fun x y ↦ (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ G.Adj x.1 y.1,
        ⟨fun _ _ h ↦
          h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, h2.symm⟩) (fun hadj ↦ Or.inr hadj.symm)⟩,
        ⟨fun _ h ↦ h.elim (fun ⟨_, h2⟩ ↦ h2 rfl) (fun hadj ↦ hadj.ne rfl)⟩⟩ := by rfl

/-- Adjacency characterization in `graphBlowup G t'`. -/
@[simp, grind =]
theorem graphBlowup_adj {V : Type*} {G : SimpleGraph V} {t' : ℕ} {x y : V × Fin t'} :
    (graphBlowup G t').Adj x y ↔ (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ G.Adj x.1 y.1 := by rfl

/-- The triangle `3`-uniform hypergraph of a finite simple graph `Γ`, whose hyperedges are the
`3`-element subsets of `U` forming cliques in `Γ`. -/
noncomputable def triangleHypergraph {U : Type*} [Fintype U] [DecidableEq U]
    (Γ : SimpleGraph U) : TauCeti.UniformHypergraph 3 U where
  edges := by classical exact (univ.powersetCard 3).filter (fun e ↦ Γ.IsClique (e : Set U))
  edge_card _ he := by classical exact (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Definitional unfolding of `triangleHypergraph` under any `DecidablePred` instance for
`Γ.IsClique`. -/
lemma triangleHypergraph_def {U : Type*} [Fintype U] [DecidableEq U] (Γ : SimpleGraph U)
    [DecidablePred fun e : Finset U ↦ Γ.IsClique (e : Set U)] :
    triangleHypergraph Γ =
      ⟨(univ.powersetCard 3).filter (fun e ↦ Γ.IsClique (e : Set U)),
        fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := by
  unfold triangleHypergraph; ext e; classical simp only [mem_filter]

/-- Membership characterization of `(triangleHypergraph Γ).edges`. -/
@[simp, grind =]
theorem mem_triangleHypergraph_edges_iff {U : Type*} [Fintype U] [DecidableEq U]
    {Γ : SimpleGraph U} {e : Finset U} :
    e ∈ (triangleHypergraph Γ).edges ↔ #e = 3 ∧ Γ.IsClique (e : Set U) := by
  classical rw [triangleHypergraph_def]; simp [mem_powersetCard]

/-- If `x, y, z : U` are pairwise distinct and pairwise adjacent in `Γ`, then `{x, y, z}` is an
edge of `triangleHypergraph Γ`. -/
theorem triangleHypergraph_mem_of_triple {U : Type*} [Fintype U] [DecidableEq U]
    {Γ : SimpleGraph U} {x y z : U} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hadj_xy : Γ.Adj x y) (hadj_xz : Γ.Adj x z) (hadj_yz : Γ.Adj y z) :
    ({x, y, z} : Finset U) ∈ (triangleHypergraph Γ).edges := by
  rw [mem_triangleHypergraph_edges_iff]
  refine ⟨by rw [card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz], fun a ha b hb hab ↦ ?_⟩
  simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | exact absurd rfl hab | assumption | exact hadj_xy.symm | exact hadj_xz.symm |
      exact hadj_yz.symm

/-- Pairwise adjacency of `x, y, z` in `Γ` immediately yields
`{x, y, z} ∈ (triangleHypergraph Γ).edges`. -/
theorem triangleHypergraph_mem_of_adj {U : Type*} [Fintype U] [DecidableEq U]
    {Γ : SimpleGraph U} {x y z : U}
    (hadj_xy : Γ.Adj x y) (hadj_xz : Γ.Adj x z) (hadj_yz : Γ.Adj y z) :
    ({x, y, z} : Finset U) ∈ (triangleHypergraph Γ).edges :=
  triangleHypergraph_mem_of_triple hadj_xy.ne hadj_xz.ne hadj_yz.ne hadj_xy hadj_xz hadj_yz

/-- The vertex cluster `{v} ×ˢ univ` in `V × Fin t'` associated with a base vertex `v : V`. -/
def clusterFinset {V : Type*} (v : V) (t' : ℕ) : Finset (V × Fin t') :=
  ({v} : Finset V) ×ˢ univ

/-- Definitional unfolding of `clusterFinset`. -/
lemma clusterFinset_def {V : Type*} (v : V) (t' : ℕ) :
    clusterFinset v t' = ({v} : Finset V) ×ˢ univ := by rfl

/-- Membership characterization of `clusterFinset v t'`. -/
@[simp, grind =]
lemma mem_clusterFinset_iff {V : Type*} {v : V} {t' : ℕ} {x : V × Fin t'} :
    x ∈ clusterFinset v t' ↔ x.1 = v := by
  rcases x with ⟨u, a⟩; simp [clusterFinset_def, eq_comm]

/-- Every vertex cluster `clusterFinset v t'` has cardinality `t'`. -/
@[simp, grind =]
theorem card_clusterFinset {V : Type*} (v : V) (t' : ℕ) :
    #(clusterFinset v t') = t' := by simp [clusterFinset_def]

/-- Distinct base vertices `u ≠ v` have disjoint clusters in `V × Fin t'`. -/
theorem disjoint_clusterFinset {V : Type*} {u v : V} (huv : u ≠ v) (t' : ℕ) :
    Disjoint (clusterFinset u t') (clusterFinset v t') :=
  disjoint_left.mpr fun _ hxu hxv ↦
    huv ((mem_clusterFinset_iff.mp hxu).symm.trans (mem_clusterFinset_iff.mp hxv))

/-- Any three pairwise distinct vertices `x ∈ clusterFinset u₁ t'`, `y ∈ clusterFinset u₂ t'`, and
`z ∈ clusterFinset u₃ t'` whose base vertices `u₁, u₂, u₃` are pairwise equal or adjacent in `Γ`
form an edge of `triangleHypergraph (graphBlowup Γ t')`. -/
theorem mem_triangleHypergraph_graphBlowup_of_cluster {V : Type*} [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} {t' : ℕ} {u₁ u₂ u₃ : V} {x y z : V × Fin t'}
    (hx : x ∈ clusterFinset u₁ t') (hy : y ∈ clusterFinset u₂ t') (hz : z ∈ clusterFinset u₃ t')
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h₁₂ : u₁ = u₂ ∨ Γ.Adj u₁ u₂) (h₁₃ : u₁ = u₃ ∨ Γ.Adj u₁ u₃)
    (h₂₃ : u₂ = u₃ ∨ Γ.Adj u₂ u₃) :
    ({x, y, z} : Finset (V × Fin t')) ∈ (triangleHypergraph (graphBlowup Γ t')).edges := by
  rw [mem_clusterFinset_iff] at hx hy hz
  have hadj : ∀ {p q : V × Fin t'}, p ≠ q → (p.1 = q.1 ∨ Γ.Adj p.1 q.1) →
      (graphBlowup Γ t').Adj p q := fun hpq hrel ↦
    graphBlowup_adj.mpr (hrel.elim (fun hfst ↦ Or.inl ⟨hfst, fun hsnd ↦ hpq (Prod.ext hfst hsnd)⟩)
      Or.inr)
  exact triangleHypergraph_mem_of_triple hxy hxz hyz
    (hadj hxy (by rwa [hx, hy])) (hadj hxz (by rwa [hx, hz])) (hadj hyz (by rwa [hy, hz]))

/-- Vertex-degree upper bound in `triangleHypergraph (graphBlowup (graphPower G k) t')`: if
`2 ≤ b`, `G.maxDegree ≤ b`, and `1 ≤ t'`, then every vertex `x` has degree at most
`b ^ (2 * k + 2) * t' ^ 3`. -/
theorem degree_triangleHypergraph_graphBlowup_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k b t' : ℕ}
    (hb : 2 ≤ b) (hmax : G.maxDegree ≤ b) (ht' : 1 ≤ t') (x : V × Fin t') :
    hypergraphDegree (triangleHypergraph (graphBlowup (graphPower G k) t')) x ≤
      b ^ (2 * k + 2) * t' ^ 3 := by
  classical
  let Gk := graphPower G k
  let H := triangleHypergraph (graphBlowup Gk t')
  let N : Finset (V × Fin t') := insert x.1 (Gk.neighborFinset x.1) ×ˢ univ
  have hdeg_Gk : Gk.degree x.1 ≤ b ^ (k + 1) - 1 := graphPower_degree_le hb hmax x.1
  have hpos_pow : 1 ≤ b ^ (k + 1) := Nat.one_le_pow (k + 1) b (by omega)
  have hNbase_card : #(insert x.1 (Gk.neighborFinset x.1)) ≤ b ^ (k + 1) := by
    have h1 := card_insert_le x.1 (Gk.neighborFinset x.1)
    rw [Gk.card_neighborFinset_eq_degree] at h1; omega
  have hN_card : #N ≤ b ^ (k + 1) * t' := by
    rw [card_product, card_univ, Fintype.card_fin]; exact Nat.mul_le_mul_right t' hNbase_card
  have himg_sub : (incEdges H x).image (fun e ↦ e.erase x) ⊆ N.powersetCard 2 := by
    intro f hf; rcases mem_image.mp hf with ⟨e, he_inc, rfl⟩
    rcases mem_incEdges_iff.mp he_inc with ⟨he_mem, hxe⟩
    rcases mem_triangleHypergraph_edges_iff.mp he_mem with ⟨he_card, he_cl⟩
    refine mem_powersetCard.mpr ⟨fun y hy ↦ ?_, by have := card_erase_add_one hxe; omega⟩
    rcases mem_erase.mp hy with ⟨hyx, hye⟩
    refine mem_product.mpr ⟨?_, mem_univ _⟩
    rcases graphBlowup_adj.mp (he_cl hxe hye hyx.symm) with ⟨hfst, _⟩ | hadj_fst
    · exact mem_insert.mpr (Or.inl hfst.symm)
    · exact mem_insert.mpr (Or.inr ((Gk.mem_neighborFinset x.1 y.1).mpr hadj_fst))
  have hinj_erase : Set.InjOn (fun e : Finset (V × Fin t') ↦ e.erase x) (incEdges H x) := by
    intro e₁ he₁ e₂ he₂ hEq; dsimp only at hEq
    rw [← insert_erase (mem_incEdges_iff.mp he₁).2,
      ← insert_erase (mem_incEdges_iff.mp he₂).2, hEq]
  have hchoose_le_sq : (#N).choose 2 ≤ (#N) ^ 2 := by
    have h2 : 2 * (#N).choose 2 = #N * (#N - 1) := Nat.choose_two_right (#N) ▸ by
      have := Nat.mul_div_cancel' (Nat.even_mul_pred_self (#N)).two_dvd; omega
    have hle := (Nat.mul_le_mul_left (#N) (Nat.sub_le (#N) 1)).trans_eq (sq (#N)).symm
    omega
  calc hypergraphDegree H x
      = #((incEdges H x).image (fun e ↦ e.erase x)) :=
          (hypergraphDegree_def H x).trans (card_image_of_injOn hinj_erase).symm
    _ ≤ (#N).choose 2 := (card_le_card himg_sub).trans_eq (card_powersetCard 2 N)
    _ ≤ (b ^ (k + 1) * t') ^ 2 := hchoose_le_sq.trans (Nat.pow_le_pow_left hN_card 2)
    _ = b ^ (2 * k + 2) * t' ^ 2 := by ring
    _ ≤ b ^ (2 * k + 2) * t' ^ 3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht' (by decide))

/-- Maximum-degree upper bound for `triangleHypergraph (graphBlowup (graphPower G k) t')` on a
nonempty base vertex type `V` with `1 ≤ t'`. -/
theorem maxDegree_triangleHypergraph_graphBlowup_le {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {k b t' : ℕ}
    (hb : 2 ≤ b) (hmax : G.maxDegree ≤ b) (ht' : 1 ≤ t') :
    let _ : Nonempty (V × Fin t') := ⟨(Classical.arbitrary V, ⟨0, ht'⟩)⟩
    hypergraphMaxDegree (triangleHypergraph (graphBlowup (graphPower G k) t')) ≤
      b ^ (2 * k + 2) * t' ^ 3 := by
  let _ : Nonempty (V × Fin t') := ⟨(Classical.arbitrary V, ⟨0, ht'⟩)⟩
  exact maxDegree_le_of_forall_degree_le fun x ↦
    degree_triangleHypergraph_graphBlowup_le hb hmax ht' x

/-- Total hyperedge-count upper bound for `triangleHypergraph (graphBlowup (graphPower G k) t')`:
when `2 ≤ b`, `G.maxDegree ≤ b`, and `1 ≤ t'`, the hypergraph has at most
`Fintype.card V * b ^ (2 * k + 2) * t' ^ 4` hyperedges. -/
theorem card_edges_triangleHypergraph_graphBlowup_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k b t' : ℕ}
    (hb : 2 ≤ b) (hmax : G.maxDegree ≤ b) (ht' : 1 ≤ t') :
    #(triangleHypergraph (graphBlowup (graphPower G k) t')).edges ≤
      Fintype.card V * b ^ (2 * k + 2) * t' ^ 4 := by
  set H := triangleHypergraph (graphBlowup (graphPower G k) t')
  have hsum : 3 * #H.edges ≤ Fintype.card V * b ^ (2 * k + 2) * t' ^ 4 := by
    calc 3 * #H.edges
        = ∑ x : V × Fin t', hypergraphDegree H x :=
            (sum_hypergraphDegree_eq_mul_card_edges H).symm
      _ ≤ ∑ _x : V × Fin t', b ^ (2 * k + 2) * t' ^ 3 :=
          sum_le_sum fun x _ ↦ degree_triangleHypergraph_graphBlowup_le hb hmax ht' x
      _ = Fintype.card V * b ^ (2 * k + 2) * t' ^ 4 := by
          rw [sum_const, card_univ, smul_eq_mul, Fintype.card_prod, Fintype.card_fin]; ring
  omega

end HostHypergraph

/-! ### 2. Monochromatic $K_t^{(3)}$ Clusters and Majority Color -/

section MajorityClusters

/-- In any `2`-coloring of `triangleHypergraph (graphBlowup Γ t')` with
`hypergraphRamsey₂ 3 t t ≤ t'`, there exist a majority color `col : Fin 2`, a vertex subset
`V' : Finset V` with `Fintype.card V ≤ 2 * #V'`, and subclusters `H' : V → Finset (V × Fin t')`
contained in `clusterFinset v t'` such that for every `v ∈ V'`, `#(H' v) = t` and all `3`-subsets
of `H' v` belong to `(colorSubhypergraph _ c col).edges`. -/
theorem exists_majority_mono_clusters_blowup {V : Type*} [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} {t t' : ℕ} (ht' : hypergraphRamsey₂ 3 t t ≤ t')
    (c : (triangleHypergraph (graphBlowup Γ t')).edges → Fin 2) :
    ∃ (col : Fin 2) (V' : Finset V) (H' : V → Finset (V × Fin t')),
      Fintype.card V ≤ 2 * #V' ∧
      (∀ v : V, H' v ⊆ clusterFinset v t') ∧
      (∀ v ∈ V', #(H' v) = t ∧
        ∀ e : Finset (V × Fin t'), e ⊆ H' v → #e = 3 →
          e ∈ (colorSubhypergraph (triangleHypergraph (graphBlowup Γ t')) c col).edges) := by
  classical
  let H := triangleHypergraph (graphBlowup Γ t')
  have hRamsey := hypergraphRamsey₂_le_iff.mp ht'
  let HasMono : Fin 2 → V → Prop := fun col v ↦
    ∃ A : Finset (V × Fin t'), A ⊆ clusterFinset v t' ∧ #A = t ∧
      ∀ e : Finset (V × Fin t'), e ⊆ A → #e = 3 → e ∈ (colorSubhypergraph H c col).edges
  have hv_dichotomy : ∀ v : V, HasMono 0 v ∨ HasMono 1 v := by
    intro v
    let emb : Fin t' ↪ V × Fin t' := ⟨fun a ↦ (v, a), fun _ _ h ↦ (Prod.mk.inj h).2⟩
    have hmem_edge : ∀ f : {f : Finset (Fin t') // #f = 3}, f.1.map emb ∈ H.edges := fun f ↦ by
      refine mem_triangleHypergraph_edges_iff.mpr ⟨(card_map emb).trans f.2, fun x hx y hy hxy ↦ ?_⟩
      rcases mem_map.mp hx with ⟨a, _, rfl⟩; rcases mem_map.mp hy with ⟨b, _, rfl⟩
      exact graphBlowup_adj.mpr (Or.inl ⟨rfl, fun hab ↦ hxy (congrArg emb hab)⟩)
    let cv : {f : Finset (Fin t') // #f = 3} → Fin 2 := fun f ↦ c ⟨f.1.map emb, hmem_edge f⟩
    have lift_mono : ∀ (col : Fin 2) (S : Finset (Fin t')),
        #S = t → IsUniformMono 3 cv col S → HasMono col v := by
      intro col S hScard hSmono
      refine ⟨S.map emb, fun x hx ↦ ?_, (card_map emb).trans hScard, fun e heS he3 ↦ ?_⟩
      · rcases mem_map.mp hx with ⟨_, _, rfl⟩; exact mem_clusterFinset_iff.mpr rfl
      · let f : Finset (Fin t') := S.filter (fun a ↦ emb a ∈ e)
        have hf_map : f.map emb = e := by
          ext x; simp only [f, mem_map, mem_filter]
          refine ⟨fun ⟨a, ⟨_, hax⟩, hEq⟩ ↦ hEq ▸ hax, fun hxe ↦ ?_⟩
          rcases mem_map.mp (heS hxe) with ⟨a, haS, rfl⟩; exact ⟨a, ⟨haS, hxe⟩, rfl⟩
        have hf_card : #f = 3 := by rw [← card_map emb, hf_map, he3]
        have hcol := isUniformMono_iff.mp hSmono f hf_card (filter_subset _ S)
        exact mem_colorSubhypergraph_edges_iff.mpr
          ⟨hf_map ▸ hmem_edge ⟨f, hf_card⟩, (congrArg c (Subtype.ext hf_map.symm)).trans hcol⟩
    exact (isHypergraphRamsey₂_iff.mp hRamsey cv).imp
      (fun ⟨S, hSc, hSm⟩ ↦ lift_mono 0 S hSc hSm) (fun ⟨T, hTc, hTm⟩ ↦ lift_mono 1 T hTc hTm)
  let V₀ : Finset V := univ.filter (HasMono 0)
  let V₁ : Finset V := univ.filter (fun v ↦ ¬ HasMono 0 v)
  have hpart : #V₀ + #V₁ = Fintype.card V := by
    simpa [V₀, V₁] using card_filter_add_card_filter_not (HasMono 0) (s := (univ : Finset V))
  let mkFam : Fin 2 → V → Finset (V × Fin t') := fun col v ↦
    if hv : HasMono col v then hv.choose else ∅
  have hmk_sub : ∀ col v, mkFam col v ⊆ clusterFinset v t' := fun col v ↦ by
    dsimp only [mkFam]; split_ifs with h <;> [exact h.choose_spec.1; exact empty_subset _]
  by_cases hmaj : Fintype.card V ≤ 2 * #V₀
  · refine ⟨0, V₀, mkFam 0, hmaj, hmk_sub 0, fun v hv ↦ ?_⟩
    have hv0 : HasMono 0 v := (mem_filter.mp hv).2
    simpa only [mkFam, hv0, ↓reduceDIte] using hv0.choose_spec.2
  · refine ⟨1, V₁, mkFam 1, by omega, hmk_sub 1, fun v hv ↦ ?_⟩
    have hv1 : HasMono 1 v := (hv_dichotomy v).resolve_left (mem_filter.mp hv).2
    simpa only [mkFam, hv1, ↓reduceDIte] using hv1.choose_spec.2

/-- Specialization of `exists_majority_mono_clusters_blowup` to the host hypergraph
`triangleHypergraph (graphBlowup (graphPower G k) t')`. -/
theorem exists_majority_mono_clusters {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k t t' : ℕ} (ht' : hypergraphRamsey₂ 3 t t ≤ t')
    (c : (triangleHypergraph (graphBlowup (graphPower G k) t')).edges → Fin 2) :
    ∃ (col : Fin 2) (V' : Finset V) (H' : V → Finset (V × Fin t')),
      Fintype.card V ≤ 2 * #V' ∧
      (∀ v : V, H' v ⊆ clusterFinset v t') ∧
      (∀ v ∈ V', #(H' v) = t ∧
        ∀ e : Finset (V × Fin t'), e ⊆ H' v → #e = 3 →
          e ∈ (colorSubhypergraph
            (triangleHypergraph (graphBlowup (graphPower G k) t')) c col).edges) :=
  exists_majority_mono_clusters_blowup ht' c

end MajorityClusters

/-! ### 3. Auxiliary `(2,3)`-Graph and Monochromatic Tight Paths -/

section AuxTwoThreeGraph

/-- The auxiliary `(2,3)`-graph on `{v : V // v ∈ V'}` whose `2`-edges record `(6,6)`-connectors
and whose `3`-edges record `(6,3,6)`-connectors of color `col` between the clusters `H' v`. -/
def auxTwoThreeGraph {V U : Type*} [DecidableEq U]
    (H : TauCeti.UniformHypergraph 3 U) (c : H.edges → Fin 2) (col : Fin 2)
    (H' : V → Finset U) (V' : Finset V) : TwoThreeGraph {v : V // v ∈ V'} where
  Adj2 u v := u ≠ v ∧ HasConn66 H c col (H' u.1) (H' v.1)
  Adj3 u v w := u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ HasConn636 H c col (H' u.1) (H' v.1) (H' w.1)
  adj2_symm _ _ h := ⟨h.1.symm, h.2.symm⟩; adj2_loopless _ h := h.1 rfl
  adj3_symm _ _ _ h := ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩
  adj3_ne₁₂ _ _ _ h := h.1; adj3_ne₁₃ _ _ _ h := h.2.1; adj3_ne₂₃ _ _ _ h := h.2.2.1

/-- Definitional unfolding of `auxTwoThreeGraph`. -/
lemma auxTwoThreeGraph_def {V U : Type*} [DecidableEq U]
    (H : TauCeti.UniformHypergraph 3 U) (c : H.edges → Fin 2) (col : Fin 2)
    (H' : V → Finset U) (V' : Finset V) :
    auxTwoThreeGraph H c col H' V' =
      ⟨fun u v ↦ u ≠ v ∧ HasConn66 H c col (H' u.1) (H' v.1),
        fun u v w ↦ u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ HasConn636 H c col (H' u.1) (H' v.1) (H' w.1),
        fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩, fun _ h ↦ h.1 rfl,
        fun _ _ _ h ↦ ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩,
        fun _ _ _ h ↦ h.1, fun _ _ _ h ↦ h.2.1, fun _ _ _ h ↦ h.2.2.1⟩ := by rfl

/-- Characterization of `2`-edges in `auxTwoThreeGraph`. -/
@[simp, grind =]
theorem auxTwoThreeGraph_adj2 {V U : Type*} [DecidableEq U]
    {H : TauCeti.UniformHypergraph 3 U} {c : H.edges → Fin 2} {col : Fin 2}
    {H' : V → Finset U} {V' : Finset V} {u v : {v : V // v ∈ V'}} :
    (auxTwoThreeGraph H c col H' V').Adj2 u v ↔ u ≠ v ∧ HasConn66 H c col (H' u.1) (H' v.1) := by
  rfl

/-- Characterization of `3`-edges in `auxTwoThreeGraph`. -/
@[simp, grind =]
theorem auxTwoThreeGraph_adj3 {V U : Type*} [DecidableEq U]
    {H : TauCeti.UniformHypergraph 3 U} {c : H.edges → Fin 2} {col : Fin 2}
    {H' : V → Finset U} {V' : Finset V} {u v w : {v : V // v ∈ V'}} :
    (auxTwoThreeGraph H c col H' V').Adj3 u v w ↔
      u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ HasConn636 H c col (H' u.1) (H' v.1) (H' w.1) := by rfl

private structure StepBlock {U : Type*} [DecidableEq U]
    (H : TauCeti.UniformHypergraph 3 U) (c : H.edges → Fin 2) (col : Fin 2)
    (A B M : Finset U) where
  verts : List U
  nodup : verts.Nodup
  len_ge : 4 ≤ verts.length
  sub_union : verts.toFinset ⊆ A ∪ M ∪ B
  head₀_mem : verts[0]'(by omega) ∈ A
  head₁_mem : verts[1]'(by omega) ∈ A
  last₂_mem : verts[verts.length - 2]'(by omega) ∈ B
  last₁_mem : verts[verts.length - 1]'(by omega) ∈ B
  inter_right : verts.toFinset ∩ B ⊆ {verts[verts.length - 2]'(by omega),
    verts[verts.length - 1]'(by omega)}
  triples_mono : ∀ t : ℕ, (ht : t + 2 < verts.length) →
    ({verts[t]'(by omega), verts[t + 1]'(by omega), verts[t + 2]'ht} : Finset U) ∈
      (colorSubhypergraph H c col).edges

private def conn22ToStepBlock {U : Type*} [DecidableEq U]
    {H : TauCeti.UniformHypergraph 3 U} {c : H.edges → Fin 2} {col : Fin 2}
    {A B : Finset U} (hAB : Disjoint A B) (conn : Conn22 H c col A B) :
    StepBlock H c col A B ∅ where
  verts := [conn.x₂, conn.x₁, conn.y₁, conn.y₂]; len_ge := by simp
  nodup := by
    have hxB₂ := disjoint_left.mp hAB conn.hx₂; have hxB₁ := disjoint_left.mp hAB conn.hx₁
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨conn.x₁_ne_x₂.symm, fun h ↦ hxB₂ (h ▸ conn.hy₁), fun h ↦ hxB₂ (h ▸ conn.hy₂)⟩,
      ⟨fun h ↦ hxB₁ (h ▸ conn.hy₁), fun h ↦ hxB₁ (h ▸ conn.hy₂)⟩, conn.y₁_ne_y₂⟩
  sub_union := by
    simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
    exact ⟨mem_union_left _ (mem_union_left _ conn.hx₂),
      mem_union_left _ (mem_union_left _ conn.hx₁),
      mem_union_right _ conn.hy₁, mem_union_right _ conn.hy₂⟩
  head₀_mem := conn.hx₂; head₁_mem := conn.hx₁; last₂_mem := conn.hy₁; last₁_mem := conn.hy₂
  inter_right u hu := by
    rcases mem_inter.mp hu with ⟨huL, huB⟩
    simp only [List.toFinset_cons, List.toFinset_nil, mem_insert, notMem_empty, or_false] at huL
    rcases huL with rfl | rfl | rfl | rfl
    exacts [absurd huB (disjoint_left.mp hAB conn.hx₂),
      absurd huB (disjoint_left.mp hAB conn.hx₁), by simp, by simp]
  triples_mono t ht := by
    simp only [List.length_cons, List.length_nil] at ht
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · convert conn.hedge₁ using 1; ext; simp only [mem_insert, mem_singleton]; tauto
    · convert conn.hedge₂ using 1; ext; simp only [mem_insert, mem_singleton]; tauto

private def conn212ToStepBlock {U : Type*} [DecidableEq U]
    {H : TauCeti.UniformHypergraph 3 U} {c : H.edges → Fin 2} {col : Fin 2}
    {A B M : Finset U} (hAB : Disjoint A B) (hAM : Disjoint A M) (hBM : Disjoint B M)
    (conn : Conn212 H c col A B M) : StepBlock H c col A B M where
  verts := [conn.x₂, conn.x₁, conn.z, conn.y₁, conn.y₂]; len_ge := by simp
  nodup := by
    have hxB₂ := disjoint_left.mp hAB conn.hx₂; have hxB₁ := disjoint_left.mp hAB conn.hx₁
    have hxM₂ := disjoint_left.mp hAM conn.hx₂; have hxM₁ := disjoint_left.mp hAM conn.hx₁
    have hzB := disjoint_right.mp hBM conn.hz
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨conn.x₁_ne_x₂.symm, fun h ↦ hxM₂ (h ▸ conn.hz),
        fun h ↦ hxB₂ (h ▸ conn.hy₁), fun h ↦ hxB₂ (h ▸ conn.hy₂)⟩,
      ⟨fun h ↦ hxM₁ (h ▸ conn.hz), fun h ↦ hxB₁ (h ▸ conn.hy₁), fun h ↦ hxB₁ (h ▸ conn.hy₂)⟩,
      ⟨fun h ↦ hzB (h ▸ conn.hy₁), fun h ↦ hzB (h ▸ conn.hy₂)⟩, conn.y₁_ne_y₂⟩
  sub_union := by
    simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
    exact ⟨mem_union_left _ (mem_union_left _ conn.hx₂),
      mem_union_left _ (mem_union_left _ conn.hx₁), mem_union_left _ (mem_union_right _ conn.hz),
      mem_union_right _ conn.hy₁, mem_union_right _ conn.hy₂⟩
  head₀_mem := conn.hx₂; head₁_mem := conn.hx₁; last₂_mem := conn.hy₁; last₁_mem := conn.hy₂
  inter_right u hu := by
    rcases mem_inter.mp hu with ⟨huL, huB⟩
    simp only [List.toFinset_cons, List.toFinset_nil, mem_insert, notMem_empty, or_false] at huL
    rcases huL with rfl | rfl | rfl | rfl | rfl
    exacts [absurd huB (disjoint_left.mp hAB conn.hx₂), absurd huB (disjoint_left.mp hAB conn.hx₁),
      absurd huB (disjoint_right.mp hBM conn.hz), by simp, by simp]
  triples_mono t ht := by
    simp only [List.length_cons, List.length_nil] at ht
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
    · convert conn.hedge₁ using 1; ext; simp only [mem_insert, mem_singleton]; tauto
    · exact conn.hedge₂
    · exact conn.hedge₃

private lemma exists_disjoint_of_three {U : Type*}
    {T : Fin 3 → Finset U} (hpair : Pairwise fun a b : Fin 3 ↦ Disjoint (T a) (T b))
    {S : Finset U} (hS : #S ≤ 2) : ∃ a : Fin 3, Disjoint (T a) S := by
  classical
  by_contra hall; push Not at hall
  choose f hf using fun a : Fin 3 ↦ not_disjoint_iff.mp (hall a)
  have hinj : Function.Injective f := fun a b hab ↦ by
    by_contra hne; exact disjoint_left.mp (hpair hne) (hf a).1 (hab ▸ (hf b).1)
  have hsub : univ.image f ⊆ S := fun u hu ↦ by
    rcases mem_image.mp hu with ⟨a, _, rfl⟩; exact (hf a).2
  have h3 : 3 ≤ #S := (show 3 = #(univ : Finset (Fin 3)) by decide).trans_le
    ((card_image_of_injective _ hinj).symm.trans_le (card_le_card hsub))
  omega

private lemma tightPathEdge_three_eq {n t : ℕ} (ht : t + 3 ≤ n) :
    tightPathEdge 3 n t =
      {⟨t, by omega⟩, ⟨t + 1, by omega⟩, ⟨t + 2, by omega⟩} := by
  ext j
  simp only [mem_tightPathEdge_iff, mem_insert, mem_singleton,
    Fin.ext_iff]
  omega

/-- **Monochromatic tight path from an auxiliary `(2,3)`-path**: if `H' v` (`v ∈ V'`) are pairwise
disjoint nonempty monochromatic clusters of color `col` and `auxTwoThreeGraph H c col H' V'`
contains a `(2,3)`-path on `n` vertices, then `tightPath 3 n` embeds into
`colorSubhypergraph H c col`. -/
theorem exists_tightPath_of_auxTwoThreePath {V U : Type*} [DecidableEq U]
    {H : TauCeti.UniformHypergraph 3 U} {c : H.edges → Fin 2} {col : Fin 2}
    {H' : V → Finset U} {V' : Finset V} {n : ℕ}
    (hdisj : ∀ u ∈ V', ∀ v ∈ V', u ≠ v → Disjoint (H' u) (H' v))
    (hcard : ∀ v ∈ V', 1 ≤ #(H' v))
    (hmono : ∀ v ∈ V', ∀ e : Finset U, e ⊆ H' v → #e = 3 →
      e ∈ (colorSubhypergraph H c col).edges)
    (hpath : (auxTwoThreeGraph H c col H' V').HasTwoThreePath n) :
    ∃ φ : Fin n ↪ U, ∀ e ∈ (tightPath 3 n).edges,
      e.map φ ∈ (colorSubhypergraph H c col).edges := by
  rcases n with _ | _ | m
  · refine ⟨⟨Fin.elim0, fun i ↦ i.elim0⟩, fun e he ↦ ?_⟩
    simp [tightPath_eq_empty_of_lt (by decide : 0 < 3)] at he
  · rcases (TwoThreeGraph.hasTwoThreePath_def _ _).mp hpath with ⟨x, _⟩
    obtain ⟨u₀, _⟩ := card_pos.mp (hcard (x 0).1 (x 0).2)
    refine ⟨⟨fun _ ↦ u₀, fun i j _ ↦ Fin.ext (by omega)⟩, fun e he ↦ ?_⟩
    simp [tightPath_eq_empty_of_lt (by decide : 1 < 3)] at he
  · set n := m + 2
    rcases (TwoThreeGraph.hasTwoThreePath_def _ _).mp hpath with ⟨x, hx⟩
    rcases (TwoThreeGraph.isTwoThreePath_def _ _).mp hx with ⟨w, hw⟩
    rcases (TwoThreeGraph.isTwoThreePathWith_def _ _ _).mp hw with ⟨hx_inj, hw_step, hw_inj⟩
    have hdisj_sub : ∀ {p q : {v : V // v ∈ V'}}, p ≠ q → Disjoint (H' p.1) (H' q.1) :=
      fun {p q} hpq ↦ hdisj p.1 p.2 q.1 q.2 (fun h ↦ hpq (Subtype.ext h))
    let midSet : Fin (m + 1) → Finset U := fun i ↦
      match w i with | none => ∅ | some z => H' z.1
    have hstep_cands : ∀ i : Fin (m + 1),
        ∃ cands : Fin 3 → StepBlock H c col (H' (x ⟨i.1, by omega⟩).1)
            (H' (x ⟨i.1 + 1, by omega⟩).1) (midSet i),
          Pairwise fun a b : Fin 3 ↦
            Disjoint (cands a).verts.toFinset (cands b).verts.toFinset := by
      intro i; have hhi := hw_step i
      have hidx_ne : (⟨i.1, by omega⟩ : Fin n) ≠ ⟨i.1 + 1, by omega⟩ :=
        fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      have hAB := hdisj_sub (hx_inj.ne hidx_ne)
      dsimp only [midSet]
      cases hwi : w i with
      | none =>
        rw [hwi] at hhi
        rcases hasConn66_iff.mp (auxTwoThreeGraph_adj2.mp hhi).2 with ⟨cs, hcs_disj⟩
        have hEq : ∀ r : Fin 3,
            (conn22ToStepBlock hAB (cs r)).verts.toFinset = (cs r).vertexSet := fun r ↦ by
          ext; simp only [conn22ToStepBlock, List.toFinset_cons, List.toFinset_nil,
            Conn22.vertexSet_def, mem_insert, mem_singleton, notMem_empty, or_false]; tauto
        refine ⟨fun a ↦ conn22ToStepBlock hAB (cs a), fun a b hab ↦ ?_⟩
        dsimp only; rw [hEq a, hEq b]; exact hcs_disj hab
      | some z =>
        rw [hwi] at hhi
        obtain ⟨_, hxz, hyz, h636⟩ := auxTwoThreeGraph_adj3.mp hhi.2
        rcases hasConn636_iff.mp h636 with ⟨cs, hcs_disj⟩
        have hAM := hdisj_sub hxz; have hBM := hdisj_sub hyz
        have hEq : ∀ r : Fin 3,
            (conn212ToStepBlock hAB hAM hBM (cs r)).verts.toFinset = (cs r).vertexSet := fun r ↦ by
          ext; simp only [conn212ToStepBlock, List.toFinset_cons, List.toFinset_nil,
            Conn212.vertexSet_def, mem_insert, mem_singleton, notMem_empty, or_false]; tauto
        refine ⟨fun a ↦ conn212ToStepBlock hAB hAM hBM (cs a), fun a b hab ↦ ?_⟩
        dsimp only; rw [hEq a, hEq b]; exact hcs_disj hab
    choose cands hcands_disj using hstep_cands
    have hmid_disj_x : ∀ (i : Fin (m + 1)) (r : Fin n), Disjoint (midSet i) (H' (x r).1) := by
      intro i r; have hhi := hw_step i
      cases hwi : w i with
      | none => simp [midSet, hwi]
      | some z =>
        rw [hwi] at hhi; simp only [midSet, hwi]; exact hdisj_sub (fun hzr ↦ hhi.1 ⟨r, hzr.symm⟩)
    have hmid_disj_mid : ∀ {i j : Fin (m + 1)}, i ≠ j → Disjoint (midSet i) (midSet j) := by
      intro i j hij
      cases hwi : w i with
      | none => simp [midSet, hwi]
      | some zi =>
        cases hwj : w j with
        | none => simp [midSet, hwj]
        | some zj =>
          simp only [midSet, hwi, hwj]
          exact hdisj_sub (fun hEq ↦ hij (hw_inj i j zi hwi (hEq ▸ hwj)))
    suffices hchain : ∀ r : ℕ, (hr : r ≤ m) →
        ∃ (P : List U) (hPlen : 4 * (r + 1) ≤ P.length), P.Nodup ∧
          P.toFinset ⊆ (univ.filter fun j : Fin (m + 1) ↦ j.1 ≤ r).biUnion
            (fun j ↦ H' (x ⟨j.1, by omega⟩).1 ∪ midSet j ∪ H' (x ⟨j.1 + 1, by omega⟩).1) ∧
          P[P.length - 2]'(by omega) ∈ H' (x ⟨r + 1, by omega⟩).1 ∧
          P[P.length - 1]'(by omega) ∈ H' (x ⟨r + 1, by omega⟩).1 ∧
          (P.toFinset ∩ H' (x ⟨r + 1, by omega⟩).1 ⊆
            {P[P.length - 2]'(by omega), P[P.length - 1]'(by omega)}) ∧
          ∀ t : ℕ, (ht : t + 2 < P.length) →
            ({P[t]'(by omega), P[t + 1]'(by omega), P[t + 2]'ht} : Finset U) ∈
              (colorSubhypergraph H c col).edges by
      obtain ⟨P, hP_len, hP_nodup, _, _, _, _, hP_tri⟩ := hchain m le_rfl
      have hn_le : n ≤ P.length := by omega
      let φ : Fin n ↪ U := ⟨fun j ↦ P[j.1]'(lt_of_lt_of_le j.2 hn_le), fun j₁ j₂ hEq ↦
        Fin.ext ((List.Nodup.getElem_inj_iff hP_nodup).mp hEq)⟩
      refine ⟨φ, fun e he ↦ ?_⟩
      rcases mem_tightPath_edges_iff.mp he with ⟨t, ht, rfl⟩
      rw [tightPathEdge_three_eq ht, map_insert, map_insert, map_singleton]
      exact hP_tri t (by omega)
    intro r; induction r with
    | zero =>
      intro hr; let i₀ : Fin (m + 1) := ⟨0, by omega⟩; let B₀ := cands i₀ 0
      exact ⟨B₀.verts, B₀.len_ge, B₀.nodup,
        fun u hu ↦ mem_biUnion.mpr ⟨i₀, mem_filter.mpr ⟨mem_univ _, le_rfl⟩, B₀.sub_union hu⟩,
        B₀.last₂_mem, B₀.last₁_mem, B₀.inter_right, B₀.triples_mono⟩
    | succ r ih =>
      intro hr
      obtain ⟨P, hP_len, hP_nodup, hP_sub, hP_last₂, hP_last₁, hP_inter, hP_tri⟩ := ih (by omega)
      let i_next : Fin (m + 1) := ⟨r + 1, by omega⟩
      obtain ⟨a, ha_disj⟩ := exists_disjoint_of_three (hcands_disj i_next)
        (card_le_two : #({P[P.length - 2]'(by omega), P[P.length - 1]'(by omega)} : Finset U) ≤ 2)
      let B := cands i_next a
      have hx_ne (a b : Fin n) (hab : a.1 ≠ b.1) : x a ≠ x b :=
        hx_inj.ne fun h ↦ hab (congrArg Fin.val h)
      have hP_not_right : ∀ u ∈ P.toFinset, u ∉ H' (x ⟨r + 2, by omega⟩).1 := by
        intro u huP huRight; rcases mem_biUnion.mp (hP_sub huP) with ⟨j, hj, huj⟩
        have := (mem_filter.mp hj).2
        rcases mem_union.mp huj with huj12 | huj3
        · rcases mem_union.mp huj12 with huj1 | huj2
          · exact disjoint_left.mp (hdisj_sub (hx_ne _ _ (by dsimp; omega))) huj1 huRight
          · exact disjoint_left.mp (hmid_disj_x j ⟨r + 2, by omega⟩) huj2 huRight
        · exact disjoint_left.mp (hdisj_sub (hx_ne _ _ (by dsimp; omega))) huj3 huRight
      have hdisj_PB : Disjoint P.toFinset B.verts.toFinset := by
        refine disjoint_left.mpr fun u huP huB ↦ ?_
        rcases mem_union.mp (B.sub_union huB) with huAM | huRight
        · rcases mem_union.mp huAM with huLeft | huMid
          · exact disjoint_left.mp ha_disj huB (hP_inter (mem_inter.mpr ⟨huP, huLeft⟩))
          · rcases mem_biUnion.mp (hP_sub huP) with ⟨j, hj, huj⟩
            have := (mem_filter.mp hj).2
            rcases mem_union.mp huj with huj12 | huj3
            · rcases mem_union.mp huj12 with huj1 | huj2
              · exact disjoint_left.mp (hmid_disj_x i_next ⟨j.1, by omega⟩) huMid huj1
              · exact disjoint_right.mp (hmid_disj_mid (fun h ↦ by
                  have := congrArg Fin.val h; dsimp [i_next] at this; omega)) huMid huj2
            · exact disjoint_left.mp (hmid_disj_x i_next ⟨j.1 + 1, by omega⟩) huMid huj3
        · exact hP_not_right u huP huRight
      have hPB_nodup : (P ++ B.verts).Nodup :=
        List.nodup_append.mpr ⟨hP_nodup, B.nodup, fun u huP v hvB huv ↦
          disjoint_left.mp hdisj_PB (List.mem_toFinset.mpr huP)
            (huv ▸ List.mem_toFinset.mpr hvB)⟩
      have hB_len := B.len_ge; have hlen_app : (P ++ B.verts).length = P.length + B.verts.length :=
        List.length_append
      have hPB_len : 4 * (r + 1 + 1) ≤ (P ++ B.verts).length := by omega
      have eqL (q d : ℕ) (hq : q < P.length) (hd : q = d) :
          (P ++ B.verts)[q]'(by omega) = P[d]'(by omega) := by
        rw [List.getElem_append_left hq]; congr 1
      have eqR (q d : ℕ) (hq : P.length ≤ q) (hlt : q < (P ++ B.verts).length)
          (hd : q - P.length = d) : (P ++ B.verts)[q]'hlt = B.verts[d]'(by omega) := by
        rw [List.getElem_append_right hq]; congr 1
      have hlast₂_eq := eqR ((P ++ B.verts).length - 2) (B.verts.length - 2) (by omega) (by omega)
        (by omega)
      have hlast₁_eq := eqR ((P ++ B.verts).length - 1) (B.verts.length - 1) (by omega) (by omega)
        (by omega)
      have hglue_mono : ∀ (t : ℕ) (ht : t + 2 < (P ++ B.verts).length),
          (P ++ B.verts)[t]'(by omega) ∈ H' (x ⟨r + 1, by omega⟩).1 →
          (P ++ B.verts)[t + 1]'(by omega) ∈ H' (x ⟨r + 1, by omega⟩).1 →
          (P ++ B.verts)[t + 2]'ht ∈ H' (x ⟨r + 1, by omega⟩).1 →
          ({(P ++ B.verts)[t]'(by omega), (P ++ B.verts)[t + 1]'(by omega),
            (P ++ B.verts)[t + 2]'ht} : Finset U) ∈ (colorSubhypergraph H c col).edges := by
        intro t ht hm₀ hm₁ hm₂
        have hne (p q : ℕ) (hp : p < (P ++ B.verts).length) (hq : q < (P ++ B.verts).length)
            (hpq : p ≠ q) : (P ++ B.verts)[p]'hp ≠ (P ++ B.verts)[q]'hq :=
          fun hEq ↦ hpq ((List.Nodup.getElem_inj_iff hPB_nodup).mp hEq)
        refine hmono (x ⟨r + 1, by omega⟩).1 (x ⟨r + 1, by omega⟩).2 _ ?_
          (by rw [card_insert_of_notMem (by simp [hne t (t + 1) _ _ (by omega),
            hne t (t + 2) _ _ (by omega)]), card_pair (hne (t + 1) (t + 2) _ _ (by omega))])
        intro u hu; simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      refine ⟨P ++ B.verts, hPB_len, hPB_nodup, ?_, hlast₂_eq ▸ B.last₂_mem,
        hlast₁_eq ▸ B.last₁_mem, ?_, ?_⟩
      · intro u hu; rw [List.toFinset_append] at hu
        rcases mem_union.mp hu with huP | huB
        · rcases mem_biUnion.mp (hP_sub huP) with ⟨j, hj, huj⟩
          exact mem_biUnion.mpr
            ⟨j, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.trans (Nat.le_succ r)⟩, huj⟩
        · exact mem_biUnion.mpr ⟨i_next, mem_filter.mpr ⟨mem_univ _, le_rfl⟩, B.sub_union huB⟩
      · intro u hu; rcases mem_inter.mp hu with ⟨huPB, huRight⟩
        rw [List.toFinset_append] at huPB
        rcases mem_union.mp huPB with huP | huB
        · exact False.elim (hP_not_right u huP huRight)
        · rw [hlast₂_eq, hlast₁_eq]; exact B.inter_right (mem_inter.mpr ⟨huB, huRight⟩)
      · intro t ht
        by_cases ht1 : t + 2 < P.length
        · rw [eqL t t (by omega) rfl, eqL (t + 1) (t + 1) (by omega) rfl,
            eqL (t + 2) (t + 2) ht1 rfl]
          exact hP_tri t ht1
        · by_cases ht2 : t + 2 = P.length
          · exact hglue_mono t ht (eqL t (P.length - 2) (by omega) (by omega) ▸ hP_last₂)
              (eqL (t + 1) (P.length - 1) (by omega) (by omega) ▸ hP_last₁)
              (eqR (t + 2) 0 (by omega) ht (by omega) ▸ B.head₀_mem)
          · by_cases ht3 : t + 1 = P.length
            · exact hglue_mono t ht (eqL t (P.length - 1) (by omega) (by omega) ▸ hP_last₁)
                (eqR (t + 1) 0 (by omega) (by omega) (by omega) ▸ B.head₀_mem)
                (eqR (t + 2) 1 (by omega) ht (by omega) ▸ B.head₁_mem)
            · rw [eqR t (t - P.length) (by omega) (by omega) rfl,
                eqR (t + 1) ((t - P.length) + 1) (by omega) (by omega) (by omega),
                eqR (t + 2) ((t - P.length) + 2) (by omega) ht (by omega)]
              exact B.triples_mono (t - P.length) (by omega)

private lemma mod_ne_of_ne_of_dist_le {k a b : ℕ} (hab : a ≠ b)
    (h₁ : a ≤ b + k) (h₂ : b ≤ a + k) : a % (k + 1) ≠ b % (k + 1) := by
  intro hmod
  have ha := (Nat.div_add_mod a (k + 1)).symm; have hb := (Nat.div_add_mod b (k + 1)).symm
  rw [hmod] at ha
  rcases lt_trichotomy (a / (k + 1)) (b / (k + 1)) with hlt | heq | hgt
  · have hmul := Nat.mul_le_mul_left (k + 1) (show a / (k + 1) + 1 ≤ b / (k + 1) by omega)
    rw [Nat.mul_add, Nat.mul_one] at hmul; omega
  · rw [heq] at ha; exact hab (ha.trans hb.symm)
  · have hmul := Nat.mul_le_mul_left (k + 1) (show b / (k + 1) + 1 ≤ a / (k + 1) by omega)
    rw [Nat.mul_add, Nat.mul_one] at hmul; omega

/-- If `parts : Fin (k + 1) → Finset {v : V // v ∈ V'}` admits no transversal in
`auxTwoThreeGraph H c col H' V'` and `v : Fin m → V` is injective and cycles mod `k + 1` through
the images of `parts` in `V`, then no pair or triple of distinct indices within pairwise index
distance `≤ k` spans a `(6,6)`-connector or `(6,3,6)`-connector. -/
theorem not_hasConn_of_alternating_no_transversal {V U : Type*} [DecidableEq U]
    {H : TauCeti.UniformHypergraph 3 U} {c : H.edges → Fin 2} {col : Fin 2}
    {H' : V → Finset U} {V' : Finset V} {k m : ℕ}
    {parts : Fin (k + 1) → Finset {v : V // v ∈ V'}}
    (hnotrans : ¬ (auxTwoThreeGraph H c col H' V').HasTransversal parts)
    {v : Fin m → V} (hv_inj : Function.Injective v)
    (hv_part :
      ∀ i : Fin m, ∃ u ∈ parts ⟨i.1 % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩, u.1 = v i) :
    (∀ i j : Fin m, i ≠ j → (i.1 ≤ j.1 + k ∧ j.1 ≤ i.1 + k) →
      ¬ HasConn66 H c col (H' (v i)) (H' (v j))) ∧
    (∀ i j r : Fin m, i ≠ j → i ≠ r → j ≠ r →
      (i.1 ≤ j.1 + k ∧ j.1 ≤ i.1 + k) → (i.1 ≤ r.1 + k ∧ r.1 ≤ i.1 + k) →
      (j.1 ≤ r.1 + k ∧ r.1 ≤ j.1 + k) →
      ¬ HasConn636 H c col (H' (v i)) (H' (v j)) (H' (v r))) := by
  let pIdx : Fin m → Fin (k + 1) := fun i ↦ ⟨i.1 % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
  have hp_ne : ∀ {i j : Fin m}, i ≠ j → (i.1 ≤ j.1 + k ∧ j.1 ≤ i.1 + k) → pIdx i ≠ pIdx j :=
    fun hij hik h ↦ mod_ne_of_ne_of_dist_le (Fin.val_ne_of_ne hij) hik.1 hik.2 (congrArg Fin.val h)
  have hu_ne : ∀ {i j : Fin m} {ui uj : {v : V // v ∈ V'}},
      i ≠ j → ui.1 = v i → uj.1 = v j → ui ≠ uj :=
    fun hij hvi hvj h ↦ hv_inj.ne hij (hvi.symm.trans ((congrArg Subtype.val h).trans hvj))
  refine ⟨fun i j hij hik h66 ↦ ?_, fun i j r hij hir hjr h12 h13 h23 h636 ↦ ?_⟩
  · obtain ⟨ui, hui, hvi⟩ := hv_part i; obtain ⟨uj, huj, hvj⟩ := hv_part j
    exact hnotrans ((TwoThreeGraph.hasTransversal_def _ _).mpr
      (Or.inl ⟨pIdx i, pIdx j, hp_ne hij hik, ui, hui, uj, huj,
        auxTwoThreeGraph_adj2.mpr ⟨hu_ne hij hvi hvj, by rwa [hvi, hvj]⟩⟩))
  · obtain ⟨ui, hui, hvi⟩ := hv_part i; obtain ⟨uj, huj, hvj⟩ := hv_part j
    obtain ⟨ur, hur, hvr⟩ := hv_part r
    exact hnotrans ((TwoThreeGraph.hasTransversal_def _ _).mpr
      (Or.inr ⟨pIdx i, pIdx j, pIdx r, hp_ne hij h12, hp_ne hir h13, hp_ne hjr h23,
        ui, hui, uj, huj, ur, hur,
        auxTwoThreeGraph_adj3.mpr
          ⟨hu_ne hij hvi hvj, hu_ne hir hvi hvr, hu_ne hjr hvj hvr, by rwa [hvi, hvj, hvr]⟩⟩))

end AuxTwoThreeGraph

/-! ### 4. Connector Cleanup along $P^k_{\ell n}$ -/

section ConnectorCleanup

private def conn22Mono {U : Type*} [DecidableEq U]
    {H : TauCeti.UniformHypergraph 3 U} {c : H.edges → Fin 2} {col : Fin 2}
    {A' A B' B : Finset U} (hA : A' ⊆ A) (hB : B' ⊆ B) (conn : Conn22 H c col A' B') :
    Conn22 H c col A B :=
  ⟨conn.x₁, conn.x₂, conn.y₁, conn.y₂, hA conn.hx₁, hA conn.hx₂, hB conn.hy₁, hB conn.hy₂,
    conn.hedge₁, conn.hedge₂⟩

private def conn212Mono {U : Type*} [DecidableEq U]
    {H : TauCeti.UniformHypergraph 3 U} {c : H.edges → Fin 2} {col : Fin 2}
    {A' A B' B C' C : Finset U} (hA : A' ⊆ A) (hB : B' ⊆ B) (hC : C' ⊆ C)
    (conn : Conn212 H c col A' B' C') : Conn212 H c col A B C :=
  ⟨conn.x₁, conn.x₂, conn.z, conn.y₁, conn.y₂, hA conn.hx₁, hA conn.hx₂, hC conn.hz,
    hB conn.hy₁, hB conn.hy₂, conn.hedge₁, conn.hedge₂, conn.hedge₃⟩

private lemma disjoint_conn22_of_sdiff {U : Type*} [DecidableEq U]
    {H : TauCeti.UniformHypergraph 3 U} {c : H.edges → Fin 2} {col : Fin 2}
    {A B X₁ Y₁ X₂ Y₂ : Finset U} (hAB : Disjoint A B)
    (p : Conn22 H c col X₁ Y₁) (q : Conn22 H c col X₂ Y₂)
    (hX₁ : X₁ ⊆ A) (hY₁ : Y₁ ⊆ B)
    (hX₂ : X₂ ⊆ A \ {p.x₁, p.x₂}) (hY₂ : Y₂ ⊆ B \ {p.y₁, p.y₂}) :
    Disjoint (conn22Mono hX₁ hY₁ p).vertexSet
      (conn22Mono (hX₂.trans sdiff_subset) (hY₂.trans sdiff_subset) q).vertexSet := by
  have hpv : (conn22Mono hX₁ hY₁ p).vertexSet = p.vertexSet := by
    rw [Conn22.vertexSet_def, Conn22.vertexSet_def]; rfl
  have hqv : (conn22Mono (hX₂.trans sdiff_subset) (hY₂.trans sdiff_subset) q).vertexSet =
      q.vertexSet := by rw [Conn22.vertexSet_def, Conn22.vertexSet_def]; rfl
  rw [hpv, hqv]
  refine Disjoint.mono_right (q.vertexSet_subset_union.trans (union_subset_union hX₂ hY₂))
    (disjoint_left.mpr fun u hup huq ↦ ?_)
  rw [Conn22.vertexSet_def] at hup; simp only [mem_insert, mem_singleton] at hup
  rcases mem_union.mp huq with huA | huB
  · rcases hup with rfl | rfl | rfl | rfl
    exacts [(mem_sdiff.mp huA).2 (mem_insert_self _ _),
      (mem_sdiff.mp huA).2 (mem_insert_of_mem (mem_singleton_self _)),
      disjoint_right.mp hAB (hY₁ p.hy₁) (mem_sdiff.mp huA).1,
      disjoint_right.mp hAB (hY₁ p.hy₂) (mem_sdiff.mp huA).1]
  · rcases hup with rfl | rfl | rfl | rfl
    exacts [disjoint_left.mp hAB (hX₁ p.hx₁) (mem_sdiff.mp huB).1,
      disjoint_left.mp hAB (hX₁ p.hx₂) (mem_sdiff.mp huB).1,
      (mem_sdiff.mp huB).2 (mem_insert_self _ _),
      (mem_sdiff.mp huB).2 (mem_insert_of_mem (mem_singleton_self _))]

private lemma exists_kill_conn22 {U : Type*} [DecidableEq U]
    {H : TauCeti.UniformHypergraph 3 U} {c : H.edges → Fin 2} {col : Fin 2}
    {A B : Finset U} (hAB : Disjoint A B) (hno66 : ¬ HasConn66 H c col A B) :
    ∃ d : Finset U × Finset U, #d.1 ≤ 4 ∧ #d.2 ≤ 4 ∧ ¬ HasConn22 H c col (A \ d.1) (B \ d.2) := by
  by_cases h0 : HasConn22 H c col A B
  · rcases hasConn22_iff.mp h0 with ⟨c₀⟩
    let DA₁ : Finset U := {c₀.x₁, c₀.x₂}; let DB₁ : Finset U := {c₀.y₁, c₀.y₂}
    by_cases h1 : HasConn22 H c col (A \ DA₁) (B \ DB₁)
    · rcases hasConn22_iff.mp h1 with ⟨c₁⟩
      refine ⟨(DA₁ ∪ {c₁.x₁, c₁.x₂}, DB₁ ∪ {c₁.y₁, c₁.y₂}),
        (card_union_le _ _).trans (Nat.add_le_add card_le_two card_le_two),
        (card_union_le _ _).trans (Nat.add_le_add card_le_two card_le_two), fun h2 ↦ ?_⟩
      rcases hasConn22_iff.mp h2 with ⟨c₂⟩
      have hd01 := disjoint_conn22_of_sdiff hAB c₀ c₁ Subset.rfl Subset.rfl Subset.rfl Subset.rfl
      have hd02 := disjoint_conn22_of_sdiff hAB c₀ c₂ Subset.rfl Subset.rfl
        (sdiff_subset_sdiff Subset.rfl subset_union_left)
        (sdiff_subset_sdiff Subset.rfl subset_union_left)
      have hd12 := disjoint_conn22_of_sdiff hAB c₁ c₂ sdiff_subset sdiff_subset
        (fun u hu ↦ mem_sdiff.mpr ⟨(mem_sdiff.mp hu).1,
          fun hm ↦ (mem_sdiff.mp hu).2 (mem_union_right _ hm)⟩)
        (fun u hu ↦ mem_sdiff.mpr ⟨(mem_sdiff.mp hu).1,
          fun hm ↦ (mem_sdiff.mp hu).2 (mem_union_right _ hm)⟩)
      let cs : Fin 3 → Conn22 H c col A B := fun a ↦
        if a = 0 then c₀ else if a = 1 then conn22Mono sdiff_subset sdiff_subset c₁
        else conn22Mono sdiff_subset sdiff_subset c₂
      refine hno66 (hasConn66_iff.mpr ⟨cs, fun a b hab ↦ ?_⟩)
      fin_cases a <;> fin_cases b <;> dsimp only [cs] <;>
        first | exact absurd rfl hab | exact hd01 | exact hd01.symm | exact hd02 | exact hd02.symm |
          exact hd12 | exact hd12.symm
    · exact ⟨(DA₁, DB₁), card_le_two.trans (by decide), card_le_two.trans (by decide), h1⟩
  · exact ⟨(∅, ∅), by simp, by simp, by simpa using h0⟩

private lemma disjoint_conn212_of_sdiff {U : Type*} [DecidableEq U]
    {H : TauCeti.UniformHypergraph 3 U} {c : H.edges → Fin 2} {col : Fin 2}
    {A B C X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Finset U}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (p : Conn212 H c col X₁ Y₁ Z₁) (q : Conn212 H c col X₂ Y₂ Z₂)
    (hX₁ : X₁ ⊆ A) (hY₁ : Y₁ ⊆ B) (hZ₁ : Z₁ ⊆ C)
    (hX₂ : X₂ ⊆ A \ {p.x₁, p.x₂}) (hY₂ : Y₂ ⊆ B \ {p.y₁, p.y₂}) (hZ₂ : Z₂ ⊆ C \ {p.z}) :
    Disjoint (conn212Mono hX₁ hY₁ hZ₁ p).vertexSet
      (conn212Mono (hX₂.trans sdiff_subset) (hY₂.trans sdiff_subset)
        (hZ₂.trans sdiff_subset) q).vertexSet := by
  have hpv : (conn212Mono hX₁ hY₁ hZ₁ p).vertexSet = p.vertexSet := by
    rw [Conn212.vertexSet_def, Conn212.vertexSet_def]; rfl
  have hqv : (conn212Mono (hX₂.trans sdiff_subset) (hY₂.trans sdiff_subset)
      (hZ₂.trans sdiff_subset) q).vertexSet = q.vertexSet := by
    rw [Conn212.vertexSet_def, Conn212.vertexSet_def]; rfl
  rw [hpv, hqv]
  refine Disjoint.mono_right
    (q.vertexSet_subset_union.trans (union_subset_union (union_subset_union hX₂ hY₂) hZ₂))
    (disjoint_left.mpr fun u hup huq ↦ ?_)
  rw [Conn212.vertexSet_def] at hup; simp only [mem_insert, mem_singleton] at hup
  rcases mem_union.mp huq with huAB | huC
  · rcases mem_union.mp huAB with huA | huB
    · rcases hup with rfl | rfl | rfl | rfl | rfl
      exacts [(mem_sdiff.mp huA).2 (mem_insert_self _ _),
        (mem_sdiff.mp huA).2 (mem_insert_of_mem (mem_singleton_self _)),
        disjoint_right.mp hAC (hZ₁ p.hz) (mem_sdiff.mp huA).1,
        disjoint_right.mp hAB (hY₁ p.hy₁) (mem_sdiff.mp huA).1,
        disjoint_right.mp hAB (hY₁ p.hy₂) (mem_sdiff.mp huA).1]
    · rcases hup with rfl | rfl | rfl | rfl | rfl
      exacts [disjoint_left.mp hAB (hX₁ p.hx₁) (mem_sdiff.mp huB).1,
        disjoint_left.mp hAB (hX₁ p.hx₂) (mem_sdiff.mp huB).1,
        disjoint_right.mp hBC (hZ₁ p.hz) (mem_sdiff.mp huB).1,
        (mem_sdiff.mp huB).2 (mem_insert_self _ _),
        (mem_sdiff.mp huB).2 (mem_insert_of_mem (mem_singleton_self _))]
  · rcases hup with rfl | rfl | rfl | rfl | rfl
    exacts [disjoint_left.mp hAC (hX₁ p.hx₁) (mem_sdiff.mp huC).1,
      disjoint_left.mp hAC (hX₁ p.hx₂) (mem_sdiff.mp huC).1,
      (mem_sdiff.mp huC).2 (mem_singleton_self _),
      disjoint_left.mp hBC (hY₁ p.hy₁) (mem_sdiff.mp huC).1,
      disjoint_left.mp hBC (hY₁ p.hy₂) (mem_sdiff.mp huC).1]

private lemma exists_kill_conn212 {U : Type*} [DecidableEq U]
    {H : TauCeti.UniformHypergraph 3 U} {c : H.edges → Fin 2} {col : Fin 2}
    {A B C : Finset U} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hno636 : ¬ HasConn636 H c col A B C) :
    ∃ d : Finset U × Finset U × Finset U, #d.1 ≤ 4 ∧ #d.2.1 ≤ 4 ∧ #d.2.2 ≤ 2 ∧
      ¬ HasConn212 H c col (A \ d.1) (B \ d.2.1) (C \ d.2.2) := by
  by_cases h0 : HasConn212 H c col A B C
  · rcases hasConn212_iff.mp h0 with ⟨c₀⟩
    let DA₁ : Finset U := {c₀.x₁, c₀.x₂}; let DB₁ : Finset U := {c₀.y₁, c₀.y₂}
    let DC₁ : Finset U := {c₀.z}
    by_cases h1 : HasConn212 H c col (A \ DA₁) (B \ DB₁) (C \ DC₁)
    · rcases hasConn212_iff.mp h1 with ⟨c₁⟩
      refine ⟨(DA₁ ∪ {c₁.x₁, c₁.x₂}, DB₁ ∪ {c₁.y₁, c₁.y₂}, DC₁ ∪ {c₁.z}),
        (card_union_le _ _).trans (Nat.add_le_add card_le_two card_le_two),
        (card_union_le _ _).trans (Nat.add_le_add card_le_two card_le_two),
        (card_union_le _ _).trans (by rw [card_singleton, card_singleton]), fun h2 ↦ ?_⟩
      rcases hasConn212_iff.mp h2 with ⟨c₂⟩
      have hd01 := disjoint_conn212_of_sdiff hAB hAC hBC c₀ c₁
        Subset.rfl Subset.rfl Subset.rfl Subset.rfl Subset.rfl Subset.rfl
      have hd02 := disjoint_conn212_of_sdiff hAB hAC hBC c₀ c₂ Subset.rfl Subset.rfl Subset.rfl
        (sdiff_subset_sdiff Subset.rfl subset_union_left)
        (sdiff_subset_sdiff Subset.rfl subset_union_left)
        (sdiff_subset_sdiff Subset.rfl subset_union_left)
      have hd12 := disjoint_conn212_of_sdiff hAB hAC hBC c₁ c₂
        sdiff_subset sdiff_subset sdiff_subset
        (fun u hu ↦ mem_sdiff.mpr ⟨(mem_sdiff.mp hu).1,
          fun hm ↦ (mem_sdiff.mp hu).2 (mem_union_right _ hm)⟩)
        (fun u hu ↦ mem_sdiff.mpr ⟨(mem_sdiff.mp hu).1,
          fun hm ↦ (mem_sdiff.mp hu).2 (mem_union_right _ hm)⟩)
        (fun u hu ↦ mem_sdiff.mpr ⟨(mem_sdiff.mp hu).1,
          fun hm ↦ (mem_sdiff.mp hu).2 (mem_union_right _ hm)⟩)
      let cs : Fin 3 → Conn212 H c col A B C := fun a ↦
        if a = 0 then c₀ else if a = 1 then conn212Mono sdiff_subset sdiff_subset sdiff_subset c₁
        else conn212Mono sdiff_subset sdiff_subset sdiff_subset c₂
      refine hno636 (hasConn636_iff.mpr ⟨cs, fun a b hab ↦ ?_⟩)
      fin_cases a <;> fin_cases b <;> dsimp only [cs] <;>
        first | exact absurd rfl hab | exact hd01 | exact hd01.symm | exact hd02 | exact hd02.symm |
          exact hd12 | exact hd12.symm
    · exact ⟨(DA₁, DB₁, DC₁), card_le_two.trans (by decide), card_le_two.trans (by decide),
        by rw [card_singleton]; decide, h1⟩
  · exact ⟨(∅, ∅, ∅), by simp, by simp, by simp, by simpa using h0⟩

private lemma card_window_neighbors_le {m k : ℕ} (i : Fin m) :
    #(univ.filter (fun j : Fin m ↦ j ≠ i ∧ i.1 ≤ j.1 + k ∧ j.1 ≤ i.1 + k)) ≤ 2 * k := by
  let N := univ.filter (fun j : Fin m ↦ j ≠ i ∧ i.1 ≤ j.1 + k ∧ j.1 ≤ i.1 + k)
  let shift : Fin m → ℕ := fun j ↦ j.1 - (i.1 - k)
  have hinj : Set.InjOn shift N := fun j₁ hj₁ j₂ hj₂ hEq ↦ by
    have := (mem_filter.mp hj₁).2; have := (mem_filter.mp hj₂).2
    exact Fin.ext (by dsimp [shift] at hEq; omega)
  have hsub : N.image shift ⊆ (range (2 * k + 1)).erase (i.1 - (i.1 - k)) := by
    intro d hd; rcases mem_image.mp hd with ⟨j, hj, rfl⟩
    rcases (mem_filter.mp hj).2 with ⟨hji, h1, h2⟩; have := Fin.val_ne_of_ne hji
    exact mem_erase.mpr ⟨by dsimp [shift]; omega, mem_range.mpr (by dsimp [shift]; omega)⟩
  have herase_card : #((range (2 * k + 1)).erase (i.1 - (i.1 - k))) = 2 * k := by
    have := card_erase_add_one (mem_range.mpr (show i.1 - (i.1 - k) < 2 * k + 1 by omega))
    rw [card_range] at this; omega
  exact (card_image_of_injOn hinj).symm.trans_le ((card_le_card hsub).trans_eq herase_card)

/-- **Connector cleanup along a `k`-th power path**: given an injective vertex sequence
`v : Fin m → V` inside `V'` whose pairs within index distance `≤ k` are adjacent in
`G.graphPower k` and span neither `(6,6)`-connectors nor `(6,3,6)`-connectors of color `col` across
clusters `H' (v i) ⊆ clusterFinset (v i) t'` of size at least `8 * k + 40 * k ^ 2 + 5`, there exist
pairwise disjoint subclusters `Hstar : Fin m → Finset (V × Fin t')` with `Hstar i ⊆ H' (v i)` and
`5 ≤ #(Hstar i)` free of `(2,2)`-connectors and `(2,1,2)`-connectors of color `col` across all
index windows of width `≤ k`, while every distinct vertex triple from clusters whose base vertices
are pairwise equal or `G.graphPower k`-adjacent (in particular at pairwise index distance `≤ k`)
forms a hyperedge of `triangleHypergraph (graphBlowup (graphPower G k) t')`. -/
theorem exists_clean_cluster_sequence {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k m t' : ℕ}
    (c : (triangleHypergraph (graphBlowup (graphPower G k) t')).edges → Fin 2)
    (col : Fin 2) {V' : Finset V} {v : Fin m → V}
    (hv_inj : Function.Injective v) (hv_mem : ∀ i : Fin m, v i ∈ V')
    (hv_adj : ∀ i j : Fin m, i ≠ j → (i.1 ≤ j.1 + k ∧ j.1 ≤ i.1 + k) →
      (graphPower G k).Adj (v i) (v j))
    {H' : V → Finset (V × Fin t')} (hH'_sub : ∀ u ∈ V', H' u ⊆ clusterFinset u t')
    (hH'_card : ∀ u ∈ V', 8 * k + 40 * k ^ 2 + 5 ≤ #(H' u))
    (hno66 : ∀ i j : Fin m, i ≠ j → (i.1 ≤ j.1 + k ∧ j.1 ≤ i.1 + k) →
      ¬ HasConn66 (triangleHypergraph (graphBlowup (graphPower G k) t'))
        c col (H' (v i)) (H' (v j)))
    (hno636 : ∀ i j r : Fin m, i ≠ j → i ≠ r → j ≠ r →
      (i.1 ≤ j.1 + k ∧ j.1 ≤ i.1 + k) → (i.1 ≤ r.1 + k ∧ r.1 ≤ i.1 + k) →
      (j.1 ≤ r.1 + k ∧ r.1 ≤ j.1 + k) →
      ¬ HasConn636 (triangleHypergraph (graphBlowup (graphPower G k) t'))
        c col (H' (v i)) (H' (v j)) (H' (v r))) :
    let H := triangleHypergraph (graphBlowup (graphPower G k) t')
    ∃ Hstar : Fin m → Finset (V × Fin t'),
      (∀ i : Fin m, Hstar i ⊆ H' (v i)) ∧ (∀ i : Fin m, 5 ≤ #(Hstar i)) ∧
      Pairwise (fun i j : Fin m ↦ Disjoint (Hstar i) (Hstar j)) ∧
      (∀ i j : Fin m, i ≠ j → (i.1 ≤ j.1 + k ∧ j.1 ≤ i.1 + k) →
        ¬ HasConn22 H c col (Hstar i) (Hstar j)) ∧
      (∀ i j r : Fin m, i ≠ j → i ≠ r → j ≠ r →
        (i.1 ≤ j.1 + k ∧ j.1 ≤ i.1 + k) → (i.1 ≤ r.1 + k ∧ r.1 ≤ i.1 + k) →
        (j.1 ≤ r.1 + k ∧ r.1 ≤ j.1 + k) →
        ¬ HasConn212 H c col (Hstar i) (Hstar j) (Hstar r)) ∧
      (∀ (i j r : Fin m) {x y z : V × Fin t'},
        x ∈ Hstar i → y ∈ Hstar j → z ∈ Hstar r → x ≠ y → x ≠ z → y ≠ z →
        (v i = v j ∨ (graphPower G k).Adj (v i) (v j)) →
        (v i = v r ∨ (graphPower G k).Adj (v i) (v r)) →
        (v j = v r ∨ (graphPower G k).Adj (v j) (v r)) →
        ({x, y, z} : Finset (V × Fin t')) ∈ H.edges) ∧
      (∀ (i j r : Fin m) {x y z : V × Fin t'},
        x ∈ Hstar i → y ∈ Hstar j → z ∈ Hstar r → x ≠ y → x ≠ z → y ≠ z →
        (i.1 ≤ j.1 + k ∧ j.1 ≤ i.1 + k) → (i.1 ≤ r.1 + k ∧ r.1 ≤ i.1 + k) →
        (j.1 ≤ r.1 + k ∧ r.1 ≤ j.1 + k) →
        ({x, y, z} : Finset (V × Fin t')) ∈ H.edges) := by
  classical
  let H := triangleHypergraph (graphBlowup (graphPower G k) t')
  have hdisj_H' : ∀ {i j : Fin m}, i ≠ j → Disjoint (H' (v i)) (H' (v j)) := fun hij ↦
    (disjoint_clusterFinset (hv_inj.ne hij) t').mono
      (hH'_sub _ (hv_mem _)) (hH'_sub _ (hv_mem _))
  let Valid22 : Fin m → Fin m → Prop := fun a b ↦ a < b ∧ a.1 ≤ b.1 + k ∧ b.1 ≤ a.1 + k
  let D22 : Fin m → Fin m → Finset (V × Fin t') × Finset (V × Fin t') := fun a b ↦
    if h : Valid22 a b then
      (exists_kill_conn22 (hdisj_H' h.1.ne) (hno66 a b h.1.ne h.2)).choose else (∅, ∅)
  have hD22 (a b : Fin m) : #(D22 a b).1 ≤ 4 ∧ #(D22 a b).2 ≤ 4 ∧
      (Valid22 a b → ¬ HasConn22 H c col (H' (v a) \ (D22 a b).1) (H' (v b) \ (D22 a b).2)) := by
    by_cases h : Valid22 a b
    · simp only [D22, h, ↓reduceDIte]
      have hs := (exists_kill_conn22 (hdisj_H' h.1.ne) (hno66 a b h.1.ne h.2)).choose_spec
      exact ⟨hs.1, hs.2.1, fun _ ↦ hs.2.2⟩
    · exact ⟨by simp [D22, h], by simp [D22, h], fun hv ↦ absurd hv h⟩
  let Valid212 : Fin m → Fin m → Fin m → Prop := fun a b mid ↦
    a < b ∧ a ≠ mid ∧ b ≠ mid ∧ (a.1 ≤ b.1 + k ∧ b.1 ≤ a.1 + k) ∧
      (a.1 ≤ mid.1 + k ∧ mid.1 ≤ a.1 + k) ∧ (b.1 ≤ mid.1 + k ∧ mid.1 ≤ b.1 + k)
  let D212 : Fin m → Fin m → Fin m →
      Finset (V × Fin t') × Finset (V × Fin t') × Finset (V × Fin t') := fun a b mid ↦
    if h : Valid212 a b mid then
      (exists_kill_conn212 (hdisj_H' h.1.ne) (hdisj_H' h.2.1) (hdisj_H' h.2.2.1)
        (hno636 a b mid h.1.ne h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)).choose
    else (∅, ∅, ∅)
  have hD212 (a b mid : Fin m) :
      #(D212 a b mid).1 ≤ 4 ∧ #(D212 a b mid).2.1 ≤ 4 ∧ #(D212 a b mid).2.2 ≤ 2 ∧
      (Valid212 a b mid → ¬ HasConn212 H c col (H' (v a) \ (D212 a b mid).1)
        (H' (v b) \ (D212 a b mid).2.1) (H' (v mid) \ (D212 a b mid).2.2)) := by
    by_cases h : Valid212 a b mid
    · simp only [D212, h, ↓reduceDIte]
      have hs := (exists_kill_conn212 (hdisj_H' h.1.ne) (hdisj_H' h.2.1) (hdisj_H' h.2.2.1)
        (hno636 a b mid h.1.ne h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)).choose_spec
      exact ⟨hs.1, hs.2.1, hs.2.2.1, fun _ ↦ hs.2.2.2⟩
    · exact ⟨by simp [D212, h], by simp [D212, h], by simp [D212, h], fun hv ↦ absurd hv h⟩
  let N : Fin m → Finset (Fin m) := fun i ↦
    univ.filter (fun j : Fin m ↦ j ≠ i ∧ i.1 ≤ j.1 + k ∧ j.1 ≤ i.1 + k)
  let P : Fin m → Finset (Fin m × Fin m) := fun i ↦
    (N i ×ˢ N i).filter (fun pq ↦ pq.1 < pq.2 ∧ pq.1.1 ≤ pq.2.1 + k ∧ pq.2.1 ≤ pq.1.1 + k)
  let pairPiece : Fin m → Fin m → Finset (V × Fin t') := fun i j ↦
    if i < j then (D22 i j).1 else (D22 j i).2
  let triEndPiece : Fin m → Fin m → Fin m → Finset (V × Fin t') := fun i other mid ↦
    if i < other then (D212 i other mid).1 else (D212 other i mid).2.1
  let triPiece : Fin m → (Fin m × Fin m) → Finset (V × Fin t') := fun i pq ↦
    (D212 pq.1 pq.2 i).2.2 ∪ triEndPiece i pq.1 pq.2 ∪ triEndPiece i pq.2 pq.1
  let bad : Fin m → Finset (V × Fin t') := fun i ↦
    (N i).biUnion (pairPiece i) ∪ (P i).biUnion (triPiece i)
  let Hstar : Fin m → Finset (V × Fin t') := fun i ↦ H' (v i) \ bad i
  have hpairPiece_card : ∀ i j : Fin m, #(pairPiece i j) ≤ 4 := fun i j ↦ by
    dsimp only [pairPiece]; split_ifs <;> [exact (hD22 i j).1; exact (hD22 j i).2.1]
  have htriEnd_card : ∀ i other mid : Fin m, #(triEndPiece i other mid) ≤ 4 := fun i o mid ↦ by
    dsimp only [triEndPiece]; split_ifs <;> [exact (hD212 i o mid).1; exact (hD212 o i mid).2.1]
  have htriPiece_card : ∀ i pq, #(triPiece i pq) ≤ 10 := fun i pq ↦ by
    dsimp only [triPiece]
    have := card_union_le ((D212 pq.1 pq.2 i).2.2 ∪ triEndPiece i pq.1 pq.2)
      (triEndPiece i pq.2 pq.1)
    have := card_union_le (D212 pq.1 pq.2 i).2.2 (triEndPiece i pq.1 pq.2)
    have := (hD212 pq.1 pq.2 i).2.2.1
    have := htriEnd_card i pq.1 pq.2; have := htriEnd_card i pq.2 pq.1; omega
  have hbad_card : ∀ i : Fin m, #(bad i) ≤ 8 * k + 40 * k ^ 2 := by
    intro i; have hNi : #(N i) ≤ 2 * k := card_window_neighbors_le i
    have hPi : #(P i) ≤ 4 * k ^ 2 := ((card_filter_le _ _).trans_eq (card_product _ _)).trans
      ((Nat.mul_le_mul hNi hNi).trans_eq (by ring))
    have hc1 : #((N i).biUnion (pairPiece i)) ≤ 8 * k :=
      (card_biUnion_le.trans (sum_le_sum fun j _ ↦ hpairPiece_card i j)).trans
        (by rw [sum_const, smul_eq_mul]; exact (Nat.mul_le_mul_right 4 hNi).trans_eq (by ring))
    have hc2 : #((P i).biUnion (triPiece i)) ≤ 40 * k ^ 2 :=
      (card_biUnion_le.trans (sum_le_sum fun pq _ ↦ htriPiece_card i pq)).trans
        (by rw [sum_const, smul_eq_mul]; exact (Nat.mul_le_mul_right 10 hPi).trans_eq (by ring))
    exact (card_union_le _ _).trans (Nat.add_le_add hc1 hc2)
  have hcluster_edge : ∀ (i j r : Fin m) {x y z : V × Fin t'},
      x ∈ Hstar i → y ∈ Hstar j → z ∈ Hstar r → x ≠ y → x ≠ z → y ≠ z →
      (v i = v j ∨ (graphPower G k).Adj (v i) (v j)) →
      (v i = v r ∨ (graphPower G k).Adj (v i) (v r)) →
      (v j = v r ∨ (graphPower G k).Adj (v j) (v r)) →
      ({x, y, z} : Finset (V × Fin t')) ∈ H.edges := by
    intro i j r x y z hx hy hz hxy hxz hyz h12 h13 h23
    exact mem_triangleHypergraph_graphBlowup_of_cluster
      (hH'_sub _ (hv_mem i) (sdiff_subset hx)) (hH'_sub _ (hv_mem j) (sdiff_subset hy))
      (hH'_sub _ (hv_mem r) (sdiff_subset hz)) hxy hxz hyz h12 h13 h23
  refine ⟨Hstar, fun _ ↦ sdiff_subset, fun i ↦ ?_, fun i j hij ↦ ?_, ?_, ?_, hcluster_edge, ?_⟩
  · have hcov : H' (v i) ⊆ Hstar i ∪ bad i := fun u hu ↦
      if hub : u ∈ bad i then mem_union_right _ hub else mem_union_left _ (mem_sdiff.mpr ⟨hu, hub⟩)
    have := (hH'_card (v i) (hv_mem i)).trans ((card_le_card hcov).trans (card_union_le _ _))
    have := hbad_card i; omega
  · exact (hdisj_H' hij).mono sdiff_subset sdiff_subset
  · suffices hord : ∀ a b : Fin m, a < b → (a.1 ≤ b.1 + k ∧ b.1 ≤ a.1 + k) →
        ¬ HasConn22 H c col (Hstar a) (Hstar b) by
      intro i j hij hik hconn; rcases lt_or_gt_of_ne hij with hlt | hgt
      exacts [hord i j hlt hik hconn, hord j i hgt ⟨hik.2, hik.1⟩ hconn.symm]
    intro a b hab hik hconn; rcases hasConn22_iff.mp hconn with ⟨conn⟩
    have hsubL : Hstar a ⊆ H' (v a) \ (D22 a b).1 := sdiff_subset_sdiff Subset.rfl fun u hu ↦
      mem_union_left _ (mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, hab.ne', hik⟩,
        by simpa [pairPiece, hab] using hu⟩)
    have hsubR : Hstar b ⊆ H' (v b) \ (D22 a b).2 := sdiff_subset_sdiff Subset.rfl fun u hu ↦
      mem_union_left _ (mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, hab.ne, hik.2, hik.1⟩,
        by simpa [pairPiece, not_lt_of_gt hab] using hu⟩)
    exact (hD22 a b).2.2 ⟨hab, hik⟩ (hasConn22_iff.mpr ⟨conn22Mono hsubL hsubR conn⟩)
  · suffices hord : ∀ a b mid : Fin m, a < b → a ≠ mid → b ≠ mid →
        (a.1 ≤ b.1 + k ∧ b.1 ≤ a.1 + k) → (a.1 ≤ mid.1 + k ∧ mid.1 ≤ a.1 + k) →
        (b.1 ≤ mid.1 + k ∧ mid.1 ≤ b.1 + k) →
        ¬ HasConn212 H c col (Hstar a) (Hstar b) (Hstar mid) by
      intro i j r hij hir hjr h12 h13 h23 hconn; rcases lt_or_gt_of_ne hij with hlt | hgt
      exacts [hord i j r hlt hir hjr h12 h13 h23 hconn,
        hord j i r hgt hjr hir ⟨h12.2, h12.1⟩ h23 h13 hconn.symm]
    intro a b mid hab hamid hbmid h12 h13 h23 hconn; rcases hasConn212_iff.mp hconn with ⟨conn⟩
    have htriEnd_sub : ∀ (i other : Fin m), other ∈ N i → mid ∈ N i → other ≠ mid →
        (other.1 ≤ mid.1 + k ∧ mid.1 ≤ other.1 + k) → triEndPiece i other mid ⊆ bad i := by
      intro i other hother hmid hom hdist u hu; refine mem_union_right _ ?_
      rcases lt_or_gt_of_ne hom with hlt | hgt
      · exact mem_biUnion.mpr ⟨(other, mid),
          mem_filter.mpr ⟨mem_product.mpr ⟨hother, hmid⟩, hlt, hdist⟩,
          mem_union_left _ (mem_union_right _ hu)⟩
      · exact mem_biUnion.mpr ⟨(mid, other),
          mem_filter.mpr ⟨mem_product.mpr ⟨hmid, hother⟩, hgt, hdist.2, hdist.1⟩,
          mem_union_right _ hu⟩
    have hsubL : Hstar a ⊆ H' (v a) \ (D212 a b mid).1 := sdiff_subset_sdiff Subset.rfl fun u hu ↦
      htriEnd_sub a b (mem_filter.mpr ⟨mem_univ _, hab.ne', h12⟩)
        (mem_filter.mpr ⟨mem_univ _, hamid.symm, h13⟩) hbmid h23
        (by simpa [triEndPiece, hab] using hu)
    have hsubR : Hstar b ⊆ H' (v b) \ (D212 a b mid).2.1 := sdiff_subset_sdiff Subset.rfl fun u hu ↦
      htriEnd_sub b a (mem_filter.mpr ⟨mem_univ _, hab.ne, h12.2, h12.1⟩)
        (mem_filter.mpr ⟨mem_univ _, hbmid.symm, h23⟩) hamid h13
        (by simpa [triEndPiece, not_lt_of_gt hab] using hu)
    have hsubM : Hstar mid ⊆ H' (v mid) \ (D212 a b mid).2.2 :=
      sdiff_subset_sdiff Subset.rfl fun u hu ↦ mem_union_right _
        (mem_biUnion.mpr ⟨(a, b), mem_filter.mpr
          ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hamid, h13.2, h13.1⟩,
            mem_filter.mpr ⟨mem_univ _, hbmid, h23.2, h23.1⟩⟩, hab, h12⟩,
          mem_union_left _ (mem_union_left _ hu)⟩)
    exact (hD212 a b mid).2.2.2 ⟨hab, hamid, hbmid, h12, h13, h23⟩
      (hasConn212_iff.mpr ⟨conn212Mono hsubL hsubR hsubM conn⟩)
  · intro i j r x y z hx hy hz hxy hxz hyz h12 h13 h23
    have hrel : ∀ (p q : Fin m), (p.1 ≤ q.1 + k ∧ q.1 ≤ p.1 + k) →
        v p = v q ∨ (graphPower G k).Adj (v p) (v q) := fun p q hpq ↦
      if hEq : p = q then Or.inl (congrArg v hEq) else Or.inr (hv_adj p q hEq hpq)
    exact hcluster_edge i j r hx hy hz hxy hxz hyz (hrel i j h12) (hrel i r h13) (hrel j r h23)

/-- Concrete non-vacuity witness on `SimpleGraph.pathGraph 4`: its `2`-nd power makes vertices `0`
and `2` adjacent, its `3`-blow-up triangle hypergraph contains monochromatic intra-cluster
triples, and `exists_majority_mono_clusters` produces a majority vertex subset of size at least
`2`. -/
theorem pathGraph_four_connectors_witness :
    let G := SimpleGraph.pathGraph 4
    let H := triangleHypergraph (graphBlowup (graphPower G 2) 3)
    (graphPower G 2).Adj 0 2 ∧
      ({((0 : Fin 4), (0 : Fin 3)), (0, 1), (0, 2)} : Finset (Fin 4 × Fin 3)) ∈ H.edges ∧
      ∃ (col : Fin 2) (V' : Finset (Fin 4)) (H' : Fin 4 → Finset (Fin 4 × Fin 3)),
        2 ≤ #V' ∧ (∀ v ∈ V', #(H' v) = 3) ∧
        ∀ v ∈ V', ∀ e : Finset (Fin 4 × Fin 3), e ⊆ H' v → #e = 3 →
          e ∈ (colorSubhypergraph H (fun _ ↦ 0) col).edges := by
  dsimp only; let G := SimpleGraph.pathGraph 4
  have hadj01 : G.Adj 0 1 := SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
  have hadj12 : G.Adj 1 2 := SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
  have hpow02 : (graphPower G 2).Adj 0 2 :=
    graphPower_adj_of_walk (by decide) (hadj01.toWalk.concat hadj12) (by simp)
  have htri : ({((0 : Fin 4), (0 : Fin 3)), (0, 1), (0, 2)} : Finset (Fin 4 × Fin 3)) ∈
      (triangleHypergraph (graphBlowup (graphPower G 2) 3)).edges :=
    mem_triangleHypergraph_graphBlowup_of_cluster (u₁ := 0) (u₂ := 0) (u₃ := 0)
      (by simp) (by simp) (by simp) (by decide) (by decide) (by decide)
      (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  have hramsey : hypergraphRamsey₂ 3 3 3 ≤ 3 := by
    rw [hypergraphRamsey₂_le_iff, isHypergraphRamsey₂_iff]; intro c
    rcases Fin.exists_fin_two.mp ⟨c ⟨univ, Fintype.card_fin 3⟩, rfl⟩ with hc0 | hc1
    · refine Or.inl ⟨univ, Fintype.card_fin 3, isUniformMono_iff.mpr fun e he _ ↦ ?_⟩
      exact (congrArg c
        (Subtype.ext (eq_univ_of_card e (he.trans (Fintype.card_fin 3).symm)))).trans hc0
    · refine Or.inr ⟨univ, Fintype.card_fin 3, isUniformMono_iff.mpr fun e he _ ↦ ?_⟩
      exact (congrArg c
        (Subtype.ext (eq_univ_of_card e (he.trans (Fintype.card_fin 3).symm)))).trans hc1
  obtain ⟨col, V', H', hcardV', _, hmono⟩ :=
    exists_majority_mono_clusters (G := G) (k := 2) hramsey (fun _ ↦ (0 : Fin 2))
  rw [Fintype.card_fin] at hcardV'
  exact ⟨hpow02, htri, col, V', H', by omega, fun v hv ↦ (hmono v hv).1,
    fun v hv ↦ (hmono v hv).2⟩

end ConnectorCleanup

end Papers.arxiv_1907_08086
