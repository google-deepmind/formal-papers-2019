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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Theta
public import Papers.arxiv_1907_08086.Connectors
public import Papers.arxiv_1907_08086.Defs
public import Papers.arxiv_1907_08086.PseudorandomGraph
public import Papers.arxiv_1907_08086.RedPath
public import Papers.arxiv_1907_08086.TwoThreeGraph

/-!
# Linear Size-Ramsey Number of $3$-Uniform Tight Paths and $(2r/3)$-Paths

This module completes the formalization of *The size-Ramsey number of 3-uniform tight paths* by
Han, Kohayakawa, Letzter, Mota, and Parczyk (`arXiv:1907.08086v3`, *Advances in Combinatorics*
2021:5) under standard Lean axioms, assembling the sparse pseudorandom graph existence, alternating
path finder, `(2,3)`-graph transversal dichotomy, connector cleanup, and inductive end-tuple
extension into the main hypergraph size-Ramsey bounds:

1. **Red tight paths from auxiliary-avoiding power paths**:
   `exists_red_tightPath_of_powerPath_avoiding_aux` and
   `embeds_red_tightPath_of_powerPath_avoiding_aux` combine `exists_clean_cluster_sequence` at
   $k = 34$, $m = 17 n$ with `exists_propertyQStrong_all` to embed $P^{(3)}_n$ into the red
   subhypergraph inside $\bigcup_{u \in V'} H'(u)$ whenever $P^{34}_{17 n}$ avoids all edges of the
   auxiliary `(2,3)`-graph $F$.
2. **Bounded-degree linear-size host hypergraph construction**:
   `exists_host_hypergraph_sizeRamsey_tightPath_three` constructs for all sufficiently large $n$ a
   bounded-degree simple graph $G$ on $a n$ vertices whose $34$-th power $t'$-blow-up triangle
   $3$-graph $H$ satisfies $H \to (P^{(3)}_n)_2$, $|E(H)| \le (a b^{70} {t'}^4) n$, and
   $\Delta(H) \le b^{70} {t'}^3$.
3. **Linear $2$-color size-Ramsey bound and asymptotic optimality for $P^{(3)}_n$**:
   `exists_linear_bound_sizeRamsey_tightPath_three`, `sizeRamsey_two_tightPath_three_isBigO`, and
   `sizeRamsey_two_tightPath_three_isTheta` establish $\hat{r}_2(P^{(3)}_n) \le C n$,
   $\hat{r}_2(P^{(3)}_n) = O(n)$, and $\hat{r}_2(P^{(3)}_n) = \Theta(n)$.
4. **Vertex-inflation corollary for $r$-uniform $(2r/3)$-paths ($3 \mid r$)**:
   `exists_linear_bound_sizeRamsey_ellPath_two_thirds`,
   `sizeRamsey_two_ellPath_two_thirds_isBigO`, and `sizeRamsey_two_ellPath_two_thirds_isTheta`
   establish $\hat{r}_2(P^{(r)}_{n, 2r/3}) = O(n)$ for all $r$ divisible by $3$ (and $\Theta(n)$
   for $r \ge 3$).
5. **Intended-domain non-vacuity witness**:
   `claim_red_tightPath_pathGraph_witness` instantiates the auxiliary-avoiding power-path theorem at
   $n = 4$ ($68$ base vertices on `SimpleGraph.pathGraph 68` and cluster size $t' = 46517$) on a
   genuine sparse blow-up triangle hypergraph host with monochromatic color-$0$ clusters and
   inter-cluster color-$1$ edges.

## Main declarations

- `Papers.arxiv_1907_08086.exists_red_tightPath_of_powerPath_avoiding_aux`,
  `Papers.arxiv_1907_08086.embeds_red_tightPath_of_powerPath_avoiding_aux`
- `Papers.arxiv_1907_08086.exists_host_hypergraph_sizeRamsey_tightPath_three`
- `Papers.arxiv_1907_08086.exists_linear_bound_sizeRamsey_tightPath_three`,
  `Papers.arxiv_1907_08086.sizeRamsey_two_tightPath_three_isBigO`,
  `Papers.arxiv_1907_08086.sizeRamsey_two_tightPath_three_isTheta`
- `Papers.arxiv_1907_08086.exists_linear_bound_sizeRamsey_ellPath_two_thirds`,
  `Papers.arxiv_1907_08086.sizeRamsey_two_ellPath_two_thirds_isBigO`,
  `Papers.arxiv_1907_08086.sizeRamsey_two_ellPath_two_thirds_isTheta`
- `Papers.arxiv_1907_08086.claim_red_tightPath_pathGraph_witness`

## Source correspondence

- `tight.tex` (`arXiv:1907.08086v3`):
  - Section 1, Theorem 1 (lines 195–203):
    `exists_linear_bound_sizeRamsey_tightPath_three`, `sizeRamsey_two_tightPath_three_isBigO`,
    `sizeRamsey_two_tightPath_three_isTheta`.
  - Section 1, Corollary 2 (lines 208–220):
    `exists_linear_bound_sizeRamsey_ellPath_two_thirds`,
    `sizeRamsey_two_ellPath_two_thirds_isBigO`, `sizeRamsey_two_ellPath_two_thirds_isTheta`.
  - Section 4, Host construction and proof of Theorem 1 (lines 518–676):
    `exists_host_hypergraph_sizeRamsey_tightPath_three`.
  - Section 4, Claim 7 (lines 678–682, 836–838):
    `exists_red_tightPath_of_powerPath_avoiding_aux`,
    `embeds_red_tightPath_of_powerPath_avoiding_aux`, `claim_red_tightPath_pathGraph_witness`.

## Formalization notes

None.
-/

public section

open Finset BigOperators

namespace Papers.arxiv_1907_08086

/-! ### 1. Red Tight Path from an Auxiliary-Avoiding Power Path -/

section RedTightPathClaim

private lemma tightPathEdge_three_fin {m t : ℕ} (ht : t + 3 ≤ m) :
    tightPathEdge 3 m t =
      {⟨t, by omega⟩, ⟨t + 1, by omega⟩, ⟨t + 2, by omega⟩} := by
  ext j
  simp only [mem_tightPathEdge_iff, mem_insert, mem_singleton,
    Fin.ext_iff]
  omega

/-- If `v : Fin (17 * n) → {u : V // u ∈ V'}` is an injective `34`-th power path in
`G.graphPower 34` along clusters `H' u ⊆ clusterFinset u t'` of size at least
`8 * 34 + 40 * 34 ^ 2 + 5` such that no pair or triangle within index distance `34` forms a
`2`-edge or `3`-edge of `auxTwoThreeGraph H c 0 H' V'`, then `tightPath 3 n` embeds into the
color-`1` subhypergraph `colorSubhypergraph H c 1` with all vertices in `V'.biUnion H'`. -/
theorem exists_red_tightPath_of_powerPath_avoiding_aux {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {t' n : ℕ}
    (c : (triangleHypergraph (graphBlowup (graphPower G 34) t')).edges → Fin 2)
    {V' : Finset V} {H' : V → Finset (V × Fin t')}
    (hH'_sub : ∀ u ∈ V', H' u ⊆ clusterFinset u t')
    (hH'_card : ∀ u ∈ V', 8 * 34 + 40 * 34 ^ 2 + 5 ≤ #(H' u))
    {v : Fin (17 * n) → {u : V // u ∈ V'}}
    (hv_inj : Function.Injective v)
    (hv_adj : ∀ i j : Fin (17 * n), i ≠ j → (i.1 ≤ j.1 + 34 ∧ j.1 ≤ i.1 + 34) →
      (graphPower G 34).Adj (v i).1 (v j).1)
    (hno_adj2 : ∀ i j : Fin (17 * n), i ≠ j → (i.1 ≤ j.1 + 34 ∧ j.1 ≤ i.1 + 34) →
      ¬ (auxTwoThreeGraph (triangleHypergraph (graphBlowup (graphPower G 34) t'))
        c 0 H' V').Adj2 (v i) (v j))
    (hno_adj3 : ∀ i j r : Fin (17 * n), i ≠ j → i ≠ r → j ≠ r →
      (i.1 ≤ j.1 + 34 ∧ j.1 ≤ i.1 + 34) → (i.1 ≤ r.1 + 34 ∧ r.1 ≤ i.1 + 34) →
      (j.1 ≤ r.1 + 34 ∧ r.1 ≤ j.1 + 34) →
      ¬ (auxTwoThreeGraph (triangleHypergraph (graphBlowup (graphPower G 34) t'))
        c 0 H' V').Adj3 (v i) (v j) (v r)) :
    ∃ φ : Fin n ↪ V × Fin t',
      (∀ j : Fin n, φ j ∈ V'.biUnion H') ∧
      ∀ e ∈ (tightPath 3 n).edges,
        e.map φ ∈ (colorSubhypergraph
          (triangleHypergraph (graphBlowup (graphPower G 34) t')) c 1).edges := by
  let H := triangleHypergraph (graphBlowup (graphPower G 34) t')
  have hvBase_inj : Function.Injective (fun i : Fin (17 * n) ↦ (v i).1) :=
    fun _ _ hEq ↦ hv_inj (Subtype.ext hEq)
  have hno66 : ∀ i j : Fin (17 * n), i ≠ j → (i.1 ≤ j.1 + 34 ∧ j.1 ≤ i.1 + 34) →
      ¬ HasConn66 H c 0 (H' (v i).1) (H' (v j).1) :=
    fun i j hij hik h66 ↦ hno_adj2 i j hij hik (auxTwoThreeGraph_adj2.mpr ⟨hv_inj.ne hij, h66⟩)
  have hno636 : ∀ i j r : Fin (17 * n), i ≠ j → i ≠ r → j ≠ r →
      (i.1 ≤ j.1 + 34 ∧ j.1 ≤ i.1 + 34) → (i.1 ≤ r.1 + 34 ∧ r.1 ≤ i.1 + 34) →
      (j.1 ≤ r.1 + 34 ∧ r.1 ≤ j.1 + 34) →
      ¬ HasConn636 H c 0 (H' (v i).1) (H' (v j).1) (H' (v r).1) :=
    fun i j r hij hir hjr h12 h13 h23 h636 ↦ hno_adj3 i j r hij hir hjr h12 h13 h23
      (auxTwoThreeGraph_adj3.mpr ⟨hv_inj.ne hij, hv_inj.ne hir, hv_inj.ne hjr, h636⟩)
  obtain ⟨Hstar, hHstar_sub, hHstar_card, hHstar_disj, hno22, hno212, _, hHstar_tri⟩ :=
    exists_clean_cluster_sequence (G := G) (k := 34) (m := 17 * n) (t' := t') c 0
      hvBase_inj (fun i ↦ (v i).2) hv_adj hH'_sub hH'_card hno66 hno636
  have hHstar_mem_biUnion : ∀ {x : V × Fin t'} (i : Fin (17 * n)),
      x ∈ Hstar i → x ∈ V'.biUnion H' :=
    fun i hx ↦ mem_biUnion.mpr ⟨(v i).1, (v i).2, hHstar_sub i hx⟩
  have hRed : HasRedClusterHypotheses H c n Hstar :=
    hasRedClusterHypotheses_iff.mpr
      ⟨hHstar_disj, hHstar_card,
        fun i j r h1 h2 h3 h4 h5 h6 _ hx _ hy _ hz hxy hxz hyz ↦
          hHstar_tri i j r hx hy hz hxy hxz hyz ⟨h1, h2⟩ ⟨h3, h4⟩ ⟨h5, h6⟩,
        fun i j hij h1 h2 ↦ hno22 i j hij ⟨h1, h2⟩,
        fun i j r hij hir hjr h1 h2 h3 h4 h5 h6 ↦
          hno212 i j r hij hir hjr ⟨h1, h2⟩ ⟨h3, h4⟩ ⟨h5, h6⟩⟩
  rcases n with _ | _ | n'
  · refine ⟨⟨Fin.elim0, fun j ↦ j.elim0⟩, fun j ↦ j.elim0, fun e he ↦ ?_⟩
    rw [tightPath_eq_empty_of_lt (by decide : 0 < 3),
      TauCeti.UniformHypergraph.edges_empty] at he
    exact absurd he (notMem_empty e)
  · let i₀ : Fin (17 * 1) := ⟨0, by decide⟩
    obtain ⟨w₀, hw₀⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 5) (hHstar_card i₀))
    refine ⟨⟨fun _ ↦ w₀, fun a b _ ↦ Fin.ext (by omega)⟩,
      fun _ ↦ hHstar_mem_biUnion i₀ hw₀, fun e he ↦ ?_⟩
    rw [tightPath_eq_empty_of_lt (by decide : 1 < 3),
      TauCeti.UniformHypergraph.edges_empty] at he
    exact absurd he (notMem_empty e)
  · obtain ⟨_, _, _, _, hQS⟩ :=
      exists_propertyQStrong_all (i := n' + 1) hRed (by omega) (by omega)
    rcases (propertyQStrong_iff.mp hQS).2.2.2.2.2.2.2.1 with
      ⟨m₁, p₁, hm₁, hp₁_end, hp₁_verts, _, _⟩
    have hp₁_seq : IsTightPathSeq (colorSubhypergraph H c 1) p₁ := (isEndTuple_iff.mp hp₁_end).2.1
    let φ : Fin (n' + 2) ↪ V × Fin t' :=
      ⟨fun j ↦ p₁ (Fin.castLE hm₁ j),
        (isTightPathSeq_iff.mp hp₁_seq).1.comp (Fin.castLE_injective hm₁)⟩
    refine ⟨φ, fun j ↦ ?_, fun e he ↦ ?_⟩
    · have hmem_block : φ j ∈ blockUnion Hstar (n' + 1) :=
        hp₁_verts (apply_mem_tightPathVertexSet p₁ (Fin.castLE hm₁ j))
      rcases mem_blockUnion_iff.mp hmem_block with ⟨t, _, hxt⟩
      exact hHstar_mem_biUnion t hxt
    · rcases mem_tightPath_edges_iff.mp he with ⟨t, ht, rfl⟩
      rw [tightPathEdge_three_fin ht, map_insert, map_insert, map_singleton]
      exact (isTightPathSeq_iff.mp hp₁_seq).2 ⟨t, by omega⟩

/-- Hypergraph-embedding corollary of `exists_red_tightPath_of_powerPath_avoiding_aux`: under the
same `34`-th power path and auxiliary `(2,3)`-graph avoidance hypotheses, `tightPath 3 n` embeds
into `colorSubhypergraph H c 1` via `UniformHypergraph.Embeds`. -/
theorem embeds_red_tightPath_of_powerPath_avoiding_aux {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {t' n : ℕ}
    (c : (triangleHypergraph (graphBlowup (graphPower G 34) t')).edges → Fin 2)
    {V' : Finset V} {H' : V → Finset (V × Fin t')}
    (hH'_sub : ∀ u ∈ V', H' u ⊆ clusterFinset u t')
    (hH'_card : ∀ u ∈ V', 8 * 34 + 40 * 34 ^ 2 + 5 ≤ #(H' u))
    {v : Fin (17 * n) → {u : V // u ∈ V'}}
    (hv_inj : Function.Injective v)
    (hv_adj : ∀ i j : Fin (17 * n), i ≠ j → (i.1 ≤ j.1 + 34 ∧ j.1 ≤ i.1 + 34) →
      (graphPower G 34).Adj (v i).1 (v j).1)
    (hno_adj2 : ∀ i j : Fin (17 * n), i ≠ j → (i.1 ≤ j.1 + 34 ∧ j.1 ≤ i.1 + 34) →
      ¬ (auxTwoThreeGraph (triangleHypergraph (graphBlowup (graphPower G 34) t'))
        c 0 H' V').Adj2 (v i) (v j))
    (hno_adj3 : ∀ i j r : Fin (17 * n), i ≠ j → i ≠ r → j ≠ r →
      (i.1 ≤ j.1 + 34 ∧ j.1 ≤ i.1 + 34) → (i.1 ≤ r.1 + 34 ∧ r.1 ≤ i.1 + 34) →
      (j.1 ≤ r.1 + 34 ∧ r.1 ≤ j.1 + 34) →
      ¬ (auxTwoThreeGraph (triangleHypergraph (graphBlowup (graphPower G 34) t'))
        c 0 H' V').Adj3 (v i) (v j) (v r)) :
    Embeds (tightPath 3 n)
      (colorSubhypergraph (triangleHypergraph (graphBlowup (graphPower G 34) t')) c 1) := by
  obtain ⟨φ, _, hφ⟩ := exists_red_tightPath_of_powerPath_avoiding_aux G c hH'_sub hH'_card
    hv_inj hv_adj hno_adj2 hno_adj3
  refine embeds_iff.mpr
    ⟨φ, isEmbed_iff.mpr
      ⟨φ.injective, TauCeti.UniformHypergraph.isHom_iff.mpr fun e he ↦ ?_⟩⟩
  rw [← map_eq_image]
  exact hφ e he

end RedTightPathClaim

/-! ### 2. Bounded-Degree Host Hypergraph Construction -/

section HostConstruction

private lemma self_le_hypergraphRamsey₂ (r t : ℕ) : t ≤ hypergraphRamsey₂ r t t := by
  by_contra hlt
  push Not at hlt
  have hR := isHypergraphRamsey₂_iff.mp
    (isHypergraphRamsey₂_hypergraphRamsey₂ r t t) (fun _ ↦ (0 : Fin 2))
  rcases hR with ⟨S, hScard, _⟩ | ⟨S, hScard, _⟩ <;>
    (have hle : #S ≤ hypergraphRamsey₂ r t t :=
      (card_le_univ S).trans_eq (Fintype.card_fin _); omega)

/-- **Bounded-degree linear-edge size-Ramsey host construction for `tightPath 3 n`**: there exist
positive constants `a, b, t', N₁ : ℕ` (`2 ≤ b`, `1 ≤ t'`, `1 ≤ N₁`) such that for every `n ≥ N₁`,
there is a simple graph `G` on `Fin (a * n)` whose `34`-th power `t'`-blow-up triangle `3`-graph
`H := triangleHypergraph (graphBlowup (graphPower G 34) t')` satisfies:
1. `IsSizeRamsey H (tightPath 3 n) 2`,
2. `#H.edges ≤ (a * b ^ 70 * t' ^ 4) * n`,
3. `hypergraphDegree H x ≤ b ^ 70 * t' ^ 3` for every vertex `x`, and
   `hypergraphMaxDegree H ≤ b ^ 70 * t' ^ 3`. -/
theorem exists_host_hypergraph_sizeRamsey_tightPath_three :
    ∃ (a b t' N₁ : ℕ), 0 < a ∧ 2 ≤ b ∧ 1 ≤ t' ∧ 1 ≤ N₁ ∧
      ∀ n : ℕ, N₁ ≤ n →
        ∃ G : SimpleGraph (Fin (a * n)),
          let H := triangleHypergraph (graphBlowup (graphPower G 34) t')
          IsSizeRamsey H (tightPath 3 n) 2 ∧
          #H.edges ≤ (a * b ^ 70 * t' ^ 4) * n ∧
          (∀ x : Fin (a * n) × Fin t', hypergraphDegree H x ≤ b ^ 70 * t' ^ 3) ∧
          (∀ [Nonempty (Fin (a * n) × Fin t')], hypergraphMaxDegree H ≤ b ^ 70 * t' ^ 3) := by
  let t : ℕ := 8 * 34 + 40 * 34 ^ 2 + 5
  let t' : ℕ := hypergraphRamsey₂ 3 t t
  have ht_le_t' : t ≤ t' := self_le_hypergraphRamsey₂ 3 t
  have ht'_pos : 1 ≤ t' := le_trans (by decide : 1 ≤ t) ht_le_t'
  obtain ⟨a₀, ha₀, hL4⟩ :=
    exists_alternating_path_threshold (k := 34) (by decide) (ε := (1 : ℝ) / 35) (by norm_num)
  let a_H2 : ℕ := 35 * a₀
  let c_const : ℕ := 17 * a₀
  let a_L6 : ℕ := 5 ^ 34 * c_const
  let a : ℕ := 2 * a_L6
  have hc_pos : 0 < c_const := Nat.mul_pos (by decide) ha₀
  have ha_pos : 0 < a := Nat.mul_pos (by decide) (Nat.mul_pos (by positivity) hc_pos)
  obtain ⟨b₀, N₀, _, hL3⟩ :=
    exists_sparse_pseudorandom_graph_forall_dec (ε := (1 : ℝ) / 35) (by norm_num) (a := a) ha_pos
  let b : ℕ := max 2 b₀
  let N₁ : ℕ := max N₀ 1
  have hb_ge : 2 ≤ b := le_max_left 2 b₀
  refine ⟨a, b, t', N₁, ha_pos, hb_ge, ht'_pos, le_max_right N₀ 1, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N₀ 1).trans hn)
  obtain ⟨G, hG_deg₀, hG_P1⟩ := hL3 n ((le_max_left N₀ 1).trans hn)
  classical
  have hG_deg : G.maxDegree ≤ b := hG_deg₀.trans (le_max_right 2 b₀)
  let H := triangleHypergraph (graphBlowup (graphPower G 34) t')
  have hH_deg : ∀ x : Fin (a * n) × Fin t', hypergraphDegree H x ≤ b ^ 70 * t' ^ 3 :=
    fun x ↦ degree_triangleHypergraph_graphBlowup_le (k := 34) hb_ge hG_deg ht'_pos x
  have hH_edges : #H.edges ≤ (a * b ^ 70 * t' ^ 4) * n := by
    calc #H.edges
        ≤ Fintype.card (Fin (a * n)) * b ^ (2 * 34 + 2) * t' ^ 4 :=
          card_edges_triangleHypergraph_graphBlowup_le (k := 34) hb_ge hG_deg ht'_pos
      _ = (a * b ^ 70 * t' ^ 4) * n := by rw [Fintype.card_fin]; ring
  refine ⟨G, isSizeRamsey_iff.mpr fun c ↦ ?_, hH_edges, hH_deg,
    fun {_} ↦ maxDegree_le_of_forall_degree_le hH_deg⟩
  obtain ⟨col, V', H', hV'_card, hH'_sub, hH'_mono⟩ :=
    exists_majority_mono_clusters (G := G) (k := 34) (t := t) (t' := t') le_rfl c
  let σ : Fin 2 ≃ Fin 2 := if col = 0 then Equiv.refl (Fin 2) else Equiv.swap 0 1
  have hσ_col : σ col = 0 := by fin_cases col <;> decide
  refine (exists_mono_copy_comp_equiv c σ).mp ?_
  let c' : H.edges → Fin 2 := σ ∘ c
  have hH'_mono0 : ∀ v ∈ V', ∀ e : Finset (Fin (a * n) × Fin t'), e ⊆ H' v → #e = 3 →
      e ∈ (colorSubhypergraph H c' 0).edges := by
    intro v hv e he_sub he_card
    rcases mem_colorSubhypergraph_edges_iff.mp ((hH'_mono v hv).2 e he_sub he_card) with
      ⟨heH, hce⟩
    exact mem_colorSubhypergraph_edges_iff.mpr ⟨heH, by dsimp [c']; rw [hce, hσ_col]⟩
  let F := auxTwoThreeGraph H c' 0 H' V'
  by_cases hFpath : F.HasTwoThreePath n
  · obtain ⟨φ, hφ⟩ := exists_tightPath_of_auxTwoThreePath
      (fun u _ v _ huv ↦ (disjoint_clusterFinset huv t').mono (hH'_sub u) (hH'_sub v))
      (fun v hv ↦ by rw [(hH'_mono v hv).1]; decide)
      hH'_mono0 hFpath
    exact ⟨0, φ, hφ⟩
  · have hV'_ge : 5 ^ (35 - 1) * c_const * n ≤ Fintype.card {v : Fin (a * n) // v ∈ V'} := by
      rw [Fintype.card_coe]
      rw [Fintype.card_fin] at hV'_card
      have ha_eq : a * n = 2 * (5 ^ (35 - 1) * c_const * n) := by
        dsimp only [a, a_L6]; ring
      omega
    obtain ⟨parts₀, hparts₀_disj, hparts₀_card, hparts₀_notrans, _⟩ :=
      exists_disjoint_parts_no_transversal (k := 35) (c := c_const) (n := n)
        (by decide) hc_pos hn_pos F hV'_ge hFpath
    choose parts hparts_sub hparts_card using
      fun i : Fin 35 ↦ exists_subset_card_eq (hparts₀_card i)
    have hparts_disj : Pairwise fun i j : Fin 35 ↦ Disjoint (parts i : Set _) (parts j : Set _) :=
      fun i j hij ↦ (hparts₀_disj hij).mono (coe_subset.mpr (hparts_sub i))
        (coe_subset.mpr (hparts_sub j))
    have hparts_notrans : ¬ F.HasTransversal parts :=
      fun ht ↦ hparts₀_notrans (ht.mono hparts_sub)
    let embV' : {v : Fin (a * n) // v ∈ V'} ↪ Fin (a * n) := Function.Embedding.subtype _
    let Vparts : Fin 35 → Finset (Fin (a * n)) := fun i ↦ (parts i).map embV'
    have hVparts_disj_fin : Pairwise fun i j : Fin 35 ↦ Disjoint (Vparts i) (Vparts j) := by
      intro i j hij
      refine disjoint_left.mpr fun x hxi hxj ↦ ?_
      rcases mem_map.mp hxi with ⟨ui, hui, rfl⟩
      rcases mem_map.mp hxj with ⟨uj, huj, hEq⟩
      exact Set.disjoint_left.mp (hparts_disj hij) hui (Subtype.ext hEq ▸ huj)
    let U : Finset (Fin (a * n)) := univ.biUnion Vparts
    have hU_card_eq : #U = a_H2 * (17 * n) := by
      calc #U
          = ∑ i : Fin 35, #(Vparts i) :=
            card_biUnion fun i _ j _ hij ↦ hVparts_disj_fin hij
        _ = ∑ i : Fin 35, (c_const * n) :=
            sum_congr rfl fun i _ ↦ (card_map embV').trans (hparts_card i)
        _ = a_H2 * (17 * n) := by
            rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
            dsimp only [a_H2, c_const]
            ring
    let UType : Type := (U : Set (Fin (a * n)))
    let A' : Fin 35 → Finset UType :=
      fun i ↦ univ.filter (fun u : UType ↦ u.1 ∈ Vparts i)
    have hA'_disj : Pairwise fun i j : Fin 35 ↦ Disjoint (A' i : Set UType) (A' j : Set UType) := by
      intro i j hij
      refine Set.disjoint_left.mpr fun u hui huj ↦ ?_
      exact disjoint_left.mp (hVparts_disj_fin hij)
        (mem_filter.mp (mem_coe.mp hui)).2 (mem_filter.mp (mem_coe.mp huj)).2
    have hA'_card : ∀ j : Fin 35, #(A' j) = c_const * n := by
      intro j
      have hmap_eq : (A' j).map (Function.Embedding.subtype _) = Vparts j := by
        ext x
        simp only [A', UType, mem_map, mem_filter, mem_univ, true_and,
          Function.Embedding.coe_subtype, Subtype.exists]
        exact ⟨fun ⟨_, _, hx, hEq⟩ ↦ hEq ▸ hx,
          fun hx ↦ ⟨x, mem_coe.mpr (mem_biUnion.mpr ⟨j, mem_univ j, hx⟩), hx, rfl⟩⟩
      rw [← card_map (Function.Embedding.subtype _), hmap_eq, card_map, hparts_card j]
    have hA'_size : ∀ j : Fin 35,
        ((1 : ℝ) / 35) * (a_H2 : ℝ) * ((17 * n : ℕ) : ℝ) ≤ (#(A' j) : ℝ) := by
      intro j
      rw [hA'_card j]
      dsimp only [a_H2, c_const]
      push_cast
      linarith
    have hU_fintype : a_H2 * (17 * n) ≤ Fintype.card UType := by
      have hcard_utype : Fintype.card UType = #U := by simp [UType]
      rw [hcard_utype, hU_card_eq]
    obtain ⟨x', hx'⟩ := hL4 (a := a_H2) (m := 17 * n) (by dsimp [a_H2]; omega)
      (G.induce (U : Set (Fin (a * n)))) hU_fintype
      (hG_P1.induce_finset_mul (l := 17) (by decide) U) A' hA'_disj hA'_size
    have hxG : IsAlternatingPath G Vparts (fun i ↦ (x' i).1) :=
      hx'.of_induce fun _ _ hu ↦ (mem_filter.mp hu).2
    have hxG_mem_V' : ∀ i : Fin (17 * n), (x' i).1 ∈ V' := by
      intro i
      rcases mem_map.mp (((isAlternatingPath_iff G Vparts _).mp hxG).2.2 i) with ⟨u, _, hEq⟩
      exact hEq ▸ u.2
    let v : Fin (17 * n) → {u : Fin (a * n) // u ∈ V'} := fun i ↦ ⟨(x' i).1, hxG_mem_V' i⟩
    have hv_inj : Function.Injective v :=
      fun _ _ hEq ↦ ((isAlternatingPath_iff G Vparts _).mp hxG).1 (Subtype.mk.inj hEq)
    have hv_part : ∀ i : Fin (17 * n),
        ∃ u ∈ parts ⟨i.1 % 35, Nat.mod_lt _ (by decide)⟩, u.1 = (v i).1 := by
      intro i
      rcases mem_map.mp (((isAlternatingPath_iff G Vparts _).mp hxG).2.2 i) with ⟨u, hu, hEq⟩
      exact ⟨u, hu, hEq⟩
    obtain ⟨hno66, hno636⟩ :=
      not_hasConn_of_alternating_no_transversal (k := 34) (m := 17 * n)
        hparts_notrans ((isAlternatingPath_iff G Vparts _).mp hxG).1 hv_part
    obtain ⟨φ, _, hφ⟩ := exists_red_tightPath_of_powerPath_avoiding_aux G c'
      (fun u _ ↦ hH'_sub u)
      (fun u hu ↦ ((hH'_mono u hu).1).symm.le)
      hv_inj
      (fun i j hij hik ↦ hxG.graphPower_adj hij hik)
      (fun i j hij hik hadj2 ↦ hno66 i j hij hik (auxTwoThreeGraph_adj2.mp hadj2).2)
      (fun i j r hij hir hjr h12 h13 h23 hadj3 ↦
        hno636 i j r hij hir hjr h12 h13 h23 (auxTwoThreeGraph_adj3.mp hadj3).2.2.2)
    exact ⟨1, φ, hφ⟩

end HostConstruction

/-! ### 3. Linear Size-Ramsey Number of $3$-Uniform Tight Paths -/

section MainTheorem

/-- **Linear upper bound on the $2$-color size-Ramsey number of $3$-uniform tight paths**: there
exists a constant `C : ℕ` such that `sizeRamsey 2 (tightPath 3 n) ≤ C * n` for every `n : ℕ`. -/
theorem exists_linear_bound_sizeRamsey_tightPath_three :
    ∃ C : ℕ, ∀ n : ℕ, sizeRamsey 2 (tightPath 3 n) ≤ C * n := by
  obtain ⟨a, b, t', N₁, _, _, _, _, hHost⟩ := exists_host_hypergraph_sizeRamsey_tightPath_three
  let C_host : ℕ := a * b ^ 70 * t' ^ 4
  let C_small : ℕ :=
    (range N₁).sup (fun m ↦ sizeRamsey 2 (tightPath 3 m))
  refine ⟨max C_host C_small, fun n ↦ ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    have hempty : (tightPath 3 0).edges = ∅ := by
      rw [tightPath_eq_empty_of_lt (by decide : 0 < 3),
        TauCeti.UniformHypergraph.edges_empty]
    rw [sizeRamsey_eq_zero_of_edges_empty (by decide : 1 ≤ 2) hempty, Nat.mul_zero]
  · by_cases hlt : n < N₁
    · have hle_small : sizeRamsey 2 (tightPath 3 n) ≤ C_small :=
        le_sup (f := fun m ↦ sizeRamsey 2 (tightPath 3 m))
          (mem_range.mpr hlt)
      calc sizeRamsey 2 (tightPath 3 n)
          ≤ max C_host C_small := hle_small.trans (le_max_right C_host C_small)
        _ ≤ max C_host C_small * n :=
            Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn0)
    · obtain ⟨G, hSR, hedges, _, _⟩ := hHost n (Nat.le_of_not_lt hlt)
      calc sizeRamsey 2 (tightPath 3 n)
          ≤ C_host * n := (sizeRamsey_le_card_edges hSR).trans hedges
        _ ≤ max C_host C_small * n := Nat.mul_le_mul_right n (le_max_left C_host C_small)

/-- **Asymptotic Big-$O$ form of the $3$-uniform tight-path size-Ramsey bound**:
$\hat{r}_2(P^{(3)}_n) = O(n)$ as $n \to \infty$. -/
theorem sizeRamsey_two_tightPath_three_isBigO :
    (fun n : ℕ ↦ (sizeRamsey 2 (tightPath 3 n) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  obtain ⟨C, hC⟩ := exists_linear_bound_sizeRamsey_tightPath_three
  refine Asymptotics.IsBigO.of_bound (C : ℝ) (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_natCast, Real.norm_natCast]
  exact_mod_cast hC n

/-- **Exact linear order of magnitude of $\hat{r}_2(P^{(3)}_n)$**: combining the linear upper bound
with the edge-count lower bound `n - 2 ≤ sizeRamsey 2 (tightPath 3 n)` yields
$\hat{r}_2(P^{(3)}_n) = \Theta(n)$ as $n \to \infty$. -/
theorem sizeRamsey_two_tightPath_three_isTheta :
    (fun n : ℕ ↦ (sizeRamsey 2 (tightPath 3 n) : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  refine sizeRamsey_two_tightPath_three_isBigO.antisymm ?_
  refine Asymptotics.IsBigO.of_bound (2 : ℝ) (Filter.eventually_atTop.mpr ⟨4, fun n hn ↦ ?_⟩)
  have hlow := sub_two_le_sizeRamsey_tightPath_three (by omega : 3 ≤ n)
  rw [Real.norm_natCast, Real.norm_natCast]
  exact_mod_cast (show n ≤ 2 * sizeRamsey 2 (tightPath 3 n) by omega)

end MainTheorem

/-! ### 4. Linear Size-Ramsey Number of $r$-Uniform $(2r/3)$-Paths -/

section InflationCorollary

/-- **Linear upper bound on the $2$-color size-Ramsey number of $r$-uniform $(2r/3)$-paths**: for
every `r : ℕ` divisible by `3`, there exists `C : ℕ` such that
`sizeRamsey 2 (ellPath r (2 * r / 3) n) ≤ C * n` for every `n : ℕ`. -/
theorem exists_linear_bound_sizeRamsey_ellPath_two_thirds {r : ℕ} (hr : 3 ∣ r) :
    ∃ C : ℕ, ∀ n : ℕ, sizeRamsey 2 (ellPath r (2 * r / 3) n) ≤ C * n := by
  by_cases hr0 : r = 0
  · subst hr0
    refine ⟨0, fun n ↦ ?_⟩
    simp [sizeRamsey_ellPath_zero (by decide : 1 ≤ 2) n]
  · have hr3 : 3 ≤ r := Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) hr
    obtain ⟨C₀, hC₀⟩ := exists_linear_bound_sizeRamsey_tightPath_three
    refine ⟨2 * C₀, fun n ↦ ?_⟩
    by_cases hn0 : n = 0
    · subst hn0
      have hempty : (ellPath r (2 * r / 3) 0).edges = ∅ := by
        rw [ellPath_eq_empty_of_lt (by omega : 0 < r), TauCeti.UniformHypergraph.edges_empty]
      rw [sizeRamsey_eq_zero_of_edges_empty (by decide : 1 ≤ 2) hempty, Nat.mul_zero]
    · have hdiv_le : n / (r / 3) + 1 ≤ 2 * n := by
        have hle : n / (r / 3) ≤ n := Nat.div_le_self n (r / 3)
        omega
      calc sizeRamsey 2 (ellPath r (2 * r / 3) n)
          ≤ sizeRamsey 2 (tightPath 3 (n / (r / 3) + 1)) :=
            sizeRamsey_ellPath_two_thirds_le hr3 hr (by decide : 1 ≤ 2) n
        _ ≤ C₀ * (n / (r / 3) + 1) := hC₀ _
        _ ≤ C₀ * (2 * n) := Nat.mul_le_mul_left C₀ hdiv_le
        _ = (2 * C₀) * n := by ring

/-- **Asymptotic Big-$O$ form for $r$-uniform $(2r/3)$-paths**: whenever `3 ∣ r`,
$\hat{r}_2(P^{(r)}_{n, 2r/3}) = O(n)$ as $n \to \infty$. -/
theorem sizeRamsey_two_ellPath_two_thirds_isBigO {r : ℕ} (hr : 3 ∣ r) :
    (fun n : ℕ ↦ (sizeRamsey 2 (ellPath r (2 * r / 3) n) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  obtain ⟨C, hC⟩ := exists_linear_bound_sizeRamsey_ellPath_two_thirds hr
  refine Asymptotics.IsBigO.of_bound (C : ℝ) (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_natCast, Real.norm_natCast]
  exact_mod_cast hC n

/-- **Exact linear order of magnitude for $r$-uniform $(2r/3)$-paths ($r \ge 3$, $3 \mid r$)**:
combining `sizeRamsey_two_ellPath_two_thirds_isBigO` with `card_edges_le_sizeRamsey` yields
$\hat{r}_2(P^{(r)}_{n, 2r/3}) = \Theta(n)$ as $n \to \infty$. -/
theorem sizeRamsey_two_ellPath_two_thirds_isTheta {r : ℕ} (hr3 : 3 ≤ r) (hr : 3 ∣ r) :
    (fun n : ℕ ↦ (sizeRamsey 2 (ellPath r (2 * r / 3) n) : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  refine (sizeRamsey_two_ellPath_two_thirds_isBigO hr).antisymm ?_
  rcases hr with ⟨q, rfl⟩
  have hq : 1 ≤ q := by omega
  refine Asymptotics.IsBigO.of_bound ((6 * q : ℕ) : ℝ)
    (Filter.eventually_atTop.mpr ⟨6 * q, fun n hn ↦ ?_⟩)
  have hlt_lr : 2 * (3 * q) / 3 < 3 * q := by omega
  have hsub_eq : 3 * q - 2 * (3 * q) / 3 = q := by omega
  have hrn : 3 * q ≤ n := by omega
  let m : ℕ := (n - 3 * q) / q + 1
  have hinj : Set.InjOn
      (fun i : ℕ ↦ tightPathEdge (3 * q) n (i * q)) (range m) := by
    intro i₁ hi₁ i₂ hi₂ hEq
    have h₁ : i₁ ≤ (n - 3 * q) / q := by have := mem_range.mp hi₁; omega
    have h₂ : i₂ ≤ (n - 3 * q) / q := by have := mem_range.mp hi₂; omega
    have hb₁ : i₁ * q + 3 * q ≤ n := by
      have := (Nat.mul_le_mul_right q h₁).trans (Nat.div_mul_le_self (n - 3 * q) q); omega
    have hb₂ : i₂ * q + 3 * q ≤ n := by
      have := (Nat.mul_le_mul_right q h₂).trans (Nat.div_mul_le_self (n - 3 * q) q); omega
    have hmul_eq := tightPathEdge_injective (by omega) hb₁ hb₂ hEq
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) hmul_eq
  have hcard_edges : m = #(ellPath (3 * q) (2 * (3 * q) / 3) n).edges := by
    rw [edges_ellPath]
    split_ifs with hcond
    · simp only [hsub_eq]
      rw [card_image_of_injOn hinj, card_range]
    · exact absurd ⟨hlt_lr, hrn⟩ hcond
  have hsr_ge : m ≤ sizeRamsey 2 (ellPath (3 * q) (2 * (3 * q) / 3) n) :=
    hcard_edges.trans_le (card_edges_le_sizeRamsey (by decide : 1 ≤ 2) _)
  have hn_le_mul : n ≤ (6 * q) * m := by
    have hdiv : n - 3 * q < q * m := Nat.lt_mul_div_succ (n - 3 * q) (by omega : 0 < q)
    have hqm_ge : q ≤ q * m := Nat.le_mul_of_pos_right q (Nat.succ_pos _)
    have h6 : (6 * q) * m = 6 * (q * m) := by ring
    omega
  rw [Real.norm_natCast, Real.norm_natCast]
  exact_mod_cast hn_le_mul.trans (Nat.mul_le_mul_left (6 * q) hsr_ge)

end InflationCorollary

/-! ### 5. Concrete Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete intended-domain non-vacuity witness at `n = 4` (`68` base vertices and cluster size
`t' = 8 * 34 + 40 * 34 ^ 2 + 5 = 46517`): on the sparse path graph
`G := SimpleGraph.pathGraph (17 * 4)`, the blow-up triangle `3`-graph
`H := triangleHypergraph (graphBlowup (graphPower G 34) t')` colored `0` on intra-cluster triples
and `1` on inter-cluster triples has monochromatic color-`0` cliques on all clusters
`clusterFinset u t'`, satisfies every hypothesis of `exists_red_tightPath_of_powerPath_avoiding_aux`
along the spanning `34`-th power path on `Fin 68`, and admits an injective color-`1` embedding of
`tightPath 3 4`. -/
theorem claim_red_tightPath_pathGraph_witness :
    let t' : ℕ := 8 * 34 + 40 * 34 ^ 2 + 5
    let G := SimpleGraph.pathGraph (17 * 4)
    let H := triangleHypergraph (graphBlowup (graphPower G 34) t')
    let H' : Fin (17 * 4) → Finset (Fin (17 * 4) × Fin t') := fun u ↦ clusterFinset u t'
    let c : H.edges → Fin 2 := fun e ↦ if #(e.1.image Prod.fst) ≤ 1 then 0 else 1
    (∀ u : Fin (17 * 4), ∀ e : Finset (Fin (17 * 4) × Fin t'),
      e ⊆ H' u → #e = 3 → e ∈ (colorSubhypergraph H c 0).edges) ∧
    (∃ φ : Fin 4 ↪ Fin (17 * 4) × Fin t',
      (∀ j : Fin 4, φ j ∈ (univ : Finset (Fin (17 * 4))).biUnion H') ∧
      ∀ e ∈ (tightPath 3 4).edges,
        e.map φ ∈ (colorSubhypergraph H c 1).edges) ∧
    Embeds (tightPath 3 4) (colorSubhypergraph H c 1) := by
  dsimp only
  let t' : ℕ := 8 * 34 + 40 * 34 ^ 2 + 5
  let G := SimpleGraph.pathGraph (17 * 4)
  let H := triangleHypergraph (graphBlowup (graphPower G 34) t')
  let H' : Fin (17 * 4) → Finset (Fin (17 * 4) × Fin t') := fun u ↦ clusterFinset u t'
  let c : H.edges → Fin 2 := fun e ↦ if #(e.1.image Prod.fst) ≤ 1 then 0 else 1
  have hnot_blue_cross : ∀ {u w : Fin (17 * 4)} {x y : Fin (17 * 4) × Fin t'}
      {e : Finset (Fin (17 * 4) × Fin t')},
      u ≠ w → x ∈ H' u → y ∈ H' w → x ∈ e → y ∈ e →
      e ∉ (colorSubhypergraph H c 0).edges := by
    intro u w x y e huw hx hy hxe hye hmem
    rcases mem_colorSubhypergraph_edges_iff.mp hmem with ⟨_, hc0⟩
    have hxu : x.1 = u := mem_clusterFinset_iff.mp hx
    have hyw : y.1 = w := mem_clusterFinset_iff.mp hy
    have hgt : 1 < #(e.image Prod.fst) :=
      one_lt_card.mpr ⟨u, mem_image.mpr ⟨x, hxe, hxu⟩, w, mem_image.mpr ⟨y, hye, hyw⟩, huw⟩
    dsimp only [c] at hc0
    split_ifs at hc0 with hle
    · omega
    · exact absurd hc0 (by decide)
  have hmono0 : ∀ u : Fin (17 * 4), ∀ e : Finset (Fin (17 * 4) × Fin t'),
      e ⊆ H' u → #e = 3 → e ∈ (colorSubhypergraph H c 0).edges := by
    intro u e he_sub he_card
    have heH : e ∈ H.edges := by
      refine mem_triangleHypergraph_edges_iff.mpr ⟨he_card, fun x hx y hy hxy ↦ ?_⟩
      have hxu : x.1 = u := mem_clusterFinset_iff.mp (he_sub hx)
      have hyu : y.1 = u := mem_clusterFinset_iff.mp (he_sub hy)
      have hfst : x.1 = y.1 := hxu.trans hyu.symm
      exact graphBlowup_adj.mpr (Or.inl ⟨hfst, fun hsnd ↦ hxy (Prod.ext hfst hsnd)⟩)
    have himg_sub : e.image Prod.fst ⊆ {u} := by
      intro z hz
      rcases mem_image.mp hz with ⟨x, hxe, rfl⟩
      exact mem_singleton.mpr (mem_clusterFinset_iff.mp (he_sub hxe))
    have hle : #(e.image Prod.fst) ≤ 1 := (card_le_card himg_sub).trans_eq (card_singleton u)
    exact mem_colorSubhypergraph_edges_iff.mpr ⟨heH, by simp [c, hle]⟩
  let v : Fin (17 * 4) → {u : Fin (17 * 4) // u ∈ (univ : Finset (Fin (17 * 4)))} :=
    fun i ↦ ⟨i, mem_univ i⟩
  have hv_inj : Function.Injective v := fun _ _ hEq ↦ Subtype.mk.inj hEq
  have hv_adj : ∀ i j : Fin (17 * 4), i ≠ j → (i.1 ≤ j.1 + 34 ∧ j.1 ≤ i.1 + 34) →
      (graphPower G 34).Adj (v i).1 (v j).1 := fun i j hij hik ↦
    graphPower_adj_of_step_adj (v := fun r : Fin (17 * 4) ↦ r) Function.injective_id
      (fun r _ ↦ SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)) hij hik
  have hno_adj2 : ∀ i j : Fin (17 * 4), i ≠ j → (i.1 ≤ j.1 + 34 ∧ j.1 ≤ i.1 + 34) →
      ¬ (auxTwoThreeGraph H c 0 H' univ).Adj2 (v i) (v j) := by
    intro i j hij _ hadj2
    rcases hasConn22_iff.mp (auxTwoThreeGraph_adj2.mp hadj2).2.hasConn22 with ⟨conn⟩
    exact hnot_blue_cross hij conn.hx₁ conn.hy₁
      (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
      conn.hedge₁
  have hno_adj3 : ∀ i j r : Fin (17 * 4), i ≠ j → i ≠ r → j ≠ r →
      (i.1 ≤ j.1 + 34 ∧ j.1 ≤ i.1 + 34) → (i.1 ≤ r.1 + 34 ∧ r.1 ≤ i.1 + 34) →
      (j.1 ≤ r.1 + 34 ∧ r.1 ≤ j.1 + 34) →
      ¬ (auxTwoThreeGraph H c 0 H' univ).Adj3 (v i) (v j) (v r) := by
    intro i j r _ hir _ _ _ _ hadj3
    rcases hasConn212_iff.mp (auxTwoThreeGraph_adj3.mp hadj3).2.2.2.hasConn212 with ⟨conn⟩
    exact hnot_blue_cross hir conn.hx₁ conn.hz
      (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
      conn.hedge₁
  refine ⟨hmono0,
    exists_red_tightPath_of_powerPath_avoiding_aux (n := 4) G c
      (fun _ _ ↦ Subset.rfl) (fun _ _ ↦ by simp [t'])
      hv_inj hv_adj hno_adj2 hno_adj3,
    embeds_red_tightPath_of_powerPath_avoiding_aux (n := 4) G c
      (fun _ _ ↦ Subset.rfl) (fun _ _ ↦ by simp [t'])
      hv_inj hv_adj hno_adj2 hno_adj3⟩

end NonVacuityWitness

end Papers.arxiv_1907_08086
