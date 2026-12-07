# The Size-Ramsey Number of $3$-Uniform Tight Paths

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *The Size-Ramsey Number of $3$-uniform Tight Paths* by Jie Han, Yoshiharu Kohayakawa, Shoham Letzter, Guilherme Oliveira Mota, and Olaf Parczyk (`arXiv:1907.08086v3`; originally submitted 2019-07-18, published in *Advances in Combinatorics* 2021:5 on 2021-06-11, DOI `10.19086/aic.24581`).

## Source & Attribution

- **Title**: *The size-Ramsey number of 3-uniform tight paths*
- **Author(s)**: Jie Han, Yoshiharu Kohayakawa, Shoham Letzter, Guilherme Oliveira Mota, Olaf Parczyk
- **Copyright**: Copyright © 2019–2021 Jie Han, Yoshiharu Kohayakawa, Shoham Letzter, Guilherme Oliveira Mota, Olaf Parczyk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1907.08086 (`arXiv:1907.08086v3`, submitted 2019-07-18; published in *Advances in Combinatorics*, 2021:5, 12 pp, 2021-06-11); DOI: https://doi.org/10.19086/aic.24581
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This section records two localized invariant discrepancies encountered while formalizing *The Size-Ramsey Number of $3$-uniform Tight Paths* by Jie Han, Yoshiharu Kohayakawa, Shoham Letzter, Guilherme Oliveira Mota, and Olaf Parczyk (`arXiv:1907.08086v3`, *Advances in Combinatorics* 2021:5, DOI `10.19086/aic.24581`, `tight.tex`). Neither affects the validity of the main theorems (Theorem 1, Corollary 2, Lemma 6, or Claim 7); both are resolved by minor refinements to internal loop/inductive invariants.

---

### 1. DFS Invariant `(A2)` on $W_U$ (`tight.tex` Section 3, line 385)

#### Source statement

In Section 3 (`arXiv:1907.08086v3`, `tight.tex` line 385) and the proof of Lemma 5 (`tight.tex` line 457), invariant `(A2)` states that after each iteration of the `while` loop of Algorithm 1,
$$W_U \subseteq T_1 \cup \dots \cup T_{k-1}.$$

#### Note

On line 412 of `tight.tex` (Algorithm 1), whenever the active $(2,3)$-path $U$ is extended via a $3$-edge $u_m u_{m+1}(w)$ with $w \in T_1 \cup \dots \cup T_k$, the algorithm updates
$$W_U \leftarrow W_U \cup \{w\} \quad \text{and} \quad T_i \leftarrow T_i \setminus \{w\}, \text{ where } w \in T_i.$$
Because $w$ is deleted from $T_i$ at the same step it enters $W_U$, the set $W_U$ is disjoint from $T_1 \cup \dots \cup T_k$ rather than contained in $T_1 \cup \dots \cup T_{k-1}$. Moreover, `tight.tex` lines 404 and 410 allow $w$ to be chosen from $T_k$ as well as $T_1 \cup \dots \cup T_{k-1}$.

#### Counterexample

`Papers.arxiv_1907_08086.not_dfs_literal_prop_Vcovered` (`Papers/arxiv_1907_08086/TwoThreeGraph.lean`) exhibits a $(2,3)$-graph `erratumTwoThreeGraph` on `Fin 3` with $k = 2$, disjoint subsets $V_1 = \{0\}$ and $V_2 = \{1, 2\}$, and the single $3$-edge $12(0)$: after two active iterations of Algorithm 1, $T_2 = \emptyset$ has not yet held prior to the second step, $U = (1, 2)$, $W_U = \{0\}$, and $T_1 = \emptyset$, so $W_U \not\subseteq T_1$.

#### Refined invariant

`Papers.arxiv_1907_08086.DfsInvariantA2` replaces $W_U \subseteq T_1 \cup \dots \cup T_{k-1}$ by
$$W_U \subseteq (V_1 \cup \dots \cup V_k) \setminus (T_1 \cup \dots \cup T_k)$$
together with pairwise disjointness of $S$, $U$, $W_S$, $W_U$, and $\bigcup_{i=1}^k T_i$ inside $\bigcup_{i=1}^k V_i$. This invariant holds throughout Algorithm 1 (`dfsStep_invariants`, `dfsIter_invariants`) and yields the exact cardinality lower bounds $|T_i| \ge |V_i| - 2cn$ ($i < k$) and $|T_k| \ge |V_k| - 4cn$ used in the proof of Lemma 6 (`exists_disjoint_parts_no_transversal`).

---

### 2. Opposite-Endpoint Disjointness in Definition 8 and Fact 9 (`tight.tex` Section 4, lines 722–734 and 761–776)

#### Source statement

In Section 4 (`arXiv:1907.08086v3`, `tight.tex` lines 722–734), Definition 8 defines property $Q_i$ ($1 \le i \le n - 1$) for a quadruple $(u_1, u_2, w_1, w_2)$ by requiring:
1. $u_1, u_2, w_1, w_2$ are distinct vertices with $u_1, u_2 \in H_r$ and $w_1, w_2 \in H_s$ for distinct clusters $H_r, H_s \in \{H^*(v_{(i-1)\ell + 1}), \dots, H^*(v_{i\ell})\}$; and
2. each of $(u_1, u_2)$ and $(w_1, w_2)$ is an end-tuple of a red tight path of length at least $i + 1$ with vertices in $H^*(v_1) \cup \dots \cup H^*(v_{i\ell})$.

Fact 9 (`tight.tex` lines 761–766) states that for $1 < i \le n - 1$, if $(u_1, u_2, w_1, w_2)$ satisfies $Q_{i-1}$, then there is a quadruple $(x_1, x_2, y_1, y_2)$ satisfying $Q_i$. Its proof (lines 774–776) lets $P_{\mathrm{red}}$ be the red tight path of length at least $i$ ending in $(u_1, u_2)$ and states that when $u_1 u_2 w_2$ is red, "the triple $u_1 u_2 w_2$ already extends this path."

#### Note

Condition (2) of Definition 8 allows the red tight path $P_{\mathrm{red}}$ ending in $(u_1, u_2)$ to visit any vertices in $H^*(v_1) \cup \dots \cup H^*(v_{(i-1)\ell})$, which includes the cluster $H_s$ containing $w_1$ and $w_2$. If $w_2$ already appears earlier in $P_{\mathrm{red}}$, appending $w_2$ via the red triple $u_1 u_2 w_2$ repeats the vertex $w_2$ and does not form a valid tight path.

#### Counterexample

`Papers.arxiv_1907_08086.not_propertyQ_disjoint_from_other_end` (`Papers/arxiv_1907_08086/RedPath.lean`) constructs at $n = 4$, $i = 2$ on the $3$-uniform hypergraph over `Fin (17 * 4) × Fin 5` a $2$-coloring `c` and pairwise disjoint clusters `Hstar` of size $5$ satisfying all cluster and connector-freeness hypotheses of Section 4 (`HasRedClusterHypotheses H c 4 Hstar`) together with monochromatic color-$0$ cliques on every cluster, and exhibits $(u_1, u_2, w_1, w_2)$ satisfying `PropertyQ` at $i = 2$ with $\{u_1, u_2, w_2\}$ red (color $1$) such that every red tight path of length at least $3$ with end-tuple $(u_1, u_2)$ already contains $w_2$.

#### Refined invariant

`Papers.arxiv_1907_08086.PropertyQStrong` (`Papers/arxiv_1907_08086/RedPath.lean`) strengthens `PropertyQ` by requiring the witnessing red tight path for $(u_1, u_2)$ to avoid $\{w_1, w_2\}$ and the witnessing red tight path for $(w_1, w_2)$ to avoid $\{u_1, u_2\}$. Because all newly appended vertices in step $i$ come from two distinct clusters $H^*(v_a) \neq H^*(v_b)$ in the fresh block $\{(i-1)\ell + 1, \dots, i\ell\}$, `PropertyQStrong` holds at $i = 1$ (`exists_propertyQStrong_one`) and is preserved inductively (`exists_propertyQStrong_succ`), yielding both Claim 7 (`exists_red_tightPath_of_clusterSequence`) and the existential statement of Fact 9 (`fact_inductionStep`).

## Mathematical Overview & Scope

For an $r$-uniform hypergraph $H$ and $s \ge 1$ colors, the $s$-color size-Ramsey number $\hat{r}_s(H)$ is the minimum number of hyperedges in a finite $r$-uniform hypergraph $G$ such that every $s$-coloring of $E(G)$ contains a monochromatic isomorphic copy of $H$. Answering a question of Dudek, La Fleur, Mubayi, and Rödl (2017) in the $3$-uniform setting, Han, Kohayakawa, Letzter, Mota, and Parczyk prove that the $2$-color size-Ramsey number of the $3$-uniform tight path $P^{(3)}_n$ on $n$ vertices is linear in $n$:
$$\hat{r}_2(P^{(3)}_n) = O(n),$$
and deduce via $(r/3)$-fold vertex inflation that for every integer $r$ divisible by $3$, the $r$-uniform $(2r/3)$-path $P^{(r)}_{n, 2r/3}$ likewise satisfies $\hat{r}_2(P^{(r)}_{n, 2r/3}) = O(n)$.

All definitions, lemmas, algorithmic invariants, claims, theorems, and corollaries of `arXiv:1907.08086v3` (*Advances in Combinatorics* 2021:5, DOI `10.19086/aic.24581`) — including the two random-graph and alternating-path preliminaries cited from Clemens, Jenssen, Kohayakawa, Morrison, Mota, Reding, and Roberts (2019) — are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or unproved external pillars. All paper-specific declarations live inside `namespace Papers.arxiv_1907_08086`.

## Section-to-Module Mapping

| Paper section (`tight.tex`, `arXiv:1907.08086v3`) | Lean module | Principal declarations |
|:--- |:--- |:--- |
| Foundational hypergraph degrees, embeddings, tight paths $P^{(r)}_n$, graph powers $G^k$, and hypergraph Ramsey numbers $r_s(K_t^{(r)})$ | `Papers/arxiv_1907_08086/Hypergraph.lean` | `incEdges`, `hypergraphDegree`, `hypergraphMaxDegree`, `IsEmbed`, `Embeds`, `HypergraphIso`, `tightPathEdge`, `tightPath`, `graphPower`, `IsUniformMono`, `IsHypergraphRamsey`, `IsHypergraphRamsey₂`, `hypergraphRamsey₂`, `exists_isHypergraphRamsey` |
| §1 Introduction: size-Ramsey numbers $\hat{r}_s(H)$, $\ell$-paths $P^{(r)}_{n,\ell}$, vertex inflation (`lines 151–221`), §4 Figure 1 connectors (`lines 566–630`) | `Papers/arxiv_1907_08086/Defs.lean` | `colorSubhypergraph`, `IsSizeRamsey`, `sizeRamsey`, `sub_two_le_sizeRamsey_tightPath_three`, `IsEllPath`, `ellPath`, `ellPath_pred`, `isEllPath_ellPath`, `inflateHypergraph`, `sizeRamsey_ellPath_two_thirds_le`, `Conn22`, `Conn212`, `HasConn22`, `HasConn212`, `HasConn66`, `HasConn636` |
| §2.2 Sparse graphs with many long paths: Lemmas 3 & 4 (`lines 273–311`) | `Papers/arxiv_1907_08086/PseudorandomGraph.lean` | `HasEdgeBetweenLargeSets`, `exists_sparse_pseudorandom_graph`, `IsAlternatingPath`, `exists_alternating_path_threshold`, `exists_alternating_path_scale` |
| §3 $(2,3)$-graphs: Algorithm 1, Lemma 5, and Lemma 6 (`lines 316–513`) | `Papers/arxiv_1907_08086/TwoThreeGraph.lean` | `TwoThreeGraph`, `TwoThreeGraph.IsTwoThreePath`, `TwoThreeGraph.HasTwoThreePath`, `TwoThreeGraph.HasTransversal`, `DfsState`, `dfsStep`, `DfsInvariantA1`, `DfsInvariantA2`, `exists_dfsIter_terminates`, `exists_disjoint_parts_no_transversal` |
| §4 Host hypergraph $H$ from $G^k(t')$, majority $K_t^{(3)}$ clusters, auxiliary $(2,3)$-graph $F$, and connector cleanup (`lines 543–712`) | `Papers/arxiv_1907_08086/Connectors.lean` | `graphPower_degree_le_sum`, `graphPower_degree_le`, `graphBlowup`, `triangleHypergraph`, `card_edges_triangleHypergraph_graphBlowup_le`, `exists_majority_mono_clusters`, `auxTwoThreeGraph`, `exists_tightPath_of_auxTwoThreePath`, `not_hasConn_of_alternating_no_transversal`, `exists_clean_cluster_sequence` |
| §4 End-tuples, Definition 8, property $Q_i$, Equation (4.1), and Fact 9 (`lines 713–838`) | `Papers/arxiv_1907_08086/RedPath.lean` | `IsTightPathSeq`, `IsEndTuple`, `HasRedClusterHypotheses`, `PropertyQ`, `PropertyQStrong`, `exists_propertyQ_one`, `exists_propertyQStrong_succ`, `fact_inductionStep`, `exists_red_tightPath_of_clusterSequence` |
| §1 Theorem 1 & Corollary 2 (`lines 195–214`), §4 Host assembly & Claim 7 (`lines 518–682`) | `Papers/arxiv_1907_08086/MainTheorem.lean` | `exists_red_tightPath_of_powerPath_avoiding_aux`, `embeds_red_tightPath_of_powerPath_avoiding_aux`, `exists_host_hypergraph_sizeRamsey_tightPath_three`, `exists_linear_bound_sizeRamsey_tightPath_three`, `sizeRamsey_two_tightPath_three_isBigO`, `sizeRamsey_two_tightPath_three_isTheta`, `exists_linear_bound_sizeRamsey_ellPath_two_thirds`, `sizeRamsey_two_ellPath_two_thirds_isBigO`, `sizeRamsey_two_ellPath_two_thirds_isTheta` |

## Proof Architecture Notes

1. **Main linear size-Ramsey bounds (`MainTheorem.lean`)**:
   - `exists_linear_bound_sizeRamsey_tightPath_three` proves $\exists C \in \mathbb{N},\, \forall n \in \mathbb{N},\, \hat{r}_2(P^{(3)}_n) \le C n$, and `sizeRamsey_two_tightPath_three_isBigO` / `sizeRamsey_two_tightPath_three_isTheta` express $\hat{r}_2(P^{(3)}_n) = O(n)$ and $\hat{r}_2(P^{(3)}_n) = \Theta(n)$ using `Asymptotics.IsBigO` and `Asymptotics.IsTheta` on `Filter.atTop`.
   - In the internal parameter setup of §4 (`tight.tex` lines 527–535), choosing $a_{\mathrm{L.4}}$ as a multiple of $k + 1 = 35$ makes $c = \varepsilon a_{\mathrm{L.4}} \ell \in \mathbb{N}$ exact, and setting $a_{\mathrm{L.6}} = 5^k c$ ensures $|V'| \ge a n / 2 = 5^k c n$ directly matches the vertex-count hypothesis $5^{(k+1)-1} c n$ of Lemma 6 (`exists_disjoint_parts_no_transversal`).
2. **Vertex-inflation corollary (`Defs.lean`, `MainTheorem.lean`)**:
   - Replacing each vertex of a host $3$-graph by a fiber of $q = r / 3$ vertices lifts every $3$-edge to a $3q$-edge and embeds $P^{(3q)}_{n, 2q}$ into the inflated monochromatic copy of $P^{(3)}_{\lfloor n / q \rfloor + 1}$ (`IsSizeRamsey.inflateHypergraph_ellPath`), yielding `exists_linear_bound_sizeRamsey_ellPath_two_thirds` and `sizeRamsey_two_ellPath_two_thirds_isBigO` for all $r$ divisible by $3$.
3. **Formalization notes (`## Formalization Notes`)**:
   - Two localized invariant refinements in Lemma 5 (`(A2)`) and Definition 8 / Fact 9 ($Q_i$ opposite-endpoint disjointness) are documented with concrete counterexamples and refined invariants in [Formalization Notes](#formalization-notes).
