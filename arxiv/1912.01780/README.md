# On Induced Subgraphs of the Hamming Graph (`arxiv-1912.01780`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `0`-`sorry`, standard Lean axioms Lean 4 (`v4.36.0`, `module` system) formalization of:

> Dingding Dong, *On Induced Subgraphs of the Hamming Graph*,
> *Journal of Graph Theory* **96** (2021), no. 4, 545–549,
> DOI: [10.1002/jgt.22640](https://doi.org/10.1002/jgt.22640)
> (`arXiv:1912.01780v3`).

## Source & Attribution

- **Title**: *On Induced Subgraphs of the Hamming Graph*
- **Author(s)**: Dingding Dong
- **Preprint Source**: [https://arxiv.org/abs/1912.01780](https://arxiv.org/abs/1912.01780) (pinned version: [`arXiv:1912.01780v3`](https://arxiv.org/abs/1912.01780v3), 2020-11-05)
- **Published Version**: *Journal of Graph Theory* **96** (2021), no. 4, 545–549, DOI [https://doi.org/10.1002/jgt.22640](https://doi.org/10.1002/jgt.22640)
- **Copyright**: Copyright © 2019–2020 Dingding Dong (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_1912_01780/*.lean`) and accompanying `README.md` are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (with formalization adjustments recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Formalization Notes

### 1. Trivial Alphabet Boundary $k = 1$ in Theorem 1.2, Lemma 4.6 (Non-Divisibility), and Proposition 4.7

1. **Exact source locations** (`arXiv:1912.01780v3`, `main.tex`):
   - Section 1, lines 95–97 (Theorem 1.2):
     > *"For all $k,n\geq 1$, we have $f(H(n,k))\leq\lceil \sqrt{n}\rceil$. In fact, $H(n,k)$ has a
     > bipartite induced subgraph with maximum degree at most $\lceil \sqrt{n}\rceil$ and more than
     > $\alpha(H(n,k))$ vertices."*
   - Section 4.2, lines 202–204 (Lemma 4.6, second sentence):
     > *"$|X|\equiv (-1)^{q+1}\pmod k$. In particular, $|X|$ is not divisible by $k$."*
   - Section 4.2, lines 210–212 (Proposition 4.7):
     > *"There exist $i_1,i_2\in\mathbb{Z}_k$ such that $H(n,k)[X_{i_1}\cup Y_{i_2}]$ has size greater than
     > $\alpha(H(n,k))$."*

2. **Mathematical explanation of the boundary case $k = 1$**:
   For $k = 1$ and any $n \ge 1$, the vertex set $\mathbb{Z}_1^n$ of the Hamming graph $H(n, 1)$
   is a singleton ($\lvert V(H(n, 1)) \rvert = 1^n = 1$) with no edges, and its independence number
   is $\alpha(H(n, 1)) = 1^{n-1} = 1$. Consequently:
   - In Lemma 4.6, the congruence $\lvert X \rvert \equiv (-1)^{q+1} \pmod{k}$ holds for all
     $k, n \ge 1$, **but** the deduction *"In particular, $\lvert X \rvert$ is not divisible by
     $k$"* requires $k \ge 2$, because $1$ divides $(-1)^{q+1}$ and divides every integer
     (specifically $\lvert X \rvert = 1$).
   - In Proposition 4.7, for $k = 1$ and $n \ge 1$ every subset $X_{i_1} \cup Y_{i_2} \subseteq
     \mathbb{Z}_1^n$ has cardinality at most $\lvert \mathbb{Z}_1^n \rvert = 1 = \alpha(H(n, 1))$,
     so no $i_1, i_2 \in \mathbb{Z}_1$ satisfy $\lvert X_{i_1} \cup Y_{i_2} \rvert >
     \alpha(H(n, 1))$.
   - In Theorem 1.2, for $k = 1$ and $n \ge 1$ no induced subgraph of $H(n, 1)$ has more than
     $\alpha(H(n, 1)) = 1$ vertices, and the family of $(\alpha(H(n, 1)) + 1)$-vertex ($2$-vertex)
     induced subgraphs over which $f(H(n, 1))$ takes a minimum is empty.

3. **Boundary witnesses in Lean** (`Papers/arxiv_1912_01780/InducedBipartiteFamily.lean`):
   - `Papers.arxiv_1912_01780.dvd_card_hammingZeroBlockSet_one`: proves
     `1 ∣ #(hammingZeroBlockSet 1 F)` for every block family `F`, witnessing the $k = 1$ boundary
     of Lemma 4.6's non-divisibility clause.
   - `Papers.arxiv_1912_01780.not_exists_indepNum_lt_card_dongVertexSet_one`: proves that for every
     $n \ge 1$ and any block family `F`, `¬ ∃ i₁ i₂ : ZMod 1, (hammingGraph (Fin n) (ZMod 1)).indepNum <
     #(dongVertexSet F i₁ i₂)`, witnessing the $k = 1$ boundary of Proposition 4.7.
   - `Papers.arxiv_1912_01780.not_exists_induce_uniformHammingGraph_one_indepNum_lt_card` and
     `Papers.arxiv_1912_01780.not_exists_induce_hammingGraph_zmod_one_indepNum_lt_card`: prove that
     for every $n \ge 1$, no vertex subset `W` of `uniformHammingGraph n 1` (or
     `hammingGraph (Fin n) (ZMod 1)`) satisfies `indepNum < #W`, witnessing the $k = 1$ boundary of
     Theorem 1.2.

4. **Sharp amended theorems in Lean** (`Papers/arxiv_1912_01780/InducedBipartiteFamily.lean`):
   - `Papers.arxiv_1912_01780.card_hammingZeroBlockSet_modEq` and
     `Papers.arxiv_1912_01780.card_hammingZeroBlockSet_sqrtBlock_modEq` prove the congruence
     `(#(hammingZeroBlockSet k F) : ℤ) ≡ (-1 : ℤ) ^ (q + 1) [ZMOD (k : ℤ)]` in full generality for
     all `[NeZero k]` ($k \ge 1$) and $n \ge 1$.
   - `Papers.arxiv_1912_01780.not_dvd_card_hammingZeroBlockSet` /
     `Papers.arxiv_1912_01780.not_dvd_card_hammingZeroBlockSet_sqrtBlock`,
     `Papers.arxiv_1912_01780.exists_indepNum_lt_card_dongVertexSet` /
     `Papers.arxiv_1912_01780.exists_indepNum_lt_card_dongVertexSet_sqrtBlock`,
     `Papers.arxiv_1912_01780.exists_bipartite_induce_uniformHammingGraph_le_ceil_sqrt`,
     `Papers.arxiv_1912_01780.exists_succ_indepNum_bipartite_induce_uniformHammingGraph`, and
     `Papers.arxiv_1912_01780.minInducedMaxDegree_uniformHammingGraph_le_ceil_sqrt` (together with
     their `ZMod k` and general `[Nontrivial α]` `hammingGraph ι α` counterparts) prove Lemma 4.6's
     non-divisibility clause, Proposition 4.7, and Theorem 1.2 sharply for all $n \ge 1$ and
     $k \ge 2$.

## Canonical Carriers

Built directly on canonical `Mathlib` (`SimpleGraph`, `SimpleGraph.Subgraph`, `SimpleGraph.induce`,
`SimpleGraph.IsIndepSet`, `SimpleGraph.indepNum`, `SimpleGraph.IsBipartite`,
`SimpleGraph.maxDegree`, `Real.sqrt`, `Real.logb`, `ZMod`, `Int.ModEq`) and `PaperLib`
(`SimpleGraph.hammingGraph`, `SimpleGraph.uniformHammingGraph`, `SimpleGraph.hypercubeGraph`,
`SimpleGraph.averageDegree`, `SimpleGraph.inducedAverageDegree`) types.

## Module Architecture

| Module | Scope |
|:--- |:--- |
| `Papers/arxiv_1912_01780/Preliminaries.lean` | Induced subgraph maximum-degree monotonicity, $f(G)$ (`Papers.arxiv_1912_01780.minInducedMaxDegree`), $\mathbb{Z}_k^n \simeq H(n, k)$ isomorphism, exact independence numbers $\alpha(H(n, k)) = k^{n-1}$, and explicit Chung–Füredi–Graham–Seymour near-$\sqrt{n}$ partition of `Fin n`. |
| `Papers/arxiv_1912_01780/InducedBipartiteFamily.lean` | Zero-block partition $X \sqcup Y$ and coordinate-sum slices $X_i, Y_i$, the $k^2$-member induced bipartite family $\mathcal{A}$, unique block index $j(v)$ and degree bound $\Delta \le \lceil\sqrt{n}\,\rceil$, parity congruence $\lvert X \rvert \equiv (-1)^{q+1} \pmod{k}$, existence of a $(> \alpha(H(n, k)))$-vertex member for $k \ge 2$, Theorem 1.2 across uniform / $\mathbb{Z}_k$ / general Hamming graphs, $k = 1$ boundary witnesses, and the $H(4, 3)$ witness. |
| `Papers/arxiv_1912_01780/SubgraphAverageDegree.lean` | Base-$2$ logarithm superadditivity $(p+q)\log_2(p+q) \ge p\log_2 p + q\log_2 q + 2p$ and sorted-sum iteration, coordinate-slicing degree-sum bound, Lemma 5.1 ($\overline{d}(S)/(k-1) \le \log_2 \lvert V(S) \rvert$) across all Hamming carriers, hypercube sharpness, and non-binary $H(3, 3)$ witnesses. |

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Section 1, line 75: $f(G)$, smallest maximum degree among $(\alpha(G) + 1)$-vertex induced subgraphs of $G$ | `Preliminaries.lean` | `Papers.arxiv_1912_01780.minInducedMaxDegree`, `Papers.arxiv_1912_01780.minInducedMaxDegree_le_of_card_eq`, `Papers.arxiv_1912_01780.minInducedMaxDegree_le_of_lt_card`, `Papers.arxiv_1912_01780.exists_induce_maxDegree_eq_minInducedMaxDegree`, `Papers.arxiv_1912_01780.minInducedMaxDegree_le_iff`, `Papers.arxiv_1912_01780.Iso.minInducedMaxDegree_eq` |
| Section 1, line 82: $H(n, 2) = Q^n$ | `PaperLib` (`HammingGraph.lean`) | `SimpleGraph.uniformHammingGraphTwoIsoHypercubeGraph` |
| Theorem 1.2 (Section 1, lines 95–97): $f(H(n, k)) \le \lceil\sqrt{n}\,\rceil$ and existence of a bipartite induced subgraph with $\Delta \le \lceil\sqrt{n}\,\rceil$ and $> \alpha(H(n, k))$ vertices ($n \ge 1, k \ge 2$; see `## Formalization Notes` for $k = 1$) | `InducedBipartiteFamily.lean` | `Papers.arxiv_1912_01780.exists_bipartite_induce_uniformHammingGraph_le_ceil_sqrt`, `Papers.arxiv_1912_01780.exists_succ_indepNum_bipartite_induce_uniformHammingGraph`, `Papers.arxiv_1912_01780.minInducedMaxDegree_uniformHammingGraph_le_ceil_sqrt`, `Papers.arxiv_1912_01780.exists_bipartite_induce_hammingGraph_zmod_le_ceil_sqrt`, `Papers.arxiv_1912_01780.minInducedMaxDegree_hammingGraph_zmod_le_ceil_sqrt`, `Papers.arxiv_1912_01780.exists_bipartite_induce_hammingGraph_le_ceil_sqrt`, `Papers.arxiv_1912_01780.minInducedMaxDegree_hammingGraph_le_ceil_sqrt`, `Papers.arxiv_1912_01780.not_exists_induce_uniformHammingGraph_one_indepNum_lt_card`, `Papers.arxiv_1912_01780.exists_bipartite_induce_uniformHammingGraph_four_three` |
| Section 2, line 103: $\mathbb{Z}_k^n$ vertex model and $\alpha(H(n, k)) = k^{n-1}$ for all $k, n \ge 1$ | `Preliminaries.lean` | `Papers.arxiv_1912_01780.hammingGraphZModIsoUniform`, `Papers.arxiv_1912_01780.indepNum_hammingGraph`, `Papers.arxiv_1912_01780.indepNum_hammingGraph_zmod`, `Papers.arxiv_1912_01780.indepNum_uniformHammingGraph`, `Papers.arxiv_1912_01780.indepNum_hypercubeGraph` |
| Section 3, line 111: existence of partition $[n] = F_1 \sqcup \dots \sqcup F_q$ with $\lvert q - \sqrt{n} \rvert < 1$ and $\lvert \lvert F_j \rvert - \sqrt{n} \rvert < 1$ | `Preliminaries.lean` | `Papers.arxiv_1912_01780.sqrtBlockCount`, `Papers.arxiv_1912_01780.sqrtBlock`, `Papers.arxiv_1912_01780.pairwise_disjoint_sqrtBlock`, `Papers.arxiv_1912_01780.biUnion_sqrtBlock`, `Papers.arxiv_1912_01780.exists_partition_abs_sub_sqrt_lt_one`, `Papers.arxiv_1912_01780.sqrtBlockCount_le_ceil_sqrt`, `Papers.arxiv_1912_01780.card_sqrtBlock_le_ceil_sqrt` |
| Definition 3.1 (lines 113–123): partition $\mathbb{Z}_k^n = X \sqcup Y$ | `InducedBipartiteFamily.lean` | `Papers.arxiv_1912_01780.hammingZeroBlockSet`, `Papers.arxiv_1912_01780.hammingNonzeroBlockSet`, `Papers.arxiv_1912_01780.disjoint_hammingZeroBlockSet_hammingNonzeroBlockSet`, `Papers.arxiv_1912_01780.hammingZeroBlockSet_union_hammingNonzeroBlockSet`, `Papers.arxiv_1912_01780.card_hammingZeroBlockSet_add_card_hammingNonzeroBlockSet` |
| Definition 3.2 (lines 125–142): slice partitions $X = \bigsqcup_i X_i$, $Y = \bigsqcup_i Y_i$, and induced subgraph family $\mathcal{A}$ | `InducedBipartiteFamily.lean` | `Papers.arxiv_1912_01780.hammingZeroBlockSlice`, `Papers.arxiv_1912_01780.hammingNonzeroBlockSlice`, `Papers.arxiv_1912_01780.dongVertexSet`, `Papers.arxiv_1912_01780.dongSubgraphFamily`, `Papers.arxiv_1912_01780.ncard_dongSubgraphFamily_le` |
| Proposition 4.1 (lines 150–154): $X_i$ and $Y_i$ are independent in $H(n, k)$ and $H(n, k)[X_{i_1} \cup Y_{i_2}]$ is bipartite | `InducedBipartiteFamily.lean` | `Papers.arxiv_1912_01780.isIndepSet_hammingZeroBlockSlice`, `Papers.arxiv_1912_01780.isIndepSet_hammingNonzeroBlockSlice`, `Papers.arxiv_1912_01780.isBipartite_induce_dongVertexSet` |
| Section 4.1 & Definition 4.2 (lines 159–164): uniqueness of $j \in [q]$ with $F_j \subseteq v^{-1}(0)$ when $v \in X$ has a neighbor in $Y$, and $j(v)$ | `InducedBipartiteFamily.lean` | `Papers.arxiv_1912_01780.existsUnique_zero_block_of_adj_nonzero`, `Papers.arxiv_1912_01780.hammingZeroBlockIndex`, `Papers.arxiv_1912_01780.hammingZeroBlockIndex_spec`, `Papers.arxiv_1912_01780.hammingZeroBlockIndex_eq_iff` |
| Proposition 4.3 (lines 166–170): injectivity of $j(\cdot)$ on $X$-neighbors of $v_2 \in Y$, and at most $q$ neighbors in $X$ | `InducedBipartiteFamily.lean` | `Papers.arxiv_1912_01780.eq_of_adj_hammingNonzeroBlockSet_of_hammingZeroBlockIndex_eq`, `Papers.arxiv_1912_01780.card_neighborFinset_inter_hammingZeroBlockSet_le` |
| Proposition 4.4 (lines 172–184): unique differing coordinate $\ell_0 \in F_{j(v_1)}$ with $v_1(\ell_0) = 0$, $v_2(\ell_0) = i_2 - i_1$, and at most $\max_j \lvert F_j \rvert$ neighbors in $Y_{i_2}$ | `InducedBipartiteFamily.lean` | `Papers.arxiv_1912_01780.exists_coord_mem_block_of_adj_slices`, `Papers.arxiv_1912_01780.card_neighborFinset_inter_hammingNonzeroBlockSlice_le` |
| Proposition 4.5 (lines 186–194): $\Delta(H(n, k)[X_{i_1} \cup Y_{i_2}]) \le \lceil\sqrt{n}\,\rceil$ | `InducedBipartiteFamily.lean` | `Papers.arxiv_1912_01780.maxDegree_induce_dongVertexSet_le_max`, `Papers.arxiv_1912_01780.maxDegree_induce_dongVertexSet_le_ceil_sqrt`, `Papers.arxiv_1912_01780.maxDegree_induce_dongVertexSet_sqrtBlock_le_ceil_sqrt` |
| Lemma 4.6 (lines 202–208): $\lvert X \rvert \equiv (-1)^{q+1} \pmod{k}$ ($k, n \ge 1$) and $k \nmid \lvert X \rvert$ ($k \ge 2, n \ge 1$; see `## Formalization Notes` for $k = 1$) | `InducedBipartiteFamily.lean` | `Papers.arxiv_1912_01780.card_hammingNonzeroBlockSet`, `Papers.arxiv_1912_01780.card_hammingZeroBlockSet`, `Papers.arxiv_1912_01780.card_hammingZeroBlockSet_modEq`, `Papers.arxiv_1912_01780.card_hammingZeroBlockSet_sqrtBlock_modEq`, `Papers.arxiv_1912_01780.not_dvd_card_hammingZeroBlockSet`, `Papers.arxiv_1912_01780.not_dvd_card_hammingZeroBlockSet_sqrtBlock`, `Papers.arxiv_1912_01780.dvd_card_hammingZeroBlockSet_one` |
| Proposition 4.7 (lines 210–219): $\exists i_1, i_2 \in \mathbb{Z}_k,\, \lvert X_{i_1} \cup Y_{i_2} \rvert > \alpha(H(n, k))$ ($k \ge 2, n \ge 1$; see `## Formalization Notes` for $k = 1$) | `InducedBipartiteFamily.lean` | `Papers.arxiv_1912_01780.exists_indepNum_lt_card_dongVertexSet`, `Papers.arxiv_1912_01780.exists_indepNum_lt_card_dongVertexSet_sqrtBlock`, `Papers.arxiv_1912_01780.not_exists_indepNum_lt_card_dongVertexSet_one` |
| Section 5, Equation (8) (lines 251–257): $(p+q)\log_2(p+q) \ge p\log_2 p + q\log_2 q + 2p$ for $0 < p \le q$ and sorted-sum iteration | `SubgraphAverageDegree.lean` | `Papers.arxiv_1912_01780.le_add_mul_logb_two`, `Papers.arxiv_1912_01780.sum_mul_logb_two_add_two_mul_le` |
| Lemma 5.1 (lines 238–258): $\log_2 \lvert V(S) \rvert \ge \overline{d}/(k-1)$ for every nonempty subgraph $S$ of $H(n, k)$ ($k \ge 2$) | `SubgraphAverageDegree.lean` | `Papers.arxiv_1912_01780.sum_degrees_induce_uniformHammingGraph_le`, `Papers.arxiv_1912_01780.inducedAverageDegree_uniformHammingGraph_le`, `Papers.arxiv_1912_01780.inducedAverageDegree_div_le_logb_uniformHammingGraph`, `Papers.arxiv_1912_01780.subgraph_averageDegree_div_le_logb_uniformHammingGraph`, `Papers.arxiv_1912_01780.subgraph_averageDegree_div_le_logb_hammingGraph`, `Papers.arxiv_1912_01780.subgraph_averageDegree_div_le_logb_hammingGraph_zmod`, `Papers.arxiv_1912_01780.subgraph_averageDegree_le_logb_hypercubeGraph`, `Papers.arxiv_1912_01780.averageDegree_top_hypercubeGraph_eq_logb`, `Papers.arxiv_1912_01780.averageDegree_div_le_logb_uniformHammingGraph_three_three`, `Papers.arxiv_1912_01780.averageDegree_induce_edge_uniformHammingGraph_three_three` |
