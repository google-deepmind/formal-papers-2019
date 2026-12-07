# Paired Domination and 2-Distance Paired Domination of the Flower Graph $f_{n \times m}$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Tanveer Iqbal and Syed Ahtsham Ul Haq Bokhary**, *"Paired domination and 2- distance Paired domination of the flower graph $f_{n\times m}$"*, `arXiv:1907.01210v1` (2019).

## Formalization Notes

The notes below record statement-level discrepancies encountered while formalizing **Tanveer Iqbal and Syed Ahtsham Ul Haq Bokhary**, *"Paired domination and 2- distance Paired domination of the flower graph $f_{n\times m}$"*, `arXiv:1907.01210v1` (`Paired_domination_and_2_paired_domination_of_flower_graph.tex`). Both main results of the paper — Theorem 2.2 for $\gamma_p(f_{n \times m})$ and Theorem 3.1 for $\gamma_p^2(f_{n \times m})$ — hold as stated in their theorem environments for all $m, n \ge 3$.

---

### 1. Section 2, Lemma 2.1 (lines 141–153 of `arXiv:1907.01210v1`)

#### Source Statement
In Section 2 (`Paired_domination_and_2_paired_domination_of_flower_graph.tex`, lines 141–145), Lemma 2.1 states that for a paired dominating set $D_p$ of $f_{n \times m}$ (used for general $k$-distance paired dominating sets with $k \ge 1$ per line 148 and Section 3) and each petal set $V_i$ of degree-$2$ vertices of $C_{i, m}$, $D_p$ contains at least
$$2 \left\lceil \frac{m - 2(k + 1)}{2(k + 1)} \right\rceil$$
vertices from each $V_i$.

#### Discrepancy Analysis
The proof observes correctly that vertices outside $V_i$ can $k$-dominate at most $2k$ vertices of $V_i$, leaving $m - 2(k + 1)$ interior petal vertices that must be $k$-dominated from within $V_i$. When converting this requirement into an even vertex count inside $V_i$, the argument implicitly assumes that every vertex in $D_p \cap V_i$ is matched in $\langle D_p \rangle$ to a second vertex in $V_i$.

When $m \equiv 1 \pmod{2(k + 1)}$ with $m \ge 2k + 3$, however, a petal attachment vertex $v_{i, 1} \in V_i$ (or $v_{i, m - 2} \in V_i$) can instead be matched in $\langle D_p \rangle$ to its adjacent degree-$4$ inner-cycle neighbor $u_i \in U \setminus V_i$ (an edge in $D_{vu}$). Such a cross-boundary matched pair contributes only $1$ vertex to $D_p \cap V_i$ while $k$-dominating one of the $m - 2(k + 1)$ interior vertices ($v_{i, k + 1}$ or $v_{i, m - 2 - k}$), reducing $|D_p \cap V_i|$ by $1$ below $2 \lceil \frac{m - 2(k + 1)}{2(k + 1)} \rceil$.

#### Counterexample on $f_{3 \times 5}$ ($k = 1$, $n = 3$, $m = 5$)
In $f_{3 \times 5}$ ($n = 3 \ge 3$, $m = 5 \ge 3$, finite simple connected graph without isolated vertices), let
$$D_p = \{u_1, v_{1, 1}\} \cup \{u_2, v_{2, 1}\} \cup \{u_3, v_{3, 1}\}.$$
1. $\langle D_p \rangle$ admits the perfect matching $\{\{u_1, v_{1, 1}\}, \{u_2, v_{2, 1}\}, \{u_3, v_{3, 1}\}\}$, and every vertex of $f_{3 \times 5}$ is adjacent to $D_p$ ($v_{i, 2}$ is adjacent to $v_{i, 1} \in D_p$, and $v_{i, 3}$ is adjacent to $u_{i + 1} \in D_p$). Moreover, $|D_p| = 6 = \gamma_p(f_{3 \times 5})$, so $D_p$ is a minimum paired dominating set of $f_{3 \times 5}$.
2. For each $i \in \{1, 2, 3\}$, $|D_p \cap V_i| = |\{v_{i, 1}\}| = 1$, whereas $2 \left\lceil \frac{5 - 2(1 + 1)}{2(1 + 1)} \right\rceil = 2 \left\lceil \frac{1}{4} \right\rceil = 2$.

This counterexample is formalized in `Papers/arxiv_1907_01210/PetalBounds.lean` (`counterexampleDp35`, `isPairedDominatingSet_counterexampleDp35`, `counterexample_petal_vertex_bound`) and its optimality is verified in `Papers/arxiv_1907_01210/MainResults.lean` (`card_counterexampleDp35_eq_pairedDomNum`).

#### Amended Statements Formalized
Both the matched-pair formulation used in the downstream proofs of Theorems 2.2 and 3.1 and the sharp vertex-count bounds inside $V_i$ are proved in `Papers/arxiv_1907_01210/PetalBounds.lean` for all $n, m \ge 3$ and $k \ge 1$:
1. **Matched-pair / matched-endpoint formulation** (`ceil_le_card_petalIncident_of_isDisjointEdgeCover`, `two_mul_ceil_le_card_matched_petalIncident`): For every $k$-distance paired dominating set $D_p$ of $f_{n \times m}$ and every disjoint-edge matching $E$ covering $D_p$, at least $\left\lceil \frac{m - 2(k + 1)}{2(k + 1)} \right\rceil$ edges of $E$ are incident to $V_i$ (and since the petal sets $V_1, \dots, V_n$ are pairwise disjoint with no edges between distinct petals, their matched endpoints contribute at least $2 \left\lceil \frac{m - 2(k + 1)}{2(k + 1)} \right\rceil$ vertices per petal to $D_p$).
2. **Petal vertex-count bounds** (`petal_vertex_card_ge_of_mod_ne_one`, `petal_vertex_card_add_one_ge`): Whenever $m \not\equiv 1 \pmod{2(k + 1)}$, the literal inequality $|D_p \cap V_i| \ge 2 \left\lceil \frac{m - 2(k + 1)}{2(k + 1)} \right\rceil$ holds as stated; unconditionally across all residue classes of $m$, $|D_p \cap V_i| + 1 \ge 2 \left\lceil \frac{m - 2(k + 1)}{2(k + 1)} \right\rceil$.

## Source & Attribution

- **Title**: *Paired domination and 2- distance Paired domination of the flower graph $f_{n\times m}$*
- **Author(s)**: Tanveer Iqbal, Syed Ahtsham Ul Haq Bokhary
- **Copyright**: Copyright © 2019 Tanveer Iqbal, Syed Ahtsham Ul Haq Bokhary (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1907.01210 (`arXiv:1907.01210v1`, submitted 2019-07-02); arXiv math.CO (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, constructions, and theorems in `arXiv:1907.01210v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, open-conjecture hypotheses, or external megatheorems:

- **Paired and $k$-distance paired domination on finite simple graphs** (`SimpleGraph`): induced perfect matchings (`HasInducedPerfectMatching`), disjoint-edge covers (`IsDisjointEdgeCover`), paired dominating sets (`IsPairedDominatingSet`), $k$-distance paired dominating sets (`IsDistPairedDominatingSet`), paired domination number $\gamma_p(G)$ (`pairedDomNum`), $k$-distance paired domination number $\gamma_p^k(G)$ (`distPairedDomNum`), and existence/attainment on finite graphs without isolated vertices (`exists_isPairedDominatingSet_of_hasNoIsolatedVertices`, `exists_isDistPairedDominatingSet_card_eq_distPairedDomNum`).
- **Flower graph $f_{n \times m}$**: canonical `SimpleGraph (FlowerVert n m)` construction (`flowerGraph n m`) with inner $n$-cycle vertices $U$ of degree $4$ (`degree_center`), $n$ petals $V_1, \dots, V_n$ of $m - 2$ vertices of degree $2$ (`degree_petal`), vertex count $n(m - 1)$ (`card_flowerVert`), edge count $nm$ (`card_edgeFinset_flowerGraph`), connectedness (`connected_flowerGraph`), edge decomposition into inner-cycle and petal-incident edges, and closed-form extended graph distances (`edist_center_center_eq`, `edist_petal_petal_eq`, `edist_petal_eq_of_notMem_petalSet`).
- **Petal lower bounds and unified $k$-distance paired domination formula**: sharp per-petal checkpoint-packing bounds (`ceil_le_card_petalIncident_of_isDisjointEdgeCover`, `petal_vertex_card_ge_of_mod_ne_one`, `petal_vertex_card_add_one_ge`) alongside the $f_{3 \times 5}$ boundary-matching counterexample (`counterexample_petal_vertex_bound`; see `## Formalization Notes`), unified parametric upper and lower bounds for all $n \ge 3$, $k \ge 1$, and $m \ge \max(3, k + 1)$ (`distPairedDomNum_flowerGraph`), and exact closed-form evaluations of $\gamma_p(f_{n \times m})$ (`pairedDomNum_flowerGraph`) and $\gamma_p^2(f_{n \times m})$ (`twoDistPairedDomNum_flowerGraph`) for all $m, n \ge 3$.

Note that the two illustrative figures referenced in the LaTeX source (`f4,9.md` and `f2.md`) are absent from the upstream `arXiv:1907.01210v1` source archive; all definitions, witness sets, and theorem statements in the paper are given algebraically in the text and are formalized in full, including explicit witness sets and concrete evaluations such as $\gamma_p(f_{4 \times 9}) = 16$.

## Section-to-Module Mapping

All paper-specific declarations reside in `namespace Papers.arxiv_1907_01210` across the five modules below:

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (Introduction: paired & $k$-distance paired domination) | `Papers/arxiv_1907_01210/PairedDomination.lean` | `HasInducedPerfectMatching`, `IsDisjointEdgeCover`, `IsPairedDominatingSet`, `IsDistPairedDominatingSet`, `pairedDomNum`, `distPairedDomNum`, `exists_isPairedDominatingSet_card_eq_pairedDomNum`, `exists_isDistPairedDominatingSet_card_eq_distPairedDomNum` |
| Section 2 ($f_{n \times m}$ definition, degrees, vertex/edge counts, distances) | `Papers/arxiv_1907_01210/FlowerGraph.lean` | `FlowerVert`, `flowerGraph`, `centerSet`, `petalSet`, `outerCycleVerts`, `card_flowerVert`, `card_edgeFinset_flowerGraph`, `degree_center`, `degree_petal`, `connected_flowerGraph`, `edist_center_center_eq`, `edist_petal_petal_eq`, `edist_petal_eq_of_notMem_petalSet` |
| Section 2, Lemma 2.1 & lower bounds of Sections 2–3 | `Papers/arxiv_1907_01210/PetalBounds.lean` | `counterexampleDp35`, `isPairedDominatingSet_counterexampleDp35`, `counterexample_petal_vertex_bound`, `ceil_le_card_petalIncident_of_isDisjointEdgeCover`, `two_mul_ceil_le_card_matched_petalIncident`, `petal_vertex_card_ge_of_mod_ne_one`, `petal_vertex_card_add_one_ge`, `flowerDistPairedTarget_le_distPairedDomNum` |
| Sections 2–3 (Explicit $k$-distance paired dominating witness constructions) | `Papers/arxiv_1907_01210/UpperBounds.lean` | `witnessDistPairedEdges`, `witnessDistPairedSet`, `isDistPairedDominatingSet_witnessDistPairedSet`, `card_witnessDistPairedSet`, `distPairedDomNum_flowerGraph_le` |
| Section 2 Theorem 2.2 ($\gamma_p(f_{n \times m})$) & Section 3 Theorem 3.1 ($\gamma_p^2(f_{n \times m})$) | `Papers/arxiv_1907_01210/MainResults.lean` | `distPairedDomNum_flowerGraph`, `pairedDomNum_flowerGraph`, `coe_pairedDomNum_flowerGraph`, `twoDistPairedDomNum_flowerGraph`, `coe_twoDistPairedDomNum_flowerGraph`, residue-class specializations, and concrete benchmark evaluations |
