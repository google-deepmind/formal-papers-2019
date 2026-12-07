# Restricted Colorings of $(d,s)$-Edge Colorable Graphs (`arXiv:1904.07728v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lan Anh Pham, *"On restricted colorings of $(d,s)$-edge colorable graphs"*, `arXiv:1904.07728v2` (updated 2019-05-25; originally submitted 2019-04-15), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axiomatized theorems or conjectures.

## Formalization Notes

Formalization notes for Lan Anh Pham, *"On restricted colorings of $(d,s)$-edge colorable graphs"*, `arXiv:1904.07728v2` (2019-05-25), recording typographical conventions, sharpness remarks, and compiled claims in `main.tex` whose literal statements require adjustment under the paper's standing assumptions. Each discrepancy is accompanied by a compiling Lean counterexample on genuine domain carriers under all standing hypotheses and a sharp amended theorem formalized under standard Lean axioms.

---

### 1. Theorem 1.6 (`main.tex:219–229`): Notation Convention and Distance-$2$ Sharpness

- **Compiled statement (`arXiv:1904.07728v2`, `main.tex:219–229`)**: Any list assignment $L'$ for a $(d, s)$-edge colorable graph $G$ with $|L'(e)| \le s - 1$ (written `$L'(e) \le s - 1$` in `main.tex:226`, omitting the cardinality bars) for all $e \in E(G)$, whose nonempty lists belong to a distance-$3$ matching in $G$, is avoidable.
- **Formalization (`Papers/arxiv_1904_07728/DistanceTwoMatching.lean`)**: Theorem 1.6 is proved directly as stated in `v2` by `IsStandardColoring.isAvoidable_of_isDistanceMatching_three` and `isAvoidable_of_isDistanceMatching_three`, using the standard cardinality interpretation `(L' e).card ≤ s - 1`.
- **Sharpness remark (distance-$2$ counterexample)**: The distance-$3$ hypothesis in Theorem 1.6 is sharp and cannot be relaxed to a distance-$2$ (induced) matching. In `Papers/arxiv_1904_07728/DistanceTwoMatching.lean`:
  - `hallCounterexampleGraph` is a $30$-vertex $4$-regular bipartite $(4, 2)$-edge colorable graph on `Fin 15 ⊕ Fin 15` (`hallCounterexample_isDSEdgeColorable`).
  - `hallCounterexampleMatching` is an $8$-edge distance-$2$ (induced) matching (`hallCounterexample_isDistanceMatching`).
  - `hallCounterexampleList` assigns $\{0\}$ on `hallCounterexampleMatching` and $\emptyset$ elsewhere (`hallCounterexampleList_card_le`, `hallCounterexampleList_mem_of_nonempty`).
  - In $G \setminus M$, an $8$-vertex left subset maps entirely into a $7$-vertex right neighborhood (`hallCounterexample_hall_failure`), making `hallCounterexampleList` unavoidable (`hallCounterexample_not_isAvoidable`, `exists_counterexample_isDistanceMatching_two`, `not_isAvoidable_of_isDistanceMatching_two`).

---

### 2. Section 2 Non-Adjacent $2$-Colored $4$-Cycle Uniqueness (`main.tex:249–252`) & Lemma 2.2 Greedy Bound (`main.tex:474`)

- **Compiled claim (`arXiv:1904.07728v2`, `main.tex:249–252, 474`)**: Section 2 states that under a proper edge coloring $h'$, for an edge $e \in E(G)$, any edge $e' \ne e$ belongs to at most one $2$-colored $4$-cycle containing $e$ (*"This property is obvious if $e'$ and $e$ are not adjacent"*). In the proof of Lemma 2.2 (`main.tex:474`), this bound is used to charge at most one cycle to each opposite edge $zt$ of $uvztu$, yielding the bound $9\gamma s + 3\varepsilon s + 3$ in case `(2)`.
- **Note**: While adjacent edges $e' \ne e$ indeed belong to at most one $2$-colored $4$-cycle containing $e$ (`eq_of_mem_twoColoredFourCyclesContaining_of_incident` in `Defs.lean`), non-adjacent edges on non-bipartite graphs can share two distinct $2$-colored $4$-cycles containing $e$. Moreover, accounting for non-integer $\varepsilon s$ adds $+2$ before cancellation with the unused conflict edge $e$, bringing the greedy step bound in case `(2)` from $9\gamma s + 3\varepsilon s + 3$ to $< 12\gamma s + 4\varepsilon s - 4$.
- **Compiling counterexample (`Papers/arxiv_1904_07728/Defs.lean`)**:
  - On the $(3, 3)$-edge colorable complete graph $K_4$ (`completeGraph (Fin 4)` with proper coloring `completeGraphFin4Coloring`, `completeGraphFin4_isStandardColoring`), the non-adjacent edges $s(0, 1)$ and $s(2, 3)$ lie in two distinct $2$-colored $4$-cycles (`completeGraphFin4_nonadjacent_edge_in_two_twoColoredFourCycles`, `not_forall_nonadjacent_unique_twoColoredFourCycle`).
- **Repairs**:
  - **Greedy proof repair (`SwapAvoidance.lean`)**: `exists_swapDisjointCycles_avoidsList` and `lemma2` formalize the iterative $P$-swap construction under the adjusted threshold `s - τ * s - 12 * γ * s - 4 * ε * s - (20 * γ / ε) * d > 0`, which remains satisfied by the parameters in Theorem 1.1 ($s \ge 11$).
  - **Literal inequality proof (`LiteralLemma2.lean`)**: `lemma2_of_permuted_literal_ineq` and `lemma2_literal` prove Lemma 2.2 under the **exact unmodified literal inequality** `(2)` (`s - τ * s - 9 * γ * s - 3 * ε * s - (20 * γ / ε) * d - 3 > 0`), replacing the greedy step-by-step argument by an Asymmetric Lovász Local Lemma argument on conflict-free allowed cycles (`PaperLib.Probability.Combinatorics.LovaszLocalLemma`).

---

### 3. Lemma 2.1(c) (`main.tex:292–293, 363`): Allowed-Cycle Lower Bound

- **Compiled claim (`arXiv:1904.07728v2`, `main.tex:292–293`)**: Condition `(c)` of Lemma 2.1 states that each edge in $G$ belongs to at least $(1 - \tau) s$ allowed cycles under $h'$.
- **Note**: In a $(d, s)$-edge colorable graph, every edge is guaranteed only at least $s - 1$ $2$-colored $4$-cycles (and at most $d - 1$ total; when $s = d$, the proof itself uses $s - 1$ at `main.tex:363`, alongside the standing convention at `main.tex:273` omitting floor and ceiling signs). Whenever $\tau s < 1$, $(1 - \tau) s > s - 1$, so even with empty lists $L \equiv \emptyset$ an edge of a $(d, d)$-edge colorable graph cannot have $\lceil (1 - \tau) s \rceil = d$ allowed cycles.
- **Compiling counterexample (`Papers/arxiv_1904_07728/PermutationLemma.lean`)**:
  - On $Q_{11}$ (`hypercubeGraph 11`) with $d = s = 11$, $L \equiv \emptyset$, $\gamma = 2^{-9}$, $\tau = 2^{-7}$, and $\beta = 2^{-11} (2 \cdot 2^{11})^{-2^9 / 11}$, equation `(1)` holds strictly, yet every proper $11$-edge coloring has at most $10 = d - 1 < (1 - \tau) \cdot 11 = 11 - \frac{11}{128}$ $2$-colored $4$-cycles through any edge (`hypercube11_counterexample_lemma1_literal`, `not_lemma1_literal`).
- **Adjusted formulation (`PermutationLemma.lean`)**: Replacing `(1 - τ) * s ≤ |\mathcal{A}(e)|` (`SatisfiesPermutedConditionsLiteral`) by `(1 - τ) * s - 1 < |\mathcal{A}(e)|` (`SatisfiesPermutedConditions`, equivalently $\lfloor (1 - \tau) s \rfloor \le |\mathcal{A}(e)|$) is proved in `lemma1` and suffices directly for `lemma2` (`SwapAvoidance.lean`), `lemma2_of_permuted_literal_ineq` (`LiteralLemma2.lean`), and Theorem 1.1 (`MainTheorem.lean`).

---

### 4. Lemma 3.4 (`main.tex:628–674`): Abelian Cayley Graphs

- **Compiled claim (`arXiv:1904.07728v2`, `main.tex:628–645, 672–673`)**: Given an Abelian group $G$ and symmetric generating set $S \subseteq G \setminus \{e\}$ of size $d$ decomposed via $S_k = \{s_1, \dots, s_k\}$ satisfying conditions `(i)` (every $s_i$ has even order $d_i$) and `(ii)` (unique product representation $\prod_{i=1}^k s_i^{x_i}$ with $0 \le x_i < d_i$), $\mathrm{Cay}(G, S)$ is $(d, d)$-edge colorable.
- **Note**: In the proof (`main.tex:658–673`), each $s \in S \setminus \{s_i\}$ is claimed to yield a $2$-colored $4$-cycle containing $uv$ ($v = u s_i$). However, whenever $d_i > 2$ (so $s_i^{-1} \ne s_i$), taking $s = s_i^{-1}$ gives $z = v s_i^{-1} = u$, collapsing $uvztu$ instead of forming a $4$-cycle. While $d_i = 4$ provides an extra $2$-colored $4$-cycle $(u, u s_i, u s_i^2, u s_i^3)$, any even order $d_i \ge 6$ creates a $d_i$-cycle with no $4$-cycle on $\langle s_i \rangle$ alone, leaving only $d - 2$ $2$-colored $4$-cycles per edge in general.
- **Compiling counterexample (`Papers/arxiv_1904_07728/CayleyFamilies.lean`)**:
  - For $\Gamma = \mathbb{Z}_6$ (`Multiplicative (ZMod 6)`) with $S = \{1, 5\}$ (`zmodSixGenSet`), $S_k = \{1\}$ (`zmodSixGenSeq`), $d = 2$, and $d_1 = 6$, all hypotheses `(i)` and `(ii)` hold, yet $\mathrm{Cay}(\mathbb{Z}_6, \{1, 5\}) \cong C_6$ has no $4$-cycles and is not $(2, 2)$-edge colorable (`not_cayley2_literal_zmod_six`, `not_cayley2_literal`).
- **Adjusted formulations (`CayleyFamilies.lean`)**:
  - **General sharp bound**: Excluding both $s_i$ and $s_i^{-1}$ yields at least $d - 2$ $2$-colored $4$-cycles per edge, establishing $(d, d - 1)$-edge colorability for all Abelian Cayley graphs satisfying `(i)`–`(ii)` (`cayley2_isDSEdgeColorable_sub_one`).
  - **Order-$\le 4$ characterization**: If additionally every generator order satisfies $d_i \le 4$ (i.e., $d_i \in \{2, 4\}$), the $s = s_i^{-1}$ case closes a $2$-colored $4$-cycle and yields full $(d, d)$-edge colorability (`cayley2_isDSEdgeColorable_of_order_le_four`).

## Source & Attribution

- **Title**: *On restricted colorings of $(d,s)$-edge colorable graphs*
- **Author(s)**: Lan Anh Pham
- **Copyright**: Copyright © 2019 Lan Anh Pham (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1904.07728 (`arXiv:1904.07728v2`, updated 2019-05-25; v1 submitted 2019-04-15); arXiv math.CO (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This package is an AI-generated Lean 4 formalization adapted from the source preprint. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope & Overview

This formalization covers all compiled definitions, constructions, theorems, lemmas, and corollaries of `main.tex` (`arXiv:1904.07728v2`), built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`SimpleGraph`, `EdgeLabeling`, `IsProperEdgeColoring`, `IsInducedMatching`, `hypercubeGraph`, `rightCayley`, and `exists_forall_notMem_of_asymmetric_lovasz_local_lemma`), all inside `namespace Papers.arxiv_1904_07728`.

- **Unmodified results**: Theorem 1.1 (`maintheorem`), Corollaries 1.2–1.5 (`shortenbeta`, `constantbeta`, `constantlist1`, `constantlist2`), Theorem 1.6 (`isAvoidable_of_isDistanceMatching_three`, together with a distance-$2$ sharpness counterexample `not_isAvoidable_of_isDistanceMatching_two`), Lemma 2.2's literal inequality (`lemma2_of_permuted_literal_ineq` and `lemma2_literal`), Lemma 3.1 (`Completedelete`), Lemma 3.2 (`Cartesianproduct`), and Lemma 3.3 (`cayley1_isDSEdgeColorable`), plus $(2^t, 2^t)$-edge colorability of $K_{2^t, 2^t}$ and $(d, d)$-edge colorability of $Q_d$.
- **Statement adjustments & sharpness notes (`## Formalization Notes`)**:
  1. **Theorem 1.6**: distance-$3$ matching is proved directly as stated in `v2` (`isAvoidable_of_isDistanceMatching_three`), clarifying the omitted cardinality bars in `$L'(e) \le s - 1$`; sharpness at distance $2$ is witnessed on a $30$-vertex $(4, 2)$-edge colorable bipartite graph (`exists_counterexample_isDistanceMatching_two`, `not_isAvoidable_of_isDistanceMatching_two`).
  2. **Section 2 non-adjacent $4$-cycle uniqueness & Lemma 2.2 greedy step bound**: an edge $e' \ne e$ non-adjacent to $e$ can lie in two $2$-colored $4$-cycles containing $e$, refuted on $K_4$ (`not_forall_nonadjacent_unique_twoColoredFourCycle`); the greedy $P$-swap proof works under the adjusted threshold `s - τ * s - 12 * γ * s - 4 * ε * s - (20 * γ / ε) * d > 0` (`lemma2`), while `LiteralLemma2.lean` proves the unmodified literal inequality `(2)` unconditionally via the Asymmetric Lovász Local Lemma (`lemma2_of_permuted_literal_ineq`, `lemma2_literal`).
  3. **Lemma 2.1(c)**: `(1 - τ) * s ≤ |\mathcal{A}(e)|` fails on $Q_{11}$ when $\tau s < 1$ (`not_lemma1_literal`); repaired to `(1 - τ) * s - 1 < |\mathcal{A}(e)|` (`lemma1`), which suffices for both Theorem 1.1 and Lemma 2.2.
  4. **Lemma 3.4**: $(d, d)$-edge colorability fails on $C_6 = \mathrm{Cay}(\mathbb{Z}_6, \{1, 5\})$ (`not_cayley2_literal_zmod_six`, `not_cayley2_literal`); repaired in general to $(d, d - 1)$-edge colorability (`cayley2_isDSEdgeColorable_sub_one`) and to $(d, d)$-edge colorability when every generator order satisfies $d_i \le 4$ (`cayley2_isDSEdgeColorable_of_order_le_four`).

## Module Map

- `Papers/arxiv_1904_07728/Defs.lean`: `IsTwoColoredFourCycle`, `twoColoredFourCyclesContaining`, `IsStandardColoring`, `IsDSEdgeColorable`, `standardMatching`, `IsStandardMatching`, `edgeEdist`, `IsEdgeMatching`, `IsDistanceMatching`, `isDistanceMatching_two_iff_isInducedMatching`, `edgeNeighborhood`, adjacent uniqueness (`eq_of_mem_twoColoredFourCyclesContaining_of_incident`), and the $K_4$ counterexample (`completeGraphFin4_nonadjacent_edge_in_two_twoColoredFourCycles`, `not_forall_nonadjacent_unique_twoColoredFourCycle`).
- `Papers/arxiv_1904_07728/CycleSwaps.lean`: `IsBetaSparse`, `IsConflictEdge`, `AvoidsList`, `IsAvoidable`, `swapEdgeSet`, `swapCycle`, `IsAllowedCycle`, `allowedCyclesContaining`, `swapDisjointCycles`, `avoidsList_swapDisjointCycles`, `SatisfiesPermutedConditions`, and `SatisfiesPermutedConditionsLiteral`.
- `Papers/arxiv_1904_07728/DistanceTwoMatching.lean`: Theorem 1.6 for distance-$3$ matchings (`IsStandardColoring.isAvoidable_of_isDistanceMatching_three`, `isAvoidable_of_isDistanceMatching_three`) and the $30$-vertex Hall sharpness counterexample at distance $2$ (`hallCounterexampleGraph`, `exists_counterexample_isDistanceMatching_two`, `not_isAvoidable_of_isDistanceMatching_two`).
- `Papers/arxiv_1904_07728/Families.lean`: $(2^t, 2^t)$-edge colorability of $K_{2^t, 2^t}$ (`completeBipartiteGraph_twoPow_isDSEdgeColorable`), $(d, d)$-edge colorability of $Q_d$ (`hypercubeGraph_isDSEdgeColorable`), deletion of $k$ standard matchings (Lemma 3.1: `deleteStandardMatchings_finset_isDSEdgeColorable`, `Completedelete`), and Cartesian box products (Lemma 3.2: `cartesianProduct_isDSEdgeColorable`, `Cartesianproduct`).
- `Papers/arxiv_1904_07728/CayleyFamilies.lean`: Cayley regularity (`rightCayley_isRegularOfDegree`), Lemma 3.3 (`cayley1_isDSEdgeColorable`), adjusted formulations of Lemma 3.4 (`cayley2_isDSEdgeColorable_sub_one`, `cayley2_isDSEdgeColorable_of_order_le_four`), and the $C_6$ counterexample (`not_cayley2_literal_zmod_six`, `not_cayley2_literal`).
- `Papers/arxiv_1904_07728/PermutationLemma.lean`: Sharp amended Lemma 2.1 (`lemma1`) and the $Q_{11}$ counterexample disproving literal condition `(c)` (`hypercube11_counterexample_lemma1_literal`, `not_lemma1_literal`).
- `Papers/arxiv_1904_07728/SwapAvoidance.lean`: Greedy iterative $P$-swap proof of Lemma 2.2 (`exists_swapDisjointCycles_avoidsList`, `lemma2`, `lemma2_of_literal`) under the repaired step bound `s - τ * s - 12 * γ * s - 4 * ε * s - (20 * γ / ε) * d > 0`.
- `Papers/arxiv_1904_07728/LiteralLemma2.lean`: Proof of Lemma 2.2 under the exact unmodified literal inequality `(2)` (`s - τ * s - 9 * γ * s - 3 * ε * s - (20 * γ / ε) * d - 3 > 0`) from both `SatisfiesPermutedConditions` (`lemma2_of_permuted_literal_ineq`) and `SatisfiesPermutedConditionsLiteral` (`lemma2_literal`), via the Asymmetric Lovász Local Lemma on conflict-free allowed cycles.
- `Papers/arxiv_1904_07728/MainTheorem.lean`: Unmodified Theorem 1.1 (`maintheorem`), Corollaries 1.2–1.5 (`shortenbeta`, `constantbeta`, `constantlist1`, `constantlist2`), and joint non-vacuity witnesses (`hypercube11_maintheorem_nonvacuous`, `hypercube_constantlist1_nonvacuous`).

## Non-Vacuity Witnesses

- `Papers.arxiv_1904_07728.hypercube11_maintheorem_nonvacuous`: Jointly inhabits all hypotheses of Theorem 1.1 (`maintheorem`) on $Q_{11}$ (`hypercubeGraph 11`) with $d = s = 11$ and positive $\beta$.
- `Papers.arxiv_1904_07728.hypercube_constantlist1_nonvacuous`: Jointly inhabits all hypotheses of Corollary 1.4 (`constantlist1`) on $Q_{2^{530}}$ (`hypercubeGraph (2 ^ 530)`) with $c = 1$ and a nontrivial forbidden list $L(e_0) = \{h(e_0)\}$.
