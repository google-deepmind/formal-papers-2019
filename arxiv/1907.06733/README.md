# Condensed Ricci Curvature of Complete and Strongly Regular Graphs (`arXiv:1907.06733v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vincent Bonini, Conor Carroll, Uyen Dinh, Sydney Dye, Joshua Frederick, and
Erin Pearse, *Condensed Ricci Curvature of Complete and Strongly Regular Graphs*
(`arXiv:1907.06733v1`, *Involve* **13** (2020), 559–576, DOI `10.2140/involve.2020.13.559`).

## Formalization Notes

Notes comparing `CompleteSRGraphRicci.tex` (`arXiv:1907.06733v1`,
*Involve* **13** (2020), 559–576) with the Lean 4 formalization under standard Lean axioms.

### 1. Pentagon-Set Cardinality Sign in Section 4 (`CompleteSRGraphRicci.tex`, line 349)

- **Source statement**: In Section 4 (, line 349 of `arXiv:1907.06733v1`), for
  a strongly regular graph $G = (V, E)$ with parameters $(n, d, \alpha, \beta)$ and an edge
  $xy \in E$, the displayed cardinality of the pentagon set
  $P_{xy} = \{z \in V \mid \rho(x, z) = 2 \text{ and } \rho(y, z) = 2\}$ is written as
  $$|P_{xy}| = n - 2d - \alpha.$$
- **Note**: Because $G$ has diameter $2$, the six pairwise disjoint sets $\{x\}$, $\{y\}$,
  $\nabla_{xy}$, $N_x$, $N_y$, and $P_{xy}$ partition $V$. Their cardinalities are $1$, $1$,
  $\alpha$, $d - \alpha - 1$, $d - \alpha - 1$, and $|P_{xy}|$, respectively, so
  $$n = 1 + 1 + \alpha + 2(d - \alpha - 1) + |P_{xy}| = 2d - \alpha + |P_{xy}|.$$
  Solving for $|P_{xy}|$ gives
  $$|P_{xy}| = n - 2d + \alpha$$
  rather than $n - 2d - \alpha$ whenever $\alpha > 0$.
- **Compiling counterexample**: On the $4 \times 4$ Rook's graph
  (`Papers.arxiv_1907_06733.rookGraph`, defined as `SimpleGraph.squareGridGraph (Fin 4)`), which
  is a strongly regular graph with parameters $(n, d, \alpha, \beta) = (16, 6, 2, 2)$ and edge
  $((0, 0), (1, 0))$, the theorem
  `Papers.arxiv_1907_06733.card_pentagonSet_rookGraph_counterexample` in
  `Papers/arxiv_1907_06733/RookGraph.lean` verifies
  $$|P_{(0,0),(1,0)}| = 6 = 16 - 2 \cdot 6 + 2 \neq 16 - 2 \cdot 6 - 2 = 2.$$
- **Amended formalization**: `Papers.arxiv_1907_06733.card_pentagonSet_add_two_mul`,
  `Papers.arxiv_1907_06733.card_pentagonSet`, and
  `Papers.arxiv_1907_06733.card_pentagonSet_int` in
  `Papers/arxiv_1907_06733/StronglyRegularMatching.lean` formalize the exact identity
  $|P_{xy}| + 2d = n + \alpha$ (equivalently $|P_{xy}| = n + \alpha - 2d$ in $\mathbb{N}$ and
  $|P_{xy}| = n - 2d + \alpha$ in $\mathbb{Z}$).

### 2. Typographical Repetition in Displayed Definition of $N_y$ (`CompleteSRGraphRicci.tex`, line 347)

- **Source statement**: In Section 2 (`CompleteSRGraphRicci.tex`, line 245 of `arXiv:1907.06733v1`),
  the exclusive neighborhoods of an edge $xy \in E$ are defined as
  $$N_x = \Gamma(x) \setminus (\nabla_{xy} \cup \{y\}) \quad \text{and} \quad N_y = \Gamma(y) \setminus (\nabla_{xy} \cup \{x\}).$$
  In Section 4 (`CompleteSRGraphRicci.tex`, line 347 of `arXiv:1907.06733v1`), the displayed line
  repeats the right-hand side for $N_x$ on both sides:
  $$N_x = \Gamma(x) \setminus (\nabla_{xy} \cup \{y\}) \quad \text{and} \quad N_y = \Gamma(x) \setminus (\nabla_{xy} \cup \{y\}).$$
- **Formalization note**: Throughout Section 4 of the paper, $N_y$ denotes
  $\Gamma(y) \setminus (\nabla_{xy} \cup \{x\})$ as defined on line 245; the formalization uses
  `Papers.arxiv_1907_06733.exclNeighborLeft` and `Papers.arxiv_1907_06733.exclNeighborRight`
  (`Papers/arxiv_1907_06733/CoreNeighborhood.lean`) in accordance with line 245.

### 3. Regular-Graph $\varepsilon$-Scaling Quantifier Scope in Section 2 (`CompleteSRGraphRicci.tex`, lines 224–227)

- **Source statement**: In Section 2 (, `CompleteSRGraphRicci.tex`,
  lines 224–227 of `arXiv:1907.06733v1`), before restricting attention to edges on line 233, the
  text states that on a regular graph $G = (V, E)$ of degree $d$, for *any* $x, y \in V$,
  $$\kappa_{\varepsilon}(x, y) = \varepsilon\,\Bbbk(x, y) \quad \text{for } 0 \le \varepsilon \le \frac{d}{d + 1}.$$
- **Note**: Even away from the diagonal $x = y$, this scaling identity does not hold for
  all non-adjacent pairs $x \neq y$ throughout $0 \le \varepsilon \le \frac{d}{d + 1}$. On a
  connected $d$-regular graph ($d \ge 1$), the identity holds up to $\varepsilon = \frac{d}{d + 1}$
  along edges $xy \in E$, whereas at distance $\ge 2$ the piecewise-linearity breakpoint of
  $\varepsilon \mapsto \kappa_{\varepsilon}(x, y)$ can occur strictly below $\frac{d}{d + 1}$.
- **Compiling counterexample**: On the connected $4$-regular $16$-vertex graph
  `Papers.arxiv_1907_06733.regularScalingCounterexampleGraph` (`Fin 16`), vertices `0` and `1`
  are non-adjacent at distance $2$ with common neighbors `{2, 3}` and exclusive neighbors
  `{4, 5}` (of `0`, adjacent to `2`) and `{10, 11}` (of `1`, adjacent to `3`), closed into two
  $4$-regular gadgets. The theorem
  `Papers.arxiv_1907_06733.regular_scaling_non_adj_counterexample` in
  `Papers/arxiv_1907_06733/CoreNeighborhood.lean` verifies that
  $$\Bbbk(0, 1) = \frac{1}{2}$$
  (with $\kappa_{\varepsilon}(0, 1) = \varepsilon / 2$ for $0 \le \varepsilon \le \frac{2}{3}$),
  whereas at $\varepsilon = \frac{d}{d + 1} = \frac{4}{5}$,
  $$\kappa_{4/5}(0, 1) \le \frac{3}{10} < \frac{2}{5} = \frac{4}{5}\,\Bbbk(0, 1).$$
- **Amended formalization**: `Papers.arxiv_1907_06733.epsOllivierRicci_eq_mul_condensedRicci_of_isRegular`
  in `Papers/arxiv_1907_06733/CoreNeighborhood.lean` proves $\kappa_{\varepsilon}(x, y) =
  \varepsilon\,\Bbbk(x, y)$ for $0 \le \varepsilon \le \frac{d}{d + 1}$ under the edge condition
  `G.Adj x y` (together with `G.Connected` and `1 ≤ d`).

## Source & Attribution

- **Title**: *Condensed Ricci Curvature of Complete and Strongly Regular Graphs*
- **Author(s)**: Vincent Bonini, Conor Carroll, Uyen Dinh, Sydney Dye, Joshua Frederick, Erin Pearse
- **Copyright**: Copyright © 2019 Vincent Bonini, Conor Carroll, Uyen Dinh, Sydney Dye, Joshua
  Frederick, Erin Pearse (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/1907.06733 (`arXiv:1907.06733v1`; journal publication in
  *Involve* **13** (2020), 559–576, DOI: https://doi.org/10.2140/involve.2020.13.559, LaTeX source
  `CompleteSRGraphRicci.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_1907_06733.lean`,
  `Papers/arxiv_1907_06733/*.lean`) and companion `README.md` is an AI-generated
  mathematical formalization adapted from the source preprint. No endorsement by or affiliation
  with the original authors, copyright holders, or publisher is implied.

## Formalization Scope

- **Axioms and scope**: Every formalizable definition, lemma, theorem, corollary, example, and
  counterexample in `CompleteSRGraphRicci.tex` (`arXiv:1907.06733v1`)
  is proved without `sorry` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`), with zero `megatheorem` axioms.
- **Open conjecture (`Conj:ConferenceGraphsIntro`)**: Conjecture 1.7 on strongly regular conference
  graphs with parameters $(4\beta + 1, 2\beta, \beta - 1, \beta)$ ($\beta \ge 2$) is formalized as
  the canonical `Prop` predicate `SimpleGraph.ConferenceGraphRicciConjecture` (and object-level
  `SimpleGraph.ConferenceGraphRicciConjectureAt`) in
  `PaperLib/Combinatorics/GraphCurvature/ConferenceGraph.lean`, bridged to condensed Ricci
  curvature via `Papers.arxiv_1907_06733.conferenceGraphRicciConjecture_iff_condensedRicci`. Its
  conditional consequence $\Bbbk(x, y) > \frac{1}{2}$
  (`Papers.arxiv_1907_06733.half_lt_condensedRicci_of_conferenceGraphRicciConjecture`) and its
  unconditional reduction to a perfect matching between $N_x$ and $N_y$
  (`Papers.arxiv_1907_06733.condensedRicci_conference_of_perfectMatching`) are proved under
  standard Lean axioms, along with the base-case sharpness witness on $C_5$ ($\beta = 1$,
  `SimpleGraph.not_conferenceGraphRicciConjectureAt_cycleGraph_five`).
- **Statement discrepancies**: Three discrepancies in `CompleteSRGraphRicci.tex`
  (`arXiv:1907.06733v1`) are documented in `## Formalization Notes`:
  - Section 2 (`CompleteSRGraphRicci.tex`, lines 224–227) states the regular-graph scaling
    identity $\kappa_\varepsilon(x, y) = \varepsilon\,\Bbbk(x, y)$ for all $x, y \in V$ on
    $0 \le \varepsilon \le \frac{d}{d + 1}$; the formalization restricts this identity to edges
    $G.\mathrm{Adj}\;x\;y$ (`epsOllivierRicci_eq_mul_condensedRicci_of_isRegular`) and ships a
    compiling non-adjacent counterexample `regular_scaling_non_adj_counterexample` on a connected
    $4$-regular $16$-vertex graph in `Papers/arxiv_1907_06733/CoreNeighborhood.lean`.
  - Section 4 (`CompleteSRGraphRicci.tex`, lines 347 and 349) contains two typographical
    discrepancies, documented together with a compiling counterexample on the $4 \times 4$ Rook's
    graph (`card_pentagonSet_rookGraph_counterexample`) and the repaired pentagon-set cardinality
    formulas.

## Module Overview

| Module | Paper Section | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_1907_06733/Transport.lean` | Section 2 | $\varepsilon$-active lazy walk `lazyWalkMass`, Kantorovich duality (`kantorovich_duality`), condensed Ricci curvature `condensedRicci`, equivalence with `SimpleGraph.linLuYauRicci`, `2 * κ_{1/2}` identity. |
| `Papers/arxiv_1907_06733/CoreNeighborhood.lean` | Section 2 | Core neighborhood partition (`triangleSet`, `exclNeighborLeft`, `exclNeighborRight`, `pentagonSet`, `coreNeighborhood`), edge-restricted BCLMP regular-graph scaling (`epsOllivierRicci_eq_mul_condensedRicci_of_isRegular`), non-adjacent scaling counterexample (`regular_scaling_non_adj_counterexample`). |
| `Papers/arxiv_1907_06733/NormalizedSpectrum.lean` | Section 3 | Ascending normalized Laplacian eigenvalues `ascNormLapEigenvalue`, positivity of $\lambda_1$ on connected graphs, trace sum, non-constant eigenfunction existence. |
| `Papers/arxiv_1907_06733/SpectralRigidity.lean` | Section 3 | Chung's $\lambda_1$ bound and complete-graph characterization, graph Lichnerowicz theorem, LLY complete-graph rigidity. |
| `Papers/arxiv_1907_06733/CompleteGraph.lean` | Sections 1 & 3 | Explicit complete-graph coupling and Kantorovich potential pinching $\Bbbk(x, y) = \frac{n}{n-1}$, complete-graph rigidity (`eq_top_iff_one_lt_condensedRicci`, `complete_rigidity`), $K_4$ and $C_4$ witnesses. |
| `Papers/arxiv_1907_06733/EdgeMatching.lean` | Section 4 | Canonical matching API on `SimpleGraph.IsMatchingSet`, `SimpleGraph.between`, and `SimpleGraph.Subgraph.IsPerfectMatching`, `IsMaxEdgeMatching`, `IsPerfectEdgeMatchingBetween`, alternating and augmenting paths. |
| `Papers/arxiv_1907_06733/Berge.lean` | Section 4 | Symmetric-difference matching augmentation and Berge's lemma (`isMaxEdgeMatching_iff_no_nontrivial_augmentingPath`). |
| `Papers/arxiv_1907_06733/AlternatingHall.lean` | Section 4 | Alternating-reachability adjacency and counting lemmas on `altReachable`, Hall's marriage theorem (`exists_isMatchingSet_covering_iff_hall`, `exists_isPerfectEdgeMatchingBetween_of_hall`). |
| `Papers/arxiv_1907_06733/MooreGirthFive.lean` | Sections 1 & 4.1 | Girth-5 ($\alpha = 0, \beta = 1, n = d^2 + 1$) and girth-4 ($\alpha = 0, \beta \ge 2$) SRG parameter characterizations, Hoffman–Singleton degree restriction $d \in \{2, 3, 7, 57\}$, uniqueness of $C_5$ ($d = 2$) and the Petersen graph ($d = 3$). |
| `Papers/arxiv_1907_06733/StronglyRegularMatching.lean` | Sections 1 & 4 | SRG core cardinalities, repaired pentagon-set count $|P_{xy}| = n - 2d + \alpha$, maximum-matching curvature formula for regular diameter-$\le 2$ and strongly regular graphs. |
| `Papers/arxiv_1907_06733/StronglyRegularGirth.lean` | Sections 1 & 4.1 | Exact curvature formulas for girth 5 ($\frac{3}{d} - 1$) and girth 4 ($\frac{2}{d}$), classification of nonnegatively curved girth-5 SRGs ($C_5$ and Petersen), conference-graph conjecture equivalence and perfect-matching reduction. |
| `Papers/arxiv_1907_06733/RookGraph.lean` | Sections 1 & 4 (, line 349) | Isomorphism invariance of $\Bbbk$, regular-graph pinching helpers, $4 \times 4$ Rook's graph (`(16, 6, 2, 2)`, $m = 3$, $\Bbbk = 2/3$, $|P_{(0,0),(1,0)}| = 6$). |
| `Papers/arxiv_1907_06733/ShrikhandeGraph.lean` | Sections 1 & 4 | Shrikhande graph (`(16, 6, 2, 2)`, $m = 1$, $\Bbbk = 1/3$), non-isomorphism with Rook's graph, non-existence of a parameter-only girth-3 SRG curvature formula, $K_{3,3}$ girth-4 witness. |
| `PaperLib/Combinatorics/GraphCurvature/ConferenceGraph.lean` | Section 1 | Isomorphism invariance and exclusive-neighborhood matching formula for `SimpleGraph.linLuYauRicci`, `SimpleGraph.ConferenceGraphRicciConjecture`, $C_5$ ($\beta = 1$) sharpness witness, $C_4$ witness. |
| `Papers/arxiv_1907_06733.lean` | Umbrella | Re-exports all paper modules and `ConferenceGraph`. |
