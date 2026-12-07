# Labelings vs. Embeddings: On Distributed Representations of Distances (`arXiv:1907.06857`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all 12 compiled mathematical claims in:

> Arnold Filtser, Lee-Ad Gottlieb, and Robert Krauthgamer,
> *"Labelings vs. Embeddings: On Distributed Representations of Distances"*,
> `arXiv:1907.06857` (2019).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`, zero `admit`, and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Labelings vs. Embeddings: On Distributed Representations of Distances*
- **Author(s)**: Arnold Filtser, Lee-Ad Gottlieb, Robert Krauthgamer
- **Copyright**: Copyright © 2019 Arnold Filtser, Lee-Ad Gottlieb, Robert Krauthgamer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1907.06857 (`arXiv:1907.06857`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

Every compiled theorem, lemma, claim, and corollary in `main.tex` is
formalized under `namespace Papers.arxiv_1907_06857`:

| Source claim (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Theorem 2.1 (`thm:GeneralGraphPriorirtyLabeling`, L616) | `thm_general_graph_priority_labeling_ub`, `thm_general_graph_priority_labeling_exact_lb`, `thm_general_graph_priority_labeling_distortion_lt_three_lb` | `GeneralLabeling` |
| Theorem 2.2 (`thm:GeneralGraphPriorityEmbedding`, L645) | `thm_general_graph_priority_embedding` | `GeneralNoPriority` |
| Claim 2.3 (`clm:GeneralNoPriority`, L681) | `clm_general_no_priority` | `GeneralNoPriority` |
| Theorem 2.4 (`thm:GeneralGraphPriorirtyDistortionEmbedding`, L730) | `thm_general_graph_priority_distortion_embedding` | `GeneralTradeoff` |
| Corollary 2.5 (`cor:GeneralGraphPriorirtyDistortionEmbedding`, L786) | `cor_general_graph_priority_distortion_embedding_log`, `cor_general_graph_priority_distortion_embedding_loglog` | `GeneralTradeoff` |
| Theorem 3.1 (`thm:L2toLinftyPriorUB`, L806) | `thm_lp_labeling_ub`, `thm_lp_labeling_ub_all_eps`, `thm_lp_priority_labeling_ub`, `thm_lp_priority_labeling_ub_all_eps` | `LpUpperBound` |
| Theorem 3.2 (`thm:LBL2toLinfty`, L838) | `thm_lb_lp_to_linfty` | `LpIsometry` |
| Theorem 3.3 (`thm:L2toLinftyPriorLB`, L859) | `thm_lp_to_linfty_priority_lb`, `thm_lp_to_linfty_priority_lb_seq` | `LpLowerBound` |
| Lemma 4.1 (`lem:terminalTree`, L938) | `lem_terminal_tree` | `Trees` |
| Theorem 4.2 (`thm:TreePriorLinfty`, L1090) | `thm_tree_priority_linfty`, `thm_tree_priority_linfty_seq` | `Trees` |
| Theorem 5.1 (`thm:PlanarEmbeddingLB`, L1138) | `thm_planar_embedding_lb_dim`, `thm_planar_embedding_no_priority`, `thm_planar_embedding_no_priority_fin` | `PlanarCycle` |
| Theorem 5.2 (`thm:PlanarPrioritzedLB`, L1160) | `thm_planar_prioritized_lb_sum`, `thm_planar_prioritized_lb`, `thm_planar_prioritized_lb_not_little_o` | `PlanarGraphs` |

## Module Structure

- `Papers/arxiv_1907_06857.lean` — root umbrella module exporting the full formalization.
- `Defs.lean` — canonical definitions (`LinfSpace`, `LpSpace`, `LinfSeq`, `WordLabeling`,
  `BitLabeling`, `HasDistortion`, `HasContractiveDistortion`, `IsMetricIsometry`,
  `HasPrioritizedDim`, `HasPrioritizedDimLp`, `HasPrioritizedContractiveDistortion`, `chiBeta`),
  sequence/finite-dimensional `ℓ_∞` transfer lemmas, 4-point real-line separation, and bit-label
  tuple counting bounds.
- `GeneralLabeling.lean` — Theorem 2.1 (exact prioritized word labeling with oblivious decoder
  `generalExactDecode`, $\Omega(n \log n)$-bit exact lower bound, and $\Omega(n)$-bit distortion
  $< 3$ lower bound) and `simpleGraphMetricSpace`.
- `GeneralNoPriority.lean` — Theorem 2.2 and Claim 2.3 (counting existence of good bipartite
  graphs, Matoušek's distortion-$< 3$ $\ell_\infty$ dimension lower bound, $O(\log n)$-coordinate
  satisfaction of distance-$1$ and distance-$2$ pairs, and impossibility of prioritized dimension
  at distortion $< 3/2$).
- `GeneralTradeoff.lean` — Theorem 2.4 and Corollary 2.5 (prioritized contractive distortion vs.
  prioritized dimension trade-offs for general finite metric spaces).
- `LpSnowflake.lean`, `GordonMinMax.lean`, `TerminalJLGaussian.lean`, `TerminalJL.lean`,
  `LpUpperBound.lean` — Theorem 3.1 (exact finite $\ell_p \hookrightarrow L_2^2$ snowflake
  embedding for $p \in [1, 2]$, finite-set Gordon min-max comparison inequality, Gaussian tail
  bounds, Narayanan–Nelson terminal Johnson–Lindenstrauss lemma, and $(1 + \varepsilon)$-distortion
  standard and prioritized word labelings with oblivious decoders `lpSqDistDecode` and
  `lpPriorityDecode`).
- `LpIsometry.lean` — exact finite $\ell_2^d \hookrightarrow \ell_p^M$ isometry for all
  $p \in [1, \infty]$ and Theorem 3.2.
- `LpSphereCover.lean`, `LpLowerBound.lean` — spherical cap volume bounds, symmetric sphere nets,
  greedy cap covers, isodiametric active-coordinate lower bound, and Theorem 3.3 for all
  $\varepsilon \in (0, 1)$ and all $p \in [1, \infty]$.
- `TreeFold.lean`, `TreeFoldTwo.lean`, `Trees.lean` — unique tree paths, 1-median balanced
  $2/3$-separators, root gluing, two-terminal folding onto strictly positive-weight spine trees,
  Lemma 4.1, and Theorem 4.2.
- `PlanarCycle.lean` — parabola straight-line topological planarity of `SimpleGraph.cycleGraph`,
  exact modular cycle distances, and Theorem 5.1.
- `PlanarGrid.lean`, `PlanarGraphs.lean` — unweighted connected topologically planar subdivided
  grid family `planarGridGraphOfMatrix`, explicit straight-line planar drawing, exact outer-face
  distances via box potential and global $\ell_1$ escape bounds, and Theorem 5.2.
- `Witnesses.lean` — unconditional non-degenerate intended-domain joint-hypothesis and sharpness
  witnesses.

## Upstream Libraries Reused

- **Mathlib**: `PiLp`, `lp`, `MetricSpace`, `SimpleGraph`, `SimpleGraph.IsTree`,
  `SimpleGraph.cycleGraph`, `Path.segment`, `MeasureTheory`, `ProbabilityTheory.gaussianReal`,
  `Analysis.InnerProductSpace.PiL2`.
- **TauCeti**: `TauCeti.MeasureTheory.Measure.Lebesgue.Isodiametric` (Euclidean isodiametric
  inequality in `LpLowerBound.lean`).
- **CslibFrontier**: `CslibFrontier.Probability.JohnsonLindenstrauss` (`LpUpperBound.lean`),
  `CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic` (`WeightedGraph`,
  `vertexDist`, `walkLength` in `TreeFold.lean`, `TreeFoldTwo.lean`, `Trees.lean`).
- **PaperLib**: `PaperLib.Topology.JordanCurve.PlanarGraph.Basic` (`SimpleGraph.IsPlanarDrawing`,
  `SimpleGraph.IsTopologicallyPlanar`, `IsPlanarDrawing.of_unsymmetrized`,
  `IsTopologicallyPlanar.mono` in `PlanarCycle.lean` and `PlanarGrid.lean`).

## Proof Architecture Notes

- **Theorem 3.3 (`LpLowerBound.lean`)**: Proved uniformly for all $\varepsilon \in (0, 1)$ and
  all $p \in [1, \infty]$ via the analytic exponent gap
  $\frac{1}{6\varepsilon} \log(1 + \varepsilon) < -\frac{1}{2} \log(1 - (1 + \varepsilon)^{-2})$,
  symmetric spherical cap covers (`LpSphereCover.lean`), finite McShane extensions, `TauCeti`'s
  Euclidean isodiametric inequality, and exact finite $\ell_2 \hookrightarrow \ell_p$ isometries
  (`LpIsometry.lean`), yielding an explicit lower bound $\beta(j) > j^{1 / (6\varepsilon)}$ across
  the full range $\varepsilon \in (0, 1)$.
- **Lemma 4.1 (`TreeFold.lean`, `TreeFoldTwo.lean`, `Trees.lean`)**: All intermediate and output
  trees maintain strictly positive edge weights without zero-weight dummy edges: `exists_balanced_split`
  handles the case where the balanced separator vertex lies in the terminal set $K$ directly, and
  `lem_terminal_tree_two` folds the unique path between two terminals onto a strictly positive-weight
  spine whose vertices record the sorted distinct values of $|\sigma(u)|$ together with $0$.
- **Theorem 5.2 (`PlanarGrid.lean`, `PlanarGraphs.lean`)**: Self-contained proof using an explicit
  subdivided $(n + 1) \times (n + 1)$ planar grid family of $2^{n^2}$ unweighted connected
  topologically planar graphs whose outer-face distances uniquely encode any $n \times n$ Boolean
  matrix, establishing the concrete linear lower bound
  $\forall c < \frac{1}{2},\; \forall N_0,\; \exists j \ge N_0,\; c j < \beta(j)$ and the
  impossibility of $o(j)$ prioritized bit-label size.
