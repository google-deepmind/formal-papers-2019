# Solving Vertex Cover in Polynomial Time on Hyperbolic Random Graphs

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Solving Vertex Cover in Polynomial Time on Hyperbolic Random Graphs*
- **Author(s)**: Thomas Bläsius, Philipp Fischbeck, Tobias Friedrich, Maximilian Katzmann
- **Copyright**: Copyright (c) 2019 Thomas Bläsius, Philipp Fischbeck, Tobias Friedrich, and Maximilian Katzmann
- **Source**: https://arxiv.org/abs/1904.12503 (`arXiv:1904.12503v3`, updated 2020-02-19)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes `arXiv:1904.12503` in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry` and zero extra axioms. The paper proves that
on hyperbolic random graphs $G$ of size $n$ in the threshold model with power-law parameter
$\alpha \in (1/2, 1)$ (exponent $\beta = 2\alpha + 1 \in (2, 3)$) and average-degree parameter
$\bar{k} > 0$ (disk radius $R = 2 \log(8 n / (\pi \bar{k}))$), applying the vertex-dominance
reduction rule yields a residual graph of pathwidth (and therefore treewidth) $O(\log n)$ with
probability $1 - O(n^{-1})$, enabling exact polynomial-time solution of Vertex Cover with high
probability, and additionally bounds the pathwidth of the bounded-degree induced subgraph
$G_{\le d}$ by $O(d^{2 - 2\alpha} + \log n)$ with probability $1 - O(n^{-1})$.

The formalization integrates directly with `Mathlib`, `Cslib`, and `CslibFrontier` (reusing
`SimpleGraph.RootedTreeDecomposition`, `SimpleGraph.treewidth`, `SimpleGraph.IsVertexCover`,
`SimpleGraph.vertexCoverNum`, `Cslib.Complexity.Graph.vertexCoverNum`,
`Cslib.Algorithms.Lean.TreeDecomposition.mwisFPT`, `Cslib.Complexity.Graph`,
`Cslib.Complexity.VertexCover`, `Cslib.Complexity.FPT`, and deterministic multi-tape Turing
machines `Turing.MultiTapeTM`), together with a self-contained measure-theoretic multiplicative
Chernoff module (`Papers/arxiv_1904_12503/MultiplicativeChernoff.lean`). In particular, the algorithmic half
constructs fixed deterministic multi-tape Turing machines proving
`VertexCover ∈ FPT encVertexCoverInstance (fun x => x.graph.induced.treewidth)` via an executable
polynomial-time Menger vertex-separator routine, Robertson–Seymour constant-factor
tree-decomposition approximation, and exact simulation of `mwisFPT`, then composes them with
polynomial-time tie-broken dominance reduction (`orderedDominantList`, `dominanceResidual`) and
vertex-deletion self-reduction (`minVertexCoverList`) to establish exact polynomial-time
optimization, decision, and minimum-cover construction with probability $1 - O(n^{-1})$.

## Module Structure

- `Papers/arxiv_1904_12503.lean` — Top-level umbrella re-exporting all modules of
  `namespace Papers.arxiv_1904_12503`.
- `Papers/arxiv_1904_12503/MultiplicativeChernoff.lean` — Measure-theoretic upper and lower
  multiplicative Chernoff bounds for finite sums of independent $[0, 1]$-valued random variables
  on arbitrary probability spaces.
- `Papers/arxiv_1904_12503/Defs.lean` — Hyperbolic disk geometry, HRG product probability measure
  `hrgMeasure`, high-probability predicate `HoldsWhp` ($1 - O(n^{-1})$), outer-band circular-arc
  supergraphs, pathwidth and interval width, vertex dominance and `orderedDominantSet`, and
  Theorem 1 (`chernoff_bound`).
- `Papers/arxiv_1904_12503/GraphWidth.lean` — Pathwidth monotonicity, `treewidth_le_pathwidth`,
  equivalence between interval width and pathwidth (`intervalWidth_le_iff_pathwidth_le`),
  circular-arc right-endpoint load bound (`exists_right_endpoint_load_ge`), dominance vertex-cover
  soundness (`orderedDominantSet_vertexCover_sound`), and $K_2$ twin-dominance counterexamples.
- `Papers/arxiv_1904_12503/HyperbolicGeometry.lean` — Hyperbolic law-of-cosines threshold angle
  `maxAngle`, circular-arc supergraph inclusion (Lemma 6, `outerBandGraph_le_outerBandSupergraph`),
  and Lemma 2 (`mem_domArea_iff`, `domination_angle_asymptotic`).
- `Papers/arxiv_1904_12503/HyperbolicMeasure.lean` — Polar integration formulas, radial density
  estimates, Lemma 3 (`domination_probability_asymptotic`), neighborhood measure asymptotics, and
  Lemma 7 (`expected_intersecting_arcs_le`).
- `Papers/arxiv_1904_12503/MeasureHelpers.lean` — Inner-disk cutoff `innerDiskCutoff`, product-space
  conditioning and multiplicative Chernoff / Laplace-tilt tail inequalities, and shallow dominance
  area estimates.
- `Papers/arxiv_1904_12503/DominanceBounds.lean` — Quantitative strict-domination tail bound
  (`strict_domination_near_center_failure_le`), Lemma 4 (`whp_domination_near_center`), Corollary 5
  (`whp_dominance_removes_inner_disk`, `whp_dominance_removes_inner_disk_of_gt_eight_div`,
  `dominance_removes_inner_disk_tendsto_of_gt_four_div`), and threshold sharpness witness
  (`counterexample_union_threshold_four_div`).
- `Papers/arxiv_1904_12503/ProbabilisticBounds.lean` — Theorem 8
  (`intervalWidth_outerBandSupergraph_failure_le`, `whp_intervalWidth_outerBandSupergraph`),
  Bernoulli mean-slack witness (`counterexample_sum_bernoulli_gt_mean`), and Corollary 9
  (`whp_pathwidth_outerBand`, `whp_pathwidth_after_dominance`).
- `Papers/arxiv_1904_12503/BoundedDegreePathwidth.lean` — Section 3.2 bounded-degree pathwidth
  corollary (Corollary 11, `whp_pathwidth_degLeSubgraph_uniform`, `whp_pathwidth_degLeSubgraph`).
- `Papers/arxiv_1904_12503/BalancedSeparator.lean` — Existence of balanced 3-way separators in
  bounded-treewidth graphs (`exists_balanced_three_way_separator`) and executable augmenting-path
  minimum vertex-cut solver (`findSmallSeparator`, `findSmallSeparator_sound`,
  `findSmallSeparator_complete`).
- `Papers/arxiv_1904_12503/SeparatorPolyTime.lean` — Polynomial-time multi-tape Turing-machine
  computability of `findSmallSeparator` (`computableInPolyTime_findSmallSeparator`).
- `Papers/arxiv_1904_12503/GraphComponents.lean` — Executable polynomial-time connected components
  (`graphComponents`), ternary 3-way split enumeration (`incTernary`, `validSplit`), and verified
  raw rooted tree decomposition representation (`RawRTD`, `RawRTD.toRootedTreeDecomposition`).
- `Papers/arxiv_1904_12503/TreeDecompApprox.lean` — Robertson–Seymour single-exponential
  tree-decomposition approximation of width at most $4\,\mathrm{tw}(G) + 4$ (`approxTDStep`,
  `computableInPolyTime_approxTDStep`, `approxTD_terminates`).
- `Papers/arxiv_1904_12503/IterateOption.lean` — Single-machine loop and composition combinators
  (`computableInTimeAndSpace_iterateOption`, `exists_tm_approxTD`) and polynomial-time bag-bitmask
  primitives matching `Cslib.Algorithms.Lean.TreeDecomposition`.
- `Papers/arxiv_1904_12503/TreewidthDP.lean` — Polynomial-time mask-by-mask transition `dpStep`
  simulating `mwisFPT` and single-machine solver `exists_tm_vertexCoverNum_treewidth`.
- `Papers/arxiv_1904_12503/TreewidthAlgorithm.lean` — Executable polynomial-time tie-broken
  dominance reduction (`orderedDominantList`, `dominanceResidual`,
  `dominanceResidual_vertexCover_sound`), FPT memberships (`vertexCover_mem_FPT_treewidth`,
  `vertexCover_mem_FPT_dominance_treewidth`), and self-reduction minimum-cover solver
  (`minVertexCoverList`, `exists_tm_minVertexCover_after_dominance`).
- `Papers/arxiv_1904_12503/MainTheorem.lean` — Canonical HRG-to-`Graph` encoding
  (`hrgToComplexityGraph`), Main Theorem 10 in optimization, decision, and minimum-cover witness
  forms (`vertex_cover_poly_time_whp`, `vertex_cover_decision_poly_time_whp`,
  `vertex_cover_witness_poly_time_whp`), and unconditional non-degenerate witness
  (`joint_nonvacuity_hrg_vertex_cover`).

## Formalization Notes

1. **Simultaneous removal of dominant vertices and tie-breaking (`hyperbolic_vertex_cover_arxiv.tex:388-401`, `420-427`, `571-607`, `812-833`, `arXiv:1904.12503`).**
   When two adjacent vertices share the exact same closed neighborhood (twins, e.g. the two
   vertices of $K_2$), each dominates the other; removing *all* vertices satisfying `IsDominant`
   simultaneously adds both to the cover and yields size $2 > 1 = \mathrm{vc}(K_2)$
   (`Papers.arxiv_1904_12503.counterexample_simultaneous_all_dominant_K2`), and dominance need
   not persist once a twin is removed
   (`Papers.arxiv_1904_12503.counterexample_dominant_not_persistent_K2`). Formalizing one
   parallel dominance pass via `Papers.arxiv_1904_12503.orderedDominantSet` (and executable
   `Papers.arxiv_1904_12503.orderedDominantList`), which removes $u$ whenever $u$ dominates some
   $v$ of strictly smaller degree (or equal degree and smaller vertex index), is cycle-free,
   preserves minimum vertex-cover size identically on every finite graph
   (`Papers.arxiv_1904_12503.orderedDominantSet_vertexCover_sound`,
   `Papers.arxiv_1904_12503.dominanceResidual_vertexCover_sound`), and removes all inner-disk
   vertices with high probability because inner vertices have strictly larger degree than their
   near-boundary dominators (`Papers.arxiv_1904_12503.strict_domination_near_center_failure_le`).

2. **Union-bound threshold in Corollary 5 (`col:dominance-removes-inner-disk`, `hyperbolic_vertex_cover_arxiv.tex:602-607`, `arXiv:1904.12503`).**
   Lemma 4 (`lem:whp-domination-near-center`, `hyperbolic_vertex_cover_arxiv.tex:571-577`) bounds
   the single-vertex non-domination probability for radius at most $R - 2 \log\log(n^c)$ by
   $O(n^{-c\bar{k}/4})$, so a union bound over all $n$ vertices yields failure probability
   $O(n^{1 - c\bar{k}/4})$. For every $c > 4/\bar{k}$, this failure probability converges to $0$
   as $n \to \infty$
   (`Papers.arxiv_1904_12503.dominance_removes_inner_disk_tendsto_of_gt_four_div`), whereas the
   paper's quantitative convention "with high probability" $= 1 - O(n^{-1})$
   (`hyperbolic_vertex_cover_arxiv.tex:349-350`) requires $1 - c\bar{k}/4 \le -1$, i.e.
   $c > 8/\bar{k}$: for $c \in (4/\bar{k}, 8/\bar{k}]$, $n^{1 - c\bar{k}/4}$ is not $O(n^{-1})$
   (`Papers.arxiv_1904_12503.counterexample_union_threshold_four_div`). We prove all three
   companions: existence of $c > 4/\bar{k}$ achieving $1 - O(n^{-1})$
   (`Papers.arxiv_1904_12503.whp_dominance_removes_inner_disk`, matching the quantifier wording
   of Corollary 5), universal $1 - O(n^{-1})$ removal for every $c > 8/\bar{k}$
   (`Papers.arxiv_1904_12503.whp_dominance_removes_inner_disk_of_gt_eight_div`), and universal
   $1 - o(1)$ removal for every $c > 4/\bar{k}$
   (`Papers.arxiv_1904_12503.dominance_removes_inner_disk_tendsto_of_gt_four_div`).

3. **Multiplicative Chernoff slack in Theorem 8 (`thm:maximum-clique-number`, `hyperbolic_vertex_cover_arxiv.tex:735-744`, `768-798`, `arXiv:1904.12503`).**
   In Case 2 ($r_c < R - \frac{1}{1 - \alpha} \log\log(n^c)$), the expected number of arcs
   intersecting a fixed right endpoint has leading term
   $\mu = \frac{4\alpha}{(1 - \alpha)\pi} n e^{-(\alpha - 1/2) R - (1 - \alpha) r_c} (1 - e^{-(1 - \alpha)(R - r_c)})$
   (Lemma 7). Applying Theorem 1 (`thm:chernoff`) to obtain concentration with probability
   $1 - O(n^{-2})$ requires a multiplicative factor $1 + \delta$ ($\delta > 0$) on $\mu$ together
   with an additive $O(\log n)$ term near the Case-1/Case-2 boundary; without multiplicative slack
   above the mean, a sum of independent $\{0, 1\}$-valued variables can exceed $\mu + o(\mu)$ with
   constant probability (`Papers.arxiv_1904_12503.counterexample_sum_bernoulli_gt_mean`). We
   formalize Theorem 8 with arbitrary multiplicative slack $1 + \delta$ ($\delta > 0$) and additive
   $O(\log n)$ term (`Papers.arxiv_1904_12503.whp_intervalWidth_outerBandSupergraph`,
   `Papers.arxiv_1904_12503.intervalWidth_outerBandSupergraph_failure_le`), which yields the exact
   same asymptotic upper bounds in Corollary 9 (`whp_pathwidth_outerBand`), Theorem 10
   (`vertex_cover_poly_time_whp`), and the Section 3.2 bounded-degree pathwidth corollary
   (Corollary 11, `whp_pathwidth_degLeSubgraph`).

## Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|---|---|---|---|---|---|---|
| Defs: HRG model, hyperbolic distance, threshold angle, probability density, whp (`hyperbolic_vertex_cover_arxiv.tex:220-352`) | `PolarPoint`, `angularDist`, `hypDist`, `hypBall`, `InDisk`, `maxAngle`, `hrgRadius`, `hrgRadialDensity`, `hrgDensity`, `hrgPointMeasure`, `hrgMeasure`, `hrgGraph`, `HoldsWhp` | $\alpha \in (1/2, 1)$, $\bar{k} > 0$, $R = 2\log(8n/(\pi\bar{k}))$; identical in Lean | Exact product probability measure on $(\mathrm{Fin}\,n \to \mathrm{PolarPoint})$, threshold graph $\mathrm{dist}(u,v) \le R$, failure probability $O(n^{-1})$ | `Measure.pi`, `SimpleGraph`, `Real.arcosh` | Genuine probability measures (`isProbabilityMeasure_hrgMeasure`), exact law of cosines (`hypDist_le_iff_angularDist_le_maxAngle`) | FAITHFUL |
| Defs: Vertex dominance, pathwidth, interval graphs, interval width (`hyperbolic_vertex_cover_arxiv.tex:305-344`, `388-401`) | `Dominates`, `StrictlyDominates`, `IsDominant`, `orderedDominantSet`, `IsPathDecomposition`, `pathwidth`, `IsIntervalGraph`, `intervalWidth`, `intervalWidth_le_iff_pathwidth_le`, `treewidth_le_pathwidth` | Finite simple graph $G$; identical in Lean | $N[v] \subseteq N[u]$ dominance, path decomposition width $\max \lvert X_i\rvert - 1$, interval clique-size $\mathrm{iw}(G)$, $\mathrm{pw}(G) \le \mathrm{iw}(G) - 1$, $\mathrm{tw}(G) \le \mathrm{pw}(G)$ | `SimpleGraph`, `SimpleGraph.treewidth`, `SimpleGraph.vertexCoverNum` | Exact dominance cover preservation (`Dominates.vertexCoverNum_eq`, `orderedDominantSet_vertexCover_sound`), exact Cygan Thm 7.14 equivalence | FAITHFUL |
| Theorem 1 `thm:chernoff` (`hyperbolic_vertex_cover_arxiv.tex:354-361`) | `Papers.arxiv_1904_12503.measureReal_sum_ge_one_add_mul_le_exp`, `Papers.arxiv_1904_12503.measureReal_sum_ge_mul_eventually_le_rpow`, `Papers.arxiv_1904_12503.chernoff_bound` | Independent $\{0,1\}$ (generalized to $[0,1]$ in `MultiplicativeChernoff`) random variables $X_1,\dots,X_n$, $\mathbb{E}[X] \le f(n) = \Omega(\log n)$, any $c \in \mathbb{R}$; identical in Lean | $\exists c' > 0$ with $\Pr[\sum X_i > c' f(n)] \le n^{-c}$ eventually (plus finite-sample $\exp(-\delta^2 \mu / (2+\delta))$ and lower tail $\exp(-\delta^2 \mu / 2)$) | `ProbabilityTheory.iIndepFun`, `Measure.real` | Exact asymptotic and finite-sample bounds on general probability spaces, zero extra hypotheses | GENERALIZES |
| Lemma 2 `lem:domination-angle` (`hyperbolic_vertex_cover_arxiv.tex:470-477`) | `domArea`, `mem_domArea_iff`, `domination_angle_sufficient`, `domination_angle_asymptotic` | $u, v \in B_O(R)$, $r_v \ge r_u > 0$, $r_u = R - o(R)$ (uniform over $r_u \ge R/2$); identical in Lean | Exact characterization $\Delta\varphi(u,v) \le \theta(r_u, R) - \theta(r_v, R)$ and quantitative $2(e^{-r_u/2} - e^{-r_v/2})(1 \pm O(e^{-R/2}))$ asymptotic | `domArea`, `maxAngle`, `angularDist`, `hypDist` | Both exact iff characterization and uniform relative error proved | FAITHFUL |
| Lemma 3 `lem:domination-probability` (`hyperbolic_vertex_cover_arxiv.tex:524-532`) | `domination_probability_asymptotic` | $\alpha > 1/2$, $u \in B_O(R)$ with $r_u \ge R/2$; identical in Lean | $\lvert \mu(D(u)) - \frac{2}{\pi} e^{-r_u/2}(1 - e^{-\alpha(R - r_u)})\rvert \le C e^{-R/2}$ uniformly | `hrgPointMeasure`, `domArea` | Exact leading constant $2/\pi$, explicit $O(e^{-R/2})$ error term | FAITHFUL |
| Lemma 4 `lem:whp-domination-near-center` (`hyperbolic_vertex_cover_arxiv.tex:571-577`) | `whp_domination_near_center`, `strict_domination_near_center_failure_le` | HRG with $\alpha \in (1/2, 1)$, $\bar{k} > 0$, $c > 0$, vertex $u$ with $r_u \le R - 2\log\log(n^c)$; identical in Lean | Single-vertex dominance probability $1 - O(n^{-c\bar{k}/4})$ | `hrgMeasure`, `hrgGraph`, `Dominates`, `innerDiskCutoff` | Exact exponent $-c\bar{k}/4$, conditioning over all $u \in B_O(\rho)$ | FAITHFUL |
| Corollary 5 `col:dominance-removes-inner-disk` (`hyperbolic_vertex_cover_arxiv.tex:602-607`) | `whp_dominance_removes_inner_disk`, `whp_dominance_removes_inner_disk_of_gt_eight_div`, `dominance_removes_inner_disk_tendsto_of_gt_four_div`, `counterexample_union_threshold_four_div`, `counterexample_simultaneous_all_dominant_K2` | HRG with $\alpha \in (1/2, 1)$, $\bar{k} > 0$; existential $c > 4/\bar{k}$ (and universal $c > 8/\bar{k}$ for $1 - O(n^{-1})$, universal $c > 4/\bar{k}$ for $1 - o(1)$) | All vertices with $r_u \le R - 2\log\log(n^c)$ removed simultaneously by `orderedDominantSet` with probability $1 - O(n^{-1})$ (resp. $1 - o(1)$) | `HoldsWhp`, `orderedDominantSet`, `innerDiskCutoff` | Sharp threshold & tie-breaking repaired with counterexamples in Notes 1–2 | SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes) |
| Lemma 6: Circular-arc supergraph inclusion (`hyperbolic_vertex_cover_arxiv.tex:649-652`) | `vertexArc`, `circularArcSupergraph`, `outerBandGraph`, `outerBandSupergraph`, `hrgGraph_le_circularArcSupergraph`, `outerBandGraph_le_outerBandSupergraph`, `exists_right_endpoint_load_ge` | HRG vertices in $B_O(R)$, cutoff $r_c$; identical in Lean | $G \setminus B_O(r_c) \subseteq A(r_c)$ and interval width bounded by twice the maximum right-endpoint arc load | `maxAngle`, `angularDist`, `intervalWidth` | Exact angular half-width $\theta(r_v, r_v)$ and antipodal wrap-around splitting | FAITHFUL |
| Lemma 7 `lem:expected-intersecting-arcs` (`hyperbolic_vertex_cover_arxiv.tex:689-696`) | `intersectingArcsArea`, `expected_intersecting_arcs_le` | HRG with $\alpha \in (1/2, 1)$, cutoff $r_c \in [0, R]$, fixed angle $\varphi \in [0, 2\pi]$; identical in Lean | Expected intersecting outer-band arcs $\le \frac{4\alpha}{(1-\alpha)\pi} n e^{-(\alpha - 1/2)R - (1 - \alpha)r_c}(1 - e^{-(1-\alpha)(R - r_c)} + O(e^{-(2r_c - R)} + e^{-\alpha R}))$ | `hrgPointMeasure`, `intersectingArcsArea` | Exact constant $\frac{4\alpha}{(1-\alpha)\pi}$ and uniform error over all $r_c \in [R/2, R]$ | FAITHFUL |
| Theorem 8 `thm:maximum-clique-number` (`hyperbolic_vertex_cover_arxiv.tex:735-744`) | `whp_intervalWidth_outerBandSupergraph`, `intervalWidth_outerBandSupergraph_failure_le`, `counterexample_sum_bernoulli_gt_mean` | HRG with $\alpha \in (1/2, 1)$, $\bar{k} > 0$, cutoff $r_c(n) \in [R/2, R]$, any $\delta > 0$ | $\mathrm{iw}(A(r_c)) \le C\log n$ in Case 1 and $\le 2(1+\delta)\frac{4\alpha}{(1-\alpha)\pi} n e^{-(\alpha - 1/2)R - (1-\alpha)r_c}(1 - e^{-(1-\alpha)(R - r_c)} + \mathrm{err}) + C\log n$ in Case 2 with probability $1 - O(n^{-2})$ (hence $1 - O(n^{-1})$) | `intervalWidth`, `outerBandSupergraph`, `HoldsWhp` | Both cases proved with $O(n^{-2})$ tail; multiplicative slack $(1+\delta)$ documented in Note 3 | SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes) |
| Corollary 9 `col:pathwidth` (`hyperbolic_vertex_cover_arxiv.tex:801-806`, `820-829`) | `whp_pathwidth_outerBand`, `whp_pathwidth_after_dominance` | HRG with $\alpha \in (1/2, 1)$, $\bar{k} > 0$, $c > 0$, $r_c = R - 2\log\log(n^c)$; identical in Lean | $\mathrm{pw}(G \setminus B_O(r_c)) = O(\log n)$ whp and post-dominance residual graph has $\mathrm{pw}(G') = O(\log n)$ whp | `pathwidth`, `outerBandGraph`, `orderedDominantSet`, `HoldsWhp` | Exact $1 - O(n^{-1})$ bound, direct derivation from Corollary 5 and Theorem 8 | FAITHFUL |
| FPT Vertex Cover on bounded treewidth (`hyperbolic_vertex_cover_arxiv.tex:824-833`) | `exists_balanced_three_way_separator`, `findSmallSeparator`, `computableInPolyTime_findSmallSeparator`, `approxTD_terminates`, `exists_tm_approxTD`, `exists_tm_vertexCoverNum_treewidth`, `vertexCover_mem_FPT_treewidth`, `vertexCover_mem_FPT_dominance_treewidth`, `exists_tm_minVertexCover_after_dominance` | Arbitrary finite graph $G : \mathrm{Cslib.Complexity.Graph}$ | Single-exponential $2^{O(\mathrm{tw})} \cdot \mathrm{poly}(\lvert G\rvert)$ multi-tape Turing machines for exact `vertexCoverNum`, `VertexCover` decision (`FPT` membership), and minimum vertex-cover construction | `Turing.MultiTapeTM`, `Cslib.Complexity.FPT`, `Cslib.Complexity.VertexCover`, `SimpleGraph.treewidth`, `mwisFPT` | Fully constructive Menger + Robertson–Seymour $4\mathrm{tw}+4$ approximation + `mwisFPT` DP + dominance reduction, zero axioms | FAITHFUL |
| Theorem 10 `thm:vertex-cover-poly` (`hyperbolic_vertex_cover_arxiv.tex:411-416`, `812-833`) | `hrgToComplexityGraph`, `vertex_cover_poly_time_whp`, `vertex_cover_decision_poly_time_whp`, `vertex_cover_witness_poly_time_whp`, `joint_nonvacuity_hrg_vertex_cover` | HRG with $\alpha \in (1/2, 1)$, $\bar{k} > 0$; identical in Lean | Fixed deterministic `Turing.MultiTapeTM`s (exact on all graphs) compute `vertexCoverNum`, decide `VertexCover` uniformly for all $b \le n$, and output a minimum vertex cover in time and space $\le C(n+1)^D$ with probability $1 - O(n^{-1})$ | `Turing.MultiTapeTM.ComputesInTimeAndSpace`, `Cslib.Complexity.VertexCover`, `SimpleGraph.vertexCoverNum`, `HoldsWhp` | Uniform single-machine statements + unconditional joint non-vacuity witness | FAITHFUL |
| Section 3.2 Corollary (Corollary 11): Bounded-degree subgraph pathwidth (`hyperbolic_vertex_cover_arxiv.tex:843-891`) | `degLeSubgraph`, `whp_pathwidth_degLeSubgraph_uniform`, `whp_pathwidth_degLeSubgraph` | HRG with $\alpha \in (1/2, 1)$, $\bar{k} > 0$, degree threshold $0 \le d \le \sqrt{n}$; identical in Lean | $\mathrm{pw}(G_{\le d}) \le C(d^{2 - 2\alpha} + \log n)$ simultaneously for all $d \in [0, \sqrt{n}]$ with probability $1 - O(n^{-1})$ | `degLeSubgraph`, `pathwidth`, `HoldsWhp` | Uniform dyadic grid over all $d \in [0, \sqrt{n}]$, strengthens fixed-$d$ statement | GENERALIZES |
