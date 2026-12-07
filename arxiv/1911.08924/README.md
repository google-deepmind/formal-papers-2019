# Geometric Planar Networks on Bichromatic Points (`arXiv:1911.08924`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Sayan Bandyapadhyay, Aritra Banik, Sujoy Bhore, and Martin
Nöllenburg, *"Geometric Planar Networks on Bichromatic Points"* (`arXiv:1911.08924`, DOI
`10.1016/j.tcs.2021.09.035`), proved entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

All 24 formalizable definitions, lemmas, observations, and theorems compiled in
`main.tex` are formalized inside `namespace Papers.arxiv_1911_08924`
and exported via `Papers/arxiv_1911_08924.lean`. Every polynomial-time, quadratic-time, and
linear-time algorithm is modeled explicitly in `Cslib.Algorithms.Lean.TimeM` with proved tick
bounds, and every geometric construction uses genuine `EuclideanSpace ℝ (Fin 2)` embeddings
(`openSemicircle` for 2-page collinear arc drawings and equidistant unit-circle embeddings with
`openSegment ℝ` for Section 5). Five statements in `arXiv:1911.08924` whose literal phrasing admits
small counterexamples are each accompanied by a compiling counterexample theorem under standard Lean
axioms and a sharp repaired theorem (see `## Formalization Notes`).

## Source & Attribution

- **Title**: *Geometric Planar Networks on Bichromatic Points*
- **Author(s)**: Sayan Bandyapadhyay, Aritra Banik, Sujoy Bhore, Martin Nöllenburg
- **Copyright**: Copyright © 2019 Sayan Bandyapadhyay, Aritra Banik, Sujoy Bhore, Martin Nöllenburg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1911.08924 (`arXiv:1911.08924`); DOI: https://doi.org/10.1016/j.tcs.2021.09.035
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Declarations Reused

- **Mathlib**: `EuclideanSpace ℝ (Fin 2)` (`Mathlib.Analysis.InnerProductSpace.PiL2`),
  `openSegment ℝ` (`Mathlib.Analysis.Convex.Segment`), `Real.cos` / `Real.sin` / `Real.pi`
  (`Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`), `SimpleGraph`, `SimpleGraph.IsTree`,
  `SimpleGraph.Walk.IsHamiltonian`, `SimpleGraph.Walk.IsHamiltonianCycle`, and
  `SimpleGraph.Subgraph.IsPerfectMatching`.
- **TauCeti**: `TauCeti.IsPerfectMatching` and `Equiv.Perm.IsNoncrossingMatching`
  (`TauCeti.Combinatorics.ChordDiagram`), bridged 1:1 to `IsBichromaticMatching` and
  `IsHierarchicalMatching`.
- **Cslib**: `Cslib.Algorithms.Lean.TimeM` for certified step-count bounds across all algorithms.
- **CslibFrontier**: `Cslib.Algorithms.Lean.TSP.cycleCost`
  (`CslibFrontier.Algorithms.Lean.TSP.Walk`) for Section 5 tour lengths.

## Module Layout

- `Papers/arxiv_1911_08924.lean`: Root export importing all 12 submodules.
- `Papers/arxiv_1911_08924/Defs.lean`: `CollinearBichromatic`, `openSemicircle`,
  `arcSet_disjoint_iff_not_interleaves`, `IsNonCrossingArcList`, `IsOnePageNonCrossing`, `chunkId`,
  and `walkOfChain`.
- `Papers/arxiv_1911_08924/HierarchicalMatching.lean`: `IsBichromaticMatching`,
  `IsHierarchicalMatching`, `TauCeti` bridges, `uncrossLoopM`, and existence of minimum-weight
  hierarchical matchings.
- `Papers/arxiv_1911_08924/HamiltonianPath.lean`: Section 2.1 `IsNonCrossingHamPath`,
  `edgeLevel`, Lemma 1, Lemma 2, and existence of a 2-page non-crossing Hamiltonian path
  (Theorem 1).
- `Papers/arxiv_1911_08924/LinearHamiltonianPath.lean`: Section 2.2 linear-time `linearHamPathM`,
  Observation 3, repaired same-side non-interleaving property (Observation 5), Theorem 2,
  non-vacuity witness, and counterexamples to the literal pseudocode (Lemma 4) and strict-nesting
  phrasing.
- `Papers/arxiv_1911_08924/SpanningTreeDefs.lean`: Section 3 spanning-tree definitions (Definition 3),
  `totalWeight`, and cut-property lemmas (`isMinBichromaticSpanningTree_of_uniqueCutMin`).
- `Papers/arxiv_1911_08924/SpanningTree.lean`: Section 3.1 `mstCrossingM`, cut-property
  observation (Observation 6), Theorem 3, and non-vacuity witness.
- `Papers/arxiv_1911_08924/NonCrossingSTStructure.lean`: Section 3.2 consecutive-chunk
  observation (Observation 7), weak-nesting repair + strict-nesting counterexample (Observation 8),
  and umbrella decomposition.
- `Papers/arxiv_1911_08924/NonCrossingSTUmbrella.lean`: Section 3.2 `umbrellaOpt`,
  `umbrella_edges_lower_bound`, greedy-umbrella counterexample (Observation 9) + repaired
  recurrence `umbrella_opt_contains_next`, and `prefixOpt`.
- `Papers/arxiv_1911_08924/NonCrossingSpanningTree.lean`: Section 3.2 quadratic-time dynamic
  programming algorithm `ncstDPM`, Theorem 4, and non-vacuity witness.
- `Papers/arxiv_1911_08924/Matching.lean`: Section 4 `matchingSubgraph` bridge to Mathlib's
  `SimpleGraph.Subgraph.IsPerfectMatching` (Definition 4), gap-balance lower bound, linear-time
  stack algorithm `linearMatchingM`, Lemma 10, Theorem 5, and non-vacuity witness.
- `Papers/arxiv_1911_08924/CircleTSPDefs.lean`: Section 5 `ChunkedCircle` unit-circle embedding
  (Definition 5), `IsBichromaticCircleTour` Hamiltonian-cycle bridge, `cycleCost` formula, and
  linear-time even/odd tour constructions (`evenCircleTour_valid_and_cost`,
  `oddCircleTour_valid_and_cost` — Lemmas 11 and 12).
- `Papers/arxiv_1911_08924/CircleTSP.lean`: Section 5 gap-crossing lower bound (Lemma 13),
  geometric disproof of literal non-crossing tours on `n = 2, k = 2`, repaired linear-time
  optimality theorem (Theorem 6), and non-vacuity witness.

## Source-to-Lean Map

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_1911_08924` | Notes |
| :--- | :--- | :--- |
| Definition 1 (§2, L135–137) | `CollinearBichromatic`, `openSemicircle`, `IsNonCrossingArcList`, `IsNonCrossingHamPath` | Exact 2-page semicircle embedding on `y = 0` |
| Definition 2 (§2.1, L162–165) | `IsBichromaticMatching`, `IsHierarchicalMatching` | Bridged to `TauCeti.IsPerfectMatching` and `Equiv.Perm.IsNoncrossingMatching` |
| Lemma 1 (L187–189) | `blockChain_hamiltonian_path` | Full induction over consecutive blocks |
| Lemma 2 (L214–216) | `levelBlock_hamiltonian_path` | Recursive level-`l` block construction |
| Theorem 1 (§2.1, L250–252) | `collinear_exists_noncrossing_hamiltonian_path`, `linearHamPath_theorem`, `uncrossLoopM_spec` | `collinear_exists_noncrossing_hamiltonian_path` proves §2.1 existence unconditionally for balanced `N > 0`, while the polynomial-time clause is strictly subsumed by `linearHamPath_theorem` (and `uncrossLoopM_spec` instruments matching uncrossing) |
| Observation 3 (L285–287) | `linearHamPath_markers_inv` | Loop invariant of repaired 3-pointer `linearHamPathM` |
| Lemma 4 (§2.2, L289–291) | `origLinearHamPath_counterexample_n3`, `skipInactive_alwaysAbove_crosses_n3`, `linearHamPath_theorem` | Disproof of literal pseudocode + repaired linear-time proof (Note 1) |
| Observation 5 (§2.2, L299–301) | `obs_sameSide_nested_counterexample_n2`, `linearHamPath_sameSide_nonInterleaving` | Disproof of literal nesting + repaired non-interleaving statement (Note 2) |
| Theorem 2 (§2.2, L306–308) | `linearHamPath_theorem`, `hamiltonianPath_nonvacuity_witness` | Certified `≤ 3 * N` ticks in `TimeM ℕ` |
| Definition 3 (§3, L320–322) | `IsBichromaticSpanningTree`, `IsMinBichromaticSpanningTree`, `IsNonCrossingSpanningTree`, `IsMinNonCrossingSpanningTree` | Exact 1-page non-crossing and general bichromatic STs |
| Observation 6 (§3.1, L360–362) | `mstCrossing_cut_property` | Every added arc is a minimum-weight bichromatic cut edge |
| Theorem 3 (§3.1, L366–368) | `mstCrossing_optimum_linearTime`, `mstCrossing_nonvacuity_witness` | Generalizes beyond `\|R\| = \|B\|` to any `P.HasBothColors`; `≤ 6 * N` ticks |
| Observation 7 (§3.2, L376–378) | `minBichromaticST_consecutive_chunks`, `minNonCrossingST_consecutive_chunks` | Both crossing and non-crossing minimum STs use adjacent chunks |
| Observation 8 (§3.2, L382–384) | `strict_nesting_counterexample_n3`, `minNonCrossingST_weak_nesting` | Disproof of strict inequality + repaired weak-nesting bound (Note 3) |
| Observation 9 (§3.2, L395–397) | `greedy_umbrella_counterexample`, `umbrella_opt_contains_next` | Disproof of literal greedy choice + repaired lattice DP recurrence (Note 4) |
| Theorem 4 (§3.2, L405–407) | `ncstDP_optimum_quadraticTime`, `ncst_nonvacuity_witness` | Certified `≤ 3 * N ^ 2` ticks in `TimeM ℕ` for any `P.HasBothColors` |
| Definition 4 (§4, L462–464) | `IsNonCrossingMatching`, `IsMinNonCrossingMatching`, `matchingSubgraph_isPerfectMatching` | Bridged to `SimpleGraph.Subgraph.IsPerfectMatching` |
| Lemma 10 (§4, L494–497) | `firstBalanced_opposite_color_and_mem_min_matching` | First balanced prefix endpoints have opposite colors and lie in a min matching |
| Theorem 5 (§4, L537–539) | `linearMatching_optimum_linearTime`, `matching_nonvacuity_witness` | Exact `N` ticks in `TimeM ℕ` via stack algorithm `linearMatchingM` |
| Definition 5 (§5, L550–553) | `ChunkedCircle`, `circleArcDist`, `IsBichromaticCircleTour`, `IsMinBichromaticCircleTour` | Equidistant unit-circle points; bridged to `SimpleGraph.Walk.IsHamiltonianCycle` |
| Lemma 11 (§5, L585–587) | `evenCircleTour_valid_and_cost` | Exact cost `n * (k + 2) + 2 * n / k` (`n(k + 2 + 2/k)`) in `2 * n` ticks |
| Lemma 12 (§5, L616–618) | `oddCircleTour_valid_and_cost` | Exact cost `n * (k + 2) + n / k` (`n(k + 2 + 1/k)`) in `2 * n` ticks |
| Lemma 13 (§5, L633–636) | `circleTour_lower_bound` | Exact gap-crossing lower bound for both even and odd `k` |
| Theorem 6 (§5, L646–648) | `circleTSP_noncrossing_impossible_k2_n2`, `circleTSP_optimum_linearTime`, `circleTSP_nonvacuity_witness` | Disproof of literal non-crossing claim + repaired optimum TS tour theorem (Note 5) |

## Formalization Notes

During formalization of `arXiv:1911.08924` (`main.tex`), five
compiled statements were found not to hold verbatim under the paper's standing assumptions, each
admitting a small repair that preserves the paper's algorithmic results:

1. **Section 2.2 linear-time Hamiltonian path pseudocode (`main.tex:260-274, 289-291`, Lemma 4, `arXiv:1911.08924`)**:
   The literal loop advances `p` to the static right neighbor `p + 1` (without skipping previously
   visited points) and uses a single side-selection rule. On the balanced 6-point instance
   `Papers.arxiv_1911_08924.cexStaticSuccConfig` (`R, B, B, R, R, B`, with standing-hypothesis
   witness `Papers.arxiv_1911_08924.cexStaticSuccConfig_isBalanced`), both the pre-checked and
   end-checked static-successor interpretations fail to produce a valid Hamiltonian path
   (`Papers.arxiv_1911_08924.origLinearHamPath_counterexample_n3`), and on the balanced 6-point
   instance `Papers.arxiv_1911_08924.cexFlipColorConfig` (`B, R, R, B, B, R`), skipping inactive
   points while always drawing the skipped transition above causes the open upper semicircles
   `(1, 4)` and `(3, 5)` to intersect in `EuclideanSpace ℝ (Fin 2)`
   (`Papers.arxiv_1911_08924.skipInactive_alwaysAbove_crosses_n3`). Using a 3-pointer active
   scan with tracked flip-side parity (`Papers.arxiv_1911_08924.linearHamPathM`), we prove the
   repaired linear-time theorem `Papers.arxiv_1911_08924.linearHamPath_theorem` (`≤ 3 * N` ticks)
   together with Observation 3 (`Papers.arxiv_1911_08924.linearHamPath_markers_inv`).

2. **Section 2.2 same-side nesting observation (`main.tex:299-301`, Observation 5, `arXiv:1911.08924`)**:
   The observation states that any two arcs on the same side with `u < u'` must satisfy `v' < v`
   (strict nesting). On the balanced 4-point alternating instance
   `Papers.arxiv_1911_08924.cexAlternating4Config` (`R, B, R, B`), the arcs `(0, 1)` and `(2, 3)`
   drawn above the line are disjoint rather than nested
   (`Papers.arxiv_1911_08924.obs_sameSide_nested_counterexample_n2`). The non-crossing property
   needed for Theorem 2 is that same-side arcs do not interleave (each pair is either
   nested or separated), which is proved for `linearHamPathM` in
   `Papers.arxiv_1911_08924.linearHamPath_sameSide_nonInterleaving`.

3. **Section 3.2 strict nesting observation (`main.tex:382-384`, Observation 8, `arXiv:1911.08924`)**:
   The observation states that for any two arcs `(p₁, q₁)` and `(p₂, q₂)` between consecutive
   chunks `P_i` and `P_{i+1}` in a minimum non-crossing spanning tree, either `p₁ < p₂ < q₂ < q₁`
   or `p₂ < p₁ < q₁ < q₂` (strict inequalities at both endpoints). On the 3-point collinear instance
   `Papers.arxiv_1911_08924.cexStrictNestConfig` (`R(0), B(1), B(2)`), the unique minimum 1-page
   non-crossing spanning tree contains the two distinct arcs `(0, 1)` and `(0, 2)`, which share
   their left endpoint `p₁ = p₂ = 0`
   (`Papers.arxiv_1911_08924.strict_nesting_counterexample_n3`). Weakening the conclusion to
   non-strict nesting `p₁ ≤ p₂ ∧ q₂ ≤ q₁ ∨ p₂ ≤ p₁ ∧ q₁ ≤ q₂` holds for every 1-page non-crossing
   graph between consecutive chunks and is proved in
   `Papers.arxiv_1911_08924.minNonCrossingST_weak_nesting`.

4. **Section 3.2 greedy umbrella observation (`main.tex:395-397`, Observation 9, `arXiv:1911.08924`)**:
   The observation states that any optimum spanning tree containing `(p₀, p_{k+1})` must also
   contain either `(p₀, p_k)` or `(p₁, p_{k+1})`, *whichever has lower weight*. On the balanced
   6-point two-chunk instance `Papers.arxiv_1911_08924.cexGreedyUmbrellaConfig` (`R = {0, 2, 200}`,
   `B = {202, 205, 208}`), the edge `(0, 4)` is strictly shorter than `(1, 5)` (`205 < 206`), yet
   there exists a 1-page non-crossing spanning tree `T_opt` containing `(0, 5)` and `(1, 5)` of
   total weight `429`, while every 1-page non-crossing spanning tree containing `(0, 5)` and
   `(0, 4)` has weight `≥ 623`, so no optimum non-crossing spanning tree contains the shorter edge
   `(0, 4)` (`Papers.arxiv_1911_08924.greedy_umbrella_counterexample`). Dropping the greedy
   edge-weight comparison gives the exact dynamic-programming recurrence proved in
   `Papers.arxiv_1911_08924.umbrella_opt_contains_next` (every 1-page non-crossing spanning tree
   contains `(p₀, p_{k+1})` and either `(p₀, p_k)` or `(p₁, p_{k+1})`, minimizing the full subtree
   cost `umbrellaOpt`), which yields the quadratic-time dynamic programming algorithm
   `Papers.arxiv_1911_08924.ncstDPM` and Theorem 4
   (`Papers.arxiv_1911_08924.ncstDP_optimum_quadraticTime`).

5. **Section 5 "non-crossing" phrasing in the circle TS tour theorem (`main.tex:646-648`, Theorem 6, `arXiv:1911.08924`)**:
   While the Section 5 problem definition (Definition 5, `main.tex:550-553`), tour constructions
   (`main.tex:566-628`), and lower bound Lemma 13 (`main.tex:633-636`) all treat unconstrained
   bichromatic traveling salesman tours (and Figures 10–11 explicitly depict crossing chords), the
   final theorem statement (`main.tex:646-648`) writes *"an optimum non-crossing traveling salesman
   tour"*. On the chunked equidistant unit-circle instance `Papers.arxiv_1911_08924.cexCircleK2N2`
   (`n = 2, k = 2`, with red points `(1, 0), (0, 1)` and blue points `(-1, 0), (0, -1)`), every
   bichromatic Hamiltonian cycle contains both diagonals, whose open straight segments in
   `EuclideanSpace ℝ (Fin 2)` intersect at `(0, 0)`
   (`Papers.arxiv_1911_08924.circleTSP_noncrossing_impossible_k2_n2`). Dropping the spurious
   "non-crossing" qualifier yields the exact linear-time optimality theorem proved in
   `Papers.arxiv_1911_08924.circleTSP_optimum_linearTime` (`2 * C.n` ticks, matching Lemma 13 for
   all `k` both even and odd).
