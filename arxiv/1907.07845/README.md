# Linear-semiorders and their incomparability graphs (`arXiv:1907.07845v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Asahi Takaoka, *"Linear-semiorders and their incomparability graphs"*
(`arXiv:1907.07845v2`), completed under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) in `Papers.arxiv_1907_07845`.

## Formalization Notes

The notes below record verified statement discrepancies between the compiled LaTeX source of Asahi
Takaoka, *"Linear-semiorders and their incomparability graphs"* (`arXiv:1907.07845v2`,
`{draft.tex,main.tex,figs/...}`) and the Lean 4 formalization,
together with compiling counterexamples on genuine poset carriers and amended theorems.

### 1. Lemma 10 (, `main.tex:798–803`, `figs/algo2.tex:50`)

- **Compiled source statement (`arXiv:1907.07845v2`, `main.tex:798–803`)**:
  > *Lemma 10.* We can compute in $O(n \bar{m})$ time an orientation $F$ of $E_o$ such that
  > $P + F$ contains no forbidden configurations for $\mathbf{2+2}$, $\mathbf{3+1}$, or
  > $\mathbf{2+1}$.

  In `figs/algo2.tex:50`, Algorithm 2 writes `find a satisfying truth assignment \tau of \varphi;`
  without an explicit return or precondition in the compiled text when the 2-CNF formula
  $\varphi$ is unsatisfiable.
- **Note**: As stated, Lemma 10 omits the satisfiability precondition that such an
  orientation $F$ of $E_o$ exists (equivalently, that $\varphi$ is satisfiable, or that $P$ is a
  linear-semiorder). Without that hypothesis, no orientation $F$ of $E_o$ avoiding forbidden
  $\mathbf{2+2}$, $\mathbf{3+1}$, and $\mathbf{2+1}$ exists for general finite partial orders $P$
  (even for finite interval orders). Theorem 5 (,
  `main.tex:652–659`; proof at `main.tex:2560–2565`) combines Theorem 18 with Algorithm 2 to obtain an equivalence
  between `IsLinearSemiorder P` and satisfiability of $\varphi$, so Theorem 5 and its Section 5–6
  corollaries hold once Lemma 10 is formulated as soundness plus an existence equivalence.
- **Compiling Lean counterexample (`Papers/arxiv_1907_07845/OrderSeparations.lean`)**:
  - `orderPI : Digraph (Fin 10)` (`isStrictPartialOrder_orderPI`, `isIntervalOrder_orderPI`,
    `order_isIntervalOrder_orderPI`, `not_isLinearSemiorder_orderPI`) is the 10-element finite
    interval order from Example 32 (`figs/P_I/{order,representation}.tex`).
  - `algoTwoOrientation_orderPI_eq_none` proves `algoTwoOrientation orderPI = none` and
    `not_exists_edgeSetEo_orientation_no_forbidden_orderPI` directly proves that no orientation
    $F$ of `edgeSetEo orderPI` avoids forbidden $\mathbf{2+2}$, $\mathbf{3+1}$, and
    $\mathbf{2+1}$: any orientation avoiding forbidden $\mathbf{3+1}$ and $\mathbf{2+1}$ forces a
    9-step parity contradiction on the pair $\{c_1, c_2\} = \{8, 9\}$.
- **Amended statement (`Papers/arxiv_1907_07845/RecognitionSetup.lean`)**:
  - `algoTwoOrientation_sound`: whenever `algoTwoOrientation P = some F`, $F$ is an orientation
    of `edgeSetEo P` such that $P + F$ avoids forbidden $\mathbf{2+2}$, $\mathbf{3+1}$, and
    $\mathbf{2+1}$.
  - `algoTwoOrientation_isSome_iff`: `(algoTwoOrientation P).isSome` holds if and only if there
    exists an orientation $F$ of `edgeSetEo P` avoiding forbidden $\mathbf{2+2}$, $\mathbf{3+1}$,
    and $\mathbf{2+1}$.

### 2. Algorithm 3 (, `figs/algo3.tex:21`)

- **Compiled source statement (`arXiv:1907.07845v2`, `figs/algo3.tex:19–27`)**: Phase 2 of
  Algorithm 3 searches for skewed obstructions with base `(u, v) ∈ P` via:
  - Line 21: `for each pair (v_4, v_3), (v_5, v_2) \in F do`
  - Line 22: `if (v, v_2), (v_4, v_5) \in P and (v_3, v_2), (v_5, v_3), (u, v_5) \in F then`
  - Line 23: `B_{(u, v)} \gets B_{(u, v)} + {(v_4, v_3), (v_5, v_3)}`
- **Note**: Line 21 tests $(v_5, v_2) \in F$ rather than $(v_2, v_5) \in F$. However, by
  Proposition 15 (, `main.tex:1063–1067`), every skewed
  obstruction $(u, v, v_2, v_3, v_4, v_5)$ when $P + F$ avoids forbidden $\mathbf{2+2}$,
  $\mathbf{3+1}$, and $\mathbf{2+1}$ forces $(v_2, v_5) \in F$. Since $F$ is an orientation of
  $E_o$ (and therefore asymmetric), $(v_5, v_2)$ and $(v_2, v_5)$ cannot simultaneously lie in
  $F$. Consequently, the literal inner loop never matches any skewed obstruction, sets
  $B_{(u, v)} = \emptyset$ for all $(u, v) \in P$, and leaves skewed obstructions and directed
  cycles untouched.
- **Compiling Lean counterexample
  (`Papers/arxiv_1907_07845/SkewedRemoval.lean`, `Papers/arxiv_1907_07845/VertexOrdering.lean`)**:
  - `algo3LiteralSkewFinset_eq_empty` (`SkewedRemoval.lean`) proves `algo3LiteralSkewFinset P F u v = ∅`
    under the standing hypotheses of Lemma 17 whenever `(u, v) ∈ P`.
  - `algo3LiteralRemoveObstructions_eq_self` (`VertexOrdering.lean`) proves that the full literal
    two-phase procedure `algo3LiteralRemoveObstructions P F` returns `F` unchanged whenever $P$ and
    $F$ satisfy Lemma 17's preconditions and contain no regular obstructions.
  - `(skewObstructionPoset, skewObstructionOrient)` on `Fin 7` (`isLinearSemiorder_skewObstructionPoset`,
    `isEdgeSetOrientation_skewObstructionOrient`, `skewObstruction_avoids_forbidden_and_regular`,
    `isSkewedObstruction_skewObstruction`) is a valid 7-element linear-semiorder equipped with a
    valid orientation of `edgeSetEo skewObstructionPoset` avoiding all forbidden $\mathbf{2+2}$,
    $\mathbf{3+1}$, and $\mathbf{2+1}$ configurations and regular obstructions, yet containing the
    skewed obstruction `(0, 1, 2, 3, 4, 5)`. `algo3LiteralRemoveObstructions_skewObstruction`
    proves that `algo3LiteralRemoveObstructions` preserves this skewed obstruction and leaves the
    directed cycle `0 → 5 → 3 → 0` in `P ⊔ F'`.
- **Amended statement
  (`Papers/arxiv_1907_07845/SkewedRemoval.lean`, `Papers/arxiv_1907_07845/VertexOrdering.lean`)**:
  - Replacing $(v_5, v_2) \in F$ with $(v_2, v_5) \in F$ in `algo3SkewFinset` / `algo3SkewEdges`
    and `algo3RemoveObstructions` makes Phase 2 coincide exactly with `skewFrontDigraph P F u v`
    (`algo3SkewEdges_eq`), yields Lemma 17 (`algo3RemoveObstructions_spec`), and eliminates all
    obstructions and cycles on the counterexample (`algo3RemoveObstructions_skewObstruction`).

## Source & Attribution

- **Title**: *Linear-semiorders and their incomparability graphs*
- **Author(s)**: Asahi Takaoka
- **Copyright**: Copyright © 2019 Asahi Takaoka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1907.07845 (`arXiv:1907.07845v2`); arXiv cs.DM (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundational Notes

- **Scope**: Formalizes all compiled mathematical definitions, propositions, lemmas, theorems,
  claims, algorithms, and worked figure examples in Sections 1–6 of `arXiv:1907.07845v2` under
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no
  custom axioms.
- **Canonical carriers**: Built directly over `Digraph`, `Digraph.IsAcyclic`,
  `SimpleGraph.TransitiveOrientation`, `SimpleGraph.IsComparabilityGraph`,
  `SimpleGraph.IsVertexOrdering`, and `Order.IsIntervalOrder` / `Order.IsTwoPlusTwoFree`.
- **Algorithms & complexity bounds**: Runtime bounds (`O(n^3)` semiorder synthesis in Lemma 4,
  `O(n m̄)` 2-SAT recognition in Proposition 1, Lemma 10, Theorem 5, and Corollary 20,
  `O(m m̄^2)` obstruction elimination in Lemma 17 and Theorem 5, and `O(m^2 m̄)` vertex ordering
  in Corollary 31) are paired with exact finitary size, clause-count, and edge-count bounds
  (`card_nonEdge_vertex_pairs`, `length_buildTwoSatFormula_le`,
  `card_pArcs_eq_comparabilityGraph_edgeFinset`, `card_fArcs_le_incompEdgeFinset`,
  `card_compl_compl_edgeFinset`, `card_edges_compl_transitive`, `charThreshold_le`) rather than a
  machine-model step clock. Among the algorithm definitions, `computeEo`, `buildTwoSatFormula`,
  `solveTwoSat`, `algoTwoOrientation`, `algo3RemoveRegularOn`, and `algo3RemoveSkewedOn` are
  computable, whereas `obtainTransitiveOrientation` (modeling external `[MS99-DM]` modular
  decomposition via `Classical.choice`), `computeRuleFulfillingLinearExtension` and
  `computeLinearSemiorderVertexOrdering` (extracting topological sorts via `Classical.choose`),
  `algo3RemoveObstructions` (`Finset.toList` / `Classical.decRel`), and `ℝ`-valued
  `charIntervalRepr` are `noncomputable`.
- **Statement discrepancies & source typography**: Two compiled statement discrepancies—the omitted
  satisfiability hypothesis in Lemma 10 (`lemma:recognition:2`) and the $(v_5, v_2) \in F$ typo
  in Phase 2 of Algorithm 3 (`algo:lemma4`, `figs/algo3.tex:21`)—are proved via explicit
  counterexamples and repaired in the formalization; see `## Formalization Notes`. Minor
  typographical slips that do not affect proofs (the repeated `(v_2, v_1) \in F` in place of
  `(v_2, v_0) \in F` in the prose statement of Proposition 14, and vertex label `x` in place of
  `w` in `figs/forbidden/cpc.tex`) are noted in module docstrings and normalized to the proof and
  companion diagrams.

## Module Inventory & Source Mapping

Umbrella entry point: [Papers/arxiv_1907_07845.lean](Papers/arxiv_1907_07845/).

| Source Section / Item | Module | Key Lean Declarations |
|:--- |:--- |:--- |
| Secs. 1–2, Unit/Proper Semiorders, Prop. 1, Props. 8–9 (helper forms) | [Defs.lean](Papers/arxiv_1907_07845/Defs.lean) | `IsStrictPartialOrder`, `IntervalRepr`, `IsSemiorder`, `isSemiorder_iff_hasProperIntervalRepr`, `IsLinearSemiorder`, `TriangleRepr`, `comparabilityGraph`, `incomparabilityGraph`, `IsQuasiTransitiveOrientation`, `obtainTransitiveOrientation`, `IsTwoPlusTwo`, `IsThreePlusOne`, `IsTwoPlusOne` |
| Sec. 3: Lemma 3, Lemma 4 (Claims 1–3), Theorem 2, Figs. `chevron` & `S` | [Characterization.lean](Papers/arxiv_1907_07845/Characterization.lean) | `isLinearExtension_and_rules_of_inf_eq`, `charQ`, `charQ_isAcyclic`, `charThreshold`, `charIntervalRepr`, `exists_isSemiorder_inf_eq_of_fulfillsRules`, `isLinearSemiorder_iff_exists_isLinearExtension_and_rules`, `chevronOrder`, `chevronSRepr` |
| Sec. 4 Part 1: Props. 6, 8, 9, 11, 12, Lemma 7, Claims `2-1`–`2-*`, Algos. 1–2, amended Lemma 10 | [RecognitionSetup.lean](Papers/arxiv_1907_07845/RecognitionSetup.lean) | `edgeSetEo`, `isLinearSemiorder_iff_exists_isEdgeSetOrientation_edgeSetEo`, `computeEo`, `coe_computeEo`, `solveTwoSat`, `buildTwoSatFormula`, `algoTwoOrientation`, `algoTwoOrientation_sound`, `algoTwoOrientation_isSome_iff` |
| Sec. 4 Part 2a: Obstructions, Props. 14–16, Claims `3-1`–`3-2` | [ObstructionBasics.lean](Papers/arxiv_1907_07845/ObstructionBasics.lean) | `IsRegularObstruction`, `IsSkewedObstruction`, `HasObstruction`, `IsRegularObstruction.nodup`, `IsRegularObstruction.extra_edges`, `IsSkewedObstruction.nodup`, `IsSkewedObstruction.extra_edges`, `IsAlternatingCycle`, `not_isAlternatingCycle_two` |
| Sec. 4 Part 2a: Critical Edges, Claims `3-3`–`3-5`, Lemma 13 | [AcyclicityObstructions.lean](Papers/arxiv_1907_07845/AcyclicityObstructions.lean) | `IsType1Critical`, `IsType2Critical`, `IsType3Critical`, `IsCriticalEdge`, `IsClosedCriticalWalk`, `hasRegularObstruction_of_consecutive_critical_cases_3_4`, `hasSkewedObstruction_of_consecutive_critical_cases_3_4`, `exists_isClosedCriticalWalk_of_not_isAcyclic`, `not_isCriticalEdge_of_shortest_closedCriticalWalk`, `isAcyclic_sup_iff_not_hasObstruction` |
| Sec. 4 Part 2b: Claims `Lemma4:A:*`, Phase 1 of Algo. 3 | [RegularRemoval.lean](Papers/arxiv_1907_07845/RegularRemoval.lean) | `IsRegularFront`, `IsSkewedFront`, `reverseArcSet`, `regFrontDigraph`, `regStep`, `algo3RegEdges_eq`, `algo3RemoveRegular`, `algo3RemoveRegular_spec` |
| Sec. 4 Part 2b: Claims `Lemma4:B:*`, repaired Algo. 3, Lemma 17 | [SkewedRemoval.lean](Papers/arxiv_1907_07845/SkewedRemoval.lean) | `skewFrontDigraph`, `skewStep`, `algo3SkewEdges_eq`, `algo3RemoveSkewed_spec`, `algo3RemoveObstructions`, `algo3RemoveObstructions_spec`, `algo3LiteralRemoveObstructions`, `algo3LiteralSkewFinset_eq_empty` |
| Sec. 5 Part 1: Autonomous Reversal & Theorem 21 (Gallai 1967) | [GallaiReversal.lean](Papers/arxiv_1907_07845/GallaiReversal.lean) | `IsAutonomous`, `reverseAutonomous`, `ReversalReachable`, `exists_not_connected_colorGraph`, `comparabilityGraph_eq_iff_reversalReachable`, `comparabilityGraph_eq_iff_exists_reversalSeq` |
| Sec. 5 Part 2: Lemmas 23–30, Lemma 22, Theorem 19 | [ComparabilityInvariance.lean](Papers/arxiv_1907_07845/ComparabilityInvariance.lean) | `nonIsolatedSet`, `trapezoidBoxSet`, `not_mem_trapezoidBoxSet_trichotomy`, `isAutonomous_trapezoidBoxSet`, `flipTriangleRepr`, `nonIsolatedSet_iter_ssubset`, `isLinearSemiorder_reverseAutonomous`, `isLinearSemiorder_iff_of_comparabilityGraph_eq` |
| Secs. 4–5: Theorem 18, Theorem 5, Corollary 20 | [RecognitionMain.lean](Papers/arxiv_1907_07845/RecognitionMain.lean) | `isLinearSemiorder_iff_exists_edgeSetEo_orientation_no_forbidden`, `isLinearSemiorder_iff_algoTwoOrientation_isSome`, `computeRuleFulfillingLinearExtension`, `length_buildTwoSatFormula_le`, `IsComparabilityGraphOfLinearSemiorder`, `IsIncomparabilityGraphOfLinearSemiorder` |
| Sec. 6.2: `Fishburn.IntervalOrder` Bridge, Example 32 ($P_I$), Lemma 10 Witness, Corollary 33 | [OrderSeparations.lean](Papers/arxiv_1907_07845/OrderSeparations.lean) | `isIntervalOrder_iff_order_isIntervalOrder`, `orderPI`, `not_isLinearSemiorder_orderPI`, `algoTwoOrientation_orderPI_eq_none`, `not_exists_edgeSetEo_orientation_no_forbidden_orderPI`, `isMinimalForbidden_orderPI`, `not_isDimensionTwo_chevronOrder`, `twoPlusTwoOrder`, `orderClassSeparations` |
| Sec. 6.1 & Algo. 3 Formalization note Witness: Corollary 31, `P_I` Graph Witness, `(P_skew, F_skew)` | [VertexOrdering.lean](Papers/arxiv_1907_07845/VertexOrdering.lean) | `AvoidsLinearSemiorderPatterns`, `isIncomparabilityGraphOfLinearSemiorder_iff_exists_isVertexOrdering`, `computeLinearSemiorderVertexOrdering`, `not_isComparabilityGraphOfLinearSemiorder_orderPI`, `skewObstructionPoset`, `algo3LiteralRemoveObstructions_skewObstruction`, `algo3RemoveObstructions_skewObstruction` |
