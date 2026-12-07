# The Minimum Tollbooth Problem in Atomic Network Congestion Games with Unsplittable Flows

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Julian Nickerl, *The Minimum Tollbooth Problem in Atomic Network Congestion
Games with Unsplittable Flows* (`arXiv:1906.09865`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Scope & Status

- **Section 2 (Definitions 1–2)** and **Section 3 (Definitions 3–5, Theorem 1, Corollary 1)**:
  formalized and proved unconditionally under standard Lean axioms (`atomicMINTB_npHard`,
  `atomicMINTB_w2Hard`, `socialOptimum_npHard`, `socialOptimumWithTolls_w2Hard`), including full
  polynomial-time and `FPT` reductions from `WCS[2]` (`Weft2CircuitSAT`) through `HittingSet` and
  `WeightedCNFSAT`.
- **Section 4 (Definition 6, Algorithms 1–2, Theorem 2)**: Definition 6 and Algorithms 1–2 are
  formalized faithfully; **Theorem 2 (`main.tex:630-632`) is refuted** under standard Lean axioms.
  Concrete counterexamples show that Algorithms 1 and 2 fail on simple two-terminal series-parallel
  graphs (`parallelLink_suboptimal_counterexample`, `placeTolls_not_pureNash_counterexample`,
  `sp5Game_optimal_tolls_eq_three`, `multiTerminal_seriesParallel_unimplementable`), and a
  polynomial-time reduction from `SAT` proves that optimally implementing a given state in a
  symmetric atomic network congestion game on a simple two-terminal series-parallel graph is
  `NP`-hard (`seriesParallelStateMINTB_npHard`, `seriesParallelStateMINTB_in_P_implies_P_eq_NP`).

## Source & Attribution

- **Title**: *The Minimum Tollbooth Problem in Atomic Network Congestion Games with Unsplittable Flows*
- **Author(s)**: Julian Nickerl
- **Copyright**: Copyright © 2019 Julian Nickerl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1906.09865 (`arXiv:1906.09865v1`); arXiv:1906.09865
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Paper-to-Lean Mapping

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_1906_09865` | Status |
| :--- | :--- | :--- |
| Definition 1 (`main.tex:151-157`) | `AtomicNetworkCongestionGame`, `AtomicNetworkCongestionGame.toCongestionGame` | Formalized (`Defs`) |
| Definition 2 (`main.tex:159-163`) | `TollVector`, `withTolls`, `tolledCount`, `ImplementsState`, `OptimallyImplements`, `HasSocialOptimumWithAtMostTolls`, `AtomicMINTB` | Formalized (`Defs`) |
| Definition 3 (`main.tex:178-180`) | `CNFFormula` (wrapping `Cslib.Complexity.CNF`) | Formalized (`Defs`) |
| Definition 4 (`main.tex:182-192`) | `WeightedCNFSATInstance`, `WeightedCNFSAT`, `weightedCNFSAT_npHard`, `weightedCNFSAT_w2Hard` | Formalized (`Defs`, `W2Hardness`) |
| Definition 5 (`main.tex:196-198`) | `IsFPT` (connecting directly to `Cslib.Complexity.FPT`) | Formalized (`Defs`) |
| Theorem 1 (`main.tex:499-502`) | `atomicMINTB_npHard`, `atomicMINTB_w2Hard` | Formalized (`MintbHardness`; repaired undirected gadget) |
| Corollary 1 (`main.tex:526-528`) | `socialOptimum_npHard`, `socialOptimumWithTolls_w2Hard` | Formalized (`MintbHardness`) |
| Definition 6 (`main.tex:535-548`) | `seriesCompose`, `parallelCompose`, `IsTwoTerminalSeriesParallel`, `IsSeriesParallel`, `SeriesParallelParseTree` | Formalized (`SeriesParallelAlgo`) |
| Algorithm 1 (`main.tex:554-573`) | `parallelLink` | Formalized & counterexampled (`SeriesParallelAlgo`) |
| Algorithm 2 (`main.tex:587-622`) | `computeDPTable`, `placeTolls`, `runPlaceTolls` | Formalized & counterexampled (`SeriesParallelAlgo`) |
| Theorem 2 (`main.tex:630-632`) | `SeriesParallelStateMINTB`, `seriesParallelStateMINTB_npHard`, `seriesParallelStateMINTB_in_P_implies_P_eq_NP` | Refuted (`SeriesParallelReduction`, `SeriesParallelForward`, `SeriesParallelEquiv`, `SeriesParallelHardness`) |

## Formalization Notes

1. **Undirected zero-cost shortcuts in the Section 3 gadget `G_3(F)` (`main.tex:216-496`,
   `arXiv:1906.09865`)**:
   In `main.tex:151-157`, atomic network congestion games are defined on undirected graphs, and
   `G_3(F)` (`main.tex:216-496`) connects occurrence vertices `o^1_{A,j}` through zero-cost
   blocker and clause edges to clause vertices `c_i`. In an undirected graph, an occurrence player
   assigned to `{o^1_{A,j}, c_i}` (latency `6`) can bypass that edge via a zero-cost undirected
   path through the blocker and adjacent clause edges; this is witnessed explicitly by
   `Papers.arxiv_1906_09865.paperG3_undirected_shortcut_witness` (`MintbHardness.lean`).
   The statements of Theorem 1 (`main.tex:499-502`) and Corollary 1 (`main.tex:526-528`) remain
   true as stated: we prove them unconditionally in `MintbReduction.lean`, `MintbUpperBound.lean`,
   `MintbCorrectness.lean`, and `MintbHardness.lean` using an undirected `HittingSet` reduction
   (`hsGame`, `hittingSetToMINTB`, `hittingSetToSocialOpt`) in which variable gadgets are isolated
   by high-cost cut edges so no undirected shortcut exists, while `W2Certs.lean` and
   `W2Hardness.lean` prove `NP`-hardness and `W[2]`-hardness of both `HittingSet` and
   `WeightedCNFSAT` from first principles in `Cslib.Complexity`.

2. **Section 4 Algorithms 1–2 and Theorem 2 (`main.tex:554-632`, `arXiv:1906.09865`)**:
   - **Algorithm 1 (`parallelLink`, `main.tex:554-573`)** checks `|list_v| > 1` over all parallel
     edges regardless of whether players can profitably deviate to unused edges under `S`, and
     therefore places an unnecessary tollbooth on a 3-vertex simple two-terminal series-parallel
     game whose state is already a 0-toll pure Nash equilibrium
     (`Papers.arxiv_1906_09865.parallelLink_suboptimal_counterexample`).
   - **Algorithm 2 (`placeTolls` / `computeDPTable` / `runPlaceTolls`, `main.tex:587-622`)** assumes
     that a single uniform target cost `c_in` suffices across a series composition of two parallel
     subgraphs, ignoring that atomic players evaluate deviations with their own unit flow removed
     from their current path and added to the alternative path. On the 5-vertex, 7-edge symmetric
     simple two-terminal series-parallel game `sp5Game` (where every edge is used under `sp5State`),
     Algorithm 2 computes `η_min = 2` and outputs tolls that do not implement `sp5State` as a pure
     Nash equilibrium (`Papers.arxiv_1906_09865.placeTolls_not_pureNash_counterexample`), whereas
     the true optimal tollbooth count is `3`
     (`Papers.arxiv_1906_09865.sp5Game_optimal_tolls_eq_three`).
   - **Multi-terminal games**: On a 3-vertex series-parallel graph (`K_3`) with two players
     having distinct origin–destination pairs, a state may admit no nonnegative implementing toll
     vector at all (`Papers.arxiv_1906_09865.multiTerminal_seriesParallel_unimplementable`).
   - **Theorem 2 (`main.tex:630-632`)**: Even restricted to symmetric (single-source, single-sink)
     atomic network congestion games on simple two-terminal series-parallel graphs with
     nondecreasing nonnegative latencies and an explicit input state `S`, deciding whether `S` can
     be implemented as a pure Nash equilibrium with at most `k` tollbooths
     (`SeriesParallelStateMINTB`) is `NP`-hard via a polynomial-time reduction from `SAT`, so any
     polynomial-time decision algorithm implies `P = NP` across every instance encoding
     (`Papers.arxiv_1906_09865.seriesParallelStateMINTB_npHard`,
     `Papers.arxiv_1906_09865.seriesParallelStateMINTB_in_P_implies_P_eq_NP`, with joint
     non-vacuity witness `Papers.arxiv_1906_09865.spStateMINTB_nonvacuity`). No downstream results
     depend on Theorem 2.

## Module Structure

- `Papers/arxiv_1906_09865.lean` — package barrel re-exporting all submodules.
- `Papers/arxiv_1906_09865/Defs.lean` — Definitions 1–5 and encoded decision problems.
- `Papers/arxiv_1906_09865/W2Certs.lean` — weft-2 circuit certificates and `WCS[2]`-to-`HittingSet`
  equivalence.
- `Papers/arxiv_1906_09865/W2Hardness.lean` — `NP`-hardness and `W[2]`-hardness of `HittingSet`
  and `WeightedCNFSAT`.
- `Papers/arxiv_1906_09865/MintbHelpers.lean` — walk/path casting, cut-edge, and latency-lookup
  utilities.
- `Papers/arxiv_1906_09865/MintbReduction.lean` — undirected `HittingSet`-to-`AtomicMINTB` and
  `SocialOptimumDecision` gadget constructions.
- `Papers/arxiv_1906_09865/MintbUpperBound.lean` — canonical state, social cost upper bound, and
  toll implementation from a minimum hitting set.
- `Papers/arxiv_1906_09865/MintbCorrectness.lean` — social cost lower bound, tollbooth lower bound,
  and exact decision equivalences.
- `Papers/arxiv_1906_09865/MintbHardness.lean` — polynomial-time reductions, Theorem 1, Corollary
  1, and `paperG3_undirected_shortcut_witness`.
- `Papers/arxiv_1906_09865/SeriesParallelAlgo.lean` — Definition 6, Algorithms 1–2, and all three
  concrete counterexamples.
- `Papers/arxiv_1906_09865/SeriesParallelReduction.lean` — `SeriesParallelStateMINTB`, `SAT`
  preprocessing, and the gadget construction `satSPGame` / `satToSPStateMINTB`.
- `Papers/arxiv_1906_09865/SeriesParallelGraph.lean` — inductive two-terminal series-parallel
  proof (`satSPGame_isTwoTerminalSP`), well-formedness, and canonical strategy profile `satSPState`.
- `Papers/arxiv_1906_09865/SeriesParallelCongestion.lean` — support-uniqueness, exact edge latency
  lookup lemmas, and exact congestion counts under `satSPState`.
- `Papers/arxiv_1906_09865/SeriesParallelForward.lean` — forward implication `sat_of_satSP`
  extracting a satisfying assignment from any `≤ n`-toll implementing vector.
- `Papers/arxiv_1906_09865/SeriesParallelEquiv.lean` — backward implication and exact decision
  equivalence `satToSPStateMINTB φ ∈ SeriesParallelStateMINTB ↔ φ ∈ SAT`.
- `Papers/arxiv_1906_09865/SeriesParallelHardness.lean` — polynomial-time computability of
  `satToSPStateMINTB`, `seriesParallelStateMINTB_npHard`,
  `seriesParallelStateMINTB_in_P_implies_P_eq_NP`, and `spStateMINTB_nonvacuity`.

## Upstream Dependencies

This formalization builds directly on `Mathlib` (`SimpleGraph`, `SimpleGraph.Walk`, `SimpleGraph.Path`,
`Finset`, `Sym2`), `Cslib` (`Cslib.GameTheory.CongestionGame`, `Cslib.GameTheory.CostGame`,
`Cslib.Complexity.P`, `Cslib.Complexity.NP`, `Cslib.Complexity.NPHard`, `Cslib.Complexity.FPT`,
`Cslib.Complexity.WHard`, `Cslib.Complexity.CNF`, `Cslib.Complexity.SAT`), and `CslibFrontier`
(`CslibFrontier.GameTheory.Congestion.Basic`,
`CslibFrontier.Computability.Complexity.Parameterized`,
`CslibFrontier.Computability.Complexity.Problems.SAT`,
`CslibFrontier.Computability.Complexity.Problems.CookLevin`,
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.*`,
`CslibFrontier.Tactic.PolyTime`).
