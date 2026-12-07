# Formalization of arXiv:1912.13253v6 — *Proof of Nash-Williams' Intersection Conjecture for countable matroids*

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Attila Joó, *Proof of Nash-Williams' Intersection Conjecture for countable matroids* ([arXiv:1912.13253v6](https://arxiv.org/abs/1912.13253v6); published in *Advances in Mathematics*, 2021, DOI [10.1016/j.aim.2021.107608](https://doi.org/10.1016/j.aim.2021.107608))
- **Source**: `main.tex` (arXiv:1912.13253v6, submitted 2019-12-31, revised 2021-04-04)
- **Paper Modules**: `Papers.arxiv_1912_13253.AxiomSystems`, `Papers.arxiv_1912_13253.GraphicSeparation`
- **Shared Library Dependencies**: `PaperLib.Combinatorics.InfiniteMatroid.{Wave,Finitarization,AugmentingPath,WaveReduction,PackingCovering,CantorBernstein,CountableIntersection,CountableCommonBase,DirectSum}` and `PaperLib.Combinatorics.Graph.CycleMatroid`
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s — proved unconditionally from standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

## Formalization Notes

None. All 35 numbered results in arXiv:1912.13253v6 are formalized directly under standard Lean axioms.

## Source & Attribution

- **Title**: *Proof of Nash-Williams' Intersection Conjecture for countable matroids*
- **Author(s)**: Attila Joó
- **Copyright**: Copyright © 2019 Attila Joó (retained under CC BY 4.0).
- **Preprint Source**: https://arxiv.org/abs/1912.13253v6 (`arXiv:1912.13253v6`, submitted 2019-12-31, revised 2021-04-04)
- **Published Journal Reference**: *Advances in Mathematics*, 2021, DOI: https://doi.org/10.1016/j.aim.2021.107608
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (see `LICENSE`)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original author or copyright holder is implied.

## Architectural Highlights

1. **Unconditional Proofs (under standard Lean axioms) of All Cited External Pillars**:
   - **Edmonds' Finite Matroid Intersection Theorem** (`Matroid.HasIntersectionProperty.of_finite` in `AugmentingPath.lean`).
   - **Bowler–Carmesin Intersection Duality & Packing–Covering Equivalence** (`Matroid.dual_hasIntersectionProperty_dual_iff` in `AugmentingPath.lean`; `Matroid.hasPackingCovering_iff_hasIntersectionProperty`, `Matroid.forall_nashWilliamsIntersectionConjectureFor_iff_packingCovering` in `PackingCovering.lean`; unconditional countable finitary packing–covering `Matroid.HasPackingCovering.of_countable_finitary` in `CountableCommonBase.lean`).
   - **Aharoni–Ziv Direct-Sum Intersection Theorem (Theorem 1.2)** and **Bowler–Carmesin Arbitrary-Cardinality Finite-Summand Extension** (`Matroid.IsDirectSumOfFiniteRank.hasIntersectionProperty_of_countable_finitary`, `Matroid.disjointSigma_hasIntersectionProperty_of_countable_finitary`, `Matroid.IsDirectSumOfFinite.hasIntersectionProperty_of_nearlyFinitary` in `PaperLib/Combinatorics/InfiniteMatroid/DirectSum.lean`).
   - **Aigner-Horev–Carmesin–Fröhlich Arbitrary-Cardinality Mixed Intersection (Theorem 1.7)** (`Matroid.HasIntersectionProperty.of_nearlyFinitary_nearlyCofinitary` in `WaveReduction.lean`, proved on arbitrary ground sets via Tychonoff compactness of `α → Bool` and finite-corank descent).
   - **Erde–Gollin–Joó–Knappe–Pitz Cantor–Bernstein Common-Base Theorem (Theorem 5.7)** (`Matroid.exists_common_isBase_of_subset_isBase`, `Matroid.exists_common_isBase_of_finitary_or_cofinitary` in `CantorBernstein.lean`, proved on arbitrary ground sets via colexicographic exchange stabilization, fiber-partition mixed reduction, and countable circuit-closure Zorn gluing).
2. **Joó's Countable Matroid Intersection, Independent-Base & Common-Base Theorems**:
   - Full Aharoni wave calculus (`Matroid.contractTo`, `Matroid.IsWave`, `Matroid.IsWave.iUnion`, `Matroid.maxWave`, `Matroid.HasWaveCondition`, `Matroid.HasStrongWaveCondition`) in `Wave.lean` and `WaveReduction.lean`.
   - Feasible sets, nice feasible sets, augmenting-path nice extensions, stabilizing reachability cones `Matroid.exchangeReachable`, Joó's key spanning lemma (`Matroid.HasStrongWaveCondition.exists_isNiceFeasible_mem_closure`), and countable finitary and nearly (co)finitary matroid intersection (Theorems 1.3, 1.4, and 1.5) in `CountableIntersection.lean`.
   - Countable and mixed common-base wave characterizations (Theorem 1.6) and feasible-extension characterizations in `CountableCommonBase.lean`.
3. **Intended-Domain Separations & Cryptomorphic Set-System Axioms** (`namespace Papers.arxiv_1912_13253`):
   - Exact set-system independence axiomatizations `(i)–(iv)` (`IsFinitaryIndepSystem`) and `(1)–(4)` (`IsBMatroidIndepSystem`), non-closure of finitary matroids under set-system duality (`exists_isFinitaryIndepSystem_not_dual_finitary`), finite-ground redundancy of axiom `(4)`, and infinite sharpness (`exists_axiom123_not_axiom4_nat`) in `AxiomSystems.lean`.
   - Explicit infinite complete bipartite multigraph $K_{2,\mathbb{N}}$ (`kTwoNatGraph`, identified with `completeBipartiteGraph Bool ℕ` via `kTwoNatGraph_toSimpleGraph` and `spanningCoe_kTwoNatGraph_toSimpleGraph`) and its countable infinite-rank `2`-connected graphic cycle matroid $M(K_{2,\mathbb{N}})$ (`kTwoNatMatroid := kTwoNatGraph.cycleMatroid` in `GraphicSeparation.lean`), proving `¬ kTwoNatMatroid.IsDirectSumOfFiniteRank` and strictly separating Theorem 1.3 from Theorem 1.2 (`exists_countable_finitary_hasIntersectionProperty_not_isDirectSumOfFiniteRank`).
   - Strictly nearly finitary (`strictNearlyFinitaryMatroid`) and strictly nearly cofinitary (`strictNearlyCofinitaryMatroid`) countable matroids in `AxiomSystems.lean`, strictly inhabiting the intended domain of Theorems 1.4 and 1.5 outside finitary, cofinitary, and mixed pairs.

## Source-to-Lean Correspondence

| Paper Item (`arXiv:1912.13253v6`) | Module | Key Declarations |
|:--- |:--- |:--- |
| Conjecture 1.1 & Bowler–Carmesin equivalence | `AugmentingPath.lean`, `PackingCovering.lean` | `Matroid.HasIntersectionProperty`, `Matroid.NashWilliamsIntersectionConjectureFor`, `Matroid.NashWilliamsFinitaryIntersectionConjectureFor`, `Matroid.forall_nashWilliamsIntersectionConjectureFor_iff_packingCovering` |
| Section 1, axioms `(i)–(iv)` & `(1)–(4)`; Section 2, axiom `(4)` | `AxiomSystems.lean` | `Papers.arxiv_1912_13253.IsFinitaryIndepSystem`, `Papers.arxiv_1912_13253.IsBMatroidIndepSystem`, `Papers.arxiv_1912_13253.isFinitaryIndepSystem_iff_existsUnique_matroid`, `Papers.arxiv_1912_13253.isBMatroidIndepSystem_iff_existsUnique_matroid`, `Papers.arxiv_1912_13253.exists_isFinitaryIndepSystem_not_dual_finitary`, `Papers.arxiv_1912_13253.isBMatroidIndepSystem_of_finite`, `Papers.arxiv_1912_13253.exists_axiom123_not_axiom4_nat` |
| Theorem 1.2 & $M(K_{2,\mathbb{N}})$ separation | `DirectSum.lean`, `GraphicSeparation.lean` | `Matroid.IsDirectSumOfFiniteRank`, `Matroid.IsDirectSumOfFiniteRank.hasIntersectionProperty_of_countable_finitary`, `Matroid.disjointSigma_hasIntersectionProperty_of_countable_finitary`, `Papers.arxiv_1912_13253.kTwoNatGraph`, `Papers.arxiv_1912_13253.kTwoNatGraph_toSimpleGraph`, `Papers.arxiv_1912_13253.isForest_kTwoNatGraph_restrict_iff`, `Papers.arxiv_1912_13253.kTwoNatMatroid`, `Papers.arxiv_1912_13253.kTwoNatMatroid_def`, `Papers.arxiv_1912_13253.exists_countable_finitary_hasIntersectionProperty_not_isDirectSumOfFiniteRank` |
| Theorem 1.3 | `CountableIntersection.lean` | `Matroid.HasIntersectionProperty.of_countable_finitary`, `Matroid.nashWilliamsFinitaryIntersectionConjectureFor_of_countable` |
| Theorem 1.4 | `CountableIntersection.lean`, `AxiomSystems.lean` | `Matroid.HasIntersectionProperty.of_countable_nearly`, `Matroid.HasIntersectionProperty.of_countable_nearlyFinitary`, `Matroid.HasIntersectionProperty.of_countable_nearlyCofinitary`, `Papers.arxiv_1912_13253.strictNearlyFinitaryMatroid` |
| Theorem 1.5 | `CountableIntersection.lean`, `AxiomSystems.lean` | `Matroid.exists_isBase_indep_iff_hasWaveCondition_of_countable_nearly`, `Papers.arxiv_1912_13253.exists_countable_strictNearlyFinitary_pair_intersection_and_indep_base` |
| Theorem 1.6 | `CountableCommonBase.lean` | `Matroid.exists_common_isBase_iff_hasWaveCondition_of_countable`, `Matroid.exists_common_isBase_iff_hasWaveCondition_of_countable_finitary`, `Matroid.exists_common_isBase_iff_hasWaveCondition_of_countable_cofinitary`, `Matroid.exists_common_isBase_iff_hasWaveCondition_of_finitary_cofinitary`, `Matroid.exists_finitary_not_cofinitary_cofinitary_not_finitary_common_isBase` |
| Theorem 1.7 | `WaveReduction.lean` | `Matroid.HasIntersectionProperty.of_nearlyFinitary_nearlyCofinitary`, `Matroid.HasIntersectionProperty.of_finitary_cofinitary` |
| Section 3 (Lemma 3.1, Corollary 3.2, Observation 3.3) | `AugmentingPath.lean` | `Matroid.exchangeArc`, `Matroid.IsAugmentingPath`, `Matroid.IsAugmentingPath.not_exchangeArc_of_add_one_lt`, `Matroid.IsAugmentingPath.chain_eq_of_chain`, `Matroid.HasIntersectionProperty.of_not_exists_isAugmentingPath`, `Matroid.IsAugmentingPath.exchangeArc_symmDiff`, `Matroid.IsAugmentingPath.closure_symmDiff_insert_start`, `Matroid.IsAugmentingPath.closure_symmDiff_insert_end`, `Matroid.exchangeArc_of_subset` |
| Section 4 (Proposition 4.1, Observation 4.2, Corollary 4.3, Observation 4.4, Corollary 4.5, Lemma 4.6) | `Wave.lean`, `WaveReduction.lean` | `Matroid.IsWave.iUnion`, `Matroid.IsWave.sUnion`, `Matroid.maxWave`, `Matroid.IsWave.union_of_contract_delete`, `Matroid.maxWave_contract_maxWave_delete_eq_empty`, `Matroid.HasWaveCondition.subset_closure_diff_of_loops`, `Matroid.HasWaveCondition.isBase_contractTo_of_delete_loops`, `Matroid.HasStrongWaveCondition.isBase_contract_singleton_contractTo` |
| Section 5 (Proposition 5.1, Observation 5.2, Proposition 5.3, Corollary 5.4, Proposition 5.5, Observation 5.6, Theorem 5.7) | `Finitarization.lean`, `AugmentingPath.lean`, `WaveReduction.lean`, `CantorBernstein.lean` | `Matroid.HasIntersectionProperty.exists_isBase_indep_iff_hasWaveCondition`, `Matroid.isMinor_closed_cardinal_lt`, `Matroid.forall_hasIntersectionProperty_iff_forall_exists_isBase_indep`, `Matroid.HasIntersectionProperty.of_nearly`, `Matroid.HasIntersectionProperty.dual`, `Matroid.exists_common_isBase_of_subset_isBase`, `Matroid.eRank_restrict_contract_lt_top_of_finite_diff` |
| Section 6 (Observation 6.1, Lemma 6.2, Remark 6.3, Lemma 6.4) | `CountableIntersection.lean`, `CantorBernstein.lean`, `CountableCommonBase.lean` | `Matroid.IsFeasible`, `Matroid.IsNiceFeasible`, `Matroid.isFeasible_iff_exists_isBase_indep_of_countable_nearly`, `Matroid.IsFeasible.union_of_contract`, `Matroid.IsNiceFeasible.union_of_contract`, `Matroid.isNiceFeasible_of_isBase_maxWave`, `Matroid.HasWaveCondition.exists_common_isBase_of_isWave`, `Matroid.IsNiceFeasible.exists_superset_symmDiff_isNiceFeasible` |
| Section 7 (Lemma 7.1, Observation 7.2, Claim 7.3, Proposition 7.4, Corollary 7.5, Proposition 7.6, Corollary 7.7, Proposition 7.8) | `CountableIntersection.lean` | `Matroid.HasStrongWaveCondition.exists_isNiceFeasible_mem_closure`, `Matroid.HasWaveCondition.exists_not_isLoop_of_compl_closure_nonempty`, `Matroid.exchangeReachable`, `Matroid.exchangeReachable_stabilize_step`, `Matroid.exchangeReachable_stabilize_of_le`, `Matroid.IsCircuit.exists_mem_fundCircuit_of_subset_closure`, `Matroid.HasWaveCondition.exists_isBase_indep_of_countable_finitary` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `PaperLib/Combinatorics/InfiniteMatroid/Wave.lean` | 897 |
| `PaperLib/Combinatorics/InfiniteMatroid/Finitarization.lean` | 1,217 |
| `PaperLib/Combinatorics/InfiniteMatroid/AugmentingPath.lean` | 1,460 |
| `PaperLib/Combinatorics/InfiniteMatroid/WaveReduction.lean` | 737 |
| `PaperLib/Combinatorics/InfiniteMatroid/PackingCovering.lean` | 862 |
| `PaperLib/Combinatorics/InfiniteMatroid/CantorBernstein.lean` | 1,431 |
| `PaperLib/Combinatorics/InfiniteMatroid/CountableIntersection.lean` | 1,005 |
| `PaperLib/Combinatorics/InfiniteMatroid/CountableCommonBase.lean` | 371 |
| `PaperLib/Combinatorics/InfiniteMatroid/DirectSum.lean` | 615 |
| `Papers/arxiv_1912_13253/AxiomSystems.lean` | 799 |
| `Papers/arxiv_1912_13253/GraphicSeparation.lean` | 497 |
| **Total Lean** | **9,891** |
