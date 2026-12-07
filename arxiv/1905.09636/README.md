# Formalization of Grothmann, *A Simple Rule to find a Basic Feasible Solution* (`arXiv:1905.09636v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of R. Grothmann, *A Simple Rule to find a Basic Feasible Solution* (`arXiv:1905.09636v1`, `math.OC`, 2019), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) over canonical `Mathlib` matrix types and standard-form LP feasibility and optimality predicates (`IsPrimalFeasible`, `IsPrimalOptimal`).

## Source & Attribution

- **Title**: *A Simple Rule to find a Basic Feasible Solution*
- **Author(s)**: Rene Grothmann
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1905.09636v1 (`arXiv:1905.09636v1`); arXiv math.OC (2019)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

All results are formalized in full generality over an arbitrary linearly ordered field `K` (`[Field K] [LinearOrder K] [IsStrictOrderedRing K]`), specializing directly to `ℝ` and `ℚ`, with 0-based `Fin m` and `Fin n` indexing representing the paper's 1-based row and column indices:

- **Section 1 (Standard-Form LP, Column Bases, and Extended Phase-I Problem `(PE)`)**:
  - Sorted column bases `ColumnBase A` (`Fin m ↪o Fin n` with invertible column submatrix `baseSubmatrix J`), Gauss-reduced tableaux `tildeA A J = A_J⁻¹ * A` and `tildeB A b J = A_J⁻¹ *ᵥ b`, and basic solutions `basicSolution A b J` satisfying `A *ᵥ x = b` (`mulVec_basicSolution`).
  - Existence of a sorted column base whenever `A.rank = m` (`exists_columnBase_of_rank_eq`).
  - Row sign-flip reduction to `b ≥ 0` (`exists_signFlip_nonneg`), slack column base `slackColumnBase A` with basic solution `(0, b)` (`basicSolution_extendedMatrix_slack`), and equivalence between primal feasibility of `(P)` and zero optimal value of the extended Phase-I problem `(PE)` (`feasible_iff_extended_optimal_zero`).
- **Section 2 (Bland-Like Phase-I Pivot Rule and Infeasibility Certificate)**:
  - Minimal negative basic row selection `pivotRow` (Step 1), minimal negative tableau entry column selection `pivotCol` (Step 2), and nonsingular basis exchange `exchangeColumnBase` (Step 3).
  - Step 2 infeasibility certificate `infeasible_of_no_pivotCol` when `tildeB A b J i < 0` and row `i` of `tildeA A J` is entrywise nonnegative.
  - Deterministic single-step transition `step` and multi-step iteration `runSteps` with soundness guarantees `runSteps_feasible_isPrimalFeasible` and `runSteps_infeasible_not_exists_isPrimalFeasible`.
- **Section 2, Theorem 1 (Finite Termination via Cycle Impossibility)**:
  - Non-existence of periodic pivot cycles `no_periodic_step_cycle`, proved by analyzing the maximal column index `j_u` that both enters and leaves along a putative cycle.
  - Finite termination `grothmann_phase1_terminates` in at most `Fintype.card (ColumnBase A)` steps, together with the full-rank corollary `grothmann_phase1_of_rank_eq`.
- **Section 2, Final Remark (Unsorted-Basis Variant)**:
  - Unsorted column bases `UnsortedColumnBase A`, unsorted pivot rule `unsortedStep` (selecting the negative basic row minimizing `B.toFun i`, then the minimal negative column `j`), commutation with sorting `unsortedStep_comm_sort`, and finite termination `unsorted_grothmann_phase1_terminates`.

## Module Map

- [`Papers/arxiv_1905_09636/Defs.lean`](Papers/arxiv_1905_09636/Defs.lean): Standard-form LP predicates (`IsPrimalFeasible`, `IsPrimalOptimal`), column bases, Gauss-reduced tableaux, basic solutions, existence from `A.rank = m`, and extended Phase-I equivalence (`PE`).
- [`Papers/arxiv_1905_09636/Algorithm.lean`](Papers/arxiv_1905_09636/Algorithm.lean): Pivot row/column selection, Step 2 infeasibility certificate, nonsingular basis exchange, and deterministic step/iteration operators.
- [`Papers/arxiv_1905_09636/Termination.lean`](Papers/arxiv_1905_09636/Termination.lean): Cycle impossibility (`no_periodic_step_cycle`) and Theorem 1 finite termination (`grothmann_phase1_terminates`, `grothmann_phase1_of_rank_eq`).
- [`Papers/arxiv_1905_09636/UnsortedVariant.lean`](Papers/arxiv_1905_09636/UnsortedVariant.lean): Unsorted-basis pivot rule, commutation with sorting, and termination (`unsorted_grothmann_phase1_terminates`).
- [`Papers/arxiv_1905_09636/WorkedExamples.lean`](Papers/arxiv_1905_09636/WorkedExamples.lean): Concrete multi-step feasible trajectories over `ℚ` (sorted and unsorted) and Step 2 infeasibility detection over `ℝ`.

## Formalization Notes

None. All formalized statements match `arXiv:1905.09636v1` directly over an arbitrary linearly ordered field `K` (`[Field K] [LinearOrder K] [IsStrictOrderedRing K]`) with 0-based `Fin m` / `Fin n` indexing.
