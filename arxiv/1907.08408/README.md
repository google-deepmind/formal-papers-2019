# Solutions of a Class of Nonlinear Matrix Equations (`arXiv:1907.08408`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Samik Pakhira, Snehasish Bose, and Sk Monowar Hossein, *Solutions of a class of nonlinear matrix equations* (`arXiv:1907.08408`), built on canonical `Matrix n n ℂ` Loewner order, Hermitian spectral calculus, continuous functional calculus (`CFC.rpow`), and ordered/coupled fixed-point theorems in `Mathlib`, `TauCeti`, and `PaperLib`.

All formalizations in `Papers.arxiv_1907_08408` are verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

## Source & Attribution

- **Title**: *Solutions of a class of nonlinear matrix equations*
- **Author(s)**: Samik Pakhira, Snehasish Bose, Sk Monowar Hossein
- **Copyright**: Copyright © 2019 Samik Pakhira, Snehasish Bose, Sk Monowar Hossein (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1907.08408 (`arXiv:1907.08408v1`); arXiv math.FA (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Discrepancy Notes

- **Scope**: Every formalizable compiled theorem, remark, and numerical example in `MH.tex` (`arXiv:1907.08408`) is formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The two empirical convergence-history plot figures (`Graph1.eps` and `Graph2.eps`, omitted from the LaTeX source archive and containing no mathematical statements) are outside formalization scope; the analytical hypotheses and existence/uniqueness/convergence guarantees of both `3 × 3` numerical examples are fully proved.
- **Discrepancies documented in [Formalization Notes](#formalization-notes)**:
  1. The unshifted geometric error bound in Theorem `\ref{thm 6}` (`MH.tex:465`) fails at `n = 0` and `n = 1` when `Y₀ = α I` lies outside `[β I, Q]`; we prove a `Fin 1` counterexample (`thm6_error_bound_counterexample`) and formalize the repaired shifted bound `‖Y_k - Ȳ‖ ≤ (δ^(k - 1) / (1 - δ)) ‖Y_2 - Y_1‖` for all `k ≥ 1` (`thm6_repaired`).
  2. The two operator inequalities assumed in Theorem `\ref{thm 2}` (`MH.tex:347-350`) are jointly unsatisfiable for every nonempty dimension under the standing hypotheses (`thm2_hypotheses_unsatisfiable`, witnessed in `Fin 1` by `thm2_fin_one_unsatisfiability_witness`), rendering `thm2` vacuously true. By contrast, `\ref{thm 3}` (`thm3`) is genuinely satisfiable (`thm3_fin_one_witness`).
- **Generalizations**: The Brouwer existence theorems (`theorem3`, `theorem_existence_of_maxEigenvalue_gt_one`), the column-orthonormal factorization characterization (`thm4`, omitting redundant invertibility of `B` and `1 ≤ p`), and the coupled minimal fixed-point theorem (`thm7`, omitting redundant invertibility of `B`) hold in slightly sharper generality than stated in the preprint.

## Module Inventory

| Module | Contents | Key Declarations |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_1907_08408/Defs.lean) | Equation predicates, spectral parameters, iterations, Loewner/power/continuity helpers | `IsEq1Solution`, `IsEqu2Solution`, `IsEq17Solution`, `lowerC`, `upperC1`, `thm1LowerM`, `thm1UpperN`, `thm6Beta`, `thm6Iter`, `thm7A`, `thm7Theta`, `thm7PairIter` |
| [`NecessaryBounds.lean`](Papers/arxiv_1907_08408/NecessaryBounds.lean) | Equivalence `(1) ↔ (2)`, necessary spectral bounds, intervals `[cI, Q^(1/s)]` and `[mI, N]`, factorization | `exists_isEq1Solution_iff_exists_isEqu2Solution`, `theorem1`, `theorem2`, `thm1`, `thm1_Icc_subset_of_exists_sol`, `thm4` |
| [`ExistenceUniqueness.lean`](Papers/arxiv_1907_08408/ExistenceUniqueness.lean) | Brouwer existence criteria, `\ref{thm 2}` unsatisfiability & witness, `\ref{thm 3}` uniqueness & witnesses | `theorem3`, `theorem_existence_of_maxEigenvalue_gt_one`, `thm2_hypotheses_unsatisfiable`, `thm2`, `thm3`, `thm3_fin_one_witness` |
| [`IterativeMaximal.lean`](Papers/arxiv_1907_08408/IterativeMaximal.lean) | Repaired Theorem 6, counterexample at `n = 0, 1`, maximal/greatest remarks, Example 1 (`3 × 3`) | `thm6_repaired`, `thm6_error_bound_counterexample`, `thm6_maximal_equ2`, `thm6_maximal_eq1`, `ex1_satisfies_thm6_hypotheses`, `ex1_existsUnique_solution` |
| [`CoupledMinimal.lean`](Papers/arxiv_1907_08408/CoupledMinimal.lean) | Equation `(17)` bounds, coupled Theorem 7 (unique, Schauder sub-interval, `max` error), minimal remarks, Example 2 (`3 × 3`) | `isEq17Solution_mem_Icc_m1_N1`, `thm7`, `thm7_minimal_eq17`, `thm7_minimal_eq1`, `ex2_satisfies_thm7_hypotheses`, `ex2_existsUnique_minimal_solution` |

## Formalization Notes

Source text analyzed: `MH.tex` (`arXiv:1907.08408`, Pakhira–Bose–Hossein, *Solutions of a class of nonlinear matrix equations*).

### 1. Error Estimate Index Shift in Theorem `\ref{thm 6}` (`MH.tex:449-468`)

- **Compiled claim (`MH.tex:463-467`)**: Under `1 ≤ s`, `1 ≤ t, p ≤ s`, `A, B ∈ GL(n)`, `Q ∈ P(n)`, `α ∈ (0, λ_n(Q)]`, `α + α^(-t/s) ‖A‖^2 + α^(-p/s) ‖B‖^2 < λ_n(Q)`, and `t β^(-t/s) ‖A‖^2 + p β^(-p/s) ‖B‖^2 < s β` (where `β = λ_n(Q - α^(-t/s) A^* A - α^(-p/s) B^* B)`), the paper states that the iteration `Y_0 = α I`, `Y_{n+1} = Q - A^* Y_n^(-t/s) A - B^* Y_n^(-p/s) B` converges to the unique solution `Ȳ ∈ [α I, Q]` with error estimate
  `‖Y_n - Ȳ‖ ≤ (δ^n / (1 - δ)) ‖Y_1 - Y_0‖` for `n ≥ 0`, where `δ = (t/s) ‖A‖^2 β^(-t/s - 1) + (p/s) ‖B‖^2 β^(-p/s - 1)`.
- **Discrepancy**: As established in the paper's proof (`MH.tex:470-488`), the fixed-point map `f` sends `[α I, Q]` into `[β I, Q]` (`β > α`), and the `δ`-Lipschitz contraction bound is only valid on `[β I, Q]`, not on `[α I, Q]`. Because `Y_0 = α I ∉ [β I, Q]`, the first step `‖Y_2 - Y_1‖` need not be bounded by `δ ‖Y_1 - Y_0‖`, and the unshifted estimate can fail at `n = 0` and `n = 1`.
- **Counterexample (`Papers.arxiv_1907_08408.thm6_error_bound_counterexample`)**: In `Papers/arxiv_1907_08408/IterativeMaximal.lean`, take `n = 1` (`Fin 1`), `s = 2`, `t = 2`, `p = 1`, `Q = 12 • 1`, `A = 1`, `B = (1 / 3) • 1`, and `α = 1 / 9`. Then `85/9 < 12`, `β = 8 / 3`, `3/4 + √(3/8)/9 < 16/3`, `δ < 1/5`, `Y_0 = (1/9) • 1`, `Y_1 = (8/3) • 1`, and `Ȳ ≥ 11 • 1`, so
  - at `n = 0`: `(1 / (1 - δ)) ‖Y_1 - Y_0‖ < 115 / 36 < 11 - 1 / 9 ≤ ‖Y_0 - Ȳ‖`;
  - at `n = 1`: `(δ / (1 - δ)) ‖Y_1 - Y_0‖ < 23 / 36 < 11 - 8 / 3 ≤ ‖Y_1 - Ȳ‖`.
- **Repaired theorem (`Papers.arxiv_1907_08408.thm6_repaired`)**: Starting from `Y_1 ∈ [β I, Q]` (which satisfies `Y_1 ≤ f(Y_1) = Y_2`), the Ran–Reurings contraction theorem on `[β I, Q]` yields the sharp shifted error estimate
  `‖Y_k - Ȳ‖ ≤ (δ^(k - 1) / (1 - δ)) ‖Y_2 - Y_1‖` for all `k ≥ 1`.

### 2. Hypothesis Unsatisfiability in Theorem `\ref{thm 2}` (`MH.tex:347-390`)

- **Compiled claim (`MH.tex:347-350`)**: Assumes `(A Q⁻¹ A^*)^(s/t) + (B Q⁻¹ B^*)^(s/p) ≤ Q`, `A^* X^(-t) A + B^* X^(-p) B ≤ Q - (A Q⁻¹ A^*)^(s/t) - (B Q⁻¹ B^*)^(s/p)` for all `X ∈ [c I, Q^(1/s)]`, and `(1/s) a^(1/s - 1) [t/c^(t+1) ‖A‖^2 + p/c^(p+1) ‖B‖^2] < 1`.
- **Discrepancy**: Under the standing assumptions (`s, t, p ≥ 1`, `A, B ∈ GL(n)`, `Q ∈ P(n)`, `[Nonempty n]`), the first two operator inequalities alone are jointly unsatisfiable. Indeed, the first inequality implies `c^s I ≤ Q`, hence `c I ∈ [c I, Q^(1/s)]`. Assuming without loss of generality that `c = λ_n(A Q⁻¹ A^*)^(1/t)` and taking a unit eigenvector `v` of `A Q⁻¹ A^*` with eigenvalue `c^t`, the nonzero vector `u = Q⁻¹ A^* v` satisfies `u^* A^* (c I)^(-t) A u = c^t = u^* Q u`. Evaluating the second inequality at `X = c I` and `u` cancels `u^* Q u` and forces the sum of three strictly positive definite terms `B^* (c I)^(-p) B + (A Q⁻¹ A^*)^(s/t) + (B Q⁻¹ B^*)^(s/p)` to be nonpositive at `u`, a contradiction.
- **Formalization (`thm2_hypotheses_unsatisfiable`, `thm2`, `thm2_fin_one_unsatisfiability_witness`)**: In `Papers/arxiv_1907_08408/ExistenceUniqueness.lean`, `thm2_hypotheses_unsatisfiable` proves this contradiction in full generality across all nonempty dimensions, `thm2_fin_one_unsatisfiability_witness` exhibits the explicit `Fin 1` obstruction (`s = t = p = 1`, `Q = 1`, `A = B = (1/2) • 1`, `c = 1/4`, `X = (1/4) • 1`), and `thm2` holds vacuously as stated.
