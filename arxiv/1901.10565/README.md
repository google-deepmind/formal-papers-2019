# Ulam–Warburton Automaton — Counting Cells with Quadratics (`arXiv:1901.10565v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Mike Warburton, *Ulam-Warburton Automaton - Counting Cells with Quadratics* (`arXiv:1901.10565v2`). All paper declarations live in `namespace Papers.arxiv_1901_10565`.

## Source & Attribution

- **Title**: *Ulam-Warburton Automaton - Counting Cells with Quadratics*
- **Author**: Mike Warburton
- **Copyright**: Copyright © 2019 Mike Warburton (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/1901.10565](https://arxiv.org/abs/1901.10565) (`arXiv:1901.10565v2`, `arXiv math.CO`, submitted 2019-01-29, revised 2019-02-09; staged LaTeX sources `UWCA_3.tex` and `uwca_4.tex`, identical in mathematical text)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original paper is licensed "as-is" without warranties or conditions of any kind (see Section 5 of CC BY 4.0, [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_1901_10565/*.lean`) together with `README.md` are an AI-generated formalization adapted from the source preprint, translating and proving its mathematical definitions, identities, and asymptotic bounds in Lean 4. No endorsement by or affiliation with the original author is implied.

## Mathematical Scope

- **Scope**: Complete, unconditional formalization of all definitions, numbered and unnumbered equations, Figure 1 ($n = 14$), Table 1 ($m \in \{1, 3, 5, 7\}$, $0 \le k \le 8$), and asymptotic limit inferior / limit superior statements across Sections 1–3 of `arXiv:1901.10565v2`, proved under standard Lean axioms.
- **Reused Infrastructure**: Built over `Mathlib`, `TauCeti`, `PaperLib.Combinatorics.Grid.Polyomino` (`Combinatorics.Grid.gridGraphZ2`, `Combinatorics.Grid.gridNeighbors`, and planar lattice automorphisms), and `PaperLib.Data.Nat.Popcount` (`Nat.popcount`).

## Module Overview

All paper declarations below reside in `namespace Papers.arxiv_1901_10565`.

1. **`Papers/arxiv_1901_10565/Automaton.lean`** (`Papers.arxiv_1901_10565.Automaton`):
   - Defines the two-dimensional Ulam–Warburton cellular automaton directly on $\mathbb{Z} \times \mathbb{Z}$ under the four-neighbor von Neumann adjacency (`ulamWarburtonNew`, `ulamWarburtonStep`, `ulamWarburtonCells`, `ulamWarburtonLayer`), with stage count $u(n)$ (`ulamStageCount`) and cumulative active count $U(n)$ (`ulamTotalCount`).
   - Proves lattice automorphism equivariance, parity exclusion of nonzero diagonal cells $|x| = |y| > 0$, four-cone rotational decomposition, and dyadic three-way cone splitting, yielding $u(n) = \frac{4}{3} \, 3^{\mathrm{wt}(n-1)}$ ($n \ge 2$) and $U(n) = \frac{4}{3} \sum_{i=0}^{n-1} 3^{\mathrm{wt}(i)} - \frac{1}{3}$ ($n \ge 1$).
2. **`Papers/arxiv_1901_10565/Coeff.lean`** (`Papers.arxiv_1901_10565.Coeff`):
   - Develops the OEIS A130665 sequence $a_m = \sum_{i=0}^{m-1} 3^{\mathrm{wt}(i)}$ (`ulamCoeff`), binary and dyadic block recurrences (`ulamCoeff_two_pow_mul_add`, `ulamCoeff_mul_two_pow`), sharp upper bound $a_n \le n^2$ with equality exclusively at $n = 2^k$, dyadic generation sequences $n_m = m \cdot 2^k$ (`ulamDyadicSeq`) with unique odd-base factorization, rational leading coefficients $\frac{a_m}{m^2} \cdot \frac{4}{3}$ (`ulamQuadLeadCoeff`), and unconditional 10-decimal-digit lower and upper bounds via a 32-branch binary prefix tree and algebraic square completions.
3. **`Papers/arxiv_1901_10565/Quadratics.lean`** (`Papers.arxiv_1901_10565.Quadratics`):
   - Establishes the sharp upper bound $U(n) \le U_{\mathrm{sub}}(n) = \frac{4}{3} n^2 - \frac{1}{3}$ ($n \ge 1$) attained if and only if $n = 2^k$, proves Equations (1)–(4) and their $k$-indexed counterparts (`ulamQuadratic`, `ulamDyadicQuadratic`), proves the unique odd-branch quadratic parametrization for all generations $n \ge 1$, and verifies Figure 1 ($U(14) = 197$) and all entries of Table 1 ($U_1, U_3, U_5, U_7$ for $0 \le k \le 8$).
4. **`Papers/arxiv_1901_10565/Asymptotics.lean`** (`Papers.arxiv_1901_10565.Asymptotics`):
   - Analyzes $\frac{U(n)}{n^2}$ (`ulamDensityRatio`) with explicit filter boundedness and coboundedness guards in $\mathbb{R}$ as well as in $\mathrm{EReal}$, proves convergence along every dyadic ray $n_m = m \cdot 2^k$ to the rational leading coefficient $\frac{a_m}{m^2} \cdot \frac{4}{3}$, proves $\limsup_{n \to \infty} \frac{U(n)}{n^2} = \frac{4}{3}$ and $\liminf_{n \to \infty} \frac{U(n)}{n^2} = \inf_{m \ge 1} \frac{4 a_m}{3 m^2}$, and certifies $0.9026116569 < \liminf_{n \to \infty} \frac{U(n)}{n^2} < 0.9026116570 < \limsup_{n \to \infty} \frac{U(n)}{n^2} = \frac{4}{3}$ (`⌊10^{10} \liminf U(n)/n^2⌋₊ = 9026116569`).

## Source-to-Lean Correspondence

All declarations in the table below are in `namespace Papers.arxiv_1901_10565`.

| Paper Item (`UWCA_3.tex` / `uwca_4.tex`, `arXiv:1901.10565v2`) | Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, 2D UWCA on square grid (lines 37–38) | `Automaton.lean` | `ulamWarburtonNew`, `ulamWarburtonStep`, `ulamWarburtonCells`, `ulamWarburtonLayer` |
| Sec. 1, Figure 1 ($n = 14$, line 35) | `Quadratics.lean` | `ulamTotalCount_fourteen` |
| Sec. 1, Sharp upper bound $U_{\mathrm{sub}}(n) = \frac{4}{3}n^2 - \frac{1}{3}$ (lines 40–47) | `Quadratics.lean` | `ulamSharpUpperBound`, `cast_ulamTotalCount_le_ulamSharpUpperBound`, `cast_ulamTotalCount_two_pow_eq_ulamSharpUpperBound`, `cast_ulamTotalCount_eq_ulamSharpUpperBound_iff` |
| Sec. 2, Stage count $u(n) = \frac{4}{3} 3^{\mathrm{wt}(n-1)}$ ($n \ge 2$, lines 53–61) | `Automaton.lean` | `ulamStageCount`, `ulamStageCount_zero`, `ulamStageCount_one`, `ulamStageCount_eq_four_mul_pow`, `three_mul_ulamStageCount`, `cast_ulamStageCount_rat`, `cast_ulamStageCount_real` |
| Sec. 2, Cumulative count $U(n) = \sum_{i=0}^n u(i) = \frac{4}{3}\sum_{i=0}^{n-1} 3^{\mathrm{wt}(i)} - \frac{1}{3}$ (lines 63–71) | `Automaton.lean` | `ulamTotalCount`, `ulamTotalCount_eq_sum_ulamStageCount`, `three_mul_ulamTotalCount_add_one`, `cast_ulamTotalCount_rat`, `cast_ulamTotalCount_real` |
| Sec. 2, Dyadic sequences $n_m = m \cdot 2^k$ & Eq. (1) (lines 73–77) | `Coeff.lean`, `Quadratics.lean` | `ulamDyadicSeq`, `existsUnique_odd_ulamDyadicSeq`, `cast_ulamTotalCount_ulamDyadicSeq_eq_sum` |
| Sec. 2, Eq. (2) & $U_1(k) = \frac{4}{3} 2^{2k} - \frac{1}{3}$ (lines 79–91) | `Quadratics.lean` | `four_thirds_sum_two_pow_sub_one_third`, `cast_ulamTotalCount_two_pow_eq_two_pow_two_mul` |
| Sec. 2, Eq. (3), $a_m$ (OEIS A130665) & substitution (lines 94–113) | `Coeff.lean`, `Quadratics.lean` | `ulamCoeff`, `sum_pow_popcount_mul_two_pow`, `four_thirds_sum_mul_two_pow_sub_one_third`, `cast_ulamTotalCount_ulamDyadicSeq_eq_ulamCoeff_mul_sum` |
| Sec. 2, Eq. (4) $U_m(n_m) = \frac{a_m}{m^2}\frac{4}{3}n_m^2 - \frac{1}{3}$ & $U_m(k)$ (lines 115–128) | `Quadratics.lean` | `ulamQuadratic`, `ulamDyadicQuadratic`, `cast_ulamTotalCount_ulamDyadicSeq`, `cast_ulamTotalCount_ulamDyadicSeq_eq_ulamQuadratic`, `cast_ulamTotalCount_ulamDyadicSeq_eq_two_pow`, `existsUnique_odd_branch_ulamQuadratic` |
| Sec. 2, Table 1 ($U_1, U_3, U_5, U_7$, $0 \le k \le 8$, lines 130–146) | `Coeff.lean`, `Quadratics.lean` | `ulamCoeff_three`, `ulamCoeff_five`, `ulamCoeff_seven`, `ulamTotalCount_three_mul_two_pow`, `ulamTotalCount_five_mul_two_pow`, `ulamTotalCount_seven_mul_two_pow`, `table_ulamDyadicSeq_one`, `table_ulamDyadicSeq_three`, `table_ulamDyadicSeq_five`, `table_ulamDyadicSeq_seven` |
| Sec. 3, $\liminf$ & $\limsup$ of $\frac{U(n)}{n^2}$ and rational dominant term (lines 148–157) | `Coeff.lean`, `Asymptotics.lean` | `ulamDensityRatio`, `ulamQuadLeadCoeff`, `tendsto_ulamDensityRatio_ulamDyadicSeq`, `limsup_ulamDensityRatio`, `liminf_ulamDensityRatio_eq_sInf`, `lower_bound_lt_liminf_ulamDensityRatio`, `liminf_ulamDensityRatio_lt_upper_bound`, `natFloor_ten_pow_ten_mul_liminf_ulamDensityRatio`, `ulamDensityRatio_liminf_limsup_bounds`, `ereal_ulamDensityRatio_liminf_limsup_bounds` |

## Formalization Notes

- **Boundary condition $n \ge 1$ for the closed form of $U(n)$ (Section 2, unnumbered cumulative-count formula, lines 63–71)**: Section 2 writes $U(n) = \sum_{i=0}^{n} u(i)$ alongside $U(n) = \frac{4}{3} \sum_{i=0}^{n-1} 3^{\mathrm{wt}(i)} - \frac{1}{3}$ without stating an explicit lower bound on $n$. While $U(n) = \sum_{i=0}^{n} u(i)$ holds for every $n \ge 0$ (`Papers.arxiv_1901_10565.ulamTotalCount_eq_sum_ulamStageCount`, with $U(0) = u(0) = 0$), evaluating the closed-form right-hand side at $n = 0$ gives the empty sum minus $\frac{1}{3}$, i.e. $-\frac{1}{3} \ne 0 = U(0)$. Accordingly, `Papers.arxiv_1901_10565.three_mul_ulamTotalCount_add_one`, `Papers.arxiv_1901_10565.cast_ulamTotalCount_rat`, and `Papers.arxiv_1901_10565.cast_ulamTotalCount_real` carry the explicit domain hypothesis `1 ≤ n`. This aligns with Section 1's standing convention ("Starting the generation index when the first cell is ON", lines 40–44, under which `Papers.arxiv_1901_10565.cast_ulamTotalCount_le_ulamSharpUpperBound` likewise takes `1 ≤ n`, since $U_{\mathrm{sub}}(0) = -\frac{1}{3} < 0 = U(0)$) and with Section 2's dyadic parameterization $n_m = m \cdot 2^k$ ($m \ge 1, k \ge 0$), where $n_m \ge 1$ holds automatically.
