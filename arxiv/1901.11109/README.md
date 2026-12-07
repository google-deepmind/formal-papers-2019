# A Double Sylvester Determinant (`arXiv:1901.11109v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Darij Grinberg's paper *A double Sylvester determinant* (`arXiv:1901.11109v3`).

## Source & Attribution

- **Title**: *A double Sylvester determinant*
- **Author**: Darij Grinberg
- **Source**: [https://arxiv.org/abs/1901.11109](https://arxiv.org/abs/1901.11109) (`arXiv:1901.11109v3`, revised April 15, 2026)
- **Journal / DOI**: *Ars Mathematica Contemporanea* 20 No. 2 (2021), pp. 261–274, DOI [10.26493/1855-3974.2248.d3f](https://doi.org/10.26493/1855-3974.2248.d3f)
- **Public Domain Dedication**: Dedicated to the public domain by the author under **CC0 1.0 Universal** ([https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/), legal code: [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Disclaimer of Warranties**: The source work is provided under CC0 1.0 without warranties of any kind (see Section 4(b) of the CC0 1.0 Legal Code).
- **Adaptation Notice**: These Lean 4 modules and companion documentation (`README.md`) are an AI-generated formalization adapted from the compiled `vershort` source of `bisyl.tex` (`arXiv:1901.11109v3`). No endorsement by or affiliation with the original author or publisher is implied.

## Mathematical Overview & Scope

For `(n + 1) × (n + 1)` matrices `A` and `B` over an arbitrary commutative ring `R` and `k ≤ n`, let $P_k$ be the set of `k`-element subsets of `{0, ..., n - 1}`, and for $K \in P_k$ let $K+ = K \cup \{n\}$. The double Sylvester matrix $W_{A, B}$ is the $P_k \times P_k$ matrix with $(I, J)$ entry
$$\det\bigl(\mathrm{sub}_{I+}^{J+} A\bigr) \cdot \det\bigl(\mathrm{sub}_{I+}^{J+} B\bigr).$$
The formalization proves both main divisibility theorems:

1. If $B_{n+1, n+1} = 0$, then $\det A \mid \det W_{A, B}$ (Theorem 2.1).
2. If $A_{n+1, n+1} = 0$ and $B_{n+1, n+1} = 0$, then $(\det A)(\det B) \mid \det W_{A, B}$ (Theorem 2.2).

All definitions, examples, preliminaries, and theorems in Sections 1–3 of the compiled `vershort` source of `bisyl.tex` (`arXiv:1901.11109v3`, strictly before `\end{document}`, excluding `\begin{verlong}` and `\begin{noncompile}` blocks) are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 4 consists only of open research questions (Questions 4.1–4.3) and contains no formal theorems.

## Module & Source Correspondence

All declarations live in `namespace Papers.arxiv_1901_11109`.

| Paper item (`bisyl.tex`) | Description | Lean declaration(s) (`Papers.arxiv_1901_11109.*`) | Module |
|:--- |:--- |:--- |:--- |
| §1–2 ($K+$, $\mathrm{sub}_I^J A$, $W_{A,B}$) | Bordered subsets, submatrices, double Sylvester matrix | `appendLast`, `submatrixCard`, `doubleSylvester` | [Defs.lean](Papers/arxiv_1901_11109/Defs.lean) |
| Theorem 2.1 | $\det A \mid \det W_{A, B}$ when $b_{n+1, n+1} = 0$ | `det_dvd_det_doubleSylvester_of_right_last_last_eq_zero` | [MainTheorems.lean](Papers/arxiv_1901_11109/MainTheorems.lean) |
| Theorem 2.2 | $(\det A)(\det B) \mid \det W_{A, B}$ when $a_{n+1, n+1} = b_{n+1, n+1} = 0$ | `det_mul_det_dvd_det_doubleSylvester` | [MainTheorems.lean](Papers/arxiv_1901_11109/MainTheorems.lean) |
| Example 2.3 | $k = 1$ reduction via diagonal scaling and Chiò condensation | `finEquivPowersetCardOne`, `det_submatrixCard_appendLast_singleton`, `doubleSylvester_one_submatrix_eq`, `det_chioCondensation_last`, `det_dvd_det_doubleSylvester_one_of_chio` | [Examples.lean](Papers/arxiv_1901_11109/Examples.lean) |
| Example 2.4 | $k = 2$ minors and border-ones Grinberg–Olver specialization | `ltPairEquivPowersetCardTwo`, `det_submatrixCard_appendLast_pair`, `doubleSylvester_two_border_ones_apply`, `det_mul_det_dvd_det_doubleSylvester_two_border_ones` | [Examples.lean](Papers/arxiv_1901_11109/Examples.lean) |
| Proposition 3.1 | Finite-variable polynomial rings over $\mathbb{Z}$ are UFDs | `mvPolynomial_int_uniqueFactorizationMonoid` | [Preliminaries.lean](Papers/arxiv_1901_11109/Preliminaries.lean) |
| Proposition 3.2 | Quotient of a UFD by an irreducible element is a domain | `isDomain_span_singleton_of_irreducible` | [Preliminaries.lean](Papers/arxiv_1901_11109/Preliminaries.lean) |
| Proposition 3.3 | Multivariate Gauss irreducibility criterion | `isPrimitive_irreducible_iff_irreducible_map_fractionRing` | [Preliminaries.lean](Papers/arxiv_1901_11109/Preliminaries.lean) |
| Proposition 3.4 | Disjoint-variable primitive polynomials are coprime | `isPrimitive_isRelPrime_and_mul_dvd_of_disjoint_degreeOf` | [Preliminaries.lean](Papers/arxiv_1901_11109/Preliminaries.lean) |
| Corollary 3.5 | Generic $n \times n$ determinant is irreducible ($n > 0$) | `irreducible_det_mvPolynomialX_fin_int` | [Preliminaries.lean](Papers/arxiv_1901_11109/Preliminaries.lean) |
| Proposition 3.6 | Regular localization embedding, domain preservation, divisibility | `localization_props_of_le_nonZeroDivisors` | [Preliminaries.lean](Papers/arxiv_1901_11109/Preliminaries.lean) |
| Proposition 3.7 | Matrix with nontrivial kernel over an integral domain has zero det | `det_eq_zero_of_mulVec_eq_zero` | [Preliminaries.lean](Papers/arxiv_1901_11109/Preliminaries.lean) |
| Lemma 3.8 | Subset Cauchy–Binet minor formula | `det_submatrixCard_mul`, `det_submatrixCard_mul_finset` | [Preliminaries.lean](Papers/arxiv_1901_11109/Preliminaries.lean) |
| Lemma 3.9 | Special case where $a_{n+1, j} = 0$ for $j \in [n]$ | `det_dvd_det_doubleSylvester_of_last_row_eq_zero` | [MainTheorems.lean](Papers/arxiv_1901_11109/MainTheorems.lean) |

## Non-Vacuity & Sharpness Witnesses

All concrete integer witnesses live in [Examples.lean](Papers/arxiv_1901_11109/Examples.lean):

- `Papers.arxiv_1901_11109.doubleSylvester_fin_four_border_ones_witness`: explicit $4 \times 4$ border-ones integer matrices ($n = 3, k = 2$) with $\det A = -11$, $\det B = -5$, and $\det W_{A, B} = 825 = (-11)(-5) \cdot 15 \neq 0$.
- `Papers.arxiv_1901_11109.exists_not_det_dvd_doubleSylvester_of_right_last_ne_zero`: explicit $3 \times 3$ integer matrices ($n = 2, k = 1$) with $b_{3, 3} = 1 \neq 0$, $\det A = 8$, and $\det W_{A, B} = 25$.
- `Papers.arxiv_1901_11109.exists_not_det_mul_dvd_doubleSylvester_of_left_last_ne_zero`: explicit $3 \times 3$ integer matrices ($n = 2, k = 1$) with $b_{3, 3} = 0$, $a_{3, 3} = 1 \neq 0$, $\det A = -2$, $\det B = -4$, and $\det W_{A, B} = -2$.
