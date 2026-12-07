# Two Deformed Pascal's Triangles and Their Properties (`arXiv:1909.00611`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jishe Feng, Cunqin Shi, and Huani Zhao, *Two deformed Pascal's triangles and its new properties* (`arXiv:1909.00611`, submitted 2019-09-02, revised 2020-09-26).

## Source & Attribution

- **Title**: *Two deformed Pascal's triangles and its new properties*
- **Author(s)**: Jishe Feng, Cunqin Shi, Huani Zhao (Department of Mathematics, Longdong University, Qingyang, Gansu, China)
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: [https://arxiv.org/abs/1909.00611](https://arxiv.org/abs/1909.00611) (`arXiv:1909.00611v2`, `math.CO`, submitted `2019-09-02`, revised `2020-09-26`; `main.tex`)
- **Source Paper License / Dedication**: Creative Commons CC0 1.0 Universal Public Domain Dedication (CC0 1.0) — [https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/) (legal code: [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Disclaimer of Warranties**: The original preprint and this adaptation are provided as-is and without warranties of any kind (see Section 4(b) of CC0 1.0).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_1909_00611/*.lean`), together with this `README.md`, are an AI-generated formalization adapted from `main.tex`.
- **Non-Endorsement**: No endorsement by or affiliation with the original authors is implied.

## Formalization Notes

Notes on Jishe Feng, Cunqin Shi, and Huani Zhao, *Two deformed Pascal's triangles and its new properties* (`arXiv:1909.00611`, submitted 2019-09-02, revised 2020-09-26; `main.tex`).

### 1. Upper Summation Limit $n - 1$ vs. $n$ in the Normalized Hessenberg Recurrence Eq. (4)

- **Source location**: `arXiv:1909.00611`, Section 2, Eq. (4) (`main.tex`, lines 179–185).
- **Note**: For an $n \times n$ normalized upper Hessenberg matrix $H_n = (h_{i, j})_{1 \le i, j \le n}$ with $h_{i, j} = 0$ for $i > j + 1$ and $h_{i + 1, i} = 1$ for $1 \le i \le n - 1$, Eq. (4) writes
  $$|H_n| = \sum_{i = 1}^{n - 1} (-1)^{i - 1} h_{n - i + 1, n} |H_{n - i}|.$$
  Truncating the sum at $n - 1$ omits the $i = n$ summand $(-1)^{n - 1} h_{1, n} |H_0|$ (with $|H_0| = 1$). When $n \ge 2$ and the top-right entry $h_{1, n}$ is nonzero — for example, the $3 \times 3$ cyclic-permutation normalized upper Hessenberg matrix with $h_{2, 1} = h_{3, 2} = h_{1, 3} = 1$ and zeros elsewhere — $\det H_3 = 1$, whereas the sum over $1 \le i \le 2$ equals $0$. Similarly, at $n = 1$, the sum over $1 \le i \le 0$ is empty and equals $0$, whereas $|A_1| = \binom{1}{1} = 1$ (note that Section 3, lines 230 and 239, explicitly invokes $|A_0| = 1$, which enters at $i = n$). Note also that Section 2 (line 179) describes Eq. (4) as Laplace expansion along the last row, whereas the displayed entries $h_{n - i + 1, n}$ expand along the last column.
- **Lean counterexamples**: `Papers.arxiv_1909_00611.cyclicPermHessenberg3`, `Papers.arxiv_1909_00611.erratum_hessenberg_last_limit_counterexample` ($n = 3$), and `Papers.arxiv_1909_00611.erratum_hessenberg_one_counterexample` ($n = 1$) in [`Hessenberg.lean`](Papers/arxiv_1909_00611/Hessenberg.lean).
- **Amended formalization**: `Papers.arxiv_1909_00611.det_succ_eq_sum_of_isNormalizedUpperHessenberg`, `Papers.arxiv_1909_00611.det_eq_sum_Icc_of_isNormalizedUpperHessenberg`, and `Papers.arxiv_1909_00611.det_eq_sum_Icc_min_of_isNormalizedUpperHessenberg` prove the exact recurrence summing over $1 \le i \le n$ over any commutative ring; `Papers.arxiv_1909_00611.det_eq_sum_Icc_pred_of_topRight_eq_zero` and `Papers.arxiv_1909_00611.deformedPascalMinor_eq_sum_Icc_pred` confirm that the upper limit $n - 1$ holds whenever $n \ge 2$ and $h_{1, n} = 0$ (in particular for the deformed Pascal matrix $A_n$ for all $n \ge 2$, since $\binom{1}{n} = 0$).

### 2. Boundary Case $k = 0$ in Section 4, Property (c), Eq. (8)

- **Source location**: `arXiv:1909.00611`, Section 4, property (c), Eq. (8) (`main.tex`, lines 247 and 334–337).
- **Note**: Under the standing assumption of Section 4 that $n$ is a positive integer (`main.tex`, line 247), property (c) states that for $k = 0, 1, 2, \dots$,
  $$\sum_{i = 0}^k (-1)^i \binom{n + i - 1}{i} \binom{n}{k - i} = 0.$$
  This sum is the $z^k$-coefficient of $(1 + z)^{-n} (1 + z)^n = 1$. At $k = 0$, for every positive integer $n \ge 1$, the single summand is $(-1)^0 \binom{n - 1}{0} \binom{n}{0} = 1 \neq 0$.
- **Lean counterexamples**: `Papers.arxiv_1909_00611.erratum_property_c_zero_eq_one`, `Papers.arxiv_1909_00611.erratum_property_c_zero_ne_zero` (for all $n \ge 1$), and `Papers.arxiv_1909_00611.erratum_property_c_counterexample` ($n = 1, k = 0$) in [`ToeplitzHessenberg.lean`](Papers/arxiv_1909_00611/ToeplitzHessenberg.lean).
- **Amended formalization**: `Papers.arxiv_1909_00611.alternating_binom_conv_eq_zero` proves vanishing for all $n \ge 1$ and $k \ge 1$, and `Papers.arxiv_1909_00611.alternating_binom_conv_eq_ite` proves the unified Kronecker-delta identity (`if k = 0 then 1 else 0`) for all $n \ge 1$ and $k \ge 0$.

### 3. Minor Typographical Notes (Do Not Affect Formal Statements)

- **Section 3 (`main.tex`, lines 224–227)**: writes $a = (0, 1, 2, 3, \dots, n)$ and $i = 0, 1, 2, \dots, n$ when specializing the $n$-step bounded path determinant; an East–North path from $(0, 0)$ to $(n, n)$ has $n$ horizontal steps with $0$-based step heights bounded by $a = (0, 1, \dots, n - 1)$ (`Papers.arxiv_1909_00611.dyckLatticePathEquivBounded`).
- **Section 3 (`main.tex`, lines 233–236)**: in the intermediate illustrative expansion before line 237, prints $A_{n - 2}$ in place of $A_{n - 3}$ in the $(-1)^2$ term and $A_{n - 3}$ in place of $A_{n - 4}$ in the $(-1)^3$ term; the general sum on line 237 and Theorem 2, Eq. (3) have the intended index $A_{n - j}$.
- **Section 4 (`main.tex`, lines 265, 270, 287–297)**: writes $f(x) = (1 + z)^n$ and $g(x) = 1 / f(x)$ (mixing argument letter $x$ with indeterminate $z$), and omits the subscript $k \times k$ on the determinant in Eq. (7).

## Scope & Foundational Assumptions

- **Foundations**: Every declaration is proved in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero megatheorems, and zero open-conjecture hypotheses.
- **Mathematical coverage**: All definitions, theorems, bijections, determinant recurrences, power series identities, and Pascal-triangle properties in Sections 1–4 of `main.tex` are formalized inside `namespace Papers.arxiv_1909_00611` on canonical combinatorial and algebraic carriers (`Matrix (Fin n) (Fin n) ℤ`, `Matrix.IsUpperHessenberg`, `CylindricPartition.LatticePath` on $\mathbb{Z} \times \mathbb{Z}$, `DyckWord`, `catalan`, and `PowerSeries R`).
- **Summation boundaries (`## Formalization Notes`)**:
  1. Eq. (4) in Section 2 states the Laplace determinant expansion of an $n \times n$ normalized upper Hessenberg matrix $H_n$ with upper summation limit $n - 1$, omitting the $i = n$ top-right summand $(-1)^{n - 1} h_{1, n} |H_0|$. Both the general recurrence up to $n$ (`Papers.arxiv_1909_00611.det_eq_sum_Icc_of_isNormalizedUpperHessenberg`) and the truncated form up to $n - 1$ when $n \ge 2$ and $h_{1, n} = 0$ (`Papers.arxiv_1909_00611.det_eq_sum_Icc_pred_of_topRight_eq_zero`, which holds for $A_n$ when $n \ge 2$) are proved, along with concrete counterexamples (`## Formalization Notes` §1).
  2. Property (c), Eq. (8) in Section 4 asserts $\sum_{i = 0}^k (-1)^i \binom{n + i - 1}{i} \binom{n}{k - i} = 0$ for $k = 0, 1, 2, \dots$ under $n \ge 1$. At $k = 0$ the sum equals $1 \neq 0$; we prove both the repaired vanishing identity for $k \ge 1$ (`Papers.arxiv_1909_00611.alternating_binom_conv_eq_zero`), the Kronecker-delta formula for all $k \ge 0$ (`Papers.arxiv_1909_00611.alternating_binom_conv_eq_ite`), and the $k = 0$ counterexamples (`## Formalization Notes` §2).

## Section-to-Module Mapping

| Source Section (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (`lines 92–116`, Eq. (1)) & Section 2 (`lines 163–185`, Eq. (4)): Pascal matrix $P$, deformed Pascal Hessenberg matrix $A$ and minors $A_n$, normalized upper Hessenberg matrices $H_n$, and Laplace recurrence | [`Hessenberg.lean`](Papers/arxiv_1909_00611/Hessenberg.lean) | `Papers.arxiv_1909_00611.intBinom`, `Papers.arxiv_1909_00611.pascalEntry`, `Papers.arxiv_1909_00611.pascalMatrix`, `Papers.arxiv_1909_00611.det_pascalMatrix`, `Papers.arxiv_1909_00611.deformedPascalEntry`, `Papers.arxiv_1909_00611.deformedPascalMatrix`, `Papers.arxiv_1909_00611.deformedPascalMinor`, `Papers.arxiv_1909_00611.IsNormalizedUpperHessenberg`, `Papers.arxiv_1909_00611.isNormalizedUpperHessenberg_deformedPascalMatrix`, `Papers.arxiv_1909_00611.det_succ_eq_sum_of_isNormalizedUpperHessenberg`, `Papers.arxiv_1909_00611.det_eq_sum_Icc_of_isNormalizedUpperHessenberg`, `Papers.arxiv_1909_00611.det_eq_sum_Icc_pred_of_topRight_eq_zero`, `Papers.arxiv_1909_00611.deformedPascalMinor_eq_sum_Icc_pred`, `Papers.arxiv_1909_00611.cyclicPermHessenberg3`, `Papers.arxiv_1909_00611.erratum_hessenberg_last_limit_counterexample`, `Papers.arxiv_1909_00611.erratum_hessenberg_one_counterexample` |
| Sections 2–3 (`lines 191–229`): East–North lattice paths on $\mathbb{Z}^2$, bounded horizontal step-height paths $L((0, b_1) \to (n, a_n) : \mathbf{b} \le y \le \mathbf{a})$, and Dyck paths | [`DyckPaths.lean`](Papers/arxiv_1909_00611/DyckPaths.lean) | `Papers.arxiv_1909_00611.card_latticePath_of_le`, `Papers.arxiv_1909_00611.IsBoundedLatticePath`, `Papers.arxiv_1909_00611.BoundedLatticePath`, `Papers.arxiv_1909_00611.boundedLatticePathEquivMonotone`, `Papers.arxiv_1909_00611.IsDyckLatticePath`, `Papers.arxiv_1909_00611.DyckLatticePath`, `Papers.arxiv_1909_00611.dyckLatticePathEquivDyckWord`, `Papers.arxiv_1909_00611.card_dyckLatticePath`, `Papers.arxiv_1909_00611.isDyckLatticePath_iff_eastHeight`, `Papers.arxiv_1909_00611.dyckLatticePathEquivMonotone`, `Papers.arxiv_1909_00611.dyckLatticePathEquivBounded` |
| Section 1 (`lines 123–150`, Theorem 1 / Eq. (2), Theorem 2 / Eq. (3)), Section 2 (`lines 208–219`, Theorem 3), and Section 3 (`lines 223–240`): Krattenthaler determinant formula, Catalan determinant $C_n = A_n$, and Ming Antu's recurrence | [`CatalanDeterminant.lean`](Papers/arxiv_1909_00611/CatalanDeterminant.lean) | `Papers.arxiv_1909_00611.krattenthalerMatrix`, `Papers.arxiv_1909_00611.card_boundedLatticePath_eq_det`, `Papers.arxiv_1909_00611.krattenthalerMatrix_dyck`, `Papers.arxiv_1909_00611.catalan_eq_deformedPascalMinor_of_pos`, `Papers.arxiv_1909_00611.catalan_eq_deformedPascalMinor`, `Papers.arxiv_1909_00611.catalan_eq_det_deformedPascalMatrix`, `Papers.arxiv_1909_00611.catalan_ming_antu_recurrence`, `Papers.arxiv_1909_00611.catalan_ming_antu_recurrence_of_pos`, `Papers.arxiv_1909_00611.catalan_ming_antu_recurrence_Icc_pred`, `Papers.arxiv_1909_00611.catalan_ming_antu_recurrence_half` |
| Section 4 (`lines 242–347`, Eqs. (5)–(10)): binomial Toeplitz–Hessenberg determinants $J_{n, m}$, power series $(1 + z)^n$ and $(1 + z)^{-n}$, and Pascal triangle properties (a)–(d) | [`ToeplitzHessenberg.lean`](Papers/arxiv_1909_00611/ToeplitzHessenberg.lean) | `Papers.arxiv_1909_00611.toeplitzHessenbergMatrix`, `Papers.arxiv_1909_00611.toeplitzHessenbergMatrix_eq_of_sub_eq`, `Papers.arxiv_1909_00611.toeplitzHessenbergDet`, `Papers.arxiv_1909_00611.toeplitzHessenbergMinor`, `Papers.arxiv_1909_00611.oneAddPowSeries`, `Papers.arxiv_1909_00611.invOneAddPowSeries`, `Papers.arxiv_1909_00611.oneAddPowSeries_mul_invOneAddPowSeries`, `Papers.arxiv_1909_00611.coeff_invOneAddPowSeries_of_pos`, `Papers.arxiv_1909_00611.coeff_invOneAddPowSeries_eq_minor`, `Papers.arxiv_1909_00611.toeplitzHessenbergDet_eq_choose`, `Papers.arxiv_1909_00611.toeplitzHessenbergMinor_eq_choose`, `Papers.arxiv_1909_00611.symmetricPascalTable`, `Papers.arxiv_1909_00611.toeplitzHessenbergDet_eq_symmetricPascalTable`, `Papers.arxiv_1909_00611.toeplitzHessenbergDet_eight_values`, `Papers.arxiv_1909_00611.alternating_binom_conv_eq_ite`, `Papers.arxiv_1909_00611.alternating_binom_conv_eq_zero`, `Papers.arxiv_1909_00611.erratum_property_c_zero_ne_zero`, `Papers.arxiv_1909_00611.toeplitzHessenbergDet_recurrence_and_choose`, `Papers.arxiv_1909_00611.alternating_binom_recurrence_choose` |

## Verification Commands

```bash
lake build --no-ansi -q Papers_arxiv_1909_00611
```
