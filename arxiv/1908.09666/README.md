# Lean 4 Formalization of `arXiv:1908.09666v4`

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Zhou Mai, *From Kontsevich Graphs to Feynman graphs, a Viewpoint from the Star Products of Scalar Fields* (`arXiv:1908.09666v4`, submitted 2019-08-26, updated 2023-09-04).

## Source & Attribution

- **Title**: *From Kontsevich Graphs to Feynman graphs, a Viewpoint from the Star Products of Scalar Fields*
- **Author(s)**: Zhou Mai
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1908.09666 (`arXiv:1908.09666v4`, updated 2023-09-04); arXiv math-ph (2019)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying formalization notes are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, and corollaries across Sections 2–5 of `arXiv:1908.09666v4` are formalized inside `namespace Papers.arxiv_1908_09666` and verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no unproved external hypotheses.

Several statements and formulas in `arXiv:1908.09666v4` contain mathematical discrepancies under the preprint's standing assumptions: the Section 3.2 quotient-monoid remarks for $B_m / \sim$ and $M_{\mathrm{adj}}(m, \mathbb{N}) / \sim$ at $m \ge 3$ (along with matrix-notation slips at `main.tex:891` and `main.tex:920`), an internal factor-of-2 convention shift for $\deg M$ between Definition 3.5 and four later passages, omitted descending-factorial factors in Corollaries 4.2 and 5.1 (Eqs. (4.7) and (5.8)), omitted $\prod_{i=1}^d n_i!$ factors and an implicit $K = 0$ assumption in Definitions 4.2 and 5.3 (Eqs. (4.9) and (5.9)), omitted zero-diagonal and off-diagonal non-cancellation hypotheses in Proposition 4.3 and Definition 5.3, and the dimension-reduction step in the inductive proof of Theorem 4.2. For each discrepancy, the formalization provides a compiling genuine-carrier counterexample under standard Lean axioms together with the sharp repaired theorem; see [Formalization Notes](#formalization-notes) for details.

Minor cross-reference and notational typos in `main.tex` are noted transparently here without altering the mathematics: `main.tex:1161` cites Eq. (3.5)/(3.8) as `"(3.4)"`; `main.tex:1472, 1494` cite Theorem 2.1 as `"theorem 2.2"`; `main.tex:1487` writes $\sum_{i<j}$ instead of $\prod_{i<j}$ for $(K - K')_M$; `main.tex:1682` refers to the dominance condition $2n_i \le \sum_j n_j$ of Theorem 4.2 as `"condition (4.11)"`; `main.tex:1730` refers to Table 2 (`main.tex:1733–1743`) as `"table 3"`; and `main.tex:2027` refers to Definition 5.4 as `"definition 5.3"` (with `main.tex:2020–2021` writing $\partial_{x_i}, \partial_{y_j}$ for partial derivatives in the field-value variables).

## Module Overview

The package provides eleven modules under `namespace Papers.arxiv_1908_09666`:

| Module | Source Coverage (`arXiv:1908.09666v4`) | Highlights |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_1908_09666/Defs.lean) | Sec. 2.1 (`main.tex:219–294`), Sec. 2.2 (`main.tex:476–485`) | `SmoothFun d`, `SmoothFunAlg d 𝒜`, `TensorSmooth d 𝒜 m`, tensor partial derivations `tensorPartialDeriv` (Eqs. (2.1)–(2.2)), `tensorSplitEquiv`, `bivectorOp`, `pairBivectorOp`. |
| [Adjacency.lean](Papers/arxiv_1908_09666/Adjacency.lean) | Sec. 2 (`main.tex:275–430, 629–641`), Sec. 3.2 (`main.tex:874–923, 1113–1188`) | `formalExp`, `formalExpSeries`, `formalExp_sub_factor`, `AdjacencyMatrix m` (Def. 3.5), `AdjacencyMatrix.eq_sum_unit` (Prop. 3.2), `factorialProd`, `adjMatricesOfDeg`, `sum_upperPairs_pow_eq_adjMatrices`, and Section 3.2 counterexamples (`unit_not_permMatrix_of_three_le`, `adjMatrix_permMul_not_adj`, `adjMatrixPermEquiv_not_congr_add`). |
| [AdmissibleSeq.lean](Papers/arxiv_1908_09666/AdmissibleSeq.lean) | Sec. 4 (`main.tex:1610–1743`: Def. 4.3 Eq. (4.10), Thm. 4.2, Table 2) | `IsAdmissibleSeq`, strong-induction equivalence `isAdmissibleSeq_iff_even_sum_and_two_mul_le`, two-row SSYT construction `twoRowSSYT` / `isAdmissibleSeq_of_twoRowSSYT`, and `counterexample_thm4_2_induction_step`. |
| [KontsevichGraphs.lean](Papers/arxiv_1908_09666/KontsevichGraphs.lean) | Sec. 3.1–3.2 (`main.tex:666–855, 924–983`: Defs. 3.1–3.4, Rmk. 3.1, Prop. 3.1, Eq. (3.1)–(3.3), Prop. 3.3, Rmk. 3.2) | `OrientedGraph`, `AdmissibleGraph` (`G_{n, m}`), `AdmissibleGraphClass.prod` / `prod_comm` / `prod_assoc`, `AdmissibleGraph.embed`, `bernoulliGraph`, `bernoulliPairGraph`, `bernoulliGraphOfMatrix_unit`, `BernoulliGraphClass` (`CommMonoid` $B_m$ generated by $b_{ij}$), `bernoulliGraphMonoidEquiv`, `bernoulliTypeEquivAdjMatrix`, and `bernoulliPermEquiv_not_congr_mul`. |
| [KontsevichFeynman.lean](Papers/arxiv_1908_09666/KontsevichFeynman.lean) | Sec. 3.2 (`main.tex:745–863, 956–1286`: Cor. 3.1, Prop. 3.3–3.4, Lem. 3.1, Thms. 3.1–3.2, Eqs. (3.4)–(3.12)) | `MultiBernoulliAlg` (`Span(B_m)`), `adjMatrixAlgEquivBernoulliGraphAlg`, `bijGen`, `bMatGen_eq_prod`, `feynmanAmplitude`, `kontsevichMultiAlgHom`, `multiBernoulli_formalExp_coeff` (Lem. 3.1, Eq. (3.9)), `kontsevichMultiAlgHom_formalExp` / `kontsevichMultiAlgHom_formalExp_coeff` (Thm. 3.1, Eq. (3.10)), `FeynmanGraphClass`, and `bernoulliTypeEquivFeynmanGraph` (Thm. 3.2). |
| [FunctionStar.lean](Papers/arxiv_1908_09666/FunctionStar.lean) | Sec. 2.1–2.2 (`main.tex:275–563`: Defs. 2.1–2.3, Rmks. 2.1–2.3, Eqs. (2.3)–(2.9)) | `tensorStar`, associativity `tensorStar_assoc`, `starCoeffs`, `isStarProductCoeffs_starCoeffs`, normalized star product `ordinaryStar`, `ordinaryStar_tensorMul`, and `paramStarCoeffs`. |
| [FunctionStarProps.lean](Papers/arxiv_1908_09666/FunctionStarProps.lean) | Sec. 2.2 (`main.tex:564–645`: Prop. 2.1, Eq. (2.10), Prop. 2.2 Eq. (2.11), Thm. 2.1 Eq. (2.12), Rmk. 2.4) | `commute_formalStarSeries_iff_isSymm`, `poissonBracket`, `isPoissonBracket_poissonBracket`, `tensorPoissonBracket_jacobi`, `multiTensorStar`, `mapSeries_tensorMul_multiTensorStar`, `tensorStar_change_propagator`, and gauge equivalence `starEquiv`. |
| [WickTheorem.lean](Papers/arxiv_1908_09666/WickTheorem.lean) | Sec. 4 (`main.tex:1292–1527`: Props. 4.1–4.2, Cor. 4.1, Def. 4.1, Rmk. 4.1, Thm. 4.1, Rmk. 4.2, Eqs. (4.1)–(4.6)) | `coordStarProd`, `coordStarProd_coeff`, `coordStarProd_replicate_coeff`, `wickPow`, Hermite identification `wickPow_evalAt_eq_hermiteℝ`, `coordStarProd_idSmooth1_coeff`, `wick_theorem`, `wick_theorem_coeff`, and `wickPow_inversion`. |
| [WickExpectation.lean](Papers/arxiv_1908_09666/WickExpectation.lean) | Sec. 4 (`main.tex:1529–1629`: Cor. 4.2 Eq. (4.7), Rmk. 4.3, Def. 4.2 Eqs. (4.8)–(4.9), Prop. 4.3) | Appell identities, `wickMonomialProd`, repaired `wick_theorem_wickPow_coeff` & `cor4_2_source_formula_false`, `wickExpectation_zero_eq` & `def4_2_source_formula_ne_wickExpectation`, and repaired `wickExpectation_ne_zero_iff_isAdmissibleSeq` with three counterexamples to Proposition 4.3. |
| [FieldFunctional.lean](Papers/arxiv_1908_09666/FieldFunctional.lean) | Sec. 5 (`main.tex:1761–1843, 1963–2028`: Defs. 5.1–5.2, Rmk. 5.1(1), Def. 5.4, Eqs. (5.1)–(5.4), (5.10)–(5.13)) | `ScalarField`, `FieldPropagator`, `FieldDensity`, `fieldStar`, `fieldPoissonBracket`, `fieldStar_diag`, `fieldFunctional`, `functionalStar`, `functionalFieldStar`, `functionalPoissonBracket`, and non-vacuity witness on `X = ℝ`, `d = 2`, `μ = volume`. |
| [FieldFunctionalWick.lean](Papers/arxiv_1908_09666/FieldFunctionalWick.lean) | Sec. 5 (`main.tex:1841–1958`: Rmk. 5.1(2), Thm. 5.1, Cor. 5.1, Def. 5.3, Rmk. 5.2, Eqs. (5.5)–(5.9)) | `fieldStar_comm_iff_isSymm`, `fieldStarPointwise_change_propagator`, `fieldPoissonBracket_jacobi`, `fieldCoordStar`, `fieldWickTheorem`, `fieldWickPow_eval_eq_hermiteℝ`, `fieldWickMonomialStar_coeff` & `cor5_1_source_formula_false`, `fieldWickExpectation_ne_zero_iff_isAdmissibleSeq`, `def5_3_source_formula_ne_fieldWickExpectation`, and `def5_3_nonzero_of_nonadmissible_diag`. |

## Canonical Upstream Carriers Reused

- Smooth function spaces: `SmoothMap` (`PaperLib.Analysis.Distribution.SmoothMap`).
- Formal star products and Poisson brackets: `FormalStarSeries`, `LinearMap.IsStarProductCoeffs`, `FormalStarSeries.starPoissonBracket`, `LinearMap.IsPoissonBracket` (`PaperLib.Algebra.QuantizationMomentumMap.{FormalStar,PoissonAlgebra}`).
- Graphs and digraphs: `Digraph` (`Mathlib.Combinatorics.Digraph.Basic`), `Graph` (`Mathlib.Combinatorics.Graph.Basic`).
- Hermite polynomials and Young tableaux: `Polynomial.hermite` (`Mathlib.RingTheory.Polynomial.Hermite.Basic`), `TauCeti.hermiteℝ` (`TauCeti.RingTheory.Polynomial.Hermite.Real`), `SemistandardYoungTableau` (`Mathlib.Combinatorics.Young.SemistandardTableau`), `SemistandardYoungTableau.content` (`TauCeti.Combinatorics.Young.Kostka`).
- Smooth manifolds and integration: `C^∞⟮I, X; ℝ⟯` (`Mathlib.Geometry.Manifold.ContMDiffMap`), `Measure.pi` (`Mathlib.MeasureTheory.Constructions.Pi`), Bochner `∫` (`Mathlib.MeasureTheory.Integral.Bochner.Basic`).

## Verification

On a clean build, all modules under `Papers.arxiv_1908_09666` compile with `-DwarningAsError=true` and pass linter, module-system, and axiom checks under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build --no-ansi -q
```

## Formalization Notes

This section records mathematical discrepancies and convention clarifications observed while formalizing Zhou Mai, *From Kontsevich Graphs to Feynman graphs, a Viewpoint from the Star Products of Scalar Fields* (`arXiv:1908.09666v4`, `main.tex`). Every discrepancy item below targets compiled text in `arXiv:1908.09666v4` under the preprint's standing assumptions, includes a compiling genuine-carrier counterexample under standard Lean axioms, and is paired with a proved corrected formulation in `Papers.arxiv_1908_09666`.

---

### 1. Section 3.2 Quotient-Monoid Claims and Matrix Notation (`B_m / ~`, `M_adj(m, ℕ) / ~`, Remark 3.2)

- **Source location**: `main.tex:854-855` (following Proposition 3.1), `main.tex:891` (preceding Proposition 3.2), `main.tex:917-922` (following Proposition 3.2), and `main.tex:978-983` (Remark 3.2).
- **Discrepancy**:
  1. Under vertex-permutation equivalence $\sim$ on $M_{\mathrm{adj}}(m, \mathbb{N})$ (intended conjugation $M_1 = P M_2 P^T$, i.e. $M_1(i, j) = M_2(\sigma(i), \sigma(j))$ for some $\sigma \in S_m$) and the corresponding boundary-vertex relabeling equivalence $\sim$ on $B_m$, the text asserts that $B_m / \sim$ and $M_{\mathrm{adj}}(m, \mathbb{N}) / \sim$ are monoids (`main.tex:854-855`, `main.tex:921-922`) and that $\mathcal{A}_{\mathcal{B}}$ induces a monoid homomorphism $M_{\mathrm{adj}}(m, \mathbb{N}) / \sim \to B_m / \sim$ (Remark 3.2, `main.tex:978-983`). For every $m \ge 3$, neither quotient inherits a well-defined binary operation: the elementary matrices $M(0, 1)$ and $M(1, 2)$ are equivalent via the transposition $(0\ 2)$, yet $M(0, 1) + M(0, 1)$ has an off-diagonal entry $2$ whereas $M(0, 1) + M(1, 2)$ has all entries $\le 1$, so their sums are not equivalent (and identically for $b_{01} \sim b_{12}$ in $B_m$).
  2. `main.tex:891` writes that each elementary adjacency matrix $M(i, j)$ ($i < j$) is a permutation matrix; this holds only for $m = 2$, since for $m \ge 3$ any row $k \notin \{i, j\}$ of $M(i, j)$ is identically zero.
  3. `main.tex:920` writes $M_1 = P M_2 P$ instead of $M_1 = P M_2 P^T$; for a $3$-cycle permutation matrix $P$ and $M_2 = M(0, 1)$, the product $P M_2 P$ is neither symmetric nor zero-diagonal, hence does not lie in $M_{\mathrm{adj}}(3, \mathbb{N})$.
- **Formal counterexamples**:
  - [`adjMatrixPermEquiv_not_congr_add`](Papers/arxiv_1908_09666/Adjacency.lean) proves for every $m \ge 3$ that `AdjMatrixPermEquiv (unit 0 1) (unit 1 2)` holds while `¬ AdjMatrixPermEquiv (unit 0 1 + unit 0 1) (unit 0 1 + unit 1 2)`.
  - [`bernoulliPermEquiv_not_congr_mul`](Papers/arxiv_1908_09666/KontsevichGraphs.lean) proves the matching refutation directly on `BernoulliGraphClass m` ($B_m$) for every $m \ge 3$: `BernoulliPermEquiv b01 b12` holds while `¬ BernoulliPermEquiv (b01 * b01) (b01 * b12)`.
  - [`unit_not_permMatrix_of_three_le`](Papers/arxiv_1908_09666/Adjacency.lean) proves for every $m \ge 3$ and $i < j$ that `AdjacencyMatrix.unit i j` has a zero row and equals no permutation matrix.
  - [`adjMatrix_permMul_not_adj`](Papers/arxiv_1908_09666/Adjacency.lean) proves on $m = 3$ with a $3$-cycle permutation matrix $P$ ($P P^T = I$) and $M_2 = M(0, 1)$ that $(P M_2 P)_{2,2} = 1 \neq 0$ and $(P M_2 P)_{1,0} \neq (P M_2 P)_{0,1}$, while $P M_2 P^T$ is symmetric and zero-diagonal.
- **Faithful unquotiented formulations**: Propositions 3.1, 3.2, and 3.3 themselves hold cleanly on the unquotiented commutative monoids $B_m$ and $M_{\mathrm{adj}}(m, \mathbb{N})$, formalized via [`BernoulliGraphClass`](Papers/arxiv_1908_09666/KontsevichGraphs.lean) (`CommMonoid`, generated by `bernoulliPairGen`), [`AdjacencyMatrix.eq_sum_unit`](Papers/arxiv_1908_09666/Adjacency.lean), [`bernoulliGraphMonoidEquiv`](Papers/arxiv_1908_09666/KontsevichGraphs.lean), and [`adjMatrixAlgEquivBernoulliGraphAlg`](Papers/arxiv_1908_09666/KontsevichFeynman.lean).

---

### 2. Adjacency-Matrix Degree Factor-of-2 Convention (Section 3.2 Definition 3.5 and Sections 4–5)

- **Source location**: `main.tex:876-887` (Definition 3.5) vs. `main.tex:1363` (Proposition 4.2, Eq. (4.3)), `main.tex:1603` (Definition 4.2), `main.tex:1614` (Definition 4.3), and `main.tex:1944` (Definition 5.3).
- **Convention note**: Definition 3.5 (`main.tex:883-884`) defines $\deg M = \frac{1}{2}\sum_{i,j} m_{ij} = \sum_{i < j} m_{ij}$ (the edge count), and this convention is used throughout Section 3 (Lemma 3.1 Eq. (3.9), Theorem 3.1 Eq. (3.10), Eq. (3.12), Theorem 3.2) and in Proposition 4.1 Eq. (4.2), Theorem 4.1 Eq. (4.6), Corollary 4.2 Eq. (4.7), Definition 4.2 Eq. (4.9) (`main.tex:1600`), Theorem 5.1 Eq. (5.5), Corollary 5.1 Eq. (5.8), and Definition 5.3 Eq. (5.9) (`main.tex:1939`). Four residual passages (`main.tex:1363`, `main.tex:1603`, `main.tex:1614`, `main.tex:1944`) instead write $\deg M = 2k$ or $\deg M = 2m$ (the total entry sum $\sum_{i,j} m_{ij}$).
- **Formalization convention**: [`Adjacency.lean`](Papers/arxiv_1908_09666/Adjacency.lean) exposes both quantities explicitly—`M.upperSum = ∑_{i < j} m_{ij}` (Definition 3.5's $\frac{1}{2}\sum_{i,j} m_{ij}$) and `M.deg = ∑_{i, j} m_{ij}`—related by `AdjacencyMatrix.deg_eq_two_mul_upperSum` (`M.deg = 2 * M.upperSum`), with `adjMatricesOfDeg m k` indexing `{M | M.upperSum = k}` (`mem_adjMatricesOfDeg_iff_upperSum`).

---

### 3. Binomial Coefficients Instead of Descending Factorials in Corollary 4.2 (Eq. (4.7)) and Corollary 5.1 (Eq. (5.8))

- **Source location**: `main.tex:1533-1556` (Corollary 4.2, Eq. (4.7)) and `main.tex:1894-1925` (Corollary 5.1, Eq. (5.8)).
- **Discrepancy**: Differentiating the Wick power $:x_i^{n_i}:_K$ (Corollary 4.1 / Eq. (4.4)) $\alpha_i$ times obeys the Appell law
  $$\partial_i^{\alpha_i} (:x_i^{n_i}:_K) = n_i^{\underline{\alpha_i}}\, :x_i^{n_i - \alpha_i}:_K = \frac{n_i!}{(n_i - \alpha_i)!}\, :x_i^{n_i - \alpha_i}:_K$$
  for $\alpha_i \le n_i$ (and $0$ for $\alpha_i > n_i$). Both Eq. (4.7) and its field-level counterpart Eq. (5.8) substitute $\binom{n_i}{\alpha_i}$ in place of the descending factorial $n_i^{\underline{\alpha_i}} = \alpha_i! \binom{n_i}{\alpha_i}$, omitting the factor $\prod_{i=1}^d \alpha_i!$.
- **Formal counterexamples**:
  - Function level: [`cor4_2_source_formula_false`](Papers/arxiv_1908_09666/WickExpectation.lean) sets $d = 2$, $\mathcal{A} = \mathbb{R}$, $K = 0$, $K^{(1)} = \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr)$, $K^{(2)} = 0$, and $n = (2, 2)$: at $\hbar^2$ evaluated at $x = 0$, the true coefficient is $2$ while the source formula [`sourceCor4_2Rhs`](Papers/arxiv_1908_09666/WickExpectation.lean) gives $1/2$.
  - Field level: [`cor5_1_source_formula_false`](Papers/arxiv_1908_09666/FieldFunctionalWick.lean) gives the analogous field counterexample on $X = \mathbb{R}$, $d = 2$, $K = 0$, $K^{(1)} \equiv 1$, $K^{(2)} = 0$, $n = (2, 2)$, $\varphi(x) = e^{-x^2}$, $x = (0, 0)$ ($2$ vs. $1/2$).
- **Repaired formulations**: [`wick_theorem_wickPow`](Papers/arxiv_1908_09666/WickExpectation.lean), [`wick_theorem_wickPow_coeff`](Papers/arxiv_1908_09666/WickExpectation.lean), and [`fieldWickMonomialStar_coeff`](Papers/arxiv_1908_09666/FieldFunctionalWick.lean) prove the exact identities with `(n i).descFactorial (M.rowSum i)`.

---

### 4. Missing $\prod_{i=1}^d n_i!$ Factor and Implicit $K = 0$ Assumption in Wick Expectations (Section 4 Definition 4.2, Eqs. (4.8)–(4.9); Section 5 Definition 5.3, Eq. (5.9))

- **Source location**: `main.tex:1582-1608` (Definition 4.2, Eq. (4.8) at `main.tex:1593-1595` and Eq. (4.9) at `main.tex:1598-1602`) and `main.tex:1931-1949` (Definition 5.3, Eq. (5.9) at `main.tex:1936-1942`).
- **Discrepancy**:
  1. Carrying the binomial discrepancy from Eqs. (4.7) and (5.8) into the top $\hbar^m$ coefficient ($2m = \sum_{i=1}^d n_i$), Eq. (4.9) and Eq. (5.9) omit the factor $\prod_{i=1}^d n_i!$ from the right-hand side.
  2. Both formulas also evaluate only the $K = 0$ case (omitting diagonal self-contraction powers $K_{ii}^{r_i}$ coming from $:x_i^{n_i}:_K$ or $:\varphi^{n_i}(\mathbf{x}_i):_K$ when $K_{ii} \neq 0$; see Item 5 below).
  3. Minor boundary typos also appear in Definition 4.2: `main.tex:1586` starts the polynomial expansion of the Wick monomial at $k = 1$ rather than $k = 0$ (whose constant term is $\prod_i :x_i^{n_i}:_K$), and `main.tex:1605` writes the zero-expectation condition as $n_1 + \cdots + n_d > 2m$ instead of odd sum / non-admissibility.
- **Formal counterexamples**:
  - Function level: [`def4_2_source_formula_ne_wickExpectation`](Papers/arxiv_1908_09666/WickExpectation.lean) proves at $d = 2$, $K = 0$, $K^{(1)} = \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr)$, $n = (2, 2)$ that the top $\hbar^2$ expectation is $2$, whereas Eq. (4.9) ([`sourceWickExpectationFormula`](Papers/arxiv_1908_09666/WickExpectation.lean)) gives $1/2$.
  - Field level: [`def5_3_source_formula_ne_fieldWickExpectation`](Papers/arxiv_1908_09666/FieldFunctionalWick.lean) proves on $X = \mathbb{R}$, $d = 2$, $K = 0$, $K' \equiv 1$, $n = (2, 2)$, $x = (0, 0)$ that `fieldWickExpectation K K' n x = 2`, whereas Eq. (5.9) ([`sourceFieldDef5_3Formula`](Papers/arxiv_1908_09666/FieldFunctionalWick.lean)) gives $1/2$.
- **Repaired formulations**: [`wickExpectation`](Papers/arxiv_1908_09666/WickExpectation.lean), [`wickExpectation_zero_eq`](Papers/arxiv_1908_09666/WickExpectation.lean), [`fieldWickExpectation`](Papers/arxiv_1908_09666/FieldFunctionalWick.lean), and [`fieldWickExpectation_zero_eq`](Papers/arxiv_1908_09666/FieldFunctionalWick.lean) define the expectation via the true top $\hbar^{(\sum n_i)/2}$ coefficient (for even $\sum n_i$, and $0$ for odd $\sum n_i$, matching Eq. (4.8)) and establish the exact $K = 0$ formula carrying $\prod_{i=1}^d n_i!$.

---

### 5. Non-Vanishing Expectation Characterization Requires $K = 0$ and Off-Diagonal Non-Cancellation (Section 4 Proposition 4.3; Section 5 Definition 5.3)

- **Source location**: `main.tex:1626-1629` (Proposition 4.3) and `main.tex:1931-1949` (Definition 5.3).
- **Discrepancy**: Proposition 4.3 asserts unconditionally that the Wick-monomial expectation is non-zero if and only if $(n_1, \dots, n_d)$ is admissible (and Definition 5.3 sets the field Wick expectation to $0$ outside admissible sequences despite defining the expectation as the top $\hbar^m$ coefficient). This equivalence can fail in both directions without extra assumptions on $K$ and $K^{(1)}$:
  1. When $K \neq 0$ (even with both $K$ and $K^{(1)}$ symmetric and $K^{(1)}$ off-diagonally nonzero), diagonal contractions inside $:x_i^{n_i}:_K$ can make a non-admissible positive sequence have non-zero $\hbar^{(\sum n_i)/2}$ coefficient.
  2. When $K^{(1)} = 0$, an admissible sequence with $n_i > 0$ has expectation $0$.
  3. Even when $K = 0$, $K^{(1)}$ is symmetric, and every off-diagonal entry $K^{(1)}_{ij}$ ($i \neq j$) is nonzero, signed entries can cancel across distinct matchings of the same degree sequence.
- **Formal counterexamples**:
  - [`prop4_3_nonzero_of_nonadmissible_diag`](Papers/arxiv_1908_09666/WickExpectation.lean) and [`def5_3_nonzero_of_nonadmissible_diag`](Papers/arxiv_1908_09666/FieldFunctionalWick.lean): for $d = 2$, $n = (3, 1)$ (positive and non-admissible since $2 \cdot 3 > 4$), symmetric $K \equiv 1$, and symmetric off-diagonal-nonzero $K^{(1)} = 1$, the $\hbar^2$ expectation equals $3 \neq 0$.
  - [`prop4_3_zero_of_admissible_zero_prop`](Papers/arxiv_1908_09666/WickExpectation.lean): for $d = 2$, $n = (1, 1)$ is admissible, yet `wickExpectation 0 0 ![1, 1] = 0`.
  - [`prop4_3_zero_of_admissible_nonzero_offdiag`](Papers/arxiv_1908_09666/WickExpectation.lean): for $d = 4$, $n = (1, 1, 1, 1)$ is admissible, $K = 0$, and $K^{(1)}$ is symmetric with $K^{(1)}_{03} = -2$ and all other off-diagonal entries $1$ (so every off-diagonal entry is nonzero), yet the three matchings sum to $1 \cdot 1 + 1 \cdot 1 + (-2) \cdot 1 = 0$.
- **Repaired formulations**: [`wickExpectation_ne_zero_iff_isAdmissibleSeq`](Papers/arxiv_1908_09666/WickExpectation.lean) and [`fieldWickExpectation_ne_zero_iff_isAdmissibleSeq`](Papers/arxiv_1908_09666/FieldFunctionalWick.lean) prove non-vanishing iff admissibility under `K = 0` and strict positivity of off-diagonal propagators ($0 < K^{(1)}_{ij}$ for $i < j$).

---

### 6. Inductive Step in the Proof of Theorem 4.2 (Section 4, Theorem 4.2)

- **Source location**: `main.tex:1633-1701` (Theorem 4.2), specifically `main.tex:1676-1700` (case $n_1 > n_{d+1}$).
- **Discrepancy**: Given a sorted positive sequence $n_1 \ge \cdots \ge n_{d+1} > 0$ with even sum and $2n_i \le \sum_{j=1}^{d+1} n_j$, when $n_1 > n_{d+1}$ the proof sets $n'_1 = n_1 - n_{d+1}$ and claims (`main.tex:1681-1682`, writing `"condition (4.11)"`) that the $d$-term sequence $(n'_1, n_2, \dots, n_d)$ still satisfies the dominance condition $2n'_i \le n'_1 + n_2 + \cdots + n_d$. This implication fails when $n_1$ is tied with $n_2$ and $n_{d+1}$ is large enough that $2 n_2 > (n_1 - n_{d+1}) + n_2 + \cdots + n_d$.
- **Formal counterexample**: [`counterexample_thm4_2_induction_step`](Papers/arxiv_1908_09666/AdmissibleSeq.lean) checks $n = (3, 3, 2)$ ($d + 1 = 3$): all hypotheses hold ($3 \ge 3 \ge 2 > 0$, $3 > 2$, sum $8$ is even, $2 n_i \le 8$), yet $n' = (3 - 2, 3) = (1, 3)$ violates $2 \cdot 3 \le 1 + 3$ and is not admissible.
- **Repaired proof**: Theorem 4.2 itself is completely true as stated. [`AdmissibleSeq.lean`](Papers/arxiv_1908_09666/AdmissibleSeq.lean) supplies two sound proofs under standard Lean axioms: [`isAdmissibleSeq_iff_even_sum_and_two_mul_le`](Papers/arxiv_1908_09666/AdmissibleSeq.lean) (strong induction on $\sum_i n_i$ decrementing two maximal entries by $1$, without assuming $n_i > 0$) and [`isAdmissibleSeq_of_twoRowSSYT`](Papers/arxiv_1908_09666/AdmissibleSeq.lean) (formalizing the preprint's combinatorial two-row semistandard Young tableau construction in `main.tex:1703-1743` / Table 2).
