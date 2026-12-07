# Some Approximation Properties of New Families of Positive Linear Operators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Prashantkumar Patel, *Some Approximation Properties of New Families of
Positive Linear Operators* (`arXiv:1904.08635v1`, *FILOMAT*).

## Formalization Notes

Formalization notes for compiled statements in Prashantkumar Patel, *Some Approximation Properties
of New Families of Positive Linear Operators* (`arXiv:1904.08635v1`, *FILOMAT*; source file
`Family_of_New_Positive_Linear_Operators_for_arxis.tex`).

### 1. Lemma 4 (Section 3, lines 296–303): $\phi(x)$ vs. $\phi^2(x)$

- **Source location**: Section 3, Lemma 4 (lines 296–303).
- **Note**: The display inequality in Lemma 4 writes
  $$P_n^{[\beta]}(\varphi_x^2, x) \leq \frac{3 + n}{n(1 - \beta)^4}\left(\phi(x) + \frac{1}{n}\right),$$
  where $\phi^2(x) = x(1 + x)$, replacing $\phi^2(x)$ by $\phi(x) = \sqrt{x(1 + x)}$. Line 316 of the
  proof derives the bound with $\phi^2(x) + \frac{1}{n}$, and Theorem 2 (line 365) uses
  $\delta^2(x) = \phi^2(x) + \frac{1}{n}$.
- **Counterexample**: At $n = 2 > 1$, $\beta = 1/2 \in (0, 1)$, and $x = 100 \geq 0$, Lemma 3 item 2
  gives $P_2^{[1/2]}((t - 100)^2, 100) = 10000 + 600 + 4 = 10604$, whereas
  $\frac{3 + 2}{2(1 - 1/2)^4}(\sqrt{100 \cdot 101} + 1/2) = 40(\sqrt{10100} + 0.5) < 4060$.
  Formalized in `Papers.arxiv_1904_08635.lemma4_sqrt_counterexample`
  (`Papers/arxiv_1904_08635/MomentBounds.lean`).
- **Formalized statement**: Replacing $\phi(x)$ by $\phi^2(x) = x(1 + x)$ gives the sharp inequality
  `Papers.arxiv_1904_08635.patelOpEval_central_two_le_sharp` and the Lemma 4 bound
  `Papers.arxiv_1904_08635.patelOpEval_central_two_le`
  (`Papers/arxiv_1904_08635/MomentBounds.lean`).

### 2. Lemma 5 (Section 4.4, lines 685–687): Omitted Denominator Powers and Constant Term

- **Source location**: Section 4.4, Lemma 5 (lines 685–687).
- **Note**: The display inequality in Lemma 5 writes
  $$P_n^{[\beta]}((t - x)^4, x) \leq \frac{267(x + x^2 + x^3 + x^4)}{n^4(1 - \beta)^8},$$
  dropping the denominators $1, n, n^2, n^3$ on the $x^4, x^3, x^2, x$ terms and omitting the
  positive constant term $\frac{105}{n^4(1 - \beta)^8}$ present in lines 692–695 of its proof.
  Consequently, the displayed $O(1/n^4)$ upper bound fails both at $x = 0$ and asymptotically for
  every $x > 0$ (even at $\beta = 0$, where $P_n^{[0]}((t - x)^4, x) = 3 x^2 / n^2 + x / n^3$ decays
  as $\Theta(1/n^2)$ rather than $O(1/n^4)$, e.g. at $x = 1$, $\beta = 0$, $n = 100$).
- **Counterexample**: At $n = 1$, $\beta = 1/2 \in (0, 1)$, and $x = 0 \geq 0$, the displayed right-hand
  side vanishes while $P_1^{[1/2]}(t^4, 0) = 3776 > 0$. Formalized in
  `Papers.arxiv_1904_08635.lemma5_n4_counterexample` (`Papers/arxiv_1904_08635/MomentBounds.lean`).
- **Formalized statement**: Retaining the individual powers of $n$ and the constant term from lines
  692–695 gives
  $$P_n^{[\beta]}((t - x)^4, x) \leq \frac{x^4}{(1 - \beta)^4} + \frac{10 x^3}{n(1 - \beta)^5} + \frac{45 x^2}{n^2(1 - \beta)^6} + \frac{105 x}{n^3(1 - \beta)^7} + \frac{105}{n^4(1 - \beta)^8},$$
  formalized in `Papers.arxiv_1904_08635.patelOpEval_central_fourth_le`
  (`Papers/arxiv_1904_08635/MomentBounds.lean`).

### 3. Theorem 4 (Section 4.2, lines 519–531 & 564–569): Small-Norm Condition inside $\sqrt{\cdot}$

- **Source location**: Section 4.2, Theorem 4 (lines 519–531) and proof step `(4.14)` (lines 564–569).
- **Note**: In `(4.14)`, bounding $\phi^2(x) + \frac{1}{n} \leq 1 + a + a^2$ by
  $K = 6 M_f (1 + a^2)(1 + a + a^2)$ inside the square root requires $6 M_f (1 + a^2) \geq 1$.
  When $6 M_f (1 + a^2) < 1$, replacing $1 + a + a^2$ by $K$ inside $\sqrt{\cdot}$ underestimates
  the $\frac{1}{\delta}\sqrt{P_n^{[\beta]}((t - x)^2, x)}$ factor in `(4.13)`.
- **Counterexample**: At $n = 100$, $\beta = 0$, $a = 1$, and $x = 1$, taking the continuous triangular
  spike $f(t) = 10^{-10} \max(0, 1 - 10^4 |t - 1|)$ gives $\|f\|_{x^2} = 5 \cdot 10^{-11}$,
  $K = 1.8 \cdot 10^{-9}$, $|P_{100}^{[0]}(f, 1) - f(1)| = 10^{-10}(1 - \frac{100^{100}}{100!} e^{-100}) > 9.6 \cdot 10^{-11}$,
  whereas the literal formula right-hand side is
  $1.8 \cdot 10^{-11} + 2 \omega_2(f, \sqrt{1.8 \cdot 10^{-11}}) < 3.5 \cdot 10^{-11}$.
  Formalized (with the analogous slope-$200$ triangular spike at $\varepsilon = 10^{-10}$) in
  `Papers.arxiv_1904_08635.theorem4_small_norm_counterexample`
  (`Papers/arxiv_1904_08635/RateAndVoronovskaya.lean`).
- **Amended statements**: Using $\max(1 + a + a^2, K)$ inside the square root yields the unconditional
  bound `Papers.arxiv_1904_08635.abs_patelOpIci_sub_le_rate` (and uniform bound
  `Papers.arxiv_1904_08635.sSup_patelOpIci_sub_le_rate`), while the literal Theorem 4 formula holds
  whenever $1 \leq 6 \|f\|_{x^2} (1 + a^2)$
  (`Papers.arxiv_1904_08635.abs_patelOpIci_sub_le_rate_of_one_le`,
  `Papers/arxiv_1904_08635/RateAndVoronovskaya.lean`).

### 4. Theorem 6 (Section 4.4, lines 699–705 & 714–738): Decay Rates on $\beta_n$

- **Source location**: Section 4.4, fourth-moment remark (lines 699–700), Theorem 6 (lines 701–705),
  and lines 714, 731–737 of its proof.
- **Note**: Theorem 6 assumes only $0 \leq \beta_n < 1$ and $\lim_{n \to \infty} \beta_n = 0$,
  concluding $\lim_{n \to \infty} n (P_n^{[\beta_n]}(f, x) - f(x)) = \frac{x}{2} f''(x)$ for all $x > 0$.
  By Lemma 3,
  $$n P_n^{[\beta_n]}(t - x, x) = \frac{x \cdot n \beta_n}{1 - \beta_n} + \frac{\beta_n}{(1 - \beta_n)^2},$$
  so the first-derivative contribution vanishes for $x > 0$ and $f'(x) \neq 0$ if and only if
  $\lim_{n \to \infty} n \beta_n = 0$. Separately, for the companion fourth-moment remark on lines
  699–700 ($\lim_{n \to \infty} n^2 P_n^{[\beta_n]}((t - x)^4, x) = 3 x^2$ for $x > 0$), Lemma 3
  item 4 shows that the sharp necessary and sufficient condition is $\lim_{n \to \infty} n \beta_n^2 = 0$;
  thus bare $\beta_n \to 0$ fails there too (e.g. at $\beta_n = 1 / \sqrt{n + 2}$, where
  $n \beta_n^2 \to 1$ and the limit exceeds $3 x^2$), while $\lim_{n \to \infty} n \beta_n = \ell$
  suffices for any finite $\ell$ (including $\ell \neq 0$).
- **Counterexample**: For $f(t) = t$ ($f'(1) = 1$, $f''(1) = 0$), $x = 1 > 0$, and $\beta_n = \frac{1}{n + 2}$,
  we have $0 \leq \beta_n < 1$ and $\lim_{n \to \infty} \beta_n = 0$, yet
  $\lim_{n \to \infty} n (P_{n+1}^{[\beta_n]}(f, 1) - f(1)) = 1 \neq 0 = \frac{1}{2} f''(1)$.
  Formalized in `Papers.arxiv_1904_08635.voronovskaya_beta_tendsto_zero_counterexample`
  (`Papers/arxiv_1904_08635/RateAndVoronovskaya.lean`).
- **Amended statements**: Under $\lim_{n \to \infty} n \beta_n = \ell$,
  $\lim_{n \to \infty} n (P_{n+1}^{[\beta_n]}(f, x) - f(x)) = \ell x f'(x) + \frac{x}{2} f''(x)$
  (`Papers.arxiv_1904_08635.tendsto_patelOpEval_voronovskaya_of_tendsto_mul`), specializing to
  $\frac{x}{2} f''(x)$ when $\lim_{n \to \infty} n \beta_n = 0$
  (`Papers.arxiv_1904_08635.tendsto_patelOpEval_voronovskaya`,
  `Papers/arxiv_1904_08635/RateAndVoronovskaya.lean`).

### 5. Equations `(1.5)`–`(1.6)`, Lemma 1, and `(2.3)`–`(2.6)` (lines 149–206): $|\beta| < 1$ vs. $|\beta| e^{1 - \beta} < 1$

- **Source location**: Section 1, equations `(1.5)`–`(1.6)` (lines 149–159), and Section 2,
  Lemma 1 (lines 167–174) and closed forms `(2.3)`–`(2.6)` for $S(1, \alpha, \beta)$ through
  $S(4, \alpha, \beta)$ (lines 184–206).
- **Note**: Evaluating Lagrange's series `(1.2)` at $z = 1$ with $u = z e^{-\beta z} = e^{-\beta}$
  requires $|\beta u| = |\beta| e^{-\beta} < e^{-1}$ (line 146, misprinted as $a^{-1}$), i.e.,
  $|\beta| e^{1 - \beta} < 1$, which corresponds to $\beta \in (-W(1/e), 1)$ where
  $-W(1/e) \approx -0.27846$. By Stirling's formula, the $k$-th summand of $S(r, \alpha, \beta)$
  has asymptotic modulus proportional to $k^{r - 1/2} (|\beta| e^{1 - \beta})^k$, so for
  $-1 < \beta \leq -W(1/e)$ the series diverges despite satisfying $|\beta| < 1$ (note that Section 2
  line 166 restricts the operators themselves to $0 \leq \beta < 1$, where $\beta e^{1 - \beta} < 1$
  always holds).
- **Counterexample**: At $\alpha = 1 > 0$ and $\beta = -1/2$ ($|\beta| = 1/2 < 1$, $|\beta| e^{1 - \beta} = \frac{1}{2} e^{3/2} > 1$),
  the absolute summands $|(1 - k/2)^{k+r} / k! \cdot e^{k/2 - 1}|$ diverge geometrically to $+\infty$
  for every $r \in \mathbb{N}$. Formalized in
  `Papers.arxiv_1904_08635.tendsto_abs_abelTerm_neg_half_atTop`,
  `Papers.arxiv_1904_08635.not_summable_abelPowerSum_neg_half`,
  `Papers.arxiv_1904_08635.not_summable_patelWeight_neg_half`,
  `Papers.arxiv_1904_08635.abel_eq4_neg_half_counterexample`, and
  `Papers.arxiv_1904_08635.abelPowerSum_one_neg_half_counterexample`
  (`Papers/arxiv_1904_08635/SharpAbelDomain.lean`).
- **Amended statements**: Under the sharp Lagrange-inversion condition $|\beta| < 1$ and
  $|\beta| e^{1 - \beta} < 1$ (which holds for all $0 \leq \beta < 1$ as well as negative values in
  $(-W(1/e), 0)$ such as $\beta = -1/5$, witnessed by
  `Papers.arxiv_1904_08635.neg_fifth_sharp_domain_witness`), absolute summability, normalization
  `(1.5)`, Lemma 1, and all closed forms `(2.3)`–`(2.6)` hold:
  `Papers.arxiv_1904_08635.summable_abelPowerSum_of_abs_mul_exp_lt_one`,
  `Papers.arxiv_1904_08635.summable_patelWeight_of_abs_mul_exp_lt_one`,
  `Papers.arxiv_1904_08635.abelPowerSum_zero_eq_inv_one_sub_of_abs_mul_exp_lt_one`,
  `Papers.arxiv_1904_08635.tsum_patelWeight_eq_one_of_abs_mul_exp_lt_one`,
  `Papers.arxiv_1904_08635.abelPowerSum_eq_tsum_of_abs_mul_exp_lt_one`, and
  `Papers.arxiv_1904_08635.abelPowerSum_one_of_abs_mul_exp_lt_one` through
  `Papers.arxiv_1904_08635.abelPowerSum_four_of_abs_mul_exp_lt_one`
  (`Papers/arxiv_1904_08635/SharpAbelDomain.lean`).

### 6. Theorem 1 (Section 4, lines 322–327) and Theorem 6 (lines 701–705, 725): Growth Control on $f \in C[0, \infty)$

- **Source location**: Section 4, Theorem 1 (lines 322–327), and Section 4.4, Theorem 6 (lines
  701–705 and proof line 725).
- **Note**: Theorem 1 states $f \in C[0, \infty)$ and Theorem 6 states $f, f', f'' \in C[0, \infty)$
  without growth bounds as $t \to \infty$, and line 725 of the proof of Theorem 6 asserts that the
  squared Peano remainder satisfies $r^2(\cdot, x) \in C_{x^2}^*[0, \infty)$. Because
  $P_n^{[\beta]}(f, x) = \sum_{k=0}^\infty \mathbf{p}_\beta(k, n x) f(k/n)$ sums over all $k \in \mathbb{N}$,
  rapidly growing smooth functions diverge at every $x > 0$, while even for the quartic polynomial
  $f(t) = t^4$ at $x = 1$ we have $r^2(t; 1) = (t - 1)^2(t + 3)^2 \sim t^4 \notin C_{x^2}[0, \infty)$.
- **Counterexamples**: For $f(t) = \exp(\exp(t)) \in C^\infty[0, \infty)$, the series defining
  $P_n^{[\beta]}(f, x)$ diverges to $+\infty$ for every $n \geq 1$, $0 \leq \beta < 1$, and $x > 0$
  (`Papers.arxiv_1904_08635.not_summable_patelOp_expExp`), falsifying unguarded convergence on
  $[1, 2]$ in Theorem 1 (`Papers.arxiv_1904_08635.theorem1_unbounded_growth_counterexample`) and
  the asymptotic limit at $x = 1$ even for $\beta_n = 0$ in Theorem 6
  (`Papers.arxiv_1904_08635.theorem6_unbounded_growth_counterexample`). Failure of
  $r^2(\cdot, 1) \in C_{x^2}[0, \infty)$ for $f(t) = t^4$ is formalized in
  `Papers.arxiv_1904_08635.not_isQuadBounded_peanoRemainder_sq_quartic`
  (`Papers/arxiv_1904_08635/SubexponentialConvergence.lean`).
- **Amended statements**: Every subexponential function (and hence every polynomially bounded
  function $|f(t)| \leq M(1 + t^m)$) has an everywhere summable Patel series for all $n \geq 1$ and
  $0 \leq \beta < 1$ (`Papers.arxiv_1904_08635.summable_patelOpIci_of_subexp`,
  `Papers.arxiv_1904_08635.summable_patelOpIci_of_polyBounded`), and both Theorem 1 and Theorem 6
  hold for all exponentially bounded continuous functions $|f(t)| \leq M e^{A t}$ (and thus for all
  subexponential and polynomially bounded functions, including $t^3$ and $t^4$):
  `Papers.arxiv_1904_08635.tendsto_patelOpIci_uniformOn_Icc_of_expBounded`,
  `Papers.arxiv_1904_08635.tendsto_patelOpIci_uniformOn_Icc_of_subexp`,
  `Papers.arxiv_1904_08635.tendsto_patelOpIci_uniformOn_Icc_of_polyBounded`,
  `Papers.arxiv_1904_08635.tendsto_patelOpIci_cube_uniformOn_Icc`,
  `Papers.arxiv_1904_08635.tendsto_patelOpEval_voronovskaya_of_tendsto_mul_expBounded`,
  `Papers.arxiv_1904_08635.tendsto_patelOpEval_voronovskaya_of_expBounded`,
  `Papers.arxiv_1904_08635.tendsto_patelOpEval_voronovskaya_of_subexp`,
  `Papers.arxiv_1904_08635.tendsto_patelOpEval_voronovskaya_of_polyBounded`, and
  `Papers.arxiv_1904_08635.tendsto_patelOpEval_voronovskaya_pow_four`
  (`Papers/arxiv_1904_08635/SubexponentialConvergence.lean`).

### 7. Theorem 3 (Section 4.1, lines 465–474 & 478): Nonemptiness $E \neq \emptyset$

- **Source location**: Section 4.1, Theorem 3 (lines 465–474) and line 478 of its proof.
- **Note**: Theorem 3 writes "let $E$ be any subset of $[0, \infty)$" without excluding
  $E = \emptyset$. When $E = \emptyset$, the local Lipschitz condition `(4.9)` on
  $[0, \infty) \times E = \emptyset$ holds vacuously for every continuous function $f$ and every
  constant $M_f$ (including $M_f = 0$), while the proof step choosing $x_0 \in \overline{E}$ with
  $|x - x_0| = d(x, E)$ (line 478) requires $E \neq \emptyset$.
- **Counterexample**: For $E = \emptyset$, $f(t) = 10 t$, and $\alpha = 1$, `(4.9)` holds
  vacuously both for $M_f = 0$ and for $M_f = 1$, whereas at $n = 1$, $\beta = 1/2$, and $x = 0$ we
  have $|P_1^{[1/2]}(f, 0) - f(0)| = 20$, violating the displayed inequality. Formalized in
  `Papers.arxiv_1904_08635.theorem3_empty_set_counterexample`
  (`Papers/arxiv_1904_08635/SubexponentialConvergence.lean`).
- **Formalized statement**: Assuming $E \neq \emptyset$ (`E.Nonempty`) yields the local Lipschitz error
  bound `Papers.arxiv_1904_08635.abs_patelOpIci_sub_le_locallyLip`
  (`Papers/arxiv_1904_08635/LocalApproximation.lean`).

## Source & Attribution

- **Title**: *Some Approximation Properties of New Families of Positive Linear Operators*
- **Author(s)**: Prashantkumar Patel
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1904.08635v1 (`arXiv:1904.08635v1`); *FILOMAT*
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, lemmas, and theorems in Sections 1–4.4 of `arXiv:1904.08635v1`
(`Family_of_New_Positive_Linear_Operators_for_arxis.tex`, lines 1–775;
commented-out draft sections in the source `.tex` are excluded) are formalized in Lean 4 under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Parameter domain for auxiliary series**: Equations `(1.5)`–`(1.6)`, Lemma 1, and `(2.3)`–`(2.6)`
  ($S(1)$–$S(4)$) are formalized both for the operator parameter range $0 \leq \beta < 1$ and on the
  sharp Lagrange-inversion convergence domain $|\beta| < 1$, $|\beta| e^{1 - \beta} < 1$
  (`SharpAbelDomain.lean`), alongside formal divergence counterexamples at $\beta = -1/2$, $\alpha = 1$.
- **Operator domain and growth conditions**: Positive linear operator maps are packaged on the
  quadratically weighted Banach space $C_{x^2}[0, \infty)$ (`ContinuousMap.QuadWeightedSpace`) and on
  $C_B[0, \infty)$ (`Set.Ici (0 : ℝ) →ᵇ ℝ`), while Theorem 1 (uniform convergence on $[a, b]$) and
  Theorem 6 (Voronovskaya asymptotic formula) are additionally proved for all polynomially bounded,
  subexponential, and exponentially bounded continuous functions on $[0, \infty)$
  (`SubexponentialConvergence.lean`, covering polynomials of arbitrary degree such as $t^3$ and $t^4$).
- **Statement clarifications and repairs**: Seven display or hypothesis discrepancies in Lemma 4,
  Lemma 5, Theorem 4, Theorem 6, Section 1–2 parameter range $|\beta| < 1$, Section 4 growth
  hypotheses, and Theorem 3's $E \neq \emptyset$ condition are documented in `## Formalization Notes`
  alongside compiling counterexamples to the unguarded statements and proofs of the sharp repaired
  theorems.

## Module & Theorem Map

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1–2, `(1.6)`, $S(r, \alpha, \beta)$ | `Papers/arxiv_1904_08635/AbelWeights.lean` | `patelWeight`, `abelPowerSum`, `summable_abelPowerSum`, `summable_patelWeight` |
| Sec. 1, `(1.3)` (Abel–Jain normalization) | `Papers/arxiv_1904_08635/JainNormalization.lean` | `abel_binomial_identity`, `jain_weight_sum_eq_one` |
| Sec. 1–2, `(1.5)`, `(2.2)` | `Papers/arxiv_1904_08635/AbelNormalization.lean` | `abelPowerSum_step`, `abelPowerSum_zero_eq_inv_one_sub`, `tsum_patelWeight_eq_one` |
| Sec. 2, Lemma 1 & `(2.3)`–`(2.6)` ($S(1)$–$S(4)$) | `Papers/arxiv_1904_08635/AbelClosedForms.lean` | `abelPowerSum_eq_tsum`, `abelPowerSum_one`, `abelPowerSum_two`, `abelPowerSum_three`, `abelPowerSum_four` |
| Sec. 1–2, Sharp $|\beta| e^{1 - \beta} < 1$ domain & $\beta = -1/2$ counterexamples | `Papers/arxiv_1904_08635/SharpAbelDomain.lean` | `not_summable_abelPowerSum_neg_half`, `abel_eq4_neg_half_counterexample`, `summable_abelPowerSum_of_abs_mul_exp_lt_one`, `abelPowerSum_zero_eq_inv_one_sub_of_abs_mul_exp_lt_one`, `abelPowerSum_eq_tsum_of_abs_mul_exp_lt_one`, `abelPowerSum_one_of_abs_mul_exp_lt_one`..`abelPowerSum_four_of_abs_mul_exp_lt_one` |
| Sec. 2–3, `(2.1)`, Lemma 2, Lemma 3 | `Papers/arxiv_1904_08635/OperatorAndMoments.lean` | `patelOpEval`, `patelOpIci`, `patelOpEval_one`, `patelOpEval_id`, `patelOpEval_sq`, `patelOpEval_cube`, `patelOpEval_fourth`, `patelOpEval_central_one`..`fourth` |
| Sec. 3 & 4.4, Lemma 4, Lemma 5 | `Papers/arxiv_1904_08635/MomentBounds.lean` | `patelOpEval_central_two_le`, `patelOpEval_central_fourth_le`, `tendsto_sq_mul_patelOpEval_central_fourth`, `lemma4_sqrt_counterexample`, `lemma5_n4_counterexample` |
| Sec. 3–4, Positive linear operator maps (`→ₚ[ℝ]`) | `Papers/arxiv_1904_08635/OperatorPosMaps.lean` | `continuous_patelOpIci_of_quadBounded`, `isQuadBounded_patelOpIci`, `patelPosLinearMap`, `patelPosLinearMapIcc` |
| Sec. 4 & 4.3, Theorem 1 & Theorem 5 (Weighted approximation) | `Papers/arxiv_1904_08635/KorovkinConvergence.lean` | `tendsto_patelPosLinearMap_quadWeighted`, `tendsto_patelOpIci_uniformOn_Icc`, `tendsto_patelPosLinearMapIcc` |
| Sec. 4.1, Theorem 2 ($K_2$/$\omega_2$) & Theorem 3 (Local $\operatorname{Lip} \alpha$) | `Papers/arxiv_1904_08635/LocalApproximation.lean` | `auxPatelOpIci`, `abs_patelOpIci_sub_le_local_modulus`, `IsLocallyLipOnIci`, `abs_patelOpIci_sub_le_locallyLip` |
| Sec. 4.2 & 4.4, Theorem 4 (Rate on $[0, a]$) & Theorem 6 (Voronovskaya) | `Papers/arxiv_1904_08635/RateAndVoronovskaya.lean` | `abs_patelOpIci_sub_le_rate`, `sSup_patelOpIci_sub_le_rate`, `tendsto_patelOpEval_voronovskaya`, `theorem4_small_norm_counterexample`, `voronovskaya_beta_tendsto_zero_counterexample` |
| Sec. 4, Polynomial/subexponential/exponential growth & domain counterexamples | `Papers/arxiv_1904_08635/SubexponentialConvergence.lean` | `not_summable_patelOp_expExp`, `theorem1_unbounded_growth_counterexample`, `theorem6_unbounded_growth_counterexample`, `not_isQuadBounded_peanoRemainder_sq_quartic`, `theorem3_empty_set_counterexample`, `tendsto_patelOpIci_uniformOn_Icc_of_polyBounded`, `tendsto_patelOpEval_voronovskaya_of_polyBounded` |
