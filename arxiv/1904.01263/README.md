# On some estimates for Erdős–Rényi random graph (`arXiv:1904.01263v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nikolay Kazimirow, *On some estimates for Erdős–Rényi random graph*
(`arXiv:1904.01263v1`), placed in `namespace Papers.arxiv_1904_01263`.

## Source & Attribution

- **Title**: *On some estimates for Erd\"os-R\`enyi random graph*
- **Author(s)**: Nikolay Kazimirow
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1904.01263 (`arXiv:1904.01263v1`); arXiv math.PR (2019)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma (Lemmas 1–15), theorem (Theorems 1–5), abstract asymptotic
formula, and Section 6 consequence in `main.tex` (`arXiv:1904.01263v1`)
is formalized in Lean 4 on canonical `SimpleGraph (Fin n)`, `ProbabilityTheory.erdosRenyiMeasure`,
`ProbabilityTheory.factorialMoment`, `ProbabilityTheory.poissonMeasure`, and `PowerSeries`
carriers. All proofs depend strictly on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

Three minor source discrepancies in `arXiv:1904.01263v1` (Lemma 7 Eq. (11), Theorem 1, and the
intermediate inequality in Section 6 at `main.tex:828`) are documented in
[Formalization Notes](#formalization-notes); for each, both a concrete counterexample to the literal
printed text and the sharp corrected statement are proved under standard Lean axioms, and all
downstream results (including Lemma 7 Eq. (12), Eq. (27), and Theorem 5) hold as stated.

## Module Map

- [`Defs.lean`](Papers/arxiv_1904_01263/Defs.lean): Section 1 definitions (`graphCount`, `connectedGraphCount`,
  `forestCount`, `componentCount`, `componentProb`, `connectedProb`, `isolatedProb`,
  `compFactorialMoment`, `compSubOneFactorialMoment`, polynomial counterparts, SG-functions
  `sgSeries`, `sgA`, `sgB`, `sgBs`, `sgE`, `sgM`, `sgCalM`, `sgPI`, bivariate generating series,
  `sgDom`, `treeBeta`) and **Lemma 4** (`sgSeries_mul`, `sgCoeff_mul`).
- [`BasicRelations.lean`](Papers/arxiv_1904_01263/BasicRelations.lean): Section 2 — **Lemma 1**
  (`graphCount_eq_sum_connectedGraphCount`, `factorial_mul_graphCount_eq_sum`), **Lemma 2**
  (`bivarA_eq_exp_subst_bivarB`, `bivarAs_eq_div_factorial_mul_bivarB_pow`,
  `bivarA_eq_mk_one_add_pow`), **Lemma 3** (`sgA_eq_exp_subst_sgB`,
  `sgBs_eq_div_factorial_mul_sgB_pow`), **Lemma 5** (`connectedProb_recurrence`,
  `sum_choose_mul_connectedProb`), **Lemma 6** (`componentProb_recurrence`), and **Lemma 7**
  (`connectedProb_succ_eq_sum_piAntidiag`, `not_connectedProb_succ_written_three_half`,
  `connectedProb_succ_ge`).
- [`MomentEquations.lean`](Papers/arxiv_1904_01263/MomentEquations.lean): Section 3 — **Lemma 8**
  (`sgM_eq_sgA_mul_sgB_pow`, `sgE_eq_sgA_mul_sgB`), **Lemma 9** (`sgM_eq_sgCalM_add`,
  `sgCalM_eq_sum_sgM`), **Lemma 10** (`derivative_sgM_div_factorial`,
  `derivative_sgCalM_div_factorial`), **Lemma 11** (`sgHat_eq_sgDerivQ_add`), **Lemma 12**
  (`sgHat_sgM_div_factorial`, `sgHat_sgCalM_div_factorial`,
  `sgHat_sgCalM_div_factorial_eq_sgM`, `sgHat_sgCalM_div_factorial_eq_deriv`), and the factorial
  moment recurrence `compSubOneFactorialMomentPoly_succ_recurrence`.
- [`MomentBounds.lean`](Papers/arxiv_1904_01263/MomentBounds.lean): Section 4 — **Lemma 13**
  (`compSubOneFactorialMoment_lemma13`), **Lemma 14** (`compSubOneFactorialMoment_lemma14`,
  `compSubOneFactorialMomentPoly_pred_eq`), monotonicity
  `monotoneOn_compSubOneFactorialMomentPoly`, and `compFactorialMomentPoly_pred_le_add`.
- [`Consequences.lean`](Papers/arxiv_1904_01263/Consequences.lean): Section 5.1 — **Lemma 15**
  (`isBigO_componentProbPoly_sub_forestCount`, `isBigO_connectedProbPoly_sub_treeCount`),
  **Theorem 1** (`isEquivalent_rawMoment`, `tendsto_compSubOneFactorialMomentPoly_nhds_zero`,
  `tendsto_compFactorialMomentPoly_nhds_zero`,
  `not_tendsto_compSubOneFactorialMomentPoly_two_one`), convergence and asymptotics of
  `treeBeta` (`summable_treeBeta`, `tendsto_treeBeta_div_self`, `isEquivalent_treeBeta`), and
  Section 6 isolated-vertex SG-function bounds (`sgPI_eq_sgA_mul_one_sub_exp_neg`,
  `isolatedProb_le`, `mul_connectedProb_le_isolatedProb_succ`, `connectedProb_le_inv`,
  `one_sub_inv_le_isolatedProb`).
- [`AsymptoticsZone2.lean`](Papers/arxiv_1904_01263/AsymptoticsZone2.lean): Section 5.2 — **Theorem 2**
  (`tendsto_compSubOneFactorialMoment_div_zone2_pos`,
  `isEquivalent_compSubOneFactorialMoment_zone2_pos`,
  `tendsto_compSubOneFactorialMoment_div_zone2_zero`,
  `isEquivalent_compSubOneFactorialMoment_zone2_zero`).
- [`AsymptoticsZone3.lean`](Papers/arxiv_1904_01263/AsymptoticsZone3.lean): Section 5.3 — **Theorem 3**
  (`uniform_compSubOneFactorialMomentPoly_zone3`,
  `tendsto_compSubOneFactorialMoment_div_zone3`, `isEquivalent_compSubOneFactorialMoment_zone3`),
  **Theorem 4** (`tendsto_componentProb_poisson`), and Section 5.3 remarks
  (`tendsto_compSubOneFactorialMoment_of_tendsto_mul_pow_zero`,
  `compSubOneFactorialMoment_one_bounds`).
- [`UnifiedAsymptotics.lean`](Papers/arxiv_1904_01263/UnifiedAsymptotics.lean): Continuity of `treeBeta`
  (`continuousOn_treeBeta`), universal bound `mul_p_mul_q_pow_le_exp_neg_one`, Section 6 unified
  all-zone asymptotics (`isEquivalent_compSubOneFactorialMoment_unified`,
  `tendsto_compSubOneFactorialMoment_sub_unified`), and the Abstract universal asymptotic formula
  (`compSubOneFactorialMoment_abstract_asymptotic`).
- [`Theorem5.lean`](Papers/arxiv_1904_01263/Theorem5.lean): Section 6 connectivity threshold bounds
  (`one_sub_compSubOneFactorialMoment_mul_div_le_connectedProb`, `one_sub_two_mul_le_connectedProb`,
  `connectedProb_log_threshold_lower`, `tendsto_connectedProb_exp_neg`), isolated-vertex bounds
  (`isolatedProb_poisson_lower`, `one_sub_isolatedProb_pred_mul_le`,
  `not_one_sub_isolatedProb_self_mul_le`, `one_sub_inv_pred_le_isolatedProb`), and **Theorem 5**
  (`theorem_5_bounds`, `theorem_5_asymptotic_substitution`).

## Formalization Notes

All items below refer to `main.tex` (`arXiv:1904.01263v1`). Each
discrepancy is a localized typographical slip in the preprint; in every case the paper's own
proof method yields the corrected statement, and all downstream results remain true as stated.

### 1. Lemma 7, Equation (11) (`main.tex:312`)

- **Printed statement**:
  $$p_{n+1} = \sum_{s=1}^n \sum_{k_1+\dots+k_s=n} \frac{n!(1-q^{k_1})\dots(1-q^{k_s})}{s!k_1!\dots k_s!} \mathbb{P}\{\nu_n = s\}.$$
- **Discrepancy**: In the proof of Lemma 7 (`main.tex:325`), the displayed series for
  $B' = \sum_{s=0}^\infty \frac{1}{s!}(B(x/q) - B(x))^s$ prints $q^{k(k-1)/2}$ in the denominator
  of the $k$-th term of $B(x/q) - B(x)$, whereas the exact difference
  $B(x/q) - B(x) = \sum_{k=1}^\infty \frac{p_k x^k (1 - q^k)}{k! q^{k(k+1)/2}}$ carries
  $q^{k(k+1)/2}$ (used in `BasicRelations.lean`). Moreover, in extracting the coefficient of $x^n$
  from $B'$, the summand for a composition $(k_1,\dots,k_s)$ of $n$ carries the individual product
  $p_{k_1}\cdots p_{k_s} q^{\binom{n}{2} - \sum_{i=1}^s \binom{k_i}{2}}$ rather than the aggregate
  probability $\mathbb{P}\{\nu_n = s\}$.
- **Counterexample**: At $n = 3$ and $p = 1/2$, the printed right-hand side does not equal $p_4$,
  proved in `Papers.arxiv_1904_01263.not_connectedProb_succ_written_three_half`
  ([`BasicRelations.lean`](Papers/arxiv_1904_01263/BasicRelations.lean)).
- **Sharp repair**: Proved in `Papers.arxiv_1904_01263.connectedProb_succ_eq_sum_piAntidiag`
  (and polynomial form `connectedProbPoly_succ_eq_sum_piAntidiag`), replacing
  $\mathbb{P}\{\nu_n = s\}$ by $p_{k_1}\cdots p_{k_s} q^{\binom{n}{2} - \sum_{i=1}^s \binom{k_i}{2}}$.
  Equation (12) ($p_{n+1} \ge (1 - q^n) p_n$) follows from the $s = 1$ term and holds
  verbatim (`connectedProb_succ_ge`).

### 2. Theorem 1 (`main.tex:589`)

- **Printed statement**: For fixed $n$ and $p \to 0$, for any $s \le n$,
  $$\mathbb{E}(\nu_n - 1)^{\underline{s}} \to n^{\underline{s}}.$$
- **Discrepancy**: As $p \to 0$, the random graph $G(n, p)$ converges in distribution to the empty
  graph with $\nu_n = n$ components, so $\nu_n - 1 \to n - 1$ and the falling factorial moment
  converges to $(n - 1)^{\underline{s}}$ rather than $n^{\underline{s}}$ (while
  $\mathbb{E}\nu_n^{\underline{s}} \to n^{\underline{s}}$).
- **Counterexample**: At $n = 2$ and $s = 1$, $\lim_{p \to 0} \mathbb{E}(\nu_2 - 1)^{\underline{1}} = 1 \ne 2 = 2^{\underline{1}}$,
  proved in `Papers.arxiv_1904_01263.not_tendsto_compSubOneFactorialMomentPoly_two_one`
  ([`Consequences.lean`](Papers/arxiv_1904_01263/Consequences.lean)).
- **Sharp repair**: Proved in
  `Papers.arxiv_1904_01263.tendsto_compSubOneFactorialMomentPoly_nhds_zero` (convergence to
  $(n - 1)^{\underline{s}}$ for $n \ge 1$) together with
  `Papers.arxiv_1904_01263.tendsto_compFactorialMomentPoly_nhds_zero` (convergence of
  $\mathbb{E}\nu_n^{\underline{s}}$ to $n^{\underline{s}}$) and `isEquivalent_rawMoment`
  ($\mathbb{E}\nu_n^s \sim n^s$).

### 3. Section 6 Intermediate Isolated-Vertex Inequality (`main.tex:828`)

- **Printed statement**:
  $$pi_n \ge (1 - pi_n) n q^{n-1}.$$
- **Discrepancy**: Extracting the coefficient of $x^n$ from the SG-function dominance
  $PI \gg (A - PI) x$ (`main.tex:827`) via the convolution formula (Lemma 4) pairs the coefficient
  of $x^{n-1}$ in $A - PI$ with the coefficient of $x^1$ in $x$, yielding
  $pi_n \ge (1 - pi_{n-1}) n q^{n-1}$ rather than $(1 - pi_n) n q^{n-1}$.
- **Counterexample**: At $n = 3$ and $p = 9/10$ ($q = 1/10$), $pi_3 < (1 - pi_3) \cdot 3 \cdot (1/10)^2$,
  proved in `Papers.arxiv_1904_01263.not_one_sub_isolatedProb_self_mul_le`
  ([`Theorem5.lean`](Papers/arxiv_1904_01263/Theorem5.lean)).
- **Sharp repair**: Proved in `Papers.arxiv_1904_01263.one_sub_isolatedProb_pred_mul_le`
  ($pi_n \ge (1 - pi_{n-1}) n q^{n-1}$ for all $n \ge 1$). Both the subsequent bound Eq. (27)
  ($pi_n \ge 1 - \frac{1}{n q^{n-1}}$, `one_sub_inv_pred_le_isolatedProb`) and Theorem 5
  (`theorem_5_bounds`, `theorem_5_asymptotic_substitution`) remain true as stated, proved via the
  exact power-series differential identity on $A - PI$.
