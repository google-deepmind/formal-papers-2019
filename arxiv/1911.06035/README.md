# Formalization of `arXiv:1911.06035`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mongkhon Tuntapthai, *"A note on second order linear functional equations
in random normed spaces"* (`arXiv:1911.06035`).

## Source & Attribution

- **Title**: *A note on second order linear functional equations in random normed spaces*
- **Author(s)**: Mongkhon Tuntapthai
- **Copyright**: Copyright © 2019 Mongkhon Tuntapthai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1911.06035 (`arXiv:1911.06035v1`); arXiv math.PR (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, constructions, and theorems in `Papers.arxiv_1911_06035` are proved with zero
  `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- Canonical carriers and background results are reused from `PaperLib.Order.Lattice`
  (`TNorm`, `TNorm.godel`, `TNorm.nary`), `PaperLib.Analysis.ProbabilisticNorm`
  (`IsProbDistFun`, `IsProbabilisticNorm`, `normProbNorm`, `pnsTopology`),
  `PaperLib.Topology.ProbabilisticMetricSpace` (`TauConvergesTo`, `IsCauchySeq`, `IsComplete`),
  and `TauCeti.Probability.Distributions.Gaussian` (`gaussianReal`, `cdf_gaussianReal_*`).
- **Corollary Discrepancy Note (`L451`)**: In the source paper's normal-distribution Corollary
  (`L451`), the literal upper integration limit is printed as $\gamma(t - x)$ rather than
  $\gamma t - x = \varphi_x(\gamma t)$. We formally refute the literal $\gamma(t - x)$ bound on
  the complete RN-space $(\mathbb{R}, \mathrm{stepRN}, T_M)$ in
  `Papers.arxiv_1911_06035.corollary_literal_false` and prove the repaired Corollary with upper
  limit $\gamma t - x$ in `Papers.arxiv_1911_06035.corollary_repaired`. See
  [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_1911_06035.lean](Papers/arxiv_1911_06035/) | Root re-export of all paper modules |
| [Defs.lean](Papers/arxiv_1911_06035/Defs.lean) | $D^+$ (`IsPosDistFun`), $\varepsilon_0$ (`epsZero`), equation (1.1) (`IsSecondOrderLinearEq`), scaling factor `gamma`, Vieta identities, RN-convergence/Cauchy/completeness bridges, and shifted normal distribution `normalShiftDist` |
| [MainTheorem.lean](Papers/arxiv_1911_06035/MainTheorem.lean) | `branchSeq`, `branchLimit`, `(2.2)`–`(2.7)`, Theorem 2.1 (`theorem_2_1`), uniqueness (`theorem_2_1_unique`), `isRNComplete_normProbNorm_real`, and `nonvacuity_theorem_2_1` |
| [CorollaryAndRemark.lean](Papers/arxiv_1911_06035/CorollaryAndRemark.lean) | Repaired Corollary (`corollary_repaired`), complete step RN-space `(ℝ, stepRN, TNorm.godel)`, literal Corollary refutation (`corollary_literal_false`), `remark_quadratic_roots`, and `remark_nonunique_of_outside_unit_disk` |
| [Formalization Notes](#formalization-notes) | Statement discrepancy in the Corollary (`L451`) and minor typographical notes |

## Key Formalized Results

- `Papers.arxiv_1911_06035.theorem_2_1`: Hyers–Ulam stability of
  $F(x) = p F(x - 1) - q F(x - 2)$ in any complete RN-space $(X, \mu, T_M)$ when $x^2 - px + q = 0$
  has distinct real roots $\alpha, \beta$ satisfying $0 < |\beta| < |\alpha| < 1$.
- `Papers.arxiv_1911_06035.theorem_2_1_unique`: Uniqueness of the approximating exact solution
  $F$ under the contraction hypotheses of Theorem 2.1.
- `Papers.arxiv_1911_06035.nonvacuity_theorem_2_1`: Joint inhabitation of all hypotheses of
  Theorem 2.1 on the complete RN-space $(\mathbb{R}, \mathrm{normProbNorm}\,\mathbb{R}, T_M)$.
- `Papers.arxiv_1911_06035.corollary_repaired`: Repaired normal-distribution Corollary with
  upper limit $\gamma t - x$.
- `Papers.arxiv_1911_06035.corollary_literal_false`: Disproof of the literal published
  Corollary (`L451`, upper limit $\gamma(t - x)$) under standard Lean axioms.
- `Papers.arxiv_1911_06035.remark_quadratic_roots` and
  `Papers.arxiv_1911_06035.remark_nonunique_of_outside_unit_disk`: Quadratic roots formula and
  explicit non-uniqueness witness outside $0 < |\beta| < |\alpha| < 1$ on
  $(\mathbb{R}, \mathrm{normProbNorm}\,\mathbb{R}, T_M)$.

## Formalization Notes

Source file:
`A_note_on_second_order_linear_functional_equations_in_random_normed_spaces.tex`
(`arXiv:1911.06035`).

### 1. Statement Discrepancy in the Corollary (`L451`)

- **Compiled TeX location**: Section 2, Corollary (`L440–458`, specifically `L451`).
- **Source statement**: After defining (for $x \in \mathbb{R}$ and $t > 0$, `L423–428`)
  $$\varphi_x(t) := \frac{1}{\sqrt{2\pi}} \int_{-\infty}^{t - x} e^{-u^2/2}\,du$$
  and applying Theorem 2.1, whose conclusion (`L190–195`) reads
  $\mu_{f(x) - F(x)}(t) \ge \varphi_x(\gamma t)$, line `L451` writes
  $$\mu_{f(x) - F(x)}(t) \ge \frac{1}{\sqrt{2\pi}} \int_{-\infty}^{\gamma(t - x)} e^{-u^2/2}\,du$$
  in place of $\varphi_x(\gamma t) = \frac{1}{\sqrt{2\pi}} \int_{-\infty}^{\gamma t - x} e^{-u^2/2}\,du$.
- **Counterexample (`Papers.arxiv_1911_06035.corollary_literal_false`)**:
  The literal inequality with upper integration limit $\gamma(t - x)$ does not hold in general.
  Equip $\mathbb{R}$ with the step-valued probabilistic norm
  $$\mathrm{stepRN}(y, t) = \begin{cases} 0 & \text{if } t \le 0, \\ 1/2 & \text{if } 0 < t \le |y|, \\ 1 & \text{if } |y| < t, \end{cases}$$
  and the minimum t-norm $T_M$, proved to be a complete Šerstnev RN-space in
  `isProbabilisticNorm_stepRN_godel` and `isRNComplete_stepRN`. Taking $p = 3/4$, $q = 1/8$,
  $\alpha = 1/2$, $\beta = 1/4$ (so $\gamma = 3/16$), and $f(x) = \max(0, x) + \frac{3}{4}\max(0, x - 1)$
  (`counterexampleFun`), `counterexampleFun_satisfies_hyp` verifies the Corollary's hypothesis for
  all $x \in \mathbb{R}$ and $t > 0$. Any exact solution $F$ of (1.1) satisfying the literal bound
  with upper limit $\gamma(t - x)$ must vanish for $x \le 0$ (`F(0) = F(-1) = 0`), hence
  $F(1) = F(2) = 0$ by (1.1), giving
  $\mathrm{stepRN}(f(2) - F(2), 5/2) = \mathrm{stepRN}(11/4, 5/2) = 1/2 < \Phi\bigl(\tfrac{3}{16}(5/2 - 2)\bigr)$,
  contradicting `L451`.
- **Repaired statement (`Papers.arxiv_1911_06035.corollary_repaired`)**:
  Replacing $\gamma(t - x)$ by $\gamma t - x$ recovers the exact consequence of Theorem 2.1 for
  $\varphi_x = \mathrm{normalShiftDist}\,x$.

### 2. Minor Typographical Notes

These local typographical slips in the compiled TeX do not affect any theorem statement and are
corrected silently in the formalization:

- **`L262`**: The last argument of $T_M(\varphi_{x-n}(t), \varphi_{x-n-1}(t), \dots, \varphi_{x-n-m-1}(t))$
  is printed as $\varphi_{x-n-m-1}(t)$ instead of $\varphi_{x-n-m+1}(t)$ (corresponding to the
  summand $G_{n+m-1}(x) - G_{n+m}(x)$ on `L259`).
- **`L276`**: "In view of (`\ref{eq2.2}`), we set $n=0$ and take $m$ to the infinity" refers to
  equation `(\ref{eq2.3})` (`L239–267`) rather than `(\ref{eq2.2})`.
- **`L395`**: The subscript $\frac{-\beta}{\beta - \alpha}[f(x) - \alpha f(x - 1) - H(x)]$ has
  $\beta - \alpha$ in the denominator instead of $\alpha - \beta$ (compare `-\frac{\beta}{\alpha - \beta}` on `L377`).
- **`L461`**: `0<\beta |<1` omits the opening absolute-value bar (`0 < |\beta| < 1`).
