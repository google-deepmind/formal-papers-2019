# Formalization of `arXiv:1904.11370v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> **Shehu Maitama and Weidong Zhao**, *New integral transform: Shehu transform a generalization of
> Sumudu and Laplace transform for solving differential equations*,
> International Journal of Analysis and Applications 17(2), 2019,
> [`arXiv:1904.11370v1`](https://arxiv.org/abs/1904.11370),
> DOI: [`10.28924/2291-8639-17-2019-167`](https://doi.org/10.28924/2291-8639-17-2019-167).

## Scope

This formalization covers all definitions, comparison transforms, theorems, properties,
differential-equation applications (Examples 1–6), and Appendix Table 1–3 entries of
`arXiv:1904.11370v1` (`Template.tex`). All declarations live in
`namespace Papers.arxiv_1904_11370`, are exported by `Papers/arxiv_1904_11370.lean`, and are
proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and no extra axioms or conditional conjectures.

All twelve comparison integral transforms listed in Section 1 and Appendix Table 3 are
formalized: the six Laplace-type transforms (Laplace, Sumudu, natural, Yang, Elzaki, and
Laplace–Carson) are defined and linked directly to the Shehu transform in `Defs.lean`, while the
remaining transforms (normalized Fourier, two-sided Laplace, bilateral z-transform, Mellin,
Hankel, $\mathbb{M}$-transform, and Atangana–Kilicman with its $n = 0$ Laplace reduction) are
formalized in `ComparisonTransforms.lean`. Several typographical and algebraic discrepancies in
`arXiv:1904.11370v1` are repaired and accompanied by machine-checked counterexamples on genuine
carriers in `Errata.lean`; see `## Formalization Notes`.

## Canonical Mathematical Carriers

All definitions and theorems are stated directly on shared upstream carriers:

* **Laplace, Bromwich & harmonic transforms**: `LaplaceTransform.realLaplaceTransform`,
  `LaplaceTransform.laplaceTransform`, `verticalLineIntegral`, `bromwichHalfPlane`,
  `bromwichHalfPlaneReal`, `HasHalfPlaneDecay`, Lerch uniqueness
  `eq_of_laplace_eq_of_continuousOn`, `FourierTransform.fourier` (`𝓕`, via
  `Real.fourier_real_eq_integral_exp_smul`), `mellin`,
  `Complex.HasBilateralZTransformOn` / `Complex.unitImpulse`, and
  `MeasureTheory.hankelTransform`.
* **Piecewise continuity & calculus**: `ProbabilityTheory.IsPiecewiseContinuous`, `deriv`,
  `iteratedDeriv`, `HasDerivAt`, `MeasureTheory.Measure.dirac`, and Bochner integrals on
  `Set.Ioi 0`.
* **Special functions**: `Real.Gamma`, `Real.sineIntegral`, `Real.cosineIntegral`,
  `Real.expIntegralE1`, `Real.cauchyExpIntegral`, `Real.besselI`, `Real.besselJ`, and
  `Real.arctan`.

## Section-to-Module Mapping

| Paper section (`Template.tex`, `arXiv:1904.11370v1`) | Lean module | Main contents |
|---|---|---|
| Section 2, Definition 1 & Laplace-type transform relations (L243–274, Table 3) | `Papers/arxiv_1904_11370/Defs.lean` | `ExpOrderSet`, `IsExpOrderOn`, `IsPiecewiseContinuousOnIci`, `ShehuIntegrable`, `shehuTransform`, `shehuTransformComplex`, `shehuInverse`, `shehuInverseReal`, `shehuTransformMeasure`, and exact identities relating Laplace, Sumudu, natural, Yang, Elzaki, and Laplace–Carson transforms |
| Section 1 & Appendix Table 3 comparison transforms (L82–209, L1388–1409) | `Papers/arxiv_1904_11370/ComparisonTransforms.lean` | Normalized Fourier (`fourierTransform`, Eq. (1.1)), two-sided Laplace (`twoSidedLaplaceTransform`, Eq. (1.2)) and causal/Fourier identities, bilateral z-transform (`bilateralZTransform`), Mellin (`mellinTransform`), Hankel (`hankelTransform`), $\mathbb{M}$-transform (`mTransform`), and Atangana–Kilicman (`atanganaKilicmanTransform`) with its $n = 0$ Laplace/Shehu reductions |
| Section 2, `eq2.1`, `eq2.3`, Theorem 1, Properties 1–2, Theorem 2, spatial Leibniz rules (L243–434) | `Papers/arxiv_1904_11370/MainProperties.lean` | Improper integral convergence, Bromwich inversion & Lerch uniqueness, Theorem 1 (existence and tail bound), Property 1 (linearity), Property 2 (change of scale, repaired), Theorem 2 ($n$-th derivative `eq2.8` and $n = 1, 2, 3$ cases), and $n$-th order spatial Leibniz rules |
| Section 2 linearity example (L327–336) & Section 3 Properties 3–18 (L435–785) | `Papers/arxiv_1904_11370/ElementaryTransforms.lean` | `ExpOrderSet` and `ShehuIntegrable` lemmas, complex master integral formulas, and closed-form Shehu transforms for polynomials, exponentials, trigonometric, hyperbolic, and damped elementary functions (repairing the Section 2 example and Properties 16–17) |
| Appendix Table 1 elementary Shehu entries, Rows 9–10, 13–21, 25–30 (L1342–1363) | `Papers/arxiv_1904_11370/TableElementary.lean` | Closed-form Shehu transforms for the remaining elementary entries in Appendix Table 1 (repairing Rows 16 and 30) |
| Appendix Table 1 Natural, Sumudu, and Laplace comparison columns, Rows 1–21, 25–32 (L1334–1365) | `Papers/arxiv_1904_11370/TableComparison.lean` | Closed-form natural, Sumudu, and Laplace transforms for all 29 elementary rows of Appendix Table 1 (repairing Rows 6, 9, 11, 13, 15, 16, 20, 28, and 30) |
| Appendix Table 1 special functions & distributions, Rows 22–24, 33–35 (L1355–1368) | `Papers/arxiv_1904_11370/SpecialTransforms.lean` | Shehu, natural, Sumudu, and Laplace transforms of $\mathrm{Si}(\alpha t)$, $\mathrm{Ci}(\alpha t)$, $E_1(\beta t)$, $\mathrm{Ei}(\alpha t)$, $I_0(\alpha t)$, $\delta(t - \alpha)$, and $J_0(\alpha t)$ (repairing Rows 22, 23, 24, and 34) |
| Section 4, Applications Examples 1–6 (L790–1040) | `Papers/arxiv_1904_11370/Applications.lean` | Forward Shehu-transform deduction, spatial Dirichlet BVP uniqueness, Lerch uniqueness, and direct solution verification for four ODEs (Examples 1–4, repairing Example 4), the homogeneous heat PDE (Example 5), and the nonhomogeneous wave PDE (Example 6) |
| Source discrepancy counterexamples & non-vacuity checks | `Papers/arxiv_1904_11370/Errata.lean` | Machine-checked counterexamples on genuine carriers for every entry in `## Formalization Notes` and intended-domain non-vacuity checks |

## Formalization Notes

The notes below record typographical and algebraic discrepancies observed in the compiled LaTeX
source (`Template.tex`) of `arXiv:1904.11370v1` (Shehu Maitama and
Weidong Zhao, *New integral transform: Shehu transform a generalization of Sumudu and Laplace
transform for solving differential equations*). Each item below has a machine-checked
counterexample on genuine carriers in `Papers/arxiv_1904_11370/Errata.lean` and a proved repaired
statement in the corresponding formalization module.

---

### 1. Section 1 Fourier-to-Laplace Comparison (`Template.tex`, lines 82–96 and 1395, `arXiv:1904.11370v1`)

* **Printed statement**: Equation `(1.1)` defines the Fourier transform
  $\mathcal{F}[f](\omega) = \frac{1}{\sqrt{2\pi}} \int_{-\infty}^{\infty} e^{-i\omega t} f(t)\,dt$,
  lines 89–91 define $\pounds[f](s) = \int_{-\infty}^{\infty} e^{-st} f(t)\,dt$, lines 93–96 state
  that replacing $i\omega$ with $s$ in Equation `(1.1)` turns the Fourier transform directly into
  the Laplace transform, and Appendix Table 3 Row 1 (line 1395) prints the unilateral integral
  $\int_0^\infty e^{-st} f(t)\,dt$.
* **Note**:
  1. Substituting $i\omega \mapsto s$ in Equation `(1.1)` produces
     $\frac{1}{\sqrt{2\pi}} \int_{-\infty}^{\infty} e^{-st} f(t)\,dt$, omitting the factor
     $\frac{1}{\sqrt{2\pi}}$ relative to lines 89–91.
  2. The two-sided integral on lines 89–91 coincides with the unilateral Laplace transform in
     Table 3 Row 1 only for functions vanishing on $(-\infty, 0)$. For the integrable Gaussian
     $f(t) = e^{-t^2}$ at $\omega = 0$ ($s = 0$), $\mathcal{F}[f](0) = 1/\sqrt{2} \neq \sqrt{\pi}
     = \pounds_{\mathrm{bilat}}[f](0)$ and $\pounds_{\mathrm{bilat}}[f](0) = \sqrt{\pi} \neq
     \sqrt{\pi}/2 = \mathcal{L}[f](0)$.
* **Counterexample**: `Papers.arxiv_1904_11370.erratum_sec1_fourier_to_laplace`
  (`Papers/arxiv_1904_11370/Errata.lean`).
* **Amended theorems**:
  `Papers.arxiv_1904_11370.fourierTransform_eq_inv_sqrt_two_pi_mul_twoSidedLaplace` and
  `Papers.arxiv_1904_11370.twoSidedLaplaceTransform_eq_laplaceTransform_of_eq_zero_Iio`
  (`Papers/arxiv_1904_11370/ComparisonTransforms.lean`).

---

### 2. Section 2 Linearity Example (`Template.tex`, line 334, `arXiv:1904.11370v1`)

* **Printed statement**:
  $$\mathbb{S}[3\cos(t) + 5\sin(2t)] = \frac{3us}{s^2 + u^2} + \frac{5u^2}{s^2 + (2u)^2}.$$
* **Note**: Since $\mathbb{S}[\sin(2t)](s, u) = \frac{2u^2}{s^2 + (2u)^2}$, multiplying by
  $5$ yields numerator $10u^2$, not $5u^2$. At $(s, u) = (1, 1)$, the true value is $7/2$ whereas
  the printed expression evaluates to $5/2$.
* **Counterexample**: `Papers.arxiv_1904_11370.erratum_sec2_linearity_example`
  (`Papers/arxiv_1904_11370/Errata.lean`).
* **Formalized statement**: `Papers.arxiv_1904_11370.shehuTransform_three_cos_add_five_sin_two`
  (`Papers/arxiv_1904_11370/ElementaryTransforms.lean`).

---

### 3. Property 2 and Table 2 Row 4: Change of Scale (`Template.tex`, lines 340–343 and 1384, `arXiv:1904.11370v1`)

* **Printed statement**: For $v(\beta t) \in A$ with $\beta$ an arbitrary constant,
  $$\mathbb{S}[v(\beta t)](s, u) = \frac{u}{\beta} V\!\left(\frac{s}{\beta}, u\right).$$
* **Note**:
  1. Substituting $\eta = \beta t$ into $\int_0^\infty e^{-st/u} v(\beta t)\,dt$ for $\beta > 0$
     gives $\frac{1}{\beta} V(s/\beta, u)$ without the extra factor $u$. For $v(t) = 1 \in A$,
     $\beta = 1$, $s = 1$, $u = 2$, the true transform is $2$ while the printed right-hand side
     gives $4$.
  2. The identity requires $\beta > 0$: for $\beta = -1$ and the smooth exponential-order function
     $v(t) = e^{-2t^2} \in A$, both $\mathbb{S}[v((-1)\cdot)](1, 1)$ and $\mathbb{S}[v](-1, 1)$
     converge to strictly positive values, so $\mathbb{S}[v(-t)](1, 1) > 0 >
     (-1)^{-1}\mathbb{S}[v](-1, 1)$.
* **Counterexamples**: `Papers.arxiv_1904_11370.erratum_property2_scale_factor` and
  `Papers.arxiv_1904_11370.erratum_property2_negative_scale`
  (`Papers/arxiv_1904_11370/Errata.lean`).
* **Formalized statement**: `Papers.arxiv_1904_11370.shehuTransform_comp_mul` and
  `Papers.arxiv_1904_11370.shehuTransform_comp_mul_eq_mul_u`
  (`Papers/arxiv_1904_11370/MainProperties.lean`).

---

### 4. Property 16: Damped Cosine Transform (`Template.tex`, line 697, `arXiv:1904.11370v1`)

* **Printed statement**:
  $$\mathbb{S}[\exp(\beta t)\cos(\alpha t)] = \frac{u(s - \alpha u)}{(s - \beta u)^2 + \alpha^2 u^2}.$$
* **Note**: The numerator contains $s - \alpha u$ instead of $s - \beta u$ (the proof body
  on lines 704–719 uses $s - \beta u$ in the main terms). At $\alpha = 1$, $\beta = 2$, $s = 3$,
  $u = 1$, the true value is $1/2$ while the printed formula yields $1$.
* **Counterexample**: `Papers.arxiv_1904_11370.erratum_property16_numerator`
  (`Papers/arxiv_1904_11370/Errata.lean`).
* **Formalized statement**: `Papers.arxiv_1904_11370.shehuTransform_exp_mul_cos`
  (`Papers/arxiv_1904_11370/ElementaryTransforms.lean`).

---

### 5. Property 17 Display: Difference of Exponentials (`Template.tex`, line 729, `arXiv:1904.11370v1`)

* **Printed statement**: Although the prose on lines 725–726 introduces
  $\frac{\exp(\beta t) - \exp(\alpha t)}{\beta - \alpha}$, the displayed equation on line 729
  (and line 735) prints
  $$\mathbb{S}\!\left[\frac{\exp(\alpha t)}{\beta - \alpha}\right] = \frac{u^2}{(s - \alpha u)(s - \beta u)},$$
  omitting $\exp(\beta t) -$ from the left-hand side. At $\alpha = 1$, $\beta = 2$, $s = 4$,
  $u = 1$, the printed left-hand side evaluates to $1/3$ while the right-hand side evaluates to
  $1/6$.
* **Counterexample**: `Papers.arxiv_1904_11370.erratum_property17_lhs`
  (`Papers/arxiv_1904_11370/Errata.lean`).
* **Formalized statement**: `Papers.arxiv_1904_11370.shehuTransform_exp_sub_exp_div`
  (`Papers/arxiv_1904_11370/ElementaryTransforms.lean`).

---

### 6. Section 4 Example 4: Final Closed-Form Solution (`Template.tex`, line 890, `arXiv:1904.11370v1`)

* **Printed statement**: For the initial value problem
  $v''(t) + 2v'(t) + 5v(t) = e^{-t}\sin(t)$, $v(0) = 0$, $v'(0) = 1$, equation `eq4.19`
  (line 886) correctly derives
  $$V(s, u) = \frac{1}{3}\frac{u^2}{(s+u)^2 + u^2} + \frac{2}{3}\frac{u^2}{(s+u)^2 + (2u)^2},$$
  but line 890 inverts the second term as $\frac{2}{3}e^{-t}\sin(2t)$:
  $$v(t) = \frac{1}{3}e^{-t}\sin(t) + \frac{2}{3}e^{-t}\sin(2t).$$
* **Note**: Because $\mathbb{S}[e^{-t}\sin(2t)](s, u) = \frac{2u^2}{(s+u)^2 + (2u)^2}$,
  the inverse Shehu transform of $\frac{2}{3}\frac{u^2}{(s+u)^2 + (2u)^2}$ is
  $\frac{1}{3}e^{-t}\sin(2t)$, not $\frac{2}{3}e^{-t}\sin(2t)$. The printed function satisfies
  $v'(0) = 5/3 \neq 1$ and has Shehu transform $7/30 \neq 3/20$ at $(s, u) = (1, 1)$.
* **Counterexample**: `Papers.arxiv_1904_11370.erratum_example4_solution`
  (`Papers/arxiv_1904_11370/Errata.lean`).
* **Formalized statement**: `Papers.arxiv_1904_11370.example4Sol`, `example4_sol_satisfies`,
  and `example4_unique` (`Papers/arxiv_1904_11370/Applications.lean`).

---

### 7. Appendix Table 1 and Table 2 Entries (`Template.tex`, lines 1339–1385, `arXiv:1904.11370v1`)

The following table entries in `Template.tex` contain typographical discrepancies across one or
more transform columns; each has a compiling counterexample across every inaccurate column in
`Papers/arxiv_1904_11370/Errata.lean` and a proved amended statement in `ElementaryTransforms.lean`,
`TableElementary.lean`, `TableComparison.lean`, `SpecialTransforms.lean`, or `MainProperties.lean`:

| Location (`Template.tex`) | Entry / Column(s) | Printed expression | Repaired expression | Counterexample (`Errata.lean`) |
|---|---|---|---|---|
| Table 1, Row 6 (L1339) | $\cosh(\alpha t)$ (Shehu, Natural, Sumudu, Laplace) | $\frac{us}{s^2 - u^2}$, $\frac{s}{s^2 - u^2}$, $\frac{1}{1 - u^2}$, $\frac{s}{s^2 - 1}$ (missing $\alpha^2$) | $\frac{us}{s^2 - \alpha^2 u^2}$, $\frac{s}{s^2 - \alpha^2 u^2}$, $\frac{1}{1 - \alpha^2 u^2}$, $\frac{s}{s^2 - \alpha^2}$ (as in Row 12) | `erratum_table1_row6` |
| Table 1, Row 9 (L1342) | $\cos(t)$ (Laplace) | $\frac{1}{s^2 + 1}$ | $\frac{s}{s^2 + 1}$ | `erratum_table1_row9_laplace` |
| Table 1, Row 11 (L1344) | $\frac{\sinh(\alpha t)}{\alpha}$ (Natural, Sumudu, Laplace) | $\frac{\alpha u}{s^2 - \alpha^2 u^2}$, $\frac{\alpha u^2}{1 - \alpha^2 u^2}$, $\frac{\alpha}{s^2 - \alpha^2}$ | $\frac{u}{s^2 - \alpha^2 u^2}$, $\frac{u}{1 - \alpha^2 u^2}$, $\frac{1}{s^2 - \alpha^2}$ | `erratum_table1_row11_columns` |
| Table 1, Row 13 (L1346) | $e^{\beta t}\cosh(\alpha t)$ (Sumudu, Laplace) | $\frac{1 - \beta u}{(s - \beta u)^2 - \alpha^2 u^2}$, $\frac{s - \beta}{(s - \beta u)^2 - \alpha^2}$ | $\frac{1 - \beta u}{(1 - \beta u)^2 - \alpha^2 u^2}$, $\frac{s - \beta}{(s - \beta)^2 - \alpha^2}$ | `erratum_table1_row13_columns` |
| Table 1, Row 15 (L1348) | $\frac{t\sin(\alpha t)}{2\alpha}$ (Sumudu) | $\frac{u^3}{(1 + \alpha^2 u^2)^2}$ | $\frac{u^2}{(1 + \alpha^2 u^2)^2}$ | `erratum_table1_row15_sumudu` |
| Table 1, Row 16 (L1349) | $t\cos(\alpha t)$ (Shehu, Natural, Sumudu, Laplace) | Squared $(s^2 - \alpha^2 u^2)^2$, $(1 - \alpha^2 u^2)^2$, $(s^2 - \alpha^2)^2$ in numerators | Unsquared $s^2 - \alpha^2 u^2$, $1 - \alpha^2 u^2$, $s^2 - \alpha^2$ in numerators | `erratum_table1_row16_squared` |
| Table 1, Row 20 (L1353) | $t\sinh(\alpha t) + t\cosh(\alpha t)$ (Sumudu) | $\frac{u^2}{(1 - \alpha u)^2}$ | $\frac{u}{(1 - \alpha u)^2}$ | `erratum_table1_row20_sumudu` |
| Table 1, Row 22 (L1355) | $\mathrm{Si}(\alpha t)$ (Sumudu) | $\arctan(u\sqrt{\alpha^2})$ (fails for $\alpha < 0$) | $\arctan(\alpha u)$ | `erratum_table1_row22_sumudu` |
| Table 1, Row 23 (L1356) | $\mathrm{Ci}(\alpha t)$ (Shehu) | $-\frac{u}{2s}\log\!\left(\frac{s^2 + \alpha^2}{\alpha^2}\right)$ | $-\frac{u}{2s}\log\!\left(\frac{s^2 + \alpha^2 u^2}{\alpha^2 u^2}\right)$ | `erratum_table1_row23_shehu` |
| Table 1, Row 24 (L1357) | $\mathrm{Ei}(\alpha t)$ (Sumudu) | $\log\!\left(\frac{\alpha u - 1}{\alpha u}\right)$ | $-\log\!\left(\frac{\alpha u - 1}{\alpha u}\right)$ | `erratum_table1_row24_sumudu` |
| Table 1, Row 28 (L1361) | $\frac{t^2\sin(\alpha t)}{2\alpha}$ (Natural, Sumudu) | $\frac{u^3(3s^2 - \alpha^2 u^3)}{(s^2 + \alpha^2 u^2)^3}$, $\frac{u^3(-3 + \alpha^2 u^2)}{(1 + \alpha^2 u^2)^3}$ | $\frac{u^3(3s^2 - \alpha^2 u^2)}{(s^2 + \alpha^2 u^2)^3}$, $\frac{u^3(3 - \alpha^2 u^2)}{(1 + \alpha^2 u^2)^3}$ | `erratum_table1_row28_columns` |
| Table 1, Row 30 (L1363) | $\frac{t^3\sin(\alpha t)}{24\alpha}$ (Shehu, Natural, Sumudu, Laplace) | Numerator factors $(s - \alpha u)^2$, $(1 - \alpha u)^2$, $(s - \alpha)^2$ | Numerator factors $s^2 - \alpha^2 u^2$, $1 - \alpha^2 u^2$, $s^2 - \alpha^2$ | `erratum_table1_row30_factor` |
| Table 1, Row 34 (L1367) | $\delta(t - \alpha)$ (Shehu) | $u\exp\!\left(-\frac{\alpha s}{u}\right)$ | $\exp\!\left(-\frac{\alpha s}{u}\right)$ | `erratum_table1_row34_shehu` |
| Table 2, Row 5 (L1385) | $\mathbb{S}[v^{(n)}(t)]$ | $\frac{s^n}{u^n}V(s,u) - \sum_{k=0}^{n-1}\!\left(\frac{s}{u}\right)^{n-(k+1)}$ | $\frac{s^n}{u^n}V(s,u) - \sum_{k=0}^{n-1}\!\left(\frac{s}{u}\right)^{n-(k+1)} v^{(k)}(0)$ | `erratum_table2_row5_deriv` |

## Source & Attribution

This formalization is an adapted work (AI-generated Lean 4 formalization) based on:

* **Title**: *New integral transform: Shehu transform a generalization of Sumudu and Laplace
  transform for solving differential equations*
* **Authors**: Shehu Maitama, Weidong Zhao
* **Source**: [`https://arxiv.org/abs/1904.11370`](https://arxiv.org/abs/1904.11370)
  (`arXiv:1904.11370v1`), International Journal of Analysis and Applications 17(2), 2019,
  DOI [`https://doi.org/10.28924/2291-8639-17-2019-167`](https://doi.org/10.28924/2291-8639-17-2019-167)
* **Original copyright**: Copyright © 2019 the author(s)
* **License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/)
  (legal code and disclaimer of warranties:
  [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode))
* **Modifications**: Mathematical definitions, theorems, examples, and proofs have been
  translated and formalized in Lean 4, with documented repairs to source discrepancies recorded
  in `## Formalization Notes`. No endorsement by the original authors is implied.
