# Formalization of `arXiv:1904.02150v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the discrete-time coupled two-variable recursion systems in
`arXiv:1904.02150v1`, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) using `ℂ`, `Polynomial ℂ`, `Sym2 ℂ`, and `(ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)`. Every
compiled proposition, remark, evolution equation, and variable transformation of the source paper
is formalized, together with explicit counterexamples and adjusted formulations for typographical and
statement discrepancies logged in `## Formalization Notes`.

## Formalization Notes

The notes below record typographical and statement discrepancies encountered when formalizing
Francesco Calogero and Farrin Payandeh, *Two Peculiar Classes of Solvable Systems Featuring 2
Dependent Variables Evolving in Discrete-Time via 2 Nonlinearly-Coupled First-Order Recursion
Relations* (`arXiv:1904.02150v1`), together with the corresponding counterexamples and sharp
amended theorems proved under standard Lean axioms in `Papers.arxiv_1904_02150`.

### 1. `Remark 2.2` (`main.tex:546-548`): Omitted Exponent in Parity Identity

- **Source statement**: Remark 2.2 writes that when $s$ is an integer, the power $(-z)^s$ can be
  replaced by $z$ respectively $-z$ for $s$ even respectively odd, omitting the exponent $s$ on
  the right-hand side.
- **Counterexample**: `Papers.arxiv_1904_02150.remark_2_2_literal_counterexample` in
  [CoefficientSystem.lean](Papers/arxiv_1904_02150/CoefficientSystem.lean) proves `(-(2 : ℂ)) ^ (2 : ℤ) ≠ 2` and
  `(-(2 : ℂ)) ^ (3 : ℤ) ≠ -2`.
- **Amended formalization**: `Papers.arxiv_1904_02150.neg_zpow_of_even` and
  `Papers.arxiv_1904_02150.neg_zpow_of_odd` establish $(-z)^s = z^s$ for even $s \in \mathbb{Z}$
  and $(-z)^s = -z^s$ for odd $s \in \mathbb{Z}$.

### 2. `Proposition 2.2` & `gammaCase1` (`main.tex:574-595`): Vieta Correspondence vs. Seven-Parameter `1x12tilde`

- **Source statement**: Section 2 states that under `gammaCase1` ($\gamma = a^2 - b^2$,
  $\alpha = 2a$, $\beta = 2b$) and $q = 2k$, $r = 2(1+k)$, one obtains the seven-parameter system
  `1x12tilde` (`main.tex:223-247`), and Proposition 2.2 asserts that the solution of `1x12tilde` is
  given by the two zeros of $z^2 + y_1(\ell) z + y_2(\ell)$ with $y_1(0) = -x_1(0) - x_2(0)$,
  $y_2(0) = x_1(0) x_2(0)$, and $\gamma = a^2 - b^2$.
- **Note**: The quadratic Vieta map `quadVieta` with $\gamma = a^2 - b^2$ corresponds only
  to the specialization $(B_1, B_2) = (-1, -1)$ and $(C_1, C_2, C_3) = (0, 0, 1)$. For generic
  parameters $(B_1, B_2, C_1, C_2, C_3)$, the invariant map is the linear-quadratic map `yz`
  (`main.tex:831-832`) and the induced $\gamma$ parameter is `linQuadGamma` (`main.tex:888-890`),
  as derived later in Section 3.
- **Counterexamples**: `Papers.arxiv_1904_02150.proposition_2_2_literal_counterexample` and
  `Papers.arxiv_1904_02150.proposition_2_2_literal_ivp_counterexample` in
  [LinearQuadraticSystems.lean](Papers/arxiv_1904_02150/LinearQuadraticSystems.lean) exhibit non-degenerate parameters
  $(B_1, B_2, C_1, C_2, C_3) = (1, 2, 1, 1, 0)$, $a = 1$, $b = 2$, $k = 1$, $x_0 = (1, 1)$ where
  both `quadVieta (linQuadStep ...)` and `unorderedPair (linQuadStep ...)` disagree with the
  literal Vieta claim.
- **Amended formalization**: `Papers.arxiv_1904_02150.linQuadMap_linQuadStep`,
  `Papers.arxiv_1904_02150.proposition_2_2_repaired`,
  `Papers.arxiv_1904_02150.proposition_2_2_repaired_of_pos`, and
  `Papers.arxiv_1904_02150.proposition_2_2_repaired_converse` establish the general
  linear-quadratic solution via `linQuadMap`, `linQuadInverse`, and `linQuadGamma`;
  `Papers.arxiv_1904_02150.proposition_2_2_vieta_specialization` recovers the original
  Vieta-based statement at $(B_1, B_2, C_1, C_2, C_3) = (-1, -1, 0, 0, 1)$.

### 3. `Remark 2.3` (`2Solx12y12`, `main.tex:637-643`) and `EvEq2` (`main.tex:649-653`): Prefactor `1/2` vs. `1/3`

- **Source statement**: Equations `2Solx12y12` and `EvEq2` print the prefactor `(1/2)` in
  $x_n = \frac{1}{2}(-y_1 + S(-1)^n n \sqrt{y_1^2 - 3 y_2})$ instead of `(1/3)`. With prefactor
  $1/2$, $2x_1 + x_2 = -\frac{3}{2} y_1$ rather than $-y_1$.
- **Counterexample**: `Papers.arxiv_1904_02150.remark_2_3_literal_counterexample` in
  [CubicSystems.lean](Papers/arxiv_1904_02150/CubicSystems.lean) proves for $(y_1, y_2) = (-2, 1) = \mathrm{cubicVieta12}\;(1, 0)$
  that `cubicVieta12 (cubicRootFormulaPaper S (-2, 1)) ≠ (-2, 1)` for both $S = 1$ and $S = -1$.
- **Amended formalization**: `Papers.arxiv_1904_02150.cubicRootFormula` uses `(1 / 3 : ℂ)`,
  satisfying `Papers.arxiv_1904_02150.cubicVieta12_cubicRootFormula` and
  `Papers.arxiv_1904_02150.cubicPoly_roots_cubicRootFormula` (noting also the sign relation
  `cubicY3Formula (-S) y = cubicVieta3 (cubicRootFormula S y)` in
  `Papers.arxiv_1904_02150.cubicY3Formula_eq_cubicVieta3_cubicRootFormula`).

### 4. `Proposition 2.3` (`2EvEq3`, `main.tex:664-688`): Three Discrepancies in the Radical Cubic Evolution

- **Source statement**: `2EvEq3a` (`main.tex:669-671`) prints prefactor `(1/2)` instead of
  `(1/3)` and omits the factor $n$ in `(-1)^n n S \Delta`; and `main.tex:675` prints
  $-3 \beta^2 (x_1)^2 x_2 [-(2 x_1 + x_2)]^q$ (substituting $-y_3 = x_1^2 x_2$) in place of
  $-3 \beta^2 x_1 (x_1 + 2 x_2) [-(2 x_1 + x_2)]^q$ (substituting $y_2 = x_1(x_1 + 2 x_2)$ from
  `2y12tilde`).
- **Counterexample**: `Papers.arxiv_1904_02150.proposition_2_3_literal_counterexample` in
  [CubicSystems.lean](Papers/arxiv_1904_02150/CubicSystems.lean) witnesses for $\alpha = \beta = 1$, $\gamma = 0$,
  $k = 1$, $q = 2$, $r = 4$, $S = 1$, $x_0 = (1, 2)$ that `cubicRadicalStepPaper` fails both the
  Vieta transition and the closed-form solution.
- **Amended formalization**: `Papers.arxiv_1904_02150.cubicRadicalStep` and
  `Papers.arxiv_1904_02150.cubicRadicalDelta` incorporate the three corrections, proved in
  `Papers.arxiv_1904_02150.cubicVieta12_cubicRadicalStep`,
  `Papers.arxiv_1904_02150.proposition_2_3_repaired`,
  `Papers.arxiv_1904_02150.proposition_2_3_repaired_of_pos`, and
  `Papers.arxiv_1904_02150.proposition_2_3_repaired_converse`.

### 5. `Proposition 2.4` (`main.tex:707-716`): Invocation of `2Solx12y12`

- **Source statement**: Proposition 2.4 states the solution of `1xndotk` via `2Solx12y12` (which
  contains the `(1/2)` prefactor discrepancy noted in Item 3) and `2y12Spec` under `gammaCase2`
  ($\alpha = 3a$, $\beta = 3b$, $\gamma = 3(a^2 - b^2)$).
- **Counterexample**: `Papers.arxiv_1904_02150.proposition_2_4_literal_counterexample` in
  [CubicSystems.lean](Papers/arxiv_1904_02150/CubicSystems.lean) verifies at $a = 1$, $b = 2$, $k = 1$, $S = 1$,
  $x_0 = (1, 2)$ that `cubicStep` matches neither branch of `cubicRootFormulaPaper`.
- **Amended formalization**: Replacing `2Solx12y12` with `cubicRootFormula` yields
  `Papers.arxiv_1904_02150.proposition_2_4_repaired`,
  `Papers.arxiv_1904_02150.proposition_2_4_repaired_of_pos`,
  `Papers.arxiv_1904_02150.proposition_2_4_repaired_converse`, and
  `Papers.arxiv_1904_02150.proposition_2_4_distinct_branches`.

### 6. Section 3 Transformed Equations (`main.tex:771-824` and `897-908`)

- **`f12` (`main.tex:771-773`)**: Prints fixed parity indices (`1` and `0`) and `+ \theta_{k;2,n;0} A_{12}`
  instead of $(\theta_{k;2,n;n} A_{22} - \theta_{k;1,n;n+1} A_{21}) z_1 +
  (\theta_{k;1,n;n+1} A_{11} - \theta_{k;2,n;n} A_{12}) z_2$. Counterexample:
  `Papers.arxiv_1904_02150.linChangeStepPaper_literal_counterexample` in
  [LinearTransform.lean](Papers/arxiv_1904_02150/LinearTransform.lean); repaired covariance is proved in
  `Papers.arxiv_1904_02150.linChangeForward_cubicStep` and
  `Papers.arxiv_1904_02150.linChangeStep_ivp_sol`.
- **$k = 1$ coefficients (`main.tex:792, 796, 809`)**: Lines 792 and 796 write $\eta_1, \eta_2,
  \eta_3, \eta_4$ for $\eta_{11}, \eta_{21}, \eta_{12}, \eta_{22}$; line 809 writes
  $\eta_{n1} = -\theta_{1;1,n;n} A_{21} - \theta_{0;2,n;n+1} A_{22}$ instead of
  $-\theta_{1;1,n;n+1} A_{21} - \theta_{0;2,n;n+1} A_{22}$ (while line 812 for $\eta_{n2}$ is
  algebraically exact, proved in `Papers.arxiv_1904_02150.linChangeEta2Paper_eq_linChangeEta2`).
  Counterexample: `Papers.arxiv_1904_02150.linChangeEta1Paper_literal_counterexample`; repair:
  `Papers.arxiv_1904_02150.linChangeStep_one_quadForm`.
- **$k = -1$ denominator (`main.tex:818-821`)**: Swaps $\lambda_1$ and $\lambda_2$ in the
  denominator to $\lambda_1 z_1 + \lambda_2 z_2$ instead of $\lambda_2 z_1 + \lambda_1 z_2$ (as
  well as calling `f12`). Counterexample:
  `Papers.arxiv_1904_02150.linChangeNegOnePaper_literal_counterexample`; repair:
  `Papers.arxiv_1904_02150.linChangeStep_neg_one_eq`.
- **Section 3 $k = \pm 1$ display (`main.tex:897-908`)**: Announces the $k = 1$ and $k = -1$
  specializations of the linear-quadratic evolution and reproduces the general-$k$ equations
  verbatim; both the general-$k$ equivalence (`linQuadStep_sec3_eq`) and the specialized $k = 1$
  (`linQuadStep_sec3_one_eq`) and $k = -1$ (`linQuadStep_sec3_neg_one_eq`) forms are proved in
  [LinearQuadraticSystems.lean](Papers/arxiv_1904_02150/LinearQuadraticSystems.lean).

## Source & Attribution

- **Title**: *Two Peculiar Classes of Solvable Systems Featuring 2 Dependent Variables Evolving in Discrete-Time via 2 Nonlinearly-Coupled First-Order Recursion Relations*
- **Author(s)**: Francesco Calogero, Farrin Payandeh
- **Copyright**: Copyright © 2019 Francesco Calogero, Farrin Payandeh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1904.02150 (`arXiv:1904.02150v1`); DOI: https://doi.org/10.1080/14029251.2019.1640460; Published (math-ph, DOI 10.1080/14029251.2019.1640460)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Contents | Main Declarations |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_1904_02150/Defs.lean) | Evolution equations, closed-form trajectories, Vieta maps, and coordinate transformations | `coeffStep`, `coeffSol`, `coeffSolSpec`, `prevQuadStep`, `quadRadicalStep`, `linQuadStep`, `linQuadMap`, `linQuadInverse`, `cubicStep`, `cubicRadicalStep`, `linChangeStep` |
| [CoefficientSystem.lean](Papers/arxiv_1904_02150/CoefficientSystem.lean) | Integer-exponent divisibility, general and geometric-sum trajectories, $k = 0$ and resonant cases, Remark 2.2 | `dvd_one_add_pow_sub_one`, `sq_dvd_one_add_pow_sub_mul_sub_one`, `coeffSol_evolvesBy`, `coeffSol_evolvesBy_of_pos`, `coeffSolZeroK_evolvesBy`, `coeffSol_eq_spec`, `coeffSolY2Aux_spec_resonant`, `neg_zpow_of_even`, `neg_zpow_of_odd` |
| [QuadraticSystems.lean](Papers/arxiv_1904_02150/QuadraticSystems.lean) | Monic quadratic Vieta correspondence, symmetric model (`1xndotuEq1`), resultant constraint (`Conda`), Prop 2.1, radical elimination | `quadPoly_factorization`, `quadVieta_quadRootFormula`, `prevQuadStep_ivp_unorderedPair`, `prevQuadStep_nonvacuity`, `commonZeroConstraint_linQuadStep_one`, `proposition_2_1`, `proposition_2_1_nonvacuity`, `exists_sign_quadRadicalStep_eq_linQuadStep_vieta` |
| [LinearQuadraticSystems.lean](Papers/arxiv_1904_02150/LinearQuadraticSystems.lean) | Prop 2.2 literal counterexamples, Section 3 `yz`--`g123` inversion, sharp repaired Prop 2.2, Vieta specialization | `proposition_2_2_literal_counterexample`, `linQuadMap_linQuadInverse`, `linQuadStep_sec3_eq`, `linQuadMap_linQuadStep`, `proposition_2_2_repaired`, `proposition_2_2_repaired_converse`, `proposition_2_2_vieta_specialization`, `proposition_2_2_repaired_nonvacuity` |
| [CubicSystems.lean](Papers/arxiv_1904_02150/CubicSystems.lean) | Double-root cubic Vieta (`2Pol3`, Remark 2.3), Prop 2.3 (`2EvEq3`), second main model (`1xndotk`), double-step collapse, Prop 2.4 | `cubicPoly_factorization`, `cubicVieta12_cubicRootFormula`, `proposition_2_3_repaired`, `proposition_2_3_repaired_nonvacuity`, `cubicStep_two_step`, `cubicStep_traj_sign_prod`, `cubicBranchPair_distinct_branches`, `cubicVieta12_cubicStep`, `proposition_2_4_repaired`, `proposition_2_4_distinct_branches`, `proposition_2_4_nonvacuity` |
| [LinearTransform.lean](Papers/arxiv_1904_02150/LinearTransform.lean) | Section 3 invertible linear change of variables (`zx`), covariance, solvability, $k = \pm 1$ forms, Section 3 counterexamples | `linChangeEquiv`, `linChangeForward_cubicStep`, `linChangeInverse_linChangeStep`, `linChangeStep_ivp_sol`, `linChangeStep_one_quadForm`, `linChangeStep_neg_one_eq`, `linChangeStep_nonvacuity` |

## Scope & Verification Notes

- All definitions, propositions, lemmas, and counterexamples reside in `namespace Papers.arxiv_1904_02150` and are exported by [Papers/arxiv_1904_02150.lean](Papers/arxiv_1904_02150/).
- **Non-degeneracy and singular loci**: Explicit formulas involving divisions by $k$, $\alpha$, $\beta$, $\alpha^2 - \beta^2$, $B_2$, $B_1^2 C_2 + B_2^2 C_1 - B_1 B_2 C_3$, or $A_{11} A_{22} - A_{12} A_{21}$ carry explicit nonzero hypotheses. For negative integer exponents $k < 0$ (and especially the $k = -1$ singularity where $0^0 = 1$ vs. $0^{-1} = 0$), covariance lemmas explicitly assume $k \neq -1$ or non-vanishing of the linear factor $B_1 x_1 + B_2 x_2$ (respectively $2 x_1 + x_2$), while polynomial-exponent ($k > 0$) versions remove nonzero assumptions on $\alpha$ and the initial linear factor.
- **Boundary cases**: Explicit companion theorems cover $k = 0$ (`coeffSolZeroK_evolvesBy`), the resonant geometric ratio $(\alpha/\beta)^2 = 1$ (`coeffSolY2Aux_spec_resonant`, `prevQuadStep_ivp_unorderedPair_of_b_ne_zero`), and parameter-sharpness witnesses in [CoefficientSystem.lean](Papers/arxiv_1904_02150/CoefficientSystem.lean).
- **Formalization notes and repairs**: All printed statement discrepancies in `arXiv:1904.02150v1` (`Remark 2.2`, `Proposition 2.2`, `Remark 2.3`, `Proposition 2.3`, `Proposition 2.4`, and Section 3's transformed coefficients) are formally witnessed by counterexamples and proved in amended form; see `## Formalization Notes`.
