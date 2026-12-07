# Solvable Systems Featuring 2 Dependent Variables Evolving in Discrete-Time via 2 Nonlinearly-Coupled First-Order Recursion Relations with Polynomial Right-Hand Sides

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:1904.02706v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom or external axioms.

## Source & Attribution

- **Title**: *Solvable Systems Featuring 2 Dependent Variables Evolving in Discrete-Time via 2 Nonlinearly-Coupled First-Order Recursion Relations with Polynomial Right-Hand Sides*
- **Author(s)**: Francesco Calogero, Farrin Payandeh
- **Copyright**: Copyright © 2019 Francesco Calogero, Farrin Payandeh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1904.02706 (`arXiv:1904.02706v1`); DOI: https://doi.org/10.1080/14029251.2019.1591729; Journal of Nonlinear Mathematical Physics (2019) 26 (2), 273–280
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source version formalized: `arXiv:1904.02706v1` (`main.tex`,
published in *Journal of Nonlinear Mathematical Physics* **26** (2), 2019, 273–280).

### 1. Sign of $a_2^{(n)}$ in Eq. (13c) (`arXiv:1904.02706v1`, `main.tex`, line 418)

- **Source location**: `arXiv:1904.02706v1`, Section 2, Eq. (13c) (`main.tex`, lines 417–419),
  following Eq. (13a) (`main.tex`, lines 405–407) and Eq. (13b) (`main.tex`, lines 411–413).
- **Description of discrepancy**: Eq. (13a) (`main.tex`, lines 405–407) derives the
  coupled recursion
  $$\tilde{x}_n = -\frac{\alpha (x_1 + x_2)^2 + (-1)^n \beta (x_1^2 - x_2^2)}{2}, \qquad n = 1, 2.$$
  Expanding the numerator into the homogeneous quadratic form
  $\tilde{x}_n = a_1^{(n)} x_1^2 + a_2^{(n)} x_2^2 + a_3^{(n)} x_1 x_2$ of Eq. (13b) gives
  $$a_1^{(n)} = -\frac{\alpha + (-1)^n \beta}{2}, \qquad
    a_2^{(n)} = -\frac{\alpha - (-1)^n \beta}{2}, \qquad
    a_3^{(n)} = -\alpha.$$
  In Eq. (13c) (`main.tex`, line 418), $a_2^{(n)}$ is printed with a plus sign
  as $-(\alpha + (-1)^n \beta) / 2$ (duplicating $a_1^{(n)}$) instead of
  $-(\alpha - (-1)^n \beta) / 2$. For $\beta \neq 0$, the printed sign makes $\tilde{x}_n$
  symmetric in $(x_1, x_2)$ and violates both Eq. (13a) and the Vieta product recursion
  $\tilde{y}_2 = \beta^2 y_1^2 y_2 + \gamma y_1^4$ of Eq. (8).
- **Counterexample & formalization repair**: In
  `Papers/arxiv_1904_02706/QuadraticSystem.lean`, `baseCoeff2` uses the repaired coefficient
  $-(\alpha - (-1)^n \beta) / 2$ so that `xStep_eq_quadStep` and `mulVec_xStep_eq_zStep` hold
  identically. The theorem `printedBaseCoeff2_counterexample` verifies on the generic non-resonant
  parameters $\alpha = 2$, $\beta = 1$ ($\alpha \neq 0$, $\beta \neq 0$, $\alpha^2 \neq \beta^2$)
  and initial state $(x_1, x_2) = (1, 2)$ ($x_1 \neq x_2$, $x_1 + x_2 \neq 0$) that
  `printedBaseCoeff2` disagrees with Eq. (13a) on both components and fails the Vieta product
  update Eq. (8).

## Mathematical Scope

Every mathematical identity, derivation, ansatz, change of variables, and solvability result in
the compiled source `main.tex` (`arXiv:1904.02706v1`) is formalized
in `namespace Papers.arxiv_1904_02706` on canonical `Mathlib` carriers
(`ℂ`, `Polynomial ℂ`, `MvPolynomial (Fin 2) ℂ`, `Matrix (Fin 2) (Fin 2) ℂ`, `Multiset.esymm`,
and `HasDerivAt`) under standard Lean axioms:

1. **Section 1 & Remark 2-1 (`Papers/arxiv_1904_02706/PolynomialIdentity.lean`)**:
   - General degree-$N$ Vieta polynomial factorization (`vieta_poly_eq_prod`,
     `vietaCoeff_eq_sum_powersetCard`, Eqs. (1a)–(1b)).
   - Continuous-time root–coefficient velocity identity (`continuous_time_roots_deriv_mul_eq`,
     `continuous_time_roots_deriv_eq`, Eq. (2)).
   - General degree-$N$ discrete-time root–coefficient difference identity
     (`discrete_time_roots_coeff_identity`, Eq. (4)), its $N = 2$ specializations
     (`discrete_time_two_roots_identity`, `discrete_time_two_roots_eq_zero`, Eqs. (5a)–(5b)),
     and quadratic Vieta root characterization and radical inversion (`quadratic_vieta_poly_eq`,
     `quadratic_vieta_roots_eq`, `quadratic_vieta_invert_of_sq_eq`, Eq. (9), Remark 2-1, Eq. (10)).
2. **Appendix A (`Papers/arxiv_1904_02706/AuxiliarySystem.lean`)**:
   - Initial-value uniqueness (`eq_auxSolution_of_isAuxSystemSolution`, Eq. (8)) and exact
     closed-form solution for $y_1(\ell)$ (`y₁_eq_explicit`, Eqs. (17a)–(17b)).
   - Rescaling ansatz $Y(\ell)$ and forcing sequence $F(\ell)$ (`y₂_eq_prod_mul_auxY`, `auxY_zero`,
     `auxY_succ`, `auxF_eq_explicit`, `auxY_eq_explicit`, Eqs. (18), (19a)–(19b), (20),
     (21a)–(21c), and Remark A-1).
   - Exact closed-form solutions for $y_2(\ell)$ in the generic non-resonant regime $\alpha \neq 0$,
     $\beta \neq 0$, $\alpha^2 \neq \beta^2$ (`y₂_eq_explicit`, Eqs. (22a)–(22b)), the resonant
     regime $\alpha^2 = \beta^2$ (`y₂_eq_explicit_resonant`), the degenerate regime $\beta = 0$
     (`y₂_eq_explicit_beta_zero`), and the unified specialization
     $\gamma = (\alpha^2 - \beta^2)/4$ (`y₂_eq_explicit_gamma_spec`, Eq. (12a)).
3. **Sections 2 & 3 (`Papers/arxiv_1904_02706/QuadraticSystem.lean`)**:
   - Bivariate polynomial representation (`evalMvPolySystem`, `quadBivarPoly`,
     `quadBivarPoly_totalDegree_le_two`, `isHomogeneous_quadBivarPoly`, Eq. (6)).
   - Quadratic equation for $\tilde{x}_n$, discriminant $\Delta^2$ (Eqs. (11a)–(11c)), exact-square
     specialization $\gamma = (\alpha^2 - \beta^2)/4$ (`discriminantSq_gamma_spec`,
     `eq_or_eq_neg_of_discriminantSq_gamma_spec`, Eqs. (12a)–(12b)), and explicit homogeneous
     quadratic recursion `xStep` (`xStep_eq_quadStep`, Eqs. (13a)–(13c); see
     `## Formalization Notes` for the amended sign of $a_2^{(n)}$ in Eq. (13c) and counterexample
     `printedBaseCoeff2_counterexample`).
   - Invertible $2 \times 2$ linear transformation $z = A x$ (`cramerInv_eq_inv_mulVec`,
     `eq_cramer_of_mulVec`, Eqs. (14a)–(14c)), explicit 6-parameter coefficients `transCoeff1`,
     `transCoeff2`, `transCoeff3` (Eqs. (15a)–(15c)), and exact conjugacy
     (`mulVec_xStep_eq_zStep`, `z_evolution_iff_x_evolution`, Eq. (7)).
   - Assigned discrete-time shift $z_n(\ell) = w_n(\ell) + f_n(\ell)$, degree-$\le 2$ bivariate
     polynomial representation (`shiftedBivarPoly`, `shiftedBivarPoly_totalDegree_le_two`), and
     equivalence with the non-autonomous recursion (`w_evolution_iff_z_evolution`, Eqs. (16a)–(16b)).
4. **End-to-End Algebraic Solvability (`Papers/arxiv_1904_02706/Solvability.lean`)**:
   - General Vieta-to-root quadratic recursion (`xTrajectory_satisfies_general_quadratic`),
     three-step Vieta polynomial factorization along trajectories
     (`xTrajectory_quadratic_factorization`, `xTrajectory_quadratic_factorization_generic`,
     `zTrajectory_vieta_solvable`), and branch-resolved single-valued closed-form solutions
     `xExplicit`, `zExplicit`, and `wExplicit` (`xTrajectory_eq_xExplicit`,
     `zTrajectory_eq_zExplicit`, `wTrajectory_eq_wExplicit`), plus a non-real complex
     intended-domain non-vacuity witness (`exists_nondegenerate_complex_solvable_system`).
