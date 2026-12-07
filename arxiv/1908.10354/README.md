# Formalization of `arXiv:1908.10354v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Energy on spheres and discreteness of minimizing measures*
- **Author(s)**: Dmitriy Bilyk, Alexey Glazyrin, Ryan Matzke, Josiah Park, Oleksandr Vlasiuk
- **Copyright**: Copyright © 2019 Dmitriy Bilyk, Alexey Glazyrin, Ryan Matzke, Josiah Park, Oleksandr Vlasiuk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1908.10354 (`arXiv:1908.10354v1`); DOI: https://doi.org/10.1016/j.jfa.2021.108995; *Journal of Functional Analysis* **280** (2021), 108995
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This package contains a Lean 4 formalization of the mathematical definitions, propositions, lemmas,
theorems, corollaries, and counterexamples in Sections 1–7 of `arXiv:1908.10354v1` on the unit
round sphere
$\mathbb{S}^{d-1} = \mathrm{Metric.sphere}\ (0 : \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ d))\ 1$
for $d \ge 2$. Every theorem is proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero extra axioms and zero `sorry`s.

All paper declarations live inside `namespace Papers.arxiv_1908_10354` across the 13 modules in
`Papers/arxiv_1908_10354/`. Two intermediate coefficient discrepancies in equations `(4.12)`–`(4.15)`
of `arXiv:1908.10354v1` are documented with compiling Lean counterexamples and repaired derivations
in `## Formalization Notes`; all main theorems of the paper hold unchanged for $d \ge 2$.

Reusable extreme-point characterizations for moment sets of compact-space probability measures
(used in Theorems 3.1–3.3) are provided in `PaperLib.Optimization.MomentDuality.ExtremePoints`,
also proved unconditionally under standard Lean axioms.

## Formalization Notes

Source: `arXiv:1908.10354v1` (Dmitriy Bilyk, Alexey Glazyrin, Ryan Matzke, Josiah Park, Oleksandr
Vlasiuk, *"Energy on spheres and discreteness of minimizing measures"*, submitted 2019-08-27;
published in *Journal of Functional Analysis* **280** (2021), 108995).

The main theorems of the paper (Theorems 1.2, 1.3, 3.1, 3.2, 3.3, 5.1, Propositions 2.2, 4.2, 4.3,
7.2, Lemmas 2.3, 2.4, 4.1, and Corollaries 2.5, 6.1, 7.3) all hold as stated for `d ≥ 2`. During
formalization, two intermediate coefficient discrepancies were observed in the proof of Proposition
4.3 (Section 4, equations `(4.12)`–`(4.15)`). Both are amended in `SphereLaplacian.lean` and
`SphereDiffOp.lean`, and the sign analysis completing Proposition 4.3 and Theorem 1.3 goes through
verbatim for all `d ≥ 2` and `p ∈ (0, ∞) \ 2ℕ`.

---

### 1. Spherical Laplace–Beltrami coefficient in equations `(4.12)`–`(4.15)`

- **Source location**: `arXiv:1908.10354v1`, Section 4, proof of Proposition 4.3, equations
  `(4.11)`–`(4.15)`.
- **Note**: Equation `(4.12)` prints the Laplace–Beltrami operator on the unit sphere
  $\mathbb{S}^{d-1} \subset \mathbb{R}^d$ applied to $x \mapsto \langle x, y \rangle^p$ as
  $$\Delta_x\bigl(\langle x, y \rangle^p\bigr) = p(p - 1)\langle x, y \rangle^{p-2} - p(p + d - 1)\langle x, y \rangle^p.$$
  On the $(d - 1)$-dimensional unit round sphere $\mathbb{S}^{d-1} \subset \mathbb{R}^d$, the
  spherical-coordinate term in `(4.11)` is
  $(\sin\theta_1)^{-(d-2)} \frac{\partial}{\partial \theta_1}\bigl((\sin\theta_1)^{d-2} \frac{\partial}{\partial \theta_1}\cos^p\theta_1\bigr)$,
  which differentiates to
  $$\Delta_x\bigl(\langle x, y \rangle^p\bigr) = p(p - 1)\langle x, y \rangle^{p-2} - p(p + d - 2)\langle x, y \rangle^p.$$
  The off-by-one shift $d - 1$ in place of $d - 2$ propagates into the shift constants of `(4.13)`,
  `(4.14)`, and `(4.15)` (yielding $p + d - 1$, $p + d - 3$, and $p + d - 2k - 1$ where the exact
  values are $p + d - 2$, $p + d - 4$, and $p + d - 2k - 2$, and changing the endpoint value
  $g_p(1) = -d$ in the sign arguments following `(4.13)` and `(4.15)` to $g_p(1) = 1 - d$).
- **Compiling Lean counterexample**:
  `Papers.arxiv_1908_10354.sphereLaplaceBeltrami_inner_rpow_ne_printed_eq419` in
  `Papers/arxiv_1908_10354/SphereLaplacian.lean` evaluates the intrinsic Riemannian
  Laplace–Beltrami operator on $\mathbb{S}^1 \subset \mathbb{R}^2$ ($d = 2$) for $p = 1$ at
  $x = y = e_0$, giving $\Delta_{\mathbb{S}^1}(\langle \cdot, e_0 \rangle^1)(e_0) = -1 \ne -2$,
  where $-2$ is the value produced by `(4.12)`. (See also
  `sphereLaplaceBeltrami_inner_rpow_dim_three_two` on $\mathbb{S}^2$, giving
  $\Delta_{\mathbb{S}^2}(\langle \cdot, y \rangle^2)(x) = 2 - 6\langle x, y \rangle^2$ rather than
  $2 - 8\langle x, y \rangle^2$.)
- **Amended formalization**:
  `Papers.arxiv_1908_10354.sphereLaplaceBeltrami_inner_rpow` (`SphereLaplacian.lean`) and
  `Papers.arxiv_1908_10354.sphereLaplaceBeltrami_posHemisphereRpowIntegral` (`SphereDiffOp.lean`)
  establish the exact coefficient $-q(q + d - 2)$ for all $d \ge 2$ and $q \in \mathbb{R}$. Because
  $p + d - 2k - 2 > d - 2 \ge 0$ for $p \in (2k, 2k + 1]$ and $g_p(1) = 1 - d \le -1 < 0$ for
  $p \in (2k - 1, 2k)$ whenever $d \ge 2$, the strict sign conclusion of Proposition 4.3 holds
  without change.

---

### 2. Extraneous falling-factorial factor in the iterated shift operator `(4.14)`

- **Source location**: `arXiv:1908.10354v1`, Section 4, proof of Proposition 4.3, equations
  `(4.14)` and `(4.15)`.
- **Note**: For $k \ge 2$, equation `(4.14)` defines
  $$D^{(k)} = \Delta \left(\Delta + (p + d - 2k + 1)\prod_{j=0}^{2k-2}(p - j)\right) \cdots \Bigl(\Delta + p(p - 1)(p - 2)(p + d - 3)\Bigr)\bigl(\Delta + p(p + d - 1)\bigr).$$
  Because the first shift $(\Delta + p(p + d - 2))$ already scales $\langle x, y \rangle^p$ to
  $p(p - 1)\langle x, y \rangle^{p-2}$ (a constant scalar multiple of $\langle x, y \rangle^{p-2}$),
  the $j$-th shift factor needed to annihilate the top-degree term of
  $\Delta(\langle x, y \rangle^{p-2j})$ is simply
  $$S_j = \Delta + (p - 2j)(p - 2j + d - 2),$$
  with the falling-factorial prefix $\prod_{m=0}^{2j-1}(p - m)$ sitting outside as a scalar factor
  on the function rather than inside the additive shift constant of $\Delta$. Including the
  accumulated product $\prod_{m=0}^{2j-2}(p - m)$ inside the additive shift constant of `(4.14)`
  fails to cancel $\langle x, y \rangle^{p-2j}$ for $k \ge 2$, independently of the $d - 1$ vs.
  $d - 2$ offset noted in Item 1.
- **Compiling Lean counterexample**:
  `Papers.arxiv_1908_10354.printed_eq421_ne_eq422_dim_three_five` in
  `Papers/arxiv_1908_10354/SphereDiffOp.lean` evaluates both the verbatim printed $k = 2$ operator
  from `(4.14)` and the $d - 2$-adjusted version retaining the falling-factorial prefix inside the
  second shift on $\mathbb{S}^2 \subset \mathbb{R}^3$ ($d = 3$) for
  $p = 5 \in (3, 5] \setminus 2\mathbb{N}$ and $u(w) = \langle w, e_0 \rangle^5$ at $x = e_0$. They
  yield $-48900$ and $-27600$ respectively, disagreeing with both the printed `(4.15)` value $-360$
  and the exact repaired `(4.15)` value $-240$.
- **Amended formalization**:
  `Papers.arxiv_1908_10354.sphereIterShiftOp` and `Papers.arxiv_1908_10354.sphereIterDiffOp` in
  `Papers/arxiv_1908_10354/SphereDiffOp.lean` define
  $D^{(k)} = \Delta \circ S_{k-1} \circ \cdots \circ S_0$ with
  $S_j u = \Delta u + (p - 2j)(p - 2j + d - 2) u$. The exact closed form
  `sphereIterDiffOp_posHemisphereRpowIntegral` and strict-sign non-constancy theorem
  `not_constOn_posHemisphere_rpow_integral` complete Proposition 4.3 and Theorem 1.3 for all
  $d \ge 2$ and $p \in (0, \infty) \setminus 2\mathbb{N}$.

## Section-to-Module Map

| Paper section & results | Lean module | Key declarations (`Papers.arxiv_1908_10354`) |
|:--- |:--- |:--- |
| Sec. 1–2: Potentials `(4.1)`, energies `(1.1)`–`(1.3)`, $p$-frame kernel `(1.4)`, Conjecture 1.1, Def. 2.1, Def. 7.1 | `Defs.lean` | `spherePotential`, `sphereEnergy`, `sphereDiscreteEnergy`, `sphereEmpiricalMeasure`, `pFrameKernel`, `IsSphereEnergyMinimizer`, `IsSphereEnergyLocalMinimizer`, `IsSpherePosDefOn`, `IsSpherePosDefUpToConst`, `PFrameDiscretenessConjecture` |
| Sec. 2 & 4: Weak-* existence of minimizers, Lemma 4.1, Lemma 2.4 | `PotentialTheory.lean` | `continuous_sphereEnergy_probabilityMeasure`, `exists_isSphereEnergyMinimizer`, `spherePotential_eq_sphereEnergy_of_mem_support`, `sInf_spherePotential_eq_sphereEnergy_of_minimizer`, `isSpherePosDefOn_support_of_minimizer` |
| Sec. 2 & 7: Signed energy, Corollary 2.5, Proposition 7.2, Corollary 7.3, even $p$-frame local = global | `SignedEnergy.lean` | `sphereSignedEnergy`, `uniformSphereMeasure_minimizer_or_support_ssubset`, `isSphereEnergyMinimizer_of_localMinimizer_of_support_subset`, `isSphereEnergyMinimizer_of_localMinimizer_of_posDefUpToConst`, `isSphereEnergyMinimizer_of_localMinimizer_pFrame_two_mul` |
| Sec. 2.1–2.2 & 3.2: Gegenbauer coefficients `(2.1)`–`(2.4)`, Schoenberg–Mercer 4-way Proposition 2.2, Lemma 2.3, finite-positive-terms `(3.4)` and Parseval energy identity | `GegenbauerExpansion.lean` | `sphereGegenbauerCoeff`, `isSpherePosDefOn_univ_tfae`, `tendstoUniformlyOn_gegenbauerExpansion_of_isSpherePosDefOn`, `tsum_gegenbauerExpansion_eq_of_isSpherePosDefOn`, `sphereEnergy_eq_tsum_sphericalHarmonic` |
| Sec. 2.3: Sign-pattern minimizers (Dirac, antipodal, centrally symmetric) | `SignPatternMinimizers.lean` | `isSphereEnergyMinimizer_dirac_of_sphereGegenbauerCoeff_nonpos`, `exists_eq_dirac_of_sphereGegenbauerCoeff_neg`, `isSphereEnergyMinimizer_antipodal_of_alternating_coeff`, `exists_eq_antipodal_of_strict_alternating_coeff`, `isSphereEnergyMinimizer_of_centrallySymmetric_even_zero_odd_nonneg` |
| Sec. 1 & 3: Douglas Theorem 3.1, Karr Theorem 3.2, Theorem 3.3, Theorem 1.2 | `DiscreteMinimizers.lean` | `douglas_extreme_point_span_eq_top`, `karr_extreme_point_iff`, `exists_discrete_minimizer_of_finite_pos_gegenbauer`, `exists_discrete_minimizer_of_finite_pos_gegenbauer_qualitative` |
| Sec. 4 (Part 1): Vandermonde weights `(4.3)`–`(4.4)`, Pólya–Szegő Rolle bound, great-circle negative quadratic form `(4.5)`–`(4.8)`, FitzGerald–Horn low-$N$ remark | `VandermondeKernel.lean`, `GreatCircleKernel.lean` | `exists_neg_pFrame_quadForm_greatCircle`, `posSemidef_pFrame_gram_of_card_le` |
| Sec. 4 (Part 2): Intrinsic spherical Laplace–Beltrami height-power identity `(4.11)`–`(4.12)`, iterated shifted operators `D^{(k)}` `(4.13)`–`(4.15)`, hemisphere potential non-constancy `(4.10)`, Eq. `(4.12)` & `(4.14)` counterexamples | `SphereLaplacian.lean`, `SphereDiffOp.lean` | `sphereLaplaceBeltrami`, `sphereLaplaceBeltrami_inner_rpow`, `sphereLaplaceBeltrami_inner_rpow_ne_printed_eq419`, `sphereIterShiftOp`, `sphereIterDiffOp`, `sphereIterDiffOp_posHemisphereRpowIntegral`, `not_constOn_posHemisphere_rpow_integral`, `printed_eq421_ne_eq422_dim_three_five` |
| Sec. 1 & 4: Proposition 4.2, Proposition 4.3, Theorem 1.3 | `PFrameInterior.lean` | `disjoint_support_orthogonal_of_mem_interior_pFrame_minimizer`, `nonempty_support_inter_orthogonal_of_mem_interior_pFrame_minimizer`, `interior_support_eq_empty_of_isSphereEnergyMinimizer_pFrame` |
| Sec. 5: Theorem 5.1 and flat-top spherical-cap counterexample for continuous non-analytic kernels | `AnalyticKernels.lean` | `interior_support_eq_empty_of_analytic`, `finite_and_discreteTopology_support_of_analytic_dim_two`, `analytic_minimizer_support_empty_interior_and_dim_two_discrete`, `flatTopCapKernel`, `isSphereEnergyMinimizer_normalizedCap_flatTop` |
| Sec. 6: Polynomial potentials Corollary 6.1 (Gegenbauer $C_n^\lambda$ and Chebyshev $T_n$), weighted $\mathcal{M}$-designs and spherical $m$-designs | `PolynomialKernels.lean` | `exists_discrete_minimizer_of_polynomial`, `polynomial_minimizer_empty_interior_and_dim_two_finite`, `cor_poly_gegenbauer`, `cor_poly_chebyshev_dim_two`, `IsWeightedMDesign`, `IsWeightedSphericalDesign`, `isSphereEnergyMinimizer_iff_isWeightedMDesign_of_pos_on_finset`, `exists_weightedMDesign_ncard_le`, `exists_weightedSphericalDesign_ncard_le` |

## Building

```bash
lake build --no-ansi -q Papers_arxiv_1908_10354
```
