# Integration and Simulation of Bivariate Projective-Cauchy Distributions within Arbitrary Polygonal Domains

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Jonathan Dupuy, Laurent Belcour, and Eric Heitz, *"Integration and Simulation of Bivariate Projective-Cauchy Distributions within Arbitrary Polygonal Domains"* (`arXiv:1909.07605v1`, 2019-09-17).

## Formalization Notes

The compiled preprint `cauchy.tex` (`arXiv:1909.07605v1`, 2019-09-17) contains two quantitative formula discrepancies between sections. Both discrepancies are exhibited by compiling Lean counterexamples on canonical geometric domains satisfying all standing assumptions of the paper and paired with sharp amended theorems in [Errata.lean](Papers/arxiv_1909_07605/Errata.lean) under standard Lean axioms.

---

### 1. Missing `(2π)⁻¹` Normalization Factor in Polygonal Integration (Section 5, Eq. (20) and Section 7, `IntegrateCauchyStd`)

- **Source location**: `cauchy.tex`, Section 5 (Eq. (20), lines 763–766) and Section 7 (Listing 1, `IntegrateCauchyStd`, lines 1089–1091).
- **Note**: Eq. (20) (line 765) states
  $$\mathcal{I} = \sum_{n=1}^{N} A_n - (N - 2)\pi,$$
  and `IntegrateCauchyStd` (line 1091) returns `ComputeSolidAngle(Ω)` directly. By Section 3 (Eqs. (9)–(10), lines 484–505), the probability integral of $f_\mathrm{std}$ over a polygonal domain $P$ equals $(2\pi)^{-1} \mathrm{area}_{S^2}(g_\perp^{-1}(P))$, so the unnormalized Girard solid angle exceeds the probability integral by a factor of $2\pi$.
- **Lean counterexamples**:
  - `Papers.arxiv_1909_07605.erratum_eq_solid_angle_counterexample_triangle` (on the non-degenerate triangle `rightUnitTriangle`),
  - `Papers.arxiv_1909_07605.erratum_eq_solid_angle_counterexample_unitSquare` (proving `integrateCauchyStdSolidAngle Polygon.unitSquarePolygon = (2 * Real.pi) * ∫ x in Polygon.unitSquarePolygon.enclosedRegion, cauchyStdPDF x` and strict inequality).
- **Sharp amended statement**: `Papers.arxiv_1909_07605.repaired_eq_solid_angle` (and `integral_simple_polygon_cauchyStd_girard` / `integrateCauchyStd_eq_integral`), proving
  $$(2\pi)^{-1} \left(\sum_{k=0}^{n-1} \mathrm{sphericalPolyInteriorAngle}(\mathrm{poly}, k) - (n - 2)\pi\right) = \int_{\mathrm{poly.enclosedRegion}} f_\mathrm{std}(x)\,dx$$
  for every nonempty simple polygon `poly`.

---

### 2. Directional Power-Law Weight Exponent in Section 6 (`On Student Distributions`, Eqs. (21)–(24))

- **Source location**: `cauchy.tex`, Section 6 (`On Student Distributions`, Eqs. (21)–(24), lines 825–843).
- **Note**: Eqs. (21)–(24) (lines 825–843) assert that weighting the directional solid-angle measure $d\boldsymbol{\omega}$ on $\Omega = g_\perp^{-1}(\mathbb{D})$ by $\omega_3^\nu$ ($\nu \ge 1$) yields
  $$d\boldsymbol{\omega} = \frac{1}{(x_1^2 + x_2^2 + 1)^{(2 + \nu)/2}} d\mathbf{x} \quad\text{and}\quad \int_{\mathbb{D}} \frac{1}{(x_1^2 + x_2^2 + 1)^{(2 + \nu)/2}} d\mathbf{x} = \int_{\Omega} \omega_3^\nu\,d\boldsymbol{\omega}.$$
  Because $\omega_3 = (x_1^2 + x_2^2 + 1)^{-1/2}$ (Eq. (21)) and the gnomonic surface Jacobian (Section 2, Eq. (7)) is $(x_1^2 + x_2^2 + 1)^{-3/2}$, pulling back $\omega_3^\nu\,d\boldsymbol{\omega}$ gives exponent $-(3 + \nu)/2$ rather than $-(2 + \nu)/2$ (`integral_toSphere_rpow_nu_eq_shiftedKernel`). Obtaining the bivariate Student-$t$ power-law integrand $(x_1^2 + x_2^2 + 1)^{-(2 + \nu)/2}$ with $\nu$ degrees of freedom requires the directional weight $\omega_3^{\nu - 1}$.
- **Lean counterexamples**:
  - `Papers.arxiv_1909_07605.erratum_student_powerlaw_counterexample` (proving strict inequality `∫ ω in gnomonicInv '' D, ω₃^ν ∂toSphere < ∫ x in D, (x₀² + x₁² + 1)^(-(2 + ν)/2)` on the unit disk `D = Metric.closedBall 0 1` for every `ν : ℝ`),
  - `Papers.arxiv_1909_07605.erratum_student_powerlaw_counterexample_nu_two` (concrete witness at `ν = 2`).
- **Sharp amended statement**: `Papers.arxiv_1909_07605.repaired_student_powerlaw_identity` (and `integral_toSphere_studentKernel_eq_multivariateTPDFReal`), proving
  $$\int_{g_\perp^{-1}(D)} \omega_3^{\nu - 1}\,d\boldsymbol{\omega} = \int_D (x_1^2 + x_2^2 + 1)^{-(2 + \nu)/2}\,dx$$
  for every `ν : ℝ` and every measurable domain `D ⊆ ℝ²`, and matching `TauCeti.Probability.multivariateTPDFReal 0 (ν⁻¹ • 1) ν` up to the normalization factor `ν / (2π)` for all `0 < ν`.

## Source & Attribution

- **Title**: *Integration and Simulation of Bivariate Projective-Cauchy Distributions within Arbitrary Polygonal Domains*
- **Author(s)**: Jonathan Dupuy, Laurent Belcour, Eric Heitz
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1909.07605v1 (`arXiv:1909.07605v1`, 2019-09-17); arXiv math.PR (2019)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers.arxiv_1909_07605` are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Every formalizable mathematical statement, corollary, geometric relation, discussion extension, and appendix pseudocode routine from the compiled preprint `cauchy.tex` is formalized faithfully inside `namespace Papers.arxiv_1909_07605` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

Two quantitative discrepancies present in the source preprint are disproved on concrete geometric domains and paired with sharp amended statements in `Papers/arxiv_1909_07605/Errata.lean` (documented in `## Formalization Notes`):

1. **Missing `(2π)⁻¹` factor in Eq. (20) (Section 5) and `IntegrateCauchyStd` (Section 7, Listing 1)**: the printed Girard solid-angle expression evaluates to `2π * ∫_P f_std(x) dx` rather than `∫_P f_std(x) dx`; multiplying by `(2π)⁻¹` yields the exact normalized Cauchy integral.
2. **Directional power-law exponent in Section 6 (`On Student Distributions`, Eqs. (21)–(24))**: weighting the spherical surface measure `dω` on `g_⊥⁻¹(D)` by `ω₃^ν` yields `(x₁² + x₂² + 1)^(-(3 + ν)/2) dx` rather than `(x₁² + x₂² + 1)^(-(2 + ν)/2) dx`; the bivariate Student-$t$ integrand `(x₁² + x₂² + 1)^(-(2 + ν)/2)` arises from the directional weight `ω₃^(ν - 1)`.

## Module Structure

| Module | Paper Section | Key Formalized Contents |
|:--- |:--- |:--- |
| `Projection.lean` | Sections 1–3 (Eq. (1), Eq. (4), Fig. 3) | Gnomonic projection `gnomonic` and inverse `gnomonicInv` between `openUpperHemisphere d ⊆ S^d` and `ℝ^d`, topological/measurable equivalences, two-to-one antipodal invariance, and foreshortening relation `sin θ = 1 / ‖x‖`. |
| `SurfaceJacobian.lean` | Sections 1–3, 5, 6 (Section 2, Eqs. (6)–(7)) | Explicit Fréchet derivative `gnomonicInvFDeriv`, Gram matrix determinant `(‖x‖² + 1)^(-(d+1)/2)`, `d = 2` cross-product area and foreshortening `‖x‖² dω = sin θ dx`, `d = 1` relation, and `toSphere` measure transport. |
| `StandardCauchy.lean` | Sections 1–3 (Eqs. (2)–(3), Eq. (5), Eqs. (9)–(10)) | `cauchyNDPDF`, `cauchyStdPDF`, uniform-sphere pushforward equivalence on `S^d` and `openUpperHemisphere d`, conditional variate simulation `cauchyStd_truncated_simulation_hasLaw`, and solid-angle integration `eq_integral_std_result`. |
| `EllipticalCauchy.lean` | Section 4 (Eqs. (11)–(19)) | Location-scale-correlation equivalence `lscForwardAffineEquiv`, Jacobian `eq_jacobian`, closed-form density `cauchyEllipticPDF_closedForm`, pushforward invariance, conditional simulation, and bounded integral invariance. |
| `PolygonTriangles.lean` | Section 5 (triangles, Eq. (20)) | LSC affine automorphism on `Polygon.enclosedRegion` and `Polygon.IsSimple`, tangent ray alignment on `S^2`, Euclidean-to-spherical triangle bijection, and Girard triangle integration with positive witness `rightUnitTriangle`. |
| `SphericalPolygonAngles.lean` | Section 5 (Eq. (20) for $N$-gons) | Oriented tangent-plane sector angle `gnomonicSectorAngle`, interior vertex angles `sphericalPolyInteriorAngle`, and Girard's solid-angle formula `eq_solid_angle_simple` for arbitrary simple $N$-gons via ear-clipping induction. |
| `PolygonalDomains.lean` | Section 5 (triangulation & polygonal simulation) | Polyhedral triangulation integration `exists_triangulation_integral_cauchyStd` and `exists_triangulation_integral_cauchyElliptic`, conditional simulation, and convex (`unitSquarePolygon`) and non-convex (`dartPolygon`) witnesses. |
| `EllipticalDomainsAndStudentT.lean` | Section 6 (Elliptical domains & Student-$t$, Eqs. (21)–(24)) | Elliptical domain automorphisms (`affineEllipse`, `axisEllipse`), isocontour sublevel sets, bivariate Cauchy identification with `TauCeti.Probability.multivariateTMeasure` (`ν = 1`), and general-`ν` Student-$t$ directional integral equivalence. |
| `Algorithms.lean` | Section 7 (Appendix: Pseudocode, Listings 1–2) | Formal definitions and correctness proofs for all eight Appendix pseudocode routines (`PlaneToHemisphere`, `HemisphereToPlane`, `SimulateCauchyStd`, `IntegrateCauchyStd`, `LSCForward`, `LSCBackward`, `SimulateCauchyElliptic`, `IntegrateCauchyElliptic`). |
| `Errata.lean` | Sections 5, 6, 7 (Eq. (20), Eqs. (21)–(24), Listing 1) | Compiling counterexamples on genuine geometric domains and sharp amended statements for the two source discrepancies. |
