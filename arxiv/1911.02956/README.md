# Formalization of `arXiv:1911.02956v1`: On Contact Screen Conformal Null Submanifolds

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Samuel Ssekajja, *On contact screen conformal null submanifolds*
(`arXiv:1911.02956v1`, `math.DG`, 6 Nov 2019). Every compiled definition, identity, example,
theorem, and corollary in `main.tex` is formalized in `namespace Papers.arxiv_1911_02956` and
verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), together with verified repairs and explicit counterexamples for two source
statement discrepancies detailed in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *On contact screen conformal null submanifolds*
- **Author(s)**: Samuel Ssekajja
- **Copyright**: Copyright © 2019 Samuel Ssekajja (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1911.02956 (`arXiv:1911.02956v1`); arXiv math.DG (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: Built directly on `TauCeti.AlmostContactStructure`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric`, `CovariantDerivative.pullback`
  (`PaperLib.Geometry.Riemannian.PullbackConnection`), `ContMDiffNondegenerateMetric.sectionalCurvature`
  (`PaperLib.Geometry.PseudoRiemannian.Curvature`), `TauCeti.IsContMDiffDistribution`,
  `TauCeti.IsInvolutiveDistribution`, `TauCeti.IntegralManifold`, and `Manifold.IsImmersion`.
- **Repaired source discrepancies** (see [Formalization Notes](#formalization-notes)):
  - **Theorem 3.6, Eq. (3.8) (`main.tex:237`)**: for general radical rank `r ≥ 1`, the
    differential equation acquires the radical shape-operator term
    `-∑_{k=1}^r θ_i(A_{N_k} ξ_j) h^l_k(V_i, U_i)` (`conformalFactor_diffEq_repaired`), vanishes
    unconditionally for `r = 1` (`conformalFactor_diffEq_rank_one`), and fails without that term for
    `r = 2` (`counterexample_unamended_eq_3_8`, `not_forall_conformalFactorDiffEqLHS_eq_zero`), while
    `c = -3`, curvature formula `(3.9)`, and Corollary 3.7 hold unconditionally for all `r ≥ 1`.
  - **Contact metric identity, Eq. (2.12) (`main.tex:117`)**: under the exterior-derivative
    convention `2 dη(X, Y) = X(η Y) - Y(η X) - η([X, Y])` matching `N_{φ̄} + 2 dη ⊗ ζ = 0`, an
    indefinite Sasakian manifold satisfies `dη(X, Y) = ḡ(X, φ̄ Y) = -ḡ(φ̄ X, Y)`
    (`IsIndefiniteSasakian.dEta_eq_neg_metric_φ_left`, refuted opposite sign in
    `IsIndefiniteSasakian.not_forall_dEta_eq_metric_φ_left`).

## Module Map

| File | Paper Coverage & Key Declarations |
| :--- | :--- |
| [`IndefiniteSasakian.lean`](Papers/arxiv_1911_02956/IndefiniteSasakian.lean) | `main.tex:113–133` (Eqs. (2.10)–(2.15)): `IndefiniteAlmostContactMetricStructure`, `IsContactMetric`, `IsNormalContact`, `IsIndefiniteSasakian`, `IsPhiSection`, `IsIndefiniteSasakianSpaceForm`, and Eq. (2.12) sign analysis |
| [`HeisenbergSpaceForm.lean`](Papers/arxiv_1911_02956/HeisenbergSpaceForm.lean) | Concrete `ℝ^{2n+1}_{2q}(-3)` indefinite Heisenberg Sasakian space-form models, Boothby–Wang horizontal lifts, and benchmark ambient spaces `heisenbergR5_2` (`ℝ⁵₂(-3)`) and `heisenbergR9_4` (`ℝ⁹₄(-3)`) |
| [`NullSubmanifold.lean`](Papers/arxiv_1911_02956/NullSubmanifold.lean) | `main.tex:59–87`: pullback Levi-Civita connection, `inducedMetricCLM`, `normalSubspace`, `radicalSubspace`, `duggal_bejancu_four_class_classification`, and `CoisotropicNullRigging` with smooth `oneFormTheta` and `screenProj` |
| [`GaussWeingarten.lean`](Papers/arxiv_1911_02956/GaussWeingarten.lean) | `main.tex:86–104` (Eqs. (2.1)–(2.7)): `inducedConnection`, `screenConnection`, `nullSecondFundForm`, `screenSecondFundForm`, `nullShapeOp`, `screenShapeOp`, `transversalForm`, Gauss–Weingarten identities, non-metricity `deriv_inducedMetric_eq`, screen metricity, and `oneFormTheta_nullShapeOp_add_eq_zero` |
| [`NullCurvature.lean`](Papers/arxiv_1911_02956/NullCurvature.lean) | `main.tex:104–113` (Eqs. (2.8)–(2.9)): Frobenius screen integrability equivalences (`isInvolutiveDistribution_screen_iff_screenSecondFundForm_symm`, `forall_exists_integralManifold_screen_iff`) and ambient/screen Gauss–Codazzi equations with Codazzi scalar contractions |
| [`ContactSubmanifold.lean`](Papers/arxiv_1911_02956/ContactSubmanifold.lean) | `main.tex:134–153, 195–221` (Eqs. (2.16)–(2.22), (3.3)–(3.6), Definition 3.4): `ζ_not_mem_radicalSubspace`, `ContactCoisotropicRigging`, `U`, `V`, `oneFormU`, `oneFormV`, `distD0`, `distD`, `distD'`, `φ`, Sasakian submanifold identities, `IsContactScreenConformalWith`, and `IsContactScreenConformal` |
| [`LocallyScreenConformal.lean`](Papers/arxiv_1911_02956/LocallyScreenConformal.lean) | `main.tex:169–183` (Definition 3.1, Eq. (3.1), Duggal–Sahin Theorem 5.2.3, Example 3.2): `IsScreenLocallyConformalWith`, `IsScreenLocallyConformal`, screen integrability, `semiEuclideanR5_2`, `example32Rigging`, and `isScreenLocallyConformalWith_example32` |
| [`ScreenConformal.lean`](Papers/arxiv_1911_02956/ScreenConformal.lean) | `main.tex:184–233` (Theorem 3.3, Eq. (3.2), Theorem 3.5, Eq. (3.7)): `not_isScreenLocallyConformal`, `not_exists_isScreenLocallyConformal`, `isInvolutiveDistribution_screen_iff_of_isContactScreenConformal`, `nullShapeOp_symm_on_screen_iff_of_isContactScreenConformal`, and `forall_exists_integralManifold_screen_iff_of_isContactScreenConformal` |
| [`SpaceFormClassification.lean`](Papers/arxiv_1911_02956/SpaceFormClassification.lean) | `main.tex:234–314` (Theorem 3.6, Eqs. (3.8)–(3.20), and Corollary 3.7): `spaceForm_curvature_eq_neg_three`, `conformalFactor_diffEq_repaired`, `conformalFactor_diffEq_rank_one`, `curvatureTensor_eq_of_isContactScreenConformal`, `contactScreenConformal_spaceForm_classification`, and `not_exists_isContactScreenConformal_of_ne_neg_three` |
| [`BoothbyWangPullback.lean`](Papers/arxiv_1911_02956/BoothbyWangPullback.lean) | Euclidean open-domain tangent/pullback bridges and pullback covariant derivatives along horizontal lifts in `ℝ^{2n+1}_{2q}(-3)` |
| [`BoothbyWangCylinder.lean`](Papers/arxiv_1911_02956/BoothbyWangCylinder.lean) | `BoothbyWangCylinder`, `cylRigging`, base-metric second fundamental forms/shape operators, and `isContactScreenConformalWith_cylRigging` criterion |
| [`CurvedConeExample.lean`](Papers/arxiv_1911_02956/CurvedConeExample.lean) | Non-vacuity witness in `ℝ⁵₂(-3)` (`curvedConeR5Rigging`, non-constant positive `coneR5Phi`, `exists_curved_contactScreenConformal_heisenbergR5_2`) |
| [`SpaceFormExamples.lean`](Papers/arxiv_1911_02956/SpaceFormExamples.lean) | Rank-`2` counterexample in `ℝ⁹₄(-3)` (`coupledR9Rigging`, `coupledR9_conformalFactorDiffEqLHS_point`, `counterexample_unamended_eq_3_8`, `not_forall_conformalFactorDiffEqLHS_eq_zero`) |

## Formalization Notes

This section records verified statement discrepancies and typographical notes between the compiled
LaTeX source `main.tex` (`arXiv:1911.02956v1`, Samuel Ssekajja, *On contact screen conformal null
submanifolds*) and the Lean 4 formalization in `Papers/arxiv_1911_02956/`. All counterexample and
repaired theorems compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Omitted Radical Shape-Operator Term in Theorem 3.6 Differential Equation (3.8)

- **Source location**: `main.tex` (`arXiv:1911.02956v1`), Section 3, Theorem 3.6, Eq. (3.8)
  (line 237), and proof Eqs. (3.13)–(3.20) (lines 264–308).
- **Description**: In contracting the ambient Gauss–Codazzi curvature equation Eq. (2.8) against
  `N_i` to derive Eq. (3.13) (`ḡ(R̄(X, Y)(P Z), N_i) - φ_i ḡ(R̄(X, Y)(P Z), ξ_i)`), the component
  along `N_i` receives an additional contribution from the radical part of the null shape operators
  `A_{N_k}`:
  ```text
  ∑_{k=1}^r (h^l_k(X, P Z) θ_i(A_{N_k} Y) - h^l_k(Y, P Z) θ_i(A_{N_k} X)),
  ```
  because on a coisotropic `r`-null submanifold `A_{N_k}` maps into `TM = S(TM) ⊕ Rad(TM)` rather
  than `S(TM)` alone. Specializing to `X = ξ_j` and `(Y, P Z) = (V_i, U_i)` (or `(U_i, V_i)`) adds
  the term
  ```text
  -∑_{k=1}^r θ_i(A_{N_k} ξ_j) h^l_k(V_i, U_i)
  ```
  identically to the right-hand sides of Eqs. (3.19) and (3.20).
- **Effect on Theorem 3.6 and Corollary 3.7**:
  - When subtracting Eq. (3.19) from Eq. (3.20), the additional term cancels identically, so
    `c = -3` (`ContactCoisotropicRigging.spaceForm_curvature_eq_neg_three`), the induced curvature
    formula Eq. (3.9) (`curvatureTensor_eq_of_isContactScreenConformal`), and Corollary 3.7
    (`not_isContactScreenConformal_of_ne_neg_three`,
    `not_exists_isContactScreenConformal_of_ne_neg_three`) all hold without modification for every
    radical rank `r ≥ 1`.
  - In rank `r = 1`, skew-orthogonality `θ_i(A_{N_i} u) = 0` (`oneFormTheta_nullShapeOp_self`) makes
    the omitted sum vanish identically, so Eq. (3.8) holds as printed
    (`ContactCoisotropicRigging.conformalFactor_diffEq_rank_one`, and more generally whenever
    `θ_i(A_{N_k} ξ_j) = 0` in `conformalFactor_diffEq_of_oneFormTheta_nullShapeOp_eq_zero`).
  - For arbitrary rank `r ≥ 1`, the sharp differential equation is proved in
    `Papers.arxiv_1911_02956.ContactCoisotropicRigging.conformalFactor_diffEq_repaired` (and
    `conformalFactorDiffEqLHS_eq`):
    ```text
    (ξ_j φ_i) h^l_i(V_i, U_i)
      - ∑_k (φ_k τ_{ik}(ξ_j) + φ_i τ_{ki}(ξ_j)) h^l_k(V_i, U_i)
      - ∑_k θ_i(A_{N_k} ξ_j) h^l_k(V_i, U_i) = 0.
    ```
- **Verified counterexample for `r = 2`**:
  - `Papers.arxiv_1911_02956.coupledR9_conformalFactorDiffEqLHS_point`,
    `Papers.arxiv_1911_02956.counterexample_unamended_eq_3_8`, and
    `Papers.arxiv_1911_02956.not_forall_conformalFactorDiffEqLHS_eq_zero` construct an explicit
    smooth `7`-dimensional contact screen conformal coisotropic `2`-null submanifold
    `CoupledR9Domain` in the indefinite Heisenberg Sasakian space form `ℝ⁹₄(-3)` (`heisenbergR9_4`),
    with smooth positive conformal factors `φ_0(q) = 2 - (4 / 3) u_3`, `φ_1(q) = 2 + (3 / 4) u_3`
    and everywhere non-vanishing `h^l_i(V_i, U_i)` and `h^*_i(V_i, U_i)`, at whose basepoint
    `coupledR9Point = (3, 4, 0, 0, 0, 0, 0)` the unamended left-hand side of Eq. (3.8) evaluates to
    `72 / 3125 ≠ 0`.

### 2. Exterior-Derivative Sign Convention in Section 2, Eq. (2.12)

- **Source location**: `main.tex` (`arXiv:1911.02956v1`), Section 2, Eq. (2.12) (line 117)
  together with `N_{φ̄} + 2 dη ⊗ ζ = 0` (line 119), Eq. (2.13) (line 121), and Eq. (2.14)
  (line 125).
- **Description**: Eq. (2.12) writes `dη(X, Y) = ḡ(φ̄ X, Y)` alongside the normality condition
  `N_{φ̄} + 2 dη ⊗ ζ = 0` and the Sasakian identity Eq. (2.13)
  `(∇̄_X φ̄) Y = ḡ(X, Y) ζ - η(Y) X` (which implies Eq. (2.14), `∇̄_X ζ = -φ̄ X`). Under the
  standard exterior-derivative convention `2 dη(X, Y) = X(η Y) - Y(η X) - η([X, Y])` required by
  `N_{φ̄} + 2 dη ⊗ ζ = 0`, the Levi-Civita relation `∇̄_X ζ = -φ̄ X` forces
  `dη(X, Y) = ḡ(X, φ̄ Y) = -ḡ(φ̄ X, Y)` rather than `ḡ(φ̄ X, Y)`.
- **Lean verification**:
  - `Papers.arxiv_1911_02956.IndefiniteAlmostContactMetricStructure.IsIndefiniteSasakian.dEta_eq`
    and `IsIndefiniteSasakian.dEta_eq_neg_metric_φ_left` prove that every indefinite Sasakian
    manifold satisfies `dη(X, Y) = ḡ(X, φ̄ Y) = -ḡ(φ̄ X, Y)` and is normal contact
    (`IsIndefiniteSasakian.isNormalContact`).
  - `Papers.arxiv_1911_02956.IndefiniteAlmostContactMetricStructure.IsIndefiniteSasakian.not_forall_dEta_eq_metric_φ_left`
    constructively refutes the opposite sign `dη(X, Y) = ḡ(φ̄ X, Y)` under the same exterior
    derivative normalization.

### 3. Minor Typographical and Notational Notes

- **Eq. (2.7) (`main.tex:102`)**: prints `θ_j(A_{N_i} X) + θ_i(A_{N_j} X)` without an explicit
  `= 0`; proved in full as
  `Papers.arxiv_1911_02956.CoisotropicNullRigging.oneFormTheta_nullShapeOp_add_eq_zero`.
- **Example 3.2 (`main.tex:181`)**: prints `h_2^* = 1/2` as shorthand for `h_2^*(X, X) = 1/2` on
  the `1`-dimensional screen distribution `S(TM) = Span{X}`, immediately after stating
  `h_2^*(ξ_1, X) = h_2^*(ξ_2, X) = 0`; formalized in full in
  `Papers.arxiv_1911_02956.example32_screenSecondFundForm_one_X_X` and
  `isScreenLocallyConformalWith_example32`.
- **Index typos**: `main.tex` lines 173, 212, and 235 print `i ∈ {i, ..., r}` for `i ∈ {1, ..., r}`;
  Eq. (2.8) (line 108) and Eq. (3.13) (line 270) omit the superscript `l` on `h_j`; and Eq. (3.12)
  (line 260) writes `u_j(Y)` for `u_i(Y)`. Each is formalized cleanly with the intended indices in
  `NullCurvature.lean`, `LocallyScreenConformal.lean`, `ContactSubmanifold.lean`, and
  `SpaceFormClassification.lean`.
