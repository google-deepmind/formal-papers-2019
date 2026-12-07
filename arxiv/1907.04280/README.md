# Formalization of `arXiv:1907.04280`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Manuel Mañas's lecture notes *"Revisiting Biorthogonal Polynomials. An $LU$ factorization discussion"* (`arXiv:1907.04280`, `paper.tex`), placed in `namespace Papers.arxiv_1907_04280`.

## Source & Attribution

- **Title**: *Revisiting Biorthogonal Polynomials. An $LU$ factorization discussion*
- **Author(s)**: Manuel Mañas
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1907.04280 (`arXiv:1907.04280v1`); arXiv math.CA
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source coverage**: All 46 compiled propositions and 9 definitions in `paper.tex` (`1–1996`, Sections 2–6) are formalized faithfully in `namespace Papers.arxiv_1907_04280` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The two historical portraits in Section 6.1 (`Elwin_Bruno_Christoffel.JPG` and `Geronimus.jpg`) contain no mathematical statements.
- **Statement discrepancies and clarified conventions**:
  - Fifteen compiled formula discrepancies in `paper.tex` are repaired in the main modules and paired with explicit standard-Lean-axioms witnesses in [`ErrataExamples.lean`](Papers/arxiv_1907_04280/ErrataExamples.lean); see [Formalization Notes](#formalization-notes) for line-by-line documentation.
  - Clarified regularity guards, indexing conventions, and minor notational slips (Section 2.1 LDU nonsingularity guard, Section 2.3 integral measure display, Proposition 4 range `l ≤ k`, Section 3.1 original block-label indexing, Proposition 21 quadrature weights, Section 6.4 Gram accent, and Proposition 46 mixed kernel jet and per-root ordering of $\mathcal{W}$) are documented under [Clarified Hypotheses, Indexing & Notational Conventions](#clarified-hypotheses-indexing--notational-conventions).

## Module Map

| Module | Paper Section (`paper.tex`) | Key Definitions & Theorems |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_1907_04280/Defs.lean) | Sec. 2–3 (`189–938`, Defs. 1–4) | `IsFinUnitLower`, `IsFinUnitUpper`, `HasFinLDU`, `schurComplement₁₁`, `gramMatrix`, `IsHankelMatrix`, `IsQuasiDefinite`, `GaussBorelData`, `poly₁`, `poly₂`, `quasiDet₁`, `quasiDetLast`, `secondKindSeries₁`, `secondKindComplex₁`, `spectralMatrix₁`, `cdKernel`, `mixedCdKernel` |
| [`FiniteLDU.lean`](Papers/arxiv_1907_04280/FiniteLDU.lean) | Sec. 2.1–2.2 (`204–369`, Props. 1–2) | `schurComplement_ldu_factorization`, `existsUnique_finLDU_of_leadingPrincipal_det_ne_zero`, `finLDU_iff_leadingPrincipal_det_ne_zero`, `finLDU_of_rank_leadingPrincipal`, `finLDU_rank_converse_false`, `cholesky_symm_of_finLDU`, `cholesky_hermitian_of_finLDU`, `cholesky_posDef_hermitian`, `cholesky_posDef_real` |
| [`BiorthogonalBasics.lean`](Papers/arxiv_1907_04280/BiorthogonalBasics.lean) | Sec. 2.3, Sec. 3, Sec. 3.2 (`388–538, 722–753`, Props. 3–5, 8) | `bilinearForm_eq_sum_gramMatrix`, `schwartzKernel_adjoint`, `tsum_monomialVec_mul_invMonomialVec`, `existsUnique_gaussBorel`, `gaussBorel_symm_eq`, `measureBilinearForm_leadingPrincipal_posDef`, `measureBilinearForm_normSq_pos`, `orthogonality_poly₁_monomial`, `orthogonality_monomial_poly₂`, `biorthogonality_poly`, `secondKindSeries₁_eq_infMul`, `secondKindSeries₂_eq_infMul`, `secondKindComplex₁_eq_tsum`, `secondKindComplex₂_eq_tsum` |
| [`QuasiDetAndSpectral.lean`](Papers/arxiv_1907_04280/QuasiDetAndSpectral.lean) | Sec. 3.1, 3.3–3.4 (`562–720, 767–938`, Props. 6–7, 9–14) | `quasiDet_heredity_threeBlock`, `quasiDet_heredity_subset`, `poly₁_eq_quasiDetLast`, `normSq_eq_quasiDetLast`, `poly₂_eq_quasiDetLast`, `spectralMatrix₁_isLowerUniHessenberg`, `spectrality_poly₁`, `spectrality_poly₂`, `eigenvalue_leadingPrincipal_spectralMatrix₁_iff_root`, `cdKernel_proj_right`, `cdKernel_eq_aitkenBergCollar`, `cdKernel_reproducing` |
| [`HankelReduction.lean`](Papers/arxiv_1907_04280/HankelReduction.lean) | Sec. 4.1–4.2, 4.4 (`941–1083, 1156–1200`, Props. 15–17, 22–23) | `isHankelMatrix_iff_shift_comm`, `spectral_twistor_of_shift_comm`, `spectralMatrix_hankel_tridiagonal`, `threeTerm_poly`, `threeTerm_secondKindSeries`, `threeTerm_secondKindComplex`, `heine_integral_representation`, `hankel_cdKernel_formula`, `hankel_confluent_cdKernel_formula`, `hankel_mixedCdKernel_formula`, `hankel_mixedCdKernel_secondKindComplex` |
| [`HankelQuadrature.lean`](Papers/arxiv_1907_04280/HankelQuadrature.lean) | Sec. 4.3 (`1084–1155`, Props. 18–21) | `poly₁_roots_in_domain_and_simple`, `eigenvalues_leadingPrincipal_spectralMatrix_in_domain`, `modalMatrix`, `det_modalMatrix`, `leadingPrincipal_spectralMatrix_pow_modal`, `moment_eq_infMatPow_spectralMatrix`, `gaussQuadWeight`, `gaussian_quadrature_exact`, `gaussian_quadrature_poly` |
| [`PearsonWeights.lean`](Papers/arxiv_1907_04280/PearsonWeights.lean) | Sec. 5 (`1202–1240, 1318–1345`, Def. 5, Prop. 24) | `pearsonDomain`, `PearsonWeightData`, `tendsto_p₂_mul_poly_mul_u_hi`, `PearsonWeightData.shift`, `PearsonWeightData.isQuasiDefinite_of_pos`, `hermitePearsonWeight`, `laguerrePearsonWeight`, `jacobiPearsonWeight`, `jacobiPearsonWeight_H_zero_beta` |
| [`ClassicalOperators.lean`](Papers/arxiv_1907_04280/ClassicalOperators.lean) | Sec. 5 (`1234–1295`, Props. 24–25, 27–28) | `pearson_ibp`, `pearson_ibp_univ`, `polyShiftOp`, `classical_moment_matrix_symmetry`, `classicalDiffOp`, `classicalDiffOp_selfAdjoint`, `classicalDiffOpInfMatrix`, `classicalDiffOp_gram_symmetry` |
| [`ClassicalLU.lean`](Papers/arxiv_1907_04280/ClassicalLU.lean) | Sec. 5 (`1268–1278`, Prop. 26) | `GaussBorelData.S₂_eq_S₁_of_symm`, `gaussBorel_H_zero_eq`, `classical_lu_shift_relation`, `classical_normSq_step`, `classical_normSq_step_pos` |
| [`ClassicalSpectrum.lean`](Papers/arxiv_1907_04280/ClassicalSpectrum.lean) | Sec. 5 (`1275, 1297–1345`, Prop. 29) | `dressedDerivMatrix`, `spectralMatrix_comm_dressedDeriv`, `classicalDiffOp_diagonalization`, `classicalDiffOp_eigenfunction`, `classical_S₁_subdiag`, `hermite_*`, `laguerre_*`, `jacobi_*` |
| [`ChristoffelSimple.lean`](Papers/arxiv_1907_04280/ChristoffelSimple.lean) | Sec. 6.2–6.3 (`1393–1607`, Defs. 6, 8, Props. 30, 32–33, 35–37) | `christoffelBilinearForm`, `IsLinearSpectralTransform`, `christoffel_gramMatrix_eq`, `linearSpectral_gramMatrix_eq`, `markov_*_shift`, `christoffelConnector`, `simpleChristoffelConnector_bidiagonal`, `simpleChristoffel_cdKernel`, `simpleChristoffel_formulas`, `simpleChristoffel_quasiDet`, `simpleChristoffel_hankel_formulas` |
| [`ChristoffelGeneral.lean`](Papers/arxiv_1907_04280/ChristoffelGeneral.lean) | Sec. 6.3 (`1614–1673`, Def. 9, Props. 38–39) | `RootMultData`, `nodalPoly`, `jetVec`, `borderedMatrix`, `christoffelJetMatrix`, `generalChristoffel_formulas`, `quasiDetLast_eq_det_div_det`, `christoffel_det_formula`, `classicalChristoffel_det_formula` |
| [`GeronimusTransform.lean`](Papers/arxiv_1907_04280/GeronimusTransform.lean) | Sec. 6.2, 6.4 (`1417–1480, 1675–1831`, Def. 7, Props. 31, 33–34, 40–45) | `IsGeronimusTransform`, `geronimus_gramMatrix_eq`, `simpleGeronimusForm`, `geronimusMeasureBilinearForm`, `hankelLinearSpectralMeasureForm`, `geronimusConnector`, `generalGeronimusConnector_banded`, `simpleGeronimusConnector_bidiagonal`, `simpleGeronimus_secondKindSeries₁`, `simpleGeronimus_connector_coeff`, `simpleGeronimus_quasiDet_poly₁_H`, `simpleGeronimus_cdKernel`, `simpleGeronimus_mixedCdKernel`, `simpleGeronimus_poly₂`, `simpleGeronimus_quasiDet_poly₂` |
| [`GeronimusGeneral.lean`](Papers/arxiv_1907_04280/GeronimusGeneral.lean) | Sec. 6.4 (`1699–1858`, Props. 40, 42–46) | `complexMeasureForm`, `geronimusComplexMeasureForm`, `simpleGeronimus_complexMeasure_formulas`, `geronimusQuotientPoly`, `geronimusResiduePoly`, `jetVec_geronimusQuotientPoly_eq_eval_residuePoly`, `geronimusWMatrix_transpose`, `geronimusWMatrix_antiLowerTriangular`, `geronimusWMatrix_singleton_revRows_upperTriangular`, `generalGeronimus_formulas`, `complexCauchyJet_eq_iteratedDeriv`, `complexMeasure_generalGeronimus_formulas` |
| [`ErrataExamples.lean`](Papers/arxiv_1907_04280/ErrataExamples.lean) | Compiled discrepancies | Standard-Lean-axioms counterexample theorems `erratum_389_*` through `erratum_1772_*` |

## Upstream Carriers

The formalization reuses shared carriers from `Mathlib` (`Matrix`, `Polynomial`, `MeasureTheory`, `SpecialFunctions`) and `PaperLib`:
- `PaperLib.LinearAlgebra.Matrix.GaussBorel` (`Matrix.IsInfLowerTriangular`, `Matrix.IsInfUpperTriangular`, `Matrix.infMul`, `Matrix.infLowerInv`, `Matrix.infUpperInv`, `Matrix.infShift`, `Matrix.infDiag`)
- `PaperLib.LinearAlgebra.Matrix.SchurComplement` (`Matrix.genSchurComplement₁₁`, `Matrix.blockLowerShear`, `Matrix.blockUpperShear`, `Matrix.fromBlocks_eq_blockLowerShear_mul_blockUpperShear₁₁`)
- `PaperLib.Analysis.OrthogonalPolynomials.{DiscreteOrthogonality,Jacobi,Laguerre.Basic}` (Gaussian, Gamma/Beta integrals and classical weight identities used in `PearsonWeights.lean`)

## Verification

```bash
lake build --no-ansi -q Papers_arxiv_1907_04280
```

## Formalization Notes

Compiled formula discrepancies and clarified conventions identified while formalizing Manuel Mañas, *"Revisiting Biorthogonal Polynomials. An $LU$ factorization discussion"* (`arXiv:1907.04280`, `paper.tex`). Every numbered discrepancy below has both a repaired formalization in `Papers.arxiv_1907_04280` and a public standard-Lean-axioms witness (`propext`, `Classical.choice`, `Quot.sound`) on canonical carriers in [`ErrataExamples.lean`](Papers/arxiv_1907_04280/ErrataExamples.lean).

1. **Gram matrix polynomial expansion start index (`paper.tex:389–390`, Section 2.3)**:
   - *Compiled text*: Writes $\langle P(x), Q(y) \rangle = \sum_{k=1,\dots,\deg P;\, l=1,\dots,\deg Q} p_k G_{k,l} q_l$.
   - *Discrepancy*: Starting the sums at $k = 1, l = 1$ drops the constant ($k = 0$ and $l = 0$) terms of $P$ and $Q$.
   - *Witness*: `Papers.arxiv_1907_04280.erratum_389_gram_expansion_zero_index` in [`ErrataExamples.lean`](Papers/arxiv_1907_04280/ErrataExamples.lean) on the Legendre weight with $P(x) = Q(x) = x + 1$ ($8/3 \ne 2/3$).
   - *Repair*: Sum over `range (natDegree + 1)` starting at $0$ in `Papers.arxiv_1907_04280.bilinearForm_eq_sum_gramMatrix` ([`BiorthogonalBasics.lean`](Papers/arxiv_1907_04280/BiorthogonalBasics.lean)).

2. **Cauchy kernel geometric series (`paper.tex:459`, Section 2.3)**:
   - *Compiled text*: States $(\chi(x))^\top \chi^*(y) = (x - y)^{-1}$ for $|y| < |x|$, where $\chi(x) = (1, x, x^2, \dots)^\top$ and $\chi^*(y) = (y^{-1}, y^{-2}, \dots)^\top$.
   - *Discrepancy*: The general term is $x^n y^{-(n+1)}$, which diverges when $|y| < |x|$ and converges for $|x| < |y|$ to $(y - x)^{-1}$.
   - *Witness*: `Papers.arxiv_1907_04280.erratum_459_divergent_of_abs_lt` (non-summability at $x = 2, y = 1$) and `Papers.arxiv_1907_04280.erratum_459_sign_flip` (sum $(2 - 1)^{-1} \ne (1 - 2)^{-1}$ at $x = 1, y = 2$) in [`ErrataExamples.lean`](Papers/arxiv_1907_04280/ErrataExamples.lean).
   - *Repair*: Formalized as `Papers.arxiv_1907_04280.tsum_monomialVec_mul_invMonomialVec` in [`BiorthogonalBasics.lean`](Papers/arxiv_1907_04280/BiorthogonalBasics.lean) for $\|x\| < \|y\|$ with sum $(y - x)^{-1}$.

3. **Bottom row of $\Theta_{\{1,2\}}(A)$ matrix display (`paper.tex:615`, Section 3.1)**:
   - *Compiled text*: In the boxed Gel'fand–Retakh matrix display for $\Theta_{\{1,2\}}(A)$, prints the bottom row as $(A_{1,3}, A_{2,3}, \boxed{A_{3,3}})$.
   - *Discrepancy*: By `paper.tex:609` and `616–626`, the bottom-left block of $A$ is $(A_{3,1}, A_{3,2})$, which differs from $(A_{1,3}, A_{2,3})$ whenever $A$ is not symmetric.
   - *Witness*: `Papers.arxiv_1907_04280.erratum_615_quasidet_bottom_row` in [`ErrataExamples.lean`](Papers/arxiv_1907_04280/ErrataExamples.lean) on `!![1, 0, 1; 0, 1, 0; 0, 0, 1]` ($1 \ne 0$).
   - *Repair*: Formalized consistently with bottom-left block $(A_{3,1}, A_{3,2})$ in `Papers.arxiv_1907_04280.quasiDet_heredity_threeBlock` and `Papers.arxiv_1907_04280.quasiDet_heredity_subset` ([`QuasiDetAndSpectral.lean`](Papers/arxiv_1907_04280/QuasiDetAndSpectral.lean)).

4. **Block matrix inverse $(1, 2)$ block (`paper.tex:636`, Section 3.1)**:
   - *Compiled text*: Prints $-A_{1,1}^{-1} A_{1,2} (A_{2,2} - A_{2,1} A_{1,1}^{-1} A_{1,2})$ in the $(1, 2)$ entry of $\begin{pmatrix} A_{1,1} & A_{1,2} \\ A_{2,1} & A_{2,2} \end{pmatrix}^{-1}$, omitting the inverse exponent on the Schur complement.
   - *Discrepancy*: The $(1, 2)$ block requires the Schur-complement inverse $-A_{1,1}^{-1} A_{1,2} (A_{2,2} - A_{2,1} A_{1,1}^{-1} A_{1,2})^{-1}$.
   - *Witness*: `Papers.arxiv_1907_04280.erratum_636_block_inv_missing_inv` in [`ErrataExamples.lean`](Papers/arxiv_1907_04280/ErrataExamples.lean) on `!![1, 1; 0, 2]`.
   - *Repair*: The inverse formula with $(A_{2,2} - A_{2,1} A_{1,1}^{-1} A_{1,2})^{-1}$ is proved inside `Papers.arxiv_1907_04280.quasiDet_heredity_threeBlock` ([`QuasiDetAndSpectral.lean`](Papers/arxiv_1907_04280/QuasiDetAndSpectral.lean)) and agrees with `Matrix.fromBlocks_inv`.

5. **Bordered matrix entry in $P_{2,k}(x)$ (`paper.tex:666`, Section 3.1, Proposition 7)**:
   - *Compiled text*: Proposition 7 (*Quasi-determinantal expressions*) prints $G_{k, k-1}$ as the bottom entry of the top-right column in the bordered quasi-determinant for $P_{2,k}(x)$.
   - *Discrepancy*: The column consists of $(G_{0,k}, \dots, G_{k-1, k})^\top$ (matching the right factor of $G = S_1^{-1} H S_2^{-\top}$), which disagrees with $G_{k, k-1}$ whenever $G$ is non-symmetric.
   - *Witness*: `Papers.arxiv_1907_04280.erratum_666_borderedPoly2_index_swap` in [`ErrataExamples.lean`](Papers/arxiv_1907_04280/ErrataExamples.lean) for $G_{k,l} = \delta_{k,l} + \delta_{k,1}\delta_{l,2}$ at $k = 2, x = 1$ ($1 \ne 0$).
   - *Repair*: Formalized with `gramMatrix B i.val k` in `Papers.arxiv_1907_04280.borderedPoly₂Mat` and `Papers.arxiv_1907_04280.poly₂_eq_quasiDetLast` ([`QuasiDetAndSpectral.lean`](Papers/arxiv_1907_04280/QuasiDetAndSpectral.lean)).

6. **Second-kind function $C_2(z)$ matrix factor (`paper.tex:739`, Section 3.2, Proposition 8)**:
   - *Compiled text*: States $C_2(z) = H S_1^{-1} \chi^*(z)$ in Proposition 8 (*$LU$ factorization representation of second kind functions*).
   - *Discrepancy*: For the Gram matrix $G = S_1^{-1} H S_2^{-\top}$ and $P_2 = S_2 \chi$, pairing $\langle \chi^*(z), P_2(y) \rangle$ yields $C_2(z) = S_2 G^\top \chi^*(z) = H S_1^{-\top} \chi^*(z)$ (an upper-triangular matrix multiplying $\chi^*(z)$), not the lower-triangular matrix $H S_1^{-1}$.
   - *Witness*: `Papers.arxiv_1907_04280.erratum_739_secondKindSeries₂` and `Papers.arxiv_1907_04280.erratum_739_secondKindComplex₂` in [`ErrataExamples.lean`](Papers/arxiv_1907_04280/ErrataExamples.lean) on the Jacobi weight $1 - x$ on $(-1, 1)$.
   - *Repair*: Formalized with `(Matrix.infLowerInv d.S₁)ᵀ` in `Papers.arxiv_1907_04280.secondKindSeries₂_eq_infMul` and `Papers.arxiv_1907_04280.secondKindComplex₂_eq_tsum` ([`BiorthogonalBasics.lean`](Papers/arxiv_1907_04280/BiorthogonalBasics.lean)).

7. **Christoffel–Darboux projection upper summation limit (`paper.tex:880–883`, Section 3.4, Proposition 12)**:
   - *Compiled text*: Proposition 12 (*Projection properties*, (1)) states for any $m \in \{0, 1, 2, \dots\}$ that $\langle K_n(x, z), \sum_{j=0}^m \lambda_j P_{2,j}(y) \rangle_u = \sum_{j=0}^n \lambda_j P_{2,j}(z)$ and $\langle \sum_{j=0}^m \lambda_j P_{1,j}(x), K_n(z, y) \rangle_u = \sum_{j=0}^n C_j P_{1,j}(z)$.
   - *Discrepancy*: When $m < n$, terms with $m < j \le n$ are absent from the input sum, so the projection sums only over $0 \le j \le \min(n, m)$ (and the symbol $C_j$ in the second RHS is a misprint for $\lambda_j$).
   - *Witness*: `Papers.arxiv_1907_04280.erratum_880_cdKernel_proj_upper_limit` in [`ErrataExamples.lean`](Papers/arxiv_1907_04280/ErrataExamples.lean) on the Legendre weight with $n = 1, m = 0, \lambda_0 = \lambda_1 = 1, z = 1$ ($1 \ne 2$).
   - *Repair*: Formalized over `range (min n m + 1)` with uniform coefficients `c j` in `Papers.arxiv_1907_04280.cdKernel_proj_right` and `Papers.arxiv_1907_04280.cdKernel_proj_left` ([`QuasiDetAndSpectral.lean`](Papers/arxiv_1907_04280/QuasiDetAndSpectral.lean)).

8. **Hermite differential operator eigenvalue (`paper.tex:1325`, Section 5)**:
   - *Compiled text*: Lists $N_n = -n$ for Hermite polynomials ($p_2 = 1$, $p_1 = -2x$).
   - *Discrepancy*: Since $p_2'(x) + p_1(x) = -2x$, the degree-$n$ coefficient of $P_n'' - 2x P_n'$ is $-2n$, so $N_n = -2n$.
   - *Witness*: `Papers.arxiv_1907_04280.erratum_1325_hermite_eigenvalue` in [`ErrataExamples.lean`](Papers/arxiv_1907_04280/ErrataExamples.lean) at $n = 1$.
   - *Repair*: Formalized as `-2 * (n : ℝ)` in `Papers.arxiv_1907_04280.hermite_eigenvalue` and `Papers.arxiv_1907_04280.hermite_eigenfunction` ([`ClassicalSpectrum.lean`](Papers/arxiv_1907_04280/ClassicalSpectrum.lean)).

9. **Laguerre differential operator eigenvalue (`paper.tex:1333`, Section 5)**:
   - *Compiled text*: Lists $(N_\alpha)_n = -2n$ for Laguerre polynomials ($p_2 = x$, $p_1 = \alpha - x$).
   - *Discrepancy*: Here $p_2'(x) + p_1(x) = \alpha + 1 - x$, so the leading eigenvalue of $x P_n'' + (\alpha + 1 - x) P_n'$ is $-n$, not $-2n$.
   - *Witness*: `Papers.arxiv_1907_04280.erratum_1333_laguerre_eigenvalue` in [`ErrataExamples.lean`](Papers/arxiv_1907_04280/ErrataExamples.lean) at $\alpha = 0, n = 1$.
   - *Repair*: Formalized as `-(n : ℝ)` in `Papers.arxiv_1907_04280.laguerre_eigenvalue` and `Papers.arxiv_1907_04280.laguerre_eigenfunction` ([`ClassicalSpectrum.lean`](Papers/arxiv_1907_04280/ClassicalSpectrum.lean)).

10. **Jacobi $H_0$ / $H_n$ Gamma denominator at $\alpha + \beta + 1 = 0$ (`paper.tex:1338, 1341`, Section 5)**:
    - *Compiled text*: Defines Jacobi weights for all $\alpha, \beta > -1$ (`paper.tex:1222`) and prints $(H_{\alpha,\beta})_0 = \frac{\Gamma(\alpha+1)\Gamma(\beta+1)2^{\alpha+\beta+1}}{(\alpha+\beta+1)\Gamma(\alpha+\beta+1)}$ (along with the $n = 0$ case of `1341`).
    - *Discrepancy*: At the valid Chebyshev parameters $\alpha = \beta = -1/2 > -1$, the denominator $(\alpha + \beta + 1)\Gamma(\alpha + \beta + 1)$ hits a simple pole of $\Gamma$ at $0$ (a removable $0 \cdot \infty$ indeterminate form whose analytic limit is $\Gamma(1) = 1$), whereas the squared norm is $(H_{-1/2,-1/2})_0 = \pi$.
    - *Witness*: `Papers.arxiv_1907_04280.erratum_1338_jacobi_gamma_zero_sum` in [`ErrataExamples.lean`](Papers/arxiv_1907_04280/ErrataExamples.lean) establishes `-1 < α ∧ -1 < β ∧ α + β + 1 = 0 ∧ d.H 0 = Real.pi` at $\alpha = \beta = -1/2$.
    - *Repair*: Unconditional Beta-function expressions valid for all $\alpha, \beta > -1$ are proved in `jacobiPearsonWeight_H_zero_beta` ([`PearsonWeights.lean`](Papers/arxiv_1907_04280/PearsonWeights.lean)) and `jacobi_normSq_zero_beta` ([`ClassicalSpectrum.lean`](Papers/arxiv_1907_04280/ClassicalSpectrum.lean)), while the Gamma formulas (`jacobiPearsonWeight_H_zero`, `jacobi_normSq`) explicitly assume `α + β + 1 ≠ 0` (or `n ≠ 0 ∨ α + β + 1 ≠ 0`).

11. **Jacobi differential operator eigenvalue (`paper.tex:1342`, Section 5)**:
    - *Compiled text*: Lists $(N_{\alpha,\beta})_n = -n(\beta - \alpha + 1 + n)$ for Jacobi polynomials ($p_2 = 1 - x^2$, $p_1 = (\beta - \alpha) - (\alpha + \beta)x$).
    - *Discrepancy*: The leading coefficient of $p_2(x) P_n'' + (p_2'(x) + p_1(x)) P_n'$ is $-n(n - 1) - (\alpha + \beta + 2)n = -n(\alpha + \beta + 1 + n)$, symmetric in $\alpha$ and $\beta$.
    - *Witness*: `Papers.arxiv_1907_04280.erratum_1342_jacobi_eigenvalue` in [`ErrataExamples.lean`](Papers/arxiv_1907_04280/ErrataExamples.lean) at $\alpha = 1, \beta = 0, n = 1$.
    - *Repair*: Formalized as `-(n : ℝ) * (α + β + 1 + n)` in `Papers.arxiv_1907_04280.jacobi_eigenvalue` and `Papers.arxiv_1907_04280.jacobi_eigenfunction` ([`ClassicalSpectrum.lean`](Papers/arxiv_1907_04280/ClassicalSpectrum.lean)).

12. **Spurious $W_G(y)$ factor in pure Christoffel identity (`paper.tex:1409`, Section 6.2, Proposition 30)**:
    - *Compiled text*: Proposition 30 (*Christoffel transformation and the bilinear form and Gram matrix*) states $\langle P(x), Q(y) W_G(y) \rangle_{\hat{u}} = \langle P(x) W_C(x), Q(y) \rangle_u$.
    - *Discrepancy*: For a pure Christoffel transformation $\hat{u} = W_C u$ ($W_G = 1$), no polynomial factor $W_G(y)$ is defined or present on the left-hand side.
    - *Witness*: `Papers.arxiv_1907_04280.erratum_1409_christoffel_spurious_W_G` in [`ErrataExamples.lean`](Papers/arxiv_1907_04280/ErrataExamples.lean) on the Legendre weight with $W_C = 1, W_G = X, P = Q = 1$ ($0 \ne 2$).
    - *Repair*: Formalized with $W_G = 1$ in `Papers.arxiv_1907_04280.christoffelBilinearForm` and `Papers.arxiv_1907_04280.christoffel_isLinearSpectralTransform` ([`ChristoffelSimple.lean`](Papers/arxiv_1907_04280/ChristoffelSimple.lean)).

13. **Hankel linear spectral transformation Dirac factor (`paper.tex:1475`, Section 6.2, Proposition 34)**:
    - *Compiled text*: Proposition 34 (*Hankel case: linear spectral*) writes $\tilde{\mu}(x) = \frac{W_C(x)\mu(x)}{W_G(x)} + \sum_{i=1}^s \sum_{l=0}^{n_i-1} (-1)^l \frac{\xi_{i,l}}{l!} W_G(x)\delta^{(l)}(x - q_i)$.
    - *Discrepancy*: Because $q_i$ is a root of $W_G$ of multiplicity $n_i > l$, the factor $W_G(x)\delta^{(l)}(x - q_i)$ vanishes identically for every $0 \le l < n_i$, erasing the Dirac terms and disagreeing with the Markov-shift formula at `paper.tex:1490`; multiplying $\check{\mu}$ by $W_C(x)$ gives $W_C(x)\delta^{(l)}(x - q_i)$.
    - *Witness*: `Papers.arxiv_1907_04280.erratum_1475_linearSpectral_dirac_factor` in [`ErrataExamples.lean`](Papers/arxiv_1907_04280/ErrataExamples.lean) (and `hankelLinearSpectral_W_G_dirac_vanishes` in [`GeronimusTransform.lean`](Papers/arxiv_1907_04280/GeronimusTransform.lean)).
    - *Repair*: Formalized with $W_C(x)$ multiplying the Dirac jets in `Papers.arxiv_1907_04280.hankelLinearSpectralMeasureForm` and `Papers.arxiv_1907_04280.hankelLinearSpectralMeasureForm_isLinearSpectral` ([`GeronimusTransform.lean`](Papers/arxiv_1907_04280/GeronimusTransform.lean)).

14. **General Christoffel $\hat{P}_{2,n}(y)$ kernel index (`paper.tex:1644`, Section 6.3, Proposition 38)**:
    - *Compiled text*: Proposition 38 (*General Christoffel formulas*) writes $\boldsymbol{\mathcal{J}}_{K_{n-1}(\cdot, y)}(y)$ in the last row of the bordered quasi-determinant for $(\hat{P}_{2,n}(y))^\top$.
    - *Discrepancy*: The expansion of $\hat{P}_{2,n}$ uses the kernel $K_n(\cdot, y)$ of order $n$ rather than $n - 1$ (which also fails for $n = 0$ and drops the degree-$n$ summand), and has an extraneous trailing evaluation $(y)$ on the jet symbol.
    - *Witness*: `Papers.arxiv_1907_04280.erratum_1644_generalChristoffel_kernel_index` in [`ErrataExamples.lean`](Papers/arxiv_1907_04280/ErrataExamples.lean) on the Legendre weight with $W_C(x) = x + 2$ at $n = 1, y = 1$.
    - *Repair*: Formalized with `jetVec r (cdKernelX d n y)` in `Papers.arxiv_1907_04280.generalChristoffel_formulas` ([`ChristoffelGeneral.lean`](Papers/arxiv_1907_04280/ChristoffelGeneral.lean)).

15. **Simple Geronimus $\check{H}_n$ top-right quasi-determinant entry (`paper.tex:1772`, Section 6.4, Proposition 42)**:
    - *Compiled text*: Proposition 42 writes $H_n$ in the $(1, 2)$ entry of the $2 \times 2$ bordered quasi-determinant for $\check{H}_n$.
    - *Discrepancy*: As shown by the proof at `paper.tex:1781` itself, the top-right entry must be $H_{n-1}$ rather than $H_n$.
    - *Witness*: `Papers.arxiv_1907_04280.erratum_1772_geronimus_normSq_quasiDet` in [`ErrataExamples.lean`](Papers/arxiv_1907_04280/ErrataExamples.lean) on the Legendre measure with $W_G(x) = x + 2$ at $n = 1$.
    - *Repair*: Formalized with `d.H (n - 1)` in `Papers.arxiv_1907_04280.simpleGeronimus_quasiDet_poly₁_H` ([`GeronimusTransform.lean`](Papers/arxiv_1907_04280/GeronimusTransform.lean)).

### Clarified Hypotheses, Indexing & Notational Conventions

- **Nonsingularity guard for finite $LDU$ uniqueness (`paper.tex:235`, Section 2.1)**: `paper.tex:235` states uniqueness of finite $LDU$ decompositions without explicitly repeating the nonsingularity hypothesis $A \in \mathrm{GL}_N$ from `paper.tex:230`. Singular matrices such as $\mathrm{diag}(0, 1)$ admit distinct unit-triangular factorizations ($I \cdot \mathrm{diag}(0, 1) \cdot I = \bigl(\begin{smallmatrix} 1 & 0 \\ 1 & 1 \end{smallmatrix}\bigr) \mathrm{diag}(0, 1) I$). Accordingly, `HasFinLDU` ([`Defs.lean`](Papers/arxiv_1907_04280/Defs.lean)) and `finLDU_unique_aux` ([`FiniteLDU.lean`](Papers/arxiv_1907_04280/FiniteLDU.lean)) explicitly include the regularity guard `∀ i, d i ≠ 0` (matching Proposition 2).
- **Integral-kernel Gram display (`paper.tex:471`, Section 2.3)**: Displays the integral-kernel Gram matrix with `d x` where `paper.tex:447` integrates against `d x d y` (`integralKernelBilinearForm`).
- **Monomial orthogonality index range (`paper.tex:518`, Section 3, Proposition 4)**: Prints $0 \le l < k$ alongside $\delta_{l,k} H_k$; `orthogonality_poly₁_monomial` and `orthogonality_monomial_poly₂` ([`BiorthogonalBasics.lean`](Papers/arxiv_1907_04280/BiorthogonalBasics.lean)) state the full range $l \le k$, capturing both orthogonality for $l < k$ and the squared norm $H_k$ at $l = k$.
- **Quasi-determinant original block-label indexing (`paper.tex:595, 640, 648`, Section 3.1, Proposition 6)**: `paper.tex` indexes iterated Schur complements $\Theta_I(A) = \Theta_{i_1}(\cdots \Theta_{i_m}(A)\cdots)$ by the original block labels of $A$, so $\Theta_2(\Theta_1(A))$ eliminates block label $2$ (which sits in the leading position of $\Theta_1(A)$). Since the positional operator `quasiDet₁` always eliminates the leading block, this corresponds directly to `quasiDet₁ (quasiDet₁ A)` in `quasiDet_heredity_threeBlock` ([`QuasiDetAndSpectral.lean`](Papers/arxiv_1907_04280/QuasiDetAndSpectral.lean)).
- **Gaussian quadrature weight subscript (`paper.tex:1136, 1150`, Section 4.3, Proposition 21)**: Writes $\lambda_{j,l}$ although the weights depend only on $k$ and $l$ (`gaussQuadWeight` in [`HankelQuadrature.lean`](Papers/arxiv_1907_04280/HankelQuadrature.lean)).
- **Simple Geronimus Gram-matrix accent (`paper.tex:1678`, Section 6.4)**: Writes $\hat{G}(\Lambda^\top - a) = G$ for $\check{G}(\Lambda^\top - a) = G$ (`geronimus_gramMatrix_eq` in [`GeronimusTransform.lean`](Papers/arxiv_1907_04280/GeronimusTransform.lean)).
- **Mixed Christoffel–Darboux kernel jet (`paper.tex:1852`, Section 6.4, Proposition 46)**: Writes $\boldsymbol{\mathcal{J}}_{K_{n-1}^{(pc)}}(y)$ for the jet in $x$ of the mixed Christoffel–Darboux kernel `mixedCdKernel` ([`GeronimusGeneral.lean`](Papers/arxiv_1907_04280/GeronimusGeneral.lean)).
- **Per-root basis ordering of $\mathcal{W}$ (`paper.tex:1857`, Section 6.4, Proposition 46)**: `paper.tex` does not fix the per-root ordering of $(\xi)_x$. Under increasing per-root derivative order $(0, \dots, m - 1)$, `geronimusWMatrix` is symmetric (`geronimusWMatrix_transpose`) and block anti-lower-triangular (`geronimusWMatrix_antiLowerTriangular`), whereas reversing rows within each root block (decreasing pole order $m - 1, \dots, 0$) produces the upper-triangular Toeplitz convention referenced at `paper.tex:1857` (`geronimusWMatrix_singleton_revRows_upperTriangular` in [`GeronimusGeneral.lean`](Papers/arxiv_1907_04280/GeronimusGeneral.lean)).
