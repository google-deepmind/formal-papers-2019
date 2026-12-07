# Asymptotic normality, concentration, and coverage of generalized posteriors (`arXiv:1907.09611v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jeffrey W. Miller, *Asymptotic normality, concentration, and coverage of generalized posteriors* (`arXiv:1907.09611v2`), proving all compiled mathematical definitions, assumptions, lemmas, propositions, and theorems under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Asymptotic normality, concentration, and coverage of generalized posteriors*
- **Author(s)**: Jeffrey W. Miller
- **Copyright**: Copyright © 2019–2021 Jeffrey W. Miller (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1907.09611 (`arXiv:1907.09611v2`, `arXiv:1907.09611v2`); `arXiv math.ST` (2019; source TeX dated 2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

Every formalized result is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or unproven conjecture hypotheses. The formalization covers all mathematical items in Sections 2–7 and Appendices 9–14 of `arXiv:1907.09611v2`, built over canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin D)`, `Matrix (Fin D) (Fin D) ℝ`, `TauCeti.coordinateDeriv`, `ProbabilityTheory.expLaplace`/`mvCgf`/`mvTilt`, `ProbabilityTheory.multivariateGaussian`, `TauCeti.Probability.multivariateGaussianPDFReal`, and `MeasureTheory.tvDist`), together with concrete non-degenerate joint witnesses for every theorem family.

Notes on scope and source correspondence:
- **Section 8 (`Previous work`)** is a prose literature survey containing no mathematical theorem statements.
- **Section 5.2 (`Coverage of CL-posteriors under correct specification`)** presents an informal CLT/Taylor discussion alongside the exact algebraic covariance relation (`A_n = J_n` when component scores are uncorrelated) and calibration condition (`H_0 = J_0`); the formal Godambe sensitivity/variability matrices, the equality under uncorrelated scores, the Gaussian sandwich equivalence, the calibrated coverage theorem (`tendsto_coverage_compositePosterior_of_godambe_eq`), and concrete 2D calibrated/uncalibrated Gaussian witnesses are formalized in `CompositeLikelihood.lean`.
- **Source prose note**: A third-derivative prose expression in the proof of `theorem:logreg` (`paper.tex` line 1301) actually writes the fourth derivative of the logistic cumulant function; this discrepancy is documented with a compiling counterexample and sharp repair in [Formalization Notes](#formalization-notes), while `theorem:logreg` itself remains valid as stated.

## Module Map

### Root Export
- [`Papers/arxiv_1907_09611.lean`](Papers/arxiv_1907_09611/): Public barrel module exporting all 21 formalization modules in namespace `Papers.arxiv_1907_09611`.

### Reusable Supporting Library Modules (`PaperLib`)
- `PaperLib.Analysis.Calculus.RegularConvergence`: Equicontinuous convergence on totally bounded sets, basis-projection boundedness, multilinear operator-to-Frobenius norm bridges, derivative sandwich convergence, and regular $C^2$ convergence under uniform third-derivative bounds.
- `PaperLib.Analysis.Convex.UniformConvergence`: Segmentwise convexity (`Convex.SegmentConvexOn`), Rockafellar countable-dense to locally uniform convex convergence, and Pólya–Dini dense-to-uniform monotone/antitone convergence on compact intervals.
- `PaperLib.Probability.Moments.MultivariateCumulant`: Multivariate exponential Laplace transforms (`expLaplace`), cumulant generating functions (`mvCgf`), exponentially tilted laws (`mvTilt`), interior real analyticity, moment/cumulant derivatives up to third order, and identifiability–Hessian positivity equivalences.

### Paper Modules (`Papers/arxiv_1907_09611/`)
1. [`Concentration.lean`](Papers/arxiv_1907_09611/Concentration.lean): Generalized posterior partition integral and measure (`posteriorPartitionLIntegral`, `generalizedPosteriorMeasure`), sublevel concentration (`theorem:f-balls`), metric/equicontinuous/convex concentration (`theorem:concentration`), strict minimum lemma (`lemma:convex-minimum`), and a 2D Gaussian witness.
2. [`Coverage.lean`](Papers/arxiv_1907_09611/Coverage.lean): Indicator convergence (`TendstoIndicator`), inner/outer metric squeeze lemmas (`lemma:squeeze`), convergence of random convex set probabilities (`lemma:convergent-set`), frequentist coverage theorem (`theorem:coverage`), and a 2D Gaussian credible-ball witness.
3. [`CompositeLikelihood.lean`](Papers/arxiv_1907_09611/CompositeLikelihood.lean): Composite likelihood primitives and specializations (i.i.d., pseudolikelihood, restricted likelihood), Lindsay's conditional information inequality (`equation:cl-ineq`), Godambe sensitivity/variability matrices and coverage calibration (`section:cl-coverage`), `proposition:bounded-reduction`, `lemma:uniform-convergence`, `lemma:K-differentiation`, `lemma:K-lemma`, and calibrated/miscalibrated 2D witnesses.
4. [`DerivativeConvergence.lean`](Papers/arxiv_1907_09611/DerivativeConvergence.lean): Coordinate gradient (`coordGradient`), coordinate Hessian (`coordHessian`), Frobenius third-derivative norm (`frobeniusNormThree`), `lemma:equicontinuous-convergence`, `lemma:UBD`, `lemma:smooth-min`, `lemma:basis-bound`, `lemma:derivative-bound`, `lemma:Hessian-bound`, `lemma:derivative-sandwich`, `theorem:regular-convergence`, and `theorem:natural-sufficient`.
5. [`BernsteinVonMises.lean`](Papers/arxiv_1907_09611/BernsteinVonMises.lean): Normalized and rescaled Lebesgue posterior densities (`posteriorDensity`, `rescaledPosteriorDensity`), measure-density and total-variation bridges, `lemma:BVM-implies-concentration`, and `theorem:BVM` (concentration, Laplace approximation, and $L^1$/total-variation asymptotic normality).
6. [`ExponentialFamilies.lean`](Papers/arxiv_1907_09611/ExponentialFamilies.lean): Natural exponential family partition/domain/cumulant/density primitives (`condition:expfam`), pushforward equivalence with `mvTilt`, identifiability transfer, cumulant Hessian positivity, almost sure regularity (`theorem:expfams`), and a 2D Rademacher witness.
7. [`AsymptoticNormality.lean`](Papers/arxiv_1907_09611/AsymptoticNormality.lean): Bundled asymptotics predicate (`AltogetherAsymptotics`), convexity-to-liminf implication (`altogether_liminf_of_convex`), concrete sufficient theorems (`theorem:altogether`: `altogether_of_liminf`, `altogether`, `altogether_of_convex`), exponential-family BvM/Laplace corollary, and planar Rademacher witness.
8. [`GeneralizedLinearModels.lean`](Papers/arxiv_1907_09611/GeneralizedLinearModels.lean): 1D exponential-family bridge for GLMs (`glmCanonicalStat`, `glmDomain`, `glmCumulant`, `glmDensity`, `glmEmpiricalLoss`, `glmPopulationLoss`), Kallenberg strong-law converse, countable-dense Rockafellar SLLN upgrade, and `theorem:GLMs` with its BvM/Laplace corollary.
9. [`RegressionModels.lean`](Papers/arxiv_1907_09611/RegressionModels.lean): Specializations of `theorem:GLMs` to Gaussian linear regression (`theorem:linear-regression`), Bernoulli logistic regression (`theorem:logreg`, plus `logistic_cumulant_third_deriv_eq`, `logistic_cumulant_third_deriv_prose_counterexample`, and `abs_iteratedDeriv_three_logistic_le`), and Poisson log-linear regression (`theorem:poisson`), each with BvM/Laplace corollaries and 2D non-degenerate witnesses.
10. [`Pseudolikelihood.lean`](Papers/arxiv_1907_09611/Pseudolikelihood.lean): 1-parameter exponential-family pseudolikelihood setup (`condition:pseudolik`), strict curvature of $\kappa''$ and directional third-order chain rules, Rockafellar SLLN lifting on open convex sets, `theorem:pseudolik` with BvM/Laplace corollaries, and a planar Rademacher witness.
11. [`LatticeErgodic.lean`](Papers/arxiv_1907_09611/LatticeErgodic.lean): Shift-commuting factor lemma (`lemma:stationary-ergodic`), canonical $\mathbb{Z}^m$ shift actions, $\ell^\infty$ cube shell ratio bounds, the $R$-monotone $L^2$ lattice strong law of large numbers, nearest-neighbor SLLNs (`theorem:grf-ergodic`, `theorem:ising-ergodic`), and a stationary ergodic $\mathbb{Z}^1$ Rademacher lattice witness.
12. [`SpinPseudolikelihood.lean`](Papers/arxiv_1907_09611/SpinPseudolikelihood.lean): Shared $\{-1, 1\}$ spin exponential family (`spinBaseMeasure`, $\kappa(\eta) = \log(e^\eta + e^{-\eta})$), global derivative bounds (`|\kappa'| \le 1`, `0 < \kappa'' \le 1`, `|\kappa'''| \le 2`), dominated first- and second-order parametric differentiation under `∫ ∂P`, and shared prior/$\mathbb{Z}^1$ Rademacher witness helpers.
13. [`GaussianMarkovRandomField.lean`](Papers/arxiv_1907_09611/GaussianMarkovRandomField.lean): GMRF conditional density identification (`\mathcal{N}(\theta^\top \varphi_i(y), \gamma^{-1})`), regular-graph GMRF theorem (`theorem:grf`), ergodic lattice GMRF theorem (`theorem:grf-ergodic`), BvM/Laplace corollaries, and a $\mathbb{Z}^1$ Rademacher witness.
14. [`BoltzmannMachine.lean`](Papers/arxiv_1907_09611/BoltzmannMachine.lean): Parameter packing (`boltzmannDim`, `boltzmannParamEquiv`, `boltzmannTheta`), neighborhood features (`boltzmannFeature`), Gibbs conditional factorization (`equation:boltzmann`: `boltzmann_condProb_eq`), `theorem:boltzmann` with BvM/Laplace corollary, and a 2-node Rademacher witness.
15. [`IsingModel.lean`](Papers/arxiv_1907_09611/IsingModel.lean): Ising covariate map `(1, ∑_{j ∈ N_i} Y_j)`, conditional spin density identity, uniform $2m$ third-derivative bounds, `theorem:ising`, `theorem:ising-ergodic` with BvM/Laplace corollaries, and a $\mathbb{Z}^1$ Rademacher witness.
16. [`CoxRiskSet.lean`](Papers/arxiv_1907_09611/CoxRiskSet.lean): Cox proportional hazards partial likelihood (`coxPartialLikelihood`), normalized empirical/population risk functionals (`coxEmpiricalLogRisk`, `coxNormalizedLoss`, `coxPopulationLogRisk`, `coxPopulationLoss`), smoothness, global convexity, and the $8 m^3$ uniform third-derivative bound.
17. [`CoxRiskTail.lean`](Papers/arxiv_1907_09611/CoxRiskTail.lean): Survival c.d.f. atomlessness and tail identities, $-\log(1 - F(Y))$ integrability, population log-risk bounds and compact-interval continuity, deterministic rank-sum tail bound (`equation:cox-third`), and a.s. pairwise distinctness of i.i.d. survival times.
18. [`CoxPointwise.lean`](Papers/arxiv_1907_09611/CoxPointwise.lean): Weighted population log-risk integrability, uniform risk-set convergence on $[0, c]$ with $F(c) < 1$, and `lemma:cox-pointwise` (`coxEmpiricalAvgRisk_ae_tendsto`).
19. [`CoxHessian.lean`](Papers/arxiv_1907_09611/CoxHessian.lean): Survival-tilted risk measure (`coxRiskMeasure`), absolute continuity under positive conditional survival (`map_absolutelyContinuous_coxRiskMeasure_of_kernel`, `exists_kernel_pos_of_ae_condDistrib_pos`), uniform derivative bounds and dominated differentiation of `coxPopulationLoss`, and `lemma:cox-posdef` (`posDef_coordHessian_coxPopulationLoss` and `_of_ae`).
20. [`CoxPartialLikelihood.lean`](Papers/arxiv_1907_09611/CoxPartialLikelihood.lean): Main Cox partial likelihood theorem (`theorem:cox`: `cox_satisfies_altogether` and `_of_ae`), BvM/Laplace/concentration corollary (`cox_bvm_laplace_and_concentration` and `_of_ae`), a 2D discrete Rademacher covariates + unit exponential survival + fair Bernoulli censoring witness (`cox_rademacherExponential_witness`), and a 1D continuous atomless `Uniform([0, 1])` + unit exponential survival + fair Bernoulli censoring witness (`cox_uniformExponential_witness`).
21. [`MedianPosterior.lean`](Papers/arxiv_1907_09611/MedianPosterior.lean): Median-based generalized posterior loss (`medianLoss`, `medianLossVec`), Section 7.6 location theorem (`median_satisfies_altogether`, `median_bvm_laplace_and_concentration`, `median_satisfies_altogether_real`), and a logistic c.d.f. joint witness (`medianPosterior_logistic_witness`).

## Theorem Inventory

| Source reference (`arXiv:1907.09611v2`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| `condition:concentration`, `theorem:f-balls` | `posteriorPartitionLIntegral`, `generalizedPosteriorMeasure`, `tendsto_generalizedPosteriorMeasure_sublevel` | `Concentration` |
| `theorem:concentration` | `tendsto_generalizedPosteriorMeasure_ball_of_continuousAt`, `..._equicontinuousOn_compact`, `..._compactSpace`, `..._segmentConvexOn` | `Concentration` |
| `lemma:convex-minimum` | `strictMin_of_segmentConvexOn_tendsto`, `strictMin_of_segmentConvexOn_tendsto_of_posDef`, `liminf_iInf_compl_ball_gt_of_segmentConvexOn_tendsto` | `Concentration` |
| `lemma:BVM-implies-concentration` | `tendsto_concentration_of_rescaled_density_l1` | `BernsteinVonMises` |
| `theorem:BVM` | `posteriorDensity`, `rescaledPosteriorDensity`, `bvm_and_laplace_of_quadratic_expansion` | `BernsteinVonMises` |
| `theorem:altogether` | `AltogetherAsymptotics`, `altogether_liminf_of_convex`, `altogether_of_liminf`, `altogether`, `altogether_of_convex` | `AsymptoticNormality` |
| `theorem:natural-sufficient`, `theorem:regular-convergence` | `quadratic_expansion_of_contDiffOn_three`, `regular_convergence_coord_of_contDiffOn_three` | `DerivativeConvergence` |
| `lemma:UBD`, `lemma:smooth-min`, `lemma:basis-bound` | `equiLipschitzOn_iteratedFDeriv_of_contDiffOn`, `coordGradient_eq_zero_of_isMinOn_open`, `isBounded_of_basis_inner_bounded` | `DerivativeConvergence` |
| `lemma:derivative-bound`, `lemma:Hessian-bound`, `lemma:derivative-sandwich`, `lemma:equicontinuous-convergence` | `pointwiseBounded_coordGradient_of_frobeniusNormHessian_bounded`, `pointwiseBounded_coordHessian_of_frobeniusNormThree_bounded`, `differentiableOn_and_tendstoUniformlyOn_coordGradient`, `tendstoUniformlyOn_of_equicontinuous_totallyBounded` | `DerivativeConvergence` |
| `theorem:coverage`, `lemma:convergent-set`, `lemma:squeeze` | `tendsto_coverage_generalizedPosterior`, `tendsto_measureReal_mem_of_tendstoInDistribution_of_tendstoIndicator`, `convex_squeeze_of_tendstoIndicator` | `Coverage` |
| §5 Examples & `equation:cl-ineq`, §5.2 Godambe calibration | `compositeLikelihood_iid`, `compositeLikelihood_pseudolikelihood`, `compositeLikelihood_restricted`, `compositePopulationRisk_le_of_conditional_density`, `godambeVariabilityMatrix_eq_sensitivityMatrix_of_uncorrelated`, `tendsto_coverage_compositePosterior_of_godambe_eq` | `CompositeLikelihood` |
| `proposition:bounded-reduction`, `lemma:uniform-convergence`, `lemma:K-differentiation`, `lemma:K-lemma` | `uniformlyBounded_coordinateDeriv_three_of_parametric_compact`, `tendsto_sSup_abs_sub_Icc_of_antitoneOn_dense`, `contDiffOn_and_coordinateDeriv_expLaplace`, `convex_and_coordinateDeriv_mvCgf` | `CompositeLikelihood` |
| `condition:expfam`, `theorem:expfams` | `expFamilyDomain`, `expFamilyCumulant`, `expFamilyMeasure`, `expFamily_satisfies_altogether`, `expFamily_bvm_laplace_and_concentration` | `ExponentialFamilies`, `AsymptoticNormality` |
| `theorem:GLMs` | `glm_satisfies_altogether`, `glm_bvm_laplace_and_concentration` | `GeneralizedLinearModels` |
| `theorem:linear-regression`, `theorem:logreg`, `theorem:poisson` | `linearRegression_satisfies_altogether`, `logisticRegression_satisfies_altogether`, `poissonRegression_satisfies_altogether` (+ `_bvm_laplace_and_concentration`, `_witness`) | `RegressionModels` |
| `condition:pseudolik`, `theorem:pseudolik` | `pseudolikDomain`, `pseudolikMeasure`, `pseudolikSeq_satisfies_altogether`, `pseudolik_satisfies_altogether` (+ BvM corollaries & witness) | `Pseudolikelihood` |
| `lemma:stationary-ergodic`, `theorem:grf`, `theorem:grf-ergodic` | `measurePreserving_and_ergodic_comp_commute`, `grf_ergodic_slln`, `grf_satisfies_altogether`, `grf_ergodic_satisfies_altogether`, `grf_rademacher_witness` | `LatticeErgodic`, `GaussianMarkovRandomField` |
| `equation:boltzmann`, `theorem:boltzmann` | `boltzmann_condProb_eq`, `boltzmann_satisfies_altogether`, `boltzmann_bvm_laplace_and_concentration`, `boltzmann_rademacher_witness` | `BoltzmannMachine` |
| `theorem:ising`, `theorem:ising-ergodic` | `ising_ergodic_slln_of_spins`, `ising_satisfies_altogether`, `ising_ergodic_satisfies_altogether`, `ising_rademacher_witness` | `LatticeErgodic`, `IsingModel` |
| `lemma:cox-pointwise`, `lemma:cox-posdef`, `theorem:cox` | `coxEmpiricalAvgRisk_ae_tendsto`, `posDef_coordHessian_coxPopulationLoss` (`_of_ae`), `cox_satisfies_altogether` (`_of_ae`), `cox_bvm_laplace_and_concentration` (`_of_ae`), `cox_rademacherExponential_witness`, `cox_uniformExponential_witness` | `CoxPointwise`, `CoxHessian`, `CoxPartialLikelihood` |
| `section:median` theorem | `median_satisfies_altogether`, `median_bvm_laplace_and_concentration`, `median_satisfies_altogether_real`, `medianPosterior_logistic_witness` | `MedianPosterior` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_1907_09611'
lake exe axioms --module 'Papers.arxiv_1907_09611'
```

## Formalization Notes

Reference source: Jeffrey W. Miller, *Asymptotic normality, concentration, and coverage of generalized posteriors*, `arXiv:1907.09611v2` (`paper.tex`).

1. **Third-derivative identity in the proof of Logistic Regression (`theorem:logreg`, `paper.tex` line 1301)**

   - **Source text (`arXiv:1907.09611v2`, `paper.tex` line 1301)**: In the proof of `theorem:logreg` ($\kappa(\eta) = \log(1 + e^\eta)$, $\sigma(\eta) = (1 + e^{-\eta})^{-1}$), the text justifies $|\kappa'''(\eta)| \le 3$ by writing:
     $$\kappa''' = \sigma(1 - \sigma)(1 - 2\sigma)^2 - 2\sigma^2(1 - \sigma)^2.$$
   - **Discrepancy**: Because $\kappa'(\eta) = \sigma(\eta)$ and $\kappa''(\eta) = \sigma(\eta)(1 - \sigma(\eta))$, differentiating once more gives
     $$\kappa'''(\eta) = \sigma(\eta)(1 - \sigma(\eta))(1 - 2\sigma(\eta)).$$
     The expression written in the proof is the fourth derivative $\kappa^{(4)}(\eta)$ rather than $\kappa'''(\eta)$.
   - **Formalized counterexample**: [`Papers.arxiv_1907_09611.logistic_cumulant_third_deriv_prose_counterexample`](Papers/arxiv_1907_09611/RegressionModels.lean) proves at $\eta = 0$ (where $\sigma(0) = 1/2$) that `iteratedDeriv 3 (glmCumulant logisticBaseMeasure logisticStat) 0 = 0`, whereas the prose expression evaluates to $-1/8$.
   - **Formalized repair and impact**: [`logistic_cumulant_third_deriv_eq`](Papers/arxiv_1907_09611/RegressionModels.lean) establishes the exact third derivative $\kappa'''(\eta) = \sigma(\eta)(1 - \sigma(\eta))(1 - 2\sigma(\eta))$, and [`abs_iteratedDeriv_three_logistic_le`](Papers/arxiv_1907_09611/RegressionModels.lean) proves $|\kappa'''(\eta)| \le 3$ (indeed $\le 1$) for all $\eta \in \mathbb{R}$ since $0 < \sigma(\eta) < 1$. Accordingly, the statement of `theorem:logreg` ([`logisticRegression_satisfies_altogether`](Papers/arxiv_1907_09611/RegressionModels.lean)) holds unconditionally as stated.
