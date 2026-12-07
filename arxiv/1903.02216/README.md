# Normal Approximation for the Squared-Length of Total Spin (`arXiv:1903.02216`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Lê Văn Thành and Nguyen Ngoc Tu, *"Error bounds in normal
approximation for the squared-length of total spin in the mean field classical $N$-vector
models"*, *Electronic Communications in Probability* **24** (2019), no. 16, 1–12
(`arXiv:1903.02216`, DOI `10.1214/19-ECP218`).

## Source & Attribution

- **Title**: *Error bounds in normal approximation for the squared-length of total spin in the mean field classical $N$-vector models*
- **Author(s)**: Lê Vǎn Thành, Nguyen Ngoc Tu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1903.02216 (`arXiv:1903.02216v2`); DOI: https://doi.org/10.1214/19-ECP218; Electronic Communications in Probability, 24 (2019), no. 16, 1–12
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results, definitions, lemmas, propositions, and corollaries in `main.tex` are formalized unconditionally in `namespace Papers.arxiv_1903_02216` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Theorem 1.1**: For every dimension $N \ge 2$ and supercritical inverse temperature $\beta > N$, there exists $C = C(N, \beta) > 0$ such that for every system size $n \ge 1$, the normalized squared-length fluctuation $W_n / B$ satisfies both the $1$-Wasserstein bound and the Kolmogorov–Smirnov bound:
  $$d_{\mathrm{W}}\!\left(\mathcal{L}(W_n / B), \mathcal{N}(0, 1)\right) \le C n^{-1/2}, \qquad d_{\mathrm{K}}\!\left(\mathcal{L}(W_n / B), \mathcal{N}(0, 1)\right) \le C n^{-1/2}.$$
- **Proposition 1.2**: Stein's method $1$-Wasserstein bound for exchangeable pairs with approximate linear regression (Eichelsbacher–Löwe / Chen–Goldstein–Shao), formalized in `PaperLib.Probability.SteinMethod.ExchangeablePair.ApproxLinearBound` and specialized in `MainResult.lean`.
- **Proposition 1.3 & Corollary 1.4**: Shao–Zhang Kolmogorov–Smirnov normal approximation bound for exchangeable pairs with a symmetric dominating increment and its uniform bounded-increment corollary, formalized in `PaperLib.Probability.SteinMethod.ExchangeablePair.KolmogorovBound` and specialized in `MainResult.lean`.
- **Proposition 2.1**: Uniform increment bound, uniform $L^2$/$L^1$ bounds, approximate linear regression with $O(n^{-1/2})$ remainder, and $O(n^{-1/2})$ conditional quadratic variation concentration for the single-site Glauber exchangeable pair $(W_n, W_n')$.
- **Appendix Lemmas A.1, A.2, and A.3**: $O(n^{-1})$ mean-square magnetization concentration around the unique positive root $b$ of $x - \beta f(x) = 0$, derivative bounds for $f(x) = I_{N/2}(x)/I_{N/2-1}(x)$, and exact conditional von Mises–Fisher second moments.

## Module Map

| Module | Source Correspondence | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_1903_02216.lean` | Umbrella export | Imports all paper modules |
| `Papers/arxiv_1903_02216/VonMisesFisher.lean` | Section 1 & Appendix A | `VecN`, `SpherePoint`, `sphereUniformMeasure`, `vmfMeasure`, `vmf_axial_first_moment`, `vmf_axial_second_moment`, `integral_vmfMeasure_inner_self_sq` |
| `Papers/arxiv_1903_02216/SpinModel.lean` | Section 1 (–) | `SpinConfig`, `hamiltonian`, `gibbsMeasure`, `besselRatio`, `spontaneousMag`, `scaledSpinSqFluct`, `asymptoticVariance`, `gibbsStepMeasure`, `gibbs_step_exchangeablePair` |
| `Papers/arxiv_1903_02216/Concentration.lean` | Appendix A | `besselRatio_deriv_bounds`, `besselRatio_div_deriv_bounds`, `twoSiteConditionalSecondMoment_eq`, `twoSite_gibbs_exchange_bound` |
| `Papers/arxiv_1903_02216/FreeEnergyPotential.lean` | Appendix A | `freeEnergyPotential`, `freeEnergyPotential_quad_bounds`, `gibbs_gaussian_radial_integral` |
| `Papers/arxiv_1903_02216/MagnetizationConcentration.lean` | Appendix A, Lemma A.1 | `expectation_sq_sub_spontaneousMag_le` |
| `Papers/arxiv_1903_02216/ExchangeableBounds.lean` | Section 2, Proposition 2.1 (i)–(ii) | `abs_scaledSpinSqFluctLift_sub_step_le`, `expectation_scaledSpinSqFluct_sq_le`, `condExp_scaledSpinSqFluctLift_sub_step`, `expectation_abs_fluctRemainder_le`, `isApproxLinearSteinPair_scaledSpinSqFluct` |
| `Papers/arxiv_1903_02216/TwoSiteQuadraticBound.lean` | Section 2 (–) | `remTermR4`, `expectation_sq_remTermR4_le`, `expectation_abs_remTermR4_le` |
| `Papers/arxiv_1903_02216/QuadraticVariation.lean` | Section 2, Proposition 2.1 (iii) | `condSqBase`, `condExp_scaledSpinSqFluctLift_sub_step_sq`, `expectation_abs_condExp_sq_sub_asymptoticVariance_le` |
| `Papers/arxiv_1903_02216/MainResult.lean` | Section 1, Theorem 1.1, Props. 1.2–1.3, Cor. 1.4 | `approxLinearStein_wassersteinEDist_bound`, `shaoZhang_kolmogorov_bound`, `bounded_increment_kolmogorov_bound`, `wassersteinEDist_scaledSpinSqFluct_div_le`, `kolmogorovSmirnovDist_scaledSpinSqFluct_div_le` |
