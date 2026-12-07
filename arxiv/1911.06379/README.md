# Formalization of arXiv:1911.06379v1 — *Solving Inverse Problems by Joint Posterior Maximization with a VAE Prior*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following discrepancies in `main.tex` (`body.tex` and
`newdemo.tex`, `arXiv:1911.06379v1`) were identified during formalization, proved via explicit
counterexamples where applicable, and repaired in `Papers/arxiv_1911_06379/`:

1. **Omitted zero-preservation hypothesis $\rho(0) = 0$ in Appendix A, Property 1 (`lipschitz-nn`, `newdemo.tex:46-50`, `arXiv:1911.06379v1`)**:
   - *Issue*: Property 1 (`lipschitz-nn`) claims that any finite-depth feedforward neural network
     $f_\theta$ built from linear operators and $L$-Lipschitz activations ($0 < L < \infty$) satisfies
     $\|f_\theta(u)\|_2 \le C_\theta \|u\|_2$ for all $u$. Without $\rho(0) = 0$, the
     $1$-Lipschitz affine activation $\rho(t) = t + 1$ produces a $1$-layer network with
     $\|f_\theta(0)\|_2 = 1 > C \cdot \|0\|_2$ for every $C \in \mathbb{R}$.
   - *Formal witness & repair*: Proved in `Papers.arxiv_1911_06379.property1_counterexample_without_map_zero`.
     The amended theorem `Papers.arxiv_1911_06379.MultilayerNetwork.exists_norm_eval_le` includes
     the explicit hypothesis `hρ0 : ρ 0 = 0`, which holds for both `Real.relu` and `eluOne`
     (`exists_norm_eval_le_relu`, `exists_norm_eval_le_eluOne`).

2. **Non-negativity of $H_\theta$ and omitted determinant growth hypothesis in Appendix A, Lemma 3 (`coercivity`, `newdemo.tex:86-98`, `arXiv:1911.06379v1`)**:
   - *Non-negativity issue (`newdemo.tex:92`)*: The proof of Lemma 3 asserts that all three terms
     of $J_1(x, z)$ are non-negative. However, $H_\theta(x, z)$ can be strictly negative whenever
     $\det \Sigma_\theta(z) < (2\pi)^{-n}$.
   - *Formal witness (`newdemo.tex:92`)*: `Papers.arxiv_1911_06379.coupling_neg_witness`
     exhibits an isotropic Gaussian decoder on $\mathbb{R}^1$ with $\gamma = (4\pi)^{-1}$ satisfying
     $H_\theta(0, 0) = \frac{1}{2}\log(1/2) < 0$.
   - *Omitted growth-condition issue (`newdemo.tex:86-98`)*: Lemma 3 argues coercivity of $J_1$
     solely from boundedness of $\mu_\theta(z_k)$ and $\Sigma_\theta(z_k)$ on bounded $z_k$-sets,
     without requiring a lower growth condition on $\det \Sigma_\theta(z)$. Without the sharp
     growth condition $\log \det \Sigma_\theta(z) + \|z\|^2 \to +\infty$, choosing
     $\Sigma_\theta^{1/2}(z) = \exp(-\|z\|^2) I_1$ (`μ_θ = 0`, `‖Σ_θ^{1/2}(z)‖ ≤ 1`, and pointwise
     $\det \Sigma_\theta(z) > 0$) yields an honest `GaussianDecoder 1 1` with
     $J_1(0, z) = F_{\mathrm{data}}(0, y) + \frac{1}{2}\log(2\pi) - \frac{1}{2}\|z\|^2 \to -\infty$
     as $\|z\| \to \infty$, so sublevel sets are unbounded and $J_1$ is not coercive even for
     non-degenerate $A \ne 0$.
   - *Formal witness & sharp repair*: Proved in
     `Papers.arxiv_1911_06379.lemma3_counterexample_gaussianDecoder` and
     `Papers.arxiv_1911_06379.lemma3_counterexample_without_detLowerBound`. Rather than baking a
     stronger uniform determinant lower bound into `GaussianDecoder`,
     `isBounded_sublevel_jpmapEnergy1`, `isCompact_sublevel_jpmapEnergy1`,
     `tendsto_jpmapEnergy1_cocompact_atTop` (and Propositions 1–2) take the minimal growth
     hypothesis `hcoerc : Tendsto (fun z ↦ Real.log (dec.covDet z) + ‖z‖ ^ 2) (cocompact _) atTop`.
     `tendsto_jpmapEnergy1_cocompact_atTop_iff_of_zero_model` proves this condition is both
     sufficient and necessary (when $A = 0$ and $y = 0$), while
     `tendsto_log_covDet_add_norm_sq_of_detLowerBound` and
     `tendsto_log_covDet_add_norm_sq_isotropic` verify it from any uniform lower bound
     `0 < d ≤ det Σ_θ(z)` (in particular `d = γ^n` for Section 3.1's `isotropicGaussianDecoder`).

3. **Swapped equation comments and initial iterate indexing in Algorithm 1 (`alg:JPMAPexact`, `body.tex:155, 159-160, 170-172`, `arXiv:1911.06379v1`)**:
   - *Issue*: Line 159 (`z_{n+1} := argmin_z J_2(x_n, z)`) cites Equation (8) (`eq:xmin`), whereas
     line 160 (`x_{n+1} := argmin_x J_1(x, z_{n+1})`) cites Equation (14) (`eq:zmin`); the two
     equation labels are swapped. Furthermore, line 155 requires only `x₀` as input while
     Proposition 1 (`body.tex:170-172`) references `(x_n, z_n)`.
   - *Formal treatment*: Both `jpmapExactSeq` (parameterized by `(x₀, z₀)`) and `jpmapExactSeqInit`
     (depending only on `x₀`, starting at `(x₀, zMin enc x₀)`) are formalized, and
     `Papers.arxiv_1911_06379.jpmapExactSeq_succ_eq_init` proves that for all `t + 1 ≥ 1` the
     trajectory of Algorithm 1 is independent of `z₀`.

4. **Dropped Gaussian latent normalization constant $\frac{k}{2}\log(2\pi)$ (`body.tex:88, 116`, `arXiv:1911.06379v1`)**:
   - *Issue*: Passing from $-\log(p_\theta(x \mid z)\,p_Z(z))$ to $J_1(x, z) = F_{\mathrm{data}}(x, y)
     + H_\theta(x, z) + \frac{1}{2}\|z\|^2$ silently drops the constant $\frac{k}{2}\log(2\pi)$
     from $-\log p_Z(z) = \frac{1}{2}\|z\|^2 + \frac{k}{2}\log(2\pi)$, while keeping
     $\frac{n}{2}\log(2\pi)$ in $H_\theta$ and $\frac{k}{2}\log(2\pi)$ in $K_\phi$.
   - *Formal treatment*: `Papers.arxiv_1911_06379.exp_neg_jpmapEnergy1_eq_density_prod` tracks
     the explicit $(2\pi)^{k/2}$ normalization factor when bridging $\exp(-J_1(x, z))$ to
     `TauCeti.Probability.multivariateGaussianPDFReal`.

5. **Minor terminological and cross-reference notes (`body.tex:278-284, 409`, `newdemo.tex:79, 81`, `arXiv:1911.06379v1`)**:
   - Section 3.1 (`body.tex:278-284`) calls networks with 4 layer widths
     (`784 → 500 → 500 → (12 + 12)` and `12 → 500 → 500 → 784`) "4 fully connected layers";
     they consist of 3 affine linear transitions (`numLayers = 3` in
     `Papers.arxiv_1911_06379.mkThreeTransitionNetwork`).
   - `newdemo.tex:79` writes "$J_1$ is continuous" in the proof of Lemma 2 (`z-convexity`) for
     $J_2$, and `newdemo.tex:81` mentions ReLU CNNs from an earlier draft rather than the Section 3.1
     ELU fully connected architecture.
   - `body.tex:409` cites Lemma 2 (`z-convexity`) where Assumption 1 (`exact-approximation`) is
     intended.

## Source & Attribution

- **Title**: *Solving Inverse Problems by Joint Posterior Maximization with a VAE Prior*
- **Authors**: Mario González, Andrés Almansa, Mauricio Delbracio, Pablo Musé, Pauline Tan
- **Copyright**: Copyright © 2019 Mario González, Andrés Almansa, Mauricio Delbracio, Pablo Musé, and Pauline Tan (retained under CC BY 4.0; no explicit copyright notice was supplied in the source `.tex` files)
- **Source**: [`https://arxiv.org/abs/1911.06379`](https://arxiv.org/abs/1911.06379) (`arXiv:1911.06379v1`, `stat.ML` / `cs.CV` / `cs.LG` / `eess.IV` / `math.OC`, submitted 2019-11-14; compiled source `main.tex` including `body.tex` and `newdemo.tex`, with `latest_version = v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — canonical URL [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/) and legalcode [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided "as is" without warranties or representations of any kind (see Section 5 of CC BY 4.0, [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (the modules under `Papers/arxiv_1911_06379/`), together with `README.md`, is an AI-generated formalization adapted from the source preprint by translating and formalizing its mathematical definitions, theorem statements, and proofs in Lean 4.
- **Non-Endorsement Notice**: No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Scope & Verification

- **Formalization basis**: Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero custom axioms, and zero external-pillar axioms.
- **Library dependencies**:
  - `Mathlib`: `EuclideanSpace ℝ (Fin d)`, `ContinuousLinearMap`, `ContinuousLinearEquiv`, Fréchet derivatives (`fderiv ℝ`), `ContDiff ℝ 1`, `ConvexOn`, `StrictConvexOn`, `LipschitzWith`, compactness, and connectedness.
  - `TauCeti`: `TauCeti.Analysis.Matrix.EuclideanLin` (`Matrix.toEuclideanCLM`) and `TauCeti.Probability.Distributions.Gaussian.Density` (`TauCeti.Probability.multivariateGaussianPDFReal`).
  - `PaperLib`:
    - `PaperLib.Analysis.Approximation.BarronRidge` (`Real.relu`) and `PaperLib.Analysis.Approximation.ActivationLipschitz` (`Real.elu`, `EuclideanSpace.compMap`),
    - `PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares` (`Matrix.tikhonovObjective`, `Matrix.tikhonovMatrix`, `Matrix.isLeast_tikhonovObjective`),
    - `PaperLib.Optimization.FirstOrder.AlternatingMinimization.AlternateConvexSearch` (building on `PaperLib.Optimization.TrustRegion.ClusterSet` and `PaperLib.Optimization.AlternatingMinimization.Basic` for `Optimization.clusterSet`, `Optimization.IsTwoBlockAltMinSeq`, Gorski–Pfeuffer–Klamroth Theorem 4.9 / Corollary 4.10, Ostrowski cluster-point connectedness, and non-biconvex ACS stationarity).
- **Namespace**: All declarations in `Papers/arxiv_1911_06379/` live inside `namespace Papers.arxiv_1911_06379` (no umbrella module).
- **Scope notes**:
  - Formalizes every compiled mathematical definition, equation, assumption, algorithm, property, lemma, proposition, and theorem in Sections 1–3 and Appendix A of `arXiv:1911.06379v1` (`main.tex`, `body.tex`, `newdemo.tex`).
  - Theorem 1 (`thm:Gorski2007`, citing Theorem 4.9 and Corollary 4.10 of Gorski, Pfeuffer, and Klamroth 2007 on Alternate Convex Search) is proved from first principles under standard Lean axioms in `PaperLib.Optimization.FirstOrder.AlternatingMinimization.AlternateConvexSearch` and recalled 1-to-1 in `Convergence.lean` both at weak Part 1–2 continuity hypotheses (`gorski_acs_part1_thm1`, `gorski_acs_part2_thm1`, `gorski_acs_xz_part1_thm1`, `gorski_acs_xz_part2_thm1`) and in the combined Part 1–3 form (`gorski_acs_convergence_xz_thm1`, `gorski_acs_convergence_thm1`).
  - Section 3's mathematical architectures and formulas — the ELU encoder and decoder architectures (`784 → 500 → 500 → 24` and `12 → 500 → 500 → 784`), the isotropic Gaussian decoder covariance $\Sigma_\theta(z) = \gamma I$, the diagonal Gaussian encoder covariance $\Sigma_\phi(x)$, and the regularized pseudo-inverse initialization $x_0 = A^\dagger y = (A^T A + \varepsilon I)^{-1} A^T y$ — are formalized and instantiated on the MNIST inverse-problem dimensions ($n = 784$, $m = 100$, $k = 12$, $\sigma = 2/255$, $n_{\min} = 5$), alongside a concrete non-degenerate coupled linear Bayes-exact Gaussian VAE witness with $A \ne 0$ and $y \ne 0$. Empirical TensorFlow/Adam training runs, runtime plots, and visual MNIST reconstructions in Section 3 are experimental illustrations rather than formal theorems.
  - Source discrepancies in the preprint (omitted $\rho(0)=0$ in Property 1, non-negativity remark on $H_\theta$ and omitted latent determinant growth condition in Lemma 3, swapped equation tags and single-input $x_0$ indexing in Algorithm 1, dropped $\frac{k}{2}\log(2\pi)$ latent normalization constant, and 3-transition phrasing in Section 3.1) are witnessed by formal counterexamples under standard Lean axioms, repaired in the theorem signatures, and documented in `## Formalization Notes`.

## Mathematical Overview

1. **Multilayer neural networks and Lipschitz activations (`NeuralNetworks.lean`)**:
   - Reuses `Real.relu`, `Real.elu`, and `EuclideanSpace.compMap` from `PaperLib`, defines `eluOne := Real.elu 1`, proves $1$-Lipschitz continuity and zero-preservation for `Real.relu` and `eluOne`, proves non-differentiability of `Real.relu` at $0$ (`not_differentiableAt_relu_zero`) and $C^1$ differentiability of `eluOne` (`contDiff_eluOne`).
   - Defines finite-depth feedforward networks (`MultilayerNetwork ρ d₁ d₂`), proves Property 1 (`lipschitz-nn`, `MultilayerNetwork.exists_norm_eval_le`, `MultilayerNetwork.exists_norm_eval_le_eluOne`, `MultilayerNetwork.exists_norm_eval_le_relu`), boundedness on bounded sets, and $C^1$ smoothness (`MultilayerNetwork.contDiff_eval`), together with the Property 1 counterexample (`property1_counterexample_without_map_zero`) and Section 3.1 MNIST networks (`mkThreeTransitionNetwork`, `mnistEncoderNetwork`, `mnistMeanEncoderNetwork`, `mnistDecoderNetwork`).
2. **Linear inverse problems and Tikhonov initialization (`InverseModel.lean`)**:
   - Formalizes `LinearDegradationModel`, quadratic data fidelity `dataFidelity`, MAP objective `mapObjective`, latent CSGM objective `boraLatentObjective`, Bayes identity `prior_eq_mul_div_posterior`, and Section 3.3 regularized pseudo-inverse `regPseudoInverse` bridged to `Matrix.tikhonovMatrix` and `Matrix.tikhonovObjective`.
3. **Gaussian VAE densities and objectives $J_1, J_2$ (`Defs.lean`)**:
   - Formalizes `GaussianDecoder`, `isotropicGaussianDecoder`, `GaussianEncoder`, `diagonalGaussianEncoder`, positive-definite covariance matrices (`covMatrix_posDef`), coupling terms $H_\theta$ and $K_\phi$ bridged to `TauCeti.Probability.multivariateGaussianPDFReal`, exact and approximate energies `jpmapEnergy1` and `jpmapEnergy2`, and the exactness equivalence `jpmapEnergy1_eq_jpmapEnergy2_iff`.
4. **Closed-form minimizers and Lemmas 1–2 (`GaussianVAE.lean`)**:
   - Formalizes `xStepOperator`, `xMin`, and `zMin`, exact quadratic completion identities, first-order stationarity (`fderiv_jpmapEnergy1_fst_eq_zero_iff`), Lemma 1 (`x-convexity`: continuity of $J_1$, strict convexity and convexity in $x$, continuity of $x_{\min}$, and $C^1$ regularity of $J_1$), and Lemma 2 (`z-convexity`: continuity of $J_2$, strict convexity and convexity in $z$, and continuity of $z_{\min}$).
5. **Coercivity, compact sublevel sets, and Lemma 3 disproofs (`Coercivity.lean`)**:
   - Proves lower bounds on $H_\theta$ (`decoder_coupling_ge_add_sq`, `decoder_coupling_ge`), sufficient isotropic/determinant lower-bound criteria (`tendsto_log_covDet_add_norm_sq_of_detLowerBound`, `tendsto_log_covDet_add_norm_sq_isotropic`), boundedness (`isBounded_sublevel_jpmapEnergy1`) and compactness (`isCompact_sublevel_jpmapEnergy1`) of all sublevel sets of $J_1$, and coercivity `tendsto_jpmapEnergy1_cocompact_atTop` together with necessity (`tendsto_jpmapEnergy1_cocompact_atTop_iff_of_zero_model`) (Lemma 3, `coercivity`), along with counterexamples `coupling_neg_witness` (`newdemo.tex:92`), `lemma3_counterexample_gaussianDecoder`, and `lemma3_counterexample_without_detLowerBound`.
6. **JPMAP Algorithms 1–3, Assumptions 1–2, and Lemma 4 (`Algorithms.lean`)**:
   - Formalizes product-space energies `jpmapEnergy1Prod` and `jpmapEnergy2Prod`, Assumption 1 (`ExactApproximation`, `exact-approximation`), Algorithm 1 (`jpmapExactStep`, `jpmapExactSeq`, `jpmapExactSeqInit`, `alg:JPMAPexact`, plus `jpmapExactSeq_succ_eq_init`), candidate selectors (`argminTwo`, `argminThree`), Algorithm 2 (`jpmapApproxSeq`, `alg:JPMAP2`), Algorithm 3 (`jpmapFastSeq`, `alg:JPMAP3`), Assumption 2 (`Assumption2A`, `Assumption2B`, `z-convexity1`), and Lemma 4 (`monotonicity`: energy non-increase for Algorithms 1–3).
7. **Convergence guarantees (`Convergence.lean`)**:
   - Provides 1-to-1 recalls of Theorem 1 (`thm:Gorski2007`, `gorski_acs_part1_thm1`, `gorski_acs_part2_thm1`, `gorski_acs_xz_part1_thm1`, `gorski_acs_xz_part2_thm1`, `gorski_acs_convergence_xz_thm1`, `gorski_acs_convergence_thm1` from `PaperLib.Optimization`) and proves Proposition 1 (`convergence_exact`, `convergence_exact_init`, `thm:convergence-exact`) and Proposition 2 (`convergence_approx_alg2`, `convergence_approx_alg3`, `thm:convergence-approx`).
8. **Section 3 MNIST instantiations and non-vacuity witnesses (`Experiments.lean`)**:
   - Proves joint satisfiability of all hypotheses of Propositions 1 and 2 on zero-mean isotropic VAEs (`exactIsotropicDecoder`/`Encoder`), on a coupled non-constant linear Bayes-exact Gaussian VAE with $A \ne 0$, $y \ne 0$, and $x_1 \ne 0$ (`coupledLinearDecoder`/`Encoder`, `coupled_nonzero_convergence_witness`), and on Section 3.1/3.3 MNIST dimensions (`mnistDegradationModel`, `mnist_joint_hypotheses_inhabited`, `mnistEluGaussianDecoder`, `mnistEluGaussianEncoder`, `contDiff_and_coercive_mnistEluGaussianDecoder`, `mnist_elu_tikhonov_init_and_convergence`).

## Source-to-Module Mapping

| Paper Item (`body.tex` / `newdemo.tex`, `arXiv:1911.06379v1`) | Lean Module | Key Declarations (`Papers.arxiv_1911_06379.*`) |
|:--- |:--- |:--- |
| Sec. 1, Eq. (1) (`eq:data-term`, `body.tex:8-10`) | `InverseModel.lean` | `LinearDegradationModel`, `LinearDegradationModel.dataFidelity`, `LinearDegradationModel.convexOn_dataFidelity`, `LinearDegradationModel.contDiff_dataFidelity` |
| Sec. 1, Eq. (2) (`eq:MAP`, `body.tex:12-14`) | `InverseModel.lean` | `LinearDegradationModel.mapObjective`, `LinearDegradationModel.isMaxOn_exp_neg_mapObjective_iff_isMinOn` |
| Sec. 1, Eq. (3) (`eq:Bora`, `body.tex:38-44`) | `InverseModel.lean` | `LinearDegradationModel.boraLatentObjective`, `LinearDegradationModel.isMinOn_image_boraLatentObjective_iff` |
| Sec. 2.1, Eq. (4) (`eq:approx-prior`, `body.tex:78-82`) | `InverseModel.lean` | `prior_eq_mul_div_posterior` |
| Sec. 2.1, Eqs. (5)–(7) (`eq:JPMAP`, `body.tex:84-95`) | `Defs.lean` | `GaussianDecoder`, `GaussianDecoder.coupling`, `jpmapEnergy1`, `exp_neg_jpmapEnergy1_eq_density_prod` |
| Sec. 2.1, Eq. (8) (`eq:xmin`, `body.tex:97-100`) | `GaussianVAE.lean` | `xStepCLM`, `xStepOperator`, `xStepRhs`, `xMin`, `jpmapEnergy1_sub_jpmapEnergy1_xMin`, `isMinOn_univ_jpmapEnergy1_fst_iff` |
| Sec. 2.1, Eqs. (10)–(13) (`eq:autoencoder-approx`, `eq:JPMAPapprox`, `body.tex:115-129`) | `Defs.lean` | `GaussianEncoder`, `GaussianEncoder.coupling`, `jpmapEnergy2`, `jpmapEnergy1_eq_jpmapEnergy2_iff` |
| Sec. 2.1, Eq. (14) (`eq:zmin`, `body.tex:131-135`) | `GaussianVAE.lean` | `zMin`, `jpmapEnergy2_sub_jpmapEnergy2_zMin`, `isMinOn_univ_jpmapEnergy2_snd_iff` |
| Sec. 2.2, Assumption 1 (`exact-approximation`, `body.tex:143-147`) & Algorithm 1 (`alg:JPMAPexact`, `body.tex:151-165`) | `Algorithms.lean` | `ExactApproximation`, `ExactApproximation.isBiconvexOn_univ`, `jpmapExactStep`, `jpmapExactSeq`, `jpmapExactSeqInit`, `jpmapExactSeq_succ_eq_init`, `ExactApproximation.isACSSeqOn_jpmapExactSeq` |
| Sec. 2.2, Proposition 1 (`thm:convergence-exact`, `body.tex:167-180`, `newdemo.tex:123-151`) | `Convergence.lean` | `convergence_exact_part1`, `convergence_exact_part2`, `convergence_exact_part3`, `convergence_exact`, `convergence_exact_init` |
| Sec. 2.2, Algorithm 2 (`alg:JPMAP2`, `body.tex:189-206`) & Algorithm 3 (`alg:JPMAP3`, `body.tex:219-241`) | `Algorithms.lean` | `argminTwo`, `argminThree`, `jpmapApproxZUpdate`, `jpmapApproxStep`, `jpmapApproxSeq`, `jpmapFastZUpdate`, `jpmapFastStep`, `jpmapFastSeq` |
| Sec. 2.2, Assumption 2 (`z-convexity1`, `body.tex:247-251`) | `Algorithms.lean` | `Assumption2A`, `Assumption2B`, `ExactApproximation.assumption2B` |
| Sec. 2.2, Proposition 2 (`thm:convergence-approx`, `body.tex:256-267`, `newdemo.tex:159-244`) | `Convergence.lean` | `convergence_approx_alg2_part1`–`3`, `convergence_approx_alg2`, `convergence_approx_alg3_part1`–`3`, `convergence_approx_alg3` |
| Sec. 3.1 & 3.3, MNIST ELU VAE architectures, covariances, Tikhonov initialization (`body.tex:277-286, 359-365, 386-389`) | `NeuralNetworks.lean`, `InverseModel.lean`, `Defs.lean`, `Experiments.lean` | `mnistEncoderNetwork`, `mnistMeanEncoderNetwork`, `mnistDecoderNetwork`, `regPseudoInverse`, `isMinOn_univ_tikhonovObjective_iff`, `isotropicGaussianDecoder`, `diagonalGaussianEncoder`, `mnistDegradationModel`, `mnistEluGaussianDecoder`, `mnistEluGaussianEncoder`, `mnist_elu_tikhonov_init_and_convergence` |
| App. A, Theorem 1 (`thm:Gorski2007`, `newdemo.tex:15-38`) | `PaperLib.Optimization.FirstOrder.AlternatingMinimization.AlternateConvexSearch`, `Convergence.lean` | `PaperLib.Optimization.gorski_acs_part1`, `PaperLib.Optimization.gorski_acs_part2`, `PaperLib.Optimization.gorski_acs_convergence_xz`, `PaperLib.Optimization.gorski_acs_convergence`, `gorski_acs_part1_thm1`, `gorski_acs_part2_thm1`, `gorski_acs_xz_part1_thm1`, `gorski_acs_xz_part2_thm1`, `gorski_acs_convergence_xz_thm1`, `gorski_acs_convergence_thm1` |
| App. A, Property 1 (`lipschitz-nn`, `newdemo.tex:46-57`) | `NeuralNetworks.lean` | `MultilayerNetwork.norm_eval_le`, `MultilayerNetwork.exists_norm_eval_le`, `MultilayerNetwork.exists_norm_eval_le_eluOne`, `MultilayerNetwork.exists_norm_eval_le_relu`, `property1_counterexample_without_map_zero`, `not_differentiableAt_relu_zero` |
| App. A, Lemma 1 (`x-convexity`, `newdemo.tex:60-72`) | `GaussianVAE.lean` | `continuous_jpmapEnergy1`, `convexOn_jpmapEnergy1_fst`, `strictConvexOn_jpmapEnergy1_fst`, `setOf_isMinOn_jpmapEnergy1_fst_eq_singleton`, `continuous_xMin`, `contDiff_jpmapEnergy1`, `fderiv_jpmapEnergy1_fst_eq_zero_iff` |
| App. A, Lemma 2 (`z-convexity`, `newdemo.tex:74-82`) | `GaussianVAE.lean` | `continuous_jpmapEnergy2`, `convexOn_jpmapEnergy2_snd`, `strictConvexOn_jpmapEnergy2_snd`, `setOf_isMinOn_jpmapEnergy2_snd_eq_singleton`, `continuous_zMin` |
| App. A, Lemma 3 (`coercivity`, `newdemo.tex:86-100`) | `Coercivity.lean` | `decoder_coupling_ge_add_sq`, `tendsto_log_covDet_add_norm_sq_of_detLowerBound`, `isBounded_sublevel_jpmapEnergy1`, `isCompact_sublevel_jpmapEnergy1`, `tendsto_jpmapEnergy1_cocompact_atTop`, `tendsto_jpmapEnergy1_cocompact_atTop_iff_of_zero_model`, `coupling_neg_witness`, `lemma3_counterexample_gaussianDecoder`, `lemma3_counterexample_without_detLowerBound` |
| App. A, Lemma 4 (`monotonicity`, `newdemo.tex:105-117`) | `Algorithms.lean` | `antitone_jpmapEnergy1_jpmapExactSeq`, `antitone_jpmapEnergy1_jpmapExactSeqInit`, `antitone_jpmapEnergy1_jpmapApproxSeq_of_descent`, `antitone_jpmapEnergy1_jpmapApproxSeq`, `antitone_jpmapEnergy1_jpmapFastSeq_of_descent`, `antitone_jpmapEnergy1_jpmapFastSeq` |

## Module Layout

| Module | Role |
|:--- |:--- |
| `Papers/arxiv_1911_06379/NeuralNetworks.lean` | ReLU/ELU activations reusing `Real.relu`, `Real.elu`, `EuclideanSpace.compMap`, multilayer networks, Property 1 (`lipschitz-nn`), Property 1 counterexample, and Section 3.1 MNIST 3-transition architectures |
| `Papers/arxiv_1911_06379/InverseModel.lean` | `LinearDegradationModel`, Equations (1)–(4), and Section 3.3 Tikhonov initialization `regPseudoInverse` bridged to `Matrix.tikhonov*` |
| `Papers/arxiv_1911_06379/Defs.lean` | `GaussianDecoder`, `GaussianEncoder`, isotropic/diagonal specializations, positive-definiteness, couplings $H_\theta, K_\phi$, `TauCeti` Gaussian PDF bridges, and energies $J_1, J_2$ |
| `Papers/arxiv_1911_06379/GaussianVAE.lean` | Closed-form partial minimizers $x_{\min}, z_{\min}$, partial Fréchet stationarity, and Lemmas 1–2 (`x-convexity`, `z-convexity`) |
| `Papers/arxiv_1911_06379/Coercivity.lean` | Lemma 3 (`coercivity`: bounded/compact sublevel sets, coercivity, and sharp latent growth characterization) plus disproofs `coupling_neg_witness`, `lemma3_counterexample_gaussianDecoder`, and `lemma3_counterexample_without_detLowerBound` |
| `Papers/arxiv_1911_06379/Algorithms.lean` | Product objectives, Assumptions 1 and 2, Algorithms 1–3, and Lemma 4 (`monotonicity`) |
| `Papers/arxiv_1911_06379/Convergence.lean` | Theorem 1 (`thm:Gorski2007`) Part 1–2 and combined recalls, plus Propositions 1–2 (`thm:convergence-exact`, `thm:convergence-approx`) |
| `Papers/arxiv_1911_06379/Experiments.lean` | Section 3.1/3.3 MNIST instantiations and non-degenerate coupled linear & MNIST non-vacuity witnesses |
