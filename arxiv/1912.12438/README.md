# Massive-MIMO URLLC Joint Pilot and Payload Power Allocation (`arXiv:1912.12438v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, ergodic rate lower bounds, geometric
programming (GP) surrogates, initialization scheme, and convergence/KKT analysis in
`Massive_MIMO_URLLC.tex` (`arXiv:1912.12438v1`), built on
`Mathlib`, `TauCeti`, and `PaperLib` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero external literature axioms.

## Formalization Notes

Formalization notes on statement clarifications, explicit side conditions, and a prose
inequality discrepancy identified while formalizing:

> Hong Ren, Cunhua Pan, Yansha Deng, Maged Elkashlan, and Arumugam Nallanathan,
> *Joint Pilot and Payload Power Allocation for Massive-MIMO-enabled URLLC IIoT Networks*,
> `arXiv:1912.12438v1`, compiled source `Massive_MIMO_URLLC.tex`.

### Reversed ordering between the logarithmic and linear dispersion upper bounds (`Massive_MIMO_URLLC.tex:407`)

- **Source location**: Section 3.1, `Massive_MIMO_URLLC.tex:407` (`arXiv:1912.12438v1`),
  discussing Fig. 4 (`fig3.pdf`, `:410-416`), Lemma 3 (`:358-383`, eq. `(27)`), and the
  linear tangent upper bound `S(x)` (eq. `(31)`).
- **Note**: After defining $G(x) = \sqrt{1 - (1+x)^{-2}}$, its logarithmic
  approximation $F(x) = \rho(\tilde{x}) \ln x + \eta(\tilde{x})$, and its linear tangent
  $S(x) = G(\tilde{x}) + G'(\tilde{x})(x - \tilde{x})$, the prose at line 407 states:
  *"We can also find that the curve of the log-function $F(x)$ is always above the curve of the
  linear function $S(x)$, which verifies the correctness of the theoretical conclusion in Lemma 3."*
- **Mathematical fact**: Because $\ln(x / \tilde{x}) \le x / \tilde{x} - 1$ for all
  $x, \tilde{x} > 0$ (strict whenever $x \ne \tilde{x}$) and $\rho(\tilde{x}) = \tilde{x}\, G'(\tilde{x}) > 0$,
  the reversed inequality $F(x) \le S(x)$ holds globally for all $x, \tilde{x} > 0$ (with strict
  inequality $F(x) < S(x)$ for $x \ne \tilde{x}$). On $x, \tilde{x} \ge (\sqrt{17} - 3)/4$,
  the sharp sandwich ordering is
  $$G(x) \le F(x) \le S(x),$$
  which also matches the plotted curves in `fig3.pdf` (`lin-func S(x)` lies above `Log-func F(x)`,
  which lies above `Ori-func G(x)`). Note that Lemma 3 itself only requires $G(x) \le F(x)$, so
  the downstream GP surrogate and Algorithm 1 proofs remain valid.
- **Verified counterexample and adjusted ordering (under standard Lean axioms)** in
  `Papers/arxiv_1912_12438/RateCalculus.lean`:
  - `Papers.arxiv_1912_12438.not_sqrtDispersionLinApprox_le_logApprox`: shows
    `¬ (∀ xTilde ≥ (Real.sqrt 17 - 3) / 4, ∀ x ≥ (Real.sqrt 17 - 3) / 4, sqrtDispersionLinApprox xTilde x ≤ sqrtDispersionLogApprox xTilde x)`
    using the concrete witness $\tilde{x} = 3$, $x = 6$ (matching panels b and c of `fig3.pdf`).
  - `Papers.arxiv_1912_12438.sqrtDispersionLogApprox_lt_linApprox` and
    `Papers.arxiv_1912_12438.sqrtDispersionLogApprox_le_linApprox`: prove the sharp global
    comparison $F(x) < S(x)$ (for $x \ne \tilde{x}$) and $F(x) \le S(x)$ for all
    $\tilde{x}, x > 0$.
  - `Papers.arxiv_1912_12438.sqrtDispersion_le_logApprox`: proves the Lemma 3 lower bound
    $G(x) \le F(x)$ for all $\tilde{x}, x \ge (\sqrt{17} - 3)/4$.

### Strict positivity hypothesis in Theorem 3 monomial condensation (`Massive_MIMO_URLLC.tex:561-585`)

- **Source location**: Section 4.1, `Massive_MIMO_URLLC.tex:561-585`, Theorem 3 (eqs.
  `(42)`–`(44)`), together with Lemma 4 (`:423`, eqs. `(32)`–`(33)`) and Lemma 5 (`:1016`, eq. `(73)`).
- **Note**: Theorem 3 states the monomial condensation bound $W(\mathbf{x}) = \prod_{i \in \mathcal{K}} (1 + x_i) \ge \lambda \prod_{i \in \mathcal{K}} x_i^{\tau_i} = Y(\mathbf{x})$ for any anchor $\breve{\mathbf{x}}$ with $\breve{x}_i \ge 0$. However, when $\breve{x}_i = 0$ for some coordinate $i$, the exponent $\tau_i = \breve{x}_i / (1 + \breve{x}_i)$ vanishes so $\partial Y / \partial x_i (\breve{\mathbf{x}}) = 0$, whereas $\partial W / \partial x_i (\breve{\mathbf{x}}) = \prod_{j \ne i} (1 + \breve{x}_j) \ge 1$, violating gradient tangency $\nabla W(\breve{\mathbf{x}}) = \nabla Y(\breve{\mathbf{x}})$ in eq. `(44)`. Similarly, Lemma 4 and Lemma 5 use $\ln x_i$ and divisions by $\tilde{x}_i$ that require positive coordinates.
- **Formalization**: `Papers/arxiv_1912_12438/ZfApproximation.lean` (`zfProdMonomial_le_zfProdFun`, `zfProdMonomial_self`, `zfProdMonomial_eq_zfProdFun_iff`, `hasFDerivAt_zfProdMonomial_eq`, and `one_add_div_rpow_ge_self`) and `Papers/arxiv_1912_12438/RateCalculus.lean` (`logOneAddApprox_le_log_one_add`) take strict positivity $0 < \breve{x}_i$. Every zero-forcing QoS-feasible point satisfies $p_i^p > 0$ (`problem17Feasible_zf_pos`), so $\breve{x}_i = \alpha_i K \tilde{p}_i^p > 0$ holds automatically (`zfPilotProdArg_pos`).

### Auxiliary SINR lower bound in Problem `(26)` (`Massive_MIMO_URLLC.tex:321-338`)

- **Source location**: Section 2.4, `Massive_MIMO_URLLC.tex:321-338`, Problem `(26)` (eqs.
  `(26a)`–`(26c)`) and eq. `(25)`.
- **Note**: Problem `(26)` introduces auxiliary variables $\chi_k$ with $\hat{\gamma}_k \ge \chi_k$ (`(26b)`) and cites eq. `(25)` ($\hat{\gamma}_k \ge \theta_k$) and `(24c)` without printing $\chi_k \ge \theta_k$ explicitly. In the formalization, allowing nonpositive $\chi_k$ would make $\ln(1 + \chi_k)$ and $G(\chi_k)$ step outside the strictly increasing dispersion domain $\chi_k > 0$.
- **Formalization**: `Papers/arxiv_1912_12438/ProblemEquivalence.lean` strengthens constraint `(25)` in `Problem20Feasible` to `reqSinrThreshold K L (ε k) (Rreq k) ≤ χ k` ($\chi_k \ge \theta_k$), matching MRC GP `(36c)` and ZF GP `(47c)` (see also `:641`) while preserving all global optima and supremum objective values of Problem `(24)` (`problem20Opt_iff_problem17Opt`, `sSup_problem20ValueSet_eq_sSup_problem17ValueSet`).

### Auxiliary vs. effective SINR constraint in zero-forcing GP `(47c)` (`Massive_MIMO_URLLC.tex:614`)

- **Source location**: Section 4.1, `Massive_MIMO_URLLC.tex:609-618`, Problem `(47)` (eq. `(47c)`).
- **Note**: Equation `(47c)` prints $\hat{\gamma}_k \ge \theta_k$, whereas standard GP form `(47)` and the feasibility invariance step at `:641` (matching `(36c)` in MRC) use the monomial bound $\chi_k \ge \theta_k$.
- **Formalization**: `Papers/arxiv_1912_12438/ZfAlgorithm.lean` (`zfSubproblemGP`) encodes constraint `(47c)` as $\chi_k \ge \theta_k$, which together with condensed constraint `(46)` and Theorem 3 implies both `Problem20Feasible` (`zfSubproblemGP_implies_problem20Feasible`) and the printed effective-SINR bound $\theta_k \le \hat{\gamma}_k^{\mathrm{ZF}}$ (`zfSubproblemGP_implies_reqSinrThreshold_le_zfEffSinr`).

## Source & Attribution

- **Title**: *Joint Pilot and Payload Power Allocation for Massive-MIMO-enabled URLLC IIoT Networks*
- **Author(s)**: Hong Ren, Cunhua Pan, Yansha Deng, Maged Elkashlan, Arumugam Nallanathan
- **Copyright**: Copyright © 2019 Hong Ren, Cunhua Pan, Yansha Deng, Maged Elkashlan, Arumugam Nallanathan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1912.12438 (`arXiv:1912.12438v1`); arXiv eess.SP (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation (including Formalization Notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Clarifications & prose discrepancy (`## Formalization Notes`)**: Four items are documented above under standard Lean axioms: (1) Section 3.1 (`:407`) prose reversing the ordering between $F(x)$ and $S(x)$ is addressed by `Papers.arxiv_1912_12438.not_sqrtDispersionLinApprox_le_logApprox`, `sqrtDispersion_le_logApprox`, and `sqrtDispersionLogApprox_le_linApprox`; (2) Theorem 3 (`:561`), Lemma 4 (`:423`), and Lemma 5 (`:1016`) enforce strict positivity $0 < \breve{x}_i$; (3) `Problem20Feasible` makes $\chi_k \ge \theta_k$ explicit in Problem `(26)` (`:330-338`); and (4) `zfSubproblemGP` uses $\chi_k \ge \theta_k$ in `(47c)` (`:614`), implying $\hat{\gamma}_k^{\mathrm{ZF}} \ge \theta_k$.
- **Empirical / prose sections**: Section 5 (`Massive_MIMO_URLLC.tex:674-798`, Monte-Carlo/CVX
  simulation curves in `TightMRCcheck.pdf`, `ZFLBcheck.pdf`, `converMRC.pdf`, `converZF.pdf`,
  `Energy_MRC.pdf`, `energy_ZF.pdf`, `K_MRC.pdf`, `K_ZF.pdf`, `BL_MRC.pdf`, `BL_ZF.pdf`),
  Section 6 (`:800-802`, conclusions), and Section 3.2.4 (`:545-549`, general interior-point
  runtime discussion) present numerical experiments and architectural commentary rather than formal
  mathematical theorems. In Section 3.2.3 (`:541-543`), `MrcConvergence.lean` and `MrcKkt.lean`
  formalize feasible-set compactness, iterate subsequence convergence, surrogate global minimality
  at every cluster point, $C^1$ constraint regularity, LICQ under strict QoS slack, KKT
  convergence for Problem `(26)`, and KKT projection to Problem `(24)`. In Section 4.2 (`:670`),
  `ZfAlgorithm.lean` proves feasible-set compactness and iterate subsequence convergence to a
  feasible point of Problems `(26)` and `(24)`.

## Module Architecture

| Module | Mathematical scope | Key declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_1912_12438/Defs.lean` | System parameters, finite-blocklength rate & dispersion functions, MRC/ZF effective SINRs | `pilotFraction`, `pilotEstVar`, `pilotErrVar`, `channelDispersion`, `sqrtDispersion`, `instRate`, `penaltyCoeff`, `rateCoreFun`, `rateThresholdFun`, `mrcEffSinr`, `zfEffSinr`, `effRateFromSinr`, `EnergyBudgetFeasible` |
| `Papers/arxiv_1912_12438/ChannelModel.lean` | Channel/pilot probability space, orthogonal pilot despreading, MMSE laws & independence, MRC/ZF detectors, instantaneous SINR | `ChannelPilotSpace`, `channelPilotMeasure`, `mmseEstVec`, `mmseErrVec`, `hasLaw_mmseEstMatrix`, `hasLaw_mmseErrMatrix`, `indepFun_mmseEstMatrix_mmseErrMatrix`, `mrcDetector`, `zfDetector`, `detSinr`, `detSinr_eq_ratio_variances`, `detSinr_mrc`, `detSinr_zf`, `witness_channelModel_fin_four_two` |
| `Papers/arxiv_1912_12438/RateCalculus.lean` | Feasible domain $\Omega$, Lemma 1, Lemma 2, Lemma 3 (plus counterexample & sharp comparison), Lemma 4, GP surrogate weights | `rateThresholdInv`, `rateCoreOmega`, `rateCoreInv`, `reqSinrThreshold`, `strictAntiOn_rateCoreFun_rateCoreOmega`, `convexOn_rateCoreFun_rateCoreOmega`, `concaveOn_channelDispersion`, `concaveOn_sqrtDispersion`, `sqrtDispersion_le_logApprox`, `sqrtDispersionLogApprox_le_linApprox`, `not_sqrtDispersionLinApprox_le_logApprox`, `logOneAddApprox_le_log_one_add`, `gpWeightCoeff_pos`, `weightedSumAuxObj_ge_surrogate` |
| `Papers/arxiv_1912_12438/ProblemEquivalence.lean` | Energy ceilings, minimum-SINR transformation, equivalence of rate optimization & auxiliary-SINR problem | `Problem17Feasible`, `IsProblem17Opt`, `Problem20Feasible`, `IsProblem20Opt`, `problem17Feasible_iff_reqSinrThreshold`, `eq_effSinr_of_isProblem20Opt`, `problem20Opt_iff_problem17Opt`, `sSup_problem20ValueSet_eq_sSup_problem17ValueSet`, `witness_problem17_problem20_feasible_fin_two` |
| `Papers/arxiv_1912_12438/ErgodicRates.lean` | Jensen lower bound, inverse-norm-squared & bilinear Gaussian moments, Theorem 1 (MRC) | `ergodicRate_ge_effRateFromSinr_of_mem_omega`, `integral_inv_norm_sq_mmseEstVec`, `integral_inv_instSinrMrc`, `effRateFromSinr_le_ergodicRateMrc`, `effRateFromSinr_le_ergodicRateMrc_of_nonneg` |
| `Papers/arxiv_1912_12438/ZfErgodicRate.lean` | ZF Gram-inverse Wishart moment, Theorem 2 (ZF), joint MRC/ZF witness | `ae_isUnit_det_mmseEstMatrix`, `hasLaw_conjTranspose_mul_mmseEstMatrix`, `integral_inv_gram_diag_mmseEstMatrix`, `integral_inv_instSinrZf`, `effRateFromSinr_le_ergodicRateZf`, `effRateFromSinr_le_ergodicRateZf_of_nonneg`, `witness_ergodicRates_fin_three_two` |
| `Papers/arxiv_1912_12438/ZfApproximation.lean` | ZF SINR product form, Lemma 5, Theorem 3 (monomial condensation), condensed GP posynomial constraint | `zfEffSinr_eq_prod`, `one_add_div_rpow_ge_self`, `zfProdMonomial_le_zfProdFun`, `hasFDerivAt_zfProdMonomial_eq`, `zfCondSinrBound`, `zfSinrIneqPosy_eval_le_one_iff` |
| `Papers/arxiv_1912_12438/ZfAlgorithm.lean` | ZF surrogate GP subproblem, Algorithm 2 invariance, monotone ascent, compact iterate convergence, step witness | `zfSurrogateObj`, `zfSubproblemGP`, `zfSubproblemGP_isFeasible_iff`, `zfSubproblemGP_implies_reqSinrThreshold_le_zfEffSinr`, `ZfAlgIterates`, `zfSubproblemGP_isFeasible_self_of_isFeasible`, `zfAlgIterates_obj_mono`, `zfAlgIterates_obj_tendsto`, `isCompact_zfProblem20FeasibleSet`, `zfAlgIterates_clusterPt_feasible`, `zfAlgIterates_exists_subseq_tendsto`, `witness_zfSubproblemGP_and_step_fin_two` |
| `Papers/arxiv_1912_12438/MrcAlgorithm.lean` | MRC surrogate GP subproblem, log-space convexity, initialization GP | `MrcVarIdx`, `mrcPack`, `mrcSurrogateObj`, `mrcSubproblemGP`, `mrcSubproblemGP_isFeasible_iff`, `mrcSubproblemGP_isPrimalOpt_iff`, `convexOn_log_mrcSubproblemGP_obj`, `Init30Feasible`, `problem17Feasible_iff_exists_init30_ge_one`, `init30GP`, `problem17Feasible_of_init30GP_isPrimalOpt` |
| `Papers/arxiv_1912_12438/MrcConvergence.lean` | Algorithm 1 MM majorization, convergence, NLP/KKT tangency, feasible-set compactness, cluster-point surrogate optimality | `MrcAlgIterates`, `mrcSurrogateFullObj_isMajorizerOn`, `mrcAlgIterates_surrogate_step`, `mrcAlgIterates_obj_mono`, `mrcAlgIterates_obj_tendsto`, `mrcProblem20NLP`, `mrcSurrogateNLP`, `isKKTPoint_mrcSubproblem_self_iff_problem20`, `isCompact_mrcProblem20FeasibleSet`, `mrcAlgIterates_clusterPt_feasible`, `mrcAlgIterates_exists_subseq_tendsto`, `mrcAlgIterates_clusterPt_isMinOn_surrogate` |
| `Papers/arxiv_1912_12438/MrcKkt.lean` | Constraint $C^1$ regularity, strict-slack LICQ, Algorithm 1 KKT convergence & projection to Problem `(24)`, step witness | `contDiffAt_mrcProblem20IneqCon`, `mrcAlgIterates_clusterPt_isKKTPoint_problem20`, `mrcProblem17NLP`, `mrcProblem20NLP_hasLICQ_of_strictRate`, `rateDerivFactor`, `isKKTPoint_mrcProblem17_of_mrcProblem20`, `mrcAlgIterates_clusterPt_isKKTPoint_problem17`, `mrcAlgIterates_exists_kkt_clusterPt_problem17`, `witness_mrcSubproblemGP_init30GP_and_step_fin_two` |

## Source Correspondence

Display equation numbers in compiled `Massive_MIMO_URLLC.tex` (`arXiv:1912.12438v1`) run `(1)`–`(75)`
across Sections 2–4 and Appendices A–E (`(24)` is the original WSR problem in Section 2.4, `(25)`
is its SINR-threshold reformulation, `(26)` is the auxiliary-SINR problem, `(36)` is the MRC
surrogate GP, `(37)` is the initialization problem, and `(47)` is the ZF surrogate GP). Several
Lean identifiers (`Problem17Feasible`, `Problem20Feasible`, `init30GP`, `MrcProblem20NLP`,
`MrcProblem17NLP`, etc.) retain shorthand numbers while docstrings anchor directly to the compiled
section, equation, theorem, and line numbers below:

- **Section 2.1–2.2 (`:77-150`)**: Received signal (eq. `(1)`), orthogonal pilots & MMSE
  estimation (Section 2.2, eqs. `(2)`–`(6)`) → `ChannelModel.lean`, `Defs.lean`.
- **Section 2.3 (`:152-297`)**: Instantaneous finite-blocklength rate (eq. `(7)`), linear
  detectors & SINR (eqs. `(8)`–`(12)`), domain $\mathbf{\Omega}$ (eqs. `(13)`–`(18)`), **Lemma 1**
  (`:238`), Jensen bound (eq. `(19)`), **Theorem 1** & **Appendix A** (`:263-275, 859-896`,
  eqs. `(20)`–`(21)`, `(52)`–`(56)`), and **Theorem 2** & **Appendix B** (`:279-294, 897-927`,
  eqs. `(22)`–`(23)`, `(57)`–`(62)`) → `Defs.lean`, `ChannelModel.lean`, `RateCalculus.lean`,
  `ErgodicRates.lean`, `ZfErgodicRate.lean`.
- **Section 2.4 (`:299-340`)**: Power allocation problem (eq. `(24)`), minimum-SINR
  transformation (eq. `(25)`), auxiliary-SINR formulation (eq. `(26)`), and contradiction
  equivalence proof (`:338`) → `ProblemEquivalence.lean`.
- **Section 3.1 (`:347-492`)**: **Lemma 2** & **Appendix C** (`:351-354, 928-960`, eqs.
  `(63)`–`(66)`), **Lemma 3** & **Appendix D** (`:358-407, 961-997`, eqs. `(27)`–`(31)`, Fig. 4,
  eqs. `(67)`–`(70)`), **Lemma 4** (`:423-437`, eqs. `(32)`–`(33)`), surrogate bound and GP
  (eqs. `(34)`–`(36)`), and **Algorithm 1** (`:482-492`) → `RateCalculus.lean`,
  `MrcAlgorithm.lean`, `MrcConvergence.lean`.
- **Section 3.2 (`:495-549`)**: Initialization (eq. `(37)`), MM ascent and objective convergence
  (eqs. `(38)`–`(40)`), feasible-set compactness, cluster-point optimality, LICQ, and KKT
  convergence/projection to Problem `(24)` (`:541-543`) → `MrcAlgorithm.lean`,
  `MrcConvergence.lean`, `MrcKkt.lean`.
- **Section 4 (`:550-671`)**: ZF SINR product (eq. `(41)`), **Theorem 3**, **Lemma 5**, &
  **Appendix E** (`:563-585, 998-1039`, eqs. `(42)`–`(44)`, `(71)`–`(75)`), condensed constraint
  (eqs. `(45)`–`(46)`), ZF GP subproblem (eq. `(47)`), **Algorithm 2** (`:624-634`), and
  feasibility invariance & compact iterate convergence (`:637-671`, eqs. `(48)`–`(51)`) →
  `ZfApproximation.lean`, `ZfAlgorithm.lean`.

### Source Typographical Notes

1. **Algorithms 1 and 2 (`:485-487`, `:627-629`)**: The pseudocode displays write
   $\rho_1^{(0)}, \rho_2^{(0)}$ (and $\rho_k^{(i)}, \rho_k^{(i)}$ at `:487`) as typographical
   shorthand for the per-device approximation slopes $\rho_k^{(i)}, \hat{\rho}_k^{(i)}$ of
   Lemmas 3–4.
2. **Appendix D (`:994`) and Appendix E (`:1030, 1036`)**: Line `:994` writes $H(0) = 0$ twice for
   $H(\tilde{x}) = 0$, and lines `:1030` and `:1036` omit breves/exponents in intermediate display
   steps of Theorem 3; both formal proofs in `RateCalculus.lean` and `ZfApproximation.lean` use
   the exact expressions.

## Canonical Upstream Carriers

- `PaperLib.Probability.GaussianTail.InverseTail`: `ProbabilityTheory.gaussianQ`,
  `ProbabilityTheory.stdNormalUpperQuantile`.
- `TauCeti.Probability.Distributions.Gaussian.ProperComplex.{Affine,Moments}`:
  `TauCeti.Probability.properComplexGaussianMeasure` and complex affine/quadratic moments.
- `PaperLib.Probability.RandomMatrix.{ComplexGaussianMatrix,ComplexGaussianConcentration,ComplexWishartInverse}`:
  `ProbabilityTheory.complexGaussianMatrix`, `stdComplexGaussianMatrix`,
  `complexCentralWishartMeasure`, `stdComplexWishartMeasure`, and inverse Wishart trace moments.
- `PaperLib.Probability.Distributions.MonotonePushforward`:
  `ProbabilityTheory.stdComplexGaussianMeasure`, pushforward norm-squared laws.
- `PaperLib.Optimization.GeometricProgramming.{Defs,Basic,Condensation}`:
  `Optimization.Monomial`, `Optimization.Posynomial`, `Optimization.GeometricProgram`,
  `Optimization.positiveOrthant`, `Optimization.coordExp`, and posynomial condensation inequalities.
- `PaperLib.Optimization.MajorizationMinimization.Basic`: `Optimization.IsMajorizerOn` and
  monotone descent/summability API.
- `PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker`: `Optimization.NonlinearProgram`,
  `Optimization.NonlinearProgram.IsKKTPoint`.

## Build and Verification

```bash
lake build --no-ansi -q Papers_arxiv_1912_12438
lake exe runLinter --no-build Papers_arxiv_1912_12438
lake exe module-system Papers_arxiv_1912_12438
lake exe axioms --module Papers.arxiv_1912_12438.MrcKkt
```
