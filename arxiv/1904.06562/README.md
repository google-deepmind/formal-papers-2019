# Tensorization of the Strong Data Processing Inequality for Quantum Chi-Square Divergences (`arXiv:1904.06562v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, module system) of Yu Cao and Jianfeng Lu,
*Tensorization of the strong data processing inequality for quantum chi-square divergences*,
`arXiv:1904.06562v2` (*Quantum* 3, 199 (2019), DOI: `10.22331/q-2019-10-28-199`).

## Source & Attribution

- **Title**: *Tensorization of the strong data processing inequality for quantum chi-square divergences*
- **Author(s)**: Yu Cao, Jianfeng Lu
- **Copyright**: Copyright © 2019 Yu Cao, Jianfeng Lu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1904.06562 (`arXiv:1904.06562v2`); DOI: https://doi.org/10.22331/q-2019-10-28-199; Quantum 3, 199 (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Completeness**: Formalizes every mathematical definition, lemma, proposition, theorem, corollary, and analytical example in `main.tex` (`arXiv:1904.06562v2`), with no formalization notes (`## Formalization Notes`).
- **Figures & Concluding Remarks**: Figures 1 and 2 (`BSC-0-05.pdf`, `QC-Chi-Alpha.pdf`, `QC-WYD.pdf`) are Mathematica plots visualizing the exact Section 5 formulas formalized in `QubitExamples.lean`; the unproved numerical experiments and open questions discussed in Section 6 (lines 1413–1439) are commentary only.

## Module Structure

| Module | Scope | Lines |
|:--- |:--- | ---: |
| [`PaperLib.Analysis.OperatorConvex.OperatorMonotoneExt`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/InnerProductSpace/OperatorConvex/OperatorMonotone.lean) | Operator monotonicity on $(0, \infty)$, inversion/negation closure, Hansen's operator inequality, scalar concavity on $(0, \infty)$ | 1485 |
| [`Papers.arxiv_1904_06562.Defs`](Papers/arxiv_1904_06562/Defs.lean) | Family $\mathcal{K}$ (`IsOperatorKappa`), benchmark weights, `gammaOp`, `omegaOp`, `mhoOp`, `chiSquareDiv`, `sdpiConst`, `contractionCoef`, `upsilonOp`, `petzRecovery`, `qcChannel`, `IsQCChannel`, `kappaMaxCorr`, `tensorMap`, `piTensorMap`, Pauli & depolarizing maps | 875 |
| [`Papers.arxiv_1904_06562.KappaBounds`](Papers/arxiv_1904_06562/KappaBounds.lean) | Membership in $\mathcal{K}$, $\kappa_{\alpha}$ monotonicity & $\kappa_{1/2}$ lower bound, $\kappa^{\mathrm{WYD}}_{3/2}$ & $\kappa^{\mathrm{WYD}}_2$, Hiai–Ruskai bounds $\kappa_{\min} \le \kappa \le \kappa_{\max}$ | 680 |
| [`Papers.arxiv_1904_06562.Operators`](Papers/arxiv_1904_06562/Operators.lean) | Eigenbasis expansions, complete positivity of `gammaOp` & `omegaOp kappaHalf`, `kappaHalf` uniqueness, `omegaOp` marginal tensorization, properties of `mhoOp` | 1469 |
| [`Papers.arxiv_1904_06562.KadisonSchwarz`](Papers/arxiv_1904_06562/KadisonSchwarz.lean) | Adjoint CP stability, Kadison–Schwarz inequality, isometric covariance and equivalence equivariance of `omegaOp` | 358 |
| [`Papers.arxiv_1904_06562.ChannelContraction`](Papers/arxiv_1904_06562/ChannelContraction.lean) | Contraction `Re ⟨E(A), omegaOp κ (E σ) (E A)⟩ ≤ Re ⟨A, omegaOp κ σ A⟩` via Hansen's inequality | 925 |
| [`Papers.arxiv_1904_06562.DataProcessing`](Papers/arxiv_1904_06562/DataProcessing.lean) | Quantum $\chi^2_{\kappa}$ Data Processing Inequality (`chiSquareDiv_map_le`, positive definite and general support-compressed cases) | 532 |
| [`Papers.arxiv_1904_06562.Purification`](Papers/arxiv_1904_06562/Purification.lean) | Local isometry invariance (`max_corr_isometry`), canonical purification, unitary equivalence of purifications | 673 |
| [`Papers.arxiv_1904_06562.SDPIVariational`](Papers/arxiv_1904_06562/SDPIVariational.lean) | Properties of `upsilonOp`, variational trace-zero rewrite, eigenbasis characterization `sdpi_variational` | 790 |
| [`Papers.arxiv_1904_06562.SDPISingularValue`](Papers/arxiv_1904_06562/SDPISingularValue.lean) | Operator `kopOp`, Petz recovery duality, singular-value variational characterization `sdpi_svd` | 684 |
| [`Papers.arxiv_1904_06562.Comparison`](Papers/arxiv_1904_06562/Comparison.lean) | Petz involution, `sdpiConst_half_le_sqrt`, contraction coefficient bound, QC channels and $\kappa \ge \kappa_{1/2}$ monotonicity | 800 |
| [`Papers.arxiv_1904_06562.MaxCorrelation`](Papers/arxiv_1904_06562/MaxCorrelation.lean) | Equivalence $\sqrt{\eta_{\chi^2_{\kappa_{1/2}}}(\mathcal{E}, \sigma)} = \mu_{\kappa_{1/2}}(\rho_{1,2})$ (`sdpi_max_corr`) | 588 |
| [`Papers.arxiv_1904_06562.QubitExamples`](Papers/arxiv_1904_06562/QubitExamples.lean) | Qubit QC channels (`sdpiConst_qubitQC`), BSC(`ε`), Pauli-$X$ $\kappa$-sensitivity, qubit depolarizing channel | 831 |
| [`Papers.arxiv_1904_06562.BinaryTensorization`](Papers/arxiv_1904_06562/BinaryTensorization.lean) | Doubly traceless reduction (`tildeH_reduction`) and $N = 2$ tensorization for Case (i) and Case (ii) | 1080 |
| [`Papers.arxiv_1904_06562.Tensorization`](Papers/arxiv_1904_06562/Tensorization.lean) | Multipartite `piTensorMap` / `piKronecker` tensorization (`chisq_tensorize`, `chisq_tensorize_half`, `chisq_tensorize_qc`, `Fin (N+1)`, and benchmark corollaries) | 689 |
| [`Papers.arxiv_1904_06562`](Papers/arxiv_1904_06562/) | Top-level umbrella export | 64 |

## Key Formalized Results

| Source Label (`main.tex`) | Lean Declaration | Module |
|:--- |:--- |:--- |
| ,  | `chisq_tensorize`, `chisq_tensorize_half`, `chisq_tensorize_qc`, `chisq_tensorize_fin` | `Tensorization` |
| ,  | `chiSquareDiv`, `chiSquareDiv_map_le` | `Defs`, `DataProcessing` |
| ,  | `isOperatorKappa_kappaAlpha`, `kappaHalf_le_kappaAlpha`, `isOperatorKappa_kappaWYD_three_halves`, `kappaWYD_two_eq_kappaMax`, `kappaMin_le_of_isOperatorKappa`, `le_kappaMax_of_isOperatorKappa` | `KappaBounds` |
| , ,  | `hsInner_omegaOp_pos`, `omegaOp_kronecker_right`, `omegaOp_kronecker_left`, `omegaOp_kronecker_half`, `omegaOp_half_unique_cp`, `mhoOp_eq_gammaOp_comp_omegaOp_comp_gammaOp` | `Operators` |
| ,  | `upsilonOp_posSemidef`, `upsilonOp_self`, `upsilonOp_eigenvalue_bounds`, `sdpi_variational` | `SDPIVariational` |
|  | `kopOp`, `sdpi_svd`, `svdCorrSet_mem_attained` | `SDPISingularValue` |
| ,  | `sdpiConst_half_le_sqrt_mul_petz`, `sdpiConst_half_le_sqrt`, `sdpiConst_half_eq_petzRecovery`, `contractionCoef_half_le_sqrt` | `Comparison` |
| ,  | `hsInner_qcChannel_omegaOp`, `sdpiRatio_qc_le_half`, `sdpiConst_qc_le_half`, `isQCChannel_tensorMap` | `Comparison` |
|  | `tracelessKronSpan`, `mem_tracelessKronSpan_iff`, `tildeH_reduction` | `BinaryTensorization` |
| , ,  | `kappaMaxCorr`, `max_corr_isometry`, `purification_unitary_equiv`, `sdpi_max_corr` | `Defs`, `Purification`, `MaxCorrelation` |
| , , , §5.2 | `sdpiConst_qubitQC`, `sdpiConst_bsc`, `sdpiConst_qc_pauliX`, `sdpiConst_depolarizing` | `QubitExamples` |
