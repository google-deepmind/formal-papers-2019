# Efficient Nuclear Norm Approximation via the Randomized UTV Algorithm

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, matrix-norm and block-partition identities,
randomized subspace-iteration QR block step (`step_nn`), blocked nuclear-norm approximation
algorithm (`randNN`), workspace Frobenius-norm invariance, numerical-rank truncation bounds, and
Mirsky–Stewart singular-value perturbation error bounds from Nathan Heavner and Per-Gunnar
Martinsson, *"Efficient nuclear norm approximation via the randomized UTV algorithm"*
(`arXiv:1903.11543v1`).

## Formalization Notes

All mathematical equations and theorems in Sections 1–4 of Nathan Heavner and Per-Gunnar Martinsson,
*"Efficient nuclear norm approximation via the randomized UTV algorithm"* (`arXiv:1903.11543v1`,
`nuc-norm.tex`) hold as stated. One algorithmic boundary discrepancy in the Figure 1 MATLAB code
when $m \ne n$ (along with a minor dimension typo in Section 3.2 prose) was identified during
formalization and is documented below.

### 1. Final-Panel Row Indexing in Figure 1 (`randNN`) for Rectangular Matrices ($m \ne n$)

- **Source location**: `nuc-norm.tex` (`arXiv:1903.11543v1`), Figure 1 (lines 194–206 and
  caption lines 242–243), in relation to Section 4 (lines 258–265, Equation (2)); see also
  Section 3.2 (line 167 vs. lines 162 and 218).
- **Description**: Figure 1 specifies `randNN` for a general $m \times n$ matrix $\mathbf{A}$, and
  Section 4 states that applying the $\lceil n / b \rceil$ orthogonal steps transforms $\mathbf{A}$
  into an upper triangular matrix $\mathbf{T} = \mathbf{T}_d + \mathbf{T}_u$ whose singular-value
  estimates match the singular values of $\mathbf{T}_d$ and satisfy the Mirsky perturbation bound
  $$\sqrt{\sum_{i=1}^{\min(m,n)} \bigl(\sigma_i(\mathbf{A}) - \sigma_i(\mathbf{T}_d)\bigr)^2} \le \|\mathbf{T}_u\|_F.$$
  For square matrices $m = n$ (as in all numerical experiments in Section 5), Figure 1's index
  slices work without modification (`rawWorkspaceT_randNNRun_square_singularValues`,
  `frobenius_norm_blockOffDiagPart_rawWorkspaceT_square`). For strictly tall matrices $m > n$, on
  the final loop iteration $i = \lceil n / b \rceil$ (`isempty(J2)` true), the `else` branch on
  line 204 evaluates `svd(T(I1, J1))` using `I1 = (b*(i-1)+1):min(b*i, n)`, omitting the remaining
  rows `(n+1):m` of the final column panel (and when $b \nmid n$, `I2 = (b*i+1):m` on line 195 also
  skips rows `(n+1):min(b*i, m)`). Without reducing the full trailing tall panel
  `(b*(i-1)+1):m` on the final step, entries in rows `(n+1):m` are neither zeroed by a left
  orthogonal transformation nor included in the final block's singular values; symmetrically, when
  $m < n$, `I1` exceeds the row count $m$ once $\min(b i, n) > m$. In addition, the first bullet of
  Section 3.2 (line 167) writes $n \times b$ for the Gaussian matrix $\mathbf{G}$ in
  $\mathbf{Y} = (\mathbf{A}^*\mathbf{A})^q \mathbf{A}^*\mathbf{G}$, whereas $\mathbf{A}^* \in
  \mathbb{R}^{n \times m}$ requires $\mathbf{G} \in \mathbb{R}^{m \times b}$ (matching line 162 and
  `step_nn` line 218 `randn(size(A,1),b)`).
- **Lean counterexample**: `Papers.arxiv_1903_11543.tallSliceCounterexample : Matrix (Fin 4) (Fin 2) ℝ`
  in `Papers/arxiv_1903_11543/BlockPerturbation.lean` is a full-column-rank $4 \times 2$ real
  matrix (`tallSliceCounterexample_rank : tallSliceCounterexample.rank = 2`) with block size
  $b = 2 = n$ and zero entries strictly above the main diagonal
  (`tallSliceCounterexample_apply_eq_zero_of_lt`). Evaluating `svd` on the top $2 \times 2$ slice
  `T(I1, J1)` yields the identity matrix with singular values $(1, 1)$ and nuclear norm $2$
  (`tallSliceCounterexample_topSlice_eq_one`, `nuclearNorm_tallSliceCounterexample_topSlice`),
  whereas the matrix itself has singular values $(\sqrt{17}, \sqrt{10})$ and nuclear norm
  $\sqrt{17} + \sqrt{10} > 7$ (`tallSliceCounterexample_singularValues_zero`,
  `tallSliceCounterexample_singularValues_one`, `nuclearNorm_tallSliceCounterexample`,
  `seven_lt_nuclearNorm_tallSliceCounterexample`).
- **Formalized statement**: `Papers.arxiv_1903_11543.sampleMatrix` (`SubspaceStep.lean`) types
  $\mathbf{G}$ as `Matrix (Fin m) (Fin b) ℝ` (matching lines 162 and 218),
  `Papers.arxiv_1903_11543.randNNRun` (`RandNN.lean`) reduces the full trailing
  `(m - s * b) × n'` tall panel on the base step $n' \le b$ when $n \le m$ (coinciding with
  Figure 1 for all square matrices $m = n$ while recovering the exact singular values
  $(\sqrt{17}, \sqrt{10})$ and zero off-diagonal error on `tallSliceCounterexample` in
  `randNNRun_tallSliceCounterexample`), and `Papers.arxiv_1903_11543.randNNRect` extends the
  algorithm and Mirsky error bound to $m < n$ via transposition (`randNNRun_mirsky_error_bound`,
  `randNNRect_mirsky_error_bound`).

## Source & Attribution

- **Title**: *Efficient nuclear norm approximation via the randomized UTV algorithm*
- **Author(s)**: Nathan Heavner, Per-Gunnar Martinsson
- **Copyright**: Copyright © 2019 Nathan Heavner, Per-Gunnar Martinsson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1903.11543 (`arXiv:1903.11543v1` / `arXiv:1903.11543`); arXiv math.NA (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: Covers all mathematical content in Sections 1–4 (Abstract Schatten-$p$ and nuclear-norm framework, Equation (1) orthogonal UTV factorization, Section 2 matrix norms and Golub–Van Loan submatrix slicing, Section 3.1 block-partition nuclear-norm and optimal-rotation properties, Section 3.2 power-iterated Gaussian subspace sampling and QR orthogonalization, Section 3.3 and Figure 1 `step_nn` and `randNN` recursions, Remark 1 numerical-rank threshold truncation, and Section 4 Equation (2) Mirsky–Stewart perturbation and workspace Frobenius-invariance bounds) together with the relative singular-value error metric of Section 5.2.
- **Experimental sections**: Section 5.1 reports empirical CPU wall-clock timings on an Intel Core i7-6700K against Intel MKL `dgesvd`, Section 5.2 plots floating-point experiments on two $5000 \times 5000$ test matrices, and Section 6 provides a repository URL; those hardware benchmarks and plots are empirical measurements rather than formal mathematical statements.
- **Namespace**: All declarations are placed under `namespace Papers.arxiv_1903_11543` across the modules in `Papers/arxiv_1903_11543/`.

## Section-to-Module Mapping

| Compiled Source (`nuc-norm.tex`, `arXiv:1903.11543v1`) | Lean Module | Key Declarations (`Papers.arxiv_1903_11543`) |
|:--- |:--- |:--- |
| Abstract & Section 1 (Equation (1), lines 78–111): rank-minimization convex heuristic, orthogonal UTV factorization $\mathbf{A} = \mathbf{U}\mathbf{T}\mathbf{V}^*$, nuclear and Schatten-$p$ invariance | `Papers/arxiv_1903_11543/Preliminaries.lean` | `UTVFactorization`, `UTVFactorization.IsUTVFactorization`, `exists_isUTVFactorization`, `UTVFactorization.IsUTVFactorization.singularValues_eq`, `UTVFactorization.IsUTVFactorization.nuclearNorm_eq`, `UTVFactorization.IsUTVFactorization.schattenNorm_eq`, `nuclearNorm_le_rank_of_l2_opNorm_le_one` |
| Section 2 (lines 113–126): Golub–Van Loan index-vector slicing $\mathbf{A}(I, J)$ and spectral, nuclear, and Frobenius matrix norms | `Papers/arxiv_1903_11543/Preliminaries.lean` | `submatrixIdx`, `rowSliceIdx`, `colSliceIdx`, `l2_opNorm_eq_sSup_sphere`, `l2_opNorm_eq_singularValues_zero`, `nuclearNorm_eq_sum_min_singularValues`, `frobenius_norm_eq_sqrt_sum_sq`, `schattenNorm_one_eq_nuclearNorm`, `schattenNorm_two_eq_frobenius_norm` |
| Section 3.1 (lines 133–153): $2 \times 2$ block partitioning at block size $b$, block-diagonal nuclear-norm additivity, orthogonal invariance, and optimal singular-subspace rotations annihilating $\tilde{\mathbf{A}}_{12}$ and $\tilde{\mathbf{A}}_{21}$ | `Papers/arxiv_1903_11543/Preliminaries.lean` | `topLeftBlock`, `topRightBlock`, `botLeftBlock`, `botRightBlock`, `nuclearNorm_eq_add_of_offDiag_blocks_zero`, `schattenNorm_fromBlocks_zero_rpow`, `nuclearNorm_transpose_orthogonal_mul_orthogonal`, `IsOptimalRotationPair`, `IsOptimalRotationPair.topRightBlock_eq_zero`, `IsOptimalRotationPair.botLeftBlock_eq_zero`, `IsOptimalRotationPair.singularValues_topLeftBlock`, `IsOptimalRotationPair.singularValues_botRightBlock`, `colSpanLead_unique_of_singularValue_gap` |
| Section 3.2 (lines 156–171): power-iterated Gaussian sampling $\mathbf{Y} = (\mathbf{A}^*\mathbf{A})^q \mathbf{A}^*\mathbf{G}$, singular-value $(2q+1)$-power amplification, and orthogonal QR basis extraction | `Papers/arxiv_1903_11543/SubspaceStep.lean` | `sampleMatrix`, `sampleMatrix_zero`, `sampleMatrix_succ`, `transpose_V_mul_sampleMatrix_apply`, `gaussianSampleLaw`, `isProbabilityMeasure_gaussianSampleLaw`, `qrOrthogonalFactor`, `qrUpperFactor`, `range_mulVecLin_le_colSpanLead_qrOrthogonalFactor`, `range_mulVecLin_eq_colSpanLead_qrOrthogonalFactor_of_rank_eq` |
| Section 3.3, Remark 1 & Figure 1 right (`step_nn`, lines 173–180, 217–229): single block reduction, two-panel equivalence, annihilation of $\mathbf{A}^{(1)}_{21}$, optimal-subspace exactness, and numerical-rank truncation | `Papers/arxiv_1903_11543/SubspaceStep.lean` | `StepNNResult`, `stepNN`, `colSliceIdx_leadIdx_stepNN_T`, `colSliceIdx_tailIdx_stepNN_T`, `botLeftBlock_stepNN_T`, `isUpperTriangular_topLeftBlock_stepNN_T`, `stepNN_ssPart_eq_topLeftBlock_singularValues`, `isOptimalRotationPair_stepNN`, `numericalRank_truncation_nuclearNorm_bounds` |
| Figure 1 left (`randNN`, lines 189–208): multi-step blocked recursion, independent Gaussian sketch law, workspace Frobenius invariance, rectangular handling, and threshold stopping | `Papers/arxiv_1903_11543/RandNN.lean` | `numStepCalls`, `RandNNSketches`, `randNNGaussianMeasure`, `RandNNState`, `randNNRun`, `isUTVFactorization_randNNRun`, `blockDiagPart_randNNRun_workspaceT`, `frobenius_norm_blockOffDiagPart_randNNRun_workspaceT`, `rawWorkspaceT_randNNRun_square_singularValues`, `randNNRect`, `stoppedNuclearEstimate`, `intendedDomainMatrix4x4_joint_witness` |
| Section 4 (Equation (2), lines 252–268) & Section 5.2 (line 315): decomposition $\mathbf{T} = \mathbf{T}_d + \mathbf{T}_u$, $\mathcal{O}(n^2)$ off-diagonal support bound, Mirsky–Stewart singular-value and nuclear-norm error bounds, and relative error | `Papers/arxiv_1903_11543/BlockPerturbation.lean`, `Papers/arxiv_1903_11543/RandNN.lean` | `blockDiagPart`, `blockOffDiagPart`, `eq_blockDiagPart_add_blockOffDiagPart`, `IsBlockUpperTrapezoidal.card_blockOffDiagPart_ne_zero_le`, `sqrt_sum_sq_singularValues_sub_blockDiagPart_le`, `abs_nuclearNorm_sub_blockDiagPart_le_sqrt_min_mul_frobenius`, `randNNRun_mirsky_error_bound`, `randNNRun_nuclearNorm_error_bound`, `singularValueRelError`, `randNNRun_relative_error_bound` |
