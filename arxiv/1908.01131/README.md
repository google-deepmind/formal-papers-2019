# Random Tensors and their Normal Distributions (`arXiv:1908.01131v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Formalization notes on compiled `main.tex` (`arXiv:1908.01131v3`, submitted 2019-08-03) by Changqing Xu and Kaijie Xu, *"Random Tensors and their Normal Distributions"*. Each item below affects a compiled mathematical statement under the paper's standing assumptions and is accompanied by both a compiling Lean 4 counterexample on canonical carriers and the corresponding amended theorem inside `namespace Papers.arxiv_1908_01131`.

---

### 1. Proposition 2.1(4) (`main.tex` lines 369, 380–392)

- **Source statement**: For matrices $A, B, C, D$ of compatible dimensions and $\{s, t\} \subset [4]$, item (4) prints $(A \times_{(s,t)} B)(C \times_{(s,t)} D) = (AC) \times_{(s,t)} (B \times_{(s,t)} D)$, whereas Eq. (2.1) (lines 380–383) in its proof considers $(s, t) = (1, 3)$—with $(A_1 \times_{(1,3)} A_2)_{i_1 i_2 i_3 i_4} = (A_1)_{i_1 i_3}(A_2)_{i_2 i_4}$, later denoted $A_1 \times_c A_2 = A_1 \times_{(2,4)} A_2$ on lines 428 and 769 by naming the second factor's slot pair—and line 392 states that the argument extends to all other pairs $\{s, t\}$.
- **Mathematical note**: Beyond the typographical $B \times_{(s,t)} D$ for the matrix product $BD$, 4-order tensor multiplication $(\mathcal{A}\mathcal{B})_{i_1 i_2 j_1 j_2} = \sum_{k_1, k_2} \mathcal{A}_{i_1 i_2 k_1 k_2} \mathcal{B}_{k_1 k_2 j_1 j_2}$ (`main.tex` lines 390, 571) contracts slots $(3, 4)$ of $\mathcal{A}$ against slots $(1, 2)$ of $\mathcal{B}$. Consequently, under the Section 3 slot-pair convention (`main.tex` line 769, where $A \times_{(s,t)} B$ assigns $(s, t)$ to $B$), $(A \times_{(s,t)} B)(C \times_{(s,t)} D) = (AC) \times_{(s,t)} (BD)$ holds when $\{s, t\} \in \{\{2, 4\}, \{1, 3\}\}$ (where $\{1, 2\}$ and $\{3, 4\}$ each split across the two factors), whereas for the standard outer product $A \times B = A \times_{(3,4)} B$ one obtains $(A \times_{(3,4)} B)(C \times_{(3,4)} D) = \langle B, C \rangle (A \times_{(3,4)} D)$. For $2 \times 2$ real matrices $A = D = I_2$, $B = E_{11}$, and $C = E_{22}$, the left-hand side vanishes while $(AC) \times_{(3,4)} (BD) = E_{22} \times_{(3,4)} E_{11} \ne 0$.
- **Lean counterexamples & amended theorems** (`Papers/arxiv_1908_01131/MatrixDerivatives.lean`):
  - Counterexamples: `tensor4Comp_matTensorProd_ne`, `not_forall_modePair4_tensor4Comp_eq`.
  - Amended theorems: `tensor4Comp_matCrossProd` ($(s, t) = (2, 4)$), `tensor4Comp_matProd13` ($(s, t) = (1, 3)$), and `tensor4Comp_matTensorProd` ($(s, t) = (3, 4)$).

---

### 2. Corollary 2.6(4) (`main.tex` line 540)

- **Source statement**: For invertible $X \in \mathbb{R}^{n \times n}$, item (4) states $\frac{dX^{-1}}{dX} = - X^{-\top} \times X^{-1}$, where unsubscripted $\times$ denotes the standard outer product $(A \times B)_{i_1 i_2 i_3 i_4} = A_{i_1 i_2} B_{i_3 i_4}$ (`main.tex` lines 352–354, 769–770).
- **Mathematical note**: Differentiating $X X^{-1} = I_n$ gives $\frac{\partial (X^{-1})_{i_3 i_4}}{\partial X_{i_1 i_2}} = -(X^{-1})_{i_3 i_1}(X^{-1})_{i_2 i_4} = -(X^{-\top})_{i_1 i_3}(X^{-1})_{i_2 i_4}$, which is the cross tensor product $- X^{-\top} \times_c X^{-1} = - X^{-\top} \times_{(2,4)} X^{-1}$ rather than $- X^{-\top} \times_{(3,4)} X^{-1}$ (just as item (1) on line 537 uses $\times_c$ in $A^\top \times_c B$). At $X = I_2 \in \mathbb{R}^{2 \times 2}$, $(\frac{dX^{-1}}{dX})_{1,2,1,2} = -1$ whereas $(-I_2^{-\top} \times_{(3,4)} I_2^{-1})_{1,2,1,2} = 0$.
- **Lean counterexample & amended theorem** (`Papers/arxiv_1908_01131/MatrixDerivatives.lean`):
  - Counterexample: `matDeriv_inv_one_ne_neg_matTensorProd`.
  - Amended theorem: `matDeriv_inv`.

---

### 3. Lemma 3.2(4), Theorem 4.2(5), & Hypercubic Polynomial Projections (`main.tex` lines 607, 626–629, 892, 906–917, 933)

- **Source statements**: Lemma 3.2 states that for an $m \times n$ random matrix $X$ ($m, n > 1$), standard normality $X \sim \mathcal{N}_{m,n}(0, I_m, I_n)$ is equivalent to (4) $\alpha^\top X \beta \sim \mathcal{N}(0, 1)$ for all unit vectors $\alpha \in S^{m-1}$ and $\beta \in S^{n-1}$ (printed $\beta \in \mathbb{R}^{n-1}$ on line 607; $\beta \in S^{n-1}$ on line 623). Theorem 4.2(5) similarly states that for a 3-order random tensor $\mathcal{Z} \in \mathbb{R}^{n_1 \times n_2 \times n_3}$ ($n_1, n_2, n_3 > 1$), standard normality is equivalent to $\mathcal{Z} \times_1 \alpha^{(1)} \times_2 \alpha^{(2)} \times_3 \alpha^{(3)} \sim \mathcal{N}(0, 1)$ for all $\alpha^{(r)} \in S^{n_r - 1}$, while lines 916–917 and 933 state that a hypercubic tensor $\mathcal{Z} \in \mathcal{T}_{m;n}$ is SND (for $m = 3$) or Gaussian if $\mathcal{Z}\mathbf{x}^m$ is standard normal on $S^{n-1}$ (resp. Gaussian for every $\mathbf{x} \ne 0$).
- **Mathematical note**: In lines 626–629, the proof of $(4) \implies (2)$ reshapes an arbitrary unit vector $\gamma \in S^{mn-1}$ into $A \in \mathbb{R}^{m \times n}$ with $\|A\|_F = 1$ and applies (4) as if every unit Frobenius-norm matrix factored as $\alpha \beta^\top$. When $m = n = 2$, let $(Z_1, Z_2) \sim \mathcal{N}_2(0, I_2)$ and set
  $$X = \begin{pmatrix} Z_1 & Z_2 \\ -Z_2 & Z_1 \end{pmatrix}.$$
  For any $\alpha, \beta \in S^1$, $\alpha^\top X \beta = (\alpha_1\beta_1 + \alpha_2\beta_2)Z_1 + (\alpha_1\beta_2 - \alpha_2\beta_1)Z_2$ is centered Gaussian with variance $(\alpha_1\beta_1 + \alpha_2\beta_2)^2 + (\alpha_1\beta_2 - \alpha_2\beta_1)^2 = \|\alpha\|^2 \|\beta\|^2 = 1$, so $\alpha^\top X \beta \sim \mathcal{N}(0, 1)$, and for every $\mathbf{x} \in \mathbb{R}^2$, $\mathbf{x}^\top X \mathbf{x} = \|\mathbf{x}\|^2 Z_1 \sim \mathcal{N}(0, \|\mathbf{x}\|^4)$ is univariate Gaussian, yet $X$ is not a Gaussian tensor for any Kronecker parameters $(\mathcal{M}, \Sigma_1, \Sigma_2)$ (since $\mathrm{Cov}(X_{11}, X_{22}) = 1$ whereas $\mathrm{Cov}(X_{12}, X_{21}) = -1$). Stacking two independent copies of this $2 \times 2$ construction into a $2 \times 2 \times 2$ tensor likewise satisfies Theorem 4.2(5) and $\mathcal{Z}\mathbf{x}^3 \sim \mathcal{N}(0, 1)$ on $S^1$ without being SND. Equivalence holds when testing inner products against all Frobenius-unit matrices $\mathrm{Tr}(A^\top A) = 1$ (resp. all unit-norm tensors $\|\mathcal{B}\| = 1$), while the forward implications (`hasLaw_bilinear_unit`, `hasLaw_eval_unit`, `hasLaw_assocPoly_unit`, `hasLaw_assocPoly`) and $(1) \iff (2) \iff (3)$ in Lemma 3.2 / $(1) \iff (2) \iff (3) \iff (4)$ in Theorem 4.2 hold unconditionally.
- **Lean counterexamples & amended theorems** (`Papers/arxiv_1908_01131/GaussianMatrices.lean`, `Papers/arxiv_1908_01131/SNDTensors.lean`, `Papers/arxiv_1908_01131/GaussianTensors.lean`):
  - Counterexamples: `brahmaguptaMatrix`, `brahmaguptaMatrix_hasLaw_bilinear_unit`, `brahmaguptaMatrix_not_isSNDMatrix`; `brahmaguptaTensor3`, `brahmaguptaTensor3_hasLaw_eval_unit`, `brahmaguptaTensor3_not_isSNDTensor3`; `brahmaguptaHypercube3`, `brahmaguptaHypercube3_hasLaw_assocPoly_unit`, `brahmaguptaHypercube3_not_isSNDTensor`; `brahmaguptaHypercube2`, `brahmaguptaHypercube2_forall_assocPoly_gaussian_not_isGaussianTensor`.
  - Amended theorems: `isSNDMatrix_iff_isStdNormalVec_matVec`, `isStdNormalVec_matVec_iff_iid_entries`, `IsSNDMatrix.hasLaw_bilinear_unit`, `isSNDMatrix_iff_frobenius_unit`; `isSNDTensor3_iff_forall_modeUnfold`, `isSNDTensor3_iff_stdGaussian`, `isSNDTensor3_iff_iid_entries`, `IsSNDTensor3.hasLaw_eval_unit`, `IsSNDTensor3.hasLaw_assocPoly_unit`, `isSNDTensor3_iff_frobenius_unit`, `IsGaussianTensor.hasLaw_assocPoly`.

---

### 4. Row/Column & Mode-Fiber Marginals vs Joint Kronecker Laws (Eqs. (3.2)–(3.4) & Eq. (4.1); `main.tex` lines 640–655, 698, 923–930, 944–945)

- **Source statements**: Lines 640–655 define $X \sim \mathcal{N}_{n_1,n_2}(M, \Sigma_1, \Sigma_2)$ by the row marginal condition Eq. (3.2) $X_{i\cdot} \sim \mathcal{N}_{n_2}(M_{i\cdot}, \sigma^{(1)}_{ii}\Sigma_2)$ and column marginal condition Eq. (3.3) $X_{\cdot j} \sim \mathcal{N}_{n_1}(M_{\cdot j}, \sigma^{(2)}_{jj}\Sigma_1)$, stating that Eq. (3.4) $\mathrm{vec}(X) \sim \mathcal{N}_{n_1 n_2}(\mathrm{vec}(M), \Sigma_2 \otimes \Sigma_1)$ follows, while line 698 writes $x_{ij} \sim \mathcal{N}(\mu_{ij}, (\sigma^{(1)}_{ii}\sigma^{(2)}_{jj})^2)$. Similarly, Eq. (4.1) (lines 923–930; cf. lines 944–945) characterizes a Gaussian tensor $\mathcal{Z} \sim \mathcal{N}(\mathcal{M}, \Sigma_1, \dots, \Sigma_m)$ by requiring the mode-$k$ fibers $Z^{(k)}(:, 1), \dots, Z^{(k)}(:, m_k)$ to be independent with $Z^{(k)}(:, j) \sim \mathcal{N}(M^{(k)}(:, j), \lambda_k \Sigma_k)$.
- **Mathematical note**: For $n_1 = n_2 = 2$, $M = 0$, and positive definite $\Sigma_1 = \Sigma_2 = I_2$, the random matrix $X = \begin{pmatrix} Z_1 & Z_2 \\ -Z_2 & Z_1 \end{pmatrix}$ has every row distributed as $\mathcal{N}_2(0, I_2)$ and every column distributed as $\mathcal{N}_2(0, I_2)$, yet $\mathrm{vec}(X) \not\sim \mathcal{N}_4(0, I_2 \otimes I_2)$; moreover, the entrywise variance of $\mathrm{vec}(X) \sim \mathcal{N}(\mathrm{vec}(\mu), \Sigma_2 \otimes \Sigma_1)$ is $\sigma^{(1)}_{ii}\sigma^{(2)}_{jj}$ rather than its square. For an $m$-order Gaussian tensor $\mathcal{X} \sim \mathcal{N}_{\mathcal{I}}(\mu, \Sigma_1, \dots, \Sigma_m)$, each mode-$k$ fiber $A^{(k)}(:, J)$ has marginal law $\mathcal{N}(M^{(k)}(:, J), (\prod_{s \ne k} (\Sigma_s)_{J_s, J_s}) \Sigma_k)$, but distinct mode-$k$ fibers have cross-covariance $(\Omega_k)_{J_1, J_2} \Sigma_k$ and are therefore correlated whenever the off-mode covariances $\Sigma_s$ ($s \ne k$) have nonzero off-diagonal entries (witnessed on the strictly positive-definite $2 \times 2 \times 2$ Gaussian tensor `witnessGaussianTensor3`).
- **Lean counterexamples & amended theorems** (`Papers/arxiv_1908_01131/GaussianMatrices.lean`, `Papers/arxiv_1908_01131/GaussianTensors.lean`):
  - Counterexamples: `brahmaguptaMatrix_hasLaw_matRow`, `brahmaguptaMatrix_hasLaw_matCol`, `brahmaguptaMatrix_not_isMatrixGaussian`, `entry_variance_ne_sq_counterexample`, `witnessGaussianTensor3_not_iIndepFun_tensorModeFiber`.
  - Amended theorems: `IsMatrixGaussian.hasLaw_matRow`, `IsMatrixGaussian.hasLaw_matCol`, `IsMatrixGaussian.hasLaw_entry`, `IsGaussianTensor.hasLaw_tensorModeFiber`.

---

### 5. Second Moment, Characteristic-Function Derivatives, & Fourth Moment of Gaussian Matrices (Eq. (3.14), Theorem 3.10, & Corollary 3.11; `main.tex` lines 751–752, 805–808, 841)

- **Source statements**:
  1. Eq. (3.14) (lines 751–752) writes $\mathbb{E}[x_{i_1 i_2} x_{i_3 i_4}] = \mathrm{cov}(X_{i_1 i_2}, X_{i_3 i_4})$ for general $\mu$, and Theorem 3.10(2) (lines 805–806) writes $\phi'' = -\phi[\mu^{[2]} + \Sigma_1 \times \Sigma_2 - \Sigma_1^{[2]} T^{[2]} \Sigma_2^{[2]} + \mathrm{i}(I_{n_1} \times \Sigma_1)(\mu \times T + T \times \mu)(I_{n_2} \times \Sigma_2)]$.
  2. Theorem 3.10(3)–(4) (lines 807–808) write $\phi^{(3)} = A \times_{(3,6)} \phi'' + \phi(A \times A)'$ and $\phi^{(k+1)} = \sum_{i+j=k} A^{(i)} \times_{(3,6)} \phi^{(j)} + \sum_{i+j=k-1} \phi^{(i)} \times_{(2,5)} A^{(j)}$.
  3. Corollary 3.11(3) (line 841) writes $m_4[\mathbf{X}] = \Sigma_1 \times_{(2,4)} \Sigma_2 \times_{(5,7)} \Sigma_1 \times_{(6,8)} \Sigma_2 + \Sigma_1 \times_{(2,4)} \Sigma_2 \times_{(3,7)} \Sigma_1 \times_{(6,8)} \Sigma_2 + \Sigma_1 \times_{(2,6)} \Sigma_2 \times_{(5,7)} \Sigma_1 \times_{(4,8)} \Sigma_2$.
- **Mathematical notes**:
  1. Under the grouped-index convention $(\phi^{(k)}(T))_{i_1 \dots i_k j_1 \dots j_k} = \frac{\partial^k \phi}{\partial T_{i_1 j_1} \cdots \partial T_{i_k j_k}}$ (`main.tex` lines 781, 829, 846), $\mathbb{E}[X_{i_1 j_1} X_{i_2 j_2}] = \mu_{i_1 j_1}\mu_{i_2 j_2} + \mathrm{cov}(X_{i_1 j_1}, X_{i_2 j_2})$ (witnessed at $n_1 = n_2 = 2$, $\mu = \Sigma_1 = \Sigma_2 = I_2$, where $\mathbb{E}[X_{11}^2] = 2 \ne 1 = \mathrm{cov}(X_{11}, X_{11})$); in Theorem 3.10(2), the outer-product power is $\cdot^{(2)} = \cdot \times_c \cdot$ (as in line 829 of the proof), and $(\Sigma_1 T \Sigma_2) \times_c \mu$ factors as $(\Sigma_1 \times_c I_{n_1})(T \times_c \mu)(\Sigma_2 \times_c I_{n_2})$ rather than $(I_{n_1} \times_c \Sigma_1)(T \times_c \mu)(I_{n_2} \times_c \Sigma_2)$ (witnessed at $n_1 = n_2 = 2$, $\Sigma_1 = \mathrm{diag}(1, 2)$, $\Sigma_2 = I_2$, $\mu = E_{11}$, $T = E_{22}$).
  2. In Theorem 3.10(3), $A(T)_{i_1 j_1}$ occupies slots $(1, 4)$ rather than $(3, 6)$. In Theorem 3.10(4), for $n_1 = n_2 = 1$, $\mu = 0$, $\Sigma_1 = \Sigma_2 = 1$, the printed formula gives $-e^{-1/2} \ne 0 = \phi''(1)$ at $k = 1, T = 1$ and $1 \ne 3 = \phi^{(4)}(0)$ at $k = 3, T = 0$; since $A(T)$ is affine ($A'' = 0$), multivariate Leibniz differentiation of $\phi' = A \phi$ yields an exact two-step recursion summing over the $k$ contraction partners of $(i_1, j_1)$.
  3. In Corollary 3.11(3), for $X \sim \mathcal{N}_{2,2}(0, I_2, I_2)$, all three printed terms vanish at $((1,1),(2,2),(1,1),(2,2))$ whereas $\mathbb{E}[X_{11}^2 X_{22}^2] = 1$, because the second and third terms mix row and column Wick matchings and omit the $(1 \leftrightarrow 4), (2 \leftrightarrow 3)$ matching $\Sigma_1 \times_{(2,8)} \Sigma_2 \times_{(3,5)} \Sigma_1 \times_{(4,6)} \Sigma_2$.
- **Lean counterexamples & amended theorems** (`Papers/arxiv_1908_01131/GaussianMatrixMoments.lean`):
  - Counterexamples: `matSecondMomentTensor_ne_covariance_counterexample`, `matKDiffScalar_two_misfactored_counterexample`, `matKDiffScalar_three_prod36_counterexample`, `matKDiffScalar_twoSum_counterexample_k1`, `matKDiffScalar_twoSum_counterexample_k3`, `matBoxMoment_four_printedSum_counterexample`.
  - Amended theorems: `IsMatrixGaussian.matSecondMomentTensor_eq`, `IsMatrixGaussian.matSecondMomentTensor_zero_mean_eq_covariance`, `IsMatrixGaussian.matKDiffScalar_two_eq`, `IsMatrixGaussian.matKDiffScalar_three_eq`, `IsMatrixGaussian.matKDiffScalar_succ_succ`, `IsMatrixGaussian.matParenMoment_four_zero_mean`, `IsMatrixGaussian.matBoxMoment_four_zero_mean_eq_matFourFactorProd`.

---

### 6. Mode-Product Covariance Transpose & Mean Shift in Section 4 (Theorem 4.5 & Conjecture 4.6; `main.tex` lines 358, 947–958)

- **Source statements**: Under the right mode-$k$ product $(\mathcal{A} \times_k B)_{i_1 \dots i_m} = \sum_j A_{i_1 \dots j \dots i_m} B_{j i_k}$ (cf. `main.tex` line 358 for $\mathcal{A} \times_4 B$), Theorem 4.5 (`main.tex` lines 947–953) writes $\mathcal{Y} = \mathcal{M} + \mathcal{X} \times_1 U_1 \times_2 U_2 \times_3 U_3$ and states that the resulting tensor (printed $\mathcal{A}$ on line 951) follows a Gaussian distribution with mode covariances $\Sigma_k = U_k U_k^\top$ (line 952). Conjecture 4.6 (`main.tex` lines 955–958) states that $\mathcal{Y} \sim \mathcal{N}_{m;n}(\mathcal{M}, \Sigma_1, \dots, \Sigma_m)$ iff there exist matrices $U_k$ and SND $\mathcal{X}$ such that $\mathcal{Y} = \mathcal{X} \times_1 U_1 \cdots \times_m U_m$, omitting both the mean term $\mathcal{M} + \cdots$ and the covariance link $\Sigma_k = U_k^\top U_k$.
- **Mathematical note**: For $n_1 = n_2 = n_3 = 2$, $U_k = \begin{pmatrix} 1 & 1 \\ 0 & 0 \end{pmatrix}$, and standard normal $\mathcal{Z} \in \mathcal{T}_{3;2}$, one has $U_k U_k^\top = \begin{pmatrix} 2 & 0 \\ 0 & 0 \end{pmatrix}$, whereas $\mathcal{Z} \times_1 U_1 \times_2 U_2 \times_3 U_3$ has mode covariances $U_k^\top U_k = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix} \ne U_k U_k^\top$. Similarly, when $\mathcal{M} \ne 0$, $\mathbb{E}[\mathcal{X} \times_1 U_1 \cdots \times_m U_m] = 0 \ne \mathcal{M}$. With $\Sigma_k = U_k^\top U_k$ and $\mathcal{Y} \stackrel{d}{=} \mathcal{M} + \mathcal{X} \times_1 U_1 \cdots \times_m U_m$ (in particular taking symmetric square roots $U_k = \Sigma_k^{1/2}$, which satisfy both $U_k^\top U_k = \Sigma_k$ and $U_k U_k^\top = \Sigma_k$), Theorem 4.5 and the $m$-order characterization in Conjecture 4.6 hold in full generality without requiring square or nonsingular $U_k$.
- **Lean counterexamples & amended theorems** (`Papers/arxiv_1908_01131/GaussianTensors.lean`):
  - Counterexamples: `not_isGaussianTensor_of_mul_transpose_only`, `not_isGaussianTensor_multiModeRight_of_mean_ne`.
  - Amended theorems: `IsSNDTensor.isGaussianTensor_multiModeRight`, `IsSNDTensor3.isGaussianTensor_multiModeRight`, `isGaussianTensor_three_iff_exists_snd3`, `isGaussianTensor_iff_exists_snd_multiModeRight`.

## Source & Attribution

- **Title**: *Random Tensors and their Normal Distributions*
- **Author(s)**: Changqing Xu, Kaijie Xu
- **Copyright**: Copyright © 2019 Changqing Xu, Kaijie Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1908.01131 (`arXiv:1908.01131v3`, submitted 2019-08-03); arXiv math.ST (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Mathematical Scope

This directory contains a Lean 4 formalization of `arXiv:1908.01131v3` (*"Random Tensors and their Normal Distributions"*), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No custom axioms, external pillar axioms, or unproven conjecture hypotheses are used.

The paper develops tensor-valued calculus for multivariate and matrix-variate functions and extends the matrix-variate normal distribution $\mathcal{N}_{n_1,n_2}(M, \Sigma_1, \Sigma_2)$ to third-order and general $m$-order random tensors $\mathcal{X} \sim \mathcal{N}_{\mathcal{I}}(\mu, \Sigma_1, \dots, \Sigma_m)$ via Kronecker covariance structures, mode-$k$ matricizations, multi-mode Tucker contractions, probability density functions with respect to Lebesgue measure, high-order characteristic-function derivatives, and Wick/Isserlis moment formulas.

All definitions, lemmas, propositions, theorems, corollaries, and Conjecture 4.6 across Sections 1–4 of the compiled TeX source are formalized inside `namespace Papers.arxiv_1908_01131` on Mathlib's measure-theoretic probability, characteristic-function, matrix, and Fréchet derivative carriers together with `PaperLib.LinearAlgebra.TensorProduct.RealTensor`. Statement discrepancies in `arXiv:1908.01131v3` (such as rank-1 bilinear/trilinear and polynomial projections vs Frobenius-unit testing for normality in dimensions $\ge 2$, row/column and mode-fiber marginals vs joint Kronecker laws, slot-pair restrictions in 4-tensor products, index-pairing / Leibniz terms in higher-order Gaussian matrix moments, and the covariance transpose / mean shift in Section 4) are documented in `## Formalization Notes` alongside both compiling counterexamples and amended statements.

---

## Section-to-Module Mapping

| Paper Section | Lean Module | Mathematical Contents |
|:--- |:--- |:--- |
| Section 1 (`main.tex` ll. 234–338) | `Papers/arxiv_1908_01131/TensorMoments.lean` | Hypercubic, symmetric, PSD, positive-definite, and copositive tensors; associated homogeneous polynomials $f_{\mathcal{A}}(\mathbf{x}) = \mathcal{A}\mathbf{x}^m$ (Eq. (1.1)); mode-$k$ slices and unfoldings; high-order differentiation tensors $\mathcal{H}^k(\mathbf{y}, \mathbf{x})$ (Eqs. (1.3)–(1.4)); vector characteristic functions, raw/central $k$-moments (Eqs. (1.2), (1.5)), and Lemma 1.1 (`vecMoment_eq_charFun_kDiff_zero`) |
| Section 2 (`main.tex` ll. 340–574) | `Papers/arxiv_1908_01131/MatrixDerivatives.lean` | Slot-pair outer products $A \times_{(s,t)} B$, standard/cross products $\times$ and $\times_c$, commutation tensor $\mathcal{K}_{m,n}$, matrix-tensor contractions, mode-$k$ products, recursive powers $A^{[k]}$ and $A^{(k)}$, Proposition 2.1 (Eq. (2.1)), Corollary 2.2, 4-order matrix derivatives $\frac{dY}{dX}$, chain rules (Lemmas 2.3–2.4, Eqs. (2.6)–(2.8)), Theorem 2.5, and Corollary 2.6 |
| Section 3, Part 1 (`main.tex` ll. 576–716) | `Papers/arxiv_1908_01131/GaussianMatrices.lean` | Unit-sphere Kronecker norms, column-stacking vectorization, Lemma 3.1 (`isStdNormalVec_iff_unit_inner`), SND matrices and Lemma 3.2, SND Lebesgue density and characteristic function (Proposition 3.3), matrix-variate Gaussian laws `IsMatrixGaussian` (Eqs. (3.2)–(3.4)), affine invariance (Lemma 3.4), SND factorizations (Lemma 3.5, Eq. (3.5)), positive-definite Lebesgue density and characteristic function (Corollary 3.6, Eqs. (3.6)–(3.9)), and submatrix Gaussianity (Corollary 3.7, Eq. (3.10)) |
| Section 3, Part 2 (`main.tex` ll. 717–865) | `Papers/arxiv_1908_01131/GaussianMatrixMoments.lean` | Gaussian vector and matrix moments $m_k[X]$ and $M_k[X]$, SND second-moment identity (Lemma 3.8, Eqs. (3.11)–(3.14)), 8-order 4-factor and $(p+q)$-order / cross tensor products, complex matrix derivatives of $A(T) = \mathrm{i}\mu - \Sigma_1 T \Sigma_2$ (Lemma 3.9, Eqs. (3.15)–(3.16)), characteristic-function derivatives and all-order Leibniz recursion (Theorem 3.10, Eq. (3.17)), vanishing odd moments, and Wick/Isserlis fourth moments (Corollary 3.11) |
| Section 4, Part 1 (`main.tex` ll. 868–988) | `Papers/arxiv_1908_01131/SNDTensors.lean` | Mode fibers, 3-order SND tensors (Definition 4.1), mode-unfolding / vectorization / i.i.d.-entry equivalences and Frobenius-unit characterization (Theorem 4.2, Corollary 4.3), general $m$-order SND tensors, Lebesgue probability density, and characteristic function $\exp(-\frac{1}{2}\langle\mathcal{T},\mathcal{T}\rangle)$ (Theorem 4.8) |
| Section 4, Part 2 (`main.tex` ll. 923–967) | `Papers/arxiv_1908_01131/GaussianTensors.lean` | General $m$-order Gaussian tensors `IsGaussianTensor`, mode-$k$ fiber marginals (Eq. (4.1)) and unfolding characterizations (Theorems 4.4 and 4.7), 3-order and $m$-order affine SND characterizations (Theorem 4.5 and Conjecture 4.6), auxiliary multi-mode contractions, $2m$-order tensor operator adjoint identities, general Gaussian characteristic function $\exp(\mathrm{i}\langle\mathcal{T},\mu\rangle - \frac{1}{2}\langle\mathcal{T}^{[2]},\Sigma\rangle)$, and non-degenerate $2 \times 2 \times 2$ witness `witnessGaussianTensor3` |

---

## Verification

From the package root, build the formalization with:

```bash
lake build --no-ansi -q Papers_arxiv_1908_01131
```
