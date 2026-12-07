# Inverse Norm Estimation of Perturbed Laplace Operators (`arXiv:1910.02200`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kouta Sekine, Kazuaki Tanaka, and Shin'ichi Oishi, *Inverse norm
estimation of perturbed Laplace operators and corresponding eigenvalue problems*
(`arXiv:1910.02200v2`, 2021-03-30 revision; DOI: `10.1016/j.camwa.2021.12.002`), proving all
theoretical results unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

The notes below record mathematical formula discrepancies in the compiled LaTeX source of
Kouta Sekine, Kazuaki Tanaka, and Shin'ichi Oishi, *Inverse norm estimation of perturbed Laplace
operators and corresponding eigenvalue problems* (`arXiv:1910.02200v2`, 2021-03-30 revision,
`main.tex`) identified during formalization, together with
compiling counterexamples on the paper's function spaces and the corrected forms proved in Lean 4.

### 1. Inner-product space subscript in Remark 2.2 (`main.tex`, Section 2, line 397)

- **Compiled statement (`arXiv:1910.02200v2`, 2021-03-30 revision, Section 2, Remark 2.2, line 397)**:
  When expanding the left-hand side of equation (7)
  ($(T^* u, T^* v)_X = \lambda' (u, v)_X$), the text writes
  $$(T^* u, T^* v)_{V} = (u, v)_{V} - (A^{\frac{1}{2}} u, Q A^{-\frac{1}{2}} v)_{X} - (Q A^{-\frac{1}{2}} u, A^{\frac{1}{2}} v)_{X} + (Q A^{-\frac{1}{2}} u, Q A^{-\frac{1}{2}} v)_{X},$$
  attaching the subscript $V$ rather than $X$ to $(T^* u, T^* v)$.
- **Note**:
  By definition $T^* = A^{\frac{1}{2}} - Q A^{-\frac{1}{2}}$ maps $V$ into $X$, not $V$ (since
  $Q \in \mathcal{B}(X)$). Even for $u \in V$ such that $T^* u \in V$, the right-hand side equals
  $(T^* u, T^* v)_X$ rather than $(T^* u, T^* v)_V$.
- **Compiling counterexample**:
  In `Papers/arxiv_1910_02200/LotkaVolterraExample.lean`,
  `Papers.arxiv_1910_02200.erratum_remark22_inner_Tstar_V_ne_X` instantiates the paper's spaces
  $V = (H^1_0((0, 1)^2))^2$ and $X = (L^2((0, 1)^2))^2$ with $Q = 0$ and the first eigenmode
  witness $w \in V \setminus \{0\}$, setting $u = A^{-\frac{1}{2}} w \in V$. Then
  $T^* u = A^{\frac{1}{2}} u = J w \in V$ and $\langle T^* u, T^* u \rangle_X = \|u\|_V^2$,
  whereas $\|w\|_V^2 = 2\pi^2 \|u\|_V^2 \neq \|u\|_V^2$.
- **Adjusted formulation formalized**:
  `Papers.arxiv_1910_02200.inner_opTStar_apply` (`Papers/arxiv_1910_02200/EigenvalueNorm.lean`)
  proves the identity with the $X$-inner product $\langle T^* u, T^* v \rangle_X$ on the left-hand
  side, matching equation (7).

### 2. Omitted additive constant `4 +` in the inline definition of `Q` (`main.tex`, Section 4, line 722)

- **Compiled statement (`arXiv:1910.02200v2`, 2021-03-30 revision, Section 4, line 722)**:
  Immediately after displaying the Fréchet derivative matrix $Q$ in equation (23)
  (lines 714–720) with $(2, 2)$ entry $4 + 4\hat{u} - 2\hat{v}$, the inline action formula writes
  $$Q : X \ni (u, v)^T \mapsto (6 - 2\hat{u} + 2\hat{v})u + 2\hat{u}v,\; 4\hat{v}u + (4\hat{u} - 2\hat{v})v)^T \in X,$$
  omitting the leading `4 +` in the second component (as well as the opening parenthesis).
- **Note**:
  For the Lotka–Volterra reaction system (22), the second component
  is $f_2(u, v) = 4v + 4uv - v^2$, whose partial derivative with respect to $v$ at
  $(\hat{u}, \hat{v})$ is $\partial_v f_2(\hat{u}, \hat{v}) = 4 + 4\hat{u} - 2\hat{v}$, not
  $4\hat{u} - 2\hat{v}$.
- **Compiling counterexample**:
  In `Papers/arxiv_1910_02200/LotkaVolterraExample.lean`,
  `Papers.arxiv_1910_02200.erratum_lotkaVolterra_inline_Q_ne_frechet` constructs the operator
  defined by the line-722 formula on $X = (L^2((0, 1)^2))^2$ for $\hat{u} = \hat{v} = \tfrac{1}{4}$
  and proves that it is not equal to the true Fréchet derivative operator `lotkaVolterraFrechetOp`
  from equation (23).
- **Adjusted formulation formalized**:
  `Papers.arxiv_1910_02200.hasFDerivAt_lotkaVolterraRHS`,
  `Papers.arxiv_1910_02200.lotkaVolterraFrechetMatrix`, and
  `Papers.arxiv_1910_02200.lotkaVolterraFrechetMatrix_one_one`
  (`Papers/arxiv_1910_02200/LotkaVolterraExample.lean`) formalize the exact Fréchet derivative
  matrix (23) with $(2, 2)$ entry $4 + 4\hat{u} - 2\hat{v}$.

## Source & Attribution

- **Title**: *Inverse norm estimation of perturbed Laplace operators and corresponding eigenvalue problems*
- **Author(s)**: Kouta Sekine, Kazuaki Tanaka, Shin'ichi Oishi
- **Copyright**: Copyright © 2019 Kouta Sekine, Kazuaki Tanaka, Shin'ichi Oishi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1910.02200 (`arXiv:1910.02200v2`, updated 2021-03-30); DOI: https://doi.org/10.1016/j.camwa.2021.12.002; Computers & Mathematics with Applications, 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Axiom footprint**: Every declaration in `Papers.arxiv_1910_02200` and its supporting `PaperLib`
  modules is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
  zero custom axioms.
- **Canonical carriers**:
  - Real Hilbert spaces $V$ ($H^1_0(\Omega)^m$) and $X$ ($L^2(\Omega)^m$) with a compact,
    injective, dense-range embedding $J \in \mathcal{B}(V, X)$ (`J : V →L[ℝ] X`,
    `IsCompactOperator J`, `DenseRange J`, `Function.Injective J`, `¬ FiniteDimensional ℝ X`),
    instantiated concretely on $\Omega = (0, 1)^2$ via `Sobolev.DirichletProdSpace`,
    `Sobolev.L2ProdSpace`, `Sobolev.dirichletProdValueL`, and `Sobolev.l2MatrixMulOp`
    (`PaperLib.Analysis.Sobolev.DirichletProduct`).
  - Spectral decomposition, Rayleigh–Ritz matrices, Liu's a priori eigenvalue inclusion, and
    Temple–Lehmann–Goerisch spectral-gap bounds via
    `PaperLib.Analysis.Spectral.RitzSpectrum` and
    `PaperLib.Analysis.Spectral.LiuBounds`.
  - Legendre polynomial basis functions and Sturm–Liouville ODEs via
    `PaperLib.Analysis.Approximation.LegendreProjection` and
    `PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre`.
- **Numerical example boundary (Section 4, Tables 1–2)**: The C++ verified-computing enclosures
  produced by the external `kv` and `VCP` interval-arithmetic libraries for the 40-mode
  approximate solution $(\hat{u}, \hat{v}) \in V_h^{40}$ and matrix eigenvalues at $N = 60, 80, 100$
  are parameterized as explicit certified lower-bound hypotheses in
  `lotkaVolterra_inverse_norm_le_of_lowerBound` and `lotkaVolterra_inverse_norm_le_of_temple`,
  accompanied by an unconditional non-degenerate PDE witness `lotkaVolterra_concrete_nondeg_witness`
  on $\Omega = (0, 1)^2$.
- **Formalization notes**: Two formula discrepancies in `arXiv:1910.02200v2` (2021-03-30 revision:
  Remark 2.2 inner-product subscript and Section 4 inline formula for $Q$) are documented with
  compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_1910_02200/Defs.lean`: Spectral decomposition of $A^{-1}$, fractional powers
  $A^{-1/2} \in \mathcal{B}(X)$ (`invSqrtOp : X →L[ℝ] X`) and $A^{1/2} : V \xrightarrow{\sim} X$
  (`sqrtEquiv : V ≃ₗᵢ[ℝ] X`), domain $\mathcal{D}(A)$ (`domA`, `applyA`), perturbed operator
  $L = A - Q$ (`perturbedOp`), auxiliary operators $T = A^{1/2} - A^{-1/2} Q^*|_V$ (`opT`) and
  $T^* = A^{1/2} - Q A^{-1/2}|_V$ (`opTStar`), quadratic inner-product expansion
  (`inner_opT_apply`), and bounded inverse $L^{-1} \in \mathcal{B}(X, V)$
  (`perturbedInvOp : X →L[ℝ] V`).
- `Papers/arxiv_1910_02200/EigenvalueNorm.lean`: Eigenvalue problem (4) (`IsEigPairT`,
  `IsMinimalEigvalT`), variational existence (`exists_minimalEigPairT_of_pos_bound`),
  **Theorem 2.1** (`bijective_perturbedOp_of_minimalEigvalT_pos`, `eig_inverse_norm1`),
  **Remark 2.2** (`inner_opTStar_apply`, `eig_prob2_iff_eig_probL`), and **Appendix Theorem A.1**
  (`IsMinimalEigvalTStar`, `bijective_perturbedOp_of_minimalEigvalTStar_pos`, `eig_inverse_norm2`).
- `Papers/arxiv_1910_02200/LowerBound.lean`: Ritz projection $R_h$ (`ritzProjV`), approximate
  variational problem (10) (`approxBilinForm`), **Lemma 3.1** (`transform_infinit_eigenvalue`),
  discrete matrix pencil equivalence (11)–(12) (`forall_approxBilinForm_eq_iff_matrix_pencil`),
  shifted inner product $M_\sigma$ (`shiftedBilinForm`, `isCoercive_shiftedBilinForm`),
  projection constant $C_{M_\sigma}$ (`constantCMs`, `norm_sub_ritzProj_shiftedBilinForm_le`),
  **Theorem 3.2** (`computed_eigenvalue_inclusion`), and **Remark 3.3**
  (`pos_lowerBound_of_computed_theorem`, `temple_lower_bound_shifted`, `temple_opT_lower_bound`).
- `Papers/arxiv_1910_02200/LotkaVolterraExample.lean`: Section 4 Lotka–Volterra system on
  $\Omega = (0, 1)^2$, Poincaré constant $C_p = 1/(\sqrt{2}\pi) \in (0.2250, 0.2251)$, Legendre
  modal basis $\psi_i$ (`lotkaLegendreModal1D`, `integral_deriv_lotkaLegendreModal1D_mul`),
  Fréchet derivative matrix multiplier $Q(\hat{u}, \hat{v})$ (`lotkaVolterraFrechetOp`,
  `symm_lotkaVolterraFrechetOp_bound`), inverse norm certifications
  (`lotkaVolterra_inverse_norm_le_of_lowerBound`, `lotkaVolterra_inverse_norm_le_of_temple`),
  non-degenerate witness (`lotkaVolterra_concrete_nondeg_witness`), and formalization notes
  counterexamples.
