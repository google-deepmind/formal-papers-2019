# Generalized Watson Transforms II: The Complementary Series of $\mathrm{GL}(2, \mathbb{R})$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Qifu Zheng, *"Generalized Watson Transforms II: The Complementary Series of $\mathrm{GL}(2, \mathbb{R})$"* (`arXiv:1901.06004v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical and typographical discrepancies identified in the compiled LaTeX source (`main.tex`) of Qifu Zheng, *"Generalized Watson Transforms II: The Complementary Series of $\mathrm{GL}(2, \mathbb{R})$"* (`arXiv:1901.06004v1`), together with their Lean 4 counterexamples in `Papers/arxiv_1901_06004/ErrataCounterexamples.lean` and the sharp statements formalized in the main modules.

---

### 1. Integrand Typo on the Right-Hand Side of Pitt's Inequality (Section 4, Theorem 4.1)

- **Source location**: `main.tex`, Section 4, Theorem 4.1 (Eq. (4.1), lines 167–175).
- **Note**: Eq. (4.1) prints $|\hat{f}(x)|^2$ on both sides:
  $$\int_{-\infty}^{\infty} |\hat{f}(x)|^2 |x|^{-s}\,dx \le C \int_{-\infty}^{\infty} |\hat{f}(x)|^2 |x|^{s}\,dx.$$
  Testing on the family of rescaled Gaussians $f_a(x) = e^{-a x^2 / 2} \in H_s \cap L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ ($a > 0$), whose Fourier transforms are $\hat{f}_a(x) = \sqrt{2\pi / a}\,e^{-x^2 / (2a)}$, gives
  $$\int_{-\infty}^{\infty} |\hat{f}_a(x)|^2 |x|^{-s}\,dx = 2\pi a^{-(1+s)/2} \int_{-\infty}^{\infty} e^{-u^2} |u|^{-s}\,du, \qquad \int_{-\infty}^{\infty} |\hat{f}_a(x)|^2 |x|^{s}\,dx = 2\pi a^{-(1-s)/2} \int_{-\infty}^{\infty} e^{-u^2} |u|^{s}\,du,$$
  so the ratio of the left-hand side to the right-hand side scales as $a^{-s} \to \infty$ as $a \to 0^+$.
- **Lean counterexample**: `Papers.arxiv_1901_06004.not_pitt_inequality_with_fourier_rhs` in `Papers/arxiv_1901_06004/ErrataCounterexamples.lean`.
- **Formalized statement**: Replacing $|\hat{f}(x)|^2$ on the right-hand side by $|f(x)|^2$ (as used in the proof of Lemma 4.2, line 191) yields the valid weighted $L^2$ Pitt inequality formalized in `PittInequality.lean` (`pitt_lintegral_inequality`, `pitt_fourier_inequality_of_lp`, `pitt_angularFourierIntegral_inequality`).

---

### 2. Fourier Transform Constants for $\lambda$ and $\mu$ (Section 4, Proof of Lemma 4.2)

- **Source location**: `main.tex`, Section 4, proof of Lemma 4.2 (line 197).
- **Note**: For $\lambda(x) = e^{-x^2/2}$ and $\mu(x) = x e^{-x^2/2}$, the text states $\mathcal{F}\lambda = \mu$ and $\mathcal{F}\mu = -i\mu$. Under the convention $(\mathcal{F}f)(x) = \int_{-\infty}^\infty e^{-ixy} f(y)\,dy$, the exact images are $\mathcal{F}\lambda = \sqrt{2\pi}\,\lambda$ (which is even, whereas $\mu$ is odd, and $(\mathcal{F}\lambda)(0) = \sqrt{2\pi} \ne 0 = \mu(0)$) and $\mathcal{F}\mu = -i\sqrt{2\pi}\,\mu$.
- **Lean counterexample**: `Papers.arxiv_1901_06004.angularFourierIntegral_gaussianFun_ne_hermiteOneFun` and `Papers.arxiv_1901_06004.angularFourierIntegral_hermiteOneFun_ne_neg_I_mul` in `Papers/arxiv_1901_06004/ErrataCounterexamples.lean`.
- **Formalized statement**: The corrected eigenfunction identities $\mathcal{F}\lambda = \sqrt{2\pi}\,\lambda$ and $\mathcal{F}\mu = -i\sqrt{2\pi}\,\mu$ are proved in `RhoDenseAndBorel.lean` (`angularFourierIntegral_gaussianFun`, `angularFourierIntegral_hermiteOneFun`) and preserve the dilation spans used in Lemma 4.2.

---

### 3. Properness of the Dense Image $\mathcal{F}(V_s) \subsetneq H_s$ for $s \in [1/2, 1)$ (Section 4, Lemma 4.2)

- **Source location**: `main.tex`, Section 4, proof of Lemma 4.2 (Eq. (4.2), lines 213–218).
- **Note**: From the continuity of $\mathcal{F} : V_s \to H_s$ and the density of $\mathcal{F}(V_s)$ in $H_s$, the proof infers equality $\mathcal{F}V_s = H_s$ and concludes $\mathcal{F}^{-1} f \in V_s$ for every $f \in H_s$. Because $V_s$ and $H_s$ have inequivalent norms, a continuous injective map with dense range need not be surjective. Specifically, for $s = 1/2 \in (0, 1)$, the indicator function $g_0 = \mathbf{1}_{[-1, 1]}$ belongs to $H_{1/2} \cap L^1(\mathbb{R}) \cap L^2(\mathbb{R})$, while its unique $L^2$ inverse angular Fourier transform is $(\mathcal{F}^{-1}g_0)(y) = \frac{\sin y}{\pi y}$, which fails to lie in $V_{1/2} = L^2(\mathbb{R}, (1 + y^2)^{1/2}\,dy)$ because $\int_{\mathbb{R}} \frac{\sin^2 y}{\pi^2 y^2} (1 + y^2)^{1/2}\,dy = \infty$.
- **Lean counterexample**: `Papers.arxiv_1901_06004.exists_mem_weightedL2H_not_mem_range_fourierVToH` in `Papers/arxiv_1901_06004/ErrataCounterexamples.lean`.
- **Amended construction**: The operator $\mathcal{F}_{V \to H} : V_s \toL[\mathbb{C}] H_s$ is continuous, injective, and has dense image (`fourierVToH`, `injective_fourierVToH`, `denseRange_fourierVToH` in `RhoDenseAndBorel.lean`), so $\mathcal{F}_{V \to H} \circ \pi_s(g) \circ \mathcal{F}_{V \to H}^{-1}$ is well-defined on the dense $\pi_s$-invariant subspace $\mathcal{F}_{V \to H}(V_s) \subseteq H_s$ and extends uniquely by continuity along the Bruhat generators $Q \cup \{p\}$ to the unitary representation $\rho_s$ on all of $H_s$ (`Unitarity.lean`, `rhoRep`, `rhoRep_comp_fourierVToH`, `isUnitary_rhoRep`).

---

### 4. Exponent in the Odd Bessel-Potential Kernel $\psi_s$ (Section 5, Lemma 5.4)

- **Source location**: `main.tex`, Section 5, Lemma 5.4 (Eq. (5.4), line 354).
- **Note**: Lemma 5.4 defines
  $$\psi_s(x) = \int_{-\infty}^{\infty} y e^{-ixy} (1 + y^2)^{-(s+1)/2}\,dy$$
  for $0 < \mathrm{Re}(s) < 1$. For $0 < \mathrm{Re}(s) < 1$, the integrand $y (1 + y^2)^{-(s+1)/2}$ decays only like $|y|^{-\mathrm{Re}(s)}$ as $|y| \to \infty$, so it is neither Lebesgue integrable on $\mathbb{R}$ nor an element of $V_{\mathrm{Re}(s)} = L^2(\mathbb{R}, (1 + y^2)^{\mathrm{Re}(s)}\,dy)$ (since $|y|^2 |1 + y^2|^{-(\mathrm{Re}(s)+1)} (1 + y^2)^{\mathrm{Re}(s)} = \frac{y^2}{1 + y^2} \to 1$), and it is not an eigenfunction of $\pi_s(p)$.
- **Lean counterexample**: `Papers.arxiv_1901_06004.not_integrable_paperPsiIntegrand` and `Papers.arxiv_1901_06004.not_memLp_paperPsiIntegrand_measureV` in `Papers/arxiv_1901_06004/ErrataCounterexamples.lean`.
- **Formalized statement**: Replacing the exponent $-(s+1)/2$ by $-(s+3)/2$ defines the odd Bessel-potential preimage $y (1 + y^2)^{-(s+3)/2} \in L^1(\mathbb{R}) \cap V_{\mathrm{Re}(s)}$, which satisfies $\pi_s(p) g = -g$ for real $s \in (0, 1)$ and has angular Fourier transform
  $$\tilde{\psi}_s(x) = \int_{-\infty}^{\infty} y e^{-ixy} (1 + y^2)^{-(s+3)/2}\,dy = -\frac{i x}{s + 1}\,\phi_s(x) \in H_{\mathrm{Re}(s)}^-.$$
  Its $D$-orbit $\{R^-(\gamma)\tilde{\psi}_s : \gamma \in D\}$ spans a dense subspace of $H_{\mathrm{Re}(s)}^-$ with real diagonal matrix coefficients (`BesselCyclic.lean`, `psiRepairedPreimageFun`, `piCompRep_weylElement_psiRepairedPreimageVec`, `psiRepairedFunc`, `psiRepairedOddVec`, `dense_span_diagRepOdd_psiRepaired`).

## Source & Attribution

- **Title**: *Generalized Watson Transforms II: The Complementary Series of $\mathrm{GL}(2, \mathbb{R})$*
- **Author(s)**: Qifu Zheng
- **Copyright**: Copyright © 2019 Qifu Zheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1901.06004 (`arXiv:1901.06004v1`); arXiv `math.RT` (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

For a real parameter $s \in (0, 1)$, the spherical non-unitary principal series representation $\pi_s$ of $G = \mathrm{GL}(2, \mathbb{R})$ acts on the weighted Hilbert space $V_s = L^2(\mathbb{R}, (1 + x^2)^s\,dx)$ by
$$(\pi_s(g) f)(x) = |\det g|^{(s+1)/2} |a + x b|^{-(s+1)} f\!\left(\frac{c + x d}{a + x b}\right), \qquad g = \begin{bmatrix} a & c \\ b & d \end{bmatrix} \in \mathrm{GL}(2, \mathbb{R}).$$
Using Pitt's weighted $L^2$ Fourier inequality, the angular Fourier transform $(\mathcal{F}f)(x) = \int_{\mathbb{R}} e^{-ixy} f(y)\,dy$ defines a bounded injective operator $\mathcal{F}_{V \to H} : V_s \toL[\mathbb{C}] H_s$ with dense image into $H_s = L^2(\mathbb{R}, |x|^{-s}\,dx)$. Because $\mathcal{F}_{V \to H}(V_s)$ is a proper dense subspace of $H_s$ for $s \in [1/2, 1)$ (see `## Formalization Notes`), the complementary series representation $\rho_s$ on $H_s$ is constructed by extending $\mathcal{F}_{V \to H} \circ \pi_s(g) \circ \mathcal{F}_{V \to H}^{-1}$ continuously from $\mathcal{F}_{V \to H}(V_s)$ to $H_s$ along the Bruhat generators $Q \cup \{p\}$, where $Q$ is the upper-triangular Borel subgroup and $p = \begin{bmatrix} 0 & 1 \\ -1 & 0 \end{bmatrix}$ is the Weyl reflection.

The unitarity of $\rho_s$ on $H_s$ (Theorem 5.1) is established in two steps:
1. On the Borel subgroup $Q$, $\rho_s(q)$ is realized directly as an explicit unitary multiplier-dilation operator on $H_s$ (Lemma 5.2).
2. On the orthogonal decomposition $H_s = H_s^+ \oplus H_s^-$ into even and odd subspaces, the diagonal subgroup $D \le Q$ acts unitarily via $R(\gamma)$, and the modified-Bessel kernels $\phi_s \in H_s^+$ and $\tilde{\psi}_s \in H_s^-$ have dense $D$-orbits (Lemma 5.3 and amended Lemma 5.4) with real diagonal matrix coefficients. Applying the constructive existence and uniqueness criterion for generalized Watson transforms (Proposition 2.1) yields unitary involutions $W_\pm$ on $H_s^\pm$ whose direct sum $W = W_+ \oplus W_-$ coincides with $\rho_s(p)$, proving that $\rho_s$ is a unitary representation of $\mathrm{GL}(2, \mathbb{R})$ on $H_s$.

All definitions, propositions, lemmas, and theorems in Sections 1–5 of `arXiv:1901.06004v1` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with four source discrepancies documented and countered in `## Formalization Notes` and `Papers/arxiv_1901_06004/ErrataCounterexamples.lean`.

## Module Map

All public declarations live in namespace `Papers.arxiv_1901_06004` across the nine modules under `Papers/arxiv_1901_06004/`.

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `WatsonTransform.lean` | Section 2 (Proposition 2.1) | `IsGeneralizedWatsonTransform`, `IsGeneralizedSkewWatsonTransform`, `invContRepresentation`, `existsUnique_unitary_intertwining_of_im_inner_eq_zero`, `existsUnique_generalizedWatsonTransform_of_im_inner_eq_zero`, `exists_isGeneralizedWatsonTransform_iff_im_inner_eq_zero`, `pythagoreanRotRep` |
| `SubgroupsAndPi.lean` | Sections 1 & 3 (Eq. (1.1), Proposition 3.1, Eqs. (3.1)–(3.5)) | `weylElement`, `upperTriangularSubgroup`, `lowerTriangularSubgroup`, `unipotentSubgroup`, `diagonalSubgroup`, `gl2_bruhat_eq`, `closure_upperTriangular_weyl_eq_top`, `tauChar`, `weightedL2V`, `piRep`, `piCompRep`, `isUnitary_piRep_iff` |
| `PittInequality.lean` | Section 4 (Theorem 4.1, Eq. (4.1)) | `weightedL2H`, `parityFlip`, `evenSubspace`, `oddSubspace`, `angularFourierIntegral`, `angularFourierEquiv`, `dilationOp`, `pitt_lintegral_inequality`, `pitt_fourier_inequality_of_lp`, `pitt_angularFourierIntegral_inequality` |
| `RhoDenseAndBorel.lean` | Sections 4 & 5 (Lemma 4.2, Eq. (4.2), Lemma 5.2) | `toL2OfWeightedL2V`, `fourierVToH`, `injective_fourierVToH`, `denseRange_fourierVToH`, `gaussianFun`, `hermiteOneFun`, `dense_span_dilation_gaussian_hermite_weightedL2V`, `dense_span_dilation_gaussian_hermite_weightedL2H`, `borelActionH`, `borelActionH_comp_fourierVToH`, `borelActionH_diagonalSubgroup_eq_diagRep` |
| `DiagAndLaplace.lean` | Sections 4 & 5 | `diagRep`, `isUnitary_diagRep`, `diagRepEven`, `diagRepOdd`, `isUnitary_diagRepEven`, `isUnitary_diagRepOdd`, `ae_eq_zero_of_laplace_eq_zero_Ioi`, `ae_eq_zero_of_even_gaussian_integral_eq_zero` |
| `BesselEven.lean` | Section 5 (Lemma 5.3, Eqs. (5.2)–(5.3)) | `phiPreimageFun`, `phiPreimageVec`, `piCompRep_weylElement_phiPreimageVec`, `phiFunc`, `phiFunc_eq_gamma_integral`, `phiFunc_eq_bessel_integral`, `exists_norm_phiFunc_le_exp`, `phiVec`, `phiEvenVec`, `im_inner_phiEvenVec_diagRepEven_eq_zero` |
| `BesselCyclic.lean` | Section 5 (Lemma 5.3, repaired Lemma 5.4, Eq. (5.4)) | `dense_span_diagRepEven_phi`, `psiRepairedPreimageFun`, `psiRepairedPreimageVec`, `piCompRep_weylElement_psiRepairedPreimageVec`, `psiRepairedFunc`, `psiRepairedFunc_eq_mul_phiFunc`, `psiRepairedVec`, `psiRepairedOddVec`, `im_inner_psiRepairedOddVec_diagRepOdd_eq_zero`, `dense_span_diagRepOdd_psiRepaired` |
| `Unitarity.lean` | Section 5 (Theorem 5.1) | `weylActionH`, `rhoRep`, `rhoRep_comp_fourierVToH`, `coeFn_rhoRep_qMatrix`, `rhoRep_restrict_diagonalSubgroup`, `rhoRep_weylElement_sq`, `isUnitary_rhoRep` |
| `ErrataCounterexamples.lean` | Sections 4 & 5 formalization notes | `not_pitt_inequality_with_fourier_rhs`, `angularFourierIntegral_gaussianFun_ne_hermiteOneFun`, `angularFourierIntegral_hermiteOneFun_ne_neg_I_mul`, `exists_mem_weightedL2H_not_mem_range_fourierVToH`, `not_integrable_paperPsiIntegrand`, `not_memLp_paperPsiIntegrand_measureV` |
