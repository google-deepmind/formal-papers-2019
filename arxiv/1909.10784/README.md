# The non-rational limit of D-series minimal models (`arXiv:1909.10784v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sylvain Ribault, *"The non-rational limit of D-series minimal models"* (`arXiv:1909.10784v4`, `SciPost Phys. Core 3, 002 (2020)`), inside `namespace Papers.arxiv_1909_10784`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The non-rational limit of D-series minimal models*
- **Author(s)**: Sylvain Ribault
- **Copyright**: Copyright © 2019 Sylvain Ribault (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1909.10784 (`arXiv:1909.10784v4`, updated 2020-06-22); DOI: https://doi.org/10.21468/SciPostPhysCore.3.1.002; SciPost Phys. Core 3, 002 (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

All items below refer to the compiled source of Sylvain Ribault, *"The non-rational limit of D-series minimal models"* (`arXiv:1909.10784v4`, `SciPost Phys. Core 3, 002 (2020)`). Each entry records the exact amended theorem together with a compiling Lean 4 counterexample on genuine domain carriers under standard Lean axioms.

### 1. Diagonal-sector Kac-table index parity (Section 2.2, Eq. (2.28))

- **Source location**: Section 2.2 ("The sign problem"), Eq. (2.28) (`arXiv:1909.10784v4`).
- **Note**: For odd $p$ and even $q$, the diagonal sector of $\mathcal{S}_{p,q}^{\text{D-series}}$ (Eq. (2.7)) consists of pairs $(r, s) \in K_{p,q}$ (Eq. (2.8)) satisfying $rs \in \mathbb{Z} + \frac{1}{2} + \frac{pq}{4}$. Eq. (2.28) prints the allowed indices as
  $$
  (r, s) \in \Big[\left(2\mathbb{Z} + \tfrac{1}{2} + \tfrac{pq}{2}\right) \cap \left(-\tfrac{q}{2}, \tfrac{q}{2}\right)\Big] \times \Big[\left(\mathbb{Z} + \tfrac{1}{2}\right) \cap \left(-\tfrac{p}{2}, \tfrac{p}{2}\right)\Big].
  $$
  Because $q$ is even, $\frac{q}{2} \in \mathbb{Z}$ and $\frac{pq}{2} \in \mathbb{Z}$. Hence every element of $K_{p,q}$ has $r \in \mathbb{Z}$, whereas $2\mathbb{Z} + \frac{1}{2} + \frac{pq}{2} \subset \mathbb{Z} + \frac{1}{2}$, making the printed set empty for every odd $p$ and even $q$. Multiplying $r(s_0 + \frac{1}{2}) = k + \frac{1}{2} + \frac{pq}{4}$ by $2$ yields $r(2s_0 + 1) = 2k + 1 + \frac{pq}{2}$, so the exact parity condition is $r \in 2\mathbb{Z} + 1 + \frac{pq}{2}$.
- **Formalization**:
  - Counterexample ([`Spectrum.lean`](Papers/arxiv_1909_10784/Spectrum.lean)): `printedDiagIndex_disjoint_kacTable` proves for every even $q$ that $\{x \in \mathbb{R}^2 \mid \exists m \in \mathbb{Z},\; x_1 = 2m + \frac{1}{2} + \frac{pq}{2}\}$ is disjoint from `kacTable p q`; `mem_dSeriesDiagIndex_three_four` verifies that `dSeriesDiagIndex 3 4` is nonempty via `(1, 1/2)` (`p = 3` odd, `q = 4` even, coprime).
  - Amended statement: `dSeriesDiagIndex_eq_of_odd_even` proves `dSeriesDiagIndex p q = {x ∈ kacTable p q | ∃ m : ℤ, x.1 = 2 * m + 1 + (p * q : ℝ) / 2}`.

### 2. Minimal-model sign formula parity regime (Section 2.2, Eq. (2.29))

- **Source location**: Section 2.2 ("The sign problem"), Eq. (2.29) (`arXiv:1909.10784v4`).
- **Note**: For odd $p$ and even $q$, Eq. (2.29) states that on the diagonal Kac set of $\mathcal{S}_{p,q}^{\text{D-series}}$, the shift equations (Eq. (2.26)) together with $\sigma(P) = \sigma(-P)$ admit the solution $\sigma(P_{\langle r, s\rangle}) = (-1)^{r/2}$. By item 1, $r \in 2\mathbb{Z} + 1 + \frac{pq}{2}$:
  1. When $q \equiv 2 \pmod{4}$, $\frac{pq}{2}$ is odd so $r$ is even, and $\sigma(P_{\langle r,s\rangle}) = (-1)^{r/2} \in \{\pm 1\}$ is indeed well-defined and solves $\sigma(-P) = \sigma(P)$ together with both shift equations on the finite diagonal Kac momentum set.
  2. When $q \equiv 0 \pmod{4}$ (such as the D-series Ising minimal model $p = 3$, $q = 4$), $\frac{pq}{2}$ is even so every diagonal $r$ is odd ($r/2 \notin \mathbb{Z}$). Consequently $(-1)^{r/2}$ does not take values in $\{\pm 1\}$, violates $\sigma(-P) = \sigma(P)$ under any complex square-root branch ($P_{\langle -r, -s\rangle} = -P_{\langle r, s\rangle}$), and depends only on $r$, whereas within the $4$-element diagonal Kac set itself $P_{\langle -1, -1/2\rangle} = -P_{\langle 1, 1/2\rangle}$ and $P_{\langle -1, -1/2\rangle} + \beta = P_{\langle 1, -1/2\rangle}$ force $\sigma(P_{\langle 1, -1/2\rangle}) = -\sigma(P_{\langle 1, 1/2\rangle})$.
  3. Globally on $\mathbb{R}$, for *all* coprime odd $p$ and even $q$, $2 P_{\langle r, s\rangle} = m\beta + n\beta^{-1}$ with odd $m$, so no function $\sigma : \mathbb{R} \to \mathbb{C}$ solving `IsSignShiftEq β σ` on all of $\mathbb{R}$ together with $\sigma(-P) = \sigma(P)$ can be nonzero at any $P_{\langle r, s\rangle}$ in `dSeriesDiagIndex p q`.
- **Formalization**:
  - Positive $q \equiv 2 \pmod 4$ regime and finite-set counterexample ([`StructureConstants.lean`](Papers/arxiv_1909_10784/StructureConstants.lean)): `dSeriesDiagIndex_even_r_of_mod_four` and `signShift_finite_dSeriesDiag_exists_of_mod_four` establish evenness of $r$ and prove that $\sigma(P_{\langle r,s\rangle}) = (-1)^{r/2}$ is well-defined and satisfies evenness and both shift equations on the finite diagonal Kac set for all coprime odd $p$ and $q \equiv 2 \pmod 4$; `erratum_eq_sdmm_finite_counterexample` witnesses the $q \equiv 0 \pmod 4$ obstruction on $(p, q) = (3, 4)$, $\beta = \sqrt{3/4}$.
  - Global obstruction: `dSeriesDiag_two_mul_kacMomentum_odd_shift` and `signShift_even_dSeriesDiag_eq_zero` prove $\sigma(P_{\langle r, s\rangle}) = 0$ for every coprime odd $p$ and even $q$.

### 3. Sign in the odd-sine strip residue formula (Section 4.2, Eq. (4.13))

- **Source location**: Section 4.2 ("Simplification and symmetrization"), Eq. (4.13) (propagated to Eq. (4.14)) (`arXiv:1909.10784v4`).
- **Note**: For an even meromorphic function $f$ with simple real poles, Eq. (4.13) prints
  $$
  \int_{\mathbb{R} + P_2} f(P) \sin(\nu P)\, dP = \pi i\, \mathrm{sign}(\Im P_2) \sum_{a \in \mathrm{Poles}(f)} \mathrm{Res}_a(f) \sin(\nu a),
  $$
  omitting a leading minus sign. Closing the horizontal rectangle between $\mathbb{R} - i|\Im P_2|$ (oriented positively) and $\mathbb{R} + i|\Im P_2|$ (oriented negatively along the boundary) gives $\int_{\mathbb{R} - i|\Im P_2|} - \int_{\mathbb{R} + i|\Im P_2|} = 2\pi i \sum_a \mathrm{Res}_a(f)\sin(\nu a)$; because $P \mapsto f(P)\sin(\nu P)$ is odd, $-2 \int_{\mathbb{R} + i|\Im P_2|} = 2\pi i \sum_a \mathrm{Res}_a(f)\sin(\nu a)$, so the exact coefficient is $-\pi i\, \mathrm{sign}(\Im P_2)$ (which also flips the overall sign in Eq. (4.14), without affecting the subsequent pole-cancellation argument leading to Eq. (4.16)).
- **Formalization**:
  - Amended theorem ([`ResidueFormula.lean`](Papers/arxiv_1909_10784/ResidueFormula.lean)): `integral_even_add_sin_eq_residue` proves the identity with coefficient $-\pi i\, \mathrm{sign}(\Im P_2)$.
  - Counterexample: `erratum_line646_counterexample` proves that $f(z) = 2\exp(-z^2)/(z^2 - 1)$ (even, real on $\mathbb{R} \setminus \{\pm 1\}$, simple poles at $S = \{1, -1\}$), $P_2 = i$, $\nu = 1$ satisfies every hypothesis of Eq. (4.13) while its integral strictly differs from $+\pi i\, \mathrm{sign}(\Im P_2) \sum_{a \in S} \mathrm{Res}_a(f)\sin(a)$.

## Scope

This formalization covers all rigorous mathematical constructions and theorems in `arXiv:1909.10784v4` (`SciPost Phys. Core 3, 002 (2020)`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Formalized**: Virasoro central charge and Kac-table / D-series spectra (Section 2.1, Eqs. (2.3)–(2.13); Section 2.2, Eq. (2.28); Section 6), Zamolodchikov $\Upsilon_\beta$ and Barnes $\Gamma_\beta$ structure constants and sign-shift equations (Section 2.2, Eqs. (2.21)–(2.30)), Diophantine non-Liouville trigonometric bounds and measure-zero exclusion (Section 3, Eq. (3.7)), squashed-lattice Poisson summation, Fourier strip decay, and convergence/divergence of $\Phi^\pm_{(r_1,s_1)}[f]$ (Section 2.3, Eqs. (2.33)–(2.34); Section 3, Eqs. (3.1)–(3.10); Section 4.1, Eq. (4.3)), four-point coincidences, mixed-channel tail vanishing, strip contour symmetrization, simple-pole residue evaluation, and Gaussian contour convergence across $\{\Re c < 13\}$ (Section 4.1, Eq. (4.2); Section 4.2, Eqs. (4.11)–(4.18); Section 6), and the tempered distribution $\varphi_{P_1, P_2, \cdot} \in \mathcal{S}'(\mathbb{R}, \mathbb{C})$ with its Verlinde representation, $\langle 1, s\rangle$ Dirac-comb reduction, fusion-rule truncation, and momentum shift equations (Section 4.3, Eqs. (4.20)–(4.28)).
- **Out of scope**: Explicit Virasoro conformal blocks $\mathcal{F}^{(s)}_P(\{z_i\})$ and Zamolodchikov recursion, formal $p, q \to \infty$ correlation-function limits (Eqs. (4.4), (4.5), (4.9), (5.3)), numerical crossing-symmetry evaluations plotted in Section 4.1 and Section 4.2, and heuristic multipoint CFT completion arguments (Section 5).

Three verified discrepancies in `arXiv:1909.10784v4` (diagonal Kac-table index parity in Eq. (2.28), minimal-model sign formula parity regime in Eq. (2.29), and odd-sine strip residue sign in Eq. (4.13)) are documented with compiling Lean counterexamples and amended theorems in `## Formalization Notes`.

## Section-to-Module Map

| Source section & equations | Module | Main formalized contents |
|:--- |:--- |:--- |
| Section 2.1 (Eqs. (2.3)–(2.13)), Section 2.2 (Eq. (2.28)), Section 6 | [`Spectrum.lean`](Papers/arxiv_1909_10784/Spectrum.lean) | `centralCharge`, `re_centralCharge_lt_13_iff`, `kacMomentum`, `conformalDim`, `kacTable`, `dSeriesDiagIndex`, `dSeriesNonDiagIndex`, `limitNonDiagIndex`, `min_totalDim_nonDiag`, `min_totalDim_nonDiag_eq_iff`, `dSeriesDiagIndex_eq_of_odd_even`, `printedDiagIndex_disjoint_kacTable` |
| Section 3 (Eqs. (3.7)–(3.8)) | [`DiophantineTrig.lean`](Papers/arxiv_1909_10784/DiophantineTrig.lean) | `IsNonLiouville`, `isNonLiouville_iff_irrational_and_not_liouville`, `volume_compl_isNonLiouville_eq_zero`, `inv_abs_cos_pi_mul_le`, `inv_abs_sin_pi_mul_le`, `norm_complex_cos_two_pi_mul_le` |
| Section 2.2 (Eqs. (2.21)–(2.30)), Section 4.2 (Eq. (4.11)) | [`StructureConstants.lean`](Papers/arxiv_1909_10784/StructureConstants.lean) | `doubleGamma_eq_zero_iff`, `upsilon`, `upsilon_eq_zero_iff`, `twoPointDiag`, `twoPointNonDiag`, `threePointDiag`, `threePointNonDiag`, `threePointDiag_eq_zero_of_lattice_sum`, `signShift_fusion_exists`, `signShift_continuous_eq_zero`, `dSeriesDiagIndex_even_r_of_mod_four`, `signShift_finite_dSeriesDiag_exists_of_mod_four`, `erratum_eq_sdmm_finite_counterexample`, `signShift_even_dSeriesDiag_eq_zero` |
| Section 2.3 (Eqs. (2.33)–(2.34)), Section 3 (Eqs. (3.1)–(3.10)), Section 4.1 (Eq. (4.3)) | [`SquashedLattice.lean`](Papers/arxiv_1909_10784/SquashedLattice.lean) | `phiSum`, `sum_centered_eq_tsum_sub_tails`, `phiSum_eq_tsum_sub_tail`, `norm_integral_mul_exp_le`, `tsum_halfInt_eq_tsum_fourier`, `sum_alt_exp_kacMomentum`, `sum_exp_kacMomentum`, `phiMinusLimit`, `phiMinus_tendsto`, `exists_kacApproximation_tendsto`, `phiPlus_div_tendsto`, `phiPlus_norm_tendsto_atTop` |
| Section 4.2 (Eqs. (4.12)–(4.13)) | [`ResidueFormula.lean`](Papers/arxiv_1909_10784/ResidueFormula.lean) | `integrable_shift_im_between`, `integral_shift_im_between`, `integral_even_add_sin_eq_residue`, `erratum_line646_counterexample` |
| Section 4.2 (Eqs. (4.16)–(4.18)), Section 6 | [`GaussianLimit.lean`](Papers/arxiv_1909_10784/GaussianLimit.lean) | `integrable_gaussian_contour_cos`, `gaussian_contour_cos_integral`, `summable_gaussian_contour_cos`, `summable_sym_gaussian_halfPlane`, `summable_sym_gaussian_halfPlane_witness` |
| Section 4.1 (Eq. (4.2)), Section 4.2 (Eqs. (4.11)–(4.16)), Section 4.3 (Eq. (4.20)) | [`Symmetrization.lean`](Papers/arxiv_1909_10784/Symmetrization.lean) | `twoPointNonDiag_zero_left`, `threePointNonDiag_pair_zero_left`, `phiMinusTailTerm_threePointDiag_eq_zero`, `phiMinusLimit_threePointDiag_eq`, `phiSum_threePointDiag_tendsto`, `integral_even_add_cos_eq`, `residueTerm_kacMomentum_two_one_eq`, `threePointDiag_kacMomentum_two_one_eq_zero_of_signed`, `threePointDiag_kacMomentum_two_one_ne_zero_zero_shift`, `beta_mul_diagDistrib_eq_contour` |
| Section 4.3 (Eqs. (4.21)–(4.28)) | [`Distribution.lean`](Papers/arxiv_1909_10784/Distribution.lean) | `diagDistrib`, `diagDistrib_apply_eq_fourier`, `diagDistrib_symm`, `vermaModularS`, `diagDistrib_eq_verlinde`, `diagDistrib_kacMomentum_one_apply`, `hatC_kacMomentum_one_apply`, `diagDistrib_add_inv`, `diagDistrib_add_sub_half_apply`, `diagDistrib_ne_zero_gaussian` |

## Verification

```bash
lake build --no-ansi -q Papers_arxiv_1909_10784
```
