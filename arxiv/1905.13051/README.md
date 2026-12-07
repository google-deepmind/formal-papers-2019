# Quaternionic Regularity via Analytic Functional Calculus (`arXiv:1905.13051v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Florian-Horia Vasilescu,
*Quaternionic Regularity via Analytic Functional Calculus* (`arXiv:1905.13051v1`), built under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms.

## Source & Attribution

- **Title**: *Quaternionic Regularity via Analytic Functional Calculus*
- **Author(s)**: Florian-Horia Vasilescu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1905.13051 (`arXiv:1905.13051v1`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source: Florian-Horia Vasilescu, *Quaternionic Regularity via Analytic Functional Calculus*,
`arXiv:1905.13051v1` (<https://arxiv.org/abs/1905.13051>).

Three mathematical statements in the compiled source of `arXiv:1905.13051v1` do not hold as stated
under the paper's standing assumptions. All three are formalized below with compiling
counterexamples and sharp amended theorems in `namespace Papers.arxiv_1905_13051`.

---

### 1. Pointwise Zero-Set Characterization (Section 4, Remark 5)

- **Source statement**: For a conjugate-symmetric set $U \subseteq \mathbb{C}$ and a stem
  function $F \in \mathcal{S}(U, \mathbb{M})$, Remark 5 states that
  $$\mathcal{Z}(F_{\mathbb{H}}) = \{q \in U_{\mathbb{H}} \mid \sigma(q) \subseteq \mathcal{Z}(F)\}.$$
- **Why this fails pointwise**: For a non-real quaternion $q = x + y\mathfrak{s}$ ($y \neq 0$,
  $\mathfrak{s} \in \mathbb{S}$), the spectral idempotents $\iota_+(\mathfrak{s}) = \frac{1}{2}(1 - i\mathfrak{s})$
  and $\iota_-(\mathfrak{s}) = \frac{1}{2}(1 + i\mathfrak{s})$ are complementary nonzero
  zero-divisors in $\mathbb{M}$, so $F(x + iy)\iota_+(\mathfrak{s}) + F(x - iy)\iota_-(\mathfrak{s}) = 0$
  can vanish at a single point $q$ without $F(x \pm iy) = 0$.
- **Counterexample (`GeneralCalculus.lean`, `remark_zeros_counterexample`)**: Take $U = \mathbb{C}$
  and the stem function $F(\zeta) = \zeta \mathbf{i} - \zeta^2 \in \mathcal{S}(\mathbb{C}, \mathbb{M})$.
  At $q = \mathbf{i} \in \mathbb{H}$, we have $\sigma(\mathbf{i}) = \{\pm i\}$, $F_{\mathbb{H}}(\mathbf{i}) = \mathbf{i}^2 - \mathbf{i}^2 = 0$,
  yet $F(i) = 1 + i\mathbf{i} \neq 0$.
- **Adjusted formulation (`GeneralCalculus.lean`, `quatFuncCalc_eq_zero_on_sphere_iff`)**: Vanishing of
  $F_{\mathbb{H}}$ on an entire axial $2$-sphere $[q] = \{h \in \mathbb{H} \mid \sigma(h) = \sigma(q)\}$
  is equivalent to $\sigma(q) \subseteq \mathcal{Z}(F)$:
  $$(\forall h \in \mathbb{H},\ \sigma(h) = \sigma(q) \implies F_{\mathbb{H}}(h) = 0) \iff \sigma(q) \subseteq \mathcal{Z}(F).$$

---

### 2. Negative-Branch Idempotent Sign in Slice Representation (Section 6, Proposition 3, Eq. (14))

- **Source statement**: In Eqs. (12)–(13), the paper derives
  $2F(z_+) = F_{\mathbb{H}}(\mathbf{q}_+)(1 - i\mathfrak{s}) + F_{\mathbb{H}}(\mathbf{q}_-)(1 + i\mathfrak{s})$
  and
  $2F(z_-) = F_{\mathbb{H}}(\mathbf{q}_+)(1 + i\mathfrak{s}) + F_{\mathbb{H}}(\mathbf{q}_-)(1 - i\mathfrak{s})$,
  but then combines them in Proposition 3, Eq. (14) as
  $$F(x \pm i y) = F_{\mathbb{H}}(x \pm y\mathfrak{s})\left(\frac{1 \mp i\mathfrak{s}}{2}\right) +
  F_{\mathbb{H}}(x \mp y\mathfrak{s})\left(\frac{1 \pm i\mathfrak{s}}{2}\right),$$
  which swaps $\iota_+(\mathfrak{s}) = \frac{1 - i\mathfrak{s}}{2}$ and
  $\iota_-(\mathfrak{s}) = \frac{1 + i\mathfrak{s}}{2}$ on the negative branch $F(x - i y)$.
- **Counterexample (`SliceEquivalence.lean`, `quatFuncCalc_repr_minus_counterexample`)**:
  Taking $F(z) = z \cdot 1_{\mathbb{M}}$, $x = 0$, $y = 1$, and $\mathfrak{s} = \mathbf{i}$,
  we have $F(-i) = -i$, whereas
  $F_{\mathbb{H}}(-\mathbf{i})\,\iota_-(\mathbf{i}) + F_{\mathbb{H}}(\mathbf{i})\,\iota_+(\mathbf{i}) = i \neq -i$.
- **Adjusted formulation (`SliceEquivalence.lean`, `quatFuncCalc_repr_minus` and `stemQuatFuncCalc_repr_minus`)**:
  For all $F : \mathbb{C} \to \mathbb{M}$, $\mathfrak{s} \in \mathbb{S}$, and $x, y \in \mathbb{R}$,
  $$F(x - i y) = F_{\mathbb{H}}(x - y\mathfrak{s})\,\iota_+(\mathfrak{s}) +
  F_{\mathbb{H}}(x + y\mathfrak{s})\,\iota_-(\mathfrak{s}).$$

---

### 3. Equivalence of Right Slice Regularity and $Q$-Regularity on Product Domains Disjoint from $\mathbb{R}$ (Section 6, Theorem 6)

- **Source statement**: For any spectrally saturated open set $\Omega \subseteq \mathbb{H}$,
  Theorem 6 states without connectivity or real-axis intersection hypotheses that a function
  $\Phi : \Omega \to \mathbb{H}$ is right slice regular on $\Omega$ if and only if
  $\Phi \in \mathcal{R}(\Omega, \mathbb{H})$ (i.e., $\Phi$ is $Q$-regular on $\Omega$), invoking the
  identity principle for slice-regular functions (Lemma 4.3.8 of Colombo–Sabadini–Struppa).
- **Why this fails on product domains disjoint from $\mathbb{R}$**: Every $Q$-regular function is
  right slice regular (`isRightSliceRegularOn_of_isQRegularOn`), and on any single complex slice
  $U_{\mathfrak{s}}$ a right slice-regular function extends to a $Q$-regular function on $U_{\mathbb{H}}$
  (`exists_isQRegularOn_eqOn_sliceImage`). However, on a spectrally saturated open set $\Omega$
  with a connected component disjoint from $\mathbb{R}$ (a *product domain*), different slices
  $\Omega_{\mathfrak{s}}$ and $\Omega_{\mathfrak{s}'}$ do not communicate across $\mathbb{R}$, so
  even on a **path-connected** (and simply connected) product domain such as
  $\Omega = \mathbb{H} \setminus \mathbb{R} \cong \mathbb{R} \times (\mathbb{R}^3 \setminus \{0\})$—where
  each complex slice $\Omega_{\mathfrak{s}} \cong \mathbb{C} \setminus \mathbb{R}$ is
  disconnected—a right slice-regular function on $\Omega$ need not be uniquely determined by its
  restriction to a single slice.
- **Counterexample (`SliceEquivalence.lean`, `product_domain_rightSliceRegular_not_isQRegularOn`)**:
  On the path-connected, spectrally saturated open product domain
  $\Omega = \mathbb{H} \setminus \mathbb{R} = \{q \in \mathbb{H} \mid \mathrm{Im}(q) \neq 0\}$,
  the indicator function $\Phi(q) = \mathbf{1}_{q.\mathrm{imI} > 0}$ is locally constant along every
  complex half-plane slice $\Omega_{\mathfrak{s}}$ (hence slicewise right slice regular on $\Omega$,
  although globally discontinuous across $\{q.\mathrm{imI} = 0\}$ on $\mathbb{H} \setminus \mathbb{R}$).
  However, $\Phi(\pm \mathbf{j}) = 0$ forces any representing holomorphic stem function
  $F \in \mathcal{O}_s(\mathbb{C} \setminus \mathbb{R}, \mathbb{M})$ to satisfy $F(\pm i) = 0$
  by Proposition 3, Eq. (14), which implies $F_{\mathbb{H}}(\mathbf{i}) = 0 \neq 1 = \Phi(\mathbf{i})$.
  (Globally $C^\infty$ witnesses such as $q_1^2 / \|\mathrm{Im}(q)\|^2$ likewise show that Theorem 6
  fails on product domains even under global differentiability.)
- **Adjusted formulation (`SliceEquivalence.lean`, `isQRegularOn_of_isRightSliceRegularOn_of_connectedComponent_inter_real` and `isRightSliceRegularOn_iff_isQRegularOn_of_isSliceDomain`)**:
  If $\Omega \subseteq \mathbb{H}$ is a spectrally saturated open set such that **every connected
  component of $\Omega$ intersects $\mathbb{R}$** (in particular, if $\Omega$ is an axially
  symmetric slice domain), then right slice regularity on $\Omega$ is equivalent to $Q$-regularity
  on $\Omega$.

## Module Structure

All declarations live in `namespace Papers.arxiv_1905_13051` across the seven Lean modules below:

| Module | Paper Section | Formalized Results |
|:--- |:--- |:--- |
| `ComplexQuaternion.lean` | Section 2.1–2.2 (`Theorem 1`) | Complexified quaternions $\mathbb{M} = \mathbb{C} \otimes_{\mathbb{R}} \mathbb{H}$, conjugation involution `conjM`, $2 \times 2$ complex matrix isomorphism `toMatrixTwo`, and unique $C^*$-algebra norm (`Theorem 1`). |
| `RightSliceRegular.lean` | Section 2.3 (`Example 1`) | Right slice derivative `HasRightSliceDerivAt`, right slice regularity `IsRightSliceRegularOn`, Cullen–Cauchy–Riemann characterization `hasRightSliceDerivAt_iff_cullen_cauchy_riemann`, and left-coefficient polynomial/series closure (`Example 1`). |
| `Spectrum.lean` | Section 3 (`Remarks 1–2`, `Definition 1`, `Example 2`, `Lemma 1`) | Quaternionic spectrum $\sigma(q) = \{s_+(q), s_-(q)\}$ (`quatSpectrum`), $\mathbb{M}$-valued Cauchy kernel `quatCauchyKernel`, spectral idempotents $\iota_\pm(\mathfrak{s})$ (`spectralIdemPlus`, `spectralIdemMinus`), and Riesz contour projections `spectralProjPlus`, `spectralProjMinus` (`Lemma 1`). |
| `GeneralCalculus.lean` | Section 4 (`Remarks 3–5`, `Definitions 2–4`, `Lemma 2`, `Theorems 2–3`) | Conjugate-symmetric sets `IsConjSymmetric`, spectral hulls `spectralHull` ($U_{\mathbb{H}}$), stem functions `StemFunction` / `ScalarStemFunction`, general functional calculus `quatFuncCalc`, $\mathbb{H}$-valuedness characterization (`Theorem 2`, `Corollary 1`), zero-set characterization (`Remark 5`), and $\mathbb{R}$-linear / $\mathbb{R}$-algebra homomorphisms (`Theorem 3`). |
| `CauchyTransform.lean` | Section 5 (`Definition 5`, `Proposition 1`, `Remarks 6–7`, `Theorem 4`) | Holomorphic stem spaces `HolomorphicStemFunction` / `HolomorphicScalarStemFunction`, quaternionic Cauchy transform `cauchyTransform`, cycle independence, agreement with $F_{\mathbb{H}}$, $\mathbb{H}$-valued characterization (`Theorem 4`), right slice regularity (`Proposition 1`), and Taylor series at $0$ (`Remark 6(2)`). |
| `AnalyticCalculus.lean` | Section 6, Part I (`Remarks 8–9`, `Theorem 5`, `Proposition 2`) | $Q$-regular spaces `QRegularFun` ($\mathcal{R}(\Omega, \mathbb{H})$) and `ScalarQRegularFun` ($\mathcal{R}(\Omega)$), analytic functional calculus isomorphisms `qRegularIso` and `scalarQRegularAlgEquiv`, polynomial evaluation `quatFuncCalc_polynomial` (`Theorem 5`), extended derivatives `extendedDeriv` (`Remark 8`), and real-center Taylor series `hasSum_quatFuncCalc_taylorSeries_real` (`Proposition 2`). |
| `SliceEquivalence.lean` | Section 6, Part II (`Remark 10`, `Proposition 3`, `Lemma 3`, `Theorem 6`) | Slice representation formulas `quatFuncCalc_repr_plus` / `quatFuncCalc_repr_minus` (`Proposition 3, Eq. (14)`), single-slice extension `exists_qRegularFun_eqOn_sliceImage` (`Lemma 3`), equivalence of right slice regularity and $Q$-regularity on spectrally saturated domains whose connected components meet $\mathbb{R}$ (`Theorem 6`), and a product-domain counterexample on $\mathbb{H} \setminus \mathbb{R}$. |

## Scope & Notes

Every numbered definition, example, remark, lemma, proposition, and theorem in the compiled TeX
source of `arXiv:1905.13051v1` is formalized and proved under standard Lean axioms. Three statements
in the source text (`Remark 5`, `Proposition 3, Eq. (14)`, and `Theorem 6`) contain a pointwise,
sign-swap, or product-domain oversight (domains disjoint from $\mathbb{R}$); formal counterexamples
and sharp amended statements are documented in `## Formalization Notes`.
