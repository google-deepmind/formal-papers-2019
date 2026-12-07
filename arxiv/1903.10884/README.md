# Polarimetric Neutron Tomography of Magnetic Fields (`arxiv-1903.10884`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Naeem M. Desai, William R. B. Lionheart, Morten Sales, Markus Strobl, and Søren Schmidt,
> *Polarimetric Neutron Tomography of Magnetic Fields: Uniqueness of Solution and Reconstruction*,
> *Inverse Problems* **36**(4), 045001 (2020) (`arXiv:1903.10884v2`, March 2019;
> `neutronSpin.tex`).

## Formalization Notes

### 1. Matrix Multiplication Order in the Transpose Transport ODE (Section 6, lines 360–363)

#### Source Location
`neutronSpin.tex`, Section 6 (*Linearization*), lines 360–363:
```tex
Note that the transpose of $\Sigma$ satisfies
\[
\frac{\partial}{\partial s} \Sigma^T = - \frac{\gamma_N}{v}H(B)\Sigma^T
\]
```

#### Mathematical Explanation and Witness
By Eq. (5) (line 275), the incoming spin transport matrix $\Sigma(x + s\xi, \xi) \in \mathrm{SO}(3)$ satisfies
\[
  \frac{\partial}{\partial s} \Sigma = \frac{\gamma_N}{v} H(B)\,\Sigma,
\]
where $H(B)^T = -H(B) \in \mathfrak{so}(3)$. Taking the transpose reverses the order of matrix multiplication:
\[
  \frac{\partial}{\partial s}\bigl(\Sigma^T\bigr)
  = \left(\frac{\gamma_N}{v} H(B)\,\Sigma\right)^T
  = \frac{\gamma_N}{v} \Sigma^T H(B)^T
  = -\frac{\gamma_N}{v} \Sigma^T H(B).
\]
Because $\Sigma^T H(B) = H(\Sigma^T B)\,\Sigma^T$ for $\Sigma \in \mathrm{SO}(3)$, the literal left-multiplied expression $-\frac{\gamma_N}{v} H(B)\,\Sigma^T$ agrees with $-\frac{\gamma_N}{v} \Sigma^T H(B)$ if and only if $\Sigma^T B = B$ (which holds for unidirectional fields, where $\Sigma(s)$ commutes with $H(B(s))$, but fails whenever the magnetic field changes direction along the ray). Moreover, only the right-multiplied identity $\frac{\partial}{\partial s}(\Sigma^T) = -\frac{\gamma_N}{v} \Sigma^T H(B)$ cancels the homogeneous perturbation term $\frac{\gamma_N}{v} \Sigma^T H(B)\,\delta\Sigma$ in the subsequent product-rule derivation of Eq. (12) (lines 371–375):
\[
  \frac{\partial}{\partial s}\bigl(\Sigma^T \delta\Sigma\bigr)
  = \Sigma^T \left(\frac{\gamma_N}{v}\bigl(H(B)\,\delta\Sigma + H(\delta B)\,\Sigma\bigr)\right)
    + \left(-\frac{\gamma_N}{v} \Sigma^T H(B)\right)\delta\Sigma + O(\delta B)^2
  = \frac{\gamma_N}{v} \Sigma^T H(\delta B)\,\Sigma + O(\delta B)^2.
\]

Concretely, let $B \in C_c^\infty(\mathbb{R}^3; \mathbb{R}^3)$ consist of two disjoint smooth compactly supported bumps along the ray $s \mapsto s e_3$: an upstream bump around $s = -2$ directed along $e_1$ with integrated Larmor angle $\pi/2$, followed by a bump centered at $s = 0$ directed along $e_2$ with $B(0) = \varphi(0) e_2 \ne 0$ ($\gamma_N = v = 1$). Under the paper's sign convention $H(k)\sigma = \sigma \times k$ (Eq. (3) and Eq. (17)), $\Sigma(0, e_3) = R(e_2, \theta)\,R(e_1, \pi/2)$ satisfies $\Sigma(0, e_3)^T e_2 = R(e_1, -\pi/2) e_2 = +e_3 \ne e_2$, so $\Sigma^T H(B) \ne H(B)\,\Sigma^T$ and the literal equation on line 362 fails at $s = 0$.

#### Formalized Disproof and Repaired Identity
- `Papers.arxiv_1903_10884.exists_deriv_spinTransportMatrix_transpose_ne_neg_hodgeStar3_mul` (`LarmorTransport.lean`): proves under standard Lean axioms that there exist $\gamma_N \ne 0$, $v > 0$, a smooth compactly supported field $B \in C_c^\infty(\mathbb{R}^3; \mathbb{R}^3)$, $x \in \mathbb{R}^3$, a unit vector $\xi \in \mathbb{R}^3$ ($\|\xi\| = 1$), and $s \in \mathbb{R}$ such that
  \[
    \frac{d}{ds}\bigl(\Sigma(x + s\xi, \xi)^T\bigr) \ne -\frac{\gamma_N}{v} H(B(x + s\xi))\,\Sigma(x + s\xi, \xi)^T.
  \]
- `Papers.arxiv_1903_10884.hasDerivAt_spinTransportMatrix_transpose` (`LarmorTransport.lean`): proves under standard Lean axioms that for every ray-continuous, compactly supported magnetic field $B$,
  \[
    \frac{d}{ds}\bigl(\Sigma(x + s\xi, \xi)^T\bigr) = -\frac{\gamma_N}{v} \Sigma(x + s\xi, \xi)^T H(B(x + s\xi)),
  \]
  from which the exact Duhamel / attenuated ray transform variation identity (`Papers.arxiv_1903_10884.dPntmfForwardMap_eq_mul_integral`, `Papers.arxiv_1903_10884.hasDerivAt_pntmfForwardMap`) follows without modification.

### 2. Overdetermined Linearization System in Eq. (19) (Section 10, lines 509–513)

Eq. (19) writes $D\mathcal{S}_{B^0}(\delta B^n) = \mathcal{S}_{\mathrm{meas}} - \mathcal{S}(B^n)$ directly in matrix space. Because $D\mathcal{S}_{B^0}(\delta B^n)$ takes values in the 3-dimensional Lie algebra $\mathfrak{so}(3)$ whereas $\mathcal{S}_{\mathrm{meas}} - \mathcal{S}(B^n)$ is a difference of rotations in $\mathrm{SO}(3)$, matching all nine matrix entries is in general overdetermined:
- For general $Q_1, Q_2 \in \mathrm{SO}(3)$ and $w \in \mathbb{R}^3$, $H(w) = Q_1 - Q_2$ does not force $Q_1 = Q_2$ (`Papers.arxiv_1903_10884.exists_hodgeStar3_eq_sub_ne_of_mem_specialOrthogonalGroup`), though matching symmetric parts at $Q_2 = I_3$ ($B^0 = 0$) or for left-multiplied $Q_2 H(w) = Q_1 - Q_2$ forces $Q_1 = Q_2$ and vanishing attenuated/unattenuated ray integrals (`Papers.arxiv_1903_10884.dPntmfForwardMap_zero_eq_sub_self_iff`, `Papers.arxiv_1903_10884.dPntmfForwardMap_eq_sub_iff`, `Papers.arxiv_1903_10884.add_transpose_eq_of_dPntmfForwardMap_zero_eq_sub` in `NonlinearMNKM.lean`).
- In Algorithm 1, the actual update resolves this by inverting only the three skew-symmetric off-diagonal entries $(0,1)$, $(1,2)$, $(2,0)$ corresponding to Eq. (14).

### 3. Formula Clarifications in Algorithm 1 (Section 10, lines 527–534)

Line 530 of `neutronSpin.tex` prints the cyclic Radon update in Algorithm 1 as
\[
  \delta B_i^n = X^{-1}\!\left[e_j \cdot \bigl[\Sigma - \mathcal{S}(H(B^n))\bigr] \cdot e_k\right],
\]
initialized at $B^0 = 0$ (line 527) and $n = 1$ (line 528). Compared with Section 6 (Eq. (14)) and Section 10 (Eqs. (18)–(20)), the formalization (`Papers.arxiv_1903_10884.IsCyclicRadonMNKMUpdate` in `NonlinearMNKM.lean`) incorporates three typographical repairs:
1. **Reciprocal scaling factor $v / \gamma_N$**: by Eq. (14), $S_{jk} - \delta_{jk} \approx (\gamma_N / v)\, X B_i$, so recovering $\delta B_i^n$ from the matrix residual requires multiplying by $v / \gamma_N$.
2. **Forward-operator argument and data symbol**: $\mathcal{S}(H(B^n))$ is clarified to $\mathcal{S}(B^n)$ (and $\Sigma$ denotes the measured data sinogram $\mathcal{S}_{\mathrm{meas}}$).
3. **Zero-based iteration index**: starting the loop at $n = 0$ (from $B^0 = 0$) ensures the first iterate $B^1 = B^0 + \alpha\,\delta B^0$ updates $B^0 = 0$ rather than skipping index $0$.

With these clarifications, `Papers.arxiv_1903_10884.eqOn_affinePlane_of_isCyclicRadonMNKMUpdate` establishes uniqueness of the planar MNKM update $\delta B^n$, and `Papers.arxiv_1903_10884.abs_realRadonTransform_firstIterate_sub_le` establishes the quadratic weak-field error bound for the first iterate from $B^0 = 0$.

## Source & Attribution

- **Title**: *Polarimetric Neutron Tomography of Magnetic Fields: Uniqueness of Solution and Reconstruction*
- **Author(s)**: Naeem M. Desai, William R. B. Lionheart, Morten Sales, Markus Strobl, Søren Schmidt
- **Copyright**: Copyright © 2019 Naeem M. Desai, William R. B. Lionheart, Morten Sales, Markus Strobl, Søren Schmidt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1903.10884 (`arXiv:1903.10884v2`, submitted 25 March 2019, revised 27 March 2019); published in *Inverse Problems* **36**(4), 045001 (2020), DOI: https://doi.org/10.1088/1361-6420/ab44e0
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations in this package reside in `namespace Papers.arxiv_1903_10884`. Theorem 1 (`MeasureTheory.eskin_planar_nonAbelianRadonTransform_gaugeUnique`) is imported from `PaperLib.Analysis.NonAbelianRadonTransform.EskinUniqueness` and used in `PlanarUniqueness.lean` for Theorem 2 (`Papers.arxiv_1903_10884.eqOn_affinePlane_of_pntmfForwardMap_eq` and its corollaries) and full-$D\mathcal{S}_B$ linearized injectivity (`Papers.arxiv_1903_10884.eq_zero_on_affinePlane_of_dPntmfForwardMap_eq_zero`); all remaining modules depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- `HodgeRodrigues.lean` — 3D Euclidean cross product, skew-symmetric Hodge star matrices
  $H(B) \in \mathfrak{so}(3)$, $\mathrm{SO}(3)$ conjugation equivariance
  $\Sigma^T H(B)\Sigma = H(\Sigma^T B)$, complexified Larmor eigenvalues
  $\{0, \pm i(\gamma_N / v)\|B\|\}$ and real nullspace $\mathbb{R} \cdot B$ (Eq. (15)), Rodrigues'
  rotation formula $\mathrm{R}(k, \phi) = \exp(\phi H(k)) \in \mathrm{SO}(3)$ (Eq. (17)), squared
  Frobenius distance $4(1 - \cos(\phi_1 - \phi_2))$, harmonic orthogonal decomposition of
  constant-field Larmor precession (Eq. (16)), and single-voxel matrix propagation (standard Lean
  axioms only).
- `AffinePlane.lean` — Multi-voxel piecewise-constant Rodrigues product
  `Papers.arxiv_1903_10884.voxelPropagatorProd` (Section 7), arbitrary 3D affine planes
  $P_{\eta, z} = \{x \in \mathbb{R}^3 : x \cdot \eta = z\}$ for any unit normal $\eta$ with
  `O(2)`-frame-invariant smoothness (`Papers.arxiv_1903_10884.IsSmoothOnAffinePlane`) and
  compact-support (`Papers.arxiv_1903_10884.HasCompactSupportOnAffinePlane`) predicates, planar scalar
  X-ray transform `Papers.arxiv_1903_10884.planarXRayTransform`, bridge to
  `MeasureTheory.realRadonTransform`, unconditional planar X-ray/Radon injectivity on continuous
  compactly supported fields, and smooth compactly supported non-commuting 3D magnetic field
  witnesses (standard Lean axioms only).
- `LarmorTransport.lean` — 3D Larmor ray transport (Eq. (1), Eq. (4), Eq. (5)), column spin
  solutions, $\mathrm{SO}(3)$ orthogonality conservation, smooth non-commuting counterexample to the
  scalar matrix-exponential ansatz, repaired transpose transport ODE and compiling disproof of
  literal line 362, Gateaux derivative $D\mathcal{S}_B(\delta B)$ (Eq. (13)) with sharp
  $\mathrm{SO}(3)$ quadratic remainder bound, zero-background cyclic scalar Radon reduction
  (Eq. (14)), and unconditional polyenergetic ($v \to \infty$) uniqueness for continuous compactly
  supported fields (standard Lean axioms only).
- `PlanarUniqueness.lean` — Pure-Higgs Larmor gauge rigidity on $P_{\eta, z}$, global uniqueness of
  smooth compactly supported magnetic fields and interior spin transport matrices on $P_{\eta, z}$
  from planar PNTMF data (Theorem 2, using Eskin's Theorem 1 imported from `PaperLib`), global 3D
  uniqueness across parallel slices orthogonal to a tomographic rotation axis, planar injectivity of
  the Gateaux derivative $D\mathcal{S}_B$ via rank-$4$ matrix-attenuated X-ray reduction, and a
  joint intended-domain non-Abelian $C_c^\infty(\mathbb{R}^3; \mathbb{R}^3)$ witness verified at
  the paper's physical constants $\gamma_N = -1.8324 \times 10^8$ and $v = 790\,\mathrm{m/s}$.
- `NonlinearMNKM.lean` — Universal failure of scaling and superposition for $\mathcal{S}$ and
  genuine Larmor precession nonlinearity of $\mathcal{S} - I_3$ (Section 9), planar
  $L^2(\mathbb{S}^1 \times \mathbb{R})$ sinogram squared-residual functional
  `Papers.arxiv_1903_10884.planarSinogramResidualSq` and strict non-convexity on bounded intervals
  $[0, M]$ and $\mathbb{R}$ (Figure 9), undamped and damped Modified Newton–Kantorovich iterations
  (Eq. (18), Eq. (20)), three-point quadratic line search, overdetermined $\mathfrak{so}(3)$ vs
  $\mathrm{SO}(3)$ obstructions for Eq. (19), cyclic-Radon MNKM update uniqueness and first-iterate
  quadratic weak-field error bound (Algorithm 1), and $\pi$/$2\pi$ phase-wrapping stagnation
  witnesses (standard Lean axioms only).
