# Formalization of Cañulef-Aguilar & Henao (`arXiv:1906.09110v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Hölder estimates for the Neumann problem in a domain with holes and a relation formula between the Dirichlet and Neumann problems*
- **Author(s)**: Victor Cañulef-Aguilar, Duvan Henao
- **Copyright**: Copyright © 2019 Victor Cañulef-Aguilar, Duvan Henao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1906.09110 (`arXiv:1906.09110v1`); arXiv math.AP (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Module Architecture

The formalization is organized under `namespace Papers.arxiv_1906_09110` across nineteen focused
submodules in `Papers/arxiv_1906_09110/`:

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Planar-complex isometry, Poisson/conjugate Poisson kernels, Hölder norms/seminorms, sphere inversion, Neumann Green's function, `HoledDomain`, `poincareConstant`, `geomConstantB`, `IsNeumannSolution` |
| `RelationFormula.lean` | Interior Dirichlet–Neumann relation formula (Theorem 1.3), polar gradient rotation identity (Corollary 1.4), and Schwarz integral formula / holomorphicity of $u - i\omega$ (Remark 1.6) |
| `ConjugateConvHolder.lean` | Exterior conjugate Poisson convolution $C^{0,\alpha}$ estimates (Lemmas 4.1–4.2, Propositions 4.1–4.2) |
| `PoissonSingleLayerHolder.lean` | Exterior Poisson kernel normalization and supremum bound (Lemma 4.3, Eq. (4.3)), angular/radial increments (Lemma 4.4 counterexample + exponent-$\alpha$ repair, Lemma 4.5), and annulus Hölder bound (Proposition 4.3) |
| `ExteriorRelationFormula.lean` | Exterior disk Dirichlet–Neumann relation formula and polar gradient identities (Remarks 1.2 and 1.5, `holder1906.tex:349–354, 398–403`) |
| `UnitCircleLayerHolder.lean` | Exterior Poisson $C^{2,\alpha}$ estimates (Proposition 4.4 counterexample + $g', g''$ repair) and unit-circle logarithmic single-layer $C^{2,\alpha}$ estimates (Proposition 4.5) |
| `InteriorHarmonicCutoff.lean` | Interior harmonic ball/annulus $L^1$-to-$C^{k,\alpha}$ estimates (Lemma 5.1, Proposition 5.1) and inner/outer cutoff Laplacian $C^{0,\alpha}$ bounds (Lemmas 5.2 and 5.5) |
| `AnnulusGreenRepresentation.lean` | Smooth compact-support Green's identity (Eq. (5.3)) and inner-circle cutoff Neumann Green's representation (Proposition 5.2) |
| `AnnulusGreenOuter.lean` | Outer-circle cutoff Neumann Green's representation (Proposition 5.10 counterexample + $\partial B_{r_0}$ repair) |
| `CircularBoundaryGreen.lean` | Rescaled circular single-layer (Proposition 5.5) and Neumann Green's function (Proposition 5.6, Eq. (5.4)) $C^{2,\alpha}$ bounds |
| `InteriorCollarGreen.lean` | Kelvin-inverted interior collar Neumann Green's function $C^{2,\alpha}$ bounds (Proposition 5.11) |
| `ReflectedLogPotential.lean` | Reflected logarithmic volume potential $C^{2,\alpha}$ bounds on annuli (Lemma 5.3, inner and outer variants) |
| `NewtonianAndGreenVolume.lean` | Newtonian potential Schauder estimates on annuli (Proposition 5.3) and Neumann Green volume potential $C^{2,\alpha}$ bounds (Proposition 5.4) |
| `AnnularTraceAndPoincare.lean` | Classical $C^1$ annular trace inequality, Lipschitz-domain regularity of `HoledDomain`, and unconditional Sobolev $W^{1,2}$ Poincaré inequality (Eq. (1.4)) |
| `AnnularSobolevTrace.lean` | Canonical Sobolev $H^1 = W^{1,2}$ boundary trace operator on annuli and full Sobolev $H^1$ annular trace inequality (Lemma 5.4) |
| `NeumannEnergyAndL1.lean` | Divergence-theorem Neumann energy identity and global $L^1(E)$ estimate (Proposition 5.7) |
| `CollarRegularity.lean` | Squared-norm radial cutoffs, boundary $C^{1,\alpha}(\partial E)$ separation, and centered inner/outer collar $L^1$-to-$C^{2,\alpha}$ estimates |
| `HoledCollarRegularity.lean` | Regularity near excised circular holes (Proposition 5.8) and near the exterior boundary circle (Proposition 5.12) |
| `GlobalRegularity.lean` | Interior regularity (Proposition 5.9), radial-projection Hölder gluing, and global $C^{2,\alpha}(E)$ Neumann estimates (Theorem 5.6, Theorem 1.1) |

---

## Complete TeX-to-Lean Declaration Map

In `holder1906.tex`, `thm`, `cor`, `lem`, `defin`, `rem`, and `exa` share a single per-section
counter, while `proposition` uses an independent per-section counter. All compiled numbers below
match `holder1906.tex` verbatim.

| Compiled TeX Item / Location (`holder1906.tex`) | Mathematical Object / Result | Lean Declaration (`Papers.arxiv_1906_09110.*`) | Module |
| :--- | :--- | :--- | :--- |
| Eq. (1.1), Eq. (1.3) (L169–202) | Perforated domain $E = B(z_0,r_0) \setminus \bigcup_{k=1}^n \overline{B(z_k,r_k)}$ at separation scale $d$ | `HoledDomain`, `HoledDomain.domain`, `HoledDomain.boundary` | `Defs.lean` |
| Eq. (1.2) (L159–178) | Zero-mean classical Neumann problem with boundary compatibility | `IsNeumannSolution`, `HoledDomain.IsBoundaryC1Holder` | `Defs.lean` |
| Eq. (1.4) (L205–209) | Sobolev $H^1(E)$ Poincaré constant $C_P(E)$ | `HoledDomain.poincareConstant`, `poincare_l2_le_of_zero_mean` | `Defs.lean`, `AnnularTraceAndPoincare.lean` |
| Eq. (1.5) (L212–214) | Geometric constant $B(E)$ | `HoledDomain.geomConstantB` | `Defs.lean` |
| **Theorem 1.1** (L216–223) | Main quantitative global $C^{2,\alpha}(E)$ estimates for the Neumann problem | `neumann_holed_domain_c2_holder` | `GlobalRegularity.lean` |
| Eq. (1.7), Eq. (1.8) (L295–300) | Radial Poisson kernel $P_r(\phi)$ and conjugate kernel $K_r(\phi)$ | `poissonKernelRadial`, `conjugatePoissonKernel` | `Defs.lean` |
| Eq. (1.9)–(1.11) (L310–347) | Disk Dirichlet/Neumann operators and conjugate integral | `diskDirichletIntegral`, `diskNeumannIntegral`, `diskConjugateIntegral` | `Defs.lean` |
| **Theorem 1.3** (L367–377) | Interior Dirichlet–Neumann relation formula on the unit disk | `relation_formula_dirichlet`, `relation_formula_neumann` | `RelationFormula.lean` |
| **Corollary 1.4** (L379–385) | Polar gradient $\pi/2$-rotation relation between $u$ and $\omega$ | `dirichlet_grad_eq_rotate_neumann_grad` | `RelationFormula.lean` |
| **Remarks 1.2, 1.5, 1.6** (L349–354, L398–410) | Exterior disk Dirichlet–Neumann relation formulas and Schwarz integral / holomorphicity of $u - i\omega$ | `exterior_relation_formula_dirichlet`, `exterior_relation_formula_neumann`, `schwarz_integral_formula`, `holomorphic_dirichlet_sub_I_neumann` | `ExteriorRelationFormula.lean`, `RelationFormula.lean` |
| Section 2 (L429–449) | Hölder norms/seminorms, sphere inversion $x^*$, fundamental solution $\Phi$, corrector $\phi^x$, $G_N$ | `supNormOn`, `holderSeminormOn`, `c1HolderSeminormOn`, `c2HolderSeminormOn`, `sphereInversion`, `fundamentalSolution2D`, `neumannCorrector`, `neumannGreenKernel` | `Defs.lean` |
| **Lemma 4.1**, Eq. (4.1) (L517–524) | Radial Hölder increment of the exterior conjugate Poisson convolution | `conjugateConv_radial_holder` | `ConjugateConvHolder.lean` |
| **Lemma 4.2** (L548–551) | Angular Lipschitz increment of the exterior conjugate Poisson convolution | `conjugateConv_angular_lip` | `ConjugateConvHolder.lean` |
| **Proposition 4.1** (L575–579) | Euclidean $C^{0,\alpha}$ seminorm bound for $\omega$ on $\{1 < |x| \le 2\}$ | `conjugateConv_holder_annulus` | `ConjugateConvHolder.lean` |
| **Proposition 4.2** (L600–603) | Uniform $L^\infty$ bound for $\omega$ on $\{1 < |x| \le 2\}$ | `conjugateConv_sup_annulus` | `ConjugateConvHolder.lean` |
| **Lemma 4.3**, Eq. (4.2)–(4.3) (L610–622) | Supremum bound for exterior Poisson integral and kernel normalization identity | `exteriorPoisson_sup_bound`, `exterior_poisson_kernel_integral` | `PoissonSingleLayerHolder.lean` |
| **Lemma 4.4** (L625–636) | Angular increment of exterior Poisson integral (printed exponent-1 typo refuted; exponent-$\alpha$ bound proved) | `exteriorPoisson_angular_lip_false`, `exteriorPoisson_angular_holder` | `PoissonSingleLayerHolder.lean` |
| **Lemma 4.5** (L638–641) | Radial Hölder increment of exterior Poisson integral ($1 < r_2 < r_1 \le 2$) | `exteriorPoisson_radial_holder` | `PoissonSingleLayerHolder.lean` |
| **Proposition 4.3** (L675–679) | Full $C^{0,\alpha}$ annulus seminorm bound for exterior Poisson integral | `exteriorPoisson_holder_annulus` | `PoissonSingleLayerHolder.lean` |
| **Proposition 4.4** (L692–698) | $C^{2,\alpha}$ bounds for exterior Poisson integral (printed $Du$ RHS typo refuted; $g', g''$ bounds proved) | `exteriorPoisson_c1_without_deriv_false`, `exteriorPoisson_c2_holder` | `UnitCircleLayerHolder.lean` |
| **Proposition 4.5** (L707–713) | $C^{2,\alpha}(\{1 < |x| < 2\})$ bounds for unit-circle logarithmic single-layer potential | `unitCircle_singleLayer_c2_holder` | `UnitCircleLayerHolder.lean` |
| **Lemma 5.1** (L794–798) | Local $L^1 \to L^\infty / C^k$ interior harmonic derivative estimates on balls | `harmonic_ball_norm_le_l1`, `harmonic_ball_deriv_le_l1` | `InteriorHarmonicCutoff.lean` |
| **Proposition 5.1** (L803–809) | Interior annular $L^1(\Omega) \to C^{k,\alpha}(\Omega')$ harmonic estimates | `harmonic_annulus_interior_holder` | `InteriorHarmonicCutoff.lean` |
| **Lemma 5.2** (L812–816) | Global $L^\infty$ and $C^{0,\alpha}(\mathbb{R}^2)$ bounds for inner-cutoff Laplacian $\Delta(v \zeta)$ | `cutoff_laplacian_holder_interior` | `InteriorHarmonicCutoff.lean` |
| **Proposition 5.2**, Eq. (5.3) (L845–871) | Inner-circle cutoff Neumann Green's representation on an annulus | `green_identity_compact_support`, `annulus_neumann_green_repr_inner` | `AnnulusGreenRepresentation.lean` |
| **Proposition 5.3** (L873–879) | Annular $C^{2,\alpha}$ Schauder estimates for the 2D Newtonian potential | `newtonian_potential_annulus_schauder` | `NewtonianAndGreenVolume.lean` |
| **Lemma 5.3**, Eq. (5.4) (L927–939) | Annular $C^{2,\alpha}$ estimates for the Kelvin-reflected logarithmic volume potential | `reflected_log_potential_bounds`, `reflected_log_potential_bounds_outer` | `ReflectedLogPotential.lean` |
| **Proposition 5.4** (L948–954) | Annular $C^{2,\alpha}$ estimates for the Neumann Green volume potential | `neumann_green_volume_potential_bounds`, `neumann_green_volume_potential_bounds_outer` | `NewtonianAndGreenVolume.lean` |
| **Proposition 5.5** (L959–965) | Rescaled $C^{2,\alpha}$ estimates on $B_{R+d} \setminus \overline{B_R}$ for circular single-layer potential | `circle_singleLayer_rescaled_bounds` | `CircularBoundaryGreen.lean` |
| **Proposition 5.6** (L971–984) | Rescaled $C^{2,\alpha}$ estimates on $B_{R+d} \setminus \overline{B_R}$ for circular Neumann Green layer potential | `neumannGreenKernel_on_sphere`, `circle_neumann_green_bounds` | `CircularBoundaryGreen.lean` |
| **Lemma 5.4** (L991–995) | Sobolev $H^1$ annular boundary-circle $L^2$ trace inequality (plus classical $C^1$ specialization) | `annulusTrace`, `annulus_trace_l2_bound`, `annulus_trace_l2_bound_of_contDiffOn` | `AnnularSobolevTrace.lean`, `AnnularTraceAndPoincare.lean` |
| **Proposition 5.7** (L1004–1018) | Global $L^1(E)$ bound $\|u\|_{L^1(E)} \le C \cdot B \|g\|_\infty$ for the holed-domain Neumann solution | `neumann_energy_identity`, `neumann_holed_l1_bound` | `NeumannEnergyAndL1.lean` |
| **Proposition 5.8** (L1023–1029) | $C^{2,\alpha}$ regularity near the circular holes $A = \bigcup_{k=1}^n B(z_k, r_k + d/3) \setminus \overline{B(z_k, r_k)}$ | `holed_inner_collars_c2_l1`, `neumann_inner_collars_regularity` | `HoledCollarRegularity.lean` |
| **Proposition 5.9** (L1037–1046) | Interior $L^\infty$ and $C^{2,\alpha}$ regularity on $E' = B(z_0, r_0 - d/3) \setminus \bigcup_{k=1}^n B(z_k, r_k + d/3)$ | `neumann_interior_deriv_regularity`, `neumann_interior_regularity` | `GlobalRegularity.lean` |
| **Proposition 5.10** (L1062–1066) | Outer-circle cutoff Neumann Green's representation (printed $\partial B_R$ typo refuted; $\partial B_{r_0}$ formula proved) | `annulus_neumann_green_repr_outer_printed_false`, `annulus_neumann_green_repr_outer` | `AnnulusGreenOuter.lean` |
| **Lemma 5.5** (L1073–1078) | Global $L^\infty$ and $C^{0,\alpha}(\mathbb{R}^2)$ bounds for outer-cutoff Laplacian $\Delta(v \zeta)$ | `cutoff_laplacian_holder_exterior` | `InteriorHarmonicCutoff.lean` |
| **Proposition 5.11** (L1080–1086) | Interior-collar $C^{2,\alpha}$ bounds on $B(0, r_0) \setminus \overline{B(0, r_0 - d/3)}$ for $\partial B_{r_0}$ Green potential | `circle_neumann_green_bounds_interior` | `InteriorCollarGreen.lean` |
| **Proposition 5.12** (L1088–1095) | $C^{2,\alpha}$ regularity near the exterior boundary $B(z_0, r_0) \setminus \overline{B(z_0, r_0 - d/3)}$ | `holed_outer_collar_c2_l1`, `neumann_outer_collar_regularity` | `HoledCollarRegularity.lean` |
| **Theorem 5.6** (L1104–1111) | Quantitative global $C^{2,\alpha}(E)$ regularity ($L^1$-form and $B(E)$-form) | `neumann_holed_domain_c2_holder_l1`, `neumann_holed_domain_c2_holder_with_B` | `GlobalRegularity.lean` |

---

## Formalization Notes

During the formalization of Victor Cañulef-Aguilar and Duvan Henao, *"Hölder estimates for the
Neumann problem in a domain with holes and a relation formula between the Dirichlet and Neumann
problems"* (`arXiv:1906.09110v1`, `holder1906.tex`), three local typographical slips in intermediate
statements and one minor notation typo were identified. None affects the downstream theorems of the
paper: for each of the three intermediate slips, we prove both a public counterexample theorem
refuting the literal printed display under standard Lean axioms and the intended theorem that
recovers all downstream results unchanged.

### 1. Lemma 4.4 (`holder1906.tex:625–636`): Omitted Exponent $\alpha$ in the Angular Exterior Poisson Increment

- **Printed statement (`holder1906.tex:625–628`)**:
  For $g \in C_{\mathrm{per}}^{0,\alpha}$, $r > 1$, $|\phi_1 - \phi_2| \le \pi$, and $u$ given by
  the exterior Poisson integral Eq. (4.2),
  $$|u(r e^{i\phi_1}) - u(r e^{i\phi_2})| \le C [g]_{0,\alpha} |r e^{i\phi_1} - r e^{i\phi_2}|.$$
- **Mathematical note**:
  Line 627 omits the Hölder exponent $\alpha$ on the right-hand side. The authors' own proof
  immediately below (`holder1906.tex:631–635`) shifts the integration variable using the Poisson
  kernel normalization Eq. (4.3) and derives the intended $\alpha$-Hölder bound
  $$|u(r e^{i\phi_1}) - u(r e^{i\phi_2})| \le C' [g]_{0,\alpha} |r e^{i\phi_1} - r e^{i\phi_2}|^\alpha,$$
  which is then the bound applied in the proof of Proposition 4.3 (`holder1906.tex:684`). The
  literal exponent-$1$ statement on line 627 cannot hold uniformly for $r > 1$: taking
  $g(\tau) = |\sin(\tau/2)|^\alpha \in C_{\mathrm{per}}^{0,\alpha}$ and letting $r \to 1^+$ gives
  $u(r e^{i\phi}) \to -g(\phi)$, so a uniform Lipschitz bound in $r > 1$ would force $g$ to be
  Lipschitz at $0$, contradicting $g(\phi) \ge (\phi / \pi)^\alpha$ as $\phi \to 0^+$.
- **Lean formalization**:
  - `Papers.arxiv_1906_09110.exteriorPoisson_angular_lip_false` (`PoissonSingleLayerHolder.lean`)
    refutes the literal exponent-$1$ inequality for every $0 < \alpha < 1$ using
    $g(\tau) = |\sin(\tau / 2)|^\alpha$.
  - `Papers.arxiv_1906_09110.exteriorPoisson_angular_holder` (`PoissonSingleLayerHolder.lean`)
    proves the intended exponent-$\alpha$ bound from `holder1906.tex:635` (with explicit constant
    $(\pi / 2)^\alpha$), which combines with Lemma 4.5 (`exteriorPoisson_radial_holder`) to prove
    Proposition 4.3 (`exteriorPoisson_holder_annulus`) exactly as stated.

### 2. Proposition 4.4 (`holder1906.tex:692–705`): $g$ Printed in Place of $g'$ in the First-Derivative Bounds

- **Printed statement (`holder1906.tex:692–698`)**:
  For $g \in C_{\mathrm{per}}^{2,\alpha}$ and $u$ the exterior Poisson integral Eq. (4.2) on
  $1 < |x| < 2$:
  - $\|Du\|_\infty \le C (\|g\|_\infty + [g]_{0,\alpha})$,
  - $[Du]_{0,\alpha} \le C (\|g\|_\infty + [g]_{0,\alpha})$,
  - $\|D^2 u\|_\infty \le C (\|g'\|_\infty + [g']_{0,\alpha} + \|g''\|_\infty + [g'']_{0,\alpha})$,
  - $[D^2 u]_{0,\alpha} \le C (\|g'\|_\infty + [g']_{0,\alpha} + \|g''\|_\infty + [g'']_{0,\alpha})$.
- **Mathematical note**:
  Lines 694–695 copy-paste $\|g\|_\infty + [g]_{0,\alpha}$ instead of
  $\|g'\|_\infty + [g']_{0,\alpha}$, whereas lines 696–697 already use $g'$ and $g''$, and the
  proof on line 703 invokes the relation formula (Theorem 1.3 and Remark 1.5), under which $Du$ is
  expressed in terms of the exterior Poisson and conjugate Poisson convolutions of $g'$ rather than
  $g$. Indeed, for the smooth $2\pi$-periodic family
  $g_\delta(\tau) = \sqrt{\delta^2 + 2(1 - \cos\tau)}$ ($0 < \delta < 1/2$), both
  $\|g_\delta\|_\infty \le 3$ and $[g_\delta]_{0,\alpha} \le 6$ remain uniformly bounded while
  $|\partial_{x_1} u_\delta(1 + \delta)|$ grows like $\log(1 / \delta) \to \infty$ as
  $\delta \to 0^+$.
- **Lean formalization**:
  - `Papers.arxiv_1906_09110.exteriorPoisson_c1_without_deriv_false` (`UnitCircleLayerHolder.lean`)
    refutes the literal first-derivative bound $\|Du\|_\infty \le C (\|g\|_\infty + [g]_{0,\alpha})$
    for every $0 < \alpha < 1$ using $g_\delta(\tau) = \sqrt{\delta^2 + 2(1 - \cos\tau)}$.
  - `Papers.arxiv_1906_09110.exteriorPoisson_c2_holder` (`UnitCircleLayerHolder.lean`) proves the
    intended $C^{2,\alpha}$ estimates with $\|g'\|_\infty + [g']_{0,\alpha}$ on the right-hand side
    of the first-derivative bounds.
  - Proposition 4.5 (`unitCircle_singleLayer_c2_holder`) applies the exterior Neumann relation
    formula directly to the logarithmic single-layer potential in terms of $g$ and $g'$, and holds
    exactly as stated in `holder1906.tex:707–713`.

### 3. Proposition 5.10 (`holder1906.tex:1062–1070`): Boundary Integral on $\partial B_R$ vs. $\partial B_{r_0}$

- **Printed statement (`holder1906.tex:1062–1066`)**:
  With $R = r_0 - d$, $\Omega = \{x : R < |x| < R + d\}$, $v$ harmonic in $\Omega$, $\zeta = 0$ on
  $|x| \le R + d/3$ and $\zeta = 1$ on $|x| \ge R + 2d/3$, and $u = \zeta v$:
  $$u(x) = C + \int_{\partial B_R} \frac{\partial u}{\partial \nu} (\Phi(y - x) - \phi^x(y))\,dS(y)
    - \int_\Omega \Delta u (\Phi(y - x) - \phi^x(y))\,dy.$$
- **Mathematical note**:
  Line 1065 retains $\partial B_R$ (a copy-paste slip from Proposition 5.2 on line 848) where
  $u = \zeta v$ vanishes identically, so the boundary integral over $\partial B_R$ is identically
  zero and fails to reproduce a non-constant harmonic function such as $v(x) = x_0$ on
  $R + 2d/3 < |x| < r_0$. As indicated on line 1059 and used immediately below in Proposition 5.11
  (`holder1906.tex:1080–1086`), the active boundary is the outer circle $\partial B_{r_0}$
  ($r_0 = R + d$), with sphere inversion and Neumann corrector $\phi^x$ taken with respect to
  $\partial B_{r_0}$ and outward unit normal $\nu(y) = y / r_0$.
- **Lean formalization**:
  - `Papers.arxiv_1906_09110.annulus_neumann_green_repr_outer_printed_false`
    (`AnnulusGreenOuter.lean`) refutes the literal $\partial B_R$ formula using the linear harmonic
    function $v(x) = x_0$ on $R = 1$, $d = 3$.
  - `Papers.arxiv_1906_09110.annulus_neumann_green_repr_outer` (`AnnulusGreenOuter.lean`) proves
    the intended outer-circle Green's representation on $\Omega = B_{r_0} \setminus \overline{B_R}$
    with boundary integral over $\partial B_{r_0}$, explicit additive constant
    $(\pi r_0^2)^{-1} \int_\Omega u$, and `neumannGreenKernel r₀`, which feeds directly into
    Proposition 5.12 (`neumann_outer_collar_regularity`), Theorem 5.6, and Theorem 1.1.

### 4. Minor Notation Typo in Section 2 (`holder1906.tex:448`)

- Line 448 prints the Neumann Green's function as $G_N(x, y) := \Phi(x) - \phi^x(y)$ rather than
  $\Phi(y - x) - \phi^x(y)$, which is the definition used everywhere else in the paper
  (Propositions 5.2 and 5.10 on lines 848 and 1065, and Eq. (5.4) / line 981). In `Defs.lean`,
  `Papers.arxiv_1906_09110.neumannGreenKernel` is defined as
  `fundamentalSolution2D (y - x) - neumannCorrector R x y`.
