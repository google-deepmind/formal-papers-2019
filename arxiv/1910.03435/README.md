# Lean 4 Formalization of *A Phase Model with Large Time Delayed Coupling* (`arXiv:1910.03435v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Phase Model with Large Time Delayed Coupling*
- **Author(s)**: Isam Al-Darabsah, Sue Ann Campbell
- **Copyright**: Copyright © 2019 Isam Al-Darabsah, Sue Ann Campbell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1910.03435 (`arXiv:1910.03435v4`); DOI: https://doi.org/10.1016/j.physd.2020.132559
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

The notes below record six mathematical discrepancies observed while formalizing Isam
Al-Darabsah and Sue Ann Campbell, *"A Phase Model with Large Time Delayed Coupling"*
(`arXiv:1910.03435v4`, compiled source `AC_I_arxiv_Final.tex`),
together with the corresponding formal counterexamples and amended statements proved in Lean 4.

### 1. Adjoint Normalization Factor in the Appendix Phase Reduction (Section 2 & Appendix A)

- **Source location**: Section 2 (line 433) and Appendix A, Eqs. (A.11)--(A.12)
  (lines 1723--1758) of `AC_I_arxiv_Final.tex` (`arXiv:1910.03435v4`).
- **Note**: After rescaling time by $\rho \mapsto \Omega \rho$, the $2\pi$-periodic orbit
  $\gamma(\rho) = \tilde{\mathbf{X}}(\rho/\Omega)$ solves
  $\gamma'(\rho) = \Omega^{-1} \mathbf{F}(\gamma(\rho))$ (Appendix Eqs. (A.2) and (A.7)), and
  the inhomogeneous term $b_i$ in Eq. (A.9) carries an overall factor $\Omega^{-1}$.
  However, Eq. (A.11) (and line 433) states the unscaled normalization condition
  $\frac{1}{2\pi}\int_0^{2\pi} Q_i^T(\rho, \varphi_i) \mathbf{F}(\gamma(\rho + \varphi_i))\,d\rho = 1$
  (and line 1746 omits $\Omega^{-1}$ on the right-hand side and writes $D\mathbf{F}[\gamma]$ for
  $\mathbf{F}[\gamma]$). When $\Omega \neq 1$, substituting $b_i$ from Eq. (A.9) and the
  literal normalization in Eq. (A.11) into the Fredholm orthogonality condition Eq. (A.12)
  yields $\dot{\varphi}_i = H(\dots)$ rather than Eq. (A.13)
  ($\dot{\varphi}_i = \Omega^{-1} H(\dots)$). Normalizing $Q_i$ against
  $\gamma'(\rho + \varphi_i) = \Omega^{-1} \mathbf{F}(\gamma(\rho + \varphi_i))$, namely
  $\frac{1}{2\pi\Omega}\int_0^{2\pi} Q_i^T(\rho, \varphi_i) \mathbf{F}(\gamma(\rho + \varphi_i))\,d\rho = 1$,
  restores Eq. (A.13) identically.
- **Lean formalization**:
  - Counterexample: `Papers.arxiv_1910_03435.appendix_app9_normalization_counterexample` in
    `Papers/arxiv_1910_03435/PhaseReduction.lean` constructs a planar harmonic oscillator on
    `EuclideanSpace ℝ (Fin 2)` with $\Omega = 2$, $\gamma(\rho) = (\cos\rho, \sin\rho)$,
    $\mathbf{F}(x_0, x_1) = (-2x_1, 2x_0)$, $\mathbf{G}(x, y) = (0, 2y_0)$, and adjoint solution
    $q(\rho) = (-\frac{1}{2}\sin\rho, \frac{1}{2}\cos\rho)$, showing that $q$ satisfies Eq. (A.10)
    and literal Eq. (A.11) with $H(0) = \frac{1}{2}$, yet Fredholm orthogonality forces
    $\dot{\varphi}_1 = \frac{1}{2} \neq \frac{1}{4} = \Omega^{-1} H(0)$.
  - Repaired derivation: `Papers.arxiv_1910_03435.appendix_normalization_iff`,
    `Papers.arxiv_1910_03435.appendix_phaseDrift_repaired`,
    `Papers.arxiv_1910_03435.rescaledNetworkSol_phaseDrift_eq`, and
    `Papers.arxiv_1910_03435.fullDelayedPairSol_phaseDrift_eq` in
    `Papers/arxiv_1910_03435/PhaseReduction.lean`.

### 2. Zero-Root Multiplicity Condition in Proposition 3.4 (Section 3)

- **Source location**: Section 3, Proposition 3.4 (lines 670--678) of
  `AC_I_arxiv_Final.tex` (`arXiv:1910.03435v4`).
- **Note**: For $\eta > 0$, the characteristic quasipolynomial (Eq. (32)) is
  $\Delta(\lambda; \eta) = \lambda^2 + \eta(a + b)\lambda + \eta^2 a b(1 - e^{-2\lambda})$.
  Proposition 3.4 states that $\lambda = 0$ is a root of multiplicity two only when
  $(a b > 0 \wedge a + b < 0) \vee (a b < 0 \wedge a + b > 0)$ with $\eta = -(a + b)/(2 a b)$.
  While those conditions are sufficient and characterize the generic nondegenerate case
  $a b \neq 0$, in the degenerate case $a = b = 0$ the characteristic function simplifies to
  $\Delta(\lambda; \eta) = \lambda^2$, which also satisfies $\Delta(0; \eta) = 0$,
  $\Delta'(0; \eta) = 0$, and $\Delta''(0; \eta) = 2 \neq 0$ (multiplicity two) for every $\eta > 0$
  even though $a b = 0$.
- **Lean formalization**:
  - Counterexample: `Papers.arxiv_1910_03435.prop_3_4_counterexample` in
    `Papers/arxiv_1910_03435/Stability.lean` constructs explicit smooth $2\pi$-periodic coupling
    $H(\phi) = \cos(\phi + 1)$ with $\Omega = 1$, $\varepsilon = 1/(2\pi)$, $\tau = 2\pi$
    ($\eta = 1$), and in-phase locked state $(\omega^*, \psi^*) = (1, 0)$, where $a = b = 0$ and
    $\lambda = 0$ is a double root while $(a b > 0 \wedge a + b < 0) \vee (a b < 0 \wedge a + b > 0)$
    fails.
  - Repaired classification: `Papers.arxiv_1910_03435.prop_3_4_repaired` in
    `Papers/arxiv_1910_03435/Stability.lean` establishes the complete biconditional:
    $\Delta(0; \eta) = \Delta'(0; \eta) = 0 \iff (a = 0 \wedge b = 0) \vee
    (a b \neq 0 \wedge \eta = -(a + b)/(2 a b))$, with $\Delta''(0; \eta) \neq 0$ whenever
    $\Delta'(0; \eta) = 0$.

### 3. Cubic Taylor Coefficient in the Odd-Difference Expansion (Section 3.1)

- **Source location**: Section 3.1, Eq. (36) (lines 824--828) of
  `AC_I_arxiv_Final.tex` (`arXiv:1910.03435v4`).
- **Note**: Expanding $H(\psi - \alpha) - H(-\psi - \alpha)$ around $\psi = 0$ (where
  $\alpha = \omega\eta + \Omega\tau$), Eq. (36) (line 828) prints the two lowest-order terms as
  $2 H'(-\alpha)\psi + \frac{2}{3} H'''(-\alpha)\psi^3$. Because the cubic Taylor term of
  $H(\pm\psi - \alpha)$ carries $1/3! = 1/6$, the odd difference yields
  $2 \cdot \frac{1}{6} H'''(-\alpha)\psi^3 = \frac{1}{3} H'''(-\alpha)\psi^3$ rather than
  $\frac{2}{3} H'''(-\alpha)\psi^3$.
- **Lean formalization**:
  - Counterexample: `Papers.arxiv_1910_03435.odd_diff_taylor_printed_coeff_counterexample` in
    `Papers/arxiv_1910_03435/Pitchfork.lean` proves for the smooth $2\pi$-periodic interaction
    $H(\phi) = \sin\phi$ at $\alpha = 0$ that the difference
    $(H(\psi - \alpha) - H(-\psi - \alpha)) - (2 H'(-\alpha)\psi + \frac{2}{3} H'''(-\alpha)\psi^3)$
    is not $O(\psi^4)$ as $\psi \to 0$.
  - Repaired expansion: `Papers.arxiv_1910_03435.odd_diff_taylor_cubic_order` in
    `Papers/arxiv_1910_03435/Pitchfork.lean` proves that for every $C^4$ function $H$,
    $H(\psi - \alpha) - H(-\psi - \alpha) = 2 H'(-\alpha)\psi + \frac{1}{3} H'''(-\alpha)\psi^3
    + O(\psi^4)$.

### 4. Pitchfork Nondegeneracy Criterion at Condition (1) (Section 3.1)

- **Source location**: Section 3.1, Eqs. (36)--(37) and surrounding text (lines 828--838) of
  `AC_I_arxiv_Final.tex` (`arXiv:1910.03435v4`).
- **Note**: Expanding the coupled locking equations around $\psi = 0$ at a Condition (1)
  point ($H'(-\alpha^*) = 0$), lines 829--834 treat $\omega$ as constant in $\psi$ to order
  $O(\psi)$ and state $H'''(-\alpha^*) \neq 0$ as the triple-root / pitchfork nondegeneracy
  condition. However, eliminating $\omega = \widetilde{\omega}(\tau, \psi)$ from the even sum
  equation $\omega - \frac{1}{2\Omega}[H(\psi - \omega\eta - \Omega\tau) + H(-\psi - \omega\eta - \Omega\tau)] = 0$
  via the Implicit Function Theorem produces a quadratic frequency shift
  $\partial_\psi^2 \widetilde{\omega}(\tau^*, 0) = \frac{1}{\Omega} H''(-\alpha^*)$. Substituting
  $\widetilde{\omega}(\tau^*, \psi)$ into the odd difference equation yields the exact
  Lyapunov--Schmidt third derivative
  $\partial_\psi^3 g(\tau^*, 0) = 6\bigl(\frac{1}{3} H'''(-\alpha^*) - \varepsilon\tau^*
  (H''(-\alpha^*))^2\bigr)$. Thus $H'''(-\alpha^*) \neq 0$ is neither necessary nor sufficient in
  general: the sharp nondegeneracy condition for a cubic pitchfork bifurcation is
  $\frac{1}{3} H'''(-\alpha^*) - \varepsilon\tau^*(H''(-\alpha^*))^2 \neq 0$.
- **Lean formalization**:
  - Counterexample: `Papers.arxiv_1910_03435.bif_condOne_printed_hH3_counterexample` in
    `Papers/arxiv_1910_03435/Pitchfork.lean` exhibits $H(\phi) = \cos\phi$ with $\Omega = 1$,
    $\varepsilon = 1$, $\tau^* = \pi$, $\omega^* = 1$, where all Condition (1) hypotheses hold and
    a genuine symmetric `1`-to-`3` pitchfork occurs (with cubic coefficient $-\pi \neq 0$) even
    though $H'''(-\alpha^*) = \sin(-2\pi) = 0$.
  - Amended theorems: `Papers.arxiv_1910_03435.bif_condOne_pitchfork_branch` and
    `Papers.arxiv_1910_03435.bif_condOne_antiPhase_pitchfork_branch` in
    `Papers/arxiv_1910_03435/Pitchfork.lean` prove the full coupled Lyapunov--Schmidt pitchfork
    bifurcation under the exact condition
    $\frac{1}{3} H'''(\psi^* - \alpha^*) - \varepsilon\tau^*(H''(\psi^* - \alpha^*))^2 \neq 0$.

### 5. Prefactor in the Small-Delay Phase-Difference ODE (Section 3.2)

- **Source location**: Section 3.2, Eqs. (43)--(45) (lines 890--906) of
  `AC_I_arxiv_Final.tex` (`arXiv:1910.03435v4`).
- **Note**: Subtracting the two small-delay phase-deviation equations in Eq. (43),
  $\dot{\varphi}_1 = \frac{1}{\Omega} H(\varphi_2 - \varphi_1 - \Omega\tau)$ and
  $\dot{\varphi}_2 = \frac{1}{\Omega} H(\varphi_1 - \varphi_2 - \Omega\tau)$, for
  $\phi = \varphi_2 - \varphi_1$ yields
  $\dot{\phi} = -\frac{1}{\Omega}[H(\phi - \Omega\tau) - H(-\phi - \Omega\tau)]$.
  Equation (44) instead prints the prefactor $-2\varepsilon$ (carried over from the
  unrescaled notation in a cited reference), which differs from $-\frac{1}{\Omega}$ whenever
  $2\varepsilon\Omega \neq 1$; likewise, Eq. (45) omits the $1/\Omega$ factor in
  $\overline{a}, \overline{b}$ relative to $a, b$ in Eq. (30).
- **Lean formalization**:
  - Counterexample: `Papers.arxiv_1910_03435.smallDelayPhaseDiff_printed_prefactor_counterexample`
    in `Papers/arxiv_1910_03435/SmallDelay.lean` constructs an explicit global solution of Eq. (43)
    with $H(\theta) = \sin\theta$, $\Omega = 1$, $\varepsilon = 1/10$, $\tau = 0$,
    $\varphi_1(t) = \arctan(e^{-2t})$, and $\varphi_2(t) = -\arctan(e^{-2t})$, whose phase
    difference $\phi = \varphi_2 - \varphi_1$ has $\phi(0) = -\pi/2$ and derivative
    $\phi'(0) = 2 \neq 2/5 = -2\varepsilon[H(\phi(0)) - H(-\phi(0))]$ at $t = 0$.
  - Repaired derivation: `Papers.arxiv_1910_03435.smallDelayPhaseDiff_hasDerivAt` and
    `Papers.arxiv_1910_03435.smallDelaySlopeSum` in `Papers/arxiv_1910_03435/SmallDelay.lean`
    formalize the exact derivative
    $-\frac{1}{\Omega}[H(\phi - \Omega\tau) - H(-\phi - \Omega\tau)]$ and slope sum
    $\frac{1}{\Omega}[H'(\phi^* - \Omega\tau) + H'(-\phi^* - \Omega\tau)]$.

### 6. Printed Second-Branch Frequency Deviation in Section 4.2

- **Source location**: Section 4.2, Eq. (53) and text (lines 1293--1307) of
  `AC_I_arxiv_Final.tex` (`arXiv:1910.03435v4`).
- **Note**: For Morris--Lecar Parameter Set II ($\Omega = 0.455$, $\varepsilon = 0.001$)
  with four-harmonic interaction $H_{II}$ (Eq. (49)) at delay $\tau = 2205$, the text lists four
  out-of-phase phase-locked solutions with $\psi^*_1 = 1.85996$, $\psi^*_2 = 2.13981$,
  $\psi^*_3 = 2\pi - \psi^*_1 = 4.42323$, $\psi^*_4 = 2\pi - \psi^*_2 = 4.14338$, and states
  $\omega^*_1 = \omega^*_3 = 0.14125$ and $\omega^*_2 = \omega^*_4 = 0.14125$. While
  $(\omega_1^*, \psi_1^*) \approx (0.141246, 1.859957)$ satisfies Eq. (53) on the first symmetric
  pair, substituting $(\omega, \psi) = (0.14125, 2.13981)$ into the first phase-locking equation
  yields a nonzero residual
  $\omega - \Omega^{-1} H_{II}(\psi - \omega\eta - \Omega\tau) \approx 0.838 > 0$. Solving
  Eq. (53) near $\psi_2^* \approx 2.139810$ yields the actual frequency deviation
  $\omega_2^* = \omega_4^* \approx 3.286269$.
- **Lean formalization**:
  - Refutation: `Papers.arxiv_1910_03435.setII_outOfPhase_printed_omega2_not_root` in
    `Papers/arxiv_1910_03435/MorrisLecarSetII.lean` formally proves
    $\neg \mathrm{IsMLLockedState}(\mathrm{morrisLecarSetII}, 2205, H_{II}, 0.14125, 2.13981)$.
  - Amended theorem: `Papers.arxiv_1910_03435.setII_tau2205_outOfPhase_solutions` in
    `Papers/arxiv_1910_03435/MorrisLecarSetII.lean` rigorously proves via Banach contraction the
    existence and spectral instability of all four out-of-phase solutions with
    $\omega_1^* \in [0.139, 0.144]$, $\psi_1^* \in [1.857, 1.862]$ and
    $\omega_2^* \in [3.284, 3.289]$, $\psi_2^* \in [2.137, 2.142]$.

*(Note: The rescaling factor $\Omega^{-1}$ omitted in the formula for $F_{\omega\omega}$ in the
sole body footnote of Section 3.1—body Footnote 1, line 812 of `AC_I_arxiv_Final.tex`, which does
not affect the nonvanishing condition $F_{\omega\omega} \neq 0$ for $\Omega > 0$—is proved in exact
form in `Papers.arxiv_1910_03435.iteratedDeriv_two_bifContourF_omega` in
`Papers/arxiv_1910_03435/Bifurcation.lean`.)*

## Scope

This development formalizes Sections 1--4 and Appendix A (Eqs. (1)--(53) and Eqs. (A.1)--(A.14))
of `AC_I_arxiv_Final.tex` (`arXiv:1910.03435v4`) in Lean 4 under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s.

Specifically, the formalization proves:
- **Sections 1--2 (`PhaseModel.lean`)**: uncoupled and delay-coupled oscillator ODEs (Eqs. (16)--(17)),
  delayed phase interaction function $H$ (Eq. (19): $2\pi$-periodicity, Leibniz differentiation,
  $C^\infty$ regularity), reduced delayed phase model (Eq. (20)) and equivalence with the fast-time
  total-phase ODEs (Eqs. (13)--(14)), phase-locked states (Eqs. (21)--(28)), unconditional
  intermediate-value existence and negative-slope multiplicity of in-phase and anti-phase
  frequencies, out-of-phase pairing symmetry (Proposition 2.1), and Remark 2.1 waveform periodicity.
- **Section 1 & Appendix A (`PhaseReduction.lean`)**: $n$-oscillator pairwise delayed network
  (Eq. (10)) and $\rho \mapsto \Omega\rho$ time-rescaling equivalence (Eq. (A.1)), exact $n = 2$
  equivalence with `IsFullDelayedPairSol`, orbit time-rescaling (Eqs. (A.2), (A.7)), end-to-end
  perturbation and Fredholm-orthogonality derivation of the reduced phase-drift equation
  (Eqs. (A.3)--(A.13)), repaired adjoint normalization, and small-delay Taylor approximation
  (Eqs. (12), (A.14)).
- **Section 3 (`Stability.lean`)**: linearized equations and characteristic quasipolynomial
  factorization (Eqs. (29)--(35)), generic and degenerate instability conditions
  (Propositions 3.1--3.2), open left-half-plane root bounds (Propositions 3.3 and 3.5), complete
  zero-root multiplicity classification and counterexample to the degenerate necessity claim
  (Proposition 3.4), exclusion of nonzero purely imaginary roots (Proposition 3.6), pair reflection
  symmetry (Remarks 3.1--3.2), and complete root-distribution trichotomy (Figure 3).
- **Section 3.1 Conditions & Fold (`Bifurcation.lean`)**: double-zero bifurcation conditions
  (1)--(3), contour derivatives, local Implicit Function Theorem saddle-node fold curve at
  Condition (2), and tangency characterization of Condition (3).
- **Section 3.1 Out-of-Phase Fold (`SaddleNode.lean`)**: Implicit Function Theorem out-of-phase
  $C^3$ saddle-node fold curve at Condition (3) and spectral stability/instability classification
  along the fold branch.
- **Section 3.1 Pitchfork (`Pitchfork.lean`)**: exact third-order Taylor expansion (with
  counterexample to the printed $\frac{2}{3}$ cubic coefficient in Eq. (36)), full
  Lyapunov--Schmidt symmetric `1`-to-`3` pitchfork bifurcation branches of genuine coupled
  phase-locked states at Condition (1) for $\psi^* = 0$ and $\psi^* = \pi$, and counterexample to
  the heuristic $H''' \neq 0$ condition.
- **Section 3.1 First-Fourier Reduction (`FirstFourier.lean`)**: first-Fourier-mode interaction
  reduction (Eqs. (38)--(42)), three-case out-of-phase multiplicity trichotomy, and concrete
  large-delay out-of-phase and pitchfork bifurcation witnesses.
- **Section 3.2 (`SmallDelay.lean`)**: small-delay phase-difference ODE (Eqs. (43)--(45), with
  counterexample to the printed $-2\varepsilon$ prefactor in Eq. (44)), Remark 3.3 zero-eigenvalue
  comparison (Eq. (46)), contraction frequency uniqueness, and spectral stability reduction.
- **Section 4 Model (`MorrisLecarModel.lean`)**: unnormalized and frequency-normalized diffusively
  delay-coupled Morris--Lecar DDEs (Eqs. (47)--(48)), $C^\infty$ smoothness, exact time-rescaling
  equivalence, exact identification with `IsFullDelayedPairSol` on `EuclideanSpace ℝ (Fin 2)`,
  four-harmonic interaction functions $H_I$ and $H_{II}$ (Eq. (49)), and certified rational
  trigonometric evaluation bounds.
- **Section 4.1 (`MorrisLecar.lean`)**: certified existence of four coexisting in-phase
  collective frequencies $\omega_1^* < \omega_2^* < \omega_3^* < \omega_4^*$ for Parameter Set I
  at $\tau = 90$ alternating between spectral stability and instability.
- **Sections 4.2--4.3 (`MorrisLecarSetII.lean`)**: certified 2D Banach contraction existence
  and spectral instability of all four out-of-phase phase-locked states for Parameter Set II at
  $\tau = 2205$ (Eq. (53)), formal refutation of the printed frequency on the second branch,
  uniform Cauchy--Schwarz derivative bound $|H_{II}'(\phi)| \le 2$, uniqueness of in-phase and
  anti-phase collective frequencies for Parameter Set II across all $\tau \in (0, 15)$, and
  certified delay-induced opposite stability switching witness in Section 4.3 (Remark 4.1).

## Module Structure

| Module | Source Section | Summary of Formalized Content |
|:--- |:--- |:--- |
| `Papers/arxiv_1910_03435/PhaseModel.lean` | Sections 1--2 | Coupled DDEs, $H$, phase locking (Proposition 2.1), Remark 2.1 |
| `Papers/arxiv_1910_03435/PhaseReduction.lean` | Section 1, Appendix A | Network rescaling, perturbation ODE, Fredholm reduction, small delay |
| `Papers/arxiv_1910_03435/Stability.lean` | Section 3 | Quasipolynomial roots, zero-root multiplicity, stability trichotomy |
| `Papers/arxiv_1910_03435/Bifurcation.lean` | Section 3.1 | Bifurcation conditions (1)--(3), contour derivatives, Condition (2) fold |
| `Papers/arxiv_1910_03435/SaddleNode.lean` | Section 3.1 | Out-of-phase $C^3$ saddle-node fold curve and stability at Condition (3) |
| `Papers/arxiv_1910_03435/Pitchfork.lean` | Section 3.1 | Cubic Taylor expansion and Lyapunov--Schmidt pitchfork at Condition (1) |
| `Papers/arxiv_1910_03435/FirstFourier.lean` | Section 3.1 | First-Fourier-mode reduction, out-of-phase trichotomy, witnesses |
| `Papers/arxiv_1910_03435/SmallDelay.lean` | Section 3.2 | Small-delay phase-difference ODE, Remark 3.3, uniqueness, stability |
| `Papers/arxiv_1910_03435/MorrisLecarModel.lean` | Sections 4, 4.1 | Morris--Lecar DDEs, $\mathbb{R}^2$ pair bridge, $H_I, H_{II}$, trig bounds |
| `Papers/arxiv_1910_03435/MorrisLecar.lean` | Section 4.1 | Parameter Set I ($\tau = 90$) four alternating in-phase branches |
| `Papers/arxiv_1910_03435/MorrisLecarSetII.lean` | Sections 4.2--4.3 | Parameter Set II ($\tau = 2205$) out-of-phase branches, formalization note, small delay |
