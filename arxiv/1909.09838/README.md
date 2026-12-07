# Stability for Coupled Waves with Locally Disturbed Kelvin–Voigt Damping

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Fathi Hassine and Nadia Souayeh, *Stability for coupled waves with locally disturbed Kelvin-Voigt damping* (`arXiv:1909.09838v1`).

## Formalization Notes

The notes below record seven intermediate statement and proof discrepancies identified in Fathi Hassine and Nadia Souayeh, *Stability for coupled waves with locally disturbed Kelvin-Voigt damping* (`arXiv:1909.09838v1`, `main.tex`), together with compiling Lean counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_1909_09838/ErrataCounterexamples.lean) and the corrected arguments used to prove the main results (Theorem 3.1, Theorem 4.1, Proposition 5.1, and Theorem 5.1).

### 1. Missing factor $i$ in the fourth component of Eq. (3.6) (`main.tex:447`)

- **Source location**: `main.tex` (`arXiv:1909.09838v1`), Section 3, Step 2 of the proof of Theorem 3.1, Eq. `(3.6)` (line 447).
- **Note**: Substituting $z = i\mu v - g$ from the second line of Eq. `(3.6)` into the fourth component $i\mu z - c v_{xx} - w = g_1$ yields
  $$
    \mu^2 v + c v_{xx} + i\mu u = -i\mu g + f - g_1,
  $$
  whereas line 447 omits the factor $i$ in front of $\mu g$ and prints $-\mu g + f - g_1$.
- **Lean counterexample**: [`Papers.arxiv_1909_09838.erratum_447_missing_I`](Papers/arxiv_1909_09838/ErrataCounterexamples.lean) constructs an explicit nonzero $U \in \mathcal{D}(\mathcal{A})$ for $c = 1, d = 1, \mu = 1$ with $(f, g, f_1, g_1) = (i I - \mathcal{A})U$ for which $-\mu g + f - g_1 \neq \mu^2 v + c v_{xx} + i\mu u$ in $L^2(-1, 1; \mathbb{C})$, while $-i\mu g + f - g_1 = \mu^2 v + c v_{xx} + i\mu u$ holds.
- **Resolution**: [`StrongStability.lean`](Papers/arxiv_1909_09838/StrongStability.lean) uses the exact right-hand side $-g_1 - i\mu g + f$ in the Fredholm resolvent reduction for $i\mu I - \mathcal{A}$.

### 2. Integer $2\sqrt{c}$ remark for the non-resonance condition Eq. (4.1) (`main.tex:558`)

- **Source location**: `main.tex` (`arXiv:1909.09838v1`), Section 4, remark following Theorem 4.1 (line 558).
- **Note**: Theorem 4.1 assumes $c > 1$ and $\sin(2\sqrt{c}\,n\pi) \neq O(n^{-1/2})$ (Eq. `(4.1)`). Line 558 remarks that Eq. `(4.1)` can be fulfilled by taking $c$ such that $2\sqrt{c}$ is an integer. When $2\sqrt{c} = m \in \mathbb{Z}$, however, $2\sqrt{c}\,n\pi = mn\pi$ is an integer multiple of $\pi$ for every $n \in \mathbb{N}$, so $\sin(2\sqrt{c}\,n\pi) = 0 = O(n^{-1/2})$.
- **Lean counterexample**: [`Papers.arxiv_1909_09838.erratum_558_thetaAssum_halfInt`](Papers/arxiv_1909_09838/ErrataCounterexamples.lean) verifies at $c = 4 > 1$ that $2\sqrt{4} = 4 \in \mathbb{Z}$ while $\sin(2\sqrt{4}\,n\pi) = 0$ for all $n \in \mathbb{N}$, so $\sin(2\sqrt{4}\,n\pi) = O(n^{-1/2})$.
- **Resolution**: Theorem 4.1 itself holds under its stated hypotheses $c > 1$ and $\sin(2\sqrt{c}\,n\pi) \neq O(n^{-1/2})$ (satisfied, for example, whenever $c > 1$ and $2\sqrt{c} \notin \mathbb{Z}$, such as $c = 2$ or $c = 25/16$); [`not_isUniformlyExponentiallyStable_coupledWaveSemigroup`](Papers/arxiv_1909_09838/LackOfExponentialStability.lean) proves Theorem 4.1 directly under the stated hypotheses including Eq. `(4.1)`.

### 3. Boundary evaluation at $x = -1$ in Eq. (4.39) (`main.tex:871`)

- **Source location**: `main.tex` (`arXiv:1909.09838v1`), Section 4, proof of Theorem 4.1, Eq. `(4.39)` (line 871).
- **Note**: For the inhomogeneous ODE $\omega_{2,x}^+ - i\theta \omega_2^+ = -\alpha_- g_{1,x} - \mu_- \frac{\alpha_-}{c} g_2 = -\alpha_- e^{-2in\pi x}$ with $g_1(x) = \frac{\sin(2n\pi x)}{2n\pi}$ and $g_2(x) = \frac{c\sin(2n\pi x)}{i\mu_-} = -i\frac{c}{\mu_-}\sin(2n\pi x)$, the homogeneous term $\omega_2^+(-1) e^{i\theta(x + 1)}$ already matches the boundary value $\omega_2^+(-1)$ at $x = -1$, so the particular-solution term must vanish at $x = -1$ (i.e., $e^{-2in\pi x} - e^{i\theta(x + 1)}$). In Eq. `(4.39)`, the printed particular-solution bracket $\bigl[e^{-2in\pi x} + e^{i\theta(x + 1)}\bigr]$ has a plus sign and evaluates at $x = -1$ to $e^{2in\pi} + e^0 = 2 \neq 0$, so the right-hand side of Eq. `(4.39)` at $x = -1$ equals $\omega_2^+(-1) + \frac{2\alpha_-}{2in\pi + i\theta} \neq \omega_2^+(-1)$ whenever $\alpha_- \neq 0$.
- **Lean counterexample**: [`Papers.arxiv_1909_09838.erratum_871_sol2_boundary`](Papers/arxiv_1909_09838/ErrataCounterexamples.lean) proves for every $c > 1$, $n \ge 1$, and $\omega_2^+(-1) \in \mathbb{C}$ that the right-hand side of Eq. `(4.39)` evaluated at $x = -1$ differs from $\omega_2^+(-1)$.

### 4. Algebraic degeneracy of the linear system Eqs. (4.41)–(4.49) (`main.tex:888–946`)

- **Source location**: `main.tex` (`arXiv:1909.09838v1`), Section 4, proof of Theorem 4.1, Eqs. `(4.41)`–`(4.49)` (lines 888–946).
- **Note**: Under the paper's definitions of $\alpha_+$, $\eta_\pm$, and $\beta_\pm^2$, $\alpha_+$ satisfies $\alpha_+^2 - \lambda(c-1)\alpha_+ + c = 0$ while $\eta_\pm$ are the two roots of $(1 + \lambda d)\eta^2 + \lambda(1 + \lambda d - c)\eta + c = 0$, and $\beta_\pm^2 = \frac{c\lambda^2 - \lambda\eta_\pm(1 + \lambda d)}{c(1 + \lambda d)} = \frac{\lambda(\lambda + \eta_\mp)}{c}$. Substituting these identities into the definitions of $A_n, B_n, A_n', B_n'$ (Eqs. `(4.42)`, `(4.43)`, `(4.45)`, `(4.46)`) gives the exact algebraic identities
  $$
    1 - A_n A_n' = 0, \qquad A_n B_n' + B_n = 0, \qquad A_n' B_n + B_n' = 0
  $$
  for every $c > 1$, $d > 0$, and $n \ge 1$ (so the truncated asymptotic expansions printed in Eqs. `(4.42)` and `(4.45)` cannot yield a nonzero $O(\lambda^{-2})$ leading term for $1 - A_n A_n'$). Consequently, the expressions for $c_1'$ and $c_3'$ in Eqs. `(4.47)`–`(4.48)` have denominator $1 - A_n A_n' = 0$ and numerators $A_n' B_n + B_n' = 0$ and $A_n B_n' + B_n = 0$.
- **Lean counterexample**: [`Papers.arxiv_1909_09838.erratum_888_946_singular_determinant`](Papers/arxiv_1909_09838/ErrataCounterexamples.lean) (and concrete witness [`erratum_888_946_singular_determinant_witness`](Papers/arxiv_1909_09838/ErrataCounterexamples.lean) at $c = 2, d = 1, n = 1$) proves that all intermediate denominators are nonzero and $1 - A_n A_n' = A_n B_n' + B_n = A_n' B_n + B_n' = 0$ identically for all $c > 1$, $d > 0$, and $n \ge 1$.
- **Resolution**: [`QuasimodeConstruction.lean`](Papers/arxiv_1909_09838/QuasimodeConstruction.lean) and [`LackOfExponentialStability.lean`](Papers/arxiv_1909_09838/LackOfExponentialStability.lean) bypass the singular resolvent parameterization by constructing an explicit high-frequency quasimode family $U_n \in \mathcal{D}(\mathcal{A})$ combining the reflected Kelvin–Voigt boundary-layer profile $e^{\beta_{-,n} x} - e^{\beta_{-,n}(2 - x)}$ (`blReflExp`, with $d\beta_{-,n}^2 = i\omega_n$) and fast-wave correction $-\frac{c}{d\omega_n^2} v^1$ on $(0, 1)$ with the resonant superposition of $\theta_n$- and $k_n$-modes on $(-1, 0)$, proving directly that $\|(i\omega_n I - \mathcal{A})U_n\|_{\mathcal{H}} / \|U_n\|_{\mathcal{H}} \to 0$ along a subsequence whenever $\sin(2\sqrt{c}\,n\pi) \neq O(n^{-1/2})$.

### 5. Cosine lower-bound inequality Eq. (4.56) (`main.tex:997`)

- **Source location**: `main.tex` (`arXiv:1909.09838v1`), Section 4, proof of Theorem 4.1, Eq. `(4.56)` (line 997).
- **Note**: Inequality Eq. `(4.56)` estimates $\|v_x^1\|_{L^2(-1, 0)}^2$ from below by $\max\bigl\{\frac{|\omega_1^+(-1)|^2}{2\mu_+^2|\alpha_+ - \alpha_-|^2}, \frac{|\omega_2^+(-1)|^2}{\mu_-^2|\alpha_+ - \alpha_-|^2}\bigr\} - \min\{\cdots\}$ without accounting for interference between $\cos(2n\pi x)$ and $\cos(\theta(x+1))$ when $\theta \equiv 2n\pi \pmod{2\pi}$.
- **Lean counterexample**: [`Papers.arxiv_1909_09838.erratum_997_cosine_lower_bound`](Papers/arxiv_1909_09838/ErrataCounterexamples.lean) verifies at $n = 1$, $\theta = 2\pi$, and $a = b = 1$ that $\int_{-1}^0 |a\cos(2\pi x) - b\cos(\theta(x+1))|^2\,dx = 0$, whereas $\max(|a|^2/2, |b|^2) - \min(|a|^2/2, |b|^2) = 1/2 > 0$.
- **Resolution**: [`QuasimodeBounds.lean`](Papers/arxiv_1909_09838/QuasimodeBounds.lean) (`quasimode_norm_lower_bound`) avoids Eq. `(4.56)` by bounding the $\theta_n$-mode contribution in $v_x^1|_{(-1,0)}$ uniformly by $C_\theta$ against the growing $k_n$-mode term, while [`LackOfExponentialStability.lean`](Papers/arxiv_1909_09838/LackOfExponentialStability.lean) uses the quantitative asymptotic estimate $0 < \theta_n - 2\pi\sqrt{c}(n+1) \le \frac{c+1}{4\pi\sqrt{c}(c-1)(n+1)}$ (`thetaSeq_sub_sqrt_mul_bounds`, matching $\theta_n - 2\pi\sqrt{c}(n+1) = \frac{c+1}{4\pi\sqrt{c}(c-1)(n+1)} + O(n^{-3})$) to transfer Eq. `(4.1)` to $\sin(\theta_n)$.

### 6. Homogeneous vs. inhomogeneous Gagliardo–Nirenberg trace bound Eq. (5.11) (`main.tex:1091–1095`)

- **Source location**: `main.tex` (`arXiv:1909.09838v1`), Section 5, proof of Proposition 5.1, Eq. `(5.11)` (lines 1091–1095).
- **Note**: For $T_n = u_{nx}^1 + a u_{nx}^2 \in H^1(0, 1)$ without a zero boundary condition at $x = 1$, the homogeneous Gagliardo–Nirenberg inequality $|T_n(0^+)| \le C \|T_n\|_{L^2(0, 1)}^{1/2} \|T_n'\|_{L^2(0, 1)}^{1/2}$ does not hold; the inhomogeneous trace inequality on $(0, 1)$ is $|T_n(0^+)|^2 \le \|T_n\|_{L^2(0, 1)}^2 + 2\|T_n\|_{L^2(0, 1)}\|T_n'\|_{L^2(0, 1)}$.
- **Lean counterexample**: [`Papers.arxiv_1909_09838.erratum_1091_inhomogeneous_trace`](Papers/arxiv_1909_09838/ErrataCounterexamples.lean) constructs an explicit nonzero $Y \in \mathcal{D}(\mathcal{A})$ (for every $c > 0$ and $d \in \mathbb{R}$) with $u^1(x) = 2x^2 + x - 1$ on $(-1, 0)$, $u^1(x) = x - 1$ on $(0, 1)$, and $v^1 = u^2 = v^2 = 0$, whose stress $T|_{(0,1)} \equiv 1$ has $T_x|_{(0,1)} = 0$ and $|T(0^+)| = 1 > 0 = C \|T|_{(0,1)}\|_{L^2}^{1/2} \|T_x|_{(0,1)}\|_{L^2}^{1/2}$ for every $C \in \mathbb{R}$.
- **Resolution**: [`PolynomialResolvent.lean`](Papers/arxiv_1909_09838/PolynomialResolvent.lean) uses the exact inhomogeneous trace inequality `norm_trR0_sq_le` ($|T_n(0^+)|^2 \le \|T_n\|_{L^2(0, 1)}^2 + 2\|T_n\|_{L^2(0, 1)}\|T_n'\|_{L^2(0, 1)}$), which yields the same decay rate $\beta_n^{1/2 + 3\gamma/8}\|u_n^2\|_{L^2(0, 1)} \to 0$.

### 7. Dominated convergence without an $L^2$ majorant (`main.tex:1168–1172`)

- **Source location**: `main.tex` (`arXiv:1909.09838v1`), Section 5, proof of Proposition 5.1, Eqs. `(5.21)`–`(5.22)` (lines 1168–1172).
- **Note**: Lines 1168–1172 deduce $\|v_{nx}^1\|_{L^2(0, 1)} \to 0$ from uniform $L^2(0, 1)$ boundedness of $v_{nx}^1$ and pointwise convergence $v_{nx}^1(x) \to 0$ a.e. in $[0, 1]$ by invoking the dominated convergence theorem without exhibiting an integrable majorant; uniform $L^2$ boundedness and a.e. convergence to $0$ do not in general imply $L^2$ norm convergence.
- **Lean counterexample**: [`Papers.arxiv_1909_09838.erratum_1170_dct_without_domination`](Papers/arxiv_1909_09838/ErrataCounterexamples.lean) constructs the spike sequence $f_n = \sqrt{n+1}\,\mathbf{1}_{(0, 1/(n+1))} \in L^2(0, 1; \mathbb{C})$, which satisfies $\|f_n\|_{L^2(0, 1)} = 1$ for all $n$ while $f_n(x) \to 0$ for every $x \in (0, 1)$.
- **Resolution**: [`PolynomialResolvent.lean`](Papers/arxiv_1909_09838/PolynomialResolvent.lean) (`seqRes_step6_dv1R`) proves $\|v_{nx}^1\|_{L^2(0, 1)} \to 0$ directly by combining the $x$-weighted multiplier estimate $\int_0^1 x |v_{nx}^1(x)|^2\,dx \to 0$ with the boundary-vanishing identity `norm_sq_eq_two_mul_x_sub_ibp` ($\|w\|_{L^2(0, 1)}^2 = 2\int_0^1 x|w(x)|^2\,dx - 2\operatorname{Re}\int_0^1 x(1-x) w'(x)\overline{w(x)}\,dx$), avoiding any unguarded dominated-convergence step.

## Source & Attribution

- **Title**: *Stability for coupled waves with locally disturbed Kelvin-Voigt damping*
- **Author(s)**: Fathi Hassine, Nadia Souayeh
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1909.09838 (`arXiv:1909.09838v1`); arXiv math.AP (2019)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All formalizable definitions, energy dissipation laws, well-posedness, strong stability, lack of exponential stability, and polynomial stability of order $1/12$ in Sections 1–5 of `arXiv:1909.09838v1` (`main.tex`) are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_1909_09838` under `Papers/arxiv_1909_09838/`:

- **Energy space & generator (`Defs.lean`)**: Spatial domain $(-1, 1) = (-1, 0) \cup (0, 1)$, localized Kelvin–Voigt damping $a = d \cdot \mathbf{1}_{[0, 1]}$, Hilbert energy space $\mathcal{H} = (H_0^1(-1, 1))^2 \times (L^2(-1, 1))^2$ equipped with wave speed $c > 0$, energy functional $E(U)$, conjugation involution, and unbounded generator $\mathcal{A}$ on $\mathcal{D}(\mathcal{A})$ (Eqs. `(1.2)`, `(2.1)`).
- **Well-posedness & energy decay (`WellPosedness.lean`)**: Dissipativity, invertibility at $0$, closedness, $m$-dissipativity, domain density, generation of the unique $C_0$-contraction semigroup $(e^{t\mathcal{A}})_{t \ge 0}$ via Lumer–Phillips (Proposition 2.1), uniqueness of mild and classical solutions, and the exact energy derivative $E'(t) = -d \int_0^1 |u_{xt}(x, t)|^2\,dx \le 0$.
- **Strong stability (`ImaginaryInjectivity.lean`, `StrongStability.lean`)**: Injectivity of $i\mu I - \mathcal{A}$ for all $\mu \in \mathbb{R}$ when $c > 0$ and $d > 0$, Fredholm compactness reduction showing $i\mathbb{R} \subseteq \rho(\mathcal{A})$, and strong stability $\lim_{t \to \infty} \|e^{t\mathcal{A}} y_0\|_{\mathcal{H}} = 0$ via the Arendt–Batty–Lyubich–Vũ theorem (Theorem 3.1).
- **Lack of exponential stability (`QuasimodeConstruction.lean`, `QuasimodeBounds.lean`, `LackOfExponentialStability.lean`)**: Explicit high-frequency quasimode construction at the dispersion frequencies $\omega_n$ and secondary wavenumbers $\theta_n$, energy and resolvent-residual bounds (`quasimode_bounds`), and failure of uniform exponential stability via the Gearhart–Prüss–Huang theorem (Theorem 4.2) whenever $c > 1$, $d > 0$, and $\sin(2\sqrt{c}\,n\pi) \neq O(n^{-1/2})$ (Theorem 4.1, Eq. `(4.1)`).
- **Polynomial stability (`PolynomialResolvent.lean`, `PolynomialStability.lean`)**: Weighted subinterval multiplier estimates on $(0, 1)$ and $(-1, 0)$ proving $\|(i\omega I - \mathcal{A})^{-1}\| \le K(1 + |\omega|)^{12}$ for all $\omega \in \mathbb{R}$ (Proposition 5.1, Eq. `(5.1)`) and polynomial decay $\|e^{t\mathcal{A}} U_0\|_{\mathcal{H}} \le C(1 + t)^{-1/12}\|U_0\|_{\mathcal{D}(\mathcal{A})}$ via the Borichev–Tomilov theorem (Theorem 5.2, yielding Theorem 5.1).
- **Discrepancies (`ErrataCounterexamples.lean`, `## Formalization Notes`)**: Seven compiling counterexamples on the paper's functional-analytic and spectral objects documenting intermediate formula and proof discrepancies in `arXiv:1909.09838v1`.

## Section-to-Module Mapping

| Source Section (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1–2 (Eqs. `(1.2)`, `(2.1)`) | [`Defs.lean`](Papers/arxiv_1909_09838/Defs.lean) | `CoupledWaveSpace`, `energy`, `dampingMulL`, `coupledWaveDomain`, `coupledWaveOp`, `re_inner_coupledWaveOp_self` |
| §2 (Proposition 2.1) | [`WellPosedness.lean`](Papers/arxiv_1909_09838/WellPosedness.lean) | `isDissipative_coupledWaveOp`, `zero_mem_resolventSet_coupledWaveOp`, `isMDissipative_coupledWaveOp`, `dense_coupledWaveDomain`, `coupledWaveSemigroup`, `hasDerivAt_energy_coupledWaveSemigroup`, `energy_realOperator_le` |
| §3 (Theorem 3.1, Step 1) | [`ImaginaryInjectivity.lean`](Papers/arxiv_1909_09838/ImaginaryInjectivity.lean) | `coupledWaveOp_sub_imag_injective` |
| §3 (Theorem 3.1, Step 2) | [`StrongStability.lean`](Papers/arxiv_1909_09838/StrongStability.lean) | `imag_mem_resolventSet_coupledWaveOp`, `coupledWaveSemigroup_isStronglyStable` |
| §4 (Eqs. `(4.3)`–`(4.25)`) | [`QuasimodeConstruction.lean`](Papers/arxiv_1909_09838/QuasimodeConstruction.lean) | `modeWaveNum`, `omegaSeq`, `thetaSeq`, `quasimodeData` |
| §4 (energy & residual bounds) | [`QuasimodeBounds.lean`](Papers/arxiv_1909_09838/QuasimodeBounds.lean) | `quasimode_bounds` |
| §4 (Theorems 4.1 & 4.2) | [`LackOfExponentialStability.lean`](Papers/arxiv_1909_09838/LackOfExponentialStability.lean) | `not_isUniformlyExponentiallyStable_coupledWaveSemigroup` |
| §5 (Proposition 5.1, `(0,1)` multipliers) | [`PolynomialResolvent.lean`](Papers/arxiv_1909_09838/PolynomialResolvent.lean) | `scaledRes`, `seqRes_right_bounds` |
| §5 (Proposition 5.1, Theorems 5.1 & 5.2) | [`PolynomialStability.lean`](Papers/arxiv_1909_09838/PolynomialStability.lean) | `resolvent_imag_poly_bound_coupledWaveOp`, `limsup_resolvent_imag_poly_coupledWaveOp`, `coupledWaveSemigroup_isPolynomiallyStable` |
| §3–5 (intermediate steps) | [`ErrataCounterexamples.lean`](Papers/arxiv_1909_09838/ErrataCounterexamples.lean) | `erratum_447_missing_I`, `erratum_558_thetaAssum_halfInt`, `erratum_871_sol2_boundary`, `erratum_888_946_singular_determinant`, `erratum_997_cosine_lower_bound`, `erratum_1091_inhomogeneous_trace`, `erratum_1170_dct_without_domination` |

### Supporting Library Modules

- `PaperLib.Analysis.Sobolev.ComplexInterval.Basic`: Complex weak derivative, conjugation, continuous representatives, endpoint traces, and interface gluing on bounded intervals $(a, b) \subseteq \mathbb{R}$.
- `PaperLib.Analysis.Sobolev.ComplexInterval.Poincare`: Single-endpoint and Dirichlet Poincaré inequalities and Rellich–Kondrachov compactness of $W^{1,2}(a, b; \mathbb{C}) \hookrightarrow L^2(a, b; \mathbb{C})$.
- `PaperLib.Analysis.Sobolev.ComplexInterval.SecondOrder`: Second-order complex Hilbert Sobolev space $W^{2,2}(a, b; \mathbb{C})$, $C^1$ regularity of representatives, and Dirichlet Poisson solvability.
- `PaperLib.Analysis.Semigroups.NonUniformStability`, `PaperLib.Analysis.Semigroups.GearhartPruss`, `PaperLib.Analysis.Semigroups.BorichevTomilov`: Arendt–Batty–Lyubich–Vũ strong stability, Gearhart–Prüss–Huang exponential stability (Theorem 4.2), and Borichev–Tomilov polynomial stability (Theorem 5.2).
