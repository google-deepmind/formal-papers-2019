# On the Definitions of Fractional Sum and Difference on Non-uniform Lattices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jinfa Cheng, *On the Definitions of Fractional Sum and Difference on
Non-uniform Lattices* (`arXiv:1910.05130v1`, `math.CA`, 2019). Every theorem, proposition, lemma,
corollary, definition, and counterexample witness across all 13 submodules under
`Papers/arxiv_1910_05130/` is proved with zero `sorry` and zero custom axioms,
relying solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

During the Lean 4 formalization of Jinfa Cheng, *On the Definitions of Fractional Sum and
Difference on Non-uniform Lattices* (`arXiv:1910.05130v1`, `math.CA`, 2019), several algebraic,
shift-indexing, boundary-domain, compact-contour, and series-convergence discrepancies were
identified in the source preprint (`main.tex`). Each substantive adjustment is documented below,
repaired or explicitly scoped in the main theorems, and (for the eight algebraic, boundary, shift,
operator, and divergence items) backed by a public counterexample theorem proved under standard
Lean axioms in `Papers/arxiv_1910_05130/ErrataWitnesses.lean`.

---

### 1. Substantive Mathematical Adjustments & Counterexample Witnesses

#### 1.1 Definition 7 (`main.tex` L335–351): Product Scope and Reindexing Sign
- **Printed formula**: Both displayed equalities place $\prod_{l=0}^{n}$ outside the fraction
  $\frac{\nabla x_{n+1}(s - k)}{\nabla x[s + (n - k - l + 1)/2]}$, raising the $l$-independent
  numerator $\nabla x_{n+1}(s - k)$ to the $(n + 1)$-st power. In addition, the second equality
  reindexes $k \mapsto n - k$ in $f(s - n + k) \mapsto f(s - k)$ while keeping $(-1)^{n-k}$ rather
  than $(-1)^k$.
- **Amended formalization**: `nusIterNablaDiff` and `iterNablaDiff_eq_nusIterNablaDiff`
  (`Papers/arxiv_1910_05130/IntroDifferences.lean`) place $\prod_{l=0}^{n}$ strictly in the
  denominator and use $(-1)^k$.
- **Counterexample witness**: `erratum1_def7_printed_product` (`ErrataWitnesses.lean`) evaluates
  both printed expressions on `standardQuadratic` ($x(s) = s^2$) at $n = 1, s = 2, f = x_1$,
  obtaining $49/8$ and $-49/8$ against the true value $\nabla_1^1 x_1(2) = 1$.

#### 1.2 Definition 8, Definition 10 (Eq. (24)), Proposition 11, Theorem 34, and Corollary 36: Lattice Scaling and $q$-Quadratic Asymmetry
- **Printed formulas**:
  1. Definition 8 (L382–384), Theorem 34 (Eqs. (112)–(113), L2026–2037; L2143), and Corollary 36
     (L2215, L2229) omit the lattice-scaling prefactor $(\operatorname{latticeScale}(L))^{-(n+1)}$
     (equal to $\widetilde{c}_1^{-(n+1)}$ on quadratic lattices and
     $[c_2 q^{c'/2}(q^{1/2}-q^{-1/2})^2]^{-(n+1)}$ on $q$-quadratic lattices).
  2. Equation (24) of Definition 10 (L528–532) writes $[c_1(1 - q)^2]^\alpha$ with
     $c = \frac{\log(c_2/c_1)}{\log q}$, swapping $c_1$ and $c_2$ whenever $c_1 \neq c_2$. Because
     $x_\nu(s) - x_\nu(z) = c_2 (1 - q^{s-z})(q^{-z-\nu/2} - q^{s+\nu/2+c'})$ with
     $c' = \frac{\log(c_1/c_2)}{\log q} = -c$, the normalization $[x_\nu(s) - x_\nu(z)]^{(1)} =
     x_\nu(s) - x_\nu(z)$ and Proposition 11 require $[c_2(1 - q)^2]^\alpha$ and
     $c' = \frac{\log(c_1/c_2)}{\log q}$.
- **Amended formalization**: `latticeScale`, `latticeAsym`, `genPower`, `genPower_eq_gammaRatio`,
  and `genPower_qQuadratic_eq_qGamma` (`GenPower.lean`), `nusIterNablaDiffGamma`
  (`IntroDifferences.lean`), and `contourFracDiff`, `contourFracDiffSum`,
  `contourFracDiff_eq_sum_of_not_int`, `contourFracDiff_quadratic_eq`,
  `contourFracDiff_qQuadratic_eq`, `contourFracDiff_self_shift_eq`, and
  `contourIterNablaDiff_self_shift_eq_nus` (`ComplexFractional.lean`).
- **Counterexample witnesses**: `erratum2a_def8_missing_latticeScale` ($x(s) = 2s^2$, giving $4 \neq
  1$) and `erratum2b_power_swapped_qQuadratic` ($x(s) = 2(1/2)^s + (1/2)^{-s}$ at $s = 1, z = 0,
  \alpha = 1$, where $x(1) - x(0) = 0$ while Eq. (24) is nonzero).

#### 1.3 Theorems 16 and 20, Propositions 26 and 27, and Propositions 50 and 51: Integer-Difference Boundary Support
- **Printed statements**:
  1. Theorems 16 (L1054–1065) and 20 (L1365–1379) solve the nabla Abel equation
     $\nabla_\gamma^{-\alpha} g = f$ on $\{a + 1, \dots, z\}$ unconditionally. When
     $\alpha = m \in \mathbb{N}^+$ and $z = a + n + 1$ satisfies $n < m$, the $m$-th backward
     difference $\nabla_\gamma^m f(z)$ inspects $f(a - j)$ for $0 \le j < m - n$ outside
     $\{a + 1, \dots, z\}$, whereas $\nabla_\gamma^{-m} g$ vanishes identically on $\{w \le a\}$.
  2. Propositions 26 (L1605–1608) and 27 (L1681–1684) state
     $\nabla_\gamma^m \nabla_{\gamma+m-\alpha}^{-\alpha} f(z) = \nabla_\gamma^{m-\alpha} f(z)$ and
     $\nabla_\gamma^\beta \nabla_{\gamma+\beta-\alpha}^{-\alpha} f(z) =
     \nabla_\gamma^{\beta-\alpha} f(z)$ unconditionally for $z = a + n + 1$ ($n \in \mathbb{N}$).
     The same boundary mismatch arises whenever $r = \beta - \alpha \in \mathbb{N}^+$ and $n < r$.
  3. Similarly, in the central analogues Propositions 50 (Eq. (137), L2906–2931) and 51 (Eq. (138),
     L2933–2958), when the inner order $r$ is non-integer and an effective difference order
     ($r - p$, $p$, or $p + r$) is a positive integer exceeding $n$, the outer integer difference
     samples outside the support of the inner fractional sum.
- **Amended formalization**:
  - `abel_solution1` and `abel_solution2` (`NablaFractional.lean`) include the sharp integer-order
    boundary guard `hbdy : α ≠ m ∨ m ≤ n ∨ ∀ j < m - n, f (a - j) = 0`.
  - `nablaOp_iterNablaDiff_nablaFracSum` and `nablaOp_nablaRLDiff_nablaFracSum` (`NablaTheory.lean`)
    include the sharp support/offset boundary disjunction.
  - `CentralTheory.lean` covers all regimes $(p, r) \in (0, \infty)^2$ of Propositions 50 and 51:
    `centralFracSum_centralRLDiff_of_ge` ($0 < r \le p$, unconditional),
    `centralFracSum_iterCentralDiff` ($r = k \in \mathbb{N}$, all $p > 0$ including $0 < p < k$,
    unconditional), `centralFracSum_centralRLDiff_of_not_nat` (non-integer $r > 0$, with the sharp
    boundary guard when $r - p \in \mathbb{N}^+$), `centralRLDiff_iterCentralDiff` ($r = k \in
    \mathbb{N}$, non-integer $p > 0$), `centralRLDiff_iterCentralDiff_nat` ($p = m \in \mathbb{N},
    r = k \in \mathbb{N}$, unconditional, with boundary terms vanishing via
    $1 / [\Gamma(-m - k + j + 1)]_L = 0$), and `centralRLDiff_centralRLDiff_of_not_nat`
    (non-integer $r > 0$, with boundary guards when $p \in \mathbb{N}^+$ or $p + r \in
    \mathbb{N}^+$).
- **Counterexample witness**: `erratum3_lem26_lem27_integer_diff_boundary` (`ErrataWitnesses.lean`)
  at $a = 1, z = 2, f \equiv 1$ on `standardQuadratic` for both $(m, \alpha) = (2, 1)$ and genuine
  fractional $(\beta, \alpha) = (3/2, 1/2)$, giving $1/3 \neq 0$.

#### 1.4 Theorem 29 (L1774–1799) and Proposition 30 (L1804–1827): Lattice Shift Index
- **Printed formulas**: Print the $j$-dependent generalized-power shift $x_{\gamma+\alpha-(j+1)}$ in
  the polynomial Taylor sum (along with $f(t)$ instead of $f(z)$ and upper power $k$ instead of $j$
  in L1778–1779). Substituting $\gamma' = \gamma + \alpha - k$ into Theorem 23 yields the
  $j$-independent shift $\gamma' + k - 1 = \gamma + \alpha - 1$.
- **Amended formalization**: `nablaFracTaylor_caputo` and
  `nablaCaputoDiff_eq_nablaRLDiff_sub_taylor` (`NablaTheory.lean`), as well as
  `nablaRLDiff_eq_sum_add_caputo` (`NablaFractional.lean`).
- **Counterexample witness**: `erratum4_ftaylor2_pro20_printed_shift` (`ErrataWitnesses.lean`) at
  $\gamma = 1/2, \alpha = 3/2$ ($k = 2$), $a = 1, z = 2, f = \mathrm{id}$ on `standardQuadratic`.

#### 1.5 Theorem 38 (Complex Contour Cauchy Beta Formula, L2244–2514): Positive-Integer Order Restriction
- **Printed statement**: States the Cauchy Beta contour integral identity for all $\alpha, \beta \in
  \mathbb{C}$ on a simple closed contour enclosing $a$, using the contour shift step
  $\oint_C \Delta_t(\sigma(t)\rho(t))\,dt = 0$. For non-integer $\alpha$, the Gamma-ratio
  generalized power $[x(t) - x(a)]^{(\alpha)}$ introduces infinitely many poles $\{a - k : k \in
  \mathbb{N}\}$ in the integrand, so no compact contour encloses all poles and makes the
  difference-shift integral vanish identically.
- **Amended formalization**: `ComplexFractional.lean` proves the general complex recurrence step
  `cauchyBeta_step_relation`, the $\alpha = 1$ base case `cauchyBeta_one` (Eq. (124)), and the
  closed-form Cauchy Beta evaluation `cauchyBeta_nat_succ` for all positive integer orders
  $\alpha = m + 1$ ($m \in \mathbb{N}$) and arbitrary $\beta \in \mathbb{C}$ on any null-homologous
  cycle enclosing $\{a, a - 1, \dots, a - m\}$.

#### 1.6 Propositions 48 (Eq. (135), L2848–2877) and 49 (Eq. (136), L2879–2904): Half-Step Coset Shifts in Central Taylor Formulas
- **Printed formulas**: Proposition 48 writes $\delta_0^{-k} \delta_0^k f(z) = f(z) -
  \sum_{j=0}^{k-1} \frac{\delta_0^j f(a)}{[j]_q!}[x(z) - x_{j-1}(a)]^{(j)}$ and Proposition 49
  writes the corresponding Riemann–Liouville fractional expansion without tracking the half-step
  coset shifts induced by repeated central summation by parts for $k \ge 2$.
- **Amended formalization**: `centralTaylor_nat`, `centralTaylor_nat_of_steps`,
  `iterCentralSum_iterCentralDiff`, and `centralFracTaylor_rl` (`CentralTheory.lean`) establish that
  the $j$-th boundary coefficient is evaluated at $a + \frac{k - 1 - j}{2}$ and the $j$-th central
  generalized power is centered at $a + \frac{k - j}{2}$ (reducing to $a$ and $a + 1/2$ when
  $k = 1$).
- **Counterexample witness**: `erratum5_taylorkc_missing_half_step_shift` (`ErrataWitnesses.lean`)
  at $k = 2, a = 1, z = 5/2, f = \mathrm{id}$ on `standardQuadratic` ($-1 \neq -9/8$).

#### 1.7 Propositions 52 (L2963–2983) and 54 (Eq. (141), L3014–3033): Omitted $j = 0$ Boundary Term
- **Printed formulas**: Write $\sum_{j=1}^{m-1}$ instead of $\sum_{j=0}^{m-1}$, dropping the $j = 0$
  initial-value term $f(a + (\alpha - 1)/2)$ that arises when $m = \lceil \operatorname{Re}\alpha
  \rceil \ge 1$ (including the primary case $0 < \alpha \le 1$, $m = 1$).
- **Amended formalization**: `centralCaputoDiff_eq_centralRLDiff_sub_taylor` and
  `centralFracTaylor_caputo` (`CentralTheory.lean`) sum over `Finset.range m` ($0 \le j < m$) with
  the exact half-step coset shifts.
- **Counterexample witness**: `erratum6_relation_fractaylorc_missing_j0` (`ErrataWitnesses.lean`) at
  $\alpha = 1/2$ ($m = 1$), $a = 1, n = 0, f \equiv 1$ on `standardQuadratic`.

#### 1.8 Definition 55 and Theorems 56 (Eq. (145)) and 57 (L3035–3096): Sequential Caputo vs. Riemann–Liouville Operator
- **Printed statements**: Definition 55 defines ${}^S \delta_0^{k\alpha}$ by iterating the
  Riemann–Liouville central difference $\delta_0^\alpha$, whereas the proof of Theorem 56
  (L3059–3061) applies Proposition 54 (which holds for the Caputo central difference
  ${}^C \delta_0^\alpha$, not $\delta_0^\alpha$, when $0 < \alpha < 1$), and Theorem 57 is deduced
  directly from Theorem 56.
- **Amended formalization**: `CentralTheory.lean` defines both `seqCentralRLDiff` and the graded
  Caputo operator `seqCentralCaputoDiff`, proving the fractional sequential Taylor theorem
  (`seqCentralCaputo_taylor`) and infinite-series remainder characterizations
  (`seqCentralCaputo_series_tendsto_iff`, `seqCentralCaputo_tsum_eq_iff`) for `seqCentralCaputoDiff`
  across all $0 < \alpha \le 1$, together with the $\alpha = 1$ specialization
  `seqCentralRL_taylor_one` for `seqCentralRLDiff`.
- **Counterexample witness**: `erratum7_sequencetaylor_rl_vs_caputo` (`ErrataWitnesses.lean`) at
  $k = 1, \alpha = 1/2, a = 1, z = 2, f \equiv 1$ on `standardQuadratic` ($1 \neq 0$).

#### 1.9 Section 9 (Theorem 58, Definition 59, Eqs. (146), (152)–(153), and Examples 61–62, L3104–3275): Quadratic-Lattice Divergence vs. $q$-Quadratic Convergence Disk
- **Printed statements**: State globally for non-uniform lattices that $e(\alpha, \lambda, z) =
  \sum_{k=0}^{\infty} \lambda^k \frac{[x(z) - x_{k\alpha - 1}(a)]^{(k\alpha)}}{[\Gamma(k\alpha +
  1)]_q}$ converges and solves ${}^C \delta_0^\alpha f(z) = \lambda f(z)$ (and higher-order
  constant-coefficient and harmonic equations in Examples 61 and 62).
  1. On quadratic lattices ($x(s) = \widetilde{c}_1 s^2 + \widetilde{c}_2 s + \widetilde{c}_3$), the
     $2m$-th numerator has degree $4m$ in $m$ while $(2m)!$ grows only like $(2m)^{2m}$, so the
     series diverges for every $\lambda \neq 0$ at $\alpha = 1$.
  2. For $0 < \alpha < 1$, ${}^C \delta_0^\alpha$ depends on the coset basepoint $a + (k + 1)\alpha /
     2$, giving a graded Caputo shift across $k$ that collapses to a single $k$-independent operator
     $\delta_0$ at $\alpha = 1$.
- **Amended formalization**: `FractionalEquations.lean` proves the exact graded Caputo term shift
  `centralCaputoDiff_fracExpTerm_succ` for all $0 < \alpha \le 1$, the truncated polynomial
  eigenfunction identity `centralDiff_fracExpTrunc_one_succ`, the conditional infinite-series
  theorem `centralDiff_fracExpParam_one_of_summable`, and—on every $q$-quadratic lattice ($0 < q <
  1$) at $\alpha = 1$, where the $-k^2/4$ powers of $q$ cancel—an explicit positive convergence
  radius `qFracExpRadius > 0` on which `fracExpParam` converges globally on $\mathbb{C}$, solves the
  first-order (Theorem 58), higher-order polynomial (Example 61), and harmonic oscillator
  (Example 62) difference equations unconditionally, and yields linearly independent eigenfunctions
  for distinct eigenvalues.
- **Counterexample witness**: `erratum8_fracExp_diverges_on_quadratic` and
  `erratum8_fracExp_one_diverges_on_quadratic` (`ErrataWitnesses.lean`) prove divergence on
  `standardQuadratic` for every $\lambda \neq 0$.

---

### 2. Minor Self-Correcting Typographical Notes

- **Section 1 (Definition 1, `main.tex` L123)**: Prints $\widetilde{c}_1 \widetilde{c}_2 \neq 0$
  whereas the canonical quadratic lattice $x(s) = s^2$ has $\widetilde{c}_2 = 0$; `NonuniformLattice`
  requires only $\widetilde{c}_1 \neq 0$.
- **Section 2 (Definition 10, Eq. (22), `main.tex` L504, L508)**: Writes $(q - 1)^{2\alpha}$ where
  $0 < q < 1$; normalized to $(1 - q)^2$ inside `latticeScale` (`GenPower.lean`).
- **Section 3 (`main.tex` L809)**: Writes $[x_\gamma(s) - x_\gamma(a)]^{(0)} = 0$ in prose for the
  empty product $= 1$ (used as $1$ immediately on L824).
- **Sections 4 & 5 (Definitions 17 and 21, `main.tex` L1058, L1119, L1382)**: Prose calls $m$ "the
  smallest integer exceeding $\operatorname{Re}\alpha$" whereas the displayed strip is $m - 1 <
  \operatorname{Re}\alpha \le m$ (and L1382 reverses the inequality to $0 < m <
  \operatorname{Re}\alpha \le m - 1$); `nablaCeilOrder` implements $m - 1 <
  \operatorname{Re}\alpha \le m$ so integer orders $\alpha = m$ match $\nabla_\gamma^m$ and
  $\delta_0^m$. In L1101, $(-m - 1)$ is a sign typo for $(m - 1)$.
- **Section 7 (Theorem 34, Remark 37, Theorem 38, `main.tex` L2151, L2233, L2252, L2263)**:
  L2151/L2233 write classical $k!$ for $[k]_q!$; L2252 writes $[x_\beta(z) - x_\beta(t)]^{(\beta)}$
  for $[x_\beta(z) - x_\beta(t - 1)]^{(\beta)}$ (corrected in the proof at L2343); L2263 writes
  $\Delta y_{-1}(t)$ for $\Delta x_{-1}(t)$.
- **Section 8 (Definition 43, Propositions 46, 50, and 51, `main.tex` L2669, L2790–2815, L2907,
  L2934)**: L2669 writes $x_{m-(\alpha+2)-2}(t)$ for $x_{m-(\alpha+m)-2}(t)$ (corrected on L2671);
  L2790–2815 contain intermediate nabla/index typos in the proof of Proposition 46; Propositions 50
  and 51 reuse the letter $q$ for both a fractional order and the lattice base (renamed `p` and `r`
  in `CentralTheory.lean`), and note that no $1/[j]_q!$ factor appears in Eqs. (137)–(138) because
  $[\Gamma(r - k + j + 1)]_q$ cancels inside the Euler Beta power step.
- **Section 9 (Eq. (149), `main.tex` L3155)**: Writes $x_{k\alpha - 1}(a)$ for
  $x_{(k - 1)\alpha - 1}(a)$ (corrected on L3165).

## Source & Attribution

- **Title**: *On the Definitions of Fractional Sum and Difference on Non-uniform Lattices*
- **Author(s)**: Jinfa Cheng
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1910.05130 (`arXiv:1910.05130v1`); arXiv math.CA (2019)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

| Module | Sections | Summary |
|:--- |:--- |:--- |
| `Papers/arxiv_1910_05130/Lattices.lean` | 1, 2, 3, 5, 7, 8 | Quadratic and $q$-quadratic non-uniform lattices (Definition 1), Nikiforov–Uvarov–Suslov conditions, product/quotient rules (Proposition 2), discrete nabla/central integrals (Proposition 9, Definition 41), shift identities (Lemmas 14, 15, 39), and summation by parts (Theorem 19) |
| `Papers/arxiv_1910_05130/ModQGamma.lean` | 1, 3, 7 | Symmetric $q$-numbers $[\mu]_q$, global meromorphy and simple-pole residues of $\Gamma(s)$, $\Gamma_q(s)$, and modified $q$-Gamma $[\Gamma(s)]_q$ at $s = -k$, and shifted Pochhammer ratios |
| `Papers/arxiv_1910_05130/GenPower.lean` | 1, 2 | Unified lattice scale/asymmetry/Gamma/Pochhammer API, generalized powers $[x_\nu(s) - x_\nu(z)]^{(\alpha)}$ (Definition 10), Gamma-ratio equivalence, and Proposition 11 |
| `Papers/arxiv_1910_05130/IntroDifferences.lean` | 1 | Uniform fractional operators (Definitions 3–6, Diaz–Osler, Al-Salam, Agarwal) and Nikiforov–Uvarov–Suslov $n$-th nabla difference formulas (Definitions 7–8) |
| `Papers/arxiv_1910_05130/EulerBetaPochhammer.lean` | 3 | Natural-order and polynomial-lifted discrete Euler Beta identity on non-uniform lattices |
| `Papers/arxiv_1910_05130/EulerBeta.lean` | 3 | Complex-order nabla Euler Beta formula (Theorem 13) and non-vacuity witnesses |
| `Papers/arxiv_1910_05130/NablaFractional.lean` | 2, 4, 5 | Iterated and fractional nabla sums (Eq. (40), Definition 12), Riemann–Liouville and Caputo nabla differences (Definitions 17, 18, 21), and Abel equations (Theorems 16, 20) |
| `Papers/arxiv_1910_05130/NablaTheory.lean` | 6 | Constant-power integration (Lemma 22), discrete Taylor (Theorem 23), semigroup (Proposition 24), left-inverses (Propositions 25, 31), mixed compositions (Propositions 26, 27), and fractional Taylor formulas (Proposition 28, Theorem 29, Proposition 30) |
| `Papers/arxiv_1910_05130/ComplexFractional.lean` | 7 | Contour-integral fractional nabla difference (Theorem 32, Definition 33, Theorem 34), residue equivalence (Theorem 35, Corollary 36, Remark 37), and complex Cauchy–Beta integral (Theorem 38) |
| `Papers/arxiv_1910_05130/CentralFractional.lean` | 8A | Central generalized powers, conjugacy bridges between central and nabla operators, central fractional sums/differences (Definitions 40, 42–44), central Euler Beta (Theorem 45), semigroup (Proposition 46), and left-inverses (Propositions 47, 53) |
| `Papers/arxiv_1910_05130/CentralTheory.lean` | 8B | Discrete, Riemann–Liouville, and Caputo central Taylor formulas (Propositions 48, 49, 54), mixed central compositions (Propositions 50, 51), RL–Caputo relation (Proposition 52), and sequential fractional Taylor series (Definition 55, Theorems 56, 57) |
| `Papers/arxiv_1910_05130/FractionalEquations.lean` | 9 | Fractional exponential and basic trigonometric series (Definition 59, Eqs. (152)–(153)), graded Caputo and $\alpha = 1$ eigenfunction theorems (Theorem 58), positive $q$-quadratic convergence disk `qFracExpRadius`, higher-order polynomial equations and linear independence (Example 61), Euler formulas, and harmonic motion (Example 62) |
| `Papers/arxiv_1910_05130/ErrataWitnesses.lean` | 1–9 | Public standard-Lean-axiom counterexamples on concrete `NonuniformLattice` carriers for the eight algebraic, boundary, shift, operator, and divergence notes in `## Formalization Notes` |

## Source-to-Lean Correspondence Map

### Section 1: Introduction & Classical Operators
- Definition 1, Eqs. (3)–(4) and (7)–(8): `NonuniformLattice`, `lattice_condition1`, `lattice_condition2` (`Lattices.lean`); `uniformLinear_condition1`, `uniformLinear_condition2`, `uniformQ_condition1`, `uniformQ_condition2` (`IntroDifferences.lean`).
- Proposition 2 (Eq. (9)): `NonuniformLattice.deltaDiff_mul_left`, `NonuniformLattice.deltaDiff_mul_right`, `NonuniformLattice.deltaDiff_div_left`, `NonuniformLattice.deltaDiff_div_right`, `NonuniformLattice.nablaDiff_mul_left`, `NonuniformLattice.nablaDiff_mul_right`, `NonuniformLattice.nablaDiff_div_left`, `NonuniformLattice.nablaDiff_div_right` (`Lattices.lean`).
- Diaz–Osler, Gray–Zhang (Definitions 3–4), uniform fractional operators (Definitions 5–6), Al-Salam, Agarwal: `diazOslerDiff`, `grayZhangSum`, `grayZhangDiff`, `uniformFracSum`, `grayZhangSum_eq_uniformFracSum`, `uniformRLDiff`, `uniformCaputoDiff`, `agarwalQDiff` (`IntroDifferences.lean`).
- Definitions 7–8, Eqs. (19)–(20): `modQGamma`, `symQNum`, `symQPochhammer`, `symQFactorial` (`ModQGamma.lean`); `nusIterNablaDiff`, `nusIterNablaDiffGamma`, `iterNablaDiff_eq_nusIterNablaDiff`, `iterNablaDiff_eq_nusIterNablaDiffGamma` (`IntroDifferences.lean`).

### Section 2: Generalized Powers & Fractional Nabla Sum
- Proposition 9: `nablaInt`, `nablaInt_self`, `nablaDiff_nablaInt`, `nablaInt_nablaDiff` (`Lattices.lean`).
- Definition 10 (Eqs. (22)–(24)) & Proposition 11 (Eqs. (25)–(31)): `linGenPower`, `qExpGenPower`, `genPower`, `genPower_eq_gammaRatio`, `genPower_qQuadratic_eq_qGamma`, `genPower_mul_left`, `genPower_mul_right`, `genPower_shift_mul_left`, `genPower_shift_mul_right`, `deltaDiff_genPower`, `nablaDiff_genPower`, `nablaDiff_inv_genPower`, `deltaDiff_inv_genPower` (`GenPower.lean`).
- Iterated Cauchy sum (Eq. (40)) & Definition 12 (Eq. (42)): `iterNablaSum`, `nablaFracSum`, `iterNablaSum_eq_nablaFracSum`, `iterNablaDiff_nablaFracSum_nat` (`NablaFractional.lean`).

### Section 3: Discrete Euler Beta Formula
- Lemmas 14 (Eq. (44)) & 15 (Eq. (49)): `latticeNum_shift_const`, `latticeNum_shift_const_diff`, `latticeNum_shift_id_euler` (`Lattices.lean`).
- Theorem 13: `eulerBeta_nabla_nat`, `eulerBetaPoch_eq` (`EulerBetaPochhammer.lean`); `eulerBeta_nabla_shift`, `eulerBeta_nabla` (`EulerBeta.lean`).

### Sections 4 & 5: Riemann–Liouville, Caputo, and Abel Difference Equations
- Theorem 16, Definitions 17 & 18 (Eqs. (73)–(77)): `nablaCeilOrder`, `nablaRLDiff`, `nablaOp`, `abel_solution1`, `nablaRLDiffIntegral`, `nablaRLDiff_eq_nablaRLDiffIntegral` (`NablaFractional.lean`).
- Theorem 19 (Summation by parts), Theorem 20 (Eq. (84)), Definition 21: `nablaInt_sum_by_parts` (`Lattices.lean`); `nablaCaputoDiff`, `nablaRLDiff_eq_sum_add_caputo`, `abel_solution2` (`NablaFractional.lean`).

### Section 6: Nabla Fractional Calculus Theory
- Lemma 22, Theorem 23 (Eqs. (88)–(90)), Propositions 24 (Eq. (97)) & 25: `nablaFracSum_const_one`, `nablaFracSum_const_one_of_re_pos`, `nablaTaylor_nat`, `iterNablaSum_iterNablaDiff`, `nablaFracSum_semigroup_comm`, `nablaRLDiff_nablaFracSum`, `nablaRLDiff_nablaFracSum_ofReal` (`NablaTheory.lean`).
- Propositions 26 (Eq. (100)), 27, 28, Theorem 29, Propositions 30 & 31: `nablaOp_iterNablaDiff_nablaFracSum`, `nablaOp_nablaRLDiff_nablaFracSum`, `nablaFracTaylor_rl`, `nablaFracTaylor_caputo`, `nablaCaputoDiff_eq_nablaRLDiff_sub_taylor`, `nablaCaputoDiff_nablaFracSum`, `nablaCaputoDiff_nablaFracSum_ofReal` (`NablaTheory.lean`).

### Section 7: Complex Contour Integral Representations
- Lemma 39 (Eqs. (116)–(118)): `latticeNum_shift_id_cauchy` (`Lattices.lean`).
- Theorem 32 (Eq. (110)), Definition 33 (Eq. (111)), Theorem 34 (Eqs. (112)–(113)), Theorem 35, Corollary 36, Remark 37, Theorem 38 (Eqs. (119)–(124)): `contourIterNablaDiff`, `iterNablaDiff_eq_contourIterNablaDiff`, `contourFracDiff`, `contourFracDiffSum`, `contourFracDiff_eq_sum_of_not_int`, `contourFracDiff_quadratic_eq`, `contourFracDiff_qQuadratic_eq`, `contourFracDiff_eq_nablaRLDiffIntegral`, `contourFracDiff_eq_nablaRLDiff`, `contourFracDiff_self_shift_eq`, `contourIterNablaDiff_self_shift_eq_nus`, `cauchyBetaAux`, `cauchyBetaIntegral`, `cauchyBeta_step_relation`, `cauchyBeta_one`, `cauchyBeta_nat_succ` (`ComplexFractional.lean`).

### Section 8: Central Fractional Calculus & Sequential Taylor Series
- Definition 41 and central discrete integral/difference operators: `centDiff`, `centralInt`, `NonuniformLattice.centralDiff`, `NonuniformLattice.iterCentralDiff`, `centralInt_sum_by_parts` (`Lattices.lean`).
- Definitions 40, 42 (Eq. (129)), 43 (Eq. (131)), 44, Theorem 45 (Eq. (133)), Propositions 46, 47, 53 (Eq. (139)): `centralGenPower`, `iterCentralSum`, `centralFracSum`, `iterCentralSum_eq_centralFracSum`, `centralRLDiff`, `centralRLDiffIntegral`, `centralRLDiff_eq_centralRLDiffIntegral`, `centralCaputoDiff`, `eulerBeta_central`, `eulerBeta_central_nat`, `centralFracSum_comp`, `centralFracSum_comp_of_re_pos`, `centralFracSum_comp_nat`, `centralRLDiff_centralFracSum`, `centralRLDiff_centralFracSum_ofReal`, `centralCaputoDiff_centralFracSum`, `centralCaputoDiff_centralFracSum_ofReal` (`CentralFractional.lean`).
- Propositions 48 (Eq. (135)), 49 (Eq. (136)), 50 (Eq. (137)), 51 (Eq. (138)), 52, 54 (Eq. (141)), Definition 55, Theorems 56 (Eq. (145)) & 57: `centralTaylor_nat`, `centralTaylor_nat_of_steps`, `iterCentralSum_iterCentralDiff`, `centralFracTaylor_rl`, `centralFracSum_centralRLDiff_of_ge`, `centralFracSum_iterCentralDiff`, `centralFracSum_centralRLDiff_of_not_nat`, `centralRLDiff_iterCentralDiff`, `centralRLDiff_iterCentralDiff_nat`, `centralRLDiff_centralRLDiff_of_not_nat`, `centralCaputoDiff_eq_centralRLDiff_sub_taylor`, `centralFracTaylor_caputo`, `seqCentralRLDiff`, `seqCentralCaputoDiff`, `seqCentralCaputo_taylor`, `seqCentralCaputo_series_tendsto_iff`, `seqCentralCaputo_tsum_eq_iff`, `seqCentralRL_taylor_one` (`CentralTheory.lean`).

### Section 9: Fractional Central Difference Equations
- Theorem 58 (Eqs. (146)–(150)), Definition 59 (Eqs. (152)–(153)), Remark 60, Examples 61 (Eqs. (154)–(155)) & 62 (Eqs. (156)–(157)): `fracExpTerm`, `fracExp`, `fracExpParam`, `fracExpTrunc`, `fracCos`, `fracSin`, `centralDiff_fracExpTrunc_one_succ`, `centralDiff_fracExpParam_one_of_summable`, `centralCaputoDiff_fracExpTerm_succ`, `qFracExpRadius`, `norm_fracExpTerm_qQuadratic_le`, `summable_fracExpParam_qQuadratic`, `centralDiff_fracExpParam_qQuadratic`, `centralDiffPolyOp`, `centralDiffPolyOp_fracExpParam_qQuadratic`, `centralDiffPolyOp_fracExpParam_eq_zero_of_isRoot`, `linearIndependent_fracExpParam_qQuadratic`, `fracCos_eq_add_div_two`, `fracSin_eq_sub_div_two_I`, `fracCos_sq_add_fracSin_sq`, `harmonic_motion_fracCos_qQuadratic`, `harmonic_motion_fracSin_qQuadratic` (`FractionalEquations.lean`).

## Verification

- **Axioms**: Verified clean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero custom axioms.
- **Concrete Non-vacuity Witnesses**: Every non-trivial module (`ModQGamma`, `IntroDifferences`, `EulerBeta`, `NablaTheory`, `ComplexFractional`, `CentralFractional`, `CentralTheory`, `FractionalEquations`) contains concrete witnesses on `standardQuadratic` ($x(s) = s^2$) and/or `standardQQuadratic (1 / 2)` ($x(s) = (2^{-s} + 2^s)/2$) discharging all non-pole, contour-winding, and convergence-radius hypotheses simultaneously.
- **Formalization notes**: All substantive mathematical adjustments and counterexamples (`Papers/arxiv_1910_05130/ErrataWitnesses.lean`) for `arXiv:1910.05130v1` are documented in `## Formalization Notes`.
