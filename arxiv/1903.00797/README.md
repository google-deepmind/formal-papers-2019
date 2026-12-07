# Formalization of `arXiv:1903.00797`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xiaoqian Gong and Matthias Kawski, *Weak Measure-Valued Solutions of a
Nonlinear Hyperbolic Conservation Law* (`arXiv:1903.00797`, 2019-12-26 revision).

## Source & Attribution

- **Title**: *Weak Measure-Valued Solutions of a Nonlinear Hyperbolic Conservation Law*
- **Author(s)**: Xiaoqian Gong, Matthias Kawski
- **Copyright**: Copyright © 2019 Xiaoqian Gong, Matthias Kawski (original arXiv preprint,
  submitted 2019-03-02, updated 2019-12-26, retained under CC BY 4.0; journal version published
  in *SIAM Journal on Mathematical Analysis*, 2021, DOI `10.1137/19m1309109`).
- **Source**: https://arxiv.org/abs/1903.00797 (`arXiv:1903.00797v2`, staged manuscript
  `JGMK-Dec24.tex`, updated 2019-12-26); DOI: https://doi.org/10.1137/19m1309109 (*SIAM Journal
  on Mathematical Analysis*, 2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This formalization covers all definitions, lemmas, theorems, and examples of Sections 2–4 of
`JGMK-Dec24.tex` (with compiled SIAM numbering under `siamart190516.cls`, where theorems, lemmas,
definitions, remarks, and examples share the per-section counter), establishing the short-time and
global well-posedness of Lagrangian and measure-valued weak solutions for the nonlocal scalar
hyperbolic conservation law on $[0, 1)$ with load-dependent velocity $\alpha(W(t))$, finite Borel
initial state $\rho_0 \in \mathcal{M}^+([0, 1))$, and finite Borel boundary influx
$\mu \in \mathcal{M}^+((0, T])$, together with regularity under the flat norm and weighted
seminorms $\phi$ and $\psi$.

- **Verification**: Every theorem, example, and counterexample compiles cleanly under standard
  Lean axioms with zero `sorry`s and zero custom axioms.
- **Namespace & carriers**: All declarations live strictly inside
  `namespace Papers.arxiv_1903_00797` and are stated on canonical `Mathlib` and `TauCeti` carriers
  (`MeasureTheory.FiniteMeasure (Set.Ico (0 : ℝ) 1)`,
  `MeasureTheory.FiniteMeasure (Set.Ioc (0 : ℝ) T)`,
  `MeasureTheory.SignedMeasure (Set.Ico (0 : ℝ) 1)`,
  `MeasureTheory.Measure.atomicPart` / `MeasureTheory.Measure.diffusePart`,
  `MeasureTheory.SignedMeasure.totalVariation`, and `AbsolutelyContinuousOnInterval`).
- **Generality**: The short-time characteristic curve theorem (Theorem 3.4), global Lagrangian and
  weak solution existence/uniqueness theorems (Sections 3.3–3.4, Theorems 4.3–4.4), and
  $\phi$-regularity theorems (Theorems 4.10 and 4.15) are proved for arbitrary finite Borel
  measures $\rho_0$ and $\mu$ (strictly generalizing the paper's standing zero singular continuous
  part hypothesis), while preservation of zero singular continuous part along solutions (Lemma 3.5)
  is also proved explicitly (`lagrangianSolution_hasZeroSingularContinuousPart`,
  `IsWeakSolution.hasZeroSingularContinuousPart`).
- **Source discrepancies**: Five statement-level discrepancies in `JGMK-Dec24.tex` are checked with
  compiling Lean counterexamples and proved in amended form; see `## Formalization Notes`.

## Formalization Notes

The notes below record five statement-level discrepancies identified while formalizing the compiled
LaTeX source `JGMK-Dec24.tex` of Xiaoqian Gong and Matthias Kawski, *Weak Measure-Valued Solutions
of a Nonlinear Hyperbolic Conservation Law* (`arXiv:1903.00797`, updated 2019-12-26; *SIAM Journal
on Mathematical Analysis*, 2021, DOI: `10.1137/19m1309109`). All theorem, lemma, definition,
remark, example, and equation numbers below follow the compiled `siamart190516.cls` numbering of
`JGMK-Dec24.tex`. Each item cites the exact location in `JGMK-Dec24.tex`, provides a compiling
Lean 4 counterexample on genuine finite Borel measure carriers satisfying all standing assumptions
of the paper, and references the corresponding amended theorem in
`namespace Papers.arxiv_1903_00797`.

### 1. Integrand Cutoff Variable in Short-Time Characteristic Equation (Section 3.2, Equation (3.11) and Theorem 3.4)

- **Source location**: Section 3.2, equation (3.11) (line 810) and Theorem 3.4 (lines 820–828),
  `JGMK-Dec24.tex`.
- **Note**: Equation (3.11) is written as
  $$\xi(t) = \int_0^t \alpha\bigl(\mu((0, s]) + \rho([0, 1 - \xi(t)))\bigr)\,ds,$$
  evaluating the initial-mass cutoff at the outer variable $1 - \xi(t)$ rather than the
  integration variable $1 - \xi(s)$ (contrast equation (3.1) on line 661, equation (3.8) on
  line 781, line 900, and equation (3.27) on line 1264, which use $1 - \xi(s)$). When $\mu = 0$,
  the literal equation reduces to $\xi(t) = t \cdot \alpha(\rho_0([0, 1 - \xi(t))))$, i.e.
  $t = \xi(t)/\alpha(\rho_0([0, 1 - \xi(t))))$. For an initial measure with infinitely many atoms
  accumulating at $x = 1$, upward jumps of $y \mapsto \rho_0([0, 1 - y))$ as $y$ decreases past
  atom locations prevent any continuous solution $\xi : [0, \tau] \to [0, 1)$ from existing for
  any $\tau > 0$.
- **Counterexample**: In `Papers/arxiv_1903_00797/ShortTime.lean`, for the canonical velocity
  $\alpha(W) = (1 + W)^{-1}$, zero influx $\mu = 0$, and the finite pure-atomic initial measure
  $\rho_0 = \sum_{k=0}^\infty 2^{-(k+3)} \delta_{1 - 2^{-(k+1)}}$ (`erratum1InitialMeasure`, total
  mass $1/4$ and zero singular continuous part), `not_exists_literal_eq2contract` and
  `exists_counterexample_literal_eq2contract` prove that no $\tau > 0$ admits a continuous curve
  $\xi : [0, \tau] \to [0, 1)$ solving the literal equation (3.11).
- **Formalized statement**: Replacing $1 - \xi(t)$ by $1 - \xi(s)$ inside the integral
  (`IsShortTimeCharCurve`) restores short-time existence and uniqueness
  (`existsUnique_shortTime_charCurve_of_stepBound`, `existsUnique_shortTime_charCurve`).

### 2. Boundary Regularity and Time-Lipschitz Uniformity of the Weak Test Space $\Psi$ (Section 4.1, Equation (4.1), Definition 4.1, and Equation (4.2))

- **Source location**: Section 4.1, equation (4.1) (definition of $\Psi$, lines 1674–1685) and
  Definition 4.1, equation (4.2) (lines 1687–1705), `JGMK-Dec24.tex`.
- **Note**: Equation (4.1) defines $\Psi$ as functions
  $\varphi : [0, T] \times [0, 1) \to \mathbb{R}$ such that $\varphi(t, 1) = 0$,
  $\varphi(t, \cdot)$ is differentiable on $[0, 1)$ with jointly continuous $\partial_x \varphi$,
  and for every $x \in [0, 1)$ the function $\varphi(\cdot, x)$ is Lipschitz continuous
  (`IsLiteralWeakTestFunction`). Two independent difficulties prevent Lagrangian solutions from
  satisfying equation (4.2) for every test function in this literal class:
  1. *Open right boundary at $x = 1$*: because continuity and differentiability are imposed only on
     $[0, 1)$ while $\varphi(t, 1) = 0$, the piecewise-constant function $\varphi(t, x) = 1$ for
     $x < 1$ and $\varphi(t, 1) = 0$ (`literalJumpTestFn`) satisfies `IsLiteralWeakTestFunction 2`
     (and is uniformly $0$-Lipschitz in $t$), yet for the canonical single-atom Lagrangian solution
     ($\alpha(W) = (1 + W)^{-1}$, $\rho_0 = \delta_0$, $\mu = 0$, $T = 2$) the weak transport
     expression (4.2) at $\tau = 2$ evaluates to $1 \neq 0$.
  2. *Pointwise vs. uniform time-Lipschitz continuity*: even after closing the spatial domain to
     $[0, 1]$ and requiring $\varphi(t, 1) = 0$, spatial differentiability on $[0, 1]$, and joint
     continuity of $\partial_x \varphi$ on $[0, T] \times [0, 1]$
     (`IsClosedPointwiseWeakTestFunction`), pointwise-in-$x$ time-Lipschitz continuity
     ($\forall x \in [0, 1],\,\exists K_x$) allows time-Lipschitz constants to blow up as
     $x \to 0^+$. The smooth-in-space, pointwise-in-$x$ smooth-in-time perturbation
     `pointwiseLipBumpFn` constructed from disjoint dyadic quartic bumps on
     $(2^{-(n+2)}, 2^{-(n+1)})$ with frequencies $\omega_n = 2\pi \cdot 2^{4n + 8}$ belongs to
     `IsClosedPointwiseWeakTestFunction 2`, yet for the same canonical single-atom Lagrangian
     solution ($\rho_0 = \delta_0$, $\mu = 0$, $T = 2$) its outer transport integrand on $(0, 2]$
     is not Lebesgue integrable (`¬ IntegrableOn ... (Ioc 0 2)`) and the Bochner weak transport
     expression (4.2) at $\tau = 2$ evaluates to $1 \neq 0$.
- **Counterexamples**: `erratum2_literalWeakTestFunction_counterexample` and
  `erratum2_pointwiseLip_counterexample` in `Papers/arxiv_1903_00797/WeakTests.lean`.
- **Formalized statement**: Requiring spatial differentiability and joint continuity of
  $\partial_x \varphi$ on the closed rectangle $[0, T] \times [0, 1]$ together with a uniform
  time-Lipschitz constant on $[0, T]$ across $x \in [0, 1]$ (`IsWeakTestFunction`) yields both
  existence (Theorem 4.3, `IsLagrangianSolution.isWeakSolution`) and uniqueness (Theorem 4.4,
  `IsWeakSolution.isLagrangianSolution`, `existsUnique_isWeakSolution`).

### 3. Exit Boundary and Quantifier Order in the Weak Chain Rule (Section 4.2, Lemma 4.2 and Equation (4.3))

- **Source location**: Section 4.2, Lemma 4.2, equation (4.3) (lines 1713–1725) and its
  application in Theorem 4.3 (lines 1836–1840), `JGMK-Dec24.tex`.
- **Note**: Lemma 4.2 asserts that for almost every $t \in [0, T]$, every $x_0 \in [0, 1)$,
  and every $\varphi \in \Psi$, the composite $t \mapsto \varphi(t, X(t; 0, x_0))$ (with $\varphi$
  extended by $0$ outside $[0, 1)$, `extendWeakTest`) is differentiable with derivative
  $\partial_t \varphi + \alpha(W(t))\partial_x \varphi$ (equation (4.3)). Two issues arise even
  for $\varphi \in \Psi$ satisfying the repaired closed-interval condition `IsWeakTestFunction`:
  1. *Exit-boundary kink*: for zero data ($\rho_0 = 0$, $\mu = 0$, $X(t; 0, x_0) = x_0 + t$) and
     $\varphi(t, x) = 1 - x$, at every $t \in (0, 1)$ the trajectory starting at $x_0 = 1 - t$
     exits at $X(t; 0, x_0) = 1$, where the zero-extended composite has left derivative $-1$ and
     right derivative $0$, so it is not differentiable at $t$.
  2. *Quantifier order*: placing $\forall \varphi \in \Psi$ inside $\forall^{\mathrm{a.e.}}\,t$
     fails even strictly before exit along $x_0 = 0$, since for each $t_0 \in (0, 1)$ the test
     function $\varphi_{t_0}(t, x) = |t - t_0|(1 - x)$ belongs to `IsWeakTestFunction 1` while
     $s \mapsto \varphi_{t_0}(s, s)$ is not differentiable at $t_0$.
- **Counterexamples**: `erratum3_weakChainRule_exit_counterexample` and
  `erratum3_weakChainRule_quantifier_counterexample` in
  `Papers/arxiv_1903_00797/WeakTests.lean`.
- **Formalized statement**: Fixing $\varphi$ (`IsWeakTestFunction T φ`) and $x_0 \in [0, 1)$ outside
  the almost-everywhere quantifier and restricting to times prior to exit ($X(t; 0, x_0) < 1$)
  yields the valid chain rule `weakChainRule_lagrangianSemiflow`, which suffices to prove
  Theorem 4.3 (`IsLagrangianSolution.isWeakSolution`).

### 4. Time-Horizon Bound in Example 4.11 (Section 4.4)

- **Source location**: Section 4.4, Example 4.11 (lines 2171–2184), `JGMK-Dec24.tex`.
- **Note**: With $\alpha(W) = (1 + W)^{-1}$, $\mu = 0$, $\tilde{\rho}_0 = 0$,
  $0 < T \le 1$, $\varepsilon = T / 2$, $0 < \delta < 1$, and $x_0 = \delta / 2$, Example 4.11
  claims that $\phi(\rho_T - \tilde{\rho}_T) = x_0 + T / 2 \nless T / 2 = \varepsilon$. However,
  the hat weight $h(y) = \tfrac{1}{2} - \lvert \tfrac{1}{2} - y \rvert$ (equation (4.26)) equals
  $1 - y$ on $(1/2, 1)$, so whenever $x_0 + T / 2 > 1 / 2$ the formula
  $\phi(\rho_T - 0) = x_0 + T/2$ fails and can drop strictly below $\varepsilon$. For instance, at
  $T = 1$ and $\delta = 1/2$ ($x_0 = 1/4$, $\varepsilon = 1/2$), the mass reaches $3/4$ and
  $\phi(\rho_1 - 0) = h(3/4) = 1/4 < 1/2 = \varepsilon$.
- **Counterexample**: `erratum4_g_no_good_counterexample` in
  `Papers/arxiv_1903_00797/Examples.lean`.
- **Formalized statement**: Restricting the horizon to $0 < T \le 1/2$ (and taking
  $x_0 = \min(\delta, 1/2)/2$ so $x_0 + T/2 \le 1/2$) gives
  $\phi(\rho_T - 0) = x_0 + T/2 > T/2 = \varepsilon$, proving discontinuity of
  $\rho_0 \mapsto \rho_T$ at $0$ under $\phi$ (`exampleGNoGood_not_continuous_phiSeminorm`).

### 5. Rational Upper Bound in Example 4.14 (Section 4.4, Equation (4.38))

- **Source location**: Section 4.4, Example 4.14 (lines 2263–2297, specifically equation (4.38)
  on lines 2288–2291), `JGMK-Dec24.tex`.
- **Note**: For $\alpha(W) = (1 + W)^{-1}$, $\mu = 0$, $0 \le a \le b < 1/2$,
  $1 = m \le M$, $0 \le t \le 1$, and $2|M - m| < \delta$, $|b - a| < \delta$, equation (4.38)
  (line 2290) asserts
  $$\psi(\rho_{2t} - \rho_{1t}) \le \frac{2\delta\bigl(2\delta^2 + (4a + 2t - 2)\delta + \tfrac{1}{2}t^2 + (a + 2)t + 8a - 12\bigr)}{8 + 4\delta}.$$
  Because of the $-12$ constant term in the numerator, the right-hand side is strictly negative
  for small $(a, t, \delta)$ whereas $\psi(\rho_{2t} - \rho_{1t}) \ge 0$. At $a = 0$, $t = 0$,
  $\delta = 1/4$, $m = 1$, $M = 17/16$, $b = 1/16$, all hypotheses of Example 4.14 hold, while
  $\psi(\rho_{2t} - \rho_{1t}) = 47/256 > 0$ and the displayed upper bound (4.38) is strictly
  negative.
- **Counterexample**: `erratum5_h_maybe_good_counterexample` in
  `Papers/arxiv_1903_00797/Examples.lean`.
- **Formalized statement**: The exact two-Dirac formula (equation (4.37),
  `exampleHMaybeGood_psiSeminorm_eq`) directly yields
  $\psi(\rho_{2t} - \rho_{1t}) \le \tfrac{3}{2}(M - 1) + 2(b - a) < 5\delta$ for
  $0 \le t \le 1$, proving the claimed continuity conclusion (`exampleHMaybeGood_continuous`).

### Minor Proof-Level Typographical Notes

The following small typographical slips appear inside proofs in `JGMK-Dec24.tex` without affecting
the truth of their theorem statements and are handled cleanly in the corresponding Lean proofs:
- Section 3.3, item `(P6)` (lines 1275–1276): writes $F \in \mathcal{M}^+((0, T - T_i])$ for a
  Borel subset $F \subseteq (0, T - T_{i-1}]$ (`shiftInflux` in `LagrangianSemigroup.lean`).
- Section 3.3 (lines 1443 and 1465): line 1443 omits $\alpha$ in $\dot{\xi}(t) = \rho_t([0, 1))$
  (restored in equation (3.37), line 1477), and line 1465 writes $\xi_i(t)$ in place of
  $\xi_i(r)$.
- Section 3.4, Lemma 3.9 proof (lines 1621–1623, 1642–1645): uses non-reentry
  ($X(s; r, x_0) \ge 1 \Rightarrow X(t; r, x_0) \ge 1$) implicitly; this follows from $v \ge 0$ and
  is established explicitly in `pushforwardStateFrom_comp`.
- Section 4.3, proof of Theorem 4.4 (lines 1924 and 1949): writes $\varphi_0 \in C_0^1(0, 1)$,
  whose support would vanish at $x = 0$ and miss boundary influx entering near $t = \tau$; the
  proof uses $C^1$ functions supported in $(-\infty, 1)$, realized in `WeakSolution.lean` by
  cubic Hermite ramps (`hermiteCutoff`).
- Section 4.4, Example 4.7 (line 2037): writes $\|\delta_1\|$ in place of $\|\delta_0\|$ in the
  final display line (`exampleDelta1_not_continuous_any_norm` in `Examples.lean`).

## Module Map and Source Correspondence

| Module | Paper sections / compiled items | Main declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_1903_00797/Defs.lean` | §2.2–2.3 (system (2.2)), §3.2 (equations (3.2), (3.5)–(3.8), Lemmas 3.1–3.3), §3.4 (Definitions 3.6–3.7, equations (3.38)–(3.39)), §4.1 (equation (4.1), Definition 4.1, equation (4.2)) | `IsVelocityLaw`, `canonicalVelocity`, `HasZeroSingularContinuousPart`, `omegaCurveSet`, `completeSpace_omegaCurveSet`, `charIntegralOp`, `IsSemiflowOf`, `pushforwardState`, `IsLagrangianSolution`, `IsWeakTestFunction`, `IsLiteralWeakTestFunction`, `IsWeakSolution` |
| `Papers/arxiv_1903_00797/ShortTime.lean` | §3.2 (Theorem 3.4, equation (3.11)) | `relocateAtoms`, `contractingWith_charIntegralOp`, `IsShortTimeCharCurve`, `existsUnique_shortTime_charCurve`, `not_exists_literal_eq2contract`, `exists_counterexample_literal_eq2contract` |
| `Papers/arxiv_1903_00797/LagrangianSemigroup.lean` | §3.3 (Lemma 3.5, item `(P6)`), §3.4 (Lemma 3.9) | `hasZeroSingularContinuousPart_pushforwardState`, `shiftInflux`, `pushforwardStateFrom`, `pushforwardStateFrom_comp` |
| `Papers/arxiv_1903_00797/Lagrangian.lean` | §3.3–3.4 (global curves, Definitions 3.6–3.7, Lemma 3.9) | `IsGlobalCharCurve`, `existsUnique_isGlobalCharCurve`, `lagrangianCharCurve`, `lagrangianSemiflow`, `lagrangianSolution`, `existsUnique_isLagrangianSolution`, `lagrangianSolution_semigroup`, `lagrangianSolution_hasZeroSingularContinuousPart` |
| `Papers/arxiv_1903_00797/FlatNorms.lean` | §4.4 (equations (4.24)–(4.27), Lemma 4.8, equation (4.29), Lemma 4.12, Theorem 4.13) | `flatTestSet`, `flatSeminorm`, `hatWeight`, `phiSeminorm`, `exists_antitone_lipschitz_tendsto_indicator_isClosed`, `exists_monotone_lipschitz_tendsto_indicator_isOpen`, `exitWeight`, `psiSeminorm`, `psiAddGroupNorm`, `psiSeminorm_twoDirac_eq` |
| `Papers/arxiv_1903_00797/Regularity.lean` | §4.4 (Theorem 4.10, Theorem 4.15) | `finiteDiracIco`, `finiteDiracIoc`, `scaledFiniteDiracIco`, `phiSeminorm_lagrangianSolution_sub_le`, `phiSeminorm_lagrangianSolution_continuous`, `phiSeminorm_lagrangianSolution_sub_initial_le`, `exists_pos_phiSeminorm_lagrangianSolution_lt` |
| `Papers/arxiv_1903_00797/Examples.lean` | §4.4 (Examples 4.6, 4.7, 4.9, 4.11, 4.14, equations (4.37)–(4.38)) | `exampleDelta0_*`, `exampleDelta1_*`, `erratum4_g_no_good_counterexample`, `exampleGNoGood_not_continuous_phiSeminorm`, `exampleHMaybeGood_psiSeminorm_eq`, `erratum5_h_maybe_good_counterexample`, `exampleHMaybeGood_continuous`, `regularity_joint_nonvacuity_benchmark` |
| `Papers/arxiv_1903_00797/WeakTests.lean` | §4.1–4.2 (Definition 4.1, equation (4.2), Lemma 4.2, Formalization Notes 2–3) | `extendWeakTest`, `IsClosedPointwiseWeakTestFunction`, `literalJumpTestFn`, `erratum2_literalWeakTestFunction_counterexample`, `pointwiseLipBumpFn`, `erratum2_pointwiseLip_counterexample`, `erratum3_weakChainRule_exit_counterexample`, `erratum3_weakChainRule_quantifier_counterexample` |
| `Papers/arxiv_1903_00797/WeakChainRule.lean` | §4.2 (Lemma 4.2, equation (4.3), Theorem 4.3) | `weakChainRule_lagrangianSemiflow`, `IsLagrangianSolution.isWeakSolution`, `lagrangianSolution_isWeakSolution` |
| `Papers/arxiv_1903_00797/WeakSolution.lean` | §4.3–4.4 (Theorem 4.4, Lemma 3.5, Theorems 4.10 & 4.15 for weak solutions) | `IsWeakSolution.isLagrangianSolution`, `isLagrangianSolution_iff_isWeakSolution`, `isWeakSolution_unique`, `existsUnique_isWeakSolution`, `IsWeakSolution.hasZeroSingularContinuousPart`, `IsWeakSolution.phiSeminorm_continuous`, `IsWeakSolution.exists_pos_phiSeminorm_lt`, `weakSolution_joint_nonvacuity_benchmark` |

## Building

```bash
lake build
```
