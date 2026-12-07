# Formalization of Roy & Panda (`arXiv:1902.10561`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Priyanka Roy and Geetanjali Panda, *"Expansion of Generalized Hukuhara Differentiable Interval Valued Function"*, `arXiv:1902.10561`.

## Source & Attribution

- **Title**: *Expansion of Generalized Hukuhara Differentiable Interval Valued Function*
- **Author(s)**: Priyanka Roy, Geetanjali Panda
- **Copyright**: Copyright © 2019 Priyanka Roy, Geetanjali Panda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1902.10561 (`arXiv:1902.10561v1`); arXiv math.OC (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Foundations

Every mathematical definition, example, proposition, theorem, and corollary in the compiled body of `main.tex` (`arXiv:1902.10561`) is formalized in Lean 4 inside `namespace Papers.arxiv_1902_10561` with zero `sorry`s and **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound` only; zero external axioms or conjectures). Section 5 (`Conclusion and future scope`, `main.tex:892-894`) consists purely of prose remarks and contains no theorem-level claims.

The formalization builds directly on canonical shared interval carriers and differentiation infrastructure:

- `Mathlib.Algebra.Order.Interval.Basic`: `NonemptyInterval ℝ`, `NonemptyInterval.length`, and `NonemptyInterval.pure`.
- `PaperLib.Analysis.IntervalCalculus.Basic`: `markovSub`, `unordered`, scalar action `•` on `NonemptyInterval ℝ`, interval norm/metric, and Hausdorff inclusion properties.
- `PaperLib.Analysis.IntervalCalculus.MarkovDeriv`: `HasMarkovDerivAt`, `MarkovDifferentiableAt`, `markovDeriv`, and the one-dimensional Markov mean-value theorem.
- `PaperLib.Analysis.IntervalCalculus.Multivariate`: `HasMarkovLineDerivAt`, `HasIntervalPartialDerivAt`, `intervalPartialDeriv`, `intervalGrad`, `IsEndpointDiffAt`, `IsEndpointC1On`, `HasMarkovFDerivAt`, and the separation witness `not_hasMarkovFDerivAt_quadraticGap`.

During formalization, six statement discrepancies in Sections 3 and 4 of `main.tex` were identified, proved false as literally printed via explicit counterexamples in `Papers.arxiv_1902_10561`, and replaced by sharp repaired theorems upon which all downstream convergence results and examples (Corollary 4.4, Eq. (18), Example 2, Corollary 4.6, Eq. (22), Example 3) rest. See [Formalization Notes](#formalization-notes) for exact citations, counterexamples, and repairs.

## Module Structure

The formalization is organized across the ten standalone submodules under [`Papers/arxiv_1902_10561/`](Papers/arxiv_1902_10561/) (there is no umbrella `.lean` file):

- [`Preliminaries.lean`](Papers/arxiv_1902_10561/Preliminaries.lean) — Section 2 & Section 3 foundations (`main.tex:161-265`):
  - `intervalSpread`, `markovSub_eq_iff` (Eq. (1), `main.tex:174-176`), `intervalVecDot`, `matrixTransposeMulIntervalVec`, `intervalExp`, `hasMarkovDerivAt_intervalExp`.
  - `IsMuIncreasing1D`, `IsMuDecreasing1D`, `IsMuMonotonic1D` (Definition 3, `main.tex:216-219`), `IsMuIncreasing1D.zero_markovSub`, `not_isMuMonotonic1D_quad`.
  - `coordShift`, `IsCompMuIncreasingOn`, `IsCompMuDecreasingOn`, `IsCompMuMonotonicOn`, `IsStrictCompMuIncreasingOn`, `IsStrictCompMuDecreasingOn`, `IsNonMuMonotonicAt` (Definition 4, `main.tex:227-243`), derivative criteria `isCompMuIncreasingOn_of_partialDeriv_nonneg`, `isCompMuDecreasingOn_of_partialDeriv_nonpos`, and Note 1 (`note1_partial_exists_endpoints_not_diff`, `main.tex:251-265`).
- [`MultivariateCalculus.lean`](Papers/arxiv_1902_10561/MultivariateCalculus.lean) — Section 3 partial derivatives and differentiability (`main.tex:266-401`):
  - Theorem 3.1 (`main.tex:266-286`): `thm3_1_part1`, `thm3_1_part1_eq`, `thm3_1_part2a_counterexample`, `thm3_1_part2a_repaired`, `thm3_1_part2b_increasing`, `thm3_1_part2b_decreasing`.
  - Definition 5 (Eqs. (7)–(8), `main.tex:391-401`): `IsOsunaGHDiffAt`, `HasGHErrorFunctionAt`, `hasGHErrorFunctionAt_iff_hasMarkovFDerivAt`, `IsEndpointC1On.isOsunaGHDiffAt`, `osunaGHDiffAt_not_implies_hasGHErrorFunctionAt`.
- [`CompositeChainRule.lean`](Papers/arxiv_1902_10561/CompositeChainRule.lean) — Section 3 composite differentiation (`main.tex:402-478`):
  - Theorem 3.2 (`main.tex:402-408`): `thm3_2_counterexample`, `osuna_chain_rule_gradient_counterexample`, `thm3_2_partial_chain_rule`, `thm3_2_repaired`.
  - Corollary 3.3 (`main.tex:465-469`): `corollary3_3_repaired`, `endpoint_chain_rule_1d`.
  - Note 2 (`main.tex:471-477`): `note2_part1_increasing`, `note2_part1_decreasing`, `note2_part2_dec_inc`, `note2_part2_inc_dec`.
- [`SecondOrderHessian.lean`](Papers/arxiv_1902_10561/SecondOrderHessian.lean) — Section 3 second-order derivatives and Example 1 (`main.tex:479-516`):
  - `HasIntervalSecondPartialDerivAt`, `intervalSecondPartial`, `intervalHessian`.
  - Proposition 1 (`main.tex:480-493`): `prop1_part1`, `prop1_part1_eq`, `prop1_part2_counterexample`, `prop1_part2_repaired_direct`, `prop1_part2_repaired_same_sign`, `prop1_part2_repaired_opposite_sign`.
  - Example 1 (`main.tex:499-516`): `example1Func`, `example1Func_quadrant_I`–`IV`, `example1Func_mu_monotonic_third_quadrant`, `example1Func_hessian_at_neg_one`.
- [`SingleVarExpansion.lean`](Papers/arxiv_1902_10561/SingleVarExpansion.lean) — Section 4.1 1D calculus rules and counterexample (`main.tex:600-721`):
  - `iteratedMarkovDeriv`, `HasIteratedMarkovDerivOn`, `fst_finset_sum`, `snd_finset_sum`, `endpoints_hasDerivAt_of_isMuIncreasing1D`, `endpoints_hasDerivAt_of_isMuDecreasing1D`.
  - Proposition 2 (`main.tex:602-604`): `prop2_smul_hasMarkovDerivAt`, `prop2_smul_markovDeriv`.
  - Theorem 4.1 (`main.tex:631-638`, Markov 1979 Theorem 7): `thm4_1_equally_monotonic`, `thm4_1_differently_monotonic`, `thm4_1_equally_monotonic_on`, `thm4_1_differently_monotonic_on`.
  - Theorem 4.2 (`main.tex:642-645`, Markov 1979 Theorem 9): `thm4_2_meanValue_Ioo`, `thm4_2_meanValue_Icc`.
  - Theorem 4.3 counterexample (`main.tex:650-721`): `thm4_3_counterexample`.
- [`SingleVarTaylor.lean`](Papers/arxiv_1902_10561/SingleVarTaylor.lean) — Section 4.1 repaired 1D Taylor theorems (`main.tex:650-721`):
  - `iteratedMarkovDeriv_endpoints_of_isMuIncreasing1D`, `thm4_3_cauchy_repair_Ioo`, `thm4_3_cauchy_repair`, `thm4_3_lagrange_repair`.
- [`SingleVarConvergence.lean`](Papers/arxiv_1902_10561/SingleVarConvergence.lean) — Section 4.1 convergence and Example 2 (`main.tex:722-762`):
  - Corollary 4.4 (`main.tex:722-725`): `cor4_4_remainder_norm_le`, `cor4_4_remainder_tendsto_zero`.
  - Eq. (18) (`main.tex:746-748`): `eq18_taylor_markovSub_tendsto`, `eq18_taylor_tendsto`.
  - Example 2 (`main.tex:749-762`): `example2Base`, `example2Fun`, `example2_piecewise`, `example2_endpoints_le`, `example2_iteratedMarkovDeriv_Ioi`, `example2_hasIteratedMarkovDerivOn_Ioi`, `example2_isMuIncreasing1D_Ioi`, `example2_taylor_inclusion_n3`, `example2_taylor_tendsto`.
- [`MultiVarTaylor.lean`](Papers/arxiv_1902_10561/MultiVarTaylor.lean) — Section 4.2 multivariate Taylor expansion (`main.tex:763-799`):
  - `iteratedRealPartial`, `iteratedIntervalPartial`, `HasIteratedIntervalPartialOn`, `multiVarTaylorTerm`, `multiVarTaylorPoly`.
  - `contDiffOn_iteratedRealPartial`, `iteratedDeriv_comp_affine`, `iteratedIntervalPartial_endpoints_of_isCompMuIncreasingOn`, `multiVarTaylorPoly_fst_eq`, `multiVarTaylorPoly_snd_eq`.
  - Theorem 4.5 (`main.tex:764-774`, Eq. (19) `main.tex:767-772`): `thm4_5_cauchy_repair_Ioo`, `thm4_5_cauchy_repair`, `thm4_5_lagrange_repair`.
- [`MultiVarTaylorCounterexamples.lean`](Papers/arxiv_1902_10561/MultiVarTaylorCounterexamples.lean) — Section 4.2 Theorem 4.5 counterexamples (`main.tex:764-774`):
  - `thm4_5_counterexample_missing_factor`, `thm4_5_counterexample_mixed_mu`, `thm4_5_counterexample_mu_decreasing`, `thm4_5_counterexample_order_inversion`.
- [`MultiVarConvergence.lean`](Papers/arxiv_1902_10561/MultiVarConvergence.lean) — Section 4.2 multivariate convergence and Example 3 (`main.tex:800-886`):
  - Corollary 4.6 (`main.tex:800-812`): `cor4_6_remainder_norm_le`, `cor4_6_remainder_cauchy_norm_le`, `cor4_6_remainder_tendsto_zero`, `cor4_6_unfactored_tendsto_zero`.
  - Eq. (22) (`main.tex:814-818`): `eq22_taylor_markovSub_tendsto`, `eq22_taylor_tendsto`.
  - Example 3 (`main.tex:823-886`): `example3Base₁`, `example3Base₂`, `example3Fun`, `example3_quadrant_I`–`IV`, `example3_iteratedIntervalPartial_quadrant_I`, `example3_mu_increasing_first_quadrant`, `example3_quadratic_taylor_at_two`, `example3_taylor_tendsto`.

## Source Correspondence

Complete correspondence between the compiled sections of `.source/main.tex` (`arXiv:1902.10561`) and Lean 4 declarations:

| Compiled TeX Item | `main.tex` Lines | Lean 4 Realization |
| --- | --- | --- |
| Eq. (1) (gH-difference) | `174-176` | `PaperLib.Analysis.IntervalCalculus.Basic.markovSub`, `Papers.arxiv_1902_10561.markovSub_eq_iff` |
| Definition 1 (1D gH-derivative) | `196-199` | `PaperLib.Analysis.IntervalCalculus.MarkovDeriv.{HasMarkovDerivAt, markovDeriv}` |
| Definition 2 (partial gH-derivative) | `200-203` | `PaperLib.Analysis.IntervalCalculus.Multivariate.{HasIntervalPartialDerivAt, intervalPartialDeriv}` |
| Definition 3 (1D $\mu$-monotonicity) | `216-219` | `Papers.arxiv_1902_10561.{IsMuIncreasing1D, IsMuDecreasing1D, IsMuMonotonic1D}` |
| Definition 4 (componentwise $\mu$-monotonicity) | `227-243` | `Papers.arxiv_1902_10561.{IsCompMuIncreasingOn, IsCompMuDecreasingOn, IsCompMuMonotonicOn, IsNonMuMonotonicAt}` |
| Note 1 | `251-265` | `Papers.arxiv_1902_10561.note1_partial_exists_endpoints_not_diff` |
| Theorem 3.1 | `266-286` | `Papers.arxiv_1902_10561.{thm3_1_part1, thm3_1_part2a_counterexample, thm3_1_part2a_repaired, thm3_1_part2b_increasing, thm3_1_part2b_decreasing}` |
| Definition 5 (Eqs. (7)–(8)) | `391-401` | `Papers.arxiv_1902_10561.{IsOsunaGHDiffAt, HasGHErrorFunctionAt, osunaGHDiffAt_not_implies_hasGHErrorFunctionAt}` |
| Theorem 3.2 | `402-408` | `Papers.arxiv_1902_10561.{thm3_2_counterexample, osuna_chain_rule_gradient_counterexample, thm3_2_partial_chain_rule, thm3_2_repaired}` |
| Corollary 3.3 | `465-469` | `Papers.arxiv_1902_10561.{corollary3_3_repaired, endpoint_chain_rule_1d}` |
| Note 2 | `471-477` | `Papers.arxiv_1902_10561.{note2_part1_increasing, note2_part1_decreasing, note2_part2_dec_inc, note2_part2_inc_dec}` |
| Proposition 1 | `480-493` | `Papers.arxiv_1902_10561.{prop1_part1, prop1_part2_counterexample, prop1_part2_repaired_direct, prop1_part2_repaired_same_sign, prop1_part2_repaired_opposite_sign}` |
| Example 1 | `499-516` | `Papers.arxiv_1902_10561.{example1Func, example1Func_mu_monotonic_third_quadrant, example1Func_hessian_at_neg_one}` |
| Proposition 2 | `602-604` | `Papers.arxiv_1902_10561.{prop2_smul_hasMarkovDerivAt, prop2_smul_markovDeriv}` |
| Theorem 4.1 (Markov 1979 Thm. 7) | `631-638` | `Papers.arxiv_1902_10561.{thm4_1_equally_monotonic, thm4_1_differently_monotonic}` |
| Theorem 4.2 (Markov 1979 Thm. 9) | `642-645` | `Papers.arxiv_1902_10561.{thm4_2_meanValue_Ioo, thm4_2_meanValue_Icc}` |
| Theorem 4.3 & Eq. (15) | `650-661` | `Papers.arxiv_1902_10561.{thm4_3_counterexample, thm4_3_cauchy_repair_Ioo, thm4_3_cauchy_repair, thm4_3_lagrange_repair}` |
| Corollary 4.4 | `722-725` | `Papers.arxiv_1902_10561.{cor4_4_remainder_norm_le, cor4_4_remainder_tendsto_zero}` |
| Eq. (18) & Example 2 | `746-762` | `Papers.arxiv_1902_10561.{eq18_taylor_markovSub_tendsto, eq18_taylor_tendsto, example2Fun, example2_taylor_inclusion_n3, example2_taylor_tendsto}` |
| Theorem 4.5 & Eq. (19) | `764-774` | `Papers.arxiv_1902_10561.{thm4_5_cauchy_repair_Ioo, thm4_5_cauchy_repair, thm4_5_lagrange_repair, thm4_5_counterexample_missing_factor, thm4_5_counterexample_mixed_mu, thm4_5_counterexample_mu_decreasing, thm4_5_counterexample_order_inversion}` |
| Corollary 4.6 | `800-812` | `Papers.arxiv_1902_10561.{cor4_6_remainder_norm_le, cor4_6_remainder_cauchy_norm_le, cor4_6_remainder_tendsto_zero, cor4_6_unfactored_tendsto_zero}` |
| Eq. (22) & Example 3 | `814-886` | `Papers.arxiv_1902_10561.{eq22_taylor_markovSub_tendsto, eq22_taylor_tendsto, example3Fun, example3_mu_increasing_first_quadrant, example3_quadratic_taylor_at_two, example3_taylor_tendsto}` |

## Formalization Notes

This file records formalization notes and statement discrepancies identified during the Lean 4 formalization of Priyanka Roy and Geetanjali Panda, *"Expansion of Generalized Hukuhara Differentiable Interval Valued Function"*, `arXiv:1902.10561` (`main.tex`). Each item below is accompanied by a verified counterexample and sharp repaired theorem inside namespace `Papers.arxiv_1902_10561` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Theorem 3.1(2)(a) (`main.tex:272-277`) — Cross-endpoint lateral derivative identity

- **Compiled claim (`arXiv:1902.10561`, `main.tex:273`)**: Assuming $\partial \hat{f}(x)/\partial x_i$ exists, $\hat{f}$ is non-$\mu$-monotonic with respect to $x_i$ near $x$, and all four one-sided lateral partial derivatives of $\underline{f}$ and $\overline{f}$ exist at $x$, the statement prints
  $$
  \left(\frac{\partial \overline{f}(x)}{\partial x_i}\right)_- = \left(\frac{\partial \overline{f}(x)}{\partial x_i}\right)_+
  \quad\text{and}\quad
  \left(\frac{\partial \underline{f}(x)}{\partial x_i}\right)_+ = \left(\frac{\partial \overline{f}(x)}{\partial x_i}\right)_-.
  $$
- **Discrepancy**: In the first equality, $(\partial \overline{f}/\partial x_i)_+$ appears in place of $(\partial \underline{f}/\partial x_i)_-$ (compare lines 331–356 of `main.tex`). Under non-$\mu$-monotonicity, the left and right lateral derivatives of $\overline{f}$ (and likewise of $\underline{f}$) generally differ and instead satisfy cross-endpoint matching.
- **Counterexample (`Papers.arxiv_1902_10561.thm3_1_part2a_counterexample`)**: For $\hat{f} : \mathbb{R}^1 \to I(\mathbb{R})$ defined by $\hat{f}(y) = y_0 \cdot [0, 1] = [0 \vee y_0]$ (`[y_0, 0]` for $y_0 \le 0$ and $[0, y_0]$ for $y_0 \ge 0$) at $x = (0)$, $\partial \hat{f}(0)/\partial x_0 = [0, 1]$ exists, $\hat{f}$ is non-$\mu$-monotonic at $0$, and the four lateral partial derivatives are $(\partial \underline{f}/\partial x_0)_- = 1$, $(\partial \underline{f}/\partial x_0)_+ = 0$, $(\partial \overline{f}/\partial x_0)_- = 0$, and $(\partial \overline{f}/\partial x_0)_+ = 1$, so $(\partial \overline{f}/\partial x_0)_- \ne (\partial \overline{f}/\partial x_0)_+$.
- **Sharp repair (`Papers.arxiv_1902_10561.thm3_1_part2a_repaired`)**: Under all hypotheses of Theorem 3.1(2)(a), the cross-endpoint identities
  $$
  \left(\frac{\partial \underline{f}(x)}{\partial x_i}\right)_- = \left(\frac{\partial \overline{f}(x)}{\partial x_i}\right)_+
  \quad\text{and}\quad
  \left(\frac{\partial \overline{f}(x)}{\partial x_i}\right)_- = \left(\frac{\partial \underline{f}(x)}{\partial x_i}\right)_+
  $$
  hold, together with the stated unordered-interval representations of $\partial \hat{f}(x)/\partial x_i$.

---

### 2. Definition 5 (Eqs. (7)–(8), `main.tex:391-401`) — Continuous partials vs. error-function gH-differentiability

- **Compiled claim (`arXiv:1902.10561`, `main.tex:391-401`)**: After recalling the definition of gH-differentiability from Osuna-Gómez et al. (all partial gH-derivatives exist and are continuous in a neighborhood of $x$; `IsOsunaGHDiffAt`), the text states that this notion *"may be restated in terms of interval valued error function"* (`HasGHErrorFunctionAt`, Eqs. (7)–(8)).
- **Discrepancy**: `HasGHErrorFunctionAt` is strictly stronger than `IsOsunaGHDiffAt`: `hasGHErrorFunctionAt_iff_hasMarkovFDerivAt` proves that `HasGHErrorFunctionAt F x` is equivalent to metric Markov–Fréchet differentiability `HasMarkovFDerivAt F (intervalGrad F x) x`, whereas continuous partial gH-derivatives alone do not control linear approximations along general non-coordinate directions.
- **Counterexample (`Papers.arxiv_1902_10561.osunaGHDiffAt_not_implies_hasGHErrorFunctionAt`)**: Using the smooth separation witness `NonemptyInterval.not_hasMarkovFDerivAt_quadraticGap`, $\hat{f}(x_1, x_2) = [0, (x_1 - x_2)^2 + 1]$ is globally endpoint-$C^1$ (hence satisfies `IsOsunaGHDiffAt` everywhere, and in particular at $x_0 = (1, 0)$), yet fails `HasGHErrorFunctionAt` at $(1, 0)$ because along $v = (1, 1)$ its directional Markov derivative is $\hat{0} \ne [-2, 2] = \sum_i v_i \partial_i \hat{f}(1, 0)$.

---

### 3. Theorem 3.2 (`main.tex:402-464`) and Corollary 3.3 (`main.tex:465-469`) — Composite chain rule

- **Compiled claim (`arXiv:1902.10561`, `main.tex:402-469`)**: Theorem 3.2 states that if $\hat{f} : \mathbb{R}^n \to I(\mathbb{R})$ is gH-differentiable at $x_0 = u(a)$ and $u : \mathbb{R}^m \to \mathbb{R}^n$ is differentiable at $a$, then $\hat{G} = \hat{f} \circ u$ is gH-differentiable at $a$ and $\nabla \hat{G}(a) = Du(a)^T \nabla \hat{f}(x_0)$, with Corollary 3.3 specializing to $m = 1$.
- **Discrepancies**:
  1. Under `IsOsunaGHDiffAt`, the gradient chain-rule formula fails already for $m = 1$ and affine $u$: for $\hat{f}(x_1, x_2) = [0, (x_1 - x_2)^2 + 1]$ and $u(t) = (1 + t, t)$, `Papers.arxiv_1902_10561.osuna_chain_rule_gradient_counterexample` shows that `IsOsunaGHDiffAt F (u 0)` holds, yet $(\hat{f} \circ u)'(0) = \hat{0} \ne [-2, 2] = \sum_i u'_i(0)\,\partial_i \hat{f}(u(0))$.
  2. Even under both `IsOsunaGHDiffAt` and the stronger `HasGHErrorFunctionAt` condition for $\hat{f}$, when $m \ge 2$ the composite function $\hat{f} \circ u$ need not inherit `HasGHErrorFunctionAt` at $a$ because scalar multiplication by real numbers on $I(\mathbb{R})$ is only subdistributive (`(c_1 + c_2)\hat{g} \subseteq c_1 \hat{g} \oplus c_2 \hat{g}`), failing equality when $c_1, c_2$ have opposite signs and $\mu(\hat{g}) > 0$ (Eqs. (13)–(14) at `main.tex:442-446`, and the proof expansion at `main.tex:456-460`).
- **Counterexample (`Papers.arxiv_1902_10561.thm3_2_counterexample`)**: Taking $m = n = 2$, $\hat{f}(x_1, x_2) = [0, (x_1 + 1)^2]$ (which is globally endpoint-$C^1$, hence satisfies `IsOsunaGHDiffAt` everywhere, and satisfies `HasGHErrorFunctionAt` at $(0, 0)$ with $\nabla \hat{f}(0, 0) = ([0, 2], \hat{0})^T$), and the linear map $u(t_1, t_2) = (t_1 + t_2, 0)$, all partial gH-derivatives of $\hat{f} \circ u$ exist at $(0, 0)$, yet $\hat{f} \circ u$ fails `HasGHErrorFunctionAt` at $(0, 0)$ (along $v = (1, -1)$, its directional Markov derivative is $\hat{0}$, whereas $\sum_j v_j \partial_j(\hat{f} \circ u)(0, 0) = [-2, 2]$).
- **Sharp repairs**:
  - `Papers.arxiv_1902_10561.thm3_2_partial_chain_rule`: Under `HasGHErrorFunctionAt F (u a)` and `HasFDerivAt u D a`, all partial gH-derivatives of $\hat{f} \circ u$ at $a$ exist and satisfy $\nabla(\hat{f} \circ u)(a) = Du(a)^T \nabla\hat{f}(u(a))$.
  - `Papers.arxiv_1902_10561.thm3_2_repaired`: `HasGHErrorFunctionAt (F ∘ u) a` holds when, in addition, for every $i \in \{1, \dots, n\}$ either $\mu(\partial_i \hat{f}(u(a))) = 0$ or row $i$ of $Du(a)$ has at most one nonzero entry.
  - `Papers.arxiv_1902_10561.corollary3_3_repaired`: For $m = 1$, assuming `HasGHErrorFunctionAt F (u a)` and `HasDerivAt u u' a`, $\hat{f} \circ u$ is Markov differentiable at $a$ with derivative $\sum_{i=1}^n u'_i(a)\,\partial_i \hat{f}(u(a))$.

---

### 4. Proposition 1(2) (`main.tex:486-490`) — Second-order partial endpoints

- **Compiled claim (`arXiv:1902.10561`, `main.tex:486-490`)**: If $\partial^2 \hat{f}(x)/(\partial x_j \partial x_i)$ exists and $\partial \hat{f}/\partial x_i$ is $\mu$-monotonic with respect to $x_j$, then $\partial^2 \hat{f}(x)/(\partial x_j \partial x_i)$ equals $[\partial^2 \underline{f}/\partial x_j \partial x_i, \partial^2 \overline{f}/\partial x_j \partial x_i]$ if $\partial \hat{f}/\partial x_i$ is $\mu$-increasing wrt $x_j$ and $[\partial^2 \overline{f}/\partial x_j \partial x_i, \partial^2 \underline{f}/\partial x_j \partial x_i]$ if $\partial \hat{f}/\partial x_i$ is $\mu$-decreasing wrt $x_j$.
- **Discrepancy**: Whether $\partial \hat{f}/\partial x_i$ equals $[\partial \underline{f}/\partial x_i, \partial \overline{f}/\partial x_i]$ or $[\partial \overline{f}/\partial x_i, \partial \underline{f}/\partial x_i]$ depends on the $\mu$-monotonicity orientation of $\hat{f}$ itself with respect to $x_i$ (Theorem 3.1(2)(b)). Omitting that first-order orientation swaps $\underline{f}$ and $\overline{f}$ whenever $\hat{f}$ is $\mu$-decreasing with respect to $x_i$.
- **Counterexample (`Papers.arxiv_1902_10561.prop1_part2_counterexample`)**: For $\hat{f}(x) = [-x_0^2, 0]$ on $\mathbb{R}^1$ over the neighborhood $\Omega = \{y \mid y_0 < 0\}$ of $x = (-1)$, $\partial \hat{f}(y)/\partial x_0 = [0, -2y_0]$ is $\mu$-decreasing with respect to $x_0$ on $\Omega$ and $\partial^2 \hat{f}(-1)/\partial x_0^2 = [-2, 0]$, yet $\partial^2 \underline{f}(-1)/\partial x_0^2 = -2 < 0 = \partial^2 \overline{f}(-1)/\partial x_0^2$, whereas the stated $\mu$-decreasing branch evaluates to the inverted endpoints $[0, -2]$.
- **Sharp repairs**: `Papers.arxiv_1902_10561.prop1_part2_repaired_direct` (endpoints of $\partial \hat{f}/\partial x_i$), `Papers.arxiv_1902_10561.prop1_part2_repaired_same_sign` (same $\mu$-monotonicity orientation for $\hat{f}$ wrt $x_i$ and $\partial \hat{f}/\partial x_i$ wrt $x_j$), and `Papers.arxiv_1902_10561.prop1_part2_repaired_opposite_sign` (opposite orientations).

---

### 5. Theorem 4.3 (Eq. (15), `main.tex:650-721`) — Single-variable Taylor expansion

- **Compiled claim (`arXiv:1902.10561`, `main.tex:650-660`)**: Assumes $\hat{f}', \dots, \hat{f}^{(n)}$ exist and are $\mu$-monotonic on $\Delta = [a, x]$, and $\hat{\phi}_i(t) = \frac{(x-t)^{i-1}}{(i-1)!}\hat{f}^{(i-1)}(t)$ are $\mu$-monotonic for each $i$, to deduce the Cauchy Taylor inclusion (Eq. (15)). The proof sketches Case 1 (equally $\mu$-increasing, and remarks at line 693 that the equally $\mu$-decreasing case follows similarly) and Case 2 (differently $\mu$-monotonic, lines 694–710).
- **Discrepancy**: In the $\mu$-decreasing case ($\hat{f}$ $\mu$-decreasing on $[a, x]$), Theorem 3.1(2)(b) swaps the lower and upper endpoint derivatives ($\hat{f}' = [\overline{f}', \underline{f}']$), whereas line 698 of `main.tex` substitutes $[\underline{f}', \overline{f}']$ and uses gH-cancellation as if $\hat{f}$ were $\mu$-increasing. Consequently, Eq. (15) fails when $\hat{f}$ is $\mu$-decreasing, even when $\hat{f}, \hat{f}', \dots, \hat{f}^{(n)}$ and every $\hat{\phi}_i$ are $\mu$-monotonic on $[a, x]$.
- **Counterexample (`Papers.arxiv_1902_10561.thm4_3_counterexample`)**: Taking $\hat{f}(t) = [t \vee (2 - t)]$ on $\Delta = [0, 1]$ with $a = 0$, $x = 1$, and $n = 2$, $\hat{f}, \hat{f}' \equiv [-1, 1]$, and $\hat{f}'' \equiv \hat{0}$ exist and are $\mu$-monotonic on $[0, 1]$, and both $\hat{\phi}_1(t) = \hat{f}(t)$ and $\hat{\phi}_2(t) = (1 - t)[-1, 1]$ are $\mu$-decreasing (hence $\mu$-monotonic) on $[0, 1]$. However, $\hat{f}(0) \oplus \hat{f}'(0) = [-1, 3]$ and $\hat{f}(1) = [1, 1]$, so $\hat{f}(1) \ominus_{gH} (\hat{f}(0) \oplus \hat{f}'(0)) = [-2, 2] \not\subseteq \{0\}$.
- **Sharp repairs**: On an open neighborhood $\Omega \supseteq [a, x]$ (with $a \le x$) where $\hat{f}$ is $n$ times gH-differentiable:
  - `Papers.arxiv_1902_10561.thm4_3_cauchy_repair_Ioo` and `Papers.arxiv_1902_10561.thm4_3_cauchy_repair` (Cauchy remainder) assume $\hat{f}, \hat{f}', \dots, \hat{f}^{(n-2)}$ are $\mu$-increasing on $\Omega$ (`∀ k < n - 1`, with no $\mu$-monotonicity needed on $\hat{f}^{(n-1)}$).
  - `Papers.arxiv_1902_10561.thm4_3_lagrange_repair` (Lagrange remainder) assumes $\hat{f}, \dots, \hat{f}^{(n-2)}$ are $\mu$-increasing on $\Omega$, $\hat{f}^{(n-1)}$ is $\mu$-monotonic (increasing or decreasing) on $\Omega$, and $\hat{f}^{(n)}$ is continuous on $[a, x]$.

---

### 6. Theorem 4.5 (Eq. (19), `main.tex:764-799`) and Corollary 4.6 (`main.tex:800-812`) — Multivariate Taylor expansion

- **Compiled claim (`arXiv:1902.10561`, `main.tex:764-774`)**: For $\hat{f} : \Omega \subseteq \mathbb{R}^n \to I(\mathbb{R})$ gH-differentiable up to order $s$ on an open convex set $\Omega$, assuming $\hat{f}$ and its partial derivatives up to order $s$ are componentwise $\mu$-monotonic on $\Omega$ and each $\hat{\psi}_i(t) = \frac{(\xi - t)^{i-1}}{(i-1)!}\hat{g}^{(i-1)}(t)$ is $\mu$-monotonic for $a, x \in \Omega$, Theorem 4.5 asserts Eq. (19):
  $$
  \hat{f}(x) \ominus_{gH} T_{s-1}(\hat{f}; a, x)
  \subseteq \bigcup_{c \in L.S.\{a, x\}} \frac{1}{(s - 1)!}
    \sum_{i_1,\dots,i_s = 1}^n \frac{\partial^s \hat{f}(c)}{\partial x_{i_1}\cdots \partial x_{i_s}}
    (x_{i_1} - a_{i_1})\cdots (x_{i_s} - a_{i_s}).
  $$
- **Discrepancies**: Four independent issues affect Eq. (19) as printed, each verified by an explicit counterexample:
  1. **Omitted $(1 - \theta)^{s-1}$ (or $1/s$) remainder factor (`Papers.arxiv_1902_10561.thm4_5_counterexample_missing_factor`)**: Line 770 omits the factor $(1 - \theta)^{s-1}$ from the 1D Cauchy remainder (Eq. (15), `main.tex:658`) and the single-variable substitution (Eqs. (20)–(21), `main.tex:786-795`), or $1/s$ for the Lagrange $1/s!$ denominator. For $n = 2$, $s = 2$, $\hat{f}(x_1, x_2) = [x_1^2, x_1^2 + 1]$ on $\Omega = \mathbb{R}^2$, $a = (0, 0)$, and $x = (1, 0)$, all endpoints are $C^\infty$, `HasGHErrorFunctionAt` holds everywhere, all iterated partials are componentwise $\mu$-increasing, $a_i \le x_i$, and $\hat{\psi}_1, \hat{\psi}_2$ are $\mu$-monotonic for every $\xi \in [0, 1]$, yet the LHS is $\{1\} \not\subseteq \{2\}$.
  2. **Mixed componentwise $\mu$-monotonicity and Osuna-Gómez differentiability (`Papers.arxiv_1902_10561.thm4_5_counterexample_mixed_mu`)**: For $n = 2$, $s = 2$, $\hat{f}(x_1, x_2) = [0 \vee (x_1 - x_2)]$ on $\Omega = \{y \in \mathbb{R}^2 \mid y_2 < y_1\}$, $a = (1, 0)$, and $x = (2, 1)$, endpoints are $C^\infty$, `IsOsunaGHDiffAt` holds everywhere, $\hat{f}$ is componentwise $\mu$-increasing wrt $x_1$ and $\mu$-decreasing wrt $x_2$, all higher partials are componentwise $\mu$-monotonic, $a_i \le x_i$, and $\hat{\psi}_1, \hat{\psi}_2$ are $\mu$-monotonic, yet the Taylor inclusion fails in its literal, Cauchy, and Lagrange remainder forms ($1 \in [-1, 1] \not\subseteq \{0\}$).
  3. **Componentwise $\mu$-decreasingness (`Papers.arxiv_1902_10561.thm4_5_counterexample_mu_decreasing`)**: For $n = 2$, $s = 2$, $\hat{f}(x_1, x_2) = [x_1 \vee (4 - x_1)]$ on $\Omega = \{y \in \mathbb{R}^2 \mid y_1 < 2\}$, $a = (0, 0)$, and $x = (1, 0)$, endpoints are $C^\infty$, `HasGHErrorFunctionAt` holds everywhere, $\hat{f}$ is componentwise $\mu$-decreasing wrt $x_1$, all higher partials are componentwise $\mu$-monotonic, $a_i \le x_i$, and at $\xi = 1$ both $\hat{\psi}_1$ and $\hat{\psi}_2$ are $\mu$-decreasing on $[0, 1]$ (note that on the Theorem 4.3 interval $[0, \xi]$ of Eq. (20), $\hat{\psi}_1$ and $\hat{\psi}_2$ are $\mu$-decreasing for every $\xi \in [0, 1]$), yet all three remainder forms fail ($2 \in [-2, 2] \not\subseteq \{0\}$).
  4. **Coordinate ordering $a_i \le x_i$ (`Papers.arxiv_1902_10561.thm4_5_counterexample_order_inversion`)**: Even under $C^\infty$ endpoints, `HasGHErrorFunctionAt` everywhere, and componentwise $\mu$-increasingness of all iterated partials up to order $s$, violating $a_i \le x_i$ causes scalar factors $(x_i - a_i) < 0$ to reverse interval endpoints in `multiVarTaylorPoly` so that both the Cauchy and Lagrange remainder inclusions fail: for $\hat{f}(x_1, x_2) = [0 \vee x_1]$ on $\{y \in \mathbb{R}^2 \mid 0 < y_1\}$ with $a = (2, 0)$ and $x = (1, 0)$, $1 \in [-1, 1] \not\subseteq \{0\}$.
- **Minor notation slips normalized in the formalization**:
  - In `main.tex:766`, the index of $\hat{\Psi}(t) = \sum_{i=1}^n \hat{\psi}_i(t)$ uses $n$ instead of $s$, and the proof (`main.tex:776-777`) writes $b$ for $x$.
  - In Eq. (19) (`main.tex:769`) and Eq. (22) (`main.tex:816`), the $(s - 1)$-th sum prints upper index $i_s$ instead of $i_{s-1}$ and omits the denominator/product ellipsis in the final term.
  - In Corollary 4.6 (`main.tex:801`), the text reads *"for sufficiently large $n$"* instead of $s$ and writes $\cup \sum_{i_1,\dots,i_s}$ without displaying the union parameter $c \in L.S.\{a, x\}$ (or Cauchy factor $(1-\theta)^{s-1}$).
- **Sharp repairs**:
  - `Papers.arxiv_1902_10561.thm4_5_cauchy_repair_Ioo`, `Papers.arxiv_1902_10561.thm4_5_cauchy_repair` (Cauchy remainder), and `Papers.arxiv_1902_10561.thm4_5_lagrange_repair` (Lagrange remainder) establish the multivariate interval Taylor inclusions under $C^s$ endpoints on open $\Omega \supseteq \mathrm{segment}\,\mathbb{R}\,a\,x$, componentwise $\mu$-increasingness of all iterated partial gH-derivatives of order $< s - 1$ on $\Omega$, and $a_i \le x_i$ for all coordinates $i$.
  - `Papers.arxiv_1902_10561.cor4_6_remainder_norm_le`, `Papers.arxiv_1902_10561.cor4_6_remainder_cauchy_norm_le`, `Papers.arxiv_1902_10561.cor4_6_remainder_tendsto_zero`, `Papers.arxiv_1902_10561.cor4_6_unfactored_tendsto_zero`, `Papers.arxiv_1902_10561.eq22_taylor_markovSub_tendsto`, and `Papers.arxiv_1902_10561.eq22_taylor_tendsto` prove the remainder bounds and convergence in Corollary 4.6 and Eq. (22) atop these repaired hypotheses.
