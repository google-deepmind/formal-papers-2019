# Formalization of *On Critical Point for Functions with Bounded Parameters* (`arXiv:1907.09940v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Priyanka Roy and Geetanjali Panda, *On Critical Point for Functions with Bounded Parameters* (`arXiv:1907.09940v1`), covering interval arithmetic, Markov differentiation, multivariate descent directions, critical points, convex exact line search, and the worked numerical example.

## Source & Attribution

- **Title**: On Critical Point for Functions with Bounded Parameters
- **Authors**: Priyanka Roy, Geetanjali Panda
- **Copyright**: Copyright © 2019 Priyanka Roy and Geetanjali Panda (retained under the source license; no separate copyright notice is embedded in the LaTeX source).
- **Source**: [https://arxiv.org/abs/1907.09940](https://arxiv.org/abs/1907.09940) (`arXiv:1907.09940v1`, dated `2019-07-23`; compiled LaTeX source at `arxiv-ieee.tex`).
- **Source License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legalcode: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: Per Section 5 of CC BY 4.0, both the source work and this formalization are provided "as is" without warranties of any kind.
- **Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_1907_09940/*.lean`) and `README.md` are an AI-generated formalization adapted and modified from the `arXiv:1907.09940v1` LaTeX source.
- **Non-Endorsement**: No endorsement by the original authors is implied.

## Scope

- **Coverage**: Formalizes every mathematical definition, proposition, theorem, remark, algorithm step, and numerical verification from the compiled TeX of `arXiv:1907.09940v1` (Sections 2–4, stopping at `\end{document}` and excluding commented draft blocks).
- **Statement discrepancies & repairs**: Four statement or numerical discrepancies in `arXiv:1907.09940v1` are paired with compiling counterexamples on genuine carriers under standard Lean axioms and sharp amended theorems in the Lean modules, detailed in `## Formalization Notes`.
- **Carriers**: Modeled directly on Mathlib's compact real intervals `NonemptyInterval ℝ` and `EuclideanSpace ℝ (Fin n)` together with the reusable Markov interval calculus modules under `PaperLib.Analysis.IntervalCalculus`.

## Formalization Notes

All references below are to the compiled LaTeX source `arxiv-ieee.tex` of `arXiv:1907.09940v1` (Priyanka Roy and Geetanjali Panda, *On Critical Point for Functions with Bounded Parameters*, dated `2019-07-23`). Each item documents a formal statement or numerical discrepancy found during formalization, cites a compiling Lean 4 counterexample on genuine interval and Euclidean-space carriers, and records the corresponding amended formulation.

---

### 1. Markov Differentiability Remainder Formulations and Multivariate Chain Rule

* **Source locations (`arXiv:1907.09940v1`)**:
  * Section 2, Definition 1 and Eq. (2) (`arxiv-ieee.tex`, lines 217–222)
  * Section 3, Definition 3 (`arxiv-ieee.tex`, lines 253–258)
  * Section 3, proof of Theorem 3.1 (`arxiv-ieee.tex`, lines 271–278)

* **Note**:
  1. **Unscaled remainder (Eq. (2), lines 217–222)**: The alternative 1D differentiability condition states $\breve{F}(x_0 + h) \ominus_M \breve{F}(x_0) = h \odot \breve{F}'(x_0) \oplus \breve{E}_{x_0}(h)$ with $\lim_{h \to 0} \breve{E}_{x_0}(h) = \breve{0}$, omitting the $|h|$ factor multiplying $\breve{E}_{x_0}(h)$. Any Lipschitz function with $f(h) - f(0) = O(|h|)$ satisfies the unscaled condition with $\breve{F}'(0) = \breve{0}$ even when no Markov derivative exists.
  2. **Minkowski addition `=` + `⊕` (Eq. (2) and Definition 3, lines 219, 256)**: Because compact interval widths satisfy $\mathrm{width}(A \oplus B) = \mathrm{width}(A) + \mathrm{width}(B) \ge \mathrm{width}(A)$, the equation $\breve{F}(x_0 + h) \ominus_M \breve{F}(x_0) = h \odot \breve{F}'(x_0) \oplus |h| \odot \breve{E}_{x_0}(h)$ forces $\mathrm{width}(\breve{F}(x_0 + h) \ominus_M \breve{F}(x_0)) \ge |h|\,\mathrm{width}(\breve{F}'(x_0))$, which fails whenever the interval width decreases slightly along $h$ even for smooth 1D functions.
  3. **Endpoint $C^1$ vs. metric Fréchet differentiability and line chain rule (Definition 3, lines 253–258; proof of Theorem 3.1, line 272)**: A globally smooth interval map $F(x) = [\underline{F}(x), \overline{F}(x)]$ with $C^1$ endpoints in $\mathbf{R}^2$ need not satisfy the multivariate metric Markov–Fréchet expansion `(F(x₀ + h) ⊖ₘ F(x₀)) ⊖ₘ ∑ i, hᵢ • ∂ᵢ F(x₀) = ‖h‖ • E(h)`, because directional widths along diagonals can cancel strictly relative to the coordinatewise sum of interval partial derivatives. Consequently, the directional composite derivative $\breve{\phi}'(t)$ along a segment satisfies a strict inclusion $\breve{\phi}'(t) \subsetneq \sum_{i=1}^n (v_i - u_i) \odot \partial_i \breve{F}(\gamma(t))$ rather than equality.

* **Compiling counterexamples**:
  * [`Papers.arxiv_1907_09940.erratum1a_unscaled_remainder_not_diff`](Papers/arxiv_1907_09940/Prerequisites.lean) (`f t = NonemptyInterval.pure |t|` at `0` satisfies the unscaled `= +` remainder with `f' = 0` and `E h = NonemptyInterval.pure |h|`, yet is not Markov differentiable at `0`).
  * [`Papers.arxiv_1907_09940.erratum1a_additive_remainder_fails`](Papers/arxiv_1907_09940/Prerequisites.lean) (`f t = [0, t^2 + t + 1]` is Markov differentiable at `0` with `f'(0) = [0, 1]`, yet no interval `E` satisfies `f h ⊖ₘ f 0 = h • f'(0) + E` for any `h ∈ (-1, 0)`).
  * [`Papers.arxiv_1907_09940.erratum1b_additive_remainder_fails`](Papers/arxiv_1907_09940/DescentDirection.lean) (globally endpoint-`C^1` map `F x = [0, (x 0)^2 + x 0 + 1]` on `EuclideanSpace ℝ (Fin 1)` fails the additive remainder formulation on every ball around `0`).
  * [`Papers.arxiv_1907_09940.erratum1b_metric_fderiv_fails_endpointC1`](Papers/arxiv_1907_09940/DescentDirection.lean) and [`Papers.arxiv_1907_09940.erratum1b_lineChainRule_strictInclusion`](Papers/arxiv_1907_09940/DescentDirection.lean) (globally endpoint-`C^1` map `F(x₁, x₂) = [0, (x₁ - x₂)^2 + 1]` at `(1, 0)` along `(1, 1)` has line derivative `0 ⊊ [-2, 2] = ∑ i, vᵢ • ∂ᵢ F(1, 0)` and fails `HasMarkovFDerivAt`; see also [`Papers.arxiv_1907_09940.exampleFunc_not_hasMarkovFDerivAt_one_negOne`](Papers/arxiv_1907_09940/NumericalExample.lean) for the paper's own Example 1 at `(1, -1)`).

* **Amended statements**:
  * [`Papers.arxiv_1907_09940.hasMarkovDerivAt_iff_remainder`](Papers/arxiv_1907_09940/Prerequisites.lean): `(f (x₀ + h) ⊖ₘ f x₀) ⊖ₘ (h • f') = |h| • E h` near `0` with `E h → 0`.
  * [`Papers.arxiv_1907_09940.segmentMeanValue_of_isEndpointDiffOn`](Papers/arxiv_1907_09940/DescentDirection.lean) (alongside [`Papers.arxiv_1907_09940.segmentMeanValue_of_hasMarkovFDerivAt`](Papers/arxiv_1907_09940/DescentDirection.lean)): proves Theorem 3.1's mean-value inclusion (Eq. (3)) directly from endpoint differentiability `IsEndpointDiffOn F Ω` by composing the endpoint chain rule along the segment $\gamma$ (`NonemptyInterval.IsEndpointDiffAt.hasMarkovLineDerivAt`), applying the one-dimensional Markov Mean-Value Theorem (`NonemptyInterval.markovSub_subset_iUnion_smul_markovDeriv_Icc`) to $F \circ \gamma$, and enclosing the resulting directional derivative inside the coordinate box sum (via `NonemptyInterval.markovSub_subset_iUnion_lineSegment_of_isEndpointDiffOn`).

---

### 2. Missing Hypotheses in Theorem 4.1

* **Source location (`arXiv:1907.09940v1`)**:
  * Section 4, Theorem 4.1 (`arxiv-ieee.tex`, lines 446–454).

* **Note**:
  Theorem 4.1 assumes `F` is differentiable and $0 \notin \mathrm{int}(\breve{g}_i(x))$ for every $i = 1, \dots, n$, and concludes that any vector $\overline{d}$ with $\overline{d}_i \in \ominus_M \breve{g}_i(x)$ is a descent direction at $x$. Three issues prevent this conclusion under the stated hypotheses:
  1. **Zero partial derivative interval $\breve{g}_i(x) = [0, 0]$**: Since $\mathrm{int}([0, 0]) = \emptyset$, $0 \notin \mathrm{int}([0, 0])$ holds trivially, yet $\overline{d} = 0 \in \ominus_M [0, 0]$ is not a descent direction.
  2. **Boundary zero $0 \in \partial \breve{g}_i(x)$**: Even for a globally endpoint-$C^1$ function on $\mathbf{R}$, such as $F(x) = [0, x^2 + x + 1]$ at $x = 0$, the partial derivative is $\breve{g}_0(0) = [0, 1]$, which satisfies $0 \notin \mathrm{int}([0, 1]) = (0, 1)$, yet no $d \in \ominus_M [0, 1] = [-1, 0]$ is a descent direction at $0$ (because $\underline{F}(x) = 0$ identically).
  3. **Partial differentiability without continuous/joint differentiability**: A discontinuous function such as $F(x_1, x_2) = \mathrm{pure}(x_1 + x_2 + \mathbf{1}_{x_1 \neq 0 \land x_2 \neq 0})$ has all partial Markov derivatives $\partial_i F(0) = \mathrm{pure}(1)$ (so $0 \notin \breve{g}_i(0)$), yet $\overline{d} = (-1, -1)$ fails to decrease $F$ along $(0, \delta)$. (And if dimension $n = 0$, the box sum is empty and no descent direction exists.)

* **Compiling counterexamples**:
  * [`Papers.arxiv_1907_09940.erratum2_zero_partial_not_descent`](Papers/arxiv_1907_09940/CriticalPoint.lean) (constant $F = 0$, $d = 0$).
  * [`Papers.arxiv_1907_09940.erratum2_boundary_zero_not_descent`](Papers/arxiv_1907_09940/CriticalPoint.lean) ($F(x) = [0, x^2 + x + 1]$ at $x = 0$ with $g_0(0) = [0, 1]$).
  * [`Papers.arxiv_1907_09940.erratum2_partial_only_not_descent`](Papers/arxiv_1907_09940/CriticalPoint.lean) ($F(x_1, x_2) = \mathrm{pure}(x_1 + x_2 + \mathbf{1}_{x_1 \neq 0 \land x_2 \neq 0})$ at $0$).

* **Amended statements**:
  * [`Papers.arxiv_1907_09940.boxDescent_isDescentDirection_of_isEndpointC1On`](Papers/arxiv_1907_09940/CriticalPoint.lean) and [`Papers.arxiv_1907_09940.boxDescent_isDescentDirection_of_contMarkovDiffOn`](Papers/arxiv_1907_09940/CriticalPoint.lean): require $n \ge 1$ (`[NeZero n]`), strict exclusion $0 \notin \breve{g}_i(x)$ for all $i$, and `IsEndpointC1On F Ω` (or `ContMarkovDiffOn F Ω`) on an open set `Ω` containing `x`.
  * [`Papers.arxiv_1907_09940.remark2Dir_isDescentDirection_of_isEndpointC1On`](Papers/arxiv_1907_09940/CriticalPoint.lean) and [`Papers.arxiv_1907_09940.remark2Dir_isDescentDirection_of_contMarkovDiffOn`](Papers/arxiv_1907_09940/CriticalPoint.lean): at any non-critical point $x \in \Omega$, setting $\overline{d}_i = 0$ whenever $0 \in \breve{g}_i(x)$ (including boundary zeros, strengthening Remark 2's $0 \in \mathrm{int}(\breve{g}_i(x))$) and choosing $\overline{d}_i \in \ominus_M \breve{g}_i(x)$ otherwise always yields a valid descent direction.

---

### 3. Conflating Coordinatewise `g̲, g̅` with Endpoint Gradients in Descent Cones and Line Search

* **Source locations (`arXiv:1907.09940v1`)**:
  * Section 3, descent-cone display (`arxiv-ieee.tex`, lines 332–335)
  * Section 4, exact convex line-search formula (`arxiv-ieee.tex`, lines 474–475)

* **Note**:
  Notation 1 (lines 291–296) defines $\underline{g}_i(x) = \min\{\partial_i \underline{F}(x), \partial_i \overline{F}(x)\}$ and $\overline{g}_i(x) = \max\{\partial_i \underline{F}(x), \partial_i \overline{F}(x)\}$. Because the min and max are taken coordinatewise rather than functionwise, $\underline{g}(x) \neq \nabla \underline{F}(x)$ and $\overline{g}(x) \neq \nabla \overline{F}(x)$ in general:
  1. **Descent cone (lines 332–335)**: The box-descent condition $\sum_{i=1}^n d_i \odot \breve{g}_i(x_0) \prec \breve{0}$ is described as $\{d \in \mathbf{R}^n : \underline{g}(x_0)^T d < 0, \; \overline{g}(x_0)^T d < 0\}$. Whenever $d$ has mixed component signs, $\underline{g}(x_0)^T d < 0$ and $\overline{g}(x_0)^T d < 0$ can hold without $\sum_i d_i \odot \breve{g}_i(x_0) \prec \breve{0}$ and without $d$ being a descent direction.
  2. **Convex exact line search (lines 474–475)**: For convex $\underline{F}(x^k + \alpha d^k)$ and $\overline{F}(x^k + \alpha d^k)$, the step lengths are written using $\underline{g}(x^k + \alpha d^k)^T d^k = 0$ and $\overline{g}(x^k + \alpha d^k)^T d^k = 0$ instead of $\nabla \underline{F}(x^k + \alpha d^k)^T d^k = 0$ and $\nabla \overline{F}(x^k + \alpha d^k)^T d^k = 0$. The $\underline{g}, \overline{g}$ equations can either have no positive root or select a non-descent point.

* **Compiling counterexamples**:
  * [`Papers.arxiv_1907_09940.erratum3a_lowerUpperGrad_not_descent`](Papers/arxiv_1907_09940/DescentDirection.lean): on $F(x_1, x_2) = [x_1 + 3x_2,\, 3x_1 + x_2 + (x_1 - x_2)^2 + 10]$ at $x_0 = 0$ with $d = (-2, 1)$, $\langle \underline{g}(0), d \rangle = -1 < 0$ and $\langle \overline{g}(0), d \rangle = -3 < 0$, yet $\sum_i d_i \odot \breve{g}_i(0) \not\prec \breve{0}$ and $d$ is not a descent direction.
  * [`Papers.arxiv_1907_09940.erratum3b_lowerUpperGrad_lineSearch_fails`](Papers/arxiv_1907_09940/CriticalPoint.lean): on $F(x_1, x_2) = [x_1^2 + (x_2 - 2)^2,\, (x_1 - 2)^2 + x_2^2 + (x_1 - x_2)^2 + 100]$ at $x_0 = 0$ with $d = (1, 1)$, $\alpha = 1$ uniquely minimizes both endpoints on $(0, \infty)$, yet $\{\alpha > 0 : \langle \overline{g}(\alpha d), d \rangle = 0\} = \emptyset$ and $\{\alpha > 0 : \langle \underline{g}(\alpha d), d \rangle = 0\} = \{2\}$ gives $F(2d) = F(0)$.

* **Amended statements**:
  * [`Papers.arxiv_1907_09940.box_compLt_zero_iff`](Papers/arxiv_1907_09940/DescentDirection.lean): $\sum_i d_i \odot \breve{g}_i(x) \prec \breve{0}$ if and only if $\langle p, d \rangle < 0$ for every box selector $p \in \prod_i \breve{g}_i(x)$.
  * [`Papers.arxiv_1907_09940.convexOn_ray_isMinOn_Ioi_iff_fderiv_eq_zero`](Papers/arxiv_1907_09940/CriticalPoint.lean): for a ray-convex function $f$ differentiable at $x + \alpha d$ ($\alpha > 0$), $\alpha$ minimizes $t \mapsto f(x + t d)$ on $(0, \infty)$ if and only if `fderiv ℝ f (x + α • d) d = 0`.

---

### 4. Example 1 Table 1 Piecewise Evaluation vs. First-Quadrant Branch

* **Source location (`arXiv:1907.09940v1`)**:
  * Section 4, Example 1 and Table 1 (`arxiv-ieee.tex`, lines 487–494, 581–596, and 666).

* **Note**:
  1. **Quadrant 4 domain typo (line 493)**: The fourth piecewise branch of $\breve{F}(x_1, x_2)$ prints the condition $x_1 \ge 0, x_2 \ge 0$ instead of $x_1 \ge 0, x_2 \le 0$ (whereas the corresponding gradient display at line 508 correctly writes $x_1 \ge 0, x_2 \le 0$).
  2. **Table 1 objective evaluation (lines 581–596, 666)**: Iterates $x^1, x^2, x^3, x^4$ in Table 1 all lie in Quadrant 2 ($x_1 < 0, x_2 > 0$). However, the reported values $\breve{F}(x^1), \dots, \breve{F}(x^4)$ in Table 1 (as well as the reported $\overline{d}^1, \overline{d}^2, \overline{d}^3$) are computed from the first-quadrant polynomial branch $F_{\mathrm{Q1}}(x_1, x_2) = [2x_1^2 + 2x_1 x_2 + x_2^2 + x_1 - x_2 \lor 4x_1^2 + 3x_1 x_2 + 2x_2^2 + 2x_1 - 3x_2]$ rather than the piecewise objective $\breve{F}(x)$. While $F_{\mathrm{Q1}}(x^4) \preceq F_{\mathrm{Q1}}(x^3) \preceq F_{\mathrm{Q1}}(x^2) \preceq F_{\mathrm{Q1}}(x^1) \preceq F_{\mathrm{Q1}}(x^0)$ holds, on the true piecewise objective $\breve{F}$ in Quadrant 2 one has $\overline{F}(x^3) < \overline{F}(x^4)$, so $\breve{F}(x^4) \preceq \breve{F}(x^3)$ does not hold. (By contrast, the critical-point check at $x^4 = (-0.71926, 1.25136)$ on lines 668–693 evaluates $\nabla \breve{F}(x^4)$ using the true Quadrant 2 branch and holds verbatim.)

* **Formal verification and counterexample**:
  * [`Papers.arxiv_1907_09940.exampleFunc_eq_q4`](Papers/arxiv_1907_09940/NumericalExample.lean) verifies the fourth-quadrant formula on $x_1 \ge 0, x_2 \le 0$.
  * [`Papers.arxiv_1907_09940.table1_q1_branch_strictly_decreasing`](Papers/arxiv_1907_09940/NumericalExample.lean) verifies the exact Table 1 ordering along the $Q_1$ branch `exampleQ1Branch`.
  * [`Papers.arxiv_1907_09940.erratum4_table1_piecewise_not_le`](Papers/arxiv_1907_09940/NumericalExample.lean) proves `(exampleFunc tabX3).snd < (exampleFunc tabX4).snd` and `¬ (exampleFunc tabX4 ⪯ᵢ exampleFunc tabX3)`.
  * [`Papers.arxiv_1907_09940.exampleFunc_grad_x4`](Papers/arxiv_1907_09940/NumericalExample.lean) and [`Papers.arxiv_1907_09940.exampleFunc_isCriticalPoint_x4`](Papers/arxiv_1907_09940/NumericalExample.lean) verify the Quadrant 2 interval gradient and criticality of $x^4$ for the piecewise function `exampleFunc`.

## Module Overview

| Paper Section (`arXiv:1907.09940v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Reusable Interval Calculus | `PaperLib.Analysis.IntervalCalculus` | `unordered`, `markovSub` (`⊖ₘ`), `compStrictLe` (`⪯ᵢ`), `compLt` (`≺ᵢ`), `HasMarkovDerivAt`, `HasMarkovFDerivAt`, `IsEndpointC1On` |
| Section 2 (*Prerequisites*) | [`Prerequisites.lean`](Papers/arxiv_1907_09940/Prerequisites.lean) | `compStrictGe` (`⪰ᵢ`), `compGt` (`≻ᵢ`), `markovSub_self_and_zero_sub`, `hasMarkovDerivAt_iff_remainder`, `erratum1a_unscaled_remainder_not_diff`, `erratum1a_additive_remainder_fails`, `markovMeanValue_Icc_of_Ioo` |
| Section 3 (*Descent direction over `R^n`*) | [`DescentDirection.lean`](Papers/arxiv_1907_09940/DescentDirection.lean) | `erratum1b_additive_remainder_fails`, `erratum1b_metric_fderiv_fails_endpointC1`, `erratum1b_lineChainRule_strictInclusion`, `segmentMeanValue_of_hasMarkovFDerivAt`, `segmentMeanValue_of_isEndpointDiffOn`, `prop1_compLt_iff_markovSub`, `IsDescentDirection`, `lowerGrad`, `upperGrad`, `isDescentDirection_of_isEndpointC1On`, `isDescentDirection_of_contMarkovDiffOn`, `box_compLt_zero_iff`, `erratum3a_lowerUpperGrad_not_descent` |
| Section 4 (*Critical point & descent sequence*) | [`CriticalPoint.lean`](Papers/arxiv_1907_09940/CriticalPoint.lean) | `IsCriticalPoint`, `isCriticalPoint_iff_forall_zero_mem`, `IsWeakEfficientOn`, `IsLocalWeakEfficient`, `IsLocalWeakEfficient.isCriticalPoint_of_isEndpointC1On`, `erratum2_zero_partial_not_descent`, `erratum2_boundary_zero_not_descent`, `erratum2_partial_only_not_descent`, `boxDescent_isDescentDirection_of_isEndpointC1On`, `remark2Dir`, `remark2Dir_isDescentDirection_of_isEndpointC1On`, `exactLineSearch_compLt_of_convexOn`, `convexOn_ray_isMinOn_Ioi_iff_fderiv_eq_zero`, `erratum3b_lowerUpperGrad_lineSearch_fails`, `descentSequence_compStrictLe_of_convexOn` |
| Section 4, Example 1 & Table 1 | [`NumericalExample.lean`](Papers/arxiv_1907_09940/NumericalExample.lean) | `exampleFunc`, `exampleFunc_eq_q1`..`exampleFunc_eq_q4`, `exampleFunc_isEndpointC1On_ball_q4`, `exampleFunc_grad_one_negOne`, `exampleFunc_not_hasMarkovFDerivAt_one_negOne`, `exampleFunc_descent_one_negOne`, `exampleQ1Branch`, `table1_q1_branch_strictly_decreasing`, `erratum4_table1_piecewise_not_le`, `exampleFunc_grad_x4`, `exampleFunc_isCriticalPoint_x4` |

## Verification

From the package root:

```bash
lake build --no-ansi -q Papers.arxiv_1907_09940.NumericalExample
```
