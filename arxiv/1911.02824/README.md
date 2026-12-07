# Formalization of `arXiv:1911.02824v1` (*An Alternating Proof of Sharp Inequalities Related with Burnside's Formula*)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Formalized source: Necdet Batir, *An alternating proof of sharp inequalities related with Burnside's
formula*, `arXiv:1911.02824v1` (<https://arxiv.org/abs/1911.02824>, `main.tex`).

Throughout `arXiv:1911.02824v1`, $\mathbb{N}$ denotes the positive integers $\{1, 2, 3, \dots\}$
(`main.tex`, line 83: *"Let $n$ be a fixed positive integer"*; line 115: *"If we take $n = 1$ in
(2.2)"*). Below we record two boundary and proof-step discrepancies in the compiled preprint,
together with compiling Lean 4 counterexamples on positive integers $n \ge 1$ and the corresponding
sharp amended statements.

---

### 1. Boundary Equality at $n = 1$ in Theorem 2.1 / Eq. (2.1) and Eq. (2.3)

- **Compiled source location (`arXiv:1911.02824v1`)**: `main.tex`, Abstract (lines 45–48),
  Section 1 (lines 69–72), Section 2, Theorem 2.1 / Eq. (2.1) (lines 76–81), Eq. (2.3)
  (lines 111–114), and lines 140–144.
- **Note**: Theorem 2.1 / Eq. (2.1) states the strict double inequality
  $$\sqrt{2\pi}\left(\frac{n + a_*}{e}\right)^{n + a_*} < n! < \sqrt{2\pi}\left(\frac{n + a^*}{e}\right)^{n + a^*}$$
  for all $n \in \mathbb{N}$, and Eq. (2.3) states $a_1 < a_n < \lim_{k\to\infty} a_k$ for all
  $n \in \mathbb{N}$. However, lines 115–118 and 140 define $a_* = a_1$ via the $n = 1$ instance of
  Eq. (2.2),
  $$1 = 1! = \sqrt{2\pi}\left(\frac{1 + a_1}{e}\right)^{1 + a_1}.$$
  Consequently, at the positive integer $n = 1$, equality holds in the lower bound ($a_1 = a_1$ and
  $\sqrt{2\pi}\left(\frac{1 + a_*}{e}\right)^{1 + a_*} = 1 = 1!$), while strict inequality `<` holds
  for every $n \ge 2$. Note also that $n = 1$ is intended to be included in Theorem 2.1: if the
  domain were restricted to $n \ge 2$, then $a_* = a_1 \approx 0.428844044\dots$ would no longer be
  the best possible lower constant, since $a_2 \approx 0.481901099\dots > a_*$ satisfies the lower
  bound for all $n \ge 2$.
- **Compiling Lean counterexamples**:
  - `Papers.arxiv_1911_02824.burnside_lower_eq_factorial_one`,
    `Papers.arxiv_1911_02824.not_burnside_strict_lower_at_one`, and
    `Papers.arxiv_1911_02824.not_forall_pos_burnside_strict_lower`
    (`Papers/arxiv_1911_02824/SharpInequalities.lean`)
  - `Papers.arxiv_1911_02824.not_burnsideShift_one_lt_self`
    (`Papers/arxiv_1911_02824/BurnsideShift.lean`)
  - `Papers.arxiv_1911_02824.burnsideLowerConst_lt_burnsideShift_two_and_forall_two_le`
    (`Papers/arxiv_1911_02824/SharpInequalities.lean`, showing $a_* < a_2$ while $a_2$ satisfies the
    lower bound for all $n \ge 2$)
- **Sharp repaired Lean theorems**:
  - `Papers.arxiv_1911_02824.burnside_le_factorial_lt_burnside` and
    `Papers.arxiv_1911_02824.burnside_eq_factorial_iff`
    (`Papers/arxiv_1911_02824/SharpInequalities.lean`, proving $\le$ on the left and $<$ on the
    right for all $1 \le n$, with equality on the left iff $n = 1$)
  - `Papers.arxiv_1911_02824.burnside_lt_factorial_lt_burnside`
    (`Papers/arxiv_1911_02824/SharpInequalities.lean`, proving strict $<$ on both sides for all
    $2 \le n$)
  - `Papers.arxiv_1911_02824.burnsideShift_one_le_and_lt_one_half` ($1 \le n$) and
    `Papers.arxiv_1911_02824.burnsideShift_one_lt_and_lt_one_half` ($2 \le n$)
    (`Papers/arxiv_1911_02824/BurnsideShift.lean`)

---

### 2. Shifted Preimage in the Monotonicity Step for $(a_n)$

- **Compiled source location (`arXiv:1911.02824v1`)**: `main.tex`,
  Section 2, proof of Theorem 2.1, lines 83–86 and 103–110.
- **Note**: For a fixed positive integer $n$, line 85 defines
  $$f(x) := \sqrt{2\pi}\left(\frac{x + n}{e}\right)^{x + n}$$
  so that Eq. (2.2) reads $f(a_n) = n!$. Line 109 then writes
  $$a_{n+1} = f^{-1}((n + 1)!) > f^{-1}(n!) = a_n$$
  to conclude that $(a_n)$ is strictly increasing. Because the definition of $f = f_n$ shifts its
  argument by $n$, the equation defining $a_{n+1}$ is $f_{n+1}(a_{n+1}) = (n + 1)!$, which in terms
  of $f_n$ is $f_n(1 + a_{n+1}) = (n + 1)!$ rather than $f_n(a_{n+1}) = (n + 1)!$; indeed, for every
  $n \ge 1$, $a_{n+1} < \frac{1}{2} < 1 + a_{n+1}$ implies $f_n(a_{n+1}) < f_n(1/2) < (n + 1)!$, and
  $f_n^{-1}((n + 1)!) > f_n^{-1}(n!)$ reduces only to $1 + a_{n+1} > a_n$. The claimed conclusion
  $a_n < a_{n+1}$ for all $n \ge 1$ nevertheless holds unconditionally and is established via strict
  convexity of $t \mapsto t\log t - t$ (yielding strictly increasing unit steps
  $t \mapsto \log g(t + 1) - \log g(t)$ for $g(t) = \sqrt{2\pi}(t / e)^t$) together with strict
  concavity of $\log$ (giving the midpoint step bound
  $\log g(n + \tfrac{3}{2}) - \log g(n + \tfrac{1}{2}) < \log(n + 1)$).
- **Compiling Lean counterexamples**:
  - `Papers.arxiv_1911_02824.burnsideFun_burnsideShift_succ_lt_factorial_succ` and
    `Papers.arxiv_1911_02824.burnsideFun_burnsideShift_succ_ne_factorial_succ`
    (`Papers/arxiv_1911_02824/BurnsideShift.lean`, proving $f_n(a_{n+1}) < (n + 1)!$ and hence
    $f_n(a_{n+1}) \ne (n + 1)!$ for every $1 \le n$)
- **Sharp repaired Lean theorems**:
  - `Papers.arxiv_1911_02824.burnsideFun_one_add_burnsideShift_succ`
    (`Papers/arxiv_1911_02824/BurnsideShift.lean`, proving $f_n(1 + a_{n+1}) = (n + 1)!$)
  - `Papers.arxiv_1911_02824.burnsideShift_lt_succ` and
    `Papers.arxiv_1911_02824.strictMonoOn_burnsideShift`
    (`Papers/arxiv_1911_02824/BurnsideShift.lean`, proving $a_n < a_{n+1}$ unconditionally for
    every $1 \le n$)

## Source & Attribution

- **Title**: *An alternating proof of sharp inequalities related with Burnside's formula*
- **Author**: Necdet Batir (Department of Mathematics, Nevşehir HBV University, Nevşehir, Turkey)
- **Source**: [`https://arxiv.org/abs/1911.02824`](https://arxiv.org/abs/1911.02824) (`arXiv:1911.02824v1`, submitted 2019-11-07)
- **Copyright / Public-Domain Dedication**: Original preprint by Necdet Batir (2019), dedicated to the public domain under the CC0 1.0 Universal Public Domain Dedication.
- **Source Paper License**: CC0 1.0 Universal (`CC0-1.0`) Public Domain Dedication ([`https://creativecommons.org/publicdomain/zero/1.0/`](https://creativecommons.org/publicdomain/zero/1.0/); full text at [`https://creativecommons.org/publicdomain/zero/1.0/legalcode`](https://creativecommons.org/publicdomain/zero/1.0/legalcode)).
- **Disclaimer of Warranties**: Pursuant to Section 4(b) of the CC0 1.0 Universal legal code (`https://creativecommons.org/publicdomain/zero/1.0/legalcode`), the source work is provided "as-is", without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_1911_02824/*.lean`), together with this `README.md`, are an AI-generated formalization adapted from the `arXiv:1911.02824v1` preprint, translating its definitions, asymptotic formulas, inequalities, and proofs into Lean 4. No endorsement by or affiliation with the original author is implied.

## Scope

This directory provides a complete Lean 4 formalization of `arXiv:1911.02824v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Standing natural-number convention**: Following the source paper (`main.tex`, line 83: *"Let $n$ be a fixed positive integer"*), $\mathbb{N}$ in the paper denotes $\{1, 2, 3, \dots\}$ and is modeled via `1 ≤ n` on Lean's `ℕ`. Burnside's upper factorial bound (`Papers.arxiv_1911_02824.factorial_lt_burnside`) is proved for all `n : ℕ` including `n = 0`, reusing Batir's continuous Gamma upper inequality `Real.Gamma_lt_batir` (for all real `x > -1 / 2`) from `PaperLib.Analysis.SpecialFunctions.GammaBatir`.
- **Formalization notes**: Two statement and proof-step discrepancies in `arXiv:1911.02824v1` (boundary equality at $n = 1$ in Theorem 2.1 / Eq. (2.1) and Eq. (2.3), and the shifted preimage $f_n^{-1}((n+1)!) = 1 + a_{n+1}$ on line 109) are documented in `## Formalization Notes` alongside compiling counterexamples and sharp amended theorems.

## Mathematical Summary

Batir (`arXiv:1911.02824v1`) considers an elementary analytic proof of the sharp Burnside-type double factorial inequality

$$\sqrt{2\pi}\left(\frac{n + a_*}{e}\right)^{n + a_*} \le n! < \sqrt{2\pi}\left(\frac{n + a^*}{e}\right)^{n + a^*} \qquad (n \ge 1),$$

with strict left-hand inequality `<` for all $n \ge 2$, equality on the left uniquely at $n = 1$, and best-possible constants $a_* = a_1 = 0.428844044\dots$ and $a^* = \frac{1}{2}$:

1. **Burnside profile and endpoint bracketing** (`BurnsideApprox.lean`): For fixed $n \ge 1$, $f_n(x) = \sqrt{2\pi}\left(\frac{x + n}{e}\right)^{x + n}$ is smooth and strictly increasing on $[0, \infty)$ with derivative $f_n'(x) = f_n(x)\log(x + n) > 0$ on $(0, \infty)$, and brackets $n!$ via $f_n(0) < n! < f_n(1/2)$ (reusing Batir's continuous Gamma upper bound `Real.Gamma_lt_batir` from `PaperLib.Analysis.SpecialFunctions.GammaBatir`, which proves $\Gamma(x + 1) < \sqrt{2\pi}\left(\frac{x + 1/2}{e}\right)^{x + 1/2}$ for all $x > -1/2$ via Legendre's duplication formula and Binet's first integral representation).
2. **Certified 9-digit enclosure of $a_*$** (`DecimalBounds.lean`): Remainder bounds for the hyperbolic-arctangent series of $\log\left(\frac{1 + t}{1 - t}\right)$ enclose $\log(2\pi)$ to within $1.2 \times 10^{-12}$ and certify strict opposite signs of $(x + 1) - (x + 1)\log(x + 1) - \log\sqrt{2\pi}$ at $x = 0.428844044$ and $x = 0.428844045$.
3. **Implicit shift sequence $(a_n)$, strict monotonicity, and limit $\frac{1}{2}$** (`BurnsideShift.lean`): By the Intermediate Value Theorem and strict monotonicity of $f_n$, each $n \ge 1$ determines a unique $a_n \in (0, 1/2)$ with $f_n(a_n) = n!$. Strict convexity of $t \mapsto t\log t - t$ (yielding increasing unit steps of $\log(\mathrm{burnsideProfile}(t))$) together with strict concavity of $\log$ proves $a_n < a_{n+1}$ for every $n \ge 1$, and Stirling's asymptotic formula yields $\lim_{n \to \infty} a_n = \frac{1}{2}$.
4. **Sharp double inequality and optimality** (`SharpInequalities.lean`): Combining $a_1 \le a_n < \frac{1}{2}$ (with $a_1 < a_n$ for $n \ge 2$) and strict monotonicity of $f_n$ establishes the sharp double inequality, the 9-digit enclosure $0.428844044 < a_* < 0.428844045$, and `IsGreatest` / `IsLeast` optimality of $a_*$ and $a^* = \frac{1}{2}$ over all valid constants on $n \ge 1$.

## Module Map

| Module | Lines | Description |
|:--- | ---: |:--- |
| `Papers/arxiv_1911_02824/BurnsideApprox.lean` | 527 | Continuous Burnside profile, order isomorphism on $(1, \infty)$, shifted family $f_n$, logarithmic unit-step monotonicity and midpoint bound, Section 1 Stirling & Burnside asymptotics, and factorial endpoint bounds (reusing `Real.Gamma_lt_batir`) |
| `Papers/arxiv_1911_02824/DecimalBounds.lean` | 383 | Hyperbolic-arctangent logarithm series remainder bound, rational enclosure of $\log(2\pi)$, and certified sign evaluations at $0.428844044$ and $0.428844045$ |
| `Papers/arxiv_1911_02824/BurnsideShift.lean` | 644 | Existence and uniqueness of $a_n \in (0, 1/2)$, strict monotonicity $a_n < a_{n+1}$, inverse-shift identities, $n = 1$ root equations, and Stirling-reduction proof of $\lim_{n \to \infty} a_n = \frac{1}{2}$ |
| `Papers/arxiv_1911_02824/SharpInequalities.lean` | 489 | Optimal constants $a_*$ and $a^* = \frac{1}{2}$, 9-digit enclosure $0.428844044 < a_* < 0.428844045$, boundary analysis at $n = 1$, sharp double inequalities for $n \ge 1$ and $n \ge 2$, `IsGreatest`/`IsLeast` optimality, and specializations at $n = 2, 10$ |

## Source-to-Lean Correspondence

| Source Location (`main.tex`) | Mathematical Content | Lean Declarations |
|:--- |:--- |:--- |
| Section 1, Eq. (1.1) (lines 54–56) | Stirling's asymptotic formula $n! \sim n^n e^{-n}\sqrt{2\pi n}$ | `Papers.arxiv_1911_02824.factorial_isEquivalent_stirling_formula` |
| Section 1 (lines 63–65) | Burnside's asymptotic formula $n! \sim \sqrt{2\pi}\left(\frac{n + 1/2}{e}\right)^{n + 1/2}$ | `Papers.arxiv_1911_02824.tendsto_burnsideFun_one_half_div_factorial`, `Papers.arxiv_1911_02824.factorial_isEquivalent_burnside` |
| Section 2, Theorem 2.1 / Eq. (2.1) (lines 76–81, 140–145) | Sharp double Burnside inequality for $n!$ with $a_* = 0.428844044\dots$ and $a^* = 0.5$ | `Papers.arxiv_1911_02824.burnside_le_factorial_lt_burnside` ($1 \le n$), `Papers.arxiv_1911_02824.burnside_eq_factorial_iff`, `Papers.arxiv_1911_02824.burnside_lt_factorial_lt_burnside` ($2 \le n$), `Papers.arxiv_1911_02824.burnsideLowerConst_mem_Ioo_d9` |
| Section 2, Theorem 2.1 (line 80) | Optimality ("best possible") of $a_*$ and $a^*$ | `Papers.arxiv_1911_02824.isGreatest_burnsideLowerConst`, `Papers.arxiv_1911_02824.isGreatest_nonneg_burnsideLowerConst`, `Papers.arxiv_1911_02824.isLeast_burnsideUpperConst`, `Papers.arxiv_1911_02824.isLeast_nonneg_burnsideUpperConst`, `Papers.arxiv_1911_02824.isLeast_burnsideShift_Ici_one`, `Papers.arxiv_1911_02824.isLUB_burnsideShift_Ici_one` |
| Section 2 (lines 83–87, 99, 103–106) | Shifted Burnside function $f_n(x)$, $f_n'(x) = f_n(x)\log(x + n) > 0$, strict monotonicity, and inverse on $(\sqrt{2\pi}e^{-1}, \infty)$ | `Papers.arxiv_1911_02824.burnsideProfile`, `Papers.arxiv_1911_02824.burnsideFun`, `Papers.arxiv_1911_02824.hasDerivAt_burnsideFun`, `Papers.arxiv_1911_02824.deriv_burnsideFun_pos`, `Papers.arxiv_1911_02824.strictMonoOn_burnsideFun`, `Papers.arxiv_1911_02824.burnsideProfileOrderIso` |
| Section 2 (lines 88–98) | Endpoint bounds $f_n(0) < n! < f_n(1/2)$ and continuous Gamma upper inequality (citing Batir 2008) | `Papers.arxiv_1911_02824.pow_mul_exp_neg_mul_sqrt_two_pi_lt_factorial`, `Real.Gamma_lt_batir` (`PaperLib.Analysis.SpecialFunctions.GammaBatir`), `Papers.arxiv_1911_02824.factorial_lt_burnsideFun_one_half`, `Papers.arxiv_1911_02824.burnsideFun_zero_lt_factorial_and_lt_one_half` |
| Section 2, Eq. (2.2) (lines 99–102) | Unique shift $a_n \in (0, 1/2)$ with $f_n(a_n) = n!$ | `Papers.arxiv_1911_02824.existsUnique_mem_Ioo_burnsideFun_eq_factorial`, `Papers.arxiv_1911_02824.burnsideShift`, `Papers.arxiv_1911_02824.burnsideShift_mem_Ioo`, `Papers.arxiv_1911_02824.burnsideFun_burnsideShift` |
| Section 2, Eq. (2.3) (lines 107–114) | Strict monotonicity of $(a_n)$ and two-sided sequence bounds $a_1 \le a_n < \lim_{k\to\infty} a_k$ ($a_1 < a_n$ for $n \ge 2$) | `Papers.arxiv_1911_02824.burnsideShift_lt_succ`, `Papers.arxiv_1911_02824.strictMonoOn_burnsideShift`, `Papers.arxiv_1911_02824.burnsideShift_one_le_and_lt_one_half`, `Papers.arxiv_1911_02824.burnsideShift_one_lt_and_lt_one_half` |
| Section 2 (lines 115–123) | Defining equation $a_1 + 1 - (a_1 + 1)\log(a_1 + 1) - \log\sqrt{2\pi} = 0$ and decimal enclosure $a_1 = 0.428844044\dots$ | `Papers.arxiv_1911_02824.burnsideShift_one_rpow_eq`, `Papers.arxiv_1911_02824.burnsideShift_one_log_eq`, `Papers.arxiv_1911_02824.burnsideLowerConst_gt_d9`, `Papers.arxiv_1911_02824.burnsideLowerConst_lt_d9` |
| Section 2, Eq. (2.4) (lines 124–139) | Stirling-reduction evaluation of $\lim_{n \to \infty} a_n = \frac{1}{2}$ | `Papers.arxiv_1911_02824.tendsto_burnsideFun_burnsideShift_div_factorial`, `Papers.arxiv_1911_02824.tendsto_stirling_reduced_burnsideShift`, `Papers.arxiv_1911_02824.tendsto_exp_neg_mul_one_add_div_pow_burnsideShift`, `Papers.arxiv_1911_02824.tendsto_rpow_div_sqrt_burnsideShift`, `Papers.arxiv_1911_02824.tendsto_natCast_rpow_burnsideShift_sub_half`, `Papers.arxiv_1911_02824.tendsto_burnsideShift` |
