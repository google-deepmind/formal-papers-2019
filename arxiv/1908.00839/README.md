# Large Finite Products of Small Fractions (`arXiv:1908.00839v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Arnaldo Mandel, *Large finite products of small fractions*
(`arXiv:1908.00839v2`, submitted 2019-08-02, revised 2019-08-11).

## Formalization Notes

All references below are to the compiled text of `products.tex`
(before `\end{document}`) in Arnaldo Mandel, *Large finite products of small fractions*
(`arXiv:1908.00839v2`, submitted 2019-08-02, revised 2019-08-11), following the shared
theorem/lemma/proposition counter of `products.tex`.

### 1. Proposition 1 (`products.tex` lines 218–228)

- **Source statement**: Clause (2) states that either "`h(x)` is the identity function" or there
  exist reals `\alpha, \lambda > 0` and integer `k \ge 3` such that
  `h(x) = \alpha(x - \lambda x^k) + O(x^{k+1})`.
- **Note**: Clause (1) (`h(0) = h''(0) = 0`, `h'(0) > 0`, and `h''(x) \le 0` for positive
  `x` close to `0`) is scale-invariant under multiplication by any `\alpha > 0`, so it holds for
  every linear function `h(x) = \alpha x` with `\alpha > 0` (and any function agreeing with
  `\alpha x` on a neighborhood of `0`), not only `h(x) = x`.
- **Lean counterexample & amended theorem**:
  - Counterexample: `Papers.arxiv_1908_00839.prop1_literal_counterexample` in
    [Basic.lean](Papers/arxiv_1908_00839/Basic.lean) shows that `h(x) = 2x` satisfies
    `IsSFunction h`, is not `id`, and admits no expansion
    `\alpha(x - \lambda x^k) + O(x^{k+1})` with `\alpha, \lambda > 0` and `k \ge 3`.
  - Repaired equivalence: `Papers.arxiv_1908_00839.prop1_sFunction_iff_repaired` in
    [Basic.lean](Papers/arxiv_1908_00839/Basic.lean) replaces `h = id` with
    `∃ α > 0, h =ᶠ[𝓝 0] fun x ↦ α * x`.

### 2. Lemma 7 (`products.tex` lines 401–441) and Proof of Theorem 2 (`products.tex` lines 444–449)

- **Source statement**: Lemma 7 states that under the compatibility condition (`\varepsilon \le cd`,
  and `cd > 1` if `\varepsilon = cd`), for all relevant `j` and sufficiently large `n`,
  `H((cj+a)/n) / H((cj+b)/n) \ge H((c(j+1)+a)/(n+1)) / H((c(j+1)+b)/(n+1))` (with `b < a`).
  The proof of Theorem 2 on lines 444–449 deduces from Lemma 7 that the sequence `E_n` is
  eventually decreasing.
- **Note**: Lemma 7 does not hold in general under its stated hypotheses, either at the
  boundary `\varepsilon = cd` or under strict compatibility `\varepsilon < cd`. In line 435 of
  `products.tex`, from `\delta(b) > \delta(a)` and `H` decreasing, one gets
  `H(Y + \delta(b)) < H(Y + \delta(a))`, which implies
  `H(Y) / H(Y + \delta(a)) < H(Y) / H(Y + \delta(b))` rather than `>`. Moreover, for
  `h(x) = x(1 - x^2/10)` (`H(x) = 1 - x^2/10`), `a = 2`, `b = 1`, `c = 2`, `d = 1`, and
  `\varepsilon = 3/2 < 2`, even the whole product sequence `E_n` increases from `n = 4k` to
  `n = 4k + 1` for every `k \ge 1`.
- **Lean counterexamples, amended lemma, and independent convergence proof**:
  - Concrete numerical instance (`n = 2, j = 1, \varepsilon = 2`):
    `Papers.arxiv_1908_00839.lemma5_concrete_boundary` in
    [Asymptotics.lean](Papers/arxiv_1908_00839/Asymptotics.lean).
  - Infinitely many violations at boundary compatibility (`\varepsilon = 2 = cd`, `j = n - 1`):
    `Papers.arxiv_1908_00839.lemma5_counterexample_boundary` in
    [Asymptotics.lean](Papers/arxiv_1908_00839/Asymptotics.lean).
  - Infinitely many violations under strict compatibility (`\varepsilon = 3/2 < 2`, `n = 100k`,
    `j = 73k`): `Papers.arxiv_1908_00839.lemma5_counterexample_strict` in
    [Asymptotics.lean](Papers/arxiv_1908_00839/Asymptotics.lean).
  - Non-monotonicity of `E_n` (`E_{4k} < E_{4k+1}` for all `k \ge 1`):
    `Papers.arxiv_1908_00839.prodE_not_eventually_antitone` in
    [Asymptotics.lean](Papers/arxiv_1908_00839/Asymptotics.lean).
  - Repaired monotonicity condition: `Papers.arxiv_1908_00839.lemma5_decrease_repaired` in
    [Asymptotics.lean](Papers/arxiv_1908_00839/Asymptotics.lean) proves the termwise decrease when
    `\varepsilon < cd` and `((cd - x) (log H)'(x))' = (cd - x)(log H)''(x) - (log H)'(x) \le 0`
    on `(0, \varepsilon)`.
  - Independent convergence proof: `Papers.arxiv_1908_00839.prodD_cFunction_tendsto`,
    `limexists_cFunction`, and `asymp_sFunction` in
    [Asymptotics.lean](Papers/arxiv_1908_00839/Asymptotics.lean) prove Theorems 5 and 2 directly
    via logarithmic telescoping and mean-value estimates without Lemma 7 and without
    `IsCompatible`.

### 3. Additional Formalization Notes

- **S/C bridge and derivative closure (`products.tex` lines 332 and 476–477)**:
  - Line 332 states "`h(x)` is an S-function if and only if `h(x)/x` is a C-function", and lines
    476–477 state "the derivative of an S-function is a C-function". Because C-functions are
    required to be nonconstant (Proposition 4, line 322), both statements apply to nonlinear
    S-functions; if `h(x) = \alpha x` near `0`, then `h(x)/x` and `h'(x)` are locally constant at
    `0`. The theorem `Papers.arxiv_1908_00839.id_quotRatio_and_deriv_not_isCFunction` in
    [Basic.lean](Papers/arxiv_1908_00839/Basic.lean) gives a Lean witness on `h = id`
    (`IsSFunction id`, yet `¬ IsCFunction (quotRatio id)` and `¬ IsCFunction (deriv id)`), and
    `IsSFunction.quotRatio_cases`, `IsSFunction.deriv_cases`, `IsSFunction.isCFunction_dslope`,
    `IsSFunction.isCFunction_quotRatio`, and `IsSFunction.deriv_isCFunction` provide the exact
    dichotomy and nonlinear results.
- **Inverse cotangent (`\cot^{(-1)}`) listed as a C-function (`products.tex` line 472)**:
  - Line 472 lists `\cot^{(-1)}` (`\mathrm{arccot}`) among C-functions. Neither standard real
    branch satisfies the C-function conditions at `0`: `x ↦ π / 2 - arctan x` has derivative
    `-1 \ne 0` at `0` (`arccot_pi_div_two_not_isCFunction` in
    [Examples.lean](Papers/arxiv_1908_00839/Examples.lean)), while `x ↦ arctan(x^{-1})` has
    distinct left and right limits `\mp π / 2` at `0` and is not continuous at `0`
    (`arccot_inv_not_isCFunction` in [Examples.lean](Papers/arxiv_1908_00839/Examples.lean)).
- **Leading coefficient `\alpha = h'(0)` in the local expansion of `H` (`products.tex` line 271)**:
  - Line 271 writes `H(x) = 1 - \lambda x^{k-1} + O(x^k)` for `H(x) = h(x)/x`, omitting the
    leading factor `\alpha = h'(0) > 0` present in Propositions 1 and 4
    (`\alpha(1 - \lambda x^{k-1})`). In Theorem 5 (`limexists_cFunction`) and Theorem 2
    (`prodD_sFunction_isEquivalent`), the exact limit is `(H(\varepsilon) / H(0))^{(a-b)/c}`
    (with `H(0) = h'(0)`), matching the unnormalized case when `h'(0) = 1`.

## Source & Attribution

- **Title**: *Large finite products of small fractions*
- **Author(s)**: Arnaldo Mandel
- **Copyright**: Copyright © 2019 Arnaldo Mandel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1908.00839 (`arXiv:1908.00839v2`); arXiv math.CA (2019; submitted 2019-08-02, revised 2019-08-11)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable mathematical definitions, characterizations, asymptotic theorems, propositions,
lemmas, algebraic and differential closure results, named examples, and the section-end exercise
in `products.tex` (before `\end{document}`) are formalized and
proved `sorry`-free under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
using zero `megatheorem` axioms and zero open-conjecture hypotheses.

- The asymptotic convergence results (`limexists_cFunction`, `prodD_cFunction_tendsto`,
  `prodD_sFunction_isEquivalent`, `asymp_sFunction`) evaluate the exact limit
  `(H ε / H 0) ^ ((a - b) / c)` directly via logarithmic telescoping and mean-value bounds
  without requiring the compatibility condition `IsCompatible c d ε`, and therefore without relying
  on Lemma 7.
- See `## Formalization Notes` for documented statement discrepancies in `arXiv:1908.00839v2`
  together with compiling Lean counterexamples and amended statements.
- The two closing open problems (`Problem 1` and `Problem 2`) are non-theorem research prompts
  and lie outside the deductive formalization.

## Module Structure

| Module | Contents | Source lines (`products.tex`) |
|:--- |:--- |:--- |
| [GammaProducts.lean](Papers/arxiv_1908_00839/GammaProducts.lean) | Truncation asymptotics `m(n) ~ εn/(cd)`, Gamma-ratio identity & Proposition 3 | 241–256, 290–304 |
| [Basic.lean](Papers/arxiv_1908_00839/Basic.lean) | `IsSFunction`, `IsCFunction`, Propositions 1 and 4, `IsCompatible`, `truncIdx`, `termCount`, `prodD`/`K`/`E`, `quotRatio` bridge, semiring/semimodule & derivative closure | 218–256, 308–334, 474–477 |
| [Asymptotics.lean](Papers/arxiv_1908_00839/Asymptotics.lean) | Master convergence (`prodD_cFunction_tendsto`), Theorems 2 and 5, Lemma 6, Proposition 8 constant bound, Lemma 7 counterexamples & amended form | 259–268, 338–467 |
| [Examples.lean](Papers/arxiv_1908_00839/Examples.lean) | Motivating sine product (`< π/2` and `≤ π/2`), standard S/C examples, `arccot` witnesses, closure examples, section-end exercise (`e^{-x^k}`), joint non-vacuity checks | 191–197, 275–279, 470–490 |
