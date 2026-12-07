# Arestov's Theorems on Bernstein's Inequality (`arXiv:1904.11887v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tamás Erdélyi, *Arestov's theorems on Bernstein's inequality*
(`arXiv:1904.11887v1`, April 26, 2019). Every definition, lemma, theorem, and proof in the
compiled preprint is formalized inside `namespace Papers.arxiv_1904_11887` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or
conditional conjecture hypotheses.

## Formalization Notes

Source: Tamás Erdélyi, *Arestov's theorems on Bernstein's inequality*, `arXiv:1904.11887v1`
(April 26, 2019).

- **Lemma 2.1 (`0 < n` degree bound)**: In `lemma2_1_openDisk`, `lemma2_1_closedDisk`,
  `lemma2_1_ball`, `lemma2_1_closedBall`, `roots_associatedPoly_T_one_mul_derivative_mem_ball`,
  and `roots_associatedPoly_T_one_mul_derivative_mem_closedBall`, the formalization makes explicit
  the positive-degree hypothesis $0 < n$ (implicit in the proof's step $\mathrm{Re}(a S_n'(a) / S_n(a)) > 2n/2 - n = 0$
  over $2n$ zeros). At the degenerate degree $n = 0$, the constant trigonometric polynomial
  $S_0(z) = 1$ has $P_0(z) = 1$ with $2n = 0$ zeros vacuously in $D$ and $\overline{D}$, whereas
  $S_0'(z) \equiv 0$ vanishes outside both disks.

## Source & Attribution

- **Title**: *Arestov's theorems on Bernstein's inequality*
- **Author(s)**: Tamás Erdélyi
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1904.11887 (`arXiv:1904.11887`, version `arXiv:1904.11887v1`); arXiv math.CV (2019)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Carriers**: Complex trigonometric polynomials $\mathcal{T}_n^c$ are represented as the
  $\mathbb{C}$-submodule `trigPolySubmodule n : Submodule ℂ (LaurentPolynomial ℂ)` of complex
  Laurent polynomials with coefficients supported in $[-n, n]$, bridged via `associatedPoly n` to
  Mathlib's `Polynomial ℂ`, `Polynomial.degreeLE ℂ (2 * n)` ($\mathcal{P}_{2n}^c$),
  `Polynomial.mahlerMeasure`, `Real.posLog` ($\log^+$), `Real.circleAverage`, and the unit-circle
  norms `polyCircleLpNorm` and `polyCircleSupNorm`.
- **Standing index and domain conventions**: The multiplicative Mahler-measure inequality
  (`arestov_mahlerMeasure`), unit-circle $L^p$ inequality (`arestov_circleLpNorm`), supremum-norm
  Bernstein inequality (`bernstein_circleSupNorm`), and circle-comparison lemma (`lemma2_2`) hold
  for all $n \in \mathbb{N}$ (including $n = 0$). Statements dividing by $n$ or counting $2n \ge 1$
  zeros (`lemma2_1_openDisk`, `lemma2_1_closedDisk`, `arestov_posLog_integral`, and
  `arestov_log_integral`) include the positive-degree bound $0 < n$, and the real-valued
  logarithmic integral equivalence (`arestov_log_integral_iff`, `arestov_log_integral`) guards
  `Real.log 0 = 0` via `derivative T ≠ 0`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_1904_11887/Basic.lean` | `trigPolySubmodule`, `evalComplex`, punctured-plane analyticity and complex derivative matching `LaurentPolynomial.derivative`, and `associatedPoly` ($P_{2n}(z) = z^n T_n(z)$). |
| `Papers/arxiv_1904_11887/CircleMeans.lean` | `trigLogMahlerMeasure`, `trigMahlerMeasure` ($\|Q\|_0$), `trigCircleLpNorm` / `polyCircleLpNorm` ($\|Q\|_p$), `trigCircleSupNorm` / `polyCircleSupNorm` ($\|Q\|_\infty$), Jensen's root-product formula, and bridges to `Polynomial ℂ`. |
| `Papers/arxiv_1904_11887/CircleLimits.lean` | Monotonicity $M_0(Q) \le M_p(Q)$ and endpoint limits $\lim_{p \to 0^+} M_p(Q) = M_0(Q)$ and $\lim_{p \to \infty} M_p(Q) = M_\infty(Q)$. |
| `Papers/arxiv_1904_11887/CircleIntegrals.lean` | Circular mean-value formula `(3.1)` for $\log^+$, layer-cake representation `(3.2)` for $u^p$, and unit-circle Fubini swaps. |
| `Papers/arxiv_1904_11887/Lemmas.lean` | Section 2 auxiliary results: Lemma 2.1 (`lemma2_1_openDisk`, `lemma2_1_closedDisk`) and Lemma 2.2 (`lemma2_2`) via Rouché's theorem and exterior polynomial dominance. |
| `Papers/arxiv_1904_11887/Arestov.lean` | Section 3 proofs of Theorem 1.1 (`arestov_mahlerMeasure`, `arestov_log_integral_iff`, `arestov_log_integral`) via Blaschke reflection (`blaschkeReflectedTrigPoly`), Theorem 1.2 (`arestov_posLog_integral`), Theorem 1.3 (`arestov_circleLpNorm`), Bernstein's $L^\infty$ inequality, algebraic-polynomial corollaries, and sharpness / non-vacuity witnesses. |

## Theorem Correspondence (`main.tex` -> Lean)

| Source item (`main.tex`) | Lean declaration(s) (`namespace Papers.arxiv_1904_11887`) |
|:--- |:--- |
| Section 1 (`lines 50–67`): $\mathcal{T}_n^c$, $\mathcal{P}_n^c$, $M_0$, $M_p$, $M_\infty$, Jensen formula, $p \to 0^+$ and $p \to \infty$ limits | `trigPolySubmodule`, `trigMahlerMeasure`, `trigCircleLpNorm`, `trigCircleSupNorm`, `trigMahlerMeasure_eq_leadingCoeff_mul_prod_roots`, `tendsto_trigCircleLpNorm_nhdsGT_zero`, `tendsto_trigCircleLpNorm_atTop` |
| Section 1 (`lines 69–70`, `81–84`): Bernstein's $L^\infty$ inequality and Mahler's inequality on $\mathcal{P}_n^c$ | `bernstein_circleSupNorm`, `mahler_inequality_polynomial`, `arestov_circleLpNorm_polynomial`, `bernstein_circleSupNorm_polynomial` |
| Theorem 1.1 (`lines 93–99`, proved `lines 168–192`) | `arestov_mahlerMeasure`, `arestov_log_integral_iff`, `arestov_log_circleAverage_iff`, `arestov_log_integral`, `arestov_log_circleAverage`, `arestov_mahlerMeasure_eq_of_roots_mem_closedDisk`, `blaschkeReflectedTrigPoly` |
| Theorem 1.2 (`lines 101–105`, proved `lines 194–207`) | `arestov_posLog_integral`, `arestov_posLog_circleAverage`, `circleAverage_log_norm_add_mul_eq_posLog`, `circleAverage_circleAverage_log_norm_add` |
| Theorem 1.3 (`lines 107–111`, proved `lines 209–223`) | `arestov_circleLpNorm`, `arestov_rpow_integral`, `arestov_rpow_circleAverage`, `integral_posLog_div_mul_rpow`, `circleAverage_rpow_eq_integral_circleAverage_posLog` |
| Lemma 2.1 (`lines 117–120`, proved `lines 122–137`) | `lemma2_1_openDisk`, `lemma2_1_closedDisk`, `lemma2_1_ball`, `lemma2_1_closedBall`, `roots_associatedPoly_T_one_mul_derivative_mem_closedBall`, `mul_evalComplex_derivative_div_evalComplex`, `re_one_div_one_sub_gt_half` |
| Lemma 2.2 (`lines 139–145`, proved `lines 147–164`) | `lemma2_2`, `norm_eval_le_of_sphere_le` |
