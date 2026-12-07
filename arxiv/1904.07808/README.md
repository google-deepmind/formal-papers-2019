# An Asymptotic Form of the Generating Function $\prod_{k=1}^\infty (1 + x^k / k)$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Andreas B. G. Blobel
- **Source**: `arXiv:1904.07808v1` (2019-04-15), <https://arxiv.org/abs/1904.07808>
- **Modules**: `Papers.arxiv_1904_07808.*` ([Defs.lean](Papers/arxiv_1904_07808/Defs.lean), [FiniteProducts.lean](Papers/arxiv_1904_07808/FiniteProducts.lean), [AnalyticProduct.lean](Papers/arxiv_1904_07808/AnalyticProduct.lean), [AsymptoticLimit.lean](Papers/arxiv_1904_07808/AsymptoticLimit.lean), [SequenceLimit.lean](Papers/arxiv_1904_07808/SequenceLimit.lean), [TablesAndBounds.lean](Papers/arxiv_1904_07808/TablesAndBounds.lean))
- **Namespace**: `Papers.arxiv_1904_07808`
- **Axioms**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only; zero `sorry`s, zero external axioms, and zero unproved hypotheses.

## Scope

This formalization covers all mathematical definitions, generating-function identities, radial asymptotic limits, sequence-convergence theorems, finite-product recurrences, and certified numerical tables in the compiled manuscript `BlobelAsymptoticGF.tex` (`arXiv:1904.07808v1`).

Building on the radial limit $(1 - x) R(x) \to C$ as $x \to 1^-$, the formalization establishes $r(k) \to C$ as $k \to \infty$ (`Papers.arxiv_1904_07808.tendsto_rSeq_atTop`) via an $\ell^1(\mathbb{N})$ factorization $(1 - x) R(x) = (1 + x) \exp(-x) \exp(\mathrm{polylogTailSum}(x))$ extending continuously to $x = 1$.

## Main Theorems and Module Breakdown

| Source Location (`BlobelAsymptoticGF.tex`) | Mathematical Content | Lean Module & Key Declarations |
| --- | --- | --- |
| Generating functions & partition weights | Formal power series $R$, $Q$, Euler products, $\mathrm{ip}(S)$, $0 < r(k) \le 1$ | [`Defs.lean`](Papers/arxiv_1904_07808/Defs.lean): `RPowerSeries_eq_tprod`, `QPowerSeries_eq_tprod`, `distinctsEquivSubset`, `rSeq_pos`, `rSeq_le_one` |
| Finite products, recurrences, & finite tables | Finite polynomials $Q_n(x)$, $R_n(x)$, degree/sum identities, row recurrences, exact tables ($0 \le n \le 5$, $0 \le k \le 16$) | [`FiniteProducts.lean`](Papers/arxiv_1904_07808/FiniteProducts.lean): `QPoly`, `RPoly`, `qFiniteSeq_recur_of_le`, `rFiniteSeq_recur_of_le`, `sum_qFiniteSeq_eq_two_pow`, `sum_rFiniteSeq_eq_succ`, `table_field_q`, `table_field_r` |
| Mercator/polylog expansion, $\Delta$, & $C$ | Real-analytic $Q(x)$, $R(x)$ on $(-1, 1)$, $\ln R(x) = \sum_{k=1}^\infty \frac{(-1)^{k+1}}{k} \mathrm{Li}_k(x^k)$, $\Delta > 0$, $C = 2 / e^{1 + \Delta}$ | [`AnalyticProduct.lean`](Papers/arxiv_1904_07808/AnalyticProduct.lean): `hasProd_RReal`, `log_RReal_eq_tsum_polylog`, `deltaConst_pos`, `asymptoticC_pos`, `log_asymptoticC`, `tendsto_riemannZeta_nat_re_atTop` |
| Partial-sum zeta formulas & radial limits ($x \to 1^-$) | Ordered limits $\ln C = -\sum_{k=2}^\infty \frac{(-1)^k}{k}\zeta(k)$, $(1 - x) R(x) \to C$, $R(x) \sim C / (1 - x)$ | [`AsymptoticLimit.lean`](Papers/arxiv_1904_07808/AsymptoticLimit.lean): `tendsto_neg_sum_Ico_zeta`, `tendsto_exp_neg_sum_Ico_zeta`, `one_sub_mul_RReal_eq`, `tendsto_log_one_sub_add_log_RReal`, `tendsto_one_sub_mul_RReal`, `tendsto_RReal_div_asymptoticC` |
| Abstract & Conclusion ($r(k) \to C > 0$) | $\ell^1(\mathbb{N})$ factorization, telescoping `rDiffSeq`, convergence $r(k) \to C$, combined main theorems | [`SequenceLimit.lean`](Papers/arxiv_1904_07808/SequenceLimit.lean): `hasSum_limitDiffCoeff`, `limitDiffCoeff_eq_rDiffSeq`, `tendsto_rSeq_atTop`, `asymptotic_generating_function_abstract`, `asymptotic_generating_function_main` |
| $\Delta_m$, $C_m$, zeta & approximant tables, $C = 0.56146\dots$ | Convergence $\Delta_m \to \Delta$, $C_m \to C$, alternating brackets $C_{2j} < C < C_{2j+1}$, $\zeta(10) = \pi^{10}/93555$, certified decimal tables, $C \in (0.56145, 0.56147)$ | [`TablesAndBounds.lean`](Papers/arxiv_1904_07808/TablesAndBounds.lean): `tendsto_deltaApprox`, `tendsto_cApprox`, `cApprox_alternating_lt`, `riemannZeta_ten_re`, `table_field_zeta`, `table_field_C`, `asymptoticC_mem_Ioo` |

## Formalization Notes

- **Eqs. (4a)–(4b) index variable**: In `BlobelAsymptoticGF.tex`, the side conditions for Eqs. (4a) and (4b) print `: r = 0` and `: r ≥ 1` for the index $k = 0$ and $k \ge 1$; the Lean declarations `rSeq_zero` and `rSeq_eq_sum_filter` parameterize by `k : ℕ` directly.
- **Eqs. (10)–(11) conditional convergence**: Because $\sum_{k \ge 2} \frac{(-1)^k}{k} \zeta(k)$ converges conditionally rather than unconditionally (`Summable`), Eqs. (10)–(11) are formalized as ordered partial-sum limits over `Finset.Ico 2 N` (`tendsto_neg_sum_Ico_zeta`, `tendsto_exp_neg_sum_Ico_zeta`).
- **Table 1 ($m = 7$ rounding)**: In Table 1, the printed entry $\Delta_7 \approx 0.2700078$ differs by 1 ULP ($\approx 5.4 \times 10^{-8}$) from the true value in $(0.270007743, 0.270007749)$; `table_field_C` certifies every row of Table 1 within tolerance $10^{-7}$.

## Source & Attribution

- **Title**: *An Asymptotic Form of the Generating Function $\prod_{k=1}^\infty (1 + x^k / k)$*
- **Author / Creator**: Andreas B. G. Blobel
- **Source & Version**: `arXiv:1904.07808v1` (2019-04-15), <https://arxiv.org/abs/1904.07808>
- **Copyright**: Copyright © 2019 Andreas B. G. Blobel (retained under CC BY 4.0)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind under Section 5 of the CC BY 4.0 license (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_1904_07808/` and `README.md` are an AI-generated Lean 4 formalization adapted from the source preprint.
- **Non-Endorsement**: No endorsement by the original author is implied.
