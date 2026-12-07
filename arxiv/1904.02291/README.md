# Finite-Sample Concentration of the Multinomial in Relative Entropy (`arXiv:1904.02291v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Rohit Agrawal, *Finite-Sample Concentration of the Multinomial in
Relative Entropy*, `arXiv:1904.02291v4` (*IEEE Transactions on Information Theory*, vol. 66,
no. 10, pp. 6297–6302, Oct. 2020, DOI: `10.1109/TIT.2020.2996134`).

## Scope & Overview

Every compiled definition, lemma, proposition, theorem, conjecture statement, conditional
conjecture reduction, and analytical remark in `arXiv:1904.02291v4` is formalized inside
`namespace Papers.arxiv_1904_02291` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers,
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and zero `megatheorem` axioms:

1. **Definitions & Chain Rule (`Papers/arxiv_1904_02291/Defs.lean`)**:
   - Empirical distribution $c_i / n$, empirical Kullback–Leibler divergence $V_{n,k,P}$, and
     discrete likelihood-ratio statistic $2 n V_{n,k,P}$ (Definition I.1).
   - Sample-independent MGF bounds for the binomial KL (Definition II.1) and their equivalence
     with likelihood-ratio MGF bounds on $[0, 1/2)$ (Remark 1).
   - One-sided upper-tail binary KL divergence $D_>(p \Vert q)$ and open conjectures
     `BetterBinaryMGFConjecture` (Conjecture IV.1) and `HalfChiSquaredBinomialConjecture`
     (Conjecture IV.2).
   - Conditional tail simplex $P'$ and the chain-rule decomposition of $V_{n, k+1, P}$
     (Eq. (II.1)).
2. **Binomial KL MGF Bound (`Papers/arxiv_1904_02291/BinomialBound.lean`)**:
   - Polynomial majorants $R_n(q, x)$ and $G_n(p, x) = R_n((1 - x)p, x)$ via log-concavity of
     binomial probabilities.
   - Proof that $G_n(p, x) = G_n(0, x)$ (Lemma II.4) and explicit factorial series
     $G_n(p, x) = \sum_{i=0}^n \frac{n!}{n^i (n-i)!} x^i$ (Lemma II.5).
   - Proof that $f(x) = (1 - x)^{-1}$ is a sample-independent MGF bound for the binomial KL
     (Proposition II.3).
3. **Multinomial Reduction, MGF Bound & Tail Bound (`Papers/arxiv_1904_02291/MultinomialReduction.lean`)**:
   - Induction on alphabet size $k \ge 2$ reducing $\mathbb{E}[\exp(t V_{n,k,P})]$ to
     $f(t/n)^{k-1}$ (Proposition II.2).
   - Unconditional MGF bound $\mathbb{E}[\exp(t V_{n,k,P})] \le (1 - t/n)^{-(k-1)}$ for
     $0 \le t < n$ and $\mathbb{E}[\exp(s \cdot 2n V_{n,k,P})] \le (1 - 2s)^{-(k-1)}$ for
     $0 \le s < 1/2$ (Theorem I.3).
   - Chernoff upper tail bound $\Pr[V_{n,k,P} \ge \varepsilon] \le e^{-n\varepsilon}
     (e \varepsilon n / (k - 1))^{k-1}$ for $\varepsilon > (k - 1)/n$ (Theorem I.2).
4. **Multinomial Wilks' Theorem (`Papers/arxiv_1904_02291/MultinomialWilks.lean`)**:
   - Weak convergence $2 n V_{n,k,P} \xrightarrow{d} \chi^2_{k-1}$ as $n \to \infty$ for $k \ge 2$
     and strictly positive $P$ (Section III), proved via the multivariate CLT, Mahalanobis
     chi-squared pushforward, and uniform third-order Taylor linearization on high-probability
     compacts.
5. **Subexponential $\psi_1$ & Finite-Sample Moment Bounds (`Papers/arxiv_1904_02291/SubexponentialMoments.lean`)**:
   - Equivalence of the $\psi_1$ Orlicz norm with the MGF infimum characterization and $L^m$
     moment growth $\mathbb{E}[|X|^m]^{1/m} \le C m \|X\|_{\psi_1}$ (Lemma III.1).
   - Uniform finite-sample $\psi_1$ bounds $\|2 n V_{n,k,P}\|_{\psi_1} \le 4(k - 1)$ and
     $\|2 n V_{n,k,P} - \mathbb{E}[2 n V_{n,k,P}]\|_{\psi_1} \le 8(k - 1)$, plus uniform
     $m$-th raw and central polynomial moment bounds (Theorem III.2).
6. **Asymptotic Moments & MGFs (`Papers/arxiv_1904_02291/AsymptoticMoments.lean`)**:
   - $L^p$-bounded weak convergence of expectations ($p > 1$ and $p = 2$).
   - Convergence as $n \to \infty$ of all $m$-th raw and central moments and raw and centered MGFs
     on $[0, 1/2)$ of $2 n V_{n,k,P}$ to those of $\chi^2_{k-1}$ (Theorem III.3), together with
     asymptotic variance (Remark 4) and uniform-distribution expectation corollaries (Section IV.B).
7. **Discussion, Counterexample, Conjecture Reduction & Tail Comparisons (`Papers/arxiv_1904_02291/Discussion.lean`)**:
   - Hoeffding-type weaker bound $2^x / (1 - x)$ (Remark 3).
   - Explicit counterexample at $(n, p, x) = (2, 1/2, 1/2)$ showing $\mathbb{E}[\exp(V_{2,2,1/2})]
     = 3/2 > \sqrt{2}$, refuting $f(x) = (1 - x)^{-1/2}$ as a finite-sample bound (Section IV.A).
   - Bracket inequality $(1 - x)^{-1/2} \le 2(1 - x)^{-1/2} - 1 \le (1 - x)^{-1}$ on $[0, 1)$
     (Remark 5).
   - Conditional proof of `BetterBinaryMGFConjecture` (Conjecture IV.1) from
     `HalfChiSquaredBinomialConjecture` (Conjecture IV.2) and its $k$-outcome multinomial MGF
     consequence (Section IV.A).
   - Exact comparison with the method of types bound (Eq. (IV.2), Section IV.C), proof that the
     comparison interval is non-empty whenever $n \ge k \ge 2$, and comparison with the Mardia
     et al. bound (Section IV.C).

## Source Correspondence

| Source Item (`arXiv:1904.02291v4`) | Lean Declaration(s) (`Papers.arxiv_1904_02291.*`) | Module |
| :--- | :--- | :--- |
| Definition I.1 | `empiricalDist`, `empiricalKLDiv`, `likelihoodRatioStat` | `Defs.lean` |
| Theorem I.2 | `measureReal_empiricalKLDiv_ge_le` | `MultinomialReduction.lean` |
| Theorem I.3 | `mgf_empiricalKLDiv_le`, `mgf_likelihoodRatioStat_le` | `MultinomialReduction.lean` |
| Definition II.1 | `binomialSimplex`, `IsSampleIndepBinomialKLMGFBound` | `Defs.lean` |
| Remark 1 (following Definition II.1) | `isSampleIndepBinomialKLMGFBound_iff_likelihoodRatioStat` | `Defs.lean` |
| Proposition II.2 | `mgf_empiricalKLDiv_le_pow_of_isSampleIndepBinomialKLMGFBound` | `MultinomialReduction.lean` |
| Eq. (II.1) | `condTailSimplex`, `empiricalKLDiv_fin_succ_eq` | `Defs.lean` |
| Proposition II.3 | `isSampleIndepBinomialKLMGFBound_inv_one_sub` | `BinomialBound.lean` |
| Remark 3 (following Proposition II.3) | `isSampleIndepBinomialKLMGFBound_two_rpow_div_one_sub` | `Discussion.lean` |
| Lemma II.4 | `rPoly_eq_rPoly_zero`, `gPoly_eq_gPoly_zero` | `BinomialBound.lean` |
| Lemma II.5 | `gPoly_eq_sum_factorial` | `BinomialBound.lean` |
| Lemma III.1 | `psiOrliczNorm_one_eq_sInf_integral_exp_abs_div_le_two`, `exists_rpow_integral_abs_pow_le_mul_psiOrliczNorm_one` | `SubexponentialMoments.lean` |
| Theorem III.2 | `memOrliczPsi_likelihoodRatioStat_and_norm_le`, `exists_integral_pow_likelihoodRatioStat_le`, `integral_likelihoodRatioStat_pow_le`, `integral_sub_likelihoodRatioStat_pow_le` | `SubexponentialMoments.lean`, `AsymptoticMoments.lean` |
| Multinomial Wilks' theorem (Section III) | `tendstoInDistribution_likelihoodRatioStat_chiSquared` | `MultinomialWilks.lean` |
| Theorem III.3 | `tendsto_moments_and_mgf_likelihoodRatioStat`, `chiSquaredMeasure_moments_and_mgf_eq` | `AsymptoticMoments.lean` |
| Remark 4 & Section IV.B | `tendsto_variance_likelihoodRatioStat`, `uniformSimplex`, `tendsto_integral_mul_empiricalKLDiv_uniformSimplex` | `AsymptoticMoments.lean` |
| Counterexample at $(n, p, x) = (2, 1/2, 1/2)$ (Section IV.A) | `mgf_empiricalKLDiv_two_half_one`, `one_div_sqrt_one_sub_half_lt_mgf`, `not_isSampleIndepBinomialKLMGFBound_inv_sqrt` | `Discussion.lean` |
| Conjecture IV.1 | `BetterBinaryMGFConjecture` | `Defs.lean` |
| Remark 5 (following Conjecture IV.1) | `inv_sqrt_le_two_div_sqrt_sub_one`, `two_div_sqrt_sub_one_le_inv_one_sub` | `Discussion.lean` |
| Conjecture IV.2 | `oneSidedBinaryKLDiv`, `HalfChiSquaredBinomialConjecture` | `Defs.lean` |
| Conditional proof of Conjecture IV.1 from Conjecture IV.2 (Section IV.A) | `binaryKLDiv_eq_add_oneSidedBinaryKLDiv`, `exp_mul_binaryKLDiv_eq_add_sub_one`, `mgf_oneSidedBinaryKLDiv_one_sub_eq`, `betterBinaryMGFConjecture_of_halfChiSquaredBinomialConjecture`, `mgf_empiricalKLDiv_le_of_betterBinaryMGFConjecture`, `mgf_empiricalKLDiv_le_of_halfChiSquaredBinomialConjecture` | `Discussion.lean` |
| Method-of-types comparison, Eq. (IV.2) (Section IV.C) | `tailBound_lt_methodOfTypesBound_iff`, `exp_pow_lt_choose_of_le` | `Discussion.lean` |
| Mardia et al. tail comparison (Section IV.C) | `tailBound_lt_mardiaBound_of_lt` | `Discussion.lean` |

## Conditional Hypotheses

- **Explicit conjecture hypotheses (not kernel axioms):** `Papers.arxiv_1904_02291.BetterBinaryMGFConjecture` (Conjecture IV.1) and `Papers.arxiv_1904_02291.HalfChiSquaredBinomialConjecture` (Conjecture IV.2) are defined as `Prop` predicates in `Papers/arxiv_1904_02291/Defs.lean` and passed as explicit hypothesis arguments to `Papers.arxiv_1904_02291.betterBinaryMGFConjecture_of_halfChiSquaredBinomialConjecture`, `Papers.arxiv_1904_02291.mgf_empiricalKLDiv_le_of_betterBinaryMGFConjecture`, and `Papers.arxiv_1904_02291.mgf_empiricalKLDiv_le_of_halfChiSquaredBinomialConjecture`.

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Finite-Sample Concentration of the Multinomial in Relative Entropy*
- **Author(s)**: Rohit Agrawal
- **Copyright**: Copyright © 2019 Rohit Agrawal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1904.02291 (`arXiv:1904.02291v4`); DOI: https://doi.org/10.1109/TIT.2020.2996134; IEEE Trans. Inform. Theory 66(10):6297-6302, 2020
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
