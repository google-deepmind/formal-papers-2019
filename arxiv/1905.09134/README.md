# Formalization of `arxiv-1905.09134`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Paper**: Brandon Hanson & Giorgis Petridis, *Refined Estimates Concerning Sumsets Contained in the Roots of Unity*, Proc. London Math. Soc. (3) **121** (2020), 287–292 (`arXiv:1905.09134v3`, DOI: `10.1112/plms.12322`).

All theorems, corollaries, and open conjectures in the paper are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero custom axioms. In particular, Corollary 1.4 (Shakan) is proved unconditionally by combining a Stepanov–Weil character-sum window (`QuadraticResidueWindow.lean`) with an Erdős–Rankin–Brun–Titchmarsh shifted-prime divisor density estimate (`ShiftedPrimeDivisors.lean`).

## Source & Attribution

- **Title**: *Refined Estimates Concerning Sumsets Contained in the Roots of Unity*
- **Author(s)**: Brandon Hanson, Giorgis Petridis
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1905.09134 (`arXiv:1905.09134v3`); DOI: https://doi.org/10.1112/plms.12322; Proc. Lond. Math. Soc.(3) 121(2), 287-292, 2020
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

### Paper-Specific Modules (`Papers/arxiv_1905_09134/`)

| Module | Lines | Scope |
|:--- | ---: |:--- |
| [`ComplexRoots.lean`](Papers/arxiv_1905_09134/ComplexRoots.lean) | 310 | Theorem 1.1 (no nontrivial $Z_d = A + B$ over $\mathbb{C}$ for $d > 4$), $d = 4$ explicit witness, and full $1 \le d$ characterization (`Papers.arxiv_1905_09134.Complex.exists_sumset_eq_rootsOfUnity_iff`) |
| [`StepanovSumset.lean`](Papers/arxiv_1905_09134/StepanovSumset.lean) | 551 | Theorem 1.2 (Section 2): Stepanov auxiliary polynomial proof of $\lvert A\rvert \lvert B\rvert \le d + \lvert B \cap (-A)\rvert$ for $A + B \subseteq Z_d \cup \{0\}$ over $\mathbb{F}_p$ |
| [`PaleyAndDifferenceCorollaries.lean`](Papers/arxiv_1905_09134/PaleyAndDifferenceCorollaries.lean) | 826 | Corollary 1.3, zero-included nonzero-sum uniqueness, Corollary 1.5 (Paley clique bound $\omega(G_p) \le \frac{\sqrt{2p - 1} + 1}{2} \le \sqrt{p/2} + 1$), and Corollary 1.6 (restricted difference set $A \dotdiv A = Z_d$, $2p = n^2 + 1$, almost-all-primes obstruction) |
| [`QuadraticResidueWindow.lean`](Papers/arxiv_1905_09134/QuadraticResidueWindow.lean) | 879 | Unconditional Stepanov–Weil character-sum bound, quadratic-character pattern-counting bound, and Sárközy–Stepanov size window $\sqrt{p}/(\log p)^3 \le \lvert A\rvert, \lvert B\rvert \le \sqrt{p}(\log p)^3$ |
| [`ShiftedPrimeDivisors.lean`](Papers/arxiv_1905_09134/ShiftedPrimeDivisors.lean) | 1,493 | Definitions of $\tau(n; y, z)$, $H(x, y, z)$, $P(x, y, z)$ and unconditional proof of $P(x, \sqrt{x}/(\log x)^A, \sqrt{x}) = o(\pi(\lfloor x \rfloor_+))$ (and constant-factor $P(x, \sqrt{x}/c, \sqrt{x}) = o(\pi(\lfloor x \rfloor_+))$) |
| [`ShakanAlmostAllPrimes.lean`](Papers/arxiv_1905_09134/ShakanAlmostAllPrimes.lean) | 561 | Corollary 1.4 (Shakan): unconditional proof that the number of primes $p \le x$ admitting a nontrivial sumset decomposition of $R(\mathbb{F}_p)$ (equivalently $Z_{(p - 1)/2}$ for odd $p$) is $o(\pi(\lfloor x \rfloor_+))$ |

### Supporting `PaperLib` Prerequisites

| Module | Lines | Scope |
|:--- | ---: |:--- |
| [`PaperLib/NumberTheory/MulChar/BilinearSum.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/MulChar/BilinearSum.lean) | 750 | `MulChar.bilinearSum`, Vinogradov's inequality over finite fields (`MulChar.norm_bilinearSum_le_sqrt_card_mul`), proper roots-of-unity sumset bound, and canonical open `MulChar.BilinearSumNontrivialConjecture` |
| [`PaperLib/NumberTheory/LegendreSymbol/SarkozyConjecture.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/LegendreSymbol/SarkozyConjecture.lean) | 908 | `FiniteField.rootsOfUnityFinset`, `FiniteField.nonzeroSquaresFinset`, `FiniteField.HasNontrivialSumsetDecomp`, full-unit-group decomposition for $p \ge 5$, and canonical open `FiniteField.SarkozyConjectureAt` / `FiniteField.SarkozyConjecture` |

## Source Correspondence Table

| Source Item (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Abstract (`main.tex:130`) | `Papers.arxiv_1905_09134.ZMod.cliqueNum_paleyGraph_le_sqrt_div_two_add_one`, `Papers.arxiv_1905_09134.ZMod.card_mul_card_eq_and_injOn_add_of_add_eq_nonzeroSquares`, `Papers.arxiv_1905_09134.ZMod.card_mul_card_eq_and_injOn_add_of_add_eq_rootsOfUnity` |
| Theorem 1.1 & complex sharpness remark (`main.tex:150–159`) | `Papers.arxiv_1905_09134.Complex.not_sumset_eq_rootsOfUnity_of_four_lt`, `Papers.arxiv_1905_09134.Complex.not_finset_sumset_eq_rootsOfUnity_of_four_lt`, `Papers.arxiv_1905_09134.Complex.exists_sumset_eq_rootsOfUnity_four`, `Papers.arxiv_1905_09134.Complex.exists_sumset_eq_rootsOfUnity_iff` |
| Full-unit-group decomposition remark (`main.tex:161–163`) | `FiniteField.add_Icc_eq_rootsOfUnityFinset_pred`, `FiniteField.hasNontrivialSumsetDecomp_rootsOfUnityFinset_pred_of_five_le` |
| Vinogradov Theorem & sumset implication (`main.tex:164–171`, `184`) | `MulChar.bilinearSum`, `MulChar.norm_bilinearSum_le_sqrt_card_mul`, `MulChar.norm_bilinearSum_zmod_le_sqrt`, `MulChar.card_mul_card_le_card_of_add_pow_eq_one`, `MulChar.card_mul_card_le_of_add_pow_eq_one_zmod` |
| Bilinear Character Sum Conjecture (`main.tex:174–178`) | `MulChar.BilinearSumNontrivialConjecture`, `MulChar.bilinearSumNontrivial_of_half_le` |
| Theorem 1.2 & Section 2 (`main.tex:188–191`, `239–265`) | `Papers.arxiv_1905_09134.ZMod.card_mul_card_le_add_card_inter_neg`, `Papers.arxiv_1905_09134.ZMod.card_mul_card_le_add_card_inter_neg_of_add_subset`, `Papers.arxiv_1905_09134.ZMod.card_mul_card_le_of_add_pow_eq_one` |
| Sárközy's Conjecture (`main.tex:194–196`) | `FiniteField.SarkozyConjectureAt`, `FiniteField.SarkozyConjecture` |
| Corollary 1.3 (`main.tex:198–202`) | `Papers.arxiv_1905_09134.ZMod.card_mul_card_eq_and_injOn_add_of_add_eq_rootsOfUnity`, `Papers.arxiv_1905_09134.ZMod.not_add_eq_rootsOfUnity_of_prime`, `Papers.arxiv_1905_09134.ZMod.not_hasNontrivialSumsetDecomp_rootsOfUnity_of_prime`, `Papers.arxiv_1905_09134.ZMod.sarkozyConjectureAt_of_prime_half` |
| Corollary 1.4 [Shakan] (`main.tex:206–221`) | `Papers.arxiv_1905_09134.Nat.sarkozyBadPrimeCount_eq_card_odd_rootsOfUnity`, `Papers.arxiv_1905_09134.Nat.sarkozyBadPrimeCount_isLittleO_primeCounting`, `Papers.arxiv_1905_09134.Nat.sarkozyOddBadPrimeCount_isLittleO_primeCounting`, `Papers.arxiv_1905_09134.Nat.tendsto_sarkozyBadPrimeCount_div_primeCounting_zero` |
| Zero-included sumset uniqueness remark (`main.tex:223`) | `Papers.arxiv_1905_09134.ZMod.card_mul_card_eq_and_injOn_add_ne_zero_of_add_eq_rootsOfUnity_insert_zero` |
| Corollary 1.5 [Paley graph clique bound] (`main.tex:225–227`) | `Papers.arxiv_1905_09134.ZMod.card_mul_pred_le_of_sub_subset_rootsOfUnity_union_zero`, `Papers.arxiv_1905_09134.ZMod.card_clique_paleyGraph_le`, `Papers.arxiv_1905_09134.ZMod.cliqueNum_paleyGraph_le` |
| Corollary 1.6 [Restricted difference set $A \dotdiv A = Z_d$] (`main.tex:231–235`) | `Papers.arxiv_1905_09134.Finset.offDiagSub`, `Papers.arxiv_1905_09134.ZMod.card_mul_pred_eq_and_injOn_offDiagSub_of_eq_rootsOfUnity`, `Papers.arxiv_1905_09134.ZMod.exists_odd_sq_add_one_eq_two_mul_of_offDiagSub_eq_half`, `Papers.arxiv_1905_09134.ZMod.HasRestrictedDiffDecompHalf`, `Papers.arxiv_1905_09134.ZMod.offDiagSub_half_badPrimes_isLittleO_primeCounting` |

## Formalization Notes

None.
