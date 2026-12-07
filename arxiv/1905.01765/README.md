# Cycles of Sums of Integers (`arXiv:1905.01765v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bruno Dular's *Cycles of Sums of Integers* (`arXiv:1905.01765v2`, published in *The Fibonacci Quarterly*, May 2020, vol. 58 no. 2, 126–139; updated on arXiv 2023-04-16).

## Source & Attribution

- **Title**: *Cycles of Sums of Integers*
- **Author(s)**: Bruno Dular
- **Copyright**: Copyright © 2019 Bruno Dular (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1905.01765 (`arXiv:1905.01765v2`); *The Fibonacci Quarterly*, May 2020, vol. 58 no. 2, 126–139
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:1905.01765v2` (source staged in `main.tex`, published in *The Fibonacci Quarterly*, May 2020, vol. 58 no. 2, 126–139; updated 2023-04-16).
- **Coverage**: All definitions, lemmas, propositions, theorems, and corollaries in Sections 1–6 of `main.tex` are formalized inside `namespace Papers.arxiv_1905_01765`, stated over Mathlib's `Fin n → ZMod m`, `Module.End (ZMod m)`, `Function.periodicPts`, `orderOf`, and `Nat.factorization`. Section 7 of `arXiv:1905.01765v2` consists solely of open questions. All results are proved unconditionally under standard Lean axioms (`0` `sorry`, `0` custom axioms).

## Formalization Notes

All numbered statements are formalized verbatim as stated.

## Additional Results

In addition to all 27 numbered statements of `arXiv:1905.01765v2`, the package retains self-contained bonus consequences that appeared in the earlier May 2019 arXiv preprint and were omitted from the revised published version:

- `Papers.arxiv_1905_01765.CycleCharacterization.cor_card_inCycleSet`: cardinality `(inCycleSet p n).ncard = p ^ (n - p ^ r)` for prime `p` and even `n = p ^ r * k` with `r = n.factorization p`, following directly from Theorems 6.4 and 6.6.
- `Papers.arxiv_1905_01765.Properties`: explicit period formulas for `n = 1, 2, 3`, `n = p, 2p`, and `n = p ^ k * (p ^ n ± 1)` (`prop_period_one`, `prop_two_p`, `prop_period_three`, `prop_sum_diff_power_p`).

## Module Structure

| Module | Sections covered | Key declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_1905_01765.Basic` | Sections 1–3 | `T`, `basicTuple`, `leftShift`, `sumComponents`, `modMap`, `HasCycleLength`, `cycleLength`, `inCycleSet`, `period`, `period_eq_cycleLength_basicTuple`, `cycleLength_dvd_period`, `prop_dev`, `Vanishes`, `thm_power_two_vanishes`, `thm_power_two_period`, `thm_power_two_reciprocal`, `lem_I_add_H`, `prop_prime_div_one`, `prop_prime_div_neg_one`, `prop_div`, `thm_multiplicity` |
| `Papers.arxiv_1905_01765.WieferichAndBinomial` | Sections 4–5 | `orderTwo`, `IsWieferichPrime`, `isWieferichPrime_iff_orderTwo_eq`, `orderTwo_pow_succ_eq_or_mul`, `orderTwo_pow_succ_succ_of_mul`, `orderTwo_pow_of_not_wieferich`, `lem_leg_formula`, `filter_not_pow_dvd_choose_prime_pow_zero`, `lem_darij_nat`, `lem_darij_not_dvd`, `lem_darij`, `lem_babbage`, `lem_wolstenholme` |
| `Papers.arxiv_1905_01765.PrimePowerLifting` | Sections 4–5 | `prop_div_order`, `thm_induction_one`, `thm_induction_two`, `thm_induction_three`, `prop_exception_three`, `prop_period_p_sq`, `cor_period_prime_pow_of_not_dvd` |
| `Papers.arxiv_1905_01765.PrimePowers` | Sections 5, 1 | `prop_base_case_one`, `prop_base_case_two`, `prop_base_case_three`, `thm_power_primes`, `thm_main_prod`, `thm_main`, `period_fifteen_four`, `period_forty_five_four` |
| `Papers.arxiv_1905_01765.CycleCharacterization` | Section 6 | `TMatrix`, `det_TMatrix`, `prop_cycles_nodd`, `sigma`, `prop_cycles_neven`, `prop_cycles_2`, `IsREvenTwo`, `thm_Lu`, `sigmaJ`, `IsREvenOdd`, `thm_characterization`, `cor_card_inCycleSet` |
| `Papers.arxiv_1905_01765.Properties` | Additional results | `prop_period_one`, `prop_two_p`, `prop_period_three`, `prop_sum_diff_power_p` |

## Source Correspondence

| Source item (`main.tex`, `arXiv:1905.01765v2`) | Lean declaration(s) in `Papers.arxiv_1905_01765` | Notes |
|:--- |:--- |:--- |
| Definition 1.1 (lines 82–87) | `T`, `basicTuple`, `period_ten_four` | Includes introductory example `P(10, 4) = 4` (lines 89–97) |
| Remark 1.2 (lines 99–101) | `modMap`, `modMap_T`, `modMap_basicTuple`, `modMap_mem_inCycleSet` | Componentwise reduction modulo `d ∣ m` |
| Definition 1.3 (lines 109–120) | `HasCycleLength`, `cycleLength`, `inCycleSet` | Minimal eventual period and `Function.periodicPts (T m n)` |
| Definition 1.4 (lines 126–129) | `period` | Maximum cycle length `P(m, n)` |
| Proposition 1.5 (lines 133–135) | `period_eq_cycleLength_basicTuple`, `cycleLength_dvd_period` | Basic tuple realizes `P(m, n)` |
| Main Theorem (unnumbered, lines 141–143; Theorem 5.11, lines 513–515) | `thm_main`, `thm_main_prod`, `period_fifteen_four`, `period_forty_five_four` | Prime-factorization period formula |
| Proposition 2.1 (lines 152–154) | `prop_dev` | Binomial expansion of `(T m n)^[k] a` |
| Definition 2.2 (lines 165–167) | `Vanishes`, `vanishes_iff_cycleLength_eq_one` | Eventual vanishing characterization |
| Theorem 2.3 (lines 170–172) | `thm_power_two_vanishes`, `thm_power_two_period`, `thm_power_two_reciprocal` | Vanishing over `2^n` and `2^l` plus converse |
| Lemma 2.4 (lines 187–189) | `leftShift`, `T_eq_id_add_leftShift`, `lem_I_add_H`, `lem_I_add_H_apply` | `(T p n) ^ (p ^ k) = I + H ^ (p ^ k)` |
| Proposition 2.5 (lines 196–202) | `prop_prime_div_one`, `prop_prime_div_neg_one` | Divisibility criteria for `P(p, n)` |
| Proposition 3.1 (lines 219–221) | `prop_div` | `d ∣ m → P(d, n) ∣ P(m, n)` |
| Theorem 3.2 (lines 228–230) | `thm_multiplicity_coprime`, `thm_multiplicity` | LCM multiplicativity for pairwise coprime moduli |
| Definition 4.1 (lines 248–250) | `sumComponents`, `sumComponents_iterate_T` | Component sum modulo `m` |
| Definition 4.2 (lines 252–254) | `orderTwo` | Multiplicative order `orderOf (2 : ZMod m)` |
| Proposition 4.3 (lines 256–258) | `prop_div_order` | `O(m) ∣ P(m, n)` for odd `m > 2` |
| Definition 4.4 (lines 263–265) | `IsWieferichPrime` | `p.Prime ∧ 2 ^ (p - 1) ≡ 1 [MOD p ^ 2]` |
| Lemma 4.5 (lines 270–272) | `isWieferichPrime_iff_orderTwo_eq` | `IsWieferichPrime p ↔ O(p) = O(p^2)` |
| Proposition 4.6 (lines 283–290) | `orderTwo_pow_succ_eq_or_mul`, `orderTwo_pow_succ_succ_of_mul`, `orderTwo_pow_of_not_wieferich` | Prime-power growth of `O(p^k)` |
| Theorem 5.1 (lines 303–310) | `thm_induction_one`, `thm_induction_two`, `thm_induction_three` | Prime-power lifting of `P(p^k, n)` |
| Proposition 5.2 (lines 335–337) | `period_two_three`, `period_two_pow_three`, `prop_exception_three` | `P(2, 3) = 3` and `P(2^k, 3) = 6` (`k > 1`) |
| Proposition 5.3 (lines 358–360) | `prop_period_p_sq` | `P(p^2, n)` and `P(p^3, n)` when `¬ p ∣ n` |
| Corollary 5.4 (lines 367–369) | `cor_period_prime_pow_of_not_dvd` | `P(p^k, n) = p^(k-1) P(p, n)` when `¬ p ∣ n` |
| Lemma 5.5 (lines 382–384) | `lem_leg_formula`, `filter_not_pow_dvd_choose_prime_pow_zero` | Prime-power non-divisibility indices of `choose (p^k) j` (`1 ≤ s ≤ k`) |
| Lemma 5.6 (lines 399–401) | `lem_darij_nat`, `lem_darij_not_dvd`, `ratChoose`, `lem_darij` | Grinberg–Reiner binomial congruence |
| Lemma 5.7 (lines 424–426) | `lem_babbage` | Binomial congruence mod `p^2` |
| Lemma 5.8 (lines 431–433) | `lem_wolstenholme` | Binomial congruence mod `p^3` |
| Proposition 5.9 (lines 442–449) | `prop_base_case_one`, `prop_base_case_two`, `prop_base_case_three` | Reduction to `n' = n / p^k` and base cases for `P(p^2, n)` and `P(p^3, n)` |
| Theorem 5.10 (lines 496–498) | `thm_power_primes` | `P(p^k, n) = p^(k-1) P(p, n)` for all `n > 0` |
| Theorem 5.11 (lines 513–515) | `thm_main`, `thm_main_prod` | Main prime-factorization period formula |
| Section 6 remarks (lines 526–534) | `inCycleSet_pow_two`, `TMatrix`, `toLin'_TMatrix`, `toMatrix_T`, `det_TMatrix` | Matrix representation of `T` and its determinant |
| Proposition 6.1 (lines 535–537) | `bijective_T_of_odd`, `prop_cycles_nodd` | `inCycleSet m n = Set.univ` for odd `m > 2, n > 0` |
| Proposition 6.2 (lines 544–546) | `sigma`, `preimageEquiv_of_even`, `ncard_preimage_of_even`, `prop_cycles_neven` | Alternating-sum characterization for even `n` coprime to odd `m` |
| Proposition 6.3 (lines 574–576) | `range_T_two`, `ncard_preimage_T_two`, `mem_inCycleSet_two_of_odd`, `prop_cycles_2` | Image, preimage count, and odd-`n` cycles over `ZMod 2` |
| Theorem 6.4 (lines 583–585) | `rEvenIndex`, `IsREvenTwo`, `isREvenTwo_zero_iff`, `thm_Lu` | Ludington–Young `r`-even characterization over `ZMod 2` |
| Definition 6.5 & Theorem 6.6 (lines 589–595) | `sigmaJ`, `IsREvenOdd`, `thm_characterization` | Odd-prime `r`-even characterization over `ZMod p` |

## Building & Checking

```bash
lake build Papers.arxiv_1905_01765.Basic \
  Papers.arxiv_1905_01765.WieferichAndBinomial \
  Papers.arxiv_1905_01765.PrimePowerLifting \
  Papers.arxiv_1905_01765.PrimePowers \
  Papers.arxiv_1905_01765.CycleCharacterization \
  Papers.arxiv_1905_01765.Properties
```
