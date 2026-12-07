# On the Third Largest Prime Divisor of an Odd Perfect Number (`arXiv:1908.09420`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sean Bibby, Pieter Vyncke, and Joshua Zelinsky, *On the third largest prime divisor of an odd perfect number* (`arXiv:1908.09420v3`, updated 2021-06-26), inside `namespace Papers.arxiv_1908_09420`.

## Source & Attribution

- **Title**: *On the third largest prime divisor of an odd perfect number*
- **Author(s)**: Sean Bibby, Pieter Vyncke, Joshua Zelinsky
- **Copyright**: Copyright © 2019 Sean Bibby, Pieter Vyncke, Joshua Zelinsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1908.09420 (`arXiv:1908.09420v3`, updated 2021-06-26); arXiv math.NT (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

The following notes record minor typographical repairs, standing-convention clarifications, and a strengthening relative to the compiled source `main.tex` (`arXiv:1908.09420v3`, updated 2021-06-26).

### 1. Greatest Common Divisor in Lemma 10 and the Quasisolution Remark (Strengthening to $m \in \{0, 1\}$)

- **Location**: `main.tex`, Section 1, Lemma 10 (lines 204–205) and the subsequent remark (line 216); see also Section 6 (line 864).
- **Printed statement (`arXiv:1908.09420v3`)**: Lemma 10 states that for any $\sigma_{2,2}$ pair $(p, q)$, either $\gcd(p^2 + p + 1, q^2 + q + 1) = 3 \cdot 7^m$ for some non-negative integer $m$, or $\{p, q\} = \{3, 13\}$ with $\gcd = 1$ (Section 6 acknowledges Rajdip Palit for noting the revision from an earlier draft). Line 216 remarks that every quasisolution $(p, q)$ satisfies $\gcd(p^2 + p + 1, q^2 + q + 1) \mid 3 \cdot 7^m$ for some non-negative integer $m$.
- **Note**: The formalization proves the sharper bound $49 \nmid \gcd(p^2 + p + 1, q^2 + q + 1)$ for all quasisolutions, strengthening Lemma 10 and the line 216 remark to $m \in \{0, 1\}$. Both $m = 0$ and $m = 1$ occur: the $\sigma_{2,2}$ pair $(22419767768701, 107419560853453)$ listed on line 111 of `main.tex` realizes $m = 1$ with $\gcd = 21 = 3 \cdot 7^1$, and the quasisolution $(6673, 31971)$ realizes $m = 1$ with $\gcd = 7$.
- **Formalized results** (`Papers/arxiv_1908_09420/SigmaPairs.lean`):
  - `Papers.arxiv_1908_09420.gcd_sq_add_add_one_dvd_twentyOne_of_quasisolution`: every quasisolution satisfies $\gcd(p^2 + p + 1, q^2 + q + 1) \mid 21$.
  - `Papers.arxiv_1908_09420.gcd_sq_add_add_one_of_sigma_two_two`: every $\sigma_{2,2}$ pair $(p, q)$ has $\gcd(p^2 + p + 1, q^2 + q + 1) = 1$ iff $\{p, q\} = \{3, 13\}$, and otherwise equals $3$ or $21$, equaling $21$ iff $p \equiv q \equiv 2 \pmod 7$ (strictly implying Lemma 10 with $m \in \{0, 1\}$).
  - `Papers.arxiv_1908_09420.sigma_two_two_gcd_eq_twentyOne` and `Papers.arxiv_1908_09420.quasisolution_gcd_eq_seven`: concrete $m = 1$ witnesses realizing $\gcd = 21$ and $\gcd = 7$, respectively.

### 2. Typographical Repair in Proposition 32, Item 3 (Exact-Divisor Condition)

- **Location**: `main.tex`, Section 4, Proposition 32, Item 3 (line 716) and its proof (line 725).
- **Printed text**: Item 3 prints "$(N/m) = 1$" (and line 725 prints "$(N/m_0) = 1$"), omitting the first argument of the greatest common divisor "$(m, N/m) = 1$" (cf. Proposition 28, line 664).
- **Note**: The literal equality $N/m = 1$ would force $m = N$, contradicting Item 2 ($m$ has at most two distinct prime factors) and Item 4 ($(bc, m) = 1$). The proof on lines 725–726 clearly uses $(m, N/m) = 1$, i.e., $m$ is an exact divisor of $N$ ($m \parallel N$).
- **Formalization**: `Papers.arxiv_1908_09420.exists_exact_divisor_for_b_sq` (`Papers/arxiv_1908_09420/BcBounds.lean`), encoding Item 3 as `TauCeti.Nat.IsExactDivisor m n`.

### 3. Typographical Repair in Lemma 36, Item 4 ($\sigma_{3,3}$ Pair Breakdown)

- **Location**: `main.tex`, Section 5, Lemma 36 (lines 766–775, Item 4 at line 772).
- **Printed claim**: Item 4 prints "$p \mid (q^2 + 1)$ and $p \mid (q + 1)$" instead of the symmetric condition "$p \mid (q^2 + 1)$ and $q \mid (p + 1)$" referenced on line 781.
- **Note**: With the literal printed Item 4, the $\sigma_{3,3}$ pair $(p, q) = (5, 3)$ (since $3 \mid \sigma(5^3) = 156$ and $5 \mid \sigma(3^3) = 40$) fails Cases 1, 2, 3, and literal Case 4 ($5 \nmid 3 + 1$), while satisfying the symmetric Case 4 ($5 \mid 3^2 + 1$ and $3 \mid 5 + 1$).
- **Formalized counterexample**: `Papers.arxiv_1908_09420.sigma_three_three_literal_case4_counterexample` (`Papers/arxiv_1908_09420/FurtherSigmaPairs.lean`).
- **Formalization**: `Papers.arxiv_1908_09420.isSigmaPair_three_three_cases` (`Papers/arxiv_1908_09420/FurtherSigmaPairs.lean`), with Case 4 repaired to `p ∣ q ^ 2 + 1 ∧ q ∣ p + 1`.

### 4. Existence of the Even Prime $\sigma_{1,2}$ Pair $(7, 2)$

- **Location**: `main.tex`, Section 1, remark after Lemma 4 (line 106).
- **Printed claim**: "Lemma 4 leads to the result that there are no $\sigma_{1,2}$ pairs."
- **Note**: Because the definition of a $\sigma_{m,n}$ pair (lines 58 and 99) allows arbitrary primes $p, q$ (not only odd primes, as used in Section 5 for the $\sigma_{1,1}$ pairs $(2, 3)$ and $(3, 2)$), the even prime $q = 2$ yields the unique $\sigma_{1,2}$ pair $(p, q) = (7, 2)$ ($2 \mid \sigma(7) = 8$ and $7 \mid \sigma(2^2) = 7$). Lemma 4 (lines 103–104) assumes odd integers and rules out all odd-prime $\sigma_{1,2}$ pairs.
- **Formalized classification**: `Papers.arxiv_1908_09420.isSigmaPair_one_two_iff` (`IsSigmaPair 1 2 p q ↔ p = 7 ∧ q = 2`) and `Papers.arxiv_1908_09420.not_isSigmaPair_one_two_of_odd` (`Papers/arxiv_1908_09420/SigmaPairs.lean`).
- **Downstream impact**: None; all odd perfect number applications involve odd primes only.

### 5. Residue Class Modulo $4$ of $\sigma_{2,2}$ Pairs Containing $3$

- **Location**: `main.tex`, Section 1, remark after Lemma 5 (line 135).
- **Printed claim**: "Thus, we immediately have that any $\sigma_{2,2}$ pair must have $p \equiv q \equiv 1$ (mod 4)."
- **Note**: In the quasisolution sequence $t_n$, $3 \mid t_n$ and $t_n \equiv 3 \pmod 4$ precisely when $3 \mid n$. While $t_n$ is composite for all $3 \mid n$ with $n \ge 6$, at $n = 3$ we have $t_3 = 3$, which is prime and pairs with $t_4 = 13$ to give the $\sigma_{2,2}$ pairs $(3, 13)$ and $(13, 3)$ (listed on line 111 of `main.tex`), where $3 \equiv 3 \pmod 4$.
- **Formalized counterexample**: `Papers.arxiv_1908_09420.sigma_two_two_mod_four_counterexample` (`Papers/arxiv_1908_09420/SigmaPairs.lean`), proving `IsSigmaPair 2 2 3 13 ∧ 3 % 4 ≠ 1`.
- **Adjusted formulations**:
  - `Papers.arxiv_1908_09420.isSigmaPair_two_two_mod_four`: every $\sigma_{2,2}$ pair $(p, q)$ with $p \ne 3$ and $q \ne 3$ satisfies $p \equiv q \equiv 1 \pmod 4$.
  - `Papers.arxiv_1908_09420.isSigmaPair_two_two_mod_four_or_three_thirteen`: every $\sigma_{2,2}$ pair $(p, q)$ satisfies $(p, q) = (3, 13)$, $(p, q) = (13, 3)$, or $p \equiv q \equiv 1 \pmod 4$.
- **Downstream impact**: None; all odd perfect number applications involve prime divisors $a, b, c$ larger than $3$ (or verify $p \ne 3, q \ne 3$ directly).

## Scope

This formalization covers all 38 numbered definitions, lemmas, propositions, theorems, corollaries, and the open squarefree conjecture (Conjecture 9) from the compiled source `main.tex` (`arXiv:1908.09420v3`, updated 2021-06-26), building on upstream formalizations of Euler's odd perfect number theorem, Servais's inequality, Acquaah–Konyagin's bound $c < (3N)^{1/3}$, Zelinsky's bounds $b < (2N)^{1/5}$ and $bc < 6^{1/4} N^{1/2}$, and Nielsen's (2015) lower bound on $\omega(N)$ (`main.tex` line 243).

- **Open conjectures and non-theorem remarks**: Conjecture 9 (lines 192–194) is defined as a proposition (`SquarefreeSigmaTwoTwoConjecture : Prop`) without being assumed by any theorem. Informal heuristic questions (lines 197–200, 796) and the computer search remark (line 132: no $\sigma_{2,2}$ pairs below $10^{4000}$) are not formalized as theorems.
- **Formalization notes**: Typographical repairs, standing-convention clarifications, and the sharpening of Lemma 10 are documented in `## Formalization Notes`.

## Axioms

All declarations in `Papers/arxiv_1908_09420/` depend only on Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`) plus a single external `PaperLib` megatheorem:

- **`Nat.nielsenOddPerfectPrimeFactorBound`** (`PaperLib.NumberTheory.ExplicitPrimeAbundancy.NielsenOddPerfect`; kernel axiom `_private.PaperLib.NumberTheory.ExplicitPrimeAbundancy.NielsenOddPerfect.0.Nat.nielsenOddPerfectPrimeFactorBound.megatheoremAx`): Pace P. Nielsen (2015), *Odd perfect numbers, Diophantine equations, and upper bounds*, *Math. Comp.* **84**, no. 295, 2549–2567 (DOI: `10.1090/S0025-5718-2015-02941-X`), asserting $\omega(N) \ge 10$ for every odd perfect number $N$ (cited in `main.tex` line 243). Used via `Nat.ten_le_card_primeFactors_of_odd_perfect` in `EasyAbcBounds.lean`, `AbcBounds.lean`, `ThirdPrimeBounds.lean` (`thirdPrime_sq_sq_one_structure`), and `BcBounds.lean` (`exists_exact_divisor_for_b_sq`). `Defs.lean`, `GeneralBound.lean`, `SigmaPairs.lean`, `FurtherSigmaPairs.lean`, and all other results in `ThirdPrimeBounds.lean` and `BcBounds.lean` rely solely on standard Lean axioms.

## Module Map

| Module | Source Section (`main.tex`, v3) | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_1908_09420/Defs.lean` | Introduction (L58, L71–75, L99, L111–130, L192–194, L237–243) | `odd_perfect_euler_factorization`, `thirdGreatestPrimeFactor`, `nthGreatestPrimeFactor`, `IsSigmaPair`, `IsQuasisolution`, `quasisolutionSeq`, `SquarefreeSigmaTwoTwoConjecture`, exact-divisor and $m$-type helpers, real power converters |
| `Papers/arxiv_1908_09420/GeneralBound.lean` | Introduction (L79–96) | `nthGreatestPrimeFactor_pow_lt_two_mul`, `nthGreatestPrimeFactor_lt_two_mul_rpow`, `thirdGreatestPrimeFactor_lt_two_mul_rpow_one_sixth`, `thirdGreatestPrimeFactor_lt_two_mul_n_rpow_one_sixth` |
| `Papers/arxiv_1908_09420/SigmaPairs.lean` | Introduction (L103–235) | `odd_dvd_add_one_and_dvd_sq_add_add_one`, `isSigmaPair_one_two_iff`, `isQuasisolution_iff_equation`, `isQuasisolution_iff_exists_quasisolutionSeq`, `quasisolutionSeq_bounds`, `not_sq_dvd_sigma_two_two`, `not_pqr_divisibility`, `linked_sigma_two_two_pairs`, `sigma_two_two_gcd_eq_twentyOne`, `quasisolution_gcd_eq_seven`, `gcd_sq_add_add_one_dvd_twentyOne_of_quasisolution`, `gcd_sq_add_add_one_of_sigma_two_two`, `not_sq_dvd_add_one_of_dvd_sigma_pow_four` |
| `Papers/arxiv_1908_09420/FurtherSigmaPairs.lean` | Section 5 (L740–810) | `dvd_add_one_symm_classification`, `isSigmaPair_one_one_iff`, `sigma_three_three_literal_case4_counterexample`, `isSigmaPair_three_three_cases`, `sqAddOneSeq`, `sqAddOneSeq_eq_fib`, `dvd_sq_add_one_symm_iff`, `altPairSeq`, `dvd_sq_add_one_and_dvd_add_one_classification` |
| `Papers/arxiv_1908_09420/EasyAbcBounds.lean` | Section 2 (L246–330, L411–415) | `abc_le_easy_bound_of_cube_sq_mul_le`, `abc_lt_easy_bound`, `abc_lt_of_fourth_pow_dvd`, `abc_lt_sqrt_of_sq_dvd_all`, `abc_lt_sqrt_of_one_sq_sq` |
| `Papers/arxiv_1908_09420/AbcBounds.lean` | Section 2 (L294–295, L334–406, L417–525) | `abc_lt_of_sq_exact_all`, `abc_lt_of_sq_one_sq`, `abc_lt_of_sq_sq_one`, `abc_lt_two_mul_rpow_three_fifths` |
| `Papers/arxiv_1908_09420/ThirdPrimeBounds.lean` | Section 3 (L528–637) | `thirdPrime_lt_rpow_one_seventh_of_fourth_pow_dvd`, `thirdPrime_lt_two_mul_rpow_one_seventh_of_sq_exact_all`, `thirdPrime_lt_two_mul_rpow_one_seventh_of_one_sq_sq`, `thirdPrime_lt_two_mul_rpow_one_seventh_of_sq_one_sq`, `thirdPrime_lt_two_mul_rpow_one_seventh_or_exact`, `thirdPrime_sq_sq_one_structure` |
| `Papers/arxiv_1908_09420/BcBounds.lean` | Section 4 (L641–738) | `bc_le_of_sq_exact_sq_exact`, `bc_le_of_one_exact_sq_exact`, `bc_le_of_fourth_pow_dvd`, `bc_lt_of_not_dvd_sigma`, `bc_lt_four_mul_rpow_four_ninths_or_structure`, `exists_exact_divisor_for_b_sq`, `bc_lt_four_mul_rpow_five_twelfths_or_not_coprime` |
