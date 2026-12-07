# Algorithmic Counting of Nonequivalent Compact Huffman Codes (`arXiv:1901.11343v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Christian Elsholtz, Clemens Heuberger, and Daniel Krenn,
*"Algorithmic counting of nonequivalent compact Huffman codes"*, `arXiv:1901.11343v4`
(*Applicable Algebra in Engineering, Communication and Computing* **35** (2024), 887–903),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Algorithmic counting of nonequivalent compact Huffman codes*
- **Author(s)**: Christian Elsholtz, Clemens Heuberger, Daniel Krenn
- **Copyright**: Copyright © 2019 Christian Elsholtz, Clemens Heuberger, Daniel Krenn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1901.11343 (`arXiv:1901.11343v4`); DOI: https://doi.org/10.1007/s00200-022-00593-0; Appl. Algebra Engrg. Comm. Comput. (2024) 35:887--903
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All paper-specific declarations reside in `namespace Papers.arxiv_1901_11343` and are exported
by `Papers/arxiv-1901.11343.lean`, building on `Mathlib`, `Cslib`, `CslibFrontier`, and reusable
shared modules in `PaperLib`:

- `PaperLib/InformationTheory/Coding/CompactPrefixFree.lean`: compact (maximal) prefix-free codes
  (`PaperLib.InformationTheory.IsCompactPrefixFree`), integer and real $D$-ary Kraft equality
  theorems (`isCompactPrefixFree_iff_sum_pow_eq`, `isCompactPrefixFree_iff_kraft_eq_one`), leaf-count
  congruence `1 + n (D - 1)`, and constructive $D$-ary Kraft converse
  (`exists_isPrefixFree_of_kraft_nat`, `exists_isCompactPrefixFree_iff_kraft_eq_one_of_two_le_card`).
- `PaperLib/RingTheory/PowerSeries/NewtonInversion.lean`: quadratic-convergence Newton–Raphson
  inversion (`PaperLib.PowerSeries.newtonInv`, `newtonInvPoly`) and truncated formal power series
  division (`divSeriesPoly`), plus von zur Gathen–Gerhard Theorem 9.6 integer inverse coefficient
  and bit-size bounds (`abs_coeff_invOfUnit_le`, `abs_coeff_invOfUnit_lt_two_pow`).
- `Papers/arxiv-1901.11343/Defs.lean`: unit-fraction partition set `UnitFractionPartitionSet`,
  counting sequences `fSeq` (`f_t(r)`) and `gSeq` (`g_t(n) = f_t(1 + n(t - 1))`), compact Huffman
  codes modulo length-multiset equivalence (`NonequivCompactHuffmanCode`), rooted `t`-ary trees
  modulo level-number equivalence (`NonequivCompleteTAryTree`), Even–Lempel proper words
  (`ProperWordSet`), Komlós–Moser–Nemetz bounded degree sequences (`BoundedDegreeSeqSet`), geometric
  exponents `hp` (`[j]_t`) and `sigma` (`σ_j`), and generating function formal power series
  (`huffmanGenSeries`, `huffmanNumSeries`, `huffmanDenSeries`, `geomProdSeries`).
- `Papers/arxiv-1901.11343/Auxiliary.lean`: **Lemma 4.1** (`lem_bound_index_summands`,
  `sigma_closed_form_nat`, `sigma_closed_form_real`, `coeff_huffmanNumPartial_eq_of_lt`,
  `coeff_huffmanDenPartial_eq_of_lt`) and **Lemma 4.2** (`lemma_coefficients_product_geometric`,
  `coeff_geomProdSeries_le_exp`, `exists_bitLength_bound_lemma_4_2`).
- `Papers/arxiv-1901.11343/Combinatorics.lean`: equivalence of all five counting problems from the
  Abstract and Section 1 (`card_nonequivCompactHuffmanCode_eq_fSeq`,
  `card_nonequivCompleteTAryTree_eq_fSeq`, `ncard_properWordSet_eq_fSeq`,
  `ncard_boundedDegreeSeqSet_eq_fSeq`, `five_counting_problems_eq`).
- `Papers/arxiv-1901.11343/GeneratingFunction.lean`: support characterization `fSeq_pos_iff`,
  monotonicity `gSeq_mono`, worked example `fSeq_two_five` (`f_2(5) = 3`), exponential growth and
  bit-length bounds (`exists_rho_lt_two_gSeq_le`, `exists_const_lt_one_gSeq_bitLength`), and the
  Flajolet–Prodinger / Elsholtz–Heuberger–Prodinger generating function identity
  (`huffmanGenSeries_mul_den_eq_num`, `huffmanGenSeries_eq_num_mul_invOfUnit`,
  `gSeq_eq_coeff_divSeriesPoly`).
- `Papers/arxiv-1901.11343/QueryDiv.lean`: constructive arithmetic-query programs in
  `Cslib.FreeM (Cslib.Query.ArithQuery α)` for Newton–Raphson power series inversion and division
  (`newtonInvProg`, `divSeriesProg`, proving von zur Gathen–Gerhard Theorem 9.4:
  `countQueries_divSeriesProg_le` `≤ 4 * m K + 2 ^ K`), and end-to-end instantiations of Algorithm 1
  using `Cslib.Query.fftMul` (`extractCoeffsFFTProg_spec`, `O(N (log N)^2)` queries) and
  `Cslib.Query.Karatsuba.mulFit` (`extractCoeffsKaratsubaProg_spec`, `O(N^{log₂ 3} log N)` integer
  ring queries).
- `Papers/arxiv-1901.11343/Algorithm.lean`: executable integer implementations of Algorithm 1
  (`runAlgorithm1`, `pseudocode.tex`) and Algorithm 2 (`runAlgorithm2`, `code-excerpt.tex`),
  functional correctness (`runAlgorithm1_result_eq`, `runAlgorithm2_result_eq`), initial 12-term
  OEIS verifications for `t = 2, 3, 4` (`gSeq_two_oeis_A002572`, `gSeq_three_oeis_A176485`,
  `gSeq_four_oeis_A176503`), and exact loop/division operation, register, and operand bit-length
  trace invariants (`alg2_trace_bounds`).
- `Papers/arxiv-1901.11343/Complexity.lean`: Section 2 Table 2.1 cost model (`table21RingOps`,
  `table21BitOps` via `Nat.logStar`), **Theorem 1** (`thm_extract_coeff`), Abstract `O(N^{1+ε})`
  ring and `O(N^{2+ε})` bit corollaries (`thm_extract_coeff_rpow_eps`), **Remark 6.1**
  (`rem_cost_comparison`), **Remark 6.2** (`rem_space`), and non-vacuity witness
  (`witness_nonvacuous_ternary`).
