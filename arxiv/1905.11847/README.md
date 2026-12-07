# On Collapsing Prefix Normal Words (`arXiv:1905.11847v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pamela Fleischmann, Mitja Kulczynski, Dirk Nowotka, and Danny Bøgsted
Poulsen, *"On Collapsing Prefix Normal Words"* (`arXiv:1905.11847v2`). All declarations live
inside `namespace Papers.arxiv_1905_11847` over canonical shared binary-word (`List (Fin 2)`)
carriers from `PaperLib` and `Mathlib`, and every theorem is proved **under standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

Four compiled statements in `arXiv:1905.11847v2` (Lemma 4.9, Theorem 4.11, the upper bound of
Theorem 4.13, and the converse direction of Theorem 4.7) are disproved under all standing and local
hypotheses of the paper, and six additional local statements/remarks are disproved as written and
proved in their sharp repaired forms; see `## Formalization Notes` below.

## Source & Attribution

- **Title**: *On Collapsing Prefix Normal Words*
- **Author(s)**: Pamela Fleischmann, Mitja Kulczynski, Dirk Nowotka, Danny Bøgsted Poulsen
- **Copyright**: Copyright © 2019 Pamela Fleischmann, Mitja Kulczynski, Dirk Nowotka, Danny Bøgsted
  Poulsen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1905.11847 (`arXiv:1905.11847v2`); arXiv cs.FL (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source
  preprint. No endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Scope

- **Formalized target**: All sound compiled definitions, examples, remarks, lemmas, propositions,
  theorems, and corollaries across Sections 2, 3, and 4 (`prel.tex`, `least.tex`,
  `recursiveconstr.tex`, and their `\input`ed proof files) up to `\end{document}` in
  `PrefixNormalIndex.tex` of `arXiv:1905.11847v2`, together with compiling disproofs and sharp
  repairs for the ten compiled claims that fail under the paper's standing assumptions. Uncompiled
  orphan TeX drafts in the source archive (`appendix.tex`, `collapsing.tex`) are excluded.
- **Computational table/OEIS remarks**: The prose remark in Section 3 noting OEIS A308465 data and
  an informal parity-asymmetry conjecture from Burcsi et al. is not a formal claim in this paper;
  the counterexample theorems computationally verify `pnQuotientCard 6 = 23`, `npal 7 = 8`,
  `pnQuotientCard 7 = 41`, and the length `1–5` Table 1 bounds.

## Formalization Notes

Ten compiled claims in `arXiv:1905.11847v2` diverge from the paper's standing assumptions as
written. Four key claims (Lemma 4.9, Theorem 4.11, the upper bound of Theorem 4.13, and the
converse direction of Theorem 4.7) are disproved by public `0`-`sorry` standard-Lean-axioms
theorems inside `namespace Papers.arxiv_1905_11847` (see items 5, 6, 7, 9 below), accompanied by
non-degenerate standing-hypothesis witnesses (`Papers.arxiv_1905_11847.example_collapsing_length_four`,
`Papers.arxiv_1905_11847.lowerBandBumped_strict_witness`):

1. **Display equation (`least.tex:46`, `arXiv:1905.11847v2`)**: Prints
   `p_{w^R}(i) = p_w^R(i) - p_w^R(i + 1) - p_{w^R}(i - 1)`; the final sign should be `+`.
   Counterexample (in both `ℕ` and `ℤ`): `Papers.arxiv_1905_11847.not_least_eq46_counterexample`
   (`w = [1, 1]`, `i = 2`: `2 ≠ 1 - 0 - 1 = 0`).
   Repair: `Papers.arxiv_1905_11847.prefOnes_reverse_step`.
2. **Lemma 3.3 (`least.tex:96-107`, `arXiv:1905.11847v2`)**: Writes `v ∈ Pal(n)`
   (should be `Pal(n - 2)`) and `f_w(k) = f_v(k - 1) + 1`, which fails when `v` is not prefix
   normal because `f_v(k - 1)` can exceed `p_v(k - 1)`.
   Counterexample: `Papers.arxiv_1905_11847.not_lempalrec_counterexample` (`w = 10101 ∈ NPal(5)`,
   `v = 010 ∈ Pal(3)`, `k = 2`: `f_w(2) = 1 ≠ 2 = f_v(1) + 1`).
   Repairs: `Papers.arxiv_1905_11847.maxOnes_one_cons_append_one_repaired` (`f_w(k) = p_v(k - 1) + 1`)
   and `Papers.arxiv_1905_11847.maxOnes_one_cons_append_one_of_pn` (when `v ∈ NPal(n - 2)`).
3. **Corollary 4.3 (`recursiveconstr.tex:91-95`, `arXiv:1905.11847v2`)**: Claims
   `f_{w1}(i) = f_w(i)` and `s_{w1}(i) = s_w(i)` for `i ∈ [n]`; suffix factors of `w1` shift right
   by one position, giving `f_{w1}(i) = s_{w1}(i) = f_w(i - 1) + 1` for `1 ≤ i ≤ n + 1`.
   Counterexamples: `Papers.arxiv_1905_11847.not_minrepextpal_counterexample_zero` (`w = 0`, `i = 1`)
   and `Papers.arxiv_1905_11847.not_minrepextpal_counterexample_three` (`w = 101`, `i = 2`).
   Repair (and downstream Lemma 4.12): `Papers.arxiv_1905_11847.minrepextpal_repaired`,
   `Papers.arxiv_1905_11847.not_isLeastRep_cons_one_and_isLeastRep_append_one`.
4. **Remark 5 (`recursiveconstr.tex:128-134`, `arXiv:1905.11847v2`)**: Requires
   `w ≠ 0^n` (for `n ≥ 1`, `0^n` collapses with no smaller word yet `1 0^n ≡ 0^n 1` is not LR).
   Counterexample: `Papers.arxiv_1905_11847.not_extendible_zero_counterexample` (`w = [0]`).
   Repair: `Papers.arxiv_1905_11847.isLeastRep_cons_one_of_not_collapses_lt`. (Similarly, in Lemma
   4.8 at `recursiveconstr.tex:190` and Theorem 4.7 at `recursiveconstr.tex:156`, the minimality
   hypothesis `v ≤ w` is read strictly as `v < w`, since `w ↔ w` always holds.)
5. **Theorem 4.7 — converse (`recursiveconstr.tex:152-165`, `arXiv:1905.11847v2`)**:
   After replacing the vacuous minimality condition `v ≤ w` by `v < w`, the forward direction holds
   (`Papers.arxiv_1905_11847.collapses_imp_conditions`), while the converse direction fails at
   `n = 4`, `w = 0011`, `w' = 0101` (both least representatives with `|w|_1 = |w'|_1 = 2`
   satisfying conditions (1)–(3), yet `f_{1w}(2) = 2 ≠ 1 = f_{1w'}(2)`).
   Disproof: `Papers.arxiv_1905_11847.not_collapstheo_converse_counterexample` (standing-hypothesis
   witness: `Papers.arxiv_1905_11847.example_collapsing_length_four`).
   Repair: `Papers.arxiv_1905_11847.collapses_iff_repaired` (strengthening condition (2) to
   `∀ i ∈ [1, n], f_{1w'}(i) = f_w(i)`).
   Downstream dependents omitted (depend on refuted Theorem 4.7 converse): None — all
   downstream Section 4 results are proved directly or in repaired form.
6. **Lemma 4.9 (`recursiveconstr.tex:208-220`, `arXiv:1905.11847v2`)**: Literally
   prints `f_ŵ(i) = f_ŵ(i) + 1` and `j ∈ [n] \ I` (contradicting mismatching at
   `n - i + 1` whenever `I ≠ ∅`). Even under the intended pair-exclusion reading applied directly to
   `w' = (1 w[1..n-1])^R` (`lowerBandWord w`), bumping asymmetric mismatches can yield a `maxOnes`
   target realized by an LR that collapses with no word equivalent to `w` (`n = 5`, `w = 00111`),
   or a non-monotone target realized by no binary word (`n = 6`, `w = 001011`); moreover, non-LR
   words matching `f_w` need not collapse with `w` (`n = 4`, `w = 0011`, `w_hat = 1100`).
   Disproofs: `Papers.arxiv_1905_11847.not_schlauch2_counterexample_five`,
   `Papers.arxiv_1905_11847.not_schlauch2_counterexample_six`, and
   `Papers.arxiv_1905_11847.not_schlauch2_non_lr_counterexample_four` (standing-hypothesis witness:
   `Papers.arxiv_1905_11847.lowerBandBumped_strict_witness`).
   Valid replacement: `Papers.arxiv_1905_11847.lowerBandBumped_le_of_collapses` (proving the
   pointwise lower bound `f_u(k) ≤ lowerBandBumped w k ≤ f_v(k) ≤ f_w(k)` for every collapsing LR
   `v ↔ w`).
   Downstream dependent omitted (depends on refuted Lemma 4.9): Remark 6
   (`recursiveconstr.tex:226-230`, claim that shifting asymmetric mismatches of `(1 w[1..n-1])^R`
   yields a collapsing word `ŵ`).
7. **Theorem 4.11 (`recursiveconstr.tex:307-311`, `arXiv:1905.11847v2`)**: Claims
   `|[w]_↔| ≤ 2^{⌈p_d(w w[n-1..1]1)/2⌉}` when `w` and `1w` are LRs. Fails at `n = 13`,
   `w = 0001000100011`, where both `w` and `1w` are LRs and `p_d(w w[n-1..1]1) = 6`, giving
   `2^{⌈6/2⌉} = 8 < 9 ≤ |[w]_↔|`.
   Disproof: `Papers.arxiv_1905_11847.not_collapsindex_counterexample`.
   Repair: `Papers.arxiv_1905_11847.collapsindex_lr_repaired` (proving the sharp bound
   `((collapseClass w).filter isLeastRep).card ≤ 2 ^ |D(w)|` on collapsing least representatives).
   Downstream dependents omitted (depend on refuted Theorem 4.11): None — all
   downstream Section 4 results are proved directly or in repaired form.
8. **Remark 7 (`recursiveconstr.tex:338-343`, `arXiv:1905.11847v2`)**: Asserts
   `|Σ^{n+1} / ≡_{n+1}| ≤ 2 |Σ^n / ≡_n| - npal(n)`, overlooking that `1^n ∈ NPal(n)` extends to the
   least representative `1^{n+1}` rather than collapsing with a smaller LR.
   Counterexamples (`n = 1, 2, 3, 4`): `Papers.arxiv_1905_11847.not_palupperbound_counterexamples`.
   Repair: `Papers.arxiv_1905_11847.pnQuotientCard_succ_le_repaired` (`2 |Σ^n / ≡_n| - npal(n) + 1`).
9. **Theorem 4.13 — upper bound (`recursiveconstr.tex:353-359`, `arXiv:1905.11847v2`)**:
   The lower bound `ℓ + npal(n - 1) ≤ |Σ^{n+1} / ≡_{n+1}|` holds for all `n ≥ 1`
   (`Papers.arxiv_1905_11847.pnQuotientCard_add_npal_le_succ`), while the claimed upper bound
   `ℓ + npal(n + 1) + (ℓ - npal(n + 1)) / 2` fails at `n = 6` (`ℓ = 23`, `npal(7) = 8`,
   `|Σ^7 / ≡_7| = 41 > 38.5`).
   Disproof & counterexample: `Papers.arxiv_1905_11847.not_palcol_upper_bound`,
   `Papers.arxiv_1905_11847.not_palcol_upper_counterexample`.
   Repair: `Papers.arxiv_1905_11847.palcol_repaired` (sharp two-sided bound combining `ℓ + npal(n - 1)`
   with `2ℓ - npal(n) + 1`).
   Downstream dependents omitted (depend on refuted Theorem 4.13 upper bound): None —
   all downstream Section 4 results are proved directly or in repaired form.
10. **Lemma 4.15 (`recursiveconstr.tex:378-383`, `arXiv:1905.11847v2`)**: The template
    `1^k 0 1 u 1 0 1^k` omits the single-`0` family `1^k 0 1^k` (`101`, `11011`) and the
    single-`1`-separated family `1^k 0 1 0 1^k` (`10101`).
    Counterexamples: `Papers.arxiv_1905_11847.not_w0w_counterexamples`.
    Repair: `Papers.arxiv_1905_11847.w0w_repaired`.

## Module Map

| Module | Mathematical Content |
| :--- | :--- |
| [`PaperLib/Combinatorics/Words/PrefixNormal.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Words/PrefixNormal.lean) | Paper-independent binary prefix-normal / suffix-normal words, `maxOnes`, `prefOnes`, `suffOnes`, `PrefixNormalEquiv`, canonical `prefixNormalForm` & `suffixNormalForm` |
| [`Papers/arxiv_1905_11847.lean`](Papers/arxiv_1905_11847/) | Public root module re-exporting all five paper modules |
| [`Defs.lean`](Papers/arxiv_1905_11847/Defs.lean) | Parity (`isEvenWord`, `isOddWord`), `pnClass`, `isLeastRep`, `maxOnesSum`, `palWords`, `pnPalWords`, `npal`, `pnQuotientCard`, `revFun`, `overlineSeq`, `collapses`, `collapseClass`, `palDist`, `palPrefLen`, Remark 1, Remark 4 |
| [`LeastRep.lean`](Papers/arxiv_1905_11847/LeastRep.lean) | Prefix/suffix partition identities, Lemma 3.1, Proposition 1, Remark 2, Lemma 3.2, repaired Lemma 3.3, Lemma 3.6, Theorem 3.7 |
| [`Collapsing.lean`](Papers/arxiv_1905_11847/Collapsing.lean) | Opening example (`example_collapsing_length_four`), Remark 3, Proposition 2, Lemma 4.2, Proposition 3, repaired Corollary 4.3, Lemma 4.4, Corollary 4.5, Remark 5, Lemma 4.6, Theorem 4.7 (forward, converse counterexample, repaired biconditional) |
| [`CollapseBand.lean`](Papers/arxiv_1905_11847/CollapseBand.lean) | Lemma 4.8, counterexamples to Lemma 4.9 & valid bumped lower-band bound (`lowerBandBumped_le_of_collapses`, `lowerBandBumped_strict_witness`), `palDist`/`palPrefLen` evaluation witnesses, `n = 13` counterexample & repaired LR bound for Theorem 4.11 |
| [`PalindromesAndIndex.lean`](Papers/arxiv_1905_11847/PalindromesAndIndex.lean) | Section 3 example (`least.tex:130-137`), Lemma 4.12, repaired Remark 7, Theorem 4.13 (lower bound + `n = 6` upper-bound disproof + repair), trivial concatenations, Lemma 4.14, repaired Lemma 4.15, Lemma 4.16 |

## Source-to-Lean Result Index

- **Preliminaries (`prel.tex`)**: `List.maxOnes`, `List.prefOnes`, `List.suffOnes`,
  `List.PrefixNormalEquiv`, `List.IsPrefixNormal`, `List.IsSuffixNormal`, `pnClass`, `isLeastRep`,
  `maxOnesSum`, `remark_sufpref`, `palWords`, `pnPalWords`, `npal`.
- **Properties of Least Representatives (`least.tex`)**: `prefOnes_add_suffOnes`,
  `suffOnes_add_prefOnes`, `prefOnes_eq_maxOnes_sub_of_isSuffixNormal`,
  `suffOnes_eq_maxOnes_sub_of_isPrefixNormal`, `isPrefixNormal_lexGreatest`,
  `isSuffixNormal_lexLeast`, `isLeastRep_iff_isSuffixNormal`, `isLexGreatest_iff_isPrefixNormal`,
  `pnQuotientCard_eq_card_lr`, `card_pnClass_eq_one_iff`, `suffOnes_eq_rev_prefOnes_step`,
  `prefOnes_reverse_step`, `not_least_eq46_counterexample`, `isLeastRep_and_isEvenWord_iff`,
  `mem_pnPalWords_and_head_zero_iff`, `isLeastRep_replicate_one`, `wordLexLe_replicate_one`,
  `suffOnes_ge_of_isLeastRep`, `maxOnes_one_cons_append_one_repaired`,
  `maxOnes_one_cons_append_one_of_pn`, `not_lempalrec_counterexample`, `revFun`, `overlineSeq`,
  `least_example_pal_nonpal`, `suffOnes_eq_revFun_overline_prefOnes`,
  `mem_pnPalWords_iff_maxOnes_eq_revFun_overline`.
- **Recursive Construction & Collapsing (`recursiveconstr.tex`)**: `collapses`, `collapseClass`,
  `example_collapsing_length_four`, `isPrefixNormal_append_zero`, `isLeastRep_cons_zero`,
  `pnQuotientCard_le_succ`, `pnQuotientCard_succ_le_two_pow_add_one`, `maxOnes_cons_zero_of_le`,
  `maxOnes_cons_zero_full`, `maxOnes_cons_one_mem`, `suffOnes_cons_of_le`,
  `suffOnes_cons_zero_full`, `suffOnes_cons_one_full`, `isLeastRep_of_cons`,
  `not_isLeastRep_cons`, `pnQuotientCard_succ_le_two_mul`,
  `prefixNormalEquiv_cons_zero_cons_one_iff`, `isLeastRep_cons_one_iff`, `minrepextpal_repaired`,
  `not_minrepextpal_counterexample_zero`, `not_minrepextpal_counterexample_three`,
  `maxOnes_le_and_maxOnesSum_lt_of_collapses`, `wordLexLe_of_collapses`,
  `lex_lt_of_collapses_general`, `isLeastRep_cons_one_of_not_collapses_lt`,
  `not_extendible_zero_counterexample`, `maxOnes_cons_one_ne_iff_symm`, `collapses_imp_conditions`,
  `not_collapstheo_converse_counterexample`, `collapses_iff_repaired`, `lowerBandWord`, `schlauch1`,
  `asymMismatchSet`, `not_schlauch2_counterexample_five`, `not_schlauch2_counterexample_six`,
  `not_schlauch2_non_lr_counterexample_four`, `lowerBandBumped`, `lowerBandBumped_le_of_collapses`,
  `lowerBandBumped_strict_witness`, `palDist`, `palPrefLen`, `palDist_and_palPrefLen_examples`,
  `not_collapsindex_counterexample`, `collapseBandDiff`, `collapsindex_lr_repaired`,
  `not_isLeastRep_cons_one_and_isLeastRep_append_one`, `not_palupperbound_counterexamples`,
  `pnQuotientCard_succ_le_repaired`, `one_cons_append_one_mem_pnPalWords`,
  `pnQuotientCard_add_npal_le_succ`, `not_palcol_upper_bound`, `not_palcol_upper_counterexample`,
  `palcol_repaired`,
  `trivial_pnPal_concat_examples`, `not_mem_pnPalWords_append_self`, `not_w0w_counterexamples`,
  `w0w_repaired`, `one_cons_append_self_append_one_prefix`.
