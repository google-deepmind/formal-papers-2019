# Generalized Lyndon Factorizations of Infinite Words (`arXiv:1905.04746v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Amanda Burcroff and Eric Winsor, *Generalized Lyndon Factorizations of Infinite Words* (`arXiv:1905.04746v2`, 2019), establishing existence and uniqueness of nonincreasing factorizations of arbitrary right-infinite words into finite and infinite generalized Lyndon words over arbitrary position-dependent linearly ordered alphabets.

## Source & Attribution

- **Title**: *Generalized Lyndon Factorizations of Infinite Words*
- **Author(s)**: Amanda Burcroff, Eric Winsor
- **Copyright**: Copyright © 2019 Amanda Burcroff, Eric Winsor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1905.04746 (`arXiv:1905.04746v2`); arXiv math.CO (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** None (the open extension conjecture of Section 7, `main.tex:353–355`, is formalized as the universe-polymorphic `Prop` definition `InfiniteWord.BurcroffWinsorConjecture` in `PaperLib.Combinatorics.Words.GeneralizedLyndon`, recalled via `Papers.arxiv_1905_04746.BurcroffWinsorConjecture`, and is not assumed anywhere).

## Scope

- **Compiled source coverage**: Formalizes all compiled mathematical definitions, constructions, lemmas, propositions, theorems, corollaries, concrete examples/witnesses, and the Section 7 open conjecture statement in `main.tex` (Sections 1–7 up to `\end{document}`, excluding the commented-out `\begin{comment}` block at `main.tex:160–167`).
  - Section 1's order isomorphism between the alternating generalized lexicographic order $\le_{\mathrm{alt}}$ on $\mathbb{N}^+$ sequences and $\mathbb{R}$ via simple continued fractions is proved in `ContinuedFraction.lean`.
  - Theorem 6 (, `main.tex:288`) is proved both in the paper's literal aperiodic form (`existsUnique_isNonincreasingGenLyndonFact_of_isAperiodicInf_of_not_hasInfGenLyndonSuffix`) and in the stronger general form (`existsUnique_isNonincreasingGenLyndonFact_of_not_hasInfGenLyndonSuffix`) for every right-infinite word having no infinite generalized Lyndon suffix.
- **Namespace**: Every declaration in `Papers/arxiv_1905_04746/` lives strictly inside `namespace Papers.arxiv_1905_04746`, reusing canonical shared carriers and upstream theorems from `PaperLib.Combinatorics.Words.{GeneralizedLyndon, InfiniteWord, Primitivity}` and `PaperLib.Algebra.ContinuedFractions.Comparison`.

## Formalization Notes

Three minor statement discrepancies and several typographical slips in `main.tex` (`arXiv:1905.04746v2`) were resolved during formalization (each discrepancy is proved false as literally stated by explicit counterexamples under standard Lean axioms, and repaired so every downstream theorem holds unconditionally):

1. **Lemma 6 (, `main.tex:199–200`, `arXiv:1905.04746v2`)**:
   - *Compiled statement*: "If $\ell$ is a finite word that is not generalized Lyndon, then $\ell^\omega$ has finitely many generalized Lyndon prefixes."
   - *Formalization note*: The proof (`main.tex:203`) decomposes $\ell = uv$ with $vu < uv$. When $\ell$ is a proper power of a generalized Lyndon word, $\ell$ itself is not generalized Lyndon, yet $\ell^\omega$ equals the $\omega$-power of that shorter generalized Lyndon root and can have infinitely many generalized Lyndon prefixes.
   - *Disproof & counterexample*: Under `List.altLexOrder` on `Fin 2`, `l = [0, 1, 0, 1] = [0, 1]^2` is not generalized Lyndon (`Papers.arxiv_1905_04746.lemma6_counterexample_not_isGenLyndon`), yet every odd-length prefix `(01)^k 0` of `List.periodicWord [0, 1, 0, 1]` is generalized Lyndon (`Papers.arxiv_1905_04746.lemma6_counterexample_isGenLyndon_prefix`), giving infinitely many generalized Lyndon prefixes (`Papers.arxiv_1905_04746.lemma6_counterexample_infinite_prefixes`). This refutes the literal statement in `Papers.arxiv_1905_04746.lemma6_literal_false`.
   - *Sharp repair*: Assuming $\ell$ is primitive (`Papers.arxiv_1905_04746.finite_genLyndon_prefixes_periodicWord_of_isPrimitive`), or under the exact sharp hypothesis that $\ell$ is not a power of any generalized Lyndon word (`Papers.arxiv_1905_04746.finite_genLyndon_prefixes_periodicWord_of_not_power_of_isGenLyndon`), all downstream applications (Theorem  and Theorem ) hold in full.

2. **Lemma 9 (, `main.tex:272–274`, `arXiv:1905.04746v2`)**:
   - *Compiled statement*: "If $w$ satisfies the hypotheses of Lemma \ref{U}, then $\ell_1 = \cdots = \ell_n = v$."
   - *Formalization note*: The statement omits the length condition $|u| \ge |v|$ from Lemma 8 (, `main.tex:251`), although its own proof (`main.tex:276`) explicitly invokes "by Lemma \ref{U} and our assumption $|u| \ge |v|$". Without $|u| \ge |v|$, interior factors $\ell_i$ need not equal $v$.
   - *Disproof & counterexample*: `Papers.arxiv_1905_04746.factorOverlap_all_eq_counterexample` constructs over `Fin 2` under `List.altLexOrder` the words `l₀ = [0, 1, 0, 1, 0, 0]`, `v = [0, 1, 0, 0]`, `ls = [[0, 1]]`, `l_last = [0, 1]`, and `u = [0]` (with $|u| = 1 < 4 = |v|$). All hypotheses of Lemma 7 hold, yet `[0, 1] ∈ ls` and `[0, 1] ≠ [0, 1, 0, 0]`. This refutes the literal statement in `Papers.arxiv_1905_04746.lemma9_literal_false`.
   - *Sharp repair*: Restoring `v.length ≤ u.length` yields `Papers.arxiv_1905_04746.factorOverlap_all_eq_of_length_le` and `Papers.arxiv_1905_04746.factorOverlap_flatten_eq_wordPow_of_length_le`, supplying the exact hypothesis required in Corollary 2 and Theorem 6.

3. **Section 6 Sharpness Remark (`main.tex:347`, `arXiv:1905.04746v2`)**:
   - *Compiled statement*: "For example, consider $(01)^\omega$ under the alternating order. It has infinitely many Galois prefixes, namely the prefixes of the form $(01)^k 0$ for any $k \in \N$, but $01$ is not Galois."
   - *Formalization note*: Under `List.altLexOrder` on `Fin 2`, `[0, 1]` *is* a finite Galois word (`Papers.arxiv_1905_04746.isGenLyndon_altLexOrder_zero_one`), since `[0, 1] < [1, 0]` at index `0` (ordered standardly). The intended observation is that the periodic infinite word $(01)^\omega$ is not an *infinite* generalized Lyndon word (`Papers.arxiv_1905_04746.periodicWord_zero_one_not_isInfGenLyndon_and_infinite_prefixes`), showing why primitivity cannot be omitted from the Section 6 prefix characterization.

4. **Minor notation & cross-reference slips (`main.tex`, `arXiv:1905.04746v2`)**:
   - `main.tex:269` (proof of Lemma 8 ): writes `$|\ell_q| < n$` twice in place of `$|\ell_q| < |v|$`.
   - `main.tex:302` (proof of Theorem 6 ): writes `u_k w_{j_k + 1} \cdots w_{j_{k+1} - 1} v_{k+1}` and `w_{j_{k+1}}` with `j` instead of `i` (`i_k`, `i_{k+1}`, matching Figure 1 `ly.pdf` and `main.tex:306–307`).
   - `main.tex:312–319` (proof of Theorem 6 ): `w_k` (`main.tex:312`) and `w_1` (`main.tex:318`) stand for `w_{i_k}`; `\ell_{j_k}` (`main.tex:313`) stands for `\ell_{j_{k+1}}`; and the final expression of `main.tex:319` writes `v_k^\alpha v_k` in place of `v_k v_k^\alpha`.
   - `main.tex:351` (Section 7): cites `Theorem \ref{S}` for the unlabelled Section 6 characterization theorem (`main.tex:333`), whereas  is the label of Lemma 9 (`main.tex:272`).

## Modules

- [`Papers/arxiv_1905_04746.lean`](Papers/arxiv_1905_04746/): root export module re-exporting all submodules below.
- [`Defs.lean`](Papers/arxiv_1905_04746/Defs.lean): infinite-word operations (`infCons`, `infDrop`, `infPrepend`), periodicity and primitivity (`IsAperiodicInf`, `IsPrimitiveInf`), prefix compatibility (`PrefixCompat`, `ChainPrefixCompat`, `InfPrefixCompat`), and truncated prefix comparisons (`PrefixLe`, `InfPrefixLe`, `FinPrefixLeInf`) atop the canonical generalized Lyndon and word carriers in `PaperLib.Combinatorics.Words.{GeneralizedLyndon, InfiniteWord, Primitivity}`.
- [`Basic.lean`](Papers/arxiv_1905_04746/Basic.lean): bridge lemmas for `infPrepend`/`infDrop`/`infPrefix`, `List.periodicWord`, `List.GenLexLt`/`GenLexLe`, `InfiniteWord.InfGenLexLt`/`InfGenLexLe`, `List.IsGenLyndon`, `InfiniteWord.IsInfGenLyndon`, and factorization predicates.
- [`ContinuedFraction.lean`](Papers/arxiv_1905_04746/ContinuedFraction.lean): Section 1 order-isomorphism between `InfiniteWord.InfGenLexLe List.altLexOrder` and `GenContFract.infEval` on `ℕ → ℕ+` (and `1 ≤ u i` for `i ≥ 1`), with witness $[1; 2, 1, 2, \dots] < [1; 1, 1, 1, \dots]$.
- [`WordPowers.lean`](Papers/arxiv_1905_04746/WordPowers.lean): proper powers (`IsProperPower`, `IsPowerOf`, `IsProperPowerOf`), primitivity characterization (`isPrimitive_iff_not_isProperPower`), Lyndon–Schützenberger commutation (`commute_iff_exists_common_power`, Lemma 2 ), unique primitive roots (`exists_primitive_root`, `primitive_root_unique`), $\omega$-power equality via commutation (`periodicWord_eq_iff_commute`), and Fine–Wilf first-difference alignment (`exists_first_diff_periodicWord`), built atop `PaperLib.Combinatorics.Words.Primitivity`.
- [`PeriodicOrder.lean`](Papers/arxiv_1905_04746/PeriodicOrder.lean): four-way $\omega$-power comparison equivalence (Lemma 1 , `periodicWord_lt_tfae`, `periodicWord_le_tfae`), generalized Lyndon commutation and $\omega$-power injectivity (Corollary 1 ), truncated fractional-power compatibility (Lemma 3 ), and $\omega$-power vs prepending comparison (Lemma 4 ).
- [`FiniteBasis.lean`](Papers/arxiv_1905_04746/FiniteBasis.lean): existence and uniqueness of finite generalized Lyndon factorizations (`existsUnique_isFinGenLyndonFact`, `finGenLyndonFact`, Theorem 2 ).
- [`FiniteSuffix.lean`](Papers/arxiv_1905_04746/FiniteSuffix.lean): nonexistence of infinite generalized Lyndon suffixes for words admitting infinite factorizations (`not_hasInfGenLyndonSuffix_of_infinite`, Theorem 1 ), characterization of finite factorizations via the first generalized Lyndon suffix (`hasInfGenLyndonSuffix_iff_exists_finite_isNonincreasingGenLyndonFact`, `exists_first_suffix_isNonincreasingGenLyndonFact`, Theorem 3 ), and uniqueness for infinite generalized Lyndon words (`existsUnique_isNonincreasingGenLyndonFact_of_isInfGenLyndon`).
- [`Existence.lean`](Papers/arxiv_1905_04746/Existence.lean): primitive infinite generalized Lyndon prefix criterion (Lemma 5 ), literal disproof (`lemma6_literal_false`) with counterexample `[0, 1, 0, 1]` and repaired periodic prefix-finiteness (Lemma 6 ), limit comparison (`infGenLexLe_of_unbounded_periodicWord_infPrefix_le`), and existence of infinite factorizations whenever `¬ InfiniteWord.HasInfGenLyndonSuffix ord w` (Theorem 4  branch).
- [`FactorOverlap.lean`](Papers/arxiv_1905_04746/FactorOverlap.lean): overlapping-factor prefix compatibility (Lemma 7 ), fractional-power dichotomy (Lemma 8 ), literal disproof (`lemma9_literal_false`) with counterexample and repaired interior rigidity (Lemma 9 ), and strict suffix descent (Corollary 2 ).
- [`EventualPeriodicUniqueness.lean`](Papers/arxiv_1905_04746/EventualPeriodicUniqueness.lean): global existence (`exists_isNonincreasingGenLyndonFact`, Theorem 4 ), stream concatenation helpers, and uniqueness for eventually periodic words (`existsUnique_isNonincreasingGenLyndonFact_of_isEventuallyPeriodicInf`, Theorem 5 ).
- [`Uniqueness.lean`](Papers/arxiv_1905_04746/Uniqueness.lean): uniqueness without generalized Lyndon suffixes (`existsUnique_isNonincreasingGenLyndonFact_of_not_hasInfGenLyndonSuffix` and `existsUnique_isNonincreasingGenLyndonFact_of_isAperiodicInf_of_not_hasInfGenLyndonSuffix`, Theorem 6 ), and the main theorem `existsUnique_isNonincreasingGenLyndonFact` with canonical map `infGenLyndonFact`.
- [`Characterization.lean`](Papers/arxiv_1905_04746/Characterization.lean): prefix characterization of infinite generalized Lyndon words (Section 6 theorem) with sharpness witness $(01)^\omega$, maximal-letter non-extendability (`exists_singleton_not_isPrefix_isInfGenLyndon`), `BurcroffWinsorConjecture` (recalled from `InfiniteWord.BurcroffWinsorConjecture`), finite standard Lyndon extension (`exists_isInfGenLyndon_extension_stdLexOrder`), and the Galois word `01000010` witnesses (Section 7).

## Source Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_1905_04746.*` or `PaperLib`) | Notes |
| :--- | :--- | :--- |
| Sec. 1 alternating order & $\phi$ (`main.tex:64–66`) | `List.altLexOrder`, `infGenLexLe_altLexOrder_pnat_iff_infEval_le` | `ContinuedFraction.lean` |
| Sec. 2 orders & Lyndon defs (`main.tex:75–86`) | `List.GenLexLt`, `InfiniteWord.InfGenLexLt`, `PrefixCompat`, `PrefixLe`, `List.IsGenLyndon`, `InfiniteWord.IsInfGenLyndon`, `InfiniteWord.IsNonincreasingGenLyndonFact` | `GeneralizedLyndon.lean` & `Defs.lean` |
| Lemma 1  (`main.tex:94–97`) | `periodicWord_lt_tfae`, `periodicWord_le_tfae` | `PeriodicOrder.lean` |
| Lemma 2  (`main.tex:101–103`) | `commute_iff_exists_common_power` | `WordPowers.lean` |
| Corollary 1  (`main.tex:105–110`) | `isPowerOf_of_isGenLyndon_of_commute`, `eq_of_isGenLyndon_of_periodicWord_eq` | `PeriodicOrder.lean` |
| Lemma 3  (`main.tex:112–119`) | `infPrefixCompat_periodicWord_of_infPrefixLe_of_prefixLe`, `infPrefixCompat_periodicWord_of_finPrefixLeInf_of_prefixLe` | `PeriodicOrder.lean` |
| Theorem 1  (`main.tex:122–147`) | `not_hasInfGenLyndonSuffix_of_infinite` | `FiniteSuffix.lean` |
| Lemma 4  (`main.tex:149–158`) | `periodicWord_gt_iff_infPrepend_gt`, `periodicWord_lt_iff_infPrepend_lt`, `periodicWord_eq_iff_infPrepend_eq` | `PeriodicOrder.lean` |
| Theorem 2  (`main.tex:171–173`) | `existsUnique_isFinGenLyndonFact`, `finGenLyndonFact` | `FiniteBasis.lean` |
| Theorem 3  (`main.tex:175–186`) | `hasInfGenLyndonSuffix_iff_exists_finite_isNonincreasingGenLyndonFact`, `exists_first_suffix_isNonincreasingGenLyndonFact`, `existsUnique_finite_isNonincreasingGenLyndonFact_of_hasInfGenLyndonSuffix` | `FiniteSuffix.lean` |
| Lemma 5  (`main.tex:192–197`) | `isInfGenLyndon_of_isPrimitiveInf_of_infinite_prefixes` | `Existence.lean` |
| Lemma 6  (`main.tex:199–204`) | `finite_genLyndon_prefixes_periodicWord_of_isPrimitive`, `finite_genLyndon_prefixes_periodicWord_of_not_power_of_isGenLyndon`, `lemma6_counterexample_*`, `lemma6_literal_false` | Disproved & repaired (`## Formalization Notes`) |
| Theorem 4  (`main.tex:207–218`) | `exists_isNonincreasingGenLyndonFact` | `EventualPeriodicUniqueness.lean` |
| Theorem 5  (`main.tex:224–233`) | `existsUnique_isNonincreasingGenLyndonFact_of_isEventuallyPeriodicInf` | `EventualPeriodicUniqueness.lean` |
| Lemma 7  (`main.tex:235–248`) | `factorOverlap_prefixCompat`, `factorOverlap_chainPrefixCompat` | `FactorOverlap.lean` |
| Lemma 8  (`main.tex:250–270`) | `factorOverlap_eq_or_strictPrefix_of_length_le` | `FactorOverlap.lean` |
| Lemma 9  (`main.tex:272–278`) | `factorOverlap_all_eq_of_length_le`, `factorOverlap_all_eq_counterexample`, `lemma9_literal_false` | Disproved & repaired (`## Formalization Notes`) |
| Corollary 2  (`main.tex:280–285`) | `factorOverlap_length_lt_of_isProperSuffix` | `FactorOverlap.lean` |
| Theorem 6  (`main.tex:288–321`) | `existsUnique_isNonincreasingGenLyndonFact_of_not_hasInfGenLyndonSuffix`, `existsUnique_isNonincreasingGenLyndonFact_of_isAperiodicInf_of_not_hasInfGenLyndonSuffix` | `Uniqueness.lean`; Figure 1 (`ly.pdf`) construction |
| Main Theorem (`main.tex:323–328`) | `existsUnique_isNonincreasingGenLyndonFact`, `infGenLyndonFact` | `Uniqueness.lean` |
| Sec. 6 Theorem (`main.tex:333–344`) | `isInfGenLyndon_iff_infinite_genLyndon_prefixes`, `isInfGenLyndon_iff_isPrimitiveInf_and_infinite_genLyndon_prefixes` | `Characterization.lean` |
| Sec. 6 Remark (`main.tex:347`) | `isGenLyndon_altLexOrder_zero_one`, `periodicWord_zero_one_not_isInfGenLyndon_and_infinite_prefixes` | Clarified in `## Formalization Notes` |
| Sec. 7 Conjecture & Examples (`main.tex:351–357`) | `exists_singleton_not_isPrefix_isInfGenLyndon`, `BurcroffWinsorConjecture`, `exists_isInfGenLyndon_extension_stdLexOrder`, `galoisEight`, `exists_isInfGenLyndon_extension_altLexOrder_galoisEight` | `Characterization.lean` |

## Upstream Dependencies

Reuses canonical word, Lyndon, period, and continued-fraction libraries:

- `PaperLib.Combinatorics.Words.{GeneralizedLyndon, InfiniteWord, Primitivity}`
- `PaperLib.Algebra.ContinuedFractions.Comparison`
- `Mathlib.Data.Set.Finite.Basic`

## Verification

Verified on Lean `v4.36.0` via:

```bash
lake build PaperLib.Combinatorics.Words.GeneralizedLyndon
lake exe runLinter --no-build PaperLib.Combinatorics.Words.GeneralizedLyndon
lake env .lake/build/bin/module-system 'Papers.arxiv_1905_04746' PaperLib.Combinatorics.Words.GeneralizedLyndon
```
