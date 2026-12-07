# Formalization of *k-Spectra of weakly-c-Balanced Words* (`arXiv:1904.09125v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the paper *k-Spectra of weakly-c-Balanced Words*
(`arXiv:1904.09125v2`) by Joel D. Day, Pamela Fleischmann, Florin Manea, and Dirk Nowotka, along
with supporting general subword-spectrum and Dress–Erdős reconstruction infrastructure in
[`PaperLib/Combinatorics/Words/SubwordSpectrum.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Words/SubwordSpectrum.lean).
In `arXiv:1904.09125v2`, words with equal numbers of $\mathtt{a}$ and $\mathtt{b}$ are termed
*weakly-$0$-balanced* ($\Sigma_{\mathrm{wzb}}$); in the Lean 4 modules these are encoded by the
identifiers `isStrictlyBalanced` and `strictlyBalancedSpectrum` (and weakly-$c$-balanced words by
`isCBalanced`). All theorem, lemma, proposition, corollary, definition, remark, and conjecture
numbers below follow the unified sequential numbering of the compiled `arXiv:1904.09125v2`
manuscript (Definition 1 through Proposition 25).

## Formalization Notes

The notes below record statement and proof discrepancies observed while formalizing Joel D. Day,
Pamela Fleischmann, Florin Manea, and Dirk Nowotka, *k-Spectra of weakly-c-Balanced Words*
(`arXiv:1904.09125v2`). Every counterexample and adjusted formulation below is formally verified in
Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Equality and "Moreover" hypotheses in Theorem 2 (`card_c_balanced.tex:21-28`,
   `arXiv:1904.09125v2`)**
   - *Equality condition (`card_c_balanced.tex:24-25`)*: The source states that
     $|\mathrm{ScatFact}_{k-i}(w)| = k - c + 1$ holds if and only if
     $w \in \{\mathtt{a}^k\mathtt{b}^{k-c}, \mathtt{a}^{k-c}\mathtt{b}^k,
     \mathtt{b}^k\mathtt{a}^{k-c}, \mathtt{b}^{k-c}\mathtt{a}^k\}$ for all $c \in [k-1]_0$ and
     $i \in [c]_0$. When $c = k - 1$ and $i = c$ (so $k - i = 1$), any weakly-$c$-balanced word of
     length $2k - c = k + 1$ containing both letters has $1$-spectrum of size $2 = k - c + 1$; for
     instance, `w = [ta, tb, ta, ta]` at `(k, c, i) = (3, 2, 2)` is formalized as a counterexample
     in `Papers.arxiv_1904_09125.lemsmallest_iff_counterexample`. Adding the hypothesis
     `2 ≤ k - i` restores the equivalence in
     `Papers.arxiv_1904_09125.card_kSpectrum_eq_iff_of_isCBalanced`.
   - *"Moreover" exclusion (`card_c_balanced.tex:26-27`)*: The statement writes
     $w \in \Sigma_{\mathrm{wzb}}^{2k} \setminus \{\mathtt{a}^k\mathtt{b}^k\}$, omitting
     $\mathtt{b}^k\mathtt{a}^k$ (whereas the proof at `card_c_balanced.tex:39` excludes both).
     For `k = 3`, `tbPow 3 ++ taPow 3` has $3$-spectrum cardinality $4 < 6$, verified in
     `Papers.arxiv_1904_09125.lemsmallest_moreover_counterexample`. Excluding both
     $\mathtt{a}^k\mathtt{b}^k$ and $\mathtt{b}^k\mathtt{a}^k$ yields the intended bound in
     `Papers.arxiv_1904_09125.card_kSpectrum_ge_add_three_of_strictlyBalanced`.

2. **Extra $+ 1$ and $c < k$ domain in Theorem 12 (`card_c_balanced.tex:418-420, 444-445`,
   `arXiv:1904.09125v2`)**
   - For $k \ge i > k - c$, `card_c_balanced.tex:419` and `444-445` write
     $1 + 2^{k-c} + \sum_{j \in [(i+c)-k-1]_0} |\mathrm{ScatFact}_{i-j-1}(
     (\mathtt{a}\mathtt{b})^{k-c-1}\mathtt{a})|$. Because
     $1 + \sum_{j = i + c - k}^{i - 1} 2^{i - j - 1} = 2^{k - c}$, the leading $1 +$ is redundant
     (at `(k, c, i) = (3, 1, 3)`, the true size is $7$ rather than $8$, verified in
     `Papers.arxiv_1904_09125.maxcbalanced_counterexample`), and the exponent $k - c - 1$ assumes
     $c < k$. The sharp formula for $c < k$ is proved in
     `Papers.arxiv_1904_09125.card_kSpectrum_altPow_append_taPow_gt`, and the boundary case
     $c = k$ (`taPow k`) is handled in `Papers.arxiv_1904_09125.card_kSpectrum_taPow_eq_one`.

3. **Proof step in Lemma 13 (`strictly.tex:51-62`, `arXiv:1904.09125v2`)**
   - The proof text claims that if $u = u_1\mathtt{b}^r\mathtt{a}^s\mathtt{b}^t u_2 \notin
     \mathrm{ScatFact}_k(w)$ and $u_1\mathtt{b}^{r-1}\mathtt{a}^s\mathtt{b}^{t+1} u_2 \in
     \mathrm{ScatFact}_k(w)$, then $u_1\mathtt{b}^{r+1}\mathtt{a}^s\mathtt{b}^{t-1} u_2 \notin
     \mathrm{ScatFact}_k(w)$. For $w = \mathtt{a}^2\mathtt{b}^2\mathtt{a}^2\mathtt{b}^2$ and
     $u = \mathtt{baba}$ ($u_1 = \varepsilon, r = s = t = 1, u_2 = \mathtt{a}$), both
     $\mathtt{abba}$ and $\mathtt{bbaa}$ lie in $\mathrm{ScatFact}_4(w)$. The lemma statement itself
     holds and is proved directly via `altChoices` in
     `Papers.arxiv_1904_09125.card_kSpectrum_lt_two_pow_sub_one`.

4. **Third and fourth formulas and proof typos in Lemma 16 and Section 4
   (`strictly.tex:350-360, 370, 417, 440, 473-474, 539, 637-647, 653, 680-681`,
   `arXiv:1904.09125v2`)**
   - *Bullet 3 (`strictly.tex:355-356`)*: Claims $|\mathrm{ScatFact}_k(\mathtt{a}^{k-2}\mathtt{b}^j
     \mathtt{a}\mathtt{b}^{k-j}\mathtt{a})| = k(2j+2) - 6j + 2$ for $k \ge 5$, which yields $32$ at
     `(k, j) = (6, 3)` whereas the true $6$-spectrum cardinality is $29$
     (`Papers.arxiv_1904_09125.gensquares_three_counterexample`). The sharp formula is $4k - 4$
     when $j = 1$ and $2j(k - j) + 2k + j - 4$ when $2 \le j \le k - 1$
     (`Papers.arxiv_1904_09125.gensquares_three_exact`).
   - *Bullet 4 (`strictly.tex:357-358`)*: Claims $|\mathrm{ScatFact}_k(\mathtt{a}^{k-2}\mathtt{b}^j
     \mathtt{a}^2\mathtt{b}^{k-j})| = k(2j+1) - 4j + 2$, which yields $19$ at `(k, j) = (5, 2)`
     whereas the true $5$-spectrum cardinality is $18$
     (`Papers.arxiv_1904_09125.gensquares_four_counterexample`). The sharp formula is $3k - 2$
     when $j = 1$ and $2j(k + 1 - j) + k - 3$ when $2 \le j \le k - 1$
     (`Papers.arxiv_1904_09125.gensquares_four_exact`).
   - *Secondary proof/statement typos*: In the proofs of bullet 1 (`strictly.tex:370`) and
     Corollary 19 (`strictly.tex:680-681`), the expanded RHS prints `- 1` instead of `+ 1`; lines
     `strictly.tex:417` and `440` swap the polynomial sums for bullets 3 and 4;
     `strictly.tex:539` prints $k - 3$ for $k - 2$; Lemma 17 item 2 (`strictly.tex:473-474`)
     states $3k - 4$ while the stronger bound $3k - 3$ holds
     (`Papers.arxiv_1904_09125.lemhelp3_two`, with literal $3k - 4$ in
     `Papers.arxiv_1904_09125.lemhelp3_two_ge_three_mul_sub_four`); and the proof of
     Theorem 18 omits $\mathtt{b}^k\mathtt{a}^k$ at `strictly.tex:637-647` and prints
     `(i+1)k - 4i + 6` at `strictly.tex:653`. All valid claims are proved directly in
     `Papers.arxiv_1904_09125.gensquares_one`, `Papers.arxiv_1904_09125.second_gap`, and
     `Papers.arxiv_1904_09125.exists_strictlyBalanced_kSpectrum_card_sq`.

5. **Variable-name typos in Proposition 20 and Remark 21
   (`strictly.tex:688-697, 711, 715, 742, 755`, `arXiv:1904.09125v2`)**
   - Lines `693, 695, 711, 715, 742` print "length $n$" / "$O(n^{2i-1})$" / "$O(n^{2i-2})$" /
     "$\Theta(n^{2i-2})$" where the spectrum length parameter is $k$ (matching lines `712` and
     `739`), and line `755` prints $\Theta(n^{2k-1})$ instead of $\Theta(k^{2i-1})$. Proved cleanly
     in $k$ in `Papers.arxiv_1904_09125.nk_theta_odd` and
     `Papers.arxiv_1904_09125.nk_theta_even`.

6. **Weak vs. strict compositions in Remark 21 (`strictly.tex:749-777`, `arXiv:1904.09125v2`)**
   - Lines `751-755` claim $|\mathrm{ScatFact}_k(w_k)| = C(k, 2i, k/i)$ for weak $2i$-compositions
     of $k$ bounded by $k/i$. At `k = 4, i = 2` (satisfying the Section 4 standing assumption
     $k \ge 3$, as well as $i \ge 2$ and $i \mid k$), $w_4 = (\mathtt{a}^2\mathtt{b}^2)^2$ has
     $4$-spectrum cardinality $13$ whereas `weakBoundedComps 4 4 2` has cardinality $19$
     (`Papers.arxiv_1904_09125.composition_remark_counterexample`). The strict-composition
     statement (`strictly.tex:768-776`) for scattered factors containing $(\mathtt{a}\mathtt{b})^i$
     and the positivity of $\sum_{0 \le j < i} (-1)^j \binom{2i}{j} (i - j)^{2i - 1} > 0$ hold and
     are proved in `Papers.arxiv_1904_09125.card_kSpectrum_altPow_sublist_eq_strictBoundedComps`,
     `Papers.arxiv_1904_09125.card_strictBoundedComps_eq_altSum`,
     `Papers.arxiv_1904_09125.card_strictBoundedComps_mul_eq_altSum`, and
     `Papers.arxiv_1904_09125.strictBoundedComps_leading_coeff_pos`.

7. **Index range in the near-$2^k$ conjecture (`strictly.tex:785-786`, `arXiv:1904.09125v2`)**
   - The prose states $i \in [k-2]_0$ for
     $\mathtt{a}^2\mathtt{b}^2(\mathtt{a}\mathtt{b})^{k-3-i}\mathtt{b}\mathtt{a}(\mathtt{a}\mathtt{b})^i$,
     which would make the exponent $k - 3 - i$ negative at $i = k - 2$.
     `Papers.arxiv_1904_09125.nearTwoPowConjecture` uses the well-defined range $i \le k - 3$.

8. **Central exception in the $\theta$-palindrome characterization (`strictly.tex:800-805`,
   `arXiv:1904.09125v2`)**
   - Lines `804-805` assert that for even $k$, $\mathtt{a}^{k/2}\mathtt{b}^k\mathtt{a}^{k/2}$ is
     an additional $\theta$-palindrome ($w^R = \overline{w}$). In fact it is an ordinary palindrome
     ($w^R = w$) and not a $\theta$-palindrome (refuted at $k = 4$ in
     `Papers.arxiv_1904_09125.thetaPalindrome_center_counterexample` and for all $k \ge 2$ in
     `Papers.arxiv_1904_09125.not_thetaPalindrome_halfPow`). Omitting this clause yields the
     exact inductive characterization in
     `Papers.arxiv_1904_09125.thetaPalindrome_even_length_iff`.

9. **Missing length hypotheses and subscript typos in Proposition 23
   (`reconstruct.tex:14-18, 22-37`, `arXiv:1904.09125v2`)**
   - The stated proposition at `reconstruct.tex:14-18` writes $\mathrm{ScatFact}_{k+1}(w) =
     \mathrm{ScatFact}_{k+1}(w') \implies w = w'$ for $w, w' \in \Sigma^{\le 2k}$, omitting both
     $k + 1 \le |w|$ (refuted by `[ta]`, `[tb]` at $k = 2$ in
     `Papers.arxiv_1904_09125.prop_erdos_counterexample_short`) and $|w| = |w'|$ (refuted by
     `taPow 3`, `taPow 4` at $k = 2$ in
     `Papers.arxiv_1904_09125.prop_erdos_counterexample_diff_len`). Including both hypotheses
     gives the valid Dress–Erdős theorem (`Papers.arxiv_1904_09125.prop_erdos_dress_erdos`).
     Additionally, the proof text (`reconstruct.tex:22-37`) writes $\mathrm{ScatFact}_k$ instead
     of $\mathrm{ScatFact}_{k+1}$ for length-$(k+1)$ queries; the weakly-$0$-balanced proof is
     formalized accurately in `Papers.arxiv_1904_09125.prop_erdos_strictlyBalanced`.

10. **Proof details in Proposition 25 (`reconstruct.tex:124-137`, `arXiv:1904.09125v2`)**
    - In the case $0 < \ell < (k + 1)/2$, `reconstruct.tex:124-125` states that at least one of
      $m_1, m_2$ must be strictly less than $(k - 1)/2$, which fails when $\ell = 1$ and
      $i = k - i - \ell = (k - 1)/2$ (where $m_1 = m_2 = (k - 1)/2$ still determines $i$ uniquely);
      lines `126` and `137` also print $j = m_1$ for $i = m_1$ and $j - k$ for $k - j$. The
      proposition statement itself holds unconditionally and is proved in
      `Papers.arxiv_1904_09125.propjoel`.

11. **Second pair in the symmetric-difference example (`reconstruct.tex:160-169`,
    `arXiv:1904.09125v2`)**
    - For $w = (\mathtt{a}\mathtt{b})^3$, $w' = (\mathtt{b}\mathtt{a})^3$, and
      $w'' = (\mathtt{a}\mathtt{b})^2\mathtt{b}\mathtt{a}$, lines `166-169` state that the
      symmetric difference of $\mathrm{ScatFact}_4(w') \cap \Sigma_{\mathrm{wzb}}^4$ and
      $\mathrm{ScatFact}_4(w'') \cap \Sigma_{\mathrm{wzb}}^4$ is $\{\mathtt{b}\mathtt{a}^2\mathtt{b}\}$.
      For $w'$ and $w''$, the symmetric difference has three elements,
      $\{\mathtt{a}^2\mathtt{b}^2, \mathtt{b}^2\mathtt{a}^2, \mathtt{b}\mathtt{a}^2\mathtt{b}\}$
      (`Papers.arxiv_1904_09125.reconstruct_symmDiff_counterexample`), whereas
      $\{\mathtt{b}\mathtt{a}^2\mathtt{b}\}$ is the symmetric difference for $w$ and $w''$
      (`Papers.arxiv_1904_09125.reconstruct_symmDiff_example`).

## Source & Attribution

- **Title**: *k-Spectra of weakly-c-Balanced Words*
- **Author(s)**: Joel D. Day, Pamela Fleischmann, Florin Manea, Dirk Nowotka
- **Copyright**: Copyright © 2019 Joel D. Day, Pamela Fleischmann, Florin Manea, Dirk Nowotka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1904.09125 (`arXiv:1904.09125v2`); arXiv cs.FL (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, lemmas, propositions, theorems, corollaries, examples, and sharp
repairs are proved in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero external `megatheorem` or conjecture axioms.

- **General Dress–Erdős reconstruction** (Proposition 23, attributed to Dress and Erdős 2004):
  proved unconditionally from first principles under standard Lean axioms in
  [`PaperLib/Combinatorics/Words/SubwordSpectrum.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Words/SubwordSpectrum.lean)
  (`List.eq_of_kSpectrum_eq_of_length_eq`, `List.eq_of_succ_kSpectrum_eq_of_length_le`,
  `Subword.eq_of_kSpectrum_eq_of_length_eq`), and specialized in
  [`Reconstruction.lean`](Papers/arxiv_1904_09125/Reconstruction.lean).
- **Open conjectures**: the three open conjectures stated in the paper are formalized faithfully
  as named `Prop` definitions with supporting structural lemmas and finite-case verifications:
  - `Papers.arxiv_1904_09125.nearTwoPowConjecture` (prose near-$2^k$ conjecture in Section 4)
  - `Papers.arxiv_1904_09125.thetaPalindromeSpectrumConjecture` (Conjecture 22 in Section 4)
  - `Papers.arxiv_1904_09125.balancedReconstructionConjecture` (Conjecture 24 in Section 5)
- **Small-$k$ classification ($k = 3$)**: the complete set of reachable $3$-spectrum cardinalities
  $\{4, 6, 7, 8\}$ for weakly-$0$-balanced words of length $6$ (discussed in Section 4 of
  `arXiv:1904.09125v2`) is proved in `card_kSpectrum_three_mem` and
  `kSpectrum_three_card_mem_iff` in [`FirstGapAndExactCounts.lean`](Papers/arxiv_1904_09125/FirstGapAndExactCounts.lean).
  (No figures are rendered in the compiled `arXiv:1904.09125v2` manuscript; the appendix figure in
  `cardinalityScatFactBalanced.tex` is commented out in the source.)
- **Source discrepancies**: local statement and proof discrepancies identified in
  `arXiv:1904.09125v2` are resolved with explicit standard-Lean-axiom counterexample theorems and
  sharp amended statements documented in `## Formalization Notes`.

## Module Map

- **Shared library foundation**:
  - [`PaperLib/Combinatorics/Words/SubwordSpectrum.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Words/SubwordSpectrum.lean) —
    `List.kSpectrum`, `List.fullKSpectrum`, `Subword.kSpectrum`, `Subword.fullKSpectrum`, symmetry
    and transitivity lemmas, and the Dress–Erdős reconstruction theorem.
- **Paper formalization** (all declarations in `namespace Papers.arxiv_1904_09125`):
  - [`Defs.lean`](Papers/arxiv_1904_09125/Defs.lean) — binary alphabet (`ta`, `tb`), letter renaming (`flipWord`), word
    powers (`wordPow`, `taPow`, `tbPow`), alternating words (`altPrefix`, `altPow`, `altChoices`),
    weakly-$c$-balanced and weakly-$0$-balanced predicates (`isCBalanced`, `isStrictlyBalanced`),
    reversal and renaming equivalence (`EquivUpToRevFlip`), and $\theta$-palindromes
    (`thetaPalindrome`).
  - [`CBalancedLowerBounds.lean`](Papers/arxiv_1904_09125/CBalancedLowerBounds.lean) — unary/single-$\mathtt{b}$ spectra,
    minimal $k$-spectrum lower bounds and extremal words (Theorem 2:
    `card_kSpectrum_ge_of_isCBalanced`, `card_kSpectrum_eq_iff_of_isCBalanced`), the $k+2$ gap
    (Remark 3: `smallestgap_strictlyBalanced`), and full-spectrum characterizations (Theorem 4,
    Proposition 5, Corollary 6: `arbitraryw`, `lemfull`, `corCmax1`).
  - [`DeletingSequences.lean`](Papers/arxiv_1904_09125/DeletingSequences.lean) — deleting sequences (Definition 7:
    `DelSeq`, `deleteAt`, `DelSeqEquiv`), reduction and unique normal forms on prefixes of
    $(\mathtt{ab})^\omega$ (Lemmas 8–10: `reduceDelSeq`, `IsNormalPrefix`, `exists_normal_delSeq`,
    `deleteAt_altPrefix_ne_of_normal`), and exact $i$-spectra for $(\mathtt{ab})^\omega$ prefixes
    and $(\mathtt{ab})^{k-c}\mathtt{a}^c$ (Theorems 11–12: `card_kSpectrum_altPrefix`,
    `card_kSpectrum_altPow_append_taPow_le`, `card_kSpectrum_altPow_append_taPow_gt`,
    `card_kSpectrum_taPow_eq_one`).
  - [`MaxSpectrumGap.lean`](Papers/arxiv_1904_09125/MaxSpectrumGap.lean) — exclusion of non-two-block absent factors for
    $2^k - 1$ (Lemma 13: `card_kSpectrum_lt_two_pow_sub_one`) and complete characterization of
    weakly-$0$-balanced length-$2k$ words with $k$-spectrum size $2^k - 1$ (Proposition 14:
    `kSpectrum_almostFull_word`, `card_kSpectrum_eq_two_pow_sub_one_iff`,
    `card_kSpectrum_three_eq_seven_iff`).
  - [`ExactCounts.lean`](Papers/arxiv_1904_09125/ExactCounts.lean) — exact $k$-spectrum counts for block-structured
    weakly-$0$-balanced families (Lemma 16: `gensquares_one`, `gensquares_helper_alt`,
    `gensquares_two`, `gensquares_three_exact`, `gensquares_four_exact`) plus counterexamples to
    the misstated formulas in bullets 3 and 4 (`gensquares_three_counterexample`,
    `gensquares_four_counterexample`).
  - [`FirstGapAndExactCounts.lean`](Papers/arxiv_1904_09125/FirstGapAndExactCounts.lean) — characterization of $2k$-element
    spectra and the first gap $\{k+2, \dots, 2k-1\}$ (Theorem 15: `card_kSpectrum_ge_two_mul_add_one`,
    `lem2k_iff`, `lem2k_first_gap`), plus the $k = 3$ summary (`card_kSpectrum_three_mem`,
    `kSpectrum_three_card_mem_iff`).
  - [`SecondGap.lean`](Papers/arxiv_1904_09125/SecondGap.lean) — helper lower bounds (Lemma 17: `lemhelp3_one`,
    `lemhelp3_two`, `lemhelp3_three`), unified inductive $3k - 3$ bound
    (`card_kSpectrum_ge_three_mul_sub_three_of_not_exceptional`), second spectrum gap
    $\{2k+1, \dots, 3k-4\}$ for $k \ge 5$ (Theorem 18: `second_gap`), and realizability of all
    squares $n^2 \ge 4$ (Corollary 19: `card_kSpectrum_half_taPow_tbPow_taPow`,
    `exists_strictlyBalanced_kSpectrum_card_sq`).
  - [`AsymptoticsAndPalindromes.lean`](Papers/arxiv_1904_09125/AsymptoticsAndPalindromes.lean) — asymptotic bounds
    $\Theta(k^{2i-1})$ and $\Theta(k^{2i-2})$ (Proposition 20: `nk_theta_odd`, `nk_theta_even`),
    bounded compositions (Remark 21: `weakBoundedComps`, `strictBoundedComps`,
    `composition_remark_counterexample`, `card_kSpectrum_altPow_sublist_eq_strictBoundedComps`,
    `strictBoundedComps_leading_coeff_pos`), inductive $\theta$-palindrome characterization
    (`thetaPalindrome_center_counterexample`, `not_thetaPalindrome_halfPow`,
    `thetaPalindrome_even_length_iff`), and conjecture predicates (Conjecture 22 and prose
    near-$2^k$ conjecture) with concrete checks.
  - [`Reconstruction.lean`](Papers/arxiv_1904_09125/Reconstruction.lean) — Dress–Erdős counterexamples and repaired
    reconstruction (Proposition 23: `prop_erdos_counterexample_short`,
    `prop_erdos_counterexample_diff_len`, `prop_erdos_strictlyBalanced`, `prop_erdos_dress_erdos`),
    weakly-$0$-balanced spectrum conjecture (Conjecture 24: `strictlyBalancedSpectrum`,
    `balancedReconstructionConjecture`), reconstruction of two-$\mathtt{b}$-block words
    (Proposition 25: `propjoel_odd`, `propjoel_even`, `propjoel`), and symmetric-difference
    examples (`reconstruct_symmDiff_counterexample`, `reconstruct_symmDiff_example`).
