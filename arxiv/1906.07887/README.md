# Tutorial on Algebraic Deletion Correction Codes (`arXiv:1906.07887v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kedar Tatwawadi and Shubham Chandak, *Tutorial on algebraic deletion correction codes* (`arXiv:1906.07887v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_1906_07887`.

## Formalization Notes

The notes below record local formula and indexing discrepancies identified in `main.tex` (`arXiv:1906.07887v1`, Kedar Tatwawadi and Shubham Chandak, *Tutorial on algebraic deletion correction codes*) during formalization.

### 1. Reversed Inequalities and Variable Typo in Extremal VT Code Sizes (`main.tex:195`)

- **Location**: `main.tex`, Section 3.2, item 2, line 195.
- **Original text**: Line 193 states: *"It can be in fact shown that $a=0$ leads to the largest code size, and $a=1$ the smallest size."* Line 195 then displays:
  $$|VT_0(n)| \leq |VT_a(n)| \leq |VT_1(a)|$$
- **Issue**: Both inequality signs are reversed (`\leq` instead of `\geq`), and the rightmost term writes $|VT_1(a)|$ instead of $|VT_1(n)|$.
- **Counterexample**: At $n = 4$, $|VT_0(4)| = 4$ and $|VT_1(4)| = 3$, so $|VT_0(4)| \le |VT_1(4)|$ is false (`not_card_vtCode_zero_le_one` in [`VTRateAndBounds.lean`](Papers/arxiv_1906_07887/VTRateAndBounds.lean)).
- **Formalized statement**: For all $n \in \mathbb{N}$ and all $a \in \mathbb{Z}_{n+1}$,
  $$|VT_1(n)| \le |VT_a(n)| \le |VT_0(n)|,$$
  formalized in `card_vtCode_one_le` ([`VTMinCardinality.lean`](Papers/arxiv_1906_07887/VTMinCardinality.lean)) and `card_vtCode_le_zero` ([`VTRateAndBounds.lean`](Papers/arxiv_1906_07887/VTRateAndBounds.lean)).

### 2. Off-by-One in the $0 \to 1$ Substitution Syndrome Formula for $\hat{VT}_a(n)$ (`main.tex:276`)

- **Location**: `main.tex`, Section 4.2, item 4, line 276.
- **Original text**: For a $0 \to 1$ bitflip at 1-indexed position $p \in [1, n]$ in a codeword $x^n \in \hat{VT}_a(n)$ resulting in $\hat{x}^n$, line 276 displays:
  $$S = a - \sum_{i=1}^n i\hat{x}_i \bmod (2n+1) = 2n - p$$
- **Issue**: Flipping $x_p$ from $0$ to $1$ increases $\sum_{i=1}^n i x_i$ by $p$, so
  $$a - \sum_{i=1}^n i\hat{x}_i \equiv a - \left(\sum_{i=1}^n i x_i + p\right) \equiv -p \equiv 2n + 1 - p \pmod{2n + 1},$$
  rather than $2n - p$. Since $1 \le p \le n$, the true residue $2n + 1 - p$ lies in $[n + 1, 2n]$, which remains disjoint from the $1 \to 0$ residue range $[1, n]$ and uniquely determines $p = 2n + 1 - S$.
- **Counterexample**: At $n = 2$, $a = 0$, $p = 1$, taking $x = (0, 0) \in \hat{VT}_0(2)$ and $\hat{x} = (1, 0)$ ($0 \to 1$ at $p = 1$) gives $a - \sum_{i=1}^2 i\hat{x}_i \bmod 5 = 4 = 2n + 1 - p \ne 3 = 2n - p$ (`vtHatSub_formula_counterexample` in [`IndelAndSubstitutions.lean`](Papers/arxiv_1906_07887/IndelAndSubstitutions.lean)).
- **Formalized statement**: For $x \in \hat{VT}_a(n)$ and $\hat{x}$ obtained by flipping $x_p = 0$ to $1$ ($1 \le p \le n$), $(a - \sum_{i=1}^n i\hat{x}_i) \bmod (2n + 1) = 2n + 1 - p$, formalized in `vtHatSubSyndrome_flipAt_of_eq_zero` and used in the verified decoder `vtHatSubDecode` ([`IndelAndSubstitutions.lean`](Papers/arxiv_1906_07887/IndelAndSubstitutions.lean)).

### 3. Row-Length and Index Typos in the Interleaved Bursty-Deletion Construction (`main.tex:349, 354`)

- **Location**: `main.tex`, Section 6.1, lines 349 and 354.
- **Original text**: After setting $n / s = k$ at line 347 so that each interleaved row has length $k$, line 349 states *"each of the $s$ rows below, belong to a $VT_a(n)$ code"*, and line 354 displays the $s$-th row as $x_s, x_{2s}, x_{2s+2}, \ldots, x_n$.
- **Issue**: Each of the $s$ stride-$s$ rows has length $k = n / s$ rather than $n$, so each row belongs to $VT_a(k)$ (syndrome modulo $k + 1$) rather than $VT_a(n)$. Likewise, in the $s$-th row (stride $s$, offset $s$), the third 1-indexed coordinate is $x_{3s}$ rather than $x_{2s+2}$ (which coincides with $x_{3s}$ only when $s = 2$).
- **Formalized statement**: For $s, k \in \mathbb{N}$ and $a \in \mathbb{Z}_{k+1}$, `interleavedRow s k x r` extracts the length-$k$ stride-$s$ row $c \mapsto x_{c \cdot s + r}$ (1-indexed: $x_{r+1}, x_{s+r+1}, x_{2s+r+1}, \dots, x_{(k-1)s+r+1}$), and `interleavedVTCode s k a` requires every row $r \in \mathrm{Fin}\, s$ to lie in `vtCode k a`; `isBurstDeletionCode_interleavedVTCode` proves single $s$-bursty deletion correction for all $s \le s \cdot k$ ([`NonBinaryAndBursty.lean`](Papers/arxiv_1906_07887/NonBinaryAndBursty.lean)).

## Source & Attribution

- **Title**: Tutorial on algebraic deletion correction codes
- **Authors**: Kedar Tatwawadi, Shubham Chandak
- **Preprint**: [https://arxiv.org/abs/1906.07887](https://arxiv.org/abs/1906.07887) (`arXiv:1906.07887v1`, submitted 2019-06-18)
- **Copyright**: Copyright © 2019 Kedar Tatwawadi, Shubham Chandak
- **License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); full legal text at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0, the original material and this adapted work are provided as-is without warranties of any kind.
- **Adaptation Notice**: This directory and its Lean 4 modules contain an AI-generated formalization and mathematical documentation adapted from `arXiv:1906.07887v1` (translated into Lean 4 statements and machine-checked proofs, with three local formula typos documented and repaired in `## Formalization Notes`).
- **Non-Endorsement**: Neither the original authors nor the licensors endorse this formalization.

## Module Overview

- **[`DeletionBall.lean`](Papers/arxiv_1906_07887/DeletionBall.lean)** (Section 2 & Section 2.1):
  - $e$-deletion balls `deletionBall`, equivalence with `TauCeti.delSubBall 0` (`deletionBall_eq_delSubBall_zero`), run count `runCount`, and **Lemma 1** (`ncard_deletionBall_one_eq_runCount`: $|D_1(u^n)| = \mathrm{runs}(u^n)$) together with worked examples (`ncard_deletionBall_one_example_one`, `ncard_deletionBall_one_example_zero`, `runCount_example_seven`).
  - $e$-deletion-correcting codes (`IsEDeletionCode`, `isEDeletionCode_iff_isDeletionCode`) and $(e + 1)$-fold repetition codes (`repeatWord`, `repetitionCode`, `isEDeletionCode_repetitionCode`, `ncard_repetitionCode`).
- **[`VTCodes.lean`](Papers/arxiv_1906_07887/VTCodes.lean)** (Section 3.1 & Section 3.3):
  - Binary Varshamov–Tenengolts codes `vtCode n a` (`Definition 3`), $Z$-channel $1 \to 0$ asymmetric error decoder (`zChannelSyndrome`, `zChannelDecode`, `zChannelDecode_flipAt`), Levenshtein linear-time 1-deletion decoder (`insertAt`, `vtDecode`, `vtDecode_spec`, `vtDecode_deleteAt`), and 1-deletion correction (`isEDeletionCode_vtCode`).
  - Perfectness of binary VT codes (`vtCode_perfect`: every $(n-1)$-bit word is a 1-deletion descendant of a unique codeword of $VT_a(n)$), concrete example $VT_0(3) = \{000, 101\}$ (`vtCode_three_zero_eq`), and non-linearity of $VT_0(5)$ (`vtCode_five_zero_not_add_closed`).
- **[`VTRateAndBounds.lean`](Papers/arxiv_1906_07887/VTRateAndBounds.lean)** (Section 3.2, items 1–2):
  - Partition identity $\sum_{a \in \mathbb{Z}_{n+1}} |VT_a(n)| = 2^n$ (`sum_card_vtCode_eq_two_pow`) and **Lemma 2** (`exists_vtCode_card_ge`: $\exists a,\, |VT_a(n)| \ge 2^n / (n + 1)$).
  - Counterexample at $n = 4$ (`not_card_vtCode_zero_le_one`: $|VT_0(4)| = 4 > 3 = |VT_1(4)|$) to the reversed inequality displayed in `main.tex:195`, and discrete Fourier / Ramanujan-sum proof of the upper bound $|VT_a(n)| \le |VT_0(n)|$ (`card_vtCode_le_zero`).
- **[`VTRamanujanSum.lean`](Papers/arxiv_1906_07887/VTRamanujanSum.lean)** & **[`VTDivisorBounds.lean`](Papers/arxiv_1906_07887/VTDivisorBounds.lean)** (Section 3.2, item 2):
  - Discrete Fourier product identity (`fourier_vtCode_formula`), Ramanujan-sum divisor expansion (`fourier_vtCode_divisor_sum`), odd-divisor tail bounds (`odd_divisor_tail_bound_ten`, `odd_divisor_tail_bound_five`, `non_multiple_odd_divisor_bound`), and Chinese-remainder evaluation $c_{3p}(-1) = 1$ (`ramanujan_sum_three_mul_prime_one`).
- **[`VTMinCardinality.lean`](Papers/arxiv_1906_07887/VTMinCardinality.lean)** (Section 3.2, item 2):
  - Proof of the lower bound $|VT_1(n)| \le |VT_a(n)|$ (`card_vtCode_one_le`) and the combined extremal inequality $|VT_1(n)| \le |VT_a(n)| \le |VT_0(n)|$ (`card_vtCode_extremal`) for all $n \in \mathbb{N}$ and $a \in \mathbb{Z}_{n+1}$.
- **[`VTSystematicEncoding.lean`](Papers/arxiv_1906_07887/VTSystematicEncoding.lean)** (Section 3.2, item 3 & Section 3.4):
  - Abdel-Ghaffar–Ferreira systematic encoding for $n = 2^q - 1$ (`parityPos`, `dataPos`, `posEquiv`, `vtParityTarget`, `vtSystematicEncode`, `vtSystematicEncode_systematic`, `vtSystematicEncode_parity`, `vtSystematicEncode_mem_vtCode`), uniform code size $|VT_a(2^q - 1)| = 2^{2^q - q - 1}$ (`card_vtCode_two_pow_sub_one`), and the explicit bijection `vtSystematicEquiv`.
- **[`IndelAndSubstitutions.lean`](Papers/arxiv_1906_07887/IndelAndSubstitutions.lean)** (Section 4.1 & Section 4.2):
  - **Lemma 3** (`isDeletionCode_corrects_del_ins`, `isEDeletionCode_one_corrects_one_insertion`): every $s$-deletion-correcting code corrects any combination of $s_1$ deletions and $s_2$ insertions with $s_1 + s_2 \le s$.
  - Generalized VT codes $\hat{VT}_a(n)$ modulo $2n + 1$ (`vtHatCode`), 1-deletion correction (`isEDeletionCode_vtHatCode`), 1-insertion decoder (`vtHatInsertDecode`, `vtHatInsertDecode_insertAt`), 1-substitution decoder (`vtHatSubSyndrome`, `vtHatSubDecode`, `vtHatSubDecode_flipAt`, `vtHatCode_single_substitution_unique`), and counterexample (`vtHatSub_formula_counterexample`) to the $2n - p$ typo in `main.tex:276`.
- **[`NonBinaryAndBursty.lean`](Papers/arxiv_1906_07887/NonBinaryAndBursty.lean)** (Section 5 & Section 6):
  - Naive non-binary VT construction (`buggyNonBinaryVTCode`) and counterexample showing it fails 1-deletion correction (`not_isEDeletionCode_buggyNonBinaryVTCode`).
  - Tenengolts $q$-ary 1-deletion codes (`tenengoltsSignature`, `tenengoltsCode`, `tenengoltsCode_deleted_symbol_eq`, `tenengoltsCode_single_deletion_unique`, `isEDeletionCode_tenengoltsCode`).
  - Single $s$-bursty deletion correction (`burstDeleteAt`, `IsBurstDeletionCode`), the 2-bursty code $\{0101, 1010\}$ (`burstExampleCode`, `isBurstDeletionCode_burstExampleCode`, `not_isEDeletionCode_burstExampleCode`), and $s$-interleaved VT codes (`interleavedRow`, `interleavedVTCode`, `isBurstDeletionCode_interleavedVTCode`, `not_isEDeletionCode_interleavedVTCode_two_three`).

## Formalization Context

- All formal definitions, constructions, lemmas, theorems, worked examples, and counterexamples proved or developed across Sections 2–6 of `arXiv:1906.07887v1` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Unproved background and cited survey remarks—specifically Section 1.1 (stochastic BDC capacity bounds), Section 3.3 items 1–2 (cited asymptotic and small-$n$ exhaustive-search optimality remarks), Section 3.3 item 4 (the general Sloane 2000 linearity remark, illustrated at $n = 5$ via `vtCode_five_zero_not_add_closed`), and the brief literature pointers at the end of Section 6.1 and in Section 7—serve as expository context rather than proved tutorial results.
- Three local formula and index typos in `main.tex` (lines 195, 276, and 349/354) are documented with amended statements (and verified counterexamples where applicable) in `## Formalization Notes`.
