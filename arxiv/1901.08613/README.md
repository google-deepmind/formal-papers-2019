# Rainbow numbers of $[n]$ for $\sum_{i=1}^{k-1} x_i = x_k$ (`arXiv:1901.08613`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kean Fallon, Colin Giles, Hunter Rehm, Simon Wagner, and Nathan Warnberg,
*Rainbow numbers of $[n]$ for $\sum_{i=1}^{k-1} x_i = x_k$* (`arXiv:1901.08613`, March 19, 2020
revision; published in *Australasian Journal of Combinatorics* 77(1) (2020), 1–8).

## Formalization Notes

Notes on source-statement and proof-step discrepancies observed when formalizing `main.tex`
(March 19, 2020 revision of `arXiv:1901.08613`; *Australasian Journal of Combinatorics* 77(1)
(2020), 1–8). All discrepancies affect either an unguarded threshold in an auxiliary lemma or an
intermediate proof step; every main theorem ($\mathrm{rb}([n], x_1+x_2=x_3) = \lfloor\log_2 n + 2\rfloor$
for $n \ge 3$, the general lower bound for $k \ge 4$, and $\mathrm{rb}([n], x_1+x_2+x_3=x_4) =
\lfloor\frac{1}{2}(n+7)\rfloor$ with odd-$n$ extremal uniqueness for $n \ge 5$) holds as stated.

### 1. Lemma 3.1 (`main.tex` lines 254–259): missing threshold $\ell(\ell - 1)/2 < n$

- **Source statement**: For $\ell \ge 2$, let $\{b_1, \dots, b_\ell\} \subseteq [n]$ with $b_i < b_{i+1}$
  and $\sum_{i=1}^\ell b_i \ge n$. Minimizing $b_\ell$ and then maximizing $b_1$ yields
  $b_1 = \lceil (2n - \ell(\ell - 1))/(2\ell) \rceil$.
- **Note**: Because $\{b_1, \dots, b_\ell\} \subseteq [n]$, we must have $b_1 \ge 1$. When
  $n \le \ell(\ell - 1)/2$ (while feasibility still holds whenever $\ell \le n$), the formula
  evaluates to $\le 0$. For instance, at $\ell = 3, n = 3$, the unique feasible subset
  $\{1, 2, 3\} \subseteq [3]$ has $b_3 = 3$ and $b_1 = 1$, whereas
  $\lceil (2\cdot 3 - 3\cdot 2)/(2\cdot 3) \rceil = 0 \ne 1$.
- **Lean witness**: `Papers.arxiv_1901_08613.lemma_three_one_counterexample` in
  [`Papers/arxiv_1901_08613/GeneralLowerBound.lean`](Papers/arxiv_1901_08613/GeneralLowerBound.lean)
  verifies `IsFeasibleTuple 3 3 (fun i ↦ i.1 + 1)`, `maxFirstFeasible 3 3 = 1`, and
  `Int.ceil ((2 * 3 - 3 * 2) / (2 * 3)) = 0`.
- **Amended statements**: `maxFirstFeasible_eq_max_one_minsThreshold` proves the sharp general
  identity $\max(1, \lceil (2n - \ell(\ell - 1))/(2\ell) \rceil)$ for all $2 \le \ell \le n$, and
  `maxFirstFeasible_eq_minsThreshold` / `maxFirstFeasible_eq_real_ceil` establish the source
  formula under the sharp condition $\ell(\ell - 1)/2 < n$. (In Theorem 3.2, $n \ge k(k-1)/2$ with
  $\ell = k - 2$ automatically satisfies $n > \ell(\ell - 1)/2$.)

### 2. Example 1.2 (`main.tex` line 140): four-color window claim

- **Source claim**: In the upper bound proof for $\mathrm{rb}([5], x_1 + x_2 = x_3) \le 4$, the text
  writes that any exact $4$-coloring of $[5]$ must use $4$ distinct colors on $\{1, 2, 3, 4\}$ or on
  $\{2, 3, 4, 5\}$.
- **Note**: An exact $4$-coloring of $[5]$ can assign distinct colors to $1$ and $5$ while
  repeating a color inside $\{2, 3, 4\}$, leaving only $3$ distinct colors on both $\{1, 2, 3, 4\}$
  and $\{2, 3, 4, 5\}$.
- **Lean witness**: `Papers.arxiv_1901_08613.exampleOneTwoCounterexample` ($1 \mapsto 0$,
  $2, 3 \mapsto 1$, $4 \mapsto 2$, $5 \mapsto 3$) and `exampleOneTwoCounterexample_isExact` /
  `exampleOneTwoCounterexample_cards_lt_four` in
  [`Papers/arxiv_1901_08613/Defs.lean`](Papers/arxiv_1901_08613/Defs.lean).
- **Amended proof**: `rainbowNumber_schurEq_three_five` checks $\{1, 2, 3\}$ and $\{1, 4, 5\}$: if
  neither is rainbow, $[5]$ has two distinct collision pairs and therefore at most $3$ colors.

### 3. Theorem 3.2 (`main.tex` line 320): proof-step bound $\ge n$ vs $> n$

- **Source proof step**: Line 320 states that any rainbow solution must contain at least $k - 1$
  elements strictly larger than $L$, and Lemma 3.1 implies that the sum of these elements exceeds $n$.
- **Note**: The non-color-$1$ elements satisfy $x \ge L$ (not $x > L$), at most one of the $k$
  elements of a rainbow solution can lie in $[1, L - 1]$ (giving $k - 2$ summands $\ge L$ on the
  left-hand side, rather than $k - 1$), and the partial sum of $\ell = k - 2$ elements $\ge L$ is
  only guaranteed to be $\ge n$ and can equal $n$. At $k = 4, n = 9$, $\ell = 2$ and $L = 4$ give
  $4 + 5 = 9 = n$.
- **Lean witness**: `Papers.arxiv_1901_08613.theorem_three_two_proof_sum_eq_n_witness` in
  [`Papers/arxiv_1901_08613/GeneralLowerBound.lean`](Papers/arxiv_1901_08613/GeneralLowerBound.lean).
- **Amended proof**: `not_hasRainbowSolution_lowerBoundColoring` adds the remaining summand
  $\ge 1$ on the left-hand side of $\sum_{i=1}^{k-1} s_i = s_k \le n$ to obtain strict contradiction
  $n + 1 \le \sum_{i=1}^{k-1} s_i = s_k \le n$.

### 4. Proposition 3.4 (`main.tex` lines 377, 390, 392): proof-step indices

- **Index range in Inequality `(*)` (line 390)**: Line 384 establishes the lower bound of
  Inequality `(*)` ($n - 2j + 3 \le s_{r - j - 1} \le n - j + 2$) for $2 \le j \le (n + 3)/4$,
  whereas line 390 evaluates it at $j = r - 3 = (n + 3)/2 > (n + 3)/4$. At $n = 7$ ($r = 8$),
  $r - 3 = 5 > 2 = (7 + 3)/4$ (`prop_three_four_ineq_star_index_witness`). Only the upper bound
  $s_{r - j - 1} \le n - j + 2$ is needed on line 390, and this upper bound holds for all
  $1 \le j \le r - 2$ directly from $s_{r - 2} = n + 1$ and $s_i < s_{i+1}$ (`ineq_star_upper`).
- **Tail identification in pairing argument (line 392)**: Line 392 partitions
  $[n + 2] = \{1\} \cup A \cup B \cup \{n - 1, n, n + 1, n + 2\}$ with $A = \{2, \dots, L\}$ and
  $B = \{L + 1, \dots, n - 2\}$, and then writes that the color count forces $c(n - 2) = r - 4$
  and $c(n - 1) = r - 3$. Since $n - 2 \in B$, the two remaining elements below $n + 1$ are
  $\{n - 1, n\}$, forcing $c(n - 1) = r - 4$ and $c(n) = r - 3$. Moreover, the subsequent
  $\{s_2 - 1, n - s_2 + 1\}$ step requires $s_2 \ge 3$ so $s_2 - 1 \in A$; for $s_2 = 2$,
  $c(n - 1) = r - 4 \ge 3$ directly makes $\{1, 2, n - 1, n + 2\}$ rainbow.
  - **Lean witness**: `propThreeFourLine392Witness` and `prop_three_four_line_392_counterexample` in
    [`Papers/arxiv_1901_08613/RainbowFourUnique.lean`](Papers/arxiv_1901_08613/RainbowFourUnique.lean)
    exhibit an ordered exact $7$-coloring of $[9]$ ($n = 7, r = 8$) satisfying every local premise
    of the pairing step ($s_1 = 2 \in A$ in 0-based colors, $s_5 = 8$, $s_6 = 9$, and non-rainbow
    $\{1, x, 7 - x, 8\}$ for each $x \in A$), while $n - 2 = 5 \in B$ has $c(5) = 1 < 3$ and
    $c(6) = 3 \ne 4$.
- **Minor cross-reference / indexing slips**: Lemma 2.3 (line 208) writes `$s_2 = m$` for `$s_1 = m$`;
  Proposition 3.4 (line 377) writes `$7 \le k \le n$` in the inductive hypothesis while invoking it at
  $k = 5$ on line 384; and Lemma 3.5 (line 402) cites Theorem 3.6 (written as "Proposition 3.6")
  instead of Proposition 3.4.

### Formalization Conventions

- Exact $r$-colorings `[n] → [r]` are modeled on `ℕ → Fin r` (`IsExactColoring n r c`), proven
  equivalent to subtype surjections `{x // 1 ≤ x ∧ x ≤ n} → {y // 1 ≤ y ∧ y ≤ r}` in
  `exists_surjective_Icc_iff_exists_isExactColoring`. Under 0-based `Fin r`, the color-ordering
  convention $s_1 < s_2 < \dots < s_r$ corresponds to `firstOcc n c 0 < ... < firstOcc n c (r - 1)`.
- Routine domain preconditions implicit in prose (`1 ≤ n`, `3 ≤ n`, `4 ≤ k`, `5 ≤ n`) are stated
  explicitly in Lean theorem signatures to avoid totalized arithmetic edge cases.

## Source & Attribution

- **Title**: Rainbow numbers of $[n]$ for $\sum_{i=1}^{k-1} x_i = x_k$
- **Authors**: Kean Fallon, Colin Giles, Hunter Rehm, Simon Wagner, Nathan Warnberg
- **Source**: [https://arxiv.org/abs/1901.08613](https://arxiv.org/abs/1901.08613) (`arXiv:1901.08613v3`,
  source file `main.tex` dated March 19, 2020; *Australasian Journal of Combinatorics* 77(1)
  (2020), 1–8)
- **Copyright**: Copyright © 2019–2020 Kean Fallon, Colin Giles, Hunter Rehm, Simon Wagner, and
  Nathan Warnberg (retained under CC BY 4.0)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)),
  provided without warranties (CC BY 4.0 Section 5).
- **Modification & Non-Endorsement Notice**: The Lean 4 formalization files
  ([`Papers/arxiv_1901_08613/Defs.lean`](Papers/arxiv_1901_08613/Defs.lean),
  [`Papers/arxiv_1901_08613/RainbowThree.lean`](Papers/arxiv_1901_08613/RainbowThree.lean),
  [`Papers/arxiv_1901_08613/GeneralLowerBound.lean`](Papers/arxiv_1901_08613/GeneralLowerBound.lean),
  [`Papers/arxiv_1901_08613/RainbowFourUnique.lean`](Papers/arxiv_1901_08613/RainbowFourUnique.lean))
  and documentation ([`README.md`](README.md), `## Formalization Notes`) are an AI-generated
  formalization adapted from the source article; no endorsement by the original authors or
  licensors is implied.

## Scope & Verification

- **Axioms and completeness**: All formalizable definitions, examples, lemmas, propositions,
  corollaries, and theorems in Sections 1–3 of `main.tex` are proved under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`) only, with zero `sorry`s and zero external axioms.
  Section 4 of the paper consists of concluding commentary and open questions.
- **Discrepancies and repairs**: Four minor statement/proof-step discrepancies identified during
  formalization (in Example 1.2, Lemma 3.1, Theorem 3.2, and Proposition 3.4) are recorded with
  compiling Lean witnesses and sharp amended statements in `## Formalization Notes`.

## Modules & Source Mapping

| Source section / result | Module | Key declarations (`Papers.arxiv_1901_08613.*`) |
|:--- |:--- |:--- |
| Section 1: equations, exact colorings, rainbow numbers, color ordering | [`Papers/arxiv_1901_08613/Defs.lean`](Papers/arxiv_1901_08613/Defs.lean) | `LinearEq`, `schurEq`, `IsSolution`, `HasSolution`, `IsExactColoring`, `IsRainbowSolution`, `HasRainbowSolution`, `rainbowNumber`, `IsExtremalColoring`, `firstOcc`, `IsOrderedColoring`, `existsUnique_perm_isOrderedColoring` |
| Observation 1.1, Example 1.2 | [`Papers/arxiv_1901_08613/Defs.lean`](Papers/arxiv_1901_08613/Defs.lean) | `le_rainbowNumber_of_exists_exact_not_hasRainbow`, `rainbowNumber_le_of_forall_exact_hasRainbow`, `exampleOneTwoColoring`, `rainbowNumber_schurEq_three_five`, `exampleOneTwoCounterexample` |
| Section 2: Lemma 2.1, Example 2.2, Lemma 2.3, Theorem 2.4 | [`Papers/arxiv_1901_08613/RainbowThree.lean`](Papers/arxiv_1901_08613/RainbowThree.lean) | `trailingZerosColoring`, `trailingZerosFinColoring`, `trailingZerosColoring_example_two_two`, `le_rainbowNumber_schurEq_three`, `natFloor_logb_two_add_two_le_rainbowNumber`, `two_mul_firstOcc_le_firstOcc_succ`, `two_pow_le_firstOcc`, `rainbowNumber_schurEq_three`, `rainbowNumber_schurEq_three_real` |
| Section 3 (part 1): Lemma 3.1, Theorem 3.2, Corollary 3.3 | [`Papers/arxiv_1901_08613/GeneralLowerBound.lean`](Papers/arxiv_1901_08613/GeneralLowerBound.lean) | `minsThreshold`, `minLastFeasible`, `maxFirstFeasible`, `maxFirstFeasible_eq_max_one_minsThreshold`, `maxFirstFeasible_eq_minsThreshold`, `lemma_three_one_counterexample`, `lowerBoundColoring`, `rainbowNumber_schurEq_ge_of_le`, `rainbowNumber_schurEq_ge`, `theorem_three_two_proof_sum_eq_n_witness`, `le_rainbowNumber_schurEq_four` |
| Section 3 (part 2): Proposition 3.4, Inequality `(*)`, Lemma 3.5, Theorem 3.6 | [`Papers/arxiv_1901_08613/RainbowFourUnique.lean`](Papers/arxiv_1901_08613/RainbowFourUnique.lean) | `extremalFourColoring`, `rainbowNumber_schurEq_four_odd`, `unique_ordered_extremal_schurEq_four`, `existsUnique_perm_extremal_schurEq_four`, `existsUnique_perm_isExtremalColoring_schurEq_four`, `ineq_star_upper`, `ineq_star_lower`, `rainbowNumber_schurEq_four_succ_le`, `rainbowNumber_schurEq_four`, `rainbowNumber_schurEq_four_real`, `prop_three_four_ineq_star_index_witness`, `prop_three_four_line_392_counterexample` |

## Building

```bash
lake build
```
