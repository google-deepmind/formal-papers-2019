# The Space Complexity of Mirror Games (`lipics-itcs-2019-36`)

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ITCS.2019.36`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sumegha Garg and Jon Schneider, *"The Space Complexity of Mirror Games"* (ITCS 2019, LIPIcs vol. 124, Art. 36).

## Source & Attribution

- **Title**: *The Space Complexity of Mirror Games*
- **Author(s)**: Sumegha Garg, Jon Schneider
- **Copyright**: Copyright © Sumegha Garg and Jon Schneider (retained under CC BY 3.0).
- **Source**: `lipics-itcs-2019-36`; DOI: https://doi.org/10.4230/LIPIcs.ITCS.2019.36; LIPIcs ITCS 2019
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Theorem & Definition Mapping

| Paper Reference | Formalized Declaration(s) | Module |
|---|---|---|
| Section 1–2 (Mirror game & bounded-memory strategies) | `AliceStrategy`, `BobStrategy`, `GameStatus`, `playRound`, `playRounds`, `AliceStrategy.IsWinning` | `Defs.lean` |
| Definition 2 (Eventown / Oddtown) | `IsOddEvenTown`, `IsEvenOddTown`, `IsModtown` | `Defs.lean` |
| Lemma 3 (Odd-Even-town bound `≤ N`) | `lemma3_oddEvenTown_card_le` | `SetFamilies.lean` |
| Corollary 4 (Even-Odd-town bound `≤ N + 1`, sharp `≤ N` for `N > 0`) | `corollary4_evenOddTown_card_le_add_one`, `corollary4_evenOddTown_card_le`, `corollary4_zero_counterexample` | `SetFamilies.lean` |
| Lemma 5 (`(p, L)`-Modtown prime bound `≤ ∑_{i ≤ |L|} C(N, i)`) | `lemma5_modtown_card_le`, `lemma5_modtown_card_le_mul_choose`, `lemma5_literal_typo_counterexample` | `SetFamilies.lean` |
| Theorem 6 (Grolmusz superpolynomial mod-composite set family) | `theorem6_grolmusz`, `theorem6_small_N_counterexample` | `Grolmusz.lean` |
| Definition 7 (Matching vector family) | `IsMatchingVectorFamily` (re-exporting `InformationTheory.IsMatchingVectorFamily`) | `Defs.lean` |
| Definition 8 (Covering collection) | `IsCovering` | `Defs.lean` |
| Lemma 9 (Covering collection lower bound) | `lemma9_covering_card_le`, `lemma9_covering_card_ge_div`, `covering_card_mul_ge_pow`, `covering_card_ge_two_rpow`, `covering_exponent_pos` | `SetFamilies.lean` |
| Corollary 10 (Covering collection for `p = 2`: `|𝒞| ≥ 2^{(log₂ 5 - 2) N - o(N)}`) | `corollary10_covering_two_card_ge`, `corollary10_covering_two_card_ge_littleO` | `SetFamilies.lean` |
| Lemma 12 (`occurringSets` is a covering collection) | `lemma12_occurring_isCovering` | `LowerBound.lean` |
| Lemma 13 (Set difference `|S₁ \ S₂|` of same-state sets is odd) | `lemma13_sdiff_odd` | `LowerBound.lean` |
| Claim 14 (At most `N` occurring sets per memory state for even `N > 0`) | `claim14_stateLabels_card_le` | `LowerBound.lean` |
| Theorem 1 & Theorem 11 (Deterministic `(1, 1)`-mirror game lower bound `(log₂ 5 - 2) N - o(N)`) | `theorem11_alice_space_lower_bound`, `theorem11_alice_space_lower_bound_littleO`, `theorem1_alice_space_lower_bound`, `exists_winning_aliceStrategy_linear_space` | `LowerBound.lean` |
| Section 4 (Randomized oracle strategies) | `OracleAliceStrategy`, `OracleAliceStrategy.toAliceStrategy`, `OracleAliceStrategy.winProb` | `Defs.lean` |
| Theorem 15 (`O(log N)`-space oracle strategy, win prob `≥ 1/N`) | `logSpaceOracleStrategy`, `theorem15_log_space_randomized_strategy` | `RandomizedLog.lean` |
| Definition 16 (Missing-`k`-numbers problem) | `SolvesMissingKNumbers` | `Defs.lean` |
| Lemma 17 (Deterministic `O(k log N)`-space missing-`k`-numbers algorithm) | `recoverFromPowerSums`, `recoverFromPowerSums_eq`, `missingKAlgorithm`, `lemma17_missingKNumbers` | `MissingNumbers.lean` |
| Theorem 18 (`O(√N (log N)²)`-space oracle strategy, win prob `≥ 1 - 2/N`) | `sqrtSpaceBits`, `sqrtSpaceBits_le`, `sqrtSpaceOracleStrategy`, `sqrtSimFails_card_le`, `theorem18_sqrt_space_randomized_strategy` | `RandomizedSupermartingale.lean`, `Randomized.lean` |
| Section 5 (Generalized `(a, b)`-mirror game) | `ABBobStrategy`, `ABAliceStrategy`, `ABGameStatus`, `playABRound`, `playABRounds`, `ABBobStrategy.IsWinning` | `Defs.lean` |
| Theorem 19 (`O(log N)`-space Bob strategy when `(b + 1) ∣ N`) | `bobLogSpaceStrategy`, `bobLogSpaceStrategy_isWinning`, `theorem19_bob_log_space_strategy` | `Generalized.lean` |
| Lemma 23 (Set difference `|S₁ \ S₂| mod p` for same-state sets in `(a, b)`-game) | `lemma23_ab_sdiff_mod` | `Generalized.lean` |
| Claim 24 (`(p, L)`-Modtown bound on same-state sets in `(a, b)`-game) | `abStateLabels_isModtown`, `claim24_ab_stateLabels_card_le`, `claim24_ab_stateLabels_card_le_mul_choose` | `Generalized.lean` |
| Theorem 21 (`Ω(N)` space lower bound for Bob when `p = a + b` is prime and `N mod p ∈ {a, ..., p - 1}`) | `theorem21_ab_bob_space_lower_bound`, `theorem21_ab_bob_space_omega`, `exists_winning_abBobStrategy_linear_space` | `Generalized.lean` |
| Theorem 20 (`Ω(N)` space lower bound for `(1, p - 1)`-mirror game) | `theorem20_one_p_sub_one_bob_space_omega` | `Generalized.lean` |
| Theorem 22 (Sublinear-space Bob strategy for composite `m ∤ N` yields `2^{Ω(N)}` matching vector families) | `theorem22_composite_mvf_explicit`, `theorem22_composite_mvf` | `Generalized.lean` |

## Upstream Library Declarations Reused

- **`CslibFrontier.Foundations.Combinatorics.SetFamily.Oddtown`**: `Fintype.card_le_of_odd_card_of_even_card_inter` (for Lemma 3 and Corollary 4).
- **`CslibFrontier.Foundations.Combinatorics.SetFamily.RayChaudhuriWilson`**: `Fintype.card_le_sum_choose_of_card_inter_mem` (for Lemma 5).
- **`CslibFrontier.Computability.Streaming.Basic`**: `Cslib.Streaming.Algorithm`, `Cslib.Streaming.Algorithm.SpaceLE` (for Definition 16 and Lemma 17).
- **`PaperLib.InformationTheory.Coding.MatchingVectorCode`**: `InformationTheory.IsMatchingVectorFamily`, `InformationTheory.isMatchingVectorFamily_iff` (for Definition 7 and Theorem 22).
- **`TauCeti.Combinatorics.Enumerative.PerfectMatching`**: `TauCeti.PerfectMatching`, `TauCeti.card_perfectMatching`, `TauCeti.PerfectMatching.partnerEquiv`, `TauCeti.PerfectMatching.congr`, `TauCeti.PerfectMatching.restrict` (for Theorems 15 and 18).
- **`TauCeti.RingTheory.Polynomial.PrescribedPowerSums` / `TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonIdentities`**: `TauCeti.newtonCoeff`, `TauCeti.newtonPolynomial`, `Multiset.mul_esymm_eq_sum` (for Lemma 17).
- **`Mathlib.NumberTheory.Bertrand`**: `Nat.exists_prime_lt_and_le_two_mul` (for Lemma 17).

## Formalization Notes

1. **Corollary 4 at `N = 0` (`Papers.lipics_itcs_2019_36.corollary4_zero_counterexample`)**:
   Corollary 4 in the paper states `|ℱ| ≤ N` for an Even-Odd-town family on `[N]`. When `N = 0`, the empty set `∅` has even cardinality `0`, so the singleton family `{∅}` satisfies the Even-Odd-town conditions vacuously with `|ℱ| = 1 > 0`. For every `N > 0`, the sharp bound `|ℱ| ≤ N` holds unconditionally (`Papers.lipics_itcs_2019_36.corollary4_evenOddTown_card_le`), which we use directly in Claim 14 (`claim14_stateLabels_card_le`, proving `|𝒰_x| ≤ N`) and Theorem 11; for all `N : ℕ`, the weaker `≤ N + 1` bound holds (`Papers.lipics_itcs_2019_36.corollary4_evenOddTown_card_le_add_one`).

2. **Lemma 5 literal binomial typo (`Papers.lipics_itcs_2019_36.lemma5_literal_typo_counterexample`)**:
   The printed statement of Lemma 5 writes `m ≤ ∑_{i = 0}^{s} C(N, s)` (summing `C(N, s)` with fixed `s` rather than `C(N, i)`), instead of the Babai–Frankl–Deza–Frankl–Singhi bound `m ≤ ∑_{i = 0}^{s} C(N, i)` (for `s = |L|`). When `|L| > N`, the printed sum `∑_{i = 0}^{s} C(N, s)` vanishes because `C(N, s) = 0`: specifically, `Papers.lipics_itcs_2019_36.lemma5_literal_typo_counterexample` witnesses `N = 3, p = 5, L = {0, 1, 3, 4}` (`s = 4 > N`), where `ℱ = {{0, 1}}` is a `(5, L)`-Modtown of size `1 > ∑_{i = 0}^{4} C(3, 4) = 0`. We formalize both the true sum bound (`Papers.lipics_itcs_2019_36.lemma5_modtown_card_le`) and the `(s + 1) * C(N, s)` corollary (`Papers.lipics_itcs_2019_36.lemma5_modtown_card_le_mul_choose`), which carries the sharp monotonicity hypothesis `2 * L.card ≤ N` (since `C(N, i)` is only increasing up to `N / 2`). In `Papers.lipics_itcs_2019_36.Generalized`, Claim 24 proves both the unconditional `(N + 1) ^ (p - 1)` bound used in Theorem 21 (`claim24_ab_stateLabels_card_le`, via `lemma5_modtown_card_le`) and the verbatim bound `p * C(N, p - 1)` for all `1 ≤ r` matching `r ∈ [n]` with no extra `N`-threshold (`claim24_ab_stateLabels_card_le_mul_choose`, handling `N < 2 * (p - 1)` via `r = 1` and `C(N, p) ≤ C(N, p - 1)`).

3. **Theorem 6 threshold for small `N` (`Papers.lipics_itcs_2019_36.theorem6_small_N_counterexample`)**:
   Grolmusz's theorem (Theorem 6) gives a `(k, {1, ..., k - 1})`-Modtown family (i.e., `IsModtown k (Finset.univ.erase 0) ℱ`, where `k ∣ |B|` for all `B ∈ ℱ` and `k ∤ |B₁ ∩ B₂|` for distinct `B₁, B₂ ∈ ℱ`) of size `≥ exp(c · (log N)^r / (log log N)^{r - 1})` for composite `k` with `r ≥ 2` distinct prime factors and all sufficiently large `N` (asymptotically in `N`). Without an explicit threshold `N ≥ N₀`, the bound fails at small `N` (as witnessed at `N = 3, k = 6` by `Papers.lipics_itcs_2019_36.theorem6_small_N_counterexample`). Our `Papers.lipics_itcs_2019_36.theorem6_grolmusz` proves the full unconditional asymptotic statement `∃ c > 0, ∃ N₀, ∀ N ≥ N₀, ...` directly via the Barrington–Beigel–Rudich modular polynomial construction and elementary symmetric polynomial linearization.

4. **Theorem 18 adaptive-Bob supermartingale proof (`Papers.lipics_itcs_2019_36.sqrtSimFails_card_le`)**:
   The proof sketch of Theorem 18 in the paper treats Bob's moves as if they were non-adaptively fixed or greedy-smallest; against a fully adaptive deterministic Bob strategy `B : List (Fin N) → Fin N`, conditioning on Bob hitting the currently unmatched "poison" element `w` correlates the remaining matching with `B`'s past choices. We prove Theorem 18 against *every* deterministic adaptive Bob strategy `B` via an exact backward-inductive supermartingale count (`Papers.lipics_itcs_2019_36.sqrtSimFails_card_le`) over `(w, M_rest, X)`, obtaining the explicit unconditional failure bound `≤ 2 / N` (win probability `≥ 1 - 2 / N`) with concrete space budget `sqrtSpaceBits N ≤ 17 * √N * (⌈log₂ N⌉)²`.

5. **Partial final turn in the `(a, b)`-mirror game (`Papers.lipics_itcs_2019_36.Defs`)**:
   When `(a + b) ∤ N`, a partial final turn can leave fewer than `a` (for Alice) or fewer than `b` (for Bob) remaining elements. In `playABRound`, if Alice's remaining unsaid set has size `remA < a` (with `0 < remA`), Alice is required to play `min a remA = remA` disjoint elements (returning `.aliceLost` otherwise), and if Bob's remaining unsaid set has size `0 < remB < b`, Bob is required to play `min b remB = remB` disjoint elements (returning `.bobLost` otherwise). This partial-turn rule is relied upon in `lemma23_ab_sdiff_mod` (and hence in Claim 24 and Theorems 20–22), while every full round `r ≤ ⌊N / (a + b)⌋` before any partial turn has exact cardinality `(a + b) * r` in `said`.

6. **Bounded-memory strategy signatures and Theorem 22 residue range (`Papers.lipics_itcs_2019_36.Defs`, `Papers.lipics_itcs_2019_36.Generalized`)**:
   Following Section 2.1 of the paper directly, a bounded-memory strategy is specified by an initial state `s₀ ∈ Fin (2 ^ m)`, a turn-indexed memory transition `f : [N] × [2^m] × [N] → [2^m]` (`transition`), and a state-only move selector `g : [2^m] → [N]` (`AliceStrategy.move : Fin (2 ^ m) → Fin N`, and analogously `ABBobStrategy.move : Fin (2 ^ m) → Finset (Fin N)` after updating Bob's state via `transition`). In `theorem22_composite_mvf`, the residue parameter `k` satisfies `0 < k < m` so that `N % m = k` corresponds to the non-vacuous nonzero congruence classes modulo `m`.

7. **State-space bit-width vs. `SPACE(m)`/`RSPACE(m)` complexity for upper bounds (`Papers.lipics_itcs_2019_36.RandomizedLog`, `Papers.lipics_itcs_2019_36.MissingNumbers`, `Papers.lipics_itcs_2019_36.Randomized`, `Papers.lipics_itcs_2019_36.Generalized`)**:
   Sections 2.1, 4, and 5 of the paper distinguish strategies *computable in memory `m`* (where `transition` and `move` are computable in `SPACE(m)` or `RSPACE(m)`) from strategies *weakly computable in memory `m`* (arbitrary functions on `[2^m]`). Our types `AliceStrategy`, `ABBobStrategy`, `OracleAliceStrategy`, and `Cslib.Streaming.Algorithm.SpaceLE` bound only the memory-state bit-width (`Fin (2 ^ m)` or `Fintype.card σ ≤ 2 ^ s`) without imposing a Turing-machine `SPACE(m)` or `RSPACE(m)` work-tape complexity constraint on `transition`, `move`, or `step`/`output`. For all lower bounds (Theorems 1, 11, 20, 21, and 22), this matches the stronger *weakly computable* model of the paper. For the upper bounds—Theorem 15 (`logSpaceOracleStrategy`, `theorem15_log_space_randomized_strategy`), Lemma 17 (`missingKAlgorithm`, `lemma17_missingKNumbers` via `SpaceLE`), Theorem 18 (`sqrtSpaceOracleStrategy`, `theorem18_sqrt_space_randomized_strategy`), and Theorem 19 (`bobLogSpaceStrategy`, `bobLogSpaceStrategy_isWinning`, `theorem19_bob_log_space_strategy`)—the space bounds are formalized at the state-space bit-width level with explicit strategy/algorithm definitions (note also that `sqrtSpaceOracleStrategy` uses `noncomputable` Lean encodings `encSqrtState`/`decSqrtState` and `bertrandPrime` rather than an explicit Turing-machine implementation).
