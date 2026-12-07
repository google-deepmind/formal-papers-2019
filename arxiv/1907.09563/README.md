# Minimization of Visibly Pushdown Automata is NP-Complete (`arXiv:1907.09563`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Olivier Gauwin, Anca Muscholl, and Michael Raskin,
*"Minimization of visibly pushdown automata is NP-complete"* (`arXiv:1907.09563`,
DOI `10.23638/LMCS-16(1:14)2020`).

All theorems in this package — including the NP-completeness of both `MinVPA` (Theorem 1)
and `MinImmersion` (Theorem 2), the polynomial-time reduction `MinImmersion ≤_p MinVPA`
(Proposition 1), the polynomial-time equivalence decision procedure
for deterministic visibly pushdown automata (Alur–Madhusudan), Figure 1's non-uniqueness and
size-3 minimality example, Remark 1, and the full Section 3 reduction from
`ThreeColoring` — are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

During formalization, we identified three subtle discrepancies in the literal statement of the
Section 3 construction (`main.tex:538-575, 700-714, 784-792, 816-819`). We formalize compiling
disproof theorems for all three under standard Lean axioms (alongside standing-hypothesis and
non-vacuity witnesses) in `Papers/arxiv_1907_09563/SourceSection3Audit.lean`, and prove the repaired Section 3 lemmas
and full polynomial-time reduction `ThreeColoring ≤_p MinImmersion` in `Papers/arxiv_1907_09563/RepairedReduction.lean`
and `Papers/arxiv_1907_09563/RepairedReductionPoly.lean`; see [Formalization Notes](#formalization-notes) below.

## Source & Attribution

- **Title**: *Minimization of visibly pushdown automata is NP-complete*
- **Author(s)**: Olivier Gauwin, Anca Muscholl, Michael Raskin
- **Copyright**: Copyright © 2019–2020 Olivier Gauwin, Anca Muscholl, Michael Raskin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1907.09563 (`arXiv:1907.09563v3`, LMCS 2020 manuscript dated Feb. 13, 2020); DOI: https://doi.org/10.23638/LMCS-16(1:14)2020
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_1907_09563` and are re-exported by
`Papers/arxiv_1907_09563.lean`.

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_1907_09563/VPA.lean` | Visibly pushdown alphabets (`VPSymbol`), nondeterministic and deterministic VPAs (`VPA`, `DVPA`), operational semantics, stack canonicalization `|Γ| ≤ |Q|·|Σ_c|` (Chervet–Walukiewicz), padding, completion, and symmetric-difference product DVPA. |
| `Papers/arxiv_1907_09563/FinVPA.lean` | Executable finite DVPA representation (`FinDVPA`), polynomial-time well-formedness, canonical bit-string encoding (`encFinDVPA`, `encMinVPA`), and the decision problem `MinVPA`. |
| `Papers/arxiv_1907_09563/Immersion.lean` | Deterministic partial transition graphs (`TransitionGraph`), sub-DFAs (`SubDFA`), immersions (`Immersion`, `IsMinimalImmersion`), Figure 1 (`a⁺`, `a*b`) minimal non-isomorphic size-3 immersions, executable `FinDFA`, and `MinImmersion`. |
| `Papers/arxiv_1907_09563/UnaryCycles.lean` | Simple `0`-cycle calculus (`IsZeroCycle`, `IsSimpleZeroCycle`, `zeroCycleFinset`), Remark 1 (`rem_unary`, `rem_unary_general`), `IsPeriodVertex`, and the generic dispatch-plus-counting transition graph (`dispatchCountingGraph`). |
| `Papers/arxiv_1907_09563/VPAEquivalence.lean` | Well-nested summary reachability (`WellNestedReach`, `StateReach`), polynomial-time fixed-point summary/reachability closure, and the sound-and-complete equivalence checker `dvpaEquivBool` (Alur–Madhusudan). |
| `Papers/arxiv_1907_09563/MinVPANP.lean` | Polynomial-time computability of `dvpaEquivBool` (`computableInPolyTime_dvpaEquivBool`) and proof that `MinVPA ∈ NP` (`MinVPA_mem_NP`). |
| `Papers/arxiv_1907_09563/ImmersionToVPA.lean` | Semantic bijection `immersion_iff_dvpa` between `k`-state immersions and `(k+2)`-state DVPAs for `⋃ i, c_i L_i r`, polynomial-time reduction `prop_minImmersion_to_minVPA`, and `MinImmersion_mem_NP`. |
| `Papers/arxiv_1907_09563/SourceSection3Audit.lean` | Literal Section 3 definitions (`LiteralPVertex`, `SourceSection3Params`, `sourceLang`), standing-hypothesis verification, non-vacuity witness on `K₃` (`k3_literal_immersion_witness`), and compiling disproof theorems for the three Section 3 subtleties. |
| `Papers/arxiv_1907_09563/RepairedReduction.lean` | Repaired binary-alphabet construction (`repK`, `repM`, `repPeriod`, `repBound`, `repairedLangs`) using `K = n + 3` periods whose pairwise LCMs exceed `repBound n` and per-vertex counting cycles, proving `repaired_lem_disjoint_cycles`, `repaired_lem_cycles`, and `repaired_lem_red`. |
| `Papers/arxiv_1907_09563/RepairedReductionPoly.lean` | Executable binary `FinDFA` construction (`repairedFinDFA`, `threeColoringToMinImmersion`), correctness (`mem_threeColoring_iff_threeColoringToMinImmersion`), and polynomial-time computability (`polyTimeReducible_threeColoring_minImmersion`). |
| `Papers/arxiv_1907_09563/MainResults.lean` | Headline theorems `minImmersion_npHard`, `minImmersion_npComplete`, `minVPA_npHard`, `minVPA_npComplete`, and concrete YES/NO non-vacuity witnesses for `MinImmersion` and `MinVPA` based on Figure 1. |

## Source-to-Lean Index

| Source item (`main.tex`, `arXiv:1907.09563v3`) | Lean declaration(s) in `Papers.arxiv_1907_09563` |
| :--- | :--- |
| VPA & deterministic VPA definitions (`main.tex:245-298`) | `VPSymbol`, `VPAConfig`, `VPA`, `DVPA`, `DVPA.toVPA`, `DVPA.toVPA_isDeterministic` |
| Stack-alphabet bound `|Γ| ≤ |Q|·|Σ_c|` (`main.tex:307-308`) | `DVPA.canonicalStack`, `DVPA.canonicalStack_language` |
| Problem `MinVPA` (`main.tex:311-317`) | `FinDVPA`, `encMinVPA`, `MinVPA`, `mem_MinVPA_iff_exists_le` |
| DVPA equivalence in `P` & `MinVPA ∈ NP` (`main.tex:327-328`) | `dvpaEquivBool`, `dvpaEquivBool_eq_true_iff`, `computableInPolyTime_dvpaEquivBool`, `MinVPA_mem_NP` |
| Theorem 1: `MinVPA` is NP-complete (`main.tex:322-324`) | `minVPA_npHard`, `minVPA_npComplete` |
| Sub-DFAs & immersions (`main.tex:344-363`) | `TransitionGraph`, `SubDFA`, `Immersion`, `IsMinimalImmersion` |
| Figure 1 (`a⁺`, `a*b`): non-unique minimal immersions of size 3 (`main.tex:365-437`) | `fig1Immersion4`, `fig1Immersion3a`, `fig1Immersion3b`, `fig1_no_immersion_le_two`, `fig1Immersion3a_isMinimal`, `fig1Immersion3b_isMinimal`, `fig1Immersion3a_not_iso_3b`, `fig1MinImmersion_mem`, `fig1MinImmersion_not_mem`, `fig1MinVPA_mem`, `fig1MinVPA_not_mem` |
| Problem `MinImmersion` (`main.tex:439-444`) | `FinDFA`, `MinImmersionInstance`, `encMinImmersion`, `MinImmersion` |
| Proposition 1 (`main.tex:447-497`) | `immersionToVPALang`, `immersion_iff_dvpa`, `minImmersionToMinVPA`, `mem_MinImmersion_iff_minImmersionToMinVPA`, `computableInPolyTime_minImmersionToMinVPA`, `prop_minImmersion_to_minVPA` |
| `MinImmersion ∈ NP` (`main.tex:503`) | `MinImmersion_mem_NP` |
| Remark 1 (`main.tex:695-698`) | `rem_unary_general`, `rem_unary` |
| Lemma 1 (`main.tex:705-714`) | `repaired_lem_cycles` (with literal `p`-vertex note in `SourceSection3Audit.lean`) |
| Lemma 2 (`main.tex:784-792`) | `repaired_lem_disjoint_cycles` (with literal `E = ∅` note in `SourceSection3Audit.lean`) |
| Lemma 3 (`main.tex:816-819`) | `repaired_lem_red` (with literal forward-direction note in `SourceSection3Audit.lean`) |
| Theorem 2: `MinImmersion` is NP-complete (`main.tex:844-846`) | `polyTimeReducible_threeColoring_minImmersion`, `minImmersion_npHard`, `minImmersion_npComplete` |

## Upstream Libraries Reused

- **Mathlib**: `Language`, `DFA`, `Fintype`, `Finset`, `Nat.Prime`, `Nat.Coprime`, `Nat.lcm`,
  `Nat.gcd`, `SimpleGraph`, and polynomial/algebraic lemmas.
- **CslibFrontier**: `Cslib.Complexity.NP`, `Cslib.Complexity.PolyTimeReducible`,
  `Cslib.Complexity.NPHard`, `Cslib.Complexity.NPComplete`, `Cslib.Complexity.NPHard.trans`,
  `Cslib.Complexity.PolyTimeReducible.mem_NP`, `Cslib.Complexity.Graph`,
  `Cslib.Complexity.ThreeColoring`, `Cslib.Complexity.ThreeColoring_npHard`,
  `Turing.MultiTapeTM.ComputableInPolyTime` (and its combinators over `encPair`, `encNat`,
  `encUnary`, `encList`, `encBool`).

## Formalization Notes

During the formalization of Section 3 (`main.tex`, `arXiv:1907.09563v3`),
three subtleties arose in the literal statements of the reduction from 3-colorability to
`MinImmersion`. Each subtlety is witnessed by a compiling theorem under standard Lean axioms in
`Papers/arxiv_1907_09563/SourceSection3Audit.lean`, and all downstream results — including
Lemma 1, Lemma 2, Lemma 3, `minImmersion_npComplete`, and
`minVPA_npComplete` — are proved unconditionally via the repaired binary-alphabet construction in
`Papers/arxiv_1907_09563/RepairedReduction.lean` and `Papers/arxiv_1907_09563/RepairedReductionPoly.lean`.

1. **Literal definition of `p`-vertex (`main.tex:700-714`)**:
   At `main.tex:700-703`, a vertex `s` of a transition graph `A` over `{0, 1}` is defined to be
   a `p`-vertex if there is a sub-DFA of `A` with initial state `s` accepting `1 (0^p)*`
   (`Papers.arxiv_1907_09563.LiteralPVertex`). Because `A` is deterministic and any word
   starting with `0` is outside `1 (0^p)*`, a vertex `s` that has an outgoing `0`-transition into
   a state with any nonempty `0`-reachable accepting path cannot satisfy `LiteralPVertex` unless
   every `0`-transition from `s` avoids all accepting states; in particular, if `s` lies on a
   `0`-cycle `C` of length `c ≥ 1` and `s` has a `1`-transition accepting `1 (0^p)*`, then `s`
   actually accepts `0^c 1 (0^p)*` as well (or equivalently, the `1`-successor `t` of `s` accepts
   `(0^p)*` rather than `s` accepting `1 (0^p)*` with no `0`-loops). More sharply, if `s` lies on
   a `0`-cycle and `s` satisfies `LiteralPVertex`, then reading `0^c` returns to `s` and hence
   `0^c 1` is accepted by the same sub-DFA, contradicting `0^c 1 ∉ 1 (0^p)*`. This is proved
   unconditionally in:
   - `Papers.arxiv_1907_09563.not_literalPVertex_of_isZeroCycle`
   - `Papers.arxiv_1907_09563.not_literalPVertex_on_zeroCycle`

   The intended condition — that the `1`-successor of `s` is the initial state of a sub-DFA
   accepting `(0^p)*` (`Papers.arxiv_1907_09563.IsPeriodVertex`) — matches the usage throughout
   the proofs of Lemma 1 and Lemma 2.

2. **Empty-edge case in Lemma 2 (`main.tex:784-792`)**:
   Item 2 of Lemma 2 states that `V₂` consists of one `p`-cycle for each
   `p ∈ P = {p₁, p₂, p₃, q₁, q₂}`. When the input graph has no edges (`E = ∅`), no language `L_i`
   ever transitions to a `q₂`-cycle, so every minimal immersion omits the `q₂`-cycle altogether.
   This is witnessed on the edgeless 2-vertex graph (`edgelessParams2`, `n = 2`, `m = 6`,
   `P = {17, 19, 23, 29, 31}`, `N = 137`, where every minimal immersion has exact size `k = 94`
   and contains no simple cycle of length divisible by `q₂ = 31`) in:
   - `Papers.arxiv_1907_09563.literal_disjointCycles_no_q2_of_empty_edges`

3. **Forward direction of literal Lemma 3 when two non-adjacent vertices share a color (`main.tex:538-575, 816-819`)**:
   In the literal construction (`main.tex:548-574`), for each ordered pair `(j, k)` with `j ≠ k`,
   the odd dispatch position `⟨j, k⟩` has a `1`-transition in `A_i` to the `q₁`-cycle when `i = j`,
   to the `q₁`-cycle when `i = k` and `{i, j} ∉ E`, to the `q₂`-cycle when `i = k` and `{i, j} ∈ E`,
   and **no** `1`-transition when `i ∉ {j, k}`. Consequently, if two distinct non-adjacent vertices
   `u ≠ v` share a dispatch cycle `C_α` (as required in the forward direction of Lemma 3 whenever
   `n ≥ 4`), then at any odd position `⟨u, w⟩` with `w ∉ {u, v}`, `A_u` requires a `1`-transition
   to the `q₁`-cycle while `A_v` requires **no** `1`-transition (since `v ∉ {u, w}`), yet both
   `A_u` and `A_v` accept `1 (0^{q₁})*` from their own slots and therefore must include the
   `q₁`-cycle's entry state in their accepting sets `F_u` and `F_v`. Sharing the same deterministic
   dispatch cycle forces `A_v` to take that `1`-transition into `F_v`, falsely accepting
   `0^{⟨u, w⟩} 1 (0^{q₁})* ∉ L_v`.

   We verify all standing hypotheses of Section 3 (`n = 10`, `G₁₀ = (Fin 10, {{0, 1}})`, `m = 182`,
   `P = {31, 37, 41, 43, 47}`, `N = 745`, `6n² = 600 < N < 900 = 9n²`, all five primes `> 3n = 30`
   and coprime to `m = 182`) in `Papers.arxiv_1907_09563.counterexampleParams10_standingHyps`,
   confirm non-vacuity of the literal construction on `G = K₃` (where every color class is a
   singleton, yielding an immersion of exact size `N = 125`) in
   `Papers.arxiv_1907_09563.k3_literal_immersion_witness`, and prove unconditionally that `G₁₀`
   is 3-colorable yet admits no immersion of size `≤ 745` for the literal family `sourceLang` in:
   - `Papers.arxiv_1907_09563.literal_lem_red_counterexample`

4. **Repaired binary-alphabet Section 3 construction (`Papers/arxiv_1907_09563/RepairedReduction.lean`, `Papers/arxiv_1907_09563/RepairedReductionPoly.lean`)**:
   To preserve the binary alphabet `Σ = {0, 1}` while allowing non-adjacent vertices of the same
   color to share a dispatch cycle without spurious acceptance, we give each vertex `i ∈ Fin n`
   its own counting cycle of period `a_i = repPeriod n (3 + i)` (alongside the three global
   dispatch-alignment periods `p₁, p₂, p₃ = repPeriod n 0, 1, 2`), with `K = repK n = n + 3`,
   dispatch length `m = repM n = 2 (1 + n + n² + 2 K²) + 2`, counting periods
   `repPeriod n t = 4 K m + 2 (t + 1)` (`0 ≤ t < K`), and size bound
   `repBound n = 3 m + 4 K² m + K (K + 1)`.
   Each vertex `i` accepts `1 (0^{a_i})*` at its dedicated even vertex slot `vertexSlot i` and at
   each incident unordered edge slot `edgeSlot n u v` (`u < v`, `{u, v} ∈ E`), while setting
   `F_i` to contain only the entry states of `{p₁, p₂, p₃, a_i}`. Because vertices `u ≠ v` in the
   same color class have disjoint accepting sets on `{a_0, …, a_{n-1}}`, `A_v` safely ignores the
   `1`-transition out of `vertexSlot u` (which enters the `a_u`-cycle, whose entry state is not
   in `F_v`), while at an edge slot `edgeSlot n u v` (`{u, v} ∈ E`) two adjacent vertices `u` and
   `v` cannot share a dispatch cycle because their `1`-transitions must enter distinct counting
   cycles `a_u ≠ a_v`. Using these explicitly computable arithmetic-progression periods (requiring
   no primality search, yet guaranteeing `repBound n < lcm m (repPeriod n t)` and
   `repBound n < lcm (repPeriod n t₁) (repPeriod n t₂)` for `t₁ ≠ t₂`),
   `repaired_lem_disjoint_cycles`, `repaired_lem_cycles`, `repaired_lem_red`, and
   `polyTimeReducible_threeColoring_minImmersion` establish the full NP-completeness of
   `MinImmersion` and `MinVPA` cleanly in polynomial time.
