# Distributed Pattern Formation in a Ring (`arXiv:1905.08856`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete Lean 4 formalization of *Distributed Pattern Formation in a Ring* by Anne-Laure Ehresmann, Manuel Lafond, Lata Narayanan, and Jaroslav Opatrny (`arXiv:1905.08856`). Every compiled definition, algorithm, lemma, theorem, and corollary in `main.tex`—covering two-colour pattern formation for both even and odd numbers of blocks, the sharp termination-time bound and agent-model lower bound, multi-colour Problems P1 and P3, and the restricted lower-bounded Problem P2—is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Distributed Pattern Formation in a Ring*
- **Author(s)**: Anne-Laure Ehresmann, Manuel Lafond, Lata Narayanan, Jaroslav Opatrny
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1905.08856 (`arXiv:1905.08856v1`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_1905_08856` and are re-exported by `Papers/arxiv_1905_08856.lean`:

- `Papers/arxiv_1905_08856/Model.lean` — Ring and block configurations (`Block`, `Config`, `TwoColour`), cyclic block geometry (`shiftBlock`, `nextBlock`, `prevBlock`, `relOffset`, `AdjacentOrSame`), collision-free local agent movement (`applyPerm`, `IsLocalMove`), Problems P1–P3 (`IsValidP1`/`SatisfiesP1`, `IsValidP2`/`SatisfiesP2`, `IsValidP3`/`SatisfiesP3`), order-preserving block sorting (`sortBlockPerm`), window swaps (`swapWindowInvolution`), and parallel round composition (`roundPerm`).
- `Papers/arxiv_1905_08856/TwoColourAlgo.lean` — Two-colour Algorithms 1 and 2 (`algo1WindowPerm`, `algo2RoundPerm`, `algo2Step`, `algo2RunFrom`, `algo2Run`), exact per-window count updates, Lemma 2.1 (`lemma_order_preserving`), linear order preservation, and rotational equivariance.
- `Papers/arxiv_1905_08856/TwoColourInvariants.lean` — Cumulative surplus (`cumSurplus`, `maxCumSurplus`), Lemma 2.2 (`lemma_excess`), Lemma 2.3 (`HasNonNegSuffix`, `lemma_nonneg_suffix`), Lemma 2.4 (`lemma_invariant`), Corollary 2.1 (`corollary_no_wrap_swap`), and suffix potential monotonicity.
- `Papers/arxiv_1905_08856/TwoColourTermination.lean` — Destination blocks (`destBlock`), sorted blue-agent positions (`bluePositions`, `bluePosAt`, `blueBlockAt`), displacement and distance potential (`displacement`, `configDist`), Lemma 2.5 (`lemma_potential_properties`), Lemma 2.6 for even and odd `k` (`lemma_displ`, `lemma_displ_odd`), general excess-`d` termination (`cappedRunFrom_terminates_excess`), and Theorem 2.1 (`theorem_termination`, `theorem_termination_odd`).
- `Papers/arxiv_1905_08856/TimeBound.lean` — Blue-agent groups (`blueGroup`, `blueGroupCount`), cooperativeness (`IsCooperative`), Lemma 2.7 (`lemma_cooperative`), Theorem 2.2 (`theorem_time_bound`), and Corollary 2.2 (`corollary_homogeneous_upper`, `corollary_homogeneous_lower`).
- `Papers/arxiv_1905_08856/MultiColourAlgo.lean` — Canonical in-block pattern rearrangement (`rearrangeBlockPerm`), Algorithm 3 (`firstMismatch`, `algo3SwapPerm`, `algo3WindowPerm`), Algorithm 4 (`algo4RoundPerm`, `algo4Step`, `algo4RunFrom`, `algo4Run`), collision-free local-move soundness (`algo4RoundPerm_isLocalMove`), and exact per-block count coupling with the two-colour algorithm (`projColour`, `algo4RunFrom_projColour_blueCount`).
- `Papers/arxiv_1905_08856/MultiColour.lean` — Theorem 3.1 for Problems P1 and P3 (`theorem_termination_q_P1`, `theorem_termination_q_P3`) and Theorem 3.2 for restricted Problem P2 (`theorem_termination_lower_bounded`, `theorem_termination_lower_bounded_algo2`).
- `Papers/arxiv_1905_08856/Witnesses.lean` — Unconditional non-degenerate joint non-vacuity witnesses (`witness_two_colour_even`, `witness_two_colour_odd`, `witness_homogeneous`, `witness_multi_colour_P1_P3`, `witness_multi_colour_P2`).

## Paper-to-Lean Mapping

Every compiled item in `main.tex` maps 1:1 to declarations in `namespace Papers.arxiv_1905_08856`:

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Section 1.1: Model & Problems P1–P3 (L122–180) | `Config`, `Block`, `applyPerm`, `IsLocalMove`, `IsValidP1`, `SatisfiesP1`, `IsValidP2`, `SatisfiesP2`, `IsValidP3`, `SatisfiesP3` |
| Algorithm 1 (, L270–280) | `algo1WindowPerm`, `cappedWindowPerm` |
| Algorithm 2 (, L293–305) | `algo2RoundPerm`, `algo2Step`, `algo2RunFrom`, `algo2Run`, `algo2RoundPerm_isLocalMove` |
| Lemma 2.1 (, L316–319) | `CyclicOrder`, `lemma_order_preserving` |
| Definitions 2.1 & 2.2 (L336–343) | `cumSurplus`, `maxCumSurplus` |
| Lemma 2.2 (, L348–350) | `lemma_excess`, `exists_maxCumSurplus_eq_total` |
| Lemma 2.3 (, L364–369) | `HasNonNegSuffix`, `lemma_nonneg_suffix` |
| Lemma 2.4 (, L380–387) | `lemma_invariant`, `hasNonNegSuffix_cappedRunFrom` |
| Corollary 2.1 (, L414–419) | `corollary_no_wrap_swap` |
| Lemma 2.5 (, L434–443) | `displacement`, `configDist`, `lemma_potential_properties` |
| Lemma 2.6 (, L465–470) | `lemma_displ`, `lemma_displ_odd` (Section 2.3 odd `k`) |
| Theorem 2.1 (, L489–494) | `theorem_termination`, `theorem_termination_odd` (Section 2.3 odd `k`) |
| Lemma 2.7 (, L516–518) | `blueGroup`, `blueGroupCount`, `IsCooperative`, `lemma_cooperative` |
| Theorem 2.2 (, L561–564) | `theorem_time_bound` |
| Corollary 2.2 (, L576–578) | `corollary_homogeneous_upper`, `corollary_homogeneous_lower` |
| Algorithm 3 (, L631–648) | `firstMismatch`, `algo3SwapPerm`, `rearrangeBlockPerm`, `algo3WindowPerm` |
| Algorithm 4 (, L657–668) | `algo4RoundPerm`, `algo4Step`, `algo4RunFrom`, `algo4Run`, `algo4RoundPerm_isLocalMove` |
| Theorem 3.1 (, L680–694) | `theorem_termination_q_P1`, `theorem_termination_q_P3` |
| Theorem 3.2 (, L716–726) | `theorem_termination_lower_bounded`, `theorem_termination_lower_bounded_algo2` |
