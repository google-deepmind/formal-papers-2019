# Formalization of `arXiv:1905.02110`

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **On the Entanglement Cost of One-Shot Compression** by Shima Bab Hadiashar and Ashwin Nayak.

## Source & Attribution

- **Title**: *On the Entanglement Cost of One-Shot Compression*
- **Author(s)**: Shima Bab Hadiashar, Ashwin Nayak
- **Copyright**: Copyright © 2019 Shima Bab Hadiashar, Ashwin Nayak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1905.02110 (`arXiv:1905.02110v4`); DOI: https://doi.org/10.22331/q-2020-06-25-286; Quantum 4, 286 (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Modules

This package formalizes all compiled definitions and claims of `arXiv:1905.02110` inside `namespace Papers.arxiv_1905_02110` (exported via [arxiv_1905_02110.lean](Papers/arxiv_1905_02110/)), reusing canonical density-matrix, fidelity, trace-distance, partial-trace, and Holevo-information carriers from `CslibFrontier` and `Mathlib`, and contributing the unconditional Haar concentration library under `PaperLib.Probability.Concentration` (`SpecialUnitaryLie.lean`, `SpecialUnitaryGamma2.lean`, `SpecialUnitarySobolev.lean`, `SpecialUnitaryConcentration.lean`, and `UnitaryHaarConcentration.lean`).

- [Defs.lean](Papers/arxiv_1905_02110/Defs.lean): measurement operators, sub-normalized states, generalized fidelity, purified distance, finite-dimensional quantum channels (CPTP maps), subspace measurement semi-norm, one-shot entropic quantities (`maxRelativeEntropy`, `maxInformation`, `smoothMaxInformation`, `mutualInformationBits`), one-way quantum communication protocols, and the Jain–Radhakrishnan–Sen (JRS) ensemble.
- [Preliminaries.lean](Papers/arxiv_1905_02110/Preliminaries.lean): Propositions 2.1, 2.3, and 2.4, sub-normalized Fuchs–van de Graaf inequality, Choi–Kraus representation, and Stinespring isometry and unitary dilations.
- [SubspaceNet.lean](Papers/arxiv_1905_02110/SubspaceNet.lean): Lemma 3.1 (`lemma_3_1_subspace_net`) finite subspace net under the sharp condition `0 < δ ≤ 8 * √d` and large-`δ` counterexample (`lemma_3_1_counterexample_large_delta`).
- [RandomSubspace.lean](Papers/arxiv_1905_02110/RandomSubspace.lean): Theorem 2.2 (`thm_2_2_concentration`) recall from `PaperLib` and Lemma 3.2 (`lemma_3_2_main`) random-subspace projection concentration bound.
- [Compression.lean](Papers/arxiv_1905_02110/Compression.lean): Theorem 3.3 (`thm_3_3_compression`) incompressibility of the JRS ensemble against arbitrary quantum channels.
- [EntanglementCost.lean](Papers/arxiv_1905_02110/EntanglementCost.lean): Schmidt-rank channel reduction (`OneWayProtocol.exists_channel_of_schmidtRank`) and Corollary 3.5 (`cor_3_5_entanglement_cost`).
- [UpperBound.lean](Papers/arxiv_1905_02110/UpperBound.lean): Proposition 3.4 (`prop_3_4_upper_bound`) self-contained explicit entanglement-assisted compression protocol via rejection sampling on `N = ⌈k ln(2/ε)⌉ + 1` shared maximally entangled states and Weyl–Heisenberg superdense coding.
- [EntropyAndMain.lean](Papers/arxiv_1905_02110/EntropyAndMain.lean): exact mutual information (`jrsEnsemble_mutualInformationBits_eq`) and max-information (`jrsEnsemble_maxInformation_eq`), self-contained proof of Proposition A.1 (`prop_A_1_imax_lower_bound`) via classical-pinching data processing, strengthened sub-normalized Fuchs–van de Graaf, and Bessel's inequality, Theorem 1.1 (`thm_1_1_main_result`), and non-vacuity witness (`thm_1_1_nonvacuity`).

## Formalization Notes

1. **Sharp parameter range in Lemma 3.1 (`lemma-net-W`, `bn-Quantum-template.tex:945`, `arXiv:1905.02110`):**
   The statement of Lemma 3.1 in the source paper quantifies over `δ > 0` and states a net size bound of `(8 √d / δ)^(2qd)` (proved in `SubspaceNet.lean` for `0 < δ < 1` via the Milman–Schechtman sphere-net bound `(1 + 2/ε)^(2q)` with `ε = δ / (3 √d)`, which gives `1 + 2/ε = 1 + 6 √d / δ ≤ 8 √d / δ`, and for `1 ≤ δ ≤ 8 √d` via a singleton net). For `δ > 8 √d`, the base `8 √d / δ` is strictly less than `1`, so `(8 √d / δ)^(2qd) < 1` cannot bound the cardinality of a nonempty net `T` (which requires `|T| ≥ 1` whenever `1 ≤ d ≤ q`). We prove Lemma 3.1 (`Papers.arxiv_1905_02110.lemma_3_1_subspace_net`) under the sharp range `0 < δ ≤ 8 * √d` — which strictly covers all applications in the paper (where `δ = ν < 1 ≤ 8 * √d`) — and include the compiling counterexample `Papers.arxiv_1905_02110.lemma_3_1_counterexample_large_delta` (proved under standard Lean axioms) showing that no nonempty net of size `≤ (8 √d / δ)^(2qd)` exists for `δ > 8` and `d = q = 1`.

## Claim Mapping

| Source label (`bn-Quantum-template.tex`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Theorem 1.1 (`thm-result`, L382) | `thm_1_1_main_result`, `thm_1_1_nonvacuity` | Proved under standard Lean axioms |
| Proposition 2.1 (`Fact-epsilon-net`, L653) | `prop_2_1_epsilon_net` | Proved under standard Lean axioms |
| Theorem 2.2 (`lemma-concentration`, L664) | `thm_2_2_concentration` | Proved under standard Lean axioms (recalled from `PaperLib.Probability.unitaryHaar_concentration`) |
| Proposition 2.3 (`prop-trnorm`, L682) | `prop_2_3_holevo_helstrom` | Proved under standard Lean axioms |
| Proposition 2.4 (`prop-FvdG`, L690) | `prop_2_4_fuchs_van_de_graaf` | Proved under standard Lean axioms |
| Lemma 3.1 (`lemma-net-W`, L945) | `lemma_3_1_subspace_net`, `lemma_3_1_counterexample_large_delta` | Sharp repair (`0 < δ ≤ 8 √d`) + counterexample under standard Lean axioms |
| Lemma 3.2 (`lemma-main`, L986) | `lemma_3_2_main` | Proved under standard Lean axioms |
| Theorem 3.3 (`thm-compression`, L1190) | `thm_3_3_compression` | Proved under standard Lean axioms |
| Proposition 3.4 (`prop-ub`, L1388) | `prop_3_4_upper_bound` | Proved under standard Lean axioms |
| Corollary 3.5 (`cor-ent`, L1410) | `OneWayProtocol.exists_channel_of_schmidtRank`, `cor_3_5_entanglement_cost` | Proved under standard Lean axioms |
| Proposition A.1 (`prop-imax-lb`, L1572) | `jrsEnsemble_mutualInformationBits_eq`, `jrsEnsemble_maxInformation_eq`, `prop_A_1_imax_lower_bound` | Proved under standard Lean axioms |
