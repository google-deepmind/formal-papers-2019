# Query-To-Communication Lifting for BPP Using Inner Product

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ICALP.2019.35`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Query-To-Communication Lifting for BPP Using Inner Product* by Arkadev Chattopadhyay, Yuval Filmus, Sajin Koroth, Or Meir, and Toniann Pitassi (LIPIcs ICALP 2019, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2019.35).

## Source & Attribution

- **Title**: *Query-To-Communication Lifting for BPP Using Inner Product*
- **Author(s)**: Arkadev Chattopadhyay, Yuval Filmus, Sajin Koroth, Or Meir, Toniann Pitassi
- **Copyright**: Copyright © Arkadev Chattopadhyay, Yuval Filmus, Sajin Koroth, Or Meir, Toniann Pitassi (retained under CC BY 3.0).
- **Source**: `lipics-icalp-2019-35`; DOI: https://doi.org/10.4230/LIPIcs.ICALP.2019.35; LIPIcs ICALP 2019
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source publication. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Completeness

All 22 numbered items in `main.tex` (8 definitions, 5 lemmas, 3 propositions, and 6 theorems) are formalized with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.lipics_icalp_2019_35` on canonical `Cslib`, `CslibFrontier`, `PaperLib`, and `Mathlib` carriers (`BitString`, `DecisionTree`, `Communication.Protocol`, `Communication.PublicCoin`, `Communication.PrivateCoin`, `RandomizedCost`, `PMF`, `PMF.minEntropy`, `PartialAssignment`, `PaperLib.CommunicationComplexity.DensityPiece`).

### Statement Mapping

| Source item (`main.tex`) | Lean declaration (`Papers.lipics_icalp_2019_35.*`) | Module |
|---|---|---|
| Theorem 1 | `thm_1_randomized_lifting`, `thm_1_randomized_lifting_ecomplexity`, `thm_1_randomized_lifting_privateCoin` | `RandomizedLifting.lean` |
| Theorem 2 | `thm_2_deterministic_lifting`, `deterministic_lifting_query_depth_le` | `DeterministicLifting.lean` |
| Definition 1 | `IsDeltaDense`, `IsDeltaDenseOn`, `IsDeltaDenseCoords` | `Defs.lean` |
| Definition 2 | `Restriction`, `fixCoords`, `freeCoords`, `IsConsistent` | `Defs.lean` |
| Definition 3 | `IsRhoStructured` | `Defs.lean` |
| Definition 4 | `IsEtaBad`, `gadgetEvent` | `Defs.lean` |
| Theorem 3 | `thm_7_main_technical_tool` | `FourierBadness.lean` |
| Lemma 1 | `lem_8_gadgetPreimage_nonempty`, `lem_8_uniformMarginals_dist_le` | `DensityMachinery.lean` |
| Definition 5 | `IsPointwiseCloseToUniform` | `Defs.lean` |
| Lemma 2 | `lem_10_gadgetSub_isPointwiseCloseToUniform` | `DensityMachinery.lean` |
| Proposition 1 | `prop_11_cond_isDeltaDense_of_maximal` | `DensityMachinery.lean` |
| Lemma 3 | `PaperLib.CommunicationComplexity.DensityPiece`, `IsDensityRestoringPartition`, `lem_12_densityRestoringPartition` | `DensityMachinery.lean` |
| Theorem 4 | `thm_13_deterministic_lifting` | `DeterministicLifting.lean` |
| Theorem 5 | `thm_14_randomized_lifting` | `RandomizedLifting.lean` |
| Lemma 4 | `lem_15_coupling_step`, `lem_15_conditional_uniform` | `RandomizedCoupling.lean` |
| Definition 6 | `IsEtaBad` | `Defs.lean` |
| Theorem 6 | `thm_17_prob_isEtaBad_le` | `FourierBadness.lean` |
| Definition 7 | `IsEpsBadOn` | `Defs.lean` |
| Lemma 5 | `lem_19_prob_isEpsBadOn_le` | `FourierBadness.lean` |
| Definition 8 | `jointSlice`, `hadamardCoeff`, `IsEpsBiasedWrt` | `Defs.lean` |
| Proposition 2 | `prop_21_not_isEpsBadOn_of_isEpsBiasedWrt` | `FourierBadness.lean` |
| Proposition 3 | `prop_22_prob_not_isEpsBiasedWrt_le` | `FourierBadness.lean` |

### Non-Vacuity Witnesses

Unconditional non-degenerate joint-hypothesis witnesses are proved in `RandomizedLifting.lean` on concrete parameters `n = 2`, `b = 40000`, `O = Bool`, and the non-trivial search problem `S z o ↔ z 0 = o` solved by the explicit protocol `projCoord0Protocol`:

- `thm_1_randomized_lifting_nonvacuity`
- `thm_2_deterministic_lifting_nonvacuity`
- `thm_7_main_technical_tool_nonvacuity`
- `lem_8_uniformMarginals_dist_le_nonvacuity`

## Formalization Notes

- The Statement Mapping table uses the compiled per-environment item numbers from `main.tex` (Theorems 1–6, Lemmas 1–5, Propositions 1–3, Definitions 1–8), whereas some Lean declaration names (such as `thm_7_main_technical_tool`, `lem_8_uniformMarginals_dist_le`, and `prop_21_not_isEpsBadOn_of_isEpsBiasedWrt`) retain the original `.tex` label suffixes.

## Modules

- `Papers/lipics_icalp_2019_35.lean`: Umbrella re-exporting all submodules.
- `Papers/lipics_icalp_2019_35/Defs.lean`: Core definitions (inner-product gadget, min-entropy density, restrictions, `ρ`-structured distributions, `η`-badness, pointwise closeness to uniform, `ε`-badness, Hadamard coefficients, `ε`-bias, search problems, deficiency, gadget preimages).
- `Papers/lipics_icalp_2019_35/FourierBadness.lean`: Fourier-analytic bias and badness bounds (Proposition 2, Proposition 3, Lemma 5, Theorem 3 / Theorem 6) plus subset-projected extensions.
- `Papers/lipics_icalp_2019_35/DensityMachinery.lean`: Pointwise uniformity of inner-product gadgets (Lemma 2), uniform marginals lemma (Lemma 1), conditional density from inclusion-maximal subsets (Proposition 1), and density-restoring partitions (Lemma 3).
- `Papers/lipics_icalp_2019_35/DeterministicLifting.lean`: Inner-product discrepancy bound, deterministic lifting (Theorem 2 / Theorem 4), and Section 3.2 deficiency accounting.
- `Papers/lipics_icalp_2019_35/CouplingAux.lean`: Sum-density uniform marginals, projected density partitions, maximal couplings, tree truncation, and `PMF`-to-simplex bridge.
- `Papers/lipics_icalp_2019_35/RandomizedSim.lean`: Randomized simulation state, `restoreLoop`, `simStep`, `simTree`, and expected query-cost identities.
- `Papers/lipics_icalp_2019_35/RandomizedCost.lean`: Potential-function accounting (`stateDeficiency`) proving `E[cost(simTree P, z)] ≤ 80 * P.depth / b`.
- `Papers/lipics_icalp_2019_35/RandomizedCouplingAux.lean`: Weight-decomposition coupling composition primitives and case-level couplings for `restoreLoop`.
- `Papers/lipics_icalp_2019_35/RandomizedCoupling.lean`: Inductive coupling for `restoreLoop`, `simStep`, Lemma 4 (`lem_15_coupling_step`, `lem_15_conditional_uniform`), and full protocol simulation (`simTree_coupling`, `simTree_errorProb_le`).
- `Papers/lipics_icalp_2019_35/RandomizedLifting.lean`: Theorem 5 / Theorem 1 randomized lifting, `ecomplexity` and `PrivateCoin` corollaries, and non-vacuity witnesses.
