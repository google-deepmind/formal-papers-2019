# Formalization of "A $\mathrm{ZPP}^{\mathrm{NP}[1]}$ Lifting Theorem" (`lipics-stacs-2019-59`)

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.STACS.2019.59`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, unconditional Lean 4 formalization of Thomas Watson's STACS 2019 paper *"A $\mathrm{ZPP}^{\mathrm{NP}[1]}$ Lifting Theorem"* under standard Lean axioms.

## Source & Attribution

- **Title**: *A ZPP ${ }^{\text {NP }[1]}$ Lifting Theorem*
- **Author(s)**: Thomas Watson
- **Copyright**: Copyright © Thomas Watson (retained under CC BY 3.0).
- **Source**: `lipics-stacs-2019-59`; DOI: https://doi.org/10.4230/LIPIcs.STACS.2019.59; LIPIcs STACS 2019
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Theorem Mapping

| Paper Result | Lean Declaration (`namespace Papers.lipics_stacs_2019_59`) | Module |
| --- | --- | --- |
| **Theorem 1(i)** ($\mathrm{ZPP}^{\mathrm{NP}[1]} = \mathrm{CautiousBPP}^{\mathrm{NP}[1]}$ in time) | `theorem1_time` | `Theorem1Time.lean` |
| **Theorem 1(ii)** ($\mathrm{ZPP}^{\mathrm{NP}[1]\mathrm{dt}} \approx \mathrm{CautiousBPP}^{\mathrm{NP}[1]\mathrm{dt}}$) | `theorem1_dt` | `Theorem1QueryCC.lean` |
| **Theorem 1(iii)** ($\mathrm{ZPP}^{\mathrm{NP}[1]\mathrm{cc}} \approx \mathrm{CautiousBPP}^{\mathrm{NP}[1]\mathrm{cc}}$) | `theorem1_cc` | `Theorem1QueryCC.lean` |
| **Theorem 2(i)** ($\mathrm{ZPP}^{\mathrm{NP}[1]}$ lifting theorem) | `theorem2_zpp` | `Lifting.lean` |
| **Theorem 2(ii)** ($\mathrm{CautiousBPP}^{\mathrm{NP}[1]}$ lifting theorem) | `theorem2_cautious` | `Lifting.lean` |
| **Theorem 3(i)** ($\mathrm{MA}^{\mathrm{cc}} \cap \mathrm{coMA}^{\mathrm{cc}} \not\subseteq \mathrm{ZPP}^{\mathrm{NP}[1]\mathrm{cc}}$) | `theorem3_ma` | `Applications.lean` |
| **Theorem 3(ii)** ($\mathrm{US}^{\mathrm{cc}} \cap \mathrm{coUS}^{\mathrm{cc}} \not\subseteq \mathrm{ZPP}^{\mathrm{NP}[1]\mathrm{cc}}$) | `theorem3_us` | `Applications.lean` |
| **Definition 4** (Density / deficiency) | `deficiency`, `projDeficiency`, `IsDense` | `Uniformity.lean` |
| **Claim 5** (Density restoration) | `claim5_density_restoration` | `Uniformity.lean` |
| **Definition 6** (Structured sets) | `IsRhoStructured` | `Uniformity.lean` |
| **Definition 7** (Uniformity of gadget slices) | `IsTVClose` / statement of `lemma8` | `Uniformity.lean` |
| **Lemma 8** (Uniformity of index gadget) | `lemma8` | `Uniformity.lean` |
| **Definition 9** (Randomized decision tree & potential) | `RandDT`, `SimData`, `protoLeafPaths` | `SimulationCore.lean` |
| **Lemma 10** (Protocol simulation) | `lemma10_simulation` | `Simulation.lean` |
| **Lemma 11** (DNF extraction from rectangle covers) | `lemma11_dnf_of_rect_cover` | `LiftingLemma11.lean` |
| **Claim 12** (Weighty rows in rectangle covers) | `claim12_weighty_rows` | `LiftingLemma11.lean` |
| **Lemma 13** (Monochromatic-term query lower bound) | `lemma13_monochromatic_lower_bound` | `ApplicationsMA.lean` |
| **Lemma 14** ($\mathrm{BPP}_{3/4+\varepsilon}^{\mathrm{NP}[1]\mathrm{dt}}$ lower bound for `usSepFn`) | `lemma14_bppNP1_lower_bound` | `ApplicationsUS.lean` |

## Module Layout

- `Models.lean`: Concrete time-complexity, decision-tree (query), and two-party communication complexity models (`ZPPNP1DT`, `CautiousBPPNP1DT`, `ZPPNP1CC`, `CautiousBPPNP1CC`, `MADT`, `MACC`, `USDT`, `USCC`, `BPPNP1DT`, `TwoPartyFamily`, and polylog communication classes), building on `Cslib.Communication.Protocol`, `Cslib.Communication.Lifting`, and `Cslib.Probability`.
- `Uniformity.lean`: Density restoration (`claim5_density_restoration`) and the $2t$-th moment parity-bias proof of index-gadget uniformity (`lemma8`).
- `Amplification.lean`: Error reduction (`cautiousBPPNP1DT_amplify`, `cautiousBPPNP1CC_amplify`), sparsification (`cautiousBPPNP1DT_sparsify`, `cautiousBPPNP1CC_sparsify`), and random-shift covering (`shift_cover_prob_ge_three_fourths`).
- `Theorem1QueryCC.lean`: Equivalence of $\mathrm{ZPP}^{\mathrm{NP}[1]}$ and $\mathrm{CautiousBPP}^{\mathrm{NP}[1]}$ in query and communication complexity (`theorem1_dt`, `theorem1_cc`).
- `Theorem1Time.lean`: Equivalence of $\mathrm{ZPP}^{\mathrm{NP}[1]}$ and $\mathrm{CautiousBPP}^{\mathrm{NP}[1]}$ in polynomial time (`theorem1_time`) via Sipser–Lautemann random shifts and polynomial-time witness verification.
- `SimulationHelpers.lean`, `SimulationCore.lean`, `SimulationBob.lean`, `SimulationAliceCore.lean`, `SimulationAliceBounds.lean`, `Simulation.lean`: Inductive randomized decision tree simulation of deterministic communication protocols (`lemma10_simulation`), including Alice's density-restoration peeling and Bob's branch conditioning.
- `LiftingLemma11.lean`, `Lifting.lean`: Weighty-row extraction (`claim12_weighty_rows`), DNF extraction from rectangle covers (`lemma11_dnf_of_rect_cover`), and the upper and lower lifting theorems (`theorem2_cautious`, `theorem2_zpp`).
- `ApplicationsMA.lean`, `ApplicationsUS.lean`, `Applications.lean`: Query lower bounds (Lemmas 13–14), communication upper bounds, and the explicit lifted families proving Theorem 3 (`theorem3_ma`, `theorem3_us`).

## Formalization Notes

- **Explicit quantitative thresholds and constants.** Where the paper uses asymptotic notation (`m = n^{O(1)}`, `n` sufficiently large, `O(·)` factors), the formalization fixes concrete, self-contained parameters: `n ≥ 1024`, gadget size `m = n ^ 30`, and explicit numeric constants throughout Lemmas 8, 10, 11 and Theorems 1–3.
- **Concrete computational models.** Query and communication classes reuse `Cslib.DecisionTree`, `Cslib.Communication.Protocol`, `Cslib.Communication.Lifting.ind`, and `Cslib.Probability` PMFs. For Theorem 1(i) (`Models.lean` and `Theorem1Time.lean`), polynomial-time computations and $\mathrm{NP}$ oracle queries (`ZPPNP1` and `CautiousBPPNP1`) are modeled via multi-tape Turing machines using `Turing.MultiTapeTM.ComputableInPolyTime` and `Cslib.Complexity.NP`, capturing the exact Sipser–Lautemann shift-and-verify equivalence between $\mathrm{ZPP}^{\mathrm{NP}[1]}$ and $\mathrm{CautiousBPP}^{\mathrm{NP}[1]}$ without auxiliary axioms.
- **Unconditional verification.** Every theorem in the table above is verified directly by the Lean 4 kernel under `propext`, `Classical.choice`, and `Quot.sound` only.
