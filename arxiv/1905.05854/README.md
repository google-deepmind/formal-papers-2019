# On Structured Lyapunov Functions and Dissipativity in Interconnected LTI Systems (`arXiv:1905.05854v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer strictly to the compiled LaTeX text of `arXiv:1905.05854v1`
(*On Structured Lyapunov Functions and Dissipativity in Interconnected LTI Systems*,
Andrej Jokić and Ivica Nakić, 2019; DOI `10.1109/TAC.2019.2915751`).

### 1. Missing Nonemptiness Hypothesis in Appendix A (`RobStability` and `PerformanceSProcedure`)

- **Source locations**: Appendix A, Theorem  (`arxiv.tex` L2816–2844) and
  Theorem  (`arxiv.tex` L2846–2878).
- **Note**: Both theorems state an equivalence between (i) robust exponential stability /
  robust strict dissipativity for all `H ∈ Hset` (where `Hset` is a compact set of feedback
  matrices) and (ii) existence of a symmetric multiplier `Π` satisfying the multiplier condition
  on `Hset` and the strict LMI `StabLMIb` / `PerfLMI2b`. The hypotheses state only that `Hset`
  is compact, without assuming `Hset.Nonempty`.
- **Why the equivalence fails for `Hset = ∅`**: When `Hset = ∅`, condition (i) holds vacuously for
  any system `(A, B, C, D)` (even an unstable system such as `A = 1`, `B = 0`, `C = 0`, `D = 0`,
  `P = 1`). However, condition (ii) requires the top-left block of `StabLMIb` / `PerfLMI2b` to be
  negative definite (`Aᵀ P + P A + Cᵀ R C ≺ 0`, which equals `2 > 0` when `A = 1, C = 0, P = 1`),
  so no multiplier `Π` can satisfy condition (ii).
- **Formalization repair & compiling counterexamples**:
  - In `Papers/arxiv_1905_05854/PrelimsAndAppendix.lean`, `robStability_fixedP_iff`,
    `robStability_iff`, `performanceSProcedure_partB_fixedP_iff`, `performanceSProcedure_partB_iff`,
    and `performanceSProcedure_partA_iff` include the explicit hypothesis `hHne : Hset.Nonempty`
    (matching the nonemptiness assumption in Scherer 1999/2001, formalized in
    `RobustControl.fullBlockSProcedure` with sharpness witness
    `RobustControl.fullBlockSProcedure_empty_sharpness`).
  - Compiling empty-set counterexamples on `Fin 1` systems with `A = 1, B = 0, C = 0, D = 0` are
    proved in `robStability_empty_counterexample` and `performanceSProcedure_empty_counterexample`
    in `Papers/arxiv_1905_05854/PrelimsAndAppendix.lean`.
  - Every application of Appendix A inside the main paper uses a nonempty compact uncertainty set
    (a singleton swap matrix `{H₀}` in Section 6.1, and the continuous image of `[0, 1]` in
    Sections 5.1 and 6.3), so none of the paper's main theorems are affected.

### 2. Proof-Step Display Note in Section 6.3, Step 3 (Proposition `Robust`, Part (b))

- **Source location**: Section 6.3, Proof of Proposition , part (b), Step 3
  (`arxiv.tex` L2683–2690).
- **Observation**: To prove `R̂ := M - M V (Vᵀ M V)⁻¹ Vᵀ M ⪯ 0` for `M ≺ 0` and full-column-rank
  `V`, the displayed equation forms `X := [[M, M V], [Vᵀ M, Vᵀ M V]]`, factors it as
  `diag(I, V)ᵀ diag(M, M) diag(I, V) ≺ 0`, and concludes `R̂ ≺ 0` and hence `R̂ ⪯ 0`. In fact:
  1. `diag(I, V)ᵀ diag(M, M) diag(I, V)` has zero off-diagonal blocks; the true factorization of
     `X` is `(I, V)ᵀ M (I, V) ⪯ 0`.
  2. Neither `X` nor `R̂` is strictly negative definite whenever `V` is nonzero: for any nonzero
     `z`, `X (-V z, z) = 0` and `R̂ (V z) = 0`.
- **Impact**: The proposition statement (`Robust`, part (b)) and the step target `R̂ ⪯ 0` are
  completely true and unaffected. Our formalization proves `R̂ ⪯ 0` directly via the exact
  quadratic-form completion (`neg_sub_schur_proj_posSemidef` in
  `Papers/arxiv_1905_05854/RobustnessTwoSys.lean`).

## Source & Attribution

- **Title**: *On Structured Lyapunov Functions and Dissipativity in Interconnected LTI Systems*
- **Author(s)**: Andrej Jokić, Ivica Nakić
- **Copyright**: Copyright © 2019 Andrej Jokić, Ivica Nakić (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1905.05854 (`arXiv:1905.05854v1`); DOI: https://doi.org/10.1109/TAC.2019.2915751; arXiv math.OC (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This formalization covers every compiled mathematical definition, proposition, theorem, lemma,
corollary, remark, and example in `arXiv:1905.05854v1` (Sections 2–6 and Appendices A–B), proved
entirely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero
custom axioms and zero `sorry`s.

- **Reusable library prerequisite**: The compact Finsler lemma and full block S-procedure
  (Scherer 1999, 2001) are proved from first principles under standard Lean axioms in
  `PaperLib.Optimization.RobustControl.BlockSProcedure`.
- **Formalization notes**: Appendix A Theorems `RobStability` and `PerformanceSProcedure` in
  `arXiv:1905.05854v1` omit the hypothesis that the compact uncertainty set `H` is nonempty. The
  formalization adds `Hset.Nonempty` and includes compiling empty-set counterexamples; see
  `## Formalization Notes` for details (together with a minor proof-step note on Section 6.3 Step 3).

## Module Structure

All paper declarations live inside `namespace Papers.arxiv_1905_05854` and are re-exported by
[`Papers/arxiv_1905_05854.lean`](Papers/arxiv_1905_05854/):

| Module | Contents |
|:--- |:--- |
| `Defs.lean` | `QuadraticSupply`, `LTISystem`, strict dissipativity & `dissipativityLMI`, `AdmitsQuadraticLyapunov`, `TwoPortLTI`, `interconnectTwo`, `interconnectAutoMatrix`, `UncertainOpenLTI`, well-posedness, and multiplier LMIs (`stabLMIb`, `perfLMI2b`). |
| `PrelimsAndAppendix.lean` | Propositions `Prop1` and `Prop2` (Section 2.3), Appendix A Theorems `RobStability` and `PerformanceSProcedure` + empty-set counterexamples, and Appendix B `Lemma1`. |
| `TwoSystems.lean` | Theorem `OpenSeparationProposition_53` (Section 3.1 / 6.1) and Corollary `Cor1` (autonomous separation), including the full structured Schur-complement reduction and convex multiplier parameterization. |
| `TwoSystemsRank.lean` | Orthogonal rank factorization (`exists_orthogonal_rank_factorization`) and Proposition `PropositionRank` (Section 3.2 / 6.2) for interconnections without algebraic loops. |
| `RobustnessTwoSys.lean` | Lemma `LemmaRobust` (Section 5.1) and Proposition `Robust` parts (a) and (b) (Section 5.2 / 6.3) yielding output-nonpositive neutral supply rates. |
| `NetworkDefs.lean` | `DynamicalNetwork`, `OpenDynamicalNetwork`, closed-loop realizations, `AdmitsAdditiveLyapunov`, sufficiency direction `(ii) → (i)` of `TH1`, `RemarkAcyclic`, and acyclic bridge decomposition (`acyclic_bridge_partition`). |
| `NetworkPartitions.lean` | Induced subnetworks, 2-way network grouping (`groupSide₁`/`groupSide₂`, `groupAutoSide₁`/`groupAutoSide₂`), cut-port equivalences, full row-rank preservation, `induceCut₁`, `scaleCut`, and `removeNode`. |
| `Networks.lean` | Open acyclic network separation (`open_acyclic_network_separation`), Theorem `TH1` (Cases 1 and 2, fixed-storage and existential forms), and Remark `CorCycles` (single-node separation in arbitrary cyclic networks). |
| `NetworkRobustness.lean` | Unified cut-scaling robustness (`network_cut_scaling_robustness`), edge removal (`removeEdge`) and scaling (`scaleEdge`), Corollary `CorROB` (acyclic edge-removal robustness), and Corollary `CorROBcycles` (cyclic node-removal robustness). |
| `Examples.lean` | Example 4.3 (`Example1`, 4-node star with concrete Case-1 nonzero-feedthrough witness), Section 6 numerical DC-grid (`Example`, exact LMI verification and edge-removal robustness), and non-degenerate intended-domain witnesses (nonzero algebraic loop & cyclic `K₃` network). |

## Source Correspondence

| Source result (`arXiv:1905.05854v1`) | Lean declaration(s) in `Papers.arxiv_1905_05854` |
|:--- |:--- |
| Section 2.3, Proposition (`Prop1`) | `prop1_general`, `prop1_lti` |
| Section 2.3, Proposition (`Prop2`) | `prop2_general`, `prop2_lti`, `prop2_lti_isHurwitzStable` |
| Section 3.1, Theorem (`OpenSeparationProposition_53`) | `open_separation_theorem` |
| Section 3.1, Corollary (`Cor1`) | `autonomous_separation_corollary` |
| Section 3.2, Proposition (`PropositionRank`) | `proposition_rank_open`, `proposition_rank_auto` |
| Section 4.2, Theorem (`TH1`) | `open_acyclic_network_separation`, `acyclic_network_additive_lyapunov_fixedP_iff`, `acyclic_network_additive_lyapunov_iff`, `acyclic_network_additive_lyapunov_iff_zeroD` |
| Section 4.2, Remark (`RemarkAcyclic`) | `cycle_edge_not_separating` |
| Section 4.2, Example (`Example1`) | `example1Graph_isAcyclic`, `example1_star_neutral_supplies`, `example1Net_exists_neutral_supplies` |
| Section 4.3, Remark (`CorCycles`) | `network_single_node_separation_rank`, `network_single_node_separation_zeroD` |
| Section 5.1, Lemma (`LemmaRobust`) | `lemma_robust_link` |
| Section 5.2, Proposition (`Robust`) | `proposition_robust_open_fullRank`, `proposition_robust_open`, `proposition_robust_auto` |
| Section 5.2, Corollary (`CorROB`) | `acyclic_network_robust_edge_removal`, `acyclic_network_robust_edge_removal_of_admits`, `acyclic_network_robust_bridge_components` |
| Section 5.3, Corollary (`CorROBcycles`) | `cyclic_network_robust_node_removal`, `cyclic_network_robust_node_removal_of_admits` |
| Section 6, Numerical DC-Grid (`Example`) | `dcGridNet`, `dcGridNet_nodeLTI_strictlyDissipative`, `dcGridNet_admitsAdditiveLyapunov`, `dcGridNet_isHurwitzStable`, `dcGridNet_removeEdge_01_stable`, `dcGridNet_removeEdge_12_stable` |
| Appendix A, Theorem (`RobStability`) | `robStability_fixedP_iff`, `robStability_iff` (`Hset.Nonempty` added; counterexample `robStability_empty_counterexample`) |
| Appendix A, Theorem (`PerformanceSProcedure`) | `performanceSProcedure_partB_fixedP_iff`, `performanceSProcedure_partB_iff`, `performanceSProcedure_partA_iff` (`Hset.Nonempty` added; counterexample `performanceSProcedure_empty_counterexample`) |
| Appendix B, Lemma (`Lemma1`) | `lemma1_scaled_dissipative_Icc_neg_one`, `lemma1_scaled_dissipative` |

## Building & Checking

```bash
lake build PaperLib.Optimization.RobustControl.BlockSProcedure
lake exe runLinter --no-build PaperLib.Optimization.RobustControl.BlockSProcedure
lake exe axioms --module 'Papers.arxiv_1905_05854'
lake exe axioms --module PaperLib.Optimization.RobustControl.BlockSProcedure
```
