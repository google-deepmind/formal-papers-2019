# Signed Graphs Associated With Specific Graphs (`arXiv:1909.06819v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Concerning Some Properties of Signed Graphs Associated With Specific Graphs* (`arXiv:1909.06819v1`), constructed under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `SimpleGraph`, `SignedOn`, `SwitchingClass`, `PresentedGroup`, `DihedralGroup`, and `generalizedPetersenGraph` carriers.

## Formalization Notes

Verification of Y. Bagheri, A. R. Moghaddamfar, and F. Ramezani, *Concerning Some Properties of Signed Graphs Associated With Specific Graphs* (`arXiv:1909.06819v1`), against `main.tex` revealed two localized statement/figure discrepancies, both formalized with explicit counterexamples and adjusted formulations in [`Errata.lean`](Papers/arxiv_1909_06819/Errata.lean) and [`Auxiliary.lean`](Papers/arxiv_1909_06819/Auxiliary.lean).

### 1. Aut(GP(n, k)) Presentation Relator When `k^2 ≡ -1 (mod n)` ((b), `main.tex:204`)

- **Compiled location**: Section 2, Theorem (, part (b)), `main.tex:204` (`arXiv:1909.06819v1`).
- **Note**: For non-sporadic pairs `(n, k)` satisfying `k^2 ≡ -1 (mod n)`, part (b) prints the relator `γ^2 = 1` (identical to part (a)):
  `⟨α, β, γ | α^n = β^2 = γ^2 = 1, αβ = βα⁻¹, αγ = γα^k, βγ = γβ⟩`.
  Because the swap map `γ : (0, j) ↦ (1, k j), (1, j) ↦ (0, k j)` satisfies
  `(γ^2)(i, j) = (i, k^2 j) = (i, -j) = β(i, j)` (and its inverse
  `γ⁻¹ : (0, j) ↦ (1, -k j), (1, j) ↦ (0, -k j)` likewise satisfies `(γ⁻¹)^2 = β`) when
  `k^2 ≡ -1 (mod n)`, the true fourth-order relation is `γ^2 = β`
  (Frucht–Graver–Watkins 1971, Theorem 3(c)), not `γ^2 = 1`. Imposing `γ^2 = 1` alongside
  `α^n = 1` and `αγ = γα^k` forces `α = γ^2 α = α^{k^2}` and hence `α^2 = 1`
  (`presentedGroup_paper_negOne_alpha_sq_eq_one`).
- **Counterexample (`Papers.arxiv_1909_06819.aut_gp13_5_paper_presentation_false`)**: On `(n, k) = (13, 5)`, which satisfies all standing and local hypotheses (`gp13_5_satisfies_aut_b_hypotheses`: `3 ≤ 13`, `1 ≤ 5`, `2 * 5 < 13`, not sporadic, `5^2 ≡ -1 (mod 13)`), the actual automorphism group has order `52` (`card_aut_gp13_5`), whereas the printed presentation (`gpAutRelatorsPaperNegOne 13 5`) forces `α = 1` (`presentedGroup_paper_negOne_gp13_5_alpha_eq_one`) and collapses to `ℤ/2ℤ × ℤ/2ℤ` of order `4` (`card_presentedGroup_paper_negOne_gp13_5_eq_four`).
- **Formalization**: Replacing `γ^2 = 1` with `γ^2 = β` (`gpAutRelatorsNegOneRepaired`) yields the exact group isomorphism `PresentedGroup (gpAutRelatorsNegOneRepaired n k) ≃* (GP(n, k) ≃g GP(n, k))` for all non-sporadic `(n, k)` with `k^2 ≡ -1 (mod n)` (`aut_gp_presentation_of_sq_neg_one`, `aut_gp13_5_repaired_presentation`). Downstream results in Sections 3–4 invoke only part (c) (`k^2 ≢ ±1 (mod n)`).

### 2. Figure 3 Drawing `(30)` on `GP(7, 2)` (`main.tex:1301-1326`)

- **Compiled location**: Section 4, Figure 3, subfigure `(30). 7`, `main.tex:1301-1326` (`arXiv:1909.06819v1`).
- **Note**: In the 36 TikZ diagrams of Figure 3 illustrating the 36 switching-isomorphism classes on `GP(7, 2)`, subfigure `(30)` is labeled with orbit size `7`, but its four drawn red edges (`{(0, 0)(1, 0), (0, 1)(0, 2), (0, 5)(0, 6), (1, 3)(1, 5)}`, formalized as `gp72Fig3Literal30`) determine a switching class in the same `Aut(GP(7, 2))`-orbit as 1-indexed Figure 3 subfigure `(15). 14` (`0`-indexed `gp72Reps 14`).
- **Counterexample (`Errata.lean`)**: Under the full automorphism group `Aut(GP(7, 2))` (`gp72_aut_eq_dihedral`), `gp72Fig3Literal30` is switching isomorphic to `0`-indexed `gp72Reps 14` (Figure 3 subfigure `(15)`) (`fig3_literal30_isSwitchingIso_rep14`) and has orbit size `14 ≠ 7` (`card_aut_orbit_fig3_literal30`), leaving one orbit of size `7` unrepresented by the literal diagrams.
- **Formalization**: Replacing the 30th representative with `0`-indexed `gp72Reps 29` (two negative edges `{(0, 0)(0, 1), (1, 0)(1, 5)}`), which is not switching isomorphic to `gp72Fig3Literal30` (`fig3_literal30_not_isSwitchingIso_rep29`) or any of the other `35` representatives (`gp72Reps_29_not_isSwitchingIso_of_ne`), realizes the omitted `Aut(GP(7, 2))`-orbit of size `7` (`card_aut_orbit_gp72Reps_29`) and completes the 36-orbit partition summing to `256` (`switchingIsoCount_gp72`, `gp72_orbit_partition_summary`).

## Source & Attribution

- **Title**: *Concerning Some Properties of Signed Graphs Associated With Specific Graphs*
- **Author(s)**: Yousef Bagheri, Alireza Moghadamfar (printed as A. R. Moghaddamfar), Farzaneh Ramezani
- **Copyright**: Copyright © 2019 Yousef Bagheri, Alireza Moghadamfar, Farzaneh Ramezani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1909.06819 (`arXiv:1909.06819v1`); arXiv math.CO (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Context

Every definition, lemma, proposition, and theorem in Sections 1–4 of `main.tex` (`arXiv:1909.06819v1`) is formalized in `Papers.arxiv_1909_06819` under standard Lean axioms. Two minor source discrepancies in the compiled text and figures are disproved via concrete counterexamples and repaired cleanly (full details in [Formalization Notes](#formalization-notes)):

- **Literal presentation in Section 2 ((b), `main.tex:204`, `arXiv:1909.06819v1`)**: For `k^2 ≡ -1 (mod n)`, the source prints the relator `γ^2 = 1` instead of `γ^2 = β`. On `(n, k) = (13, 5)` (`gp13_5_satisfies_aut_b_hypotheses`), `|Aut(GP(13, 5))| = 52`, whereas the literal presentation collapses to `ℤ/2ℤ × ℤ/2ℤ` of order `4` (`Papers.arxiv_1909_06819.aut_gp13_5_paper_presentation_false`). Replacing `γ^2 = 1` with `γ^2 = β` (`gpAutRelatorsNegOneRepaired`) yields the true isomorphism (`aut_gp_presentation_of_sq_neg_one`, `aut_gp13_5_repaired_presentation`). Downstream results in Sections 3–4 only invoke case (c) (`k^2 ≢ ±1 (mod n)`), so all Section 3–4 theorems remain unconditionally true.
- **Figure 3 drawing `(30)` (`main.tex:1301-1326`, `arXiv:1909.06819v1`)**: The literal TikZ diagram labeled `(30). 7` depicts `gp72Fig3Literal30`, whose switching class lies in the `Aut(GP(7, 2))`-orbit of `0`-indexed `gp72Reps 14` (Figure 3 subfigure `(15)`) of size `14` (`fig3_literal30_isSwitchingIso_rep14`, `card_aut_orbit_fig3_literal30`), leaving the omitted orbit of size `7` unrepresented. Substituting `0`-indexed `gp72Reps 29` (`{s(.inl 0, .inl 1), s(.inr 0, .inr 5)}`) gives the omitted size-`7` orbit (`card_aut_orbit_gp72Reps_29`) and completes the 36-orbit partition (`switchingIsoCount_gp72`).

## Paper Modules (`Papers.arxiv_1909_06819`)

- [`Auxiliary.lean`](Papers/arxiv_1909_06819/Auxiliary.lean): Section 1–2 definitions and results — matrix conjugation (`switchingEquiv_iff_matrix_conj`), connected/general switching-class counts (`nds_double_counting`, `lemma_nds`, `cor_cor1`), Zaslavsky's edge-cut criterion (`lemma_HA`), swap isomorphism criterion (`gpSwapFun_isGraphIso_iff`), generalized Petersen automorphism presentations (`aut_gp_presentation_of_sq_one`, `aut_gp_presentation_of_sq_neg_one`, `aut_gp_presentation_of_sq_ne`), signed automorphism intersection (`aut_signed_eq_inter`), switching-action equivariance (`switch_smul_eq_of_isSwitchingEquiv`), orbit characterization (`switchingIso_iff_orbitRel`, `switchingIsoCount_eq_card_orbits`), and negative-subgraph isomorphism (`negGraph_smul_iso`).
- [`CompleteGraph.lean`](Papers/arxiv_1909_06819/CompleteGraph.lean): lower bound machinery on `K_n`, `K_V` orbit characterization (`orbit_completeGraph_eq`), and `K_5` switching-class gauge (`switchingClassK5Equiv`), Figure 2 representatives (`fig2K5`), `minNegEdges`, and orbit sizes `[1, 10, 15, 12, 15, 10, 1]`.
- [`GP72Switching.lean`](Papers/arxiv_1909_06819/GP72Switching.lean): spanning-tree gauge fixing on `GP(7, 2)` (`gp72EquivFin256`), computable 8-bit dihedral actions, the 36 representatives `gp72Reps`, the literal Figure 3 drawing `(30)` (`gp72Fig3Literal30`), and dihedral orbit sizes.
- [`MainResults.lean`](Papers/arxiv_1909_06819/MainResults.lean): Section 3 — complete-graph lower bound (`theorem_lower`), signed `GP(p, k)` automorphism theorem (`theorem_auto_p`, covering both constant-sign-per-orbit and `≤ 2` cases), complete-graph switching counts (`card_signedOn_completeGraph`, `card_switchingClass_completeGraph`, `card_switchingClass_completeGraph_eq`), edge transitivity of `Aut(K_n)`, and `lemma_orbit`.
- [`Applications.lean`](Papers/arxiv_1909_06819/Applications.lean): Section 4 — classification of signed `K_5` (`theorem_complete`, `k5_orbit_partition_summary`) and full `Aut(GP(7, 2))` classification (`gpDihedralSubgroup_gp72_eq_top`, `card_aut_gp72`, `switchingIsoCount_gp72`, `gp72_orbit_partition_summary`).
- [`Errata.lean`](Papers/arxiv_1909_06819/Errata.lean): self-contained counterexamples and adjusted formulations (`gp13_5_satisfies_aut_b_hypotheses`, `aut_gp13_5_paper_presentation_false`, `aut_gp13_5_repaired_presentation`, `fig3_literal30_isSwitchingIso_rep14`, `fig3_literal30_not_isSwitchingIso_rep29`, `card_aut_orbit_fig3_literal30`, `card_aut_orbit_gp72Reps_29`).

## Supporting Library Modules (`PaperLib/`)

- `PaperLib.Combinatorics.SignedGraph.SimpleSwitching`: switching equivalence, spanning-tree/connected switching-class cardinality formulas, edge-cut and matrix-conjugation equivalences on `SimpleGraph.SignedOn`.
- `PaperLib.Combinatorics.SignedGraph.SwitchingAction`: signed graph isomorphisms, switching isomorphism quotient, `Aut(Γ)` action on `SwitchingClass`, `posGraph`/`negGraph` automorphism intersections, and `minNegEdges`.
- `PaperLib.Combinatorics.SimpleGraph.GeneralizedPetersen.WalkEnumeration`: short-cycle and walk-counting invariants on `generalizedPetersenGraph`.
- `PaperLib.Combinatorics.SimpleGraph.GeneralizedPetersen.AutomorphismBlock`: outer/inner cycle vertex-partition analysis for automorphisms of non-sporadic `GP(n, k)`.
- `PaperLib.Combinatorics.SimpleGraph.GeneralizedPetersen.Automorphism`: complete classification of `Aut(GP(n, k))` (`gpDihedralSubgroup`, `gpAutDihedralEquiv`, `card_gpAut_of_sq_ne`, `gp_aut_closure_eq_top_of_sq_eq`, Frucht–Graver–Watkins 1971) proved from first principles under standard Lean axioms.
