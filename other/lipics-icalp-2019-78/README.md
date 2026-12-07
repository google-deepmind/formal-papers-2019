# Towards Optimal Depth Reductions for Syntactically Multilinear Circuits

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ICALP.2019.78`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Towards Optimal Depth Reductions for Syntactically Multilinear Circuits*
- **Author(s)**: Mrinal Kumar, Rafael Oliveira, and Ramprasad Saptharishi
- **Copyright**: Copyright © Mrinal Kumar, Rafael Oliveira, and Ramprasad Saptharishi (retained under CC BY 3.0).
- **Source**: `lipics-icalp-2019-78`; DOI: https://doi.org/10.4230/LIPIcs.ICALP.2019.78; LIPIcs ICALP 2019
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source publication. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, intermediate lemmas, and main results of Kumar, Oliveira, and Saptharishi (ICALP 2019) unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), generalized to arbitrary commutative semirings `K` (`[CommSemiring K]`):

- **Syntactic multi-`k`-icity & multilinearity** (Definitions 1 and 17) built directly on the upstream `Cslib.Circuits` / `Cslib.Circuits.Arithmetic` (`SPCircuit`, `SPFormula`, `Circuit (arithSignature K)`) carriers.
- **Parse-trees, snipped parse-trees, `Var(·)`, `Var(· : ·)`, gate quotients `[u : v]`, and right-heaviness** (Definitions 10, 11, 13; Remark 12; Lemma 14; Observations 15–16).
- **Edge-based frontier decompositions** for wires and gate quotients (Definition 18, Lemma 19).
- **Balancing with respect to `|Var(·)|`** (Theorem 20) for both fan-in-2 arithmetic circuits and unbounded fan-in `SPCircuit`s via binarization and virtual-node topological construction.
- **Potential-function depth-4 reduction** from balanced circuits (Lemma 21), **higher-depth `(ΣΠ)^Δ` reduction** (Theorem 8), **depth-4 `ΣΠΣΠ` reduction** (Theorem 7), and the **conditional superpolynomial lower bound for syntactically multilinear circuits** (Corollary 9).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/lipics_icalp_2019_78.lean` | Public umbrella exporting all submodules. |
| `Papers/lipics_icalp_2019_78/MultilinearVar.lean` | `varNorm`, `spVarInterpretation`, `spFormulaVar`, `spCircuitWireVar`, `spCircuitVar`, `spCircuitEdgeCount`, `IsSyntacticallyMultilinear` (Def. 1), `IsSyntacticallyMultiKic` (Def. 17), formula-to-circuit preservation. |
| `Papers/lipics_icalp_2019_78/ParseTree.lean` | `ParseTree`, `SnippedParseTree` (Def. 10), `wireVar`, `quotientVar` (Def. 11), `IsRightHeavy` & `makeRightHeavy` (Remark 12), `gateQuotient` (Def. 13), `sum_parseTree_val_eq_wirePoly` & `sum_snippedParseTree_val_eq_gateQuotient` (Lemma 14), monotonicity & multiplicativity (Obs. 15–16). |
| `Papers/lipics_icalp_2019_78/Frontier.lean` | `mulFrontier`, `addFrontier`, `mulQuotientFrontier`, `addQuotientFrontier` (Def. 18), `frontier_decomp_wire` & `frontier_decomp_quotient` (Lemma 19), reachable-filtered frontier variants. |
| `Papers/lipics_icalp_2019_78/CircuitTransform.lean` | `IsProductBalanced`, `IsGateBalanced`, `HasBalancedStepOn`, sum-flattening bridge (`IsProductBalanced.hasBalancedStepOn`, `IsGateBalanced.hasBalancedStepOn`), gate pruning (`exists_pruned_spCircuit`), and binarization (`exists_binarized_arithCircuit`). |
| `Papers/lipics_icalp_2019_78/BalancedTerms.lean` | Constant/affine base lemmas, frontier coordinatewise `sup` factorization, virtual nodes `BalNode`, rank ordering, and balanced term specifications (`exists_wire_balanced_terms`, `exists_quotient_balanced_terms`). |
| `Papers/lipics_icalp_2019_78/Balancing.lean` | Topological balanced-circuit construction proving Theorem 20 (`theorem_20_arithCircuit`, `theorem_20_spCircuit`). |
| `Papers/lipics_icalp_2019_78/MonomialExpansion.lean` | Monomial sparsity (`card_support_le_two_pow_varNorm`), explicit `ΣΠ` expansion (`monomialExpandFormula`), potential-function expansion (`expand_balanced_wire`), and Lemma 21 (`lemma_21_of_balanced`, `lemma_21_of_gateBalanced`, `lemma_21_of_productBalanced`). |
| `Papers/lipics_icalp_2019_78/DepthReduction.lean` | Inductive `(ΣΠ)^Δ` reduction (`depth_reduction_formula_of_balanced`), Theorem 8 (`theorem_8_depth_reduction`, `theorem_8_arithCircuit`), Theorem 7 (`theorem_7_depth_four`), and Corollary 9 (`corollary_9_superpoly_lower_bound`, `corollary_9_arithCircuit`). |
| `Papers/lipics_icalp_2019_78/NotesAndWitnesses.lean` | Non-degenerate intended-domain joint non-vacuity witnesses over `ℚ` and compiling counterexamples illustrating the boundary conditions documented in the formalization notes below. |

## Paper-to-Lean Result Mapping

| Source item (`paper.md`) | Lean declaration(s) in `Papers.lipics_icalp_2019_78` |
| :--- | :--- |
| Definition 1 (`paper.md:36`) | `IsSyntacticallyMultilinear`, `isSyntacticallyMultilinear_iff_multiKic_one` |
| Theorem 7 (`paper.md:85, 316`) | `theorem_7_depth_four` |
| Theorem 8 (`paper.md:89, 322`) | `theorem_8_depth_reduction`, `theorem_8_arithCircuit` |
| Corollary 9 (`paper.md:97`) | `corollary_9_superpoly_lower_bound`, `corollary_9_arithCircuit` |
| Definition 10 (`paper.md:129-134`) | `ParseTree`, `SnippedParseTree`, `RightReachable` |
| Definition 11 (`paper.md:136-140`) | `wireVar`, `quotientVar`, `varNorm` |
| Remark 12 (`paper.md:143`) | `IsRightHeavy`, `makeRightHeavy`, `isRightHeavy_makeRightHeavy` |
| Definition 13 (`paper.md:144-148`) | `gateQuotient`, `gateQuotient_self`, `gateQuotient_add_of_ne`, `gateQuotient_mul_of_ne` |
| Lemma 14 (`paper.md:149`) | `sum_parseTree_val_eq_wirePoly`, `sum_snippedParseTree_val_eq_gateQuotient` |
| Observation 15 (`paper.md:157-160`) | `wireVar_child_le`, `wireVar_mul`, `quotientVar_le_of_rightReachable`, `quotientVar_mul_of_rightReachable` (see Formalization Notes) |
| Observation 16 (`paper.md:162-167`) | `wireVar_le_of_rightReachable`, `quotientVar_add_wireVar_le`, `quotientVar_add_quotientVar_le` |
| Definition 17 (`paper.md:173`) | `IsSyntacticallyMultiKic`, `ArithCircuitIsMultiKic` |
| Definition 18 (`paper.md:191-202`) | `mulFrontier`, `addFrontier`, `mulQuotientFrontier`, `addQuotientFrontier` |
| Lemma 19 (`paper.md:205-212`, App. A) | `frontier_decomp_wire`, `frontier_decomp_quotient` (see Formalization Notes) |
| Theorem 20 (`paper.md:229-234`) | `theorem_20_arithCircuit`, `theorem_20_spCircuit` (see Formalization Notes) |
| Lemma 21 (`paper.md:279-286`) | `lemma_21_of_balanced`, `lemma_21_of_gateBalanced`, `lemma_21_of_productBalanced` |

## Formalization Notes

All main results of the paper (Theorem 7, Theorem 8, Corollary 9, Lemma 14, Lemma 21, and the balancing and frontier steps used to prove them) hold unconditionally and are formalized in full. During formalization, five minor boundary/formulation refinements in intermediate statements and proofs were identified (four verified by explicit counterexamples over `ℚ`, plus a proof-potential refinement in Lemma 21) and sharpened so that the full proof chain closes cleanly:

1. **Observation 15 (`paper.md:159-160`) — right-reachability guards for `Var(u : v)`**:
   The informal text states that `Var(u : v)` is monotonically non-increasing as `u` moves toward the leaves and that `Var(u : v) = Var(u₁) + Var(u₂ : v)` for any multiplication gate `u = u₁ × u₂` and any `v`. Because `v`-snipped parse trees snip `v` exclusively along the rightmost path, monotonicity holds along rightmost-path edges (`quotientVar_le_of_rightReachable`) rather than left-child edges of multiplication gates, and the product-gate identity requires `u ≠ v` and `RightReachable p u₂ v` (`quotientVar_mul_of_rightReachable`). Both edge cases are witnessed by `Papers.lipics_icalp_2019_78.counterexample_obs15_quotientVar` on the 2-gate circuit `g₀ = x₀ x₁, g₁ = g₀ x₂` over `ℚ`.

2. **Lemma 19, equation (1) (`paper.md:205-209`) — threshold lower bound `m ≥ 2`**:
   The informal statement allows any integer `m` with `0 < m ≤ |Var(u)|`. At `m = 1` on the right-heavy multilinear circuit `u = x₀ + 1` (with `|Var(u)| = 1`), the addition frontier contains only the constant child `1` (since `|Var(x₀)| = 1 ≮ 1`), so the frontier sum evaluates to `1 ≠ x₀ + 1`. Requiring `2 ≤ m ≤ |Var(u)|` eliminates the input-leaf boundary case and yields the sharp decomposition `frontier_decomp_wire`. The `m = 1` failure is witnessed by `Papers.lipics_icalp_2019_78.counterexample_lemma19_eq1_m_eq_one`.

3. **Lemma 19, equation (2) (`paper.md:205-212`, App. A) — quotient-norm bound `m ≤ |Var(u : v)|`**:
   The informal statement assumes `|Var(v)| < m ≤ |Var(u)|`, which does not guarantee `m ≤ |Var(u : v)|`. On the 1-gate right-heavy multilinear circuit `u = x₁ · x₀` with `v = x₀` and `m = 2`, we have `|Var(v)| = 1 < 2 = m ≤ 2 = |Var(u)|`, yet `|Var(u : v)| = |Var(x₁)| = 1 < 2`, making both quotient frontiers empty so the RHS evaluates to `0 ≠ x₁ = [u : v]`. Requiring `1 ≤ m ≤ |Var(u : v)|` (and `|Var(v)| < m` only when needed; in fact `frontier_decomp_quotient` proves equation (2) under `1 ≤ m ≤ |Var(u : v)|` alone!) is sharp and suffices for every call site in Section 5. The boundary case is witnessed by `Papers.lipics_icalp_2019_78.counterexample_lemma19_eq2_without_quotientVar_hyp`.

4. **Theorem 20, bullet 3 (`paper.md:233`, proof `236-266`) — edge scalars and alternating balancing invariant**:
   In the Section 5 construction, each virtual node `G` with `|Var(G)| ≥ 2` is realized as a sum of products `pᵢ = ∏ⱼ Hᵢ,ⱼ` where `2 |Var(Hᵢ,ⱼ)| ≤ |Var(G)|` (relative to the parent sum gate `G`, not necessarily relative to `|Var(pᵢ)|`, which can be smaller than `|Var(G)|`), while base nodes with `|Var(G)| = 1` use linear combinations `c₀ + c₁ xᵢ` (which require weighted addition edges in `SPCircuit` when `c₁ ∉ ℕ`). We formalize this sharp alternating invariant as `IsGateBalanced` and prove Theorem 20 (`theorem_20_arithCircuit`, `theorem_20_spCircuit`) with `IsGateBalanced`, which feeds directly into Lemma 21 (`lemma_21_of_gateBalanced`) via `HasBalancedStepOn`. We also prove Lemma 21 under the literal product-balancing predicate `IsProductBalanced` (`lemma_21_of_productBalanced`), and witness in `Papers.lipics_icalp_2019_78.counterexample_thm20_unweighted_product_balanced_neg_X` that without weighted addition edges, no syntactically multilinear `IsProductBalanced` circuit over `ℚ` (even with arbitrary field constants `.const a`) can compute `-x₀`.

5. **Lemma 21 proof potential (`paper.md:307-309`)**:
   In the Section 6 case split for an internal factor `g` with `|Var(g)| > t`, the text compares `|Var(∏ gᵢ,ⱼ)|` against `3t/4` and writes `|Var(gᵢ,ⱼ)| ≤ t/2`. Because `g` satisfies `2 |Var(gᵢ,ⱼ)| ≤ |Var(g)|` (not `≤ t`), splitting instead at `3 |Var(g)| / 4` guarantees in both cases that the potential `Φ(L) = 16 · ∑ |Var(u)| - t · #{u ∈ L : 16 |Var(u)| ≥ t}` drops by at least `t` per expansion step, yielding the recursion-depth bound `16 |Var(g₀)| / t` directly (`expand_balanced_wire`).
