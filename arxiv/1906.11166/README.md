# On Free Completely Iterative Algebras (`arXiv:1906.11166`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of Jiří Adámek, *"On free completely iterative algebras"*
(`arXiv:1906.11166`), proved unconditionally under standard Lean axioms in
`namespace Papers.arxiv_1906_11166`.

## Source & Attribution

- **Title**: *On free completely iterative algebras*
- **Author(s)**: Jiri Adamek
- **Copyright**: Copyright © 2019 Jiri Adamek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1906.11166 (`arXiv:1906.11166v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

The root entry point `Papers/arxiv_1906_11166.lean` re-exports all twelve submodules under
`namespace Papers.arxiv_1906_11166`:

| Module | Contents |
| :--- | :--- |
| `OrderCompletion.lean` | Conservative cpo-completions (`IsConservativeCompletion`, `HasSameConservativeCompletion`, uniqueness up to order isomorphism) and abstract cut systems (`CutSystem`, `CutSystem.completePartialOrder`, `CutSystem.isConservativeCompletion`, `CutSystem.scottContinuous_ext_of_subposet`). |
| `PolynomialFunctors.lean` | Finitary signatures `Signature`, polynomial endofunctors `H_Σ`, `W`-types (`PhiSigma`) and `M`-types (`PsiSigma`), tree cuttings `cutW`/`cutM`, and Section 2 order-by-cutting results. |
| `Chains.lean` | Initial-algebra `ω`-chain (`F^n 0`), terminal-coalgebra `ωᵒᵖ`-chain (`F^n 1`), canonical embedding `uBar : μF ↪ F^ω 1`, cutting operators `cutOp` (`r_n`), cut-system cpo `omegaLimitCutSystem`, and natural-transformation lifts (Section 3.1–3.4, 3.11(1)). |
| `WorrellTerminal.lean` | Worrell's `(ω + ω)`-step terminal coalgebra `νF` (`terminalCoalg`, `isTerminal_terminalCoalg`), the bicontinuous case (`isIso_stepOmega_of_bicontinuous`, `isIso_termEmbed_of_bicontinuous`), `initToTerm : μF ↪ νF`, `kHat : νH_Σ → νF`, and polynomial functor identifications (Section 3.3(1), 3.8, 3.10, 3.11(2)). |
| `TransfiniteTerminal.lean` | Global ordinal-indexed terminal-coalgebra chain `F^i 1` (`terminalChain`, Notation 3.5). |
| `TransfiniteInitial.lean` | Global ordinal-indexed initial-algebra chain `F^i 0` (`initialChain`, Notation 3.5). |
| `TransfiniteMaps.lean` | Natural-transformation lifts `ε̂_i` and `ε̃_i` on transfinite chains, uniqueness, and identification with the `ω`-chains at finite ordinals and `ω` (Lemma 3.6, Remark 3.7). |
| `Presentations.lean` | Presentations `ε : H_Σ ↠ F`, finitary-iff-presentable equivalence, contextual `ε`-equations and variety equivalence (`algEquivEpsVariety`), quotient initial algebras `μF ≅ Φ_Σ / ~`, quotient terminal coalgebras `νF ≅ Ψ_Σ / ≈`, split epimorphism `kHat`, cutting commutation (`natTransTermOmega_comp_cutOp`), and the Case-1 counterexample `literalEpsEquations_not_equiv` (Section 4.1–4.9, Proposition 4.14). |
| `CuttingOrder.lean` | Cutting order on `μF` and `νF`, equivalence with the induced order from `F^ω 1` (`cuttingOrderLe_iff_omegaLimitLe`), universal conservative cpo-completion (`initAlg_isConservativeCompletion`, `termCoalg_isConservativeCompletion`, `termCoalg_hasSameConservativeCompletion_initAlg`), continuous-extension uniqueness of `τ` and `τ⁻¹`, bicontinuous corollary (`initToTerm_isConservativeCompletion`), and cutting maps `termCutToInit` (`∂_n`) (Section 4.10–4.17). |
| `FreeIterative.lean` | Free algebras `ΦX`, quotient presentation `Phi_quot_iso`, recursive equations and completely iterative algebras (`RecursiveEquation`, `IsSolution`, `IsCompletelyIterative`), Milius's theorem `ΨX = ν(F(-) + X)` (`PsiAlg_isCompletelyIterative`, `Psi_universal`), and order-theoretic characterizations of `ΨX` for bicontinuous and general finitary functors (Section 5). |
| `ApproxSolutions.lean` | Repaired approximate solutions `approxSol` (`e†_n`), identity `e†_n = ∂_n ∘ e†`, monotonicity and join theorems (`approxSol_monotone`, `isLUB_approxSol`), approximate coalgebra homomorphisms (`approxHom_monotone`, `isLUB_approxHom`), recursive equations in `ΨY` (`approxSolPsi_monotone`, `isLUB_approxSolPsi`), and the Case-1 counterexample `approxSolLiteral_not_monotone_and_not_le_sol` (Section 6). |
| `Examples.lean` | Concrete examples `A × -`, `Id`, `List`, deterministic automata, bounded powerset `P_k` (bicontinuous), Aczel–Mendler `(-)_2^3` (bicontinuous), finite powerset `P_f` (finitary, not bicontinuous, neither `ν P_f` nor `Ψ_{P_f} X` is a cpo), Case-1 counterexamples `ex2_5_1_literal_proper_prefix_false` and `ex5_6_1_literal_strict_lt_false`, and the non-degenerate joint witness `headline_nondegenerate_witness`. |

## Formalization Map

All declarations below reside in `namespace Papers.arxiv_1906_11166`.

| Paper item (`main.tex:line`) | Formalized declaration(s) |
| :--- | :--- |
| §2 Remark 2.1 (`144–177`) | `Signature`, `Signature.functor`, `Signature.initAlg`, `Signature.isInitialInitAlg`, `Signature.termCoalg`, `Signature.isTerminalTermCoalg`, `PhiSigma`, `PsiSigma`, `embedW`, `embedW_injective` |
| §2 Example 2.2 (`179–190`) | `unarySig`, `unaryFunctor`, `unarySigIso`, `unaryPhiEquiv`, `unaryPsiEquiv`, `listSig`, `listFunctor`, `listSigIso` |
| §2 Notation 2.3 & Def 2.4 (`193–204`) | `leafW`, `cutW`, `cutM`, `treeCutSystem`, `treeCompletePartialOrder`, `finiteTreePartialOrder`, `embedWOrderEmbedding` |
| §2 Example 2.5 (`206–216`) | `unaryPsiCut`, `unaryPsi_le_iff` (repaired), `ex2_5_1_literal_proper_prefix_false` (Case-1 counterexample; see Formalization Notes) |
| §2 Remark 2.6 (`218–232`) | `psiSigma_isLUB_cut`, `psiSigma_strictMono_finite_and_unique_upperBound`, `psiSigma_directed_unique_chain_upperBound` |
| §2 Corollary 2.7 (`234–236`) | `psiSigma_hasDirectedSups`, `treeCompletePartialOrder` |
| §2 Remark 2.8 (`242–257`) | `HasDirectedSups`, `IsCompactElement`, `IsConservativeCompletion`, `HasSameConservativeCompletion`, `isConservativeCompletion_unique_iso`, `psiSigma_isConservativeCompletion` |
| §3 Notation 3.1 (`265–290`) | `initialOmegaChain`, `initialOmegaColimit`, `initialOmegaAlg`, `isInitial_initialOmegaAlg`, `terminalOmegaChain`, `terminalOmegaLimit`, `uBar`, `uBar_unique`, `uBar_injective`, `cutOp` |
| §3 Theorem 3.2 (`293–300`) | `omegaLimitCutSystem`, `omegaLimitCompletePartialOrder`, `omegaLimit_hasDirectedSups`, `omegaLimit_existsUnique_upperBound_of_strictMono` |
| §3 Example 3.3 (`302–314`) | `polyInitIso`, `polyTermIso`, `poly_cutOp_eq_cutM`, `polyToOmegaOrderIso`, `finPowerset` |
| §3 Remark 3.4 (`317–325`) | `cutToInit`, `cutOp_eq_cutToInit_comp_uBar` |
| §3 Notation 3.5 (`329–337`) | `initialChain`, `initialChain_isColimit_at`, `terminalChain`, `terminalChain_isLimit_at` |
| §3 Lemma 3.6 (`339–412`) | `natTransTerminalChain`, `natTransTerminalChain_succ`, `existsUnique_natTransTerminalChain`, `natTransInitialChain`, `natTransInitialChain_succ`, `existsUnique_natTransInitialChain` |
| §3 Remark 3.7 (`414–416`) | `natTransTermOmega`, `natTransTermOmega_comp_termProj`, `natTransTerminalChain_omega`, `natTransInitialChain_omega` |
| §3 Remark 3.8 (`419–428`) | `stepOmega`, `stepOmega_injective`, `postOmegaChain`, `terminalCoalgCarrier`, `termEmbed`, `termEmbed_injective`, `stepOmegaOmega_bijective`, `terminalCoalg`, `isTerminal_terminalCoalg`, `isIso_stepOmega_of_bicontinuous`, `isIso_termEmbed_of_bicontinuous` |
| §3 Example 3.9 (`430–432`) | `finPowersetInfElement`, `finPowerset_stepOmega_not_surjective`, `finPowerset_not_preservesOmegaOpLimits`, `finPowerset_termEmbed_not_surjective` |
| §3 Remark 3.10 (`434–440`) | `initToTerm`, `initToTerm_isAlgHom`, `initToTerm_isCoalgHom`, `initToTerm_comp_termEmbed`, `initToTerm_injective` |
| §3 Lemma 3.11 (`446–476`) | `natTransInitOmega`, `natTransInitOmega_isAlgHom`, `kHat`, `kHat_isCoalgHom`, `kHat_isAlgHom`, `kHat_comp_termEmbed`, `initToTerm_comp_kHat` |
| §4 Def 4.1 (`493–496`) | `Presentation` |
| §4 Prop 4.2 & Rem 4.3 (`498–512`) | `canonicalPresentation`, `preservesFilteredColimits_of_presentation`, `hasPresentation_iff_finitary`, `EpsEquation`, `SatisfiesEpsEquations`, `EpsVariety`, `algEquivEpsVariety` (repaired), `LiteralEpsEquation`, `literalEpsEquations_not_equiv` (Case-1 counterexample; see Formalization Notes) |
| §4 Corollary 4.4 (`513–515`) | `EpsCong`, `initQuotAlg`, `isInitial_initQuotAlg`, `initAlgQuotIso` |
| §4 Example 4.5 (`517–522`) | `finPowersetPresentation`, `finPowerset_preservesFilteredColimits` |
| §4 Rem 4.6 & Thm 4.7 (`525–539`) | `epsInfCong`, `epsInfCong_iff_polyToTermCoalg_eq`, `termCoalgQuot`, `termCoalgQuotIso`, `isTerminal_termCoalgQuot` |
| §4 Rem 4.8 & Lem 4.9 (`542–574`) | `kStar`, `kStar_comp_kHat`, `kHat_surjective`, `polyToTermCoalg_surjective` |
| §4 Def 4.10 & Ex 4.11 (`576–591`) | `cuttingOrderLe`, `cuttingOrderQuotLe`, `termCoalgPartialOrder`, `initAlgPartialOrder` |
| §4 Not 4.12 & Rem 4.13 (`593–607`) | `initBot`, `termBot`, `initBot_le`, `termBot_le`, `kHat_monotone`, `kHat_bot`, `natTransInitOmega_monotone`, `natTransInitOmega_bot` |
| §4 Proposition 4.14 (`610–666`) | `natTransTermOmega_comp_cutToInit`, `natTransTermOmega_comp_cutOp` |
| §4 Theorem 4.15 (`673–794`) | `cuttingOrderLe_iff_omegaLimitLe`, `cuttingOrderQuotLe_iff_omegaLimitLe`, `omegaLimit_isCompactElement_cut`, `initAlg_isConservativeCompletion`, `termCoalg_isConservativeCompletion`, `termCoalg_hasSameConservativeCompletion_initAlg`, `terminalCoalgStr_unique_continuous_ext`, `stepOmegaOmega_unique_continuous_ext` |
| §4 Corollary 4.16 (`797–799`) | `termEmbedOrderIso`, `termCoalg_hasDirectedSups`, `initToTerm_isConservativeCompletion` |
| §4 Remark 4.17 (`804–811`) | `termCutToInit`, `termCutToInit_zero`, `termCutToInit_succ`, `termCutToInit_monotone_index`, `isLUB_initToTerm_comp_termCutToInit`, `kHat_comp_termCutToInit`, `poly_termCutToInit_eq_cutW` |
| §5 Rem 5.2, Not 5.3, Rem 5.4, Cor 5.5 (`821–849`) | `plusConst_preservesFilteredColimits`, `plusConst_preservesOmegaOpLimits`, `Presentation.plusConst`, `Phi`, `PhiAlg`, `PhiEta`, `Phi_universal`, `plusConst_eps_eq_iff`, `EpsCongOnVars`, `epsCongOnVars_iff_epsCong_plusConst`, `PhiQuotAlg`, `Phi_quot_iso` |
| §5 Examples 5.6 (`851–876`) | `idPhi_lt_iff` (repaired), `ex5_6_1_literal_strict_lt_false` (Case-1 counterexample), `unaryPhiEquiv`, `unaryPsi_le_iff`, `automataSig`, `automataFunctor`, `automataSigIso`, `boundedPowerset`, `boundedPowersetPresentation` |
| §5 Rem 5.7, Def 5.8, Ex 5.9 (`879–907`) | `RecursiveEquation`, `IsSolution`, `isSolution_iff`, `IsCompletelyIterative`, `IsCompletelyIterative.sol`, `approxSol_poly_eq_cutW` |
| §5 Theorem 5.10 (`915–919`) | `Psi`, `PsiAlg`, `PsiEta`, `PsiAlg_isCompletelyIterative`, `Psi_universal`, `terminalCoalgAsAlg_isCompletelyIterative`, `terminalCoalgAsAlg_initial_completelyIterative` |
| §5 Not 5.11 & Cor 5.12 (`922–932`) | `PhiPartialOrder`, `PsiPartialOrder`, `PhiToPsiOrderEmbedding`, `Psi_hasDirectedSups`, `PhiToPsi_isConservativeCompletion`, `PsiPlusConstStr_unique_continuous_ext`, `PsiAlg_str_unique_continuous_ext` |
| §5 Example 5.13 (`936–968`) | `unaryPsiEquiv`, `boundedPowerset_preservesOmegaOpLimits`, `automataSigIso`, `aczelMendler`, `aczelMendlerPresentation`, `aczelMendler_eps_equations`, `aczelMendler_preservesOmegaOpLimits` |
| §5 Corollary 5.14 (`971–974`) | `Psi_hasSameConservativeCompletion_Phi`, `PsiPlusConstStr_unique_continuous_ext`, `PsiAlg_str_unique_continuous_ext` |
| §5 Example 5.15 (`978–986`) | `finPowerset_termCoalg_not_cpo`, `finPowerset_psi_not_cpo` |
| §6 Def 6.1 & Ex 6.2 (`1004–1027`) | `approxSol` (repaired), `approxSol_eq_sol_comp_termCutToInit`, `approxSol_poly_eq_cutW`, `approxSolLiteral`, `approxSolLiteral_not_monotone_and_not_le_sol` (Case-1 counterexample; see Formalization Notes) |
| §6 Theorem 6.3 (`1030–1090`) | `approxSol_monotone`, `isLUB_approxSol`, `sol_eq_lifted_comp_kHat`, `approxSol_eq_lifted_comp_natTransInitOmega` |
| §6 Def 6.4 & Cor 6.5 (`1093–1113`) | `approxHom`, `coalgEquation`, `approxHom_monotone`, `isLUB_approxHom` |
| §6 Corollary 6.6 (`1118–1120`) | `RecursiveEquation.toPlusConst`, `isSolution_toPlusConst_iff`, `approxSolPsi`, `approxSolPsi_monotone`, `isLUB_approxSolPsi` |
| Non-degenerate joint witness | `headline_nondegenerate_witness` |

## Formalization Notes

During formalization of `arXiv:1906.11166`, three minor oversights in the source text were
encountered where the literal wording fails on edge cases; in each case we prove a public
counterexample theorem under standard Lean axioms together with the sharp repaired statement and
all downstream consequences:

1. **Variable context for nullary `ε`-equations (Remark 4.3, `main.tex:507–511`, `arXiv:1906.11166`)**:
   Following Remark 4.3, `ε`-equations `σ(x₁, …, xₙ) = τ(y₁, …, yₘ)` are defined with the variable
   set restricted literally to `X = {x₁, …, xₙ, y₁, …, yₘ}`. When `n = m = 0`, this context is
   empty (`X = ∅`), so `ε_∅` cannot capture nullary identities that hold on every nonempty set
   `Y` while failing on `∅`. For the finitary functor `F(∅) ≃ Bool`, `F(X) ≃ 1` (`X ≠ ∅`)
   presented by two constants `Σ₀ = Bool`, the two-element `Σ`-algebra `Bool` satisfies all
   literal `ε`-equations yet is not induced by any `F`-algebra. This is proved in
   `Papers.arxiv_1906_11166.literalEpsEquations_not_equiv` (using `LiteralEpsEquation`).
   Allowing a finite variable context `Fin k` (`EpsEquation`, i.e. contextual equations where an
   extra dummy variable `x` may appear in the context) yields the full equivalence of categories
   `Papers.arxiv_1906_11166.algEquivEpsVariety` and all downstream quotient results.

2. **Index shift in approximate solutions (Definition 6.1, `main.tex:1013`, `arXiv:1906.11166`)**:
   In the inductive square defining `e†_{k+1} : X → μF`, the left vertical arrow is written
   `id + ∂_k : FX + νF → FX + μF` rather than `id + ∂_{k+1}`. With `id + ∂_k`, when `e(x)` maps
   directly into the parameter summand `νF`, `e†_{k+1}(x)` applies `∂_k` (depth `k`) instead of
   `∂_{k+1}` (depth `k + 1`), so `e†_n` disagrees with `∂_n ∘ e†`, fails to be monotone in `k`,
   and need not satisfy `m ∘ e†_k ≤ e†`. On the concrete signature `Σ₀ = {p}`, `Σ₁ = {s}`,
   `Σ₂ = {f}` with equation `x₀ = f(x₁, s(p))`, `x₁ = s(p)` (`def6_1CounterexampleSig`,
   `def6_1CounterexampleEq`), we prove in
   `Papers.arxiv_1906_11166.approxSolLiteral_not_monotone_and_not_le_sol` that
   `approxSolLiteral` fails both `e†_1 ≤ e†_2` and `m ∘ e†_2 ≤ e†`. Replacing `id + ∂_k` by
   `id + ∂_{k+1}` (`Papers.arxiv_1906_11166.approxSol`) recovers the exact identity
   `e†_n = ∂_n ∘ e†` (`approxSol_eq_sol_comp_termCutToInit`), Example 6.2 (`approxSol_poly_eq_cutW`),
   Theorem 6.3 (`approxSol_monotone`, `isLUB_approxSol`), Corollary 6.5 (`isLUB_approxHom`), and
   Corollary 6.6 (`isLUB_approxSolPsi`).

3. **Non-strict prefixes in the cutting order for `A × -` and `Id` (Example 2.5(1), `main.tex:210`, and Example 5.6(1), `main.tex:854`, `arXiv:1906.11166`)**:
   Example 2.5(1) writes `(u, x) < (v, y)` iff "`u` is a proper prefix of `v` and `x = p`", and
   Example 5.6(1) (`F = Id`) writes `(n, x) < (m, y)` iff "`n < m` and `x = p`". When `u = v`
   (respectively `n = m`) and `x = p ≠ y`, cutting at depth `|u|` yields `∂_{|u|}(u, y) = (u, p)`,
   so `(u, p) < (u, y)` holds in the cutting order even though `u` is not a proper prefix of `u`
   (and `¬ (n < n)`). (Example 5.6(2) at `main.tex:864` already writes non-strict "prefix".)
   We prove the concrete counterexamples
   `Papers.arxiv_1906_11166.ex2_5_1_literal_proper_prefix_false` and
   `Papers.arxiv_1906_11166.ex5_6_1_literal_strict_lt_false`, together with the exact
   characterizations `Papers.arxiv_1906_11166.unaryPsi_le_iff` (non-strict prefix `u <+: v`)
   and `Papers.arxiv_1906_11166.idPhi_lt_iff` (`(n, x) ≠ (m, y) ∧ n ≤ m ∧ x = p`).
