# Walking on SR-Automata to Detect Grammar Ambiguity (`arXiv:1902.02439v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Paola Quaglia's *Walking on SR-automata to detect grammar ambiguity*
(`arXiv:1902.02439v1`), proved completely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Walking on SR-automata to detect grammar ambiguity*
- **Author(s)**: Paola Quaglia
- **Copyright**: Copyright © 2019 Paola Quaglia (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/1902.02439v1 (`arXiv:1902.02439v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by
  or affiliation with the original authors or copyright holders is implied.

## Overview

Starting from an arbitrary context-free grammar `g : ContextFreeGrammar T` (Mathlib) and any LR
parsing table `(𝒜, ℒ𝒜)` consisting of a characteristic automaton `𝒜` and lookahead function `ℒ𝒜`
(covering LR(0), SLR(1), LALR(1), and LR(1) uniformly), this package constructs the associated
SR-automaton `𝒮`, proves its exact execution equivalence with nondeterministic shift-reduce
parsing (Theorem 3.3 and Corollary 3.4), establishes the bidirectional conflict-based
characterization of grammar ambiguity (Theorem 4.1) together with its determinism corollary,
defines the forgetful approximate transition relations (Definition 4.2, packaged as an upstream
`Cslib.LTS`), proves language over-approximation and conflict-path decomposition (Equations (1)
and (2)) as well as soundness of the guessing-and-validation strategy, and replays the paper's
complete worked example `𝒢₁` (`E → E + E | a`) alongside a deterministic non-regular unambiguous
grammar (`S → a S b | c`).

## Main Results & Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) (`namespace Papers.arxiv_1902_02439`) |
| :--- | :--- |
| Section 2: CFG, rightmost/leftmost derivations, ambiguity (`main.tex:749-787, 1128-1130`) | `AugSym`, `RightmostStep`, `RightmostDeriv`, `LeftmostDeriv`, `ParseTree`, `IsAmbiguous`, `mem_language_iff_exists_rightmostDeriv`, `isAmbiguous_iff_parseTree`, `isAmbiguous_iff_leftmost` |
| Section 2: Characteristic automaton, parsing table `(𝒜, ℒ𝒜)`, conflicts, shift-reduce parser (`main.tex:790-831`) | `LR0Item`, `LR0Closure`, `CharacteristicAutomaton`, `ParsingTable`, `HasSRConflict`, `HasRRConflict`, `HasConflict`, `IsDeterministic`, `SRParseStep`, `SRParseAccepts`, `srParseAccepts_iff_rightmostDeriv`, `lr0ParsingTable`, `slr1ParsingTable` |
| Definition 3.1: SR-automaton layout (`main.tex:862-893`) | `SRLabel`, `SRAutomaton`, `CharacteristicAutomaton.opening`, `ParsingTable.toSRAutomaton` |
| Definition 3.2: SR-automaton execution & language (`main.tex:946-988`) | `SRConfig`, `initConfig`, `SRAExecStep`, `SRAExecStar`, `SRAutomaton.language` |
| Theorem 3.3 (`th:tableAndSR`, `main.tex:1021-1043`) | `theorem_tableAndSR_forward`, `theorem_tableAndSR_backward`, `theorem_tableAndSR` |
| Corollary 3.4 (`cor:tableAndSR`, `main.tex:1091-1096`) | `corollary_tableAndSR` |
| Section 4: Execution steps in conflict on `x` (`main.tex:1134-1145`) | `StepsInConflict` |
| Theorem 4.1 (`th:ambiguity`, `main.tex:1151-1180`) | `theorem_ambiguity` |
| Section 1: Deterministic parsing table implies unambiguity (`main.tex:687-688`) | `not_isAmbiguous_of_isDeterministic` |
| Definition 4.2: Approximate transition relations (`main.tex:1237-1249`) | `StrongShift`, `StrongReduce`, `StrongReduceStar`, `WeakStep`, `SRAutomaton.weakLTS`, `WeakWord`, `SRAutomaton.approxLanguage` |
| Section 1 & 4: Over-approximation, Equations (1)–(2) (`eq:rr`, `eq:sr`), guessing & validation (`main.tex:723-725, 1271-1419`) | `weakWord_of_sraExecStar`, `language_le_approxLanguage`, `grammar_language_le_approxLanguage`, `guess`, `Validates`, `mem_guess_of_validates`, `rrConflict_path_decomp`, `srConflict_path_decomp`, `isAmbiguous_of_validated_rr`, `isAmbiguous_of_validated_sr` |
| Figure 1 & Section 4 walkthrough: `𝒢₁` (`E → E + E \| a`) (`main.tex:899-923, 1423-1480`) | `g1Grammar`, `g1ParsingTable`, `g1_hasSRConflict_5_plus`, `g1_validates_a`, `g1_validates_a_plus_a`, `g1_accept_branch₁`, `g1_accept_branch₂`, `g1_isAmbiguous` |
| Unambiguous non-regular grammar witness (`S → a S b \| c`) | `unambigGrammar`, `unambigParsingTable`, `unambigParsingTable_isDeterministic`, `unambigGrammar_not_isAmbiguous`, `unambig_acb_mem_srLanguage` |

## Modules

- `Papers/arxiv_1902_02439.lean`: top-level export module.
- `Papers/arxiv_1902_02439/Grammar.lean`: augmented symbols, rightmost/leftmost derivations,
  parse trees, and equivalence of ambiguity definitions on `Mathlib.Computability.ContextFreeGrammar`.
- `Papers/arxiv_1902_02439/ParsingTable.lean`: LR(0) items, characteristic automata, LR parsing
  tables, conflicts, shift-reduce soundness and completeness, and canonical LR(0)/SLR(1) tables.
- `Papers/arxiv_1902_02439/SRAutomaton.lean`: SR-automata (Definitions 3.1–3.2), Theorem 3.3,
  and Corollary 3.4.
- `Papers/arxiv_1902_02439/Ambiguity.lean`: conflicting steps, Theorem 4.1, determinism
  corollary, approximate transition relations (Definition 4.2 on `Cslib.LTS`), over-approximation,
  Equations (1)–(2), and guessing/validation soundness.
- `Papers/arxiv_1902_02439/ExampleG1.lean`: worked example `𝒢₁` (6-state Bison table and full
  Section 4 validation trace) and deterministic unambiguous grammar witness `S → a S b | c`.

## Conventions

- **Stack orientation**: State stacks and production stacks are represented as Lean `List`s with
  the top of stack at the head (`List.head?`), so reading a production stack `t` from top to
  bottom directly yields the rightmost derivation production list `[p_1, ..., p_k]`. The paper's
  displayed stacks list elements bottom-to-top (top at rightmost), which is the list reversal.
- **Typographical note on Theorem 4.1**: At `main.tex:1178`, the source statement prints
  `𝒞 ⇝ 𝒞'` twice where `𝒞''` is bound immediately above (`main.tex:1176`) and used in the
  accompanying proof (`main.tex:1216, 1222`); `theorem_ambiguity` formalizes the intended
  statement comparing `C ⇝ C'` and `C ⇝ C''`.
