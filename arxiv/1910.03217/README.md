# Understanding the Expressive Power of Unhygienic Substitution in Metaprogramming via Combinatory Logic (`arXiv:1910.03217v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Martin Lester, *Understanding the Expressive Power of Unhygienic Substitution in Metaprogramming via Combinatory Logic* (`arXiv:1910.03217v1`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on top of `Cslib.SKI` and `Cslib.LambdaCalculus.Named.Untyped`.

## Source & Attribution

- **Title**: *Understanding the Expressive Power of Unhygienic Substitution in Metaprogramming via Combinatory Logic*
- **Author(s)**: Martin Lester
- **Copyright**: Copyright © 2019 Martin Lester (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1910.03217v1 (`arXiv:1910.03217v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live inside `namespace Papers.arxiv_1910_03217` and are re-exported by `Papers/arxiv_1910_03217.lean`. The formalization reuses `Cslib.SKI` (`S, K, I, B, C`, reduction, confluence, and `SKI.Polynomial`) and `Cslib.LambdaCalculus.Named.Untyped.Term` (`Term`, `fv`, `AlphaEquiv`, `Context`, `Context.fill`) from `Cslib`.

| Module | Paper Section (`main.tex`) | Formalized Contents |
| :--- | :--- | :--- |
| `CombinatoryLogic.lean` | §2.1 (`170-213`), §2.2 (`214-226`) | `S, K, I, B, C` rewrite rules on `Cslib.SKI`, expressibility of `I` as `S K K` and `I`-elimination (`elimI`), bracket abstraction `A_x[E]` (`bracketAbs`, `bracketTranslate`) with soundness, and non-compositionality of standard bracket abstraction (`bracketTranslate_not_compositional`). |
| `Kiselyov.lean` | §2.2 (`227-245`), §3.2 (`418-427`), §4 (`549-552`) | Untyped de Bruijn `λ`-terms (`DBTerm`, `nodeSize`, `dbSize`), Kiselyov's compositional denotation domain (`KisDen`, `kiselyov`, `openDenotation`), compositionality (`kiselyov_compositional`), open-term closure identity (`kiselyov_absIter_depth`), operational soundness in `Cslib.SKI`, linear combinatory size under bounded scope depth (`kiselyov_skiSize_linear_of_bounded_depth`), and the `x y z` example (`xyz_openDenotation_example`). |
| `LambdaEAB.lean` | §2.3 (`246-286`), §3.1 (`349-409`) | Davies and Pfenning's `λ_e^{→□}` dual-context S4 modal type system (`EABTerm`, `EABTyping`, `EABRed`), code closedness (`eab_box_closed`), `codeApp` and `evalCode` examples, Davies–Pfenning thunking translation into STLC+`unit` (`trTy`, `trEAB`, `trEABSubst`, equivalence, type preservation, `letbox` simulation with `()` or any closed term, unconditional `≤ 3 * size` linear bound), and composed compositional linear translation into `Cslib.SKI` (`trDBEAB`, `eabToKisDen`). |
| `LambdaS.lean` | §2.4 (`287-339`), §3.2 (`410-535`) | Staged unhygienic `λ_S` (`LambdaS`, `LambdaSRed` with `unbox (box v) → v`), variable capture example (`captureExample_reduces`), failure of standard `α`-equivalence (`alpha_equiv_fails_in_lambdaS`), dynamic binding-order example (`dynamicBindingExample_reduces`, `dynamicBindingExample_captured_index`), `n!` closure-set denotations (`closureSetDenotation_card_le_factorial`, pairwise `Cslib.SKI` non-joinability `leftAppChain_closures_pairwise_non_equiv`, exact `n!` lower bound `leftAppChain_closureSet_card_eq_factorial`, and `3! = 6` for `x y z`), canonical representative and `S_n` argument-permuting combinators (`permCombinator`, group laws, universal recovery `permCombinator_recovers_permCL`, applicative Kiselyov recovery, `rev3_recovers_reversed_xyz`), and impossibility of a single static binding order (`no_single_static_order`). |

## Source-to-Lean Correspondence

- **§2.1 Combinator rewrite rules (`main.tex:177-185`)**: `combinator_S_red`, `combinator_K_red`, `combinator_I_red`, `combinator_B_mred`, `combinator_C_mred`.
- **§2.1 Expressibility of `I` via `S, K` (`main.tex:200-201`)**: `skk_mred_self`, `elimI_isIFree`, `elimI_mred_sound`.
- **§2.1 Bracket abstraction `A_x[E]` (`main.tex:187-197`)**: `bracketAbs`, `bracketAbs_fv`, `bracketAbs_correct`, `bracketTranslate`, `bracketTranslate_abs_correct`.
- **§2.2 Non-compositionality of bracket abstraction (`main.tex:216-226`)**: `bracketTranslate_not_subterm_abs`, `bracketTranslate_not_compositional`.
- **§2.2 & §3.2 Kiselyov's compositional open-term semantics (`main.tex:227-245, 418-427, 549-552`)**: `kiselyov`, `openDenotation`, `kiselyov_compositional`, `kiselyov_absIter_depth`, `kiselyov_beta_eval`, `kiselyov_skiSize_linear_of_bounded_depth`, `openDenotation_size_linear_of_bounded_depth`, `xyz_openDenotation_example`.
- **§2.3 Davies and Pfenning's `λ_e^{→□}` (`main.tex:246-275`)**: `EABTerm`, `EABTyping`, `EABRed`, `eab_box_closed_fv`, `eab_box_closed`, `codeApp_typing`, `codeApp_reduces`, `evalCode_typing`, `evalCode_reduces`.
- **§3.1 Translating `λ_e^{→□}` (`main.tex:349-409`)**: `trTy`, `trEAB`, `trEABSubst`, `trEAB_eq_trEABSubst`, `trEAB_typing`, `trEAB_simulates_letbox`, `trEAB_replaceUnit_simulates_letbox`, `trEAB_size_linear`, `trDBEAB`, `trDBEAB_dbSize_linear`, `eabToKisDen`, `eabToKisDen_compositional`, `eabToKisDen_box_unthunk`, `eabToKisDen_letbox_sound`, `eabToKisDen_size_linear`, `lambdaEAB_nonvacuity_witness`.
- **§2.4 Unhygienic substitution in `λ_S` (`main.tex:287-339`)**: `LambdaS`, `LambdaSRed`, `captureExample_reduces`.
- **§3.2 Failure of `α`-equivalence & dynamic binding order (`main.tex:430-452`)**: `alpha_equiv_fails_in_lambdaS`, `dynamicBindingExample_reduces`, `dynamicBindingExample_captured_index`, `lambdaS_examples_nonvacuity_witness`.
- **§3.2.1 Set of `n!` closures as denotation (`main.tex:453-475`)**: `closureSetDenotation`, `closureSetDenotation_card_le_factorial`, `leftAppChain_closures_pairwise_non_equiv`, `leftAppChain_closureSet_card_eq_factorial`, `xyz_closureSet_card_eq_six`.
- **§3.2.2 Canonical representative & permutation combinators (`main.tex:476-535`)**: `canonicalDenotation`, `permCombinator`, `permCombinator_spec`, `permCombinator_one`, `permCombinator_mul`, `permCombinator_inv_cancel`, `closureOrbitEquiv_equivalence`, `permCombinator_recovers_permCL`, `permCombinator_recovers_permDenotation_of_applicative`, `rev3_recovers_reversed_xyz`, `no_single_static_order`.

## Formalization Notes

- **Prose claims formalized**: The source preprint `arXiv:1910.03217v1` states its calculi, translations, examples, and quantitative expressivity arguments in prose and display equations rather than numbered theorem environments. Every formal definition, translation, example, and mathematical claim in Sections 2 and 3 is formalized faithfully under standard Lean axioms.
- **Minor typographical clarification in §3.1 (`main.tex:374-375`)**: In the display table for Davies and Pfenning's translation, the `let box` line omits the binder `u =` on the left-hand side and the return type `A` after `\unit \rightarrow`. We formalize the standard Davies–Pfenning rule `let box u = E₁ in E₂ ↦ (λ x : unit → A. [x () / u] E₂) E₁`, matching `main.tex:257, 261, 372`.
- **Binder-ordering phrasing in §3.2.2 (`main.tex:489-492`)**: The prose describes closing an open term under lambdas binding free variables in decreasing order and illustrates with `x < y < z` that `⟦x y z⟧` is `⟦λ x. λ y. λ z. x y z⟧`. Closing in decreasing order from innermost to outermost (`λ z`, then `λ y`, then `λ x`) yields the ascending left-to-right binder prefix `λ x. λ y. λ z`, which `canonicalVars` and `canonicalDenotation` implement directly.
- **Linearity assumptions in §2.2 & §3.1 (`main.tex:98-99, 126, 400-401`)**: The translation from `λ_e^{→□}` to unaugmented `λ`-calculus satisfies unconditional linear bounds (`≤ 3 * size` in term-tree node count and `≤ 5 * dbSize` in de Bruijn size). For Kiselyov's translation into `Cslib.SKI` (which the paper describes as linear under practical/reasonable assumptions) and its composition with `λ_e^{→□}`, we formalize explicit linear combinatory size bounds parameterized by a bound `D` on active-variable scope depth.
