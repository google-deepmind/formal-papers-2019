# Learning Weighted Automata over Principal Ideal Domains (`arXiv:1911.04404`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of *Learning Weighted Automata over Principal Ideal Domains* by Gerco van Heerdt, Clemens Kupke, Jurriaan Rot, and Alexandra Silva (`arXiv:1911.04404`).

Every compiled definition, lemma, proposition, theorem, algorithm, remark, and worked example in the source manuscript (`main.tex` of `arXiv:1911.04404`) is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_1911_04404`.

## Source & Attribution

- **Title**: *Learning Weighted Automata over Principal Ideal Domains*
- **Author(s)**: Gerco van Heerdt, Clemens Kupke, Jurriaan Rot, Alexandra Silva
- **Copyright**: Copyright © 2019 Gerco van Heerdt, Clemens Kupke, Jurriaan Rot, Alexandra Silva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1911.04404 (`arXiv:1911.04404`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_1911_04404.lean` | Public umbrella re-exporting all submodules. |
| `Papers/arxiv_1911_04404/Defs.lean` | Linearisation, WFAs (bridged to `Cslib.Automata.Weighted.Rep`), observation tables, closedness, closedness strategies, solvability, Algorithm 1 transition semantics, progress measures, Hankel matrices, and ACC. |
| `Papers/arxiv_1911_04404/Algorithm.lean` | Computable list combinators, counterexample suffix progress lemma, and **Theorem 1** (`thm:termination`). |
| `Papers/arxiv_1911_04404/Solvability.lean` | **Proposition 1** (`prop:strategy`) and **Example 2** (finite semirings). |
| `Papers/arxiv_1911_04404/NatCounterexample.lean` | Section 2 examples over `ℝ` and **Theorem 2** (non-termination over `ℕ`) plus Section 5 remarks. |
| `Papers/arxiv_1911_04404/PID.lean` | **Lemmas 1–3**, **Propositions 2–4**, Euclidean domain remark, **Example 1** (fields), **Theorem 3** (`thm:pids`), and concrete instantiations over `ℤ` and `ZMod 2`. |

## Main Results (1:1 Source Mapping)

All declarations below live in `namespace Papers.arxiv_1911_04404`.

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Section 2 examples (`main.tex:270-478`) | `overviewExampleWFA`, `overviewExampleWFA_aaa`, `exampleRealA1`, `exampleRealA1_aaa`, `exampleRealA2`, `exampleRealA2_language` |
| Preliminaries: semimodules & free semimodules (`main.tex:533-568`) | Canonical Mathlib `Module S M`, `X →₀ S` (`Finsupp`) |
| Definition (`def:linearisation`, `main.tex:573-587`) | `linearise`, `unlinearise`, `lineariseEquiv` |
| Definition (`def:wfa`, `main.tex:591-631`) | `WFA`, `WFA.deltaStep`, `WFA.reachWord`, `WFA.reach`, `WFA.obsWord`, `WFA.obs`, `WFA.language`, `WFA.obs_comp_reach`, `WFA.toCslibRep`, `WFA.toCslibRep_series`, `IsRecognizable` |
| Definitions: observation table & closedness (`main.tex:641-660`) | `FinTable`, `row`, `srow`, `rowLin`, `IsTableClosed` |
| Definition (`def:closedness-strategy`, `main.tex:666-674`) | `ClosednessStrategy`, `HasUniformClosednessStrategy` |
| Definition (`def:solvability`, `main.tex:690-692`) | `IsLinearSol`, `IsRightLinearSol`, `IsSolvable`, `isLinearSol_iff_isRightLinearSol` |
| **Proposition 1** (`prop:strategy`, `main.tex:696-705`) | `uniformClosednessStrategy_iff_isSolvable`, `closednessStrategyOfSolvable` |
| **Algorithm 1** (`alg:main`, `main.tex:707-728`) | `suffixes`, `hypothesis`, `initTable`, `AlgStep`, `AlgTerminal`, `IsInfiniteRun`, `AlgTerminates`, `runAlgorithm`, `runAlgorithm_correct` |
| Definition (`def:progress-measure`, `main.tex:756-764`) | `ProgressMeasure` |
| Definition (`def:hankel`, `main.tex:779-782`) | `tableSubmodule`, `tableInfSubmodule`, `hankelSubmodule` |
| Definition (`def:ascending`, `main.tex:787-793`) | `SatisfiesACC`, `satisfiesACC_iff_isNoetherian` |
| **Theorem 1** (`thm:termination`, `main.tex:798-820`) | `counterexample_suffix_progress`, `termination_no_infinite_run`, `termination_acc`, `runAlgorithm`, `runAlgorithm_correct` |
| **Example 1** (Fields, `main.tex:828-848`) | `field_isSolvable`, `field_termination`, `zmod2_field_witness` |
| **Example 2** (Finite semirings, `main.tex:850-863`) | `finiteSemiring_computableOps`, `finiteSemiring_isSolvable`, `finiteSemiring_progressMeasure`, `finiteSemiring_hankel_acc`, `finiteSemiring_termination`, `zmod2ParityWFA`, `zmod2ParityWFA_language`, `zmod2_example_witness` |
| **Theorem 2** (`main.tex:882-997`) & Section 5 remarks (`main.tex:999-1006`) | `natCounterexampleWFA`, `natCounterexampleWFA_language`, `natCounterexample_not_closed_of_nonempty_col`, `natCounterexample_hypothesis_ne_language`, `natCounterexample_no_terminal`, `natCounterexample_exists_infinite_run`, `natCounterexample_hankel_not_fg`, `nontermination_nat` |
| **Lemma 1** (`lem:nakayama`, `main.tex:1035-1043`) | `pid_injective_of_surjective_of_finrank_le` |
| **Lemma 2** (`lem:quotrank`, `main.tex:1045-1058`) | `pid_finrank_le_of_surjective`, `pid_finrank_lt_of_surjective_not_injective` |
| **Lemma 3** (`lem:hankel`, `main.tex:1063-1081`) | `pid_hankelSubmodule_free_finite`, `pid_hankelSubmodule_finrank_le`, `pid_tableSubmodule_free_and_rank_le` |
| **Proposition 2** (`prop:pidprogress`, `main.tex:1084-1092`) | `pid_progressMeasure`, `pid_exists_progressMeasure` |
| **Proposition 3** (`prop:pidacc`, `main.tex:1095-1112`) | `pid_hankel_satisfiesACC` |
| **Proposition 4** (`prop:pidsolvable`, `main.tex:1116-1130`) | `pid_isSolvable`, `pid_isSolvable_of_computablePred_isUnit` |
| Section 6 Remark (Euclidean domains, `main.tex:1131-1134`) | `euclideanDomain_isSolvable` |
| **Theorem 3** (`thm:pids`, `main.tex:1138-1146`) & `ℤ` instantiation (`main.tex:1148`) | `pid_algorithm_termination`, `int_computableRingOps`, `int_effectiveFactorization`, `int_isSolvable`, `intExampleWFA`, `intExampleWFA_language`, `int_theorem3_witness` |

## Upstream Reuse

- **`CslibFrontier`**: `Cslib.Automata.Weighted.Rep` and `Cslib.Automata.Weighted.Rep.series` (`CslibFrontier.Computability.Automata.Weighted.Rep`) are bridged directly to `WFA` over any commutative ring via `WFA.toCslibRep` and `WFA.toCslibRep_series`.
- **`Mathlib`**:
  - Free semimodules and linearisation: `Finsupp.linearCombination` (`Mathlib.LinearAlgebra.Finsupp.LinearCombination`).
  - PID structure theory and rank: `Submodule.smithNormalForm`, `Module.free_of_finite_type_torsion_free'` (`Mathlib.LinearAlgebra.FreeModule.PID`), `OrzechProperty.bijective_of_surjective_of_finrank_le` (`Mathlib.LinearAlgebra.Dimension.Free`), `IsNoetherianRing.orzechProperty` (`Mathlib.RingTheory.Noetherian.Orzech`), and `monotone_stabilizes_iff_noetherian` (`Mathlib.RingTheory.Noetherian.Defs`).
  - Genuine Church–Turing computability: `Primcodable`, `Computable`, `Computable₂`, `ComputablePred`, `Computable.find`, `Computable.nat_strong_rec`, and `Primrec.dom_finite` (`Mathlib.Computability.Partrec`, `Mathlib.Computability.Primrec.List`, `Mathlib.Computability.RE`).

## Formalization Notes

- **Explicit `ComputableSemiringOps S` hypothesis in Proposition 1 (`prop:strategy`)**: `uniformClosednessStrategy_iff_isSolvable` carries explicit `[Primcodable S]` and `(hOps : ComputableSemiringOps S)` hypotheses, bundling computability of `+` and `*` on `S`. In Lean's `Primcodable`/`Computable` model, having `[Semiring S]` and `[Primcodable S]` does not automatically imply that addition and multiplication are recursive relative to the `Primcodable` encoding; `hOps` is required in the `←` direction to computably evaluate encoded WFAs via `computable_encodedEval` when turning a linear-system solver into a uniform closedness strategy. Over general (possibly non-commutative) semirings, left semimodule linearisation yields left-linear equations `∑ j, x_j * A_{j,i} = b_i` (`IsLinearSol`), which coincide with right-linear systems `A x = b` (`IsRightLinearSol`) over every commutative semiring (`isLinearSol_iff_isRightLinearSol`).
- **Separation between `ClosednessStrategy` and `HasUniformClosednessStrategy`**:
  - `ClosednessStrategy L` captures the abstract oracle interface for a fixed language `L : List A → S` (mapping a table `T`, row `w ∈ T.rows`, and letter `a : A` to `Option (T.rows →₀ S)` with `none_spec` and `some_spec`), without requiring computability of `L` or `eval`. This keeps **Theorem 1** (`termination_no_infinite_run`, `termination_acc`, `runAlgorithm`, `runAlgorithm_correct`) and **Theorem 2** (`nontermination_nat`) maximally general over arbitrary semirings, `[DecidableEq A]` alphabets (without `[Fintype A]`), and arbitrary strategies.
  - `HasUniformClosednessStrategy S` formalizes the Church–Turing uniform computable closedness strategy (`def:closedness-strategy`, `prop:strategy`) across all WFA-accepted languages over `S`, where automata are represented as `EncodedWFA S` with `Primcodable` encodings and `Computable` witnesses. Given `IsSolvable S`, `closednessStrategyOfSolvable` constructs a `ClosednessStrategy L` for any language `L`.
  - **Example 1** (`field_termination`), **Example 2** (`finiteSemiring_termination`), and **Theorem 3** (`pid_algorithm_termination`)—along with their witnesses `zmod2_field_witness`, `zmod2_example_witness`, and `int_theorem3_witness`—establish `HasUniformClosednessStrategy ... ∧ ∀ cs : ClosednessStrategy L, AlgTerminates L cs`, so termination for the computable strategy constructed from solvability follows directly from the theorem types.
- **PID linear solvability (`prop:pidsolvable`)**: Rather than formalizing an imperative Smith normal form algorithm inside `Partrec`, `pid_isSolvable_of_computablePred_isUnit` establishes an exact finite unsolvability certificate (`UnsolvableCert`, `IsUnsolvableCert`) whose soundness (`not_exists_sol_of_cert`) uses cancellation in integral domains and whose completeness (`exists_cert_of_not_exists_sol`) uses Mathlib's `Submodule.smithNormalForm`. Effective factorisation (`EffectiveFactorization P`) implies computability of `IsUnit`, so `Computable.find` over `List P ⊕ UnsolvableCert P` yields a total computable solver. While `pid_isSolvable` faithfully accepts `ComputableRingOps P` matching the paper, `pid_isSolvable_of_computablePred_isUnit` only requires `ComputableSemiringOps P` and `ComputablePred (IsUnit (M := P))`.
- **Self-contained lemmas and mild generalizations**: The proof of Theorem 1 in the paper cites van Heerdt (2017, Section 6) for the step showing that adding all suffixes of a counterexample creates a progress step; `counterexample_suffix_progress` proves this directly from scratch over arbitrary semirings. In Section 6, `pid_injective_of_surjective_of_finrank_le` (`lem:nakayama`) and Lemma 2 (`pid_finrank_le_of_surjective`, `pid_finrank_lt_of_surjective_not_injective`) generalize slightly by omitting `[IsDomain P]`.
- **Unconditional intended-domain witnesses**: Concrete non-degenerate instantiations are verified on `ℤ` (`int_theorem3_witness` on the 2-state automaton `intExampleWFA` recognizing `a^j ↦ 2^j - 1`) and on `ZMod 2` (`zmod2_example_witness` and `zmod2_field_witness` on `zmod2ParityWFA` recognizing word-length parity).
