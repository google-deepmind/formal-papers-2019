# Resolution Lower Bounds for Refutation Statements

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.MFCS.2019.37`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Michal Garlík, *Resolution Lower Bounds for Refutation
Statements* (LIPIcs MFCS 2019, `doi:10.4230/LIPIcs.MFCS.2019.37`), proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on top of `Mathlib` and
`CslibFrontier`'s propositional resolution and pigeonhole-principle libraries.

## Source & Attribution

- **Title**: *Resolution Lower Bounds for Refutation Statements*
- **Author(s)**: Michal Garlík
- **Copyright**: Copyright © Michal Garlík (retained under CC BY 3.0).
- **Source**: `lipics-mfcs-2019-37`; DOI: https://doi.org/10.4230/LIPIcs.MFCS.2019.37; LIPIcs MFCS 2019
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

All public declarations reside in `namespace Papers.lipics_mfcs_2019_37` and are exported via
`Papers/lipics-mfcs-2019-37.lean`.

| Source item | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Section 2 (`Res(k)` system, soundness, weakening elimination) | `ResWeakProof`, `exists_resWeakRefutation_length_le_iff_refutableInSize`, `ResKProof`, `ResKRefutation.not_satisfiable`, `ResKRefutation.of_subst` | `Prelims.lean`, `ResK.lean` |
| Definition 6 & Proposition 7 (levelled resolution simulation) | `LevelledResRefutation`, `proposition7_levelled_simulation` | `LevelledRef.lean` |
| Section 3 (`REF_{s, t}^F`, clauses (1)–(15)) | `RefVar`, `refFormula`, `refFormula_satisfiable_of_nonTaut_levelled` | `LevelledRef.lean` |
| Atserias–Müller `REF(F, s̃)` reduction | `AMRefVar`, `amRefFormula`, `refutableInSize_ref_of_amRef` | `AMRef.lean` |
| Parameters & inequalities (17')–(19) | `paramA`, `paramP`, `paramW`, `exists_params_inequalities` | `Parameters.lean` |
| Definitions 9, 10 (repaired), 12, 14 | `RestrictionSample`, `NonConstSign`, `GoodLemma11`, `GoodLemma13Repaired`, `GoodClauseLemma15` | `RestrictionDefs.lean` |
| Lemma 11 & Lemma 13 (repaired) | `lemma11_prob_bound`, `lemma13_repaired_prob_bound` | `RandomRestriction.lean` |
| Lemma 15 & existence of a good restriction | `lemma15_clause_bound`, `lemma15_prob_bound`, `exists_good_restriction` | `Lemma15.lean` |
| Definition 16 & Lemma 17 | `IsAdmissible`, `lemma17_no_ref_clause_falsified`, `lemma17_no_restricted_clause_falsified` | `AdversaryBase.lean` |
| Lemma 18 (counterexamples & repaired existence) | `lemma18_counterexample_all_neg`, `lemma18_counterexample_level1_I`, `lemma18_exists_admissible` | `AdversaryBase.lean` |
| Lemma 19 (trimming & adversary step) | `exists_trimmed_admissible`, `lemma19_adversary_step` | `AdversaryTrim.lean`, `Adversary.lean` |
| Theorem 1 & Theorem 8 (`REF_{s, t}^F` lower bound) | `theorem8_general`, `theorem1_ref_lower_bound`, `theorem8_resWeak_lower_bound` | `Adversary.lean` |
| Theorem 2 (Atserias–Müller `REF(F, s̃)` lower bound) | `theorem2_amRef_lower_bound` | `Adversary.lean` |
| Section 5 (`SAT^{n, r} ∧ REF_{s, t}^{n, r}`, clauses (20)–(24)) & Theorem 5 | `ReflVar`, `satFormula`, `refGenericFormula`, `reflectionFormula`, `theorem5_res2_upper_bound` | `Res2UpperBound.lean` |
| Theorem 3 & Theorem 22 (reflection lower bound & separation) | `theorem3_reflection_lower_bound`, `theorem3_reflection_separation` | `Reflection.lean` |
| Theorem 4 & Theorem 23 (`Res(2)` vs. Resolution separation) | `theorem4_res2_separation` | `Reflection.lean` |
| Concrete joint-hypothesis non-vacuity witnesses | `witness_theorems_1_2_3_5`, `witness_theorem4` | `Reflection.lean` |

## Module Structure

- `Papers/lipics-mfcs-2019-37/Prelims.lean`: Resolution with weakening, derivation height,
  weakening elimination, disjoint-variable splitting, and literal substitutions.
- `Papers/lipics-mfcs-2019-37/ResK.lean`: The `Res(k)` proof system on top of
  `Cslib.Logic.PL.DNF`, symbol size, soundness, and literal-or-constant substitutions.
- `Papers/lipics-mfcs-2019-37/LevelledRef.lean`: Levelled resolution (Definition 6), Proposition 7,
  and `refFormula` (`REF_{s, t}^F`).
- `Papers/lipics-mfcs-2019-37/AMRef.lean`: Atserias–Müller `REF(F, s̃)` encoding and reduction to
  `REF_{n + 1, ⌊s̃ / (n + 1)⌋}^F`.
- `Papers/lipics-mfcs-2019-37/Parameters.lean`: Parameter definitions and asymptotic inequalities.
- `Papers/lipics-mfcs-2019-37/RestrictionDefs.lean`: Random restriction sample space, events, and
  partial assignment conversion.
- `Papers/lipics-mfcs-2019-37/ProbTools.lean`: Product and uniform-permutation probability lemmas.
- `Papers/lipics-mfcs-2019-37/RandomRestriction.lean`: Probability bounds for Lemma 11 and repaired
  Lemma 13.
- `Papers/lipics-mfcs-2019-37/Lemma15.lean`: Lemma 15 width-control probability bounds and
  `exists_good_restriction`.
- `Papers/lipics-mfcs-2019-37/AdversaryBase.lean`: Definition 16, Lemma 17, compiling counterexamples
  to literal Lemma 18, and repaired Lemma 18.
- `Papers/lipics-mfcs-2019-37/AdversaryTrim.lean`: Step 1 trimming and atomic `V`/`I`/`D` updates.
- `Papers/lipics-mfcs-2019-37/Adversary.lean`: Atomic `L`/`R` updates, Lemma 19, generalized
  Theorem 8, Theorem 1, and Theorem 2.
- `Papers/lipics-mfcs-2019-37/Res2UpperBound.lean`: `SAT^{n, r} ∧ REF_{s, t}^{n, r}` and Theorem 5.
- `Papers/lipics-mfcs-2019-37/Reflection.lean`: Theorems 3, 4, 22, and 23, reusing Haken's
  pigeonhole resolution lower bound from `CslibFrontier.Logics.Propositional.Resolution.Pigeonhole`,
  plus concrete joint-hypothesis non-vacuity witnesses.

## Formalization Notes

### Lemma 18 boundary conditions and sharp repair

In `paper.md` (lines 286–302, Lemma 18), extending a good random
restriction `ρ` to an admissible partial assignment `σ` (Definition 16) faces two boundary cases
that are not excluded by the literal conditions of Definition 10 and Lemma 13:

1. **Constant `A_D` clauses at `B`-children**: In Definition 10, `ρ` samples each `D(i, j)` in
   `A_D` uniformly among all `2^n` size-`n` non-tautological clauses, including the all-negative
   clause `{¬x₀, …, ¬x_{n-1}}` and the all-positive clause `{x₀, …, x_{n-1}}`. When a left child
   `(i - 1, j') ∈ B_L ∩ A_D` of `(i, j) ∈ A_{RL}` receives the all-negative clause, no pivot
   variable `k ∈ Fin n` satisfies `(k, true) ∈ C_{i - 1, j'}`, violating condition 7 of
   Definition 16 regardless of how `V(i, j)` is set. We formalize a concrete instance of this
   obstruction in `Papers.lipics_mfcs_2019_37.lemma18_counterexample_all_neg` on the unsatisfiable
   non-tautological 2-CNF `Papers.lipics_mfcs_2019_37.counterexampleF` (verified unsatisfiable and
   non-tautological in `Papers.lipics_mfcs_2019_37.counterexampleF_unsat_and_nonTaut`).
2. **Level-0 `B`-children intersecting `A_I \ A_D`**: Lemma 13 excludes `B_1 ∩ A_D` only indirectly
   through the triple-intersection conditions, and does not exclude a level-0 left child
   `(0, j') ∈ B_1 ∩ (A_I \ A_D)` whose `I(j', m)` variable is set by `ρ` to an all-negative input
   clause `F m = {¬x₀, …, ¬x_{n-1}}`. Any non-tautological weakening `C_{0, j'}` of `F m` is forced
   to equal `F m`, again leaving no positive literal for condition 7 of Definition 16. We formalize
   this second obstruction in `Papers.lipics_mfcs_2019_37.lemma18_counterexample_level1_I` on the
   same `counterexampleF`.

Both boundary cases admit a clean, minor repair to the random restriction (Definitions 10 and 12)
that preserves every main theorem of the paper verbatim:

- Sample each `D(i, j)` in `A_D` uniformly from the `2^n - 2` non-constant size-`n` clauses
  (`NonConstSign n`, containing at least one positive and at least one negative literal). For
  `n ≥ 2`, `2^n - 2 ≥ 2`, each single-literal marginal probability remains `1 / 2`, and the
  probability of avoiding a non-empty literal set increases by at most the factor
  `2^n / (2^n - 2) ≤ 2` (absorbed in Lemma 15).
- Strengthen Lemma 13 (`GoodLemma13Repaired`) with the disjointness event `B_1 ∩ A_I = ∅`, whose
  failure probability is at most `2 p² t` (absorbed in the probability budget `1 / 3` of
  inequality (17') in `Parameters.lean`).

With this repair, `lemma18_exists_admissible` proves Lemma 18 unconditionally, and all downstream
results — Lemma 19, generalized Theorem 8, Theorem 1, Theorem 2, Theorem 3 / Theorem 22, Theorem 4 /
Theorem 23, and Theorem 5 — follow verbatim under standard Lean axioms.
