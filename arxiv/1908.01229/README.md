# Non-Abelian Gauge-Invariant Cellular Automata (`arXiv:1908.01229`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Non-Abelian Gauge-Invariant Cellular Automata* by Pablo Arrighi, Giuseppe Di Molfetta, and Nathanaël Eon (`arXiv:1908.01229`).

All definitions, theorems, examples, and counterexamples compile with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Every compiled definition, equation, proposition, and spacetime-diagram claim from Sections 2–4 of `arXiv:1908.01229` is formalized; as detailed in [Formalization Notes](#formalization-notes), the Proposition in Section 4 (*Characterization of equivalence of theories*) requires the additional hypothesis that the simulating theory `T'` is gauge-invariant with respect to a reversible (or surjective) automaton `Z'`, which the paper's own proof implicitly invokes.

## Source & Attribution

- **Title**: *Non-Abelian Gauge-Invariant Cellular Automata*
- **Author(s)**: Pablo Arrighi, Giuseppe Di Molfetta, Nathanaël Eon
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1908.01229 (`arXiv:1908.01229v2`); DOI: https://doi.org/10.1007/978-3-030-34500-6_15
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules & Correspondence

All declarations live inside `namespace Papers.arxiv_1908_01229` and are re-exported by `Papers/arxiv_1908_01229.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_1908_01229/Defs.lean` | `CellularAutomaton`, `IsReversible`, `InhomogeneousTheory`, `combine`, `GaugeAction`, `IsGaugeInvariantWith` / `IsGaugeInvariant`, `IsInhomogGaugeInvariantWith` / `IsInhomogGaugeInvariant`, `combine_isGaugeInvariantWith`, `Simulates`, `TheoryEquiv`, `localInvariantSet`, `invariantSet` |
| `Papers/arxiv_1908_01229/RunningExample.lean` | Running theory `runningR` (local rule $\lambda_R$), Figure 1 (`fig1_spacetime`), `diagGaugeAction`, `perm_fin3_nonabelian`, `runningR_not_isGaugeInvariant`, `runningRA` ($A$-dependent local rule $\lambda_{R_A}$), `runningRA_inhomog_iff`, `rightShift_constraint_forces_const_fin3`, `runningRA_not_inhomog_rightShift`, `gaugeFieldAction` (gauge transformation of $A$), `runningRA_gaugeA_unique_of_id`, `gaugeIdentity`, `completeT`, `completeT_isGaugeInvariantWith_id`, `completeT_isReversible`, Figure 5 (`fig5_dynamics`) |
| `Papers/arxiv_1908_01229/Equivalence.lean` | Repaired Proposition (`simulates_tfae_of_gaugeInvariant`, `simulates_tfae_of_isReversible`, `theoryEquiv_iff_of_gaugeInvariant`), literal and sharpness counterexamples (`proposition_literal_counterexample`, `proposition_reversibility_counterexample`), non-degenerate non-abelian witness (`simulates_tfae_nonvacuous_witness`), orbit & invariant-set theorems (`isGaugeInvariant_maps_invariantSet`, `exists_smul_eq_iff_localInvariantSet_eq`, `exists_act_eq_iff_invariantSet_eq`), quotient & representative theories (`quotientCA`, `quotientCA_mk`, `repCA`, `theoryEquiv_repCA`), Figure 6 (`fig6_separate_vs_joint_invariants`) |

### Detailed Source-to-Lean Map (`arXiv:1908.01229`)

- **Section 2, Cellular Automata & Running Example** (local rule $\lambda_R$, Figure 1):
  - `Papers.arxiv_1908_01229.CellularAutomaton`, `CellularAutomaton.shift_comm`, `CellularAutomaton.IsReversible`
  - `Papers.arxiv_1908_01229.runningR`, `runningR_isReversible`, `fig1_spacetime`, `runningR_not_isGaugeInvariant`
- **Section 2, Gauge Transformations & Definition (Gauge-invariance)**:
  - `Papers.arxiv_1908_01229.GaugeAction`, `GaugeAction.pointwise`, `IsGaugeInvariantWith`, `IsGaugeInvariant`
- **Section 2, Definition (Inhomogeneous gauge-invariance)**:
  - `Papers.arxiv_1908_01229.InhomogeneousTheory`, `IsInhomogGaugeInvariantWith`, `IsInhomogGaugeInvariant`
- **Section 3, Steps 1–4 of the Non-Abelian Gauging Procedure** (local rule $\lambda_{R_A}$, gauge transformation of $A$, coupling proof for $T$, complete theory diagram):
  - Step 1: `diagGaugeAction`, `perm_fin3_nonabelian`
  - Step 2: `runningRA`, `runningRA_one_eq_runningR`, `runningRA_bijective`
  - Step 3: `runningRA_inhomog_iff`, `rightShift_constraint_forces_const_fin3`, `runningRA_not_inhomog_rightShift`, `gaugeFieldAction`, `runningRA_isInhomogGaugeInvariantWith_id`, `runningRA_gaugeA_unique_of_id`
  - Step 4: `combine_isGaugeInvariantWith`, `gaugeIdentity`, `gaugeIdentity_isInhomogGaugeInvariantWith_id`, `completeT`, `completeT_isGaugeInvariantWith_id`, `completeT_isReversible`, `fig5_dynamics`, `runningR_exists_left_iff`
- **Section 4, Definition (Equivalence of two theories)**:
  - `Papers.arxiv_1908_01229.Simulates`, `TheoryEquiv`, `Simulates.trans`, `TheoryEquiv.refl`, `TheoryEquiv.symm`, `TheoryEquiv.trans`
- **Section 4, Proposition (Characterization of equivalence of theories)**:
  - Repaired statements: `simulates_tfae_of_gaugeInvariant`, `simulates_tfae_of_isReversible`, `simulates_iff_exists_right`, `simulates_iff_forall_exists`, `theoryEquiv_iff_of_gaugeInvariant`
  - Joint non-vacuity witness: `simulates_tfae_nonvacuous_witness`
  - Counterexamples to the unamended literal hypotheses: `proposition_literal_counterexample`, `proposition_reversibility_counterexample`
- **Section 4, Invariant Sets, Quotient Theories & Figure 6**:
  - `localInvariantSet` (defined via `Mathlib`'s `MulAction.orbit`), `invariantSet`, `isGaugeInvariant_maps_invariantSet`, `isGaugeInvariant_invariantSet_eq`, `exists_smul_eq_iff_localInvariantSet_eq`, `exists_act_eq_iff_invariantSet_eq`
  - `quotientCA`, `quotientCA_mk`, `repCA`, `exists_canonicalRep`, `theoryEquiv_repCA`
  - `fig6_separate_vs_joint_invariants`

## Formalization Notes

### Proposition (*Characterization of equivalence of theories*, Section 4, `arXiv:1908.01229`)

1. **Missing gauge-invariance and reversibility hypotheses on `T'`**: The literal statement in Section 4 of `arXiv:1908.01229` assumes only that `T` is gauge-invariant with respect to `Γ̄` and a reversible `Z` (with `Γ` a group), placing no gauge-invariance assumption on `T'`. However, both the `(1) → (2)` step (rewriting `ḡ'⁻¹ ∘ T' = T' ∘ Z⁻¹(ḡ'⁻¹)`) and the `(2) → (3)` step (rewriting `T' ∘ ḡ₃ = Z(ḡ₃) ∘ T'`) in the paper's proof invoke gauge-invariance of `T'` with respect to a reversible `Z'` (and the proof's `(2) → (3)` step also writes `T ∘ ḡ₁` for `T' ∘ ḡ₁`).
2. **Compiling counterexamples to the literal statement**:
   - `Papers.arxiv_1908_01229.proposition_literal_counterexample` constructs, directly on the paper's state space `Fin 3 × Fin 3` and non-abelian gauge group `Equiv.Perm (Fin 3)` (`diagGaugeAction (Fin 3)`), reversible cellular automata `T = CellularAutomaton.id _` (gauge-invariant with reversible `Z = CellularAutomaton.id _`) and `T' = CellularAutomaton.map (Equiv.swap (1, 1) (1, 2))` such that `Simulates (diagGaugeAction (Fin 3)) T T'` holds, while **both** item (1) (`∀ c, ∃ g, T c = T' (ḡ(c))`) and item (2) (`∀ c g, ∃ g', ḡ'(T(c)) = T'(ḡ(c))`) fail.
   - `Papers.arxiv_1908_01229.proposition_reversibility_counterexample` further shows that even when `TheoryEquiv` (`T ≡ T'`) holds and *both* `T` (with reversible `Z = id`) and `T'` (with non-surjective `Z' = CellularAutomaton.const 1`) are gauge-invariant on `Fin 3 × Fin 3`, item (1) still fails.
3. **Sharp repair and non-degenerate witness**:
   - `Papers.arxiv_1908_01229.simulates_tfae_of_gaugeInvariant` (and `simulates_tfae_of_isReversible`) proves the full three-way equivalence (`List.TFAE`) once `T'` is gauge-invariant with respect to a surjective (in particular, reversible) `Z'` — matching the paper's proof structure without needing extra assumptions on `T`.
   - `Papers.arxiv_1908_01229.theoryEquiv_iff_of_gaugeInvariant` records the symmetric characterization of `T ≡ T'` when both `T` and `T'` are gauge-invariant with reversible `Z, Z'`.
   - `Papers.arxiv_1908_01229.simulates_tfae_nonvacuous_witness` verifies joint satisfiability of the repaired hypotheses on the non-abelian running theory `completeT (Fin 3)` paired with a distinct gauge-equivalent reversible theory `completeTTwisted` whose gauge automaton `conjSwap01CA` is a non-identity reversible conjugation CA.
