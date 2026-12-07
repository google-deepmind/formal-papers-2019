# A Formula for the Local Metric Pressure (`arXiv:1901.07198v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A formula for the local metric pressure* by Maria Carvalho and Sebastián
A. Pérez (`arXiv:1901.07198v1`, 2019).

## Formalization Notes

**Paper**: Maria Carvalho and Sebastián A. Pérez, *A formula for the local metric pressure*,
`arXiv:1901.07198v1` (2019), https://arxiv.org/abs/1901.07198.

### 1. Omitted Finiteness Assumption in Theorem A

- **Source location**: `main.tex`, Section 1, lines 135–139, under the standing assumptions of Section 1 (line 116: `(X, d)` compact
  metric space, `f : X → X` continuous, `φ : X → ℝ` continuous).
- **Statement in `arXiv:1901.07198v1`**: Theorem A states that for every Borel non-atomic
  `f`-invariant probability measure `μ`, there exists a `μ`-integrable, `f`-invariant map
  `x ↦ P_μ(x, f, φ)` satisfying `∫ P_μ(x, f, φ) dμ = P_μ(f, φ)` (and equal `μ`-a.e. to
  `P_μ(f, φ)` when `μ` is ergodic), without assuming finiteness of metric entropy `h_μ(f)` or
  topological pressure `P_top(f, φ)`. Note that in Section 2 (line 199), at the beginning of the
  proof of Theorem A, the authors explicitly introduce the hypothesis that `P_top(f, φ)` is finite
  (*"Having fixed a continuous potential `\varphi` whose pressure `P_{\text{top}}(f, \varphi)`
  finite..."*), and in Corollary I (, line 165) they explicitly assume
  `h_top(f) < +∞`.
- **Mathematical discrepancy without finiteness**: On a compact metric space `(X, d)`, a continuous
  map `f : X → X` can preserve a Borel non-atomic ergodic probability measure `μ` with infinite
  Kolmogorov–Sinai entropy `h_μ(f) = +∞`. For every continuous potential `φ : X → ℝ` on such a
  system, `φ` is bounded on compact `X`, so the local metric pressure limit
  `lim_{ε → 0} liminf_{n → +∞} (-log μ(B_n^f(x, ε)) + S_n^f φ(x)) / n` equals `+∞` at every point
  `x ∈ X` and `P_μ(f, φ) = h_μ(f) + ∫ φ dμ = +∞`. Consequently, no real-valued map `X → ℝ` can
  represent the local pressure `μ`-almost everywhere, and no `μ`-integrable real-valued function
  can integrate to `P_μ(f, φ)`.
- **Formalized counterexample**: `Papers.arxiv_1901_07198.infiniteEntropy_counterexample_theoremA`
  in `Papers/arxiv_1901_07198/Witnesses.lean` constructs the countable product of Cantor spaces
  `Z = ℕ → (ℕ → Bool)` equipped with `PiCountable.metricSpace`, the continuous one-sided shift
  `shift (ℕ → Bool)`, and the infinite product `infiniteEntropyShiftMeasure` of uniform coin-flip
  Cantor measures, proving compactness, Borel measurability, non-atomicity (`NullSingletonClass`),
  shift-invariance, and ergodicity, together with `HasLocalPressure f φ μ z ⊤` for all `z ∈ Z` and
  all continuous `φ : Z → ℝ`, `kolmogorovSinaiEntropy f μ = ⊤`, `freeEnergy f φ μ = ⊤`, and the
  nonexistence of any real-valued `μ`-a.e. local pressure representative or `μ`-integrable
  integral match.
- **Formalization**: `Papers/arxiv_1901_07198/LocalPressure.lean` establishes both:
  1. Unconditional extended-real versions of Lemma 2.1 (`ae_hasLocalPressure_localPressure_of_integrable`,
     `ae_localPressure_comp_eq_of_integrable`, `ergodic_ae_hasLocalPressure_freeEnergy`) valid even
     when `h_μ(f) = ⊤`; and
  2. Sharp real-valued `μ`-integrable versions of Theorem A under `kolmogorovSinaiEntropy f μ < ⊤`
     (`localPressure_formula_exists_invariant`), under Section 2's standing hypothesis
     (`localPressure_formula_exists_invariant_of_pressure_lt_top`), and under
     `coverEntropy f Set.univ < ⊤`
     (`localPressure_formula_exists_invariant_of_coverEntropy_lt_top`), all holding without
     requiring non-atomicity.

## Source & Attribution

- **Title**: *A formula for the local metric pressure*
- **Author(s)**: Maria Carvalho, Sebastián A. Pérez
- **Copyright**: Copyright © 2019 Maria Carvalho, Sebastián A. Pérez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1901.07198 (`arXiv:1901.07198v1`, version `arXiv:1901.07198v1`); arXiv math.DS (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, corollaries, and witnesses in `Papers.arxiv_1901_07198` (as
well as the companion ergodic-theory and thermodynamic-formalism prerequisites in
`PaperLib.Dynamics.Ergodic.KolmogorovSinai.{LocalEntropy,BrinKatok}` and
`PaperLib.Dynamics.ThermodynamicFormalism.VariationalPrinciple`, built on
`PaperLib.Dynamics.BrinKatok.Basic`) are proved unconditionally under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external
megatheorems, and zero unproved conjecture hypotheses.

Every compiled mathematical statement of `arXiv:1901.07198v1` is formalized on canonical metric,
measure-theoretic, and dynamical carriers:

- **Section 1 & Section 2 — Pointwise local metric pressure (`Defs.lean`)**:
  `localLowerScalePressure`, `localUpperScalePressure`, `localLowerPressure`, `localUpperPressure`,
  `HasLocalPressure`, and `localPressure` along Bowen dynamical balls `Dynamics.bowenBall`, with
  zero-potential reduction to Brin–Katok local entropy (`localLowerPressure_zero`,
  `localUpperPressure_zero`, `hasLocalPressure_zero_iff`), extended-real and genuine real-valued
  `(-log μ(B_n^f(x, ε)) + S_n^f φ(x)) / n` scale-limit convergence
  (`HasLocalPressure.tendsto_liminf_neg_log_add_birkhoffSum_div`,
  `HasLocalPressure.tendsto_limsup_neg_log_add_birkhoffSum_div`), additive Birkhoff splitting, and
  Borel measurability.
- **Lemma 2.1 & Theorem A (`LocalPressure.lean`)**:
  unconditional extended-real Lemma 2.1 (`ae_hasLocalPressure_localPressure_of_integrable`,
  `ae_localPressure_comp_eq_of_integrable`, `ergodic_ae_hasLocalPressure_freeEnergy`), real-valued
  Lemma 2.1 (`lemma_2_1`, `lemma_2_1_of_entropy_lt_top`), and Theorem A under finite metric
  entropy (`localPressure_formula_exists_invariant`), finite topological pressure
  (`localPressure_formula_exists_invariant_of_pressure_lt_top`), and finite topological entropy
  (`localPressure_formula_exists_invariant_of_coverEntropy_lt_top`). Note that neither Brin–Katok
  nor Theorem A requires non-atomicity (`NullSingletonClass μ`), so all three theorems generalize
  the paper's statement to arbitrary `f`-invariant Borel probability measures while incorporating
  the finiteness condition stated in Section 2 (line 199); see `## Formalization Notes`.
- **Weak-Gibbs / Gibbs measures, Walters' dichotomy, & Corollary I
  (`WeakGibbs.lean`)**: `IsWeakGibbs` and `IsGibbs` (together with automatic finiteness of
  `topologicalPressure` via `IsWeakGibbs.exists_real_topologicalPressure` and real-valued
  characterizations `isWeakGibbs_iff_exists_real_pressure` and `isGibbs_iff_exists_real_pressure`),
  Walters' finite/infinite pressure dichotomy (`topologicalPressure_lt_top_iff_coverEntropy_lt_top`,
  `topologicalPressure_eq_top_or_forall_lt_top`), almost-everywhere local-pressure identification
  (`IsWeakGibbs.ae_hasLocalPressure`), Corollary I (`isWeakGibbs_isEquilibriumState` and
  `isGibbs_isEquilibriumState`, generalizing the paper's statement by dropping both
  `coverEntropy f Set.univ < ⊤` and non-atomicity), and a uniform Bowen-ball Gibbs criterion
  (`isGibbs_and_pressure_eq_of_bowenBall_bounds`).
- **Intended-domain witnesses & infinite-entropy counterexample (`Witnesses.lean`)**:
  `cantorGibbs_joint_witness` (biased `(2/3, 1/3)` Bernoulli shift on `ℕ → Bool` with cylinder
  potential `if x 0 then 0 else log 2` and topological pressure `log 3`, jointly satisfying all
  hypotheses of Theorem A and Corollary I), `not_isEquilibriumState_cantor_dirac_false`, and
  `infiniteEntropy_counterexample_theoremA` (documenting the omitted finiteness hypothesis in
  Theorem A; see `## Formalization Notes`).

## Module Layout

| File | Description |
|:--- |:--- |
| `Papers/arxiv_1901_07198.lean` | Top-level umbrella module exporting `Papers.arxiv_1901_07198` |
| `Papers/arxiv_1901_07198/Defs.lean` | Local metric pressure definitions, real/extended-real scale limits, Birkhoff splitting, and Borel measurability |
| `Papers/arxiv_1901_07198/LocalPressure.lean` | Everywhere invariant representatives, Lemma 2.1, and Theorem A |
| `Papers/arxiv_1901_07198/WeakGibbs.lean` | Weak-Gibbs and Gibbs measures, Walters' dichotomy, and Corollary I |
| `Papers/arxiv_1901_07198/Witnesses.lean` | Biased Cantor Gibbs equilibrium witness and infinite-entropy counterexample for Theorem A |
| `## Formalization Notes` | Statement discrepancy note and counterexample reference for Theorem A |
