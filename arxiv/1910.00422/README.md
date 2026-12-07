# Lebesgue Spaces and Inclusion Relation (`arXiv:1910.00422v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, examples, and theorems of
C. Ganesa Moorthy, *Lebesgue Spaces and Inclusion Relation* (`arXiv:1910.00422v1`), verified
under standard Lean axioms.

## Source & Attribution

- **Title**: *Lebesgue Spaces and Inclusion Relation*
- **Author(s)**: C. Ganesa Moorthy
- **Copyright**: Copyright © 2019 C. Ganesa Moorthy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1910.00422 (`arXiv:1910.00422v1`); arXiv math.FA (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All results are formalized inside `namespace Papers.arxiv_1910_00422` on canonical `Mathlib` and
`TauCeti` measure-theoretic and functional-analytic carriers (`MeasureTheory.Lp`,
`MeasureTheory.MemLp`, `MeasureTheory.AEEqFun`, `MeasureTheory.eLpNorm`, `StrongDual`) and depend
only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

*Numbering note*: In `main.tex`, internal `\label` keys (`thm0.1`, …, `thm3.3`) are 0-indexed by
section, whereas compiled LaTeX sections are 1-indexed (Sections 1–5). Accordingly, compiled
**Theorem 4.2** (`main.tex:139-146`, Section 4 *The space $C_0$*) is formalized and proved true as
`thm3_2_c0_subset_lp_tfae` / `thm3_2_c0_subset_lp_iff`, while the final theorem of the paper is
compiled **Theorem 5.2** (`main.tex:194-200`, Section 5 *Dual and Predual of $L^1$*), whose Lean
identifiers use the 0-indexed `thm4_2_*` prefix.

In Section 5's final theorem (compiled **Theorem 5.2**, `main.tex:194-200`, `arXiv:1910.00422v1`),
the paper proves in `main.tex:192` that $\sup_{E \in \mathscr{M}_\infty} \mu(E) < \infty$ implies
that the dual of $L^1(X, \mu)$ is isometrically isomorphic to $L^\infty_{qt}(X, \mu)$, and states
this as an equivalence; however, the converse implication $(i) \Rightarrow (ii)$ is false on general
positive measure spaces (for example, on $(\mathbb{N}, \text{counting measure})$). See
[Formalization Notes](#formalization-notes) for details. All other definitions, lemmas, examples,
observations, and theorems in the paper are formalized in full, together with the valid direction
$(ii) \Rightarrow (i)$ and the sharp single-set reduction equivalence of `main.tex:192`.

## Module Map

- [`Papers/arxiv_1910_00422/Defs.lean`](Papers/arxiv_1910_00422/Defs.lean):
  - Families $\mathscr{M}_0$ (`MZero`) and $\mathscr{M}_\infty$ (`MInfty`) (`main.tex:27`).
  - Pointwise a.e. subsequence convergence in $L^p$ (`lem0_3_subseq_ae_tendsto_of_tendsto_Lp`,
    compiled Lemma 1.3 / , `main.tex:49-51`) and pointwise a.e. convergence in
    $L^\infty$ (`lem0_4_ae_tendsto_of_tendsto_Linfty`, compiled Lemma 1.4 / ,
    `main.tex:52-54`).
  - Closed-graph continuity of $L^p \subset L^q$ inclusions (`lem1_1_continuous_inclusion`,
    compiled Lemma 2.1 / , `main.tex:59-61`).
  - The finite-measure a.e. equivalence relation $\AC$ (`FiniteMeasureAEEq`), its agreement with
    usual a.e. equality on $L^p$ for $1 \le p < \infty$
    (`finiteMeasureAEEq_iff_ae_eq_of_memLp`), the closed subspace $N \subset L^\infty$
    (`linftyNullSubmodule`, `isClosed_linftyNullSubmodule`), the quotient Banach space
    $L^\infty_{qt} = L^\infty / N$ (`LinftyQt`), and the quotient norm identity
    $\|[f]\|_{qt\infty} = \sup_{E \in \mathscr{M}_\infty} \|f \chi_E\|_\infty$
    (`linftyQt_norm_mk_eq_iSup`, `main.tex:95`).
  - The closed Banach subspace $C_0 \subset L^\infty$ (`MemC0`, `c0Submodule`,
    `isClosed_c0Submodule`, `c0AddSubgroup`, Section 4 Definition 4.1, `main.tex:133-137`).
- [`Papers/arxiv_1910_00422/StandardInclusions.lean`](Papers/arxiv_1910_00422/StandardInclusions.lean):
  - Characterization of $L^p \subset L^q$ for $p < q$ in $[1, \infty]$ via
    $\inf_{E \in \mathscr{M}_0} \mu(E) > 0$ (compiled Theorem 1.1 / ,
    `main.tex:28-34, 67-69`).
  - Characterization of $L^q \subset L^p$ for $p < q$ in $[1, \infty)$ via
    $\sup_{E \in \mathscr{M}_\infty} \mu(E) < \infty$ (compiled Theorem 1.2 / ,
    `main.tex:37-44, 72-75`).
  - Two-point counterexample for $q = \infty$ (compiled Example 3.1 / ,
    `main.tex:78-80`) and separation of usual a.e. equality from $\AC$-equivalence in $L^\infty$
    (`exm21Fun_toLinftyQt_eq_zero_and_ne_zero`, `main.tex:95`).
  - Characterization of $L^\infty \subset L^p$ for $p \in [1, \infty)$ via $\mu(X) < \infty$
    (compiled Theorem 3.2 / , `main.tex:83-91`).
- [`Papers/arxiv_1910_00422/QuotientAndC0.lean`](Papers/arxiv_1910_00422/QuotientAndC0.lean):
  - Closed-graph continuity of $L^p \leftrightarrow L^\infty_{qt}$ inclusions (compiled Lemma 3.3 /
    , `main.tex:99-105`).
  - Characterizations of $L^\infty_{qt} \subset L^p$ (compiled Theorem 3.4 / ,
    `main.tex:108-116`) and $L^p \subset L^\infty_{qt}$ (compiled Theorem 3.5 / ,
    `main.tex:119-126`).
  - Isometric embedding of $C_0$ into $L^\infty_{qt}$ and characterizations of $C_0 \subset L^p$
    (compiled Theorem 4.2, `thm3_2_c0_subset_lp_tfae` / `thm3_2_c0_subset_lp_iff`,
    `main.tex:139-147`) and $L^p \subset C_0$ (compiled Theorem 4.3 / ,
    `main.tex:150-157`).
- [`Papers/arxiv_1910_00422/Duality.lean`](Papers/arxiv_1910_00422/Duality.lean):
  - Automatic continuity of multiplicative linear functionals on Banach algebras (`main.tex:161`).
  - Canonical isometric integral pairing $L^1(X, \mu) \to (C_0(X, \mu))^*$ and characterization of
    when the dual of $C_0$ is canonically isomorphic to $L^1$ via
    $\inf_{E \in \mathscr{M}_0} \mu(E) > 0$ (compiled Theorem 5.1, `main.tex:164-183`).
- [`Papers/arxiv_1910_00422/L1Duality.lean`](Papers/arxiv_1910_00422/L1Duality.lean):
  - Measure-space decomposition equivalence for $\sup_{E \in \mathscr{M}_\infty} \mu(E) < \infty$
    (`main.tex:185-190`), canonical isometric integral pairing
    $L^\infty_{qt}(X, \mu) \to (L^1(X, \mu))^*$, proof that
    $\sup_{E \in \mathscr{M}_\infty} \mu(E) < \infty$ implies
    $(L^1(X, \mu))^* \cong L^\infty_{qt}(X, \mu)$ (compiled Theorem 5.2 valid direction,
    `main.tex:192-200`), single-set reduction equivalence, and counting-measure counterexample and
    explicit disproof of the converse (`main.tex:192-200`).

## Formalization Notes

- **Paper**: C. Ganesa Moorthy, *Lebesgue Spaces and Inclusion Relation*, `arXiv:1910.00422v1` (2019).

### Section 5, Theorem 5.2 (Final Theorem, `main.tex:194-200`)

In compiled Section 5 (*Dual and Predual of $L^1$*, `main.tex:185-200`; Lean identifiers use the
0-indexed `obs4_2_*` / `thm4_2_*` prefixes matching –, distinct
from compiled **Theorem 4.2** at `main.tex:139-146` in Section 4 *The space $C_0$*, which is
true and proved unconditionally as `Papers.arxiv_1910_00422.thm3_2_c0_subset_lp_tfae` and
`Papers.arxiv_1910_00422.thm3_2_c0_subset_lp_iff`), the paper observes the equivalence of:
- $(i)$ the existence of a measurable partition $X = E_1 \cup E_2$ with $E_1 \cap E_2 = \emptyset$, $E_1 \in \mathscr{M}_\infty$, and every measurable subset of $E_2$ having measure $0$ or $\infty$ (stated in `main.tex:187` as "$\mu(E_2) = 0$ or $E_2$ is an atom of infinite measure"); and
- $(ii)$ $\sup_{E \in \mathscr{M}_\infty} \mu(E) < \infty$.

In `main.tex:192`, the author notes that when condition $(i)$ holds, the dual of $L^1$ is isometrically isomorphic to $L^\infty_{qt}$ because $L^\infty_{qt}$ reduces to $L^\infty$ on the single finite-measure set $E_1$, and then states (compiled **Theorem 5.2**, `main.tex:194-200`):

> **Theorem 5.2.** The following are equivalent:
> (i) Dual of $L^1$ is (isomorphic with) $L^\infty_{qt}$
> (ii) $\sup_{E \in \mathscr{M}_\infty} \mu(E) < \infty$.

### Statement Discrepancy and Formalization

The argument in `main.tex:192` establishes the implication $(ii) \Rightarrow (i)$: whenever $\sup_{E \in \mathscr{M}_\infty} \mu(E) < \infty$, the canonical integral pairing $L^\infty_{qt}(X, \mu) \to (L^1(X, \mu))^*$ is an isometric isomorphism. However, the converse implication $(i) \Rightarrow (ii)$ does not hold on general positive measure spaces under the standing assumptions of `main.tex:27`:

- **Counterexample and disproof (`Papers/arxiv_1910_00422/L1Duality.lean`)**: Take $(X, \mathscr{M}, \mu) = (\mathbb{N}, \mathcal{P}(\mathbb{N}), \text{counting measure})$. Then $\mathscr{M}_\infty$ consists of all finite subsets of $\mathbb{N}$, so $\sup_{E \in \mathscr{M}_\infty} \mu(E) = \infty$ and condition $(ii)$ fails. Because $\mathbb{N} = \bigcup_{n=0}^\infty \{0, \dots, n\}$ is a countable union of sets in $\mathscr{M}_\infty$, the null subspace $N \subset L^\infty(\mathbb{N}, \mu)$ is trivial, so $L^\infty_{qt}(\mathbb{N}, \mu) \cong L^\infty(\mathbb{N}, \mu) = \ell^\infty(\mathbb{N})$ isometrically, and the canonical integral pairing $L^\infty_{qt}(\mathbb{N}, \mu) \to (L^1(\mathbb{N}, \mu))^*$ is a surjective linear isometry (formalized under standard Lean axioms in `Papers.arxiv_1910_00422.counterexample_thm4_2_converse_nat_count` and as a universal refutation under both canonical and abstract Banach-space isomorphism readings in `Papers.arxiv_1910_00422.thm4_2_converse_disproof`, with standing-hypothesis non-vacuity in `Papers.arxiv_1910_00422.thm4_2_standing_hypotheses_nonvacuous`).
- **Formalized results (`Papers/arxiv_1910_00422/L1Duality.lean`)**:
  1. `Papers.arxiv_1910_00422.obs4_2_decomposition_iff_iSup_lt_top`: formalizes the decomposition equivalence of `main.tex:185-190` (with `Papers.arxiv_1910_00422.isPurelyInfiniteOrNull_iff_zero_or_isInfiniteMeasureAtom` matching `main.tex:187`).
  2. `Papers.arxiv_1910_00422.thm4_2_l1_dual_isomorphic_linftyQt_of_iSup_lt_top` and `Papers.arxiv_1910_00422.l1DualEquivLinftyQtOfSupLtTop`: prove the implication $(ii) \Rightarrow (i)$ established in `main.tex:192`.
  3. `Papers.arxiv_1910_00422.thm4_2_repaired_single_set_reduction_iff`: proves the sharp equivalence corresponding to the reduction argument in `main.tex:192` ($\sup_{E \in \mathscr{M}_\infty} \mu(E) < \infty$ if and only if there is a single finite-measure set $E_1 \in \mathscr{M}_\infty$ capturing all $F \in \mathscr{M}_\infty$ up to measure zero, so that $L^\infty_{qt}(X, \mu)$ and $(L^1(X, \mu))^*$ reduce isometrically to $L^\infty(E_1, \mu|_{E_1})$).
- **Downstream results**: None (Theorem 5.2 is the final theorem of the paper).
