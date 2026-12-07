# Characterization of the Equality of Weak Efficiency and Efficiency on Convex Free Disposal Hulls

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Naoki Hamada and Shunsuke Ichiki's paper characterizing when weak Pareto efficiency coincides with Pareto efficiency under convex free disposal hulls, together with illustrative two-dimensional examples, convex and strongly convex applications, and a multi-objective LASSO formulation.

## Formalization Notes

Source: Naoki Hamada and Shunsuke Ichiki, *Characterization of the equality of weak efficiency and efficiency on convex free disposal hulls*, `arXiv:1910.02867` (submitted 2019-10-07, updated 2021-03-05; [https://arxiv.org/abs/1910.02867](https://arxiv.org/abs/1910.02867)).

None.

## Source & Attribution

- **Title**: *Characterization of the equality of weak efficiency and efficiency on convex free disposal hulls*
- **Author(s)**: Naoki Hamada, Shunsuke Ichiki
- **Copyright**: Copyright © 2019 Naoki Hamada and Shunsuke Ichiki (retained by the authors under the CC BY 4.0 license; no separate copyright notice is printed in `main.tex`).
- **Source**: [https://arxiv.org/abs/1910.02867](https://arxiv.org/abs/1910.02867) (`arXiv:1910.02867v2`, `arXiv math.OC`, submitted 2019-10-07, updated 2021-03-05; staged LaTeX source `main.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_1910_02867/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Scope**: Formalizes all mathematical content of Sections 2–7 of `arXiv:1910.02867` (`main.tex`), including:
  - Section 2 & Section 4: free disposal hulls (`FDH Y`), subproblem Pareto sets (`S(f_I, X)`, `WS(f_I, X)`), convex disjoint separation (Lemma 4.1), the necessity remark (Remark 2.2), Theorem 2.1, and Proposition 2.3.
  - Section 3: all four planar polygon examples (Examples 3.1–3.4), computing `Min_{1}`, `Min_{2}`, `Min`, and `WMin` explicitly and verifying convexity or non-convexity of each free disposal hull.
  - Section 5 & Section 6: strictly efficient solutions (`SS(f, X)`), convexity of free disposal hulls for convex maps (Lemma 5.1), subproblem injectivity (Lemma 5.2), strong convexity injectivity (Lemma 5.3), and all four application corollaries (Corollaries 6.1–6.4).
  - Section 7: the OLS and $\ell_1$ objectives (Equation (7.1)), unmodified LASSO counterexample at $X = 0$, modified multi-objective LASSO (Equation (7.2)), convexity alongside non-differentiability and failure of strong convexity, residual and $\ell_1$-norm invariance (Lemma 7.2), and equality of weak efficiency and efficiency (Theorem 7.1).
- **Verification**: All theorems compile with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Architecture

- [Papers/arxiv_1910_02867/MainCharacterization.lean](Papers/arxiv_1910_02867/MainCharacterization.lean): Section 2 preliminaries, Pareto sets, free disposal hulls, ordered subproblem and preimage bridges, Section 4 separation lemma (Lemma 4.1), and main characterization theorems (Theorem 2.1, Remark 2.2, Proposition 2.3).
- [Papers/arxiv_1910_02867/Examples.lean](Papers/arxiv_1910_02867/Examples.lean): Section 3 two-dimensional polygonal examples (Examples 3.1–3.4: `ex1Domain`–`ex4Domain`).
- [Papers/arxiv_1910_02867/Applications.lean](Papers/arxiv_1910_02867/Applications.lean): Strictly efficient solutions and Sections 5–6 auxiliary lemmas (Lemmas 5.1–5.3) and optimization corollaries (Corollaries 6.1–6.4).
- [Papers/arxiv_1910_02867/MultiobjectiveLasso.lean](Papers/arxiv_1910_02867/MultiobjectiveLasso.lean): Section 7 OLS, unmodified LASSO counterexample, modified multi-objective LASSO (Equations (7.1)–(7.2)), non-differentiability/non-strong-convexity, Theorem 7.1, and Lemma 7.2.

## Source Correspondence

| Source item (`main.tex`) | Mathematical content | Lean declaration(s) (`namespace Papers.arxiv_1910_02867`) |
|:--- |:--- |:--- |
| Section 2 (Preliminaries) | Pareto sets, free disposal hull `FDH Y = Y + ℝ^m_{≥0}`, and subproblems `f_I` | `paretoSet`, `weakParetoSet`, `subproblemObj`, `nonnegOrthant`, `upperImage_id_eq_add_nonnegOrthant`, `upperImage_image_id_eq`, `orderedSubproblemObj`, `paretoSet_orderedSubproblemObj_eq`, `paretoSet_univ_eq_preimage` |
| Lemma 4.1 | Hyperplane separation of nonempty disjoint convex subsets of `ℝ^m` | `convex_disjoint_separation_inner`, `convex_disjoint_separation` |
| Remark 2.2 | Necessity `WMin Y = Min Y → ⋃ Min_I Y ⊆ Min Y` without FDH convexity | `iUnion_paretoSet_subproblemObj_subset_of_weakParetoSet_eq`, `iUnion_paretoSet_subproblemObj_subset_of_weakParetoSet_eq_fun` |
| Theorem 2.1 | Main characterization `WMin Y = Min Y ↔ ⋃ Min_I Y ⊆ Min Y` on convex `FDH Y` | `weakParetoSet_eq_paretoSet_iff_of_convex_upperImage` |
| Proposition 2.3 | Objective-map characterization `WS(f, X) = S(f, X) ↔ ⋃ S(f_I, X) ⊆ S(f, X)` | `weakParetoSet_eq_paretoSet_iff_of_convex_upperImage_image`, `weakParetoSet_eq_paretoSet_iff_of_convex_upperImage_fun`, `weakParetoSet_univ_eq_paretoSet_iff_of_convex_upperImage` |
| Example 3.1 | Convex `FDH Y`, subproblem containment and `WMin Y = Min Y` hold | `ex1Domain`, `convex_upperImage_ex1Domain`, `iUnion_subproblem_subset_ex1Domain`, `weakParetoSet_eq_paretoSet_ex1Domain` |
| Example 3.2 | Convex `FDH Y`, subproblem containment and `WMin Y = Min Y` fail | `ex2Domain`, `upperImage_ex2Domain_eq_ex1Domain`, `not_iUnion_subproblem_subset_ex2Domain`, `weakParetoSet_ne_paretoSet_ex2Domain` |
| Example 3.3 | Nonconvex `FDH Y`, subproblem containment holds while `WMin Y ≠ Min Y` | `ex3Domain`, `iUnion_subproblem_subset_ex3Domain`, `not_convex_upperImage_ex3Domain`, `weakParetoSet_ne_paretoSet_ex3Domain` |
| Example 3.4 | Nonconvex `FDH Y`, yet both subproblem containment and `WMin Y = Min Y` hold | `ex4Domain`, `iUnion_subproblem_subset_ex4Domain`, `weakParetoSet_eq_paretoSet_ex4Domain`, `not_convex_upperImage_ex4Domain` |
| Lemma 5.1 | Convexity of `FDH f(X)` for convex `f` on convex `X` | `convex_upperImage_of_convexOn`, `convex_upperImage_image_of_convexOn` |
| Lemma 5.2 | Injectivity of `f_I` on `S(f_I, X)` implies `S(f_I, X) ⊆ S(f, X)` | `paretoSet_subproblemObj_subset_of_injOn`, `paretoSet_orderedSubproblemObj_subset_of_injOn` |
| Lemma 5.3 | Strongly convex maps are injective on `S(f, X)` | `IsStronglyConvexMap`, `injOn_paretoSet_of_forall_strongConvexOn`, `injOn_paretoSet_of_isStronglyConvexMap` |
| Corollary 6.1 | Characterization under convex image `f(X)` | `weakParetoSet_eq_paretoSet_iff_of_convex_image` |
| Corollary 6.2 | Characterization for convex mappings on convex `X` | `weakParetoSet_eq_paretoSet_iff_of_convexOn` |
| Corollary 6.3 | Characterization for convex inequality-constrained problems | `weakParetoSet_eq_paretoSet_iff_of_convex_constrained` |
| Section 6 (Strictly efficient solutions) | Strictly efficient solutions `SS(f, X)` | `IsStrictlyEfficient`, `strictlyParetoSet`, `strictlyParetoSet_subset_paretoSet`, `strictlyParetoSet_eq_paretoSet_of_injOn` |
| Corollary 6.4 | Strongly convex maps satisfy `WS(f, X) = S(f, X) = SS(f, X)` | `weakParetoSet_eq_paretoSet_eq_strictlyParetoSet_of_isStronglyConvexMap` |
| Equation (7.1) & `X = 0` | Unmodified LASSO `(f₁, f₂)` and failure of `WS = S` at `X = 0` | `olsObj`, `olsObj_eq_lassoObjective_zero`, `lassoUnmodifiedObj`, `weakParetoSet_ne_paretoSet_lassoUnmodifiedObj_zero` |
| Equation (7.2) | Modified LASSO `f̃`, convexity, non-differentiability, non-strong-convexity | `lassoModifiedObj`, `lassoModifiedObj_zero_eq_lassoObjective`, `convexOn_lassoModifiedObj`, `not_differentiableAt_zero_lassoModifiedObj`, `not_isStronglyConvexMap_lassoModifiedObj` |
| Lemma 7.2 | Invariance of `‖Xθ - y‖²` and `‖θ‖₁` over `S(f̃₁, ℝ^n)` | `norm_sq_mulVec_sub_eq_and_vecL1Norm_eq_of_mem_paretoSet_subproblemObj_zero`, `norm_sq_mulVec_sub_eq_and_vecL1Norm_eq_of_isLassoMinimizer` |
| Theorem 7.1 | Equality `WS(f̃, ℝ^n) = S(f̃, ℝ^n)` for modified multi-objective LASSO | `weakParetoSet_eq_paretoSet_lassoModifiedObj` |
