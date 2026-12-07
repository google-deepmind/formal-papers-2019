# Backward Martingale Optimal Transport & Insider-Trading Equilibrium (`arXiv:1906.03309v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Dmitry Kramkov and Yan Xu, *"An optimal transport problem
with backward martingale constraints motivated by insider trading"*, `arXiv:1906.03309v1`.

**Scope & Axioms**: Formalizes all compiled definitions, propositions, lemmas, theorems,
corollaries, examples, and remarks across §§1–6 and Appendices A–B (`Kyle-one-period.tex`)
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and
zero external axioms. Four minor statement discrepancies identified in the source text are proved
via counterexamples and repaired cleanly in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *An optimal transport problem with backward martingale constraints motivated by insider trading*
- **Author(s)**: Dmitry Kramkov, Yan Xu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1906.03309 (`arXiv:1906.03309v1`); DOI: https://doi.org/10.1214/21-aap1678; *The Annals of Applied Probability* (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and their [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

Every declaration lives strictly inside `namespace Papers.arxiv_1906_03309` across the submodules
of [`Papers.arxiv_1906_03309`](.):

| Module | Paper Coverage | Main Declarations |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_1906_03309/Defs.lean) | Problem (5), (18), (21), Definitions 4.4, 6.1, Minty parametrization | `cost`, `IsMartingaleMeasure`, `Gamma`, `IsOptimalPlan`, `IsMaximalMonotoneSet`, `mintyLeft`, `mintyRight`, `phiG`, `psiG`, `IsDRegular`, `Xcal`, `IsOptimalMap`, `IsEquilibrium` |
| [`AppendixA.lean`](Papers/arxiv_1906_03309/AppendixA.lean) | Appendix A (Theorem A.1) | `QInfty`, `SSpace`, `closure_QInfty_eq_SSpace`, `theorem_8` |
| [`DualSpace.lean`](Papers/arxiv_1906_03309/DualSpace.lean) | Appendix B Part 1 (Lemmas B.1–B.5) | `lemma_16`, `lemma_17`, `lemma_18`, `lemma_19`, `lemma_20`, `IsAbove`, `IsBelow` |
| [`DualSpaceDiff.lean`](Papers/arxiv_1906_03309/DualSpaceDiff.lean) | Appendix B Part 2 (Lemmas B.7–B.11, Theorem B.6) | `domGradPhi`, `DcPhi`, `lemma_21`–`lemma_25`, `theorem_9`, `ESeg_eq_G_sdiff_udomArg` |
| [`DualSpaceTriangles.lean`](Papers/arxiv_1906_03309/DualSpaceTriangles.lean) | Appendix B Part 3 (Lemma B.13) | `curvedTriangle`, `precOrder`, `DInterval`, `lemma_26_a`, `lemma_26_b`, `lemma_26_b_counterexample` |
| [`DualSpaceIntervalBounds.lean`](Papers/arxiv_1906_03309/DualSpaceIntervalBounds.lean) | Appendix B Part 3 (Lemma B.14 Part 1) | `isCompact_DInterval`, `DInterval_biLipschitz`, `DInterval_strict_decr_graph_iff` |
| [`DualSpaceInterval.lean`](Papers/arxiv_1906_03309/DualSpaceInterval.lean) | Appendix B Part 3 (Lemma B.14 Part 2) | `exists_strict_between_precOrder`, `fst_image_DInterval_eq_Icc`, `lemma_27` |
| [`DualSpaceSlices.lean`](Papers/arxiv_1906_03309/DualSpaceSlices.lean) | Appendix B Part 3 (Lemmas B.15–B.16, Theorem B.12) | `DMulti`, `Arg3Set`, `lemma_28`, `theorem_10`, `lemma_29_literal_false`, `lemma_29` |
| [`PrimalPlanCore.lean`](Papers/arxiv_1906_03309/PrimalPlanCore.lean) | §2 (Remark 2.1, Lemmas 2.7–2.12) | `remark_1_integral_cost_eq`, `isOptimalPlan_iff_max_fst_prod`, `lemma_1`, `lemma_2_exists_optimalPlan`, `lemma_3`–`lemma_6` |
| [`PrimalPlan.lean`](Papers/arxiv_1906_03309/PrimalPlan.lean) | §2 (Lemmas 2.13–2.14, Theorem 2.2, Corollaries 2.3, 2.5, Remarks 2.4, 2.6) | `lemma_7_setIntegral`, `lemma_7_ae`, `lemma_7`, `lemma_8`, `theorem_1_exists`, `theorem_1_equiv`, `corollary_1`, `remark_2`, `corollary_2`, `remark_3_iff`, `remark_3_literal_false` |
| [`DualProblem.lean`](Papers/arxiv_1906_03309/DualProblem.lean) | §3 (Lemma 3.1, Theorem 3.2) | `lemma_9`, `convex_dualDomFunctions`, `IsDualMaximizer`, `theorem_2_duality`, `theorem_2_char`, `theorem_2_unique` |
| [`OptimalMaps.lean`](Papers/arxiv_1906_03309/OptimalMaps.lean) | §4 Part 1 (Lemmas 4.2–4.3, Theorem 4.1) | `law_prod_mem_Gamma_of_mem_Xcal`, `plan_le_map`, `lemma_10`, `lemma_11`, `theorem_3`, `theorem_3_sInf` |
| [`RegularOptimalMaps.lean`](Papers/arxiv_1906_03309/RegularOptimalMaps.lean) | §4 Part 2 (Definition 4.4, Theorems 4.5–4.6) | `noAtoms_of_isDRegular`, `dualOptMapFun`, `law_optimalMap_isOptimalPlan`, `theorem_4`, `theorem_5` |
| [`Examples.lean`](Papers/arxiv_1906_03309/Examples.lean) | §5 (Examples 5.1–5.3) | `example_1`, `nu2`, `example_2_plan`, `example_2_map`, `example_2_map_nu2`, `example_3` |
| [`EquilibriumCore.lean`](Papers/arxiv_1906_03309/EquilibriumCore.lean) | §6 (Definition 6.1, Remark 6.2, Lemmas 6.4–6.6, 6.8, Theorem 6.3) | `pricingDual`, `isEquilibrium_profit_eq_neg_cost`, `remark_4_insider_profit_ge_kyle`, `lemma_12`–`lemma_15`, `theorem_6` |
| [`Equilibrium.lean`](Papers/arxiv_1906_03309/Equilibrium.lean) | §6 (Theorem 6.7) | `theorem_7_exists`, `theorem_7_unique`, `theorem_7` |

## Shared Carriers Reused

- **Optimal transport & Wasserstein geometry**: `TauCeti.WassersteinSpace`,
  `TauCeti.HasFiniteMoment`, `TauCeti.wassersteinEDist`, `TauCeti.IsCoupling`,
  `PaperLib.MeasureTheory.OptimalTransport.{BoundedDensityApprox, ConvexMonotonePlan, OneDimUniqueness}`.
- **Monotone operators, convexity & probability**:
  `PaperLib.Analysis.FixedPoint.OperatorClasses`,
  `PaperLib.Optimization.MonotoneOperator.MaximalMonotone`,
  `TauCeti.Analysis.Convex.{Subdifferential, EffectiveDomain, Differentiability}`,
  `TauCeti.Probability.{Cdf, Quantile}`, `MeasureTheory.condExp`, `NullSingletonClass`,
  `intrinsicInterior ℝ`, `Measure.support`.

## Verification

All 16 submodules compile with zero `sorry`s, zero warnings under `-DwarningAsError=true`,
and depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
verified across all submodules of `Papers.arxiv_1906_03309` via:
- `lake build --no-ansi -q`
- `lake env lean -DwarningAsError=true Papers/arxiv_1906_03309/<Module>.lean`
- `lake exe module-system Papers.arxiv_1906_03309.<Module>`
- `lake exe axioms --module Papers.arxiv_1906_03309.<Module>`

## Formalization Notes

Source paper: Dmitry Kramkov and Yan Xu, *"An optimal transport problem with backward martingale
constraints motivated by insider trading"*, `arXiv:1906.03309v1`, DOI `10.1214/21-aap1678`,
compiled from `Kyle-one-period.tex`.

Four statement discrepancies were identified during formalization. Each literal statement is
disproved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via an explicit
counterexample, and a sharp repaired theorem matching the surrounding paper reasoning is proved in
the corresponding module.

### 1. Remark 2.6 (`Kyle-one-period.tex:451`, `arXiv:1906.03309v1`)

- **Statement discrepancy**: Remark 2.6 states that the trivial Dirac-mean martingale plan
  $\gamma = \delta_{\bar y} \otimes \nu$ ($\bar y = \int y \, d\nu$) is optimal for problem (5)
  *"if and only if the support of $\nu$ belongs to a line with negative or infinite slope"*. This
  omits horizontal lines (slope $0$), where $c(x, y) = (x_1 - y_1)(x_2 - y_2) = 0$ identically on
  the line so the hyperbolic non-crossing condition holds trivially.
- **Disproof of literal claim**: `Papers.arxiv_1906_03309.remark_3_literal_false` in
  `PrimalPlan.lean`, using the two-point horizontal distribution
  $\nu = \frac{1}{2}\delta_{(0,0)} + \frac{1}{2}\delta_{(1,0)}$.
- **Sharp repair**: `Papers.arxiv_1906_03309.remark_3_iff` in `PrimalPlan.lean`, characterizing
  optimality by
  $\exists a, b \ge 0,\ (a \ne 0 \lor b \ne 0) \land \forall y \in \mathrm{supp}\,\nu,\ a(y_1 - \bar y_1) + b(y_2 - \bar y_2) = 0$
  (lines with non-positive or infinite slope).

### 2. Example 5.2 (`Kyle-one-period.tex:1465`, `arXiv:1906.03309v1`)

- **Statement discrepancy**: Example 5.2 computes the optimal map value $-\frac{1}{3}$ and the
  optimal plan value $-\frac{4}{9}$, and then states *"the value function of the optimal map
  problem (21) is given by $-\frac{1}{3}$, which is strictly less than $-\frac{4}{9}$, the value
  of the optimal plan problem (5)"*, reversing the inequality sign ($-\frac{4}{9} < -\frac{1}{3}$).
- **Formal verification**: `Papers.arxiv_1906_03309.example_2_map` and
  `Papers.arxiv_1906_03309.example_2_map_nu2` in `Examples.lean` prove every admissible map
  $X \in \mathcal{X}(Y)$ has cost at least $-\frac{1}{3}$, the infimum is $-\frac{1}{3}$, the
  optimal plan attains $-\frac{4}{9}$, and explicitly verify
  `(-4 / 9 : ℝ) < -1 / 3 ∧ ¬ ((-1 / 3 : ℝ) < -4 / 9)`.

### 3. Lemma B.13(b) (`Kyle-one-period.tex:2482-2486`, `arXiv:1906.03309v1`)

- **Statement discrepancy**: Lemma B.13(b) states that for distinct
  $y^0, y^1 \in \mathrm{dom}\,\mathrm{Arg}_G \setminus G$, if $y^0 \notin \Delta^1$ and
  $y^1 \notin \Delta^0$, then $\Delta^0 \cap \Delta^1$ has at most one point (which is either
  $r^1 = s^0$ or $s^1 = r^0$). This omits the assumption that $y^0$ and $y^1$ lie on the **same
  side** of $G$ (both strictly above $G$ or both strictly below $G$). Across opposite sides of $G$,
  the boundaries along $G$ can overlap on a non-degenerate arc of $G$ even though
  $y^0 \notin \Delta^1$ and $y^1 \notin \Delta^0$.
- **Disproof of literal claim**: `Papers.arxiv_1906_03309.lemma_26_b_counterexample` in
  `DualSpaceTriangles.lean` with the piecewise-linear maximal monotone graph
  $G = \{(x, g(x)) \mid x \in \mathbb{R}\}$ where
  $g(x) = x + 2x_+ - \frac{13}{6}(x - \frac{2}{5})_+ - \frac{8}{15}(x - 1)_+ + \frac{1}{2}(x - 2)_+ + (x - \frac{23}{10})_+$,
  $y^0 = (-1, 3)$ (above $G$, with $r^0 = (0, 0), s^0 = (2, 2) \in \mathrm{Arg}_G(y^0)$), and
  $y^1 = (5, -\frac{1}{10})$ (below $G$, with $r^1 = (1, \frac{17}{10}), s^1 = (3, \frac{7}{2}) \in \mathrm{Arg}_G(y^1)$),
  satisfying $y^0 \notin \Delta^1$ and $y^1 \notin \Delta^0$ while both $r^1 = (1, \frac{17}{10})$
  and $s^0 = (2, 2)$ lie in $\Delta^0 \cap \Delta^1$.
- **Sharp repair**: `Papers.arxiv_1906_03309.lemma_26_b` and
  `Papers.arxiv_1906_03309.lemma_26` in `DualSpaceTriangles.lean` add the same-side hypothesis
  `(IsAbove G y0 ∧ IsAbove G y1) ∨ (IsBelow G y0 ∧ IsBelow G y1)`. Downstream applications
  (`lemma_27`, `lemma_28`, `lemma_29`, `theorem_10`) only invoke same-side comparisons.

### 4. Lemma B.16 (`Kyle-one-period.tex:2702`, `arXiv:1906.03309v1`)

- **Statement discrepancy**: Lemma B.16 defines $S = \{y \in \mathrm{dom}\,\mathrm{Arg}_G \mid
  |\mathrm{Arg}_G(y)| \ge 3\}$ without excluding $G$ (or intersecting with
  $D \subseteq \mathrm{dom}\,\mathrm{Arg}_G \setminus G$) and asserts that $S$ is countable. When
  $G$ contains a non-degenerate vertical or horizontal segment $E_i^G(t)$, every point
  $y \in E_i^G(t)$ satisfies $E_i^G(t) \subseteq \mathrm{Arg}_G(y)$, making $S \cap G$
  uncountable. (The paper's proof on lines 2714–2726 considers only $S \cap D'$ with
  $D' \subseteq D \subseteq \mathrm{dom}\,\mathrm{Arg}_G \setminus G$.)
- **Disproof of literal claim**: `Papers.arxiv_1906_03309.lemma_29_literal_false` in
  `DualSpaceSlices.lean` for the vertical line
  $G = \{x \in \mathbb{R}^2 \mid x_1 = 0\}$, showing $\{y \in \mathrm{dom}\,\mathrm{Arg}_G \mid
  |\mathrm{Arg}_G(y)| \ge 3\}$ is uncountable.
- **Sharp repair**: `Papers.arxiv_1906_03309.lemma_29` in `DualSpaceSlices.lean`, establishing
  countability of `Arg3Set G = {y ∈ domArg G \ G | ∃ x₁ x₂ x₃ ∈ ArgG G y, pairwise distinct}` and
  constructing Borel selectors $g_1, g_2$ into $G$ with $\mathrm{Arg}_G(y) = \{g_1(y), g_2(y)\}$ on
  $D \setminus \mathrm{Arg3Set}\,G$.
