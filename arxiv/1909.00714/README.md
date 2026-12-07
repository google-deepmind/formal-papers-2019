# Approximations for Pareto and Proper Pareto Solutions and their KKT Conditions (`arXiv:1909.00714v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete Lean 4 formalization of Poonam Kesarwani, Pradyuman K. Shukla, Joydeep Dutta, and Kalyanmoy Deb, *"Approximations for Pareto and Proper Pareto solutions and their KKT conditions"* (`arXiv:1909.00714v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Approximations for Pareto and Proper Pareto solutions and their KKT conditions*
- **Author(s)**: Poonam Kesarwani, Pradyuman K. Shukla, Joydeep Dutta, Kalyanmoy Deb
- **Copyright**: Copyright © 2019 Poonam Kesarwani, Pradyuman K. Shukla, Joydeep Dutta, Kalyanmoy Deb (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1909.00714 (`arXiv:1909.00714v1`); arXiv math.OC (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, proposition, lemma, benchmark example, and theorem across Sections 2–4 of `arXiv:1909.00714v1` (`main.tex`, lines 1–736; Sections 1 and 5 are narrative introduction and concluding remarks) is formalized inside `namespace Papers.arxiv_1909_00714` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Four minor statement discrepancies identified during formalization (involving shifted vs. unshifted vector lower semicontinuity in Theorem 2.6, convexity of the sets in Lemma 3.5, the lower bound $m - 1 \le \hat{M}$ in Remark 4.5, and Slater's constraint qualification and trade-off constant in Theorem 4.8) are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Formalization Notes

During the formalization of Poonam Kesarwani, Pradyuman K. Shukla, Joydeep Dutta, and Kalyanmoy Deb, *"Approximations for Pareto and Proper Pareto solutions and their KKT conditions"* (`arXiv:1909.00714v1`), four mathematical statement discrepancies and several minor notational typos in `main.tex` were identified, repaired, and accompanied by compiling counterexamples.

### 1. Shifted vs. Unshifted Vector Lower Semicontinuity in Theorem 2.6 & Definition 2.5 (lines 115–129)

- **Source statement**: Definition 2.5 (line 116) defines $f : U \to \mathbb{R}^m$ to be $(c, \mathbb{R}^m_+)$-lower semicontinuous if the unshifted sublevel sets $\{x \in U : t c - f(x) \in \mathbb{R}^m_+\}$ are closed for every $t \in \mathbb{R}$. Theorem 2.6 (lines 118–129) assumes $(c_0, \mathbb{R}^m_+)$-lower semicontinuity in the sense of Definition 2.5 together with $\mathbb{R}^m_+$-boundedness below and $\rho c_0$-efficiency at $x_0$, and concludes the existence of $\bar{x}_0 \in U$ with $\|\bar{x}_0 - x_0\| \le \sqrt{\rho}$ satisfying $f(x) + \sqrt{\rho}\|\bar{x}_0 - x\| c_0 - f(\bar{x}_0) \notin -\mathrm{int}(\mathbb{R}^m_+)$ for all $x \in U \setminus \{\bar{x}_0\}$.
- **Note**: Closedness of $\{x \in U : t c_0 - f(x) \in \mathbb{R}^m_+\}$ only ensures lower semicontinuity of the unshifted Gerstewitz functional $x \mapsto \max_i f_i(x)/c_{0,i}$, whereas the Tammer scalarization centered at $f(x_0)$ requires closedness of the shifted sublevel sets $\{x \in U : f(x_0) + t c_0 - f(x) \in \mathbb{R}^m_+\}$ (`IsShiftVecLowerSemicontinuousAt`, which holds automatically whenever $U$ is closed and each component $f_i$ is lower semicontinuous on $U$).
- **Counterexample and formalization**: In `Papers.arxiv_1909_00714.not_vector_ekeland_of_isVecLowerSemicontinuous` (`Foundations.lean`), taking $U = \mathbb{R}$, $c_0 = (1, 1)$, $\rho = 1/4$, $x_0 = 1/10$, and $f(x) = (x, 10 + x)$ for $x > 0$ while $f(x) = (5 + \max(x, -5), 10 + \max(x, -5))$ for $x \le 0$ satisfies all standing and stated assumptions under Definition 2.5 (since $t c_0 - f(x) \in \mathbb{R}^2_+$ reduces to $10 + \max(x, -5) \le t$), yet no $\bar{x}_0$ with $|\bar{x}_0 - 1/10| \le 1/2$ satisfies conclusion (2) because $f(x)$ approaches $(0, 10)$ as $x \downarrow 0$. Theorem `vector_ekeland_of_isShiftVecLowerSemicontinuousAt` proves Theorem 2.6 under `IsShiftVecLowerSemicontinuousAt` (and `vector_ekeland_of_isClosed_lowerSemicontinuousOn` deduces it from closedness of $U$ and componentwise lower semicontinuity).

### 2. Convexity Hypothesis in Lemma 3.5 (lines 76 & 225–229)

- **Source statement**: Section 2 (line 76) defines $N_A(x_0)$ as the convex normal cone $\{v \in \mathbb{R}^n : \langle v, x - x_0 \rangle \le 0 \text{ for all } x \in A\}$, while Lemma 3.5 (lines 225–229) states that for nonempty subsets $A, B \subseteq \mathbb{R}^m$ with $\bar{x} \in A \cap B$ and $N_A(\bar{x}) \cap (-N_B(\bar{x})) = \{0\}$, one has $N_{A \cap B}(\bar{x}) = N_A(\bar{x}) + N_B(\bar{x})$, omitting the hypothesis that $A$ and $B$ are convex (which holds in the paper's application on line 292 to $X$ and $\overline{B_\delta(x_0)}$).
- **Counterexample and formalization**: In `Papers.arxiv_1909_00714.not_convexNormalCone_inter_eq_add_nonconvex` (`ApproximateKKT.lean`), the non-convex cubic curves $A = \{(t, t^3) : t \in \mathbb{R}\}$ and $B = \{(t, -t^3) : t \in \mathbb{R}\}$ in $\mathbb{R}^2$ intersect at $\bar{x} = (0, 0)$ with $N_A(0) = N_B(0) = \{0\}$, so $N_A(0) \cap (-N_B(0)) = \{0\}$, whereas $A \cap B = \{(0, 0)\}$ gives $N_{A \cap B}(0) = \mathbb{R}^2 \ne \{0\} = N_A(0) + N_B(0)$. Theorem `convexNormalCone_inter_eq_add` establishes the identity under convexity of $A$ and $B$.

### 3. Lower Bound $m - 1 \le \hat{M}$ in Remark 4.5 (lines 399–402)

- **Source statement**: Remark 4.5 (lines 399–402) states that under convexity of the problem data and for a given $\hat{M} > 0$, there exists $s^* \in \mathrm{int}(\mathbb{R}^m_+)$ such that $\mathrm{Sol}_\epsilon(P(s^*)) \subseteq \mathcal{G}_{\hat{M}, \epsilon}(f, X) \subseteq \bigcup_{s \in \mathrm{int}(\mathbb{R}^m_+)} \mathrm{Sol}_\epsilon(P(s))$.
- **Note**: As noted on line 369, applying Theorem 4.2 with positive weights $s^*$ requires $\hat{M} \ge (m - 1) \max_{i,j} (s^*_i / s^*_j) \ge m - 1$. For $0 < \hat{M} < m - 1$, the set $\mathcal{G}_{\hat{M}, \epsilon}(f, X)$ can be empty even when $\mathrm{Sol}_\epsilon(P(s^*))$ is nonempty for every $s^* \in \mathrm{int}(\mathbb{R}^m_+)$.
- **Counterexample and formalization**: In `Papers.arxiv_1909_00714.not_exists_weightedEpsSolSet_subset_presetEpsGeoffrionSet_of_lt_card_sub_one` (`Geoffrion.lean`), on $\mathbb{R}^2$ ($m = 2$) with $f(x) = (x_1, x_2)$, feasible simplex $X = \{x \ge 0 : x_1 + x_2 \ge 1\}$ (satisfying Slater's constraint qualification), $\epsilon = 0$, and $\hat{M} = 1/2 < 2 - 1$, $\mathcal{G}_{1/2, 0}(f, X) = \emptyset$ while $\mathrm{Sol}_0(P(s^*))$ is nonempty for every $s^* \in \mathrm{int}(\mathbb{R}^2_+)$. Theorem `exists_pos_weights_weightedEpsSolSet_subset_and_subset_biUnion` proves the sandwich inclusion under $m - 1 \le \hat{M}$.

### 4. Slater's Constraint Qualification and Trade-Off Bound in Theorem 4.8 (lines 568–613)

- **Source statement**: Theorem 4.8 (lines 568–577) states that for CMOP, if $x_0 \in \mathcal{G}_{\hat{M}, \epsilon}(f, X)$ then there exist $\bar{\tau}^i \in S^m$ and $\bar{\mu}^i \in \mathbb{R}^l_+$ ($i \in I$) satisfying $(A)$ $0 \in \sum_{i \in I} \partial_{\bar{\epsilon}_i} L_i^{\hat{M}}(x_0, \bar{\tau}^i, \bar{\mu}^i)$ and $(B)$ $\sum_{r=1}^l \bar{\mu}^i_r g_r(x_0) \ge -\bar{\epsilon}_i$; conversely, if $x_0 \in X$ satisfies $(A)$ and $(B)$, then $x_0 \in \mathcal{G}_{\tilde{M}, 2\epsilon}(f, X)$ with $\tilde{M} = (1 + \hat{M})(m - 1)$.
- **Discrepancies**:
  1. *Missing Slater constraint qualification in necessity*: Line 579 delegates the forward implication to Theorem 4.6, which assumes Slater's constraint qualification. Without Slater's condition, `not_theorem_4_8_necessity_without_slater` (`Geoffrion.lean`) shows on $\mathbb{R}^1$ ($m = 2$, $\hat{M} = 1$, $\epsilon = 0$) with $f(x) = (x, x)$ and $g_1(x) = x^2$ that $x_0 = 0 \in \mathcal{G}_{1, 0}(f, X)$ admits no multipliers satisfying $(A)$. Theorem `exists_epsGradSubdiff_sum_of_mem_presetEpsGeoffrionSet` proves necessity under Slater's condition.
  2. *Trade-off constant in sufficiency*: Summing $\sum_{i \in I} \bigl(f_i + \sum_{j \ne i} \bar{\tau}^i_j \hat{M} f_j\bigr)$ yields weights $s_j = 1 + \hat{M} \sum_{i \ne j} \bar{\tau}^i_j \in [1, 1 + m\hat{M}]$ (rather than $1 + \hat{M} \sum_{k \ne i} \bar{\tau}^i_k \in [1, 1 + \hat{M}]$ as written on lines 611–612). When $m = 2$, $s_j \le 1 + \hat{M}$ still gives the printed bound $\tilde{M} = (1 + \hat{M})(m - 1) = 1 + \hat{M}$ (`mem_presetEpsGeoffrionSet_of_epsGradSubdiff_sum_card_two`), whereas for general $m \ge 1$ the sharp bound is $\tilde{M} \ge (m - 1) + m\hat{M}$ (`mem_presetEpsGeoffrionSet_of_epsGradSubdiff_sum`). In `not_theorem_4_8_converse_printed_bound_fin3`, an explicit 3-objective linear example on $\mathbb{R}^3$ satisfying Slater's condition with $\hat{M} = 2$ and $\epsilon = 0$ satisfies $(A)$ and $(B)$ at $x_0 = 0$ yet has $x_0 \notin \mathcal{G}_{\tilde{M}, 0}(f, X)$ for every $\tilde{M} < 8$ (in particular, for the printed value $(1 + \hat{M})(m - 1) = 6$).

### 5. Minor Notational Typos in `main.tex`

- Line 76: writes $x \in U$ instead of $x \in A$ inside the definition of $N_A(x_0)$.
- Lines 100 and 108: write $\epsilon \in \mathbb{R}^n_+$ instead of $\epsilon \in \mathbb{R}^m_+$.
- Line 119: writes $U \subseteq \mathbb{R}^m$ instead of $U \subseteq \mathbb{R}^n$ for the domain of $f : U \to \mathbb{R}^m$.
- Line 412: writes $\mu \in \mathbb{R}^m_+$ instead of $\mu \in \mathbb{R}^l_+$.
- Line 417: writes $\tau^i_j$ instead of $\bar{\tau}^i_j$ in the formula for $\bar{\epsilon}_i$.
- Line 555: writes $\mathcal{G}_{\tilde{M}, 2\bar{\epsilon}}(f, X)$ instead of $\mathcal{G}_{\tilde{M}, 2\epsilon}(f, X)$.
- Line 584: writes $L^{\hat{M}}_i(x, \bar{\tau}, \bar{\mu}^i) - L^{\hat{M}}_i(x, \bar{\tau}^i, \bar{\mu}^i)$ instead of $L^{\hat{M}}_i(x, \bar{\tau}^i, \bar{\mu}^i) - L^{\hat{M}}_i(x_0, \bar{\tau}^i, \bar{\mu}^i)$.

## Module Overview

- [`Papers/arxiv_1909_00714/Foundations.lean`](Papers/arxiv_1909_00714/Foundations.lean): Section 2 primitives—inequality-constrained feasible sets (`ineqFeasibleSet`), Loridan $\epsilon$-Pareto and weak $\epsilon$-Pareto optimality (`IsEpsEfficient`, `IsWeakEpsEfficient`, `epsParetoSet`, `weakEpsParetoSet`), local Pareto optimality, $\epsilon$-Geoffrion and $(\hat{M}, \epsilon)$-Geoffrion proper efficiency (`IsEpsGeoffrionProper`, `IsPresetEpsGeoffrionProper`, `presetEpsGeoffrionSet`, `presetGeoffrionSet`), Tammer's vector Ekeland variational principle (`vector_ekeland_of_isShiftVecLowerSemicontinuousAt`) with counterexample `not_vector_ekeland_of_isVecLowerSemicontinuous`, and convex / $\varepsilon$- / Clarke subdifferential calculus (`convexGradSubdiff`, `epsGradSubdiff`).
- [`Papers/arxiv_1909_00714/ApproximateKKT.lean`](Papers/arxiv_1909_00714/ApproximateKKT.lean): First half of Section 3—modified $\varepsilon$-KKT points (`IsModifiedEpsKKT`), exact KKT points (`IsKKTPoint`), Slater and Basic constraint qualifications (`SatisfiesSlaterCQ`, `SatisfiesBCQ`), convergence of modified $\varepsilon_k$-KKT sequences under Basic CQ (`isKKTPoint_of_tendsto_isModifiedEpsKKT`), and the convex normal cone intersection rule (`convexNormalCone_inter_eq_add`) with non-convex counterexample `not_convexNormalCone_inter_eq_add_nonconvex`.
- [`Papers/arxiv_1909_00714/SequentialKKT.lean`](Papers/arxiv_1909_00714/SequentialKKT.lean): Second half of Section 3—sequential approximate KKT necessity for locally Lipschitz problems under Slater CQ (`exists_subseq_approxKKT_of_isLocallyWeaklyEfficient`, `exists_subseq_approxKKT_of_isLocallyEfficient`), convex local-to-global Pareto efficiency (`isEfficient_of_isLocallyEfficient_convex`, `isWeaklyEfficient_of_isLocallyWeaklyEfficient_convex`), Durea–Dutta–Tammer approximate KKT necessity (`exists_isModifiedEpsKKT_of_isWeakEpsEfficient_convex`), and sequential modified $\sigma_k$-KKT necessity for convex problems (`exists_subseq_isModifiedEpsKKT_of_isEfficient_convex`, `exists_subseq_isModifiedEpsKKT_of_isWeaklyEfficient_convex`).
- [`Papers/arxiv_1909_00714/Geoffrion.lean`](Papers/arxiv_1909_00714/Geoffrion.lean): Section 4—system-of-inequalities characterization of $(\hat{M}, \epsilon)$-Geoffrion proper solutions (`geoffrionSystemSol`, `mem_presetEpsGeoffrionSet_iff_forall_not_exists_geoffrionSystemSol`), weighted-sum scalarization sufficiency and convex necessity (`mem_presetEpsGeoffrionSet_of_isWeightedEpsMin`, `exists_pos_weights_isWeightedEpsMin_of_mem_presetEpsGeoffrionSet`, `exists_pos_weights_weightedEpsSolSet_subset_and_subset_biUnion`), the discrete four-point three-objective benchmark (`discreteThreeObjSet`), the $(\hat{M}, i)$-Lagrangian saddle-point characterization (`geoffrionLagrangian`, `geoffrionModEps`, `geoffrion_saddle_of_mem_presetEpsGeoffrionSet`, `mem_presetEpsGeoffrionSet_of_geoffrion_saddle`, `mem_presetEpsGeoffrionSet_of_simple_saddle`), and approximate $\varepsilon$-subdifferential KKT characterizations (`exists_epsGradSubdiff_sum_of_mem_presetEpsGeoffrionSet`, `mem_presetEpsGeoffrionSet_of_epsGradSubdiff_sum`, `mem_presetEpsGeoffrionSet_of_epsGradSubdiff_sum_card_two`).

## Source-to-Lean Correspondence

| Paper Item (`main.tex` lines) | Module | Primary Lean Declaration(s) |
|:--- |:--- |:--- |
| Feasible set $X$, orthant & normal cones (lines 75–83) | `Foundations.lean` | `ineqFeasibleSet`, `nonnegOrthant_pointed`, `VariationalAnalysis.convexNormalCone` |
| Definition 2.1 (lines 84–88) | `Foundations.lean` | `IsEpsEfficient`, `IsWeakEpsEfficient`, `epsParetoSet`, `weakEpsParetoSet` |
| Definition 2.2 (lines 90–95) | `Foundations.lean` | `Multiobjective.IsLocallyEfficient`, `Multiobjective.IsLocallyWeaklyEfficient` |
| Definition 2.3 (lines 100–104) | `Foundations.lean` | `IsEpsGeoffrionProper`, `isEpsGeoffrionProper_iff_mul` |
| Definition 2.4 (lines 108–113) | `Foundations.lean` | `IsPresetEpsGeoffrionProper`, `presetEpsGeoffrionSet`, `presetGeoffrionSet` |
| Definition 2.5 (lines 115–117) | `Foundations.lean` | `IsOrthantBddBelow`, `IsVecLowerSemicontinuous`, `IsShiftVecLowerSemicontinuousAt` |
| Theorem 2.6 & Eq. (2.1) (lines 118–129) | `Foundations.lean` | `vector_ekeland_of_isShiftVecLowerSemicontinuousAt`, `not_vector_ekeland_of_isVecLowerSemicontinuous` |
| Convex & $\varepsilon$-subdifferentials (Eq. (2.2) & Definition 2.7, lines 131–151) | `Foundations.lean` | `convexGradSubdiff`, `convexGradSubdiff_add`, `epsGradSubdiff`, `clarkeGradSubdiff_eq_convexGradSubdiff` |
| Definition 3.1 (lines 155–160) | `ApproximateKKT.lean` | `IsModifiedEpsKKT`, `IsKKTPoint`, `isKKTPoint_iff_isModifiedEpsKKT_zero` |
| Definition 3.2 (lines 162–164) | `ApproximateKKT.lean` | `SatisfiesSlaterCQ` |
| Definition 3.3 (lines 165–167) | `ApproximateKKT.lean` | `SatisfiesBCQ` |
| Theorem 3.4 (lines 170–172) | `ApproximateKKT.lean` | `isKKTPoint_of_tendsto_isModifiedEpsKKT` |
| Lemma 3.5 (lines 225–229) | `ApproximateKKT.lean` | `convexNormalCone_inter_eq_add`, `not_convexNormalCone_inter_eq_add_nonconvex` |
| Theorem 3.6 (lines 231–243) | `SequentialKKT.lean` | `exists_subseq_approxKKT_of_isLocallyWeaklyEfficient`, `exists_subseq_approxKKT_of_isLocallyEfficient` |
| Lemma 3.8 (lines 311–313) | `SequentialKKT.lean` | `isEfficient_of_isLocallyEfficient_convex`, `isWeaklyEfficient_of_isLocallyWeaklyEfficient_convex` |
| Theorem 3.9 (lines 314–316) | `SequentialKKT.lean` | `exists_isModifiedEpsKKT_of_isWeakEpsEfficient_convex` |
| Theorem 3.10 (lines 317–319) | `SequentialKKT.lean` | `exists_subseq_isModifiedEpsKKT_of_isEfficient_convex`, `exists_subseq_isModifiedEpsKKT_of_isWeaklyEfficient_convex` |
| Proposition 4.1 (lines 338–340) | `Geoffrion.lean` | `geoffrionSystemSol`, `mem_presetEpsGeoffrionSet_iff_forall_not_exists_geoffrionSystemSol` |
| Theorem 4.2 (lines 343–346) | `Geoffrion.lean` | `IsWeightedEpsMin`, `weightedEpsSolSet`, `mem_presetEpsGeoffrionSet_of_isWeightedEpsMin` |
| Example 4.3 (lines 370–377) | `Geoffrion.lean` | `discreteThreeObjSet`, `presetGeoffrionSet_discreteThreeObjSet_two`, `presetGeoffrionSet_discreteThreeObjSet_one`, `presetGeoffrionSet_discreteThreeObjSet_eq_empty_of_lt_one` |
| Theorem 4.4 (lines 380–382) & Remark 4.5 (lines 399–402) | `Geoffrion.lean` | `exists_pos_weights_isWeightedEpsMin_of_mem_presetEpsGeoffrionSet`, `exists_pos_weights_weightedEpsSolSet_subset_and_subset_biUnion`, `not_exists_weightedEpsSolSet_subset_presetEpsGeoffrionSet_of_lt_card_sub_one` |
| $(\hat{M}, i)$-Lagrangian (Eq. (4.2)) & Theorem 4.6 (lines 405–418) | `Geoffrion.lean` | `unitSimplex`, `geoffrionLagrangian`, `geoffrionModEps`, `geoffrion_saddle_of_mem_presetEpsGeoffrionSet`, `mem_presetEpsGeoffrionSet_of_geoffrion_saddle` |
| Remark 4.7 & Eq. (4.11) (lines 544–566) | `Geoffrion.lean` | `mem_presetEpsGeoffrionSet_of_simple_saddle`, `zero_mem_epsGradSubdiff_geoffrionLagrangian_of_saddle` |
| Theorem 4.8 (lines 568–577) | `Geoffrion.lean` | `exists_epsGradSubdiff_sum_of_mem_presetEpsGeoffrionSet`, `mem_presetEpsGeoffrionSet_of_epsGradSubdiff_sum`, `mem_presetEpsGeoffrionSet_of_epsGradSubdiff_sum_card_two`, `not_theorem_4_8_necessity_without_slater`, `not_theorem_4_8_converse_printed_bound_fin3` |
