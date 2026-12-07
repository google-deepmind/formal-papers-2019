# Formalization of `arXiv:1902.07416v1` — *On AKKT optimality conditions for cone-constrained vector optimization problems*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Nguyen Van Tuyen, Yi-Bin Xiao, and Ta Quang Son, *On AKKT optimality conditions for cone-constrained vector optimization problems* (`arXiv:1902.07416v1`, `main.tex`).

## Formalization Notes

Source: `main.tex` (`arXiv:1902.07416v1`, *On AKKT optimality conditions for cone-constrained vector optimization problems*, Nguyen Van Tuyen, Yi-Bin Xiao, and Ta Quang Son).

Only compiled text before `\end{document}` is covered. One minor typographical discrepancy is documented below alongside its formal counterexample and amended statement.

---

### Statement Discrepancy 1 — Exponent in $K(x, r)$ in Example 3.16

1. **Source location**: `main.tex` (`arXiv:1902.07416v1`), Section 3, Example 3.16, line 523:
   $$K(x, r) = \left\{(\mu_1 + 2x_1\mu_2, 0) : \mu_1 \in \mathbb{R},\ \mu_2 \in \mathbb{R}_+,\ |\mu_1 x_1 + \mu_2 x_1^3| \leq r\right\}.$$
2. **Note**: Line 509 defines the constraint mapping by $g(x_1, x_2) = (x_1, x_1^2)$, so for $\mu = (\mu_1, \mu_2) \in \Theta_+ = \mathbb{R} \times \mathbb{R}_+$, the pairing evaluates to $\langle \mu, g(x)\rangle = \mu_1 x_1 + \mu_2 x_1^2$ rather than $\mu_1 x_1 + \mu_2 x_1^3$. Since the second component of $\nabla g(x)^*\mu = (\mu_1 + 2x_1 \mu_2, 0)$ is zero identically, the subsequent inclusion $K(x, r) \subseteq K((0, 0), 0) = \mathbb{R} \times \{0\}$ and the conclusion that AKKT-regularity holds at $\bar{x} = (0, 0)$ remain true under both expressions.
3. **Counterexample** (`Papers/arxiv_1902_07416/Regularity.lean`):
   At $x = (3, 0)$ and $r = 1$, the vector $w = (-1, 0)$ satisfies the printed cubic condition with $\mu_1 = -3$ and $\mu_2 = 1/3 \ge 0$ (giving $\mu_1 + 6\mu_2 = -1$ and $|\mu_1 \cdot 3 + \mu_2 \cdot 3^3| = |-9 + 9| = 0 \le 1$), whereas in the actual set $K((3, 0), 1)$ any $(\mu_1, \mu_2)$ with $\mu_1 + 6\mu_2 = -1$ and $\mu_2 \ge 0$ yields $\mu_1 \cdot 3 + \mu_2 \cdot 3^2 = 3(-1 - 6\mu_2) + 9\mu_2 = -3 - 9\mu_2 \le -3$, violating $|3\mu_1 + 9\mu_2| \le 1$:
   - `Optimization.example316_line523_cubic_counterexample`
   - `Optimization.example316_line523_cubic_display_ne`
4. **Amended statement** (`Papers/arxiv_1902_07416/Regularity.lean`):
   - `Optimization.example316_akktPerturbSet_eq`: proves the exact formula
     $$K(x, r) = \left\{(\mu_1 + 2x_1\mu_2, 0) : \mu_1 \in \mathbb{R},\ \mu_2 \in \mathbb{R}_+,\ |\mu_1 x_1 + \mu_2 x_1^2| \leq r\right\}$$
     for all $x \in \mathbb{R}^2$ and $r \in \mathbb{R}$.

## Source & Attribution

- **Title**: *On AKKT optimality conditions for cone-constrained vector optimization problems*
- **Author(s)**: Nguyen Van Tuyen, Yi-Bin Xiao, and Ta Quang Son
- **Copyright**: Copyright © 2019 Nguyen Van Tuyen, Yi-Bin Xiao, and Ta Quang Son
- **Source**: [https://arxiv.org/abs/1902.07416v1](https://arxiv.org/abs/1902.07416v1) (`arXiv:1902.07416v1`, math.OC, 2019-02-20)
- **Source Paper License**: CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source preprint is provided without warranties (see Section 5 of CC BY 4.0).
- **Modifications / Adaptation Notice**: This directory (`Papers/arxiv-1902.07416/` and `Papers/arxiv-1902.07416.lean`, including `README.md`) is an AI-generated Lean 4 formalization adapted from the source preprint. Mathematical statements and proofs have been translated and formalized in Lean 4; no endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Root umbrella**: `Papers/arxiv-1902.07416.lean` (`Papers.arxiv_1902_07416`)
- **Mathematical scope**: Covers all definitions, remarks, theorems, lemmas, and examples in the compiled text of `main.tex` (`arXiv:1902.07416v1`) up to `\end{document}` (Section 2: Definitions 2.1–2.2 and Lemma 2.3; Section 3: Definitions 3.1, 3.2, 3.6, 3.8, 3.10, 3.14, Remarks 3.9 and 3.11, Theorems 3.3, 3.5, 3.7, 3.12, and 3.15, and Examples 3.4, 3.13, and 3.16). Uncompiled comments (`%`-commented remarks and `\begin{comment}...\end{comment}` conclusions) are excluded.
- **Axioms & foundations**: All theorems and examples are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only, with zero `sorry`s, zero external axioms, and zero open-conjecture assumptions.
- **Reused infrastructure**: Built over `Mathlib`, `TauCeti`, and `PaperLib.Optimization` (`Conic.ProperCone`, `Conic.ReflexiveCone`, `Multiobjective.LocalCriticality`, `Multiobjective.ProperEfficiency`, `VariationalAnalysis.LimitingSubdiff`, `VariationalAnalysis.AdjointRegularity`).

## Mathematical Overview

1. **Variational Analysis Preliminaries (`Preliminaries.lean`)**:
   - Defines Fréchet and Mordukhovich limiting normal cones on real inner product spaces (`VariationalAnalysis.hilbertFrechetNormal`, `VariationalAnalysis.hilbertLimitingNormal`) and proves exact Riesz-duality bridges to `VariationalAnalysis.frechetNormalCone` and `VariationalAnalysis.limitingNormalCone`.
   - Defines Euclidean epigraphs and the Mordukhovich limiting subdifferential (`VariationalAnalysis.epigraphLp`, `VariationalAnalysis.euclideanLimitingSubdiff`), establishes Fermat's rule at local minima, and proves Lemma 2.3 (`VariationalAnalysis.euclideanLimitingSubdiff_maxObj_subset`) for finite maxima of $C^1$ functions via epigraphical reduction and Hahn–Banach separation.
2. **Core CCVP Formulations & Multiplier Conditions (`Defs.lean`)**:
   - Proves weak-$*$ closedness of the polar cone $\Theta_+ = \Theta.\mathrm{strongDual}$ (`ProperCone.isClosed_weakStar_strongDual`), defines the Riesz adjoint `Optimization.fderivAdj` of $\nabla g(x)$, the feasible set `Optimization.ccvpFeasibleSet`, and characterizes local/global weak Pareto efficiency.
   - Formalizes `Optimization.SatisfiesKKT` (Definition 3.1), `Optimization.SatisfiesAKKT` and `Optimization.IsAKKTSeq` (Definition 3.2), $\Theta$-convexity and convex CCVPs (`Optimization.IsConeConvex`, `Optimization.IsConvexCCVP`), strict constraint qualifications (`Optimization.IsStrictCQ`), and `Optimization.SatisfiesBAKKT` (Definition 3.6).
3. **Unconditional AKKT Necessity & Convex Sufficiency (`Optimality.lean`)**:
   - Proves Theorem 3.3 (`Optimization.satisfiesAKKT_of_isLocallyWeaklyEfficient`) in arbitrary real normed spaces via exact cone-distance penalization `Metric.infDist (g x) (-(Θ : Set Y))`, compactness on closed Euclidean balls, directional subdifferential analysis, and Hahn–Banach separation in $Y \times \mathbb{R}$.
   - Verifies Example 3.4 (`Optimization.isWeaklyEfficient_example34Point`, `Optimization.not_satisfiesKKT_example34Point`, `Optimization.isAKKTSeq_example34Seq`) and proves Theorem 3.5 (`Optimization.isWeaklyEfficient_iff_satisfiesAKKT_of_isConvexCCVP`) together with an explicit convex witness (`Optimization.exists_convexCCVP_weaklyEfficient_akkt_fin2`).
4. **BAKKT, Robinson CQ & Dually Compact Cones (`RobinsonCQ.lean`)**:
   - Proves Theorem 3.7 (`Optimization.SatisfiesBAKKT.satisfiesKKT`) in arbitrary normed spaces via Banach–Alaoglu weak-$*$ cluster points.
   - Formalizes `Optimization.SatisfiesRCQ` (Definition 3.8) and proves all parts of Remark 3.9 in Banach spaces via Baire category and geometric-series lifting (`Optimization.satisfiesRCQ_iff_range_add_conic_eq_univ`, `Optimization.satisfiesRCQ_iff_exists_fderiv_mem_neg_interior`).
   - Formalizes `ProperCone.IsDuallyCompact` (Definition 3.10), proves all four items of Remark 3.11 (finite domination, weak-$*$ local compactness via Banach–Steinhaus, sufficiency of finite dimension or nonempty interior plus the $\ell^2(\mathbb{N})$ hyperplane cone `Optimization.l2HyperplaneCone` with empty interior, and filter-level equivalence between weak-$*$ and norm convergence to $0$), proves Theorem 3.12 (`Optimization.satisfiesBAKKT_and_satisfiesKKT_of_satisfiesRCQ`) together with an infinite-dimensional joint witness (`Optimization.l2HyperplaneCone_joint_witness`), and verifies Example 3.13 (`Optimization.not_satisfiesRCQ_example313`).
5. **AKKT-Regularity (`Regularity.lean`)**:
   - Defines the perturbation multifunction `Optimization.akktPerturbSet` ($K(x, r)$), sequential outer limit `Optimization.akktOuterLimsup`, and `Optimization.IsAKKTRegular` (Definition 3.14), proves Theorem 3.15 (`Optimization.isAKKTRegular_iff_forall_contDiff_kkt` and `Optimization.isAKKTRegular_iff_forall_dim_contDiff_kkt`), and verifies Example 3.16 (`Optimization.isAKKTRegular_example316`, `Optimization.example316_zero_notMem_interior_linearizedCone`) along with the repaired quadratic formula and counterexample for line 523 of `main.tex`.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2, Def. 2.1 (lines 109–122) | `Preliminaries.lean` | `VariationalAnalysis.hilbertFrechetNormal`, `VariationalAnalysis.hilbertLimitingNormal`, `VariationalAnalysis.mem_hilbertLimitingNormal_iff_toDual_mem_limitingNormalCone` |
| Sec. 2, Def. 2.2 (lines 124–133) | `Preliminaries.lean` | `VariationalAnalysis.realEpigraph`, `VariationalAnalysis.epigraphLp`, `VariationalAnalysis.euclideanLimitingSubdiff`, `VariationalAnalysis.mem_euclideanLimitingSubdiff_iff_toDual_mem_limitingSubdiff` |
| Sec. 2, Lem. 2.3 (lines 135–143) | `Preliminaries.lean` | `VariationalAnalysis.maxObj`, `VariationalAnalysis.activeMaxSet`, `VariationalAnalysis.euclideanLimitingSubdiff_maxObj_subset`, `VariationalAnalysis.absFirstCoord_maxObj_benchmark` |
| Sec. 3, Standing setup & Def. 3.1 (lines 149–173) | `Defs.lean` | `ProperCone.isClosed_weakStar_strongDual`, `Optimization.fderivAdj`, `Optimization.ccvpFeasibleSet`, `Optimization.SatisfiesKKT` |
| Sec. 3, Def. 3.2 (lines 177–189) | `Defs.lean` | `Optimization.SatisfiesAKKT`, `Optimization.IsAKKTSeq`, `Optimization.satisfiesAKKT_iff_exists_isAKKTSeq`, `Optimization.SatisfiesKKT.satisfiesAKKT` |
| Sec. 3, Thm. 3.3 (lines 191–211) | `Optimality.lean` | `Optimization.isMinOn_sup'_sub_of_isLocallyWeaklyEfficient`, `Optimization.satisfiesAKKT_of_isLocallyWeaklyEfficient`, `Optimization.satisfiesAKKT_of_isWeaklyEfficient` |
| Sec. 3, Ex. 3.4 (lines 213–267) | `Optimality.lean` | `Optimization.example34Obj`, `Optimization.example34Con`, `Optimization.isWeaklyEfficient_example34Point`, `Optimization.not_satisfiesKKT_example34Point`, `Optimization.isAKKTSeq_example34Seq` |
| Sec. 3, Convexity & Thm. 3.5 (lines 269–315) | `Defs.lean`, `Optimality.lean` | `Optimization.IsConeConvex`, `Optimization.IsConvexCCVP`, `Optimization.isWeaklyEfficient_iff_satisfiesAKKT_of_isConvexCCVP`, `Optimization.exists_convexCCVP_weaklyEfficient_akkt_fin2` |
| Sec. 3, SCQ & Def. 3.6 (lines 318–329) | `Defs.lean` | `Optimization.IsStrictCQ`, `Optimization.SatisfiesBAKKT`, `Optimization.SatisfiesBAKKT.satisfiesAKKT` |
| Sec. 3, Thm. 3.7 (lines 331–342) | `RobinsonCQ.lean` | `Optimization.SatisfiesBAKKT.satisfiesKKT`, `Optimization.satisfiesBAKKT_iff_satisfiesKKT`, `Optimization.isStrictCQ_satisfiesBAKKT` |
| Sec. 3, Def. 3.8 & Rem. 3.9 (lines 348–361) | `RobinsonCQ.lean` | `Optimization.SatisfiesRCQ`, `Optimization.satisfiesRCQ_iff_range_add_conic_eq_univ`, `Optimization.satisfiesRCQ_iff_exists_fderiv_mem_neg_interior` |
| Sec. 3, Def. 3.10 & Rem. 3.11 (lines 363–399) | `RobinsonCQ.lean` | `ProperCone.dualDominatedSet`, `ProperCone.IsDuallyCompact`, `ProperCone.isDuallyCompact_iff_exists_finset`, `ProperCone.isDuallyCompact_iff_locallyCompactSpace_weakStar`, `Optimization.l2HyperplaneCone`, `ProperCone.IsDuallyCompact.tendsto_weakStar_zero_iff_tendsto_norm_zero` |
| Sec. 3, Thm. 3.12 (lines 401–430) | `RobinsonCQ.lean` | `Optimization.satisfiesBAKKT_and_satisfiesKKT_of_satisfiesRCQ`, `Optimization.isStrictCQ_satisfiesRCQ`, `Optimization.l2HyperplaneCone_joint_witness` |
| Sec. 3, Ex. 3.13 (lines 432–449) | `RobinsonCQ.lean` | `Optimization.example313Obj`, `Optimization.example313Con`, `Optimization.isWeaklyEfficient_example313`, `Optimization.satisfiesBAKKT_example313`, `Optimization.not_satisfiesRCQ_example313` |
| Sec. 3, $K(x, r)$ & Def. 3.14 (lines 450–463) | `Regularity.lean` | `Optimization.akktPerturbSet`, `Optimization.convex_akktPerturbSet`, `Optimization.akktPerturbSet_mul_pos`, `Optimization.akktOuterLimsup`, `Optimization.IsAKKTRegular` |
| Sec. 3, Thm. 3.15 (lines 466–498) | `Regularity.lean` | `Optimization.isAKKTRegular_iff_forall_contDiff_kkt`, `Optimization.isAKKTRegular_iff_forall_dim_contDiff_kkt`, `Optimization.IsAKKTRegular.isStrictCQ` |
| Sec. 3, Ex. 3.16 (lines 502–529) | `Regularity.lean` | `Optimization.example316Cone`, `Optimization.example316Con`, `Optimization.example316_zero_notMem_interior_linearizedCone`, `Optimization.example316_akktPerturbSet_eq`, `Optimization.example316_line523_cubic_counterexample`, `Optimization.isAKKTRegular_example316` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv_1902_07416/Preliminaries.lean` | 973 |
| `Papers/arxiv_1902_07416/Defs.lean` | 753 |
| `Papers/arxiv_1902_07416/Optimality.lean` | 1,252 |
| `Papers/arxiv_1902_07416/RobinsonCQ.lean` | 1,439 |
| `Papers/arxiv_1902_07416/Regularity.lean` | 784 |
| `Papers/arxiv-1902.07416.lean` | 138 |
| **Total (`Papers/arxiv-1902.07416*`)** | **5,339** |
