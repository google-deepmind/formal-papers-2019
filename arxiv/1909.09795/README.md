# Second-Order Optimality Conditions for Multiobjective Optimization Problems with Constraints

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Nguyen Quang Huy, Bui Trong Kien, Gue Myung Lee, and Nguyen Van Tuyen, *Second-order optimality conditions for multiobjective optimization problems with constraints* (`arXiv:1909.09795v1`, `main.tex`).

## Formalization Notes

The notes below record two statement discrepancies identified while formalizing `main.tex` (`arXiv:1909.09795v1`, Nguyen Quang Huy, Bui Trong Kien, Gue Myung Lee, and Nguyen Van Tuyen, *Second-order optimality conditions for multiobjective optimization problems with constraints*), together with compiling Lean 4 counterexamples in `Papers/arxiv_1909_09795/ErrataCounterexample.lean` and `Papers/arxiv_1909_09795/ProductCounterexample.lean` and the amended theorem statements in `Papers/arxiv_1909_09795/OptimalityConditions.lean`.

---

### 1. Non-Surjective $H'(\hat x)$ with Non-Singleton Convex Set $K \subseteq H''(\hat x; d)$ in Theorems 3.4 and 3.3

- **Source location**: `main.tex`, Theorem 3.4 (lines 636–678, specifically Case 2 at lines 676–678) and Theorem 3.3 (lines 611–634, 765–777).
- **Note**: In Case 2 of the proof of Theorem 3.4 (`main.tex` lines 676–678), when $H'(\hat x)(X)$ is a proper closed subspace of $Y$, the Hahn–Banach separation theorem gives a nonzero functional $y_0^* \in Y^* \setminus \{0\}$ vanishing on $H'(\hat x)(X)$, and the proof sets $\mu = 0$, $x^* = 0$, and $y^* = y_0^*$ or $y^* = -y_0^*$ in order to obtain $\delta^*(-y^*; K) \le 0$.
  - When $K = \{k_0\}$ is a singleton (or more generally when $y_0^*$ does not take both positive and negative values on $K$), one of $y^* = y_0^*$ or $y^* = -y_0^*$ indeed satisfies $\delta^*(-y^*; K) = \langle -y^*, k_0 \rangle \le 0$.
  - However, when $K \subseteq H''(\hat x; d)$ is an arbitrary convex set containing points with both $\langle y_0^*, k_1 \rangle > 0$ and $\langle y_0^*, k_2 \rangle < 0$ (in particular, when $\operatorname{span} K$ is dense in $Y$ while $H'(\hat x) = 0$), every nonzero $y^* \in Y^*$ satisfies $\delta^*(-y^*; K) > 0$, whereas conditions (i)–(ii) with $H'(\hat x) = 0$ and $Q = X$ force $x^* = 0$ and $\mu = 0$.
- **Compiling counterexample**: `Papers.arxiv_1909_09795.main_result_nonsurjective_counterexample` (`Papers/arxiv_1909_09795/ErrataCounterexample.lean`) constructs $(X, Y) = (\mathbb{R}, \ell^2(\mathbb{N}))$, $m = 1$, $f_1(x) = -x$, $D = Q = \mathbb{R}$, $\hat x = 0$, $d = 1$, a strictly Fréchet differentiable map $H_{\mathrm{err}} : \mathbb{R} \to \ell^2(\mathbb{N})$ satisfying $H_{\mathrm{err}}^{-1}(0) = \{0\}$ and $H_{\mathrm{err}}'(0) = 0$ (closed range $\{0\}$), and a convex subset $K_{\mathrm{err}} \subseteq H_{\mathrm{err}}''(0; 1)$ whose linear span is dense in $\ell^2(\mathbb{N})$. Every standing and local hypothesis of Theorem 3.4 holds, yet no nonzero multiplier $(\mu, x^*, y^*)$ satisfies conditions (i)–(iii).
- **Formalization**:
  - `Papers.arxiv_1909_09795.main_result` and `Papers.arxiv_1909_09795.main_result_1` (`Papers/arxiv_1909_09795/OptimalityConditions.lean`) state the general convex-set theorems under surjectivity of `fderiv ℝ H xHat`.
  - `Papers.arxiv_1909_09795.main_result_singleton` and `Papers.arxiv_1909_09795.main_result_1_singleton` (`Papers/arxiv_1909_09795/OptimalityConditions.lean`) establish the full conclusions for singleton sets $K = \{k_0\}$ and $M = \{m_0\}$ assuming only that `Set.range (fderiv ℝ H xHat)` is closed (which also suffices for `lagrangeMultipliers_nonempty` at $d = 0$ and `corollary_3_1`).

---

### 2. Joint Sequential Realizability of $K \times M$ in the Product-Space Reduction of Theorem 3.3

- **Source location**: `main.tex`, Theorem 3.3 (lines 611–634 and proof at lines 765–777).
- **Note**: To deduce Theorem 3.3 for problem $(P)$ from Theorem 3.4 for problem $(\widetilde P)$ on $X \times Z$ with $\widetilde H(x, z) = (H(x), G(x) - z)$, the proof applies Theorem 3.4 to $\widetilde K = K \times M$ for arbitrary convex sets $K \subseteq H''(\hat x; d)$ and $M \subseteq G''(\hat x; d)$. Because $H''(\hat x; d)$ and $G''(\hat x; d)$ are sequential Painlevé–Kuratowski upper limits as $\varepsilon \to 0^+$, two elements $k_0 \in H''(\hat x; d)$ and $m_0 \in G''(\hat x; d)$ may be realized along incompatible sequences $\varepsilon_n \to 0^+$ and $\tilde\varepsilon_n \to 0^+$, so $K \times M$ need not be a subset of $\widetilde H''((\hat x, G(\hat x)); (d, G'(\hat x)d))$ unless $K \times M$ is jointly realized (for instance, when at least one of $H$ or $G$ has a genuine second-order directional limit along $d$, or when $K \times M \subseteq \widetilde H''((\hat x, G(\hat x)); (d, G'(\hat x)d))$ is assumed directly). Without joint realizability, the decoupled conclusion of Theorem 3.3 can fail even when $H'(\hat x)$ is surjective and $K, M$ are singletons.
- **Compiling counterexample**: `Papers.arxiv_1909_09795.prod_secondOrderWeakDirDeriv_strict_subset` (`Papers/arxiv_1909_09795/ProductCounterexample.lean`) defines $H_{\mathrm{osc}}(x) = x^2 \sin(\log |x|)$ and $G_{\mathrm{osc}}(x) = x^2 \cos(\log |x|)$ for $x \ne 0$ (with $H_{\mathrm{osc}}(0) = G_{\mathrm{osc}}(0) = 0$) on $X = Y = Z = \mathbb{R}$. Both functions are strictly Fréchet differentiable at $0$ with derivative $0$, and $(2, 2) \in H_{\mathrm{osc}}''(0; 1) \times G_{\mathrm{osc}}''(0; 1)$, yet $(2, 2) \notin \widetilde H''((0, 0); (1, 0))$ because $(2\sin(\log \varepsilon))^2 + (2\cos(\log \varepsilon))^2 = 4 \ne 8$ for every $\varepsilon > 0$.
- **Formalization**: `Papers.arxiv_1909_09795.main_result_1` and `Papers.arxiv_1909_09795.main_result_1_singleton` (`Papers/arxiv_1909_09795/OptimalityConditions.lean`) state the compatibility condition explicitly as `K ×ˢ M ⊆ secondOrderWeakDirDeriv (fun p : X × Z ↦ (H p.1, G p.1 - p.2)) (xHat, G xHat) (d, fderiv ℝ G xHat d)` (and `(k₀, m₀) ∈ secondOrderWeakDirDeriv ...` in the singleton case), which is automatically discharged in `corollary_3_1` via a common subsequence in `Fin (p + k) → ℝ`.

## Source & Attribution

- **Title**: *Second-order optimality conditions for multiobjective optimization problems with constraints*
- **Author(s)**: Nguyen Quang Huy, Bui Trong Kien, Gue Myung Lee, Nguyen Van Tuyen
- **Copyright**: Copyright © 2019 Nguyen Quang Huy, Bui Trong Kien, Gue Myung Lee, Nguyen Van Tuyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1909.09795 (`arXiv:1909.09795v1`); arXiv math.OC (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All definitions, examples, propositions, lemmas, theorems, and corollaries of `arXiv:1909.09795v1` (`main.tex`) are formalized inside `namespace Papers.arxiv_1909_09795` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2.1 (`SecondOrderSubdiff.lean`)**: Gâteaux-$C^{1,1}$ functions (`IsGateauxC11On`), weak-$*$ sequential compactness of the dual unit ball, Banach-space Clarke subdifferential calculus, second-order Clarke subdifferentials (`clarkeSecondOrderSubdiff`, Definition 2.1, Proposition 2.2), the two-variable example $f(x, y) = \int_0^x |s|\,ds + y^2$ (Example 2.3), the second-order mean value theorem and its scalar Taylor lemma (Theorem 2.4, Lemma 2.5), and second-order weak directional derivatives (`secondOrderWeakDirDeriv`, Proposition 2.6, Corollary 2.7).
- **Section 2.2 (`SecondOrderVariations.lean`, `TangentDescent.lean`)**: second-order descent, admissible, and tangent variation sets (`secondOrderDescentVar`, `secondOrderAdmissibleVar`, `secondOrderTangentVar`, Definitions 2.8–2.10, Remark 2.11), linearized second-order descent sufficiency (`linearizedDescentSet_subset_secondOrderDescentVar`, Proposition 2.12), Lyusternik-type tangent variation characterization of equality-constraint null-sets (`mem_secondOrderTangentVar_zeroSet_iff`, Lemma 2.13), dual normal cones and continuous affine adjoint sets (`adjointSet`, Definition 2.14), positive cones and second-order interior sets (`posCone`, `secondOrderInteriorSet`, Lemma 2.15), and convex separation / adjoint set characterizations (Lemmas 2.16–2.18).
- **Section 3 (`TangentDescent.lean`, `OptimalityConditions.lean`, `FiniteDimKKT.lean`)**: weak Pareto efficient solutions (`Multiobjective.IsWeaklyEfficient`, Definition 3.1), empty intersection of second-order variation sets (`iInter_secondOrderDescentVar_inter_eq_empty`, Lemma 3.2), critical and regular directions (`criticalDirections`, `IsRegularDirection`), Dubovitskii–Milyutin second-order necessary optimality conditions for $(P_1)$ (`main_result`, `main_result_singleton`, Theorem 3.4) and for general constrained problem $(P)$ (`main_result_1`, `main_result_1_singleton`, Theorem 3.3), nonemptiness of first-order Lagrange multipliers at $d = 0$ (`lagrangeMultipliers_nonempty`, Remark 3.5), and finite-dimensional second-order Karush–Kuhn–Tucker conditions (`corollary_3_1`, Corollary 3.6).

Two subtle quantifier/compatibility conditions in Theorems 3.3 and 3.4 of `arXiv:1909.09795v1` are documented in `## Formalization Notes`, proved necessary via compiling counterexamples in `Papers/arxiv_1909_09795/ErrataCounterexample.lean` and `Papers/arxiv_1909_09795/ProductCounterexample.lean`, and reflected in `main_result` / `main_result_singleton` and `main_result_1` / `main_result_1_singleton`.

## Module Map

- `Papers/arxiv_1909_09795/SecondOrderSubdiff.lean`: Gâteaux-$C^{1,1}$ regularity, second-order Clarke subdifferentials, planar example, second-order MVT, and second-order weak directional derivatives.
- `Papers/arxiv_1909_09795/SecondOrderVariations.lean`: Second-order variation sets, dual normal cones, continuous affine adjoint sets, second-order interior sets, and convex separation lemmas.
- `Papers/arxiv_1909_09795/TangentDescent.lean`: Linearized descent set sufficiency, tangent variations to equality-constraint null-sets, feasible sets, weak Pareto efficiency, variation disjointness, and critical/regular directions.
- `Papers/arxiv_1909_09795/OptimalityConditions.lean`: Second-order necessary optimality theorems for $(P_1)$ (`main_result`, `main_result_singleton`) and $(P)$ (`main_result_1`, `main_result_1_singleton`), and first-order Lagrange multiplier existence (`lagrangeMultipliers_nonempty`).
- `Papers/arxiv_1909_09795/FiniteDimKKT.lean`: Finite-dimensional second-order KKT conditions (`corollary_3_1`) and a joint non-vacuity benchmark (`main_result_1_nonvacuous_benchmark`).
- `Papers/arxiv_1909_09795/ErrataCounterexample.lean`: Counterexample (`main_result_nonsurjective_counterexample`) for the first discrepancy recorded in `## Formalization Notes`.
- `Papers/arxiv_1909_09795/ProductCounterexample.lean`: Counterexample (`prod_secondOrderWeakDirDeriv_strict_subset`) for the second discrepancy recorded in `## Formalization Notes`.
