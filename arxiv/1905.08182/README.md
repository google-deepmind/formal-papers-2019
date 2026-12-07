# Some Properties of Geodesic $(\alpha, E)$-Preinvex Functions on a Riemannian Manifold

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of:

- **Title**: *Some properties of geodesic $(\alpha,E)$-preinvex functions on a Riemannian manifold*
- **Authors**: Absos Ali Shaikh, Chandan Kumar Mondal, Ravi P. Agarwal
- **Source**: [`arXiv:1905.08182v2`](https://arxiv.org/abs/1905.08182v2) (`math.DG`, 20 May 2019; revised 2 Aug 2019)

## Formalization Notes

All references below are to the compiled source `main.tex` of:

Absos Ali Shaikh, Chandan Kumar Mondal, and Ravi P. Agarwal, *Some properties of geodesic $(\alpha,E)$-preinvex functions on a Riemannian manifold*, `arXiv:1905.08182v2` (2019).

### 1. Example 3.1 (`main.tex`, lines 111–129): Definition of $E(x)$ and Upper Bound on $\alpha$

- **Source statement**: For a Cartan–Hadamard manifold $M$ and $A = B(x_0, r_1) \cup B(y_0, r_2)$ with $0 < r_1, r_2 < \frac{1}{2} d(x_0, y_0)$, the source writes
  $$E(x) = \{y \in \gamma_{x, y} : d(x_0, y) = r_1 / 2\} \quad \text{for all } x \in A$$
  and allows an arbitrary bifunction $\alpha : M \times M \to \mathbb{R} - \{0\}$ in $\gamma_{E(x), E(y)}(t) = \exp_{E(y)}(t \alpha(E(x), E(y)) \eta(E(x), E(y)))$.
- **Note**:
  1. In $\{y \in \gamma_{x, y} : d(x_0, y) = r_1 / 2\}$, the symbol $y$ is bound by the set-builder notation rather than referring to $x_0$, and at $x = x_0 \in B(x_0, r_1)$ the constant curve $\gamma_{x_0, x_0} \equiv x_0$ contains no point at distance $r_1 / 2 > 0$ from $x_0$.
  2. Even when $E$ maps $A$ into $B(x_0, r_1)$, an arbitrary nonzero bifunction $\alpha$ can push $\gamma_{E(x), E(y)}(1)$ outside $B(x_0, r_1) \cup B(y_0, r_2)$ when $E(x) \neq E(y)$.
- **Counterexample and formalization**:
  - `not_isGeodesicAlphaEInvexSet_union_ball_large_alpha` in [`Examples.lean`](Papers/arxiv_1905_08182/Examples.lean) shows that on $M = \mathbb{R}$ with $x_0 = 0$, $y_0 = 10$, $r_1 = r_2 = 2$, and $\alpha \equiv 4$, the geodesic leaves $B(0, 2) \cup B(10, 2)$ at $t = 1$.
  - `radialBallContract` and `isGeodesicAlphaEInvexSet_union_ball` in [`Examples.lean`](Papers/arxiv_1905_08182/Examples.lean) define $E$ radially along $\gamma_{x_0, x}$ on an arbitrary Cartan–Hadamard manifold $M$ (mapping $x$ to the point on $\gamma_{x_0, x}$ at distance $r_1 / 2$ from $x_0$ when $d(x_0, x) \ge r_1 / 2$, and fixing $x$ inside $B(x_0, r_1 / 2)$) and assume $\alpha(p, q) \in (0, 1]$ for $p, q \in B(x_0, r_1)$, proving via Cartan–Hadamard geodesic ball convexity that $A = B(x_0, r_1) \cup B(y_0, r_2)$ is a geodesic $(\alpha, E)$-invex set.

### 2. Proposition 4.1 (`main.tex`, lines 132–146): Lower Sections $S_\lambda$

- **Source statement**: For a geodesic $(\alpha, E)$-preinvex function $f : S \to \mathbb{R}$ and $\lambda \in \mathbb{R}$, every lower section $S_\lambda := \{x \in S : f(x) \le \lambda\}$ is asserted to be a geodesic $(\alpha, E)$-invex set.
- **Note**: In the proof (lines 141–143), $x, y \in S_\lambda$ gives $f(x) \le \lambda$ and $f(y) \le \lambda$, from which the proof deduces $t f(E(x)) + (1 - t) f(E(y)) \le t \lambda + (1 - t) \lambda = \lambda$. This step requires $E(S_\lambda) \subseteq S_\lambda$ (i.e., $f(E(x)) \le \lambda$ whenever $x \in S$ and $f(x) \le \lambda$, as holds for example when $f(E(x)) \le f(x)$ on $S$), as well as $S_\lambda \neq \emptyset$ so that $S_\lambda$ satisfies the nonemptiness requirement of Definition 3.1.
- **Counterexample and formalization**:
  - `counterexample_prop_4_1` in [`Counterexamples.lean`](Papers/arxiv_1905_08182/Counterexamples.lean) exhibits $M = S = \mathbb{R}$, $\alpha \equiv 1$, $\eta(x, y) = x - y$, $E(x) = x + 1$, and $f(x) = x$: $S$ is open, $S_0 = (-\infty, 0]$ is nonempty, and $f$ is geodesic $(\alpha, E)$-preinvex on $\mathbb{R}$, whereas $S_0$ is not geodesic $(\alpha, E)$-invex because for $x = y = 0 \in S_0$ the geodesic is constantly $E(0) = 1 \notin S_0$.
  - `IsGeodesicAlphaEPreinvexOn.isGeodesicAlphaEInvexSet_sublevel` and `IsGeodesicAlphaEPreinvexOn.isGeodesicAlphaEInvexSet_sublevel_of_apply_le` in [`Properties.lean`](Papers/arxiv_1905_08182/Properties.lean) prove the amended statement under $S_\lambda \neq \emptyset$ and $E(S_\lambda) \subseteq S_\lambda$.

### 3. Theorem 4.3 (`main.tex`, lines 204–232): Invexity Implies Preinvexity Under Condition (C)

- **Source statement**: Under Condition (C), if $f : S \to \mathbb{R}$ is differentiable and geodesic $(\alpha, E)$-invex on $S$, then $f$ is geodesic $(\alpha, E)$-preinvex on $S$.
- **Note**: In the proof (lines 210–230), setting $q = \gamma_{E(x), E(y)}(t)$ gives the $(\alpha, E)$-invexity inequalities at $E(q)$ (lines 212 and 215), whereas Condition (C) (lines 198–200) applies to $\alpha(E(x), q)\eta(E(x), q)$ and $\alpha(E(y), q)\eta(E(y), q)$ at $q$ rather than $E(q)$; moreover, line 228 yields
  $$f(E(\gamma_{E(x), E(y)}(t))) \le t f(E(x)) + (1 - t) f(E(y)),$$
  which implies $f(\gamma_{E(x), E(y)}(t)) \le t f(E(x)) + (1 - t) f(E(y))$ (line 230) when $E$ fixes points along the canonical geodesics $\gamma_{E(x), E(y)}$ (as holds when $E$ is a retraction onto a geodesically invex image).
- **Counterexample and formalization**:
  - `counterexample_thm_4_3` in [`Counterexamples.lean`](Papers/arxiv_1905_08182/Counterexamples.lean) takes $M = S = \mathbb{R}^2$, $\alpha \equiv 1$, $\eta(x, y) = x - y$, $E(x_1, x_2) = (x_1, x_1^2)$, and $f(x_1, x_2) = (x_2 - x_1^2)^2$: Condition (C) holds on $\mathbb{R}^2$, and $f$ is $C^\infty$ and geodesic $(\alpha, E)$-invex on $\mathbb{R}^2$ (since $f \circ E \equiv 0$ and $df_{E(y)} = 0$), yet at $x = (1, 0)$, $y = (-1, 0)$, $t = 1/2$ one has $f(\gamma_{E(x), E(y)}(1/2)) = f(0, 1) = 1 > 0 = \frac{1}{2} f(E(x)) + \frac{1}{2} f(E(y))$.
  - `IsGeodesicAlphaEInvexOn.isGeodesicAlphaEPreinvexOn` in [`Properties.lean`](Papers/arxiv_1905_08182/Properties.lean) establishes the amended theorem when $E$ fixes points along the canonical geodesics of $S$.

### 4. Theorem 4.6 (`main.tex`, lines 269–299): Marginal Infimum $f(p) = \inf_{q \in S} F(p, q)$

- **Source statement**: For $F : S \times S \to \mathbb{R}$ continuous and geodesic $(\alpha, E)$-preinvex in each variable separately, $f(p) = \inf_{q \in S} F(p, q)$ is asserted to be geodesic $(\alpha, E)$-preinvex on $S$.
- **Note**:
  1. Separate geodesic $(\alpha, E)$-preinvexity in each variable does not suffice for the step $F(\gamma(s), \lambda(s)) \le s F(E(p_0), E(q_0)) + (1 - s) F(E(p_1), E(q_1))$ (line 292), which uses joint geodesic $(\alpha, E)$-preinvexity along the product geodesic $\Gamma = (\gamma, \lambda)$ in $S \times S$.
  2. Approximating $f(E(p_0))$ and $f(E(p_1))$ by $F(E(p_0), E(q_0))$ and $F(E(p_1), E(q_1))$ (lines 277–278 and 290–293) requires boundedness below and infimum invariance $\inf_{q \in S} F(p, E(q)) = \inf_{q \in S} F(p, q)$ for all $p \in S$.
- **Counterexample and formalization**:
  - `counterexample_thm_4_6` in [`Counterexamples.lean`](Papers/arxiv_1905_08182/Counterexamples.lean) takes $M = \mathbb{R}$, $S = (-1, 1)$, $\alpha \equiv 1$, $\eta(x, y) = x - y$, $E = \mathrm{id}$, and $F(p, q) = p q$: $F$ is continuous and geodesic $(\alpha, E)$-preinvex in each variable separately, whereas $f(p) = \inf_{q \in (-1, 1)} p q = -|p|$ is not geodesic $(\alpha, E)$-preinvex on $(-1, 1)$ ($f(0) = 0 > -1/2 = \frac{1}{2} f(-1/2) + \frac{1}{2} f(1/2)$).
  - `counterexample_thm_4_6_inf_invariance` in [`Counterexamples.lean`](Papers/arxiv_1905_08182/Counterexamples.lean) takes $M = S = \mathbb{R}$, $\alpha \equiv 1$, $\eta(x, y) = x - y$, $E(x) = \max(x, 0)$, and $F(p, q) = -\min((p - 1)^2, 1)\,\max(\min(-q, 1), 0)$: $F$ is continuous, bounded below, and jointly geodesic $(\alpha, E)$-preinvex on $\mathbb{R} \times \mathbb{R}$, yet $f(p) = \inf_{q \in \mathbb{R}} F(p, q) = -\min((p - 1)^2, 1)$ fails geodesic $(\alpha, E)$-preinvexity at $p_0 = 2$, $p_1 = 0$, $s = 1/2$ ($f(1) = 0 > -1 = \frac{1}{2} f(E(0)) + \frac{1}{2} f(E(2))$).
  - `IsGeodesicAlphaEPreinvexOn.iInf_snd` in [`Operations.lean`](Papers/arxiv_1905_08182/Operations.lean) proves the amended theorem under joint geodesic $(\alpha, E)$-preinvexity of $F$ on $S \times S$, boundedness below in $q$, and $\inf_{q \in S} F(p, E(q)) = \inf_{q \in S} F(p, q)$.

## Source & Attribution

- **Title**: *Some properties of geodesic $(\alpha,E)$-preinvex functions on a Riemannian manifold*
- **Author(s)**: Absos Ali Shaikh, Chandan Kumar Mondal, Ravi P. Agarwal
- **Copyright**: Copyright © 2019 Absos Ali Shaikh, Chandan Kumar Mondal, Ravi P. Agarwal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1905.08182v2 (`arXiv:1905.08182v2`); `arXiv math.DG` (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, examples, propositions, and theorems in Sections 2–4 of `arXiv:1905.08182v2` on smooth finite-dimensional Riemannian manifolds, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Geodesic convexity, invexity, and $(\alpha, E)$-invexity (Sections 2–3)**:
   - Geodesically convex functions (`IsGeodesicConvex`, Definition 2.1).
   - Geodesic invex sets, geodesic preinvex functions, and geodesic invex functions (`IsGeodesicInvexSet`, `IsGeodesicPreinvexOn`, `IsGeodesicInvexOn`, Definitions 2.2 and 2.3).
   - Geodesic $(\alpha, E)$-invex sets (`IsGeodesicAlphaEInvexSet`, Definition 3.1), their canonical unique geodesic selector `IsGeodesicAlphaEInvexSet.uniqueGeodesic`, their exponential-map characterization `isGeodesicAlphaEInvexSet_iff_riemannianExp` on complete Riemannian manifolds, and specializations to geodesic invex sets (`α ≡ 1, E = id`), geodesic $\alpha$-invex sets (`E = id`), and geodesic $E$-invex sets (`α ≡ 1`).
   - Geodesic $(\alpha, E)$-preinvex functions (`IsGeodesicAlphaEPreinvexOn`, Definition 3.2) and geodesic $(\alpha, E)$-invex functions (`IsGeodesicAlphaEInvexOn`, Definition 3.3).
2. **Example 3.1 on general Cartan–Hadamard manifolds (Section 3)**:
   - Global exponential normal domain (`isNormalDomain_univ_of_cartanHadamard`), geodesic convexity of squared distance (`isGeodesicConvex_dist_sq_of_cartanHadamard`), and geodesic convexity of open metric balls (`mem_ball_of_isGeodesicCurveOn_cartanHadamard`) on arbitrary Cartan–Hadamard manifolds.
   - Non-convexity of the union of two disjoint open balls `B(x₀, r₁) ∪ B(y₀, r₂)` (`not_isGeodesicConvex_union_ball`, Example 3.1) and its geodesic $(\alpha, E)$-invexity under radial contraction `radialBallContract` into `B(x₀, r₁)` with `α(p, q) ∈ (0, 1]` on `B(x₀, r₁)` (`isGeodesicAlphaEInvexSet_union_ball`), plus sharpness when `α` is unbounded (`not_isGeodesicAlphaEInvexSet_union_ball_large_alpha`).
3. **Sublevel sets, Property (P), Condition (C), and closure operations (Section 4)**:
   - Lower sections `S_λ = {x ∈ S | f(x) ≤ λ}` of a geodesic $(\alpha, E)$-preinvex function (`IsGeodesicAlphaEPreinvexOn.isGeodesicAlphaEInvexSet_sublevel`, Proposition 4.1).
   - Differentiable geodesic $(\alpha, E)$-preinvex functions are geodesic $(\alpha, E)$-invex (`IsGeodesicAlphaEPreinvexOn.isGeodesicAlphaEInvexOn`, Theorem 4.2).
   - Property (P) (`HasPropertyP`, `HasPropertyP.curveVelocityWithin_zero`, Definition 4.1), Levi–Civita parallel-transport Condition (C) (`SatisfiesConditionC`, `satisfiesConditionC_iff_symm_parallelTransport`), the implication `HasPropertyP.satisfiesConditionC`, and the converse characterization under Condition (C) when `E` fixes points along the canonical geodesics of `S` (`IsGeodesicAlphaEInvexOn.isGeodesicAlphaEPreinvexOn`, Theorem 4.3).
   - Closure under post-composition with increasing convex functions (`IsGeodesicAlphaEPreinvexOn.comp`, Theorem 4.4), pointwise suprema (`IsGeodesicAlphaEPreinvexOn.iSup`, Theorem 4.5), and marginal infima over products (`isGeodesicCurveOn_prod`, `IsGeodesicAlphaEPreinvexOn.iInf_snd`, Theorem 4.6).
4. **Joint witness and counterexamples**:
   - Joint witness `euclidTwo_joint_witness` on `EuclideanSpace ℝ (Fin 2)` simultaneously inhabiting `IsOpen`, `IsGeodesicAlphaEInvexSet`, `HasPropertyP`, `SatisfiesConditionC`, geodesic-fixpoint invariance for Theorem 4.3, `f (E x) ≤ f x` for Proposition 4.1, `IsGeodesicAlphaEPreinvexOn`, and `IsGeodesicAlphaEInvexOn` with non-identity orthogonal projection `E`, non-unit `α`, and non-constant `f`.
   - Four statement discrepancies in `arXiv:1905.08182v2` are documented with compiling counterexamples and amended formulations in `## Formalization Notes`.

## Module Map

| Source Section (`arXiv:1905.08182v2`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Definitions 2.1–2.3) & Section 3 (Definitions 3.1–3.3) | [`Papers/arxiv-1905.08182/Defs.lean`](Papers/arxiv_1905_08182/Defs.lean) | `IsGeodesicConvex`, `IsGeodesicInvexSet`, `IsGeodesicAlphaEInvexSet`, `uniqueGeodesic`, `isGeodesicAlphaEInvexSet_iff_riemannianExp`, `IsGeodesicAlphaEPreinvexOn`, `IsGeodesicAlphaEInvexOn` |
| Section 4 (Proposition 4.1, Theorem 4.2, Definition 4.1, Condition (C), Theorem 4.3) | [`Papers/arxiv-1905.08182/Properties.lean`](Papers/arxiv_1905_08182/Properties.lean) | `IsGeodesicAlphaEPreinvexOn.isGeodesicAlphaEInvexSet_sublevel`, `IsGeodesicAlphaEPreinvexOn.isGeodesicAlphaEInvexOn`, `HasPropertyP`, `SatisfiesConditionC`, `HasPropertyP.satisfiesConditionC`, `IsGeodesicAlphaEInvexOn.isGeodesicAlphaEPreinvexOn` |
| Section 4 (Theorems 4.4–4.6) | [`Papers/arxiv-1905.08182/Operations.lean`](Papers/arxiv_1905_08182/Operations.lean) | `IsGeodesicAlphaEPreinvexOn.comp`, `IsGeodesicAlphaEPreinvexOn.iSup`, `isGeodesicCurveOn_prod`, `IsGeodesicAlphaEPreinvexOn.iInf_snd` |
| Section 3 (Example 3.1 on Cartan–Hadamard manifolds) | [`Papers/arxiv-1905.08182/Examples.lean`](Papers/arxiv_1905_08182/Examples.lean) | `isNormalDomain_univ_of_cartanHadamard`, `isGeodesicConvex_dist_sq_of_cartanHadamard`, `mem_ball_of_isGeodesicCurveOn_cartanHadamard`, `not_isGeodesicConvex_union_ball`, `isGeodesicAlphaEInvexSet_union_ball`, `not_isGeodesicAlphaEInvexSet_union_ball_large_alpha` |
| Joint witness & Section 4 counterexamples | [`Papers/arxiv-1905.08182/Counterexamples.lean`](Papers/arxiv_1905_08182/Counterexamples.lean) | `euclidTwo_joint_witness`, `counterexample_prop_4_1`, `counterexample_thm_4_3`, `counterexample_thm_4_6`, `counterexample_thm_4_6_inf_invariance` |
