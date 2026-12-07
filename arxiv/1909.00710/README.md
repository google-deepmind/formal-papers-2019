# Charnes–Cooper Scalarization and Convex Vector Optimization (`arXiv:1909.00710v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Standalone, `sorry`-free Lean 4 formalization of Poonam Kesarwani and Joydeep Dutta,
*Charnes-Cooper Scalarization and Convex Vector Optimization* (`arXiv:1909.00710v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All notes below refer to the compiled source `CC_Saclar.tex`
(`arXiv:1909.00710v1`, Poonam Kesarwani and Joydeep Dutta, *Charnes-Cooper Scalarization and
Convex Vector Optimization*).

### 1. Nonzero-Weight Requirement in Proposition 1.1 (forward direction)

- **Source location**: Section 1, Proposition 1.1 (line 58 of
  `CC_Saclar.tex`, `arXiv:1909.00710v1`).
- **Note**: The converse direction explicitly requires weights $\tau_1, \ldots, \tau_m \ge 0$
  not all simultaneously zero, whereas the forward direction states only $\tau_1 \ge 0, \ldots,
  \tau_m \ge 0$ without excluding $\tau = 0$. When $\tau = 0$, every feasible $x^* \in X$ solves
  the zero scalar problem $(CP_0)$, even if $x^*$ is not a weak Pareto minimizer.
- **Counterexample in Lean**:
  `Papers.arxiv_1909_00710.not_isWeaklyEfficient_of_zero_weights_counterexample` in
  `Papers/arxiv_1909_00710/WeakOptimality.lean` constructs the closed convex problem
  $X = [0, 1] \subseteq \mathbb{R}$, $f_0(x) = f_1(x) = x$, $\tau = (0, 0)$, and $x^* = 1 \in X$,
  showing $x^*$ minimizes $\tau_0 f_0 + \tau_1 f_1$ on $X$ without being a weak Pareto minimizer.
- **Formalized statement**:
  `Papers.arxiv_1909_00710.isWeaklyEfficient_iff_exists_nonzero_weights_isMinOn` in
  `Papers/arxiv_1909_00710/WeakOptimality.lean` includes the nonzero-weight hypothesis `τ ≠ 0`
  in both directions.

### 2. Subproblem Attainment in Remark 3.2 (lines 229–231)

- **Source location**: Section 3, Remark 3.2 (lines 229–231 of `CC_Saclar.tex`,
  `arXiv:1909.00710v1`).
- **Note**: Remark 3.2 states that Theorem 3.1 generalizes when convexity of each $f_i$ is
  replaced by properness, lower semicontinuity, and $\mathbb{R}^m_+$-convexity and compactness of
  $X$ is replaced by $\mathbb{R}^m_+$-completeness of $(f(x_0) - \mathbb{R}^m_+) \cap f(X)$
  (meaning every componentwise non-increasing sequence $\{f(a_n)\}$ with $a_n \in X$ admits a lower
  bound $f(a)$ with $a \in X$). While Part 2 (every limit point of a generated sequence $\{x_k\}$ is
  Pareto efficient) holds for closed $X$ and lower semicontinuous $f_i$
  (`Papers.arxiv_1909_00710.isEfficient_of_isCC1Seq_lsc_tendsto_subseq`),
  $\mathbb{R}^m_+$-completeness alone does not guarantee Part 1, namely nonemptiness of the
  Charnes–Cooper subproblem solution set $\mathrm{Sol}(P_k)$.
- **Counterexample in Lean**:
  `Papers.arxiv_1909_00710.remark3_2_orderComplete_empty_ccSolSet_counterexample` in
  `Papers/arxiv_1909_00710/Algorithm.lean` constructs the closed convex rotated-Lorentz-cone subset
  $X = \{(u, v, z) \in \mathbb{R}^3 \mid -1 \le u \le 0,\; \tfrac{1}{2} u(u + 1) \le v \le 0,\;
  0 \le z,\; u^2 \le (-v) z\}$, linear (hence continuous and convex) objectives
  $f_0(u, v, z) = u$, $f_1(u, v, z) = v$, and initial point $x_0 = (0, 0, 0) \in X$. Every
  componentwise non-increasing sequence in $X$ has a componentwise lower bound in $X$
  (`IsOrderComplete f X x₀`), yet $\inf_{x \in \hat{X}(x_0)} (f_0(x) + f_1(x)) = -1$ is approached
  along $u \to -1^+$, $v = \tfrac{1}{2}u(u+1) \to 0^-$, $z = u^2/(-v) \to +\infty$ and is never
  attained in $X$, so $\mathrm{Sol}(P_0) = \emptyset$. (Note that the Bonnel–Iusem–Svaiter
  reference handles unboundedness via $\mathbb{R}^m_+$-completeness for existence of Pareto
  minimizers rather than attainment of the unweighted sum $f_0 + f_1$.)
- **Formalized statement**: `Papers.arxiv_1909_00710.nonempty_ccSolSet_of_isCompact_image` in
  `Papers/arxiv_1909_00710/Algorithm.lean` proves nonemptiness of $\mathrm{Sol}(P_k)$ when the
  lower objective section $(f(x_0) - \mathbb{R}^m_+) \cap f(X)$ is compact (and
  `Papers.arxiv_1909_00710.isEfficient_of_isCC1Seq_lsc_tendsto_subseq` establishes limit-point
  Pareto efficiency under lower semicontinuity and closedness).

### 3. Constraint Base Point Typo in Proximal Subproblem $\hat{P}(f, X, x^*)$ (lines 236–240)

- **Source location**: Section 3, displayed problem $\hat{P}(f, X, x^*)$ (lines 236–240 of
  `CC_Saclar.tex`, `arXiv:1909.00710v1`).
- **Note**: The constraint in $\hat{P}(f, X, x^*)$ is typeset as
  $f_i(x) - f_i(x_0) \le 0$ rather than $f_i(x) - f_i(x^*) \le 0$, whereas the objective uses
  $\|x - x^*\|^2$ and the immediately following sentence (line 241) characterizes Pareto optimality
  of $x^*$ via optimality of $x^*$ in $\hat{P}(f, X, x^*)$. When $x_0 \ne x^*$, $x^*$ need not
  satisfy $f_i(x^*) \le f_i(x_0)$ (for instance, on Example 4.1 with $x_0 = 0$, $x^* = 2$ is Pareto
  optimal yet $f_1(2) = 4 > 0 = f_1(0)$).
- **Formalized statement**: `Papers.arxiv_1909_00710.isParetoMinimizer_iff_isMinOn_proxCCObj` in
  `Papers/arxiv_1909_00710/Algorithm.lean` uses the constraint set `ccFeasibleSet f X xStar`
  ($f_i(x) \le f_i(x^*)$) matching the intended characterization of $x^*$, under convexity of $X$
  and each $f_i$. (We also note that the converse direction of line 241 relies on convexity of $f_i$
  and $X$: for the nonconvex function $f_1(x) = -\tfrac{1}{4} x^2$ on $X = [0, 1]$, $x^* = 0$
  minimizes $f_1(x) + \tfrac{1}{2} x^2 = \tfrac{1}{4} x^2$ on $[0, 1]$ without being a Pareto
  minimizer.)

## Source & Attribution

- **Title**: Charnes-Cooper Scalarization and Convex Vector Optimization
- **Authors**: Poonam Kesarwani, Joydeep Dutta
- **Copyright**: Copyright © 2019 Poonam Kesarwani and Joydeep Dutta (retained by the authors under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/1909.00710](https://arxiv.org/abs/1909.00710) (`arXiv:1909.00710v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source material and this adaptation are provided as-is without
  warranties of any kind, as set forth in Section 5 of the CC BY 4.0 license
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization
  (`Papers/arxiv_1909_00710/*.lean` and `README.md`) is an AI-generated adaptation
  translating and formalizing the mathematical definitions, theorems, proofs, and numerical examples
  from the `arXiv:1909.00710v1` preprint into Lean 4. No endorsement by or affiliation with the
  original authors or copyright holders is implied.

## Scope & Dependencies

- **Exact formalized scope**: All mathematical content in Sections 1–4 of
  `CC_Saclar.tex` (`arXiv:1909.00710v1`), covering:
  1. Convex vector optimization problems (CVOP), weak/strong Pareto minimizers, weighted-sum
     scalarization (Proposition 1.1), subdifferential/normal-cone optimality (eq. (1.2)), Slater's
     normal-cone formula (eq. (1.3)), KKT optimality (Theorem 1.2), and Geoffrion proper minimizers
     with strong KKT conditions;
  2. The Charnes–Cooper scalarization $P(f, X, x_0)$ and Ehrgott–Wiecek equivalence (Theorem 2.1),
     Slater failure at Pareto minimizers, the strong Abadie-type regularity condition (Definition 2.2),
     smooth and nonsmooth examples (Examples 2.3 and 2.4), smooth strong KKT necessary and
     sufficient conditions via Farkas polar cones (Theorem 2.5), and the nonsmooth bipolar
     necessary optimality condition (Remark 2.6);
  3. Algorithm CC1, subproblem well-definedness and limit-point Pareto convergence on compact sets
     (Theorem 3.1), lower semicontinuous and $\mathbb{R}^m_+$-completeness analysis (Remark 3.2),
     strongly convex proximal Charnes–Cooper scalarization $\hat{P}(f, X, x^*)$, and the
     Bonnel–Iusem–Svaiter `ALG1` subproblem;
  4. All four convex bi-objective numerical test problems in Section 4 (Schaffer, Jahn, Binh, and
     the nonsmooth $\max / \ell_1$ box problem) with convexity, compactness, exact Pareto-set
     characterizations, non-smoothness/non-Geoffrion separation witnesses, and explicit CC1 steps.
- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`); no
  external axioms or unproven hypotheses are assumed.
- **Note on statement precision**: Three minor source discrepancies (missing $\tau \ne 0$ in the
  forward direction of Proposition 1.1, subproblem attainment under $\mathbb{R}^m_+$-completeness
  alone in Remark 3.2, and the $f_i(x_0)$ vs. $f_i(x^*)$ index in the display of
  $\hat{P}(f, X, x^*)$) are documented with formal counterexamples and amended theorems in
  `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_1909_00710/WeakOptimality.lean`](Papers/arxiv_1909_00710/WeakOptimality.lean):
  Section 1 — inequality-constrained feasible sets, Slater condition, inner-product
  subdifferentials, Proposition 1.1 / eq. (1.1) and $\tau = 0$ counterexample, eq. (1.2), Slater
  normal-cone characterization (eq. (1.3)), Theorem 1.2, and Geoffrion strong KKT conditions.
- [`Papers/arxiv_1909_00710/StrongKKT.lean`](Papers/arxiv_1909_00710/StrongKKT.lean):
  Section 2 — Charnes–Cooper scalar problem `P(f, X, x₀)` (eq. (2.1)), Theorem 2.1, strong
  Abadie-type regularity (`HasStrongAbadie`, Definition 2.2 / eq. (2.2)), Examples 2.3–2.4, Farkas
  polar-cone identity (eq. (2.8)), Theorem 2.5 (smooth strong KKT characterization, eqs. (2.3)–(2.5)),
  and Remark 2.6 (nonsmooth bipolar formula eq. (2.9) and necessary condition).
- [`Papers/arxiv_1909_00710/Algorithm.lean`](Papers/arxiv_1909_00710/Algorithm.lean):
  Section 3 — Algorithm CC1 (`ccSolSet`, `IsCC1Seq`), Theorem 3.1, Remark 3.2 (`IsOrderComplete`,
  l.s.c. limit-point convergence, compact-image well-definedness, and rotated-Lorentz-cone
  counterexample), strongly convex proximal scalarization `proxCCObj`, and Bonnel–Iusem–Svaiter
  `alg1Obj`.
- [`Papers/arxiv_1909_00710/Examples.lean`](Papers/arxiv_1909_00710/Examples.lean):
  Section 4 — complete formalizations and exact Pareto-set characterizations for Example 4.1
  (Schaffer), Example 4.2 (Jahn), Example 4.3 (Binh), and Example 4.4 (nonsmooth $\max / \ell_1$
  problem).
- `## Formalization Notes`: Documented source discrepancies, compiling Lean counterexamples, and
  amended statements.
