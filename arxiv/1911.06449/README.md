# Quadratic Addition Rules for Three $q$-Integers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every compiled definition, identity, functional equation, and theorem in `arXiv:1911.06449v1`.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Mongkhon Tuntapthai, *"Quadratic addition rules for three $q$-integers"*, `arXiv:1911.06449v1` (<https://arxiv.org/abs/1911.06449>). Routine domain conventions — specifically $u \neq 0$ and $v \neq 0$ where $-1/u$ and $-1/v$ appear in displayed formulas — are made explicit directly in Lean signatures and are not listed below.

### 1. Section 3, Theorem 3 (`Quadratic_addition_rules_for_three_q-integers.tex`, lines 383–414; proof lines 480–505)

#### Compiled source statement

In `arXiv:1911.06449v1`, Section 3 (lines 383–414), Theorem 3 considers a double sequence of polynomials $\mathcal{R} = \{r'_{n,k}(q)\}_{n,k=1}^\infty$ and polynomial sequences $\mathcal{S} = \{s'_k(q)\}_{k=1}^\infty$, $\mathcal{T} = \{t'_n(q)\}_{n=1}^\infty$, $\mathcal{W} = \{w'_m(q)\}_{m=1}^\infty$, $\mathcal{U} = \{u'_m(q)\}_{m=1}^\infty$, and $\mathcal{V} = \{v'_m(q)\}_{m=1}^\infty$ with constant initial polynomials $u'_1(q) \equiv u$ and $v'_1(q) \equiv v$ ($u, v \neq 0$), and states that

$$
r'_{n,k}(q)[m]_q + u'_m(q) s'_k(q)[n]_q + v'_m(q) t'_n(q)[k]_q + w'_m(q)[n]_q[k]_q = 0 \qquad (\forall m, n, k \ge 1)
$$

holds if and only if there exist initial polynomials $s(q), t(q)$ and sequences $\{r_{1,k}(q)\}_{k=1}^\infty$, $\{r_{n,1}(q)\}_{n=1}^\infty$ with common initial polynomial $r(q) = r_{1,1}(q)$ such that all six equations hold for every $m, n, k \ge 1$:

$$
\begin{aligned}
r'_{n,k}(q) &= r_{1,k}(q)[n]_q + r_{n,1}(q)[k]_q - r(q)[n]_q[k]_q, \\
s'_k(q) &= -\frac{1}{u}\bigl(r_{1,k}(q) - r(q)[k]_q - u s(q)[k]_q\bigr), \\
t'_n(q) &= -\frac{1}{v}\bigl(r_{n,1}(q) - r(q)[n]_q - v t(q)[n]_q\bigr), \\
u'_m(q) &= u [m]_q, \\
v'_m(q) &= v [m]_q, \\
w'_m(q) &= -\bigl(r(q) + u s(q) + v t(q)\bigr)[m]_q.
\end{aligned}
$$

#### Note

The backward ("if") direction holds unconditionally (`Papers.arxiv_1911_06449.isFirstKindQuadraticZeroIdentity_of_param`). Moreover, in the forward ("only if") direction, the formulas for $r'_{n,k}(q)$, $s'_k(q)$, and $t'_n(q)$ (with $r(q) = r'_{1,1}(q)$, $s(q) = s'_1(q)$, $t(q) = t'_1(q)$, $r_{1,k}(q) = r'_{1,k}(q)$, $r_{n,1}(q) = r'_{n,1}(q)$) and the general relation $w'_m(q) = -\bigl(r(q)[m]_q + u'_m(q) s(q) + v'_m(q) t(q)\bigr)$ hold for every solution.

Substituting these relations into the zero identity yields the exact bilinear identity

$$
\Bigl([m]_q - \frac{u'_m(q)}{u}\Bigr)\bigl(r_{1,k}(q) - r(q)[k]_q\bigr)[n]_q + \Bigl([m]_q - \frac{v'_m(q)}{v}\Bigr)\bigl(r_{n,1}(q) - r(q)[n]_q\bigr)[k]_q = 0.
$$

In lines 481–504 of `arXiv:1911.06449v1`, the expansion omits the $+ w'_m(q)[n]_q[k]_q$ summand and treats the fixed sequences $r_{1,k}(q) = r'_{1,k}(q)$ and $r_{n,1}(q) = r'_{n,1}(q)$ as arbitrary polynomials to conclude $u'_m(q) = u[m]_q$ and $v'_m(q) = v[m]_q$. When $r'_{1,k}(q) = r'_{1,1}(q)[k]_q$ for all $k \ge 1$ — equivalently, when $s'_k(q) = s'_1(q)[k]_q$ for all $k \ge 1$ — the first product vanishes identically and $u'_m(q)$ may be chosen arbitrarily for $m \ge 2$ (and symmetrically for $v'_m(q)$ when $t'_n(q) = t'_1(q)[n]_q$ for all $n \ge 1$).

#### Counterexample and sharp characterizations in Lean

In `Papers/arxiv_1911_06449/ZeroIdentity.lean`:

1. **Counterexample on $\mathbb{R}[X]$ (`Papers.arxiv_1911_06449.exists_counterexample_quadZeroIdentity_real`)**: Setting $u = v = 1 \neq 0$, $r'_{n,k}(X) = [n]_X [k]_X$, $s'_k(X) = [k]_X$, $t'_n(X) = [n]_X$, $u'_m(X) = 1$, $v'_m(X) = 1$, and $w'_m(X) = -([m]_X + 2)$ satisfies $u'_1(X) = 1$, $v'_1(X) = 1$, has strictly nonzero polynomials at all positive indices $m, n, k \ge 1$, and satisfies the first-kind quadratic zero identity identically, whereas $u'_2(X) = 1 \neq [2]_X = 1 + X$.
2. **Complete unconditional equivalence (`Papers.arxiv_1911_06449.isFirstKindQuadraticZeroIdentity_iff_unconditional`)**: Characterizes all first-kind quadratic zero identities over any field $K$ under $u \neq 0$, $v \neq 0$, $U(1) = u$, and $V(1) = v$ via the two decoupled disjunctions $(\forall k \ge 1,\; r_1(k) = r_1(1)[k]_X) \vee (\forall m \ge 1,\; U(m) = u[m]_X)$ and $(\forall n \ge 1,\; r_2(n) = r_1(1)[n]_X) \vee (\forall m \ge 1,\; V(m) = v[m]_X)$ together with $W(m) = -(r_1(1)[m]_X + U(m) s + V(m) t)$.
3. **Sharp non-degenerate six-equation equivalence (`Papers.arxiv_1911_06449.isFirstKindQuadraticZeroIdentity_iff_param`) and joint witness (`Papers.arxiv_1911_06449.exists_nondegenerate_quadZeroIdentity_real`)**: Recovers the six-equation equivalence verbatim under the sharp non-degeneracy conditions $\exists k \ge 1,\; S(k) \neq S(1)[k]_X$ and $\exists n \ge 1,\; T(n) \neq T(1)[n]_X$, with joint satisfiability verified on $\mathbb{R}[X]$.

## Source & Attribution

- **Title**: Quadratic addition rules for three $q$-integers
- **Author**: Mongkhon Tuntapthai (Department of Mathematics, Faculty of Science, Khon Kaen University)
- **Copyright**: Copyright © 2019 Mongkhon Tuntapthai (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/1911.06449>, formalized from version `arXiv:1911.06449v1` (submitted 2019-11-14)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/legalcode>), the original work is licensed "as-is" and "as-available", without warranties or representations of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_1911_06449/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the source preprint, translating its mathematical definitions, theorems, and proofs into machine-checked Lean 4 code (including a statement repair in Section 3 documented in `## Formalization Notes` and an unconditional algebraic proof in Section 4). No endorsement by, or affiliation with, the original author is implied.

## Mathematical Scope & Verification Status

All compiled sections (Sections 1–5) of `arXiv:1911.06449v1` are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` declarations and zero unproven conjecture hypotheses.

The formalization is built directly on Mathlib polynomials via the characteristic-free universal polynomial $q$-integers $[n]_X = \sum_{i = 0}^{n - 1} X^i \in R[X]$ (`Papers.arxiv_1911_06449.polyQInt R n`):

- **Unconditional generality in Sections 1, 2, 4, and 5**: All two-variable and mixed three-variable addition operations, both Theorem 1 and Theorem 2 of Section 2, and the two-variable functional equation solutions of Sections 1 and 5 hold over arbitrary commutative rings `[CommRing R]`. In Section 4, while the preprint's proof of Theorem 4 restricts attention to candidate solutions of the form $f_n(q) = h(q)[n]_q$, our Lean proof (`Papers.arxiv_1911_06449.isMixedQuadraticFuncEq_iff_eq_zero_or_polyQInt`) establishes the full Theorem 4 statement unconditionally for arbitrary polynomial sequences $f : \mathbb{N} \to R[X]$ over any integral domain $R$.
- **Section 3 zero-identity analysis**: In Theorem 3 (Section 3), the necessity ("only if") direction requires a non-degeneracy hypothesis when $s'_k(q) = s'_1(q)[k]_q$ or $t'_n(q) = t'_1(q)[n]_q$. We prove unconditional sufficiency (`Papers.arxiv_1911_06449.isFirstKindQuadraticZeroIdentity_of_param`), the complete unconditional equivalence capturing the degenerate branches (`Papers.arxiv_1911_06449.isFirstKindQuadraticZeroIdentity_iff_unconditional`), the sharp non-degenerate six-equation equivalence (`Papers.arxiv_1911_06449.isFirstKindQuadraticZeroIdentity_iff_param`), and an explicit everywhere-nonzero counterexample in $\mathbb{R}[X]$ (`Papers.arxiv_1911_06449.exists_counterexample_quadZeroIdentity_real`); see `## Formalization Notes`.

## Section-to-Module Mapping

| Paper section (`arXiv:1911.06449v1`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1 (Introduction) & Section 5 (Two-variable functional equations: linear functional eq., quadratic functional eq. I, quadratic functional eq. II) | `Papers/arxiv_1911_06449/AdditionRules.lean` | `Papers.arxiv_1911_06449.qInt`, `Papers.arxiv_1911_06449.polyQInt`, `Papers.arxiv_1911_06449.linAddOp`, `Papers.arxiv_1911_06449.quadAddOp₁`, `Papers.arxiv_1911_06449.quadAddOp₂`, `Papers.arxiv_1911_06449.mixedQuadAddOp`, `Papers.arxiv_1911_06449.isLinearQFuncEq_iff_eq_polyQInt_mul`, `Papers.arxiv_1911_06449.isQuadraticQFuncEq₁_iff_eq_mul_qInt`, `Papers.arxiv_1911_06449.isQuadraticQFuncEq₂_iff_one_sub_X_mul`, `Papers.arxiv_1911_06449.isQuadraticQFuncEq₂_iff_eq_mul_sum` |
| Section 2 (Quadratic addition rules: Theorem 1 & Theorem 2) | `Papers/arxiv_1911_06449/AdditionRules.lean` | `Papers.arxiv_1911_06449.quadAddRule`, `Papers.arxiv_1911_06449.IsFirstKindQuadraticAddRule`, `Papers.arxiv_1911_06449.isFirstKindQuadraticAddRule_iff_eq`, `Papers.arxiv_1911_06449.isFirstKindQuadraticAddRule_const_iff`, `Papers.arxiv_1911_06449.not_isFirstKindQuadraticAddRule_of_exists_degree_gt_two` |
| Section 3 (Zero identity: Theorem 3, counterexample & sharp characterizations) | `Papers/arxiv_1911_06449/ZeroIdentity.lean` | `Papers.arxiv_1911_06449.quadZeroRule`, `Papers.arxiv_1911_06449.IsFirstKindQuadraticZeroIdentity`, `Papers.arxiv_1911_06449.isFirstKindQuadraticZeroIdentity_of_param`, `Papers.arxiv_1911_06449.isFirstKindQuadraticZeroIdentity_iff_unconditional`, `Papers.arxiv_1911_06449.isFirstKindQuadraticZeroIdentity_iff_param`, `Papers.arxiv_1911_06449.exists_counterexample_quadZeroIdentity_real`, `Papers.arxiv_1911_06449.exists_nondegenerate_quadZeroIdentity_real` |
| Section 4 (Polynomial functional equations, Eq. (8): Theorem 4) | `Papers/arxiv_1911_06449/FunctionalEquation.lean` | `Papers.arxiv_1911_06449.IsMixedQuadraticFuncEq`, `Papers.arxiv_1911_06449.isMixedQuadraticFuncEq_zero`, `Papers.arxiv_1911_06449.isMixedQuadraticFuncEq_polyQInt`, `Papers.arxiv_1911_06449.isMixedQuadraticFuncEq_mul_polyQInt_iff`, `Papers.arxiv_1911_06449.isMixedQuadraticFuncEq_iff_eq_zero_or_polyQInt` |
