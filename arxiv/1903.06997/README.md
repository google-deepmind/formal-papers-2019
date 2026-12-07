# Extensions of Abelian Automata Groups (`arXiv:1903.06997`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Chris Grossack, *Extensions of Abelian Automata Groups*
(manuscript title: *Fractional Elements in Abelian Automata Groups*, `arXiv:1903.06997`).

All sound definitions, background characterizations, **Theorem 1** (`main.tex:476-478`), **Theorem 2**
(`main.tex:679-684`), the universal limiting group $\widetilde{\mathcal{G}}$ (`main.tex:848-880`),
the backward path polynomials and Strongly Connected Component Conjecture (`main.tex:905-939`), and
all worked examples (Figures 1–2, $\mathcal{A}_2^3$, and its 7-state principal machine
$\mathfrak{A}(\mathbf{A})$) are formalized and proved unconditionally under standard Lean axioms.
**Theorem 3** (`main.tex:760-763`) is false as stated; we formalize an unconditional disproof via a
10-state finite, strongly connected, minimal abelian counterexample together with exact replacement
characterizations (unit criterion, divisibility criterion, and single-odd-cycle criterion), and
omit prose claims that depend unconditionally on the refuted statement of Theorem 3.

## Source & Attribution

- **Title**: *Extensions of Abelian Automata Groups*
- **Author(s)**: Chris Grossack
- **Copyright**: Copyright © 2019 Chris Grossack (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1903.06997 (`arXiv:1903.06997v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Layout

| Module | Contents | Source (`main.tex`) |
| --- | --- | --- |
| `MealyAutomata.lean` | `TreeAut`, `MealyAutomaton` (`Cslib.Automata.Transducer`), `MealyHom`, Sutner's theorems, residual addition/negation rules | `main.tex:117-370`, `500-518` |
| `HalfIntCompanion.lean` | `HalfIntCompanion`, `toMatrix`, `invMatrix`, `chi`, `invCharPoly`, `QuotRing` (`AdjoinRoot`), `vecEquivQuot`, `halfMul`, `qmul` | `main.tex:371-398`, `645-655` |
| `CompleteAutomaton.lean` | `completeAutomaton` ($\mathfrak{C}(\mathbf{A}, \bar{e})$), `completeEval` (homomorphism & injectivity), `AutomatonLocatedAt`, `AutomatonAnchoredAt` | `main.tex:393-440`, `674-677` |
| `FractionalExtensions.lean` | `oddSubmonoid`, `fracExtQ`, `fracExt` ($p^{-1} \cdot \mathcal{G}$), `phiMealyHom`, **Theorem 2** | `main.tex:641-749` |
| `PrincipalAutomaton.lean` | `delta`, `gamma`, `principalAutomaton` ($\mathfrak{A}(\mathbf{A})$), subgroup rigidity, Sutner's reachability theorem, **Theorem 1** | `main.tex:448-535`, `642` |
| `LimitingObject.lean` | `LimitingGroup` ($\widetilde{\mathcal{G}}$ via `Localization` & `AddCommGroup.DirectLimit`), unique residuation, `pathPoly`, `StronglyConnectedComponentConjecture` | `main.tex:848-939` |
| `Characterization.lean` | 10-state counterexample & universal disproof of **Theorem 3**, exact unit/divisibility/single-odd-cycle characterizations | `main.tex:750-808` |
| `Examples.lean` | Fig. 1 lamplighter automaton, Fig. 2 `f̲(0110) = 1100`, $\mathcal{A}_2^3$, cycle equation, and 7-state $\mathfrak{A}(\mathbf{A})$ | `main.tex:90-290`, `536-640`, `809-847` |

## Main Results

- **Sutner's abelian automaton criteria** (`main.tex:305-370`, `500-518`):
  `Papers.arxiv_1903_06997.MealyAutomaton.isAbelian_iff_sutner`,
  `Papers.arxiv_1903_06997.MealyAutomaton.isBoolean_iff_gamma_eq_one`,
  `Papers.arxiv_1903_06997.MealyAutomaton.isOdd_iff_res_ne`, and the four residual arithmetic
  identities `Papers.arxiv_1903_06997.MealyAutomaton.abelian_res_mul_zero`,
  `Papers.arxiv_1903_06997.MealyAutomaton.abelian_res_mul_one`,
  `Papers.arxiv_1903_06997.MealyAutomaton.abelian_res_inv_zero`,
  `Papers.arxiv_1903_06997.MealyAutomaton.abelian_res_inv_one`.
- **Complete automaton faithfulness** (`main.tex:393-427`):
  `Papers.arxiv_1903_06997.completeEval_add`,
  `Papers.arxiv_1903_06997.completeEval_injective`,
  `Papers.arxiv_1903_06997.completeAutomaton_isAbelian`.
- **Theorem 1** (`main.tex:476-478`, `642`):
  `Papers.arxiv_1903_06997.theorem_one` and
  `Papers.arxiv_1903_06997.theorem_one_of_associated` prove $\mathcal{G}(\mathfrak{A}) \le \mathcal{G}(\mathcal{A})$ unconditionally via subgroup rigidity (`resClosed_addSubgroup_invMatrix_and_e` and `resClosed_e1_eq_top`), together with `delta_located_at_e`, `principalAutomaton_group_eq_complete_e1`, `gamma_resClosure_group_eq_principal`, and `sutner_resClosure_group_eq_of_reachable`.
- **Theorem 2** (`main.tex:679-684`):
  `Papers.arxiv_1903_06997.theorem_two` and
  `Papers.arxiv_1903_06997.fracExt_embedding_from_base` establish the canonical injective
  $\mathbb{Z}[x]$-linear Mealy embedding $\varphi_r : p^{-1} \cdot \mathcal{G} \hookrightarrow q^{-1} \cdot \mathcal{G}$ whenever $r p = q$ in $\mathbb{Z}[x]/(\chi^*)$, showing that $\varphi_r$ is an isomorphism when $r$ is a unit and a proper subgroup inclusion otherwise.
- **Limiting object $\widetilde{\mathcal{G}}$** (`main.tex:848-880`):
  `Papers.arxiv_1903_06997.LimitingGroup`,
  `Papers.arxiv_1903_06997.limitingRes_unique`,
  `Papers.arxiv_1903_06997.limitingEval_injective`,
  `Papers.arxiv_1903_06997.limiting_unique_position`,
  `Papers.arxiv_1903_06997.limiting_universal_property`, and
  `Papers.arxiv_1903_06997.directLimitEquivLimiting`.
- **Backward path polynomials & SCC Conjecture** (`main.tex:635-638`, `905-939`):
  `Papers.arxiv_1903_06997.pathPoly_reaches_e1`,
  `Papers.arxiv_1903_06997.neg_delta_reaches_delta_of_pathPoly_eq_neg_one`,
  `Papers.arxiv_1903_06997.StronglyConnectedComponentConjecture` (open conjecture recorded as a `Prop`),
  `Papers.arxiv_1903_06997.sausage_not_neg_e1_reachable`, and
  `Papers.arxiv_1903_06997.plus_half_pathPoly_eq_neg_one`.
- **Sound Section 3 characterizations** (`main.tex:750-808`):
  `Papers.arxiv_1903_06997.locatedAt_e1_iff_exists_unit`,
  `Papers.arxiv_1903_06997.embeds_in_fracExt_iff_dvd`, and
  `Papers.arxiv_1903_06997.anchoredAt_e1_of_single_odd_cycle`.
- **Worked examples** (`main.tex:90-290`, `536-640`, `809-847`):
  `Papers.arxiv_1903_06997.lamplighterAutomaton_not_isAbelian`,
  `Papers.arxiv_1903_06997.a32_evalWord_0110`,
  `Papers.arxiv_1903_06997.a32_cycle_eq`,
  `Papers.arxiv_1903_06997.a32_located_at_e1`,
  `Papers.arxiv_1903_06997.a32_f_sub_f1_eq_delta`, and
  `Papers.arxiv_1903_06997.companionA32_principalStates_eq`.

## Formalization Notes

1. **Theorem 3 (`main.tex:760-763`, `main.tex:786-792`, `arXiv:1903.06997`)**:
   In the proof of Theorem 3, a cycle through an odd state $f$ yields an equation
   $p_1(\mathbf{A}) \bar{v}_f = p_2(\mathbf{A}) \bar{e}$ (`main.tex:779`), and `main.tex:786` solves
   for $\bar{e} = p_2(\mathbf{A})^{-1} p_1(\mathbf{A}) \bar{v}_f$ and sets $\bar{v}_f = \bar{e}_1$.
   When the cycle visits more than one odd state, $p_2(\mathbf{A})$ need not be unimodular over
   $\mathbb{Z}$, so $p_2(\mathbf{A})^{-1} p_1(\mathbf{A}) \bar{e}_1$ can have rational non-integral
   coordinates and fail to define an element of $\mathbb{Z}^m$ or a polynomial
   $p_{\bar{e}} \in \mathbb{Z}[x]$. Concretely, `Papers.arxiv_1903_06997.counterexampleAutomaton`
   is the 10-state strongly connected, minimal, finite, invertible abelian automaton
   $\mathcal{A}_{3, 31} \subseteq \mathfrak{C}((1/2), 31)$ on states
   $\{3, -14, -7, -19, -25, -28, 17, 24, 12, 6\}$ generating $\mathcal{G}(\mathfrak{C}((1/2), 31)) \cong \mathbb{Z}$
   (since $6 \cdot 3 - 17 = 1$). Because $31$ is prime and none of the 10 states divides $31$,
   `Papers.arxiv_1903_06997.theorem_three_counterexample`,
   `Papers.arxiv_1903_06997.theorem_three_counterexample_located`, and
   `Papers.arxiv_1903_06997.theorem_three_counterexample_universal` (with joint standing-hypothesis
   witness `Papers.arxiv_1903_06997.counterexample_nonvacuous`) prove that this automaton
   cannot be anchored or located at $\bar{e}_1$ in $\mathfrak{C}(\mathbf{A}', \bar{e}')$ for any
   dimension $m' \ge 1$, any half-integral companion matrix $\mathbf{A}'$, and any odd vector
   $\bar{e}'$.
   The sharp iff criterion (`locatedAt_e1_iff_exists_unit`) shows that location at $\bar{e}_1$ is
   possible precisely when the automaton contains a unit of $\mathbb{Z}[x]/(\chi^*)$, and
   `anchoredAt_e1_of_single_odd_cycle` recovers the integral cycle construction whenever a cycle
   visits only one odd state (as in $\mathcal{A}_2^3$, `main.tex:838-846`).

   Downstream results not formalized (depend on Theorem 3): the unconditional prose reduction
   in `main.tex:795-808` asserting that *every* nontrivial abelian automaton $\mathcal{A}$ can first
   be located at $\bar{e}_1 \in p^{-1} \cdot \mathcal{G}$ and thereby classified by divisibility
   $p \mid q$ in `main.tex:804-807`. (The conditional version for automata that *are* located at
   $\bar{e}_1 \in p^{-1} \cdot \mathcal{G}$ is valid and formalized as
   `Papers.arxiv_1903_06997.embeds_in_fracExt_iff_dvd`, and the exact criterion for when location at
   $\bar{e}_1$ is possible is formalized as
   `Papers.arxiv_1903_06997.locatedAt_e1_iff_exists_unit`.)

2. **Sign of the sausage-automaton polynomial (`main.tex:637` vs. `main.tex:910, 937`, `arXiv:1903.06997`)**:
   Section 1.4 (`main.tex:637`) states that the excluded sausage-automaton family in the Strongly
   Connected Component Conjecture has characteristic polynomial $x^m - \frac{1}{2}$, whereas
   Section 4 (`main.tex:910, 937`) writes $x^n + \frac{1}{2}$. For $\chi(x) = x^m - \frac{1}{2}$
   (`g = (-1, 0, …, 0)`), `Papers.arxiv_1903_06997.sausage_not_neg_e1_reachable` proves that
   $-\delta$ is never reachable from $\delta$ and no backward path polynomial satisfies
   $P_w \equiv -1 \pmod{\chi^*}$. Conversely, for $\chi(x) = x^m + \frac{1}{2}$
   (`g = (1, 0, …, 0)`), `Papers.arxiv_1903_06997.plus_half_pathPoly_eq_neg_one` proves that the
   backward path polynomial $P_{0^{m-1}1}(x) = x^m + 1 \equiv -1 \pmod{x^m + 2}$ witnesses a path
   from $-\delta$ to $\delta$. Accordingly,
   `Papers.arxiv_1903_06997.StronglyConnectedComponentConjecture` excludes $x^m - \frac{1}{2}$ as
   in `main.tex:637`.

## Axioms

Every theorem in `Papers.arxiv_1903_06997` is verified unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no `native_decide`, and no custom
or external axioms. The open Strongly Connected Component Conjecture is defined as a `Prop`
(`Papers.arxiv_1903_06997.StronglyConnectedComponentConjecture`) rather than assumed as an axiom.
