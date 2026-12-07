# Random Minibatch Subgradient Algorithms for Convex Problems with Functional Constraints

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Angelia Nedich and Ion Necoara's paper on parallel and sequential random minibatch subgradient algorithms for strongly convex optimization with functional constraints (`arXiv:1903.02117v2`).

## Formalization Notes

All references below are to the LaTeX source `random-projection_rate_final.tex` (`arXiv:1903.02117v2`, lines 1–1103 before `\end{document}`).

### Substantive Statement Discrepancies

#### 1. Missing Infeasibility Hypothesis in Lemma 1 (lines 253–276)

- **Source statement**: Lemma 1 (line 255) states: *"Let Assumption 1(c) and Assumption 2 hold. Then, we have: $c M_g^2 \ge 1$."* Its proof (line 260) begins by choosing a point $y \in Y$ such that $y \notin X$.
- **Note**: When $Y \subseteq X$ (so $Y \setminus X = \emptyset$), no such point $y \in Y \setminus X$ exists, and Assumption 2 holds for every $c > 0$ because both $\mathrm{dist}^2(y, X)$ and $(g^+_{\omega_k^i}(y))^2$ vanish identically on $Y$. Thus $c M_g^2 \ge 1$ does not follow without assuming $(Y \setminus X).\mathrm{Nonempty}$ (together with $N \ge 1$ so the index $i \in \{1, \dots, N\}$ in Assumption 2 is nonempty, and Assumption 1(a) so $\Pi_X[y]$ is defined).
- **Counterexample (`lemma_c_without_nonempty_diff_counterexample` in [`Witnesses.lean`](Papers/arxiv_1903_02117/Witnesses.lean))**: On `EuclideanSpace ℝ (Fin 1)` with $Y = X = \{0\}$, $f(x) = \|x\|^2$, $g \equiv 0$, $N = 1$, $c = 1$, and $M_g = 1/2$ ($\mu = 1$, $M_f = 1$), both `IsProblemAssumption` and `HasCondRegularity` hold while $c M_g^2 = 1/4 < 1$.
- **Formalization**: `lema_c` in [`ParallelConv.lean`](Papers/arxiv_1903_02117/ParallelConv.lean) is decoupled from the objective $f$ and assumes closed convex $Y$, nonempty $X$, convex $g_\omega$ with $M_g$-bounded subgradients on $Y$, `HasCondRegularity P ℱ Y g N ω c`, `hN : 0 < N`, and `hne : (Y \ feasibleSet Y g).Nonempty`, proving `1 ≤ c * Mg ^ 2`.

#### 2. Stepsize Bound at $k = 1$ (Eqs. (20)–(21) and (33), lines 559–579 and 837–849)

- **Source statement**: With $\alpha_k = \frac{2}{\mu}\gamma_k$ and $\gamma_k = \frac{2}{k+1}$ (lines 560, 568), lines 570–572 and 843 state that $\gamma_k \le \frac{2}{3}$ and $1 - \gamma_k \ge \frac{1}{3}$ for all $k \ge 1$, and invoke Theorem 1 / $1 - \frac{\alpha_k \mu}{2} > 0$ and the factor $(2 - 2\gamma_k)^{-1}$ in Eq. (20) (lines 562–566) and line 841 to deduce Eq. (21) (lines 574–579) and Eq. (33) (lines 844–849) for all $k \ge 1$.
- **Note**: At $k = 1$, $\gamma_1 = \frac{2}{1+1} = 1$, so $1 - \gamma_1 = 0$, $1 - \frac{\alpha_1 \mu}{2} = 0$, and $2 - 2\gamma_1 = 0$. Consequently, the claim $1 - \gamma_k \ge 1/3$ fails at $k = 1$, the denominator $2 - 2\gamma_k$ in Eq. (20) vanishes at $k = 1$, and the resulting $k = 1$ inequality in Eqs. (21) and (33)—namely
  $$\|v_2 - x^*\|^2 + \frac{2}{\mu}\bigl(f(\Pi_X[x_1]) - f^*\bigr) + \frac{b}{6}\,\mathrm{dist}^2(x_1, X) \le \frac{4}{\mu^2}\left(1 + \frac{6}{b}\right) M_f^2$$
  (since $(1 - \gamma_1)\|v_1 - x^*\|^2 = 0$)—does not hold in general.
- **Counterexample (`stepsize_k1_gamma_counterexample` in [`Witnesses.lean`](Papers/arxiv_1903_02117/Witnesses.lean))**: On `EuclideanSpace ℝ (Fin 1)` with $Y = [-1, 1]$, genuinely $1$-strongly convex $f(x) = \frac{1}{2}\|x\|^2$, active linear constraint $g(x) = 1 - x_0$ ($X = X^* = \{e_1\}$, $f^* = 1/2$), $\mu = M_f = M_g = L = 1$, $c = 1 + 10^{-8}$, $\beta = 0.99$, $N = 1$, $\alpha_k = 4/(k+1)$, and $x_0 = e_1$, all hypotheses of `IsProblemAssumption`, `HasCondRegularity`, `HasSeqCondRegularity`, `IsParallelTraj`, and `IsSequentialTraj` hold with $1 - \alpha_1 \mu / 2 = 0$, while $v_1 = -e_1$, $x_1 = 0.98 e_1$, and $v_2 = -0.98 e_1$ yield a left-hand side of $\approx 4.5869 > 4.0024 \approx \frac{4}{\mu^2}(1 + \frac{6}{b})M_f^2$.
- **Formalization**: `weighted_avg_recurrence_from_two`, `parallel_weighted_recurrence`, `theorem_mainparalg` ([`ParallelConv.lean`](Papers/arxiv_1903_02117/ParallelConv.lean)), and `seq_weighted_recurrence`, `theorem_seq` ([`Sequential.lean`](Papers/arxiv_1903_02117/Sequential.lean)) telescope the $k \ge 2$ steps (where $\gamma_k \le 2/3$ and $1 - \gamma_k \ge 1/3$ hold) and combine them with a direct $k = 1$ estimate ($\le \frac{38}{3}\frac{M_f^2}{\mu^2}$ derived from `lem_viter` and contraction of $x_1$), proving Theorems 2 and 3 unconditionally for all $t \ge 1$.

#### 3. Sequential Substep Conditional Regularity vs Assumption 2 (lines 238, 783–799, 875–878)

- **Source statement**: Line 238 remarks that Assumption 2 (conditioning on $\mathscr{F}_{k-1}$) does not require conditional independence of $\omega_k^1, \dots, \omega_k^N$ given $\mathscr{F}_{k-1}$. Section 3 (lines 783–799) then uses Assumption 2 while conditioning on $(\mathscr{F}_{k-1}, z_k^{i-1})$ to deduce the $N$-substep geometric contraction $\mathsf{E}[\mathrm{dist}^2(x_k, X) \mid \mathscr{F}_{k-1}] \le (1 - q)^N \mathrm{dist}^2(v_k, X)$ at line 798 and Theorem 3 (lines 875–878).
- **Note**: Conditioning on $(\mathscr{F}_{k-1}, z_k^{i-1})$ requires conditional regularity relative to substep $\sigma$-algebras $\mathcal{G}_k^i$ containing both $\mathscr{F}_{k-1}$ and $z_k^{i-1}$; $\mathscr{F}_{k-1}$-conditional regularity (`HasCondRegularity`) alone does not prevent later draws $\omega_k^i$ from correlating with $z_k^{i-1}$ and breaking the $(1 - q)^N$ contraction.
- **Counterexample (`sequential_without_substep_regularity_counterexample` in [`Witnesses.lean`](Papers/arxiv_1903_02117/Witnesses.lean))**: On `EuclideanSpace ℝ (Fin 1)` with $Y = [-1, 1]$, $f(x) = \frac{1}{2}\|x\|^2$, $g_0(x) = x_0$, $g_1(x) = -x_0$ ($X = \{0\}$, $M_g = 1$), $N = 2$, $\beta = 1$, and outer-i.i.d. uniform draws repeated identically within each cycle ($\omega_k^0 = \omega_k^1$), `HasCondRegularity` holds with $c = 2$ ($q = 1/2$). From $v_1 = e_1$, both substeps observe the same constraint, giving $\mathsf{E}[\mathrm{dist}^2(x_1, X)] = 1/2 > 1/4 = (1 - q)^2 \mathrm{dist}^2(v_1, X)$.
- **Formalization**: [`Sequential.lean`](Papers/arxiv_1903_02117/Sequential.lean) formalizes substep conditional regularity as `HasSeqCondRegularity` over substep $\sigma$-algebras $\mathcal{G}_k^i$ with $\mathcal{F}_{k-1} \le \mathcal{G}_k^i \le m_0$, proves `hasSeqCondRegularity_of_indep` deriving `HasSeqCondRegularity` from `HasCondRegularity` when each draw $\omega_k^i$ is independent of $\mathcal{G}_k^i$, and establishes `seq_condExp_substep_le`, `condExp_infDist_xk_le_pow_mul`, `seq_condExp_recurrence`, and `theorem_seq` under `HasSeqCondRegularity`.

### Minor Notation and Typographical Notes

- **Conditional expectation delimiters**: Lines 513, 542, 551, and 575 omit `\mid` inside `\EXP{ \|v_{k+1} - x^*\|^2\F_{k-1}}`.
- **Linear constraint example (Section 2.3, lines 685–700)**: Line 690 writes $a_\omega v_k$ for $a_\omega^T v_k$; implicitly $J_k = \{\omega_k^1, \dots, \omega_k^N\}$ consists of distinct indices (formalized as `Function.Injective ωk` in `eq_LNlin`), and $L_N > 0$ in $\beta \in (0, 2/L_N)$ holds when $A_{J_k}$ has rank at least $2$.
- **Sequential subgradient condition (line 735)**: Line 735 writes $g^+_{\omega_k^i}(v_k) > 0$ where $g^+_{\omega_k^i}(z_k^{i-1}) > 0$ is intended for $d_k^i \in \partial g^+_{\omega_k^i}(z_k^{i-1})$ (as formalized in `IsSequentialFeasStep`).
- **Missing parentheses, squares, and conditioning (lines 785–817)**: Lines 785, 789, 790, 806, 809, and 817 omit the opening parenthesis in `g_{\omega_k^i}^+(z_k^{i-1}))^2`; lines 786 and 791 omit the exponent `^2` on `\dist(z_k^{i-1}, X)`; line 790 omits `\mid \F_{k-1}` in the iterated expectation; line 883 writes $b_N$ for $b_N^s$ in prose (while Eq. (33) and Theorem 3 use $b_N^s$, with $N \ge 1$ ensuring $b_N^s > 0$).
- **Author name transliteration**: The LaTeX source (line 84) writes *Angelia Nedić*, whereas the published metadata writes *Angelia Nedich*.

## Source & Attribution

- **Title**: *Random minibatch subgradient algorithms for convex problems with functional constraints*
- **Author(s)**: Angelia Nedich, Ion Necoara
- **Copyright**: Copyright © 2019 Angelia Nedich, Ion Necoara (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1903.02117 (`arXiv:1903.02117v2`); DOI: https://doi.org/10.1007/s00245-019-09609-7; Applied Mathematics and Optimization, 2019
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Exact source covered**: `random-projection_rate_final.tex` (`arXiv:1903.02117v2`, lines 1–1103 before `\end{document}`), covering Sections 1–3 (problem formulation, Assumptions 1–2, Lemmas 1–7, Theorems 1–3, Remark 3 ideal case, and the Section 2.3 linear-constraint example). Section 4 (`Extensions`, lines 894–990) is an informal outlook on future extensions and is excluded.
- **Verification**: All theorems and witnesses compile with zero `sorry`s and use strictly standard Lean axioms.
- **Repaired source-statement discrepancies** (documented with compiling counterexamples in `## Formalization Notes` and [`Witnesses.lean`](Papers/arxiv_1903_02117/Witnesses.lean)):
  1. **Lemma 1 (`lema_c`)**: Assumes `hN : 0 < N` and `hne : (Y \ feasibleSet Y g).Nonempty`, which are omitted in the printed statement of Lemma 1 when $Y \subseteq X$, and is stated without assuming any objective function $f$.
  2. **Diminishing stepsize at $k = 1$ (`theorem_mainparalg`, `theorem_seq`)**: With $\gamma_k = 2/(k+1)$ and $\alpha_k = 4/(\mu(k+1))$, the paper's claim $1 - \gamma_k \ge 1/3$ fails at $k = 1$ ($\gamma_1 = 1$, $1 - \gamma_1 = 0$, causing division by zero in $2 - 2\gamma_1$). The formalization proves the weighted-average recurrences (`parallel_weighted_recurrence`, `seq_weighted_recurrence`) and $\mathcal{O}(1/t)$ rates (`theorem_mainparalg`, `theorem_seq`) unconditionally for all $t \ge 1$ by combining a direct $k = 1$ estimate with telescoping for $k \ge 2$.
  3. **Sequential substep regularity (`theorem_seq`, `HasSeqCondRegularity`)**: The sequential contraction proof conditions on substep history $(\mathcal{F}_{k-1}, z_k^{i-1})$ rather than $\mathcal{F}_{k-1}$ alone, which does not follow from Assumption 2 (`HasCondRegularity`) when minibatch draws are dependent. `Sequential.lean` makes this hypothesis explicit as `HasSeqCondRegularity` relative to substep $\sigma$-algebras $\mathcal{G}_k^i$ ($\mathcal{F}_{k-1} \le \mathcal{G}_k^i \le m_0$), and proves `hasSeqCondRegularity_of_indep` showing that `HasSeqCondRegularity` follows from `HasCondRegularity` whenever each draw $\omega_k^i$ is independent of $\mathcal{G}_k^i$.

## Module Map

| Source section / result | Lean module | Key declarations |
|:--- |:--- |:--- |
| §1.1 Problem formulation, Assumptions 1–2, projection & averaging lemmas, Lemmas 2–3 | [`Problem.lean`](Papers/arxiv_1903_02117/Problem.lean) | `feasibleSet`, `optVal`, `optSet`, `IsProblemAssumption`, `HasCondRegularity`, `convexOn_univ_isSubdifferentiableOn`, `isCompact_Y_of_isProblemAssumption`, `IsProblemAssumption.nonempty_optSet`, `quadratic_growth_on_feasibleSet`, `norm_metricProj_sub_sq_le`, `norm_avg_sub_sq_eq`, `lem_viter`, `lemma_basiter` |
| §2 Parallel update, Lemmas 4–6, and §2.3 Linear constraints example | [`ParallelDet.lean`](Papers/arxiv_1903_02117/ParallelDet.lean) | `IsParallelFeasStep`, `IsParallelTraj`, `minibatchTotalVar`, `stepOverlapCoeff`, `lem_xiter`, `lem_xiter1`, `lem_mainiter`, `linearConstraint`, `gramMatrix`, `maxEigGram`, `eq_LNlin` |
| §2.1–2.2 Lemma 1, Theorem 1, weighted averaging, and Theorem 2 | [`ParallelConv.lean`](Papers/arxiv_1903_02117/ParallelConv.lean) | `condExp_posPart_sq_iterate_ge`, `lema_c`, `thm_exp_basic`, `weightedAvgX`, `weightedAvgW`, `weighted_avg_recurrence_from_two`, `parallel_weighted_recurrence`, `theorem_mainparalg_explicit`, `theorem_mainparalg` |
| §2.2 Remark 3 (`q_N ≥ 1` ideal case) | [`IdealCase.lean`](Papers/arxiv_1903_02117/IdealCase.lean) | `rem_idealcase_feas_ae`, `rem_idealcase_explicit`, `rem_idealcase` |
| §3 Sequential update, substep regularity, Lemma 7, and Theorem 3 | [`Sequential.lean`](Papers/arxiv_1903_02117/Sequential.lean) | `IsSequentialFeasStep`, `HasSeqCondRegularity`, `hasSeqCondRegularity_of_indep`, `IsSequentialTraj`, `lem_xiter_sequential`, `seq_condExp_substep_le`, `condExp_infDist_xk_le_pow_mul`, `seq_condExp_recurrence`, `seq_weighted_recurrence`, `theorem_seq_explicit`, `theorem_seq` |
| Non-degenerate 2D witnesses and formalization-note counterexamples | [`Witnesses.lean`](Papers/arxiv_1903_02117/Witnesses.lean) | `witnessY2`, `witnessF2`, `witnessG2`, `witness2_isProblemAssumption`, `exists_nontrivial_parallel_witness`, `exists_nontrivial_sequential_witness`, `lemma_c_without_nonempty_diff_counterexample`, `stepsize_k1_gamma_counterexample`, `sequential_without_substep_regularity_counterexample` |
| Active-constraint (`min_X f > min_Y f`) and Remark 3 ideal-case witnesses | [`ActiveWitnesses.lean`](Papers/arxiv_1903_02117/ActiveWitnesses.lean) | `activeY2`, `activeG2`, `activeOpt2`, `active2_isProblemAssumption`, `active2_strictly_active`, `exists_active_constraint_parallel_witness`, `exists_active_constraint_sequential_witness`, `exists_idealcase_witness` |

## Non-Vacuity & Benchmark Witnesses

- [`Witnesses.lean`](Papers/arxiv_1903_02117/Witnesses.lean) constructs concrete 2D problems on `EuclideanSpace ℝ (Fin 2)` with `witnessY2 = closedBall 0 1`, `witnessF2 x = (1 / 2) * ‖x‖ ^ 2`, and coordinate linear constraints `witnessG2 a x = x a` ($\mu = M_f = M_g = 1$):
  - `exists_nontrivial_parallel_witness` uses without-replacement minibatch draws ($N = 2$, $L_N = 1/2 < 1$, $c = 3$, $c M_g^2 L_N = 3/2 > 1$) and applies `theorem_mainparalg`.
  - `exists_nontrivial_sequential_witness` uses i.i.d. uniform draws ($N = 2$, $c = 2$, $c M_g^2 = 2 > 1$), derives `HasSeqCondRegularity` from `HasCondRegularity` via `hasSeqCondRegularity_of_indep`, and applies `theorem_seq`.
- [`ActiveWitnesses.lean`](Papers/arxiv_1903_02117/ActiveWitnesses.lean) constructs strictly active-constraint 2D witnesses on `activeY2 = [-1/2, 1/2]^2` with `witnessF2 x = (1 / 2) * ‖x‖ ^ 2` and `activeG2 a x = x a + 1 / 4`, where $0 \in Y$ achieves $f(0) = 0 < 1/16 = f^* = f(-1/4, -1/4)$:
  - `exists_active_constraint_parallel_witness` instantiates `theorem_mainparalg` ($N = 2$, $L = 1/2$, $c = 3$, $\beta = 1$) with strictly active functional constraints.
  - `exists_active_constraint_sequential_witness` instantiates `theorem_seq` ($N = 2$, $c = 2$, $\beta = 1$) with strictly active functional constraints.
  - `exists_idealcase_witness` instantiates Remark 3 (`rem_idealcase`) with extrapolated stepsize $\beta = 1/L = 2$ ($c = 2$, $L = 1/2$, $q_N = 1$), demonstrating exact one-step feasibility and $\mathcal{O}(1/t)$ expected suboptimality.
