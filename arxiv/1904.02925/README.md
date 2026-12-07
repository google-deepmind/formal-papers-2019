# Conservation Laws for a Mathematical Model of HIV Transmission

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Title:** Conservation laws for a mathematical model of HIV transmission
- **Authors:** Winter Sinkala, Andrew Otieno
- **Source:** [arXiv:1904.02925](https://arxiv.org/abs/1904.02925) (`arXiv:1904.02925v1`, `math.AP`, 5 April 2019)
- **Module Root:** `Papers.arxiv_1904_02925` (`namespace Papers.arxiv_1904_02925`)

## Scope

This formalization covers all mathematical definitions, derivations, symmetry calculations, and conservation theorems in Sections 1–4 of `arXiv:1904.02925v1` (Section 5 consists of concluding remarks with no formal mathematical statements). All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.

Three minor typographical misprints in displayed Equations (4.10), (4.19), and (4.22) of `arXiv:1904.02925v1` are corrected in the main formalization and accompanied by machine-checked counterexamples in `WitnessesAndErrata.lean`; see `## Formalization Notes`.

## Module Overview

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sections 2–3 (Equations (2.1)–(2.10), (3.1)–(3.14)) | [`IbragimovFormalism.lean`](Papers/arxiv_1904_02925/IbragimovFormalism.lean) | `FirstOrderODE`, `partialT`, `partialU`, `partialDU`, `totalDeriv`, `totalDeriv1`, `hasDerivAt_comp_totalDeriv`, `hasDerivAt_comp_totalDeriv1`, `PointGenerator`, `prolong1`, `prolongAction1`, `IsPointSymmetryOn`, `HasMultiplierMatrix`, `PointGenerator.lieBracket`, `formalLagrangian`, `adjointResidual`, `IsJointSolutionOn`, `IsFirstOrderJointSolutionOn`, `adjointResidual_of_explicit`, `AdjointGenerator`, `adjointProlong`, `ibragimov_variational_invariance`, `ibragimovConserved`, `ibragimov_hasDerivAt_conserved_zero_general`, `ibragimov_conserved_const_general`, `ibragimov_hasDerivAt_conserved_zero`, `ibragimov_conserved_const` |
| Sections 1 & 4 (Equations (1.1), (4.1), (4.3)) | [`HIVModel.lean`](Papers/arxiv_1904_02925/HIVModel.lean) | `HIVParameters`, `totalPop`, `infectionTerm`, `hivRhs`, `hivF1`, `hivF2`, `hivF3`, `hivODE`, `hivODE_isSolutionAt_iff`, `differentiableAt_hivRhs`, `hivLagrangian`, `hivAdjointRhs1`, `hivAdjointRhs2`, `hivAdjointRhs3`, `hivAdjointResidual_zero_eq`, `hivAdjointResidual_one_eq`, `hivAdjointResidual_two_eq` |
| Section 4 (Equations (4.9), (4.17)–(4.19), (4.22)) | [`HIVSymmetriesAndLaws.lean`](Papers/arxiv_1904_02925/HIVSymmetriesAndLaws.lean) | `genX1`, `genX2`, `genX3`, `lamX1`, `lamX2`, `lamX3`, `hivODE_hasMultiplierMatrix_genX1`, `hivODE_hasMultiplierMatrix_genX2`, `hivODE_hasMultiplierMatrix_genX3`, `genX1_isPointSymmetryOn`, `genX2_isPointSymmetryOn`, `genX3_isPointSymmetryOn`, `lieBracket_genX1_genX2`, `lieBracket_genX1_genX3`, `lieBracket_genX2_genX3`, `extGenY1`, `extGenY2`, `extGenY3`, `extGenY1_variational_invariance`, `extGenY2_variational_invariance`, `extGenY3_variational_invariance`, `conservedC1`, `conservedC2`, `conservedC3`, `hasDerivAt_conservedC1_zero`, `hasDerivAt_conservedC2_zero`, `hasDerivAt_conservedC3_zero`, `conservedC1_const`, `conservedC2_const`, `conservedC3_const` |
| Section 4 (Equations (4.10), (4.19), (4.22)) | [`WitnessesAndErrata.lean`](Papers/arxiv_1904_02925/WitnessesAndErrata.lean) | `witnessParams`, `witnessU`, `witnessDU`, `witnessDDU`, `witnessV`, `witnessDV`, `hasDerivAt_witnessDU`, `witness_isJointSolutionOn`, `witness_isFirstOrderJointSolutionOn`, `witness_conserved_values`, `paperPrintedC3_not_conserved`, `paperPrintedY3_not_variational_invariant`, `paperPrintedLagrangian_ne_hivLagrangian` |

## Formalization Notes

All citations below refer to the compiled LaTeX body (lines 1–472) of Winter Sinkala and Andrew Otieno, *"Conservation laws for a mathematical model of HIV transmission"*, `arXiv:1904.02925v1` (`main.tex`), using compiled section-scoped equation numbers under `\numberwithin{equation}{section}`.

### 1. Denominator in the Third Conservation Law (Equation (4.22), line 383)

- **Compiled source statement (`arXiv:1904.02925v1`, Section 4, Equation (4.22), line 383):**
  $$D_t\left\{ e^{-(\mu+\nu)t}\left[v^2 + \frac{v^3(u^1 + u^3)}{(u^1)^2}\right]\right\} = 0.$$
- **Discrepancy:** Applying Noether–Ibragimov's formula in Equation (3.14) (`ibragimovConserved`) to the third symmetry generator $X_3 = e^{-(\mu+\nu)t}\partial_{u^2} + \frac{u^1+u^3}{u^2} e^{-(\mu+\nu)t}\partial_{u^3}$ yields $\sum_{\alpha=1}^3 \eta_3^\alpha v^\alpha = e^{-(\mu+\nu)t}\left(v^2 + \frac{v^3(u^1 + u^3)}{u^2}\right)$. The printed denominator $(u^1)^2$ is a typographical misprint for $u^2$.
- **Machine-checked counterexample:** In [`WitnessesAndErrata.lean`](Papers/arxiv_1904_02925/WitnessesAndErrata.lean), `witness_isJointSolutionOn` and `witness_isFirstOrderJointSolutionOn` construct a global exponential joint primal–adjoint solution `(witnessU, witnessV)` for parameters $(\beta, c, \mu, \nu) = (4, 1, 2, 3)$ with strictly positive populations $u^1(t) = 2e^{-3t} > 0$, $u^2(t) = e^{-3t} > 0$, and $u^3(t) = e^{-3t} > 0$. Theorem `paperPrintedC3_not_conserved` proves that `paperPrintedC3` (with denominator $(u^1)^2$) has time derivative $\frac{27}{4} \ne 0$ at $t = 0$ along `(witnessU, witnessV)`.
- **Amended statement:** `conservedC3`, `conservedC3_eq_ibragimovConserved`, `hasDerivAt_conservedC3_zero`, and `conservedC3_const` in [`HIVSymmetriesAndLaws.lean`](Papers/arxiv_1904_02925/HIVSymmetriesAndLaws.lean) use the denominator $u^2$ (`u 1` in 0-based indexing).

### 2. Adjoint Prolongation Coefficient in $Y_3$ (Equation (4.19), line 364)

- **Compiled source statement (`arXiv:1904.02925v1`, Section 4, Equation (4.19), line 364):**
  $$Y_3 = e^{-(\mu+\nu)t}\left[\partial_{u^2} + \frac{u^1 + u^3}{u^2}\partial_{u^3} - c\left(\frac{1}{u^2}\partial_{v^1} - \frac{u^1 + u^3}{(u^2)^2}\partial_{v^2} + \frac{1}{u^2}\partial_{v^3}\right)\right].$$
- **Discrepancy:** From $X_3^{(1)}(F_1) = 0$, $X_3^{(1)}(F_2) = 0$, and $X_3^{(1)}(F_3) = e^{-(\mu+\nu)t}\left(\frac{1}{u^2}F_1 - \frac{u^1+u^3}{(u^2)^2}F_2 + \frac{1}{u^2}F_3\right)$, Ibragimov's adjoint prolongation formula $\eta_*^\beta = -[\sum_\alpha \lambda_\alpha^\beta v^\alpha + v^\beta D_t(\xi)]$ (Equation (3.12), see Note 4 on index placement) gives $\eta_*^1 = -e^{-(\mu+\nu)t}\frac{v^3}{u^2}$, $\eta_*^2 = e^{-(\mu+\nu)t}\frac{v^3(u^1+u^3)}{(u^2)^2}$, and $\eta_*^3 = -e^{-(\mu+\nu)t}\frac{v^3}{u^2}$. Equation (4.19) prints the parameter $c$ in place of the third adjoint variable $v^3$.
- **Machine-checked counterexample:** Theorem `paperPrintedY3_not_variational_invariant` in [`WitnessesAndErrata.lean`](Papers/arxiv_1904_02925/WitnessesAndErrata.lean) proves that `paperPrintedY3` fails off-shell variational invariance $Y^{(1)}(L) + L D_t(\xi) = 0$ at $(t, u, v, \dot{u}) = (0, (2, 1, 1), (3, -3, 2), (1, 0, 0))$.
- **Amended statement:** `extGenY3`, `adjointProlong_genX3_eq`, and `extGenY3_variational_invariance` in [`HIVSymmetriesAndLaws.lean`](Papers/arxiv_1904_02925/HIVSymmetriesAndLaws.lean) use $v^3$ (`v 2` in 0-based indexing).

### 3. Sign Misprints in the Expanded Formal Lagrangian (Equation (4.10), lines 335–337)

- **Compiled source statement (`arXiv:1904.02925v1`, Section 4, Equation (4.10), lines 335–337):**
  $$L = v^\beta F_\beta = v^1\left[u_t^1 - \frac{\beta c u^1 u^2}{u^1+u^2+u^3} + \mu u^1\right] - v^2\left[u_t^2 - \frac{\beta c u^1 u^2}{u^1+u^2+u^3} + (\nu+\mu)u^2\right] + v^3\left[u_t^3 - \nu u^2 + (\mu+\beta c)u^3\right].$$
- **Discrepancy:** In Equation (1.1) (lines 89–97), $F_1 = u_t^1 + \frac{\beta c u^1 u^2}{u^1+u^2+u^3} + \mu u^1$ has a plus sign before the incidence term and $L = \sum_{\beta=1}^3 v^\beta F_\beta$ has a plus sign before $v^2 F_2$. Display Equation (4.10) prints a minus sign before $\frac{\beta c u^1 u^2}{u^1+u^2+u^3}$ in the first bracket and a minus sign before $v^2[\cdots]$; the subsequent adjoint system in Equation (4.3) is derived from the true formal Lagrangian $L = \sum_{\beta=1}^3 v^\beta F_\beta$.
- **Machine-checked counterexample:** Theorem `paperPrintedLagrangian_ne_hivLagrangian` in [`WitnessesAndErrata.lean`](Papers/arxiv_1904_02925/WitnessesAndErrata.lean) verifies that `paperPrintedLagrangian` disagrees with `hivLagrangian` at $(t, u, v, \dot{u}) = (0, (2, 1, 1), (1, 1, 0), (0, 0, 0))$.
- **Amended statement:** `hivLagrangian` and `hivAdjointResidual_zero_eq`–`hivAdjointResidual_two_eq` in [`HIVModel.lean`](Papers/arxiv_1904_02925/HIVModel.lean) use $L = \sum_{\beta=1}^3 v^\beta F_\beta$.

### 4. Parameter Shorthands, Index Conventions, and First-Order Specialization

- **Undefined parameter shorthands (Equations (4.3) and (4.22), lines 281–285 and 380–384):** Equations (4.3) and (4.22) use the symbols $\delta$ and $\alpha$ without defining them in the text. Expanding the Euler–Lagrange equations (4.1) for $L = \sum_{\beta=1}^3 v^\beta F_\beta$ against Equation (1.1) identifies $\delta = c$ and $\alpha = \mu + \beta c$, which are formalized as abbreviations `HIVParameters.delta` and `HIVParameters.alpha` in [`HIVModel.lean`](Papers/arxiv_1904_02925/HIVModel.lean).
- **Multiplier index placement between Equations (3.12) and (3.13) (lines 244–252):** Equation (3.12) prints $\eta_*^\alpha = -[\lambda_\beta^\alpha v^\beta + v^\alpha D_i(\xi^i)]$ while Equation (3.13) prints $X(F_\alpha) = \lambda_\beta^\alpha F_\beta$ with the same index placement on $\lambda_\beta^\alpha$. Following Ibragimov (2007) and the authors' own derivations of Equations (4.14)–(4.19), [`IbragimovFormalism.lean`](Papers/arxiv_1904_02925/IbragimovFormalism.lean) uses the matching contraction $X^{(1)}(F_\alpha) = \sum_\beta \lambda_\alpha^\beta F_\beta$ (`HasMultiplierMatrix`) paired with $\eta_*^\beta = -[\sum_\alpha \lambda_\alpha^\beta v^\alpha + v^\beta D_t(\xi)]$ (`adjointProlong`), for which off-shell variational invariance (`ibragimov_variational_invariance`) holds identically.
- **Specialization to first-order ODE systems (`IbragimovFormalism.lean`):** Sections 2–3 review Noether's and Ibragimov's general frameworks for $r$th-order systems in $n$ independent variables (with minor print slips in Equations (3.14) and (4.21)). [`IbragimovFormalism.lean`](Papers/arxiv_1904_02925/IbragimovFormalism.lean) formalizes the finite-dimensional first-order ODE case ($n = 1$, $r = 1$, arbitrary finite index type $\iota$), including the full Euler–Lagrange adjoint residual `adjointResidual` with the second-derivative term $-\sum_{\beta,\gamma} v^\beta \ddot{u}^\gamma \partial_{\dot{u}^\gamma}\partial_{\dot{u}^\alpha} F_\beta$ (`totalDeriv1`) and `ibragimov_conserved_const_general` for arbitrary first-order systems, together with the $\ddot{u}$-independent $C^1$ specialization (`IsFirstOrderJointSolutionOn`, `ibragimov_hasDerivAt_conserved_zero`, `ibragimov_conserved_const`) for explicit systems $F_\beta(t, u, \dot{u}) = \dot{u}^\beta - f_\beta(t, u)$ matching Anderson's HIV model (1.1), using the exact first-order Noether–Ibragimov conserved quantity $C = L\xi + \sum_\alpha (\eta^\alpha - \xi \dot{u}^\alpha)\frac{\partial L}{\partial \dot{u}^\alpha}$.

## Source & Attribution

- **Title:** Conservation laws for a mathematical model of HIV transmission
- **Authors:** Winter Sinkala, Andrew Otieno
- **Source:** [https://arxiv.org/abs/1904.02925](https://arxiv.org/abs/1904.02925) (`arXiv:1904.02925v1`)
- **Copyright:** Copyright © 2019 Winter Sinkala, Andrew Otieno, retained under the Creative Commons Attribution 4.0 International License.
- **License:** Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); full legal text at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties:** As provided in Section 5 of the CC BY 4.0 license, the source work and this adapted work are provided as-is without warranties of any kind.
- **Modification Notice:** The Lean 4 modules in `Papers/arxiv_1904_02925/` and `README.md` constitute an AI-generated Lean 4 formalization adapted from `arXiv:1904.02925v1`, translating and formally verifying the mathematical definitions, proofs, and theorems of the preprint.
- **Non-Endorsement:** No endorsement of this formalization by Winter Sinkala or Andrew Otieno is implied.
