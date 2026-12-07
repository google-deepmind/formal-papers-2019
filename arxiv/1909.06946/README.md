# A Stochastic Proximal Point Algorithm for Saddle-Point Problems (`arXiv:1909.06946v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, convergence theorems, extensions,
and policy-evaluation proximal formulas from Luo Luo, Cheng Chen, Yujun Li, Guangzeng Xie, and
Zhihua Zhang, *A Stochastic Proximal Point Algorithm for Saddle-Point Problems*
(`arXiv:1909.06946v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

The notes below record two statement discrepancies identified in the compiled LaTeX source of Luo
Luo, Cheng Chen, Yujun Li, Guangzeng Xie, and Zhihua Zhang, *A Stochastic Proximal Point Algorithm
for Saddle-Point Problems* (`arXiv:1909.06946v1`), together with compiling Lean counterexamples
and amended formulations.

### 1. Gradient-Table Update Sign and Evaluation Point (`psaga.tex`, lines 267–268)

- **Source location**: `psaga.tex`, Section 3.1, lines 267–268.
- **Printed statement**: Following Algorithm 1, the preprint states that at
  iteration `k + 1` for the sampled component `j`, the stored partial gradients can be updated via
  $$\partial_{\mathbf{x}} f_j(\mathbf{x}_i^k, \mathbf{y}_i^k) = \frac{1}{\gamma}(\mathbf{p}_j^k - \mathbf{x}_j^{k+1}), \qquad \partial_{\mathbf{y}} f_j(\mathbf{x}_i^k, \mathbf{y}_i^k) = \frac{1}{\gamma}(\mathbf{q}_j^k - \mathbf{y}_j^{k+1}).$$
- **Note**:
  1. The first-order optimality condition for $(\mathbf{x}^{k+1}, \mathbf{y}^{k+1}) = \mathrm{prox}_{f_j}^\gamma(\mathbf{p}_j^k, \mathbf{q}_j^k)$ (given correctly in `appendix.tex`, equations `\eqref{ieq:nonexp1}`–`\eqref{ieq:nonexp2}`, lines 41–42) is $\partial_{\mathbf{x}} f_j(\mathbf{x}^{k+1}, \mathbf{y}^{k+1}) + \gamma^{-1}(\mathbf{x}^{k+1} - \mathbf{p}_j^k) = 0$ and $\partial_{\mathbf{y}} f_j(\mathbf{x}^{k+1}, \mathbf{y}^{k+1}) - \gamma^{-1}(\mathbf{y}^{k+1} - \mathbf{q}_j^k) = 0$.
  2. Consequently, the dual partial gradient has the opposite sign $\gamma^{-1}(\mathbf{y}^{k+1} - \mathbf{q}_j^k)$ rather than $\gamma^{-1}(\mathbf{q}_j^k - \mathbf{y}^{k+1})$, and both partial gradients are evaluated at the accepted iterate $(\mathbf{x}^{k+1}, \mathbf{y}^{k+1})$ rather than at $(\mathbf{x}_i^k, \mathbf{y}_i^k)$.
- **Lean counterexample & repair** (`Papers/arxiv_1909_06946/Convergence.lean`):
  - `psaga_paper_grad_update_counterexample` proves that for $n = 1$, $H_1 = H_2 = \mathbb{R}$,
    $f_0(x, y) = \frac{1}{2}x^2 - \frac{1}{2}y^2$, $\gamma = 1$, and $(x^0, y^0) = (0, 2)$, Algorithm 1
    produces $(x^1, y^1) = (0, 1)$ with $\partial_y f_0(x^1, y^1) = -1$ and
    $\partial_y f_0(x^0, y^0) = -2$, whereas the printed formula gives $\gamma^{-1}(q_0^0 - y^1) = +1$.
  - `psaga_table_grad_eq` proves the amended identities
    $\partial_x f_j(x^{k+1}, y^{k+1}) = \gamma^{-1}(p_j^k - x^{k+1})$ and
    $\partial_y f_j(x^{k+1}, y^{k+1}) = \gamma^{-1}(y^{k+1} - q_j^k)$.

### 2. Swapped Rank-One Factors in the EM-MSPBE Proximal Operator (`appendix.tex`, lines 441–454)

- **Source location**: `appendix.tex`, Appendix G, lines 441–454.
- **Printed statement**: Writing $\mathbf{A}_i = \mathbf{z}_i \mathbf{z}'_i{}^\top$ and
  $\mathbf{C}_i = \mathbf{z}_i \mathbf{z}_i^\top$ in $f_j(\mathbf{u}, \mathbf{v}) = \frac{\rho}{2}\|\mathbf{u}\|^2 - \mathbf{v}^\top \mathbf{A}_j \mathbf{u} - \frac{1}{2}\mathbf{v}^\top(\mathbf{C}_j + \lambda \mathbf{I})\mathbf{v} + \mathbf{v}^\top \mathbf{b}_j$, the appendix writes the stationarity system for $h_j(\mathbf{u}, \mathbf{v}) = f_j(\mathbf{u}, \mathbf{v}) + \frac{1}{2\gamma}\|\mathbf{u} - \mathbf{x}\|^2 - \frac{1}{2\gamma}\|\mathbf{v} - \mathbf{y}\|^2$ and its solution as
  $$\mathbf{u} = \frac{1}{\gamma\rho + 1}\left[\gamma (\mathbf{z}\mathbf{z}'^\top)\mathbf{v} + \mathbf{x}\right], \qquad \mathbf{v} = \left(\frac{\gamma \|\mathbf{z}\|^2}{\gamma\rho + 1}\mathbf{z}'\mathbf{z}'^\top + \mathbf{z}\mathbf{z}^\top + \left(\lambda + \frac{1}{\gamma}\right)\mathbf{I}\right)^{-1}\left(\mathbf{b} + \frac{1}{\gamma}\mathbf{y} - \frac{1}{\gamma\rho + 1}(\mathbf{z}^\top \mathbf{x})\mathbf{z}'\right).$$
- **Note**:
  1. Since $\partial_{\mathbf{u}}(-\mathbf{v}^\top (\mathbf{z}\mathbf{z}'^\top)\mathbf{u}) = -(\mathbf{z}\mathbf{z}'^\top)^\top \mathbf{v} = -(\mathbf{z}'\mathbf{z}^\top)\mathbf{v}$ and $\partial_{\mathbf{v}}(-\mathbf{v}^\top (\mathbf{z}\mathbf{z}'^\top)\mathbf{u}) = -(\mathbf{z}\mathbf{z}'^\top)\mathbf{u}$, the vectors $\mathbf{z}$ and $\mathbf{z}'$ are transposed in the linear system.
  2. Eliminating $\mathbf{u} = (\gamma\rho + 1)^{-1}[\gamma(\mathbf{z}'\mathbf{z}^\top)\mathbf{v} + \mathbf{x}]$ into the second equation yields $(\mathbf{z}\mathbf{z}'^\top)(\mathbf{z}'\mathbf{z}^\top) = \|\mathbf{z}'\|^2 \mathbf{z}\mathbf{z}^\top$ and $(\mathbf{z}\mathbf{z}'^\top)\mathbf{x} = (\mathbf{z}'^\top \mathbf{x})\mathbf{z}$, so the true closed-form update is
     $$\mathbf{u} = \frac{1}{\gamma\rho + 1}\left[\gamma (\mathbf{z}'\mathbf{z}^\top)\mathbf{v} + \mathbf{x}\right], \qquad \mathbf{v} = \left(\frac{\gamma \|\mathbf{z}'\|^2}{\gamma\rho + 1}\mathbf{z}\mathbf{z}^\top + \mathbf{z}\mathbf{z}^\top + \left(\lambda + \frac{1}{\gamma}\right)\mathbf{I}\right)^{-1}\left(\mathbf{b} + \frac{1}{\gamma}\mathbf{y} - \frac{1}{\gamma\rho + 1}(\mathbf{z}'^\top \mathbf{x})\mathbf{z}\right).$$
- **Lean counterexample & repair** (`Papers/arxiv_1909_06946/PolicyEval.lean`):
  - `emMspbe_prox_appendix_counterexample` proves that for $d = 2$, $\mathbf{z} = (1, 0)$,
    $\mathbf{z}' = (0, 1)$, $\rho = \lambda = \gamma = 1$, $\mathbf{b} = (0, 0)$, $\mathbf{x} = (1, 0)$,
    and $\mathbf{y} = (0, 1)$, the printed formula produces $v_1 = 1/5$ whereas the true proximal
    point $\mathrm{prox}_{f_j}^1(\mathbf{x}, \mathbf{y})$ has $v_1 = 1/2$.
  - `emMspbeProxClosedForm_eq_saddleProx` proves that the repaired closed-form operator
    `emMspbeProxClosedForm` equals `saddleProx (emMspbeRankOneComp ρ lam z z' b) γ (x, y)` for all
    $\rho, \lambda, \gamma > 0$ and all $\mathbf{z}, \mathbf{z}', \mathbf{b}, \mathbf{x}, \mathbf{y} \in \mathbb{R}^d$.

## Source & Attribution

- **Title**: *A Stochastic Proximal Point Algorithm for Saddle-Point Problems*
- **Author(s)**: Luo Luo, Cheng Chen, Yujun Li, Guangzeng Xie, Zhihua Zhang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1909.06946 (`arXiv:1909.06946v1`); arXiv cs.LG (2019)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Formalizes all mathematical definitions, assumptions, lemmas,
  theorems, corollaries, and appendix proofs across Sections 1–6 and Appendices A–G of
  `arXiv:1909.06946v1`. Numerical experiments and empirical benchmark plots on the OpenAI Gym
  Mountain Car environment in Section 6 (Figures 1–2) are outside the mathematical theorem scope,
  whereas the EM-MSPBE primal/saddle formulation (`\eqref{prob:primal}`–`\eqref{prob:saddle}`) and
  closed-form rank-one proximal operator (`appendix:proximal`) are formalized in full.
- **Statement discrepancies**: Two minor typographical discrepancies in the preprint (`psaga.tex`
  lines 267–268 and `appendix.tex` lines 441–454) are documented with compiling Lean counterexamples
  and amended formulas in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_1909_06946.lean`](Papers/arxiv_1909_06946/): Top-level module re-exporting all four
  formalization modules inside `namespace Papers.arxiv_1909_06946`.
- [`Papers/arxiv_1909_06946/Defs.lean`](Papers/arxiv_1909_06946/Defs.lean):
  - Finite-sum saddle objective `saddleAvgObj` (`\eqref{prob:main}`) and canonical proximal operator
    `saddleProx` defined as the resolvent of `MonotoneOperator.saddleSubdiff`, with variational
    saddle-point (`saddleProx_eq_iff_isSaddlePointOn`), nonsmooth subdifferential
    (`sub_saddleProx_mem_saddleSubdiff`), and smooth first-order (`saddleProx_eq_iff_saddleGradOp`)
    characterizations.
  - Algorithm 1: extrapolation center `psagaZeta`, single-step transition
    `psagaStep`, finite-horizon state recursion `psagaState`, uniform product probability measure
    `psagaMeasure` on `Fin k → Fin n`, and Lyapunov function `psagaLyapunov` (`\eqref{eq:Lyap}`).
  - Optimal step size `gamOpt` (`\eqref{eq:stepsize}`), Lyapunov weight `cOpt`, contraction factor
    `alphaOpt`, parameter system identities (`param_eq_one`, `param_eq_two`), and condition-number
    identity (`inv_mu_mul_gamOpt_eq`).
- [`Papers/arxiv_1909_06946/Convergence.lean`](Papers/arxiv_1909_06946/Convergence.lean):
  - Lemma 1: `μ`-strong monotonicity in both nonsmooth
    (`saddleSubdiff_isSetStronglyMonotone`) and smooth (`saddleGradOp_isStronglyMonotoneOperator`)
    settings.
  - Lemma 2: `(1 + μ * γ)`-cocoercivity of `saddleProx`
    (`saddleProx_nonexp`, `saddleProx_nonexp_smooth`).
  - Theorem 1: strengthened firm non-expansiveness of `saddleGradOp` composed
    with `saddleProx` (`saddleGradOp_saddleProx_strengthened_firm_nonexp`).
  - Algorithm 1 iteration equivalence (`psagaStep_iter_eq`, `\eqref{iter:PSAGA}`), repaired
    gradient-table update (`psaga_table_grad_eq`), and disproof of `psaga.tex:267-268`
    (`psaga_paper_grad_update_counterexample`).
  - Theorem 2, Corollary 1, iteration complexity
    `O((n + κ √n) log(1/ε))` (`psaga_iteration_complexity`), and a nontrivial quadratic saddle
    witness (`exists_nontrivial_psaga_convergence_witness`).
- [`Papers/arxiv_1909_06946/Extensions.lean`](Papers/arxiv_1909_06946/Extensions.lean):
  - Section 5.1: variable rescaling (`scaledComp`), reduction to
    `1`-strongly convex-concave saddle problems (`scaledComp_strongConvexOn`,
    `scaledComp_strongConcaveOn`, `isSaddlePointOn_scaledComp_iff`), weighted norm contraction
    (`thm_scaled_variables_convergence`), and complexity (`psaga_scaled_iteration_complexity`).
  - Section 5.2 and Appendix F: subgradient Point-SAGA recursion
    (`psagaSubgradStep`, `psagaSubgradState`, `psagaSubgradAvg`), finite-sum Moreau–Rockafellar
    subdifferential decomposition at a global saddle point
    (`exists_saddleSubdiff_sum_eq_zero_of_isSaddlePointOn`), `O(1/K)` sublinear ergodic convergence
    (`thm_nonsmooth`, `thm_nonsmooth_of_isSaddlePointOn`), and a concrete non-smooth witness
    (`exists_nontrivial_nonsmooth_psaga_witness`).
- [`Papers/arxiv_1909_06946/PolicyEval.lean`](Papers/arxiv_1909_06946/PolicyEval.lean):
  - Section 6 (`\eqref{prob:primal}`–`\eqref{prob:saddle}`): EM-MSPBE primal objective
    `emMspbePrimalObj`, finite-sum saddle component `emMspbeSaddleComp`, rank-one specialization
    `emMspbeRankOneComp`, covariance positive definiteness (`emMspbe_avg_cov_add_smul_one_posDef`),
    primal-dual equivalence (`emMspbe_isSaddlePointOn_iff_isMinOn`), and Point-SAGA linear
    convergence (`emMspbe_pointSaga_cor_main`).
  - Appendix G: repaired closed-form proximal update
    (`emMspbeProxClosedForm_eq_saddleProx`), rank-two Woodbury inversion identity
    (`emMspbe_woodbury_identity`), and disproof of `appendix.tex:448-450`
    (`emMspbe_prox_appendix_counterexample`).
