# Fast Large-Scale Discrete Optimization Based on Principal Coordinate Descent (`arXiv:1909.07079v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithm invariants, comparison example, finite-step convergence theory, and optimization reformulations from Xiong et al. (`arXiv:1909.07079v3`).

## Formalization Notes

- **Lemma 1 coordinate-dimension assumption**: In Section 3.3 (Lemma 1), taking the minimum $\beta = \min_i \beta_i$ requires a nonempty coordinate index set (`n > 0`), matching the paper's standing convention in Sections 1 and 3 that $n$ is a positive integer.
- **Theorem 1 threshold multipliers**: Algorithm 1 permits $\alpha_1, \alpha_2 \in [0.1, 10]$, for which non-decreasing updates can occur when $\alpha_1, \alpha_2 < 1$. The step-count proof in Section 3.4 (Theorem 1) applies with $\alpha_1 = \alpha_2 = 1$ (and more generally whenever $\alpha_1, \alpha_2 \ge 1$) together with $L_1 = L_2 = L_0 + \varepsilon$ ($\varepsilon > 0$, $L_0 \ge 0$).
- **Section 4.1 equation numbering**: Equations (13) and (14) correspond to the cardinality-constrained dense subgraph maximization over $\{0,1\}^n$ and its affine reformulation over $\{-1,1\}^n$ (`Ω_k`).
- **Section 4.2 regularization symbol and invertibility**: Equations (15)–(16) write the ridge regularization parameter as $\delta$ whereas the surrounding prose and Eq. (18) write $\beta$; both symbols denote the same positive regularization scalar (`δ > 0`). In Eq. (19), forming $(X^\top X)^{-1}$ requires $X^\top X$ to be nonsingular (`IsUnit (Xᵀ * X).det`).

## Source & Attribution

- **Title**: Fast Large-Scale Discrete Optimization Based on Principal Coordinate Descent
- **Authors**: Huan Xiong, Mengyang Yu, Li Liu, Fan Zhu, Fumin Shen, Ling Shao
- **Source**: <https://arxiv.org/abs/1909.07079> (`arXiv:1909.07079v3`, 2021-05-15; initial submission 2019-09-16)
- **Copyright / Dedication**: Public domain dedication under Creative Commons CC0 1.0 (`CC0 1.0`) per arXiv metadata
- **Source Paper License**: CC0 1.0 Universal (`https://creativecommons.org/publicdomain/zero/1.0/`, legal code: `https://creativecommons.org/publicdomain/zero/1.0/legalcode`)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0).
- **Modifications / Adaptation Notice**: The Lean 4 formalization modules under `Papers/arxiv_1909_07079/` and the accompanying `README.md` are an AI-generated formalization adapted from the source preprint. No endorsement by or affiliation with the original authors is implied.

## Scope

- **Formalized scope**:
  - Binary and cardinality-constrained domains $\{-1,1\}^n$ and $\Omega_r$, $L$-principal coordinates (Definition 1), SGM linear surrogate minimization, empirical thresholds, top-$m$ balanced selection, Algorithm 1 (DPCD), $\Omega_r$-feasibility invariants, $m$-neighborhoods, and the 4-dimensional neighborhood benchmark.
  - SGM divergence vs. 1-step DPCD optimality on the separable quadratic problem (Lemma 1 and Figure 1 witness).
  - Quadratic descent on $[-1, 1]^n$, strict $2\varepsilon$-descent per nontrivial DPCD step, finite-step convergence bound $(f_{\max} - f_{\min}) / (2\varepsilon)$ (Theorem 1), and quadratic specialization $(\|A\|_1 + \|c\|_1)/\varepsilon$ (Corollary 1).
  - Exact dense subgraph discovery $\{0,1\}^n \leftrightarrow \{-1,1\}^n$ equivalence and convergence (Section 4.1, Eqs. 13–14), and supervised binary hashing gradient formula and closed-form ridge/linear regression optimality theorems (Section 4.2, Eqs. 15–19).
- **Experimental sections**: Empirical datasets, hyperparameter tuning, and timing/accuracy tables (Tables 1–6) are experimental benchmarks and are not formalized as mathematical theorems.

## Module Structure

| Module | Paper Sections / Labels | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_1909_07079.Defs` | Sections 1, 3.1, 3.2 (Eqs. 1–8, Def. 1, Alg. 1) | `unitCube`, `binaryCube`, `omegaSet`, `fMax`, `fMin`, `IsPrincipalCoord`, `linearSurrogate`, `sgmStep`, `posPrincipalSet`, `negPrincipalSet`, `topK`, `dpcdFlipSet`, `dpcdStep`, `dpcdIter`, `dpcdStep_mem_omegaSet`, `neighbors` |
| `Papers.arxiv_1909_07079.Comparison` | Section 3.3 (Eq. 9, Lemma 1, Figure 1) | `sepQuadObj`, `sgmIter_sepQuad_divergent`, `dpcdIter_sepQuad_converges`, `lemma1_sgm_vs_dpcd`, `sepQuad_fin2_example` |
| `Papers.arxiv_1909_07079.Convergence` | Section 3.4 (Eqs. 10–12, Theorem 1, Corollary 1) | `quadratic_descent_on_unitCube`, `dpcdStep_sub_lt_neg_two_mul_eps`, `dpcdIter_converges`, `quadObj`, `dpcdIter_quadObj_converges`, `dpcdIter_quadObj_converges_frobenius` |
| `Papers.arxiv_1909_07079.Applications` | Sections 4.1, 4.2 (Eqs. 13–19) | `zeroOneConstrained`, `spinToZeroOne`, `denseSubgraph_equiv_spin`, `denseSubgraph_dpcd_converges`, `hashingLoss`, `hashingLoss_grad_B_formula`, `hashingOptimalW_minimizes`, `linearHashOptimalP_minimizes` |
