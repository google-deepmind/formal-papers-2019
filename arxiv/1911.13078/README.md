# Formalization of `arXiv:1911.13078`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of E. V. Castelani, R. Lopes, W. V. I. Shirabayashi, and F. N. C. Sobral, *"A robust method based on LOVO functions for solving least squares problems"* (`arXiv:1911.13078`, `clss.tex`).

## Source & Attribution

- **Title**: *A robust method based on LOVO functions for solving least squares problems*
- **Author(s)**: E. V. Castelani, R. Lopes, W. V. I. Shirabayashi, F. N. C. Sobral
- **Copyright**: Copyright © 2019 E. V. Castelani, R. Lopes, W. V. I. Shirabayashi, F. N. C. Sobral (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1911.13078 (`arXiv:1911.13078v1`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled mathematical definition, proposition, lemma, theorem, algorithm, parametric test model, and adjustment error metric in `clss.tex` is formalized in `namespace Papers.arxiv_1911_13078` with zero `sorry`s and verified strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external axiom pillars.

Section 4 also reports empirical Julia (`RAFF.jl`) experiments, tables, and plots; those empirical benchmark tables and figures are outside the mathematical theorem inventory, while all mathematical definitions introduced in Section 4 (the stopping condition `\eqref{impl:success}`, similarity matrix, preprocessing passes, adaptive voting tolerance `\eqref{impl:tvs}`, linear/cubic/exponential/logistic/circle regression models, and adjustment error `\eqref{eq:adjerror}`) are formalized and proved sound.

### Formalization Notes on `clss.tex` Details

All compiled statements in the paper hold as intended; three minor presentation details in `clss.tex` are handled cleanly in the formalization:

- **Subset index range (`clss.tex:346,354,493`)**: The paper occasionally writes `i ∈ {1, ..., r}` where the `q = \binom{r}{p}` subset indices `{1, ..., q}` (`Finset.powersetCard p`) are intended; Lean indexes active subsets directly by `C ∈ (Finset.univ : Finset (Fin r)).powersetCard p`.
- **Cauchy-decrease factor `θ` (, `clss.tex:353-360`)**: The factor `θ` appears in `\eqref{eq:dec-dir-cauchy}` and `\eqref{eq:dec-cauchy}` without an explicit quantifier; `lovoQuadModel_zero_sub_cauchyDirection_ge` and `lovoQuadModel_zero_sub_lovoLMStep_ge` establish the bound for all `θ ≤ 1` (used at `θ = 1`).
- **Proof arguments in Lemma 2.4 and Theorem 2.6**: Both Lemma 2.4 (`exists_accept_pow_lovoRatio`) and Theorem 2.6 (`tendsto_norm_gradient_of_isLMLOVOSeq`) are true and proved unconditionally under standard Lean axioms. In Lemma 2.4, the prose proof asserts `\lim_{λ → ∞} ρ_{k, i_k} = 2`, which can exceed `2` when another minimal active branch drops faster along `d_k`; `exists_uniform_damping_ratio_ge` proves the sharp one-sided bound `2 - O(1 / λ) ≤ lovoRatio` directly. In Theorem 2.6, the paper's contradiction assumes `‖∇ f_i(x_k)‖ ≥ ε` for all `k ≥ K` rather than infinitely many indices `k ∈ K'`; the formal proof establishes the theorem cleanly from the true subsequence negation via active-set invariance on balls around a cluster point, uniform bounded-`λ` descent, and excursion telescoping.

## Module Map

### Supporting Library Foundation (`PaperLib`)

- `PaperLib/Optimization/NonlinearProgramming/LowerOrderValue.lean`: Paper-independent formalization of Lower Order-Value Optimization (`Optimization.orderValueSum`, `lovoCombValue`, `lovoObj`, `lovoCombObj`), combinatorial LOVO equivalence, nonnegativity monotonicity, continuity, compact sublevel sets (`Optimization.lovoLevelSet`), minimal subset family (`Optimization.lovoMinimalSet`), and weak/strong criticality (`Optimization.IsLovoWeaklyCritical`, `Optimization.IsLovoStronglyCritical`) with non-vacuity witnesses.

### Paper Modules (`Papers.arxiv_1911_13078`)

- `Papers/arxiv_1911_13078/ProblemSetup.lean`: Residual maps (`modelResidual`, `residualSq`), `lovoLeastSquaresObj`, `subsetResidualObj`, `combLeastSquaresObj`, `minimalSubsetFamily`, subset Jacobians (`subsetJacobian`, `subsetJacobianCLM`), exact subset gradients (`hasGradientAt_subsetResidualObj`), Gauss–Newton quadratic model (`lovoQuadModel`), LM step (`lovoLMStep`), step ratio (`lovoRatio`), and standing assumption `HasLipschitzGradLevelSet`.
- `Papers/arxiv_1911_13078/AlgorithmLMLOVO.lean`: Cauchy step and Proposition 2.3 (`cauchyStepCoeff`, `cauchyDirection`, `lovoQuadModel_zero_sub_lovoLMStep_ge`), uniform damping threshold (`exists_uniform_damping_ratio_ge`), Lemma 2.4 (`exists_accept_pow_lovoRatio`), strict objective decrease and level-set invariance, Algorithm 1 sequence specification (`IsLMLOVOSeq`, including `lamAcc_le_max_of_ge_Ici`), and canonical runner (`canonicalLMLOVOState`, `canonicalLMLOVOSeq`, `isLMLOVOSeq_canonicalLMLOVOSeq`).
- `Papers/arxiv_1911_13078/Convergence.lean`: Definition 2.5 (`IsWeaklyCritical`, `IsStronglyCritical`), step-length descent bound (`combLeastSquaresObj_sub_succ_ge_mul_norm_step`), Theorem 2.6 (`tendsto_norm_gradient_of_isLMLOVOSeq`), pigeonhole (`exists_infinite_active_subset_of_isLMLOVOSeq`), cluster-point weak criticality (`exists_cluster_point_isWeaklyCritical_of_isLMLOVOSeq`), finite termination for `0 < ε` (`not_infinite_isLMLOVOSeq_of_pos_tol`, `exists_canonicalLMLOVOStopped_of_pos_tol`), and non-vacuity witness (`exists_nonvacuous_isLMLOVOSeq_converges`).
- `Papers/arxiv_1911_13078/VotingSystem.lean`: Section 3 monotonicity elimination (`lovoLeastSquaresObj_mono`, `not_isMinOn_of_lovoLeastSquaresObj_gt`), Algorithm 2 preprocessing and similarity matrix (`raffElimFirstPass`, `raffElimPmax`, `raffSurvives`, `raffSimilarity`), adaptive tolerance `\eqref{impl:tvs}` (`raffAdaptiveTol`), voting selector (`raffVoteCount`, `raffSelect`, `raffSelectedSol`) with extreme-tolerance characterizations, Section 4 parametric regression models (`linearModel`, `cubicModel`, `expModel`, `logisticModel`, `circleModel`) with `C¹` proofs, adjustment errors (`adjustmentError`, `relAdjustmentError`), implementation stopping criterion `\eqref{impl:success}` (`IsLMLOVOSuccessful`, `exists_isLMLOVOSuccessful_of_pos_tol`, `isLMLOVOSuccessful_zero_iff_isWeaklyCritical`), and concrete outlier-detection witness (`raff_voting_witness`).
- `Papers/arxiv_1911_13078.lean`: Top-level package module re-exporting all four paper modules.

## Verification

```bash
lake build PaperLib.Optimization.NonlinearProgramming.LowerOrderValue
lake exe runLinter --no-build PaperLib.Optimization.NonlinearProgramming.LowerOrderValue
lake exe axioms --module 'Papers.arxiv_1911_13078' PaperLib.Optimization.NonlinearProgramming.LowerOrderValue
```

## Formalization Notes

Formalization target: E. V. Castelani, R. Lopes, W. V. I. Shirabayashi, F. N. C. Sobral, *"A robust method based on LOVO functions for solving least squares problems"* (`arXiv:1911.13078`, `clss.tex`).
