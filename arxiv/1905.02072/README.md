# Characterizing the invariances of learning algorithms using category theory

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kenneth D. Harris, *"Characterizing the invariances of learning algorithms
using category theory"* (`arXiv:1905.02072v1`, 2019).

## Overview

Supervised learning algorithms often satisfy predictable transformation laws when their training
predictors, training targets, or training sample indices are transformed. This package formalizes
Harris's categorical framework characterizing such invariances via naturality and dinaturality
conditions, together with complete proofs and counterexamples contrasting multivariate linear
regression (ordinary least squares) and ridge regression:

* **`Categories.lean`** (`Papers.arxiv_1905_02072.Categories`):
  Defines the predictor, target, and sample-index categories from Sections 2–3:
  `SetIsoCat` ($\mathbf{Set}_{\mathrm{iso}}$), `DiscreteIndexCat` (discrete finite sets),
  `FinVecCat` ($\mathbf{FinVec}$), `FinVecIsoCat` ($\mathbf{FinVec}_{\mathrm{iso}}$),
  `FinEuc` (finite-dimensional real inner product spaces), `FinEucMono` ($\mathbf{Euc}_{\mathrm{mono}}$,
  isometric linear embeddings), `FinEucIso` ($\mathbf{Euc}$, orthogonal linear isometries), and
  `FinEucEpi` ($\mathbf{Euc}_{\mathrm{epi}}$, linear coisometries), together with the adjoint
  categorical equivalence `finEucMonoOpEquivFinEucEpi : (FinEucMono)ᵒᵖ ≌ FinEucEpi` and concrete
  incomparability witnesses `finVecIso_not_subset_finEucMono` and `finEucMono_not_subset_finVecIso`.
* **`Framework.lean`** (`Papers.arxiv_1905_02072.Framework`):
  Formalizes the set-indexed and vector-space-indexed dataset functors (`datasetFunctor`,
  `linDatasetFunctor`, `fullRankDatasetFunctor`, `linDatasetCovariantFunctor`,
  `fullRankDatasetCovariantFunctor`), the set-valued and linear-map output functors
  (`outputFunFunctor`, `outputLinFunctor`), and the combined target-natural, predictor-dinatural,
  and index-natural invariance predicates (`IsInvariantAlgorithm`, `IsInvariantAlgorithmCovariant`,
  `IsInvariantAlgorithm.comm_diagram`, `IsInvariantAlgorithm.toOutputFun`,
  `IsInvariantAlgorithm.toCovariantFinEucMono`).
* **`LinearRegression.lean`** (`Papers.arxiv_1905_02072.LinearRegression`):
  Constructs the coordinate-free Moore–Penrose right inverse `olsRightInverse` and OLS predictor
  `olsPredictor`, proves the Pythagorean sum-squared error decomposition `olsSumSqError_eq_add` and
  unique global optimality `olsPredictor_unique_minimizer`, proves equivalence with the matrix
  formula $(\mathbf{x}^T \mathbf{x})^{-1} \mathbf{x}^T \mathbf{y}$ (`olsPredictor_eq_olsMatrixSol`),
  establishes categorical invariance `olsAlgorithm_isInvariant` (and covariant/set-output/permutation
  corollaries), and proves via the rank-deficient shear family on $\mathbb{R}^2$
  (`olsRankDef_zero_error_iff`, `no_finVecIso_invariant_ols_minimizer`,
  `no_finVec_invariant_extension_of_ols`, `fullRank_not_preserved_by_finEucMono_predictor`) that
  unregularized linear regression is not natural under non-invertible predictor maps or
  higher-dimensional orthogonal embeddings.
* **`RidgeRegression.lean`** (`Papers.arxiv_1905_02072.RidgeRegression`):
  Constructs the coordinate-free regularized Gram equivalence `ridgeGramEquiv` and ridge predictor
  `ridgePredictor` for every $\lambda > 0$ without rank assumptions, proves basis-independence of
  the squared Frobenius norm (`frobeniusNormSq_indep_basis`), proves quadratic objective
  decomposition `ridgeError_eq_add` and unique global optimality `ridgePredictor_unique_minimizer`,
  proves equivalence with $(\mathbf{x}^T \mathbf{x} + \lambda I_p)^{-1} \mathbf{x}^T \mathbf{y}$
  (`ridgePredictor_eq_ridgeMatrixSol`), establishes categorical invariance
  `ridgeAlgorithm_isInvariant`, proves 1D scaling non-naturality `ridge1DScalar_scaling_eq_iff` and
  `ridge_not_dinatural_finVecIso`, and packages the Section 4 comparison in
  `learning_invariance_characterization_summary`.
* **`Counterexamples.lean`** (`Papers.arxiv_1905_02072.Counterexamples`):
  Proves concrete shared-carrier counterexamples for three minor literal discrepancies in the
  preprint text alongside the repaired formulations.

## Source & Attribution

Adapted (AI-generated Lean 4 formalization) from:

* **Title**: *Characterizing the invariances of learning algorithms using category theory*
* **Author**: Kenneth D. Harris
* **Source**: [arXiv:1905.02072](https://arxiv.org/abs/1905.02072) (`v1`, submitted 2019-05-06)
* **Copyright**: Copyright (c) 2019 Kenneth D. Harris
* **Source License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties.
* **Modifications**: Mathematical definitions, statements, examples, and proofs from the source
  article were translated and formalized into Lean 4 (`Papers/arxiv-1905.02072/*.lean`), with
  explicit coordinate-free and matrix bridges and minor notation/orientation clarifications noted
  below. No endorsement by the original author is implied.

## Formalization Notes

### Contravariant Index Coisometries vs Covariant Isometric Embeddings

In `main.tex:168`, an $M \times N$ matrix $\mathbf{a}$ satisfying $\mathbf{a}^T \mathbf{a} = I_N$
($M \ge N$) acts covariantly on sample matrices by $(\mathbf{x}, \mathbf{y}) \mapsto
(\mathbf{a}\mathbf{x}, \mathbf{a}\mathbf{y})$. When `main.tex:170` translates this into the
contravariant precomposition dataset functor $D(1_X, 1_Y, a)(x, y) = (x \circ a, y \circ a)$ for
$a : I' \to I$ ($\dim I' = M \ge N = \dim I$) under the paper's right-action row-vector matrix
convention, the condition $\mathbf{a}^T \mathbf{a} = I_N$ means $a \circ a^\dagger = \mathrm{id}_I$,
so $a$ is a linear coisometry in $\mathbf{Euc}_{\mathrm{epi}} \simeq (\mathbf{Euc}_{\mathrm{mono}})^{\mathrm{op}}$
(`FinEucEpi`) rather than an isometric embedding in $\mathbf{Euc}_{\mathrm{mono}}$ (`FinEucMono`).
Literal contravariant precomposition along an isometric embedding $a : \mathbb{R}^1 \hookrightarrow
\mathbb{R}^2$ in `FinEucMono` fails to preserve surjectivity
(`Papers.arxiv_1905_02072.counterexample_contravariant_finEucMono_not_surjective`) and changes
both the ordinary least squares and ridge predictors even between full-rank datasets
(`Papers.arxiv_1905_02072.counterexample_contravariant_finEucMono_index_ols` and
`Papers.arxiv_1905_02072.counterexample_contravariant_finEucMono_index_ridge`). We prove both
equivalent valid formulations: contravariant index naturality on `FinEucEpi`
(`Papers.arxiv_1905_02072.olsAlgorithm_isInvariant` and
`Papers.arxiv_1905_02072.ridgeAlgorithm_isInvariant`), covariant adjoint-action invariance on
`FinEucMono` (`Papers.arxiv_1905_02072.olsAlgorithmCovariant_isInvariant` and
`Papers.arxiv_1905_02072.ridgeAlgorithmCovariant_isInvariant`), and the Hilbert-space adjoint
equivalence `Papers.arxiv_1905_02072.finEucMonoOpEquivFinEucEpi`.

### Predictor Dinaturality Inline Formula vs Commutative Diagram

In `main.tex:83` and the commutative diagram `main.tex:106–110`, predictor dinaturality for a
morphism $\xi : X' \to X$ is $f \circ \xi = f'$, i.e. $f(\xi(x')) = f'(x')$. The inline prose on
`main.tex:103` instead prints $f'(\xi(x)) = f(x)$, which is ill-typed when $X' \neq X$ and fails
even for an orthogonal 90-degree rotation on $X' = X = \mathbb{R}^2$
(`Papers.arxiv_1905_02072.counterexample_literal_dinatural_prose_ols_and_ridge`). Similarly, the
top arrow of the index naturality diagram in `main.tex:117` prints $D(X, Y, I') \to D(X, Y, I)$ in
place of $D(X, Y, I) \to D(X, Y, I')$ from `main.tex:79, 170`. Both are formalized following the
consistent functor definitions in `Papers.arxiv_1905_02072.IsInvariantAlgorithm`, verified by
`Papers.arxiv_1905_02072.olsAlgorithm_isInvariant` and
`Papers.arxiv_1905_02072.ridgeAlgorithm_isInvariant`.

### Single-Sample 1D Ridge Scaling Edge Cases

In `main.tex:193`, for the 1D single-sample dataset $x_1 = b, y_1 = 1$ with ridge coefficient
$f = b / (b^2 + \lambda)$, the text remarks that under $b \mapsto b c$ the new coefficient
$b c / (b^2 c^2 + \lambda)$ equals $f / c$ only if $\lambda = 0$. For $\lambda > 0$ and $c \neq 0$,
equality also holds at the degenerate predictor $b = 0$ and at the orthogonal unit scalings
$c = \pm 1$ (`Papers.arxiv_1905_02072.counterexample_ridge_1d_scaling_unit_or_zero`), matching
the fact that $c = \pm 1$ are morphisms of `FinEucMono`. For every nonzero sample $b \neq 0$ and
every non-orthogonal invertible scaling $c \notin \{0, 1, -1\}$ with $\lambda \ge 0$,
`Papers.arxiv_1905_02072.ridge1DScalar_scaling_eq_iff` proves the sharp equivalence with
$\lambda = 0$, establishing categorical non-naturality of ridge regression on `FinVecIsoCat` in
`Papers.arxiv_1905_02072.ridge_not_dinatural_finVecIso`.
