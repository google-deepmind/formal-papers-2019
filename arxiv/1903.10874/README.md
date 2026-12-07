# Formalization of `arXiv:1903.10874v4`

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hakop Hakopian and Harutyun Kloyan, *On the dimension of spaces of algebraic curves passing through $n$-independent nodes* (`arXiv:1903.10874v4`), built on `Mathlib`, `TauCeti`, and the reusable `PaperLib.NumericalAnalysis.Interpolation.PlaneInterpolation` library.

All results, intermediate lemmas, and non-vacuity witnesses are verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms.

## Source & Attribution

- **Title**: *On the dimension of spaces of algebraic curves passing through $n$-independent nodes*
- **Author(s)**: Hakop Hakopian, Harutyun Kloyan
- **Copyright**: Copyright © 2019 Hakop Hakopian, Harutyun Kloyan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1903.10874 (`arXiv:1903.10874v4`); arXiv math.AG (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Design

- **Canonical carriers**: Bivariate polynomials of total degree at most `n` are modeled by `MvPolynomial.restrictTotalDegree (Fin 2) K n`, planar node sets by `Finset (Fin 2 → K)`, vanishing spaces `P_{n, X}` by `Submodule K (MvPolynomial.restrictTotalDegree (Fin 2) K n)`, and metric neighborhoods by `EuclideanSpace 𝕜 (Fin 2)` for `[RCLike 𝕜]`.
- **Generality**: Algebraic results in Sections 1–4 (Proposition 1.2, Lemma 2.1, Lemma 2.3, Proposition 2.5, Proposition 2.6, Proposition 2.7, Proposition 2.9, Lemma 2.11, Theorem 3.1, Theorem 3.2, Theorem 3.3, Lemma 3.5, Lemma 3.6, and Corollary 4.1) hold over arbitrary fields `K`. Curve-extension and component-replacement statements (Proposition 2.10 and Lemma 3.4(i)–(ii)) are stated over `[IsAlgClosed K]` (holding in particular over `ℂ` and `AlgebraicClosure K`), and the main theorems over arbitrary `K` pass to `AlgebraicClosure K` via `ScalarExtension` and descend back to `K` via `exists_isMaximalCurve_descent`.
- **Non-vacuity witnesses**:
  - `PaperLib.PlaneInterpolation.triangleNodes_isGCSet` (`ℝ`, `n = 1`, `3`-node `GC_1` triangle)
  - `PaperLib.PlaneInterpolation.exists_collinear_not_isIndependent` (`ℝ`, `3` collinear nodes are `1`-dependent)
  - `PaperLib.PlaneInterpolation.triangleNodes_isMaximalCurve` (`ℝ`, maximal line `y = 0` on the triangle)
  - `PaperLib.PlaneInterpolation.triangleNodes_complex_isPoised` (`ℂ`, scalar extension of the real triangle)
  - `Papers.arxiv_1903_10874.example_sevenNodes_mainTheorem` (`ℝ`, `n = 4, k = 3`, `7`-node witness for Theorem 3.3 with maximal line `y = 0` and `dim P_{3, X} = 4`)
  - `Papers.arxiv_1903_10874.fiveLinesWitness_isGCSet` (`ℝ`, `n = 3`, `10`-node `GC_3` configuration of `5` general lines demonstrating Corollary 4.1 and `GC_2` descent)

## Formalization Notes

- **Reduced-curve hypothesis in Lemma 3.4(ii)** (`Papers.arxiv_1903_10874.node_replacement_onto_curve`, delegating to `PaperLib.PlaneInterpolation.exists_replace_on_curve`): The Lean statement includes the explicit hypothesis `Squarefree q` ("without multiple components"), matching the standing reduced-curve convention stated in Proposition 2.7 and Proposition 2.10. Without squarefreeness, even over an algebraically closed field such as `ℂ`, the curve `q(x, y) = y^2` does not divide `p(x, y) = y` while every affine zero of `q` is also a zero of `p` (verified in `Papers.arxiv_1903_10874.exists_not_dvd_forall_eval_zero_of_not_squarefree`), so no point `A'` on `{q = 0}` satisfies `p(A') ≠ 0`. Every application of Lemma 3.4(ii) in the proofs of Lemma 3.5 and Theorem 3.3 applies it to a squarefree curve (`q_{k-2}` and `q`), so this explicit hypothesis preserves the full force of all downstream results.
- **Algebraic closure in Proposition 2.10 and Lemma 3.4(i)–(ii)**: `PaperLib.PlaneInterpolation.exists_isMaximalCurve_superset`, `Papers.arxiv_1903_10874.node_replacement_single_component`, and `Papers.arxiv_1903_10874.node_replacement_onto_curve` explicitly record `[IsAlgClosed K]`, matching the paper's complex algebraic-curve setting (over `ℝ`, a squarefree degree-`2` curve such as `x^2 + y^2 + 1 = 0` has no real zeros). All remaining algebraic results, including Theorems 3.1–3.3, Lemma 3.5, Lemma 3.6, and Corollary 4.1, hold over arbitrary fields `K` via scalar extension to `AlgebraicClosure K` and maximal-curve descent back to `K`.
- **Degree lower bounds and boundary cases (Theorems 3.2 and 3.3, Lemma 3.5, Corollary 4.1)**:
  - Theorem 3.2 (`exists_two_curves_iff_exists_isMaximalCurve`, `finrank_vanishingSubspace_eq_two_iff_exists_isMaximalCurve`, `finrank_vanishingSubspace_le_two_of_card_eq`) explicitly records `1 ≤ k` (implicit in `k - 1` and curve degree `≥ 1`) and covers the boundary `k = 1` via the degree-`0` constant maximal curve `1`.
  - Theorem 3.3 (`exists_four_curves_iff_exists_isMaximalCurve`, `finrank_vanishingSubspace_eq_four_iff_exists_isMaximalCurve`, `finrank_vanishingSubspace_le_four_of_card_eq`) and Lemma 3.5 (`exists_isMaximalCurve_of_exists_curve_sub_one`) explicitly record `2 ≤ k` (implicit in `k - 2`; under natural-number subtraction, `k = 1, n = 2` yields `d(2, 0) + 2 = 2` nodes where `dim P_{1, X} = 1`) and cover the boundary `k = 2` via the degree-`0` constant maximal curve `1`.
  - Corollary 4.1 (`card_usesLine_eq_six_of_card_on_line_eq_four`, `isPoised_two_and_isGCSet_of_card_usesLine_eq_six`) derives `3 ≤ n` automatically from an `n`-poised set having `4` collinear nodes, handles `n = 3` directly via the degree-`0` maximal curve `1` (`n - 3 = 0`), and for `n ≥ 4` invokes Theorem 3.1 with `k = n - 3` (clarifying the `k = n - 4` index slip in the proof of Corollary 4.1 in `main.tex`, where `d(n, k - 1) + 2 = d(n, n - 4) + 2 = N_n - 13`).
- **Inductive radius in Lemma 2.4 (`exists_dist_lt_forall_isIndependent_insert`)**: In the inductive step for `m` sets, the newly chosen node `A'` is taken inside the open ball of radius `ε' = min (ε / 2) (min_{i < m} δ_i)` around `B`, clarifying the minor `< (1/2)ε` vs `< ε'` notation slip in the proof of Lemma 2.4 in `main.tex`.

## Module Structure

### Reusable Library (`PaperLib.NumericalAnalysis.Interpolation.PlaneInterpolation.*`)

| Module | Contents |
|:--- |:--- |
| `PaperLib.NumericalAnalysis.Interpolation.PlaneInterpolation.Defs` | `planePolyDim`, `curveNodeBound`, `evalMap`, `vanishingSubspace`, `IsFundamentalPoly`, `IsPoised`, `IsIndependent`, `IsLine`, `UsesLine`, `IsGCSet`, `GascaMaeztuConjecture`, `IsMaximalCurve`, rank-nullity characterizations (Proposition 1.2), node extension (Lemma 2.1, Lemma 2.3), maximal subsets (Proposition 2.5), hyperplane drops, and triangle witnesses. |
| `PaperLib.NumericalAnalysis.Interpolation.PlaneInterpolation.ScalarExtension` | `embedPoint`, `mapRestrictTotalDegree`, invariance of evaluation rank, vanishing-subspace dimension, `n`-independence, and `n`-poisedness under field extensions `L / K`, and `1`-dimensional curve descent. |
| `PaperLib.NumericalAnalysis.Interpolation.PlaneInterpolation.MaximalCurves` | Line division (Proposition 2.6), maximal-curve node capacity bound and squarefreeness (Proposition 2.7(i)), factorization characterization (Proposition 2.7(ii)), `n`-poised maximal-curve characterization (Proposition 2.9), infinite common-zero avoidance and curve extension (Proposition 2.10), and single-component / curve-targeted node replacement over `[IsAlgClosed K]`. |

### Paper Formalization (`Papers.arxiv_1903_10874.*`)

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_1903_10874.MetricPerturbation` | Open-ball perturbation stability (Lemma 2.2), simultaneous `m`-set extension in a ball (Lemma 2.4), explicit `lineThrough`, and infinite-field two-node line-avoiding extension. |
| `Papers.arxiv_1903_10874.CurveUniqueness` | Linear-independence drop (Lemma 2.11), curve uniqueness through `d(n, k - 1) + 2` nodes (Theorem 3.1), and the `d(n, k - 1) + 1` two-curve maximal characterization (Theorem 3.2), plus maximal-curve descent over arbitrary fields. |
| `Papers.arxiv_1903_10874.LinePairing` | Node replacement (Lemma 3.4, main statement and parts (i)–(ii), plus `Squarefree` counterexample), factor-targeted unique-component replacement, cross-color and cross-line pairing (Lemma 3.6), and non-factor secant pairing. |
| `Papers.arxiv_1903_10874.MainTheorem` | Auxiliary degree-`(k - 1)` reduction (Lemma 3.5), dimension upper bound `dim P_{k, X} ≤ 4`, four-curve maximal characterization (Theorem 3.3), and seven-node witness `example_sevenNodes_mainTheorem`. |
| `Papers.arxiv_1903_10874.GascaMaeztuApplication` | Corollary 4.1 (a `4`-node line used by `≥ 4` nodes is used by `6` nodes forming a `2`-poised set and `GC_2` when `X` is `GC_n`), handling both `n = 3` and `n ≥ 4`, plus `fiveLinesWitness_isGCSet`. |
