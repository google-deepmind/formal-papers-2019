# The Mueller Matrix Cone and Its Application to Filtering (`arXiv:1910.12653v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tim Zander and Jürgen Beyerer, *The Mueller matrix cone and its
application to filtering* (`arXiv:1910.12653v2`).

## Formalization Notes

All line references below refer to the compiled LaTeX source
`pmetemplate03.tex` (`arXiv:1910.12653v2`). Every item has a
compiling genuine-carrier counterexample in
`Papers/arxiv_1910_12653/ErrataCounterexamples.lean` and a corrected theorem in the main
formalization modules.

1. **Printed off-diagonal equations in Equations (2)–(4) (Section 2, lines 148–172)**:
   - *Source text*: Equations (2)–(4) contain two printing errors: (a) the imaginary unit `I` is
     omitted before `m₀₃` in Eq. (2) (`h₁₂`, `h₂₁`), before `m₀₁` in Eq. (3) (`h₂₃`, `h₃₂`), and
     before `m₀₂` in Eq. (4) (`h₁₃`, `h₃₁`), yielding a non-Hermitian matrix on generic real
     inputs; and (b) in Equation (4) (`h₀₂`, `h₂₀`, `h₁₃`, `h₃₁`), all imaginary signs are flipped
     relative to `cloudeTransform` (repeating the cyclic sign pattern of Eq. (3) on `(1, 3, 2)`
     instead of negating `I`, e.g., printing `- I m₁₃ + I m₃₁` in `h₀₂` and `m₀₂ - I m₂₀` in
     `h₁₃` instead of `+ I m₁₃ - I m₃₁` and `- I m₀₂ + I m₂₀`).
   - *Witness and repair*: `paperEquationsMap_counterexample` exhibits the genuine physical
     Mueller–Jones matrix `M = muellerOfJones (1 + Matrix.single 0 1 1)`, proving
     `IsMuellerMatrix M`, `¬(paperEquationsMap M).IsHermitian`, and
     `paperEquationsMap M ≠ cloudeTransform M` (and `paperEquationsMap_eq_four_counterexample`
     exhibits the flipped Eq. (4) imaginary sign `paperEquationsMap M 0 2 = I = -(cloudeTransform M 0 2)`
     on this same witness `M = muellerOfJones errataJonesWitness`).
     The canonical `cloudeTransform` in `Defs.lean` (`(1 / 4) ∑ M_{ij} Tr(σ_a σ_i σ_b σ_j)`) agrees
     with the standard Hermitian Cloude/van der Mee transform (up to the global factor `1 / 2` noted
     at line 177) and satisfies all theorems of Sections 2–4.

2. **Stokes criterion vs. physical Mueller membership (Section 1, lines 95–100)**:
   - *Source text*: The introduction describes physically meaningful Mueller matrices as *"satisfying
     the Stokes criterion"*. While every physical Mueller matrix satisfies the Stokes criterion
     (`satisfiesStokesCriterion_of_isMuellerMatrix`), the converse is false.
   - *Witness and repair*: `stokesCriterion_not_isMuellerMatrix` shows that
     `M = diagonal ![1, -1, -1, -1]` maps `stokesCone` into `stokesCone`
     (`SatisfiesStokesCriterion M`) while `cloudeTransform M` has `(0, 0)` entry `-1 < 0`, so
     `¬ IsMuellerMatrix M`.

3. **Single nonzero eigenvalue of `M` vs. `T(M)` (Section 2, Theorem , line 133)**:
   - *Source text*: Line 133 reads *"if the Mueller matrix has only one non-zero eigenvalue, then it
     is non-depolarising"*, whereas line 101 correctly refers to *"any coherency matrix of a
     non-depolarising Mueller matrix"*.
   - *Witness and repair*: `mueller_rank_one_not_nonDepolarising` verifies that
     `M = idealDepolariser 1 = diagonal ![1, 0, 0, 0]` is a symmetric physical Mueller matrix with
     `M.rank = 1` and a single nonzero eigenvalue, yet `cloudeTransform M = (1 / 2) • 1` has rank
     `4`, so `¬ IsNonDepolarising M`. The corrected theorems
     `isNonDepolarising_of_posSemidef_rank_le_one` and
     `isNonDepolarising_of_card_nonzero_eigenvalues_eq_one` apply to the eigenvalues/rank of
     `cloudeTransform M`.

4. **Diagonal eigenvalue of an ideal depolariser under `T` (Section 3, line 305)**:
   - *Source text*: Line 305 states that an ideal depolariser `D` (with only `D 0 0 = d` nonzero)
     maps to `[(d ... d)]`. Under the `1 / 2` normalization of Equations (1)–(4) (line 177), the
     constant diagonal entry is `d / 2` rather than `d`.
   - *Witness and repair*: `cloudeTransform_idealDepolariser` proves
     `cloudeTransform (idealDepolariser d) = ((d / 2 : ℝ) : ℂ) • 1`, and
     `cloudeTransform_idealDepolariser_ne_d` shows `cloudeTransform (idealDepolariser 2) = 1 ≠ 2 • 1`.
     `depolNondepol_weyl_eigenvalues_shift` records the exact shift `+ d / 2`.

5. **Nonnegativity clipping in the rank-1 and `P + D` optimal filters (Section 3, lines 299–300, 326–327)**:
   - *Source text*: Lines 299–300 omit clamping `a 0` at `0` when all coherency eigenvalues of `T(M)`
     are negative; lines 326–327 write `b = (a₁, c, c, c)` with `c = (a₂ + a₃ + a₄) / 3` without
     requiring `0 ≤ c`.
   - *Witness and repair*: `nonDepol_unclipped_not_mem` (`M = -idealDepolariser 2`, `a = ![-1, -1, -1, -1]`)
     and `depolNondepol_unclipped_not_mem` (`a = ![2, -1, -1, -1]`, `c = -1`) show the unclipped
     spectra exit the cone, while `nonDepolFilterSpectrum a = ![max (a 0) 0, 0, 0, 0]` and
     `depolNondepolFilterSpectrum a = ![max (a 0) 0, max c 0, max c 0, max c 0]` are proved optimal
     unconditionally in `nonDepolFilter_optimal` and `depolNondepolFilter_optimal`, coinciding with
     the printed expressions whenever `0 ≤ a 0` or `0 ≤ c` (`nonDepolFilterSpectrum_of_nonneg`,
     `depolNondepolFilterSpectrum_of_nonneg`).

6. **Quotient-manifold real dimension and quadratic normalization (Section 4, lines 391 and 409)**:
   - *Source text*: Line 391 prints `4 * k - k ^ 2` for the real dimension of the rank-`k` complex
     Hermitian PSD manifold, whereas `ℂ^{4 × k}` has real dimension `8 * k` and `U(k)` has real
     dimension `k ^ 2`, giving `8 * k - k ^ 2` (consistent with `7` at `k = 1` on line 387). Line 409
     writes `‖x‖² = F(x)₁₁`, omitting the factor `1 / 2` introduced by the `1 / 2` scaling of `T`.
   - *Witness and repair*: `finrank_real_complex_mat_sub_skewHermitian` proves real dimension
     `8 * k - k ^ 2` (`7` at `k = 1`), `dimension_formula_four_k_sub_sq_ne_seven` confirms
     `4 * 1 - 1 ^ 2 ≠ 7`, `quadraticMuellerMap_zero_zero` proves
     `quadraticMuellerMap k x 0 0 = (1 / 2) * ∑ s, ∑ i, ∑ j, x s i j ^ 2`, and
     `quadratic_map_upper_left_half_norm_sq` gives `1 / 2 ≠ 1` on a unit basis vector.

## Source & Attribution

- **Title**: *The Mueller matrix cone and its application to filtering*
- **Author(s)**: Tim Zander, Jürgen Beyerer
- **Copyright**: Copyright © 2019 Tim Zander, Jürgen Beyerer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1910.12653 (`arXiv:1910.12653v2`); arXiv math-ph (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, numbered lemmas, theorems, and corollaries of Sections 2–3 in
`pmetemplate03.tex` (`arXiv:1910.12653v2`) — Theorem
, Lemma , Lemma ,
Corollary , Theorem , Corollary
, the unlabeled Weyl eigenvalue theorem, and the resulting Cloude,
rank-1, and `P + D` optimal filtering characterizations — are proved formally inside
`namespace Papers.arxiv_1910_12653` strictly under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms. All supporting
Hermitian matrix-analytic prerequisites (Wielandt's flag theorem, Lidskii's inequality, Mirsky's
bound, and the Hermitian Li–Tsing best-approximation theorem) are proved in
`PaperLib.Analysis.Matrix.WielandtMirsky` also strictly under standard Lean axioms.

Section 4 (*Geometry of the semidefinite cone*) is formalized at the algebraic, convex-cone,
bilinear-metric-tensor, Cholesky-uniqueness (for positive definite matrices with strictly positive
real diagonal `0 < L i i`), `U(k)` quotient-setoid, real tangent-dimension, rank-stratification,
`P + D` product-bijection, 2-matrix geometric-mean, and quadratic-map level. Expository remarks
reviewing smooth Riemannian quotient/product manifold atlases on `C_{4k}/U(k)` and `P + D`, the
smooth geodesic distance `d` on the cone interior, general `n`-matrix Riemannian barycenters
(`n > 2`), and pivoted Cholesky permutation bounds for `k < 4` summarize external differential
geometry and numerical linear algebra literature and are not constructed as smooth manifold objects
here. Narrative remarks comparing optimization software packages (YALMIP, Manopt, Pymanopt, SeDuMi)
and concluding future research directions (Section 5) contain no mathematical theorem statements.

Six minor statement discrepancies between the literal LaTeX formulas in `arXiv:1910.12653v2` and
exact mathematics (omitted `I` factors in Equations (2)–(4) and flipped imaginary signs in
Equation (4), Stokes criterion sufficiency, rank-1 of `M` vs `T(M)`, `d / 2` eigenvalue scaling of
`T(D)`, nonnegative eigenvalue clipping at negative inputs, and the `8k - k²` / `1/2` scaling
factors in Section 4) are documented with compiling counterexamples and amended formulations in
`## Formalization Notes` and `Papers/arxiv_1910_12653/ErrataCounterexamples.lean`.

## Module Structure

- `Papers/arxiv_1910_12653.lean`: Top-level umbrella module exporting the entire formalization.
- `Papers/arxiv_1910_12653/Defs.lean`: Pauli matrices (`TauCeti.pauli`), forward Stokes cone,
  Mueller–Jones matrices, Stokes criterion, physical Mueller cone, normalized Mueller set, canonical
  Cloude transform `cloudeTransformC`/`cloudeTransform`/`cloudeTransformHerm`, and verbatim
  `paperEquationsMap`.
- `Papers/arxiv_1910_12653/AmbientIsometry.lean`: Section 2 unitary involution (`T^2 = I`,
  eigenvalues `±1` of multiplicities `12, 4`, determinant `1`), orthogonal isometric equivalence
  `Matrix (Fin 4) (Fin 4) ℝ ≃ₗᵢ[ℝ] Matrix.HermFrobenius (Fin 4)`, Cloude/van der Mee
  Mueller–PSD characterization, 4-term ensemble bound, non-depolarising rank-1 equivalence, Stokes
  criterion corollary, and cone bijection onto `ProperCone.hermPsdCone (Fin 4)`.
- `Papers/arxiv_1910_12653/OptimalFiltering.lean`: Section 3 Hermitian Li–Tsing best-approximation
  theorem (`exists_nearest_diagonal_spectrum_of_unitarilyInvariantSeminorm` and Frobenius form),
  eigenvalue-nearness optimality for Mueller sets `ℳ_Y` (`exists_nearest_muellerSpectrumSet`),
  optimality of the Cloude filter and rank-1 non-depolarising filter, Weyl's eigenvalue bounds,
  ideal depolariser + non-depolarising characterization, and optimal `P + D` filter.
- `Papers/arxiv_1910_12653/ConeGeometry.lean`: Section 4 closed convex cone `muellerProperCone`,
  interior (`PosDef`) and boundary (singular `PosSemidef`) characterizations, affine-invariant
  Riemannian metric tensor (`riemannianMetricPSD` and `muellerRiemannianMetric`), Mueller geometric
  mean via `TauCeti.geometricMean`, rank-`k` outer-product factorization `Y * Yᴴ`, `U(k)` quotient
  bijection, positive-definite Cholesky existence and uniqueness (`posDef_existsUnique_cholesky`
  and `bijOn_cholesky_posDef`), real dimension `8 * k - k ^ 2`, canonical `k = 1` phase
  representative, rank stratification partition, `P + D` product bijection, quadratic homogeneous
  map `F`, normalization onto `normalizedMuellerSet`, and concrete physical Mueller witnesses.
- `Papers/arxiv_1910_12653/ErrataCounterexamples.lean`: Compiling counterexamples for each item in
  `## Formalization Notes`.
- `PaperLib/Analysis/Matrix/WielandtMirsky.lean`: General, universe-polymorphic formalization of
  Wielandt's extremal trace flag theorem, Lidskii's eigenvalue majorization bounds, Mirsky's
  unitarily invariant norm inequality for Hermitian matrices, and the Hermitian Li–Tsing nearest
  matrix theorem.
