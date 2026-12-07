# Compilation by stochastic Hamiltonian sparsification (`arXiv:1910.06255`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **SparSto** (Compilation by stochastic Hamiltonian
sparsification) by Yingkai Ouyang, David R. White, and Earl T. Campbell, covering every theorem,
corollary, definition, lemma, and appendix result in `arXiv:1910.06255v2` (Quantum 4, 235, 2020;
accepted 2020-02-17).

## Source & Attribution

- **Title**: *Compilation by stochastic Hamiltonian sparsification*
- **Author(s)**: Yingkai Ouyang, David R. White, Earl T. Campbell
- **Copyright**: Copyright © 2019–2020 Yingkai Ouyang, David R. White, Earl T. Campbell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1910.06255 (`arXiv:1910.06255v2`, accepted 2020-02-17); DOI: https://doi.org/10.22331/q-2020-02-27-235
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_1910_06255` and are publicly exported through
`Papers/arxiv_1910_06255.lean`:

| Module | Contents |
| --- | --- |
| `DistinctSums.lean` | Distinct-index sums `S(a)`, `S(a, b)`, `S(a, b, c)`, overcounting inequalities (eq. (8)), and Lemma 4 (eqs. (9)–(11)). |
| `CalculusTrick.lean` | Iterated simplex integrals and convergent Banach-space power-series remainder representation (Lemma 6). |
| `LinearAnsatz.lean` | Linear probability ansatz (Definition 3) and convex-programming KKT and global optimality proofs (Appendix B). |
| `DiamondNorm.lean` | Stabilized diamond norm `‖·‖_◇` on complex matrix superoperators, matrix Hölder inequalities, submultiplicativity, telescoping, unitary evolution `exp(s L_H)(ρ) = exp(-i s H) ρ exp(-i s H)ᴴ`, and Bochner-integral diamond-norm bounds. |
| `SparStoDefs.lean` | Finite product Bernoulli expectation, SparSto and deterministic R1oTrott channels, Appendix A.3 algebraic identities (`A₂`, `D₅`), and Appendix A.4 `n_j = 0` counterexamples. |
| `DuhamelBounds.lean` | Single-factor sparsification error bound and deterministic R1oTrott Duhamel diamond-norm bound. |
| `ErrorBounds.lean` | Theorem 5, fractional-last-step generalization (`main.tex:384`), Theorem 1, Corollary 2, and non-degenerate 3-term qubit Pauli witness. |

## Statement Mapping

| Paper item (`main.tex`) | Lean 4 declaration (`Papers.arxiv_1910_06255.*`) |
| --- | --- |
| Theorem 1 (`main.tex:275-304`) | `sparSto_error_bound`, `sparSto_error_bound_isBigO` |
| Corollary 2 (`main.tex:364-377`) | `r1oTrott_error_bound`, `r1oTrott_error_bound_isBigO` |
| Fractional-last-step budget (`main.tex:384`) | `sparSto_complete_error_bound_general_G` |
| Definition 3 (Linear ansatz, `main.tex:394-398`) | `linearAnsatz`, `linearAnsatz_sum_eq`, `linearAnsatz_mem_Ioc` |
| Overcounting bounds, eq. (8) (`main.tex:467-484`) | `distinctSum1_le_vecL1Norm`, `distinctSum2_le_vecL1Norm`, `distinctSum3_le_vecL1Norm` |
| Lemma 4, eqs. (9)–(11) (`main.tex:489-518`) | `distinctSum2_eq_sub`, `distinctSum3_abb_eq`, `distinctSum3_aaa_eq` |
| Theorem 5 (`main.tex:565-607`) | `sparSto_complete_error_bound` |
| Appendix A.3 identities, eq. (22) and eq. (45) (`main.tex:738-929`) | `A2_diff_eq`, `D5_eq_nested_commutator` |
| Lemma 6 (`main.tex:961-973`) | `powerSeries_tail_eq_iteratedIntegral`, `iteratedIntegral_iteratedDeriv_eq_sub_taylor` |
| Appendix B convex optimization (`main.tex:1143-1210`) | `lagrangian`, `hasDerivAt_lagrangian_coord`, `linearAnsatz_kkt`, `linearAnsatz_isGlobalMin_inactive`, `linearAnsatz_isGlobalMin_full` |
| Joint non-degenerate witness (Pauli `X, Y, Z`) | `sparSto_nonvacuity_witness` |

## Upstream Libraries Reused

- `CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition` (`Matrix.traceNorm`, `exists_unitary_polar`, `traceNorm_eq_max_re_trace`, `re_trace_conjTranspose_mul_le_traceNorm`, `traceNorm_conjTranspose`)
- `CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing` (`Matrix.traceNorm_nonneg`, `traceNorm_zero`, `traceNorm_eq_zero_iff`, `traceNorm_neg`, `traceNorm_smul`, `traceNorm_add_le`, `traceNorm_isometry_conj`, `IsHermitian.traceNorm_eq_sum_abs_eigenvalues`)
- `CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker` (`Matrix.kronecker_one_mulVec_apply`)
- `CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup` (`Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM`)
- `TauCeti.Analysis.Matrix.L2OpNorm` (`Matrix.norm_apply_le_l2_opNorm`, `Matrix.l2_opNorm_one_le`, `Matrix.l2OpNormedAlgebraReal`)
- `Mathlib` (`Matrix.toEuclideanCLM`, `NormedSpace.exp`, `HasFPowerSeriesOnBall.iteratedFDeriv_eq_sum_of_completeSpace`, `intervalIntegral`, `Asymptotics.IsBigO`)

## Formalization Notes

- **Appendix A.4 `n_j = 0` step in the fourth-order tail proof (`main.tex:1091-1121`, `arXiv:1910.06255v2`)**:
  In the tail-bound proof, eq. (55) (`expectation:random-product`, `main.tex:1091-1110`) evaluates
  the single-factor derivative expectation
  `E[L̂_j^{n_j} exp(s θ L̂_j)] = p_j (L_j / p_j)^{n_j} exp(s θ L_j / p_j)` for `n_j ≥ 1`, and
  the sentence immediately following it (`main.tex:1112`) states that the same formula holds when
  `n_j = 0`, which is used in eq. (56) (`neat-diamond-norm-identity`, `main.tex:1114-1121`) to
  bound `‖E[exp(s θ L̂_j)]‖_◇ ≤ p_j`. When `n_j = 0` and `p_j < 1`, the exact expectation retains
  the identity branch:
  `E[exp(s θ L̂_j)] = p_j exp((s θ / p_j) L_j) + (1 - p_j) id`, which differs from
  `p_j exp((s θ / p_j) L_j)` and has diamond norm `1 > p_j`. Both claims are formally disproved
  under all standing hypotheses of `arXiv:1910.06255v2` on standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`) in `Papers.arxiv_1910_06255.sectionA3_zero_deriv_eq_false`
  and the concrete single-qubit Pauli-`Z` witness
  `Papers.arxiv_1910_06255.sectionA3_zero_deriv_norm_bound_false`
  (`L = 3`, `P_j = Z`, `h_j = 1`, `p_j = 1/2`, `s = 1`, where `‖E[exp(s L̂_0)]‖_◇ = 1 > 1/2`).
- **Unconditional validity of all main theorems**:
  Despite the invalid intermediate `n_j = 0` step in the tail-bound proof, Theorem 5, Theorem 1,
  and Corollary 2 are **mathematically true as stated** (and in fact hold without needing the
  `ε_{3,2}` term or `L ≥ 3`, requiring only `L ≥ 1` so `μ > 0`). In this formalization they are
  proved unconditionally in `DuhamelBounds.lean` and `ErrorBounds.lean` by splitting
  `E[Ê_s] - exp(s L) = (E[Ê_s] - E_s^{det}) + (E_s^{det} - exp(s L))`, bounding the
  sparsification term via factorwise FTC telescoping (`≤ 2 s² S(u)`) and bounding the
  deterministic symmetrized R1oTrott error via Duhamel's formula on the effective unitary
  generators.
