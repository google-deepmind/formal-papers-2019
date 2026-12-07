# On the Complexity of Symmetric Polynomials

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ITCS.2019.47`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Markus Bläser and Gorav Jindal, *On the Complexity of Symmetric Polynomials*, 10th Innovations in Theoretical Computer Science Conference (ITCS 2019), LIPIcs Vol. 124, Article 47, pp. 47:1–47:14 (DOI `10.4230/LIPIcs.ITCS.2019.47`).

All definitions, algorithms, lemmas, corollaries, and theorems in the paper—including Valiant's `VNP`-completeness of the permanent (Theorem 31 / Appendix A.1)—are proved `sorry`-free under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.lipics_itcs_2019_47`.

## Source & Attribution

- **Title**: *On the Complexity of Symmetric Polynomials*
- **Author(s)**: Markus Bläser and Gorav Jindal
- **Copyright**: Copyright © Markus Bläser and Gorav Jindal (retained under CC BY 3.0).
- **Source**: `lipics-itcs-2019-47`; DOI: https://doi.org/10.4230/LIPIcs.ITCS.2019.47; LIPIcs ITCS 2019
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All modules are re-exported from `Papers/lipics_itcs_2019_47.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers.lipics_itcs_2019_47.Defs` | Elementary symmetric polynomials, `symPoly` (`f_Sym`), Fundamental Theorem of Symmetric Polynomials, arithmetic & oracle circuit complexity (`L(f)`, `L^g(f)`), `VP`/`VNP`, `c`-reductions (`IsCReduction`), `IsVNPCComplete`, `symFamily`. |
| `Papers.lipics_itcs_2019_47.SymmetryTesting` | Generation of `Equiv.Perm (Fin n)` by `(0 1)` and the `n`-cycle, `SFT` (Problem 5) and polynomial-time Turing / `2`-truth-table equivalence with `CircuitSAT` (Lemma 7), `SPT` / `ACIT` (Problem 6) and polynomial-time many-one equivalence (Lemma 8). |
| `Papers.lipics_itcs_2019_47.Homogenization` | Oracle homogeneous-component extraction via Lagrange interpolation (Lemma 12), one-shot low-degree composition extraction, Strassen homogenization (Lemma 13), and quadratic-size circuits for `e_1^n, …, e_n^n`. |
| `Papers.lipics_itcs_2019_47.HenselNewton` | Congruence modulo ideal powers (`ModIdealPow`), multivariate Hensel lifting via Newton's iteration (Lemma 14, Algorithm 1, Theorem 16), and power-series roots of the shifted Vieta polynomial (Corollary 15). |
| `Papers.lipics_itcs_2019_47.NewtonCircuits` | Circuitized power-series inversion (Algorithm 2, Lemmas 17–18) and simultaneous polynomial approximations to the shifted Vieta roots (Theorem 19). |
| `Papers.lipics_itcs_2019_47.MainTheorem` | Main complexity bounds relating `f` and `f_Sym` (Theorem 4, Parts 1 and 2, and the subsequent polynomial remark). |
| `Papers.lipics_itcs_2019_47.PermanentAffine` | Two-vertex bypass gadget eliminating affine entries from permanent projections and homogeneous wire decompositions of arithmetic programs. |
| `Papers.lipics_itcs_2019_47.ParseTreeClauses` | Interval parse-tree clause system, reachability, and clause-product factorization for Boolean sums of arithmetic circuits. |
| `Papers.lipics_itcs_2019_47.ValiantPermanent` | Unconditional proof of Valiant's `VNP`-completeness of the permanent over any field with `2 ≠ 0` (Theorem 31 / Appendix A.1). |
| `Papers.lipics_itcs_2019_47.HardSymmetric` | `VNP`-completeness under `c`-reductions of `symFamily f` (Theorem 20) and the symmetrized permanent `symPermFamily` (Corollary 21), plus unconditional non-degenerate witnesses. |

## Formalization Map

| Paper Item | Lean Declaration(s) in `Papers.lipics_itcs_2019_47` |
| :--- | :--- |
| Theorem 4 (Part 1, oracle bound) | `oracleCircuitComplexity_symPoly_le` (`MainTheorem.lean`) |
| Theorem 4 (Part 2, circuit bound) | `arithCircuitComplexity_le_of_symPoly` (`MainTheorem.lean`) |
| Remark after Theorem 4 (`deg(f) ≤ deg(f_Sym) ≤ n · deg(f)`) | `le_totalDegree_symPoly`, `totalDegree_symPoly_le` (`Defs.lean`), `oracleCircuitComplexity_symPoly_poly_bound` (`MainTheorem.lean`) |
| Problem 5 (`SFT`) | `SFT` (`SymmetryTesting.lean`) |
| Problem 6 (`SPT`, `ACIT`) | `SPT`, `ACIT` (`SymmetryTesting.lean`) |
| Lemma 7 (`SFT ≡_T^P CircuitSAT`) | `SFT_polyTimeKTruthTableReducible_CircuitSAT`, `SFT_polyTimeTuringReducible_CircuitSAT`, `CircuitSAT_polyTimeKTruthTableReducible_SFT`, `CircuitSAT_polyTimeTuringReducible_SFT` (`SymmetryTesting.lean`) |
| Lemma 8 (`SPT ≡_m^P ACIT`) | `isSymmetric_iff_combPoly_eq_zero`, `eq_zero_iff_isSymmetric_sqMulPoly`, `SPT_polyTimeReducible_ACIT`, `ACIT_polyTimeReducible_SPT` (`SymmetryTesting.lean`) |
| Definition 9 (`L^g(f)`) | `arithOracleSignature`, `oraclePolynomial`, `oracleCircuitComplexity` (`Defs.lean`) |
| Definition 10 (`e_i^n`, `f_Sym`) | `MvPolynomial.esymm` (Mathlib), `symPoly`, `isSymmetric_symPoly` (`Defs.lean`) |
| Theorem 11 (Fundamental Theorem of Symmetric Polynomials) | `fundamental_theorem_symmetric_polynomials`, `existsUnique_symPoly_eq` (`Defs.lean`) |
| Lemma 12 (Lagrange homogeneous extraction) | `oracleCircuitComplexity_homogeneousComponent_le` (`Homogenization.lean`) |
| Lemma 13 (Strassen homogenization) | `exists_homogenized_circuit`, `arithMultiComplexity_homogeneousComponents_le`, `arithCircuitComplexity_sum_homogeneousComponents_le` (`Homogenization.lean`) |
| Lemma 14 (Multivariate Hensel lifting) | `exists_roots_mvPowerSeries_of_simple_roots` (`HenselNewton.lean`) |
| Corollary 15 (Vieta power-series roots & Eq. 9) | `shiftedVietaPoly`, `vietaRoot`, `eval_vietaRoot`, `shiftedVietaPoly_eq_prod`, `aeval_symPoly_vietaRoot` (`HenselNewton.lean`) |
| Algorithm 1 & Theorem 16 (Newton's method) | `newtonSeq`, `henselRoot`, `newtonSeq_modIdealPow`, `eval_henselRoot`, `henselRoot_unique` (`HenselNewton.lean`) |
| Algorithm 2 & Lemmas 17–18 (Inverse iteration) | `invIter`, `invIter_one_sub_mul_modIdealPow`, `invIter_modIdealPow_inv`, `arithCircuitComplexity_invIter_le` (`NewtonCircuits.lean`) |
| Theorem 19 (Circuits for approximate Vieta roots) | `polyNewtonIter`, `polyNewtonIter_modIdealPow`, `exists_circuit_approx_vietaRoots`, `arithMultiComplexity_approx_vietaRoots_le` (`NewtonCircuits.lean`) |
| Theorem 20 (`VNP`-complete symmetric families) | `symFamily_mem_VNP`, `isCReduction_self_symFamily`, `isVNPCComplete_symFamily` (`HardSymmetric.lean`) |
| Corollary 21 (`symPermFamily` hard under `VP ≠ VNP`) | `symPermFamily`, `symPermFamily_isSymmetric`, `symPermFamily_isVNPCComplete`, `symPermFamily_not_mem_VP_of_VP_ne_VNP` (`HardSymmetric.lean`) |
| Definitions 22–28 (`L(f)`, `p`-family, `VP`, `VNP`, projections) | `arithCircuitComplexity`, `arithMultiComplexity` (`Defs.lean`); `PolynomialFamily`, `VP`, `VNP`, `IsProjection`, `IsPProjection` (`Cslib.Circuits.Arithmetic` / `CslibFrontier`) |
| Definitions 29–30 (`≤_c`, `VNP`-completeness) | `IsCReduction`, `IsVNPCHard`, `IsVNPCComplete` (`Defs.lean`); `IsVNPComplete` (`CslibFrontier`) |
| Theorem 31 (Valiant's theorem) | `permFamily_isVNPComplete` (`ValiantPermanent.lean`) |
| Unconditional non-degenerate witnesses | `witness_symmetry_testing` (`SymmetryTesting.lean`), `witness_symPoly_quadratic`, `witness_symPermFamily_two` (`HardSymmetric.lean`) |

## Proof Architecture & Implementation Details

- **Upstream library reuse:** The formalization builds directly on Mathlib's `MvPolynomial`, `MvPowerSeries`, `Lagrange`, and `MvPolynomial.esymmAlgHom_fin_bijective`, together with `Cslib` / `CslibFrontier`'s arithmetic and Boolean circuit frameworks (`Circuit`, `Synthesis`, `VP`, `VNP`, `permFamily`, `gridComplete_permFamily`, `domainClauseSum_eq_clauseSumWith`, `CircuitSAT`, `PolyTimeReducible`, `PolyTimeKTruthTableReducible`, and `PolyTimeTuringReducible`).
- **Truncation order and homogenization in Theorem 4:** Using `ℓ = Nat.clog 2 (d + 1)` guarantees `d + 1 ≤ 2^ℓ` uniformly (including powers of two such as `d = 1, 2, 4, …`), and homogenizing the Newton approximation circuit via Lemma 13 before a single-pass Lagrange interpolation (`oracleCircuitComplexity_lowDegree_comp_le`) ensures every substituted approximation has degree `≤ d` and yields the explicit bound `(d + 1)^2 · n · (1 + (9n + 19)ℓ + 2ℓ^2) + (d · d_Sym + 1) · (3n(d + 1) + 4) + 4 = Õ(n^3 d^2 + n d^2 d_Sym) ⊆ Õ(n^3 d^2 d_Sym)`.
- **Uniform small-arity handling in Lemmas 7 and 8:** For `n < 2`, every function/polynomial is trivially symmetric; `SFT` queries evaluate Boolean circuits directly on `0^n` and `1^n` in polynomial time, and `sqMulPoly` pads `f(x_1^2, …, x_n^2) · x_1` to `max n 2` variables (matching `f(x_1^2, …, x_n^2) · x_1` verbatim for `n ≥ 2` and preserving the equivalence `f = 0 ↔ sqMulPoly f` is symmetric for all `n : ℕ` over any commutative ring `R`).
- **Unconditional proof of Valiant's theorem (Theorem 31):** Proved directly under standard Lean axioms over any field `K` with `2 ≠ 0` by expressing `booleanSum m (c.polynomial 0)` as a parse-tree clause sum over half-open degree intervals (`ParseTreeClauses`, `ValiantPermanent`), reducing through `CslibFrontier`'s `domainClauseSum_eq_clauseSumWith` and `gridComplete_permFamily` to an affine projection of the permanent, and eliminating affine entries via a two-vertex bypass gadget (`PermanentAffine`).
