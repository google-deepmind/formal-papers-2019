# Formalization of *Around a Conjecture of K. Tran* (`arXiv:1910.00278v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Innocent Ndikubwayo's paper *Around a Conjecture of K. Tran* (`arXiv:1910.00278v1`, compiled source `After_Review-6-clean.tex`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below refer to the compiled LaTeX source `After_Review-6-clean.tex` (`arXiv:1910.00278v1`). Every discrepancy identified during formalization has an amended theorem in `Defs.lean`, `Case32.lean`, or `Case43.lean`, and an explicit compiling counterexample in [`Errata.lean`](Papers/arxiv_1910_00278/Errata.lean).

### 1. Symmetry Sign in the Resultant Formula (Equation (2.1), Section 2)

- **Source statement**: Equation (2.1) writes
  $$Res(P(x), Q(x)) = a_n^m \prod_{P(x_i)=0} Q(x_i) = b_m^n \prod_{Q(x_i)=0} P(x_i).$$
- **Formalization note**: Swapping `P` and `Q` multiplies the resultant by `(-1) ^ (deg P * deg Q)`.
- **Formalization & witness**: Amended in [`sec2_resultant_eq_prod_eval`](Papers/arxiv_1910_00278/Defs.lean) with explicit factor `(-1) ^ (P.natDegree * Q.natDegree)`; disproved without the sign in [`errata_resultant_comm_sign`](Papers/arxiv_1910_00278/Errata.lean) using `P = X`, `Q = X - 1` (`P.resultant Q 1 1 = -1 ≠ 1`).

### 2. Spurious `B ^ (l - 1)` Factor in Trinomial $q$-Discriminants (Theorem 5 & Corollary 1, Section 3)

- **Source statement**: Theorem 5 gives the prefactor `W = A^{k - l - 1} B^{l - 1} (1 - q)^{-k}` for `D(t) = A t^k + B t^l + 1`, and Corollary 1 (`k = 3`, `l = 2`) states `Disc_t(A t^3 + B t^2 + 1; q) = B (A^2 (q^3 - 1)^3 + B^3 (q - 1) q^2 (q^2 - 1)^2) / (1 - q)^3`.
- **Formalization note**: In Equation (3.11) of the proof of Theorem 5, combining the outer `B^{k - 1}` factor with `B^{-(l - 1)}` from the `l - 1` zero roots gives `B^{k - l}`, which cancels `B^{-(k - l)}` in the first bracketed term and produces `B^k` in the second. Thus the prefactor of `B` cancels completely to `1` (`B^0`), giving `W = A^{k - l - 1} (1 - q)^{-k}` rather than `A^{k - l - 1} B^{l - 1} (1 - q)^{-k}`. In particular, for `(k, l) = (3, 2)` in Corollary 1, the spurious factor `B` drops out (`B^0 = 1`), leaving `Disc_t(A t^3 + B t^2 + 1; q) = (A^2 (q^3 - 1)^3 + B^3 (q - 1) q^2 (q^2 - 1)^2) / (1 - q)^3`.
- **Formalization & witness**: Amended in [`thm_ipt1_repaired`](Papers/arxiv_1910_00278/Defs.lean) and [`cor_corr_repaired`](Papers/arxiv_1910_00278/Defs.lean); counterexample [`errata_ipt1_and_corr_counterexample`](Papers/arxiv_1910_00278/Errata.lean) at `k = 3, l = 2, A = 1, B = 2, q = 2` shows the true $q$-discriminant is `-631`, whereas both unadjusted formulas evaluate to `-1262` (off by the spurious factor `B = 2`).

### 3. `(4, 3)` $q$-Discriminant Prefactor, Rational-Map Sign, and Notation Slips (Theorem 10 Proof Displays, Section 4)

- **Source statement**: In Case 2 of the proof of Theorem 10, the text writes `Disc_t(D(t); q) = B^2 (A^3 (q^4 - 1)^4 - B^4 (q - 1) q^3 (q^3 - 1)^3) / (q - 1)^4` and Equation (4.13) sets `B^4/A^3 = (q^4 - 1)^4 / ((q^3 - 1)^3 (q^3 - q^4)) = f(q)`, then simplifies `f(q)` to `(1 + q + q^2 + q^3)^4 / (q^3 (1 + q + q^2)^3)`.
- **Formalization note**: As in Theorem 5, the spurious `B^{l - 1} = B^2` prefactor cancels completely to `1` (`B^0`), so the true `(4, 3)` $q$-discriminant is `(A^3 (q^4 - 1)^4 - B^4 (q - 1) q^3 (q^3 - 1)^3) / (q - 1)^4`. Moreover, `(q^4 - 1)^4 / ((q^3 - 1)^3 (q^3 - q^4))` equals `-ratio43 q`, the opposite sign of `(1 + q + q^2 + q^3)^4 / (q^3 (1 + q + q^2)^3) = ratio43 q`. Separately, lines 812 and 830 contain typographical slips writing `\Im(B^3/A^2) = 0` for `\Im(B^4/A^3) = 0` and `q^{i\theta}` for `e^{i\theta}` in Equation (4.16).
- **Formalization & witness**: Witnessed by [`errata_case43_qdiscr_and_ratio_sign`](Papers/arxiv_1910_00278/Errata.lean) at `A = 1, B = 2, q = 2` (`true qDiscr = 6721 ≠ 26884 = 4 * 6721`, and `-50625/2744 ≠ +50625/2744`).

### 4. Frobenius Gaps (`P_n = 0`) for `l ≥ 2` (Conjecture 1, Theorem 8, Theorem 10, Conjecture 2)

- **Source statement**: Conjecture 1 and Conjecture 2 quantify over all `n ≥ 0` (and Theorem 8 and Theorem 10 over all `n ∈ ℕ`) without requiring `P_n ≠ 0`.
- **Formalization note**: Whenever `l ≥ 2` and `n ∉ AddSubmonoid.closure {k, l}` (specifically `n = 1` for `(3, 2)`, and `n ∈ {1, 2, 5}` for `(4, 3)`), `P_n(z)` vanishes identically, so every `z ∈ ℂ` (with `A(z) B(z) ≠ 0`) is vacuously a zero of `P_n`.
- **Formalization & witness**: Repaired via `threeTermRecSeq A B k l n ≠ 0` (`thm_32`, `thm_43`, `Polynomial.ShapiroThreeTermConjectureAt`, `Polynomial.NdikubwayoSignConjectureAt`, `conjecture_Inn_iff_ndikubwayoSignConjecture`); disproved without `P_n ≠ 0` in [`errata_shapiro_conjecture_unrestricted_false`](Papers/arxiv_1910_00278/Errata.lean), [`errata_shapiro_conjecture_coprime_unrestricted_false`](Papers/arxiv_1910_00278/Errata.lean), [`errata_case32_n_one_counterexample`](Papers/arxiv_1910_00278/Errata.lean), and [`errata_case43_frobenius_gap_counterexample`](Papers/arxiv_1910_00278/Errata.lean).

### 5. Missing Distinctness and Degree Hypotheses in Lemma 7 (Section 4)

- **Source statement**: Lemma 7 assumes `ξ₂, ξ₃ ≠ 0`, `ξ₂ + ξ₃ + 1 = 0`, and `(ξ₂^{n+1} - 1)/(ξ₂ - 1) = (ξ₃^{n+1} - 1)/(ξ₃ - 1)` for some `n ≥ 1`, concluding `ξ₂, ξ₃ ∈ Γ`.
- **Formalization note**: Without requiring `ξ₂ ≠ 1`, `ξ₃ ≠ 1`, `ξ₂ ≠ ξ₃`, and `3 ≤ n`:
  - equal points `ξ₂ = ξ₃ = -1/2` trivially satisfy the rational equation for every `n`, yet `-1/2 ∉ Gamma32`;
  - at `n = 2`, distinct values `ξ₂ = 2`, `ξ₃ = -3` both yield `(ξ_i^3 - 1)/(ξ_i - 1) = 7`, yet neither lies on `Gamma32`.
- **Formalization & witness**: Amended in [`lemma_kab1_repaired`](Papers/arxiv_1910_00278/Case32.lean) and [`lemma_kab1_dense`](Papers/arxiv_1910_00278/Case32.lean); counterexamples [`errata_kab1_equal_roots_counterexample`](Papers/arxiv_1910_00278/Errata.lean), [`errata_kab1_equal_roots_false`](Papers/arxiv_1910_00278/Errata.lean), and [`errata_kab1_n_two_counterexample`](Papers/arxiv_1910_00278/Errata.lean).

### 6. Missing Upper Threshold `Re(B^4 / A^3) ≤ 256/27` in Lemma 9 (Section 4)

- **Source statement**: Lemma 9 asserts that for any zero `z₀` of `P_n(z)`, every quotient `q = t_i / t_j` of zeros of `D(t, z₀) = A(z₀) t^4 + B(z₀) t^3 + 1` belongs to `C4 ∪ C5`.
- **Formalization note**: Along `C4 ∪ C5`, `ratio43 q` is always real and satisfies `(ratio43 q).re ≤ 256 / 27` (`ratio43_re_le_256_div_27_of_mem_C4_or_C5`). Because `H43 n` has arbitrarily large positive roots as `n` grows, `P_n` admits zeros `z₀` with `(B(z₀)^4 / A(z₀)^3).re > 256 / 27`, for which none of the distinct root quotients `t_i / t_j` lie in `C4 ∪ C5`.
- **Formalization & witness**: Repaired under the hypothesis `(B.eval z₀ ^ 4 / A.eval z₀ ^ 3).re ≤ 256 / 27` in [`lemma_kab_repaired`](Papers/arxiv_1910_00278/Case43.lean) and [`lemma_kab_repaired_of_ratio`](Papers/arxiv_1910_00278/Case43.lean); counterexample [`errata_kab_n18_counterexample`](Papers/arxiv_1910_00278/Errata.lean) constructs `n = 18`, `A = 1`, `B = X`, `z₀ = 10 ^ (1/4)` (`P_18 ≠ 0`, `P_18(z₀) = 0`, `B(z₀)^4 / A(z₀)^3 = 10 > 256/27`), showing all pairwise quotients `t_i / t_j` (`i ≠ j`) lie outside `C4 ∪ C5`.

### 7. Boundary Exclusions and Proof Remarks (Section 2 & Section 4)

- **Case 1 of Theorem 8**: The repeated-root case gives `B(z₀)^3 / A(z₀)^2 = -27 / 4 < 0`, which verifies `\Im = 0` rather than `0 ≤ \Re`. Unconditional root counting on `H32` (`H32_real_root_pos`, `thm_32_of_ne_one`) proves directly that `B(z₀)^3 / A(z₀)^2 > 0`, so repeated roots do not occur at zeros of `P_n` (`n ≠ 1`, `A(z₀) B(z₀) ≠ 0`).
- **Excluded points in Equations (4.16)–(4.17)**: The algebraic equivalence with `(2 cos θ + 1) cos θ ≤ 0` requires excluding `exp (I * θ) = -1` and `exp (I * θ)^2 + exp (I * θ) + 1 = 0`, made explicit in [`case43_modulus_ge_one_iff_cos`](Papers/arxiv_1910_00278/Case43.lean). Similarly, [`ratio32_image_Omega32`](Papers/arxiv_1910_00278/Case32.lean) and [`ratio43_image_Omega43`](Papers/arxiv_1910_00278/Case43.lean) are stated on the punctured arcs `Omega32 \ {-1}` and `{q ∈ Omega43 | q ^ 3 ≠ 1}`, excluding the isolated poles.
- **Remark 1**: The local analytic zero-limit density remark in Section 2 is noted heuristically in the source; in the formalization, the full root-location and positivity theorems (`thm_32`, `thm_43`) and examples (`Examples.lean`) are proved unconditionally via algebraic scaling and Intermediate Value Theorem root counting on `H32` and `H43`.

## Source & Attribution

- **Title**: *Around a Conjecture of K. Tran*
- **Author(s)**: Innocent Ndikubwayo
- **Copyright**: Copyright © 2019 Innocent Ndikubwayo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1910.00278 (`arXiv:1910.00278v1`, compiled source `After_Review-6-clean.tex`); arXiv math.CV (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Axioms**: Every theorem, proposition, lemma, example, and counterexample in `Papers.arxiv_1910_00278` and its supporting `PaperLib` modules compiles unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.
- **Unresolved open conjectures**: Conjecture A (`Polynomial.TranConjectureAt`), Conjecture 1 (`Polynomial.ShapiroThreeTermConjectureAt`), and Conjecture 2 (`Polynomial.NdikubwayoSignConjectureAt` / `Polynomial.NdikubwayoSignConjecture`) are formalized as canonical predicates in `PaperLib.Analysis.Complex.TranConjecture`. The `(3, 2)` and `(4, 3)` cases (`ndikubwayoSignConjectureAt_three_two` and `ndikubwayoSignConjectureAt_four_three`, implying `shapiroThreeTermConjectureAt_three_two` and `shapiroThreeTermConjectureAt_four_three`) are proved unconditionally; the general `(k, l)` conjectures remain open.

## Module Overview

- [`Defs.lean`](Papers/arxiv_1910_00278/Defs.lean): Section 1 and Section 5 conjecture equivalences (`conjectureTran_iff_tranConjectureAt`, `shapiroThreeTermConjectureAt_iff_rootSet`, `ndikubwayoSignConjectureAt_iff_cases`), Section 2 discriminant, resultant, $q$-discriminant, and Sokal zero-limit theorems (`sec2_discr_roots`, `sec2_resultant_eq_prod_eval`, `sec2_discr_eq_resultant`, `sec2_qDiscr_sqrt`, `sec2_qDiscr_dff`, `sec2_qDiscr_one_and_ratio`, `example_dis`, `qDiscr_quadratic`, `qDiscr_cubic`, `prop_call`, `prop_cal`, `thm_xxx`), Section 3 generating-function identities and unimodular reality (`lemma_nyi_formal`, `lemma_nyi_analytic`, `thm_ipt1_repaired`, `cor_corr_repaired`, `lemma_go2`), and Section 4 curves (`C1`–`C5`, `Gamma32`, `Omega32`, `Omega43`), rational maps (`ratio32`, `ratio43`, `trig32`, `trig43`), reduced polynomials (`H32`, `H43`), and Vieta remark (`remark_kab1_vieta`).
- [`Case32.lean`](Papers/arxiv_1910_00278/Case32.lean): Möbius inversion invariance (`inv_mem_Gamma32_iff`), reality of `ratio32` on `Gamma32`, trigonometric range `[0, ∞)` on `Omega32 \ {-1}`, IVT positive-real root counting for `H32`, Theorem 8 (`thm_32`, `ndikubwayoSignConjectureAt_three_two`), repaired Lemma 7 (`lemma_kab1_repaired`), and density (`lemma_kab1_dense`).
- [`Case43Bounds.lean`](Papers/arxiv_1910_00278/Case43Bounds.lean): Rescaled `(4, 3)` generating-function decomposition, four-regime uniform tail bounds for `n ≥ 12`, monotonicity and surjectivity of `φ ↦ trig43 (2 * φ)` onto `(0, ∞)`, and full IVT positive-real root counting for `H43` (`H43_complex_root_mem_Ioi`, `H43_complex_root_eq_ofReal_trig43`).
- [`Case43.lean`](Papers/arxiv_1910_00278/Case43.lean): Theorem 10 (`thm_43`, `ndikubwayoSignConjectureAt_four_three`), range of `ratio43` on `{q ∈ Omega43 | q ^ 3 ≠ 1}` (`ratio43_image_Omega43`), modulus equivalence (`case43_modulus_ge_one_iff_cos`, `case43_angle_ineq_iff`), and repaired Lemma 9 (`lemma_kab_repaired`).
- [`Examples.lean`](Papers/arxiv_1910_00278/Examples.lean): General `(3, 2)` and `(4, 3)` root-locus theorems and concrete verification (`P_n ≠ 0`, `0 < P_n.natDegree`, nonempty root existence with `A(z) B(z) ≠ 0`, and zero-locus inclusion) for all four Section 5 examples (Examples 3–6: `n = 30, 70`; `n = 120, 200`; `n = 40, 70`; `n = 50, 150`), plus the parity-split equivalence for Conjecture 2.
- [`Errata.lean`](Papers/arxiv_1910_00278/Errata.lean) & `## Formalization Notes`: Documented statement discrepancies and compiling counterexamples.

## Upstream Reusable Modules

- `PaperLib.Analysis.Complex.TranConjecture`: Canonical `threeTermRecSeq`, `threeTermDenom`, `TranConjectureAt`, `ShapiroThreeTermConjectureAt`, `NdikubwayoSignConjectureAt`, and `NdikubwayoSignConjecture`.
- `PaperLib.Analysis.Complex.AnalyticZeroLimit.Basic` & `PaperLib.Analysis.Complex.AnalyticZeroLimit.Sokal`: Analytic zero-set `liminf` / `limsup` / `lim` and Sokal's theorem (`Theorem 1.5`).
- `PaperLib.RingTheory.Polynomial.QDiscriminant`: Universe-polymorphic $q$-discriminants, Ismail's $q$-derivative product formula, and quadratic/cubic/trinomial specializations.
