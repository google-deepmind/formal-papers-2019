# Polynomial Linear System Solving with Errors by Simultaneous Polynomial Reconstruction of Interleaved Reed-Solomon Codes (`arXiv:1907.04401v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of E. Guerrini, R. Lebreton, and I. Zappatore, *Polynomial Linear System Solving with Errors by Simultaneous Polynomial Reconstruction of Interleaved Reed-Solomon Codes* (`arXiv:1907.04401v1`, 2019 IEEE International Symposium on Information Theory), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Overview & Scope

The paper studies the recovery of the unique reduced rational vector solution $y(x) = f(x) / g(x) \in K(x)^n$ (with $g(x)$ monic of degree $d_g$, $\deg f_i \le d_f$, and $\gcd(f_1, \dots, f_n, g) = 1$) of an $m \times n$ ($m \ge n$) full-column-rank polynomial linear system $A(x) y(x) = b(x)$ over a field $K$ from $L$ evaluations $(A(\alpha_\ell), b(\alpha_\ell))$ of which at most $e$ are corrupted by arbitrary errors.

All mathematical definitions, propositions, lemmas, theorems, and algorithms of `arXiv:1907.04401v1` (Sections 2–3), including the cited Kaltofen–Boyer baseline (Theorem 1) and the cited interleaved Reed–Solomon SPR results (`PaperLib`), are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Problem Formulation & Kaltofen–Boyer Baseline (Section 2, `main.tex:72-142`)**: existence and uniqueness of the reduced polynomial representation $(f, g)$ (Eqs. (1)–(2)), the Kaltofen–Boyer evaluation bound $L_{\mathrm{BK}} = d_f + d_g + 2e + t + 1$ (Eq. (3)), error and rank-drop locus analysis, error locator $\Lambda(x) = \prod_{\ell \in E}(x - \alpha_\ell)$, and unique reconstruction for the Kaltofen–Boyer key equations (Eq. (4), Theorem 1).
- **Simultaneous Polynomial Reconstruction & Prior-Work Bounds (Section 2, `main.tex:169-241`, `PaperLib`)**: imports `PaperLib/InformationTheory/Coding/InterleavedReedSolomon/{Basic,BKY,BMS}.lean` for the SPR instance predicate (Definition 1, `main.tex:169-180`), the SPR key-equation matrix (Eq. (5), `main.tex:198-204`), the BKY bound (Theorem 2, `main.tex:208-219`), and the BMS bound (Theorem 3, `main.tex:230-241`), bridging `glzKeyEqMatrix` at $d_g = 0$ directly to `Coding.sprKeyEquationMatrix` (Remark 1, `main.tex:186-195`).
- **GLZ Threshold, Pointwise Kernel Extraction & Key Equations (Section 3, `main.tex:282-415`)**: the reduced GLZ evaluation threshold $L_{\mathrm{GLZ}} = d_f + d_g + e + 1 + \lceil e / n \rceil$ (Eq. (6)) and proof that $L_{\mathrm{GLZ}} \le L_{\mathrm{BK}}$ (Remark 2), rank and kernel characterization of the local augmented matrices $[A_\ell \mid -b_\ell]$ (Eq. (7), Remark 3, Proposition 1, Eq. (8)) in both square ($m = n$) and rectangular ($m \ge n$) regimes, construction of the homogeneous key-equation matrix $M_y$ (Eq. (9)) of size $n L \times (n(d_f + e + 1) + d_g + e + 1)$, and construction of a deterministic error vector achieving $\dim \ker M_y = 1$ whenever $L \ge L_{\mathrm{GLZ}}$ (Lemma 1).
- **Probabilistic Recovery, Algorithm 1 & Rectangular Extension (Section 3, `main.tex:339-484`)**: Schwartz–Zippel polynomial vanishing bound proving $\Pr[\dim \ker M_y > 1] \le (d_g + e) / q$ and $\Pr[\dim \ker M_y = 1] \ge 1 - (d_g + e) / q$ over $\mathbb{F}_q$ (Theorem 4), pushforward of the bound to uniform black-box matrix-vector errors $(A_\ell, b_\ell)_{\ell \in E} \in (\mathrm{GL}_n(\mathbb{F}_q) \times \mathbb{F}_q^n)^E$ (Remark 4), soundness and success probability of Algorithm 1, and mixed-rank pushforward extension to general rectangular systems $m \ge n$ (`main.tex:482-484`). The SageMath numerical experiments in Section 4 (`main.tex:485-519`) are outside the formal scope.

## Module Map

| Source Location (`arXiv:1907.04401v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2, Eqs. (1)–(2) (`main.tex:72-90`) | `Papers/arxiv_1907_04401/LinearSystemSetup.lean` | `liftRatFuncMat`, `evalPolyMat`, `tupleGcd`, `IsTupleCoprime`, `IsReducedRationalSolution`, `existsUnique_reduced_rational_solution` |
| Section 2, Eqs. (3)–(4), Theorem 1 (`main.tex:97-142`) | `Papers/arxiv_1907_04401/LinearSystemSetup.lean` | `lBK`, `errorSet`, `rankDropSet`, `errorLocator`, `IsKaltSolution`, `kalt_boyer_solution_factorization`, `kalt_boyer_reconstruction` |
| Section 2, Definition 1 (`main.tex:169-180`) | `PaperLib/.../InterleavedReedSolomon/Basic.lean`, `Papers/arxiv_1907_04401/KeyEquations.lean` | `IsSPRInstance` |
| Section 2, Remark 1 & Eq. (5) (`main.tex:186-204`) | `Papers/arxiv_1907_04401/KeyEquations.lean` | `sprKeyEquationMatrix`, `glzKeyEqMatrix_eq_sprKeyEquationMatrix_of_dg_zero` |
| Section 2, Theorem 2 (`main.tex:208-219`) | `PaperLib/.../InterleavedReedSolomon/BKY.lean`, `Papers/arxiv_1907_04401/KeyEquations.lean` | `spr_bky_unique_kernel_prob_bound` |
| Section 2, Theorem 3 (`main.tex:230-241`) | `PaperLib/.../InterleavedReedSolomon/BMS.lean`, `Papers/arxiv_1907_04401/KeyEquations.lean` | `spr_bms_unique_kernel_prob_bound` |
| Section 3, Eq. (6), Remark 2 (`main.tex:282-301`) | `Papers/arxiv_1907_04401/KeyEquations.lean` | `lGLZ`, `le_lGLZ_iff`, `mul_sub_ge_of_lGLZ_le`, `lGLZ_le_lBK` |
| Section 3, Eqs. (7)–(8), Remark 3, Proposition 1 (`main.tex:308-338`) | `Papers/arxiv_1907_04401/KeyEquations.lean` | `augCoeffMat`, `rank_augCoeffMat_eq_of_square`, `rank_augCoeffMat_cases`, `kernel_generator_ratio_eq`, `extractedPointwiseSol`, `extractedPointwiseSol_eq_of_not_mem_errorSet` |
| Section 3, Eq. (9), Lemma 1 (`main.tex:359-415`) | `Papers/arxiv_1907_04401/KeyEquations.lean` | `IsGLZKeySolution`, `glzKeyEqMatrix`, `kerGlzKeyEqEquiv`, `glzErrorLocatorSolution`, `glzSpliceY`, `exists_finrank_ker_glzKeyEqMatrix_eq_one` |
| Section 3, Remark 4 (`main.tex:339-341`) | `Papers/arxiv_1907_04401/MainTheorem.lean` | `glz_blackbox_prob_bound` |
| Section 3, Theorem 4 (`main.tex:406-409, 450-458`) | `Papers/arxiv_1907_04401/MainTheorem.lean` | `glzTruncMatrix`, `finrank_ker_glzKeyEqMatrix_eq_one_iff_rank_trunc`, `glz_finset_card_bound`, `glz_unique_kernel_prob_bound` |
| Section 3, Algorithm 1 & Rectangular Extension (`main.tex:464-484`) | `Papers/arxiv_1907_04401/MainTheorem.lean` | `glzAlgorithmRecover`, `glzAlgorithmRecover_eq_some_of_finrank_eq_one`, `glzAlgorithmRecover_prob_success`, `glzRectangularY`, `glzRectangularY_eq_glzSpliceY`, `glz_rectangular_unique_kernel_prob_bound` |
| Concrete Witnesses | `Papers/arxiv_1907_04401/WitnessesAndErrata.lean` | `witness_reduced_sol`, `witness_lGLZ_lt_lBK`, `witness_finrank_eq_one`, `witness_algorithm_recovers`, `witness_degenerate_finrank_gt_one`, `witness_rectangular_mixed_rank_recovers`, `witness_prob_bound_instantiation`, `witness_rectangular_prob_bound_instantiation` |

## Source & Attribution

- **Title**: *Polynomial Linear System Solving with Errors by Simultaneous Polynomial Reconstruction of Interleaved Reed-Solomon Codes*
- **Author(s)**: E. Guerrini, R. Lebreton, I. Zappatore
- **Copyright**: Copyright © 2019 E. Guerrini, R. Lebreton, I. Zappatore (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1907.04401 (`arXiv:1907.04401v1`); DOI: https://doi.org/10.1109/ISIT.2019.8849582; 2019 IEEE International Symposium on Information Theory (ISIT)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
