# LOCC protocols with bounded width per round optimize convex functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Debbie Leung, Andreas Winter, and Nengkun Yu,
*LOCC protocols with bounded width per round optimize convex functions*,
`arXiv:1904.10985v1` (20 April 2019; DOI: `10.1142/S0129055X21500136`).

All definitions, lemmas, theorems, corollaries, counterexamples, and non-vacuity
witnesses are formalized in `namespace Papers.arxiv_1904_10985` and proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s. Two source statements require mild extra hypotheses relative to their
literal wording (the rectangular dimension condition in Lemma 2 and the optimality
hypothesis used in the proof of Theorem 7); both are documented in
[Formalization Notes](#formalization-notes) with compiling counterexamples and
sharp repairs.

## Source & Attribution

- **Title**: *LOCC protocols with bounded width per round optimize convex functions*
- **Author(s)**: Debbie Leung, Andreas Winter, Nengkun Yu
- **Copyright**: Copyright © 2019 Debbie Leung, Andreas Winter, Nengkun Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1904.10985v1 (`arXiv:1904.10985v1`, 20 April 2019); DOI: https://doi.org/10.1142/S0129055X21500136
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

Every compiled definition, lemma, corollary, and theorem in
`main.tex` (`arXiv:1904.10985v1`) is mapped 1:1 below (all Lean symbols live
in `Papers.arxiv_1904_10985`).

| Source item (`main.tex`) | Lean declaration(s) | Module | Summary |
| :--- | :--- | :--- | :--- |
| Section 2 (`main.tex:322-446`) | `StateEnsemble`, `FineGrainedLOCC`, `FineGrainedLOCC.Terminates`, `FineGrainedLOCC.successProb`, `FineGrainedLOCC.prefixSuccessProb`, `FineGrainedLOCC.tendsto_prefixSuccessProb_successProb`, `FineGrainedLOCC.instrumentMap`, `FineGrainedLOCC.sum_trace_instrumentMap` | `LOCC.lean`, `Instrument.lean` | Multipartite quantum ensembles, fine-grained terminating LOCC protocols, prefix convergence, and trace-preserving LOCC quantum instruments. |
| Theorem 1 (`main.tex:452-464`) | `thm_main`, `thm_main_finite_depth` | `MainResults.lean`, `FirstMethod.lean` | State discrimination with exact success probability `t` using at most `2 d_loc^2` outcomes per measurement (arbitrary terminating depth in `thm_main`; finite depth `ℓ` and total width `≤ 2^ℓ d^{2ℓ}` in `thm_main_finite_depth`). |
| Lemma 2 (`main.tex:494-517`) | `matrix_sum_factorization`, `matrix_sum_square`, `matrix_sum_iff_card_le`, `matrix_sum_support_factorization`, `matrix_sum_counterexample` | `MatrixSum.lean` | Sharp rectangular matrix sum factorization (`|n| ≤ |m₁| + |m₂|`), square and support-restricted versions, and rectangular counterexample (see [Formalization Notes](#formalization-notes)). |
| Lemma 3 (`main.tex:652-657`) | `caratheodory_rn`, `caratheodory_finrank`, `caratheodory_affineSubspace` | `Convexity.lean` | Carathéodory's theorem in `ℝ^n`, finite-dimensional real vector spaces, and affine subspaces. |
| Theorem 4 (`main.tex:736-753`) | `thm_conv_slim`, `thm_conv_slim_successProb`, `thm_conv_slim_instrument` | `ConvSlim.lean` | Convex decomposition of any terminating fine-grained LOCC protocol into slim (`≤ d_loc^2` nonzero outgoing edges per vertex) protocols with identical tree structure, proportional edge CP maps, and matching edge maps, instruments, and success probability. |
| Corollary 5 (`main.tex:757-803`) | `barycentreDistSet`, `isClosed_barycentreDistSet`, `convex_barycentreDistSet`, `improved_caratheodory_rn`, `barycentreL1Set`, `ncard_support_le_of_mem_extremePoints_barycentreL1Set` | `Convexity.lean` | Improved Carathéodory theorem: `P(H; v)` is closed and convex, and its extreme points have support size `≤ n + 1` (finite and countable `ℓ¹` versions). |
| Lemma 6 (`main.tex:810-815`) | `extremal_povm_card_support_le`, `Cslib_POVM_extremal_card_support_le`, `extremal_countable_povm_ncard_support_le` | `POVMExtremal.lean` | Any extremal POVM on a `d`-dimensional Hilbert space has at most `d^2` nonzero elements (including a bridge to `Cslib.Quantum.POVM`). |
| Theorem 7 & convex optimization (`main.tex:846-871`) | `thm_mainb_convex`, `thm_mainb_ge`, `thm_mainb_ge_finite_depth`, `thm_mainb_optimal`, `thm_mainb_optimal_finite_depth`, `thm_mainb_exact_without_optimality_counterexample` | `MainResults.lean` | Slim LOCC protocols (`≤ d_loc^2` outcomes per measurement, total width `≤ d^{2ℓ}` for `ℓ` rounds) achieve at least `t` for any convex objective `F` on CPTP instruments or state discrimination, match `= t` when `P` is optimal, and need optimality for exact `= t` (see [Formalization Notes](#formalization-notes)). |
| Theorem 8 (`main.tex:880-911`) | `thm_shared_randomness` | `MainResults.lean` | Exact representation of an `n`-outcome LOCC instrument (input dimension `D₀`, output dimensions `Dᵢ`) as a finite convex combination of `R ≤ ∑ᵢ D₀² Dᵢ² - D₀² + 1` slim protocols. |
| Joint non-vacuity witness | `twoQubitEnsemble`, `twoQubitProtocol`, `twoQubit_joint_witness` | `MainResults.lean` | Concrete 2-party, 2-qubit ensemble (`|00⟩⟨00|, |11⟩⟨11|`) and 1-round computational-basis LOCC protocol jointly inhabiting the hypotheses of Theorems 1, 4, 7, and 8 with success probability `1`. |

## Module Structure

- `Papers/arxiv_1904_10985/MatrixSum.lean` — Lemma 2 and real dimensions of Hermitian and trace-one Hermitian matrix spaces.
- `Papers/arxiv_1904_10985/Convexity.lean` — Lemma 3, Corollary 5, integral/series convex-hull membership, and Krein–Milman convex-hull recovery.
- `Papers/arxiv_1904_10985/SparseDecomp.lean` — Finite and countable sparse convex decompositions of barycentre probability distributions.
- `Papers/arxiv_1904_10985/POVMExtremal.lean` — Lemma 6 and proportional sparse POVM decompositions (with `Cslib.Quantum.POVM` bridge).
- `Papers/arxiv_1904_10985/LOCC.lean` — Multipartite local operators, state ensembles, fine-grained LOCC protocols, termination, prefix convergence, and total-width bounds.
- `Papers/arxiv_1904_10985/DimensionCompress.lean` — Local dimension compression bounding every node's local dimensions by `d₀ j`.
- `Papers/arxiv_1904_10985/Instrument.lean` — Choi–Jamiołkowski isomorphism, trace-preserving instrument Choi affine space of real dimension `∑ D₀² Dᵢ² - D₀²`, and LOCC instruments.
- `Papers/arxiv_1904_10985/TreeSurgery.lean` — Trivial leaf protocol, subtrees, root gluing, and post-measurement ensembles.
- `Papers/arxiv_1904_10985/FirstMethod.lean` — Two-stage measurement equalization and compression yielding the finite-depth case of Theorem 1.
- `Papers/arxiv_1904_10985/ConvSlim.lean` — Theorem 4 via countable-product probability measures over local extremal POVM decompositions.
- `Papers/arxiv_1904_10985/MainResults.lean` — Theorem 8, Theorem 7 (and counterexample), Theorem 1 (full infinite- and finite-depth statement), and the 2-qubit joint non-vacuity witness.

## Formalization Notes

1. **Dimension condition in Lemma 2 (`main.tex:494-517`, `arXiv:1904.10985v1`).**
   The printed statement asks, for arbitrary matrices `X ∈ ℂ^{m₁ × n}` and `Y ∈ ℂ^{m₂ × n}` of the same width `n`, for matrices `C ∈ ℂ^{m₁ × n}` and `D ∈ ℂ^{m₂ × n}` satisfying `C √(Xᴴ X + Yᴴ Y) = X`, `D √(Xᴴ X + Yᴴ Y) = Y`, and `Cᴴ C + Dᴴ D = I_n`. The last equation requires the stacked block matrix `[C; D]` to be an isometry from `ℂ^n` into `ℂ^{m₁} ⊕ ℂ^{m₂}`, which is possible if and only if `n ≤ m₁ + m₂` (in the paper's proof on `main.tex:515`, adding a projector onto `ker(Xᴴ X + Yᴴ Y)` to `C` implicitly assumes enough row space).
   - **Counterexample**: `Papers.arxiv_1904_10985.matrix_sum_counterexample` proves that for `m₁ = Fin 1`, `m₂ = Fin 1`, `n = Fin 3`, and `X = 0`, `Y = 0`, no matrices `C, D` satisfy `Cᴴ C + Dᴴ D = 1`.
   - **Sharp repairs**: `Papers.arxiv_1904_10985.matrix_sum_iff_card_le` characterizes existence by `Fintype.card n ≤ Fintype.card m₁ + Fintype.card m₂`; `Papers.arxiv_1904_10985.matrix_sum_factorization` proves the full factorization under that condition; `Papers.arxiv_1904_10985.matrix_sum_square` proves the square case (`m₁ = m₂ = n`) unconditionally; and `Papers.arxiv_1904_10985.matrix_sum_support_factorization` proves an unconditional support-dimension factorization with intermediate dimension `r ≤ min(|n|, |m₁| + |m₂|)`, `B ∈ ℂ^{r × n}` satisfying `Bᴴ B = Xᴴ X + Yᴴ Y`, and `(C, D)` satisfying `C B = X`, `D B = Y`, `Cᴴ C + Dᴴ D = I_r`. Every application of Lemma 2 in the paper uses square matrices, so all downstream proofs go through unchanged.

2. **Optimality hypothesis for exact equality in Theorem 7 (`main.tex:846-867`, `arXiv:1904.10985v1`).**
   The printed statement asserts that if an LOCC protocol `P` distinguishes an ensemble `S` with success probability `t`, then there exists a slim LOCC protocol `P'` (`≤ d_loc^2` outcomes per measurement) achieving *the same* success probability `t`. However, the paper's own proof (`main.tex:861-864`) deduces `successProb(P') ≥ t` from linearity in Theorem 4 and concludes `successProb(P') ≤ t` *"by the optimality of the original protocol."* Without optimality, a non-optimal protocol can achieve a strictly interior success probability that no slim protocol matches with equality.
   - **Counterexample**: `Papers.arxiv_1904_10985.thm_mainb_exact_without_optimality_counterexample` exhibits a normalized 1-party, 1-dimensional 2-state ensemble (`m = 1, d₀ = ![1], n = 2`, priors `1/3` and `2/3`, both states equal to `1`) and a 1-round LOCC protocol `P` with `P.successProb S = 1/2`, and proves that (a) no 1-round slim protocol achieves `1/2`, and (b) no terminating slim protocol of any depth with non-increasing local dimensions (`dims v 0 ≤ 1`) achieves `1/2` (every such protocol achieves `1/3` or `2/3`).
   - **Sharp repairs**: `Papers.arxiv_1904_10985.thm_mainb_ge` and `Papers.arxiv_1904_10985.thm_mainb_ge_finite_depth` prove the unconditional bound `P'.successProb S ≥ P.successProb S` (and `thm_mainb_convex` proves `F(P') ≥ F(P)` for any convex function `F` on CPTP quantum instruments `cptpChoiSet`); `Papers.arxiv_1904_10985.thm_mainb_optimal` and `Papers.arxiv_1904_10985.thm_mainb_optimal_finite_depth` prove exact equality `P'.successProb S = P.successProb S` when `P` is optimal among terminating LOCC protocols.
   - **Non-optimal exact equality**: for non-optimal protocols, exact equality `= t` is obtained with width `≤ 2 d_loc^2` via Theorem 1 (`Papers.arxiv_1904_10985.thm_main`).

## Upstream Reuse

The formalization builds directly on `Mathlib` (matrix analysis, positive semidefinite matrices, `CFC.sqrt`, convexity, `convexHull`, `extremePoints`, Krein–Milman, Carathéodory, measure theory, and infinite product measures `Measure.infinitePi`) and bridges Lemma 6 directly to `Cslib.Quantum.POVM` (`Papers.arxiv_1904_10985.Cslib_POVM_extremal_card_support_le`).
