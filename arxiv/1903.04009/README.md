# Subrearrangement-Invariant Function Spaces (`arXiv:1903.04009v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ben Wallis, *"Subrearrangement-invariant function spaces"*, `arXiv:1903.04009v2` (`math.FA`, submitted 2019, revised 2021), placed entirely inside `namespace Papers.arxiv_1903_04009` under `Papers/arxiv_1903_04009/`.

## Formalization Notes

The notes below record four minor statement discrepancies identified while formalizing Ben Wallis, *"Subrearrangement-invariant function spaces"* (`arXiv:1903.04009v2`, `main.tex`), together with compiling counterexamples on genuine carriers and the repairs used in `Papers/arxiv_1903_04009/`.

### 1. Omitted Monotonicity Axiom in Definition 2.1 (`main.tex:91–98`)

- **Source statement**: Definition 2.1 defines a function norm `\rho : \mathcal{M}_0^+(\Omega) \to [0, \infty]` by subadditivity, positive real homogeneity, and vanishing almost everywhere, without requiring monotonicity (`0 \le f \le g \implies \rho(f) \le \rho(g)`), and then forms a normed space of a.e.-equivalence classes via `\|f\|_X := \rho(|f|)`.
- **Note**: Without monotonicity, `\rho(|f + g|) \le \rho(|f| + |g|)` cannot be bounded by `\rho(|f|) + \rho(|g|)` in general, so `\|f\|_X := \rho(|f|)` need not satisfy the triangle inequality.
- **Counterexample (`Papers.arxiv_1903_04009.erratum1_counterexample_nat` in `FunctionSpaces.lean`)**: On `(\mathbb{N}, \mathrm{count})`, define `\rho(f) := 2 |f(0) - f(1)| + \sum_{n=0}^\infty f(n)` (taking `|f(0) - f(1)| := \infty` whenever `f(0) = \infty` or `f(1) = \infty`; formalized as `badPaperNorm`). Then `\rho` satisfies all three axioms of Definition 2.1, yet for `u = (1, 1, 0, \dots)` and `v = (1, -1, 0, \dots)` one has `\rho(|u|) = 2`, `\rho(|v|) = 2`, and `\rho(|u + v|) = 2 |2 - 0| + 2 = 6 > 2 + 2`.
- **Formalization**: Include monotonicity (`f \le g \implies \rho(f) \le \rho(g)`) in `FunctionNorm`, matching standard Banach/K\"othe function norm definitions (`[BS88]`). All function norms studied in the paper satisfy monotonicity.

### 2. Threshold Condition in Example 2.11 (`main.tex:210–214`)

- **Source statement**: In the proof of Example 2.11 for the nonatomic Schreier function norm `\rho_Y(f) = \sup_{\lambda(A) \le \sqrt{\inf A}} \int_A f(t)\,dt`, the text states that if `c \ge \sqrt{b}` then `\|\mathbf{1}_{(c, c + b]}\|_Y = b`.
- **Note**: Because `A = (c, c + b]` has `\inf A = c` and `\lambda(A) = b`, membership `A \in \mathcal{A}` requires `\lambda(A) \le \sqrt{\inf A}`, i.e., `b \le \sqrt{c}` (equivalently `c \ge b^2`), rather than `c \ge \sqrt{b}`.
- **Counterexample (`Papers.arxiv_1903_04009.erratum2_counterexample_schreier` in `SchreierSpace.lean`)**: Taking `b = 4` and `c = 2` satisfies `c \ge \sqrt{b}` (`2 \ge \sqrt{4}`), whereas `\|\mathbf{1}_{(2, 6]}\|_Y \le \sqrt{6} < 4`.
- **Formalization**: Replace `c \ge \sqrt{b}` with `c \ge b^2` (`norm_schreierIocIndicator_add_eq` in `SchreierSpace.lean`), under which `\|\mathbf{1}_{(c, c + b]}\|_Y = b` and the asymptotic ratio `b / \sqrt{b} = \sqrt{b} \to \infty` holds as stated.

### 3. Boundedness Hypothesis in Lemma 3.5 (`main.tex:308–313`)

- **Source statement**: Lemma 3.5 states that for every `p \in [1, \infty)`, `r \in (0, \infty)`, `W \in \mathbb{W}`, and measurable `f : (0, \infty) \to [0, \infty]` nondecreasing on `(0, r)` and vanishing outside `(0, r)`, there exists `s \in [0, r]` such that `\|f\|_G = (\int_0^s f(t + r - s)^p W(t)\,dt)^{1/p}`.
- **Note**: In the proof (`main.tex:342`), continuity of `b \mapsto \int_0^b f(t + r - b)^p W(t)\,dt` on `[0, r]` is invoked without assuming `f` is bounded on `(0, r)`. When `f(t) \to \infty` as `t \uparrow r`, the integral can jump downward at `b = 0` (`\int_0^0 = 0`) and fail to attain its supremum on `[0, r]`.
- **Counterexample (`Papers.arxiv_1903_04009.erratum3_garling_attainment_counterexample` in `GarlingSeparation.lean`)**: For `p = 1`, `r = 1`, `W(t) = (\sqrt{t} + t)^{-1} \in \mathbb{W}`, and `f(t) = (1 - t)^{-1/2}\mathbf{1}_{(0, 1)}(t)`, we have `f \in G_{W,1}(0, \infty)` with `\|f\|_G = \int_0^1 (1 - u)^{-1/2} u^{-1/2}\,du \le 4 < \infty`, while `\int_0^s f(t + 1 - s) W(t)\,dt < \|f\|_G` for every `s \in [0, 1]`.
- **Formalization**: Add boundedness of `f` on `(0, r)` (i.e., `M \in \mathbb{R}` with `f(t) \le \mathrm{ENNReal.ofReal}(M)` for `t \in (0, r)`) in `garling_monotone_support_attained` (`GarlingSeparation.lean`), while keeping the unconditional supremum formula in `garling_monotone_support_eq_iSup` (`GarlingSpaces.lean`). In Theorem 3.9 (`main.tex:396`), the test function `f_r(t) = (r + 1 - t)^{-1/2} \mathbf{1}_{(0, r)}(t)` is bounded by `1` on `(0, r)`, so the amended lemma applies directly.

### 4. Normalization Exponent in Lemma 4.2 (`main.tex:499–501`)

- **Source statement**: For `1 \le p < \infty`, `W \in \mathbb{W}`, and `K = \int_0^1 W(t)\,dt`, Lemma 4.2 states that `(\mathbf{1}_i / K)_{i=1}^\infty` (where `\mathbf{1}_i = \mathbf{1}_{(i-1, i]}`) is a normalized basic sequence in `G_{W,p}(0, \infty)` that 1-dominates the unit vector basis of `g(w, p)` with `w(i) = K^{-1} \int_{i-1}^i W(t)\,dt`.
- **Note**: Because `\|\mathbf{1}_i\|_G = (\int_0^1 W(t)\,dt)^{1/p} = K^{1/p}`, dividing `\mathbf{1}_i` by `K` yields `\|\mathbf{1}_i / K\|_G = K^{1/p - 1}` rather than `1` whenever `K \ne 1` and `p > 1`.
- **Counterexample (`Papers.arxiv_1903_04009.erratum4_char_rescaling_counterexample` in `GarlingCharacteristicBasis.lean`)**: For `W(t) = 2 t^{-1/2} \in \mathbb{W}` (so `K = \int_0^1 2 t^{-1/2}\,dt = 4`) and `p = 2`, we have `\|\mathbf{1}_1 / K\|_G = 1/2 \ne 1 = \|g_1\|_{g(w, 2)}`.
- **Formalization**: Normalize each characteristic vector by `K^{-1/p}`, i.e., `K^{-1/p} \mathbf{1}_i` (`garlingCharUnit` and `garlingCharBasis` in `GarlingCharacteristicVecs.lean` and `GarlingCharacteristicBasis.lean`), which satisfies `\|K^{-1/p} \mathbf{1}_i\|_G = 1` for all `1 \le p < \infty` and `W \in \mathbb{W}` and preserves all downstream arguments in Lemma 4.2, Theorem 4.3, and Corollary 4.5.

## Source & Attribution

- **Title**: *Subrearrangement-invariant function spaces*
- **Author(s)**: Ben Wallis
- **Copyright**: Copyright © 2019–2021 Ben Wallis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1903.04009v2 (`arXiv:1903.04009v2`); arXiv math.FA (submitted 2019-03-10, revised 2021-01-05)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

All compiled definitions, propositions, lemmas, theorems, corollaries, and examples from Sections 2–5 of `main.tex` are formalized with zero `sorry`s and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Four minor statement discrepancies in `main.tex` are documented with compiling counterexamples on genuine carriers and adjusted formulations in `## Formalization Notes`; every downstream theorem in Sections 2–5 is proved in full under the amended definitions.

## Module Overview

- `Papers/arxiv_1903_04009/MeasureIso.lean` — Measure isomorphisms (`MeasureIso`), strictly increasing measure isomorphisms (`MOIso`, Section 2 Definition 2.5), Lebesgue subspaces on `\mathbb{R}` and `[-\infty, \infty]`, and bijective measure-isomorphism lemmas (Section 5 Propositions 5.1–5.2).
- `Papers/arxiv_1903_04009/MOClassification.lean` — Initial segments of prescribed measure (Section 5 Proposition 5.3), monotone measure-preserving transformations (Section 5 Lemma 5.4), `\mathbb{MO}`-isomorphism normal forms on finite-measure Lebesgue subsets of `[-\infty, \infty]` and `(0, \infty)` (Section 3 Proposition 3.8), and Ryff-type support measure isomorphisms on `(\mathbb{N}, \mathrm{count})` (Section 5 Proposition 5.5).
- `Papers/arxiv_1903_04009/FunctionSpaces.lean` — Function norms (`FunctionNorm`), function spaces (`FunctionSpace`), distribution functions and equimeasurability, rearrangement-invariance, subrearrangement-invariance, essential (sub)rearrangement-invariance (Section 2 Definitions 2.1, 2.3, 2.6; Propositions 2.9–2.10), and the Note 1 monotonicity counterexample (`erratum1_counterexample_nat`).
- `Papers/arxiv_1903_04009/SchreierSpace.lean` — The nonatomic Schreier function space `Y` on `(0, \infty)`, proof that `Y` is a Banach space failing essential subrearrangement-invariance (Section 2 Example 2.11), and the Note 2 interval-norm counterexample (`erratum2_counterexample_schreier`).
- `Papers/arxiv_1903_04009/GarlingSeqSpace.lean` — Garling sequence spaces `g(w, p)` and their `\mathbb{MO}`-isomorphism norm characterization (Section 3 Proposition 3.1).
- `Papers/arxiv_1903_04009/GarlingSeqBasis.lean` — Canonical unit vector Schauder basis of `g(w, p)` and basic estimates.
- `Papers/arxiv_1903_04009/GarlingSeqBlocks.lean` — Normalized block basic sequences `(1 + \varepsilon)`-equivalent to `\ell_p` in `g(w, p)` (`[AAW18]` Section 3).
- `Papers/arxiv_1903_04009/GarlingSeqNonSymm.lean` — Proof that the canonical basis of `g(w, p)` is 1-unconditional and 1-subsymmetric but not symmetric (Section 3, citing `[Ga68]`, `[AAW18]`, `[AALW18]`).
- `Papers/arxiv_1903_04009/GarlingSpaces.lean` — Garling weight class `\mathbb{W}` (Section 3 Definition 3.2, Remark 3.3), Garling function spaces `G_{W,p}(0, \infty)`, subrearrangement-invariance (Section 3 Proposition 3.4), Banach completeness (Section 4 Proposition 4.1), layer-cake and measure-preserving integral identities (Section 3 Proposition 3.6, Corollary 3.7), and the unconditional monotone-support supremum identity (Section 3 Lemma 3.5).
- `Papers/arxiv_1903_04009/GarlingSeparation.lean` — Monotone-support attainment under boundedness on `(0, r)` (Section 3 Lemma 3.5) and the Note 3 unbounded-function attainment counterexample (`erratum3_garling_attainment_counterexample`).
- `Papers/arxiv_1903_04009/GarlingNonRI.lean` — Proof that `G_{W,1}(0, \infty)` with `W(t) = (t + 1)^{-1/2}` fails to admit an equivalent rearrangement-invariant norm (Section 3 Theorem 3.9).
- `Papers/arxiv_1903_04009/SequenceBases.lean` — Unconditional, symmetric, and subsymmetric Schauder basis predicates and sequence-space function norms (Section 2 Remark 2.2).
- `Papers/arxiv_1903_04009/SequenceUniformBounds.lean` — Uniform equivalence constants for 1-symmetric and 1-subsymmetric bases (`[LT77]` Proposition 3.a.2).
- `Papers/arxiv_1903_04009/SequenceBlockProj.lean` — 2-complementability of constant-coefficient block subspaces for 1-subsymmetric bases (`[LT77]` Proposition 3.a.4).
- `Papers/arxiv_1903_04009/SequenceSymmetry.lean` — Characterizations of (1-)symmetry and (1-)subsymmetry via (essential) (sub)rearrangement-invariance on `(\mathbb{N}, \mathrm{count})` (Section 2 Propositions 2.7–2.8).
- `Papers/arxiv_1903_04009/GarlingCharacteristicVecs.lean` — Unit-interval characteristic functions `\mathbf{1}_i = \mathbf{1}_{(i-1, i]}` in `G_{W,p}(0, \infty)` and interval-gluing `\mathbb{MO}`-isomorphisms.
- `Papers/arxiv_1903_04009/GarlingCharacteristicBasis.lean` — Normalized characteristic basic sequence `(K^{-1/p} \mathbf{1}_i)_{i=1}^\infty` in `G_{W,p}(0, \infty)` (Section 4 Lemma 4.2) and the Note 4 rescaling counterexample (`erratum4_char_rescaling_counterexample`).
- `Papers/arxiv_1903_04009/GarlingGeometry.lean` — Existence of `(1 + \varepsilon)`-equivalent block `\ell_p` basic sequences in `[\mathbf{1}_i]_{i=1}^\infty` (Section 4 Theorem 4.3), `(1 + \varepsilon)`-isomorphic copies of `\ell_p` inside `G_{W,p}(0, \infty)`, and nonreflexivity of `G_{W,1}(0, \infty)` (Section 4 Corollary 4.5).

## Source-to-Lean Correspondence

| Compiled source item (`main.tex`) | Primary Lean declaration(s) in `Papers.arxiv_1903_04009` |
|:--- |:--- |
| Definition 2.1 (`main.tex:91`) | `FunctionNorm`, `FunctionSpace`, `erratum1_counterexample_nat` |
| Remark 2.2 (`main.tex:102`) | `seqFunctionNorm`, `seqFunctionSpaceEquiv` |
| Definition 2.3 (`main.tex:112`) | `FunctionNorm.IsRearrangementInvariant`, `IsEssentiallyRearrangementInvariantNorm` |
| Definition 2.5 (`main.tex:123`) | `MOIso` |
| Definition 2.6 (`main.tex:129`) | `FunctionNorm.IsSubrearrangementInvariant`, `IsEssentiallySubrearrangementInvariantNorm` |
| Proposition 2.7 (`main.tex:139`) | `isRearrangementInvariant_seqFunctionNorm_iff`, `isEssentiallyRearrangementInvariantNorm_seqFunctionNorm_iff` |
| Proposition 2.8 (`main.tex:145`) | `isSubrearrangementInvariant_seqFunctionNorm_iff`, `isEssentiallySubrearrangementInvariantNorm_seqFunctionNorm_iff` |
| Proposition 2.9 (`main.tex:179`) | `mpt_equimeasurable` |
| Proposition 2.10 (`main.tex:183`) | `FunctionNorm.IsRearrangementInvariant.isSubrearrangementInvariant`, `FunctionNorm.IsRearrangementInvariant.isSubrearrangementInvariantNorm` |
| Example 2.11 (`main.tex:195`) | `schreierFunctionNorm`, `instCompleteSpaceSchreierFunctionSpace`, `not_isEssentiallySubrearrangementInvariantNorm_schreierFunctionNorm`, `norm_schreierIocIndicator_add_eq`, `erratum2_counterexample_schreier` |
| Proposition 3.1 (`main.tex:237`) | `GarlingSeqSpace`, `garlingSeqMOExpr_eq_garlingSeqNorm`, `isSubrearrangementInvariant_garlingSeqFunctionNorm`, `not_isEssentiallyRearrangementInvariantNorm_garlingSeqFunctionNorm` |
| Definition 3.2 (`main.tex:255`) | `IsGarlingWeight`, `garlingFunctionNorm`, `GarlingSpace` |
| Proposition 3.4 (`main.tex:280`) | `garlingFunctionNorm_isSubrearrangementInvariant` |
| Lemma 3.5 (`main.tex:308`) | `garling_monotone_support_eq_iSup`, `garling_monotone_support_attained`, `erratum3_garling_attainment_counterexample` |
| Proposition 3.6 (`main.tex:318`) | `distribution_lintegral`, `distribution_integral_eq`, `integrable_iff_integrableOn_distribution` |
| Corollary 3.7 (`main.tex:323`) | `lintegral_comp_measurePreserving`, `setLIntegral_comp_measurePreserving` |
| Proposition 3.8 (`main.tex:336`) | `exists_null_moIso_Icc`, `exists_null_moIso_Icc_ereal`, `exists_null_moIso_Ioo`, `exists_null_moIso_posReal` |
| Theorem 3.9 (`main.tex:396`) | `isGarlingWeight_garlingSepWeight`, `not_isEssentiallyRearrangementInvariantNorm_garlingSep`, `not_isRearrangementInvariant_garlingSep` |
| Proposition 4.1 (`main.tex:455`) | `instCompleteSpaceGarlingSpace` |
| Lemma 4.2 (`main.tex:499`) | `garlingCharBasis`, `isNormalized_garlingCharBasis`, `isOneUnconditional_garlingCharBasis`, `isMonotone_garlingCharBasis`, `isOneSubsymmetric_garlingCharBasis`, `norm_garlingSeqBasis_le_norm_sum_garlingCharUnit`, `norm_sum_const_garlingCharUnit`, `erratum4_char_rescaling_counterexample` |
| Theorem 4.3 (`main.tex:602`) | `exists_garlingChar_blockBasicSeq_lp` |
| Corollary 4.5 (`main.tex:635`) | `exists_subspace_quasiIsomorphic_lp_garlingSpace`, `not_reflexiveSpace_garlingSpace_one` |
| Proposition 5.1 (`main.tex:643`) | `moIsoOfBijectiveMonotoneMeasurePreserving` |
| Proposition 5.2 (`main.tex:669`) | `exists_null_bijective_of_surjective_monotone_measurePreserving`, `exists_null_bijective_of_surjective_monotone_measurePreserving_ereal` |
| Proposition 5.3 (`main.tex:683`) | `exists_initialSegment_measure_eq`, `exists_initialSegment_measure_eq_ereal` |
| Lemma 5.4 (`main.tex:698`) | `moTransformation`, `moTransformation_monotone`, `moTransformation_measurePreserving`, `moTransformationExt`, `moTransformationExt_lipschitz` |
| Proposition 5.5 (`main.tex:723`) | `exists_measureIso_supp_of_equimeasurable_tendsto_zero` |
