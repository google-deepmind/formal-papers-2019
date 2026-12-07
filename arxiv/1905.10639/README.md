# Covariant Differential Calculus Over Monoidal Hom-Hopf Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Covariant Differential Calculus Over Monoidal Hom-Hopf Algebras*
- **Author(s)**: Serkan Karaçuha
- **Copyright**: Copyright © 2019 Serkan Karaçuha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1905.10639 (`arXiv:1905.10639v1`); arXiv math.QA (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of Serkan Karaçuha, *Covariant Differential Calculus Over Monoidal Hom-Hopf Algebras* (`arXiv:1905.10639v1`, `main.tex`). All definitions, constructions, lemmas, propositions, theorems, and remarks in Sections 2–5 are proved in `namespace Papers.arxiv_1905_10639` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external axiomatized theorems and zero `sorry`s.

Reusable paper-independent background on monoidal Hom-algebras, monoidal Hom-coalgebras, monoidal Hom-Hopf algebras, Yau twists, Hom-modules, balanced Hom-tensors, Hom-comodules, covariant and bicovariant Hom-bimodules, Yetter–Drinfeld structures, finite duals `H^∘`, and Woronowicz braidings lives in `PaperLib/Algebra/MonoidalHomHopf/`.

Three minor formula discrepancies in `arXiv:1905.10639v1` (an index transposition in the dual coproduct formula for `Δ(X_l)` at `main.tex:620`, an extraneous `α` in the first expression for `Ad_L` in Lemma 5.5(2) at `main.tex:665`, and a missing `τ⁻¹` inside `B^t(Y ⊗ τ⁻¹(Z))` in Theorem 5.8(3) at `main.tex:756`) and two structural modeling clarifications (graded homogeneity in Definition 3.2 and `[Fintype ι]` in Proposition 4.7) are documented in [Formalization Notes](#formalization-notes), refuted by explicit counterexamples where applicable in `Papers.arxiv_1905_10639.Counterexamples`, and proved in sharp repaired form with all downstream results intact.

## Module Map

| Module | Paper Section | Key Declarations |
| --- | --- | --- |
| `Papers.arxiv_1905_10639.LeftCovariantFODC` | Section 2 (Defs 2.1–2.4, Remark 2.3, Prop 2.5) | `HomFODC`, `LeftCovariantHomFODC`, `IsLeftCovariantHomFODC`, `coactLeft_unique`, `leftCovariantHomFODC_tfae` |
| `Papers.arxiv_1905_10639.UniversalDC` | Section 3, pt. 1 (Defs 3.1–3.2) | `GradedMonoidalHomAlgebra`, `HomDC`, `HomDC.IsDifferentialHomIdeal` (with explicit graded homogeneity `homogeneous`), `HomDC.quotient`, `UniversalFODC`, `AugQuot`, `omegaOneEquiv` |
| `Papers.arxiv_1905_10639.UniversalDCForms` | Section 3, pt. 2 (higher forms & bimodule isos) | `BarPower`, `OmegaDeg`, `diffDeg`, `instHomBimoduleOmegaDeg`, `isHomBilinear_omegaOneEquiv`, `isHomBilinear_omegaOneFODCEquiv`, `balancedTensorOmegaEquiv` |
| `Papers.arxiv_1905_10639.UniversalDCEnvelope` | Section 3, pt. 3 (eqs. (3.1)–(3.3) & universal quotient) | `concatOmega`, `mulDeg`, `diffDeg_mulDeg`, `UniversalDC`, `instHomDCUniversalDC`, `universalDiff_monomialDC`, `hsmulRight_omegaMonomial_two`, `hsmulRight_omegaMonomial_three`, `hsmulRight_omegaMonomial_succ_succ`, `universalDCMorphism`, `isDifferentialHomIdeal_ker_universalDCMorphism`, `universalDCQuotientEquiv` |
| `Papers.arxiv_1905_10639.LeftCovariantHopfFODC` | Section 4.1, pt. 1 (Def 4.1, Remark 4.2, Ex. 4.3) | `LeftCovariantHopfFODC`, `UniversalHopfFODC`, `univOmega`, `universalHopfFODCMorphism` |
| `Papers.arxiv_1905_10639.HopfFODCCorrespondence` | Section 4.1, pt. 2 (eqs. (4.5)–(4.10), Prop 4.4) | `omega`, `omegaVal`, `span_hsmulLeft_omegaVal_eq_top`, `span_omegaVal_hsmulRight_eq_top`, `associatedRightHomIdeal`, `quotientHopfFODCEquiv`, `leftCovariantHopfFODC_rightHomIdeal_correspondence` |
| `Papers.arxiv_1905_10639.QuantumHomTangentSpace` | Section 4.2 (Def 4.5, Props 4.6–4.7, eqs. (4.11)–(4.17)) | `quantumHomTangentSpace`, `tangentPairing`, `tangentDualEquiv`, `twistMat`, `structFunc`, `barStructFunc`, `diff_eq_sum_bullet`, `tangent_hmul`, `comul_structFuncFD`, `comul_tangentFD` (repaired eq. (4.17)) |
| `Papers.arxiv_1905_10639.RightCovariantFODC` | Section 5.1 (Defs 5.1–5.2, eq. (5.18)) | `RightCovariantHomFODC`, `RightCovariantHopfFODC`, `eta`, `etaVal`, `rightCovariantHomFODC_tfae` |
| `Papers.arxiv_1905_10639.AdjointHomCoactions` | Section 5.2, pt. 1 (Lemma 5.5) | `adRightCoact`, `adRightCoact_eq`, `homRightComoduleAdjoint`, `adLeftCoact` (repaired Lemma 5.5(2)), `adLeftCoact_eq`, `homLeftComoduleAdjoint` |
| `Papers.arxiv_1905_10639.BicovariantFODC` | Section 5.2, pt. 2 (Def 5.3, Remark 5.4, Lemma 5.6) | `BicovariantHopfFODC`, `bicovariantBimoduleOfHopfFODC`, `coactRight_omegaVal`, `coactLeft_etaVal` |
| `Papers.arxiv_1905_10639.BicovariantFODCQuotients` | Section 5.2, pt. 3 (Prop 5.7) | `instBicovariantHopfFODCUniversalHopfFODC`, `isRightCovariantHopfFODC_iff_adRightCoact_invariant`, `isBicovariantHopfFODC_iff_adRightCoact_invariant` |
| `Papers.arxiv_1905_10639.QuantumHomLieAlgebra` | Section 5.3 (eqs. (5.19)–(5.21), Thm 5.8, Remark 5.9) | `homLieBracket`, `pairForm`, `fodcBraiding`, `transposeBraiding`, `homLieBracket_eq_adRight`, `homLieBracket_eq_hmul_sub_mul_transposeBraiding`, `homLieBracketMap_eq_zero_of_transposeBraiding_fixed`, `homLieBracket_jacobi_repaired`, `homLieBracket_jacobi_twistInv`, `homLieBracket_homJacobi_of_braiding_eq_comm` |
| `Papers.arxiv_1905_10639.Counterexamples` | Non-vacuity & counterexample witnesses | `joint_nonvacuity_bicovariant_quantumHomLie`, `nonvacuity_universalDC_witnessDual`, `counterexample_comul_tangentFD_literal`, `counterexample_adLeftCoact_literal_eq`, `counterexample_adLeftCoact_literal_lemma56`, `counterexample_theorem58_part3_literal` |

## Joint Non-Vacuity

`Papers.arxiv_1905_10639.joint_nonvacuity_bicovariant_quantumHomLie` and `Papers.arxiv_1905_10639.nonvacuity_universalDC_witnessDual` instantiate the full chain of hypotheses on the 6-dimensional Yau-twisted coordinate Hopf algebra `WitnessDualHopf := TwistedGroupDual ℚ (Equiv.Perm (Fin 3)) permAut3` (where `permAut3` is conjugation by the 3-cycle `(0 1 2)`) and its universal bicovariant Hom-FODC `WitnessDualFODC := UniversalHopfFODC ℚ WitnessDualHopf`. They prove simultaneously that:

- `WitnessDualHopf` is genuinely non-associative and non-cocommutative, with bijective antipode;
- `instHomDCUniversalDC ℚ WitnessDualHopf` is a nontrivial `HomDC` over `WitnessDualHopf` with nonzero universal differential `universalDiff ℚ WitnessDualHopf (universalι₀ ℚ WitnessDualHopf (TwistedGroupDual.delta permAut3 1)) ≠ 0`;
- `quantumHomTangentSpace ℚ WitnessDualHopf WitnessDualFODC` is finite-dimensional (dimension 5);
- the quantum Hom-Lie bracket `homLieBracket` is nonzero; and
- the transpose Woronowicz braiding `transposeBraiding` is strictly distinct from the flip operator.

## Formalization Notes

The notes below record modeling choices and minor factual discrepancies identified during formalization of Serkan Karaçuha, *Covariant Differential Calculus Over Monoidal Hom-Hopf Algebras* (`arXiv:1905.10639v1`, `main.tex`), together with Lean 4 counterexamples and repaired theorems proved under standard Lean axioms.

### 1. Index Transposition in the Dual Coproduct of Tangent Basis Functionals (Section 4.2, eq. (4.17), `main.tex:620`)

- **Source location**: `main.tex:620` (`arXiv:1905.10639v1`); see also the intermediate proof display at `main.tex:594`.
- **Literal statement**: With `γ'(ω_i) = ∑_j γ^i_j ω_j` (`main.tex:573`, formalized as `twistMat bC i j`), equation (4.17) (the second dual coproduct display at `main.tex:620`) writes
  $$\Delta(X_l) = X_j \otimes \gamma^k_l \bar{f}^j_k + \varepsilon \otimes \gamma^l_i X_i,$$
  transposing the upper and lower indices on `γ` in the second term (`γ^l_i` instead of `γ^i_l`, even though Proposition 4.7 eq. (4.15) at `main.tex:577` and the proof derivation at `main.tex:592` have `γ^i_l`).
- **Counterexample**: `Papers.arxiv_1905_10639.counterexample_comul_tangentFD_literal` (in `Papers/arxiv_1905_10639/Counterexamples.lean`) disproves the literal formula on `H = TwistedGroupDual ℚ (Equiv.Perm (Fin 3)) permAut3` (where `permAut3` is conjugation by the 3-cycle `(0 1 2)`, giving a non-symmetric twist matrix `γ`), `Γ = UniversalHopfFODC ℚ H`, and `l = s12`: the true coefficient `γ^i_{s12}` selects `X_{s01}`, whereas the transposed `γ^{s12}_i` selects `X_{s02}`.
- **Repaired theorem**: `Papers.arxiv_1905_10639.comul_tangentFD` proves
  $$\Delta(X_l) = \sum_j X_j \otimes \left(\sum_k \gamma^k_l \bar{f}^j_k\right) + \varepsilon \otimes \left(\sum_i \gamma^i_l X_i\right),$$
  matching Proposition 4.7 (`Papers.arxiv_1905_10639.tangent_hmul`).

### 2. Extraneous Twist in the First Formula for the Adjoint Left Hom-Coaction (Section 5.2, Lemma 5.5(2), `main.tex:665`)

- **Source location**: `main.tex:665` (`arXiv:1905.10639v1`), and downstream Lemma 5.6(2) (`main.tex:700`).
- **Literal statement**: Lemma 5.5(2) defines the adjoint left Hom-coaction `Ad_L : H → H ⊗ H` by the asserted equality
  $$\widetilde{Ad}_L(h) = \alpha(h_{11}) S(\alpha^{-1}(h_2)) \otimes \alpha(h_{12}) = \alpha^{-1}(h_1) S(h_{22}) \otimes \alpha(h_{21}).$$
  The first expression carries an extraneous `α` on `h_{11}`, so it does not equal the second expression when `α ≠ id`, nor does it satisfy Lemma 5.6(2) (`φ_L(η(h)) = (id ⊗ η)(Ad_L(h))`).
- **Counterexamples**: On `H = TwistedGroupAlgebra ℚ (Equiv.Perm (Fin 3)) permAut3` at `h = single (swap 0 1) 1`, `Papers.arxiv_1905_10639.counterexample_adLeftCoact_literal_eq` proves that the literal first formula (`adLeftCoactLiteral`) disagrees with the second formula (`adLeftCoactSecond`), and `Papers.arxiv_1905_10639.counterexample_adLeftCoact_literal_lemma56` proves that `adLeftCoactLiteral` fails Lemma 5.6(2) on `UniversalHopfFODC ℚ H`.
- **Repaired theorems**: `Papers.arxiv_1905_10639.adLeftCoact` defines `Ad_L(h) = h_{11} S(α^{-1}(h_2)) ⊗ α(h_{12})`, which agrees with the second formula (`Papers.arxiv_1905_10639.adLeftCoact_eq`), forms a left Hom-comodule structure (`Papers.arxiv_1905_10639.homLeftComoduleAdjoint`), and satisfies Lemma 5.6(2) (`Papers.arxiv_1905_10639.coactLeft_etaVal`).

### 3. Braiding Argument in the Quantum Hom-Jacobi Identity (Section 5.3, Theorem 5.8(3), `main.tex:756, 804–808`)

- **Source location**: `main.tex:756` and proof lines `804–808` (`arXiv:1905.10639v1`).
- **Literal statement**: Theorem 5.8(3) writes, for `X, Y, Z ∈ 𝒯_Γ` and `B^t(Y ⊗ Z) = ∑_i Z_i ⊗ Y_i`,
  $$[\tau(X), [Y, \tau^{-1}(Z)]] = [[X, Y], Z] - \sum_i [[X, \tau^{-1}(Z_i)], \tau(Y_i)].$$
  In line 804 of the proof, the identity `YZ = [Y, Z] + m_{H^∘}(B^t(Y ⊗ Z))` from Theorem 5.8(1) is applied to `Y τ^{-1}(Z)` as if `B^t(Y ⊗ τ^{-1}(Z))` were `(τ^{-1} ⊗ id)(B^t(Y ⊗ Z))`. Because `B^t` is Hom-linear (`B^t ∘ (τ ⊗ τ) = (τ ⊗ τ) ∘ B^t`) rather than commuting with `id ⊗ τ^{-1}`, the two expressions differ when `B^t` is nontrivial and `τ ≠ id`.
- **Counterexample**: `Papers.arxiv_1905_10639.counterexample_theorem58_part3_literal` (in `Papers/arxiv_1905_10639/Counterexamples.lean`) disproves the literal formula on `H = TwistedGroupDual ℚ (Equiv.Perm (Fin 3)) permAut3` and `Γ = UniversalHopfFODC ℚ H` at `X = Y = Z = X_{s01}`, where `B^t(X_{s01} ⊗ X_{s01}) = X_{s01} ⊗ X_{s01}` is a pure tensor (`Z_1 = Y_1 = X_{s01}`) yet `[τ(X), [Y, τ^{-1}(Z)]] ≠ [[X, Y], Z] - [[X, τ^{-1}(Z_1)], τ(Y_1)]`.
- **Repaired theorems**: `Papers.arxiv_1905_10639.homLieBracket_jacobi_repaired` and `Papers.arxiv_1905_10639.homLieBracket_jacobi_sum_repaired` prove the sharp quantum Hom-Jacobi identity for `B^t(Y ⊗ Z) = ∑_i Z_i ⊗ Y_i`:
  $$[\tau(X), [Y, Z]] = [[X, Y], \tau(Z)] - \sum_i [[X, Z_i], \tau(Y_i)],$$
  and `Papers.arxiv_1905_10639.homLieBracket_jacobi_twistInv` proves the equivalent `τ^{-1}(Z)` form using `B^t(Y ⊗ τ^{-1}(Z)) = ∑_i U_i ⊗ V_i`:
  $$[\tau(X), [Y, \tau^{-1}(Z)]] = [[X, Y], Z] - \sum_i [[X, U_i], \tau(V_i)].$$
  When `B` is the flip operator, this recovers the Hom-Jacobi identity of Remark 5.9 (`Papers.arxiv_1905_10639.homLieBracket_homJacobi_of_braiding_eq_comm`).

### 4. Graded Homogeneity in Differential Hom-Ideals (Section 3, Definition 3.2, `main.tex:178–180`)

- **Source location**: `main.tex:178–180` (`arXiv:1905.10639v1`).
- **Mathematical note**: Definition 3.2 specifies a differential Hom-ideal `I` of a differential calculus `(Γ, γ, d)` via closure under `γ`, `γ⁻¹`, two-sided multiplication, and `d(I) ⊆ I`, and states at `main.tex:180` that `Γ ⧸ I` inherits a `HomDC` grading `⨁_{n ≥ 0} (Γ_n + I) ⧸ I`. In general, an ungraded submodule `I` can contain a mixed-degree sum `x₁ + x₂ ∈ I` (`x₁ ∈ Γ₁`, `x₂ ∈ Γ₂`) with `x₁ ∉ I`, causing the quotient subspaces `(Γ_n).map I.mkQ` to intersect nontrivially and fail `DirectSum.IsInternal`.
- **Formalization**: `Papers.arxiv_1905_10639.HomDC.IsDifferentialHomIdeal` explicitly includes `homogeneous : I ≤ ⨆ n, I ⊓ 𝒢 n` so that `Papers.arxiv_1905_10639.HomDC.quotient` carries a canonical internal direct-sum grading. For every graded differential Hom-morphism `D`, the universal kernel `ker (universalDCMorphism D)` satisfies `homogeneous` automatically (`Papers.arxiv_1905_10639.isDifferentialHomIdeal_ker_universalDCMorphism`), yielding the universal quotient theorem (`Papers.arxiv_1905_10639.universalDCQuotientEquiv`) without extra hypotheses.

### 5. Finite Basis Assumption in Proposition 4.7 (`main.tex:571–579`)

- **Source location**: `main.tex:571–579` (`arXiv:1905.10639v1`); compare `main.tex:617` and `main.tex:722`.
- **Mathematical note**: Proposition 4.7 writes finite Einstein sums over dual bases `{X_i}_{i ∈ I}` of `𝒯_Γ` and `{ω_i}_{i ∈ I}` of `^{coH} Γ` (prior to stating finite-dimensionality of `𝒯_Γ` explicitly at `main.tex:617` and `main.tex:722`).
- **Formalization**: `Papers.arxiv_1905_10639.diff_eq_sum_bullet`, `Papers.arxiv_1905_10639.bullet_tangent_hmul`, and `Papers.arxiv_1905_10639.tangent_hmul` explicitly take `[Fintype ι]` (matching the finite-dimensionality assumption stated at `main.tex:617`) so that dual basis sums over `ι` are well-defined finite sums in Lean.
