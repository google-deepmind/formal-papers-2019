# Formalization of *Purity results for some arithmetically defined measures*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peter J. Grabner, *Purity results for some arithmetically defined measures* (`arXiv:1908.09023v3`).

## Formalization Notes

Every discrepancy uncovered during formalization is localized and repairable while preserving the main theorems of the paper. Full source line citations, counterexamples, and amended theorems are detailed below; briefly:

1. **Section 3, Equations (5) and (9)**: Prefix cylinder counting equals `v_Iᵀ M_w M^{n - |w|} v_T` for accepting walks generally and for recognized words under determinism (`exists_primitive_card_recognizedFinsetOfLen_ne_acceptingWalks`); converse language primitivity requires trimming (`exists_isPrimitiveLanguage_not_isIrreducible_transitionMatrixReal`).
2. **Section 3 (`Sofic.tex:355-356`)**: `μ_I^+ ≪ μ^+|_{K_I^+}` holds generally, while reverse absolute continuity requires right-resolvingness or `I = V` (`exists_primitive_not_absolutelyContinuous_comap_parryMeasure_initialMeasure`).
3. **Section 5, Lemma 1**: General non-stationary coordinate series require tail triviality rather than ergodicity alone (`exists_ergodic_coordinate_series_not_isPureRealMeasure`); both tail-trivial coordinate series and the stationary geometric series `φ^+` are proved pure.
4. **Section 5, Lemma 3**: The case `L_0 \ {[]} = ∅` can still have `K_0^+ ≠ ∅` (`exists_pisot_zeroExpansionWords_empty_zeroExpansionShift_nonempty`); defining carry states directly via bounded algebraic integers removes the restriction.
5. **Section 6, Theorem 4 & Remark 4**: `ψ̂_n(m) = ν̂(z β^{n+1})` (not `ν̂(z β^n)`), with identical `n → ∞` limit; ergodicity of `(𝕋^r, B, ψ)` uses primitivity.
6. **Section 7, Example 1 & Figure 1**: The quoted atom masses belong to `ν_I` rather than `ν` (which must satisfy `ν({1}) = ν({φ⁻¹})` by shift invariance), and the `5`-state subgraph in Figure 1 omits carry edges `(3,1)↦0, (4,2)↦0` needed for `[1,-1,0,-1,-1]`.
7. **Section 7, Example 2 & Figure 2**: `ν_I` equals Lebesgue measure on `[0, 1]`, while stationary `ν` has a piecewise-constant two-value density (`erdosMeasure_goldenMeanAutomaton_ne_volume_restrict`).
8. **Section 7, Example 4 & Figure 3**: `0.0608424… + 0.0208583… i` is `ν̂(1) = ν̂(φ)` rather than `lim_{n→∞} ν̂(φ^n) = ψ̂(1, 0)`, though `Re(ψ̂(1, 0)) > 0.0015 > 0` still implies singularity.

The entries below record verified mathematical discrepancies in Peter J. Grabner, *Purity results for some arithmetically defined measures* (`Sofic.tex`, `arXiv:1908.09023v3`), together with the corresponding Lean counterexamples and amended statements in `Papers.arxiv_1908_09023`. All eight items are localized discrepancies; every main theorem and conclusion of the paper holds once stated and proved in amended form.

### 1. Automaton Determinism in Prefix-Frequency Limit and State Trimming (Section 3, Equations (5) and (9); `Sofic.tex:261-317`)

- **Source statement**: `Sofic.tex:285-289` writes `#([ε_1, …, ε_k] ∩ L_n) = v_Iᵀ M_{ε_1} ⋯ M_{ε_k} M^{n-k} v_T` and Equations (5) and (9) (`Sofic.tex:261-267`, `Sofic.tex:312-317`) equate the limit of `#([ε_1, …, ε_k] ∩ L_n) / #L_n` with `μ_I^+([ε_1, …, ε_k])`. Also `Sofic.tex:290-291` asserts that primitivity of the language `L` is equivalent to primitivity of the transition matrix `M`.
- **Note**:
  - `v_Iᵀ M_{ε_1} ⋯ M_{ε_k} M^{n-k} v_T` counts accepting *walks* of length `n` whose labels begin with `ε_1 ⋯ ε_k`, which equals `#([ε_1, …, ε_k] ∩ L_n)` when distinct accepting walks trace distinct words (e.g., for deterministic automata), but can strictly exceed `#([ε_1, …, ε_k] ∩ L_n)` in non-deterministic automata.
  - Adding unreachable or non-coaccessible states leaves `recognizedLanguage A` unchanged while making `transitionMatrixReal A` reducible.
- **Formal verification & repair**:
  - Counterexamples: `ShiftMeasures.lean`: `exists_primitive_card_recognizedFinsetOfLen_ne_acceptingWalks` exhibits a `3`-state primitive non-deterministic automaton over `{0, 1}` whose recognized-word prefix ratio converges to `1 / 2` while `(initialMeasure A).real (initialCylinder A [0]) = 2 / 3`. `ShiftMixing.lean`: `exists_isPrimitiveLanguage_not_isIrreducible_transitionMatrixReal` constructs a `2`-state automaton with primitive recognized language `{0}^*` and reducible transition matrix `1`.
  - Amended theorems: `AutomataShifts.lean`: `vecMul_wordMatrixReal_mul_pow_dotProduct_terminalVec`, `IsDeterministicAutomaton.vecMul_wordMatrixReal_mul_pow_eq_card_filter`, `isPrimitiveLanguage_recognizedLanguage_of_isPrimitive`; `ShiftMeasures.lean`: `tendsto_acceptingPrefixWalk_ratio_initialMeasure` and `IsDeterministicAutomaton.tendsto_recognizedFinsetOfLen_initialMeasure`.

### 2. One-Sided Equivalence of `μ_I^+` and `μ^+|_{K_I^+}` (Section 3, `Sofic.tex:355-356`)

- **Source statement**: `Sofic.tex:355-356` states that *"The measures `μ_I^+` and `μ^+|_{K_I^+}` (restriction to `K_I^+`) are equivalent."*
- **Note**: While `μ_I^+ ≪ μ^+|_{K_I^+}` holds for every irreducible automaton with `I ≠ ∅`, the reverse absolute continuity `μ^+|_{K_I^+} ≪ μ_I^+` fails in general for non-right-resolving automata when `I ≠ V`. (It holds whenever `A` is right-resolving or `I = V`.)
- **Formal verification & repair**:
  - Counterexample: `ShiftMixing.lean`: `exists_primitive_not_absolutelyContinuous_comap_parryMeasure_initialMeasure` constructs a `4`-state primitive non-right-resolving automaton over `{0, 1}` with `I = {0, 1}` where `¬ (parryMeasure A).comap (inclInitial A) ≪ initialMeasure A`.
  - Amended theorems: `ShiftMixing.lean`: `absolutelyContinuous_initialMeasure_comap_parryMeasure`, `IsRightResolving.absolutelyContinuous_comap_parryMeasure_initialMeasure`, `absolutelyContinuous_comap_parryMeasure_initialMeasure_of_initial_eq_univ`; `ErdosMeasures.lean`: `absolutelyContinuous_initialErdosMeasure_erdosMeasure`.

### 3. Non-Stationary Coordinate-Series Jessen–Wintner Lemma (Section 5, Lemma 1; `Sofic.tex:490-521`)

- **Source statement**: Lemma 1 (`Sofic.tex:490-502`) asserts that if `K^+ ⊂ A^ℕ` is equipped with a shift-invariant *ergodic* probability measure `μ`, and `X = ∑_{n=1}^∞ X_n` converges `μ`-almost everywhere where `X_n` depends only on the `n`-th coordinate, then `X_*(μ)` is pure (purely discrete, purely singular continuous, or absolutely continuous). The proof (`Sofic.tex:515-520`) claims `X^{-1}(D)` and `X^{-1}(S)` are shift-invariant.
- **Note**: When `X_n = f_n ∘ π_n` depends explicitly on `n`, `X(σ x)` need not be a single-point affine or tail-measurable function of `X(x)`, so `X^{-1}(D)` and `X^{-1}(S)` are generally not shift-invariant under ergodicity alone.
- **Formal verification & repair**:
  - Counterexample: `JessenWintner.lean`: `exists_ergodic_coordinate_series_not_isPureRealMeasure` constructs an ergodic shift-invariant probability measure on `{0, 1, 2}^ℕ` (via a period-`2` skew-doubling map) and an everywhere-convergent coordinate series whose pushforward is `(1 / 2) • δ₀ + (1 / 2) • Leb|_{[0,1]}`, which is not pure.
  - Amended theorems: `JessenWintner.lean`: `isPureRealMeasure_map_tsum_of_isTailTrivial` (purity for arbitrary coordinate series under tail triviality `IsTailTrivial`, satisfied by every primitive Parry measure via `isTailTrivial_shiftPlus` in `ShiftMixing.lean`), and `isPureRealMeasure_map_geometric_of_ergodic` (purity for the geometric series `φ^+` under ergodicity alone, proving Theorem 1 faithfully in `ErdosMeasures.lean`).

### 4. Non-Empty Word Assumption in Zero-Expansion Carry Automaton (Section 5, Lemma 3; `Sofic.tex:579-585`)

- **Source statement**: The proof of Lemma 3 (`Sofic.tex:579-585`) assumes *"that `L_0 ≠ ∅`; otherwise the assertion is trivial"* and defines the state set `E` solely from suffixes of finite non-empty words in `L_0`.
- **Note**: Here `L_0 = {w ∈ A^* | ∑_{k=1}^{|w|} w_k β^{-k} = 0}` having no *non-empty* words does not make `K_0^+` empty or trivial: parity forbids non-empty finite zero-valuation words in `{ -1, 1 }^*` for base `β = 2`, yet `1/2 - ∑_{k=2}^∞ 1/2^k = 0` yields `K_0^+ ≠ ∅`.
- **Formal verification & repair**:
  - Counterexample: `Purity.lean`: `exists_pisot_zeroExpansionWords_empty_zeroExpansionShift_nonempty` witnesses `β = 2`, `A = {-1, 1}`, empty non-trivial `L_0 \ {[]}`, and `x = (1, -1, -1, …) ∈ K_0^+`.
  - Amended theorem: `Purity.lean`: `exists_automaton_zeroExpansion` builds the finite deterministic carry automaton unconditionally from all bounded algebraic integers `-∑_{k < m} c_k β^k ∈ [-M/(β-1), M/(β-1)]`.

### 5. Index Shift in Truncated Torus Fourier Coefficients and Primitivity for Toral Ergodicity (Section 6, Theorem 4 & Remark 4; `Sofic.tex:804-811`, `Sofic.tex:831-832`)

- **Source statement**: In the proof of Theorem 4 (`Sofic.tex:804-811`), `Φ_n` sums from `k = -n` to `∞` and `Sofic.tex:810` writes `ψ̂_n(m_0, …, m_{r-1}) = ν̂(z β^n)`. In Remark 4 (`Sofic.tex:815-833`, specifically `Sofic.tex:831-832`), ergodicity of `(𝕋^r, B, ψ)` is stated alongside `B`-invariance.
- **Discrepancy & repair**:
  - Because `φ^+` sums from `k = 1`, aligning index `k = -n` with `k = 1` shifts by `σ^{-(n+1)}`, giving `ψ̂_n(m) = ν̂(z β^{n+1})` (`torusFourierCoeff_map_torusMapTrunc` in `FourierTorus.lean`); the `n → ∞` limit `lim_{k→∞} ν̂(z β^k) = ψ̂(m)` is unchanged (`tendsto_measureFourier_erdosMeasure_pisotLinearComb_mul_pow`).
  - `B`-invariance of `ψ` holds for any irreducible automaton (`measurePreserving_pisotToralMap_torusMeasure`), while ergodicity uses primitivity of `M` (`ergodic_pisotToralMap_torusMeasure`).

### 6. Example 1 Atom Probabilities (`ν_I` vs `ν`) and Missing Carry Edges (Section 7, Example 1 & Figure 1; `Sofic.tex:880-886`, `Sofic.tex:896-898`)

- **Source statement**: For base `β = (1+√5)/2` and `γ^3 = γ^2 + 2`, `Sofic.tex:880-886` writes `ν({0}) = 1/γ^2`, `ν({±1}) = (1/γ - 1/γ^2)/2`, and `ν({±1/β}) = 1/γ^3`. The caption of Figure 1 (`Sofic.tex:896-898`) calls the automaton *"The automaton recognising all expansions of `0` in base `(1+√5)/2` with digits `{0, ±1}`"*.
- **Discrepancies**:
  1. The listed atom probabilities are those of `initialErdosMeasure` `ν_I` (with uniform initial state set `I = Fin 5`), not the stationary Parry pushforward `erdosMeasure` `ν`: for `zeroGoldenSubgraph`, `ν({0}) = γ^3 / (γ^3 + 4) ≠ 1 / γ^2` and `ν({±1}) = ν({±φ⁻¹}) = 1 / (γ^3 + 4)`. Moreover, shift invariance of `parryMeasure` forces `ν({1}) = ν({φ⁻¹})` on *any* irreducible automaton over `{-1, 0, 1}` whose valuation range is `{0, ±1, ±φ⁻¹}` (`(φ^+)⁻¹({1}) = (σ^+)⁻¹((φ^+)⁻¹({φ⁻¹}))`).
  2. The `5`-state subgraph `zeroGoldenSubgraph` shown in Figure 1 (with Perron root `γ^3 = γ^2 + 2`) omits the carry transitions `(3, 1) ↦ 0` and `(4, 2) ↦ 0` between nonzero carry states `{±1, ±φ⁻¹}`: the `5`-periodic expansion `[1, -1, 0, -1, -1]^ω` sums to `0` in base `φ` (`zeroExpansionShift`) and is recognized by `zeroGoldenCarrySCC` (whose Perron root `γ_T^3 = γ_T^2 + γ_T + 1` strictly exceeds `γ`), but is not recognized by `zeroGoldenSubgraph`.
- **Formal verification & repair**: `ZeroGoldenExample.lean`: `initialErdosMeasure_zeroGoldenSubgraph_singleton_*`, `erdosMeasure_zeroGoldenSubgraph_singleton_*`, `erdosMeasure_zeroGoldenSubgraph_singleton_zero_ne`, `forall_erdosMeasure_phi_atom_ratios_impossibility`, `zeroGoldenCounterSeq_mem_zeroExpansionShift`, `zeroGoldenCounterSeq_mem_oneSidedShift_carrySCC`, `zeroGoldenCounterSeq_notMem_oneSidedShift_subgraph`, and `perronEigenvalue_zeroGoldenSubgraph_lt_carrySCC`.

### 7. Example 2: Initial Uniform Measure vs Stationary Parry Density on Golden Mean Shift (Section 7, Example 2 & Figure 2; `Sofic.tex:907-908`)

- **Source statement**: For the golden-mean shift (digits `{0, 1}` with no consecutive `1`s, Figure 2) and `β = (1+√5)/2`, `Sofic.tex:907-908` states *"Then the measure `φ^+(μ^+)` is Lebesgue measure on `[0, 1]`."*
- **Note**: With initial state `I = {0}`, `initialErdosMeasure goldenMeanAutomaton φ` (`ν_I`) equals Lebesgue measure restricted to `[0, 1]`, whereas the stationary Parry pushforward `erdosMeasure goldenMeanAutomaton φ` (`ν`) has the piecewise-constant density `φ^3 / (φ^2 + 1)` on `[0, φ⁻¹]` and `φ^2 / (φ^2 + 1)` on `(φ⁻¹, 1]`, and differs strictly from `volume.restrict (Set.Icc 0 1)`.
- **Formal verification & repair**: `BernoulliExamples.lean`: `initialErdosMeasure_goldenMeanAutomaton_eq_volume_restrict`, `erdosMeasure_goldenMeanAutomaton_eq_withDensity`, `absolutelyContinuous_erdosMeasure_goldenMeanAutomaton`, and `erdosMeasure_goldenMeanAutomaton_ne_volume_restrict`.

### 8. Example 4 Numerical Value `ν̂(1) = ν̂(φ)` vs `lim_{n→∞} ν̂(φ^n)` (Section 7, Example 4 & Figure 3; `Sofic.tex:939-944`)

- **Source statement**: `Sofic.tex:939-944` states *"This can be seen by computing `lim_{n→∞} ν̂(β^n) = 0.0608424… + 0.0208583… i` numerically"* (for `β = (1+√5)/2` and the base-`φ^2` automaton over `{0, 1, 2}` in Figure 3).
- **Note**: Rigorous interval computation shows that `0.0608423887… + 0.0208583404… i` is `ν̂(1) = ν̂(φ)` rather than `lim_{n→∞} ν̂(φ^n)`. The actual limit `lim_{n→∞} ν̂(φ^n) = ψ̂(1, 0)` has real part in `(0.0015, 0.0035)` (`≈ 0.0025185 - 0.0007575 i`), so `ψ̂(1, 0) ≠ ν̂(1)`. Because `Re(ψ̂(1, 0)) > 0.0015 > 0`, `ψ̂(1, 0) ≠ 0` still holds and Grabner's singularity conclusion stands untouched.
- **Formal verification & repair**: `AutomatonExamples.lean`: `measureFourier_erdosMeasure_basePhiSqAutomaton_goldenRatio`, `norm_measureFourier_erdosMeasure_basePhiSqAutomaton_one_sub_lt`, `re_torusFourierCoeff_torusMeasure_basePhiSqAutomaton_gt`, `torusFourierCoeff_torusMeasure_basePhiSqAutomaton_ne_zero`, `torusFourierCoeff_torusMeasure_basePhiSqAutomaton_ne_one`, `isPureSingularContinuous_erdosMeasure_basePhiSqAutomaton`, and `isPureSingularContinuous_initialErdosMeasure_basePhiSqAutomaton`.

## Source & Attribution

- **Title**: *Purity results for some arithmetically defined measures*
- **Author(s)**: Peter J. Grabner
- **Copyright**: Copyright © 2019 Peter J. Grabner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1908.09023 (`arXiv:1908.09023v3`); Indagationes Mathematicae 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, lemma, proposition, theorem, corollary, and worked example in `Sofic.tex` (`arXiv:1908.09023v3`, Sections 1–7) is formalized across `Papers/arxiv_1908_09023/*.lean` in `namespace Papers.arxiv_1908_09023`.
- All declarations are proved solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `native_decide` uses, zero external megatheorems, and zero conjecture assumptions.
- All eight localized discrepancies found in `Sofic.tex` are resolved via formal counterexamples on canonical carriers together with sharp amended theorems, documented in the Formalization Notes section above.
- **Source figures**: The four automaton diagrams in Section 7 (`auto1`–`auto4`, compiled as Figures 1–4 in `Sofic.tex`) match the formalized automata: Figure 1 (`auto1`, Example 1) corresponds to `zeroGoldenSubgraph` (alongside the full carry automaton `zeroGoldenCarrySCC`), Figure 2 (`auto2`, Example 2) to `goldenMeanAutomaton`, Figure 3 (`auto4`, Example 4) to `basePhiSqAutomaton` (the simple-edge state-splitting of the 2-state multigraph, preserving the recognized language, transition spectrum, and Parry/initial measures), and Figure 4 (`auto3`, Example 5) to `lsbMinWeightAutomaton` (with its reversal `msbMinWeightAutomaton`).

## Module Map

| Module | `Sofic.tex` Scope | Summary of Main Declarations |
| --- | --- | --- |
| [`AutomataShifts.lean`](Papers/arxiv_1908_09023/AutomataShifts.lean) | Sec. 2–3 | `LabeledAutomaton`, `IsEdgeChain`, `recognizedLanguage`, `letterMatrix`, `transitionMatrixReal`, `wordMatrixReal`, `IsRightResolving`, `IsDeterministicAutomaton`, `isIrreducibleLanguage_recognizedLanguage_of_isIrreducible`, `isPrimitiveLanguage_recognizedLanguage_of_isPrimitive` |
| [`PisotTorus.lean`](Papers/arxiv_1908_09023/PisotTorus.lean) | Sec. 1, 5–6 | `pisotDegree`, `pisotLinearComb`, `pisotConjugates`, `pisotPowerTrace`, `finite_pisot_bounded_orbit`, `torusQuot`, `torusFourierCoeff`, `eq_volume_iff_forall_torusFourierCoeff_eq_zero`, `pisotConjugateSubspace`, `pisotRhoEquiv`, `pisotBetaCoord`, `pisotToralMap` |
| [`SoficShifts.lean`](Papers/arxiv_1908_09023/SoficShifts.lean) | Sec. 2 | `initialShift`, `oneSidedShift`, `twoSidedShift`, `initialCylinder`, `oneSidedCylinder`, `twoSidedCylinder`, `shiftPlus`, `shiftTwoSided`, `projPlus`, `inclInitial`, Polish/compact metric topology & Borel cylinder generation |
| [`PerronWeighted.lean`](Papers/arxiv_1908_09023/PerronWeighted.lean) | Sec. 3, 6 | `perronEigenvalue`, `rightPerronVec`, `leftPerronVec`, `tendsto_perronEigenvalue_inv_pow_mul_transitionMatrixReal`, `tendsto_acceptingPrefixWalk_ratio`, `weightedMatrix`, `partialWeightedProduct`, `infiniteWeightedProduct`, `infiniteWeightedProduct_mul_self` |
| [`JessenWintner.lean`](Papers/arxiv_1908_09023/JessenWintner.lean) | Sec. 5 (Thm. 1, Lem. 1) | `IsPureAtomicMeasure`, `IsPureSingularContinuous`, `IsPureRealMeasure`, `IsTailTrivial`, `isPureRealMeasure_map_tsum_of_isTailTrivial`, `isPureRealMeasure_map_geometric_of_ergodic`, `exists_ergodic_coordinate_series_not_isPureRealMeasure` |
| [`ShiftMeasures.lean`](Papers/arxiv_1908_09023/ShiftMeasures.lean) | Sec. 3 | `initialMeasure`, `parryMeasure`, `twoSidedParryMeasure`, `measurePreserving_shiftPlus`, `measurePreserving_shiftTwoSided`, exact cylinder formulas, `exists_primitive_card_recognizedFinsetOfLen_ne_acceptingWalks` |
| [`ShiftMixing.lean`](Papers/arxiv_1908_09023/ShiftMixing.lean) | Sec. 3 | `isStronglyMixing_shiftPlus`, `ergodic_shiftPlus`, `isStronglyMixing_shiftTwoSided`, `ergodic_shiftTwoSided`, `isTailTrivial_shiftPlus`, `absolutelyContinuous_initialMeasure_comap_parryMeasure`, counterexamples to reverse AC and untrimmed irreducibility |
| [`ErdosMeasures.lean`](Papers/arxiv_1908_09023/ErdosMeasures.lean) | Sec. 5 (Thm. 1) | `phiLang`, `phiInitial`, `phiPlus`, `initialErdosMeasure`, `erdosMeasure`, `absolutelyContinuous_initialErdosMeasure_erdosMeasure`, `tendsto_integral_empiricalWalkErdosMeasure`, `isPureRealMeasure_erdosMeasure`, `isPureRealMeasure_initialErdosMeasure` |
| [`Purity.lean`](Papers/arxiv_1908_09023/Purity.lean) | Sec. 5 (Lem. 2–4, Thm. 1–3, Rem. 1) | `atoms_erdosMeasure_subset_adjoin_rat`, `finite_atoms_erdosMeasure`, `zeroExpansionWords`, `zeroExpansionShift`, `exists_automaton_zeroExpansion`, `isOpen_preimage_phiPlus_singleton_of_erdosMeasure_ne_zero`, `cycleValue`, `range_phiPlus_finite_or_perfect_and_erdosMeasure`, `purity_and_atom_bound_erdosMeasure`, `dimH_range_phiPlus_le`, `le_perronEigenvalue_of_absolutelyContinuous_erdosMeasure` |
| [`FourierTorus.lean`](Papers/arxiv_1908_09023/FourierTorus.lean) | Sec. 6 (Prop. 1, Rem. 2–4, Thm. 4–5) | `measureFourier`, `tendsto_measureFourier_cocompact_of_absolutelyContinuous`, `measureFourier_erdosMeasure_eq_infiniteWeightedProduct`, `widetildePhi`, `torusMap`, `torusMeasure`, `tendsto_measureFourier_erdosMeasure_pisotLinearComb_mul_pow`, `torusMap_shiftTwoSided`, `ergodic_pisotToralMap_torusMeasure`, `torusMeasure_eq_volume_iff_absolutelyContinuous_erdosMeasure`, `absolutelyContinuous_erdosMeasure_iff_forall_tendsto_measureFourier_zero` |
| [`BernoulliExamples.lean`](Papers/arxiv_1908_09023/BernoulliExamples.lean) | Sec. 4, Sec. 6 Rem. 2, Ex. 2–3 | `fullShiftAutomaton`, `bernoulliAutomaton`, `isPureSingularContinuous_erdosMeasure_bernoulliAutomaton_of_isPisot_of_irrational`, `isPureSingularContinuous_erdosMeasure_bernoulliAutomaton_goldenRatio`, `goldenMeanAutomaton` (`ν_I = Leb\|_[0,1]`, stationary density note), `fourDigitAutomaton` (`fourDigitDensity`, `torusMeasure = volume`) |
| [`ZeroGoldenExample.lean`](Papers/arxiv_1908_09023/ZeroGoldenExample.lean) | Sec. 7 Ex. 1 (Fig. 1) | `zeroGoldenSubgraph`, `zeroGoldenCarrySCC`, Perron root `γ^3 = γ^2 + 2`, pure atomic decomposition `{0, ±1, ±φ⁻¹}`, exact `initialErdosMeasure` & `erdosMeasure` masses, discrepancy proofs (`erdosMeasure_zeroGoldenSubgraph_singleton_zero_ne`, `forall_erdosMeasure_phi_atom_ratios_impossibility`, carry edges `[1,-1,0,-1,-1]`) |
| [`AutomatonExamples.lean`](Papers/arxiv_1908_09023/AutomatonExamples.lean) | Sec. 7 Ex. 4 (Fig. 3) | `basePhiSqAutomaton` (`λ = φ^2`), `NullSingletonClass`, `ν̂(φ) = ν̂(1) ≈ 0.06084 + 0.02086 i`, `Re(ψ̂(1, 0)) > 0.0015`, `ψ̂(1, 0) ≠ ν̂(1)` note, `isPureSingularContinuous_erdosMeasure_basePhiSqAutomaton`, `isPureSingularContinuous_initialErdosMeasure_basePhiSqAutomaton` |
| [`BinaryCarryLanguage.lean`](Papers/arxiv_1908_09023/BinaryCarryLanguage.lean) | Sec. 7 Ex. 5 (Fig. 4) | `lsbMinWeightAutomaton` (`LSB_5`), `msbMinWeightAutomaton` (`MSB_8`), common cubic root `λ^3 - λ^2 - 3λ + 1 = 0`, reversal bijection `mem_recognizedLanguage_lsb_iff_reverse_mem_msb`, minimal signed binary weight equivalence |
| [`BinaryCarryExamples.lean`](Papers/arxiv_1908_09023/BinaryCarryExamples.lean) | Sec. 7 Ex. 5 (Fig. 4) | Distinct cycle non-atomicity, dyadic persistence `ν̂(2^k) = ν̂(1)`, `N = 8` interval negativity `Re(ν̂(1)) < 0` and `Re(ν̂_I(1)) < 0`, `isPureSingularContinuous` for both `LSB_5` and `MSB_8` (`erdosMeasure` and `initialErdosMeasure`) |
