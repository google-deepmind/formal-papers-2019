# Topological Linear Spaces of Formal Linear Sums and Continuous Linear Operators (`arXiv:1907.00404v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nikolay I. Dubrovin, *"Topological linear spaces of formal linear sums and continuous linear operators"* (`arXiv:1907.00404v1`).

## Source & Attribution

- **Title**: *Topological linear spaces of formal linear sums and continuous linear operators*
- **Author(s)**: Nikolay Dubrovin
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1907.00404 (`arXiv:1907.00404v1`); arXiv math.RA (2019)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, theorems, corollaries, examples, remarks, and the pairing diagram (`\xymatrix` at `main.tex:779-786`) from `arXiv:1907.00404v1` (`main.tex`) are formalized in `namespace Papers.arxiv_1907_00404` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Four local source discrepancies and two minor printed notation slips in `main.tex` are documented collegially below with real-carrier counterexamples and sharp repaired theorems, with all downstream results proved in full.

## Formalization Notes

1. **Example 3.4 (3) (`main.tex:566-567`, `arXiv:1907.00404v1`) — Non-first-countability does not imply non-separability:**
   After proving that `(Funct(CoAcc(ℚ)), T(CoAcc(ℚ)))` has no countable neighborhood basis (`not_firstCountableTopology_functSpace_coAcc_rat`), the text deduces *"in particular, this space is not separable."* Because every well-ordered subset of `ℚ` has complement in `Filter.cofinite` (`coAcc ℚ ≤ Filter.cofinite`), finitely supported functions `ℚ →₀ K` are dense in `FunctSpace ℚ K (coAcc ℚ)` (Theorem 3.3 (3), `denseRange_ofFinsupp`), making the space separable for every countable discrete division ring `K` (`separableSpace_functSpace_coAcc_rat_of_countable`). Formally verified in `Papers.arxiv_1907_00404.erratum_example_top_3` (`ErrataCounterexamples.lean`, plus zero-hypothesis instances `erratum_example_top_3_rat` and `erratum_example_top_3_zmod2`).

2. **Lemma 9.5 (`main.tex:1427-1430`, `arXiv:1907.00404v1`) — Converse equivalence requires `𝔊` balanced (or `ℌ` balanced and `𝔊 ≤ Filter.cofinite`):**
   The text states that a matrix `Φ ∈ ᴴKᴳ` satisfies equations (2) and (3) iff `Z(Φ) ∈ ⟨ℌ, 𝔊⊥*⟩` without assuming balancedness. In `main.tex:1433-1461`, Definition 6.6 applied to `⟨ℌ, 𝔊⊥*⟩` uses `(𝔊⊥*)⊥ = 𝔊⊥⊥*` rather than `𝔊*`, so the backward direction (`Z(Φ) ∈ ⟨ℌ, 𝔊⊥*⟩ → (m1) ∧ (m2)`) holds unconditionally (`satisfiesM1_and_m2_of_mem_dekFilter`), while the converse fails for non-balanced `𝔊`. Formally verified via the proper filter `nonBalancedProdFilter ≤ Filter.cofinite` on `IdStar (ℕ × ℕ)` and `matUnit` in `Papers.arxiv_1907_00404.erratum_lemma_prop_MM` (`ErrataCounterexamples.lean`), with the sharp equivalences `mem_dekFilter_iff_satisfiesM1_and_m2_of_isBalanced_right` and `mem_dekFilter_iff_satisfiesM1_and_m2_of_isBalanced_left` proved in `LinearMapsAndMatrices.lean`. All downstream results in §9–§10 (where filters are assumed balanced) are unaffected.

3. **Corollary 9.7 (`main.tex:1700-1705`, `arXiv:1907.00404v1`) — Algebraic isomorphism and forward weak-dual continuity vs. inverse discontinuity:**
   For balanced `𝔊`, the pairing induces a left `K`-linear isomorphism `pairingDualEquiv : FunctSpace G K (filterAdjoint 𝔊) ≃ₗ[K] (FunctSpace G K 𝔊 →L[Kᵐᵒᵖ] K)` onto the space of continuous right-`K`-linear forms, and this forward map is continuous from `T(𝔊⊥*)` to the weak topology of pointwise convergence `weakDualTopology G K 𝔊` (`continuous_pairingDualEquiv`). However, its inverse is not continuous in general because `T(𝔊⊥*)`-neighborhoods can constrain infinitely many coordinates simultaneously, whereas weak-dual neighborhoods constrain only finitely many vectors. Formally verified on `StarInt` with the proper self-adjoint balanced filter `coDcc StarInt` in `Papers.arxiv_1907_00404.erratum_cor_not_continuous_symm` (`ErrataCounterexamples.lean`, and `erratum_cor_not_continuous_symm_zmod2`). Downstream §10 (Proposition 10.6) uses only the forward continuity `pairingForm`, which holds unconditionally.

4. **Proposition 10.8 (`main.tex:1996-2028`, `arXiv:1907.00404v1`) — Codomain topologies `T(ℌ)` and `T(𝔊⊥*)`:**
   For `Φ_i ∈ L(ℌ, 𝔊)` converging to `Φ` in `T(⟨ℌ, 𝔊⊥*⟩)`, the statement writes `lim_i^{T(𝔊)} Φ_i · a = Φ · a` and `lim_i^{T(ℌ⊥*)} γ · Φ_i = γ · Φ`, swapping the source and target filters (`Φ_i · a ∈ {ℌ}K` and `γ · Φ_i ∈ K{𝔊⊥*}`); indeed, the proof (`main.tex:2014-2025`) establishes `Φ_i · a ∈ U(B, ℌ)` in `T(ℌ)`. Formally verified on `StarInt` with proper balanced filters `𝔊 = Filter.cofinite` and `ℌ = coDcc StarInt` in `Papers.arxiv_1907_00404.erratum_prop_cc_fails` (`ErrataCounterexamples.lean`, and `_zmod2`, `_rat`), with the sharp repaired theorems proved in `tendsto_leftMul_of_tendsto_dekFilter`, `tendsto_rightMul_of_tendsto_dekFilter`, `tendsto_leftMulCLM_of_tendsto_dekFilter`, and `tendsto_rightMulCLM_of_tendsto_dekFilter` (`OperatorRingTopology.lean`).

5. **Minor printed notation slips (Fact 6.4 at `main.tex:855` and Remark 9.8 at `main.tex:1718`, `arXiv:1907.00404v1`):**
   Fact 6.4 prints `H ⊗ Cof G` in place of `ℌ ⊗ Cof G` (matching the preceding line `main.tex:849` where `B_j ∈ ℌ`); `cofProd` formalizes the intended `(Filter.cofinite.coprod 𝔊) ⊓ (ℌ.coprod Filter.cofinite)`. Remark 9.8 prints `H × G matrix` at `main.tex:1718` in place of `G × H` matrix (matching `Z(Ψ) ∈ ⟨𝔊⊥*, ℌ⟩` at `main.tex:1724`), and relies on the standing §9 balancedness of `𝔊` and `ℌ`; formalized accordingly in `ContinuousLinearMaps.lean`.

## Module Organization

- `Papers/arxiv_1907_00404.lean`: Top-level re-export umbrella for `Papers.arxiv_1907_00404`.
- `Papers/arxiv_1907_00404/Filters.lean`: Section 2 & Section 5 filter lattice operations, filter quotients (`filterQuot`), perpendicular and balanced filters (`filterPerp`, `IsBalanced`), well-ordered/anti-well-ordered filters (`coDcc`, `coAcc`), involution (`filterStar`, `filterAdjoint`), and characterization of linear orders on left-ordered groups (Proposition 5.2).
- `Papers/arxiv_1907_00404/Spaces.lean`: Section 3 `𝔊`-zero function spaces (`functSubmodule`, `functRightSubmodule`, `FunctSpace`), linear group topologies `T(𝔊)` on both `FunctSpace` and `G → K` (`filterMapTopology`, `nhds_zero_hasBasis_functSpace`, Theorem 3.3), Example 3.4 (1)–(4), and the bridge to `HahnSeries`.
- `Papers/arxiv_1907_00404/ProductFilters.lean`: Section 6 product and coproduct filters (`Filter.prod`, `Filter.coprod`), Fréchet filters, `cofProd`, and `dekFilter ℌ 𝔊` (Definition 6.6, Proposition 6.10, Lemma 6.11, Remark 6.12, Theorem 6.13).
- `Papers/arxiv_1907_00404/DecompositionsAndPairing.lean`: Section 3 complements (Example 3.4 (2) & (4)), Section 4 induced topologies (Proposition 4.1) and direct sum decompositions (Proposition 4.2), and Section 5 non-degenerate pairing (Proposition 5.3) and `\xymatrix` diagram commutativity (`main.tex:779-786`).
- `Papers/arxiv_1907_00404/FilterSumsAndMatrices.lean`: Section 7 `𝔊`-summable families (`FilterHasSum`, `FilterSummable`, `filterSum`, Theorem 7.2) and Section 8 `*`-twisted matrix operations (`matUnit`, `matMul`, `matMulVec`, `vecMulMat`, `StarMatrix`, non-associativity on `IdStar ℕ`, Proposition 8.1, and coordinate expansions).
- `Papers/arxiv_1907_00404/LinearMapsAndMatrices.lean`: Section 9 group-ring isomorphism (`FunctGroupRing`, `functGroupRingEquivMonoidAlgebra`), `𝔊`-linear maps (`IsFilterLinear`, Definition 9.1), matrix representations (Lemma 9.2), continuity conditions `SatisfiesM1`/`SatisfiesM2` (Remark 9.3, Proposition 9.4), and Lemma 9.5 (repaired).
- `Papers/arxiv_1907_00404/ContinuousLinearMaps.lean`: Section 9 classification of continuous linear maps `{𝔊}K →L[Kᵐᵒᵖ] {ℌ}K` (Theorem 9.6), continuous linear forms (Corollary 9.7 repaired with `weakDualTopology`), and dual right-multiplication (Remark 9.8).
- `Papers/arxiv_1907_00404/OperatorRing.lean`: Section 10 zero-set inclusions (`main.tex:1738-1744`), outer-product continuity (Lemma 10.2), finite-support and alternating-bracket associativity (Proposition 10.3, Proposition 10.4, `AltBracketExpr`), and the finitary operator ring `M₀(𝔊)` (`FinitaryOpMatrix`, Proposition 10.5).
- `Papers/arxiv_1907_00404/OperatorRingTopology.lean`: Section 10 pairing associativity (Proposition 10.6), continuous operator ring `M(𝔊) ≃+* End({𝔊}K)` (`ContinuousOpMatrix`, Theorem 10.7), strong convergence in `L(ℌ, 𝔊)` (Proposition 10.8 repaired), and density of `M₀(𝔊)` in `M(𝔊)` (Remark, `main.tex:2035-2043`).
- `Papers/arxiv_1907_00404/ErrataCounterexamples.lean`: Formal counterexamples on genuine carriers for the four discrepancies in `main.tex`, plus non-degenerate joint-hypothesis witnesses (`nonvacuity_left_ordered_group`, `nonvacuity_headline_theorems`).

## Statement Mapping

| Source (`main.tex`) | Lean Declaration (`Papers.arxiv_1907_00404.*`) | Module |
|---|---|---|
| Remark 2.1 (`L340-346`) | `filter_sup_mem_iff`, `filter_inf_mem_iff` | `Filters.lean` |
| Fact 2.2 (`L353-357`) | `filterQuot`, `mem_filterQuot_iff`, `sdiff_le_iff_sup`, `filterQuot_le_iff_sup` | `Filters.lean` |
| Remark 2.3 (`L363-371`) | `filterQuot_mono_left`, `filterQuot_anti_right`, `filterQuot_sup_self`, `filterQuot_le` | `Filters.lean` |
| Lemma 2.4 (`L383-386`) | `filterPerp_filterPerp_le`, `filterPerp_filterPerp_filterPerp` | `Filters.lean` |
| Fact 2.5 (`L404-408`) | `coDcc`, `coAcc`, `filterPerp_coDcc`, `filterPerp_coAcc`, `isBalanced_coDcc`, `isBalanced_coAcc` | `Filters.lean` |
| Lemma 3.1 (`L468-473`) | `functSubmodule_sup`, `functRightSubmodule_sup`, `functSubmodule_inf`, `functRightSubmodule_inf`, `functSubmodule_anti`, `functRightSubmodule_anti` | `Spaces.lean` |
| Lemma 3.2 (`L509-514`) | `uSubmodule_le_functSubmodule`, `uRightSubmodule_le_functRightSubmodule`, `uSubspace`, `uRightSubspace`, `uSubspace_inter`, `uRightSubspace_inter` | `Spaces.lean` |
| Theorem 3.3 (`L521-531`) | `nhds_zero_hasBasis_functSpace`, `nhds_zero_hasBasis_filterMapTopology`, `isOpen_functSubmodule_filterMapTopology`, `isInducing_coe_functSpace`, `instIsLinearTopologyFunctSpace`, `isLinearTopology_filterMapTopology`, `instT2SpaceFunctSpace`, `t2Space_filterMapTopology`, `completeSpace_of_isBalanced`, `dense_finsupp_of_le_cofinite` | `Spaces.lean` |
| Example 3.4 (1)–(4) (`L536-576`) | `discreteTopology_functSpace_cofinite`, `filterMapTopology_bot_eq_pi`, `homeomorph_functSpace_bot`, `compactSpace_functSpace_bot_of_finite`, `not_firstCountableTopology_functSpace_coAcc_rat`, `separableSpace_functSpace_coAcc_rat_of_countable`, `erratum_example_top_3`, `coDcc_int_mem_iff`, `coAcc_int_mem_iff`, `nhds_zero_hasBasis_coDcc_int`, `functSpaceCoDccEquivHahnSeries` | `Spaces.lean`, `DecompositionsAndPairing.lean`, `ErrataCounterexamples.lean` |
| Proposition 4.1 (`L597-600`) | `inducedFilter`, `isInducing_extendFunctSpace`, `isEmbedding_extendFunctSpace` | `DecompositionsAndPairing.lean` |
| Proposition 4.2 (`L629-637`) | `decMemLinearEquiv`, `decMemContinuousEquiv`, `isInducing_extendByZero_pi_of_mem`, `decPerpContinuousEquiv`, `decPerpLinearEquiv`, `isEmbedding_extendCofinite_of_mem_filterPerp`, `discreteTopology_uSubspace_compl_of_mem_filterPerp` | `DecompositionsAndPairing.lean` |
| Remark 5.1 (`L664-669`) | `filterStar`, `filterStarEquiv`, `filterStar_filterPerp` | `Filters.lean` |
| Proposition 5.2 (`L693-696`) | `mulRightMono_iff_isInvSelfAdjoint_coDcc`, `mulRightMono_iff_isInvSelfAdjoint_coAcc` | `Filters.lean` |
| Proposition 5.3 (`L747-751`) & diagram (`L779-786`) | `pairing`, `IsDualPair`, `isDualPair_filterAdjoint`, `isDualPair_filterAdjoint_symm`, `pairing_eq_zero_iff_left`, `pairing_eq_zero_iff_right`, `isDualPair_cofinite_univ`, `functSubmodule_mono_chain`, `pairing_diagram_compatible` | `DecompositionsAndPairing.lean` |
| Fact 6.1 (Bourbaki, `L811-815`) | `prod_mem_iff_subset`, `prod_neBot_iff` | `ProductFilters.lean` |
| Fact 6.2 (`L821-826`) | `mem_coprod_iff_compl_prod`, `mem_coprod_iff_compl_subset_prod`, `compl_prod_compl_mem_coprod`, `coprod_neBot_iff_nonempty`, `prod_le_coprod` | `ProductFilters.lean` |
| Fact 6.3 (`L834-836`) | `coprod_cofinite_eq` | `ProductFilters.lean` |
| Fact 6.4 (`L854-856`) | `cofProd`, `cofProd_apply`, `cofProd_eq_generate` | `ProductFilters.lean` |
| Fact 6.5 (`L860-867`) | `cofProd_le_cofinite_of_le_cofinite`, `coprod_le_cofProd_of_le_cofinite`, `cofProd_eq_cofinite_prod_sup_coprod` | `ProductFilters.lean` |
| Definition 6.6 (`L873-883`) | `dekFilter`, `mem_dekFilter_iff`, `mem_dekFilter_iff_iInter` | `ProductFilters.lean` |
| Fact 6.7 (`L901-904`) | `dekFilter_le_coprod` | `ProductFilters.lean` |
| Fact 6.8 (`L907-910`) | `coprod_sup_coprod_filterPerp` | `ProductFilters.lean` |
| Remark 6.9 (`L916-919`) | `coprod_mono_filters` | `ProductFilters.lean` |
| Proposition 6.10 (`L922-925`) | `cofProd_sdiff_coprod_filterPerp`, `dekFilter_le_filterPerp_coprod` | `ProductFilters.lean` |
| Lemma 6.11 (`L973-976`) | `filterPerp_dekFilter_le_coprod_filterPerp` | `ProductFilters.lean` |
| Remark 6.12 (`L1003-1006`) | `filterPerp_dekFilter_filterPerp_le_coprod` | `ProductFilters.lean` |
| Theorem 6.13 (`L1016-1020`) | `dekFilter_eq_filterPerp_coprod`, `isBalanced_dekFilter` | `ProductFilters.lean` |
| Definition 7.1 (`L1060-1070`) | `FilterHasSum`, `FilterSummable`, `filterSum` | `FilterSumsAndMatrices.lean` |
| Theorem 7.2 (`L1083-1091`) | `FilterHasSum.hasSum_functSpace`, `hasSum_functSpace_of_filterHasSum`, `hasSum_functSpace_implies_filterHasSum`, `filterHasSum_iff_hasSum_functSpace_of_isBalanced` | `FilterSumsAndMatrices.lean` |
| Matrix rings & non-assoc (`L1174-1204`) | `matUnit`, `matMul`, `StarMatrix`, `starMatrixRingEquiv`, `starMatrixUniqueEquiv`, `matMul_not_assoc` | `FilterSumsAndMatrices.lean` |
| Proposition 8.1 (`L1210-1215`) & sums (`L1218-1227`) | `matMul_add_right`, `matMul_add_left`, `row_hasSum_pi`, `row_filterHasSum`, `col_hasSum_pi`, `col_filterHasSum` | `FilterSumsAndMatrices.lean` |
| Group ring (`L1246-1248`) | `FunctGroupRing`, `functGroupRingEquivMonoidAlgebra` | `LinearMapsAndMatrices.lean` |
| Definition 9.1 (`L1286-1292`) | `IsFilterLinear`, `IsFilterLinearLeft` | `LinearMapsAndMatrices.lean` |
| Lemma 9.2 (`L1302-1306`) | `matMulVec_of_isFilterLinear`, `matMulVec_of_continuous`, `map_eq_matMulVec_of_isFilterLinear_or_continuous` | `LinearMapsAndMatrices.lean` |
| Remark 9.3 (`L1338-1348`) | `zeroSet_matRow_mem_filterAdjoint_of_satisfiesM1`, `matRow_mem_filterAdjoint_of_satisfiesM1`, `matMulVecDefined_of_satisfiesM1`, `leftMulAmbientLinear` | `LinearMapsAndMatrices.lean` |
| Proposition 9.4 (`L1375-1379`) | `leftMulLinear`, `continuous_leftMulLinear`, `leftMulCLM` | `LinearMapsAndMatrices.lean` |
| Lemma 9.5 (`L1427-1430`) | `satisfiesM1_and_m2_of_mem_dekFilter`, `mem_dekFilter_iff_satisfiesM1_and_m2_of_isBalanced_right` (repaired), `mem_dekFilter_iff_satisfiesM1_and_m2_of_isBalanced_left`, `erratum_lemma_prop_MM` | `LinearMapsAndMatrices.lean`, `ErrataCounterexamples.lean` |
| Theorem 9.6 (`L1470-1494`) | `thm_endo_tfae`, `isLeftMulContinuous_iff_mem_dekFilter`, `matrixOfMap_mem_dekFilter_of_continuous`, `continuousLinearMap_eq_leftMulCLM` | `ContinuousLinearMaps.lean` |
| Corollary 9.7 (`L1700-1705`) | `pairingForm`, `pairingDualEquiv`, `weakDualTopology`, `continuous_pairingDualEquiv` (repaired), `erratum_cor_not_continuous_symm` | `ContinuousLinearMaps.lean`, `ErrataCounterexamples.lean` |
| Remark 9.8 (`L1717-1728`) | `SatisfiesM1Right`, `SatisfiesM2Right`, `rightMulCLM`, `vecMulMat_of_isFilterLinearLeft`, `vecMulMat_of_continuous`, `isRightMulContinuous_iff_mem_dekFilter`, `rightMatrixOfMap_mem_dekFilter_of_continuous`, `continuousLinearMap_eq_rightMulCLM` | `ContinuousLinearMaps.lean` |
| Zero-set Remark (`L1738-1744`) | `iInter_zeroSet_matCol_subset_zeroSet_matMulVec`, `iInter_zeroSet_matRow_subset_zeroSet_vecMulMat` | `OperatorRing.lean` |
| Lemma 10.2 (`L1758-1763`) | `satisfiesM1_colMulRow`, `satisfiesM2_colMulRow`, `colMulRow_mem_dekFilter`, `colMulRowCLM` | `OperatorRing.lean` |
| Proposition 10.3 (`L1783-1800`) | `matMul_assoc_of_finite_support` | `OperatorRing.lean` |
| Proposition 10.4 (`L1817-1824`) | `matMul_colMulRow_colMulRow`, `AltBracketExpr.eval_eq_of_flatten_eq` | `OperatorRing.lean` |
| Proposition 10.5 (`L1855-1857`) | `finitaryOpAddSubmonoid`, `FinitaryOpMatrix`, `instNonUnitalRingFinitaryOpMatrix` | `OperatorRing.lean` |
| Proposition 10.6 (`L1876-1882`) | `pairing_vecMulMat_eq_pairing_matMulVec` | `OperatorRingTopology.lean` |
| Theorem 10.7 (`L1929-1943`) | `ContinuousOpMatrix`, `instRingContinuousOpMatrix`, `continuousOpRingEquiv` | `OperatorRingTopology.lean` |
| Proposition 10.8 (`L1996-2002`) | `tendsto_leftMul_of_tendsto_dekFilter`, `tendsto_rightMul_of_tendsto_dekFilter`, `tendsto_leftMulCLM_of_tendsto_dekFilter`, `tendsto_rightMulCLM_of_tendsto_dekFilter` (repaired), `erratum_prop_cc_fails` | `OperatorRingTopology.lean`, `ErrataCounterexamples.lean` |
| Density Remark (`L2035-2037`) | `finitaryToContinuousHom`, `finitaryToContinuousHom_injective`, `denseRange_finitaryToContinuousHom` | `OperatorRingTopology.lean` |
