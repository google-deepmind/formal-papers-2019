# Parameterized Valiant's Classes (`lipics-ipec-2019-3`)

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.IPEC.2019.3`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Parameterized Valiant's Classes* by Markus Bläser and Christian Engels (IPEC 2019), developing parameterized algebraic complexity classes (`VFPT`, `VFPT_deg`, `VW[t]`, `VW_deg[t]`), parameterized reductions (`≤_p^{fpt}`, `≤_s^{fpt}`, `≤_c^{fpt}`), membership results for vertex cover, bounded-genus permanents, and low-rank permanents, hierarchy collapse under `VNP ⊆ VP`, `VW[1]`-completeness of the `k`-clique polynomial family, `VW[1]`-hardness of the `k`-permanent and single-cycle `k`-permanent, and `VW[t]`-hardness of the bounded-cycle `k`-permanent for every `t`.

## Source & Attribution

- **Title**: *Parameterized Valiant's Classes*
- **Author(s)**: Markus Bläser and Christian Engels
- **Copyright**: Copyright © Markus Bläser and Christian Engels (retained under CC BY 3.0).
- **Source**: `lipics-ipec-2019-3`; DOI: https://doi.org/10.4230/LIPIcs.IPEC.2019.3; LIPIcs IPEC 2019
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

All public declarations live in `namespace Papers.lipics_ipec_2019_3` and are re-exported by `Papers/lipics_ipec_2019_3.lean`.

| Paper Item | Lean Declaration(s) | Module |
| --- | --- | --- |
| Def. 4.1 (Parameterized `p`-family & degree-parameterized) | `ParamPolynomialFamily`, `IsParamPFamily`, `IsDegreeParameterized` | `Defs.lean` |
| Ex. 4.2 (Vertex cover polynomial for fixed graph) | `vcGraphFamily`, `vcGraphFamily_isDegreeParameterized` | `VFPTExamples.lean` |
| Ex. 4.3 (Vertex cover polynomials `VC` and `VC_sun`) | `vcFamily`, `vcSunFamily` | `VFPTExamples.lean` |
| Ex. 4.4 (`k`-clique polynomial) | `cliqueFamily`, `cliqueFamily_isDegreeParameterized`, `cliqueFamily_mem_VW_one`, `cliqueFamily_mem_VWDeg_one` | `CliqueAndRper.lean` |
| Ex. 4.5 (Bounded-genus permanent) | `BoundedGenusBipartite`, `genusPermFamily` | `KasteleynHomology.lean`, `GenusPermanent.lean` |
| Ex. 4.6 (Low-rank permanent `rper`) | `rperPoly`, `rperFamily` | `CliqueAndRper.lean` |
| Def. 4.7 (`VFPT`, `VFPT_deg`) | `VFPT`, `VFPTDeg` | `Defs.lean` |
| Def. 4.8 (fpt-projection) | `IsFptProjection`, `IsLiteralFptProjection` | `Defs.lean` |
| Lemma 4.9 (Closure under fpt-projections) | `VFPT.of_isFptProjection`, `VFPTDeg.of_isFptProjection`, `exists_fptProjection_vfptDeg_not_degParam` | `Closure.lean` |
| Lemma 4.10 (Transitivity of fpt-projections) | `IsFptProjection.refl`, `IsFptProjection.trans`, `not_trans_isLiteralFptProjection` | `Closure.lean` |
| Def. 4.11 (fpt-substitution) | `IsFptSubstitution` | `Defs.lean` |
| Lemma 4.12 (Closure under fpt-substitutions) | `VFPT.of_isFptSubstitution` | `Closure.lean` |
| Lemma 4.13 (Transitivity of fpt-substitutions) | `IsFptSubstitution.refl`, `IsFptSubstitution.trans` | `Closure.lean` |
| Def. 4.14–4.15 (`VW[t]`, `VW_deg[t]`) | `UnboundedArithOp`, `weightKBooleanSum`, `VW`, `VWDeg` | `Defs.lean` |
| Def. 4.16 (fpt-c-reduction) | `ParamOracleOp`, `IsFptCReduction` | `Defs.lean` |
| Lemma 4.17 (Closure under fpt-c-reductions) | `VFPT.of_isFptCReduction` | `Closure.lean` |
| Lemma 4.18 (Transitivity of fpt-c-reductions) | `IsFptCReduction.refl`, `IsFptCReduction.trans` | `Closure.lean` |
| Theorem 5.1 (`VC(G) ∈ VFPT_deg`) | `vcGraphFamily_mem_VFPTDeg` | `VFPTExamples.lean` |
| Theorem 5.3 (`VC_sun ∈ VFPT`) | `vcSunFamily_mem_VFPT` | `VFPTExamples.lean` |
| Theorem 5.4 (Bounded-genus permanent `∈ VFPT`) | `exists_pfaffian_sum_genusPermPoly`, `genusPermFamily_mem_VFPT` | `GenusPermanent.lean` |
| Theorem 5.5 (`rper ∈ VFPT`) | `rperFamily_mem_VFPT` | `CliqueAndRper.lean` |
| Lemma 6.1 (`VFPT = VW[0]`, `VFPT_deg = VW_deg[0]`) | `VFPT_eq_VW_zero`, `VFPTDeg_eq_VWDeg_zero` | `Closure.lean` |
| Lemma 6.2 (`VW[t] ⊆ VW[t+1]`, `VW_deg[t] ⊆ VW_deg[t+1]`) | `VW_subset_VW_succ`, `VWDeg_subset_VWDeg_succ` | `Closure.lean` |
| Lemma 6.3 (Hierarchy collapse from completeness) | `VW_eq_succ_of_complete`, `VWDeg_eq_succ_of_complete_subst`, `VWDeg_eq_succ_of_complete_proj` | `Closure.lean` |
| Theorem 6.4 (`VNP ⊆ VP → VFPT = VW[t]`, contrapositive `VFPT ≠ VW[1] → VP ≠ VNP`) | `VFPT_eq_VW_of_VNP_subset_VP`, `VP_ne_VNP_of_VFPT_ne_VW_one`, `VP_ne_VNP_of_VFPT_ne_VW` | `Closure.lean`, `Collapse.lean` |
| Section 7 (`k`-clique `VW[1]`-completeness) | `cliqueFamily_isVWHardC`, `cliqueFamily_isVWCompleteC` | `CliqueCompleteness.lean` |
| Corollary 8.1 (`k`-permanent & single-cycle `k`-permanent `VW[1]`-hard) | `kPermFamily_isVWHardC`, `singleCyclePermFamily_isVWHardC` | `KPermanentHardness.lean` |
| Def. 8.2 (Bounded-cycle `k`-permanent `per_{≤ c, n, k}`) | `HasBoundedCycles`, `boundedCyclePermPoly`, `boundedCyclePermFamily` | `BoundedCycleGadgets.lean` |
| Theorem 8.3 (Bounded-cycle `k`-permanent `VW[t]`-hard for all `t`) | `boundedCyclePermFamily_six_isVWHardC`, `exists_boundedCyclePermFamily_isVWHardC` | `BoundedCyclePermHardness.lean` |

## Module Structure

- `Papers/lipics_ipec_2019_3.lean`: Umbrella barrel re-exporting all 16 submodules.
- `Defs.lean`: Core definitions of `FptBounded`, `ParamPolynomialFamily`, `VFPT`, `VFPTDeg`, `IsFptProjection`, `IsFptSubstitution`, `IsFptCReduction`, `UnboundedArithOp`, `VW`, `VWDeg`, and hardness/completeness predicates.
- `Closure.lean`: Closure and transitivity of all three reductions (Lemmas 4.9, 4.10, 4.12, 4.13, 4.17, 4.18) and hierarchy properties (Lemmas 6.1–6.3).
- `Collapse.lean`: Unbounded-to-binary circuit translation and the collapse theorem `VNP ⊆ VP → VFPT = VW[t]` (Theorem 6.4), connecting directly to `CslibFrontier.Computability.Circuit.Arithmetic.VP` and `VNP`.
- `VFPTExamples.lean`: Homogeneous-component extraction, weighted elementary symmetric polynomials, and Theorems 5.1 and 5.3.
- `CliqueAndRper.lean`: `k`-clique family membership in `VW[1]` and `VW_deg[1]` (Example 4.4), and Theorem 5.5 (`rper ∈ VFPT`).
- `KasteleynHomology.lean`, `KasteleynSubgraph.lean`, `GenusPermanent.lean`: Cellular homology over `ZMod 2` for bipartite ribbon graphs of genus `≤ g`, Kasteleyn signings (`4^g` Pfaffian sum), and Theorem 5.4 (`genusPermFamily_mem_VFPT`) over arbitrary fields (including characteristic `2`).
- `OracleLinearComb.lean`: Helper constructing an fpt-c-reduction from an fpt-sized linear combination of oracle evaluations.
- `CliqueCompleteness.lean`: Unconditional `VW[1]`-completeness of `cliqueFamily` under fpt-c-reductions over any commutative ring `K` (Section 7).
- `KPermanentHelpers.lean`, `KPermanentHardness.lean`: Color-coding, falling-factorial Lagrange interpolation, Eulerian-walk edge-permutation decomposition, and Corollary 8.1 (`kPermFamily_isVWHardC` and `singleCyclePermFamily_isVWHardC`).
- `BoundedCycleGadgets.lean`, `BoundedCycleNet.lean`, `BoundedCycleNetEval.lean`, `BoundedCyclePermHardness.lean`: Bounded-cycle permanent definition (Def. 8.2), coupler-block cancellation (`M_iff`, `M_or`, `M_add`), selector/wire constraint network evaluation, formula-to-network compiler, and Theorem 8.3 (`boundedCyclePermFamily_six_isVWHardC` and `exists_boundedCyclePermFamily_isVWHardC`).

## Formalization Notes

1. **Lemma 4.9 (`VFPT_deg` closure under fpt-projections):** An unconstrained fpt-projection of a `VFPT_deg` family need not remain degree-parameterized, because substituting a constant for a variable can break homogeneity: the witness `exists_fptProjection_vfptDeg_not_degParam` projects `X_1 ↦ 1` in the homogeneous degree-parameterized polynomial `X_0 + X_1` to yield the inhomogeneous polynomial `X_0 + 1`. Accordingly, `VFPTDeg.of_isFptProjection` proves `VFPT_deg` closure under the explicit hypothesis that the target family is degree-parameterized (`g.IsDegreeParameterized`).
2. **Lemma 4.10 (Transitivity of fpt-projections):** Following footnote 6 of Definition 4.8, `IsFptProjection` uses the inequality bound `n' ≤ r(n) * s(k)` for the target index, under which transitivity holds unconditionally (`IsFptProjection.trans`). By contrast, under the literal exact-equality requirement `n' = r(n) * s(k)` (`IsLiteralFptProjection`), transitivity fails: `not_trans_isLiteralFptProjection` exhibits a composition with combined index `n * k + 1`, which cannot be factored as `R(n) * S(k)` for any functions `R, S : ℕ → ℕ`.
3. **Lemma 4.18 (Transitivity of fpt-c-reductions):** Composing an fpt-c-reduction `f ≤_c^{fpt} g` with `g ≤_c^{fpt} h` replaces each `g`-oracle gate at query `(m, ℓ)` by an `h`-oracle circuit of size bounded by `p(m) * φ(ℓ)`. Because Definition 4.16 already bounds oracle query indices `m` by `q(n) * ψ(k)` for a polynomially bounded `q`, the substituted circuits remain fpt-sized in `(n, k)` without any extra hypothesis on `g`, yielding unconditional transitivity (`IsFptCReduction.trans`).
4. **Corollary 8.1 (Field characteristic for `k`-permanent hardness):** The reduction from `cliqueFamily` to `kPermFamily` and `singleCyclePermFamily` extracts the coefficient of `t` from products of falling factorials via Lagrange interpolation at integer nodes `0, 1, …, d`. Over a field of characteristic `0` (`[Field K] [CharZero K]`), all Vandermonde denominators are nonzero, yielding `kPermFamily_isVWHardC` and `singleCyclePermFamily_isVWHardC`.
5. **Theorem 8.3 (Explicit cycle bound `c = 6` and characteristic `≠ 2`):** The gadget construction uses `M_iff`, `M_or`, and `M_add` couplers together with a root cycle and selector gadgets whose non-target cycles all have length at most `6`, while the global scaling scalar `(4)^I * (-8)^A * (-2)^O` is a unit whenever `2 ≠ 0` in `K`. Over every field `[Field K] [NeZero (2 : K)]`, this yields the explicit constant `c = 6` (`boundedCyclePermFamily_six_isVWHardC` and `exists_boundedCyclePermFamily_isVWHardC`).
