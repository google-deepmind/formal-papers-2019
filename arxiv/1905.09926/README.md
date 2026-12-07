# Rough sets and three-valued structures (`arXiv:1905.09926v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Luisa Iturrioz's paper *"Rough sets and three-valued structures"*.

## Formalization Notes

Reference version: `arXiv:1905.09926v1` (`2019-05-19`), `main.tex`
(published in *Logic at Work*, Chapter 33, Orłowska E. (ed.), Physica-Verlag, Heidelberg, 1999,
pp. 596–603).

None.

## Source & Attribution

- **Title**: *Rough sets and three-valued structures*
- **Author(s)**: Luisa Iturrioz
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/1905.09926 (`arXiv:1905.09926v1`, 2019-05-19); published in
  *Logic at Work*, chapter 33, Orłowska E. (ed.), *Essays Dedicated to the Memory of Helena
  Rasiowa*, Physica-Verlag, Heidelberg, 1999, pp. 596–603.
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, remarks, and structural properties across Sections
2–4 of `main.tex` (`arXiv:1905.09926v1`) are formalized in Lean 4 under standard Lean axioms.

## Structure & Correspondence

### Shared Algebraic Library (`PaperLib.Order.Lattice.LukasiewiczAlgebra`)

- `PaperLib.Order.Lattice.LukasiewiczAlgebra.Basic`: `Order.ThreeValuedLukasiewiczAlgebra`,
  necessity operator $\Delta$ (`Order.ThreeValuedLukasiewiczAlgebra.delta`), Moisil's determination
  principle (`eq_of_nabla_eq_of_delta_eq`), Kleene regularity (`isKleeneRegular`), Boolean algebra
  of invariant elements (`NablaInvariant`), Heyting (`toHeytingAlgebra`) and regular double Stone
  (`stone_identity`, `dualPseudocompl`, `eq_of_inv_nabla_eq_of_dualPseudocompl_eq`) structures,
  centers (`IsCenter`, `Order.CenteredThreeValuedLukasiewiczAlgebra`), homomorphisms/isomorphisms
  (`Order.LukasiewiczThreeHom`, `Order.LukasiewiczThreeEquiv`), and separating models
  (`BooleanAlgebra`, `KleeneThreeChain`, `DeMorganDiamond`).
- `PaperLib.Order.Lattice.LukasiewiczAlgebra.PrimeFilter`: prime filters (`PrimeFilter`) on De
  Morgan algebras, the Białynicki-Birula–Rasiowa involution (`bbrInv`), Kleene comparability
  (`bbrInv_comparable_of_kleene`), chain decomposition (`chainRel`, `comparable_iff_eq_or_eq_bbrInv`),
  the Stone order-embedding (`stoneHom`, `stoneSet_injective`), modal prime-filter complementation,
  and positive/sharpness prime-filter witnesses.

### Paper Formalization (`Papers.arxiv_1905_09926`)

| Paper section / item (`main.tex`) | Module | Main Lean declarations |
|:--- |:--- |:--- |
| §2 Equivalence partitions, $M$, $L$, Halmos `(M0)`–`(M2)`, $M(B)$, Information Systems (lines 84–143) | `Preliminaries.lean` | `eqvSetoid`, `eqvPartition`, `isPartition_eqvPartition`, `upperApprox`, `lowerApprox`, `approxMonadicBooleanAlgebra`, `isMonadicQuantifier_iff_halmos`, `monadicFixedSubalgebra`, `InformationSystem`, `indiscernibilityRel`, `indiscernibility_lower_subset_upper`, `sampleInfoSystem` |
| §3 Rough-set algebra $B^*$, identities `(*)`–`(**)`, **Theorem 3.1**, Moisil **Remark**, Heyting/Kleene/Stone/double Stone consequences (lines 151–203, 381–385) | `RoughSetAlgebra.lean` | `monteiroInter`, `monteiroUnion`, `monteiroInter_eq_union`, `monteiroUnion_eq_inter`, `RoughSet`, `RoughSet.instThreeValuedLukasiewiczAlgebra`, `MoisilPair`, `MoisilPair.instCenteredThreeValuedLukasiewiczAlgebra`, `roughSetToMoisil`, `RoughSet.has_center_iff_no_singleton_class`, `roughSet_heyting_adjunction`, `roughSet_kleene_regular`, `roughSet_doubleStone_determination` |
| §3 Prime filters, $g(P)$, $R_{Ob}$, **Lemma 3.1**, **Lemma 3.2**, `(1)`–`(6)`, **Theorem 3.2 (Representation Theorem)** (lines 206–305) | `Representation.lean` | `eqvClass_chainRel_eq`, `primeFilter_mem_of_nabla_mem`, `primeFilter_delta_mem_bbrInv`, `upperApprox_chainRel_stoneSet_nabla`, `upperApprox_chainRel_stoneSet`, `lowerApprox_chainRel_stoneSet_delta`, `lowerApprox_chainRel_stoneSet`, `stoneSet_inv_nabla_eq`, `stoneSet_inv_delta_eq`, `roughRepHom`, `RoughSetImage`, `roughRepEquiv`, `kleeneThreeChain_roughRepHom_bijective`, `kleeneThreeChainRoughRepEquiv`, `natSet_roughRepHom_not_surjective` |
| §4 Monteiro congruence $\equiv$, quotient $\mathcal{P}(Ob)/\equiv$, $\mu_A$, **Proposition 4.1** (lines 309–350) | `Membership.lean` | `monteiroRel`, `RoughQuotient`, `RoughQuotient.instThreeValuedLukasiewiczAlgebra`, `roughQuotientEquivRoughSet`, `roughMem`, `roughMemQuot_injective`, `roughMem_monteiroUnion_cases`, `roughMem_monteiroUnion`, `roughMem_monteiroInter`, `roughMem_compl`, `roughTruth`, `sampleInfoSystem_monteiro_roughMem_0` |

## Building & Checking

```bash
lake build
lake exe axioms --module 'Papers.arxiv_1905_09926'
```
