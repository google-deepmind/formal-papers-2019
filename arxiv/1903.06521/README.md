# On Cayley Graphs of Basic Algebraic Structures (`arXiv:1903.06521v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Didier Caucal,
*On Cayley graphs of basic algebraic structures* (`arXiv:1903.06521v1`,
`cayleyter.tex`).

## Source & Attribution

- **Title**: *On Cayley graphs of basic algebraic structures*
- **Author(s)**: Didier Caucal
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1903.06521 (`arXiv:1903.06521v1`); arXiv cs.DM (2019)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every declaration lives in `namespace Papers.arxiv_1903_06521` and is proved **under standard
  Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external
  megatheorem axioms, and zero open-conjecture axioms.
- All 45 numbered items (3 corollaries, 18 facts, 11 lemmas, 3 propositions, and 10 theorems)
  across Sections 2–7 of `cayleyter.tex`, together with the paper's worked algebraic examples and
  structural counterexamples, are formalized and proved on canonical `Mathlib` algebraic structures
  (`Mul`, `CommMagma`, `MulOneClass`, `Semigroup`, `CommSemigroup`, `Monoid`, `CommMonoid`,
  `Group`, `CommGroup`, `IsLeftCancelMul`, `IsRightCancelMul`, `IsCancelMul`, `Submonoid.closure`,
  `Subsemigroup.closure`, `Subgroup.closure`), `FreeMonoid`, `Relation.ReflTransGen`, and
  `Digraph` (via `LabeledGraph.toDigraph`).
- **Implementation and formalization notes**:
  1. For the necessity of determinism in Proposition `ForwardVertexTransitive` (b) and (c)
     (`cayleyter.tex:697–704`), `example0Graph` formalizes the 3-vertex non-deterministic
     propagating graph `r ↔^a s ↔^a t` depicted in `example0.eps` (`arXiv:1903.06521v1`), proving
     it is not forward vertex-transitive and establishing the internally vertex-disjoint `aa`-walk
     separation between `s` and `r`, while the 4-vertex graph `prop3bGraph` directly witnesses
     non-elementary-propagation and non-forward-vertex-transitivity under the strict
     distinct-endpoint `LabeledGraph.ElementaryCycle` predicate.
  2. Example 10 path-operation formula (`cayleyter.tex:1583–1586`; detailed in
     [Formalization Notes](#formalization-notes)): grouping `m = 0` with `m > 0` produces
     `0 * (-1) = 1 ≠ -1` (`example10PaperMul_zero_neg_one`), leaving `example10PaperMul` without a
     left identity (`example10PaperMul_no_left_identity`). Separating the `m = 0` branch
     (`0 * n = n`) yields `example10Monoid`, realizing `example10Graph`.
  3. In the backward proof of `Theorem CancelSemigroup` (`cancelSemigroup_cayley_iff` in
     `SemigroupsAndSemilattices.lean`), left cancellation of `pathSemigroup` is proved directly by
     induction on the generating set rather than asserting that the extended graph `\widehat{G}` is
     globally propagating (which fails on graphs with directed cycles back to generators, such as
     finite groups); `Theorem CancelSemigroup` itself holds verbatim as stated.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_1903_06521.lean` | Top-level module re-exporting all 17 leaf modules |
| `Defs.lean` | `LabeledGraph` carrier, `Digraph` bridge, walks, chains, cycles, morphisms, propagation, generalized/full Cayley graphs |
| `GraphMorphisms.lean` | Section 2: `Lemma Isomorphism`, `Fact SourceComplet`, `Lemma AccessTransitive`, doubled-graph API |
| `CommutationAndPropagation.lean` | Section 3 (pt. 1): `Lemma Commutative`, `LoopProp`, `PropagatingReducible`, `CommutativeForward`, `ForwardTransitive`, `Fact SourcePropagating`, `SourceCompletePropagating` |
| `ElementaryCycles.lean` | Section 3 (pt. 2a): `Proposition ForwardVertexTransitive` parts (a)–(e) |
| `ChainProperties.lean` | Section 3 (pt. 2b): `Corollary ChainCommutative`, `Transitive`, `VertexTransitive`, `Lemma Chain-Commutative`, `PropagatingChainCommutative` |
| `GraphCounterexamples.lean` | Section 2–3 counterexamples: `example15`, `natSemilineGraph`, `intLineGraph`, `natInvSemilineGraph`, `linePlusLoopGraph` |
| `PropagationCounterexamples.lean` | Section 3 counterexamples: `example6`, `example4`, `example0`, and `prop3bGraph` |
| `Magmas.lean` | Section 4 (pt. 1): `Fact Magma`, `CancelMagma`, `1Root`, `LoopPropagating`, `CommutativeMagma`, `InvertibleMagma`, `Lemma EdgeProduct` |
| `MagmaCayley.lean` | Section 4 (pt. 2): `Proposition CayleyMagma`, `Theorem MagmaLeftIdentity`, `Theorem MagmaCommutativity` |
| `MagmaExamples.lean` | Section 4 worked examples: subtraction magma on `ℤ` (`example8.eps`) and 4-element commutative unital magma (`example7.eps`) |
| `MonoidProduct.lean` | Section 5 (pt. 1): `Fact OriginCayley`, `LeftCancel`, `RootCayley`, `Lemma PathProduct` |
| `MonoidExamples.lean` | Section 5 worked examples: `example5`, `example9`, `example10` (with boundary-branch counterexample and repair), and `example11` |
| `Monoids.lean` | Section 5 (pt. 2): `Fact CommutativeSemigroup`, `CayleyCommut`, `Theorem Monoid`, `RightMonoid`, `MonoidBis`, `MonoidCommutative` |
| `SemigroupExamples.lean` | Section 6 (pt. 1): `Fact Cancel`, `Fact CommutativeSemigroup`, `G_a`, `G_a ∪ G_b`, `ℕ × ℕ`, and `example14` |
| `SemigroupsAndSemilattices.lean` | Section 6 (pt. 2): `Theorem Semigroup`, `Theorem CancelSemigroup`, `Theorem Semilattice` |
| `GroupExamples.lean` | Section 7 (pt. 1): `Fact GroupTarget`, `Fact Group`, `Fact ConnectedCayley`, `example12`, and `example13` |
| `Groups.lean` | Section 7 (pt. 2): `Proposition ChainProduct` and `Theorem GroupBis` |

## Formalization Correspondence

All declarations below reside in `namespace Papers.arxiv_1903_06521`.

| Paper item (`cayleyter.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| `Lemma Isomorphism` (L244–249) | `LabeledGraph.isomorphism_of_rooted_hom` | `GraphMorphisms.lean` |
| `example15` (L269–275, `example15.eps`) | `example15Left`, `example15Right`, `example15ForwardHom`, `example15BackwardHom`, `example15_not_nonempty_iso` | `GraphCounterexamples.lean` |
| Semiline vs. vertex-transitive (L287–288) | `natSemilineGraph_isForwardVertexTransitive`, `natSemilineGraph_not_isVertexTransitive` | `GraphCounterexamples.lean` |
| `Fact SourceComplet` (L325–328) | `LabeledGraph.isSourceComplete_of_isForwardVertexTransitive`, `LabeledGraph.isSourceAndTargetComplete_of_isVertexTransitive` | `GraphMorphisms.lean` |
| `Lemma AccessTransitive` (L333–339) | `LabeledGraph.isForwardVertexTransitive_iff_adj_root`, `LabeledGraph.isVertexTransitive_iff_symmAdj` | `GraphMorphisms.lean` |
| `Lemma Commutative` (L425–428) | `LabeledGraph.isCommutative_iff_locallyCommutative` | `CommutationAndPropagation.lean` |
| `Lemma LoopProp` (L453–455) | `LabeledGraph.isLoopPropagating_of_locallyCommutative_oneRoot` | `CommutationAndPropagation.lean` |
| `Lemma PropagatingReducible` (L496–502) | `LabeledGraph.propagating_iff_exists_hom_reachableSubgraph` | `CommutationAndPropagation.lean` |
| `example6` (L520–527, `example6.eps`) | `example6Graph`, `example6Graph_confluent_r_imp_s`, `example6Graph_no_hom` | `PropagationCounterexamples.lean` |
| `Fact SourcePropagating` (L529–533) | `LabeledGraph.isSourceComplete_of_onePropagating`, `LabeledGraph.isOnePropagatingVertex_of_outSimple` | `CommutationAndPropagation.lean` |
| `example4` (L534–538, `example4.eps`) | `example4Graph`, `example4Graph_isDeterministic`, `example4Graph_isSourceComplete`, `example4Graph_no_isOnePropagatingVertex` | `PropagationCounterexamples.lean` |
| `Lemma CommutativeForward` (L542–546) | `LabeledGraph.isCommutative_of_propagating_locallyCommutative` | `CommutationAndPropagation.lean` |
| `Lemma ForwardTransitive` (L562–567) | `LabeledGraph.accessibleIso_iff_confluent` | `CommutationAndPropagation.lean` |
| `Fact SourceCompletePropagating` (L596–601) | `LabeledGraph.isSourceComplete_of_isOnePropagating`, `LabeledGraph.isSimple_of_isOnePropagating_outSimple`, `LabeledGraph.isOnePropagating_of_isSourceComplete_isSimple` | `CommutationAndPropagation.lean` |
| `Proposition ForwardVertexTransitive` (a)–(e) (L614–629) | `LabeledGraph.isPropagating_iff_elementaryCycle_imp`, `_isElementaryPropagating`, `_isForwardVertexTransitive`, `_step_confluent`, `_root_propagating` | `ElementaryCycles.lean` |
| Necessity of determinism in Prop. `ForwardVertexTransitive` (b)–(c) / `example0` (L697–704, `example0.eps`) | `example0Graph_*`, `example0Graph_internallyDisjoint_aa_s`, `example0Graph_not_internallyDisjoint_aa_r`, `prop3bGraph_*` | `PropagationCounterexamples.lean` |
| Inverse semiline (L705–710) | `natInvSemilineGraph_isCoRoot_zero`, `natInvSemilineGraph_isPropagatingVertex_zero`, `natInvSemilineGraph_not_isPropagating` | `GraphCounterexamples.lean` |
| `Corollary ChainCommutative` (L726–729) | `LabeledGraph.isChainCommutative_iff_locallyChainCommutative` | `ChainProperties.lean` |
| `Lemma Chain-Commutative` (L732–736) | `LabeledGraph.isChainCommutative_of_isCommutative` | `ChainProperties.lean` |
| `Lemma PropagatingChainCommutative` (L771–776) | `LabeledGraph.isChainCommutative_of_propagating_locallyCommutative` | `ChainProperties.lean` |
| `Corollary Transitive` (L787–793) | `LabeledGraph.vertexIso_iff_chain_confluent` | `ChainProperties.lean` |
| Line vs. semiline chain propagation (L796–799) | `intLineGraph_isChainPropagating`, `natSemilineGraph_not_isChainPropagating` | `GraphCounterexamples.lean` |
| `Corollary VertexTransitive` (a)–(e) (L804–826) | `LabeledGraph.isChainPropagating_iff_elementaryCycle_imp`, `_elemCycleLang_eq`, `_isVertexTransitive`, `_symmAdj_confluent`, `isVertexTransitive_iff_sourceTargetComplete_chainPropagating` | `ChainProperties.lean` |
| Disconnected line + loop (L827–832) | `linePlusLoopGraph_isChainPropagatingVertex_some`, `linePlusLoopGraph_not_isConnected`, `linePlusLoopGraph_not_isVertexTransitive` | `GraphCounterexamples.lean` |
| `Fact Magma` (L859–861) | `generalizedCayleyGraph_isDeterministic_isSourceComplete` | `Magmas.lean` |
| `Fact CancelMagma` (L868–872) | `generalizedCayleyGraph_isSimple`, `generalizedCayleyGraph_isCoDeterministic` | `Magmas.lean` |
| `Fact 1Root` (L876–878) | `leftIdentity_isOutSimple_oneRoot` | `Magmas.lean` |
| `Fact LoopPropagating` (L882–893) | `identity_isLoopPropagating` | `Magmas.lean` |
| `Fact CommutativeMagma` (L898–901) | `leftIdentity_isLocallyCommutative` | `Magmas.lean` |
| `Fact InvertibleMagma` (L909–918) | `leftInvertible_isTargetComplete`, `rightInvertible_isOneCoroot` | `Magmas.lean` |
| `Lemma EdgeProduct` (L923–1044) | `edgeProduct`, `edgeMul`, `edgeProduct_*`, `restrictLabels_eq_generalizedCayleyGraph` | `Magmas.lean` |
| `Proposition CayleyMagma` (L1047–1074) | `cayleyMagma_characterization` | `MagmaCayley.lean` |
| `Theorem MagmaLeftIdentity` (L1079–1172) | `magmaLeftIdentity_iff`, `unitalMagma_iff` | `MagmaCayley.lean` |
| Subtraction magma example (L1175–1195, `example8.eps`) | `subtractionMagmaMul`, `unitalSubtractionMagma`, `example_subtraction_magma` | `MagmaExamples.lean` |
| `Theorem MagmaCommutativity` (L1198–1304) | `commUnitalMagma_iff` | `MagmaCayley.lean` |
| 4-element magma example (L1306–1332, `example7.eps`) | `FourMagma`, `fourMagmaGraph`, `example_fourElement_commUnitalMagma` | `MagmaExamples.lean` |
| `Fact OriginCayley` (L1346–1369) | `generalizedCayleyGraph_one_isPropagating_outSimple`, `cayleyGraph_one_isPropagating_outSimple` | `MonoidProduct.lean` |
| `Fact CommutativeSemigroup` (L1373–1386) | `generalizedCayleyGraph_commSemigroup_isCommutative`, `generalizedCayleyGraph_commMonoid_isCommutative` | `SemigroupExamples.lean`, `Monoids.lean` |
| `Fact LeftCancel` (L1391–1408) | `generalizedCayleyGraph_isPropagating_of_isLeftCancelMul`, `cayleyGraph_isPropagating_of_isLeftCancelMul` | `MonoidProduct.lean` |
| `Fact RootCayley` (L1415–1418) | `submonoid_closure_eq_top_iff_isRoot`, `cayleyGraph_isRoot_one_iff` | `MonoidProduct.lean` |
| `Fact CayleyCommut` (L1422–1440) | `cayleyGraph_monoid_isCommutative_iff`, `cayleyGraph_monoid_isCommutative_iff'` | `Monoids.lean` |
| `Lemma PathProduct` (L1446–1498) | `pathProduct`, `pathMonoid`, `pathCommMonoid`, `pathProduct_*`, `eq_generalizedCayleyGraph_pathMonoid` | `MonoidProduct.lean` |
| `Theorem Monoid` (L1502–1512) | `monoid_cayley_iff`, `commMonoid_cayley_iff` | `Monoids.lean` |
| `example5` (L1515–1536, `example5.eps`) | `example5Graph`, `example5Monoid`, `example5Graph_isCayleyGraphOfMonoid`, `example5Graph_pathProduct_eq` | `MonoidExamples.lean` |
| `example9` (L1537–1556, `example9.eps`) | `example9Graph`, `example9CommMonoid`, `example9Graph_isCayleyGraphOfMonoid`, `example9Graph_pathProduct_eq` | `MonoidExamples.lean` |
| `Theorem RightMonoid` (L1558–1570) | `rightCancelMonoid_cayley_iff`, `rightCancelCommMonoid_cayley_iff` | `Monoids.lean` |
| `example10` & repair (L1573–1586, `example10.eps`) | `example10PaperMul_no_left_identity`, `example10Graph_ne_paperMul_cayleyGraph`, `example10Monoid`, `example10Monoid_isRightCancelMul`, `example10Graph_pathProduct_eq` | `MonoidExamples.lean` |
| `Theorem MonoidBis` (L1589–1603) | `leftCancelMonoid_cayley_iff`, `leftCancelMonoid_cayley_iff_forwardVertexTransitive`, `cancelMonoid_cayley_iff`, `cancelMonoid_cayley_iff_forwardVertexTransitive` | `Monoids.lean` |
| `Theorem MonoidCommutative` (L1607–1620) | `leftCancelCommMonoid_cayley_tfae`, `cancelCommMonoid_cayley_tfae` | `Monoids.lean` |
| `example11` (L1623–1639, `example11.eps`) | `example11Graph`, `example11CommMonoid`, `example11CommMonoid_isCancelMul`, `example11Graph_isCayleyGraphOfMonoid`, `example11Graph_pathProduct_eq` | `MonoidExamples.lean` |
| `Theorem Semigroup` (L1652–1723) | `semigroup_cayley_iff`, `commSemigroup_cayley_iff`, `semigroup_cayley_caucal_iff`, `commSemigroup_cayley_caucal_iff` | `SemigroupsAndSemilattices.lean` |
| `G_a` and `G_a ∪ G_b` on `ℤ \ {0}` (L1726–1739) | `gaGraph_not_isCayleyGraphOfSemigroup`, `gaGraph_isGeneralizedCayleyGraph_of_monoid`, `gaUbSemigroup`, `gaUbGraph_isCayleyGraphOfSemigroup` | `SemigroupExamples.lean` |
| `Fact Cancel` (L1742–1755) | `generalizedCayleyGraph_semigroup_isPropagating`, `cayleyGraph_semigroup_isPropagating` | `SemigroupExamples.lean` |
| `Theorem CancelSemigroup` (L1760–1811) | `cancelSemigroup_cayley_iff`, `cancelCommSemigroup_cayley_iff`, `cancelSemigroup_cayley_caucal_iff`, `cancelCommSemigroup_cayley_caucal_iff` | `SemigroupsAndSemilattices.lean` |
| `(ℕ × ℕ, *)` semigroup example (L1814–1823) | `natProdGraph`, `natProdCommSemigroup`, `natProdCommSemigroup_isCancelMul`, `natProdGraph_isCayleyGraphOfSemigroup` | `SemigroupExamples.lean` |
| `Theorem Semilattice` (L1827–1857) | `semilattice_cayley_iff`, `semilattice_cayley_caucal_iff` | `SemigroupsAndSemilattices.lean` |
| `example14` semilattice (L1860–1880, `example14.eps`) | `example14Graph`, `example14CommSemigroup`, `example14CommSemigroup_isSemilattice`, `example14Graph_isCayleyGraphOfSemilattice` | `SemigroupExamples.lean` |
| `Fact GroupTarget` (L1893–1901) | `generalizedCayleyGraph_group_isTargetComplete`, `cayleyGraph_group_isTargetComplete` | `GroupExamples.lean` |
| `Fact Group` (L1906–1927) | `generalizedCayleyGraph_group_isChainPropagating`, `generalizedCayleyGraph_group_isChainPropagatingVertex`, `cayleyGraph_group_isChainPropagatingVertex` | `GroupExamples.lean` |
| `Fact ConnectedCayley` (L1936–1939) | `subgroup_closure_eq_top_iff_isConnected`, `subgroup_closure_eq_top_iff_cayleyGraph_isConnected` | `GroupExamples.lean` |
| `Proposition ChainProduct` (L1942–2004) | `chainProduct`, `chainMonoid`, `chainProduct_isRightCancelMul`, `chainCommMonoid`, `chainGroup`, `chainCommGroup`, `eq_generalizedCayleyGraph_chainGroup` | `Groups.lean` |
| `Theorem GroupBis` (L2009–2033) | `group_cayley_tfae`, `group_cayley_tfae_of_nonempty`, `commGroup_cayley_tfae`, `commGroup_cayley_tfae_of_nonempty` | `Groups.lean` |
| `example12` abelian group (L2036–2049, `example12.eps`) | `example12Graph`, `example12CommGroup`, `example12Graph_isCayleyGraphOfGroup`, `example12Graph_properties` | `GroupExamples.lean` |
| `example13` non-abelian group (L2050–2054, `example13.eps`) | `example13Graph`, `example13Group`, `example13Group_not_comm`, `example13Graph_isCayleyGraphOfGroup`, `example13Graph_not_isCommutative` | `GroupExamples.lean` |

## Formalization Notes

This section records a minor boundary-branch discrepancy identified while formalizing Didier Caucal,
*On Cayley graphs of basic algebraic structures* (`arXiv:1903.06521v1`,
`cayleyter.tex`). All 45 numbered items (Corollaries, Facts,
Lemmas, Propositions, and Theorems) hold verbatim and are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`); the discrepancy below occurs in an illustrative
worked example and is accompanied by a compiling counterexample and sharp repair.

### Example 10 `m ≥ 0` boundary branch (`cayleyter.tex:1583–1586`, `arXiv:1903.06521v1`)

- **Compiled statement**: For the Cayley graph depicted in `example10.eps` on `ℤ` with
  `0 →^a 1`, `0 →^b -1`, `m →^{a,b} m + 1` for `m > 0`, and `m →^{a,b} m - 1` for `m < 0`, the
  path-operation from `0` (`cayleyter.tex:1583–1586`) is written as
  $$m \ast n = \begin{cases} m + |n| & \text{if } m \ge 0, \\ m - |n| & \text{if } m < 0. \end{cases}$$
- **Discrepancy**: Including `m = 0` in the `m ≥ 0` branch gives `0 * (-1) = 0 + |-1| = 1`,
  whereas the edge `0 →^b -1` generated by `-1` requires `0 * (-1) = -1` and a monoid structure
  with identity `0` requires `0 * n = n` for all `n : ℤ`. In fact, no integer is a left identity
  for this literal formula.
- **Formal counterexample (`Papers/arxiv_1903_06521/MonoidExamples.lean`)**:
  - `Papers.arxiv_1903_06521.example10PaperMul_zero_neg_one`: proves `example10PaperMul 0 (-1) = 1`.
  - `Papers.arxiv_1903_06521.example10PaperMul_no_left_identity`: proves
    `¬ ∃ e : ℤ, ∀ n : ℤ, example10PaperMul e n = n`.
  - `Papers.arxiv_1903_06521.example10Graph_ne_paperMul_cayleyGraph`: proves `example10Graph`
    differs from `@generalizedCayleyGraph ℤ ⟨example10PaperMul⟩ {1, -1} Bool emb` for every
    embedding `emb : ({1, -1} : Set ℤ) ↪ Bool`.
- **Sharp repair**: Separating the `m = 0` case (`0 * n = n`, keeping `m + |n|` for `m > 0` and
  `m - |n|` for `m < 0`) yields `example10Mul` and the right-cancellative monoid
  `example10Monoid` (`example10Monoid_isRightCancelMul`, `example10Monoid_closure`), whose
  generalized Cayley graph equals `example10Graph` (`example10Graph_eq_generalizedCayleyGraph`)
  and agrees with `pathProduct` at `0` (`example10Graph_pathProduct_eq`).
