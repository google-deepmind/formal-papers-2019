# Reduction of Quasi-Lattices to Lattices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of C. Ganesa Moorthy and SG. Karpagavalli, *"Reduction of Quasi-Lattices
to Lattices"* (`arXiv:1905.04834v1`).

## Formalization Notes

All citations refer to the compiled LaTeX source (`main.tex`,
strictly before `\end{document}`) of C. Ganesa Moorthy and SG. Karpagavalli, *"Reduction of
Quasi-Lattices to Lattices"*, `arXiv:1905.04834v1` (`2019-05-12`).

### Note

#### 1. Singleton minimal-upper-bound and maximal-lower-bound characterization of lattices (`main.tex`, Section 2, line 127; invoked in lines 133 and 147, `arXiv:1905.04834v1`)

- **Compiled statement and proof usage**: Section 2 (`main.tex`, line 127) states that a partially
  ordered set $(P, \leq)$ *"is a lattice if and only if $\{a\}\vee \{b\}$ and $\{a\}\wedge \{b\}$
  are singleton subsets of $P$, for any $a,b \in P$."* The proofs of Theorem 2.3 (`main.tex`,
  line 133) and Theorem 3.2 (`main.tex`, line 147) both conclude that $(P, \leq)$ is a lattice
  directly from the fact that $\{x\}\wedge\{y\}$ and $\{x\}\vee\{y\}$ contain a unique element.
- **Note**: In every lattice, $\{a\}\vee\{b\} = \{a \sqcup b\}$ and
  $\{a\}\wedge\{b\} = \{a \sqcap b\}$ are singletons. However, on an infinite poset $(P, \leq)$
  (note that Section 3 considers arbitrary infinite families of ideals and filters), singleton
  minimal-upper-bound and maximal-lower-bound sets do not suffice to make $(P, \leq)$ a lattice:
  the ordinal sum
  $$P = \{0\} \oplus (\mathbb{N} \sqcup \{y\}) \oplus (\{u\} \sqcup \mathbb{N}^{\mathrm{op}}) \oplus \{1\}$$
  is a nonempty bounded poset and a quasi-lattice in which $\{a\}\vee\{b\}$ and $\{a\}\wedge\{b\}$
  are singletons for all $a, b \in P$, yet $\{x_0, y\}$ has upper bounds
  $\{u\} \cup \{c_n : n \in \mathbb{N}\} \cup \{1\}$ with no least upper bound (since $u$ is
  incomparable with the infinite descending chain $c_0 > c_1 > \cdots$, which has no minimal
  element), and dually $\{u, c_0\}$ has no greatest lower bound. Importantly, **Theorem 2.3**
  (associative quasi-lattices are lattices) and **Theorem 3.2** (modular quasi-lattices are
  lattices) **remain unconditionally true** on arbitrary finite or infinite quasi-lattices without
  adding any chain hypothesis: once $\{x\}\vee\{y\} = \{u\}$ is a singleton, for any upper bound
  $c$ of $\{x, y\}$ associativity gives $\{u\}\vee\{c\} = \{x\}\vee(\{y\}\vee\{c\}) = \{c\}$ and
  modularity gives $\{u\} = \{x\}\vee(\{y\}\wedge\{c\}) = \{u\}\wedge\{c\}$, yielding $u \leq c$
  in both settings.
- **Counterexample witness (`Errata.lean`)**: `Papers.arxiv_1905_04834.SingletonBoundPoset`,
  `instPartialOrderSingletonBoundPoset`, `instIsQuasiLatticeSingletonBoundPoset`,
  `singletonBoundPoset_exists_singleton_qJoin`, `singletonBoundPoset_exists_singleton_qMeet`,
  `not_exists_isLUB_singletonBoundPoset`, `not_isLatticeOrder_singletonBoundPoset`, and
  `exists_quasiLattice_singleton_bounds_not_isLatticeOrder`.
- **Amended statements (`AssociativeModular.lean`)**:
  `IsLatticeOrder.exists_singleton_qJoin_qMeet` (unconditional forward direction),
  `isLatticeOrder_iff_singleton_of_wellFounded` (sharp equivalence under
  `[WellFoundedLT P] [WellFoundedGT P]`), `isLatticeOrder_iff_singleton_of_finite` (under
  `[Finite P]`), together with the unconditional proofs of Theorem 2.3
  (`isAssocQuasiLattice_iff_isLatticeOrder`) and Theorem 3.2
  (`IsModularQuasiLattice.isLatticeOrder`).

#### 2. Condition `(*)` for the kernel congruence of a surjective q-lattice homomorphism (`main.tex`, Theorem 4.5 Second Part, lines 189 and 198–199, `arXiv:1905.04834v1`)

- **Compiled statement and proof step**: The second part of Theorem 4.5 (`main.tex`, line 189)
  states that if $T : P \to L$ is a surjective q-lattice homomorphism from a quasi-lattice $P$ onto
  a lattice $L$, then $\{T^{-1}(a) : a \in L\}$ defines a partition that induces a congruence
  relation satisfying Condition `(*)` of Definition 4.4. In the proof (`main.tex`, line 198), from
  $[a_1 \vee b_1] \leq [d_1]$ in $P/\theta$, the argument infers the existence of $a_2 \in T^{-1}(a)$
  and $b_2 \in T^{-1}(b)$ with $d_1 \geq a_2 \vee b_2$, treating an arbitrary element
  $w \in T^{-1}(a \vee b)$ satisfying $w \leq d_1$ as lying in (or above an element of)
  $\{a_2\} \vee \{b_2\}$.
- **Note**: For every surjective q-lattice homomorphism $T : P \to L$ onto a lattice $L$,
  $\{T^{-1}(\{a\}) : a \in L\}$ unconditionally forms a partition of $P$, $\theta = \ker T$
  unconditionally forms a quasi-lattice congruence on $P$, and the quotient poset $P / \ker T$ is
  unconditionally order-isomorphic (hence lattice-isomorphic) to $L$. However, on an infinite
  quasi-lattice $P$ without descending/ascending chain conditions, $\ker T$ need not satisfy
  Condition `(*)` of Definition 4.4: in `HomKernelPoset` mapped surjectively onto `Bool × Bool` by
  `homKernelMap`, `alphaChain 0 ≤ upperZ 0 0 0` and `betaChain 0 ≤ upperZ 0 0 0` lie in distinct
  fibers `(true, false)` and `(false, true)`, yet for every `a = alphaChain i` in the first fiber
  and `b = betaChain j` in the second fiber, `{a} ∨ {b} = {upperU i j}` contains no element
  `≤ upperZ 0 0 0`.
- **Counterexample witness (`Errata.lean`)**: `Papers.arxiv_1905_04834.HomKernelPoset`,
  `homKernelMap`, `instIsQuasiLatticeHomKernelPoset`, `homKernelMap_surjective`,
  `isQLatticeHom_homKernelMap`, `homKernelPoset_qJoin_alphaChain_betaChain`,
  `not_isStarCondition_ker_homKernelMap`, and
  `exists_surjective_isQLatticeHom_not_isStarCondition`.
- **Amended statements (`Congruence.lean`)**:
  - Unconditional kernel theorems: `classes_ker_eq_range_preimage`,
    `isPartition_preimage_of_surjective`, `isQuasiCongruence_ker`, `kerQuasiCongruence`, and
    `quotientKerOrderIso` ($P / \ker T \simeq_o L$).
  - Amended Condition `(*)` theorems: `isStarCondition_ker_of_wellFounded` and
    `fundamental_homomorphism_converse_of_wellFounded` (under
    `[WellFoundedLT P] [WellFoundedGT P]`), with finite specializations
    `isStarCondition_ker_of_finite` and `fundamental_homomorphism_converse_of_finite` (under
    `[Finite P]`).

### Formalization Notes

- **Typographical variable in Definition 4.1(ii) (`main.tex`, line 172)**: Clause (ii) of
  $A \equiv B \pmod{\theta}$ is printed as *"to each $b \in B$, there is an $a \in B$ such that
  $a \equiv b \pmod{\theta}$"*, a typographical slip for $a \in A$ (with $a \in B$, reflexivity of
  $\theta$ makes clause (ii) hold trivially and destroys symmetry of $\equiv$ on nonempty subsets,
  as recorded in `not_symmetric_literalSetRelClause_bool` in `Errata.lean`). `SetRel` in
  `Congruence.lean` formalizes the symmetric relation
  `(∀ a ∈ A, ∃ b ∈ B, θ a b) ∧ (∀ b ∈ B, ∃ a ∈ A, θ a b)` used in Lemma 4.2 and Theorem 4.5.
- **Minor terminological slips in prose (`main.tex`, lines 30, 109, 141, 169, 180)**:
  - Section 1 (`main.tex`, line 30) writes *"Every quasi-lattice is a lattice"* for *"Every lattice
    is a quasi-lattice"* (cf. Example 1.1 on lines 32–34, which constructs a non-lattice
    quasi-lattice).
  - Definition 2.1 (`main.tex`, line 109) writes *"associative lattice"* for *"associative
    quasi-lattice"* (cf. line 122 and Theorem 2.3), the proof of Theorem 3.2 (`main.tex`, line 141)
    writes *"modular lattice"* for *"modular quasi-lattice"*, Definition 4.1 (`main.tex`, line 169)
    writes *"quasi-order lattice"* for *"quasi-lattice"*, and Definition 4.3 (`main.tex`, line 180)
    writes $\forall x, y \in P$ for $\forall x, y \in P_1$.
- **Poset nonemptiness convention (`main.tex`, line 31)**: Section 1 defines posets on nonempty
  sets. All positive theorems in `Defs.lean`, `AssociativeModular.lean`, and `Congruence.lean` hold
  without requiring `[Nonempty P]`, while every counterexample poset in `Defs.lean` and
  `Errata.lean` (`Fig1Poset`, `SingletonBoundPoset`, `HomKernelPoset`) is explicitly inhabited and
  nonempty.

## Source & Attribution

- **Title**: *Reduction of Quasi-Lattices to Lattices*
- **Author(s)**: C. Ganesa Moorthy, SG. Karpagavalli
- **Copyright**: Copyright © 2019 C. Ganesa Moorthy, SG. Karpagavalli (retained under CC BY 4.0;
  no separate verbatim copyright notice appears in the compiled LaTeX source).
- **Source**: <https://arxiv.org/abs/1905.04834> (`arXiv:1905.04834v1`, 2019-05-12); arXiv
  `math.CO` (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (<https://creativecommons.org/licenses/by/4.0/>, legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_1905_04834.lean` and
  `Papers/arxiv_1905_04834/*.lean`) and companion `README.md` is an AI-generated
  mathematical formalization adapted from `arXiv:1905.04834v1`, with explicit infinite-poset
  statement repairs and counterexamples documented in `## Formalization Notes`.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:1905.04834v1` (`2019-05-12`, all compiled content strictly before
  `\end{document}` in `main.tex`, including the Hasse diagram in
  Figure 1).
- **Discrepancies and repairs**: Two compiled statements in `arXiv:1905.04834v1` do not hold on
  arbitrary infinite quasi-lattices without chain conditions and are formalized in amended form
  alongside explicit counterexamples in [Errata.lean](Papers/arxiv_1905_04834/Errata.lean) and `## Formalization Notes`:
  1. **Singleton `qJoin`/`qMeet` characterization of lattices (`main.tex`, Section 2, line 127)**:
     In a lattice, `{a} ∨ {b}` and `{a} ∧ {b}` are singletons (`IsLatticeOrder.exists_singleton_qJoin_qMeet`),
     and the converse holds under `[WellFoundedLT P] [WellFoundedGT P]` (in particular `[Finite P]`;
     `isLatticeOrder_iff_singleton_of_wellFounded`, `isLatticeOrder_iff_singleton_of_finite`). On
     general infinite posets, `SingletonBoundPoset` (`{0} ⊕ (ℕ ⊔ {y}) ⊕ ({u} ⊔ ℕᵒᵖ) ⊕ {1}`) is a
     nonempty bounded quasi-lattice in which every `qJoin {a} {b}` and `qMeet {a} {b}` is a
     singleton, yet `{leftChain 0, midRight}` has no least upper bound
     (`not_isLatticeOrder_singletonBoundPoset`). Notably, **Theorem 2.3** (associative
     quasi-lattices are lattices) and **Theorem 3.2** (modular quasi-lattices are lattices) still
     hold **unconditionally** on all finite and infinite quasi-lattices via associativity and
     modularity (`isAssocQuasiLattice_iff_isLatticeOrder`, `IsModularQuasiLattice.isLatticeOrder`).
  2. **Condition `(*)` for kernels of surjective q-lattice homomorphisms (`main.tex`, Theorem 4.5
     Second Part, lines 189 and 198–199)**: For every surjective q-lattice homomorphism `T : P → L`
     onto a lattice `L`, `{T ⁻¹' {a} | a : L}` unconditionally forms a partition of `P`, `Setoid.ker T`
     unconditionally forms a congruence relation on `P`, and the quotient poset `(P / ker T, ≤)` is
     unconditionally order-isomorphic to `L` (`isPartition_preimage_of_surjective`,
     `kerQuasiCongruence`, `quotientKerOrderIso`). Under `[WellFoundedLT P] [WellFoundedGT P]` (in
     particular `[Finite P]`), `Setoid.ker T` also satisfies Condition `(*)` of Definition 4.4
     (`isStarCondition_ker_of_wellFounded`, `isStarCondition_ker_of_finite`); without chain
     conditions, `homKernelMap : HomKernelPoset → Bool × Bool` exhibits a surjective q-lattice
     homomorphism from a nonempty bounded quasi-lattice onto the four-element Boolean lattice whose
     kernel fails Condition `(*)` (`not_isStarCondition_ker_homKernelMap`).

## Module Structure & Source Correspondence

All declarations live inside `namespace Papers.arxiv_1905_04834`.

| Module | Paper sections & results | Key declarations |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_1905_04834/Defs.lean) | Sec. 1: maximal lower / minimal upper bounds, quasi-lattices, `qJoin`/`qMeet`, Example 1.1 & Figure 1 | `IsMaxLowerBound`, `IsMinUpperBound`, `qJoin`, `qMeet`, `IsQuasiLattice`, `IsLatticeOrder`, `IsLatticeOrder.toLattice`, `Fig1Poset`, `instIsQuasiLatticeFig1Poset`, `fig1_qJoin_x_y`, `not_isLatticeOrder_fig1Poset`, `fig1_qJoin_not_assoc` |
| [AssociativeModular.lean](Papers/arxiv_1905_04834/AssociativeModular.lean) | Sec. 2 (Def. 2.1, Prop. 2.2, Thm. 2.3) & Sec. 3 (Defs. 3.1, 3.3, 3.4, Thm. 3.2, Notation 3.5, Prop. 3.6) | `IsAssocQuasiLattice`, `isAssocQuasiLattice_iff_elementwise`, `quasiLattice_identities`, `isAssocQuasiLattice_iff_isLatticeOrder`, `IsModularQuasiLattice`, `IsModularQuasiLattice.isLatticeOrder`, `IsModularQuasiLattice.toIsModularLattice`, `QuasiIdeal`, `QuasiFilter`, `IsSubQuasiLattice`, `IsConvexSubset`, `instCompleteLatticeQuasiIdeal`, `instCompleteLatticeOrderDualQuasiFilter` |
| [Congruence.lean](Papers/arxiv_1905_04834/Congruence.lean) | Sec. 4: Defs. 4.1, 4.3, 4.4, congruence lattice & sublattice of `Setoid P`, Lemma 4.2, Thm. 4.5 | `SetRel`, `IsQuasiCongruence`, `QuasiCongruence`, `instCompleteLatticeQuasiCongruence`, `quasiCongruenceSublattice`, `IsQuasiCongruence.rel_of_mem_qMeet_mem_qJoin_Icc`, `IsQLatticeHom`, `QLatticeHom`, `IsStarCondition`, `QuasiCongruence.isLatticeOrder_quotient`, `QuasiCongruence.quotientLattice`, `QuasiCongruence.isQLatticeHom_mk`, `isPartition_preimage_of_surjective`, `kerQuasiCongruence`, `quotientKerOrderIso`, `isStarCondition_ker_of_wellFounded` |
| [Errata.lean](Papers/arxiv_1905_04834/Errata.lean) | Infinite-poset counterexamples for Sec. 2 (line 127) and Thm. 4.5 Second Part (lines 189, 198–199), plus Def. 4.1(ii) note | `SingletonBoundPoset`, `singletonBoundPoset_exists_singleton_qJoin`, `singletonBoundPoset_exists_singleton_qMeet`, `not_isLatticeOrder_singletonBoundPoset`, `exists_quasiLattice_singleton_bounds_not_isLatticeOrder`, `HomKernelPoset`, `homKernelMap`, `isQLatticeHom_homKernelMap`, `not_isStarCondition_ker_homKernelMap`, `exists_surjective_isQLatticeHom_not_isStarCondition`, `not_symmetric_literalSetRelClause_bool` |
| [../arxiv-1905.04834.lean](Papers/arxiv_1905_04834/) | Umbrella module re-exporting all submodules | Exports `Defs`, `AssociativeModular`, `Congruence`, `Errata` |
