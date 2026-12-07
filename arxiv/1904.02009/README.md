# Hausdorffness of General Compactifications (`arXiv:1904.02009`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of S. Ramkumar and C. Ganesa Moorthy, *Hausdorffness of General Compactifications* (*Asia Pacific Journal of Mathematics*, 2019).

## Source & Attribution

- **Title**: *Hausdorffness of General Compactifications*
- **Author(s)**: S. Ramkumar, C. Ganesa Moorthy
- **Copyright**: Copyright © 2019 S. Ramkumar, C. Ganesa Moorthy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1904.02009 (`arXiv:1904.02009v1`); DOI: https://doi.org/10.28924/APJM/6-7; Asia Pacific Journal of Mathematics; 2019
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, lemmas, theorems, remarks, and concrete examples in `arXiv:1904.02009` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`), with zero `sorry`s and zero custom axioms:

1. **Čech map fibers & interior fiber rigidity (Sections 1–2)**: Every Hausdorff compactification $C$ of a Tychonoff space $X$ receives a continuous surjection `cechMap C : StoneCech X → C` whose point fibers form a partition `cechFiberPartition C` of $\beta X$ into compact sets fixing each singleton $\{\eta_X(x)\}$ (`singleton_stoneCechUnit_mem_cechFiberPartition`), and any morphism $f : C_1 \to C_2$ satisfies $f^{-1}(\{C_2.\mathrm{emb}(x)\}) = \{C_1.\mathrm{emb}(x)\}$ (`lemma_2_1`, `lemma_2_1_unbundled`).
2. **Magill's collapse construction (Section 2)**: Given a pairwise disjoint, locally finite family $\{K_i\}_{i \in I}$ of compact subsets of a Hausdorff space, each $K_m$ admits an open neighborhood disjoint from all $K_j$ ($j \ne m$) (`lemma_2_2`). When $\{K_i\}_{i \in I}$ are nonempty compact subsets of a compact Hausdorff space $Y$, collapsing each $K_i$ to a distinct point `familyCollapsePoint K i` yields a compact Hausdorff quotient space `FamilyCollapse K` (`remark_2_4`, with a one-point counterexample on `Bool` when $K_i$ meets $X$ in `remark_2_4_not_compactification`). When $K_i \subseteq C.\mathrm{remainder}$ for a Hausdorff compactification $C$ of $X$, `FamilyCollapse K` forms a Hausdorff compactification of $X$ dominated by $C$ (`theorem_2_3`, `theorem_2_3_bundled`).
3. **Hausdorff partitions (Section 3)**: Under the Section 3 standing hypotheses on a partition $\pi$ of $\beta X$ (compact members and singleton fibers $\{x\} \in \pi$ for $x \in X$), $\beta X / \pi$ is a Hausdorff compactification of $X$ if and only if $\pi$ is upper-semicontinuous (`IsUpperSemicontinuousPartition`, `theorem_3_1`), and the same characterization holds for quotients of arbitrary Hausdorff compactifications $\alpha X$ (`isHausdorffCompactification_partitionQuotient_iff_of_compact_of_singleton`), alongside an unrestricted characterization (`isHausdorffCompactification_partitionQuotient_iff`) and sharpness witnesses when either standing condition fails (`not_isHausdorffCompactification_of_not_singleton_fiber`, `not_isHausdorffCompactification_of_noncompact_class`).
4. **Embedding into complete lattices (Section 4)**: For any Tychonoff space $X$ whose set $Y = \mathrm{locallyCompactPoints}\ X$ of locally compact points is dense in $X$, $Y$ is open in $X$, locally compact (`locallyCompactSpace_locallyCompactPoints`), and open and dense in $\beta X$ (`isOpen_stoneCechUnit_image_locallyCompactPoints`). Restricting compactifications along $Y \hookrightarrow X$ yields an order-embedding `compactificationClassRestrict` from `CompactificationClass X` into the complete lattice `CompactificationClass Y` that preserves arbitrary nonempty suprema (`compactificationClassRestrict_sSup`), binary joins (`compactificationClassRestrict_sup`), and the common-refinement partition formula $\{A \cap B : A \in \pi_1, B \in \pi_2\} \setminus \{\emptyset\}$ (`isHausdorffCompactification_partitionJoin`), proving `theorem_4_1`, illustrated concretely on the punctured Euclidean unit disk `PuncturedUnitDisk`.

## Module Overview

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_1904_02009.lean` | Re-exports all paper modules |
| Sections 1–2 | `Papers/arxiv_1904_02009/MagillConstruction.lean` | `cechFiberPartition`, `lemma_2_1`, `lemma_2_2`, `FamilyCollapse`, `theorem_2_3`, `remark_2_4` |
| Section 3 | `Papers/arxiv_1904_02009/HausdorffPartitions.lean` | `PartitionQuotient`, `IsUpperSemicontinuousPartition`, `theorem_3_1`, `isHausdorffCompactification_partitionQuotient_iff` |
| Section 4 | `Papers/arxiv_1904_02009/LatticeEmbedding.lean` | `locallyCompactPoints`, `compactificationClassRestrict`, `partitionJoin`, `theorem_4_1`, `PuncturedUnitDisk` |
