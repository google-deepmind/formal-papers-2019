# Integer Packing Sets Form a Well-Quasi-Ordering (`arXiv:1911.12841v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Alberto Del Pia, Dion Gijswijt, Jeff Linderoth, and Haoran Zhu**,
*"Integer packing sets form a well-quasi-ordering"* (`arXiv:1911.12841v3`).

## Formalization Notes

The notes below record two minor boundary discrepancies encountered when formalizing
Alberto Del Pia, Dion Gijswijt, Jeff Linderoth, and Haoran Zhu,
*"Integer packing sets form a well-quasi-ordering"* (`arXiv:1911.12841v3`,
`IPS_WQO.tex`), together with machine-checked counterexamples and
sharp amended statements.

### 1. Initial-segment vs. positive-index factors in the Section 3 block-decomposition corollary

- **Source location**: `IPS_WQO.tex` (`arXiv:1911.12841v3`), Section 3,
  lines 366–373 (unlabelled `corollary` following the proof of Theorem 1).
- **Note**: Line 162 fixes the notation $\mathbb{N} = \{0, 1, 2, \dots\}$ and
  $[n] = \{1, 2, \dots, n\}$ for $n \in \mathbb{N}$. Line 366 then defines an *$n$-dimensional
  block* as a Cartesian product $X_1 \times \cdots \times X_n$ where each factor $X_j$ equals
  $\mathbb{N}$ or $[m]$ for some $m \in \mathbb{N}$, and the corollary on lines 367–368 states that
  every integer packing set $Q$ in $\mathbb{R}^n$ is a union of finitely many $n$-dimensional
  blocks. Because $[m] = \{1, \dots, m\}$ omits $0$ for every $m \in \mathbb{N}$, any one-dimensional
  block $X_1$ containing $0$ must have $X_1 = \mathbb{N}$; consequently, the singleton integer
  packing set $Q = \{0\} \subseteq \mathbb{N}^1$ (which equals $P \cap \mathbb{Z}^1$ for the packing
  polyhedron $P = \{x \in \mathbb{R}^1 \mid x_1 \le 0,\; x_1 \ge 0\}$) cannot be written as a union
  of blocks under the literal $[m]$ definition. In the proof on lines 370–372, the authors actually
  use initial segments $\{0, 1, \dots, i\}$ (together with $\emptyset$ when $Q = \emptyset$ at
  $n = 1$), i.e., factors of the form $\{k \in \mathbb{N} \mid k < m\}$ for $m \in \mathbb{N}$.
- **Lean counterexample**:
  `Papers.arxiv_1911_12841.singleton_zero_not_sUnion_isPositiveIndexBlock` and
  `Papers.arxiv_1911_12841.exists_isIntegerPackingSet_not_finset_biUnion_isPositiveIndexBlock` in
  `Papers/arxiv_1911_12841/PackingSetWQO.lean` formalize the literal $[m] = \{1, \dots, m\}$ block
  predicate (`Papers.arxiv_1911_12841.IsPositiveIndexBlock`) and verify that
  $Q = \{0\} \subseteq \mathbb{R}^1$ is an integer packing set realized by a packing polyhedron, yet
  is not a union of any family of positive-index blocks.
- **Sharp formulation**: `Papers.arxiv_1911_12841.IsPackingBlock` in
  `Papers/arxiv_1911_12841/PackingSetWQO.lean` defines $n$-dimensional blocks using factors equal to
  `Set.univ` ($\mathbb{N}$) or `Set.Iio m` ($\{k \in \mathbb{N} \mid k < m\}$ for $m \in
  \mathbb{N}$), matching lines 370–372 of the proof, and
  `Papers.arxiv_1911_12841.IsIntegerPackingSet.exists_finset_isPackingBlock_biUnion_eq` (together
  with the equivalence
  `Papers.arxiv_1911_12841.isIntegerPackingSet_iff_exists_finset_isPackingBlock_biUnion_eq`)
  proves that every integer packing set in $\mathbb{R}^n$ is a finite union of such blocks.

### 2. Nonemptiness in the polyhedral downset characterization and general downset closures

- **Source locations**: `IPS_WQO.tex` (`arXiv:1911.12841v3`),
  - Section 4, Lemma 7 (lines 390–403): *"A polyhedron is a downset of
    $\mathbb{R}_+^n$ if and only if it is a packing polyhedron."*
  - Section 1, Theorem 3 (lines 239–242; proof in Section 5,
    lines 443–457): *"For any downset $D$ of $\mathbb{R}_+^n$ and any $k \ge 1$, the set
    $\tilde{\mathcal{A}}_k(D)$ is a packing polyhedron."*
  - Section 1, Theorem 4 (lines 263–266; proof in Section 5, lines 463–473):
    *"For any downset $D$ of $\mathbb{R}_+^n$, the set $\tilde{\mathcal{A}}_\infty(D)$ is a packing
    polyhedron."*
- **Note**: Line 171 defines a packing polyhedron as a set of the form
  $P = \{x \in \mathbb{R}^n \mid A x \le b,\; x \ge 0\}$ with nonnegative data $A \ge 0$ and
  $b \ge 0$; every such set contains the origin $0 \in \mathbb{R}^n$, and line 402 explicitly uses
  "$0 \in P$, [so] $b_i \ge 0$" in the proof of Lemma 7. By contrast, line 198 defines a downset of
  $\mathbb{R}_+^n$ by downward closure ($x \in D,\; y \in \mathbb{R}_+^n,\; y \le x \implies y \in
  D$) without requiring nonemptiness. The empty set $D = \emptyset$ (which is also a convex
  polyhedron, e.g. $\{x \in \mathbb{R}^n \mid x \ge 0,\; 0^\top x \le -1\}$) vacuously satisfies the
  downset condition, and under the standard extended-real supremum $\sup \emptyset = -\infty$ we
  have $\Lambda(\emptyset) = \mathbb{R}^n$ and
  $\tilde{\mathcal{A}}_k(\emptyset) = \tilde{\mathcal{A}}_\infty(\emptyset) = \emptyset$ (for
  $k \ge 1$), which is not a packing polyhedron because $0 \notin \emptyset$.
- **Lean counterexamples**:
  - `Papers.arxiv_1911_12841.exists_isConvexPolyhedron_isNonnegDownset_not_isPackingPolyhedron` in
    `Papers/arxiv_1911_12841/PackingPolyhedra.lean` verifies on $\mathbb{R}^2$ that $\emptyset$ is a
    convex polyhedron (`TauCeti.IsConvexPolyhedron`) and a downset of $\mathbb{R}_+^2$, but not a
    packing polyhedron.
  - `Papers.arxiv_1911_12841.tildeAggregationClosure_empty`,
    `Papers.arxiv_1911_12841.not_isPackingPolyhedron_tildeAggregationClosure_empty`,
    `Papers.arxiv_1911_12841.infAggregationClosure_empty`, and
    `Papers.arxiv_1911_12841.not_isPackingPolyhedron_infAggregationClosure_empty` in
    `Papers/arxiv_1911_12841/AggregationClosure.lean` verify that for $D = \emptyset$ and $k \ge 1$,
    $\tilde{\mathcal{A}}_k(\emptyset) = \emptyset$ and
    $\tilde{\mathcal{A}}_\infty(\emptyset) = \emptyset$ are not packing polyhedra.
- **Sharp formulations**: Adding explicit nonemptiness hypotheses (`P.Nonempty` / `D.Nonempty`, so
  that $0 \in P$ and $0 \in D$ hold by downward closure) yields:
  - `Papers.arxiv_1911_12841.isNonnegDownset_iff_isPackingPolyhedron_of_isConvexPolyhedron` and
    `Papers.arxiv_1911_12841.isPackingPolyhedron_iff_isConvexPolyhedron_and_isNonnegDownset_and_nonempty`
    in `Papers/arxiv_1911_12841/PackingPolyhedra.lean`, and
  - `Papers.arxiv_1911_12841.IsNonnegDownset.isPackingPolyhedron_tildeAggregationClosure` and
    `Papers.arxiv_1911_12841.IsNonnegDownset.isPackingPolyhedron_infAggregationClosure` in
    `Papers/arxiv_1911_12841/AggregationClosure.lean`.

## Source & Attribution

- **Title**: Integer packing sets form a well-quasi-ordering
- **Authors**: Alberto Del Pia, Dion Gijswijt, Jeff Linderoth, and Haoran Zhu
- **Copyright**: Copyright © 2019 Alberto Del Pia, Dion Gijswijt, Jeff Linderoth, and Haoran Zhu
  (retained under the source paper license below)
- **Source**: https://arxiv.org/abs/1911.12841 (`arXiv:1911.12841v3`, `math.OC`, 2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original preprint is provided "as-is" and without warranties of
  any kind, as set forth in Section 5 of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_1911_12841/` and
  the accompanying `README.md` (including its Formalization Notes section) constitute an
  AI-generated formalization adapted from the source preprint `arXiv:1911.12841v3`, translating its
  mathematical definitions, statements, and proofs into machine-checked Lean 4 code. No endorsement
  by, or affiliation with, the original authors or copyright holders is implied.

## Scope & Foundations

All five sections of `arXiv:1911.12841v3` are formalized inside `namespace Papers.arxiv_1911_12841`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and
zero additional axioms or megatheorems:

- **Carriers**: Euclidean vectors `Fin n → ℝ`, integer lattice points `intPoints (Fin n)` and
  nonnegative integer lattice points `Papers.arxiv_1911_12841.nonnegIntPoints n`, matrix
  half-space packing polyhedra `Papers.arxiv_1911_12841.packingPolyhedronOf` and
  `Papers.arxiv_1911_12841.IsPackingPolyhedron`, general convex polyhedra
  `TauCeti.IsConvexPolyhedron`, and extended-real directional support values
  `Papers.arxiv_1911_12841.supportSup : Set (Fin n → ℝ) → (Fin n → ℝ) → EReal`.
- **Order-theoretic ingredients**: equivalent characterizations of well-quasi-orders via the finite
  basis property and strictly monotone increasing subsequences, product closure, the Gordan–Dickson
  lemma, Higman's scattered-word lemma, and well-quasi-ordering of decreasing sequences.
- **Polyhedral & integer-programming ingredients**: affine Farkas duality for equivalence of
  matrix and support-based $k$-aggregation closures on packing polyhedra, rational coefficient
  perturbation on $\mathbb{N}^n$, and Meyer's theorem on rational polyhedrality of integer hulls.
- **Boundary formulations**: see `## Formalization Notes` for two minor boundary notes
  regarding $0$-indexed initial-segment blocks in the Section 3 block-decomposition corollary and
  nonemptiness (`P.Nonempty` / `D.Nonempty`) when characterizing downsets as packing polyhedra.

## Section-to-Module Mapping

| Paper section (`IPS_WQO.tex`) | Module | Key Lean declarations (`Papers.arxiv_1911_12841.*`) |
|:--- |:--- |:--- |
| §1 Introduction (definitions & Observation 1) | `Papers/arxiv_1911_12841/Defs.lean` | `IsIntegerPackingSet`, `IsPackingPolyhedron`, `IsNonnegDownset`, `supportSup`, `supportDomain`, `matrixAggregationClosure`, `packingAggregationClosure`, `tildeAggregationClosure`, `infAggregationClosure`, `tildeAggregationClosure_eq_packingAggregationClosure` |
| §2 Preliminaries in Order Theory & §3 Lemma 5 (`X**`) | `Papers/arxiv_1911_12841/OrderPreliminaries.lean` | `HasFiniteBasisProperty`, `wqo_tfae`, `wellQuasiOrdered_prodQuasiOrder`, `gordan_dickson_wqo`, `wellQuasiOrdered_wordStarOrder`, `exists_tail_quasiEquiv`, `wellQuasiOrdered_decreasingSeqOrder`, `instWellQuasiOrderedLEAntitone` |
| §1 Theorem 1 & §3 Integer packing sets are well-quasi-ordered | `Papers/arxiv_1911_12841/PackingSetWQO.lean` | `packingSlice`, `instWellQuasiOrderedLEIntegerPackingSet`, `wellQuasiOrdered_integerPackingSet`, `partiallyWellOrderedOn_setOf_isIntegerPackingSet`, `IsPackingBlock`, `IsIntegerPackingSet.exists_finset_isPackingBlock_biUnion_eq` |
| §4 Polyhedrality lemmas (domination, polyhedral downsets, integer hulls) | `Papers/arxiv_1911_12841/PackingPolyhedra.lean` | `posPartVec`, `posPartVec_dotProduct_le_of_isNonnegDownset`, `isNonnegDownset_iff_isPackingPolyhedron_of_isConvexPolyhedron`, `exists_rat_le_and_ge_nonnegIntPoints_eq`, `IsPackingPolyhedron.integerHull` |
| §1 Theorems 2–4, §4 Theorem 2 proof, & §5 Non-polyhedral extensions | `Papers/arxiv_1911_12841/AggregationClosure.lean` | `isPackingPolyhedron_matrixAggregationClosure`, `IsPackingPolyhedron.isPackingPolyhedron_packingAggregationClosure`, `nonnegSupportDomain`, `IsNonnegDownset.isPackingPolyhedron_tildeAggregationClosure`, `IsNonnegDownset.isPackingPolyhedron_infAggregationClosure` |
