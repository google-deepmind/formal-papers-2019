# Formalization of *Prolific Compositions* (`arXiv:1904.05533v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Michael Albert and Murray Tannock, *Prolific Compositions*, Discrete Mathematics & Theoretical
Computer Science, Vol. 21, no. 2 (Permutation Patterns 2018, December 13, 2019), article 10
(`arXiv:1904.05533v4`).

## Formalization Notes

This section records verified statement and proof-step notes found while formalizing
the source archive (Michael Albert and Murray Tannock, *Prolific Compositions*,
`arXiv:1904.05533v4`, *Discrete Mathematics & Theoretical Computer Science*, Vol. 21, no. 2, 2019).
Each entry cites the exact compiled source location, states a verified counterexample satisfying all
standing paper hypotheses, and points to the sharp repaired Lean theorem.

### 1. Corollary to Theorem 3.3 (`prolific.tex:108-124`, `arXiv:1904.05533v4`)

- **Source statement**: After Theorem 3.3, the Corollary asserts
  without explicit endpoint assumptions on $u$ that $v$ is $u$-prolific if and only if (i) $v$ is
  covered by $u$, and (ii) for every factorisation $v = \alpha x y \beta$ with $x, y > 1$, the
  composition $\alpha x 1 y \beta$ admits an occurrence of $u$ using the inserted $1$.
- **Note**: The proof verifies only interior unit insertions and omits boundary unit
  insertions before the first part or after the last part of $v$, tacitly relying on the boundary
  condition $u_1 = u_k = 1$ from Theorem 3.1. When $u_1 \neq 1$ or
  $u_k \neq 1$, both (i) and (ii) can hold while $v$ fails to be $u$-prolific.
- **Counterexample**: Taking $u = v = 212$ (`mkComp [2, 1, 2]`), $v$ is covered by $u$ (via the
  identity embedding) and has no adjacent pair of parts greater than $1$ (so (ii) holds vacuously),
  yet $v$ is not $u$-prolific because prepending or appending a $1$ creates no new occurrences of
  $212$. Verified in `Papers.arxiv_1904_05533.corollary_coveringprolific_counterexample`
  (`Papers/arxiv_1904_05533/Prolific.lean`).
- **Formalization**: Proved both under the explicit boundary hypotheses $u_1 = 1$ and $u_k = 1$
  (`isProlific_iff_covered_and_factor_of_endpoints`) and as an unconditional characterisation
  incorporating $u_1 = 1 \wedge u_k = 1$ (`isProlific_iff_endpoints_covered_and_factor`).

### 2. Lemma 4.2 (`minimalprolific.tex:43-55`, `arXiv:1904.05533v4`)

- **Source statement**: Lemma 4.2 asserts for any composition $u$ that $u$ is the unique minimal
  $u$-prolific composition if and only if $u$ has a part of size $1$ between every pair of parts of
  size greater than $1$.
- **Note**: Because the proof applies the Corollary to Theorem 3.3, Lemma 4.2 likewise omits
  the boundary hypothesis $u_1 = u_k = 1$. Any composition with $u_1 > 1$ or $u_k > 1$ whose parts
  greater than $1$ are separated by parts of size $1$ satisfies the interior condition while having
  $\mathrm{Pro}(u) = \emptyset$.
- **Counterexample**: For $u = 212$ (`mkComp [2, 1, 2]`), every pair of parts greater than $1$ is
  separated by the middle $1$, yet $u$ is not self-prolific and $\mathrm{Min}(u) = \emptyset \neq
  \{u\}$. Verified in `Papers.arxiv_1904_05533.lemma_selfProlific_counterexample`
  (`Papers/arxiv_1904_05533/UniqueMinimalProlific.lean`).
- **Formalization**: Proved both under `u.first = 1 ∧ u.last = 1`
  (`unique_minimalProlific_self_iff_of_endpoints`) and unconditionally (`isSelfProlific_iff` and
  `unique_minimalProlific_self_iff`).

### 3. Proof Step in Lemma 4.4 (`minimalprolific.tex:142-155`, `arXiv:1904.05533v4`)

- **Source statement and proof**: Lemma 4.4 states that if $v = 1\gamma 1$
  is minimally prolific for $u = 1\beta 1$, then for every part $v_i$ of $v$ there exists *some
  insertion of an element* into $1\gamma 1$ such that every new occurrence of $u$ uses $v_i$. The
  proof opens by assuming towards contradiction that every *insertion of a $1$* creates a new
  occurrence of $u$ avoiding $v_i$, and deduces that deleting $v_i$ yields a $u$-prolific
  composition.
- **Note**: The statement of Lemma 4.4 is true over one-element insertions (both unit insertions
  and part increments at a part $r \neq i$, ensuring every new occurrence genuinely uses an original
  element of $v_i$). However, the proof's reduction to unit insertions alone fails when $u$ consists
  solely of ones, because a composition obtained by deleting a part can satisfy every unit-insertion
  condition while failing to be prolific under part increments.
- **Counterexample**: Take $u = v = 11$ ($\beta = \gamma = \varepsilon$, `borderOnes []`), which is
  minimally $11$-prolific. Inserting a new $1$ at any of the three gaps yields $111$, which always
  admits an occurrence of $11$ using the inserted $1$ and the *other* existing part, avoiding part
  $v_0$ (and symmetrically avoiding $v_1$). Deleting $v_0$ gives $1$, which fails $11$-prolificity
  under incrementing its part to $2$ rather than under unit insertions. Verified in
  `Papers.arxiv_1904_05533.lemma_partuse_insertOne_counterexample`
  (`Papers/arxiv_1904_05533/UniqueMinimalProlific.lean`).
- **Formalization**: The unit-insertion conclusion holds whenever $\beta$ contains at least one part
  greater than $1$ (`exists_insertOne_new_occ_uses_part`), and the full lemma over one-element
  insertions with `ins ≠ .incPart i` (derived by deleting $v_i$ and lifting a non-prolific
  insertion on the resulting smaller composition, so that every new occurrence uses an original
  element of $v_i$) holds unconditionally for all $\beta, \gamma$
  (`exists_oneInsertion_new_occ_uses_part`).

## Source & Attribution

- **Title**: *Prolific Compositions*
- **Author(s)**: Murray Tannock, Michael Albert
- **Copyright**: Copyright © 2019 Murray Tannock, Michael Albert (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1904.05533 (`arXiv:1904.05533v4`); DOI:
  https://doi.org/10.23638/DMTCS-21-2-10; *Discrete Mathematics & Theoretical Computer Science*,
  Vol. 21, no. 2 (Permutation Patterns 2018, December 13, 2019).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Every compiled definition, lemma, proposition, theorem, corollary, remark, worked
  example, and the `M_k` multiplicity count (`0 ≤ k ≤ 8`) across Sections 1–5 (`abstract.tex`,
  `introduction.tex`, `basicdefinitions.tex`, `prolific.tex`, `minimalprolific.tex`, and
  `future.tex`) is formalized inside `namespace Papers.arxiv_1904_05533`, grounded in shared
  canonical positive-composition and well-quasi-order carriers (`Combinatorics.PosComposition`,
  `PatternPerm`, `Composition n`, and `SimpleGraph`).
- **Open Conjecture & Family `M_k`**: Section 4 (`minimalprolific.tex:260-273`) establishes
  `|(Min(M_k))| = k + 1` for `0 ≤ k ≤ 8` and formulates Conjecture 1. All nine cases `0 ≤ k ≤ 8`
  (yielding multiplicities `0 ≤ r ≤ 9` together with `[2]`) are proved under standard Lean axioms
  (`card_minProlific_familyM_zero` through `card_minProlific_familyM_eight`,
  `exists_card_minProlific_eq_le_nine`), while Conjecture 1 is stated as the canonical open `Prop`
  predicate `Combinatorics.AlbertTannockProlificConjecture` (linked via
  `albertTannockProlificConjecture_iff`).
- **Source Discrepancies**: Three missing-assumption or proof-step discrepancies in
  `arXiv:1904.05533v4` are documented with verified counterexamples and sharp amended theorems in
  [Formalization Notes](#formalization-notes).

## Shared Upstream Modules

- [`PaperLib.Combinatorics.Enumerative.CompositionOrder.Basic`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Enumerative/CompositionOrder/Basic.lean):
  `Combinatorics.PosComposition`, containment order, one-element insertions, interval-partition and
  layered-permutation equivalences, occurrence counts, covering, reversal, and Higman
  well-quasi-ordering.
- [`PaperLib.Combinatorics.Enumerative.CompositionOrder.Prolific`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Enumerative/CompositionOrder/Prolific.lean):
  `PosComposition.IsProlific`, `PosComposition.IsSelfProlific`, `PosComposition.IsMinimalProlific`,
  finite antichain basis `PosComposition.minimalProlificFinset`, and
  `Combinatorics.AlbertTannockProlificConjecture`.

## Paper Modules & Source Correspondence

| Paper section | Source file | Lean module | Key declarations |
|:--- |:--- |:--- |:--- |
| Section 2 | `basicdefinitions.tex` | [`BasicDefinitions.lean`](Papers/arxiv_1904_05533/BasicDefinitions.lean) | `Comp`, `CompOfSize`, `compOfSizeEquiv`, `card_compOfSize`, `compLe`, `layeredPerm`, `OneInsertion`, `greedyMatch`, `supp`, `occ`, `IsCovered`, `rev`, `exCom2Layered`, `exFigCompOcc` |
| Sections 1, 3 (Part 1), 5 | `introduction.tex`, `prolific.tex`, `future.tex` | [`Prolific.lean`](Papers/arxiv_1904_05533/Prolific.lean) | `IsPermProlific`, `exists_isPermProlific_iff_eq_perm1`, `IsProlific`, `pro_nonempty_iff` (Thm 3.1), `one_le_occ_of_isProlific` (Lem 3.2), `isCovered_of_isProlific` (Thm 3.3), `isProlific_iff_endpoints_covered_and_factor`, `corollary_coveringprolific_counterexample`, `isProlific_iff_forall_le_isCovered` |
| Section 3 (Part 2) | `prolific.tex` | [`ProlificAutomaton.lean`](Papers/arxiv_1904_05533/ProlificAutomaton.lean) | `maxPrefixLen`, `localSuffixLen`, `automatonStep`, `automatonRun`, `exTablePrefixSuffix` (Ex 3.4 / Table 1), `isProlific_iff_suffixReqBlocks_nil` (Thm 3.5), `automatonAccepts_iff_isProlific`, `exAutomaton1441` (Ex 3.6), `CriticalInterval`, `criticalIntervals` (Def 3.7), `stdPart`, `std` (Def 3.9), `mem_pro_iff_std` (Thm 3.11), `exAutomatonStd1441` (Ex 3.12) |
| Section 4 (Part 1) | `minimalprolific.tex` | [`UniqueMinimalProlific.lean`](Papers/arxiv_1904_05533/UniqueMinimalProlific.lean) | `IsSelfProlific`, `IsMinimalProlific`, `minProlific`, `unique_minimalProlific_self_iff` (Lem 4.2), `lemma_selfProlific_counterexample`, `allGtOneComp`, `minProlific_allGtOneComp` (Thm 4.3), `exists_insertOne_new_occ_uses_part`, `lemma_partuse_insertOne_counterexample`, `exists_oneInsertion_new_occ_uses_part` (Lem 4.4) |
| Section 4 (Part 2) | `minimalprolific.tex` | [`MinimalProlificAutomaton.lean`](Papers/arxiv_1904_05533/MinimalProlificAutomaton.lean) | `prependOnes`, `isMinimalProlific_consOne` (Thm 4.1), `isMinimalProlific_prependOnes`, `isMinimalProlific_borderOnes_append` (Thm 4.5), `minAutomatonStep`, `minAutomatonWords`, `minProlific_eq_filter_minAutomatonWords`, `isMinimalProlific_of_min_size`, `eq_minProlific_of_avoiding_empty`, `exMinAutomaton1221` (Ex 4.6), `minProlific_1221` |
| Section 4 (Part 3) | `minimalprolific.tex` | [`FamilyM.lean`](Papers/arxiv_1904_05533/FamilyM.lean) | `familyM`, `card_minProlific_familyM_zero` through `card_minProlific_familyM_eight`, `exists_card_minProlific_eq_le_nine`, `albertTannockProlificConjecture_iff` |
| Section 5 | `future.tex` | [`FutureRemarks.lean`](Papers/arxiv_1904_05533/FutureRemarks.lean) | `card_minProlific_std`, `finite_std_self_of_length`, `finite_card_minProlific_of_length`, `graphOcc`, `IsGraphProlific`, `isGraphProlific_of_card_eq_one`, `not_isGraphProlific_of_card_ne_one`, `k2DisjointK1`, `IsBoundedDegreeGraphProlific`, `exists_boundedDegreeGraphProlific_k2DisjointK1` |
| Umbrella | — | [`../arxiv-1904.05533.lean`](Papers/arxiv_1904_05533/) | Exports all seven paper modules |
