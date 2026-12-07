# On the Farthest Point Problem in Banach Spaces (`arXiv:1903.00294v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the farthest point problem in Banach spaces*
- **Author(s)**: A. Yousef, R. Khalil, B. Mutabagani
- **Copyright**: Copyright © 2019 A. Yousef, R. Khalil, B. Mutabagani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1903.00294 (`arXiv:1903.00294v1`); arXiv math.FA (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all propositions and theorems in A. Yousef, R. Khalil, and
B. Mutabagani, *On the farthest point problem in Banach spaces* (`arXiv:1903.00294v1`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Proposition 2.1** ([`Papers.arxiv_1903_00294.proposition_2_1`](Papers/arxiv_1903_00294/Preliminaries.lean)):
  in a normed additive commutative group $X$ (in particular, any real Banach space), if
  $E \subseteq X$ is uniquely remotal and a sequence $(u_n)$ in $X$ converges to $x$ with
  farthest point $F(u_n) = y \in E$ for all $n$, then $F(x) = y$.
- **Proposition 2.2** ([`Papers.arxiv_1903_00294.proposition_2_2`](Papers/arxiv_1903_00294/Preliminaries.lean)):
  for a nonempty compact subset $K$ and a uniquely remotal subset $E$ of a normed additive
  commutative group $X$ (in particular, any real Banach space), there exist $x \in K$ and
  $e \in E$ realizing $D(E, K) = \|e - x\|$.
- **Theorem 3.1** ([`Papers.arxiv_1903_00294.theorem_3_1`](Papers/arxiv_1903_00294/MainResults.lean)):
  for a uniquely remotal subset $E$ of a real Banach space $X$ and $e_0 = F(x_0)$, the family
  $J = \{B[y, \|y - e_0\|] : F(y) = e_0\}$ ordered by reverse inclusion ($B_1 \le B_2 \iff
  B_2 \subseteq B_1$) admits a maximal element.
- **Theorem 3.2** ([`Papers.arxiv_1903_00294.theorem_3_2`](Papers/arxiv_1903_00294/MainResults.lean)):
  every uniquely remotal subset of the real sequence space $\ell^1(\mathbb{N}, \mathbb{R})$ is a
  singleton.

## Formalization Notes

- **Proposition 2.2 (`K.Nonempty` hypothesis clarified)**: The formalized statement
  [`Papers.arxiv_1903_00294.proposition_2_2`](Papers/arxiv_1903_00294/Preliminaries.lean)
  explicitly includes the non-emptiness hypothesis `hK_ne : K.Nonempty` alongside `IsCompact K`
  and `IsUniquelyRemotal E`. In standard point-set topology, the empty set $K = \emptyset$ is
  compact, whereas the conclusion asserts the existence of $x \in K$ and $e \in E$ realizing
  $D(E, K) = \|e - x\|$, which cannot hold when $K = \emptyset$ (verified for $X = \mathbb{R}$,
  $E = \{1\}$, and $K = \emptyset$ in
  `Papers.arxiv_1903_00294.proposition_2_2_empty_counterexample`). For every nonempty compact
  subset $K$, the statement and proof hold as presented in Section 2 of the preprint (and
  generalize directly to any normed additive commutative group).

## Module Map

- [`Papers/arxiv_1903_00294/Preliminaries.lean`](Papers/arxiv_1903_00294/Preliminaries.lean):
  Section 2 propositions (`proposition_2_1`, `proposition_2_2`, and the Proposition 2.2 empty-set
  boundary witness `proposition_2_2_empty_counterexample`).
- [`Papers/arxiv_1903_00294/MainResults.lean`](Papers/arxiv_1903_00294/MainResults.lean):
  Section 3 main results (`farthestBallFamily`, `theorem_3_1`, `theorem_3_2`, and
  non-vacuity/sharpness witnesses in $\ell^1(\mathbb{N}, \mathbb{R})$).
- `PaperLib/Analysis/Normed/FarthestPoint.lean` (`PaperLib` dependency):
  paper-independent definitions and properties of `PaperLib.NormedSpace.farthestDist`,
  `PaperLib.NormedSpace.farthestSetDist`, `PaperLib.NormedSpace.IsRemotal`,
  `PaperLib.NormedSpace.IsUniquelyRemotal`, `PaperLib.NormedSpace.farthestPoint`,
  `PaperLib.NormedSpace.IsFarthestCenter`, and `PaperLib.NormedSpace.FarthestPointConjecture`.
