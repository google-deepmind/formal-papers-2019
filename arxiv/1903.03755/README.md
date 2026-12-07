# Probability Mass Functions for which Sources have the Maximum Minimum Expected Length

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Shivkumar K. Manickam, *"Probability Mass Functions for which Sources have the Maximum Minimum Expected Length"* (`arXiv:1903.03755v1`).

## Formalization Notes

All notes below concern compiled text in `arxiv_points_of_maximum.tex` (`arXiv:1903.03755v1`).

### Statement discrepancy in Lemma 2(ii) and Theorem 3(ii)

- **Source locations**: `arxiv_points_of_maximum.tex:421-470` (, part (ii)) and `arxiv_points_of_maximum.tex:533-540` (, part (ii)).
- **Note**: Both statements assert without qualification that whenever $n \ge 2$ is not a power of the alphabet size $D \ge 2$, the uniform distribution $U_n$ is the unique point of maximum of $\mathcal{L}_D$ among strictly positive PMFs in $\mathcal{P}_n$.
- **Origin in the proof**: In the proof of Lemma 2(ii) (`arxiv_points_of_maximum.tex:453`), the author lets $m = \lfloor \log_D n \rfloor$ and picks an index $k$ such that $\ell^{(u)}_k = m$ and $\ell^{(u)}_{k+1} = m + 1$, then deduces $p_j = 1/n$ for $1 \le j \le k$ and $k+1 \le j \le n$. That step implicitly assumes the quasi-uniform length sequence $\mathsf{L}_U$ contains at least one entry equal to $m$, i.e., `1 ≤ uniformShallowLeafCount D n`, where
  $$\mathrm{uniformShallowLeafCount}\, D\, n = D^m - \left\lceil \frac{n - D^m}{D - 1} \right\rceil.$$
  Equivalently, $D^m < n \le D^{m+1} - D + 1$. This condition always holds when $D = 2$, which explains why the gap does not appear in the binary case. However, for every $D \ge 3$, `uniformShallowLeafCount D n = 0` whenever $2 \le n < D$ ($m = 0$) or $D^{m+1} - D + 2 \le n \le D^{m+1} - 1$ ($m \ge 1$), in which case all $n$ entries of $\mathsf{L}_U$ equal $m + 1$.
- **Explicit counterexample (`(D, n) = (3, 8)`)**: All standing assumptions hold for $D = 3$, $n = 8$ ($3^1 < 8 < 3^2$, so $8$ is not a power of $3$, and `huffmanFirstMergeSize 3 8 = 2`), with the strictly positive non-uniform distribution
  $$P_8 = \left(\tfrac{1}{7}, \tfrac{1}{7}, \tfrac{1}{7}, \tfrac{1}{7}, \tfrac{1}{7}, \tfrac{1}{7}, \tfrac{1}{14}, \tfrac{1}{14}\right) \ne U_8.$$
  Every leaf of $T_U$ for $(3, 8)$ has length $2$, and reversing the leaf assignment places $P_8$'s two smallest probabilities $(1/14, 1/14)$ on the degree-$2$ sibling set and triples of $1/7$ on the remaining two ternary sibling sets, yielding three level-$1$ internal nodes of weights $(1/7, 3/7, 3/7)$ (which satisfy Lemma 1's tail inequality $3/7 \le 1/7 + 3/7 + 3/7$). Hence $\mathcal{L}_3(P_8) = 2 = \mathcal{L}_3(U_8)$, so $P_8$ is a non-uniform point of maximum.
- **Lean verification and repair (`PointsOfMaximum.lean`)**:
  - Formal witness and standard-Lean-axioms disproofs: `Papers.arxiv_1903_03755.eightPointCounterexample`, `Papers.arxiv_1903_03755.eightPointCounterexample_isPointOfMax`, `Papers.arxiv_1903_03755.refuted_hwang_modified_non_pow`, and `Papers.arxiv_1903_03755.refuted_huffman_main_non_pow`.
  - Adjusted formulation with the missing shallow-leaf hypothesis (`1 ≤ uniformShallowLeafCount D n`) and unconditional binary ($D = 2$) corollary: `Papers.arxiv_1903_03755.eq_uniform_of_isPointOfMax_of_one_le_shallow`, `Papers.arxiv_1903_03755.eq_uniform_of_isPointOfMax_two`, `Papers.arxiv_1903_03755.isPointOfMax_iff_of_one_le_shallow`, and `Papers.arxiv_1903_03755.isPointOfMax_iff_two_of_ne_pow`.
  - Exact characterization in the missing zero-shallow non-power regime (`uniformShallowLeafCount D n = 0`): `Papers.arxiv_1903_03755.isPointOfMax_iff_of_zero_shallow` proves that $\mathrm{IsPointOfMax}\,D\,P \iff p_1 \le \sum_{j = n - c_0 + 1}^{n} p_j$ where $c_0 = \mathrm{huffmanFirstMergeSize}\,D\,n$ (automatically satisfied when $2 \le n < D$, since $c_0 = n$), unified across all $D \ge 2, n \ge 2$ in `Papers.arxiv_1903_03755.isPointOfMax_iff_classification` and `Papers.arxiv_1903_03755.isPointOfMax_ofProbDist_iff_classification`.

## Source & Attribution

- **Title**: *Probability Mass Functions for which Sources have the Maximum Minimum Expected Length*
- **Author(s)**: Shivkumar K. Manickam
- **Copyright**: Copyright © 2019 Shivkumar K. Manickam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1903.03755 (`arXiv:1903.03755v1`); arXiv cs.IT (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:1903.03755v1` (`arxiv_points_of_maximum.tex`, including `codetree.pdf_t` and `teeu.pdf_t`).
- **Statement discrepancy repaired (`## Formalization Notes`)**: Lemma 2(ii) (`arxiv_points_of_maximum.tex:421-470`) and Theorem 3(ii) (`533-540`) state without restriction that when $n$ is not a power of $D$, the uniform distribution $U_n$ is the unique point of maximum of $\mathcal{L}_D$. That claim omits the hypothesis that the quasi-uniform tree $T_U$ has at least one leaf at level $m = \lfloor \log_D n \rfloor$ (`1 ≤ uniformShallowLeafCount D n`). We formally disprove the unqualified statements at $(D, n) = (3, 8)$ via `eightPointCounterexample`, prove the sharp uniqueness theorem under `1 ≤ uniformShallowLeafCount D n` (and unconditionally for $D = 2$), and prove the exact necessary and sufficient condition in the missing zero-shallow non-power regime (`isPointOfMax_iff_of_zero_shallow` and unified `isPointOfMax_iff_classification`). See [Formalization Notes](#formalization-notes) for details.

## Canonical Upstream Carriers

This formalization builds directly on the shared carriers and lemmas in `Mathlib` and `PaperLib`:
- `InformationTheory.SortedProbDist` (`toPMF`, `uniform`, `ofProbDist`, majorization partial order `≤` and bottom element `uniform_le`) from `PaperLib.InformationTheory.Entropy.MajorizationLattice`.
- `InformationTheory.IsPrefixFreeCode`, `InformationTheory.expectedCodeLength`, and the Kraft converse/bound from `PaperLib.InformationTheory.Entropy.SourceCoding`.
- `ProbabilityTheory.IsProbDist` and `TauCeti.decSort` for the unsorted-PMF classification corollary.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_1903_03755.lean](Papers/arxiv_1903_03755/) | Top-level entry point re-exporting all modules |
| [CodeTree.lean](Papers/arxiv_1903_03755/CodeTree.lean) | `huffmanFirstMergeSize`, `CodeTree`, `nodeProb`, `expectedLength`, `minExpectedLength`, `IsOptimalTree`, `IsPointOfMax` |
| [OptimalCodeTree.lean](Papers/arxiv_1903_03755/OptimalCodeTree.lean) | Subtree swaps (`swapWord`, `swapSubtrees`), Equations `(1)`–`(2)`, Remark 1 (`hasLevelProperty`), existence of optimal trees |
| [HuffmanTree.lean](Papers/arxiv_1903_03755/HuffmanTree.lean) | Huffman properties `(P1)`–`(P3)`, bottom-up forest merging `IsHuffmanForest` and `IsHuffmanTree` |
| [HuffmanCharacterize.lean](Papers/arxiv_1903_03755/HuffmanCharacterize.lean) | Necessity of sibling property `(P3)` for Huffman trees |
| [HuffmanOptimality.lean](Papers/arxiv_1903_03755/HuffmanOptimality.lean) | Branching structure and child-count bounds for optimal code trees |
| [HuffmanTheorem1.lean](Papers/arxiv_1903_03755/HuffmanTheorem1.lean) | Probability contraction (`contractProbDist`) and tree contraction (`contractSiblings`) |
| [HuffmanEquivalence.lean](Papers/arxiv_1903_03755/HuffmanEquivalence.lean) | Induction step connecting contracted trees to Huffman trees |
| [HuffmanOptimalProps.lean](Papers/arxiv_1903_03755/HuffmanOptimalProps.lean) | Optimality of every Huffman tree and necessity of `(P1)` and `(P2)` |
| [HuffmanProperties.lean](Papers/arxiv_1903_03755/HuffmanProperties.lean) | Sufficiency of `(P1)`–`(P3)` and Theorem 1 (`isHuffmanTree_iff_properties`) |
| [BalancedCodeTree.lean](Papers/arxiv_1903_03755/BalancedCodeTree.lean) | Full tree $T_U(m)$ (`fullCodeTree`), Lemma 1 (`exists_huffmanTree_fullCodeTree_iff`), Hwang majorization (`minExpectedLength_le_of_le`), Remark 2 (`isPointOfMax_of_pow_of_tail_ge`) |
| [UniformHuffmanTree.lean](Papers/arxiv_1903_03755/UniformHuffmanTree.lean) | Quasi-uniform tree $T_U$ (`uniformCodeTree`, `uniformLengthSeq`), Theorem 2 (`isHuffmanTree_uniformCodeTree`, `isOptimalTree_uniformCodeTree`) |
| [OptimalHuffmanTree.lean](Papers/arxiv_1903_03755/OptimalHuffmanTree.lean) | Level-wise permutation preserving optimality and Lemma 3 (`exists_huffmanTree_of_isOptimalTree`) |
| [PointsOfMaximum.lean](Papers/arxiv_1903_03755/PointsOfMaximum.lean) | Lemma 2, Theorem 3, repaired non-power uniqueness, zero-shallow characterization, unified classification, unsorted corollary, and $(3, 8)$ counterexamples |

## Source Correspondence

| Source item (`arxiv_points_of_maximum.tex`) | Lean declaration(s) in `Papers.arxiv_1903_03755` |
|:--- |:--- |
| Section 1 (`\mathcal{P}_n`, `\mathcal{L}_D(P)`, point of maximum) | `minExpectedLength`, `IsOptimalTree`, `IsPointOfMax`, `isPointOfMax_uniform` |
| Section 2 & Fig. 1 (`codetree`) | `CodeTree`, `CodeTree.ofPrefixFreeCode`, `CodeTree.nodeProb`, `CodeTree.expectedLength_eq_sum_internal` |
| Section 2.1 | `huffmanFirstMergeSize`, `WTree`, `IsHuffmanMerge`, `IsHuffmanForest`, `IsHuffmanTree` |
| Theorem 1 | `HasLevelProperty`, `HasMaxLevelSiblingProperty`, `HasSiblingProperty`, `isHuffmanTree_iff_properties` |
| Eq. (`\ref{eq:opt1}`)–(`\ref{eq:opt2}`), Remark 1 | `CodeTree.swapSubtrees`, `CodeTree.expectedLength_swapSubtrees`, `IsOptimalTree.hasLevelProperty`, `IsOptimalTree.levelProperty` |
| Section 3, $T_U(m)$, Lemma 1 | `fullCodeTree`, `exists_huffmanTree_fullCodeTree_iff` |
| Remark 2 | `isPointOfMax_of_pow_of_tail_ge` |
| Majorization inequality (`\cite{Hwang}`) | `minExpectedLength_le_of_le` |
| $T_U$, Fig. 2, Theorem 2 | `uniformCodeTree`, `uniformLengthSeq`, `uniformCodeTree_lengthSeq`, `isHuffmanTree_uniformCodeTree`, `isOptimalTree_uniformCodeTree` |
| Lemma 2 | `hwang_modified_optimalLengthSeq`, `eq_uniform_of_isPointOfMax_of_one_le_shallow`, `eq_uniform_of_isPointOfMax_two`, `refuted_hwang_modified_non_pow` |
| Lemma 3 | `exists_huffmanTree_of_isOptimalTree`, `exists_huffmanTree_of_optimalCode` |
| Theorem 3 | `isPointOfMax_iff_of_pow`, `isPointOfMax_iff_of_one_le_shallow`, `isPointOfMax_iff_two_of_ne_pow`, `isPointOfMax_iff_of_zero_shallow`, `isPointOfMax_iff_classification`, `isPointOfMax_ofProbDist_iff_classification`, `refuted_huffman_main_non_pow` |
