# On the deficiency of complete multipartite graphs (`arXiv:1912.01546v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Armen R. Davtyan, Gevorg M. Minasyan, and Petros A. Petrosyan, *On the deficiency of complete multipartite graphs*, `arXiv:1912.01546v1` (submitted 2019-12-03).

## Source & Attribution

- **Title**: *On the deficiency of complete multipartite graphs*
- **Author(s)**: Armen R. Davtyan, Gevorg M. Minasyan, Petros A. Petrosyan
- **Copyright**: Copyright © 2019 Armen R. Davtyan, Gevorg M. Minasyan, Petros A. Petrosyan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1912.01546v1 (`arXiv:1912.01546v1`); arXiv math.CO (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

All compiled auxiliary lemmas, constructions, and main theorems in `arXiv:1912.01546v1` (`mainew.tex`) are formalized without `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), using canonical `SimpleGraph` interval edge-coloring and deficiency carriers (`PaperLib.Combinatorics.IntervalEdgeColoring.{Basic,CompleteBipartite,CompleteEven,Deficiency}`, `PaperLib.Combinatorics.EdgeColoring.Factorization`, and `PaperLib.Combinatorics.WeightedSpectrum.Graphs`).

Notes on formalization scope:
- `Papers.arxiv_1912_01546.theorem_3_1` proves the paper's general upper bound without the unused ordering condition `n_1 ≥ n_r ≥ n_2 ≥ ⋯ ≥ n_{r-1}` from `mainew.tex:261-265`, strictly generalizing Theorem 3.1.
- `Papers.arxiv_1912_01546.theorem_3_7` proves `def(K_{n, ..., n, n + 1, n + 1}) ≤ n * (r - 1)` for all positive integers `n, r` with `Odd r` (covering both `r ≥ 3` and the `r = 1` bipartite case `K_{n+1, n+1}`).
- The TikZ examples in Figures 1–3 (`mainew.tex:305-351`, `389-440`, `490-558`) illustrate instantiations of the constructions in Theorems 3.1, 3.3, and 3.4 and introduce no separate definitions or claims.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_1912_01546.Defs` | Part-size tuples (`tripartiteSizes`, `fourPartiteSizes`, `almostBalancedSizes`, `twoExtraSizes`), permutation invariance, degree/edge counts |
| `Papers.arxiv_1912_01546.AuxiliaryResults` | Section 2 prerequisites: `lemma_2_1`, `lemma_2_2`, `lemma_2_3_coloring`, `lemma_2_3`, `lemma_2_4_int`, `lemma_2_4`, `theorem_2_5` |
| `Papers.arxiv_1912_01546.GeneralBound` | Section 3 general upper bound (`theorem_3_1`) and tripartite bound (`corollary_3_2`) |
| `Papers.arxiv_1912_01546.LargePart` | Section 3 large-part interval colorability theorems (`theorem_3_3`, `theorem_3_4`) |
| `Papers.arxiv_1912_01546.BalancedColorings` | Paired-spectrum blow-up colorings for `K_{2k}(n)` (`exists_oddPart_balanced_coloring`) and `K_{r+1}(2m)` (`exists_evenSize_balanced_coloring`) |
| `Papers.arxiv_1912_01546.BalancedExtensions` | One- and two-vertex graph extension deficiency bounds (`deficiency_addOneGraph_le`, `deficiency_addTwoSameGraph_le`, `deficiency_addTwoDiffGraph_le`) |
| `Papers.arxiv_1912_01546.BalancedPerturbation` | Section 3 nearly balanced multipartite bounds (`theorem_3_5`, `theorem_3_6`, `theorem_3_7`) |
| `Papers.arxiv_1912_01546.FourPartite` | Section 3 complete 4-partite bound (`theorem_3_8`) |

## Result Index

| Source Claim (`mainew.tex`) | Lean Declaration |
| :--- | :--- |
| Lemma 2.1 (`mainew.tex:210`) | `Papers.arxiv_1912_01546.lemma_2_1` |
| Lemma 2.2 (`mainew.tex:224`) | `Papers.arxiv_1912_01546.lemma_2_2` |
| Lemma 2.3 (`mainew.tex:228`) | `Papers.arxiv_1912_01546.lemma_2_3`, `Papers.arxiv_1912_01546.lemma_2_3_coloring` |
| Lemma 2.4 (`mainew.tex:232`) | `Papers.arxiv_1912_01546.lemma_2_4`, `Papers.arxiv_1912_01546.lemma_2_4_int` |
| Theorem 2.5 (`mainew.tex:251`) | `Papers.arxiv_1912_01546.theorem_2_5` |
| Theorem 3.1 (`mainew.tex:261`) | `Papers.arxiv_1912_01546.theorem_3_1` |
| Corollary 3.2 (`mainew.tex:297`) | `Papers.arxiv_1912_01546.corollary_3_2` |
| Theorem 3.3 (`mainew.tex:353`) | `Papers.arxiv_1912_01546.theorem_3_3` |
| Theorem 3.4 (`mainew.tex:442`) | `Papers.arxiv_1912_01546.theorem_3_4` |
| Theorem 3.5 (`mainew.tex:562`) | `Papers.arxiv_1912_01546.theorem_3_5` |
| Theorem 3.6 (`mainew.tex:664`) | `Papers.arxiv_1912_01546.theorem_3_6` |
| Theorem 3.7 (`mainew.tex:783`) | `Papers.arxiv_1912_01546.theorem_3_7` |
| Theorem 3.8 (`mainew.tex:841`) | `Papers.arxiv_1912_01546.theorem_3_8` |
