# `arxiv-1908.02902`: Proof of the Caccetta–Häggkvist Conjecture for Digraphs with Small Independence Number

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Patrick Hompe, *Proof of the Caccetta–Häggkvist conjecture for digraphs
with small independence number* (`arXiv:1908.02902v4`, submitted 2019-08-07, revised 2022-02-22;
*Discrete Mathematics*, Volume 343, Issue 12, 2020, 112125).

## Source & Attribution

- **Title**: *Proof of the Caccetta–Häggkvist conjecture for digraphs with small independence number*
- **Author(s)**: Patrick Hompe
- **Copyright**: Copyright © 2019 Patrick Hompe (`arXiv:1908.02902v4`, submitted 2019-08-07, revised 2022-02-22; journal version published in *Discrete Mathematics* 343(12):112125, 2020; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1908.02902 (`arXiv:1908.02902v4`, revised 2022-02-22); DOI: https://doi.org/10.1016/j.disc.2020.112125; *Discrete Mathematics*, Volume 343, Issue 12, 2020, 112125
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from `arXiv:1908.02902v4`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All eight mathematical results of `arXiv:1908.02902v4` (Lemma 1.1, Lemma 1.2, Conjecture 1.1,
Lemma 2.1, Lemma 2.2, Theorem 2.1, Theorem 2.2, and Theorem 2.3) are formalized verbatim in
`Papers.arxiv_1908_02902` and proved directly in Lean 4 under standard Lean axioms, building on
`PaperLib.Combinatorics.Digraph.Independence`, `PaperLib.Combinatorics.Digraph.Lichiardopol`,
`PaperLib.Combinatorics.Digraph.Metric`, and `PaperLib.Combinatorics.Digraph.BipartiteCycle`
(shortest-path layers, independence numbers, directed girth, transitive tournaments, Rédei's
Hamiltonian chains, and Lichiardopol's `α(D) ≤ 2` theorems).

## Module Structure & Source Correspondence

| Module | Source items (`arXiv:1908.02902v4`, `main.tex`) | Key declarations (`namespace Papers.arxiv_1908_02902`) |
| :--- | :--- | :--- |
| `Papers.arxiv_1908_02902.Basic` | Section 1 (`N_1^+`, `N_i^-`), Lemma 1.1, Lemma 1.2, Conjecture 1.1, Lemma 2.1 | `layerCompl`, `girth_le_two_mul_indepNum_add_one`, `isAcyclic_induce_of_two_mul_indepNum_le`, `exists_isPath_isSink_length_le_two_mul_indepNum_sub_one` |
| `Papers.arxiv_1908_02902.LayerLemma` | Lemma 2.2 | `isStableBetween_insert_layerNodes_layerCompl`, `isStableBetween_layerNodes_distLayer_one`, `layerLemma` |
| `Papers.arxiv_1908_02902.MainTheorems` | Theorem 2.1, Theorem 2.2, Theorem 2.3, Conjecture 1.1, `α = 3` witnesses | `egirth_le_two_mul_indepNum`, `egirth_le_two_mul_indepNum_sub_one`, `caccettaHaggkvist_of_indepNum_le_add_one_div_two`, `conjectureCH_iff_caccettaHaggkvistConjecture` |

## Formalization Notes

All numbered statements in `arXiv:1908.02902v4` (`main.tex`) are formalized verbatim without
modifying any theorem or lemma statement. The following minor proof-prose and convention notes were
observed during formalization (all theorem statements remain unaffected):

- **Section 2, Lemma 2.2 proof (`main.tex:101`)**: The proof of Lemma 2.2 cites Lemma 1.1 where
  Lemma 1.2 (`isAcyclic_induce_of_two_mul_indepNum_le`) is the direct acyclicity lemma used to
  deduce that `S_i` is acyclic.
- **Section 2, Lemma 2.2 proof (`main.tex:109`)**: Writes `N_1^+(v_i) ⊂ N_1^-(v)` where the `i = 1`
  specialization `N_1^+(v_1) ⊂ N_1^-(v)` is intended.
- **Section 1 remark (`main.tex:84`)**: Remarks that `k = 2` makes a simple digraph non-simple,
  conflating loopless digraphs without parallel arcs in the same direction with oriented
  (asymmetric) digraphs. Theorem 2.1, Theorem 2.2, and Theorem 2.3 nevertheless hold unconditionally
  for all finite digraphs (`D.egirth ≤ 2` whenever `¬ D.IsOriented` and `D.egirth ≤ 1` whenever
  `¬ D.IsLoopless`), so the formalization drops the redundant simplicity restriction cleanly.
