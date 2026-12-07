# Some non-sign-symmetric signed graphs with symmetric spectrum

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Farzaneh Ramezani, *"Some non-sign-symmetric signed graphs with symmetric spectrum"* (`arXiv:1909.06821v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record one mathematical statement discrepancy encountered when formalizing `main.tex` (`arXiv:1909.06821v1`), together with a compiling counterexample and its amended version.

---

### 1. Missing Connectedness Hypothesis in the Disjoint-Union Non-Sign-Symmetry Claim (`arXiv:1909.06821v1`, Section 3, `main.tex` line 259)

- **Compiled source statement**: The introductory paragraph of Section 3 (`main.tex`, line 259) states:
  > Let $\Gamma_1$, $\Gamma_2$ be two non-isomorphic, non-bipartite, cospectral graphs, then the signed graph $\Sigma = \Gamma_1^+ \cup \Gamma_2^-$ (disjoint union of $\Gamma_1^+$ and $\Gamma_2^-$) has symmetric spectrum but it is not sign-symmetric.
- **Note**: Under the paper's standing assumptions, graphs are simple and finite (`main.tex`, lines 102–103), without a standing connectedness assumption (indeed, disconnected graphs such as $C_6 \oplus K_1$ in Figure 2 are used later in the paper). When $\Gamma_1$ and $\Gamma_2$ are permitted to be disconnected, they may share an isomorphic non-bipartite component while differing only on cospectral bipartite components. Because every signed bipartite graph is sign-symmetric (`SimpleGraph.SignedGraph.isSignSymmetric_of_isBipartite`) and global sign negation exchanges $\Gamma_1^+$ with $\Gamma_1^-$ and $\Gamma_2^-$ with $\Gamma_2^+$, swapping the shared non-bipartite component while resigning the bipartite components shows that $\Gamma_1^+ \cup \Gamma_2^-$ can be sign-symmetric.
- **Lean counterexample and amended statement**:
  - Counterexample ($\Gamma_1 = K_3 \oplus K_{1,4}$ and $\Gamma_2 = K_3 \oplus (C_4 \oplus K_1)$, which are $8$-vertex, non-isomorphic, non-bipartite, and cospectral, yet $\Gamma_1^+ \cup \Gamma_2^-$ is sign-symmetric): `Papers.arxiv_1909_06821.disconnCospGraph_erratum_counterexample` in `Papers/arxiv_1909_06821/SymmetricSpectrumNeps.lean`, built on `disconnCospGraph1` and `disconnCospGraph2` in `Papers/arxiv_1909_06821/CospectralGraphs.lean`.
  - Amended statement (adding `hconn₁ : G₁.Connected`, which prevents any proper non-bipartite subcomponent of $\Gamma_1$ from matching $\Gamma_2$) and concrete $6$-vertex connected witness (`connCospGraph1` and `connCospGraph2`): `Papers.arxiv_1909_06821.not_isSignSymmetric_toAllPos_sum_toAllNeg` and `Papers.arxiv_1909_06821.connCospGraph_sum_witness` in `Papers/arxiv_1909_06821/SymmetricSpectrumNeps.lean`.

## Source & Attribution

- **Title**: *Some non-sign-symmetric signed graphs with symmetric spectrum*
- **Author(s)**: Farzaneh Ramezani
- **Copyright**: Copyright © 2019 Farzaneh Ramezani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1909.06821 (`arXiv:1909.06821v1`, `arXiv:1909.06821v1`); arXiv math.CO (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, theorems, propositions, lemmas, examples, conclusions, and formalizable remarks in `main.tex` (`arXiv:1909.06821v1`) are formalized under standard Lean axioms using canonical simple-graph and signed-simple-graph carriers:

- **Section 1 (Introduction & Figure 1)**: signed simple graphs, vertex resigning, switching equivalence, signed and switching isomorphisms, sign-symmetry, adjacency spectra, spectral symmetry of bipartite and sign-symmetric graphs, and the Et-Taoui–Fruchard $8$-vertex complete signed graph $SK_8$ (`sk8`) with exact characteristic polynomial $(X^2 - 17)(X^2 - 5)^2(X^2 - 1)$, symmetric spectrum, and non-sign-symmetry (`not_isSignSymmetric_sk8`).
- **Section 2 (Preliminaries)**:
  - **Section 2.1 (NEPS of signed graphs)**: signed non-complete extended $p$-sum ($\mathrm{NEPS}$) and the Germina–Hameed–Zaslavsky eigenvalue multiset theorem (Theorem 1, ).
  - **Section 2.2 (Rooted product of simple and signed graphs)**: Godsil–McKay determinant formula for unsigned and signed heterogeneous rooted products (Theorem 2 , Proposition 1 ) and Schwenk's rational and pointwise characteristic polynomial formulas (Theorem 3 ).
- **Section 3 (Main Results)**:
  - **Section 3 introduction**: spectral symmetry of $\Gamma_1^+ \cup \Gamma_2^-$ for cospectral $\Gamma_1, \Gamma_2$ (`hasSymmetricSpectrum_toAllPos_sum_toAllNeg`), together with a counterexample (`disconnCospGraph_erratum_counterexample`) showing why disconnected $\Gamma_1, \Gamma_2$ can make $\Gamma_1^+ \cup \Gamma_2^-$ sign-symmetric and an adjusted formulation assuming $\Gamma_1$ is connected (`not_isSignSymmetric_toAllPos_sum_toAllNeg`, witnessed by `connCospGraph1` and `connCospGraph2`).
  - **Section 3.1 (NEPS symmetric-spectrum criterion & Example)**: symmetric signed graph lists, compatible NEPS bases, odd NEPS polynomials, the main sufficient condition (Theorem 4, `hasSymmetricSpectrum_neps`), and the Cartesian-product example on `connCospGraph1` and `connCospGraph2` (`hasSymmetricSpectrum_neps_connCospGraph`, `not_isSignSymmetric_boxProd_connCospGraph`, `not_isSignSymmetric_neps_connCospGraph`).
  - **Section 3.2 (Rooted product symmetric-spectrum criterion, Lemma 1, Conclusion 1)**: spectral symmetry of $\Sigma[\Pi]$ whenever $\Sigma, \Pi, \Pi - r$ have symmetric spectrum (`hasSymmetricSpectrum_uniformRootedProduct`, proved directly via polynomial/rational matrix determinants without division-by-zero gaps), bipartite fiber specialization, non-sign-symmetry of $SK_8[\Pi]$ for signed bipartite $\Pi$ (Lemma 1, `not_isSignSymmetric_sk8_uniformRootedProduct`) and general $K_n$ centers (`n ≥ 3`), and infinite connected non-sign-symmetric families both from $SK_8$ and from arbitrary non-sign-symmetric centers via star fibers $K_{1,m}^+$ (`m ≥ 2`).
  - **Section 3.3 (Cospectral signed graphs, Proposition 3, Figure 2, Ending Remark)**: cospectrally rooted graphs, Proposition 3 (, `areCospectral_uniformRootedProduct_toAllPos`), the `7`-vertex cospectrally rooted Figure 2 pair (`fig2G`, `fig2H`, ) yielding cospectral switching-non-isomorphic rooted products (`not_isSwitchingIso_uniformRootedProduct_fig2`), and the heterogeneous Ending Remark for all-positive, all-negative, and arbitrary signed fiber families satisfying the coiso condition (`areCospectral_rootedProduct_of_signedCoiso`, `heteroFig2Product_witness`).

## Module Overview

All paper declarations reside inside `namespace Papers.arxiv_1909_06821` and are re-exported by `Papers/arxiv_1909_06821.lean`. Reusable paper-independent signed simple graph theory is developed in `PaperLib/Combinatorics/SignedGraph/`.

| Module | Source Location / Role | Contents |
|:--- |:--- |:--- |
| `PaperLib/Combinatorics/SignedGraph/Simple.lean` | Paper-independent foundation | `SimpleGraph.SignedGraph`, `switchBy`, `resign`, `IsSwitchingEquiv`, `SignedIso`, `IsSwitchingIso`, `IsSignSymmetric`, `adjMatrix`, `charpoly`, `spectrumMultiset`, `HasSymmetricSpectrum` |
| `PaperLib/Combinatorics/SignedGraph/Spectrum.lean` | Paper-independent foundation | Real spectral splitting, cospectrality, switching and `negTriangleDegree` invariants, negation parity, bipartite sign-symmetry, Sachs criterion, and disjoint-sum spectra |
| `PaperLib/Combinatorics/SignedGraph/NepsProduct.lean` | Paper-independent foundation | Unsigned Cvetković and signed Germina–Hameed–Zaslavsky `neps`, `boxProd`, and real eigenvalue/spectral formulas |
| `PaperLib/Combinatorics/SignedGraph/RootedProduct.lean` | Paper-independent foundation | Unsigned and signed heterogeneous/uniform `rootedProduct` and `uniformRootedProduct`, bipartite-fiber clique localization, Godsil–McKay determinant, and Schwenk's formula |
| `Papers/arxiv_1909_06821/CospectralGraphs.lean` | Section 3, Figure 2 | `fig2G`/`fig2H` (`7`-vertex cospectrally rooted pair), `connCospGraph1`/`connCospGraph2` (`6`-vertex connected non-bipartite cospectral pair), `disconnCospGraph1`/`disconnCospGraph2` (`8`-vertex disconnected non-bipartite cospectral pair) |
| `Papers/arxiv_1909_06821/SymmetricSpectrumNeps.lean` | Section 1 (Figure 1 ), Section 2.1, Section 3, Section 3.1 | `sk8`, disjoint-union theorem + formalization note counterexample + connected repair, Theorem 1, Theorem 4 (`hasSymmetricSpectrum_neps`), and Cartesian product example |
| `Papers/arxiv_1909_06821/RootedProductConstructions.lean` | Section 2.2, Section 3.2, Section 3.3 (, Ending Remark) | Godsil–McKay and Schwenk wrappers, Proposition 2, Lemma 1, Conclusion 1 infinite connected families, Proposition 3, Figure 2 witnesses, and heterogeneous `coiso` Ending Remark |
