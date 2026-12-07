# Direct Spectra of Bishop Spaces and Their Limits (`arXiv:1907.03273v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Iosif Petrakis**, *"Direct spectra of Bishop spaces and their limits"*, *Logical Methods in Computer Science*, Volume 17, Issue 2 (April 14, 2021), lmcs:5615 (`arXiv:1907.03273v4`).

## Formalization Notes

### Source Statement Notes (`arXiv:1907.03273v4`)

Source: Iosif Petrakis, *"Direct spectra of Bishop spaces and their limits"*, *Logical Methods in Computer Science*, Volume 17, Issue 2 (April 14, 2021), lmcs:5615 (`arXiv:1907.03273v4`, `submission.tex`).

### 1. Remark 9.4 (`submission.tex`, lines 3033–3040): Inhabitedness of the Directed Index Set

- **Compiled source statement (`arXiv:1907.03273v4`)**:
  Remark 9.4 (`submission.tex`, lines 3033–3040) states that if $(I, \preccurlyeq)$ is a directed set, $\mathcal{G} := (Y, G)$ is a Bishop space, and $S(\Lambda^{\preccurlyeq, Y})$ is the constant direct spectrum over $(I, \preccurlyeq_I)$ with fiber $\mathcal{G}$ and transport morphism $\mathrm{id}_Y$, then the direct limit $\varinjlim \mathcal{G}$ of $S(\Lambda^{\preccurlyeq, Y})$ is Bishop-isomorphic to $\mathcal{G}$, and consequently every Bishop space is Bishop-isomorphic to the direct limit of a direct spectrum over any given directed set.
- **Discrepancy under the paper's definitions**:
  Whereas the article explicitly specifies *"inhabited"* when nonemptiness of a set or subset is assumed (see `submission.tex`, lines 618, 1947, and Definition 6.6 at line 2075), Definition 4.1 (`submission.tex`, lines 1373–1389) defines a directed set $(I, \preccurlyeq_I)$ purely via universal clauses (extensionality, reflexivity, transitivity, and pairwise upper bounds $\forall i, j \in I,\, \exists k \in I,\, i \preccurlyeq_I k \land j \preccurlyeq_I k$), without requiring $I$ to be inhabited (contrast Dugundji, *Topology*, 1966, Appendix Two, Definition 1.1). When $I$ is the empty directed set, the direct sum $\sum_{i \in I}^{\preccurlyeq} \lambda_0(i)$ and the direct limit $\varinjlim \lambda_0(i)$ have empty carrier for every direct spectrum over $I$, so no Bishop morphism can exist from an inhabited Bishop space such as $\mathcal{R} = (\mathbb{R}, \mathrm{Bic}(\mathbb{R}))$ into $\varinjlim \mathcal{G}$.
- **Lean 4 counterexamples (`Papers.arxiv_1907_03273` in `Papers/arxiv_1907_03273/DirectLimit.lean`)**:
  - `Papers.arxiv_1907_03273.emptyDirectedSet`: the empty `BishopDirectedSet` satisfying all axioms of Definition 4.1.
  - `Papers.arxiv_1907_03273.not_constDirectSpectrum_directLimit_iso_empty`: proves `¬ (BishopDirectSpectrum.constDirectSpectrum emptyDirectedSet BishopSpace.real).directLimitSpace.Iso BishopSpace.real`.
  - `Papers.arxiv_1907_03273.not_exists_directLimit_iso_real_empty`: proves `¬ ∃ S : BishopDirectSpectrum emptyDirectedSet, S.directLimitSpace.Iso BishopSpace.real`.
- **Amended statements and non-vacuity witnesses (`Papers/arxiv_1907_03273/DirectLimit.lean`)**:
  - `Papers.arxiv_1907_03273.BishopDirectSpectrum.constDirectSpectrum_directLimitIsoOfIndex` (given an explicit index `i₀ : I.set`) and `Papers.arxiv_1907_03273.BishopDirectSpectrum.constDirectSpectrum_directLimit_iso` (under `[Nonempty I.set]`): establish `(constDirectSpectrum I G).directLimitSpace.Iso G`.
  - `Papers.arxiv_1907_03273.exists_directLimit_iso_of_nonempty`: establishes `∃ S : BishopDirectSpectrum I, S.directLimitSpace.Iso G` for every Bishop space `G` and every nonempty directed set `I` (`[Nonempty I.set]`).
  - `Papers.arxiv_1907_03273.constDirectSpectrum_nat_real_directLimit_iso` and `Papers.arxiv_1907_03273.exists_directLimit_iso_nat_real`: instantiate the amended theorems on `BishopDirectedSet.nat` and `BishopSpace.real`.

## Source & Attribution

- **Title**: *Direct spectra of Bishop spaces and their limits*
- **Author(s)**: Iosif Petrakis
- **Copyright**: Copyright © 2019–2021 Iosif Petrakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1907.03273v4 (`arXiv:1907.03273v4`); DOI: https://doi.org/10.23638/LMCS-17(2:4)2021; Logical Methods in Computer Science, Volume 17, Issue 2 (April 14, 2021) lmcs:5615
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion README.md are an AI-generated mathematical formalization adapted from the source article (`arXiv:1907.03273v4`). No endorsement by or affiliation with the original author or copyright holders is implied.

## Mathematical Scope & Source Notes

All compiled definitions, lemmas, propositions, corollaries, and theorems—and all remarks in their sound form—across Sections 2–11 of `arXiv:1907.03273v4` (`submission.tex`) are formalized in Lean 4 under standard Lean axioms, with zero additional axioms, open-conjecture hypotheses, or external megatheorems.

One minor hypothesis refinement is documented in `## Formalization Notes`: in Remark 9.4 (`submission.tex`, lines 3033–3040), the Bishop isomorphism between a Bishop space $\mathcal{G}$ and the direct limit of the constant direct spectrum with fiber $\mathcal{G}$ over a directed set $(I, \preccurlyeq)$ (and the resulting existence of a direct spectrum over $I$ whose direct limit is isomorphic to $\mathcal{G}$) requires $I$ to be inhabited (`[Nonempty I.set]` or an explicit index `(i₀ : I.set)`), since Definition 4.1 admits the empty directed set. Both the empty-index counterexamples (`Papers.arxiv_1907_03273.not_constDirectSpectrum_directLimit_iso_empty`, `Papers.arxiv_1907_03273.not_exists_directLimit_iso_real_empty`) and the repaired inhabited-index theorems (`Papers.arxiv_1907_03273.BishopDirectSpectrum.constDirectSpectrum_directLimit_iso`, `Papers.arxiv_1907_03273.exists_directLimit_iso_of_nonempty`, witnessed on `(ℕ, ≤)` and `ℝ` by `Papers.arxiv_1907_03273.constDirectSpectrum_nat_real_directLimit_iso` and `Papers.arxiv_1907_03273.exists_directLimit_iso_nat_real`) are formalized in `Papers/arxiv_1907_03273/DirectLimit.lean`.

## Section-to-Module Mapping

### General Bishop Setoid & Bishop Space Foundations (`PaperLib/Topology/TopologicalSpace/BishopSpace/`)

| Source section | Lean 4 module | Mathematical content |
|:--- |:--- |:--- |
| Section 2 (Definitions 2.1–2.6) | `PaperLib.Topology.TopologicalSpace.BishopSpace.Setoid` | Bundled setoids (`PaperLib.Topology.BishopSet`), extensional predicates and subsets, diagonal, non-dependent and dependent operation sets, equality-preserving functions (`PaperLib.Topology.BishopFun`), embeddings, surjections, Bishop set isomorphisms (`PaperLib.Topology.BishopEquiv`), and Bishop subsets (`PaperLib.Topology.BishopSubset`) with subset equivalence |
| Section 6 (Definitions 6.1–6.5) | `PaperLib.Topology.TopologicalSpace.BishopSpace.SetoidTopology` | `PaperLib.Topology.BishopContinuous` on $\mathbb{R}$ and equivalence with `Continuous`, uniform closeness and uniform closure, bounded real-valued functions, `PaperLib.Topology.BishopTopology` and `PaperLib.Topology.BishopSpace`, inductive Bishop closure (`PaperLib.Topology.BishopTopology.bishopClosure`), `PaperLib.Topology.BishopHom`, $\bigvee$-lifting, open morphisms, and `PaperLib.Topology.BishopIso` |
| Section 6 (Definition 6.6) | `PaperLib.Topology.TopologicalSpace.BishopSpace.Constructions` | Pullback lifting of inductive Bishop closures, induced and relative Bishop topologies and spaces, binary product Bishop topologies and spaces, and pointwise exponential Bishop topologies and spaces |

### Paper Formalization (`Papers/arxiv_1907_03273/`, `namespace Papers.arxiv_1907_03273`)

| Source section | Lean 4 module | Main formalized items |
|:--- |:--- |:--- |
| Sections 2–5 | `Papers.arxiv_1907_03273.Families` | Canonical finite subsets `oneSet`, `twoSet`; set-indexed families (`BishopFamily`, `BishopFamilyMap`, `BishopFamily.reIndex`, Definitions 3.1–3.3), exterior sums (`exteriorSum`), dependent sections (`dependentSection`, Definition 3.4), and induced embeddings (Proposition 3.5); extensional preorders and directed sets (`BishopPreorder`, `BishopDirectedSet`, Definition 4.1), moduli of directedness (`ModulusOfDirectedness`, Definition 4.2), and cofinal subsets (`BishopCofinalSubset`, `evenNatCofinal`, Definition 4.3, Remark 4.4); covariant and contravariant direct families (`DirectBishopFamily`, `ContraBishopFamily`, Definition 5.1), direct sums (`directSum`, Definition 5.2, Proposition 5.3), dependent products (`directProd`, `contraProd`), and induced maps (Proposition 5.4) |
| Section 7 | `Papers.arxiv_1907_03273.Spectra` | Set-indexed spectra (`BishopSpectrum`, Definition 7.1), covariant and contravariant direct spectra (`BishopDirectSpectrum`, `BishopContraSpectrum`, Definition 7.2), continuous spectrum-maps and equivalence, contravariant topology families (Remarks 7.3–7.4), sum Bishop space (`BishopDirectSpectrum.sumBishopSpace`, Definition 7.5), section pullbacks (Lemma 7.6), and induced morphisms (Proposition 7.7) |
| Section 8 & Section 9 quotient preliminaries | `Papers.arxiv_1907_03273.EquivalenceClasses` | Set-indexed families and sets of subsets (`BishopSubsetFamily`, `BishopSubsetFamilyMap`, `BishopSubsetSet`, Definitions 8.1–8.3, Remark 8.4), induced subset index set and two-way universal property (`inducedSubsetIndex`, Definition 8.5, Proposition 8.6), equivalence structures (`EquivStructure`, Definition 8.7), families of equivalence classes (Proposition 8.8, Corollary 8.9), and equality-class quotient (`eqlQuot`, `eqlStar`, `eqlFun`) |
| Section 9 (first part) | `Papers.arxiv_1907_03273.DirectLimit` | Direct limit set (`directLimitSet`, Definition 9.1), canonical insertions (`directLimitIncl`, Remark 9.2), direct limit topology and Bishop space (`directLimitSpace`, Definition 9.3), constant direct spectra (Remark 9.4), universal property of direct limits (`directLimitSpace_universal`, Proposition 9.5), common fiber representatives (`exists_common_representatives`, Definition 9.6, Proposition 9.7), and induced direct-limit maps, morphisms, embeddings, and functoriality (Theorem 9.8, Proposition 9.9) |
| Section 9 (second part) | `Papers.arxiv_1907_03273.DirectCofinality` | Relative direct spectrum over a cofinal subset (Definition 9.10), cofinal restriction and extension of topology sections (Lemma 9.11), cofinality isomorphism for direct limits (`cofinalDirectLimitIso`, Theorem 9.12), binary products of direct families and spectra (Proposition 9.13), product section lifts (Lemma 9.14), and bijective canonical morphism into the product of direct limits (`prodDirectLimitHom`, Proposition 9.15) |
| Section 10 | `Papers.arxiv_1907_03273.InverseLimit` | Products of directed sets and cofinal subsets (`BishopDirectedSet.prod`, `BishopCofinalSubset.prod`, Proposition 9.13(i)), inverse limit set, topology, subbase lifting, and Bishop space (`inverseLimitSpace`, Definition 10.1), universal property of inverse limits (`inverseLimitSpace_universal`, Proposition 10.2), induced inverse-limit maps, morphisms, embeddings, and functoriality (Theorem 10.3, Proposition 10.4), cofinality isomorphism for inverse limits (`cofinalInverseLimitIso`, Theorem 10.5), and products of contravariant spectra (`prodInverseLimitHom`, Proposition 10.6) |
| Section 11 | `Papers.arxiv_1907_03273.Duality` | Pre- and post-composition exponential morphisms (`precompExpHom`, `postcompExpHom`, Proposition 11.1), covariant and contravariant exponential spectra (`expInto`, `expFrom`, Proposition 11.2), first and second duality isomorphism theorems (`dualityExpIntoIso`, Theorem 11.3; `dualityExpFromIso`, Theorem 11.5), and converse duality morphisms and embedding criterion (`converseDualHom`, `isEmbedding_converseDualHom`, Proposition 11.4; `converseDualFromHom`, Proposition 11.6) |
