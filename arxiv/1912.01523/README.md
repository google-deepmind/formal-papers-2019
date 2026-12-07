# On Sets Containing a Unit Distance in Every Direction

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *On sets containing a unit distance in every direction* by
Pablo Shmerkin and Han Yu (`arXiv:1912.01523v3`; staged compiled TeX `shmerkin2021.tex` corresponding
to `arXiv:1912.01523v3` and *Discrete Analysis* 2021:5, DOI `10.19086/da.22058`).

## Formalization Notes

**Paper**: Pablo Shmerkin and Han Yu, *On sets containing a unit distance in every direction*,
`arXiv:1912.01523v3` (`arXiv:1912.01523v3`, *Discrete Analysis* 2021:5, DOI `10.19086/da.22058`).

None.

## Source & Attribution

- **Title**: *On sets containing a unit distance in every direction*
- **Author(s)**: Pablo Shmerkin, Han Yu
- **Copyright**: Copyright © 2019 Pablo Shmerkin, Han Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1912.01523 (`arXiv:1912.01523v3`, `arXiv:1912.01523v3`); *Discrete Analysis* 2021:5, DOI `10.19086/da.22058`; arXiv math.CA (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, proposition, lemma, construction, and dimension bound in the paper is proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized
pillars:

- **Planar lower bounds (Sections 3.1–3.3,  parts 1–2)**:
  - For every planar dipole Kakeya set $A \subseteq \mathbb{R}^2$ (`IsDipoleKakeyaSet 2 A`, i.e.,
    bounded $A$ with $S^1 \subseteq A - A$),
    $$\underline{\dim}_{\mathrm{B}}(A) \ge \frac{4}{7} \quad\text{and}\quad \dim_{\mathrm{A}}(A) \ge \frac{2}{3}$$
    (`lowerBoxDim_ge_four_sevenths`, `assouadDim_ge_two_thirds`,
    `planar_dipoleKakeya_dimension_bounds`).
  - Córdoba's planar $L^2$ Kakeya maximal inequality, cited in Case (i) of Section
    3.1, is proved from scratch under standard Lean axioms in
    `PaperLib.Analysis.HarmonicAnalysis.PlanarKakeyaMaximal`
    (`MeasureTheory.cordoba_kakeya_maximal_l2_le` and `MeasureTheory.cordoba_kakeya_maximal_l2`).
- **Compact constructions with small lower box dimension and zero Hausdorff dimension
  (Sections 4.1–4.2,  part 3)**:
  - For every $n \ge 2$, `lowerBoxConstruction n` is a compact dipole Kakeya set in $\mathbb{R}^n$
    satisfying
    $$\underline{\dim}_{\mathrm{B}}(\mathrm{lowerBoxConstruction}\, n) \le \frac{n(n - 1)}{2n - 1} \quad\text{and}\quad \dim_{\mathrm{H}}(\mathrm{lowerBoxConstruction}\, n) = 0$$
    (`isCompact_lowerBoxConstruction`, `isDipoleKakeyaSet_lowerBoxConstruction`,
    `lowerBoxDim_lowerBoxConstruction_le`, `lowerBoxDim_planarLowerBoxConstruction_le`,
    `dimH_lowerBoxConstruction_eq_zero`,
    `exists_compact_dipoleKakeya_lowerBoxDim_le_and_dimH_zero`).
- **Compact planar construction with exact box dimension $3 / 4$ (Section 4.3)**:
  - The quaternary rotated-arc limit union `upperBoxDipoleSet` is a compact planar dipole Kakeya set
    satisfying
    $$\overline{\dim}_{\mathrm{B}}(\mathrm{upperBoxDipoleSet}) = \underline{\dim}_{\mathrm{B}}(\mathrm{upperBoxDipoleSet}) = \frac{3}{4}$$
    (`isCompact_upperBoxDipoleSet`, `isDipoleKakeyaSet_upperBoxDipoleSet`,
    `upperBoxDim_upperBoxDipoleSet`, `lowerBoxDim_upperBoxDipoleSet`,
    `exists_compact_planar_dipoleKakeya_boxDim_eq_three_fourths`).
- **Open question**:
  - The paper's open question on whether the infimal planar upper and lower box dimensions equal
    $3 / 4$ and $2 / 3$ is recorded as the `Prop` definition `Problem12` (never assumed as a
    hypothesis), paired with the unconditional enclosures
    $[4 / 7, 2 / 3]$ (`iInf_planar_lowerBoxDim_mem_Icc`) and $[4 / 7, 3 / 4]$
    (`iInf_planar_upperBoxDim_mem_Icc`).
- **Figures**:
  - The TeX source references two illustrative figures (`arc2.png` and `arc3.png`, not bundled in
    the staged TeX archive) depicting the circular-arc transfer and quaternary quarter-arc rotation
    operations; both geometric constructions are completely specified in prose in Sections 4.1 and
    4.3 and formalized directly.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_1912_01523/Defs.lean` | `IsDipoleKakeyaSet`, `Problem12`, finite union stability of `Metric.upperBoxDim`, product identity $\underline{\dim}_{\mathrm{B}}(A \times A) = 2\underline{\dim}_{\mathrm{B}}(A)$, dimension hierarchy, and $(n - 1) / 2$ lower bound |
| `Papers/arxiv_1912_01523/GridBoxes.lean` | Half-open axis-parallel $\delta$-grid boxes (`gridBox`, `gridCenter`, `occupiedGridBoxes`) and covering/packing comparisons |
| `Papers/arxiv_1912_01523/AssouadBound.lean` | Maximal $\delta$-separated sets, planar two-annuli intersection localization, and $\dim_{\mathrm{A}}(A) \ge 2 / 3$ (Section 3.3) |
| `Papers/arxiv_1912_01523/PlanarLowerBound.lean` | Antipodally symmetric maximal $\delta$-separated nets on $S^1$, good/bad direction sets, and Case (i) via Córdoba's planar $L^2$ Kakeya maximal inequality (Section 3.1) |
| `Papers/arxiv_1912_01523/BadDirectionGraph.lean` | Symmetrized bad-direction graph, Case (ii) via two-annuli localization and Cauchy–Schwarz, and $\underline{\dim}_{\mathrm{B}}(A) \ge 4 / 7$ at $\gamma = 2 / 7$ (Section 3.2) |
| `Papers/arxiv_1912_01523/LowerBoxConstruction.lean` | Iterated spherical-cap transfer construction for $n \ge 2$ with $\underline{\dim}_{\mathrm{B}} \le n(n - 1) / (2n - 1)$ and $\dim_{\mathrm{H}} = 0$ (Sections 4.1–4.2) |
| `Papers/arxiv_1912_01523/UpperBoxConstruction.lean` | Quaternary rotated-arc splitting tree, opposite-arc duality, and compact $K \in \mathcal{DK}_2$ (Section 4.3) |
| `Papers/arxiv_1912_01523/UpperBoxDimension.lean` | Exact evaluation $\overline{\dim}_{\mathrm{B}}(K) = \underline{\dim}_{\mathrm{B}}(K) = 3 / 4$ (Section 4.3) |
| `Papers/arxiv_1912_01523/MainTheorem.lean` | Combined `main_theorem`, unconditional enclosures for `Problem12`, closure invariance, and concrete fractal dimension profiles |
| `PaperLib/Analysis/HarmonicAnalysis/PlanarKakeyaMaximal.lean` | Planar $1 \times \delta$ Kakeya tubes, transverse two-tube intersection volume estimate, and Córdoba's planar $L^2$ Kakeya maximal inequality |
