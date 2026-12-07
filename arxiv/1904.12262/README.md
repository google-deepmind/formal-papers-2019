# Formalization of *The Fuglede conjecture for convex domains is true in all dimensions* (`arXiv:1904.12262v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nir Lev and Máté Matolcsi, *The Fuglede conjecture for convex domains is true in all dimensions*, published in *Acta Mathematica* **228** (2022), no. 2, 385–420 (`arXiv:1904.12262v4`, `arXiv:1904.12262`).

## Formalization Notes

Source paper: Nir Lev, Máté Matolcsi, *The Fuglede conjecture for convex domains is true in all dimensions*, *Acta Mathematica* **228** (2022), no. 2, 385–420 (`arXiv:1904.12262v4`, `arXiv:1904.12262`, https://arxiv.org/abs/1904.12262, DOI: https://doi.org/10.4310/acta.2022.v228.n2.a3; copyright © 2022 Nir Lev, Máté Matolcsi, licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode, provided without warranties; AI-generated Lean 4 adaptation with no endorsement by the original authors implied).

- **Positive Borel measure specialization in Section 2.2**: In Section 2.2 (including **Lemma 2.1**, `integral_fourier_conv_finite`, and **Lemma 2.2**, `conv_ae_eq_one_of_tendsto_vague`), the source paper permits Borel measures that are either positive or (potentially unbounded) complex Radon measures. Because Mathlib's `MeasureTheory.ComplexMeasure` models globally finite total-variation vector measures (`|μ|(Set.univ) < ∞`), the formalization specializes measures throughout to positive Borel measures (`MeasureTheory.Measure`, together with `[IsLocallyFiniteMeasure]` where the source assumes local finiteness). In `conv_ae_eq_one_of_tendsto_vague`, the integrable convolution kernel `f` retains its complex codomain `EuclideanSpace ℝ (Fin d) → ℂ`, and translation boundedness of `σ` (Lemma 2.1) and `μ` (Lemma 2.2) is derived from `[IsLocallyFiniteMeasure]` rather than assumed. All downstream applications in the paper (weak-tiling measures, autocorrelations, and diffraction measures) use positive translation-bounded Borel measures.

## Source & Attribution

- **Title**: *The Fuglede conjecture for convex domains is true in all dimensions*
- **Author(s)**: Nir Lev, Máté Matolcsi
- **Copyright**: Copyright © 2022 Nir Lev, Máté Matolcsi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1904.12262 (`arXiv:1904.12262`, version `arXiv:1904.12262v4`); DOI: https://doi.org/10.4310/acta.2022.v228.n2.a3; Acta Mathematica
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every compiled definition, lemma, theorem, corollary, example, footnote, and figure construction of `main.tex` (`arXiv:1904.12262v4`) is formalized in `namespace Papers.arxiv_1904_12262` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) together with the Venkov–McMullen theorem (`PaperLib.Convex.venkov_mcmullen_parallelohedron` in `PaperLib`) cited in Section 1.2 of the paper (`main.tex:272–322`), as Kolountzakis's central-symmetry theorem and the Greenfeld–Lev facet-symmetry theorem in `PolytopeSymmetry.lean` are proved under standard Lean axioms.

All new theorems and intermediate steps introduced by Lev and Matolcsi in `arXiv:1904.12262v4` are proved under standard Lean axioms alone (with zero external literature-theorem dependencies), including:
- **Theorem 1.2** (`Papers.arxiv_1904_12262.isPolytope_of_isConvexBody_of_isSpectralSet`): every spectral convex body in $\mathbb{R}^d$ is a convex polytope.
- **Theorem 1.3** (`Papers.arxiv_1904_12262.belt_ncard_eq_four_or_six_of_isSpectralSet`): every belt of a centrally symmetric spectral convex polytope with centrally symmetric facets has cardinality $4$ or $6$.
- **Theorem 1.5** & **Theorem 3.1** (`Papers.arxiv_1904_12262.admitsWeakTiling_compl_of_isSpectralSet`, `Papers.arxiv_1904_12262.exists_isTranslationBounded_isWeakTilingMeasure_compl_of_isSpectralSet`, `Papers.arxiv_1904_12262.exists_autocorrelation_diffraction_measure`): existence of autocorrelation, diffraction, and translation-bounded weak tiling of $\Omega^\complement$ for every bounded measurable spectral set $\Omega \subset \mathbb{R}^d$.
- **Theorem 3.5**, **Figure 3.1**, & **Theorem 3.6**: geometric non-spectrality criterion, explicit non-spectral planar domain with an L-shaped hole (`holedPlanarDomain`), and zero boundary Lebesgue measure for bounded open spectral sets.
- **Examples 3.2, 3.3, & 3.4**: lattice tilings, the periodic non-lattice two-interval tile $[0, \tfrac{1}{2}] \cup [1, \tfrac{3}{2}]$, and the quadratic shear tiling $\Lambda_\alpha = \{(n, n^2\alpha + m) : n, m \in \mathbb{Z}\}$ for irrational $\alpha$ exhibiting mixed pure-point and singular-continuous diffraction.
- **Theorem 4.1** (`Papers.arxiv_1904_12262.isPolytope_of_admitsWeakTiling_compl`): every convex body whose complement admits a weak tiling by translates of the body is a convex polytope.
- **Theorem 6.1** (`Papers.arxiv_1904_12262.belt_ncard_eq_four_or_six_of_admitsWeakTiling_compl`): every belt of a centrally symmetric convex polytope with centrally symmetric facets whose complement admits a weak tiling has cardinality $4$ or $6$.
- **Footnote 1** (`main.tex:237–240`, `Papers.arxiv_1904_12262.exists_isConvexBody_ae_eq_of_convex`) and **Unit Cube Witness** (`main.tex:201`, `Papers.arxiv_1904_12262.hasLebesgueSpectrum_centeredClosedUnitCube_stdLattice`).

Combining Theorems 1.2 and 1.3 with the Kolountzakis, Greenfeld–Lev, and Venkov–McMullen theorems yields **Theorem 1.1** (`Papers.arxiv_1904_12262.isPolytope_and_exists_isFaceToFaceLatticeTiling_of_isSpectralSet`) and the full Fuglede equivalence in all dimensions both for convex bodies (`Papers.arxiv_1904_12262.isSpectralSet_iff_isTranslationalTile_of_isConvexBody`) and for arbitrary measurable convex sets (`Papers.arxiv_1904_12262.isSpectralSet_iff_isTranslationalTile_of_convex`).

## Module Structure

| Module | Sections | Summary |
|:--- |:--- |:--- |
| `Papers/arxiv_1904_12262/TranslationBounded.lean` | §2.1–2.2 | `posDiffSet`, `countingOn`, `IsTranslationBounded`, `IsUniformlyTranslationBounded`, `IsBallRelativelyDense` |
| `Papers/arxiv_1904_12262/VagueCompactness.lean` | §2.2 | Vague compactness, Bochner–Schwartz limit, Lemma 2.1, Lemma 2.2 |
| `Papers/arxiv_1904_12262/WeakTiling.lean` | §1.3, §2.3–2.4 | `spectralKernel`, Lemma 2.3, `IsWeakTilingMeasure`, `AdmitsWeakTiling`, Lemmas 2.4–2.5, Corollary 2.6 |
| `Papers/arxiv_1904_12262/Diffraction.lean` | §1.3, §3.1–3.2, §3.4 | Theorem 3.1, Theorem 1.5, Theorem 3.5, Figure 3.1 (`holedPlanarDomain`), Theorem 3.6 |
| `Papers/arxiv_1904_12262/DiffractionExamples.lean` | §3.3 | Example 3.2: lattice tilings and pure-point diffraction |
| `Papers/arxiv_1904_12262/TwoIntervalExample.lean` | §3.3 | Example 3.3: periodic non-lattice two-interval spectral tile |
| `Papers/arxiv_1904_12262/QuadraticShearTiling.lean` | §3.3 | Example 3.4, Part I: quadratic shear tiling, spectrum, and line restrictions |
| `Papers/arxiv_1904_12262/QuadraticShearExample.lean` | §3.3 | Example 3.4, Part II: Weyl equidistribution, vague limit, mixed diffraction |
| `Papers/arxiv_1904_12262/Polytope.lean` | §4 | Regular boundary points, Lemmas 4.2–4.5, Theorem 4.1 |
| `Papers/arxiv_1904_12262/FacetCoordinates.lean` | §5.1 | Orthogonal splitting, affine-isometry embeddings, Hausdorff measure, `facetSupportHalfspace` |
| `Papers/arxiv_1904_12262/FacetGeometry.lean` | §5.1–5.2 | Lemmas 5.1–5.4: difference interiors, face spans, local halfspace collars |
| `Papers/arxiv_1904_12262/FacetAsymptotics.lean` | §5.3–5.4 | Lemmas 5.5–5.6 and Figure 5.1: slab prism and subfacet wedge volume asymptotics |
| `Papers/arxiv_1904_12262/FacetCovering.lean` | §5.5–5.7 | Lemmas 5.7–5.9: opposite-normal separation and weak covering of shared facets and subfacet wedges |
| `Papers/arxiv_1904_12262/FacetPrisms.lean` | §6.1–6.3 | Facet shifts $\tau_F$, carriers $T_F$, prisms $C_F, D_F$, Lemmas 6.2–6.3, Figure 6.1 |
| `Papers/arxiv_1904_12262/BeltCovering.lean` | §6.4 | Subfacet shifts $S_{F,G}$, measures $\mu''_{F,G}, \nu''_{F,G}$, Lemma 6.4, Figure 6.2 |
| `Papers/arxiv_1904_12262/IntersectionPolytope.lean` | §6.5 | Lemma 6.5, Figures 6.3–6.4 |
| `Papers/arxiv_1904_12262/MainResults.lean` | §6.6, §1 | Theorem 6.1, Theorems 1.2, 1.3, 1.1, Fuglede equivalence, Footnote 1, centered unit cube |

Shared reusable convex-geometric and spectral-measure infrastructure introduced for this paper lives in:
- `PaperLib/Geometry/Convex/Parallelohedron/Belts.lean` (subfacets, diamond property, symmetry centers, belts, belt cardinalities $\ge 4$ and even, face-to-face lattice tilings, parallelohedra)
- `PaperLib/Geometry/Convex/Parallelohedron/VenkovMcMullen.lean` (Venkov–McMullen theorem and equivalence between translational tiling and `Convex.IsParallelohedron`)
- `PaperLib/Analysis/Fourier/SpectralMeasure/PolytopeSymmetry.lean` (Kolountzakis central symmetry and Greenfeld–Lev facet symmetry for spectral convex bodies/polytopes, proved under standard Lean axioms)

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_1904_12262` | Axiom profile |
|:--- |:--- |:--- |
| §1.1 Spectrum definition, Eq. (1.1) (L193–201) | `MeasureTheory.HasLebesgueSpectrum`, `MeasureTheory.IsSpectralSet` (reused from `PaperLib`), `centeredClosedUnitCube`, `hasLebesgueSpectrum_centeredClosedUnitCube_stdLattice` | Standard Lean axioms |
| §1.1 Footnote 1 (L237–240) | `exists_isConvexBody_ae_eq_of_convex`, `isSpectralSet_iff_isTranslationalTile_of_convex` | Standard Lean axioms / + Venkov–McMullen for equivalence |
| **Theorem 1.1** (L258–263) & Fuglede equivalence (L265–267, L306–309) | `isPolytope_and_exists_isFaceToFaceLatticeTiling_of_isSpectralSet`, `isSpectralSet_iff_isTranslationalTile_of_isConvexBody`, `isSpectralSet_iff_isParallelohedron_of_isConvexBody`, `isConvexBody_isSpectralSet_isTile_centeredClosedUnitCube` | Standard Lean axioms + Venkov–McMullen (unit cube: standard Lean axioms) |
| **Theorem 1.2** (L349–353) | `isPolytope_of_isConvexBody_of_isSpectralSet` | Standard Lean axioms |
| **Theorem 1.3** (L356–361) | `belt_ncard_eq_four_or_six_of_isSpectralSet` | Standard Lean axioms |
| §1.3 Definition of weak & proper tiling (L382–389, L393–400) | `indicatorConv`, `IsWeakTilingMeasure`, `AdmitsWeakTiling`, `IsProperTilingMeasure`, `AdmitsProperTiling`, `admitsProperTiling_compl_iff_isTranslationalTile` | Standard Lean axioms |
| **Theorem 1.5** (L409–416) | `admitsWeakTiling_compl_of_isSpectralSet` | Standard Lean axioms |
| §2.1–2.2 Notation & translation-bounded measures (L502–598) | `posDiffSet`, `countingOn`, `IsTranslationBounded`, `IsUniformlyTranslationBounded`, `IsBallRelativelyDense`, `isTranslationBounded_of_tendsto_vague`, `exists_subseq_vague_tendsto_of_isUniformlyTranslationBounded`, `exists_fourierMeasure_of_tendsto_vague_positiveDefinite`, `isTranslationBounded_of_fourier_eq_measure` | Standard Lean axioms |
| **Lemma 2.1** (L600–607) | `integral_fourier_conv_finite`, `integral_mul_fourier_indicator_neg_eq` | Standard Lean axioms |
| **Lemma 2.2** (L634–641) | `conv_ae_eq_one_of_tendsto_vague` | Standard Lean axioms |
| **Lemma 2.3** (L696–702) | `spectralKernel`, `hasLebesgueSpectrum_iff_conv_spectralKernel_ae_eq_one`, `isUniformlyDiscrete_of_hasLebesgueSpectrum`, `isRelativelyDense_of_hasLebesgueSpectrum`, `tendsto_boundaryPair_div_ncard_zero` | Standard Lean axioms |
| **Lemma 2.4** (L720–727) | `isTranslationBounded_of_indicator_conv_ae_le_one` | Standard Lean axioms |
| **Lemma 2.5** (L758–766) | `volume_vadd_inter_eq_zero_of_mem_support`, `volume_vadd_inter_compl_eq_zero_of_mem_support` | Standard Lean axioms |
| **Corollary 2.6** (L793–800) | `support_subset_compl_posDiffSet_of_isWeakTilingMeasure` | Standard Lean axioms |
| **Theorem 3.1** (L849–866) | `exists_autocorrelation_diffraction_measure`, `exists_isTranslationBounded_isWeakTilingMeasure_compl_of_isSpectralSet` | Standard Lean axioms |
| **Example 3.2** (L1041–1056) | `latticeDual_truncation_conv_eq_countingOn`, `latticeTile_autocorrelation_diffraction_properTiling` | Standard Lean axioms |
| **Example 3.3** (L1059–1079) | `twoIntervalSet`, `twoIntervalTransSet`, `not_exists_addSubgroup_twoIntervalTransSet`, `isProperTilingMeasure_univ_twoInterval`, `hasLebesgueSpectrum_twoIntervalSet`, `twoInterval_autocorrelation_diffraction_weakTiling` | Standard Lean axioms |
| **Example 3.4** (L1081–1130) | `centeredUnitSquare`, `quadraticShearSet`, `isProperTilingMeasure_univ_quadraticShear`, `hasLebesgueSpectrum_quadraticShear`, `quadraticShear_truncation_line_restriction`, `quadraticShear_tendsto_vague_autocorrelation`, `quadraticShear_fourier_autocorrelation_eq_diffraction`, `quadraticShear_autocorrelation_diffraction_weakTiling` | Standard Lean axioms |
| **Theorem 3.5** (L1143–1155) | `not_admitsWeakTiling_compl_of_obstructed_subset`, `not_isSpectralSet_of_obstructed_subset` | Standard Lean axioms |
| **Figure 3.1** (L1204–1227) | `holedPlanarDomain`, `not_isSpectralSet_holedPlanarDomain` | Standard Lean axioms |
| **Theorem 3.6** (L1238–1242) | `volume_frontier_eq_zero_of_isOpen_of_isSpectralSet` | Standard Lean axioms |
| **Theorem 4.1** (L1296–1301) | `isPolytope_of_admitsWeakTiling_compl` | Standard Lean axioms |
| §4.1 Regular boundary points (L1309–1358) | `IsExteriorUnitNormal`, `IsRegularBoundaryPoint`, `exteriorUnitNormal`, `dense_regularBoundaryPoints`, `eq_iInter_supportHalfspace_frontier` | Standard Lean axioms |
| **Lemma 4.2** (L1363–1370) | `exists_seq_regularBoundaryPoint_injective_normal_of_not_isPolytope` | Standard Lean axioms |
| **Lemma 4.3** (L1430–1441) | `exists_nhds_disjoint_vadd_of_notMem_nhds_supportFaceSet` | Standard Lean axioms |
| **Lemma 4.4** (L1479–1490) | `one_le_measure_vadd_neg_supportFaceSet_of_isWeakTilingMeasure` | Standard Lean axioms |
| **Lemma 4.5** (L1534–1544) | `disjoint_vadd_neg_supportFaceSet_of_ne` | Standard Lean axioms |
| **Lemma 5.1** (L1706–1712) | `interior_sub_interior_eq_of_convex`, `interior_sub_interior_eq` | Standard Lean axioms |
| **Lemma 5.2** (L1735–1742) | `intrinsicInterior_sub_subset_interior_sub` | Standard Lean axioms |
| §5.2 Face affine-span intersection & local collars | `inter_affineSpan_eq_of_isFace`, `eq_of_isFacet_subset_isFacet` | Standard Lean axioms |
| **Lemma 5.3** (L1764–1772) | `exists_open_nhds_inter_facetSupportHalfspace_subset_of_isFacet`, `exists_open_nhds_inter_halfspace_subset_of_isFacet` | Standard Lean axioms |
| **Lemma 5.4** (L1793–1803) | `exists_open_nhds_inter_facetSupportHalfspaces_subset_of_isSubfacet`, `exists_open_nhds_inter_halfspaces_subset_of_isSubfacet` | Standard Lean axioms |
| **Lemma 5.5** & **Figure 5.1** (L1825–1923) | `tendsto_volume_symmDiff_slab_prism_div_zero` | Standard Lean axioms |
| **Lemma 5.6** (L1967–1981) | `exists_pos_volumeReal_subfacet_wedge_eq_mul_sq`, `tendsto_volume_symmDiff_subfacet_wedge_div_sq_zero`, `tendsto_volume_symmDiff_subfacet_wedge_halfspaces_div_sq_zero` | Standard Lean axioms |
| **Lemma 5.7** (L2026–2038) | `exists_nhds_disjoint_vadd_of_opposite_normal` | Standard Lean axioms |
| **Lemma 5.8** (L2047–2059) | `one_le_indicatorConv_facet_of_disjoint_interior`, `measure_le_conv_facet_of_disjoint_interior` | Standard Lean axioms |
| **Lemma 5.9** (L2226–2247) | `tendsto_subfacet_wedge_indicatorConv_lt_div_volumeReal_zero`, `tendsto_subfacet_wedge_halfspaces_indicatorConv_lt_div_volumeReal_zero` | Standard Lean axioms |
| **Theorem 6.1** (L2328–2337, L3376–3429) | `belt_ncard_eq_four_or_six_of_admitsWeakTiling_compl` | Standard Lean axioms |
| §6.1–6.2 Facet belts & carriers, Eq. (6.1) (L2347–2405) | `Convex.belt` (in `Belts.lean`), `facetTransVec`, `facetRelintShift`, `disjoint_facetRelintShift_of_ne`, `facetRestrMeasure`, `facetShiftedMeasure` | Standard Lean axioms |
| **Lemma 6.2** (L2407–2412) | `one_le_indicatorConv_facet_facetShiftedMeasure` | Standard Lean axioms |
| **Lemma 6.3** & **Figure 6.1** (L2434–2641) | `innerFacetPrism`, `outerFacetPrism`, `nonempty_interior_innerFacetPrism_and_outerFacetPrism`, `one_le_indicatorConv_innerFacetPrism` | Standard Lean axioms |
| §6.4 Subfacet carriers, Eq. (6.2) (L2650–2682) | `subfacetRelintShift`, `disjoint_subfacetRelintShift_of_ne`, `subfacetRestrMeasure`, `subfacetShiftedMeasure`, `isFiniteMeasure_and_support_subfacetShiftedMeasure` | Standard Lean axioms |
| **Lemma 6.4** & **Figure 6.2** (L2684–2961) | `one_le_indicatorConv_subfacet_of_six_le_belt` | Standard Lean axioms |
| **Lemma 6.5** & **Figures 6.3–6.4** (L2967–3368) | `subfacet_intersection_polytope_of_eight_le_belt` | Standard Lean axioms |
