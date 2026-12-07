# Relationships Between Six Incircles (`arXiv:1908.02151v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Relationships Between Six Incircles*
- **Author(s)**: Stanley Rabinowitz
- **Copyright**: \copyright SJM \\ (Copyright © 2019 Stanley Rabinowitz, retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/1908.02151 (`arXiv:1908.02151v2`); *Sangaku Journal of Mathematics*, **3** (2019), 51–66, http://www.sangaku-journal.eu/2019/SJM_2019_51-66_Rabinowitz.pdf
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all 13 theorems, 3 lemmas, and Equation (1) from Sections 2–7 of
Stanley Rabinowitz, *Relationships Between Six Incircles* (`arXiv:1908.02151v2`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_1908_02151`. (Section 1 recounts historical background from *Seiyō Sampō*
(1781) and an 1814 Chiba sangaku tablet; Section 8 lists open problems for future research.)

All geometric objects are represented directly on canonical Euclidean simplex and cevian carriers:
`Affine.Triangle ℝ P` (`Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic`), `Simplex.interior`
(`Mathlib.Analysis.Normed.Affine.Simplex`), `Affine.Simplex.cevianPoint`
(`PaperLib.Geometry.CevianSimplex.Volume`), `inradius`, `circumradius`, `orthocenter`,
`centroid`, `incenter`, and `volume`, with explicit planar realizations in
`EuclideanSpace ℝ (Fin 2)`.

## Module Map

| Paper Section | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section 2 (Notation) & Section 7 (Area Theorems) | [`Basic.lean`](Papers/arxiv_1908_02151/Basic.lean) | Six counterclockwise cevian subtriangles `cevianSubtriangle1`..`cevianSubtriangle6`, `semiperimeter`, `subInradius1`..`6`, `subSemiperimeter1`..`6`, `subCircumradius1`..`6`, `subArea1`..`6`, `inradius_eq_volume_div_semiperimeter`, barycentric area formulas `subArea1_eq`..`6_eq`, `prod_odd_subArea_eq_prod_even` (`K_1 K_3 K_5 = K_2 K_4 K_6`), and `sum_inv_odd_subArea_eq_sum_inv_even`. |
| Sections 3–5 (Orthocenter, Centroid, Circumcenter) | [`ClassicalCenters.lean`](Papers/arxiv_1908_02151/ClassicalCenters.lean) | Section 3: `orthocenter_mem_interior_of_acuteAngled`, similarity ratios `subInradius1_div_dist_eq_subInradius4_div_dist` (and `3–6`, `5–2`), `thm_orthocenter`. Section 4: `centroid_mem_interior`, `lemma_medians`, `lemma_perims`, `thm_centroid`, `thm_oddEvenReciprocals`. Section 5: `circumcenter_mem_interior_of_acuteAngled`, `lemma_circumtrig`, `thm_circumcenter`, `thm_circumcenter_circumradius_eq` (`R_1 = R_2`, `R_3 = R_4`, `R_5 = R_6`). |
| Sections 6–7 (Trigonometric Parameterization) | [`TrigModel.lean`](Papers/arxiv_1908_02151/TrigModel.lean) | Interior cevian angles `anglePBA`, `anglePBC`, `anglePCB`, `anglePCA`, vertex and interior angle decompositions, segment lengths `dist_AB_eq`..`dist_MD_eq` via the Law of Sines, Ceva's theorem, the Law of Cosines, and Menelaus's theorem, and closed-form formulas for `s_i`, `K_i`, `r_i`, and `1 / r_i`. |
| Section 6 (The Incenter) | [`Incenter.lean`](Papers/arxiv_1908_02151/Incenter.lean) | `incenter_mem_interior`, half-angle identities, cotangent ratio formula `eq_trig`, rational cotangent formulas `subInradius6_div_subInradius1_eq_cot`, `subInradius2_div_subInradius3_eq_cot`, `subInradius4_div_subInradius5_eq_cot`, `thm_incenter60`, `thm_incenter120` & `thm_incenter120_div`, radical inradii `subInradius1_thirty_sixty_ninety`..`6_thirty_sixty_ninety`, and all five `30°–60°–90°` identities. |
| Section 7 (Other Points & Planar Realizations) | [`ParametricPoints.lean`](Papers/arxiv_1908_02151/ParametricPoints.lean) | `thm_linear`, `thm_6thinvIncircles`, `thm_5invIncircles_case1`..`5` & `thm_5invIncircles` ( across all five families of Figure `fig:parametric1`), and concrete `EuclideanSpace ℝ (Fin 2)` realizations `exists_interior_point_with_angles`, `witness_thm_linear`, `witness_thm_6thinvIncircles`, and `witness_thm_5invIncircles_case1`..`5`. |
