# Further generalizations of the parallelogram law (`arXiv:1910.06645`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Antonio M. Oller-Marcén, *Further generalizations of the parallelogram law* (`arXiv:1910.06645`).

## Source & Attribution

- **Title**: *Further generalizations of the parallelogram law*
- **Author(s)**: Antonio M. Oller-Marcén
- **Copyright**: Copyright © 2019 Antonio M. Oller-Marcén (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1910.06645 (`arXiv:1910.06645v1`); arXiv math.MG (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, algebraic identities, geometric enumerations, and theorems from Sections 1–3 of `main.tex` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

All geometric objects are modeled on canonical Euclidean, convex, exterior-power, and geometric-measure-theoretic types (`InnerProductSpace`, `EuclideanSpace ℝ (Fin n)`, `parallelepiped`, `exteriorPower`, `Convex.zonotope`, `Convex.IsKFace`, and `MeasureTheory.Measure.euclideanHausdorffMeasure`), with explicit examples verified on the standard unit cube in `EuclideanSpace ℝ (Fin 3)` for $k = 1$ and $k = 2$.

## Module Structure

| Source section | Lean module | Main formalized results |
|:--- |:--- |:--- |
| Section 1 (Introduction) | `Papers.arxiv-1910.06645.Introduction` | Classical, three-vector, and $N$-vector sign-sum parallelogram laws (`parallelogram_law_eq`, `parallelogram_law_ratio_form`, `parallelogram_law_three`, `parallelogram_law_sign_sum`); ordered exterior-power helpers (`subsetWedge`, `consSubsetWedge`); Fonda's exterior-power identity (`fonda_identity`, `fonda_identity_euclideanSpace`). |
| Section 2 (Notation and preliminaries) | `Papers.arxiv-1910.06645.Preliminaries` | Parallelotopes (`parallelotope`), $k$-faces (`baseFace`, `face`, `FaceIndex`, `isKFace_parallelotope_iff`, `ncard_isKFace_parallelotope`), $k$-diagonals (`diagVec`, `diagonal`, `DiagIndex`, `diagIndex_injective`, `diagonalSet`, `ncard_diagonalSet`), and $k$-dimensional Euclidean Hausdorff measure formulas (`toReal_euclideanHausdorffMeasure_face`, `toReal_euclideanHausdorffMeasure_diagonal`). |
| Section 3 (Proof of main theorem) | `Papers.arxiv-1910.06645.MainTheorem` | Face and diagonal quadratic means (`face_quadraticMeanSq_eq`, `diagonal_quadraticMeanSq_eq`, `sum_sq_norm_diagonal_wedge_eq`, `diagonal_quadraticMeanSq_eq_qdf`), Oller-Marcén's main theorem for $1 \le k \le N - 1$ (`oller_marcen_theorem_sq`, `oller_marcen_theorem`, `oller_marcen_theorem_euclideanSpace`), Fonda's measure-ratio corollary (`fonda_measure_ratio`), and unit-cube witnesses (`unitCube3_k1_witness`, `unitCube3_k2_witness`). |
| Umbrella export | `Papers.arxiv-1910.06645` | Public re-export of `Introduction`, `Preliminaries`, and `MainTheorem`. |
