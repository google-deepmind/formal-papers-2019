# Formalization of *A rational trigonometric relationship between the dihedral angles of a tetrahedron and its circumradius* (`arXiv:1905.12174v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below refer to the compiled source `main.tex` (*A rational trigonometric relationship between the dihedral angles of a tetrahedron and its circumradius*, Gennady Arshad Notowidigdo, `arXiv:1905.12174v4`, `LastRevised` 2020-11-26; published in *JGG*, 24(2), 2020, 207–216).

### 1. Theorem 1 (Section 1, `main.tex` lines 99–128): sign and indexing in Cho's $N_l$ matrices

- **Source statement**: Theorem 1 (citing Cho, 2000) defines $\theta_{ij}$ as "the interior dihedral angle between $A_i$ and $A_j$" and writes
  $$N_l = \det \begin{pmatrix} 1 & \cos \theta_{ij} & \cos \theta_{ik} \\ \cos \theta_{ji} & 1 & \cos \theta_{jk} \\ \cos \theta_{ki} & \cos \theta_{kj} & 1 \end{pmatrix}, \qquad V = \frac{32}{3} \frac{N_0 N_1 N_2 N_3}{M^{3/2}} R^3.$$
- **Discrepancies**:
  1. **Sign of off-diagonal entries**: For interior dihedral angles $\theta_{ab}$, the unit outward facet normals $\nu_a, \nu_b$ satisfy $\langle \nu_a, \nu_b \rangle = -\cos \theta_{ab}$, so the $3 \times 3$ Gram determinant of the three facet normals at vertex $A_l$ requires off-diagonal entries $-\cos \theta_{ab}$ (or equivalently exterior dihedral angles $\pi - \theta_{ab}$), rather than $+\cos \theta_{ab}$.
  2. **Vertex-pair vs. face-pair indexing**: In $N_l$ ($l \notin \{i, j, k\}$), the entries must use the dihedral angles between the three faces opposite $A_i, A_j, A_k$ (which lie along edges $\overline{A_l A_k}, \overline{A_l A_j}, \overline{A_l A_i}$), rather than the dihedral angles along the opposite-face edges $\overline{A_i A_j}, \overline{A_i A_k}, \overline{A_j A_k}$ (the edge-indexed convention used later for $E_{ij}$ in Section 2.1).
- **Lean counterexamples** (`Papers/arxiv-1905.12174/EuclideanGram.lean`):
  - `Papers.arxiv_1905_12174.erratum_thm1_regularTetrahedron_counterexample`: on `EuclideanGeometry.regularTetrahedron` (where all six interior dihedral angles equal $\arccos(1/3)$, independent of edge vs. face indexing), the printed $+\cos$ matrix `Papers.arxiv_1905_12174.printedChoMatrix` gives $\prod_{l=0}^3 \det N_l^{\mathrm{printed}} = (20/27)^4$ and $(625/256) V \ne V$, whereas `-cos` gives $(16/27)^4$ and exact equality `V` (`Papers.arxiv_1905_12174.regularTetrahedron_cho_volume_eq`).
  - `Papers.arxiv_1905_12174.erratum_thm1_edge_index_counterexample`: on `EuclideanGeometry.orthogonalCornerTetrahedron`, using edge-indexed angles even with `-cos` (`Papers.arxiv_1905_12174.edgeIndexedChoMatrix`) yields $\det = -2/(3\sqrt{3}) < 0$ at $l = 0$, whereas the face-indexed Cho Gram matrix `Papers.arxiv_1905_12174.choGramMatrix` always has positive determinant (`Papers.arxiv_1905_12174.det_choGramMatrix_pos`).
- **Amended statement** (`Papers/arxiv-1905.12174/EuclideanCho.lean`):
  - `Papers.arxiv_1905_12174.cho_volume_eq` (and `Papers.arxiv_1905_12174.cho_volume_eq_euclideanSpace`), using `Papers.arxiv_1905_12174.choGramMatrix` with off-diagonal entries $-\cos(T.\mathrm{dihedralAngle}\ (l.\mathrm{succAbove}\ a)\ (l.\mathrm{succAbove}\ b))$, proved directly from the paper's rational-trigonometric Theorem 4 (`Papers.arxiv_1905_12174.quadreas_sq_mul_spreadDet4_eq`).

### 2. Section 2.1 (`main.tex` lines 284–286): symmetry of Euler's four-point function

- **Source statement**: Lines 284–286 state
  $$E(q_1, q_2, q_3, p_1, p_2, p_3) = E(p_1, p_2, p_3, q_1, q_2, q_3).$$
- **Note**: Exchanging $(q_1, q_2, q_3)$ with $(p_1, p_2, p_3)$ changes $E$ by $2(p_1 - q_1)(p_2 - q_2)(p_3 - q_3)$ (`Papers.arxiv_1905_12174.eulerFourPoint_swap_sub_eq`).
- **Lean counterexample** (`Papers/arxiv-1905.12174/Defs.lean`):
  - `Papers.arxiv_1905_12174.eulerFourPoint_swap_counterexample`: over $\mathbb{Q}$, $E(2, 2, 2, 1, 1, 1) = 8 \ne 10 = E(1, 1, 1, 2, 2, 2)$.
- **Amended statements** (`Papers/arxiv-1905.12174/Defs.lean`):
  - What holds is simultaneous exchange of any *two* opposite-edge pairs (`Papers.arxiv_1905_12174.eulerFourPoint_swap_snd_thd`, `Papers.arxiv_1905_12174.eulerFourPoint_swap_fst_thd`, `Papers.arxiv_1905_12174.eulerFourPoint_swap_fst_snd`), which together with simultaneous 3-cycle permutation invariance (`Papers.arxiv_1905_12174.eulerFourPoint_perm`) proves full $S_4$ vertex-reindexing invariance of the quadrume (`Papers.arxiv_1905_12174.tetQuadrume_reindex`).

### 3. Section 2.3 (`main.tex` lines 523–526): Standard $B$-circumquadrance formula

- **Source statement**: Lines 523–526 display
  $$R = Q_B(\overrightarrow{X_0 C}) = \frac{A(a_1 b_1, a_2 b_2, a_3 b_3) + a_1 a_2 a_3 (D - 4(b_1 + b_2 + b_3))}{4\Delta}.$$
- **Note**: The factor $D - 4(b_1 + b_2 + b_3)$ uses the quadratic invariant $D = \alpha_1 + \alpha_2 + \alpha_3 + 2(\beta_1 + \beta_2 + \beta_3)$ instead of the linear factor $a_1 + a_2 + a_3 - 2 b_1 - 2 b_2 - 2 b_3$ (the paper itself uses the corrected linear factor on line 548 inside the proof of Crelle's circumquadrance formula).
- **Lean counterexample** (`Papers/arxiv-1905.12174/StandardTetrahedron.lean`):
  - `Papers.arxiv_1905_12174.stdCircumquadrance_line524_counterexample`: for the positive-definite diagonal bilinear form $(a_1, a_2, a_3, b_1, b_2, b_3) = (2, 1, 1, 0, 0, 0)$ over $\mathbb{Q}$, the line 524 expression evaluates to $5/4 \ne 1 = R$.
- **Amended statement** (`Papers/arxiv-1905.12174/StandardTetrahedron.lean`):
  - `Papers.arxiv_1905_12174.stdCircumquadrance_eq` (matching line 548) and `Papers.arxiv_1905_12174.stdCircumquadrance_eq_archimedes`.

### 4. Section 3 (`main.tex` lines 688–715): inference in the proof of the Dihedral spread ratio theorem

- **Source proof step**: Lines 702–715 deduce
  $$\frac{E_{01} E_{23}}{Q_{01} Q_{23}} = \frac{E_{02} E_{13}}{Q_{02} Q_{13}} = \frac{E_{03} E_{12}}{Q_{03} Q_{12}} = K$$
  "by comparison" from the scalar equality $A(E_{01} E_{23}, E_{02} E_{13}, E_{03} E_{12}) = A(K Q_{01} Q_{23}, K Q_{02} Q_{13}, K Q_{03} Q_{12})$.
- **Note**: Because Archimedes's function $A$ is quadratic and symmetric, $A(x_1, x_2, x_3) = A(y_1, y_2, y_3)$ does not imply $(x_1, x_2, x_3) = (y_1, y_2, y_3)$ even up to permutation. The conclusion itself holds directly by expanding the definition of $E_{ij}$ (under the paper's zero-denominator convention).
- **Lean counterexample** (`Papers/arxiv-1905.12174/Circumquadrance.lean`):
  - `Papers.arxiv_1905_12174.erratum_thm6_archimedes_not_injective`: over $\mathbb{Q}$, `archimedes 1 1 0 = archimedes 1 1 4` (both equal `0`) while `0 ≠ 4`.
- **Direct proof** (`Papers/arxiv-1905.12174/Circumquadrance.lean`):
  - `Papers.arxiv_1905_12174.dihedralSpread_mul_div_quadrance_mul_eq` and `Papers.arxiv_1905_12174.tetSpreadDet4_eq_richardsonNumber_sq_mul`.

### Standing Conventions & Characteristic Generality

- **Zero-denominator convention**: Following the paper's explicit adoption of the *Zero denominator convention* (`main.tex` lines 142–143), results dividing by face quadreas $\mathcal{A}_{ijk}$ (`tetSpreadDet4` theorems) or edge quadrances $Q_{ij}$ (`dihedralSpread_mul_div_quadrance_mul_eq`) include those nonzero hypotheses explicitly.
- **Characteristic generality**: Sections 2–3 assume only `(2 : F) ≠ 0` (`char F ≠ 2`), generalizing the paper's characteristic $\ne 2, 3$ assumption to characteristic $3$ for Theorems 2–5 (`Papers.arxiv_1905_12174.witness_zmod3_joint_hypotheses`); over $\mathbb{F}_3$, no nondegenerate bilinear form on $\mathbb{F}_3^3$ simultaneously makes all four face quadreas and all six edge quadrances nonzero.

## Source & Attribution

- **Title**: *A rational trigonometric relationship between the dihedral angles of a tetrahedron and its circumradius*
- **Author(s)**: Gennady Arshad Notowidigdo (School of Mathematics and Statistics, UNSW Sydney)
- **Copyright**: Copyright © 2019–2020 Gennady Arshad Notowidigdo, retained under the Creative Commons Attribution 4.0 International license (no separate verbatim copyright line appears in `main.tex`).
- **Source**: https://arxiv.org/abs/1905.12174 (`arXiv:1905.12174v4`, submitted 2019-05-28, updated 2021-01-27, `main.tex` `LastRevised` 2020-11-26; published in *Journal for Geometry and Graphics*, 24(2), 2020, pp. 207–216).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (full legal text: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided without warranties of any kind (see Section 5 of CC BY 4.0 at https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: `Papers/arxiv-1905.12174.lean`, the modules under `Papers/arxiv-1905.12174/`, and `Papers/arxiv-1905.12174/README.md` constitute an AI-generated Lean 4 formalization adapted from the source paper by translating and proving its definitions, theorems, and corollaries in Lean 4 (`v4.36.0`), making nonzero-denominator and nondegeneracy hypotheses explicit under the paper's zero-denominator convention and documenting source discrepancies in `## Formalization Notes`. No endorsement by or affiliation with the original author is implied.

## Scope

This formalization covers all definitions, theorems, and corollaries of `main.tex` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s:

- All objects are modeled directly on canonical `Mathlib` and `PaperLib` types (`LinearMap.BilinForm`, `Affine.Simplex F P 3`, `AffineSubspace`, `AffineEquiv`, `EuclideanSpace ℝ (Fin 3)`, `Affine.Simplex.circumcenter`, `Affine.Simplex.circumradius`, and `Affine.Simplex.dihedralAngle`) in `namespace Papers.arxiv_1905_12174`.
- **Characteristic generality**: Sections 2–3 of the paper state characteristic $\ne 2, 3$ as a standing hypothesis; the formalization shows that `(2 : F) ≠ 0` suffices for Theorems 2–6 and Corollary 5 (with explicit `ZMod 3` and `ZMod 5` non-vacuity witnesses alongside `ℚ` and `ℝ` Euclidean/Lorentzian witnesses). Over $\mathbb{F}_3$, Theorems 2–5 remain inhabited while the joint hypothesis requiring both all face quadreas and all edge quadrances to be simultaneously nonzero (Theorem 6) is empty.
- **Explicit zero-denominator hypotheses**: Following the paper's stated *Zero denominator convention* (Wildberger 2005, p. 28), theorems involving division by face quadreas $\mathcal{A}_{ijk}$ (`quadreas_sq_mul_spreadDet4_eq`, `quadreas_sq_mul_spreadDet4_eq_mul_archimedes`) or edge quadrances $Q_{ij}$ (`dihedralSpread_mul_div_quadrance_mul_eq`) state those nonzero conditions explicitly.
- **Amended Theorem 1**: Cho's Euclidean volume theorem (Introduction, Theorem 1) is proved directly from the paper's rational-trigonometric Theorem 4 using the corrected face-indexed Gram matrix `Papers.arxiv_1905_12174.choGramMatrix` (off-diagonal `-cos`), paired with explicit counterexamples for the printed `+cos` and edge-indexed forms in `## Formalization Notes`.

## Module Structure & Source Correspondence

| Source location (`main.tex`) | Mathematical content | Lean module & key declarations |
|:--- |:--- |:--- |
| Sec. 2 (`177–438`) | Bilinear $Q_B$, $A(a,b,c)$, $\mathcal{A}_{ijk}$, $E(q,p)$, $\mathcal{V}_B$, $E_{ij}$, $B$-midplanes, affine invariance | `Defs.lean`: `archimedes`, `eulerFourPoint`, `spreadDet4`, `quadrance`, `segQuadrance`, `quadrea`, `faceQuadrea`, `tetQuadrume`, `dihedralSpread`, `tetSpreadDet4`, `quadrancePairingArchimedes`, `richardsonNumber`, `perpPlane`, `midplane`, `tetQuadrume_reindex`, `*_map` |
| Sec. 2.2 (`309–438`) & 2.3/3 on $X_0\dots X_3$ | Standard tetrahedron $\overline{X_0X_1X_2X_3}$, affine equivalence reduction, matrix $B$, $\Delta, \alpha_i, \beta_i, D, r_i$, standard-coordinate proofs | `StandardTetrahedron.lean`: `stdTetrahedron`, `stdTetrahedronEquiv`, `stdBilinForm`, `stdDelta`, `stdCircumcenter`, `stdCircumquadrance`, `existsUnique_mem_midplane_stdTetrahedron`, `std_crelle_circumquadrance`, `std_quadreas_sq_mul_spreadDet4_eq`, `std_dihedralSpread_mul_div_quadrance_mul_eq` |
| Sec. 2.3 (`440–560`, Thms. 2–3) & Sec. 3 (`562–736`, Thm. 4, Cor. 5, Thm. 6, $K$) | General Tetrahedron $B$-circumcentre theorem, Crelle's formula, Circumquadrance dihedral spread theorem, $N$-form, Dihedral spread ratio theorem, Richardson number, non-vacuity witnesses (`ℝ` Lorentzian, `ℚ`, `ZMod 5`, `ZMod 3`) | `Circumquadrance.lean`: `existsUnique_mem_midplane`, `circumcenter`, `circumquadrance`, `crelle_circumquadrance`, `quadreas_sq_mul_spreadDet4_eq`, `quadreas_sq_mul_spreadDet4_eq_mul_archimedes`, `dihedralSpread_mul_div_quadrance_mul_eq`, `tetSpreadDet4_eq_richardsonNumber_sq_mul`, `circumquadrance_eq_tetSpreadDet4_div`, `witness_*_joint_hypotheses` |
| Sec. 1 (`99–128`) & Euclidean bridge | `realInnerBilinForm` bridge to `dist`, `volume`, `dihedralAngle`; Cho's $3\times 3$ Gram determinant; Theorem 1 counterexamples | `EuclideanGram.lean`: `realInnerBilinForm`, `faceQuadrea_realInnerBilinForm`, `tetQuadrume_realInnerBilinForm`, `dihedralSpread_realInnerBilinForm`, `choGramMatrix`, `det_choGramMatrix_eq`, `erratum_thm1_regularTetrahedron_counterexample`, `erratum_thm1_edge_index_counterexample` |
| Sec. 1 (`99–128`, Thm. 1) & Euclidean specializations | Euclidean `circumcenter`/`circumradius` identification, Euclidean Crelle/Thm. 4/Thm. 6, repaired Cho theorem | `EuclideanCho.lean`: `circumcenter_realInnerBilinForm_eq`, `circumquadrance_realInnerBilinForm_eq`, `crelle_euclidean_tetrahedron`, `choSpreadMatrix`, `cho_volume_eq`, `cho_volume_eq_euclideanSpace`, `cho_volume_orthogonalCornerTetrahedron` |

## Verification

- Umbrella build: `lake build`
- Linter: `lake exe runLinter --no-build`
- Axiom audit: `lake exe axioms --module 'Papers.arxiv_1905_12174'` (uses only `propext`, `Classical.choice`, `Quot.sound`)
- See `## Formalization Notes` for source discrepancy details and compiling Lean counterexamples.
