module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Gennady Arshad Notowidigdo, "A rational trigonometric relationship between the dihedral angles of
   a tetrahedron and its circumradius", arXiv:1905.12174v4, https://arxiv.org/abs/1905.12174 (also
   published in JGG, 24(2), 2020, 207-216). Original paper copyright (c) 2019-2020 the author,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/
public import Papers.arxiv_1905_12174.Circumquadrance
public import Papers.arxiv_1905_12174.EuclideanGram

import Mathlib.Geometry.Euclidean.Volume.Basic

/-!
# Euclidean Specializations, Crelle's Formula, and Cho's Volume Theorem

Euclidean specializations of the general affine rational-trigonometric theorems from
`Papers/arxiv-1905.12174/Circumquadrance.lean` using the Euclidean bridge from
`Papers/arxiv-1905.12174/EuclideanGram.lean`, together with Cho's $4 \times 4$ squared-sine
determinant and the repaired Euclidean volume–circumradius–dihedral-angle formula of
Gennady Arshad Notowidigdo, *A rational trigonometric relationship between the dihedral angles of
a tetrahedron and its circumradius* (`arXiv:1905.12174v4`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-1905.12174»`:

- **Euclidean circumcenter, circumquadrance, and Crelle's formula**:
  `circumcenter_realInnerBilinForm_eq`, `circumquadrance_realInnerBilinForm_eq`,
  `crelle_euclidean_tetrahedron`.
- **Euclidean specializations of the main dihedral spread identities**:
  `euclidean_quadreas_sq_mul_spreadDet4_eq`, `euclidean_dihedralSpread_mul_div_quadrance_mul_eq`.
- **Cho's $4 \times 4$ squared-sine matrix and repaired volume theorem**: `choSpreadMatrix`,
  `choSpreadMatrix_def`, `choSpreadMatrix_apply`, `choSpreadMatrix_diag`,
  `isSymm_choSpreadMatrix`, `neg_det_choSpreadMatrix_eq`, `neg_det_choSpreadMatrix_pos`,
  `cho_volume_eq`, `cho_volume_eq_euclideanSpace`, `cho_volume_orthogonalCornerTetrahedron`.

## Source correspondence

- `\subsection{Circumquadrance of tetrahedron}` (`arXiv:1905.12174v4`, `main.tex` lines 462–540):
  - Identification of the Euclidean $B$-circumcentre and $B$-circumquadrance with `T.circumcenter`
    and `T.circumradius ^ 2`: `circumcenter_realInnerBilinForm_eq`,
    `circumquadrance_realInnerBilinForm_eq`.
  - Euclidean Crelle formula: `crelle_euclidean_tetrahedron`.
- `\section{Main result}` (`arXiv:1905.12174v4`, `main.tex` lines 567–678):
  - Euclidean specializations of the circumquadrance dihedral spread theorem and dihedral spread
    ratio theorem: `euclidean_quadreas_sq_mul_spreadDet4_eq`,
    `euclidean_dihedralSpread_mul_div_quadrance_mul_eq`.
- `\section{Introduction}` (`arXiv:1905.12174v4`, `main.tex` lines 99–128):
  - Cho's $4 \times 4$ squared-sine matrix and positivity of $M = -\det(\sin^2 \theta_{ij})$:
    `choSpreadMatrix`, `neg_det_choSpreadMatrix_eq`, `neg_det_choSpreadMatrix_pos`.
  - Repaired volume–circumradius–dihedral-angle formula and specialization to $\mathbb{R}^3$:
    `cho_volume_eq`, `cho_volume_eq_euclideanSpace`, `cho_volume_orthogonalCornerTetrahedron`.

## Formalization notes

- The repaired Euclidean volume formula `cho_volume_eq` uses the true $3 \times 3$ face-indexed
  Gram matrices `choGramMatrix` (with off-diagonal entries
  `-cos (T.dihedralAngle (l.succAbove a) (l.succAbove b))`) rather than the printed $+ \cos$
  entries in `main.tex` lines 110–116; see `Papers/arxiv-1905.12174/EuclideanGram.lean` for
  explicit counterexamples to both the sign omission and edge-indexed dihedral-angle readings.
-/

@[expose] public section

namespace Papers.arxiv_1905_12174

/-! ### 1. Circumcenter, circumquadrance, and Crelle's formula in Euclidean space -/

section EuclideanCircumcenter

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- In a $3$-dimensional Euclidean affine space, the bilinear circumcentre
`Papers.«arxiv-1905.12174».circumcenter` with respect to `realInnerBilinForm V` coincides with
`T.circumcenter`. -/
theorem circumcenter_realInnerBilinForm_eq (hdim : Module.finrank ℝ V = 3)
    (T : Affine.Simplex ℝ P 3) :
    circumcenter two_ne_zero hdim (isSymm_realInnerBilinForm V)
        (nondegenerate_realInnerBilinForm V) T =
      T.circumcenter :=
  circumcenter_eq_of_mem_midplane_of_finrank hdim T fun i j _ ↦
    circumcenter_mem_midplane two_ne_zero hdim (isSymm_realInnerBilinForm V)
      (nondegenerate_realInnerBilinForm V) T i j

/-- In a $3$-dimensional Euclidean affine space, the bilinear circumquadrance
`Papers.«arxiv-1905.12174».circumquadrance` with respect to `realInnerBilinForm V` equals
`T.circumradius ^ 2`. -/
theorem circumquadrance_realInnerBilinForm_eq (hdim : Module.finrank ℝ V = 3)
    (T : Affine.Simplex ℝ P 3) :
    circumquadrance two_ne_zero hdim (isSymm_realInnerBilinForm V)
        (nondegenerate_realInnerBilinForm V) T =
      T.circumradius ^ 2 := by
  rw [circumquadrance_def, circumcenter_realInnerBilinForm_eq hdim T,
    segQuadrance_circumcenter_eq_circumradius_sq]

/-- **Euclidean Crelle formula**: for any tetrahedron `T` in a $3$-dimensional Euclidean affine
space, `576 * T.volume ^ 2 * T.circumradius ^ 2` equals `archimedes` of the three products of
opposite squared edge lengths. -/
theorem crelle_euclidean_tetrahedron (hdim : Module.finrank ℝ V = 3)
    (T : Affine.Simplex ℝ P 3) :
    576 * T.volume ^ 2 * T.circumradius ^ 2 =
      archimedes
        (dist (T.points 0) (T.points 1) ^ 2 * dist (T.points 2) (T.points 3) ^ 2)
        (dist (T.points 0) (T.points 2) ^ 2 * dist (T.points 1) (T.points 3) ^ 2)
        (dist (T.points 0) (T.points 3) ^ 2 * dist (T.points 1) (T.points 2) ^ 2) := by
  have h := crelle_circumquadrance two_ne_zero hdim (isSymm_realInnerBilinForm V)
    (nondegenerate_realInnerBilinForm V) T
  rw [tetQuadrume_realInnerBilinForm, circumquadrance_realInnerBilinForm_eq,
    quadrancePairingArchimedes_def, segQuadrance_realInnerBilinForm,
    segQuadrance_realInnerBilinForm, segQuadrance_realInnerBilinForm,
    segQuadrance_realInnerBilinForm, segQuadrance_realInnerBilinForm,
    segQuadrance_realInnerBilinForm] at h
  linarith

end EuclideanCircumcenter

/-! ### 2. Euclidean specializations of the main dihedral spread theorems -/

section EuclideanMainTheorems

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Specialization of `Papers.«arxiv-1905.12174».quadreas_sq_mul_spreadDet4_eq` to the Euclidean
inner product `realInnerBilinForm V`, where all four face quadreas are automatically nonzero. -/
theorem euclidean_quadreas_sq_mul_spreadDet4_eq (hdim : Module.finrank ℝ V = 3)
    (T : Affine.Simplex ℝ P 3) :
    (faceQuadrea (realInnerBilinForm V) T 0 * faceQuadrea (realInnerBilinForm V) T 1 *
        faceQuadrea (realInnerBilinForm V) T 2 * faceQuadrea (realInnerBilinForm V) T 3) ^ 2 *
        tetSpreadDet4 (realInnerBilinForm V) T =
      1024 * tetQuadrume (realInnerBilinForm V) T ^ 5 *
        circumquadrance two_ne_zero hdim (isSymm_realInnerBilinForm V)
          (nondegenerate_realInnerBilinForm V) T :=
  quadreas_sq_mul_spreadDet4_eq two_ne_zero hdim (isSymm_realInnerBilinForm V)
    (nondegenerate_realInnerBilinForm V) T (faceQuadrea_realInnerBilinForm_ne_zero T)

/-- Specialization of `Papers.«arxiv-1905.12174».dihedralSpread_mul_div_quadrance_mul_eq` to the
Euclidean inner product `realInnerBilinForm V`, where nondegeneracy of `T` guarantees all face
quadreas and edge quadrances are nonzero. -/
theorem euclidean_dihedralSpread_mul_div_quadrance_mul_eq (T : Affine.Simplex ℝ P 3) :
    ((dihedralSpread (realInnerBilinForm V) T 0 1 *
          dihedralSpread (realInnerBilinForm V) T 2 3) /
        (segQuadrance (realInnerBilinForm V) (T.points 0) (T.points 1) *
          segQuadrance (realInnerBilinForm V) (T.points 2) (T.points 3)) =
        richardsonNumber (realInnerBilinForm V) T) ∧
      ((dihedralSpread (realInnerBilinForm V) T 0 2 *
            dihedralSpread (realInnerBilinForm V) T 1 3) /
          (segQuadrance (realInnerBilinForm V) (T.points 0) (T.points 2) *
            segQuadrance (realInnerBilinForm V) (T.points 1) (T.points 3)) =
          richardsonNumber (realInnerBilinForm V) T) ∧
      ((dihedralSpread (realInnerBilinForm V) T 0 3 *
            dihedralSpread (realInnerBilinForm V) T 1 2) /
          (segQuadrance (realInnerBilinForm V) (T.points 0) (T.points 3) *
            segQuadrance (realInnerBilinForm V) (T.points 1) (T.points 2)) =
          richardsonNumber (realInnerBilinForm V) T) :=
  dihedralSpread_mul_div_quadrance_mul_eq (realInnerBilinForm V) T
    (faceQuadrea_realInnerBilinForm_ne_zero T) fun i j hij ↦ by
      rw [segQuadrance_realInnerBilinForm]
      exact pow_ne_zero 2 (dist_ne_zero.mpr (T.independent.injective.ne hij))

end EuclideanMainTheorems

/-! ### 3. Cho's $4 \times 4$ squared-sine matrix and repaired volume theorem -/

section ChoVolume

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Cho's $4 \times 4$ hollow symmetric matrix of squared sines of interior dihedral angles, with
diagonal entries `0` and off-diagonal `(i, j)` entries `Real.sin (T.dihedralAngle i j) ^ 2`. -/
noncomputable def choSpreadMatrix (T : Affine.Simplex ℝ P 3) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else Real.sin (T.dihedralAngle i j) ^ 2

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».choSpreadMatrix`. -/
theorem choSpreadMatrix_def (T : Affine.Simplex ℝ P 3) :
    choSpreadMatrix T =
      Matrix.of fun i j ↦ if i = j then 0 else Real.sin (T.dihedralAngle i j) ^ 2 :=
  rfl

/-- Entrywise evaluation of `Papers.«arxiv-1905.12174».choSpreadMatrix`. -/
@[simp, grind =]
theorem choSpreadMatrix_apply (T : Affine.Simplex ℝ P 3) (i j : Fin 4) :
    choSpreadMatrix T i j = if i = j then 0 else Real.sin (T.dihedralAngle i j) ^ 2 :=
  rfl

/-- Diagonal entries of `Papers.«arxiv-1905.12174».choSpreadMatrix` equal `0`. -/
theorem choSpreadMatrix_diag (T : Affine.Simplex ℝ P 3) (i : Fin 4) :
    choSpreadMatrix T i i = 0 := by
  simp

/-- `Papers.«arxiv-1905.12174».choSpreadMatrix T` is symmetric. -/
theorem isSymm_choSpreadMatrix (T : Affine.Simplex ℝ P 3) :
    (choSpreadMatrix T).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, choSpreadMatrix_apply, choSpreadMatrix_apply]
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := fun hji ↦ h hji.symm
    rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq h),
      ite_eq_right_iff.mpr (fun heq ↦ absurd heq h'), T.dihedralAngle_comm]

/-- The negative determinant `-(choSpreadMatrix T).det` coincides with the bilinear dihedral
spread determinant `tetSpreadDet4 (realInnerBilinForm V) T`. -/
theorem neg_det_choSpreadMatrix_eq (T : Affine.Simplex ℝ P 3) :
    -(choSpreadMatrix T).det = tetSpreadDet4 (realInnerBilinForm V) T := by
  have hmat :
      choSpreadMatrix T =
        spreadMatrix (Real.sin (T.dihedralAngle 0 1) ^ 2)
          (Real.sin (T.dihedralAngle 0 2) ^ 2)
          (Real.sin (T.dihedralAngle 0 3) ^ 2)
          (Real.sin (T.dihedralAngle 1 2) ^ 2)
          (Real.sin (T.dihedralAngle 1 3) ^ 2)
          (Real.sin (T.dihedralAngle 2 3) ^ 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.reduceFinMk, Fin.mk_one, Fin.zero_eta, Fin.isValue,
        choSpreadMatrix_apply, Fin.reduceEq, one_ne_zero, ↓reduceIte, spreadMatrix_apply]
    all_goals exact congrArg (· ^ 2) (congrArg Real.sin (T.dihedralAngle_comm _ _))
  rw [hmat, ← spreadDet4_def, ← tetSpreadDet4_realInnerBilinForm]

/-- For any tetrahedron `T` in a $3$-dimensional Euclidean affine space, the negated determinant
`-(choSpreadMatrix T).det` is strictly positive. -/
theorem neg_det_choSpreadMatrix_pos (hdim : Module.finrank ℝ V = 3)
    (T : Affine.Simplex ℝ P 3) :
    0 < -(choSpreadMatrix T).det := by
  have h := euclidean_quadreas_sq_mul_spreadDet4_eq hdim T
  rw [← neg_det_choSpreadMatrix_eq (V := V) T, circumquadrance_realInnerBilinForm_eq hdim T] at h
  have hA_pos :
      0 < (faceQuadrea (realInnerBilinForm V) T 0 * faceQuadrea (realInnerBilinForm V) T 1 *
        faceQuadrea (realInnerBilinForm V) T 2 * faceQuadrea (realInnerBilinForm V) T 3) ^ 2 := by
    have h0 := faceQuadrea_realInnerBilinForm_pos (V := V) T 0
    have h1 := faceQuadrea_realInnerBilinForm_pos (V := V) T 1
    have h2 := faceQuadrea_realInnerBilinForm_pos (V := V) T 2
    have h3 := faceQuadrea_realInnerBilinForm_pos (V := V) T 3
    positivity
  have hV_pos : 0 < tetQuadrume (realInnerBilinForm V) T :=
    tetQuadrume_realInnerBilinForm_pos T
  have hR_pos : 0 < T.circumradius := T.circumradius_pos
  have hrhs_pos : 0 < 1024 * tetQuadrume (realInnerBilinForm V) T ^ 5 * T.circumradius ^ 2 := by
    positivity
  rw [← h] at hrhs_pos
  exact pos_of_mul_pos_right hrhs_pos hA_pos.le

/-- **Repaired Cho volume-circumradius-dihedral-angle formula**: in any $3$-dimensional Euclidean
affine space, the volume `T.volume` of a tetrahedron `T` satisfies
`T.volume = (32 / 3) * (∏ l, (choGramMatrix T l).det) /
  (-(choSpreadMatrix T).det) ^ (3 / 2 : ℝ) * T.circumradius ^ 3`. -/
theorem cho_volume_eq (hdim : Module.finrank ℝ V = 3) (T : Affine.Simplex ℝ P 3) :
    T.volume =
      (32 / 3 : ℝ) * (∏ l : Fin 4, (choGramMatrix T l).det) /
        (-(choSpreadMatrix T).det) ^ (3 / 2 : ℝ) * T.circumradius ^ 3 := by
  let M : ℝ := -(choSpreadMatrix T).det
  let PF : ℝ := ∏ m : Fin 4, (T.faceOpposite m).volume ^ 2
  have hM_pos : 0 < M := neg_det_choSpreadMatrix_pos hdim T
  have hR_pos : 0 < T.circumradius := T.circumradius_pos
  have hPF_pos : 0 < PF :=
    Finset.prod_pos fun m _ ↦ sq_pos_of_pos (T.faceOpposite m).volume_pos
  have hthm4 := euclidean_quadreas_sq_mul_spreadDet4_eq hdim T
  rw [← neg_det_choSpreadMatrix_eq (V := V) T, circumquadrance_realInnerBilinForm_eq hdim T,
    tetQuadrume_realInnerBilinForm, faceQuadrea_realInnerBilinForm,
    faceQuadrea_realInnerBilinForm, faceQuadrea_realInnerBilinForm,
    faceQuadrea_realInnerBilinForm] at hthm4
  have hPF_eq : PF = (T.faceOpposite 0).volume ^ 2 * (T.faceOpposite 1).volume ^ 2 *
      (T.faceOpposite 2).volume ^ 2 * (T.faceOpposite 3).volume ^ 2 := by
    simp only [PF, Fin.prod_univ_four, Fin.isValue]
  have hM_mul : 2 ^ 30 * (4 * PF ^ 2 * M) =
      2 ^ 30 * (3 ^ 10 * T.volume ^ 10 * T.circumradius ^ 2) := by
    rw [hPF_eq]
    change 2 ^ 30 * (4 * _ ^ 2 * (-(choSpreadMatrix T).det)) = _
    linear_combination hthm4
  have hM_eq : 4 * PF ^ 2 * M = 3 ^ 10 * T.volume ^ 10 * T.circumradius ^ 2 :=
    mul_left_cancel₀ (by norm_num) hM_mul
  have hM_cube : (4 * PF ^ 2 * M) ^ 3 = (3 ^ 10 * T.volume ^ 10 * T.circumradius ^ 2) ^ 3 :=
    congrArg (· ^ 3) hM_eq
  have hM_rpow_sq : (M ^ (3 / 2 : ℝ)) ^ 2 = M ^ 3 := by
    rw [← Real.rpow_natCast (M ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hM_pos.le]
    norm_num
  have hsq : (8 * PF ^ 3 * M ^ (3 / 2 : ℝ)) ^ 2 =
      (3 ^ 15 * T.volume ^ 15 * T.circumradius ^ 3) ^ 2 := by
    calc
      (8 * PF ^ 3 * M ^ (3 / 2 : ℝ)) ^ 2
          = 64 * PF ^ 6 * (M ^ (3 / 2 : ℝ)) ^ 2 := by ring
      _ = 64 * PF ^ 6 * M ^ 3 := by rw [hM_rpow_sq]
      _ = (4 * PF ^ 2 * M) ^ 3 := by ring
      _ = (3 ^ 10 * T.volume ^ 10 * T.circumradius ^ 2) ^ 3 := hM_cube
      _ = (3 ^ 15 * T.volume ^ 15 * T.circumradius ^ 3) ^ 2 := by ring
  have hM32 : 8 * PF ^ 3 * M ^ (3 / 2 : ℝ) = 3 ^ 15 * T.volume ^ 15 * T.circumradius ^ 3 :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  have hgram := prod_det_choGramMatrix_eq hdim T
  change ∏ l : Fin 4, (choGramMatrix T l).det = 81 ^ 4 * T.volume ^ 16 / (4 ^ 4 * PF ^ 3) at hgram
  have hPF_ne : PF ≠ 0 := hPF_pos.ne'
  have hM32_ne : M ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hM_pos (3 / 2 : ℝ)).ne'
  have hprod_mul : 4 ^ 4 * PF ^ 3 * (∏ l : Fin 4, (choGramMatrix T l).det) =
      81 ^ 4 * T.volume ^ 16 := by
    rw [hgram]
    field_simp
  have hkey8 : 8 * PF ^ 3 * (3 * T.volume * M ^ (3 / 2 : ℝ)) =
      8 * PF ^ 3 * (32 * (∏ l : Fin 4, (choGramMatrix T l).det) * T.circumradius ^ 3) := by
    calc
      8 * PF ^ 3 * (3 * T.volume * M ^ (3 / 2 : ℝ))
          = 3 * T.volume * (8 * PF ^ 3 * M ^ (3 / 2 : ℝ)) := by ring
      _ = 3 * T.volume * (3 ^ 15 * T.volume ^ 15 * T.circumradius ^ 3) := by rw [hM32]
      _ = (81 ^ 4 * T.volume ^ 16) * T.circumradius ^ 3 := by ring
      _ = (4 ^ 4 * PF ^ 3 * (∏ l : Fin 4, (choGramMatrix T l).det)) *
            T.circumradius ^ 3 := by rw [hprod_mul]
      _ = 8 * PF ^ 3 * (32 * (∏ l : Fin 4, (choGramMatrix T l).det) *
            T.circumradius ^ 3) := by ring
  have hkey : 3 * T.volume * M ^ (3 / 2 : ℝ) =
      32 * (∏ l : Fin 4, (choGramMatrix T l).det) * T.circumradius ^ 3 :=
    mul_left_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero 3 hPF_ne)) hkey8
  change T.volume = (32 / 3 : ℝ) * (∏ l : Fin 4, (choGramMatrix T l).det) /
    M ^ (3 / 2 : ℝ) * T.circumradius ^ 3
  field_simp [hM32_ne]
  linarith

/-- Specialization of `Papers.«arxiv-1905.12174».cho_volume_eq` to `EuclideanSpace ℝ (Fin 3)`. -/
theorem cho_volume_eq_euclideanSpace (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    T.volume =
      (32 / 3 : ℝ) * (∏ l : Fin 4, (choGramMatrix T l).det) /
        (-(choSpreadMatrix T).det) ^ (3 / 2 : ℝ) * T.circumradius ^ 3 :=
  cho_volume_eq finrank_euclideanSpace_fin T

/-- Verification of `Papers.«arxiv-1905.12174».cho_volume_eq_euclideanSpace` on
`EuclideanGeometry.orthogonalCornerTetrahedron` (a non-disphenoid tetrahedron of volume `1 / 6`),
checking both the general formula and explicit value `1 / 6`. -/
theorem cho_volume_orthogonalCornerTetrahedron :
    EuclideanGeometry.orthogonalCornerTetrahedron.volume = (1 / 6 : ℝ) ∧
      (32 / 3 : ℝ) *
          (∏ l : Fin 4, (choGramMatrix EuclideanGeometry.orthogonalCornerTetrahedron l).det) /
          (-(choSpreadMatrix EuclideanGeometry.orthogonalCornerTetrahedron).det) ^
            (3 / 2 : ℝ) *
          EuclideanGeometry.orthogonalCornerTetrahedron.circumradius ^ 3 =
        (1 / 6 : ℝ) := by
  have hvol : EuclideanGeometry.orthogonalCornerTetrahedron.volume = (1 / 6 : ℝ) := by
    rw [orthogonalCornerTetrahedron_eq_stdEuclideanSimplex,
      Affine.Simplex.stdEuclideanSimplex_three_volume]
  refine ⟨hvol, ?_⟩
  rw [← cho_volume_eq_euclideanSpace EuclideanGeometry.orthogonalCornerTetrahedron, hvol]

end ChoVolume

end Papers.arxiv_1905_12174
