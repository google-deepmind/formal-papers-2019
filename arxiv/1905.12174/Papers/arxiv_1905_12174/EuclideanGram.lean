module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Gennady Arshad Notowidigdo, "A rational trigonometric relationship between the dihedral angles of
   a tetrahedron and its circumradius", arXiv:1905.12174v4, https://arxiv.org/abs/1905.12174 (also
   published in JGG, 24(2), 2020, 207-216). Original paper copyright (c) 2019-2020 the author,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/
public import PaperLib.Geometry.Euclidean.Tetrahedron
public import Papers.arxiv_1905_12174.Defs

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Geometry.Euclidean.Volume.Basic

/-!
# Euclidean Inner-Product Bridge, Cho's Gram Matrix, and Theorem 1 Formalization Notes

Bridge between the bilinear rational-trigonometric invariants of
`Papers/arxiv-1905.12174/Defs.lean` and classical Euclidean tetrahedral geometry over the real
inner product, together with Cho's $3 \times 3$ dihedral-angle Gram determinant and explicit
counterexamples documenting the two discrepancies in the printed introduction theorem of
Gennady Arshad Notowidigdo, *A rational trigonometric relationship between the dihedral angles of
a tetrahedron and its circumradius* (`arXiv:1905.12174v4`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-1905.12174»`:

- **Euclidean bilinear form**: `realInnerBilinForm`, `isSymm_realInnerBilinForm`,
  `nondegenerate_realInnerBilinForm`.
- **Euclidean simplex bridge**: `quadrance_realInnerBilinForm`, `segQuadrance_realInnerBilinForm`,
  `faceQuadrea_realInnerBilinForm`, `tetQuadrume_realInnerBilinForm`,
  `dihedralSpread_realInnerBilinForm`, `tetSpreadDet4_realInnerBilinForm`,
  `midplane_realInnerBilinForm_eq_perpBisector`, `circumcenter_eq_of_mem_midplane`,
  `segQuadrance_circumcenter_eq_circumradius_sq`.
- **Cho's $3 \times 3$ Gram determinant**: `choGramMatrix`, `printedChoMatrix`,
  `edgeIndexedChoMatrix`, `det_choGramMatrix_eq`.
- **Counterexamples**: `erratum_thm1_regularTetrahedron_counterexample`,
  `erratum_thm1_edge_index_counterexample`.

## Source correspondence

- `\section{Introduction}` (`arXiv:1905.12174v4`, `main.tex` lines 99–128):
  - Euclidean volume–circumradius–dihedral-angle formula attributed to Cho (`\cite{Cho}`):
    `choGramMatrix`, `det_choGramMatrix_eq`, `tetSpreadDet4_realInnerBilinForm`.
- `\section{Preliminaries}` & `\subsection{Circumquadrance of tetrahedron}` (`arXiv:1905.12174v4`):
  - Specialization of $Q_B$, $Q_{ij}$, $\mathcal{A}_{ijk}$, $\mathcal{V}_B$, $E_{ij}$, and the
    $B$-midplanes / $B$-circumcentre / $B$-circumquadrance to the Euclidean inner product
    `realInnerBilinForm V`: `quadrance_realInnerBilinForm`, `segQuadrance_realInnerBilinForm`,
    `faceQuadrea_realInnerBilinForm`, `tetQuadrume_realInnerBilinForm`,
    `dihedralSpread_realInnerBilinForm`, `circumcenter_eq_of_mem_midplane`,
    `segQuadrance_circumcenter_eq_circumradius_sq`.

## Formalization notes

- **Statement discrepancies in `\section{Introduction}` (`main.tex` lines 99–128)**:
  1. The printed $3 \times 3$ matrix $N_l$ (`printedChoMatrix`) omits the minus sign on the
     off-diagonal entries $\cos \theta_{ij}$; the true Gram matrix of the three inward/outward unit
     facet normals opposite $i \ne l$ has off-diagonal entries $-\cos \theta_{ij}$
     (`choGramMatrix`). On `EuclideanGeometry.regularTetrahedron`, the printed matrices give
     $\prod_{l=0}^3 \det(N_l^{\mathrm{printed}}) = (20/27)^4$ instead of $(16/27)^4$, yielding
     $(625/256) V \ne V$ (`erratum_thm1_regularTetrahedron_counterexample`).
  2. The phrasing "interior dihedral angle between $A_i$ and $A_j$" is ambiguous between the
     dihedral angle between the faces opposite vertices $A_i$ and $A_j$ (`T.dihedralAngle i j`)
     and the dihedral angle along the edge $\overline{A_i A_j}$ (`edgeIndexedChoMatrix`). Using
     edge-indexed dihedral angles with $-\cos$ on `EuclideanGeometry.orthogonalCornerTetrahedron`
     at $l = 0$ yields a negative determinant $-2/(3\sqrt{3}) < 0$
     (`erratum_thm1_edge_index_counterexample`), whereas the face-indexed Cho Gram matrix always
     has strictly positive determinant (`det_choGramMatrix_pos`).
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_1905_12174

/-! ### 1. Euclidean inner-product bilinear form -/

section RealInnerBilinForm

/-- The real inner product on `V` bundled as a `LinearMap.BilinForm ℝ V`. -/
noncomputable def realInnerBilinForm (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] : LinearMap.BilinForm ℝ V :=
  innerₗ V

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».realInnerBilinForm`. -/
theorem realInnerBilinForm_def (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    realInnerBilinForm V = innerₗ V :=
  rfl

/-- Evaluation formula for `Papers.«arxiv-1905.12174».realInnerBilinForm`. -/
@[simp, grind =]
theorem realInnerBilinForm_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u v : V) : realInnerBilinForm V u v = ⟪u, v⟫ :=
  rfl

/-- The Euclidean inner product bilinear form is symmetric. -/
theorem isSymm_realInnerBilinForm (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    (realInnerBilinForm V).IsSymm :=
  ⟨fun u v ↦ by simp [real_inner_comm]⟩

/-- The Euclidean inner product bilinear form is nondegenerate on any real inner product space. -/
theorem nondegenerate_realInnerBilinForm (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] : (realInnerBilinForm V).Nondegenerate :=
  ⟨fun x hx ↦ inner_self_eq_zero.mp (hx x), fun y hy ↦ inner_self_eq_zero.mp (hy y)⟩

end RealInnerBilinForm

/-! ### 2. Euclidean bridge for bilinear simplex invariants and midplanes -/

section EuclideanBridge

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Vector quadrance with respect to `realInnerBilinForm V` equals squared norm `‖v‖ ^ 2`. -/
theorem quadrance_realInnerBilinForm (v : V) :
    quadrance (realInnerBilinForm V) v = ‖v‖ ^ 2 := by
  rw [quadrance_apply, realInnerBilinForm_apply, real_inner_self_eq_norm_sq]

variable [MetricSpace P] [NormedAddTorsor V P]

/-- Segment quadrance with respect to `realInnerBilinForm V` equals squared distance. -/
theorem segQuadrance_realInnerBilinForm (A C : P) :
    segQuadrance (realInnerBilinForm V) A C = dist A C ^ 2 := by
  rw [segQuadrance_def, quadrance_realInnerBilinForm, ← dist_eq_norm_vsub V C A, dist_comm]

/-- Triangle quadrea with respect to `realInnerBilinForm V` equals `16 * t.volume ^ 2`. -/
theorem quadrea_realInnerBilinForm_triangle (t : Affine.Simplex ℝ P 2) :
    quadrea (realInnerBilinForm V) (t.points 0) (t.points 1) (t.points 2) = 16 * t.volume ^ 2 := by
  let u : V := t.points 1 -ᵥ t.points 0
  let v : V := t.points 2 -ᵥ t.points 0
  have hu : segQuadrance (realInnerBilinForm V) (t.points 0) (t.points 1) = ‖u‖ ^ 2 := by
    rw [segQuadrance_def, quadrance_realInnerBilinForm]
  have hv : segQuadrance (realInnerBilinForm V) (t.points 0) (t.points 2) = ‖v‖ ^ 2 := by
    rw [segQuadrance_def, quadrance_realInnerBilinForm]
  have huv : segQuadrance (realInnerBilinForm V) (t.points 1) (t.points 2) =
      ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * ⟪u, v⟫ := by
    have hsub : t.points 2 -ᵥ t.points 1 = v - u := by simp [u, v]
    rw [segQuadrance_def, quadrance_realInnerBilinForm, hsub, norm_sub_sq_real, real_inner_comm]
    ring
  have hgram :
      (Matrix.gram ℝ (fun i : Fin 2 ↦ t.points i.succ -ᵥ t.points 0)).det =
        ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.gram_apply, show (0 : Fin 2).succ = 1 from rfl,
      show (1 : Fin 2).succ = 2 from rfl, real_inner_self_eq_norm_sq]
    change ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ * ⟪v, u⟫ = _
    rw [real_inner_comm v u]
    ring
  have hvol := t.det_gram_eq_factorial_mul_volume_sq
  rw [hgram] at hvol
  norm_num [Nat.factorial] at hvol
  rw [quadrea_def, archimedes_apply, hu, hv, huv]
  calc
    (‖u‖ ^ 2 + ‖v‖ ^ 2 + (‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * ⟪u, v⟫)) ^ 2 -
        2 * ((‖u‖ ^ 2) ^ 2 + (‖v‖ ^ 2) ^ 2 + (‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * ⟪u, v⟫) ^ 2)
      = 4 * (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) := by ring
    _ = 4 * (2 * t.volume) ^ 2 := by rw [hvol]
    _ = 16 * t.volume ^ 2 := by ring

/-- Face quadrea of a tetrahedron `T` opposite vertex `m` with respect to `realInnerBilinForm V`
equals `16 * (T.faceOpposite m).volume ^ 2`. -/
theorem faceQuadrea_realInnerBilinForm (T : Affine.Simplex ℝ P 3) (m : Fin 4) :
    faceQuadrea (realInnerBilinForm V) T m = 16 * (T.faceOpposite m).volume ^ 2 := by
  have hp0 : T.points (m.succAbove 0) = (T.faceOpposite m).points 0 := by
    simp [Affine.Simplex.faceOpposite_point_eq_point_succAbove]
  have hp1 : T.points (m.succAbove 1) = (T.faceOpposite m).points 1 := by
    simp [Affine.Simplex.faceOpposite_point_eq_point_succAbove]
  have hp2 : T.points (m.succAbove 2) = (T.faceOpposite m).points 2 := by
    simp [Affine.Simplex.faceOpposite_point_eq_point_succAbove]
  rw [faceQuadrea_def, hp0, hp1, hp2]
  exact quadrea_realInnerBilinForm_triangle (T.faceOpposite m)

/-- Every face quadrea of a nondegenerate Euclidean tetrahedron is strictly positive. -/
theorem faceQuadrea_realInnerBilinForm_pos (T : Affine.Simplex ℝ P 3) (m : Fin 4) :
    0 < faceQuadrea (realInnerBilinForm V) T m := by
  rw [faceQuadrea_realInnerBilinForm]
  exact mul_pos (by norm_num) (sq_pos_of_pos (T.faceOpposite m).volume_pos)

/-- Every face quadrea of a nondegenerate Euclidean tetrahedron is nonzero. -/
theorem faceQuadrea_realInnerBilinForm_ne_zero (T : Affine.Simplex ℝ P 3) (m : Fin 4) :
    faceQuadrea (realInnerBilinForm V) T m ≠ 0 :=
  (faceQuadrea_realInnerBilinForm_pos T m).ne'

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

private lemma eulerFourPointMatrix_realInnerBilinForm (T : Affine.Simplex ℝ P 3) :
    eulerFourPointMatrix
        (segQuadrance (realInnerBilinForm V) (T.points 2) (T.points 3))
        (segQuadrance (realInnerBilinForm V) (T.points 1) (T.points 3))
        (segQuadrance (realInnerBilinForm V) (T.points 1) (T.points 2))
        (segQuadrance (realInnerBilinForm V) (T.points 0) (T.points 1))
        (segQuadrance (realInnerBilinForm V) (T.points 0) (T.points 2))
        (segQuadrance (realInnerBilinForm V) (T.points 0) (T.points 3)) =
      (2 : ℝ) • Matrix.gram ℝ (fun a : Fin 3 ↦ T.points a.succ -ᵥ T.points 0) := by
  let v : Fin 3 → V := fun a ↦ T.points a.succ -ᵥ T.points 0
  have hv0 : v 0 = T.points 1 -ᵥ T.points 0 := rfl
  have hv1 : v 1 = T.points 2 -ᵥ T.points 0 := rfl
  have hv2 : v 2 = T.points 3 -ᵥ T.points 0 := rfl
  have h01 : segQuadrance (realInnerBilinForm V) (T.points 0) (T.points 1) = ‖v 0‖ ^ 2 := by
    rw [segQuadrance_def, quadrance_realInnerBilinForm, hv0]
  have h02 : segQuadrance (realInnerBilinForm V) (T.points 0) (T.points 2) = ‖v 1‖ ^ 2 := by
    rw [segQuadrance_def, quadrance_realInnerBilinForm, hv1]
  have h03 : segQuadrance (realInnerBilinForm V) (T.points 0) (T.points 3) = ‖v 2‖ ^ 2 := by
    rw [segQuadrance_def, quadrance_realInnerBilinForm, hv2]
  have hij : ∀ a b : Fin 3,
      segQuadrance (realInnerBilinForm V) (T.points a.succ) (T.points b.succ) =
        ‖v a‖ ^ 2 + ‖v b‖ ^ 2 - 2 * ⟪v a, v b⟫ := fun a b ↦ by
    have hsub : T.points b.succ -ᵥ T.points a.succ = v b - v a := by simp [v]
    rw [segQuadrance_def, quadrance_realInnerBilinForm, hsub, norm_sub_sq_real, real_inner_comm]
    ring
  have h12 : segQuadrance (realInnerBilinForm V) (T.points 1) (T.points 2) =
      ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 - 2 * ⟪v 0, v 1⟫ := hij 0 1
  have h13 : segQuadrance (realInnerBilinForm V) (T.points 1) (T.points 3) =
      ‖v 0‖ ^ 2 + ‖v 2‖ ^ 2 - 2 * ⟪v 0, v 2⟫ := hij 0 2
  have h23 : segQuadrance (realInnerBilinForm V) (T.points 2) (T.points 3) =
      ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2 - 2 * ⟪v 1, v 2⟫ := hij 1 2
  ext i j
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    simp only [eulerFourPointMatrix_apply, Matrix.smul_apply, Matrix.gram_apply, smul_eq_mul] <;>
    norm_num
  · rw [h01, hv0]
  · rw [h01, h02, h12, hv0, hv1]; ring
  · rw [h01, h03, h13, hv0, hv2]; ring
  · rw [h01, h02, h12, real_inner_comm (v 1) (v 0), hv0, hv1]; ring
  · rw [h02, hv1]
  · rw [h02, h03, h23, hv1, hv2]; ring
  · rw [h01, h03, h13, real_inner_comm (v 2) (v 0), hv0, hv2]; ring
  · rw [h02, h03, h23, real_inner_comm (v 2) (v 1), hv1, hv2]; ring
  · rw [h03, hv2]

/-- Tetrahedral quadrume of `T` with respect to `realInnerBilinForm V` equals
`144 * T.volume ^ 2`. -/
theorem tetQuadrume_realInnerBilinForm (T : Affine.Simplex ℝ P 3) :
    tetQuadrume (realInnerBilinForm V) T = 144 * T.volume ^ 2 := by
  rw [tetQuadrume_def, eulerFourPoint_def, eulerFourPointMatrix_realInnerBilinForm, Matrix.det_smul,
    Fintype.card_fin, T.det_gram_eq_factorial_mul_volume_sq]
  norm_num [Nat.factorial]
  ring

/-- The quadrume of a nondegenerate Euclidean tetrahedron is strictly positive. -/
theorem tetQuadrume_realInnerBilinForm_pos (T : Affine.Simplex ℝ P 3) :
    0 < tetQuadrume (realInnerBilinForm V) T := by
  rw [tetQuadrume_realInnerBilinForm]
  exact mul_pos (by norm_num) (sq_pos_of_pos T.volume_pos)

/-- The quadrume of a nondegenerate Euclidean tetrahedron is nonzero. -/
theorem tetQuadrume_realInnerBilinForm_ne_zero (T : Affine.Simplex ℝ P 3) :
    tetQuadrume (realInnerBilinForm V) T ≠ 0 :=
  (tetQuadrume_realInnerBilinForm_pos T).ne'

/-- For pairwise distinct vertices `i, j, k, l`, the dihedral spread along edge `i-j` with
respect to `realInnerBilinForm V` equals `sin (T.dihedralAngle k l) ^ 2`. -/
theorem dihedralSpread_realInnerBilinForm (T : Affine.Simplex ℝ P 3) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    dihedralSpread (realInnerBilinForm V) T i j = Real.sin (T.dihedralAngle k l) ^ 2 := by
  rw [dihedralSpread_eq _ _ hij hik hil hjk hjl hkl, segQuadrance_realInnerBilinForm,
    tetQuadrume_realInnerBilinForm, faceQuadrea_realInnerBilinForm, faceQuadrea_realInnerBilinForm,
    T.tetrahedron_volume_eq_mul_sin_dihedralAngle hij hik hil hjk hjl hkl]
  have hd : dist (T.points i) (T.points j) ≠ 0 :=
    dist_ne_zero.mpr (T.independent.injective.ne hij)
  have hfk : (T.faceOpposite k).volume ≠ 0 := (T.faceOpposite k).volume_pos.ne'
  have hfl : (T.faceOpposite l).volume ≠ 0 := (T.faceOpposite l).volume_pos.ne'
  field_simp
  ring

/-- The $4 \times 4$ dihedral spread determinant `tetSpreadDet4 (realInnerBilinForm V) T` equals
`spreadDet4` of the squared sines of the interior dihedral angles `T.dihedralAngle i j`. -/
theorem tetSpreadDet4_realInnerBilinForm (T : Affine.Simplex ℝ P 3) :
    tetSpreadDet4 (realInnerBilinForm V) T =
      spreadDet4 (Real.sin (T.dihedralAngle 0 1) ^ 2) (Real.sin (T.dihedralAngle 0 2) ^ 2)
        (Real.sin (T.dihedralAngle 0 3) ^ 2) (Real.sin (T.dihedralAngle 1 2) ^ 2)
        (Real.sin (T.dihedralAngle 1 3) ^ 2) (Real.sin (T.dihedralAngle 2 3) ^ 2) := by
  rw [tetSpreadDet4_def, spreadDet4_eq_archimedes, spreadDet4_eq_archimedes]
  rw [dihedralSpread_realInnerBilinForm T (i := 0) (j := 1) (k := 2) (l := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    dihedralSpread_realInnerBilinForm T (i := 2) (j := 3) (k := 0) (l := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    dihedralSpread_realInnerBilinForm T (i := 0) (j := 2) (k := 1) (l := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    dihedralSpread_realInnerBilinForm T (i := 1) (j := 3) (k := 0) (l := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    dihedralSpread_realInnerBilinForm T (i := 0) (j := 3) (k := 1) (l := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    dihedralSpread_realInnerBilinForm T (i := 1) (j := 2) (k := 0) (l := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  rw [mul_comm (Real.sin (T.dihedralAngle 2 3) ^ 2),
    mul_comm (Real.sin (T.dihedralAngle 1 3) ^ 2),
    mul_comm (Real.sin (T.dihedralAngle 1 2) ^ 2)]

/-- With respect to `realInnerBilinForm V`, `midplane (realInnerBilinForm V) A C` coincides with
the Euclidean perpendicular bisector `AffineSubspace.perpBisector A C`. -/
theorem midplane_realInnerBilinForm_eq_perpBisector (A C : P) :
    midplane (realInnerBilinForm V) A C = AffineSubspace.perpBisector A C := by
  ext X
  rw [mem_midplane_iff_quadrance_eq two_ne_zero (isSymm_realInnerBilinForm V), ← segQuadrance_def,
    ← segQuadrance_def, segQuadrance_comm, segQuadrance_comm (realInnerBilinForm V) X A,
    segQuadrance_realInnerBilinForm, segQuadrance_realInnerBilinForm,
    sq_eq_sq₀ dist_nonneg dist_nonneg, AffineSubspace.mem_perpBisector_iff_dist_eq,
    dist_comm X C, dist_comm X A, eq_comm]

/-- The circumcenter of a tetrahedron lies on every Euclidean midplane. -/
theorem circumcenter_mem_midplane_realInnerBilinForm (T : Affine.Simplex ℝ P 3) (i j : Fin 4) :
    T.circumcenter ∈ midplane (realInnerBilinForm V) (T.points i) (T.points j) := by
  rw [midplane_realInnerBilinForm_eq_perpBisector, AffineSubspace.mem_perpBisector_iff_dist_eq,
    T.dist_circumcenter_eq_circumradius', T.dist_circumcenter_eq_circumradius']

/-- When `Module.finrank ℝ V = 3`, the affine span of the vertices of any `3`-simplex `T` is `⊤`. -/
theorem affineSpan_simplex_eq_top_of_finrank_eq_three (hdim : Module.finrank ℝ V = 3)
    (T : Affine.Simplex ℝ P 3) :
    affineSpan ℝ (Set.range T.points) = ⊤ := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ V)
  have hli0 := (affineIndependent_iff_linearIndependent_vsub ℝ T.points 0).mp T.independent
  have hli : LinearIndependent ℝ (fun a : Fin 3 ↦ T.points a.succ -ᵥ T.points 0) :=
    hli0.comp (fun a : Fin 3 ↦ (⟨a.succ, Fin.succ_ne_zero a⟩ : {x : Fin 4 // x ≠ 0}))
      (fun a b hab ↦ Fin.succ_injective _ (congrArg Subtype.val hab))
  have hfin : Module.finrank ℝ (affineSpan ℝ (Set.range T.points)).direction = 3 := by
    rw [direction_affineSpan, ← T.span_edgeVecs_eq_vectorSpan, finrank_span_eq_card hli,
      Fintype.card_fin]
  have hdir : (affineSpan ℝ (Set.range T.points)).direction = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hfin.trans hdim.symm)
  have hne : (affineSpan ℝ (Set.range T.points) : Set P).Nonempty :=
    ⟨T.points 0, subset_affineSpan ℝ _ ⟨0, rfl⟩⟩
  exact (AffineSubspace.direction_eq_top_iff_of_nonempty hne).mp hdir

/-- Any point `C` in the affine span of `T` lying on all six Euclidean midplanes `i < j` equals
the circumcenter `T.circumcenter`. -/
theorem circumcenter_eq_of_mem_midplane (T : Affine.Simplex ℝ P 3) {C : P}
    (hC : C ∈ affineSpan ℝ (Set.range T.points))
    (hmid : ∀ i j : Fin 4, i < j →
      C ∈ midplane (realInnerBilinForm V) (T.points i) (T.points j)) :
    C = T.circumcenter := by
  have hdist : ∀ i : Fin 4, dist (T.points i) C = dist (T.points 0) C := by
    intro i
    have h0i : ∀ j : Fin 4, (0 : Fin 4) < j → dist (T.points j) C = dist (T.points 0) C := by
      intro j hj
      have hm := hmid 0 j hj
      rw [midplane_realInnerBilinForm_eq_perpBisector,
        AffineSubspace.mem_perpBisector_iff_dist_eq'] at hm
      exact hm.symm
    fin_cases i
    · rfl
    · exact h0i 1 (by decide)
    · exact h0i 2 (by decide)
    · exact h0i 3 (by decide)
  exact T.eq_circumcenter_of_dist_eq hC hdist

/-- When `Module.finrank ℝ V = 3`, any point `C` lying on all six Euclidean midplanes `i < j`
equals `T.circumcenter`. -/
theorem circumcenter_eq_of_mem_midplane_of_finrank (hdim : Module.finrank ℝ V = 3)
    (T : Affine.Simplex ℝ P 3) {C : P}
    (hmid : ∀ i j : Fin 4, i < j →
      C ∈ midplane (realInnerBilinForm V) (T.points i) (T.points j)) :
    C = T.circumcenter :=
  circumcenter_eq_of_mem_midplane T
    (by rw [affineSpan_simplex_eq_top_of_finrank_eq_three hdim T]; trivial) hmid

/-- The Euclidean segment quadrance from `T.circumcenter` to any vertex equals
`T.circumradius ^ 2`. -/
theorem segQuadrance_circumcenter_eq_circumradius_sq (T : Affine.Simplex ℝ P 3) (i : Fin 4) :
    segQuadrance (realInnerBilinForm V) T.circumcenter (T.points i) = T.circumradius ^ 2 := by
  rw [segQuadrance_realInnerBilinForm, T.dist_circumcenter_eq_circumradius']

/-- If `C` lies in the affine span of `T` and on all six Euclidean midplanes, its segment
quadrance to any vertex equals `T.circumradius ^ 2`. -/
theorem segQuadrance_eq_circumradius_sq_of_mem_midplane (T : Affine.Simplex ℝ P 3) {C : P}
    (hC : C ∈ affineSpan ℝ (Set.range T.points))
    (hmid : ∀ i j : Fin 4, i < j →
      C ∈ midplane (realInnerBilinForm V) (T.points i) (T.points j))
    (i : Fin 4) :
    segQuadrance (realInnerBilinForm V) C (T.points i) = T.circumradius ^ 2 := by
  rw [circumcenter_eq_of_mem_midplane T hC hmid, segQuadrance_circumcenter_eq_circumradius_sq]

end EuclideanBridge

/-! ### 3. Cho's $3 \times 3$ Gram matrix, printed matrix, and edge-indexed matrix -/

section ChoGram

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Cho's $3 \times 3$ Gram matrix `N_l` associated to the three faces opposite `l.succAbove a`
(`a : Fin 3`), with `(a, b)` entry `-cos (T.dihedralAngle (l.succAbove a) (l.succAbove b))`. -/
noncomputable def choGramMatrix (T : Affine.Simplex ℝ P 3) (l : Fin 4) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b ↦ -Real.cos (T.dihedralAngle (l.succAbove a) (l.succAbove b))

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».choGramMatrix`. -/
theorem choGramMatrix_def (T : Affine.Simplex ℝ P 3) (l : Fin 4) :
    choGramMatrix T l =
      Matrix.of fun a b ↦ -Real.cos (T.dihedralAngle (l.succAbove a) (l.succAbove b)) :=
  rfl

/-- Entrywise evaluation of `Papers.«arxiv-1905.12174».choGramMatrix`. -/
@[simp, grind =]
theorem choGramMatrix_apply (T : Affine.Simplex ℝ P 3) (l : Fin 4) (a b : Fin 3) :
    choGramMatrix T l a b = -Real.cos (T.dihedralAngle (l.succAbove a) (l.succAbove b)) :=
  rfl

/-- Diagonal entries of `Papers.«arxiv-1905.12174».choGramMatrix` equal `1`. -/
theorem choGramMatrix_diag (T : Affine.Simplex ℝ P 3) (l : Fin 4) (a : Fin 3) :
    choGramMatrix T l a a = 1 := by
  simp

/-- Piecewise formula for `Papers.«arxiv-1905.12174».choGramMatrix` matching `1` on the diagonal
and `-cos` off the diagonal. -/
theorem choGramMatrix_apply_eq_ite (T : Affine.Simplex ℝ P 3) (l : Fin 4) (a b : Fin 3) :
    choGramMatrix T l a b =
      if a = b then 1 else -Real.cos (T.dihedralAngle (l.succAbove a) (l.succAbove b)) := by
  by_cases h : a = b
  · subst h; simp
  · simp [h]

/-- `Papers.«arxiv-1905.12174».choGramMatrix T l` is symmetric. -/
theorem isSymm_choGramMatrix (T : Affine.Simplex ℝ P 3) (l : Fin 4) :
    (choGramMatrix T l).IsSymm := by
  ext a b
  rw [Matrix.transpose_apply, choGramMatrix_apply, choGramMatrix_apply, T.dihedralAngle_comm]

/-- The printed $3 \times 3$ matrix `N_l` from the introduction of `arXiv:1905.12174v4`, with `1`
on the diagonal and `+cos (T.dihedralAngle (l.succAbove a) (l.succAbove b))` off the diagonal. -/
noncomputable def printedChoMatrix (T : Affine.Simplex ℝ P 3) (l : Fin 4) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b ↦
    if a = b then 1 else Real.cos (T.dihedralAngle (l.succAbove a) (l.succAbove b))

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».printedChoMatrix`. -/
theorem printedChoMatrix_def (T : Affine.Simplex ℝ P 3) (l : Fin 4) :
    printedChoMatrix T l =
      Matrix.of fun a b ↦
        if a = b then 1 else Real.cos (T.dihedralAngle (l.succAbove a) (l.succAbove b)) :=
  rfl

/-- Entrywise evaluation of `Papers.«arxiv-1905.12174».printedChoMatrix`. -/
@[simp, grind =]
theorem printedChoMatrix_apply (T : Affine.Simplex ℝ P 3) (l : Fin 4) (a b : Fin 3) :
    printedChoMatrix T l a b =
      if a = b then 1 else Real.cos (T.dihedralAngle (l.succAbove a) (l.succAbove b)) :=
  rfl

/-- Diagonal entries of `Papers.«arxiv-1905.12174».printedChoMatrix` equal `1`. -/
theorem printedChoMatrix_diag (T : Affine.Simplex ℝ P 3) (l : Fin 4) (a : Fin 3) :
    printedChoMatrix T l a a = 1 := by
  simp

/-- `Papers.«arxiv-1905.12174».printedChoMatrix T l` is symmetric. -/
theorem isSymm_printedChoMatrix (T : Affine.Simplex ℝ P 3) (l : Fin 4) :
    (printedChoMatrix T l).IsSymm := by
  ext a b
  rw [Matrix.transpose_apply, printedChoMatrix_apply, printedChoMatrix_apply]
  by_cases h : a = b
  · subst h; simp
  · have h' : b ≠ a := fun hba ↦ h hba.symm
    simp [h, h', T.dihedralAngle_comm]

/-- Edge-indexed variant of Cho's $3 \times 3$ matrix at vertex `l`, whose `(a, b)` entry for
`a ≠ b` uses `-cos` of the dihedral angle along the edge joining `l.succAbove a` and
`l.succAbove b` (i.e., between face `l` and the remaining third face `l.succAbove (-(a + b))`). -/
noncomputable def edgeIndexedChoMatrix (T : Affine.Simplex ℝ P 3) (l : Fin 4) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b ↦
    if a = b then 1 else -Real.cos (T.dihedralAngle l (l.succAbove (-(a + b))))

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».edgeIndexedChoMatrix`. -/
theorem edgeIndexedChoMatrix_def (T : Affine.Simplex ℝ P 3) (l : Fin 4) :
    edgeIndexedChoMatrix T l =
      Matrix.of fun a b ↦
        if a = b then 1 else -Real.cos (T.dihedralAngle l (l.succAbove (-(a + b)))) :=
  rfl

/-- Entrywise evaluation of `Papers.«arxiv-1905.12174».edgeIndexedChoMatrix`. -/
@[simp, grind =]
theorem edgeIndexedChoMatrix_apply (T : Affine.Simplex ℝ P 3) (l : Fin 4) (a b : Fin 3) :
    edgeIndexedChoMatrix T l a b =
      if a = b then 1 else -Real.cos (T.dihedralAngle l (l.succAbove (-(a + b)))) :=
  rfl

/-- Diagonal entries of `Papers.«arxiv-1905.12174».edgeIndexedChoMatrix` equal `1`. -/
theorem edgeIndexedChoMatrix_diag (T : Affine.Simplex ℝ P 3) (l : Fin 4) (a : Fin 3) :
    edgeIndexedChoMatrix T l a a = 1 := by
  simp

private lemma neg_add_eq_of_ne (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    -(a + b) = c := by
  revert hab hac hbc
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- Explicit off-diagonal entry of `Papers.«arxiv-1905.12174».edgeIndexedChoMatrix` for pairwise
distinct `a, b, c : Fin 3`. -/
theorem edgeIndexedChoMatrix_apply_of_ne (T : Affine.Simplex ℝ P 3) (l : Fin 4)
    {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    edgeIndexedChoMatrix T l a b = -Real.cos (T.dihedralAngle l (l.succAbove c)) := by
  rw [edgeIndexedChoMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hab),
    neg_add_eq_of_ne a b c hab hac hbc]

/-- `Papers.«arxiv-1905.12174».edgeIndexedChoMatrix T l` is symmetric. -/
theorem isSymm_edgeIndexedChoMatrix (T : Affine.Simplex ℝ P 3) (l : Fin 4) :
    (edgeIndexedChoMatrix T l).IsSymm := by
  ext a b
  rw [Matrix.transpose_apply, edgeIndexedChoMatrix_apply, edgeIndexedChoMatrix_apply]
  by_cases h : a = b
  · subst h; simp
  · have h' : b ≠ a := fun hba ↦ h hba.symm
    simp [h, h', add_comm b a]

/-- **Cho's $3 \times 3$ Gram determinant formula.** When `Module.finrank ℝ V = 3`, for every
tetrahedron `T` and vertex `l : Fin 4`,
`(choGramMatrix T l).det = 81 * T.volume ^ 4 / (4 * ∏ a : Fin 3, |F_{l.succAbove a}| ^ 2)`. -/
theorem det_choGramMatrix_eq (hdim : Module.finrank ℝ V = 3) (T : Affine.Simplex ℝ P 3)
    (l : Fin 4) :
    (choGramMatrix T l).det =
      81 * T.volume ^ 4 / (4 * ∏ a : Fin 3, (T.faceOpposite (l.succAbove a)).volume ^ 2) := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ V)
  have hcard : Module.finrank ℝ V = Fintype.card (Fin 3) := by simpa using hdim
  let b : OrthonormalBasis (Fin 3) ℝ V :=
    InnerProductSpace.gramSchmidtOrthonormalBasis hcard (0 : Fin 3 → V)
  let v : Fin 3 → V := fun a ↦ T.points (l.succAbove a) -ᵥ T.points l
  let g : Fin 3 → V := fun a ↦ T.barycentricGrad (l.succAbove a)
  let Vmat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r a ↦ ⟪b r, v a⟫
  let Gmat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r a ↦ ⟪b r, g a⟫
  have hGV : Gmatᵀ * Vmat = 1 := by
    ext a c
    rw [Matrix.mul_apply]
    have hparseval :
        ∑ r : Fin 3, Gmatᵀ a r * Vmat r c = ⟪g a, v c⟫ := by
      have hterm : ∀ r : Fin 3, Gmatᵀ a r * Vmat r c = ⟪g a, b r⟫ * ⟪b r, v c⟫ := fun r ↦ by
        rw [Matrix.transpose_apply]
        change ⟪b r, g a⟫ * ⟪b r, v c⟫ = _
        rw [real_inner_comm]
      simp_rw [hterm]
      exact b.sum_inner_mul_inner (g a) (v c)
    change ∑ r : Fin 3, Gmatᵀ a r * Vmat r c = (1 : Matrix (Fin 3) (Fin 3) ℝ) a c
    rw [hparseval]
    have hinner := T.inner_barycentricGrad_vsub_points (l.succAbove a) (l.succAbove c) l
    change ⟪g a, v c⟫ = _ at hinner
    have hl : l ≠ l.succAbove a := (Fin.succAbove_ne l a).symm
    have hca : (l.succAbove c = l.succAbove a) ↔ c = a := Fin.succAbove_right_injective.eq_iff
    rw [hinner, ite_eq_right_iff.mpr (fun h ↦ absurd h hl), sub_zero]
    by_cases h : a = c
    · subst h; simp
    · have hca' : ¬ l.succAbove c = l.succAbove a := fun h' ↦ h (hca.mp h').symm
      simp [h, hca']
  have hVV : Vmatᵀ * Vmat = Matrix.gram ℝ v := by
    ext a c
    rw [Matrix.mul_apply, Matrix.gram_apply]
    have hterm : ∀ r : Fin 3, Vmatᵀ a r * Vmat r c = ⟪v a, b r⟫ * ⟪b r, v c⟫ := fun r ↦ by
      rw [Matrix.transpose_apply]
      change ⟪b r, v a⟫ * ⟪b r, v c⟫ = _
      rw [real_inner_comm]
    simp_rw [hterm]
    exact b.sum_inner_mul_inner (v a) (v c)
  have hGG : Gmatᵀ * Gmat = Matrix.gram ℝ g := by
    ext a c
    rw [Matrix.mul_apply, Matrix.gram_apply]
    have hterm : ∀ r : Fin 3, Gmatᵀ a r * Gmat r c = ⟪g a, b r⟫ * ⟪b r, g c⟫ := fun r ↦ by
      rw [Matrix.transpose_apply]
      change ⟪b r, g a⟫ * ⟪b r, g c⟫ = _
      rw [real_inner_comm]
    simp_rw [hterm]
    exact b.sum_inner_mul_inner (g a) (g c)
  have hGV_det : Gmat.det * Vmat.det = 1 := by
    have h := congrArg Matrix.det hGV
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    exact h
  let e₀Fun : Fin 4 → Fin 4 := Fin.cases l l.succAbove
  have he₀_inj : Function.Injective e₀Fun := by
    intro x y hxy
    revert y hxy
    refine Fin.cases ?_ (fun x' ↦ ?_) x <;> intro y <;> refine Fin.cases ?_ (fun y' ↦ ?_) y <;>
      intro hxy
    · rfl
    · exact absurd hxy (Fin.succAbove_ne l y').symm
    · exact absurd hxy (Fin.succAbove_ne l x')
    · exact congrArg Fin.succ (Fin.succAbove_right_injective hxy)
  let e₀ : Fin 4 ≃ Fin 4 := Equiv.ofBijective e₀Fun (Finite.injective_iff_bijective.mp he₀_inj)
  let T' : Affine.Simplex ℝ P 3 := T.reindex e₀.symm
  have hT'0 : T'.points 0 = T.points l := by
    simp [T', e₀, e₀Fun]
  have hT'succ : ∀ a : Fin 3, T'.points a.succ = T.points (l.succAbove a) := fun a ↦ by
    simp [T', e₀, e₀Fun]
  have hv_eq : (fun a : Fin 3 ↦ T'.points a.succ -ᵥ T'.points 0) = v := by
    ext a
    rw [hT'succ a, hT'0]
  have hgram_v : (Matrix.gram ℝ v).det = 36 * T.volume ^ 2 := by
    have h := T'.det_gram_eq_factorial_mul_volume_sq
    rw [hv_eq, Affine.Simplex.volume_reindex] at h
    rw [h]
    norm_num [Nat.factorial]
    ring
  have hgram_g_det : (Matrix.gram ℝ g).det = (36 * T.volume ^ 2)⁻¹ := by
    have hV_sq : Vmat.det ^ 2 = (Matrix.gram ℝ v).det := by
      rw [← hVV, Matrix.det_mul, Matrix.det_transpose, sq]
    have hG_sq : Gmat.det ^ 2 = (Matrix.gram ℝ g).det := by
      rw [← hGG, Matrix.det_mul, Matrix.det_transpose, sq]
    have hprod : (Matrix.gram ℝ g).det * (Matrix.gram ℝ v).det = 1 := by
      rw [← hG_sq, ← hV_sq, ← mul_pow, hGV_det, one_pow]
    rw [hgram_v] at hprod
    exact eq_inv_of_mul_eq_one_left hprod
  let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal (fun a ↦ ‖g a‖⁻¹)
  have hcho_eq : choGramMatrix T l = D * Matrix.gram ℝ g * D := by
    ext a c
    rw [choGramMatrix_apply, Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.gram_apply, T.cos_dihedralAngle]
    change -(-⟪g a, g c⟫ / (‖g a‖ * ‖g c‖)) = ‖g a‖⁻¹ * (⟪g a, g c⟫ * ‖g c‖⁻¹)
    ring
  have hcho_det :
      (choGramMatrix T l).det =
        (∏ a : Fin 3, ‖g a‖ ^ 2)⁻¹ * (36 * T.volume ^ 2)⁻¹ := by
    rw [hcho_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, hgram_g_det,
      Finset.prod_inv_distrib, mul_right_comm, ← mul_inv, ← sq, ← Finset.prod_pow]
  have hnorm_sq : ∀ a : Fin 3,
      ‖g a‖ ^ 2 = (T.faceOpposite (l.succAbove a)).volume ^ 2 / (9 * T.volume ^ 2) := fun a ↦ by
    rw [show g a = T.barycentricGrad (l.succAbove a) from rfl,
      T.norm_barycentricGrad_eq_faceOpposite_volume_div]
    norm_num
    ring
  have hprod_norm :
      ∏ a : Fin 3, ‖g a‖ ^ 2 =
        (∏ a : Fin 3, (T.faceOpposite (l.succAbove a)).volume ^ 2) / (729 * T.volume ^ 6) := by
    simp_rw [hnorm_sq, Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]
    ring
  rw [hcho_det, hprod_norm]
  have hvol_ne : T.volume ≠ 0 := T.volume_pos.ne'
  have hprod_ne : ∏ a : Fin 3, (T.faceOpposite (l.succAbove a)).volume ^ 2 ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ ↦
      pow_ne_zero 2 (T.faceOpposite (l.succAbove a)).volume_pos.ne'
  field_simp
  ring

/-- When `Module.finrank ℝ V = 3`, Cho's $3 \times 3$ Gram matrix `choGramMatrix T l` has strictly
positive determinant. -/
theorem det_choGramMatrix_pos (hdim : Module.finrank ℝ V = 3) (T : Affine.Simplex ℝ P 3)
    (l : Fin 4) : 0 < (choGramMatrix T l).det := by
  rw [det_choGramMatrix_eq hdim T l]
  exact div_pos (mul_pos (by norm_num) (pow_pos T.volume_pos 4))
    (mul_pos (by norm_num)
      (Finset.prod_pos fun a _ ↦ sq_pos_of_pos (T.faceOpposite (l.succAbove a)).volume_pos))

/-- Product of all four Cho Gram determinants `∏ l : Fin 4, (choGramMatrix T l).det` when
`Module.finrank ℝ V = 3`. -/
theorem prod_det_choGramMatrix_eq (hdim : Module.finrank ℝ V = 3) (T : Affine.Simplex ℝ P 3) :
    ∏ l : Fin 4, (choGramMatrix T l).det =
      81 ^ 4 * T.volume ^ 16 / (4 ^ 4 * (∏ m : Fin 4, (T.faceOpposite m).volume ^ 2) ^ 3) := by
  simp_rw [det_choGramMatrix_eq hdim T, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_fin]
  have hface :
      ∏ l : Fin 4, ∏ a : Fin 3, (T.faceOpposite (l.succAbove a)).volume ^ 2 =
        (∏ m : Fin 4, (T.faceOpposite m).volume ^ 2) ^ 3 := by
    simp only [Fin.prod_univ_four, Fin.prod_univ_three, Fin.succAbove]
    norm_num
    ring
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, hface]
  ring

end ChoGram

/-! ### 4. Counterexamples for printed Theorem 1 -/

section Theorem1Counterexamples

private lemma vectorSpan_simplex_eq_top_of_finrank_eq_three {V P : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (hdim : Module.finrank ℝ V = 3) (T : Affine.Simplex ℝ P 3) :
    vectorSpan ℝ (Set.range T.points) = ⊤ := by
  rw [← direction_affineSpan, affineSpan_simplex_eq_top_of_finrank_eq_three hdim T,
    AffineSubspace.direction_top]

private lemma regularTetrahedron_inner_points (k m : Fin 4) :
    ⟪EuclideanGeometry.regularTetrahedron.points k,
        EuclideanGeometry.regularTetrahedron.points m⟫ =
      if m = k then 3 else -1 := by
  rw [EuclideanGeometry.regularTetrahedron_points]
  fin_cases k <;> fin_cases m <;>
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] <;>
    simp [EuclideanGeometry.regularTetrahedronVertices_zero,
      EuclideanGeometry.regularTetrahedronVertices_one,
      EuclideanGeometry.regularTetrahedronVertices_two,
      EuclideanGeometry.regularTetrahedronVertices_three] <;>
    norm_num

private lemma regularTetrahedron_norm_point (k : Fin 4) :
    ‖EuclideanGeometry.regularTetrahedron.points k‖ = Real.sqrt 3 := by
  have hsq : ‖EuclideanGeometry.regularTetrahedron.points k‖ ^ 2 = Real.sqrt 3 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, regularTetrahedron_inner_points,
      ite_eq_left_iff.mpr (by simp), Real.sq_sqrt (by positivity)]
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hsq

/-- Each barycentric gradient of `EuclideanGeometry.regularTetrahedron` equals `(1 / 4 : ℝ)` times
the corresponding vertex vector. -/
theorem regularTetrahedron_barycentricGrad (k : Fin 4) :
    EuclideanGeometry.regularTetrahedron.barycentricGrad k =
      (1 / 4 : ℝ) • EuclideanGeometry.regularTetrahedron.points k := by
  symm
  refine EuclideanGeometry.regularTetrahedron.barycentricGrad_eq_of_inner_vsub k ?_ ?_
  · rw [vectorSpan_simplex_eq_top_of_finrank_eq_three finrank_euclideanSpace_fin]
    trivial
  · intro a b
    rw [vsub_eq_sub, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
      regularTetrahedron_inner_points, regularTetrahedron_inner_points]
    split_ifs <;> ring

/-- Every dihedral angle between distinct facets of `EuclideanGeometry.regularTetrahedron` has
cosine `1 / 3`. -/
theorem regularTetrahedron_cos_dihedralAngle {k l : Fin 4} (hkl : k ≠ l) :
    Real.cos (EuclideanGeometry.regularTetrahedron.dihedralAngle k l) = 1 / 3 := by
  rw [Affine.Simplex.cos_dihedralAngle, regularTetrahedron_barycentricGrad k,
    regularTetrahedron_barycentricGrad l, real_inner_smul_left, real_inner_smul_right,
    norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), regularTetrahedron_inner_points,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hkl.symm), regularTetrahedron_norm_point,
    regularTetrahedron_norm_point]
  have h3_ne : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [h3_ne]
  rw [Real.sq_sqrt (by positivity)]

/-- Every dihedral angle between distinct facets of `EuclideanGeometry.regularTetrahedron` has
squared sine `8 / 9`. -/
theorem regularTetrahedron_sin_dihedralAngle_sq {k l : Fin 4} (hkl : k ≠ l) :
    Real.sin (EuclideanGeometry.regularTetrahedron.dihedralAngle k l) ^ 2 = 8 / 9 := by
  rw [Real.sin_sq, regularTetrahedron_cos_dihedralAngle hkl]
  norm_num

/-- The circumcenter of `EuclideanGeometry.regularTetrahedron` is the origin `0`. -/
theorem regularTetrahedron_circumcenter :
    EuclideanGeometry.regularTetrahedron.circumcenter = 0 := by
  symm
  refine EuclideanGeometry.regularTetrahedron.eq_circumcenter_of_dist_eq (r := Real.sqrt 3) ?_ ?_
  · rw [affineSpan_simplex_eq_top_of_finrank_eq_three finrank_euclideanSpace_fin]
    trivial
  · intro i
    rw [dist_zero_right, regularTetrahedron_norm_point]

/-- The circumradius of `EuclideanGeometry.regularTetrahedron` is `Real.sqrt 3`. -/
theorem regularTetrahedron_circumradius :
    EuclideanGeometry.regularTetrahedron.circumradius = Real.sqrt 3 := by
  rw [← EuclideanGeometry.regularTetrahedron.dist_circumcenter_eq_circumradius 0,
    regularTetrahedron_circumcenter, dist_zero_right, regularTetrahedron_norm_point]

/-- Each printed $3 \times 3$ matrix `printedChoMatrix EuclideanGeometry.regularTetrahedron l` has
determinant `20 / 27`. -/
theorem printedChoMatrix_regularTetrahedron_det (l : Fin 4) :
    (printedChoMatrix EuclideanGeometry.regularTetrahedron l).det = 20 / 27 := by
  rw [Matrix.det_fin_three]
  have hoff : ∀ {a b : Fin 3}, a ≠ b →
      printedChoMatrix EuclideanGeometry.regularTetrahedron l a b = 1 / 3 := fun {a b} hab ↦ by
    rw [printedChoMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hab),
      regularTetrahedron_cos_dihedralAngle (Fin.succAbove_right_injective.ne hab)]
  rw [printedChoMatrix_diag, printedChoMatrix_diag, printedChoMatrix_diag,
    hoff (by decide), hoff (by decide), hoff (by decide),
    hoff (by decide), hoff (by decide), hoff (by decide)]
  norm_num

/-- Each true Cho Gram matrix `choGramMatrix EuclideanGeometry.regularTetrahedron l` has
determinant `16 / 27`. -/
theorem choGramMatrix_regularTetrahedron_det (l : Fin 4) :
    (choGramMatrix EuclideanGeometry.regularTetrahedron l).det = 16 / 27 := by
  rw [Matrix.det_fin_three]
  have hoff : ∀ {a b : Fin 3}, a ≠ b →
      choGramMatrix EuclideanGeometry.regularTetrahedron l a b = -(1 / 3) := fun {a b} hab ↦ by
    rw [choGramMatrix_apply,
      regularTetrahedron_cos_dihedralAngle (Fin.succAbove_right_injective.ne hab)]
  rw [choGramMatrix_diag, choGramMatrix_diag, choGramMatrix_diag,
    hoff (by decide), hoff (by decide), hoff (by decide),
    hoff (by decide), hoff (by decide), hoff (by decide)]
  norm_num

/-- The $4 \times 4$ dihedral spread determinant `tetSpreadDet4` of
`EuclideanGeometry.regularTetrahedron` equals `4096 / 2187`. -/
theorem tetSpreadDet4_regularTetrahedron :
    tetSpreadDet4 (realInnerBilinForm (EuclideanSpace ℝ (Fin 3)))
        EuclideanGeometry.regularTetrahedron =
      4096 / 2187 := by
  rw [tetSpreadDet4_realInnerBilinForm, spreadDet4_eq_archimedes,
    regularTetrahedron_sin_dihedralAngle_sq (by decide),
    regularTetrahedron_sin_dihedralAngle_sq (by decide),
    regularTetrahedron_sin_dihedralAngle_sq (by decide),
    regularTetrahedron_sin_dihedralAngle_sq (by decide),
    regularTetrahedron_sin_dihedralAngle_sq (by decide),
    regularTetrahedron_sin_dihedralAngle_sq (by decide),
    archimedes_apply]
  norm_num

private lemma rpow_three_halves_regularTet :
    ((4096 / 2187 : ℝ)) ^ (3 / 2 : ℝ) = 262144 / (59049 * Real.sqrt 3) := by
  have hsq : (4096 / 2187 : ℝ) = (64 / (27 * Real.sqrt 3)) ^ 2 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
    rw [div_pow, mul_pow, h3]
    norm_num
  have hpow : ((64 / (27 * Real.sqrt 3)) ^ 2) ^ (3 / 2 : ℝ) =
      (64 / (27 * Real.sqrt 3)) ^ 3 := by
    rw [← Real.rpow_natCast (64 / (27 * Real.sqrt 3)) 2,
      ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hsq, hpow]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have h3_cube : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    calc
      Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
      _ = 3 * Real.sqrt 3 := by rw [h3]
  rw [div_pow, mul_pow, h3_cube]
  norm_num
  ring

/-- Verification that Cho's formula holds on `EuclideanGeometry.regularTetrahedron` when using
the true Gram matrices `choGramMatrix` (with `-cos` off-diagonal). -/
theorem regularTetrahedron_cho_volume_eq :
    (32 / 3 : ℝ) *
        (∏ l : Fin 4, (choGramMatrix EuclideanGeometry.regularTetrahedron l).det) /
        (tetSpreadDet4 (realInnerBilinForm (EuclideanSpace ℝ (Fin 3)))
          EuclideanGeometry.regularTetrahedron) ^ (3 / 2 : ℝ) *
        EuclideanGeometry.regularTetrahedron.circumradius ^ 3 =
      EuclideanGeometry.regularTetrahedron.volume := by
  have hprod : ∏ l : Fin 4, (choGramMatrix EuclideanGeometry.regularTetrahedron l).det =
      (16 / 27 : ℝ) ^ 4 := by
    simp_rw [choGramMatrix_regularTetrahedron_det, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hR : EuclideanGeometry.regularTetrahedron.circumradius ^ 3 = 3 * Real.sqrt 3 := by
    rw [regularTetrahedron_circumradius]
    calc
      Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
      _ = 3 * Real.sqrt 3 := by rw [Real.sq_sqrt (by positivity)]
  rw [hprod, tetSpreadDet4_regularTetrahedron, rpow_three_halves_regularTet, hR,
    EuclideanGeometry.volume_regularTetrahedron]
  have h3_ne : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [h3_ne]
  norm_num

/-- **Counterexample 1 (`main.tex` lines 99–128, sign omission in `N_l`)**: on
`EuclideanGeometry.regularTetrahedron`, the printed matrices `printedChoMatrix` (with `+cos` off
the diagonal) have product of determinants `(20 / 27) ^ 4`, causing the printed volume formula
to evaluate to `(625 / 256) * volume ≠ volume`. -/
theorem erratum_thm1_regularTetrahedron_counterexample :
    (∏ l : Fin 4, (printedChoMatrix EuclideanGeometry.regularTetrahedron l).det =
        (20 / 27 : ℝ) ^ 4) ∧
      ((32 / 3 : ℝ) *
          (∏ l : Fin 4, (printedChoMatrix EuclideanGeometry.regularTetrahedron l).det) /
          (tetSpreadDet4 (realInnerBilinForm (EuclideanSpace ℝ (Fin 3)))
            EuclideanGeometry.regularTetrahedron) ^ (3 / 2 : ℝ) *
          EuclideanGeometry.regularTetrahedron.circumradius ^ 3 =
        (625 / 256 : ℝ) * EuclideanGeometry.regularTetrahedron.volume) ∧
      ((32 / 3 : ℝ) *
          (∏ l : Fin 4, (printedChoMatrix EuclideanGeometry.regularTetrahedron l).det) /
          (tetSpreadDet4 (realInnerBilinForm (EuclideanSpace ℝ (Fin 3)))
            EuclideanGeometry.regularTetrahedron) ^ (3 / 2 : ℝ) *
          EuclideanGeometry.regularTetrahedron.circumradius ^ 3 ≠
        EuclideanGeometry.regularTetrahedron.volume) := by
  have hprod : ∏ l : Fin 4, (printedChoMatrix EuclideanGeometry.regularTetrahedron l).det =
      (20 / 27 : ℝ) ^ 4 := by
    simp_rw [printedChoMatrix_regularTetrahedron_det, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hR : EuclideanGeometry.regularTetrahedron.circumradius ^ 3 = 3 * Real.sqrt 3 := by
    rw [regularTetrahedron_circumradius]
    calc
      Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
      _ = 3 * Real.sqrt 3 := by rw [Real.sq_sqrt (by positivity)]
  have hval :
      (32 / 3 : ℝ) *
          (∏ l : Fin 4, (printedChoMatrix EuclideanGeometry.regularTetrahedron l).det) /
          (tetSpreadDet4 (realInnerBilinForm (EuclideanSpace ℝ (Fin 3)))
            EuclideanGeometry.regularTetrahedron) ^ (3 / 2 : ℝ) *
          EuclideanGeometry.regularTetrahedron.circumradius ^ 3 =
        (625 / 256 : ℝ) * EuclideanGeometry.regularTetrahedron.volume := by
    rw [hprod, tetSpreadDet4_regularTetrahedron, rpow_three_halves_regularTet, hR,
      EuclideanGeometry.volume_regularTetrahedron]
    have h3_ne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [h3_ne]
    norm_num
  refine ⟨hprod, hval, ?_⟩
  rw [hval, EuclideanGeometry.volume_regularTetrahedron]
  norm_num

private lemma fin4_cases (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  fin_cases x <;> simp

/-- `EuclideanGeometry.orthogonalCornerTetrahedron` coincides with the canonical Euclidean
$3$-simplex `Affine.Simplex.stdEuclideanSimplex 3`. -/
theorem orthogonalCornerTetrahedron_eq_stdEuclideanSimplex :
    EuclideanGeometry.orthogonalCornerTetrahedron = Affine.Simplex.stdEuclideanSimplex 3 := by
  ext i c
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · rw [EuclideanGeometry.orthogonalCornerTetrahedron_points,
      EuclideanGeometry.orthogonalCornerTetrahedronVertices_zero,
      Affine.Simplex.stdEuclideanSimplex_points_zero]
    rcases fin3_cases c with rfl | rfl | rfl <;> rfl
  · rw [EuclideanGeometry.orthogonalCornerTetrahedron_points,
      EuclideanGeometry.orthogonalCornerTetrahedronVertices_one, ← Fin.succ_zero_eq_one,
      Affine.Simplex.stdEuclideanSimplex_points_succ]
    rcases fin3_cases c with rfl | rfl | rfl <;> simp
  · rw [EuclideanGeometry.orthogonalCornerTetrahedron_points,
      EuclideanGeometry.orthogonalCornerTetrahedronVertices_two, ← Fin.succ_one_eq_two,
      Affine.Simplex.stdEuclideanSimplex_points_succ]
    rcases fin3_cases c with rfl | rfl | rfl <;> simp
  · rw [EuclideanGeometry.orthogonalCornerTetrahedron_points,
      EuclideanGeometry.orthogonalCornerTetrahedronVertices_three,
      show (3 : Fin 4) = (2 : Fin 3).succ from rfl,
      Affine.Simplex.stdEuclideanSimplex_points_succ]
    rcases fin3_cases c with rfl | rfl | rfl <;> simp

/-- For every `a : Fin 3`, the dihedral angle between face `0` and face `a.succ` of
`EuclideanGeometry.orthogonalCornerTetrahedron` has cosine `1 / Real.sqrt 3`. -/
theorem orthogonalCornerTetrahedron_cos_dihedralAngle_zero_succ (a : Fin 3) :
    Real.cos (EuclideanGeometry.orthogonalCornerTetrahedron.dihedralAngle 0 a.succ) =
      1 / Real.sqrt 3 := by
  rw [orthogonalCornerTetrahedron_eq_stdEuclideanSimplex, Affine.Simplex.cos_dihedralAngle,
    Affine.Simplex.stdEuclideanSimplex_three_barycentricGrad_zero,
    Affine.Simplex.stdEuclideanSimplex_three_barycentricGrad_succ, inner_neg_left, sum_inner,
    norm_neg]
  have hinner :
      ∑ i : Fin 3, ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single a (1 : ℝ)⟫ = 1 := by
    simp [EuclideanSpace.inner_single_left, PiLp.single_apply]
  have hnorm0 : ‖∑ i : Fin 3, EuclideanSpace.single i (1 : ℝ)‖ = Real.sqrt 3 := by
    have hsq : ‖∑ i : Fin 3, EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = Real.sqrt 3 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp_rw [inner_sum, EuclideanSpace.inner_single_left, PiLp.single_apply]
      rw [Fin.sum_univ_three, Real.sq_sqrt (by positivity)]
      simp
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hsq
  have hnorma : ‖EuclideanSpace.single a (1 : ℝ)‖ = 1 := by
    have hsq : ‖EuclideanSpace.single a (1 : ℝ)‖ ^ 2 = (1 : ℝ) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left, PiLp.single_apply]
      simp
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  rw [hinner, hnorm0, hnorma, neg_neg, mul_one]

/-- **Counterexample 2 (`main.tex` lines 99–128, vertex/edge indexing ambiguity)**: on
`EuclideanGeometry.orthogonalCornerTetrahedron`, interpreting $\theta_{ij}$ at $l = 0$ as the
edge-dihedral angle along $\overline{A_i A_j}$ with $-\cos$ off-diagonal gives a $3 \times 3$
matrix with determinant `-2 / (3 * Real.sqrt 3) < 0` (contradicting the positive-definiteness of
Cho's Gram matrix). -/
theorem erratum_thm1_edge_index_counterexample :
    (edgeIndexedChoMatrix EuclideanGeometry.orthogonalCornerTetrahedron 0).det =
        -(2 / (3 * Real.sqrt 3)) ∧
      (edgeIndexedChoMatrix EuclideanGeometry.orthogonalCornerTetrahedron 0).det < 0 := by
  have hoff : ∀ {a b : Fin 3}, a ≠ b →
      edgeIndexedChoMatrix EuclideanGeometry.orthogonalCornerTetrahedron 0 a b =
        -(1 / Real.sqrt 3) := by
    intro a b hab
    rw [edgeIndexedChoMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hab)]
    have hsucc : ∀ c : Fin 3, (0 : Fin 4).succAbove c = c.succ := fun _ ↦ rfl
    rw [hsucc, orthogonalCornerTetrahedron_cos_dihedralAngle_zero_succ]
  have hdet :
      (edgeIndexedChoMatrix EuclideanGeometry.orthogonalCornerTetrahedron 0).det =
        -(2 / (3 * Real.sqrt 3)) := by
    rw [Matrix.det_fin_three,
      edgeIndexedChoMatrix_diag, edgeIndexedChoMatrix_diag, edgeIndexedChoMatrix_diag,
      hoff (by decide), hoff (by decide), hoff (by decide),
      hoff (by decide), hoff (by decide), hoff (by decide)]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
    have h3_ne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [h3_ne]
    rw [h3]
    ring
  refine ⟨hdet, ?_⟩
  rw [hdet]
  exact neg_lt_zero.mpr (by positivity)

end Theorem1Counterexamples

end Papers.arxiv_1905_12174
