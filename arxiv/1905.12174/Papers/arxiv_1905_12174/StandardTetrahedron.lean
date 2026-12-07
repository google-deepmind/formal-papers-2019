module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Gennady Arshad Notowidigdo, "A rational trigonometric relationship between the dihedral angles of
   a tetrahedron and its circumradius", arXiv:1905.12174v4, https://arxiv.org/abs/1905.12174 (also
   published in JGG, 24(2), 2020, 207-216). Original paper copyright (c) 2019-2020 the author,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Papers.arxiv_1905_12174.Defs

/-!
# The Standard Tetrahedron and Rational Trigonometry in Standard Coordinates

Standard-coordinate reduction for arbitrary $3$-dimensional tetrahedra equipped with a symmetric
bilinear form, evaluation of all tetrahedral invariants on the Standard tetrahedron, the
Standard $B$-circumcentre and $B$-circumquadrance, and proofs of the main identities on the
Standard tetrahedron following Gennady Arshad Notowidigdo, *A rational trigonometric relationship
between the dihedral angles of a tetrahedron and its circumradius* (`arXiv:1905.12174v4`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-1905.12174»`:

- **Standard tetrahedron & affine reduction**: `stdPoints`, `affineIndependent_stdPoints`,
  `stdTetrahedron`, `stdTetrahedronBasis`, `stdTetrahedronEquiv`,
  `stdTetrahedronEquiv_apply_points`, `map_stdTetrahedronEquiv_eq`.
- **Standard symmetric $3 \times 3$ matrix & bilinear form**: `stdBilinMatrix`, `stdBilinForm`,
  `isSymm_stdBilinForm`, `stdBilinForm_eq_of_isSymm`, `stdR₁` (`stdR₁_def`), `stdR₂` (`stdR₂_def`),
  `stdR₃` (`stdR₃_def`), `stdDelta`, `stdDelta_eq`, `stdAlpha₁` (`stdAlpha₁_def`),
  `stdAlpha₂` (`stdAlpha₂_def`), `stdAlpha₃` (`stdAlpha₃_def`), `stdBeta₁` (`stdBeta₁_def`),
  `stdBeta₂` (`stdBeta₂_def`), `stdBeta₃` (`stdBeta₃_def`), `stdD`,
  `nondegenerate_stdBilinForm_iff`.
- **Standard tetrahedron trigonometric quantities**: `segQuadrance_stdPoints_*`,
  `faceQuadrea_stdTetrahedron_*`, `tetQuadrume_stdTetrahedron`,
  `tetQuadrume_ne_zero_of_nondegenerate`, `dihedralSpread_stdTetrahedron_*`.
- **Standard $B$-circumcentre, $B$-circumquadrance & main identities**: `stdCircumcenter`,
  `stdCircumcenter_mem_midplane`, `existsUnique_mem_midplane_stdTetrahedron`, `stdCircumquadrance`,
  `stdCircumquadrance_eq`, `stdCircumquadrance_eq_archimedes`,
  `stdCircumquadrance_line524_counterexample`, `std_crelle_circumquadrance`,
  `std_quadreas_sq_mul_spreadDet4_eq`, `std_quadreas_sq_mul_spreadDet4_eq_mul_archimedes`,
  `std_dihedralSpread_mul_div_quadrance_mul_eq`.

## Source correspondence

- `\subsection{Standard tetrahedron}` (`arXiv:1905.12174v4`):
  - Standard tetrahedron vertices $X_0, X_1, X_2, X_3$ and affine reduction: `stdPoints`,
    `stdTetrahedron`, `stdTetrahedronEquiv`.
- `\subsubsection{Trigonometric quantities of the Standard tetrahedron}`:
  - Symmetric $3 \times 3$ matrix $B$, invariants $r_i, \Delta, \alpha_i, \beta_i, D$:
    `stdBilinMatrix`, `stdBilinForm`, `stdR₁`–`stdR₃`, `stdDelta`, `stdAlpha₁`–`stdAlpha₃`,
    `stdBeta₁`–`stdBeta₃`, `stdD`.
  - Edge quadrances, face quadreas, quadrume $\mathcal{V} = 4\Delta$, and dihedral spreads
    $E_{ij}$ of the Standard tetrahedron.
- `\subsection{Circumquadrance of tetrahedron}`:
  - Tetrahedron $B$-circumcentre theorem on the Standard tetrahedron: `stdCircumcenter`,
    `stdCircumcenter_mem_midplane`, `existsUnique_mem_midplane_stdTetrahedron`.
  - Standard $B$-circumquadrance and Crelle's circumquadrance formula on the Standard tetrahedron:
    `stdCircumquadrance`, `std_crelle_circumquadrance`.
- `\section{Main result}`:
  - Circumquadrance dihedral spread theorem, alternative $N$-form, and dihedral spread ratio
    theorem on the Standard tetrahedron: `std_quadreas_sq_mul_spreadDet4_eq`,
    `std_quadreas_sq_mul_spreadDet4_eq_mul_archimedes`,
    `std_dihedralSpread_mul_div_quadrance_mul_eq`.

## Formalization notes

- **Formula typo in `\subsection{Circumquadrance of tetrahedron}` (line 524 of `main.tex`)**:
  for the $B$-circumquadrance of the Standard tetrahedron, the displayed formula
  $\frac{A(a_1 b_1, a_2 b_2, a_3 b_3) + a_1 a_2 a_3 (D - 4(b_1 + b_2 + b_3))}{4\Delta}$ replaces the
  linear factor $a_1 + a_2 + a_3 - 2(b_1 + b_2 + b_3)$ by $D - 4(b_1 + b_2 + b_3)$ (where $D$ is
  quadratic in $a_i, b_i$). Evaluating at $(a_1, a_2, a_3, b_1, b_2, b_3) = (2, 1, 1, 0, 0, 0)$ over
  $\mathbb{Q}$ yields $5/4 \neq 1 = R$ (`stdCircumquadrance_line524_counterexample`). The proof of
  Crelle's circumquadrance formula later in the same subsection uses the corrected expression
  $(A(a_1 b_1, a_2 b_2, a_3 b_3) + a_1 a_2 a_3(a_1 + a_2 + a_3 - 2 b_1 - 2 b_2 - 2 b_3)) /
    (4\Delta)$ (`stdCircumquadrance_eq`).
-/

@[expose] public section

namespace Papers.arxiv_1905_12174

/-! ### 1. Standard tetrahedron and affine reduction -/

section StandardSimplex

/-- Vertices of the Standard tetrahedron in `Fin 3 → F`:
`0 ↦ 0`, `1 ↦ Pi.single 0 1`, `2 ↦ Pi.single 1 1`, `3 ↦ Pi.single 2 1`. -/
def stdPoints (F : Type*) [Field F] : Fin 4 → (Fin 3 → F) :=
  Fin.cases 0 (fun i ↦ Pi.single i 1)

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».stdPoints`. -/
theorem stdPoints_def (F : Type*) [Field F] :
    stdPoints F = Fin.cases 0 (fun i ↦ Pi.single i 1) :=
  rfl

/-- Origin vertex `0` of the Standard tetrahedron. -/
theorem stdPoints_zero (F : Type*) [Field F] : stdPoints F 0 = 0 :=
  rfl

/-- Coordinate-basis vertex `i.succ` of the Standard tetrahedron. -/
theorem stdPoints_succ (F : Type*) [Field F] (i : Fin 3) :
    stdPoints F i.succ = Pi.single i 1 :=
  rfl

/-- Vertex `1` of the Standard tetrahedron: `[1, 0, 0]`. -/
theorem stdPoints_one (F : Type*) [Field F] : stdPoints F 1 = Pi.single 0 1 :=
  rfl

/-- Vertex `2` of the Standard tetrahedron: `[0, 1, 0]`. -/
theorem stdPoints_two (F : Type*) [Field F] : stdPoints F 2 = Pi.single 1 1 :=
  rfl

/-- Vertex `3` of the Standard tetrahedron: `[0, 0, 1]`. -/
theorem stdPoints_three (F : Type*) [Field F] : stdPoints F 3 = Pi.single 2 1 :=
  rfl

/-- The four vertices of the Standard tetrahedron are affinely independent over any field `F`. -/
theorem affineIndependent_stdPoints (F : Type*) [Field F] :
    AffineIndependent F (stdPoints F) := by
  rw [affineIndependent_iff_linearIndependent_vsub F (stdPoints F) 0]
  have hfun : ⇑(Pi.basisFun F (Fin 3)) = fun i : Fin 3 ↦ (Pi.single i 1 : Fin 3 → F) :=
    funext (Pi.basisFun_apply F (Fin 3))
  have hli : LinearIndependent F (fun i : Fin 3 ↦ (Pi.single i 1 : Fin 3 → F)) :=
    hfun ▸ (Pi.basisFun F (Fin 3)).linearIndependent
  let e : { x : Fin 4 // x ≠ 0 } → Fin 3 := fun x ↦ ⟨x.1.val - 1, by omega⟩
  have he : Function.Injective e := fun x y hxy ↦ by
    ext
    have hx : 0 < x.1.val := Nat.pos_of_ne_zero fun hv ↦ x.2 (Fin.ext hv)
    have hy : 0 < y.1.val := Nat.pos_of_ne_zero fun hv ↦ y.2 (Fin.ext hv)
    have hval : x.1.val - 1 = y.1.val - 1 := congrArg Fin.val hxy
    omega
  have hcomp : LinearIndependent F (fun x : { x : Fin 4 // x ≠ 0 } ↦
      (Pi.single (e x) 1 : Fin 3 → F)) :=
    hli.comp e he
  have heq : (fun x : { x : Fin 4 // x ≠ 0 } ↦ stdPoints F x -ᵥ stdPoints F 0) =
      (fun x : { x : Fin 4 // x ≠ 0 } ↦ (Pi.single (e x) 1 : Fin 3 → F)) := by
    ext x j
    have hsucc : (e x).succ = x.1 := by
      ext
      have hx : 0 < x.1.val := Nat.pos_of_ne_zero fun hv ↦ x.2 (Fin.ext hv)
      dsimp [e]
      omega
    rw [← hsucc, stdPoints_succ, stdPoints_zero, vsub_eq_sub, sub_zero]
  rwa [heq]

/-- The Standard tetrahedron in `Fin 3 → F` as an `Affine.Simplex F (Fin 3 → F) 3`. -/
def stdTetrahedron (F : Type*) [Field F] : Affine.Simplex F (Fin 3 → F) 3 :=
  ⟨stdPoints F, affineIndependent_stdPoints F⟩

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».stdTetrahedron`. -/
theorem stdTetrahedron_def (F : Type*) [Field F] :
    stdTetrahedron F = ⟨stdPoints F, affineIndependent_stdPoints F⟩ :=
  rfl

/-- The vertex family of `stdTetrahedron F` is `stdPoints F`. -/
@[simp, grind =]
theorem stdTetrahedron_points (F : Type*) [Field F] (i : Fin 4) :
    (stdTetrahedron F).points i = stdPoints F i :=
  rfl

section AffineReduction

variable {F V P : Type*} [Field F] [AddCommGroup V] [Module F V] [AddTorsor V P]

/-- Basis of `V` formed by the three edge vectors `T.points i.succ -ᵥ T.points 0` from vertex
`0` of a tetrahedron `T` in a $3$-dimensional affine space. -/
noncomputable def stdTetrahedronBasis (hdim : Module.finrank F V = 3)
    (T : Affine.Simplex F P 3) : Module.Basis (Fin 3) F V :=
  Module.Basis.mk
    (v := fun i ↦ T.points i.succ -ᵥ T.points 0)
    (by
      have hsub := (affineIndependent_iff_linearIndependent_vsub F T.points 0).mp T.independent
      have hinj : Function.Injective (fun i : Fin 3 ↦
          (⟨i.succ, Fin.succ_ne_zero i⟩ : { x : Fin 4 // x ≠ 0 })) := fun i j hij ↦
        Fin.succ_injective _ (Subtype.ext_iff.mp hij)
      exact hsub.comp _ hinj)
    (by
      have hfin : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
      have htop : vectorSpan F (Set.range T.points) = ⊤ :=
        T.independent.vectorSpan_eq_top_of_card_eq_finrank_add_one (by rw [Fintype.card_fin, hdim])
      rw [← htop, vectorSpan_range_eq_span_range_vsub_right F T.points 0, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      cases i using Fin.cases with
      | zero => simp
      | succ j => exact Submodule.subset_span ⟨j, rfl⟩)

/-- Evaluation of `stdTetrahedronBasis` at index `i : Fin 3`. -/
@[simp]
theorem stdTetrahedronBasis_apply (hdim : Module.finrank F V = 3)
    (T : Affine.Simplex F P 3) (i : Fin 3) :
    stdTetrahedronBasis hdim T i = T.points i.succ -ᵥ T.points 0 := by
  simp [stdTetrahedronBasis]

/-- Canonical affine equivalence from a $3$-dimensional affine space `P` to `Fin 3 → F` sending
a given tetrahedron `T` to `stdTetrahedron F`. -/
noncomputable def stdTetrahedronEquiv (hdim : Module.finrank F V = 3)
    (T : Affine.Simplex F P 3) : P ≃ᵃ[F] (Fin 3 → F) :=
  (AffineEquiv.vaddConst F (T.points 0)).symm.trans
    (stdTetrahedronBasis hdim T).equivFun.toAffineEquiv

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».stdTetrahedronEquiv`. -/
theorem stdTetrahedronEquiv_def (hdim : Module.finrank F V = 3) (T : Affine.Simplex F P 3) :
    stdTetrahedronEquiv hdim T =
      (AffineEquiv.vaddConst F (T.points 0)).symm.trans
        (stdTetrahedronBasis hdim T).equivFun.toAffineEquiv :=
  rfl

/-- `stdTetrahedronEquiv` sends each vertex `T.points i` to `stdPoints F i`. -/
@[simp, grind =]
theorem stdTetrahedronEquiv_apply_points (hdim : Module.finrank F V = 3)
    (T : Affine.Simplex F P 3) (i : Fin 4) :
    stdTetrahedronEquiv hdim T (T.points i) = stdPoints F i := by
  rw [stdTetrahedronEquiv_def]
  cases i using Fin.cases with
  | zero =>
    simp [stdPoints_zero]
  | succ j =>
    change (stdTetrahedronBasis hdim T).equivFun (T.points j.succ -ᵥ T.points 0) =
      stdPoints F j.succ
    rw [← stdTetrahedronBasis_apply hdim T j, stdPoints_succ]
    ext k
    rw [Module.Basis.equivFun_self, Pi.single_apply]
    by_cases hjk : j = k <;> simp [hjk, Ne.symm]

/-- Pushing `T` forward along `stdTetrahedronEquiv hdim T` yields `stdTetrahedron F`. -/
@[simp]
theorem map_stdTetrahedronEquiv_eq (hdim : Module.finrank F V = 3)
    (T : Affine.Simplex F P 3) :
    T.map (stdTetrahedronEquiv hdim T).toAffineMap (stdTetrahedronEquiv hdim T).injective =
      stdTetrahedron F := by
  refine Affine.Simplex.ext fun i ↦ ?_
  exact stdTetrahedronEquiv_apply_points hdim T i

/-- The inverse of `stdTetrahedronEquiv hdim T` sends `stdPoints F i` to `T.points i`. -/
theorem stdTetrahedronEquiv_symm_stdPoints (hdim : Module.finrank F V = 3)
    (T : Affine.Simplex F P 3) (i : Fin 4) :
    (stdTetrahedronEquiv hdim T).symm (stdPoints F i) = T.points i :=
  (stdTetrahedronEquiv hdim T).symm_apply_eq.mpr (stdTetrahedronEquiv_apply_points hdim T i).symm

end AffineReduction

end StandardSimplex

/-! ### 2. Standard symmetric 3x3 matrix, bilinear form, and invariants -/

section StandardMatrixBase

variable {R : Type*}

/-- The general symmetric $3 \times 3$ matrix `[[a₁, b₃, b₂], [b₃, a₂, b₁], [b₂, b₁, a₃]]`
representing a symmetric bilinear form on `Fin 3 → R`. -/
def stdBilinMatrix (a₁ a₂ a₃ b₁ b₂ b₃ : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then a₁ else if j = 1 then b₃ else b₂
    else if i = 1 then
      if j = 0 then b₃ else if j = 1 then a₂ else b₁
    else
      if j = 0 then b₂ else if j = 1 then b₁ else a₃

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».stdBilinMatrix`. -/
theorem stdBilinMatrix_def (a₁ a₂ a₃ b₁ b₂ b₃ : R) :
    stdBilinMatrix a₁ a₂ a₃ b₁ b₂ b₃ =
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then a₁ else if j = 1 then b₃ else b₂
        else if i = 1 then
          if j = 0 then b₃ else if j = 1 then a₂ else b₁
        else
          if j = 0 then b₂ else if j = 1 then b₁ else a₃ :=
  rfl

/-- Entrywise evaluation of `Papers.«arxiv-1905.12174».stdBilinMatrix`. -/
@[simp, grind =]
theorem stdBilinMatrix_apply (a₁ a₂ a₃ b₁ b₂ b₃ : R) (i j : Fin 3) :
    stdBilinMatrix a₁ a₂ a₃ b₁ b₂ b₃ i j =
      if i = 0 then
        if j = 0 then a₁ else if j = 1 then b₃ else b₂
      else if i = 1 then
        if j = 0 then b₃ else if j = 1 then a₂ else b₁
      else
        if j = 0 then b₂ else if j = 1 then b₁ else a₃ :=
  rfl

/-- Symmetry of `stdBilinMatrix`. -/
theorem isSymm_stdBilinMatrix (a₁ a₂ a₃ b₁ b₂ b₃ : R) :
    (stdBilinMatrix a₁ a₂ a₃ b₁ b₂ b₃).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end StandardMatrixBase

section StandardMatrix

variable {R : Type*} [CommRing R]

/-- The symmetric bilinear form on `Fin 3 → R` induced by `stdBilinMatrix`. -/
def stdBilinForm (a₁ a₂ a₃ b₁ b₂ b₃ : R) : LinearMap.BilinForm R (Fin 3 → R) :=
  (stdBilinMatrix a₁ a₂ a₃ b₁ b₂ b₃).toBilin'

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».stdBilinForm`. -/
theorem stdBilinForm_def (a₁ a₂ a₃ b₁ b₂ b₃ : R) :
    stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃ = (stdBilinMatrix a₁ a₂ a₃ b₁ b₂ b₃).toBilin' :=
  rfl

/-- Coordinate expansion of `Papers.«arxiv-1905.12174».stdBilinForm`. -/
@[simp, grind =]
theorem stdBilinForm_apply (a₁ a₂ a₃ b₁ b₂ b₃ : R) (u v : Fin 3 → R) :
    stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃ u v =
      u 0 * (a₁ * v 0 + b₃ * v 1 + b₂ * v 2) +
        u 1 * (b₃ * v 0 + a₂ * v 1 + b₁ * v 2) +
        u 2 * (b₂ * v 0 + b₁ * v 1 + a₃ * v 2) := by
  rw [stdBilinForm_def, Matrix.toBilin'_apply]
  simp only [Fin.sum_univ_three, stdBilinMatrix_apply, Fin.isValue]
  norm_num
  ring

/-- `stdBilinForm` is symmetric for all parameters `a₁, a₂, a₃, b₁, b₂, b₃`. -/
theorem isSymm_stdBilinForm (a₁ a₂ a₃ b₁ b₂ b₃ : R) :
    (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃).IsSymm := by
  rw [stdBilinForm_def, Matrix.isSymm_toBilin'_iff_isSymm]
  exact isSymm_stdBilinMatrix a₁ a₂ a₃ b₁ b₂ b₃

/-- Every symmetric bilinear form on `Fin 3 → R` equals `stdBilinForm` evaluated on its
standard-basis pairings. -/
theorem stdBilinForm_eq_of_isSymm {B : LinearMap.BilinForm R (Fin 3 → R)} (hB : B.IsSymm) :
    B = stdBilinForm
      (B (Pi.single 0 1) (Pi.single 0 1))
      (B (Pi.single 1 1) (Pi.single 1 1))
      (B (Pi.single 2 1) (Pi.single 2 1))
      (B (Pi.single 1 1) (Pi.single 2 1))
      (B (Pi.single 0 1) (Pi.single 2 1))
      (B (Pi.single 0 1) (Pi.single 1 1)) := by
  nth_rw 1 [← Matrix.toBilin'_toMatrix' B]
  rw [stdBilinForm_def]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [LinearMap.BilinForm.toMatrix'_apply, stdBilinMatrix_apply,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
    exact hB.eq _ _

/-- Opposite-edge quadrance invariant `r₁ = a₂ + a₃ - 2 * b₁`. -/
def stdR₁ (a₂ a₃ b₁ : R) : R :=
  a₂ + a₃ - 2 * b₁

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».stdR₁`. -/
theorem stdR₁_def : (stdR₁ (R := R)) = fun a₂ a₃ b₁ ↦ a₂ + a₃ - 2 * b₁ :=
  rfl

/-- Evaluation formula for `Papers.«arxiv-1905.12174».stdR₁`. -/
@[simp, grind =]
theorem stdR₁_apply (a₂ a₃ b₁ : R) : stdR₁ a₂ a₃ b₁ = a₂ + a₃ - 2 * b₁ :=
  rfl

/-- Opposite-edge quadrance invariant `r₂ = a₁ + a₃ - 2 * b₂`. -/
def stdR₂ (a₁ a₃ b₂ : R) : R :=
  a₁ + a₃ - 2 * b₂

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».stdR₂`. -/
theorem stdR₂_def : (stdR₂ (R := R)) = fun a₁ a₃ b₂ ↦ a₁ + a₃ - 2 * b₂ :=
  rfl

/-- Evaluation formula for `Papers.«arxiv-1905.12174».stdR₂`. -/
@[simp, grind =]
theorem stdR₂_apply (a₁ a₃ b₂ : R) : stdR₂ a₁ a₃ b₂ = a₁ + a₃ - 2 * b₂ :=
  rfl

/-- Opposite-edge quadrance invariant `r₃ = a₁ + a₂ - 2 * b₃`. -/
def stdR₃ (a₁ a₂ b₃ : R) : R :=
  a₁ + a₂ - 2 * b₃

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».stdR₃`. -/
theorem stdR₃_def : (stdR₃ (R := R)) = fun a₁ a₂ b₃ ↦ a₁ + a₂ - 2 * b₃ :=
  rfl

/-- Evaluation formula for `Papers.«arxiv-1905.12174».stdR₃`. -/
@[simp, grind =]
theorem stdR₃_apply (a₁ a₂ b₃ : R) : stdR₃ a₁ a₂ b₃ = a₁ + a₂ - 2 * b₃ :=
  rfl

/-- Determinant `Δ` of `stdBilinMatrix a₁ a₂ a₃ b₁ b₂ b₃`. -/
def stdDelta (a₁ a₂ a₃ b₁ b₂ b₃ : R) : R :=
  (stdBilinMatrix a₁ a₂ a₃ b₁ b₂ b₃).det

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».stdDelta`. -/
theorem stdDelta_def (a₁ a₂ a₃ b₁ b₂ b₃ : R) :
    stdDelta a₁ a₂ a₃ b₁ b₂ b₃ = (stdBilinMatrix a₁ a₂ a₃ b₁ b₂ b₃).det :=
  rfl

/-- Polynomial expansion of `stdDelta`. -/
theorem stdDelta_eq (a₁ a₂ a₃ b₁ b₂ b₃ : R) :
    stdDelta a₁ a₂ a₃ b₁ b₂ b₃ =
      a₁ * a₂ * a₃ + 2 * b₁ * b₂ * b₃ - a₁ * b₁ ^ 2 - a₂ * b₂ ^ 2 - a₃ * b₃ ^ 2 := by
  rw [stdDelta_def, Matrix.det_fin_three]
  simp only [stdBilinMatrix_apply, Fin.isValue]
  norm_num
  ring

/-- Cofactor `α₁ = a₂ * a₃ - b₁ ^ 2` of `stdBilinMatrix`. -/
def stdAlpha₁ (a₂ a₃ b₁ : R) : R :=
  a₂ * a₃ - b₁ ^ 2

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».stdAlpha₁`. -/
theorem stdAlpha₁_def : (stdAlpha₁ (R := R)) = fun a₂ a₃ b₁ ↦ a₂ * a₃ - b₁ ^ 2 :=
  rfl

/-- Evaluation formula for `Papers.«arxiv-1905.12174».stdAlpha₁`. -/
@[simp, grind =]
theorem stdAlpha₁_apply (a₂ a₃ b₁ : R) : stdAlpha₁ a₂ a₃ b₁ = a₂ * a₃ - b₁ ^ 2 :=
  rfl

/-- Cofactor `α₂ = a₁ * a₃ - b₂ ^ 2` of `stdBilinMatrix`. -/
def stdAlpha₂ (a₁ a₃ b₂ : R) : R :=
  a₁ * a₃ - b₂ ^ 2

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».stdAlpha₂`. -/
theorem stdAlpha₂_def : (stdAlpha₂ (R := R)) = fun a₁ a₃ b₂ ↦ a₁ * a₃ - b₂ ^ 2 :=
  rfl

/-- Evaluation formula for `Papers.«arxiv-1905.12174».stdAlpha₂`. -/
@[simp, grind =]
theorem stdAlpha₂_apply (a₁ a₃ b₂ : R) : stdAlpha₂ a₁ a₃ b₂ = a₁ * a₃ - b₂ ^ 2 :=
  rfl

/-- Cofactor `α₃ = a₁ * a₂ - b₃ ^ 2` of `stdBilinMatrix`. -/
def stdAlpha₃ (a₁ a₂ b₃ : R) : R :=
  a₁ * a₂ - b₃ ^ 2

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».stdAlpha₃`. -/
theorem stdAlpha₃_def : (stdAlpha₃ (R := R)) = fun a₁ a₂ b₃ ↦ a₁ * a₂ - b₃ ^ 2 :=
  rfl

/-- Evaluation formula for `Papers.«arxiv-1905.12174».stdAlpha₃`. -/
@[simp, grind =]
theorem stdAlpha₃_apply (a₁ a₂ b₃ : R) : stdAlpha₃ a₁ a₂ b₃ = a₁ * a₂ - b₃ ^ 2 :=
  rfl

/-- Off-diagonal cofactor `β₁ = b₂ * b₃ - a₁ * b₁` of `stdBilinMatrix`. -/
def stdBeta₁ (a₁ b₁ b₂ b₃ : R) : R :=
  b₂ * b₃ - a₁ * b₁

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».stdBeta₁`. -/
theorem stdBeta₁_def : (stdBeta₁ (R := R)) = fun a₁ b₁ b₂ b₃ ↦ b₂ * b₃ - a₁ * b₁ :=
  rfl

/-- Evaluation formula for `Papers.«arxiv-1905.12174».stdBeta₁`. -/
@[simp, grind =]
theorem stdBeta₁_apply (a₁ b₁ b₂ b₃ : R) : stdBeta₁ a₁ b₁ b₂ b₃ = b₂ * b₃ - a₁ * b₁ :=
  rfl

/-- Off-diagonal cofactor `β₂ = b₁ * b₃ - a₂ * b₂` of `stdBilinMatrix`. -/
def stdBeta₂ (a₂ b₁ b₂ b₃ : R) : R :=
  b₁ * b₃ - a₂ * b₂

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».stdBeta₂`. -/
theorem stdBeta₂_def : (stdBeta₂ (R := R)) = fun a₂ b₁ b₂ b₃ ↦ b₁ * b₃ - a₂ * b₂ :=
  rfl

/-- Evaluation formula for `Papers.«arxiv-1905.12174».stdBeta₂`. -/
@[simp, grind =]
theorem stdBeta₂_apply (a₂ b₁ b₂ b₃ : R) : stdBeta₂ a₂ b₁ b₂ b₃ = b₁ * b₃ - a₂ * b₂ :=
  rfl

/-- Off-diagonal cofactor `β₃ = b₁ * b₂ - a₃ * b₃` of `stdBilinMatrix`. -/
def stdBeta₃ (a₃ b₁ b₂ b₃ : R) : R :=
  b₁ * b₂ - a₃ * b₃

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».stdBeta₃`. -/
theorem stdBeta₃_def : (stdBeta₃ (R := R)) = fun a₃ b₁ b₂ b₃ ↦ b₁ * b₂ - a₃ * b₃ :=
  rfl

/-- Evaluation formula for `Papers.«arxiv-1905.12174».stdBeta₃`. -/
@[simp, grind =]
theorem stdBeta₃_apply (a₃ b₁ b₂ b₃ : R) : stdBeta₃ a₃ b₁ b₂ b₃ = b₁ * b₂ - a₃ * b₃ :=
  rfl

/-- Sum of all entries of the adjugate matrix:
`D = α₁ + α₂ + α₃ + 2 * (β₁ + β₂ + β₃)`. -/
def stdD (a₁ a₂ a₃ b₁ b₂ b₃ : R) : R :=
  stdAlpha₁ a₂ a₃ b₁ + stdAlpha₂ a₁ a₃ b₂ + stdAlpha₃ a₁ a₂ b₃ +
    2 * (stdBeta₁ a₁ b₁ b₂ b₃ + stdBeta₂ a₂ b₁ b₂ b₃ + stdBeta₃ a₃ b₁ b₂ b₃)

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».stdD`. -/
theorem stdD_def (a₁ a₂ a₃ b₁ b₂ b₃ : R) :
    stdD a₁ a₂ a₃ b₁ b₂ b₃ =
      stdAlpha₁ a₂ a₃ b₁ + stdAlpha₂ a₁ a₃ b₂ + stdAlpha₃ a₁ a₂ b₃ +
        2 * (stdBeta₁ a₁ b₁ b₂ b₃ + stdBeta₂ a₂ b₁ b₂ b₃ + stdBeta₃ a₃ b₁ b₂ b₃) :=
  rfl

/-- Evaluation formula for `Papers.«arxiv-1905.12174».stdD`. -/
@[simp, grind =]
theorem stdD_apply (a₁ a₂ a₃ b₁ b₂ b₃ : R) :
    stdD a₁ a₂ a₃ b₁ b₂ b₃ =
      (a₂ * a₃ - b₁ ^ 2) + (a₁ * a₃ - b₂ ^ 2) + (a₁ * a₂ - b₃ ^ 2) +
        2 * ((b₂ * b₃ - a₁ * b₁) + (b₁ * b₃ - a₂ * b₂) + (b₁ * b₂ - a₃ * b₃)) :=
  rfl

/-- The adjugate matrix of `stdBilinMatrix a₁ a₂ a₃ b₁ b₂ b₃` is
`stdBilinMatrix α₁ α₂ α₃ β₁ β₂ β₃`. -/
theorem adjugate_stdBilinMatrix (a₁ a₂ a₃ b₁ b₂ b₃ : R) :
    (stdBilinMatrix a₁ a₂ a₃ b₁ b₂ b₃).adjugate =
      stdBilinMatrix (stdAlpha₁ a₂ a₃ b₁) (stdAlpha₂ a₁ a₃ b₂) (stdAlpha₃ a₁ a₂ b₃)
        (stdBeta₁ a₁ b₁ b₂ b₃) (stdBeta₂ a₂ b₁ b₂ b₃) (stdBeta₃ a₃ b₁ b₂ b₃) := by
  ext i j
  rw [Matrix.adjugate_fin_three]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, stdBilinMatrix_apply, stdAlpha₁_apply, stdAlpha₂_apply,
      stdAlpha₃_apply, stdBeta₁_apply, stdBeta₂_apply, stdBeta₃_apply, Fin.isValue] <;>
    norm_num <;>
    ring

/-- Over an integral domain `R`, `stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃` is nondegenerate if and only if
its determinant `stdDelta a₁ a₂ a₃ b₁ b₂ b₃` is nonzero. -/
theorem nondegenerate_stdBilinForm_iff [IsDomain R] (a₁ a₂ a₃ b₁ b₂ b₃ : R) :
    (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃).Nondegenerate ↔ stdDelta a₁ a₂ a₃ b₁ b₂ b₃ ≠ 0 := by
  rw [stdBilinForm_def, stdDelta_def]
  exact LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero

end StandardMatrix

/-! ### 3. Trigonometric quantities of the Standard tetrahedron -/

section StandardQuantities

variable {F : Type*} [Field F]

private lemma four_ne_zero_of_two_ne_zero (h2 : (2 : F) ≠ 0) : (4 : F) ≠ 0 := by
  have h : (4 : F) = (2 : F) ^ 2 := by norm_num
  rw [h]
  exact pow_ne_zero 2 h2

private lemma sixteen_ne_zero_of_two_ne_zero (h2 : (2 : F) ≠ 0) : (16 : F) ≠ 0 := by
  have h : (16 : F) = (2 : F) ^ 4 := by norm_num
  rw [h]
  exact pow_ne_zero 4 h2

private lemma twoFiveSix_ne_zero_of_two_ne_zero (h2 : (2 : F) ≠ 0) : (256 : F) ≠ 0 := by
  have h : (256 : F) = (2 : F) ^ 8 := by norm_num
  rw [h]
  exact pow_ne_zero 8 h2

/-- Edge `(0, 1)` quadrance of the Standard tetrahedron is `a₁`. -/
@[simp]
theorem segQuadrance_stdPoints_01 (a₁ a₂ a₃ b₁ b₂ b₃ : F) :
    segQuadrance (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdPoints F 0) (stdPoints F 1) = a₁ := by
  simp [segQuadrance_def, quadrance_apply, stdPoints_zero, stdPoints_one]

/-- Edge `(0, 2)` quadrance of the Standard tetrahedron is `a₂`. -/
@[simp]
theorem segQuadrance_stdPoints_02 (a₁ a₂ a₃ b₁ b₂ b₃ : F) :
    segQuadrance (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdPoints F 0) (stdPoints F 2) = a₂ := by
  simp [segQuadrance_def, quadrance_apply, stdPoints_zero, stdPoints_two]

/-- Edge `(0, 3)` quadrance of the Standard tetrahedron is `a₃`. -/
@[simp]
theorem segQuadrance_stdPoints_03 (a₁ a₂ a₃ b₁ b₂ b₃ : F) :
    segQuadrance (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdPoints F 0) (stdPoints F 3) = a₃ := by
  simp [segQuadrance_def, quadrance_apply, stdPoints_zero, stdPoints_three]

/-- Edge `(2, 3)` quadrance of the Standard tetrahedron is `stdR₁ a₂ a₃ b₁`. -/
@[simp]
theorem segQuadrance_stdPoints_23 (a₁ a₂ a₃ b₁ b₂ b₃ : F) :
    segQuadrance (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdPoints F 2) (stdPoints F 3) =
      stdR₁ a₂ a₃ b₁ := by
  simp [segQuadrance_def, quadrance_apply, stdPoints_two, stdPoints_three]
  ring

/-- Edge `(1, 3)` quadrance of the Standard tetrahedron is `stdR₂ a₁ a₃ b₂`. -/
@[simp]
theorem segQuadrance_stdPoints_13 (a₁ a₂ a₃ b₁ b₂ b₃ : F) :
    segQuadrance (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdPoints F 1) (stdPoints F 3) =
      stdR₂ a₁ a₃ b₂ := by
  simp [segQuadrance_def, quadrance_apply, stdPoints_one, stdPoints_three]
  ring

/-- Edge `(1, 2)` quadrance of the Standard tetrahedron is `stdR₃ a₁ a₂ b₃`. -/
@[simp]
theorem segQuadrance_stdPoints_12 (a₁ a₂ a₃ b₁ b₂ b₃ : F) :
    segQuadrance (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdPoints F 1) (stdPoints F 2) =
      stdR₃ a₁ a₂ b₃ := by
  simp [segQuadrance_def, quadrance_apply, stdPoints_one, stdPoints_two]
  ring

/-- Face quadrea opposite vertex `0` of the Standard tetrahedron is `4 * stdD`. -/
@[simp]
theorem faceQuadrea_stdTetrahedron_zero (a₁ a₂ a₃ b₁ b₂ b₃ : F) :
    faceQuadrea (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) 0 =
      4 * stdD a₁ a₂ a₃ b₁ b₂ b₃ := by
  rw [faceQuadrea_zero, quadrea_def]
  simp only [stdTetrahedron_points, segQuadrance_stdPoints_12, segQuadrance_stdPoints_13,
    segQuadrance_stdPoints_23, archimedes_apply, stdR₁_apply, stdR₂_apply, stdR₃_apply,
    stdD_apply]
  ring

/-- Face quadrea opposite vertex `1` of the Standard tetrahedron is `4 * stdAlpha₁`. -/
@[simp]
theorem faceQuadrea_stdTetrahedron_one (a₁ a₂ a₃ b₁ b₂ b₃ : F) :
    faceQuadrea (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) 1 =
      4 * stdAlpha₁ a₂ a₃ b₁ := by
  rw [faceQuadrea_one, quadrea_def]
  simp only [stdTetrahedron_points, segQuadrance_stdPoints_02, segQuadrance_stdPoints_03,
    segQuadrance_stdPoints_23, archimedes_apply, stdR₁_apply, stdAlpha₁_apply]
  ring

/-- Face quadrea opposite vertex `2` of the Standard tetrahedron is `4 * stdAlpha₂`. -/
@[simp]
theorem faceQuadrea_stdTetrahedron_two (a₁ a₂ a₃ b₁ b₂ b₃ : F) :
    faceQuadrea (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) 2 =
      4 * stdAlpha₂ a₁ a₃ b₂ := by
  rw [faceQuadrea_two, quadrea_def]
  simp only [stdTetrahedron_points, segQuadrance_stdPoints_01, segQuadrance_stdPoints_03,
    segQuadrance_stdPoints_13, archimedes_apply, stdR₂_apply, stdAlpha₂_apply]
  ring

/-- Face quadrea opposite vertex `3` of the Standard tetrahedron is `4 * stdAlpha₃`. -/
@[simp]
theorem faceQuadrea_stdTetrahedron_three (a₁ a₂ a₃ b₁ b₂ b₃ : F) :
    faceQuadrea (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) 3 =
      4 * stdAlpha₃ a₁ a₂ b₃ := by
  rw [faceQuadrea_three, quadrea_def]
  simp only [stdTetrahedron_points, segQuadrance_stdPoints_01, segQuadrance_stdPoints_02,
    segQuadrance_stdPoints_12, archimedes_apply, stdR₃_apply, stdAlpha₃_apply]
  ring

/-- Quadrume of the Standard tetrahedron is `4 * stdDelta`. -/
@[simp]
theorem tetQuadrume_stdTetrahedron (a₁ a₂ a₃ b₁ b₂ b₃ : F) :
    tetQuadrume (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) =
      4 * stdDelta a₁ a₂ a₃ b₁ b₂ b₃ := by
  rw [tetQuadrume_def]
  simp only [stdTetrahedron_points, segQuadrance_stdPoints_23, segQuadrance_stdPoints_13,
    segQuadrance_stdPoints_12, segQuadrance_stdPoints_01, segQuadrance_stdPoints_02,
    segQuadrance_stdPoints_03, eulerFourPoint_eq, stdR₁_apply, stdR₂_apply, stdR₃_apply]
  rw [stdDelta_eq]
  by_cases h2 : (2 : F) = 0
  · have h4 : (4 : F) = 0 := by
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this, h2, mul_zero]
    simp [h2, h4]
  · field_simp
    ring

/-- The quadrume of the Standard tetrahedron is nonzero whenever `2 ≠ 0` and `stdDelta ≠ 0`. -/
theorem tetQuadrume_ne_zero_of_nondegenerate (h2 : (2 : F) ≠ 0)
    {a₁ a₂ a₃ b₁ b₂ b₃ : F} (hΔ : stdDelta a₁ a₂ a₃ b₁ b₂ b₃ ≠ 0) :
    tetQuadrume (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) ≠ 0 := by
  rw [tetQuadrume_stdTetrahedron]
  exact mul_ne_zero (four_ne_zero_of_two_ne_zero h2) hΔ

private lemma dihedralSpread_stdTetrahedron_aux (h2 : (2 : F) ≠ 0) (q v d₁ d₂ : F) :
    4 * q * (4 * v) / ((4 * d₁) * (4 * d₂)) = q * v / (d₁ * d₂) := by
  have h16 := sixteen_ne_zero_of_two_ne_zero h2
  have hnum : 4 * q * (4 * v) = 16 * (q * v) := by ring
  have hden : (4 * d₁) * (4 * d₂) = 16 * (d₁ * d₂) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ h16]

/-- Dihedral spread along edge `(0, 1)` of the Standard tetrahedron. -/
theorem dihedralSpread_stdTetrahedron_01 (h2 : (2 : F) ≠ 0) (a₁ a₂ a₃ b₁ b₂ b₃ : F) :
    dihedralSpread (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) 0 1 =
      a₁ * stdDelta a₁ a₂ a₃ b₁ b₂ b₃ /
        (stdAlpha₂ a₁ a₃ b₂ * stdAlpha₃ a₁ a₂ b₃) := by
  rw [dihedralSpread_eq _ _ (k := 2) (l := 3) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)]
  simp only [stdTetrahedron_points, segQuadrance_stdPoints_01, tetQuadrume_stdTetrahedron,
    faceQuadrea_stdTetrahedron_two, faceQuadrea_stdTetrahedron_three]
  exact dihedralSpread_stdTetrahedron_aux h2 _ _ _ _

/-- Dihedral spread along edge `(0, 2)` of the Standard tetrahedron. -/
theorem dihedralSpread_stdTetrahedron_02 (h2 : (2 : F) ≠ 0) (a₁ a₂ a₃ b₁ b₂ b₃ : F) :
    dihedralSpread (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) 0 2 =
      a₂ * stdDelta a₁ a₂ a₃ b₁ b₂ b₃ /
        (stdAlpha₁ a₂ a₃ b₁ * stdAlpha₃ a₁ a₂ b₃) := by
  rw [dihedralSpread_eq _ _ (k := 1) (l := 3) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)]
  simp only [stdTetrahedron_points, segQuadrance_stdPoints_02, tetQuadrume_stdTetrahedron,
    faceQuadrea_stdTetrahedron_one, faceQuadrea_stdTetrahedron_three]
  exact dihedralSpread_stdTetrahedron_aux h2 _ _ _ _

/-- Dihedral spread along edge `(0, 3)` of the Standard tetrahedron. -/
theorem dihedralSpread_stdTetrahedron_03 (h2 : (2 : F) ≠ 0) (a₁ a₂ a₃ b₁ b₂ b₃ : F) :
    dihedralSpread (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) 0 3 =
      a₃ * stdDelta a₁ a₂ a₃ b₁ b₂ b₃ /
        (stdAlpha₁ a₂ a₃ b₁ * stdAlpha₂ a₁ a₃ b₂) := by
  rw [dihedralSpread_eq _ _ (k := 1) (l := 2) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)]
  simp only [stdTetrahedron_points, segQuadrance_stdPoints_03, tetQuadrume_stdTetrahedron,
    faceQuadrea_stdTetrahedron_one, faceQuadrea_stdTetrahedron_two]
  exact dihedralSpread_stdTetrahedron_aux h2 _ _ _ _

/-- Dihedral spread along edge `(2, 3)` of the Standard tetrahedron. -/
theorem dihedralSpread_stdTetrahedron_23 (h2 : (2 : F) ≠ 0) (a₁ a₂ a₃ b₁ b₂ b₃ : F) :
    dihedralSpread (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) 2 3 =
      stdR₁ a₂ a₃ b₁ * stdDelta a₁ a₂ a₃ b₁ b₂ b₃ /
        (stdAlpha₁ a₂ a₃ b₁ * stdD a₁ a₂ a₃ b₁ b₂ b₃) := by
  rw [dihedralSpread_eq _ _ (k := 0) (l := 1) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)]
  simp only [stdTetrahedron_points, segQuadrance_stdPoints_23, tetQuadrume_stdTetrahedron,
    faceQuadrea_stdTetrahedron_zero, faceQuadrea_stdTetrahedron_one]
  rw [mul_comm (4 * stdD a₁ a₂ a₃ b₁ b₂ b₃) (4 * stdAlpha₁ a₂ a₃ b₁)]
  exact dihedralSpread_stdTetrahedron_aux h2 _ _ _ _

/-- Dihedral spread along edge `(1, 3)` of the Standard tetrahedron. -/
theorem dihedralSpread_stdTetrahedron_13 (h2 : (2 : F) ≠ 0) (a₁ a₂ a₃ b₁ b₂ b₃ : F) :
    dihedralSpread (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) 1 3 =
      stdR₂ a₁ a₃ b₂ * stdDelta a₁ a₂ a₃ b₁ b₂ b₃ /
        (stdAlpha₂ a₁ a₃ b₂ * stdD a₁ a₂ a₃ b₁ b₂ b₃) := by
  rw [dihedralSpread_eq _ _ (k := 0) (l := 2) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)]
  simp only [stdTetrahedron_points, segQuadrance_stdPoints_13, tetQuadrume_stdTetrahedron,
    faceQuadrea_stdTetrahedron_zero, faceQuadrea_stdTetrahedron_two]
  rw [mul_comm (4 * stdD a₁ a₂ a₃ b₁ b₂ b₃) (4 * stdAlpha₂ a₁ a₃ b₂)]
  exact dihedralSpread_stdTetrahedron_aux h2 _ _ _ _

/-- Dihedral spread along edge `(1, 2)` of the Standard tetrahedron. -/
theorem dihedralSpread_stdTetrahedron_12 (h2 : (2 : F) ≠ 0) (a₁ a₂ a₃ b₁ b₂ b₃ : F) :
    dihedralSpread (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) 1 2 =
      stdR₃ a₁ a₂ b₃ * stdDelta a₁ a₂ a₃ b₁ b₂ b₃ /
        (stdAlpha₃ a₁ a₂ b₃ * stdD a₁ a₂ a₃ b₁ b₂ b₃) := by
  rw [dihedralSpread_eq _ _ (k := 0) (l := 3) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)]
  simp only [stdTetrahedron_points, segQuadrance_stdPoints_12, tetQuadrume_stdTetrahedron,
    faceQuadrea_stdTetrahedron_zero, faceQuadrea_stdTetrahedron_three]
  rw [mul_comm (4 * stdD a₁ a₂ a₃ b₁ b₂ b₃) (4 * stdAlpha₃ a₁ a₂ b₃)]
  exact dihedralSpread_stdTetrahedron_aux h2 _ _ _ _

end StandardQuantities

/-! ### 4. Standard B-circumcentre and B-circumquadrance -/

section StandardCircumcenter

open scoped Matrix

variable {F : Type*} [Field F]

/-- The $B$-circumcentre of the Standard tetrahedron for `stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃`. -/
def stdCircumcenter (a₁ a₂ a₃ b₁ b₂ b₃ : F) : Fin 3 → F :=
  let Δ := stdDelta a₁ a₂ a₃ b₁ b₂ b₃
  let α₁ := stdAlpha₁ a₂ a₃ b₁
  let α₂ := stdAlpha₂ a₁ a₃ b₂
  let α₃ := stdAlpha₃ a₁ a₂ b₃
  let β₁ := stdBeta₁ a₁ b₁ b₂ b₃
  let β₂ := stdBeta₂ a₂ b₁ b₂ b₃
  let β₃ := stdBeta₃ a₃ b₁ b₂ b₃
  fun i ↦
    (if i = 0 then α₁ * a₁ + β₃ * a₂ + β₂ * a₃
     else if i = 1 then β₃ * a₁ + α₂ * a₂ + β₁ * a₃
     else β₂ * a₁ + β₁ * a₂ + α₃ * a₃) / (2 * Δ)

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».stdCircumcenter`. -/
theorem stdCircumcenter_def (a₁ a₂ a₃ b₁ b₂ b₃ : F) :
    stdCircumcenter a₁ a₂ a₃ b₁ b₂ b₃ =
      fun i ↦
        (if i = 0 then
          stdAlpha₁ a₂ a₃ b₁ * a₁ + stdBeta₃ a₃ b₁ b₂ b₃ * a₂ + stdBeta₂ a₂ b₁ b₂ b₃ * a₃
         else if i = 1 then
          stdBeta₃ a₃ b₁ b₂ b₃ * a₁ + stdAlpha₂ a₁ a₃ b₂ * a₂ + stdBeta₁ a₁ b₁ b₂ b₃ * a₃
         else
          stdBeta₂ a₂ b₁ b₂ b₃ * a₁ + stdBeta₁ a₁ b₁ b₂ b₃ * a₂ + stdAlpha₃ a₁ a₂ b₃ * a₃) /
          (2 * stdDelta a₁ a₂ a₃ b₁ b₂ b₃) :=
  rfl

/-- Coordinatewise evaluation of `Papers.«arxiv-1905.12174».stdCircumcenter`. -/
@[simp, grind =]
theorem stdCircumcenter_apply (a₁ a₂ a₃ b₁ b₂ b₃ : F) (i : Fin 3) :
    stdCircumcenter a₁ a₂ a₃ b₁ b₂ b₃ i =
      (if i = 0 then
        stdAlpha₁ a₂ a₃ b₁ * a₁ + stdBeta₃ a₃ b₁ b₂ b₃ * a₂ + stdBeta₂ a₂ b₁ b₂ b₃ * a₃
       else if i = 1 then
        stdBeta₃ a₃ b₁ b₂ b₃ * a₁ + stdAlpha₂ a₁ a₃ b₂ * a₂ + stdBeta₁ a₁ b₁ b₂ b₃ * a₃
       else
        stdBeta₂ a₂ b₁ b₂ b₃ * a₁ + stdBeta₁ a₁ b₁ b₂ b₃ * a₂ + stdAlpha₃ a₁ a₂ b₃ * a₃) /
        (2 * stdDelta a₁ a₂ a₃ b₁ b₂ b₃) :=
  rfl

/-- First coordinate of `Papers.«arxiv-1905.12174».stdCircumcenter`. -/
theorem stdCircumcenter_zero (a₁ a₂ a₃ b₁ b₂ b₃ : F) :
    stdCircumcenter a₁ a₂ a₃ b₁ b₂ b₃ 0 =
      (stdAlpha₁ a₂ a₃ b₁ * a₁ + stdBeta₃ a₃ b₁ b₂ b₃ * a₂ + stdBeta₂ a₂ b₁ b₂ b₃ * a₃) /
        (2 * stdDelta a₁ a₂ a₃ b₁ b₂ b₃) := by
  simp

/-- Second coordinate of `Papers.«arxiv-1905.12174».stdCircumcenter`. -/
theorem stdCircumcenter_one (a₁ a₂ a₃ b₁ b₂ b₃ : F) :
    stdCircumcenter a₁ a₂ a₃ b₁ b₂ b₃ 1 =
      (stdBeta₃ a₃ b₁ b₂ b₃ * a₁ + stdAlpha₂ a₁ a₃ b₂ * a₂ + stdBeta₁ a₁ b₁ b₂ b₃ * a₃) /
        (2 * stdDelta a₁ a₂ a₃ b₁ b₂ b₃) := by
  simp

/-- Third coordinate of `Papers.«arxiv-1905.12174».stdCircumcenter`. -/
theorem stdCircumcenter_two (a₁ a₂ a₃ b₁ b₂ b₃ : F) :
    stdCircumcenter a₁ a₂ a₃ b₁ b₂ b₃ 2 =
      (stdBeta₂ a₂ b₁ b₂ b₃ * a₁ + stdBeta₁ a₁ b₁ b₂ b₃ * a₂ + stdAlpha₃ a₁ a₂ b₃ * a₃) /
        (2 * stdDelta a₁ a₂ a₃ b₁ b₂ b₃) := by
  simp

private lemma stdBilinMatrix_mulVec_stdCircumcenter (h2 : (2 : F) ≠ 0)
    {a₁ a₂ a₃ b₁ b₂ b₃ : F} (hΔ : stdDelta a₁ a₂ a₃ b₁ b₂ b₃ ≠ 0) :
    stdBilinMatrix a₁ a₂ a₃ b₁ b₂ b₃ *ᵥ stdCircumcenter a₁ a₂ a₃ b₁ b₂ b₃ =
      fun k : Fin 3 ↦ (2 : F)⁻¹ * (if k = 0 then a₁ else if k = 1 then a₂ else a₃) := by
  ext k
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, stdBilinMatrix_apply,
    stdCircumcenter_zero, stdCircumcenter_one, stdCircumcenter_two,
    stdAlpha₁_apply, stdAlpha₂_apply, stdAlpha₃_apply,
    stdBeta₁_apply, stdBeta₂_apply, stdBeta₃_apply, Fin.isValue]
  fin_cases k <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      field_simp
      rw [stdDelta_eq]
      ring

private lemma stdBilinForm_single_stdCircumcenter (h2 : (2 : F) ≠ 0)
    {a₁ a₂ a₃ b₁ b₂ b₃ : F} (hΔ : stdDelta a₁ a₂ a₃ b₁ b₂ b₃ ≠ 0) (k : Fin 3) :
    stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃ (Pi.single k 1) (stdCircumcenter a₁ a₂ a₃ b₁ b₂ b₃) =
      (2 : F)⁻¹ * (if k = 0 then a₁ else if k = 1 then a₂ else a₃) := by
  have hmul := congrFun (stdBilinMatrix_mulVec_stdCircumcenter h2 hΔ) k
  rw [stdBilinForm_def, Matrix.toBilin'_apply']
  simpa only [single_one_dotProduct] using hmul

/-- The $B$-circumquadrance of the Standard tetrahedron for `stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃`. -/
def stdCircumquadrance (a₁ a₂ a₃ b₁ b₂ b₃ : F) : F :=
  quadrance (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdCircumcenter a₁ a₂ a₃ b₁ b₂ b₃)

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».stdCircumquadrance`. -/
theorem stdCircumquadrance_def (a₁ a₂ a₃ b₁ b₂ b₃ : F) :
    stdCircumquadrance a₁ a₂ a₃ b₁ b₂ b₃ =
      quadrance (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdCircumcenter a₁ a₂ a₃ b₁ b₂ b₃) :=
  rfl

/-- Every vertex of the Standard tetrahedron has segment quadrance `stdCircumquadrance` from
`stdCircumcenter` when `2 ≠ 0` and `stdDelta ≠ 0`. -/
theorem segQuadrance_stdCircumcenter_stdPoints (h2 : (2 : F) ≠ 0)
    {a₁ a₂ a₃ b₁ b₂ b₃ : F} (hΔ : stdDelta a₁ a₂ a₃ b₁ b₂ b₃ ≠ 0) (i : Fin 4) :
    segQuadrance (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃)
        (stdCircumcenter a₁ a₂ a₃ b₁ b₂ b₃) (stdPoints F i) =
      stdCircumquadrance a₁ a₂ a₃ b₁ b₂ b₃ := by
  rw [segQuadrance_def, stdCircumquadrance_def]
  cases i using Fin.cases with
  | zero =>
    rw [stdPoints_zero, vsub_eq_sub, zero_sub, quadrance_neg]
  | succ k =>
    rw [stdPoints_succ, vsub_eq_sub, quadrance_sub (isSymm_stdBilinForm _ _ _ _ _ _)]
    rw [stdBilinForm_single_stdCircumcenter h2 hΔ k]
    have hq : quadrance (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (Pi.single k 1) =
        (if k = 0 then a₁ else if k = 1 then a₂ else a₃) := by
      fin_cases k <;> simp [quadrance_apply]
    rw [hq]
    field_simp
    ring

/-- The point `stdCircumcenter` lies on every $B$-midplane of the Standard tetrahedron
when `2 ≠ 0` and `stdDelta ≠ 0`. -/
theorem stdCircumcenter_mem_midplane (h2 : (2 : F) ≠ 0)
    {a₁ a₂ a₃ b₁ b₂ b₃ : F} (hΔ : stdDelta a₁ a₂ a₃ b₁ b₂ b₃ ≠ 0) (i j : Fin 4) :
    stdCircumcenter a₁ a₂ a₃ b₁ b₂ b₃ ∈
      midplane (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdPoints F i) (stdPoints F j) := by
  rw [mem_midplane_iff_quadrance_eq h2 (isSymm_stdBilinForm _ _ _ _ _ _)]
  have hi := segQuadrance_stdCircumcenter_stdPoints h2 hΔ i
  have hj := segQuadrance_stdCircumcenter_stdPoints h2 hΔ j
  rw [segQuadrance_def] at hi hj
  rw [hi, hj]

/-- Uniqueness and existence of the common intersection point of all six $B$-midplanes of the
Standard tetrahedron when `2 ≠ 0` and `stdDelta ≠ 0`. -/
theorem existsUnique_mem_midplane_stdTetrahedron (h2 : (2 : F) ≠ 0)
    {a₁ a₂ a₃ b₁ b₂ b₃ : F} (hΔ : stdDelta a₁ a₂ a₃ b₁ b₂ b₃ ≠ 0) :
    ∃! C : Fin 3 → F, ∀ i j : Fin 4, i < j →
      C ∈ midplane (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃)
        ((stdTetrahedron F).points i) ((stdTetrahedron F).points j) := by
  refine ⟨stdCircumcenter a₁ a₂ a₃ b₁ b₂ b₃, ?_, ?_⟩
  · intro i j _
    simpa only [stdTetrahedron_points] using stdCircumcenter_mem_midplane h2 hΔ i j
  · intro C hC
    have hmul : stdBilinMatrix a₁ a₂ a₃ b₁ b₂ b₃ *ᵥ C =
        stdBilinMatrix a₁ a₂ a₃ b₁ b₂ b₃ *ᵥ stdCircumcenter a₁ a₂ a₃ b₁ b₂ b₃ := by
      rw [stdBilinMatrix_mulVec_stdCircumcenter h2 hΔ]
      ext k
      have hk : C ∈ midplane (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃)
          (stdPoints F 0) (stdPoints F k.succ) := by
        simpa only [stdTetrahedron_points] using hC 0 k.succ (Fin.succ_pos k)
      rw [mem_midplane_iff_quadrance_eq h2 (isSymm_stdBilinForm _ _ _ _ _ _),
        stdPoints_zero, stdPoints_succ, vsub_eq_sub, vsub_eq_sub, zero_sub, quadrance_neg,
        quadrance_sub (isSymm_stdBilinForm _ _ _ _ _ _)] at hk
      have hsingle : quadrance (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (Pi.single k 1) =
          (if k = 0 then a₁ else if k = 1 then a₂ else a₃) := by
        fin_cases k <;> simp [quadrance_apply]
      have hB : stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃ (Pi.single k 1) C =
          (stdBilinMatrix a₁ a₂ a₃ b₁ b₂ b₃ *ᵥ C) k := by
        rw [stdBilinForm_def, Matrix.toBilin'_apply', single_one_dotProduct]
      rw [hsingle, hB] at hk
      have heq : 2 * (stdBilinMatrix a₁ a₂ a₃ b₁ b₂ b₃ *ᵥ C) k =
          (if k = 0 then a₁ else if k = 1 then a₂ else a₃) := by
        have hsub : (if k = 0 then a₁ else if k = 1 then a₂ else a₃) -
            2 * (stdBilinMatrix a₁ a₂ a₃ b₁ b₂ b₃ *ᵥ C) k = 0 := by
          calc
            _ = (if k = 0 then a₁ else if k = 1 then a₂ else a₃) +
                  quadrance (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) C -
                  2 * (stdBilinMatrix a₁ a₂ a₃ b₁ b₂ b₃ *ᵥ C) k -
                  quadrance (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) C := by ring
            _ = 0 := sub_eq_zero.mpr hk
        exact (sub_eq_zero.mp hsub).symm
      rw [← heq, inv_mul_cancel_left₀ h2]
    exact Matrix.mulVec_injective_of_det_ne_zero (by rwa [← stdDelta_def]) hmul

/-- Explicit formula for `stdCircumquadrance` in terms of
`archimedes (a₁ * b₁) (a₂ * b₂) (a₃ * b₃)`. -/
theorem stdCircumquadrance_eq (h2 : (2 : F) ≠ 0)
    {a₁ a₂ a₃ b₁ b₂ b₃ : F} (hΔ : stdDelta a₁ a₂ a₃ b₁ b₂ b₃ ≠ 0) :
    stdCircumquadrance a₁ a₂ a₃ b₁ b₂ b₃ =
      (archimedes (a₁ * b₁) (a₂ * b₂) (a₃ * b₃) +
        a₁ * a₂ * a₃ * (a₁ + a₂ + a₃ - 2 * b₁ - 2 * b₂ - 2 * b₃)) /
        (4 * stdDelta a₁ a₂ a₃ b₁ b₂ b₃) := by
  have h4 := four_ne_zero_of_two_ne_zero h2
  rw [stdCircumquadrance_def, quadrance_apply, stdBilinForm_apply]
  simp only [stdCircumcenter_zero, stdCircumcenter_one, stdCircumcenter_two,
    stdAlpha₁_apply, stdAlpha₂_apply, stdAlpha₃_apply,
    stdBeta₁_apply, stdBeta₂_apply, stdBeta₃_apply, archimedes_apply]
  field_simp
  rw [stdDelta_eq]
  ring

/-- Crelle-type formula for `stdCircumquadrance` in terms of
`archimedes (a₁ * r₁) (a₂ * r₂) (a₃ * r₃)`. -/
theorem stdCircumquadrance_eq_archimedes (h2 : (2 : F) ≠ 0)
    {a₁ a₂ a₃ b₁ b₂ b₃ : F} (hΔ : stdDelta a₁ a₂ a₃ b₁ b₂ b₃ ≠ 0) :
    stdCircumquadrance a₁ a₂ a₃ b₁ b₂ b₃ =
      archimedes (a₁ * stdR₁ a₂ a₃ b₁) (a₂ * stdR₂ a₁ a₃ b₂) (a₃ * stdR₃ a₁ a₂ b₃) /
        (16 * stdDelta a₁ a₂ a₃ b₁ b₂ b₃) := by
  have h4 := four_ne_zero_of_two_ne_zero h2
  have h16 := sixteen_ne_zero_of_two_ne_zero h2
  rw [stdCircumquadrance_eq h2 hΔ]
  simp only [archimedes_apply, stdR₁_apply, stdR₂_apply, stdR₃_apply]
  field_simp
  ring

/-- Counterexample over `ℚ` showing that replacing `a₁ + a₂ + a₃ - 2 * (b₁ + b₂ + b₃)` by
`stdD - 4 * (b₁ + b₂ + b₃)` in the Standard $B$-circumquadrance formula yields `5 / 4 ≠ 1`
for the nondegenerate diagonal form `(a₁, a₂, a₃, b₁, b₂, b₃) = (2, 1, 1, 0, 0, 0)`. -/
theorem stdCircumquadrance_line524_counterexample :
    (stdBilinForm (2 : ℚ) 1 1 0 0 0).Nondegenerate ∧
    (archimedes ((2 : ℚ) * 0) (1 * 0) (1 * 0) +
      2 * 1 * 1 * (stdD 2 1 1 0 0 0 - 4 * (0 + 0 + 0))) /
        (4 * stdDelta 2 1 1 0 0 0) = 5 / 4 ∧
    stdCircumquadrance (2 : ℚ) 1 1 0 0 0 = 1 ∧
    (archimedes ((2 : ℚ) * 0) (1 * 0) (1 * 0) +
      2 * 1 * 1 * (stdD 2 1 1 0 0 0 - 4 * (0 + 0 + 0))) /
        (4 * stdDelta 2 1 1 0 0 0) ≠
      stdCircumquadrance (2 : ℚ) 1 1 0 0 0 := by
  have hΔ : stdDelta (2 : ℚ) 1 1 0 0 0 = 2 := by
    rw [stdDelta_eq]
    norm_num
  have hnd : (stdBilinForm (2 : ℚ) 1 1 0 0 0).Nondegenerate := by
    rw [nondegenerate_stdBilinForm_iff, hΔ]
    norm_num
  have h54 : (archimedes ((2 : ℚ) * 0) (1 * 0) (1 * 0) +
      2 * 1 * 1 * (stdD 2 1 1 0 0 0 - 4 * (0 + 0 + 0))) /
        (4 * stdDelta 2 1 1 0 0 0) = 5 / 4 := by
    rw [hΔ]
    simp only [archimedes_apply, stdD_apply]
    norm_num
  have h1 : stdCircumquadrance (2 : ℚ) 1 1 0 0 0 = 1 := by
    rw [stdCircumquadrance_eq (by norm_num) (by rw [hΔ]; norm_num), hΔ]
    simp only [archimedes_apply]
    norm_num
  refine ⟨hnd, h54, h1, ?_⟩
  rw [h54, h1]
  norm_num

end StandardCircumcenter

/-! ### 5. Main rational trigonometric identities on the Standard tetrahedron -/

section StandardMainIdentities

variable {F : Type*} [Field F]

/-- Evaluation of `quadrancePairingArchimedes` on the Standard tetrahedron. -/
theorem quadrancePairingArchimedes_stdTetrahedron (a₁ a₂ a₃ b₁ b₂ b₃ : F) :
    quadrancePairingArchimedes (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) =
      archimedes (a₁ * stdR₁ a₂ a₃ b₁) (a₂ * stdR₂ a₁ a₃ b₂) (a₃ * stdR₃ a₁ a₂ b₃) := by
  rw [quadrancePairingArchimedes_def]
  simp only [stdTetrahedron_points, segQuadrance_stdPoints_01, segQuadrance_stdPoints_23,
    segQuadrance_stdPoints_02, segQuadrance_stdPoints_13, segQuadrance_stdPoints_03,
    segQuadrance_stdPoints_12]

/-- Crelle's circumquadrance formula on the Standard tetrahedron:
`4 * V * R = N`. -/
theorem std_crelle_circumquadrance (h2 : (2 : F) ≠ 0)
    {a₁ a₂ a₃ b₁ b₂ b₃ : F} (hΔ : stdDelta a₁ a₂ a₃ b₁ b₂ b₃ ≠ 0) :
    4 * tetQuadrume (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) *
        stdCircumquadrance a₁ a₂ a₃ b₁ b₂ b₃ =
      quadrancePairingArchimedes (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) := by
  have h16 := sixteen_ne_zero_of_two_ne_zero h2
  rw [tetQuadrume_stdTetrahedron, stdCircumquadrance_eq_archimedes h2 hΔ,
    quadrancePairingArchimedes_stdTetrahedron]
  field_simp
  ring

/-- Circumquadrance dihedral spread identity on the Standard tetrahedron:
`(A₀ * A₁ * A₂ * A₃) ^ 2 * M = 1024 * V ^ 5 * R`. -/
theorem std_quadreas_sq_mul_spreadDet4_eq (h2 : (2 : F) ≠ 0)
    {a₁ a₂ a₃ b₁ b₂ b₃ : F} (hΔ : stdDelta a₁ a₂ a₃ b₁ b₂ b₃ ≠ 0)
    (hα₁ : stdAlpha₁ a₂ a₃ b₁ ≠ 0) (hα₂ : stdAlpha₂ a₁ a₃ b₂ ≠ 0)
    (hα₃ : stdAlpha₃ a₁ a₂ b₃ ≠ 0) (hD : stdD a₁ a₂ a₃ b₁ b₂ b₃ ≠ 0) :
    (faceQuadrea (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) 0 *
      faceQuadrea (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) 1 *
      faceQuadrea (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) 2 *
      faceQuadrea (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) 3) ^ 2 *
      tetSpreadDet4 (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) =
      1024 * tetQuadrume (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) ^ 5 *
        stdCircumquadrance a₁ a₂ a₃ b₁ b₂ b₃ := by
  have h16 := sixteen_ne_zero_of_two_ne_zero h2
  set Δ := stdDelta a₁ a₂ a₃ b₁ b₂ b₃
  set α₁ := stdAlpha₁ a₂ a₃ b₁
  set α₂ := stdAlpha₂ a₁ a₃ b₂
  set α₃ := stdAlpha₃ a₁ a₂ b₃
  set D := stdD a₁ a₂ a₃ b₁ b₂ b₃
  set r₁ := stdR₁ a₂ a₃ b₁
  set r₂ := stdR₂ a₁ a₃ b₂
  set r₃ := stdR₃ a₁ a₂ b₃
  set k : F := Δ ^ 2 / (α₁ * α₂ * α₃ * D)
  have hM : tetSpreadDet4 (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) =
      k ^ 2 * archimedes (a₁ * r₁) (a₂ * r₂) (a₃ * r₃) := by
    rw [tetSpreadDet4_def, spreadDet4_eq_archimedes,
      dihedralSpread_stdTetrahedron_01 h2, dihedralSpread_stdTetrahedron_23 h2,
      dihedralSpread_stdTetrahedron_02 h2, dihedralSpread_stdTetrahedron_13 h2,
      dihedralSpread_stdTetrahedron_03 h2, dihedralSpread_stdTetrahedron_12 h2]
    have hp1 : (a₁ * Δ / (α₂ * α₃)) * (r₁ * Δ / (α₁ * D)) = k * (a₁ * r₁) := by
      dsimp [k]; ring
    have hp2 : (a₂ * Δ / (α₁ * α₃)) * (r₂ * Δ / (α₂ * D)) = k * (a₂ * r₂) := by
      dsimp [k]; ring
    have hp3 : (a₃ * Δ / (α₁ * α₂)) * (r₃ * Δ / (α₃ * D)) = k * (a₃ * r₃) := by
      dsimp [k]; ring
    rw [hp1, hp2, hp3, archimedes_smul]
  have hA : (faceQuadrea (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) 0 *
      faceQuadrea (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) 1 *
      faceQuadrea (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) 2 *
      faceQuadrea (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) 3) ^ 2 =
      65536 * (α₁ * α₂ * α₃ * D) ^ 2 := by
    simp only [faceQuadrea_stdTetrahedron_zero, faceQuadrea_stdTetrahedron_one,
      faceQuadrea_stdTetrahedron_two, faceQuadrea_stdTetrahedron_three]
    change (4 * D * (4 * α₁) * (4 * α₂) * (4 * α₃)) ^ 2 = 65536 * (α₁ * α₂ * α₃ * D) ^ 2
    ring
  rw [hA, hM, tetQuadrume_stdTetrahedron, stdCircumquadrance_eq_archimedes h2 hΔ]
  change 65536 * (α₁ * α₂ * α₃ * D) ^ 2 *
      ((Δ ^ 2 / (α₁ * α₂ * α₃ * D)) ^ 2 * archimedes (a₁ * r₁) (a₂ * r₂) (a₃ * r₃)) =
      1024 * (4 * Δ) ^ 5 * (archimedes (a₁ * r₁) (a₂ * r₂) (a₃ * r₃) / (16 * Δ))
  field_simp
  ring

/-- Alternative form of the circumquadrance dihedral spread identity on the Standard tetrahedron:
`(A₀ * A₁ * A₂ * A₃) ^ 2 * M = 256 * V ^ 4 * N`. -/
theorem std_quadreas_sq_mul_spreadDet4_eq_mul_archimedes (h2 : (2 : F) ≠ 0)
    {a₁ a₂ a₃ b₁ b₂ b₃ : F} (hΔ : stdDelta a₁ a₂ a₃ b₁ b₂ b₃ ≠ 0)
    (hα₁ : stdAlpha₁ a₂ a₃ b₁ ≠ 0) (hα₂ : stdAlpha₂ a₁ a₃ b₂ ≠ 0)
    (hα₃ : stdAlpha₃ a₁ a₂ b₃ ≠ 0) (hD : stdD a₁ a₂ a₃ b₁ b₂ b₃ ≠ 0) :
    (faceQuadrea (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) 0 *
      faceQuadrea (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) 1 *
      faceQuadrea (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) 2 *
      faceQuadrea (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) 3) ^ 2 *
      tetSpreadDet4 (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) =
      256 * tetQuadrume (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) ^ 4 *
        quadrancePairingArchimedes (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) := by
  rw [std_quadreas_sq_mul_spreadDet4_eq h2 hΔ hα₁ hα₂ hα₃ hD]
  have hcrelle := std_crelle_circumquadrance (F := F) h2 hΔ
  calc
    1024 * tetQuadrume (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) ^ 5 *
        stdCircumquadrance a₁ a₂ a₃ b₁ b₂ b₃ =
        256 * tetQuadrume (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) ^ 4 *
          (4 * tetQuadrume (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) *
            stdCircumquadrance a₁ a₂ a₃ b₁ b₂ b₃) := by ring
    _ = 256 * tetQuadrume (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) ^ 4 *
          quadrancePairingArchimedes (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) := by
      rw [hcrelle]

private lemma std_dihedralSpread_pair_div_aux (h2 : (2 : F) ≠ 0)
    {a₁ a₂ a₃ b₁ b₂ b₃ : F} (hα₁ : stdAlpha₁ a₂ a₃ b₁ ≠ 0) (hα₂ : stdAlpha₂ a₁ a₃ b₂ ≠ 0)
    (hα₃ : stdAlpha₃ a₁ a₂ b₃ ≠ 0) (hD : stdD a₁ a₂ a₃ b₁ b₂ b₃ ≠ 0)
    {x₁ x₂ d₁ d₂ d₃ d₄ : F}
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0)
    (hd : d₁ * d₂ * (d₃ * d₄) =
      stdAlpha₁ a₂ a₃ b₁ * stdAlpha₂ a₁ a₃ b₂ * stdAlpha₃ a₁ a₂ b₃ * stdD a₁ a₂ a₃ b₁ b₂ b₃) :
    ((x₁ * stdDelta a₁ a₂ a₃ b₁ b₂ b₃ / (d₁ * d₂)) *
        (x₂ * stdDelta a₁ a₂ a₃ b₁ b₂ b₃ / (d₃ * d₄))) / (x₁ * x₂) =
      richardsonNumber (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) := by
  have h256 := twoFiveSix_ne_zero_of_two_ne_zero h2
  rw [richardsonNumber_def]
  simp only [tetQuadrume_stdTetrahedron, faceQuadrea_stdTetrahedron_zero,
    faceQuadrea_stdTetrahedron_one, faceQuadrea_stdTetrahedron_two,
    faceQuadrea_stdTetrahedron_three]
  rw [div_mul_div_comm, hd]
  have hnum : 16 * (4 * stdDelta a₁ a₂ a₃ b₁ b₂ b₃) ^ 2 =
      256 * stdDelta a₁ a₂ a₃ b₁ b₂ b₃ ^ 2 := by ring
  have hden : 4 * stdD a₁ a₂ a₃ b₁ b₂ b₃ * (4 * stdAlpha₁ a₂ a₃ b₁) *
      (4 * stdAlpha₂ a₁ a₃ b₂) * (4 * stdAlpha₃ a₁ a₂ b₃) =
      256 * (stdAlpha₁ a₂ a₃ b₁ * stdAlpha₂ a₁ a₃ b₂ * stdAlpha₃ a₁ a₂ b₃ *
        stdD a₁ a₂ a₃ b₁ b₂ b₃) := by ring
  rw [hnum, hden]
  field_simp

/-- Dihedral spread ratio theorem on the Standard tetrahedron: each opposite-edge spread-product to
quadrance-product ratio equals the Richardson number. -/
theorem std_dihedralSpread_mul_div_quadrance_mul_eq (h2 : (2 : F) ≠ 0)
    {a₁ a₂ a₃ b₁ b₂ b₃ : F}
    (hα₁ : stdAlpha₁ a₂ a₃ b₁ ≠ 0) (hα₂ : stdAlpha₂ a₁ a₃ b₂ ≠ 0)
    (hα₃ : stdAlpha₃ a₁ a₂ b₃ ≠ 0) (hD : stdD a₁ a₂ a₃ b₁ b₂ b₃ ≠ 0)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0)
    (hr₁ : stdR₁ a₂ a₃ b₁ ≠ 0) (hr₂ : stdR₂ a₁ a₃ b₂ ≠ 0) (hr₃ : stdR₃ a₁ a₂ b₃ ≠ 0) :
    (dihedralSpread (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) 0 1 *
        dihedralSpread (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) 2 3) /
        (segQuadrance (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃)
            ((stdTetrahedron F).points 0) ((stdTetrahedron F).points 1) *
          segQuadrance (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃)
            ((stdTetrahedron F).points 2) ((stdTetrahedron F).points 3)) =
      richardsonNumber (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) ∧
    (dihedralSpread (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) 0 2 *
        dihedralSpread (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) 1 3) /
        (segQuadrance (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃)
            ((stdTetrahedron F).points 0) ((stdTetrahedron F).points 2) *
          segQuadrance (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃)
            ((stdTetrahedron F).points 1) ((stdTetrahedron F).points 3)) =
      richardsonNumber (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) ∧
    (dihedralSpread (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) 0 3 *
        dihedralSpread (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) 1 2) /
        (segQuadrance (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃)
            ((stdTetrahedron F).points 0) ((stdTetrahedron F).points 3) *
          segQuadrance (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃)
            ((stdTetrahedron F).points 1) ((stdTetrahedron F).points 2)) =
      richardsonNumber (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [stdTetrahedron_points, segQuadrance_stdPoints_01, segQuadrance_stdPoints_23,
      dihedralSpread_stdTetrahedron_01 h2, dihedralSpread_stdTetrahedron_23 h2]
    exact std_dihedralSpread_pair_div_aux h2 hα₁ hα₂ hα₃ hD ha₁ hr₁ (by ring)
  · simp only [stdTetrahedron_points, segQuadrance_stdPoints_02, segQuadrance_stdPoints_13,
      dihedralSpread_stdTetrahedron_02 h2, dihedralSpread_stdTetrahedron_13 h2]
    exact std_dihedralSpread_pair_div_aux h2 hα₁ hα₂ hα₃ hD ha₂ hr₂ (by ring)
  · simp only [stdTetrahedron_points, segQuadrance_stdPoints_03, segQuadrance_stdPoints_12,
      dihedralSpread_stdTetrahedron_03 h2, dihedralSpread_stdTetrahedron_12 h2]
    exact std_dihedralSpread_pair_div_aux h2 hα₁ hα₂ hα₃ hD ha₃ hr₃ (by ring)

end StandardMainIdentities

end Papers.arxiv_1905_12174
