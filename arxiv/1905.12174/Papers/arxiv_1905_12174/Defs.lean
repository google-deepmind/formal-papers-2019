module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Gennady Arshad Notowidigdo, "A rational trigonometric relationship between the dihedral angles of
   a tetrahedron and its circumradius", arXiv:1905.12174v4, https://arxiv.org/abs/1905.12174 (also
   published in JGG, 24(2), 2020, 207-216). Original paper copyright (c) 2019-2020 the author,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Foundations of Three-Dimensional Affine Rational Trigonometry

Core algebraic, bilinear, and affine-geometric definitions for rational trigonometry of tetrahedra
equipped with an arbitrary bilinear form `B : LinearMap.BilinForm F V` on an affine space `P` over
`V`, following Gennady Arshad Notowidigdo, *A rational trigonometric relationship between the
dihedral angles of a tetrahedron and its circumradius* (`arXiv:1905.12174v4`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-1905.12174»`:

- **Polynomial invariants**: `archimedes`, `eulerFourPointMatrix`, `eulerFourPoint`,
  `spreadMatrix`, `spreadDet4`.
- **Bilinear vector and affine invariants**: `quadrance`, `IsBNull`, `IsBPerp`, `segQuadrance`,
  `quadrea`, `perpPlane`.
- **Tetrahedron invariants and midplanes**: `faceQuadrea`, `tetQuadrume`, `dihedralSpread`,
  `tetSpreadDet4`, `quadrancePairingArchimedes`, `richardsonNumber`, `midplane`.
- **Symmetry, reindexing, and affine-equivalence invariance**: `archimedes_comm_left`,
  `archimedes_comm_right`, `archimedes_smul`, `archimedes_sq_eq`, `eulerFourPoint_eq`,
  `eulerFourPoint_perm`, `eulerFourPoint_swap_snd_thd`, `eulerFourPoint_swap_sub_eq`,
  `spreadDet4_eq_archimedes`, `tetQuadrume_reindex`, `dihedralSpread_comm`, `dihedralSpread_eq`,
  `mem_midplane_iff_quadrance_eq`, `midplane_comm`, and `*_map` invariance lemmas under
  `e : P ≃ᵃ[F] P₂` and `LinearMap.BilinForm.congr e.linear B`.

## Source correspondence

- `\section{Preliminaries}` (`arXiv:1905.12174v4`):
  - $B$-scalar product, $B$-quadratic form $Q_B(v)$, $B$-perpendicularity, and $B$-null vectors:
    `quadrance`, `IsBNull`, `IsBPerp`.
- `\subsection{Tetrahedron in three-dimensional affine space}`:
  - $B$-quadrance $Q_{ij}$, Archimedes's function $A(a,b,c)$, and $B$-quadrea $\mathcal{A}_{ijk}$:
    `segQuadrance`, `archimedes`, `quadrea`, `faceQuadrea`.
  - Euler's four-point function $E(q_1,q_2,q_3,p_1,p_2,p_3)$ and $B$-quadrume $\mathcal{V}_B$:
    `eulerFourPointMatrix`, `eulerFourPoint`, `tetQuadrume`.
  - $B$-dihedral spread $E_{ij}$: `dihedralSpread`.
- `\subsection{Circumquadrance of tetrahedron}`:
  - Plane through $A$ and $B$-perpendicular to $v$, and $B$-midplane: `perpPlane`, `midplane`.
- `\section{Main result}`:
  - Dihedral spread determinant $M$, quadrance pairing $N$, and Richardson number $K$:
    `spreadMatrix`, `spreadDet4`, `tetSpreadDet4`, `quadrancePairingArchimedes`,
    `richardsonNumber`.

## Formalization notes

- **Statement discrepancy in `\subsection{Tetrahedron in three-dimensional affine space}`**:
  the identity $E(q_1, q_2, q_3, p_1, p_2, p_3) = E(p_1, p_2, p_3, q_1, q_2, q_3)$ asserted for
  Euler's four-point function does not hold in general; instead,
  $E(q_1, q_2, q_3, p_1, p_2, p_3) - E(p_1, p_2, p_3, q_1, q_2, q_3) =
  2(p_1 - q_1)(p_2 - q_2)(p_3 - q_3)$ (`eulerFourPoint_swap_sub_eq`), with the explicit Euclidean
  tetrahedron counterexample $(q_1, q_2, q_3, p_1, p_2, p_3) = (2, 2, 2, 1, 1, 1)$ giving
  $E(2, 2, 2, 1, 1, 1) = 8 \ne 10 = E(1, 1, 1, 2, 2, 2)$ (`eulerFourPoint_swap_counterexample`).
  What holds is invariance under simultaneously swapping any two opposite-edge pairs (e.g.,
  `eulerFourPoint_swap_snd_thd`), which together with `eulerFourPoint_perm` yields full $S_4$
  reindexing invariance of the quadrume (`tetQuadrume_reindex`).
-/

@[expose] public section

namespace Papers.arxiv_1905_12174

/-! ### 1. Polynomial invariants -/

section PolynomialInvariants

variable {R : Type*} [CommRing R]

/-- Archimedes's function $A(a, b, c) = (a + b + c)^2 - 2(a^2 + b^2 + c^2)$. -/
def archimedes (a b c : R) : R :=
  (a + b + c) ^ 2 - 2 * (a ^ 2 + b ^ 2 + c ^ 2)

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».archimedes`. -/
theorem archimedes_def :
    (archimedes (R := R)) = fun a b c ↦ (a + b + c) ^ 2 - 2 * (a ^ 2 + b ^ 2 + c ^ 2) :=
  rfl

/-- Pointwise evaluation formula for `Papers.«arxiv-1905.12174».archimedes`. -/
@[simp, grind =]
theorem archimedes_apply (a b c : R) :
    archimedes a b c = (a + b + c) ^ 2 - 2 * (a ^ 2 + b ^ 2 + c ^ 2) :=
  rfl

/-- Symmetry of `archimedes` in its first two arguments. -/
theorem archimedes_comm_left (a b c : R) : archimedes a b c = archimedes b a c := by
  simp only [archimedes_apply]
  ring

/-- Symmetry of `archimedes` in its last two arguments. -/
theorem archimedes_comm_right (a b c : R) : archimedes a b c = archimedes a c b := by
  simp only [archimedes_apply]
  ring

/-- Degree-$2$ homogeneity of `archimedes`: $A(ka, kb, kc) = k^2 A(a, b, c)$. -/
theorem archimedes_smul (k a b c : R) :
    archimedes (k * a) (k * b) (k * c) = k ^ 2 * archimedes a b c := by
  simp only [archimedes_apply]
  ring

/-- Heron-style factorization of `archimedes` evaluated on squares $x^2, y^2, z^2$. -/
theorem archimedes_sq_eq (x y z : R) :
    archimedes (x ^ 2) (y ^ 2) (z ^ 2) =
      (x + y + z) * (x + y - z) * (x - y + z) * (-x + y + z) := by
  simp only [archimedes_apply]
  ring

/-- The $3 \times 3$ symmetric matrix defining Euler's four-point function
$E(q_1, q_2, q_3, p_1, p_2, p_3)$. -/
def eulerFourPointMatrix (q₁ q₂ q₃ p₁ p₂ p₃ : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then 2 * p₁ else if j = 1 then p₁ + p₂ - q₃ else p₁ + p₃ - q₂
    else if i = 1 then
      if j = 0 then p₁ + p₂ - q₃ else if j = 1 then 2 * p₂ else p₂ + p₃ - q₁
    else
      if j = 0 then p₁ + p₃ - q₂ else if j = 1 then p₂ + p₃ - q₁ else 2 * p₃

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».eulerFourPointMatrix`. -/
theorem eulerFourPointMatrix_def (q₁ q₂ q₃ p₁ p₂ p₃ : R) :
    eulerFourPointMatrix q₁ q₂ q₃ p₁ p₂ p₃ =
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then 2 * p₁ else if j = 1 then p₁ + p₂ - q₃ else p₁ + p₃ - q₂
        else if i = 1 then
          if j = 0 then p₁ + p₂ - q₃ else if j = 1 then 2 * p₂ else p₂ + p₃ - q₁
        else
          if j = 0 then p₁ + p₃ - q₂ else if j = 1 then p₂ + p₃ - q₁ else 2 * p₃ :=
  rfl

/-- Entrywise evaluation of `Papers.«arxiv-1905.12174».eulerFourPointMatrix`. -/
@[simp, grind =]
theorem eulerFourPointMatrix_apply (q₁ q₂ q₃ p₁ p₂ p₃ : R) (i j : Fin 3) :
    eulerFourPointMatrix q₁ q₂ q₃ p₁ p₂ p₃ i j =
      if i = 0 then
        if j = 0 then 2 * p₁ else if j = 1 then p₁ + p₂ - q₃ else p₁ + p₃ - q₂
      else if i = 1 then
        if j = 0 then p₁ + p₂ - q₃ else if j = 1 then 2 * p₂ else p₂ + p₃ - q₁
      else
        if j = 0 then p₁ + p₃ - q₂ else if j = 1 then p₂ + p₃ - q₁ else 2 * p₃ :=
  rfl

/-- Euler's four-point function $E(q_1, q_2, q_3, p_1, p_2, p_3)$, defined as the determinant
of `eulerFourPointMatrix q₁ q₂ q₃ p₁ p₂ p₃`. -/
def eulerFourPoint (q₁ q₂ q₃ p₁ p₂ p₃ : R) : R :=
  (eulerFourPointMatrix q₁ q₂ q₃ p₁ p₂ p₃).det

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».eulerFourPoint`. -/
theorem eulerFourPoint_def (q₁ q₂ q₃ p₁ p₂ p₃ : R) :
    eulerFourPoint q₁ q₂ q₃ p₁ p₂ p₃ = (eulerFourPointMatrix q₁ q₂ q₃ p₁ p₂ p₃).det :=
  rfl

/-- Explicit polynomial expansion of Euler's four-point function via `Matrix.det_fin_three`. -/
theorem eulerFourPoint_eq (q₁ q₂ q₃ p₁ p₂ p₃ : R) :
    eulerFourPoint q₁ q₂ q₃ p₁ p₂ p₃ =
      2 * (q₁ * p₁ * (q₂ + q₃ + p₂ + p₃ - q₁ - p₁) +
        q₂ * p₂ * (q₁ + q₃ + p₁ + p₃ - q₂ - p₂) +
        q₃ * p₃ * (q₁ + q₂ + p₁ + p₂ - q₃ - p₃) -
        q₁ * q₂ * q₃ - q₁ * p₂ * p₃ - p₁ * q₂ * p₃ - p₁ * p₂ * q₃) := by
  rw [eulerFourPoint_def, Matrix.det_fin_three]
  simp only [eulerFourPointMatrix_apply]
  norm_num
  ring

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

private lemma eulerFourPointMatrix_entry_self (q p : Fin 3 → R) (i : Fin 3) :
    eulerFourPointMatrix (q 0) (q 1) (q 2) (p 0) (p 1) (p 2) i i = 2 * p i := by
  rcases fin3_cases i with rfl | rfl | rfl <;> simp

private lemma eulerFourPointMatrix_entry_of_ne (q p : Fin 3 → R) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    eulerFourPointMatrix (q 0) (q 1) (q 2) (p 0) (p 1) (p 2) i j = p i + p j - q k := by
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    rcases fin3_cases k with rfl | rfl | rfl
  all_goals
    first
    | exact absurd rfl hij
    | exact absurd rfl hik
    | exact absurd rfl hjk
    | simp only [eulerFourPointMatrix_apply]
  all_goals norm_num
  all_goals exact add_comm _ _

private lemma eulerFourPointMatrix_submatrix_perm (q p : Fin 3 → R) (σ : Equiv.Perm (Fin 3)) :
    eulerFourPointMatrix (q (σ 0)) (q (σ 1)) (q (σ 2)) (p (σ 0)) (p (σ 1)) (p (σ 2)) =
      (eulerFourPointMatrix (q 0) (q 1) (q 2) (p 0) (p 1) (p 2)).submatrix σ σ := by
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  ext i j
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
  · rw [Matrix.submatrix_apply, eulerFourPointMatrix_entry_self]; simp
  · rw [Matrix.submatrix_apply, eulerFourPointMatrix_entry_of_ne q p h01 h02 h12]; simp
  · rw [Matrix.submatrix_apply, eulerFourPointMatrix_entry_of_ne q p h02 h01 h12.symm]; simp
  · rw [Matrix.submatrix_apply, eulerFourPointMatrix_entry_of_ne q p h01.symm h12 h02]
    simp [add_comm]
  · rw [Matrix.submatrix_apply, eulerFourPointMatrix_entry_self]; simp
  · rw [Matrix.submatrix_apply, eulerFourPointMatrix_entry_of_ne q p h12 h01.symm h02.symm]; simp
  · rw [Matrix.submatrix_apply, eulerFourPointMatrix_entry_of_ne q p h02.symm h12.symm h01]
    simp [add_comm]
  · rw [Matrix.submatrix_apply, eulerFourPointMatrix_entry_of_ne q p h12.symm h02.symm h01.symm]
    simp [add_comm]
  · rw [Matrix.submatrix_apply, eulerFourPointMatrix_entry_self]; simp

/-- `eulerFourPoint` is invariant under simultaneous permutation of `(q₁, q₂, q₃)` and
`(p₁, p₂, p₃)` by any `σ : Equiv.Perm (Fin 3)`. -/
theorem eulerFourPoint_perm (q p : Fin 3 → R) (σ : Equiv.Perm (Fin 3)) :
    eulerFourPoint (q (σ 0)) (q (σ 1)) (q (σ 2)) (p (σ 0)) (p (σ 1)) (p (σ 2)) =
      eulerFourPoint (q 0) (q 1) (q 2) (p 0) (p 1) (p 2) := by
  rw [eulerFourPoint_def, eulerFourPoint_def, eulerFourPointMatrix_submatrix_perm,
    Matrix.det_submatrix_equiv_self]

/-- Invariance of `eulerFourPoint` under swapping the second and third opposite-edge pairs
`(q₂, q₃) ↔ (p₂, p₃)`. -/
theorem eulerFourPoint_swap_snd_thd (q₁ q₂ q₃ p₁ p₂ p₃ : R) :
    eulerFourPoint q₁ q₂ q₃ p₁ p₂ p₃ = eulerFourPoint q₁ p₂ p₃ p₁ q₂ q₃ := by
  simp only [eulerFourPoint_eq]
  ring

/-- Invariance of `eulerFourPoint` under swapping the first and third opposite-edge pairs
`(q₁, q₃) ↔ (p₁, p₃)`. -/
theorem eulerFourPoint_swap_fst_thd (q₁ q₂ q₃ p₁ p₂ p₃ : R) :
    eulerFourPoint q₁ q₂ q₃ p₁ p₂ p₃ = eulerFourPoint p₁ q₂ p₃ q₁ p₂ q₃ := by
  simp only [eulerFourPoint_eq]
  ring

/-- Invariance of `eulerFourPoint` under swapping the first and second opposite-edge pairs
`(q₁, q₂) ↔ (p₁, p₂)`. -/
theorem eulerFourPoint_swap_fst_snd (q₁ q₂ q₃ p₁ p₂ p₃ : R) :
    eulerFourPoint q₁ q₂ q₃ p₁ p₂ p₃ = eulerFourPoint p₁ p₂ q₃ q₁ q₂ p₃ := by
  simp only [eulerFourPoint_eq]
  ring

/-- Exact discrepancy between `eulerFourPoint q₁ q₂ q₃ p₁ p₂ p₃` and
`eulerFourPoint p₁ p₂ p₃ q₁ q₂ q₃`: swapping all three pairs shifts $E$ by
$2 (p_1 - q_1)(p_2 - q_2)(p_3 - q_3)$. -/
theorem eulerFourPoint_swap_sub_eq (q₁ q₂ q₃ p₁ p₂ p₃ : R) :
    eulerFourPoint q₁ q₂ q₃ p₁ p₂ p₃ - eulerFourPoint p₁ p₂ p₃ q₁ q₂ q₃ =
      2 * (p₁ - q₁) * (p₂ - q₂) * (p₃ - q₃) := by
  simp only [eulerFourPoint_eq]
  ring

/-- Concrete counterexample over `ℚ` showing that `eulerFourPoint` is not invariant under
simultaneously swapping `(q₁, q₂, q₃)` and `(p₁, p₂, p₃)`. -/
theorem eulerFourPoint_swap_counterexample :
    eulerFourPoint (2 : ℚ) 2 2 1 1 1 ≠ eulerFourPoint (1 : ℚ) 1 1 2 2 2 := by
  have h : eulerFourPoint (2 : ℚ) 2 2 1 1 1 = 8 ∧
      eulerFourPoint (1 : ℚ) 1 1 2 2 2 = 10 := by
    simp only [eulerFourPoint_eq]
    constructor <;> norm_num
  rw [h.1, h.2]
  norm_num

/-- The $4 \times 4$ hollow symmetric matrix of dihedral spreads. -/
def spreadMatrix (e₀₁ e₀₂ e₀₃ e₁₂ e₁₃ e₂₃ : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 1 then e₀₁ else if j = 2 then e₀₂ else if j = 3 then e₀₃ else 0
    else if i = 1 then
      if j = 0 then e₀₁ else if j = 2 then e₁₂ else if j = 3 then e₁₃ else 0
    else if i = 2 then
      if j = 0 then e₀₂ else if j = 1 then e₁₂ else if j = 3 then e₂₃ else 0
    else
      if j = 0 then e₀₃ else if j = 1 then e₁₃ else if j = 2 then e₂₃ else 0

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».spreadMatrix`. -/
theorem spreadMatrix_def (e₀₁ e₀₂ e₀₃ e₁₂ e₁₃ e₂₃ : R) :
    spreadMatrix e₀₁ e₀₂ e₀₃ e₁₂ e₁₃ e₂₃ =
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 1 then e₀₁ else if j = 2 then e₀₂ else if j = 3 then e₀₃ else 0
        else if i = 1 then
          if j = 0 then e₀₁ else if j = 2 then e₁₂ else if j = 3 then e₁₃ else 0
        else if i = 2 then
          if j = 0 then e₀₂ else if j = 1 then e₁₂ else if j = 3 then e₂₃ else 0
        else
          if j = 0 then e₀₃ else if j = 1 then e₁₃ else if j = 2 then e₂₃ else 0 :=
  rfl

/-- Entrywise evaluation of `Papers.«arxiv-1905.12174».spreadMatrix`. -/
@[simp, grind =]
theorem spreadMatrix_apply (e₀₁ e₀₂ e₀₃ e₁₂ e₁₃ e₂₃ : R) (i j : Fin 4) :
    spreadMatrix e₀₁ e₀₂ e₀₃ e₁₂ e₁₃ e₂₃ i j =
      if i = 0 then
        if j = 1 then e₀₁ else if j = 2 then e₀₂ else if j = 3 then e₀₃ else 0
      else if i = 1 then
        if j = 0 then e₀₁ else if j = 2 then e₁₂ else if j = 3 then e₁₃ else 0
      else if i = 2 then
        if j = 0 then e₀₂ else if j = 1 then e₁₂ else if j = 3 then e₂₃ else 0
      else
        if j = 0 then e₀₃ else if j = 1 then e₁₃ else if j = 2 then e₂₃ else 0 :=
  rfl

/-- Negative determinant of the $4 \times 4$ hollow symmetric matrix `spreadMatrix`. -/
def spreadDet4 (e₀₁ e₀₂ e₀₃ e₁₂ e₁₃ e₂₃ : R) : R :=
  -(spreadMatrix e₀₁ e₀₂ e₀₃ e₁₂ e₁₃ e₂₃).det

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».spreadDet4`. -/
theorem spreadDet4_def (e₀₁ e₀₂ e₀₃ e₁₂ e₁₃ e₂₃ : R) :
    spreadDet4 e₀₁ e₀₂ e₀₃ e₁₂ e₁₃ e₂₃ = -(spreadMatrix e₀₁ e₀₂ e₀₃ e₁₂ e₁₃ e₂₃).det :=
  rfl

/-- Exact equality between `spreadDet4` and `archimedes` of the three opposite-edge products. -/
theorem spreadDet4_eq_archimedes (e₀₁ e₀₂ e₀₃ e₁₂ e₁₃ e₂₃ : R) :
    spreadDet4 e₀₁ e₀₂ e₀₃ e₁₂ e₁₃ e₂₃ =
      archimedes (e₀₁ * e₂₃) (e₀₂ * e₁₃) (e₀₃ * e₁₂) := by
  rw [spreadDet4_def, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.submatrix_apply, Matrix.det_fin_three,
    spreadMatrix_apply, archimedes_apply, Fin.succAbove]
  norm_num
  ring

end PolynomialInvariants

/-! ### 2. Bilinear vector and affine invariants -/

section BilinearVector

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The $B$-quadrance $Q_B(v) = B(v, v)$ of a vector `v : V`. -/
def quadrance (B : LinearMap.BilinForm R V) (v : V) : R :=
  B v v

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».quadrance`. -/
theorem quadrance_def (B : LinearMap.BilinForm R V) : quadrance B = fun v ↦ B v v :=
  rfl

/-- Evaluation formula for `Papers.«arxiv-1905.12174».quadrance`. -/
@[simp, grind =]
theorem quadrance_apply (B : LinearMap.BilinForm R V) (v : V) : quadrance B v = B v v :=
  rfl

/-- Negation invariance of `quadrance`: $Q_B(-v) = Q_B(v)$. -/
theorem quadrance_neg (B : LinearMap.BilinForm R V) (v : V) :
    quadrance B (-v) = quadrance B v := by
  simp only [quadrance_apply, map_neg, LinearMap.neg_apply, neg_neg]

/-- Quadratic scaling of `quadrance`: $Q_B(c \cdot v) = c^2 Q_B(v)$. -/
theorem quadrance_smul (B : LinearMap.BilinForm R V) (c : R) (v : V) :
    quadrance B (c • v) = c ^ 2 * quadrance B v := by
  simp only [quadrance_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Expansion of $Q_B(u - v)$ for a symmetric bilinear form `B`. -/
theorem quadrance_sub {B : LinearMap.BilinForm R V} (hB : B.IsSymm) (u v : V) :
    quadrance B (u - v) = quadrance B u + quadrance B v - 2 * B u v := by
  simp only [quadrance_apply, map_sub, LinearMap.sub_apply]
  rw [hB.eq v u]
  ring

/-- Predicate asserting that `v : V` is $B$-null, i.e., $Q_B(v) = 0$. -/
def IsBNull (B : LinearMap.BilinForm R V) (v : V) : Prop :=
  quadrance B v = 0

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».IsBNull`. -/
theorem isBNull_def (B : LinearMap.BilinForm R V) : IsBNull B = fun v ↦ quadrance B v = 0 :=
  rfl

/-- Characterization of `Papers.«arxiv-1905.12174».IsBNull`. -/
@[simp, grind =]
theorem isBNull_iff (B : LinearMap.BilinForm R V) (v : V) : IsBNull B v ↔ B v v = 0 :=
  Iff.rfl

/-- Predicate asserting that `u, v : V` are $B$-perpendicular, i.e., $B(u, v) = 0$. -/
def IsBPerp (B : LinearMap.BilinForm R V) (u v : V) : Prop :=
  B u v = 0

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».IsBPerp`. -/
theorem isBPerp_def (B : LinearMap.BilinForm R V) : IsBPerp B = fun u v ↦ B u v = 0 :=
  rfl

/-- Characterization of `Papers.«arxiv-1905.12174».IsBPerp`. -/
@[simp, grind =]
theorem isBPerp_iff (B : LinearMap.BilinForm R V) (u v : V) : IsBPerp B u v ↔ B u v = 0 :=
  Iff.rfl

end BilinearVector

section BilinearAffine

variable {R V P : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddTorsor V P]

/-- The $B$-quadrance $Q_B(\overrightarrow{AC}) = Q_B(C -ᵥ A)$ between points `A` and `C`. -/
def segQuadrance (B : LinearMap.BilinForm R V) (A C : P) : R :=
  quadrance B (C -ᵥ A)

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».segQuadrance`. -/
theorem segQuadrance_def (B : LinearMap.BilinForm R V) (A C : P) :
    segQuadrance B A C = quadrance B (C -ᵥ A) :=
  rfl

/-- The segment quadrance from a point to itself is zero. -/
@[simp]
theorem segQuadrance_self (B : LinearMap.BilinForm R V) (A : P) :
    segQuadrance B A A = 0 := by
  simp [segQuadrance_def]

/-- Symmetry of segment quadrance: $Q_B(\overrightarrow{AC}) = Q_B(\overrightarrow{CA})$. -/
theorem segQuadrance_comm (B : LinearMap.BilinForm R V) (A C : P) :
    segQuadrance B A C = segQuadrance B C A := by
  rw [segQuadrance_def, segQuadrance_def, ← neg_vsub_eq_vsub_rev A C, quadrance_neg]

/-- The $B$-quadrea $\mathcal{A}_B(\overline{A_0 A_1 A_2})$ of a triangle with vertices
`A₀`, `A₁`, `A₂`. -/
def quadrea (B : LinearMap.BilinForm R V) (A₀ A₁ A₂ : P) : R :=
  archimedes (segQuadrance B A₀ A₁) (segQuadrance B A₀ A₂) (segQuadrance B A₁ A₂)

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».quadrea`. -/
theorem quadrea_def (B : LinearMap.BilinForm R V) (A₀ A₁ A₂ : P) :
    quadrea B A₀ A₁ A₂ =
      archimedes (segQuadrance B A₀ A₁) (segQuadrance B A₀ A₂) (segQuadrance B A₁ A₂) :=
  rfl

/-- Symmetry of `quadrea` under swapping the first two vertices. -/
theorem quadrea_comm_left (B : LinearMap.BilinForm R V) (A₀ A₁ A₂ : P) :
    quadrea B A₀ A₁ A₂ = quadrea B A₁ A₀ A₂ := by
  rw [quadrea_def, quadrea_def, segQuadrance_comm B A₁ A₀, segQuadrance_comm B A₁ A₂]
  exact archimedes_comm_right _ _ _

/-- Symmetry of `quadrea` under swapping the last two vertices. -/
theorem quadrea_comm_right (B : LinearMap.BilinForm R V) (A₀ A₁ A₂ : P) :
    quadrea B A₀ A₁ A₂ = quadrea B A₀ A₂ A₁ := by
  rw [quadrea_def, quadrea_def, segQuadrance_comm B A₂ A₁]
  exact archimedes_comm_left _ _ _

/-- The affine subspace through `A` $B$-perpendicular to `v`, with carrier
`{X : P | B v (X -ᵥ A) = 0}`. -/
def perpPlane (B : LinearMap.BilinForm R V) (A : P) (v : V) : AffineSubspace R P :=
  AffineSubspace.mk' A (LinearMap.ker (B v))

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».perpPlane`. -/
theorem perpPlane_def (B : LinearMap.BilinForm R V) (A : P) (v : V) :
    perpPlane B A v = AffineSubspace.mk' A (LinearMap.ker (B v)) :=
  rfl

/-- Membership characterization for `Papers.«arxiv-1905.12174».perpPlane`. -/
@[simp, grind =]
theorem mem_perpPlane_iff (B : LinearMap.BilinForm R V) (A X : P) (v : V) :
    X ∈ perpPlane B A v ↔ B v (X -ᵥ A) = 0 :=
  Iff.rfl

/-- The base point `A` belongs to `perpPlane B A v`. -/
theorem mem_perpPlane_self (B : LinearMap.BilinForm R V) (A : P) (v : V) :
    A ∈ perpPlane B A v := by
  simp

/-- The direction submodule of `perpPlane B A v` is `LinearMap.ker (B v)`. -/
@[simp]
theorem direction_perpPlane (B : LinearMap.BilinForm R V) (A : P) (v : V) :
    (perpPlane B A v).direction = LinearMap.ker (B v) :=
  AffineSubspace.direction_mk' A (LinearMap.ker (B v))

end BilinearAffine

/-! ### 3. Tetrahedral invariants and midplanes over a field -/

section TetrahedronInvariants

variable {F V P : Type*} [Field F] [AddCommGroup V] [Module F V] [AddTorsor V P]

/-- The $B$-quadrea of the face of a tetrahedron `T` opposite vertex `m : Fin 4`. -/
def faceQuadrea (B : LinearMap.BilinForm F V) (T : Affine.Simplex F P 3) (m : Fin 4) : F :=
  quadrea B (T.points (m.succAbove 0)) (T.points (m.succAbove 1)) (T.points (m.succAbove 2))

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».faceQuadrea`. -/
theorem faceQuadrea_def (B : LinearMap.BilinForm F V) (T : Affine.Simplex F P 3) (m : Fin 4) :
    faceQuadrea B T m =
      quadrea B (T.points (m.succAbove 0)) (T.points (m.succAbove 1)) (T.points (m.succAbove 2)) :=
  rfl

/-- Face quadrea opposite vertex `0`: $\mathcal{A}_{123}$. -/
theorem faceQuadrea_zero (B : LinearMap.BilinForm F V) (T : Affine.Simplex F P 3) :
    faceQuadrea B T 0 = quadrea B (T.points 1) (T.points 2) (T.points 3) :=
  rfl

/-- Face quadrea opposite vertex `1`: $\mathcal{A}_{023}$. -/
theorem faceQuadrea_one (B : LinearMap.BilinForm F V) (T : Affine.Simplex F P 3) :
    faceQuadrea B T 1 = quadrea B (T.points 0) (T.points 2) (T.points 3) :=
  rfl

/-- Face quadrea opposite vertex `2`: $\mathcal{A}_{013}$. -/
theorem faceQuadrea_two (B : LinearMap.BilinForm F V) (T : Affine.Simplex F P 3) :
    faceQuadrea B T 2 = quadrea B (T.points 0) (T.points 1) (T.points 3) :=
  rfl

/-- Face quadrea opposite vertex `3`: $\mathcal{A}_{012}$. -/
theorem faceQuadrea_three (B : LinearMap.BilinForm F V) (T : Affine.Simplex F P 3) :
    faceQuadrea B T 3 = quadrea B (T.points 0) (T.points 1) (T.points 2) :=
  rfl

/-- The $B$-quadrume $\mathcal{V}_B(T)$ of a tetrahedron `T`. -/
def tetQuadrume (B : LinearMap.BilinForm F V) (T : Affine.Simplex F P 3) : F :=
  (2 : F)⁻¹ * eulerFourPoint
    (segQuadrance B (T.points 2) (T.points 3))
    (segQuadrance B (T.points 1) (T.points 3))
    (segQuadrance B (T.points 1) (T.points 2))
    (segQuadrance B (T.points 0) (T.points 1))
    (segQuadrance B (T.points 0) (T.points 2))
    (segQuadrance B (T.points 0) (T.points 3))

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».tetQuadrume`. -/
theorem tetQuadrume_def (B : LinearMap.BilinForm F V) (T : Affine.Simplex F P 3) :
    tetQuadrume B T =
      (2 : F)⁻¹ * eulerFourPoint
        (segQuadrance B (T.points 2) (T.points 3))
        (segQuadrance B (T.points 1) (T.points 3))
        (segQuadrance B (T.points 1) (T.points 2))
        (segQuadrance B (T.points 0) (T.points 1))
        (segQuadrance B (T.points 0) (T.points 2))
        (segQuadrance B (T.points 0) (T.points 3)) :=
  rfl

private lemma segQuadrance_pair_lookup (B : LinearMap.BilinForm F V) (p : Fin 4 → P)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    segQuadrance B (p i.succ) (p j.succ) =
      ![segQuadrance B (p 2) (p 3), segQuadrance B (p 1) (p 3),
        segQuadrance B (p 1) (p 2)] k := by
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    rcases fin3_cases k with rfl | rfl | rfl
  all_goals
    first
    | exact absurd rfl hij
    | exact absurd rfl hik
    | exact absurd rfl hjk
    | rfl
    | exact segQuadrance_comm _ _ _

private lemma segQuadrance_zero_succ (B : LinearMap.BilinForm F V) (p : Fin 4 → P) (i : Fin 3) :
    segQuadrance B (p 0) (p i.succ) =
      ![segQuadrance B (p 0) (p 1), segQuadrance B (p 0) (p 2),
        segQuadrance B (p 0) (p 3)] i := by
  fin_cases i <;> rfl

private lemma eulerFourPoint_segQuadrance_fixZero (B : LinearMap.BilinForm F V) (p : Fin 4 → P)
    (τ : Equiv.Perm (Fin 4)) (hτ0 : τ 0 = 0) :
    eulerFourPoint
      (segQuadrance B (p (τ 2)) (p (τ 3)))
      (segQuadrance B (p (τ 1)) (p (τ 3)))
      (segQuadrance B (p (τ 1)) (p (τ 2)))
      (segQuadrance B (p (τ 0)) (p (τ 1)))
      (segQuadrance B (p (τ 0)) (p (τ 2)))
      (segQuadrance B (p (τ 0)) (p (τ 3))) =
    eulerFourPoint
      (segQuadrance B (p 2) (p 3))
      (segQuadrance B (p 1) (p 3))
      (segQuadrance B (p 1) (p 2))
      (segQuadrance B (p 0) (p 1))
      (segQuadrance B (p 0) (p 2))
      (segQuadrance B (p 0) (p 3)) := by
  have hne : ∀ j : Fin 3, τ j.succ ≠ 0 := fun j h ↦ by
    have := τ.injective (h.trans hτ0.symm)
    exact Fin.succ_ne_zero j this
  let toFin3 : ∀ x : Fin 4, x ≠ 0 → Fin 3 := fun x _ ↦ ⟨x.val - 1, by omega⟩
  have hsucc : ∀ j : Fin 3, (toFin3 (τ j.succ) (hne j)).succ = τ j.succ := fun j ↦ by
    ext
    dsimp [toFin3]
    have hj := (τ j.succ).isLt
    have hpos : 0 < (τ j.succ).val := Nat.pos_of_ne_zero (fun hv ↦ hne j (Fin.ext hv))
    omega
  let ρ : Equiv.Perm (Fin 3) :=
    Equiv.ofBijective (fun j ↦ toFin3 (τ j.succ) (hne j)) (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun a b hab ↦ ?_, rfl⟩
      dsimp only at hab
      have h1 : τ a.succ = τ b.succ := by rw [← hsucc a, ← hsucc b, hab]
      exact Fin.succ_injective _ (τ.injective h1))
  let q : Fin 3 → F := ![
    segQuadrance B (p 2) (p 3),
    segQuadrance B (p 1) (p 3),
    segQuadrance B (p 1) (p 2)]
  let r : Fin 3 → F := ![
    segQuadrance B (p 0) (p 1),
    segQuadrance B (p 0) (p 2),
    segQuadrance B (p 0) (p 3)]
  have hperm := eulerFourPoint_perm q r ρ
  have hρ0 : τ 1 = (ρ 0).succ := (hsucc 0).symm
  have hρ1 : τ 2 = (ρ 1).succ := (hsucc 1).symm
  have hρ2 : τ 3 = (ρ 2).succ := (hsucc 2).symm
  have h01 : ρ 0 ≠ ρ 1 := ρ.injective.ne (by decide)
  have h02 : ρ 0 ≠ ρ 2 := ρ.injective.ne (by decide)
  have h12 : ρ 1 ≠ ρ 2 := ρ.injective.ne (by decide)
  have hq0 : segQuadrance B (p (τ 2)) (p (τ 3)) = q (ρ 0) := by
    rw [hρ1, hρ2]
    exact segQuadrance_pair_lookup B p h12 h01.symm h02.symm
  have hq1 : segQuadrance B (p (τ 1)) (p (τ 3)) = q (ρ 1) := by
    rw [hρ0, hρ2]
    exact segQuadrance_pair_lookup B p h02 h01 h12.symm
  have hq2 : segQuadrance B (p (τ 1)) (p (τ 2)) = q (ρ 2) := by
    rw [hρ0, hρ1]
    exact segQuadrance_pair_lookup B p h01 h02 h12
  have hr0 : segQuadrance B (p (τ 0)) (p (τ 1)) = r (ρ 0) := by
    rw [hτ0, hρ0]
    exact segQuadrance_zero_succ B p (ρ 0)
  have hr1 : segQuadrance B (p (τ 0)) (p (τ 2)) = r (ρ 1) := by
    rw [hτ0, hρ1]
    exact segQuadrance_zero_succ B p (ρ 1)
  have hr2 : segQuadrance B (p (τ 0)) (p (τ 3)) = r (ρ 2) := by
    rw [hτ0, hρ2]
    exact segQuadrance_zero_succ B p (ρ 2)
  rw [hq0, hq1, hq2, hr0, hr1, hr2, hperm]
  rfl

private lemma eulerFourPoint_segQuadrance_swapZero (B : LinearMap.BilinForm F V) (p : Fin 4 → P)
    (k : Fin 4) :
    eulerFourPoint
      (segQuadrance B (p (Equiv.swap 0 k 2)) (p (Equiv.swap 0 k 3)))
      (segQuadrance B (p (Equiv.swap 0 k 1)) (p (Equiv.swap 0 k 3)))
      (segQuadrance B (p (Equiv.swap 0 k 1)) (p (Equiv.swap 0 k 2)))
      (segQuadrance B (p (Equiv.swap 0 k 0)) (p (Equiv.swap 0 k 1)))
      (segQuadrance B (p (Equiv.swap 0 k 0)) (p (Equiv.swap 0 k 2)))
      (segQuadrance B (p (Equiv.swap 0 k 0)) (p (Equiv.swap 0 k 3))) =
    eulerFourPoint
      (segQuadrance B (p 2) (p 3))
      (segQuadrance B (p 1) (p 3))
      (segQuadrance B (p 1) (p 2))
      (segQuadrance B (p 0) (p 1))
      (segQuadrance B (p 0) (p 2))
      (segQuadrance B (p 0) (p 3)) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  rcases eq_or_ne k 1 with rfl | hk1
  · have hs : ∀ x : Fin 4, Equiv.swap (0 : Fin 4) 1 x = ![1, 0, 2, 3] x := by decide
    simp only [hs, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [segQuadrance_comm B (p 1) (p 0)]
    simp only [eulerFourPoint_eq]
    ring
  rcases eq_or_ne k 2 with rfl | hk2
  · have hs : ∀ x : Fin 4, Equiv.swap (0 : Fin 4) 2 x = ![2, 1, 0, 3] x := by decide
    simp only [hs, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [segQuadrance_comm B (p 2) (p 0), segQuadrance_comm B (p 2) (p 1),
      segQuadrance_comm B (p 1) (p 0)]
    simp only [eulerFourPoint_eq]
    ring
  rcases eq_or_ne k 3 with rfl | hk3
  · have hs : ∀ x : Fin 4, Equiv.swap (0 : Fin 4) 3 x = ![3, 1, 2, 0] x := by decide
    simp only [hs, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [segQuadrance_comm B (p 2) (p 0), segQuadrance_comm B (p 1) (p 0),
      segQuadrance_comm B (p 3) (p 1), segQuadrance_comm B (p 3) (p 2),
      segQuadrance_comm B (p 3) (p 0)]
    simp only [eulerFourPoint_eq]
    ring
  exact absurd (by omega : False) False.elim

/-- `tetQuadrume` is invariant under arbitrary vertex permutations `σ : Equiv.Perm (Fin 4)`. -/
theorem tetQuadrume_reindex (B : LinearMap.BilinForm F V) (T : Affine.Simplex F P 3)
    (σ : Equiv.Perm (Fin 4)) :
    tetQuadrume B (T.reindex σ) = tetQuadrume B T := by
  rw [tetQuadrume_def, tetQuadrume_def]
  congr 1
  let π : Equiv.Perm (Fin 4) := σ.symm
  let τ : Equiv.Perm (Fin 4) := π.trans (Equiv.swap 0 (π 0))
  have hτ0 : τ 0 = 0 := Equiv.swap_apply_right 0 (π 0)
  have hπ : ∀ i : Fin 4, π i = Equiv.swap 0 (π 0) (τ i) := fun i ↦ by
    simp [τ]
  have hpts : ∀ i : Fin 4, (T.reindex σ).points i = T.points (Equiv.swap 0 (π 0) (τ i)) :=
    fun i ↦ by simp [Affine.Simplex.reindex_points, π, hπ i]
  simp_rw [hpts]
  rw [eulerFourPoint_segQuadrance_fixZero B (fun x ↦ T.points (Equiv.swap 0 (π 0) x)) τ hτ0]
  exact eulerFourPoint_segQuadrance_swapZero B T.points (π 0)

/-- The $B$-dihedral spread $E_{ij}$ of a tetrahedron `T` along the edge joining vertices
`i` and `j`. -/
def dihedralSpread (B : LinearMap.BilinForm F V) (T : Affine.Simplex F P 3)
    (i j : Fin 4) : F :=
  4 * segQuadrance B (T.points i) (T.points j) * tetQuadrume B T /
    (∏ m ∈ ({i, j}ᶜ : Finset (Fin 4)), faceQuadrea B T m)

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».dihedralSpread`. -/
theorem dihedralSpread_def (B : LinearMap.BilinForm F V) (T : Affine.Simplex F P 3)
    (i j : Fin 4) :
    dihedralSpread B T i j =
      4 * segQuadrance B (T.points i) (T.points j) * tetQuadrume B T /
        (∏ m ∈ ({i, j}ᶜ : Finset (Fin 4)), faceQuadrea B T m) :=
  rfl

/-- The dihedral spread of a vertex with itself is `0`. -/
@[simp]
theorem dihedralSpread_self (B : LinearMap.BilinForm F V) (T : Affine.Simplex F P 3)
    (i : Fin 4) :
    dihedralSpread B T i i = 0 := by
  simp [dihedralSpread_def]

/-- Symmetry of dihedral spread in its edge endpoints: $E_{ij} = E_{ji}$. -/
theorem dihedralSpread_comm (B : LinearMap.BilinForm F V) (T : Affine.Simplex F P 3)
    (i j : Fin 4) :
    dihedralSpread B T i j = dihedralSpread B T j i := by
  rw [dihedralSpread_def, dihedralSpread_def, segQuadrance_comm, Finset.pair_comm]

/-- Explicit two-face denominator formula for `dihedralSpread B T i j` when `i, j, k, l` are
pairwise distinct. -/
theorem dihedralSpread_eq (B : LinearMap.BilinForm F V) (T : Affine.Simplex F P 3)
    {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    dihedralSpread B T i j =
      4 * segQuadrance B (T.points i) (T.points j) * tetQuadrume B T /
        (faceQuadrea B T k * faceQuadrea B T l) := by
  have hcompl : ({i, j}ᶜ : Finset (Fin 4)) = {k, l} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · simp [Finset.insert_subset_iff, hik.symm, hil.symm, hjk.symm, hjl.symm]
    · rw [Finset.card_compl, Finset.card_pair hij, Finset.card_pair hkl]
      simp
  rw [dihedralSpread_def, hcompl, Finset.prod_pair hkl]

/-- The $4 \times 4$ dihedral spread determinant invariant $M$ of a tetrahedron `T`. -/
def tetSpreadDet4 (B : LinearMap.BilinForm F V) (T : Affine.Simplex F P 3) : F :=
  spreadDet4 (dihedralSpread B T 0 1) (dihedralSpread B T 0 2) (dihedralSpread B T 0 3)
    (dihedralSpread B T 1 2) (dihedralSpread B T 1 3) (dihedralSpread B T 2 3)

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».tetSpreadDet4`. -/
theorem tetSpreadDet4_def (B : LinearMap.BilinForm F V) (T : Affine.Simplex F P 3) :
    tetSpreadDet4 B T =
      spreadDet4 (dihedralSpread B T 0 1) (dihedralSpread B T 0 2) (dihedralSpread B T 0 3)
        (dihedralSpread B T 1 2) (dihedralSpread B T 1 3) (dihedralSpread B T 2 3) :=
  rfl

/-- The Archimedes pairing invariant $N = A(Q_{01} Q_{23}, Q_{02} Q_{13}, Q_{03} Q_{12})$
of a tetrahedron `T`. -/
def quadrancePairingArchimedes (B : LinearMap.BilinForm F V) (T : Affine.Simplex F P 3) : F :=
  archimedes
    (segQuadrance B (T.points 0) (T.points 1) * segQuadrance B (T.points 2) (T.points 3))
    (segQuadrance B (T.points 0) (T.points 2) * segQuadrance B (T.points 1) (T.points 3))
    (segQuadrance B (T.points 0) (T.points 3) * segQuadrance B (T.points 1) (T.points 2))

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».quadrancePairingArchimedes`. -/
theorem quadrancePairingArchimedes_def (B : LinearMap.BilinForm F V)
    (T : Affine.Simplex F P 3) :
    quadrancePairingArchimedes B T =
      archimedes
        (segQuadrance B (T.points 0) (T.points 1) * segQuadrance B (T.points 2) (T.points 3))
        (segQuadrance B (T.points 0) (T.points 2) * segQuadrance B (T.points 1) (T.points 3))
        (segQuadrance B (T.points 0) (T.points 3) * segQuadrance B (T.points 1) (T.points 2)) :=
  rfl

/-- The Richardson number $K = 16 \mathcal{V}^2 / (\mathcal{A}_{012} \mathcal{A}_{013}
\mathcal{A}_{023} \mathcal{A}_{123})$ of a tetrahedron `T`. -/
def richardsonNumber (B : LinearMap.BilinForm F V) (T : Affine.Simplex F P 3) : F :=
  16 * tetQuadrume B T ^ 2 /
    (faceQuadrea B T 0 * faceQuadrea B T 1 * faceQuadrea B T 2 * faceQuadrea B T 3)

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».richardsonNumber`. -/
theorem richardsonNumber_def (B : LinearMap.BilinForm F V) (T : Affine.Simplex F P 3) :
    richardsonNumber B T =
      16 * tetQuadrume B T ^ 2 /
        (faceQuadrea B T 0 * faceQuadrea B T 1 * faceQuadrea B T 2 * faceQuadrea B T 3) :=
  rfl

/-- The $B$-midplane of two points `A` and `C`, defined as the plane through the midpoint
`AffineMap.lineMap A C (2 : F)⁻¹` $B$-perpendicular to `C -ᵥ A`. -/
def midplane (B : LinearMap.BilinForm F V) (A C : P) : AffineSubspace F P :=
  perpPlane B (AffineMap.lineMap A C (2 : F)⁻¹) (C -ᵥ A)

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».midplane`. -/
theorem midplane_def (B : LinearMap.BilinForm F V) (A C : P) :
    midplane B A C = perpPlane B (AffineMap.lineMap A C (2 : F)⁻¹) (C -ᵥ A) :=
  rfl

/-- Equivalence of `midplane` with `perpPlane` at `midpoint F A C` when `Invertible (2 : F)`. -/
theorem midplane_eq_perpPlane_midpoint [Invertible (2 : F)] (B : LinearMap.BilinForm F V)
    (A C : P) :
    midplane B A C = perpPlane B (midpoint F A C) (C -ᵥ A) := by
  rw [midplane_def, midpoint, invOf_eq_inv]

/-- Membership characterization for `Papers.«arxiv-1905.12174».midplane`. -/
@[simp, grind =]
theorem mem_midplane_iff (B : LinearMap.BilinForm F V) (A C X : P) :
    X ∈ midplane B A C ↔ B (C -ᵥ A) (X -ᵥ AffineMap.lineMap A C (2 : F)⁻¹) = 0 :=
  Iff.rfl

/-- When `2 ≠ 0` in `F` and `B` is symmetric, `X` lies on the $B$-midplane of `A` and `C`
if and only if $Q_B(\overrightarrow{XC}) = Q_B(\overrightarrow{XA})$. -/
theorem mem_midplane_iff_quadrance_eq {B : LinearMap.BilinForm F V} (h2 : (2 : F) ≠ 0)
    (hB : B.IsSymm) (A C X : P) :
    X ∈ midplane B A C ↔ quadrance B (C -ᵥ X) = quadrance B (A -ᵥ X) := by
  let M := AffineMap.lineMap A C (2 : F)⁻¹
  let u : V := (2 : F)⁻¹ • (C -ᵥ A)
  let w : V := X -ᵥ M
  have hu2 : (1 - (2 : F)⁻¹) = (2 : F)⁻¹ := by
    field_simp
    ring
  have hCM : C -ᵥ M = u := by
    rw [AffineMap.right_vsub_lineMap, hu2]
  have hAM : A -ᵥ M = -u := by
    rw [AffineMap.left_vsub_lineMap, ← neg_vsub_eq_vsub_rev C A, smul_neg]
  have hCX : C -ᵥ X = u - w := by
    rw [← hCM, vsub_sub_vsub_cancel_right]
  have hAX : A -ᵥ X = -(u + w) := by
    rw [← vsub_add_vsub_cancel A M X, hAM]
    change -u + (M -ᵥ X) = -(u + w)
    rw [← neg_vsub_eq_vsub_rev X M]
    change -u + -w = -(u + w)
    rw [neg_add]
  have hdiff : quadrance B (C -ᵥ X) - quadrance B (A -ᵥ X) = -(2 * B (C -ᵥ A) w) := by
    rw [hCX, hAX, quadrance_neg]
    simp only [quadrance_apply, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]
    rw [hB.eq w u]
    have hBu : B u w = (2 : F)⁻¹ * B (C -ᵥ A) w := by
      simp [u, smul_eq_mul]
    have h4 : (2 : F) * ((2 : F)⁻¹ * B (C -ᵥ A) w) = B (C -ᵥ A) w := by
      rw [← mul_assoc, mul_inv_cancel₀ h2, one_mul]
    calc
      B u u - B u w - (B u w - B w w) - (B u u + B u w + (B u w + B w w)) =
          -(4 * B u w) := by ring
      _ = -(2 * (2 * ((2 : F)⁻¹ * B (C -ᵥ A) w))) := by rw [hBu]; ring
      _ = -(2 * B (C -ᵥ A) w) := by rw [h4]
  rw [mem_midplane_iff]
  conv_rhs => rw [← sub_eq_zero, hdiff, neg_eq_zero, mul_eq_zero]
  simp [h2, w, M]

/-- Symmetry of the $B$-midplane in its two endpoints when `2 ≠ 0` and `B` is symmetric. -/
theorem midplane_comm {B : LinearMap.BilinForm F V} (h2 : (2 : F) ≠ 0) (hB : B.IsSymm)
    (A C : P) :
    midplane B A C = midplane B C A := by
  ext X
  rw [mem_midplane_iff_quadrance_eq h2 hB, mem_midplane_iff_quadrance_eq h2 hB, eq_comm]

end TetrahedronInvariants

/-! ### 4. Affine-equivalence invariance -/

section AffineEquivInvariance

variable {F V V₂ P P₂ : Type*} [Field F] [AddCommGroup V] [AddCommGroup V₂]
  [Module F V] [Module F V₂] [AddTorsor V P] [AddTorsor V₂ P₂]

private lemma affineEquiv_linear_symm_vsub (e : P ≃ᵃ[F] P₂) (A C : P) :
    e.linear.symm (e C -ᵥ e A) = C -ᵥ A := by
  rw [← AffineEquiv.coe_coe e, ← e.toAffineMap.linear_apply_vsub C A]
  simp

/-- Affine equivalences preserve segment quadrance under congruent bilinear forms. -/
@[simp]
theorem segQuadrance_map (e : P ≃ᵃ[F] P₂) (B : LinearMap.BilinForm F V) (A C : P) :
    segQuadrance (LinearMap.BilinForm.congr e.linear B) (e A) (e C) = segQuadrance B A C := by
  simp [segQuadrance_def, affineEquiv_linear_symm_vsub]

/-- Affine equivalences preserve triangle quadrea under congruent bilinear forms. -/
@[simp]
theorem quadrea_map (e : P ≃ᵃ[F] P₂) (B : LinearMap.BilinForm F V) (A₀ A₁ A₂ : P) :
    quadrea (LinearMap.BilinForm.congr e.linear B) (e A₀) (e A₁) (e A₂) =
      quadrea B A₀ A₁ A₂ := by
  simp [quadrea_def]

private lemma simplex_map_points (e : P ≃ᵃ[F] P₂) (T : Affine.Simplex F P 3) (i : Fin 4) :
    (T.map e.toAffineMap e.injective).points i = e (T.points i) :=
  rfl

/-- Affine equivalences preserve tetrahedral face quadreas. -/
@[simp]
theorem faceQuadrea_map (e : P ≃ᵃ[F] P₂) (B : LinearMap.BilinForm F V)
    (T : Affine.Simplex F P 3) (m : Fin 4) :
    faceQuadrea (LinearMap.BilinForm.congr e.linear B) (T.map e.toAffineMap e.injective) m =
      faceQuadrea B T m := by
  rw [faceQuadrea_def, faceQuadrea_def]
  simp only [simplex_map_points, quadrea_map]

/-- Affine equivalences preserve tetrahedral quadrume. -/
@[simp]
theorem tetQuadrume_map (e : P ≃ᵃ[F] P₂) (B : LinearMap.BilinForm F V)
    (T : Affine.Simplex F P 3) :
    tetQuadrume (LinearMap.BilinForm.congr e.linear B) (T.map e.toAffineMap e.injective) =
      tetQuadrume B T := by
  rw [tetQuadrume_def, tetQuadrume_def]
  simp only [simplex_map_points, segQuadrance_map]

/-- Affine equivalences preserve tetrahedral dihedral spreads. -/
@[simp]
theorem dihedralSpread_map (e : P ≃ᵃ[F] P₂) (B : LinearMap.BilinForm F V)
    (T : Affine.Simplex F P 3) (i j : Fin 4) :
    dihedralSpread (LinearMap.BilinForm.congr e.linear B) (T.map e.toAffineMap e.injective) i j =
      dihedralSpread B T i j := by
  rw [dihedralSpread_def, dihedralSpread_def]
  simp only [simplex_map_points, segQuadrance_map, tetQuadrume_map, faceQuadrea_map]

/-- Affine equivalences preserve the $4 \times 4$ dihedral spread determinant `tetSpreadDet4`. -/
@[simp]
theorem tetSpreadDet4_map (e : P ≃ᵃ[F] P₂) (B : LinearMap.BilinForm F V)
    (T : Affine.Simplex F P 3) :
    tetSpreadDet4 (LinearMap.BilinForm.congr e.linear B) (T.map e.toAffineMap e.injective) =
      tetSpreadDet4 B T := by
  simp [tetSpreadDet4_def]

/-- Affine equivalences preserve `quadrancePairingArchimedes`. -/
@[simp]
theorem quadrancePairingArchimedes_map (e : P ≃ᵃ[F] P₂) (B : LinearMap.BilinForm F V)
    (T : Affine.Simplex F P 3) :
    quadrancePairingArchimedes (LinearMap.BilinForm.congr e.linear B)
        (T.map e.toAffineMap e.injective) =
      quadrancePairingArchimedes B T := by
  rw [quadrancePairingArchimedes_def, quadrancePairingArchimedes_def]
  simp only [simplex_map_points, segQuadrance_map]

/-- Affine equivalences preserve the Richardson number `richardsonNumber`. -/
@[simp]
theorem richardsonNumber_map (e : P ≃ᵃ[F] P₂) (B : LinearMap.BilinForm F V)
    (T : Affine.Simplex F P 3) :
    richardsonNumber (LinearMap.BilinForm.congr e.linear B) (T.map e.toAffineMap e.injective) =
      richardsonNumber B T := by
  simp [richardsonNumber_def]

/-- Affine equivalences preserve membership in perpendicular planes. -/
theorem mem_perpPlane_map (e : P ≃ᵃ[F] P₂) (B : LinearMap.BilinForm F V) (A X : P) (v : V) :
    e X ∈ perpPlane (LinearMap.BilinForm.congr e.linear B) (e A) (e.linear v) ↔
      X ∈ perpPlane B A v := by
  simp [mem_perpPlane_iff, affineEquiv_linear_symm_vsub]

/-- Affine equivalences preserve membership in midplanes. -/
theorem mem_midplane_map (e : P ≃ᵃ[F] P₂) (B : LinearMap.BilinForm F V) (A C X : P) :
    e X ∈ midplane (LinearMap.BilinForm.congr e.linear B) (e A) (e C) ↔
      X ∈ midplane B A C := by
  rw [midplane_def, midplane_def, ← e.apply_lineMap A C (2 : F)⁻¹,
    ← AffineEquiv.coe_coe e, ← e.toAffineMap.linear_apply_vsub C A, AffineEquiv.coe_linear]
  exact mem_perpPlane_map e B (AffineMap.lineMap A C (2 : F)⁻¹) X (C -ᵥ A)

end AffineEquivInvariance

end Papers.arxiv_1905_12174
