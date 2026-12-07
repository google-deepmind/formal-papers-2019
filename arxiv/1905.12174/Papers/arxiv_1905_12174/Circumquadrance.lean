module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Gennady Arshad Notowidigdo, "A rational trigonometric relationship between the dihedral angles of
   a tetrahedron and its circumradius", arXiv:1905.12174v4, https://arxiv.org/abs/1905.12174 (also
   published in JGG, 24(2), 2020, 207-216). Original paper copyright (c) 2019-2020 the author,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_1905_12174.StandardTetrahedron

/-!
# Circumquadrance and Dihedral Spread Identities for General Tetrahedra

General affine-space theorems for the $B$-circumcentre, $B$-circumquadrance, Crelle's
circumquadrance formula, the circumquadrance dihedral spread theorem, the dihedral spread ratio
theorem, and the Richardson number of a tetrahedron equipped with a nondegenerate symmetric
bilinear form in $3$-dimensional affine space, following Gennady Arshad Notowidigdo, *A rational
trigonometric relationship between the dihedral angles of a tetrahedron and its circumradius*
(`arXiv:1905.12174v4`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-1905.12174»`:

- **Tetrahedron $B$-circumcentre and $B$-circumquadrance**: `existsUnique_mem_midplane`,
  `circumcenter`, `circumcenter_def`, `circumcenter_mem_midplane`,
  `eq_circumcenter_of_mem_midplane`, `circumcenter_map`, `circumcenter_stdTetrahedron`,
  `circumquadrance`, `circumquadrance_def`, `segQuadrance_circumcenter_eq_circumquadrance`,
  `circumquadrance_map`, `circumquadrance_stdTetrahedron`, `tetQuadrume_ne_zero`.
- **Crelle's circumquadrance formula and main dihedral spread identities**:
  `crelle_circumquadrance`, `quadreas_sq_mul_spreadDet4_eq`,
  `quadreas_sq_mul_spreadDet4_eq_mul_archimedes`, `dihedralSpread_mul_div_quadrance_mul_eq`,
  `tetSpreadDet4_eq_richardsonNumber_sq_mul`, `richardsonNumber_ne_zero`,
  `circumquadrance_eq_tetSpreadDet4_div`.
- **Counterexample and intended-domain non-vacuity witnesses**:
  `erratum_thm6_archimedes_not_injective`, `lorentzBilinForm`, `lorentzTetrahedron`, and joint
  hypothesis witnesses over `ℝ`, `ℚ`, `ZMod 5`, and `ZMod 3`.

## Source correspondence

- `\subsection{Circumquadrance of tetrahedron}` (`arXiv:1905.12174v4`, `main.tex` lines 462–540):
  - Tetrahedron $B$-circumcentre theorem (`main.tex` lines 462–465): `existsUnique_mem_midplane`,
    `circumcenter`, `circumcenter_mem_midplane`, `eq_circumcenter_of_mem_midplane`.
  - $B$-circumquadrance (`main.tex` lines 518–520): `circumquadrance`,
    `segQuadrance_circumcenter_eq_circumquadrance`.
  - Crelle's circumquadrance formula (`main.tex` lines 532–540): `crelle_circumquadrance`.
- `\section{Main result}` (`arXiv:1905.12174v4`, `main.tex` lines 567–735):
  - Circumquadrance dihedral spread theorem (`main.tex` lines 567–588):
    `quadreas_sq_mul_spreadDet4_eq`.
  - Alternative $N$-form (`main.tex` lines 640–649):
    `quadreas_sq_mul_spreadDet4_eq_mul_archimedes`.
  - Dihedral spread ratio theorem (`main.tex` lines 669–678):
    `dihedralSpread_mul_div_quadrance_mul_eq`.
  - Richardson number identities $M = K^2 N$ and $R = M / (4 \mathcal{V} K^2)$
    (`main.tex` lines 718–735): `tetSpreadDet4_eq_richardsonNumber_sq_mul`,
    `richardsonNumber_ne_zero`, `circumquadrance_eq_tetSpreadDet4_div`.

## Formalization notes

- **Proof-step gap in `\section{Main result}` (`main.tex` lines 688–715)**:
  the printed proof of the dihedral spread ratio theorem deduces componentwise equality of the
  three opposite-edge pairs from equality of Archimedes's function
  $A(x_1, x_2, x_3) = A(y_1, y_2, y_3)$. In fact, `archimedes` is not injective even up to
  argument order, as witnessed by `archimedes (1 : ℚ) 1 0 = 0 = archimedes 1 1 4` with
  `(0 : ℚ) ≠ 4` (`erratum_thm6_archimedes_not_injective`). The theorem statement itself remains
  true (when the edge quadrances and face quadreas are nonzero) and is proved directly from
  `dihedralSpread_eq`.
-/

@[expose] public section

namespace Papers.arxiv_1905_12174

/-! ### 1. Standard-tetrahedron reduction helpers -/

section ReductionHelpers

variable {F V P : Type*} [Field F] [AddCommGroup V] [Module F V] [AddTorsor V P]

private lemma isSymm_congr {V₂ : Type*} [AddCommGroup V₂] [Module F V₂]
    (e : V ≃ₗ[F] V₂) {B : LinearMap.BilinForm F V} (hB : B.IsSymm) :
    (LinearMap.BilinForm.congr e B).IsSymm :=
  ⟨fun x y ↦ (LinearMap.BilinForm.congr_apply e B x y).trans <|
    (hB.eq _ _).trans (LinearMap.BilinForm.congr_apply e B y x).symm⟩

private lemma exists_stdParams_of_tetrahedron (hdim : Module.finrank F V = 3)
    {B : LinearMap.BilinForm F V} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (T : Affine.Simplex F P 3) :
    ∃ a₁ a₂ a₃ b₁ b₂ b₃ : F,
      stdDelta a₁ a₂ a₃ b₁ b₂ b₃ ≠ 0 ∧
      LinearMap.BilinForm.congr (stdTetrahedronEquiv hdim T).linear B =
        stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃ := by
  let e := stdTetrahedronEquiv hdim T
  let Bstd := LinearMap.BilinForm.congr e.linear B
  have hBstd : Bstd.IsSymm := isSymm_congr e.linear hB
  have hndstd : Bstd.Nondegenerate :=
    (LinearMap.BilinForm.nondegenerate_congr_iff e.linear).mpr hnd
  have hBeq := stdBilinForm_eq_of_isSymm hBstd
  refine ⟨_, _, _, _, _, _, ?_, hBeq⟩
  rw [← nondegenerate_stdBilinForm_iff, ← hBeq]
  exact hndstd

end ReductionHelpers

/-! ### 2. Tetrahedron B-circumcentre, B-circumquadrance, and nonzero quadrume -/

section Circumcenter

variable {F V P : Type*} [Field F] [AddCommGroup V] [Module F V] [AddTorsor V P]

/-- **Tetrahedron $B$-circumcentre theorem**: in a $3$-dimensional affine space over a field of
characteristic `≠ 2`, equipped with a nondegenerate symmetric bilinear form `B`, the six
$B$-midplanes of any tetrahedron `T` meet at a unique point. -/
theorem existsUnique_mem_midplane (h2 : (2 : F) ≠ 0) (hdim : Module.finrank F V = 3)
    {B : LinearMap.BilinForm F V} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (T : Affine.Simplex F P 3) :
    ∃! C : P, ∀ i j : Fin 4, i < j → C ∈ midplane B (T.points i) (T.points j) := by
  obtain ⟨a₁, a₂, a₃, b₁, b₂, b₃, hΔ, hBeq⟩ :=
    exists_stdParams_of_tetrahedron hdim hB hnd T
  let e := stdTetrahedronEquiv hdim T
  obtain ⟨C₀, hC₀, huniq⟩ := existsUnique_mem_midplane_stdTetrahedron h2 hΔ
  have he : ∀ k : Fin 4, e (T.points k) = (stdTetrahedron F).points k := fun k ↦
    (stdTetrahedronEquiv_apply_points hdim T k).trans (stdTetrahedron_points F k).symm
  refine ⟨e.symm C₀, ?_, ?_⟩
  · intro i j hij
    rw [← mem_midplane_map e B (T.points i) (T.points j) (e.symm C₀), e.apply_symm_apply,
      he i, he j, hBeq]
    exact hC₀ i j hij
  · intro C' hC'
    rw [eq_comm, AffineEquiv.symm_apply_eq]
    refine (huniq (e C') fun i j hij ↦ ?_).symm
    rw [← he i, ← he j, ← hBeq, mem_midplane_map]
    exact hC' i j hij

/-- The unique $B$-circumcentre of a tetrahedron `T` in a $3$-dimensional affine space over a field
of characteristic `≠ 2`, for a nondegenerate symmetric bilinear form `B`. -/
noncomputable def circumcenter (h2 : (2 : F) ≠ 0) (hdim : Module.finrank F V = 3)
    {B : LinearMap.BilinForm F V} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (T : Affine.Simplex F P 3) : P :=
  (existsUnique_mem_midplane h2 hdim hB hnd T).choose

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».circumcenter`. -/
theorem circumcenter_def (h2 : (2 : F) ≠ 0) (hdim : Module.finrank F V = 3)
    {B : LinearMap.BilinForm F V} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (T : Affine.Simplex F P 3) :
    circumcenter h2 hdim hB hnd T =
      (existsUnique_mem_midplane h2 hdim hB hnd T).choose :=
  rfl

/-- The $B$-circumcentre of `T` lies on `midplane B (T.points i) (T.points j)` for all
`i j : Fin 4`. -/
theorem circumcenter_mem_midplane (h2 : (2 : F) ≠ 0) (hdim : Module.finrank F V = 3)
    {B : LinearMap.BilinForm F V} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (T : Affine.Simplex F P 3) (i j : Fin 4) :
    circumcenter h2 hdim hB hnd T ∈ midplane B (T.points i) (T.points j) := by
  rw [circumcenter_def]
  have hspec := (existsUnique_mem_midplane h2 hdim hB hnd T).choose_spec.1
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hspec i j hij
  · rw [mem_midplane_iff_quadrance_eq h2 hB]
  · rw [midplane_comm h2 hB]
    exact hspec j i hji

/-- Uniqueness characterization of `Papers.«arxiv-1905.12174».circumcenter`: any point lying on all
six $B$-midplanes `i < j` of `T` equals `circumcenter h2 hdim hB hnd T`. -/
theorem eq_circumcenter_of_mem_midplane (h2 : (2 : F) ≠ 0) (hdim : Module.finrank F V = 3)
    {B : LinearMap.BilinForm F V} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (T : Affine.Simplex F P 3) {C : P}
    (hC : ∀ i j : Fin 4, i < j → C ∈ midplane B (T.points i) (T.points j)) :
    C = circumcenter h2 hdim hB hnd T :=
  (existsUnique_mem_midplane h2 hdim hB hnd T).choose_spec.2 C hC

/-- Affine equivalences preserve the $B$-circumcentre under congruent bilinear forms. -/
theorem circumcenter_map {V₂ P₂ : Type*} [AddCommGroup V₂] [Module F V₂] [AddTorsor V₂ P₂]
    (e : P ≃ᵃ[F] P₂) (h2 : (2 : F) ≠ 0) (hdim : Module.finrank F V = 3)
    {B : LinearMap.BilinForm F V} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (T : Affine.Simplex F P 3) :
    circumcenter h2 (e.linear.finrank_eq.symm.trans hdim)
        ⟨fun x y ↦ (LinearMap.BilinForm.congr_apply e.linear B x y).trans <|
          (hB.eq _ _).trans (LinearMap.BilinForm.congr_apply e.linear B y x).symm⟩
        ((LinearMap.BilinForm.nondegenerate_congr_iff e.linear).mpr hnd)
        (T.map e.toAffineMap e.injective) =
      e (circumcenter h2 hdim hB hnd T) := by
  symm
  refine eq_circumcenter_of_mem_midplane h2 _ _ _ _ fun i j _ ↦ ?_
  change e (circumcenter h2 hdim hB hnd T) ∈
    midplane (LinearMap.BilinForm.congr e.linear B) (e (T.points i)) (e (T.points j))
  rw [mem_midplane_map]
  exact circumcenter_mem_midplane h2 hdim hB hnd T i j

/-- On the Standard tetrahedron with `stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃`, `circumcenter` equals
`stdCircumcenter a₁ a₂ a₃ b₁ b₂ b₃`. -/
theorem circumcenter_stdTetrahedron (h2 : (2 : F) ≠ 0)
    {a₁ a₂ a₃ b₁ b₂ b₃ : F} (hΔ : stdDelta a₁ a₂ a₃ b₁ b₂ b₃ ≠ 0) :
    circumcenter h2 (Module.finrank_fin_fun F)
        (isSymm_stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃)
        ((nondegenerate_stdBilinForm_iff a₁ a₂ a₃ b₁ b₂ b₃).mpr hΔ)
        (stdTetrahedron F) =
      stdCircumcenter a₁ a₂ a₃ b₁ b₂ b₃ := by
  symm
  refine eq_circumcenter_of_mem_midplane h2 _ _ _ _ fun i j _ ↦ ?_
  simpa only [stdTetrahedron_points] using stdCircumcenter_mem_midplane h2 hΔ i j

/-- The $B$-circumquadrance of a tetrahedron `T`, defined as the $B$-segment quadrance from
`circumcenter h2 hdim hB hnd T` to `T.points 0`. -/
noncomputable def circumquadrance (h2 : (2 : F) ≠ 0) (hdim : Module.finrank F V = 3)
    {B : LinearMap.BilinForm F V} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (T : Affine.Simplex F P 3) : F :=
  segQuadrance B (circumcenter h2 hdim hB hnd T) (T.points 0)

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».circumquadrance`. -/
theorem circumquadrance_def (h2 : (2 : F) ≠ 0) (hdim : Module.finrank F V = 3)
    {B : LinearMap.BilinForm F V} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (T : Affine.Simplex F P 3) :
    circumquadrance h2 hdim hB hnd T =
      segQuadrance B (circumcenter h2 hdim hB hnd T) (T.points 0) :=
  rfl

/-- Every vertex `T.points i` has segment quadrance `circumquadrance h2 hdim hB hnd T` from
`circumcenter h2 hdim hB hnd T`. -/
theorem segQuadrance_circumcenter_eq_circumquadrance (h2 : (2 : F) ≠ 0)
    (hdim : Module.finrank F V = 3) {B : LinearMap.BilinForm F V} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) (T : Affine.Simplex F P 3) (i : Fin 4) :
    segQuadrance B (circumcenter h2 hdim hB hnd T) (T.points i) =
      circumquadrance h2 hdim hB hnd T := by
  rw [circumquadrance_def, segQuadrance_def, segQuadrance_def]
  have hm := circumcenter_mem_midplane h2 hdim hB hnd T 0 i
  rwa [mem_midplane_iff_quadrance_eq h2 hB] at hm

/-- Affine equivalences preserve the $B$-circumquadrance under congruent bilinear forms. -/
theorem circumquadrance_map {V₂ P₂ : Type*} [AddCommGroup V₂] [Module F V₂] [AddTorsor V₂ P₂]
    (e : P ≃ᵃ[F] P₂) (h2 : (2 : F) ≠ 0) (hdim : Module.finrank F V = 3)
    {B : LinearMap.BilinForm F V} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (T : Affine.Simplex F P 3) :
    circumquadrance h2 (e.linear.finrank_eq.symm.trans hdim)
        ⟨fun x y ↦ (LinearMap.BilinForm.congr_apply e.linear B x y).trans <|
          (hB.eq _ _).trans (LinearMap.BilinForm.congr_apply e.linear B y x).symm⟩
        ((LinearMap.BilinForm.nondegenerate_congr_iff e.linear).mpr hnd)
        (T.map e.toAffineMap e.injective) =
      circumquadrance h2 hdim hB hnd T := by
  rw [circumquadrance_def, circumquadrance_def, circumcenter_map]
  exact segQuadrance_map e B (circumcenter h2 hdim hB hnd T) (T.points 0)

/-- On the Standard tetrahedron with `stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃`, `circumquadrance` equals
`stdCircumquadrance a₁ a₂ a₃ b₁ b₂ b₃`. -/
theorem circumquadrance_stdTetrahedron (h2 : (2 : F) ≠ 0)
    {a₁ a₂ a₃ b₁ b₂ b₃ : F} (hΔ : stdDelta a₁ a₂ a₃ b₁ b₂ b₃ ≠ 0) :
    circumquadrance h2 (Module.finrank_fin_fun F)
        (isSymm_stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃)
        ((nondegenerate_stdBilinForm_iff a₁ a₂ a₃ b₁ b₂ b₃).mpr hΔ)
        (stdTetrahedron F) =
      stdCircumquadrance a₁ a₂ a₃ b₁ b₂ b₃ := by
  rw [circumquadrance_def, circumcenter_stdTetrahedron h2 hΔ, stdTetrahedron_points]
  exact segQuadrance_stdCircumcenter_stdPoints h2 hΔ 0

/-- The $B$-quadrume `tetQuadrume B T` is nonzero whenever `2 ≠ 0`, `Module.finrank F V = 3`,
and `B` is symmetric and nondegenerate. -/
theorem tetQuadrume_ne_zero (h2 : (2 : F) ≠ 0) (hdim : Module.finrank F V = 3)
    {B : LinearMap.BilinForm F V} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (T : Affine.Simplex F P 3) :
    tetQuadrume B T ≠ 0 := by
  obtain ⟨a₁, a₂, a₃, b₁, b₂, b₃, hΔ, hBeq⟩ :=
    exists_stdParams_of_tetrahedron hdim hB hnd T
  let e := stdTetrahedronEquiv hdim T
  rw [← tetQuadrume_map e B T, hBeq, map_stdTetrahedronEquiv_eq]
  exact tetQuadrume_ne_zero_of_nondegenerate h2 hΔ

end Circumcenter

/-! ### 3. Main rational-trigonometric identities in general 3D affine space -/

section MainTheorems

variable {F V P : Type*} [Field F] [AddCommGroup V] [Module F V] [AddTorsor V P]

private lemma circumquadrance_eq_of_bilin_eq (h2 : (2 : F) ≠ 0) (hdim : Module.finrank F V = 3)
    {B₁ B₂ : LinearMap.BilinForm F V} (hB₁ : B₁.IsSymm) (hnd₁ : B₁.Nondegenerate)
    (hB₂ : B₂.IsSymm) (hnd₂ : B₂.Nondegenerate) (hBeq : B₁ = B₂)
    (T₁ T₂ : Affine.Simplex F P 3) (hTeq : T₁ = T₂) :
    circumquadrance h2 hdim hB₁ hnd₁ T₁ = circumquadrance h2 hdim hB₂ hnd₂ T₂ := by
  subst hBeq hTeq
  rfl

private lemma circumquadrance_stdEquiv (h2 : (2 : F) ≠ 0) (hdim : Module.finrank F V = 3)
    {B : LinearMap.BilinForm F V} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (T : Affine.Simplex F P 3) {a₁ a₂ a₃ b₁ b₂ b₃ : F}
    (hΔ : stdDelta a₁ a₂ a₃ b₁ b₂ b₃ ≠ 0)
    (hBeq : LinearMap.BilinForm.congr (stdTetrahedronEquiv hdim T).linear B =
      stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) :
    circumquadrance h2 hdim hB hnd T = stdCircumquadrance a₁ a₂ a₃ b₁ b₂ b₃ := by
  let e := stdTetrahedronEquiv hdim T
  rw [← circumquadrance_map e h2 hdim hB hnd T,
    circumquadrance_eq_of_bilin_eq h2 (Module.finrank_fin_fun F) _ _
      (isSymm_stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃)
      ((nondegenerate_stdBilinForm_iff a₁ a₂ a₃ b₁ b₂ b₃).mpr hΔ)
      hBeq (T.map e.toAffineMap e.injective) (stdTetrahedron F)
      (map_stdTetrahedronEquiv_eq hdim T),
    circumquadrance_stdTetrahedron h2 hΔ]

/-- **Crelle's circumquadrance formula**: for any tetrahedron `T` in a $3$-dimensional affine space
over a field of characteristic `≠ 2`, equipped with a nondegenerate symmetric bilinear form `B`,
`4 * tetQuadrume B T * circumquadrance h2 hdim hB hnd T = quadrancePairingArchimedes B T`. -/
theorem crelle_circumquadrance (h2 : (2 : F) ≠ 0) (hdim : Module.finrank F V = 3)
    {B : LinearMap.BilinForm F V} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (T : Affine.Simplex F P 3) :
    4 * tetQuadrume B T * circumquadrance h2 hdim hB hnd T =
      quadrancePairingArchimedes B T := by
  obtain ⟨a₁, a₂, a₃, b₁, b₂, b₃, hΔ, hBeq⟩ :=
    exists_stdParams_of_tetrahedron hdim hB hnd T
  let e := stdTetrahedronEquiv hdim T
  rw [circumquadrance_stdEquiv h2 hdim hB hnd T hΔ hBeq,
    ← tetQuadrume_map e B T, ← quadrancePairingArchimedes_map e B T,
    hBeq, map_stdTetrahedronEquiv_eq]
  exact std_crelle_circumquadrance h2 hΔ

/-- **Circumquadrance dihedral spread theorem**: when all four face quadreas of `T` are nonzero,
`(A₀ * A₁ * A₂ * A₃) ^ 2 * tetSpreadDet4 B T = 1024 * tetQuadrume B T ^ 5 * R`. -/
theorem quadreas_sq_mul_spreadDet4_eq (h2 : (2 : F) ≠ 0) (hdim : Module.finrank F V = 3)
    {B : LinearMap.BilinForm F V} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (T : Affine.Simplex F P 3) (hA : ∀ m : Fin 4, faceQuadrea B T m ≠ 0) :
    (faceQuadrea B T 0 * faceQuadrea B T 1 * faceQuadrea B T 2 * faceQuadrea B T 3) ^ 2 *
        tetSpreadDet4 B T =
      1024 * tetQuadrume B T ^ 5 * circumquadrance h2 hdim hB hnd T := by
  obtain ⟨a₁, a₂, a₃, b₁, b₂, b₃, hΔ, hBeq⟩ :=
    exists_stdParams_of_tetrahedron hdim hB hnd T
  let e := stdTetrahedronEquiv hdim T
  have hAstd : ∀ m : Fin 4,
      faceQuadrea (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) m ≠ 0 := by
    intro m
    rw [← map_stdTetrahedronEquiv_eq hdim T, ← hBeq, faceQuadrea_map]
    exact hA m
  have hD : stdD a₁ a₂ a₃ b₁ b₂ b₃ ≠ 0 := by
    have h0 := hAstd 0
    rw [faceQuadrea_stdTetrahedron_zero] at h0
    exact right_ne_zero_of_mul h0
  have hα₁ : stdAlpha₁ a₂ a₃ b₁ ≠ 0 := by
    have h1 := hAstd 1
    rw [faceQuadrea_stdTetrahedron_one] at h1
    exact right_ne_zero_of_mul h1
  have hα₂ : stdAlpha₂ a₁ a₃ b₂ ≠ 0 := by
    have h2' := hAstd 2
    rw [faceQuadrea_stdTetrahedron_two] at h2'
    exact right_ne_zero_of_mul h2'
  have hα₃ : stdAlpha₃ a₁ a₂ b₃ ≠ 0 := by
    have h3 := hAstd 3
    rw [faceQuadrea_stdTetrahedron_three] at h3
    exact right_ne_zero_of_mul h3
  rw [circumquadrance_stdEquiv h2 hdim hB hnd T hΔ hBeq,
    ← faceQuadrea_map e B T 0, ← faceQuadrea_map e B T 1,
    ← faceQuadrea_map e B T 2, ← faceQuadrea_map e B T 3,
    ← tetSpreadDet4_map e B T, ← tetQuadrume_map e B T,
    hBeq, map_stdTetrahedronEquiv_eq]
  exact std_quadreas_sq_mul_spreadDet4_eq h2 hΔ hα₁ hα₂ hα₃ hD

/-- Alternative form of the circumquadrance dihedral spread theorem:
`(A₀ * A₁ * A₂ * A₃) ^ 2 * tetSpreadDet4 B T = 256 * tetQuadrume B T ^ 4 * N`. -/
theorem quadreas_sq_mul_spreadDet4_eq_mul_archimedes (h2 : (2 : F) ≠ 0)
    (hdim : Module.finrank F V = 3) {B : LinearMap.BilinForm F V} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) (T : Affine.Simplex F P 3)
    (hA : ∀ m : Fin 4, faceQuadrea B T m ≠ 0) :
    (faceQuadrea B T 0 * faceQuadrea B T 1 * faceQuadrea B T 2 * faceQuadrea B T 3) ^ 2 *
        tetSpreadDet4 B T =
      256 * tetQuadrume B T ^ 4 * quadrancePairingArchimedes B T := by
  rw [quadreas_sq_mul_spreadDet4_eq h2 hdim hB hnd T hA]
  calc
    1024 * tetQuadrume B T ^ 5 * circumquadrance h2 hdim hB hnd T =
        256 * tetQuadrume B T ^ 4 *
          (4 * tetQuadrume B T * circumquadrance h2 hdim hB hnd T) := by
      ring
    _ = 256 * tetQuadrume B T ^ 4 * quadrancePairingArchimedes B T := by
      rw [crelle_circumquadrance h2 hdim hB hnd T]

private lemma dihedralSpread_mul_eq_richardsonNumber_mul (B : LinearMap.BilinForm F V)
    (T : Affine.Simplex F P 3) (hA : ∀ m : Fin 4, faceQuadrea B T m ≠ 0)
    {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hd : faceQuadrea B T k * faceQuadrea B T l * (faceQuadrea B T i * faceQuadrea B T j) =
      faceQuadrea B T 0 * faceQuadrea B T 1 * faceQuadrea B T 2 * faceQuadrea B T 3) :
    dihedralSpread B T i j * dihedralSpread B T k l =
      richardsonNumber B T *
        (segQuadrance B (T.points i) (T.points j) *
          segQuadrance B (T.points k) (T.points l)) := by
  rw [dihedralSpread_eq B T hij hik hil hjk hjl hkl,
    dihedralSpread_eq B T hkl hik.symm hjk.symm hil.symm hjl.symm hij,
    richardsonNumber_def, ← hd]
  have hAi := hA i
  have hAj := hA j
  have hAk := hA k
  have hAl := hA l
  field_simp
  ring

/-- **Dihedral spread ratio theorem**: when all four face quadreas and all six edge quadrances of
`T` are nonzero, each opposite-edge spread-product to quadrance-product ratio equals the Richardson
number `richardsonNumber B T`. -/
theorem dihedralSpread_mul_div_quadrance_mul_eq (B : LinearMap.BilinForm F V)
    (T : Affine.Simplex F P 3) (hA : ∀ m : Fin 4, faceQuadrea B T m ≠ 0)
    (hQ : ∀ i j : Fin 4, i ≠ j → segQuadrance B (T.points i) (T.points j) ≠ 0) :
    ((dihedralSpread B T 0 1 * dihedralSpread B T 2 3) /
        (segQuadrance B (T.points 0) (T.points 1) *
          segQuadrance B (T.points 2) (T.points 3)) = richardsonNumber B T) ∧
    ((dihedralSpread B T 0 2 * dihedralSpread B T 1 3) /
        (segQuadrance B (T.points 0) (T.points 2) *
          segQuadrance B (T.points 1) (T.points 3)) = richardsonNumber B T) ∧
    ((dihedralSpread B T 0 3 * dihedralSpread B T 1 2) /
        (segQuadrance B (T.points 0) (T.points 3) *
          segQuadrance B (T.points 1) (T.points 2)) = richardsonNumber B T) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [dihedralSpread_mul_eq_richardsonNumber_mul B T hA (i := 0) (j := 1) (k := 2) (l := 3)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by ring),
      mul_div_cancel_right₀ _ (mul_ne_zero (hQ 0 1 (by decide)) (hQ 2 3 (by decide)))]
  · rw [dihedralSpread_mul_eq_richardsonNumber_mul B T hA (i := 0) (j := 2) (k := 1) (l := 3)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by ring),
      mul_div_cancel_right₀ _ (mul_ne_zero (hQ 0 2 (by decide)) (hQ 1 3 (by decide)))]
  · rw [dihedralSpread_mul_eq_richardsonNumber_mul B T hA (i := 0) (j := 3) (k := 1) (l := 2)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by ring),
      mul_div_cancel_right₀ _ (mul_ne_zero (hQ 0 3 (by decide)) (hQ 1 2 (by decide)))]

/-- Factorization of `tetSpreadDet4 B T` in terms of `richardsonNumber B T` and
`quadrancePairingArchimedes B T`: `M = K ^ 2 * N` whenever all four face quadreas are nonzero. -/
theorem tetSpreadDet4_eq_richardsonNumber_sq_mul (B : LinearMap.BilinForm F V)
    (T : Affine.Simplex F P 3) (hA : ∀ m : Fin 4, faceQuadrea B T m ≠ 0) :
    tetSpreadDet4 B T = richardsonNumber B T ^ 2 * quadrancePairingArchimedes B T := by
  rw [tetSpreadDet4_def, spreadDet4_eq_archimedes, quadrancePairingArchimedes_def,
    dihedralSpread_mul_eq_richardsonNumber_mul B T hA (i := 0) (j := 1) (k := 2) (l := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by ring),
    dihedralSpread_mul_eq_richardsonNumber_mul B T hA (i := 0) (j := 2) (k := 1) (l := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by ring),
    dihedralSpread_mul_eq_richardsonNumber_mul B T hA (i := 0) (j := 3) (k := 1) (l := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by ring)]
  exact archimedes_smul _ _ _ _

/-- The Richardson number `richardsonNumber B T` is nonzero whenever `2 ≠ 0`,
`Module.finrank F V = 3`, `B` is symmetric and nondegenerate, and all four face quadreas of `T`
are nonzero. -/
theorem richardsonNumber_ne_zero (h2 : (2 : F) ≠ 0) (hdim : Module.finrank F V = 3)
    {B : LinearMap.BilinForm F V} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (T : Affine.Simplex F P 3) (hA : ∀ m : Fin 4, faceQuadrea B T m ≠ 0) :
    richardsonNumber B T ≠ 0 := by
  rw [richardsonNumber_def]
  have h16 : (16 : F) ≠ 0 := by
    have hpow : (16 : F) = (2 : F) ^ 4 := by norm_num
    rw [hpow]
    exact pow_ne_zero 4 h2
  have hV : tetQuadrume B T ≠ 0 := tetQuadrume_ne_zero h2 hdim hB hnd T
  have hnum : 16 * tetQuadrume B T ^ 2 ≠ 0 := mul_ne_zero h16 (pow_ne_zero 2 hV)
  have hden : faceQuadrea B T 0 * faceQuadrea B T 1 * faceQuadrea B T 2 *
      faceQuadrea B T 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hA 0) (hA 1)) (hA 2)) (hA 3)
  exact div_ne_zero hnum hden

/-- Explicit circumquadrance formula `R = M / (4 * V * K ^ 2)` in terms of `tetSpreadDet4 B T`,
`tetQuadrume B T`, and `richardsonNumber B T`. -/
theorem circumquadrance_eq_tetSpreadDet4_div (h2 : (2 : F) ≠ 0) (hdim : Module.finrank F V = 3)
    {B : LinearMap.BilinForm F V} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (T : Affine.Simplex F P 3) (hA : ∀ m : Fin 4, faceQuadrea B T m ≠ 0) :
    circumquadrance h2 hdim hB hnd T =
      tetSpreadDet4 B T / (4 * tetQuadrume B T * richardsonNumber B T ^ 2) := by
  rw [tetSpreadDet4_eq_richardsonNumber_sq_mul B T hA,
    ← crelle_circumquadrance h2 hdim hB hnd T]
  have hK : richardsonNumber B T ≠ 0 := richardsonNumber_ne_zero h2 hdim hB hnd T hA
  have hV : tetQuadrume B T ≠ 0 := tetQuadrume_ne_zero h2 hdim hB hnd T
  have h4 : (4 : F) ≠ 0 := by
    have hpow : (4 : F) = (2 : F) ^ 2 := by norm_num
    rw [hpow]
    exact pow_ne_zero 2 h2
  field_simp

end MainTheorems

/-! ### 4. Counterexample for the proof step in the dihedral spread ratio theorem -/

section Counterexamples

/-- Counterexample over `ℚ` showing that `archimedes` is not injective in its third argument:
`archimedes 1 1 0 = 0 = archimedes 1 1 4`, refuting the "by comparison" inversion step in the
printed proof of the dihedral spread ratio theorem (`main.tex` lines 688–715). -/
theorem erratum_thm6_archimedes_not_injective :
    archimedes (1 : ℚ) 1 0 = archimedes 1 1 4 ∧ (0 : ℚ) ≠ 4 := by
  refine ⟨?_, by norm_num⟩
  simp only [archimedes_apply]
  norm_num

end Counterexamples

/-! ### 5. Intended-domain non-vacuity witnesses -/

section Witnesses

/-- Indefinite Lorentzian symmetric bilinear form `diag(1, 1, -1)` on `Fin 3 → ℝ`. -/
def lorentzBilinForm : LinearMap.BilinForm ℝ (Fin 3 → ℝ) :=
  stdBilinForm 1 1 (-1) 0 0 0

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».lorentzBilinForm`. -/
theorem lorentzBilinForm_def :
    lorentzBilinForm = stdBilinForm 1 1 (-1) 0 0 0 :=
  rfl

/-- Evaluation formula for `Papers.«arxiv-1905.12174».lorentzBilinForm`. -/
@[simp, grind =]
theorem lorentzBilinForm_apply (u v : Fin 3 → ℝ) :
    lorentzBilinForm u v = u 0 * v 0 + u 1 * v 1 - u 2 * v 2 := by
  rw [lorentzBilinForm_def, stdBilinForm_apply]
  ring

/-- Linear equivalence on `Fin 3 → ℝ` scaling the third coordinate by `2`. -/
noncomputable def lorentzScaleEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x i := if i = 2 then 2 * x i else x i
  invFun x i := if i = 2 then (2 : ℝ)⁻¹ * x i else x i
  map_add' x y := by
    ext i
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c x := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring
  left_inv x := by
    ext i
    dsimp only
    split_ifs <;> ring
  right_inv x := by
    ext i
    dsimp only
    split_ifs <;> ring

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».lorentzScaleEquiv`. -/
theorem lorentzScaleEquiv_def (x : Fin 3 → ℝ) (i : Fin 3) :
    lorentzScaleEquiv x i = if i = 2 then 2 * x i else x i :=
  rfl

/-- Evaluation formula for `Papers.«arxiv-1905.12174».lorentzScaleEquiv`. -/
@[simp, grind =]
theorem lorentzScaleEquiv_apply (x : Fin 3 → ℝ) (i : Fin 3) :
    lorentzScaleEquiv x i = if i = 2 then 2 * x i else x i :=
  rfl

/-- Inverse evaluation formula for `Papers.«arxiv-1905.12174».lorentzScaleEquiv`. -/
@[simp]
theorem lorentzScaleEquiv_symm_apply (x : Fin 3 → ℝ) (i : Fin 3) :
    lorentzScaleEquiv.symm x i = if i = 2 then (2 : ℝ)⁻¹ * x i else x i :=
  rfl

private lemma lorentzBilinForm_scale (u v : Fin 3 → ℝ) :
    lorentzBilinForm (lorentzScaleEquiv u) (lorentzScaleEquiv v) =
      stdBilinForm 1 1 (-4) 0 0 0 u v := by
  simp only [lorentzBilinForm_apply, lorentzScaleEquiv_apply, stdBilinForm_apply]
  norm_num
  ring

private lemma fin4_cases (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  fin_cases x <;> simp

private lemma faceQuadrea_stdTetrahedron_ne_zero {F : Type*} [Field F]
    {a₁ a₂ a₃ b₁ b₂ b₃ : F}
    (h₀ : 4 * stdD a₁ a₂ a₃ b₁ b₂ b₃ ≠ 0) (h₁ : 4 * stdAlpha₁ a₂ a₃ b₁ ≠ 0)
    (h₂ : 4 * stdAlpha₂ a₁ a₃ b₂ ≠ 0) (h₃ : 4 * stdAlpha₃ a₁ a₂ b₃ ≠ 0)
    (m : Fin 4) :
    faceQuadrea (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdTetrahedron F) m ≠ 0 := by
  rcases fin4_cases m with rfl | rfl | rfl | rfl
  · rwa [faceQuadrea_stdTetrahedron_zero]
  · rwa [faceQuadrea_stdTetrahedron_one]
  · rwa [faceQuadrea_stdTetrahedron_two]
  · rwa [faceQuadrea_stdTetrahedron_three]

private lemma segQuadrance_stdPoints_ne_zero {F : Type*} [Field F]
    {a₁ a₂ a₃ b₁ b₂ b₃ : F}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0)
    (hr₁ : stdR₁ a₂ a₃ b₁ ≠ 0) (hr₂ : stdR₂ a₁ a₃ b₂ ≠ 0) (hr₃ : stdR₃ a₁ a₂ b₃ ≠ 0)
    {i j : Fin 4} (hij : i ≠ j) :
    segQuadrance (stdBilinForm a₁ a₂ a₃ b₁ b₂ b₃) (stdPoints F i) (stdPoints F j) ≠ 0 := by
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl
  · exact absurd rfl hij
  · rwa [segQuadrance_stdPoints_01]
  · rwa [segQuadrance_stdPoints_02]
  · rwa [segQuadrance_stdPoints_03]
  · rwa [segQuadrance_comm, segQuadrance_stdPoints_01]
  · exact absurd rfl hij
  · rwa [segQuadrance_stdPoints_12]
  · rwa [segQuadrance_stdPoints_13]
  · rwa [segQuadrance_comm, segQuadrance_stdPoints_02]
  · rwa [segQuadrance_comm, segQuadrance_stdPoints_12]
  · exact absurd rfl hij
  · rwa [segQuadrance_stdPoints_23]
  · rwa [segQuadrance_comm, segQuadrance_stdPoints_03]
  · rwa [segQuadrance_comm, segQuadrance_stdPoints_13]
  · rwa [segQuadrance_comm, segQuadrance_stdPoints_23]
  · exact absurd rfl hij

/-- A Lorentzian tetrahedron in `Fin 3 → ℝ` with vertices `0`, `[1, 0, 0]`, `[0, 1, 0]`,
`[0, 0, 2]`, having no $B$-null edges or faces with respect to `lorentzBilinForm`. -/
noncomputable def lorentzTetrahedron : Affine.Simplex ℝ (Fin 3 → ℝ) 3 :=
  (stdTetrahedron ℝ).map lorentzScaleEquiv.toAffineEquiv.toAffineMap
    lorentzScaleEquiv.toAffineEquiv.injective

/-- Definitional unfolding of `Papers.«arxiv-1905.12174».lorentzTetrahedron`. -/
theorem lorentzTetrahedron_def :
    lorentzTetrahedron =
      (stdTetrahedron ℝ).map lorentzScaleEquiv.toAffineEquiv.toAffineMap
        lorentzScaleEquiv.toAffineEquiv.injective :=
  rfl

/-- Vertex formula for `Papers.«arxiv-1905.12174».lorentzTetrahedron`. -/
@[simp, grind =]
theorem lorentzTetrahedron_points (i : Fin 4) :
    lorentzTetrahedron.points i = lorentzScaleEquiv (stdPoints ℝ i) :=
  rfl

/-- Joint non-vacuity witness on `stdTetrahedron ℝ` with `lorentzBilinForm`: satisfies `2 ≠ 0`,
`Module.finrank = 3`, symmetry, nondegeneracy, nonzero face quadreas, and
`circumquadrance = 1 / 4`. -/
theorem witness_lorentz_stdTetrahedron :
    (2 : ℝ) ≠ 0 ∧
    Module.finrank ℝ (Fin 3 → ℝ) = 3 ∧
    lorentzBilinForm.IsSymm ∧
    lorentzBilinForm.Nondegenerate ∧
    (∀ m : Fin 4, faceQuadrea lorentzBilinForm (stdTetrahedron ℝ) m ≠ 0) ∧
    circumquadrance (by norm_num : (2 : ℝ) ≠ 0) (Module.finrank_fin_fun ℝ)
      (isSymm_stdBilinForm 1 1 (-1) 0 0 0)
      ((nondegenerate_stdBilinForm_iff 1 1 (-1) 0 0 0).mpr (by
        rw [stdDelta_eq]; norm_num))
      (stdTetrahedron ℝ) = 1 / 4 := by
  have hΔ : stdDelta (1 : ℝ) 1 (-1) 0 0 0 ≠ 0 := by
    rw [stdDelta_eq]
    norm_num
  refine ⟨by norm_num, Module.finrank_fin_fun ℝ,
    isSymm_stdBilinForm 1 1 (-1) 0 0 0,
    (nondegenerate_stdBilinForm_iff 1 1 (-1) 0 0 0).mpr hΔ, ?_, ?_⟩
  · rw [lorentzBilinForm_def]
    refine faceQuadrea_stdTetrahedron_ne_zero ?_ ?_ ?_ ?_
    all_goals simp only [stdD_apply, stdAlpha₁_apply, stdAlpha₂_apply, stdAlpha₃_apply]; norm_num
  · rw [circumquadrance_stdTetrahedron (by norm_num) hΔ,
      stdCircumquadrance_eq (by norm_num) hΔ, stdDelta_eq]
    simp only [archimedes_apply]
    norm_num

/-- Joint non-vacuity witness for all hypotheses of the general theorems on `lorentzBilinForm` and
`lorentzTetrahedron`, including nonzero edge quadrances and `circumquadrance = -(1 / 2)`. -/
theorem witness_lorentz_joint_hypotheses :
    (2 : ℝ) ≠ 0 ∧
    Module.finrank ℝ (Fin 3 → ℝ) = 3 ∧
    lorentzBilinForm.IsSymm ∧
    lorentzBilinForm.Nondegenerate ∧
    (∀ m : Fin 4, faceQuadrea lorentzBilinForm lorentzTetrahedron m ≠ 0) ∧
    (∀ i j : Fin 4, i ≠ j →
      segQuadrance lorentzBilinForm (lorentzTetrahedron.points i)
        (lorentzTetrahedron.points j) ≠ 0) ∧
    circumquadrance (by norm_num : (2 : ℝ) ≠ 0) (Module.finrank_fin_fun ℝ)
      (isSymm_stdBilinForm 1 1 (-1) 0 0 0)
      ((nondegenerate_stdBilinForm_iff 1 1 (-1) 0 0 0).mpr (by
        rw [stdDelta_eq]; norm_num))
      lorentzTetrahedron = -(1 / 2) := by
  have hΔ : stdDelta (1 : ℝ) 1 (-1) 0 0 0 ≠ 0 := by
    rw [stdDelta_eq]
    norm_num
  have hΔ' : stdDelta (1 : ℝ) 1 (-4) 0 0 0 ≠ 0 := by
    rw [stdDelta_eq]
    norm_num
  have hcongr : LinearMap.BilinForm.congr lorentzScaleEquiv.symm lorentzBilinForm =
      stdBilinForm 1 1 (-4) 0 0 0 := by
    refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
    change LinearMap.BilinForm.congr lorentzScaleEquiv.symm lorentzBilinForm u v = _
    rw [LinearMap.BilinForm.congr_apply, LinearEquiv.symm_symm]
    exact lorentzBilinForm_scale u v
  have hseg : ∀ i j : Fin 4,
      segQuadrance lorentzBilinForm (lorentzTetrahedron.points i) (lorentzTetrahedron.points j) =
        segQuadrance (stdBilinForm 1 1 (-4) 0 0 0) (stdPoints ℝ i) (stdPoints ℝ j) := by
    intro i j
    rw [segQuadrance_def, segQuadrance_def, lorentzTetrahedron_points, lorentzTetrahedron_points,
      vsub_eq_sub, vsub_eq_sub, ← map_sub lorentzScaleEquiv, quadrance_apply, quadrance_apply]
    exact lorentzBilinForm_scale _ _
  have hface : ∀ m : Fin 4,
      faceQuadrea lorentzBilinForm lorentzTetrahedron m =
        faceQuadrea (stdBilinForm 1 1 (-4) 0 0 0) (stdTetrahedron ℝ) m := by
    intro m
    simp only [faceQuadrea_def, quadrea_def, stdTetrahedron_points, hseg]
  refine ⟨by norm_num, Module.finrank_fin_fun ℝ,
    isSymm_stdBilinForm 1 1 (-1) 0 0 0,
    (nondegenerate_stdBilinForm_iff 1 1 (-1) 0 0 0).mpr hΔ, ?_, ?_, ?_⟩
  · intro m
    rw [hface m]
    refine faceQuadrea_stdTetrahedron_ne_zero ?_ ?_ ?_ ?_ m
    all_goals simp only [stdD_apply, stdAlpha₁_apply, stdAlpha₂_apply, stdAlpha₃_apply]; norm_num
  · intro i j hij
    rw [hseg i j]
    refine segQuadrance_stdPoints_ne_zero (by norm_num) (by norm_num) (by norm_num)
      ?_ ?_ ?_ hij
    all_goals simp only [stdR₁_apply, stdR₂_apply, stdR₃_apply]; norm_num
  · let e := lorentzScaleEquiv.toAffineEquiv
    have hcirc :
        circumquadrance (by norm_num : (2 : ℝ) ≠ 0) (Module.finrank_fin_fun ℝ)
          (isSymm_stdBilinForm 1 1 (-1) 0 0 0)
          ((nondegenerate_stdBilinForm_iff 1 1 (-1) 0 0 0).mpr hΔ)
          lorentzTetrahedron =
        circumquadrance (by norm_num : (2 : ℝ) ≠ 0) (Module.finrank_fin_fun ℝ)
          (isSymm_stdBilinForm 1 1 (-4) 0 0 0)
          ((nondegenerate_stdBilinForm_iff 1 1 (-4) 0 0 0).mpr hΔ')
          (stdTetrahedron ℝ) := by
      have hmap := circumquadrance_map e.symm (by norm_num : (2 : ℝ) ≠ 0)
        (Module.finrank_fin_fun ℝ) (isSymm_stdBilinForm 1 1 (-1) 0 0 0)
        ((nondegenerate_stdBilinForm_iff 1 1 (-1) 0 0 0).mpr hΔ) lorentzTetrahedron
      have hT : lorentzTetrahedron.map e.symm.toAffineMap e.symm.injective =
          stdTetrahedron ℝ := by
        refine Affine.Simplex.ext fun i ↦ ?_
        change lorentzScaleEquiv.symm (lorentzTetrahedron.points i) = stdPoints ℝ i
        rw [lorentzTetrahedron_points, lorentzScaleEquiv.symm_apply_apply]
      rw [← hmap]
      exact circumquadrance_eq_of_bilin_eq (by norm_num) (Module.finrank_fin_fun ℝ) _ _ _ _
        hcongr _ _ hT
    rw [hcirc, circumquadrance_stdTetrahedron (by norm_num) hΔ',
      stdCircumquadrance_eq (by norm_num) hΔ', stdDelta_eq]
    simp only [archimedes_apply]
    norm_num

/-- Joint non-vacuity witness over `ℚ` for the non-diagonal symmetric bilinear form
`stdBilinForm 2 3 5 1 1 1` on `stdTetrahedron ℚ`. -/
theorem witness_rat_joint_hypotheses :
    (2 : ℚ) ≠ 0 ∧
    Module.finrank ℚ (Fin 3 → ℚ) = 3 ∧
    (stdBilinForm (2 : ℚ) 3 5 1 1 1).IsSymm ∧
    (stdBilinForm (2 : ℚ) 3 5 1 1 1).Nondegenerate ∧
    (∀ m : Fin 4, faceQuadrea (stdBilinForm (2 : ℚ) 3 5 1 1 1) (stdTetrahedron ℚ) m ≠ 0) ∧
    (∀ i j : Fin 4, i ≠ j →
      segQuadrance (stdBilinForm (2 : ℚ) 3 5 1 1 1)
        ((stdTetrahedron ℚ).points i) ((stdTetrahedron ℚ).points j) ≠ 0) ∧
    circumquadrance (by norm_num : (2 : ℚ) ≠ 0) (Module.finrank_fin_fun ℚ)
      (isSymm_stdBilinForm 2 3 5 1 1 1)
      ((nondegenerate_stdBilinForm_iff 2 3 5 1 1 1).mpr (by
        rw [stdDelta_eq]; norm_num))
      (stdTetrahedron ℚ) = 18 / 11 := by
  have hΔ : stdDelta (2 : ℚ) 3 5 1 1 1 ≠ 0 := by
    rw [stdDelta_eq]
    norm_num
  refine ⟨by norm_num, Module.finrank_fin_fun ℚ,
    isSymm_stdBilinForm 2 3 5 1 1 1,
    (nondegenerate_stdBilinForm_iff 2 3 5 1 1 1).mpr hΔ, ?_, ?_, ?_⟩
  · refine faceQuadrea_stdTetrahedron_ne_zero ?_ ?_ ?_ ?_
    all_goals simp only [stdD_apply, stdAlpha₁_apply, stdAlpha₂_apply, stdAlpha₃_apply]; norm_num
  · intro i j hij
    rw [stdTetrahedron_points, stdTetrahedron_points]
    refine segQuadrance_stdPoints_ne_zero (by norm_num) (by norm_num) (by norm_num)
      ?_ ?_ ?_ hij
    all_goals simp only [stdR₁_apply, stdR₂_apply, stdR₃_apply]; norm_num
  · rw [circumquadrance_stdTetrahedron (by norm_num) hΔ,
      stdCircumquadrance_eq (by norm_num) hΔ, stdDelta_eq]
    simp only [archimedes_apply]
    norm_num

/-- Local primality instance for `ZMod 5` non-vacuity examples. -/
local instance fact_prime_five : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Joint non-vacuity witness over `ZMod 5` for the non-diagonal symmetric bilinear form
`stdBilinForm 1 2 2 0 1 0` on `stdTetrahedron (ZMod 5)`, satisfying `2 ≠ 0`, `Module.finrank = 3`,
symmetry, nondegeneracy, nonzero face quadreas, nonzero edge quadrances, and
`circumquadrance = 1`. -/
theorem witness_zmod5_joint_hypotheses :
    (2 : ZMod 5) ≠ 0 ∧
    Module.finrank (ZMod 5) (Fin 3 → ZMod 5) = 3 ∧
    (stdBilinForm (1 : ZMod 5) 2 2 0 1 0).IsSymm ∧
    (stdBilinForm (1 : ZMod 5) 2 2 0 1 0).Nondegenerate ∧
    (∀ m : Fin 4, faceQuadrea (stdBilinForm (1 : ZMod 5) 2 2 0 1 0)
      (stdTetrahedron (ZMod 5)) m ≠ 0) ∧
    (∀ i j : Fin 4, i ≠ j →
      segQuadrance (stdBilinForm (1 : ZMod 5) 2 2 0 1 0)
        ((stdTetrahedron (ZMod 5)).points i) ((stdTetrahedron (ZMod 5)).points j) ≠ 0) ∧
    circumquadrance (by decide : (2 : ZMod 5) ≠ 0) (Module.finrank_fin_fun (ZMod 5))
      (isSymm_stdBilinForm 1 2 2 0 1 0)
      ((nondegenerate_stdBilinForm_iff 1 2 2 0 1 0).mpr (by
        rw [stdDelta_eq]; decide))
      (stdTetrahedron (ZMod 5)) = 1 := by
  have hΔ : stdDelta (1 : ZMod 5) 2 2 0 1 0 ≠ 0 := by
    rw [stdDelta_eq]
    decide
  refine ⟨by decide, Module.finrank_fin_fun (ZMod 5),
    isSymm_stdBilinForm 1 2 2 0 1 0,
    (nondegenerate_stdBilinForm_iff 1 2 2 0 1 0).mpr hΔ, ?_, ?_, ?_⟩
  · refine faceQuadrea_stdTetrahedron_ne_zero ?_ ?_ ?_ ?_
    all_goals simp only [stdD_apply, stdAlpha₁_apply, stdAlpha₂_apply, stdAlpha₃_apply]; decide
  · intro i j hij
    rw [stdTetrahedron_points, stdTetrahedron_points]
    refine segQuadrance_stdPoints_ne_zero (by decide) (by decide) (by decide)
      ?_ ?_ ?_ hij
    all_goals simp only [stdR₁_apply, stdR₂_apply, stdR₃_apply]; decide
  · rw [circumquadrance_stdTetrahedron (by decide) hΔ,
      stdCircumquadrance_eq (by decide) hΔ, stdDelta_eq]
    simp only [archimedes_apply]
    rw [div_eq_iff (by decide)]
    decide

/-- Characteristic-$3$ non-vacuity witness over `ZMod 3` for `stdBilinForm 1 1 2 0 0 0` on
`stdTetrahedron (ZMod 3)`, satisfying `2 ≠ 0`, `Module.finrank = 3`, symmetry, nondegeneracy,
nonzero face quadreas, and `circumquadrance = 1`. -/
theorem witness_zmod3_joint_hypotheses :
    (2 : ZMod 3) ≠ 0 ∧
    Module.finrank (ZMod 3) (Fin 3 → ZMod 3) = 3 ∧
    (stdBilinForm (1 : ZMod 3) 1 2 0 0 0).IsSymm ∧
    (stdBilinForm (1 : ZMod 3) 1 2 0 0 0).Nondegenerate ∧
    (∀ m : Fin 4, faceQuadrea (stdBilinForm (1 : ZMod 3) 1 2 0 0 0)
      (stdTetrahedron (ZMod 3)) m ≠ 0) ∧
    circumquadrance (by decide : (2 : ZMod 3) ≠ 0) (Module.finrank_fin_fun (ZMod 3))
      (isSymm_stdBilinForm 1 1 2 0 0 0)
      ((nondegenerate_stdBilinForm_iff 1 1 2 0 0 0).mpr (by
        rw [stdDelta_eq]; decide))
      (stdTetrahedron (ZMod 3)) = 1 := by
  have hΔ : stdDelta (1 : ZMod 3) 1 2 0 0 0 ≠ 0 := by
    rw [stdDelta_eq]
    decide
  refine ⟨by decide, Module.finrank_fin_fun (ZMod 3),
    isSymm_stdBilinForm 1 1 2 0 0 0,
    (nondegenerate_stdBilinForm_iff 1 1 2 0 0 0).mpr hΔ, ?_, ?_⟩
  · refine faceQuadrea_stdTetrahedron_ne_zero ?_ ?_ ?_ ?_
    all_goals simp only [stdD_apply, stdAlpha₁_apply, stdAlpha₂_apply, stdAlpha₃_apply]; decide
  · rw [circumquadrance_stdTetrahedron (by decide) hΔ,
      stdCircumquadrance_eq (by decide) hΔ, stdDelta_eq]
    simp only [archimedes_apply]
    rw [div_eq_iff (by decide)]
    decide

end Witnesses

end Papers.arxiv_1905_12174
