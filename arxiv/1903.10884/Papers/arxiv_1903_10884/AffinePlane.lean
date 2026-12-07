module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naeem M. Desai, William R. B. Lionheart,
   Morten Sales, Markus Strobl, Søren Schmidt, "Polarimetric Neutron Tomography of Magnetic
   Fields: Uniqueness of Solution and Reconstruction", arXiv:1903.10884v2,
   https://arxiv.org/abs/1903.10884, DOI: https://doi.org/10.1088/1361-6420/ab44e0. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.RealPlanar
public import Papers.arxiv_1903_10884.HodgeRodrigues

import PaperLib.Analysis.RadonTransform.AttenuatedSlice
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Multi-Voxel Larmor Propagation, Three-Dimensional Affine Planes, and Planar X-Ray Injectivity

This module develops four foundational components for polarimetric neutron tomography of
three-dimensional magnetic fields:
1. **Multi-voxel piecewise-constant Larmor propagation**: single-voxel
   Rodrigues steps without nonzero-field guards and recursive multi-voxel ordered products solving
   piecewise-constant Larmor transport equations in $\mathrm{SO}(3)$.
2. **Three-dimensional affine plane geometry (`namespace Papers.arxiv_1903_10884`)**: affine planes
   $P_{\eta, z} = \{x \in \mathbb{R}^3 \mid \langle x, \eta \rangle = z\}$, right-handed
   orthonormal tangent frames, isometric tangent embeddings and coordinate projections, and
   $\mathrm{O}(2)$-frame-independent smoothness and compact-support predicates on $P_{\eta, z}$.
3. **Planar scalar and vector X-ray transforms**: line-integral X-ray
   transforms on $\mathbb{R}^2$, exact bridges to `MeasureTheory.realRadonTransform`, and
   unconditional standard Lean axioms injectivity for continuous compactly supported scalar and
   vector fields
   on $\mathbb{R}^2$ and on affine planes $P_{\eta, z}$.
4. **Smooth compact-support witnesses**: strictly positive planar
   smooth bumps and smooth compactly supported 3D magnetic fields with non-commuting Hodge star
   generators on any affine plane $P_{\eta, z}$.

## Main declarations

- **Multi-voxel Larmor propagation (`namespace Papers.arxiv_1903_10884`)**: `voxelRodriguesStep`,
  `exp_div_smul_hodgeStar3_eq_voxelRodriguesStep`,
  `voxelRodriguesStep_mem_specialOrthogonalGroup`,
  `eq_voxelRodriguesStep_mul_of_hasDerivWithinAt`, `voxelPropagatorProd`,
  `voxelPropagatorProd_mem_specialOrthogonalGroup`,
  `eq_voxelPropagatorProd_mul_of_hasDerivWithinAt`,
  `eq_voxelPropagatorProd_of_hasDerivWithinAt`.
- **Three-dimensional affine plane geometry (`namespace Papers.arxiv_1903_10884`)**:
  `affinePlane`, `planeBasisU₁`, `planeBasisU₂`,
  `eq_inner_smul_add_planeBasis`, `planeTangentIsometry`,
  `planeTangentSphereEquiv`, `affinePlaneMap`,
  `affinePlaneCoord`, `IsSmoothOnAffinePlane`,
  `HasCompactSupportOnAffinePlane`,
  `isSmoothOnAffinePlane_iff_comp_affinePlaneMap`,
  `hasCompactSupportOnAffinePlane_iff_comp_affinePlaneMap`,
  `isSmoothOnAffinePlane_of_contDiff`,
  `hasCompactSupportOnAffinePlane_of_hasCompactSupport`.
- **Planar X-ray transform and injectivity (`namespace Papers.arxiv_1903_10884`)**:
  `planarXRayTransform`,
  `planarXRayTransform_perpUnit2_eq_realRadonTransform`,
  `planarXRayTransform_eq_realRadonTransform`,
  `eq_zero_of_planarXRayTransform_eq_zero`,
  `eq_zero_of_realRadonTransform_eq_zero`,
  `eq_zero_of_integral_planar_ray_eq_zero`,
  `eq_zero_of_realRadonTransform_coord_eq_zero`,
  `eq_zero_on_affinePlane_of_integral_ray_eq_zero`.
- **Smooth compact-support witnesses (`namespace Papers.arxiv_1903_10884`)**:
  `exists_contDiff_hasCompactSupport_planarBump`,
  `exists_contDiff_hasCompactSupport_noncomm_hodgeStar3_on_affinePlane`.

## Source correspondence

Read against `arXiv:1903.10884v2` (`neutronSpin.tex`):
- Eq. (5) and Section 5:
  `affinePlane`, `planeBasisU₁`, `planeBasisU₂`,
  `planeTangentIsometry`, `planeTangentSphereEquiv`,
  `affinePlaneMap`, `affinePlaneCoord`,
  `IsSmoothOnAffinePlane`, `HasCompactSupportOnAffinePlane`,
  `exists_contDiff_hasCompactSupport_noncomm_hodgeStar3_on_affinePlane`.
- Eq. (14): `planarXRayTransform`,
  `planarXRayTransform_perpUnit2_eq_realRadonTransform`,
  `planarXRayTransform_eq_realRadonTransform`,
  `eq_zero_of_planarXRayTransform_eq_zero`,
  `eq_zero_of_realRadonTransform_eq_zero`,
  `eq_zero_of_integral_planar_ray_eq_zero`,
  `eq_zero_on_affinePlane_of_integral_ray_eq_zero`,
  `exists_contDiff_hasCompactSupport_planarBump`.
- Eq. (17) and Section 7:
  `voxelRodriguesStep`, `exp_div_smul_hodgeStar3_eq_voxelRodriguesStep`,
  `eq_voxelRodriguesStep_mul_of_hasDerivWithinAt`, `voxelPropagatorProd`,
  `eq_voxelPropagatorProd_of_hasDerivWithinAt`.

-/

public section

noncomputable section

namespace Papers.arxiv_1903_10884

open MeasureTheory Matrix
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

/-! ### 1. Multi-voxel piecewise-constant Larmor propagation -/

/-- Single-voxel Larmor rotation step
`R(B / ‖B‖, γ_N ‖B‖ Δs / v) = rodriguesRotation (‖B‖⁻¹ • B) (γ_N * ‖B‖ * Δs / v)`
for a constant magnetic field `B : EuclideanSpace ℝ (Fin 3)` across ray length `Δs` at neutron
speed `v` and gyromagnetic ratio `γ_N`, defaulting to `1` when `B = 0` or `Δs = 0`. -/
@[expose]
def voxelRodriguesStep (γ_N v : ℝ) (B : EuclideanSpace ℝ (Fin 3)) (Δs : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  rodriguesRotation (‖B‖⁻¹ • B) (γ_N * ‖B‖ * Δs / v)

theorem voxelRodriguesStep_def (γ_N v : ℝ) (B : EuclideanSpace ℝ (Fin 3)) (Δs : ℝ) :
    voxelRodriguesStep γ_N v B Δs = rodriguesRotation (‖B‖⁻¹ • B) (γ_N * ‖B‖ * Δs / v) := rfl

@[simp, grind =] theorem voxelRodriguesStep_zero (γ_N v : ℝ) (B : EuclideanSpace ℝ (Fin 3)) :
    voxelRodriguesStep γ_N v B 0 = 1 := by
  rw [voxelRodriguesStep_def, mul_zero, zero_div, rodriguesRotation_zero]

@[simp, grind =] theorem voxelRodriguesStep_zero_field (γ_N v Δs : ℝ) :
    voxelRodriguesStep γ_N v 0 Δs = 1 := by
  rw [voxelRodriguesStep_def, smul_zero, rodriguesRotation_zero_axis]

/-- Matrix exponential identity for a single constant-field voxel step without any `B ≠ 0` guard:
for `v ≠ 0` and every `B : EuclideanSpace ℝ (Fin 3)`,
`exp ((γ_N * Δs / v) • H(B)) = voxelRodriguesStep γ_N v B Δs`. -/
theorem exp_div_smul_hodgeStar3_eq_voxelRodriguesStep {v : ℝ} (hv : v ≠ 0) (γ_N : ℝ)
    (B : EuclideanSpace ℝ (Fin 3)) (Δs : ℝ) :
    NormedSpace.exp ((γ_N * Δs / v) • hodgeStar3 B) = voxelRodriguesStep γ_N v B Δs := by
  rcases eq_or_ne B 0 with rfl | hB
  · rw [hodgeStar3_zero, smul_zero, NormedSpace.exp_zero, voxelRodriguesStep_zero_field]
  · rw [voxelRodriguesStep_def, exp_div_smul_hodgeStar3 hB hv γ_N Δs]

/-- Every single-voxel Rodrigues rotation step lies in `SO(3)`, including when `B = 0`. -/
theorem voxelRodriguesStep_mem_specialOrthogonalGroup (γ_N v : ℝ)
    (B : EuclideanSpace ℝ (Fin 3)) (Δs : ℝ) :
    voxelRodriguesStep γ_N v B Δs ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rcases eq_or_ne B 0 with rfl | hB
  · rw [voxelRodriguesStep_zero_field]; exact Submonoid.one_mem _
  · rw [voxelRodriguesStep_def]; refine rodriguesRotation_mem_specialOrthogonalGroup ?_ _
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hB)]

/-- **Single-voxel Larmor propagation without `B ≠ 0` guard.** For `v ≠ 0`, `s₀ ≤ s₁`, and any
constant `B : EuclideanSpace ℝ (Fin 3)` (including `B = 0`), if `Φ` solves
`HasDerivWithinAt Φ (((γ_N / v) • H(B)) * Φ s) (Set.Icc s₀ s₁) s` on `[s₀, s₁]`, then
`Φ s₁ = voxelRodriguesStep γ_N v B (s₁ - s₀) * Φ s₀`. -/
theorem eq_voxelRodriguesStep_mul_of_hasDerivWithinAt {v : ℝ} (hv : v ≠ 0) (γ_N : ℝ)
    (B : EuclideanSpace ℝ (Fin 3)) {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) {Φ : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hΦ : ∀ s ∈ Set.Icc s₀ s₁,
      HasDerivWithinAt Φ (((γ_N / v) • hodgeStar3 B) * Φ s) (Set.Icc s₀ s₁) s) :
    Φ s₁ = voxelRodriguesStep γ_N v B (s₁ - s₀) * Φ s₀ := by
  rcases eq_or_ne B 0 with rfl | hB
  · rw [voxelRodriguesStep_zero_field, one_mul]
    rcases eq_or_lt_of_le hs with rfl | hlt
    · rfl
    · have hUD : UniqueDiffOn ℝ (Set.Icc s₀ s₁) := uniqueDiffOn_Icc hlt
      have h0 : ∀ s ∈ Set.Icc s₀ s₁, HasDerivWithinAt Φ 0 (Set.Icc s₀ s₁) s := fun s hs_mem ↦ by
        simpa only [hodgeStar3_zero, smul_zero, zero_mul] using hΦ s hs_mem
      exact (convex_Icc s₀ s₁).is_const_of_fderivWithin_eq_zero
        (fun s hs_mem ↦ (h0 s hs_mem).differentiableWithinAt)
        (fun s hs_mem ↦ by
          rw [(h0 s hs_mem).hasFDerivWithinAt.fderivWithin (hUD s hs_mem)]; simp)
        ⟨hs, le_rfl⟩ ⟨le_rfl, hs⟩
  · rw [voxelRodriguesStep_def]; exact eq_rodriguesRotation_mul_of_hasDerivWithinAt hB hv γ_N hs hΦ

/-- Ordered product of single-voxel Rodrigues rotation steps across `m` contiguous ray segments
`[s i.castSucc, s i.succ]` with constant voxel magnetic fields `B_vox i`. -/
@[expose]
def voxelPropagatorProd (γ_N v : ℝ) :
    ∀ {m : ℕ}, (Fin (m + 1) → ℝ) → (Fin m → EuclideanSpace ℝ (Fin 3)) → Matrix (Fin 3) (Fin 3) ℝ
  | 0, _, _ => 1
  | m + 1, s, B_vox =>
    voxelRodriguesStep γ_N v (B_vox (Fin.last m))
      (s (Fin.last (m + 1)) - s (Fin.castSucc (Fin.last m))) *
      voxelPropagatorProd γ_N v (s ∘ Fin.castSucc) (B_vox ∘ Fin.castSucc)

@[simp, grind =] theorem voxelPropagatorProd_zero (γ_N v : ℝ) (s : Fin 1 → ℝ)
    (B_vox : Fin 0 → EuclideanSpace ℝ (Fin 3)) :
    voxelPropagatorProd γ_N v s B_vox = 1 := rfl

@[simp, grind =] theorem voxelPropagatorProd_succ (γ_N v : ℝ) {m : ℕ} (s : Fin (m + 2) → ℝ)
    (B_vox : Fin (m + 1) → EuclideanSpace ℝ (Fin 3)) :
    voxelPropagatorProd γ_N v s B_vox =
      voxelRodriguesStep γ_N v (B_vox (Fin.last m))
        (s (Fin.last (m + 1)) - s (Fin.castSucc (Fin.last m))) *
        voxelPropagatorProd γ_N v (s ∘ Fin.castSucc) (B_vox ∘ Fin.castSucc) := rfl

/-- The multi-voxel Rodrigues propagator product always belongs to `SO(3)`. -/
theorem voxelPropagatorProd_mem_specialOrthogonalGroup (γ_N v : ℝ) :
    ∀ {m : ℕ} (s : Fin (m + 1) → ℝ) (B_vox : Fin m → EuclideanSpace ℝ (Fin 3)),
      voxelPropagatorProd γ_N v s B_vox ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ
  | 0, _, _ => Submonoid.one_mem _
  | _ + 1, s, B_vox => Submonoid.mul_mem _ (voxelRodriguesStep_mem_specialOrthogonalGroup γ_N v _ _)
      (voxelPropagatorProd_mem_specialOrthogonalGroup γ_N v (s ∘ Fin.castSucc)
        (B_vox ∘ Fin.castSucc))

/-- **Multi-voxel piecewise-constant Larmor propagation (general initial value).** If `v ≠ 0`,
`s i.castSucc ≤ s i.succ` for all `i : Fin m`, and `Φ` solves the constant-field Larmor matrix ODE
with field `B_vox i` on each segment `[s i.castSucc, s i.succ]`, then
`Φ (s (Fin.last m)) = voxelPropagatorProd γ_N v s B_vox * Φ (s 0)`. -/
theorem eq_voxelPropagatorProd_mul_of_hasDerivWithinAt {v : ℝ} (hv : v ≠ 0) (γ_N : ℝ) :
    ∀ {m : ℕ} {s : Fin (m + 1) → ℝ} {B_vox : Fin m → EuclideanSpace ℝ (Fin 3)}
      {Φ : ℝ → Matrix (Fin 3) (Fin 3) ℝ},
      (∀ i : Fin m, s i.castSucc ≤ s i.succ) →
      (∀ i : Fin m, ∀ t ∈ Set.Icc (s i.castSucc) (s i.succ),
        HasDerivWithinAt Φ (((γ_N / v) • hodgeStar3 (B_vox i)) * Φ t)
          (Set.Icc (s i.castSucc) (s i.succ)) t) →
      Φ (s (Fin.last m)) = voxelPropagatorProd γ_N v s B_vox * Φ (s 0)
  | 0, _, _, _, _, _ => by rw [voxelPropagatorProd_zero, one_mul]; rfl
  | m + 1, s, B_vox, Φ, hs, hΦ => by
    have hsucc_eq : ∀ i : Fin m, (i.succ).castSucc = (i.castSucc).succ := fun i ↦ by ext; simp
    have hs_init : ∀ i : Fin m, (s ∘ Fin.castSucc) i.castSucc ≤ (s ∘ Fin.castSucc) i.succ :=
      fun i ↦ by simpa only [Function.comp_apply, hsucc_eq i] using hs i.castSucc
    have hΦ_init : ∀ i : Fin m,
        ∀ t ∈ Set.Icc ((s ∘ Fin.castSucc) i.castSucc) ((s ∘ Fin.castSucc) i.succ),
          HasDerivWithinAt Φ (((γ_N / v) • hodgeStar3 ((B_vox ∘ Fin.castSucc) i)) * Φ t)
            (Set.Icc ((s ∘ Fin.castSucc) i.castSucc) ((s ∘ Fin.castSucc) i.succ)) t :=
      fun i t ht ↦ by simp only [Function.comp_apply, hsucc_eq i] at ht ⊢; exact hΦ i.castSucc t ht
    have h_ih := eq_voxelPropagatorProd_mul_of_hasDerivWithinAt hv γ_N hs_init hΦ_init
    simp only [Function.comp_apply, Fin.castSucc_zero] at h_ih
    have hs_last : s (Fin.castSucc (Fin.last m)) ≤ s (Fin.last (m + 1)) := by
      simpa only [Fin.succ_last] using hs (Fin.last m)
    have hΦ_last : ∀ t ∈ Set.Icc (s (Fin.castSucc (Fin.last m))) (s (Fin.last (m + 1))),
        HasDerivWithinAt Φ (((γ_N / v) • hodgeStar3 (B_vox (Fin.last m))) * Φ t)
          (Set.Icc (s (Fin.castSucc (Fin.last m))) (s (Fin.last (m + 1)))) t := by
      simpa only [Fin.succ_last] using hΦ (Fin.last m)
    rw [eq_voxelRodriguesStep_mul_of_hasDerivWithinAt hv γ_N (B_vox (Fin.last m)) hs_last hΦ_last,
      h_ih, voxelPropagatorProd_succ, mul_assoc]

/-- **Multi-voxel piecewise-constant Larmor propagation from identity initial data.** If `v ≠ 0`,
`s i.castSucc ≤ s i.succ` for all `i : Fin m`, `Φ (s 0) = 1`, and `Φ` solves the constant-field
Larmor matrix ODE with field `B_vox i` on each segment `[s i.castSucc, s i.succ]`, then
`Φ (s (Fin.last m)) = voxelPropagatorProd γ_N v s B_vox`. -/
theorem eq_voxelPropagatorProd_of_hasDerivWithinAt {v : ℝ} (hv : v ≠ 0) (γ_N : ℝ) {m : ℕ}
    {s : Fin (m + 1) → ℝ} {B_vox : Fin m → EuclideanSpace ℝ (Fin 3)}
    {Φ : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hs : ∀ i : Fin m, s i.castSucc ≤ s i.succ)
    (hΦ0 : Φ (s 0) = 1) (hΦ : ∀ i : Fin m, ∀ t ∈ Set.Icc (s i.castSucc) (s i.succ),
      HasDerivWithinAt Φ (((γ_N / v) • hodgeStar3 (B_vox i)) * Φ t)
        (Set.Icc (s i.castSucc) (s i.succ)) t) :
    Φ (s (Fin.last m)) = voxelPropagatorProd γ_N v s B_vox := by
  rw [eq_voxelPropagatorProd_mul_of_hasDerivWithinAt hv γ_N hs hΦ, hΦ0, mul_one]


/-! ### 2. Three-dimensional affine plane geometry -/


/-- The three-dimensional affine plane `P_{η, z} = {x ∈ ℝ³ | ⟪x, η⟫_ℝ = z}` normal to `η` at
signed offset `z`. -/
@[expose]
def affinePlane (η : EuclideanSpace ℝ (Fin 3)) (z : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ⟪x, η⟫_ℝ = z}

theorem affinePlane_def (η : EuclideanSpace ℝ (Fin 3)) (z : ℝ) :
    affinePlane η z = {x | ⟪x, η⟫_ℝ = z} := rfl

@[simp, grind =] theorem mem_affinePlane_iff {η x : EuclideanSpace ℝ (Fin 3)} {z : ℝ} :
    x ∈ affinePlane η z ↔ ⟪x, η⟫_ℝ = z := Iff.rfl

/-- At offset `z = 0`, `affinePlane η 0` coincides with `(orthogonalHyperplane η : Set _)`. -/
theorem affinePlane_zero_eq_orthogonalHyperplane (η : EuclideanSpace ℝ (Fin 3)) :
    affinePlane η 0 = (orthogonalHyperplane η : Set (EuclideanSpace ℝ (Fin 3))) := by
  ext x; simp [mem_orthogonalHyperplane_iff]

/-- First unit tangent basis vector `u₁` orthogonal to `η` in `ℝ³`, selected via
`exists_norm_eq_one_and_inner_eq_zero`. -/
def planeBasisU₁ (η : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  Classical.choose (exists_norm_eq_one_and_inner_eq_zero η)

private lemma planeBasisU₁_spec (η : EuclideanSpace ℝ (Fin 3)) :
    ‖planeBasisU₁ η‖ = 1 ∧ ⟪planeBasisU₁ η, η⟫_ℝ = 0 :=
  Classical.choose_spec (exists_norm_eq_one_and_inner_eq_zero η)

@[simp, grind =] theorem norm_planeBasisU₁ (η : EuclideanSpace ℝ (Fin 3)) :
    ‖planeBasisU₁ η‖ = 1 := (planeBasisU₁_spec η).1

@[simp, grind =] theorem inner_planeBasisU₁_self (η : EuclideanSpace ℝ (Fin 3)) :
    ⟪planeBasisU₁ η, η⟫_ℝ = 0 := (planeBasisU₁_spec η).2

@[simp, grind =] theorem inner_self_planeBasisU₁ (η : EuclideanSpace ℝ (Fin 3)) :
    ⟪η, planeBasisU₁ η⟫_ℝ = 0 := by rw [real_inner_comm, inner_planeBasisU₁_self]

/-- Second tangent basis vector `u₂ = η × u₁`, completing `(η, u₁, u₂)` to a right-handed
orthonormal frame of `ℝ³` whenever `‖η‖ = 1`. -/
@[expose]
def planeBasisU₂ (η : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  cross3 η (planeBasisU₁ η)

theorem planeBasisU₂_def (η : EuclideanSpace ℝ (Fin 3)) :
    planeBasisU₂ η = cross3 η (planeBasisU₁ η) := rfl

/-- When `‖η‖ = 1`, the second tangent vector `planeBasisU₂ η` has unit norm. -/
theorem norm_planeBasisU₂ {η : EuclideanSpace ℝ (Fin 3)} (hη : ‖η‖ = 1) :
    ‖planeBasisU₂ η‖ = 1 := by
  rw [planeBasisU₂_def, norm_cross3_of_inner_eq_zero (inner_self_planeBasisU₁ η),
    hη, norm_planeBasisU₁, mul_one]

@[simp, grind =] theorem inner_planeBasisU₂_self (η : EuclideanSpace ℝ (Fin 3)) :
    ⟪planeBasisU₂ η, η⟫_ℝ = 0 := by rw [planeBasisU₂_def, inner_cross3_left]

@[simp, grind =] theorem inner_self_planeBasisU₂ (η : EuclideanSpace ℝ (Fin 3)) :
    ⟪η, planeBasisU₂ η⟫_ℝ = 0 := by rw [planeBasisU₂_def, inner_left_cross3]

@[simp, grind =] theorem inner_planeBasisU₁_planeBasisU₂ (η : EuclideanSpace ℝ (Fin 3)) :
    ⟪planeBasisU₁ η, planeBasisU₂ η⟫_ℝ = 0 := by
  rw [planeBasisU₂_def, inner_right_cross3]

@[simp, grind =] theorem inner_planeBasisU₂_planeBasisU₁ (η : EuclideanSpace ℝ (Fin 3)) :
    ⟪planeBasisU₂ η, planeBasisU₁ η⟫_ℝ = 0 := by
  rw [planeBasisU₂_def, inner_cross3_right]

/-- **Three-dimensional orthonormal frame decomposition.** For any unit vector `η` (`‖η‖ = 1`) and
`x : EuclideanSpace ℝ (Fin 3)`, `x` decomposes as
`⟪x, η⟫_ℝ • η + ⟪x, planeBasisU₁ η⟫_ℝ • planeBasisU₁ η + ⟪x, planeBasisU₂ η⟫_ℝ • planeBasisU₂ η`. -/
theorem eq_inner_smul_add_planeBasis {η : EuclideanSpace ℝ (Fin 3)} (hη : ‖η‖ = 1)
    (x : EuclideanSpace ℝ (Fin 3)) :
    x = ⟪x, η⟫_ℝ • η + ⟪x, planeBasisU₁ η⟫_ℝ • planeBasisU₁ η +
      ⟪x, planeBasisU₂ η⟫_ℝ • planeBasisU₂ η := by
  let v : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![η, planeBasisU₁ η, planeBasisU₂ η]
  have hv : Orthonormal ℝ v := ⟨fun i ↦ by fin_cases i <;> simp [v, hη, norm_planeBasisU₂ hη],
    fun {i j} hij ↦ by fin_cases i <;> fin_cases j <;> simp [v] at hij ⊢⟩
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  let b := (basisOfLinearIndependentOfCardEqFinrank hv.linearIndependent hcard).toOrthonormalBasis
    (by simpa only [coe_basisOfLinearIndependentOfCardEqFinrank] using hv)
  have hb : (b : Fin 3 → EuclideanSpace ℝ (Fin 3)) = v := by simp [b]
  have hsum := b.sum_repr' x
  rw [hb, Fin.sum_univ_three] at hsum
  simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] at hsum
  rw [real_inner_comm x η, real_inner_comm x (planeBasisU₁ η),
    real_inner_comm x (planeBasisU₂ η)] at hsum
  exact hsum.symm

/-- Linear isometric embedding `p ↦ p 0 • u₁ + p 1 • u₂` of `ℝ²` onto the tangent subspace
`(ℝ ∙ η)ᗮ ⊂ ℝ³` for a unit normal `η` (`‖η‖ = 1`). -/
@[expose]
def planeTangentIsometry (η : EuclideanSpace ℝ (Fin 3)) (hη : ‖η‖ = 1) :
    EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun p := p 0 • planeBasisU₁ η + p 1 • planeBasisU₂ η
  map_add' p q := by simp only [PiLp.add_apply, add_smul]; abel
  map_smul' c p := by simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add]
  norm_map' p := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    change ‖p 0 • planeBasisU₁ η + p 1 • planeBasisU₂ η‖ ^ 2 = ‖p‖ ^ 2
    rw [norm_add_sq_real, inner_smul_left, inner_smul_right, inner_planeBasisU₁_planeBasisU₂,
      mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul, norm_planeBasisU₁,
      norm_planeBasisU₂ hη, mul_one, mul_one, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]

theorem planeTangentIsometry_def (η : EuclideanSpace ℝ (Fin 3)) (hη : ‖η‖ = 1) :
    (planeTangentIsometry η hη : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) =
      fun p ↦ p 0 • planeBasisU₁ η + p 1 • planeBasisU₂ η := rfl

@[simp, grind =] theorem planeTangentIsometry_apply (η : EuclideanSpace ℝ (Fin 3)) (hη : ‖η‖ = 1)
    (p : EuclideanSpace ℝ (Fin 2)) :
    planeTangentIsometry η hη p = p 0 • planeBasisU₁ η + p 1 • planeBasisU₂ η := rfl

/-- Every vector in the image of `planeTangentIsometry η hη` is orthogonal to `η` on the right. -/
@[grind =] theorem inner_planeTangentIsometry_self (η : EuclideanSpace ℝ (Fin 3))
    (hη : ‖η‖ = 1) (p : EuclideanSpace ℝ (Fin 2)) : ⟪planeTangentIsometry η hη p, η⟫_ℝ = 0 := by
  rw [planeTangentIsometry_apply, inner_add_left, inner_smul_left, inner_smul_left,
    inner_planeBasisU₁_self, inner_planeBasisU₂_self, mul_zero, mul_zero, add_zero]

/-- Every vector in the image of `planeTangentIsometry η hη` is orthogonal to `η` on the left. -/
@[grind =] theorem inner_self_planeTangentIsometry (η : EuclideanSpace ℝ (Fin 3))
    (hη : ‖η‖ = 1) (p : EuclideanSpace ℝ (Fin 2)) : ⟪η, planeTangentIsometry η hη p⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_planeTangentIsometry_self]

/-- Norm preservation of `planeTangentIsometry η hη`. -/
theorem norm_planeTangentIsometry (η : EuclideanSpace ℝ (Fin 3)) (hη : ‖η‖ = 1)
    (p : EuclideanSpace ℝ (Fin 2)) : ‖planeTangentIsometry η hη p‖ = ‖p‖ :=
  (planeTangentIsometry η hη).norm_map p

/-- Orthogonal coordinate projection `x ↦ (⟪x, u₁⟫_ℝ, ⟪x, u₂⟫_ℝ)` from `ℝ³` to `ℝ²`, realized as
the continuous linear Hilbert-space adjoint of `planeTangentIsometry η hη`. -/
@[expose]
def affinePlaneCoord (η : EuclideanSpace ℝ (Fin 3)) (hη : ‖η‖ = 1) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (planeTangentIsometry η hη).toContinuousLinearMap.adjoint

theorem affinePlaneCoord_def (η : EuclideanSpace ℝ (Fin 3)) (hη : ‖η‖ = 1) :
    affinePlaneCoord η hη = (planeTangentIsometry η hη).toContinuousLinearMap.adjoint := rfl

@[simp, grind =] theorem affinePlaneCoord_apply (η : EuclideanSpace ℝ (Fin 3)) (hη : ‖η‖ = 1)
    (x : EuclideanSpace ℝ (Fin 3)) :
    affinePlaneCoord η hη x = WithLp.toLp 2 ![⟪x, planeBasisU₁ η⟫_ℝ, ⟪x, planeBasisU₂ η⟫_ℝ] := by
  refine ext_inner_left ℝ fun q ↦ ?_
  rw [affinePlaneCoord_def, ContinuousLinearMap.adjoint_inner_right]
  change ⟪planeTangentIsometry η hη q, x⟫_ℝ = _
  rw [planeTangentIsometry_apply, inner_add_left, inner_smul_left, inner_smul_left,
    RCLike.conj_to_real, RCLike.conj_to_real, real_inner_comm (planeBasisU₁ η) x,
    real_inner_comm (planeBasisU₂ η) x]
  conv_rhs => rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]; ring

/-- Left inverse identity `affinePlaneCoord η hη (planeTangentIsometry η hη p) = p`. -/
@[grind =] theorem affinePlaneCoord_planeTangentIsometry (η : EuclideanSpace ℝ (Fin 3))
    (hη : ‖η‖ = 1) (p : EuclideanSpace ℝ (Fin 2)) :
    affinePlaneCoord η hη (planeTangentIsometry η hη p) = p := by
  refine ext_inner_left ℝ fun q ↦ ?_
  rw [affinePlaneCoord_def, ContinuousLinearMap.adjoint_inner_right]
  exact (planeTangentIsometry η hη).inner_map_map q p

/-- On the orthogonal complement `⟪η, y⟫_ℝ = 0`, `planeTangentIsometry η hη` is right-inverse to
`affinePlaneCoord η hη`. -/
theorem planeTangentIsometry_affinePlaneCoord_of_inner_eq_zero {η y : EuclideanSpace ℝ (Fin 3)}
    (hη : ‖η‖ = 1) (hy : ⟪η, y⟫_ℝ = 0) :
    planeTangentIsometry η hη (affinePlaneCoord η hη y) = y := by
  have hy' : ⟪y, η⟫_ℝ = 0 := by rwa [real_inner_comm]
  conv_rhs => rw [eq_inner_smul_add_planeBasis hη y, hy', zero_smul, zero_add]
  rw [planeTangentIsometry_apply, affinePlaneCoord_apply]; rfl

/-- Bijection between the planar unit circle `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1` and
the set `{ξ : EuclideanSpace ℝ (Fin 3) | ‖ξ‖ = 1 ∧ ⟪η, ξ⟫_ℝ = 0}` of unit tangent directions on
`affinePlane η z`. -/
@[expose]
def planeTangentSphereEquiv (η : EuclideanSpace ℝ (Fin 3)) (hη : ‖η‖ = 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃
      {ξ : EuclideanSpace ℝ (Fin 3) | ‖ξ‖ = 1 ∧ ⟪η, ξ⟫_ℝ = 0} where
  toFun ω := ⟨planeTangentIsometry η hη ω.1,
    by rw [(planeTangentIsometry η hη).norm_map, norm_eq_of_mem_sphere ω],
    inner_self_planeTangentIsometry η hη ω.1⟩
  invFun ξ := ⟨affinePlaneCoord η hη ξ.1, by
    rw [mem_sphere_zero_iff_norm, ← (planeTangentIsometry η hη).norm_map,
      planeTangentIsometry_affinePlaneCoord_of_inner_eq_zero hη ξ.2.2, ξ.2.1]⟩
  left_inv ω := Subtype.ext (affinePlaneCoord_planeTangentIsometry η hη ω.1)
  right_inv ξ := Subtype.ext (planeTangentIsometry_affinePlaneCoord_of_inner_eq_zero hη ξ.2.2)

theorem planeTangentSphereEquiv_def (η : EuclideanSpace ℝ (Fin 3)) (hη : ‖η‖ = 1) :
    (fun ω ↦ (planeTangentSphereEquiv η hη ω : EuclideanSpace ℝ (Fin 3))) =
      fun ω ↦ planeTangentIsometry η hη ω.1 := rfl

@[simp, grind =] theorem planeTangentSphereEquiv_apply (η : EuclideanSpace ℝ (Fin 3))
    (hη : ‖η‖ = 1) (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (planeTangentSphereEquiv η hη ω : EuclideanSpace ℝ (Fin 3)) =
      planeTangentIsometry η hη ω.1 := rfl

@[simp, grind =] theorem planeTangentSphereEquiv_symm_apply (η : EuclideanSpace ℝ (Fin 3))
    (hη : ‖η‖ = 1) (ξ : {ξ : EuclideanSpace ℝ (Fin 3) | ‖ξ‖ = 1 ∧ ⟪η, ξ⟫_ℝ = 0}) :
    ((planeTangentSphereEquiv η hη).symm ξ : EuclideanSpace ℝ (Fin 2)) =
      affinePlaneCoord η hη ξ.1 := rfl

/-- `planeTangentIsometry η hη` restricts to a bijection from `Metric.sphere 0 1` onto
`{ξ : EuclideanSpace ℝ (Fin 3) | ‖ξ‖ = 1 ∧ ⟪η, ξ⟫_ℝ = 0}`. -/
theorem bijOn_planeTangentIsometry_sphere (η : EuclideanSpace ℝ (Fin 3)) (hη : ‖η‖ = 1) :
    Set.BijOn (planeTangentIsometry η hη) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      {ξ : EuclideanSpace ℝ (Fin 3) | ‖ξ‖ = 1 ∧ ⟪η, ξ⟫_ℝ = 0} := by
  refine ⟨fun ω hω ↦ ⟨?_, inner_self_planeTangentIsometry η hη ω⟩,
    (planeTangentIsometry η hη).injective.injOn, fun ξ hξ ↦ ?_⟩
  · rw [(planeTangentIsometry η hη).norm_map]; exact mem_sphere_zero_iff_norm.mp hω
  · let ω := (planeTangentSphereEquiv η hη).symm ⟨ξ, hξ⟩
    exact ⟨ω.1, ω.2, congrArg Subtype.val ((planeTangentSphereEquiv η hη).apply_symm_apply ⟨ξ, hξ⟩)⟩

/-- Isometric affine parametrization `p ↦ z • η + planeTangentIsometry η hη p` of the plane
`affinePlane η z` (`‖η‖ = 1`) by `ℝ²`. -/
@[expose]
def affinePlaneMap (η : EuclideanSpace ℝ (Fin 3)) (hη : ‖η‖ = 1) (z : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  z • η + planeTangentIsometry η hη p

theorem affinePlaneMap_def (η : EuclideanSpace ℝ (Fin 3)) (hη : ‖η‖ = 1) (z : ℝ) :
    affinePlaneMap η hη z = fun p ↦ z • η + planeTangentIsometry η hη p := rfl

@[simp, grind =] theorem affinePlaneMap_apply (η : EuclideanSpace ℝ (Fin 3)) (hη : ‖η‖ = 1) (z : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    affinePlaneMap η hη z p = z • η + planeTangentIsometry η hη p := rfl

/-- Evaluating `affinePlaneMap η hη z` at the origin `0` yields the normal basepoint `z • η`. -/
@[grind =] theorem affinePlaneMap_apply_zero (η : EuclideanSpace ℝ (Fin 3)) (hη : ‖η‖ = 1)
    (z : ℝ) : affinePlaneMap η hη z 0 = z • η := by rw [affinePlaneMap_apply, map_zero, add_zero]

/-- Every point parameterized by `affinePlaneMap η hη z` lies on `affinePlane η z`. -/
theorem affinePlaneMap_mem_affinePlane (η : EuclideanSpace ℝ (Fin 3)) (hη : ‖η‖ = 1)
    (z : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : affinePlaneMap η hη z p ∈ affinePlane η z := by
  rw [mem_affinePlane_iff, affinePlaneMap_apply, inner_add_left, inner_smul_left,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, hη, one_pow, mul_one,
    inner_planeTangentIsometry_self, add_zero]

/-- Coordinate recovery `affinePlaneCoord η hη (affinePlaneMap η hη z p) = p`. -/
@[grind =] theorem affinePlaneCoord_affinePlaneMap (η : EuclideanSpace ℝ (Fin 3))
    (hη : ‖η‖ = 1) (z : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    affinePlaneCoord η hη (affinePlaneMap η hη z p) = p := by
  have hz : affinePlaneCoord η hη (z • η) = 0 := by ext i; fin_cases i <;> simp
  rw [affinePlaneMap_apply, map_add, hz, zero_add, affinePlaneCoord_planeTangentIsometry]

/-- Right inverse identity on `affinePlane η z`: for `x ∈ affinePlane η z`,
`affinePlaneMap η hη z (affinePlaneCoord η hη x) = x`. -/
theorem affinePlaneMap_affinePlaneCoord {η x : EuclideanSpace ℝ (Fin 3)} (hη : ‖η‖ = 1) {z : ℝ}
    (hx : x ∈ affinePlane η z) : affinePlaneMap η hη z (affinePlaneCoord η hη x) = x := by
  rw [mem_affinePlane_iff] at hx
  conv_rhs => rw [eq_inner_smul_add_planeBasis hη x, hx, add_assoc]
  rw [affinePlaneMap_apply, planeTangentIsometry_apply, affinePlaneCoord_apply]; rfl

/-- `affinePlaneMap η hη z` is an isometry from `ℝ²` into `ℝ³`. -/
theorem isometry_affinePlaneMap (η : EuclideanSpace ℝ (Fin 3)) (hη : ‖η‖ = 1) (z : ℝ) :
    Isometry (affinePlaneMap η hη z) :=
  (Isometry.of_dist_eq fun a b ↦ dist_add_left (z • η) a b).comp
    (planeTangentIsometry η hη).isometry

/-- `affinePlaneMap η hη z` is `C^∞`-smooth (`ContDiff ℝ (⊤ : ℕ∞)`). -/
theorem contDiff_affinePlaneMap (η : EuclideanSpace ℝ (Fin 3)) (hη : ‖η‖ = 1) (z : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (affinePlaneMap η hη z) :=
  contDiff_const.add (planeTangentIsometry η hη).toContinuousLinearMap.contDiff

/-- Affine ray compatibility: planar rays `p + s • ξ₂` map under `affinePlaneMap η hη z` to
three-dimensional rays `affinePlaneMap η hη z p + s • planeTangentIsometry η hη ξ₂` in
`affinePlane η z`. -/
theorem affinePlaneMap_add_smul (η : EuclideanSpace ℝ (Fin 3)) (hη : ‖η‖ = 1) (z : ℝ)
    (p ξ₂ : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    affinePlaneMap η hη z (p + s • ξ₂) =
      affinePlaneMap η hη z p + s • planeTangentIsometry η hη ξ₂ := by
  rw [affinePlaneMap_apply, affinePlaneMap_apply, map_add, map_smul, add_assoc]

section PlaneRegularity

variable {E : Type*}

/-- Frame-independent `C^∞` smoothness of a field `B : EuclideanSpace ℝ (Fin 3) → E` along the
affine plane `affinePlane η z`: `B (z • η + φ ·)` is `ContDiff ℝ (⊤ : ℕ∞)` on `ℝ²` for every
isometric tangent frame `φ : ℝ² →ₗᵢ[ℝ] ℝ³` orthogonal to `η`. -/
@[expose]
def IsSmoothOnAffinePlane [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η : EuclideanSpace ℝ (Fin 3)) (z : ℝ) (B : EuclideanSpace ℝ (Fin 3) → E) : Prop :=
  ∀ (φ : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)),
    (∀ p, ⟪φ p, η⟫_ℝ = 0) → ContDiff ℝ (⊤ : ℕ∞) (fun p ↦ B (z • η + φ p))

theorem isSmoothOnAffinePlane_def [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η : EuclideanSpace ℝ (Fin 3)) (z : ℝ) (B : EuclideanSpace ℝ (Fin 3) → E) :
    IsSmoothOnAffinePlane η z B ↔
      ∀ (φ : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)),
        (∀ p, ⟪φ p, η⟫_ℝ = 0) → ContDiff ℝ (⊤ : ℕ∞) (fun p ↦ B (z • η + φ p)) := Iff.rfl

/-- Frame-independent compact support of a field `B : EuclideanSpace ℝ (Fin 3) → E` along the
affine plane `affinePlane η z`: `B (z • η + φ ·)` has compact support on `ℝ²` for every isometric
tangent frame `φ : ℝ² →ₗᵢ[ℝ] ℝ³` orthogonal to `η`. -/
@[expose]
def HasCompactSupportOnAffinePlane [Zero E]
    (η : EuclideanSpace ℝ (Fin 3)) (z : ℝ) (B : EuclideanSpace ℝ (Fin 3) → E) : Prop :=
  ∀ (φ : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)),
    (∀ p, ⟪φ p, η⟫_ℝ = 0) → HasCompactSupport (fun p ↦ B (z • η + φ p))

theorem hasCompactSupportOnAffinePlane_def [Zero E]
    (η : EuclideanSpace ℝ (Fin 3)) (z : ℝ) (B : EuclideanSpace ℝ (Fin 3) → E) :
    HasCompactSupportOnAffinePlane η z B ↔
      ∀ (φ : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)),
        (∀ p, ⟪φ p, η⟫_ℝ = 0) → HasCompactSupport (fun p ↦ B (z • η + φ p)) := Iff.rfl

private def tangentFrameOrthogonalEquiv {η : EuclideanSpace ℝ (Fin 3)} (hη : ‖η‖ = 1)
    (φ : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (hφ : ∀ p, ⟪φ p, η⟫_ℝ = 0) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := by
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (affinePlaneCoord η hη).toLinearMap.comp φ.toLinearMap
  have hfactor : ∀ p, planeTangentIsometry η hη (L p) = φ p := fun p ↦
    planeTangentIsometry_affinePlaneCoord_of_inner_eq_zero hη
      (by simpa only [LinearIsometry.coe_toLinearMap, real_inner_comm] using hφ p)
  have hnorm : ∀ p, ‖L p‖ = ‖p‖ := fun p ↦ by
    rw [← (planeTangentIsometry η hη).norm_map, hfactor, φ.norm_map]
  have hinj : Function.Injective L := fun p q hpq ↦ by
    have h0 : ‖L (p - q)‖ = 0 := by rw [map_sub, hpq, sub_self, norm_zero]
    exact sub_eq_zero.mp (norm_eq_zero.mp (hnorm (p - q) ▸ h0))
  exact { LinearEquiv.ofBijective L ⟨hinj, LinearMap.surjective_of_injective hinj⟩ with
    norm_map' := hnorm }

private lemma planeTangentIsometry_tangentFrameOrthogonalEquiv {η : EuclideanSpace ℝ (Fin 3)}
    (hη : ‖η‖ = 1) (φ : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hφ : ∀ p, ⟪φ p, η⟫_ℝ = 0) (p : EuclideanSpace ℝ (Fin 2)) :
    planeTangentIsometry η hη (tangentFrameOrthogonalEquiv hη φ hφ p) = φ p :=
  planeTangentIsometry_affinePlaneCoord_of_inner_eq_zero hη
    (by simpa only [LinearIsometry.coe_toLinearMap, real_inner_comm] using hφ p)

@[simp, grind =] theorem isSmoothOnAffinePlane_iff_comp_affinePlaneMap
    [NormedAddCommGroup E] [NormedSpace ℝ E] {η : EuclideanSpace ℝ (Fin 3)} (hη : ‖η‖ = 1) (z : ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → E) :
    IsSmoothOnAffinePlane η z B ↔ ContDiff ℝ (⊤ : ℕ∞) (B ∘ affinePlaneMap η hη z) := by
  refine ⟨fun hB ↦ hB (planeTangentIsometry η hη) (inner_planeTangentIsometry_self η hη),
    fun hB φ hφ ↦ ?_⟩
  let O := tangentFrameOrthogonalEquiv hη φ hφ
  have heq : (fun p ↦ B (z • η + φ p)) = (B ∘ affinePlaneMap η hη z) ∘ O := by
    ext p
    simp only [Function.comp_apply, affinePlaneMap_apply,
      planeTangentIsometry_tangentFrameOrthogonalEquiv hη φ hφ p, O]
  exact heq ▸ hB.comp O.contDiff

@[simp, grind =] theorem hasCompactSupportOnAffinePlane_iff_comp_affinePlaneMap [Zero E]
    {η : EuclideanSpace ℝ (Fin 3)} (hη : ‖η‖ = 1) (z : ℝ) (B : EuclideanSpace ℝ (Fin 3) → E) :
    HasCompactSupportOnAffinePlane η z B ↔ HasCompactSupport (B ∘ affinePlaneMap η hη z) := by
  refine ⟨fun hB ↦ hB (planeTangentIsometry η hη) (inner_planeTangentIsometry_self η hη),
    fun hB φ hφ ↦ ?_⟩
  let O := tangentFrameOrthogonalEquiv hη φ hφ
  have heq : (fun p ↦ B (z • η + φ p)) = (B ∘ affinePlaneMap η hη z) ∘ O := by
    ext p; simp only [Function.comp_apply, affinePlaneMap_apply,
      planeTangentIsometry_tangentFrameOrthogonalEquiv hη φ hφ p, O]
  rw [heq]
  exact HasCompactSupport.of_support_subset_isCompact (hB.isCompact.image O.symm.continuous)
    fun p hp ↦ ⟨O p, subset_tsupport _ hp, O.symm_apply_apply p⟩

/-- Global `C^∞` smoothness `ContDiff ℝ (⊤ : ℕ∞) B` on `ℝ³` implies `IsSmoothOnAffinePlane η z B`
on every affine plane `affinePlane η z`. -/
theorem isSmoothOnAffinePlane_of_contDiff [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : EuclideanSpace ℝ (Fin 3) → E} (hB : ContDiff ℝ (⊤ : ℕ∞) B)
    (η : EuclideanSpace ℝ (Fin 3)) (z : ℝ) : IsSmoothOnAffinePlane η z B :=
  fun φ _ ↦ hB.comp (contDiff_const.add φ.toContinuousLinearMap.contDiff)

/-- Global compact support `HasCompactSupport B` on `ℝ³` implies
`HasCompactSupportOnAffinePlane η z B` on every affine plane `affinePlane η z`. -/
theorem hasCompactSupportOnAffinePlane_of_hasCompactSupport [Zero E]
    {B : EuclideanSpace ℝ (Fin 3) → E} (hB : HasCompactSupport B)
    (η : EuclideanSpace ℝ (Fin 3)) (z : ℝ) : HasCompactSupportOnAffinePlane η z B := by
  intro φ _
  obtain ⟨R, hR⟩ := hB.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 3))
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (R + ‖z • η‖)) fun p hp ↦ ?_
  have hmem : ‖z • η + φ p‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR (subset_tsupport B hp)
  rw [Metric.mem_closedBall, dist_zero_right]
  calc
    ‖p‖ = ‖(z • η + φ p) - z • η‖ := by rw [← φ.norm_map p, add_sub_cancel_left]
    _ ≤ ‖z • η + φ p‖ + ‖z • η‖ := norm_sub_le _ _
    _ ≤ R + ‖z • η‖ := add_le_add_left hmem _

end PlaneRegularity

/-! ### 3. Planar scalar and vector X-ray transforms and unconditional standard Lean axioms
  injectivity -/

/-- The planar scalar X-ray transform `X(f)(x, ξ) = ∫ s : ℝ, f (x + s • ξ)` along the line
through `x` in direction `ξ` on `ℝ²`. -/
@[expose]
def planarXRayTransform (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ s : ℝ, f (x + s • ξ)

theorem planarXRayTransform_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    planarXRayTransform f = fun x ξ : EuclideanSpace ℝ (Fin 2) ↦ ∫ s : ℝ, f (x + s • ξ) := rfl

@[simp, grind =] theorem planarXRayTransform_apply (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin 2)) : planarXRayTransform f x ξ = ∫ s : ℝ, f (x + s • ξ) := rfl

/-- The planar X-ray transform of the zero function vanishes identically. -/
@[grind =] theorem planarXRayTransform_zero (x ξ : EuclideanSpace ℝ (Fin 2)) :
    planarXRayTransform (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x ξ = 0 := by
  simp [planarXRayTransform_apply]

/-- Additivity of `planarXRayTransform` for ray-integrable functions. -/
theorem planarXRayTransform_add {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (x ξ : EuclideanSpace ℝ (Fin 2)) (hf : Integrable (fun s : ℝ ↦ f (x + s • ξ)) volume)
    (hg : Integrable (fun s : ℝ ↦ g (x + s • ξ)) volume) :
    planarXRayTransform (f + g) x ξ = planarXRayTransform f x ξ + planarXRayTransform g x ξ :=
  integral_add hf hg

/-- Subtractivity of `planarXRayTransform` for ray-integrable functions. -/
theorem planarXRayTransform_sub {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (x ξ : EuclideanSpace ℝ (Fin 2)) (hf : Integrable (fun s : ℝ ↦ f (x + s • ξ)) volume)
    (hg : Integrable (fun s : ℝ ↦ g (x + s • ξ)) volume) :
    planarXRayTransform (f - g) x ξ = planarXRayTransform f x ξ - planarXRayTransform g x ξ :=
  integral_sub hf hg

/-- Scalar homogeneity of `planarXRayTransform`. -/
theorem planarXRayTransform_smul (c : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin 2)) :
    planarXRayTransform (c • f) x ξ = c * planarXRayTransform f x ξ := by
  simp only [planarXRayTransform_apply, Pi.smul_apply, smul_eq_mul, integral_const_mul]

/-- Negating the integrand negates `planarXRayTransform`. -/
@[grind =] theorem planarXRayTransform_neg (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin 2)) :
    planarXRayTransform (-f) x ξ = -planarXRayTransform f x ξ :=
  integral_neg _

/-- Reversing the ray direction leaves the unattenuated scalar `planarXRayTransform` unchanged. -/
@[grind =] theorem planarXRayTransform_neg_dir (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin 2)) :
    planarXRayTransform f x (-ξ) = planarXRayTransform f x ξ := by
  simpa only [planarXRayTransform_apply, smul_neg, ← neg_smul] using
    MeasureTheory.integral_neg_eq_self (fun s : ℝ ↦ f (x + s • ξ)) volume

/-- Shifting the basepoint along the ray direction leaves `planarXRayTransform` unchanged. -/
@[grind =] theorem planarXRayTransform_add_smul (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planarXRayTransform f (x + t • ξ) ξ = planarXRayTransform f x ξ := by
  have hshift : (fun s : ℝ ↦ f (x + t • ξ + s • ξ)) = fun s : ℝ ↦ f (x + (s + t) • ξ) := by
    ext s; rw [add_smul, add_comm (s • ξ) (t • ξ), add_assoc]
  simpa only [planarXRayTransform_apply, hshift] using
    integral_add_right_eq_self (fun u : ℝ ↦ f (x + u • ξ)) t

/-- Forward Radon–X-ray bridge: for every `ω : Metric.sphere 0 1` and `s : ℝ`,
`planarXRayTransform f (s • ω.1) (perpUnit2 ω.1) = realRadonTransform f ω s`. -/
theorem planarXRayTransform_perpUnit2_eq_realRadonTransform (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ) :
    planarXRayTransform f (s • ω.1) (perpUnit2 ω.1) = realRadonTransform f ω s := rfl

private lemma perpUnit2_perpUnit2 (u : EuclideanSpace ℝ (Fin 2)) :
    perpUnit2 (perpUnit2 u) = -u := by
  ext i; fin_cases i <;> simp [perpUnit2_ofLp_zero, perpUnit2_ofLp_one]

/-- Converse X-ray–Radon bridge: for any unit direction `ξ` (`‖ξ‖ = 1`) and basepoint
`x : EuclideanSpace ℝ (Fin 2)`, `planarXRayTransform f x ξ` equals
`realRadonTransform f ω ⟪x, ω.1⟫_ℝ` at the perpendicular unit normal `ω = perpUnit2 (-ξ)`. -/
theorem planarXRayTransform_eq_realRadonTransform (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) :
    let ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨perpUnit2 (-ξ), by rw [mem_sphere_zero_iff_norm, norm_perpUnit2, norm_neg, hξ]⟩
    planarXRayTransform f x ξ = realRadonTransform f ω ⟪x, ω.1⟫_ℝ := by
  intro ω
  have hperp : perpUnit2 ω.1 = ξ := by
    change perpUnit2 (perpUnit2 (-ξ)) = ξ; rw [perpUnit2_perpUnit2, neg_neg]
  have hsq : ξ.ofLp 0 ^ 2 + ξ.ofLp 1 ^ 2 = 1 := by
    have h1 : ‖ξ‖ ^ 2 = 1 := by rw [hξ, one_pow]
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at h1
    simpa only [Real.norm_eq_abs, sq_abs] using h1
  have hdecomp : x = ⟪x, ω.1⟫_ℝ • ω.1 + ⟪x, ξ⟫_ℝ • ξ := by
    ext i; fin_cases i <;>
      simp only [ω, Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
        perpUnit2_ofLp_zero, perpUnit2_ofLp_one, WithLp.ofLp_neg, Pi.neg_apply, neg_neg]
    · linear_combination -x.ofLp 0 * hsq
    · linear_combination -x.ofLp 1 * hsq
  conv_lhs => rw [hdecomp]
  rw [planarXRayTransform_add_smul, ← hperp, planarXRayTransform_perpUnit2_eq_realRadonTransform]

/-- **Unconditional standard Lean axioms planar scalar X-ray injectivity.** If `f : ℝ² → ℝ` is
  continuous with
compact support and its planar X-ray transform vanishes along all lines in all unit directions,
then `f = 0`. -/
theorem eq_zero_of_planarXRayTransform_eq_zero {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) (hX : ∀ x : EuclideanSpace ℝ (Fin 2),
      ∀ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, planarXRayTransform f x ξ.1 = 0) :
    f = 0 := by
  let g₀ : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ (f x : ℂ)
  have hg₀_int : Integrable g₀ volume :=
    Complex.ofRealCLM.integrable_comp (hf_cont.integrable_of_hasCompactSupport hf_supp)
  obtain ⟨R₀, hR₀⟩ := hf_supp.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  have hg₀_supp : ∀ x, x ∉ Metric.closedBall 0 (max R₀ 0) → g₀ x = 0 := fun x hx ↦ by
    have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
      hx (Metric.closedBall_subset_closedBall (le_max_left R₀ 0) (hR₀ hmem))
    simp [g₀, hfx]
  have hslice : ∀ v, ‖v‖ = 1 → ∀ y ∈ orthogonalHyperplane v,
      attenuatedRaySlice 0 g₀ 0 v y = 0 := fun v hv y _ ↦ by
    rw [attenuatedRaySlice_apply]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, Pi.zero_apply,
      zero_apply, add_zero, g₀]
    have h_ofReal : (∫ s : ℝ, (f (y + s • v) : ℂ)) = ((∫ s : ℝ, f (y + s • v) : ℝ) : ℂ) :=
      integral_ofReal (𝕜 := ℂ)
    rw [h_ofReal, ← planarXRayTransform_apply,
      hX y ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩, Complex.ofReal_zero]
  have hf_ae : f =ᵐ[volume] (0 : EuclideanSpace ℝ (Fin 2) → ℝ) :=
    (ae_eq_zero_of_attenuatedRaySlice_zero_eq_zero (le_rfl : 2 ≤ 2) (le_max_right R₀ 0) hg₀_int
      hg₀_supp hslice).mono fun x hx ↦ by simpa [g₀] using congrArg Complex.re hx
  exact (hf_cont.ae_eq_iff_eq volume continuous_const).mp hf_ae

/-- **Unconditional standard Lean axioms real planar Radon injectivity.** If `f : ℝ² → ℝ` is
  continuous with
compact support and `realRadonTransform f ω s = 0` for all `ω ∈ S¹` and `s ∈ ℝ`, then `f = 0`. -/
theorem eq_zero_of_realRadonTransform_eq_zero {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (hR : ∀ (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ),
      realRadonTransform f ω s = 0) : f = 0 :=
  eq_zero_of_planarXRayTransform_eq_zero hf_cont hf_supp fun x ξ ↦ by
    rw [planarXRayTransform_eq_realRadonTransform f x (norm_eq_of_mem_sphere ξ)]; exact hR _ _

private lemma integrable_ray_of_continuous_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    {F : EuclideanSpace ℝ (Fin 2) → E} (hF_cont : Continuous F) (hF_supp : HasCompactSupport F)
    (x : EuclideanSpace ℝ (Fin 2)) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) :
    Integrable (fun s : ℝ ↦ F (x + s • ξ)) volume := by
  obtain ⟨R, hR⟩ := hF_supp.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  let M : ℝ := max R 0 + ‖x‖
  refine (hF_cont.comp (continuous_const.add (continuous_id.smul
    continuous_const))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M)) fun s hs ↦ ?_)
  have hmem : ‖x + s • ξ‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR (subset_tsupport F hs)
  refine abs_le.mp <| calc
    |s| = ‖(x + s • ξ) - x‖ := by rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hξ, mul_one]
    _ ≤ ‖x + s • ξ‖ + ‖x‖ := norm_sub_le _ _
    _ ≤ max R 0 + ‖x‖ := by linarith [hmem, le_max_left R 0]

/-- **Unconditional standard Lean axioms planar 3D-vector X-ray injectivity.** If
`F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)` is continuous with compact support and
its Bochner line integral `∫ s : ℝ, F (x + s • ξ.1)` vanishes for all `x ∈ ℝ²` and `ξ ∈ S¹`,
then `F = 0`. -/
theorem eq_zero_of_integral_planar_ray_eq_zero
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} (hF_cont : Continuous F)
    (hF_supp : HasCompactSupport F) (hX : ∀ x : EuclideanSpace ℝ (Fin 2),
      ∀ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ∫ s : ℝ, F (x + s • ξ.1) = 0) :
    F = 0 := by
  have hcoord : ∀ i : Fin 3, (fun p ↦ F p i) = 0 := fun i ↦ by
    let proj : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj i
    refine eq_zero_of_planarXRayTransform_eq_zero (proj.continuous.comp hF_cont)
      (hF_supp.comp_left (map_zero proj)) fun x ξ ↦ ?_
    have hcomm := proj.integral_comp_comm
      (integrable_ray_of_continuous_hasCompactSupport hF_cont hF_supp x (norm_eq_of_mem_sphere ξ))
    rw [planarXRayTransform_apply]; change ∫ s : ℝ, proj (F (x + s • ξ.1)) = 0
    rw [hcomm, hX x ξ, map_zero]
  ext p i; exact congrFun (hcoord i) p

/-- **Componentwise real Radon injectivity for 3D-vector fields on `ℝ²`.** If
`F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)` is continuous with compact support and
`realRadonTransform (fun p ↦ F p i) ω s = 0` for all `i : Fin 3`, `ω ∈ S¹`, and `s ∈ ℝ`, then
`F = 0`. -/
theorem eq_zero_of_realRadonTransform_coord_eq_zero
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} (hF_cont : Continuous F)
    (hF_supp : HasCompactSupport F)
    (hR : ∀ (i : Fin 3) (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ),
      realRadonTransform (fun p ↦ F p i) ω s = 0) : F = 0 := by
  have hcoord : ∀ i : Fin 3, (fun p ↦ F p i) = 0 := fun i ↦
    let proj : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj i
    eq_zero_of_realRadonTransform_eq_zero (proj.continuous.comp hF_cont)
      (hF_supp.comp_left (map_zero proj)) (hR i)
  ext p i; exact congrFun (hcoord i) p

/-- **Affine-plane slice X-ray injectivity for 3D magnetic fields.** For a unit normal `η`
(`‖η‖ = 1`), offset `z : ℝ`, and `B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)` whose
restriction `B ∘ affinePlaneMap η hη z` is continuous and compactly supported on `ℝ²`, if
`∫ s : ℝ, B (x + s • ξ) = 0` for every `x ∈ affinePlane η z` and every unit tangent direction `ξ`
(`‖ξ‖ = 1 ∧ ⟪η, ξ⟫_ℝ = 0`), then `B x = 0` for all `x ∈ affinePlane η z`. -/
theorem eq_zero_on_affinePlane_of_integral_ray_eq_zero {η : EuclideanSpace ℝ (Fin 3)}
    (hη : ‖η‖ = 1) {z : ℝ} {B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hB_cont : Continuous (B ∘ affinePlaneMap η hη z))
    (hB_supp : HasCompactSupport (B ∘ affinePlaneMap η hη z))
    (hray : ∀ x ∈ affinePlane η z, ∀ ξ : EuclideanSpace ℝ (Fin 3),
      ‖ξ‖ = 1 → ⟪η, ξ⟫_ℝ = 0 → ∫ s : ℝ, B (x + s • ξ) = 0) :
    ∀ x ∈ affinePlane η z, B x = 0 := by
  have hF0 : B ∘ affinePlaneMap η hη z = 0 :=
    eq_zero_of_integral_planar_ray_eq_zero hB_cont hB_supp fun p ξ₂ ↦ by
      have hcompat : (fun s : ℝ ↦ (B ∘ affinePlaneMap η hη z) (p + s • ξ₂.1)) =
          fun s : ℝ ↦ B (affinePlaneMap η hη z p + s • planeTangentIsometry η hη ξ₂.1) := by
        ext s; simp only [Function.comp_apply, affinePlaneMap_add_smul]
      rw [hcompat]
      exact hray (affinePlaneMap η hη z p) (affinePlaneMap_mem_affinePlane η hη z p)
        (planeTangentIsometry η hη ξ₂.1)
        (by rw [(planeTangentIsometry η hη).norm_map, norm_eq_of_mem_sphere ξ₂])
        (inner_self_planeTangentIsometry η hη ξ₂.1)
  intro x hx
  rw [← affinePlaneMap_affinePlaneCoord hη hx]
  exact congrFun hF0 (affinePlaneCoord η hη x)

/-! ### 4. Smooth compact-support bump and non-commuting 3D magnetic field witnesses -/

/-- Existence of a non-negative `C^∞` compactly supported planar bump function `φ : ℝ² → ℝ` that
is strictly positive at the origin and has strictly positive line integral along every unit
direction through the origin. -/
theorem exists_contDiff_hasCompactSupport_planarBump :
    ∃ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ (∀ p, 0 ≤ φ p) ∧ 0 < φ 0 ∧
        ∀ ξ : EuclideanSpace ℝ (Fin 2), ‖ξ‖ = 1 → 0 < ∫ s : ℝ, φ (s • ξ) := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, b.nonneg', ?_, fun ξ hξ ↦ ?_⟩
  · rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)]; exact zero_lt_one
  · have h_int' : Integrable (fun s : ℝ ↦ b (s • ξ)) volume := by
      simpa only [zero_add] using
        integrable_ray_of_continuous_hasCompactSupport b.continuous b.hasCompactSupport 0 hξ
    let ind : ℝ → ℝ := Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ ↦ (1 : ℝ))
    have hind_int : Integrable ind volume := (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
    have hle : ∀ s : ℝ, ind s ≤ b (s • ξ) := fun s ↦ by
      dsimp only [ind]; by_cases hs : s ∈ Set.Icc (-1 : ℝ) 1
      · rw [Set.indicator_of_mem hs, b.one_of_mem_closedBall]
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, hξ, mul_one]
        exact abs_le.mpr hs
      · rw [Set.indicator_of_notMem hs]; exact b.nonneg
    have hind_val : ∫ s : ℝ, ind s = 2 := by
      dsimp only [ind]
      rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le] <;>
        norm_num
    linarith [integral_mono hind_int h_int' hle]

private lemma hodgeStar3_e0_mul_e1_ne :
    hodgeStar3 (WithLp.toLp 2 ![1, 0, 0]) * hodgeStar3 (WithLp.toLp 2 ![0, 1, 0]) ≠
    hodgeStar3 (WithLp.toLp 2 ![0, 1, 0]) *
      hodgeStar3 (WithLp.toLp 2 ![1, 0, 0]) := by
  intro hcomm
  have hv := congrFun (congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M *ᵥ ![1, 0, 0]) hcomm) 1
  simp only [← Matrix.mulVec_mulVec, hodgeStar3_mulVec, cross_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one] at hv
  norm_num at hv

/-- For any unit normal `η` (`‖η‖ = 1`) and signed offset `z : ℝ`, there exist a globally `C^∞`
compactly supported magnetic field `B : ℝ³ → ℝ³` and two points `x₁, x₂ ∈ affinePlane η z` whose
Hodge star matrices `H(B x₁)` and `H(B x₂)` do not commute (confirming intended-domain
non-commutativity of smooth compactly supported planar magnetic slices). -/
theorem exists_contDiff_hasCompactSupport_noncomm_hodgeStar3_on_affinePlane
    {η : EuclideanSpace ℝ (Fin 3)} (hη : ‖η‖ = 1) (z : ℝ) :
    ∃ (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x₁ x₂ : EuclideanSpace ℝ (Fin 3)),
      ContDiff ℝ (⊤ : ℕ∞) B ∧ HasCompactSupport B ∧ IsSmoothOnAffinePlane η z B ∧
      HasCompactSupportOnAffinePlane η z B ∧ x₁ ∈ affinePlane η z ∧ x₂ ∈ affinePlane η z ∧
      hodgeStar3 (B x₁) * hodgeStar3 (B x₂) ≠
        hodgeStar3 (B x₂) * hodgeStar3 (B x₁) := by
  let x₁ : EuclideanSpace ℝ (Fin 3) := z • η
  let x₂ : EuclideanSpace ℝ (Fin 3) := z • η + (3 : ℝ) • planeBasisU₁ η
  let b₁ : ContDiffBump x₁ := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let b₂ : ContDiffBump x₂ := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let e₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
  let B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦ b₁ x • e₀ + b₂ x • e₁
  have hB_eq : (fun x ↦ ((b₁ : EuclideanSpace ℝ (Fin 3) → ℝ) • fun _ ↦ e₀) x +
      ((b₂ : EuclideanSpace ℝ (Fin 3) → ℝ) • fun _ ↦ e₁) x) = B := rfl
  have hB_smooth : ContDiff ℝ (⊤ : ℕ∞) B :=
    hB_eq ▸ ((b₁.contDiff (n := (⊤ : ℕ∞))).smul contDiff_const).add
      ((b₂.contDiff (n := (⊤ : ℕ∞))).smul contDiff_const)
  have hB_supp : HasCompactSupport B := HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall x₁ 2).union (isCompact_closedBall x₂ 2)) fun x hx ↦ by
      by_contra hnot
      rw [Set.mem_union, Metric.mem_closedBall, Metric.mem_closedBall, not_or, not_le, not_le]
        at hnot
      apply hx; dsimp only [B]
      rw [b₁.zero_of_le_dist hnot.1.le, b₂.zero_of_le_dist hnot.2.le,
        zero_smul, zero_smul, add_zero]
  have hx₁_mem : x₁ ∈ affinePlane η z := by simpa [x₁] using affinePlaneMap_mem_affinePlane η hη z 0
  have hx₂_mem : x₂ ∈ affinePlane η z := by
    rw [mem_affinePlane_iff]; dsimp only [x₂]
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hη, one_pow, mul_one, inner_planeBasisU₁_self, mul_zero, add_zero]
  have hdist₁₂ : dist x₁ x₂ = 3 := by
    rw [dist_eq_norm, show x₁ - x₂ = -((3 : ℝ) • planeBasisU₁ η) by dsimp only [x₁, x₂]; abel,
      norm_neg, norm_smul, Real.norm_eq_abs, norm_planeBasisU₁, mul_one]; norm_num
  have hBx₁ : B x₁ = e₀ := by
    dsimp only [B]; rw [b₁.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one),
      b₂.zero_of_le_dist (by linarith [hdist₁₂]), one_smul, zero_smul, add_zero]
  have hBx₂ : B x₂ = e₁ := by
    dsimp only [B]; rw [b₁.zero_of_le_dist (by rw [dist_comm]; linarith [hdist₁₂]),
      b₂.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one),
      zero_smul, one_smul, zero_add]
  refine ⟨B, x₁, x₂, hB_smooth, hB_supp, isSmoothOnAffinePlane_of_contDiff hB_smooth η z,
    hasCompactSupportOnAffinePlane_of_hasCompactSupport hB_supp η z, hx₁_mem, hx₂_mem, ?_⟩
  rw [hBx₁, hBx₂]; exact hodgeStar3_e0_mul_e1_ne

end Papers.arxiv_1903_10884
