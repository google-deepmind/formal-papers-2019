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

public import PaperLib.Analysis.NonAbelianRadonTransform.RayTransport
public import Papers.arxiv_1903_10884.AffinePlane

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Three-Dimensional Larmor Spin Transport, Planar Slice Reduction, and Linearization

Develops the physical Larmor spin-transport forward model for polarimetric neutron tomography of
magnetic fields (PNTMF) and its planar slice reduction, differential calculus, non-commuting
exponential counterexample, transpose ODE errata disproof, Duhamel linearization, and
polyenergetic uniqueness.

## Main declarations

- **Constants, potential, and forward map (`namespace Papers.arxiv_1903_10884`)**:
  `neutronGyromagneticRatio`, `larmorPotential`,
  `spinTransportMatrix`, `pntmfForwardMap`,
  `planarLarmorHiggs`, `pntmfPlanarForward`,
  `dPntmfForwardMap`.
- **Planar slice reduction (`namespace Papers.arxiv_1903_10884`)**:
  `rayPropagator_larmorPotential_affinePlaneMap`,
  `spinTransportMatrix_affinePlaneMap`,
  `pntmfForwardMap_affinePlaneMap`.
- **Transport ODEs, `SO(3)` conservation, and non-commuting fields**:
  `hasDerivAt_spinTransportMatrix_shift`,
  `tendsto_spinTransportMatrix_atBot`,
  `tendsto_spinTransportMatrix_atTop`,
  `hasDerivAt_spinTransportMatrix_col`,
  `tendsto_spinTransportMatrix_col_atBot`,
  `hasDerivAt_spinTransportMatrix_transpose_mul_self`,
  `spinTransportMatrix_mem_specialOrthogonalGroup`,
  `pntmfForwardMap_mem_specialOrthogonalGroup`,
  `pntmfForwardMap_add_smul`,
  `pntmfForwardMap_eq_rodriguesRotation`,
  `exists_pntmfForwardMap_ne_exp_integral`.
- **Transpose ODE repair, Errata disproof, and Linearization**:
  `hasDerivAt_spinTransportMatrix_transpose`,
  `exists_deriv_spinTransportMatrix_transpose_ne_neg_hodgeStar3_mul`,
  `dPntmfForwardMap_eq_mul_integral`,
  `hasDerivAt_pntmfForwardMap`,
  `norm_pntmfForwardMap_sub_sub_dPntmfForwardMap_le`,
  `dPntmfForwardMap_zero`,
  `dPntmfForwardMap_zero_apply_zero_one`,
  `dPntmfForwardMap_zero_apply_one_two`,
  `dPntmfForwardMap_zero_apply_two_zero`,
  `abs_pntmfForwardMap_zero_one_sub_le`,
  `abs_pntmfForwardMap_one_two_sub_le`,
  `abs_pntmfForwardMap_two_zero_sub_le`,
  `pntmfPlanarForward_entry_sub_realRadonTransform_le`,
  `eq_zero_on_affinePlane_of_dPntmfForwardMap_zero_eq_zero`,
  `eqOn_affinePlane_of_pntmfForwardMap_eq_eventually_atTop`.

## Source correspondence

Read against `arXiv:1903.10884v2` (`neutronSpin.tex`):
- Section 2 (Eq. (1)): `neutronGyromagneticRatio`,
  `hasDerivAt_spinTransportMatrix_col`, `tendsto_spinTransportMatrix_col_atBot`.
- Section 3 (Eq. (4), Eq. (5)): `larmorPotential`,
  `spinTransportMatrix`, `pntmfForwardMap`, `hasDerivAt_spinTransportMatrix_shift`,
  `tendsto_spinTransportMatrix_atBot`, `tendsto_spinTransportMatrix_atTop`,
  `hasDerivAt_spinTransportMatrix_transpose_mul_self`,
  `spinTransportMatrix_mem_specialOrthogonalGroup`, `pntmfForwardMap_mem_specialOrthogonalGroup`,
  `pntmfForwardMap_add_smul`, `pntmfForwardMap_eq_rodriguesRotation`,
  `exists_pntmfForwardMap_ne_exp_integral`.
- Section 5: `planarLarmorHiggs`,
  `pntmfPlanarForward`, `rayPropagator_larmorPotential_affinePlaneMap`,
  `spinTransportMatrix_affinePlaneMap`, `pntmfForwardMap_affinePlaneMap`,
  `eqOn_affinePlane_of_pntmfForwardMap_eq_eventually_atTop`.
- Section 6 (Eq. (12), Eq. (13), Eq. (14)):
  `hasDerivAt_spinTransportMatrix_transpose`,
  `exists_deriv_spinTransportMatrix_transpose_ne_neg_hodgeStar3_mul`,
  `dPntmfForwardMap`, `dPntmfForwardMap_eq_mul_integral`, `hasDerivAt_pntmfForwardMap`,
  `norm_pntmfForwardMap_sub_sub_dPntmfForwardMap_le`, `dPntmfForwardMap_zero`,
  `dPntmfForwardMap_zero_apply_zero_one`, `dPntmfForwardMap_zero_apply_one_two`,
  `dPntmfForwardMap_zero_apply_two_zero`, `abs_pntmfForwardMap_zero_one_sub_le`,
  `abs_pntmfForwardMap_one_two_sub_le`, `abs_pntmfForwardMap_two_zero_sub_le`,
  `pntmfPlanarForward_entry_sub_realRadonTransform_le`,
  `eq_zero_on_affinePlane_of_dPntmfForwardMap_zero_eq_zero`.

-/

public section

noncomputable section

namespace Papers.arxiv_1903_10884

open MeasureTheory Set Filter
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

/-! ### 1. Physical Constants, 3D Larmor Potential, Forward Map, and Planar Slice Reduction -/

section Definitions

/-- Neutron gyromagnetic ratio
$\gamma_N = -1.8324 \times 10^8\ \mathrm{rad}\ \mathrm{s}^{-1}\ \mathrm{T}^{-1}$. -/
@[expose] def neutronGyromagneticRatio : ℝ := -1.8324e8

lemma neutronGyromagneticRatio_def : neutronGyromagneticRatio = -1.8324e8 := rfl

/-- Strict negativity of `neutronGyromagneticRatio`. -/
theorem neutronGyromagneticRatio_lt_zero : neutronGyromagneticRatio < 0 := by
  rw [neutronGyromagneticRatio_def]; norm_num

/-- Nonvanishing of `neutronGyromagneticRatio`. -/
theorem neutronGyromagneticRatio_ne_zero : neutronGyromagneticRatio ≠ 0 :=
  neutronGyromagneticRatio_lt_zero.ne

/-- Pure-Higgs 3D Larmor matrix potential $(x, \xi) \mapsto (\gamma_N / v) H(B(x))$. -/
@[expose]
def larmorPotential (γ_N v : ℝ) (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ :=
  pureHiggsPotential (fun x ↦ (γ_N / v) • hodgeStar3 (B x))

lemma larmorPotential_def (γ_N v : ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    larmorPotential γ_N v B =
      pureHiggsPotential (fun x ↦ (γ_N / v) • hodgeStar3 (B x)) := rfl

@[simp, grind =]
theorem larmorPotential_apply (γ_N v : ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    larmorPotential γ_N v B p = (γ_N / v) • hodgeStar3 (B p.1) := rfl

/-- Incoming 3D Larmor spin transport matrix $\Sigma(x, \xi)$ along $s \mapsto x + s\xi$. -/
@[expose]
def spinTransportMatrix (γ_N v : ℝ) (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x ξ : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  rayFundamentalMatrix (larmorPotential γ_N v B) x ξ

lemma spinTransportMatrix_def (γ_N v : ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    spinTransportMatrix γ_N v B = rayFundamentalMatrix (larmorPotential γ_N v B) := rfl

@[grind =]
theorem spinTransportMatrix_apply (γ_N v : ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x ξ : EuclideanSpace ℝ (Fin 3)) :
    spinTransportMatrix γ_N v B x ξ = rayFundamentalMatrix (larmorPotential γ_N v B) x ξ := rfl

/-- Three-dimensional PNTMF forward map
$\mathcal{S}(B)(x, \xi) = S((\gamma_N / v) H(B))(x, \xi)$. -/
@[expose]
def pntmfForwardMap (γ_N v : ℝ) (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x ξ : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  nonAbelianRadonTransform (larmorPotential γ_N v B) x ξ

lemma pntmfForwardMap_def (γ_N v : ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    pntmfForwardMap γ_N v B = nonAbelianRadonTransform (larmorPotential γ_N v B) := rfl

@[grind =]
theorem pntmfForwardMap_apply (γ_N v : ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x ξ : EuclideanSpace ℝ (Fin 3)) :
    pntmfForwardMap γ_N v B x ξ =
      nonAbelianRadonTransform (larmorPotential γ_N v B) x ξ := rfl

/-- Planar slice Larmor Higgs potential $p \mapsto (\gamma_N / v) H(B(z\eta + \varphi(p)))$ on
`affinePlane η z`. -/
@[expose]
def planarLarmorHiggs (γ_N v : ℝ) (η : EuclideanSpace ℝ (Fin 3)) (hη : ‖η‖ = 1) (z : ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 2) → Matrix (Fin 3) (Fin 3) ℝ :=
  fun p ↦ (γ_N / v) • hodgeStar3 (B (affinePlaneMap η hη z p))

lemma planarLarmorHiggs_def (γ_N v : ℝ) (η : EuclideanSpace ℝ (Fin 3)) (hη : ‖η‖ = 1) (z : ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    planarLarmorHiggs γ_N v η hη z B =
      fun p ↦ (γ_N / v) • hodgeStar3 (B (affinePlaneMap η hη z p)) := rfl

@[simp, grind =]
theorem planarLarmorHiggs_apply (γ_N v : ℝ) (η : EuclideanSpace ℝ (Fin 3)) (hη : ‖η‖ = 1) (z : ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (p : EuclideanSpace ℝ (Fin 2)) :
    planarLarmorHiggs γ_N v η hη z B p =
      (γ_N / v) • hodgeStar3 (B (affinePlaneMap η hη z p)) := rfl

/-- Radon-parameterized PNTMF forward map restricted to `affinePlane η z`:
$\mathcal{S}(B)(z\eta + s\omega, \omega^\perp)$. -/
@[expose]
def pntmfPlanarForward (γ_N v : ℝ) (η : EuclideanSpace ℝ (Fin 3)) (hη : ‖η‖ = 1) (z : ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  pntmfForwardMap γ_N v B (affinePlaneMap η hη z (s • ω.1))
    (planeTangentIsometry η hη (perpUnit2 ω.1))

lemma pntmfPlanarForward_def (γ_N v : ℝ) (η : EuclideanSpace ℝ (Fin 3)) (hη : ‖η‖ = 1) (z : ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ) :
    pntmfPlanarForward γ_N v η hη z B ω s =
      pntmfForwardMap γ_N v B (affinePlaneMap η hη z (s • ω.1))
        (planeTangentIsometry η hη (perpUnit2 ω.1)) := rfl

end Definitions

section PlanarSliceReduction

/-- Exact 3D-to-2D ray propagator reduction along any ray in `affinePlane η z`. -/
theorem rayPropagator_larmorPotential_affinePlaneMap (γ_N v : ℝ)
    (η : EuclideanSpace ℝ (Fin 3)) (hη : ‖η‖ = 1) (z : ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p ξ₂ : EuclideanSpace ℝ (Fin 2)) (t s : ℝ) :
    rayPropagator (larmorPotential γ_N v B) (affinePlaneMap η hη z p)
        (planeTangentIsometry η hη ξ₂) t s =
      rayPropagator (planarConnectionHiggsPotential 0 0 (planarLarmorHiggs γ_N v η hη z B))
        p ξ₂ t s := by
  rw [rayPropagator_def, rayPropagator_def]
  congr 1
  funext u
  rw [planarConnectionHiggsPotential_zero_zero, pureHiggsPotential_apply, larmorPotential_apply,
    planarLarmorHiggs_apply, ← affinePlaneMap_add_smul η hη z p ξ₂ (s + u)]

/-- Exact 3D-to-2D fundamental matrix reduction along any ray in `affinePlane η z`. -/
theorem spinTransportMatrix_affinePlaneMap (γ_N v : ℝ)
    (η : EuclideanSpace ℝ (Fin 3)) (hη : ‖η‖ = 1) (z : ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p ξ₂ : EuclideanSpace ℝ (Fin 2)) :
    spinTransportMatrix γ_N v B (affinePlaneMap η hη z p) (planeTangentIsometry η hη ξ₂) =
      planarRayFundamentalMatrix 0 0 (planarLarmorHiggs γ_N v η hη z B) p ξ₂ := by
  rw [spinTransportMatrix_apply, planarRayFundamentalMatrix_apply, rayFundamentalMatrix_def,
    rayFundamentalMatrix_def]
  congr 1
  funext s₀
  exact rayPropagator_larmorPotential_affinePlaneMap γ_N v η hη z B p ξ₂ 0 s₀

/-- Exact 3D-to-2D forward map reduction along any ray in `affinePlane η z`. -/
theorem pntmfForwardMap_affinePlaneMap (γ_N v : ℝ)
    (η : EuclideanSpace ℝ (Fin 3)) (hη : ‖η‖ = 1) (z : ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p ξ₂ : EuclideanSpace ℝ (Fin 2)) :
    pntmfForwardMap γ_N v B (affinePlaneMap η hη z p) (planeTangentIsometry η hη ξ₂) =
      planarNonAbelianRadonTransform 0 0 (planarLarmorHiggs γ_N v η hη z B) p ξ₂ := by
  rw [pntmfForwardMap_apply, planarNonAbelianRadonTransform_apply, nonAbelianRadonTransform_def,
    nonAbelianRadonTransform_def]
  congr 1
  funext s
  rw [← affinePlaneMap_add_smul η hη z p ξ₂ s]
  simpa only [spinTransportMatrix_apply, planarRayFundamentalMatrix_apply] using
    spinTransportMatrix_affinePlaneMap γ_N v η hη z B (p + s • ξ₂) ξ₂

end PlanarSliceReduction

/-! ### 2. Ray Transport Equations, `SO(3)` Conservation, and Unidirectional Formula -/

section PrivateRayHelpers

private lemma continuous_larmorPotential_of_ray {γ_N v : ℝ}
    {B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x ξ : EuclideanSpace ℝ (Fin 3)}
    (hB : Continuous (fun s : ℝ ↦ B (x + s • ξ))) :
    Continuous (fun s : ℝ ↦ larmorPotential γ_N v B (x + s • ξ, ξ)) :=
  (hodgeStar3CLM.continuous.comp hB).const_smul (γ_N / v)

private lemma larmorPotential_skew (γ_N v : ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x ξ : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    (larmorPotential γ_N v B (x + s • ξ, ξ))ᵀ = -larmorPotential γ_N v B (x + s • ξ, ξ) := by
  simp [larmorPotential_apply, Matrix.transpose_smul, transpose_hodgeStar3, smul_neg]

private lemma larmorPotential_supp_of_ray {γ_N v : ℝ}
    {B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x ξ : EuclideanSpace ℝ (Fin 3)}
    {L : ℝ} (hsupp : ∀ s : ℝ, L ≤ |s| → B (x + s • ξ) = 0) :
    ∀ s : ℝ, L ≤ |s| → larmorPotential γ_N v B (x + s • ξ, ξ) = 0 := fun s hs ↦ by
  simp [larmorPotential_apply, hsupp s hs]

private lemma ray_support_of_hasCompactSupport {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Zero F] {g : E → F} (hg : HasCompactSupport g) (x : E) {ξ : E}
    (hξ : ξ ≠ 0) : ∃ L : ℝ, 0 ≤ L ∧ ∀ s : ℝ, L ≤ |s| → g (x + s • ξ) = 0 := by
  obtain ⟨R₀, hR₀, hsupp⟩ := exists_norm_ge_eq_zero_of_hasCompactSupport hg
  exact ⟨(‖x‖ + R₀) / ‖ξ‖, by positivity,
    ray_potential_eq_zero_of_norm_ge (A := fun p : E × E ↦ g p.1) (x := x) hξ hsupp⟩

private lemma ray_cont_supp_of_continuous_hasCompactSupport
    {B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hB : Continuous B)
    (hB_supp : HasCompactSupport B) (x : EuclideanSpace ℝ (Fin 3))
    {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ‖ξ‖ = 1) :
    Continuous (fun s : ℝ ↦ B (x + s • ξ)) ∧
      ∃ L : ℝ, 0 ≤ L ∧ ∀ s : ℝ, L ≤ |s| → B (x + s • ξ) = 0 := by
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hξ; norm_num at hξ
  exact ⟨hB.comp (continuous_const.add (continuous_id.smul continuous_const)),
    ray_support_of_hasCompactSupport hB_supp x hξ_ne⟩

private lemma hasCompactSupport_of_abs_ge_zero {F : Type*} [Zero F] {g : ℝ → F} {L : ℝ}
    (hg : ∀ s : ℝ, L ≤ |s| → g s = 0) : HasCompactSupport g := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -L) (b := L)) ?_
  intro s hs; rw [Function.mem_support] at hs; by_contra hmem; apply hs; apply hg
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem; rcases hmem with h | h <;>
    [exact (by linarith : L ≤ -s).trans (neg_le_abs s); exact h.le.trans (le_abs_self s)]

private lemma integrable_of_continuous_abs_ge_zero {F : Type*} [NormedAddCommGroup F]
    {g : ℝ → F} (hg_c : Continuous g) {L : ℝ}
    (hg_supp : ∀ s : ℝ, L ≤ |s| → g s = 0) : Integrable g volume :=
  hg_c.integrable_of_hasCompactSupport (hasCompactSupport_of_abs_ge_zero hg_supp)

private lemma matrix_norm_le_one_of_so {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : ‖M‖ ≤ 1 := by
  have horth : Mᵀ * M = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp hM).1
  have h1 : ‖(1 : Matrix (Fin 3) (Fin 3) ℝ)‖ ≤ 1 := by
    rw [show (1 : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal (fun _ ↦ (1 : ℝ)) from
      (Matrix.diagonal_one).symm, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ by simp
  have hsq : ‖M‖ * ‖M‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self M, Matrix.conjTranspose_eq_transpose_of_trivial,
      horth]
    exact h1
  nlinarith [norm_nonneg M]

private noncomputable def evalColCLM (i : Fin 3) :
    Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ({ toFun := fun M ↦ WithLp.toLp 2 (M *ᵥ Pi.single i 1)
     map_add' := fun M N ↦ by ext j; simp
     map_smul' := fun c M ↦ by ext j; simp } :
    Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).toContinuousLinearMap

private noncomputable def transposeCLM :
    Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℝ).toContinuousLinearMap

private noncomputable def toEuclideanVecCLM :
    (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap

end PrivateRayHelpers

section TransportEquations

variable {γ_N v : ℝ} {B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {x ξ : EuclideanSpace ℝ (Fin 3)} {L : ℝ}

@[simp, grind =]
theorem spinTransportMatrix_zero (γ_N v : ℝ) (x ξ : EuclideanSpace ℝ (Fin 3)) :
    spinTransportMatrix γ_N v 0 x ξ = 1 := by
  have hpot0 : larmorPotential γ_N v 0 = 0 := by ext p i j; simp
  rw [spinTransportMatrix_apply, hpot0]
  exact rayFundamentalMatrix_eq_of_tendsto (by
    simp only [rayPropagator_zero]
    exact tendsto_const_nhds)

@[simp, grind =]
theorem pntmfForwardMap_zero (γ_N v : ℝ) (x ξ : EuclideanSpace ℝ (Fin 3)) :
    pntmfForwardMap γ_N v 0 x ξ = 1 := by
  let Z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ := 0
  have hpot0 : larmorPotential γ_N v 0 = Z := by ext p i j; simp [Z]
  rw [pntmfForwardMap_apply, hpot0]
  refine nonAbelianRadonTransform_eq_of_tendsto ?_
  have hrfm : ∀ s : ℝ, rayFundamentalMatrix Z (x + s • ξ) ξ = 1 := fun s ↦
    rayFundamentalMatrix_eq_of_tendsto (by
      simp only [Z, rayPropagator_zero]
      exact tendsto_const_nhds)
  simp_rw [hrfm]
  exact tendsto_const_nhds

/-- Generalized Larmor matrix transport equation along a ray $s \mapsto x + s\xi$ under
continuous compact ray support. -/
theorem hasDerivAt_spinTransportMatrix_shift (hB : Continuous (fun s : ℝ ↦ B (x + s • ξ)))
    (hsupp : ∀ s : ℝ, L ≤ |s| → B (x + s • ξ) = 0) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ spinTransportMatrix γ_N v B (x + t • ξ) ξ)
      (((γ_N / v) • hodgeStar3 (B (x + s • ξ))) *
        spinTransportMatrix γ_N v B (x + s • ξ) ξ) s := by
  simpa only [spinTransportMatrix_apply, larmorPotential_apply] using
    hasDerivAt_rayFundamentalMatrix_shift_of_ray_support
      (continuous_larmorPotential_of_ray hB) (larmorPotential_supp_of_ray hsupp) s

/-- Incoming asymptotic boundary limit $\lim_{s \to -\infty} \Sigma(x + s\xi, \xi) = I_3$. -/
theorem tendsto_spinTransportMatrix_atBot (hB : Continuous (fun s : ℝ ↦ B (x + s • ξ)))
    (hsupp : ∀ s : ℝ, L ≤ |s| → B (x + s • ξ) = 0) :
    Filter.Tendsto (fun s : ℝ ↦ spinTransportMatrix γ_N v B (x + s • ξ) ξ)
      Filter.atBot (nhds 1) := by
  simpa only [spinTransportMatrix_apply] using
    tendsto_rayFundamentalMatrix_atBot_of_ray_support
      (continuous_larmorPotential_of_ray (γ_N := γ_N) (v := v) hB)
      (larmorPotential_supp_of_ray hsupp)

/-- Outgoing asymptotic limit
$\lim_{s \to +\infty} \Sigma(x + s\xi, \xi) = \mathcal{S}(B)(x, \xi)$. -/
theorem tendsto_spinTransportMatrix_atTop (hB : Continuous (fun s : ℝ ↦ B (x + s • ξ)))
    (hsupp : ∀ s : ℝ, L ≤ |s| → B (x + s • ξ) = 0) :
    Filter.Tendsto (fun s : ℝ ↦ spinTransportMatrix γ_N v B (x + s • ξ) ξ)
      Filter.atTop (nhds (pntmfForwardMap γ_N v B x ξ)) := by
  rw [pntmfForwardMap_apply]
  simpa only [spinTransportMatrix_apply] using
    tendsto_rayFundamentalMatrix_atTop_of_hasNonAbelianRadonTransform
      (hasNonAbelianRadonTransform_of_ray_support
        (continuous_larmorPotential_of_ray (γ_N := γ_N) (v := v) hB)
        (larmorPotential_supp_of_ray hsupp))

/-- Each column $\sigma_i(s) = \Sigma(x + s\xi, \xi) e_i$ solves the vector Larmor precession ODE
$\frac{d}{ds} \sigma_i(s) = \frac{\gamma_N}{v} (\sigma_i(s) \times B(x + s\xi))$. -/
theorem hasDerivAt_spinTransportMatrix_col (hB : Continuous (fun s : ℝ ↦ B (x + s • ξ)))
    (hsupp : ∀ s : ℝ, L ≤ |s| → B (x + s • ξ) = 0) (i : Fin 3) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ WithLp.toLp 2 (spinTransportMatrix γ_N v B (x + t • ξ) ξ *ᵥ
        Pi.single i 1))
      ((γ_N / v) • cross3
        (WithLp.toLp 2 (spinTransportMatrix γ_N v B (x + s • ξ) ξ *ᵥ Pi.single i 1))
        (B (x + s • ξ))) s := by
  have hd := (evalColCLM i).hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_spinTransportMatrix_shift (γ_N := γ_N) (v := v) hB hsupp s)
  refine hd.congr_deriv ?_
  change WithLp.toLp 2 (((γ_N / v) • hodgeStar3 (B (x + s • ξ)) *
      spinTransportMatrix γ_N v B (x + s • ξ) ξ) *ᵥ Pi.single i 1) = _
  rw [Matrix.smul_mul, Matrix.smul_mulVec, WithLp.toLp_smul, ← Matrix.mulVec_mulVec]
  congr 1
  exact toLp_hodgeStar3_mulVec (B (x + s • ξ))
    (WithLp.toLp 2 (spinTransportMatrix γ_N v B (x + s • ξ) ξ *ᵥ Pi.single i 1))

/-- Incoming column spin boundary condition $\lim_{s \to -\infty} \sigma_i(s) = e_i$. -/
theorem tendsto_spinTransportMatrix_col_atBot (hB : Continuous (fun s : ℝ ↦ B (x + s • ξ)))
    (hsupp : ∀ s : ℝ, L ≤ |s| → B (x + s • ξ) = 0) (i : Fin 3) :
    Filter.Tendsto (fun s : ℝ ↦ WithLp.toLp 2 (spinTransportMatrix γ_N v B (x + s • ξ) ξ *ᵥ
        Pi.single i 1))
      Filter.atBot (nhds (EuclideanSpace.single i 1)) := by
  have h1 : evalColCLM i 1 = EuclideanSpace.single i 1 := by
    ext j; simp [evalColCLM, EuclideanSpace.single, PiLp.single_apply, Matrix.one_apply, eq_comm]
  rw [← h1]
  exact ((evalColCLM i).continuous.tendsto 1).comp
    (tendsto_spinTransportMatrix_atBot (γ_N := γ_N) (v := v) hB hsupp)

/-- Orthogonality conservation along any ray: $\frac{d}{ds} (\Sigma(x + s\xi, \xi)^T
\Sigma(x + s\xi, \xi)) = 0$. -/
theorem hasDerivAt_spinTransportMatrix_transpose_mul_self
    (hB : Continuous (fun s : ℝ ↦ B (x + s • ξ)))
    (hsupp : ∀ s : ℝ, L ≤ |s| → B (x + s • ξ) = 0) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (spinTransportMatrix γ_N v B (x + t • ξ) ξ)ᵀ *
      spinTransportMatrix γ_N v B (x + t • ξ) ξ) 0 s := by
  have hfun : (fun t : ℝ ↦ (spinTransportMatrix γ_N v B (x + t • ξ) ξ)ᵀ *
        spinTransportMatrix γ_N v B (x + t • ξ) ξ) =
      fun t : ℝ ↦ (rayPropagator (larmorPotential γ_N v B) x ξ t (-L))ᵀ *
        rayPropagator (larmorPotential γ_N v B) x ξ t (-L) := by
    ext t; simp only [spinTransportMatrix_apply,
      rayFundamentalMatrix_shift_eq_rayPropagator
        (continuous_larmorPotential_of_ray (γ_N := γ_N) (v := v) hB)
        (larmorPotential_supp_of_ray hsupp) t]
  rw [hfun]
  exact hasDerivAt_rayPropagator_transpose_mul_self
    (continuous_larmorPotential_of_ray hB) (larmorPotential_skew γ_N v B x ξ) s (-L)

/-- Special orthogonal conservation for the incoming spin transport matrix:
$\Sigma(x, \xi) \in \mathrm{SO}(3)$. -/
theorem spinTransportMatrix_mem_specialOrthogonalGroup
    (hB : Continuous (fun s : ℝ ↦ B (x + s • ξ)))
    (hsupp : ∀ s : ℝ, L ≤ |s| → B (x + s • ξ) = 0) :
    spinTransportMatrix γ_N v B x ξ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hhas : HasRayFundamentalMatrix (larmorPotential γ_N v B) x ξ := by
    simpa only [zero_smul, add_zero] using hasRayFundamentalMatrix_shift_of_ray_support
      (continuous_larmorPotential_of_ray (γ_N := γ_N) (v := v) hB)
      (larmorPotential_supp_of_ray hsupp) 0
  rw [spinTransportMatrix_apply]
  exact (rayFundamentalMatrix_mem_specialOrthogonalGroup
    (continuous_larmorPotential_of_ray hB) (larmorPotential_skew γ_N v B x ξ) hhas).1

/-- Special orthogonal conservation for the PNTMF forward map:
$\mathcal{S}(B)(x, \xi) \in \mathrm{SO}(3)$. -/
theorem pntmfForwardMap_mem_specialOrthogonalGroup
    (hB : Continuous (fun s : ℝ ↦ B (x + s • ξ)))
    (hsupp : ∀ s : ℝ, L ≤ |s| → B (x + s • ξ) = 0) :
    pntmfForwardMap γ_N v B x ξ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [pntmfForwardMap_apply]
  exact (nonAbelianRadonTransform_mem_specialOrthogonalGroup
    (continuous_larmorPotential_of_ray hB) (larmorPotential_skew γ_N v B x ξ)
    (hasNonAbelianRadonTransform_of_ray_support
      (continuous_larmorPotential_of_ray hB) (larmorPotential_supp_of_ray hsupp))).1

/-- Ray-shift invariance $\mathcal{S}(B)(x + t\xi, \xi) = \mathcal{S}(B)(x, \xi)$. -/
theorem pntmfForwardMap_add_smul (hB : Continuous (fun s : ℝ ↦ B (x + s • ξ)))
    (hsupp : ∀ s : ℝ, L ≤ |s| → B (x + s • ξ) = 0) (t : ℝ) :
    pntmfForwardMap γ_N v B (x + t • ξ) ξ = pntmfForwardMap γ_N v B x ξ := by
  rw [pntmfForwardMap_apply, pntmfForwardMap_apply]
  exact nonAbelianRadonTransform_shift
    (hasNonAbelianRadonTransform_of_ray_support
      (continuous_larmorPotential_of_ray hB) (larmorPotential_supp_of_ray hsupp)) t

/-- Global `Continuous` + `HasCompactSupport` version of `hasDerivAt_spinTransportMatrix_shift`
for unit directions $\|\xi\| = 1$. -/
theorem hasDerivAt_spinTransportMatrix_shift_of_hasCompactSupport
    (hB : Continuous B) (hB_supp : HasCompactSupport B) (hξ : ‖ξ‖ = 1) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ spinTransportMatrix γ_N v B (x + t • ξ) ξ)
      (((γ_N / v) • hodgeStar3 (B (x + s • ξ))) *
        spinTransportMatrix γ_N v B (x + s • ξ) ξ) s := by
  obtain ⟨hc, _, _, hray⟩ := ray_cont_supp_of_continuous_hasCompactSupport hB hB_supp x hξ
  exact hasDerivAt_spinTransportMatrix_shift hc hray s

/-- Global `Continuous` + `HasCompactSupport` version of
`spinTransportMatrix_mem_specialOrthogonalGroup` for unit directions $\|\xi\| = 1$. -/
theorem spinTransportMatrix_mem_specialOrthogonalGroup_of_hasCompactSupport
    (hB : Continuous B) (hB_supp : HasCompactSupport B) (hξ : ‖ξ‖ = 1) :
    spinTransportMatrix γ_N v B x ξ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  obtain ⟨hc, _, _, hray⟩ := ray_cont_supp_of_continuous_hasCompactSupport hB hB_supp x hξ
  exact spinTransportMatrix_mem_specialOrthogonalGroup hc hray

/-- Global `Continuous` + `HasCompactSupport` version of
`pntmfForwardMap_mem_specialOrthogonalGroup` for unit directions $\|\xi\| = 1$. -/
theorem pntmfForwardMap_mem_specialOrthogonalGroup_of_hasCompactSupport
    (hB : Continuous B) (hB_supp : HasCompactSupport B) (hξ : ‖ξ‖ = 1) :
    pntmfForwardMap γ_N v B x ξ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  obtain ⟨hc, _, _, hray⟩ := ray_cont_supp_of_continuous_hasCompactSupport hB hB_supp x hξ
  exact pntmfForwardMap_mem_specialOrthogonalGroup hc hray

/-- Global `Continuous` + `HasCompactSupport` version of `pntmfForwardMap_add_smul` for unit
directions $\|\xi\| = 1$. -/
theorem pntmfForwardMap_add_smul_of_hasCompactSupport
    (hB : Continuous B) (hB_supp : HasCompactSupport B) (hξ : ‖ξ‖ = 1) (t : ℝ) :
    pntmfForwardMap γ_N v B (x + t • ξ) ξ = pntmfForwardMap γ_N v B x ξ := by
  obtain ⟨hc, _, _, hray⟩ := ray_cont_supp_of_continuous_hasCompactSupport hB hB_supp x hξ
  exact pntmfForwardMap_add_smul hc hray t

/-- Unidirectional closed-form PNTMF forward formula: when $B(y) = \varphi(y) k$ with
$\|k\| = 1$, $\varphi$ continuous and compactly supported, and $\|\xi\| = 1$,
$\mathcal{S}(B)(x, \xi) = R(k, (\gamma_N / v) \int_{\mathbb{R}} \varphi(x + s\xi)\,ds)$. -/
theorem pntmfForwardMap_eq_rodriguesRotation {k : EuclideanSpace ℝ (Fin 3)} (hk : ‖k‖ = 1)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hφ : Continuous φ) (hφ_supp : HasCompactSupport φ)
    (hξ : ‖ξ‖ = 1) :
    pntmfForwardMap γ_N v (fun y ↦ φ y • k) x ξ =
      rodriguesRotation k ((γ_N / v) * ∫ s : ℝ, φ (x + s • ξ)) := by
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hξ; norm_num at hξ
  obtain ⟨L, hL, hray⟩ := ray_support_of_hasCompactSupport hφ_supp x hξ_ne
  have hφ_ray : Continuous (fun s : ℝ ↦ φ (x + s • ξ)) :=
    hφ.comp (continuous_const.add (continuous_id.smul continuous_const))
  rw [pntmfForwardMap_apply,
    nonAbelianRadonTransform_eq_exp_of_smul
      (φ := fun s : ℝ ↦ (γ_N / v) * φ (x + s • ξ)) (continuous_const.mul hφ_ray) hL
      (fun s hs ↦ by rw [hray s hs, mul_zero])
      (fun s ↦ by
        change (γ_N / v) • hodgeStar3 (φ (x + s • ξ) • k) =
          ((γ_N / v) * φ (x + s • ξ)) • hodgeStar3 k
        rw [hodgeStar3_smul, smul_smul]),
    integral_const_mul, exp_smul_hodgeStar3_eq_rodriguesRotation hk]

end TransportEquations

/-! ### 3. Shared Two-Bump Field & Non-Commuting Matrix-Exponential Counterexample -/

section TwoBumpCounterexamples

private noncomputable def unitBumpRaw (c : ℝ) : ContDiffBump c :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private lemma integral_unitBumpRaw_pos (c : ℝ) : 0 < ∫ s : ℝ, (unitBumpRaw c s : ℝ) := by
  have hb_int : Integrable (fun s : ℝ ↦ (unitBumpRaw c s : ℝ)) volume :=
    (unitBumpRaw c).continuous.integrable_of_hasCompactSupport (unitBumpRaw c).hasCompactSupport
  let ind : ℝ → ℝ := Set.indicator (Set.Icc (c - 1 / 4) (c + 1 / 4)) (fun _ ↦ (1 : ℝ))
  have hind_int : Integrable ind volume := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
  have hrIn : (unitBumpRaw c).rIn = 1 / 4 := rfl
  have hle : ∀ s : ℝ, ind s ≤ unitBumpRaw c s := fun s ↦ by
    dsimp only [ind]; by_cases hs : s ∈ Set.Icc (c - 1 / 4) (c + 1 / 4)
    · rw [Set.indicator_of_mem hs, (unitBumpRaw c).one_of_mem_closedBall]
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le, hrIn]
      constructor <;> linarith [hs.1, hs.2]
    · rw [Set.indicator_of_notMem hs]; exact (unitBumpRaw c).nonneg
  have hind_val : ∫ s : ℝ, ind s = 1 / 2 := by
    dsimp only [ind]
    rw [integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le (by linarith)]
    norm_num
  linarith [integral_mono hind_int hb_int hle]

private noncomputable def unitBump (c : ℝ) : ℝ → ℝ :=
  fun t ↦ (1 / ∫ s : ℝ, (unitBumpRaw c s : ℝ)) * unitBumpRaw c t

private lemma contDiff_unitBump (c : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (unitBump c) :=
  contDiff_const.mul ((unitBumpRaw c).contDiff (n := (⊤ : ℕ∞)))

private lemma unitBump_eq_zero_of_le_dist (c t : ℝ) (ht : 1 / 2 ≤ |t - c|) :
    unitBump c t = 0 := by
  change (1 / ∫ s : ℝ, (unitBumpRaw c s : ℝ)) * unitBumpRaw c t = 0
  have hrOut : (unitBumpRaw c).rOut = 1 / 2 := rfl
  rw [(unitBumpRaw c).zero_of_le_dist (by rw [Real.dist_eq, hrOut]; exact ht), mul_zero]

private lemma unitBump_pos_at_center (c : ℝ) : 0 < unitBump c c := by
  have hrIn : (unitBumpRaw c).rIn = 1 / 4 := rfl
  have hbc : (unitBumpRaw c c : ℝ) = 1 :=
    (unitBumpRaw c).one_of_mem_closedBall (Metric.mem_closedBall_self (by rw [hrIn]; norm_num))
  change 0 < (1 / ∫ s : ℝ, (unitBumpRaw c s : ℝ)) * unitBumpRaw c c
  rw [hbc, mul_one]; exact one_div_pos.mpr (integral_unitBumpRaw_pos c)

private lemma integral_unitBump (c : ℝ) : ∫ t : ℝ, unitBump c t = 1 := by
  change ∫ t : ℝ, (1 / ∫ s : ℝ, (unitBumpRaw c s : ℝ)) * unitBumpRaw c t = 1
  rw [integral_const_mul, one_div_mul_cancel (integral_unitBumpRaw_pos c).ne']

private noncomputable def bumpCutoff3D : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) :=
  ⟨3, 4, by norm_num, by norm_num⟩

private noncomputable def twoBumpField (c₁ c₂ a₁ a₂ : ℝ) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  fun y ↦ bumpCutoff3D y •
    ((a₁ * unitBump c₁ (y 2)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (a₂ * unitBump c₂ (y 2)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))

private lemma contDiff_twoBumpField (c₁ c₂ a₁ a₂ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (twoBumpField c₁ c₂ a₁ a₂) := by
  have hcoord2 : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).contDiff
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin 3) ↦
      (a₁ * unitBump c₁ (y 2)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) :=
    (contDiff_const.mul ((contDiff_unitBump c₁).comp hcoord2) :
      ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin 3) ↦ a₁ * unitBump c₁ (y 2))).smul
      contDiff_const
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin 3) ↦
      (a₂ * unitBump c₂ (y 2)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) :=
    (contDiff_const.mul ((contDiff_unitBump c₂).comp hcoord2) :
      ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin 3) ↦ a₂ * unitBump c₂ (y 2))).smul
      contDiff_const
  exact (bumpCutoff3D.contDiff (n := (⊤ : ℕ∞))).smul (h1.add h2)

private lemma hasCompactSupport_twoBumpField (c₁ c₂ a₁ a₂ : ℝ) :
    HasCompactSupport (twoBumpField c₁ c₂ a₁ a₂) :=
  bumpCutoff3D.hasCompactSupport.smul_right

private lemma twoBumpField_ray_eq {c₁ c₂ a₁ a₂ : ℝ} (hc₁ : |c₁| ≤ 2) (hc₂ : |c₂| ≤ 2)
    (s : ℝ) :
    twoBumpField c₁ c₂ a₁ a₂ ((0 : EuclideanSpace ℝ (Fin 3)) + s • EuclideanSpace.single 2 1) =
      (a₁ * unitBump c₁ s) • EuclideanSpace.single 0 1 +
        (a₂ * unitBump c₂ s) • EuclideanSpace.single 1 1 := by
  have hξ : ‖(EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  have hs2 : ((0 : EuclideanSpace ℝ (Fin 3)) + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 =
      s := by simp
  by_cases hs3 : |s| ≤ 3
  · have hnorm : dist ((0 : EuclideanSpace ℝ (Fin 3)) + s • EuclideanSpace.single 2 1) 0 ≤
        bumpCutoff3D.rIn := by
      rw [dist_zero_right, zero_add, norm_smul, Real.norm_eq_abs, hξ, mul_one]
      exact hs3
    rw [twoBumpField, bumpCutoff3D.one_of_mem_closedBall hnorm, hs2, one_smul]
  · have hs_gt : 3 < |s| := lt_of_not_ge hs3
    have h1 : unitBump c₁ s = 0 := unitBump_eq_zero_of_le_dist c₁ s
      (by linarith [abs_sub_abs_le_abs_sub s c₁])
    have h2 : unitBump c₂ s = 0 := unitBump_eq_zero_of_le_dist c₂ s
      (by linarith [abs_sub_abs_le_abs_sub s c₂])
    simp [twoBumpField, h1, h2]

private lemma twoBumpField_ray_supp {c₁ c₂ a₁ a₂ : ℝ} (hc₁ : |c₁| ≤ 2) (hc₂ : |c₂| ≤ 2)
    (s : ℝ) (hs : 3 ≤ |s|) :
    twoBumpField c₁ c₂ a₁ a₂ ((0 : EuclideanSpace ℝ (Fin 3)) + s • EuclideanSpace.single 2 1) =
      0 := by
  rw [twoBumpField_ray_eq hc₁ hc₂ s,
    unitBump_eq_zero_of_le_dist c₁ s (by linarith [abs_sub_abs_le_abs_sub s c₁]),
    unitBump_eq_zero_of_le_dist c₂ s (by linarith [abs_sub_abs_le_abs_sub s c₂])]
  simp

private lemma rayPropagator_twoBumpField_e0 {c₁ c₂ a₁ a₂ t₀ t₁ : ℝ}
    (hc₁ : |c₁| ≤ 2) (hc₂ : |c₂| ≤ 2) (ht : t₀ ≤ t₁)
    (h1 : t₀ + 1 / 2 ≤ c₁ ∧ c₁ + 1 / 2 ≤ t₁)
    (h2 : ∀ τ ∈ Set.Icc t₀ t₁, 1 / 2 ≤ |τ - c₂|) :
    rayPropagator (larmorPotential 1 1 (twoBumpField c₁ c₂ a₁ a₂)) 0
        (EuclideanSpace.single 2 1) t₁ t₀ =
      rodriguesRotation (EuclideanSpace.single 0 1) a₁ := by
  have hB_c : Continuous (fun s : ℝ ↦
      twoBumpField c₁ c₂ a₁ a₂ (0 + s • EuclideanSpace.single 2 1)) :=
    (contDiff_twoBumpField c₁ c₂ a₁ a₂).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hA_c := continuous_larmorPotential_of_ray (γ_N := (1 : ℝ)) (v := 1) hB_c
  have hmod : ∀ τ ∈ Set.uIcc t₀ t₁,
      larmorPotential 1 1 (twoBumpField c₁ c₂ a₁ a₂)
        (0 + τ • EuclideanSpace.single 2 1, EuclideanSpace.single 2 1) =
      (a₁ * unitBump c₁ τ) • hodgeStar3 (EuclideanSpace.single 0 1) := fun τ hτ ↦ by
    rw [Set.uIcc_of_le ht] at hτ
    rw [larmorPotential_apply, twoBumpField_ray_eq hc₁ hc₂ τ,
      unitBump_eq_zero_of_le_dist c₂ τ (h2 τ hτ)]
    simp
  have hint : ∫ τ in t₀..t₁, a₁ * unitBump c₁ τ = a₁ := by
    rw [intervalIntegral.integral_of_le ht]
    have hset : ∫ τ in Set.Ioc t₀ t₁, a₁ * unitBump c₁ τ = ∫ τ : ℝ, a₁ * unitBump c₁ τ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun τ hτ ↦ by
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hτ
        rcases hτ with h | h
        · rw [unitBump_eq_zero_of_le_dist c₁ τ
            ((by linarith [h1.1] : 1 / 2 ≤ -(τ - c₁)).trans (neg_le_abs _)), mul_zero]
        · rw [unitBump_eq_zero_of_le_dist c₁ τ
            ((by linarith [h1.2] : 1 / 2 ≤ τ - c₁).trans (le_abs_self _)), mul_zero]
    rw [hset, integral_const_mul, integral_unitBump, mul_one]
  have he₀ : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  rw [rayPropagator_eq_exp_of_smul_on_uIcc hA_c
      (continuous_const.mul (contDiff_unitBump c₁).continuous) hmod]
  change NormedSpace.exp ((∫ τ in t₀..t₁, a₁ * unitBump c₁ τ) •
    hodgeStar3 (EuclideanSpace.single 0 1)) = _
  rw [hint, exp_smul_hodgeStar3_eq_rodriguesRotation he₀]

/-- **Non-commuting matrix-exponential counterexample (Section 3, line 269).** There exist a
$C^\infty$ compactly supported magnetic field $B$, a unit ray $(x, \xi)$, and physical parameters
$\gamma_N \ne 0$, $v > 0$ for which $\mathcal{S}(B)(x, \xi) \ne \exp\!\left(\int_{\mathbb{R}}
(\gamma_N / v) H(B(x + s\xi))\,ds\right)$. -/
theorem exists_pntmfForwardMap_ne_exp_integral :
    ∃ (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (x ξ : EuclideanSpace ℝ (Fin 3)) (γ_N v : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) B ∧ HasCompactSupport B ∧ ‖ξ‖ = 1 ∧ γ_N ≠ 0 ∧ 0 < v ∧
      pntmfForwardMap γ_N v B x ξ ≠
        NormedSpace.exp (∫ s : ℝ, (γ_N / v) • hodgeStar3 (B (x + s • ξ))) := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let ξ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have hξ : ‖ξ‖ = 1 := by simp [ξ]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  let B := twoBumpField (-1) 1 (Real.pi / 2) (Real.pi / 2)
  have hB_smooth := contDiff_twoBumpField (-1) 1 (Real.pi / 2) (Real.pi / 2)
  have hB_supp := hasCompactSupport_twoBumpField (-1) 1 (Real.pi / 2) (Real.pi / 2)
  have hc1 : |(-1 : ℝ)| ≤ 2 := by norm_num
  have hc2 : |(1 : ℝ)| ≤ 2 := by norm_num
  have hB_ray : ∀ s : ℝ, B (0 + s • ξ) =
      (Real.pi / 2 * unitBump (-1) s) • e₀ + (Real.pi / 2 * unitBump 1 s) • e₁ :=
    twoBumpField_ray_eq hc1 hc2
  have hB_ray_supp : ∀ s : ℝ, 3 ≤ |s| → B (0 + s • ξ) = 0 :=
    twoBumpField_ray_supp hc1 hc2
  have hB_ray_cont : Continuous (fun s : ℝ ↦ B (0 + s • ξ)) :=
    hB_smooth.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hA_c := continuous_larmorPotential_of_ray (γ_N := (1 : ℝ)) (v := 1) hB_ray_cont
  have hA_s := larmorPotential_supp_of_ray (γ_N := (1 : ℝ)) (v := 1) hB_ray_supp
  have hS_eq : pntmfForwardMap 1 1 B 0 ξ =
      rayPropagator (larmorPotential 1 1 B) 0 ξ 3 0 *
        rayPropagator (larmorPotential 1 1 B) 0 ξ 0 (-3) := by
    rw [pntmfForwardMap_apply, nonAbelianRadonTransform_eq_rayPropagator hA_c hA_s,
      ← rayPropagator_mul hA_c 3 0 (-3)]
  have hP1 : rayPropagator (larmorPotential 1 1 B) 0 ξ 0 (-3) =
      rodriguesRotation e₀ (Real.pi / 2) :=
    rayPropagator_twoBumpField_e0 hc1 hc2 (by norm_num) ⟨by norm_num, by norm_num⟩ fun τ hτ ↦
      (by linarith [hτ.2] : (1 / 2 : ℝ) ≤ -(τ - 1)).trans (neg_le_abs _)
  have hP2 : rayPropagator (larmorPotential 1 1 B) 0 ξ 3 0 =
      rodriguesRotation e₁ (Real.pi / 2) := by
    have hmod : ∀ τ ∈ Set.uIcc (0 : ℝ) 3,
        larmorPotential 1 1 B (0 + τ • ξ, ξ) =
          (Real.pi / 2 * unitBump 1 τ) • hodgeStar3 e₁ := fun τ hτ ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hτ
      have h1 : unitBump (-1) τ = 0 := unitBump_eq_zero_of_le_dist (-1) τ
        ((by linarith [hτ.1] : (1 / 2 : ℝ) ≤ τ - (-1)).trans (le_abs_self _))
      change (1 / 1 : ℝ) • hodgeStar3 (B (0 + τ • ξ)) = _
      rw [hB_ray τ, h1]
      simp [e₁]
    have hint : ∫ τ in (0 : ℝ)..3, (Real.pi / 2) * unitBump 1 τ = Real.pi / 2 := by
      rw [intervalIntegral.integral_of_le (by norm_num)]
      have hset : ∫ τ in Set.Ioc (0 : ℝ) 3, (Real.pi / 2) * unitBump 1 τ =
          ∫ τ : ℝ, (Real.pi / 2) * unitBump 1 τ :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun τ hτ ↦ by
          rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hτ
          rcases hτ with h | h
          · rw [unitBump_eq_zero_of_le_dist 1 τ
              ((by linarith : (1 / 2 : ℝ) ≤ -(τ - 1)).trans (neg_le_abs _)), mul_zero]
          · rw [unitBump_eq_zero_of_le_dist 1 τ
              ((by linarith : (1 / 2 : ℝ) ≤ τ - 1).trans (le_abs_self _)), mul_zero]
      rw [hset, integral_const_mul, integral_unitBump, mul_one]
    have hmul_cont : Continuous (fun τ : ℝ ↦ (Real.pi / 2) * unitBump 1 τ) :=
      continuous_const.mul (contDiff_unitBump 1).continuous
    rw [rayPropagator_eq_exp_of_smul_on_uIcc hA_c hmul_cont hmod]
    change NormedSpace.exp ((∫ τ in (0 : ℝ)..3, (Real.pi / 2) * unitBump 1 τ) •
      hodgeStar3 e₁) = _
    rw [hint, exp_smul_hodgeStar3_eq_rodriguesRotation he₁]
  have hInt : ∫ s : ℝ, (1 / 1 : ℝ) • hodgeStar3 (B (0 + s • ξ)) =
      hodgeStar3 ((Real.pi / 2) • e₀ + (Real.pi / 2) • e₁) := by
    have hcomm := hodgeStar3CLM.integral_comp_comm
      (integrable_of_continuous_abs_ge_zero hB_ray_cont hB_ray_supp)
    have hI1 : Integrable (fun s ↦ (Real.pi / 2) * unitBump (-1) s) volume :=
      integrable_of_continuous_abs_ge_zero
        (continuous_const.mul (contDiff_unitBump (-1)).continuous)
        (L := 3) fun s hs ↦ by
          have hs' : 1 / 2 ≤ |s - (-1)| := by
            linarith [abs_sub_abs_le_abs_sub s (-1), show |(-1 : ℝ)| = 1 by norm_num]
          rw [unitBump_eq_zero_of_le_dist (-1) s hs', mul_zero]
    have hI2 : Integrable (fun s ↦ (Real.pi / 2) * unitBump 1 s) volume :=
      integrable_of_continuous_abs_ge_zero
        (continuous_const.mul (contDiff_unitBump 1).continuous)
        (L := 3) fun s hs ↦ by
          have hs' : 1 / 2 ≤ |s - 1| := by
            linarith [abs_sub_abs_le_abs_sub s 1, show |(1 : ℝ)| = 1 by norm_num]
          rw [unitBump_eq_zero_of_le_dist 1 s hs', mul_zero]
    have hsum : ∫ s : ℝ, B (0 + s • ξ) = (Real.pi / 2) • e₀ + (Real.pi / 2) • e₁ := by
      have hB_ray' : (fun s : ℝ ↦ B (0 + s • ξ)) = fun s : ℝ ↦
          ((Real.pi / 2) * unitBump (-1) s) • e₀ + ((Real.pi / 2) * unitBump 1 s) • e₁ :=
        funext fun s ↦ hB_ray s
      rw [hB_ray', integral_add (hI1.smul_const e₀) (hI2.smul_const e₁),
        _root_.integral_smul_const, _root_.integral_smul_const, integral_const_mul,
        integral_const_mul, integral_unitBump, integral_unitBump, mul_one]
    simp_rw [one_div, inv_one, one_smul]
    rw [← hsum]
    simpa only [hodgeStar3CLM_apply] using hcomm
  refine ⟨B, 0, ξ, 1, 1, hB_smooth, hB_supp, hξ, one_ne_zero, zero_lt_one, ?_⟩
  rw [hS_eq, hP1, hP2, hInt]
  intro heq
  let w : EuclideanSpace ℝ (Fin 3) := (Real.pi / 2) • e₀ + (Real.pi / 2) • e₁
  have hfix_exp : NormedSpace.exp (hodgeStar3 w) *ᵥ w.ofLp = w.ofLp := by
    by_cases hw : w = 0
    · simp [hw]
    · have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
      have hku : ‖‖w‖⁻¹ • w‖ = 1 := by
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ hwn]
      rw [show hodgeStar3 w = ‖w‖ • hodgeStar3 (‖w‖⁻¹ • w) by
          rw [hodgeStar3_smul, smul_smul, mul_inv_cancel₀ hwn, one_smul],
        exp_smul_hodgeStar3_eq_rodriguesRotation hku]
      have hmul := congrArg (fun v : Fin 3 → ℝ ↦ ‖w‖ • v)
        (rodriguesRotation_mulVec_self (‖w‖⁻¹ • w) ‖w‖)
      simpa only [← Matrix.mulVec_smul, WithLp.ofLp_smul, smul_smul, mul_inv_cancel₀ hwn,
        one_smul] using hmul
  have hv := congrFun (congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M *ᵥ w.ofLp) heq) 2
  rw [hfix_exp] at hv
  have hLHS : ((rodriguesRotation e₁ (Real.pi / 2) *
      rodriguesRotation e₀ (Real.pi / 2)) *ᵥ w.ofLp) 2 = Real.pi / 2 := by
    have hw_vec : w.ofLp = ![Real.pi / 2, Real.pi / 2, 0] := by
      ext i; fin_cases i <;> simp [w, e₀, e₁, EuclideanSpace.single]
    have hR0 : rodriguesRotation e₀ (Real.pi / 2) *ᵥ ![Real.pi / 2, Real.pi / 2, 0] =
        ![Real.pi / 2, 0, -(Real.pi / 2)] := by
      rw [rodriguesRotation_def]
      simp only [Real.sin_pi_div_two, Real.cos_pi_div_two, one_smul, sub_zero,
        Matrix.add_mulVec, Matrix.one_mulVec, pow_two, ← Matrix.mulVec_mulVec,
        hodgeStar3_mulVec]
      ext i; fin_cases i <;> simp [e₀, EuclideanSpace.single, cross_apply]
    have hR1 : rodriguesRotation e₁ (Real.pi / 2) *ᵥ ![Real.pi / 2, 0, -(Real.pi / 2)] =
        ![Real.pi / 2, 0, Real.pi / 2] := by
      rw [rodriguesRotation_def]
      simp only [Real.sin_pi_div_two, Real.cos_pi_div_two, one_smul, sub_zero,
        Matrix.add_mulVec, Matrix.one_mulVec, pow_two, ← Matrix.mulVec_mulVec,
        hodgeStar3_mulVec]
      ext i; fin_cases i <;> simp [e₁, EuclideanSpace.single, cross_apply]; ring
    rw [← Matrix.mulVec_mulVec, hw_vec, hR0, hR1]
    simp
  have hRHS : w.ofLp 2 = 0 := by simp [w, e₀, e₁, EuclideanSpace.single]
  rw [hLHS, hRHS] at hv
  linarith [Real.pi_pos]

end TwoBumpCounterexamples

/-! ### 4. Transpose ODE Repair, Errata Disproof, and Linearization -/

section Linearization

variable {γ_N v : ℝ} {B δB : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {x ξ : EuclideanSpace ℝ (Fin 3)} {L : ℝ}

/-- Repaired transpose transport ODE along a ray (Section 6, line 362 erratum):
$\frac{d}{ds}\Sigma(x + s\xi, \xi)^T =
-\frac{\gamma_N}{v} \Sigma(x + s\xi, \xi)^T H(B(x + s\xi))$. -/
theorem hasDerivAt_spinTransportMatrix_transpose (hB : Continuous (fun s : ℝ ↦ B (x + s • ξ)))
    (hsupp : ∀ s : ℝ, L ≤ |s| → B (x + s • ξ) = 0) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (spinTransportMatrix γ_N v B (x + t • ξ) ξ)ᵀ)
      (-((γ_N / v) • ((spinTransportMatrix γ_N v B (x + s • ξ) ξ)ᵀ *
        hodgeStar3 (B (x + s • ξ))))) s := by
  have hd := hasDerivAt_rayFundamentalMatrix_transpose_of_ray_support
    (continuous_larmorPotential_of_ray (γ_N := γ_N) (v := v) hB)
    (larmorPotential_skew γ_N v B x ξ) (larmorPotential_supp_of_ray hsupp) s
  refine hd.congr_deriv ?_
  simp [spinTransportMatrix_apply, larmorPotential_apply, smul_neg]

/-- **Errata disproof of literal `neutronSpin.tex` line 362.** There exist $\gamma_N \ne 0$,
$v > 0$, a smooth compactly supported magnetic field $B$, a unit ray $(x, \xi)$, and
$s \in \mathbb{R}$ where the literal formula
$\frac{d}{ds} \Sigma^T = -\frac{\gamma_N}{v} H(B) \Sigma^T$ fails. -/
theorem exists_deriv_spinTransportMatrix_transpose_ne_neg_hodgeStar3_mul :
    ∃ (γ_N v : ℝ) (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (x ξ : EuclideanSpace ℝ (Fin 3)) (s : ℝ),
      γ_N ≠ 0 ∧ 0 < v ∧ ContDiff ℝ (⊤ : ℕ∞) B ∧ HasCompactSupport B ∧ ‖ξ‖ = 1 ∧
      deriv (fun t : ℝ ↦ (spinTransportMatrix γ_N v B (x + t • ξ) ξ)ᵀ) s ≠
        -((γ_N / v) • (hodgeStar3 (B (x + s • ξ)) *
          (spinTransportMatrix γ_N v B (x + s • ξ) ξ)ᵀ)) := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let ξ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have hξ : ‖ξ‖ = 1 := by simp [ξ]
  let B := twoBumpField (-2) 0 (Real.pi / 2) 1
  have hB_smooth := contDiff_twoBumpField (-2) 0 (Real.pi / 2) 1
  have hB_supp := hasCompactSupport_twoBumpField (-2) 0 (Real.pi / 2) 1
  have hc1 : |(-2 : ℝ)| ≤ 2 := by norm_num
  have hc2 : |(0 : ℝ)| ≤ 2 := by norm_num
  have hB_ray : ∀ s : ℝ, B (0 + s • ξ) =
      (Real.pi / 2 * unitBump (-2) s) • e₀ + (1 * unitBump 0 s) • e₁ :=
    twoBumpField_ray_eq hc1 hc2
  have hB_ray_supp : ∀ s : ℝ, 3 ≤ |s| → B (0 + s • ξ) = 0 :=
    twoBumpField_ray_supp hc1 hc2
  have hB_ray_cont : Continuous (fun s : ℝ ↦ B (0 + s • ξ)) :=
    hB_smooth.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hA_c := continuous_larmorPotential_of_ray (γ_N := (1 : ℝ)) (v := 1) hB_ray_cont
  have hA_s := larmorPotential_supp_of_ray (γ_N := (1 : ℝ)) (v := 1) hB_ray_supp
  let θ : ℝ := ∫ τ in (-1 : ℝ)..0, unitBump 0 τ
  have hS0 : spinTransportMatrix 1 1 B (0 + (0 : ℝ) • ξ) ξ =
      rodriguesRotation e₁ θ * rodriguesRotation e₀ (Real.pi / 2) := by
    rw [spinTransportMatrix_apply,
      rayFundamentalMatrix_shift_eq_rayPropagator hA_c hA_s 0,
      ← rayPropagator_mul hA_c 0 (-1) (-3)]
    have hT1 : rayPropagator (larmorPotential 1 1 B) 0 ξ (-1) (-3) =
        rodriguesRotation e₀ (Real.pi / 2) :=
      rayPropagator_twoBumpField_e0 hc1 hc2 (by norm_num) ⟨by norm_num, by norm_num⟩ fun τ hτ ↦
        (by linarith [hτ.2] : (1 / 2 : ℝ) ≤ -(τ - 0)).trans (neg_le_abs _)
    have hT2 : rayPropagator (larmorPotential 1 1 B) 0 ξ 0 (-1) =
        rodriguesRotation e₁ θ := by
      have hmod : ∀ τ ∈ Set.uIcc (-1 : ℝ) 0,
          larmorPotential 1 1 B (0 + τ • ξ, ξ) =
            unitBump 0 τ • hodgeStar3 e₁ := fun τ hτ ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at hτ
        have h1 : unitBump (-2) τ = 0 := unitBump_eq_zero_of_le_dist (-2) τ
          ((by linarith [hτ.1] : (1 / 2 : ℝ) ≤ τ - (-2)).trans (le_abs_self _))
        change (1 / 1 : ℝ) • hodgeStar3 (B (0 + τ • ξ)) = _
        rw [hB_ray τ, h1]
        simp [e₁]
      have he₁ : ‖e₁‖ = 1 := by simp [e₁]
      rw [rayPropagator_eq_exp_of_smul_on_uIcc hA_c (contDiff_unitBump 0).continuous hmod,
        exp_smul_hodgeStar3_eq_rodriguesRotation he₁]
    rw [hT1, hT2]
  have hB0 : B (0 + (0 : ℝ) • ξ) = unitBump 0 0 • e₁ := by
    have h1 : unitBump (-2) 0 = 0 := unitBump_eq_zero_of_le_dist (-2) 0 (by norm_num)
    rw [hB_ray 0, h1]
    simp [e₁]
  have hderiv : deriv (fun t : ℝ ↦ (spinTransportMatrix 1 1 B (0 + t • ξ) ξ)ᵀ) 0 =
      -((1 / 1 : ℝ) • ((spinTransportMatrix 1 1 B (0 + (0 : ℝ) • ξ) ξ)ᵀ *
        hodgeStar3 (B (0 + (0 : ℝ) • ξ)))) :=
    (hasDerivAt_spinTransportMatrix_transpose hB_ray_cont hB_ray_supp 0).deriv
  refine ⟨1, 1, B, 0, ξ, 0, one_ne_zero, zero_lt_one, hB_smooth, hB_supp, hξ, ?_⟩
  rw [hderiv, hS0, hB0]
  intro heq
  have hcancel_bump :
      (rodriguesRotation e₁ θ * rodriguesRotation e₀ (Real.pi / 2))ᵀ *
        hodgeStar3 (unitBump 0 0 • e₁) =
      hodgeStar3 (unitBump 0 0 • e₁) *
        (rodriguesRotation e₁ θ * rodriguesRotation e₀ (Real.pi / 2))ᵀ := by
    simpa [one_div, inv_one, one_smul] using neg_inj.mp heq
  rw [hodgeStar3_smul, Matrix.mul_smul, Matrix.smul_mul] at hcancel_bump
  have hcomm :
      (rodriguesRotation e₁ θ * rodriguesRotation e₀ (Real.pi / 2))ᵀ *
        hodgeStar3 e₁ =
      hodgeStar3 e₁ *
        (rodriguesRotation e₁ θ * rodriguesRotation e₀ (Real.pi / 2))ᵀ :=
    smul_right_injective (Matrix (Fin 3) (Fin 3) ℝ) (unitBump_pos_at_center 0).ne' hcancel_bump
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have hR₁_so : rodriguesRotation e₁ θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    rodriguesRotation_mem_specialOrthogonalGroup he₁ θ
  have hR₁_orth : (rodriguesRotation e₁ θ)ᵀ * rodriguesRotation e₁ θ = 1 :=
    Unitary.star_mul_self_of_mem (Matrix.mem_specialOrthogonalGroup_iff.mp hR₁_so).1
  have hR₁_comm : (rodriguesRotation e₁ θ)ᵀ * hodgeStar3 e₁ =
      hodgeStar3 e₁ * (rodriguesRotation e₁ θ)ᵀ := by
    have hconj := transpose_mul_hodgeStar3_mul_of_mem_specialOrthogonalGroup hR₁_so e₁
    rw [transpose_rodriguesRotation, rodriguesRotation_mulVec_self,
      WithLp.toLp_ofLp] at hconj
    have hmul := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦
        M * (rodriguesRotation e₁ θ)ᵀ) hconj
    have hR₁_orth' : rodriguesRotation e₁ θ * (rodriguesRotation e₁ θ)ᵀ = 1 :=
      Unitary.mul_star_self_of_mem (Matrix.mem_specialOrthogonalGroup_iff.mp hR₁_so).1
    rw [mul_assoc, hR₁_orth', mul_one, ← transpose_rodriguesRotation] at hmul
    exact hmul
  rw [Matrix.transpose_mul, mul_assoc, hR₁_comm, ← mul_assoc] at hcomm
  have hcomm' := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M * rodriguesRotation e₁ θ)
    hcomm
  simp only [mul_assoc, hR₁_orth, mul_one] at hcomm'
  have hv := congrFun (congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M *ᵥ ![0, 0, 1]) hcomm') 0
  have hR0 : (rodriguesRotation e₀ (Real.pi / 2))ᵀ *ᵥ ![0, 0, 1] = ![0, -1, 0] := by
    rw [transpose_rodriguesRotation, rodriguesRotation_def]
    simp only [Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two, Real.cos_pi_div_two,
      sub_zero, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, pow_two,
      ← Matrix.mulVec_mulVec, hodgeStar3_mulVec]
    ext i; fin_cases i <;> simp [e₀, EuclideanSpace.single, cross_apply]
  have hHe₁ : hodgeStar3 e₁ *ᵥ ![0, 0, 1] = ![-1, 0, 0] := by
    rw [hodgeStar3_mulVec]
    ext i; fin_cases i <;> simp [e₁, EuclideanSpace.single, cross_apply]
  have hR1 : (rodriguesRotation e₀ (Real.pi / 2))ᵀ *ᵥ ![-1, 0, 0] = ![-1, 0, 0] := by
    rw [transpose_rodriguesRotation]
    have hneg : (![-1, 0, 0] : Fin 3 → ℝ) = -e₀.ofLp := by
      ext i; fin_cases i <;> simp [e₀, EuclideanSpace.single]
    rw [hneg, Matrix.mulVec_neg, rodriguesRotation_mulVec_self]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hHe₁, hR0, hR1] at hv
  have h0 : hodgeStar3 e₁ *ᵥ ![0, -1, 0] = ![0, 0, 0] := by
    rw [hodgeStar3_mulVec]
    ext i; fin_cases i <;> simp [e₁, EuclideanSpace.single, cross_apply]
  rw [h0] at hv
  norm_num at hv

/-- Gateaux directional derivative of the PNTMF forward map
$D\mathcal{S}_B(\delta B)(x, \xi) = \frac{\gamma_N}{v} \mathcal{S}(B)(x, \xi)\,
H\!\left(\int_{-\infty}^{\infty} \Sigma(x + s\xi, \xi)^T \delta B(x + s\xi)\,ds\right)$. -/
@[expose]
def dPntmfForwardMap (γ_N v : ℝ) (B δB : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x ξ : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  (γ_N / v) • (pntmfForwardMap γ_N v B x ξ * hodgeStar3 (∫ s : ℝ,
    WithLp.toLp 2 ((spinTransportMatrix γ_N v B (x + s • ξ) ξ)ᵀ *ᵥ (δB (x + s • ξ)).ofLp)))

lemma dPntmfForwardMap_def (γ_N v : ℝ)
    (B δB : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x ξ : EuclideanSpace ℝ (Fin 3)) :
    dPntmfForwardMap γ_N v B δB x ξ =
      (γ_N / v) • (pntmfForwardMap γ_N v B x ξ * hodgeStar3 (∫ s : ℝ, WithLp.toLp 2
        ((spinTransportMatrix γ_N v B (x + s • ξ) ξ)ᵀ *ᵥ (δB (x + s • ξ)).ofLp))) := rfl

private lemma spinTransportMatrix_shift_mem_so_and_inv
    (hB : Continuous (fun s : ℝ ↦ B (x + s • ξ)))
    (hB_supp : ∀ s : ℝ, L ≤ |s| → B (x + s • ξ) = 0) (s : ℝ) :
    spinTransportMatrix γ_N v B (x + s • ξ) ξ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      (rayFundamentalMatrix (larmorPotential γ_N v B) (x + s • ξ) ξ)⁻¹ =
        (spinTransportMatrix γ_N v B (x + s • ξ) ξ)ᵀ := by
  have hBs : Continuous (fun τ : ℝ ↦ B ((x + s • ξ) + τ • ξ)) := by
    have h_eq : (fun τ : ℝ ↦ B ((x + s • ξ) + τ • ξ)) = fun τ : ℝ ↦ B (x + (s + τ) • ξ) := by
      ext τ; rw [add_assoc, ← add_smul]
    rw [h_eq]
    exact hB.comp (continuous_const.add continuous_id)
  have hs_supp : ∀ τ : ℝ, L + |s| ≤ |τ| → B ((x + s • ξ) + τ • ξ) = 0 := fun τ hτ ↦ by
    rw [add_assoc, ← add_smul]
    exact hB_supp (s + τ) (by linarith [abs_sub_abs_le_abs_sub τ (-s),
      show |τ - -s| = |s + τ| by ring_nf, abs_neg s])
  have hhas : HasRayFundamentalMatrix (larmorPotential γ_N v B) (x + s • ξ) ξ := by
    simpa only [zero_smul, add_zero] using hasRayFundamentalMatrix_shift_of_ray_support
      (continuous_larmorPotential_of_ray (γ_N := γ_N) (v := v) hBs)
      (larmorPotential_supp_of_ray hs_supp) 0
  rw [← spinTransportMatrix_apply]
  exact rayFundamentalMatrix_mem_specialOrthogonalGroup
    (continuous_larmorPotential_of_ray hBs) (larmorPotential_skew γ_N v B (x + s • ξ) ξ) hhas

/-- Matrix-conjugation form of `dPntmfForwardMap`:
$\frac{\gamma_N}{v} \mathcal{S}(B) \int_{-\infty}^{\infty} \Sigma^T H(\delta B) \Sigma\,ds =
D\mathcal{S}_B(\delta B)$. -/
theorem dPntmfForwardMap_eq_mul_integral
    (hB : Continuous (fun s : ℝ ↦ B (x + s • ξ)))
    (hB_supp : ∀ s : ℝ, L ≤ |s| → B (x + s • ξ) = 0)
    (hδB : Continuous (fun s : ℝ ↦ δB (x + s • ξ)))
    (hδB_supp : ∀ s : ℝ, L ≤ |s| → δB (x + s • ξ) = 0) :
    (γ_N / v) • (pntmfForwardMap γ_N v B x ξ * ∫ s : ℝ,
        (spinTransportMatrix γ_N v B (x + s • ξ) ξ)ᵀ * hodgeStar3 (δB (x + s • ξ)) *
          spinTransportMatrix γ_N v B (x + s • ξ) ξ) =
      dPntmfForwardMap γ_N v B δB x ξ := by
  have hS_cont : Continuous (fun s : ℝ ↦ spinTransportMatrix γ_N v B (x + s • ξ) ξ) :=
    continuous_iff_continuousAt.2 fun s ↦
      (hasDerivAt_spinTransportMatrix_shift (γ_N := γ_N) (v := v) hB hB_supp s).continuousAt
  have hvec_cont : Continuous (fun s : ℝ ↦ WithLp.toLp 2
      ((spinTransportMatrix γ_N v B (x + s • ξ) ξ)ᵀ *ᵥ (δB (x + s • ξ)).ofLp)) :=
    toEuclideanVecCLM.continuous.comp
      ((transposeCLM.continuous.comp hS_cont).matrix_mulVec
        ((PiLp.continuous_ofLp 2 (fun _ ↦ ℝ)).comp hδB))
  have hvec_supp : ∀ s : ℝ, L ≤ |s| → WithLp.toLp 2
      ((spinTransportMatrix γ_N v B (x + s • ξ) ξ)ᵀ *ᵥ (δB (x + s • ξ)).ofLp) = 0 :=
    fun s hs ↦ by simp [hδB_supp s hs]
  have hcomm := hodgeStar3CLM.integral_comp_comm
    (integrable_of_continuous_abs_ge_zero hvec_cont hvec_supp)
  rw [dPntmfForwardMap_def]
  congr 2
  rw [← hodgeStar3CLM_apply, ← hcomm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  exact transpose_mul_hodgeStar3_mul_of_mem_specialOrthogonalGroup
    (spinTransportMatrix_shift_mem_so_and_inv hB hB_supp s).1 (δB (x + s • ξ))

/-- Sharp $\mathrm{SO}(3)$ quadratic Duhamel remainder bound for the PNTMF forward map:
$\|\mathcal{S}(B + \delta B) - \mathcal{S}(B) - D\mathcal{S}_B(\delta B)\| \le \frac{1}{2}
\left(|\gamma_N / v| \int_{\mathbb{R}} \|\delta B(x + s\xi)\|\,ds\right)^2$. -/
theorem norm_pntmfForwardMap_sub_sub_dPntmfForwardMap_le
    (hB : Continuous (fun s : ℝ ↦ B (x + s • ξ)))
    (hB_supp : ∀ s : ℝ, L ≤ |s| → B (x + s • ξ) = 0)
    (hδB : Continuous (fun s : ℝ ↦ δB (x + s • ξ)))
    (hδB_supp : ∀ s : ℝ, L ≤ |s| → δB (x + s • ξ) = 0) :
    ‖pntmfForwardMap γ_N v (B + δB) x ξ - pntmfForwardMap γ_N v B x ξ -
        dPntmfForwardMap γ_N v B δB x ξ‖ ≤
      (1 / 2 : ℝ) * (|γ_N / v| * ∫ s : ℝ, ‖δB (x + s • ξ)‖) ^ 2 := by
  have hL_pos : 0 ≤ max L 0 := le_max_right L 0
  have hB_supp' : ∀ s : ℝ, max L 0 ≤ |s| → B (x + s • ξ) = 0 :=
    fun s hs ↦ hB_supp s ((le_max_left L 0).trans hs)
  have hδB_supp' : ∀ s : ℝ, max L 0 ≤ |s| → δB (x + s • ξ) = 0 :=
    fun s hs ↦ hδB_supp s ((le_max_left L 0).trans hs)
  have hA_cont := continuous_larmorPotential_of_ray (γ_N := γ_N) (v := v) hB
  have hA_supp := larmorPotential_supp_of_ray (γ_N := γ_N) (v := v) hB_supp'
  have hA_skew := larmorPotential_skew γ_N v B x ξ
  have hBδ_c : Continuous (fun s : ℝ ↦ (B + δB) (x + s • ξ)) := by
    change Continuous (fun s : ℝ ↦ B (x + s • ξ) + δB (x + s • ξ))
    exact hB.add hδB
  have hBδ_cont := continuous_larmorPotential_of_ray (γ_N := γ_N) (v := v) hBδ_c
  have hBδ_supp := larmorPotential_supp_of_ray (γ_N := γ_N) (v := v) (B := B + δB)
    (fun s hs ↦ by
      change B (x + s • ξ) + δB (x + s • ξ) = 0
      rw [hB_supp' s hs, hδB_supp' s hs, add_zero])
  have hrem := norm_nonAbelianRadonTransform_duhamel_remainder_le_of_skew
    hA_cont hA_skew hBδ_cont (larmorPotential_skew γ_N v (B + δB) x ξ) hL_pos hA_supp hBδ_supp
  have hS_so := pntmfForwardMap_mem_specialOrthogonalGroup (γ_N := γ_N) (v := v) hB hB_supp'
  have hS_inv : (nonAbelianRadonTransform (larmorPotential γ_N v B) x ξ)⁻¹ =
      (pntmfForwardMap γ_N v B x ξ)ᵀ := by
    rw [← pntmfForwardMap_apply]
    exact (nonAbelianRadonTransform_mem_specialOrthogonalGroup hA_cont hA_skew
      (hasNonAbelianRadonTransform_of_ray_support hA_cont hA_supp)).2
  have hSS_tr : pntmfForwardMap γ_N v B x ξ * (pntmfForwardMap γ_N v B x ξ)ᵀ = 1 :=
    Unitary.mul_star_self_of_mem (Matrix.mem_specialOrthogonalGroup_iff.mp hS_so).1
  have hdiff_pot : ∀ s : ℝ, larmorPotential γ_N v (B + δB) (x + s • ξ, ξ) -
      larmorPotential γ_N v B (x + s • ξ, ξ) =
      (γ_N / v) • hodgeStar3 (δB (x + s • ξ)) := fun s ↦ by
    rw [larmorPotential_apply, larmorPotential_apply, Pi.add_apply, hodgeStar3_add,
      smul_add, add_sub_cancel_left]
  have hlin_eq : pntmfForwardMap γ_N v B x ξ *
      ∫ s : ℝ, (rayFundamentalMatrix (larmorPotential γ_N v B) (x + s • ξ) ξ)⁻¹ *
        (larmorPotential γ_N v (B + δB) (x + s • ξ, ξ) -
          larmorPotential γ_N v B (x + s • ξ, ξ)) *
        rayFundamentalMatrix (larmorPotential γ_N v B) (x + s • ξ) ξ =
      dPntmfForwardMap γ_N v B δB x ξ := by
    rw [← dPntmfForwardMap_eq_mul_integral hB hB_supp' hδB hδB_supp']
    have hsmul_int : ∫ s : ℝ, (rayFundamentalMatrix (larmorPotential γ_N v B) (x + s • ξ) ξ)⁻¹ *
        (larmorPotential γ_N v (B + δB) (x + s • ξ, ξ) -
          larmorPotential γ_N v B (x + s • ξ, ξ)) *
        rayFundamentalMatrix (larmorPotential γ_N v B) (x + s • ξ) ξ =
        (γ_N / v) • ∫ s : ℝ, (spinTransportMatrix γ_N v B (x + s • ξ) ξ)ᵀ *
          hodgeStar3 (δB (x + s • ξ)) *
          spinTransportMatrix γ_N v B (x + s • ξ) ξ := by
      rw [← integral_smul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
      have hinv_s := (spinTransportMatrix_shift_mem_so_and_inv (γ_N := γ_N) (v := v)
        hB hB_supp' s).2
      dsimp only
      rw [hinv_s, hdiff_pot s, spinTransportMatrix_apply, Matrix.mul_smul, Matrix.smul_mul]
    rw [hsmul_int, Matrix.mul_smul]
  have hnorm_diff : ∫ s : ℝ, ‖larmorPotential γ_N v (B + δB) (x + s • ξ, ξ) -
      larmorPotential γ_N v B (x + s • ξ, ξ)‖ = |γ_N / v| * ∫ s : ℝ, ‖δB (x + s • ξ)‖ := by
    have hsimp : (fun s : ℝ ↦ ‖larmorPotential γ_N v (B + δB) (x + s • ξ, ξ) -
        larmorPotential γ_N v B (x + s • ξ, ξ)‖) =
        fun s : ℝ ↦ |γ_N / v| * ‖δB (x + s • ξ)‖ := by
      ext s; rw [hdiff_pot s, norm_smul, Real.norm_eq_abs, norm_hodgeStar3]
    rw [hsimp, integral_const_mul]
  have hfact : pntmfForwardMap γ_N v (B + δB) x ξ - pntmfForwardMap γ_N v B x ξ -
      dPntmfForwardMap γ_N v B δB x ξ =
      pntmfForwardMap γ_N v B x ξ *
        ((nonAbelianRadonTransform (larmorPotential γ_N v B) x ξ)⁻¹ *
          (nonAbelianRadonTransform (larmorPotential γ_N v (B + δB)) x ξ -
            nonAbelianRadonTransform (larmorPotential γ_N v B) x ξ) -
          ∫ s : ℝ, (rayFundamentalMatrix (larmorPotential γ_N v B) (x + s • ξ) ξ)⁻¹ *
            (larmorPotential γ_N v (B + δB) (x + s • ξ, ξ) -
              larmorPotential γ_N v B (x + s • ξ, ξ)) *
            rayFundamentalMatrix (larmorPotential γ_N v B) (x + s • ξ) ξ) := by
    rw [mul_sub, ← mul_assoc, hS_inv, hSS_tr, one_mul, pntmfForwardMap_apply,
      pntmfForwardMap_apply]
    congr 1
    exact hlin_eq.symm
  calc
    ‖pntmfForwardMap γ_N v (B + δB) x ξ - pntmfForwardMap γ_N v B x ξ -
        dPntmfForwardMap γ_N v B δB x ξ‖
      ≤ ‖pntmfForwardMap γ_N v B x ξ‖ *
          ‖(nonAbelianRadonTransform (larmorPotential γ_N v B) x ξ)⁻¹ *
            (nonAbelianRadonTransform (larmorPotential γ_N v (B + δB)) x ξ -
              nonAbelianRadonTransform (larmorPotential γ_N v B) x ξ) -
            ∫ s : ℝ, (rayFundamentalMatrix (larmorPotential γ_N v B) (x + s • ξ) ξ)⁻¹ *
              (larmorPotential γ_N v (B + δB) (x + s • ξ, ξ) -
                larmorPotential γ_N v B (x + s • ξ, ξ)) *
              rayFundamentalMatrix (larmorPotential γ_N v B) (x + s • ξ) ξ‖ := by
          rw [hfact]; exact norm_mul_le _ _
    _ ≤ 1 * ((1 / 2 : ℝ) * (|γ_N / v| * ∫ s : ℝ, ‖δB (x + s • ξ)‖) ^ 2) :=
        mul_le_mul (matrix_norm_le_one_of_so hS_so) (hnorm_diff ▸ hrem) (norm_nonneg _) zero_le_one
    _ = (1 / 2 : ℝ) * (|γ_N / v| * ∫ s : ℝ, ‖δB (x + s • ξ)‖) ^ 2 := one_mul _

/-- Gateaux directional derivative of `pntmfForwardMap`:
$\left.\frac{d}{d\varepsilon}\right|_{\varepsilon=0} \mathcal{S}(B + \varepsilon \delta B)(x, \xi) =
D\mathcal{S}_B(\delta B)(x, \xi)$. -/
theorem hasDerivAt_pntmfForwardMap (hB : Continuous (fun s : ℝ ↦ B (x + s • ξ)))
    (hB_supp : ∀ s : ℝ, L ≤ |s| → B (x + s • ξ) = 0)
    (hδB : Continuous (fun s : ℝ ↦ δB (x + s • ξ)))
    (hδB_supp : ∀ s : ℝ, L ≤ |s| → δB (x + s • ξ) = 0) :
    HasDerivAt (fun ε : ℝ ↦ pntmfForwardMap γ_N v (B + ε • δB) x ξ)
      (dPntmfForwardMap γ_N v B δB x ξ) 0 := by
  let C : ℝ := |γ_N / v| * ∫ s : ℝ, ‖δB (x + s • ξ)‖
  have hbound : ∀ ε : ℝ,
      ‖pntmfForwardMap γ_N v (B + ε • δB) x ξ - pntmfForwardMap γ_N v B x ξ -
          ε • dPntmfForwardMap γ_N v B δB x ξ‖ ≤
        (1 / 2 : ℝ) * (ε ^ 2 * C ^ 2) := fun ε ↦ by
    have hD_smul : ε • dPntmfForwardMap γ_N v B δB x ξ =
        dPntmfForwardMap γ_N v B (ε • δB) x ξ := by
      rw [dPntmfForwardMap_def, dPntmfForwardMap_def, smul_comm, ← Matrix.mul_smul,
        ← hodgeStar3_smul, ← integral_smul]
      congr 3; refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
      ext i; simp [Matrix.mulVec_smul]
    have hδB_smul_c : Continuous (fun s : ℝ ↦ (ε • δB) (x + s • ξ)) := by
      change Continuous (fun s : ℝ ↦ ε • δB (x + s • ξ))
      exact hδB.const_smul ε
    have hrem := norm_pntmfForwardMap_sub_sub_dPntmfForwardMap_le (γ_N := γ_N) (v := v) hB hB_supp
      hδB_smul_c (fun s hs ↦ by simp [hδB_supp s hs])
    have hint : ∫ s : ℝ, ‖(ε • δB) (x + s • ξ)‖ = |ε| * ∫ s : ℝ, ‖δB (x + s • ξ)‖ := by
      simp_rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, integral_const_mul]
    rw [hD_smul]; refine hrem.trans_eq ?_
    rw [hint, ← mul_assoc, mul_comm |γ_N / v| |ε|, mul_assoc, mul_pow, sq_abs]
  rw [hasDerivAt_iff_tendsto]
  refine squeeze_zero_norm' (a := fun ε : ℝ ↦ ((1 / 2 : ℝ) * C ^ 2) * |ε|)
    (Filter.Eventually.of_forall fun ε ↦ ?_) ?_
  · rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)),
      Real.norm_eq_abs, sub_zero, zero_smul, add_zero]
    by_cases hε : ε = 0
    · simp [hε]
    · have hε_pos : 0 < |ε| := abs_pos.mpr hε
      calc
        |ε|⁻¹ * ‖pntmfForwardMap γ_N v (B + ε • δB) x ξ - pntmfForwardMap γ_N v B x ξ -
            ε • dPntmfForwardMap γ_N v B δB x ξ‖
          ≤ |ε|⁻¹ * ((1 / 2 : ℝ) * (ε ^ 2 * C ^ 2)) :=
            mul_le_mul_of_nonneg_left (hbound ε) (inv_nonneg.mpr (abs_nonneg ε))
        _ = ((1 / 2 : ℝ) * C ^ 2) * |ε| := by
            rw [← sq_abs ε, sq]; field_simp [hε_pos.ne']
  · have htend : Filter.Tendsto (fun ε : ℝ ↦ ((1 / 2 : ℝ) * C ^ 2) * |ε|) (nhds 0) (nhds 0) := by
      simpa using (tendsto_const_nhds.mul (continuous_abs.tendsto (0 : ℝ)))
    exact htend

/-- Zero-background linearization (Eq. (14)):
$D\mathcal{S}_0(B)(x, \xi) =
\frac{\gamma_N}{v} H\!\left(\int_{\mathbb{R}} B(x + s\xi)\,ds\right)$. -/
theorem dPntmfForwardMap_zero (γ_N v : ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x ξ : EuclideanSpace ℝ (Fin 3)) :
    dPntmfForwardMap γ_N v 0 B x ξ =
      (γ_N / v) • hodgeStar3 (∫ s : ℝ, B (x + s • ξ)) := by
  rw [dPntmfForwardMap_def, pntmfForwardMap_zero, one_mul]
  congr 2; refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  change WithLp.toLp 2 ((spinTransportMatrix γ_N v 0 (x + s • ξ) ξ)ᵀ *ᵥ (B (x + s • ξ)).ofLp) = _
  rw [spinTransportMatrix_zero, Matrix.transpose_one, Matrix.one_mulVec]

private lemma integral_coord_eq (i : Fin 3) {g : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hg : Integrable g volume) :
    (∫ s : ℝ, g s) i = ∫ s : ℝ, g s i :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).integral_comp_comm hg).symm

/-- `(0, 1)` entry of the zero-background linearization:
$D\mathcal{S}_0(B)(x, \xi)_{0,1} = \frac{\gamma_N}{v} \int_{\mathbb{R}} B_2(x + s\xi)\,ds$. -/
theorem dPntmfForwardMap_zero_apply_zero_one (γ_N v : ℝ)
    (hB : Continuous (fun s : ℝ ↦ B (x + s • ξ)))
    (hsupp : ∀ s : ℝ, L ≤ |s| → B (x + s • ξ) = 0) :
    dPntmfForwardMap γ_N v 0 B x ξ 0 1 = (γ_N / v) * ∫ s : ℝ, B (x + s • ξ) 2 := by
  rw [dPntmfForwardMap_zero, Matrix.smul_apply, hodgeStar3_eq_of, Matrix.of_apply]
  simp [integral_coord_eq 2 (integrable_of_continuous_abs_ge_zero hB hsupp)]

/-- `(1, 2)` entry of the zero-background linearization:
$D\mathcal{S}_0(B)(x, \xi)_{1,2} = \frac{\gamma_N}{v} \int_{\mathbb{R}} B_0(x + s\xi)\,ds$. -/
theorem dPntmfForwardMap_zero_apply_one_two (γ_N v : ℝ)
    (hB : Continuous (fun s : ℝ ↦ B (x + s • ξ)))
    (hsupp : ∀ s : ℝ, L ≤ |s| → B (x + s • ξ) = 0) :
    dPntmfForwardMap γ_N v 0 B x ξ 1 2 = (γ_N / v) * ∫ s : ℝ, B (x + s • ξ) 0 := by
  rw [dPntmfForwardMap_zero, Matrix.smul_apply, hodgeStar3_eq_of, Matrix.of_apply]
  simp [integral_coord_eq 0 (integrable_of_continuous_abs_ge_zero hB hsupp)]

/-- `(2, 0)` entry of the zero-background linearization:
$D\mathcal{S}_0(B)(x, \xi)_{2,0} = \frac{\gamma_N}{v} \int_{\mathbb{R}} B_1(x + s\xi)\,ds$. -/
theorem dPntmfForwardMap_zero_apply_two_zero (γ_N v : ℝ)
    (hB : Continuous (fun s : ℝ ↦ B (x + s • ξ)))
    (hsupp : ∀ s : ℝ, L ≤ |s| → B (x + s • ξ) = 0) :
    dPntmfForwardMap γ_N v 0 B x ξ 2 0 = (γ_N / v) * ∫ s : ℝ, B (x + s • ξ) 1 := by
  rw [dPntmfForwardMap_zero, Matrix.smul_apply, hodgeStar3_eq_of, Matrix.of_apply]
  simp [integral_coord_eq 1 (integrable_of_continuous_abs_ge_zero hB hsupp)]

private lemma abs_entry_le_norm (M : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    |M i j| ≤ ‖M‖ := by
  let ej : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single j 1
  have hej : ‖ej‖ = 1 := by simp [ej]
  have hcol : M *ᵥ ej.ofLp = fun k ↦ M k j := by
    ext k; simp [ej, Matrix.mulVec, dotProduct, PiLp.single_apply, EuclideanSpace.single]
  have hvec : |M i j| ≤ ‖WithLp.toLp 2 (M *ᵥ ej.ofLp)‖ := by
    have hi : ‖(WithLp.toLp 2 (M *ᵥ ej.ofLp)) i‖ ≤ ‖WithLp.toLp 2 (M *ᵥ ej.ofLp)‖ :=
      PiLp.norm_apply_le _ i
    simpa [hcol] using hi
  exact hvec.trans ((M.l2_opNorm_mulVec ej).trans_eq (by rw [hej, mul_one]))

private lemma abs_entry_sub_zero_linear_le {i j k : Fin 3} (hij : i ≠ j)
    (hentry : dPntmfForwardMap γ_N v 0 B x ξ i j = (γ_N / v) * ∫ s : ℝ, B (x + s • ξ) k)
    (hB : Continuous (fun s : ℝ ↦ B (x + s • ξ)))
    (hsupp : ∀ s : ℝ, L ≤ |s| → B (x + s • ξ) = 0) :
    |pntmfForwardMap γ_N v B x ξ i j - (γ_N / v) * ∫ s : ℝ, B (x + s • ξ) k| ≤
      (1 / 2 : ℝ) * (|γ_N / v| * ∫ s : ℝ, ‖B (x + s • ξ)‖) ^ 2 := by
  have heq : (pntmfForwardMap γ_N v B x ξ - pntmfForwardMap γ_N v 0 x ξ -
      dPntmfForwardMap γ_N v 0 B x ξ) i j =
      pntmfForwardMap γ_N v B x ξ i j - (γ_N / v) * ∫ s : ℝ, B (x + s • ξ) k := by
    rw [Matrix.sub_apply, Matrix.sub_apply, pntmfForwardMap_zero, Matrix.one_apply_ne hij,
      sub_zero, hentry]
  rw [← heq]
  refine (abs_entry_le_norm _ i j).trans ?_
  simpa only [zero_add] using norm_pntmfForwardMap_sub_sub_dPntmfForwardMap_le (γ_N := γ_N)
    (v := v) (B := 0) (δB := B) continuous_const (fun _ _ ↦ rfl) hB hsupp

/-- Entrywise quadratic approximation (`(0, 1) ↦ B₂`, Eq. (14)):
$\left|\mathcal{S}(B)(x, \xi)_{0,1} - \frac{\gamma_N}{v} \int_{\mathbb{R}} B_2(x + s\xi)\,ds\right|
\le \frac{1}{2} \left(|\gamma_N / v| \int_{\mathbb{R}} \|B(x + s\xi)\|\,ds\right)^2$. -/
theorem abs_pntmfForwardMap_zero_one_sub_le (hB : Continuous (fun s : ℝ ↦ B (x + s • ξ)))
    (hsupp : ∀ s : ℝ, L ≤ |s| → B (x + s • ξ) = 0) :
    |pntmfForwardMap γ_N v B x ξ 0 1 - (γ_N / v) * ∫ s : ℝ, B (x + s • ξ) 2| ≤
      (1 / 2 : ℝ) * (|γ_N / v| * ∫ s : ℝ, ‖B (x + s • ξ)‖) ^ 2 :=
  abs_entry_sub_zero_linear_le (by decide)
    (dPntmfForwardMap_zero_apply_zero_one γ_N v hB hsupp) hB hsupp

/-- Entrywise quadratic approximation (`(1, 2) ↦ B₀`, Eq. (14)). -/
theorem abs_pntmfForwardMap_one_two_sub_le (hB : Continuous (fun s : ℝ ↦ B (x + s • ξ)))
    (hsupp : ∀ s : ℝ, L ≤ |s| → B (x + s • ξ) = 0) :
    |pntmfForwardMap γ_N v B x ξ 1 2 - (γ_N / v) * ∫ s : ℝ, B (x + s • ξ) 0| ≤
      (1 / 2 : ℝ) * (|γ_N / v| * ∫ s : ℝ, ‖B (x + s • ξ)‖) ^ 2 :=
  abs_entry_sub_zero_linear_le (by decide)
    (dPntmfForwardMap_zero_apply_one_two γ_N v hB hsupp) hB hsupp

/-- Entrywise quadratic approximation (`(2, 0) ↦ B₁`, Eq. (14)). -/
theorem abs_pntmfForwardMap_two_zero_sub_le (hB : Continuous (fun s : ℝ ↦ B (x + s • ξ)))
    (hsupp : ∀ s : ℝ, L ≤ |s| → B (x + s • ξ) = 0) :
    |pntmfForwardMap γ_N v B x ξ 2 0 - (γ_N / v) * ∫ s : ℝ, B (x + s • ξ) 1| ≤
      (1 / 2 : ℝ) * (|γ_N / v| * ∫ s : ℝ, ‖B (x + s • ξ)‖) ^ 2 :=
  abs_entry_sub_zero_linear_le (by decide)
    (dPntmfForwardMap_zero_apply_two_zero γ_N v hB hsupp) hB hsupp

/-- Planar `realRadonTransform` quadratic approximation (Eq. (14)) on `affinePlane η z`
for the cyclic index pairs `(0, 1) ↦ 2`, `(1, 2) ↦ 0`, and `(2, 0) ↦ 1`. -/
theorem pntmfPlanarForward_entry_sub_realRadonTransform_le
    {η : EuclideanSpace ℝ (Fin 3)} (hη : ‖η‖ = 1) (z : ℝ)
    (hB_cont : Continuous (B ∘ affinePlaneMap η hη z))
    (hB_supp : HasCompactSupport (B ∘ affinePlaneMap η hη z))
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ) :
    let R : Fin 3 → ℝ := fun k ↦
      realRadonTransform (fun p ↦ B (affinePlaneMap η hη z p) k) ω s
    let C : ℝ := ∫ t : ℝ, ‖B (affinePlaneMap η hη z (s • ω.1 + t • perpUnit2 ω.1))‖
    |pntmfPlanarForward γ_N v η hη z B ω s 0 1 - (γ_N / v) * R 2| ≤
        (1 / 2 : ℝ) * (|γ_N / v| * C) ^ 2 ∧
      |pntmfPlanarForward γ_N v η hη z B ω s 1 2 - (γ_N / v) * R 0| ≤
        (1 / 2 : ℝ) * (|γ_N / v| * C) ^ 2 ∧
      |pntmfPlanarForward γ_N v η hη z B ω s 2 0 - (γ_N / v) * R 1| ≤
        (1 / 2 : ℝ) * (|γ_N / v| * C) ^ 2 := by
  let x₀ : EuclideanSpace ℝ (Fin 3) := affinePlaneMap η hη z (s • ω.1)
  let ξ₀ : EuclideanSpace ℝ (Fin 3) := planeTangentIsometry η hη (perpUnit2 ω.1)
  have hray_eq : ∀ t : ℝ, B (x₀ + t • ξ₀) =
      B (affinePlaneMap η hη z (s • ω.1 + t • perpUnit2 ω.1)) := fun t ↦ by
    simp only [x₀, ξ₀, affinePlaneMap_add_smul]
  have hperp_ne : perpUnit2 ω.1 ≠ 0 := fun h0 ↦ by
    have hn : ‖perpUnit2 ω.1‖ = 1 := by rw [norm_perpUnit2, norm_eq_of_mem_sphere ω]
    rw [h0, norm_zero] at hn; norm_num at hn
  obtain ⟨L₀, _, hL₀_2⟩ := ray_support_of_hasCompactSupport hB_supp (s • ω.1) hperp_ne
  have hL₀_supp : ∀ t : ℝ, L₀ ≤ |t| → B (x₀ + t • ξ₀) = 0 := fun t ht ↦ by
    rw [hray_eq t]; exact hL₀_2 t ht
  have hray_cont : Continuous (fun t : ℝ ↦ B (x₀ + t • ξ₀)) := by
    simp_rw [hray_eq]
    exact hB_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
  refine ⟨?_, ?_, ?_⟩
  · simpa only [pntmfPlanarForward_def, realRadonTransform_apply, hray_eq] using
      abs_pntmfForwardMap_zero_one_sub_le (γ_N := γ_N) (v := v) hray_cont hL₀_supp
  · simpa only [pntmfPlanarForward_def, realRadonTransform_apply, hray_eq] using
      abs_pntmfForwardMap_one_two_sub_le (γ_N := γ_N) (v := v) hray_cont hL₀_supp
  · simpa only [pntmfPlanarForward_def, realRadonTransform_apply, hray_eq] using
      abs_pntmfForwardMap_two_zero_sub_le (γ_N := γ_N) (v := v) hray_cont hL₀_supp

/-- **Unconditional standard Lean axioms injectivity of the zero-background PNTMF linearization on
`affinePlane η z`.** For $\gamma_N \ne 0$, $v \ne 0$, and a magnetic field $B$ continuous and
compactly supported on `affinePlane η z`, if $D\mathcal{S}_0(B)(x, \xi) = 0$ for all
$x \in \mathrm{affinePlane}\ \eta\ z$ and unit tangent directions $\xi$, then $B = 0$ on
`affinePlane η z`. -/
theorem eq_zero_on_affinePlane_of_dPntmfForwardMap_zero_eq_zero
    {γ_N v : ℝ} (hγ : γ_N ≠ 0) (hv : v ≠ 0) {η : EuclideanSpace ℝ (Fin 3)} (hη : ‖η‖ = 1)
    {z : ℝ} {B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hB_cont : Continuous (B ∘ affinePlaneMap η hη z))
    (hB_supp : HasCompactSupport (B ∘ affinePlaneMap η hη z))
    (hD : ∀ x ∈ affinePlane η z, ∀ ξ : EuclideanSpace ℝ (Fin 3),
      ‖ξ‖ = 1 → ⟪η, ξ⟫_ℝ = 0 → dPntmfForwardMap γ_N v 0 B x ξ = 0) :
    ∀ x ∈ affinePlane η z, B x = 0 := by
  have hc : γ_N / v ≠ 0 := div_ne_zero hγ hv
  refine eq_zero_on_affinePlane_of_integral_ray_eq_zero hη hB_cont hB_supp fun x hx ξ hξ hηξ ↦ ?_
  have hH0 : hodgeStar3 (∫ s : ℝ, B (x + s • ξ)) = 0 := by
    have h0 := hD x hx ξ hξ hηξ
    rw [dPntmfForwardMap_zero, smul_eq_zero] at h0
    exact h0.resolve_left hc
  exact hodgeStar3_eq_zero.mp hH0

/-- **Polyenergetic / high-speed planar uniqueness theorem (Section 5, lines 344–346). (under
  standard Lean axioms)**
For $\gamma_N \ne 0$, unit normal $\eta$ ($\|\eta\| = 1$), offset $z \in \mathbb{R}$, and magnetic
fields $B_1, B_2$ continuous and compactly supported on `affinePlane η z`, if their PNTMF forward
maps agree on all planar rays for all sufficiently large neutron speeds $v \ge v_0$, then
$B_1 = B_2$ on `affinePlane η z`. -/
theorem eqOn_affinePlane_of_pntmfForwardMap_eq_eventually_atTop
    {γ_N : ℝ} (hγ : γ_N ≠ 0) {η : EuclideanSpace ℝ (Fin 3)} (hη : ‖η‖ = 1) {z : ℝ}
    {B₁ B₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hB₁_cont : Continuous (B₁ ∘ affinePlaneMap η hη z))
    (hB₁_supp : HasCompactSupport (B₁ ∘ affinePlaneMap η hη z))
    (hB₂_cont : Continuous (B₂ ∘ affinePlaneMap η hη z))
    (hB₂_supp : HasCompactSupport (B₂ ∘ affinePlaneMap η hη z))
    (heq : ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ v : ℝ, v₀ ≤ v → ∀ x ∈ affinePlane η z,
      ∀ ξ : EuclideanSpace ℝ (Fin 3), ‖ξ‖ = 1 → ⟪η, ξ⟫_ℝ = 0 →
        pntmfForwardMap γ_N v B₁ x ξ = pntmfForwardMap γ_N v B₂ x ξ) :
    Set.EqOn B₁ B₂ (affinePlane η z) := by
  obtain ⟨v₀, hv₀, hv_eq⟩ := heq
  have hdiff_zero : ∀ x ∈ affinePlane η z, B₁ x - B₂ x = 0 := by
    refine eq_zero_on_affinePlane_of_integral_ray_eq_zero hη (hB₁_cont.sub hB₂_cont)
      (hB₁_supp.sub hB₂_supp) fun x hx ξ hξ hηξ ↦ ?_
    let p : EuclideanSpace ℝ (Fin 2) := affinePlaneCoord η hη x
    let ξ₂ : EuclideanSpace ℝ (Fin 2) := affinePlaneCoord η hη ξ
    have hp : affinePlaneMap η hη z p = x := affinePlaneMap_affinePlaneCoord hη hx
    have hξ₂_map : planeTangentIsometry η hη ξ₂ = ξ :=
      planeTangentIsometry_affinePlaneCoord_of_inner_eq_zero hη hηξ
    have hξ₂_ne : ξ₂ ≠ 0 := fun h0 ↦ by
      have hn : ‖ξ₂‖ = 1 := by rw [← (planeTangentIsometry η hη).norm_map, hξ₂_map, hξ]
      rw [h0, norm_zero] at hn; norm_num at hn
    have hray_support : ∀ {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)},
        Continuous (F ∘ affinePlaneMap η hη z) →
        HasCompactSupport (F ∘ affinePlaneMap η hη z) →
        Continuous (fun s : ℝ ↦ F (x + s • ξ)) ∧
          ∃ L : ℝ, 0 ≤ L ∧ ∀ s : ℝ, L ≤ |s| → F (x + s • ξ) = 0 := by
      intro F hFc hFs
      have hray : ∀ s : ℝ, F (x + s • ξ) = (F ∘ affinePlaneMap η hη z) (p + s • ξ₂) := fun s ↦ by
        simp only [Function.comp_apply, affinePlaneMap_add_smul, hp, hξ₂_map]
      refine ⟨?_, ?_⟩
      · simp_rw [hray]; exact hFc.comp (continuous_const.add (continuous_id.smul continuous_const))
      · obtain ⟨L, hL, hL_supp⟩ := ray_support_of_hasCompactSupport hFs p hξ₂_ne
        exact ⟨L, hL, fun s hs ↦ by rw [hray s]; exact hL_supp s hs⟩
    obtain ⟨hB₁_c, L₁, _, hB₁_s⟩ := hray_support hB₁_cont hB₁_supp
    obtain ⟨hB₂_c, L₂, _, hB₂_s⟩ := hray_support hB₂_cont hB₂_supp
    have hB₁_int := integrable_of_continuous_abs_ge_zero hB₁_c hB₁_s
    have hB₂_int := integrable_of_continuous_abs_ge_zero hB₂_c hB₂_s
    let C₁ : ℝ := ∫ s : ℝ, ‖B₁ (x + s • ξ)‖
    let C₂ : ℝ := ∫ s : ℝ, ‖B₂ (x + s • ξ)‖
    have hL : ∀ v : ℝ, v₀ ≤ v →
        ‖dPntmfForwardMap γ_N v 0 B₁ x ξ - dPntmfForwardMap γ_N v 0 B₂ x ξ‖ ≤
          (1 / 2 : ℝ) * (|γ_N / v| * C₁) ^ 2 + (1 / 2 : ℝ) * (|γ_N / v| * C₂) ^ 2 := by
      intro v hv
      have hS1 := norm_pntmfForwardMap_sub_sub_dPntmfForwardMap_le (γ_N := γ_N) (v := v)
        (B := 0) (δB := B₁) continuous_const (fun _ _ ↦ rfl) hB₁_c hB₁_s
      have hS2 := norm_pntmfForwardMap_sub_sub_dPntmfForwardMap_le (γ_N := γ_N) (v := v)
        (B := 0) (δB := B₂) continuous_const (fun _ _ ↦ rfl) hB₂_c hB₂_s
      have hSv := hv_eq v hv x hx ξ hξ hηξ
      have heq_sub : dPntmfForwardMap γ_N v 0 B₁ x ξ - dPntmfForwardMap γ_N v 0 B₂ x ξ =
          (pntmfForwardMap γ_N v (0 + B₂) x ξ - pntmfForwardMap γ_N v 0 x ξ -
            dPntmfForwardMap γ_N v 0 B₂ x ξ) -
          (pntmfForwardMap γ_N v (0 + B₁) x ξ - pntmfForwardMap γ_N v 0 x ξ -
            dPntmfForwardMap γ_N v 0 B₁ x ξ) := by
        simp only [zero_add, hSv]; abel
      rw [heq_sub, add_comm ((1 / 2 : ℝ) * (|γ_N / v| * C₁) ^ 2)]
      exact (norm_sub_le _ _).trans (add_le_add hS2 hS1)
    have hI_bound : ∀ v : ℝ, v₀ ≤ v →
        ‖hodgeStar3 (∫ s : ℝ, (B₁ (x + s • ξ) - B₂ (x + s • ξ)))‖ ≤
          ((1 / 2 : ℝ) * (C₁ ^ 2 + C₂ ^ 2) * |γ_N|) / v := by
      intro v hv
      have hv_pos : 0 < v := lt_of_lt_of_le hv₀ hv
      have hD_eq : dPntmfForwardMap γ_N v 0 B₁ x ξ - dPntmfForwardMap γ_N v 0 B₂ x ξ =
          (γ_N / v) • hodgeStar3 (∫ s : ℝ, (B₁ (x + s • ξ) - B₂ (x + s • ξ))) := by
        rw [dPntmfForwardMap_zero, dPntmfForwardMap_zero, integral_sub hB₁_int hB₂_int,
          hodgeStar3_sub, smul_sub]
      have h1 := hL v hv
      rw [hD_eq, norm_smul, Real.norm_eq_abs] at h1
      have hpos : |γ_N / v| = |γ_N| / v := by rw [abs_div, abs_of_pos hv_pos]
      have h2 : (|γ_N| / v) * ‖hodgeStar3 (∫ s : ℝ, (B₁ (x + s • ξ) - B₂ (x + s • ξ)))‖ ≤
          (|γ_N| / v) * (((1 / 2 : ℝ) * (C₁ ^ 2 + C₂ ^ 2) * |γ_N|) / v) := by
        rw [← hpos]; refine h1.trans_eq ?_; rw [hpos]; ring
      exact le_of_mul_le_mul_left h2 (div_pos (abs_pos.mpr hγ) hv_pos)
    have hlim : Filter.Tendsto
        (fun v : ℝ ↦ ((1 / 2 : ℝ) * (C₁ ^ 2 + C₂ ^ 2) * |γ_N|) / v)
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hnorm0 : ‖hodgeStar3 (∫ s : ℝ, (B₁ (x + s • ξ) - B₂ (x + s • ξ)))‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim
        ((Filter.eventually_ge_atTop v₀).mono fun t ht ↦ hI_bound t ht)
    rw [norm_hodgeStar3, norm_eq_zero] at hnorm0
    exact hnorm0
  intro x hx; exact sub_eq_zero.mp (hdiff_zero x hx)

end Linearization

end Papers.arxiv_1903_10884
