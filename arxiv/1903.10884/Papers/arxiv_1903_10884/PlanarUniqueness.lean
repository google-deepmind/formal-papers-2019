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

public import PaperLib.Analysis.NonAbelianRadonTransform.EskinUniqueness
public import Papers.arxiv_1903_10884.LarmorTransport

/-!
# Global Planar Magnetic-Field Uniqueness, Spin Recovery, and Linearized Injectivity

Applies Eskin's planar non-Abelian Radon uniqueness theorem (imported from
`PaperLib.Analysis.NonAbelianRadonTransform.EskinUniqueness` as
`MeasureTheory.eskin_planar_nonAbelianRadonTransform_gaugeUnique`) and its pure-Higgs and
matrix-attenuated X-ray corollaries to polarimetric neutron tomography of three-dimensional
magnetic fields (PNTMF) along tomographic affine planes
$P_{\eta, z} = \{x \in \mathbb{R}^3 \mid \langle x, \eta \rangle = z\}$. All results in
Theorem 2 and its slicewise/interior spin corollaries depend on that imported Eskin theorem
and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Pure-Higgs Larmor gauge rigidity (`namespace Papers.arxiv_1903_10884`)**:
  `isPlanarGaugeEquivalent_planarLarmorHiggs_iff`.
- **Planar magnetic-field uniqueness, spin recovery, and 3D slice tomography**:
  `eqOn_affinePlane_of_pntmfForwardMap_eq`,
  `pntmfForwardMap_eqOn_affinePlane_iff`,
  `eqOn_affinePlane_of_pntmfPlanarForward_eq`,
  `eqOn_affinePlane_of_neutron_pntmfForwardMap_eq`,
  `spinTransportMatrix_eq_on_affinePlane`,
  `eq_of_pntmfForwardMap_eq_perp_axis`.
- **Injectivity of the Gateaux derivative $D\mathcal{S}_B$ on an affine plane**:
  `dPntmfForwardMap_sub`,
  `eq_zero_on_affinePlane_of_dPntmfForwardMap_eq_zero`,
  `eqOn_affinePlane_of_dPntmfForwardMap_eq`.
- **Joint intended-domain non-vacuity witness**:
  `exists_nonAbelian_pntmf_intended_domain_witness`.

## Source correspondence

Read against `arXiv:1903.10884v2` (`neutronSpin.tex`):
- Section 4 (Definition 1, Theorem 1): imported via
  `MeasureTheory.IsPlanarGaugeEquivalent` and
  `MeasureTheory.eskin_planar_nonAbelianRadonTransform_gaugeUnique`.
- Section 5 (Theorem 2,
  lines 329–345, together with Figure 1 multi-slice rotation geometry on line 249):
  `isPlanarGaugeEquivalent_planarLarmorHiggs_iff`,
  `eqOn_affinePlane_of_pntmfForwardMap_eq`,
  `pntmfForwardMap_eqOn_affinePlane_iff`,
  `eqOn_affinePlane_of_pntmfPlanarForward_eq`,
  `eqOn_affinePlane_of_neutron_pntmfForwardMap_eq`,
  `spinTransportMatrix_eq_on_affinePlane`,
  `eq_of_pntmfForwardMap_eq_perp_axis`.
- Section 6 (lines 385–389, Eq. (13), injectivity of $D\mathcal{S}_B$ on an affine plane):
  `dPntmfForwardMap_sub`,
  `eq_zero_on_affinePlane_of_dPntmfForwardMap_eq_zero`,
  `eqOn_affinePlane_of_dPntmfForwardMap_eq`.
- Section 8 (line 454 physical neutron speed $v = 790\ \mathrm{m/s}$ combined with Sections 5–6):
  `exists_nonAbelian_pntmf_intended_domain_witness`.

-/

public section

noncomputable section

namespace Papers.arxiv_1903_10884

open MeasureTheory
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. Private Regularity, Ray-Support, and Planar Congruence Helpers -/

section PrivateHelpers

private lemma contDiff_planarLarmorHiggs {γ_N v : ℝ}
    {η : EuclideanSpace ℝ (Fin 3)} (hη : ‖η‖ = 1) {z : ℝ}
    {B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hB : IsSmoothOnAffinePlane η z B) :
    ContDiff ℝ (⊤ : ℕ∞) (planarLarmorHiggs γ_N v η hη z B) := by
  have hB_comp : ContDiff ℝ (⊤ : ℕ∞) (B ∘ affinePlaneMap η hη z) :=
    (isSmoothOnAffinePlane_iff_comp_affinePlaneMap hη z B).mp hB
  have hfun : planarLarmorHiggs γ_N v η hη z B =
      ((γ_N / v) • hodgeStar3CLM) ∘ (B ∘ affinePlaneMap η hη z) := by
    ext p i j
    simp [planarLarmorHiggs_apply]
  rw [hfun]
  exact ((γ_N / v) • hodgeStar3CLM).contDiff.comp hB_comp

private lemma hasCompactSupport_planarLarmorHiggs {γ_N v : ℝ}
    {η : EuclideanSpace ℝ (Fin 3)} (hη : ‖η‖ = 1) {z : ℝ}
    {B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hB : HasCompactSupportOnAffinePlane η z B) :
    HasCompactSupport (planarLarmorHiggs γ_N v η hη z B) := by
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
    (γ_N / v) • hodgeStar3Linear
  have hB_comp : HasCompactSupport (B ∘ affinePlaneMap η hη z) :=
    (hasCompactSupportOnAffinePlane_iff_comp_affinePlaneMap hη z B).mp hB
  have hfun : planarLarmorHiggs γ_N v η hη z B = L ∘ (B ∘ affinePlaneMap η hη z) := by
    ext p i j
    simp [L, planarLarmorHiggs_apply]
  rw [hfun]
  exact hB_comp.comp_left (map_zero L)

private lemma planarLarmorHiggs_eq_of_eqOn_affinePlane (γ_N v : ℝ)
    {η : EuclideanSpace ℝ (Fin 3)} (hη : ‖η‖ = 1) {z : ℝ}
    {B₁ B₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hEq : Set.EqOn B₁ B₂ (affinePlane η z)) :
    planarLarmorHiggs γ_N v η hη z B₁ = planarLarmorHiggs γ_N v η hη z B₂ := by
  ext p i j
  rw [planarLarmorHiggs_apply, planarLarmorHiggs_apply,
    hEq (affinePlaneMap_mem_affinePlane η hη z p)]

private lemma pntmfForwardMap_eq_of_eqOn_affinePlane (γ_N v : ℝ)
    {η : EuclideanSpace ℝ (Fin 3)} (hη : ‖η‖ = 1) {z : ℝ}
    {B₁ B₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hEq : Set.EqOn B₁ B₂ (affinePlane η z))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ affinePlane η z)
    {ξ : EuclideanSpace ℝ (Fin 3)} (hηξ : ⟪η, ξ⟫_ℝ = 0) :
    pntmfForwardMap γ_N v B₁ x ξ = pntmfForwardMap γ_N v B₂ x ξ := by
  rw [← affinePlaneMap_affinePlaneCoord hη hx,
    ← planeTangentIsometry_affinePlaneCoord_of_inner_eq_zero hη hηξ,
    pntmfForwardMap_affinePlaneMap, pntmfForwardMap_affinePlaneMap,
    planarLarmorHiggs_eq_of_eqOn_affinePlane γ_N v hη hEq]

private lemma spinTransportMatrix_eq_of_eqOn_affinePlane (γ_N v : ℝ)
    {η : EuclideanSpace ℝ (Fin 3)} (hη : ‖η‖ = 1) {z : ℝ}
    {B₁ B₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hEq : Set.EqOn B₁ B₂ (affinePlane η z))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ affinePlane η z)
    {ξ : EuclideanSpace ℝ (Fin 3)} (hηξ : ⟪η, ξ⟫_ℝ = 0) :
    spinTransportMatrix γ_N v B₁ x ξ = spinTransportMatrix γ_N v B₂ x ξ := by
  rw [← affinePlaneMap_affinePlaneCoord hη hx,
    ← planeTangentIsometry_affinePlaneCoord_of_inner_eq_zero hη hηξ,
    spinTransportMatrix_affinePlaneMap, spinTransportMatrix_affinePlaneMap,
    planarLarmorHiggs_eq_of_eqOn_affinePlane γ_N v hη hEq]

private lemma ray_cont_supp_of_affinePlane {η : EuclideanSpace ℝ (Fin 3)} (hη : ‖η‖ = 1) {z : ℝ}
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF_smooth : IsSmoothOnAffinePlane η z F)
    (hF_supp : HasCompactSupportOnAffinePlane η z F)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ affinePlane η z)
    {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ‖ξ‖ = 1) (hηξ : ⟪η, ξ⟫_ℝ = 0) :
    Continuous (fun s : ℝ ↦ F (x + s • ξ)) ∧
      ∃ L : ℝ, 0 ≤ L ∧ ∀ s : ℝ, L ≤ |s| → F (x + s • ξ) = 0 := by
  let p : EuclideanSpace ℝ (Fin 2) := affinePlaneCoord η hη x
  let ξ₂ : EuclideanSpace ℝ (Fin 2) := affinePlaneCoord η hη ξ
  have hp : affinePlaneMap η hη z p = x := affinePlaneMap_affinePlaneCoord hη hx
  have hξ₂_map : planeTangentIsometry η hη ξ₂ = ξ :=
    planeTangentIsometry_affinePlaneCoord_of_inner_eq_zero hη hηξ
  have hξ₂_norm : ‖ξ₂‖ = 1 := by
    rw [← norm_planeTangentIsometry η hη ξ₂, hξ₂_map, hξ]
  have hFc : Continuous (F ∘ affinePlaneMap η hη z) :=
    ((isSmoothOnAffinePlane_iff_comp_affinePlaneMap hη z F).mp hF_smooth).continuous
  have hFs : HasCompactSupport (F ∘ affinePlaneMap η hη z) :=
    (hasCompactSupportOnAffinePlane_iff_comp_affinePlaneMap hη z F).mp hF_supp
  have hray : ∀ s : ℝ, F (x + s • ξ) = (F ∘ affinePlaneMap η hη z) (p + s • ξ₂) := fun s ↦ by
    simp only [Function.comp_apply, affinePlaneMap_add_smul, hp, hξ₂_map]
  obtain ⟨R₀, hR₀, hsupp⟩ := exists_norm_ge_eq_zero_of_hasCompactSupport hFs
  refine ⟨?_, ‖p‖ + R₀, by positivity, fun s hs ↦ ?_⟩
  · simp_rw [hray]
    exact hFc.comp (continuous_const.add (continuous_id.smul continuous_const))
  · rw [hray s]
    exact ray_potential_eq_zero_of_norm_ge_of_norm_eq_one
      (A := fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        (F ∘ affinePlaneMap η hη z) q.1)
      (x := p) hξ₂_norm hsupp s hs

private lemma hasCompactSupport_of_abs_ge_zero {E : Type*} [Zero E] {g : ℝ → E} {L : ℝ}
    (hg : ∀ s : ℝ, L ≤ |s| → g s = 0) : HasCompactSupport g := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -L) (b := L)) ?_
  intro s hs
  rw [Function.mem_support] at hs
  by_contra hmem
  apply hs
  apply hg
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
  rcases hmem with h | h
  · exact (by linarith : L ≤ -s).trans (neg_le_abs s)
  · exact h.le.trans (le_abs_self s)

private lemma perpUnit2_perpUnit2_eq_neg (u : EuclideanSpace ℝ (Fin 2)) :
    perpUnit2 (perpUnit2 u) = -u := by
  ext i
  fin_cases i <;> simp [perpUnit2_ofLp_zero, perpUnit2_ofLp_one]

end PrivateHelpers

/-! ### 2. Pure-Higgs Larmor Gauge Rigidity on an Affine Plane -/

section GaugeRigidity

/-- **Pure-Higgs Larmor gauge rigidity on an affine plane**: for nonzero gyromagnetic ratio
$\gamma_N \ne 0$, nonzero neutron speed $v \ne 0$, unit plane normal $\|\eta\| = 1$, and signed
offset $z \in \mathbb{R}$, the planar Larmor pure-Higgs triples
$(0, 0, (\gamma_N / v) H(B_1|_{P_{\eta, z}}))$ and $(0, 0, (\gamma_N / v) H(B_2|_{P_{\eta, z}}))$
are planar gauge equivalent if and only if $B_1$ and $B_2$ agree pointwise on
`affinePlane η z`. -/
theorem isPlanarGaugeEquivalent_planarLarmorHiggs_iff
    {γ_N v : ℝ} (hγ : γ_N ≠ 0) (hv : v ≠ 0)
    {η : EuclideanSpace ℝ (Fin 3)} (hη : ‖η‖ = 1) (z : ℝ)
    (B₁ B₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsPlanarGaugeEquivalent 0 0 (planarLarmorHiggs γ_N v η hη z B₁)
        0 0 (planarLarmorHiggs γ_N v η hη z B₂) ↔
      Set.EqOn B₁ B₂ (affinePlane η z) := by
  rw [isPlanarGaugeEquivalent_zero_zero_iff]
  have hc : γ_N / v ≠ 0 := div_ne_zero hγ hv
  refine ⟨fun h x hx ↦ ?_, planarLarmorHiggs_eq_of_eqOn_affinePlane γ_N v hη⟩
  have hp := congrFun h (affinePlaneCoord η hη x)
  rw [planarLarmorHiggs_apply, planarLarmorHiggs_apply,
    affinePlaneMap_affinePlaneCoord hη hx] at hp
  exact hodgeStar3_injective (smul_right_injective _ hc hp)

end GaugeRigidity

/-! ### 3. Global Planar Magnetic-Field Uniqueness, Spin Recovery, and 3D Slice Tomography -/

section PlanarUniqueness

/-- **Global uniqueness of a magnetic field on an affine plane from PNTMF scattering data**:
for $\gamma_N \ne 0$, $v \ne 0$, unit plane normal $\|\eta\| = 1$, and signed offset
$z \in \mathbb{R}$, if two magnetic fields $B_1, B_2 : \mathbb{R}^3 \to \mathbb{R}^3$ are $C^\infty$
smooth and compactly supported along `affinePlane η z` and have equal PNTMF forward matrices
$\mathcal{S}(B_1)(x, \xi) = \mathcal{S}(B_2)(x, \xi)$ for all $x \in P_{\eta, z}$ and unit tangent
directions $\xi$ ($\|\xi\| = 1$, $\langle \eta, \xi \rangle = 0$), then $B_1 = B_2$ pointwise on
`affinePlane η z`. -/
theorem eqOn_affinePlane_of_pntmfForwardMap_eq
    {γ_N v : ℝ} (hγ : γ_N ≠ 0) (hv : v ≠ 0) {η : EuclideanSpace ℝ (Fin 3)} (hη : ‖η‖ = 1) {z : ℝ}
    {B₁ B₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hB₁_smooth : IsSmoothOnAffinePlane η z B₁) (hB₂_smooth : IsSmoothOnAffinePlane η z B₂)
    (hB₁_supp : HasCompactSupportOnAffinePlane η z B₁)
    (hB₂_supp : HasCompactSupportOnAffinePlane η z B₂)
    (hS : ∀ x ∈ affinePlane η z, ∀ ξ : EuclideanSpace ℝ (Fin 3),
      ‖ξ‖ = 1 → ⟪η, ξ⟫_ℝ = 0 →
      pntmfForwardMap γ_N v B₁ x ξ = pntmfForwardMap γ_N v B₂ x ξ) :
    Set.EqOn B₁ B₂ (affinePlane η z) := by
  refine (isPlanarGaugeEquivalent_planarLarmorHiggs_iff hγ hv hη z B₁ B₂).mp ?_
  rw [isPlanarGaugeEquivalent_zero_zero_iff]
  refine eq_of_planarNonAbelianRadonTransform_zero_zero_eq
    (contDiff_planarLarmorHiggs hη hB₁_smooth) (contDiff_planarLarmorHiggs hη hB₂_smooth)
    (hasCompactSupport_planarLarmorHiggs hη hB₁_supp)
    (hasCompactSupport_planarLarmorHiggs hη hB₂_supp) fun p ξ₂ hξ₂ ↦ ?_
  rw [← pntmfForwardMap_affinePlaneMap, ← pntmfForwardMap_affinePlaneMap]
  exact hS (affinePlaneMap η hη z p) (affinePlaneMap_mem_affinePlane η hη z p)
    (planeTangentIsometry η hη ξ₂) (by rw [norm_planeTangentIsometry, hξ₂])
    (inner_self_planeTangentIsometry η hη ξ₂)

/-- Necessary-and-sufficient planar PNTMF scattering characterization: for $\gamma_N \ne 0$,
$v \ne 0$, unit plane normal $\|\eta\| = 1$, and magnetic fields $B_1, B_2$ smooth and compactly
supported on `affinePlane η z`, $\mathcal{S}(B_1)$ and $\mathcal{S}(B_2)$ agree on all unit rays in
`affinePlane η z` if and only if $B_1$ and $B_2$ agree pointwise on `affinePlane η z`. -/
theorem pntmfForwardMap_eqOn_affinePlane_iff
    {γ_N v : ℝ} (hγ : γ_N ≠ 0) (hv : v ≠ 0) {η : EuclideanSpace ℝ (Fin 3)} (hη : ‖η‖ = 1) {z : ℝ}
    {B₁ B₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hB₁_smooth : IsSmoothOnAffinePlane η z B₁) (hB₂_smooth : IsSmoothOnAffinePlane η z B₂)
    (hB₁_supp : HasCompactSupportOnAffinePlane η z B₁)
    (hB₂_supp : HasCompactSupportOnAffinePlane η z B₂) :
    (∀ x ∈ affinePlane η z, ∀ ξ : EuclideanSpace ℝ (Fin 3),
        ‖ξ‖ = 1 → ⟪η, ξ⟫_ℝ = 0 →
        pntmfForwardMap γ_N v B₁ x ξ = pntmfForwardMap γ_N v B₂ x ξ) ↔
      Set.EqOn B₁ B₂ (affinePlane η z) :=
  ⟨eqOn_affinePlane_of_pntmfForwardMap_eq hγ hv hη hB₁_smooth hB₂_smooth hB₁_supp hB₂_supp,
    fun hEq _ hx _ _ hηξ ↦ pntmfForwardMap_eq_of_eqOn_affinePlane γ_N v hη hEq hx hηξ⟩

/-- Sinogram-parameterized planar magnetic-field uniqueness: if $B_1, B_2$ are smooth and compactly
supported on `affinePlane η z` ($\|\eta\| = 1$) with $\gamma_N \ne 0$, $v \ne 0$, and equal
Radon-parameterized sinograms `pntmfPlanarForward γ_N v η hη z B₁ =
pntmfPlanarForward γ_N v η hη z B₂`, then $B_1 = B_2$ on `affinePlane η z`. -/
theorem eqOn_affinePlane_of_pntmfPlanarForward_eq
    {γ_N v : ℝ} (hγ : γ_N ≠ 0) (hv : v ≠ 0) {η : EuclideanSpace ℝ (Fin 3)} (hη : ‖η‖ = 1) {z : ℝ}
    {B₁ B₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hB₁_smooth : IsSmoothOnAffinePlane η z B₁) (hB₂_smooth : IsSmoothOnAffinePlane η z B₂)
    (hB₁_supp : HasCompactSupportOnAffinePlane η z B₁)
    (hB₂_supp : HasCompactSupportOnAffinePlane η z B₂)
    (hS : pntmfPlanarForward γ_N v η hη z B₁ = pntmfPlanarForward γ_N v η hη z B₂) :
    Set.EqOn B₁ B₂ (affinePlane η z) := by
  have hA₁_cd := contDiff_planarLarmorHiggs (γ_N := γ_N) (v := v) hη hB₁_smooth
  have hA₂_cd := contDiff_planarLarmorHiggs (γ_N := γ_N) (v := v) hη hB₂_smooth
  have hA₁_supp := hasCompactSupport_planarLarmorHiggs (γ_N := γ_N) (v := v) hη hB₁_supp
  have hA₂_supp := hasCompactSupport_planarLarmorHiggs (γ_N := γ_N) (v := v) hη hB₂_supp
  refine (isPlanarGaugeEquivalent_planarLarmorHiggs_iff hγ hv hη z B₁ B₂).mp ?_
  rw [isPlanarGaugeEquivalent_zero_zero_iff]
  refine eq_of_planarNonAbelianRadonTransform_zero_zero_eq hA₁_cd hA₂_cd hA₁_supp hA₂_supp
    fun p ξ₂ hξ₂ ↦ ?_
  let ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨perpUnit2 (-ξ₂), by rw [mem_sphere_zero_iff_norm, norm_perpUnit2, norm_neg, hξ₂]⟩
  have hperp : perpUnit2 ω.1 = ξ₂ := by
    change perpUnit2 (perpUnit2 (-ξ₂)) = ξ₂
    rw [perpUnit2_perpUnit2_eq_neg, neg_neg]
  have hsq : ξ₂.ofLp 0 ^ 2 + ξ₂.ofLp 1 ^ 2 = 1 := by
    have h1 : ‖ξ₂‖ ^ 2 = 1 := by rw [hξ₂, one_pow]
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at h1
    simpa only [Real.norm_eq_abs, sq_abs] using h1
  have hdecomp : p = ⟪p, ω.1⟫_ℝ • ω.1 + ⟪p, ξ₂⟫_ℝ • ξ₂ := by
    ext i
    fin_cases i <;>
      simp only [ω, Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
        perpUnit2_ofLp_zero, perpUnit2_ofLp_one, WithLp.ofLp_neg, Pi.neg_apply, neg_neg]
    · linear_combination -p.ofLp 0 * hsq
    · linear_combination -p.ofLp 1 * hsq
  have hshift : ∀ {A₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 3) (Fin 3) ℝ},
      Continuous A₀ → HasCompactSupport A₀ →
      planarNonAbelianRadonTransform 0 0 A₀ p ξ₂ =
        planarNonAbelianRadonTransform 0 0 A₀ (⟪p, ω.1⟫_ℝ • ω.1) (perpUnit2 ω.1) := by
    intro A₀ hA₀_c hA₀_s
    obtain ⟨R₀, _, hR₀⟩ := exists_norm_ge_eq_zero_of_hasCompactSupport hA₀_s
    have hP_c : Continuous (fun τ : ℝ ↦
        planarConnectionHiggsPotential 0 0 A₀ (⟪p, ω.1⟫_ℝ • ω.1 + τ • ξ₂, ξ₂)) := by
      simp only [planarConnectionHiggsPotential_zero_zero, pureHiggsPotential_apply]
      exact hA₀_c.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hP_s : ∀ τ : ℝ, ‖⟪p, ω.1⟫_ℝ • ω.1‖ + R₀ ≤ |τ| →
        planarConnectionHiggsPotential 0 0 A₀ (⟪p, ω.1⟫_ℝ • ω.1 + τ • ξ₂, ξ₂) = 0 := fun τ hτ ↦ by
      rw [planarConnectionHiggsPotential_zero_zero]
      exact ray_potential_eq_zero_of_norm_ge_of_norm_eq_one (A := pureHiggsPotential A₀)
        (x := ⟪p, ω.1⟫_ℝ • ω.1) hξ₂ hR₀ τ hτ
    conv_lhs => rw [hdecomp]
    rw [planarNonAbelianRadonTransform_apply,
      nonAbelianRadonTransform_shift (hasNonAbelianRadonTransform_of_ray_support hP_c hP_s)
        ⟪p, ξ₂⟫_ℝ,
      ← planarNonAbelianRadonTransform_apply, hperp]
  rw [hshift hA₁_cd.continuous hA₁_supp, hshift hA₂_cd.continuous hA₂_supp,
    ← pntmfForwardMap_affinePlaneMap, ← pntmfForwardMap_affinePlaneMap,
    ← pntmfPlanarForward_def, ← pntmfPlanarForward_def]
  exact congrFun (congrFun hS ω) ⟪p, ω.1⟫_ℝ

/-- Specialization of `eqOn_affinePlane_of_pntmfForwardMap_eq` to the physical neutron gyromagnetic
ratio `neutronGyromagneticRatio` ($\gamma_N = -1.8324 \times 10^8 \ne 0$). -/
theorem eqOn_affinePlane_of_neutron_pntmfForwardMap_eq
    {v : ℝ} (hv : v ≠ 0) {η : EuclideanSpace ℝ (Fin 3)} (hη : ‖η‖ = 1) {z : ℝ}
    {B₁ B₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hB₁_smooth : IsSmoothOnAffinePlane η z B₁) (hB₂_smooth : IsSmoothOnAffinePlane η z B₂)
    (hB₁_supp : HasCompactSupportOnAffinePlane η z B₁)
    (hB₂_supp : HasCompactSupportOnAffinePlane η z B₂)
    (hS : ∀ x ∈ affinePlane η z, ∀ ξ : EuclideanSpace ℝ (Fin 3),
      ‖ξ‖ = 1 → ⟪η, ξ⟫_ℝ = 0 →
      pntmfForwardMap neutronGyromagneticRatio v B₁ x ξ =
        pntmfForwardMap neutronGyromagneticRatio v B₂ x ξ) :
    Set.EqOn B₁ B₂ (affinePlane η z) :=
  eqOn_affinePlane_of_pntmfForwardMap_eq neutronGyromagneticRatio_ne_zero hv hη
    hB₁_smooth hB₂_smooth hB₁_supp hB₂_supp hS

/-- **Uniqueness of interior spin transport along rays on an affine plane**: under the hypotheses
of `eqOn_affinePlane_of_pntmfForwardMap_eq`, not only do $B_1$ and $B_2$ coincide on
`affinePlane η z`, their full interior Larmor spin transport matrices
$\Sigma_{B_1}(x, \xi) = \Sigma_{B_2}(x, \xi)$ coincide at every point $x \in P_{\eta, z}$ and unit
tangent direction $\xi$ ($\|\xi\| = 1$, $\langle \eta, \xi \rangle = 0$), ruling out interior
phase-wrapping ambiguity once all planar rays are measured. -/
theorem spinTransportMatrix_eq_on_affinePlane
    {γ_N v : ℝ} (hγ : γ_N ≠ 0) (hv : v ≠ 0) {η : EuclideanSpace ℝ (Fin 3)} (hη : ‖η‖ = 1) {z : ℝ}
    {B₁ B₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hB₁_smooth : IsSmoothOnAffinePlane η z B₁) (hB₂_smooth : IsSmoothOnAffinePlane η z B₂)
    (hB₁_supp : HasCompactSupportOnAffinePlane η z B₁)
    (hB₂_supp : HasCompactSupportOnAffinePlane η z B₂)
    (hS : ∀ x ∈ affinePlane η z, ∀ ξ : EuclideanSpace ℝ (Fin 3),
      ‖ξ‖ = 1 → ⟪η, ξ⟫_ℝ = 0 →
      pntmfForwardMap γ_N v B₁ x ξ = pntmfForwardMap γ_N v B₂ x ξ) :
    ∀ x ∈ affinePlane η z, ∀ ξ : EuclideanSpace ℝ (Fin 3),
      ‖ξ‖ = 1 → ⟪η, ξ⟫_ℝ = 0 →
      spinTransportMatrix γ_N v B₁ x ξ = spinTransportMatrix γ_N v B₂ x ξ := by
  have hEq := eqOn_affinePlane_of_pntmfForwardMap_eq hγ hv hη
    hB₁_smooth hB₂_smooth hB₁_supp hB₂_supp hS
  exact fun _ hx _ _ hηξ ↦ spinTransportMatrix_eq_of_eqOn_affinePlane γ_N v hη hEq hx hηξ

/-- **Global three-dimensional magnetic-field uniqueness from parallel tomographic slices**:
for $\gamma_N \ne 0$, $v \ne 0$, unit rotation axis $\|\eta\| = 1$, and globally $C^\infty$
compactly supported magnetic fields $B_1, B_2 : \mathbb{R}^3 \to \mathbb{R}^3$, if
$\mathcal{S}(B_1)(x, \xi) = \mathcal{S}(B_2)(x, \xi)$ along all rays perpendicular to $\eta$
($\|\xi\| = 1$, $\langle \eta, \xi \rangle = 0$), then $B_1 = B_2$ everywhere on $\mathbb{R}^3$. -/
theorem eq_of_pntmfForwardMap_eq_perp_axis
    {γ_N v : ℝ} (hγ : γ_N ≠ 0) (hv : v ≠ 0) {η : EuclideanSpace ℝ (Fin 3)} (hη : ‖η‖ = 1)
    {B₁ B₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hB₁_smooth : ContDiff ℝ (⊤ : ℕ∞) B₁) (hB₂_smooth : ContDiff ℝ (⊤ : ℕ∞) B₂)
    (hB₁_supp : HasCompactSupport B₁) (hB₂_supp : HasCompactSupport B₂)
    (hS : ∀ x ξ : EuclideanSpace ℝ (Fin 3),
      ‖ξ‖ = 1 → ⟪η, ξ⟫_ℝ = 0 →
      pntmfForwardMap γ_N v B₁ x ξ = pntmfForwardMap γ_N v B₂ x ξ) :
    B₁ = B₂ := by
  ext x i
  have hslice := eqOn_affinePlane_of_pntmfForwardMap_eq hγ hv hη
    (isSmoothOnAffinePlane_of_contDiff hB₁_smooth η ⟪x, η⟫_ℝ)
    (isSmoothOnAffinePlane_of_contDiff hB₂_smooth η ⟪x, η⟫_ℝ)
    (hasCompactSupportOnAffinePlane_of_hasCompactSupport hB₁_supp η ⟪x, η⟫_ℝ)
    (hasCompactSupportOnAffinePlane_of_hasCompactSupport hB₂_supp η ⟪x, η⟫_ℝ)
    (fun y _ ξ hξ hηξ ↦ hS y ξ hξ hηξ)
    (mem_affinePlane_iff.mpr rfl)
  exact congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w i) hslice

end PlanarUniqueness

/-! ### 4. Injectivity of the Gateaux Derivative on an Affine Plane -/

section LinearizedInjectivity

/-- Subtractivity of the Gateaux directional derivative `dPntmfForwardMap γ_N v B` with respect to
the perturbation field along any ray where `B`, `δB₁`, and `δB₂` are continuous with compact ray
support. -/
theorem dPntmfForwardMap_sub (γ_N v : ℝ)
    {B δB₁ δB₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x ξ : EuclideanSpace ℝ (Fin 3)} {L : ℝ}
    (hB : Continuous (fun s : ℝ ↦ B (x + s • ξ)))
    (hB_supp : ∀ s : ℝ, L ≤ |s| → B (x + s • ξ) = 0)
    (hδB₁ : Continuous (fun s : ℝ ↦ δB₁ (x + s • ξ)))
    (hδB₁_supp : ∀ s : ℝ, L ≤ |s| → δB₁ (x + s • ξ) = 0)
    (hδB₂ : Continuous (fun s : ℝ ↦ δB₂ (x + s • ξ)))
    (hδB₂_supp : ∀ s : ℝ, L ≤ |s| → δB₂ (x + s • ξ) = 0) :
    dPntmfForwardMap γ_N v B (δB₁ - δB₂) x ξ =
      dPntmfForwardMap γ_N v B δB₁ x ξ - dPntmfForwardMap γ_N v B δB₂ x ξ := by
  let toEuc : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap
  let trCLM : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
    (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℝ).toContinuousLinearMap
  have hS_cont : Continuous (fun s : ℝ ↦ spinTransportMatrix γ_N v B (x + s • ξ) ξ) :=
    continuous_iff_continuousAt.2 fun s ↦
      (hasDerivAt_spinTransportMatrix_shift (γ_N := γ_N) (v := v) hB hB_supp s).continuousAt
  have hint : ∀ {δB : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)},
      Continuous (fun s : ℝ ↦ δB (x + s • ξ)) →
      (∀ s : ℝ, L ≤ |s| → δB (x + s • ξ) = 0) →
      Integrable (fun s : ℝ ↦ WithLp.toLp 2
        ((spinTransportMatrix γ_N v B (x + s • ξ) ξ)ᵀ *ᵥ (δB (x + s • ξ)).ofLp)) volume := by
    intro δB hδB_c hδB_s
    have hc : Continuous (fun s : ℝ ↦ WithLp.toLp 2
        ((spinTransportMatrix γ_N v B (x + s • ξ) ξ)ᵀ *ᵥ (δB (x + s • ξ)).ofLp)) :=
      toEuc.continuous.comp
        ((trCLM.continuous.comp hS_cont).matrix_mulVec
          ((PiLp.continuous_ofLp 2 (fun _ ↦ ℝ)).comp hδB_c))
    exact hc.integrable_of_hasCompactSupport
      (hasCompactSupport_of_abs_ge_zero (L := L) fun s hs ↦ by simp [hδB_s s hs])
  have hsub_fn : ∀ s : ℝ, WithLp.toLp 2
        ((spinTransportMatrix γ_N v B (x + s • ξ) ξ)ᵀ *ᵥ ((δB₁ - δB₂) (x + s • ξ)).ofLp) =
      WithLp.toLp 2
        ((spinTransportMatrix γ_N v B (x + s • ξ) ξ)ᵀ *ᵥ (δB₁ (x + s • ξ)).ofLp) -
      WithLp.toLp 2
        ((spinTransportMatrix γ_N v B (x + s • ξ) ξ)ᵀ *ᵥ (δB₂ (x + s • ξ)).ofLp) := fun s ↦ by
    ext i
    simp [Matrix.mulVec_sub]
  rw [dPntmfForwardMap_def, dPntmfForwardMap_def, dPntmfForwardMap_def]
  simp_rw [hsub_fn]
  rw [integral_sub (hint hδB₁ hδB₁_supp) (hint hδB₂ hδB₂_supp),
    hodgeStar3_sub, mul_sub, smul_sub]

/-- **Injectivity of the Gateaux derivative $D\mathcal{S}_B$ on an affine plane (kernel form)**:
for $\gamma_N \ne 0$, $v \ne 0$, unit plane normal $\|\eta\| = 1$, signed offset $z \in \mathbb{R}$,
a smooth compactly supported background field $B$ on `affinePlane η z`, and a smooth compactly
supported perturbation $\delta B$ on `affinePlane η z`, if
$D\mathcal{S}_B(\delta B)(x, \xi) = 0$ for all $x \in P_{\eta, z}$ and all unit tangent directions
$\xi$ ($\|\xi\| = 1$, $\langle \eta, \xi \rangle = 0$), then $\delta B(x) = 0$ for all
$x \in P_{\eta, z}$. -/
theorem eq_zero_on_affinePlane_of_dPntmfForwardMap_eq_zero
    {γ_N v : ℝ} (hγ : γ_N ≠ 0) (hv : v ≠ 0)
    {η : EuclideanSpace ℝ (Fin 3)} (hη : ‖η‖ = 1) {z : ℝ}
    {B δB : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hB_smooth : IsSmoothOnAffinePlane η z B)
    (hB_supp : HasCompactSupportOnAffinePlane η z B)
    (hδB_smooth : IsSmoothOnAffinePlane η z δB)
    (hδB_supp : HasCompactSupportOnAffinePlane η z δB)
    (hdS : ∀ x ∈ affinePlane η z, ∀ ξ : EuclideanSpace ℝ (Fin 3),
      ‖ξ‖ = 1 → ⟪η, ξ⟫_ℝ = 0 →
      dPntmfForwardMap γ_N v B δB x ξ = 0) :
    ∀ x ∈ affinePlane η z, δB x = 0 := by
  let A₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 3) (Fin 3) ℝ :=
    planarLarmorHiggs γ_N v η hη z B
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := δB ∘ affinePlaneMap η hη z
  have hA₀_cd : ContDiff ℝ (⊤ : ℕ∞) A₀ := contDiff_planarLarmorHiggs hη hB_smooth
  have hA₀_supp : HasCompactSupport A₀ := hasCompactSupport_planarLarmorHiggs hη hB_supp
  have hF_cd : ContDiff ℝ (⊤ : ℕ∞) F :=
    (isSmoothOnAffinePlane_iff_comp_affinePlaneMap hη z δB).mp hδB_smooth
  have hF_supp : HasCompactSupport F :=
    (hasCompactSupportOnAffinePlane_iff_comp_affinePlaneMap hη z δB).mp hδB_supp
  have hc : γ_N / v ≠ 0 := div_ne_zero hγ hv
  have hF0 : F = 0 := by
    refine eq_zero_of_planarMatrixAttenuatedRayIntegral_euclidean_eq_zero (A₁ := 0) (A₂ := 0)
      contDiff_const contDiff_const hA₀_cd hF_cd
      HasCompactSupport.zero HasCompactSupport.zero hA₀_supp hF_supp
      fun p ξ₂ hξ₂ ↦ ?_
    let x : EuclideanSpace ℝ (Fin 3) := affinePlaneMap η hη z p
    let ξ : EuclideanSpace ℝ (Fin 3) := planeTangentIsometry η hη ξ₂
    have hx : x ∈ affinePlane η z := affinePlaneMap_mem_affinePlane η hη z p
    have hξ : ‖ξ‖ = 1 := by rw [norm_planeTangentIsometry, hξ₂]
    have hηξ : ⟪η, ξ⟫_ℝ = 0 := inner_self_planeTangentIsometry η hη ξ₂
    obtain ⟨hB_rc, L_B, _, hB_rs⟩ :=
      ray_cont_supp_of_affinePlane hη hB_smooth hB_supp hx hξ hηξ
    have hS_so : pntmfForwardMap γ_N v B x ξ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
      pntmfForwardMap_mem_specialOrthogonalGroup hB_rc hB_rs
    have hS_orth : (pntmfForwardMap γ_N v B x ξ)ᵀ * pntmfForwardMap γ_N v B x ξ = 1 :=
      (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp
        (Matrix.mem_specialOrthogonalGroup_iff.mp hS_so).1
    have hzero := hdS x hx ξ hξ hηξ
    rw [dPntmfForwardMap_def, smul_eq_zero] at hzero
    have hmul0 := hzero.resolve_left hc
    have hH0 : hodgeStar3 (∫ s : ℝ, WithLp.toLp 2
        ((spinTransportMatrix γ_N v B (x + s • ξ) ξ)ᵀ *ᵥ (δB (x + s • ξ)).ofLp)) = 0 := by
      have hm := congrArg ((pntmfForwardMap γ_N v B x ξ)ᵀ * ·) hmul0
      dsimp only at hm
      rwa [← mul_assoc, hS_orth, one_mul, mul_zero] at hm
    have hint_euc : ∫ s : ℝ, WithLp.toLp 2
        ((spinTransportMatrix γ_N v B (x + s • ξ) ξ)ᵀ *ᵥ (δB (x + s • ξ)).ofLp) = 0 :=
      hodgeStar3_eq_zero.mp hH0
    obtain ⟨R_A, _, hR_A⟩ := exists_norm_ge_eq_zero_of_hasCompactSupport hA₀_supp
    have hP_cont : ∀ q : EuclideanSpace ℝ (Fin 2), Continuous (fun τ : ℝ ↦
        planarConnectionHiggsPotential 0 0 A₀ (q + τ • ξ₂, ξ₂)) := fun q ↦ by
      simp only [planarConnectionHiggsPotential_zero_zero, pureHiggsPotential_apply]
      exact hA₀_cd.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hP_skew : ∀ q : EuclideanSpace ℝ (Fin 2), ∀ τ : ℝ,
        (planarConnectionHiggsPotential 0 0 A₀ (q + τ • ξ₂, ξ₂))ᵀ =
          -planarConnectionHiggsPotential 0 0 A₀ (q + τ • ξ₂, ξ₂) := fun q τ ↦ by
      simp [A₀, planarLarmorHiggs_apply, Matrix.transpose_smul, transpose_hodgeStar3,
        smul_neg]
    have hP_supp : ∀ τ : ℝ, ‖p‖ + R_A ≤ |τ| →
        planarConnectionHiggsPotential 0 0 A₀ (p + τ • ξ₂, ξ₂) = 0 := fun τ hτ ↦ by
      rw [planarConnectionHiggsPotential_zero_zero]
      exact ray_potential_eq_zero_of_norm_ge_of_norm_eq_one (A := pureHiggsPotential A₀)
        (x := p) hξ₂ hR_A τ hτ
    have hintegrand : (fun s : ℝ ↦
        (rayFundamentalMatrix (planarConnectionHiggsPotential 0 0 A₀) (p + s • ξ₂) ξ₂)⁻¹ *ᵥ
          (F (p + s • ξ₂)).ofLp) =
        fun s : ℝ ↦ (spinTransportMatrix γ_N v B (x + s • ξ) ξ)ᵀ *ᵥ (δB (x + s • ξ)).ofLp := by
      ext s i
      have hhas_s : HasRayFundamentalMatrix (planarConnectionHiggsPotential 0 0 A₀)
          (p + s • ξ₂) ξ₂ :=
        hasRayFundamentalMatrix_shift_of_ray_support (hP_cont p) hP_supp s
      have hinv_s : (rayFundamentalMatrix (planarConnectionHiggsPotential 0 0 A₀)
          (p + s • ξ₂) ξ₂)⁻¹ =
          (rayFundamentalMatrix (planarConnectionHiggsPotential 0 0 A₀) (p + s • ξ₂) ξ₂)ᵀ :=
        (rayFundamentalMatrix_mem_specialOrthogonalGroup (hP_cont (p + s • ξ₂))
          (hP_skew (p + s • ξ₂)) hhas_s).2
      have hrfm_s : rayFundamentalMatrix (planarConnectionHiggsPotential 0 0 A₀)
          (p + s • ξ₂) ξ₂ = spinTransportMatrix γ_N v B (x + s • ξ) ξ := by
        rw [← planarRayFundamentalMatrix_apply,
          ← spinTransportMatrix_affinePlaneMap γ_N v η hη z B (p + s • ξ₂) ξ₂,
          affinePlaneMap_add_smul]
      have hF_s : F (p + s • ξ₂) = δB (x + s • ξ) := by
        simp only [F, Function.comp_apply, affinePlaneMap_add_smul, x, ξ]
      rw [hinv_s, hrfm_s, hF_s]
    rw [planarMatrixAttenuatedRayIntegral_apply, matrixAttenuatedRayIntegral_apply, hintegrand]
    have hequiv := (EuclideanSpace.equiv (Fin 3) ℝ).integral_comp_comm (μ := volume)
      (fun s : ℝ ↦ WithLp.toLp 2
        ((spinTransportMatrix γ_N v B (x + s • ξ) ξ)ᵀ *ᵥ (δB (x + s • ξ)).ofLp))
    rw [hint_euc, map_zero] at hequiv
    exact hequiv
  intro x hx
  rw [← affinePlaneMap_affinePlaneCoord hη hx]
  exact congrFun hF0 (affinePlaneCoord η hη x)

/-- **Injectivity of the Gateaux derivative $D\mathcal{S}_B$ on an affine plane (equality form)**:
for $\gamma_N \ne 0$, $v \ne 0$, unit plane normal $\|\eta\| = 1$, signed offset $z \in \mathbb{R}$,
a smooth compactly supported background field $B$ on `affinePlane η z`, and smooth compactly
supported perturbations $\delta B_1, \delta B_2$ on `affinePlane η z`, if
$D\mathcal{S}_B(\delta B_1)(x, \xi) = D\mathcal{S}_B(\delta B_2)(x, \xi)$ along all unit rays in
`affinePlane η z`, then $\delta B_1 = \delta B_2$ pointwise on `affinePlane η z`. -/
theorem eqOn_affinePlane_of_dPntmfForwardMap_eq
    {γ_N v : ℝ} (hγ : γ_N ≠ 0) (hv : v ≠ 0) {η : EuclideanSpace ℝ (Fin 3)} (hη : ‖η‖ = 1) {z : ℝ}
    {B δB₁ δB₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hB_smooth : IsSmoothOnAffinePlane η z B) (hB_supp : HasCompactSupportOnAffinePlane η z B)
    (hδB₁_smooth : IsSmoothOnAffinePlane η z δB₁) (hδB₂_smooth : IsSmoothOnAffinePlane η z δB₂)
    (hδB₁_supp : HasCompactSupportOnAffinePlane η z δB₁)
    (hδB₂_supp : HasCompactSupportOnAffinePlane η z δB₂)
    (hdS : ∀ x ∈ affinePlane η z, ∀ ξ : EuclideanSpace ℝ (Fin 3),
      ‖ξ‖ = 1 → ⟪η, ξ⟫_ℝ = 0 →
      dPntmfForwardMap γ_N v B δB₁ x ξ = dPntmfForwardMap γ_N v B δB₂ x ξ) :
    Set.EqOn δB₁ δB₂ (affinePlane η z) := by
  have hsub_smooth : IsSmoothOnAffinePlane η z (δB₁ - δB₂) := by
    rw [isSmoothOnAffinePlane_iff_comp_affinePlaneMap hη z]
    exact ((isSmoothOnAffinePlane_iff_comp_affinePlaneMap hη z δB₁).mp hδB₁_smooth).sub
      ((isSmoothOnAffinePlane_iff_comp_affinePlaneMap hη z δB₂).mp hδB₂_smooth)
  have hsub_supp : HasCompactSupportOnAffinePlane η z (δB₁ - δB₂) := by
    rw [hasCompactSupportOnAffinePlane_iff_comp_affinePlaneMap hη z]
    exact ((hasCompactSupportOnAffinePlane_iff_comp_affinePlaneMap hη z δB₁).mp hδB₁_supp).sub
      ((hasCompactSupportOnAffinePlane_iff_comp_affinePlaneMap hη z δB₂).mp hδB₂_supp)
  have hzero := eq_zero_on_affinePlane_of_dPntmfForwardMap_eq_zero hγ hv hη
    hB_smooth hB_supp hsub_smooth hsub_supp fun x hx ξ hξ hηξ ↦ by
      obtain ⟨hB_c, L_B, _, hB_s⟩ := ray_cont_supp_of_affinePlane hη hB_smooth hB_supp hx hξ hηξ
      obtain ⟨h1_c, L₁, _, h1_s⟩ := ray_cont_supp_of_affinePlane hη hδB₁_smooth hδB₁_supp hx hξ hηξ
      obtain ⟨h2_c, L₂, _, h2_s⟩ := ray_cont_supp_of_affinePlane hη hδB₂_smooth hδB₂_supp hx hξ hηξ
      let L : ℝ := max L_B (max L₁ L₂)
      rw [dPntmfForwardMap_sub γ_N v hB_c
          (fun s hs ↦ hB_s s ((le_max_left _ _).trans hs)) h1_c
          (fun s hs ↦ h1_s s (((le_max_left _ _).trans (le_max_right _ _)).trans hs)) h2_c
          (fun s hs ↦ h2_s s (((le_max_right _ _).trans (le_max_right _ _)).trans hs)),
        hdS x hx ξ hξ hηξ, sub_self]
  intro x hx
  exact sub_eq_zero.mp (hzero x hx)

end LinearizedInjectivity

/-! ### 5. Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

/-- **Joint intended-domain non-vacuity witness for planar PNTMF uniqueness and linearized
injectivity**: at the physical neutron gyromagnetic ratio `neutronGyromagneticRatio`
($\gamma_N = -1.8324 \times 10^8$) and neutron speed $v = 790\ \mathrm{m/s}$, for every unit plane
normal $\|\eta\| = 1$ and signed offset $z \in \mathbb{R}$, there exists a globally $C^\infty$
compactly supported magnetic field $B : \mathbb{R}^3 \to \mathbb{R}^3$ that simultaneously:
1. is globally smooth (`ContDiff ℝ (⊤ : ℕ∞) B`) and compactly supported (`HasCompactSupport B`),
2. is smooth and compactly supported on `affinePlane η z`,
3. has non-commuting Hodge star matrices $H(B(x_1))$ and $H(B(x_2))$ at two points
   $x_1, x_2 \in P_{\eta, z}$ (genuinely non-Abelian $\mathfrak{so}(3)$ Larmor generators),
4. generates nontrivial PNTMF scattering data $\mathcal{S}(B)(x, \xi) \ne I_3$ on a unit ray in
   `affinePlane η z`, and
5. is uniquely determined on `affinePlane η z` by its planar PNTMF scattering data while having a
   trivial planar kernel for its Gateaux derivative $D\mathcal{S}_B$. -/
theorem exists_nonAbelian_pntmf_intended_domain_witness
    {η : EuclideanSpace ℝ (Fin 3)} (hη : ‖η‖ = 1) (z : ℝ) :
    ∃ B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ (⊤ : ℕ∞) B ∧ HasCompactSupport B ∧
      IsSmoothOnAffinePlane η z B ∧ HasCompactSupportOnAffinePlane η z B ∧
      (∃ x₁ ∈ affinePlane η z, ∃ x₂ ∈ affinePlane η z,
        hodgeStar3 (B x₁) * hodgeStar3 (B x₂) ≠
          hodgeStar3 (B x₂) * hodgeStar3 (B x₁)) ∧
      (∃ x ∈ affinePlane η z, ∃ ξ : EuclideanSpace ℝ (Fin 3),
        ‖ξ‖ = 1 ∧ ⟪η, ξ⟫_ℝ = 0 ∧ pntmfForwardMap neutronGyromagneticRatio 790 B x ξ ≠ 1) ∧
      (∀ B' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        IsSmoothOnAffinePlane η z B' → HasCompactSupportOnAffinePlane η z B' →
        (∀ x ∈ affinePlane η z, ∀ ξ : EuclideanSpace ℝ (Fin 3),
          ‖ξ‖ = 1 → ⟪η, ξ⟫_ℝ = 0 →
          pntmfForwardMap neutronGyromagneticRatio 790 B' x ξ =
            pntmfForwardMap neutronGyromagneticRatio 790 B x ξ) →
        Set.EqOn B' B (affinePlane η z)) ∧
      (∀ δB : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        IsSmoothOnAffinePlane η z δB → HasCompactSupportOnAffinePlane η z δB →
        (∀ x ∈ affinePlane η z, ∀ ξ : EuclideanSpace ℝ (Fin 3),
          ‖ξ‖ = 1 → ⟪η, ξ⟫_ℝ = 0 →
          dPntmfForwardMap neutronGyromagneticRatio 790 B δB x ξ = 0) →
        ∀ x ∈ affinePlane η z, δB x = 0) := by
  obtain ⟨B, x₁, x₂, hB_cd, hB_supp, hB_pl_smooth, hB_pl_supp, hx₁, hx₂, hnoncomm⟩ :=
    exists_contDiff_hasCompactSupport_noncomm_hodgeStar3_on_affinePlane hη z
  have hv : (790 : ℝ) ≠ 0 := by norm_num
  have hS_nontriv : ∃ x ∈ affinePlane η z, ∃ ξ : EuclideanSpace ℝ (Fin 3),
      ‖ξ‖ = 1 ∧ ⟪η, ξ⟫_ℝ = 0 ∧ pntmfForwardMap neutronGyromagneticRatio 790 B x ξ ≠ 1 := by
    by_contra htriv
    push Not at htriv
    have hB0 : Set.EqOn B 0 (affinePlane η z) :=
      eqOn_affinePlane_of_neutron_pntmfForwardMap_eq hv hη hB_pl_smooth
        (isSmoothOnAffinePlane_of_contDiff contDiff_const η z) hB_pl_supp
        (hasCompactSupportOnAffinePlane_of_hasCompactSupport HasCompactSupport.zero η z)
        fun x hx ξ hξ hηξ ↦ by rw [htriv x hx ξ hξ hηξ, pntmfForwardMap_zero]
    have hBx₁ : B x₁ = 0 := hB0 hx₁
    exact hnoncomm (by simp [hBx₁])
  refine ⟨B, hB_cd, hB_supp, hB_pl_smooth, hB_pl_supp, ⟨x₁, hx₁, x₂, hx₂, hnoncomm⟩,
    hS_nontriv,
    fun B' hB'_sm hB'_sp hS' ↦ eqOn_affinePlane_of_neutron_pntmfForwardMap_eq hv hη
      hB'_sm hB_pl_smooth hB'_sp hB_pl_supp hS',
    fun δB hδB_sm hδB_sp hdS ↦ eq_zero_on_affinePlane_of_dPntmfForwardMap_eq_zero
      neutronGyromagneticRatio_ne_zero hv hη hB_pl_smooth hB_pl_supp hδB_sm hδB_sp hdS⟩

end NonVacuityWitness

end Papers.arxiv_1903_10884
