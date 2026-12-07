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
public import Papers.arxiv_1903_10884.LarmorTransport

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Nonlinearity of the PNTMF Forward Operator, Non-Convexity, and Modified Newton–Kantorovich Method

Formalizes Sections 9–10 of `arXiv:1903.10884v2` (`neutronSpin.tex`)
(Section 9, Figure 5, Figure 6,
Figure 9, Section 10, Eq. (18),
Eq. (19), Eq. (20), Algorithm 1).

## Main declarations (`namespace Papers.arxiv_1903_10884`)

- **Nonlinearity**: `pntmfForwardMap_smul_ne_smul`, `pntmfForwardMap_smul_ne`,
  `pntmfForwardMap_add_ne_add`, `pntmfForwardMap_add_ne`, `pntmfForwardMap_200_smul_ne_50_add_150`,
  `exists_contDiff_hasCompactSupport_centered_pntmfForwardMap_nonlinear`,
  `exists_contDiff_hasCompactSupport_centered_pntmfForwardMap_nonlinear_790`.
- **Squared residual & non-convexity**: `matrixFrobNormSq`,
  `matrixFrobNormSq_sub_rodriguesRotation`, `planarSinogramResidualSq`,
  `planarSinogramResidualSq_nonneg`, `planarSinogramResidualSq_self`,
  `matrixFrobNormSq_pntmfForwardMap_smul_sub`, `pntmfPlanarForward_unidirectional`,
  `matrixFrobNormSq_pntmfForwardMap_smul_sub_on_affinePlane`,
  `planarSinogramResidualSq_smul_eq_integral`, `integrable_planarSinogramResidualSq_smul`,
  `continuous_realRadonTransform_of_continuous_hasCompactSupport`,
  `planarSinogramResidualSq_smul_le`, `not_convexOn_singleRayResidualSq`,
  `hasDerivAt_singleRayResidualSq`, `exists_spuriousCriticalPoint_singleRayResidualSq`,
  `not_convexOn_planarSinogramResidualSq`.
- **MNKM & phase wrapping**: `mnkmStep`, `dampedMNKMStep`, `dampedMNKMIterate`,
  `quadraticLineSearchMinimizer`, `eq_quadratic_vertex_of_eval_three`,
  `isMinOn_quadraticLineSearchMinimizer`, `existsUnique_quadratic_of_three_points`,
  `hodgeStar3_eq_sub_one_iff_of_mem_specialOrthogonalGroup`, `symm_eq_of_hodgeStar3_eq_sub`,
  `mul_hodgeStar3_eq_sub_iff_of_mem_specialOrthogonalGroup`,
  `exists_hodgeStar3_eq_sub_ne_of_mem_specialOrthogonalGroup`,
  `dPntmfForwardMap_zero_eq_sub_self_iff`, `dPntmfForwardMap_eq_sub_iff`,
  `add_transpose_eq_of_dPntmfForwardMap_zero_eq_sub`, `IsCyclicRadonMNKMUpdate`,
  `eqOn_affinePlane_of_isCyclicRadonMNKMUpdate`, `isCyclicRadonMNKMUpdate_self`,
  `eqOn_affinePlane_zero_of_isCyclicRadonMNKMUpdate_self`, `rodriguesRotation_pi_isSymm`,
  `abs_realRadonTransform_firstIterate_sub_le`,
  `exists_contDiff_hasCompactSupport_phaseWrapping_mnkm_zero_update`.

## Source correspondence

Read against `arXiv:1903.10884v2` (`neutronSpin.tex`) Abstract (line 74), Section 9
(lines 473–499), and Section 10 (lines 500–608).

-/

public section

noncomputable section

namespace Papers.arxiv_1903_10884

open MeasureTheory Set Filter
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

/-! ### 1. Section 9: Nonlinearity of `pntmfForwardMap` -/

section ForwardNonlinearity

private lemma smul_notMem_specialOrthogonalGroup_of_mem {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) {α : ℝ} (hα : α ≠ 1) :
    α • M ∉ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  intro hsmul
  have hdetS : (α • M).det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp hsmul).2
  rw [Matrix.det_smul, Fintype.card_fin, (Matrix.mem_specialOrthogonalGroup_iff.mp hM).2,
    mul_one] at hdetS
  have hpos : 0 < α ^ 2 + α + 1 := by nlinarith [sq_nonneg (2 * α + 1)]
  have hfac : (α - 1) * (α ^ 2 + α + 1) = 0 := by
    linarith [show α ^ 3 - 1 = (α - 1) * (α ^ 2 + α + 1) by ring]
  exact hα (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpos.ne'))

private lemma add_notMem_specialOrthogonalGroup_of_mem {M₁ M₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (h₁ : M₁ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (h₂ : M₂ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    M₁ + M₂ ∉ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  intro h₃
  have h1_orth := (Matrix.mem_specialOrthogonalGroup_iff.mp h₁).1
  have h1t : M₁ᵀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨Unitary.star_mem h1_orth,
      by rw [Matrix.det_transpose, (Matrix.mem_specialOrthogonalGroup_iff.mp h₁).2]⟩
  let U : Matrix (Fin 3) (Fin 3) ℝ := M₁ᵀ * M₂
  let V : Matrix (Fin 3) (Fin 3) ℝ := M₁ᵀ * (M₁ + M₂)
  have hU_so : U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := Submonoid.mul_mem _ h1t h₂
  have hV_so : V ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := Submonoid.mul_mem _ h1t h₃
  have hM1tM1 : M₁ᵀ * M₁ = 1 := Unitary.star_mul_self_of_mem h1_orth
  have hV_eq : V = 1 + U := by simp only [V, U, mul_add, hM1tM1]
  have hUtU : Uᵀ * U = 1 :=
    Unitary.star_mul_self_of_mem (Matrix.mem_specialOrthogonalGroup_iff.mp hU_so).1
  have hUUt : U * Uᵀ = 1 :=
    Unitary.mul_star_self_of_mem (Matrix.mem_specialOrthogonalGroup_iff.mp hU_so).1
  have hVtV : Vᵀ * V = 1 :=
    Unitary.star_mul_self_of_mem (Matrix.mem_specialOrthogonalGroup_iff.mp hV_so).1
  rw [hV_eq, Matrix.transpose_add, Matrix.transpose_one, add_mul, mul_add, mul_add,
    one_mul, mul_one, one_mul, hUtU] at hVtV
  have hUt : Uᵀ = -1 - U := by
    have hsum : U + Uᵀ = -1 := by
      have h0 : 1 + U + (Uᵀ + 1) = 1 := by simpa only [add_assoc] using hVtV
      calc U + Uᵀ = (1 + U + (Uᵀ + 1)) - (2 : ℝ) • 1 := by ext i j; simp; ring
        _ = 1 - (2 : ℝ) • 1 := by rw [h0]
        _ = -1 := by ext i j; simp; ring
    calc Uᵀ = (U + Uᵀ) - U := by abel
      _ = -1 - U := by rw [hsum]
  have hquad : U ^ 2 + U + 1 = 0 := by
    have hmul : U * (-1 - U) = 1 := by simpa [hUt] using hUUt
    calc U ^ 2 + U + 1 = -((-U - U ^ 2) - 1) := by abel
      _ = -(1 - 1) := by rw [show -U - U ^ 2 = U * (-1 - U) by noncomm_ring, hmul]
      _ = 0 := by simp
  have hprod : (U - 1) * (U + (2 : ℝ) • 1) = (-3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    have hexp : (U - 1) * (U + (2 : ℝ) • 1) = (U ^ 2 + U + 1) - (3 : ℝ) • 1 := by
      rw [sub_mul, mul_add, mul_add, ← pow_two, Matrix.mul_smul, mul_one, one_mul, one_mul]
      ext i j; simp; ring
    rw [hexp, hquad, zero_sub, neg_smul]
  have hdet_prod : (U - 1).det * (U + (2 : ℝ) • 1).det = (-27 : ℝ) := by
    rw [← Matrix.det_mul, hprod, Matrix.det_smul, Fintype.card_fin, Matrix.det_one]; norm_num
  have hdet_zero : (U - 1).det = 0 := by
    have hfac : U - 1 = U * (1 - U)ᵀ := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, mul_sub, mul_one, hUUt]
    have hd : (U - 1).det = -(U - 1).det := by
      conv_lhs => rw [hfac]
      rw [Matrix.det_mul, Matrix.det_transpose, (Matrix.mem_specialOrthogonalGroup_iff.mp hU_so).2,
        one_mul, show (1 - U : Matrix (Fin 3) (Fin 3) ℝ) = -(U - 1) by abel,
        Matrix.det_neg, Fintype.card_fin]
      ring
    linarith
  rw [hdet_zero, zero_mul] at hdet_prod; norm_num at hdet_prod

/-- **Universal failure of scaling homogeneity (Section 9).** For continuous
compactly supported `B`, unit ray `(x, ξ)` (`‖ξ‖ = 1`), `γ_N, v : ℝ`, and `α ≠ 1`,
`pntmfForwardMap γ_N v (α • B) x ξ ≠ α • pntmfForwardMap γ_N v B x ξ`. -/
theorem pntmfForwardMap_smul_ne_smul (γ_N v : ℝ)
    {B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hB : Continuous B) (hB_supp : HasCompactSupport B)
    (x : EuclideanSpace ℝ (Fin 3)) {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ‖ξ‖ = 1)
    {α : ℝ} (hα : α ≠ 1) :
    pntmfForwardMap γ_N v (α • B) x ξ ≠ α • pntmfForwardMap γ_N v B x ξ := by
  have h1 := pntmfForwardMap_mem_specialOrthogonalGroup_of_hasCompactSupport (γ_N := γ_N) (v := v)
    (hB.const_smul α) hB_supp.smul_left hξ (x := x)
  have h2 := pntmfForwardMap_mem_specialOrthogonalGroup_of_hasCompactSupport (γ_N := γ_N) (v := v)
    hB hB_supp hξ (x := x)
  exact fun heq ↦ smul_notMem_specialOrthogonalGroup_of_mem h2 hα (heq ▸ h1)

/-- Function-level failure of scaling homogeneity for `pntmfForwardMap`. -/
theorem pntmfForwardMap_smul_ne (γ_N v : ℝ)
    {B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hB : Continuous B) (hB_supp : HasCompactSupport B) {α : ℝ} (hα : α ≠ 1) :
    pntmfForwardMap γ_N v (α • B) ≠ α • pntmfForwardMap γ_N v B := fun heq ↦
  pntmfForwardMap_smul_ne_smul γ_N v hB hB_supp 0 (by simp) hα
    (congrFun (congrFun heq 0) (EuclideanSpace.single 0 1))

/-- **Universal failure of superposition (Section 9).** For continuous
compactly supported `B₁, B₂`, `γ_N, v : ℝ`, and unit ray `(x, ξ)` (`‖ξ‖ = 1`),
`pntmfForwardMap γ_N v (B₁ + B₂) x ξ ≠ pntmfForwardMap γ_N v B₁ x ξ +
pntmfForwardMap γ_N v B₂ x ξ`. -/
theorem pntmfForwardMap_add_ne_add (γ_N v : ℝ)
    {B₁ B₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hB₁ : Continuous B₁) (hB₁_supp : HasCompactSupport B₁)
    (hB₂ : Continuous B₂) (hB₂_supp : HasCompactSupport B₂)
    (x : EuclideanSpace ℝ (Fin 3)) {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ‖ξ‖ = 1) :
    pntmfForwardMap γ_N v (B₁ + B₂) x ξ ≠
      pntmfForwardMap γ_N v B₁ x ξ + pntmfForwardMap γ_N v B₂ x ξ := by
  have h12 := pntmfForwardMap_mem_specialOrthogonalGroup_of_hasCompactSupport (γ_N := γ_N) (v := v)
    (hB₁.add hB₂) (hB₁_supp.add hB₂_supp) hξ (x := x)
  have h1 := pntmfForwardMap_mem_specialOrthogonalGroup_of_hasCompactSupport (γ_N := γ_N) (v := v)
    hB₁ hB₁_supp hξ (x := x)
  have h2 := pntmfForwardMap_mem_specialOrthogonalGroup_of_hasCompactSupport (γ_N := γ_N) (v := v)
    hB₂ hB₂_supp hξ (x := x)
  exact fun heq ↦ add_notMem_specialOrthogonalGroup_of_mem h1 h2 (heq ▸ h12)

/-- Function-level failure of superposition for `pntmfForwardMap`. -/
theorem pntmfForwardMap_add_ne (γ_N v : ℝ)
    {B₁ B₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hB₁ : Continuous B₁) (hB₁_supp : HasCompactSupport B₁)
    (hB₂ : Continuous B₂) (hB₂_supp : HasCompactSupport B₂) :
    pntmfForwardMap γ_N v (B₁ + B₂) ≠ pntmfForwardMap γ_N v B₁ + pntmfForwardMap γ_N v B₂ :=
  fun heq ↦ pntmfForwardMap_add_ne_add γ_N v hB₁ hB₁_supp hB₂ hB₂_supp 0 (by simp)
    (congrFun (congrFun heq 0) (EuclideanSpace.single 0 1))

/-- Non-superposition for `(50 : ℝ) • B` and `(150 : ℝ) • B` versus `(200 : ℝ) • B`
(Figure 5, Figure 6). -/
theorem pntmfForwardMap_200_smul_ne_50_add_150 (γ_N v : ℝ)
    {B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hB : Continuous B) (hB_supp : HasCompactSupport B) :
    pntmfForwardMap γ_N v ((200 : ℝ) • B) ≠
      pntmfForwardMap γ_N v ((50 : ℝ) • B) + pntmfForwardMap γ_N v ((150 : ℝ) • B) ∧
      ∀ (x : EuclideanSpace ℝ (Fin 3)) {ξ : EuclideanSpace ℝ (Fin 3)}, ‖ξ‖ = 1 →
        pntmfForwardMap γ_N v ((200 : ℝ) • B) x ξ ≠
          pntmfForwardMap γ_N v ((50 : ℝ) • B) x ξ +
            pntmfForwardMap γ_N v ((150 : ℝ) • B) x ξ := by
  have hsum : (200 : ℝ) • B = (50 : ℝ) • B + (150 : ℝ) • B := by
    ext y i; simp only [Pi.smul_apply, Pi.add_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  rw [hsum]
  exact ⟨pntmfForwardMap_add_ne γ_N v (hB.const_smul 50) hB_supp.smul_left
    (hB.const_smul 150) hB_supp.smul_left,
    fun x _ hξ ↦ pntmfForwardMap_add_ne_add γ_N v (hB.const_smul 50) hB_supp.smul_left
      (hB.const_smul 150) hB_supp.smul_left x hξ⟩

private lemma integral_Icc_one_le_of_bump {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_supp : HasCompactSupport f) (hf_nn : ∀ t, 0 ≤ f t)
    (hf_one : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 1 ≤ f t) : 0 < ∫ t : ℝ, f t := by
  have hf_int : Integrable f volume := hf_cont.integrable_of_hasCompactSupport hf_supp
  let ind : ℝ → ℝ := Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ ↦ (1 : ℝ))
  have hind_int : Integrable ind volume := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
  have hle : ∀ t : ℝ, ind t ≤ f t := fun t ↦ by
    by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
    · simpa [ind, Set.indicator_of_mem ht] using hf_one t ht
    · simpa [ind, Set.indicator_of_notMem ht] using hf_nn t
  have hind_val : ∫ t : ℝ, ind t = 2 := by
    simp only [ind, integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    norm_num
  linarith [integral_mono hind_int hf_int hle]

private lemma rodriguesRotation_e2_zero_zero (ϕ : ℝ) :
    rodriguesRotation (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ϕ 0 0 = Real.cos ϕ := by
  let k : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hk_val : k 0 = 0 ∧ k 1 = 0 ∧ k 2 = 1 := by simp [k]
  have hH200 : (hodgeStar3 k ^ 2) 0 0 = -1 := by
    rw [pow_two, Matrix.mul_apply, Fin.sum_univ_three, hodgeStar3_eq_of]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      hk_val.1, hk_val.2.1, hk_val.2.2]
    norm_num
  rw [rodriguesRotation_def, Matrix.add_apply, Matrix.add_apply, Matrix.one_apply_eq,
    Matrix.smul_apply, Matrix.smul_apply, hodgeStar3_apply_same, hH200, smul_eq_mul,
    smul_eq_mul]
  ring

/-- **Genuine precession nonlinearity of $B \mapsto \mathcal{S}(B) - I_3$.** For nonzero
`γ_N, v : ℝ`, there exist a globally $C^\infty$ compactly supported field `B` and unit ray `(x, ξ)`
with `B x ≠ 0` where both scaling homogeneity and superposition fail for
`B ↦ pntmfForwardMap γ_N v B x ξ - 1`. -/
theorem exists_contDiff_hasCompactSupport_centered_pntmfForwardMap_nonlinear
    {γ_N v : ℝ} (hγ : γ_N ≠ 0) (hv : v ≠ 0) :
    ∃ (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (x ξ : EuclideanSpace ℝ (Fin 3)),
      ContDiff ℝ (⊤ : ℕ∞) B ∧ HasCompactSupport B ∧ ‖ξ‖ = 1 ∧ B x ≠ 0 ∧
      pntmfForwardMap γ_N v ((2 : ℝ) • B) x ξ - 1 ≠
        (2 : ℝ) • (pntmfForwardMap γ_N v B x ξ - 1) ∧
      pntmfForwardMap γ_N v ((50 : ℝ) • B + (150 : ℝ) • B) x ξ - 1 ≠
        (pntmfForwardMap γ_N v ((50 : ℝ) • B) x ξ - 1) +
          (pntmfForwardMap γ_N v ((150 : ℝ) • B) x ξ - 1) := by
  let ξ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let k : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have hξ : ‖ξ‖ = 1 := by simp [ξ]
  have hk : ‖k‖ = 1 := by simp [k]
  have hk_ne : k ≠ 0 := fun h ↦ by rw [h, norm_zero] at hk; norm_num at hk
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let I : ℝ := ∫ s : ℝ, (b (0 + s • ξ) : ℝ)
  have hI_pos : 0 < I := integral_Icc_one_le_of_bump
    (b.continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))
    (HasCompactSupport.intro (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) fun s hs ↦ by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
      refine b.zero_of_le_dist ?_
      rw [dist_zero_right, zero_add, norm_smul, Real.norm_eq_abs, hξ, mul_one]
      rcases hs with h | h <;> [exact (by linarith : (2 : ℝ) ≤ -s).trans (neg_le_abs s);
        exact h.le.trans (le_abs_self s)])
    (fun s ↦ b.nonneg) (fun s hs ↦ by
      have hm : (0 + s • ξ : EuclideanSpace ℝ (Fin 3)) ∈ Metric.closedBall 0 b.rIn := by
        rw [Metric.mem_closedBall, dist_zero_right, zero_add, norm_smul, Real.norm_eq_abs, hξ,
          mul_one]
        exact abs_le.mpr hs
      rw [b.one_of_mem_closedBall hm])
  have hγv : γ_N / v ≠ 0 := div_ne_zero hγ hv
  let c : ℝ := (Real.pi / 100) / ((γ_N / v) * I)
  have hc_ne : c ≠ 0 := div_ne_zero (div_ne_zero Real.pi_ne_zero (by norm_num))
    (mul_ne_zero hγv hI_pos.ne')
  let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ c * b y
  let B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y ↦ φ y • k
  have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ := contDiff_const.mul (b.contDiff (n := (⊤ : ℕ∞)))
  have hφ_supp : HasCompactSupport φ := b.hasCompactSupport.comp_left (mul_zero c)
  have hB0 : B 0 ≠ 0 := by
    have hb0 : (b 0 : ℝ) = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
    change (c * b 0) • k ≠ 0
    rw [hb0, mul_one]
    exact smul_ne_zero hc_ne hk_ne
  have hS_scale : ∀ a : ℝ, pntmfForwardMap γ_N v (a • B) 0 ξ =
      rodriguesRotation k (a * (Real.pi / 100)) := fun a ↦ by
    have hsm : a • B = fun y ↦ (a * φ y) • k := by
      ext y i; simp only [Pi.smul_apply, B, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hsm, pntmfForwardMap_eq_rodriguesRotation (φ := fun y ↦ a * φ y) hk
      (continuous_const.mul hφ_smooth.continuous) (hφ_supp.comp_left (mul_zero a)) hξ]
    congr 1; simp only [φ]
    rw [show (fun s : ℝ ↦ a * (c * b (0 + s • ξ))) = fun s : ℝ ↦ (a * c) * b (0 + s • ξ) from
      funext fun _ ↦ (mul_assoc _ _ _).symm, integral_const_mul]
    change (γ_N / v) * (a * c * I) = a * (Real.pi / 100)
    dsimp only [c]; field_simp [hγv, hI_pos.ne']
  refine ⟨B, 0, ξ, hφ_smooth.smul contDiff_const, hφ_supp.smul_right, hξ, hB0, ?_, ?_⟩
  · intro heq
    have h00 := congrFun (congrFun heq 0) 0
    have h1 := hS_scale 1; rw [one_smul, one_mul] at h1
    rw [hS_scale 2, h1] at h00
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, k,
      rodriguesRotation_e2_zero_zero] at h00
    have hcos : 2 * Real.cos (Real.pi / 100) * (Real.cos (Real.pi / 100) - 1) = 0 := by
      linarith [h00, Real.cos_two_mul (Real.pi / 100)]
    have hpos : 0 < Real.cos (Real.pi / 100) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hlt : Real.cos (Real.pi / 100) < 1 := by
      simpa only [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
    rcases mul_eq_zero.mp hcos with h | h <;> linarith
  · rw [show (50 : ℝ) • B + (150 : ℝ) • B = (200 : ℝ) • B by
      ext y i; simp only [Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring]
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    rw [hS_scale 200, hS_scale 50, hS_scale 150] at h00
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_eq, k,
      rodriguesRotation_e2_zero_zero] at h00
    rw [show (200 : ℝ) * (Real.pi / 100) = 2 * Real.pi by ring,
      show (50 : ℝ) * (Real.pi / 100) = Real.pi / 2 by ring,
      show (150 : ℝ) * (Real.pi / 100) = Real.pi / 2 + Real.pi by ring,
      Real.cos_two_pi, Real.cos_add_pi, Real.cos_pi_div_two] at h00
    norm_num at h00

/-- Physical-parameter specialization at `γ_N = neutronGyromagneticRatio` and `v = 790`. -/
theorem exists_contDiff_hasCompactSupport_centered_pntmfForwardMap_nonlinear_790 :
    ∃ (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (x ξ : EuclideanSpace ℝ (Fin 3)),
      ContDiff ℝ (⊤ : ℕ∞) B ∧ HasCompactSupport B ∧ ‖ξ‖ = 1 ∧ B x ≠ 0 ∧
      pntmfForwardMap neutronGyromagneticRatio 790 ((2 : ℝ) • B) x ξ - 1 ≠
        (2 : ℝ) • (pntmfForwardMap neutronGyromagneticRatio 790 B x ξ - 1) ∧
      pntmfForwardMap neutronGyromagneticRatio 790 ((50 : ℝ) • B + (150 : ℝ) • B) x ξ - 1 ≠
        (pntmfForwardMap neutronGyromagneticRatio 790 ((50 : ℝ) • B) x ξ - 1) +
          (pntmfForwardMap neutronGyromagneticRatio 790 ((150 : ℝ) • B) x ξ - 1) :=
  exists_contDiff_hasCompactSupport_centered_pntmfForwardMap_nonlinear
    neutronGyromagneticRatio_ne_zero (by norm_num)

end ForwardNonlinearity

/-! ### 2. Section 9 & Figure 9: Squared-Residual Objective and Non-Convexity -/

section ResidualNonConvexity

/-- Squared Frobenius norm `‖M‖_F² = ∑ i, ∑ j, (M i j) ^ 2` of a real `n × n` matrix. -/
@[expose] def matrixFrobNormSq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, (M i j) ^ 2

lemma matrixFrobNormSq_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    matrixFrobNormSq M = ∑ i, ∑ j, (M i j) ^ 2 := rfl

@[simp, grind =] theorem matrixFrobNormSq_zero (n : ℕ) :
    matrixFrobNormSq (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by simp [matrixFrobNormSq_def]

/-- Nonnegativity of `matrixFrobNormSq`. -/
theorem matrixFrobNormSq_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ matrixFrobNormSq M := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp, grind =] theorem matrixFrobNormSq_eq_zero_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    matrixFrobNormSq M = 0 ↔ M = 0 := by
  constructor
  · intro h; rw [matrixFrobNormSq_def] at h
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ sq_nonneg (M i j)).mp h
    ext i j; exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      sq_nonneg (M i k)).mp (h1 i (Finset.mem_univ i)) j (Finset.mem_univ j))
  · rintro rfl; exact matrixFrobNormSq_zero n

/-- Trace formula for the squared Frobenius norm: `matrixFrobNormSq M = trace (Mᵀ * M)`. -/
theorem matrixFrobNormSq_eq_trace {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    matrixFrobNormSq M = Matrix.trace (Mᵀ * M) := by
  rw [matrixFrobNormSq_def, Matrix.trace, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← pow_two]

/-- Exact squared Frobenius distance between coaxial Rodrigues rotations (`‖k‖ = 1`). -/
theorem matrixFrobNormSq_sub_rodriguesRotation {k : EuclideanSpace ℝ (Fin 3)} (hk : ‖k‖ = 1)
    (ϕ₁ ϕ₂ : ℝ) :
    matrixFrobNormSq (rodriguesRotation k ϕ₁ - rodriguesRotation k ϕ₂) =
      4 * (1 - Real.cos (ϕ₁ - ϕ₂)) := by
  rw [matrixFrobNormSq_def]; simpa only [Matrix.sub_apply] using
    sum_sq_sub_rodriguesRotation hk ϕ₁ ϕ₂

/-- Planar $L^2(\mathbb{S}^1 \times \mathbb{R})$ squared-residual objective on `affinePlane η z`. -/
@[expose]
def planarSinogramResidualSq (γ_N v : ℝ) (η : EuclideanSpace ℝ (Fin 3)) (hη : ‖η‖ = 1) (z : ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (S_meas : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → Matrix (Fin 3) (Fin 3) ℝ) :
    ℝ :=
  ∫ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ,
    matrixFrobNormSq (pntmfPlanarForward γ_N v η hη z B q.1 q.2 - S_meas q.1 q.2) ∂radonMeasure2

lemma planarSinogramResidualSq_def (γ_N v : ℝ) (η : EuclideanSpace ℝ (Fin 3)) (hη : ‖η‖ = 1)
    (z : ℝ) (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (S_meas : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → Matrix (Fin 3) (Fin 3) ℝ) :
    planarSinogramResidualSq γ_N v η hη z B S_meas =
      ∫ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ,
        matrixFrobNormSq (pntmfPlanarForward γ_N v η hη z B q.1 q.2 - S_meas q.1 q.2)
          ∂radonMeasure2 := rfl

/-- Nonnegativity of `planarSinogramResidualSq`. -/
theorem planarSinogramResidualSq_nonneg (γ_N v : ℝ) (η : EuclideanSpace ℝ (Fin 3)) (hη : ‖η‖ = 1)
    (z : ℝ) (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (S_meas : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → Matrix (Fin 3) (Fin 3) ℝ) :
    0 ≤ planarSinogramResidualSq γ_N v η hη z B S_meas :=
  integral_nonneg fun _ ↦ matrixFrobNormSq_nonneg _

/-- Zero residual at exact data `S_meas = pntmfPlanarForward γ_N v η hη z B`. -/
theorem planarSinogramResidualSq_self (γ_N v : ℝ) (η : EuclideanSpace ℝ (Fin 3)) (hη : ‖η‖ = 1)
    (z : ℝ) (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    planarSinogramResidualSq γ_N v η hη z B (pntmfPlanarForward γ_N v η hη z B) = 0 := by
  simp [planarSinogramResidualSq_def]

private lemma pntmfForwardMap_smul_axis_of_ray {γ_N v : ℝ} {k : EuclideanSpace ℝ (Fin 3)}
    (hk : ‖k‖ = 1) (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    {B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x ξ : EuclideanSpace ℝ (Fin 3)}
    (hφ_c : Continuous (fun s : ℝ ↦ φ (x + s • ξ)))
    {L : ℝ} (hL : 0 ≤ L) (hφ_s : ∀ s : ℝ, L ≤ |s| → φ (x + s • ξ) = 0)
    (hB : ∀ s : ℝ, B (x + s • ξ) = φ (x + s • ξ) • k) :
    pntmfForwardMap γ_N v B x ξ =
      rodriguesRotation k ((γ_N / v) * ∫ s : ℝ, φ (x + s • ξ)) := by
  rw [pntmfForwardMap_apply,
    nonAbelianRadonTransform_eq_exp_of_smul (φ := fun s : ℝ ↦ (γ_N / v) * φ (x + s • ξ))
      (continuous_const.mul hφ_c) hL (fun s hs ↦ by rw [hφ_s s hs, mul_zero])
      (fun s ↦ by rw [larmorPotential_apply, hB s, hodgeStar3_smul, smul_smul]),
    integral_const_mul, exp_smul_hodgeStar3_eq_rodriguesRotation hk]

private lemma ray_cont_supp_on_affinePlane {η : EuclideanSpace ℝ (Fin 3)} (hη : ‖η‖ = 1) {z : ℝ}
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hφ_cont : Continuous (φ ∘ affinePlaneMap η hη z))
    (hφ_supp : HasCompactSupport (φ ∘ affinePlaneMap η hη z))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ affinePlane η z)
    {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ‖ξ‖ = 1) (hηξ : ⟪η, ξ⟫_ℝ = 0) :
    Continuous (fun s : ℝ ↦ φ (x + s • ξ)) ∧
      ∃ L : ℝ, 0 ≤ L ∧ ∀ s : ℝ, L ≤ |s| → φ (x + s • ξ) = 0 := by
  let p : EuclideanSpace ℝ (Fin 2) := affinePlaneCoord η hη x
  let ξ₂ : EuclideanSpace ℝ (Fin 2) := affinePlaneCoord η hη ξ
  have hp : affinePlaneMap η hη z p = x := affinePlaneMap_affinePlaneCoord hη hx
  have hξ₂_map : planeTangentIsometry η hη ξ₂ = ξ :=
    planeTangentIsometry_affinePlaneCoord_of_inner_eq_zero hη hηξ
  have hξ₂_norm : ‖ξ₂‖ = 1 := by rw [← (planeTangentIsometry η hη).norm_map, hξ₂_map, hξ]
  have hξ₂_ne : ξ₂ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hξ₂_norm; norm_num at hξ₂_norm
  have hray : ∀ s : ℝ, φ (x + s • ξ) = (φ ∘ affinePlaneMap η hη z) (p + s • ξ₂) := fun s ↦ by
    simp only [Function.comp_apply, affinePlaneMap_add_smul, hp, hξ₂_map]
  obtain ⟨R₀, _, hR₀⟩ := exists_norm_ge_eq_zero_of_hasCompactSupport hφ_supp
  refine ⟨by simp_rw [hray]; exact hφ_cont.comp (continuous_const.add (continuous_id.smul
    continuous_const)), (‖p‖ + R₀) / ‖ξ₂‖, by positivity, fun s hs ↦ by
    rw [hray s]; exact ray_potential_eq_zero_of_norm_ge (A := fun q : EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 2) ↦ (φ ∘ affinePlaneMap η hη z) q.1) (x := p) hξ₂_ne hR₀ s hs⟩

private lemma mem_affinePlane_add_smul {η x ξ : EuclideanSpace ℝ (Fin 3)} {z : ℝ}
    (hx : x ∈ affinePlane η z) (hηξ : ⟪η, ξ⟫_ℝ = 0) (s : ℝ) :
    x + s • ξ ∈ affinePlane η z := by
  have hξη : ⟪ξ, η⟫_ℝ = 0 := by rwa [real_inner_comm]
  rw [mem_affinePlane_iff, inner_add_left, inner_smul_left, RCLike.conj_to_real,
    mem_affinePlane_iff.mp hx, hξη, mul_zero, add_zero]

/-- Exact unidirectional closed-form single-ray Frobenius squared residual for global continuous
compactly supported `φ`. -/
theorem matrixFrobNormSq_pntmfForwardMap_smul_sub
    (γ_N v α : ℝ) {k : EuclideanSpace ℝ (Fin 3)} (hk : ‖k‖ = 1)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hB : ∀ y, B y = φ y • k) (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ)
    (x : EuclideanSpace ℝ (Fin 3)) {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ‖ξ‖ = 1) :
    matrixFrobNormSq (pntmfForwardMap γ_N v (α • B) x ξ - pntmfForwardMap γ_N v B x ξ) =
      4 * (1 - Real.cos ((α - 1) * ((γ_N / v) * ∫ s : ℝ, φ (x + s • ξ)))) := by
  have hB_eq : B = fun y ↦ φ y • k := funext hB
  have haB_eq : α • B = fun y ↦ (α * φ y) • k := by
    ext y i; simp only [Pi.smul_apply, hB_eq, PiLp.smul_apply, smul_eq_mul]; ring
  rw [haB_eq, hB_eq,
    pntmfForwardMap_eq_rodriguesRotation (φ := fun y ↦ α * φ y) hk
      (continuous_const.mul hφ_cont) (hφ_supp.comp_left (mul_zero α)) hξ,
    pntmfForwardMap_eq_rodriguesRotation hk hφ_cont hφ_supp hξ,
    matrixFrobNormSq_sub_rodriguesRotation hk]
  congr 3; rw [integral_const_mul]; ring

/-- Exact unidirectional closed-form single-ray Frobenius squared residual along any ray in
`affinePlane η z` under planar continuity and compact support of `φ ∘ affinePlaneMap η hη z`. -/
theorem matrixFrobNormSq_pntmfForwardMap_smul_sub_on_affinePlane
    (γ_N v α : ℝ) {η k : EuclideanSpace ℝ (Fin 3)} (hη : ‖η‖ = 1) (hk : ‖k‖ = 1) (z : ℝ)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hB : ∀ y ∈ affinePlane η z, B y = φ y • k)
    (hφ_cont : Continuous (φ ∘ affinePlaneMap η hη z))
    (hφ_supp : HasCompactSupport (φ ∘ affinePlaneMap η hη z))
    {x ξ : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ affinePlane η z) (hξ : ‖ξ‖ = 1)
    (hηξ : ⟪η, ξ⟫_ℝ = 0) :
    matrixFrobNormSq (pntmfForwardMap γ_N v (α • B) x ξ - pntmfForwardMap γ_N v B x ξ) =
      4 * (1 - Real.cos ((α - 1) * ((γ_N / v) * ∫ s : ℝ, φ (x + s • ξ)))) := by
  obtain ⟨hc, L, hL, hs⟩ := ray_cont_supp_on_affinePlane hη hφ_cont hφ_supp hx hξ hηξ
  have hS1 := pntmfForwardMap_smul_axis_of_ray (γ_N := γ_N) (v := v) hk φ hc hL hs fun s ↦
    hB (x + s • ξ) (mem_affinePlane_add_smul hx hηξ s)
  have hSa := pntmfForwardMap_smul_axis_of_ray (γ_N := γ_N) (v := v) (B := α • B) hk
    (fun y ↦ α * φ y) (continuous_const.mul hc) hL (fun s hst ↦ by rw [hs s hst, mul_zero])
    (fun s ↦ by rw [Pi.smul_apply, hB (x + s • ξ) (mem_affinePlane_add_smul hx hηξ s), smul_smul])
  rw [hSa, hS1, matrixFrobNormSq_sub_rodriguesRotation hk]
  congr 3; rw [integral_const_mul]; ring

/-- Exact unidirectional closed-form formula for `pntmfPlanarForward` on `affinePlane η z`. -/
theorem pntmfPlanarForward_unidirectional (γ_N v : ℝ)
    {η k : EuclideanSpace ℝ (Fin 3)} (hη : ‖η‖ = 1) (hk : ‖k‖ = 1) (z : ℝ)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hB : ∀ y ∈ affinePlane η z, B y = φ y • k)
    (hφ_cont : Continuous (φ ∘ affinePlaneMap η hη z))
    (hφ_supp : HasCompactSupport (φ ∘ affinePlaneMap η hη z))
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ) :
    pntmfPlanarForward γ_N v η hη z B ω s =
      rodriguesRotation k
        ((γ_N / v) * realRadonTransform (φ ∘ affinePlaneMap η hη z) ω s) := by
  let x := affinePlaneMap η hη z (s • ω.1)
  let ξ := planeTangentIsometry η hη (perpUnit2 ω.1)
  have hx : x ∈ affinePlane η z := affinePlaneMap_mem_affinePlane η hη z (s • ω.1)
  have hξ : ‖ξ‖ = 1 := by rw [norm_planeTangentIsometry, norm_perpUnit2, norm_eq_of_mem_sphere ω]
  have hηξ : ⟪η, ξ⟫_ℝ = 0 := inner_self_planeTangentIsometry η hη (perpUnit2 ω.1)
  obtain ⟨hc, L, hL, hs⟩ := ray_cont_supp_on_affinePlane hη hφ_cont hφ_supp hx hξ hηξ
  rw [pntmfPlanarForward_def,
    pntmfForwardMap_smul_axis_of_ray hk φ hc hL hs fun t ↦
      hB (x + t • ξ) (mem_affinePlane_add_smul hx hηξ t),
    realRadonTransform_apply]
  congr 2
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [Function.comp_apply, x, ξ, affinePlaneMap_add_smul]

/-- Exact unidirectional closed-form integral formula for `planarSinogramResidualSq`. -/
theorem planarSinogramResidualSq_smul_eq_integral (γ_N v α : ℝ)
    {η k : EuclideanSpace ℝ (Fin 3)} (hη : ‖η‖ = 1) (hk : ‖k‖ = 1) (z : ℝ)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hB : ∀ y ∈ affinePlane η z, B y = φ y • k)
    (hφ_cont : Continuous (φ ∘ affinePlaneMap η hη z))
    (hφ_supp : HasCompactSupport (φ ∘ affinePlaneMap η hη z)) :
    planarSinogramResidualSq γ_N v η hη z (α • B) (pntmfPlanarForward γ_N v η hη z B) =
      ∫ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ,
        4 * (1 - Real.cos ((α - 1) * ((γ_N / v) *
          realRadonTransform (φ ∘ affinePlaneMap η hη z) q.1 q.2))) ∂radonMeasure2 := by
  rw [planarSinogramResidualSq_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
  dsimp only
  have h1 := pntmfPlanarForward_unidirectional γ_N v hη hk z hB hφ_cont hφ_supp q.1 q.2
  have ha := pntmfPlanarForward_unidirectional γ_N v hη hk z (φ := fun y ↦ α * φ y)
    (B := α • B) (fun y hy ↦ by rw [Pi.smul_apply, hB y hy, smul_smul])
    (continuous_const.mul hφ_cont) (hφ_supp.comp_left (mul_zero α)) q.1 q.2
  rw [ha, h1, matrixFrobNormSq_sub_rodriguesRotation hk]
  congr 3
  change (γ_N / v) * realRadonTransform (α • (φ ∘ affinePlaneMap η hη z)) q.1 q.2 -
      (γ_N / v) * realRadonTransform (φ ∘ affinePlaneMap η hη z) q.1 q.2 = _
  rw [realRadonTransform_smul]; ring

private lemma norm_smul_add_smul_perpUnit2_sq
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s t : ℝ) :
    ‖s • ω.1 + t • perpUnit2 ω.1‖ ^ 2 = s ^ 2 + t ^ 2 := by
  have hω : ‖ω.1‖ = 1 := norm_eq_of_mem_sphere ω
  have hp : ‖perpUnit2 ω.1‖ = 1 := by rw [norm_perpUnit2, hω]
  rw [norm_add_sq_real, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    inner_perpUnit2_right, mul_zero, mul_zero, mul_zero, add_zero,
    norm_smul, norm_smul, hω, hp, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]

private lemma ball_supp_of_hasCompactSupport {F : Type*} [Zero F]
    {f : EuclideanSpace ℝ (Fin 2) → F} (hf_supp : HasCompactSupport f) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ p : EuclideanSpace ℝ (Fin 2), p ∉ Metric.closedBall 0 R → f p = 0 := by
  obtain ⟨R₀, hR₀⟩ := hf_supp.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  exact ⟨max R₀ 0, le_max_right R₀ 0, fun p hp ↦ image_eq_zero_of_notMem_tsupport fun hm ↦
    hp (Metric.closedBall_subset_closedBall (le_max_left R₀ 0) (hR₀ hm))⟩

private lemma realRadonTransform_eq_zero_of_ball_supp {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ p : EuclideanSpace ℝ (Fin 2), p ∉ Metric.closedBall 0 R → f p = 0)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) {s : ℝ} (hs : R < |s|) :
    realRadonTransform f ω s = 0 := by
  rw [realRadonTransform_apply]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t ↦ hsupp _ ?_)
  rw [Metric.mem_closedBall, dist_zero_right, not_le]
  have hsq : R ^ 2 < ‖s • ω.1 + t • perpUnit2 ω.1‖ ^ 2 := by
    rw [norm_smul_add_smul_perpUnit2_sq]; nlinarith [sq_abs s, sq_nonneg t]
  nlinarith [norm_nonneg (s • ω.1 + t • perpUnit2 ω.1)]

/-- Joint continuity of `(ω, s) ↦ realRadonTransform f ω s` on `𝕊¹ × ℝ` for every continuous
compactly supported `f : ℝ² → ℝ`. -/
theorem continuous_realRadonTransform_of_continuous_hasCompactSupport
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    Continuous (Function.uncurry (realRadonTransform f)) := by
  obtain ⟨R, hR, hsupp⟩ := ball_supp_of_hasCompactSupport hf_supp
  obtain ⟨M₀, hM₀⟩ := (hf_supp.isCompact_range hf_cont).isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max M₀ 0
  have hM : ∀ p : EuclideanSpace ℝ (Fin 2), |f p| ≤ M := fun p ↦ by
    have hm : f p ∈ Metric.closedBall (0 : ℝ) M₀ := hM₀ (Set.mem_range_self p)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hm; exact hm.trans (le_max_left M₀ 0)
  let bound : ℝ → ℝ := (Set.Icc (-(R + 1)) (R + 1)).indicator (fun _ ↦ M)
  have hbound_int : Integrable bound volume := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
  let F : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → ℝ → ℝ :=
    fun q t ↦ f (q.2 • q.1.1 + t • perpUnit2 q.1.1)
  have hF_cont_joint : Continuous
      (fun p : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ) × ℝ ↦ F p.1 p.2) :=
    hf_cont.comp (((continuous_snd.comp continuous_fst).smul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).add
      (continuous_snd.smul (continuous_perpUnit2.comp
        (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)))))
  have h_cont : Continuous (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
      ∫ t : ℝ, F q t) := by
    refine continuous_of_dominated
      (fun q ↦ (hF_cont_joint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun q ↦ Filter.Eventually.of_forall fun t ↦ ?_) hbound_int
      (Filter.Eventually.of_forall fun t ↦
        hF_cont_joint.comp (continuous_id.prodMk continuous_const))
    dsimp only [bound, F]
    by_cases ht : t ∈ Set.Icc (-(R + 1)) (R + 1)
    · rw [Set.indicator_of_mem ht, Real.norm_eq_abs]; exact hM _
    · rw [Set.indicator_of_notMem ht]
      have hgt : R + 1 < |t| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with h | h <;> [exact (by linarith : R + 1 < -t).trans_le (neg_le_abs t);
          exact h.trans_le (le_abs_self t)]
      have hnot : q.2 • q.1.1 + t • perpUnit2 q.1.1 ∉ Metric.closedBall 0 R := by
        rw [Metric.mem_closedBall, dist_zero_right, not_le]
        have hsq : R ^ 2 < ‖q.2 • q.1.1 + t • perpUnit2 q.1.1‖ ^ 2 := by
          rw [norm_smul_add_smul_perpUnit2_sq]; nlinarith [sq_abs t, sq_nonneg q.2]
        nlinarith [norm_nonneg (q.2 • q.1.1 + t • perpUnit2 q.1.1)]
      rw [hsupp _ hnot, norm_zero]
  have heq_fn : Function.uncurry (realRadonTransform f) = fun q ↦ ∫ t : ℝ, F q t := by
    ext ⟨ω, s⟩; rfl
  rw [heq_fn]; exact h_cont

private lemma residual_eq_zero_outside_Icc {f : EuclideanSpace ℝ (Fin 2) → ℝ} (c d : ℝ) {R : ℝ}
    (hR : 0 ≤ R) (hsupp : ∀ p : EuclideanSpace ℝ (Fin 2), p ∉ Metric.closedBall 0 R → f p = 0)
    {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ}
    (hq : q ∉ (Set.univ ×ˢ Set.Icc (-R) R :
      Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ))) :
    4 * (1 - Real.cos (c * (d * realRadonTransform f q.1 q.2))) = 0 := by
  have hs : R < |q.2| := by
    simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_Icc, not_and_or, not_le] at hq
    rcases hq with h | h <;> [exact (by linarith : R < -q.2).trans_le (neg_le_abs q.2);
      exact h.trans_le (le_abs_self q.2)]
  rw [realRadonTransform_eq_zero_of_ball_supp hR hsupp q.1 hs, mul_zero, mul_zero, Real.cos_zero,
    sub_self, mul_zero]

/-- Integrability of the unidirectional squared sinogram residual over `(𝕊¹ × ℝ, radonMeasure2)`. -/
theorem integrable_planarSinogramResidualSq_smul (γ_N v α : ℝ)
    {η : EuclideanSpace ℝ (Fin 3)} (hη : ‖η‖ = 1) (z : ℝ)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hφ_cont : Continuous (φ ∘ affinePlaneMap η hη z))
    (hφ_supp : HasCompactSupport (φ ∘ affinePlaneMap η hη z)) :
    Integrable (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
      4 * (1 - Real.cos ((α - 1) * ((γ_N / v) *
        realRadonTransform (φ ∘ affinePlaneMap η hη z) q.1 q.2)))) radonMeasure2 := by
  obtain ⟨R, hR, hsupp⟩ := ball_supp_of_hasCompactSupport hφ_supp
  let K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ) := Set.univ ×ˢ Set.Icc (-R) R
  let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → ℝ := fun q ↦
    4 * (1 - Real.cos ((α - 1) * ((γ_N / v) *
      realRadonTransform (φ ∘ affinePlaneMap η hη z) q.1 q.2)))
  have hg_cont : Continuous g := by
    have hrad : Continuous (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
        realRadonTransform (φ ∘ affinePlaneMap η hη z) q.1 q.2) :=
      continuous_realRadonTransform_of_continuous_hasCompactSupport hφ_cont hφ_supp
    fun_prop
  have hK_lt_top : radonMeasure2 K < ⊤ := by
    rw [radonMeasure2_def, Measure.prod_prod, toSphere_volume_two_univ, Real.volume_Icc,
      sub_neg_eq_add, ← two_mul, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_lt_top
  have hg_on : IntegrableOn g K radonMeasure2 :=
    IntegrableOn.of_bound hK_lt_top hg_cont.aestronglyMeasurable.restrict 8
      (Filter.Eventually.of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [Real.cos_le_one ((α - 1) * ((γ_N / v) *
          realRadonTransform (φ ∘ affinePlaneMap η hη z) q.1 q.2))])]
        linarith [Real.neg_one_le_cos ((α - 1) * ((γ_N / v) *
          realRadonTransform (φ ∘ affinePlaneMap η hη z) q.1 q.2))])
  have hind : K.indicator g = g := funext fun q ↦ by
    by_cases hq : q ∈ K
    · exact Set.indicator_of_mem hq g
    · rw [Set.indicator_of_notMem hq]
      exact (residual_eq_zero_outside_Icc (α - 1) (γ_N / v) hR hsupp hq).symm
  change Integrable g radonMeasure2
  rw [← hind]
  exact hg_on.integrable_indicator (MeasurableSet.univ.prod measurableSet_Icc)

/-- Uniform upper bound `planarSinogramResidualSq ... ≤ 32 * Real.pi * R` when
`φ ∘ affinePlaneMap η hη z` vanishes outside `Metric.closedBall 0 R` (`0 ≤ R`). -/
theorem planarSinogramResidualSq_smul_le (γ_N v α : ℝ)
    {η k : EuclideanSpace ℝ (Fin 3)} (hη : ‖η‖ = 1) (hk : ‖k‖ = 1) (z R : ℝ) (hR : 0 ≤ R)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hB : ∀ y ∈ affinePlane η z, B y = φ y • k)
    (hφ_cont : Continuous (φ ∘ affinePlaneMap η hη z))
    (hsupp : ∀ p : EuclideanSpace ℝ (Fin 2), p ∉ Metric.closedBall 0 R →
      (φ ∘ affinePlaneMap η hη z) p = 0) :
    planarSinogramResidualSq γ_N v η hη z (α • B) (pntmfPlanarForward γ_N v η hη z B) ≤
      32 * Real.pi * R := by
  have hφ_supp : HasCompactSupport (φ ∘ affinePlaneMap η hη z) :=
    HasCompactSupport.intro (isCompact_closedBall 0 R) hsupp
  rw [planarSinogramResidualSq_smul_eq_integral γ_N v α hη hk z hB hφ_cont hφ_supp]
  let K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ) := Set.univ ×ˢ Set.Icc (-R) R
  have hK_vol : radonMeasure2 K = ENNReal.ofReal (4 * Real.pi * R) := by
    rw [radonMeasure2_def, Measure.prod_prod, toSphere_volume_two_univ, Real.volume_Icc,
      sub_neg_eq_add, ← two_mul, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hK_fin : radonMeasure2 K ≠ ⊤ := by rw [hK_vol]; exact ENNReal.ofReal_ne_top
  have hset : (∫ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ,
      4 * (1 - Real.cos ((α - 1) * ((γ_N / v) *
        realRadonTransform (φ ∘ affinePlaneMap η hη z) q.1 q.2))) ∂radonMeasure2) =
      ∫ q in K, 4 * (1 - Real.cos ((α - 1) * ((γ_N / v) *
        realRadonTransform (φ ∘ affinePlaneMap η hη z) q.1 q.2))) ∂radonMeasure2 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq ↦
      residual_eq_zero_outside_Icc (α - 1) (γ_N / v) hR hsupp hq).symm
  rw [hset]
  calc ∫ q in K, 4 * (1 - Real.cos ((α - 1) * ((γ_N / v) *
          realRadonTransform (φ ∘ affinePlaneMap η hη z) q.1 q.2))) ∂radonMeasure2
      ≤ ∫ _ in K, (8 : ℝ) ∂radonMeasure2 :=
        setIntegral_mono_on
          (integrable_planarSinogramResidualSq_smul γ_N v α hη z hφ_cont hφ_supp).integrableOn
          (integrableOn_const (hs := hK_fin)) (MeasurableSet.univ.prod measurableSet_Icc)
          fun q _ ↦ by linarith [Real.neg_one_le_cos ((α - 1) * ((γ_N / v) *
            realRadonTransform (φ ∘ affinePlaneMap η hη z) q.1 q.2))]
    _ = 32 * Real.pi * R := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, hK_vol,
          ENNReal.toReal_ofReal (by positivity)]
        ring

private lemma not_convexOn_Icc_of_zero_pos_bdd {J : ℝ → ℝ} (h1 : J 1 = 0)
    {α₁ : ℝ} (hα₁ : 1 < α₁) (hJ₁ : 0 < J α₁) {C : ℝ} (hC : 0 ≤ C) (hJC : ∀ α, J α ≤ C) :
    ∃ M : ℝ, 1 < M ∧ ¬ ConvexOn ℝ (Set.Icc 0 M) J ∧ ¬ ConvexOn ℝ Set.univ J := by
  let M : ℝ := α₁ + (α₁ - 1) * (C / J α₁) + 1
  have hM_gt_α : α₁ < M := by
    have hnn : 0 ≤ (α₁ - 1) * (C / J α₁) := mul_nonneg (by linarith) (div_nonneg hC hJ₁.le)
    dsimp only [M]; linarith
  have hM1 : 1 < M := hα₁.trans hM_gt_α
  have hM_not : ¬ ConvexOn ℝ (Set.Icc 0 M) J := by
    intro hconv
    let t : ℝ := (α₁ - 1) / (M - 1)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
    have hcomb : (1 - t) • (1 : ℝ) + t • M = α₁ := by
      simp only [smul_eq_mul]; dsimp only [t]; have hMne : M - 1 ≠ 0 := by linarith
      field_simp [hMne]; ring
    have hineq := hconv.2 ⟨zero_le_one, hM1.le⟩ ⟨by linarith, le_rfl⟩ ht1 ht0 (by ring)
    rw [hcomb, smul_eq_mul, smul_eq_mul, h1, mul_zero, zero_add] at hineq
    have hM_diff : (α₁ - 1) * C < (M - 1) * J α₁ := by
      have hpos : 0 < (α₁ - 1 + 1) * J α₁ := by positivity
      have heq : (M - 1) * J α₁ = (α₁ - 1) * C + (α₁ - 1 + 1) * J α₁ := by
        dsimp only [M]; field_simp [hJ₁.ne']; ring
      linarith
    have hlt : t * J M < J α₁ := (mul_le_mul_of_nonneg_left (hJC M) ht0).trans_lt (by
      dsimp only [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < M - 1)]; linarith)
    linarith
  exact ⟨M, hM1, hM_not, fun hU ↦ hM_not (hU.subset (Set.subset_univ _) (convex_Icc 0 M))⟩

private lemma cos_eq_neg_one_of_one_add_abs_div {θ : ℝ} (hθ : θ ≠ 0) :
    Real.cos ((1 + |Real.pi / θ| - 1) * θ) = -1 := by
  have habs : |(1 + |Real.pi / θ| - 1) * θ| = Real.pi := by
    rw [add_sub_cancel_left, abs_mul, abs_abs, abs_div, Real.abs_pi,
      div_mul_cancel₀ _ (abs_ne_zero.mpr hθ)]
  rcases (abs_eq Real.pi_pos.le).mp habs with hp | hn
  · rw [hp, Real.cos_pi]
  · rw [hn, Real.cos_neg, Real.cos_pi]

/-- **Single-ray non-convexity (Figure 9).** Along any ray in `affinePlane η z`
where `θ := (γ_N / v) * ∫ s : ℝ, φ (x + s • ξ) ≠ 0`, the single-ray Frobenius squared residual
fails to be convex on `[0, M]` for large `M > 1` and on `Set.univ`. -/
theorem not_convexOn_singleRayResidualSq
    (γ_N v : ℝ) {η k : EuclideanSpace ℝ (Fin 3)} (hη : ‖η‖ = 1) (hk : ‖k‖ = 1) (z : ℝ)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hB : ∀ y ∈ affinePlane η z, B y = φ y • k)
    (hφ_cont : Continuous (φ ∘ affinePlaneMap η hη z))
    (hφ_supp : HasCompactSupport (φ ∘ affinePlaneMap η hη z))
    {x ξ : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ affinePlane η z) (hξ : ‖ξ‖ = 1)
    (hηξ : ⟪η, ξ⟫_ℝ = 0) (hθ : (γ_N / v) * ∫ s : ℝ, φ (x + s • ξ) ≠ 0) :
    ∃ M : ℝ, 1 < M ∧
      ¬ ConvexOn ℝ (Set.Icc 0 M) (fun α : ℝ ↦
        matrixFrobNormSq (pntmfForwardMap γ_N v (α • B) x ξ - pntmfForwardMap γ_N v B x ξ)) ∧
      ¬ ConvexOn ℝ Set.univ (fun α : ℝ ↦
        matrixFrobNormSq (pntmfForwardMap γ_N v (α • B) x ξ - pntmfForwardMap γ_N v B x ξ)) := by
  let θ : ℝ := (γ_N / v) * ∫ s : ℝ, φ (x + s • ξ)
  let J : ℝ → ℝ := fun α ↦
    matrixFrobNormSq (pntmfForwardMap γ_N v (α • B) x ξ - pntmfForwardMap γ_N v B x ξ)
  have hJ_eq : ∀ α : ℝ, J α = 4 * (1 - Real.cos ((α - 1) * θ)) := fun α ↦
    matrixFrobNormSq_pntmfForwardMap_smul_sub_on_affinePlane γ_N v α hη hk z hB hφ_cont hφ_supp
      hx hξ hηξ
  have hα₁ : 1 < 1 + |Real.pi / θ| := by
    linarith [abs_pos.mpr (div_ne_zero Real.pi_ne_zero hθ)]
  exact not_convexOn_Icc_of_zero_pos_bdd (J := J) (C := 8)
    (by rw [hJ_eq, sub_self, zero_mul, Real.cos_zero]; norm_num) hα₁
    (by rw [hJ_eq, cos_eq_neg_one_of_one_add_abs_div hθ]; norm_num) (by norm_num)
    (fun α ↦ by rw [hJ_eq]; linarith [Real.neg_one_le_cos ((α - 1) * θ)])

/-- Exact derivative of the unidirectional single-ray squared Frobenius residual with respect to
the scaling parameter `α`. -/
theorem hasDerivAt_singleRayResidualSq
    (γ_N v : ℝ) {η k : EuclideanSpace ℝ (Fin 3)} (hη : ‖η‖ = 1) (hk : ‖k‖ = 1) (z : ℝ)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hB : ∀ y ∈ affinePlane η z, B y = φ y • k)
    (hφ_cont : Continuous (φ ∘ affinePlaneMap η hη z))
    (hφ_supp : HasCompactSupport (φ ∘ affinePlaneMap η hη z))
    {x ξ : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ affinePlane η z) (hξ : ‖ξ‖ = 1)
    (hηξ : ⟪η, ξ⟫_ℝ = 0) (α : ℝ) :
    HasDerivAt (fun t : ℝ ↦
        matrixFrobNormSq (pntmfForwardMap γ_N v (t • B) x ξ - pntmfForwardMap γ_N v B x ξ))
      (4 * ((γ_N / v) * ∫ s : ℝ, φ (x + s • ξ)) *
        Real.sin ((α - 1) * ((γ_N / v) * ∫ s : ℝ, φ (x + s • ξ)))) α := by
  let θ := (γ_N / v) * ∫ s : ℝ, φ (x + s • ξ)
  rw [show (fun t : ℝ ↦
      matrixFrobNormSq (pntmfForwardMap γ_N v (t • B) x ξ - pntmfForwardMap γ_N v B x ξ)) =
      fun t : ℝ ↦ 4 * (1 - Real.cos ((t - 1) * θ)) from funext fun t ↦
    matrixFrobNormSq_pntmfForwardMap_smul_sub_on_affinePlane γ_N v t hη hk z hB hφ_cont hφ_supp
      hx hξ hηξ]
  have hcos := (Real.hasDerivAt_cos ((α - 1) * θ)).comp α
    (by simpa using (((hasDerivAt_id' α).sub_const 1).mul_const θ))
  exact ((hasDerivAt_const α (1 : ℝ) |>.sub hcos).const_mul 4).congr_deriv (by ring)

/-- **Spurious critical points and phase-wrapped zero-residual minima (Figure 9).**
Along any ray where `θ := (γ_N / v) * ∫ s, φ (x + s • ξ) ≠ 0`, there exist a spurious critical
point `α_star ≠ 1` (`HasDerivAt ... 0 α_star`) and a spurious phase-wrapped global minimizer
`α_wrap ≠ 1` (`residual = 0` and `HasDerivAt ... 0 α_wrap`). -/
theorem exists_spuriousCriticalPoint_singleRayResidualSq
    (γ_N v : ℝ) {η k : EuclideanSpace ℝ (Fin 3)} (hη : ‖η‖ = 1) (hk : ‖k‖ = 1) (z : ℝ)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hB : ∀ y ∈ affinePlane η z, B y = φ y • k)
    (hφ_cont : Continuous (φ ∘ affinePlaneMap η hη z))
    (hφ_supp : HasCompactSupport (φ ∘ affinePlaneMap η hη z))
    {x ξ : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ affinePlane η z) (hξ : ‖ξ‖ = 1)
    (hηξ : ⟪η, ξ⟫_ℝ = 0)
    (hθ : (γ_N / v) * ∫ s : ℝ, φ (x + s • ξ) ≠ 0) :
    (∃ α_star : ℝ, α_star ≠ 1 ∧ HasDerivAt (fun α : ℝ ↦
        matrixFrobNormSq (pntmfForwardMap γ_N v (α • B) x ξ - pntmfForwardMap γ_N v B x ξ))
      0 α_star) ∧
      (∃ α_wrap : ℝ, α_wrap ≠ 1 ∧
        matrixFrobNormSq (pntmfForwardMap γ_N v (α_wrap • B) x ξ -
          pntmfForwardMap γ_N v B x ξ) = 0 ∧
        HasDerivAt (fun α : ℝ ↦
          matrixFrobNormSq (pntmfForwardMap γ_N v (α • B) x ξ - pntmfForwardMap γ_N v B x ξ))
        0 α_wrap) := by
  let θ : ℝ := (γ_N / v) * ∫ s : ℝ, φ (x + s • ξ)
  have h1 : 1 + Real.pi / θ ≠ 1 := by
    have hp : Real.pi / θ ≠ 0 := div_ne_zero Real.pi_ne_zero hθ
    intro heq; exact hp (by linarith)
  have h2 : 1 + 2 * Real.pi / θ ≠ 1 := by
    have hp : 2 * Real.pi / θ ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hθ
    intro heq; exact hp (by linarith)
  refine ⟨⟨1 + Real.pi / θ, h1, ?_⟩, ⟨1 + 2 * Real.pi / θ, h2, ?_, ?_⟩⟩
  · refine (hasDerivAt_singleRayResidualSq γ_N v hη hk z hB hφ_cont hφ_supp hx hξ hηξ
      (1 + Real.pi / θ)).congr_deriv ?_
    change 4 * θ * Real.sin ((1 + Real.pi / θ - 1) * θ) = 0
    rw [add_sub_cancel_left, div_mul_cancel₀ _ hθ, Real.sin_pi, mul_zero]
  · rw [matrixFrobNormSq_pntmfForwardMap_smul_sub_on_affinePlane γ_N v _ hη hk z hB hφ_cont
      hφ_supp hx hξ hηξ]
    change 4 * (1 - Real.cos ((1 + 2 * Real.pi / θ - 1) * θ)) = 0
    rw [add_sub_cancel_left, div_mul_cancel₀ _ hθ, Real.cos_two_pi, sub_self, mul_zero]
  · refine (hasDerivAt_singleRayResidualSq γ_N v hη hk z hB hφ_cont hφ_supp hx hξ hηξ
      (1 + 2 * Real.pi / θ)).congr_deriv ?_
    change 4 * θ * Real.sin ((1 + 2 * Real.pi / θ - 1) * θ) = 0
    rw [add_sub_cancel_left, div_mul_cancel₀ _ hθ, Real.sin_two_pi, mul_zero]

/-- **Full planar $L^2(\mathbb{S}^1 \times \mathbb{R})$ sinogram non-convexity theorem
(Figure 9, Abstract line 74).** For `γ_N ≠ 0`, `v ≠ 0`, and any nonzero continuous
compactly supported unidirectional field `B x = φ x • k` (`‖k‖ = 1`) on `affinePlane η z`, there
exists `M > 1` such that `α ↦ planarSinogramResidualSq γ_N v η hη z (α • B)
(pntmfPlanarForward γ_N v η hη z B)` fails to be convex on `Set.Icc 0 M` and `Set.univ`. -/
theorem not_convexOn_planarSinogramResidualSq
    {γ_N v : ℝ} (hγ : γ_N ≠ 0) (hv : v ≠ 0)
    {η k : EuclideanSpace ℝ (Fin 3)} (hη : ‖η‖ = 1) (hk : ‖k‖ = 1) (z : ℝ)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hB : ∀ y ∈ affinePlane η z, B y = φ y • k)
    (hφ_cont : Continuous (φ ∘ affinePlaneMap η hη z))
    (hφ_supp : HasCompactSupport (φ ∘ affinePlaneMap η hη z))
    (hφ_ne : ∃ x ∈ affinePlane η z, φ x ≠ 0) :
    ∃ M : ℝ, 1 < M ∧
      ¬ ConvexOn ℝ (Set.Icc 0 M) (fun α : ℝ ↦
        planarSinogramResidualSq γ_N v η hη z (α • B) (pntmfPlanarForward γ_N v η hη z B)) ∧
      ¬ ConvexOn ℝ Set.univ (fun α : ℝ ↦
        planarSinogramResidualSq γ_N v η hη z (α • B) (pntmfPlanarForward γ_N v η hη z B)) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := φ ∘ affinePlaneMap η hη z
  have hf_ne : f ≠ 0 := by
    obtain ⟨x, hx, hfx⟩ := hφ_ne; intro hf0
    have h0 := congrFun hf0 (affinePlaneCoord η hη x)
    simp only [f, Function.comp_apply, affinePlaneMap_affinePlaneCoord hη hx, Pi.zero_apply] at h0
    exact hfx h0
  have hex : ∃ (ω₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s₀ : ℝ),
      realRadonTransform f ω₀ s₀ ≠ 0 := by
    by_contra hnone; push Not at hnone
    exact hf_ne (eq_zero_of_realRadonTransform_eq_zero hφ_cont hφ_supp hnone)
  obtain ⟨ω₀, s₀, hω₀⟩ := hex
  let θ₀ : ℝ := (γ_N / v) * realRadonTransform f ω₀ s₀
  have hθ₀ : θ₀ ≠ 0 := mul_ne_zero (div_ne_zero hγ hv) hω₀
  let α₁ : ℝ := 1 + |Real.pi / θ₀|
  have hα₁ : 1 < α₁ := by
    have hp : 0 < |Real.pi / θ₀| := abs_pos.mpr (div_ne_zero Real.pi_ne_zero hθ₀)
    dsimp only [α₁]; linarith
  let J : ℝ → ℝ := fun α ↦
    planarSinogramResidualSq γ_N v η hη z (α • B) (pntmfPlanarForward γ_N v η hη z B)
  let g₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → ℝ := fun q ↦
    4 * (1 - Real.cos ((α₁ - 1) * ((γ_N / v) * realRadonTransform f q.1 q.2)))
  have hg₁_cont : Continuous g₁ := by
    have hrad : Continuous (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
        realRadonTransform f q.1 q.2) :=
      continuous_realRadonTransform_of_continuous_hasCompactSupport hφ_cont hφ_supp
    fun_prop
  have hg₁_pos_pt : g₁ (ω₀, s₀) ≠ 0 := by
    have hval : g₁ (ω₀, s₀) = 8 := by
      dsimp only [g₁]; change 4 * (1 - Real.cos ((α₁ - 1) * θ₀)) = 8
      rw [cos_eq_neg_one_of_one_add_abs_div hθ₀]; norm_num
    rw [hval]; norm_num
  have hopen_pos : radonMeasure2.IsOpenPosMeasure := by rw [radonMeasure2_def]; infer_instance
  have hJ₁_pos : 0 < J α₁ := by
    rw [show J α₁ = ∫ q, g₁ q ∂radonMeasure2 from
      planarSinogramResidualSq_smul_eq_integral γ_N v α₁ hη hk z hB hφ_cont hφ_supp]
    exact integral_pos_of_integrable_nonneg_ne_zero hg₁_cont
      (integrable_planarSinogramResidualSq_smul γ_N v α₁ hη z hφ_cont hφ_supp)
      (fun q ↦ by
        dsimp only [g₁, Pi.zero_apply]
        linarith [Real.cos_le_one ((α₁ - 1) * ((γ_N / v) * realRadonTransform f q.1 q.2))])
      hg₁_pos_pt
  obtain ⟨R, hR, hsupp⟩ := ball_supp_of_hasCompactSupport hφ_supp
  exact not_convexOn_Icc_of_zero_pos_bdd (J := J) (C := 32 * Real.pi * R)
    (by dsimp only [J]; rw [one_smul, planarSinogramResidualSq_self]) hα₁ hJ₁_pos (by positivity)
    (fun α ↦ planarSinogramResidualSq_smul_le γ_N v α hη hk z R hR hB hφ_cont hsupp)

end ResidualNonConvexity

/-! ### 3. Section 10: Modified Newton–Kantorovich Method (MNKM) -/

section MNKMIteration

/-- Undamped Newton–Kantorovich field update `B^{n+1} = B^n + δB^n` (Eq. (18)). -/
@[expose] def mnkmStep (B δB : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := B + δB

lemma mnkmStep_def (B δB : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    mnkmStep B δB = B + δB := rfl

@[simp, grind =] theorem mnkmStep_apply (B δB : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : mnkmStep B δB x = B x + δB x := rfl

/-- Damped Modified Newton–Kantorovich update `B^{n+1} = B^n + α • δB^n` (Eq. (20)). -/
@[expose] def dampedMNKMStep (α : ℝ) (B δB : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := B + α • δB

lemma dampedMNKMStep_def (α : ℝ) (B δB : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    dampedMNKMStep α B δB = B + α • δB := rfl

@[simp, grind =]
theorem dampedMNKMStep_apply (α : ℝ) (B δB : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : dampedMNKMStep α B δB x = B x + α • δB x := rfl

/-- Unit damping recovers `mnkmStep`: `dampedMNKMStep 1 B δB = mnkmStep B δB`. -/
theorem dampedMNKMStep_one (B δB : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    dampedMNKMStep 1 B δB = mnkmStep B δB := by rw [dampedMNKMStep_def, mnkmStep_def, one_smul]

/-- Sequence of damped MNKM iterates from `B₀` with step sizes `α_seq` and directions `δB_seq`. -/
@[expose] def dampedMNKMIterate (B₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (α_seq : ℕ → ℝ) (δB_seq : ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)
  | 0 => B₀
  | n + 1 => dampedMNKMStep (α_seq n) (dampedMNKMIterate B₀ α_seq δB_seq n) (δB_seq n)

@[simp, grind =] theorem dampedMNKMIterate_zero
    (B₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (α_seq : ℕ → ℝ)
    (δB_seq : ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    dampedMNKMIterate B₀ α_seq δB_seq 0 = B₀ := rfl

@[simp, grind =] theorem dampedMNKMIterate_succ
    (B₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (α_seq : ℕ → ℝ)
    (δB_seq : ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (n : ℕ) :
    dampedMNKMIterate B₀ α_seq δB_seq (n + 1) =
      dampedMNKMStep (α_seq n) (dampedMNKMIterate B₀ α_seq δB_seq n) (δB_seq n) := rfl

/-- Exact 3-point quadratic line-search minimizer (Section 10, line 520): the vertex `-b / (2 * a)`
of the quadratic interpolating `(0, r₀)`, `(h, r₁)`, `(2 * h, r₂)`. -/
@[expose] def quadraticLineSearchMinimizer (h r₀ r₁ r₂ : ℝ) : ℝ :=
  h * (3 * r₀ - 4 * r₁ + r₂) / (2 * (r₀ - 2 * r₁ + r₂))

lemma quadraticLineSearchMinimizer_def (h r₀ r₁ r₂ : ℝ) :
    quadraticLineSearchMinimizer h r₀ r₁ r₂ =
      h * (3 * r₀ - 4 * r₁ + r₂) / (2 * (r₀ - 2 * r₁ + r₂)) := rfl

/-- Exact vertex recovery for `q α = a * α ^ 2 + b * α + c` (`a ≠ 0`, `h ≠ 0`):
`quadraticLineSearchMinimizer h (q 0) (q h) (q (2 * h)) = -b / (2 * a)`. -/
theorem eq_quadratic_vertex_of_eval_three {a b c h : ℝ} (ha : a ≠ 0) (hh : h ≠ 0) :
    let q : ℝ → ℝ := fun α ↦ a * α ^ 2 + b * α + c
    quadraticLineSearchMinimizer h (q 0) (q h) (q (2 * h)) = -b / (2 * a) := by
  intro q; rw [quadraticLineSearchMinimizer_def]
  rw [show h * (3 * q 0 - 4 * q h + q (2 * h)) = -2 * b * h ^ 2 by dsimp [q]; ring,
    show 2 * (q 0 - 2 * q h + q (2 * h)) = 4 * a * h ^ 2 by dsimp [q]; ring]
  field_simp [ha, hh]; ring

/-- Global optimality and completing-the-square identity for `quadraticLineSearchMinimizer` when
`0 < a` and `h ≠ 0`. -/
theorem isMinOn_quadraticLineSearchMinimizer {a b c h : ℝ} (ha : 0 < a) (hh : h ≠ 0) :
    let q : ℝ → ℝ := fun α ↦ a * α ^ 2 + b * α + c
    let α_star := quadraticLineSearchMinimizer h (q 0) (q h) (q (2 * h))
    IsMinOn q Set.univ α_star ∧ ∀ α : ℝ, q α = q α_star + a * (α - α_star) ^ 2 := by
  intro q α_star
  have hv : α_star = -b / (2 * a) := eq_quadratic_vertex_of_eval_three ha.ne' hh
  have hsq : ∀ α : ℝ, q α = q α_star + a * (α - α_star) ^ 2 := fun α ↦ by
    rw [hv]; dsimp only [q]; field_simp [ha.ne']; ring
  refine ⟨fun α _ ↦ ?_, hsq⟩
  change q α_star ≤ q α
  rw [hsq α]; linarith [mul_nonneg ha.le (sq_nonneg (α - α_star))]

/-- Unique quadratic interpolation through `(0, r₀), (h, r₁), (2 * h, r₂)` (`h ≠ 0`) with global
`IsMinOn` optimality of `quadraticLineSearchMinimizer h r₀ r₁ r₂` when `0 < r₀ - 2 * r₁ + r₂`. -/
theorem existsUnique_quadratic_of_three_points {h r₀ r₁ r₂ : ℝ} (hh : h ≠ 0) :
    ∃! p : ℝ × ℝ × ℝ,
      let q : ℝ → ℝ := fun α ↦ p.1 * α ^ 2 + p.2.1 * α + p.2.2
      q 0 = r₀ ∧ q h = r₁ ∧ q (2 * h) = r₂ ∧
        (0 < r₀ - 2 * r₁ + r₂ →
          0 < p.1 ∧ IsMinOn q Set.univ (quadraticLineSearchMinimizer h r₀ r₁ r₂)) := by
  let a : ℝ := (r₀ - 2 * r₁ + r₂) / (2 * h ^ 2)
  let b : ℝ := (4 * r₁ - 3 * r₀ - r₂) / (2 * h)
  let c : ℝ := r₀
  refine ⟨(a, b, c), ⟨by dsimp [c]; ring, by dsimp [a, b, c]; field_simp [hh]; ring,
    by dsimp [a, b, c]; field_simp [hh]; ring, fun hconv ↦ ?_⟩, ?_⟩
  · have ha_pos : 0 < a := div_pos hconv (by positivity)
    have hr0 : a * 0 ^ 2 + b * 0 + c = r₀ := by dsimp [c]; ring
    have hr1 : a * h ^ 2 + b * h + c = r₁ := by dsimp [a, b, c]; field_simp [hh]; ring
    have hr2 : a * (2 * h) ^ 2 + b * (2 * h) + c = r₂ := by dsimp [a, b, c]; field_simp [hh]; ring
    exact ⟨ha_pos, by simpa only [hr0, hr1, hr2] using
      (isMinOn_quadraticLineSearchMinimizer (b := b) (c := c) ha_pos hh).1⟩
  · rintro ⟨a', b', c'⟩ ⟨h0, h1, h2, _⟩
    have hc' : c' = c := by simpa only [c] using (by linarith [h0] : c' = r₀)
    have ha' : a' = a := by
      dsimp only [a]; rw [show r₀ - 2 * r₁ + r₂ = 2 * a' * h ^ 2 by rw [← h0, ← h1, ← h2]; ring]
      field_simp [hh]
    have hb' : b' = b := by
      dsimp only [b]; rw [show 4 * r₁ - 3 * r₀ - r₂ = 2 * b' * h by rw [← h0, ← h1, ← h2]; ring]
      field_simp [hh]
    exact Prod.ext ha' (Prod.ext hb' hc')

end MNKMIteration

section OverdeterminedObstructions

/-- **Exact `SO(3)` obstruction at the identity:** for `Q ∈ SO(3)` and `w ∈ ℝ³`,
`H(w) = Q - 1 ↔ Q = 1 ∧ w = 0`. -/
theorem hodgeStar3_eq_sub_one_iff_of_mem_specialOrthogonalGroup
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) :
    hodgeStar3 w = Q - 1 ↔ Q = 1 ∧ w = 0 := by
  constructor
  · intro hw
    have hQtQ : Qᵀ * Q = 1 :=
      Unitary.star_mul_self_of_mem (Matrix.mem_specialOrthogonalGroup_iff.mp hQ).1
    have hskew : (Q - 1)ᵀ = -(Q - 1) := by rw [← hw, transpose_hodgeStar3]
    have hsum : Q + Qᵀ = (2 : ℝ) • 1 := by
      rw [Matrix.transpose_sub, Matrix.transpose_one] at hskew
      ext i j
      have hij := congrFun (congrFun hskew i) j
      simp only [Matrix.sub_apply, Matrix.transpose_apply, Matrix.neg_apply] at hij
      simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
      linarith
    have htr : Matrix.trace Q = 3 := by
      have htr2 := congrArg Matrix.trace hsum
      rw [Matrix.trace_add, Matrix.trace_transpose, Matrix.trace_smul, Matrix.trace_one,
        Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul] at htr2
      linarith
    have htr_sq : Matrix.trace ((Q - 1)ᵀ * (Q - 1)) = 0 := by
      have hmul : (Q - 1)ᵀ * (Q - 1) = 1 - Q - Qᵀ + 1 := by
        rw [Matrix.transpose_sub, Matrix.transpose_one, sub_mul, mul_sub, mul_sub, hQtQ,
          mul_one, one_mul, one_mul]; abel
      rw [hmul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_transpose,
        Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, htr]
      norm_num
    have hQ1 : Q = 1 := by
      rw [← matrixFrobNormSq_eq_trace, matrixFrobNormSq_eq_zero_iff] at htr_sq
      exact sub_eq_zero.mp htr_sq
    exact ⟨hQ1, hodgeStar3_eq_zero.mp (by simpa [hQ1] using hw)⟩
  · rintro ⟨rfl, rfl⟩; simp

/-- **Exact `SO(3)` obstruction for left-multiplied Newton equations:**
for `Q₁, Q₂ ∈ SO(3)` and `w ∈ ℝ³`, `Q₂ * H(w) = Q₁ - Q₂ ↔ Q₁ = Q₂ ∧ w = 0`. -/
theorem mul_hodgeStar3_eq_sub_iff_of_mem_specialOrthogonalGroup
    {Q₁ Q₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ₁ : Q₁ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hQ₂ : Q₂ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) :
    Q₂ * hodgeStar3 w = Q₁ - Q₂ ↔ Q₁ = Q₂ ∧ w = 0 := by
  have h2_orth := (Matrix.mem_specialOrthogonalGroup_iff.mp hQ₂).1
  have h2t2 : Q₂ᵀ * Q₂ = 1 := Unitary.star_mul_self_of_mem h2_orth
  have h22t : Q₂ * Q₂ᵀ = 1 := Unitary.mul_star_self_of_mem h2_orth
  have hR_so : Q₂ᵀ * Q₁ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := Submonoid.mul_mem _
    (Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨Unitary.star_mem h2_orth,
      by rw [Matrix.det_transpose, (Matrix.mem_specialOrthogonalGroup_iff.mp hQ₂).2]⟩) hQ₁
  have hconj : Q₂ * hodgeStar3 w = Q₁ - Q₂ ↔ hodgeStar3 w = Q₂ᵀ * Q₁ - 1 := by
    constructor
    · intro h
      have hm := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ Q₂ᵀ * M) h
      simpa only [← mul_assoc, h2t2, one_mul, mul_sub] using hm
    · intro h
      have hm := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ Q₂ * M) h
      simpa only [mul_sub, mul_one, ← mul_assoc, h22t, one_mul] using hm
  rw [hconj, hodgeStar3_eq_sub_one_iff_of_mem_specialOrthogonalGroup hR_so]
  constructor
  · rintro ⟨hR, hw⟩
    have hm := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ Q₂ * M) hR
    exact ⟨by simpa only [← mul_assoc, h22t, one_mul, mul_one] using hm, hw⟩
  · rintro ⟨rfl, hw⟩; exact ⟨h2t2, hw⟩

/-- Symmetric-part, trace, and diagonal constraints forced by `hodgeStar3 w = Q₁ - Q₂`. -/
theorem symm_eq_of_hodgeStar3_eq_sub {Q₁ Q₂ : Matrix (Fin 3) (Fin 3) ℝ}
    {w : EuclideanSpace ℝ (Fin 3)} (h : hodgeStar3 w = Q₁ - Q₂) :
    Q₁ + Q₁ᵀ = Q₂ + Q₂ᵀ ∧ Matrix.trace Q₁ = Matrix.trace Q₂ ∧ ∀ i : Fin 3, Q₁ i i = Q₂ i i := by
  have hskew : (Q₁ - Q₂)ᵀ = -(Q₁ - Q₂) := by rw [← h, transpose_hodgeStar3]
  have hsymm : Q₁ + Q₁ᵀ = Q₂ + Q₂ᵀ := by
    rw [Matrix.transpose_sub] at hskew
    ext i j
    have hij := congrFun (congrFun hskew i) j
    simp only [Matrix.sub_apply, Matrix.transpose_apply, Matrix.neg_apply] at hij
    simp only [Matrix.add_apply, Matrix.transpose_apply]; linarith
  have htr : Matrix.trace Q₁ = Matrix.trace Q₂ := by
    have h0 := congrArg Matrix.trace h
    rw [trace_hodgeStar3, Matrix.trace_sub] at h0; linarith
  have hdiag : ∀ i : Fin 3, Q₁ i i = Q₂ i i := fun i ↦ by
    have hii := congrFun (congrFun h i) i
    rw [hodgeStar3_apply_same, Matrix.sub_apply] at hii; linarith
  exact ⟨hsymm, htr, hdiag⟩

/-- **Counterexample to general `SO(3)` difference rigidity:** `hodgeStar3 w = Q₁ - Q₂`
can hold with `Q₁, Q₂ ∈ SO(3)`, `Q₁ ≠ Q₂`, and `w ≠ 0` when `Q₁ = Q₂ᵀ`. -/
theorem exists_hodgeStar3_eq_sub_ne_of_mem_specialOrthogonalGroup :
    ∃ (Q₁ Q₂ : Matrix (Fin 3) (Fin 3) ℝ) (w : EuclideanSpace ℝ (Fin 3)),
      Q₁ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      Q₂ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      hodgeStar3 w = Q₁ - Q₂ ∧ Q₁ ≠ Q₂ ∧ w ≠ 0 := by
  let k : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have hk : ‖k‖ = 1 := by simp [k]
  let Q₁ := rodriguesRotation k (Real.pi / 2)
  let Q₂ := rodriguesRotation k (-(Real.pi / 2))
  let w : EuclideanSpace ℝ (Fin 3) := (2 : ℝ) • k
  refine ⟨Q₁, Q₂, w, rodriguesRotation_mem_specialOrthogonalGroup hk _,
    rodriguesRotation_mem_specialOrthogonalGroup hk _, ?_, ?_, ?_⟩
  · dsimp only [Q₁, Q₂, w]
    rw [rodriguesRotation_def, rodriguesRotation_def, Real.sin_pi_div_two,
      Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two, Real.cos_neg, Real.cos_pi_div_two,
      hodgeStar3_smul]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  · intro heq
    have h01 := congrFun (congrFun heq 0) 1
    have hH : hodgeStar3 k 0 1 = 1 := by rw [hodgeStar3_eq_of]; simp [k]
    have hH2 : (hodgeStar3 k ^ 2) 0 1 = 0 := by
      rw [pow_two, Matrix.mul_apply, Fin.sum_univ_three, hodgeStar3_eq_of]; simp [k]
    dsimp only [Q₁, Q₂] at h01
    rw [rodriguesRotation_def, rodriguesRotation_def] at h01
    simp only [Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_neg, Real.cos_neg,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hH, hH2] at h01
    norm_num at h01
  · exact smul_ne_zero two_ne_zero fun h ↦ by rw [h, norm_zero] at hk; norm_num at hk

/-- **Overdetermined obstruction for Eq. (19) at step `n = 0` (`B_n = 0`):**
`dPntmfForwardMap γ_N v 0 δB x ξ = S_meas - pntmfForwardMap γ_N v 0 x ξ` holds iff
`S_meas = 1` and `∫ s : ℝ, δB (x + s • ξ) = 0`. -/
theorem dPntmfForwardMap_zero_eq_sub_self_iff {γ_N v : ℝ} (hγ : γ_N ≠ 0) (hv : v ≠ 0)
    (δB : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x ξ : EuclideanSpace ℝ (Fin 3)) {S_meas : Matrix (Fin 3) (Fin 3) ℝ}
    (hS : S_meas ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    dPntmfForwardMap γ_N v 0 δB x ξ = S_meas - pntmfForwardMap γ_N v 0 x ξ ↔
      S_meas = 1 ∧ ∫ s : ℝ, δB (x + s • ξ) = 0 := by
  have hc : γ_N / v ≠ 0 := div_ne_zero hγ hv
  rw [dPntmfForwardMap_zero, pntmfForwardMap_zero, ← hodgeStar3_smul,
    hodgeStar3_eq_sub_one_iff_of_mem_specialOrthogonalGroup hS, smul_eq_zero, or_iff_right hc]

/-- **Overdetermined obstruction for full-Newton linearization `D S_{B_n}(δB) = S_meas - S(B_n)`:**
for `S_meas ∈ SO(3)`, `γ_N ≠ 0`, `v ≠ 0`, and `B_n` continuous with compact ray support,
`dPntmfForwardMap γ_N v B_n δB x ξ = S_meas - pntmfForwardMap γ_N v B_n x ξ` iff
`S_meas = pntmfForwardMap γ_N v B_n x ξ` and the attenuated ray integral of `δB` vanishes. -/
theorem dPntmfForwardMap_eq_sub_iff {γ_N v : ℝ} (hγ : γ_N ≠ 0) (hv : v ≠ 0)
    {B_n δB : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x ξ : EuclideanSpace ℝ (Fin 3)} {L : ℝ}
    (hB : Continuous (fun s : ℝ ↦ B_n (x + s • ξ)))
    (hsupp : ∀ s : ℝ, L ≤ |s| → B_n (x + s • ξ) = 0)
    {S_meas : Matrix (Fin 3) (Fin 3) ℝ}
    (hS : S_meas ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    dPntmfForwardMap γ_N v B_n δB x ξ = S_meas - pntmfForwardMap γ_N v B_n x ξ ↔
      S_meas = pntmfForwardMap γ_N v B_n x ξ ∧
        ∫ s : ℝ, WithLp.toLp 2 ((spinTransportMatrix γ_N v B_n (x + s • ξ) ξ)ᵀ *ᵥ
          (δB (x + s • ξ)).ofLp) = 0 := by
  have hc : γ_N / v ≠ 0 := div_ne_zero hγ hv
  have hS_so := pntmfForwardMap_mem_specialOrthogonalGroup (γ_N := γ_N) (v := v) hB hsupp
  rw [dPntmfForwardMap_def, ← Matrix.mul_smul, ← hodgeStar3_smul,
    mul_hodgeStar3_eq_sub_iff_of_mem_specialOrthogonalGroup hS hS_so, smul_eq_zero, or_iff_right hc]

/-- **Symmetric-part obstruction for raw Eq. (19):** any solution `δB`
to `dPntmfForwardMap γ_N v 0 δB x ξ = S_meas - pntmfForwardMap γ_N v B_n x ξ` forces `S_meas`
and `pntmfForwardMap γ_N v B_n x ξ` to have equal symmetric parts, traces, and diagonals. -/
theorem add_transpose_eq_of_dPntmfForwardMap_zero_eq_sub (γ_N v : ℝ)
    {B_n δB : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x ξ : EuclideanSpace ℝ (Fin 3)} {S_meas : Matrix (Fin 3) (Fin 3) ℝ}
    (h : dPntmfForwardMap γ_N v 0 δB x ξ = S_meas - pntmfForwardMap γ_N v B_n x ξ) :
    S_meas + S_measᵀ = pntmfForwardMap γ_N v B_n x ξ + (pntmfForwardMap γ_N v B_n x ξ)ᵀ ∧
      Matrix.trace S_meas = Matrix.trace (pntmfForwardMap γ_N v B_n x ξ) ∧
      ∀ i : Fin 3, S_meas i i = pntmfForwardMap γ_N v B_n x ξ i i := by
  rw [dPntmfForwardMap_zero, ← hodgeStar3_smul] at h; exact symm_eq_of_hodgeStar3_eq_sub h

end OverdeterminedObstructions

section CyclicRadonMNKM

/-- Cyclic Radon Modified Newton–Kantorovich update predicate (Algorithm 1,
line 530): on `affinePlane η z`, the three planar Radon components of `δB` equal `(v / γ_N)` times
the cyclic `(0, 1)`, `(1, 2)`, `(2, 0)` entries of `S_meas ω s - pntmfPlanarForward ... B_n ω s`. -/
@[expose]
def IsCyclicRadonMNKMUpdate (γ_N v : ℝ) (η : EuclideanSpace ℝ (Fin 3)) (hη : ‖η‖ = 1) (z : ℝ)
    (S_meas : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (B_n δB : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ),
    let Δ := S_meas ω s - pntmfPlanarForward γ_N v η hη z B_n ω s
    realRadonTransform (fun p ↦ δB (affinePlaneMap η hη z p) 2) ω s = (v / γ_N) * Δ 0 1 ∧
      realRadonTransform (fun p ↦ δB (affinePlaneMap η hη z p) 0) ω s = (v / γ_N) * Δ 1 2 ∧
      realRadonTransform (fun p ↦ δB (affinePlaneMap η hη z p) 1) ω s = (v / γ_N) * Δ 2 0

lemma isCyclicRadonMNKMUpdate_def (γ_N v : ℝ) (η : EuclideanSpace ℝ (Fin 3)) (hη : ‖η‖ = 1)
    (z : ℝ)
    (S_meas : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (B_n δB : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsCyclicRadonMNKMUpdate γ_N v η hη z S_meas B_n δB ↔
      ∀ (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ),
        let Δ := S_meas ω s - pntmfPlanarForward γ_N v η hη z B_n ω s
        realRadonTransform (fun p ↦ δB (affinePlaneMap η hη z p) 2) ω s = (v / γ_N) * Δ 0 1 ∧
          realRadonTransform (fun p ↦ δB (affinePlaneMap η hη z p) 0) ω s = (v / γ_N) * Δ 1 2 ∧
          realRadonTransform (fun p ↦ δB (affinePlaneMap η hη z p) 1) ω s =
            (v / γ_N) * Δ 2 0 := Iff.rfl

private lemma integrable_coord_ray_of_continuous_hasCompactSupport
    {G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hGc : Continuous G) (hGs : HasCompactSupport G)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ) (i : Fin 3) :
    Integrable (fun t : ℝ ↦ G (s • ω.1 + t • perpUnit2 ω.1) i) volume := by
  obtain ⟨R, _, hsupp⟩ := ball_supp_of_hasCompactSupport hGs
  refine ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).continuous.comp
    (hGc.comp (continuous_const.add (continuous_id.smul
      continuous_const)))).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a := -(R + ‖s • ω.1‖ + 1))
      (b := R + ‖s • ω.1‖ + 1)) fun t ht ↦ ?_)
  have hmem : s • ω.1 + t • perpUnit2 ω.1 ∉ Metric.closedBall 0 R := by
    intro hm; rw [Metric.mem_closedBall, dist_zero_right] at hm
    have htri : |t| = ‖(s • ω.1 + t • perpUnit2 ω.1) - s • ω.1‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, norm_perpUnit2,
        norm_eq_of_mem_sphere ω, mul_one]
    have hle : |t| ≤ ‖s • ω.1 + t • perpUnit2 ω.1‖ + ‖s • ω.1‖ := htri ▸ norm_sub_le _ _
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with h | h
    · linarith [(by linarith : R + ‖s • ω.1‖ + 1 < -t).trans_le (neg_le_abs t)]
    · linarith [h.trans_le (le_abs_self t)]
  simp [hsupp _ hmem]

/-- Unconditional standard Lean axioms uniqueness of the MNKM update `δB` on `affinePlane η z` among
  fields
continuous with compact support on `affinePlane η z`. -/
theorem eqOn_affinePlane_of_isCyclicRadonMNKMUpdate
    {γ_N v : ℝ} {η : EuclideanSpace ℝ (Fin 3)} (hη : ‖η‖ = 1) {z : ℝ}
    {S_meas : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {B_n δB₁ δB₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h₁_cont : Continuous (δB₁ ∘ affinePlaneMap η hη z))
    (h₁_supp : HasCompactSupport (δB₁ ∘ affinePlaneMap η hη z))
    (h₂_cont : Continuous (δB₂ ∘ affinePlaneMap η hη z))
    (h₂_supp : HasCompactSupport (δB₂ ∘ affinePlaneMap η hη z))
    (h₁ : IsCyclicRadonMNKMUpdate γ_N v η hη z S_meas B_n δB₁)
    (h₂ : IsCyclicRadonMNKMUpdate γ_N v η hη z S_meas B_n δB₂) :
    Set.EqOn δB₁ δB₂ (affinePlane η z) := by
  let F := (δB₁ - δB₂) ∘ affinePlaneMap η hη z
  have hF_zero : F = 0 := eq_zero_of_realRadonTransform_coord_eq_zero (h₁_cont.sub h₂_cont)
    (h₁_supp.sub h₂_supp) fun i ω s ↦ by
      have hsub : realRadonTransform (fun p ↦ F p i) ω s =
          realRadonTransform (fun p ↦ δB₁ (affinePlaneMap η hη z p) i) ω s -
          realRadonTransform (fun p ↦ δB₂ (affinePlaneMap η hη z p) i) ω s := by
        simp only [realRadonTransform_apply, F, Function.comp_apply, Pi.sub_apply, PiLp.sub_apply]
        exact integral_sub
          (integrable_coord_ray_of_continuous_hasCompactSupport h₁_cont h₁_supp ω s i)
          (integrable_coord_ray_of_continuous_hasCompactSupport h₂_cont h₂_supp ω s i)
      rw [hsub]
      obtain ⟨h1_2, h1_0, h1_1⟩ := h₁ ω s; obtain ⟨h2_2, h2_0, h2_1⟩ := h₂ ω s
      fin_cases i
      · change realRadonTransform (fun p ↦ δB₁ (affinePlaneMap η hη z p) 0) ω s -
          realRadonTransform (fun p ↦ δB₂ (affinePlaneMap η hη z p) 0) ω s = 0
        linarith
      · change realRadonTransform (fun p ↦ δB₁ (affinePlaneMap η hη z p) 1) ω s -
          realRadonTransform (fun p ↦ δB₂ (affinePlaneMap η hη z p) 1) ω s = 0
        linarith
      · change realRadonTransform (fun p ↦ δB₁ (affinePlaneMap η hη z p) 2) ω s -
          realRadonTransform (fun p ↦ δB₂ (affinePlaneMap η hη z p) 2) ω s = 0
        linarith
  intro x hx
  have h0 := congrFun hF_zero (affinePlaneCoord η hη x)
  simpa only [F, Function.comp_apply, affinePlaneMap_affinePlaneCoord hη hx, Pi.sub_apply,
    Pi.zero_apply, sub_eq_zero] using h0

/-- The zero field `0` is always a valid cyclic Radon MNKM update at the exact solution `B`. -/
theorem isCyclicRadonMNKMUpdate_self (γ_N v : ℝ) (η : EuclideanSpace ℝ (Fin 3)) (hη : ‖η‖ = 1)
    (z : ℝ) (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsCyclicRadonMNKMUpdate γ_N v η hη z (pntmfPlanarForward γ_N v η hη z B) B 0 := by
  intro ω s; simp

/-- At exact data `S_meas = pntmfPlanarForward γ_N v η hη z B` and `B_n = B`, any continuous
compactly supported cyclic Radon MNKM update `δB` vanishes identically on `affinePlane η z`. -/
theorem eqOn_affinePlane_zero_of_isCyclicRadonMNKMUpdate_self
    {γ_N v : ℝ} {η : EuclideanSpace ℝ (Fin 3)} (hη : ‖η‖ = 1) {z : ℝ}
    {B δB : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hδ_cont : Continuous (δB ∘ affinePlaneMap η hη z))
    (hδ_supp : HasCompactSupport (δB ∘ affinePlaneMap η hη z))
    (hupd : IsCyclicRadonMNKMUpdate γ_N v η hη z (pntmfPlanarForward γ_N v η hη z B) B δB) :
    (∀ x ∈ affinePlane η z, δB x = 0) ∧
      Set.EqOn (mnkmStep B δB) B (affinePlane η z) ∧
      ∀ α : ℝ, Set.EqOn (dampedMNKMStep α B δB) B (affinePlane η z) := by
  have heq : Set.EqOn δB 0 (affinePlane η z) :=
    eqOn_affinePlane_of_isCyclicRadonMNKMUpdate hη hδ_cont hδ_supp continuous_const
      HasCompactSupport.zero hupd (isCyclicRadonMNKMUpdate_self γ_N v η hη z B)
  refine ⟨heq, fun x hx ↦ ?_, fun α x hx ↦ ?_⟩
  · rw [mnkmStep_apply, heq hx, Pi.zero_apply, add_zero]
  · rw [dampedMNKMStep_apply, heq hx, Pi.zero_apply, smul_zero, add_zero]

private lemma abs_sub_mul_div_le {γ_N v r s₀ K : ℝ} (hγ : γ_N ≠ 0) (hv : v ≠ 0)
    (hb : |s₀ - (γ_N / v) * r| ≤ (1 / 2 : ℝ) * (|γ_N / v| * K) ^ 2) :
    |(v / γ_N) * s₀ - r| ≤ (|γ_N| / (2 * |v|)) * K ^ 2 := by
  have hcoeff : |v / γ_N| * ((1 / 2 : ℝ) * (|γ_N / v| * K) ^ 2) = (|γ_N| / (2 * |v|)) * K ^ 2 := by
    rw [abs_div, abs_div, mul_pow, div_pow, div_eq_mul_inv]
    field_simp [abs_ne_zero.mpr hγ, abs_ne_zero.mpr hv]
  rw [show (v / γ_N) * s₀ - r = (v / γ_N) * (s₀ - (γ_N / v) * r) by field_simp [hγ, hv], abs_mul]
  exact (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans_eq hcoeff

/-- **First-iterate weak-field Radon accuracy bound (Section 10):** starting from `B⁰ = 0` with
unit damping `α = 1` (`B₁ = dampedMNKMStep 1 0 δB₀`), the Radon error of `B₁ - B_true` in every
component `i : Fin 3` is bounded by `(|γ_N| / (2 * |v|)) * (∫ t, ‖B_true ...‖) ^ 2`. -/
theorem abs_realRadonTransform_firstIterate_sub_le
    {γ_N v : ℝ} (hγ : γ_N ≠ 0) (hv : v ≠ 0)
    {η : EuclideanSpace ℝ (Fin 3)} (hη : ‖η‖ = 1) {z : ℝ}
    {B_true δB₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hB_cont : Continuous (B_true ∘ affinePlaneMap η hη z))
    (hB_supp : HasCompactSupport (B_true ∘ affinePlaneMap η hη z))
    (hδ_cont : Continuous (δB₀ ∘ affinePlaneMap η hη z))
    (hδ_supp : HasCompactSupport (δB₀ ∘ affinePlaneMap η hη z))
    (hupd : IsCyclicRadonMNKMUpdate γ_N v η hη z
      (pntmfPlanarForward γ_N v η hη z B_true) 0 δB₀)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ) (i : Fin 3) :
    let B₁ := dampedMNKMStep 1 0 δB₀
    |realRadonTransform (fun p ↦ (B₁ (affinePlaneMap η hη z p) -
        B_true (affinePlaneMap η hη z p)) i) ω s| ≤
      (|γ_N| / (2 * |v|)) *
        (∫ t : ℝ, ‖B_true (affinePlaneMap η hη z (s • ω.1 + t • perpUnit2 ω.1))‖) ^ 2 := by
  intro B₁
  have hB1_eq : ∀ y, B₁ y = δB₀ y := fun y ↦ by
    change dampedMNKMStep 1 0 δB₀ y = δB₀ y
    rw [dampedMNKMStep_apply, Pi.zero_apply, one_smul, zero_add]
  have hS0 : pntmfPlanarForward γ_N v η hη z 0 ω s = 1 := by
    rw [pntmfPlanarForward_def, pntmfForwardMap_zero]
  have hsub : realRadonTransform (fun p ↦ (B₁ (affinePlaneMap η hη z p) -
      B_true (affinePlaneMap η hη z p)) i) ω s =
      realRadonTransform (fun p ↦ δB₀ (affinePlaneMap η hη z p) i) ω s -
      realRadonTransform (fun p ↦ B_true (affinePlaneMap η hη z p) i) ω s := by
    simp only [realRadonTransform_apply, hB1_eq, PiLp.sub_apply]
    exact integral_sub (integrable_coord_ray_of_continuous_hasCompactSupport hδ_cont hδ_supp ω s i)
      (integrable_coord_ray_of_continuous_hasCompactSupport hB_cont hB_supp ω s i)
  rw [hsub]
  obtain ⟨h01, h12, h20⟩ := hupd ω s
  rw [hS0] at h01 h12 h20
  obtain ⟨hb01, hb12, hb20⟩ := pntmfPlanarForward_entry_sub_realRadonTransform_le
    (γ_N := γ_N) (v := v) hη z hB_cont hB_supp ω s
  fin_cases i
  · change |realRadonTransform (fun p ↦ δB₀ (affinePlaneMap η hη z p) 0) ω s -
        realRadonTransform (fun p ↦ B_true (affinePlaneMap η hη z p) 0) ω s| ≤ _
    rw [h12, Matrix.sub_apply, Matrix.one_apply_ne (by decide), sub_zero]
    exact abs_sub_mul_div_le hγ hv hb12
  · change |realRadonTransform (fun p ↦ δB₀ (affinePlaneMap η hη z p) 1) ω s -
        realRadonTransform (fun p ↦ B_true (affinePlaneMap η hη z p) 1) ω s| ≤ _
    rw [h20, Matrix.sub_apply, Matrix.one_apply_ne (by decide), sub_zero]
    exact abs_sub_mul_div_le hγ hv hb20
  · change |realRadonTransform (fun p ↦ δB₀ (affinePlaneMap η hη z p) 2) ω s -
        realRadonTransform (fun p ↦ B_true (affinePlaneMap η hη z p) 2) ω s| ≤ _
    rw [h01, Matrix.sub_apply, Matrix.one_apply_ne (by decide), sub_zero]
    exact abs_sub_mul_div_le hγ hv hb01

/-- **$\pi$-rotation skew-projection symmetry (Section 10, lines 568, 600):**
`(rodriguesRotation k Real.pi)ᵀ = rodriguesRotation k Real.pi` for every axis `k`. -/
theorem rodriguesRotation_pi_isSymm (k : EuclideanSpace ℝ (Fin 3)) :
    (rodriguesRotation k Real.pi)ᵀ = rodriguesRotation k Real.pi := by
  rw [transpose_rodriguesRotation, ← rodriguesRotation_add_two_pi]; ring_nf

/-- **$2\pi$-wrapping and $\pi$-rotation zero-update failure of cyclic Radon MNKM.**
For `γ_N ≠ 0`, `v ≠ 0`, and `affinePlane η z` (`‖η‖ = 1`), there exist globally $C^\infty$
compactly supported nonzero magnetic fields `B_wrap` and `B_flip` where along every ray through
`z • η` (`s = 0`), all three cyclic MNKM update components vanish at `B⁰ = 0` (`δB = 0`). -/
theorem exists_contDiff_hasCompactSupport_phaseWrapping_mnkm_zero_update
    {γ_N v : ℝ} (hγ : γ_N ≠ 0) (hv : v ≠ 0)
    {η : EuclideanSpace ℝ (Fin 3)} (hη : ‖η‖ = 1) (z : ℝ) :
    ∃ (B_wrap B_flip : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      ContDiff ℝ (⊤ : ℕ∞) B_wrap ∧ HasCompactSupport B_wrap ∧ B_wrap (z • η) ≠ 0 ∧
      ContDiff ℝ (⊤ : ℕ∞) B_flip ∧ HasCompactSupport B_flip ∧ B_flip (z • η) ≠ 0 ∧
      (∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        pntmfPlanarForward γ_N v η hη z B_wrap ω 0 = 1 ∧
        let Δ_w := pntmfPlanarForward γ_N v η hη z B_wrap ω 0 -
          pntmfPlanarForward γ_N v η hη z 0 ω 0
        (v / γ_N) * Δ_w 0 1 = 0 ∧ (v / γ_N) * Δ_w 1 2 = 0 ∧ (v / γ_N) * Δ_w 2 0 = 0) ∧
      (∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        pntmfPlanarForward γ_N v η hη z B_flip ω 0 ≠ 1 ∧
        let Δ_f := pntmfPlanarForward γ_N v η hη z B_flip ω 0 -
          pntmfPlanarForward γ_N v η hη z 0 ω 0
        (v / γ_N) * Δ_f 0 1 = 0 ∧ (v / γ_N) * Δ_f 1 2 = 0 ∧ (v / γ_N) * Δ_f 2 0 = 0) := by
  let b₁ : ContDiffBump (0 : ℝ) := ⟨1, 4, by norm_num, by norm_num⟩
  let r2 : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ⟪x - z • η, x - z • η⟫_ℝ
  let ψ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ b₁ (r2 x)
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := (b₁.contDiff (n := (⊤ : ℕ∞))).comp
    ((contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const))
  have hψ_supp : HasCompactSupport ψ :=
    HasCompactSupport.intro (isCompact_closedBall (z • η) 2) fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx
      refine b₁.zero_of_le_dist ?_
      dsimp only [r2]
      rw [Real.dist_eq, sub_zero, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]
      nlinarith [norm_nonneg (x - z • η)]
  have hψ_z : ψ (z • η) = 1 := by
    have hr0 : r2 (z • η) = 0 := by simp [r2]
    change b₁ (r2 (z • η)) = 1; rw [hr0]
    exact b₁.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  have hψ_plane : ∀ (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (t : ℝ),
      ψ (affinePlaneMap η hη z ((0 : ℝ) • ω.1 + t • perpUnit2 ω.1)) = b₁ (t ^ 2) := fun ω t ↦ by
    have hr : r2 (affinePlaneMap η hη z ((0 : ℝ) • ω.1 + t • perpUnit2 ω.1)) = t ^ 2 := by
      dsimp only [r2]
      rw [affinePlaneMap_apply, add_sub_cancel_left, real_inner_self_eq_norm_sq,
        norm_planeTangentIsometry, zero_smul, zero_add, norm_smul, Real.norm_eq_abs,
        norm_perpUnit2, norm_eq_of_mem_sphere ω, mul_one, sq_abs]
    simp only [ψ, hr]
  let I₀ : ℝ := ∫ t : ℝ, (b₁ (t ^ 2) : ℝ)
  have hI₀_pos : 0 < I₀ := integral_Icc_one_le_of_bump (b₁.continuous.comp (continuous_pow 2))
    (HasCompactSupport.intro (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) fun t ht ↦ by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      refine b₁.zero_of_le_dist ?_
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg t)]; rcases ht with h | h <;> nlinarith)
    (fun t ↦ b₁.nonneg) (fun t ht ↦ by
      have hm : (t ^ 2 : ℝ) ∈ Metric.closedBall 0 b₁.rIn := by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg t)]
        change t ^ 2 ≤ 1; nlinarith [ht.1, ht.2]
      rw [b₁.one_of_mem_closedBall hm])
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have he₂ : ‖e₂‖ = 1 := by simp [e₂]
  have he₂_ne : e₂ ≠ 0 := fun h ↦ by rw [h, norm_zero] at he₂; norm_num at he₂
  have hγv : γ_N / v ≠ 0 := div_ne_zero hγ hv
  let c_w : ℝ := (2 * Real.pi) / ((γ_N / v) * I₀)
  let c_f : ℝ := Real.pi / ((γ_N / v) * I₀)
  have hc_w_ne : c_w ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    (mul_ne_zero hγv hI₀_pos.ne')
  have hc_f_ne : c_f ≠ 0 := div_ne_zero Real.pi_ne_zero (mul_ne_zero hγv hI₀_pos.ne')
  have hS_scale : ∀ (c : ℝ) (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      pntmfPlanarForward γ_N v η hη z (fun x ↦ (c * ψ x) • e₂) ω 0 =
        rodriguesRotation e₂ ((γ_N / v) * (c * I₀)) := fun c ω ↦ by
    rw [pntmfPlanarForward_unidirectional γ_N v hη he₂ z (φ := fun x ↦ c * ψ x)
      (fun _ _ ↦ rfl) ((continuous_const.mul hψ_smooth.continuous).comp
        (contDiff_affinePlaneMap η hη z).continuous)
      ((hψ_supp.comp_left (mul_zero c)).comp_isClosedEmbedding
        (isometry_affinePlaneMap η hη z).isClosedEmbedding),
      realRadonTransform_apply]
    simp_rw [Function.comp_apply, hψ_plane ω, integral_const_mul]; rfl
  have hS0 : ∀ ω, pntmfPlanarForward γ_N v η hη z 0 ω 0 = 1 := fun ω ↦ by
    rw [pntmfPlanarForward_def, pntmfForwardMap_zero]
  have hBw_z : (c_w * ψ (z • η)) • e₂ ≠ 0 := by
    rw [hψ_z, mul_one]; exact smul_ne_zero hc_w_ne he₂_ne
  have hBf_z : (c_f * ψ (z • η)) • e₂ ≠ 0 := by
    rw [hψ_z, mul_one]; exact smul_ne_zero hc_f_ne he₂_ne
  refine ⟨fun x ↦ (c_w * ψ x) • e₂, fun x ↦ (c_f * ψ x) • e₂,
    (contDiff_const.mul hψ_smooth).smul contDiff_const,
    (hψ_supp.comp_left (mul_zero c_w)).smul_right, hBw_z,
    (contDiff_const.mul hψ_smooth).smul contDiff_const,
    (hψ_supp.comp_left (mul_zero c_f)).smul_right, hBf_z, fun ω ↦ ?_, fun ω ↦ ?_⟩
  · have hS : pntmfPlanarForward γ_N v η hη z (fun x ↦ (c_w * ψ x) • e₂) ω 0 = 1 := by
      rw [hS_scale c_w ω, show (γ_N / v) * (c_w * I₀) = 2 * Real.pi by
        dsimp only [c_w]; field_simp [hγv, hI₀_pos.ne'], rodriguesRotation_two_pi]
    refine ⟨hS, ?_, ?_, ?_⟩ <;> simp [hS, hS0 ω]
  · have hS : pntmfPlanarForward γ_N v η hη z (fun x ↦ (c_f * ψ x) • e₂) ω 0 =
        rodriguesRotation e₂ Real.pi := by
      rw [hS_scale c_f ω, show (γ_N / v) * (c_f * I₀) = Real.pi by
        dsimp only [c_f]; field_simp [hγv, hI₀_pos.ne']]
    have hS_ne : pntmfPlanarForward γ_N v η hη z (fun x ↦ (c_f * ψ x) • e₂) ω 0 ≠ 1 := by
      rw [hS]; intro heq; have h00 := congrFun (congrFun heq 0) 0
      simp only [e₂, rodriguesRotation_e2_zero_zero, Real.cos_pi, Matrix.one_apply_eq] at h00
      norm_num at h00
    have hH2e2 : hodgeStar3 e₂ ^ 2 = Matrix.of ![![-1, 0, 0], ![0, -1, 0], ![0, 0, 0]] := by
      have hHe2 : hodgeStar3 e₂ = Matrix.of ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]] := by
        rw [hodgeStar3_eq_of]; ext i j; fin_cases i <;> fin_cases j <;> simp [e₂]
      rw [pow_two, hHe2]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three]
    have hR_off : rodriguesRotation e₂ Real.pi 0 1 = 0 ∧
        rodriguesRotation e₂ Real.pi 1 2 = 0 ∧
        rodriguesRotation e₂ Real.pi 2 0 = 0 := by
      rw [rodriguesRotation_def, Real.sin_pi, Real.cos_pi, hH2e2]
      refine ⟨?_, ?_, ?_⟩ <;> simp
    refine ⟨hS_ne, ?_, ?_, ?_⟩ <;> simp [hS, hS0 ω, hR_off.1, hR_off.2.1, hR_off.2.2]
end CyclicRadonMNKM
end Papers.arxiv_1903_10884
