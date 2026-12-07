module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Okyere, J. D. Ankamah, A. K. Hunkpe, D.
   Mensah, "Deterministic Epidemic Models For Ebola Infection With Time-dependent Controls",
   arXiv:1908.07974v2, https://arxiv.org/abs/1908.07974v2. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1908_07974.ControlledExistence

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Optimal Control of the Scaled SIR Ebola Epidemic Model

This module formalizes Sections 2.1 and 2.2 of E. Okyere, J. D. Ankamah, A. K. Hunkpe, and D.
Mensah, *Deterministic Epidemic Models For Ebola Infection With Time-dependent Controls*
(`arXiv:1908.07974v2`):

- **SIR Optimal Control Strategy 1 (Section 2.1)**: Vaccination control `η ∈ G₁` minimizing
  `J(η) = ∫_0^{tf} [i(t) + (B / 2) η(t)^2] dt` (Eq. `(4)`) subject to the controlled SIR system
  Eq. `(5)`, Hamiltonian Eq. `(6)`, and **Theorem 1** (`sir_strategy1_optimal_control`,
  Eqs. `(8)`–`(9)`).
- **SIR Optimal Control Strategy 2 (Section 2.2)**: Treatment and educational campaign control
  pair `(η₁, η₂) ∈ G₂` minimizing
  `J(η₁, η₂) = ∫_0^{tf} [C₁ i(t) + (C₂ / 2) η₁(t)^2 + (C₃ / 2) η₂(t)^2] dt` (Eq. `(13)`) subject
  to Eq. `(14)`, Hamiltonian Eq. `(15)`, and **Theorem 2** (`sir_strategy2_optimal_control`,
  Eqs. `(17)`–`(18)`, together with Remark 1 noting the parallel Pontryagin derivation).
- **Non-vacuity witness (`sir_optimal_control_nonvacuous`)**: Instantiation at the paper's Ebola
  simulation parameters (`ν = 0.2, δ = 0.1, s₀ = 0.95, i₀ = 0.05, r₀ = 0, B = 1, C₁ = 1, C₂ = 5,
  C₃ = 5`, Section 2.3).

## Main declarations

- `Papers.arxiv_1908_07974.sirStrategy1Cost`,
  `Papers.arxiv_1908_07974.IsSIRStrategy1State`,
  `Papers.arxiv_1908_07974.sirStrategy1Hamiltonian`,
  `Papers.arxiv_1908_07974.IsSIRStrategy1Adjoint`,
  `Papers.arxiv_1908_07974.sir_strategy1_optimal_control`.
- `Papers.arxiv_1908_07974.sirStrategy2Cost`,
  `Papers.arxiv_1908_07974.IsSIRStrategy2State`,
  `Papers.arxiv_1908_07974.sirStrategy2Hamiltonian`,
  `Papers.arxiv_1908_07974.IsSIRStrategy2Adjoint`,
  `Papers.arxiv_1908_07974.sir_strategy2_optimal_control`.
- `Papers.arxiv_1908_07974.sir_optimal_control_nonvacuous`.

## Source correspondence

- Equations `(4)`–`(12)` and Theorem 1 → `sirStrategy1Cost`, `IsSIRStrategy1State`,
  `sirStrategy1Hamiltonian`, `IsSIRStrategy1Adjoint`, `sir_strategy1_optimal_control` (with the
  typographical misprint `ν s(t)s(t) - δ i(t)` in Eq. `(5)` resolved to `ν s(t)i(t) - δ i(t)`
  consistently with Eq. `(6)` and Theorem 1).
- Equations `(13)`–`(18)` and Theorem 2 → `sirStrategy2Cost`, `IsSIRStrategy2State`,
  `sirStrategy2Hamiltonian`, `IsSIRStrategy2Adjoint`, `sir_strategy2_optimal_control`.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace Papers.arxiv_1908_07974

/-! ### Admissible Control Sets and Shared Gradient Helpers -/

/-- Lebesgue-measurable control on `[0, tf]` taking values in `[0, 1]` (control class `G₁`,
Section 2.1). -/
def IsAdmissibleSIRControl1 (tf : ℝ) (η : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable η (volume.restrict (Icc 0 tf)) ∧ ∀ t ∈ Icc 0 tf, η t ∈ Icc (0 : ℝ) 1

/-- Pair of Lebesgue-measurable controls on `[0, tf]` taking values in `[0, 1]` (control class
`G₂`, Section 2.2). -/
def IsAdmissibleSIRControl2 (tf : ℝ) (η₁ η₂ : ℝ → ℝ) : Prop :=
  IsAdmissibleSIRControl1 tf η₁ ∧ IsAdmissibleSIRControl1 tf η₂

private lemma hasGradientAt_sirLinearCost (w : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ w * y 1) (sirVec 0 w 0) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hlin : (fun y : EuclideanSpace ℝ (Fin 3) ↦ w * y 1) =
      fun y ↦ inner ℝ (sirVec 0 w 0) y := by
    ext y
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, RCLike.conj_to_real, sirVec_zero, sirVec_one, sirVec_two]
    ring
  rw [hlin]
  exact (innerSL ℝ (sirVec 0 w 0)).hasFDerivAt

private lemma gradient_sirLinearCost (w c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    gradient (fun y : EuclideanSpace ℝ (Fin 3) ↦ w * y 1 + c) x = sirVec 0 w 0 :=
  HasGradientAt.gradient ((hasGradientAt_sirLinearCost w x).add_const c)

private lemma contDiff_sirLinearCost (w c : ℝ) :
    ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 3) ↦ w * y 1 + c) := by
  have hlin : (fun y : EuclideanSpace ℝ (Fin 3) ↦ w * y 1 + c) =
      fun y ↦ inner ℝ (sirVec 0 w 0) y + c := by
    ext y
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, RCLike.conj_to_real, sirVec_zero, sirVec_one, sirVec_two]
    ring
  rw [hlin]
  exact ContDiff.add (innerSL ℝ (sirVec 0 w 0)).contDiff contDiff_const

private lemma coord_absolutelyContinuousOnInterval {d : ℕ} {a b : ℝ}
    {φ : ℝ → EuclideanSpace ℝ (Fin d)} (hφ : AbsolutelyContinuousOnInterval φ a b) (k : Fin d) :
    AbsolutelyContinuousOnInterval (fun t ↦ φ t k) a b := by
  intro U hU
  rw [Metric.mem_nhds_iff] at hU
  obtain ⟨ε, hε, hεU⟩ := hU
  have hball : Metric.ball (0 : ℝ) ε ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hε
  rw [Filter.mem_map]
  refine Filter.mem_of_superset (hφ hball) fun E hE ↦ hεU ?_
  simp only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero] at hE ⊢
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)] at hE
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ ↦ ?_) hE
  have hk := PiLp.norm_apply_le (φ (E.2 i).1 - φ (E.2 i).2) k
  rw [Real.norm_eq_abs, PiLp.sub_apply] at hk
  exact hk.trans_eq (dist_eq_norm _ _).symm

private lemma coord_hasDerivAt_of_hasDerivAt_vec {d : ℕ} {t : ℝ}
    {φ : ℝ → EuclideanSpace ℝ (Fin d)} {v : EuclideanSpace ℝ (Fin d)}
    (hφ : HasDerivAt φ v t) (k : Fin d) :
    HasDerivAt (fun s ↦ φ s k) (v k) t := by
  let pK : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) k).comp
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  exact HasFDerivAt.comp_hasDerivAt t pK.hasFDerivAt hφ

/-! ### Section 2.1: SIR Optimal Control Strategy 1 (Vaccination) -/

/-- Objective functional `J(η) = ∫_0^{tf} [i(t) + (B / 2) η(t)^2] dt` for SIR Strategy 1
(Eq. `(4)`). -/
noncomputable def sirStrategy1Cost (B tf : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 3))
    (η : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..tf, (x t 1 + (B / 2) * (η t) ^ 2)

/-- Controlled SIR Carathéodory state trajectory for Strategy 1 (Eq. `(5)`:
`ds/dt = -ν s i - η s`, `di/dt = ν s i - δ i`, `dr/dt = δ i + η s`). -/
def IsSIRStrategy1State (ν δ tf s₀ i₀ r₀ : ℝ) (η : ℝ → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsCaratheodorySIRTraj ν δ tf s₀ i₀ r₀ (fun _ ↦ 0) η x

/-- Hamiltonian `H` for SIR Optimal Control Strategy 1 (Eq. `(6)`). -/
noncomputable def sirStrategy1Hamiltonian (B ν δ s i η φ₁ φ₂ φ₃ : ℝ) : ℝ :=
  i + (B / 2) * η ^ 2 +
    φ₁ * (-ν * s * i - η * s) +
    φ₂ * (ν * s * i - δ * i) +
    φ₃ * (δ * i + η * s)

private lemma sirStrategy1Hamiltonian_eq_inner (B ν δ η : ℝ)
    (x φ : EuclideanSpace ℝ (Fin 3)) :
    (1 * x 1 + (B / 2) * η ^ 2) + inner ℝ φ (sirControlledField ν δ x 0 η) =
      sirStrategy1Hamiltonian B ν δ (x 0) (x 1) η (φ 0) (φ 1) (φ 2) := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [sirControlledField_zero, sirControlledField_one, sirControlledField_two,
    RCLike.inner_apply, RCLike.conj_to_real, sirStrategy1Hamiltonian]
  ring

/-- Adjoint ODE system `(8)` and terminal transversality conditions `φ₁(tf) = φ₂(tf) = φ₃(tf) = 0`
for SIR Optimal Control Strategy 1 (Theorem 1). -/
def IsSIRStrategy1Adjoint (ν δ tf : ℝ) (sStar iStar ηStar φ₁ φ₂ φ₃ : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval φ₁ 0 tf ∧
  AbsolutelyContinuousOnInterval φ₂ 0 tf ∧
  AbsolutelyContinuousOnInterval φ₃ 0 tf ∧
  (∀ᵐ t ∂volume.restrict (Icc 0 tf),
    HasDerivAt φ₁ (ν * iStar t * (φ₁ t - φ₂ t) + ηStar t * (φ₁ t - φ₃ t)) t ∧
    HasDerivAt φ₂ (-1 + ν * sStar t * (φ₁ t - φ₂ t) + δ * (φ₂ t - φ₃ t)) t ∧
    HasDerivAt φ₃ 0 t) ∧
  φ₁ tf = 0 ∧ φ₂ tf = 0 ∧ φ₃ tf = 0

/-- **Theorem 1 (Eqs. `(8)`–`(9)`)**: Necessary optimality conditions for SIR Optimal Control
Strategy 1 (vaccination control `η ∈ G₁`). If `(η*, x*)` minimizes `sirStrategy1Cost B tf` over
all admissible controls in `G₁` and controlled SIR trajectories starting from `(s₀, i₀, r₀)`, then
there exist adjoint functions `φ₁, φ₂, φ₃` satisfying the adjoint ODE system and terminal
conditions `φ_k(tf) = 0`, and for almost every `t ∈ [0, tf]`,
`η*(t) = min { max { 0, (s*(t) / B) (φ₁(t) - φ₃(t)) }, 1 }`. -/
theorem sir_strategy1_optimal_control {ν δ B tf s₀ i₀ r₀ : ℝ}
    (htf : 0 < tf) (hν : 0 ≤ ν) (hδ : 0 ≤ δ) (hB : 0 < B)
    (hs₀ : 0 ≤ s₀) (hi₀ : 0 ≤ i₀) (hr₀ : 0 ≤ r₀) (hsum0 : s₀ + i₀ + r₀ = 1)
    {ηStar : ℝ → ℝ} {xStar : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hη_adm : IsAdmissibleSIRControl1 tf ηStar)
    (hx_state : IsSIRStrategy1State ν δ tf s₀ i₀ r₀ ηStar xStar)
    (h_opt : ∀ (η : ℝ → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 3)),
      IsAdmissibleSIRControl1 tf η → IsSIRStrategy1State ν δ tf s₀ i₀ r₀ η x →
        sirStrategy1Cost B tf xStar ηStar ≤ sirStrategy1Cost B tf x η) :
    ∃ φ₁ φ₂ φ₃ : ℝ → ℝ,
      IsSIRStrategy1Adjoint ν δ tf (fun t ↦ xStar t 0) (fun t ↦ xStar t 1) ηStar φ₁ φ₂ φ₃ ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 tf),
        ηStar t = min (max 0 ((xStar t 0 / B) * (φ₁ t - φ₃ t))) 1 := by
  let U₁ := Icc (0 : ℝ) 1
  have : CompactSpace U₁ := isCompact_iff_compactSpace.mp isCompact_Icc
  let f₁ : EuclideanSpace ℝ (Fin 3) × U₁ → EuclideanSpace ℝ (Fin 3) :=
    fun q ↦ sirControlledField ν δ q.1 0 q.2.1
  let L₁ : EuclideanSpace ℝ (Fin 3) × U₁ → ℝ :=
    fun q ↦ 1 * q.1 1 + (B / 2) * q.2.1 ^ 2
  obtain ⟨x_of, hx_traj, hx_box, hx_uniq⟩ := existsUnique_caratheodorySIRTraj htf hν hδ
    hs₀ hi₀ hr₀ hsum0 (fun _ : U₁ ↦ (0 : ℝ)) (fun u : U₁ ↦ u.1)
    continuous_const continuous_subtype_val (fun u ↦ ⟨left_mem_Icc.mpr zero_le_one, u.2⟩)
  let η_clamp : ℝ → U₁ := fun t ↦ Set.projIcc 0 1 zero_le_one (ηStar t)
  have hη_clamp_meas : AEStronglyMeasurable η_clamp (volume.restrict (Icc 0 tf)) :=
    continuous_projIcc.comp_aestronglyMeasurable hη_adm.1
  let u_bar : Dynamics.EkelandControl 0 tf U₁ := Dynamics.EkelandControl.mk η_clamp hη_clamp_meas
  have hu_bar_ae : ∀ᵐ t ∂volume.restrict (Icc 0 tf), (u_bar.rep t).1 = ηStar t := by
    filter_upwards [Dynamics.EkelandControl.rep_mk_ae (a := 0) (b := tf) η_clamp hη_clamp_meas,
      ae_restrict_mem measurableSet_Icc] with t ht_rep ht
    rw [ht_rep]
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (hη_adm.2 t ht))
  have hxStar_ae : IsCaratheodorySIRTraj ν δ tf s₀ i₀ r₀
      (fun _ ↦ 0) (fun t ↦ (u_bar.rep t).1) xStar := by
    refine IsCaratheodorySIRTraj.mk hx_state.continuousOn fun t ht ↦ ?_
    rw [hx_state.eq_add_integral t ht]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_bar_ae] with s hs hst
    rw [uIoc_of_le ht.1] at hst
    rw [hs ⟨hst.1.le, hst.2.trans ht.2⟩]
  have hx_eq : EqOn xStar (x_of u_bar) (Icc 0 tf) := hx_uniq u_bar xStar hxStar_ae
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv
  have hf₁_cont : Continuous f₁ := by
    refine e.symm.continuous.comp (continuous_pi_iff.mpr fun k ↦ ?_)
    have hc0 : Continuous (fun q : EuclideanSpace ℝ (Fin 3) × U₁ ↦ q.1 0) :=
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 0).comp
        e.toContinuousLinearMap).continuous.comp continuous_fst
    have hc1 : Continuous (fun q : EuclideanSpace ℝ (Fin 3) × U₁ ↦ q.1 1) :=
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 1).comp
        e.toContinuousLinearMap).continuous.comp continuous_fst
    have hu : Continuous (fun q : EuclideanSpace ℝ (Fin 3) × U₁ ↦ q.2.1) :=
      continuous_subtype_val.comp continuous_snd
    fin_cases k
    · exact ((continuous_const.mul hc0).mul hc1).sub (hu.mul hc0)
    · exact (((continuous_const.mul hc0).mul hc1).sub
        (continuous_const.mul hc1)).sub (continuous_const.mul hc1)
    · exact ((continuous_const.mul hc1).add (continuous_const.mul hc1)).add (hu.mul hc0)
  have hL₁_cont : Continuous L₁ := by
    have hc1 : Continuous (fun q : EuclideanSpace ℝ (Fin 3) × U₁ ↦ q.1 1) :=
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 1).comp
        e.toContinuousLinearMap).continuous.comp continuous_fst
    have hu : Continuous (fun q : EuclideanSpace ℝ (Fin 3) × U₁ ↦ q.2.1) :=
      continuous_subtype_val.comp continuous_snd
    exact (continuous_const.mul hc1).add (continuous_const.mul (hu.pow 2))
  have hf₁_c1 : ∀ u : U₁, ContDiff ℝ 1 (fun x ↦ f₁ (x, u)) := by
    intro u
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x ↦ (hasFDerivAt_sirControlledField ν δ x 0 u.1).differentiableAt, ?_⟩
    have heq : fderiv ℝ (fun x ↦ f₁ (x, u)) = fun x ↦ sirFieldFDeriv ν δ x 0 u.1 := by
      funext x; exact fderiv_sirControlledField ν δ x 0 u.1
    rw [heq]
    exact (continuous_sirFieldFDeriv ν δ).comp
      (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have hf₁_jac_cont : Continuous
      (fun q : EuclideanSpace ℝ (Fin 3) × U₁ ↦ fderiv ℝ (fun x ↦ f₁ (x, q.2)) q.1) := by
    have heq : (fun q : EuclideanSpace ℝ (Fin 3) × U₁ ↦ fderiv ℝ (fun x ↦ f₁ (x, q.2)) q.1) =
        fun q ↦ sirFieldFDeriv ν δ q.1 0 q.2.1 := by
      funext q; exact fderiv_sirControlledField ν δ q.1 0 q.2.1
    rw [heq]
    exact (continuous_sirFieldFDeriv ν δ).comp
      (continuous_fst.prodMk (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd)))
  have hL₁_jac_cont : Continuous
      (fun q : EuclideanSpace ℝ (Fin 3) × U₁ ↦ fderiv ℝ (fun x ↦ L₁ (x, q.2)) q.1) := by
    have heq : (fun q : EuclideanSpace ℝ (Fin 3) × U₁ ↦ fderiv ℝ (fun x ↦ L₁ (x, q.2)) q.1) =
        fun _ ↦ (innerSL ℝ (sirVec 0 1 0) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := by
      funext q
      exact HasFDerivAt.fderiv
        ((hasGradientAt_sirLinearCost 1 q.1).add_const ((B / 2) * q.2.1 ^ 2))
    rw [heq]; exact continuous_const
  have hbolza_opt : ∀ u : Dynamics.EkelandControl 0 tf U₁,
      ∫ t in (0 : ℝ)..tf, L₁ (x_of u_bar t, u_bar.rep t) ≤
        ∫ t in (0 : ℝ)..tf, L₁ (x_of u t, u.rep t) := by
    intro u
    have hu_adm : IsAdmissibleSIRControl1 tf (fun t ↦ (u.rep t).1) :=
      ⟨continuous_subtype_val.comp_aestronglyMeasurable u.aestronglyMeasurable_rep,
        fun t _ ↦ (u.rep t).2⟩
    have hcost_u : ∫ t in (0 : ℝ)..tf, L₁ (x_of u t, u.rep t) =
        sirStrategy1Cost B tf (x_of u) (fun t ↦ (u.rep t).1) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [L₁]; ring
    have hcost_bar : ∫ t in (0 : ℝ)..tf, L₁ (x_of u_bar t, u_bar.rep t) =
        sirStrategy1Cost B tf xStar ηStar := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_bar_ae] with t ht_u ht_ioc
      rw [uIoc_of_le htf.le] at ht_ioc
      have ht_icc : t ∈ Icc 0 tf := ⟨ht_ioc.1.le, ht_ioc.2⟩
      dsimp only [L₁]
      rw [← hx_eq ht_icc, ht_u ht_icc]
      ring
    rw [hcost_bar, hcost_u]
    exact h_opt (fun t ↦ (u.rep t).1) (x_of u) hu_adm (hx_traj u)
  obtain ⟨φ, hφ_ac, hφ_tf, _, hφ_deriv, hφ_min⟩ := pontryagin_bolza_boxInvariant
    hf₁_cont hL₁_cont hf₁_c1 (fun u ↦ contDiff_sirLinearCost 1 ((B / 2) * u.1 ^ 2))
    hf₁_jac_cont hL₁_jac_cont htf (sirVec s₀ i₀ r₀) x_of
    (fun u ↦ (hx_traj u).continuousOn) (fun u ↦ (hx_traj u).eq_add_integral) hx_box u_bar hbolza_opt
  refine ⟨fun t ↦ φ t 0, fun t ↦ φ t 1, fun t ↦ φ t 2,
    ⟨coord_absolutelyContinuousOnInterval hφ_ac 0,
     coord_absolutelyContinuousOnInterval hφ_ac 1,
     coord_absolutelyContinuousOnInterval hφ_ac 2, ?_,
     by simp [hφ_tf], by simp [hφ_tf], by simp [hφ_tf]⟩, ?_⟩
  · filter_upwards [hφ_deriv, hu_bar_ae, ae_restrict_mem measurableSet_Icc] with t hd hu_t ht
    have hfd : fderiv ℝ (fun y ↦ f₁ (y, u_bar.rep t)) (x_of u_bar t) =
        sirFieldFDeriv ν δ (xStar t) 0 (ηStar t) := by
      change fderiv ℝ (fun y ↦ sirControlledField ν δ y 0 (u_bar.rep t).1) (x_of u_bar t) = _
      rw [fderiv_sirControlledField, ← hx_eq ht, hu_t]
    have hgr : gradient (fun y ↦ L₁ (y, u_bar.rep t)) (x_of u_bar t) = sirVec 0 1 0 :=
      gradient_sirLinearCost 1 ((B / 2) * (u_bar.rep t).1 ^ 2) (x_of u_bar t)
    rw [hfd, hgr] at hd
    obtain ⟨hadj0, hadj1, hadj2⟩ := adjoint_sirFieldFDeriv_apply ν δ (xStar t) (φ t) 0 (ηStar t)
    refine ⟨?_, ?_, ?_⟩
    · have hc0 := coord_hasDerivAt_of_hasDerivAt_vec hd 0
      simp only [PiLp.neg_apply, PiLp.add_apply, hadj0, sirVec_zero] at hc0
      convert hc0 using 1; ring
    · have hc1 := coord_hasDerivAt_of_hasDerivAt_vec hd 1
      simp only [PiLp.neg_apply, PiLp.add_apply, hadj1, sirVec_one] at hc1
      convert hc1 using 1; ring
    · have hc2 := coord_hasDerivAt_of_hasDerivAt_vec hd 2
      simp only [PiLp.neg_apply, PiLp.add_apply, hadj2, sirVec_two] at hc2
      convert hc2 using 1; ring
  · filter_upwards [hφ_min, hu_bar_ae, ae_restrict_mem measurableSet_Icc] with t hmin_t hu_t ht
    refine eq_projIcc_of_isMinOn_quadHamiltonian (a := xStar t 0 * (φ t 0 - φ t 2))
      (c := xStar t 1 + φ t 0 * (-ν * xStar t 0 * xStar t 1) +
        φ t 1 * (ν * xStar t 0 * xStar t 1 - δ * xStar t 1) + φ t 2 * (δ * xStar t 1))
      hB (hη_adm.2 t ht) (fun w hw ↦ ?_) |>.trans (by ring_nf)
    have h1 := hmin_t ⟨w, hw⟩
    dsimp only [L₁, f₁] at h1
    rw [← hx_eq ht, hu_t, sirStrategy1Hamiltonian_eq_inner,
      sirStrategy1Hamiltonian_eq_inner] at h1
    calc B / 2 * (ηStar t) ^ 2 - xStar t 0 * (φ t 0 - φ t 2) * ηStar t +
        (xStar t 1 + φ t 0 * (-ν * xStar t 0 * xStar t 1) +
          φ t 1 * (ν * xStar t 0 * xStar t 1 - δ * xStar t 1) + φ t 2 * (δ * xStar t 1))
      _ = sirStrategy1Hamiltonian B ν δ (xStar t 0) (xStar t 1) (ηStar t)
          (φ t 0) (φ t 1) (φ t 2) := by dsimp [sirStrategy1Hamiltonian]; ring
      _ ≤ sirStrategy1Hamiltonian B ν δ (xStar t 0) (xStar t 1) w
          (φ t 0) (φ t 1) (φ t 2) := h1
      _ = B / 2 * w ^ 2 - xStar t 0 * (φ t 0 - φ t 2) * w +
        (xStar t 1 + φ t 0 * (-ν * xStar t 0 * xStar t 1) +
          φ t 1 * (ν * xStar t 0 * xStar t 1 - δ * xStar t 1) + φ t 2 * (δ * xStar t 1)) := by
          dsimp [sirStrategy1Hamiltonian]; ring

/-! ### Section 2.2: SIR Optimal Control Strategy 2 (Treatment & Education) -/

/-- Objective functional
`J(η₁, η₂) = ∫_0^{tf} [C₁ i(t) + (C₂ / 2) η₁(t)^2 + (C₃ / 2) η₂(t)^2] dt` for SIR Strategy 2
(Eq. `(13)`). -/
noncomputable def sirStrategy2Cost (C₁ C₂ C₃ tf : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 3))
    (η₁ η₂ : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..tf, (C₁ * x t 1 + (C₂ / 2) * (η₁ t) ^ 2 + (C₃ / 2) * (η₂ t) ^ 2)

/-- Controlled SIR Carathéodory state trajectory for Strategy 2 (Eq. `(14)`). -/
def IsSIRStrategy2State (ν δ tf s₀ i₀ r₀ : ℝ) (η₁ η₂ : ℝ → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsCaratheodorySIRTraj ν δ tf s₀ i₀ r₀ η₁ η₂ x

/-- Hamiltonian `H` for SIR Optimal Control Strategy 2 (Eq. `(15)`). -/
noncomputable def sirStrategy2Hamiltonian (C₁ C₂ C₃ ν δ s i η₁ η₂ φ₁ φ₂ φ₃ : ℝ) : ℝ :=
  C₁ * i + (C₂ / 2) * η₁ ^ 2 + (C₃ / 2) * η₂ ^ 2 +
    φ₁ * (-ν * s * i - η₂ * s) +
    φ₂ * (ν * s * i - δ * i - η₁ * i) +
    φ₃ * (δ * i + η₁ * i + η₂ * s)

private lemma sirStrategy2Hamiltonian_eq_inner (C₁ C₂ C₃ ν δ η₁ η₂ : ℝ)
    (x φ : EuclideanSpace ℝ (Fin 3)) :
    (C₁ * x 1 + ((C₂ / 2) * η₁ ^ 2 + (C₃ / 2) * η₂ ^ 2)) +
      inner ℝ φ (sirControlledField ν δ x η₁ η₂) =
      sirStrategy2Hamiltonian C₁ C₂ C₃ ν δ (x 0) (x 1) η₁ η₂ (φ 0) (φ 1) (φ 2) := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [sirControlledField_zero, sirControlledField_one, sirControlledField_two,
    RCLike.inner_apply, RCLike.conj_to_real, sirStrategy2Hamiltonian]
  ring

/-- Adjoint ODE system `(17)` and terminal transversality conditions `φ₁(tf) = φ₂(tf) = φ₃(tf) = 0`
for SIR Optimal Control Strategy 2 (Theorem 2). -/
def IsSIRStrategy2Adjoint (C₁ ν δ tf : ℝ) (sStar iStar η₁Star η₂Star φ₁ φ₂ φ₃ : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval φ₁ 0 tf ∧
  AbsolutelyContinuousOnInterval φ₂ 0 tf ∧
  AbsolutelyContinuousOnInterval φ₃ 0 tf ∧
  (∀ᵐ t ∂volume.restrict (Icc 0 tf),
    HasDerivAt φ₁ (ν * iStar t * (φ₁ t - φ₂ t) + η₂Star t * (φ₁ t - φ₃ t)) t ∧
    HasDerivAt φ₂ (-C₁ + ν * sStar t * (φ₁ t - φ₂ t) + δ * (φ₂ t - φ₃ t) +
      η₁Star t * (φ₂ t - φ₃ t)) t ∧
    HasDerivAt φ₃ 0 t) ∧
  φ₁ tf = 0 ∧ φ₂ tf = 0 ∧ φ₃ tf = 0

/-- **Theorem 2 (Eqs. `(17)`–`(18)`)**: Necessary optimality conditions for SIR Optimal
Control Strategy 2 (treatment control `η₁` and educational campaign control `η₂`, `(η₁, η₂) ∈ G₂`).
If `(η₁*, η₂*, x*)` minimizes `sirStrategy2Cost C₁ C₂ C₃ tf` over all admissible pairs in `G₂`
and controlled SIR trajectories starting from `(s₀, i₀, r₀)`, then there exist adjoint functions
`φ₁, φ₂, φ₃` satisfying the adjoint ODE system and terminal conditions `φ_k(tf) = 0`, and for
almost every `t ∈ [0, tf]`:
`η₁*(t) = min { max { 0, (i*(t) / C₂) (φ₂(t) - φ₃(t)) }, 1 }` and
`η₂*(t) = min { max { 0, (s*(t) / C₃) (φ₁(t) - φ₃(t)) }, 1 }`. -/
theorem sir_strategy2_optimal_control {ν δ C₁ C₂ C₃ tf s₀ i₀ r₀ : ℝ}
    (htf : 0 < tf) (hν : 0 ≤ ν) (hδ : 0 ≤ δ) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃)
    (hs₀ : 0 ≤ s₀) (hi₀ : 0 ≤ i₀) (hr₀ : 0 ≤ r₀) (hsum0 : s₀ + i₀ + r₀ = 1)
    {η₁Star η₂Star : ℝ → ℝ} {xStar : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hη_adm : IsAdmissibleSIRControl2 tf η₁Star η₂Star)
    (hx_state : IsSIRStrategy2State ν δ tf s₀ i₀ r₀ η₁Star η₂Star xStar)
    (h_opt : ∀ (η₁ η₂ : ℝ → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 3)),
      IsAdmissibleSIRControl2 tf η₁ η₂ → IsSIRStrategy2State ν δ tf s₀ i₀ r₀ η₁ η₂ x →
        sirStrategy2Cost C₁ C₂ C₃ tf xStar η₁Star η₂Star ≤ sirStrategy2Cost C₁ C₂ C₃ tf x η₁ η₂) :
    ∃ φ₁ φ₂ φ₃ : ℝ → ℝ,
      IsSIRStrategy2Adjoint C₁ ν δ tf (fun t ↦ xStar t 0) (fun t ↦ xStar t 1)
        η₁Star η₂Star φ₁ φ₂ φ₃ ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 tf),
        η₁Star t = min (max 0 ((xStar t 1 / C₂) * (φ₂ t - φ₃ t))) 1 ∧
        η₂Star t = min (max 0 ((xStar t 0 / C₃) * (φ₁ t - φ₃ t))) 1 := by
  let U₂ := Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1
  have : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let f₂ : EuclideanSpace ℝ (Fin 3) × U₂ → EuclideanSpace ℝ (Fin 3) :=
    fun q ↦ sirControlledField ν δ q.1 q.2.1.1 q.2.2.1
  let L₂ : EuclideanSpace ℝ (Fin 3) × U₂ → ℝ :=
    fun q ↦ C₁ * q.1 1 + ((C₂ / 2) * q.2.1.1 ^ 2 + (C₃ / 2) * q.2.2.1 ^ 2)
  obtain ⟨x_of, hx_traj, hx_box, hx_uniq⟩ := existsUnique_caratheodorySIRTraj htf hν hδ
    hs₀ hi₀ hr₀ hsum0 (fun u : U₂ ↦ u.1.1) (fun u : U₂ ↦ u.2.1)
    (continuous_subtype_val.comp continuous_fst) (continuous_subtype_val.comp continuous_snd)
    (fun u ↦ ⟨u.1.2, u.2.2⟩)
  let η_clamp : ℝ → U₂ :=
    fun t ↦ (Set.projIcc 0 1 zero_le_one (η₁Star t), Set.projIcc 0 1 zero_le_one (η₂Star t))
  have hη_clamp_meas : AEStronglyMeasurable η_clamp (volume.restrict (Icc 0 tf)) :=
    (continuous_projIcc.comp_aestronglyMeasurable hη_adm.1.1).prodMk
      (continuous_projIcc.comp_aestronglyMeasurable hη_adm.2.1)
  let u_bar : Dynamics.EkelandControl 0 tf U₂ := Dynamics.EkelandControl.mk η_clamp hη_clamp_meas
  have hu_bar_ae : ∀ᵐ t ∂volume.restrict (Icc 0 tf),
      (u_bar.rep t).1.1 = η₁Star t ∧ (u_bar.rep t).2.1 = η₂Star t := by
    filter_upwards [Dynamics.EkelandControl.rep_mk_ae (a := 0) (b := tf) η_clamp hη_clamp_meas,
      ae_restrict_mem measurableSet_Icc] with t ht_rep ht
    rw [ht_rep]
    exact ⟨congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (hη_adm.1.2 t ht)),
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (hη_adm.2.2 t ht))⟩
  have hxStar_ae : IsCaratheodorySIRTraj ν δ tf s₀ i₀ r₀
      (fun t ↦ (u_bar.rep t).1.1) (fun t ↦ (u_bar.rep t).2.1) xStar := by
    refine IsCaratheodorySIRTraj.mk hx_state.continuousOn fun t ht ↦ ?_
    rw [hx_state.eq_add_integral t ht]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_bar_ae] with s hs hst
    rw [uIoc_of_le ht.1] at hst
    have hs_icc : s ∈ Icc 0 tf := ⟨hst.1.le, hst.2.trans ht.2⟩
    rw [(hs hs_icc).1, (hs hs_icc).2]
  have hx_eq : EqOn xStar (x_of u_bar) (Icc 0 tf) := hx_uniq u_bar xStar hxStar_ae
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv
  have hf₂_cont : Continuous f₂ := by
    refine e.symm.continuous.comp (continuous_pi_iff.mpr fun k ↦ ?_)
    have hc0 : Continuous (fun q : EuclideanSpace ℝ (Fin 3) × U₂ ↦ q.1 0) :=
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 0).comp
        e.toContinuousLinearMap).continuous.comp continuous_fst
    have hc1 : Continuous (fun q : EuclideanSpace ℝ (Fin 3) × U₂ ↦ q.1 1) :=
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 1).comp
        e.toContinuousLinearMap).continuous.comp continuous_fst
    have hu1 : Continuous (fun q : EuclideanSpace ℝ (Fin 3) × U₂ ↦ q.2.1.1) :=
      (continuous_subtype_val.comp continuous_fst).comp continuous_snd
    have hu2 : Continuous (fun q : EuclideanSpace ℝ (Fin 3) × U₂ ↦ q.2.2.1) :=
      (continuous_subtype_val.comp continuous_snd).comp continuous_snd
    fin_cases k
    · exact ((continuous_const.mul hc0).mul hc1).sub (hu2.mul hc0)
    · exact (((continuous_const.mul hc0).mul hc1).sub
        (continuous_const.mul hc1)).sub (hu1.mul hc1)
    · exact ((continuous_const.mul hc1).add (hu1.mul hc1)).add (hu2.mul hc0)
  have hL₂_cont : Continuous L₂ := by
    have hc1 : Continuous (fun q : EuclideanSpace ℝ (Fin 3) × U₂ ↦ q.1 1) :=
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 1).comp
        e.toContinuousLinearMap).continuous.comp continuous_fst
    have hu1 : Continuous (fun q : EuclideanSpace ℝ (Fin 3) × U₂ ↦ q.2.1.1) :=
      (continuous_subtype_val.comp continuous_fst).comp continuous_snd
    have hu2 : Continuous (fun q : EuclideanSpace ℝ (Fin 3) × U₂ ↦ q.2.2.1) :=
      (continuous_subtype_val.comp continuous_snd).comp continuous_snd
    exact (continuous_const.mul hc1).add
      ((continuous_const.mul (hu1.pow 2)).add (continuous_const.mul (hu2.pow 2)))
  have hf₂_c1 : ∀ u : U₂, ContDiff ℝ 1 (fun x ↦ f₂ (x, u)) := by
    intro u
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x ↦ (hasFDerivAt_sirControlledField ν δ x u.1.1 u.2.1).differentiableAt, ?_⟩
    have heq : fderiv ℝ (fun x ↦ f₂ (x, u)) = fun x ↦ sirFieldFDeriv ν δ x u.1.1 u.2.1 := by
      funext x; exact fderiv_sirControlledField ν δ x u.1.1 u.2.1
    rw [heq]
    exact (continuous_sirFieldFDeriv ν δ).comp
      (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have hf₂_jac_cont : Continuous
      (fun q : EuclideanSpace ℝ (Fin 3) × U₂ ↦ fderiv ℝ (fun x ↦ f₂ (x, q.2)) q.1) := by
    have heq : (fun q : EuclideanSpace ℝ (Fin 3) × U₂ ↦ fderiv ℝ (fun x ↦ f₂ (x, q.2)) q.1) =
        fun q ↦ sirFieldFDeriv ν δ q.1 q.2.1.1 q.2.2.1 := by
      funext q; exact fderiv_sirControlledField ν δ q.1 q.2.1.1 q.2.2.1
    rw [heq]
    exact (continuous_sirFieldFDeriv ν δ).comp (continuous_fst.prodMk
      (((continuous_subtype_val.comp continuous_fst).comp continuous_snd).prodMk
        ((continuous_subtype_val.comp continuous_snd).comp continuous_snd)))
  have hL₂_jac_cont : Continuous
      (fun q : EuclideanSpace ℝ (Fin 3) × U₂ ↦ fderiv ℝ (fun x ↦ L₂ (x, q.2)) q.1) := by
    have heq : (fun q : EuclideanSpace ℝ (Fin 3) × U₂ ↦ fderiv ℝ (fun x ↦ L₂ (x, q.2)) q.1) =
        fun _ ↦ (innerSL ℝ (sirVec 0 C₁ 0) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := by
      funext q
      exact HasFDerivAt.fderiv ((hasGradientAt_sirLinearCost C₁ q.1).add_const
        ((C₂ / 2) * q.2.1.1 ^ 2 + (C₃ / 2) * q.2.2.1 ^ 2))
    rw [heq]; exact continuous_const
  have hbolza_opt : ∀ u : Dynamics.EkelandControl 0 tf U₂,
      ∫ t in (0 : ℝ)..tf, L₂ (x_of u_bar t, u_bar.rep t) ≤
        ∫ t in (0 : ℝ)..tf, L₂ (x_of u t, u.rep t) := by
    intro u
    have hu_adm : IsAdmissibleSIRControl2 tf (fun t ↦ (u.rep t).1.1) (fun t ↦ (u.rep t).2.1) :=
      ⟨⟨(continuous_subtype_val.comp continuous_fst).comp_aestronglyMeasurable
          u.aestronglyMeasurable_rep, fun t _ ↦ (u.rep t).1.2⟩,
       ⟨(continuous_subtype_val.comp continuous_snd).comp_aestronglyMeasurable
          u.aestronglyMeasurable_rep, fun t _ ↦ (u.rep t).2.2⟩⟩
    have hcost_u : ∫ t in (0 : ℝ)..tf, L₂ (x_of u t, u.rep t) =
        sirStrategy2Cost C₁ C₂ C₃ tf (x_of u) (fun t ↦ (u.rep t).1.1) (fun t ↦ (u.rep t).2.1) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [L₂]; ring
    have hcost_bar : ∫ t in (0 : ℝ)..tf, L₂ (x_of u_bar t, u_bar.rep t) =
        sirStrategy2Cost C₁ C₂ C₃ tf xStar η₁Star η₂Star := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_bar_ae] with t ht_u ht_ioc
      rw [uIoc_of_le htf.le] at ht_ioc
      have ht_icc : t ∈ Icc 0 tf := ⟨ht_ioc.1.le, ht_ioc.2⟩
      dsimp only [L₂]
      rw [← hx_eq ht_icc, (ht_u ht_icc).1, (ht_u ht_icc).2]
      ring
    rw [hcost_bar, hcost_u]
    exact h_opt (fun t ↦ (u.rep t).1.1) (fun t ↦ (u.rep t).2.1) (x_of u) hu_adm (hx_traj u)
  obtain ⟨φ, hφ_ac, hφ_tf, _, hφ_deriv, hφ_min⟩ := pontryagin_bolza_boxInvariant
    hf₂_cont hL₂_cont hf₂_c1
    (fun u ↦ contDiff_sirLinearCost C₁ ((C₂ / 2) * u.1.1 ^ 2 + (C₃ / 2) * u.2.1 ^ 2))
    hf₂_jac_cont hL₂_jac_cont htf (sirVec s₀ i₀ r₀) x_of
    (fun u ↦ (hx_traj u).continuousOn) (fun u ↦ (hx_traj u).eq_add_integral) hx_box u_bar hbolza_opt
  refine ⟨fun t ↦ φ t 0, fun t ↦ φ t 1, fun t ↦ φ t 2,
    ⟨coord_absolutelyContinuousOnInterval hφ_ac 0,
     coord_absolutelyContinuousOnInterval hφ_ac 1,
     coord_absolutelyContinuousOnInterval hφ_ac 2, ?_,
     by simp [hφ_tf], by simp [hφ_tf], by simp [hφ_tf]⟩, ?_⟩
  · filter_upwards [hφ_deriv, hu_bar_ae, ae_restrict_mem measurableSet_Icc] with t hd hu_t ht
    have hfd : fderiv ℝ (fun y ↦ f₂ (y, u_bar.rep t)) (x_of u_bar t) =
        sirFieldFDeriv ν δ (xStar t) (η₁Star t) (η₂Star t) := by
      change fderiv ℝ (fun y ↦ sirControlledField ν δ y (u_bar.rep t).1.1 (u_bar.rep t).2.1)
        (x_of u_bar t) = _
      rw [fderiv_sirControlledField, ← hx_eq ht, hu_t.1, hu_t.2]
    have hgr : gradient (fun y ↦ L₂ (y, u_bar.rep t)) (x_of u_bar t) = sirVec 0 C₁ 0 :=
      gradient_sirLinearCost C₁ ((C₂ / 2) * (u_bar.rep t).1.1 ^ 2 +
        (C₃ / 2) * (u_bar.rep t).2.1 ^ 2) (x_of u_bar t)
    rw [hfd, hgr] at hd
    obtain ⟨hadj0, hadj1, hadj2⟩ :=
      adjoint_sirFieldFDeriv_apply ν δ (xStar t) (φ t) (η₁Star t) (η₂Star t)
    refine ⟨?_, ?_, ?_⟩
    · have hc0 := coord_hasDerivAt_of_hasDerivAt_vec hd 0
      simp only [PiLp.neg_apply, PiLp.add_apply, hadj0, sirVec_zero] at hc0
      convert hc0 using 1; ring
    · have hc1 := coord_hasDerivAt_of_hasDerivAt_vec hd 1
      simp only [PiLp.neg_apply, PiLp.add_apply, hadj1, sirVec_one] at hc1
      convert hc1 using 1; ring
    · have hc2 := coord_hasDerivAt_of_hasDerivAt_vec hd 2
      simp only [PiLp.neg_apply, PiLp.add_apply, hadj2, sirVec_two] at hc2
      convert hc2 using 1; ring
  · filter_upwards [hφ_min, hu_bar_ae, ae_restrict_mem measurableSet_Icc] with t hmin_t hu_t ht
    have hprod := eq_projIcc_prod_of_isMinOn_quadHamiltonian
      (a₁ := xStar t 1 * (φ t 1 - φ t 2)) (a₂ := xStar t 0 * (φ t 0 - φ t 2))
      (c := C₁ * xStar t 1 + φ t 0 * (-ν * xStar t 0 * xStar t 1) +
        φ t 1 * (ν * xStar t 0 * xStar t 1 - δ * xStar t 1) + φ t 2 * (δ * xStar t 1))
      hC₂ hC₃ (hη_adm.1.2 t ht) (hη_adm.2.2 t ht) fun w hw ↦ ?_
    · refine ⟨hprod.1.trans (by ring_nf), hprod.2.trans (by ring_nf)⟩
    · have h1 := hmin_t (⟨w.1, hw.1⟩, ⟨w.2, hw.2⟩)
      dsimp only [L₂, f₂] at h1
      rw [← hx_eq ht, hu_t.1, hu_t.2, sirStrategy2Hamiltonian_eq_inner,
        sirStrategy2Hamiltonian_eq_inner] at h1
      calc (C₂ / 2 * (η₁Star t) ^ 2 - xStar t 1 * (φ t 1 - φ t 2) * η₁Star t) +
          (C₃ / 2 * (η₂Star t) ^ 2 - xStar t 0 * (φ t 0 - φ t 2) * η₂Star t) +
          (C₁ * xStar t 1 + φ t 0 * (-ν * xStar t 0 * xStar t 1) +
            φ t 1 * (ν * xStar t 0 * xStar t 1 - δ * xStar t 1) + φ t 2 * (δ * xStar t 1))
        _ = sirStrategy2Hamiltonian C₁ C₂ C₃ ν δ (xStar t 0) (xStar t 1)
            (η₁Star t) (η₂Star t) (φ t 0) (φ t 1) (φ t 2) := by
            dsimp [sirStrategy2Hamiltonian]; ring
        _ ≤ sirStrategy2Hamiltonian C₁ C₂ C₃ ν δ (xStar t 0) (xStar t 1)
            w.1 w.2 (φ t 0) (φ t 1) (φ t 2) := h1
        _ = (C₂ / 2 * w.1 ^ 2 - xStar t 1 * (φ t 1 - φ t 2) * w.1) +
          (C₃ / 2 * w.2 ^ 2 - xStar t 0 * (φ t 0 - φ t 2) * w.2) +
          (C₁ * xStar t 1 + φ t 0 * (-ν * xStar t 0 * xStar t 1) +
            φ t 1 * (ν * xStar t 0 * xStar t 1 - δ * xStar t 1) + φ t 2 * (δ * xStar t 1)) := by
            dsimp [sirStrategy2Hamiltonian]; ring

/-! ### Non-Vacuity Witness (Section 2.3 Ebola Simulation Parameters) -/

/-- Non-vacuity witness on the paper's Ebola simulation parameter regime (`ν = 0.2`, `δ = 0.1`,
`s₀ = 0.95`, `i₀ = 0.05`, `r₀ = 0`, `B = 1`, `C₁ = 1`, `C₂ = 5`, `C₃ = 5`, Section 2.3):
admissible control sets `G₁`, `G₂` are nonempty, global Carathéodory solutions exist uniquely in
`[0, 1]^3` with `s(t) + i(t) + r(t) = 1`, and the Pontryagin optimality hypotheses of Theorems 1
and 2 are consistent. -/
theorem sir_optimal_control_nonvacuous :
    let ν : ℝ := 2 / 10
    let δ : ℝ := 1 / 10
    let s₀ : ℝ := 95 / 100
    let i₀ : ℝ := 5 / 100
    let r₀ : ℝ := 0
    let tf : ℝ := 1
    IsAdmissibleSIRControl1 tf (fun _ ↦ 0) ∧
    IsAdmissibleSIRControl2 tf (fun _ ↦ 0) (fun _ ↦ 0) ∧
    (∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
      IsSIRStrategy1State ν δ tf s₀ i₀ r₀ (fun _ ↦ 0) x ∧
      IsSIRStrategy2State ν δ tf s₀ i₀ r₀ (fun _ ↦ 0) (fun _ ↦ 0) x ∧
      (∀ t ∈ Icc 0 tf, x t 0 + x t 1 + x t 2 = 1) ∧
      (∀ t ∈ Icc 0 tf, ∀ k : Fin 3, x t k ∈ Icc (0 : ℝ) 1)) := by
  intro ν δ s₀ i₀ r₀ tf
  have hadm1 : IsAdmissibleSIRControl1 tf (fun _ ↦ 0) :=
    ⟨aestronglyMeasurable_const, fun _ _ ↦ left_mem_Icc.mpr zero_le_one⟩
  have hadm2 : IsAdmissibleSIRControl2 tf (fun _ ↦ 0) (fun _ ↦ 0) := ⟨hadm1, hadm1⟩
  let U₁ := Icc (0 : ℝ) 1
  have : CompactSpace U₁ := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨x_of, hx_traj, hx_box, _⟩ := existsUnique_caratheodorySIRTraj (by norm_num : (0 : ℝ) < tf)
    (by norm_num : (0 : ℝ) ≤ ν) (by norm_num : (0 : ℝ) ≤ δ)
    (by norm_num : (0 : ℝ) ≤ s₀) (by norm_num : (0 : ℝ) ≤ i₀) (by norm_num : (0 : ℝ) ≤ r₀)
    (by norm_num : s₀ + i₀ + r₀ = 1)
    (fun _ : U₁ ↦ (0 : ℝ)) (fun _ : U₁ ↦ (0 : ℝ))
    continuous_const continuous_const (fun _ ↦ ⟨left_mem_Icc.mpr zero_le_one,
      left_mem_Icc.mpr zero_le_one⟩)
  let u₀ : Dynamics.EkelandControl 0 tf U₁ :=
    Dynamics.EkelandControl.const 0 tf ⟨0, left_mem_Icc.mpr zero_le_one⟩
  refine ⟨hadm1, hadm2, x_of u₀, hx_traj u₀, hx_traj u₀, ?_, hx_box u₀⟩
  exact isCaratheodorySIRTraj_sum_eq_one
    aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ _ ↦ ⟨left_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr zero_le_one⟩)
    (hx_traj u₀) (by norm_num : s₀ + i₀ + r₀ = 1)

private lemma sir_infected_eq_zero_of_init_zero {ν δ tf s₀ r₀ : ℝ} (htf : 0 ≤ tf)
    (hν : 0 ≤ ν) (hδ : 0 ≤ δ) (hs₀ : 0 ≤ s₀) (hr₀ : 0 ≤ r₀) (hsum0 : s₀ + 0 + r₀ = 1)
    {u₁ u₂ : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu₁ : IsAdmissibleSIRControl1 tf u₁) (hu₂ : IsAdmissibleSIRControl1 tf u₂)
    (hx : IsCaratheodorySIRTraj ν δ tf s₀ 0 r₀ u₁ u₂ x) :
    ∀ t ∈ Icc 0 tf, x t 1 = 0 := by
  have hbox := mem_box_of_isCaratheodorySIRTraj htf hν hδ hs₀ le_rfl hr₀ hsum0
    hu₁.1 hu₂.1 (fun t ht ↦ ⟨hu₁.2 t ht, hu₂.2 t ht⟩) hx
  have hall_int := integrableOn_sirControlledField (ν := ν) (δ := δ)
    hx.continuousOn hu₁.1 hu₂.1 (fun t ht ↦ ⟨hu₁.2 t ht, hu₂.2 t ht⟩)
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 1).comp
      e.toContinuousLinearMap
  have hf1_all : IntegrableOn (fun τ ↦ ν * x τ 0 * x τ 1 - δ * x τ 1 - u₁ τ * x τ 1)
      (Icc 0 tf) := p1.integrable_comp hall_int
  have h0_eq : x 0 = sirVec s₀ 0 r₀ := by simpa using hx.eq_add_integral 0 (left_mem_Icc.mpr htf)
  have hneg : ∀ t ∈ Icc 0 tf, 0 ≤ -x t 1 := by
    refine nonneg_on_Icc_of_sub_le_integral htf (coord_continuousOn hx.continuousOn 1).neg
      (by simp [h0_eq]) (integrableOn_const (C := ν) (hs := measure_Icc_lt_top.ne))
      fun a b M ha hab hbt hfa hnonpos hM ↦ ?_
    have hint_ab : IntervalIntegrable
        (fun τ ↦ ν * x τ 0 * x τ 1 - δ * x τ 1 - u₁ τ * x τ 1) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (hf1_all.mono_set (Icc_subset_Icc ha hbt))
    have hdiff : x b 1 - x a 1 =
        ∫ τ in a..b, (ν * x τ 0 * x τ 1 - δ * x τ 1 - u₁ τ * x τ 1) := by
      have ha_int : IntervalIntegrable
          (fun τ ↦ sirControlledField ν δ (x τ) (u₁ τ) (u₂ τ)) volume 0 a :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr
          (hall_int.mono_set (Icc_subset_Icc_right (hab.trans hbt)))
      have hab_vec : x b - x a = ∫ τ in a..b, sirControlledField ν δ (x τ) (u₁ τ) (u₂ τ) := by
        rw [hx.eq_add_integral b ⟨ha.trans hab, hbt⟩,
          hx.eq_add_integral a ⟨ha, hab.trans hbt⟩, add_sub_add_left_eq_sub,
          sub_eq_iff_eq_add', intervalIntegral.integral_add_adjacent_intervals ha_int
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
              (hall_int.mono_set (Icc_subset_Icc ha hbt)))]
      rw [← PiLp.sub_apply, congrArg (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 1) hab_vec,
        coord_intervalIntegral ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
          (hall_int.mono_set (Icc_subset_Icc ha hbt))) 1]
      rfl
    have hle_int : ∫ τ in a..b, (ν * x τ 0 * x τ 1 - δ * x τ 1 - u₁ τ * x τ 1) ≤
        ∫ _ in a..b, M * ν := by
      refine intervalIntegral.integral_mono_on hab hint_ab intervalIntegrable_const fun τ hτ ↦ ?_
      have hτ' : τ ∈ Icc 0 tf := ⟨ha.trans hτ.1, hτ.2.trans hbt⟩
      have hbx0 := hbox τ hτ' 0
      have hbx1 := hbox τ hτ' 1
      have hMτ : x τ 1 ≤ M := by linarith [hM τ hτ]
      have h1 : ν * x τ 0 * x τ 1 ≤ ν * 1 * M :=
        mul_le_mul (mul_le_mul_of_nonneg_left hbx0.2 hν) hMτ hbx1.1 (mul_nonneg hν zero_le_one)
      have h2 : 0 ≤ δ * x τ 1 := mul_nonneg hδ hbx1.1
      have h3 : 0 ≤ u₁ τ * x τ 1 := mul_nonneg (hu₁.2 τ hτ').1 hbx1.1
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle_int ⊢
    linarith
  intro t ht
  exact le_antisymm (by linarith [hneg t ht]) (hbox t ht 1).1

/-- Joint non-vacuity witness inhabiting **every** hypothesis of Theorems 1 and 2
(`sir_strategy1_optimal_control`, `sir_strategy2_optimal_control`) simultaneously, including the
global optimality assumptions `h_opt`, at the disease-free parameter regime (`ν = 0.2`, `δ = 0.1`,
`s₀ = 0.95`, `i₀ = 0`, `r₀ = 0.05`, `B = 1`, `C₁ = 1`, `C₂ = 5`, `C₃ = 5`). -/
theorem sir_optimal_control_joint_nonvacuous :
    let ν : ℝ := 2 / 10
    let δ : ℝ := 1 / 10
    let B : ℝ := 1
    let C₁ : ℝ := 1
    let C₂ : ℝ := 5
    let C₃ : ℝ := 5
    let s₀ : ℝ := 95 / 100
    let i₀ : ℝ := 0
    let r₀ : ℝ := 5 / 100
    let tf : ℝ := 1
    let ηStar : ℝ → ℝ := fun _ ↦ 0
    let xStar : ℝ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ sirVec s₀ i₀ r₀
    IsAdmissibleSIRControl1 tf ηStar ∧
    IsAdmissibleSIRControl2 tf ηStar ηStar ∧
    IsSIRStrategy1State ν δ tf s₀ i₀ r₀ ηStar xStar ∧
    IsSIRStrategy2State ν δ tf s₀ i₀ r₀ ηStar ηStar xStar ∧
    (∀ (η : ℝ → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 3)),
      IsAdmissibleSIRControl1 tf η → IsSIRStrategy1State ν δ tf s₀ i₀ r₀ η x →
        sirStrategy1Cost B tf xStar ηStar ≤ sirStrategy1Cost B tf x η) ∧
    (∀ (η₁ η₂ : ℝ → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 3)),
      IsAdmissibleSIRControl2 tf η₁ η₂ → IsSIRStrategy2State ν δ tf s₀ i₀ r₀ η₁ η₂ x →
        sirStrategy2Cost C₁ C₂ C₃ tf xStar ηStar ηStar ≤
          sirStrategy2Cost C₁ C₂ C₃ tf x η₁ η₂) := by
  intro ν δ B C₁ C₂ C₃ s₀ i₀ r₀ tf ηStar xStar
  have hadm1 : IsAdmissibleSIRControl1 tf ηStar :=
    ⟨aestronglyMeasurable_const, fun _ _ ↦ left_mem_Icc.mpr zero_le_one⟩
  have hadm2 : IsAdmissibleSIRControl2 tf ηStar ηStar := ⟨hadm1, hadm1⟩
  have hzero_field : sirControlledField ν δ (sirVec s₀ 0 r₀) 0 0 = 0 := by
    ext k; fin_cases k <;> simp
  have hstate : IsCaratheodorySIRTraj ν δ tf s₀ i₀ r₀ ηStar ηStar xStar := by
    refine IsCaratheodorySIRTraj.mk continuousOn_const fun t _ ↦ ?_
    simp [xStar, ηStar, i₀, hzero_field]
  refine ⟨hadm1, hadm2, hstate, hstate, ?_, ?_⟩
  · intro η x hη hx
    have hi0 := sir_infected_eq_zero_of_init_zero zero_le_one (by norm_num : (0 : ℝ) ≤ ν)
      (by norm_num : (0 : ℝ) ≤ δ) (by norm_num : (0 : ℝ) ≤ s₀) (by norm_num : (0 : ℝ) ≤ r₀)
      (by norm_num : s₀ + 0 + r₀ = 1) hadm1 hη hx
    have hstar : sirStrategy1Cost B tf xStar ηStar = 0 := by
      simp [sirStrategy1Cost, xStar, ηStar, i₀]
    rw [hstar]
    refine intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ ?_
    rw [hi0 t ht, zero_add]
    exact mul_nonneg (by norm_num : (0 : ℝ) ≤ B / 2) (sq_nonneg _)
  · intro η₁ η₂ x hη hx
    have hi0 := sir_infected_eq_zero_of_init_zero zero_le_one (by norm_num : (0 : ℝ) ≤ ν)
      (by norm_num : (0 : ℝ) ≤ δ) (by norm_num : (0 : ℝ) ≤ s₀) (by norm_num : (0 : ℝ) ≤ r₀)
      (by norm_num : s₀ + 0 + r₀ = 1) hη.1 hη.2 hx
    have hstar : sirStrategy2Cost C₁ C₂ C₃ tf xStar ηStar ηStar = 0 := by
      simp [sirStrategy2Cost, xStar, ηStar, i₀]
    rw [hstar]
    refine intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ ?_
    rw [hi0 t ht, mul_zero, zero_add]
    exact add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ C₂ / 2) (sq_nonneg _))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ C₃ / 2) (sq_nonneg _))

end Papers.arxiv_1908_07974
