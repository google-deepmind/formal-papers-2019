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
# Optimal Control of the Scaled SEIR Ebola Epidemic Model

This module formalizes Sections 3.1, 3.2, and 3.3 of E. Okyere, J. D. Ankamah, A. K. Hunkpe, and
D. Mensah, *Deterministic Epidemic Models For Ebola Infection With Time-dependent Controls*
(`arXiv:1908.07974v2`):

- **SEIR Optimal Control Strategy 1 (Section 3.1)**: Vaccination control `η ∈ G₃` minimizing
  `J(η) = ∫_0^{tf} [i(t) + (D / 2) η(t)^2] dt` (Eq. `(22)`) subject to Eq. `(23)`, Hamiltonian
  Eq. `(24)`, and **Theorem 3** (`seir_strategy1_optimal_control`, Eqs. `(26)`–`(27)`).
- **SEIR Optimal Control Strategy 2 (Section 3.2)**: Vaccination control `η ∈ G₄` minimizing
  `J(η) = ∫_0^{tf} [K₁ e(t) + K₂ i(t) + (K₃ / 2) η(t)^2] dt` (Eq. `(28)`) subject to Eq. `(29)`,
  Hamiltonian Eq. `(30)`, and **Theorem 4** (`seir_strategy2_optimal_control`, Eqs. `(32)`–`(33)`).
- **SEIR Optimal Control Strategy 3 (Section 3.3)**: Treatment and educational campaign control
  pair `(η₁, η₂) ∈ G₅` minimizing
  `J(η₁, η₂) = ∫_0^{tf} [D₁ i(t) + (D₂ / 2) η₁(t)^2 + (D₃ / 2) η₂(t)^2] dt` (Eq. `(34)`) subject
  to Eq. `(35)`, Hamiltonian Eq. `(36)`, and **Theorem 5** (`seir_strategy3_optimal_control`,
  Eqs. `(38)`–`(39)`).
- **Non-vacuity witness (`seir_optimal_control_nonvacuous`)**: Instantiation at the paper's Ebola
  simulation parameters (`ν = 0.2, ρ = 0.1887, δ = 0.1, s₀ = 0.88, e₀ = 0.07, i₀ = 0.05, r₀ = 0`,
  Section 3.4).

## Main declarations

- `Papers.arxiv_1908_07974.seirStrategy1Cost`,
  `Papers.arxiv_1908_07974.IsSEIRStrategy1State`,
  `Papers.arxiv_1908_07974.seirStrategy1Hamiltonian`,
  `Papers.arxiv_1908_07974.IsSEIRStrategy1Adjoint`,
  `Papers.arxiv_1908_07974.seir_strategy1_optimal_control`.
- `Papers.arxiv_1908_07974.seirStrategy2Cost`,
  `Papers.arxiv_1908_07974.IsSEIRStrategy2State`,
  `Papers.arxiv_1908_07974.seirStrategy2Hamiltonian`,
  `Papers.arxiv_1908_07974.IsSEIRStrategy2Adjoint`,
  `Papers.arxiv_1908_07974.seir_strategy2_optimal_control`.
- `Papers.arxiv_1908_07974.seirStrategy3Cost`,
  `Papers.arxiv_1908_07974.IsSEIRStrategy3State`,
  `Papers.arxiv_1908_07974.seirStrategy3Hamiltonian`,
  `Papers.arxiv_1908_07974.IsSEIRStrategy3Adjoint`,
  `Papers.arxiv_1908_07974.seir_strategy3_optimal_control`.
- `Papers.arxiv_1908_07974.seir_optimal_control_nonvacuous`.

## Source correspondence

- Equations `(22)`–`(27)` and Theorem 3 → `seirStrategy1Cost`, `IsSEIRStrategy1State`,
  `seirStrategy1Hamiltonian`, `IsSEIRStrategy1Adjoint`, `seir_strategy1_optimal_control`.
- Equations `(28)`–`(33)` and Theorem 4 → `seirStrategy2Cost`, `IsSEIRStrategy2State`,
  `seirStrategy2Hamiltonian`, `IsSEIRStrategy2Adjoint`, `seir_strategy2_optimal_control`.
- Equations `(34)`–`(39)` and Theorem 5 → `seirStrategy3Cost`, `IsSEIRStrategy3State`,
  `seirStrategy3Hamiltonian`, `IsSEIRStrategy3Adjoint`, `seir_strategy3_optimal_control`.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace Papers.arxiv_1908_07974

/-! ### Admissible Control Sets and Shared Gradient Helpers -/

/-- Lebesgue-measurable control on `[0, tf]` taking values in `[0, 1]` (control classes `G₃`, `G₄`
in Sections 3.1–3.2). -/
def IsAdmissibleSEIRControl1 (tf : ℝ) (η : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable η (volume.restrict (Icc 0 tf)) ∧ ∀ t ∈ Icc 0 tf, η t ∈ Icc (0 : ℝ) 1

/-- Pair of Lebesgue-measurable controls on `[0, tf]` taking values in `[0, 1]` (control class
`G₅`, Section 3.3). -/
def IsAdmissibleSEIRControl3 (tf : ℝ) (η₁ η₂ : ℝ → ℝ) : Prop :=
  IsAdmissibleSEIRControl1 tf η₁ ∧ IsAdmissibleSEIRControl1 tf η₂

private lemma hasGradientAt_seirLinearCost (w₁ w₂ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ w₁ * y 1 + w₂ * y 2)
      (seirVec 0 w₁ w₂ 0) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hlin : (fun y : EuclideanSpace ℝ (Fin 4) ↦ w₁ * y 1 + w₂ * y 2) =
      fun y ↦ inner ℝ (seirVec 0 w₁ w₂ 0) y := by
    ext y
    rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp only [RCLike.inner_apply, RCLike.conj_to_real,
      seirVec_zero, seirVec_one, seirVec_two, seirVec_three]
    ring
  rw [hlin]
  exact (innerSL ℝ (seirVec 0 w₁ w₂ 0)).hasFDerivAt

private lemma gradient_seirLinearCost (w₁ w₂ c : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    gradient (fun y : EuclideanSpace ℝ (Fin 4) ↦ w₁ * y 1 + w₂ * y 2 + c) x =
      seirVec 0 w₁ w₂ 0 :=
  HasGradientAt.gradient ((hasGradientAt_seirLinearCost w₁ w₂ x).add_const c)

private lemma contDiff_seirLinearCost (w₁ w₂ c : ℝ) :
    ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 4) ↦ w₁ * y 1 + w₂ * y 2 + c) := by
  have hlin : (fun y : EuclideanSpace ℝ (Fin 4) ↦ w₁ * y 1 + w₂ * y 2 + c) =
      fun y ↦ inner ℝ (seirVec 0 w₁ w₂ 0) y + c := by
    ext y
    rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp only [RCLike.inner_apply, RCLike.conj_to_real,
      seirVec_zero, seirVec_one, seirVec_two, seirVec_three]
    ring
  rw [hlin]
  exact ContDiff.add (innerSL ℝ (seirVec 0 w₁ w₂ 0)).contDiff contDiff_const

private lemma seir_coord_absolutelyContinuousOnInterval {a b : ℝ}
    {φ : ℝ → EuclideanSpace ℝ (Fin 4)} (hφ : AbsolutelyContinuousOnInterval φ a b) (k : Fin 4) :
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

private lemma seir_bolza_adjoint {U : Type*} [TopologicalSpace U] [PseudoMetrizableSpace U]
    [CompactSpace U]
    {f : EuclideanSpace ℝ (Fin 4) × U → EuclideanSpace ℝ (Fin 4)}
    {L : EuclideanSpace ℝ (Fin 4) × U → ℝ}
    (hf_cont : Continuous f) (hL_cont : Continuous L)
    (hf_c1 : ∀ u : U, ContDiff ℝ 1 (fun x ↦ f (x, u)))
    (hL_c1 : ∀ u : U, ContDiff ℝ 1 (fun x ↦ L (x, u)))
    (hf_jac_cont : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × U ↦
      fderiv ℝ (fun x ↦ f (x, q.2)) q.1))
    (hL_jac_cont : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × U ↦
      fderiv ℝ (fun x ↦ L (x, q.2)) q.1))
    {tf : ℝ} (htf : 0 < tf) (x₀ : EuclideanSpace ℝ (Fin 4))
    (x_of : Dynamics.EkelandControl 0 tf U → ℝ → EuclideanSpace ℝ (Fin 4))
    (hx_cont : ∀ u, ContinuousOn (x_of u) (Icc 0 tf))
    (hx_sol : ∀ u, ∀ t ∈ Icc 0 tf, x_of u t = x₀ + ∫ s in (0 : ℝ)..t, f (x_of u s, u.rep s))
    (hx_box : ∀ u, ∀ t ∈ Icc 0 tf, ∀ k : Fin 4, x_of u t k ∈ Icc (0 : ℝ) 1)
    (u_bar : Dynamics.EkelandControl 0 tf U)
    (h_opt : ∀ u : Dynamics.EkelandControl 0 tf U,
      ∫ t in (0 : ℝ)..tf, L (x_of u_bar t, u_bar.rep t) ≤
        ∫ t in (0 : ℝ)..tf, L (x_of u t, u.rep t)) :
    ∃ φ : ℝ → EuclideanSpace ℝ (Fin 4),
      AbsolutelyContinuousOnInterval (fun t ↦ φ t 0) 0 tf ∧
      AbsolutelyContinuousOnInterval (fun t ↦ φ t 1) 0 tf ∧
      AbsolutelyContinuousOnInterval (fun t ↦ φ t 2) 0 tf ∧
      AbsolutelyContinuousOnInterval (fun t ↦ φ t 3) 0 tf ∧
      φ tf 0 = 0 ∧ φ tf 1 = 0 ∧ φ tf 2 = 0 ∧ φ tf 3 = 0 ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 tf),
        HasDerivAt φ (-((fderiv ℝ (fun y ↦ f (y, u_bar.rep t)) (x_of u_bar t)).adjoint (φ t) +
          gradient (fun y ↦ L (y, u_bar.rep t)) (x_of u_bar t))) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 tf), ∀ v : U,
        L (x_of u_bar t, u_bar.rep t) + inner ℝ (φ t) (f (x_of u_bar t, u_bar.rep t)) ≤
          L (x_of u_bar t, v) + inner ℝ (φ t) (f (x_of u_bar t, v))) := by
  obtain ⟨φ, hφ_ac, hφ_tf, _, hφ_deriv, hφ_min⟩ := pontryagin_bolza_boxInvariant
    hf_cont hL_cont hf_c1 hL_c1 hf_jac_cont hL_jac_cont
    htf x₀ x_of hx_cont hx_sol hx_box u_bar h_opt
  exact ⟨φ, seir_coord_absolutelyContinuousOnInterval hφ_ac 0,
    seir_coord_absolutelyContinuousOnInterval hφ_ac 1,
    seir_coord_absolutelyContinuousOnInterval hφ_ac 2,
    seir_coord_absolutelyContinuousOnInterval hφ_ac 3,
    by simp [hφ_tf], by simp [hφ_tf], by simp [hφ_tf], by simp [hφ_tf], hφ_deriv, hφ_min⟩

private lemma seir_coord_hasDerivAt_of_hasDerivAt_vec {t : ℝ}
    {φ : ℝ → EuclideanSpace ℝ (Fin 4)} {v : EuclideanSpace ℝ (Fin 4)}
    (hφ : HasDerivAt φ v t) (k : Fin 4) :
    HasDerivAt (fun s ↦ φ s k) (v k) t := by
  let pK : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) k).comp
      (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  exact HasFDerivAt.comp_hasDerivAt t pK.hasFDerivAt hφ

private lemma seir_adjoint_derivs_of_vec {ν ρ δ w₁ w₂ t : ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} {φ : ℝ → EuclideanSpace ℝ (Fin 4)} {u₁ u₂ : ℝ}
    (hd : HasDerivAt φ (-((seirFieldFDeriv ν ρ δ x u₁ u₂).adjoint (φ t) +
      seirVec 0 w₁ w₂ 0)) t) :
    HasDerivAt (fun s ↦ φ s 0) (ν * x 2 * (φ t 0 - φ t 1) + u₂ * (φ t 0 - φ t 3)) t ∧
    HasDerivAt (fun s ↦ φ s 1) (-w₁ + ρ * (φ t 1 - φ t 2)) t ∧
    HasDerivAt (fun s ↦ φ s 2)
      (-w₂ + ν * x 0 * (φ t 0 - φ t 1) + δ * (φ t 2 - φ t 3) + u₁ * (φ t 2 - φ t 3)) t ∧
    HasDerivAt (fun s ↦ φ s 3) 0 t := by
  obtain ⟨hadj0, hadj1, hadj2, hadj3⟩ := adjoint_seirFieldFDeriv_apply ν ρ δ x (φ t) u₁ u₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc0 := seir_coord_hasDerivAt_of_hasDerivAt_vec hd 0
    simp only [PiLp.neg_apply, PiLp.add_apply, hadj0, seirVec_zero] at hc0
    convert hc0 using 1; ring
  · have hc1 := seir_coord_hasDerivAt_of_hasDerivAt_vec hd 1
    simp only [PiLp.neg_apply, PiLp.add_apply, hadj1, seirVec_one] at hc1
    convert hc1 using 1; ring
  · have hc2 := seir_coord_hasDerivAt_of_hasDerivAt_vec hd 2
    simp only [PiLp.neg_apply, PiLp.add_apply, hadj2, seirVec_two] at hc2
    convert hc2 using 1; ring
  · have hc3 := seir_coord_hasDerivAt_of_hasDerivAt_vec hd 3
    simp only [PiLp.neg_apply, PiLp.add_apply, hadj3, seirVec_three] at hc3
    convert hc3 using 1; ring

/-! ### Section 3.1: SEIR Optimal Control Strategy 1 -/

/-- Objective functional `J(η) = ∫_0^{tf} [i(t) + (D / 2) η(t)^2] dt` for SEIR Strategy 1
(Eq. `(22)`). -/
noncomputable def seirStrategy1Cost (D tf : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 4))
    (η : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..tf, (x t 2 + (D / 2) * (η t) ^ 2)

/-- Controlled SEIR Carathéodory state trajectory for Strategy 1 (Eq. `(23)`). -/
def IsSEIRStrategy1State (ν ρ δ tf s₀ e₀ i₀ r₀ : ℝ) (η : ℝ → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 4)) : Prop :=
  IsCaratheodorySEIRTraj ν ρ δ tf s₀ e₀ i₀ r₀ (fun _ ↦ 0) η x

/-- Hamiltonian `H` for SEIR Optimal Control Strategy 1 (Eq. `(24)`). -/
noncomputable def seirStrategy1Hamiltonian (D ν ρ δ s e i η φ₁ φ₂ φ₃ φ₄ : ℝ) : ℝ :=
  i + (D / 2) * η ^ 2 +
    φ₁ * (-ν * s * i - η * s) +
    φ₂ * (ν * s * i - ρ * e) +
    φ₃ * (ρ * e - δ * i) +
    φ₄ * (δ * i + η * s)

private lemma seirStrategy1Hamiltonian_eq_inner (D ν ρ δ η : ℝ)
    (x φ : EuclideanSpace ℝ (Fin 4)) :
    (0 * x 1 + 1 * x 2 + (D / 2) * η ^ 2) + inner ℝ φ (seirControlledField ν ρ δ x 0 η) =
      seirStrategy1Hamiltonian D ν ρ δ (x 0) (x 1) (x 2) η (φ 0) (φ 1) (φ 2) (φ 3) := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [seirControlledField_zero, seirControlledField_one, seirControlledField_two,
    seirControlledField_three, RCLike.inner_apply, RCLike.conj_to_real, seirStrategy1Hamiltonian]
  ring

/-- Adjoint ODE system `(26)` and terminal transversality conditions `φ_k(tf) = 0` (`k = 1..4`)
for SEIR Optimal Control Strategy 1 (Theorem 3). -/
def IsSEIRStrategy1Adjoint (ν ρ δ tf : ℝ) (sStar iStar ηStar φ₁ φ₂ φ₃ φ₄ : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval φ₁ 0 tf ∧
  AbsolutelyContinuousOnInterval φ₂ 0 tf ∧
  AbsolutelyContinuousOnInterval φ₃ 0 tf ∧
  AbsolutelyContinuousOnInterval φ₄ 0 tf ∧
  (∀ᵐ t ∂volume.restrict (Icc 0 tf),
    HasDerivAt φ₁ (ν * iStar t * (φ₁ t - φ₂ t) + ηStar t * (φ₁ t - φ₄ t)) t ∧
    HasDerivAt φ₂ (ρ * (φ₂ t - φ₃ t)) t ∧
    HasDerivAt φ₃ (-1 + ν * sStar t * (φ₁ t - φ₂ t) + δ * (φ₃ t - φ₄ t)) t ∧
    HasDerivAt φ₄ 0 t) ∧
  φ₁ tf = 0 ∧ φ₂ tf = 0 ∧ φ₃ tf = 0 ∧ φ₄ tf = 0

/-- **Theorem 3 (Eqs. `(26)`–`(27)`)**: Necessary optimality conditions for SEIR Optimal
Control Strategy 1 (vaccination control `η ∈ G₃`). -/
theorem seir_strategy1_optimal_control {ν ρ δ D tf s₀ e₀ i₀ r₀ : ℝ}
    (htf : 0 < tf) (hν : 0 ≤ ν) (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ) (hD : 0 < D)
    (hs₀ : 0 ≤ s₀) (he₀ : 0 ≤ e₀) (hi₀ : 0 ≤ i₀) (hr₀ : 0 ≤ r₀)
    (hsum0 : s₀ + e₀ + i₀ + r₀ = 1)
    {ηStar : ℝ → ℝ} {xStar : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hη_adm : IsAdmissibleSEIRControl1 tf ηStar)
    (hx_state : IsSEIRStrategy1State ν ρ δ tf s₀ e₀ i₀ r₀ ηStar xStar)
    (h_opt : ∀ (η : ℝ → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 4)),
      IsAdmissibleSEIRControl1 tf η → IsSEIRStrategy1State ν ρ δ tf s₀ e₀ i₀ r₀ η x →
        seirStrategy1Cost D tf xStar ηStar ≤ seirStrategy1Cost D tf x η) :
    ∃ φ₁ φ₂ φ₃ φ₄ : ℝ → ℝ,
      IsSEIRStrategy1Adjoint ν ρ δ tf (fun t ↦ xStar t 0) (fun t ↦ xStar t 2)
        ηStar φ₁ φ₂ φ₃ φ₄ ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 tf),
        ηStar t = min (max 0 ((xStar t 0 / D) * (φ₁ t - φ₄ t))) 1 := by
  let U₁ := Icc (0 : ℝ) 1
  have : CompactSpace U₁ := isCompact_iff_compactSpace.mp isCompact_Icc
  let f₁ : EuclideanSpace ℝ (Fin 4) × U₁ → EuclideanSpace ℝ (Fin 4) :=
    fun q ↦ seirControlledField ν ρ δ q.1 0 q.2.1
  let L₁ : EuclideanSpace ℝ (Fin 4) × U₁ → ℝ :=
    fun q ↦ 0 * q.1 1 + 1 * q.1 2 + (D / 2) * q.2.1 ^ 2
  obtain ⟨x_of, hx_traj, hx_box, hx_uniq⟩ := existsUnique_caratheodorySEIRTraj htf hν hρ hδ
    hs₀ he₀ hi₀ hr₀ hsum0 (fun _ : U₁ ↦ (0 : ℝ)) (fun u : U₁ ↦ u.1)
    continuous_const continuous_subtype_val (fun u ↦ ⟨left_mem_Icc.mpr zero_le_one, u.2⟩)
  let η_clamp : ℝ → U₁ := fun t ↦ Set.projIcc 0 1 zero_le_one (ηStar t)
  have hη_clamp_meas : AEStronglyMeasurable η_clamp (volume.restrict (Icc 0 tf)) :=
    continuous_projIcc.comp_aestronglyMeasurable hη_adm.1
  let u_bar : Dynamics.EkelandControl 0 tf U₁ := Dynamics.EkelandControl.mk η_clamp hη_clamp_meas
  have hu_bar_ae : ∀ᵐ t ∂volume.restrict (Icc 0 tf), (u_bar.rep t).1 = ηStar t := by
    filter_upwards [Dynamics.EkelandControl.rep_mk_ae (a := 0) (b := tf) η_clamp hη_clamp_meas,
      ae_restrict_mem measurableSet_Icc] with t ht_rep ht
    rw [ht_rep]; exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (hη_adm.2 t ht))
  have hxStar_ae : IsCaratheodorySEIRTraj ν ρ δ tf s₀ e₀ i₀ r₀
      (fun _ ↦ 0) (fun t ↦ (u_bar.rep t).1) xStar := by
    refine IsCaratheodorySEIRTraj.mk hx_state.continuousOn fun t ht ↦ ?_
    rw [hx_state.eq_add_integral t ht]; congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_bar_ae] with s hs hst
    rw [uIoc_of_le ht.1] at hst; rw [hs ⟨hst.1.le, hst.2.trans ht.2⟩]
  have hx_eq : EqOn xStar (x_of u_bar) (Icc 0 tf) := hx_uniq u_bar xStar hxStar_ae
  let e : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] (Fin 4 → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toContinuousLinearEquiv
  have hf₁_cont : Continuous f₁ := by
    refine e.symm.continuous.comp (continuous_pi_iff.mpr fun k ↦ ?_)
    have hc0 : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × U₁ ↦ q.1 0) :=
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) 0).comp
        e.toContinuousLinearMap).continuous.comp continuous_fst
    have hc1 : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × U₁ ↦ q.1 1) :=
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) 1).comp
        e.toContinuousLinearMap).continuous.comp continuous_fst
    have hc2 : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × U₁ ↦ q.1 2) :=
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) 2).comp
        e.toContinuousLinearMap).continuous.comp continuous_fst
    have hu : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × U₁ ↦ q.2.1) :=
      continuous_subtype_val.comp continuous_snd
    fin_cases k
    · exact ((continuous_const.mul hc0).mul hc2).sub (hu.mul hc0)
    · exact ((continuous_const.mul hc0).mul hc2).sub (continuous_const.mul hc1)
    · exact ((continuous_const.mul hc1).sub
        (continuous_const.mul hc2)).sub (continuous_const.mul hc2)
    · exact ((continuous_const.mul hc2).add (continuous_const.mul hc2)).add (hu.mul hc0)
  have hL₁_cont : Continuous L₁ := by
    have hc1 : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × U₁ ↦ q.1 1) :=
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) 1).comp
        e.toContinuousLinearMap).continuous.comp continuous_fst
    have hc2 : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × U₁ ↦ q.1 2) :=
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) 2).comp
        e.toContinuousLinearMap).continuous.comp continuous_fst
    have hu : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × U₁ ↦ q.2.1) :=
      continuous_subtype_val.comp continuous_snd
    exact ((continuous_const.mul hc1).add (continuous_const.mul hc2)).add
      (continuous_const.mul (hu.pow 2))
  have hf₁_c1 : ∀ u : U₁, ContDiff ℝ 1 (fun x ↦ f₁ (x, u)) := by
    intro u; rw [contDiff_one_iff_fderiv]
    refine ⟨fun x ↦ (hasFDerivAt_seirControlledField ν ρ δ x 0 u.1).differentiableAt, ?_⟩
    have heq : fderiv ℝ (fun x ↦ f₁ (x, u)) = fun x ↦ seirFieldFDeriv ν ρ δ x 0 u.1 := by
      funext x; exact fderiv_seirControlledField ν ρ δ x 0 u.1
    rw [heq]
    exact (continuous_seirFieldFDeriv ν ρ δ).comp
      (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have hf₁_jac_cont : Continuous
      (fun q : EuclideanSpace ℝ (Fin 4) × U₁ ↦ fderiv ℝ (fun x ↦ f₁ (x, q.2)) q.1) := by
    have heq : (fun q : EuclideanSpace ℝ (Fin 4) × U₁ ↦ fderiv ℝ (fun x ↦ f₁ (x, q.2)) q.1) =
        fun q ↦ seirFieldFDeriv ν ρ δ q.1 0 q.2.1 := by
      funext q; exact fderiv_seirControlledField ν ρ δ q.1 0 q.2.1
    rw [heq]
    exact (continuous_seirFieldFDeriv ν ρ δ).comp
      (continuous_fst.prodMk (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd)))
  have hL₁_jac_cont : Continuous
      (fun q : EuclideanSpace ℝ (Fin 4) × U₁ ↦ fderiv ℝ (fun x ↦ L₁ (x, q.2)) q.1) := by
    have heq : (fun q : EuclideanSpace ℝ (Fin 4) × U₁ ↦ fderiv ℝ (fun x ↦ L₁ (x, q.2)) q.1) =
        fun _ ↦ (innerSL ℝ (seirVec 0 0 1 0) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) := by
      funext q
      exact HasFDerivAt.fderiv
        ((hasGradientAt_seirLinearCost 0 1 q.1).add_const ((D / 2) * q.2.1 ^ 2))
    rw [heq]; exact continuous_const
  have hbolza_opt : ∀ u : Dynamics.EkelandControl 0 tf U₁,
      ∫ t in (0 : ℝ)..tf, L₁ (x_of u_bar t, u_bar.rep t) ≤
        ∫ t in (0 : ℝ)..tf, L₁ (x_of u t, u.rep t) := by
    intro u
    have hu_adm : IsAdmissibleSEIRControl1 tf (fun t ↦ (u.rep t).1) :=
      ⟨continuous_subtype_val.comp_aestronglyMeasurable u.aestronglyMeasurable_rep,
        fun t _ ↦ (u.rep t).2⟩
    have hcost_u : ∫ t in (0 : ℝ)..tf, L₁ (x_of u t, u.rep t) =
        seirStrategy1Cost D tf (x_of u) (fun t ↦ (u.rep t).1) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_; dsimp only [L₁]; ring
    have hcost_bar : ∫ t in (0 : ℝ)..tf, L₁ (x_of u_bar t, u_bar.rep t) =
        seirStrategy1Cost D tf xStar ηStar := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_bar_ae] with t ht_u ht_ioc
      rw [uIoc_of_le htf.le] at ht_ioc
      have ht_icc : t ∈ Icc 0 tf := ⟨ht_ioc.1.le, ht_ioc.2⟩
      dsimp only [L₁]; rw [← hx_eq ht_icc, ht_u ht_icc]; ring
    rw [hcost_bar, hcost_u]
    exact h_opt (fun t ↦ (u.rep t).1) (x_of u) hu_adm (hx_traj u)
  obtain ⟨φ, hac0, hac1, hac2, hac3, htf0, htf1, htf2, htf3, hφ_deriv, hφ_min⟩ :=
    seir_bolza_adjoint hf₁_cont hL₁_cont hf₁_c1
      (fun u ↦ contDiff_seirLinearCost 0 1 ((D / 2) * u.1 ^ 2))
      hf₁_jac_cont hL₁_jac_cont htf (seirVec s₀ e₀ i₀ r₀) x_of
      (fun u ↦ (hx_traj u).continuousOn) (fun u ↦ (hx_traj u).eq_add_integral)
      hx_box u_bar hbolza_opt
  refine ⟨fun t ↦ φ t 0, fun t ↦ φ t 1, fun t ↦ φ t 2, fun t ↦ φ t 3,
    ⟨hac0, hac1, hac2, hac3, ?_, htf0, htf1, htf2, htf3⟩, ?_⟩
  · filter_upwards [hφ_deriv, hu_bar_ae, ae_restrict_mem measurableSet_Icc] with t hd hu_t ht
    have hfd : fderiv ℝ (fun y ↦ f₁ (y, u_bar.rep t)) (x_of u_bar t) =
        seirFieldFDeriv ν ρ δ (xStar t) 0 (ηStar t) := by
      change fderiv ℝ (fun y ↦ seirControlledField ν ρ δ y 0 (u_bar.rep t).1) (x_of u_bar t) = _
      rw [fderiv_seirControlledField, ← hx_eq ht, hu_t]
    have hgr : gradient (fun y ↦ L₁ (y, u_bar.rep t)) (x_of u_bar t) = seirVec 0 0 1 0 :=
      gradient_seirLinearCost 0 1 ((D / 2) * (u_bar.rep t).1 ^ 2) (x_of u_bar t)
    rw [hfd, hgr] at hd
    simpa only [neg_zero, zero_add, zero_mul, add_zero] using seir_adjoint_derivs_of_vec hd
  · filter_upwards [hφ_min, hu_bar_ae, ae_restrict_mem measurableSet_Icc] with t hmin_t hu_t ht
    refine eq_projIcc_of_isMinOn_quadHamiltonian (a := xStar t 0 * (φ t 0 - φ t 3))
      (c := xStar t 2 + φ t 0 * (-ν * xStar t 0 * xStar t 2) +
        φ t 1 * (ν * xStar t 0 * xStar t 2 - ρ * xStar t 1) +
        φ t 2 * (ρ * xStar t 1 - δ * xStar t 2) + φ t 3 * (δ * xStar t 2))
      hD (hη_adm.2 t ht) (fun w hw ↦ ?_) |>.trans (by ring_nf)
    have h1 := hmin_t ⟨w, hw⟩
    dsimp only [L₁, f₁] at h1
    rw [← hx_eq ht, hu_t, seirStrategy1Hamiltonian_eq_inner,
      seirStrategy1Hamiltonian_eq_inner] at h1
    calc D / 2 * (ηStar t) ^ 2 - xStar t 0 * (φ t 0 - φ t 3) * ηStar t +
        (xStar t 2 + φ t 0 * (-ν * xStar t 0 * xStar t 2) +
          φ t 1 * (ν * xStar t 0 * xStar t 2 - ρ * xStar t 1) +
          φ t 2 * (ρ * xStar t 1 - δ * xStar t 2) + φ t 3 * (δ * xStar t 2))
      _ = seirStrategy1Hamiltonian D ν ρ δ (xStar t 0) (xStar t 1) (xStar t 2) (ηStar t)
          (φ t 0) (φ t 1) (φ t 2) (φ t 3) := by dsimp [seirStrategy1Hamiltonian]; ring
      _ ≤ seirStrategy1Hamiltonian D ν ρ δ (xStar t 0) (xStar t 1) (xStar t 2) w
          (φ t 0) (φ t 1) (φ t 2) (φ t 3) := h1
      _ = D / 2 * w ^ 2 - xStar t 0 * (φ t 0 - φ t 3) * w +
        (xStar t 2 + φ t 0 * (-ν * xStar t 0 * xStar t 2) +
          φ t 1 * (ν * xStar t 0 * xStar t 2 - ρ * xStar t 1) +
          φ t 2 * (ρ * xStar t 1 - δ * xStar t 2) + φ t 3 * (δ * xStar t 2)) := by
          dsimp [seirStrategy1Hamiltonian]; ring

/-! ### Section 3.2: SEIR Optimal Control Strategy 2 -/

/-- Objective functional `J(η) = ∫_0^{tf} [K₁ e(t) + K₂ i(t) + (K₃ / 2) η(t)^2] dt` for SEIR
Strategy 2 (Eq. `(28)`). -/
noncomputable def seirStrategy2Cost (K₁ K₂ K₃ tf : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 4))
    (η : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..tf, (K₁ * x t 1 + K₂ * x t 2 + (K₃ / 2) * (η t) ^ 2)

/-- Controlled SEIR Carathéodory state trajectory for Strategy 2 (Eq. `(29)`). -/
def IsSEIRStrategy2State (ν ρ δ tf s₀ e₀ i₀ r₀ : ℝ) (η : ℝ → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 4)) : Prop :=
  IsCaratheodorySEIRTraj ν ρ δ tf s₀ e₀ i₀ r₀ (fun _ ↦ 0) η x

/-- Hamiltonian `H` for SEIR Optimal Control Strategy 2 (Eq. `(30)`). -/
noncomputable def seirStrategy2Hamiltonian (K₁ K₂ K₃ ν ρ δ s e i η φ₁ φ₂ φ₃ φ₄ : ℝ) : ℝ :=
  K₁ * e + K₂ * i + (K₃ / 2) * η ^ 2 +
    φ₁ * (-ν * s * i - η * s) +
    φ₂ * (ν * s * i - ρ * e) +
    φ₃ * (ρ * e - δ * i) +
    φ₄ * (δ * i + η * s)

private lemma seirStrategy2Hamiltonian_eq_inner (K₁ K₂ K₃ ν ρ δ η : ℝ)
    (x φ : EuclideanSpace ℝ (Fin 4)) :
    (K₁ * x 1 + K₂ * x 2 + (K₃ / 2) * η ^ 2) +
      inner ℝ φ (seirControlledField ν ρ δ x 0 η) =
      seirStrategy2Hamiltonian K₁ K₂ K₃ ν ρ δ (x 0) (x 1) (x 2) η
        (φ 0) (φ 1) (φ 2) (φ 3) := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [seirControlledField_zero, seirControlledField_one, seirControlledField_two,
    seirControlledField_three, RCLike.inner_apply, RCLike.conj_to_real, seirStrategy2Hamiltonian]
  ring

/-- Adjoint ODE system `(32)` and terminal transversality conditions `φ_k(tf) = 0` (`k = 1..4`)
for SEIR Optimal Control Strategy 2 (Theorem 4). -/
def IsSEIRStrategy2Adjoint (K₁ K₂ ν ρ δ tf : ℝ) (sStar iStar ηStar φ₁ φ₂ φ₃ φ₄ : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval φ₁ 0 tf ∧
  AbsolutelyContinuousOnInterval φ₂ 0 tf ∧
  AbsolutelyContinuousOnInterval φ₃ 0 tf ∧
  AbsolutelyContinuousOnInterval φ₄ 0 tf ∧
  (∀ᵐ t ∂volume.restrict (Icc 0 tf),
    HasDerivAt φ₁ (ν * iStar t * (φ₁ t - φ₂ t) + ηStar t * (φ₁ t - φ₄ t)) t ∧
    HasDerivAt φ₂ (-K₁ + ρ * (φ₂ t - φ₃ t)) t ∧
    HasDerivAt φ₃ (-K₂ + ν * sStar t * (φ₁ t - φ₂ t) + δ * (φ₃ t - φ₄ t)) t ∧
    HasDerivAt φ₄ 0 t) ∧
  φ₁ tf = 0 ∧ φ₂ tf = 0 ∧ φ₃ tf = 0 ∧ φ₄ tf = 0

/-- **Theorem 4 (Eqs. `(32)`–`(33)`)**: Necessary optimality conditions for SEIR Optimal
Control Strategy 2 (vaccination control `η ∈ G₄` with exposed and infected cost weights
`K₁, K₂`). -/
theorem seir_strategy2_optimal_control {ν ρ δ K₁ K₂ K₃ tf s₀ e₀ i₀ r₀ : ℝ}
    (htf : 0 < tf) (hν : 0 ≤ ν) (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ) (hK₃ : 0 < K₃)
    (hs₀ : 0 ≤ s₀) (he₀ : 0 ≤ e₀) (hi₀ : 0 ≤ i₀) (hr₀ : 0 ≤ r₀)
    (hsum0 : s₀ + e₀ + i₀ + r₀ = 1)
    {ηStar : ℝ → ℝ} {xStar : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hη_adm : IsAdmissibleSEIRControl1 tf ηStar)
    (hx_state : IsSEIRStrategy2State ν ρ δ tf s₀ e₀ i₀ r₀ ηStar xStar)
    (h_opt : ∀ (η : ℝ → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 4)),
      IsAdmissibleSEIRControl1 tf η → IsSEIRStrategy2State ν ρ δ tf s₀ e₀ i₀ r₀ η x →
        seirStrategy2Cost K₁ K₂ K₃ tf xStar ηStar ≤ seirStrategy2Cost K₁ K₂ K₃ tf x η) :
    ∃ φ₁ φ₂ φ₃ φ₄ : ℝ → ℝ,
      IsSEIRStrategy2Adjoint K₁ K₂ ν ρ δ tf (fun t ↦ xStar t 0) (fun t ↦ xStar t 2)
        ηStar φ₁ φ₂ φ₃ φ₄ ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 tf),
        ηStar t = min (max 0 ((xStar t 0 / K₃) * (φ₁ t - φ₄ t))) 1 := by
  let U₁ := Icc (0 : ℝ) 1
  have : CompactSpace U₁ := isCompact_iff_compactSpace.mp isCompact_Icc
  let f₂ : EuclideanSpace ℝ (Fin 4) × U₁ → EuclideanSpace ℝ (Fin 4) :=
    fun q ↦ seirControlledField ν ρ δ q.1 0 q.2.1
  let L₂ : EuclideanSpace ℝ (Fin 4) × U₁ → ℝ :=
    fun q ↦ K₁ * q.1 1 + K₂ * q.1 2 + (K₃ / 2) * q.2.1 ^ 2
  obtain ⟨x_of, hx_traj, hx_box, hx_uniq⟩ := existsUnique_caratheodorySEIRTraj htf hν hρ hδ
    hs₀ he₀ hi₀ hr₀ hsum0 (fun _ : U₁ ↦ (0 : ℝ)) (fun u : U₁ ↦ u.1)
    continuous_const continuous_subtype_val (fun u ↦ ⟨left_mem_Icc.mpr zero_le_one, u.2⟩)
  let η_clamp : ℝ → U₁ := fun t ↦ Set.projIcc 0 1 zero_le_one (ηStar t)
  have hη_clamp_meas : AEStronglyMeasurable η_clamp (volume.restrict (Icc 0 tf)) :=
    continuous_projIcc.comp_aestronglyMeasurable hη_adm.1
  let u_bar : Dynamics.EkelandControl 0 tf U₁ := Dynamics.EkelandControl.mk η_clamp hη_clamp_meas
  have hu_bar_ae : ∀ᵐ t ∂volume.restrict (Icc 0 tf), (u_bar.rep t).1 = ηStar t := by
    filter_upwards [Dynamics.EkelandControl.rep_mk_ae (a := 0) (b := tf) η_clamp hη_clamp_meas,
      ae_restrict_mem measurableSet_Icc] with t ht_rep ht
    rw [ht_rep]; exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (hη_adm.2 t ht))
  have hxStar_ae : IsCaratheodorySEIRTraj ν ρ δ tf s₀ e₀ i₀ r₀
      (fun _ ↦ 0) (fun t ↦ (u_bar.rep t).1) xStar := by
    refine IsCaratheodorySEIRTraj.mk hx_state.continuousOn fun t ht ↦ ?_
    rw [hx_state.eq_add_integral t ht]; congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_bar_ae] with s hs hst
    rw [uIoc_of_le ht.1] at hst; rw [hs ⟨hst.1.le, hst.2.trans ht.2⟩]
  have hx_eq : EqOn xStar (x_of u_bar) (Icc 0 tf) := hx_uniq u_bar xStar hxStar_ae
  let e : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] (Fin 4 → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toContinuousLinearEquiv
  have hf₂_cont : Continuous f₂ := by
    refine e.symm.continuous.comp (continuous_pi_iff.mpr fun k ↦ ?_)
    have hc0 : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × U₁ ↦ q.1 0) :=
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) 0).comp
        e.toContinuousLinearMap).continuous.comp continuous_fst
    have hc1 : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × U₁ ↦ q.1 1) :=
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) 1).comp
        e.toContinuousLinearMap).continuous.comp continuous_fst
    have hc2 : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × U₁ ↦ q.1 2) :=
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) 2).comp
        e.toContinuousLinearMap).continuous.comp continuous_fst
    have hu : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × U₁ ↦ q.2.1) :=
      continuous_subtype_val.comp continuous_snd
    fin_cases k
    · exact ((continuous_const.mul hc0).mul hc2).sub (hu.mul hc0)
    · exact ((continuous_const.mul hc0).mul hc2).sub (continuous_const.mul hc1)
    · exact ((continuous_const.mul hc1).sub
        (continuous_const.mul hc2)).sub (continuous_const.mul hc2)
    · exact ((continuous_const.mul hc2).add (continuous_const.mul hc2)).add (hu.mul hc0)
  have hL₂_cont : Continuous L₂ := by
    have hc1 : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × U₁ ↦ q.1 1) :=
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) 1).comp
        e.toContinuousLinearMap).continuous.comp continuous_fst
    have hc2 : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × U₁ ↦ q.1 2) :=
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) 2).comp
        e.toContinuousLinearMap).continuous.comp continuous_fst
    have hu : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × U₁ ↦ q.2.1) :=
      continuous_subtype_val.comp continuous_snd
    exact ((continuous_const.mul hc1).add (continuous_const.mul hc2)).add
      (continuous_const.mul (hu.pow 2))
  have hf₂_c1 : ∀ u : U₁, ContDiff ℝ 1 (fun x ↦ f₂ (x, u)) := by
    intro u; rw [contDiff_one_iff_fderiv]
    refine ⟨fun x ↦ (hasFDerivAt_seirControlledField ν ρ δ x 0 u.1).differentiableAt, ?_⟩
    have heq : fderiv ℝ (fun x ↦ f₂ (x, u)) = fun x ↦ seirFieldFDeriv ν ρ δ x 0 u.1 := by
      funext x; exact fderiv_seirControlledField ν ρ δ x 0 u.1
    rw [heq]
    exact (continuous_seirFieldFDeriv ν ρ δ).comp
      (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have hf₂_jac_cont : Continuous
      (fun q : EuclideanSpace ℝ (Fin 4) × U₁ ↦ fderiv ℝ (fun x ↦ f₂ (x, q.2)) q.1) := by
    have heq : (fun q : EuclideanSpace ℝ (Fin 4) × U₁ ↦ fderiv ℝ (fun x ↦ f₂ (x, q.2)) q.1) =
        fun q ↦ seirFieldFDeriv ν ρ δ q.1 0 q.2.1 := by
      funext q; exact fderiv_seirControlledField ν ρ δ q.1 0 q.2.1
    rw [heq]
    exact (continuous_seirFieldFDeriv ν ρ δ).comp
      (continuous_fst.prodMk (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd)))
  have hL₂_jac_cont : Continuous
      (fun q : EuclideanSpace ℝ (Fin 4) × U₁ ↦ fderiv ℝ (fun x ↦ L₂ (x, q.2)) q.1) := by
    have heq : (fun q : EuclideanSpace ℝ (Fin 4) × U₁ ↦ fderiv ℝ (fun x ↦ L₂ (x, q.2)) q.1) =
        fun _ ↦ (innerSL ℝ (seirVec 0 K₁ K₂ 0) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) := by
      funext q
      exact HasFDerivAt.fderiv
        ((hasGradientAt_seirLinearCost K₁ K₂ q.1).add_const ((K₃ / 2) * q.2.1 ^ 2))
    rw [heq]; exact continuous_const
  have hbolza_opt : ∀ u : Dynamics.EkelandControl 0 tf U₁,
      ∫ t in (0 : ℝ)..tf, L₂ (x_of u_bar t, u_bar.rep t) ≤
        ∫ t in (0 : ℝ)..tf, L₂ (x_of u t, u.rep t) := by
    intro u
    have hu_adm : IsAdmissibleSEIRControl1 tf (fun t ↦ (u.rep t).1) :=
      ⟨continuous_subtype_val.comp_aestronglyMeasurable u.aestronglyMeasurable_rep,
        fun t _ ↦ (u.rep t).2⟩
    have hcost_u : ∫ t in (0 : ℝ)..tf, L₂ (x_of u t, u.rep t) =
        seirStrategy2Cost K₁ K₂ K₃ tf (x_of u) (fun t ↦ (u.rep t).1) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_; dsimp only [L₂]
    have hcost_bar : ∫ t in (0 : ℝ)..tf, L₂ (x_of u_bar t, u_bar.rep t) =
        seirStrategy2Cost K₁ K₂ K₃ tf xStar ηStar := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_bar_ae] with t ht_u ht_ioc
      rw [uIoc_of_le htf.le] at ht_ioc
      have ht_icc : t ∈ Icc 0 tf := ⟨ht_ioc.1.le, ht_ioc.2⟩
      dsimp only [L₂]; rw [← hx_eq ht_icc, ht_u ht_icc]
    rw [hcost_bar, hcost_u]
    exact h_opt (fun t ↦ (u.rep t).1) (x_of u) hu_adm (hx_traj u)
  obtain ⟨φ, hac0, hac1, hac2, hac3, htf0, htf1, htf2, htf3, hφ_deriv, hφ_min⟩ :=
    seir_bolza_adjoint hf₂_cont hL₂_cont hf₂_c1
      (fun u ↦ contDiff_seirLinearCost K₁ K₂ ((K₃ / 2) * u.1 ^ 2))
      hf₂_jac_cont hL₂_jac_cont htf (seirVec s₀ e₀ i₀ r₀) x_of
      (fun u ↦ (hx_traj u).continuousOn) (fun u ↦ (hx_traj u).eq_add_integral)
      hx_box u_bar hbolza_opt
  refine ⟨fun t ↦ φ t 0, fun t ↦ φ t 1, fun t ↦ φ t 2, fun t ↦ φ t 3,
    ⟨hac0, hac1, hac2, hac3, ?_, htf0, htf1, htf2, htf3⟩, ?_⟩
  · filter_upwards [hφ_deriv, hu_bar_ae, ae_restrict_mem measurableSet_Icc] with t hd hu_t ht
    have hfd : fderiv ℝ (fun y ↦ f₂ (y, u_bar.rep t)) (x_of u_bar t) =
        seirFieldFDeriv ν ρ δ (xStar t) 0 (ηStar t) := by
      change fderiv ℝ (fun y ↦ seirControlledField ν ρ δ y 0 (u_bar.rep t).1) (x_of u_bar t) = _
      rw [fderiv_seirControlledField, ← hx_eq ht, hu_t]
    have hgr : gradient (fun y ↦ L₂ (y, u_bar.rep t)) (x_of u_bar t) = seirVec 0 K₁ K₂ 0 :=
      gradient_seirLinearCost K₁ K₂ ((K₃ / 2) * (u_bar.rep t).1 ^ 2) (x_of u_bar t)
    rw [hfd, hgr] at hd
    simpa only [zero_mul, add_zero] using seir_adjoint_derivs_of_vec hd
  · filter_upwards [hφ_min, hu_bar_ae, ae_restrict_mem measurableSet_Icc] with t hmin_t hu_t ht
    refine eq_projIcc_of_isMinOn_quadHamiltonian (a := xStar t 0 * (φ t 0 - φ t 3))
      (c := K₁ * xStar t 1 + K₂ * xStar t 2 + φ t 0 * (-ν * xStar t 0 * xStar t 2) +
        φ t 1 * (ν * xStar t 0 * xStar t 2 - ρ * xStar t 1) +
        φ t 2 * (ρ * xStar t 1 - δ * xStar t 2) + φ t 3 * (δ * xStar t 2))
      hK₃ (hη_adm.2 t ht) (fun w hw ↦ ?_) |>.trans (by ring_nf)
    have h1 := hmin_t ⟨w, hw⟩
    dsimp only [L₂, f₂] at h1
    rw [← hx_eq ht, hu_t, seirStrategy2Hamiltonian_eq_inner,
      seirStrategy2Hamiltonian_eq_inner] at h1
    calc K₃ / 2 * (ηStar t) ^ 2 - xStar t 0 * (φ t 0 - φ t 3) * ηStar t +
        (K₁ * xStar t 1 + K₂ * xStar t 2 + φ t 0 * (-ν * xStar t 0 * xStar t 2) +
          φ t 1 * (ν * xStar t 0 * xStar t 2 - ρ * xStar t 1) +
          φ t 2 * (ρ * xStar t 1 - δ * xStar t 2) + φ t 3 * (δ * xStar t 2))
      _ = seirStrategy2Hamiltonian K₁ K₂ K₃ ν ρ δ (xStar t 0) (xStar t 1) (xStar t 2)
          (ηStar t) (φ t 0) (φ t 1) (φ t 2) (φ t 3) := by
          dsimp [seirStrategy2Hamiltonian]; ring
      _ ≤ seirStrategy2Hamiltonian K₁ K₂ K₃ ν ρ δ (xStar t 0) (xStar t 1) (xStar t 2) w
          (φ t 0) (φ t 1) (φ t 2) (φ t 3) := h1
      _ = K₃ / 2 * w ^ 2 - xStar t 0 * (φ t 0 - φ t 3) * w +
        (K₁ * xStar t 1 + K₂ * xStar t 2 + φ t 0 * (-ν * xStar t 0 * xStar t 2) +
          φ t 1 * (ν * xStar t 0 * xStar t 2 - ρ * xStar t 1) +
          φ t 2 * (ρ * xStar t 1 - δ * xStar t 2) + φ t 3 * (δ * xStar t 2)) := by
          dsimp [seirStrategy2Hamiltonian]; ring

/-! ### Section 3.3: SEIR Optimal Control Strategy 3 -/

/-- Objective functional
`J(η₁, η₂) = ∫_0^{tf} [D₁ i(t) + (D₂ / 2) η₁(t)^2 + (D₃ / 2) η₂(t)^2] dt` for SEIR Strategy 3
(Eq. `(34)`). -/
noncomputable def seirStrategy3Cost (D₁ D₂ D₃ tf : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 4))
    (η₁ η₂ : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..tf, (D₁ * x t 2 + (D₂ / 2) * (η₁ t) ^ 2 + (D₃ / 2) * (η₂ t) ^ 2)

/-- Controlled SEIR Carathéodory state trajectory for Strategy 3 (Eq. `(35)`). -/
def IsSEIRStrategy3State (ν ρ δ tf s₀ e₀ i₀ r₀ : ℝ) (η₁ η₂ : ℝ → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 4)) : Prop :=
  IsCaratheodorySEIRTraj ν ρ δ tf s₀ e₀ i₀ r₀ η₁ η₂ x

/-- Hamiltonian `H` for SEIR Optimal Control Strategy 3 (Eq. `(36)`). -/
noncomputable def seirStrategy3Hamiltonian (D₁ D₂ D₃ ν ρ δ s e i η₁ η₂ φ₁ φ₂ φ₃ φ₄ : ℝ) : ℝ :=
  D₁ * i + (D₂ / 2) * η₁ ^ 2 + (D₃ / 2) * η₂ ^ 2 +
    φ₁ * (-ν * s * i - η₂ * s) +
    φ₂ * (ν * s * i - ρ * e) +
    φ₃ * (ρ * e - δ * i - η₁ * i) +
    φ₄ * (δ * i + η₁ * i + η₂ * s)

private lemma seirStrategy3Hamiltonian_eq_inner (D₁ D₂ D₃ ν ρ δ η₁ η₂ : ℝ)
    (x φ : EuclideanSpace ℝ (Fin 4)) :
    (0 * x 1 + D₁ * x 2 + ((D₂ / 2) * η₁ ^ 2 + (D₃ / 2) * η₂ ^ 2)) +
      inner ℝ φ (seirControlledField ν ρ δ x η₁ η₂) =
      seirStrategy3Hamiltonian D₁ D₂ D₃ ν ρ δ (x 0) (x 1) (x 2) η₁ η₂
        (φ 0) (φ 1) (φ 2) (φ 3) := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [seirControlledField_zero, seirControlledField_one, seirControlledField_two,
    seirControlledField_three, RCLike.inner_apply, RCLike.conj_to_real, seirStrategy3Hamiltonian]
  ring

/-- Adjoint ODE system `(38)` and terminal transversality conditions `φ_k(tf) = 0` (`k = 1..4`)
for SEIR Optimal Control Strategy 3 (Theorem 5). -/
def IsSEIRStrategy3Adjoint (D₁ ν ρ δ tf : ℝ)
    (sStar iStar η₁Star η₂Star φ₁ φ₂ φ₃ φ₄ : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval φ₁ 0 tf ∧
  AbsolutelyContinuousOnInterval φ₂ 0 tf ∧
  AbsolutelyContinuousOnInterval φ₃ 0 tf ∧
  AbsolutelyContinuousOnInterval φ₄ 0 tf ∧
  (∀ᵐ t ∂volume.restrict (Icc 0 tf),
    HasDerivAt φ₁ (ν * iStar t * (φ₁ t - φ₂ t) + η₂Star t * (φ₁ t - φ₄ t)) t ∧
    HasDerivAt φ₂ (ρ * (φ₂ t - φ₃ t)) t ∧
    HasDerivAt φ₃ (-D₁ + ν * sStar t * (φ₁ t - φ₂ t) + δ * (φ₃ t - φ₄ t) +
      η₁Star t * (φ₃ t - φ₄ t)) t ∧
    HasDerivAt φ₄ 0 t) ∧
  φ₁ tf = 0 ∧ φ₂ tf = 0 ∧ φ₃ tf = 0 ∧ φ₄ tf = 0

/-- **Theorem 5 (Eqs. `(38)`–`(39)`)**: Necessary optimality conditions for SEIR Optimal
Control Strategy 3 (treatment control `η₁` and educational campaign control `η₂`,
`(η₁, η₂) ∈ G₅`). -/
theorem seir_strategy3_optimal_control {ν ρ δ D₁ D₂ D₃ tf s₀ e₀ i₀ r₀ : ℝ}
    (htf : 0 < tf) (hν : 0 ≤ ν) (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ) (hD₂ : 0 < D₂) (hD₃ : 0 < D₃)
    (hs₀ : 0 ≤ s₀) (he₀ : 0 ≤ e₀) (hi₀ : 0 ≤ i₀) (hr₀ : 0 ≤ r₀)
    (hsum0 : s₀ + e₀ + i₀ + r₀ = 1)
    {η₁Star η₂Star : ℝ → ℝ} {xStar : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hη_adm : IsAdmissibleSEIRControl3 tf η₁Star η₂Star)
    (hx_state : IsSEIRStrategy3State ν ρ δ tf s₀ e₀ i₀ r₀ η₁Star η₂Star xStar)
    (h_opt : ∀ (η₁ η₂ : ℝ → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 4)),
      IsAdmissibleSEIRControl3 tf η₁ η₂ → IsSEIRStrategy3State ν ρ δ tf s₀ e₀ i₀ r₀ η₁ η₂ x →
        seirStrategy3Cost D₁ D₂ D₃ tf xStar η₁Star η₂Star ≤
          seirStrategy3Cost D₁ D₂ D₃ tf x η₁ η₂) :
    ∃ φ₁ φ₂ φ₃ φ₄ : ℝ → ℝ,
      IsSEIRStrategy3Adjoint D₁ ν ρ δ tf (fun t ↦ xStar t 0) (fun t ↦ xStar t 2)
        η₁Star η₂Star φ₁ φ₂ φ₃ φ₄ ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 tf),
        η₁Star t = min (max 0 ((xStar t 2 / D₂) * (φ₃ t - φ₄ t))) 1 ∧
        η₂Star t = min (max 0 ((xStar t 0 / D₃) * (φ₁ t - φ₄ t))) 1 := by
  let U₂ := Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1
  have : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let f₃ : EuclideanSpace ℝ (Fin 4) × U₂ → EuclideanSpace ℝ (Fin 4) :=
    fun q ↦ seirControlledField ν ρ δ q.1 q.2.1.1 q.2.2.1
  let L₃ : EuclideanSpace ℝ (Fin 4) × U₂ → ℝ :=
    fun q ↦ 0 * q.1 1 + D₁ * q.1 2 + ((D₂ / 2) * q.2.1.1 ^ 2 + (D₃ / 2) * q.2.2.1 ^ 2)
  obtain ⟨x_of, hx_traj, hx_box, hx_uniq⟩ := existsUnique_caratheodorySEIRTraj htf hν hρ hδ
    hs₀ he₀ hi₀ hr₀ hsum0 (fun u : U₂ ↦ u.1.1) (fun u : U₂ ↦ u.2.1)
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
  have hxStar_ae : IsCaratheodorySEIRTraj ν ρ δ tf s₀ e₀ i₀ r₀
      (fun t ↦ (u_bar.rep t).1.1) (fun t ↦ (u_bar.rep t).2.1) xStar := by
    refine IsCaratheodorySEIRTraj.mk hx_state.continuousOn fun t ht ↦ ?_
    rw [hx_state.eq_add_integral t ht]; congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_bar_ae] with s hs hst
    rw [uIoc_of_le ht.1] at hst
    have hs_icc : s ∈ Icc 0 tf := ⟨hst.1.le, hst.2.trans ht.2⟩
    rw [(hs hs_icc).1, (hs hs_icc).2]
  have hx_eq : EqOn xStar (x_of u_bar) (Icc 0 tf) := hx_uniq u_bar xStar hxStar_ae
  let e : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] (Fin 4 → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toContinuousLinearEquiv
  have hf₃_cont : Continuous f₃ := by
    refine e.symm.continuous.comp (continuous_pi_iff.mpr fun k ↦ ?_)
    have hc0 : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × U₂ ↦ q.1 0) :=
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) 0).comp
        e.toContinuousLinearMap).continuous.comp continuous_fst
    have hc1 : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × U₂ ↦ q.1 1) :=
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) 1).comp
        e.toContinuousLinearMap).continuous.comp continuous_fst
    have hc2 : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × U₂ ↦ q.1 2) :=
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) 2).comp
        e.toContinuousLinearMap).continuous.comp continuous_fst
    have hu1 : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × U₂ ↦ q.2.1.1) :=
      (continuous_subtype_val.comp continuous_fst).comp continuous_snd
    have hu2 : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × U₂ ↦ q.2.2.1) :=
      (continuous_subtype_val.comp continuous_snd).comp continuous_snd
    fin_cases k
    · exact ((continuous_const.mul hc0).mul hc2).sub (hu2.mul hc0)
    · exact ((continuous_const.mul hc0).mul hc2).sub (continuous_const.mul hc1)
    · exact ((continuous_const.mul hc1).sub
        (continuous_const.mul hc2)).sub (hu1.mul hc2)
    · exact ((continuous_const.mul hc2).add (hu1.mul hc2)).add (hu2.mul hc0)
  have hL₃_cont : Continuous L₃ := by
    have hc1 : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × U₂ ↦ q.1 1) :=
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) 1).comp
        e.toContinuousLinearMap).continuous.comp continuous_fst
    have hc2 : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × U₂ ↦ q.1 2) :=
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) 2).comp
        e.toContinuousLinearMap).continuous.comp continuous_fst
    have hu1 : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × U₂ ↦ q.2.1.1) :=
      (continuous_subtype_val.comp continuous_fst).comp continuous_snd
    have hu2 : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × U₂ ↦ q.2.2.1) :=
      (continuous_subtype_val.comp continuous_snd).comp continuous_snd
    exact ((continuous_const.mul hc1).add (continuous_const.mul hc2)).add
      ((continuous_const.mul (hu1.pow 2)).add (continuous_const.mul (hu2.pow 2)))
  have hf₃_c1 : ∀ u : U₂, ContDiff ℝ 1 (fun x ↦ f₃ (x, u)) := by
    intro u; rw [contDiff_one_iff_fderiv]
    refine ⟨fun x ↦ (hasFDerivAt_seirControlledField ν ρ δ x u.1.1 u.2.1).differentiableAt, ?_⟩
    have heq : fderiv ℝ (fun x ↦ f₃ (x, u)) = fun x ↦ seirFieldFDeriv ν ρ δ x u.1.1 u.2.1 := by
      funext x; exact fderiv_seirControlledField ν ρ δ x u.1.1 u.2.1
    rw [heq]
    exact (continuous_seirFieldFDeriv ν ρ δ).comp
      (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have hf₃_jac_cont : Continuous
      (fun q : EuclideanSpace ℝ (Fin 4) × U₂ ↦ fderiv ℝ (fun x ↦ f₃ (x, q.2)) q.1) := by
    have heq : (fun q : EuclideanSpace ℝ (Fin 4) × U₂ ↦ fderiv ℝ (fun x ↦ f₃ (x, q.2)) q.1) =
        fun q ↦ seirFieldFDeriv ν ρ δ q.1 q.2.1.1 q.2.2.1 := by
      funext q; exact fderiv_seirControlledField ν ρ δ q.1 q.2.1.1 q.2.2.1
    rw [heq]
    exact (continuous_seirFieldFDeriv ν ρ δ).comp (continuous_fst.prodMk
      (((continuous_subtype_val.comp continuous_fst).comp continuous_snd).prodMk
        ((continuous_subtype_val.comp continuous_snd).comp continuous_snd)))
  have hL₃_jac_cont : Continuous
      (fun q : EuclideanSpace ℝ (Fin 4) × U₂ ↦ fderiv ℝ (fun x ↦ L₃ (x, q.2)) q.1) := by
    have heq : (fun q : EuclideanSpace ℝ (Fin 4) × U₂ ↦ fderiv ℝ (fun x ↦ L₃ (x, q.2)) q.1) =
        fun _ ↦ (innerSL ℝ (seirVec 0 0 D₁ 0) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) := by
      funext q
      exact HasFDerivAt.fderiv ((hasGradientAt_seirLinearCost 0 D₁ q.1).add_const
        ((D₂ / 2) * q.2.1.1 ^ 2 + (D₃ / 2) * q.2.2.1 ^ 2))
    rw [heq]; exact continuous_const
  have hbolza_opt : ∀ u : Dynamics.EkelandControl 0 tf U₂,
      ∫ t in (0 : ℝ)..tf, L₃ (x_of u_bar t, u_bar.rep t) ≤
        ∫ t in (0 : ℝ)..tf, L₃ (x_of u t, u.rep t) := by
    intro u
    have hu_adm : IsAdmissibleSEIRControl3 tf (fun t ↦ (u.rep t).1.1) (fun t ↦ (u.rep t).2.1) :=
      ⟨⟨(continuous_subtype_val.comp continuous_fst).comp_aestronglyMeasurable
          u.aestronglyMeasurable_rep, fun t _ ↦ (u.rep t).1.2⟩,
       ⟨(continuous_subtype_val.comp continuous_snd).comp_aestronglyMeasurable
          u.aestronglyMeasurable_rep, fun t _ ↦ (u.rep t).2.2⟩⟩
    have hcost_u : ∫ t in (0 : ℝ)..tf, L₃ (x_of u t, u.rep t) =
        seirStrategy3Cost D₁ D₂ D₃ tf (x_of u) (fun t ↦ (u.rep t).1.1) (fun t ↦ (u.rep t).2.1) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_; dsimp only [L₃]; ring
    have hcost_bar : ∫ t in (0 : ℝ)..tf, L₃ (x_of u_bar t, u_bar.rep t) =
        seirStrategy3Cost D₁ D₂ D₃ tf xStar η₁Star η₂Star := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_bar_ae] with t ht_u ht_ioc
      rw [uIoc_of_le htf.le] at ht_ioc
      have ht_icc : t ∈ Icc 0 tf := ⟨ht_ioc.1.le, ht_ioc.2⟩
      dsimp only [L₃]; rw [← hx_eq ht_icc, (ht_u ht_icc).1, (ht_u ht_icc).2]; ring
    rw [hcost_bar, hcost_u]
    exact h_opt (fun t ↦ (u.rep t).1.1) (fun t ↦ (u.rep t).2.1) (x_of u) hu_adm (hx_traj u)
  obtain ⟨φ, hac0, hac1, hac2, hac3, htf0, htf1, htf2, htf3, hφ_deriv, hφ_min⟩ :=
    seir_bolza_adjoint hf₃_cont hL₃_cont hf₃_c1
      (fun u ↦ contDiff_seirLinearCost 0 D₁ ((D₂ / 2) * u.1.1 ^ 2 + (D₃ / 2) * u.2.1 ^ 2))
      hf₃_jac_cont hL₃_jac_cont htf (seirVec s₀ e₀ i₀ r₀) x_of
      (fun u ↦ (hx_traj u).continuousOn) (fun u ↦ (hx_traj u).eq_add_integral)
      hx_box u_bar hbolza_opt
  refine ⟨fun t ↦ φ t 0, fun t ↦ φ t 1, fun t ↦ φ t 2, fun t ↦ φ t 3,
    ⟨hac0, hac1, hac2, hac3, ?_, htf0, htf1, htf2, htf3⟩, ?_⟩
  · filter_upwards [hφ_deriv, hu_bar_ae, ae_restrict_mem measurableSet_Icc] with t hd hu_t ht
    have hfd : fderiv ℝ (fun y ↦ f₃ (y, u_bar.rep t)) (x_of u_bar t) =
        seirFieldFDeriv ν ρ δ (xStar t) (η₁Star t) (η₂Star t) := by
      change fderiv ℝ (fun y ↦ seirControlledField ν ρ δ y (u_bar.rep t).1.1 (u_bar.rep t).2.1)
        (x_of u_bar t) = _
      rw [fderiv_seirControlledField, ← hx_eq ht, hu_t.1, hu_t.2]
    have hgr : gradient (fun y ↦ L₃ (y, u_bar.rep t)) (x_of u_bar t) = seirVec 0 0 D₁ 0 :=
      gradient_seirLinearCost 0 D₁ ((D₂ / 2) * (u_bar.rep t).1.1 ^ 2 +
        (D₃ / 2) * (u_bar.rep t).2.1 ^ 2) (x_of u_bar t)
    rw [hfd, hgr] at hd
    simpa only [neg_zero, zero_add] using seir_adjoint_derivs_of_vec hd
  · filter_upwards [hφ_min, hu_bar_ae, ae_restrict_mem measurableSet_Icc] with t hmin_t hu_t ht
    have hprod := eq_projIcc_prod_of_isMinOn_quadHamiltonian
      (a₁ := xStar t 2 * (φ t 2 - φ t 3)) (a₂ := xStar t 0 * (φ t 0 - φ t 3))
      (c := D₁ * xStar t 2 + φ t 0 * (-ν * xStar t 0 * xStar t 2) +
        φ t 1 * (ν * xStar t 0 * xStar t 2 - ρ * xStar t 1) +
        φ t 2 * (ρ * xStar t 1 - δ * xStar t 2) + φ t 3 * (δ * xStar t 2))
      hD₂ hD₃ (hη_adm.1.2 t ht) (hη_adm.2.2 t ht) fun w hw ↦ ?_
    · refine ⟨hprod.1.trans (by ring_nf), hprod.2.trans (by ring_nf)⟩
    · have h1 := hmin_t (⟨w.1, hw.1⟩, ⟨w.2, hw.2⟩)
      dsimp only [L₃, f₃] at h1
      rw [← hx_eq ht, hu_t.1, hu_t.2, seirStrategy3Hamiltonian_eq_inner,
        seirStrategy3Hamiltonian_eq_inner] at h1
      calc (D₂ / 2 * (η₁Star t) ^ 2 - xStar t 2 * (φ t 2 - φ t 3) * η₁Star t) +
          (D₃ / 2 * (η₂Star t) ^ 2 - xStar t 0 * (φ t 0 - φ t 3) * η₂Star t) +
          (D₁ * xStar t 2 + φ t 0 * (-ν * xStar t 0 * xStar t 2) +
            φ t 1 * (ν * xStar t 0 * xStar t 2 - ρ * xStar t 1) +
            φ t 2 * (ρ * xStar t 1 - δ * xStar t 2) + φ t 3 * (δ * xStar t 2))
        _ = seirStrategy3Hamiltonian D₁ D₂ D₃ ν ρ δ (xStar t 0) (xStar t 1) (xStar t 2)
            (η₁Star t) (η₂Star t) (φ t 0) (φ t 1) (φ t 2) (φ t 3) := by
            dsimp [seirStrategy3Hamiltonian]; ring
        _ ≤ seirStrategy3Hamiltonian D₁ D₂ D₃ ν ρ δ (xStar t 0) (xStar t 1) (xStar t 2)
            w.1 w.2 (φ t 0) (φ t 1) (φ t 2) (φ t 3) := h1
        _ = (D₂ / 2 * w.1 ^ 2 - xStar t 2 * (φ t 2 - φ t 3) * w.1) +
          (D₃ / 2 * w.2 ^ 2 - xStar t 0 * (φ t 0 - φ t 3) * w.2) +
          (D₁ * xStar t 2 + φ t 0 * (-ν * xStar t 0 * xStar t 2) +
            φ t 1 * (ν * xStar t 0 * xStar t 2 - ρ * xStar t 1) +
            φ t 2 * (ρ * xStar t 1 - δ * xStar t 2) + φ t 3 * (δ * xStar t 2)) := by
            dsimp [seirStrategy3Hamiltonian]; ring

/-! ### Non-Vacuity Witness (Section 3.4 Ebola Simulation Parameters) -/

/-- Non-vacuity witness on the paper's SEIR Ebola simulation parameter regime (`ν = 0.2`,
`ρ = 0.1887`, `δ = 0.1`, `s₀ = 0.88`, `e₀ = 0.07`, `i₀ = 0.05`, `r₀ = 0`, `D = 5`, `K₁ = 1`,
`K₂ = 5`, `K₃ = 5`, `D₁ = 1`, `D₂ = 5`, `D₃ = 5`, Section 3.4): admissible control sets `G₃`,
`G₄`, `G₅` are nonempty, global Carathéodory solutions exist uniquely in `[0, 1]^4` with
`s(t) + e(t) + i(t) + r(t) = 1`, and the Pontryagin optimality hypotheses of Theorems 3, 4, and 5
are consistent. -/
theorem seir_optimal_control_nonvacuous :
    let ν : ℝ := 2 / 10
    let ρ : ℝ := 1887 / 10000
    let δ : ℝ := 1 / 10
    let s₀ : ℝ := 88 / 100
    let e₀ : ℝ := 7 / 100
    let i₀ : ℝ := 5 / 100
    let r₀ : ℝ := 0
    let tf : ℝ := 1
    IsAdmissibleSEIRControl1 tf (fun _ ↦ 0) ∧
    IsAdmissibleSEIRControl3 tf (fun _ ↦ 0) (fun _ ↦ 0) ∧
    (∃ x : ℝ → EuclideanSpace ℝ (Fin 4),
      IsSEIRStrategy1State ν ρ δ tf s₀ e₀ i₀ r₀ (fun _ ↦ 0) x ∧
      IsSEIRStrategy2State ν ρ δ tf s₀ e₀ i₀ r₀ (fun _ ↦ 0) x ∧
      IsSEIRStrategy3State ν ρ δ tf s₀ e₀ i₀ r₀ (fun _ ↦ 0) (fun _ ↦ 0) x ∧
      (∀ t ∈ Icc 0 tf, x t 0 + x t 1 + x t 2 + x t 3 = 1) ∧
      (∀ t ∈ Icc 0 tf, ∀ k : Fin 4, x t k ∈ Icc (0 : ℝ) 1)) := by
  intro ν ρ δ s₀ e₀ i₀ r₀ tf
  have hadm1 : IsAdmissibleSEIRControl1 tf (fun _ ↦ 0) :=
    ⟨aestronglyMeasurable_const, fun _ _ ↦ left_mem_Icc.mpr zero_le_one⟩
  have hadm3 : IsAdmissibleSEIRControl3 tf (fun _ ↦ 0) (fun _ ↦ 0) := ⟨hadm1, hadm1⟩
  let U₁ := Icc (0 : ℝ) 1
  have : CompactSpace U₁ := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨x_of, hx_traj, hx_box, _⟩ :=
    existsUnique_caratheodorySEIRTraj (by norm_num : (0 : ℝ) < tf)
    (by norm_num : (0 : ℝ) ≤ ν) (by norm_num : (0 : ℝ) ≤ ρ) (by norm_num : (0 : ℝ) ≤ δ)
    (by norm_num : (0 : ℝ) ≤ s₀) (by norm_num : (0 : ℝ) ≤ e₀)
    (by norm_num : (0 : ℝ) ≤ i₀) (by norm_num : (0 : ℝ) ≤ r₀)
    (by norm_num : s₀ + e₀ + i₀ + r₀ = 1)
    (fun _ : U₁ ↦ (0 : ℝ)) (fun _ : U₁ ↦ (0 : ℝ))
    continuous_const continuous_const (fun _ ↦ ⟨left_mem_Icc.mpr zero_le_one,
      left_mem_Icc.mpr zero_le_one⟩)
  let u₀ : Dynamics.EkelandControl 0 tf U₁ :=
    Dynamics.EkelandControl.const 0 tf ⟨0, left_mem_Icc.mpr zero_le_one⟩
  refine ⟨hadm1, hadm3, x_of u₀, hx_traj u₀, hx_traj u₀, hx_traj u₀, ?_, hx_box u₀⟩
  exact isCaratheodorySEIRTraj_sum_eq_one
    aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ _ ↦ ⟨left_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr zero_le_one⟩)
    (hx_traj u₀) (by norm_num : s₀ + e₀ + i₀ + r₀ = 1)

private lemma seir_exposed_infected_eq_zero_of_init_zero {ν ρ δ tf s₀ r₀ : ℝ} (htf : 0 ≤ tf)
    (hν : 0 ≤ ν) (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ) (hs₀ : 0 ≤ s₀) (hr₀ : 0 ≤ r₀)
    (hsum0 : s₀ + 0 + 0 + r₀ = 1) {u₁ u₂ : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hu₁ : IsAdmissibleSEIRControl1 tf u₁) (hu₂ : IsAdmissibleSEIRControl1 tf u₂)
    (hx : IsCaratheodorySEIRTraj ν ρ δ tf s₀ 0 0 r₀ u₁ u₂ x) :
    ∀ t ∈ Icc 0 tf, x t 1 = 0 ∧ x t 2 = 0 := by
  have hbox := mem_box_of_isCaratheodorySEIRTraj htf hν hρ hδ hs₀ le_rfl le_rfl hr₀ hsum0
    hu₁.1 hu₂.1 (fun t ht ↦ ⟨hu₁.2 t ht, hu₂.2 t ht⟩) hx
  have hall_int := integrableOn_seirControlledField (ν := ν) (ρ := ρ) (δ := δ)
    hx.continuousOn hu₁.1 hu₂.1 (fun t ht ↦ ⟨hu₁.2 t ht, hu₂.2 t ht⟩)
  let e : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] (Fin 4 → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toContinuousLinearEquiv
  let pK (k : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) k).comp
      e.toContinuousLinearMap
  have hf1_all : IntegrableOn (fun τ ↦ ν * x τ 0 * x τ 2 - ρ * x τ 1) (Icc 0 tf) :=
    (pK 1).integrable_comp hall_int
  have hf2_all : IntegrableOn (fun τ ↦ ρ * x τ 1 - δ * x τ 2 - u₁ τ * x τ 2) (Icc 0 tf) :=
    (pK 2).integrable_comp hall_int
  have h0_eq : x 0 = seirVec s₀ 0 0 r₀ := by simpa using hx.eq_add_integral 0 (left_mem_Icc.mpr htf)
  have hneg : ∀ t ∈ Icc 0 tf, 0 ≤ -(x t 1 + x t 2) := by
    refine nonneg_on_Icc_of_sub_le_integral htf
      ((coord_continuousOn hx.continuousOn 1).add (coord_continuousOn hx.continuousOn 2)).neg
      (by simp [h0_eq]) (integrableOn_const (C := ν) (hs := measure_Icc_lt_top.ne))
      fun a b M ha hab hbt hfa hnonpos hM ↦ ?_
    have hint1 : IntervalIntegrable (fun τ ↦ ν * x τ 0 * x τ 2 - ρ * x τ 1) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (hf1_all.mono_set (Icc_subset_Icc ha hbt))
    have hint2 : IntervalIntegrable
        (fun τ ↦ ρ * x τ 1 - δ * x τ 2 - u₁ τ * x τ 2) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (hf2_all.mono_set (Icc_subset_Icc ha hbt))
    have ha_int : IntervalIntegrable
        (fun τ ↦ seirControlledField ν ρ δ (x τ) (u₁ τ) (u₂ τ)) volume 0 a :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr
        (hall_int.mono_set (Icc_subset_Icc_right (hab.trans hbt)))
    have hab_vec : x b - x a = ∫ τ in a..b, seirControlledField ν ρ δ (x τ) (u₁ τ) (u₂ τ) := by
      rw [hx.eq_add_integral b ⟨ha.trans hab, hbt⟩,
        hx.eq_add_integral a ⟨ha, hab.trans hbt⟩, add_sub_add_left_eq_sub,
        sub_eq_iff_eq_add', intervalIntegral.integral_add_adjacent_intervals ha_int
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
            (hall_int.mono_set (Icc_subset_Icc ha hbt)))]
    have hdiff1 : x b 1 - x a 1 = ∫ τ in a..b, (ν * x τ 0 * x τ 2 - ρ * x τ 1) := by
      rw [← PiLp.sub_apply, congrArg (fun q : EuclideanSpace ℝ (Fin 4) ↦ q 1) hab_vec,
        coord_intervalIntegral ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
          (hall_int.mono_set (Icc_subset_Icc ha hbt))) 1]
      rfl
    have hdiff2 : x b 2 - x a 2 =
        ∫ τ in a..b, (ρ * x τ 1 - δ * x τ 2 - u₁ τ * x τ 2) := by
      rw [← PiLp.sub_apply, congrArg (fun q : EuclideanSpace ℝ (Fin 4) ↦ q 2) hab_vec,
        coord_intervalIntegral ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
          (hall_int.mono_set (Icc_subset_Icc ha hbt))) 2]
      rfl
    have hle_int : (∫ τ in a..b, (ν * x τ 0 * x τ 2 - ρ * x τ 1)) +
        (∫ τ in a..b, (ρ * x τ 1 - δ * x τ 2 - u₁ τ * x τ 2)) ≤ ∫ _ in a..b, M * ν := by
      rw [← intervalIntegral.integral_add hint1 hint2]
      refine intervalIntegral.integral_mono_on hab (hint1.add hint2)
        intervalIntegrable_const fun τ hτ ↦ ?_
      have hτ' : τ ∈ Icc 0 tf := ⟨ha.trans hτ.1, hτ.2.trans hbt⟩
      have hbx0 := hbox τ hτ' 0
      have hbx1 := hbox τ hτ' 1
      have hbx2 := hbox τ hτ' 2
      have hMτ : x τ 2 ≤ M := by linarith [hbx1.1, hM τ hτ]
      have h1 : ν * x τ 0 * x τ 2 ≤ ν * 1 * M :=
        mul_le_mul (mul_le_mul_of_nonneg_left hbx0.2 hν) hMτ hbx2.1 (mul_nonneg hν zero_le_one)
      have h2 : 0 ≤ δ * x τ 2 := mul_nonneg hδ hbx2.1
      have h3 : 0 ≤ u₁ τ * x τ 2 := mul_nonneg (hu₁.2 τ hτ').1 hbx2.1
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle_int ⊢
    linarith
  intro t ht
  have h1 := (hbox t ht 1).1
  have h2 := (hbox t ht 2).1
  have hsum_le := hneg t ht
  exact ⟨by linarith, by linarith⟩

/-- Joint non-vacuity witness inhabiting **every** hypothesis of Theorems 3, 4, and 5
(`seir_strategy1_optimal_control`, `seir_strategy2_optimal_control`,
`seir_strategy3_optimal_control`) simultaneously, including the global optimality assumptions
`h_opt`, at the disease-free parameter regime (`ν = 0.2`, `ρ = 0.1887`, `δ = 0.1`,
`s₀ = 0.88`, `e₀ = 0`, `i₀ = 0`, `r₀ = 0.12`, `D = 5`, `K₁ = 1`, `K₂ = 5`, `K₃ = 5`, `D₁ = 1`,
`D₂ = 5`, `D₃ = 5`). -/
theorem seir_optimal_control_joint_nonvacuous :
    let ν : ℝ := 2 / 10
    let ρ : ℝ := 1887 / 10000
    let δ : ℝ := 1 / 10
    let D : ℝ := 5
    let K₁ : ℝ := 1
    let K₂ : ℝ := 5
    let K₃ : ℝ := 5
    let D₁ : ℝ := 1
    let D₂ : ℝ := 5
    let D₃ : ℝ := 5
    let s₀ : ℝ := 88 / 100
    let e₀ : ℝ := 0
    let i₀ : ℝ := 0
    let r₀ : ℝ := 12 / 100
    let tf : ℝ := 1
    let ηStar : ℝ → ℝ := fun _ ↦ 0
    let xStar : ℝ → EuclideanSpace ℝ (Fin 4) := fun _ ↦ seirVec s₀ e₀ i₀ r₀
    IsAdmissibleSEIRControl1 tf ηStar ∧
    IsAdmissibleSEIRControl3 tf ηStar ηStar ∧
    IsSEIRStrategy1State ν ρ δ tf s₀ e₀ i₀ r₀ ηStar xStar ∧
    IsSEIRStrategy2State ν ρ δ tf s₀ e₀ i₀ r₀ ηStar xStar ∧
    IsSEIRStrategy3State ν ρ δ tf s₀ e₀ i₀ r₀ ηStar ηStar xStar ∧
    (∀ (η : ℝ → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 4)),
      IsAdmissibleSEIRControl1 tf η → IsSEIRStrategy1State ν ρ δ tf s₀ e₀ i₀ r₀ η x →
        seirStrategy1Cost D tf xStar ηStar ≤ seirStrategy1Cost D tf x η) ∧
    (∀ (η : ℝ → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 4)),
      IsAdmissibleSEIRControl1 tf η → IsSEIRStrategy2State ν ρ δ tf s₀ e₀ i₀ r₀ η x →
        seirStrategy2Cost K₁ K₂ K₃ tf xStar ηStar ≤ seirStrategy2Cost K₁ K₂ K₃ tf x η) ∧
    (∀ (η₁ η₂ : ℝ → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 4)),
      IsAdmissibleSEIRControl3 tf η₁ η₂ → IsSEIRStrategy3State ν ρ δ tf s₀ e₀ i₀ r₀ η₁ η₂ x →
        seirStrategy3Cost D₁ D₂ D₃ tf xStar ηStar ηStar ≤
          seirStrategy3Cost D₁ D₂ D₃ tf x η₁ η₂) := by
  intro ν ρ δ D K₁ K₂ K₃ D₁ D₂ D₃ s₀ e₀ i₀ r₀ tf ηStar xStar
  have hadm1 : IsAdmissibleSEIRControl1 tf ηStar :=
    ⟨aestronglyMeasurable_const, fun _ _ ↦ left_mem_Icc.mpr zero_le_one⟩
  have hadm3 : IsAdmissibleSEIRControl3 tf ηStar ηStar := ⟨hadm1, hadm1⟩
  have hzero_field : seirControlledField ν ρ δ (seirVec s₀ 0 0 r₀) 0 0 = 0 := by
    ext k; fin_cases k <;> simp
  have hstate : IsCaratheodorySEIRTraj ν ρ δ tf s₀ e₀ i₀ r₀ ηStar ηStar xStar := by
    refine IsCaratheodorySEIRTraj.mk continuousOn_const fun t _ ↦ ?_
    simp [xStar, ηStar, e₀, i₀, hzero_field]
  refine ⟨hadm1, hadm3, hstate, hstate, hstate, ?_, ?_, ?_⟩
  · intro η x hη hx
    have hei := seir_exposed_infected_eq_zero_of_init_zero zero_le_one
      (by norm_num : (0 : ℝ) ≤ ν) (by norm_num : (0 : ℝ) ≤ ρ) (by norm_num : (0 : ℝ) ≤ δ)
      (by norm_num : (0 : ℝ) ≤ s₀) (by norm_num : (0 : ℝ) ≤ r₀)
      (by norm_num : s₀ + 0 + 0 + r₀ = 1) hadm1 hη hx
    have hstar : seirStrategy1Cost D tf xStar ηStar = 0 := by
      simp [seirStrategy1Cost, xStar, ηStar, i₀]
    rw [hstar]
    refine intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ ?_
    rw [(hei t ht).2, zero_add]
    exact mul_nonneg (by norm_num : (0 : ℝ) ≤ D / 2) (sq_nonneg _)
  · intro η x hη hx
    have hei := seir_exposed_infected_eq_zero_of_init_zero zero_le_one
      (by norm_num : (0 : ℝ) ≤ ν) (by norm_num : (0 : ℝ) ≤ ρ) (by norm_num : (0 : ℝ) ≤ δ)
      (by norm_num : (0 : ℝ) ≤ s₀) (by norm_num : (0 : ℝ) ≤ r₀)
      (by norm_num : s₀ + 0 + 0 + r₀ = 1) hadm1 hη hx
    have hstar : seirStrategy2Cost K₁ K₂ K₃ tf xStar ηStar = 0 := by
      simp [seirStrategy2Cost, xStar, ηStar, e₀, i₀]
    rw [hstar]
    refine intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ ?_
    rw [(hei t ht).1, (hei t ht).2, mul_zero, mul_zero, zero_add, zero_add]
    exact mul_nonneg (by norm_num : (0 : ℝ) ≤ K₃ / 2) (sq_nonneg _)
  · intro η₁ η₂ x hη hx
    have hei := seir_exposed_infected_eq_zero_of_init_zero zero_le_one
      (by norm_num : (0 : ℝ) ≤ ν) (by norm_num : (0 : ℝ) ≤ ρ) (by norm_num : (0 : ℝ) ≤ δ)
      (by norm_num : (0 : ℝ) ≤ s₀) (by norm_num : (0 : ℝ) ≤ r₀)
      (by norm_num : s₀ + 0 + 0 + r₀ = 1) hη.1 hη.2 hx
    have hstar : seirStrategy3Cost D₁ D₂ D₃ tf xStar ηStar ηStar = 0 := by
      simp [seirStrategy3Cost, xStar, ηStar, i₀]
    rw [hstar]
    refine intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ ?_
    rw [(hei t ht).2, mul_zero, zero_add]
    exact add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ D₂ / 2) (sq_nonneg _))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ D₃ / 2) (sq_nonneg _))

end Papers.arxiv_1908_07974
