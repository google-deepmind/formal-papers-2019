module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Como, Rosario Maggistro,
   "Distributed Dynamic Pricing of Multiscale Transportation Networks", arXiv:1902.00946,
   https://arxiv.org/abs/1902.00946. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1902_00946.PerturbedEquilibrium
public import Papers.arxiv_1902_00946.SingularPerturbation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Slow-Scale Composite Potential Dissipation and Closed-Loop Flow Tracking

This module formalizes the composite slow-scale Lyapunov potential `slowPotential`, its
trajectory time derivative along multiscale closed-loop trajectories, the eventual `-η ϒ + K η²`
Bregman dissipation differential inequality (Section IV.1, Eq. (55)), eventual compact sublevel
trapping of the optimality gap, and the explicit monotone vanishing tracking bound `deltaBar`
establishing `limsup_{t → ∞} ‖flowVec φ (x t) - perturbedEqFlow φ ωLink h‖ ≤ deltaBar ... η`
for every `η > 0`, from Giacomo Como and Rosario Maggistro, *Distributed Dynamic Pricing of
Multiscale Transportation Networks* (`arXiv:1902.00946v3`), under standard Lean axioms.

## Main declarations

* **Composite slow-scale potential and optimality gap**:
  `Papers.arxiv_1902_00946.slowPotential`,
  `Papers.arxiv_1902_00946.continuousOn_slowPotential`,
  `Papers.arxiv_1902_00946.isMinOn_slowPotential`,
  `Papers.arxiv_1902_00946.slowPotential_perturbedEqPref_le`,
  `Papers.arxiv_1902_00946.quadratic_growth_slowPotential`.
* **Trajectory derivative and slow-scale Bregman dissipation**:
  `Papers.arxiv_1902_00946.hasDerivAt_slowPotential_traj`,
  `Papers.arxiv_1902_00946.exists_slowPotential_dissip_const`,
  `Papers.arxiv_1902_00946.eventually_slowPotential_gap_le`.
* **Tracking envelope `deltaBar` and asymptotic flow-error bounds**:
  `Papers.arxiv_1902_00946.deltaBar`,
  `Papers.arxiv_1902_00946.deltaBar_nonneg`,
  `Papers.arxiv_1902_00946.deltaBar_zero`,
  `Papers.arxiv_1902_00946.monotone_deltaBar`,
  `Papers.arxiv_1902_00946.tendsto_deltaBar_nhds_zero`,
  `Papers.arxiv_1902_00946.tendsto_deltaBar_nhdsGT_zero`,
  `Papers.arxiv_1902_00946.eventually_norm_flowVec_sub_perturbedEqFlow_le`,
  `Papers.arxiv_1902_00946.limsup_norm_flowVec_sub_perturbedEqFlow_le`.

## Source correspondence

`tolls_TAC_rev_2_submitted_Arxiv.tex` (`arXiv:1902.00946v3`):

* Section IV.1 (`\Psi(t) = \Theta(z(t)) + h(z(t))`, Eqs. (51), (53)–(55), lines 1587–1644):
  `slowPotential`, `hasDerivAt_slowPotential_traj`, `exists_slowPotential_dissip_const`.
* Section IV.1 (`\bar\delta(r)`, Eq. (56), lines 1645–1660):
  `eventually_slowPotential_gap_le`, `deltaBar`, `deltaBar_nonneg`, `monotone_deltaBar`,
  `tendsto_deltaBar_nhds_zero`, `eventually_norm_flowVec_sub_perturbedEqFlow_le`,
  `limsup_norm_flowVec_sub_perturbedEqFlow_le`.

## Formalization Notes

In `tolls_TAC_rev_2_submitted_Arxiv.tex` (`arXiv:1902.00946v3`, Section 4.1, line 1659), the
asymptotic bound in the regime `η ≥ η*` claims `y(t) ∈ [0, \tilde{C}]^{\mathcal{E}}` for all
`η > 0`, whereas Lemma 5 only gives `y(t) ≤ \tilde{C}` for `η < η*`.
Here `deltaBar` uses `Real.sqrt (Fintype.card (Link Q) : ℝ) * flowUpperBound φ o d lam` on
`η ≥ η_star`, justified for every `η > 0` by `eventually_flowVec_le_flowUpperBound` and
`le_flowUpperBound`, including links with infinite flow capacity.
-/

public section

namespace Papers.arxiv_1902_00946

open Filter Finset Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Composite Slow-Scale Potential -/

section SlowPotentialDef

/-- Composite slow-scale Lyapunov potential `Ψ(z) = Θ(z) + h(z)` combining the path Beckmann
potential and the admissible perturbation. -/
noncomputable def slowPotential {V : Type*} [Fintype V] (Q : V → V → Type*)
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
    (φ ωLink : Link Q → ℝ → ℝ) (o d : V) {lam : ℝ}
    (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) : ℝ :=
  pathPotential Q φ ωLink o d z + h.toFun z

/-- Definitional expansion of `slowPotential`. -/
theorem slowPotential_def {V : Type*} [Fintype V] (Q : V → V → Type*)
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
    (φ ωLink : Link Q → ℝ → ℝ) (o d : V) {lam : ℝ}
    (h : AdmissiblePerturbation Q (netCap φ) o d lam) :
    slowPotential Q φ ωLink o d h = fun z ↦ pathPotential Q φ ωLink o d z + h.toFun z := by rfl

/-- Pointwise evaluation formula for `slowPotential`. -/
theorem slowPotential_apply {V : Type*} [Fintype V] (Q : V → V → Type*)
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
    (φ ωLink : Link Q → ℝ → ℝ) (o d : V) {lam : ℝ}
    (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    slowPotential Q φ ωLink o d h z = pathPotential Q φ ωLink o d z + h.toFun z := by rfl

variable {V : Type*} [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
  [∀ u v, DecidableEq (Q u v)]
variable {φ ωLink : Link Q → ℝ → ℝ} [∀ e, IsFlowDensity (φ e)] {o d : V} {lam : ℝ}

/-- `slowPotential Q φ ωLink o d h` is continuous on `h.dom`. -/
theorem continuousOn_slowPotential
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (h : AdmissiblePerturbation Q (netCap φ) o d lam) :
    ContinuousOn (slowPotential Q φ ωLink o d h) h.dom :=
  ((continuousOn_pathPotential o d lam hcont).mono h.dom_subset).add h.continuousOn_toFun

/-- `perturbedEqPref φ ωLink h` minimizes `slowPotential Q φ ωLink o d h` on `h.dom`. -/
theorem isMinOn_slowPotential
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (h : AdmissiblePerturbation Q (netCap φ) o d lam) :
    IsMinOn (slowPotential Q φ ωLink o d h) h.dom (perturbedEqPref φ ωLink h) :=
  isMinOn_perturbedEqPref hcont h

/-- Optimality inequality `slowPotential ... (perturbedEqPref φ ωLink h) ≤ slowPotential ... z`
for every `z ∈ h.dom`. -/
theorem slowPotential_perturbedEqPref_le
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : z ∈ h.dom) :
    slowPotential Q φ ωLink o d h (perturbedEqPref φ ωLink h) ≤
      slowPotential Q φ ωLink o d h z :=
  perturbedEqPref_le hcont h hz

/-- Quadratic growth of `slowPotential` around `perturbedEqPref φ ωLink h` on `h.dom`. -/
theorem quadratic_growth_slowPotential [IsTrafficNetwork Q o d]
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (hmono : ∀ e, MonotoneOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e))))
    (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : z ∈ h.dom) :
    (h.strongConvexModulus / 2) * ‖z - perturbedEqPref φ ωLink h‖ ^ 2 ≤
      slowPotential Q φ ωLink o d h z -
        slowPotential Q φ ωLink o d h (perturbedEqPref φ ωLink h) :=
  quadratic_growth_perturbedEqPref hcont hmono h hz

/-- Sublevel optimality-gap bound for `slowPotential` on `{z ∈ K₁ | bregmanDissip ≤ r}`. -/
theorem sub_perturbedEqPref_slowPotential_le_sublevelGap
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    {K₁ : Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d))}
    (hK₁ : IsCompact K₁) (hK₁_sub : K₁ ⊆ h.intDom) {r : ℝ}
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : z ∈ K₁)
    (hr : bregmanDissip φ ωLink h z ≤ r) :
    slowPotential Q φ ωLink o d h z -
        slowPotential Q φ ωLink o d h (perturbedEqPref φ ωLink h) ≤
      sublevelGap φ ωLink h K₁ r :=
  sub_perturbedEqPref_le_sublevelGap hcont h hK₁ hK₁_sub hz hr

end SlowPotentialDef

/-! ### 2. Slow-Scale Potential Time Derivative and Bregman Dissipation Inequality -/

section SlowScaleDissipation

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [DecidableEq V]
  [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]

private lemma norm_le_sqrt_card_mul_of_abs_le {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) {C : ℝ} (hC : 0 ≤ C) (hv : ∀ i, |v i| ≤ C) :
    ‖v‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * C := by
  have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt (Fintype.card ι : ℝ) * C) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ i : ι, (v i) ^ 2 ≤ ∑ _ : ι, C ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ by
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
      _ = (Fintype.card ι : ℝ) * C ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  nlinarith [norm_nonneg v, mul_nonneg (Real.sqrt_nonneg (Fintype.card ι : ℝ)) hC]

/-- Time derivative of `t ↦ slowPotential Q φ ωLink o d h (z t)` along any closed-loop trajectory
`(x, z)` at an interior time `t > 0` around which `z` eventually remains in `h.intDom`. -/
theorem hasDerivAt_slowPotential_traj {o d : V} [IsTrafficNetwork Q o d]
    {φ ωLink : Link Q → ℝ → ℝ} [∀ e, IsFlowDensity (φ e)] {lam η : ℝ}
    {h : AdmissiblePerturbation Q (netCap φ) o d lam}
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    {x₀ : EuclideanSpace ℝ (Link Q)} {z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    {x : ℝ → EuclideanSpace ℝ (Link Q)} {z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (htraj : IsClosedLoopTraj φ ωLink h η x₀ z₀ x z) {t : ℝ} (ht : 0 < t)
    (hz_int : ∀ᶠ s in 𝓝 t, z s ∈ h.intDom) :
    HasDerivAt (fun s ↦ slowPotential Q φ ωLink o d h (z s))
      (η * ⟪pathCost Q o d (latencyVec φ (eqFlow Q o d (z t)) +
          decentralizedPolicy ωLink (eqFlow Q o d (z t))) + h.projGrad (z t),
        perturbedBR h (latencyVec φ (flowVec φ (x t)))
          (decentralizedPolicy ωLink (flowVec φ (x t))) - z t⟫) t := by
  have hdz := htraj.hasDerivAt_z ht
  have hdΘ := hasDerivAt_comp_pathPotential hcont (htraj.z_mem_openPathPrefs ht.le) hdz
  have hdom : ∀ᶠ s in 𝓝 t, z s ∈ h.dom := hz_int.mono fun _ hs ↦ h.intDom_subset_dom hs
  have hdh := h.hasDerivAt_comp hz_int.self_of_nhds hdom hdz
  refine (hdΘ.add hdh).congr_deriv ?_
  rw [real_inner_smul_right, real_inner_smul_right, ← mul_add, ← inner_add_left]

/-- **Eventual slow-scale Bregman dissipation inequality (Section IV.1, Eq. (55))**: for
`0 ≤ lam` and locally Lipschitz link tolls `ωLink`, there exist a compact subset `K₁ ⊆ h.intDom`
and positive constants `η_star`, `M_flow`, `K_slow` (all independent of `η`, `x₀`, `z₀`) such that
for every `0 < η < η_star` and every closed-loop trajectory `(x, z)`, after some `t₃ ≥ 1` one has
interior compact trapping, `O(η)` fast-scale tracking, and
`Ψ'(t) ≤ -η * bregmanDissip φ ωLink h (z t) + K_slow * η²` for all `t ≥ t₃`. -/
theorem exists_slowPotential_dissip_const {o d : V} [IsTrafficNetwork Q o d]
    (φ ωLink : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {lam : ℝ} (hlam : 0 ≤ lam)
    (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    (hLip : IsLocallyLipschitzLink φ ωLink) :
    ∃ K₁ ⊆ h.intDom, IsCompact K₁ ∧
      ∃ η_star > (0 : ℝ), ∃ M_flow > (0 : ℝ), ∃ K_slow > (0 : ℝ),
        ∀ {η : ℝ}, 0 < η → η < η_star →
        ∀ (x₀ : EuclideanSpace ℝ (Link Q))
          (z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d))
          (x : ℝ → EuclideanSpace ℝ (Link Q))
          (z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)),
          IsClosedLoopTraj φ ωLink h η x₀ z₀ x z →
          ∃ t₃ ≥ (1 : ℝ), ∀ t ≥ t₃,
            z t ∈ K₁ ∧ ‖flowVec φ (x t) - eqFlow Q o d (z t)‖ ≤ M_flow * η ∧
              ∃ dPsi : ℝ,
                HasDerivAt (fun s ↦ slowPotential Q φ ωLink o d h (z s)) dPsi t ∧
                dPsi ≤ -η * bregmanDissip φ ωLink h (z t) + K_slow * η ^ 2 := by
  obtain ⟨K₁, hK₁_int, hK₁_comp, η_star, hη_pos, K_grad, hKg_pos, M_flow, hM_pos, htrack⟩ :=
    eventually_norm_flowVec_sub_eqFlow_le φ ωLink hlam h hLip.continuousOn
  let Box : Set (EuclideanSpace ℝ (Link Q)) := {y | ∀ e, y e ∈ Set.Icc 0 (tildeC φ h e)}
  have hc_tilde : ∀ e, tildeC φ h e ∈ subCapacity (linkCapacity (φ e)) := tildeC_mem_subCapacity φ h
  obtain ⟨K_lat, hK_lat⟩ := exists_lipschitzOnWith_latencyVec φ hc_tilde
  obtain ⟨K_ω, hK_ω⟩ := hLip.exists_lipschitzOnWith_decentralizedPolicy hc_tilde
  let Y_tilde : ℝ := ∑ e : Link Q, tildeC φ h e
  let S_tilde : ℝ := ‖latencyVec φ 0‖ + ‖decentralizedPolicy ωLink 0‖ +
    ((K_lat : ℝ) + (K_ω : ℝ)) * Y_tilde
  let K_psi : ℝ := ‖pathCost Q o d‖ * S_tilde + K_grad
  let C_BR : ℝ := ‖pathCost Q o d‖ / h.strongConvexModulus
  let K_slow : ℝ := max (K_psi * (C_BR * ((K_lat : ℝ) + (K_ω : ℝ)) * M_flow)) 1
  have hK_slow_pos : 0 < K_slow := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨K₁, hK₁_int, hK₁_comp, η_star, hη_pos, M_flow, hM_pos, K_slow, hK_slow_pos,
    fun {η} hη hη_lt x₀ z₀ x z htraj ↦ ?_⟩
  obtain ⟨t₃, ht₃_nn, ht₃_b⟩ := htrack hη hη_lt x₀ z₀ x z htraj
  refine ⟨max t₃ 1 + 1, le_trans (le_max_right t₃ 1) (le_add_of_nonneg_right zero_le_one),
    fun t ht ↦ ?_⟩
  have ht_gt_t₃ : t₃ < t :=
    lt_of_le_of_lt (le_max_left t₃ 1) (lt_of_lt_of_le (lt_add_one _) ht)
  have ht_ge_t₃ : t₃ ≤ t := ht_gt_t₃.le
  have ht_pos : 0 < t :=
    lt_of_lt_of_le zero_lt_one
      (le_trans (le_max_right t₃ 1) (le_trans (le_add_of_nonneg_right zero_le_one) ht))
  obtain ⟨hzK₁, hgrad_le, hyt_le, hzt_le, hdiff_le⟩ := ht₃_b t ht_ge_t₃
  refine ⟨hzK₁, hdiff_le, ?_⟩
  let y_t := flowVec φ (x t)
  let y_z := eqFlow Q o d (z t)
  let F_t := perturbedBR h (latencyVec φ y_t) (decentralizedPolicy ωLink y_t)
  let F_z := perturbedBR h (latencyVec φ y_z) (decentralizedPolicy ωLink y_z)
  let c_z := pathCost Q o d (latencyVec φ y_z + decentralizedPolicy ωLink y_z)
  let dPsi : ℝ := η * ⟪c_z + h.projGrad (z t), F_t - z t⟫
  have hz_int : ∀ᶠ s in 𝓝 t, z s ∈ h.intDom :=
    Filter.mem_of_superset (Ioi_mem_nhds ht_gt_t₃) fun s hs ↦ hK₁_int (ht₃_b s hs.le).1
  refine ⟨dPsi, hasDerivAt_slowPotential_traj hLip.continuousOn htraj ht_pos hz_int, ?_⟩
  have hy_t_box : y_t ∈ Box := fun e ↦
    ⟨by rw [flowVec_apply]; exact flowDensity_nonneg (htraj.x_nonneg ht_pos.le e), hyt_le e⟩
  have hy_z_box : y_z ∈ Box := fun e ↦
    ⟨eqFlow_nonneg (fun γ ↦ (htraj.z_pos ht_pos.le γ).le) e,
      (hzt_le e).trans (overlineC_lt_tildeC φ h e).le⟩
  have h0_box : (0 : EuclideanSpace ℝ (Link Q)) ∈ Box :=
    fun e ↦ ⟨le_rfl, (tildeC_pos φ h e).le⟩
  have hyz_norm : ‖y_z‖ ≤ Y_tilde :=
    (norm_le_sum_abs_eucl y_z).trans <| Finset.sum_le_sum fun e _ ↦ by
      rw [abs_of_nonneg (hy_z_box e).1]; exact (hy_z_box e).2
  have hlat_z : ‖latencyVec φ y_z‖ ≤ ‖latencyVec φ 0‖ + (K_lat : ℝ) * Y_tilde := by
    have hd := hK_lat.dist_le_mul y_z hy_z_box 0 h0_box
    rw [dist_eq_norm, dist_zero_right] at hd
    linarith [norm_le_norm_sub_add (latencyVec φ y_z) (latencyVec φ 0),
      mul_le_mul_of_nonneg_left hyz_norm (NNReal.coe_nonneg K_lat)]
  have hω_z : ‖decentralizedPolicy ωLink y_z‖ ≤
      ‖decentralizedPolicy ωLink 0‖ + (K_ω : ℝ) * Y_tilde := by
    have hd := hK_ω.dist_le_mul y_z hy_z_box 0 h0_box
    rw [dist_eq_norm, dist_zero_right] at hd
    linarith [norm_le_norm_sub_add (decentralizedPolicy ωLink y_z)
      (decentralizedPolicy ωLink 0),
      mul_le_mul_of_nonneg_left hyz_norm (NNReal.coe_nonneg K_ω)]
  have hcost_le : ‖c_z‖ ≤ ‖pathCost Q o d‖ * S_tilde :=
    ((pathCost Q o d).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by dsimp [S_tilde]; linarith))
        (norm_nonneg _))
  have hpsi_le : ‖c_z + h.projGrad (z t)‖ ≤ K_psi :=
    (norm_add_le _ _).trans (add_le_add hcost_le hgrad_le)
  have hK_psi_nn : 0 ≤ K_psi := (norm_nonneg _).trans hpsi_le
  have hlat_diff : ‖latencyVec φ y_t - latencyVec φ y_z‖ ≤ (K_lat : ℝ) * (M_flow * η) := by
    rw [← dist_eq_norm]
    exact (hK_lat.dist_le_mul y_t hy_t_box y_z hy_z_box).trans
      (mul_le_mul_of_nonneg_left (dist_eq_norm y_t y_z ▸ hdiff_le) (NNReal.coe_nonneg K_lat))
  have hω_diff : ‖decentralizedPolicy ωLink y_t - decentralizedPolicy ωLink y_z‖ ≤
      (K_ω : ℝ) * (M_flow * η) := by
    rw [← dist_eq_norm]
    exact (hK_ω.dist_le_mul y_t hy_t_box y_z hy_z_box).trans
      (mul_le_mul_of_nonneg_left (dist_eq_norm y_t y_z ▸ hdiff_le) (NNReal.coe_nonneg K_ω))
  have hF_diff : ‖F_t - F_z‖ ≤ C_BR * ((K_lat : ℝ) + (K_ω : ℝ)) * M_flow * η := by
    refine (norm_perturbedBR_sub_le h _ _ _ _).trans ?_
    have hC_nn : 0 ≤ C_BR := div_nonneg (norm_nonneg _) h.strongConvex_pos.le
    calc C_BR * (‖latencyVec φ y_t - latencyVec φ y_z‖ +
          ‖decentralizedPolicy ωLink y_t - decentralizedPolicy ωLink y_z‖)
        ≤ C_BR * ((K_lat : ℝ) * (M_flow * η) + (K_ω : ℝ) * (M_flow * η)) :=
          mul_le_mul_of_nonneg_left (add_le_add hlat_diff hω_diff) hC_nn
      _ = C_BR * ((K_lat : ℝ) + (K_ω : ℝ)) * M_flow * η := by ring
  have hsplit : ⟪c_z + h.projGrad (z t), F_t - z t⟫ =
      ⟪c_z + h.projGrad (z t), F_z - z t⟫ + ⟪c_z + h.projGrad (z t), F_t - F_z⟫ := by
    rw [← inner_add_right]; congr 1; abel
  have hsum_Fz : ∑ γ, F_z γ = ∑ γ, z t γ := by
    have h1 := ((mem_pathSimplex_iff Q o d lam F_z).mp
      (h.dom_subset_pathSimplex (perturbedBR_mem_dom h _ _))).2
    have h2 := ((mem_pathSimplex_iff Q o d lam (z t)).mp
      (htraj.z_mem_pathSimplex ht_pos.le)).2
    exact h1.trans h2.symm
  have hfirst : ⟪c_z + h.projGrad (z t), F_z - z t⟫ = -bregmanDissip φ ωLink h (z t) := by
    rw [inner_add_left,
      ← inner_simplexProj_eq_inner_of_sum_eq _ c_z F_z (z t) hsum_Fz,
      ← inner_add_left]
    exact inner_psi_perturbedBR_sub_eq_neg_bregmanDissip φ ωLink h (z t)
  have hsecond : ⟪c_z + h.projGrad (z t), F_t - F_z⟫ ≤ K_slow * η := by
    calc ⟪c_z + h.projGrad (z t), F_t - F_z⟫
        ≤ ‖c_z + h.projGrad (z t)‖ * ‖F_t - F_z‖ := real_inner_le_norm _ _
      _ ≤ K_psi * (C_BR * ((K_lat : ℝ) + (K_ω : ℝ)) * M_flow * η) :=
          mul_le_mul hpsi_le hF_diff (norm_nonneg _) hK_psi_nn
      _ = (K_psi * (C_BR * ((K_lat : ℝ) + (K_ω : ℝ)) * M_flow)) * η := by ring
      _ ≤ K_slow * η := mul_le_mul_of_nonneg_right (le_max_left _ _) hη.le
  dsimp only [dPsi]
  rw [hsplit, hfirst, mul_add]
  have hmul2 := mul_le_mul_of_nonneg_left hsecond hη.le
  linarith

/-- Eventual compact sublevel trapping of the composite slow-scale potential gap along any
trajectory satisfying the `-η ϒ + K_slow η²` Bregman dissipation differential inequality on
`[t₃, ∞)`. -/
theorem eventually_slowPotential_gap_le {o d : V}
    {φ ωLink : Link Q → ℝ → ℝ} [∀ e, IsFlowDensity (φ e)] {lam η : ℝ} (hη : 0 < η)
    {h : AdmissiblePerturbation Q (netCap φ) o d lam}
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    {x₀ : EuclideanSpace ℝ (Link Q)} {z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    {x : ℝ → EuclideanSpace ℝ (Link Q)} {z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (htraj : IsClosedLoopTraj φ ωLink h η x₀ z₀ x z)
    {K₁ : Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d))}
    (hK₁_comp : IsCompact K₁) (hK₁_int : K₁ ⊆ h.intDom)
    {K_slow t₃ : ℝ} (hK_slow : 0 < K_slow) (ht₃ : 1 ≤ t₃)
    (hstep : ∀ t ≥ t₃, z t ∈ K₁ ∧ ∃ dPsi : ℝ,
      HasDerivAt (fun s ↦ slowPotential Q φ ωLink o d h (z s)) dPsi t ∧
      dPsi ≤ -η * bregmanDissip φ ωLink h (z t) + K_slow * η ^ 2) :
    ∃ t₄ ≥ t₃, ∀ t ≥ t₄,
      slowPotential Q φ ωLink o d h (z t) -
          slowPotential Q φ ωLink o d h (perturbedEqPref φ ωLink h) ≤
        sublevelGap φ ωLink h K₁ (2 * K_slow * η) := by
  let Ψ : ℝ → ℝ := fun s ↦ slowPotential Q φ ωLink o d h (z s)
  let Ψ_star : ℝ := slowPotential Q φ ωLink o d h (perturbedEqPref φ ωLink h)
  let G : ℝ := sublevelGap φ ωLink h K₁ (2 * K_slow * η)
  have hG_nn : 0 ≤ G := sublevelGap_nonneg hcont h hK₁_comp hK₁_int (2 * K_slow * η)
  let t₄ : ℝ := t₃ + (Ψ t₃ - Ψ_star + 1) / (K_slow * η ^ 2)
  have hΨ_ge : Ψ_star ≤ Ψ t₃ :=
    slowPotential_perturbedEqPref_le hcont h
      (h.intDom_subset_dom (hK₁_int (hstep t₃ le_rfl).1))
  have hgap_pos : 0 < (Ψ t₃ - Ψ_star + 1) / (K_slow * η ^ 2) :=
    div_pos (by linarith) (by positivity)
  have ht₃_lt_t₄ : t₃ < t₄ := by dsimp [t₄]; linarith
  refine ⟨t₄, ht₃_lt_t₄.le, fun t ht ↦ ?_⟩
  have ht_ge_t₃ : t₃ ≤ t := ht₃_lt_t₄.le.trans ht
  by_cases hdt : bregmanDissip φ ωLink h (z t) ≤ 2 * K_slow * η
  · exact sub_perturbedEqPref_slowPotential_le_sublevelGap hcont h hK₁_comp hK₁_int
      (hstep t ht_ge_t₃).1 hdt
  · push Not at hdt
    have hΨ_cont_on : ∀ u ∈ Set.Icc t₃ t, ContinuousWithinAt Ψ (Set.Icc t₃ t) u := fun u hu ↦
      let ⟨_, _, hd, _⟩ := hstep u hu.1
      hd.continuousAt.continuousWithinAt
    have hΨ_diff : ∀ u ∈ Set.Ioo t₃ t, DifferentiableAt ℝ Ψ u := fun u hu ↦
      let ⟨_, _, hd, _⟩ := hstep u hu.1.le
      hd.differentiableAt
    let S : Set ℝ := Set.Icc t₃ t ∩ {s | bregmanDissip φ ωLink h (z s) ≤ 2 * K_slow * η}
    have hB_cont : ContinuousOn (fun s ↦ bregmanDissip φ ωLink h (z s)) (Set.Icc t₃ t) :=
      (continuousOn_bregmanDissip hcont h).comp
        (htraj.continuousOn_z.mono fun _ hs ↦ zero_le_one.trans (ht₃.trans hs.1))
        fun s hs ↦ hK₁_int (hstep s hs.1).1
    have hS_closed : IsClosed S :=
      hB_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    by_cases hS_ne : S.Nonempty
    · let u : ℝ := sSup S
      have hu_mem : u ∈ S := hS_closed.csSup_mem hS_ne ⟨t, fun _ hs ↦ hs.1.2⟩
      have hu_lt_t : u < t := lt_of_le_of_ne hu_mem.1.2 fun heq ↦ by
        have hu_d : bregmanDissip φ ωLink h (z u) ≤ 2 * K_slow * η := hu_mem.2
        rw [heq] at hu_d; linarith
      have hderiv_neg : ∀ s ∈ Set.Ioo u t, ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt Ψ d s := fun s hs ↦ by
        have hs_ge_t₃ : t₃ ≤ s := hu_mem.1.1.trans hs.1.le
        obtain ⟨_, dPsi, hdPsi, hdPsi_le⟩ := hstep s hs_ge_t₃
        have hs_not_S : s ∉ S := fun hsS ↦
          hs.1.not_ge (le_csSup ⟨t, fun _ hw ↦ hw.1.2⟩ hsS)
        have hs_gt : 2 * K_slow * η < bregmanDissip φ ωLink h (z s) := by
          by_contra hle
          exact hs_not_S ⟨⟨hs_ge_t₃, hs.2.le⟩, not_lt.mp hle⟩
        refine ⟨dPsi, ?_, hdPsi⟩
        nlinarith [mul_lt_mul_of_pos_left hs_gt hη]
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope Ψ hu_lt_t
        (fun s hs ↦ (hΨ_cont_on s ⟨hu_mem.1.1.trans hs.1, hs.2⟩).mono
          (Set.Icc_subset_Icc_left hu_mem.1.1))
        fun s hs ↦ (hΨ_diff s ⟨hu_mem.1.1.trans_lt hs.1, hs.2⟩).differentiableWithinAt
      obtain ⟨d_c, hdc_np, hdc⟩ := hderiv_neg c hc
      rw [hdc.deriv, eq_div_iff (sub_pos.mpr hu_lt_t).ne'] at hslope
      have hΨt_le_u : Ψ t ≤ Ψ u := by nlinarith [hu_lt_t]
      exact (sub_le_sub_right hΨt_le_u Ψ_star).trans
        (sub_perturbedEqPref_slowPotential_le_sublevelGap hcont h hK₁_comp hK₁_int
          (hstep u hu_mem.1.1).1 hu_mem.2)
    · rw [Set.not_nonempty_iff_eq_empty] at hS_ne
      have hderiv_le : ∀ s ∈ Set.Ioo t₃ t,
          ∃ d : ℝ, d ≤ - K_slow * η ^ 2 ∧ HasDerivAt Ψ d s := fun s hs ↦ by
        obtain ⟨_, dPsi, hdPsi, hdPsi_le⟩ := hstep s hs.1.le
        have hs_not_S : s ∉ S := by rw [hS_ne]; exact Set.notMem_empty s
        have hs_gt : 2 * K_slow * η < bregmanDissip φ ωLink h (z s) := by
          by_contra hle
          exact hs_not_S ⟨⟨hs.1.le, hs.2.le⟩, not_lt.mp hle⟩
        refine ⟨dPsi, ?_, hdPsi⟩
        nlinarith [mul_lt_mul_of_pos_left hs_gt hη]
      have ht₃_lt_t : t₃ < t := ht₃_lt_t₄.trans_le ht
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope Ψ ht₃_lt_t hΨ_cont_on
        fun s hs ↦ (hΨ_diff s hs).differentiableWithinAt
      obtain ⟨d_c, hdc_le, hdc⟩ := hderiv_le c hc
      rw [hdc.deriv, eq_div_iff (sub_pos.mpr ht₃_lt_t).ne'] at hslope
      have ht_sub : (Ψ t₃ - Ψ_star + 1) / (K_slow * η ^ 2) ≤ t - t₃ := by
        dsimp [t₄] at ht; linarith
      have hprod : (Ψ t₃ - Ψ_star + 1) ≤ (K_slow * η ^ 2) * (t - t₃) :=
        (div_le_iff₀' (by positivity : 0 < K_slow * η ^ 2)).mp ht_sub
      have hΨt_sub : Ψ t - Ψ t₃ ≤ (- K_slow * η ^ 2) * (t - t₃) := by
        nlinarith [sub_pos.mpr ht₃_lt_t]
      linarith

end SlowScaleDissipation

/-! ### 3. Explicit Tracking Envelope `deltaBar` and `limsup` Flow Error Bound -/

section DeltaBarTracking

variable {V : Type*} {Q : V → V → Type*} [Fintype V]
  [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]

/-- Explicit nonnegative, monotone, vanishing asymptotic tracking envelope `\bar{\delta}(r)` from
Section IV.1, Eq. (56) (extended by `0` on `r ≤ 0` and by the global Euclidean flow bound on
`η_star ≤ r`). -/
noncomputable def deltaBar (φ ωLink : Link Q → ℝ → ℝ) {o d : V} [IsTrafficNetwork Q o d]
    {lam : ℝ} (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    (K₁ : Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d)))
    (η_star K_slow M_flow r : ℝ) : ℝ :=
  if r ≤ 0 then 0
  else if r < η_star then
    ‖eqFlow Q o d‖ *
        Real.sqrt ((2 / h.strongConvexModulus) * sublevelGap φ ωLink h K₁ (2 * K_slow * r)) +
      M_flow * r
  else
    max
      (‖eqFlow Q o d‖ *
          Real.sqrt ((2 / h.strongConvexModulus) *
            sublevelGap φ ωLink h K₁ (2 * K_slow * η_star)) +
        M_flow * η_star)
      (Real.sqrt (Fintype.card (Link Q) : ℝ) * flowUpperBound φ o d lam)

/-- Definitional expansion of `deltaBar`. -/
theorem deltaBar_def (φ ωLink : Link Q → ℝ → ℝ) {o d : V} [IsTrafficNetwork Q o d]
    {lam : ℝ} (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    (K₁ : Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d)))
    (η_star K_slow M_flow r : ℝ) :
    deltaBar φ ωLink h K₁ η_star K_slow M_flow r =
      if r ≤ 0 then 0
      else if r < η_star then
        ‖eqFlow Q o d‖ *
            Real.sqrt ((2 / h.strongConvexModulus) *
              sublevelGap φ ωLink h K₁ (2 * K_slow * r)) +
          M_flow * r
      else
        max
          (‖eqFlow Q o d‖ *
              Real.sqrt ((2 / h.strongConvexModulus) *
                sublevelGap φ ωLink h K₁ (2 * K_slow * η_star)) +
            M_flow * η_star)
          (Real.sqrt (Fintype.card (Link Q) : ℝ) * flowUpperBound φ o d lam) := by rfl

/-- `deltaBar` vanishes for all `r ≤ 0`. -/
theorem deltaBar_eq_zero_of_nonpos (φ ωLink : Link Q → ℝ → ℝ) {o d : V} [IsTrafficNetwork Q o d]
    {lam : ℝ} (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    (K₁ : Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d)))
    (η_star K_slow M_flow : ℝ) {r : ℝ} (hr : r ≤ 0) :
    deltaBar φ ωLink h K₁ η_star K_slow M_flow r = 0 := by
  rw [deltaBar_def φ ωLink h K₁ η_star K_slow M_flow r]
  exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hr).elim

/-- `deltaBar` vanishes at `0`. -/
@[simp]
theorem deltaBar_zero (φ ωLink : Link Q → ℝ → ℝ) {o d : V} [IsTrafficNetwork Q o d]
    {lam : ℝ} (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    (K₁ : Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d)))
    (η_star K_slow M_flow : ℝ) :
    deltaBar φ ωLink h K₁ η_star K_slow M_flow 0 = 0 :=
  deltaBar_eq_zero_of_nonpos φ ωLink h K₁ η_star K_slow M_flow le_rfl

/-- `deltaBar` is nonnegative everywhere when `0 ≤ M_flow`. -/
theorem deltaBar_nonneg (φ ωLink : Link Q → ℝ → ℝ) {o d : V} [IsTrafficNetwork Q o d]
    {lam : ℝ} (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    (K₁ : Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d)))
    (η_star K_slow : ℝ) {M_flow : ℝ} (hM : 0 ≤ M_flow) (r : ℝ) :
    0 ≤ deltaBar φ ωLink h K₁ η_star K_slow M_flow r := by
  rw [deltaBar_def φ ωLink h K₁ η_star K_slow M_flow r]
  split_ifs with hr0 hrη
  · exact le_rfl
  · exact add_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg hM (not_le.mp hr0).le)
  · exact (mul_nonneg (Real.sqrt_nonneg _) (flowUpperBound_pos φ o d lam).le).trans
      (le_max_right _ _)

/-- `deltaBar` is monotone nondecreasing on `ℝ`. -/
theorem monotone_deltaBar {φ ωLink : Link Q → ℝ → ℝ} [∀ e, IsFlowDensity (φ e)]
    {o d : V} [IsTrafficNetwork Q o d] {lam : ℝ}
    (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    {K₁ : Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d))}
    (hK₁_comp : IsCompact K₁) (hK₁_int : K₁ ⊆ h.intDom)
    {η_star K_slow M_flow : ℝ} (hK : 0 ≤ K_slow) (hM : 0 ≤ M_flow) :
    Monotone (deltaBar φ ωLink h K₁ η_star K_slow M_flow) := by
  intro r₁ r₂ hr
  have hbranch : ∀ a b : ℝ, a ≤ b →
      ‖eqFlow Q o d‖ *
          Real.sqrt ((2 / h.strongConvexModulus) * sublevelGap φ ωLink h K₁ (2 * K_slow * a)) +
        M_flow * a ≤
      ‖eqFlow Q o d‖ *
          Real.sqrt ((2 / h.strongConvexModulus) * sublevelGap φ ωLink h K₁ (2 * K_slow * b)) +
        M_flow * b := fun a b hab ↦ by
    refine add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hab hM)
    exact mul_le_mul_of_nonneg_left
      (monotone_sublevelGap hcont h hK₁_comp hK₁_int
        (mul_le_mul_of_nonneg_left hab (by positivity)))
      (div_nonneg zero_le_two h.strongConvex_pos.le)
  by_cases h10 : r₁ ≤ 0
  · rw [deltaBar_eq_zero_of_nonpos φ ωLink h K₁ η_star K_slow M_flow h10]
    exact deltaBar_nonneg φ ωLink h K₁ η_star K_slow hM r₂
  · have h20 : ¬ r₂ ≤ 0 := fun hle ↦ h10 (hr.trans hle)
    rw [deltaBar_def, deltaBar_def,
      ite_eq_right_iff.mpr fun hle ↦ (h10 hle).elim,
      ite_eq_right_iff.mpr fun hle ↦ (h20 hle).elim]
    by_cases h1η : r₁ < η_star <;> by_cases h2η : r₂ < η_star
    · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot h1η).elim,
        ite_eq_left_iff.mpr fun hnot ↦ (hnot h2η).elim]
      exact hbranch r₁ r₂ hr
    · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot h1η).elim,
        ite_eq_right_iff.mpr fun hlt ↦ (h2η hlt).elim]
      exact (hbranch r₁ η_star h1η.le).trans (le_max_left _ _)
    · exact absurd (hr.trans_lt h2η) h1η
    · rw [ite_eq_right_iff.mpr fun hlt ↦ (h1η hlt).elim,
        ite_eq_right_iff.mpr fun hlt ↦ (h2η hlt).elim]

/-- As `r → 0`, `deltaBar ... r → 0`. -/
theorem tendsto_deltaBar_nhds_zero {φ ωLink : Link Q → ℝ → ℝ} [∀ e, IsFlowDensity (φ e)]
    {o d : V} [IsTrafficNetwork Q o d] {lam : ℝ}
    (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (hmono : ∀ e, MonotoneOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e))))
    {K₁ : Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d))}
    (hK₁_comp : IsCompact K₁) (hK₁_int : K₁ ⊆ h.intDom)
    {η_star K_slow M_flow : ℝ} (hη : 0 < η_star) (hM : 0 ≤ M_flow) :
    Filter.Tendsto (deltaBar φ ωLink h K₁ η_star K_slow M_flow) (𝓝 0) (𝓝 0) := by
  let g : ℝ → ℝ := fun r ↦
    ‖eqFlow Q o d‖ *
        Real.sqrt ((2 / h.strongConvexModulus) * sublevelGap φ ωLink h K₁ (2 * K_slow * r)) +
      M_flow * max r 0
  have hsub_tend : Filter.Tendsto (fun r ↦ sublevelGap φ ωLink h K₁ (2 * K_slow * r))
      (𝓝 0) (𝓝 0) := by
    have hlin : Filter.Tendsto (fun r : ℝ ↦ 2 * K_slow * r) (𝓝 0) (𝓝 (2 * K_slow * 0)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto
    rw [mul_zero] at hlin
    exact (tendsto_sublevelGap_nhds_zero hcont hmono h hK₁_comp hK₁_int).comp hlin
  have hsqrt_tend : Filter.Tendsto
      (fun r ↦ ‖eqFlow Q o d‖ *
        Real.sqrt ((2 / h.strongConvexModulus) * sublevelGap φ ωLink h K₁ (2 * K_slow * r)))
      (𝓝 0) (𝓝 0) := by
    have h0 := (Real.continuous_sqrt.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := 2 / h.strongConvexModulus)).mul hsub_tend)).const_mul
      ‖eqFlow Q o d‖
    simpa [mul_zero, Real.sqrt_zero] using h0
  have hmax_tend : Filter.Tendsto (fun r : ℝ ↦ M_flow * max r 0) (𝓝 0) (𝓝 0) := by
    have h0 : Filter.Tendsto (fun r : ℝ ↦ M_flow * max r 0) (𝓝 0) (𝓝 (M_flow * max 0 0)) :=
      (continuous_const.mul (continuous_id.max continuous_const)).continuousAt.tendsto
    simpa using h0
  have hg_tend : Filter.Tendsto g (𝓝 0) (𝓝 0) := by
    simpa [g, add_zero] using hsqrt_tend.add hmax_tend
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg_tend
    (Filter.Eventually.of_forall (deltaBar_nonneg φ ωLink h K₁ η_star K_slow hM)) ?_
  filter_upwards [Iio_mem_nhds hη] with r hr
  rw [deltaBar_def]
  by_cases hr0 : r ≤ 0
  · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hr0).elim]
    exact add_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg hM (le_max_right r 0))
  · rw [ite_eq_right_iff.mpr fun hle ↦ (hr0 hle).elim,
      ite_eq_left_iff.mpr fun hnot ↦ (hnot (Set.mem_Iio.mp hr)).elim]
    dsimp [g]; rw [max_eq_left (not_le.mp hr0).le]

/-- Right-hand limit `Tendsto (deltaBar ...) (𝓝[>] 0) (𝓝 0)`. -/
theorem tendsto_deltaBar_nhdsGT_zero {φ ωLink : Link Q → ℝ → ℝ} [∀ e, IsFlowDensity (φ e)]
    {o d : V} [IsTrafficNetwork Q o d] {lam : ℝ}
    (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (hmono : ∀ e, MonotoneOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e))))
    {K₁ : Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d))}
    (hK₁_comp : IsCompact K₁) (hK₁_int : K₁ ⊆ h.intDom)
    {η_star K_slow M_flow : ℝ} (hη : 0 < η_star) (hM : 0 ≤ M_flow) :
    Filter.Tendsto (deltaBar φ ωLink h K₁ η_star K_slow M_flow) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_deltaBar_nhds_zero h hcont hmono hK₁_comp hK₁_int hη hM).mono_left nhdsWithin_le_nhds

/-- **Eventual `deltaBar` closed-loop flow tracking for all `η > 0`**: given a compact trapping
set `K₁ ⊆ h.intDom` and dissipation constants `(η_star, M_flow, K_slow)` as produced by
`exists_slowPotential_dissip_const`, every closed-loop trajectory `(x, z)` at any slow timescale
`η > 0` eventually satisfies `‖flowVec φ (x t) - perturbedEqFlow φ ωLink h‖ ≤ deltaBar ... η`. -/
theorem eventually_norm_flowVec_sub_perturbedEqFlow_le [DecidableEq V] {o d : V}
    [IsTrafficNetwork Q o d]
    {φ ωLink : Link Q → ℝ → ℝ} [∀ e, IsFlowDensity (φ e)] {lam : ℝ} (hlam : 0 ≤ lam)
    {h : AdmissiblePerturbation Q (netCap φ) o d lam}
    (hcont : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e))))
    (hmono : ∀ e, MonotoneOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e))))
    {K₁ : Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d))}
    (hK₁_comp : IsCompact K₁) (hK₁_int : K₁ ⊆ h.intDom)
    {η_star M_flow K_slow : ℝ} (hK_slow : 0 < K_slow)
    (hdiss : ∀ {η : ℝ}, 0 < η → η < η_star →
      ∀ (x₀ : EuclideanSpace ℝ (Link Q))
        (z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d))
        (x : ℝ → EuclideanSpace ℝ (Link Q))
        (z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)),
        IsClosedLoopTraj φ ωLink h η x₀ z₀ x z →
        ∃ t₃ ≥ (1 : ℝ), ∀ t ≥ t₃,
          z t ∈ K₁ ∧ ‖flowVec φ (x t) - eqFlow Q o d (z t)‖ ≤ M_flow * η ∧
            ∃ dPsi : ℝ,
              HasDerivAt (fun s ↦ slowPotential Q φ ωLink o d h (z s)) dPsi t ∧
              dPsi ≤ -η * bregmanDissip φ ωLink h (z t) + K_slow * η ^ 2)
    {η : ℝ} (hη : 0 < η)
    {x₀ : EuclideanSpace ℝ (Link Q)} {z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    {x : ℝ → EuclideanSpace ℝ (Link Q)} {z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (htraj : IsClosedLoopTraj φ ωLink h η x₀ z₀ x z) :
    ∃ T ≥ (0 : ℝ), ∀ t ≥ T,
      ‖flowVec φ (x t) - perturbedEqFlow φ ωLink h‖ ≤
        deltaBar φ ωLink h K₁ η_star K_slow M_flow η := by
  by_cases hη_lt : η < η_star
  · obtain ⟨t₃, ht₃, hstep⟩ := hdiss hη hη_lt x₀ z₀ x z htraj
    obtain ⟨t₄, ht₄, hgap⟩ := eventually_slowPotential_gap_le hη hcont htraj hK₁_comp hK₁_int
      hK_slow ht₃ (fun t ht ↦ let ⟨hzK, _, hd⟩ := hstep t ht; ⟨hzK, hd⟩)
    refine ⟨t₄, (zero_le_one.trans ht₃).trans ht₄, fun t ht ↦ ?_⟩
    have ht_ge_t₃ : t₃ ≤ t := ht₄.trans ht
    have hfast := (hstep t ht_ge_t₃).2.1
    have hquad := quadratic_growth_slowPotential hcont hmono h
      (h.intDom_subset_dom (hK₁_int (hstep t ht_ge_t₃).1))
    have hsq : ‖z t - perturbedEqPref φ ωLink h‖ ^ 2 ≤
        (2 / h.strongConvexModulus) * sublevelGap φ ωLink h K₁ (2 * K_slow * η) := by
      have hle := hquad.trans (hgap t ht)
      have hmul := mul_le_mul_of_nonneg_left hle
        (div_nonneg zero_le_two h.strongConvex_pos.le)
      have heq : (2 / h.strongConvexModulus) *
          (h.strongConvexModulus / 2 * ‖z t - perturbedEqPref φ ωLink h‖ ^ 2) =
          ‖z t - perturbedEqPref φ ωLink h‖ ^ 2 := by
        field_simp [h.strongConvex_pos.ne']
      rwa [heq] at hmul
    have hz_norm : ‖z t - perturbedEqPref φ ωLink h‖ ≤
        Real.sqrt ((2 / h.strongConvexModulus) *
          sublevelGap φ ωLink h K₁ (2 * K_slow * η)) := by
      calc ‖z t - perturbedEqPref φ ωLink h‖
          = Real.sqrt (‖z t - perturbedEqPref φ ωLink h‖ ^ 2) :=
              (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt ((2 / h.strongConvexModulus) *
              sublevelGap φ ωLink h K₁ (2 * K_slow * η)) := Real.sqrt_le_sqrt hsq
    have heq_flow : ‖eqFlow Q o d (z t) - perturbedEqFlow φ ωLink h‖ ≤
        ‖eqFlow Q o d‖ *
          Real.sqrt ((2 / h.strongConvexModulus) *
            sublevelGap φ ωLink h K₁ (2 * K_slow * η)) := by
      rw [perturbedEqFlow_def, ← map_sub]
      exact ((eqFlow Q o d).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hz_norm (norm_nonneg _))
    rw [deltaBar_def,
      ite_eq_right_iff.mpr fun hle ↦ (hη.not_ge hle).elim,
      ite_eq_left_iff.mpr fun hnot ↦ (hnot hη_lt).elim]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (eqFlow Q o d (z t)) _).trans
      ((add_le_add hfast heq_flow).trans_eq (add_comm _ _))
  · obtain ⟨T_b, hT_b, hbound⟩ := eventually_flowVec_le_flowUpperBound hlam htraj
    refine ⟨T_b, hT_b, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := hT_b.trans ht
    have hupper := flowUpperBound_pos φ o d lam
    have hcoord : ∀ e : Link Q,
        |flowVec φ (x t) e - perturbedEqFlow φ ωLink h e| ≤ flowUpperBound φ o d lam := fun e ↦ by
      have hy_t_nn : 0 ≤ flowVec φ (x t) e := by
        rw [flowVec_apply]; exact flowDensity_nonneg (htraj.x_nonneg ht0 e)
      have hy_t_le := hbound t ht e
      have hy_s_nn : 0 ≤ perturbedEqFlow φ ωLink h e := by
        rw [perturbedEqFlow_def]
        exact eqFlow_nonneg ((mem_pathSimplex_iff Q o d lam _).mp
          (perturbedEqPref_mem_pathSimplex hcont h)).1 e
      have hy_s_le : perturbedEqFlow φ ωLink h e ≤ flowUpperBound φ o d lam := by
        rw [perturbedEqFlow_def]
        exact (eqFlow_le_lam (perturbedEqPref_mem_pathSimplex hcont h) e).trans
          (le_flowUpperBound φ o d lam)
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hnorm_le := norm_le_sqrt_card_mul_of_abs_le
      (flowVec φ (x t) - perturbedEqFlow φ ωLink h) hupper.le hcoord
    rw [deltaBar_def,
      ite_eq_right_iff.mpr fun hle ↦ (hη.not_ge hle).elim,
      ite_eq_right_iff.mpr fun hlt ↦ (hη_lt hlt).elim]
    exact hnorm_le.trans (le_max_right _ _)

/-- **Asymptotic `limsup` closed-loop flow tracking for all `η > 0`**: under `hLip` and `hmono`,
there exists a nonnegative, monotone, vanishing function `δbar` (`Tendsto δbar (𝓝 0) (𝓝 0)`) such
that `Filter.limsup (fun t ↦ ‖flowVec φ (x t) - perturbedEqFlow φ ωLink h‖) Filter.atTop ≤ δbar η`
for every `η > 0` and every closed-loop trajectory `(x, z)`. -/
theorem limsup_norm_flowVec_sub_perturbedEqFlow_le [DecidableEq V] {o d : V}
    [IsTrafficNetwork Q o d]
    (φ ωLink : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {lam : ℝ} (hlam : 0 ≤ lam)
    (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    (hLip : IsLocallyLipschitzLink φ ωLink)
    (hmono : ∀ e, MonotoneOn (fun s ↦ latencyReal (φ e) s + ωLink e s)
      (subCapacity (linkCapacity (φ e)))) :
    ∃ δbar : ℝ → ℝ, (∀ r, 0 ≤ δbar r) ∧ Monotone δbar ∧
      Filter.Tendsto δbar (𝓝 0) (𝓝 0) ∧
      ∀ {η : ℝ}, 0 < η →
      ∀ (x₀ : EuclideanSpace ℝ (Link Q))
        (z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d))
        (x : ℝ → EuclideanSpace ℝ (Link Q))
        (z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)),
        IsClosedLoopTraj φ ωLink h η x₀ z₀ x z →
        Filter.limsup (fun t ↦ ‖flowVec φ (x t) - perturbedEqFlow φ ωLink h‖)
          Filter.atTop ≤ δbar η := by
  obtain ⟨K₁, hK₁_int, hK₁_comp, η_star, hη_pos, M_flow, hM_pos, K_slow, hK_slow_pos, hdiss⟩ :=
    exists_slowPotential_dissip_const φ ωLink hlam h hLip
  let δbar := deltaBar φ ωLink h K₁ η_star K_slow M_flow
  refine ⟨δbar, deltaBar_nonneg φ ωLink h K₁ η_star K_slow hM_pos.le,
    monotone_deltaBar h hLip.continuousOn hK₁_comp hK₁_int hK_slow_pos.le hM_pos.le,
    tendsto_deltaBar_nhds_zero h hLip.continuousOn hmono hK₁_comp hK₁_int hη_pos hM_pos.le,
    fun {η} hη x₀ z₀ x z htraj ↦ ?_⟩
  obtain ⟨T, -, hT⟩ := eventually_norm_flowVec_sub_perturbedEqFlow_le hlam hLip.continuousOn hmono
    hK₁_comp hK₁_int hK_slow_pos hdiss hη htraj
  refine Filter.limsup_le_of_le (isCoboundedUnder_le_of_le Filter.atTop fun _ ↦ norm_nonneg _) ?_
  filter_upwards [Filter.eventually_ge_atTop T] with t ht
  exact hT t ht

end DeltaBarTracking

end Papers.arxiv_1902_00946
