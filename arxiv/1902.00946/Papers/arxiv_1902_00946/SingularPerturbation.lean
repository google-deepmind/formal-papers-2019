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

public import Papers.arxiv_1902_00946.FlowUpperBound
public import Papers.arxiv_1902_00946.SubCapacityBound

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Interior Compact Trapping, Perturbation, and Fast-Scale Tracking (Lemmas 6–8)

This module formalizes eventual interior compact trapping and projected-gradient boundedness
(Lemma 6), the slow-scale Lyapunov directional perturbation bound (Lemma 7), and exponential
fast-scale equilibrium tracking on general (possibly cyclic) multigraph traffic networks as well
as acyclic networks (Lemma 8) from Giacomo Como and Rosario Maggistro, *Distributed Dynamic Pricing
of Multiscale Transportation Networks* (`arXiv:1902.00946v3`), under standard Lean axioms.

## Main declarations

* **Eventual interior compact trapping and projected-gradient bound (Lemma 6)**:
  `Papers.arxiv_1902_00946.lemma_limitesupT`.
* **Slow-scale Lyapunov directional perturbation bound (Lemma 7)**:
  `Papers.arxiv_1902_00946.lemma_gradienteWpi`.
* **Exponential fast-scale tracking and Lyapunov decay (Lemma 8)**:
  `Papers.arxiv_1902_00946.lemma_derivatatotaleW`,
  `Papers.arxiv_1902_00946.eventually_norm_flowVec_sub_eqFlow_le`,
  `Papers.arxiv_1902_00946.lemma_derivatatotaleW_acyclic`.

## Source correspondence

`tolls_TAC_rev_2_submitted_Arxiv.tex` (`arXiv:1902.00946v3`):

* Section IV, Lemma 6 (lines 1461–1472): `lemma_limitesupT`.
* Section IV, Lemma 7 (lines 1473–1497): `lemma_gradienteWpi`.
* Section IV, Lemma 8 (lines 1499–1527) and Section IV.1 (Eq. (52), lines 1615–1623):
  `lemma_derivatatotaleW`, `eventually_norm_flowVec_sub_eqFlow_le`,
  `lemma_derivatatotaleW_acyclic`.

## Formalization Notes

In `tolls_TAC_rev_2_submitted_Arxiv.tex` (`arXiv:1902.00946v3`, Section IV, Lemma 8,
lines 1519–1526), the proof invokes a uniform constant `\varsigma > 0`
satisfying `\nabla_x W(x, z)' H(y, z) \le -\varsigma V(y, z)` from Lemma 3,
which does not hold for unweighted `W` (`not_forall_gradW_x_dot_flowDrift_le_neg_pos_mul_lyapV`).
`lemma_derivatatotaleW` and `eventually_norm_flowVec_sub_eqFlow_le` establish Lemma 8 across
arbitrary (possibly cyclic) multigraph networks using the smooth state-dependent M-matrix Lyapunov
weight `cyclicLyapWeight` on the compact trapping set `K₁` from `lemma_limitesupT` (and
`lemma_derivatatotaleW_acyclic` establishes constant-weight decay via `dagWeight Q` on acyclic
networks).
-/

public section

namespace Papers.arxiv_1902_00946

open Filter Finset MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology

/-! ### 1. Inverse Flow-Density Lipschitz Bound on `[0, tildeC]` -/

section InverseFlowLipschitz

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
  [∀ u v, DecidableEq (Q u v)]

private noncomputable def maxInvFlowLip (φ : Link Q → ℝ → ℝ) {o d : V} [IsTrafficNetwork Q o d]
    {lam : ℝ} (h : AdmissiblePerturbation Q (netCap φ) o d lam) : ℝ :=
  Finset.univ.sup'
    (Finset.univ_nonempty_iff.mpr (IsTrafficNetwork.nonempty_link (o := o) (d := d)))
    fun i ↦ (derivWithin (φ i) (Set.Ici 0) (invFlowDensity (φ i) (tildeC φ h i)))⁻¹

private lemma maxInvFlowLip_pos (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {o d : V}
    [IsTrafficNetwork Q o d] {lam : ℝ} (h : AdmissiblePerturbation Q (netCap φ) o d lam) :
    0 < maxInvFlowLip φ h := by
  rw [maxInvFlowLip, Finset.lt_sup'_iff]
  obtain ⟨e₀⟩ := IsTrafficNetwork.nonempty_link (Q := Q) (o := o) (d := d)
  exact ⟨e₀, Finset.mem_univ e₀,
    inv_pos.mpr (derivWithin_pos_of_isFlowDensity
      (invFlowDensity_nonneg (tildeC_mem_subCapacity φ h e₀)))⟩

private lemma abs_density_sub_le_maxInvFlowLip {φ : Link Q → ℝ → ℝ} [∀ e, IsFlowDensity (φ e)]
    {o d : V} [IsTrafficNetwork Q o d] {lam : ℝ}
    (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    {x : EuclideanSpace ℝ (Link Q)} (hx : ∀ i, 0 ≤ x i)
    (hy_le : ∀ i, flowVec φ x i ≤ tildeC φ h i)
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz_nn : ∀ γ, 0 ≤ z γ)
    (hz_le : ∀ i, eqFlow Q o d z i ≤ overlineC φ h i) (i : Link Q) :
    |x i - eqDensity φ o d z i| ≤ maxInvFlowLip φ h * |flowVec φ x i - eqFlow Q o d z i| := by
  have hc := tildeC_mem_subCapacity φ h i
  have hlip := lipschitzOnWith_invFlowDensity_Icc hc
  have hy_mem : flowVec φ x i ∈ Set.Icc 0 (tildeC φ h i) :=
    ⟨by rw [flowVec_apply]; exact flowDensity_nonneg (hx i), hy_le i⟩
  have hz_mem : eqFlow Q o d z i ∈ Set.Icc 0 (tildeC φ h i) :=
    ⟨eqFlow_nonneg hz_nn i, (hz_le i).trans (overlineC_lt_tildeC φ h i).le⟩
  have hd := hlip.dist_le_mul (flowVec φ x i) hy_mem (eqFlow Q o d z i) hz_mem
  have hinv_nn :
      0 ≤ (derivWithin (φ i) (Set.Ici 0) (invFlowDensity (φ i) (tildeC φ h i)))⁻¹ :=
    (inv_pos.mpr (derivWithin_pos_of_isFlowDensity (invFlowDensity_nonneg hc))).le
  have h1 : invFlowDensity (φ i) (flowVec φ x i) = x i := by
    rw [flowVec_apply, invFlowDensity_apply_flow (hx i)]
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hinv_nn, h1, ← eqDensity_apply] at hd
  exact hd.trans (mul_le_mul_of_nonneg_right
    (Finset.le_sup'
      (fun j ↦ (derivWithin (φ j) (Set.Ici 0) (invFlowDensity (φ j) (tildeC φ h j)))⁻¹)
      (Finset.mem_univ i)) (abs_nonneg _))

end InverseFlowLipschitz

/-! ### 2. Interior Compact Trapping, Perturbation, and Fast-Scale Tracking (Lemmas 6–8) -/

section DomainTrappingAndTracking

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [DecidableEq V]
  [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]

/-- **Lemma 6 (label: `limitesupT`, eventual interior compact trapping and projected-gradient
bound)**: for `0 ≤ lam` and continuous sub-capacity link tolls `ωLink`, there exist a compact
subset `K₁ ⊆ h.intDom`, `η₁_star > 0`, and `K_grad > 0` (all independent of `η`, `x₀`, `z₀`) such
that for every `0 < η < η₁_star` and every closed-loop trajectory `(x, z)`, after some `t₂ ≥ 0`
one has `lyapW ≤ 1`, `flowVec ≤ tildeC`, `eqFlow ≤ overlineC`, `z t ∈ K₁`, and
`‖h.projGrad (z t)‖ ≤ K_grad` for all `t ≥ t₂`. -/
theorem lemma_limitesupT {o d : V} [IsTrafficNetwork Q o d]
    (φ ωLink : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {lam : ℝ} (hlam : 0 ≤ lam)
    (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    (hω : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e)))) :
    ∃ K₁ ⊆ h.intDom, IsCompact K₁ ∧
      ∃ η₁_star > (0 : ℝ), ∃ K_grad > (0 : ℝ),
        ∀ {η : ℝ}, 0 < η → η < η₁_star →
        ∀ (x₀ : EuclideanSpace ℝ (Link Q))
          (z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d))
          (x : ℝ → EuclideanSpace ℝ (Link Q))
          (z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)),
          IsClosedLoopTraj φ ωLink h η x₀ z₀ x z →
          ∃ t₂ ≥ (0 : ℝ), ∀ t ≥ t₂,
            lyapW φ o d (x t) (z t) ≤ 1 ∧
              (∀ e, flowVec φ (x t) e ≤ tildeC φ h e) ∧
              (∀ e, eqFlow Q o d (z t) e ≤ overlineC φ h e) ∧
              z t ∈ K₁ ∧ ‖h.projGrad (z t)‖ ≤ K_grad := by
  let Box : Set (EuclideanSpace ℝ (Link Q)) := {y | ∀ e, y e ∈ Set.Icc 0 (tildeC φ h e)}
  have hBox_closed : IsClosed Box := by
    have heq : Box =
        ⋂ e : Link Q, (EuclideanSpace.proj (𝕜 := ℝ) e) ⁻¹' Set.Icc 0 (tildeC φ h e) := by
      ext y; simp [Box]
    rw [heq]
    exact isClosed_iInter fun e ↦ isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) e).continuous
  have hBox_bdd : Bornology.IsBounded Box :=
    isBounded_iff_forall_norm_le.mpr ⟨∑ e : Link Q, tildeC φ h e, fun y hy ↦
      (norm_le_sum_abs_eucl y).trans <| Finset.sum_le_sum fun e _ ↦ by
        rw [abs_of_nonneg (hy e).1]; exact (hy e).2⟩
  have hBox_comp : IsCompact Box :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨hBox_closed, hBox_bdd⟩
  have hBox_feas : Box ⊆ feasibleFlows (netCap φ) := fun y hy ↦
    (mem_feasibleFlows_netCap_iff φ y).mpr fun e ↦
      mem_subCapacity.mpr ⟨(hy e).1, (ENNReal.ofReal_le_ofReal (hy e).2).trans_lt
        (mem_subCapacity.mp (tildeC_mem_subCapacity φ h e)).2⟩
  have hpol_cont : ContinuousOn (decentralizedPolicy ωLink) (feasibleFlows (netCap φ)) := by
    have hc : ContinuousOn (fun y : EuclideanSpace ℝ (Link Q) ↦
        WithLp.toLp 2 fun e ↦ ωLink e (y e)) (feasibleFlows (netCap φ)) :=
      (PiLp.continuous_toLp 2 (fun _ : Link Q ↦ ℝ)).comp_continuousOn
        (continuousOn_pi.mpr fun e ↦ (hω e).comp (EuclideanSpace.proj e).continuous.continuousOn
          fun y hy ↦ (mem_feasibleFlows_netCap_iff φ y).mp hy e)
    exact hc.congr fun y _ ↦ decentralizedPolicy_def ωLink y
  have hcost_cont : ContinuousOn
      (fun y ↦ latencyVec φ y + decentralizedPolicy ωLink y) Box :=
    ((continuousOn_latencyVec φ).mono hBox_feas).add (hpol_cont.mono hBox_feas)
  obtain ⟨S_max, hS_max⟩ := hBox_comp.exists_bound_of_continuousOn hcost_cont
  let R_F : ℝ := ‖pathCost Q o d‖ * max S_max 0
  obtain ⟨K_F, hKF_int, hKF_comp, hKF_conv, hKF_sub⟩ :=
    h.exists_compact_convex_sublevel_projGrad R_F
  obtain ⟨U', hU'_open, hint'⟩ := h.exists_isOpen_inter_sum_eq
  have hKF_U' : K_F ⊆ U' := fun z hz ↦ by have hz' := hKF_int hz; rw [hint'] at hz'; exact hz'.1
  obtain ⟨δ_K, hδ_pos, hcthick_U'⟩ := hKF_comp.exists_cthickening_subset_open hU'_open hKF_U'
  let K₁ : Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :=
    Metric.cthickening δ_K K_F ∩ pathSimplex Q o d lam
  have hK₁_int : K₁ ⊆ h.intDom := fun z ⟨hz_th, hz_sim⟩ ↦ by
    rw [hint']
    exact ⟨hcthick_U' hz_th, ((mem_pathSimplex_iff Q o d lam z).mp hz_sim).2⟩
  have hK₁_comp : IsCompact K₁ :=
    (isCompact_pathSimplex Q o d lam).of_isClosed_subset
      (Metric.isClosed_cthickening.inter (isClosed_pathSimplex Q o d lam))
      Set.inter_subset_right
  obtain ⟨C_grad, hC_grad⟩ :=
    hK₁_comp.exists_bound_of_continuousOn (h.continuousOn_projGrad.mono hK₁_int)
  let K_grad : ℝ := max C_grad 1
  obtain ⟨D_sim, hD_sim⟩ := Metric.isBounded_iff.mp (isBounded_pathSimplex Q o d lam)
  let D_max : ℝ := max D_sim 1
  have hD_pos : 0 < D_max := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨η₁_star, hη₁_pos, hlim5⟩ := lemma_limitatezzay φ hlam h
  refine ⟨K₁, hK₁_int, hK₁_comp, η₁_star, hη₁_pos, K_grad,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun {η} hη hη_lt x₀ z₀ x z htraj ↦ ?_⟩
  obtain ⟨t₀, ht₀_nn, ht₀_b⟩ := lemma_limitatezzafpi φ hlam hη h
  have ht₀_z := ht₀_b ωLink x₀ z₀ x z htraj
  obtain ⟨t₁, ht₁_ge, ht₁_b⟩ := hlim5 hη hη_lt ht₀_nn ωLink x₀ z₀ x z htraj ht₀_z
  have ht₁_nn : 0 ≤ t₁ := ht₀_nn.trans ht₁_ge
  let t₂ : ℝ := t₁ + max 1 (η⁻¹ * Real.log (2 * D_max / δ_K))
  have ht₂_gt : t₁ < t₂ := by
    have : (1 : ℝ) ≤ max 1 (η⁻¹ * Real.log (2 * D_max / δ_K)) := le_max_left _ _
    dsimp [t₂]; linarith
  refine ⟨t₂, ht₁_nn.trans ht₂_gt.le, fun t ht ↦ ?_⟩
  have ht_t1 : t₁ < t := ht₂_gt.trans_le ht
  have ht_t0 : t₀ ≤ t := ht₁_ge.trans ht_t1.le
  obtain ⟨hWt, hyt⟩ := ht₁_b t ht_t1.le
  refine ⟨hWt, hyt, ht₀_z t ht_t0, ?_⟩
  let F_s : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d) := fun s ↦
    perturbedBR h (latencyVec φ (flowVec φ (x s))) (decentralizedPolicy ωLink (flowVec φ (x s)))
  have hF_KF : ∀ s ∈ Set.Icc t₁ t, F_s s ∈ K_F := fun s hs ↦ by
    apply hKF_sub; refine ⟨perturbedBR_mem_intDom h _ _, ?_⟩
    have hy_box : flowVec φ (x s) ∈ Box := fun e ↦ ⟨by
      rw [flowVec_apply]; exact flowDensity_nonneg (htraj.x_nonneg (ht₁_nn.trans hs.1) e),
      (ht₁_b s hs.1).2 e⟩
    rw [projGrad_perturbedBR, norm_neg]
    exact (norm_simplexProj_le _ _).trans (((pathCost Q o d).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((hS_max _ hy_box).trans (le_max_left _ _)) (norm_nonneg _)))
  let w_exp : ℝ → ℝ := fun s ↦ η * Real.exp (η * (s - t₁))
  have hw_cont : ContinuousOn w_exp (Set.Icc t₁ t) :=
    continuousOn_const.mul ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn)
  have hw_int : (∫ s in t₁..t, w_exp s) = Real.exp (η * (t - t₁)) - 1 := by
    dsimp [w_exp]
    rw [intervalIntegral.integral_const_mul, intervalIntegral_exp_mul_sub hη.ne',
      mul_inv_cancel_left₀ hη.ne']
  have hW_pos : 0 < ∫ s in t₁..t, w_exp s := by
    rw [hw_int, sub_pos, Real.one_lt_exp_iff]; exact mul_pos hη (sub_pos.mpr ht_t1)
  have hF_cont : ContinuousOn F_s (Set.Icc t₁ t) :=
    (htraj.continuousOn_perturbedBR hω).mono fun _ (hs : _ ∈ Set.Icc t₁ t) ↦ ht₁_nn.trans hs.1
  let Δ_t := (∫ s in t₁..t, w_exp s)⁻¹ • ∫ s in t₁..t, w_exp s • F_s s
  have hΔ_KF : Δ_t ∈ K_F := weighted_average_mem_of_convex_isClosed hKF_conv hKF_comp.isClosed
    ht_t1.le hw_cont (fun _ _ ↦ mul_nonneg hη.le (Real.exp_pos _).le) hW_pos hF_cont hF_KF
  have hvoc := htraj.variation_of_constants hω ht₁_nn ht_t1.le
  have hzt_eq : z t - Δ_t = Real.exp (- η * (t - t₁)) • (z t₁ - Δ_t) := by
    have hmul : (Real.exp (η * (t - t₁)) - 1) • Δ_t = ∫ s in t₁..t, w_exp s • F_s s := by
      dsimp [Δ_t]; rw [hw_int, smul_smul, mul_inv_cancel₀ (hw_int ▸ hW_pos.ne'), one_smul]
    have h1 : Real.exp (η * (t - t₁)) • (z t - Δ_t) = z t₁ - Δ_t := by
      rw [smul_sub, sub_eq_iff_eq_add]
      have hvoc' : Real.exp (η * (t - t₁)) • z t =
          z t₁ + (Real.exp (η * (t - t₁)) - 1) • Δ_t := by
        rw [hmul, ← hvoc]; abel
      rw [hvoc', sub_smul, one_smul]; abel
    have h2 := congrArg (fun v ↦ Real.exp (- η * (t - t₁)) • v) h1
    simpa only [smul_smul, ← Real.exp_add,
      show - η * (t - t₁) + η * (t - t₁) = 0 by ring, Real.exp_zero, one_smul] using h2
  have hdist_lt : dist (z t) Δ_t < δ_K := by
    rw [dist_eq_norm, hzt_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hnorm_le : ‖z t₁ - Δ_t‖ ≤ D_max := by
      rw [← dist_eq_norm]
      have hΔ_sim : Δ_t ∈ pathSimplex Q o d lam :=
        h.dom_subset_pathSimplex (h.intDom_subset_dom (hKF_int hΔ_KF))
      exact (hD_sim (htraj.z_mem_pathSimplex ht₁_nn) hΔ_sim).trans (le_max_left _ _)
    have ht_log : η⁻¹ * Real.log (2 * D_max / δ_K) ≤ t - t₁ := by
      have : max 1 (η⁻¹ * Real.log (2 * D_max / δ_K)) ≤ t - t₁ := by dsimp [t₂] at ht; linarith
      exact (le_max_right _ _).trans this
    have hη_log : Real.log (2 * D_max / δ_K) ≤ η * (t - t₁) := by
      have hm := mul_le_mul_of_nonneg_left ht_log hη.le
      rwa [mul_inv_cancel_left₀ hη.ne'] at hm
    have hneg_log : - η * (t - t₁) ≤ Real.log (δ_K / (2 * D_max)) := by
      rw [Real.log_div hδ_pos.ne' (by positivity),
        Real.log_div (by positivity) hδ_pos.ne'] at *
      linarith
    have hexp_le : Real.exp (- η * (t - t₁)) ≤ δ_K / (2 * D_max) :=
      (Real.exp_le_exp.mpr hneg_log).trans_eq (Real.exp_log (by positivity))
    calc Real.exp (- η * (t - t₁)) * ‖z t₁ - Δ_t‖
        ≤ (δ_K / (2 * D_max)) * D_max :=
          mul_le_mul hexp_le hnorm_le (norm_nonneg _) (by positivity)
      _ = δ_K / 2 := by field_simp
      _ < δ_K := half_lt_self hδ_pos
  have hz_K₁ : z t ∈ K₁ :=
    ⟨Metric.thickening_subset_cthickening δ_K K_F
      (Metric.mem_thickening_iff.mpr ⟨Δ_t, hΔ_KF, hdist_lt⟩),
      htraj.z_mem_pathSimplex (ht₀_nn.trans ht_t0)⟩
  exact ⟨hz_K₁, (hC_grad (z t) hz_K₁).trans (le_max_left _ _)⟩

/-- **Lemma 7 (label: `gradienteWpi`, slow-scale Lyapunov directional perturbation bound)**: there
exists `ℓ > 0` (independent of `η`, `ωLink`, `x₀`, `z₀`) such that along any closed-loop
trajectory `(x, z)` satisfying `eqFlow Q o d (z t) e ≤ overlineC φ h e` for `t ≥ t₀`, the
path-preference pairing with the perturbed best-response drift is at most `2 * lam * ℓ * |Link Q|`.
-/
theorem lemma_gradienteWpi {o d : V} [IsTrafficNetwork Q o d]
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {lam : ℝ}
    (h : AdmissiblePerturbation Q (netCap φ) o d lam) :
    ∃ ℓ > (0 : ℝ), ∀ {η t₀ : ℝ}, 0 ≤ t₀ →
      ∀ (ωLink : Link Q → ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Link Q))
        (z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d))
        (x : ℝ → EuclideanSpace ℝ (Link Q))
        (z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)),
        IsClosedLoopTraj φ ωLink h η x₀ z₀ x z →
        (∀ t ≥ t₀, ∀ e : Link Q, eqFlow Q o d (z t) e ≤ overlineC φ h e) →
        ∀ t ≥ t₀,
          ∑ i : Link Q,
            (- Real.sign (x t i - eqDensity φ o d (z t) i) *
              (derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d (z t) i))⁻¹ *
              eqFlow Q o d (perturbedBR h (latencyVec φ (flowVec φ (x t)))
                (decentralizedPolicy ωLink (flowVec φ (x t))) - z t) i) ≤
            2 * lam * ℓ * (Fintype.card (Link Q) : ℝ) := by
  refine ⟨maxInvDerivEq φ h, maxInvDerivEq_pos φ h,
    fun {η t₀} ht₀ ωLink x₀ z₀ x z htraj ht₀_b t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := ht₀.trans ht
  have hz_feas : z t ∈ feasiblePathPrefs Q (fun e ↦ linkCapacity (φ e)) o d lam := by
    simpa [netCap_def] using htraj.z_mem_feasiblePathPrefs ht0
  have hF_sim := h.dom_subset_pathSimplex (perturbedBR_mem_dom h
    (latencyVec φ (flowVec φ (x t))) (decentralizedPolicy ωLink (flowVec φ (x t))))
  have hsum_abs := sum_weight_inv_derivWithin_abs_eqFlow_sub_le (w := fun _ ↦ 1)
    (fun _ ↦ zero_le_one) hF_sim hz_feas fun i ↦
      inv_derivWithin_le_maxInvDerivEq h (fun γ ↦ (htraj.z_pos ht0 γ).le) (ht₀_b t ht) i
  simp only [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum_abs
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans hsum_abs
  have hinv_nn : 0 ≤ (derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d (z t) i))⁻¹ :=
    (inv_pos.mpr (derivWithin_pos_of_isFlowDensity (eqDensity_nonneg hz_feas i))).le
  rw [← Real.sign_neg, mul_comm (Real.sign _) _, mul_assoc]
  exact mul_le_mul_of_nonneg_left (sign_mul_le_abs' _ _) hinv_nn

private lemma weightedLyapW_exp_decay_on_Icc {o d : V} [IsTrafficNetwork Q o d]
    {φ ωLink : Link Q → ℝ → ℝ} [∀ e, IsFlowDensity (φ e)] {lam η : ℝ} (hη : 0 < η)
    {h : AdmissiblePerturbation Q (netCap φ) o d lam}
    {x₀ : EuclideanSpace ℝ (Link Q)} {z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    {x : ℝ → EuclideanSpace ℝ (Link Q)} {z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (htraj : IsClosedLoopTraj φ ωLink h η x₀ z₀ x z)
    {u t W_max κ_w α : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) (hW_pos : 0 < W_max) (hα : 0 < α)
    (hrate : α + κ_w ≤ (W_max * maxInvFlowLip φ h)⁻¹)
    {w w' : Link Q → ℝ → ℝ}
    (hw_b : ∀ i, ∀ s ∈ Set.Icc u t, 1 ≤ w i s ∧ w i s ≤ W_max)
    (hw'_bdd : ∀ i, ∃ C, ∀ s ∈ Set.Icc u t, |w' i s| ≤ C)
    (hw_d : ∀ i, ∀ s ∈ Set.Icc u t, HasDerivWithinAt (w i) (w' i s) (Set.Icc u t) s)
    (hw'_le : ∀ i, ∀ s ∈ Set.Ioo u t, w' i s ≤ κ_w * w i s)
    (hmargin : ∀ s ∈ Set.Ioo u t, ∀ j : Link Q,
      1 ≤ w j s - ∑ i ∈ outLinks Q j.2.1, localChoice Q o d (z s) i * w i s)
    (hflow_b : ∀ s ∈ Set.Icc u t, ∀ e,
      flowVec φ (x s) e ≤ tildeC φ h e ∧ eqFlow Q o d (z s) e ≤ overlineC φ h e) :
    let C_rate :=
      (2 * lam * maxInvDerivEq φ h * (Fintype.card (Link Q) : ℝ) * W_max + 1) / α;
    weightedLyapW (fun i ↦ w i t) φ o d (x t) (z t) ≤
      C_rate * η + Real.exp (- α * (t - u)) *
        (weightedLyapW (fun i ↦ w i u) φ o d (x u) (z u) - C_rate * η) := by
  intro C_rate
  rcases eq_or_lt_of_le hut with rfl | hlt
  · simp
  · let F_br : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d) := fun s ↦
      perturbedBR h (latencyVec φ (flowVec φ (x s)))
        (decentralizedPolicy ωLink (flowVec φ (x s)))
    let z' : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d) := fun s ↦ η • (F_br s - z s)
    let x' : ℝ → EuclideanSpace ℝ (Link Q) := fun s ↦ flowDrift Q o d lam (flowVec φ (x s)) (z s)
    let u_vec : Link Q → ℝ → ℝ := fun i s ↦ x s i - eqDensity φ o d (z s) i
    let u' : Link Q → ℝ → ℝ := fun i s ↦ x' s i -
      (derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d (z s) i))⁻¹ * eqFlow Q o d (z' s) i
    let m_fn : Link Q → ℝ → ℝ := fun i s ↦ Real.exp (α * (s - u)) * w i s
    let m'_fn : Link Q → ℝ → ℝ := fun i s ↦ Real.exp (α * (s - u)) * (α * w i s + w' i s)
    have hcoord : ∀ i : Link Q,
        m_fn i t * |u_vec i t| - m_fn i u * |u_vec i u| =
          (∫ s in u..t, (m'_fn i s * |u_vec i s| +
            m_fn i s * Real.sign (u_vec i s) * u' i s)) ∧
          IntervalIntegrable
            (fun s ↦ m'_fn i s * |u_vec i s| + m_fn i s * Real.sign (u_vec i s) * u' i s)
            volume u t := fun i ↦ by
      obtain ⟨hu_d, hu_b⟩ := u_vec_hasDeriv_and_bdd (ωLink := ωLink) htraj hu hut
        (fun s hs e ↦ (hflow_b s hs e).2) i
      obtain ⟨Cw', hCw'⟩ := hw'_bdd i
      have hm_b : ∃ C, ∀ s ∈ Set.Icc u t, |m'_fn i s| ≤ C :=
        ⟨Real.exp (α * (t - u)) * (α * W_max + max Cw' 0), fun s hs ↦ by
          dsimp [m'_fn]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          refine mul_le_mul
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hα.le)) ?_
            (abs_nonneg _) (Real.exp_pos _).le
          exact (abs_add_le _ _).trans (add_le_add
            (by rw [abs_of_nonneg (mul_nonneg hα.le (zero_le_one.trans (hw_b i s hs).1))]
                exact mul_le_mul_of_nonneg_left (hw_b i s hs).2 hα.le)
            ((hCw' s hs).trans (le_max_left _ _)))⟩
      have hm_d : ∀ s ∈ Set.Icc u t, HasDerivWithinAt (m_fn i) (m'_fn i s) (Set.Icc u t) s :=
        fun s hs ↦ (((hasDerivAt_exp_mul_sub α u s).hasDerivWithinAt).mul (hw_d i s hs)).congr_deriv
          (by dsimp [m'_fn]; ring)
      exact mul_abs_sub_eq_integral hut
        (fun s hs ↦ mul_nonneg (Real.exp_pos _).le (zero_le_one.trans (hw_b i s hs).1))
        hm_b hm_d hu_b hu_d
    have hsum_eq : Real.exp (α * (t - u)) * weightedLyapW (fun i ↦ w i t) φ o d (x t) (z t) -
          weightedLyapW (fun i ↦ w i u) φ o d (x u) (z u) =
        ∫ s in u..t, ∑ i : Link Q,
          (m'_fn i s * |u_vec i s| + m_fn i s * Real.sign (u_vec i s) * u' i s) := by
      rw [weightedLyapW_def, weightedLyapW_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
      have h1 : (∑ i : Link Q, (Real.exp (α * (t - u)) * (w i t * |u_vec i t|) -
            w i u * |u_vec i u|)) =
          ∑ i : Link Q, (m_fn i t * |u_vec i t| - m_fn i u * |u_vec i u|) :=
        Finset.sum_congr rfl fun i _ ↦ by dsimp [m_fn]; simp [mul_assoc]
      exact h1.trans ((Finset.sum_congr rfl fun i _ ↦ (hcoord i).1).trans
        (intervalIntegral.integral_finsetSum fun i _ ↦ (hcoord i).2).symm)
    let R_pert := 2 * lam * maxInvDerivEq φ h * (Fintype.card (Link Q) : ℝ) * W_max + 1
    have hR_int : IntervalIntegrable (fun s ↦ Real.exp (α * (s - u)) * (R_pert * η)) volume u t :=
      ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).mul
        continuous_const).intervalIntegrable (μ := volume) u t
    have hmono := integral_mono_Ioo hlt.le
      (intervalIntegrable_finsetSum' Finset.univ fun i _ ↦ (hcoord i).2) hR_int fun s hs ↦ by
        have hs_Icc := Set.Ioo_subset_Icc_self hs
        have hs0 : 0 ≤ s := hu.trans hs.1.le
        have hz_feas : z s ∈ feasiblePathPrefs Q (fun e ↦ linkCapacity (φ e)) o d lam := by
          simpa [netCap_def] using htraj.z_mem_feasiblePathPrefs hs0
        let w_s : Link Q → ℝ := fun i ↦ w i s
        have hw_nn : ∀ i, 0 ≤ w_s i := fun i ↦ zero_le_one.trans (hw_b i s hs_Icc).1
        have hsplit : (∑ i : Link Q,
              (m'_fn i s * |u_vec i s| + m_fn i s * Real.sign (u_vec i s) * u' i s)) =
            Real.exp (α * (s - u)) *
              ((∑ i : Link Q, (α * w_s i + w' i s) * |u_vec i s|) +
                gradWeightedWXDot w_s φ o d (x s) (x' s) (z s) +
                ∑ i : Link Q, (- Real.sign (u_vec i s)) *
                  (w_s i * (derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d (z s) i))⁻¹ *
                    eqFlow Q o d (z' s) i)) := by
          rw [gradWeightedW_x_dot_def, mul_add, mul_add,
            Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by dsimp [m'_fn, m_fn, w_s, u']; ring
        rw [hsplit]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have hdiss : gradWeightedWXDot w_s φ o d (x s) (x' s) (z s) ≤
            - lyapV Q o d (flowVec φ (x s)) (z s) := by
          dsimp [x']; rw [flowVec_def]
          exact gradWeightedW_x_dot_flowDrift_le_neg_lyapV hw_nn (htraj.x_nonneg hs0) hz_feas
            (hmargin s hs)
        have hW_le_V : weightedLyapW w_s φ o d (x s) (z s) ≤
            (W_max * maxInvFlowLip φ h) * lyapV Q o d (flowVec φ (x s)) (z s) := by
          calc weightedLyapW w_s φ o d (x s) (z s)
              ≤ W_max * lyapW φ o d (x s) (z s) :=
                weightedLyapW_le_mul_lyapW (fun i ↦ (hw_b i s hs_Icc).2) φ o d (x s) (z s)
            _ ≤ W_max * (maxInvFlowLip φ h * lyapV Q o d (flowVec φ (x s)) (z s)) := by
                refine mul_le_mul_of_nonneg_left ?_ hW_pos.le
                rw [lyapW_def, lyapV_def, Finset.mul_sum]
                exact Finset.sum_le_sum fun i _ ↦
                  abs_density_sub_le_maxInvFlowLip h (htraj.x_nonneg hs0)
                    (fun e ↦ (hflow_b s hs_Icc e).1) (fun γ ↦ (htraj.z_pos hs0 γ).le)
                    (fun e ↦ (hflow_b s hs_Icc e).2) i
            _ = (W_max * maxInvFlowLip φ h) * lyapV Q o d (flowVec φ (x s)) (z s) :=
                (mul_assoc _ _ _).symm
        have hWL_pos : 0 < W_max * maxInvFlowLip φ h := mul_pos hW_pos (maxInvFlowLip_pos φ h)
        have hV_ge : (W_max * maxInvFlowLip φ h)⁻¹ * weightedLyapW w_s φ o d (x s) (z s) ≤
            lyapV Q o d (flowVec φ (x s)) (z s) := by
          have hm := mul_le_mul_of_nonneg_left hW_le_V (inv_pos.mpr hWL_pos).le
          rwa [inv_mul_cancel_left₀ hWL_pos.ne'] at hm
        have hgrowth_w : (∑ i : Link Q, (α * w_s i + w' i s) * |u_vec i s|) ≤
            (W_max * maxInvFlowLip φ h)⁻¹ * weightedLyapW w_s φ o d (x s) (z s) := by
          calc (∑ i : Link Q, _) ≤ ∑ i : Link Q, ((α + κ_w) * w_s i) * |u_vec i s| :=
                Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
                  (by linarith [hw'_le i s hs]) (abs_nonneg _)
            _ = (α + κ_w) * weightedLyapW w_s φ o d (x s) (z s) := by
                rw [weightedLyapW_def, Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring
            _ ≤ (W_max * maxInvFlowLip φ h)⁻¹ * weightedLyapW w_s φ o d (x s) (z s) :=
                mul_le_mul_of_nonneg_right hrate (weightedLyapW_nonneg hw_nn φ o d (x s) (z s))
        have hpert_w : (∑ i : Link Q, (- Real.sign (u_vec i s)) *
              (w_s i * (derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d (z s) i))⁻¹ *
                eqFlow Q o d (z' s) i)) ≤ R_pert * η := by
          have hF_sim := h.dom_subset_pathSimplex
            (perturbedBR_mem_dom h (latencyVec φ (flowVec φ (x s)))
              (decentralizedPolicy ωLink (flowVec φ (x s))))
          have hsum_F := sum_weight_inv_derivWithin_abs_eqFlow_sub_le hw_nn hF_sim hz_feas fun i ↦
            inv_derivWithin_le_maxInvDerivEq h (fun γ ↦ (htraj.z_pos hs0 γ).le)
              (fun e ↦ (hflow_b s hs_Icc e).2) i
          have hsum_w : ∑ i : Link Q, w_s i ≤ (Fintype.card (Link Q) : ℝ) * W_max :=
            (Finset.sum_le_sum fun i _ ↦ (hw_b i s hs_Icc).2).trans_eq
              (by simp [Finset.sum_const, nsmul_eq_mul])
          have hlam_nn : 0 ≤ lam := ((mem_pathSimplex_iff Q o d lam _).mp hF_sim).2 ▸
            Finset.sum_nonneg fun γ _ ↦ ((mem_pathSimplex_iff Q o d lam _).mp hF_sim).1 γ
          have h1 : (∑ i : Link Q, (- Real.sign (u_vec i s)) *
                (w_s i * (derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d (z s) i))⁻¹ *
                  eqFlow Q o d (z' s) i)) ≤
              η * ∑ i : Link Q, w_s i *
                (derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d (z s) i))⁻¹ *
                |eqFlow Q o d (F_br s - z s) i| := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hinv_nn : 0 ≤ (derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d (z s) i))⁻¹ :=
              (inv_pos.mpr (derivWithin_pos_of_isFlowDensity (eqDensity_nonneg hz_feas i))).le
            dsimp [z']; rw [map_smul, PiLp.smul_apply, smul_eq_mul, ← Real.sign_neg]
            have heq : Real.sign (- u_vec i s) *
                (w_s i * (derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d (z s) i))⁻¹ *
                  (η * eqFlow Q o d (F_br s - z s) i)) =
                (η * w_s i * (derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d (z s) i))⁻¹) *
                  (Real.sign (- u_vec i s) * eqFlow Q o d (F_br s - z s) i) := by ring
            rw [heq]
            exact (mul_le_mul_of_nonneg_left (sign_mul_le_abs' _ _)
              (mul_nonneg (mul_nonneg hη.le (hw_nn i)) hinv_nn)).trans_eq (by ring)
          have h2 : η * (2 * lam * maxInvDerivEq φ h * ∑ i : Link Q, w_s i) ≤ R_pert * η := by
            have := mul_le_mul_of_nonneg_left hsum_w
              (mul_nonneg (mul_nonneg zero_le_two hlam_nn) (maxInvDerivEq_pos φ h).le)
            dsimp [R_pert]; nlinarith
          exact h1.trans ((mul_le_mul_of_nonneg_left hsum_F hη.le).trans h2)
        linarith
    rw [← hsum_eq, intervalIntegral.integral_mul_const,
      intervalIntegral_exp_mul_sub hα.ne'] at hmono
    have hC_eq : α⁻¹ * (Real.exp (α * (t - u)) - 1) * (R_pert * η) =
        C_rate * η * (Real.exp (α * (t - u)) - 1) := by dsimp [C_rate, R_pert]; field_simp
    rw [hC_eq] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (Real.exp_pos (- α * (t - u))).le
    have hexp1 : Real.exp (- α * (t - u)) * Real.exp (α * (t - u)) = 1 := by
      rw [← Real.exp_add, show - α * (t - u) + α * (t - u) = 0 by ring, Real.exp_zero]
    have hlhs : Real.exp (- α * (t - u)) *
        (Real.exp (α * (t - u)) * weightedLyapW (fun i ↦ w i t) φ o d (x t) (z t) -
          weightedLyapW (fun i ↦ w i u) φ o d (x u) (z u)) =
        weightedLyapW (fun i ↦ w i t) φ o d (x t) (z t) -
          Real.exp (- α * (t - u)) * weightedLyapW (fun i ↦ w i u) φ o d (x u) (z u) := by
      rw [mul_sub, ← mul_assoc, hexp1, one_mul]
    have hrhs : Real.exp (- α * (t - u)) *
        (C_rate * η * (Real.exp (α * (t - u)) - 1)) =
        C_rate * η - Real.exp (- α * (t - u)) * (C_rate * η) := by
      have : Real.exp (- α * (t - u)) * (C_rate * η * (Real.exp (α * (t - u)) - 1)) =
          (C_rate * η) * (Real.exp (- α * (t - u)) * Real.exp (α * (t - u)) -
            Real.exp (- α * (t - u))) := by ring
      rw [this, hexp1]; ring
    rw [hlhs, hrhs] at hmul; linarith

/-- **Lemma 8 (label: `derivatatotaleW`, exponential fast-scale Lyapunov decay on general cyclic
multigraphs)**: for `0 ≤ lam` and continuous sub-capacity link tolls `ωLink`, there exist a
compact subset `K₁ ⊆ h.intDom` and positive constants `η_star`, `K_grad`, `α`, `C_cyc` (all
independent of `η`, `x₀`, `z₀`) such that for every `0 < η < η_star` and every closed-loop
trajectory `(x, z)`, after some `t₂ ≥ 0` the weighted Lyapunov function `W_cyc(t)` decays
exponentially to an `O(η)` neighborhood. -/
theorem lemma_derivatatotaleW {o d : V} [IsTrafficNetwork Q o d]
    (φ ωLink : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {lam : ℝ} (hlam : 0 ≤ lam)
    (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    (hω : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e)))) :
    ∃ K₁ ⊆ h.intDom, IsCompact K₁ ∧
      ∃ η_star > (0 : ℝ), ∃ K_grad > (0 : ℝ), ∃ α > (0 : ℝ), ∃ C_cyc > (0 : ℝ),
        ∀ {η : ℝ}, 0 < η → η < η_star →
        ∀ (x₀ : EuclideanSpace ℝ (Link Q))
          (z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d))
          (x : ℝ → EuclideanSpace ℝ (Link Q))
          (z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)),
          IsClosedLoopTraj φ ωLink h η x₀ z₀ x z →
          ∃ t₂ ≥ (0 : ℝ), ∀ t ≥ t₂,
            z t ∈ K₁ ∧ ‖h.projGrad (z t)‖ ≤ K_grad ∧
              (∀ e, flowVec φ (x t) e ≤ tildeC φ h e) ∧
              (∀ e, eqFlow Q o d (z t) e ≤ overlineC φ h e) ∧
              weightedLyapW (cyclicLyapWeight Q o d (z t)) φ o d (x t) (z t) ≤
                C_cyc * η + Real.exp (- α * (t - t₂)) *
                  (weightedLyapW (cyclicLyapWeight Q o d (z t₂)) φ o d (x t₂) (z t₂) -
                    C_cyc * η) ∧
              lyapW φ o d (x t) (z t) ≤
                C_cyc * η + Real.exp (- α * (t - t₂)) *
                  (cyclicLyapBound Q * lyapW φ o d (x t₂) (z t₂)) := by
  obtain ⟨K₁, hK₁_int, hK₁_comp, η₁_star, hη₁_pos, K_grad, hKg_pos, hlim6⟩ :=
    lemma_limitesupT φ ωLink hlam h hω
  have hK₁_pos : K₁ ⊆ {z | ∀ γ, 0 < z γ} := fun z hz ↦
    ((mem_openPathPrefs_iff Q (netCap φ) o d lam z).mp (h.intDom_subset_open (hK₁_int hz))).2
  obtain ⟨L_w, hL_w⟩ := exists_lipschitzOnWith_cyclicLyapWeight_of_isCompact o d hK₁_comp hK₁_pos
  let B_cyc := cyclicLyapBound Q
  have hB_cyc_pos : 0 < B_cyc := by
    dsimp only [B_cyc]; rw [cyclicLyapBound_def]
    have hE_pos : (0 : ℝ) < Fintype.card (Link Q) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (IsTrafficNetwork.nonempty_link (o := o) (d := d)))
    have hM_pos : (0 : ℝ) < (max (Fintype.card V) (Fintype.card (Link Q)) : ℝ) :=
      (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨o⟩)).trans_le
        (le_max_left (Fintype.card V : ℝ) (Fintype.card (Link Q) : ℝ))
    positivity
  let L_inv := maxInvFlowLip φ h
  have hL_inv_pos : 0 < L_inv := maxInvFlowLip_pos φ h
  let α : ℝ := (2 * B_cyc * L_inv)⁻¹
  have hα_pos : 0 < α := by dsimp [α]; positivity
  let C_cyc : ℝ := (2 * lam * maxInvDerivEq φ h * (Fintype.card (Link Q) : ℝ) * B_cyc + 1) / α
  have hC_pos : 0 < C_cyc := by
    have := maxInvDerivEq_pos φ h
    dsimp [C_cyc]; positivity
  let η_star : ℝ := min η₁_star (1 / (8 * (lam + 1) * ((L_w : ℝ) + 1) * B_cyc * L_inv))
  have hη_star_pos : 0 < η_star := lt_min hη₁_pos (by positivity)
  refine ⟨K₁, hK₁_int, hK₁_comp, η_star, hη_star_pos, K_grad, hKg_pos, α, hα_pos, C_cyc, hC_pos,
    fun {η} hη hη_lt x₀ z₀ x z htraj ↦ ?_⟩
  obtain ⟨t₂, ht₂_nn, ht₂_b⟩ := hlim6 hη (hη_lt.trans_le (min_le_left _ _)) x₀ z₀ x z htraj
  refine ⟨t₂, ht₂_nn, fun t ht ↦ ?_⟩
  obtain ⟨_, hyt, hzt_ov, hzK₁, hgrad_t⟩ := ht₂_b t ht
  let z' : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d) := fun s ↦
    η • (perturbedBR h (latencyVec φ (flowVec φ (x s)))
      (decentralizedPolicy ωLink (flowVec φ (x s))) - z s)
  let w_fn : Link Q → ℝ → ℝ := fun i s ↦ cyclicLyapWeight Q o d (z s) i
  let w'_fn : Link Q → ℝ → ℝ := fun i s ↦
    (fderiv ℝ (fun w ↦ cyclicLyapWeight Q o d w i) (z s)) (z' s)
  have hnorm_z' : ∀ s ≥ 0, ‖z' s‖ ≤ 2 * lam * η := fun s hs ↦ by
    dsimp [z']; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hη.le
    have hF_sim := h.dom_subset_pathSimplex
      (perturbedBR_mem_dom h (latencyVec φ (flowVec φ (x s)))
        (decentralizedPolicy ωLink (flowVec φ (x s))))
    have hz_sim := htraj.z_mem_pathSimplex hs
    obtain ⟨hF_nn, hF_sum⟩ := (mem_pathSimplex_iff Q o d lam _).mp hF_sim
    obtain ⟨hz_nn, hz_sum⟩ := (mem_pathSimplex_iff Q o d lam _).mp hz_sim
    refine (norm_le_sum_abs_eucl _).trans ?_
    calc (∑ γ, |perturbedBR h (latencyVec φ (flowVec φ (x s)))
            (decentralizedPolicy ωLink (flowVec φ (x s))) γ - z s γ|)
        ≤ ∑ γ, (perturbedBR h (latencyVec φ (flowVec φ (x s)))
            (decentralizedPolicy ωLink (flowVec φ (x s))) γ + z s γ) :=
          Finset.sum_le_sum fun γ _ ↦ by
            simpa only [PiLp.sub_apply] using
              abs_sub_le_iff.mpr ⟨by linarith [hz_nn γ], by linarith [hF_nn γ]⟩
      _ = 2 * lam := by rw [Finset.sum_add_distrib, hF_sum, hz_sum]; ring
  have hw_deriv : ∀ i : Link Q, ∀ s ∈ Set.Icc t₂ t,
      HasDerivWithinAt (w_fn i) (w'_fn i s) (Set.Icc t₂ t) s := fun i s hs ↦ by
    have hs0 : 0 ≤ s := ht₂_nn.trans hs.1
    have hfd : HasFDerivAt (fun w ↦ cyclicLyapWeight Q o d w i)
        (fderiv ℝ (fun w ↦ cyclicLyapWeight Q o d w i) (z s)) (z s) :=
      (((contDiffOn_cyclicLyapWeight o d i).differentiableOn (by simp)) (z s)
        (htraj.z_pos hs0)).differentiableAt
        ((isOpen_posPathPrefs Q o d).mem_nhds (htraj.z_pos hs0)) |>.hasFDerivAt
    exact hfd.comp_hasDerivWithinAt s (htraj.hasDerivWithinAt_Icc ht₂_nn hs).2
  have hw'_bdd : ∀ i : Link Q, ∃ C, ∀ s ∈ Set.Icc t₂ t, |w'_fn i s| ≤ C := fun i ↦ by
    have hfd_cont : ContinuousOn
        (fun s ↦ ‖fderiv ℝ (fun w ↦ cyclicLyapWeight Q o d w i) (z s)‖) (Set.Icc t₂ t) :=
      continuous_norm.comp_continuousOn
        (((contDiffOn_cyclicLyapWeight o d i).continuousOn_fderiv_of_isOpen
          (isOpen_posPathPrefs Q o d) (by simp)).comp
          (htraj.continuousOn_z.mono fun _ (hs : _ ∈ Set.Icc t₂ t) ↦ ht₂_nn.trans hs.1)
          fun _ (hs : _ ∈ Set.Icc t₂ t) ↦ htraj.z_pos (ht₂_nn.trans hs.1))
    obtain ⟨Cf, hCf⟩ := isCompact_Icc.exists_bound_of_continuousOn hfd_cont
    exact ⟨max Cf 0 * (2 * lam * η), fun s hs ↦ by
      have hcf_s : ‖fderiv ℝ (fun w ↦ cyclicLyapWeight Q o d w i) (z s)‖ ≤ Cf := by
        simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hCf s hs
      exact (Real.norm_eq_abs _ ▸ (fderiv ℝ (fun w ↦ cyclicLyapWeight Q o d w i) (z s)).le_opNorm
        (z' s)).trans
        (mul_le_mul (hcf_s.trans (le_max_left _ _))
          (hnorm_z' s (ht₂_nn.trans hs.1)) (norm_nonneg _) (le_max_right _ _))⟩
  have hw'_lip : ∀ i : Link Q, ∀ s ∈ Set.Ioo t₂ t,
      w'_fn i s ≤ (4 * B_cyc * L_inv)⁻¹ * w_fn i s := by
    intro i s hs
    have hs0 : 0 < s := lt_of_le_of_lt ht₂_nn hs.1
    have hdz : HasDerivAt z (z' s) s := htraj.hasDerivAt_z hs0
    have hdw : HasDerivAt (w_fn i) (w'_fn i s) s :=
      (hw_deriv i s (Set.Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have ht_w : Tendsto (fun r ↦ |slope (w_fn i) s r|) (𝓝[≠] s) (𝓝 |w'_fn i s|) :=
      continuous_abs.continuousAt.tendsto.comp (hasDerivAt_iff_tendsto_slope.mp hdw)
    have ht_z : Tendsto (fun r ↦ (L_w : ℝ) * ‖slope z s r‖) (𝓝[≠] s)
        (𝓝 ((L_w : ℝ) * ‖z' s‖)) :=
      (continuous_const.mul continuous_norm).continuousAt.tendsto.comp
        (hasDerivAt_iff_tendsto_slope.mp hdz)
    have hev : ∀ᶠ r in 𝓝[≠] s, |slope (w_fn i) s r| ≤ (L_w : ℝ) * ‖slope z s r‖ := by
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hs.1 hs.2)] with r hr
      have hrK₁ : z r ∈ K₁ := (ht₂_b r hr.1.le).2.2.2.1
      have hsK₁ : z s ∈ K₁ := (ht₂_b s hs.1.le).2.2.2.1
      have hd := (hL_w i).dist_le_mul (z r) hrK₁ (z s) hsK₁
      rw [Real.dist_eq, dist_eq_norm] at hd
      simp_rw [slope_def_field, slope_def_module, abs_div, norm_smul, Real.norm_eq_abs, abs_inv,
        div_eq_inv_mul]
      rw [mul_left_comm (L_w : ℝ) |r - s|⁻¹ ‖z r - z s‖]
      exact mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr (abs_nonneg _))
    have habs_le : |w'_fn i s| ≤ (L_w : ℝ) * ‖z' s‖ := le_of_tendsto_of_tendsto ht_w ht_z hev
    have hη_w : 2 * lam * (L_w : ℝ) * η ≤ (4 * B_cyc * L_inv)⁻¹ := by
      have hmul := (lt_div_iff₀ (show 0 < 8 * (lam + 1) * ((L_w : ℝ) + 1) * B_cyc * L_inv by
        positivity)).mp (hη_lt.trans_le (min_le_right _ _))
      have h1 : 2 * lam * (L_w : ℝ) * η ≤ 2 * (lam + 1) * ((L_w : ℝ) + 1) * η := by
        nlinarith [NNReal.coe_nonneg L_w]
      have h2 : 2 * (lam + 1) * ((L_w : ℝ) + 1) * η < (4 * B_cyc * L_inv)⁻¹ := by
        rw [show (4 * B_cyc * L_inv)⁻¹ = 1 / (4 * B_cyc * L_inv) by ring,
          lt_div_iff₀ (by positivity)]
        linarith
      exact h1.trans h2.le
    have hw_ge1 : 1 ≤ w_fn i s :=
      ((cyclicLyapWeight_spec (htraj.z_mem_pathSimplex hs0.le)).1 i).1
    calc w'_fn i s ≤ |w'_fn i s| := le_abs_self _
      _ ≤ (L_w : ℝ) * (2 * lam * η) :=
          habs_le.trans (mul_le_mul_of_nonneg_left (hnorm_z' s hs0.le) (NNReal.coe_nonneg L_w))
      _ = (2 * lam * (L_w : ℝ) * η) * 1 := by ring
      _ ≤ (4 * B_cyc * L_inv)⁻¹ * w_fn i s :=
          mul_le_mul hη_w hw_ge1 zero_le_one (by positivity)
  have hW_decay := weightedLyapW_exp_decay_on_Icc hη htraj ht₂_nn ht hB_cyc_pos hα_pos
    (by dsimp [α]
        have : (2 * B_cyc * L_inv)⁻¹ + (4 * B_cyc * L_inv)⁻¹ =
            (3 / 4) * (B_cyc * L_inv)⁻¹ := by field_simp; ring
        linarith [inv_pos.mpr (mul_pos hB_cyc_pos hL_inv_pos)])
    (fun i s hs ↦ (cyclicLyapWeight_spec (htraj.z_mem_pathSimplex (ht₂_nn.trans hs.1))).1 i)
    hw'_bdd hw_deriv hw'_lip
    (fun s hs j ↦ (cyclicLyapWeight_spec (htraj.z_mem_pathSimplex (ht₂_nn.trans hs.1.le))).2 j)
    fun s hs e ↦ ⟨(ht₂_b s hs.1).2.1 e, (ht₂_b s hs.1).2.2.1 e⟩
  have hlyap_decay : lyapW φ o d (x t) (z t) ≤
      C_cyc * η + Real.exp (- α * (t - t₂)) * (B_cyc * lyapW φ o d (x t₂) (z t₂)) := by
    have hlow := lyapW_le_weightedLyapW
      (fun i ↦ ((cyclicLyapWeight_spec (htraj.z_mem_pathSimplex (ht₂_nn.trans ht))).1 i).1)
      φ o d (x t) (z t)
    have hhigh := weightedLyapW_le_mul_lyapW
      (fun i ↦ ((cyclicLyapWeight_spec (htraj.z_mem_pathSimplex ht₂_nn)).1 i).2)
      φ o d (x t₂) (z t₂)
    dsimp only [w_fn] at hW_decay
    dsimp only [B_cyc] at hhigh ⊢
    change lyapW φ o d (x t) (z t) ≤
      weightedLyapW (cyclicLyapWeight Q o d (z t)) φ o d (x t) (z t) at hlow
    change weightedLyapW (cyclicLyapWeight Q o d (z t₂)) φ o d (x t₂) (z t₂) ≤
      cyclicLyapBound Q * lyapW φ o d (x t₂) (z t₂) at hhigh
    change weightedLyapW (cyclicLyapWeight Q o d (z t)) φ o d (x t) (z t) ≤
      C_cyc * η + Real.exp (- α * (t - t₂)) *
        (weightedLyapW (cyclicLyapWeight Q o d (z t₂)) φ o d (x t₂) (z t₂) - C_cyc * η)
      at hW_decay
    have hdrop_c : weightedLyapW (cyclicLyapWeight Q o d (z t₂)) φ o d (x t₂) (z t₂) - C_cyc * η ≤
        cyclicLyapBound Q * lyapW φ o d (x t₂) (z t₂) := by
      linarith [hhigh, mul_nonneg hC_pos.le hη.le]
    exact hlow.trans (hW_decay.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdrop_c (Real.exp_pos _).le)))
  exact ⟨hzK₁, hgrad_t, hyt, hzt_ov, hW_decay, hlyap_decay⟩

/-- **Eventual `O(η)` Euclidean flow-tracking bound**: on any (possibly cyclic) multigraph traffic
network with `0 ≤ lam` and continuous sub-capacity link tolls `ωLink`, there exist a compact subset
`K₁ ⊆ h.intDom` and positive constants `η_star`, `K_grad`, `M_flow` (all independent of `η`, `x₀`,
`z₀`) such that for every `0 < η < η_star` and every closed-loop trajectory `(x, z)`, after some
`t₃ ≥ 0` one has `‖flowVec φ (x t) - eqFlow Q o d (z t)‖ ≤ M_flow * η` alongside interior compact
trapping and sub-capacity flow bounds. -/
theorem eventually_norm_flowVec_sub_eqFlow_le {o d : V} [IsTrafficNetwork Q o d]
    (φ ωLink : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {lam : ℝ} (hlam : 0 ≤ lam)
    (h : AdmissiblePerturbation Q (netCap φ) o d lam)
    (hω : ∀ e, ContinuousOn (ωLink e) (subCapacity (linkCapacity (φ e)))) :
    ∃ K₁ ⊆ h.intDom, IsCompact K₁ ∧
      ∃ η_star > (0 : ℝ), ∃ K_grad > (0 : ℝ), ∃ M_flow > (0 : ℝ),
        ∀ {η : ℝ}, 0 < η → η < η_star →
        ∀ (x₀ : EuclideanSpace ℝ (Link Q))
          (z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d))
          (x : ℝ → EuclideanSpace ℝ (Link Q))
          (z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)),
          IsClosedLoopTraj φ ωLink h η x₀ z₀ x z →
          ∃ t₃ ≥ (0 : ℝ), ∀ t ≥ t₃,
            z t ∈ K₁ ∧ ‖h.projGrad (z t)‖ ≤ K_grad ∧
              (∀ e, flowVec φ (x t) e ≤ tildeC φ h e) ∧
              (∀ e, eqFlow Q o d (z t) e ≤ overlineC φ h e) ∧
              ‖flowVec φ (x t) - eqFlow Q o d (z t)‖ ≤ M_flow * η := by
  obtain ⟨K₁, hK₁_int, hK₁_comp, η_star, hη_pos, K_grad, hKg_pos, α, hα_pos, C_cyc, hC_pos,
    hlem8⟩ := lemma_derivatatotaleW φ ωLink hlam h hω
  let L₀ := maxZeroSlope φ o d
  have hL₀_pos : 0 < L₀ := maxZeroSlope_pos φ o d
  let M_flow : ℝ := L₀ * (C_cyc + 1)
  refine ⟨K₁, hK₁_int, hK₁_comp, η_star, hη_pos, K_grad, hKg_pos, M_flow, by positivity,
    fun {η} hη hη_lt x₀ z₀ x z htraj ↦ ?_⟩
  obtain ⟨t₂, ht₂_nn, ht₂_b⟩ := hlem8 hη hη_lt x₀ z₀ x z htraj
  let B_init : ℝ := max (cyclicLyapBound Q * lyapW φ o d (x t₂) (z t₂)) 1
  have hB_init_pos : 0 < B_init := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let t₃ : ℝ := t₂ + max 0 (α⁻¹ * Real.log (B_init / η))
  have ht₃_ge : t₂ ≤ t₃ := le_add_of_nonneg_right (le_max_left _ _)
  refine ⟨t₃, ht₂_nn.trans ht₃_ge, fun t ht ↦ ?_⟩
  have ht_t2 : t₂ ≤ t := ht₃_ge.trans ht
  have ht0 : 0 ≤ t := ht₂_nn.trans ht_t2
  obtain ⟨hzK₁, hgrad_t, hyt, hzt_ov, -, hlyap_t⟩ := ht₂_b t ht_t2
  refine ⟨hzK₁, hgrad_t, hyt, hzt_ov, ?_⟩
  have hexp_eta : Real.exp (- α * (t - t₂)) * (cyclicLyapBound Q * lyapW φ o d (x t₂) (z t₂)) ≤
      η := by
    have ht_log : α⁻¹ * Real.log (B_init / η) ≤ t - t₂ := by
      have : max 0 (α⁻¹ * Real.log (B_init / η)) ≤ t - t₂ := by dsimp [t₃] at ht; linarith
      exact (le_max_right _ _).trans this
    have hα_log : Real.log (B_init / η) ≤ α * (t - t₂) := by
      have hm := mul_le_mul_of_nonneg_left ht_log hα_pos.le
      rwa [mul_inv_cancel_left₀ hα_pos.ne'] at hm
    have hneg_log : - α * (t - t₂) ≤ Real.log (η / B_init) := by
      rw [Real.log_div hB_init_pos.ne' hη.ne', Real.log_div hη.ne' hB_init_pos.ne'] at *
      linarith
    have hexp_le : Real.exp (- α * (t - t₂)) ≤ η / B_init :=
      (Real.exp_le_exp.mpr hneg_log).trans_eq (Real.exp_log (div_pos hη hB_init_pos))
    calc Real.exp (- α * (t - t₂)) * (cyclicLyapBound Q * lyapW φ o d (x t₂) (z t₂))
        ≤ Real.exp (- α * (t - t₂)) * B_init :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ (η / B_init) * B_init := mul_le_mul_of_nonneg_right hexp_le hB_init_pos.le
      _ = η := div_mul_cancel₀ η hB_init_pos.ne'
  have hW_eta : lyapW φ o d (x t) (z t) ≤ (C_cyc + 1) * η := by linarith
  have hz_feas : z t ∈ feasiblePathPrefs Q (fun e ↦ linkCapacity (φ e)) o d lam := by
    simpa [netCap_def] using htraj.z_mem_feasiblePathPrefs ht0
  calc ‖flowVec φ (x t) - eqFlow Q o d (z t)‖
      ≤ ∑ i : Link Q, |flowVec φ (x t) i - eqFlow Q o d (z t) i| := by
        simpa only [PiLp.sub_apply] using
          norm_le_sum_abs_eucl (flowVec φ (x t) - eqFlow Q o d (z t))
    _ ≤ L₀ * lyapW φ o d (x t) (z t) := by
        rw [lyapW_def, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [flowVec_apply, ← flow_eqDensity_eq_eqFlow hz_feas i]
        exact abs_flow_sub_le_maxZeroSlope o d (htraj.x_nonneg ht0 i)
          (eqDensity_nonneg hz_feas i) i
    _ ≤ L₀ * ((C_cyc + 1) * η) := mul_le_mul_of_nonneg_left hW_eta hL₀_pos.le
    _ = M_flow * η := by dsimp [M_flow]; ring

/-- **Lemma 8 (label: `derivatatotaleW`, constant-weight exponential Lyapunov decay on acyclic
traffic networks)**: under `[IsAcyclicNetwork Q]` and `0 ≤ lam`, `weightedLyapW (dagWeight Q)`
decays exponentially on `[t₁, ∞)` for `0 < η < η₁_star` without requiring continuity of `ωLink`.
-/
theorem lemma_derivatatotaleW_acyclic {o d : V} [IsTrafficNetwork Q o d] [IsAcyclicNetwork Q]
    (φ : Link Q → ℝ → ℝ) [∀ e, IsFlowDensity (φ e)] {lam : ℝ} (hlam : 0 ≤ lam)
    (h : AdmissiblePerturbation Q (netCap φ) o d lam) :
    ∃ η₁_star > (0 : ℝ), ∃ α_dag > (0 : ℝ), ∃ C_dag > (0 : ℝ),
      ∀ {η : ℝ}, 0 < η → η < η₁_star →
      ∀ {t₀ : ℝ}, 0 ≤ t₀ →
      ∀ (ωLink : Link Q → ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Link Q))
        (z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Q o d))
        (x : ℝ → EuclideanSpace ℝ (Link Q))
        (z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)),
        IsClosedLoopTraj φ ωLink h η x₀ z₀ x z →
        (∀ t ≥ t₀, ∀ e : Link Q, eqFlow Q o d (z t) e ≤ overlineC φ h e) →
        ∃ t₁ ≥ t₀, ∀ t ≥ t₁,
          (∀ e, flowVec φ (x t) e ≤ tildeC φ h e) ∧
            weightedLyapW (dagWeight Q) φ o d (x t) (z t) ≤
              C_dag * η + Real.exp (- α_dag * (t - t₁)) *
                (weightedLyapW (dagWeight Q) φ o d (x t₁) (z t₁) - C_dag * η) := by
  obtain ⟨η₁_star, hη₁_pos, hlim5⟩ := lemma_limitatezzay φ hlam h
  let W_dag : ℝ := (Fintype.card V : ℝ) + 1
  have hW_pos : 0 < W_dag := by dsimp [W_dag]; positivity
  let α_dag : ℝ := (W_dag * maxInvFlowLip φ h)⁻¹
  have hα_pos : 0 < α_dag := inv_pos.mpr (mul_pos hW_pos (maxInvFlowLip_pos φ h))
  let C_dag : ℝ := (2 * lam * maxInvDerivEq φ h * (Fintype.card (Link Q) : ℝ) * W_dag + 1) / α_dag
  have hC_pos : 0 < C_dag := by have := maxInvDerivEq_pos φ h; dsimp [C_dag]; positivity
  refine ⟨η₁_star, hη₁_pos, α_dag, hα_pos, C_dag, hC_pos,
    fun {η} hη hη_lt {t₀} ht₀ ωLink x₀ z₀ x z htraj ht₀_b ↦ ?_⟩
  obtain ⟨t₁, ht₁_ge, ht₁_b⟩ := hlim5 hη hη_lt ht₀ ωLink x₀ z₀ x z htraj ht₀_b
  refine ⟨t₁, ht₁_ge, fun t ht ↦ ⟨(ht₁_b t ht).2, ?_⟩⟩
  exact weightedLyapW_exp_decay_on_Icc hη htraj (ht₀.trans ht₁_ge) ht hW_pos hα_pos
    (by dsimp [α_dag]; rw [add_zero])
    (fun i _ _ ↦ ⟨one_le_dagWeight i, dagWeight_le_card_add_one i⟩)
    (fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩)
    (fun i s _ ↦ hasDerivWithinAt_const s _ (dagWeight Q i))
    (fun _ _ _ ↦ by simp)
    (fun s hs j ↦ one_le_dagWeight_sub_sum_outLinks
      (fun γ ↦ (htraj.z_pos ((ht₀.trans ht₁_ge).trans hs.1.le) γ).le) j)
    fun s hs e ↦ ⟨(ht₁_b s hs.1).2 e, ht₀_b s (ht₁_ge.trans hs.1) e⟩

end DomainTrappingAndTracking

end Papers.arxiv_1902_00946
