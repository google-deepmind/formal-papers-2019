module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nicholas M. Boffi and Jean-Jacques E. Slotine, "Implicit Regularization and Momentum Algorithms in
Nonlinearly Parameterized Adaptive Control and Prediction", arXiv:1912.13154v7 (v7),
https://arxiv.org/abs/1912.13154; Neural Computation (2021) 33(3):590-673,
DOI: 10.1162/neco_a_01360 (https://doi.org/10.1162/neco_a_01360). Copyright (c) 2019-2023 Nicholas
M. Boffi and Jean-Jacques E. Slotine, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties per Section 5
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/


public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_1912_13154.BregmanAdaptation
import Papers.arxiv_1912_13154.SlidingFilter
import Papers.arxiv_1912_13154.VelocityGradient

/-!
# Euclidean and Non-Euclidean Velocity Gradient Algorithms with Momentum

This module formalizes Section 6.1 (Assumptions 6.1–6.2, Propositions 6.1–6.2, proofs in
Appendices F.8–F.9) and Section 8 (Assumptions 8.1–8.2, Propositions 8.1–8.2, proofs in Appendices
F.15–F.16) of Boffi and Slotine, *Implicit Regularization and Momentum Algorithms in Nonlinearly
Parameterized Adaptive Control and Prediction* (`arXiv:1912.13154v7`), verified under standard Lean
axioms:

1. **Euclidean local and integral velocity gradient algorithms with momentum (Section 6.1,
   Propositions 6.1–6.2)**: local convergence under Assumption 6.1, maximal-interval bound on
   `[0, T_x)` without assuming bounded `x`, and global convergence on `[0, ∞)` under Assumption 6.2.
2. **Non-Euclidean local and integral velocity gradient algorithms with momentum (Section 8,
   Propositions 8.1–8.2)**: mirror-descent velocity gradient momentum laws under convex radially
   coercive Bregman potentials `ψ`, proving both maximal-interval bounds and global convergence.

All declarations live in `namespace Papers.arxiv_1912_13154`.

## Main declarations

- `local_velocityGradient_momentum_convergence`: Euclidean local velocity gradient with momentum
  (Proposition 6.1).
- `integral_velocityGradient_momentum_bound`, `integral_velocityGradient_momentum_convergence`:
  Euclidean integral velocity gradient with momentum (Proposition 6.2).
- `local_velocityGradient_naturalMomentum_convergence`: non-Euclidean local velocity gradient with
  momentum (Proposition 8.1).
- `integral_velocityGradient_naturalMomentum_bound`,
  `integral_velocityGradient_naturalMomentum_convergence`: non-Euclidean integral velocity gradient
  with momentum (Proposition 8.2).

## Source correspondence

All references are to `arXiv:1912.13154v7`:
- Section 6.1 & Appendices F.8–F.9 (Assumptions 6.1–6.2, Propositions 6.1–6.2):
  `local_velocityGradient_momentum_convergence`, `integral_velocityGradient_momentum_bound`,
  `integral_velocityGradient_momentum_convergence`.
- Section 8 & Appendices F.15–F.16 (Assumptions 8.1–8.2, Propositions 8.1–8.2):
  `local_velocityGradient_naturalMomentum_convergence`,
  `integral_velocityGradient_naturalMomentum_bound`,
  `integral_velocityGradient_naturalMomentum_convergence`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_1912_13154

/-! ### 1. Analytical Helpers for Momentum Velocity Gradient Laws -/

section Helpers

private lemma convex_tangent_le_of_hasGradientAt_mvg {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {h : E → ℝ} {y g : E} (hconv : ConvexOn ℝ Set.univ h)
    (hgrad : HasGradientAt h g y) (x : E) :
    h y - ⟪y - x, g⟫ ≤ h x := by
  have hsc : StrongConvexOn Set.univ (0 : ℝ) h := by simpa [strongConvexOn_zero] using hconv
  have hb := bregmanDivergence_ge_strongConvex hsc hgrad.differentiableAt x
  rw [hgrad.hasFDerivAt.bregmanDivergence_eq x, InnerProductSpace.toDual_apply_apply] at hb
  have hneg : ⟪g, x - y⟫ = -⟪y - x, g⟫ := by
    rw [real_inner_comm, ← neg_sub y x, inner_neg_left]
  linarith

private lemma uniformContinuousOn_comp_ball_time_mvg {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ → ℝ} {z z' : ℝ → E} {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hF_uc : ∀ R ≥ (0 : ℝ),
      UniformContinuousOn (Function.uncurry F) (Metric.closedBall 0 R ×ˢ Ici (0 : ℝ)))
    (hz_bd : ∀ t ≥ (0 : ℝ), ‖z t‖ ≤ B)
    (hz_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt z (z' t) t) (hz'_bd : ∀ t ≥ (0 : ℝ), ‖z' t‖ ≤ M) :
    UniformContinuousOn (fun t ↦ F (z t) t) (Ici (0 : ℝ)) := by
  have hz_uc := uniformContinuousOn_of_hasDerivAt_norm_le hM hz_deriv hz'_bd
  have hpair_uc : UniformContinuousOn (fun t ↦ (z t, t)) (Ici (0 : ℝ)) :=
    UniformContinuousOn.of_restrict
      (hz_uc.restrict.prodMk uniformContinuous_id.uniformContinuousOn.restrict)
  exact (hF_uc B hB).comp hpair_uc fun t ht ↦
    ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hz_bd t ht, ht⟩

private lemma uniformContinuousOn_comp_two_balls_uc_mvg {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {F : E₁ → E₂ → ℝ → ℝ} {z₁ : ℝ → E₁} {z₂ : ℝ → E₂} {B : ℝ} (hB : 0 ≤ B)
    (hF_uc : ∀ R ≥ (0 : ℝ),
      UniformContinuousOn (fun q : E₁ × E₂ × ℝ ↦ F q.1 q.2.1 q.2.2)
        (Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R ×ˢ Ici (0 : ℝ)))
    (hz₁_bd : ∀ t ≥ (0 : ℝ), ‖z₁ t‖ ≤ B) (hz₂_bd : ∀ t ≥ (0 : ℝ), ‖z₂ t‖ ≤ B)
    (hz₁_uc : UniformContinuousOn z₁ (Ici (0 : ℝ)))
    (hz₂_uc : UniformContinuousOn z₂ (Ici (0 : ℝ))) :
    UniformContinuousOn (fun t ↦ F (z₁ t) (z₂ t) t) (Ici (0 : ℝ)) := by
  have h23_uc : UniformContinuousOn (fun t ↦ (z₂ t, t)) (Ici (0 : ℝ)) :=
    UniformContinuousOn.of_restrict
      (hz₂_uc.restrict.prodMk uniformContinuous_id.uniformContinuousOn.restrict)
  have h123_uc : UniformContinuousOn (fun t ↦ (z₁ t, (z₂ t, t))) (Ici (0 : ℝ)) :=
    UniformContinuousOn.of_restrict (hz₁_uc.restrict.prodMk h23_uc.restrict)
  exact (hF_uc B hB).comp h123_uc fun t ht ↦
    ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hz₁_bd t ht,
     by simpa [Metric.mem_closedBall, dist_zero_right] using hz₂_bd t ht, ht⟩

private lemma continuousOn_comp_two_balls_time_mvg {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {F : E₁ → E₂ → ℝ → ℝ} {z₁ : ℝ → E₁} {z₂ : ℝ → E₂} {B₁ : ℝ} (hB₁ : 0 ≤ B₁)
    (hF_uc : ∀ R ≥ (0 : ℝ),
      UniformContinuousOn (fun q : E₁ × E₂ × ℝ ↦ F q.1 q.2.1 q.2.2)
        (Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R ×ˢ Ici (0 : ℝ)))
    (hz₁_bd : ∀ t ≥ (0 : ℝ), ‖z₁ t‖ ≤ B₁)
    (hz₁_cont : ContinuousOn z₁ (Ici (0 : ℝ))) (hz₂_cont : ContinuousOn z₂ (Ici (0 : ℝ))) :
    ContinuousOn (fun t ↦ F (z₁ t) (z₂ t) t) (Ici (0 : ℝ)) := by
  intro t ht
  set B₀ := max B₁ (‖z₂ t‖ + 1)
  have hcont_ball := (hF_uc B₀ (le_max_of_le_left hB₁)).continuousOn
  have hmem : ∀ᶠ τ in 𝓝[Ici (0 : ℝ)] t,
      (z₁ τ, z₂ τ, τ) ∈ Metric.closedBall 0 B₀ ×ˢ Metric.closedBall 0 B₀ ×ˢ Ici (0 : ℝ) := by
    have hz₂_ball : ∀ᶠ τ in 𝓝[Ici (0 : ℝ)] t, dist (z₂ τ) (z₂ t) < 1 :=
      (hz₂_cont t ht).eventually (Metric.ball_mem_nhds _ zero_lt_one)
    filter_upwards [hz₂_ball, self_mem_nhdsWithin] with τ hτ_ball hτ_nn
    refine ⟨?_, ?_, hτ_nn⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact (hz₁_bd τ hτ_nn).trans (le_max_left _ _)
    · rw [Metric.mem_closedBall, dist_zero_right]
      rw [dist_eq_norm] at hτ_ball
      have htri : ‖z₂ τ‖ ≤ ‖z₂ τ - z₂ t‖ + ‖z₂ t‖ := by
        simpa [sub_add_cancel] using norm_add_le (z₂ τ - z₂ t) (z₂ t)
      exact (by linarith : ‖z₂ τ‖ ≤ ‖z₂ t‖ + 1).trans (le_max_right _ _)
  have hmap := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((hz₁_cont t ht).prodMk ((hz₂_cont t ht).prodMk continuousWithinAt_id)) hmem
  have ht_mem : (z₁ t, z₂ t, t) ∈
      Metric.closedBall 0 B₀ ×ˢ Metric.closedBall 0 B₀ ×ˢ Ici (0 : ℝ) :=
    ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact (hz₁_bd t ht).trans (le_max_left _ _),
     by rw [Metric.mem_closedBall, dist_zero_right]
        exact (by linarith : ‖z₂ t‖ ≤ ‖z₂ t‖ + 1).trans (le_max_right _ _), ht⟩
  exact (hcont_ball (z₁ t, z₂ t, t) ht_mem).tendsto.comp hmap

private lemma tendsto_zero_of_nonneg_integrableOn_of_deriv_le {f f' : ℝ → ℝ} {M : ℝ}
    (hf_nn : ∀ t ≥ (0 : ℝ), 0 ≤ f t) (hf_int : IntegrableOn f (Ici (0 : ℝ)) volume)
    (hf_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt f (f' t) t) (hf'_le : ∀ t ≥ (0 : ℝ), f' t ≤ M) :
    Tendsto f atTop (𝓝 0) := by
  have htail : Tendsto (fun n : ℕ ↦ ∫ τ in Ici (n : ℝ), f τ) atTop (𝓝 0) := by
    have h1 := tendsto_setIntegral_of_antitone (fun _ ↦ measurableSet_Ici)
      (fun i j hij ↦ Ici_subset_Ici.mpr (Nat.cast_le.mpr hij)) ⟨0, by simpa using hf_int⟩
    have hemp : (⋂ n : ℕ, Ici (n : ℝ)) = ∅ := by
      ext τ; simp only [mem_iInter, mem_Ici, mem_empty_iff_false, iff_false, not_forall, not_le]
      exact exists_nat_gt τ
    simpa [hemp] using h1
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M₁ := max M 1
  have hM₁ : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  set δ := ε / (2 * M₁)
  have hδ : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htail ((ε / 2) * δ) (by positivity)
  refine ⟨(N : ℝ) + δ, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) N]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf_nn t ht0)]
  by_contra hnot; push Not at hnot
  set a := t - δ
  have haN : (N : ℝ) ≤ a := by dsimp [a]; linarith
  have ha0 : 0 ≤ a := (Nat.cast_nonneg N).trans haN
  have hat : a ≤ t := by dsimp [a]; linarith
  have hlb : ∀ τ ∈ Icc a t, ε / 2 ≤ f τ := fun τ hτ ↦ by
    rcases eq_or_lt_of_le hτ.2 with rfl | hτt
    · linarith
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hτt
        (fun u hu ↦ (hf_deriv u (ha0.trans (hτ.1.trans hu.1))).continuousAt.continuousWithinAt)
        (fun u hu ↦ hf_deriv u (ha0.trans (hτ.1.trans hu.1.le)))
      have hfc : f' c ≤ M₁ := (hf'_le c (ha0.trans (hτ.1.trans hc.1.le))).trans (le_max_left M 1)
      have hdiff : f t - f τ ≤ M₁ * (t - τ) := by
        rw [hslope, div_le_iff₀ (sub_pos.mpr hτt)] at hfc; linarith
      have hstep : M₁ * (t - τ) ≤ ε / 2 := by
        have hle : t - τ ≤ δ := by dsimp [a] at hτ; linarith [hτ.1]
        have hmul := mul_le_mul_of_nonneg_left hle hM₁.le
        have heq : M₁ * δ = ε / 2 := by dsimp [δ]; field_simp [hM₁.ne']
        linarith
      linarith
  have hsub : Ioc a t ⊆ Ici (N : ℝ) := fun τ hτ ↦ haN.trans hτ.1.le
  have hN_int : IntegrableOn f (Ici (N : ℝ)) volume :=
    hf_int.mono_set (Ici_subset_Ici.mpr (Nat.cast_nonneg N))
  have h1 : (ε / 2) * δ ≤ ∫ τ in a..t, f τ := by
    have hconst : ∫ _ in a..t, (ε / 2) = (ε / 2) * δ := by
      simp [intervalIntegral.integral_const, smul_eq_mul, a]; ring
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hat intervalIntegrable_const
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hat).mpr (hN_int.mono_set hsub)) hlb
  have h2 : ∫ τ in a..t, f τ ≤ ∫ τ in Ici (N : ℝ), f τ := by
    rw [intervalIntegral.integral_of_le hat]
    exact setIntegral_mono_set hN_int
      (ae_restrict_of_forall_mem measurableSet_Ici
        fun τ hτ ↦ hf_nn τ ((Nat.cast_nonneg N).trans hτ))
      hsub.eventuallySubset
  have h3 := hN N le_rfl
  have h4 : 0 ≤ ∫ τ in Ici (N : ℝ), f τ :=
    setIntegral_nonneg measurableSet_Ici fun τ hτ ↦ hf_nn τ ((Nat.cast_nonneg N).trans hτ)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h4] at h3
  linarith

private lemma uniformContinuousOn_Ici_of_tendsto_zero {E : Type*} [NormedAddCommGroup E]
    {w : ℝ → E} (hw_cont : ContinuousOn w (Ici (0 : ℝ))) (hw_lim : Tendsto w atTop (𝓝 0)) :
    UniformContinuousOn w (Ici (0 : ℝ)) := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hw_lim (ε / 2) (half_pos hε)
  set T := max T₀ 0
  have huc_comp := isCompact_Icc.uniformContinuousOn_of_continuous
    (hw_cont.mono (fun t (ht : t ∈ Icc (0 : ℝ) (T + 1)) ↦ ht.1))
  obtain ⟨δ₁, hδ₁, hcomp⟩ := Metric.uniformContinuousOn_iff.mp huc_comp ε hε
  refine ⟨min δ₁ 1, lt_min hδ₁ zero_lt_one, fun s hs t ht hst ↦ ?_⟩
  by_cases hbig : T < s ∧ T < t
  · exact (dist_triangle_right (w s) (w t) 0).trans_lt
      (by linarith [hT₀ s ((le_max_left T₀ 0).trans hbig.1.le),
        hT₀ t ((le_max_left T₀ 0).trans hbig.2.le)])
  · have hst1 : |s - t| < 1 := by simpa [Real.dist_eq] using hst.trans_le (min_le_right δ₁ 1)
    have hle : s ≤ T + 1 ∧ t ≤ T + 1 := by
      rcases not_and_or.mp hbig with hsT | htT
      · push Not at hsT; exact ⟨by linarith, by linarith [(abs_lt.mp hst1).1]⟩
      · push Not at htT; exact ⟨by linarith [(abs_lt.mp hst1).2], by linarith⟩
    exact hcomp s ⟨hs, hle.1⟩ t ⟨ht, hle.2⟩ (hst.trans_le (min_le_left δ₁ 1))

private lemma hasDerivAt_inv_two_mul_norm_sq_sub_mvg {p : ℕ}
    {a_hat v_hat : ℝ → EuclideanSpace ℝ (Fin p)} {v_hat'_t : EuclideanSpace ℝ (Fin p)}
    {γ c t : ℝ} (hγ : 0 < γ)
    (ha : HasDerivAt a_hat (c • (v_hat t - a_hat t)) t) (hv : HasDerivAt v_hat v_hat'_t t) :
    HasDerivAt (fun τ ↦ (1 / (2 * γ)) * ‖a_hat τ - v_hat τ‖ ^ 2)
      (-(c / γ) * ‖a_hat t - v_hat t‖ ^ 2 - (1 / γ) * ⟪a_hat t - v_hat t, v_hat'_t⟫) t := by
  have hd := (ha.sub hv).inner ℝ (ha.sub hv)
  simp only [Pi.sub_apply, real_inner_self_eq_norm_sq] at hd
  refine (hd.const_mul (1 / (2 * γ))).congr_deriv ?_
  have hneg_va : v_hat t - a_hat t = -(a_hat t - v_hat t) := by abel
  rw [real_inner_comm (a_hat t - v_hat t) (c • (v_hat t - a_hat t) - v_hat'_t), inner_sub_right,
    inner_smul_right, hneg_va, inner_neg_right, real_inner_self_eq_norm_sq]
  field_simp [hγ.ne']; ring

private lemma hasDerivAt_momentum_euc_mvg {p : ℕ}
    {a_hat v_hat : ℝ → EuclideanSpace ℝ (Fin p)} {a g_t : EuclideanSpace ℝ (Fin p)}
    {γ β μ N_t t : ℝ} (hγ : 0 < γ)
    (hv : HasDerivAt v_hat ((-γ) • g_t) t)
    (ha : HasDerivAt a_hat ((β * (1 + μ * N_t)) • (v_hat t - a_hat t)) t) :
    HasDerivAt (fun τ ↦ (1 / (2 * γ)) * ‖v_hat τ - a‖ ^ 2 + (1 / (2 * γ)) * ‖a_hat τ - v_hat τ‖ ^ 2)
      (-⟪a_hat t - a, g_t⟫ - (β / γ) * (1 + μ * N_t) * ‖a_hat t - v_hat t‖ ^ 2 +
        2 * ⟪a_hat t - v_hat t, g_t⟫) t := by
  have h2 : HasDerivAt (fun τ ↦ (1 / (2 * γ)) * ‖v_hat τ - a‖ ^ 2) (-⟪v_hat t - a, g_t⟫) t := by
    have hd := (hv.sub_const a).inner ℝ (hv.sub_const a)
    simp only [real_inner_self_eq_norm_sq] at hd
    refine (hd.const_mul (1 / (2 * γ))).congr_deriv ?_
    rw [real_inner_comm (v_hat t - a) ((-γ) • g_t), inner_smul_right, neg_mul]
    field_simp [hγ.ne']; ring
  have h3 := hasDerivAt_inv_two_mul_norm_sq_sub_mvg hγ ha hv
  refine (h2.fun_add h3).congr_deriv ?_
  have hsplit : a_hat t - a = (a_hat t - v_hat t) + (v_hat t - a) := by abel
  rw [inner_smul_right, hsplit, inner_add_left]; field_simp [hγ.ne']; ring

private lemma hasDerivAt_momentum_nat {p : ℕ} {ψ : EuclideanSpace ℝ (Fin p) → ℝ}
    {a_hat v_hat : ℝ → EuclideanSpace ℝ (Fin p)} {a g_t v_hat'_t : EuclideanSpace ℝ (Fin p)}
    {γ β μ N_t t : ℝ} (hγ : 0 < γ) (hψ_diff : ∀ τ, DifferentiableAt ℝ ψ (v_hat τ))
    (hv : HasDerivAt v_hat v_hat'_t t)
    (hv_law : HasDerivAt (fun r ↦ gradient ψ (v_hat r)) ((-γ) • g_t) t)
    (ha : HasDerivAt a_hat ((β * (1 + μ * N_t)) • (v_hat t - a_hat t)) t) :
    HasDerivAt (fun τ ↦ (1 / γ) * bregmanDivergence ψ a (v_hat τ) +
        (1 / (2 * γ)) * ‖a_hat τ - v_hat τ‖ ^ 2)
      (-⟪a_hat t - a, g_t⟫ - (β / γ) * (1 + μ * N_t) * ‖a_hat t - v_hat t‖ ^ 2 +
        ⟪a_hat t - v_hat t, g_t - (1 / γ) • v_hat'_t⟫) t := by
  have h2 := (hasDerivAt_bregmanDivergence_right (a := a) hψ_diff hv hv_law).const_mul (1 / γ)
  have h3 := hasDerivAt_inv_two_mul_norm_sq_sub_mvg hγ ha hv
  refine (h2.fun_add h3).congr_deriv ?_
  have hsplit : a_hat t - a = (a_hat t - v_hat t) + (v_hat t - a) := by abel
  rw [inner_smul_right, inner_sub_right, inner_smul_right, hsplit, inner_add_left]
  field_simp [hγ.ne']; ring

private lemma norm_le_sqrt_two_mul_of_inv_two_mul_sq_le_mvg {p : ℕ}
    {w : EuclideanSpace ℝ (Fin p)} {γ C : ℝ} (hγ : 0 < γ)
    (hle : (1 / (2 * γ)) * ‖w‖ ^ 2 ≤ C) :
    ‖w‖ ≤ Real.sqrt (2 * γ * C) := by
  have h2 := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * γ)
  have h3 : (2 * γ) * ((1 / (2 * γ)) * ‖w‖ ^ 2) = ‖w‖ ^ 2 := by field_simp [hγ.ne']
  rw [← Real.sqrt_sq (norm_nonneg w)]; exact Real.sqrt_le_sqrt (by linarith)

private lemma momentum_lyapunov_decay_le {A B N_t d2 R_t β γ μ : ℝ}
    (h : A - (β * μ / γ) * N_t * d2 + B ≤ -R_t) :
    A - (β / γ) * (1 + μ * N_t) * d2 + B ≤ -(R_t + (β / γ) * d2) := by
  linarith [show (β / γ) * (1 + μ * N_t) * d2 =
    (β / γ) * d2 + (β * μ / γ) * N_t * d2 by ring]

private lemma norm_sub_le_add_of_bounds_mvg {E : Type*} [NormedAddCommGroup E]
    {u v : E} {B₁ B₂ : ℝ} (hu : ‖u - v‖ ≤ B₁) (hv : ‖v‖ ≤ B₂) :
    ‖u‖ ≤ B₁ + B₂ := by
  calc ‖u‖ = ‖(u - v) + v‖ := by rw [sub_add_cancel]
    _ ≤ ‖u - v‖ + ‖v‖ := norm_add_le _ _
    _ ≤ B₁ + B₂ := add_le_add hu hv

private lemma bregmanDivergence_nonneg_of_convexOn_mvg {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ψ : E → ℝ} (hψ_conv : ConvexOn ℝ Set.univ ψ) {y : E}
    (hψ_diff : DifferentiableAt ℝ ψ y) (x : E) :
    0 ≤ bregmanDivergence ψ x y := by
  have hsc : StrongConvexOn Set.univ (0 : ℝ) ψ := by simpa [strongConvexOn_zero] using hψ_conv
  simpa using bregmanDivergence_ge_strongConvex hsc hψ_diff x

private lemma bregman_le_mul_of_div_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ψ : E → ℝ} {a v : E} {γ V₀ : ℝ} (hγ : 0 < γ)
    (hle : (1 / γ) * bregmanDivergence ψ a v ≤ V₀) :
    bregmanDivergence ψ a v ≤ γ * V₀ := by
  have h2 := mul_le_mul_of_nonneg_left hle hγ.le
  have h3 : γ * ((1 / γ) * bregmanDivergence ψ a v) = bregmanDivergence ψ a v := by
    field_simp [hγ.ne']
  linarith

private lemma integrableOn_Ici_of_nonneg_interval_le_mvg {f : ℝ → ℝ} {C : ℝ}
    (hf_cont : ContinuousOn f (Ici (0 : ℝ)))
    (hf_nn : ∀ t ≥ (0 : ℝ), 0 ≤ f t) (hf_le : ∀ t ≥ (0 : ℝ), ∫ τ in (0 : ℝ)..t, f τ ≤ C) :
    IntegrableOn f (Ici (0 : ℝ)) volume := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded C 0
    (f := f) (l := atTop) (b := id) (fun b ↦ ?_) tendsto_id ?_
  · by_cases hb : 0 ≤ b
    · exact (hf_cont.mono fun τ (hτ : τ ∈ Icc (0 : ℝ) b) ↦ hτ.1).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    · rw [Ioc_eq_empty (by dsimp [id]; linarith)]; exact integrableOn_empty
  · refine Eventually.mono (eventually_ge_atTop (0 : ℝ)) fun t ht ↦ ?_
    dsimp only [id]
    have heq : ∫ τ in (0 : ℝ)..t, ‖f τ‖ = ∫ τ in (0 : ℝ)..t, f τ :=
      intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [uIcc_of_le ht] at hτ; exact Real.norm_of_nonneg (hf_nn τ hτ.1)
    rw [heq]; exact hf_le t ht

private lemma local_Q_tendsto_zero_of_lyapunov_mvg {n : ℕ}
    {Q : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {ρ : ℝ → ℝ}
    {x x' : ℝ → EuclideanSpace ℝ (Fin n)} {V₀ B_x M_x : ℝ}
    (hB_x : 0 ≤ B_x) (hM_x : 0 ≤ M_x)
    (hQ_nn : ∀ u, ∀ t ≥ (0 : ℝ), 0 ≤ Q u t)
    (hQ_uc : ∀ B ≥ (0 : ℝ),
      UniformContinuousOn (Function.uncurry Q) (Metric.closedBall 0 B ×ˢ Ici (0 : ℝ)))
    (hQ_le : ∀ t ≥ (0 : ℝ), Q (x t) t ≤ V₀) (hx_bd : ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ B_x)
    (hx_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt x (x' t) t) (hx'_bd : ∀ t ≥ (0 : ℝ), ‖x' t‖ ≤ M_x)
    (hρ_cont : Continuous ρ) (hρ_pos : ∀ q > (0 : ℝ), 0 < ρ q)
    (hρQ_int : IntegrableOn (fun t ↦ ρ (Q (x t) t)) (Ici (0 : ℝ)) volume) :
    Tendsto (fun t ↦ Q (x t) t) atTop (𝓝 0) := by
  have hQt_uc := uniformContinuousOn_comp_ball_time_mvg hB_x hM_x hQ_uc hx_bd hx_deriv hx'_bd
  have hρQ_uc : UniformContinuousOn (fun t ↦ ρ (Q (x t) t)) (Ici (0 : ℝ)) :=
    (isCompact_Icc.uniformContinuousOn_of_continuous hρ_cont.continuousOn).comp hQt_uc
      fun t ht ↦ ⟨hQ_nn (x t) t ht, hQ_le t ht⟩
  exact tendsto_zero_of_tendsto_comp_posDef (fun t ht ↦ hQ_nn (x t) t ht) hQ_le
    hρ_cont.continuousOn (fun q hq ↦ hρ_pos q hq.1) (barbalat_tendsto_zero hρQ_int hρQ_uc)

private lemma interval_le_div_of_const_mul_le_disc {f disc : ℝ → ℝ} {T_x c V₀ : ℝ}
    (hc : 0 < c) (hf_cont : ContinuousOn f (Ico (0 : ℝ) T_x))
    (hdisc_cont : ContinuousOn disc (Ico (0 : ℝ) T_x))
    (hle : ∀ t ∈ Ico (0 : ℝ) T_x, c * f t ≤ disc t)
    (hdisc_le : ∀ t ∈ Ico (0 : ℝ) T_x, ∫ τ in (0 : ℝ)..t, disc τ ≤ V₀) :
    ∀ t ∈ Ico (0 : ℝ) T_x, ∫ τ in (0 : ℝ)..t, f τ ≤ V₀ / c := fun t ht ↦ by
  have hsub : Icc (0 : ℝ) t ⊆ Ico (0 : ℝ) T_x := fun τ hτ ↦ ⟨hτ.1, hτ.2.trans_lt ht.2⟩
  have hf_int : IntervalIntegrable f volume 0 t :=
    (hf_cont.mono hsub).intervalIntegrable_of_Icc ht.1
  have hd_int : IntervalIntegrable disc volume 0 t :=
    (hdisc_cont.mono hsub).intervalIntegrable_of_Icc ht.1
  have hmono := intervalIntegral.integral_mono_on ht.1 (hf_int.const_mul c) hd_int
    fun τ hτ ↦ hle τ (hsub hτ)
  rw [intervalIntegral.integral_const_mul] at hmono
  exact (le_div_iff₀' hc).mpr (hmono.trans (hdisc_le t ht))

private lemma momentum_integral_R_tendsto_zero_of_v'_bd {n p : ℕ}
    {R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {x x' : ℝ → EuclideanSpace ℝ (Fin n)}
    {a_hat v_hat v_hat' : ℝ → EuclideanSpace ℝ (Fin p)} {f' : ℝ → ℝ}
    {a : EuclideanSpace ℝ (Fin p)} {γ B_x B M_v' M_f : ℝ}
    (hγ : 0 < γ) (hB_x : 0 ≤ B_x) (hM_v' : 0 ≤ M_v')
    (hx_bd : ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ B_x) (hx_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt x (x' t) t)
    (hx'_loc : ∀ M ≥ (0 : ℝ), ∃ L ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ),
      ‖x t‖ ≤ M → ‖a_hat t‖ ≤ M → ‖x' t‖ ≤ L)
    (hR_uc : ∀ M ≥ (0 : ℝ),
      UniformContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) × ℝ ↦
        R q.1 q.2.1 q.2.2) (Metric.closedBall 0 M ×ˢ Metric.closedBall 0 M ×ˢ Ici (0 : ℝ)))
    (ha_cont : ContinuousOn a_hat (Ici (0 : ℝ)))
    (hv_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt v_hat (v_hat' t) t)
    (hv'_bd : ∀ t ≥ (0 : ℝ), ‖v_hat' t‖ ≤ M_v')
    (hbd : ∀ t ≥ (0 : ℝ), ‖v_hat t - a‖ ≤ B ∧ ‖a_hat t - v_hat t‖ ≤ B)
    (hf_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt (fun τ ↦ (1 / (2 * γ)) * ‖a_hat τ - v_hat τ‖ ^ 2) (f' t) t)
    (hf'_le : ∀ t ≥ (0 : ℝ), f' t ≤ M_f)
    (hdiff_L2 : IntegrableOn (fun t ↦ ‖a_hat t - v_hat t‖ ^ 2) (Ici (0 : ℝ)) volume)
    (hR_L1 : IntegrableOn (fun t ↦ R (x t) (a_hat t) t) (Ici (0 : ℝ)) volume) :
    Tendsto (fun t ↦ a_hat t - v_hat t) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ R (x t) (a_hat t) t) atTop (𝓝 0) := by
  have hf_lim : Tendsto (fun t ↦ (1 / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2) atTop (𝓝 0) :=
    tendsto_zero_of_nonneg_integrableOn_of_deriv_le (fun _ _ ↦ by positivity)
      (hdiff_L2.const_mul (1 / (2 * γ))) hf_deriv hf'_le
  have hdiff_lim : Tendsto (fun t ↦ a_hat t - v_hat t) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq : Tendsto (fun t ↦ ‖a_hat t - v_hat t‖ ^ 2) atTop (𝓝 0) := by
      have h := hf_lim.const_mul (2 * γ); rw [mul_zero] at h
      exact h.congr fun t ↦ by field_simp [hγ.ne']
    simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsq |>.congr
      fun t ↦ Real.sqrt_sq (norm_nonneg _)
  have hv_cont : ContinuousOn v_hat (Ici (0 : ℝ)) := fun t ht ↦
    (hv_deriv t ht).continuousAt.continuousWithinAt
  have hdiff_uc := uniformContinuousOn_Ici_of_tendsto_zero (ha_cont.sub hv_cont) hdiff_lim
  have hv_uc := uniformContinuousOn_of_hasDerivAt_norm_le hM_v' hv_deriv hv'_bd
  have ha_uc : UniformContinuousOn a_hat (Ici (0 : ℝ)) := by
    have heq : a_hat = fun t ↦ (a_hat t - v_hat t) + v_hat t := by ext t; abel_nf
    rw [heq]
    exact UniformContinuousOn.of_restrict (hdiff_uc.restrict.add hv_uc.restrict)
  let B_all := max B_x (2 * B + ‖a‖)
  have hB_all : 0 ≤ B_all := le_max_of_le_left hB_x
  have hx_all : ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ B_all := fun t ht ↦ (hx_bd t ht).trans (le_max_left _ _)
  have ha_all : ∀ t ≥ (0 : ℝ), ‖a_hat t‖ ≤ B_all := fun t ht ↦ by
    have h1 : ‖a_hat t - a‖ ≤ 2 * B := by
      have hsplit : a_hat t - a = (a_hat t - v_hat t) + (v_hat t - a) := by abel
      rw [hsplit]; exact (norm_add_le _ _).trans (by linarith [(hbd t ht).1, (hbd t ht).2])
    exact (norm_sub_le_add_of_bounds_mvg h1 le_rfl).trans (le_max_right _ _)
  obtain ⟨M_x, hM_x_nn, hx'_bd_ball⟩ := hx'_loc B_all hB_all
  have hx_uc := uniformContinuousOn_of_hasDerivAt_norm_le hM_x_nn hx_deriv
    (fun t ht ↦ hx'_bd_ball t ht (hx_all t ht) (ha_all t ht))
  exact ⟨hdiff_lim, barbalat_tendsto_zero hR_L1
    (uniformContinuousOn_comp_two_balls_uc_mvg hB_all hR_uc hx_all ha_all hx_uc ha_uc)⟩

private lemma local_momentum_extract {n p : ℕ}
    {Q : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {ρ : ℝ → ℝ}
    {x x' : ℝ → EuclideanSpace ℝ (Fin n)} {a_hat v_hat : ℝ → EuclideanSpace ℝ (Fin p)}
    {a : EuclideanSpace ℝ (Fin p)} {γ β V₀ B_v B_d : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hB_v : 0 ≤ B_v)
    (hQ_nn : ∀ u, ∀ t ≥ (0 : ℝ), 0 ≤ Q u t)
    (hQ_rad : ∀ C, ∃ R ≥ (0 : ℝ), ∀ u, ∀ t ≥ (0 : ℝ), Q u t ≤ C → ‖u‖ ≤ R)
    (hQ_uc : ∀ B ≥ (0 : ℝ),
      UniformContinuousOn (Function.uncurry Q) (Metric.closedBall 0 B ×ˢ Ici (0 : ℝ)))
    (hx_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt x (x' t) t)
    (hx'_loc : ∀ B ≥ (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ),
      ‖x t‖ ≤ B → ‖a_hat t‖ ≤ B → ‖x' t‖ ≤ M)
    (hQ_cont : ContinuousOn (fun t ↦ Q (x t) t) (Ici (0 : ℝ)))
    (ha_cont : ContinuousOn a_hat (Ici (0 : ℝ))) (hv_cont : ContinuousOn v_hat (Ici (0 : ℝ)))
    (hρ_cont : Continuous ρ) (hρ_zero : ρ 0 = 0) (hρ_pos : ∀ q > (0 : ℝ), 0 < ρ q)
    (hQ_le : ∀ t ≥ (0 : ℝ), Q (x t) t ≤ V₀) (hv_bd : ∀ t ≥ (0 : ℝ), ‖v_hat t - a‖ ≤ B_v)
    (hd_bd : ∀ t ≥ (0 : ℝ), ‖a_hat t - v_hat t‖ ≤ B_d)
    (hdisc_int : IntegrableOn (fun t ↦ ρ (Q (x t) t) + (β / γ) * ‖a_hat t - v_hat t‖ ^ 2)
      (Ici (0 : ℝ)) volume) :
    (∃ B ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ),
      Q (x t) t ≤ B ∧ ‖x t‖ ≤ B ∧ ‖v_hat t - a‖ ≤ B ∧ ‖a_hat t - v_hat t‖ ≤ B) ∧
    IntegrableOn (fun t ↦ ‖a_hat t - v_hat t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ ρ (Q (x t) t)) (Ici (0 : ℝ)) volume ∧
    Tendsto (fun t ↦ Q (x t) t) atTop (𝓝 0) := by
  have hρQ_nn : ∀ t ≥ (0 : ℝ), 0 ≤ ρ (Q (x t) t) := fun t ht ↦ by
    rcases eq_or_lt_of_le (hQ_nn (x t) t ht) with heq | hpos
    · rw [← heq, hρ_zero]
    · exact (hρ_pos _ hpos).le
  have hρQ_int := integrableOn_of_le_const_mul (f := fun t ↦ ρ (Q (x t) t)) one_pos
    (hρ_cont.comp_continuousOn hQ_cont) hρQ_nn
    (fun t _ ↦ by linarith [show 0 ≤ (β / γ) * ‖a_hat t - v_hat t‖ ^ 2 by positivity]) hdisc_int
  have hdiff_L2 := integrableOn_of_le_const_mul (f := fun t ↦ ‖a_hat t - v_hat t‖ ^ 2)
    (div_pos hβ hγ) ((ha_cont.sub hv_cont).norm.pow 2) (fun _ _ ↦ sq_nonneg _)
    (fun t ht ↦ by linarith [hρQ_nn t ht]) hdisc_int
  obtain ⟨B_x, hB_x_nn, hx_rad⟩ := hQ_rad V₀
  have hx_bd : ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ B_x := fun t ht ↦ hx_rad (x t) t ht (hQ_le t ht)
  obtain ⟨M_x, hM_x_nn, hx'_bd_ball⟩ :=
    hx'_loc (max B_x (B_d + B_v + ‖a‖)) (le_max_of_le_left hB_x_nn)
  have hx'_bd : ∀ t ≥ (0 : ℝ), ‖x' t‖ ≤ M_x := fun t ht ↦ by
    have h1 : ‖a_hat t - a‖ ≤ B_d + B_v := by
      have hsplit : a_hat t - a = (a_hat t - v_hat t) + (v_hat t - a) := by abel
      rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add (hd_bd t ht) (hv_bd t ht))
    exact hx'_bd_ball t ht ((hx_bd t ht).trans (le_max_left _ _))
      ((norm_sub_le_add_of_bounds_mvg h1 le_rfl).trans (le_max_right _ _))
  have hQ_lim := local_Q_tendsto_zero_of_lyapunov_mvg hB_x_nn hM_x_nn hQ_nn hQ_uc hQ_le hx_bd
    hx_deriv hx'_bd hρ_cont hρ_pos hρQ_int
  refine ⟨⟨max (max V₀ B_x) (max B_v B_d), le_max_of_le_right (le_max_of_le_left hB_v),
    fun t ht ↦ ⟨(hQ_le t ht).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (hx_bd t ht).trans ((le_max_right _ _).trans (le_max_left _ _)),
      (hv_bd t ht).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hd_bd t ht).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩,
    hdiff_L2, hρQ_int, hQ_lim⟩

private lemma momentum_integral_Ico_core {p : ℕ}
    {a_hat v_hat : ℝ → EuclideanSpace ℝ (Fin p)} {V V' R_t : ℝ → ℝ} {T_x γ β k : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hk : 0 < k)
    (hV_nn : ∀ t ∈ Ico (0 : ℝ) T_x, 0 ≤ V t)
    (hR_nn : ∀ t ∈ Ico (0 : ℝ) T_x, 0 ≤ R_t t)
    (hV_deriv : ∀ t ∈ Ico (0 : ℝ) T_x, HasDerivAt V (V' t) t)
    (hV'_cont : ContinuousOn V' (Ico (0 : ℝ) T_x))
    (hR_cont : ContinuousOn R_t (Ico (0 : ℝ) T_x))
    (ha_cont : ContinuousOn a_hat (Ico (0 : ℝ) T_x))
    (hv_cont : ContinuousOn v_hat (Ico (0 : ℝ) T_x))
    (hdec : ∀ t ∈ Ico (0 : ℝ) T_x, V' t ≤ -(k * R_t t + (β / γ) * ‖a_hat t - v_hat t‖ ^ 2)) :
    (∀ t ∈ Ico (0 : ℝ) T_x, V t ≤ V 0) ∧
    (∀ t ∈ Ico (0 : ℝ) T_x, ∫ τ in (0 : ℝ)..t, ‖a_hat τ - v_hat τ‖ ^ 2 ≤ V 0 / (β / γ)) ∧
    (∀ t ∈ Ico (0 : ℝ) T_x, ∫ τ in (0 : ℝ)..t, R_t τ ≤ V 0 / k) := by
  let disc : ℝ → ℝ := fun t ↦ k * R_t t + (β / γ) * ‖a_hat t - v_hat t‖ ^ 2
  have hdisc_cont : ContinuousOn disc (Ico (0 : ℝ) T_x) :=
    (continuousOn_const.mul hR_cont).add
      (continuousOn_const.mul ((ha_cont.sub hv_cont).norm.pow 2))
  have hint_disc : ∀ t ∈ Ico (0 : ℝ) T_x, ∫ τ in (0 : ℝ)..t, disc τ ≤ V 0 - V t := fun t ht ↦ by
    have hsub : Icc (0 : ℝ) t ⊆ Ico (0 : ℝ) T_x := fun τ hτ ↦ ⟨hτ.1, hτ.2.trans_lt ht.2⟩
    exact lyapunov_integral_le_of_deriv_le (fun τ hτ ↦ hV_deriv τ (hsub hτ)) (hV'_cont.mono hsub)
      (hdisc_cont.mono hsub) (fun τ hτ ↦ hdec τ (hsub hτ)) t ⟨ht.1, le_rfl⟩
  have hdisc_le : ∀ t ∈ Ico (0 : ℝ) T_x, ∫ τ in (0 : ℝ)..t, disc τ ≤ V 0 := fun t ht ↦ by
    linarith [hint_disc t ht, hV_nn t ht]
  refine ⟨fun t ht ↦ ?_,
    interval_le_div_of_const_mul_le_disc (div_pos hβ hγ) ((ha_cont.sub hv_cont).norm.pow 2)
      hdisc_cont (fun t ht ↦ by dsimp [disc]; linarith [mul_nonneg hk.le (hR_nn t ht)]) hdisc_le,
    interval_le_div_of_const_mul_le_disc hk hR_cont hdisc_cont
      (fun t _ ↦ by
        dsimp [disc]
        linarith [show 0 ≤ (β / γ) * ‖a_hat t - v_hat t‖ ^ 2 by positivity])
      hdisc_le⟩
  have hnn : 0 ≤ ∫ τ in (0 : ℝ)..t, disc τ :=
    intervalIntegral.integral_nonneg ht.1 fun τ hτ ↦
      add_nonneg (mul_nonneg hk.le (hR_nn τ ⟨hτ.1, hτ.2.trans_lt ht.2⟩)) (by positivity)
  linarith [hint_disc t ht]

end Helpers

/-! ### 2. Euclidean Velocity Gradient Algorithms with Momentum -/

section EuclideanMomentumVelocityGradient

variable {n p : ℕ}

/-- **Local velocity gradient algorithm with momentum (Euclidean)** (Proposition 6.1,
label: `prop:local_ho_sg`, under Assumption 6.1 label: `assmp:local_ho_cond`):
for nonnegative radially unbounded ball-uniformly continuous `Q(x, t)` with convex `Qdot(x, ·, t)`,
locally bounded `x'`, momentum law `v_hat' = -γ g`, `a_hat' = β (1 + μ N) • (v_hat - a_hat)`, and
completion-of-squares condition
`Qdot(x, a, t) - (β μ / γ) N ‖a_hat - v_hat‖^2 + 2 ⟪a_hat - v_hat, g⟫ ≤ -ρ(Q)`:
`(Q, x, v_hat, a_hat)` remain bounded, `a_hat - v_hat ∈ L²`, `ρ(Q) ∈ L¹`, and `Q(x(t), t) → 0`. -/
theorem local_velocityGradient_momentum_convergence
    {Q : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {Qdot : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {ρ N : ℝ → ℝ} {x x' : ℝ → EuclideanSpace ℝ (Fin n)}
    {a_hat v_hat : ℝ → EuclideanSpace ℝ (Fin p)} {a : EuclideanSpace ℝ (Fin p)} {γ β μ : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β)
    (hQ_nn : ∀ u, ∀ t ≥ (0 : ℝ), 0 ≤ Q u t)
    (hQ_rad : ∀ C, ∃ R ≥ (0 : ℝ), ∀ u, ∀ t ≥ (0 : ℝ), Q u t ≤ C → ‖u‖ ≤ R)
    (hQ_uc : ∀ B ≥ (0 : ℝ),
      UniformContinuousOn (Function.uncurry Q) (Metric.closedBall 0 B ×ˢ Ici (0 : ℝ)))
    (hx_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt x (x' t) t)
    (hx'_loc : ∀ B ≥ (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ),
      ‖x t‖ ≤ B → ‖a_hat t‖ ≤ B → ‖x' t‖ ≤ M)
    (hQ_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt (fun τ ↦ Q (x τ) τ) (Qdot (x t) (a_hat t) t) t)
    (hQdot_cont : ContinuousOn (fun t ↦ Qdot (x t) (a_hat t) t) (Ici (0 : ℝ)))
    (hQdot_conv : ∀ t ≥ (0 : ℝ), ConvexOn ℝ Set.univ (fun θ ↦ Qdot (x t) θ t))
    (hQdot_grad : ∀ t ≥ (0 : ℝ),
      HasGradientAt (fun θ ↦ Qdot (x t) θ t) (g (x t) (a_hat t) t) (a_hat t))
    (hv_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt v_hat ((-γ) • g (x t) (a_hat t) t) t)
    (ha_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt a_hat ((β * (1 + μ * N t)) • (v_hat t - a_hat t)) t)
    (hN_cont : ContinuousOn N (Ici (0 : ℝ)))
    (hg_cont : ContinuousOn (fun t ↦ g (x t) (a_hat t) t) (Ici (0 : ℝ)))
    (hcond : ∀ t ≥ (0 : ℝ),
      Qdot (x t) a t - (β * μ / γ) * N t * ‖a_hat t - v_hat t‖ ^ 2 +
        2 * ⟪a_hat t - v_hat t, g (x t) (a_hat t) t⟫ ≤ -ρ (Q (x t) t))
    (hρ_cont : Continuous ρ) (hρ_zero : ρ 0 = 0) (hρ_pos : ∀ q > (0 : ℝ), 0 < ρ q) :
    (∃ B ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ),
      Q (x t) t ≤ B ∧ ‖x t‖ ≤ B ∧ ‖v_hat t - a‖ ≤ B ∧ ‖a_hat t - v_hat t‖ ≤ B) ∧
    IntegrableOn (fun t ↦ ‖a_hat t - v_hat t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ ρ (Q (x t) t)) (Ici (0 : ℝ)) volume ∧
    Tendsto (fun t ↦ Q (x t) t) atTop (𝓝 0) := by
  let V : ℝ → ℝ := fun τ ↦ Q (x τ) τ +
    ((1 / (2 * γ)) * ‖v_hat τ - a‖ ^ 2 + (1 / (2 * γ)) * ‖a_hat τ - v_hat τ‖ ^ 2)
  let V' : ℝ → ℝ := fun t ↦ Qdot (x t) (a_hat t) t - ⟪a_hat t - a, g (x t) (a_hat t) t⟫ -
    (β / γ) * (1 + μ * N t) * ‖a_hat t - v_hat t‖ ^ 2 + 2 * ⟪a_hat t - v_hat t, g (x t) (a_hat t) t⟫
  let disc : ℝ → ℝ := fun t ↦ ρ (Q (x t) t) + (β / γ) * ‖a_hat t - v_hat t‖ ^ 2
  have hQ_cont : ContinuousOn (fun t ↦ Q (x t) t) (Ici (0 : ℝ)) := fun t ht ↦
    (hQ_deriv t ht).continuousAt.continuousWithinAt
  have ha_cont : ContinuousOn a_hat (Ici (0 : ℝ)) := fun t ht ↦
    (ha_deriv t ht).continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn v_hat (Ici (0 : ℝ)) := fun t ht ↦
    (hv_deriv t ht).continuousAt.continuousWithinAt
  have hρQ_nn : ∀ t ≥ (0 : ℝ), 0 ≤ ρ (Q (x t) t) := fun t ht ↦ by
    rcases eq_or_lt_of_le (hQ_nn (x t) t ht) with heq | hpos
    · rw [← heq, hρ_zero]
    · exact (hρ_pos _ hpos).le
  obtain ⟨hV_le, hdisc_int, _⟩ := lyapunov_nonneg_antitone_and_integrableOn (V := V) (V' := V')
    (g := disc) (fun t ht ↦ by have := hQ_nn (x t) t ht; dsimp [V]; positivity)
    (fun t ht ↦ ((hQ_deriv t ht).fun_add
      (hasDerivAt_momentum_euc_mvg (a := a) hγ (hv_deriv t ht) (ha_deriv t ht))).congr_deriv
      (by dsimp [V']; ring))
    (((hQdot_cont.sub ((ha_cont.sub (continuousOn_const (c := a))).inner hg_cont)).sub
      ((continuousOn_const.mul (continuousOn_const.add
        (continuousOn_const.mul hN_cont))).mul ((ha_cont.sub hv_cont).norm.pow 2))).add
      (continuousOn_const.mul ((ha_cont.sub hv_cont).inner hg_cont)))
    ((hρ_cont.comp_continuousOn hQ_cont).add
      (continuousOn_const.mul ((ha_cont.sub hv_cont).norm.pow 2)))
    (fun t ht ↦ add_nonneg (hρQ_nn t ht) (by positivity))
    (fun t ht ↦ by
      have htan := convex_tangent_le_of_hasGradientAt_mvg (hQdot_conv t ht) (hQdot_grad t ht) a
      have hstep : Qdot (x t) (a_hat t) t - ⟪a_hat t - a, g (x t) (a_hat t) t⟫ -
          (β * μ / γ) * N t * ‖a_hat t - v_hat t‖ ^ 2 +
          2 * ⟪a_hat t - v_hat t, g (x t) (a_hat t) t⟫ ≤ -ρ (Q (x t) t) := by
        linarith [hcond t ht]
      exact momentum_lyapunov_decay_le hstep)
  exact local_momentum_extract (V₀ := V 0) (B_v := Real.sqrt (2 * γ * V 0))
    (B_d := Real.sqrt (2 * γ * V 0)) hγ hβ (Real.sqrt_nonneg (2 * γ * V 0)) hQ_nn hQ_rad
    hQ_uc hx_deriv hx'_loc hQ_cont ha_cont hv_cont hρ_cont hρ_zero hρ_pos
    (fun t ht ↦ by
      have hVt := hV_le t ht
      change Q (x t) t + ((1 / (2 * γ)) * ‖v_hat t - a‖ ^ 2 +
        (1 / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2) ≤ V 0 at hVt
      linarith [show 0 ≤ (1 / (2 * γ)) * ‖v_hat t - a‖ ^ 2 +
        (1 / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2 by positivity])
    (fun t ht ↦ norm_le_sqrt_two_mul_of_inv_two_mul_sq_le_mvg hγ (by
      have hVt := hV_le t ht
      have hQt_nn := hQ_nn (x t) t ht
      change Q (x t) t + ((1 / (2 * γ)) * ‖v_hat t - a‖ ^ 2 +
        (1 / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2) ≤ V 0 at hVt
      linarith [show 0 ≤ (1 / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2 by positivity]))
    (fun t ht ↦ norm_le_sqrt_two_mul_of_inv_two_mul_sq_le_mvg hγ (by
      have hVt := hV_le t ht
      have hQt_nn := hQ_nn (x t) t ht
      change Q (x t) t + ((1 / (2 * γ)) * ‖v_hat t - a‖ ^ 2 +
        (1 / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2) ≤ V 0 at hVt
      linarith [show 0 ≤ (1 / (2 * γ)) * ‖v_hat t - a‖ ^ 2 by positivity]))
    hdisc_int

/-- **Maximal-interval bound for the Euclidean integral velocity gradient algorithm with momentum**
(Proposition 6.2, label: `prop:int_ho`, under Assumption 6.2 label: `assmp:int_ho_cond`):
on `[0, T_x)` (without assuming `x` is bounded), for convex nonnegative `R(x, ·, t)` obeying the
momentum completion-of-squares condition with `k > 0`: `v_hat` and `a_hat` remain uniformly bounded
on `[0, T_x)`, and both `∫₀ᵗ ‖a_hat - v_hat‖^2` and `∫₀ᵗ R(x, a_hat, τ)` are uniformly bounded over
all `t ∈ [0, T_x)`. -/
theorem integral_velocityGradient_momentum_bound
    {R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {N : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)} {a_hat v_hat : ℝ → EuclideanSpace ℝ (Fin p)}
    {a : EuclideanSpace ℝ (Fin p)} {T_x γ β μ k : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hk : 0 < k)
    (hR_nn : ∀ t ∈ Ico (0 : ℝ) T_x, 0 ≤ R (x t) (a_hat t) t)
    (hR_cont : ContinuousOn (fun t ↦ R (x t) (a_hat t) t) (Ico (0 : ℝ) T_x))
    (hR_conv : ∀ t ∈ Ico (0 : ℝ) T_x, ConvexOn ℝ Set.univ (fun θ ↦ R (x t) θ t))
    (hR_grad : ∀ t ∈ Ico (0 : ℝ) T_x,
      HasGradientAt (fun θ ↦ R (x t) θ t) (g (x t) (a_hat t) t) (a_hat t))
    (hv_deriv : ∀ t ∈ Ico (0 : ℝ) T_x, HasDerivAt v_hat ((-γ) • g (x t) (a_hat t) t) t)
    (ha_deriv : ∀ t ∈ Ico (0 : ℝ) T_x,
      HasDerivAt a_hat ((β * (1 + μ * N t)) • (v_hat t - a_hat t)) t)
    (hN_cont : ContinuousOn N (Ico (0 : ℝ) T_x))
    (hg_cont : ContinuousOn (fun t ↦ g (x t) (a_hat t) t) (Ico (0 : ℝ) T_x))
    (hcond : ∀ t ∈ Ico (0 : ℝ) T_x,
      R (x t) a t - R (x t) (a_hat t) t - (β * μ / γ) * N t * ‖a_hat t - v_hat t‖ ^ 2 +
        2 * ⟪a_hat t - v_hat t, g (x t) (a_hat t) t⟫ ≤ -k * R (x t) (a_hat t) t) :
    let V₀ := (1 / (2 * γ)) * ‖v_hat 0 - a‖ ^ 2 + (1 / (2 * γ)) * ‖a_hat 0 - v_hat 0‖ ^ 2
    (∀ t ∈ Ico (0 : ℝ) T_x,
      ‖v_hat t - a‖ ≤ Real.sqrt (2 * γ * V₀) ∧ ‖a_hat t - v_hat t‖ ≤ Real.sqrt (2 * γ * V₀)) ∧
    (∀ t ∈ Ico (0 : ℝ) T_x, ∫ τ in (0 : ℝ)..t, ‖a_hat τ - v_hat τ‖ ^ 2 ≤ V₀ / (β / γ)) ∧
    (∀ t ∈ Ico (0 : ℝ) T_x, ∫ τ in (0 : ℝ)..t, R (x τ) (a_hat τ) τ ≤ V₀ / k) := by
  intro V₀
  let V : ℝ → ℝ := fun τ ↦
    (1 / (2 * γ)) * ‖v_hat τ - a‖ ^ 2 + (1 / (2 * γ)) * ‖a_hat τ - v_hat τ‖ ^ 2
  let V' : ℝ → ℝ := fun t ↦
    -⟪a_hat t - a, g (x t) (a_hat t) t⟫ - (β / γ) * (1 + μ * N t) * ‖a_hat t - v_hat t‖ ^ 2 +
      2 * ⟪a_hat t - v_hat t, g (x t) (a_hat t) t⟫
  have ha_cont : ContinuousOn a_hat (Ico (0 : ℝ) T_x) := fun t ht ↦
    (ha_deriv t ht).continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn v_hat (Ico (0 : ℝ) T_x) := fun t ht ↦
    (hv_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨hV_le, hdiff_le, hR_le⟩ := momentum_integral_Ico_core (V := V) (V' := V') hγ hβ hk
    (fun t _ ↦ by dsimp [V]; positivity) hR_nn
    (fun t ht ↦ hasDerivAt_momentum_euc_mvg (a := a) hγ (hv_deriv t ht) (ha_deriv t ht))
    ((((ha_cont.sub (continuousOn_const (c := a))).inner hg_cont).neg.sub
      ((continuousOn_const.mul (continuousOn_const.add
        (continuousOn_const.mul hN_cont))).mul ((ha_cont.sub hv_cont).norm.pow 2))).add
      (continuousOn_const.mul ((ha_cont.sub hv_cont).inner hg_cont)))
    hR_cont ha_cont hv_cont
    (fun t ht ↦ by
      have htan := convex_tangent_le_of_hasGradientAt_mvg (hR_conv t ht) (hR_grad t ht) a
      have hstep : -⟪a_hat t - a, g (x t) (a_hat t) t⟫ -
          (β * μ / γ) * N t * ‖a_hat t - v_hat t‖ ^ 2 +
          2 * ⟪a_hat t - v_hat t, g (x t) (a_hat t) t⟫ ≤ -(k * R (x t) (a_hat t) t) := by
        linarith [hcond t ht]
      exact momentum_lyapunov_decay_le hstep)
  exact ⟨fun t ht ↦
    ⟨norm_le_sqrt_two_mul_of_inv_two_mul_sq_le_mvg hγ (by
        have hVt := hV_le t ht
        change (1 / (2 * γ)) * ‖v_hat t - a‖ ^ 2 +
          (1 / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2 ≤ V₀ at hVt
        linarith [show 0 ≤ (1 / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2 by positivity]),
     norm_le_sqrt_two_mul_of_inv_two_mul_sq_le_mvg hγ (by
        have hVt := hV_le t ht
        change (1 / (2 * γ)) * ‖v_hat t - a‖ ^ 2 +
          (1 / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2 ≤ V₀ at hVt
        linarith [show 0 ≤ (1 / (2 * γ)) * ‖v_hat t - a‖ ^ 2 by positivity])⟩,
    hdiff_le, hR_le⟩

/-- **Global convergence for the Euclidean integral velocity gradient algorithm with momentum**
(Proposition 6.2, label: `prop:int_ho`):
on `[0, ∞)`, for nonnegative ball-uniformly continuous `R(x, θ, t)` convex in `θ` with locally
bounded gradient `g = ∇_θ R`, bounded state `x` with locally bounded `x'`, and momentum
completion-of-squares dissipation: `(v_hat, a_hat)` remain bounded, `a_hat - v_hat ∈ L²`,
`R(x, a_hat, t) ∈ L¹`, `a_hat(t) - v_hat(t) → 0`, and `R(x(t), a_hat(t), t) → 0`. -/
theorem integral_velocityGradient_momentum_convergence
    {R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {N : ℝ → ℝ} {x x' : ℝ → EuclideanSpace ℝ (Fin n)}
    {a_hat v_hat : ℝ → EuclideanSpace ℝ (Fin p)} {a : EuclideanSpace ℝ (Fin p)} {γ β μ k B_x : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hk : 0 < k) (hB_x : 0 ≤ B_x)
    (hx_bd : ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ B_x) (hx_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt x (x' t) t)
    (hx'_loc : ∀ B ≥ (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ),
      ‖x t‖ ≤ B → ‖a_hat t‖ ≤ B → ‖x' t‖ ≤ M)
    (hR_nn : ∀ u θ, ∀ t ≥ (0 : ℝ), 0 ≤ R u θ t)
    (hR_uc : ∀ B ≥ (0 : ℝ),
      UniformContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) × ℝ ↦
        R q.1 q.2.1 q.2.2) (Metric.closedBall 0 B ×ˢ Metric.closedBall 0 B ×ˢ Ici (0 : ℝ)))
    (hR_conv : ∀ t ≥ (0 : ℝ), ConvexOn ℝ Set.univ (fun θ ↦ R (x t) θ t))
    (hR_grad : ∀ t ≥ (0 : ℝ),
      HasGradientAt (fun θ ↦ R (x t) θ t) (g (x t) (a_hat t) t) (a_hat t))
    (hg_loc : ∀ B ≥ (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ u θ, ‖u‖ ≤ B → ‖θ‖ ≤ B →
      ∀ t ≥ (0 : ℝ), ‖g u θ t‖ ≤ M)
    (hv_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt v_hat ((-γ) • g (x t) (a_hat t) t) t)
    (ha_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt a_hat ((β * (1 + μ * N t)) • (v_hat t - a_hat t)) t)
    (hN_cont : ContinuousOn N (Ici (0 : ℝ)))
    (hg_cont : ContinuousOn (fun t ↦ g (x t) (a_hat t) t) (Ici (0 : ℝ)))
    (hcond : ∀ t ≥ (0 : ℝ),
      R (x t) a t - R (x t) (a_hat t) t - (β * μ / γ) * N t * ‖a_hat t - v_hat t‖ ^ 2 +
        2 * ⟪a_hat t - v_hat t, g (x t) (a_hat t) t⟫ ≤ -k * R (x t) (a_hat t) t) :
    (∃ B ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖v_hat t - a‖ ≤ B ∧ ‖a_hat t - v_hat t‖ ≤ B) ∧
    IntegrableOn (fun t ↦ ‖a_hat t - v_hat t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ R (x t) (a_hat t) t) (Ici (0 : ℝ)) volume ∧
    Tendsto (fun t ↦ a_hat t - v_hat t) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ R (x t) (a_hat t) t) atTop (𝓝 0) := by
  have ha_cont : ContinuousOn a_hat (Ici (0 : ℝ)) := fun t ht ↦
    (ha_deriv t ht).continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn v_hat (Ici (0 : ℝ)) := fun t ht ↦
    (hv_deriv t ht).continuousAt.continuousWithinAt
  have hR_cont := continuousOn_comp_two_balls_time_mvg hB_x hR_uc hx_bd
    (fun t ht ↦ (hx_deriv t ht).continuousAt.continuousWithinAt) ha_cont
  have hfin := fun t (ht : t ≥ (0 : ℝ)) ↦
    integral_velocityGradient_momentum_bound (T_x := t + 1) hγ hβ hk
      (fun τ hτ ↦ hR_nn (x τ) (a_hat τ) τ hτ.1) (hR_cont.mono fun τ hτ ↦ hτ.1)
      (fun τ hτ ↦ hR_conv τ hτ.1) (fun τ hτ ↦ hR_grad τ hτ.1) (fun τ hτ ↦ hv_deriv τ hτ.1)
      (fun τ hτ ↦ ha_deriv τ hτ.1) (hN_cont.mono fun τ hτ ↦ hτ.1)
      (hg_cont.mono fun τ hτ ↦ hτ.1) (fun τ hτ ↦ hcond τ hτ.1)
  let V₀ := (1 / (2 * γ)) * ‖v_hat 0 - a‖ ^ 2 + (1 / (2 * γ)) * ‖a_hat 0 - v_hat 0‖ ^ 2
  let B_v := Real.sqrt (2 * γ * V₀)
  have hbd : ∀ t ≥ (0 : ℝ), ‖v_hat t - a‖ ≤ B_v ∧ ‖a_hat t - v_hat t‖ ≤ B_v := fun t ht ↦
    (hfin t ht).1 t ⟨ht, by linarith⟩
  have hdiff_L2 := integrableOn_Ici_of_nonneg_interval_le_mvg ((ha_cont.sub hv_cont).norm.pow 2)
    (fun _ _ ↦ sq_nonneg _) fun t ht ↦ (hfin t ht).2.1 t ⟨ht, by linarith⟩
  have hR_L1 := integrableOn_Ici_of_nonneg_interval_le_mvg hR_cont
    (fun t ht ↦ hR_nn (x t) (a_hat t) t ht) fun t ht ↦ (hfin t ht).2.2 t ⟨ht, by linarith⟩
  let B_all := max B_x (2 * B_v + ‖a‖)
  obtain ⟨M_g, hM_g_nn, hg_bd_ball⟩ := hg_loc B_all (le_max_of_le_left hB_x)
  have hg_bd : ∀ t ≥ (0 : ℝ), ‖g (x t) (a_hat t) t‖ ≤ M_g := fun t ht ↦ by
    have h1 : ‖a_hat t - a‖ ≤ 2 * B_v := by
      have hsplit : a_hat t - a = (a_hat t - v_hat t) + (v_hat t - a) := by abel
      rw [hsplit]; exact (norm_add_le _ _).trans (by linarith [(hbd t ht).1, (hbd t ht).2])
    exact hg_bd_ball (x t) (a_hat t) ((hx_bd t ht).trans (le_max_left _ _))
      ((norm_sub_le_add_of_bounds_mvg h1 le_rfl).trans (le_max_right _ _)) t ht
  obtain ⟨hdiff_lim, hR_lim⟩ := momentum_integral_R_tendsto_zero_of_v'_bd hγ hB_x
    (mul_nonneg hγ.le hM_g_nn) hx_bd hx_deriv hx'_loc hR_uc ha_cont hv_deriv
    (fun t ht ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hγ]
      exact mul_le_mul_of_nonneg_left (hg_bd t ht) hγ.le)
    hbd (fun t ht ↦ hasDerivAt_inv_two_mul_norm_sq_sub_mvg hγ (ha_deriv t ht) (hv_deriv t ht))
    (M_f := B_v * M_g)
    (fun t ht ↦ by
      have htan := convex_tangent_le_of_hasGradientAt_mvg (hR_conv t ht) (hR_grad t ht) a
      have hstep : -⟪a_hat t - a, g (x t) (a_hat t) t⟫ -
          (β * μ / γ) * N t * ‖a_hat t - v_hat t‖ ^ 2 +
          2 * ⟪a_hat t - v_hat t, g (x t) (a_hat t) t⟫ ≤ -(k * R (x t) (a_hat t) t) := by
        linarith [hcond t ht]
      have hdec := momentum_lyapunov_decay_le (β := β) (γ := γ) hstep
      have hsplit : a_hat t - a = (a_hat t - v_hat t) + (v_hat t - a) := by abel
      rw [hsplit, inner_add_left] at hdec
      have hcs : ⟪v_hat t - a, g (x t) (a_hat t) t⟫ ≤ B_v * M_g :=
        (real_inner_le_norm _ _).trans
          (mul_le_mul (hbd t ht).1 (hg_bd t ht) (norm_nonneg _) (Real.sqrt_nonneg _))
      have hnn : 0 ≤ k * R (x t) (a_hat t) t + (β / γ) * ‖a_hat t - v_hat t‖ ^ 2 :=
        add_nonneg (mul_nonneg hk.le (hR_nn (x t) (a_hat t) t ht)) (by positivity)
      rw [inner_smul_right]
      have heq : -(β * (1 + μ * N t) / γ) * ‖a_hat t - v_hat t‖ ^ 2 -
          1 / γ * (-γ * ⟪a_hat t - v_hat t, g (x t) (a_hat t) t⟫) =
          -(β / γ) * (1 + μ * N t) * ‖a_hat t - v_hat t‖ ^ 2 +
            ⟪a_hat t - v_hat t, g (x t) (a_hat t) t⟫ := by field_simp [hγ.ne']; ring
      linarith)
    hdiff_L2 hR_L1
  exact ⟨⟨B_v, Real.sqrt_nonneg _, hbd⟩, hdiff_L2, hR_L1, hdiff_lim, hR_lim⟩

end EuclideanMomentumVelocityGradient

/-! ### 3. Non-Euclidean Velocity Gradient Algorithms with Momentum -/

section NonEuclideanMomentumVelocityGradient

variable {n p : ℕ}

/-- **Non-Euclidean local velocity gradient algorithm with momentum (Proposition 8.1,
label: `prop:local_ho_sg_rie`; Assumption 8.1, label: `assmp:local_ho_cond_rie`)**:
with convex potential `ψ` whose Bregman divergence `v ↦ D_ψ(a, v)` is radially unbounded
(`Bornology.cobounded`), mirror law `d/dt ∇ψ(v_hat) = -γ g(x, a_hat, t)`,
`a_hat' = β (1 + μ N) • (v_hat - a_hat)`, nonnegative radially unbounded ball-uniformly continuous
`Q(x, t)` with convex derivative `Qdot(x, ·, t)`, locally bounded `x'`, and non-Euclidean
completion-of-squares condition: `(Q, x, v_hat, a_hat)` remain bounded, `a_hat - v_hat ∈ L²`,
`ρ(Q) ∈ L¹`, and `Q(x(t), t) → 0`. -/
theorem local_velocityGradient_naturalMomentum_convergence
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ} {Q : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {Qdot : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {ρ N : ℝ → ℝ} {x x' : ℝ → EuclideanSpace ℝ (Fin n)}
    {a_hat v_hat v_hat' : ℝ → EuclideanSpace ℝ (Fin p)}
    {a : EuclideanSpace ℝ (Fin p)} {γ β μ : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hψ_conv : ConvexOn ℝ Set.univ ψ)
    (hψ_coerc : Tendsto (fun v ↦ bregmanDivergence ψ a v) (Bornology.cobounded _) atTop)
    (hψ_diff : ∀ τ, DifferentiableAt ℝ ψ (v_hat τ))
    (hQ_nn : ∀ u, ∀ t ≥ (0 : ℝ), 0 ≤ Q u t)
    (hQ_rad : ∀ C, ∃ R ≥ (0 : ℝ), ∀ u, ∀ t ≥ (0 : ℝ), Q u t ≤ C → ‖u‖ ≤ R)
    (hQ_uc : ∀ B ≥ (0 : ℝ),
      UniformContinuousOn (Function.uncurry Q) (Metric.closedBall 0 B ×ˢ Ici (0 : ℝ)))
    (hx_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt x (x' t) t)
    (hx'_loc : ∀ B ≥ (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ),
      ‖x t‖ ≤ B → ‖a_hat t‖ ≤ B → ‖x' t‖ ≤ M)
    (hQ_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt (fun τ ↦ Q (x τ) τ) (Qdot (x t) (a_hat t) t) t)
    (hQdot_cont : ContinuousOn (fun t ↦ Qdot (x t) (a_hat t) t) (Ici (0 : ℝ)))
    (hQdot_conv : ∀ t ≥ (0 : ℝ), ConvexOn ℝ Set.univ (fun θ ↦ Qdot (x t) θ t))
    (hQdot_grad : ∀ t ≥ (0 : ℝ),
      HasGradientAt (fun θ ↦ Qdot (x t) θ t) (g (x t) (a_hat t) t) (a_hat t))
    (hv_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt v_hat (v_hat' t) t)
    (hv_law : ∀ t ≥ (0 : ℝ),
      HasDerivAt (fun r ↦ gradient ψ (v_hat r)) ((-γ) • g (x t) (a_hat t) t) t)
    (ha_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt a_hat ((β * (1 + μ * N t)) • (v_hat t - a_hat t)) t)
    (hN_cont : ContinuousOn N (Ici (0 : ℝ)))
    (hg_cont : ContinuousOn (fun t ↦ g (x t) (a_hat t) t) (Ici (0 : ℝ)))
    (hv'_cont : ContinuousOn v_hat' (Ici (0 : ℝ)))
    (hcond : ∀ t ≥ (0 : ℝ),
      Qdot (x t) a t - (β * μ / γ) * N t * ‖a_hat t - v_hat t‖ ^ 2 +
        ⟪a_hat t - v_hat t, g (x t) (a_hat t) t - (1 / γ) • v_hat' t⟫ ≤ -ρ (Q (x t) t))
    (hρ_cont : Continuous ρ) (hρ_zero : ρ 0 = 0) (hρ_pos : ∀ q > (0 : ℝ), 0 < ρ q) :
    (∃ B ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ),
      Q (x t) t ≤ B ∧ ‖x t‖ ≤ B ∧ ‖v_hat t - a‖ ≤ B ∧ ‖a_hat t - v_hat t‖ ≤ B) ∧
    IntegrableOn (fun t ↦ ‖a_hat t - v_hat t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ ρ (Q (x t) t)) (Ici (0 : ℝ)) volume ∧
    Tendsto (fun t ↦ Q (x t) t) atTop (𝓝 0) := by
  let V : ℝ → ℝ := fun τ ↦ Q (x τ) τ +
    ((1 / γ) * bregmanDivergence ψ a (v_hat τ) + (1 / (2 * γ)) * ‖a_hat τ - v_hat τ‖ ^ 2)
  let V' : ℝ → ℝ := fun t ↦ Qdot (x t) (a_hat t) t - ⟪a_hat t - a, g (x t) (a_hat t) t⟫ -
    (β / γ) * (1 + μ * N t) * ‖a_hat t - v_hat t‖ ^ 2 +
    ⟪a_hat t - v_hat t, g (x t) (a_hat t) t - (1 / γ) • v_hat' t⟫
  let disc : ℝ → ℝ := fun t ↦ ρ (Q (x t) t) + (β / γ) * ‖a_hat t - v_hat t‖ ^ 2
  have hD_nn : ∀ τ, 0 ≤ bregmanDivergence ψ a (v_hat τ) := fun τ ↦
    bregmanDivergence_nonneg_of_convexOn_mvg hψ_conv (hψ_diff τ) a
  have hQ_cont : ContinuousOn (fun t ↦ Q (x t) t) (Ici (0 : ℝ)) := fun t ht ↦
    (hQ_deriv t ht).continuousAt.continuousWithinAt
  have ha_cont : ContinuousOn a_hat (Ici (0 : ℝ)) := fun t ht ↦
    (ha_deriv t ht).continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn v_hat (Ici (0 : ℝ)) := fun t ht ↦
    (hv_deriv t ht).continuousAt.continuousWithinAt
  have hρQ_nn : ∀ t ≥ (0 : ℝ), 0 ≤ ρ (Q (x t) t) := fun t ht ↦ by
    rcases eq_or_lt_of_le (hQ_nn (x t) t ht) with heq | hpos
    · rw [← heq, hρ_zero]
    · exact (hρ_pos _ hpos).le
  obtain ⟨hV_le, hdisc_int, _⟩ := lyapunov_nonneg_antitone_and_integrableOn (V := V) (V' := V')
    (g := disc) (fun t ht ↦ by have := hQ_nn (x t) t ht; have := hD_nn t; dsimp [V]; positivity)
    (fun t ht ↦ ((hQ_deriv t ht).fun_add
      (hasDerivAt_momentum_nat (a := a) hγ hψ_diff (hv_deriv t ht) (hv_law t ht)
        (ha_deriv t ht))).congr_deriv (by dsimp [V']; ring))
    (((hQdot_cont.sub ((ha_cont.sub (continuousOn_const (c := a))).inner hg_cont)).sub
      ((continuousOn_const.mul (continuousOn_const.add
        (continuousOn_const.mul hN_cont))).mul ((ha_cont.sub hv_cont).norm.pow 2))).add
      ((ha_cont.sub hv_cont).inner
        (hg_cont.sub ((continuousOn_const (c := 1 / γ)).smul hv'_cont))))
    ((hρ_cont.comp_continuousOn hQ_cont).add
      (continuousOn_const.mul ((ha_cont.sub hv_cont).norm.pow 2)))
    (fun t ht ↦ add_nonneg (hρQ_nn t ht) (by positivity))
    (fun t ht ↦ by
      have htan := convex_tangent_le_of_hasGradientAt_mvg (hQdot_conv t ht) (hQdot_grad t ht) a
      have hstep : Qdot (x t) (a_hat t) t - ⟪a_hat t - a, g (x t) (a_hat t) t⟫ -
          (β * μ / γ) * N t * ‖a_hat t - v_hat t‖ ^ 2 +
          ⟪a_hat t - v_hat t, g (x t) (a_hat t) t - (1 / γ) • v_hat' t⟫ ≤ -ρ (Q (x t) t) := by
        linarith [hcond t ht]
      exact momentum_lyapunov_decay_le hstep)
  obtain ⟨R_v, hR_v_nn, hR_v⟩ :=
    exists_norm_le_of_tendsto_bregmanDivergence_cobounded hψ_coerc (γ * V 0)
  exact local_momentum_extract (V₀ := V 0) (B_v := R_v + ‖a‖)
    (B_d := Real.sqrt (2 * γ * V 0)) hγ hβ (add_nonneg hR_v_nn (norm_nonneg a)) hQ_nn hQ_rad
    hQ_uc hx_deriv hx'_loc hQ_cont ha_cont hv_cont hρ_cont hρ_zero hρ_pos
    (fun t ht ↦ by
      have hVt := hV_le t ht; have hDt := hD_nn t
      change Q (x t) t + ((1 / γ) * bregmanDivergence ψ a (v_hat t) +
        (1 / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2) ≤ V 0 at hVt
      linarith [show 0 ≤ (1 / γ) * bregmanDivergence ψ a (v_hat t) +
        (1 / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2 by positivity])
    (fun t ht ↦ (hR_v (v_hat t) (bregman_le_mul_of_div_le hγ (by
      have hVt := hV_le t ht; have hQt_nn := hQ_nn (x t) t ht
      change Q (x t) t + ((1 / γ) * bregmanDivergence ψ a (v_hat t) +
        (1 / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2) ≤ V 0 at hVt
      linarith [show 0 ≤ (1 / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2 by positivity]))).2)
    (fun t ht ↦ norm_le_sqrt_two_mul_of_inv_two_mul_sq_le_mvg hγ (by
      have hVt := hV_le t ht; have hQt_nn := hQ_nn (x t) t ht; have hDt := hD_nn t
      change Q (x t) t + ((1 / γ) * bregmanDivergence ψ a (v_hat t) +
        (1 / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2) ≤ V 0 at hVt
      linarith [show 0 ≤ (1 / γ) * bregmanDivergence ψ a (v_hat t) by positivity]))
    hdisc_int

/-- **Maximal-interval bound for the non-Euclidean integral velocity gradient algorithm with
momentum (Proposition 8.2, label: `prop:int_ho_rie`; Assumption 8.2,
label: `assmp:int_ho_cond_rie`)**:
on `[0, T_x)` (without assuming `x` is bounded), for convex potential `ψ` with radially
unbounded Bregman divergence `v ↦ D_ψ(a, v)` and convex nonnegative `R(x, ·, t)` obeying the
non-Euclidean momentum completion-of-squares condition: `V(t) ≤ V(0)`, `(v_hat, a_hat)` remain
uniformly bounded on `[0, T_x)`, and both `∫₀ᵗ ‖a_hat - v_hat‖^2` and `∫₀ᵗ R(x, a_hat, τ)` are
uniformly bounded over all `t ∈ [0, T_x)`. -/
theorem integral_velocityGradient_naturalMomentum_bound
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ}
    {R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {N : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {a_hat v_hat v_hat' : ℝ → EuclideanSpace ℝ (Fin p)}
    {a : EuclideanSpace ℝ (Fin p)} {T_x γ β μ k : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hk : 0 < k) (hψ_conv : ConvexOn ℝ Set.univ ψ)
    (hψ_coerc : Tendsto (fun v ↦ bregmanDivergence ψ a v) (Bornology.cobounded _) atTop)
    (hψ_diff : ∀ τ, DifferentiableAt ℝ ψ (v_hat τ))
    (hR_nn : ∀ t ∈ Ico (0 : ℝ) T_x, 0 ≤ R (x t) (a_hat t) t)
    (hR_cont : ContinuousOn (fun t ↦ R (x t) (a_hat t) t) (Ico (0 : ℝ) T_x))
    (hR_conv : ∀ t ∈ Ico (0 : ℝ) T_x, ConvexOn ℝ Set.univ (fun θ ↦ R (x t) θ t))
    (hR_grad : ∀ t ∈ Ico (0 : ℝ) T_x,
      HasGradientAt (fun θ ↦ R (x t) θ t) (g (x t) (a_hat t) t) (a_hat t))
    (hv_deriv : ∀ t ∈ Ico (0 : ℝ) T_x, HasDerivAt v_hat (v_hat' t) t)
    (hv_law : ∀ t ∈ Ico (0 : ℝ) T_x,
      HasDerivAt (fun r ↦ gradient ψ (v_hat r)) ((-γ) • g (x t) (a_hat t) t) t)
    (ha_deriv : ∀ t ∈ Ico (0 : ℝ) T_x,
      HasDerivAt a_hat ((β * (1 + μ * N t)) • (v_hat t - a_hat t)) t)
    (hN_cont : ContinuousOn N (Ico (0 : ℝ) T_x))
    (hg_cont : ContinuousOn (fun t ↦ g (x t) (a_hat t) t) (Ico (0 : ℝ) T_x))
    (hv'_cont : ContinuousOn v_hat' (Ico (0 : ℝ) T_x))
    (hcond : ∀ t ∈ Ico (0 : ℝ) T_x,
      R (x t) a t - R (x t) (a_hat t) t - (β * μ / γ) * N t * ‖a_hat t - v_hat t‖ ^ 2 +
        ⟪a_hat t - v_hat t, g (x t) (a_hat t) t - (1 / γ) • v_hat' t⟫ ≤
        -k * R (x t) (a_hat t) t) :
    let V₀ := (1 / γ) * bregmanDivergence ψ a (v_hat 0) + (1 / (2 * γ)) * ‖a_hat 0 - v_hat 0‖ ^ 2
    (∀ t ∈ Ico (0 : ℝ) T_x,
      (1 / γ) * bregmanDivergence ψ a (v_hat t) + (1 / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2 ≤ V₀) ∧
    (∃ B ≥ (0 : ℝ), ∀ t ∈ Ico (0 : ℝ) T_x, ‖v_hat t - a‖ ≤ B ∧ ‖a_hat t - v_hat t‖ ≤ B) ∧
    (∀ t ∈ Ico (0 : ℝ) T_x, ∫ τ in (0 : ℝ)..t, ‖a_hat τ - v_hat τ‖ ^ 2 ≤ V₀ / (β / γ)) ∧
    (∀ t ∈ Ico (0 : ℝ) T_x, ∫ τ in (0 : ℝ)..t, R (x τ) (a_hat τ) τ ≤ V₀ / k) := by
  intro V₀
  let V : ℝ → ℝ := fun τ ↦
    (1 / γ) * bregmanDivergence ψ a (v_hat τ) + (1 / (2 * γ)) * ‖a_hat τ - v_hat τ‖ ^ 2
  let V' : ℝ → ℝ := fun t ↦
    -⟪a_hat t - a, g (x t) (a_hat t) t⟫ - (β / γ) * (1 + μ * N t) * ‖a_hat t - v_hat t‖ ^ 2 +
      ⟪a_hat t - v_hat t, g (x t) (a_hat t) t - (1 / γ) • v_hat' t⟫
  have hD_nn : ∀ τ, 0 ≤ bregmanDivergence ψ a (v_hat τ) := fun τ ↦
    bregmanDivergence_nonneg_of_convexOn_mvg hψ_conv (hψ_diff τ) a
  have ha_cont : ContinuousOn a_hat (Ico (0 : ℝ) T_x) := fun t ht ↦
    (ha_deriv t ht).continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn v_hat (Ico (0 : ℝ) T_x) := fun t ht ↦
    (hv_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨hV_le, hdiff_le, hR_le⟩ := momentum_integral_Ico_core (V := V) (V' := V') hγ hβ hk
    (fun t _ ↦ by have := hD_nn t; dsimp [V]; positivity) hR_nn
    (fun t ht ↦ hasDerivAt_momentum_nat (a := a) hγ hψ_diff (hv_deriv t ht) (hv_law t ht)
      (ha_deriv t ht))
    ((((ha_cont.sub (continuousOn_const (c := a))).inner hg_cont).neg.sub
      ((continuousOn_const.mul (continuousOn_const.add
        (continuousOn_const.mul hN_cont))).mul ((ha_cont.sub hv_cont).norm.pow 2))).add
      ((ha_cont.sub hv_cont).inner
        (hg_cont.sub ((continuousOn_const (c := 1 / γ)).smul hv'_cont))))
    hR_cont ha_cont hv_cont
    (fun t ht ↦ by
      have htan := convex_tangent_le_of_hasGradientAt_mvg (hR_conv t ht) (hR_grad t ht) a
      have hstep : -⟪a_hat t - a, g (x t) (a_hat t) t⟫ -
          (β * μ / γ) * N t * ‖a_hat t - v_hat t‖ ^ 2 +
          ⟪a_hat t - v_hat t, g (x t) (a_hat t) t - (1 / γ) • v_hat' t⟫ ≤
          -(k * R (x t) (a_hat t) t) := by
        linarith [hcond t ht]
      exact momentum_lyapunov_decay_le hstep)
  obtain ⟨R_v, _, hR_v⟩ :=
    exists_norm_le_of_tendsto_bregmanDivergence_cobounded hψ_coerc (γ * V₀)
  exact ⟨hV_le, ⟨max (R_v + ‖a‖) (Real.sqrt (2 * γ * V₀)), le_max_of_le_right (Real.sqrt_nonneg _),
    fun t ht ↦ ⟨(hR_v (v_hat t) (bregman_le_mul_of_div_le hγ (by
        have hVt := hV_le t ht
        change (1 / γ) * bregmanDivergence ψ a (v_hat t) +
          (1 / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2 ≤ V₀ at hVt
        linarith [show 0 ≤ (1 / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2 by positivity]))).2.trans
        (le_max_left _ _),
      (norm_le_sqrt_two_mul_of_inv_two_mul_sq_le_mvg hγ (by
        have hVt := hV_le t ht; have hDt := hD_nn t
        change (1 / γ) * bregmanDivergence ψ a (v_hat t) +
          (1 / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2 ≤ V₀ at hVt
        linarith [show 0 ≤ (1 / γ) * bregmanDivergence ψ a (v_hat t) by positivity])).trans
        (le_max_right _ _)⟩⟩, hdiff_le, hR_le⟩

/-- **Global convergence for the non-Euclidean integral velocity gradient algorithm with
momentum (Proposition 8.2, label: `prop:int_ho_rie`)**:
on `[0, ∞)`, for convex potential `ψ` with radially unbounded Bregman divergence `v ↦ D_ψ(a, v)`,
nonnegative ball-uniformly continuous `R(x, θ, t)` convex in `θ` with locally bounded gradient
`g = ∇_θ R`, locally bounded inverse Hessian multiplier (`‖v_hat'‖ ≤ K ‖g‖` on bounded `v_hat`),
bounded state `x` with locally bounded `x'`, and non-Euclidean completion-of-squares dissipation:
`(v_hat, a_hat)` remain bounded, `a_hat - v_hat ∈ L²`, `R(x, a_hat, t) ∈ L¹`,
`a_hat(t) - v_hat(t) → 0`, and `R(x(t), a_hat(t), t) → 0`. -/
theorem integral_velocityGradient_naturalMomentum_convergence
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ}
    {R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {N : ℝ → ℝ} {x x' : ℝ → EuclideanSpace ℝ (Fin n)}
    {a_hat v_hat v_hat' : ℝ → EuclideanSpace ℝ (Fin p)}
    {a : EuclideanSpace ℝ (Fin p)} {γ β μ k B_x : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hk : 0 < k) (hψ_conv : ConvexOn ℝ Set.univ ψ)
    (hψ_coerc : Tendsto (fun v ↦ bregmanDivergence ψ a v) (Bornology.cobounded _) atTop)
    (hψ_diff : ∀ τ, DifferentiableAt ℝ ψ (v_hat τ))
    (hB_x : 0 ≤ B_x) (hx_bd : ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ B_x)
    (hx_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt x (x' t) t)
    (hx'_loc : ∀ B ≥ (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ),
      ‖x t‖ ≤ B → ‖a_hat t‖ ≤ B → ‖x' t‖ ≤ M)
    (hR_nn : ∀ u θ, ∀ t ≥ (0 : ℝ), 0 ≤ R u θ t)
    (hR_uc : ∀ B ≥ (0 : ℝ),
      UniformContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) × ℝ ↦
        R q.1 q.2.1 q.2.2) (Metric.closedBall 0 B ×ˢ Metric.closedBall 0 B ×ˢ Ici (0 : ℝ)))
    (hR_conv : ∀ t ≥ (0 : ℝ), ConvexOn ℝ Set.univ (fun θ ↦ R (x t) θ t))
    (hR_grad : ∀ t ≥ (0 : ℝ),
      HasGradientAt (fun θ ↦ R (x t) θ t) (g (x t) (a_hat t) t) (a_hat t))
    (hg_loc : ∀ B ≥ (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ u θ, ‖u‖ ≤ B → ‖θ‖ ≤ B →
      ∀ t ≥ (0 : ℝ), ‖g u θ t‖ ≤ M)
    (hv'_loc : ∀ B ≥ (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ),
      ‖v_hat t‖ ≤ B → ‖v_hat' t‖ ≤ K * ‖g (x t) (a_hat t) t‖)
    (hv_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt v_hat (v_hat' t) t)
    (hv_law : ∀ t ≥ (0 : ℝ),
      HasDerivAt (fun r ↦ gradient ψ (v_hat r)) ((-γ) • g (x t) (a_hat t) t) t)
    (ha_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt a_hat ((β * (1 + μ * N t)) • (v_hat t - a_hat t)) t)
    (hN_cont : ContinuousOn N (Ici (0 : ℝ)))
    (hg_cont : ContinuousOn (fun t ↦ g (x t) (a_hat t) t) (Ici (0 : ℝ)))
    (hv'_cont : ContinuousOn v_hat' (Ici (0 : ℝ)))
    (hcond : ∀ t ≥ (0 : ℝ),
      R (x t) a t - R (x t) (a_hat t) t - (β * μ / γ) * N t * ‖a_hat t - v_hat t‖ ^ 2 +
        ⟪a_hat t - v_hat t, g (x t) (a_hat t) t - (1 / γ) • v_hat' t⟫ ≤
        -k * R (x t) (a_hat t) t) :
    (∃ B ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖v_hat t - a‖ ≤ B ∧ ‖a_hat t - v_hat t‖ ≤ B) ∧
    IntegrableOn (fun t ↦ ‖a_hat t - v_hat t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ R (x t) (a_hat t) t) (Ici (0 : ℝ)) volume ∧
    Tendsto (fun t ↦ a_hat t - v_hat t) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ R (x t) (a_hat t) t) atTop (𝓝 0) := by
  have ha_cont : ContinuousOn a_hat (Ici (0 : ℝ)) := fun t ht ↦
    (ha_deriv t ht).continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn v_hat (Ici (0 : ℝ)) := fun t ht ↦
    (hv_deriv t ht).continuousAt.continuousWithinAt
  have hR_cont := continuousOn_comp_two_balls_time_mvg hB_x hR_uc hx_bd
    (fun t ht ↦ (hx_deriv t ht).continuousAt.continuousWithinAt) ha_cont
  have hfin := fun t (ht : t ≥ (0 : ℝ)) ↦
    integral_velocityGradient_naturalMomentum_bound (T_x := t + 1) hγ hβ hk hψ_conv hψ_coerc
      hψ_diff (fun τ hτ ↦ hR_nn (x τ) (a_hat τ) τ hτ.1) (hR_cont.mono fun τ hτ ↦ hτ.1)
      (fun τ hτ ↦ hR_conv τ hτ.1) (fun τ hτ ↦ hR_grad τ hτ.1) (fun τ hτ ↦ hv_deriv τ hτ.1)
      (fun τ hτ ↦ hv_law τ hτ.1) (fun τ hτ ↦ ha_deriv τ hτ.1) (hN_cont.mono fun τ hτ ↦ hτ.1)
      (hg_cont.mono fun τ hτ ↦ hτ.1) (hv'_cont.mono fun τ hτ ↦ hτ.1) (fun τ hτ ↦ hcond τ hτ.1)
  let V₀ := (1 / γ) * bregmanDivergence ψ a (v_hat 0) + (1 / (2 * γ)) * ‖a_hat 0 - v_hat 0‖ ^ 2
  have hD_nn : ∀ τ, 0 ≤ bregmanDivergence ψ a (v_hat τ) := fun τ ↦
    bregmanDivergence_nonneg_of_convexOn_mvg hψ_conv (hψ_diff τ) a
  obtain ⟨R_v, hR_v_nn, hR_v⟩ :=
    exists_norm_le_of_tendsto_bregmanDivergence_cobounded hψ_coerc (γ * V₀)
  let B := max (R_v + ‖a‖) (Real.sqrt (2 * γ * V₀))
  have hB_nn : 0 ≤ B := le_max_of_le_right (Real.sqrt_nonneg _)
  have hbd : ∀ t ≥ (0 : ℝ), ‖v_hat t - a‖ ≤ B ∧ ‖a_hat t - v_hat t‖ ≤ B := fun t ht ↦ by
    have hVt := (hfin t ht).1 t ⟨ht, by linarith⟩
    exact ⟨(hR_v (v_hat t) (bregman_le_mul_of_div_le hγ (by
        linarith [show 0 ≤ (1 / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2 by positivity]))).2.trans
        (le_max_left _ _),
      (norm_le_sqrt_two_mul_of_inv_two_mul_sq_le_mvg hγ (by
        have := hD_nn t
        linarith [show 0 ≤ (1 / γ) * bregmanDivergence ψ a (v_hat t) by positivity])).trans
        (le_max_right _ _)⟩
  have hdiff_L2 := integrableOn_Ici_of_nonneg_interval_le_mvg ((ha_cont.sub hv_cont).norm.pow 2)
    (fun _ _ ↦ sq_nonneg _) fun t ht ↦ (hfin t ht).2.2.1 t ⟨ht, by linarith⟩
  have hR_L1 := integrableOn_Ici_of_nonneg_interval_le_mvg hR_cont
    (fun t ht ↦ hR_nn (x t) (a_hat t) t ht) fun t ht ↦ (hfin t ht).2.2.2 t ⟨ht, by linarith⟩
  let B_all := max B_x (2 * B + ‖a‖)
  obtain ⟨M_g, hM_g_nn, hg_bd_ball⟩ := hg_loc B_all (le_max_of_le_left hB_x)
  obtain ⟨K_v, hK_v_nn, hv'_bd_ball⟩ := hv'_loc (B + ‖a‖) (add_nonneg hB_nn (norm_nonneg a))
  have hg_bd : ∀ t ≥ (0 : ℝ), ‖g (x t) (a_hat t) t‖ ≤ M_g := fun t ht ↦ by
    have h1 : ‖a_hat t - a‖ ≤ 2 * B := by
      have hsplit : a_hat t - a = (a_hat t - v_hat t) + (v_hat t - a) := by abel
      rw [hsplit]; exact (norm_add_le _ _).trans (by linarith [(hbd t ht).1, (hbd t ht).2])
    exact hg_bd_ball (x t) (a_hat t) ((hx_bd t ht).trans (le_max_left _ _))
      ((norm_sub_le_add_of_bounds_mvg h1 le_rfl).trans (le_max_right _ _)) t ht
  obtain ⟨hdiff_lim, hR_lim⟩ := momentum_integral_R_tendsto_zero_of_v'_bd hγ hB_x
    (mul_nonneg hK_v_nn hM_g_nn) hx_bd hx_deriv hx'_loc hR_uc ha_cont hv_deriv
    (fun t ht ↦ (hv'_bd_ball t ht (norm_sub_le_add_of_bounds_mvg (hbd t ht).1 le_rfl)).trans
      (mul_le_mul_of_nonneg_left (hg_bd t ht) hK_v_nn))
    hbd (fun t ht ↦ hasDerivAt_inv_two_mul_norm_sq_sub_mvg hγ (ha_deriv t ht) (hv_deriv t ht))
    (M_f := B * M_g)
    (fun t ht ↦ by
      have htan := convex_tangent_le_of_hasGradientAt_mvg (hR_conv t ht) (hR_grad t ht) a
      have hstep : -⟪a_hat t - a, g (x t) (a_hat t) t⟫ -
          (β * μ / γ) * N t * ‖a_hat t - v_hat t‖ ^ 2 +
          ⟪a_hat t - v_hat t, g (x t) (a_hat t) t - (1 / γ) • v_hat' t⟫ ≤
          -(k * R (x t) (a_hat t) t) := by
        linarith [hcond t ht]
      have hdec := momentum_lyapunov_decay_le (β := β) (γ := γ) hstep
      have hsplit : a_hat t - a = (a_hat t - v_hat t) + (v_hat t - a) := by abel
      rw [hsplit, inner_add_left, inner_sub_right, inner_smul_right] at hdec
      have hcs : ⟪v_hat t - a, g (x t) (a_hat t) t⟫ ≤ B * M_g :=
        (real_inner_le_norm _ _).trans (mul_le_mul (hbd t ht).1 (hg_bd t ht) (norm_nonneg _) hB_nn)
      have hnn : 0 ≤ k * R (x t) (a_hat t) t + (β / γ) * ‖a_hat t - v_hat t‖ ^ 2 :=
        add_nonneg (mul_nonneg hk.le (hR_nn (x t) (a_hat t) t ht)) (by positivity)
      have heq : -(β * (1 + μ * N t) / γ) * ‖a_hat t - v_hat t‖ ^ 2 =
          -(β / γ) * (1 + μ * N t) * ‖a_hat t - v_hat t‖ ^ 2 := by ring
      linarith)
    hdiff_L2 hR_L1
  exact ⟨⟨B, hB_nn, hbd⟩, hdiff_L2, hR_L1, hdiff_lim, hR_lim⟩

end NonEuclideanMomentumVelocityGradient

end Papers.arxiv_1912_13154
