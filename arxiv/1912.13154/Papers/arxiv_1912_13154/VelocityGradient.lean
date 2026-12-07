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


public import Papers.arxiv_1912_13154.BregmanAdaptation
public import Papers.arxiv_1912_13154.SlidingBootstrap

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_1912_13154.SlidingFilter

/-!
# Velocity Gradient Algorithms and Momentum Slotine–Li Adaptation

This module formalizes Section 2.3 (Assumptions 2.3–2.7, Propositions 2.1–2.2) and Section 5
(Proposition 5.1) of Boffi and Slotine, *Implicit Regularization and Momentum Algorithms in
Nonlinearly Parameterized Adaptive Control and Prediction* (`arXiv:1912.13154v7`), verified under
standard Lean axioms:

1. **Second-order Euler–Lagrange momentum equivalence (Section 5)**: bidirectional equivalence
   between the second-order momentum ODE and the coupled first-order representation.
2. **First-order local and integral velocity gradient algorithms (Section 2.3, Propositions
   2.1–2.2)**: local velocity gradient convergence, maximal-interval integral bound on `[0, T_x)`,
   and global integral velocity gradient convergence on `[0, ∞)`.
3. **Momentum Slotine–Li adaptive controller (Section 5, Proposition 5.1)**: coupled to the
   `(m + 1)`-st order sliding hierarchy `IsSlidingSystem` under `IsRegressorLocallyBounded`, for
   both the first-order system and the second-order Euler–Lagrange ODE.

Euclidean and non-Euclidean velocity gradient algorithms with momentum from Sections 6.1 and 8 live
in `MomentumVelocityGradient.lean`, and elastic velocity gradient algorithms from Section 7 live in
`ElasticVelocityGradient.lean`.

All declarations live in `namespace Papers.arxiv_1912_13154`.

## Main declarations

- `secondOrder_of_firstOrder_momentum`, `firstOrder_of_secondOrder_momentum`: bidirectional
  equivalence between the second-order momentum ODE and coupled first-order equations.
- `tendsto_zero_of_tendsto_comp_posDef`: extracting $Q(t) \to 0$ from $\rho(Q(t)) \to 0$ for
  positive-definite continuous $\rho$.
- `local_velocityGradient_convergence`: first-order local velocity gradient (Proposition 2.1).
- `integral_velocityGradient_bound`, `integral_velocityGradient_convergence`: first-order integral
  velocity gradient maximal-interval bound and global convergence (Proposition 2.2).
- `momentum_slotineLi_convergence`, `momentum_slotineLi_secondOrder_convergence`: Euclidean
  momentum Slotine–Li adaptive controller (Proposition 5.1).

## Source correspondence

All references are to `arXiv:1912.13154v7`:
- Section 2.3 (Assumptions 2.3–2.7, Propositions 2.1–2.2): `local_velocityGradient_convergence`,
  `integral_velocityGradient_bound`, `integral_velocityGradient_convergence`.
- Section 5 (Proposition 5.1): `secondOrder_of_firstOrder_momentum`,
  `firstOrder_of_secondOrder_momentum`, `momentum_slotineLi_convergence`,
  `momentum_slotineLi_secondOrder_convergence`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_1912_13154

/-! ### 1. Second-Order Euler–Lagrange Equivalence for Momentum Laws -/

section SecondOrderEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **First-order-to-second-order momentum equivalence**:
if `a_hat' = (β * N) • (v_hat - a_hat)` and `v_hat' = -γ • g` with `N(t) ≠ 0` and differentiable
`N`, then `a_hat'' + (β N - N' / N) • a_hat' = -(γ * β * N) • g`. -/
theorem secondOrder_of_firstOrder_momentum
    {a_hat a_hat' v_hat g : ℝ → E} {N N' : ℝ → ℝ} {β γ t : ℝ}
    (hN_ne : N t ≠ 0) (hN_deriv : HasDerivAt N (N' t) t)
    (ha_eq : ∀ τ, a_hat' τ = (β * N τ) • (v_hat τ - a_hat τ))
    (ha_deriv : HasDerivAt a_hat (a_hat' t) t) (hv_deriv : HasDerivAt v_hat (-γ • g t) t) :
    HasDerivAt a_hat'
      (-((β * N t - N' t / N t) • a_hat' t) - (γ * β * N t) • g t) t := by
  have hprod := (hN_deriv.const_mul β).smul (hv_deriv.sub ha_deriv)
  have heq_fun : a_hat' = (fun τ ↦ β * N τ) • fun τ ↦ v_hat τ - a_hat τ := funext ha_eq
  have hprod' : HasDerivAt a_hat'
      ((β * N t) • (-γ • g t - a_hat' t) + (β * N' t) • (v_hat t - a_hat t)) t :=
    heq_fun ▸ hprod
  refine hprod'.congr_deriv ?_
  have hrew : (β * N' t) • (v_hat t - a_hat t) = (N' t / N t) • a_hat' t := by
    rw [ha_eq t, smul_smul]; congr 1; field_simp [hN_ne]
  rw [hrew, smul_sub, smul_smul, sub_smul, show β * N t * -γ = -(γ * β * N t) by ring, neg_smul]
  abel

/-- **Second-order-to-first-order momentum equivalence**:
if `β ≠ 0`, `N(t) ≠ 0` for all `t ≥ 0`, `N` is differentiable with derivative `N'`, and
`(a_hat, a_hat')` solves `a_hat'' = -(β N - N' / N) • a_hat' - (γ β N) • g` on `[0, ∞)`, then
`v_hat(t) := a_hat(t) + (β * N(t))⁻¹ • a_hat'(t)` yields
`a_hat'(t) = (β * N(t)) • (v_hat(t) - a_hat(t))` and `HasDerivAt v_hat (-(γ • g t)) t` on
`[0, ∞)`. -/
theorem firstOrder_of_secondOrder_momentum
    {a_hat a_hat' g : ℝ → E} {N N' : ℝ → ℝ} {β γ : ℝ}
    (hβ : β ≠ 0) (hN_ne : ∀ t ≥ (0 : ℝ), N t ≠ 0)
    (hN_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt N (N' t) t)
    (ha_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt a_hat (a_hat' t) t)
    (ha'_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt a_hat'
      (-((β * N t - N' t / N t) • a_hat' t) - (γ * β * N t) • g t) t) :
    let v_hat : ℝ → E := fun t ↦ a_hat t + (β * N t)⁻¹ • a_hat' t
    (∀ t ≥ (0 : ℝ), a_hat' t = (β * N t) • (v_hat t - a_hat t)) ∧
    (∀ t ≥ (0 : ℝ), HasDerivAt v_hat (-(γ • g t)) t) := by
  intro v_hat
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hβN : β * N t ≠ 0 := mul_ne_zero hβ (hN_ne t ht)
    dsimp only [v_hat]; rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hβN, one_smul]
  · have hβN : β * N t ≠ 0 := mul_ne_zero hβ (hN_ne t ht)
    have hinv_deriv : HasDerivAt (fun τ ↦ (β * N τ)⁻¹) (-(β * N' t) / (β * N t) ^ 2) t :=
      ((hN_deriv t ht).const_mul β).inv hβN
    refine ((ha_deriv t ht).add (hinv_deriv.smul (ha'_deriv t ht))).congr_deriv ?_
    rw [smul_sub, smul_neg, smul_smul, smul_smul]
    have hc1 : (β * N t)⁻¹ * (β * N t - N' t / N t) = 1 - N' t / (β * N t ^ 2) := by
      field_simp [hβ, hN_ne t ht]
    have hc2 : -(β * N' t) / (β * N t) ^ 2 = -(N' t / (β * N t ^ 2)) := by
      field_simp [hβ, hN_ne t ht]
    have hc3 : (β * N t)⁻¹ * (γ * β * N t) = γ := by field_simp [hβ, hN_ne t ht]
    rw [hc1, hc2, hc3, sub_smul, one_smul, neg_smul]; abel

end SecondOrderEquivalence

/-! ### 2. Analytical Helpers: Positive-Definite Comparison, Convexity, and Ball-UC -/

section AnalyticalHelpers

/-- If `Q : ℝ → ℝ` is nonnegative and bounded above by `B`, `ρ : ℝ → ℝ` is continuous and strictly
positive on `(0, B]`, and `ρ(Q(t)) → 0` as `t → ∞`, then `Q(t) → 0` as `t → ∞`. -/
theorem tendsto_zero_of_tendsto_comp_posDef {Q ρ : ℝ → ℝ} {B : ℝ}
    (hQ_nn : ∀ t ≥ (0 : ℝ), 0 ≤ Q t) (hQ_le : ∀ t ≥ (0 : ℝ), Q t ≤ B)
    (hρ_cont : ContinuousOn ρ (Icc (0 : ℝ) B)) (hρ_pos : ∀ q ∈ Ioc (0 : ℝ) B, 0 < ρ q)
    (hlim : Tendsto (fun t ↦ ρ (Q t)) atTop (𝓝 0)) :
    Tendsto Q atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_cases hεB : B < ε
  · refine ⟨0, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hQ_nn t ht)]
    exact (hQ_le t ht).trans_lt hεB
  · push Not at hεB
    have hsub : Icc ε B ⊆ Icc (0 : ℝ) B := fun q hq ↦ ⟨hε.le.trans hq.1, hq.2⟩
    obtain ⟨q₀, hq₀_mem, hq₀_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨ε, le_rfl, hεB⟩ (hρ_cont.mono hsub)
    have hδ : 0 < ρ q₀ := hρ_pos q₀ ⟨hε.trans_le hq₀_mem.1, hq₀_mem.2⟩
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hlim (ρ q₀) hδ
    refine ⟨max T 0, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hQ_nn t ht0)]
    by_contra hnot; push Not at hnot
    have hge : ρ q₀ ≤ ρ (Q t) := hq₀_min ⟨hnot, hQ_le t ht0⟩
    have hlt := hT t ((le_max_left T 0).trans ht)
    rw [Real.dist_eq, sub_zero, abs_of_pos (hδ.trans_le hge)] at hlt
    linarith

private lemma convex_tangent_le_of_hasGradientAt {E : Type*}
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

private lemma uniformContinuousOn_comp_ball_time {E : Type*}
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

private lemma uniformContinuousOn_comp_two_balls_uc {E₁ E₂ : Type*}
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

private lemma continuousOn_comp_two_balls_time {E₁ E₂ : Type*}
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

private lemma hasDerivAt_inv_two_mul_norm_sq_sub {p : ℕ}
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

private lemma hasDerivAt_momentum_euc {p : ℕ}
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
  have h3 := hasDerivAt_inv_two_mul_norm_sq_sub hγ ha hv
  refine (h2.fun_add h3).congr_deriv ?_
  have hsplit : a_hat t - a = (a_hat t - v_hat t) + (v_hat t - a) := by abel
  rw [inner_smul_right, hsplit, inner_add_left]; field_simp [hγ.ne']; ring

private lemma norm_le_sqrt_two_mul_of_inv_two_mul_sq_le {p : ℕ}
    {w : EuclideanSpace ℝ (Fin p)} {γ C : ℝ} (hγ : 0 < γ)
    (hle : (1 / (2 * γ)) * ‖w‖ ^ 2 ≤ C) :
    ‖w‖ ≤ Real.sqrt (2 * γ * C) := by
  have h2 := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * γ)
  have h3 : (2 * γ) * ((1 / (2 * γ)) * ‖w‖ ^ 2) = ‖w‖ ^ 2 := by field_simp [hγ.ne']
  rw [← Real.sqrt_sq (norm_nonneg w)]; exact Real.sqrt_le_sqrt (by linarith)

private lemma norm_sub_le_add_of_bounds {E : Type*} [NormedAddCommGroup E]
    {u v : E} {B₁ B₂ : ℝ} (hu : ‖u - v‖ ≤ B₁) (hv : ‖v‖ ≤ B₂) :
    ‖u‖ ≤ B₁ + B₂ := by
  calc ‖u‖ = ‖(u - v) + v‖ := by rw [sub_add_cancel]
    _ ≤ ‖u - v‖ + ‖v‖ := norm_add_le _ _
    _ ≤ B₁ + B₂ := add_le_add hu hv

private lemma integrableOn_Ici_of_nonneg_interval_le {f : ℝ → ℝ} {C : ℝ}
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

private lemma mulVec_norm_le_const {p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ) :
    ∃ C_P ≥ (0 : ℝ), ∀ v : EuclideanSpace ℝ (Fin p),
      ‖(EuclideanSpace.equiv (Fin p) ℝ).symm (P.mulVec v.ofLp)‖ ≤ C_P * ‖v‖ := by
  let L : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    ((EuclideanSpace.equiv (Fin p) ℝ).symm.toLinearMap.comp
      (P.mulVecLin.comp (EuclideanSpace.equiv (Fin p) ℝ).toLinearMap)).toContinuousLinearMap
  exact ⟨‖L‖, norm_nonneg L, fun v ↦ L.le_opNorm v⟩

private lemma hasDerivAt_half_quadForm_neg_mulVec {p : ℕ}
    {a_hat g : ℝ → EuclideanSpace ℝ (Fin p)} {P Pinv : Matrix (Fin p) (Fin p) ℝ}
    {a : EuclideanSpace ℝ (Fin p)} {t : ℝ}
    (hPinv_sym : Pinvᵀ = Pinv) (hPinv_P : Pinv * P = 1)
    (ha_deriv :
      HasDerivAt a_hat (-(EuclideanSpace.equiv (Fin p) ℝ).symm (P.mulVec (g t).ofLp)) t) :
    HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * quadForm Pinv (a_hat τ - a)) (-⟪a_hat t - a, g t⟫) t := by
  refine (hasDerivAt_half_quadForm hPinv_sym (ha_deriv.sub_const a)).congr_deriv ?_
  have hmul : Pinv.mulVec (-(EuclideanSpace.equiv (Fin p) ℝ).symm (P.mulVec (g t).ofLp)).ofLp =
      -(g t).ofLp := by
    change Pinv *ᵥ (-(P *ᵥ (g t).ofLp)) = -(g t).ofLp
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hPinv_P, Matrix.one_mulVec]
  have hvec : (EuclideanSpace.equiv (Fin p) ℝ).symm
      (Pinv.mulVec (-(EuclideanSpace.equiv (Fin p) ℝ).symm (P.mulVec (g t).ofLp)).ofLp) =
      -(g t) := by rw [hmul]; ext i; rfl
  rw [hvec, inner_neg_right]

private lemma local_Q_tendsto_zero_of_lyapunov {n : ℕ}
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
  have hQt_uc := uniformContinuousOn_comp_ball_time hB_x hM_x hQ_uc hx_bd hx_deriv hx'_bd
  have hρQ_uc : UniformContinuousOn (fun t ↦ ρ (Q (x t) t)) (Ici (0 : ℝ)) :=
    (isCompact_Icc.uniformContinuousOn_of_continuous hρ_cont.continuousOn).comp hQt_uc
      fun t ht ↦ ⟨hQ_nn (x t) t ht, hQ_le t ht⟩
  exact tendsto_zero_of_tendsto_comp_posDef (fun t ht ↦ hQ_nn (x t) t ht) hQ_le
    hρ_cont.continuousOn (fun q hq ↦ hρ_pos q hq.1) (barbalat_tendsto_zero hρQ_int hρQ_uc)

private lemma norm_le_sqrt_two_div_of_half_quadForm_le {p : ℕ}
    {Pinv : Matrix (Fin p) (Fin p) ℝ} {w : EuclideanSpace ℝ (Fin p)} {cP C : ℝ}
    (hcP_pos : 0 < cP) (hcP : cP * ‖w‖ ^ 2 ≤ quadForm Pinv w)
    (hle : (1 / 2 : ℝ) * quadForm Pinv w ≤ C) :
    ‖w‖ ≤ Real.sqrt (2 * C / cP) := by
  have hsq : ‖w‖ ^ 2 ≤ 2 * C / cP := by rw [le_div_iff₀ hcP_pos]; linarith
  rw [← Real.sqrt_sq (norm_nonneg w)]; exact Real.sqrt_le_sqrt hsq

end AnalyticalHelpers

/-! ### 3. First-Order Local and Integral Velocity Gradient Algorithms -/

section FirstOrderVelocityGradient

variable {n p : ℕ}

/-- **Local velocity gradient algorithm** (Proposition 2.1, label: `prop:sg_local`, under
Assumptions 2.3–2.5 label: `assmp:sg1`, label: `assmp:sg2`, label: `assmp:sg3`):
for a plant trajectory `x` with locally bounded `x'`, nonnegative radially unbounded
ball-uniformly continuous goal `Q(x, t)` with convex time derivative `Qdot(x, ·, t)`, ideal
dissipation `Qdot(x, a, t) ≤ -ρ(Q(x, t))`, and adaptation law `a_hat' = -P ∇_{a_hat} Qdot` (SPD
`P`, inverse `Pinv`): `x` and `a_hat` remain bounded, `Q(x(t), t) ≤ V(0)`, `ρ(Q) ∈ L¹`, and
`Q(x(t), t) → 0`. -/
theorem local_velocityGradient_convergence
    {Q : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {Qdot : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {ρ : ℝ → ℝ} {x x' : ℝ → EuclideanSpace ℝ (Fin n)} {a_hat : ℝ → EuclideanSpace ℝ (Fin p)}
    {P Pinv : Matrix (Fin p) (Fin p) ℝ} {a : EuclideanSpace ℝ (Fin p)}
    (hPinv_pd : Pinv.PosDef) (hPinv_P : Pinv * P = 1)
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
    (ha_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt a_hat
      (-(EuclideanSpace.equiv (Fin p) ℝ).symm (P.mulVec (g (x t) (a_hat t) t).ofLp)) t)
    (hg_cont : ContinuousOn (fun t ↦ g (x t) (a_hat t) t) (Ici (0 : ℝ)))
    (hideal : ∀ t ≥ (0 : ℝ), Qdot (x t) a t ≤ -ρ (Q (x t) t))
    (hρ_cont : Continuous ρ) (hρ_zero : ρ 0 = 0) (hρ_pos : ∀ q > (0 : ℝ), 0 < ρ q) :
    (∀ t ≥ (0 : ℝ), Q (x t) t ≤ Q (x 0) 0 + (1 / 2 : ℝ) * quadForm Pinv (a_hat 0 - a)) ∧
    (∃ B_x ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ B_x) ∧
    (∃ B_a ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖a_hat t - a‖ ≤ B_a) ∧
    IntegrableOn (fun t ↦ ρ (Q (x t) t)) (Ici (0 : ℝ)) volume ∧
    Tendsto (fun t ↦ Q (x t) t) atTop (𝓝 0) := by
  have hPinv_sym : Pinvᵀ = Pinv := by simpa [Matrix.IsHermitian] using hPinv_pd.isHermitian
  obtain ⟨cP, hcP_pos, hcP⟩ := exists_pos_mul_norm_sq_le_quadForm hPinv_pd
  let V : ℝ → ℝ := fun τ ↦ Q (x τ) τ + (1 / 2 : ℝ) * quadForm Pinv (a_hat τ - a)
  let V' : ℝ → ℝ := fun τ ↦ Qdot (x τ) (a_hat τ) τ - ⟪a_hat τ - a, g (x τ) (a_hat τ) τ⟫
  have ha_cont : ContinuousOn a_hat (Ici (0 : ℝ)) := fun t ht ↦
    (ha_deriv t ht).continuousAt.continuousWithinAt
  have hQ_cont : ContinuousOn (fun t ↦ Q (x t) t) (Ici (0 : ℝ)) := fun t ht ↦
    (hQ_deriv t ht).continuousAt.continuousWithinAt
  have hρQ_nn : ∀ t ≥ (0 : ℝ), 0 ≤ ρ (Q (x t) t) := fun t ht ↦ by
    rcases eq_or_lt_of_le (hQ_nn (x t) t ht) with heq | hpos
    · rw [← heq, hρ_zero]
    · exact (hρ_pos _ hpos).le
  obtain ⟨hV_le, hρQ_int, _⟩ := lyapunov_nonneg_antitone_and_integrableOn (V := V) (V' := V')
    (g := fun t ↦ ρ (Q (x t) t))
    (fun t ht ↦ add_nonneg (hQ_nn (x t) t ht)
      (mul_nonneg (by norm_num) (quadForm_nonneg hPinv_pd.posSemidef _)))
    (fun t ht ↦ by
      refine ((hQ_deriv t ht).fun_add
        (hasDerivAt_half_quadForm_neg_mulVec hPinv_sym hPinv_P (ha_deriv t ht))).congr_deriv ?_
      dsimp [V']; ring)
    (hQdot_cont.sub ((ha_cont.sub (continuousOn_const (c := a))).inner hg_cont))
    (hρ_cont.comp_continuousOn hQ_cont) hρQ_nn
    (fun t ht ↦ by
      have htan := convex_tangent_le_of_hasGradientAt (hQdot_conv t ht) (hQdot_grad t ht) a
      have hid := hideal t ht; dsimp [V']; linarith)
  have hQ_bd : ∀ t ≥ (0 : ℝ), Q (x t) t ≤ V 0 := fun t ht ↦ by
    have hq_nn : 0 ≤ (1 / 2 : ℝ) * quadForm Pinv (a_hat t - a) :=
      mul_nonneg (by norm_num) (quadForm_nonneg hPinv_pd.posSemidef _)
    have hVt := hV_le t ht
    change Q (x t) t + (1 / 2 : ℝ) * quadForm Pinv (a_hat t - a) ≤ V 0 at hVt
    linarith
  obtain ⟨B_x, hB_x_nn, hx_rad⟩ := hQ_rad (V 0)
  have hx_bd : ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ B_x := fun t ht ↦ hx_rad (x t) t ht (hQ_bd t ht)
  let B_a : ℝ := Real.sqrt (2 * V 0 / cP)
  have ha_bd : ∀ t ≥ (0 : ℝ), ‖a_hat t - a‖ ≤ B_a := fun t ht ↦
    norm_le_sqrt_two_div_of_half_quadForm_le hcP_pos (hcP _)
      (by
        have hVt := hV_le t ht
        have hQ_t_nn := hQ_nn (x t) t ht
        change Q (x t) t + (1 / 2 : ℝ) * quadForm Pinv (a_hat t - a) ≤ V 0 at hVt
        linarith)
  obtain ⟨M_x, hM_x_nn, hx'_bd_ball⟩ := hx'_loc (max B_x (B_a + ‖a‖)) (le_max_of_le_left hB_x_nn)
  have hx'_bd : ∀ t ≥ (0 : ℝ), ‖x' t‖ ≤ M_x := fun t ht ↦
    hx'_bd_ball t ht ((hx_bd t ht).trans (le_max_left _ _))
      ((norm_sub_le_add_of_bounds (ha_bd t ht) le_rfl).trans (le_max_right _ _))
  exact ⟨hQ_bd, ⟨B_x, hB_x_nn, hx_bd⟩, ⟨B_a, Real.sqrt_nonneg _, ha_bd⟩, hρQ_int,
    local_Q_tendsto_zero_of_lyapunov hB_x_nn hM_x_nn hQ_nn hQ_uc hQ_bd hx_bd hx_deriv hx'_bd
      hρ_cont hρ_pos hρQ_int⟩

/-- **Maximal-interval integral bound for the first-order integral velocity gradient algorithm**
(Proposition 2.2, label: `prop:sg_nonloc`, under Assumptions 2.5–2.7 label: `assmp:sg3`,
label: `assmp:sg4`, label: `assmp:sg5`): on `[0, T_x)` (without assuming `x` is bounded), for
convex nonnegative `R(x, ·, t)` obeying `R(x(t), a, t) ≤ μ(t)` with `∫₀ᵗ μ ≤ M_μ` and adaptation
law `a_hat' = -P ∇_{a_hat} R`:
`(1/2) ã(t)ᵀ P⁻¹ ã(t) + ∫₀ᵗ R ≤ (1/2) ã(0)ᵀ P⁻¹ ã(0) + ∫₀ᵗ μ`, `∫₀ᵗ R ≤ W(0) + M_μ`, and
`a_hat` remains uniformly bounded on `[0, T_x)`. -/
theorem integral_velocityGradient_bound
    {R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {μ : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)} {a_hat : ℝ → EuclideanSpace ℝ (Fin p)}
    {P Pinv : Matrix (Fin p) (Fin p) ℝ} {a : EuclideanSpace ℝ (Fin p)} {T_x M_μ : ℝ}
    (hPinv_pd : Pinv.PosDef) (hPinv_P : Pinv * P = 1)
    (hR_nn : ∀ t ∈ Ico (0 : ℝ) T_x, 0 ≤ R (x t) (a_hat t) t)
    (hR_cont : ContinuousOn (fun t ↦ R (x t) (a_hat t) t) (Ico (0 : ℝ) T_x))
    (hμ_cont : ContinuousOn μ (Ico (0 : ℝ) T_x))
    (hμ_int : ∀ t ∈ Ico (0 : ℝ) T_x, ∫ τ in (0 : ℝ)..t, μ τ ≤ M_μ)
    (hR_conv : ∀ t ∈ Ico (0 : ℝ) T_x, ConvexOn ℝ Set.univ (fun θ ↦ R (x t) θ t))
    (hR_grad : ∀ t ∈ Ico (0 : ℝ) T_x,
      HasGradientAt (fun θ ↦ R (x t) θ t) (g (x t) (a_hat t) t) (a_hat t))
    (ha_deriv : ∀ t ∈ Ico (0 : ℝ) T_x, HasDerivAt a_hat
      (-(EuclideanSpace.equiv (Fin p) ℝ).symm (P.mulVec (g (x t) (a_hat t) t).ofLp)) t)
    (hg_cont : ContinuousOn (fun t ↦ g (x t) (a_hat t) t) (Ico (0 : ℝ) T_x))
    (hideal : ∀ t ∈ Ico (0 : ℝ) T_x, R (x t) a t ≤ μ t) :
    (∀ t ∈ Ico (0 : ℝ) T_x,
      (1 / 2 : ℝ) * quadForm Pinv (a_hat t - a) + ∫ τ in (0 : ℝ)..t, R (x τ) (a_hat τ) τ ≤
        (1 / 2 : ℝ) * quadForm Pinv (a_hat 0 - a) + ∫ τ in (0 : ℝ)..t, μ τ) ∧
    (∀ t ∈ Ico (0 : ℝ) T_x,
      ∫ τ in (0 : ℝ)..t, R (x τ) (a_hat τ) τ ≤
        (1 / 2 : ℝ) * quadForm Pinv (a_hat 0 - a) + M_μ) ∧
    (∃ B_a ≥ (0 : ℝ), ∀ t ∈ Ico (0 : ℝ) T_x, ‖a_hat t - a‖ ≤ B_a) := by
  have hPinv_sym : Pinvᵀ = Pinv := by simpa [Matrix.IsHermitian] using hPinv_pd.isHermitian
  obtain ⟨cP, hcP_pos, hcP⟩ := exists_pos_mul_norm_sq_le_quadForm hPinv_pd
  let W : ℝ → ℝ := fun τ ↦ (1 / 2 : ℝ) * quadForm Pinv (a_hat τ - a)
  let W' : ℝ → ℝ := fun τ ↦ -⟪a_hat τ - a, g (x τ) (a_hat τ) τ⟫
  have ha_cont : ContinuousOn a_hat (Ico (0 : ℝ) T_x) := fun t ht ↦
    (ha_deriv t ht).continuousAt.continuousWithinAt
  have hW'_cont : ContinuousOn W' (Ico (0 : ℝ) T_x) :=
    ((ha_cont.sub (continuousOn_const (c := a))).inner hg_cont).neg
  have hbound : ∀ t ∈ Ico (0 : ℝ) T_x,
      W t + ∫ τ in (0 : ℝ)..t, R (x τ) (a_hat τ) τ ≤ W 0 + ∫ τ in (0 : ℝ)..t, μ τ := by
    intro t ht
    have hsub : Icc (0 : ℝ) t ⊆ Ico (0 : ℝ) T_x := fun τ hτ ↦ ⟨hτ.1, hτ.2.trans_lt ht.2⟩
    have hW'_int : IntervalIntegrable W' volume 0 t :=
      (hW'_cont.mono hsub).intervalIntegrable_of_Icc ht.1
    have hR_int : IntervalIntegrable (fun τ ↦ R (x τ) (a_hat τ) τ) volume 0 t :=
      (hR_cont.mono hsub).intervalIntegrable_of_Icc ht.1
    have hμ_int' : IntervalIntegrable μ volume 0 t :=
      (hμ_cont.mono hsub).intervalIntegrable_of_Icc ht.1
    have hftc : ∫ τ in (0 : ℝ)..t, W' τ = W t - W 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ hτ ↦
        hasDerivAt_half_quadForm_neg_mulVec hPinv_sym hPinv_P
          (ha_deriv τ (hsub (by rwa [uIcc_of_le ht.1] at hτ)))) hW'_int
    have hmono := intervalIntegral.integral_mono_on ht.1 hW'_int (hμ_int'.sub hR_int)
      fun τ hτ ↦ by
        have htan := convex_tangent_le_of_hasGradientAt
          (hR_conv τ (hsub hτ)) (hR_grad τ (hsub hτ)) a
        have hid := hideal τ (hsub hτ); dsimp [W']; linarith
    rw [hftc, intervalIntegral.integral_sub hμ_int' hR_int] at hmono; linarith
  refine ⟨hbound, fun t ht ↦ ?_, ⟨Real.sqrt (2 * (W 0 + M_μ) / cP), Real.sqrt_nonneg _,
    fun t ht ↦ norm_le_sqrt_two_div_of_half_quadForm_le hcP_pos (hcP _) ?_⟩⟩
  · have hW_nn : 0 ≤ (1 / 2 : ℝ) * quadForm Pinv (a_hat t - a) :=
      mul_nonneg (by norm_num) (quadForm_nonneg hPinv_pd.posSemidef _)
    have hb := hbound t ht
    change (1 / 2 : ℝ) * quadForm Pinv (a_hat t - a) +
      ∫ τ in (0 : ℝ)..t, R (x τ) (a_hat τ) τ ≤
      (1 / 2 : ℝ) * quadForm Pinv (a_hat 0 - a) + ∫ τ in (0 : ℝ)..t, μ τ at hb
    linarith [hμ_int t ht]
  · have hR_int_nn : 0 ≤ ∫ τ in (0 : ℝ)..t, R (x τ) (a_hat τ) τ :=
      intervalIntegral.integral_nonneg ht.1 fun τ hτ ↦ hR_nn τ ⟨hτ.1, hτ.2.trans_lt ht.2⟩
    have hb := hbound t ht
    change (1 / 2 : ℝ) * quadForm Pinv (a_hat t - a) +
      ∫ τ in (0 : ℝ)..t, R (x τ) (a_hat τ) τ ≤ W 0 + ∫ τ in (0 : ℝ)..t, μ τ at hb
    linarith [hμ_int t ht]

/-- **Global convergence for the first-order integral velocity gradient algorithm**
(Proposition 2.2, label: `prop:sg_nonloc`): on `[0, ∞)`, for nonnegative ball-uniformly continuous
`R(x, θ, t)` convex in `θ` with locally bounded gradient `g = ∇_θ R`, ideal loss
`R(x(t), a, t) ≤ μ(t)` (`∫₀ᵗ μ ≤ M_μ`), adaptation law `a_hat' = -P g(x, a_hat, t)`, and bounded
state `x` with locally bounded derivative `x'`: `a_hat` remains bounded,
`∫₀ᵗ R ≤ (1/2) ã(0)ᵀ P⁻¹ ã(0) + ∫₀ᵗ μ`, `R(x, a_hat, t) ∈ L¹`, and `R(x(t), a_hat(t), t) → 0`. -/
theorem integral_velocityGradient_convergence
    {R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {μ : ℝ → ℝ} {x x' : ℝ → EuclideanSpace ℝ (Fin n)} {a_hat : ℝ → EuclideanSpace ℝ (Fin p)}
    {P Pinv : Matrix (Fin p) (Fin p) ℝ} {a : EuclideanSpace ℝ (Fin p)} {M_μ B_x : ℝ}
    (hPinv_pd : Pinv.PosDef) (hPinv_P : Pinv * P = 1)
    (hB_x : 0 ≤ B_x) (hx_bd : ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ B_x)
    (hx_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt x (x' t) t)
    (hx'_loc : ∀ B ≥ (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ),
      ‖x t‖ ≤ B → ‖a_hat t‖ ≤ B → ‖x' t‖ ≤ M)
    (hR_nn : ∀ u θ, ∀ t ≥ (0 : ℝ), 0 ≤ R u θ t)
    (hR_uc : ∀ B ≥ (0 : ℝ),
      UniformContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) × ℝ ↦
        R q.1 q.2.1 q.2.2) (Metric.closedBall 0 B ×ˢ Metric.closedBall 0 B ×ˢ Ici (0 : ℝ)))
    (hμ_cont : ContinuousOn μ (Ici (0 : ℝ)))
    (hμ_int : ∀ t ≥ (0 : ℝ), ∫ τ in (0 : ℝ)..t, μ τ ≤ M_μ)
    (hR_conv : ∀ t ≥ (0 : ℝ), ConvexOn ℝ Set.univ (fun θ ↦ R (x t) θ t))
    (hR_grad : ∀ t ≥ (0 : ℝ),
      HasGradientAt (fun θ ↦ R (x t) θ t) (g (x t) (a_hat t) t) (a_hat t))
    (hg_loc : ∀ B ≥ (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ u θ, ‖u‖ ≤ B → ‖θ‖ ≤ B →
      ∀ t ≥ (0 : ℝ), ‖g u θ t‖ ≤ M)
    (ha_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt a_hat
      (-(EuclideanSpace.equiv (Fin p) ℝ).symm (P.mulVec (g (x t) (a_hat t) t).ofLp)) t)
    (hg_cont : ContinuousOn (fun t ↦ g (x t) (a_hat t) t) (Ici (0 : ℝ)))
    (hideal : ∀ t ≥ (0 : ℝ), R (x t) a t ≤ μ t) :
    (∀ t ≥ (0 : ℝ),
      ∫ τ in (0 : ℝ)..t, R (x τ) (a_hat τ) τ ≤
        (1 / 2 : ℝ) * quadForm Pinv (a_hat 0 - a) + ∫ τ in (0 : ℝ)..t, μ τ) ∧
    (∃ B_a ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖a_hat t - a‖ ≤ B_a) ∧
    IntegrableOn (fun t ↦ R (x t) (a_hat t) t) (Ici (0 : ℝ)) volume ∧
    Tendsto (fun t ↦ R (x t) (a_hat t) t) atTop (𝓝 0) := by
  obtain ⟨cP, hcP_pos, hcP⟩ := exists_pos_mul_norm_sq_le_quadForm hPinv_pd
  let W : ℝ → ℝ := fun τ ↦ (1 / 2 : ℝ) * quadForm Pinv (a_hat τ - a)
  have hR_cont := continuousOn_comp_two_balls_time hB_x hR_uc hx_bd
    (fun t ht ↦ (hx_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (ha_deriv t ht).continuousAt.continuousWithinAt)
  have hbound : ∀ t ≥ (0 : ℝ),
      W t + ∫ τ in (0 : ℝ)..t, R (x τ) (a_hat τ) τ ≤ W 0 + ∫ τ in (0 : ℝ)..t, μ τ := fun t ht ↦
    (integral_velocityGradient_bound (T_x := t + 1) hPinv_pd hPinv_P
      (fun τ hτ ↦ hR_nn (x τ) (a_hat τ) τ hτ.1) (hR_cont.mono fun τ hτ ↦ hτ.1)
      (hμ_cont.mono fun τ hτ ↦ hτ.1) (fun τ hτ ↦ hμ_int τ hτ.1)
      (fun τ hτ ↦ hR_conv τ hτ.1) (fun τ hτ ↦ hR_grad τ hτ.1)
      (fun τ hτ ↦ ha_deriv τ hτ.1) (hg_cont.mono fun τ hτ ↦ hτ.1) (fun τ hτ ↦ hideal τ hτ.1)).1
      t ⟨ht, by linarith⟩
  have hQ_bound : ∀ t ≥ (0 : ℝ),
      ∫ τ in (0 : ℝ)..t, R (x τ) (a_hat τ) τ ≤ W 0 + ∫ τ in (0 : ℝ)..t, μ τ := fun t ht ↦ by
    have hW_nn : 0 ≤ W t := mul_nonneg (by norm_num) (quadForm_nonneg hPinv_pd.posSemidef _)
    linarith [hbound t ht]
  let B_a : ℝ := Real.sqrt (2 * (W 0 + M_μ) / cP)
  have ha_bd : ∀ t ≥ (0 : ℝ), ‖a_hat t - a‖ ≤ B_a := fun t ht ↦
    norm_le_sqrt_two_div_of_half_quadForm_le hcP_pos (hcP _) (by
      have hR_int_nn : 0 ≤ ∫ τ in (0 : ℝ)..t, R (x τ) (a_hat τ) τ :=
        intervalIntegral.integral_nonneg ht fun τ hτ ↦ hR_nn (x τ) (a_hat τ) τ hτ.1
      have hb := hbound t ht
      change (1 / 2 : ℝ) * quadForm Pinv (a_hat t - a) +
        ∫ τ in (0 : ℝ)..t, R (x τ) (a_hat τ) τ ≤ W 0 + ∫ τ in (0 : ℝ)..t, μ τ at hb
      linarith [hμ_int t ht])
  have hR_L1 := integrableOn_Ici_of_nonneg_interval_le (C := W 0 + M_μ) hR_cont
    (fun t ht ↦ hR_nn (x t) (a_hat t) t ht) (fun t ht ↦ by linarith [hQ_bound t ht, hμ_int t ht])
  let B_all := max B_x (B_a + ‖a‖)
  have hB_all : 0 ≤ B_all := le_max_of_le_left hB_x
  have hx_all : ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ B_all := fun t ht ↦ (hx_bd t ht).trans (le_max_left _ _)
  have ha_all : ∀ t ≥ (0 : ℝ), ‖a_hat t‖ ≤ B_all := fun t ht ↦
    (norm_sub_le_add_of_bounds (ha_bd t ht) le_rfl).trans (le_max_right _ _)
  obtain ⟨M_x, hM_x_nn, hx'_bd_ball⟩ := hx'_loc B_all hB_all
  obtain ⟨M_g, hM_g_nn, hg_bd_ball⟩ := hg_loc B_all hB_all
  obtain ⟨C_P, hC_P_nn, hC_P⟩ := mulVec_norm_le_const P
  have hx_uc := uniformContinuousOn_of_hasDerivAt_norm_le hM_x_nn hx_deriv
    (fun t ht ↦ hx'_bd_ball t ht (hx_all t ht) (ha_all t ht))
  have ha_uc := uniformContinuousOn_of_hasDerivAt_norm_le (mul_nonneg hC_P_nn hM_g_nn) ha_deriv
    (fun t ht ↦ by
      rw [norm_neg]
      exact (hC_P _).trans (mul_le_mul_of_nonneg_left
        (hg_bd_ball (x t) (a_hat t) (hx_all t ht) (ha_all t ht) t ht) hC_P_nn))
  exact ⟨hQ_bound, ⟨B_a, Real.sqrt_nonneg _, ha_bd⟩, hR_L1,
    barbalat_tendsto_zero hR_L1
      (uniformContinuousOn_comp_two_balls_uc hB_all hR_uc hx_all ha_all hx_uc ha_uc)⟩

end FirstOrderVelocityGradient

/-! ### 4. Momentum Slotine–Li Adaptive Controller (Proposition 5.1) -/

section MomentumSlotineLi

variable {m p : ℕ}

private lemma momentum_slotineLi_cross_le {η γ β μ ε s_t w : ℝ}
    (hη : 0 < η) (hγ : 0 < γ) (hβ : 0 < β) (hμ : 0 < μ)
    (h1mε : 1 - ε = γ / (η * β * μ)) :
    2 * |s_t| * w ≤ (1 - ε) * η * s_t ^ 2 + (β * μ / γ) * w ^ 2 := by
  set c₁ := (1 - ε) * η
  have h2cw : 2 * c₁ * |s_t| * w ≤ c₁ ^ 2 * s_t ^ 2 + w ^ 2 := by
    have hexp : (c₁ * |s_t| - w) ^ 2 = c₁ ^ 2 * s_t ^ 2 - 2 * c₁ * |s_t| * w + w ^ 2 := by
      rw [sub_sq, mul_pow, sq_abs]; ring
    linarith [sq_nonneg (c₁ * |s_t| - w)]
  have hprod : c₁ * (β * μ / γ) = 1 := by
    dsimp [c₁]; rw [h1mε]; field_simp [hη.ne', hβ.ne', hγ.ne', hμ.ne']
  have hmul := mul_le_mul_of_nonneg_left h2cw (show 0 ≤ β * μ / γ by positivity)
  have hL : (β * μ / γ) * (2 * c₁ * |s_t| * w) = (c₁ * (β * μ / γ)) * (2 * |s_t| * w) := by ring
  have hR : (β * μ / γ) * (c₁ ^ 2 * s_t ^ 2 + w ^ 2) =
      (c₁ * (β * μ / γ)) * (c₁ * s_t ^ 2) + (β * μ / γ) * w ^ 2 := by ring
  rw [hL, hR, hprod, one_mul, one_mul] at hmul; exact hmul

/-- **Momentum Slotine–Li adaptive controller (first-order representation; Proposition 5.1,
label: `prop:anna`)**:
coupled to `IsSlidingSystem lam x x_d s` with bounded `x_d`, locally bounded regressor
`IsRegressorLocallyBounded Y`, sliding dynamics `s' = -η s + ⟪Y(x, t), a_hat - a⟫`, and momentum
adaptation `v_hat' = -γ s • Y(x, t)`, `a_hat' = β (1 + μ ‖Y(x, t)‖^2) • (v_hat - a_hat)` with
`μ > γ / (η * β)`. Concludes uniform boundedness of `(s, v_hat, a_hat, x, a_hat')`, `s ∈ L²`,
`a_hat - v_hat ∈ L²`, `s(t) → 0`, and `x(t) - x_d(t) → 0`. -/
theorem momentum_slotineLi_convergence
    {s : ℝ → ℝ} {x x_d : ℝ → EuclideanSpace ℝ (Fin (m + 1))}
    {Y : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → EuclideanSpace ℝ (Fin p)}
    {a_hat v_hat : ℝ → EuclideanSpace ℝ (Fin p)} {a : EuclideanSpace ℝ (Fin p)}
    {lam η γ β μ B_d : ℝ}
    (hη : 0 < η) (hγ : 0 < γ) (hβ : 0 < β) (hμ : γ / (η * β) < μ)
    (hsys : IsSlidingSystem lam x x_d s)
    (hB_d : 0 ≤ B_d) (hx_d : ∀ t ≥ (0 : ℝ), ‖x_d t‖ ≤ B_d)
    (hY_loc : IsRegressorLocallyBounded Y)
    (hs_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt s (-η * s t + ⟪Y (x t) t, a_hat t - a⟫) t)
    (hv_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt v_hat (-(γ * s t) • Y (x t) t) t)
    (ha_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt a_hat ((β * (1 + μ * ‖Y (x t) t‖ ^ 2)) • (v_hat t - a_hat t)) t)
    (hY_cont : ContinuousOn (fun t ↦ Y (x t) t) (Ici (0 : ℝ))) :
    (∃ B ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ),
      |s t| ≤ B ∧ ‖v_hat t - a‖ ≤ B ∧ ‖a_hat t - v_hat t‖ ≤ B ∧ ‖x t‖ ≤ B ∧
        ‖(β * (1 + μ * ‖Y (x t) t‖ ^ 2)) • (v_hat t - a_hat t)‖ ≤ B) ∧
    IntegrableOn (fun t ↦ s t ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ ‖a_hat t - v_hat t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
    Tendsto s atTop (𝓝 0) ∧
    Tendsto (fun t ↦ x t - x_d t) atTop (𝓝 0) := by
  have hμ_pos : 0 < μ := (div_pos hγ (mul_pos hη hβ)).trans hμ
  set ε : ℝ := 1 - γ / (η * β * μ)
  have hε_pos : 0 < ε := by
    have hlt : γ / (η * β * μ) < 1 := by
      rw [div_lt_one (by positivity)]; have := (div_lt_iff₀ (mul_pos hη hβ)).mp hμ; nlinarith
    dsimp [ε]; linarith
  have h1mε_eq : 1 - ε = γ / (η * β * μ) := by dsimp [ε]; ring
  let V : ℝ → ℝ := fun τ ↦ (1 / 2 : ℝ) * s τ ^ 2 +
    ((1 / (2 * γ)) * ‖v_hat τ - a‖ ^ 2 + (1 / (2 * γ)) * ‖a_hat τ - v_hat τ‖ ^ 2)
  let V' : ℝ → ℝ := fun t ↦ -η * s t ^ 2 -
    (β / γ) * (1 + μ * ‖Y (x t) t‖ ^ 2) * ‖a_hat t - v_hat t‖ ^ 2 +
    2 * s t * ⟪a_hat t - v_hat t, Y (x t) t⟫
  let g : ℝ → ℝ := fun t ↦ ε * η * s t ^ 2 + (β / γ) * ‖a_hat t - v_hat t‖ ^ 2
  have hs_cont : ContinuousOn s (Ici (0 : ℝ)) := fun t ht ↦
    (hs_deriv t ht).continuousAt.continuousWithinAt
  have ha_cont : ContinuousOn a_hat (Ici (0 : ℝ)) := fun t ht ↦
    (ha_deriv t ht).continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn v_hat (Ici (0 : ℝ)) := fun t ht ↦
    (hv_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨hV_le, hg_int, _⟩ := lyapunov_nonneg_antitone_and_integrableOn (V := V) (V' := V')
    (g := g) (fun t _ ↦ by dsimp [V]; positivity)
    (fun t ht ↦ by
      have h1 : HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * s τ ^ 2)
          (s t * (-η * s t + ⟪Y (x t) t, a_hat t - a⟫)) t := by
        refine (((hs_deriv t ht).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv ?_; ring
      have hv_smul : HasDerivAt v_hat ((-γ) • (s t • Y (x t) t)) t :=
        (hv_deriv t ht).congr_deriv (by rw [smul_smul]; congr 1; ring)
      have hmom := hasDerivAt_momentum_euc (a := a) hγ hv_smul (ha_deriv t ht)
      refine (h1.fun_add hmom).congr_deriv ?_
      dsimp [V']
      rw [inner_smul_right, inner_smul_right, real_inner_comm (a_hat t - a) (Y (x t) t)]; ring)
    (((continuousOn_const.mul (hs_cont.pow 2)).sub
      ((continuousOn_const.mul (continuousOn_const.add
        (continuousOn_const.mul (hY_cont.norm.pow 2)))).mul ((ha_cont.sub hv_cont).norm.pow 2))).add
      ((continuousOn_const.mul hs_cont).mul ((ha_cont.sub hv_cont).inner hY_cont)))
    ((continuousOn_const.mul (hs_cont.pow 2)).add
      (continuousOn_const.mul ((ha_cont.sub hv_cont).norm.pow 2)))
    (fun t _ ↦ by dsimp [g]; positivity)
    (fun t _ ↦ by
      set w := ‖a_hat t - v_hat t‖ * ‖Y (x t) t‖
      have hCS : 2 * s t * ⟪a_hat t - v_hat t, Y (x t) t⟫ ≤ 2 * |s t| * w := by
        have h1 : s t * ⟪a_hat t - v_hat t, Y (x t) t⟫ ≤
            |s t| * |⟪a_hat t - v_hat t, Y (x t) t⟫| := by rw [← abs_mul]; exact le_abs_self _
        nlinarith [abs_nonneg (s t), abs_real_inner_le_norm (a_hat t - v_hat t) (Y (x t) t)]
      have hcross := momentum_slotineLi_cross_le hη hγ hβ hμ_pos h1mε_eq (s_t := s t) (w := w)
      have hN_split : (β / γ) * (1 + μ * ‖Y (x t) t‖ ^ 2) * ‖a_hat t - v_hat t‖ ^ 2 =
          (β / γ) * ‖a_hat t - v_hat t‖ ^ 2 + (β * μ / γ) * w ^ 2 := by dsimp [w]; ring
      dsimp only [V', g]
      linarith [show η * s t ^ 2 = ε * η * s t ^ 2 + (1 - ε) * η * s t ^ 2 by ring])
  have hs_L2 := integrableOn_of_le_const_mul (f := fun t ↦ s t ^ 2) (mul_pos hε_pos hη)
    (hs_cont.pow 2) (fun _ _ ↦ sq_nonneg _)
    (fun t _ ↦ by dsimp [g]; linarith [show 0 ≤ (β / γ) * ‖a_hat t - v_hat t‖ ^ 2 by positivity])
    hg_int
  have hdiff_L2 := integrableOn_of_le_const_mul (f := fun t ↦ ‖a_hat t - v_hat t‖ ^ 2)
    (div_pos hβ hγ) ((ha_cont.sub hv_cont).norm.pow 2) (fun _ _ ↦ sq_nonneg _)
    (fun t _ ↦ by dsimp [g]; linarith [show 0 ≤ ε * η * s t ^ 2 by positivity]) hg_int
  let B₀ : ℝ := max (Real.sqrt (2 * V 0)) (Real.sqrt (2 * γ * V 0))
  have hbd₀ : ∀ t ≥ (0 : ℝ), |s t| ≤ B₀ ∧ ‖v_hat t - a‖ ≤ B₀ ∧ ‖a_hat t - v_hat t‖ ≤ B₀ := by
    intro t ht
    have hVt := hV_le t ht
    change (1 / 2 : ℝ) * s t ^ 2 +
      ((1 / (2 * γ)) * ‖v_hat t - a‖ ^ 2 + (1 / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2) ≤ V 0 at hVt
    refine ⟨?_, (norm_le_sqrt_two_mul_of_inv_two_mul_sq_le hγ (by
        linarith [show 0 ≤ (1 / 2 : ℝ) * s t ^ 2 +
          (1 / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2 by positivity])).trans (le_max_right _ _),
      (norm_le_sqrt_two_mul_of_inv_two_mul_sq_le hγ (by
        linarith [show 0 ≤ (1 / 2 : ℝ) * s t ^ 2 +
          (1 / (2 * γ)) * ‖v_hat t - a‖ ^ 2 by positivity])).trans (le_max_right _ _)⟩
    have hs2 : s t ^ 2 ≤ 2 * V 0 := by
      linarith [show 0 ≤ (1 / (2 * γ)) * ‖v_hat t - a‖ ^ 2 +
        (1 / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2 by positivity]
    rw [← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_le_sqrt hs2).trans (le_max_left _ _)
  have ha_sub_bd : ∀ t ≥ (0 : ℝ), ‖a_hat t - a‖ ≤ 2 * B₀ := fun t ht ↦ by
    have hsplit : a_hat t - a = (a_hat t - v_hat t) + (v_hat t - a) := by abel
    rw [hsplit]; exact (norm_add_le _ _).trans (by linarith [(hbd₀ t ht).2.1, (hbd₀ t ht).2.2])
  obtain ⟨⟨B_x, hB_x_nn, hx_bd⟩, ⟨B_Y, hB_Y_nn, hY_bd⟩, _, hs_lim, hx_lim⟩ :=
    linearSliding_bootstrap hη hsys hB_d hx_d hY_loc (le_max_of_le_left (Real.sqrt_nonneg _))
      (fun t ht ↦ (hbd₀ t ht).1) (by positivity) ha_sub_bd hs_deriv hs_L2
  let B_a' := β * (1 + μ * B_Y ^ 2) * B₀
  have ha'_bd : ∀ t ≥ (0 : ℝ),
      ‖(β * (1 + μ * ‖Y (x t) t‖ ^ 2)) • (v_hat t - a_hat t)‖ ≤ B_a' := fun t ht ↦ by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev]
    have hY2 : ‖Y (x t) t‖ ^ 2 ≤ B_Y ^ 2 := by nlinarith [hY_bd t ht, norm_nonneg (Y (x t) t)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith) hβ.le) (hbd₀ t ht).2.2
      (norm_nonneg _) (by positivity)
  refine ⟨⟨max (max B₀ B_x) B_a', le_max_of_le_right (by positivity), fun t ht ↦
    ⟨(hbd₀ t ht).1.trans ((le_max_left _ _).trans (le_max_left _ _)),
     (hbd₀ t ht).2.1.trans ((le_max_left _ _).trans (le_max_left _ _)),
     (hbd₀ t ht).2.2.trans ((le_max_left _ _).trans (le_max_left _ _)),
     (hx_bd t ht).trans ((le_max_right _ _).trans (le_max_left _ _)),
     (ha'_bd t ht).trans (le_max_right _ _)⟩⟩, hs_L2, hdiff_L2, hs_lim, hx_lim⟩

/-- **Momentum Slotine–Li adaptive controller (second-order Euler–Lagrange ODE; Proposition 5.1,
label: `prop:anna`)**:
for a solution `(x, a_hat, a_hat')` of the second-order momentum ODE
`a_hat'' + (β N - N' / N) • a_hat' = -(γ β N) • (s • Y(x, t))` with
`N(t) = 1 + μ ‖Y(x(t), t)‖^2`, `μ > γ / (η * β)`, coupled to `IsSlidingSystem lam x x_d s` with
bounded `x_d` and locally bounded regressor `Y`, setting
`v_hat(t) := a_hat(t) + (β N(t))⁻¹ • a_hat'(t)` yields uniform boundedness of
`(s, v_hat, a_hat, x, a_hat')`, `s ∈ L²`, `a_hat - v_hat ∈ L²`, `s(t) → 0`, and
`x(t) - x_d(t) → 0`. -/
theorem momentum_slotineLi_secondOrder_convergence
    {s N' : ℝ → ℝ} {x x_d : ℝ → EuclideanSpace ℝ (Fin (m + 1))}
    {Y : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → EuclideanSpace ℝ (Fin p)}
    {a_hat a_hat' : ℝ → EuclideanSpace ℝ (Fin p)} {a : EuclideanSpace ℝ (Fin p)}
    {lam η γ β μ B_d : ℝ}
    (hη : 0 < η) (hγ : 0 < γ) (hβ : 0 < β) (hμ : γ / (η * β) < μ)
    (hsys : IsSlidingSystem lam x x_d s)
    (hB_d : 0 ≤ B_d) (hx_d : ∀ t ≥ (0 : ℝ), ‖x_d t‖ ≤ B_d)
    (hY_loc : IsRegressorLocallyBounded Y)
    (hs_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt s (-η * s t + ⟪Y (x t) t, a_hat t - a⟫) t)
    (hN_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt (fun τ ↦ 1 + μ * ‖Y (x τ) τ‖ ^ 2) (N' t) t)
    (ha_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt a_hat (a_hat' t) t)
    (ha'_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt a_hat'
      (-((β * (1 + μ * ‖Y (x t) t‖ ^ 2) - N' t / (1 + μ * ‖Y (x t) t‖ ^ 2)) • a_hat' t) -
        (γ * β * (1 + μ * ‖Y (x t) t‖ ^ 2)) • (s t • Y (x t) t)) t)
    (hY_cont : ContinuousOn (fun t ↦ Y (x t) t) (Ici (0 : ℝ))) :
    let v_hat : ℝ → EuclideanSpace ℝ (Fin p) :=
      fun t ↦ a_hat t + (β * (1 + μ * ‖Y (x t) t‖ ^ 2))⁻¹ • a_hat' t
    (∃ B ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ),
      |s t| ≤ B ∧ ‖v_hat t - a‖ ≤ B ∧ ‖a_hat t - v_hat t‖ ≤ B ∧ ‖x t‖ ≤ B ∧ ‖a_hat' t‖ ≤ B) ∧
    IntegrableOn (fun t ↦ s t ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ ‖a_hat t - v_hat t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
    Tendsto s atTop (𝓝 0) ∧
    Tendsto (fun t ↦ x t - x_d t) atTop (𝓝 0) := by
  have hμ_pos : 0 < μ := (div_pos hγ (mul_pos hη hβ)).trans hμ
  obtain ⟨ha'_eq, hv_deriv_raw⟩ := firstOrder_of_secondOrder_momentum hβ.ne'
    (fun t _ ↦ by positivity) hN_deriv ha_deriv ha'_deriv
  obtain ⟨⟨B, hB_nn, hbd⟩, hs_L2, hdiff_L2, hs_lim, hx_lim⟩ :=
    momentum_slotineLi_convergence hη hγ hβ hμ hsys hB_d hx_d hY_loc hs_deriv
      (fun t ht ↦ (hv_deriv_raw t ht).congr_deriv (by rw [smul_smul, neg_smul]))
      (fun t ht ↦ (ha_deriv t ht).congr_deriv (ha'_eq t ht)) hY_cont
  refine ⟨⟨B, hB_nn, fun t ht ↦ ?_⟩, hs_L2, hdiff_L2, hs_lim, hx_lim⟩
  have h := hbd t ht
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by rw [ha'_eq t ht]; exact h.2.2.2.2⟩

end MomentumSlotineLi

end Papers.arxiv_1912_13154
