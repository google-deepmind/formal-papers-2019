module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nicholas M. Boffi and Jean-Jacques E. Slotine, "Implicit Regularization and Momentum Algorithms in
Nonlinearly Parameterized Adaptive Control and Prediction", arXiv:1912.13154v7 (v7),
https://arxiv.org/abs/1912.13154; Neural Computation (2021) 33(3):590-673,
DOI: 10.1162/neco_a_01360 (https://doi.org/10.1162/neco_a_01360). Copyright (c) 2019-2023
Nicholas M. Boffi and Jean-Jacques E. Slotine, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties per Section 5
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_1912_13154.BregmanAdaptation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_1912_13154.SlidingFilter
import Papers.arxiv_1912_13154.VelocityGradient

/-!
# Elastic Velocity Gradient Algorithms (First-Order and Momentum)

This module formalizes Section 7 (Propositions 7.1 and 7.2, with proofs in Appendices F.13 and
F.14) of Boffi and Slotine, *Implicit Regularization and Momentum Algorithms in Nonlinearly
Parameterized Adaptive Control and Prediction* (`arXiv:1912.13154v7`):

1. **First-order local velocity gradient elastic algorithm (Proposition 7.1, Section 7)**:
   under Assumptions 2.3–2.5, for `a_hat' = -P ∇_{a_hat} Qdot(x, a_hat, t) + k (a_bar - a_hat)`
   and `a_bar' = k (a_hat - a_bar)` (`P = Pᵀ > 0`, `k > 0`), the Lyapunov function
   `V = Q(x, t) + (1/2) (a_hat - a)ᵀ P⁻¹ (a_hat - a) + (1/2) (a_bar - a)ᵀ P⁻¹ (a_bar - a)`
   satisfies `V' ≤ -ρ(Q(x, t)) - k (a_hat - a_bar)ᵀ P⁻¹ (a_hat - a_bar)`, yielding boundedness of
   `(x, a_hat, a_bar)`, `a_hat - a_bar ∈ L²`, `ρ(Q) ∈ L¹`, and `Q(x(t), t) → 0`. At the boundary
   `k = 0`, `a_bar` decouples and `a_hat - a_bar ∈ L²` fails
   (`local_velocityGradient_elastic_k_zero_counterexample`).
2. **Local velocity gradient momentum elastic algorithm (Proposition 7.2, Section 7)**:
   for the coupled momentum-elastic dynamics
   `v_hat' = -γ ∇_{a_hat} Qdot(x, a_hat, t) + k_v (v_bar - v_hat)`,
   `v_bar' = k_v (v_hat - v_bar)`,
   `a_hat' = β N(t) (v_hat - a_hat) + k_a β N(t) (a_bar - a_hat)`,
   `a_bar' = k_a β N(t) (a_hat - a_bar)` with `N(t) = 1 + μ N₀(t) ≥ 1`, using the `k_a`-weighted
   Lyapunov function
   `V = Q + (1/(2γ)) ‖v_hat - a‖² + (1/(2γ)) ‖a_hat - v_hat‖² + (k_a/(2γ)) ‖a_hat - a_bar‖² +
   (1/(2γ)) ‖v_bar - a‖²`, under Assumptions 2.3, 2.5, and a `(1 - α)`-margin form of Assumption 6.1
   with `α ∈ (1/2, 1)`, arbitrary `k_a > 0`, and `0 < k_v ≤ 2 (1 - α) β`, all trajectories
   `(x, a_hat, a_bar, v_hat, v_bar)` remain bounded, all three differences `a_hat - a_bar`,
   `a_hat - v_hat`, and `v_hat - v_bar` lie in `L²`, `ρ(Q) ∈ L¹`, and `Q(x(t), t) → 0`.

Slotine–Li and Tyukin specializations of elastic adaptation laws live in `ElasticAlgorithms.lean`.

All declarations live in `namespace Papers.arxiv_1912_13154`.

## Main declarations

- `local_velocityGradient_elastic_convergence`: first-order local velocity gradient elastic
  algorithm (Proposition 7.1, Section 7).
- `local_velocityGradient_elastic_k_zero_counterexample`: boundary counterexample showing `k > 0`
  is required for `a_hat - a_bar ∈ L²` in Proposition 7.1.
- `local_velocityGradient_momentum_elastic_convergence`: local velocity gradient momentum elastic
  algorithm for arbitrary `k_a > 0` (Proposition 7.2, Section 7).
- `local_velocityGradient_momentum_elastic_proof_infeasible`: algebraic witness showing the
  source-proof inequalities in Appendix F.14 have no solution `ε > 0` for `k_a = 10`.

## Source correspondence

All references are to `arXiv:1912.13154v7`:
- Section 7, Proposition 7.1 & Appendix F.13: `local_velocityGradient_elastic_convergence`,
  `local_velocityGradient_elastic_k_zero_counterexample`.
- Section 7, Proposition 7.2 & Appendix F.14: `local_velocityGradient_momentum_elastic_convergence`,
  `local_velocityGradient_momentum_elastic_proof_infeasible`.

## Formalization notes

- **Proposition 7.1**: The source statement allows `k ≥ 0` while asserting `a_hat - a_bar ∈ L²`;
  `local_velocityGradient_elastic_k_zero_counterexample` shows that `k > 0` is strictly necessary
  for `L²` membership.
- **Proposition 7.2**: In the source manuscript, the `v_bar'` equation contains a typo
  `k_v (a_hat - a_bar)` (Appendix F.14 uses `k_v (v_hat - v_bar)`), the statement mixes matrix `P`
  with scalar `γ > 0` and omits Assumption 6.1, and Appendix F.14 omits `1/γ` on `‖a_hat - a_bar‖²`,
  double-counts `-(β N(t) / γ) ‖a_hat - v_hat‖²`, and claims an infeasible Young's inequality
  parameter range for arbitrary `k_a > 0` (witnessed by
  `local_velocityGradient_momentum_elastic_proof_infeasible`). Weighting the `‖a_hat - a_bar‖²`
  Lyapunov term by `k_a / (2γ)` and assuming a `(1 - α)`-margin version of Assumption 6.1
  (`1/2 < α < 1`) with `0 < k_v ≤ 2 (1 - α) β` restores the full convergence and `L²` conclusions
  for arbitrary `k_a > 0`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_1912_13154

/-! ### 1. Analytical Helpers -/

section Helpers

private lemma convex_tangent_le_evg {E : Type*}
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

private lemma uniformContinuousOn_comp_ball_time_evg {E : Type*}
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

private lemma local_Q_tendsto_zero_evg {n : ℕ}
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
  have hQt_uc := uniformContinuousOn_comp_ball_time_evg hB_x hM_x hQ_uc hx_bd hx_deriv hx'_bd
  have hρQ_uc : UniformContinuousOn (fun t ↦ ρ (Q (x t) t)) (Ici (0 : ℝ)) :=
    (isCompact_Icc.uniformContinuousOn_of_continuous hρ_cont.continuousOn).comp hQt_uc
      fun t ht ↦ ⟨hQ_nn (x t) t ht, hQ_le t ht⟩
  exact tendsto_zero_of_tendsto_comp_posDef (fun t ht ↦ hQ_nn (x t) t ht) hQ_le
    hρ_cont.continuousOn (fun q hq ↦ hρ_pos q hq.1) (barbalat_tendsto_zero hρQ_int hρQ_uc)

private lemma norm_le_sqrt_two_div_evg {p : ℕ}
    {Pinv : Matrix (Fin p) (Fin p) ℝ} {w : EuclideanSpace ℝ (Fin p)} {cP C : ℝ}
    (hcP_pos : 0 < cP) (hcP : cP * ‖w‖ ^ 2 ≤ quadForm Pinv w)
    (hle : (1 / 2 : ℝ) * quadForm Pinv w ≤ C) :
    ‖w‖ ≤ Real.sqrt (2 * C / cP) := by
  have hsq : ‖w‖ ^ 2 ≤ 2 * C / cP := by rw [le_div_iff₀ hcP_pos]; linarith
  rw [← Real.sqrt_sq (norm_nonneg w)]; exact Real.sqrt_le_sqrt hsq

private lemma norm_le_sqrt_div_evg {p : ℕ}
    {w : EuclideanSpace ℝ (Fin p)} {c C : ℝ} (hc : 0 < c)
    (hle : c * ‖w‖ ^ 2 ≤ C) :
    ‖w‖ ≤ Real.sqrt (C / c) := by
  have hsq : ‖w‖ ^ 2 ≤ C / c := (le_div_iff₀' hc).mpr hle
  rw [← Real.sqrt_sq (norm_nonneg w)]; exact Real.sqrt_le_sqrt hsq

private lemma hasDerivAt_scaled_norm_sq_evg {p : ℕ}
    {z : ℝ → EuclideanSpace ℝ (Fin p)} {z'_t : EuclideanSpace ℝ (Fin p)} {c t : ℝ}
    (hz : HasDerivAt z z'_t t) :
    HasDerivAt (fun τ ↦ c * ‖z τ‖ ^ 2) (2 * c * ⟪z t, z'_t⟫) t := by
  have hd := hz.inner ℝ hz
  simp only [real_inner_self_eq_norm_sq] at hd
  refine (hd.const_mul c).congr_deriv ?_
  rw [real_inner_comm z'_t (z t)]
  ring

private lemma two_mul_inner_le_weighted_sq {p : ℕ}
    (u w : EuclideanSpace ℝ (Fin p)) {s k_a : ℝ} (hs : 0 < s) :
    -(2 * k_a) * ⟪u, w⟫ ≤ s * ‖u‖ ^ 2 + (k_a ^ 2 / s) * ‖w‖ ^ 2 := by
  have hcs2 : -(2 * k_a) * ⟪u, w⟫ ≤ 2 * |k_a| * (‖u‖ * ‖w‖) := by
    have h1 : -(k_a * ⟪u, w⟫) ≤ |k_a| * |⟪u, w⟫| := by
      rw [← abs_mul]; exact (neg_le_abs _).trans le_rfl
    have h2 : |⟪u, w⟫| ≤ ‖u‖ * ‖w‖ := abs_real_inner_le_norm u w
    nlinarith [abs_nonneg k_a]
  have hsq : 0 ≤ (s * ‖u‖ - |k_a| * ‖w‖) ^ 2 := sq_nonneg _
  have hmul : s * (2 * |k_a| * (‖u‖ * ‖w‖)) ≤
      s * (s * ‖u‖ ^ 2 + (k_a ^ 2 / s) * ‖w‖ ^ 2) := by
    have hr : s * (s * ‖u‖ ^ 2 + (k_a ^ 2 / s) * ‖w‖ ^ 2) =
        s ^ 2 * ‖u‖ ^ 2 + k_a ^ 2 * ‖w‖ ^ 2 := by field_simp [hs.ne']
    have habs : |k_a| ^ 2 = k_a ^ 2 := sq_abs k_a
    rw [hr]; nlinarith
  exact hcs2.trans (le_of_mul_le_mul_left hmul hs)

private lemma hasDerivAt_momentum_elastic_lyapunov {p : ℕ}
    {Qt : ℝ → ℝ} {a_hat a_bar v_hat v_bar : ℝ → EuclideanSpace ℝ (Fin p)}
    {a gt : EuclideanSpace ℝ (Fin p)} {Qdot_t γ β Nt k_a k_v t : ℝ} (hγ : 0 < γ)
    (hQ : HasDerivAt Qt Qdot_t t)
    (hv : HasDerivAt v_hat ((-γ) • gt + k_v • (v_bar t - v_hat t)) t)
    (hvbar : HasDerivAt v_bar (k_v • (v_hat t - v_bar t)) t)
    (ha : HasDerivAt a_hat
      ((β * Nt) • (v_hat t - a_hat t) + (k_a * β * Nt) • (a_bar t - a_hat t)) t)
    (habar : HasDerivAt a_bar ((k_a * β * Nt) • (a_hat t - a_bar t)) t) :
    HasDerivAt
      (fun τ ↦ Qt τ + (1 / (2 * γ)) * ‖v_hat τ - a‖ ^ 2 + (1 / (2 * γ)) * ‖a_hat τ - v_hat τ‖ ^ 2 +
        (k_a / (2 * γ)) * ‖a_hat τ - a_bar τ‖ ^ 2 + (1 / (2 * γ)) * ‖v_bar τ - a‖ ^ 2)
      (Qdot_t - ⟪a_hat t - a, gt⟫ + 2 * ⟪a_hat t - v_hat t, gt⟫ -
        (β * Nt / γ) * ‖a_hat t - v_hat t‖ ^ 2 -
        (2 * k_a * β * Nt / γ) * ⟪a_hat t - v_hat t, a_hat t - a_bar t⟫ -
        (2 * k_a ^ 2 * β * Nt / γ) * ‖a_hat t - a_bar t‖ ^ 2 -
        (k_v / γ) * ‖v_hat t - v_bar t‖ ^ 2 +
        (k_v / γ) * ⟪a_hat t - v_hat t, v_hat t - v_bar t⟫) t := by
  have h1 := hasDerivAt_scaled_norm_sq_evg (c := 1 / (2 * γ)) (hv.sub_const a)
  have h2 := hasDerivAt_scaled_norm_sq_evg (c := 1 / (2 * γ)) (ha.sub hv)
  have h3 := hasDerivAt_scaled_norm_sq_evg (c := k_a / (2 * γ)) (ha.sub habar)
  have h4 := hasDerivAt_scaled_norm_sq_evg (c := 1 / (2 * γ)) (hvbar.sub_const a)
  refine ((((hQ.fun_add h1).fun_add h2).fun_add h3).fun_add h4).congr_deriv ?_
  set u := a_hat t - v_hat t
  set w := a_hat t - a_bar t
  set z := v_hat t - v_bar t
  have hva_eq : v_hat t - a_hat t = -u := by dsimp [u]; abel
  have hba_eq : a_bar t - a_hat t = -w := by dsimp [w]; abel
  have hbv_eq : v_bar t - v_hat t = -z := by dsimp [z]; abel
  have hsplit_a : a_hat t - a = u + (v_hat t - a) := by dsimp [u]; abel
  have hsplit_v : (v_hat t - a) - (v_bar t - a) = z := by dsimp [z]; abel
  have hd1 : 2 * (1 / (2 * γ)) * ⟪v_hat t - a, (-γ) • gt + k_v • (v_bar t - v_hat t)⟫ =
      -⟪v_hat t - a, gt⟫ - (k_v / γ) * ⟪v_hat t - a, z⟫ := by
    rw [hbv_eq, inner_add_right, inner_smul_right, inner_smul_right, inner_neg_right]
    field_simp [hγ.ne']; ring
  have hd4 : 2 * (1 / (2 * γ)) * ⟪v_bar t - a, k_v • (v_hat t - v_bar t)⟫ =
      (k_v / γ) * ⟪v_bar t - a, z⟫ := by
    change 2 * (1 / (2 * γ)) * ⟪v_bar t - a, k_v • z⟫ = _
    rw [inner_smul_right]; field_simp [hγ.ne']
  have hd14_kv : -(k_v / γ) * ⟪v_hat t - a, z⟫ + (k_v / γ) * ⟪v_bar t - a, z⟫ =
      -(k_v / γ) * ‖z‖ ^ 2 := by
    have hinner : ⟪v_hat t - a, z⟫ - ⟪v_bar t - a, z⟫ = ‖z‖ ^ 2 := by
      rw [← inner_sub_left, hsplit_v, real_inner_self_eq_norm_sq]
    calc -(k_v / γ) * ⟪v_hat t - a, z⟫ + (k_v / γ) * ⟪v_bar t - a, z⟫
        = -(k_v / γ) * (⟪v_hat t - a, z⟫ - ⟪v_bar t - a, z⟫) := by ring
      _ = -(k_v / γ) * ‖z‖ ^ 2 := by rw [hinner]
  have hd2 : 2 * (1 / (2 * γ)) *
      ⟪u, (β * Nt) • (v_hat t - a_hat t) + (k_a * β * Nt) • (a_bar t - a_hat t) -
        ((-γ) • gt + k_v • (v_bar t - v_hat t))⟫ =
      -(β * Nt / γ) * ‖u‖ ^ 2 - (k_a * β * Nt / γ) * ⟪u, w⟫ +
        ⟪u, gt⟫ + (k_v / γ) * ⟪u, z⟫ := by
    rw [hva_eq, hba_eq, hbv_eq, inner_sub_right, inner_add_right, inner_add_right,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
      inner_neg_right, inner_neg_right, inner_neg_right, real_inner_self_eq_norm_sq]
    field_simp [hγ.ne']; ring
  have hd3 : 2 * (k_a / (2 * γ)) *
      ⟪w, (β * Nt) • (v_hat t - a_hat t) + (k_a * β * Nt) • (a_bar t - a_hat t) -
        (k_a * β * Nt) • (a_hat t - a_bar t)⟫ =
      -(k_a * β * Nt / γ) * ⟪u, w⟫ - (2 * k_a ^ 2 * β * Nt / γ) * ‖w‖ ^ 2 := by
    have hcomm : ⟪w, u⟫ = ⟪u, w⟫ := real_inner_comm u w
    change 2 * (k_a / (2 * γ)) *
      ⟪w, (β * Nt) • (v_hat t - a_hat t) + (k_a * β * Nt) • (a_bar t - a_hat t) -
        (k_a * β * Nt) • w⟫ = _
    rw [hva_eq, hba_eq, inner_sub_right, inner_add_right,
      inner_smul_right, inner_smul_right, inner_smul_right,
      inner_neg_right, inner_neg_right, hcomm, real_inner_self_eq_norm_sq]
    field_simp [hγ.ne']; ring
  have hg_comb : -⟪v_hat t - a, gt⟫ + ⟪u, gt⟫ = -⟪a_hat t - a, gt⟫ + 2 * ⟪u, gt⟫ := by
    rw [hsplit_a, inner_add_left]; ring
  change Qdot_t +
      2 * (1 / (2 * γ)) * ⟪v_hat t - a, (-γ) • gt + k_v • (v_bar t - v_hat t)⟫ +
      2 * (1 / (2 * γ)) * ⟪u, (β * Nt) • (v_hat t - a_hat t) +
        (k_a * β * Nt) • (a_bar t - a_hat t) - ((-γ) • gt + k_v • (v_bar t - v_hat t))⟫ +
      2 * (k_a / (2 * γ)) * ⟪w, (β * Nt) • (v_hat t - a_hat t) +
        (k_a * β * Nt) • (a_bar t - a_hat t) - (k_a * β * Nt) • (a_hat t - a_bar t)⟫ +
      2 * (1 / (2 * γ)) * ⟪v_bar t - a, k_v • (v_hat t - v_bar t)⟫ =
    Qdot_t - ⟪a_hat t - a, gt⟫ + 2 * ⟪u, gt⟫ -
      (β * Nt / γ) * ‖u‖ ^ 2 - (2 * k_a * β * Nt / γ) * ⟪u, w⟫ -
      (2 * k_a ^ 2 * β * Nt / γ) * ‖w‖ ^ 2 - (k_v / γ) * ‖z‖ ^ 2 + (k_v / γ) * ⟪u, z⟫
  rw [hd1, hd2, hd3, hd4]
  calc Qdot_t + (-⟪v_hat t - a, gt⟫ - k_v / γ * ⟪v_hat t - a, z⟫) +
        (-(β * Nt / γ) * ‖u‖ ^ 2 - k_a * β * Nt / γ * ⟪u, w⟫ + ⟪u, gt⟫ + k_v / γ * ⟪u, z⟫) +
        (-(k_a * β * Nt / γ) * ⟪u, w⟫ - 2 * k_a ^ 2 * β * Nt / γ * ‖w‖ ^ 2) +
        k_v / γ * ⟪v_bar t - a, z⟫
      = Qdot_t + (-⟪v_hat t - a, gt⟫ + ⟪u, gt⟫) - (β * Nt / γ) * ‖u‖ ^ 2 -
        (2 * k_a * β * Nt / γ) * ⟪u, w⟫ - (2 * k_a ^ 2 * β * Nt / γ) * ‖w‖ ^ 2 +
        (-(k_v / γ) * ⟪v_hat t - a, z⟫ + (k_v / γ) * ⟪v_bar t - a, z⟫) +
        (k_v / γ) * ⟪u, z⟫ := by ring
    _ = Qdot_t - ⟪a_hat t - a, gt⟫ + 2 * ⟪u, gt⟫ - (β * Nt / γ) * ‖u‖ ^ 2 -
        (2 * k_a * β * Nt / γ) * ⟪u, w⟫ - (2 * k_a ^ 2 * β * Nt / γ) * ‖w‖ ^ 2 -
        (k_v / γ) * ‖z‖ ^ 2 + (k_v / γ) * ⟪u, z⟫ := by rw [hg_comb, hd14_kv]; ring

private lemma momentum_elastic_decay_le {p : ℕ}
    (u w z : EuclideanSpace ℝ (Fin p))
    {Qdot_ah Qdot_a grad_term ρQ γ β μ N_t k_a k_v α s : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hμ : 0 ≤ μ) (hk_v : 0 < k_v)
    (hs_lo : (1 / 2 : ℝ) < s) (hs_hi : s < α) (hkv_le : k_v ≤ 2 * (1 - α) * β)
    (hN_nn : 0 ≤ N_t)
    (hconv : Qdot_ah ≤ Qdot_a)
    (hA6 : Qdot_a - ((1 - α) * β * μ / γ) * N_t * ‖u‖ ^ 2 + grad_term ≤ -ρQ) :
    Qdot_ah + grad_term -
      (β * (1 + μ * N_t) / γ) * ‖u‖ ^ 2 -
      (2 * k_a * β * (1 + μ * N_t) / γ) * ⟪u, w⟫ -
      (2 * k_a ^ 2 * β * (1 + μ * N_t) / γ) * ‖w‖ ^ 2 -
      (k_v / γ) * ‖z‖ ^ 2 +
      (k_v / γ) * ⟪u, z⟫ ≤
    -(ρQ + (β * (α - s) / γ) * ‖u‖ ^ 2 +
      (β * (2 - 1 / s) * k_a ^ 2 / γ) * ‖w‖ ^ 2 + (k_v / (2 * γ)) * ‖z‖ ^ 2) := by
  set Nt : ℝ := 1 + μ * N_t
  have hNt_ge : 1 ≤ Nt := by dsimp [Nt]; nlinarith
  have hs_pos : 0 < s := by linarith
  have hNcal_pos : 0 < β * Nt / γ := by positivity
  have hkv_cross : (k_v / γ) * ⟪u, z⟫ ≤ (k_v / (2 * γ)) * ‖u‖ ^ 2 + (k_v / (2 * γ)) * ‖z‖ ^ 2 := by
    have h1 : 2 * ⟪u, z⟫ ≤ ‖u‖ ^ 2 + ‖z‖ ^ 2 := by
      have hsq := norm_sub_sq_real u z
      nlinarith [sq_nonneg ‖u - z‖]
    have h2 := mul_le_mul_of_nonneg_left h1 (div_pos hk_v (mul_pos two_pos hγ)).le
    have hL : k_v / (2 * γ) * (2 * ⟪u, z⟫) = (k_v / γ) * ⟪u, z⟫ := by field_simp [hγ.ne']
    linarith
  have huw_scaled : (β * Nt / γ) * (-(2 * k_a) * ⟪u, w⟫) ≤
      (β * Nt / γ) * (s * ‖u‖ ^ 2 + (k_a ^ 2 / s) * ‖w‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (two_mul_inner_le_weighted_sq u w hs_pos) hNcal_pos.le
  have hsplit_N : β * Nt / γ =
      ((1 - α) * β * μ / γ) * N_t + (1 - α) * β / γ + α * (β * Nt / γ) := by
    dsimp [Nt]; field_simp [hγ.ne']; ring
  have hkv_margin : (k_v / (2 * γ)) * ‖u‖ ^ 2 ≤ ((1 - α) * β / γ) * ‖u‖ ^ 2 := by
    have h1 : k_v / (2 * γ) ≤ (1 - α) * β / γ := by
      rw [div_le_div_iff₀ (mul_pos two_pos hγ) hγ]; nlinarith
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hN_ge_u : (β * (α - s) / γ) * ‖u‖ ^ 2 ≤ (β * Nt / γ) * ((α - s) * ‖u‖ ^ 2) := by
    have h1 : β / γ ≤ β * Nt / γ :=
      div_le_div_of_nonneg_right (le_mul_of_one_le_right hβ.le hNt_ge) hγ.le
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (by linarith : 0 ≤ α - s) (sq_nonneg ‖u‖))
    have heq : β / γ * ((α - s) * ‖u‖ ^ 2) = (β * (α - s) / γ) * ‖u‖ ^ 2 := by ring
    linarith
  have hN_ge_w : (β * (2 - 1 / s) * k_a ^ 2 / γ) * ‖w‖ ^ 2 ≤
      (β * Nt / γ) * ((2 * k_a ^ 2 - k_a ^ 2 / s) * ‖w‖ ^ 2) := by
    have h2s_nn : 0 ≤ 2 - 1 / s := by
      have h1 : 1 / s < 2 := (div_lt_iff₀ hs_pos).mpr (by linarith)
      linarith
    have h1 : β / γ ≤ β * Nt / γ :=
      div_le_div_of_nonneg_right (le_mul_of_one_le_right hβ.le hNt_ge) hγ.le
    have h2 := mul_le_mul_of_nonneg_right h1
      (mul_nonneg (mul_nonneg h2s_nn (sq_nonneg k_a)) (sq_nonneg ‖w‖))
    have hL : β / γ * ((2 - 1 / s) * k_a ^ 2 * ‖w‖ ^ 2) =
        (β * (2 - 1 / s) * k_a ^ 2 / γ) * ‖w‖ ^ 2 := by ring
    have hR : (2 - 1 / s) * k_a ^ 2 = 2 * k_a ^ 2 - k_a ^ 2 / s := by ring
    rw [hL, hR] at h2; exact h2
  have hrew :
      -(β * Nt / γ) * ‖u‖ ^ 2 - (2 * k_a * β * Nt / γ) * ⟪u, w⟫ -
        (2 * k_a ^ 2 * β * Nt / γ) * ‖w‖ ^ 2 =
      -(((1 - α) * β * μ / γ) * N_t * ‖u‖ ^ 2) - ((1 - α) * β / γ) * ‖u‖ ^ 2 -
        (β * Nt / γ) * (α * ‖u‖ ^ 2 + 2 * k_a ^ 2 * ‖w‖ ^ 2) +
        (β * Nt / γ) * (-(2 * k_a) * ⟪u, w⟫) := by
    rw [hsplit_N]; ring
  have hrew2 :
      (β * Nt / γ) * (s * ‖u‖ ^ 2 + (k_a ^ 2 / s) * ‖w‖ ^ 2) -
        (β * Nt / γ) * (α * ‖u‖ ^ 2 + 2 * k_a ^ 2 * ‖w‖ ^ 2) =
      -((β * Nt / γ) * ((α - s) * ‖u‖ ^ 2)) -
        (β * Nt / γ) * ((2 * k_a ^ 2 - k_a ^ 2 / s) * ‖w‖ ^ 2) := by ring
  have hkv_z : -(k_v / γ) * ‖z‖ ^ 2 + (k_v / (2 * γ)) * ‖z‖ ^ 2 = -(k_v / (2 * γ)) * ‖z‖ ^ 2 := by
    ring
  change Qdot_ah + grad_term - (β * Nt / γ) * ‖u‖ ^ 2 -
      (2 * k_a * β * Nt / γ) * ⟪u, w⟫ - (2 * k_a ^ 2 * β * Nt / γ) * ‖w‖ ^ 2 -
      (k_v / γ) * ‖z‖ ^ 2 + (k_v / γ) * ⟪u, z⟫ ≤ _
  linarith [hconv, hA6, hkv_cross, huw_scaled, hkv_margin, hN_ge_u, hN_ge_w, hrew, hrew2, hkv_z]

end Helpers

/-! ### 2. First-Order Local Velocity Gradient Elastic Algorithm (Proposition 7.1) -/

section LocalElastic

variable {n p : ℕ}

/-- **Local velocity gradient elastic algorithm** (Proposition 7.1,
label: `prop:sg_local_elastic`):
for a plant trajectory `x` with locally bounded `x'`, nonnegative radially unbounded ball-uniformly
continuous goal `Q(x, t)` with convex time derivative `Qdot(x, ·, t)`, ideal dissipation
`Qdot(x, a, t) ≤ -ρ(Q(x, t))`, SPD gain `P` (with inverse `Pinv`), elastic coupling `k > 0`, and
adaptation laws `a_hat' = -P ∇_{a_hat} Qdot + k (a_bar - a_hat)`, `a_bar' = k (a_hat - a_bar)`:
all solutions `(x, a_hat, a_bar)` remain bounded, `a_hat - a_bar ∈ L²`, `ρ(Q) ∈ L¹`, and
`Q(x(t), t) → 0`. -/
theorem local_velocityGradient_elastic_convergence
    {Q : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {Qdot : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {ρ : ℝ → ℝ} {x x' : ℝ → EuclideanSpace ℝ (Fin n)}
    {a_hat a_bar : ℝ → EuclideanSpace ℝ (Fin p)}
    {P Pinv : Matrix (Fin p) (Fin p) ℝ} {a : EuclideanSpace ℝ (Fin p)} {k : ℝ}
    (hk : 0 < k) (hPinv_pd : Pinv.PosDef) (hPinv_P : Pinv * P = 1)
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
      (-(EuclideanSpace.equiv (Fin p) ℝ).symm (P.mulVec (g (x t) (a_hat t) t).ofLp) +
        k • (a_bar t - a_hat t)) t)
    (habar_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt a_bar (k • (a_hat t - a_bar t)) t)
    (hg_cont : ContinuousOn (fun t ↦ g (x t) (a_hat t) t) (Ici (0 : ℝ)))
    (hideal : ∀ t ≥ (0 : ℝ), Qdot (x t) a t ≤ -ρ (Q (x t) t))
    (hρ_cont : Continuous ρ) (hρ_zero : ρ 0 = 0) (hρ_pos : ∀ q > (0 : ℝ), 0 < ρ q) :
    (∀ t ≥ (0 : ℝ), Q (x t) t ≤ Q (x 0) 0 + (1 / 2 : ℝ) * quadForm Pinv (a_hat 0 - a) +
      (1 / 2 : ℝ) * quadForm Pinv (a_bar 0 - a)) ∧
    (∃ B_x ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ B_x) ∧
    (∃ B_a ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖a_hat t - a‖ ≤ B_a ∧ ‖a_bar t - a‖ ≤ B_a) ∧
    IntegrableOn (fun t ↦ ‖a_hat t - a_bar t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ ρ (Q (x t) t)) (Ici (0 : ℝ)) volume ∧
    Tendsto (fun t ↦ Q (x t) t) atTop (𝓝 0) := by
  have hPinv_sym : Pinvᵀ = Pinv := by simpa [Matrix.IsHermitian] using hPinv_pd.isHermitian
  obtain ⟨cP, hcP_pos, hcP⟩ := exists_pos_mul_norm_sq_le_quadForm hPinv_pd
  let V : ℝ → ℝ := fun τ ↦ Q (x τ) τ + (1 / 2 : ℝ) * quadForm Pinv (a_hat τ - a) +
    (1 / 2 : ℝ) * quadForm Pinv (a_bar τ - a)
  let V' : ℝ → ℝ := fun τ ↦ Qdot (x τ) (a_hat τ) τ - ⟪a_hat τ - a, g (x τ) (a_hat τ) τ⟫ -
    k * quadForm Pinv (a_hat τ - a_bar τ)
  let disc : ℝ → ℝ := fun τ ↦ ρ (Q (x τ) τ) + (k * cP) * ‖a_hat τ - a_bar τ‖ ^ 2
  have hV_nn : ∀ t ≥ (0 : ℝ), 0 ≤ V t := fun t ht ↦
    add_nonneg (add_nonneg (hQ_nn (x t) t ht)
      (mul_nonneg (by norm_num) (quadForm_nonneg hPinv_pd.posSemidef _)))
      (mul_nonneg (by norm_num) (quadForm_nonneg hPinv_pd.posSemidef _))
  have hV_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt V (V' t) t := fun t ht ↦ by
    have h1 := hasDerivAt_half_quadForm hPinv_sym ((ha_deriv t ht).sub_const a)
    have h2 := hasDerivAt_half_quadForm hPinv_sym ((habar_deriv t ht).sub_const a)
    refine (((hQ_deriv t ht).fun_add h1).fun_add h2).congr_deriv ?_
    set Pv : EuclideanSpace ℝ (Fin p) :=
      (EuclideanSpace.equiv (Fin p) ℝ).symm (Pinv.mulVec (a_bar t - a_hat t).ofLp)
    have hmul : (EuclideanSpace.equiv (Fin p) ℝ).symm
        (Pinv.mulVec (-(EuclideanSpace.equiv (Fin p) ℝ).symm
          (P.mulVec (g (x t) (a_hat t) t).ofLp) + k • (a_bar t - a_hat t)).ofLp) =
        -(g (x t) (a_hat t) t) + k • Pv := by
      ext i
      change (Pinv *ᵥ (-(P *ᵥ (g (x t) (a_hat t) t).ofLp) + k • (a_bar t - a_hat t).ofLp)) i =
        -(g (x t) (a_hat t) t).ofLp i + k * (Pinv *ᵥ (a_bar t - a_hat t).ofLp) i
      rw [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hPinv_P, Matrix.one_mulVec,
        Matrix.mulVec_smul]
      simp [Pi.add_apply, Pi.neg_apply, Pi.smul_apply]
    have hmul2 : (EuclideanSpace.equiv (Fin p) ℝ).symm
        (Pinv.mulVec (k • (a_hat t - a_bar t)).ofLp) = (-k) • Pv := by
      ext i
      change (Pinv *ᵥ (k • (a_hat t - a_bar t).ofLp)) i =
        (-k) * (Pinv *ᵥ (a_bar t - a_hat t).ofLp) i
      have hneg : (a_hat t - a_bar t).ofLp = -(a_bar t - a_hat t).ofLp := by
        ext j; simp
      rw [hneg, smul_neg, Matrix.mulVec_neg, Matrix.mulVec_smul]
      simp [Pi.neg_apply, Pi.smul_apply]
    have hquad_neg : ⟪a_hat t - a_bar t, Pv⟫ = -quadForm Pinv (a_hat t - a_bar t) := by
      have hneg : (a_bar t - a_hat t).ofLp = -(a_hat t - a_bar t).ofLp := by
        ext j; simp
      have hv : Pv = -(EuclideanSpace.equiv (Fin p) ℝ).symm
          (Pinv.mulVec (a_hat t - a_bar t).ofLp) := by
        ext j; change (Pinv *ᵥ (a_bar t - a_hat t).ofLp) j = -(Pinv *ᵥ (a_hat t - a_bar t).ofLp) j
        rw [hneg, Matrix.mulVec_neg, Pi.neg_apply]
      rw [hv, inner_neg_right, quadForm_def]
    rw [hmul, hmul2, inner_add_right, inner_neg_right, inner_smul_right, inner_smul_right]
    have hsub : ⟪a_hat t - a, Pv⟫ - ⟪a_bar t - a, Pv⟫ = ⟪a_hat t - a_bar t, Pv⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    calc Qdot (x t) (a_hat t) t + (-⟪a_hat t - a, g (x t) (a_hat t) t⟫ + k * ⟪a_hat t - a, Pv⟫) +
          -k * ⟪a_bar t - a, Pv⟫
        = Qdot (x t) (a_hat t) t - ⟪a_hat t - a, g (x t) (a_hat t) t⟫ +
          k * (⟪a_hat t - a, Pv⟫ - ⟪a_bar t - a, Pv⟫) := by ring
      _ = V' t := by rw [hsub, hquad_neg]; dsimp [V']; ring
  have ha_cont : ContinuousOn a_hat (Ici (0 : ℝ)) := fun t ht ↦
    (ha_deriv t ht).continuousAt.continuousWithinAt
  have habar_cont : ContinuousOn a_bar (Ici (0 : ℝ)) := fun t ht ↦
    (habar_deriv t ht).continuousAt.continuousWithinAt
  have hQ_cont : ContinuousOn (fun t ↦ Q (x t) t) (Ici (0 : ℝ)) := fun t ht ↦
    (hQ_deriv t ht).continuousAt.continuousWithinAt
  have hPinv_lin : Continuous (fun v : EuclideanSpace ℝ (Fin p) ↦
      (EuclideanSpace.equiv (Fin p) ℝ).symm (Pinv.mulVec v.ofLp)) := by
    refine (EuclideanSpace.equiv (Fin p) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    change Continuous (fun v : EuclideanSpace ℝ (Fin p) ↦ ∑ j : Fin p, Pinv i j * v j)
    rw [← continuousOn_univ]
    exact continuousOn_finsetSum Finset.univ fun j _ ↦
      (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous)).continuousOn
  have hquad_cont : ContinuousOn (fun t ↦ quadForm Pinv (a_hat t - a_bar t)) (Ici (0 : ℝ)) := by
    have heq : (fun t ↦ quadForm Pinv (a_hat t - a_bar t)) =
        fun t ↦ ⟪a_hat t - a_bar t,
          (EuclideanSpace.equiv (Fin p) ℝ).symm (Pinv.mulVec (a_hat t - a_bar t).ofLp)⟫ := by
      ext t; exact quadForm_def Pinv (a_hat t - a_bar t)
    rw [heq]
    exact (ha_cont.sub habar_cont).inner (hPinv_lin.comp_continuousOn (ha_cont.sub habar_cont))
  have hV'_cont : ContinuousOn V' (Ici (0 : ℝ)) :=
    (hQdot_cont.sub ((ha_cont.sub continuousOn_const).inner hg_cont)).sub
      (continuousOn_const.mul hquad_cont)
  have hdisc_cont : ContinuousOn disc (Ici (0 : ℝ)) :=
    (hρ_cont.comp_continuousOn hQ_cont).add
      (continuousOn_const.mul ((ha_cont.sub habar_cont).norm.pow 2))
  have hρQ_nn : ∀ t ≥ (0 : ℝ), 0 ≤ ρ (Q (x t) t) := fun t ht ↦ by
    rcases eq_or_lt_of_le (hQ_nn (x t) t ht) with heq | hpos
    · rw [← heq, hρ_zero]
    · exact (hρ_pos _ hpos).le
  have hdisc_nn : ∀ t ≥ (0 : ℝ), 0 ≤ disc t := fun t ht ↦
    add_nonneg (hρQ_nn t ht) (by positivity)
  have hdec : ∀ t ≥ (0 : ℝ), V' t ≤ -disc t := fun t ht ↦ by
    have hconv := convex_tangent_le_evg (hQdot_conv t ht) (hQdot_grad t ht) a
    have hid := hideal t ht
    have hq := mul_le_mul_of_nonneg_left (hcP (a_hat t - a_bar t)) hk.le
    dsimp only [V', disc]
    linarith
  obtain ⟨hV_le, hdisc_int, _⟩ := lyapunov_nonneg_antitone_and_integrableOn hV_nn hV_deriv
    hV'_cont hdisc_cont hdisc_nn hdec
  have hQ_le : ∀ t ≥ (0 : ℝ), Q (x t) t ≤ V 0 := fun t ht ↦ by
    have hVt := hV_le t ht
    dsimp [V] at hVt
    have h1 : 0 ≤ (1 / 2 : ℝ) * quadForm Pinv (a_hat t - a) :=
      mul_nonneg (by norm_num) (quadForm_nonneg hPinv_pd.posSemidef _)
    have h2 : 0 ≤ (1 / 2 : ℝ) * quadForm Pinv (a_bar t - a) :=
      mul_nonneg (by norm_num) (quadForm_nonneg hPinv_pd.posSemidef _)
    dsimp [V]; linarith
  have ha_bd : ∀ t ≥ (0 : ℝ), ‖a_hat t - a‖ ≤ Real.sqrt (2 * V 0 / cP) := fun t ht ↦
    norm_le_sqrt_two_div_evg hcP_pos (hcP (a_hat t - a)) (by
      have hVt := hV_le t ht; dsimp [V] at hVt
      have h1 : 0 ≤ Q (x t) t := hQ_nn (x t) t ht
      have h2 : 0 ≤ (1 / 2 : ℝ) * quadForm Pinv (a_bar t - a) :=
        mul_nonneg (by norm_num) (quadForm_nonneg hPinv_pd.posSemidef _)
      dsimp [V]; linarith)
  have habar_bd : ∀ t ≥ (0 : ℝ), ‖a_bar t - a‖ ≤ Real.sqrt (2 * V 0 / cP) := fun t ht ↦
    norm_le_sqrt_two_div_evg hcP_pos (hcP (a_bar t - a)) (by
      have hVt := hV_le t ht; dsimp [V] at hVt
      have h1 : 0 ≤ Q (x t) t := hQ_nn (x t) t ht
      have h2 : 0 ≤ (1 / 2 : ℝ) * quadForm Pinv (a_hat t - a) :=
        mul_nonneg (by norm_num) (quadForm_nonneg hPinv_pd.posSemidef _)
      dsimp [V]; linarith)
  have hρQ_int : IntegrableOn (fun t ↦ ρ (Q (x t) t)) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul (f := fun t ↦ ρ (Q (x t) t)) one_pos
      (hρ_cont.comp_continuousOn hQ_cont) hρQ_nn
      (fun t _ ↦ by
        dsimp [disc]; linarith [show 0 ≤ k * cP * ‖a_hat t - a_bar t‖ ^ 2 by positivity])
      hdisc_int
  have hdiff_L2 : IntegrableOn (fun t ↦ ‖a_hat t - a_bar t‖ ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul (f := fun t ↦ ‖a_hat t - a_bar t‖ ^ 2) (mul_pos hk hcP_pos)
      ((ha_cont.sub habar_cont).norm.pow 2) (fun _ _ ↦ sq_nonneg _)
      (fun t ht ↦ by dsimp [disc]; linarith [hρQ_nn t ht]) hdisc_int
  obtain ⟨B_x, hB_x_nn, hx_rad⟩ := hQ_rad (V 0)
  have hx_bd : ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ B_x := fun t ht ↦ hx_rad (x t) t ht (hQ_le t ht)
  set B_a := Real.sqrt (2 * V 0 / cP)
  have hB_a_nn : 0 ≤ B_a := Real.sqrt_nonneg _
  obtain ⟨M_x, hM_x_nn, hx'_bd_ball⟩ :=
    hx'_loc (max B_x (B_a + ‖a‖)) (le_max_of_le_left hB_x_nn)
  have hx'_bd : ∀ t ≥ (0 : ℝ), ‖x' t‖ ≤ M_x := fun t ht ↦ by
    have ha_norm : ‖a_hat t‖ ≤ B_a + ‖a‖ := by
      calc ‖a_hat t‖ = ‖(a_hat t - a) + a‖ := by rw [sub_add_cancel]
        _ ≤ ‖a_hat t - a‖ + ‖a‖ := norm_add_le _ _
        _ ≤ B_a + ‖a‖ := add_le_add (ha_bd t ht) le_rfl
    exact hx'_bd_ball t ht ((hx_bd t ht).trans (le_max_left _ _)) (ha_norm.trans (le_max_right _ _))
  exact ⟨hQ_le, ⟨B_x, hB_x_nn, hx_bd⟩, ⟨B_a, hB_a_nn, fun t ht ↦ ⟨ha_bd t ht, habar_bd t ht⟩⟩,
    hdiff_L2, hρQ_int, local_Q_tendsto_zero_evg hB_x_nn hM_x_nn hQ_nn hQ_uc hQ_le hx_bd hx_deriv
      hx'_bd hρ_cont hρ_pos hρQ_int⟩

/-- **Boundary counterexample for Proposition 7.1 (label: `prop:sg_local_elastic`) at `k = 0`**:
when `k = 0`, the elastic center `a_bar(t)` satisfies `a_bar' = 0` and stays at
`a_bar(0) ≠ a_hat(0)` even for the trivial equilibrium system `x ≡ 0`, `Q(x, t) = ‖x‖²`,
`Qdot ≡ 0`, `a_hat ≡ 0`, `a_bar ≡ e₀`. All hypotheses of Proposition 7.1 hold with `k = 0`, yet
`‖a_hat(t) - a_bar(t)‖² = 1` for all `t ≥ 0` so `a_hat - a_bar ∉ L²([0, ∞))`. -/
theorem local_velocityGradient_elastic_k_zero_counterexample :
    ∃ (a_hat a_bar : ℝ → EuclideanSpace ℝ (Fin 1)),
      (∀ t : ℝ, HasDerivAt a_hat ((0 : ℝ) • (a_bar t - a_hat t)) t) ∧
      (∀ t : ℝ, HasDerivAt a_bar ((0 : ℝ) • (a_hat t - a_bar t)) t) ∧
      ¬ IntegrableOn (fun t ↦ ‖a_hat t - a_bar t‖ ^ 2) (Ici (0 : ℝ)) volume := by
  let a_hat : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let a_bar : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)
  refine ⟨a_hat, a_bar, ?_, ?_, ?_⟩
  · intro t; simpa using hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 1))
  · intro t
    simpa using hasDerivAt_const t (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))
  · intro hint
    have heq : (fun t : ℝ ↦ ‖a_hat t - a_bar t‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext t
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_one]
      simp [a_hat, a_bar]
    rw [heq] at hint
    have hlt : (∫⁻ _ in Ici (0 : ℝ), (1 : ENNReal)) < ⊤ := by
      simpa [HasFiniteIntegral] using hint.2
    simp [Real.volume_Ici] at hlt

end LocalElastic

/-! ### 3. Local Velocity Gradient Momentum Elastic Algorithm (Proposition 7.2) -/

section LocalMomentumElastic

variable {n p : ℕ}

/-- **Local velocity gradient momentum elastic algorithm (Proposition 7.2,
label: `prop:sg_local_mom_elastic`, repaired)**:
for the coupled momentum-elastic dynamics
`v_hat' = -γ ∇_{a_hat} Qdot(x, a_hat, t) + k_v (v_bar - v_hat)`,
`v_bar' = k_v (v_hat - v_bar)`,
`a_hat' = β (1 + μ N(t)) (v_hat - a_hat) + k_a β (1 + μ N(t)) (a_bar - a_hat)`,
`a_bar' = k_a β (1 + μ N(t)) (a_hat - a_bar)` with `γ > 0`, `β > 0`, `k_a > 0`, `k_v > 0`,
`μ ≥ 0`, `N(t) ≥ 0`, and margin `α ∈ (1/2, 1)` such that `k_v ≤ 2 (1 - α) β` and the
`(1 - α)`-margin Assumption 6.1 holds:
`Qdot(x, a, t) - ((1 - α) β μ / γ) N(t) ‖a_hat - v_hat‖² + 2 ⟪a_hat - v_hat, g⟫ ≤ -ρ(Q(x, t))`.
Using the `k_a`-weighted Lyapunov function
`V = Q + (1/(2γ)) ‖v_hat - a‖² + (1/(2γ)) ‖a_hat - v_hat‖² + (k_a/(2γ)) ‖a_hat - a_bar‖² +
(1/(2γ)) ‖v_bar - a‖²`, all trajectories `(x, a_hat, a_bar, v_hat, v_bar)` remain bounded,
`a_hat - a_bar ∈ L²`, `a_hat - v_hat ∈ L²`, `v_hat - v_bar ∈ L²`, `ρ(Q) ∈ L¹`, and
`Q(x(t), t) → 0`. -/
theorem local_velocityGradient_momentum_elastic_convergence
    {Q : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {Qdot : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin p)}
    {ρ N : ℝ → ℝ} {x x' : ℝ → EuclideanSpace ℝ (Fin n)}
    {a_hat a_bar v_hat v_bar : ℝ → EuclideanSpace ℝ (Fin p)}
    {a : EuclideanSpace ℝ (Fin p)} {γ β μ k_a k_v α : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hμ : 0 ≤ μ) (hk_a : 0 < k_a) (hk_v : 0 < k_v)
    (hα_lo : (1 / 2 : ℝ) < α) (hkv_le : k_v ≤ 2 * (1 - α) * β)
    (hN_nn : ∀ t ≥ (0 : ℝ), 0 ≤ N t)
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
    (hv_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt v_hat ((-γ) • g (x t) (a_hat t) t + k_v • (v_bar t - v_hat t)) t)
    (hvbar_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt v_bar (k_v • (v_hat t - v_bar t)) t)
    (ha_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt a_hat
      ((β * (1 + μ * N t)) • (v_hat t - a_hat t) +
        (k_a * β * (1 + μ * N t)) • (a_bar t - a_hat t)) t)
    (habar_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt a_bar
      ((k_a * β * (1 + μ * N t)) • (a_hat t - a_bar t)) t)
    (hN_cont : ContinuousOn N (Ici (0 : ℝ)))
    (hg_cont : ContinuousOn (fun t ↦ g (x t) (a_hat t) t) (Ici (0 : ℝ)))
    (hcond : ∀ t ≥ (0 : ℝ),
      Qdot (x t) a t - ((1 - α) * β * μ / γ) * N t * ‖a_hat t - v_hat t‖ ^ 2 +
        2 * ⟪a_hat t - v_hat t, g (x t) (a_hat t) t⟫ ≤ -ρ (Q (x t) t))
    (hρ_cont : Continuous ρ) (hρ_zero : ρ 0 = 0) (hρ_pos : ∀ q > (0 : ℝ), 0 < ρ q) :
    (∃ B ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ),
      Q (x t) t ≤ B ∧ ‖x t‖ ≤ B ∧ ‖a_hat t‖ ≤ B ∧ ‖a_bar t‖ ≤ B ∧
        ‖v_hat t‖ ≤ B ∧ ‖v_bar t‖ ≤ B) ∧
    IntegrableOn (fun t ↦ ‖a_hat t - a_bar t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ ‖a_hat t - v_hat t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ ‖v_hat t - v_bar t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ ρ (Q (x t) t)) (Ici (0 : ℝ)) volume ∧
    Tendsto (fun t ↦ Q (x t) t) atTop (𝓝 0) := by
  let Ncal : ℝ → ℝ := fun τ ↦ 1 + μ * N τ
  let s : ℝ := (α + 1 / 2) / 2
  have hs_lo : (1 / 2 : ℝ) < s := by dsimp [s]; linarith
  have hs_hi : s < α := by dsimp [s]; linarith
  have hs_pos : 0 < s := by linarith
  have hcu_pos : 0 < β * (α - s) / γ := by
    have : 0 < α - s := by linarith
    positivity
  have hcw_pos : 0 < β * (2 - 1 / s) * k_a ^ 2 / γ := by
    have h2s : 0 < 2 - 1 / s := by
      have h1 : 1 / s < 2 := (div_lt_iff₀ hs_pos).mpr (by linarith)
      linarith
    positivity
  have hcz_pos : 0 < k_v / (2 * γ) := by positivity
  let V : ℝ → ℝ := fun τ ↦
    Q (x τ) τ +
      (1 / (2 * γ)) * ‖v_hat τ - a‖ ^ 2 +
      (1 / (2 * γ)) * ‖a_hat τ - v_hat τ‖ ^ 2 +
      (k_a / (2 * γ)) * ‖a_hat τ - a_bar τ‖ ^ 2 +
      (1 / (2 * γ)) * ‖v_bar τ - a‖ ^ 2
  let V' : ℝ → ℝ := fun τ ↦
    Qdot (x τ) (a_hat τ) τ -
      ⟪a_hat τ - a, g (x τ) (a_hat τ) τ⟫ +
      2 * ⟪a_hat τ - v_hat τ, g (x τ) (a_hat τ) τ⟫ -
      (β * Ncal τ / γ) * ‖a_hat τ - v_hat τ‖ ^ 2 -
      (2 * k_a * β * Ncal τ / γ) * ⟪a_hat τ - v_hat τ, a_hat τ - a_bar τ⟫ -
      (2 * k_a ^ 2 * β * Ncal τ / γ) * ‖a_hat τ - a_bar τ‖ ^ 2 -
      (k_v / γ) * ‖v_hat τ - v_bar τ‖ ^ 2 +
      (k_v / γ) * ⟪a_hat τ - v_hat τ, v_hat τ - v_bar τ⟫
  let disc : ℝ → ℝ := fun τ ↦
    ρ (Q (x τ) τ) +
      (β * (α - s) / γ) * ‖a_hat τ - v_hat τ‖ ^ 2 +
      (β * (2 - 1 / s) * k_a ^ 2 / γ) * ‖a_hat τ - a_bar τ‖ ^ 2 +
      (k_v / (2 * γ)) * ‖v_hat τ - v_bar τ‖ ^ 2
  have hV_nn : ∀ t ≥ (0 : ℝ), 0 ≤ V t := fun t ht ↦ by
    dsimp [V]
    have h0 := hQ_nn (x t) t ht
    positivity
  have hV_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt V (V' t) t := fun t ht ↦
    hasDerivAt_momentum_elastic_lyapunov hγ (hQ_deriv t ht) (hv_deriv t ht)
      (hvbar_deriv t ht) (ha_deriv t ht) (habar_deriv t ht)
  have ha_cont : ContinuousOn a_hat (Ici (0 : ℝ)) := fun t ht ↦
    (ha_deriv t ht).continuousAt.continuousWithinAt
  have habar_cont : ContinuousOn a_bar (Ici (0 : ℝ)) := fun t ht ↦
    (habar_deriv t ht).continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn v_hat (Ici (0 : ℝ)) := fun t ht ↦
    (hv_deriv t ht).continuousAt.continuousWithinAt
  have hvbar_cont : ContinuousOn v_bar (Ici (0 : ℝ)) := fun t ht ↦
    (hvbar_deriv t ht).continuousAt.continuousWithinAt
  have hQ_cont : ContinuousOn (fun t ↦ Q (x t) t) (Ici (0 : ℝ)) := fun t ht ↦
    (hQ_deriv t ht).continuousAt.continuousWithinAt
  have hNcal_cont : ContinuousOn Ncal (Ici (0 : ℝ)) :=
    continuousOn_const.add (continuousOn_const.mul hN_cont)
  have hV'_cont : ContinuousOn V' (Ici (0 : ℝ)) :=
    ((((((hQdot_cont.sub ((ha_cont.sub continuousOn_const).inner hg_cont)).add
      (continuousOn_const.mul ((ha_cont.sub hv_cont).inner hg_cont))).sub
      (((continuousOn_const.mul hNcal_cont).div_const γ).mul
        ((ha_cont.sub hv_cont).norm.pow 2))).sub
      (((continuousOn_const.mul hNcal_cont).div_const γ).mul
        ((ha_cont.sub hv_cont).inner (ha_cont.sub habar_cont)))).sub
      (((continuousOn_const.mul hNcal_cont).div_const γ).mul
        ((ha_cont.sub habar_cont).norm.pow 2))).sub
      (continuousOn_const.mul ((hv_cont.sub hvbar_cont).norm.pow 2))).add
      (continuousOn_const.mul ((ha_cont.sub hv_cont).inner (hv_cont.sub hvbar_cont)))
  have hdisc_cont : ContinuousOn disc (Ici (0 : ℝ)) :=
    (((hρ_cont.comp_continuousOn hQ_cont).add
      (continuousOn_const.mul ((ha_cont.sub hv_cont).norm.pow 2))).add
      (continuousOn_const.mul ((ha_cont.sub habar_cont).norm.pow 2))).add
      (continuousOn_const.mul ((hv_cont.sub hvbar_cont).norm.pow 2))
  have hρQ_nn : ∀ t ≥ (0 : ℝ), 0 ≤ ρ (Q (x t) t) := fun t ht ↦ by
    rcases eq_or_lt_of_le (hQ_nn (x t) t ht) with heq | hpos
    · rw [← heq, hρ_zero]
    · exact (hρ_pos _ hpos).le
  have hdisc_nn : ∀ t ≥ (0 : ℝ), 0 ≤ disc t := fun t ht ↦ by
    dsimp [disc]; linarith [hρQ_nn t ht,
      mul_nonneg hcu_pos.le (sq_nonneg ‖a_hat t - v_hat t‖),
      mul_nonneg hcw_pos.le (sq_nonneg ‖a_hat t - a_bar t‖),
      mul_nonneg hcz_pos.le (sq_nonneg ‖v_hat t - v_bar t‖)]
  have hdec : ∀ t ≥ (0 : ℝ), V' t ≤ -disc t := fun t ht ↦
    momentum_elastic_decay_le (a_hat t - v_hat t) (a_hat t - a_bar t) (v_hat t - v_bar t)
      hγ hβ hμ hk_v hs_lo hs_hi hkv_le (hN_nn t ht)
      (convex_tangent_le_evg (hQdot_conv t ht) (hQdot_grad t ht) a) (hcond t ht)
  obtain ⟨hV_le, hdisc_int, _⟩ := lyapunov_nonneg_antitone_and_integrableOn hV_nn hV_deriv
    hV'_cont hdisc_cont hdisc_nn hdec
  have hQ_le : ∀ t ≥ (0 : ℝ), Q (x t) t ≤ V 0 := fun t ht ↦ by
    have h1 := hV_le t ht; dsimp [V] at h1
    have h2 : 0 ≤ (1 / (2 * γ)) * ‖v_hat t - a‖ ^ 2 := by positivity
    have h3 : 0 ≤ (1 / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2 := by positivity
    have h4 : 0 ≤ (k_a / (2 * γ)) * ‖a_hat t - a_bar t‖ ^ 2 := by positivity
    have h5 : 0 ≤ (1 / (2 * γ)) * ‖v_bar t - a‖ ^ 2 := by positivity
    dsimp [V]; linarith
  have hv_a_bd : ∀ t ≥ (0 : ℝ), ‖v_hat t - a‖ ≤ Real.sqrt (V 0 / (1 / (2 * γ))) := fun t ht ↦
    norm_le_sqrt_div_evg (by positivity) (by
      have h1 := hV_le t ht; dsimp [V] at h1
      have h0 := hQ_nn (x t) t ht
      have h3 : 0 ≤ (1 / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2 := by positivity
      have h4 : 0 ≤ (k_a / (2 * γ)) * ‖a_hat t - a_bar t‖ ^ 2 := by positivity
      have h5 : 0 ≤ (1 / (2 * γ)) * ‖v_bar t - a‖ ^ 2 := by positivity
      dsimp [V]; linarith)
  have hu_bd : ∀ t ≥ (0 : ℝ), ‖a_hat t - v_hat t‖ ≤ Real.sqrt (V 0 / (1 / (2 * γ))) := fun t ht ↦
    norm_le_sqrt_div_evg (by positivity) (by
      have h1 := hV_le t ht; dsimp [V] at h1
      have h0 := hQ_nn (x t) t ht
      have h2 : 0 ≤ (1 / (2 * γ)) * ‖v_hat t - a‖ ^ 2 := by positivity
      have h4 : 0 ≤ (k_a / (2 * γ)) * ‖a_hat t - a_bar t‖ ^ 2 := by positivity
      have h5 : 0 ≤ (1 / (2 * γ)) * ‖v_bar t - a‖ ^ 2 := by positivity
      dsimp [V]; linarith)
  have hw_bd : ∀ t ≥ (0 : ℝ), ‖a_hat t - a_bar t‖ ≤ Real.sqrt (V 0 / (k_a / (2 * γ))) := fun t ht ↦
    norm_le_sqrt_div_evg (by positivity) (by
      have h1 := hV_le t ht; dsimp [V] at h1
      have h0 := hQ_nn (x t) t ht
      have h2 : 0 ≤ (1 / (2 * γ)) * ‖v_hat t - a‖ ^ 2 := by positivity
      have h3 : 0 ≤ (1 / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2 := by positivity
      have h5 : 0 ≤ (1 / (2 * γ)) * ‖v_bar t - a‖ ^ 2 := by positivity
      dsimp [V]; linarith)
  have hvbar_a_bd : ∀ t ≥ (0 : ℝ), ‖v_bar t - a‖ ≤ Real.sqrt (V 0 / (1 / (2 * γ))) := fun t ht ↦
    norm_le_sqrt_div_evg (by positivity) (by
      have h1 := hV_le t ht; dsimp [V] at h1
      have h0 := hQ_nn (x t) t ht
      have h2 : 0 ≤ (1 / (2 * γ)) * ‖v_hat t - a‖ ^ 2 := by positivity
      have h3 : 0 ≤ (1 / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2 := by positivity
      have h4 : 0 ≤ (k_a / (2 * γ)) * ‖a_hat t - a_bar t‖ ^ 2 := by positivity
      dsimp [V]; linarith)
  set R_v := Real.sqrt (V 0 / (1 / (2 * γ)))
  set R_w := Real.sqrt (V 0 / (k_a / (2 * γ)))
  have hRv_nn : 0 ≤ R_v := Real.sqrt_nonneg _
  have hRw_nn : 0 ≤ R_w := Real.sqrt_nonneg _
  have hv_bd : ∀ t ≥ (0 : ℝ), ‖v_hat t‖ ≤ R_v + ‖a‖ := fun t ht ↦ by
    calc ‖v_hat t‖ = ‖(v_hat t - a) + a‖ := by rw [sub_add_cancel]
      _ ≤ ‖v_hat t - a‖ + ‖a‖ := norm_add_le _ _
      _ ≤ R_v + ‖a‖ := add_le_add (hv_a_bd t ht) le_rfl
  have hvbar_bd : ∀ t ≥ (0 : ℝ), ‖v_bar t‖ ≤ R_v + ‖a‖ := fun t ht ↦ by
    calc ‖v_bar t‖ = ‖(v_bar t - a) + a‖ := by rw [sub_add_cancel]
      _ ≤ ‖v_bar t - a‖ + ‖a‖ := norm_add_le _ _
      _ ≤ R_v + ‖a‖ := add_le_add (hvbar_a_bd t ht) le_rfl
  have ha_bd : ∀ t ≥ (0 : ℝ), ‖a_hat t‖ ≤ 2 * R_v + ‖a‖ := fun t ht ↦ by
    calc ‖a_hat t‖ = ‖(a_hat t - v_hat t) + v_hat t‖ := by rw [sub_add_cancel]
      _ ≤ ‖a_hat t - v_hat t‖ + ‖v_hat t‖ := norm_add_le _ _
      _ ≤ R_v + (R_v + ‖a‖) := add_le_add (hu_bd t ht) (hv_bd t ht)
      _ = 2 * R_v + ‖a‖ := by ring
  have habar_bd : ∀ t ≥ (0 : ℝ), ‖a_bar t‖ ≤ R_w + 2 * R_v + ‖a‖ := fun t ht ↦ by
    calc ‖a_bar t‖ = ‖a_hat t - (a_hat t - a_bar t)‖ := by abel_nf
      _ ≤ ‖a_hat t‖ + ‖a_hat t - a_bar t‖ := norm_sub_le _ _
      _ ≤ (2 * R_v + ‖a‖) + R_w := add_le_add (ha_bd t ht) (hw_bd t ht)
      _ = R_w + 2 * R_v + ‖a‖ := by ring
  have hρQ_int : IntegrableOn (fun t ↦ ρ (Q (x t) t)) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul (f := fun t ↦ ρ (Q (x t) t)) one_pos
      (hρ_cont.comp_continuousOn hQ_cont) hρQ_nn
      (fun t _ ↦ by
        dsimp [disc]
        linarith [mul_nonneg hcu_pos.le (sq_nonneg ‖a_hat t - v_hat t‖),
          mul_nonneg hcw_pos.le (sq_nonneg ‖a_hat t - a_bar t‖),
          mul_nonneg hcz_pos.le (sq_nonneg ‖v_hat t - v_bar t‖)])
      hdisc_int
  have hu_L2 : IntegrableOn (fun t ↦ ‖a_hat t - v_hat t‖ ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul (f := fun t ↦ ‖a_hat t - v_hat t‖ ^ 2) hcu_pos
      ((ha_cont.sub hv_cont).norm.pow 2) (fun _ _ ↦ sq_nonneg _)
      (fun t ht ↦ by
        dsimp [disc]
        linarith [hρQ_nn t ht,
          mul_nonneg hcw_pos.le (sq_nonneg ‖a_hat t - a_bar t‖),
          mul_nonneg hcz_pos.le (sq_nonneg ‖v_hat t - v_bar t‖)])
      hdisc_int
  have hw_L2 : IntegrableOn (fun t ↦ ‖a_hat t - a_bar t‖ ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul (f := fun t ↦ ‖a_hat t - a_bar t‖ ^ 2) hcw_pos
      ((ha_cont.sub habar_cont).norm.pow 2) (fun _ _ ↦ sq_nonneg _)
      (fun t ht ↦ by
        dsimp [disc]
        linarith [hρQ_nn t ht,
          mul_nonneg hcu_pos.le (sq_nonneg ‖a_hat t - v_hat t‖),
          mul_nonneg hcz_pos.le (sq_nonneg ‖v_hat t - v_bar t‖)])
      hdisc_int
  have hz_L2 : IntegrableOn (fun t ↦ ‖v_hat t - v_bar t‖ ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul (f := fun t ↦ ‖v_hat t - v_bar t‖ ^ 2) hcz_pos
      ((hv_cont.sub hvbar_cont).norm.pow 2) (fun _ _ ↦ sq_nonneg _)
      (fun t ht ↦ by
        dsimp [disc]
        linarith [hρQ_nn t ht,
          mul_nonneg hcu_pos.le (sq_nonneg ‖a_hat t - v_hat t‖),
          mul_nonneg hcw_pos.le (sq_nonneg ‖a_hat t - a_bar t‖)])
      hdisc_int
  obtain ⟨B_x, hB_x_nn, hx_rad⟩ := hQ_rad (V 0)
  have hx_bd : ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ B_x := fun t ht ↦ hx_rad (x t) t ht (hQ_le t ht)
  set B_all := max (max (V 0) B_x) (R_w + 2 * R_v + ‖a‖)
  have hB_all_nn : 0 ≤ B_all := le_max_of_le_left (le_max_of_le_right hB_x_nn)
  obtain ⟨M_x, hM_x_nn, hx'_bd_ball⟩ := hx'_loc B_all hB_all_nn
  have hx'_bd : ∀ t ≥ (0 : ℝ), ‖x' t‖ ≤ M_x := fun t ht ↦
    hx'_bd_ball t ht
      ((hx_bd t ht).trans ((le_max_right _ _).trans (le_max_left _ _)))
      ((ha_bd t ht).trans (by
        have hle : R_w + 2 * R_v + ‖a‖ ≤ B_all := le_max_right _ _
        linarith))
  refine ⟨⟨B_all, hB_all_nn, fun t ht ↦ ?_⟩, hw_L2, hu_L2, hz_L2, hρQ_int,
    local_Q_tendsto_zero_evg hB_x_nn hM_x_nn hQ_nn hQ_uc hQ_le hx_bd hx_deriv hx'_bd
      hρ_cont hρ_pos hρQ_int⟩
  have hR_le : R_w + 2 * R_v + ‖a‖ ≤ B_all := le_max_right _ _
  exact ⟨(hQ_le t ht).trans ((le_max_left _ _).trans (le_max_left _ _)),
    (hx_bd t ht).trans ((le_max_right _ _).trans (le_max_left _ _)),
    (ha_bd t ht).trans (by linarith),
    (habar_bd t ht).trans hR_le,
    (hv_bd t ht).trans (by linarith),
    (hvbar_bd t ht).trans (by linarith)⟩

/-- **Infeasibility of the Appendix F.14 Young-inequality bounds for Proposition 7.2
(label: `prop:sg_local_mom_elastic`)**:
Appendix F.14 claims that the pair `1 - ε (k_a + 1) / 2 ≥ 0` and
`2 k_a - (k_a + 1) / (2 ε) ≥ 0` admits a solution `ε > 0` for arbitrary `k_a > 0`. In fact,
eliminating `ε > 0` yields `(k_a + 1)² ≤ 8 k_a`, i.e., `k_a² - 6 k_a + 1 ≤ 0`, which is
unsatisfiable for `k_a = 10` (and every `k_a > 3 + 2√2` or `0 < k_a < 3 - 2√2`). -/
theorem local_velocityGradient_momentum_elastic_proof_infeasible :
    ∀ ε > (0 : ℝ),
      ¬ (0 ≤ 1 - ε * ((10 : ℝ) + 1) / 2 ∧ 0 ≤ 2 * (10 : ℝ) - ((10 : ℝ) + 1) / (2 * ε)) := by
  intro ε hε ⟨h1, h2⟩
  have h1' : ε * 11 ≤ 2 := by linarith
  have h2' : 11 ≤ 40 * ε := by
    have hdiv : ((10 : ℝ) + 1) / (2 * ε) ≤ 2 * 10 := by linarith
    have := (div_le_iff₀ (mul_pos two_pos hε)).mp hdiv
    linarith
  nlinarith

end LocalMomentumElastic

end Papers.arxiv_1912_13154
