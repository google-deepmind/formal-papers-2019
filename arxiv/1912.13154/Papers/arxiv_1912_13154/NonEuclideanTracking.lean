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
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Monoid
import Papers.arxiv_1912_13154.SlidingFilter

/-!
# Non-Euclidean Measures of the Tracking Error

This module formalizes Section 3.2 (*Non-Euclidean measure of the tracking error*) of Boffi and
Slotine, *Implicit Regularization and Momentum Algorithms in Nonlinearly Parameterized Adaptive
Control and Prediction* (`arXiv:1912.13154v7`):

1. **Gradient tracking-error adaptation law**: for multi-input error dynamics
   $\dot{s} = -\eta s + Y(t)(\hat{a} - a)$ coupled to $\frac{d}{dt}\nabla\psi(\hat{a}) =
   -Y(t)^\top \nabla g(s)$, the Lyapunov function $V(t) = g(s(t)) - g(0) + D_\psi(a, \hat{a}(t))$
   satisfies $\dot{V}(t) = -\eta \langle \nabla g(s(t)), s(t) \rangle$, giving global boundedness,
   $s \in L^2([0, \infty))$, and $s(t) \to 0$ when $g$ is strongly convex with $\nabla g(0) = 0$.
2. **Bregman tracking-error adaptation law**: for $\dot{s} = -\eta s + Y(t)(\hat{a} - a)$ coupled
   to $\frac{d}{dt}\nabla\psi(\hat{a}) = -Y(t)^\top [\nabla^2\phi(s)] s$, the Lyapunov function
   $V(t) = D_\phi(0, s(t)) + D_\psi(a, \hat{a}(t))$ satisfies
   $\dot{V}(t) = -\eta\, s(t)^\top \nabla^2\phi(s(t))\, s(t)$, giving global boundedness of
   $\hat{a}$ and $s$, $L^1([0, \infty))$ integrability of $s^\top \nabla^2\phi(s) s$, and
   $s(t) \to 0$ under off-origin quadratic positivity $s^\top \nabla^2\phi(s) s > 0$ for all
   $s \ne 0$ (which generalizes strong convexity to cover all even-power potentials
   $\phi(s) = \sum_i s_i^{2k}$, $k \ge 1$).
3. **Sharpness remark under bare strict convexity**: when $\nabla^2\phi(s) s$ vanishes at some
   $s \ne 0$ (such as the smooth strictly convex, non-strongly-convex potential
   $\phi(s) = (s - 1)^4$ on $\mathbb{R}$), the closed-loop system admits the nonzero equilibrium
   $s(t) \equiv 1$, $\hat{a}(t) \equiv 1$ with $s(t) \not\to 0$, showing why bare strict convexity
   does not suffice.

All declarations live in `namespace Papers.arxiv_1912_13154`.

## Main declarations

- `hasDerivAt_lyapunov_nonEuclidean_tracking_grad`,
  `nonEuclidean_tracking_grad_convergence`: Section 3.2 gradient tracking-error Lyapunov identity
  and global convergence theorem.
- `hasDerivAt_lyapunov_nonEuclidean_tracking_bregman`,
  `nonEuclidean_tracking_bregman_convergence`: Section 3.2 Bregman tracking-error Lyapunov
  identity and global convergence theorem under off-origin quadratic positivity.
- `nonEuclidean_tracking_bregman_counterexample`: smooth strictly convex sharpness example
  ($\phi(s) = (s - 1)^4$) showing bare strict convexity does not suffice without strong convexity
  or off-origin quadratic positivity.

## Source correspondence

All references are to `arXiv:1912.13154v7`:
- Section 3.2 (*Non-Euclidean measure of the tracking error*):
  `hasDerivAt_lyapunov_nonEuclidean_tracking_grad`, `nonEuclidean_tracking_grad_convergence`,
  `hasDerivAt_lyapunov_nonEuclidean_tracking_bregman`, `nonEuclidean_tracking_bregman_convergence`,
  `nonEuclidean_tracking_bregman_counterexample`.

## Formalization notes

Section 3.2 of `arXiv:1912.13154v7` assumes strong convexity for $\phi$ while also motivating
even-power potentials $\phi(s) = s^p$ ($p \in \{2, 4, \dots\}$), whose Hessian vanishes at $s = 0$
for $p \ge 4$. `nonEuclidean_tracking_bregman_convergence` generalizes strong convexity to
off-origin quadratic positivity $s^\top \nabla^2\phi(s) s > 0$ for all $s \ne 0$ (covering all
even-power potentials), while `nonEuclidean_tracking_bregman_counterexample` verifies that
weakening further to bare strict convexity fails via $\phi(s) = (s - 1)^4$.
-/

public section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_1912_13154

section NonEuclideanTracking

variable {m p : ℕ}

private lemma inner_toEuclideanLin_eq_transpose
    (A : Matrix (Fin m) (Fin p) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin p)) :
    ⟪u, Matrix.toEuclideanLin A v⟫ = ⟪v, Matrix.toEuclideanLin Aᵀ u⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma norm_toEuclideanLin_le
    {A : Matrix (Fin m) (Fin p) ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ i j, |A i j| ≤ M) (v : EuclideanSpace ℝ (Fin p)) :
    ‖Matrix.toEuclideanLin A v‖ ≤ (m * p : ℝ) * M * ‖v‖ := by
  set w : EuclideanSpace ℝ (Fin m) := Matrix.toEuclideanLin A v
  have hw_decomp : w = ∑ i : Fin m, (w i) • EuclideanSpace.single i (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  have hw_coord : ∀ i : Fin m, |w i| ≤ (p : ℝ) * (M * ‖v‖) := fun i ↦ by
    change |∑ j : Fin p, A i j * v j| ≤ (p : ℝ) * (M * ‖v‖)
    calc |∑ j : Fin p, A i j * v j|
        ≤ ∑ j : Fin p, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin p, M * ‖v‖ := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (hA i j) (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j)
            (abs_nonneg _) hM
      _ = (p : ℝ) * (M * ‖v‖) := by simp
  calc ‖w‖ = ‖∑ i : Fin m, (w i) • EuclideanSpace.single i (1 : ℝ)‖ := by rw [← hw_decomp]
    _ ≤ ∑ i : Fin m, ‖(w i) • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
    _ = ∑ i : Fin m, |w i| := by simp [norm_smul, PiLp.norm_single]
    _ ≤ ∑ _i : Fin m, (p : ℝ) * (M * ‖v‖) := Finset.sum_le_sum fun i _ ↦ hw_coord i
    _ = (m * p : ℝ) * M * ‖v‖ := by simp; ring

/-- **Gradient tracking-error Lyapunov identity**: for multi-input error dynamics
`s' = -η s + Y (a_hat - a)` and `d/dt ∇ψ(a_hat) = -Yᵀ ∇g(s)`, the Lyapunov function
`V(t) = g(s(t)) - c + D_ψ(a, a_hat(t))` has exact derivative `-η ⟪∇g(s(t)), s(t)⟫`. -/
theorem hasDerivAt_lyapunov_nonEuclidean_tracking_grad
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ}
    {s : ℝ → EuclideanSpace ℝ (Fin m)}
    {a_hat a_hat' : ℝ → EuclideanSpace ℝ (Fin p)}
    {Y : ℝ → Matrix (Fin m) (Fin p) ℝ}
    {a : EuclideanSpace ℝ (Fin p)} {η c t : ℝ}
    (hg_diff : DifferentiableAt ℝ g (s t))
    (hψ_diff : ∀ τ, DifferentiableAt ℝ ψ (a_hat τ))
    (hs_deriv : HasDerivAt s
      (-η • s t + Matrix.toEuclideanLin (Y t) (a_hat t - a)) t)
    (ha_deriv : HasDerivAt a_hat (a_hat' t) t)
    (hlaw : HasDerivAt (fun r ↦ gradient ψ (a_hat r))
      (-(Matrix.toEuclideanLin (Y t)ᵀ (gradient g (s t)))) t) :
    HasDerivAt (fun τ ↦ g (s τ) - c + bregmanDivergence ψ a (a_hat τ))
      (-η * ⟪gradient g (s t), s t⟫) t := by
  have h1 : HasDerivAt (fun τ ↦ g (s τ) - c)
      ⟪gradient g (s t), -η • s t + Matrix.toEuclideanLin (Y t) (a_hat t - a)⟫ t := by
    simpa [InnerProductSpace.toDual_apply_apply] using
      (hg_diff.hasGradientAt.hasFDerivAt.comp_hasDerivAt t hs_deriv).sub_const c
  have h2 := hasDerivAt_bregmanDivergence_right (a := a) hψ_diff ha_deriv hlaw
  refine (h1.add h2).congr_deriv ?_
  rw [inner_add_right, inner_smul_right, inner_neg_right,
    inner_toEuclideanLin_eq_transpose (Y t)]
  ring

/-- **Global convergence of the gradient non-Euclidean tracking-error adaptation law**:
for multi-input error dynamics `s' = -η • s + Y(t)(a_hat(t) - a)` (`η > 0`) coupled to the
mirror-descent adaptation law `d/dt ∇ψ(a_hat(t)) = -Y(t)ᵀ ∇g(s(t))`, where `g` is `c_g`-strongly
convex (`c_g > 0`) and differentiable with `∇g(0) = 0` and continuous gradient, `ψ` is convex,
differentiable, and radially coercive in its second Bregman slot, and `Y` is entrywise bounded on
`[0, ∞)`, both `a_hat` and `s` remain bounded, `‖s‖^2` is integrable on `[0, ∞)`, and
`s(t) → 0` as `t → ∞`. -/
theorem nonEuclidean_tracking_grad_convergence
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ}
    {s : ℝ → EuclideanSpace ℝ (Fin m)}
    {a_hat a_hat' : ℝ → EuclideanSpace ℝ (Fin p)}
    {Y : ℝ → Matrix (Fin m) (Fin p) ℝ}
    {a : EuclideanSpace ℝ (Fin p)} {η c_g M_Y : ℝ}
    (hη : 0 < η) (hc_g : 0 < c_g)
    (hg_sc : StrongConvexOn Set.univ c_g g)
    (hg_diff : Differentiable ℝ g)
    (hg_zero : gradient g 0 = 0)
    (hgrad_g_cont : Continuous (gradient g))
    (hψ_conv : ConvexOn ℝ Set.univ ψ)
    (hψ_diff : Differentiable ℝ ψ)
    (hψ_coerc : Tendsto (fun v ↦ bregmanDivergence ψ a v)
      (Bornology.cobounded (EuclideanSpace ℝ (Fin p))) atTop)
    (hs_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt s (-η • s t + Matrix.toEuclideanLin (Y t) (a_hat t - a)) t)
    (ha_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt a_hat (a_hat' t) t)
    (hlaw : ∀ t ≥ (0 : ℝ), HasDerivAt (fun r ↦ gradient ψ (a_hat r))
      (-(Matrix.toEuclideanLin (Y t)ᵀ (gradient g (s t)))) t)
    (hY_bd : ∀ t ≥ (0 : ℝ), ∀ i j, |Y t i j| ≤ M_Y) :
    (∃ B_a ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖a_hat t‖ ≤ B_a) ∧
    (∃ B_s ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖s t‖ ≤ B_s) ∧
    IntegrableOn (fun t ↦ ‖s t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
    Tendsto s atTop (𝓝 0) := by
  set V : ℝ → ℝ := fun τ ↦ g (s τ) - g 0 + bregmanDivergence ψ a (a_hat τ)
  set V' : ℝ → ℝ := fun t ↦ -η * ⟪gradient g (s t), s t⟫
  set gd : ℝ → ℝ := fun t ↦ (η * c_g) * ‖s t‖ ^ 2
  have hg_lb : ∀ u : EuclideanSpace ℝ (Fin m), (c_g / 2) * ‖u‖ ^ 2 ≤ g u - g 0 := fun u ↦ by
    have hb := bregmanDivergence_ge_strongConvex hg_sc (hg_diff 0) u
    rw [(hg_diff 0).hasGradientAt.hasFDerivAt.bregmanDivergence_eq u,
      InnerProductSpace.toDual_apply_apply, hg_zero, inner_zero_left, sub_zero, sub_zero] at hb
    exact hb
  have hDψ_nn : ∀ v : EuclideanSpace ℝ (Fin p), 0 ≤ bregmanDivergence ψ a v := fun v ↦ by
    have h0 : StrongConvexOn Set.univ (0 : ℝ) ψ := by simpa [strongConvexOn_zero] using hψ_conv
    simpa using bregmanDivergence_ge_strongConvex h0 (hψ_diff v) a
  have hV_nn : ∀ t ≥ (0 : ℝ), 0 ≤ V t := fun t _ ↦
    add_nonneg ((by positivity : (0 : ℝ) ≤ (c_g / 2) * ‖s t‖ ^ 2).trans (hg_lb (s t)))
      (hDψ_nn (a_hat t))
  have hV_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt V (V' t) t := fun t ht ↦
    hasDerivAt_lyapunov_nonEuclidean_tracking_grad (hg_diff (s t)) (fun τ ↦ hψ_diff (a_hat τ))
      (hs_deriv t ht) (ha_deriv t ht) (hlaw t ht)
  have hs_cont : ContinuousOn s (Ici (0 : ℝ)) := fun t ht ↦
    (hs_deriv t ht).continuousAt.continuousWithinAt
  have hV'_cont : ContinuousOn V' (Ici (0 : ℝ)) :=
    continuousOn_const.mul ((hgrad_g_cont.comp_continuousOn hs_cont).inner hs_cont)
  have hgd_cont : ContinuousOn gd (Ici (0 : ℝ)) :=
    continuousOn_const.mul (hs_cont.norm.pow 2)
  have hdec : ∀ t ≥ (0 : ℝ), V' t ≤ -gd t := fun t _ ↦ by
    have hmono := gradient_strong_monotone_of_strongConvexOn hg_sc (hg_diff (s t)) (hg_diff 0)
    rw [hg_zero, sub_zero, sub_zero] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono hη.le
    dsimp [V', gd]; linarith
  obtain ⟨hV_le, hgd_int, _⟩ := lyapunov_nonneg_antitone_and_integrableOn hV_nn hV_deriv
    hV'_cont hgd_cont (fun t _ ↦ by dsimp [gd]; positivity) hdec
  have hs_L2 : IntegrableOn (fun t ↦ ‖s t‖ ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul (mul_pos hη hc_g) (hs_cont.norm.pow 2)
      (fun _ _ ↦ sq_nonneg _) (fun _ _ ↦ le_rfl) hgd_int
  obtain ⟨B_a, hB_a_nn, hB_a⟩ :=
    exists_norm_le_of_tendsto_bregmanDivergence_cobounded hψ_coerc (V 0)
  have ha_bd : ∀ t ≥ (0 : ℝ), ‖a_hat t‖ ≤ B_a ∧ ‖a_hat t - a‖ ≤ B_a + ‖a‖ := fun t ht ↦ by
    refine hB_a (a_hat t) ?_
    have h1 := hg_lb (s t)
    have h2 : 0 ≤ (c_g / 2) * ‖s t‖ ^ 2 := by positivity
    linarith [hV_le t ht]
  set B_s : ℝ := Real.sqrt (2 * V 0 / c_g)
  have hs_bd : ∀ t ≥ (0 : ℝ), ‖s t‖ ≤ B_s := fun t ht ↦ by
    have h1 : (c_g / 2) * ‖s t‖ ^ 2 ≤ V 0 :=
      (hg_lb (s t)).trans (by linarith [hV_le t ht, hDψ_nn (a_hat t)])
    have h2 : ‖s t‖ ^ 2 ≤ 2 * V 0 / c_g := by
      rw [le_div_iff₀ hc_g]; linarith
    rw [← Real.sqrt_sq (norm_nonneg (s t))]
    exact Real.sqrt_le_sqrt h2
  set M_Y' : ℝ := max M_Y 0
  have hM_Y'_nn : 0 ≤ M_Y' := le_max_right _ _
  set M_s' : ℝ := η * B_s + (m * p : ℝ) * M_Y' * (B_a + ‖a‖)
  have hs'_bd : ∀ t ≥ (0 : ℝ),
      ‖-η • s t + Matrix.toEuclideanLin (Y t) (a_hat t - a)‖ ≤ M_s' := fun t ht ↦ by
    have h1 : ‖-η • s t‖ ≤ η * B_s := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hη]
      exact mul_le_mul_of_nonneg_left (hs_bd t ht) hη.le
    have h2 : ‖Matrix.toEuclideanLin (Y t) (a_hat t - a)‖ ≤ (m * p : ℝ) * M_Y' * (B_a + ‖a‖) :=
      (norm_toEuclideanLin_le hM_Y'_nn (fun i j ↦ (hY_bd t ht i j).trans (le_max_left _ _))
        (a_hat t - a)).trans
        (mul_le_mul_of_nonneg_left (ha_bd t ht).2 (by positivity))
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  exact ⟨⟨B_a, hB_a_nn, fun t ht ↦ (ha_bd t ht).1⟩, ⟨B_s, Real.sqrt_nonneg _, hs_bd⟩, hs_L2,
    barbalat_sq_tendsto_zero (Real.sqrt_nonneg _) (by dsimp [M_s']; positivity)
      hs_L2 hs_deriv hs_bd hs'_bd⟩

/-- **Bregman tracking-error Lyapunov identity**: for multi-input error dynamics
`s' = -η s + Y (a_hat - a)` and `d/dt ∇ψ(a_hat) = -Yᵀ (H_φ(s) s)`, the Lyapunov function
`V(t) = D_φ(0, s(t)) + D_ψ(a, a_hat(t))` has exact derivative `-η * quadForm (H_φ (s t)) (s t)`
when `d/dt ∇φ(s(t)) = H_φ(s(t)) s'(t)` with symmetric state-dependent Hessian `H_φ(s(t))`. -/
theorem hasDerivAt_lyapunov_nonEuclidean_tracking_bregman
    {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ}
    {s : ℝ → EuclideanSpace ℝ (Fin m)}
    {a_hat a_hat' : ℝ → EuclideanSpace ℝ (Fin p)}
    {Y : ℝ → Matrix (Fin m) (Fin p) ℝ}
    {Hφ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {a : EuclideanSpace ℝ (Fin p)} {η t : ℝ}
    (hHφ_sym : (Hφ (s t)).IsSymm)
    (hφ_diff : ∀ τ, DifferentiableAt ℝ φ (s τ))
    (hψ_diff : ∀ τ, DifferentiableAt ℝ ψ (a_hat τ))
    (hs_deriv : HasDerivAt s
      (-η • s t + Matrix.toEuclideanLin (Y t) (a_hat t - a)) t)
    (hgradφ_deriv : HasDerivAt (fun r ↦ gradient φ (s r))
      (Matrix.toEuclideanLin (Hφ (s t))
        (-η • s t + Matrix.toEuclideanLin (Y t) (a_hat t - a))) t)
    (ha_deriv : HasDerivAt a_hat (a_hat' t) t)
    (hlaw : HasDerivAt (fun r ↦ gradient ψ (a_hat r))
      (-(Matrix.toEuclideanLin (Y t)ᵀ (Matrix.toEuclideanLin (Hφ (s t)) (s t)))) t) :
    HasDerivAt (fun τ ↦ bregmanDivergence φ 0 (s τ) + bregmanDivergence ψ a (a_hat τ))
      (-η * quadForm (Hφ (s t)) (s t)) t := by
  have h1 := hasDerivAt_bregmanDivergence_right (a := (0 : EuclideanSpace ℝ (Fin m)))
    hφ_diff hs_deriv hgradφ_deriv
  have h2 := hasDerivAt_bregmanDivergence_right (a := a) hψ_diff ha_deriv hlaw
  refine (h1.add h2).congr_deriv ?_
  rw [sub_zero, map_add, map_smul, inner_add_right, inner_smul_right, inner_neg_right]
  have hq : ⟪s t, Matrix.toEuclideanLin (Hφ (s t)) (s t)⟫ = quadForm (Hφ (s t)) (s t) := by
    rw [quadForm_def]; rfl
  have hcancel :
      ⟪s t, Matrix.toEuclideanLin (Hφ (s t)) (Matrix.toEuclideanLin (Y t) (a_hat t - a))⟫ =
      ⟪a_hat t - a, Matrix.toEuclideanLin (Y t)ᵀ (Matrix.toEuclideanLin (Hφ (s t)) (s t))⟫ := by
    rw [inner_toEuclideanLin_eq_transpose (Hφ (s t)), hHφ_sym.eq, real_inner_comm,
      inner_toEuclideanLin_eq_transpose (Y t)]
  rw [hq, hcancel]
  ring

private lemma norm_sq_bdd_of_linear_damping
    {s u : ℝ → EuclideanSpace ℝ (Fin m)} {η C : ℝ}
    (hη : 0 < η)
    (hs_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt s (-η • s t + u t) t)
    (hu_bd : ∀ t ≥ (0 : ℝ), ‖u t‖ ≤ C) :
    ∀ t ≥ (0 : ℝ), ‖s t‖ ^ 2 ≤ ‖s 0‖ ^ 2 + (C / η) ^ 2 := by
  let q : ℝ → ℝ := fun τ ↦ ‖s τ‖ ^ 2 - (C / η) ^ 2
  let w : ℝ → ℝ := fun τ ↦ Real.exp (η * τ) * q τ
  let w' : ℝ → ℝ := fun τ ↦
    Real.exp (η * τ) * η * q τ + Real.exp (η * τ) * (2 * ⟪s τ, -η • s τ + u τ⟫)
  have hw_d : ∀ τ ≥ (0 : ℝ), HasDerivAt w (w' τ) τ := fun τ hτ ↦ by
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (η * r)) (Real.exp (η * τ) * η) τ := by
      refine (((hasDerivAt_id τ).const_mul η).exp).congr_deriv ?_
      dsimp [id]; ring
    have hq : HasDerivAt q (2 * ⟪s τ, -η • s τ + u τ⟫) τ :=
      (hasDerivAt_norm_sq (hs_deriv τ hτ)).sub_const _
    exact hexp.mul hq
  have hw_cont : ContinuousOn w (Ici (0 : ℝ)) := fun τ hτ ↦
    (hw_d τ hτ).continuousAt.continuousWithinAt
  have hw_nonpos : ∀ τ ≥ (0 : ℝ), w' τ ≤ 0 := fun τ hτ ↦ by
    have hin : ⟪s τ, -η • s τ + u τ⟫ ≤ -η * ‖s τ‖ ^ 2 + ‖s τ‖ * C := by
      rw [inner_add_right, neg_smul, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hcs := (real_inner_le_norm (s τ) (u τ)).trans
        (mul_le_mul_of_nonneg_left (hu_bd τ hτ) (norm_nonneg (s τ)))
      linarith
    have hquad : η * q τ + 2 * ⟪s τ, -η • s τ + u τ⟫ ≤ 0 := by
      have hid : η * q τ + 2 * (-η * ‖s τ‖ ^ 2 + ‖s τ‖ * C) =
          -η * (‖s τ‖ - C / η) ^ 2 := by
        dsimp [q]; field_simp [hη.ne']; ring
      have hsq : 0 ≤ η * (‖s τ‖ - C / η) ^ 2 := mul_nonneg hη.le (sq_nonneg _)
      linarith
    have hfac : w' τ = Real.exp (η * τ) * (η * q τ + 2 * ⟪s τ, -η • s τ + u τ⟫) := by
      dsimp [w']; ring
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hquad
  have hanti : AntitoneOn w (Ici (0 : ℝ)) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hw_cont
      (fun τ hτ ↦ (hw_d τ (interior_subset hτ)).hasDerivWithinAt)
      (fun τ hτ ↦ hw_nonpos τ (interior_subset hτ))
  intro t ht
  have hwt : w t ≤ w 0 := hanti (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
  have hw0 : w 0 ≤ ‖s 0‖ ^ 2 := by
    dsimp [w, q]; rw [mul_zero, Real.exp_zero, one_mul]
    linarith [sq_nonneg (C / η)]
  by_cases hqt : 0 ≤ q t
  · have hexp_ge : 1 ≤ Real.exp (η * t) := Real.one_le_exp (mul_nonneg hη.le ht)
    have hqt_le : q t ≤ w t := by
      calc q t = 1 * q t := (one_mul _).symm
        _ ≤ Real.exp (η * t) * q t := mul_le_mul_of_nonneg_right hexp_ge hqt
    dsimp [q] at hqt_le
    linarith
  · push Not at hqt
    dsimp [q] at hqt
    linarith [sq_nonneg ‖s 0‖]

private lemma continuous_quadForm_self
    {Hφ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} (hHφ_cont : Continuous Hφ) :
    Continuous (fun u : EuclideanSpace ℝ (Fin m) ↦ quadForm (Hφ u) u) := by
  have heq : (fun u : EuclideanSpace ℝ (Fin m) ↦ quadForm (Hφ u) u) =
      fun u ↦ ∑ i : Fin m, u i * ∑ j : Fin m, Hφ u i j * u j := by
    ext u
    rw [quadForm_eq_dotProduct]
    simp [dotProduct, Matrix.mulVec]
  rw [heq]
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  refine ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).mul ?_
  refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
  have hij : Continuous (fun u ↦ Hφ u i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hHφ_cont)
  exact hij.mul (EuclideanSpace.proj (𝕜 := ℝ) j).continuous

private lemma tendsto_zero_of_bdd_and_quadForm_tendsto_zero
    {s : ℝ → EuclideanSpace ℝ (Fin m)}
    {Hφ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} {B_s : ℝ}
    (hHφ_cont : Continuous Hφ)
    (hHφ_pos : ∀ u ≠ 0, 0 < quadForm (Hφ u) u)
    (hs_bd : ∀ t ≥ (0 : ℝ), ‖s t‖ ≤ B_s)
    (hq_lim : Tendsto (fun t ↦ quadForm (Hφ (s t)) (s t)) atTop (𝓝 0)) :
    Tendsto s atTop (𝓝 0) := by
  let F : EuclideanSpace ℝ (Fin m) → ℝ := fun u ↦ quadForm (Hφ u) u
  have hF_cont : Continuous F := continuous_quadForm_self hHφ_cont
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  let K : Set (EuclideanSpace ℝ (Fin m)) := Metric.closedBall 0 B_s ∩ {u | ε ≤ ‖u‖}
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) B_s).inter_right
      (isClosed_le continuous_const continuous_norm)
  by_cases hK_ne : K.Nonempty
  · obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := hK_comp.exists_isMinOn hK_ne hF_cont.continuousOn
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
      have h1 : ε ≤ ‖u₀‖ := hu₀_mem.2
      rw [h0, norm_zero] at h1; linarith
    have hFu₀_pos : 0 < F u₀ := hHφ_pos u₀ hu₀_ne
    filter_upwards [eventually_ge_atTop (0 : ℝ),
      (Metric.tendsto_nhds.mp hq_lim) (F u₀) hFu₀_pos] with t ht hFt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    by_contra! hge
    have hmem : s t ∈ K := ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hs_bd t ht, hge⟩
    have hmin_le : F u₀ ≤ F (s t) := isMinOn_iff.mp hu₀_min (s t) hmem
    rw [Real.dist_eq, sub_zero] at hFt
    linarith [le_abs_self (F (s t))]
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    by_contra! hge
    exact hK_ne ⟨s t, by rw [Metric.mem_closedBall, dist_zero_right]; exact hs_bd t ht, hge⟩

/-- **Global convergence of the Bregman non-Euclidean tracking-error adaptation law**:
for multi-input error dynamics `s' = -η • s + Y(t)(a_hat(t) - a)` (`η > 0`) coupled to
`d/dt ∇ψ(a_hat(t)) = -Y(t)ᵀ (H_φ(s(t)) s(t))`, where `φ` is convex and differentiable with
continuous symmetric Hessian `H_φ` satisfying off-origin quadratic positivity
`∀ u ≠ 0, 0 < quadForm (H_φ u) u` (covering all even-power potentials
`φ(s) = ∑_i s_i^{2k}`, `k ≥ 1`), `ψ` is convex, differentiable, and radially coercive in
`D_ψ(a, ·)`, and `Y` is entrywise bounded on `[0, ∞)`, both `a_hat` and `s` remain bounded,
`t ↦ quadForm (H_φ (s t)) (s t)` is integrable on `[0, ∞)`, and `s(t) → 0` as `t → ∞`. -/
theorem nonEuclidean_tracking_bregman_convergence
    {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ}
    {s : ℝ → EuclideanSpace ℝ (Fin m)}
    {a_hat a_hat' : ℝ → EuclideanSpace ℝ (Fin p)}
    {Y : ℝ → Matrix (Fin m) (Fin p) ℝ}
    {Hφ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {a : EuclideanSpace ℝ (Fin p)} {η M_Y : ℝ}
    (hη : 0 < η)
    (hφ_conv : ConvexOn ℝ Set.univ φ)
    (hφ_diff : Differentiable ℝ φ)
    (hHφ_sym : ∀ u, (Hφ u).IsSymm)
    (hHφ_fderiv : ∀ u,
      HasFDerivAt (gradient φ) (Matrix.toEuclideanLin (Hφ u)).toContinuousLinearMap u)
    (hHφ_pos : ∀ u ≠ 0, 0 < quadForm (Hφ u) u)
    (hHφ_cont : Continuous Hφ)
    (hψ_conv : ConvexOn ℝ Set.univ ψ)
    (hψ_diff : Differentiable ℝ ψ)
    (hψ_coerc : Tendsto (fun v ↦ bregmanDivergence ψ a v)
      (Bornology.cobounded (EuclideanSpace ℝ (Fin p))) atTop)
    (hs_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt s (-η • s t + Matrix.toEuclideanLin (Y t) (a_hat t - a)) t)
    (ha_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt a_hat (a_hat' t) t)
    (hlaw : ∀ t ≥ (0 : ℝ), HasDerivAt (fun r ↦ gradient ψ (a_hat r))
      (-(Matrix.toEuclideanLin (Y t)ᵀ (Matrix.toEuclideanLin (Hφ (s t)) (s t)))) t)
    (hY_bd : ∀ t ≥ (0 : ℝ), ∀ i j, |Y t i j| ≤ M_Y) :
    (∃ B_a ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖a_hat t‖ ≤ B_a) ∧
    (∃ B_s ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖s t‖ ≤ B_s) ∧
    IntegrableOn (fun t ↦ quadForm (Hφ (s t)) (s t)) (Ici (0 : ℝ)) volume ∧
    Tendsto s atTop (𝓝 0) := by
  let V : ℝ → ℝ := fun τ ↦ bregmanDivergence φ 0 (s τ) + bregmanDivergence ψ a (a_hat τ)
  let V' : ℝ → ℝ := fun t ↦ -η * quadForm (Hφ (s t)) (s t)
  let gd : ℝ → ℝ := fun t ↦ η * quadForm (Hφ (s t)) (s t)
  have hq_nn : ∀ u : EuclideanSpace ℝ (Fin m), 0 ≤ quadForm (Hφ u) u := fun u ↦ by
    by_cases hu : u = 0
    · rw [hu, quadForm_zero_right]
    · exact (hHφ_pos u hu).le
  have hDφ_nn : ∀ u : EuclideanSpace ℝ (Fin m), 0 ≤ bregmanDivergence φ 0 u := fun u ↦ by
    have h0 : StrongConvexOn Set.univ (0 : ℝ) φ := by simpa [strongConvexOn_zero] using hφ_conv
    simpa using bregmanDivergence_ge_strongConvex h0 (hφ_diff u) 0
  have hDψ_nn : ∀ v : EuclideanSpace ℝ (Fin p), 0 ≤ bregmanDivergence ψ a v := fun v ↦ by
    have h0 : StrongConvexOn Set.univ (0 : ℝ) ψ := by simpa [strongConvexOn_zero] using hψ_conv
    simpa using bregmanDivergence_ge_strongConvex h0 (hψ_diff v) a
  have hV_nn : ∀ t ≥ (0 : ℝ), 0 ≤ V t := fun t _ ↦ add_nonneg (hDφ_nn (s t)) (hDψ_nn (a_hat t))
  have hV_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt V (V' t) t := fun t ht ↦
    hasDerivAt_lyapunov_nonEuclidean_tracking_bregman (hHφ_sym (s t)) (fun τ ↦ hφ_diff (s τ))
      (fun τ ↦ hψ_diff (a_hat τ)) (hs_deriv t ht)
      ((hHφ_fderiv (s t)).comp_hasDerivAt t (hs_deriv t ht)) (ha_deriv t ht) (hlaw t ht)
  have hs_cont : ContinuousOn s (Ici (0 : ℝ)) := fun t ht ↦
    (hs_deriv t ht).continuousAt.continuousWithinAt
  have hF_cont : Continuous (fun u : EuclideanSpace ℝ (Fin m) ↦ quadForm (Hφ u) u) :=
    continuous_quadForm_self hHφ_cont
  have hq_cont : ContinuousOn (fun t ↦ quadForm (Hφ (s t)) (s t)) (Ici (0 : ℝ)) :=
    hF_cont.comp_continuousOn hs_cont
  have hV'_cont : ContinuousOn V' (Ici (0 : ℝ)) := continuousOn_const.mul hq_cont
  have hgd_cont : ContinuousOn gd (Ici (0 : ℝ)) := continuousOn_const.mul hq_cont
  obtain ⟨hV_le, hgd_int, _⟩ := lyapunov_nonneg_antitone_and_integrableOn hV_nn hV_deriv
    hV'_cont hgd_cont (fun t _ ↦ mul_nonneg hη.le (hq_nn (s t)))
    (fun t _ ↦ by dsimp only [V', gd]; linarith)
  have hq_int : IntegrableOn (fun t ↦ quadForm (Hφ (s t)) (s t)) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul hη hq_cont (fun t _ ↦ hq_nn (s t))
      (fun _ _ ↦ le_rfl) hgd_int
  obtain ⟨B_a, hB_a_nn, hB_a⟩ :=
    exists_norm_le_of_tendsto_bregmanDivergence_cobounded hψ_coerc (V 0)
  have ha_bd : ∀ t ≥ (0 : ℝ), ‖a_hat t‖ ≤ B_a ∧ ‖a_hat t - a‖ ≤ B_a + ‖a‖ := fun t ht ↦
    hB_a (a_hat t) (by
      have hVt := hV_le t ht; have h0 := hDφ_nn (s t)
      change bregmanDivergence φ 0 (s t) + bregmanDivergence ψ a (a_hat t) ≤ V 0 at hVt
      linarith)
  let M_Y' : ℝ := max M_Y 0
  have hM_Y'_nn : 0 ≤ M_Y' := le_max_right _ _
  let C_u : ℝ := (m * p : ℝ) * M_Y' * (B_a + ‖a‖)
  have hu_bd : ∀ t ≥ (0 : ℝ), ‖Matrix.toEuclideanLin (Y t) (a_hat t - a)‖ ≤ C_u := fun t ht ↦
    (norm_toEuclideanLin_le hM_Y'_nn (fun i j ↦ (hY_bd t ht i j).trans (le_max_left _ _))
      (a_hat t - a)).trans
      (mul_le_mul_of_nonneg_left (ha_bd t ht).2 (by positivity))
  let B_s : ℝ := Real.sqrt (‖s 0‖ ^ 2 + (C_u / η) ^ 2)
  have hB_s_nn : 0 ≤ B_s := Real.sqrt_nonneg _
  have hs_bd : ∀ t ≥ (0 : ℝ), ‖s t‖ ≤ B_s := fun t ht ↦ by
    rw [← Real.sqrt_sq (norm_nonneg (s t))]
    exact Real.sqrt_le_sqrt (norm_sq_bdd_of_linear_damping hη hs_deriv hu_bd t ht)
  let M_s' : ℝ := η * B_s + C_u
  have hMs'_nn : 0 ≤ M_s' := by dsimp [M_s', C_u]; positivity
  have hs'_bd : ∀ t ≥ (0 : ℝ),
      ‖-η • s t + Matrix.toEuclideanLin (Y t) (a_hat t - a)‖ ≤ M_s' := fun t ht ↦ by
    have h1 : ‖-η • s t‖ ≤ η * B_s := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hη]
      exact mul_le_mul_of_nonneg_left (hs_bd t ht) hη.le
    exact (norm_add_le _ _).trans (add_le_add h1 (hu_bd t ht))
  have hs_uc : UniformContinuousOn s (Ici (0 : ℝ)) :=
    uniformContinuousOn_of_hasDerivAt_norm_le hMs'_nn hs_deriv hs'_bd
  have hF_uc : UniformContinuousOn (fun u ↦ quadForm (Hφ u) u) (Metric.closedBall 0 B_s) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) B_s).uniformContinuousOn_of_continuous
      hF_cont.continuousOn
  have hq_uc : UniformContinuousOn (fun t ↦ quadForm (Hφ (s t)) (s t)) (Ici (0 : ℝ)) :=
    hF_uc.comp hs_uc fun t ht ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact hs_bd t ht
  have hq_lim : Tendsto (fun t ↦ quadForm (Hφ (s t)) (s t)) atTop (𝓝 0) :=
    barbalat_tendsto_zero hq_int hq_uc
  exact ⟨⟨B_a, hB_a_nn, fun t ht ↦ (ha_bd t ht).1⟩, ⟨B_s, hB_s_nn, hs_bd⟩, hq_int,
    tendsto_zero_of_bdd_and_quadForm_tendsto_zero hHφ_cont hHφ_pos hs_bd hq_lim⟩

/-- **Counterexample to Bregman tracking-error convergence under bare strict convexity**:
on `EuclideanSpace ℝ (Fin 1)` (`m = p = 1`) with smooth strictly convex tracking potential
`φ(u) = (u_0 - 1)^4` (whose Bregman divergence `D_φ(0, u) = 3 u_0^4 - 8 u_0^3 + 6 u_0^2` is
radially coercive and whose Hessian `H_φ(u) = [12 (u_0 - 1)^2]` is continuous, symmetric, and
positive semidefinite), `1`-strongly convex parameter potential `ψ(v) = (1 / 2) * ‖v‖^2`,
damping `η = 1 > 0`, constant bounded regressor `Y(t) ≡ [1]`, and true parameter `a = 0`, the
constant equilibrium trajectory `s(t) ≡ 1`, `a_hat(t) ≡ 1` satisfies both closed-loop ODEs
`s' = -η s + Y (a_hat - a)` and `d/dt ∇ψ(a_hat) = -Yᵀ (H_φ(s) s)` on `[0, ∞)` (since
`H_φ(1) = [0]`), yet `s(t) ↛ 0` as `t → ∞`. -/
theorem nonEuclidean_tracking_bregman_counterexample :
    ∃ (φ ψ : EuclideanSpace ℝ (Fin 1) → ℝ)
      (s a_hat a_hat' : ℝ → EuclideanSpace ℝ (Fin 1))
      (Y : ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (Hφ : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (a : EuclideanSpace ℝ (Fin 1)) (η M_Y : ℝ),
      0 < η ∧
      StrictConvexOn ℝ Set.univ φ ∧
      Differentiable ℝ φ ∧
      Tendsto (fun u ↦ bregmanDivergence φ 0 u)
        (Bornology.cobounded (EuclideanSpace ℝ (Fin 1))) atTop ∧
      (∀ u, (Hφ u).IsSymm) ∧
      (∀ u, (Hφ u).PosSemidef) ∧
      (∀ u, HasFDerivAt (gradient φ) (Matrix.toEuclideanLin (Hφ u)).toContinuousLinearMap u) ∧
      Continuous Hφ ∧
      StrongConvexOn Set.univ (1 : ℝ) ψ ∧
      Differentiable ℝ ψ ∧
      Tendsto (fun v ↦ bregmanDivergence ψ a v)
        (Bornology.cobounded (EuclideanSpace ℝ (Fin 1))) atTop ∧
      (∀ t ≥ (0 : ℝ),
        HasDerivAt s (-η • s t + Matrix.toEuclideanLin (Y t) (a_hat t - a)) t) ∧
      (∀ t ≥ (0 : ℝ), HasDerivAt a_hat (a_hat' t) t) ∧
      (∀ t ≥ (0 : ℝ), HasDerivAt (fun r ↦ gradient ψ (a_hat r))
        (-(Matrix.toEuclideanLin (Y t)ᵀ (Matrix.toEuclideanLin (Hφ (s t)) (s t)))) t) ∧
      (∀ t ≥ (0 : ℝ), ∀ i j, |Y t i j| ≤ M_Y) ∧
      ¬ Tendsto s atTop (𝓝 0) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦ (u 0 - 1) ^ 4
  let Hφ : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun u ↦ Matrix.of fun _ _ ↦ 12 * (u 0 - 1) ^ 2
  let ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2
  let s : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e₀
  let a_hat : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e₀
  let a_hat' : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let a : EuclideanSpace ℝ (Fin 1) := 0
  let Y : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  have hφ_sc : StrictConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun u _ v _ huv α β hα hβ hαβ ↦ ?_⟩
    have huv0 : u 0 ≠ v 0 := fun h0 ↦ huv (by ext i; fin_cases i; exact h0)
    have hsq_pos : 0 < (u 0 - v 0) ^ 2 := sq_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr huv0)) |>
      fun h ↦ by rwa [sq_abs] at h
    have hβ_eq : β = 1 - α := by linarith
    change (α * u 0 + β * v 0 - 1) ^ 4 < α * (u 0 - 1) ^ 4 + β * (v 0 - 1) ^ 4
    set x : ℝ := u 0 - 1
    set y : ℝ := v 0 - 1
    have hxy : x - y = u 0 - v 0 := by dsimp [x, y]; ring
    have hcomb : α * u 0 + β * v 0 - 1 = α * x + (1 - α) * y := by
      rw [hβ_eq]; dsimp [x, y]; ring
    rw [hcomb, hβ_eq]
    have hid : α * x ^ 4 + (1 - α) * y ^ 4 - (α * x + (1 - α) * y) ^ 4 =
        α * (1 - α) * (x - y) ^ 2 *
          (6 * (α * x + (1 - α) * y + ((1 - 2 * α) / 3) * (x - y)) ^ 2 +
            (1 / 3 : ℝ) * (α ^ 2 + α * (1 - α) + (1 - α) ^ 2) * (x - y) ^ 2) := by ring
    have h1a : 0 < 1 - α := by linarith
    have h1 : 0 < α * (1 - α) * (x - y) ^ 2 := by
      rw [hxy]; exact mul_pos (mul_pos hα h1a) hsq_pos
    have h2 : 0 < (1 / 3 : ℝ) * (α ^ 2 + α * (1 - α) + (1 - α) ^ 2) * (x - y) ^ 2 := by
      rw [hxy]
      have hmid : 0 < α ^ 2 + α * (1 - α) + (1 - α) ^ 2 := by positivity
      exact mul_pos (mul_pos (by norm_num) hmid) hsq_pos
    have h3 : 0 ≤ 6 * (α * x + (1 - α) * y + ((1 - 2 * α) / 3) * (x - y)) ^ 2 := by positivity
    nlinarith [mul_pos h1 (add_pos_of_nonneg_of_pos h3 h2)]
  have hφ_grad_at : ∀ u : EuclideanSpace ℝ (Fin 1),
      HasGradientAt φ ((4 * (u 0 - 1) ^ 3) • e₀) u := fun u ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hf0 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0 - 1) p₀ u :=
      p₀.hasFDerivAt.sub_const 1
    refine (hf0.pow 4).congr_fderiv ?_
    ext w
    simp [InnerProductSpace.toDual_apply_apply, e₀, p₀, PiLp.inner_apply, PiLp.single_apply]
  have hφ_diff : Differentiable ℝ φ := fun u ↦ (hφ_grad_at u).differentiableAt
  have hφ_grad : gradient φ = fun u ↦ (4 * (u 0 - 1) ^ 3) • e₀ :=
    funext fun u ↦ (hφ_grad_at u).gradient
  have hφ_coerc : Tendsto (fun u ↦ bregmanDivergence φ 0 u)
      (Bornology.cobounded (EuclideanSpace ℝ (Fin 1))) atTop := by
    rw [tendsto_atTop]
    intro C
    set M := max C 0 + 1
    filter_upwards [tendsto_norm_cobounded_atTop.eventually
      (eventually_ge_atTop (Real.sqrt (3 * M / 2)))] with u hu
    have hnorm_sq : ‖u‖ ^ 2 = (u 0) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    have hge_M : 3 * M / 2 ≤ (u 0) ^ 2 := by
      have h1 := mul_self_le_mul_self (Real.sqrt_nonneg _) hu
      rwa [← sq, ← sq, Real.sq_sqrt (by dsimp [M]; positivity), hnorm_sq] at h1
    have hbreg : bregmanDivergence φ 0 u =
        (u 0) ^ 2 * (3 * (u 0 - 4 / 3) ^ 2 + 2 / 3) := by
      rw [(hφ_grad_at u).hasFDerivAt.bregmanDivergence_eq 0, InnerProductSpace.toDual_apply_apply]
      simp [φ, e₀, PiLp.inner_apply, PiLp.single_apply]; ring
    rw [hbreg]
    have hsq_nn : 0 ≤ (u 0) ^ 2 * (3 * (u 0 - 4 / 3) ^ 2) := by positivity
    have hCM : C ≤ M := by dsimp [M]; linarith [le_max_left C 0]
    nlinarith
  have hHφ_sym : ∀ u, (Hφ u).IsSymm := fun u ↦ by ext i j; fin_cases i; fin_cases j; rfl
  have hHφ_psd : ∀ u, (Hφ u).PosSemidef := fun u ↦ by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHφ_sym u, fun x ↦ ?_⟩
    change 0 ≤ star x ⬝ᵥ (Hφ u *ᵥ x)
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, star_trivial, Hφ, Matrix.of_apply]
    have hsq : 0 ≤ (u 0 - 1) ^ 2 * (x 0 * x 0) :=
      mul_nonneg (sq_nonneg _) (mul_self_nonneg (x 0))
    linarith
  have hHφ_fderiv : ∀ u,
      HasFDerivAt (gradient φ) (Matrix.toEuclideanLin (Hφ u)).toContinuousLinearMap u := fun u ↦ by
    rw [hφ_grad]
    have hf0 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0 - 1) p₀ u :=
      p₀.hasFDerivAt.sub_const 1
    have hf1 := ((hf0.pow 3).const_mul (4 : ℝ)).smul_const e₀
    refine hf1.congr_fderiv ?_
    ext w i; fin_cases i
    simp [ContinuousLinearMap.smulRight_apply, Matrix.mulVec, dotProduct, Hφ, e₀, p₀]
    ring
  have hHφ_cont : Continuous Hφ :=
    continuous_matrix fun _ _ ↦ continuous_const.mul ((p₀.continuous.sub continuous_const).pow 2)
  have hψ_sc : StrongConvexOn Set.univ (1 : ℝ) ψ := by
    refine ⟨convex_univ, fun u _ v _ α β hα hβ hαβ ↦ ?_⟩
    dsimp only [ψ]; rw [smul_eq_mul, smul_eq_mul]
    have hβ_eq : β = 1 - α := by linarith
    have hexp1 : ‖α • u + β • v‖ ^ 2 = α ^ 2 * ‖u‖ ^ 2 + 2 * α * β * ⟪u, v⟫ + β ^ 2 * ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
        RCLike.conj_to_real, RCLike.conj_to_real, real_inner_comm v u,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
    have hexp2 : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫ + ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_comm v u, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
    rw [hexp1, hexp2, hβ_eq]
    linarith [show α * ((1 / 2 : ℝ) * ‖u‖ ^ 2) + (1 - α) * ((1 / 2 : ℝ) * ‖v‖ ^ 2) -
      α * (1 - α) * ((1 / 2 : ℝ) * (1 : ℝ) * (‖u‖ ^ 2 - 2 * ⟪u, v⟫ + ‖v‖ ^ 2)) -
      (1 / 2 : ℝ) * (α ^ 2 * ‖u‖ ^ 2 + 2 * α * (1 - α) * ⟪u, v⟫ + (1 - α) ^ 2 * ‖v‖ ^ 2) = 0 by
      ring]
  have hψ_grad_at : ∀ v : EuclideanSpace ℝ (Fin 1), HasGradientAt ψ v v := fun v ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hasFDerivAt_half_norm_sq v).congr_fderiv ?_
    ext w; rw [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  have hψ_diff : Differentiable ℝ ψ := fun v ↦ (hψ_grad_at v).differentiableAt
  have hψ_coerc : Tendsto (fun v ↦ bregmanDivergence ψ a v)
      (Bornology.cobounded (EuclideanSpace ℝ (Fin 1))) atTop :=
    tendsto_bregmanDivergence_cobounded_of_strongConvexOn zero_lt_one hψ_sc hψ_diff a
  have hs_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt s (-(1 : ℝ) • s t + Matrix.toEuclideanLin (Y t) (a_hat t - a)) t := fun t _ ↦ by
    refine (hasDerivAt_const t e₀).congr_deriv ?_
    ext i; fin_cases i
    simp [s, a_hat, a, Y, e₀]
  have hlaw : ∀ t ≥ (0 : ℝ), HasDerivAt (fun r ↦ gradient ψ (a_hat r))
      (-(Matrix.toEuclideanLin (Y t)ᵀ (Matrix.toEuclideanLin (Hφ (s t)) (s t)))) t := fun t _ ↦ by
    have hψ_id : (fun r ↦ gradient ψ (a_hat r)) = fun _ ↦ e₀ :=
      funext fun r ↦ (hψ_grad_at (a_hat r)).gradient
    rw [hψ_id]
    refine (hasDerivAt_const t e₀).congr_deriv ?_
    have hH0 : Hφ (s t) = 0 := by ext i j; simp [Hφ, s, e₀]
    simp [hH0]
  have hnot_lim : ¬ Tendsto s atTop (𝓝 0) := by
    intro hlim
    have heq : (e₀ : EuclideanSpace ℝ (Fin 1)) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    simp [e₀] at h1
  exact ⟨φ, ψ, s, a_hat, a_hat', Y, Hφ, a, 1, 1, zero_lt_one, hφ_sc, hφ_diff, hφ_coerc, hHφ_sym,
    hHφ_psd, hHφ_fderiv, hHφ_cont, hψ_sc, hψ_diff, hψ_coerc, hs_deriv,
    fun t _ ↦ hasDerivAt_const t e₀, hlaw,
    fun _ _ i j ↦ by fin_cases i; fin_cases j; simp [Y], hnot_lim⟩

end NonEuclideanTracking

end Papers.arxiv_1912_13154
