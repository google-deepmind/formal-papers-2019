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
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_1912_13154.SlidingFilter

/-!
# Implicit Regularization of Natural Gradient and Mirror-Descent Adaptation Laws

This module formalizes Section 3.1 (Propositions 3.1–3.2, with proofs in Appendices F.1–F.2) and
Appendix G.1 (Proposition G.1) of Boffi and Slotine, *Implicit Regularization and Momentum
Algorithms in Nonlinearly Parameterized Adaptive Control and Prediction* (`arXiv:1912.13154v7`):

1. **Trajectory interpolation set $\mathcal{A}$ (Section 3.1)**:
   `interpolatingSet f x a = {θ | ∀ t ≥ 0, f (x t) θ t = f (x t) a t}` (polymorphic in output
   type, covering both scalar-valued and vector-valued dynamics).
2. **Implicit regularization for linearly parameterized natural gradient adaptation
   (Proposition 3.1, Section 3.1)**: if $\frac{d}{dt} \nabla \psi(\hat{a}(t)) = -s(t) Y(x(t), t)$
   with strictly convex $\psi$ and $\hat{a}(t) \to \hat{a}_\infty \in \mathcal{A}$, then
   $\hat{a}_\infty$ is the **unique** minimizer of $D_\psi(\theta, \hat{a}(0))$ over
   $\theta \in \mathcal{A}$. In particular, if $\hat{a}(0)$ minimizes $\psi$ globally, then
   $\hat{a}_\infty$ is the unique minimizer of $\psi(\theta)$ over $\mathcal{A}$.
3. **Implicit regularization for nonlinearly parameterized natural gradient adaptation
   (Proposition 3.2, Section 3.1)**: under Trajectory Invertibility (Assumption 3.1), if
   $\frac{d}{dt} \nabla \psi(\hat{a}(t)) = -\tilde{f}(x(t), \hat{a}(t), a, t)\,\alpha(x(t), t)$
   and $\hat{a}(t) \to \hat{a}_\infty \in \mathcal{A}$, then $\hat{a}_\infty$ is the unique
   minimizer of $D_\psi(\theta, \hat{a}(0))$ over $\theta \in \mathcal{A}$ (and of $\psi$ when
   $\hat{a}(0)$ minimizes $\psi$).
4. **Implicit regularization for higher-order (momentum) velocity-gradient adaptation
   (Proposition G.1, Appendix G.1)**: for the general linearly-parameterized local velocity
   gradient momentum law $\dot{\hat{a}} = \beta \mathcal{N}(t)(\hat{v} - \hat{a})$,
   $\frac{d}{dt}\nabla\psi(\hat{v}(t)) = -Y(x(t), t)^\top w(t)$ (where $w(t) =
   \frac{\partial Q}{\partial x}(x(t), t) \in \mathbb{R}^m$ and $Y(x, t) \in \mathbb{R}^{m \times
   p}$), if $\hat{a}(t) \to \hat{a}_\infty \in \mathcal{A}$ and $Y(x(t), t)^\top w(t) \to 0$, then
   $\hat{v}(t) \to \hat{a}_\infty$ and $\hat{a}_\infty$ is the unique minimizer of
   $D_\psi(\theta, \hat{v}(0))$ over $\theta \in \mathcal{A}$ (and of $\psi$ when $\hat{v}(0)$
   minimizes $\psi$). The Slotine–Li sliding-error specialization `implicit_reg_higherOrder`
   derives the vanishing forcing $s(t) Y(x(t), t) \to 0$ automatically from
   $s' = -\eta s + \langle Y, \hat{a} - a \rangle$ and bounded $Y$.
5. **Nontrivial intended-domain witness**: explicit 2D overparameterized linear adaptive system
   with quadratic potential $\psi(\theta) = \frac{1}{2} \|\theta\|^2$, showing minimum-$\ell_2$-norm
   implicit regularization along a non-persistently-exciting trajectory.

(Section 3.2's non-Euclidean tracking-error adaptation laws are formalized in
`Papers.arxiv_1912_13154.NonEuclideanTracking`.)

All declarations live in `namespace Papers.arxiv_1912_13154`.

## Main declarations

- `interpolatingSet`, `interpolatingSet_def`,
  `mem_interpolatingSet_iff`, `self_mem_interpolatingSet`:
  trajectory interpolation set $\mathcal{A}$ (Section 3.1).
- `bregman_conservation_along_mirror_law`,
  `bregmanDivergence_eq_sub_of_isMinOn_univ`,
  `bregmanDivergence_pos_of_strictConvexOn`: core mirror-descent Bregman
  conservation and strict convexity helpers.
- `implicit_reg_linear`, `implicit_reg_linear_min_potential`:
  Proposition 3.1 (Section 3.1).
- `isInvertibleOnTrajectory_of_singleLayer`,
  `implicit_reg_nonlinear`, `implicit_reg_nonlinear_min_potential`:
  Assumption 3.1 and Proposition 3.2 (Section 3.1).
- `tendsto_of_mirror_deriv_coupling`,
  `implicit_reg_velocityGradient_momentum`,
  `implicit_reg_velocityGradient_momentum_min_potential`,
  `implicit_reg_higherOrder`,
  `implicit_reg_higherOrder_min_potential`: Proposition G.1 (Appendix G.1) for general
  linearly-parameterized velocity-gradient momentum laws and its Slotine–Li sliding specialization.
- `implicit_reg_linear_witness`: active non-degenerate 2D witness verifying joint
  satisfiability of Proposition 3.1's hypotheses.

## Source correspondence

All references are to `arXiv:1912.13154v7`:
- Section 3.1, Proposition 3.1 & Appendix F.1:
  `interpolatingSet`, `interpolatingSet_def`, `mem_interpolatingSet_iff`,
  `implicit_reg_linear`, `implicit_reg_linear_min_potential`.
- Section 3.1, Assumption 3.1, Proposition 3.2 & Appendix F.2:
  `isInvertibleOnTrajectory_of_singleLayer`, `implicit_reg_nonlinear`,
  `implicit_reg_nonlinear_min_potential`.
- Appendix G.1, Proposition G.1:
  `tendsto_of_mirror_deriv_coupling`, `implicit_reg_velocityGradient_momentum`,
  `implicit_reg_velocityGradient_momentum_min_potential`, `implicit_reg_higherOrder`,
  `implicit_reg_higherOrder_min_potential`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_1912_13154

/-! ### 1. Trajectory Interpolation Set -/

section InterpolatingSet

variable {n p : ℕ} {α : Type*}

/-- **Trajectory interpolation set** (Section 3.1, label: `set:A`): the set of parameter vectors
`θ` whose dynamics `f (x t) θ t` matches the true dynamics `f (x t) a t` for all `t ≥ 0`. -/
@[expose]
def interpolatingSet
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → α)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (a : EuclideanSpace ℝ (Fin p)) :
    Set (EuclideanSpace ℝ (Fin p)) :=
  {θ | ∀ t ≥ (0 : ℝ), f (x t) θ t = f (x t) a t}

/-- Definitional unfolding of `interpolatingSet`. -/
theorem interpolatingSet_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → α)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (a : EuclideanSpace ℝ (Fin p)) :
    interpolatingSet f x a = {θ | ∀ t ≥ (0 : ℝ), f (x t) θ t = f (x t) a t} :=
  rfl

@[simp, grind =]
theorem mem_interpolatingSet_iff
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → α)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (a θ : EuclideanSpace ℝ (Fin p)) :
    θ ∈ interpolatingSet f x a ↔ ∀ t ≥ (0 : ℝ), f (x t) θ t = f (x t) a t :=
  Iff.rfl

/-- The true parameter vector `a` always belongs to `interpolatingSet f x a`. -/
theorem self_mem_interpolatingSet
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → α)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (a : EuclideanSpace ℝ (Fin p)) :
    a ∈ interpolatingSet f x a :=
  fun _ _ ↦ rfl

end InterpolatingSet

/-! ### 2. Core Mirror-Descent Bregman Conservation Identity -/

section CoreIdentity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Finite-horizon Bregman conservation along a mirror-descent curve**:
if `w : ℝ → E` is differentiable on `[0, t]`, `ψ : E → ℝ` is differentiable along `w`, and
`τ ↦ gradient ψ (w τ)` has continuous derivative `u : ℝ → E` on `[0, t]`, then for every fixed
`θ : E`,
`D_ψ(θ, w(0)) = D_ψ(θ, w(t)) + ∫₀ᵗ ⟪θ - w(τ), u(τ)⟫ dτ`. -/
theorem bregman_conservation_along_mirror_law {ψ : E → ℝ} {w w' u : ℝ → E} {t : ℝ}
    (ht : 0 ≤ t)
    (hψ_diff : ∀ τ, DifferentiableAt ℝ ψ (w τ))
    (hw_deriv : ∀ τ ∈ Icc (0 : ℝ) t, HasDerivAt w (w' τ) τ)
    (hgrad_deriv : ∀ τ ∈ Icc (0 : ℝ) t, HasDerivAt (fun r ↦ gradient ψ (w r)) (u τ) τ)
    (hcont : ContinuousOn (fun τ ↦ ⟪w τ, u τ⟫) (Icc (0 : ℝ) t))
    (hu_cont : ContinuousOn u (Icc (0 : ℝ) t))
    (θ : E) :
    bregmanDivergence ψ θ (w 0) =
      bregmanDivergence ψ θ (w t) + ∫ τ in (0 : ℝ)..t, ⟪θ - w τ, u τ⟫ := by
  have hderiv : ∀ τ ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun r ↦ bregmanDivergence ψ θ (w r)) ⟪w τ - θ, u τ⟫ τ := fun τ hτ ↦ by
    rw [uIcc_of_le ht] at hτ
    exact hasDerivAt_bregmanDivergence_right hψ_diff (hw_deriv τ hτ) (hgrad_deriv τ hτ)
  have hint_w : IntervalIntegrable (fun τ ↦ ⟪w τ - θ, u τ⟫) volume 0 t := by
    have heq : (fun τ ↦ ⟪w τ - θ, u τ⟫) = fun τ ↦ ⟪w τ, u τ⟫ - ⟪θ, u τ⟫ := by
      ext τ; exact inner_sub_left _ _ _
    rw [heq]
    exact (hcont.sub (continuousOn_const.inner hu_cont)).intervalIntegrable_of_Icc ht
  have hftc : ∫ τ in (0 : ℝ)..t, ⟪w τ - θ, u τ⟫ =
      bregmanDivergence ψ θ (w t) - bregmanDivergence ψ θ (w 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_w
  have hneg : ∫ τ in (0 : ℝ)..t, ⟪θ - w τ, u τ⟫ = -∫ τ in (0 : ℝ)..t, ⟪w τ - θ, u τ⟫ := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [← neg_sub (w τ) θ, inner_neg_left]
  linarith

end CoreIdentity

/-! ### 3. Implicit Regularization for First-Order and Higher-Order Natural Laws -/

section ImplicitRegularization

variable {n p : ℕ}

/-- **Bregman divergence at a global minimizer of `ψ`** reduces to `ψ(θ) - ψ(w₀)`:
if `ψ` is differentiable at `w₀` and `IsMinOn ψ univ w₀`, then `fderiv ℝ ψ w₀ = 0`, so
`D_ψ(θ, w₀) = ψ θ - ψ w₀`. -/
theorem bregmanDivergence_eq_sub_of_isMinOn_univ {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ψ : E → ℝ} {w₀ : E} (hψ_diff : DifferentiableAt ℝ ψ w₀)
    (hmin : IsMinOn ψ Set.univ w₀) (θ : E) :
    bregmanDivergence ψ θ w₀ = ψ θ - ψ w₀ := by
  have hloc : IsLocalMin ψ w₀ := hmin.isLocalMin Filter.univ_mem
  have hf0 : fderiv ℝ ψ w₀ = 0 := IsLocalMin.fderiv_eq_zero hloc
  rw [hψ_diff.hasFDerivAt.bregmanDivergence_eq θ, hf0, zero_apply, sub_zero]

/-- **Strict positivity of Bregman divergence for strictly convex `ψ` differentiable at `y`**:
if `ψ` is strictly convex on `univ` and differentiable at `y`, then `0 < D_ψ(x, y)` for `x ≠ y`. -/
theorem bregmanDivergence_pos_of_strictConvexOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ψ : E → ℝ} (hψ_sc : StrictConvexOn ℝ Set.univ ψ)
    {y : E} (hψ_diff : DifferentiableAt ℝ ψ y) {x : E} (hxy : x ≠ y) :
    0 < bregmanDivergence ψ x y := by
  rw [hψ_diff.hasFDerivAt.bregmanDivergence_eq x]
  have hmid_lt : ψ ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • x) <
      (1 / 2 : ℝ) * ψ y + (1 / 2 : ℝ) * ψ x := by
    have := hψ_sc.2 (mem_univ y) (mem_univ x) hxy.symm
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simpa [smul_eq_mul] using this
  have hconv_ge : ψ y + fderiv ℝ ψ y (((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • x) - y) ≤
      ψ ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • x) := by
    have hge := bregmanDivergence_ge_strongConvex (l := 0)
      (by simpa [strongConvexOn_zero] using hψ_sc.convexOn) hψ_diff
      ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • x)
    rw [hψ_diff.hasFDerivAt.bregmanDivergence_eq] at hge
    linarith
  have hdiff : ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • x) - y = (1 / 2 : ℝ) • (x - y) := by module
  rw [hdiff, map_smul, smul_eq_mul] at hconv_ge
  linarith

/-- **Implicit regularization for linearly parameterized natural gradient / mirror-descent
adaptation** (Proposition 3.1, label: `prop:implicit_reg`): consider
$f(x, \theta, t) = \langle Y(x, t), \theta \rangle$ and the natural adaptation law
$\frac{d}{dt}\nabla\psi(\hat{a}(t)) = -s(t) Y(x(t), t)$ for a strictly convex differentiable
potential $\psi$ (with continuous gradient at $\hat{a}_\infty$). Assume
$\hat{a}(t) \to \hat{a}_\infty \in \mathcal{A}$. Then $\hat{a}_\infty$ is the **unique** minimizer
of $D_\psi(\theta, \hat{a}(0))$ over $\theta \in \mathcal{A}$. -/
theorem implicit_reg_linear
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ}
    {Y : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin p)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {s : ℝ → ℝ}
    {a_hat a_hat' : ℝ → EuclideanSpace ℝ (Fin p)}
    {a a_inf : EuclideanSpace ℝ (Fin p)}
    (hψ_sc : StrictConvexOn ℝ Set.univ ψ)
    (hψ_diff : ∀ τ, DifferentiableAt ℝ ψ (a_hat τ))
    (hψ_diff_inf : DifferentiableAt ℝ ψ a_inf)
    (hgrad_cont_inf : ContinuousAt (gradient ψ) a_inf)
    (ha_deriv : ∀ τ ≥ (0 : ℝ), HasDerivAt a_hat (a_hat' τ) τ)
    (hlaw : ∀ τ ≥ (0 : ℝ),
      HasDerivAt (fun r ↦ gradient ψ (a_hat r)) (-(s τ) • Y (x τ) τ) τ)
    (hY_cont : ContinuousOn (fun τ ↦ -(s τ) • Y (x τ) τ) (Ici (0 : ℝ)))
    (hlim : Tendsto a_hat atTop (𝓝 a_inf))
    (hinf_mem : a_inf ∈ interpolatingSet (fun z θ t ↦ ⟪Y z t, θ⟫) x a) :
    IsMinOn (fun θ ↦ bregmanDivergence ψ θ (a_hat 0))
        (interpolatingSet (fun z θ t ↦ ⟪Y z t, θ⟫) x a) a_inf ∧
      ∀ θ ∈ interpolatingSet (fun z θ t ↦ ⟪Y z t, θ⟫) x a, θ ≠ a_inf →
        bregmanDivergence ψ a_inf (a_hat 0) < bregmanDivergence ψ θ (a_hat 0) := by
  have ha_cont : ContinuousOn a_hat (Ici (0 : ℝ)) := fun τ hτ ↦
    (ha_deriv τ hτ).continuousAt.continuousWithinAt
  have hcons : ∀ θ ∈ interpolatingSet (fun z θ t ↦ ⟪Y z t, θ⟫) x a, ∀ t ≥ (0 : ℝ),
      bregmanDivergence ψ θ (a_hat 0) - bregmanDivergence ψ θ (a_hat t) =
        bregmanDivergence ψ a_inf (a_hat 0) - bregmanDivergence ψ a_inf (a_hat t) := by
    intro θ hθ t ht
    have hsub : Icc (0 : ℝ) t ⊆ Ici (0 : ℝ) := fun τ hτ ↦ hτ.1
    have h1 := bregman_conservation_along_mirror_law ht hψ_diff
      (fun τ hτ ↦ ha_deriv τ hτ.1) (fun τ hτ ↦ hlaw τ hτ.1)
      ((ha_cont.mono hsub).inner (hY_cont.mono hsub)) (hY_cont.mono hsub) θ
    have h2 := bregman_conservation_along_mirror_law ht hψ_diff
      (fun τ hτ ↦ ha_deriv τ hτ.1) (fun τ hτ ↦ hlaw τ hτ.1)
      ((ha_cont.mono hsub).inner (hY_cont.mono hsub)) (hY_cont.mono hsub) a_inf
    have hint_eq : ∫ τ in (0 : ℝ)..t, ⟪θ - a_hat τ, -(s τ) • Y (x τ) τ⟫ =
        ∫ τ in (0 : ℝ)..t, ⟪a_inf - a_hat τ, -(s τ) • Y (x τ) τ⟫ := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le ht] at hτ
      have hθ_eq : ⟪Y (x τ) τ, θ⟫ = ⟪Y (x τ) τ, a⟫ := hθ τ hτ.1
      have hinf_eq : ⟪Y (x τ) τ, a_inf⟫ = ⟪Y (x τ) τ, a⟫ := hinf_mem τ hτ.1
      simp only [inner_sub_left, inner_smul_right]
      rw [real_inner_comm (Y (x τ) τ) θ, real_inner_comm (Y (x τ) τ) a_inf, hθ_eq, hinf_eq]
    linarith
  have hD_lim : ∀ θ : EuclideanSpace ℝ (Fin p),
      Tendsto (fun t ↦ bregmanDivergence ψ θ (a_hat t)) atTop
        (𝓝 (bregmanDivergence ψ θ a_inf)) := fun θ ↦ by
    have heq : (fun t ↦ bregmanDivergence ψ θ (a_hat t)) =
        fun t ↦ ψ θ - ψ (a_hat t) - ⟪gradient ψ (a_hat t), θ - a_hat t⟫ := by
      ext t
      rw [(hψ_diff t).hasGradientAt.hasFDerivAt.bregmanDivergence_eq θ,
        InnerProductSpace.toDual_apply_apply]
    rw [heq, hψ_diff_inf.hasGradientAt.hasFDerivAt.bregmanDivergence_eq θ,
      InnerProductSpace.toDual_apply_apply]
    exact (tendsto_const_nhds.sub (hψ_diff_inf.continuousAt.tendsto.comp hlim)).sub
      ((hgrad_cont_inf.tendsto.comp hlim).inner (tendsto_const_nhds.sub hlim))
  have hdiff : ∀ θ ∈ interpolatingSet (fun z θ t ↦ ⟪Y z t, θ⟫) x a,
      bregmanDivergence ψ θ (a_hat 0) - bregmanDivergence ψ θ a_inf =
        bregmanDivergence ψ a_inf (a_hat 0) := fun θ hθ ↦ by
    have hL : Tendsto (fun t ↦ bregmanDivergence ψ θ (a_hat 0) - bregmanDivergence ψ θ (a_hat t))
        atTop (𝓝 (bregmanDivergence ψ θ (a_hat 0) - bregmanDivergence ψ θ a_inf)) :=
      tendsto_const_nhds.sub (hD_lim θ)
    have hR : Tendsto
        (fun t ↦ bregmanDivergence ψ a_inf (a_hat 0) - bregmanDivergence ψ a_inf (a_hat t))
        atTop (𝓝 (bregmanDivergence ψ a_inf (a_hat 0) - bregmanDivergence ψ a_inf a_inf)) :=
      tendsto_const_nhds.sub (hD_lim a_inf)
    have hev : (fun t ↦ bregmanDivergence ψ θ (a_hat 0) - bregmanDivergence ψ θ (a_hat t)) =ᶠ[atTop]
        fun t ↦ bregmanDivergence ψ a_inf (a_hat 0) - bregmanDivergence ψ a_inf (a_hat t) :=
      Eventually.mono (eventually_ge_atTop (0 : ℝ)) (hcons θ hθ)
    have heq := tendsto_nhds_unique (hL.congr' hev) hR
    simpa [bregmanDivergence_self] using heq
  rw [isMinOn_iff]
  refine ⟨fun θ hθ ↦ ?_, fun θ hθ hne ↦ ?_⟩
  · by_cases heq : θ = a_inf
    · subst heq; exact le_rfl
    · linarith [hdiff θ hθ, bregmanDivergence_pos_of_strictConvexOn hψ_sc hψ_diff_inf heq]
  · linarith [hdiff θ hθ, bregmanDivergence_pos_of_strictConvexOn hψ_sc hψ_diff_inf hne]

/-- **Potential-minimization specialization for linear implicit regularization** (Proposition 3.1,
label: `prop:implicit_reg`): if in addition `a_hat 0` is a global minimizer of `ψ`, then `a_inf` is
the unique minimizer of `ψ` over the interpolating set `interpolatingSet`. -/
theorem implicit_reg_linear_min_potential
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ}
    {Y : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin p)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {s : ℝ → ℝ}
    {a_hat a_hat' : ℝ → EuclideanSpace ℝ (Fin p)}
    {a a_inf : EuclideanSpace ℝ (Fin p)}
    (hψ_sc : StrictConvexOn ℝ Set.univ ψ)
    (hψ_diff : ∀ τ, DifferentiableAt ℝ ψ (a_hat τ))
    (hψ_diff_inf : DifferentiableAt ℝ ψ a_inf)
    (hgrad_cont_inf : ContinuousAt (gradient ψ) a_inf)
    (ha_deriv : ∀ τ ≥ (0 : ℝ), HasDerivAt a_hat (a_hat' τ) τ)
    (hlaw : ∀ τ ≥ (0 : ℝ),
      HasDerivAt (fun r ↦ gradient ψ (a_hat r)) (-(s τ) • Y (x τ) τ) τ)
    (hY_cont : ContinuousOn (fun τ ↦ -(s τ) • Y (x τ) τ) (Ici (0 : ℝ)))
    (hlim : Tendsto a_hat atTop (𝓝 a_inf))
    (hinf_mem : a_inf ∈ interpolatingSet (fun z θ t ↦ ⟪Y z t, θ⟫) x a)
    (hinit_min : IsMinOn ψ Set.univ (a_hat 0)) :
    IsMinOn ψ (interpolatingSet (fun z θ t ↦ ⟪Y z t, θ⟫) x a) a_inf ∧
      ∀ θ ∈ interpolatingSet (fun z θ t ↦ ⟪Y z t, θ⟫) x a, θ ≠ a_inf →
        ψ a_inf < ψ θ := by
  have ⟨hmin, hstrict⟩ := implicit_reg_linear hψ_sc hψ_diff hψ_diff_inf
    hgrad_cont_inf ha_deriv hlaw hY_cont hlim hinf_mem
  have hD0 : ∀ θ, bregmanDivergence ψ θ (a_hat 0) = ψ θ - ψ (a_hat 0) :=
    bregmanDivergence_eq_sub_of_isMinOn_univ (hψ_diff 0) hinit_min
  rw [isMinOn_iff] at hmin ⊢
  refine ⟨fun θ hθ ↦ ?_, fun θ hθ hne ↦ ?_⟩
  · have h := hmin θ hθ; rw [hD0, hD0] at h; linarith
  · have h := hstrict θ hθ hne; rw [hD0, hD0] at h; linarith

/-- **Single-layer sufficient condition for trajectory invertibility** (Assumption 3.1,
label: `assmp:invert`): for `f(x, θ, t) = λ(x, t) * f_m(x, ⟪φ(x, t), θ⟫, t)` and
`α(x, t) = λ(x, t) • φ(x, t)`, if `λ(x(t), t) ≠ 0` and `u ↦ f_m(x(t), u, t)` is injective for
every `t`, then `IsInvertibleOnTrajectory` holds along `x`. -/
theorem isInvertibleOnTrajectory_of_singleLayer
    {lam : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin p)}
    {f_m : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (a : EuclideanSpace ℝ (Fin p))
    (hlam : ∀ t, lam (x t) t ≠ 0)
    (hinj : ∀ t, Function.Injective (fun u ↦ f_m (x t) u t)) :
    IsInvertibleOnTrajectory
      (fun z θ t ↦ lam z t * f_m z ⟪φ z t, θ⟫ t)
      (fun z t ↦ lam z t • φ z t) x a := by
  rw [isInvertibleOnTrajectory_iff]
  intro θ t heq
  have hfm : f_m (x t) ⟪φ (x t) t, θ⟫ t = f_m (x t) ⟪φ (x t) t, a⟫ t :=
    mul_left_cancel₀ (hlam t) heq
  have hproj : ⟪φ (x t) t, θ⟫ = ⟪φ (x t) t, a⟫ := hinj t hfm
  rw [inner_smul_left, inner_smul_left, hproj]

/-- **Implicit regularization for nonlinearly parameterized natural gradient / mirror-descent
adaptation (Proposition 3.2, label: `prop:tyukin_reg`)**: under
`IsInvertibleOnTrajectory f α x a`, consider the adaptation law
$\frac{d}{dt}\nabla\psi(\hat{a}(t)) = -\tilde{f}(x(t), \hat{a}(t), a, t)\,\alpha(x(t), t)$
with strictly convex potential $\psi$. Assume $\hat{a}(t) \to \hat{a}_\infty \in \mathcal{A}$.
Then $\hat{a}_\infty$ is the **unique** minimizer of $D_\psi(\theta, \hat{a}(0))$ over
$\theta \in \mathcal{A}$. -/
theorem implicit_reg_nonlinear
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {α : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin p)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {a_hat a_hat' : ℝ → EuclideanSpace ℝ (Fin p)}
    {a a_inf : EuclideanSpace ℝ (Fin p)}
    (hψ_sc : StrictConvexOn ℝ Set.univ ψ)
    (hψ_diff : ∀ τ, DifferentiableAt ℝ ψ (a_hat τ))
    (hψ_diff_inf : DifferentiableAt ℝ ψ a_inf)
    (hgrad_cont_inf : ContinuousAt (gradient ψ) a_inf)
    (hinv : IsInvertibleOnTrajectory f α x a)
    (ha_deriv : ∀ τ ≥ (0 : ℝ), HasDerivAt a_hat (a_hat' τ) τ)
    (hlaw : ∀ τ ≥ (0 : ℝ),
      HasDerivAt (fun r ↦ gradient ψ (a_hat r))
        (-(f (x τ) (a_hat τ) τ - f (x τ) a τ) • α (x τ) τ) τ)
    (hu_cont : ContinuousOn
      (fun τ ↦ -(f (x τ) (a_hat τ) τ - f (x τ) a τ) • α (x τ) τ) (Ici (0 : ℝ)))
    (hlim : Tendsto a_hat atTop (𝓝 a_inf))
    (hinf_mem : a_inf ∈ interpolatingSet f x a) :
    IsMinOn (fun θ ↦ bregmanDivergence ψ θ (a_hat 0)) (interpolatingSet f x a) a_inf ∧
      ∀ θ ∈ interpolatingSet f x a, θ ≠ a_inf →
        bregmanDivergence ψ a_inf (a_hat 0) < bregmanDivergence ψ θ (a_hat 0) := by
  have hinv' := isInvertibleOnTrajectory_iff.mp hinv
  have ha_cont : ContinuousOn a_hat (Ici (0 : ℝ)) := fun τ hτ ↦
    (ha_deriv τ hτ).continuousAt.continuousWithinAt
  have hcons : ∀ θ ∈ interpolatingSet f x a, ∀ t ≥ (0 : ℝ),
      bregmanDivergence ψ θ (a_hat 0) - bregmanDivergence ψ θ (a_hat t) =
        bregmanDivergence ψ a_inf (a_hat 0) - bregmanDivergence ψ a_inf (a_hat t) := by
    intro θ hθ t ht
    have hsub : Icc (0 : ℝ) t ⊆ Ici (0 : ℝ) := fun τ hτ ↦ hτ.1
    have h1 := bregman_conservation_along_mirror_law ht hψ_diff
      (fun τ hτ ↦ ha_deriv τ hτ.1) (fun τ hτ ↦ hlaw τ hτ.1)
      ((ha_cont.mono hsub).inner (hu_cont.mono hsub)) (hu_cont.mono hsub) θ
    have h2 := bregman_conservation_along_mirror_law ht hψ_diff
      (fun τ hτ ↦ ha_deriv τ hτ.1) (fun τ hτ ↦ hlaw τ hτ.1)
      ((ha_cont.mono hsub).inner (hu_cont.mono hsub)) (hu_cont.mono hsub) a_inf
    have hint_eq :
        ∫ τ in (0 : ℝ)..t, ⟪θ - a_hat τ, -(f (x τ) (a_hat τ) τ - f (x τ) a τ) • α (x τ) τ⟫ =
        ∫ τ in (0 : ℝ)..t,
          ⟪a_inf - a_hat τ, -(f (x τ) (a_hat τ) τ - f (x τ) a τ) • α (x τ) τ⟫ := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le ht] at hτ
      simp only [inner_sub_left, inner_smul_right]
      rw [real_inner_comm (α (x τ) τ) θ, real_inner_comm (α (x τ) τ) a_inf,
        hinv' θ τ (hθ τ hτ.1), hinv' a_inf τ (hinf_mem τ hτ.1)]
    linarith
  have hD_lim : ∀ θ : EuclideanSpace ℝ (Fin p),
      Tendsto (fun t ↦ bregmanDivergence ψ θ (a_hat t)) atTop
        (𝓝 (bregmanDivergence ψ θ a_inf)) := fun θ ↦ by
    have heq : (fun t ↦ bregmanDivergence ψ θ (a_hat t)) =
        fun t ↦ ψ θ - ψ (a_hat t) - ⟪gradient ψ (a_hat t), θ - a_hat t⟫ := by
      ext t
      rw [(hψ_diff t).hasGradientAt.hasFDerivAt.bregmanDivergence_eq θ,
        InnerProductSpace.toDual_apply_apply]
    rw [heq, hψ_diff_inf.hasGradientAt.hasFDerivAt.bregmanDivergence_eq θ,
      InnerProductSpace.toDual_apply_apply]
    exact (tendsto_const_nhds.sub (hψ_diff_inf.continuousAt.tendsto.comp hlim)).sub
      ((hgrad_cont_inf.tendsto.comp hlim).inner (tendsto_const_nhds.sub hlim))
  have hdiff : ∀ θ ∈ interpolatingSet f x a,
      bregmanDivergence ψ θ (a_hat 0) - bregmanDivergence ψ θ a_inf =
        bregmanDivergence ψ a_inf (a_hat 0) := fun θ hθ ↦ by
    have hL : Tendsto (fun t ↦ bregmanDivergence ψ θ (a_hat 0) - bregmanDivergence ψ θ (a_hat t))
        atTop (𝓝 (bregmanDivergence ψ θ (a_hat 0) - bregmanDivergence ψ θ a_inf)) :=
      tendsto_const_nhds.sub (hD_lim θ)
    have hR : Tendsto
        (fun t ↦ bregmanDivergence ψ a_inf (a_hat 0) - bregmanDivergence ψ a_inf (a_hat t))
        atTop (𝓝 (bregmanDivergence ψ a_inf (a_hat 0) - bregmanDivergence ψ a_inf a_inf)) :=
      tendsto_const_nhds.sub (hD_lim a_inf)
    have hev : (fun t ↦ bregmanDivergence ψ θ (a_hat 0) - bregmanDivergence ψ θ (a_hat t)) =ᶠ[atTop]
        fun t ↦ bregmanDivergence ψ a_inf (a_hat 0) - bregmanDivergence ψ a_inf (a_hat t) :=
      Eventually.mono (eventually_ge_atTop (0 : ℝ)) (hcons θ hθ)
    simpa [bregmanDivergence_self] using tendsto_nhds_unique (hL.congr' hev) hR
  rw [isMinOn_iff]
  refine ⟨fun θ hθ ↦ ?_, fun θ hθ hne ↦ ?_⟩
  · by_cases heq : θ = a_inf
    · subst heq; exact le_rfl
    · linarith [hdiff θ hθ, bregmanDivergence_pos_of_strictConvexOn hψ_sc hψ_diff_inf heq]
  · linarith [hdiff θ hθ, bregmanDivergence_pos_of_strictConvexOn hψ_sc hψ_diff_inf hne]

/-- **Potential-minimization specialization for nonlinear implicit regularization (Proposition 3.2,
label: `prop:tyukin_reg`)**: if `a_hat 0` globally minimizes `ψ`, then `a_inf` is the unique
minimizer of `ψ` over `interpolatingSet f x a`. -/
theorem implicit_reg_nonlinear_min_potential
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {α : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin p)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {a_hat a_hat' : ℝ → EuclideanSpace ℝ (Fin p)}
    {a a_inf : EuclideanSpace ℝ (Fin p)}
    (hψ_sc : StrictConvexOn ℝ Set.univ ψ)
    (hψ_diff : ∀ τ, DifferentiableAt ℝ ψ (a_hat τ))
    (hψ_diff_inf : DifferentiableAt ℝ ψ a_inf)
    (hgrad_cont_inf : ContinuousAt (gradient ψ) a_inf)
    (hinv : IsInvertibleOnTrajectory f α x a)
    (ha_deriv : ∀ τ ≥ (0 : ℝ), HasDerivAt a_hat (a_hat' τ) τ)
    (hlaw : ∀ τ ≥ (0 : ℝ),
      HasDerivAt (fun r ↦ gradient ψ (a_hat r))
        (-(f (x τ) (a_hat τ) τ - f (x τ) a τ) • α (x τ) τ) τ)
    (hu_cont : ContinuousOn
      (fun τ ↦ -(f (x τ) (a_hat τ) τ - f (x τ) a τ) • α (x τ) τ) (Ici (0 : ℝ)))
    (hlim : Tendsto a_hat atTop (𝓝 a_inf))
    (hinf_mem : a_inf ∈ interpolatingSet f x a)
    (hinit_min : IsMinOn ψ Set.univ (a_hat 0)) :
    IsMinOn ψ (interpolatingSet f x a) a_inf ∧
      ∀ θ ∈ interpolatingSet f x a, θ ≠ a_inf → ψ a_inf < ψ θ := by
  have ⟨hmin, hstrict⟩ := implicit_reg_nonlinear hψ_sc hψ_diff hψ_diff_inf
    hgrad_cont_inf hinv ha_deriv hlaw hu_cont hlim hinf_mem
  have hD0 := bregmanDivergence_eq_sub_of_isMinOn_univ (hψ_diff 0) hinit_min
  rw [isMinOn_iff] at hmin ⊢
  refine ⟨fun θ hθ ↦ ?_, fun θ hθ hne ↦ ?_⟩
  · have h := hmin θ hθ; rw [hD0, hD0] at h; linarith
  · have h := hstrict θ hθ hne; rw [hD0, hD0] at h; linarith

private lemma inner_grad_sub_ge_bregman {ψ : EuclideanSpace ℝ (Fin p) → ℝ}
    (hψ_sc : StrictConvexOn ℝ Set.univ ψ) (hψ_diff : Differentiable ℝ ψ)
    (a_inf v z : EuclideanSpace ℝ (Fin p)) :
    ⟪gradient ψ v - gradient ψ a_inf, z - a_inf⟫ - bregmanDivergence ψ z a_inf ≤
      ⟪gradient ψ v - gradient ψ a_inf, v - a_inf⟫ := by
  have hconv : StrongConvexOn Set.univ (0 : ℝ) ψ := by
    simpa [strongConvexOn_zero] using hψ_sc.convexOn
  have h1 : 0 ≤ bregmanDivergence ψ z v := by
    simpa using bregmanDivergence_ge_strongConvex hconv (hψ_diff v) z
  have h2 : 0 ≤ bregmanDivergence ψ v a_inf := by
    simpa using bregmanDivergence_ge_strongConvex hconv (hψ_diff a_inf) v
  rw [(hψ_diff v).hasGradientAt.hasFDerivAt.bregmanDivergence_eq z,
    InnerProductSpace.toDual_apply_apply] at h1
  rw [(hψ_diff a_inf).hasGradientAt.hasFDerivAt.bregmanDivergence_eq v,
    InnerProductSpace.toDual_apply_apply] at h2
  rw [(hψ_diff a_inf).hasGradientAt.hasFDerivAt.bregmanDivergence_eq z,
    InnerProductSpace.toDual_apply_apply]
  have hzv : z - v = (z - a_inf) - (v - a_inf) := by abel
  rw [hzv, inner_sub_right] at h1
  simp only [inner_sub_left]
  linarith

private lemma ray_inner_grad_sub_ge {ψ : EuclideanSpace ℝ (Fin p) → ℝ}
    (hp : 0 < p) (hψ_sc : StrictConvexOn ℝ Set.univ ψ)
    (hψ_diff : Differentiable ℝ ψ) (hgrad_cont : Continuous (gradient ψ))
    (a_inf : EuclideanSpace ℝ (Fin p)) {r : ℝ} (hr : 0 < r) :
    ∃ c > (0 : ℝ), ∀ v : EuclideanSpace ℝ (Fin p), r ≤ ‖v - a_inf‖ →
      c * ‖v - a_inf‖ ≤ ⟪gradient ψ v - gradient ψ a_inf, v - a_inf⟫ ∧
        c ≤ ‖gradient ψ v - gradient ψ a_inf‖ := by
  have hS_comp : IsCompact (Metric.sphere a_inf r) := isCompact_sphere a_inf r
  have hS_ne : (Metric.sphere a_inf r).Nonempty := by
    let e0 : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single ⟨0, hp⟩ 1
    refine ⟨a_inf + r • e0, ?_⟩
    simp [norm_smul, abs_of_pos hr, e0, PiLp.norm_single]
  let F : EuclideanSpace ℝ (Fin p) → ℝ :=
    fun w ↦ ⟪gradient ψ w - gradient ψ a_inf, w - a_inf⟫
  have hF_cont : Continuous F :=
    (hgrad_cont.sub continuous_const).inner (continuous_id.sub continuous_const)
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := hS_comp.exists_isMinOn hS_ne hF_cont.continuousOn
  have hw₀_ne : w₀ ≠ a_inf := by
    intro heq
    rw [heq, Metric.mem_sphere, dist_self] at hw₀_mem
    linarith
  have hFw_eq : ∀ u w : EuclideanSpace ℝ (Fin p),
      ⟪gradient ψ u - gradient ψ w, u - w⟫ =
        bregmanDivergence ψ w u + bregmanDivergence ψ u w := fun u w ↦ by
    rw [(hψ_diff u).hasGradientAt.hasFDerivAt.bregmanDivergence_eq w,
      (hψ_diff w).hasGradientAt.hasFDerivAt.bregmanDivergence_eq u,
      InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply]
    have hwu : w - u = -(u - w) := by abel
    rw [hwu, inner_neg_right, inner_sub_left]
    ring
  have hFw₀_pos : 0 < F w₀ := by
    dsimp [F]
    rw [hFw_eq]
    exact add_pos (bregmanDivergence_pos_of_strictConvexOn hψ_sc (hψ_diff w₀) hw₀_ne.symm)
      (bregmanDivergence_pos_of_strictConvexOn hψ_sc (hψ_diff a_inf) hw₀_ne)
  refine ⟨F w₀ / r, div_pos hFw₀_pos hr, fun v hv ↦ ?_⟩
  have hvn_pos : 0 < ‖v - a_inf‖ := hr.trans_le hv
  set lam : ℝ := r / ‖v - a_inf‖
  have hlam_pos : 0 < lam := div_pos hr hvn_pos
  have hlam_le : lam ≤ 1 := (div_le_one hvn_pos).mpr hv
  let w : EuclideanSpace ℝ (Fin p) := a_inf + lam • (v - a_inf)
  have hw_sub : w - a_inf = lam • (v - a_inf) := add_sub_cancel_left _ _
  have hw_mem : w ∈ Metric.sphere a_inf r := by
    rw [Metric.mem_sphere, dist_eq_norm, hw_sub, norm_smul, Real.norm_of_nonneg hlam_pos.le]
    exact div_mul_cancel₀ r hvn_pos.ne'
  have hmin_w : F w₀ ≤ F w := hw₀_min hw_mem
  have hFw_val : F w = lam * ⟪gradient ψ w - gradient ψ a_inf, v - a_inf⟫ := by
    dsimp [F]
    rw [hw_sub, inner_smul_right]
  have hmono_vw : 0 ≤ ⟪gradient ψ v - gradient ψ w, v - a_inf⟫ := by
    by_cases h1 : lam = 1
    · have hvw : w = v := by simp [w, h1]
      simp [hvw]
    · have h1_pos : 0 < 1 - lam := sub_pos.mpr (lt_of_le_of_ne hlam_le h1)
      have hv_sub_w : v - w = (1 - lam) • (v - a_inf) := by
        dsimp [w]; module
      have hconv : StrongConvexOn Set.univ (0 : ℝ) ψ := by
        simpa [strongConvexOn_zero] using hψ_sc.convexOn
      have hnn : 0 ≤ ⟪gradient ψ v - gradient ψ w, v - w⟫ := by
        rw [hFw_eq]
        exact add_nonneg
          (by simpa using bregmanDivergence_ge_strongConvex hconv (hψ_diff v) w)
          (by simpa using bregmanDivergence_ge_strongConvex hconv (hψ_diff w) v)
      rw [hv_sub_w, inner_smul_right] at hnn
      exact nonneg_of_mul_nonneg_right hnn h1_pos
  have hstep : F w₀ ≤ lam * ⟪gradient ψ v - gradient ψ a_inf, v - a_inf⟫ := by
    have hsplit : ⟪gradient ψ v - gradient ψ a_inf, v - a_inf⟫ =
        ⟪gradient ψ v - gradient ψ w, v - a_inf⟫ +
          ⟪gradient ψ w - gradient ψ a_inf, v - a_inf⟫ := by
      rw [← inner_add_left]; congr 1; abel
    rw [hsplit, mul_add]
    linarith [mul_nonneg hlam_pos.le hmono_vw]
  have hc_inner : (F w₀ / r) * ‖v - a_inf‖ ≤ ⟪gradient ψ v - gradient ψ a_inf, v - a_inf⟫ := by
    have hmul := mul_le_mul_of_nonneg_left hstep (div_pos hvn_pos hr).le
    have hsimp1 : (‖v - a_inf‖ / r) * F w₀ = (F w₀ / r) * ‖v - a_inf‖ := by ring
    have hsimp2 : (‖v - a_inf‖ / r) * (lam * ⟪gradient ψ v - gradient ψ a_inf, v - a_inf⟫) =
        ⟪gradient ψ v - gradient ψ a_inf, v - a_inf⟫ := by
      dsimp [lam]; field_simp [hr.ne', hvn_pos.ne']
    linarith
  have hc_norm : F w₀ / r ≤ ‖gradient ψ v - gradient ψ a_inf‖ := by
    have hcs := hc_inner.trans (real_inner_le_norm _ _)
    exact le_of_mul_le_mul_right hcs hvn_pos
  exact ⟨hc_inner, hc_norm⟩

private lemma mirror_coupling_unit_ray_lower_bound
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ}
    {v_hat u : ℝ → EuclideanSpace ℝ (Fin p)}
    {a_inf : EuclideanSpace ℝ (Fin p)}
    {ε_q r₁ c₁ M_B t₀ : ℝ}
    (hε_q_pos : 0 < ε_q) (hr₁_pos : 0 < r₁) (hc₁_pos : 0 < c₁) (hM_B_nonneg : 0 ≤ M_B)
    (hψ_sc : StrictConvexOn ℝ Set.univ ψ)
    (hψ_diff : Differentiable ℝ ψ)
    (hr₁_spec : ∀ v : EuclideanSpace ℝ (Fin p), dist v a_inf < r₁ →
      dist (gradient ψ v) (gradient ψ a_inf) < ε_q / 2)
    (hc₁_spec : ∀ v : EuclideanSpace ℝ (Fin p), r₁ ≤ ‖v - a_inf‖ →
      c₁ * ‖v - a_inf‖ ≤ ⟪gradient ψ v - gradient ψ a_inf, v - a_inf⟫ ∧
        c₁ ≤ ‖gradient ψ v - gradient ψ a_inf‖)
    (hM_B_bound : ∀ z ∈ Metric.closedBall a_inf 1, bregmanDivergence ψ z a_inf ≤ M_B)
    (hlaw_Icc : ∀ σ ∈ Icc (t₀ - 1) t₀, HasDerivAt (fun r ↦ gradient ψ (v_hat r)) (u σ) σ)
    (hu_small : ∀ σ ∈ Icc (t₀ - 1) t₀, ‖u σ‖ ≤ min (ε_q / 2) (c₁ / 2))
    (hq₀_ge : ε_q ≤ ‖gradient ψ (v_hat t₀) - gradient ψ a_inf‖) :
    ∀ τ ∈ Icc (t₀ - 1) t₀,
      min ((c₁ * r₁) / (2 * (4 * M_B + 1))) (1 / 8) ≤
        ⟪‖gradient ψ (v_hat t₀) - gradient ψ a_inf‖⁻¹ •
          (gradient ψ (v_hat t₀) - gradient ψ a_inf), v_hat τ - a_inf⟫ := by
  set q : ℝ → EuclideanSpace ℝ (Fin p) := fun τ ↦ gradient ψ (v_hat τ) - gradient ψ a_inf
  set q₀ : EuclideanSpace ℝ (Fin p) := q t₀
  have hq₀_pos : 0 < ‖q₀‖ := hε_q_pos.trans_le hq₀_ge
  set δ_q : ℝ := min (ε_q / 2) (c₁ / 2)
  have hδ_q_pos : 0 < δ_q := lt_min (by positivity) (by positivity)
  intro τ hτ
  have hq_lip : LipschitzOnWith ⟨δ_q, hδ_q_pos.le⟩ q (Icc τ t₀) :=
    Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc τ t₀)
      (fun σ hσ ↦ ((hlaw_Icc σ ⟨hτ.1.trans hσ.1, hσ.2⟩).sub_const
        (gradient ψ a_inf)).hasDerivWithinAt)
      (fun σ hσ ↦ by exact_mod_cast hu_small σ ⟨hτ.1.trans hσ.1, hσ.2⟩)
  have hq_diff_le : ‖q₀ - q τ‖ ≤ δ_q := by
    have hdist := hq_lip.dist_le_mul t₀ ⟨hτ.2, le_rfl⟩ τ ⟨le_rfl, hτ.2⟩
    rw [dist_eq_norm, dist_eq_norm, Real.norm_of_nonneg (sub_nonneg.mpr hτ.2)] at hdist
    have hlen : t₀ - τ ≤ 1 := by linarith [hτ.1]
    exact (NNReal.coe_mk δ_q hδ_q_pos.le ▸ hdist).trans (mul_le_of_le_one_right hδ_q_pos.le hlen)
  have hqτ_ge_half : ‖q₀‖ - ε_q / 2 ≤ ‖q τ‖ := by
    have htri : ‖q₀‖ ≤ ‖q τ‖ + ‖q₀ - q τ‖ := by simpa using norm_add_le (q τ) (q₀ - q τ)
    linarith [min_le_left (ε_q / 2) (c₁ / 2)]
  have hqτ_ge_eps : ε_q / 2 ≤ ‖q τ‖ := by linarith
  have hvτ_ge_r₁ : r₁ ≤ ‖v_hat τ - a_inf‖ := by
    by_contra! hlt
    have hlt_q := hr₁_spec (v_hat τ) (by rwa [dist_eq_norm])
    rw [dist_eq_norm] at hlt_q
    linarith
  have hc₁_inner : c₁ * ‖v_hat τ - a_inf‖ ≤ ⟪q τ, v_hat τ - a_inf⟫ :=
    (hc₁_spec (v_hat τ) hvτ_ge_r₁).1
  have herr_inner : -(c₁ / 2) * ‖v_hat τ - a_inf‖ ≤ ⟪q₀ - q τ, v_hat τ - a_inf⟫ := by
    have hcs : |⟪q₀ - q τ, v_hat τ - a_inf⟫| ≤ (c₁ / 2) * ‖v_hat τ - a_inf‖ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hq_diff_le.trans (min_le_right _ _)) (norm_nonneg _))
    linarith [(abs_le.mp hcs).1]
  have hsplit_q₀ : ⟪q₀, v_hat τ - a_inf⟫ =
      ⟪q τ, v_hat τ - a_inf⟫ + ⟪q₀ - q τ, v_hat τ - a_inf⟫ := by
    rw [← inner_add_left, add_sub_cancel]
  rw [inner_smul_left, RCLike.conj_to_real]
  by_cases hmod : ‖q₀‖ ≤ 4 * M_B + 1
  · have hq₀_in : c₁ * r₁ / 2 ≤ ⟪q₀, v_hat τ - a_inf⟫ := by
      have h1 : c₁ * r₁ ≤ c₁ * ‖v_hat τ - a_inf‖ :=
        mul_le_mul_of_nonneg_left hvτ_ge_r₁ hc₁_pos.le
      linarith
    have hdiv : (c₁ * r₁) / (2 * (4 * M_B + 1)) ≤ ‖q₀‖⁻¹ * ⟪q₀, v_hat τ - a_inf⟫ := by
      rw [← div_eq_inv_mul]
      have h4pos : (0 : ℝ) < 4 * M_B + 1 := by positivity
      calc (c₁ * r₁) / (2 * (4 * M_B + 1))
          = (c₁ * r₁ / 2) / (4 * M_B + 1) := by field_simp [h4pos.ne']
        _ ≤ (c₁ * r₁ / 2) / ‖q₀‖ := div_le_div_of_nonneg_left (by positivity) hq₀_pos hmod
        _ ≤ ⟪q₀, v_hat τ - a_inf⟫ / ‖q₀‖ := div_le_div_of_nonneg_right hq₀_in hq₀_pos.le
    exact (min_le_left _ _).trans hdiv
  · push Not at hmod
    have hqτ_pos : 0 < ‖q τ‖ := (by positivity : (0 : ℝ) < ε_q / 2).trans_le hqτ_ge_eps
    let z : EuclideanSpace ℝ (Fin p) := a_inf + ‖q τ‖⁻¹ • q τ
    have hz_mem : z ∈ Metric.closedBall a_inf 1 := by
      simp [z, Metric.mem_closedBall, dist_eq_norm, norm_smul, inv_mul_cancel₀ hqτ_pos.ne']
    have hz_breg : bregmanDivergence ψ z a_inf ≤ M_B := hM_B_bound z hz_mem
    have hz_in : ⟪q τ, z - a_inf⟫ = ‖q τ‖ := by
      have hz_sub : z - a_inf = ‖q τ‖⁻¹ • q τ := add_sub_cancel_left _ _
      rw [hz_sub, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hqτ_pos.ne']
    have hfy : ‖q τ‖ - M_B ≤ ⟪q τ, v_hat τ - a_inf⟫ := by
      have h0 := inner_grad_sub_ge_bregman hψ_sc hψ_diff a_inf (v_hat τ) z
      change ⟪q τ, z - a_inf⟫ - bregmanDivergence ψ z a_inf ≤ ⟪q τ, v_hat τ - a_inf⟫ at h0
      linarith
    have hq₀_in : ‖q₀‖ / 8 ≤ ⟪q₀, v_hat τ - a_inf⟫ := by linarith
    have hdiv : (1 / 8 : ℝ) ≤ ‖q₀‖⁻¹ * ⟪q₀, v_hat τ - a_inf⟫ := by
      rw [← div_eq_inv_mul, le_div_iff₀ hq₀_pos]
      linarith
    exact (min_le_right _ _).trans hdiv

/-- **Asymptotic coupling for higher-order mirror-descent trajectories**:
if $\dot{\hat{a}} = \beta \mathcal{N}(t) (\hat{v} - \hat{a})$ ($\beta > 0$, $\mathcal{N}(t) \ge 1$)
and $\frac{d}{dt} \nabla \psi(\hat{v}(t)) = u(t)$ for a strictly convex differentiable potential
$\psi$ with continuous gradient, then $\hat{a}(t) \to \hat{a}_\infty$ and $u(t) \to 0$ together
imply $\hat{v}(t) \to \hat{a}_\infty$. -/
theorem tendsto_of_mirror_deriv_coupling
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ}
    {N : ℝ → ℝ}
    {a_hat a_hat' v_hat u : ℝ → EuclideanSpace ℝ (Fin p)}
    {a_inf : EuclideanSpace ℝ (Fin p)} {β : ℝ}
    (hβ : 0 < β) (hN : ∀ τ ≥ (0 : ℝ), 1 ≤ N τ)
    (hψ_sc : StrictConvexOn ℝ Set.univ ψ)
    (hψ_diff : Differentiable ℝ ψ)
    (hgrad_cont : Continuous (gradient ψ))
    (ha_deriv : ∀ τ ≥ (0 : ℝ), HasDerivAt a_hat (a_hat' τ) τ)
    (ha_eq : ∀ τ ≥ (0 : ℝ), a_hat' τ = (β * N τ) • (v_hat τ - a_hat τ))
    (hlaw : ∀ τ ≥ (0 : ℝ), HasDerivAt (fun r ↦ gradient ψ (v_hat r)) (u τ) τ)
    (hlim_a : Tendsto a_hat atTop (𝓝 a_inf))
    (hlim_u : Tendsto u atTop (𝓝 0)) :
    Tendsto v_hat atTop (𝓝 a_inf) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hsub : v_hat = fun _ ↦ a_inf := by ext t i; exact Fin.elim0 i
    rw [hsub]; exact tendsto_const_nhds
  · rw [Metric.tendsto_atTop]
    intro r hr
    obtain ⟨ε_q, hε_q_pos, hε_q_spec⟩ :=
      ray_inner_grad_sub_ge hp hψ_sc hψ_diff hgrad_cont a_inf hr
    obtain ⟨r₁, hr₁_pos, hr₁_spec⟩ :=
      Metric.continuousAt_iff.mp hgrad_cont.continuousAt (ε_q / 2) (by positivity)
    obtain ⟨c₁, hc₁_pos, hc₁_spec⟩ :=
      ray_inner_grad_sub_ge hp hψ_sc hψ_diff hgrad_cont a_inf hr₁_pos
    have hB_comp : IsCompact (Metric.closedBall a_inf 1) := isCompact_closedBall a_inf 1
    have hB_ne : (Metric.closedBall a_inf 1).Nonempty :=
      ⟨a_inf, Metric.mem_closedBall_self zero_le_one⟩
    have hD_cont : Continuous (fun z ↦ bregmanDivergence ψ z a_inf) := by
      have heq : (fun z ↦ bregmanDivergence ψ z a_inf) =
          fun z ↦ ψ z - ψ a_inf - ⟪gradient ψ a_inf, z - a_inf⟫ := by
        ext z
        rw [(hψ_diff a_inf).hasGradientAt.hasFDerivAt.bregmanDivergence_eq z,
          InnerProductSpace.toDual_apply_apply]
      rw [heq]
      exact (hψ_diff.continuous.sub continuous_const).sub
        (continuous_const.inner (continuous_id.sub continuous_const))
    obtain ⟨z_max, _, hz_max⟩ := hB_comp.exists_isMaxOn hB_ne hD_cont.continuousOn
    set M_B : ℝ := max (bregmanDivergence ψ z_max a_inf) 0
    have hM_B_nonneg : 0 ≤ M_B := le_max_right _ _
    have hM_B_bound : ∀ z ∈ Metric.closedBall a_inf 1, bregmanDivergence ψ z a_inf ≤ M_B :=
      fun z hz ↦ (hz_max hz).trans (le_max_left _ _)
    set δ_q : ℝ := min (ε_q / 2) (c₁ / 2)
    have hδ_q_pos : 0 < δ_q := lt_min (by positivity) (by positivity)
    set κ : ℝ := min ((c₁ * r₁) / (2 * (4 * M_B + 1))) (1 / 8)
    have hκ_pos : 0 < κ := lt_min (by positivity) (by norm_num)
    set δ_a : ℝ := min (κ / 2) (β * κ / 6)
    have hδ_a_pos : 0 < δ_a := lt_min (by positivity) (by positivity)
    obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hlim_u δ_q hδ_q_pos
    obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hlim_a δ_a hδ_a_pos
    set T₀ : ℝ := max (max T₁ T₂) 0
    refine ⟨T₀ + 1, fun t₀ ht₀ ↦ ?_⟩
    rw [dist_eq_norm]
    by_contra! hv_ge
    have hT₀_nonneg : 0 ≤ T₀ := le_max_right _ _
    have ht₀_sub_ge_T₀ : T₀ ≤ t₀ - 1 := by linarith
    have ht₀_sub_nonneg : 0 ≤ t₀ - 1 := hT₀_nonneg.trans ht₀_sub_ge_T₀
    set q₀ : EuclideanSpace ℝ (Fin p) := gradient ψ (v_hat t₀) - gradient ψ a_inf
    have hq₀_ge : ε_q ≤ ‖q₀‖ := (hε_q_spec (v_hat t₀) hv_ge).2
    have hq₀_pos : 0 < ‖q₀‖ := hε_q_pos.trans_le hq₀_ge
    set w₀ : EuclideanSpace ℝ (Fin p) := ‖q₀‖⁻¹ • q₀
    have hw₀_norm : ‖w₀‖ = 1 := by simp [w₀, norm_smul, inv_mul_cancel₀ hq₀_pos.ne']
    have hκ_le : ∀ τ ∈ Icc (t₀ - 1) t₀, κ ≤ ⟪w₀, v_hat τ - a_inf⟫ :=
      mirror_coupling_unit_ray_lower_bound hε_q_pos hr₁_pos hc₁_pos hM_B_nonneg hψ_sc hψ_diff
        (fun v hv ↦ hr₁_spec hv) hc₁_spec hM_B_bound
        (fun σ hσ ↦ hlaw σ (ht₀_sub_nonneg.trans hσ.1))
        (fun σ hσ ↦ by
          have hT₁_le : T₁ ≤ σ :=
            ((le_max_left T₁ T₂).trans (le_max_left _ 0)).trans (ht₀_sub_ge_T₀.trans hσ.1)
          have hu_lt := hT₁ σ hT₁_le
          rw [dist_zero_right] at hu_lt
          exact hu_lt.le)
        hq₀_ge
    set φ : ℝ → ℝ := fun τ ↦ ⟪w₀, a_hat τ - a_inf⟫
    have hφ_deriv : ∀ τ ∈ Icc (t₀ - 1) t₀,
        HasDerivAt φ ((β * N τ) * ⟪w₀, v_hat τ - a_hat τ⟫) τ := fun τ hτ ↦ by
      have hd := (hasDerivAt_const τ w₀).inner ℝ
        ((ha_deriv τ (ht₀_sub_nonneg.trans hτ.1)).sub_const a_inf)
      refine hd.congr_deriv ?_
      rw [inner_zero_left, add_zero, ha_eq τ (ht₀_sub_nonneg.trans hτ.1), inner_smul_right]
    have hφ_cont : ContinuousOn φ (Icc (t₀ - 1) t₀) := fun τ hτ ↦
      (hφ_deriv τ hτ).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope φ
      (fun τ ↦ (β * N τ) * ⟪w₀, v_hat τ - a_hat τ⟫) (by linarith : t₀ - 1 < t₀) hφ_cont
      (fun τ hτ ↦ hφ_deriv τ ⟨hτ.1.le, hτ.2.le⟩)
    have ha_small : ∀ τ ∈ Icc (t₀ - 1) t₀, ‖a_hat τ - a_inf‖ < δ_a := fun τ hτ ↦ by
      have hT₂_le : T₂ ≤ τ :=
        ((le_max_right T₁ T₂).trans (le_max_left _ 0)).trans (ht₀_sub_ge_T₀.trans hτ.1)
      simpa [dist_eq_norm] using hT₂ τ hT₂_le
    have hξ_Icc : ξ ∈ Icc (t₀ - 1) t₀ := ⟨hξ_mem.1.le, hξ_mem.2.le⟩
    have ha_ξ_in : |⟪w₀, a_hat ξ - a_inf⟫| < κ / 2 := by
      calc |⟪w₀, a_hat ξ - a_inf⟫|
          ≤ ‖w₀‖ * ‖a_hat ξ - a_inf‖ := abs_real_inner_le_norm _ _
        _ = ‖a_hat ξ - a_inf‖ := by rw [hw₀_norm, one_mul]
        _ < δ_a := ha_small ξ hξ_Icc
        _ ≤ κ / 2 := min_le_left _ _
    have hva_ξ_ge : κ / 2 ≤ ⟪w₀, v_hat ξ - a_hat ξ⟫ := by
      have hsplit : v_hat ξ - a_hat ξ = (v_hat ξ - a_inf) - (a_hat ξ - a_inf) := by abel
      rw [hsplit, inner_sub_right]
      linarith [hκ_le ξ hξ_Icc, (abs_lt.mp ha_ξ_in).2]
    have hderiv_ge : β * κ / 2 ≤ (β * N ξ) * ⟪w₀, v_hat ξ - a_hat ξ⟫ := by
      have hβN : β ≤ β * N ξ :=
        le_mul_of_one_le_right hβ.le (hN ξ (ht₀_sub_nonneg.trans hξ_Icc.1))
      calc β * κ / 2 = β * (κ / 2) := by ring
        _ ≤ (β * N ξ) * ⟪w₀, v_hat ξ - a_hat ξ⟫ :=
            mul_le_mul hβN hva_ξ_ge (by positivity) (hβ.le.trans hβN)
    have hslope_lt : (φ t₀ - φ (t₀ - 1)) / (t₀ - (t₀ - 1)) < β * κ / 3 := by
      have h1 : t₀ - (t₀ - 1) = 1 := by ring
      rw [h1, div_one]
      have hb1 : |φ t₀| < β * κ / 6 := by
        calc |φ t₀| ≤ ‖w₀‖ * ‖a_hat t₀ - a_inf‖ := abs_real_inner_le_norm _ _
          _ = ‖a_hat t₀ - a_inf‖ := by rw [hw₀_norm, one_mul]
          _ < δ_a := ha_small t₀ ⟨by linarith, le_rfl⟩
          _ ≤ β * κ / 6 := min_le_right _ _
      have hb2 : |φ (t₀ - 1)| < β * κ / 6 := by
        calc |φ (t₀ - 1)| ≤ ‖w₀‖ * ‖a_hat (t₀ - 1) - a_inf‖ := abs_real_inner_le_norm _ _
          _ = ‖a_hat (t₀ - 1) - a_inf‖ := by rw [hw₀_norm, one_mul]
          _ < δ_a := ha_small (t₀ - 1) ⟨le_rfl, by linarith⟩
          _ ≤ β * κ / 6 := min_le_right _ _
      linarith [(abs_lt.mp hb1).2, (abs_lt.mp hb2).1]
    linarith [mul_pos hβ hκ_pos]

/-- **Implicit regularization for higher-order natural adaptation laws (Proposition G.1,
label: `prop:implicit_reg_app`)**:
consider the linearly parameterized closed-loop error dynamics
$s' = -\eta s + \langle Y(x(t), t), \hat{a}(t) - a \rangle$ ($\eta > 0$) with bounded regressor
$\|Y(x(t), t)\| \le M_Y$, coupled to the higher-order natural adaptation law
$\dot{\hat{a}} = \beta \mathcal{N}(t) (\hat{v} - \hat{a})$,
$\frac{d}{dt}\nabla\psi(\hat{v}(t)) = -s(t) Y(x(t), t)$ ($\beta > 0$, $\mathcal{N}(t) \ge 1$)
for a strictly convex differentiable potential $\psi$ with continuous gradient. If
$\hat{a}(t) \to \hat{a}_\infty \in \mathcal{A}$, then $\hat{v}(t) \to \hat{a}_\infty$ and
$\hat{a}_\infty$ is the **unique** minimizer of $D_\psi(\theta, \hat{v}(0))$ over
$\theta \in \mathcal{A}$. -/
theorem implicit_reg_higherOrder
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ}
    {Y : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin p)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {s N : ℝ → ℝ}
    {a_hat a_hat' v_hat v_hat' : ℝ → EuclideanSpace ℝ (Fin p)}
    {a a_inf : EuclideanSpace ℝ (Fin p)} {η β M_Y : ℝ}
    (hη : 0 < η) (hβ : 0 < β) (hN : ∀ τ ≥ (0 : ℝ), 1 ≤ N τ)
    (hψ_sc : StrictConvexOn ℝ Set.univ ψ)
    (hψ_diff : Differentiable ℝ ψ)
    (hgrad_cont : Continuous (gradient ψ))
    (hs_deriv : ∀ τ ≥ (0 : ℝ),
      HasDerivAt s (-η * s τ + ⟪Y (x τ) τ, a_hat τ - a⟫) τ)
    (ha_deriv : ∀ τ ≥ (0 : ℝ), HasDerivAt a_hat (a_hat' τ) τ)
    (ha_eq : ∀ τ ≥ (0 : ℝ), a_hat' τ = (β * N τ) • (v_hat τ - a_hat τ))
    (hv_deriv : ∀ τ ≥ (0 : ℝ), HasDerivAt v_hat (v_hat' τ) τ)
    (hlaw : ∀ τ ≥ (0 : ℝ),
      HasDerivAt (fun r ↦ gradient ψ (v_hat r)) (-(s τ) • Y (x τ) τ) τ)
    (hY_cont : ContinuousOn (fun τ ↦ Y (x τ) τ) (Ici (0 : ℝ)))
    (hY_bd : ∀ τ ≥ (0 : ℝ), ‖Y (x τ) τ‖ ≤ M_Y)
    (hlim_a : Tendsto a_hat atTop (𝓝 a_inf))
    (hinf_mem : a_inf ∈ interpolatingSet (fun z θ t ↦ ⟪Y z t, θ⟫) x a) :
    Tendsto v_hat atTop (𝓝 a_inf) ∧
      IsMinOn (fun θ ↦ bregmanDivergence ψ θ (v_hat 0))
        (interpolatingSet (fun z θ t ↦ ⟪Y z t, θ⟫) x a) a_inf ∧
      ∀ θ ∈ interpolatingSet (fun z θ t ↦ ⟪Y z t, θ⟫) x a, θ ≠ a_inf →
        bregmanDivergence ψ a_inf (v_hat 0) < bregmanDivergence ψ θ (v_hat 0) := by
  have ha_cont : ContinuousOn a_hat (Ici (0 : ℝ)) := fun τ hτ ↦
    (ha_deriv τ hτ).continuousAt.continuousWithinAt
  have hs_cont : ContinuousOn s (Ici (0 : ℝ)) := fun τ hτ ↦
    (hs_deriv τ hτ).continuousAt.continuousWithinAt
  set f_tilde : ℝ → ℝ := fun τ ↦ ⟪Y (x τ) τ, a_hat τ - a⟫
  have hf_eq : ∀ τ ≥ (0 : ℝ), f_tilde τ = ⟪Y (x τ) τ, a_hat τ - a_inf⟫ := fun τ hτ ↦ by
    dsimp [f_tilde]
    have h1 : ⟪Y (x τ) τ, a_inf⟫ = ⟪Y (x τ) τ, a⟫ := hinf_mem τ hτ
    rw [inner_sub_right, inner_sub_right, h1]
  have hf_cont : ContinuousOn f_tilde (Ici (0 : ℝ)) :=
    hY_cont.inner (ha_cont.sub continuousOn_const)
  have hf_lim : Tendsto f_tilde atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun τ ↦ M_Y * ‖a_hat τ - a_inf‖) ?_ ?_
    · refine Eventually.mono (eventually_ge_atTop (0 : ℝ)) fun τ hτ ↦ ?_
      rw [Real.norm_eq_abs, hf_eq τ hτ]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hY_bd τ hτ) (norm_nonneg _))
    · have h0 : Tendsto (fun τ ↦ ‖a_hat τ - a_inf‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp (by simpa using hlim_a.sub_const a_inf)
      simpa using h0.const_mul M_Y
  obtain ⟨T_f, hT_f⟩ := Metric.tendsto_atTop.mp hf_lim 1 zero_lt_one
  set T₀ : ℝ := max T_f 0
  have hK_comp : IsCompact (Icc (0 : ℝ) T₀) := isCompact_Icc
  have hK_ne : (Icc (0 : ℝ) T₀).Nonempty := ⟨0, le_rfl, le_max_right _ _⟩
  obtain ⟨τ_m, _, hτ_m⟩ := hK_comp.exists_isMaxOn hK_ne
    ((continuous_abs.comp_continuousOn hf_cont).mono fun τ hτ ↦ hτ.1)
  set M_f : ℝ := max |f_tilde τ_m| 1
  have hf_bd : ∀ τ ≥ (0 : ℝ), |f_tilde τ| ≤ M_f := fun τ hτ ↦ by
    by_cases hle : τ ≤ T₀
    · exact (hτ_m ⟨hτ, hle⟩).trans (le_max_left _ _)
    · push Not at hle
      have h1 := hT_f τ ((le_max_left T_f 0).trans hle.le)
      rw [Real.dist_eq, sub_zero] at h1
      exact h1.le.trans (le_max_right _ _)
  have hs_lim : Tendsto s atTop (𝓝 0) :=
    firstOrderFilter_tendsto_zero hη (by positivity : (0 : ℝ) ≤ M_f) hs_deriv hf_cont hf_bd hf_lim
  have hu_lim : Tendsto (fun τ ↦ -(s τ) • Y (x τ) τ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' (a := fun τ ↦ ‖s τ‖ * M_Y) ?_ ?_
    · refine Eventually.mono (eventually_ge_atTop (0 : ℝ)) fun τ hτ ↦ ?_
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul, norm_neg]
      exact mul_le_mul_of_nonneg_left (hY_bd τ hτ) (norm_nonneg _)
    · have hs_norm : Tendsto (fun τ ↦ ‖s τ‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp hs_lim
      simpa using hs_norm.mul_const M_Y
  have hlim_v : Tendsto v_hat atTop (𝓝 a_inf) :=
    tendsto_of_mirror_deriv_coupling hβ hN hψ_sc hψ_diff hgrad_cont ha_deriv ha_eq hlaw
      hlim_a hu_lim
  have hsY_cont : ContinuousOn (fun τ ↦ -(s τ) • Y (x τ) τ) (Ici (0 : ℝ)) :=
    (hs_cont.neg).smul hY_cont
  have ⟨hmin, hstrict⟩ := implicit_reg_linear hψ_sc (fun τ ↦ hψ_diff (v_hat τ))
    (hψ_diff a_inf) hgrad_cont.continuousAt hv_deriv hlaw hsY_cont hlim_v hinf_mem
  exact ⟨hlim_v, hmin, hstrict⟩

/-- **Potential-minimization specialization for higher-order implicit regularization
(Proposition G.1, label: `prop:implicit_reg_app`)**:
if in addition `v_hat 0` globally minimizes `ψ`, then `a_inf` is the unique minimizer of `ψ`
over `interpolatingSet`. -/
theorem implicit_reg_higherOrder_min_potential
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ}
    {Y : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin p)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {s N : ℝ → ℝ}
    {a_hat a_hat' v_hat v_hat' : ℝ → EuclideanSpace ℝ (Fin p)}
    {a a_inf : EuclideanSpace ℝ (Fin p)} {η β M_Y : ℝ}
    (hη : 0 < η) (hβ : 0 < β) (hN : ∀ τ ≥ (0 : ℝ), 1 ≤ N τ)
    (hψ_sc : StrictConvexOn ℝ Set.univ ψ)
    (hψ_diff : Differentiable ℝ ψ)
    (hgrad_cont : Continuous (gradient ψ))
    (hs_deriv : ∀ τ ≥ (0 : ℝ),
      HasDerivAt s (-η * s τ + ⟪Y (x τ) τ, a_hat τ - a⟫) τ)
    (ha_deriv : ∀ τ ≥ (0 : ℝ), HasDerivAt a_hat (a_hat' τ) τ)
    (ha_eq : ∀ τ ≥ (0 : ℝ), a_hat' τ = (β * N τ) • (v_hat τ - a_hat τ))
    (hv_deriv : ∀ τ ≥ (0 : ℝ), HasDerivAt v_hat (v_hat' τ) τ)
    (hlaw : ∀ τ ≥ (0 : ℝ),
      HasDerivAt (fun r ↦ gradient ψ (v_hat r)) (-(s τ) • Y (x τ) τ) τ)
    (hY_cont : ContinuousOn (fun τ ↦ Y (x τ) τ) (Ici (0 : ℝ)))
    (hY_bd : ∀ τ ≥ (0 : ℝ), ‖Y (x τ) τ‖ ≤ M_Y)
    (hlim_a : Tendsto a_hat atTop (𝓝 a_inf))
    (hinf_mem : a_inf ∈ interpolatingSet (fun z θ t ↦ ⟪Y z t, θ⟫) x a)
    (hinit_min : IsMinOn ψ Set.univ (v_hat 0)) :
    IsMinOn ψ (interpolatingSet (fun z θ t ↦ ⟪Y z t, θ⟫) x a) a_inf ∧
      ∀ θ ∈ interpolatingSet (fun z θ t ↦ ⟪Y z t, θ⟫) x a, θ ≠ a_inf →
        ψ a_inf < ψ θ := by
  have ⟨_, hmin, hstrict⟩ := implicit_reg_higherOrder hη hβ hN hψ_sc hψ_diff hgrad_cont
    hs_deriv ha_deriv ha_eq hv_deriv hlaw hY_cont hY_bd hlim_a hinf_mem
  have hD0 := bregmanDivergence_eq_sub_of_isMinOn_univ (hψ_diff (v_hat 0)) hinit_min
  rw [isMinOn_iff] at hmin ⊢
  refine ⟨fun θ hθ ↦ ?_, fun θ hθ hne ↦ ?_⟩
  · have h := hmin θ hθ; rw [hD0, hD0] at h; linarith
  · have h := hstrict θ hθ hne; rw [hD0, hD0] at h; linarith

/-- **Implicit regularization for general linearly-parameterized velocity-gradient momentum laws
(Proposition G.1, label: `prop:implicit_reg_app`)**: consider the general velocity-gradient
momentum mirror-descent law
$\dot{\hat{a}} = \beta \mathcal{N}(t)(\hat{v} - \hat{a})$ ($\beta > 0$, $\mathcal{N}(t) \ge 1$)
and $\frac{d}{dt} \nabla \psi(\hat{v}(t)) = -Y(x(t), t)^\top w(t)$ (where
$Y(x, t) \in \mathbb{R}^{m \times p}$ and $w(t) = \frac{\partial Q}{\partial x}(x(t), t) \in
\mathbb{R}^m$) for a strictly convex differentiable potential $\psi$ with continuous gradient. If
$\hat{a}(t) \to \hat{a}_\infty \in \mathcal{A}$ (where
$\mathcal{A} = \{\theta \mid \forall t \ge 0,\; Y(x(t), t)\theta = Y(x(t), t) a\}$) and
$-Y(x(t), t)^\top w(t) \to 0$ as $t \to \infty$, then $\hat{v}(t) \to \hat{a}_\infty$ and
$\hat{a}_\infty$ is the **unique** minimizer of $D_\psi(\theta, \hat{v}(0))$ over
$\theta \in \mathcal{A}$. -/
theorem implicit_reg_velocityGradient_momentum {m : ℕ}
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ}
    {Y : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin m) (Fin p) ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {w : ℝ → EuclideanSpace ℝ (Fin m)}
    {N : ℝ → ℝ}
    {a_hat a_hat' v_hat v_hat' : ℝ → EuclideanSpace ℝ (Fin p)}
    {a a_inf : EuclideanSpace ℝ (Fin p)} {β : ℝ}
    (hβ : 0 < β) (hN : ∀ τ ≥ (0 : ℝ), 1 ≤ N τ)
    (hψ_sc : StrictConvexOn ℝ Set.univ ψ)
    (hψ_diff : Differentiable ℝ ψ)
    (hgrad_cont : Continuous (gradient ψ))
    (ha_deriv : ∀ τ ≥ (0 : ℝ), HasDerivAt a_hat (a_hat' τ) τ)
    (ha_eq : ∀ τ ≥ (0 : ℝ), a_hat' τ = (β * N τ) • (v_hat τ - a_hat τ))
    (hv_deriv : ∀ τ ≥ (0 : ℝ), HasDerivAt v_hat (v_hat' τ) τ)
    (hlaw : ∀ τ ≥ (0 : ℝ), HasDerivAt (fun r ↦ gradient ψ (v_hat r))
      (-(EuclideanSpace.equiv (Fin p) ℝ).symm ((Y (x τ) τ)ᵀ.mulVec (w τ).ofLp)) τ)
    (hu_cont : ContinuousOn
      (fun τ ↦ -(EuclideanSpace.equiv (Fin p) ℝ).symm ((Y (x τ) τ)ᵀ.mulVec (w τ).ofLp))
      (Ici (0 : ℝ)))
    (hu_lim : Tendsto
      (fun τ ↦ -(EuclideanSpace.equiv (Fin p) ℝ).symm ((Y (x τ) τ)ᵀ.mulVec (w τ).ofLp))
      atTop (𝓝 0))
    (hlim_a : Tendsto a_hat atTop (𝓝 a_inf))
    (hinf_mem : a_inf ∈ interpolatingSet
      (fun z θ t ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm ((Y z t).mulVec θ.ofLp)) x a) :
    Tendsto v_hat atTop (𝓝 a_inf) ∧
      IsMinOn (fun θ ↦ bregmanDivergence ψ θ (v_hat 0))
        (interpolatingSet
          (fun z θ t ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm ((Y z t).mulVec θ.ofLp)) x a)
        a_inf ∧
      ∀ θ ∈ interpolatingSet
          (fun z θ t ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm ((Y z t).mulVec θ.ofLp)) x a,
        θ ≠ a_inf →
        bregmanDivergence ψ a_inf (v_hat 0) < bregmanDivergence ψ θ (v_hat 0) := by
  let u : ℝ → EuclideanSpace ℝ (Fin p) := fun τ ↦
    -(EuclideanSpace.equiv (Fin p) ℝ).symm ((Y (x τ) τ)ᵀ.mulVec (w τ).ofLp)
  have hlim_v : Tendsto v_hat atTop (𝓝 a_inf) :=
    tendsto_of_mirror_deriv_coupling hβ hN hψ_sc hψ_diff hgrad_cont ha_deriv ha_eq hlaw
      hlim_a hu_lim
  have hv_cont : ContinuousOn v_hat (Ici (0 : ℝ)) := fun τ hτ ↦
    (hv_deriv τ hτ).continuousAt.continuousWithinAt
  have hadj : ∀ (τ : ℝ) (θ : EuclideanSpace ℝ (Fin p)),
      ⟪θ, (EuclideanSpace.equiv (Fin p) ℝ).symm ((Y (x τ) τ)ᵀ.mulVec (w τ).ofLp)⟫ =
        ⟪(EuclideanSpace.equiv (Fin m) ℝ).symm ((Y (x τ) τ).mulVec θ.ofLp), w τ⟫ := fun τ θ ↦ by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    have hL : ∀ k : Fin p,
        ((EuclideanSpace.equiv (Fin p) ℝ).symm
          ((Y (x τ) τ)ᵀ.mulVec (w τ).ofLp)).ofLp k * θ.ofLp k =
          ∑ i : Fin m, (w τ).ofLp i * (Y (x τ) τ i k * θ.ofLp k) := fun k ↦ by
      change ((Y (x τ) τ)ᵀ *ᵥ (w τ).ofLp) k * θ.ofLp k = _
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hR : ∀ i : Fin m,
        (w τ).ofLp i *
          ((EuclideanSpace.equiv (Fin m) ℝ).symm ((Y (x τ) τ).mulVec θ.ofLp)).ofLp i =
          ∑ k : Fin p, (w τ).ofLp i * (Y (x τ) τ i k * θ.ofLp k) := fun i ↦ by
      change (w τ).ofLp i * ((Y (x τ) τ) *ᵥ θ.ofLp) i = _
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    simp_rw [hL, hR]
    exact Finset.sum_comm
  have hcons : ∀ θ ∈ interpolatingSet
        (fun z θ t ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm ((Y z t).mulVec θ.ofLp)) x a,
      ∀ t ≥ (0 : ℝ),
        bregmanDivergence ψ θ (v_hat 0) - bregmanDivergence ψ θ (v_hat t) =
          bregmanDivergence ψ a_inf (v_hat 0) - bregmanDivergence ψ a_inf (v_hat t) := by
    intro θ hθ t ht
    have hsub : Icc (0 : ℝ) t ⊆ Ici (0 : ℝ) := fun τ hτ ↦ hτ.1
    have h1 := bregman_conservation_along_mirror_law ht (fun τ ↦ hψ_diff (v_hat τ))
      (fun τ hτ ↦ hv_deriv τ hτ.1) (fun τ hτ ↦ hlaw τ hτ.1)
      ((hv_cont.mono hsub).inner (hu_cont.mono hsub)) (hu_cont.mono hsub) θ
    have h2 := bregman_conservation_along_mirror_law ht (fun τ ↦ hψ_diff (v_hat τ))
      (fun τ hτ ↦ hv_deriv τ hτ.1) (fun τ hτ ↦ hlaw τ hτ.1)
      ((hv_cont.mono hsub).inner (hu_cont.mono hsub)) (hu_cont.mono hsub) a_inf
    have hint_eq : ∫ τ in (0 : ℝ)..t, ⟪θ - v_hat τ, u τ⟫ =
        ∫ τ in (0 : ℝ)..t, ⟪a_inf - v_hat τ, u τ⟫ := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le ht] at hτ
      have hθ_eq : (EuclideanSpace.equiv (Fin m) ℝ).symm ((Y (x τ) τ).mulVec θ.ofLp) =
          (EuclideanSpace.equiv (Fin m) ℝ).symm ((Y (x τ) τ).mulVec a.ofLp) := hθ τ hτ.1
      have hinf_eq : (EuclideanSpace.equiv (Fin m) ℝ).symm ((Y (x τ) τ).mulVec a_inf.ofLp) =
          (EuclideanSpace.equiv (Fin m) ℝ).symm ((Y (x τ) τ).mulVec a.ofLp) := hinf_mem τ hτ.1
      dsimp only [u]
      simp only [inner_sub_left, inner_neg_right]
      rw [hadj τ θ, hadj τ a_inf, hθ_eq, hinf_eq]
    linarith
  have hD_lim : ∀ θ : EuclideanSpace ℝ (Fin p),
      Tendsto (fun t ↦ bregmanDivergence ψ θ (v_hat t)) atTop
        (𝓝 (bregmanDivergence ψ θ a_inf)) := fun θ ↦ by
    have heq : (fun t ↦ bregmanDivergence ψ θ (v_hat t)) =
        fun t ↦ ψ θ - ψ (v_hat t) - ⟪gradient ψ (v_hat t), θ - v_hat t⟫ := by
      ext t
      rw [(hψ_diff (v_hat t)).hasGradientAt.hasFDerivAt.bregmanDivergence_eq θ,
        InnerProductSpace.toDual_apply_apply]
    rw [heq, (hψ_diff a_inf).hasGradientAt.hasFDerivAt.bregmanDivergence_eq θ,
      InnerProductSpace.toDual_apply_apply]
    exact (tendsto_const_nhds.sub ((hψ_diff a_inf).continuousAt.tendsto.comp hlim_v)).sub
      ((hgrad_cont.continuousAt.tendsto.comp hlim_v).inner (tendsto_const_nhds.sub hlim_v))
  have hdiff : ∀ θ ∈ interpolatingSet
        (fun z θ t ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm ((Y z t).mulVec θ.ofLp)) x a,
      bregmanDivergence ψ θ (v_hat 0) - bregmanDivergence ψ θ a_inf =
        bregmanDivergence ψ a_inf (v_hat 0) := fun θ hθ ↦ by
    have hL : Tendsto (fun t ↦ bregmanDivergence ψ θ (v_hat 0) - bregmanDivergence ψ θ (v_hat t))
        atTop (𝓝 (bregmanDivergence ψ θ (v_hat 0) - bregmanDivergence ψ θ a_inf)) :=
      tendsto_const_nhds.sub (hD_lim θ)
    have hR : Tendsto
        (fun t ↦ bregmanDivergence ψ a_inf (v_hat 0) - bregmanDivergence ψ a_inf (v_hat t))
        atTop (𝓝 (bregmanDivergence ψ a_inf (v_hat 0) - bregmanDivergence ψ a_inf a_inf)) :=
      tendsto_const_nhds.sub (hD_lim a_inf)
    have hev : (fun t ↦ bregmanDivergence ψ θ (v_hat 0) - bregmanDivergence ψ θ (v_hat t)) =ᶠ[atTop]
        fun t ↦ bregmanDivergence ψ a_inf (v_hat 0) - bregmanDivergence ψ a_inf (v_hat t) :=
      Eventually.mono (eventually_ge_atTop (0 : ℝ)) (hcons θ hθ)
    have heq := tendsto_nhds_unique (hL.congr' hev) hR
    simpa [bregmanDivergence_self] using heq
  refine ⟨hlim_v, ?_, ?_⟩
  · rw [isMinOn_iff]
    intro θ hθ
    by_cases heq : θ = a_inf
    · subst heq; exact le_rfl
    · linarith [hdiff θ hθ, bregmanDivergence_pos_of_strictConvexOn hψ_sc (hψ_diff a_inf) heq]
  · intro θ hθ hne
    linarith [hdiff θ hθ, bregmanDivergence_pos_of_strictConvexOn hψ_sc (hψ_diff a_inf) hne]

/-- **Potential-minimization specialization for general velocity-gradient momentum implicit
regularization (Proposition G.1, label: `prop:implicit_reg_app`)**: if in addition `v_hat 0`
globally minimizes `ψ`, then `a_inf` is the unique minimizer of `ψ` over the matrix-regressor
interpolation set. -/
theorem implicit_reg_velocityGradient_momentum_min_potential {m : ℕ}
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ}
    {Y : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin m) (Fin p) ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {w : ℝ → EuclideanSpace ℝ (Fin m)}
    {N : ℝ → ℝ}
    {a_hat a_hat' v_hat v_hat' : ℝ → EuclideanSpace ℝ (Fin p)}
    {a a_inf : EuclideanSpace ℝ (Fin p)} {β : ℝ}
    (hβ : 0 < β) (hN : ∀ τ ≥ (0 : ℝ), 1 ≤ N τ)
    (hψ_sc : StrictConvexOn ℝ Set.univ ψ)
    (hψ_diff : Differentiable ℝ ψ)
    (hgrad_cont : Continuous (gradient ψ))
    (ha_deriv : ∀ τ ≥ (0 : ℝ), HasDerivAt a_hat (a_hat' τ) τ)
    (ha_eq : ∀ τ ≥ (0 : ℝ), a_hat' τ = (β * N τ) • (v_hat τ - a_hat τ))
    (hv_deriv : ∀ τ ≥ (0 : ℝ), HasDerivAt v_hat (v_hat' τ) τ)
    (hlaw : ∀ τ ≥ (0 : ℝ), HasDerivAt (fun r ↦ gradient ψ (v_hat r))
      (-(EuclideanSpace.equiv (Fin p) ℝ).symm ((Y (x τ) τ)ᵀ.mulVec (w τ).ofLp)) τ)
    (hu_cont : ContinuousOn
      (fun τ ↦ -(EuclideanSpace.equiv (Fin p) ℝ).symm ((Y (x τ) τ)ᵀ.mulVec (w τ).ofLp))
      (Ici (0 : ℝ)))
    (hu_lim : Tendsto
      (fun τ ↦ -(EuclideanSpace.equiv (Fin p) ℝ).symm ((Y (x τ) τ)ᵀ.mulVec (w τ).ofLp))
      atTop (𝓝 0))
    (hlim_a : Tendsto a_hat atTop (𝓝 a_inf))
    (hinf_mem : a_inf ∈ interpolatingSet
      (fun z θ t ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm ((Y z t).mulVec θ.ofLp)) x a)
    (hinit_min : IsMinOn ψ Set.univ (v_hat 0)) :
    IsMinOn ψ
        (interpolatingSet
          (fun z θ t ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm ((Y z t).mulVec θ.ofLp)) x a)
        a_inf ∧
      ∀ θ ∈ interpolatingSet
          (fun z θ t ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm ((Y z t).mulVec θ.ofLp)) x a,
        θ ≠ a_inf → ψ a_inf < ψ θ := by
  have ⟨_, hmin, hstrict⟩ := implicit_reg_velocityGradient_momentum hβ hN hψ_sc hψ_diff hgrad_cont
    ha_deriv ha_eq hv_deriv hlaw hu_cont hu_lim hlim_a hinf_mem
  have hD0 := bregmanDivergence_eq_sub_of_isMinOn_univ (hψ_diff (v_hat 0)) hinit_min
  rw [isMinOn_iff] at hmin ⊢
  refine ⟨fun θ hθ ↦ ?_, fun θ hθ hne ↦ ?_⟩
  · have h := hmin θ hθ; rw [hD0, hD0] at h; linarith
  · have h := hstrict θ hθ hne; rw [hD0, hD0] at h; linarith

end ImplicitRegularization

/-! ### 4. Non-Degenerate Intended-Domain Witness -/

section Witness

/-- **Active intended-domain witness for linear implicit regularization**:
in 2D overparameterized linear adaptive control with constant regressor `Y = (1, 0)`, true
parameters `a = (1, 1)`, quadratic potential `ψ(θ) = (1/2) * ‖θ‖^2`, initial estimate
`a_hat(0) = (0, 0)`, error signal `s(t) = -e^{-t}`, and trajectory `a_hat(t) = (1 - e^{-t}, 0)`,
all hypotheses of `implicit_reg_linear_min_potential` hold jointly, and the limit
`a_inf = (1, 0)` strictly minimizes `ψ` over the affine hyperplane
`mathcal{A} = {(1, θ₂) | θ₂ ∈ ℝ}` (whereas the true parameter `a = (1, 1)` has larger norm). -/
theorem implicit_reg_linear_witness :
    ∃ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (Y : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 2))
      (x : ℝ → EuclideanSpace ℝ (Fin 1))
      (s : ℝ → ℝ)
      (a_hat a_hat' : ℝ → EuclideanSpace ℝ (Fin 2))
      (a a_inf : EuclideanSpace ℝ (Fin 2)),
      StrictConvexOn ℝ Set.univ ψ ∧
      (∀ τ ≥ (0 : ℝ), HasDerivAt a_hat (a_hat' τ) τ) ∧
      (∀ τ ≥ (0 : ℝ), HasDerivAt (fun r ↦ gradient ψ (a_hat r)) (-(s τ) • Y (x τ) τ) τ) ∧
      Tendsto a_hat atTop (𝓝 a_inf) ∧
      IsMinOn ψ Set.univ (a_hat 0) ∧
      a_inf ≠ a ∧
      a_inf ∈ interpolatingSet (fun z θ t ↦ ⟪Y z t, θ⟫) x a ∧
      IsMinOn ψ (interpolatingSet (fun z θ t ↦ ⟪Y z t, θ⟫) x a) a_inf ∧
      ψ a_inf < ψ a := by
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let Y : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ e₀
  let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let s : ℝ → ℝ := fun t ↦ -Real.exp (-t)
  let a_hat : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (1 - Real.exp (-t)) • e₀
  let a_hat' : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Real.exp (-t) • e₀
  let a : EuclideanSpace ℝ (Fin 2) := e₀ + e₁
  let a_inf : EuclideanSpace ℝ (Fin 2) := e₀
  have hψ_grad_at : ∀ θ : EuclideanSpace ℝ (Fin 2), HasGradientAt ψ θ θ := fun θ ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hasFDerivAt_half_norm_sq θ).congr_fderiv ?_
    ext v
    rw [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  have hψ_grad : ∀ θ : EuclideanSpace ℝ (Fin 2), gradient ψ θ = θ :=
    fun θ ↦ (hψ_grad_at θ).gradient
  have hψ_sc : StrictConvexOn ℝ Set.univ ψ := by
    refine ⟨convex_univ, fun u _ v _ huv α β hα hβ hαβ ↦ ?_⟩
    change 1 / 2 * ‖α • u + β • v‖ ^ 2 < α * (1 / 2 * ‖u‖ ^ 2) + β * (1 / 2 * ‖v‖ ^ 2)
    have hpos : 0 < ‖u - v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv))
    have hexp1 : ‖α • u + β • v‖ ^ 2 = α ^ 2 * ‖u‖ ^ 2 + 2 * α * β * ⟪u, v⟫ + β ^ 2 * ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
        RCLike.conj_to_real, RCLike.conj_to_real, real_inner_comm v u,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      ring
    have hexp2 : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫ + ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_comm v u, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      ring
    have hdiff : α * (1 / 2 * ‖u‖ ^ 2) + β * (1 / 2 * ‖v‖ ^ 2) - 1 / 2 * ‖α • u + β • v‖ ^ 2 =
        1 / 2 * α * β * ‖u - v‖ ^ 2 := by
      rw [hexp1, hexp2]
      have hβ_eq : β = 1 - α := by linarith
      rw [hβ_eq]; ring
    have hprod_pos : 0 < 1 / 2 * α * β * ‖u - v‖ ^ 2 := by positivity
    linarith
  have hψ_diff : ∀ τ, DifferentiableAt ℝ ψ (a_hat τ) :=
    fun τ ↦ (hψ_grad_at (a_hat τ)).differentiableAt
  have hψ_diff_inf : DifferentiableAt ℝ ψ a_inf := (hψ_grad_at a_inf).differentiableAt
  have hgrad_cont_inf : ContinuousAt (gradient ψ) a_inf := by
    have : gradient ψ = id := funext hψ_grad
    rw [this]; exact continuousAt_id
  have ha_deriv : ∀ τ ≥ (0 : ℝ), HasDerivAt a_hat (a_hat' τ) τ := fun τ _ ↦ by
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-τ)) τ := by
      refine (HasDerivAt.exp (hasDerivAt_neg τ)).congr_deriv ?_
      ring
    have h1 : HasDerivAt (fun r : ℝ ↦ 1 - Real.exp (-r)) (Real.exp (-τ)) τ := by
      refine ((hasDerivAt_const τ (1 : ℝ)).fun_sub hexp).congr_deriv ?_
      ring
    exact h1.smul_const e₀
  have hlaw : ∀ τ ≥ (0 : ℝ), HasDerivAt (fun r ↦ gradient ψ (a_hat r)) (-(s τ) • Y (x τ) τ) τ := by
    intro τ hτ
    have heq : (fun r ↦ gradient ψ (a_hat r)) = a_hat := funext fun r ↦ hψ_grad (a_hat r)
    rw [heq]
    refine (ha_deriv τ hτ).congr_deriv ?_
    dsimp [s, Y, a_hat']
    rw [neg_neg]
  have hY_cont : ContinuousOn (fun τ ↦ -(s τ) • Y (x τ) τ) (Ici (0 : ℝ)) := by
    have : (fun τ ↦ -(s τ) • Y (x τ) τ) = fun τ ↦ Real.exp (-τ) • e₀ := by
      ext τ; dsimp [s, Y]; rw [neg_neg]
    rw [this]
    have hexp_cont : ContinuousOn (fun τ : ℝ ↦ Real.exp (-τ)) (Ici (0 : ℝ)) :=
      (Real.continuous_exp.comp continuous_neg).continuousOn
    exact hexp_cont.smul continuousOn_const
  have hlim : Tendsto a_hat atTop (𝓝 a_inf) := by
    have h0 : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-t)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    simpa [a_hat, a_inf] using h0.smul_const e₀
  have hinf_mem : a_inf ∈ interpolatingSet (fun z θ t ↦ ⟪Y z t, θ⟫) x a := by
    intro t _
    simp [Y, a_inf, a, e₀, e₁, inner_add_right, PiLp.inner_apply, PiLp.single_apply]
  have hinit_min : IsMinOn ψ Set.univ (a_hat 0) := by
    rw [isMinOn_iff]
    intro θ _
    have h0 : a_hat 0 = 0 := by simp [a_hat]
    rw [h0]
    dsimp [ψ]
    rw [norm_zero]
    nlinarith [sq_nonneg ‖θ‖]
  have ⟨hmin, hstrict⟩ := implicit_reg_linear_min_potential hψ_sc hψ_diff hψ_diff_inf
    hgrad_cont_inf ha_deriv hlaw hY_cont hlim hinf_mem hinit_min
  have hne : a_inf ≠ a := by
    intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h
    simp [a_inf, a, e₀, e₁] at h1
  exact ⟨ψ, Y, x, s, a_hat, a_hat', a, a_inf, hψ_sc, ha_deriv, hlaw, hlim, hinit_min,
    hne, hinf_mem, hmin, hstrict a (self_mem_interpolatingSet _ _ _) hne.symm⟩

end Witness

end Papers.arxiv_1912_13154
