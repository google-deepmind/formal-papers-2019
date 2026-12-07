module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Eilertsen, Santiago Schnell, "The
   Quasi-Steady-State Approximations revisited: Timescales, small parameters, singularities, and
   normal forms in enzyme kinetic", arXiv:1911.03445 (v3), https://arxiv.org/abs/1911.03445, DOI:
   https://doi.org/10.1016/j.mbs.2020.108339. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LyapunovComparison
public import Papers.arxiv_1911_03445.Basic
public import Papers.arxiv_1911_03445.MassActionDynamics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Slowly-Varying Lyapunov Functions and Energy Bounds for sQSSA, rQSSA, and tQSSA

Formalization of Appendix A.1--A.5 and Sections 4.3, 5.3, and 6.1--6.2 of Eilertsen and Schnell
(`arXiv:1911.03445v3`):

1. **General slowly-varying Lyapunov / energy method (Appendix A.1--A.3)**:
   - Cauchy-$\delta$ inequality (`cauchy_delta_ineq`, lines 1253, 1511, 1894),
   - Generic quadratic energy comparison (`energy_sq_bound_of_deriv`, `abs_energy_bound_of_deriv`),
   - Fixed-slow-variable exponential decay (`fixedSlowLyapunov_exp_decay`, Eq. (A.11)),
   - General slowly-varying Lyapunov inequality (`slowlyVaryingLyapunov_bound`, Eq. (A.28)
     with the repaired factor in Eq. (A.26)).
2. **Standard QSSA energy bounds (Section 4.3)**:
   - Substrate-depletion energy bound on $s_0 - s - p$ (Eq. (74), Eq. (75),
     Eq. (77)) showing $\limsup_{t\to\infty} ((s_0 - s - p)/s_0)^2 \le \eta^2$ and
     $1 - \bar{s} - \bar{p} \le \eta$,
   - Nullcline tracking bound on $c - \frac{e_0(s_0 - p)}{K_M + s_0 - p}$ (Eq. (84),
     Eq. (86), lines 1330, 1334) showing $\eta$ controls the long-time sQSSA error in
     both $s_0 < e_0$ and $e_0 < s_0$ regimes.
3. **Reverse QSSA energy bounds (Section 5.3)**:
   - Substrate dissipation bound on $s(t)$ (Eq. (105), Eq. (106), line 1541)
     establishing $\bar{s}(\tilde{T}) \le e^{-\tilde{T}/(2\underline{\varepsilon})} +
     \underline{\varepsilon}$,
   - Complex nullcline tracking bound (Eq. (110), Eq. (111),
     Eq. (112)) in $\tilde{T} = k_2 t$.
4. **Total QSSA and tightened energy bounds (Section 6.1--6.2 & Appendix A.4)**:
   - Global tQSSA nullcline error bound (Eq. (A.35), Eq. (114), lines 1650, 1969)
     with $\limsup_{t\to\infty} (c - c_0(p))^2 \le \lambda^2 \varepsilon_L^2$ and slow-time
     estimate $|\underline{c}(\bar{T}) - \bar{c}_0(\bar{p}(\bar{T}))| \le
     e^{-\bar{T}/(2\varepsilon_{SS})} + \eta$,
   - Tightened bound via $\theta(c) = c - h^+(s_0 - c)$ (line 1688) showing
     $\limsup_{t\to\infty} (c - h^-(p))^2 \le \lambda^2 \varepsilon_{LT}^2$.
5. **Practical tQSSA energy bound (Appendix A.5)**:
   - Tracking error for $c_{\mathrm{prac}}(p) = \frac{e_0(s_0 - p)}{e_0 + K_M + s_0 - p}$
     (Eq. (A.48), lines 2018--2019), proving both parameter-regime bounds unconditionally.

## Source correspondence

* Staged manuscript: `sm_6-preprint.tex` (`arXiv:1911.03445v3`).
* Appendix A.1--A.3 (Eq. (A.11), Eq. (A.26), Eq. (A.28)):
  `fixedSlowLyapunov_exp_decay`, `slowlyVaryingLyapunov_bound`.
* Section 4.3 (Eq. (74), Eq. (75), Eq. (77), Eq. (84),
  Eq. (86), lines 1330, 1334): `sQSSA_complex_energy_bound`,
  `IsStandardAssayTrajectory.sQSSA_nullcline_energy_bound`.
* Section 5.3 (Eq. (105), Eq. (106), line 1541, Eq. (110)--
  Eq. (112)): `IsStandardAssayTrajectory.rQSSA_substrate_energy_bound`,
  `IsStandardAssayTrajectory.tQSSA_nullcline_energy_bound`.
* Section 6.1--6.2 & Appendix A.4 (Eq. (A.35), Eq. (114), lines 1650, 1688,
  1969): `IsStandardAssayTrajectory.tQSSA_nullcline_energy_bound`,
  `IsStandardAssayTrajectory.tQSSA_tightened_nullcline_energy_bound`.
* Appendix A.5 (Eq. (A.48), lines 2018--2019):
  `IsStandardAssayTrajectory.practicalTQSSA_energy_bound`.

## Formalization notes

* Line 1905 (Eq. (A.26)) retains a factor of $2$ in the denominator of the inhomogeneous
  term after multiplying by $2$; here `slowlyVaryingLyapunov_bound` uses the exact coefficient
  $\varepsilon (\max |D_x h_0| \max |\dot{x}|)^2 / \zeta$
  (see `Papers/arxiv_1911_03445/Errata.lean`).
-/

public section

namespace Papers.arxiv_1911_03445

open Filter Set Topology

/-! ### 1. General Slowly-Varying Lyapunov and Energy Comparison Lemmas (Appendix A.1--A.3) -/

section GeneralEnergyMethod

/-- Cauchy's inequality with $\delta > 0$: $a b \le \delta a^2 + b^2 / (4 \delta)$
(lines 1253, 1511, 1894). -/
theorem cauchy_delta_ineq {a b δ : ℝ} (hδ : 0 < δ) :
    a * b ≤ δ * a ^ 2 + b ^ 2 / (4 * δ) := by
  have hsq : 0 ≤ (Real.sqrt δ * a - b / (2 * Real.sqrt δ)) ^ 2 := sq_nonneg _
  have hsqrt : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
  have hne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
  have hid : (Real.sqrt δ * a - b / (2 * Real.sqrt δ)) ^ 2 =
      δ * a ^ 2 + b ^ 2 / (4 * δ) - a * b := by
    field_simp [hne]
    rw [hsqrt]
    ring
  linarith

/-- Fundamental quadratic energy bound: if $E \colon \mathbb{R} \to \mathbb{R}$ is differentiable
on $[0, \infty)$ with $\frac{1}{2}\frac{\mathrm{d}(E^2)}{\mathrm{d}t} = E(t) E'(t) \le
-\alpha E(t)^2 + \beta |E(t)|$ ($\alpha > 0$), then for all $t \ge 0$,
$E(t)^2 \le E(0)^2 e^{-\alpha t} + (\beta / \alpha)^2 (1 - e^{-\alpha t})$ and (when $\beta \ge 0$)
$|E(t)| \le |E(0)| e^{-\alpha t / 2} + \beta / \alpha$. -/
theorem energy_sq_bound_of_deriv {E E' : ℝ → ℝ} {α β : ℝ} (hα : 0 < α)
    (hEd : ∀ t ≥ 0, HasDerivAt E (E' t) t)
    (hineq : ∀ t ≥ 0, E t * E' t ≤ -α * E t ^ 2 + β * |E t|)
    {t : ℝ} (ht : 0 ≤ t) :
    E t ^ 2 ≤ E 0 ^ 2 * Real.exp (-α * t) + (β / α) ^ 2 * (1 - Real.exp (-α * t)) := by
  have hV_cont : ContinuousOn (fun u ↦ E u ^ 2) (Ici 0) :=
    fun u hu ↦ ((hEd u hu).pow 2).continuousAt.continuousWithinAt
  have hVd : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt (fun r ↦ E r ^ 2) (2 * E u * E' u) (Ici u) u :=
    fun u hu ↦ (((hEd u hu).pow 2).congr_deriv (by ring)).hasDerivWithinAt
  have hle : ∀ u ∈ Ici (0 : ℝ), 2 * E u * E' u ≤ -α * E u ^ 2 + β ^ 2 / α := by
    intro u hu
    have hc := cauchy_delta_ineq (a := |E u|) (b := β) (δ := α / 2) (by linarith)
    have hsq : |E u| ^ 2 = E u ^ 2 := sq_abs (E u)
    rw [hsq, mul_comm |E u| β] at hc
    have h4 : 4 * (α / 2) = 2 * α := by ring
    rw [h4] at hc
    have h2div : 2 * (β ^ 2 / (2 * α)) = β ^ 2 / α := by ring
    have h1 : E u * E' u ≤ -α * E u ^ 2 + (α / 2 * E u ^ 2 + β ^ 2 / (2 * α)) := by
      linarith [hineq u hu]
    linarith [h1, h2div]
  have hgron := ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg hα hV_cont hVd hle ht
  have hid : (β ^ 2 / α) / α = (β / α) ^ 2 := by
    have ha := hα.ne'
    field_simp
  rwa [hid] at hgron

theorem abs_energy_bound_of_deriv {E E' : ℝ → ℝ} {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hEd : ∀ t ≥ 0, HasDerivAt E (E' t) t)
    (hineq : ∀ t ≥ 0, E t * E' t ≤ -α * E t ^ 2 + β * |E t|)
    {t : ℝ} (ht : 0 ≤ t) :
    |E t| ≤ |E 0| * Real.exp (-α * t / 2) + β / α := by
  have hsq := energy_sq_bound_of_deriv hα hEd hineq ht
  have h1m : 1 - Real.exp (-α * t) ≤ 1 := by
    have := Real.exp_pos (-α * t)
    linarith
  have hsq1 : E t ^ 2 ≤ E 0 ^ 2 * Real.exp (-α * t) + (β / α) ^ 2 := by
    nlinarith [sq_nonneg (β / α)]
  have hexp_sq : Real.exp (-α * t) = (Real.exp (-α * t / 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hcross : 0 ≤ 2 * (|E 0| * Real.exp (-α * t / 2)) * (β / α) := by
    positivity [div_nonneg hβ hα.le]
  have hbound_sq : |E t| ^ 2 ≤ (|E 0| * Real.exp (-α * t / 2) + β / α) ^ 2 := by
    rw [sq_abs]
    calc E t ^ 2 ≤ E 0 ^ 2 * Real.exp (-α * t) + (β / α) ^ 2 := hsq1
      _ = (|E 0| * Real.exp (-α * t / 2)) ^ 2 + (β / α) ^ 2 := by
            rw [hexp_sq, mul_pow, sq_abs]
      _ ≤ (|E 0| * Real.exp (-α * t / 2) + β / α) ^ 2 := by linarith
  have hrhs_nn : 0 ≤ |E 0| * Real.exp (-α * t / 2) + β / α := by positivity [div_nonneg hβ hα.le]
  exact (sq_le_sq₀ (abs_nonneg _) hrhs_nn).mp hbound_sq

/-- Helper for long-time $\limsup$ bounds from exponential decay to a constant ceiling $L$:
if $0 \le u(t) \le A e^{-\alpha t} + L$ for all $t \ge 0$ with $\alpha > 0$, then
$\limsup_{t \to \infty} u(t) \le L$. -/
theorem limsup_le_of_exp_decay_add {u : ℝ → ℝ} {A α L : ℝ} (hα : 0 < α)
    (hnn : ∀ t ≥ 0, 0 ≤ u t) (hle : ∀ t ≥ 0, u t ≤ A * Real.exp (-α * t) + L) :
    Filter.limsup u Filter.atTop ≤ L := by
  have hcob : Filter.atTop.IsCoboundedUnder (· ≤ ·) u :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop (x := (0 : ℝ))
      (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hnn t ht)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have htend : Filter.Tendsto (fun t : ℝ ↦ A * Real.exp (-α * t) + L) Filter.atTop (𝓝 L) := by
    have hneg : Filter.Tendsto (fun t : ℝ ↦ -α * t) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) Filter.tendsto_id
    have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hneg
    simpa using (hexp.const_mul A).add_const L
  have hev_lt : ∀ᶠ t in Filter.atTop, A * Real.exp (-α * t) + L < L + δ :=
    htend.eventually (gt_mem_nhds (by linarith))
  refine Filter.limsup_le_of_le hcob ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ), hev_lt] with t ht hlt
  exact (hle t ht).trans hlt.le

open scoped RealInnerProductSpace in
/-- **Fixed-slow-variable Lyapunov exponential decay** (Eqs. (A.10)--(A.11),
Appendix A.2, lines 1807--1834): if $y'(t) = g(x_0, y(t))$ in a real inner product space $E$
with equilibrium $g(x_0, y^*) = 0$ and contractivity
$\langle y - y^*, g(x_0, y) - g(x_0, y^*) \rangle \le -\zeta \|y - y^*\|^2$, then
$\|y(t) - y^*\|^2 \le \|y(0) - y^*\|^2 e^{-2\zeta t}$ for all $t \ge 0$. -/
theorem fixedSlowLyapunov_exp_decay {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : E → E} {y : ℝ → E} {yStar : E} {ζ : ℝ}
    (hg0 : g yStar = 0)
    (hderiv : ∀ t ≥ 0, HasDerivAt y (g (y t)) t)
    (hcon : ∀ z : E, ⟪z - yStar, g z - g yStar⟫ ≤ -ζ * ‖z - yStar‖ ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖y t - yStar‖ ^ 2 ≤ ‖y 0 - yStar‖ ^ 2 * Real.exp (-2 * ζ * t) := by
  let L : ℝ → ℝ := fun u ↦ ‖y u - yStar‖ ^ 2
  have hL_cont : ContinuousOn L (Ici 0) := fun u hu ↦
    (((hderiv u hu).sub_const yStar).continuousAt.norm.pow 2).continuousWithinAt
  have hLd : ∀ u ∈ Ici (0 : ℝ),
      HasDerivWithinAt L (2 * ⟪y u - yStar, g (y u)⟫) (Ici u) u := fun u hu ↦
    ODE.hasDerivWithinAt_norm_sq ((hderiv u hu).sub_const yStar).hasDerivWithinAt
  have hle : ∀ u ∈ Ici (0 : ℝ), 2 * ⟪y u - yStar, g (y u)⟫ ≤ -(2 * ζ) * L u := fun u _ ↦ by
    have hc := hcon (y u)
    rw [hg0, sub_zero] at hc
    dsimp [L]
    linarith
  have hdec := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hL_cont hLd hle ht
  simpa [L, mul_assoc, neg_mul] using hdec

/-- **General slowly-varying Lyapunov / energy estimate** (Eq. (A.28) and repaired
Eq. (A.26), Appendix A.3, lines 1848--1917): for the slow-time fast/slow system
$\dot{x} = f(x, y)$, $\varepsilon \dot{y} = g(x, y)$ ($\varepsilon > 0$) with equilibrium curve
$g(x, h_0(x)) = 0$, contractivity $(g(x, y_1) - g(x, y_2))(y_1 - y_2) \le -\zeta (y_1 - y_2)^2$
($\zeta > 0$), and uniform slow variation $|D_x h_0(x(T)) \dot{x}(T)| \le M_h M_x$, we have
$(y(T) - h_0(x(T)))^2 \le (y(0) - h_0(x(0)))^2 e^{-\zeta T / \varepsilon} +
\varepsilon^2 (M_h M_x / \zeta)^2 (1 - e^{-\zeta T / \varepsilon})$ and
$|y(T) - h_0(x(T))| \le |y(0) - h_0(x(0))| e^{-\zeta T / (2\varepsilon)} +
\varepsilon M_h M_x / \zeta$. -/
theorem slowlyVaryingLyapunov_bound {x y h₀ h₀' x' : ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    {ε ζ Mh Mx : ℝ} (hε : 0 < ε) (hζ : 0 < ζ) (hMh : 0 ≤ Mh) (hMx : 0 ≤ Mx)
    (heq : ∀ x₀ : ℝ, g x₀ (h₀ x₀) = 0)
    (hcon : ∀ x₀ y₁ y₂ : ℝ, (g x₀ y₁ - g x₀ y₂) * (y₁ - y₂) ≤ -ζ * (y₁ - y₂) ^ 2)
    (hx_deriv : ∀ T ≥ 0, HasDerivAt x (x' T) T)
    (hy_deriv : ∀ T ≥ 0, HasDerivAt y (g (x T) (y T) / ε) T)
    (hh_deriv : ∀ T ≥ 0, HasDerivAt h₀ (h₀' (x T)) (x T))
    (hMh_bd : ∀ T ≥ 0, |h₀' (x T)| ≤ Mh)
    (hMx_bd : ∀ T ≥ 0, |x' T| ≤ Mx)
    {T : ℝ} (hT : 0 ≤ T) :
    (y T - h₀ (x T)) ^ 2 ≤ (y 0 - h₀ (x 0)) ^ 2 * Real.exp (-(ζ / ε) * T) +
      (ε * (Mh * Mx) / ζ) ^ 2 * (1 - Real.exp (-(ζ / ε) * T)) ∧
    |y T - h₀ (x T)| ≤ |y 0 - h₀ (x 0)| * Real.exp (-ζ * T / (2 * ε)) +
      ε * (Mh * Mx) / ζ := by
  let z : ℝ → ℝ := fun T ↦ y T - h₀ (x T)
  let z' : ℝ → ℝ := fun T ↦ g (x T) (y T) / ε - h₀' (x T) * x' T
  have hz_deriv : ∀ T ≥ 0, HasDerivAt z (z' T) T := fun T hT0 ↦
    (hy_deriv T hT0).fun_sub ((hh_deriv T hT0).comp T (hx_deriv T hT0))
  have hz_ineq : ∀ T ≥ 0, z T * z' T ≤ -(ζ / ε) * z T ^ 2 + (Mh * Mx) * |z T| := by
    intro T hT0
    have hc := hcon (x T) (y T) (h₀ (x T))
    rw [heq (x T), sub_zero] at hc
    have hdiv : (g (x T) (y T) / ε) * (y T - h₀ (x T)) ≤ -(ζ / ε) * (y T - h₀ (x T)) ^ 2 := by
      have h1 : (g (x T) (y T) / ε) * (y T - h₀ (x T)) =
          (g (x T) (y T) * (y T - h₀ (x T))) / ε := by ring
      have h2 : -(ζ / ε) * (y T - h₀ (x T)) ^ 2 = (-ζ * (y T - h₀ (x T)) ^ 2) / ε := by ring
      rw [h1, h2]
      exact div_le_div_of_nonneg_right hc hε.le
    have hdrift : -(z T * (h₀' (x T) * x' T)) ≤ (Mh * Mx) * |z T| := by
      calc -(z T * (h₀' (x T) * x' T)) ≤ |z T * (h₀' (x T) * x' T)| := neg_le_abs _
        _ = |z T| * (|h₀' (x T)| * |x' T|) := by rw [abs_mul, abs_mul]
        _ ≤ |z T| * (Mh * Mx) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hMh_bd T hT0) (hMx_bd T hT0) (abs_nonneg _) hMh) (abs_nonneg _)
        _ = (Mh * Mx) * |z T| := mul_comm _ _
    have hsplit : z T * z' T = (g (x T) (y T) / ε) * z T - z T * (h₀' (x T) * x' T) := by
      dsimp [z, z']; ring
    rw [hsplit]
    exact add_le_add hdiv hdrift
  have hα : 0 < ζ / ε := div_pos hζ hε
  have hβ : 0 ≤ Mh * Mx := mul_nonneg hMh hMx
  have hid1 : (Mh * Mx) / (ζ / ε) = ε * (Mh * Mx) / ζ := by
    field_simp [hε.ne', hζ.ne']
  have hid2 : -(ζ / ε) * T / 2 = -ζ * T / (2 * ε) := by ring
  refine ⟨?_, ?_⟩
  · have hb := energy_sq_bound_of_deriv hα hz_deriv hz_ineq hT
    rwa [hid1] at hb
  · have hb := abs_energy_bound_of_deriv hα hβ hz_deriv hz_ineq hT
    rwa [hid1, hid2] at hb

end GeneralEnergyMethod

/-! ### 2. Standard QSSA Energy Bounds (Section 4.3) -/

section StandardQSSAEnergy

variable {P : MMParams} {s c p : ℝ → ℝ}

/-- **Standard QSSA complex-conservation energy bound** (Eq. (74), Eq. (75), and
Eq. (77), Section 4.3, lines 1269--1281): along any nonnegative mass-action trajectory
with $s(0) + c(0) + p(0) = s_0$ and $c(0) \le e_0$, the complex energy $\mathcal{E}(t) =
s_0 - s(t) - p(t) = c(t)$ satisfies:
1. $\mathcal{E}(t)^2 \le \mathcal{E}(0)^2 e^{-k_1 K_M t} + s_0^2 \eta^2 (1 - e^{-k_1 K_M t})$
   Eq. (74);
2. $\limsup_{t \to \infty} (\mathcal{E}(t) / s_0)^2 \le \eta^2$ Eq. (75);
3. For a standard assay trajectory ($\mathcal{E}(0) = c(0) = 0$),
   $1 - s(t)/s_0 - p(t)/s_0 \le \eta$ for all $t \ge 0$ Eq. (77). -/
theorem sQSSA_complex_energy_bound (h : IsMMTrajectory P s c p)
    (hs0 : 0 ≤ s 0) (hc0 : 0 ≤ c 0) (hp0 : 0 ≤ p 0) (hce0 : c 0 ≤ P.e₀)
    (hsum0 : s 0 + c 0 + p 0 = P.s₀) :
    (∀ t ≥ 0, (P.s₀ - s t - p t) ^ 2 ≤
        (P.s₀ - s 0 - p 0) ^ 2 * Real.exp (-P.k₁ * P.KM * t) +
          (P.s₀ * P.eta) ^ 2 * (1 - Real.exp (-P.k₁ * P.KM * t))) ∧
      Filter.limsup (fun t ↦ ((P.s₀ - s t - p t) / P.s₀) ^ 2) Filter.atTop ≤ P.eta ^ 2 := by
  let E : ℝ → ℝ := fun t ↦ P.s₀ - s t - p t
  let E' : ℝ → ℝ := fun t ↦ P.k₁ * (P.e₀ - c t) * s t - (P.km₁ + P.k₂) * c t
  have hE_eq : ∀ t ≥ 0, E t = c t := fun t ht ↦ by
    have hs := (h.sum_eq_const ht).trans hsum0
    dsimp [E]; linarith
  have hEd : ∀ t ≥ 0, HasDerivAt E (E' t) t := fun t ht ↦ by
    have hd := ((hasDerivAt_const t P.s₀).fun_sub (h.deriv_s t ht)).fun_sub (h.deriv_p t ht)
    exact hd.congr_deriv (by dsimp [E']; ring)
  have hα : 0 < P.k₁ * P.KM := mul_pos P.k₁_pos P.KM_pos
  have hβ : 0 ≤ P.k₁ * P.e₀ * P.s₀ := by positivity [P.k₁_pos, P.e₀_pos, P.s₀_pos]
  have hineq : ∀ t ≥ 0, E t * E' t ≤ -(P.k₁ * P.KM) * E t ^ 2 + (P.k₁ * P.e₀ * P.s₀) * |E t| := by
    intro t ht
    obtain ⟨hst, hct, hpt, _⟩ := h.nonneg_and_c_le_e0 hs0 hc0 hp0 hce0 ht
    have hsum_t : s t + c t + p t = P.s₀ := (h.sum_eq_const ht).trans hsum0
    have hs_le : s t ≤ P.s₀ := by linarith
    have hEt_eq : E t = c t := hE_eq t ht
    have hEt_nn : 0 ≤ E t := hEt_eq ▸ hct
    have hk1KM : P.km₁ + P.k₂ = P.k₁ * P.KM := P.k₁_mul_KM.symm
    have hprod : E t * E' t =
        P.k₁ * P.e₀ * s t * E t - P.k₁ * (s t + P.KM) * E t ^ 2 := by
      dsimp [E']
      rw [← hEt_eq, hk1KM]
      ring
    have h1 : P.k₁ * P.e₀ * s t * E t ≤ (P.k₁ * P.e₀ * P.s₀) * |E t| := by
      rw [abs_of_nonneg hEt_nn]
      have hmul : P.k₁ * P.e₀ * s t ≤ P.k₁ * P.e₀ * P.s₀ :=
        mul_le_mul_of_nonneg_left hs_le (mul_nonneg P.k₁_pos.le P.e₀_pos.le)
      nlinarith
    have h2 : -(P.k₁ * (s t + P.KM) * E t ^ 2) ≤ -(P.k₁ * P.KM) * E t ^ 2 := by
      have hs_nn : 0 ≤ P.k₁ * s t * E t ^ 2 := by positivity [P.k₁_pos]
      linarith
    linarith
  have hbd : ∀ t ≥ 0, E t ^ 2 ≤ (P.s₀ - s 0 - p 0) ^ 2 * Real.exp (-P.k₁ * P.KM * t) +
      (P.s₀ * P.eta) ^ 2 * (1 - Real.exp (-P.k₁ * P.KM * t)) := fun t ht ↦ by
    have hraw := energy_sq_bound_of_deriv hα hEd hineq ht
    have hratio : P.k₁ * P.e₀ * P.s₀ / (P.k₁ * P.KM) = P.s₀ * P.eta := by
      rw [P.eta_def]
      field_simp [P.k₁_pos.ne', P.KM_pos.ne']
    have hneg : -(P.k₁ * P.KM) * t = -P.k₁ * P.KM * t := by ring
    rwa [hratio, hneg] at hraw
  refine ⟨hbd, ?_⟩
  have hs0_ne : P.s₀ ≠ 0 := P.s₀_pos.ne'
  have hs0_sq_pos : 0 < P.s₀ ^ 2 := sq_pos_of_ne_zero hs0_ne
  refine limsup_le_of_exp_decay_add (A := ((P.s₀ - s 0 - p 0) / P.s₀) ^ 2) hα
    (fun t _ ↦ sq_nonneg _) (fun t ht ↦ ?_)
  have h1m : 1 - Real.exp (-P.k₁ * P.KM * t) ≤ 1 := by
    have := Real.exp_pos (-P.k₁ * P.KM * t); linarith
  have hraw := hbd t ht
  have hraw1 : E t ^ 2 ≤ (P.s₀ - s 0 - p 0) ^ 2 * Real.exp (-P.k₁ * P.KM * t) +
      (P.s₀ * P.eta) ^ 2 := by
    nlinarith [sq_nonneg (P.s₀ * P.eta)]
  calc ((P.s₀ - s t - p t) / P.s₀) ^ 2 = E t ^ 2 / P.s₀ ^ 2 := by ring
    _ ≤ ((P.s₀ - s 0 - p 0) ^ 2 * Real.exp (-P.k₁ * P.KM * t) + (P.s₀ * P.eta) ^ 2) /
          P.s₀ ^ 2 := div_le_div_of_nonneg_right hraw1 hs0_sq_pos.le
    _ = ((P.s₀ - s 0 - p 0) / P.s₀) ^ 2 * Real.exp (-(P.k₁ * P.KM) * t) + P.eta ^ 2 := by
          field_simp [hs0_ne]

theorem IsStandardAssayTrajectory.one_sub_s_div_sub_p_div_le_eta
    (h : IsStandardAssayTrajectory P s c p) {t : ℝ} (ht : 0 ≤ t) :
    1 - s t / P.s₀ - p t / P.s₀ ≤ P.eta := by
  have hbd := (sQSSA_complex_energy_bound h.toIsMMTrajectory
    (by rw [h.s_zero]; exact P.s₀_pos.le) (by rw [h.c_zero]) (by rw [h.p_zero])
    (by rw [h.c_zero]; exact P.e₀_pos.le) (by simp [h.s_zero, h.c_zero, h.p_zero])).1 t ht
  have h0 : P.s₀ - s 0 - p 0 = 0 := by simp [h.s_zero, h.p_zero]
  have h1m : 1 - Real.exp (-P.k₁ * P.KM * t) ≤ 1 := by
    have := Real.exp_pos (-P.k₁ * P.KM * t); linarith
  rw [h0, zero_pow two_ne_zero, zero_mul, zero_add] at hbd
  have hsq : (P.s₀ - s t - p t) ^ 2 ≤ (P.s₀ * P.eta) ^ 2 := by
    nlinarith [sq_nonneg (P.s₀ * P.eta)]
  have habs : P.s₀ - s t - p t ≤ P.s₀ * P.eta :=
    (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (by positivity [P.s₀_pos, P.eta_pos])).mp
      (by simpa [sq_abs] using hsq))
  calc 1 - s t / P.s₀ - p t / P.s₀ = (P.s₀ - s t - p t) / P.s₀ := by
        field_simp [P.s₀_pos.ne']
    _ ≤ (P.s₀ * P.eta) / P.s₀ := div_le_div_of_nonneg_right habs P.s₀_pos.le
    _ = P.eta := by field_simp [P.s₀_pos.ne']

/-- **Standard QSSA nullcline-tracking energy bound** (Eq. (84), Eq. (86), and lines
1330, 1334, Section 4.3): along any `IsStandardAssayTrajectory`, let
$\mathcal{E}_c(t) = c(t) - \frac{e_0(s_0 - p(t))}{K_M + s_0 - p(t)}$. Then:
1. $\mathcal{E}_c(t)^2 \le \mathcal{E}_c(0)^2 e^{-k_1 K_M t} +
   \frac{1}{(k_1 K_M)^2}\bigl(\frac{k_1 e_0^2}{4} + \frac{e_0 k_2 \lambda}{K_M}\bigr)^2$
   Eq. (84);
2. In depletion time $\bar{T} = t / t_{\mathcal{D}}$ (`t = P.tD * Tbar`),
   $|c/e_0 - \mathrm{sQSSANullcline}(s_0 - p)/e_0| \le
   \mu e^{-\bar{T}/(2\varepsilon_{SS}\nu)} + \eta/4 + \nu\lambda/K_M$ Eq. (86);
3. If $s_0 < e_0$, the bound sharpens to $\mu e^{-\bar{T}/(2\varepsilon_{SS}\nu)} + \eta/4 +
   \nu \sigma$ with $\sigma < \eta$ (line 1330);
4. If $e_0 < s_0$, the bound sharpens to $\mu e^{-\bar{T}/(2\varepsilon_{SS}\nu)} + \frac{5}{4}\eta$
   with $\eta < \sigma$ (line 1334). -/
theorem IsStandardAssayTrajectory.sQSSA_nullcline_energy_bound
    (h : IsStandardAssayTrajectory P s c p) :
    (∀ t ≥ 0, (c t - P.sQSSANullcline (P.s₀ - p t)) ^ 2 ≤
        (c 0 - P.sQSSANullcline (P.s₀ - p 0)) ^ 2 * Real.exp (-P.k₁ * P.KM * t) +
          ((P.k₁ * P.e₀ ^ 2 / 4 + P.e₀ * P.k₂ * P.lam / P.KM) / (P.k₁ * P.KM)) ^ 2) ∧
      (∀ Tbar ≥ 0,
        |c (P.tD * Tbar) / P.e₀ - P.sQSSANullcline (P.s₀ - p (P.tD * Tbar)) / P.e₀| ≤
          P.mu * Real.exp (-Tbar / (2 * P.epsSS * P.nu)) +
            P.eta / 4 + P.nu * (P.lam / P.KM)) := by
  let g : ℝ → ℝ := fun u ↦ P.sQSSANullcline (P.s₀ - u)
  let Ec : ℝ → ℝ := fun t ↦ c t - g (p t)
  let Ec' : ℝ → ℝ := fun t ↦
    (P.k₁ * (P.e₀ - c t) * (P.s₀ - c t - p t) - P.k₁ * P.KM * c t) +
      (P.e₀ * P.KM / (P.KM + P.s₀ - p t) ^ 2) * (P.k₂ * c t)
  have hpc := h.isPCTrajectory
  have hEd : ∀ t ≥ 0, HasDerivAt Ec (Ec' t) t := fun t ht ↦ by
    have hpt := (h.nonneg_and_bounds ht).2.2.2.2.2.1
    have hden_pos : 0 < P.KM + P.s₀ - p t := by linarith [P.KM_pos]
    have hg_d : HasDerivAt g (-(P.e₀ * P.KM / (P.KM + P.s₀ - p t) ^ 2)) (p t) := by
      have heq_g : g = fun u ↦ (P.e₀ * (P.s₀ - u)) / (P.KM + P.s₀ - u) := by
        ext u; simp [g, P.sQSSANullcline_def]; ring_nf
      rw [heq_g]
      have hnum : HasDerivAt (fun u : ℝ ↦ P.e₀ * (P.s₀ - u)) (-P.e₀) (p t) := by
        have hs : HasDerivAt (fun u : ℝ ↦ P.s₀ - u) (-1) (p t) := by
          simpa using (hasDerivAt_const (p t) P.s₀).fun_sub (hasDerivAt_id (p t))
        exact (hs.const_mul P.e₀).congr_deriv (by ring)
      have hden : HasDerivAt (fun u : ℝ ↦ P.KM + P.s₀ - u) (-1) (p t) := by
        simpa using (hasDerivAt_const (p t) (P.KM + P.s₀)).fun_sub (hasDerivAt_id (p t))
      refine (hnum.div hden hden_pos.ne').congr_deriv ?_
      have hd := hden_pos.ne'
      field_simp
      ring
    have hcomp := hg_d.comp t (hpc.deriv_p t ht)
    exact ((hpc.deriv_c t ht).fun_sub hcomp).congr_deriv (by dsimp [Ec']; ring)
  have hα : 0 < P.k₁ * P.KM := mul_pos P.k₁_pos P.KM_pos
  let B : ℝ := P.k₁ * P.e₀ ^ 2 / 4 + P.e₀ * P.k₂ * P.lam / P.KM
  have hB_nn : 0 ≤ B := by positivity [P.k₁_pos, P.e₀_pos, P.k₂_pos, P.lam_pos, P.KM_pos]
  have hineq : ∀ t ≥ 0, Ec t * Ec' t ≤ -(P.k₁ * P.KM) * Ec t ^ 2 + B * |Ec t| := by
    intro t ht
    obtain ⟨_, hct, _, _, hce0, hpt, _⟩ := h.nonneg_and_bounds ht
    have hclam := h.c_le_lam ht
    have hden_pos : 0 < P.KM + P.s₀ - p t := by linarith [P.KM_pos]
    have hden_ne := hden_pos.ne'
    have hKM_le : P.KM ≤ P.KM + P.s₀ - p t := by linarith
    have hid : Ec' t = -P.k₁ * (P.KM + P.s₀ - p t) * Ec t +
        (P.k₁ * c t * (c t - P.e₀) + P.e₀ * P.KM * P.k₂ * c t / (P.KM + P.s₀ - p t) ^ 2) := by
      dsimp [Ec', Ec, g, P.sQSSANullcline_def]
      have hsub : P.KM + (P.s₀ - p t) = P.KM + P.s₀ - p t := by ring
      rw [hsub]
      field_simp
      ring
    have hquad_bd : |P.k₁ * c t * (c t - P.e₀)| ≤ P.k₁ * P.e₀ ^ 2 / 4 := by
      have hnonpos : P.k₁ * c t * (c t - P.e₀) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg P.k₁_pos.le hct) (sub_nonpos.mpr hce0)
      rw [abs_of_nonpos hnonpos]
      have hsq : 0 ≤ P.k₁ * (c t - P.e₀ / 2) ^ 2 := mul_nonneg P.k₁_pos.le (sq_nonneg _)
      linarith
    have hfrac_bd : |P.e₀ * P.KM * P.k₂ * c t / (P.KM + P.s₀ - p t) ^ 2| ≤
        P.e₀ * P.k₂ * P.lam / P.KM := by
      have hnn : 0 ≤ P.e₀ * P.KM * P.k₂ * c t / (P.KM + P.s₀ - p t) ^ 2 := by
        positivity [P.e₀_pos, P.KM_pos, P.k₂_pos]
      rw [abs_of_nonneg hnn]
      have hnum_le : P.e₀ * P.KM * P.k₂ * c t ≤ P.e₀ * P.KM * P.k₂ * P.lam :=
        mul_le_mul_of_nonneg_left hclam (by positivity [P.e₀_pos, P.KM_pos, P.k₂_pos])
      have hden_sq : P.KM ^ 2 ≤ (P.KM + P.s₀ - p t) ^ 2 :=
        pow_le_pow_left₀ P.KM_pos.le hKM_le 2
      calc P.e₀ * P.KM * P.k₂ * c t / (P.KM + P.s₀ - p t) ^ 2
          ≤ P.e₀ * P.KM * P.k₂ * P.lam / P.KM ^ 2 :=
              div_le_div₀ (by positivity [P.e₀_pos, P.KM_pos, P.k₂_pos, P.lam_pos])
                hnum_le (sq_pos_of_pos P.KM_pos) hden_sq
        _ = P.e₀ * P.k₂ * P.lam / P.KM := by field_simp [P.KM_pos.ne']
    have hpert : Ec t * (P.k₁ * c t * (c t - P.e₀) +
        P.e₀ * P.KM * P.k₂ * c t / (P.KM + P.s₀ - p t) ^ 2) ≤ B * |Ec t| := by
      calc Ec t * (P.k₁ * c t * (c t - P.e₀) +
              P.e₀ * P.KM * P.k₂ * c t / (P.KM + P.s₀ - p t) ^ 2)
          ≤ |Ec t * (P.k₁ * c t * (c t - P.e₀) +
              P.e₀ * P.KM * P.k₂ * c t / (P.KM + P.s₀ - p t) ^ 2)| := le_abs_self _
        _ = |Ec t| * |P.k₁ * c t * (c t - P.e₀) +
              P.e₀ * P.KM * P.k₂ * c t / (P.KM + P.s₀ - p t) ^ 2| := abs_mul _ _
        _ ≤ |Ec t| * B := mul_le_mul_of_nonneg_left
              ((abs_add_le _ _).trans (add_le_add hquad_bd hfrac_bd)) (abs_nonneg _)
        _ = B * |Ec t| := mul_comm _ _
    have hmain : Ec t * (-P.k₁ * (P.KM + P.s₀ - p t) * Ec t) ≤ -(P.k₁ * P.KM) * Ec t ^ 2 := by
      have hsp : 0 ≤ P.k₁ * (P.s₀ - p t) * Ec t ^ 2 := by positivity [P.k₁_pos, sub_nonneg.mpr hpt]
      linarith
    rw [hid, mul_add]
    exact add_le_add hmain hpert
  refine ⟨fun t ht ↦ ?_, fun Tbar hT ↦ ?_⟩
  · have hraw := energy_sq_bound_of_deriv hα hEd hineq ht
    have h1m : 1 - Real.exp (-(P.k₁ * P.KM) * t) ≤ 1 := by
      have := Real.exp_pos (-(P.k₁ * P.KM) * t); linarith
    have hraw1 : Ec t ^ 2 ≤ Ec 0 ^ 2 * Real.exp (-(P.k₁ * P.KM) * t) + (B / (P.k₁ * P.KM)) ^ 2 := by
      nlinarith [sq_nonneg (B / (P.k₁ * P.KM))]
    have hneg : -(P.k₁ * P.KM) * t = -P.k₁ * P.KM * t := by ring
    rwa [hneg] at hraw1
  · have ht : 0 ≤ P.tD * Tbar := mul_nonneg P.tD_pos.le hT
    have habs := abs_energy_bound_of_deriv hα hB_nn hEd hineq ht
    have hEc0 : |Ec 0| / P.e₀ = P.mu := by
      have hg0 : g (p 0) = P.e₀ * P.s₀ / (P.KM + P.s₀) := by
        simp [g, P.sQSSANullcline_def, h.p_zero]
      have h0 : Ec 0 = -(P.e₀ * P.s₀ / (P.KM + P.s₀)) := by
        dsimp [Ec]; rw [h.c_zero, hg0, zero_sub]
      have hnn : 0 ≤ P.e₀ * P.s₀ / (P.KM + P.s₀) := by
        positivity [P.e₀_pos, P.s₀_pos, P.KM_add_s₀_pos]
      rw [h0, abs_neg, abs_of_nonneg hnn, P.mu_eq_div]
      field_simp [P.e₀_pos.ne', P.KM_add_s₀_pos.ne']
    have hB_eq : B / (P.k₁ * P.KM) / P.e₀ = P.eta / 4 + P.nu * (P.lam / P.KM) := by
      dsimp [B]
      rw [P.eta_def, P.nu_def, ← P.k₁_mul_KM]
      field_simp [P.k₁_pos.ne', P.KM_pos.ne', P.e₀_pos.ne']
    have hexp_eq : -(P.k₁ * P.KM) * (P.tD * Tbar) / 2 = -Tbar / (2 * P.epsSS * P.nu) := by
      rw [P.tD_def, P.epsSS_def, P.nu_def, P.Vmax_def, ← P.k₁_mul_KM]
      field_simp [P.k₁_pos.ne', P.KM_pos.ne', P.e₀_pos.ne', P.k₂_pos.ne', P.KM_add_s₀_pos.ne']
    have hdiv : |c (P.tD * Tbar) / P.e₀ - P.sQSSANullcline (P.s₀ - p (P.tD * Tbar)) / P.e₀| =
        |Ec (P.tD * Tbar)| / P.e₀ := by
      dsimp [Ec, g]
      rw [← sub_div, abs_div, abs_of_pos P.e₀_pos]
    rw [hdiv]
    calc |Ec (P.tD * Tbar)| / P.e₀
        ≤ (|Ec 0| * Real.exp (-(P.k₁ * P.KM) * (P.tD * Tbar) / 2) + B / (P.k₁ * P.KM)) / P.e₀ :=
            div_le_div_of_nonneg_right habs P.e₀_pos.le
      _ = (|Ec 0| / P.e₀) * Real.exp (-(P.k₁ * P.KM) * (P.tD * Tbar) / 2) +
            B / (P.k₁ * P.KM) / P.e₀ := by ring
      _ = P.mu * Real.exp (-Tbar / (2 * P.epsSS * P.nu)) +
            P.eta / 4 + P.nu * (P.lam / P.KM) := by rw [hEc0, hB_eq, hexp_eq]; ring

theorem IsStandardAssayTrajectory.sQSSA_nullcline_energy_bound_of_lt
    (h : IsStandardAssayTrajectory P s c p) (hlt : P.s₀ < P.e₀) {Tbar : ℝ} (hT : 0 ≤ Tbar) :
    |c (P.tD * Tbar) / P.e₀ - P.sQSSANullcline (P.s₀ - p (P.tD * Tbar)) / P.e₀| ≤
      P.mu * Real.exp (-Tbar / (2 * P.epsSS * P.nu)) + P.eta / 4 + P.nu * P.sigma ∧
      P.sigma < P.eta := by
  have hbase := h.sQSSA_nullcline_energy_bound.2 Tbar hT
  have hle : P.lam / P.KM ≤ P.sigma := by
    rw [P.sigma_def]
    exact div_le_div_of_nonneg_right P.lam_lt_s0.le P.KM_pos.le
  have hnu : P.nu * (P.lam / P.KM) ≤ P.nu * P.sigma :=
    mul_le_mul_of_nonneg_left hle P.nu_pos.le
  have hsig : P.sigma < P.eta := by
    rw [P.sigma_def, P.eta_def]
    exact div_lt_div_of_pos_right hlt P.KM_pos
  exact ⟨by linarith, hsig⟩

theorem IsStandardAssayTrajectory.sQSSA_nullcline_energy_bound_of_gt
    (h : IsStandardAssayTrajectory P s c p) (hgt : P.e₀ < P.s₀) {Tbar : ℝ} (hT : 0 ≤ Tbar) :
    |c (P.tD * Tbar) / P.e₀ - P.sQSSANullcline (P.s₀ - p (P.tD * Tbar)) / P.e₀| ≤
      P.mu * Real.exp (-Tbar / (2 * P.epsSS * P.nu)) + (5 / 4 : ℝ) * P.eta ∧
      P.eta < P.sigma := by
  have hbase := h.sQSSA_nullcline_energy_bound.2 Tbar hT
  have hle : P.lam / P.KM ≤ P.eta := by
    rw [P.eta_def]
    exact div_le_div_of_nonneg_right P.lam_lt_e0.le P.KM_pos.le
  have hnu : P.nu * (P.lam / P.KM) ≤ 1 * P.eta :=
    mul_le_mul P.nu_le_one hle (div_nonneg P.lam_pos.le P.KM_pos.le) zero_le_one
  have heta : P.eta < P.sigma := by
    rw [P.eta_def, P.sigma_def]
    exact div_lt_div_of_pos_right hgt P.KM_pos
  exact ⟨by linarith, heta⟩

end StandardQSSAEnergy

/-! ### 3. Reverse QSSA Substrate Energy Bounds (Section 5.3) -/

section ReverseQSSAEnergy

variable {P : MMParams} {s c p : ℝ → ℝ}

/-- **Reverse QSSA substrate dissipation energy bound** (Eq. (105), Eq. (106), and
line 1541, Section 5.3): along any `IsStandardAssayTrajectory`,
1. $s(t) \le s_0 e^{-k_1 (e_0 - \lambda) t / 2} + \frac{k_{-1} \lambda}{k_1 (e_0 - \lambda)}$
   Eq. (105);
2. In slow time $\tilde{T} = k_2 t$, $\bar{s}(\tilde{T}) = s(\tilde{T}/k_2)/s_0$ satisfies
   $\bar{s}(\tilde{T}) \le e^{-\tilde{T}/(2\underline{\varepsilon}\nu)} +
   \tilde{\varepsilon} (\lambda / s_0) \le e^{-\tilde{T}/(2\underline{\varepsilon}\nu)} +
   \tilde{\varepsilon} \le e^{-\tilde{T}/(2\underline{\varepsilon})} + \underline{\varepsilon}$
   (Eq. (106) & line 1541). -/
theorem IsStandardAssayTrajectory.rQSSA_substrate_energy_bound
    (h : IsStandardAssayTrajectory P s c p) :
    (∀ t ≥ 0, s t ≤ P.s₀ * Real.exp (-P.k₁ * (P.e₀ - P.lam) * t / 2) +
        P.km₁ * P.lam / (P.k₁ * (P.e₀ - P.lam))) ∧
      (∀ Ttilde ≥ 0,
        s (Ttilde / P.k₂) / P.s₀ ≤
          Real.exp (-Ttilde / (2 * P.epsBar * P.nu)) + P.epsTilde * (P.lam / P.s₀) ∧
        s (Ttilde / P.k₂) / P.s₀ ≤
          Real.exp (-Ttilde / (2 * P.epsBar * P.nu)) + P.epsTilde ∧
        s (Ttilde / P.k₂) / P.s₀ ≤
          Real.exp (-Ttilde / (2 * P.epsBar)) + P.epsBar) := by
  let E' : ℝ → ℝ := fun t ↦ -P.k₁ * (P.e₀ - c t) * s t + P.km₁ * c t
  have hα : 0 < P.k₁ * (P.e₀ - P.lam) := mul_pos P.k₁_pos P.e0_sub_lam_pos
  have hβ : 0 ≤ P.km₁ * P.lam := mul_nonneg P.km₁_nonneg P.lam_pos.le
  have hineq : ∀ t ≥ 0, s t * E' t ≤ -(P.k₁ * (P.e₀ - P.lam)) * s t ^ 2 +
      (P.km₁ * P.lam) * |s t| := by
    intro t ht
    have hsnn := (h.nonneg_and_bounds ht).1
    have hcnn := (h.nonneg_and_bounds ht).2.1
    have hclam := h.c_le_lam ht
    rw [abs_of_nonneg hsnn]
    have h1 : -P.k₁ * (P.e₀ - c t) * s t ^ 2 ≤ -P.k₁ * (P.e₀ - P.lam) * s t ^ 2 := by
      have hd : 0 ≤ P.k₁ * (P.lam - c t) * s t ^ 2 :=
        mul_nonneg (mul_nonneg P.k₁_pos.le (sub_nonneg.mpr hclam)) (sq_nonneg _)
      linarith
    have h2 : P.km₁ * c t * s t ≤ P.km₁ * P.lam * s t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hclam P.km₁_nonneg) hsnn
    have hexp : s t * E' t = -P.k₁ * (P.e₀ - c t) * s t ^ 2 + P.km₁ * c t * s t := by
      dsimp [E']; ring
    rw [hexp]
    linarith
  have hdim : ∀ t ≥ 0, s t ≤ P.s₀ * Real.exp (-P.k₁ * (P.e₀ - P.lam) * t / 2) +
      P.km₁ * P.lam / (P.k₁ * (P.e₀ - P.lam)) := fun t ht ↦ by
    have habs := abs_energy_bound_of_deriv hα hβ h.deriv_s hineq ht
    have hs_nn := (h.nonneg_and_bounds ht).1
    have hs0_nn : |s 0| = P.s₀ := by rw [h.s_zero, abs_of_pos P.s₀_pos]
    rw [abs_of_nonneg hs_nn, hs0_nn] at habs
    have hneg : -(P.k₁ * (P.e₀ - P.lam)) * t / 2 = -P.k₁ * (P.e₀ - P.lam) * t / 2 := by ring
    rwa [hneg] at habs
  refine ⟨hdim, fun Ttilde hT ↦ ?_⟩
  have ht : 0 ≤ Ttilde / P.k₂ := div_nonneg hT P.k₂_pos.le
  have hbd := hdim (Ttilde / P.k₂) ht
  have hexp_eq : -P.k₁ * (P.e₀ - P.lam) * (Ttilde / P.k₂) / 2 =
      -Ttilde / (2 * P.epsBar * P.nu) := by
    rw [P.epsBar_def, P.nu_def, ← P.k₁_mul_KM]
    field_simp [P.k₁_pos.ne', P.k₂_pos.ne', P.e0_sub_lam_pos.ne', P.KM_pos.ne']
  have hterm_eq : P.km₁ * P.lam / (P.k₁ * (P.e₀ - P.lam)) / P.s₀ =
      P.epsTilde * (P.lam / P.s₀) := by
    rw [P.epsTilde_def, P.KS_def]
    field_simp [P.k₁_pos.ne', P.e0_sub_lam_pos.ne', P.s₀_pos.ne']
  have hb1 : s (Ttilde / P.k₂) / P.s₀ ≤
      Real.exp (-Ttilde / (2 * P.epsBar * P.nu)) + P.epsTilde * (P.lam / P.s₀) := by
    have := div_le_div_of_nonneg_right hbd P.s₀_pos.le
    calc s (Ttilde / P.k₂) / P.s₀
        ≤ (P.s₀ * Real.exp (-P.k₁ * (P.e₀ - P.lam) * (Ttilde / P.k₂) / 2) +
            P.km₁ * P.lam / (P.k₁ * (P.e₀ - P.lam))) / P.s₀ := this
      _ = Real.exp (-P.k₁ * (P.e₀ - P.lam) * (Ttilde / P.k₂) / 2) +
            P.km₁ * P.lam / (P.k₁ * (P.e₀ - P.lam)) / P.s₀ := by
              field_simp [P.s₀_pos.ne']
      _ = Real.exp (-Ttilde / (2 * P.epsBar * P.nu)) + P.epsTilde * (P.lam / P.s₀) := by
            rw [hexp_eq, hterm_eq]
  have hb2 : s (Ttilde / P.k₂) / P.s₀ ≤
      Real.exp (-Ttilde / (2 * P.epsBar * P.nu)) + P.epsTilde := by
    have hlam_le : P.lam / P.s₀ ≤ 1 := (div_le_one P.s₀_pos).mpr P.lam_lt_s0.le
    have h1 : P.epsTilde * (P.lam / P.s₀) ≤ P.epsTilde := by
      simpa using mul_le_mul_of_nonneg_left hlam_le P.epsTilde_nonneg
    linarith
  have hb3 : s (Ttilde / P.k₂) / P.s₀ ≤
      Real.exp (-Ttilde / (2 * P.epsBar)) + P.epsBar := by
    have hexp_le : Real.exp (-Ttilde / (2 * P.epsBar * P.nu)) ≤
        Real.exp (-Ttilde / (2 * P.epsBar)) := by
      refine Real.exp_le_exp.mpr ?_
      have hpos : 0 < 2 * P.epsBar := by positivity [P.epsBar_pos]
      have hpos_nu : 0 < 2 * P.epsBar * P.nu := by positivity [P.epsBar_pos, P.nu_pos]
      have hdiv_le : Ttilde / (2 * P.epsBar) ≤ Ttilde / (2 * P.epsBar * P.nu) := by
        have hmul : 2 * P.epsBar * P.nu ≤ 2 * P.epsBar := by
          simpa using mul_le_mul_of_nonneg_left P.nu_le_one hpos.le
        exact div_le_div_of_nonneg_left hT hpos_nu hmul
      simpa [neg_div] using neg_le_neg hdiv_le
    linarith [P.epsTilde_le_epsBar]
  exact ⟨hb1, hb2, hb3⟩

end ReverseQSSAEnergy

/-! ### 4. Total QSSA, Reverse-QSSA Nullcline, and Tightened Energy Bounds (Sections 5.3 & 6) -/

section TotalQSSAEnergy

variable {P : MMParams} {s c p : ℝ → ℝ}

/-- Strict antitonicity of the upper nullcline root $h^+(p)$ (Section 6.2, line 1670). -/
theorem MMParams.hasDerivAt_hPlus (P : MMParams) (p : ℝ) :
    HasDerivAt P.hPlus
      ((-1 + (-2 * (P.e₀ + P.KM + P.s₀ - p) + 4 * P.e₀) /
        (2 * Real.sqrt (P.nullclineDisc p))) / 2) p := by
  have hsqrt := (P.hasDerivAt_nullclineDisc p).sqrt (P.nullclineDisc_pos p).ne'
  have hlin : HasDerivAt (fun q : ℝ ↦ P.e₀ + P.KM + P.s₀ - q) (-1) p := by
    simpa using (hasDerivAt_const p (P.e₀ + P.KM + P.s₀)).fun_sub (hasDerivAt_id p)
  exact ((hlin.fun_add hsqrt).div_const 2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

theorem MMParams.deriv_hPlus_neg (P : MMParams) (p : ℝ) : deriv P.hPlus p < 0 := by
  rw [(P.hasDerivAt_hPlus p).deriv]
  have hd_pos := P.nullclineDisc_pos p
  have hs_pos : 0 < Real.sqrt (P.nullclineDisc p) := Real.sqrt_pos.mpr hd_pos
  have hlt : P.e₀ - (P.s₀ - p) - P.KM < Real.sqrt (P.nullclineDisc p) := by
    rcases le_or_gt 0 (P.e₀ - (P.s₀ - p) - P.KM) with hnn | hneg
    · rw [← Real.sqrt_sq hnn]
      refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
      rw [P.nullclineDisc_eq_sq_add_four_e₀_KM]
      have h4 : 0 < 4 * P.e₀ * P.KM := by positivity [P.e₀_pos, P.KM_pos]
      linarith
    · exact hneg.trans_le hs_pos.le
  have hnum_eq : (-2 * (P.e₀ + P.KM + P.s₀ - p) + 4 * P.e₀) /
      (2 * Real.sqrt (P.nullclineDisc p)) =
      (P.e₀ - (P.s₀ - p) - P.KM) / Real.sqrt (P.nullclineDisc p) := by
    field_simp [hs_pos.ne']
    ring
  rw [hnum_eq]
  have hdiv : (P.e₀ - (P.s₀ - p) - P.KM) / Real.sqrt (P.nullclineDisc p) < 1 :=
    (div_lt_one hs_pos).mpr hlt
  linarith

theorem MMParams.strictAnti_hPlus (P : MMParams) : StrictAnti P.hPlus :=
  strictAnti_of_deriv_neg P.deriv_hPlus_neg

/-- Helper converting a uniform contractivity bound $c(t) - h^+(p(t)) \le -\kappa_0$
($\kappa_0 > 0$) into the energy bound for $\mathcal{E}(t) = c(t) - h^-(p(t))$. -/
private theorem tQSSA_energy_of_upper_gap (h : IsStandardAssayTrajectory P s c p)
    {κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hgap : ∀ t ≥ 0, c t - P.hPlus (p t) ≤ -κ₀) {t : ℝ} (ht : 0 ≤ t) :
    |c t - P.hMinus (p t)| ≤
      P.lam * Real.exp (-P.k₁ * κ₀ * t / 2) +
        (P.e₀ / (P.KM + P.e₀)) * (P.k₂ * P.lam) / (P.k₁ * κ₀) := by
  let E : ℝ → ℝ := fun u ↦ c u - P.hMinus (p u)
  let E' : ℝ → ℝ := fun u ↦
    P.k₁ * (E u) * (c u - P.hPlus (p u)) - deriv P.hMinus (p u) * (P.k₂ * c u)
  have hpc := h.isPCTrajectory
  have hEd : ∀ u ≥ 0, HasDerivAt E (E' u) u := fun u hu ↦ by
    have hd_h : HasDerivAt P.hMinus (deriv P.hMinus (p u)) (p u) := by
      rw [(P.hasDerivAt_hMinus (p u)).deriv]
      exact P.hasDerivAt_hMinus (p u)
    have hd_comp := hd_h.comp u (hpc.deriv_p u hu)
    have hc_d := (hpc.deriv_c u hu).congr_deriv (P.cQuad_eq_factored (p u) (c u))
    exact (hc_d.fun_sub hd_comp).congr_deriv (by dsimp [E, E'])
  have hα : 0 < P.k₁ * κ₀ := mul_pos P.k₁_pos hκ₀
  have hβ : 0 ≤ (P.e₀ / (P.KM + P.e₀)) * (P.k₂ * P.lam) := by
    positivity [P.e₀_pos, P.KM_pos, P.k₂_pos, P.lam_pos]
  have hineq : ∀ u ≥ 0, E u * E' u ≤ -(P.k₁ * κ₀) * E u ^ 2 +
      ((P.e₀ / (P.KM + P.e₀)) * (P.k₂ * P.lam)) * |E u| := fun u hu ↦ by
    have hpt := (h.nonneg_and_bounds hu).2.2.2.2.2.1
    have hcu_nn := (h.nonneg_and_bounds hu).2.1
    have hcu_lam := h.c_le_lam hu
    have hderiv_bd := P.abs_deriv_hMinus_le_of_le_s₀ hpt
    have hgap_u := hgap u hu
    have h1 : E u * (P.k₁ * E u * (c u - P.hPlus (p u))) ≤ -(P.k₁ * κ₀) * E u ^ 2 := by
      have hterm : P.k₁ * (c u - P.hPlus (p u)) ≤ -(P.k₁ * κ₀) := by nlinarith [P.k₁_pos]
      have hsq := mul_le_mul_of_nonneg_right hterm (sq_nonneg (E u))
      linarith
    have h2 : -(E u * (deriv P.hMinus (p u) * (P.k₂ * c u))) ≤
        ((P.e₀ / (P.KM + P.e₀)) * (P.k₂ * P.lam)) * |E u| := by
      have hdp_bd : |deriv P.hMinus (p u) * (P.k₂ * c u)| ≤
          (P.e₀ / (P.KM + P.e₀)) * (P.k₂ * P.lam) := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg P.k₂_pos.le hcu_nn)]
        exact mul_le_mul hderiv_bd (mul_le_mul_of_nonneg_left hcu_lam P.k₂_pos.le)
          (mul_nonneg P.k₂_pos.le hcu_nn) (by positivity [P.e₀_pos, P.KM_pos])
      calc -(E u * (deriv P.hMinus (p u) * (P.k₂ * c u)))
          ≤ |E u * (deriv P.hMinus (p u) * (P.k₂ * c u))| := neg_le_abs _
        _ = |E u| * |deriv P.hMinus (p u) * (P.k₂ * c u)| := abs_mul _ _
        _ ≤ |E u| * ((P.e₀ / (P.KM + P.e₀)) * (P.k₂ * P.lam)) :=
            mul_le_mul_of_nonneg_left hdp_bd (abs_nonneg _)
        _ = ((P.e₀ / (P.KM + P.e₀)) * (P.k₂ * P.lam)) * |E u| := mul_comm _ _
    have hsplit : E u * E' u =
        E u * (P.k₁ * E u * (c u - P.hPlus (p u))) -
          E u * (deriv P.hMinus (p u) * (P.k₂ * c u)) := by
      dsimp [E']; ring
    rw [hsplit]
    linarith
  have habs := abs_energy_bound_of_deriv hα hβ hEd hineq ht
  have hE0 : |E 0| = P.lam := by
    dsimp [E]
    rw [h.c_zero, h.p_zero, P.hMinus_zero, zero_sub, abs_neg, abs_of_pos P.lam_pos]
  have hneg : -(P.k₁ * κ₀) * t / 2 = -P.k₁ * κ₀ * t / 2 := by ring
  simpa [E, hE0, hneg] using habs

/-- **Global tQSSA and rQSSA nullcline energy bounds** (Eq. (A.35), Eq. (114),
Eqs. (110)--(112), and lines 1650, 1969): along any
`IsStandardAssayTrajectory`,
1. $|c(t) - h^-(p(t))| \le \lambda e^{-\zeta_T t / 2} + \lambda \varepsilon_L$ (Eq. (A.35),
   Eq. (110));
2. In rQSSA slow time $\tilde{T} = k_2 t$,
   $|\underline{c}(\tilde{T}) - \bar{c}_0(\bar{p}(\tilde{T}))| \le
   e^{-\tilde{T}/(2\underline{\varepsilon}\nu)} +
   \frac{\eta\nu\underline{\varepsilon}}{(1+\eta)(1+\underline{\varepsilon})} \le
   e^{-\tilde{T}/(2\underline{\varepsilon})} + \underline{\varepsilon}$
   (Eq. (111), Eq. (112));
3. In Segel depletion time $\bar{T} = t / t_{\mathcal{D}}$,
   $|\underline{c}(\bar{T}) - \bar{c}_0(\bar{p}(\bar{T}))| \le
   e^{-\bar{T}/(2\varepsilon_{SS})} + \eta$ (line 1969);
4. In Tzafriri time $T_z = t / t_P$,
   $|\underline{c}(T_z) - \bar{c}_0(\bar{p}(T_z))| \le e^{-T_z/(2\varepsilon_D)} + \varepsilon_L$
   Eq. (114);
5. $\limsup_{t \to \infty} (c(t) - h^-(p(t)))^2 \le \lambda^2 \varepsilon_L^2$ (line 1650). -/
theorem IsStandardAssayTrajectory.tQSSA_nullcline_energy_bound
    (h : IsStandardAssayTrajectory P s c p) :
    (∀ t ≥ 0, |c t - P.hMinus (p t)| ≤
        P.lam * Real.exp (-t * P.zetaT / 2) + P.lam * P.epsL) ∧
      (∀ Ttilde ≥ 0,
        |c (Ttilde / P.k₂) / P.lam - P.c0Bar (p (Ttilde / P.k₂) / P.s₀)| ≤
          Real.exp (-Ttilde / (2 * P.epsBar * P.nu)) +
            P.eta * P.nu * P.epsBar / ((1 + P.eta) * (1 + P.epsBar)) ∧
        |c (Ttilde / P.k₂) / P.lam - P.c0Bar (p (Ttilde / P.k₂) / P.s₀)| ≤
          Real.exp (-Ttilde / (2 * P.epsBar)) + P.epsBar) ∧
      (∀ Tbar ≥ 0,
        |c (P.tD * Tbar) / P.lam - P.c0Bar (p (P.tD * Tbar) / P.s₀)| ≤
          Real.exp (-Tbar / (2 * P.epsSS)) + P.eta) ∧
      (∀ Tz ≥ 0,
        |c (P.tP * Tz) / P.lam - P.c0Bar (p (P.tP * Tz) / P.s₀)| ≤
          Real.exp (-Tz / (2 * P.epsD)) + P.epsL) ∧
      Filter.limsup (fun t ↦ (c t - P.hMinus (p t)) ^ 2) Filter.atTop ≤
        (P.lam * P.epsL) ^ 2 := by
  have hκ₀ : 0 < P.e₀ + P.KM - P.lam := by linarith [P.e0_sub_lam_pos, P.KM_pos]
  have hgap : ∀ t ≥ 0, c t - P.hPlus (p t) ≤ -(P.e₀ + P.KM - P.lam) := fun t ht ↦ by
    have hsum := h.s_add_c_add_p ht
    have hsnn := (h.nonneg_and_bounds ht).1
    have hpnn := (h.nonneg_and_bounds ht).2.2.1
    have hvieta := P.hMinus_add_hPlus (p t)
    have hhm_le := P.hMinus_le_lam_of_nonneg hpnn
    linarith
  have hterm : (P.e₀ / (P.KM + P.e₀)) * (P.k₂ * P.lam) / (P.k₁ * (P.e₀ + P.KM - P.lam)) =
      P.lam * P.epsL := by
    rw [P.epsL_def, P.eta_div_one_add_eta, ← P.nu_eq_one_div_one_add_kappa, P.nu_def,
      P.epsBar_div_one_add_epsBar, ← P.k₁_mul_KM]
    have hden1 : P.KM + P.e₀ ≠ 0 := (add_pos P.KM_pos P.e₀_pos).ne'
    have hden2 : P.e₀ - P.lam + P.KM ≠ 0 := (add_pos P.e0_sub_lam_pos P.KM_pos).ne'
    have hden3 : P.e₀ + P.KM - P.lam ≠ 0 := hκ₀.ne'
    have hid : P.e₀ + P.KM - P.lam = P.e₀ - P.lam + P.KM := by ring
    rw [hid]
    field_simp [P.k₁_pos.ne', P.KM_pos.ne', hden1, hden2]
  have hdim : ∀ t ≥ 0, |c t - P.hMinus (p t)| ≤
      P.lam * Real.exp (-t * P.zetaT / 2) + P.lam * P.epsL := fun t ht ↦ by
    have hb := tQSSA_energy_of_upper_gap h hκ₀ hgap ht
    have hzeta : -P.k₁ * (P.e₀ + P.KM - P.lam) * t / 2 = -t * P.zetaT / 2 := by
      rw [P.zetaT_def]; ring
    rwa [hterm, hzeta] at hb
  refine ⟨hdim, fun Ttilde hT ↦ ?_, fun Tbar hTbar ↦ ?_, fun Tz hTz ↦ ?_, ?_⟩
  · have ht : 0 ≤ Ttilde / P.k₂ := div_nonneg hT P.k₂_pos.le
    have hb := div_le_div_of_nonneg_right (hdim (Ttilde / P.k₂) ht) P.lam_pos.le
    have hdiv_lhs : |c (Ttilde / P.k₂) / P.lam - P.c0Bar (p (Ttilde / P.k₂) / P.s₀)| =
        |c (Ttilde / P.k₂) - P.hMinus (p (Ttilde / P.k₂))| / P.lam := by
      rw [P.c0Bar_def, mul_div_cancel₀ _ P.s₀_pos.ne', ← sub_div, abs_div, abs_of_pos P.lam_pos]
    have hexp_le_bar : Real.exp (-(Ttilde / P.k₂) * P.zetaT / 2) ≤
        Real.exp (-Ttilde / (2 * P.epsBar * P.nu)) := by
      refine Real.exp_le_exp.mpr ?_
      have heq_bar : (Ttilde / P.k₂) * P.zetaT / 2 =
          Ttilde / (2 * (P.epsBar / (1 + P.epsBar)) * P.nu) := by
        rw [P.zetaT_def, P.epsBar_div_one_add_epsBar, P.nu_def, ← P.k₁_mul_KM]
        have hden : P.e₀ - P.lam + P.KM ≠ 0 := (add_pos P.e0_sub_lam_pos P.KM_pos).ne'
        field_simp [P.k₁_pos.ne', P.k₂_pos.ne', P.KM_pos.ne', hden]
      have hsub_le : Ttilde / (2 * P.epsBar * P.nu) ≤
          Ttilde / (2 * (P.epsBar / (1 + P.epsBar)) * P.nu) := by
        have hpos1 : 0 < 2 * (P.epsBar / (1 + P.epsBar)) * P.nu := by
          positivity [P.epsBar_pos, P.nu_pos]
        have heps_le : P.epsBar / (1 + P.epsBar) ≤ P.epsBar :=
          div_le_self P.epsBar_pos.le (by linarith [P.epsBar_pos])
        have hmul : 2 * (P.epsBar / (1 + P.epsBar)) * P.nu ≤ 2 * P.epsBar * P.nu := by
          nlinarith [P.nu_pos]
        exact div_le_div_of_nonneg_left hT hpos1 hmul
      have hneg1 : -(Ttilde / P.k₂) * P.zetaT / 2 = -((Ttilde / P.k₂) * P.zetaT / 2) := by ring
      have hneg2 : -Ttilde / (2 * P.epsBar * P.nu) = -(Ttilde / (2 * P.epsBar * P.nu)) := by ring
      rw [hneg1, hneg2, heq_bar]
      exact neg_le_neg hsub_le
    have hepsL_eq : P.epsL =
        P.eta * P.nu * P.epsBar / ((1 + P.eta) * (1 + P.epsBar)) := by
      rw [P.epsL_def, ← P.nu_eq_one_div_one_add_kappa]
      have h1 : 1 + P.eta ≠ 0 := (by positivity [P.eta_pos])
      have h2 : 1 + P.epsBar ≠ 0 := (by positivity [P.epsBar_pos])
      field_simp
    have hb1 : |c (Ttilde / P.k₂) / P.lam - P.c0Bar (p (Ttilde / P.k₂) / P.s₀)| ≤
        Real.exp (-Ttilde / (2 * P.epsBar * P.nu)) +
          P.eta * P.nu * P.epsBar / ((1 + P.eta) * (1 + P.epsBar)) := by
      rw [hdiv_lhs]
      calc |c (Ttilde / P.k₂) - P.hMinus (p (Ttilde / P.k₂))| / P.lam
          ≤ (P.lam * Real.exp (-(Ttilde / P.k₂) * P.zetaT / 2) + P.lam * P.epsL) / P.lam := hb
        _ = Real.exp (-(Ttilde / P.k₂) * P.zetaT / 2) + P.epsL := by
              field_simp [P.lam_pos.ne']
        _ ≤ Real.exp (-Ttilde / (2 * P.epsBar * P.nu)) +
              P.eta * P.nu * P.epsBar / ((1 + P.eta) * (1 + P.epsBar)) := by
              rw [hepsL_eq]; linarith
    have hb2 : |c (Ttilde / P.k₂) / P.lam - P.c0Bar (p (Ttilde / P.k₂) / P.s₀)| ≤
        Real.exp (-Ttilde / (2 * P.epsBar)) + P.epsBar := by
      have hexp_le : Real.exp (-Ttilde / (2 * P.epsBar * P.nu)) ≤
          Real.exp (-Ttilde / (2 * P.epsBar)) := by
        refine Real.exp_le_exp.mpr ?_
        have hpos : 0 < 2 * P.epsBar := by positivity [P.epsBar_pos]
        have hpos_nu : 0 < 2 * P.epsBar * P.nu := by positivity [P.epsBar_pos, P.nu_pos]
        have hdiv_le : Ttilde / (2 * P.epsBar) ≤ Ttilde / (2 * P.epsBar * P.nu) := by
          have hmul : 2 * P.epsBar * P.nu ≤ 2 * P.epsBar := by
            simpa using mul_le_mul_of_nonneg_left P.nu_le_one hpos.le
          exact div_le_div_of_nonneg_left hT hpos_nu hmul
        simpa [neg_div] using neg_le_neg hdiv_le
      linarith [P.epsL_le_epsBar]
    exact ⟨hb1, hb2⟩
  · have ht : 0 ≤ P.tD * Tbar := mul_nonneg P.tD_pos.le hTbar
    have hb := div_le_div_of_nonneg_right (hdim (P.tD * Tbar) ht) P.lam_pos.le
    have hdiv_lhs : |c (P.tD * Tbar) / P.lam - P.c0Bar (p (P.tD * Tbar) / P.s₀)| =
        |c (P.tD * Tbar) - P.hMinus (p (P.tD * Tbar))| / P.lam := by
      rw [P.c0Bar_def, mul_div_cancel₀ _ P.s₀_pos.ne', ← sub_div, abs_div, abs_of_pos P.lam_pos]
    have hexp_le : Real.exp (-(P.tD * Tbar) * P.zetaT / 2) ≤
        Real.exp (-Tbar / (2 * P.epsSS)) := by
      refine Real.exp_le_exp.mpr ?_
      have hzeta_ge : P.k₂ ≤ P.zetaT := by
        rw [P.zetaT_def]
        have hk1_km : P.km₁ + P.k₂ = P.k₁ * P.KM := P.k₁_mul_KM.symm
        have he_lam : 0 < P.e₀ - P.lam := P.e0_sub_lam_pos
        nlinarith [P.k₁_pos, P.km₁_nonneg]
      have hrate : 1 ≤ P.zetaT / P.k₂ := (one_le_div P.k₂_pos).mpr hzeta_ge
      have hbase : 0 ≤ Tbar / (2 * P.epsSS) := div_nonneg hTbar (by positivity [P.epsSS_pos])
      have hcomp : Tbar / (2 * P.epsSS) ≤ (P.tD * Tbar) * P.zetaT / 2 := by
        calc Tbar / (2 * P.epsSS)
            = (Tbar / (2 * P.epsSS)) * 1 := (mul_one _).symm
          _ ≤ (Tbar / (2 * P.epsSS)) * (P.zetaT / P.k₂) := mul_le_mul_of_nonneg_left hrate hbase
          _ = (P.tD * Tbar) * P.zetaT / 2 := by
                rw [P.tD_def, P.Vmax_def, P.epsSS_def]
                field_simp [P.k₂_pos.ne', P.e₀_pos.ne', (add_pos P.KM_pos P.s₀_pos).ne']
      calc -(P.tD * Tbar) * P.zetaT / 2
          = -((P.tD * Tbar) * P.zetaT / 2) := by ring
        _ ≤ -(Tbar / (2 * P.epsSS)) := neg_le_neg hcomp
        _ = -Tbar / (2 * P.epsSS) := by ring
    rw [hdiv_lhs]
    calc |c (P.tD * Tbar) - P.hMinus (p (P.tD * Tbar))| / P.lam
        ≤ (P.lam * Real.exp (-(P.tD * Tbar) * P.zetaT / 2) + P.lam * P.epsL) / P.lam := hb
      _ = Real.exp (-(P.tD * Tbar) * P.zetaT / 2) + P.epsL := by field_simp [P.lam_pos.ne']
      _ ≤ Real.exp (-Tbar / (2 * P.epsSS)) + P.eta := by linarith [P.epsL_le_eta]
  · have ht : 0 ≤ P.tP * Tz := mul_nonneg P.tP_pos.le hTz
    have hb := div_le_div_of_nonneg_right (hdim (P.tP * Tz) ht) P.lam_pos.le
    have hdiv_lhs : |c (P.tP * Tz) / P.lam - P.c0Bar (p (P.tP * Tz) / P.s₀)| =
        |c (P.tP * Tz) - P.hMinus (p (P.tP * Tz))| / P.lam := by
      rw [P.c0Bar_def, mul_div_cancel₀ _ P.s₀_pos.ne', ← sub_div, abs_div, abs_of_pos P.lam_pos]
    have hexp_eq : -(P.tP * Tz) * P.zetaT / 2 = -Tz / (2 * P.epsD) := by
      rw [P.tP_def, P.zetaT_def, P.epsD_def, ← P.nu_eq_one_div_one_add_kappa, P.nu_def,
        P.epsBar_div_one_add_epsBar, ← P.k₁_mul_KM]
      have hden : P.e₀ - P.lam + P.KM ≠ 0 := (add_pos P.e0_sub_lam_pos P.KM_pos).ne'
      field_simp [P.k₁_pos.ne', P.k₂_pos.ne', P.KM_pos.ne', P.s₀_pos.ne', P.lam_pos.ne', hden]
    rw [hdiv_lhs]
    calc |c (P.tP * Tz) - P.hMinus (p (P.tP * Tz))| / P.lam
        ≤ (P.lam * Real.exp (-(P.tP * Tz) * P.zetaT / 2) + P.lam * P.epsL) / P.lam := hb
      _ = Real.exp (-(P.tP * Tz) * P.zetaT / 2) + P.epsL := by field_simp [P.lam_pos.ne']
      _ = Real.exp (-Tz / (2 * P.epsD)) + P.epsL := by rw [hexp_eq]
  · refine limsup_le_of_exp_decay_add (A := P.lam ^ 2 + 2 * P.lam ^ 2 * P.epsL)
      (mul_pos (div_pos P.zetaT_pos two_pos) one_pos) (fun t _ ↦ sq_nonneg _) (fun t ht ↦ ?_)
    have hbd := hdim t ht
    have habs_sq : (c t - P.hMinus (p t)) ^ 2 ≤
        (P.lam * Real.exp (-t * P.zetaT / 2) + P.lam * P.epsL) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
    have he2 : (Real.exp (-t * P.zetaT / 2)) ^ 2 ≤ Real.exp (-t * P.zetaT / 2) := by
      have hle1 : Real.exp (-t * P.zetaT / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [P.zetaT_pos])
      nlinarith [Real.exp_pos (-t * P.zetaT / 2)]
    have hlam_sq : 0 ≤ P.lam ^ 2 := sq_nonneg _
    have hepsL_nn : 0 ≤ P.epsL := le_trans P.epsT_pos.le (P.epsT_le_epsD.trans P.epsD_le_epsL)
    have hneg_eq : -(P.zetaT / 2 * 1) * t = -t * P.zetaT / 2 := by ring
    rw [hneg_eq]
    calc (c t - P.hMinus (p t)) ^ 2
        ≤ (P.lam * Real.exp (-t * P.zetaT / 2) + P.lam * P.epsL) ^ 2 := habs_sq
      _ = P.lam ^ 2 * (Real.exp (-t * P.zetaT / 2)) ^ 2 +
            2 * P.lam ^ 2 * P.epsL * Real.exp (-t * P.zetaT / 2) + (P.lam * P.epsL) ^ 2 := by ring
      _ ≤ P.lam ^ 2 * Real.exp (-t * P.zetaT / 2) +
            2 * P.lam ^ 2 * P.epsL * Real.exp (-t * P.zetaT / 2) + (P.lam * P.epsL) ^ 2 := by
              nlinarith [he2]
      _ = (P.lam ^ 2 + 2 * P.lam ^ 2 * P.epsL) * Real.exp (-t * P.zetaT / 2) +
            (P.lam * P.epsL) ^ 2 := by ring

/-- **Tightened Section 6.2 tQSSA nullcline energy bound** (lines 1676--1688): using
$p(t) \le s_0 - c(t)$, antitonicity of $h^+$, and monotonicity of $\theta(c) = c - h^+(s_0 - c)
\le \theta(e_0) < 0$, we obtain
$|c(t) - h^-(p(t))| \le \lambda e^{-k_1 |\theta(e_0)| t / 2} + \lambda \varepsilon_{LT}$ and
$\limsup_{t \to \infty} (c(t) - h^-(p(t)))^2 \le \lambda^2 \varepsilon_{LT}^2$. -/
theorem IsStandardAssayTrajectory.tQSSA_tightened_nullcline_energy_bound
    (h : IsStandardAssayTrajectory P s c p) :
    (∀ t ≥ 0, |c t - P.hMinus (p t)| ≤
        P.lam * Real.exp (-P.k₁ * (-P.thetaAux P.e₀) * t / 2) + P.lam * P.epsLT) ∧
      Filter.limsup (fun t ↦ (c t - P.hMinus (p t)) ^ 2) Filter.atTop ≤
        (P.lam * P.epsLT) ^ 2 := by
  have hκ₀ : 0 < -P.thetaAux P.e₀ := neg_pos.mpr P.thetaAux_e0_neg
  have hgap : ∀ t ≥ 0, c t - P.hPlus (p t) ≤ -(-P.thetaAux P.e₀) := fun t ht ↦ by
    have hsum := h.s_add_c_add_p ht
    have hsnn := (h.nonneg_and_bounds ht).1
    have hp_le : p t ≤ P.s₀ - c t := by linarith
    have hplus_le : P.hPlus (P.s₀ - c t) ≤ P.hPlus (p t) := P.strictAnti_hPlus.antitone hp_le
    have hce0 := (h.nonneg_and_bounds ht).2.2.2.2.1
    have hth_le : P.thetaAux (c t) ≤ P.thetaAux P.e₀ := P.thetaAux_le_thetaAux_e0 hce0
    simp only [P.thetaAux_def] at hth_le ⊢
    linarith
  have hterm : (P.e₀ / (P.KM + P.e₀)) * (P.k₂ * P.lam) / (P.k₁ * (-P.thetaAux P.e₀)) =
      P.lam * P.epsLT := by
    rw [P.epsLT_def, P.eta_div_one_add_eta, ← P.nu_eq_one_div_one_add_kappa, P.nu_def,
      ← P.k₁_mul_KM, P.thetaAux_e0]
    have hden1 : P.KM + P.e₀ ≠ 0 := (add_pos P.KM_pos P.e₀_pos).ne'
    have hden2 : P.KM + Real.sqrt (P.KM ^ 2 + 4 * P.e₀ * P.KM) ≠ 0 :=
      (add_pos_of_pos_of_nonneg P.KM_pos (Real.sqrt_nonneg _)).ne'
    have hsq_eq : 4 * P.e₀ * P.KM + P.KM ^ 2 = P.KM ^ 2 + 4 * P.e₀ * P.KM := by ring
    rw [hsq_eq]
    field_simp [P.k₁_pos.ne', P.KM_pos.ne', hden1, hden2]
  have hdim : ∀ t ≥ 0, |c t - P.hMinus (p t)| ≤
      P.lam * Real.exp (-P.k₁ * (-P.thetaAux P.e₀) * t / 2) + P.lam * P.epsLT := fun t ht ↦ by
    have hb := tQSSA_energy_of_upper_gap h hκ₀ hgap ht
    rwa [hterm] at hb
  refine ⟨hdim, ?_⟩
  have hrate : 0 < P.k₁ * (-P.thetaAux P.e₀) / 2 := by positivity [P.k₁_pos]
  refine limsup_le_of_exp_decay_add (A := P.lam ^ 2 + 2 * P.lam ^ 2 * P.epsLT)
    hrate (fun t _ ↦ sq_nonneg _) (fun t ht ↦ ?_)
  have hbd := hdim t ht
  have habs_sq : (c t - P.hMinus (p t)) ^ 2 ≤
      (P.lam * Real.exp (-P.k₁ * (-P.thetaAux P.e₀) * t / 2) + P.lam * P.epsLT) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
  have he2 : (Real.exp (-P.k₁ * (-P.thetaAux P.e₀) * t / 2)) ^ 2 ≤
      Real.exp (-P.k₁ * (-P.thetaAux P.e₀) * t / 2) := by
    have hle1 : Real.exp (-P.k₁ * (-P.thetaAux P.e₀) * t / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [P.k₁_pos, hκ₀])
    nlinarith [Real.exp_pos (-P.k₁ * (-P.thetaAux P.e₀) * t / 2)]
  have hepsLT_nn : 0 ≤ P.epsLT := by
    rw [P.epsLT_def]
    positivity [P.eta_pos, P.kappa_nonneg, P.KM_pos, P.e₀_pos]
  have hneg_eq : -(P.k₁ * (-P.thetaAux P.e₀) / 2) * t =
      -P.k₁ * (-P.thetaAux P.e₀) * t / 2 := by ring
  rw [hneg_eq]
  calc (c t - P.hMinus (p t)) ^ 2
      ≤ (P.lam * Real.exp (-P.k₁ * (-P.thetaAux P.e₀) * t / 2) + P.lam * P.epsLT) ^ 2 := habs_sq
    _ = P.lam ^ 2 * (Real.exp (-P.k₁ * (-P.thetaAux P.e₀) * t / 2)) ^ 2 +
          2 * P.lam ^ 2 * P.epsLT * Real.exp (-P.k₁ * (-P.thetaAux P.e₀) * t / 2) +
          (P.lam * P.epsLT) ^ 2 := by ring
    _ ≤ P.lam ^ 2 * Real.exp (-P.k₁ * (-P.thetaAux P.e₀) * t / 2) +
          2 * P.lam ^ 2 * P.epsLT * Real.exp (-P.k₁ * (-P.thetaAux P.e₀) * t / 2) +
          (P.lam * P.epsLT) ^ 2 := by nlinarith [he2]
    _ = (P.lam ^ 2 + 2 * P.lam ^ 2 * P.epsLT) * Real.exp (-P.k₁ * (-P.thetaAux P.e₀) * t / 2) +
          (P.lam * P.epsLT) ^ 2 := by ring

end TotalQSSAEnergy

/-! ### 5. Practical tQSSA Energy Bound (Appendix A.5) -/

section PracticalTQSSAEnergy

variable {P : MMParams} {s c p : ℝ → ℝ}

/-- **Practical tQSSA energy bound** (Eq. (A.48) and lines 2018--2019, Appendix A.5): along any
`IsStandardAssayTrajectory`, let $\mathcal{E}_T(t) = c(t) - \frac{e_0(s_0 - p(t))}{e_0 + K_M +
s_0 - p(t)}$. Then (strengthening the manuscript's regime split, since both bounds hold
unconditionally for all `MMParams` via $\lambda < e_0$ and $e_0/(e_0+K_M) \le \eta$):
1. $|\mathcal{E}_T(t)| \le |\mathcal{E}_T(0)| e^{-k_1 (K_M + e_0) t / 2} +
   \lambda \Bigl[\frac{\lambda}{e_0 + K_M} + \nu \frac{e_0}{e_0 + K_M} \frac{K_M}{e_0 + K_M}\Bigr]$
   Eq. (A.48);
2. In Tzafriri time $T_z = t / t_P$,
   $|\mathcal{E}_T(t_P T_z)|/\lambda \le (|\mathcal{E}_T(0)|/\lambda)
   e^{-s_0 T_z / (2\lambda \tilde{\epsilon})} + \frac{\eta(1 + \nu \tilde{\epsilon})}{1 + \eta}$;
3. Also unconditionally,
   $|\mathcal{E}_T(t_P T_z)|/\lambda \le (|\mathcal{E}_T(0)|/\lambda)
   e^{-s_0 T_z / (2\lambda \tilde{\epsilon})} + \frac{\lambda}{e_0 + K_M} +
   \eta \nu \tilde{\epsilon}$. -/
theorem IsStandardAssayTrajectory.practicalTQSSA_energy_bound
    (h : IsStandardAssayTrajectory P s c p) :
    (∀ t ≥ 0, |c t - P.practicalC0 (p t)| ≤
        |c 0 - P.practicalC0 (p 0)| * Real.exp (-P.k₁ * (P.KM + P.e₀) * t / 2) +
          P.lam * (P.lam / (P.e₀ + P.KM) +
            P.nu * (P.e₀ / (P.e₀ + P.KM)) * (P.KM / (P.e₀ + P.KM)))) ∧
      (∀ Tz ≥ 0,
        |c (P.tP * Tz) - P.practicalC0 (p (P.tP * Tz))| / P.lam ≤
          (|c 0 - P.practicalC0 (p 0)| / P.lam) *
              Real.exp (-P.s₀ * Tz / (2 * P.lam * P.epsPrac)) +
            P.eta * (1 + P.nu * P.epsPrac) / (1 + P.eta)) ∧
      (∀ Tz ≥ 0,
        |c (P.tP * Tz) - P.practicalC0 (p (P.tP * Tz))| / P.lam ≤
          (|c 0 - P.practicalC0 (p 0)| / P.lam) *
              Real.exp (-P.s₀ * Tz / (2 * P.lam * P.epsPrac)) +
            P.lam / (P.e₀ + P.KM) + P.eta * P.nu * P.epsPrac) := by
  let ET : ℝ → ℝ := fun t ↦ c t - P.practicalC0 (p t)
  let ET' : ℝ → ℝ := fun t ↦
    -P.k₁ * (P.e₀ + P.KM + P.s₀ - p t) * ET t +
      (P.k₁ * c t ^ 2 +
        P.k₂ * c t * P.e₀ * (P.e₀ + P.KM) / (P.e₀ + P.KM + P.s₀ - p t) ^ 2)
  have hpc := h.isPCTrajectory
  have hEd : ∀ t ≥ 0, HasDerivAt ET (ET' t) t := fun t ht ↦ by
    have hpt := (h.nonneg_and_bounds ht).2.2.2.2.2.1
    have hden_pos : 0 < P.e₀ + P.KM + P.s₀ - p t := by linarith [P.e₀_pos, P.KM_pos]
    have hden_ne := hden_pos.ne'
    have hg_d : HasDerivAt (fun u ↦ P.practicalC0 u)
        (-(P.e₀ * (P.e₀ + P.KM) / (P.e₀ + P.KM + P.s₀ - p t) ^ 2)) (p t) := by
      have heq_g : (fun u ↦ P.practicalC0 u) =
          fun u ↦ (P.e₀ * (P.s₀ - u)) / (P.e₀ + P.KM + P.s₀ - u) := by
        ext u; simp [P.practicalC0_def]
      rw [heq_g]
      have hnum : HasDerivAt (fun u : ℝ ↦ P.e₀ * (P.s₀ - u)) (-P.e₀) (p t) := by
        have hs : HasDerivAt (fun u : ℝ ↦ P.s₀ - u) (-1) (p t) := by
          simpa using (hasDerivAt_const (p t) P.s₀).fun_sub (hasDerivAt_id (p t))
        exact (hs.const_mul P.e₀).congr_deriv (by ring)
      have hden : HasDerivAt (fun u : ℝ ↦ P.e₀ + P.KM + P.s₀ - u) (-1) (p t) := by
        simpa using (hasDerivAt_const (p t) (P.e₀ + P.KM + P.s₀)).fun_sub (hasDerivAt_id (p t))
      refine (hnum.div hden hden_ne).congr_deriv ?_
      field_simp
      ring
    have hcomp := hg_d.comp t (hpc.deriv_p t ht)
    refine ((hpc.deriv_c t ht).fun_sub hcomp).congr_deriv ?_
    dsimp [ET', ET, P.practicalC0_def]
    field_simp
    ring
  have hα : 0 < P.k₁ * (P.e₀ + P.KM) := mul_pos P.k₁_pos P.e₀_add_KM_pos
  let B : ℝ := P.k₁ * P.lam ^ 2 + P.k₂ * P.lam * P.e₀ / (P.e₀ + P.KM)
  have hB_nn : 0 ≤ B := by positivity [P.k₁_pos, P.k₂_pos, P.lam_pos, P.e₀_pos, P.KM_pos]
  have hineq : ∀ t ≥ 0, ET t * ET' t ≤ -(P.k₁ * (P.e₀ + P.KM)) * ET t ^ 2 + B * |ET t| := by
    intro t ht
    obtain ⟨_, hct, _, _, _, hpt, _⟩ := h.nonneg_and_bounds ht
    have hclam := h.c_le_lam ht
    have hden_pos : 0 < P.e₀ + P.KM + P.s₀ - p t := by linarith [P.e₀_pos, P.KM_pos]
    have hle_den : P.e₀ + P.KM ≤ P.e₀ + P.KM + P.s₀ - p t := by linarith
    have hpert_bd : P.k₁ * c t ^ 2 +
        P.k₂ * c t * P.e₀ * (P.e₀ + P.KM) / (P.e₀ + P.KM + P.s₀ - p t) ^ 2 ≤ B := by
      have hsq : c t ^ 2 ≤ P.lam ^ 2 := pow_le_pow_left₀ hct hclam 2
      have hden_sq : (P.e₀ + P.KM) ^ 2 ≤ (P.e₀ + P.KM + P.s₀ - p t) ^ 2 :=
        pow_le_pow_left₀ P.e₀_add_KM_pos.le hle_den 2
      have hfrac : P.k₂ * c t * P.e₀ * (P.e₀ + P.KM) / (P.e₀ + P.KM + P.s₀ - p t) ^ 2 ≤
          P.k₂ * P.lam * P.e₀ / (P.e₀ + P.KM) := by
        have hnum : P.k₂ * c t * P.e₀ * (P.e₀ + P.KM) ≤
            P.k₂ * P.lam * P.e₀ * (P.e₀ + P.KM) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hclam P.k₂_pos.le) P.e₀_pos.le)
            P.e₀_add_KM_pos.le
        calc P.k₂ * c t * P.e₀ * (P.e₀ + P.KM) / (P.e₀ + P.KM + P.s₀ - p t) ^ 2
            ≤ P.k₂ * P.lam * P.e₀ * (P.e₀ + P.KM) / (P.e₀ + P.KM) ^ 2 :=
                div_le_div₀ (by positivity [P.k₂_pos, P.lam_pos, P.e₀_pos, P.KM_pos])
                  hnum (sq_pos_of_pos P.e₀_add_KM_pos) hden_sq
          _ = P.k₂ * P.lam * P.e₀ / (P.e₀ + P.KM) := by
                field_simp [P.e₀_add_KM_pos.ne']
      dsimp [B]
      nlinarith [P.k₁_pos]
    have hpert_nn : 0 ≤ P.k₁ * c t ^ 2 +
        P.k₂ * c t * P.e₀ * (P.e₀ + P.KM) / (P.e₀ + P.KM + P.s₀ - p t) ^ 2 := by
      positivity [P.k₁_pos, P.k₂_pos, P.e₀_pos, P.KM_pos]
    have hmain : ET t * (-P.k₁ * (P.e₀ + P.KM + P.s₀ - p t) * ET t) ≤
        -(P.k₁ * (P.e₀ + P.KM)) * ET t ^ 2 := by
      have hsp : 0 ≤ P.k₁ * (P.s₀ - p t) * ET t ^ 2 := by positivity [P.k₁_pos, sub_nonneg.mpr hpt]
      linarith
    have h2 : ET t * (P.k₁ * c t ^ 2 +
        P.k₂ * c t * P.e₀ * (P.e₀ + P.KM) / (P.e₀ + P.KM + P.s₀ - p t) ^ 2) ≤ B * |ET t| := by
      calc ET t * (P.k₁ * c t ^ 2 +
              P.k₂ * c t * P.e₀ * (P.e₀ + P.KM) / (P.e₀ + P.KM + P.s₀ - p t) ^ 2)
          ≤ |ET t| * (P.k₁ * c t ^ 2 +
              P.k₂ * c t * P.e₀ * (P.e₀ + P.KM) / (P.e₀ + P.KM + P.s₀ - p t) ^ 2) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) hpert_nn
        _ ≤ |ET t| * B := mul_le_mul_of_nonneg_left hpert_bd (abs_nonneg _)
        _ = B * |ET t| := mul_comm _ _
    have hsplit : ET t * ET' t =
        ET t * (-P.k₁ * (P.e₀ + P.KM + P.s₀ - p t) * ET t) +
          ET t * (P.k₁ * c t ^ 2 +
            P.k₂ * c t * P.e₀ * (P.e₀ + P.KM) / (P.e₀ + P.KM + P.s₀ - p t) ^ 2) := by
      dsimp [ET']; ring
    rw [hsplit]
    exact add_le_add hmain h2
  have hdim : ∀ t ≥ 0, |ET t| ≤
      |ET 0| * Real.exp (-P.k₁ * (P.KM + P.e₀) * t / 2) +
        P.lam * (P.lam / (P.e₀ + P.KM) +
          P.nu * (P.e₀ / (P.e₀ + P.KM)) * (P.KM / (P.e₀ + P.KM))) := fun t ht ↦ by
    have habs := abs_energy_bound_of_deriv hα hB_nn hEd hineq ht
    have hexp_eq : -(P.k₁ * (P.e₀ + P.KM)) * t / 2 = -P.k₁ * (P.KM + P.e₀) * t / 2 := by ring
    have hB_eq : B / (P.k₁ * (P.e₀ + P.KM)) =
        P.lam * (P.lam / (P.e₀ + P.KM) +
          P.nu * (P.e₀ / (P.e₀ + P.KM)) * (P.KM / (P.e₀ + P.KM))) := by
      dsimp [B]
      rw [P.nu_def, ← P.k₁_mul_KM]
      field_simp [P.k₁_pos.ne', P.KM_pos.ne', P.e₀_add_KM_pos.ne']
    rwa [hexp_eq, hB_eq] at habs
  have hexp_tz : ∀ Tz ≥ 0,
      Real.exp (-P.k₁ * (P.KM + P.e₀) * (P.tP * Tz) / 2) ≤
        Real.exp (-P.s₀ * Tz / (2 * P.lam * P.epsPrac)) := fun Tz hTz ↦ by
    refine Real.exp_le_exp.mpr ?_
    have heq_nu : P.k₁ * (P.KM + P.e₀) * (P.tP * Tz) / 2 =
        (P.s₀ * Tz / (2 * P.lam * P.epsPrac)) / P.nu := by
      rw [P.tP_def, P.epsPrac_def, P.nu_def, ← P.k₁_mul_KM]
      field_simp [P.k₁_pos.ne', P.k₂_pos.ne', P.KM_pos.ne', P.lam_pos.ne', P.e₀_add_KM_pos.ne']
      ring
    have hnum_nn : 0 ≤ P.s₀ * Tz / (2 * P.lam * P.epsPrac) := by
      have hepsP : 0 < P.epsPrac := div_pos P.KM_pos P.e₀_add_KM_pos
      positivity [P.s₀_pos, P.lam_pos]
    have hle_div : P.s₀ * Tz / (2 * P.lam * P.epsPrac) ≤
        (P.s₀ * Tz / (2 * P.lam * P.epsPrac)) / P.nu :=
      le_div_self hnum_nn P.nu_pos P.nu_le_one
    have hneg1 : -P.k₁ * (P.KM + P.e₀) * (P.tP * Tz) / 2 =
        -(P.k₁ * (P.KM + P.e₀) * (P.tP * Tz) / 2) := by ring
    have hneg2 : -P.s₀ * Tz / (2 * P.lam * P.epsPrac) =
        -(P.s₀ * Tz / (2 * P.lam * P.epsPrac)) := by ring
    rw [hneg1, hneg2, heq_nu]
    exact neg_le_neg hle_div
  refine ⟨hdim, fun Tz hTz ↦ ?_, fun Tz hTz ↦ ?_⟩
  · have ht : 0 ≤ P.tP * Tz := mul_nonneg P.tP_pos.le hTz
    have hb := div_le_div_of_nonneg_right (hdim (P.tP * Tz) ht) P.lam_pos.le
    have h1 : |ET (P.tP * Tz)| / P.lam ≤
        (|ET 0| / P.lam) * Real.exp (-P.s₀ * Tz / (2 * P.lam * P.epsPrac)) +
          (P.lam / (P.e₀ + P.KM) + P.nu * (P.e₀ / (P.e₀ + P.KM)) * P.epsPrac) := by
      have hdiv : (|ET 0| * Real.exp (-P.k₁ * (P.KM + P.e₀) * (P.tP * Tz) / 2) +
            P.lam * (P.lam / (P.e₀ + P.KM) +
              P.nu * (P.e₀ / (P.e₀ + P.KM)) * (P.KM / (P.e₀ + P.KM)))) / P.lam =
          (|ET 0| / P.lam) * Real.exp (-P.k₁ * (P.KM + P.e₀) * (P.tP * Tz) / 2) +
            (P.lam / (P.e₀ + P.KM) + P.nu * (P.e₀ / (P.e₀ + P.KM)) * P.epsPrac) := by
        rw [P.epsPrac_def]
        field_simp [P.lam_pos.ne']
      rw [hdiv] at hb
      have hexp_mul := mul_le_mul_of_nonneg_left (hexp_tz Tz hTz)
        (div_nonneg (abs_nonneg (ET 0)) P.lam_pos.le)
      linarith
    have hlam_e0 : P.lam / (P.e₀ + P.KM) ≤ P.eta / (1 + P.eta) := by
      rw [P.eta_div_one_add_eta, add_comm P.KM P.e₀]
      exact div_le_div_of_nonneg_right P.lam_lt_e0.le P.e₀_add_KM_pos.le
    have hfrac_eta : P.e₀ / (P.e₀ + P.KM) = P.eta / (1 + P.eta) := by
      rw [P.eta_div_one_add_eta, add_comm P.KM P.e₀]
    rw [hfrac_eta] at h1
    have hrhs_eq : P.eta / (1 + P.eta) + P.nu * (P.eta / (1 + P.eta)) * P.epsPrac =
        P.eta * (1 + P.nu * P.epsPrac) / (1 + P.eta) := by
      ring
    linarith
  · have ht : 0 ≤ P.tP * Tz := mul_nonneg P.tP_pos.le hTz
    have hb := div_le_div_of_nonneg_right (hdim (P.tP * Tz) ht) P.lam_pos.le
    have hdiv : (|ET 0| * Real.exp (-P.k₁ * (P.KM + P.e₀) * (P.tP * Tz) / 2) +
          P.lam * (P.lam / (P.e₀ + P.KM) +
            P.nu * (P.e₀ / (P.e₀ + P.KM)) * (P.KM / (P.e₀ + P.KM)))) / P.lam =
        (|ET 0| / P.lam) * Real.exp (-P.k₁ * (P.KM + P.e₀) * (P.tP * Tz) / 2) +
          (P.lam / (P.e₀ + P.KM) + P.nu * (P.e₀ / (P.e₀ + P.KM)) * P.epsPrac) := by
      rw [P.epsPrac_def]
      field_simp [P.lam_pos.ne']
    rw [hdiv] at hb
    have hexp_mul := mul_le_mul_of_nonneg_left (hexp_tz Tz hTz)
      (div_nonneg (abs_nonneg (ET 0)) P.lam_pos.le)
    have he0_eta : P.e₀ / (P.e₀ + P.KM) ≤ P.eta := by
      rw [P.eta_def]
      exact div_le_div_of_nonneg_left P.e₀_pos.le P.KM_pos (by linarith [P.e₀_pos])
    have hepsP_nn : 0 ≤ P.epsPrac := div_nonneg P.KM_pos.le P.e₀_add_KM_pos.le
    have hterm_le : P.nu * (P.e₀ / (P.e₀ + P.KM)) * P.epsPrac ≤ P.eta * P.nu * P.epsPrac := by
      have h1 := mul_le_mul_of_nonneg_left he0_eta P.nu_pos.le
      have h2 := mul_le_mul_of_nonneg_right h1 hepsP_nn
      linarith
    linarith

end PracticalTQSSAEnergy

end Papers.arxiv_1911_03445
