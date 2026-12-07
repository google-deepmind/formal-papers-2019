module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isam Al-Darabsah, Sue Ann Campbell, "A
   Phase Model with Large Time Delayed Coupling", arXiv:1910.03435v4,
   https://arxiv.org/abs/1910.03435, DOI: https://doi.org/10.1016/j.physd.2020.132559. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1910_03435.Bifurcation
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Defs.Filter

import PaperLib.Analysis.Bifurcation.ScalarNormalForm
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Compactness.Compact

/-!
# Symmetric Pitchfork Bifurcation at Condition (1)

This module formalizes the cubic Taylor expansion, counterexamples to heuristic printed formulas,
and the full Lyapunov--Schmidt symmetric `1`-to-`3` pitchfork bifurcation reduction of the coupled
phase-locking system `bifContourF Ω ε ψ H τ ω = 0 ∧ bifContourF Ω ε (-ψ) H τ ω = 0` at
condition (1) ($\psi^* = 0$ and $\psi^* = \pi$) from Section 3.1 (Eqs. (36)--(37)) of Isam
Al-Darabsah and Sue Ann Campbell, *"A Phase Model with Large Time Delayed Coupling"*
(`arXiv:1910.03435v4`), in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_1910_03435.odd_diff_taylor_cubic_order`: exact third-order Taylor expansion and
  $O(\psi^4)$ remainder for $H(\psi - \alpha) - H(-\psi - \alpha)$.
- `Papers.arxiv_1910_03435.odd_diff_taylor_printed_coeff_counterexample`: smooth $2\pi$-periodic
  counterexample refuting the printed $\frac{2}{3} H'''(-\alpha)\psi^3$ cubic Taylor coefficient.
- `Papers.arxiv_1910_03435.bif_condOne_pitchfork_branch`: full Lyapunov--Schmidt symmetric
  supercritical or subcritical pitchfork bifurcation (`1`-to-`3` splitting of genuine solutions of
  both coupled locking equations `bifContourF Ω ε ψ H τ ω = 0 ∧ bifContourF Ω ε (-ψ) H τ ω = 0`)
  at Condition (1) for $\psi^* = 0$ under the true cubic nondegeneracy condition
  $\frac{1}{3} H'''(-\alpha^*) - \varepsilon\tau^* (H''(-\alpha^*))^2 \neq 0$.
- `Papers.arxiv_1910_03435.bif_condOne_antiPhase_pitchfork_branch`: full Lyapunov--Schmidt
  symmetric pitchfork bifurcation around $\psi^* = \pi$ at Condition (1).
- `Papers.arxiv_1910_03435.bif_condOne_printed_hH3_counterexample`: smooth first-Fourier-mode
  pitchfork witness ($H(\phi) = \cos\phi$, $\Omega = \varepsilon = 1$, $\tau^* = \pi$) where
  $H'''(-\alpha^*) = 0$ while the true Lyapunov--Schmidt cubic coefficient equals $-\pi \neq 0$ and
  a supercritical pitchfork bifurcation occurs.

## Source correspondence

Corresponds to Section 3.1 (Eqs. (36)--(37), Condition (1) pitchfork analysis) of
`AC_I_arxiv_Final.tex` (`arXiv:1910.03435v4`):
- `odd_diff_taylor_cubic_order`, `odd_diff_taylor_printed_coeff_counterexample`,
  `bif_condOne_pitchfork_branch`, `bif_condOne_antiPhase_pitchfork_branch`,
  `bif_condOne_printed_hH3_counterexample`.

## Formalization notes

- In Section 3.1, Eq. (36) (line 828 of `AC_I_arxiv_Final.tex`), the cubic coefficient in the
  Taylor expansion of $H(\psi - \alpha) - H(-\psi - \alpha)$ around $\psi = 0$ is written as
  $\frac{2}{3} H'''(-\alpha)\psi^3$ instead of
  $\frac{2}{3!} H'''(-\alpha)\psi^3 = \frac{1}{3} H'''(-\alpha)\psi^3$; the exact cubic Taylor
  expansion is proved in `odd_diff_taylor_cubic_order` and the printed coefficient is refuted by
  `odd_diff_taylor_printed_coeff_counterexample`.
- In Section 3.1 (line 833 of `AC_I_arxiv_Final.tex`), expanding at fixed $\omega$ writes the
  heuristic cubic nondegeneracy condition as $H'''(-\omega^*\eta^* - \Omega\tau^*) \neq 0$.
  Solving the even sum equation $\omega = \frac{1}{2\Omega}[H(\psi-\omega\eta-\Omega\tau) +
  H(-\psi-\omega\eta-\Omega\tau)]$ for $\widetilde{\omega}(\tau, \psi)$ introduces the quadratic
  frequency shift $\partial_{\psi\psi}\widetilde{\omega}(\tau^*, 0) = \Omega^{-1} H''(-\alpha^*)$,
  so the true Lyapunov--Schmidt cubic coefficient is
  $\frac{1}{3} H'''(-\alpha^*) - \varepsilon\tau^* (H''(-\alpha^*))^2$. For every first-Fourier
  interaction $H(\phi) = a_0 + a_1\cos\phi + b_1\sin\phi$, $H''' = -H' = 0$ at Condition (1),
  yet `bif_condOne_printed_hH3_counterexample` shows that $H(\phi) = \cos\phi$ still undergoes a
  nondegenerate pitchfork bifurcation with true cubic coefficient $-\pi \neq 0$.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_1910_03435

/-! ### Section 3.1: Cubic Taylor expansion and pitchfork branches at condition (1) -/

private theorem hasDerivAt_odd_diff {f : ℝ → ℝ} (hf : Differentiable ℝ f) (α ψ : ℝ) :
    HasDerivAt (fun x ↦ f (x - α) - f (-x - α)) (deriv f (ψ - α) + deriv f (-ψ - α)) ψ :=
  (((hf (ψ - α)).hasDerivAt.comp ψ ((hasDerivAt_id ψ).sub_const α)).sub
    ((hf (-ψ - α)).hasDerivAt.comp ψ ((hasDerivAt_id ψ).neg.sub_const α))).congr_deriv (by ring)

private theorem hasDerivAt_even_sum {f : ℝ → ℝ} (hf : Differentiable ℝ f) (α ψ : ℝ) :
    HasDerivAt (fun x ↦ f (x - α) + f (-x - α)) (deriv f (ψ - α) - deriv f (-ψ - α)) ψ :=
  (((hf (ψ - α)).hasDerivAt.comp ψ ((hasDerivAt_id ψ).sub_const α)).add
    ((hf (-ψ - α)).hasDerivAt.comp ψ ((hasDerivAt_id ψ).neg.sub_const α))).congr_deriv (by ring)

/-- Exact third-order Taylor expansion and $O(\psi^4)$ remainder for the antisymmetric phase
difference $g(\psi) = H(\psi - \alpha) - H(-\psi - \alpha)$ around $\psi = 0$ when $H$ is
$C^4$: $g(0) = 0$, $g'(0) = 2 H'(-\alpha)$, $g''(0) = 0$, $g'''(0) = 2 H'''(-\alpha)$, and
$g(\psi) - \bigl(2 H'(-\alpha)\psi + \frac{1}{3} H'''(-\alpha)\psi^3\bigr) = O(\psi^4)$. -/
theorem odd_diff_taylor_cubic_order {H : ℝ → ℝ} (hH : ContDiff ℝ 4 H) (α : ℝ) :
    let g : ℝ → ℝ := fun ψ ↦ H (ψ - α) - H (-ψ - α)
    g 0 = 0 ∧
    deriv g 0 = 2 * deriv H (-α) ∧
    deriv (deriv g) 0 = 0 ∧
    iteratedDeriv 3 g 0 = 2 * iteratedDeriv 3 H (-α) ∧
    (fun ψ : ℝ ↦
      g ψ - (2 * deriv H (-α) * ψ + (1 / 3) * iteratedDeriv 3 H (-α) * ψ ^ 3))
      =O[𝓝 (0 : ℝ)] (fun ψ ↦ ψ ^ 4) := by
  intro g
  have hH0 : Differentiable ℝ H := (hH.of_le (by norm_num)).differentiable one_ne_zero
  have hH1 : Differentiable ℝ (deriv H) := (hH.of_le (by norm_num)).differentiable_deriv_two
  have hH2 : Differentiable ℝ (deriv (deriv H)) :=
    ((hH.deriv' (n := 3)).of_le (by norm_num)).differentiable_deriv_two
  have hd1 : deriv g = fun ψ ↦ deriv H (ψ - α) + deriv H (-ψ - α) :=
    funext fun ψ ↦ (hasDerivAt_odd_diff hH0 α ψ).deriv
  have hd2 : deriv (deriv g) = fun ψ ↦ deriv (deriv H) (ψ - α) - deriv (deriv H) (-ψ - α) := by
    rw [hd1]
    exact funext fun ψ ↦ (hasDerivAt_even_sum hH1 α ψ).deriv
  have hd3 : deriv (deriv (deriv g)) =
      fun ψ ↦ deriv (deriv (deriv H)) (ψ - α) + deriv (deriv (deriv H)) (-ψ - α) := by
    rw [hd2]
    exact funext fun ψ ↦ (hasDerivAt_odd_diff hH2 α ψ).deriv
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : deriv g 0 = 2 * deriv H (-α) := by rw [hd1]; simp only [zero_sub, neg_zero]; ring
  have hg2 : deriv (deriv g) 0 = 0 := by rw [hd2]; simp only [zero_sub, neg_zero, sub_self]
  have hg3 : iteratedDeriv 3 g 0 = 2 * iteratedDeriv 3 H (-α) := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd3,
      iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    simp only [zero_sub, neg_zero]
    ring
  refine ⟨hg0, hg1, hg2, hg3, ?_⟩
  have hg_cd : ContDiff ℝ 4 g :=
    (hH.comp (contDiff_id.sub contDiff_const)).sub
      (hH.comp (contDiff_id.neg.sub contDiff_const))
  have hg4_cont : Continuous (iteratedDeriv 4 g) := by
    rw [iteratedDeriv_eq_iterate]
    exact (hg_cd.iterate_deriv' 0 4).continuous
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-1 : ℝ) 1) hg4_cont.continuousOn
  let C : ℝ := |M| / 24
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with ψ hψ
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  by_cases hψ0 : ψ = 0
  · subst hψ0; simp [hg0, C]
  · obtain ⟨x', hx'_mem, hx'_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (x₀ := 0) (x := ψ)
      (n := 3) (Ne.symm hψ0) hg_cd.contDiffOn
    have hu_uniq : UniqueDiffOn ℝ (Set.uIcc 0 ψ) := uniqueDiffOn_uIcc (Ne.symm hψ0)
    have hg_at0 : ContDiffAt ℝ 4 g 0 := hg_cd.contDiffAt (n := 4)
    have hk_eq : ∀ k ≤ 3, iteratedDerivWithin k g (Set.uIcc 0 ψ) 0 = iteratedDeriv k g 0 :=
      fun k hk ↦ iteratedDerivWithin_eq_iteratedDeriv hu_uniq
        (hg_at0.of_le (by exact_mod_cast (hk.trans (by norm_num : 3 ≤ 4)))) Set.left_mem_uIcc
    have htay : taylorWithinEval g 3 (Set.uIcc 0 ψ) 0 ψ =
        2 * deriv H (-α) * ψ + (1 / 3) * iteratedDeriv 3 H (-α) * ψ ^ 3 := by
      rw [taylor_within_apply]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, sub_zero]
      rw [hk_eq 0 (by norm_num), hk_eq 1 (by norm_num), hk_eq 2 (by norm_num),
        hk_eq 3 (by norm_num), iteratedDeriv_zero, iteratedDeriv_one, iteratedDeriv_succ,
        iteratedDeriv_one, hg0, hg1, hg2, hg3]
      norm_num [Nat.factorial]
      ring
    have hfac24 : (3 + 1).factorial = 24 := by decide
    rw [htay, sub_zero, hfac24] at hx'_eq
    have hx'_icc : x' ∈ Set.Icc (-1 : ℝ) 1 :=
      (Set.uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ ⟨hψ.1.le, hψ.2.le⟩)
        (Set.Ioo_subset_Icc_self hx'_mem)
    have hM_x' : |iteratedDeriv 4 g x'| ≤ |M| :=
      (by simpa [Real.norm_eq_abs] using hM x' hx'_icc : |iteratedDeriv 4 g x'| ≤ M).trans
        (le_abs_self M)
    rw [hx'_eq]
    dsimp [C]
    have h1 : |iteratedDeriv 4 g x'| * |ψ| ^ 4 ≤ |M| * |ψ| ^ 4 :=
      mul_le_mul_of_nonneg_right hM_x' (by positivity)
    simpa [abs_div, abs_mul, abs_pow] using (show |iteratedDeriv 4 g x'| * |ψ| ^ 4 / 24 ≤
      |M| / 24 * |ψ| ^ 4 by linarith)

/-- Counterexample refuting the $\frac{2}{3} H'''(-\alpha)\psi^3$ cubic Taylor coefficient for
$H(\psi - \alpha) - H(-\psi - \alpha)$: for the smooth $2\pi$-periodic interaction $H = \sin$
and $\alpha = 0$, the remainder
$(H(\psi - \alpha) - H(-\psi - \alpha)) - \bigl(2 H'(-\alpha)\psi +
\frac{2}{3} H'''(-\alpha)\psi^3\bigr)$ equals $\frac{1}{3}\psi^3 + O(\psi^4)$ and therefore
fails to be $O(\psi^4)$ as $\psi \to 0$. -/
theorem odd_diff_taylor_printed_coeff_counterexample :
    ∃ (H : ℝ → ℝ) (α : ℝ),
      ContDiff ℝ ⊤ H ∧
      Function.Periodic H (2 * Real.pi) ∧
      ¬ ((fun ψ : ℝ ↦
        (H (ψ - α) - H (-ψ - α)) -
          (2 * deriv H (-α) * ψ + (2 / 3) * iteratedDeriv 3 H (-α) * ψ ^ 3))
        =O[𝓝 (0 : ℝ)] (fun ψ ↦ ψ ^ 4)) := by
  refine ⟨Real.sin, 0, Real.contDiff_sin, Real.sin_periodic, fun hbad ↦ ?_⟩
  have hgood := (odd_diff_taylor_cubic_order (Real.contDiff_sin.of_le le_top) 0).2.2.2.2
  have hdiff := hbad.sub hgood
  have hderiv3 : iteratedDeriv 3 Real.sin 0 = -1 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_sin]
    have hcos1 : deriv Real.cos = fun x ↦ -Real.sin x := funext fun x ↦ Real.deriv_cos
    rw [hcos1]
    have hd : deriv (fun x : ℝ ↦ -Real.sin x) 0 = -Real.cos 0 := by simp
    rw [hd, Real.cos_zero]
  have hcubic : (fun ψ : ℝ ↦ (1 / 3 : ℝ) * ψ ^ 3) =O[𝓝 (0 : ℝ)] (fun ψ ↦ ψ ^ 4) := by
    refine hdiff.congr' (Eventually.of_forall fun ψ ↦ ?_) EventuallyEq.rfl
    simp only [neg_zero, hderiv3]
    ring
  rw [Asymptotics.isBigO_iff] at hcubic
  obtain ⟨C, hC⟩ := hcubic
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hC
  let ψ₀ : ℝ := min (r / 2) (1 / (6 * (|C| + 1)))
  have hψ₀_pos : 0 < ψ₀ := lt_min (half_pos hr_pos) (by positivity)
  have hψ₀_ball : ψ₀ ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hψ₀_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
  have hineq : ‖(1 / 3 : ℝ) * ψ₀ ^ 3‖ ≤ C * ‖ψ₀ ^ 4‖ := hr_ball hψ₀_ball
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (1 / 3 : ℝ) * ψ₀ ^ 3),
    abs_of_pos (by positivity : 0 < ψ₀ ^ 4)] at hineq
  have hψ₀_le : ψ₀ ≤ 1 / (6 * (|C| + 1)) := min_le_right _ _
  have hC_bound : C * ψ₀ < 1 / 3 := by
    have h1 : C * ψ₀ ≤ |C| * ψ₀ := mul_le_mul_of_nonneg_right (le_abs_self C) hψ₀_pos.le
    have h2 : |C| * ψ₀ ≤ |C| * (1 / (6 * (|C| + 1))) :=
      mul_le_mul_of_nonneg_left hψ₀_le (abs_nonneg C)
    have h3 : |C| * (1 / (6 * (|C| + 1))) < 1 / 3 := by
      rw [mul_one_div, div_lt_iff₀ (by positivity : 0 < 6 * (|C| + 1))]
      linarith [abs_nonneg C]
    linarith
  have hpow : ψ₀ ^ 4 = ψ₀ * ψ₀ ^ 3 := by ring
  rw [hpow] at hineq
  nlinarith [pow_pos hψ₀_pos 3]

private theorem deriv_iterated_two_of_comp_even {H β : ℝ → ℝ} {α₀ β₂ : ℝ}
    (hH : ContDiff ℝ 4 H) (hβ : ContDiffAt ℝ 4 β 0)
    (hβ0 : β 0 = α₀) (hβ1 : deriv β 0 = 0) (hβ2 : deriv (deriv β) 0 = β₂) :
    deriv (fun ψ ↦ H (ψ - β ψ) - H (-ψ - β ψ)) 0 = 2 * deriv H (-α₀) ∧
    deriv (deriv (fun ψ ↦ H (ψ - β ψ) - H (-ψ - β ψ))) 0 = 0 ∧
    iteratedDeriv 3 (fun ψ ↦ H (ψ - β ψ) - H (-ψ - β ψ)) 0 =
      2 * iteratedDeriv 3 H (-α₀) - 6 * β₂ * deriv (deriv H) (-α₀) := by
  let u₁ : ℝ → ℝ := fun ψ ↦ ψ - β ψ
  let u₂ : ℝ → ℝ := fun ψ ↦ -ψ - β ψ
  have hu₁_cd : ContDiffAt ℝ 4 u₁ 0 := contDiffAt_id.sub hβ
  have hu₂_cd : ContDiffAt ℝ 4 u₂ 0 := contDiffAt_id.neg.sub hβ
  have hu₁0 : u₁ 0 = -α₀ := by simp [u₁, hβ0]
  have hu₂0 : u₂ 0 = -α₀ := by simp [u₂, hβ0]
  have hβ_ev : ∀ᶠ ψ in 𝓝 (0 : ℝ), ContDiffAt ℝ 4 β ψ := hβ.eventually (by decide)
  have hβ1_ev : ∀ᶠ ψ in 𝓝 (0 : ℝ), DifferentiableAt ℝ β ψ :=
    hβ_ev.mono fun _ h ↦ h.differentiableAt (by decide)
  have hβ2_ev : ∀ᶠ ψ in 𝓝 (0 : ℝ), DifferentiableAt ℝ (deriv β) ψ :=
    hβ_ev.mono fun _ h ↦ ((h.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).derivWithin (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  have hβ3_ev : ∀ᶠ ψ in 𝓝 (0 : ℝ), DifferentiableAt ℝ (deriv (deriv β)) ψ :=
    hβ_ev.mono fun _ h ↦ (((h.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)).derivWithin (m := 2)
      (by norm_num)).derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hH0 : Differentiable ℝ H := (hH.of_le (by norm_num)).differentiable one_ne_zero
  have hH1 : Differentiable ℝ (deriv H) := (hH.of_le (by norm_num)).differentiable_deriv_two
  have hH2 : Differentiable ℝ (deriv (deriv H)) :=
    ((hH.deriv' (n := 3)).of_le (by norm_num)).differentiable_deriv_two
  have hderiv_u1_ev : deriv u₁ =ᶠ[𝓝 (0 : ℝ)] fun ψ ↦ 1 - deriv β ψ :=
    hβ1_ev.mono fun ψ hψ ↦ ((hasDerivAt_id ψ).sub hψ.hasDerivAt).deriv
  have hderiv_u2_ev : deriv u₂ =ᶠ[𝓝 (0 : ℝ)] fun ψ ↦ -1 - deriv β ψ :=
    hβ1_ev.mono fun ψ hψ ↦ ((hasDerivAt_id ψ).neg.sub hψ.hasDerivAt).deriv
  have hd2_u1_ev : deriv (deriv u₁) =ᶠ[𝓝 (0 : ℝ)] fun ψ ↦ -deriv (deriv β) ψ := by
    filter_upwards [hderiv_u1_ev.deriv, hβ2_ev] with ψ hψ1 hψ2
    rw [hψ1]
    exact (((hasDerivAt_const ψ (1 : ℝ)).sub hψ2.hasDerivAt).congr_deriv (by ring)).deriv
  have hd2_u2_ev : deriv (deriv u₂) =ᶠ[𝓝 (0 : ℝ)] fun ψ ↦ -deriv (deriv β) ψ := by
    filter_upwards [hderiv_u2_ev.deriv, hβ2_ev] with ψ hψ1 hψ2
    rw [hψ1]
    exact (((hasDerivAt_const ψ (-1 : ℝ)).sub hψ2.hasDerivAt).congr_deriv (by ring)).deriv
  have hd3_u1_eq : deriv (deriv (deriv u₁)) 0 = -deriv (deriv (deriv β)) 0 := by
    rw [hd2_u1_ev.deriv_eq]
    exact (hβ3_ev.self_of_nhds.hasDerivAt.neg).deriv
  have hd3_u2_eq : deriv (deriv (deriv u₂)) 0 = -deriv (deriv (deriv β)) 0 := by
    rw [hd2_u2_ev.deriv_eq]
    exact (hβ3_ev.self_of_nhds.hasDerivAt.neg).deriv
  have hcomp_derivs : ∀ (u : ℝ → ℝ) (hu : ContDiffAt ℝ 4 u 0),
      deriv (fun ψ ↦ H (u ψ)) =ᶠ[𝓝 (0 : ℝ)] (fun ψ ↦ deriv H (u ψ) * deriv u ψ) ∧
      deriv (deriv (fun ψ ↦ H (u ψ))) =ᶠ[𝓝 (0 : ℝ)]
        (fun ψ ↦ deriv (deriv H) (u ψ) * deriv u ψ ^ 2 +
          deriv H (u ψ) * deriv (deriv u) ψ) ∧
      iteratedDeriv 3 (fun ψ ↦ H (u ψ)) 0 =
        iteratedDeriv 3 H (u 0) * deriv u 0 ^ 3 +
          3 * deriv (deriv H) (u 0) * deriv u 0 * deriv (deriv u) 0 +
          deriv H (u 0) * deriv (deriv (deriv u)) 0 := by
    intro u hu
    have hu_ev : ∀ᶠ ψ in 𝓝 (0 : ℝ), ContDiffAt ℝ 4 u ψ := hu.eventually (by decide)
    have hu1_ev : ∀ᶠ ψ in 𝓝 (0 : ℝ), DifferentiableAt ℝ u ψ :=
      hu_ev.mono fun _ h ↦ h.differentiableAt (by decide)
    have hu2_ev : ∀ᶠ ψ in 𝓝 (0 : ℝ), DifferentiableAt ℝ (deriv u) ψ :=
      hu_ev.mono fun _ h ↦ ((h.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).derivWithin (m := 1)
        (by norm_num)).differentiableAt one_ne_zero
    have hu3_ev : ∀ᶠ ψ in 𝓝 (0 : ℝ), DifferentiableAt ℝ (deriv (deriv u)) ψ :=
      hu_ev.mono fun _ h ↦ (((h.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)).derivWithin (m := 2)
        (by norm_num)).derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hd1 : deriv (fun ψ ↦ H (u ψ)) =ᶠ[𝓝 (0 : ℝ)] fun ψ ↦ deriv H (u ψ) * deriv u ψ :=
      hu1_ev.mono fun ψ hψ ↦ ((hH0 (u ψ)).hasDerivAt.comp ψ hψ.hasDerivAt).deriv
    have hd2 : deriv (deriv (fun ψ ↦ H (u ψ))) =ᶠ[𝓝 (0 : ℝ)]
        fun ψ ↦ deriv (deriv H) (u ψ) * deriv u ψ ^ 2 + deriv H (u ψ) * deriv (deriv u) ψ := by
      filter_upwards [hd1.deriv, hu1_ev, hu2_ev] with ψ hψ1 h1 h2
      rw [hψ1]
      have ha := ((hH1 (u ψ)).hasDerivAt.comp ψ h1.hasDerivAt).mul h2.hasDerivAt
      exact ((ha.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by dsimp; ring)).deriv
    refine ⟨hd1, hd2, ?_⟩
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd2.deriv_eq]
    have h1 := hu1_ev.self_of_nhds.hasDerivAt
    have h2 := hu2_ev.self_of_nhds.hasDerivAt
    have h3 := hu3_ev.self_of_nhds.hasDerivAt
    have hA : HasDerivAt (fun ψ ↦ deriv (deriv H) (u ψ) * deriv u ψ ^ 2)
        ((deriv (deriv (deriv H)) (u 0) * deriv u 0) * deriv u 0 ^ 2 +
          deriv (deriv H) (u 0) * (2 * deriv u 0 * deriv (deriv u) 0)) 0 := by
      have hsq : HasDerivAt (fun ψ ↦ deriv u ψ ^ 2) (2 * deriv u 0 * deriv (deriv u) 0) 0 := by
        have hmul := h2.mul h2
        exact (hmul.congr_of_eventuallyEq
          (Eventually.of_forall fun x ↦ by dsimp [Pi.mul_apply]; ring)).congr_deriv (by ring)
      exact (((hH2 (u 0)).hasDerivAt.comp (0 : ℝ) h1).mul hsq).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hB : HasDerivAt (fun ψ ↦ deriv H (u ψ) * deriv (deriv u) ψ)
        ((deriv (deriv H) (u 0) * deriv u 0) * deriv (deriv u) 0 +
          deriv H (u 0) * deriv (deriv (deriv u)) 0) 0 :=
      (((hH1 (u 0)).hasDerivAt.comp (0 : ℝ) h1).mul h3).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hAB : HasDerivAt
        (fun ψ ↦ deriv (deriv H) (u ψ) * deriv u ψ ^ 2 + deriv H (u ψ) * deriv (deriv u) ψ)
        (((deriv (deriv (deriv H)) (u 0) * deriv u 0) * deriv u 0 ^ 2 +
            deriv (deriv H) (u 0) * (2 * deriv u 0 * deriv (deriv u) 0)) +
          ((deriv (deriv H) (u 0) * deriv u 0) * deriv (deriv u) 0 +
            deriv H (u 0) * deriv (deriv (deriv u)) 0)) 0 :=
      (hA.add hB).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [hAB.deriv, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    ring
  obtain ⟨h1_1, h1_2, h1_3⟩ := hcomp_derivs u₁ hu₁_cd
  obtain ⟨h2_1, h2_2, h2_3⟩ := hcomp_derivs u₂ hu₂_cd
  have hHu₁_cd : ContDiffAt ℝ 4 (fun x ↦ H (u₁ x)) 0 :=
    (hH.contDiffAt (x := u₁ 0)).comp (0 : ℝ) hu₁_cd
  have hHu₂_cd : ContDiffAt ℝ 4 (fun x ↦ H (u₂ x)) 0 :=
    (hH.contDiffAt (x := u₂ 0)).comp (0 : ℝ) hu₂_cd
  have hsub1 : deriv (fun ψ ↦ H (u₁ ψ) - H (u₂ ψ)) =ᶠ[𝓝 (0 : ℝ)]
      fun ψ ↦ deriv (fun x ↦ H (u₁ x)) ψ - deriv (fun x ↦ H (u₂ x)) ψ := by
    have hev1 : ∀ᶠ ψ in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun x ↦ H (u₁ x)) ψ :=
      (hHu₁_cd.eventually (by decide)).mono fun _ h ↦ h.differentiableAt (by decide)
    have hev2 : ∀ᶠ ψ in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun x ↦ H (u₂ x)) ψ :=
      (hHu₂_cd.eventually (by decide)).mono fun _ h ↦ h.differentiableAt (by decide)
    filter_upwards [hev1, hev2] with ψ h1 h2
    exact (h1.hasDerivAt.sub h2.hasDerivAt).deriv
  have hsub2 : deriv (deriv (fun ψ ↦ H (u₁ ψ) - H (u₂ ψ))) =ᶠ[𝓝 (0 : ℝ)]
      fun ψ ↦ deriv (deriv (fun x ↦ H (u₁ x))) ψ - deriv (deriv (fun x ↦ H (u₂ x))) ψ := by
    have hev1 : ∀ᶠ ψ in 𝓝 (0 : ℝ), DifferentiableAt ℝ (deriv (fun x ↦ H (u₁ x))) ψ :=
      (hHu₁_cd.eventually (by decide)).mono fun _ h ↦
        ((h.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).derivWithin (m := 1)
          (by norm_num)).differentiableAt one_ne_zero
    have hev2 : ∀ᶠ ψ in 𝓝 (0 : ℝ), DifferentiableAt ℝ (deriv (fun x ↦ H (u₂ x))) ψ :=
      (hHu₂_cd.eventually (by decide)).mono fun _ h ↦
        ((h.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).derivWithin (m := 1)
          (by norm_num)).differentiableAt one_ne_zero
    filter_upwards [hsub1.deriv, hev1, hev2] with ψ hψ h1 h2
    rw [hψ]
    exact (h1.hasDerivAt.sub h2.hasDerivAt).deriv
  have hsub3 : iteratedDeriv 3 (fun ψ ↦ H (u₁ ψ) - H (u₂ ψ)) 0 =
      iteratedDeriv 3 (fun x ↦ H (u₁ x)) 0 - iteratedDeriv 3 (fun x ↦ H (u₂ x)) 0 := by
    have h1 : DifferentiableAt ℝ (deriv (deriv (fun x ↦ H (u₁ x)))) 0 :=
      (((hHu₁_cd.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)).derivWithin
        (m := 2) (by norm_num)).derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have h2 : DifferentiableAt ℝ (deriv (deriv (fun x ↦ H (u₂ x)))) 0 :=
      (((hHu₂_cd.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)).derivWithin
        (m := 2) (by norm_num)).derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
      iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
      iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hsub2.deriv_eq]
    exact (h1.hasDerivAt.sub h2.hasDerivAt).deriv
  have du1_0 : deriv u₁ 0 = 1 := by
    have h := hderiv_u1_ev.self_of_nhds; dsimp at h; rw [h, hβ1]; ring
  have du2_0 : deriv u₂ 0 = -1 := by
    have h := hderiv_u2_ev.self_of_nhds; dsimp at h; rw [h, hβ1]; ring
  have d2u1_0 : deriv (deriv u₁) 0 = -β₂ := by
    have h := hd2_u1_ev.self_of_nhds; dsimp at h; rw [h, hβ2]
  have d2u2_0 : deriv (deriv u₂) 0 = -β₂ := by
    have h := hd2_u2_ev.self_of_nhds; dsimp at h; rw [h, hβ2]
  refine ⟨?_, ?_, ?_⟩
  · have hs := hsub1.self_of_nhds; dsimp at hs
    have ha := h1_1.self_of_nhds; dsimp at ha
    have hb := h2_1.self_of_nhds; dsimp at hb
    rw [hs, ha, hb, hu₁0, hu₂0, du1_0, du2_0]
    ring
  · have hs := hsub2.self_of_nhds; dsimp at hs
    have ha := h1_2.self_of_nhds; dsimp at ha
    have hb := h2_2.self_of_nhds; dsimp at hb
    rw [hs, ha, hb, hu₁0, hu₂0, du1_0, du2_0, d2u1_0, d2u2_0]
    ring
  · rw [hsub3, h1_3, h2_3, hu₁0, hu₂0, du1_0, du2_0, d2u1_0, d2u2_0, hd3_u1_eq, hd3_u2_eq]
    ring

/-- Full Lyapunov--Schmidt symmetric pitchfork bifurcation (`1`-to-`3` root splitting of genuine
coupled phase-locked states `bifContourF Ω ε ψ H τ ω = 0 ∧ bifContourF Ω ε (-ψ) H τ ω = 0`) at
bifurcation condition (1) for $\psi^* = 0$: when $H$ is $C^4$, $\Omega > 0$, $\tau^* > 0$,
$F(\tau^*, \omega^*) = 0$, $H'(-\alpha^*) = 0$ ($\alpha^* = \omega^*\varepsilon\Omega\tau^* +
\Omega\tau^*$), $1 + \varepsilon\omega^* \neq 0$, $H''(-\alpha^*) \neq 0$, and the true
Lyapunov--Schmidt cubic coefficient
$\frac{1}{3} H'''(-\alpha^*) - \varepsilon\tau^*(H''(-\alpha^*))^2 \neq 0$, solving the even sum
equation yields a $C^4$ even frequency surface $\widetilde{\omega}(\tau, \psi)$ and an even $C^3$
pitchfork delay curve $\psi \mapsto \tau(\psi)$ with $\tau(0) = \tau^*$, $\tau'(0) = 0$,
$\tau''(0) \neq 0$, $\tau(\psi) > 0$, such that every point
$(\tau(\psi), \widetilde{\omega}(\tau(\psi), \psi), \psi)$ satisfies both coupled locking
equations, and locally near $(\tau^*, \omega^*, 0)$ the coupled phase-locked solution set splits
supercritically or subcritically from `1` in-phase state into `3` symmetric states
$\{0, -\psi_1, \psi_1\}$. -/
theorem bif_condOne_pitchfork_branch {Ω ε τStar ωStar : ℝ} {H : ℝ → ℝ}
    (hΩ : 0 < Ω) (hτ : 0 < τStar) (hH : ContDiff ℝ 4 H)
    (hF : bifContourF Ω ε 0 H τStar ωStar = 0)
    (hcond : IsBifurcationCondOne Ω ε τStar ωStar 0 H)
    (hω_ne : 1 + ε * ωStar ≠ 0)
    (hH2 : deriv (deriv H) (-ωStar * (ε * Ω * τStar) - Ω * τStar) ≠ 0)
    (hcubic :
      (1 / 3) * iteratedDeriv 3 H (-ωStar * (ε * Ω * τStar) - Ω * τStar) -
        ε * τStar * (deriv (deriv H) (-ωStar * (ε * Ω * τStar) - Ω * τStar)) ^ 2 ≠ 0) :
    ∃ δψ > (0 : ℝ), ∃ δτ > (0 : ℝ), ∃ δω > (0 : ℝ),
      ∃ ωSurf : ℝ × ℝ → ℝ, ∃ τCurve : ℝ → ℝ,
        ContDiffOn ℝ 4 ωSurf (Set.Ioo (τStar - δτ) (τStar + δτ) ×ˢ Set.Ioo (-δψ) δψ) ∧
        ωSurf (τStar, 0) = ωStar ∧
        deriv (fun τ ↦ ωSurf (τ, 0)) τStar = 0 ∧
        (∀ τ ∈ Set.Ioo (τStar - δτ) (τStar + δτ), ∀ ψ ∈ Set.Ioo (-δψ) δψ,
          ωSurf (τ, -ψ) = ωSurf (τ, ψ)) ∧
        (∀ τ ∈ Set.Ioo (τStar - δτ) (τStar + δτ),
          bifContourF Ω ε 0 H τ (ωSurf (τ, 0)) = 0) ∧
        ContDiffOn ℝ 3 τCurve (Set.Ioo (-δψ) δψ) ∧
        τCurve 0 = τStar ∧
        deriv τCurve 0 = 0 ∧
        deriv (deriv τCurve) 0 ≠ 0 ∧
        (∀ ψ ∈ Set.Ioo (-δψ) δψ, 0 < τCurve ψ) ∧
        (∀ ψ ∈ Set.Ioo (-δψ) δψ, τCurve (-ψ) = τCurve ψ) ∧
        (∀ ψ ∈ Set.Ioo (-δψ) δψ,
          bifContourF Ω ε ψ H (τCurve ψ) (ωSurf (τCurve ψ, ψ)) = 0 ∧
          bifContourF Ω ε (-ψ) H (τCurve ψ) (ωSurf (τCurve ψ, ψ)) = 0) ∧
        (∀ τ ∈ Set.Ioo (τStar - δτ) (τStar + δτ),
          ∀ ω ∈ Set.Ioo (ωStar - δω) (ωStar + δω),
            ∀ ψ ∈ Set.Ioo (-δψ) δψ,
              (bifContourF Ω ε ψ H τ ω = 0 ∧ bifContourF Ω ε (-ψ) H τ ω = 0) ↔
                (ω = ωSurf (τ, ψ) ∧
                  H (ψ - ωSurf (τ, ψ) * (ε * Ω * τ) - Ω * τ) -
                    H (-ψ - ωSurf (τ, ψ) * (ε * Ω * τ) - Ω * τ) = 0)) ∧
        ((0 < deriv (deriv τCurve) 0 ∧
            (∀ τ ∈ Set.Ioc (τStar - δτ) τStar,
              {ψ ∈ Set.Ioo (-δψ) δψ | ∃ ω ∈ Set.Ioo (ωStar - δω) (ωStar + δω),
                bifContourF Ω ε ψ H τ ω = 0 ∧ bifContourF Ω ε (-ψ) H τ ω = 0} = {0}) ∧
            (∃ η₀ ∈ Set.Ioo 0 δτ, ∀ τ ∈ Set.Ioo τStar (τStar + η₀),
              ∃ ψ₁ ∈ Set.Ioo 0 δψ,
                {ψ ∈ Set.Ioo (-δψ) δψ | ∃ ω ∈ Set.Ioo (ωStar - δω) (ωStar + δω),
                  bifContourF Ω ε ψ H τ ω = 0 ∧ bifContourF Ω ε (-ψ) H τ ω = 0} =
                  {0, -ψ₁, ψ₁})) ∨
         (deriv (deriv τCurve) 0 < 0 ∧
            (∀ τ ∈ Set.Ico τStar (τStar + δτ),
              {ψ ∈ Set.Ioo (-δψ) δψ | ∃ ω ∈ Set.Ioo (ωStar - δω) (ωStar + δω),
                bifContourF Ω ε ψ H τ ω = 0 ∧ bifContourF Ω ε (-ψ) H τ ω = 0} = {0}) ∧
            (∃ η₀ ∈ Set.Ioo 0 δτ, ∀ τ ∈ Set.Ioo (τStar - η₀) τStar,
              ∃ ψ₁ ∈ Set.Ioo 0 δψ,
                {ψ ∈ Set.Ioo (-δψ) δψ | ∃ ω ∈ Set.Ioo (ωStar - δω) (ωStar + δω),
                  bifContourF Ω ε ψ H τ ω = 0 ∧ bifContourF Ω ε (-ψ) H τ ω = 0} =
                  {0, -ψ₁, ψ₁}))) := by
  let Fsum : (ℝ × ℝ) × ℝ → ℝ := fun q ↦
    q.2 - (1 / (2 * Ω)) *
      (H (q.1.2 - q.2 * (ε * Ω * q.1.1) - Ω * q.1.1) +
       H (-q.1.2 - q.2 * (ε * Ω * q.1.1) - Ω * q.1.1))
  have hFsum_cd : ContDiff ℝ 4 Fsum := by
    have ha : ContDiff ℝ 4 (fun q : (ℝ × ℝ) × ℝ ↦
        q.1.2 - q.2 * (ε * Ω * q.1.1) - Ω * q.1.1) :=
      ((contDiff_snd.comp contDiff_fst).sub
        (contDiff_snd.mul (contDiff_const.mul (contDiff_fst.comp contDiff_fst)))).sub
        (contDiff_const.mul (contDiff_fst.comp contDiff_fst))
    have hb : ContDiff ℝ 4 (fun q : (ℝ × ℝ) × ℝ ↦
        -q.1.2 - q.2 * (ε * Ω * q.1.1) - Ω * q.1.1) :=
      ((contDiff_snd.comp contDiff_fst).neg.sub
        (contDiff_snd.mul (contDiff_const.mul (contDiff_fst.comp contDiff_fst)))).sub
        (contDiff_const.mul (contDiff_fst.comp contDiff_fst))
    exact contDiff_snd.sub (contDiff_const.mul ((hH.comp ha).add (hH.comp hb)))
  let q₀ : (ℝ × ℝ) × ℝ := ((τStar, 0), ωStar)
  have hFsum_at : ContDiffAt ℝ 4 Fsum q₀ := hFsum_cd.contDiffAt (n := 4)
  have hFsum_q₀ : Fsum q₀ = 0 := by
    rw [bifContourF_apply] at hF
    dsimp [Fsum, q₀]
    rw [neg_zero]
    have hΩ_ne : Ω ≠ 0 := hΩ.ne'
    have h2 : (1 / (2 * Ω)) * (H (0 - ωStar * (ε * Ω * τStar) - Ω * τStar) +
        H (0 - ωStar * (ε * Ω * τStar) - Ω * τStar)) =
        (1 / Ω) * H (0 - ωStar * (ε * Ω * τStar) - Ω * τStar) := by
      field_simp; ring
    linarith
  have hd_zero : deriv H (-ωStar * (ε * Ω * τStar) - Ω * τStar) = 0 := by
    have h := (isBifurcationCondOne_iff Ω ε τStar ωStar 0 H).mp hcond |>.2
    rw [zero_sub] at h
    convert h using 2
    ring
  have hH_c1 : ContDiff ℝ 1 H := hH.of_le (by norm_num)
  have hH_c2 : ContDiff ℝ 2 H := hH.of_le (by norm_num)
  have hH0 : Differentiable ℝ H := hH_c1.differentiable one_ne_zero
  have hH1 : Differentiable ℝ (deriv H) := hH_c2.differentiable_deriv_two
  have hFsum_dω : HasDerivAt (fun ω' ↦ Fsum ((τStar, 0), ω')) 1 ωStar := by
    have heq : (fun ω' ↦ Fsum ((τStar, 0), ω')) = fun ω' ↦ bifContourF Ω ε 0 H τStar ω' :=
      funext fun ω' ↦ by
        simp only [Fsum, bifContourF_apply, neg_zero]
        ring
    rw [heq]
    have h1 := hasDerivAt_bifContourF_omega (ε := ε) (ψ := 0) (τ := τStar) (ω := ωStar) hΩ.ne'
      (hH0 _)
    simp only [zero_sub] at h1
    rw [show -(ωStar * (ε * Ω * τStar)) = -ωStar * (ε * Ω * τStar) by ring,
      hd_zero, mul_zero, add_zero] at h1
    exact h1
  have hfderiv_inr :
      (fderiv ℝ Fsum q₀ ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ) =
        ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext_ring
    have hcomp : HasDerivAt (fun ω' ↦ Fsum ((τStar, 0), ω'))
        (fderiv ℝ Fsum q₀ ((0, 0), 1)) ωStar :=
      (hFsum_at.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt ωStar
        ((hasDerivAt_const ωStar (τStar, (0 : ℝ))).prodMk (hasDerivAt_id ωStar))
    have h0 : ((0 : ℝ × ℝ), (1 : ℝ)) = ((0, 0), 1) := rfl
    simpa [ContinuousLinearMap.inr_apply, h0] using hcomp.unique hFsum_dω
  have hinv : (fderiv ℝ Fsum q₀ ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ ℝ, hfderiv_inr.symm⟩
  obtain ⟨U₀, hU₀_open, hq₀_U₀, hωSurf_cd⟩ :=
    hFsum_cd.contDiffOn.exists_isOpen_contDiffOn_implicitFunction
      isOpen_univ (Set.mem_univ q₀) (by decide) hinv
  let ωSurf : ℝ × ℝ → ℝ := hFsum_at.implicitFunction (by decide) hinv
  have hω0 : ωSurf (τStar, 0) = ωStar := hFsum_at.implicitFunction_apply_self (by decide) hinv
  have hωSurf_at : ContDiffAt ℝ 4 ωSurf (τStar, 0) :=
    hωSurf_cd.contDiffAt (hU₀_open.mem_nhds hq₀_U₀)
  have hev_iff := hFsum_at.eventually_apply_eq_iff_implicitFunction (by decide) hinv
  have hFsum_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (τStar, 0), Fsum (p, ωSurf p) = 0 := by
    have htend : Filter.Tendsto (fun p : ℝ × ℝ ↦ (p, ωSurf p)) (𝓝 (τStar, 0)) (𝓝 q₀) := by
      simpa [q₀, hω0] using (continuousAt_id.prodMk hωSurf_at.continuousAt).tendsto
    filter_upwards [htend.eventually hev_iff] with p hp
    rw [hp.mpr rfl, hFsum_q₀]
  have hbox_cond : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (τStar, ωStar, 0),
      (p.1, p.2.2) ∈ U₀ ∧ Fsum ((p.1, p.2.2), ωSurf (p.1, p.2.2)) = 0 ∧
      (Fsum ((p.1, p.2.2), p.2.1) = 0 ↔ ωSurf (p.1, p.2.2) = p.2.1) := by
    have hmap : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ ((p.1, p.2.2), p.2.1))
        (τStar, ωStar, 0) :=
      (continuousAt_fst.prodMk (continuousAt_snd.comp continuousAt_snd)).prodMk
        (continuousAt_fst.comp continuousAt_snd)
    have hmap2 : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.2)) (τStar, ωStar, 0) :=
      continuousAt_fst.prodMk (continuousAt_snd.comp continuousAt_snd)
    exact (hmap2.tendsto.eventually (hU₀_open.mem_nhds hq₀_U₀)).and
      ((hmap2.tendsto.eventually hFsum_ev).and
        (hmap.tendsto.eventually (by simpa [hFsum_q₀] using hev_iff)))
  obtain ⟨r_b, hr_b_pos, hr_b_ball⟩ := Metric.mem_nhds_iff.mp hbox_cond
  obtain ⟨r_c, hr_c_pos, hr_c_ball⟩ := Metric.mem_nhds_iff.mp
    (hωSurf_at.continuousAt.eventually
      (Metric.ball_mem_nhds (ωSurf (τStar, 0)) (half_pos hr_b_pos)))
  let r₀ : ℝ := min (r_b / 2) (r_c / 2)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hr_b_pos) (half_pos hr_c_pos)
  let S : Set (ℝ × ℝ) := Set.Ioo (τStar - r₀) (τStar + r₀) ×ˢ Set.Ioo (-r₀) r₀
  have hS_open : IsOpen S := isOpen_Ioo.prod isOpen_Ioo
  have hmem_S : (τStar, (0 : ℝ)) ∈ S :=
    ⟨⟨sub_lt_self τStar hr₀_pos, lt_add_of_pos_right τStar hr₀_pos⟩,
      neg_lt_zero.mpr hr₀_pos, hr₀_pos⟩
  have hS_sub_U₀ : S ⊆ U₀ := fun p hp ↦ (hr_b_ball (a := (p.1, ωStar, p.2)) (by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff,
      Real.dist_eq, Real.dist_eq, Real.dist_eq]
    dsimp only
    rw [sub_self, abs_zero, sub_zero]
    exact ⟨by rw [abs_lt]; constructor <;>
        linarith [hp.1.1, hp.1.2, min_le_left (r_b / 2) (r_c / 2)],
      ⟨hr_b_pos, by rw [abs_lt]; constructor <;>
        linarith [hp.2.1, hp.2.2, min_le_left (r_b / 2) (r_c / 2)]⟩⟩)).1
  have hS_Fsum : ∀ p ∈ S, Fsum (p, ωSurf p) = 0 := fun p hp ↦
    (hr_b_ball (a := (p.1, ωStar, p.2)) (by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff,
        Real.dist_eq, Real.dist_eq, Real.dist_eq]
      dsimp only
      rw [sub_self, abs_zero, sub_zero]
      exact ⟨by rw [abs_lt]; constructor <;>
          linarith [hp.1.1, hp.1.2, min_le_left (r_b / 2) (r_c / 2)],
        ⟨hr_b_pos, by rw [abs_lt]; constructor <;>
          linarith [hp.2.1, hp.2.2, min_le_left (r_b / 2) (r_c / 2)]⟩⟩)).2.1
  have hS_ω_ball : ∀ p ∈ S, |ωSurf p - ωStar| < r_b / 2 := fun p hp ↦ by
    have hmem_rc : p ∈ Metric.ball (τStar, (0 : ℝ)) r_c := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]
      exact ⟨by rw [abs_lt]; constructor <;>
          linarith [hp.1.1, hp.1.2, min_le_right (r_b / 2) (r_c / 2)],
        by rw [abs_lt]; constructor <;>
          linarith [hp.2.1, hp.2.2, min_le_right (r_b / 2) (r_c / 2)]⟩
    have hb : ωSurf p ∈ Metric.ball (ωSurf (τStar, 0)) (r_b / 2) := hr_c_ball hmem_rc
    rw [hω0, Metric.mem_ball, Real.dist_eq] at hb
    exact hb
  have hS_even : ∀ p ∈ S, ωSurf (p.1, -p.2) = ωSurf p := fun p hp ↦ by
    have hneg_mem : (p.1, -p.2) ∈ S := ⟨hp.1, by linarith [hp.2.2], by linarith [hp.2.1]⟩
    have hF_sym : Fsum ((p.1, -p.2), ωSurf p) = 0 := by
      have h0 := hS_Fsum p hp
      simpa [Fsum, neg_neg, add_comm] using h0
    have hbox := hr_b_ball (a := (p.1, ωSurf p, -p.2)) (by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff,
        Real.dist_eq, Real.dist_eq, Real.dist_eq]
      dsimp only
      rw [sub_zero, abs_neg]
      exact ⟨by rw [abs_lt]; constructor <;>
          linarith [hp.1.1, hp.1.2, min_le_left (r_b / 2) (r_c / 2)],
        ⟨lt_trans (hS_ω_ball p hp) (half_lt_self hr_b_pos),
         by rw [abs_lt]; constructor <;>
          linarith [hp.2.1, hp.2.2, min_le_left (r_b / 2) (r_c / 2)]⟩⟩)
    exact hbox.2.2.mp hF_sym
  have hlock_iff_Fsum_diff : ∀ τ ω ψ : ℝ,
      (bifContourF Ω ε ψ H τ ω = 0 ∧ bifContourF Ω ε (-ψ) H τ ω = 0) ↔
        (Fsum ((τ, ψ), ω) = 0 ∧
          H (ψ - ω * (ε * Ω * τ) - Ω * τ) - H (-ψ - ω * (ε * Ω * τ) - Ω * τ) = 0) := by
    intro τ ω ψ
    simp only [bifContourF_apply, Fsum]
    have hΩ_ne : Ω ≠ 0 := hΩ.ne'
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by linear_combination (h1 + h2) / 2, ?_⟩
      have hmul : (1 / Ω) *
          (H (ψ - ω * (ε * Ω * τ) - Ω * τ) - H (-ψ - ω * (ε * Ω * τ) - Ω * τ)) = 0 := by
        linear_combination h2 - h1
      exact (mul_eq_zero.mp hmul).resolve_left (one_div_ne_zero hΩ_ne)
    · rintro ⟨hs, hd⟩
      refine ⟨?_, ?_⟩
      · linear_combination hs - (1 / (2 * Ω)) * hd
      · linear_combination hs + (1 / (2 * Ω)) * hd
  let ω₀ : ℝ → ℝ := fun τ ↦ ωSurf (τ, 0)
  have hω₀_at : ContDiffAt ℝ 4 ω₀ τStar :=
    hωSurf_at.comp τStar (contDiffAt_id.prodMk contDiffAt_const)
  have hω₀_star : ω₀ τStar = ωStar := hω0
  have hω₀_ev0 : (fun τ ↦ bifContourF Ω ε 0 H τ (ω₀ τ)) =ᶠ[𝓝 τStar] fun _ ↦ (0 : ℝ) := by
    have hevS : ∀ᶠ τ in 𝓝 τStar, (τ, (0 : ℝ)) ∈ S :=
      (continuousAt_id.prodMk continuousAt_const).tendsto.eventually (hS_open.mem_nhds hmem_S)
    filter_upwards [hevS] with τ hτS
    have hFs := hS_Fsum (τ, 0) hτS
    have hΩ_ne : Ω ≠ 0 := hΩ.ne'
    rw [bifContourF_apply]
    dsimp [Fsum, ω₀] at hFs ⊢
    rw [neg_zero] at hFs
    have h2 : (1 / (2 * Ω)) * (H (0 - ωSurf (τ, 0) * (ε * Ω * τ) - Ω * τ) +
        H (0 - ωSurf (τ, 0) * (ε * Ω * τ) - Ω * τ)) =
        (1 / Ω) * H (0 - ωSurf (τ, 0) * (ε * Ω * τ) - Ω * τ) := by
      field_simp; ring
    linarith
  let α₀ : ℝ → ℝ := fun τ ↦ ω₀ τ * (ε * Ω * τ) + Ω * τ
  have hα₀_deriv : HasDerivAt α₀
      (deriv ω₀ τStar * (ε * Ω * τStar) + ωStar * (ε * Ω) + Ω) τStar := by
    have h1 := (hω₀_at.differentiableAt (by decide)).hasDerivAt.mul
      ((hasDerivAt_id τStar).const_mul (ε * Ω))
    simp only [id_eq] at h1
    rw [hω₀_star] at h1
    exact (h1.add ((hasDerivAt_id τStar).const_mul Ω)).congr_deriv (by ring)
  have harg_star : -α₀ τStar = -ωStar * (ε * Ω * τStar) - Ω * τStar := by
    dsimp [α₀]; rw [hω₀_star]; ring
  have hd_ω₀ : deriv ω₀ τStar = 0 := by
    have hH_negα : HasDerivAt (fun τ ↦ H (-α₀ τ)) 0 τStar := by
      have h1 := (hH0 (-α₀ τStar)).hasDerivAt.comp τStar hα₀_deriv.neg
      rwa [harg_star, hd_zero, zero_mul] at h1
    have hF_comp : HasDerivAt (fun τ ↦ bifContourF Ω ε 0 H τ (ω₀ τ))
        (deriv ω₀ τStar - (1 / Ω) * 0) τStar := by
      have heq : (fun τ ↦ bifContourF Ω ε 0 H τ (ω₀ τ)) = fun τ ↦ ω₀ τ - (1 / Ω) * H (-α₀ τ) :=
        funext fun τ ↦ by simp only [bifContourF_apply, zero_sub, α₀]; ring_nf
      rw [heq]
      exact (hω₀_at.differentiableAt (by decide)).hasDerivAt.sub (hH_negα.const_mul (1 / Ω))
    have hderiv0 : deriv (fun τ ↦ bifContourF Ω ε 0 H τ (ω₀ τ)) τStar = 0 := by
      rw [hω₀_ev0.deriv_eq, deriv_const']
    rw [hF_comp.deriv, mul_zero, sub_zero] at hderiv0
    exact hderiv0
  have hα₀_d : HasDerivAt α₀ (Ω * (1 + ε * ωStar)) τStar :=
    hα₀_deriv.congr_deriv (by rw [hd_ω₀]; ring)
  let ωSlice : ℝ → ℝ := fun ψ ↦ ωSurf (τStar, ψ)
  have hωSlice_at : ContDiffAt ℝ 4 ωSlice 0 :=
    hωSurf_at.comp (0 : ℝ) (contDiffAt_const.prodMk contDiffAt_id)
  have hωSlice_even : (fun ψ ↦ ωSlice (-ψ)) =ᶠ[𝓝 (0 : ℝ)] ωSlice := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr₀_pos) hr₀_pos] with ψ hψ
    exact hS_even (τStar, ψ) ⟨⟨sub_lt_self τStar hr₀_pos, lt_add_of_pos_right τStar hr₀_pos⟩, hψ⟩
  have hd1_ωSlice : deriv ωSlice 0 = 0 := by
    have hneg : HasDerivAt (fun ψ : ℝ ↦ ωSlice (-ψ)) (deriv ωSlice (-0) * (-1)) (0 : ℝ) := by
      have h0 : DifferentiableAt ℝ ωSlice (-0 : ℝ) := by
        rw [neg_zero]; exact hωSlice_at.differentiableAt (by decide)
      exact h0.hasDerivAt.comp (0 : ℝ) (hasDerivAt_id (0 : ℝ)).neg
    have hd := hωSlice_even.deriv_eq
    rw [hneg.deriv, neg_zero] at hd
    linarith
  have hd2_ωSlice : deriv (deriv ωSlice) 0 =
      (1 / Ω) * deriv (deriv H) (-ωStar * (ε * Ω * τStar) - Ω * τStar) := by
    let β : ℝ → ℝ := fun ψ ↦ ωSlice ψ * (ε * Ω * τStar) + Ω * τStar
    have hβ_at : ContDiffAt ℝ 4 β 0 :=
      (hωSlice_at.mul contDiffAt_const).add contDiffAt_const
    have hβ0 : β 0 = ωStar * (ε * Ω * τStar) + Ω * τStar := by simp [β, ωSlice, hω0]
    have hβ1 : deriv β 0 = 0 := by
      have hd := ((hωSlice_at.differentiableAt (by decide)).hasDerivAt.mul_const
        (ε * Ω * τStar)).add_const (Ω * τStar)
      rw [hd.deriv, hd1_ωSlice, zero_mul]
    have hFsum_slice_ev : (fun ψ ↦ Fsum ((τStar, ψ), ωSlice ψ)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr₀_pos) hr₀_pos] with ψ hψ
      exact hS_Fsum (τStar, ψ) ⟨⟨sub_lt_self τStar hr₀_pos, lt_add_of_pos_right τStar hr₀_pos⟩, hψ⟩
    have hβ_ev : ∀ᶠ ψ in 𝓝 (0 : ℝ), ContDiffAt ℝ 4 β ψ := hβ_at.eventually (by decide)
    have hβ1_ev : ∀ᶠ ψ in 𝓝 (0 : ℝ), DifferentiableAt ℝ β ψ :=
      hβ_ev.mono fun _ h ↦ h.differentiableAt (by decide)
    have hβ2_at : DifferentiableAt ℝ (deriv β) 0 :=
      ((hβ_at.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).derivWithin (m := 1)
        (by norm_num)).differentiableAt one_ne_zero
    have hω2_at : DifferentiableAt ℝ (deriv ωSlice) 0 :=
      ((hωSlice_at.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).derivWithin (m := 1)
        (by norm_num)).differentiableAt one_ne_zero
    have hd1_Fsum : deriv (fun ψ ↦ Fsum ((τStar, ψ), ωSlice ψ)) =ᶠ[𝓝 (0 : ℝ)]
        fun ψ ↦ deriv ωSlice ψ - (1 / (2 * Ω)) *
          (deriv H (ψ - β ψ) * (1 - deriv β ψ) + deriv H (-ψ - β ψ) * (-1 - deriv β ψ)) := by
      filter_upwards [hβ1_ev, (hωSlice_at.eventually (by decide)).mono fun _ h ↦
        h.differentiableAt (by decide)] with ψ hβd hωd
      have hfeq : (fun x ↦ Fsum ((τStar, x), ωSlice x)) =
          fun x ↦ ωSlice x - (1 / (2 * Ω)) * (H (x - β x) + H (-x - β x)) := funext fun x ↦ by
        simp only [Fsum, β]; ring_nf
      rw [hfeq]
      have ha := (hH0 (ψ - β ψ)).hasDerivAt.comp ψ ((hasDerivAt_id ψ).sub hβd.hasDerivAt)
      have hb := (hH0 (-ψ - β ψ)).hasDerivAt.comp ψ ((hasDerivAt_id ψ).neg.sub hβd.hasDerivAt)
      exact (hωd.hasDerivAt.sub ((ha.add hb).const_mul (1 / (2 * Ω)))).deriv
    have hd2_zero : deriv (deriv (fun ψ ↦ Fsum ((τStar, ψ), ωSlice ψ))) 0 = 0 := by
      rw [hFsum_slice_ev.deriv.deriv_eq]
      simp
    rw [hd1_Fsum.deriv_eq] at hd2_zero
    have h1 : HasDerivAt β (deriv β 0) (0 : ℝ) := hβ1_ev.self_of_nhds.hasDerivAt
    have hsub1 : HasDerivAt (fun ψ : ℝ ↦ ψ - β ψ) (1 - deriv β 0) (0 : ℝ) :=
      (hasDerivAt_id (0 : ℝ)).sub h1
    have hsub2 : HasDerivAt (fun ψ : ℝ ↦ -ψ - β ψ) (-1 - deriv β 0) (0 : ℝ) :=
      (hasDerivAt_id (0 : ℝ)).neg.sub h1
    have hA1 : HasDerivAt (fun ψ : ℝ ↦ deriv H (ψ - β ψ))
        (deriv (deriv H) ((0 : ℝ) - β 0) * (1 - deriv β 0)) (0 : ℝ) :=
      ((hH1 ((0 : ℝ) - β 0)).hasDerivAt.comp (0 : ℝ) hsub1).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hA2 : HasDerivAt (fun ψ : ℝ ↦ 1 - deriv β ψ) (-deriv (deriv β) 0) (0 : ℝ) :=
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hβ2_at.hasDerivAt).congr_deriv (by ring)
    have hA : HasDerivAt (fun ψ : ℝ ↦ deriv H (ψ - β ψ) * (1 - deriv β ψ))
        ((deriv (deriv H) ((0 : ℝ) - β 0) * (1 - deriv β 0)) * (1 - deriv β 0) +
          deriv H ((0 : ℝ) - β 0) * (-deriv (deriv β) 0)) (0 : ℝ) :=
      (hA1.mul hA2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hB1 : HasDerivAt (fun ψ : ℝ ↦ deriv H (-ψ - β ψ))
        (deriv (deriv H) (-(0 : ℝ) - β 0) * (-1 - deriv β 0)) (0 : ℝ) :=
      ((hH1 (-(0 : ℝ) - β 0)).hasDerivAt.comp (0 : ℝ) hsub2).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hB2 : HasDerivAt (fun ψ : ℝ ↦ -1 - deriv β ψ) (-deriv (deriv β) 0) (0 : ℝ) :=
      ((hasDerivAt_const (0 : ℝ) (-1 : ℝ)).sub hβ2_at.hasDerivAt).congr_deriv (by ring)
    have hB : HasDerivAt (fun ψ : ℝ ↦ deriv H (-ψ - β ψ) * (-1 - deriv β ψ))
        ((deriv (deriv H) (-(0 : ℝ) - β 0) * (-1 - deriv β 0)) * (-1 - deriv β 0) +
          deriv H (-(0 : ℝ) - β 0) * (-deriv (deriv β) 0)) (0 : ℝ) :=
      (hB1.mul hB2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have htot : HasDerivAt
        (fun ψ ↦ deriv ωSlice ψ - (1 / (2 * Ω)) *
          (deriv H (ψ - β ψ) * (1 - deriv β ψ) + deriv H (-ψ - β ψ) * (-1 - deriv β ψ)))
        (deriv (deriv ωSlice) 0 - (1 / (2 * Ω)) *
          (((deriv (deriv H) ((0 : ℝ) - β 0) * (1 - deriv β 0)) * (1 - deriv β 0) +
              deriv H ((0 : ℝ) - β 0) * (-deriv (deriv β) 0)) +
            ((deriv (deriv H) (-(0 : ℝ) - β 0) * (-1 - deriv β 0)) * (-1 - deriv β 0) +
              deriv H (-(0 : ℝ) - β 0) * (-deriv (deriv β) 0)))) 0 :=
      (hω2_at.hasDerivAt.sub ((hA.add hB).const_mul (1 / (2 * Ω)))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    rw [htot.deriv, hβ0, hβ1] at hd2_zero
    have hneg_eq : (0 : ℝ) - (ωStar * (ε * Ω * τStar) + Ω * τStar) =
        -ωStar * (ε * Ω * τStar) - Ω * τStar := by ring
    have hneg_eq2 : -(0 : ℝ) - (ωStar * (ε * Ω * τStar) + Ω * τStar) =
        -ωStar * (ε * Ω * τStar) - Ω * τStar := by ring
    rw [hneg_eq, hneg_eq2, hd_zero] at hd2_zero
    have hΩ_ne : Ω ≠ 0 := hΩ.ne'
    have hsimpl : deriv (deriv ωSlice) 0 -
        1 / (2 * Ω) * (deriv (deriv H) (-ωStar * (ε * Ω * τStar) - Ω * τStar) * 1 * 1 + 0 +
          (deriv (deriv H) (-ωStar * (ε * Ω * τStar) - Ω * τStar) * -1 * -1 + 0)) =
        deriv (deriv ωSlice) 0 -
          (1 / Ω) * deriv (deriv H) (-ωStar * (ε * Ω * τStar) - Ω * τStar) := by
      field_simp
      ring
    linarith [hd2_zero, hsimpl]
  let g : ℝ × ℝ → ℝ := fun p ↦
    H (p.2 - ωSurf p * (ε * Ω * p.1) - Ω * p.1) - H (-p.2 - ωSurf p * (ε * Ω * p.1) - Ω * p.1)
  have hg_cd : ContDiffOn ℝ ((3 : ℕ∞) + 1 : ℕ∞) g S := by
    have hω_S : ContDiffOn ℝ 4 ωSurf S := hωSurf_cd.mono hS_sub_U₀
    have hα_S : ContDiffOn ℝ 4 (fun p : ℝ × ℝ ↦ ωSurf p * (ε * Ω * p.1) + Ω * p.1) S :=
      (hω_S.mul (contDiffOn_const.mul contDiff_fst.contDiffOn)).add
        (contDiffOn_const.mul contDiff_fst.contDiffOn)
    have heq_g : g = fun p ↦ H (p.2 - (ωSurf p * (ε * Ω * p.1) + Ω * p.1)) -
        H (-p.2 - (ωSurf p * (ε * Ω * p.1) + Ω * p.1)) := funext fun p ↦ by
      simp only [g]; ring_nf
    rw [heq_g]
    exact (hH.comp_contDiffOn (contDiff_snd.contDiffOn.sub hα_S)).sub
      (hH.comp_contDiffOn (contDiff_snd.neg.contDiffOn.sub hα_S))
  have hg0 : ∀ τ, (τ, (0 : ℝ)) ∈ S → g (τ, 0) = 0 := fun τ _ ↦ by simp [g]
  have hodd_g : ∀ τ ψ : ℝ, (τ, ψ) ∈ S → g (τ, -ψ) = -g (τ, ψ) := fun τ ψ hp ↦ by
    simp only [g, neg_neg, hS_even (τ, ψ) hp]
    ring
  have hderiv_g_zero : ∀ τ ∈ Set.Ioo (τStar - r₀) (τStar + r₀),
      deriv (fun ψ ↦ g (τ, ψ)) 0 = 2 * deriv H (-α₀ τ) := by
    intro τ hτ_in
    let βτ : ℝ → ℝ := fun ψ ↦ ωSurf (τ, ψ) * (ε * Ω * τ) + Ω * τ
    have hτ0_S : (τ, (0 : ℝ)) ∈ S := ⟨hτ_in, neg_lt_zero.mpr hr₀_pos, hr₀_pos⟩
    have hωτ_at : ContDiffAt ℝ 4 (fun ψ ↦ ωSurf (τ, ψ)) 0 :=
      (hωSurf_cd.contDiffAt (hU₀_open.mem_nhds (hS_sub_U₀ hτ0_S))).comp (0 : ℝ)
        (contDiffAt_const.prodMk contDiffAt_id)
    have hωτ_even : (fun ψ ↦ ωSurf (τ, -ψ)) =ᶠ[𝓝 (0 : ℝ)] fun ψ ↦ ωSurf (τ, ψ) := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr₀_pos) hr₀_pos] with ψ hψ
      exact hS_even (τ, ψ) ⟨hτ_in, hψ⟩
    have hdωτ : deriv (fun ψ ↦ ωSurf (τ, ψ)) 0 = 0 := by
      have h0 : DifferentiableAt ℝ (fun ψ ↦ ωSurf (τ, ψ)) (-0 : ℝ) := by
        rw [neg_zero]; exact hωτ_at.differentiableAt (by decide)
      have hneg : HasDerivAt (fun ψ : ℝ ↦ ωSurf (τ, -ψ))
          (deriv (fun ψ ↦ ωSurf (τ, ψ)) (-0) * (-1)) (0 : ℝ) :=
        (h0.hasDerivAt.comp (0 : ℝ) (hasDerivAt_id (0 : ℝ)).neg).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      have hd := hωτ_even.deriv_eq
      rw [hneg.deriv, neg_zero] at hd
      linarith
    have hβτ_at : ContDiffAt ℝ 4 βτ 0 := (hωτ_at.mul contDiffAt_const).add contDiffAt_const
    have hβτ1 : deriv βτ 0 = 0 := by
      have hd := ((hωτ_at.differentiableAt (by decide)).hasDerivAt.mul_const (ε * Ω * τ)).add_const
        (Ω * τ)
      rw [hd.deriv, hdωτ, zero_mul]
    have hfun : (fun ψ ↦ g (τ, ψ)) = fun ψ ↦ H (ψ - βτ ψ) - H (-ψ - βτ ψ) := funext fun ψ ↦ by
      simp only [g, βτ]; ring_nf
    rw [hfun]
    exact (deriv_iterated_two_of_comp_even hH hβτ_at (α₀ := α₀ τ) rfl hβτ1 rfl).1
  have hg_du0 : deriv (fun ψ ↦ g (τStar, ψ)) 0 = 0 := by
    rw [hderiv_g_zero τStar ⟨sub_lt_self τStar hr₀_pos, lt_add_of_pos_right τStar hr₀_pos⟩,
      harg_star, hd_zero, mul_zero]
  have hg_trans : deriv (fun τ ↦ deriv (fun ψ ↦ g (τ, ψ)) 0) τStar ≠ 0 := by
    have hev : (fun τ ↦ deriv (fun ψ ↦ g (τ, ψ)) 0) =ᶠ[𝓝 τStar]
        fun τ ↦ 2 * (deriv H ∘ fun s ↦ -α₀ s) τ := by
      filter_upwards [Ioo_mem_nhds (sub_lt_self τStar hr₀_pos) (lt_add_of_pos_right τStar hr₀_pos)]
        with τ hτ_in
      exact hderiv_g_zero τ hτ_in
    have hd_comp : HasDerivAt (fun τ ↦ 2 * (deriv H ∘ fun s ↦ -α₀ s) τ)
        (2 * (deriv (deriv H) (-α₀ τStar) * (-(Ω * (1 + ε * ωStar))))) τStar :=
      ((hH1 (-α₀ τStar)).hasDerivAt.comp τStar hα₀_d.neg).const_mul 2
    rw [hev.deriv_eq, hd_comp.deriv, harg_star]
    exact mul_ne_zero two_ne_zero
      (mul_ne_zero hH2 (neg_ne_zero.mpr (mul_ne_zero hΩ.ne' hω_ne)))
  let βStar : ℝ → ℝ := fun ψ ↦ ωSlice ψ * (ε * Ω * τStar) + Ω * τStar
  have hβStar_at : ContDiffAt ℝ 4 βStar 0 := (hωSlice_at.mul contDiffAt_const).add contDiffAt_const
  have hβStar0 : βStar 0 = α₀ τStar := by simp [βStar, ωSlice, α₀, ω₀]
  have hβStar1 : deriv βStar 0 = 0 := by
    have hd := ((hωSlice_at.differentiableAt (by decide)).hasDerivAt.mul_const
      (ε * Ω * τStar)).add_const (Ω * τStar)
    rw [hd.deriv, hd1_ωSlice, zero_mul]
  have hβStar2 : deriv (deriv βStar) 0 =
      ε * τStar * deriv (deriv H) (-ωStar * (ε * Ω * τStar) - Ω * τStar) := by
    have hev : deriv βStar =ᶠ[𝓝 (0 : ℝ)] fun ψ ↦ deriv ωSlice ψ * (ε * Ω * τStar) := by
      filter_upwards [(hωSlice_at.eventually (by decide)).mono fun _ h ↦
        h.differentiableAt (by decide)] with ψ hψ
      exact ((hψ.hasDerivAt.mul_const (ε * Ω * τStar)).add_const (Ω * τStar)).deriv
    rw [hev.deriv_eq]
    have hω2 : DifferentiableAt ℝ (deriv ωSlice) 0 :=
      ((hωSlice_at.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).derivWithin (m := 1)
        (by norm_num)).differentiableAt one_ne_zero
    rw [(hω2.hasDerivAt.mul_const (ε * Ω * τStar)).deriv, hd2_ωSlice]
    have hΩ_ne : Ω ≠ 0 := hΩ.ne'
    field_simp
  have hg_slice : (fun ψ ↦ g (τStar, ψ)) = fun ψ ↦ H (ψ - βStar ψ) - H (-ψ - βStar ψ) :=
    funext fun ψ ↦ by simp only [g, βStar, ωSlice]; ring_nf
  have hslice_derivs := deriv_iterated_two_of_comp_even hH hβStar_at hβStar0 hβStar1 hβStar2
  have hg_uu0 : deriv (deriv (fun ψ ↦ g (τStar, ψ))) 0 = 0 := by
    rw [hg_slice]; exact hslice_derivs.2.1
  have hg_uuu : iteratedDeriv 3 (fun ψ ↦ g (τStar, ψ)) 0 ≠ 0 := by
    rw [hg_slice, hslice_derivs.2.2, harg_star]
    have hfactor : 2 * iteratedDeriv 3 H (-ωStar * (ε * Ω * τStar) - Ω * τStar) -
        6 * (ε * τStar * deriv (deriv H) (-ωStar * (ε * Ω * τStar) - Ω * τStar)) *
          deriv (deriv H) (-ωStar * (ε * Ω * τStar) - Ω * τStar) =
        6 * ((1 / 3) * iteratedDeriv 3 H (-ωStar * (ε * Ω * τStar) - Ω * τStar) -
          ε * τStar * (deriv (deriv H) (-ωStar * (ε * Ω * τStar) - Ω * τStar)) ^ 2) := by
      ring
    rw [hfactor]
    exact mul_ne_zero (by norm_num) hcubic
  obtain ⟨ε₀, hε₀, η₀, hη₀, hsub_S₀, μCurve, hμC, hμC0, hμC_mem, hμC_sol, hG_iff, _, _⟩ :=
    Bifurcation.exists_secondary_branch_of_dividedSlope hS_open hmem_S
      (by norm_num : (1 : ℕ∞) ≤ 3) hg_cd hg0 hg_du0 hg_trans
  have hμC_at0 : ContDiffAt ℝ 3 μCurve 0 :=
    hμC.contDiffAt (Ioo_mem_nhds (neg_lt_zero.mpr hε₀) hε₀)
  obtain ⟨hd1, _, hd2_ne⟩ := Bifurcation.deriv_deriv_secondary_branch_of_pitchfork
    hS_open hmem_S (hg_cd.of_le (by norm_num)) hg0 hg_trans hg_uu0 hg_uuu
    (hμC_at0.of_le (by norm_num)) hμC0
    (Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hε₀) hε₀) fun ψ hψ ↦
      (hG_iff (μCurve ψ) (hμC_mem ψ hψ) ψ hψ).mpr rfl)
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.mem_nhds_iff.mp
    (hμC_at0.continuousAt.eventually (lt_mem_nhds (hμC0.symm ▸ hτ)))
  let ε₁ := min ε₀ r₁
  have hε₁_pos : 0 < ε₁ := lt_min hε₀ hr₁_pos
  let S₁ : Set (ℝ × ℝ) := Set.Ioo (τStar - η₀) (τStar + η₀) ×ˢ Set.Ioo (-ε₁) ε₁
  have hS₁_sub : S₁ ⊆ S := fun ⟨τ, ψ⟩ ⟨hτ_in, hψ_in⟩ ↦ hsub_S₀ ⟨hτ_in,
    ⟨by linarith [hψ_in.1, min_le_left ε₀ r₁], by linarith [hψ_in.2, min_le_left ε₀ r₁]⟩⟩
  have hpitch_ne : -iteratedDeriv 3 (fun ψ ↦ g (τStar, ψ)) 0 /
      (3 * deriv (fun τ ↦ deriv (fun ψ ↦ g (τ, ψ)) 0) τStar) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr hg_uuu) (mul_ne_zero (by norm_num) hg_trans)
  let δω : ℝ := r_b / 2
  have hδω_pos : 0 < δω := half_pos hr_b_pos
  have finish : ∀ δψ > (0 : ℝ), ∀ δτ > (0 : ℝ),
      Set.Ioo (τStar - δτ) (τStar + δτ) ×ˢ Set.Ioo (-δψ) δψ ⊆ S₁ →
      ContDiffOn ℝ 4 ωSurf (Set.Ioo (τStar - δτ) (τStar + δτ) ×ˢ Set.Ioo (-δψ) δψ) ∧
      (∀ τ ∈ Set.Ioo (τStar - δτ) (τStar + δτ), ∀ ψ ∈ Set.Ioo (-δψ) δψ,
        ωSurf (τ, -ψ) = ωSurf (τ, ψ)) ∧
      (∀ τ ∈ Set.Ioo (τStar - δτ) (τStar + δτ),
        bifContourF Ω ε 0 H τ (ωSurf (τ, 0)) = 0) ∧
      ContDiffOn ℝ 3 μCurve (Set.Ioo (-δψ) δψ) ∧
      (∀ ψ ∈ Set.Ioo (-δψ) δψ, 0 < μCurve ψ) ∧
      (∀ ψ ∈ Set.Ioo (-δψ) δψ, μCurve (-ψ) = μCurve ψ) ∧
      (∀ ψ ∈ Set.Ioo (-δψ) δψ,
        bifContourF Ω ε ψ H (μCurve ψ) (ωSurf (μCurve ψ, ψ)) = 0 ∧
        bifContourF Ω ε (-ψ) H (μCurve ψ) (ωSurf (μCurve ψ, ψ)) = 0) ∧
      (∀ τ ∈ Set.Ioo (τStar - δτ) (τStar + δτ),
        ∀ ω ∈ Set.Ioo (ωStar - δω) (ωStar + δω),
          ∀ ψ ∈ Set.Ioo (-δψ) δψ,
            (bifContourF Ω ε ψ H τ ω = 0 ∧ bifContourF Ω ε (-ψ) H τ ω = 0) ↔
              (ω = ωSurf (τ, ψ) ∧ g (τ, ψ) = 0)) ∧
      (∀ τ ∈ Set.Ioo (τStar - δτ) (τStar + δτ),
        {ψ ∈ Set.Ioo (-δψ) δψ | ∃ ω ∈ Set.Ioo (ωStar - δω) (ωStar + δω),
          bifContourF Ω ε ψ H τ ω = 0 ∧ bifContourF Ω ε (-ψ) H τ ω = 0} =
          {ψ ∈ Set.Ioo (-δψ) δψ | g (τ, ψ) = 0}) := by
    intro δψ hδψ δτ hδτ hsub_S₁
    have hsub_S : Set.Ioo (τStar - δτ) (τStar + δτ) ×ˢ Set.Ioo (-δψ) δψ ⊆ S :=
      hsub_S₁.trans hS₁_sub
    have hsub_ε₀ : Set.Ioo (-δψ) δψ ⊆ Set.Ioo (-ε₀) ε₀ := fun ψ hψ ↦ by
      have hp : (τStar, ψ) ∈ Set.Ioo (τStar - δτ) (τStar + δτ) ×ˢ Set.Ioo (-δψ) δψ :=
        ⟨⟨sub_lt_self τStar hδτ, lt_add_of_pos_right τStar hδτ⟩, hψ⟩
      have h1 := (hsub_S₁ hp).2
      exact ⟨by linarith [h1.1, min_le_left ε₀ r₁], by linarith [h1.2, min_le_left ε₀ r₁]⟩
    have hbox_iff : ∀ τ ∈ Set.Ioo (τStar - δτ) (τStar + δτ),
        ∀ ω ∈ Set.Ioo (ωStar - δω) (ωStar + δω),
          ∀ ψ ∈ Set.Ioo (-δψ) δψ,
            (bifContourF Ω ε ψ H τ ω = 0 ∧ bifContourF Ω ε (-ψ) H τ ω = 0) ↔
              (ω = ωSurf (τ, ψ) ∧ g (τ, ψ) = 0) := by
      intro τ hτ_in ω hω_in ψ hψ_in
      have hpS : (τ, ψ) ∈ S := hsub_S ⟨hτ_in, hψ_in⟩
      have hbox := hr_b_ball (a := (τ, ω, ψ)) (by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff,
          Real.dist_eq, Real.dist_eq, Real.dist_eq]
        dsimp only
        rw [sub_zero]
        exact ⟨by rw [abs_lt]; constructor <;>
            linarith [hpS.1.1, hpS.1.2, min_le_left (r_b / 2) (r_c / 2)],
          ⟨by rw [abs_lt]; constructor <;> linarith [hω_in.1, hω_in.2, show δω = r_b / 2 from rfl],
           by rw [abs_lt]; constructor <;>
            linarith [hpS.2.1, hpS.2.2, min_le_left (r_b / 2) (r_c / 2)]⟩⟩)
      rw [hlock_iff_Fsum_diff, hbox.2.2]
      constructor
      · rintro ⟨hωeq, hd⟩
        refine ⟨hωeq.symm, ?_⟩
        dsimp only [g]
        rw [hωeq]
        exact hd
      · rintro ⟨rfl, hd⟩
        exact ⟨rfl, hd⟩
    refine ⟨hωSurf_cd.mono (hsub_S.trans hS_sub_U₀),
      fun τ hτ_in ψ hψ_in ↦ hS_even (τ, ψ) (hsub_S ⟨hτ_in, hψ_in⟩),
      fun τ hτ_in ↦ ?_,
      hμC.mono hsub_ε₀,
      fun ψ hψ ↦ hr₁_ball ?_,
      fun ψ hψ ↦ Bifurcation.secondary_branch_even_of_odd hS_open hsub_S₀ hodd_g hμC_mem hG_iff ψ
        (hsub_ε₀ hψ),
      fun ψ hψ ↦ ?_,
      hbox_iff,
      fun τ hτ_in ↦ ?_⟩
    · have hpS : (τ, (0 : ℝ)) ∈ S := hsub_S ⟨hτ_in, neg_lt_zero.mpr hδψ, hδψ⟩
      exact ((hlock_iff_Fsum_diff τ (ωSurf (τ, 0)) 0).mpr ⟨hS_Fsum (τ, 0) hpS, by simp⟩).1
    · have hp : (τStar, ψ) ∈ Set.Ioo (τStar - δτ) (τStar + δτ) ×ˢ Set.Ioo (-δψ) δψ :=
        ⟨⟨sub_lt_self τStar hδτ, lt_add_of_pos_right τStar hδτ⟩, hψ⟩
      have h1 := (hsub_S₁ hp).2
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [h1.1, min_le_right ε₀ r₁], by linarith [h1.2, min_le_right ε₀ r₁]⟩
    · have hpS : (μCurve ψ, ψ) ∈ S := hsub_S₀ ⟨hμC_mem ψ (hsub_ε₀ hψ), hsub_ε₀ hψ⟩
      exact (hlock_iff_Fsum_diff (μCurve ψ) (ωSurf (μCurve ψ, ψ)) ψ).mpr
        ⟨hS_Fsum (μCurve ψ, ψ) hpS, hμC_sol ψ (hsub_ε₀ hψ)⟩
    · ext ψ
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hψ_in, ω, hω_in, hlock⟩
        exact ⟨hψ_in, ((hbox_iff τ hτ_in ω hω_in ψ hψ_in).mp hlock).2⟩
      · rintro ⟨hψ_in, hg_eq⟩
        have hω_ball := hS_ω_ball (τ, ψ) (hsub_S ⟨hτ_in, hψ_in⟩)
        have hω_in : ωSurf (τ, ψ) ∈ Set.Ioo (ωStar - δω) (ωStar + δω) := by
          rcases abs_lt.mp hω_ball with ⟨hlo, hhi⟩
          exact ⟨by linarith [show δω = r_b / 2 from rfl], by linarith [show δω = r_b / 2 from rfl]⟩
        exact ⟨hψ_in, ωSurf (τ, ψ), hω_in, (hbox_iff τ hτ_in (ωSurf (τ, ψ)) hω_in ψ hψ_in).mpr
          ⟨rfl, hg_eq⟩⟩
  rcases lt_or_gt_of_ne hpitch_ne with hpitch_neg | hpitch_pos
  · obtain ⟨δψ, hδψ, δτ, hδτ, hsub_S₁, _, _, _, _, _, hd2_neg, _, htriv, ⟨η₁, hη₁, htwo⟩⟩ :=
      Bifurcation.exists_pitchfork_subcritical (isOpen_Ioo.prod isOpen_Ioo)
        ⟨⟨sub_lt_self τStar hη₀, lt_add_of_pos_right τStar hη₀⟩,
          ⟨neg_lt_zero.mpr hε₁_pos, hε₁_pos⟩⟩
        (by norm_num : (2 : ℕ∞) ≤ 3) (hg_cd.mono hS₁_sub)
        (fun τ hτ_in ↦ hg0 τ (hS₁_sub hτ_in)) hg_du0 hg_trans hg_uu0 hpitch_neg
    obtain ⟨hω_cd, hω_even, hω_sol0, hμC_cd, hμC_pos, hμC_even, hμC_lock, hbox_iff, hset_eq⟩ :=
      finish δψ hδψ δτ hδτ hsub_S₁
    refine ⟨δψ, hδψ, δτ, hδτ, δω, hδω_pos, ωSurf, μCurve, hω_cd, hω0, hd_ω₀, hω_even, hω_sol0,
      hμC_cd, hμC0, hd1, hd2_ne, hμC_pos, hμC_even, hμC_lock, hbox_iff,
      Or.inr ⟨by linarith, fun τ hτ_in ↦ ?_, ⟨η₁, hη₁, fun τ hτ_in ↦ ?_⟩⟩⟩
    · rw [hset_eq τ ⟨by linarith [hτ_in.1], hτ_in.2⟩]
      exact htriv τ hτ_in
    · have hτ_ioo : τ ∈ Set.Ioo (τStar - δτ) (τStar + δτ) :=
        ⟨by linarith [hτ_in.1, hη₁.2], by linarith [hτ_in.2]⟩
      rw [hset_eq τ hτ_ioo]
      obtain ⟨_, _, u₂, hu₂, hset⟩ := htwo τ hτ_in
      have hodd_τ : ∀ ψ ∈ Set.Ioo (-δψ) δψ, g (τ, -ψ) = -g (τ, ψ) := fun ψ hψ ↦
        hodd_g τ ψ (hS₁_sub (hsub_S₁ ⟨hτ_ioo, hψ⟩))
      exact ⟨u₂, hu₂, (Bifurcation.pitchfork_roots_neg_eq_of_odd hodd_τ hset) ▸ hset⟩
  · obtain ⟨δψ, hδψ, δτ, hδτ, hsub_S₁, _, _, _, _, _, hd2_pos, _, htriv, ⟨η₁, hη₁, htwo⟩⟩ :=
      Bifurcation.exists_pitchfork_supercritical (isOpen_Ioo.prod isOpen_Ioo)
        ⟨⟨sub_lt_self τStar hη₀, lt_add_of_pos_right τStar hη₀⟩,
          ⟨neg_lt_zero.mpr hε₁_pos, hε₁_pos⟩⟩
        (by norm_num : (2 : ℕ∞) ≤ 3) (hg_cd.mono hS₁_sub)
        (fun τ hτ_in ↦ hg0 τ (hS₁_sub hτ_in)) hg_du0 hg_trans hg_uu0 hpitch_pos
    obtain ⟨hω_cd, hω_even, hω_sol0, hμC_cd, hμC_pos, hμC_even, hμC_lock, hbox_iff, hset_eq⟩ :=
      finish δψ hδψ δτ hδτ hsub_S₁
    refine ⟨δψ, hδψ, δτ, hδτ, δω, hδω_pos, ωSurf, μCurve, hω_cd, hω0, hd_ω₀, hω_even, hω_sol0,
      hμC_cd, hμC0, hd1, hd2_ne, hμC_pos, hμC_even, hμC_lock, hbox_iff,
      Or.inl ⟨by linarith, fun τ hτ_in ↦ ?_, ⟨η₁, hη₁, fun τ hτ_in ↦ ?_⟩⟩⟩
    · rw [hset_eq τ ⟨hτ_in.1, by linarith [hτ_in.2]⟩]
      exact htriv τ hτ_in
    · have hτ_ioo : τ ∈ Set.Ioo (τStar - δτ) (τStar + δτ) :=
        ⟨by linarith [hτ_in.1], by linarith [hτ_in.2, hη₁.2]⟩
      rw [hset_eq τ hτ_ioo]
      obtain ⟨_, _, u₂, hu₂, hset⟩ := htwo τ hτ_in
      have hodd_τ : ∀ ψ ∈ Set.Ioo (-δψ) δψ, g (τ, -ψ) = -g (τ, ψ) := fun ψ hψ ↦
        hodd_g τ ψ (hS₁_sub (hsub_S₁ ⟨hτ_ioo, hψ⟩))
      exact ⟨u₂, hu₂, (Bifurcation.pitchfork_roots_neg_eq_of_odd hodd_τ hset) ▸ hset⟩

private lemma deriv_comp_add_const_pitchfork {f : ℝ → ℝ} (hf : Differentiable ℝ f) (c x : ℝ) :
    deriv (fun y ↦ f (y + c)) x = deriv f (x + c) := by
  have hd : HasDerivAt (fun y ↦ f (y + c)) (deriv f (x + c) * 1) x :=
    (hf (x + c)).hasDerivAt.comp x ((hasDerivAt_id x).add_const c)
  simpa using hd.deriv

/-- Full Lyapunov--Schmidt symmetric pitchfork bifurcation (`1`-to-`3` root splitting of genuine
coupled phase-locked states around $\psi = \pi$) at bifurcation condition (1) for anti-phase states
$\psi^* = \pi$ when $H$ is $C^4$ and $2\pi$-periodic. -/
theorem bif_condOne_antiPhase_pitchfork_branch {Ω ε τStar ωStar : ℝ} {H : ℝ → ℝ}
    (hΩ : 0 < Ω) (hτ : 0 < τStar)
    (hH : ContDiff ℝ 4 H) (hH_per : Function.Periodic H (2 * Real.pi))
    (hF : bifContourF Ω ε Real.pi H τStar ωStar = 0)
    (hcond : IsBifurcationCondOne Ω ε τStar ωStar Real.pi H)
    (hω_ne : 1 + ε * ωStar ≠ 0)
    (hH2 : deriv (deriv H) (Real.pi - ωStar * (ε * Ω * τStar) - Ω * τStar) ≠ 0)
    (hcubic :
      (1 / 3) * iteratedDeriv 3 H (Real.pi - ωStar * (ε * Ω * τStar) - Ω * τStar) -
        ε * τStar * (deriv (deriv H) (Real.pi - ωStar * (ε * Ω * τStar) - Ω * τStar)) ^ 2 ≠ 0) :
    ∃ δu > (0 : ℝ), ∃ δτ > (0 : ℝ), ∃ δω > (0 : ℝ),
      ∃ ωSurf : ℝ × ℝ → ℝ, ∃ τCurve : ℝ → ℝ,
        ContDiffOn ℝ 4 ωSurf (Set.Ioo (τStar - δτ) (τStar + δτ) ×ˢ Set.Ioo (-δu) δu) ∧
        ωSurf (τStar, 0) = ωStar ∧
        deriv (fun τ ↦ ωSurf (τ, 0)) τStar = 0 ∧
        (∀ τ ∈ Set.Ioo (τStar - δτ) (τStar + δτ), ∀ u ∈ Set.Ioo (-δu) δu,
          ωSurf (τ, -u) = ωSurf (τ, u)) ∧
        (∀ τ ∈ Set.Ioo (τStar - δτ) (τStar + δτ),
          bifContourF Ω ε Real.pi H τ (ωSurf (τ, 0)) = 0) ∧
        ContDiffOn ℝ 3 τCurve (Set.Ioo (-δu) δu) ∧
        τCurve 0 = τStar ∧
        deriv τCurve 0 = 0 ∧
        deriv (deriv τCurve) 0 ≠ 0 ∧
        (∀ u ∈ Set.Ioo (-δu) δu, 0 < τCurve u) ∧
        (∀ u ∈ Set.Ioo (-δu) δu, τCurve (-u) = τCurve u) ∧
        (∀ u ∈ Set.Ioo (-δu) δu,
          bifContourF Ω ε (Real.pi + u) H (τCurve u) (ωSurf (τCurve u, u)) = 0 ∧
          bifContourF Ω ε (-(Real.pi + u)) H (τCurve u) (ωSurf (τCurve u, u)) = 0) ∧
        (∀ τ ∈ Set.Ioo (τStar - δτ) (τStar + δτ),
          ∀ ω ∈ Set.Ioo (ωStar - δω) (ωStar + δω),
            ∀ u ∈ Set.Ioo (-δu) δu,
              (bifContourF Ω ε (Real.pi + u) H τ ω = 0 ∧
                bifContourF Ω ε (-(Real.pi + u)) H τ ω = 0) ↔
                (ω = ωSurf (τ, u) ∧
                  H (Real.pi + u - ωSurf (τ, u) * (ε * Ω * τ) - Ω * τ) -
                    H (-(Real.pi + u) - ωSurf (τ, u) * (ε * Ω * τ) - Ω * τ) = 0)) ∧
        ((0 < deriv (deriv τCurve) 0 ∧
            (∀ τ ∈ Set.Ioc (τStar - δτ) τStar,
              {u ∈ Set.Ioo (-δu) δu | ∃ ω ∈ Set.Ioo (ωStar - δω) (ωStar + δω),
                bifContourF Ω ε (Real.pi + u) H τ ω = 0 ∧
                bifContourF Ω ε (-(Real.pi + u)) H τ ω = 0} = {0}) ∧
            (∃ η₀ ∈ Set.Ioo 0 δτ, ∀ τ ∈ Set.Ioo τStar (τStar + η₀),
              ∃ u₁ ∈ Set.Ioo 0 δu,
                {u ∈ Set.Ioo (-δu) δu | ∃ ω ∈ Set.Ioo (ωStar - δω) (ωStar + δω),
                  bifContourF Ω ε (Real.pi + u) H τ ω = 0 ∧
                  bifContourF Ω ε (-(Real.pi + u)) H τ ω = 0} = {0, -u₁, u₁})) ∨
         (deriv (deriv τCurve) 0 < 0 ∧
            (∀ τ ∈ Set.Ico τStar (τStar + δτ),
              {u ∈ Set.Ioo (-δu) δu | ∃ ω ∈ Set.Ioo (ωStar - δω) (ωStar + δω),
                bifContourF Ω ε (Real.pi + u) H τ ω = 0 ∧
                bifContourF Ω ε (-(Real.pi + u)) H τ ω = 0} = {0}) ∧
            (∃ η₀ ∈ Set.Ioo 0 δτ, ∀ τ ∈ Set.Ioo (τStar - η₀) τStar,
              ∃ u₁ ∈ Set.Ioo 0 δu,
                {u ∈ Set.Ioo (-δu) δu | ∃ ω ∈ Set.Ioo (ωStar - δω) (ωStar + δω),
                  bifContourF Ω ε (Real.pi + u) H τ ω = 0 ∧
                  bifContourF Ω ε (-(Real.pi + u)) H τ ω = 0} = {0, -u₁, u₁}))) := by
  let HShift : ℝ → ℝ := fun x ↦ H (x + Real.pi)
  have hHShift_cd : ContDiff ℝ 4 HShift := hH.comp (contDiff_id.add contDiff_const)
  have harg_pi : (-ωStar * (ε * Ω * τStar) - Ω * τStar) + Real.pi =
      Real.pi - ωStar * (ε * Ω * τStar) - Ω * τStar := by ring
  have hF_shift : bifContourF Ω ε 0 HShift τStar ωStar = 0 := by
    rw [bifContourF_apply] at hF ⊢; dsimp only [HShift]
    rwa [show (0 : ℝ) - ωStar * (ε * Ω * τStar) - Ω * τStar + Real.pi =
      Real.pi - ωStar * (ε * Ω * τStar) - Ω * τStar by ring]
  have hd1_fun : deriv HShift = fun x ↦ deriv H (x + Real.pi) := funext fun x ↦
    deriv_comp_add_const_pitchfork
      ((hH.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)).differentiable one_ne_zero) Real.pi x
  have hd2_fun : deriv (deriv HShift) = fun x ↦ deriv (deriv H) (x + Real.pi) := by
    rw [hd1_fun]
    exact funext fun x ↦ deriv_comp_add_const_pitchfork
      ((hH.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).differentiable_deriv_two) Real.pi x
  have hcond_shift : IsBifurcationCondOne Ω ε τStar ωStar 0 HShift := by
    rw [isBifurcationCondOne_iff] at hcond ⊢; refine ⟨Or.inl rfl, ?_⟩; rw [zero_sub, hd1_fun]
    dsimp only; rw [show -(ωStar * (ε * Ω * τStar)) - Ω * τStar + Real.pi =
      Real.pi - ωStar * (ε * Ω * τStar) - Ω * τStar by ring]; exact hcond.2
  have hH2_shift : deriv (deriv HShift) (-ωStar * (ε * Ω * τStar) - Ω * τStar) ≠ 0 := by
    rw [hd2_fun]; dsimp only; rwa [harg_pi]
  have hH3_shift : iteratedDeriv 3 HShift (-ωStar * (ε * Ω * τStar) - Ω * τStar) =
      iteratedDeriv 3 H (Real.pi - ωStar * (ε * Ω * τStar) - Ω * τStar) := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd2_fun,
      deriv_comp_add_const_pitchfork (((hH.deriv' (n := 3)).of_le
        (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).differentiable_deriv_two) Real.pi _,
      harg_pi, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  have hcubic_shift :
      (1 / 3) * iteratedDeriv 3 HShift (-ωStar * (ε * Ω * τStar) - Ω * τStar) -
        ε * τStar * (deriv (deriv HShift) (-ωStar * (ε * Ω * τStar) - Ω * τStar)) ^ 2 ≠ 0 := by
    rw [hH3_shift, hd2_fun]; dsimp only; rwa [harg_pi]
  obtain ⟨δu, hδu, δτ, hδτ, δω, hδω, ωSurf, τCurve, hω_cd, hω0, hdω, hω_even, hω_sol0,
      hτC_cd, hτC0, hdτC, hd2τC, hτC_pos, hτC_even, hτC_lock, hbox_iff, hsplit⟩ :=
    bif_condOne_pitchfork_branch hΩ hτ hHShift_cd hF_shift hcond_shift hω_ne
      hH2_shift hcubic_shift
  have hFpos : ∀ τ ω u : ℝ,
      bifContourF Ω ε (Real.pi + u) H τ ω = bifContourF Ω ε u HShift τ ω := fun τ ω u ↦ by
    simp only [bifContourF_apply, HShift]
    congr 3; ring
  have hFneg : ∀ τ ω u : ℝ,
      bifContourF Ω ε (-(Real.pi + u)) H τ ω = bifContourF Ω ε (-u) HShift τ ω := fun τ ω u ↦ by
    simp only [bifContourF_apply, HShift]
    rw [show -(Real.pi + u) - ω * (ε * Ω * τ) - Ω * τ =
        ((-u - ω * (ε * Ω * τ) - Ω * τ) + Real.pi) - 2 * Real.pi by ring, hH_per.sub_eq]
  have hHdiff : ∀ τ ω u : ℝ,
      H (Real.pi + u - ω * (ε * Ω * τ) - Ω * τ) -
        H (-(Real.pi + u) - ω * (ε * Ω * τ) - Ω * τ) =
      HShift (u - ω * (ε * Ω * τ) - Ω * τ) - HShift (-u - ω * (ε * Ω * τ) - Ω * τ) := by
    intro τ ω u
    simp only [HShift]
    rw [show Real.pi + u - ω * (ε * Ω * τ) - Ω * τ =
        (u - ω * (ε * Ω * τ) - Ω * τ) + Real.pi by ring,
      show -(Real.pi + u) - ω * (ε * Ω * τ) - Ω * τ =
        ((-u - ω * (ε * Ω * τ) - Ω * τ) + Real.pi) - 2 * Real.pi by ring, hH_per.sub_eq]
  refine ⟨δu, hδu, δτ, hδτ, δω, hδω, ωSurf, τCurve, hω_cd, hω0, hdω, hω_even,
    fun τ hτ_in ↦ by
      have h := hFpos τ (ωSurf (τ, 0)) 0
      rw [add_zero] at h
      rw [h]
      exact hω_sol0 τ hτ_in,
    hτC_cd, hτC0, hdτC, hd2τC, hτC_pos, hτC_even,
    fun u hu ↦ by rw [hFpos, hFneg]; exact hτC_lock u hu,
    fun τ hτ_in ω hω_in u hu ↦ by rw [hFpos, hFneg, hHdiff]; exact hbox_iff τ hτ_in ω hω_in u hu,
    ?_⟩
  simp_rw [hFpos, hFneg]
  exact hsplit

/-- Counterexample showing that $H'''(-\omega^*\eta^* - \Omega\tau^*) \neq 0$ is not necessary
for a nondegenerate pitchfork bifurcation at Condition (1): for $H(\phi) = \cos\phi$,
$\Omega = 1$, $\varepsilon = 1$, $\tau^* = \pi$, and $\omega^* = 1$, all standing hypotheses hold
and a genuine symmetric `1`-to-`3` pitchfork bifurcation occurs at $\psi^* = 0$ (via
`bif_condOne_pitchfork_branch`) with nonzero Lyapunov--Schmidt cubic coefficient $-\pi \neq 0$,
even though $H'''(-\omega^*\eta^* - \Omega\tau^*) = \sin(-2\pi) = 0$. -/
theorem bif_condOne_printed_hH3_counterexample :
    ∃ (Ω ε τStar ωStar : ℝ) (H : ℝ → ℝ),
      0 < Ω ∧ 0 < ε ∧ 0 < τStar ∧
      ContDiff ℝ ⊤ H ∧
      Function.Periodic H (2 * Real.pi) ∧
      bifContourF Ω ε 0 H τStar ωStar = 0 ∧
      IsBifurcationCondOne Ω ε τStar ωStar 0 H ∧
      1 + ε * ωStar ≠ 0 ∧
      deriv (deriv H) (-ωStar * (ε * Ω * τStar) - Ω * τStar) ≠ 0 ∧
      iteratedDeriv 3 H (-ωStar * (ε * Ω * τStar) - Ω * τStar) = 0 ∧
      (1 / 3) * iteratedDeriv 3 H (-ωStar * (ε * Ω * τStar) - Ω * τStar) -
        ε * τStar * (deriv (deriv H) (-ωStar * (ε * Ω * τStar) - Ω * τStar)) ^ 2 ≠ 0 := by
  have hcos1 : deriv Real.cos = fun x ↦ -Real.sin x := funext fun _ ↦ Real.deriv_cos
  have hcos2 : deriv (deriv Real.cos) = fun x ↦ -Real.cos x := by
    rw [hcos1]; exact funext fun x ↦ (Real.hasDerivAt_sin x).neg.deriv
  have hcos3 : iteratedDeriv 3 Real.cos (-(2 * Real.pi)) = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hcos2]
    have hd : deriv (fun x : ℝ ↦ -Real.cos x) (-(2 * Real.pi)) = Real.sin (-(2 * Real.pi)) := by
      simp
    rw [hd, Real.sin_neg, Real.sin_two_pi, neg_zero]
  have harg : -(1 : ℝ) * (1 * 1 * Real.pi) - 1 * Real.pi = -(2 * Real.pi) := by ring
  refine ⟨1, 1, Real.pi, 1, Real.cos, zero_lt_one, zero_lt_one, Real.pi_pos,
    Real.contDiff_cos, Real.cos_periodic, ?_, ?_, by norm_num, ?_, ?_, ?_⟩
  · simp [bifContourF_apply]
  · rw [isBifurcationCondOne_iff]
    refine ⟨Or.inl rfl, ?_⟩
    rw [hcos1, show (0 : ℝ) - 1 * (1 * 1 * Real.pi) - 1 * Real.pi = -(2 * Real.pi) by ring]
    simp
  · rw [harg, hcos2]; simp
  · rw [harg]; exact hcos3
  · rw [harg, hcos3, hcos2]
    simp only [Real.cos_neg, Real.cos_two_pi, mul_zero, zero_sub, one_mul, even_two, Even.neg_pow,
      one_pow, mul_one, neg_ne_zero]
    exact Real.pi_pos.ne'

end Papers.arxiv_1910_03435
