module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Siemer, Ivan Ovsyannikov, Jens D. M.
   Rademacher, "Inhomogeneous domain walls in spintronic nanowires", arXiv:1907.07470,
   https://arxiv.org/abs/1907.07470v2, DOI: https://doi.org/10.1088/1361-6544/ab6f4e. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_1907_07470.BlowUpChart
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Blow-Up Chart Hamiltonians, Equilibria Linearization, and Global Dichotomy

This module formalizes §§2.1.1(4)–(6) (`main.tex` lines 428–552) of `arXiv:1907.07470v2`,
proved under standard Lean axioms:
1. Rescaled chart Hamiltonians `hamiltonianZero` / `hamiltonianPi` and periodic half-planes
   (Proposition 1).
2. Block-diagonal Jacobian linearizations `chartLinearizationCLM` at `Z0Plus`, `Z0Minus`,
   `ZPiPlus`, `ZPiMinus` (`\eqref{eq:eig1}`, `\eqref{eq:eig4}`) and simultaneous neutral centers
   (Remark 4).
3. Global Riemann-sphere Fubini–Study Lyapunov dichotomy and asymptotic equilibrium selection as
   $\xi \to \pm \infty$ (Proposition 2), plus automatic flatness away from center bifurcations.

## Main declarations

* `Papers.arxiv_1907_07470.prop_hamilton_zero_conserved`, `prop_hamilton_pi_conserved`,
  `prop_hamilton_zero_periodic_halfplanes`, `prop_hamilton_pi_periodic_halfplanes`: Hamiltonian
  conservation, open half-plane periodicity, and amended sign bounds (`prop:hamilton_general`).
* `Papers.arxiv_1907_07470.chartLinearizationCLM`, `hasFDerivAt_coherent2Field_Z0Plus`,
  `hasFDerivAt_coherent2Field_Z0Minus`, `hasFDerivAt_coherent2Field_ZPiPlus`,
  `hasFDerivAt_coherent2Field_ZPiMinus`, `rem_simultaneous_centers_example`: Jacobian
  linearizations at all four chart equilibria and simultaneous center example
  (`rem:cycle-to-cycle`).
* `Papers.arxiv_1907_07470.tendsto_chartZero_dichotomy_atBot`,
  `tendsto_chartZero_dichotomy_atTop`, `tendsto_chartPi_dichotomy_atTop`,
  `tendsto_chartPi_dichotomy_atBot`, `prop_equilibrium_selection_atBot_gt`,
  `prop_equilibrium_selection_atBot_lt`, `prop_equilibrium_selection_atTop_zPiMinus`,
  `prop_equilibrium_selection_atTop_zPiPlus`, `IsDomainWall.isFlatDomainWall_of_im_ne_zero`:
  global Riemann-sphere asymptotic dichotomy, equilibrium selection (`prop:equilibriumconnection`),
  and automatic flatness away from center bifurcations.
* `Papers.arxiv_1907_07470.prop_hamilton_pi_sign_counterexample`,
  `prop_equilibriumconnection_paper_counterexample`, `eq_eig1_paper_sign_counterexample`:
  explicit counterexamples witnessing compiled source discrepancies.

## Source correspondence

* `main.tex`, Section 2.1.1 (`prop:hamilton_general`,
  `prop:equilibriumconnection`, `eq:eig1`, `eq:eig4`, `rem:cycle-to-cycle`, lines 428–552) of
  `arXiv:1907.07470v2`.

## Source notes

* `main.tex:463, 476, 479` (`prop:hamilton_general`) writes `(1 + α^2)` instead of `(1 - α^2)` in
  the south-pole periodic-half-plane bound; see `prop_hamilton_pi_sign_counterexample`.
* `main.tex:485` (`prop:equilibriumconnection`) swaps the bracketed limit equilibria `z^0_-` and
  `z^0_+` between `Ω < β^+/α - s^2/2` and `Ω > β^+/α - s^2/2` and uses `≤` instead of `<` at the
  boundary; see `prop_equilibriumconnection_paper_counterexample`.
* `main.tex:536` (`eq:eig1`) writes `ν^0_{1,σ} = -σ i γ^0` instead of `+σ i γ^0`; see
  `hasFDerivAt_coherent2Field_Z0Plus`, `hasFDerivAt_coherent2Field_Z0Minus`, and
  `eq_eig1_paper_sign_counterexample` (and `main.tex:539` prints `ν^0_{1,σ}` in place of
  `ν^π_{1,σ}` inside `ν^π_{2,σ}`).
-/

public section

namespace Papers.arxiv_1907_07470

open Filter Topology

/-! ### Internal Calculus, Complex-Power, and Periodicity Helpers -/

private lemma hasDerivAt_of_re_im {p q : ℝ → ℝ} {p' q' ξ : ℝ}
    (hp : HasDerivAt p p' ξ) (hq : HasDerivAt q q' ξ) :
    HasDerivAt (fun η ↦ (p η : ℂ) + Complex.I * (q η : ℂ))
      ((p' : ℂ) + Complex.I * (q' : ℂ)) ξ :=
  hp.ofReal_comp.add ((hasDerivAt_const ξ Complex.I).mul hq.ofReal_comp |>.congr_deriv (by ring))

private lemma hasDerivAt_sq {f : ℝ → ℝ} {f' ξ : ℝ} (hf : HasDerivAt f f' ξ) :
    HasDerivAt (fun η ↦ f η ^ 2) (2 * f ξ * f') ξ := by
  convert hf.mul hf using 1
  · funext η; exact sq (f η)
  · ring

private lemma hasDerivAt_normSq {f : ℝ → ℂ} {f' : ℂ} {ξ : ℝ} (hf : HasDerivAt f f' ξ) :
    HasDerivAt (fun η ↦ Complex.normSq (f η)) (2 * (star (f ξ) * f').re) ξ := by
  have hre : HasDerivAt (fun η ↦ (f η).re) f'.re ξ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt ξ hf
  have him : HasDerivAt (fun η ↦ (f η).im) f'.im ξ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt ξ hf
  convert (hre.mul hre).add (him.mul him) using 1
  · funext η; exact Complex.normSq_apply (f η)
  · simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

private lemma cpow_half_sq (w : ℂ) : (w ^ ((1 : ℂ) / 2)) ^ 2 = w := by
  by_cases hw : w = 0
  · subst hw; simp
  · rw [Complex.cpow_def_of_ne_zero hw, sq, ← Complex.exp_add,
      show Complex.log w * (1 / 2) + Complex.log w * (1 / 2) = Complex.log w by ring,
      Complex.exp_log hw]

private lemma cpow_half_eq_ofReal_sqrt {w : ℂ} (him : w.im = 0) (hre : 0 ≤ w.re) :
    w ^ ((1 : ℂ) / 2) = (Real.sqrt w.re : ℂ) := by
  rw [show w = (w.re : ℂ) from Complex.ext rfl (by simpa using him),
    show ((1 : ℂ) / 2) = (((1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow hre, ← Real.sqrt_eq_rpow, Complex.ofReal_re]

private lemma cpow_half_im_neg_iff {w : ℂ} : (w ^ ((1 : ℂ) / 2)).im < 0 ↔ w.im < 0 := by
  by_cases hw : w = 0
  · subst hw; simp
  · have him_eq : (w ^ ((1 : ℂ) / 2)).im =
        Real.exp ((Complex.log w).re / 2) * Real.sin (Complex.arg w / 2) := by
      rw [Complex.cpow_def_of_ne_zero hw, show Complex.log w * ((1 : ℂ) / 2) =
          (((Complex.log w).re / 2 : ℝ) : ℂ) + (((Complex.arg w / 2 : ℝ) : ℂ) * Complex.I) by
        rw [Complex.log_re, Complex.log]; push_cast; ring,
        Complex.exp_add_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
    have hexp : 0 < Real.exp ((Complex.log w).re / 2) := Real.exp_pos _
    have hsin : Real.sin (Complex.arg w / 2) < 0 ↔ Complex.arg w / 2 < 0 :=
      ⟨fun hs ↦ by by_contra hge; exact hs.not_ge (Real.sin_nonneg_of_mem_Icc
        ⟨not_lt.mp hge, by linarith [Complex.arg_le_pi w]⟩),
       fun ha ↦ Real.sin_neg_of_neg_of_neg_pi_lt ha (by linarith [Complex.neg_pi_lt_arg w])⟩
    rw [him_eq, mul_neg_iff, hsin, div_neg_iff]
    simp [hexp, hexp.not_gt, (by norm_num : (0 : ℝ) < 2), (by norm_num : ¬(2 : ℝ) < 0),
      Complex.arg_neg_iff]

private lemma cpow_half_im_eq_zero_iff {w : ℂ} :
    (w ^ ((1 : ℂ) / 2)).im = 0 ↔ w.im = 0 ∧ 0 ≤ w.re := by
  constructor
  · intro him; have hsq := cpow_half_sq w
    rw [show w ^ ((1 : ℂ) / 2) = (((w ^ ((1 : ℂ) / 2)).re : ℝ) : ℂ) from
      Complex.ext rfl (by simpa using him)] at hsq
    rw [← hsq]; simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by ring, by nlinarith⟩
  · rintro ⟨him, hre⟩; rw [cpow_half_eq_ofReal_sqrt him hre, Complex.ofReal_im]

private lemma cpow_half_im_pos_iff {w : ℂ} :
    0 < (w ^ ((1 : ℂ) / 2)).im ↔ 0 < w.im ∨ (w.im = 0 ∧ w.re < 0) := by
  rw [← not_le, le_iff_lt_or_eq, not_or, cpow_half_im_neg_iff, cpow_half_im_eq_zero_iff]
  rcases lt_trichotomy w.im 0 with h | h | h
  · simp [h, h.ne, h.not_gt]
  · simp [h]
  · simp [h, h.ne', h.not_gt]

private lemma not_tendsto_atTop_of_periodic_ne {α : Type*} [TopologicalSpace α] [T2Space α]
    {f : ℝ → α} {T a b : ℝ} (hper : Function.Periodic f T) (hT : 0 < T) (hne : f a ≠ f b) :
    ¬∃ L, Tendsto f atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hc : ∀ c : ℝ, Tendsto (fun _ : ℕ ↦ f c) atTop (𝓝 L) := fun c ↦ by
    convert hL.comp (tendsto_atTop_add_const_left atTop c
      (Tendsto.atTop_mul_const hT tendsto_natCast_atTop_atTop)) using 1
    exact (funext fun n ↦ by simpa [nsmul_eq_mul] using hper.nat_mul n c).symm
  exact hne ((tendsto_nhds_unique tendsto_const_nhds (hc a)).trans
    (tendsto_nhds_unique (hc b) tendsto_const_nhds))

/-! ### 4. Rescaled Chart Hamiltonians and Periodic Half-Planes (Proposition 1) -/

/-- Proposition 1 (north-pole chart $\{\theta = 0\}$): when $\Omega = \beta^+ / \alpha - s^2 / 2$,
the line $\{q = -s / 2\}$ is flow-invariant and `hamiltonianZero` has zero derivative along every
solution away from $\{q = -s / 2\}$. -/
theorem prop_hamilton_zero_conserved {α β ccp h μ s Ω : ℝ} {p q : ℝ → ℝ}
    (hα : α ≠ 0) (hΩ : Ω = betaPlus β ccp / α - s ^ 2 / 2)
    (hu : IsCoherent2Sol α β ccp h μ s Ω (fun ξ ↦ (0, p ξ, q ξ))) :
    ((∃ ξ₀, q ξ₀ = -s / 2) ↔ ∀ ξ, q ξ = -s / 2) ∧
      ∀ ξ, q ξ ≠ -s / 2 →
        HasDerivAt (fun η ↦ hamiltonianZero α β ccp h μ s (p η) (q η)) 0 ξ := by
  have hz := (isCoherent2Sol_chartZero_iff_fiberRiccati α β ccp h μ s Ω p q).mp hu
  obtain ⟨_, him_d⟩ := chartDiscr_zero_re_im (β := β) (ccp := ccp) (h := h) (μ := μ) (s := s)
    (Ω := Ω) hα
  have hdisc0 : (chartDiscr α β ccp h μ s Ω 0).im = 0 := by rw [him_d, hΩ]; ring
  have hs0 : s / (2 * chartA 0) = -s / 2 := by rw [chartA_apply, Real.cos_zero]; ring
  refine ⟨?_, fun ξ hq_ne ↦ ?_⟩
  · simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, add_zero, zero_add, hs0] using
      fiberRiccati_invariant_line_of_discr_im (by simp [chartA_apply]) hdisc0 hz
  · obtain ⟨hp, hq⟩ := (isCoherent2Sol_chartZero_iff α β ccp h μ s Ω p q).mp hu ξ
    have hden : q ξ + s / 2 ≠ 0 := fun h0 ↦ hq_ne (by linarith)
    have hnum := (((((((hasDerivAt_sq hp).add (hasDerivAt_sq hq)).add
      (hp.const_mul (α * s))).add (hq.const_mul s)).sub_const h).add_const
        (betaPlus β ccp / α)).add_const μ).neg
    simp_rw [hamiltonianZero_apply]
    convert hnum.div (hq.add_const (s / 2)) hden using 1
    simp only [Pi.add_apply, Pi.neg_apply, hΩ, betaPlus_apply]
    field_simp [hα, hden]; ring

/-- Proposition 1 (south-pole chart $\{\theta = \pi\}$): when $\Omega = \beta^- / \alpha + s^2 / 2$,
the line $\{q = s / 2\}$ is flow-invariant and `hamiltonianPi` has zero derivative along every
solution away from $\{q = s / 2\}$. -/
theorem prop_hamilton_pi_conserved {α β ccp h μ s Ω : ℝ} {p q : ℝ → ℝ}
    (hα : α ≠ 0) (hΩ : Ω = betaMinus β ccp / α + s ^ 2 / 2)
    (hu : IsCoherent2Sol α β ccp h μ s Ω (fun ξ ↦ (Real.pi, p ξ, q ξ))) :
    ((∃ ξ₀, q ξ₀ = s / 2) ↔ ∀ ξ, q ξ = s / 2) ∧
      ∀ ξ, q ξ ≠ s / 2 →
        HasDerivAt (fun η ↦ hamiltonianPi α β ccp h μ s (p η) (q η)) 0 ξ := by
  have hz := (isCoherent2Sol_chartPi_iff_fiberRiccati α β ccp h μ s Ω p q).mp hu
  obtain ⟨_, him_d⟩ := chartDiscr_pi_re_im (β := β) (ccp := ccp) (h := h) (μ := μ) (s := s)
    (Ω := Ω) hα
  have hdisc0 : (chartDiscr α β ccp h μ s Ω Real.pi).im = 0 := by rw [him_d, hΩ]; ring
  have hspi : s / (2 * chartA Real.pi) = s / 2 := by rw [chartA_apply, Real.cos_pi]; ring
  refine ⟨?_, fun ξ hq_ne ↦ ?_⟩
  · simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, add_zero, zero_add, hspi] using
      fiberRiccati_invariant_line_of_discr_im (by simp [chartA_apply]) hdisc0 hz
  · obtain ⟨hp, hq⟩ := (isCoherent2Sol_chartPi_iff α β ccp h μ s Ω p q).mp hu ξ
    have hden : q ξ - s / 2 ≠ 0 := sub_ne_zero.mpr hq_ne
    have hnum := ((((((hasDerivAt_sq hp).add (hasDerivAt_sq hq)).sub
      (hp.const_mul (α * s))).sub (hq.const_mul s)).add_const h).sub_const
        (betaMinus β ccp / α)).add_const μ
    simp_rw [hamiltonianPi_apply]
    convert hnum.div (hq.sub_const (s / 2)) hden using 1
    simp only [Pi.add_apply, Pi.sub_apply, hΩ, betaMinus_apply]
    field_simp [hα, hden]; ring

private lemma chart_periodic_halfplanes {α β ccp h μ s Ω θ : ℝ}
    (hA : chartA θ ≠ 0) (him0 : (chartDiscr α β ccp h μ s Ω θ).im = 0)
    (hre_pos : 0 < (chartDiscr α β ccp h μ s Ω θ).re) (p₀ q₀ : ℝ)
    (hq₀ : q₀ ≠ s / (2 * chartA θ))
    (hzp : (p₀ : ℂ) + Complex.I * (q₀ : ℂ) ≠ chartEquilPlus α β ccp h μ s Ω θ)
    (hzm : (p₀ : ℂ) + Complex.I * (q₀ : ℂ) ≠ chartEquilMinus α β ccp h μ s Ω θ) :
    ((chartGamma α β ccp h μ s Ω θ).im = 0 ∧ 0 < (chartGamma α β ccp h μ s Ω θ).re) ∧
      ∃ p q : ℝ → ℝ,
        IsFiberRiccatiSol α β ccp h μ s Ω θ (fun ξ ↦ (p ξ : ℂ) + Complex.I * (q ξ : ℂ)) ∧
        p 0 = p₀ ∧ q 0 = q₀ ∧
        Function.Periodic (fun ξ ↦ (p ξ, q ξ))
          (2 * Real.pi / (chartGamma α β ccp h μ s Ω θ).re) ∧
        ((q₀ < s / (2 * chartA θ) → ∀ ξ, q ξ < s / (2 * chartA θ)) ∧
          (s / (2 * chartA θ) < q₀ → ∀ ξ, s / (2 * chartA θ) < q ξ)) := by
  have hγ_eq : chartGamma α β ccp h μ s Ω θ =
      (Real.sqrt (chartDiscr α β ccp h μ s Ω θ).re : ℂ) := by
    rw [chartGamma_apply]; exact cpow_half_eq_ofReal_sqrt him0 hre_pos.le
  have hγ_im : (chartGamma α β ccp h μ s Ω θ).im = 0 := by rw [hγ_eq]; simp
  have hγ_re : 0 < (chartGamma α β ccp h μ s Ω θ).re := by
    rw [hγ_eq, Complex.ofReal_re]; exact Real.sqrt_pos.mpr hre_pos
  set z₀ : ℂ := (p₀ : ℂ) + Complex.I * (q₀ : ℂ)
  have hz0_im : z₀.im = q₀ := by simp [z₀]
  obtain ⟨hz_sol, hz_0, _, hper, _, _, _, _⟩ := fiberRiccatiCenterSol_isPeriodic (ξ₀ := 0) hA
    hγ_im hγ_re.ne' hzp hzm (by rwa [hz0_im])
  set z := fiberRiccatiCenterSol α β ccp h μ s Ω θ 0 z₀
  refine ⟨⟨hγ_im, hγ_re⟩, fun ξ ↦ (z ξ).re, fun ξ ↦ (z ξ).im, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert hz_sol using 1; funext ξ; exact Complex.ext (by simp) (by simp)
  · change (z 0).re = p₀; rw [hz_0]; simp [z₀]
  · change (z 0).im = q₀; rw [hz_0, hz0_im]
  · intro ξ; have hp := hper ξ; rw [abs_of_pos hγ_re] at hp
    exact Prod.ext (congrArg Complex.re hp) (congrArg Complex.im hp)
  · exact fun _ ξ ↦ fiberRiccati_halfplane_lt hA hγ_im hz_sol (by rwa [hz_0, hz0_im]) ξ
  · exact fun _ ξ ↦ fiberRiccati_halfplane_gt hA hγ_im hz_sol (by rwa [hz_0, hz0_im]) ξ

/-- Proposition 1 (north-pole periodic half-planes): when $\alpha > 0$,
$\Omega = \beta^+ / \alpha - s^2 / 2$, and $h - \mu + \frac{s^2}{4}(\alpha^2 - 1) < \Omega$,
we have $\mathrm{Im}\,\gamma^0 = 0 < \mathrm{Re}\,\gamma^0$, and every non-equilibrium initial
point away from $\{q = -s / 2\}$ generates a periodic solution strictly inside its open half-plane
$\{q < -s / 2\}$ or $\{q > -s / 2\}$. -/
theorem prop_hamilton_zero_periodic_halfplanes {α β ccp h μ s Ω : ℝ} (hα : 0 < α)
    (hΩ : Ω = betaPlus β ccp / α - s ^ 2 / 2)
    (hcenter : h - μ + s ^ 2 / 4 * (α ^ 2 - 1) < Ω) :
    ((gamma0 α β ccp h μ s Ω).im = 0 ∧ 0 < (gamma0 α β ccp h μ s Ω).re) ∧
      ∀ p₀ q₀ : ℝ, q₀ ≠ -s / 2 →
        (p₀ : ℂ) + Complex.I * (q₀ : ℂ) ≠ z0Plus α β ccp h μ s Ω →
        (p₀ : ℂ) + Complex.I * (q₀ : ℂ) ≠ z0Minus α β ccp h μ s Ω →
        ∃ p q : ℝ → ℝ,
          IsCoherent2Sol α β ccp h μ s Ω (fun ξ ↦ (0, p ξ, q ξ)) ∧
          p 0 = p₀ ∧ q 0 = q₀ ∧
          Function.Periodic (fun ξ ↦ (p ξ, q ξ))
            (2 * Real.pi / (gamma0 α β ccp h μ s Ω).re) ∧
          ((q₀ < -s / 2 → ∀ ξ, q ξ < -s / 2) ∧ (-s / 2 < q₀ → ∀ ξ, -s / 2 < q ξ)) := by
  obtain ⟨hre_d, him_d⟩ := chartDiscr_zero_re_im (β := β) (ccp := ccp) (h := h) (μ := μ) (s := s)
    (Ω := Ω) hα.ne'
  have him0 : (chartDiscr α β ccp h μ s Ω 0).im = 0 := by rw [him_d, hΩ]; ring
  have hre_pos : 0 < (chartDiscr α β ccp h μ s Ω 0).re := by rw [hre_d]; linarith
  have hs0 : s / (2 * chartA 0) = -s / 2 := by rw [chartA_apply, Real.cos_zero]; ring
  have hγ_base : (gamma0 α β ccp h μ s Ω).im = 0 ∧ 0 < (gamma0 α β ccp h μ s Ω).re := by
    have hγ := chartGamma_apply α β ccp h μ s Ω 0
    rw [cpow_half_eq_ofReal_sqrt him0 hre_pos.le] at hγ
    rw [← chartGamma_zero, hγ]; exact ⟨by simp, by simpa using Real.sqrt_pos.mpr hre_pos⟩
  refine ⟨hγ_base, fun p₀ q₀ hq₀ hzp hzm ↦ ?_⟩
  obtain ⟨_, p, q, hsol, hp0, hq0, hper, hlt, hgt⟩ :=
    chart_periodic_halfplanes (by simp [chartA_apply]) him0 hre_pos p₀ q₀ (by rwa [hs0])
      (by rwa [chartEquilPlus_zero]) (by rwa [chartEquilMinus_zero])
  rw [chartGamma_zero] at hper; rw [hs0] at hlt hgt
  exact ⟨p, q, (isCoherent2Sol_chartZero_iff_fiberRiccati α β ccp h μ s Ω p q).mpr hsol,
    hp0, hq0, hper, hlt, hgt⟩

/-- Proposition 1 (south-pole periodic half-planes): when $\alpha > 0$,
$\Omega = \beta^- / \alpha + s^2 / 2$, and $\Omega < h + \mu + \frac{s^2}{4}(1 - \alpha^2)$
(equivalently $\beta^- / \alpha - \mu + \frac{s^2}{4}(1 + \alpha^2) < h$), we have
$\mathrm{Im}\,\gamma^\pi = 0 < \mathrm{Re}\,\gamma^\pi$, and every non-equilibrium initial point
away from $\{q = s / 2\}$ generates a periodic solution strictly inside its open half-plane
$\{q < s / 2\}$ or $\{q > s / 2\}$. -/
theorem prop_hamilton_pi_periodic_halfplanes {α β ccp h μ s Ω : ℝ} (hα : 0 < α)
    (hΩ : Ω = betaMinus β ccp / α + s ^ 2 / 2)
    (hcenter : Ω < h + μ + s ^ 2 / 4 * (1 - α ^ 2)) :
    (betaMinus β ccp / α - μ + s ^ 2 / 4 * (1 + α ^ 2) < h ∧
        (gammaPi α β ccp h μ s Ω).im = 0 ∧ 0 < (gammaPi α β ccp h μ s Ω).re) ∧
      ∀ p₀ q₀ : ℝ, q₀ ≠ s / 2 →
        (p₀ : ℂ) + Complex.I * (q₀ : ℂ) ≠ zPiPlus α β ccp h μ s Ω →
        (p₀ : ℂ) + Complex.I * (q₀ : ℂ) ≠ zPiMinus α β ccp h μ s Ω →
        ∃ p q : ℝ → ℝ,
          IsCoherent2Sol α β ccp h μ s Ω (fun ξ ↦ (Real.pi, p ξ, q ξ)) ∧
          p 0 = p₀ ∧ q 0 = q₀ ∧
          Function.Periodic (fun ξ ↦ (p ξ, q ξ))
            (2 * Real.pi / (gammaPi α β ccp h μ s Ω).re) ∧
          ((q₀ < s / 2 → ∀ ξ, q ξ < s / 2) ∧ (s / 2 < q₀ → ∀ ξ, s / 2 < q ξ)) := by
  obtain ⟨hre_d, him_d⟩ := chartDiscr_pi_re_im (β := β) (ccp := ccp) (h := h) (μ := μ) (s := s)
    (Ω := Ω) hα.ne'
  have him0 : (chartDiscr α β ccp h μ s Ω Real.pi).im = 0 := by rw [him_d, hΩ]; ring
  have hre_pos : 0 < (chartDiscr α β ccp h μ s Ω Real.pi).re := by rw [hre_d]; linarith
  have hspi : s / (2 * chartA Real.pi) = s / 2 := by rw [chartA_apply, Real.cos_pi]; ring
  have hγ_base : (gammaPi α β ccp h μ s Ω).im = 0 ∧ 0 < (gammaPi α β ccp h μ s Ω).re := by
    have hγ := chartGamma_apply α β ccp h μ s Ω Real.pi
    rw [cpow_half_eq_ofReal_sqrt him0 hre_pos.le] at hγ
    rw [← chartGamma_pi, hγ]; exact ⟨by simp, by simpa using Real.sqrt_pos.mpr hre_pos⟩
  refine ⟨⟨by linarith, hγ_base⟩, fun p₀ q₀ hq₀ hzp hzm ↦ ?_⟩
  obtain ⟨_, p, q, hsol, hp0, hq0, hper, hlt, hgt⟩ :=
    chart_periodic_halfplanes (by simp [chartA_apply]) him0 hre_pos p₀ q₀ (by rwa [hspi])
      (by rwa [chartEquilPlus_pi]) (by rwa [chartEquilMinus_pi])
  rw [chartGamma_pi] at hper; rw [hspi] at hlt hgt
  exact ⟨p, q, (isCoherent2Sol_chartPi_iff_fiberRiccati α β ccp h μ s Ω p q).mpr hsol,
    hp0, hq0, hper, hlt, hgt⟩

/-- Counterexample to the unamended sign `(1 + α^2)` in Proposition 1 on $\{\theta = \pi\}$: at
$\alpha = 1, \beta = 0, c_p = 0, \mu = -1, s = 2, h = 5 / 2, \Omega = 2$, both
$\Omega = \beta^- / \alpha + s^2 / 2$ and $\Omega < h + \mu + \frac{s^2}{4}(1 + \alpha^2)$ hold,
yet $4 C^\pi - B^2 = -2$ so $\mathrm{Im}\,\gamma^\pi > 0$ and every non-constant solution is
heteroclinic (hence no non-constant periodic orbit exists). -/
theorem prop_hamilton_pi_sign_counterexample :
    (2 : ℝ) = betaMinus 0 0 / 1 + 2 ^ 2 / 2 ∧
      (2 : ℝ) < 5 / 2 + (-1 : ℝ) + 2 ^ 2 / 4 * (1 + 1 ^ 2) ∧
      4 * chartC 1 0 0 (5 / 2) (-1) 2 Real.pi - chartB 1 2 ^ 2 = (-2 : ℂ) ∧
      0 < (gammaPi 1 0 0 (5 / 2) (-1) 2 2).im ∧
      ∀ p q : ℝ → ℝ,
        IsCoherent2Sol 1 0 0 (5 / 2) (-1) 2 2 (fun ξ ↦ (Real.pi, p ξ, q ξ)) →
        ∀ T > 0, Function.Periodic (fun ξ ↦ (p ξ, q ξ)) T →
          ∀ ξ₁ ξ₂, (p ξ₁, q ξ₁) = (p ξ₂, q ξ₂) := by
  have hdisc : 4 * chartC 1 0 0 (5 / 2) (-1) 2 Real.pi - chartB 1 2 ^ 2 = (-2 : ℂ) := by
    rw [chartC_apply, chartB_apply, chartA_apply, Real.cos_pi]
    apply Complex.ext <;> simp [sq] <;> norm_num
  have him_pos : 0 < (gammaPi 1 0 0 (5 / 2) (-1) 2 2).im := by
    rw [gammaPi_apply, hdisc, cpow_half_im_pos_iff]; exact Or.inr ⟨by simp, by norm_num⟩
  refine ⟨by simp [betaMinus_apply]; norm_num, by norm_num, hdisc, him_pos, ?_⟩
  intro p q hsol T hT hper ξ₁ ξ₂; by_contra hne
  have hz_sol := (isCoherent2Sol_chartPi_iff_fiberRiccati 1 0 0 (5 / 2) (-1) 2 2 p q).mp hsol
  set z : ℝ → ℂ := fun ξ ↦ (p ξ : ℂ) + Complex.I * (q ξ : ℂ)
  have hnc : ∃ a b, z a ≠ z b := ⟨ξ₁, ξ₂, fun hz_eq ↦ hne (Prod.ext
    (by simpa [z] using congrArg Complex.re hz_eq) (by simpa [z] using congrArg Complex.im hz_eq))⟩
  obtain ⟨_, htop⟩ := fiberRiccati_heteroclinic_im_pos (by simp [chartA_apply])
    (by rwa [chartGamma_pi]) hz_sol hnc
  have htop_pair : Tendsto (fun ξ ↦ (p ξ, q ξ)) atTop
      (𝓝 ((chartEquilPlus 1 0 0 (5 / 2) (-1) 2 2 Real.pi).re,
        (chartEquilPlus 1 0 0 (5 / 2) (-1) 2 2 Real.pi).im)) := by
    refine Tendsto.prodMk_nhds ?_ ?_
    · convert (Complex.continuous_re.tendsto _).comp htop using 1; funext ξ; simp [z]
    · convert (Complex.continuous_im.tendsto _).comp htop using 1; funext ξ; simp [z]
  exact not_tendsto_atTop_of_periodic_ne hper hT hne ⟨_, htop_pair⟩

/-! ### 5. Eigenvalues of Blow-Up Chart Equilibria `(12)`–`(13)` and Simultaneous Centers -/

/-- Block-diagonal real Jacobian operator on $\mathbb{R} \times (\mathbb{R} \times \mathbb{R})$
with transverse $\theta$-eigenvalue `νθ` and complexified in-chart $(p + \mathrm{i} q)$-eigenvalue
`νz`. -/
noncomputable def chartLinearizationCLM (νθ : ℝ) (νz : ℂ) :
    (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  let π₁ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let π₂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let π₃ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  (νθ • π₁).prod ((νz.re • π₂ - νz.im • π₃).prod (νz.im • π₂ + νz.re • π₃))

theorem chartLinearizationCLM_def :
    chartLinearizationCLM = fun (νθ : ℝ) (νz : ℂ) ↦
      let π₁ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
      let π₂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
      let π₃ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
      (νθ • π₁).prod ((νz.re • π₂ - νz.im • π₃).prod (νz.im • π₂ + νz.re • π₃)) := by rfl

@[simp] theorem chartLinearizationCLM_apply (νθ : ℝ) (νz : ℂ) (v : ℝ × ℝ × ℝ) :
    chartLinearizationCLM νθ νz v =
      (νθ * v.1, νz.re * v.2.1 - νz.im * v.2.2, νz.im * v.2.1 + νz.re * v.2.2) := by rfl

/-- Transverse $\theta$-eigenvector action `(1, 0, 0) ↦ νθ • (1, 0, 0)`. -/
theorem chartLinearizationCLM_transverse (νθ : ℝ) (νz : ℂ) :
    chartLinearizationCLM νθ νz (1, 0, 0) = νθ • ((1, 0, 0) : ℝ × ℝ × ℝ) := by
  ext <;> simp

/-- Complexified in-chart eigenvalue action `(0, Re w, Im w) ↦ (0, Re(νz * w), Im(νz * w))`. -/
theorem chartLinearizationCLM_inChart (νθ : ℝ) (νz w : ℂ) :
    let v := chartLinearizationCLM νθ νz (0, w.re, w.im)
    v.1 = 0 ∧ (v.2.1 : ℂ) + Complex.I * (v.2.2 : ℂ) = νz * w := by
  refine ⟨by simp, Complex.ext ?_ ?_⟩
  · simp [chartLinearizationCLM_apply]
  · simp [chartLinearizationCLM_apply]; ring

private lemma hasFDerivAt_coherent2Field_of_sin_zero {α β ccp h μ s Ω θ₀ p₀ q₀ : ℝ}
    (hccp : ccp ∈ Set.Ioo (-1 : ℝ) 1) (hsin : Real.sin θ₀ = 0) :
    HasFDerivAt (coherent2Field α β ccp h μ s Ω)
      (chartLinearizationCLM (Real.cos θ₀ * p₀)
        (2 * (chartA θ₀ : ℂ) * ((p₀ : ℂ) + Complex.I * (q₀ : ℂ)) + chartB α s))
      (θ₀, p₀, q₀) := by
  set u₀ : ℝ × ℝ × ℝ := (θ₀, p₀, q₀)
  let π₁ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let π₂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let π₃ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hθ : HasFDerivAt (fun u : ℝ × ℝ × ℝ ↦ u.1) π₁ u₀ := π₁.hasFDerivAt
  have hp : HasFDerivAt (fun u : ℝ × ℝ × ℝ ↦ u.2.1) π₂ u₀ := π₂.hasFDerivAt
  have hq : HasFDerivAt (fun u : ℝ × ℝ × ℝ ↦ u.2.2) π₃ u₀ := π₃.hasFDerivAt
  have hcos_f : HasFDerivAt (fun u : ℝ × ℝ × ℝ ↦ Real.cos u.1) (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) u₀ := by
    have hc : HasFDerivAt (Real.cos ∘ fun u : ℝ × ℝ × ℝ ↦ u.1)
        ((-Real.sin θ₀) • π₁) u₀ := (Real.hasDerivAt_cos θ₀).comp_hasFDerivAt u₀ hθ
    simpa only [Function.comp_def, hsin, neg_zero, zero_smul] using hc
  have hden_f : HasFDerivAt (fun u : ℝ × ℝ × ℝ ↦ 1 + ccp * Real.cos u.1)
      (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) u₀ := by
    convert (hasFDerivAt_const (1 : ℝ) u₀).add (hcos_f.const_mul ccp) using 1
    exact ContinuousLinearMap.ext fun v ↦ by simp
  have hdiv_f : HasFDerivAt (fun u : ℝ × ℝ × ℝ ↦ β / (1 + ccp * Real.cos u.1))
      (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) u₀ := by
    have hinv : HasFDerivAt (fun u : ℝ × ℝ × ℝ ↦ (1 + ccp * Real.cos u.1)⁻¹)
        (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) u₀ := by
      simpa only [Function.comp_def, smul_zero] using
        (hasDerivAt_inv (one_add_ccp_mul_cos_pos hccp θ₀).ne').comp_hasFDerivAt u₀ hden_f
    simpa only [div_eq_mul_inv, mul_comm, smul_zero] using hinv.const_mul β
  have hf1 := hθ.sin.mul hp
  have hf2 := ((((hasFDerivAt_const (h - Ω) u₀).sub (hp.const_mul (α * s))).add
    (hq.const_mul s)).sub ((((hp.mul hp).sub (hq.mul hq)).add
      (hasFDerivAt_const μ u₀)).mul hcos_f))
  have hf3 := (((((hasFDerivAt_const (α * Ω) u₀).sub hdiv_f).sub (hp.const_mul s)).sub
    (hq.const_mul (α * s))).sub (((hp.const_mul 2).mul hq).mul hcos_f))
  have hprod := hf1.prodMk (hf2.prodMk hf3)
  rw [coherent2Field_def]
  convert hprod using 1
  · funext u; simp [sq]
  · refine ContinuousLinearMap.ext fun ⟨dθ, dp, dq⟩ ↦ ?_
    simp only [π₁, π₂, π₃, u₀, hsin, chartA_apply, chartB_apply, chartLinearizationCLM_apply,
      Complex.ofReal_neg, Complex.ofReal_cos, mul_neg, neg_mul, Complex.add_re, Complex.neg_re,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.cos_ofReal_im,
      Complex.cos_ofReal_re, mul_zero, sub_zero, Complex.ofReal_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, sub_self, add_zero, Complex.mul_im, Complex.add_im,
      one_mul, zero_add, Complex.neg_im, zero_sub, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
      smul_zero, smul_add, ContinuousLinearMap.prod_apply, add_apply,
      smul_apply, smul_eq_mul, sub_apply,
      neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩

private lemma hasFDerivAt_coherent2Field_equil {α β ccp h μ s Ω θ₀ : ℝ} {z₀ : ℂ} {νθ : ℝ}
    {νz : ℂ} (hccp : ccp ∈ Set.Ioo (-1 : ℝ) 1) (hsin : Real.sin θ₀ = 0)
    (hνθ : Real.cos θ₀ * z₀.re = νθ)
    (hνz : 2 * (chartA θ₀ : ℂ) * z₀ + chartB α s = νz) :
    HasFDerivAt (coherent2Field α β ccp h μ s Ω) (chartLinearizationCLM νθ νz)
      (θ₀, z₀.re, z₀.im) := by
  convert hasFDerivAt_coherent2Field_of_sin_zero (α := α) (β := β) (h := h) (μ := μ) (s := s)
    (Ω := Ω) (p₀ := z₀.re) (q₀ := z₀.im) hccp hsin using 2
  · exact hνθ.symm
  · have hz : (z₀.re : ℂ) + Complex.I * (z₀.im : ℂ) = z₀ := Complex.ext (by simp) (by simp)
    rw [hz, hνz]

/-- Linearization (`\eqref{eq:eig1}`) of `coherent2Field` at `Z0Plus` for $c_p \in (-1, 1)$,
exhibiting transverse eigenvalue $+\mathrm{Re}\,z^0_+$ and complexified in-chart eigenvalue
$+\mathrm{i}\,\gamma^0$. -/
theorem hasFDerivAt_coherent2Field_Z0Plus {α β ccp h μ s Ω : ℝ}
    (hccp : ccp ∈ Set.Ioo (-1 : ℝ) 1) :
    HasFDerivAt (coherent2Field α β ccp h μ s Ω)
      (chartLinearizationCLM (z0Plus α β ccp h μ s Ω).re
        (Complex.I * gamma0 α β ccp h μ s Ω))
      (Z0Plus α β ccp h μ s Ω) := by
  rw [Z0Plus_apply]
  exact hasFDerivAt_coherent2Field_equil hccp Real.sin_zero (by simp [Real.cos_zero])
    (by rw [chartA_apply, Real.cos_zero, z0Plus_apply]; push_cast; ring)

/-- Linearization (`\eqref{eq:eig1}`) of `coherent2Field` at `Z0Minus` for $c_p \in (-1, 1)$,
exhibiting transverse eigenvalue $+\mathrm{Re}\,z^0_-$ and complexified in-chart eigenvalue
$-\mathrm{i}\,\gamma^0$. -/
theorem hasFDerivAt_coherent2Field_Z0Minus {α β ccp h μ s Ω : ℝ}
    (hccp : ccp ∈ Set.Ioo (-1 : ℝ) 1) :
    HasFDerivAt (coherent2Field α β ccp h μ s Ω)
      (chartLinearizationCLM (z0Minus α β ccp h μ s Ω).re
        (-(Complex.I * gamma0 α β ccp h μ s Ω)))
      (Z0Minus α β ccp h μ s Ω) := by
  rw [Z0Minus_apply]
  exact hasFDerivAt_coherent2Field_equil hccp Real.sin_zero (by simp [Real.cos_zero])
    (by rw [chartA_apply, Real.cos_zero, z0Minus_apply]; push_cast; ring)

/-- Linearization (`\eqref{eq:eig4}`) of `coherent2Field` at `ZPiPlus` for $c_p \in (-1, 1)$,
exhibiting transverse eigenvalue $-\mathrm{Re}\,z^\pi_+$ and complexified in-chart eigenvalue
$+\mathrm{i}\,\gamma^\pi$. -/
theorem hasFDerivAt_coherent2Field_ZPiPlus {α β ccp h μ s Ω : ℝ}
    (hccp : ccp ∈ Set.Ioo (-1 : ℝ) 1) :
    HasFDerivAt (coherent2Field α β ccp h μ s Ω)
      (chartLinearizationCLM (-(zPiPlus α β ccp h μ s Ω).re)
        (Complex.I * gammaPi α β ccp h μ s Ω))
      (ZPiPlus α β ccp h μ s Ω) := by
  rw [ZPiPlus_apply]
  exact hasFDerivAt_coherent2Field_equil hccp Real.sin_pi (by simp [Real.cos_pi])
    (by rw [chartA_apply, Real.cos_pi, zPiPlus_apply]; push_cast; ring)

/-- Linearization (`\eqref{eq:eig4}`) of `coherent2Field` at `ZPiMinus` for $c_p \in (-1, 1)$,
exhibiting transverse eigenvalue $-\mathrm{Re}\,z^\pi_-$ and complexified in-chart eigenvalue
$-\mathrm{i}\,\gamma^\pi$. -/
theorem hasFDerivAt_coherent2Field_ZPiMinus {α β ccp h μ s Ω : ℝ}
    (hccp : ccp ∈ Set.Ioo (-1 : ℝ) 1) :
    HasFDerivAt (coherent2Field α β ccp h μ s Ω)
      (chartLinearizationCLM (-(zPiMinus α β ccp h μ s Ω).re)
        (-(Complex.I * gammaPi α β ccp h μ s Ω)))
      (ZPiMinus α β ccp h μ s Ω) := by
  rw [ZPiMinus_apply]
  exact hasFDerivAt_coherent2Field_equil hccp Real.sin_pi (by simp [Real.cos_pi])
    (by rw [chartA_apply, Real.cos_pi, zPiMinus_apply]; push_cast; ring)

/-- Counterexample witness at $(\alpha, \beta, c_p, h, \mu, s, \Omega) = (1, 0, 0, 1, -1, 1/2, 1/2)$
disproving the sign $-\sigma\,\mathrm{i}\gamma^0$ in `eq:eig1` (`main.tex:536`): the actual
Jacobian linearization at `Z0Minus` ($\sigma = -1$) has complexified in-chart eigenvalue
$-\mathrm{i}\gamma^0$ with real part $-5/2 < 0$ (matching `main.tex:595`), whereas the printed
formula $-(-1)\mathrm{i}\gamma^0 = +\mathrm{i}\gamma^0$ has opposite real part $+5/2 > 0$. -/
theorem eq_eig1_paper_sign_counterexample :
    let νActual : ℂ := -(Complex.I * gamma0 1 0 0 1 (-1) (1 / 2) (1 / 2))
    let νPaper : ℂ := -(-1 : ℂ) * Complex.I * gamma0 1 0 0 1 (-1) (1 / 2) (1 / 2)
    HasFDerivAt (coherent2Field 1 0 0 1 (-1) (1 / 2) (1 / 2))
      (chartLinearizationCLM (z0Minus 1 0 0 1 (-1) (1 / 2) (1 / 2)).re νActual)
      (Z0Minus 1 0 0 1 (-1) (1 / 2) (1 / 2)) ∧
      νActual.re = -5 / 2 ∧ νPaper.re = 5 / 2 ∧ νPaper ≠ νActual := by
  intro νActual νPaper
  have hdisc : -4 * chartC 1 0 0 1 (-1) (1 / 2) 0 - chartB 1 (1 / 2) ^ 2 =
      (((1 / 2 : ℝ) : ℂ) - Complex.I * ((5 / 2 : ℝ) : ℂ)) ^ 2 := by
    rw [chartC_apply, chartB_apply, chartA_apply, Real.cos_zero]
    apply Complex.ext <;> simp [sq] <;> norm_num
  have hγ : gamma0 1 0 0 1 (-1) (1 / 2) (1 / 2) =
      (((1 / 2 : ℝ) : ℂ) - Complex.I * ((5 / 2 : ℝ) : ℂ)) := by
    rw [gamma0_apply, hdisc, show (1 : ℂ) / 2 = 2⁻¹ by norm_num]
    exact Complex.sq_cpow_two_inv (by simp)
  have hreA : νActual.re = -5 / 2 := by dsimp [νActual]; rw [hγ]; simp; ring
  have hreP : νPaper.re = 5 / 2 := by dsimp [νPaper]; rw [hγ]; simp
  refine ⟨hasFDerivAt_coherent2Field_Z0Minus ⟨by norm_num, by norm_num⟩, hreA, hreP, ?_⟩
  intro heq; have := congrArg Complex.re heq; linarith

/-- Remark 4 (`rem:cycle-to-cycle`): explicit parameter verification of simultaneous neutral
centers ($\mathrm{Im}\,\gamma^0 = 0 < \mathrm{Re}\,\gamma^0$ and
$\mathrm{Im}\,\gamma^\pi = 0 < \mathrm{Re}\,\gamma^\pi$) at $\alpha = 1 / 2, \beta = 1 / 10,
\mu = -1, c_p = -99 / 100, h = 10, s = \sqrt{3960 / 199}, \Omega = 2000 / 199$. -/
theorem rem_simultaneous_centers_example :
    let s := Real.sqrt (3960 / 199)
    let γ0 := gamma0 (1 / 2) (1 / 10) (-99 / 100) 10 (-1) s (2000 / 199)
    let γpi := gammaPi (1 / 2) (1 / 10) (-99 / 100) 10 (-1) s (2000 / 199)
    γ0 = (Real.sqrt (2214 / 199) : ℂ) ∧ γ0.im = 0 ∧ γ0 ≠ 0 ∧
      γpi = (Real.sqrt (2134 / 199) : ℂ) ∧ γpi.im = 0 ∧ γpi ≠ 0 := by
  intro s γ0 γpi; have hs2 : s ^ 2 = 3960 / 199 := Real.sq_sqrt (by positivity)
  obtain ⟨hre0, him0⟩ := chartDiscr_zero_re_im (α := 1 / 2) (β := 1 / 10) (ccp := -99 / 100)
    (h := 10) (μ := -1) (s := s) (Ω := 2000 / 199) (by norm_num)
  obtain ⟨hrepi, himpi⟩ := chartDiscr_pi_re_im (α := 1 / 2) (β := 1 / 10) (ccp := -99 / 100)
    (h := 10) (μ := -1) (s := s) (Ω := 2000 / 199) (by norm_num)
  rw [hs2] at hre0 him0 hrepi himpi; rw [betaPlus_apply] at him0; rw [betaMinus_apply] at himpi
  have hd0_im : (chartDiscr (1 / 2) (1 / 10) (-99 / 100) 10 (-1) s (2000 / 199) 0).im = 0 := by
    rw [him0]; norm_num
  have hd0_re : (chartDiscr (1 / 2) (1 / 10) (-99 / 100) 10 (-1) s (2000 / 199) 0).re =
      2214 / 199 := by rw [hre0]; norm_num
  have hdpi_im : (chartDiscr (1 / 2) (1 / 10) (-99 / 100) 10 (-1) s (2000 / 199) Real.pi).im =
      0 := by rw [himpi]; norm_num
  have hdpi_re : (chartDiscr (1 / 2) (1 / 10) (-99 / 100) 10 (-1) s (2000 / 199) Real.pi).re =
      2134 / 199 := by rw [hrepi]; norm_num
  have hγ0 : γ0 = (Real.sqrt (2214 / 199) : ℂ) := by
    dsimp [γ0]; rw [← chartGamma_zero, chartGamma_apply,
      cpow_half_eq_ofReal_sqrt hd0_im (by rw [hd0_re]; positivity), hd0_re]
  have hγpi : γpi = (Real.sqrt (2134 / 199) : ℂ) := by
    dsimp [γpi]; rw [← chartGamma_pi, chartGamma_apply,
      cpow_half_eq_ofReal_sqrt hdpi_im (by rw [hdpi_re]; positivity), hdpi_re]
  refine ⟨hγ0, by rw [hγ0]; simp, ?_, hγpi, by rw [hγpi]; simp, ?_⟩
  · rw [hγ0]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  · rw [hγpi]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'

/-! ### 6. Global Riemann-Sphere Lyapunov Dichotomy and Asymptotic Selection (Proposition 2) -/

private lemma barrier_trapping_atTop {ρ ρ' : ℝ → ℝ} {a b m T₁ t₀ : ℝ}
    (hρ_deriv : ∀ t, HasDerivAt ρ (ρ' t) t) (hm : 0 < m)
    (hb : b ∈ Set.Ioo (a / 2) (1 - a / 2))
    (hpos : ∀ s ≥ T₁, ρ s ∈ Set.Icc (a / 2) (1 - a / 2) → m ≤ ρ' s)
    (ht₀ : T₁ ≤ t₀) (hinit : b < ρ t₀) :
    ∀ t ≥ t₀, b < ρ t := by
  have hρ_cont : Continuous ρ :=
    (show Differentiable ℝ ρ from fun t ↦ (hρ_deriv t).differentiableAt).continuous
  intro t₁ ht₁; by_contra hle; set S : Set ℝ := Set.Icc t₀ t₁ ∩ {s | ρ s ≤ b}
  set sstar : ℝ := sInf S
  have hs_mem : sstar ∈ S :=
    (isCompact_Icc.inter_right (isClosed_le hρ_cont continuous_const)).sInf_mem
      ⟨t₁, ⟨ht₁, le_rfl⟩, not_lt.mp hle⟩
  have hs_gt : t₀ < sstar := lt_of_le_of_ne hs_mem.1.1 fun heq ↦ (heq ▸ hs_mem.2).not_gt hinit
  have hS_bdd : BddBelow S := ⟨t₀, fun s hs ↦ hs.1.1⟩
  have hρ_eq : ρ sstar = b := by
    apply le_antisymm hs_mem.2; by_contra hlt_b
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp
      ((isOpen_lt hρ_cont continuous_const).mem_nhds (not_le.mp hlt_b))
    set s' := max ((t₀ + sstar) / 2) (sstar - δ / 2)
    have hs'_lt : s' < sstar := max_lt (by linarith) (by linarith)
    have hs'_ball : s' ∈ Metric.ball sstar δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs'_lt)]
      linarith [le_max_right ((t₀ + sstar) / 2) (sstar - δ / 2)]
    exact (csInf_le hS_bdd ⟨⟨le_trans (by linarith) (le_max_left _ _), hs'_lt.le.trans hs_mem.1.2⟩,
      (Set.mem_ofPred.mp (hball hs'_ball)).le⟩).not_gt hs'_lt
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp
    (((isOpen_lt continuous_const hρ_cont).inter (isOpen_lt hρ_cont continuous_const)).mem_nhds
      (show a / 2 < ρ sstar ∧ ρ sstar < 1 - a / 2 from hρ_eq ▸ hb))
  set s₁ := max ((t₀ + sstar) / 2) (sstar - δ / 2)
  have hs₁_lt : s₁ < sstar := max_lt (by linarith) (by linarith)
  have hs₁_ge : t₀ ≤ s₁ := le_trans (by linarith) (le_max_left _ _)
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope ρ ρ' hs₁_lt
    (fun s _ ↦ (hρ_deriv s).continuousAt.continuousWithinAt) (fun s _ ↦ hρ_deriv s)
  have hξ_ball : ξ ∈ Metric.ball sstar δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hξ_mem.2.le)]
    linarith [hξ_mem.1, le_max_right ((t₀ + sstar) / 2) (sstar - δ / 2)]
  have hξ_ge := hpos ξ (ht₀.trans (hs₁_ge.trans hξ_mem.1.le))
    ⟨(hball hξ_ball).1.le, (hball hξ_ball).2.le⟩
  rw [hξ_eq, le_div_iff₀ (sub_pos.mpr hs₁_lt)] at hξ_ge
  have hρ_s₁_lt : ρ s₁ < b := by nlinarith [hρ_eq, sub_pos.mpr hs₁_lt]
  exact (csInf_le hS_bdd ⟨⟨hs₁_ge, hs₁_lt.le.trans hs_mem.1.2⟩, hρ_s₁_lt.le⟩).not_gt hs₁_lt

private lemma unit_interval_lyapunov_dichotomy_atTop {ρ ρ' err : ℝ → ℝ} {c : ℝ}
    (hρ_mem : ∀ t, ρ t ∈ Set.Icc 0 1) (hρ_deriv : ∀ t, HasDerivAt ρ (ρ' t) t)
    (hc : 0 < c) (herr : Tendsto err atTop (𝓝 0))
    (hineq : ∀ t, c * ρ t * (1 - ρ t) - err t ≤ ρ' t) :
    Tendsto ρ atTop (𝓝 0) ∨ Tendsto ρ atTop (𝓝 1) := by
  have hev : ∀ a ∈ Set.Ioo (0 : ℝ) (1 / 4),
      (∀ᶠ t in atTop, ρ t < a) ∨ (∀ᶠ t in atTop, 1 - a < ρ t) := by
    rintro a ⟨ha_pos, ha_lt⟩; set m := c * (a / 2) * (1 - a / 2) / 2
    have hm_pos : 0 < m := div_pos (mul_pos (mul_pos hc (by linarith)) (by linarith)) two_pos
    obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp (herr.eventually (ge_mem_nhds hm_pos))
    have hpos : ∀ s ≥ T₁, ρ s ∈ Set.Icc (a / 2) (1 - a / 2) → m ≤ ρ' s := fun s hs ⟨hlo, hhi⟩ ↦ by
      have hquad : (a / 2) * (1 - a / 2) ≤ ρ s * (1 - ρ s) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]
      have hc_quad : 2 * m ≤ c * ρ s * (1 - ρ s) := by dsimp [m]; nlinarith
      linarith [hineq s, hT₁ s hs]
    by_cases hex : ∃ t₀ ≥ T₁, 1 - a < ρ t₀
    · obtain ⟨t₀, ht₀, hinit⟩ := hex; right; rw [Filter.eventually_atTop]
      exact ⟨t₀, barrier_trapping_atTop hρ_deriv hm_pos ⟨by linarith, by linarith⟩ hpos ht₀ hinit⟩
    · left; rw [Filter.eventually_atTop]; refine ⟨T₁, fun t₀ ht₀ ↦ ?_⟩; by_contra hge_a
      have ha_le : a ≤ ρ t₀ := not_lt.mp hge_a
      have hall_hi : ∀ s ≥ T₁, ρ s ≤ 1 - a := fun s hs ↦ not_lt.mp fun hgt ↦ hex ⟨s, hs, hgt⟩
      have htrap := barrier_trapping_atTop (a := a) (b := 3 * a / 4) hρ_deriv hm_pos
        ⟨by linarith, by linarith⟩ hpos ht₀ (by linarith)
      set t₁ := t₀ + 2 / m
      have ht₁ : t₀ < t₁ := by dsimp [t₁]; linarith [div_pos (two_pos : (0 : ℝ) < 2) hm_pos]
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope ρ ρ' ht₁
        (fun s _ ↦ (hρ_deriv s).continuousAt.continuousWithinAt) (fun s _ ↦ hρ_deriv s)
      have hξ_ge := hpos ξ (ht₀.trans hξ_mem.1.le)
        ⟨by linarith [htrap ξ hξ_mem.1.le], by linarith [hall_hi ξ (ht₀.trans hξ_mem.1.le)]⟩
      rw [hξ_eq, le_div_iff₀ (sub_pos.mpr ht₁), show t₁ - t₀ = 2 / m by dsimp [t₁]; ring,
        mul_div_cancel₀ _ hm_pos.ne'] at hξ_ge
      linarith [(hρ_mem t₁).2, (hρ_mem t₀).1]
  by_cases hall0 : ∀ a ∈ Set.Ioo (0 : ℝ) (1 / 4), ∀ᶠ t in atTop, ρ t < a
  · left; rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [hall0 (min (ε / 2) (1 / 8)) ⟨lt_min (half_pos hε) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num)⟩] with t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hρ_mem t).1]
    exact ht.trans_le ((min_le_left _ _).trans (by linarith))
  · right
    obtain ⟨a₀, hnot0_imp⟩ := not_forall.mp hall0
    obtain ⟨ha₀_mem, hnot0⟩ := not_forall.mp hnot0_imp
    have hhi₀ := (hev a₀ ha₀_mem).resolve_left hnot0
    rw [Metric.tendsto_nhds]; intro ε hε
    set a := min (ε / 2) (1 / 8)
    have ha_mem : a ∈ Set.Ioo (0 : ℝ) (1 / 4) :=
      ⟨lt_min (half_pos hε) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
    have hnot_a : ¬∀ᶠ t in atTop, ρ t < a := fun hlo ↦ by
      obtain ⟨t, ht1, ht2⟩ := (hlo.and hhi₀).exists; linarith [ha_mem.2, ha₀_mem.2]
    filter_upwards [(hev a ha_mem).resolve_left hnot_a] with t ht
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hρ_mem t).2)]
    linarith [min_le_left (ε / 2) (1 / 8)]

private lemma tendsto_of_fubini_study_zero {z : ℝ → ℂ} {zm zp : ℂ} {l : Filter ℝ} (hpm : zp ≠ zm)
    (hρ0 : Tendsto (fun ξ ↦ Complex.normSq (z ξ - zm) /
      (Complex.normSq (z ξ - zm) + Complex.normSq (z ξ - zp))) l (𝓝 0)) :
    Tendsto z l (𝓝 zm) := by
  set d := ‖zp - zm‖; have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hpm)
  set ρ := fun ξ ↦ Complex.normSq (z ξ - zm) /
    (Complex.normSq (z ξ - zm) + Complex.normSq (z ξ - zp))
  have hD_pos : ∀ ξ, 0 < Complex.normSq (z ξ - zm) + Complex.normSq (z ξ - zp) := fun ξ ↦ by
    have htri : d ≤ ‖z ξ - zm‖ + ‖z ξ - zp‖ := by
      simpa [sub_sub_sub_cancel_left] using norm_sub_le (z ξ - zm) (z ξ - zp)
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    nlinarith [sq_nonneg (‖z ξ - zm‖ - ‖z ξ - zp‖)]
  have hns_t : Tendsto (fun ξ ↦ Complex.normSq (z ξ - zm)) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [hρ0.eventually (gt_mem_nhds (lt_min (by norm_num : (0 : ℝ) < 1 / 6)
      (div_pos hε (by positivity : 0 < 4 * d ^ 2))))] with ξ hξ
    set U := Complex.normSq (z ξ - zm); set V := Complex.normSq (z ξ - zp)
    have hV_le : V ≤ 2 * U + 2 * d ^ 2 := by
      have htri : ‖z ξ - zp‖ ≤ ‖z ξ - zm‖ + d := by
        simpa using norm_sub_le (z ξ - zm) (zp - zm)
      rw [show V = ‖z ξ - zp‖ ^ 2 from Complex.normSq_eq_norm_sq _,
          show U = ‖z ξ - zm‖ ^ 2 from Complex.normSq_eq_norm_sq _]
      nlinarith [norm_nonneg (z ξ - zp), sq_nonneg (‖z ξ - zm‖ - d)]
    have hU_eq : U = ρ ξ * (U + V) := (div_mul_cancel₀ U (hD_pos ξ).ne').symm
    have hρ_nonneg : 0 ≤ ρ ξ := div_nonneg (Complex.normSq_nonneg _) (hD_pos ξ).le
    have hρ_16 : ρ ξ < 1 / 6 := hξ.trans_le (min_le_left _ _)
    have hUV_le : U + V ≤ 4 * d ^ 2 := by nlinarith
    have h1 : ρ ξ * (U + V) ≤ ρ ξ * (4 * d ^ 2) := mul_le_mul_of_nonneg_left hUV_le hρ_nonneg
    have h2 : ρ ξ * (4 * d ^ 2) < ε :=
      (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * d ^ 2)).mp (hξ.trans_le (min_le_right _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Complex.normSq_nonneg _)]; linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hns_t
  rw [Real.sqrt_zero] at hsqrt; convert hsqrt using 1; funext ξ
  change ‖z ξ - zm‖ = Real.sqrt (Complex.normSq (z ξ - zm))
  rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

private lemma tendsto_chart_dichotomy_atTop {α β ccp h μ s Ω θ₀ : ℝ} {u : ℝ → ℝ × ℝ × ℝ}
    (hccp : ccp ∈ Set.Ioo (-1 : ℝ) 1) (hA : chartA θ₀ ≠ 0)
    (hγ : (chartGamma α β ccp h μ s Ω θ₀).im ≠ 0)
    (hu : IsCoherent2Sol α β ccp h μ s Ω u)
    (hθ : Tendsto (fun ξ ↦ (u ξ).1) atTop (𝓝 θ₀)) :
    let z := fun ξ ↦ ((u ξ).2.1 : ℂ) + Complex.I * ((u ξ).2.2 : ℂ)
    Tendsto z atTop (𝓝 (chartEquilMinus α β ccp h μ s Ω θ₀)) ∨
      Tendsto z atTop (𝓝 (chartEquilPlus α β ccp h μ s Ω θ₀)) := by
  intro z; set zp := chartEquilPlus α β ccp h μ s Ω θ₀
  set zm := chartEquilMinus α β ccp h μ s Ω θ₀; set γ := chartGamma α β ccp h μ s Ω θ₀
  have hAc : (chartA θ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA
  have hdiff_eq := chartEquilPlus_sub_chartEquilMinus α β ccp h μ s Ω θ₀
  have hpm_ne : zp ≠ zm := chartEquil_ne_of_gamma_ne hA (fun h0 ↦ hγ (by simp [γ, h0]))
  set d := ‖zp - zm‖; have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hpm_ne)
  have hu_comp := (isCoherent2Sol_iff_components α β ccp h μ s Ω u).mp hu
  set z' : ℝ → ℂ := fun ξ ↦
    (chartA (u ξ).1 : ℂ) * z ξ ^ 2 + chartB α s * z ξ + chartC α β ccp h μ Ω (u ξ).1
  have hz_deriv : ∀ ξ, HasDerivAt z (z' ξ) ξ := fun ξ ↦ by
    obtain ⟨_, hp, hq⟩ := hu_comp ξ
    obtain ⟨hre, him⟩ := fiberRiccati_rhs_re_im α β ccp h μ s Ω (u ξ).1 (u ξ).2.1 (u ξ).2.2
    convert hasDerivAt_of_re_im hp hq using 1; dsimp [z', z]; rw [← hre, ← him]
    exact Complex.ext (by simp) (by simp)
  set U := fun ξ ↦ Complex.normSq (z ξ - zm); set V := fun ξ ↦ Complex.normSq (z ξ - zp)
  set D := fun ξ ↦ U ξ + V ξ
  have hD_ge : ∀ ξ, d ^ 2 / 2 ≤ D ξ := fun ξ ↦ by
    have htri : d ≤ ‖z ξ - zm‖ + ‖z ξ - zp‖ := by
      simpa [sub_sub_sub_cancel_left] using norm_sub_le (z ξ - zm) (z ξ - zp)
    dsimp [D, U, V]; rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    nlinarith [sq_nonneg (‖z ξ - zm‖ - ‖z ξ - zp‖)]
  have hD_pos : ∀ ξ, 0 < D ξ := fun ξ ↦ lt_of_lt_of_le (by positivity) (hD_ge ξ)
  set ρ := fun ξ ↦ U ξ / D ξ
  have hρ_mem : ∀ ξ, ρ ξ ∈ Set.Icc 0 1 := fun ξ ↦
    ⟨div_nonneg (Complex.normSq_nonneg _) (hD_pos ξ).le,
      (div_le_one (hD_pos ξ)).mpr (le_add_of_nonneg_right (Complex.normSq_nonneg _))⟩
  set δA := fun ξ ↦ chartA (u ξ).1 - chartA θ₀
  set δC := fun ξ ↦ chartC α β ccp h μ Ω (u ξ).1 - chartC α β ccp h μ Ω θ₀
  set R := fun ξ ↦ (δA ξ : ℂ) * z ξ ^ 2 + δC ξ
  set ρ' := fun ξ ↦ 2 * γ.im * ρ ξ * (1 - ρ ξ) +
    2 * ((zm - zp) * star (z ξ - zp) * star (z ξ - zm) * R ξ).re / D ξ ^ 2
  have hρ_deriv : ∀ ξ, HasDerivAt ρ (ρ' ξ) ξ := fun ξ ↦ by
    have hU_d := hasDerivAt_normSq ((hz_deriv ξ).sub_const zm)
    have hV_d := hasDerivAt_normSq ((hz_deriv ξ).sub_const zp)
    have hD_d : HasDerivAt D (2 * (star (z ξ - zm) * z' ξ).re +
        2 * (star (z ξ - zp) * z' ξ).re) ξ :=
      show HasDerivAt (fun η ↦ U η + V η) _ ξ from hU_d.add hV_d
    convert hU_d.div hD_d (hD_pos ξ).ne' using 1
    have hz'_split : z' ξ = (chartA θ₀ : ℂ) * (z ξ - zp) * (z ξ - zm) + R ξ := by
      have hfac := fiberRiccati_poly_factor (α := α) (β := β) (ccp := ccp) (h := h) (μ := μ)
        (s := s) (Ω := Ω) hA (z ξ)
      dsimp [z', R, δA, δC]; rw [← hfac]; push_cast; ring
    have hpoly : (V ξ : ℂ) * star (z ξ - zm) - (U ξ : ℂ) * star (z ξ - zp) =
        (zm - zp) * star (z ξ - zp) * star (z ξ - zm) := by
      dsimp [U, V]; rw [← Complex.mul_conj (z ξ - zp), ← Complex.mul_conj (z ξ - zm)]; ring
    have hmain_term : (zm - zp) * star (z ξ - zp) * star (z ξ - zm) *
          ((chartA θ₀ : ℂ) * (z ξ - zp) * (z ξ - zm)) =
        (-Complex.I * γ) * (V ξ : ℂ) * (U ξ : ℂ) := by
      have hAzm : (chartA θ₀ : ℂ) * (zm - zp) = -Complex.I * γ := by
        rw [show zm - zp = -(zp - zm) by ring, hdiff_eq]; dsimp [γ]; field_simp [hAc]
      dsimp [U, V]; rw [← Complex.mul_conj (z ξ - zp), ← Complex.mul_conj (z ξ - zm)]
      change (zm - zp) * starRingEnd ℂ (z ξ - zp) * starRingEnd ℂ (z ξ - zm) *
          ((chartA θ₀ : ℂ) * (z ξ - zp) * (z ξ - zm)) =
        (-Complex.I * γ) * ((z ξ - zp) * starRingEnd ℂ (z ξ - zp)) *
          ((z ξ - zm) * starRingEnd ℂ (z ξ - zm))
      linear_combination (z ξ - zp) * starRingEnd ℂ (z ξ - zp) *
        ((z ξ - zm) * starRingEnd ℂ (z ξ - zm)) * hAzm
    have hnum_re : 2 * (star (z ξ - zm) * z' ξ).re * D ξ -
          U ξ * (2 * (star (z ξ - zm) * z' ξ).re + 2 * (star (z ξ - zp) * z' ξ).re) =
        2 * (((V ξ : ℂ) * star (z ξ - zm) - (U ξ : ℂ) * star (z ξ - zp)) * z' ξ).re := by
      have h1 : V ξ * (star (z ξ - zm) * z' ξ).re =
          ((V ξ : ℂ) * star (z ξ - zm) * z' ξ).re := by rw [mul_assoc, Complex.re_ofReal_mul]
      have h2 : U ξ * (star (z ξ - zp) * z' ξ).re =
          ((U ξ : ℂ) * star (z ξ - zp) * z' ξ).re := by rw [mul_assoc, Complex.re_ofReal_mul]
      change 2 * (star (z ξ - zm) * z' ξ).re * (U ξ + V ξ) -
        U ξ * (2 * (star (z ξ - zm) * z' ξ).re + 2 * (star (z ξ - zp) * z' ξ).re) = _
      rw [sub_mul, Complex.sub_re, ← h1, ← h2]; ring
    have hmain_re : (-Complex.I * γ * (V ξ : ℂ) * (U ξ : ℂ)).re = γ.im * V ξ * U ξ := by
      simp [Complex.mul_re, Complex.mul_im]
    have hρ1m : 2 * γ.im * ρ ξ * (1 - ρ ξ) = 2 * γ.im * V ξ * U ξ / D ξ ^ 2 := by
      have hUV : U ξ + V ξ ≠ 0 := (hD_pos ξ).ne'
      change 2 * γ.im * (U ξ / (U ξ + V ξ)) * (1 - U ξ / (U ξ + V ξ)) =
        2 * γ.im * V ξ * U ξ / (U ξ + V ξ) ^ 2
      field_simp [hUV]; ring
    have hmt : ((zm - zp) * star (z ξ - zp) * star (z ξ - zm) *
          ((chartA θ₀ : ℂ) * (z ξ - zp) * (z ξ - zm) + R ξ)).re =
        (-Complex.I * γ * (V ξ : ℂ) * (U ξ : ℂ)).re +
          ((zm - zp) * star (z ξ - zp) * star (z ξ - zm) * R ξ).re := by
      rw [mul_add, Complex.add_re, hmain_term]
    calc ρ' ξ = 2 * (γ.im * V ξ * U ξ +
          ((zm - zp) * star (z ξ - zp) * star (z ξ - zm) * R ξ).re) / D ξ ^ 2 := by
          dsimp only [ρ']; rw [hρ1m]; ring
      _ = 2 * (((V ξ : ℂ) * star (z ξ - zm) - (U ξ : ℂ) * star (z ξ - zp)) * z' ξ).re /
          D ξ ^ 2 := by rw [← hmain_re, hpoly, hz'_split, hmt]
      _ = (2 * (star (z ξ - zm) * z' ξ).re * D ξ -
          U ξ * (2 * (star (z ξ - zm) * z' ξ).re + 2 * (star (z ξ - zp) * z' ξ).re)) /
          D ξ ^ 2 := by rw [← hnum_re]
  set K₁ := d * (2 + 4 * ‖zm‖ ^ 2 / d ^ 2); set K₂ := 2 / d
  set err := fun ξ ↦ K₁ * |δA ξ| + K₂ * ‖δC ξ‖
  have herr_bound : ∀ ξ, |2 * ((zm - zp) * star (z ξ - zp) * star (z ξ - zm) * R ξ).re /
      D ξ ^ 2| ≤ err ξ := fun ξ ↦ by
    rw [abs_div, abs_of_pos (sq_pos_of_pos (hD_pos ξ)), abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (sq_pos_of_pos (hD_pos ξ))]
    have hre_le : |((zm - zp) * star (z ξ - zp) * star (z ξ - zm) * R ξ).re| ≤
        d * ‖z ξ - zp‖ * ‖z ξ - zm‖ * ‖R ξ‖ := by
      refine (Complex.abs_re_le_norm _).trans_eq ?_
      change ‖(zm - zp) * starRingEnd ℂ (z ξ - zp) * starRingEnd ℂ (z ξ - zm) * R ξ‖ = _
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, norm_sub_rev zm zp]
    have hamgm : 2 * ‖z ξ - zp‖ * ‖z ξ - zm‖ ≤ D ξ := by
      dsimp [D, U, V]; rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      nlinarith [sq_nonneg (‖z ξ - zp‖ - ‖z ξ - zm‖)]
    have h1_D : 1 ≤ 2 / d ^ 2 * D ξ := by
      rw [div_mul_eq_mul_div, one_le_div (sq_pos_of_pos hd_pos)]; linarith [hD_ge ξ]
    have hz_sq_le : ‖z ξ‖ ^ 2 ≤ (2 + 4 * ‖zm‖ ^ 2 / d ^ 2) * D ξ := by
      have htri : ‖z ξ‖ ≤ ‖z ξ - zm‖ + ‖zm‖ := by
        simpa [sub_add_cancel] using norm_add_le (z ξ - zm) zm
      have h1 : ‖z ξ‖ ^ 2 ≤ 2 * U ξ + 2 * ‖zm‖ ^ 2 := by
        dsimp [U]; rw [Complex.normSq_eq_norm_sq]
        nlinarith [norm_nonneg (z ξ), sq_nonneg (‖z ξ - zm‖ - ‖zm‖)]
      have hU_le : U ξ ≤ D ξ := le_add_of_nonneg_right (Complex.normSq_nonneg _)
      have hzm_D : 2 * ‖zm‖ ^ 2 ≤ 4 * ‖zm‖ ^ 2 / d ^ 2 * D ξ := by
        linarith [mul_le_mul_of_nonneg_left h1_D (by positivity : 0 ≤ 2 * ‖zm‖ ^ 2),
          show 2 * ‖zm‖ ^ 2 * (2 / d ^ 2 * D ξ) = 4 * ‖zm‖ ^ 2 / d ^ 2 * D ξ by ring]
      linarith
    have hR_le :
        ‖R ξ‖ ≤ (|δA ξ| * (2 + 4 * ‖zm‖ ^ 2 / d ^ 2) + ‖δC ξ‖ * (2 / d ^ 2)) * D ξ := by
      have htri : ‖R ξ‖ ≤ |δA ξ| * ‖z ξ‖ ^ 2 + ‖δC ξ‖ := by
        dsimp [R]; refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      linarith [mul_le_mul_of_nonneg_left hz_sq_le (abs_nonneg (δA ξ)),
        le_mul_of_one_le_right (norm_nonneg (δC ξ)) h1_D]
    have hprod1 : 2 * |((zm - zp) * star (z ξ - zp) * star (z ξ - zm) * R ξ).re| ≤
        d * D ξ * ‖R ξ‖ := by
      have h2 := mul_le_mul_of_nonneg_left hre_le (by norm_num : (0 : ℝ) ≤ 2)
      rw [show 2 * (d * ‖z ξ - zp‖ * ‖z ξ - zm‖ * ‖R ξ‖) =
          d * (2 * ‖z ξ - zp‖ * ‖z ξ - zm‖) * ‖R ξ‖ by ring] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hamgm hd_pos.le) (norm_nonneg _))
    have hprod2 : d * D ξ * ‖R ξ‖ ≤ err ξ * D ξ ^ 2 := by
      refine (mul_le_mul_of_nonneg_left hR_le (mul_nonneg hd_pos.le (hD_pos ξ).le)).trans_eq ?_
      dsimp [err, K₁, K₂]; field_simp [hd_pos.ne']
    exact hprod1.trans hprod2
  have herr_tendsto : Tendsto err atTop (𝓝 0) := by
    have hA_cont : ContinuousAt chartA θ₀ := by
      rw [chartA_def]; exact Real.continuous_cos.continuousAt.neg
    have hδA : Tendsto (fun ξ ↦ |δA ξ|) atTop (𝓝 0) := by
      have hlim := (hA_cont.tendsto.comp hθ).sub_const (chartA θ₀)
      rw [sub_self] at hlim
      have h0 := (continuous_abs.tendsto 0).comp hlim; rwa [abs_zero] at h0
    have hden_ne : 1 - chartA θ₀ * ccp ≠ 0 := by
      have hpos := one_add_ccp_mul_cos_pos hccp θ₀; rw [chartA_apply]; linarith
    have hC_cont : ContinuousAt (chartC α β ccp h μ Ω) θ₀ := by
      rw [chartC_def]
      exact (Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_const.add (hA_cont.mul continuousAt_const))).add
        (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
          (continuousAt_const.sub (continuousAt_const.div
            (continuousAt_const.sub (hA_cont.mul continuousAt_const)) hden_ne))))
    have hδC : Tendsto (fun ξ ↦ ‖δC ξ‖) atTop (𝓝 0) := by
      have hlim := (hC_cont.tendsto.comp hθ).sub_const (chartC α β ccp h μ Ω θ₀)
      rw [sub_self] at hlim
      have h0 := (continuous_norm.tendsto 0).comp hlim; rwa [norm_zero] at h0
    simpa [mul_zero, add_zero] using (hδA.const_mul K₁).add (hδC.const_mul K₂)
  have hρ_dich : Tendsto ρ atTop (𝓝 0) ∨ Tendsto ρ atTop (𝓝 1) := by
    rcases lt_or_gt_of_ne hγ with hneg | hpos
    · set σ := fun ξ ↦ 1 - ρ ξ
      have hc : 0 < 2 * (-γ.im) := by linarith
      have hσ_ineq : ∀ ξ, 2 * (-γ.im) * σ ξ * (1 - σ ξ) - err ξ ≤ -ρ' ξ := fun ξ ↦ by
        have hb := (abs_le.mp (herr_bound ξ)).2; dsimp [σ, ρ'] at hb ⊢; linarith
      rcases unit_interval_lyapunov_dichotomy_atTop
        (fun ξ ↦ ⟨sub_nonneg.mpr (hρ_mem ξ).2, sub_le_self 1 (hρ_mem ξ).1⟩)
        (fun ξ ↦ by convert (hasDerivAt_const ξ (1 : ℝ)).sub (hρ_deriv ξ) using 1; ring)
        hc herr_tendsto hσ_ineq with hσ0 | hσ1
      · right; simpa [σ] using tendsto_const_nhds (x := (1 : ℝ)).sub hσ0
      · left; simpa [σ] using tendsto_const_nhds (x := (1 : ℝ)).sub hσ1
    · exact unit_interval_lyapunov_dichotomy_atTop hρ_mem hρ_deriv (by linarith) herr_tendsto
        fun ξ ↦ by have hb := (abs_le.mp (herr_bound ξ)).1; dsimp [ρ'] at hb ⊢
                   nlinarith [mul_nonneg (hρ_mem ξ).1 (sub_nonneg.mpr (hρ_mem ξ).2)]
  rcases hρ_dich with hρ0 | hρ1
  · exact Or.inl (tendsto_of_fubini_study_zero hpm_ne hρ0)
  · right
    have h1ρ : Tendsto (fun ξ ↦ V ξ / (V ξ + U ξ)) atTop (𝓝 0) := by
      have hsub : Tendsto (fun ξ ↦ 1 - ρ ξ) atTop (𝓝 0) := by
        simpa [sub_self] using tendsto_const_nhds (x := (1 : ℝ)).sub hρ1
      refine hsub.congr fun ξ ↦ ?_
      have hρv : ρ ξ = U ξ / (U ξ + V ξ) := rfl
      have hUV : U ξ + V ξ ≠ 0 := (hD_pos ξ).ne'
      rw [hρv, one_sub_div hUV, add_sub_cancel_left, add_comm (U ξ) (V ξ)]
    exact tendsto_of_fubini_study_zero hpm_ne.symm h1ρ

private lemma tendsto_chart_dichotomy_atBot {α β ccp h μ s Ω θ₀ : ℝ} {u : ℝ → ℝ × ℝ × ℝ}
    (hccp : ccp ∈ Set.Ioo (-1 : ℝ) 1) (hA : chartA θ₀ ≠ 0)
    (hγ : (chartGamma α β ccp h μ s Ω θ₀).im ≠ 0)
    (hu : IsCoherent2Sol α β ccp h μ s Ω u)
    (hθ : Tendsto (fun ξ ↦ (u ξ).1) atBot (𝓝 θ₀)) :
    let z := fun ξ ↦ ((u ξ).2.1 : ℂ) + Complex.I * ((u ξ).2.2 : ℂ)
    Tendsto z atBot (𝓝 (chartEquilMinus α β ccp h μ s Ω θ₀)) ∨
      Tendsto z atBot (𝓝 (chartEquilPlus α β ccp h μ s Ω θ₀)) := by
  intro z
  have hu_ref := (isCoherent2Sol_spatialReflectSol_iff α β ccp h μ s Ω u).mpr hu
  have hB_neg : chartB α (-s) = -chartB α s := by rw [chartB_apply, chartB_apply]; push_cast; ring
  have hγ_eq : chartGamma α β ccp h μ (-s) Ω θ₀ = chartGamma α β ccp h μ s Ω θ₀ := by
    rw [chartGamma_apply, chartGamma_apply, chartDiscr_apply, chartDiscr_apply, hB_neg, neg_sq]
  have hzp_neg : chartEquilPlus α β ccp h μ (-s) Ω θ₀ = -chartEquilMinus α β ccp h μ s Ω θ₀ := by
    rw [chartEquilPlus_apply, chartEquilMinus_apply, hB_neg, hγ_eq]; ring
  have hzm_neg : chartEquilMinus α β ccp h μ (-s) Ω θ₀ = -chartEquilPlus α β ccp h μ s Ω θ₀ := by
    rw [chartEquilMinus_apply, chartEquilPlus_apply, hB_neg, hγ_eq]; ring
  have hθ_ref : Tendsto (fun ξ ↦ (spatialReflectSol u ξ).1) atTop (𝓝 θ₀) := by
    convert hθ.comp tendsto_neg_atTop_atBot using 1; funext ξ; simp [spatialReflectSol_apply]
  rcases tendsto_chart_dichotomy_atTop hccp hA (by rwa [hγ_eq]) hu_ref hθ_ref with hm | hp
  · right; rw [hzm_neg] at hm
    have h1 := (hm.comp tendsto_neg_atBot_atTop).neg; rw [neg_neg] at h1
    convert h1 using 1; funext ξ; simp [spatialReflectSol_apply, z]; ring
  · left; rw [hzp_neg] at hp
    have h1 := (hp.comp tendsto_neg_atBot_atTop).neg; rw [neg_neg] at h1
    convert h1 using 1; funext ξ; simp [spatialReflectSol_apply, z]; ring

private lemma tendsto_prod_of_tendsto_theta_z {u : ℝ → ℝ × ℝ × ℝ} {θ₀ : ℝ} {z₀ : ℂ} {l : Filter ℝ}
    (hθ : Tendsto (fun ξ ↦ (u ξ).1) l (𝓝 θ₀))
    (hz : Tendsto (fun ξ ↦ ((u ξ).2.1 : ℂ) + Complex.I * ((u ξ).2.2 : ℂ)) l (𝓝 z₀)) :
    Tendsto u l (𝓝 (θ₀, z₀.re, z₀.im)) := by
  have hp : Tendsto (fun ξ ↦ (u ξ).2.1) l (𝓝 z₀.re) := by
    convert (Complex.continuous_re.tendsto z₀).comp hz using 1; funext ξ; simp
  have hq : Tendsto (fun ξ ↦ (u ξ).2.2) l (𝓝 z₀.im) := by
    convert (Complex.continuous_im.tendsto z₀).comp hz using 1; funext ξ; simp
  exact hθ.prodMk_nhds (hp.prodMk_nhds hq)

/-- Global Riemann-sphere dichotomy at $\xi \to -\infty$ on $\{\theta = 0\}$ when
$\mathrm{Im}\,\gamma^0 \neq 0$. -/
theorem tendsto_chartZero_dichotomy_atBot {α β ccp h μ s Ω : ℝ} {u : ℝ → ℝ × ℝ × ℝ}
    (hccp : ccp ∈ Set.Ioo (-1 : ℝ) 1) (hγ : (gamma0 α β ccp h μ s Ω).im ≠ 0)
    (hu : IsCoherent2Sol α β ccp h μ s Ω u)
    (hθ : Tendsto (fun ξ ↦ (u ξ).1) atBot (𝓝 0)) :
    (Tendsto (fun ξ ↦ ((u ξ).2.1 : ℂ) + Complex.I * ((u ξ).2.2 : ℂ)) atBot
        (𝓝 (z0Minus α β ccp h μ s Ω)) ∧
      Tendsto u atBot (𝓝 (Z0Minus α β ccp h μ s Ω))) ∨
    (Tendsto (fun ξ ↦ ((u ξ).2.1 : ℂ) + Complex.I * ((u ξ).2.2 : ℂ)) atBot
        (𝓝 (z0Plus α β ccp h μ s Ω)) ∧
      Tendsto u atBot (𝓝 (Z0Plus α β ccp h μ s Ω))) := by
  have hd := tendsto_chart_dichotomy_atBot hccp (by simp [chartA_apply])
    (by rwa [chartGamma_zero]) hu hθ
  rw [chartEquilMinus_zero, chartEquilPlus_zero] at hd
  rcases hd with hm | hp
  · exact Or.inl ⟨hm, Z0Minus_apply α β ccp h μ s Ω ▸ tendsto_prod_of_tendsto_theta_z hθ hm⟩
  · exact Or.inr ⟨hp, Z0Plus_apply α β ccp h μ s Ω ▸ tendsto_prod_of_tendsto_theta_z hθ hp⟩

/-- Global Riemann-sphere dichotomy at $\xi \to +\infty$ on $\{\theta = 0\}$ when
$\mathrm{Im}\,\gamma^0 \neq 0$. -/
theorem tendsto_chartZero_dichotomy_atTop {α β ccp h μ s Ω : ℝ} {u : ℝ → ℝ × ℝ × ℝ}
    (hccp : ccp ∈ Set.Ioo (-1 : ℝ) 1) (hγ : (gamma0 α β ccp h μ s Ω).im ≠ 0)
    (hu : IsCoherent2Sol α β ccp h μ s Ω u)
    (hθ : Tendsto (fun ξ ↦ (u ξ).1) atTop (𝓝 0)) :
    (Tendsto (fun ξ ↦ ((u ξ).2.1 : ℂ) + Complex.I * ((u ξ).2.2 : ℂ)) atTop
        (𝓝 (z0Minus α β ccp h μ s Ω)) ∧
      Tendsto u atTop (𝓝 (Z0Minus α β ccp h μ s Ω))) ∨
    (Tendsto (fun ξ ↦ ((u ξ).2.1 : ℂ) + Complex.I * ((u ξ).2.2 : ℂ)) atTop
        (𝓝 (z0Plus α β ccp h μ s Ω)) ∧
      Tendsto u atTop (𝓝 (Z0Plus α β ccp h μ s Ω))) := by
  have hd := tendsto_chart_dichotomy_atTop hccp (by simp [chartA_apply])
    (by rwa [chartGamma_zero]) hu hθ
  rw [chartEquilMinus_zero, chartEquilPlus_zero] at hd
  rcases hd with hm | hp
  · exact Or.inl ⟨hm, Z0Minus_apply α β ccp h μ s Ω ▸ tendsto_prod_of_tendsto_theta_z hθ hm⟩
  · exact Or.inr ⟨hp, Z0Plus_apply α β ccp h μ s Ω ▸ tendsto_prod_of_tendsto_theta_z hθ hp⟩

/-- Global Riemann-sphere dichotomy at $\xi \to +\infty$ on $\{\theta = \pi\}$ when
$\mathrm{Im}\,\gamma^\pi \neq 0$. -/
theorem tendsto_chartPi_dichotomy_atTop {α β ccp h μ s Ω : ℝ} {u : ℝ → ℝ × ℝ × ℝ}
    (hccp : ccp ∈ Set.Ioo (-1 : ℝ) 1) (hγ : (gammaPi α β ccp h μ s Ω).im ≠ 0)
    (hu : IsCoherent2Sol α β ccp h μ s Ω u)
    (hθ : Tendsto (fun ξ ↦ (u ξ).1) atTop (𝓝 Real.pi)) :
    (Tendsto (fun ξ ↦ ((u ξ).2.1 : ℂ) + Complex.I * ((u ξ).2.2 : ℂ)) atTop
        (𝓝 (zPiMinus α β ccp h μ s Ω)) ∧
      Tendsto u atTop (𝓝 (ZPiMinus α β ccp h μ s Ω))) ∨
    (Tendsto (fun ξ ↦ ((u ξ).2.1 : ℂ) + Complex.I * ((u ξ).2.2 : ℂ)) atTop
        (𝓝 (zPiPlus α β ccp h μ s Ω)) ∧
      Tendsto u atTop (𝓝 (ZPiPlus α β ccp h μ s Ω))) := by
  have hd := tendsto_chart_dichotomy_atTop hccp (by simp [chartA_apply])
    (by rwa [chartGamma_pi]) hu hθ
  rw [chartEquilMinus_pi, chartEquilPlus_pi] at hd
  rcases hd with hm | hp
  · exact Or.inl ⟨hm, ZPiMinus_apply α β ccp h μ s Ω ▸ tendsto_prod_of_tendsto_theta_z hθ hm⟩
  · exact Or.inr ⟨hp, ZPiPlus_apply α β ccp h μ s Ω ▸ tendsto_prod_of_tendsto_theta_z hθ hp⟩

/-- Global Riemann-sphere dichotomy at $\xi \to -\infty$ on $\{\theta = \pi\}$ when
$\mathrm{Im}\,\gamma^\pi \neq 0$. -/
theorem tendsto_chartPi_dichotomy_atBot {α β ccp h μ s Ω : ℝ} {u : ℝ → ℝ × ℝ × ℝ}
    (hccp : ccp ∈ Set.Ioo (-1 : ℝ) 1) (hγ : (gammaPi α β ccp h μ s Ω).im ≠ 0)
    (hu : IsCoherent2Sol α β ccp h μ s Ω u)
    (hθ : Tendsto (fun ξ ↦ (u ξ).1) atBot (𝓝 Real.pi)) :
    (Tendsto (fun ξ ↦ ((u ξ).2.1 : ℂ) + Complex.I * ((u ξ).2.2 : ℂ)) atBot
        (𝓝 (zPiMinus α β ccp h μ s Ω)) ∧
      Tendsto u atBot (𝓝 (ZPiMinus α β ccp h μ s Ω))) ∨
    (Tendsto (fun ξ ↦ ((u ξ).2.1 : ℂ) + Complex.I * ((u ξ).2.2 : ℂ)) atBot
        (𝓝 (zPiPlus α β ccp h μ s Ω)) ∧
      Tendsto u atBot (𝓝 (ZPiPlus α β ccp h μ s Ω))) := by
  have hd := tendsto_chart_dichotomy_atBot hccp (by simp [chartA_apply])
    (by rwa [chartGamma_pi]) hu hθ
  rw [chartEquilMinus_pi, chartEquilPlus_pi] at hd
  rcases hd with hm | hp
  · exact Or.inl ⟨hm, ZPiMinus_apply α β ccp h μ s Ω ▸ tendsto_prod_of_tendsto_theta_z hθ hm⟩
  · exact Or.inr ⟨hp, ZPiPlus_apply α β ccp h μ s Ω ▸ tendsto_prod_of_tendsto_theta_z hθ hp⟩

private lemma not_tendsto_z_atBot_of_re_neg {α β ccp h μ s Ω : ℝ} {u : ℝ → ℝ × ℝ × ℝ} {z₀ : ℂ}
    (hu : IsCoherent2Sol α β ccp h μ s Ω u) (hmem : ∀ ξ, (u ξ).1 ∈ Set.Ioo 0 Real.pi)
    (hθ : Tendsto (fun ξ ↦ (u ξ).1) atBot (𝓝 0)) (hre : z₀.re < 0) :
    ¬Tendsto (fun ξ ↦ ((u ξ).2.1 : ℂ) + Complex.I * ((u ξ).2.2 : ℂ)) atBot (𝓝 z₀) := by
  intro hz
  have hp : Tendsto (fun ξ ↦ (u ξ).2.1) atBot (𝓝 z₀.re) := by
    convert (Complex.continuous_re.tendsto z₀).comp hz using 1; funext ξ; simp
  obtain ⟨T, hT⟩ := Filter.eventually_atBot.mp (hp.eventually (gt_mem_nhds hre))
  have hu_comp := (isCoherent2Sol_iff_components α β ccp h μ s Ω u).mp hu
  obtain ⟨ξ₁_raw, hξ₁_ev⟩ := Filter.eventually_atBot.mp (hθ.eventually (gt_mem_nhds (hmem T).1))
  set ξ₁ := min ξ₁_raw (T - 1); have hlt : ξ₁ < T := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun ξ ↦ (u ξ).1)
    (fun ξ ↦ Real.sin (u ξ).1 * (u ξ).2.1) hlt
    (fun ξ _ ↦ (hu_comp ξ).1.continuousAt.continuousWithinAt) (fun ξ _ ↦ (hu_comp ξ).1)
  have hneg := mul_neg_of_pos_of_neg (Real.sin_pos_of_pos_of_lt_pi (hmem c).1 (hmem c).2)
    (hT c hc_mem.2.le)
  have hpos := div_pos (sub_pos.mpr (hξ₁_ev ξ₁ (min_le_left _ _))) (sub_pos.mpr hlt)
  linarith

private lemma not_tendsto_z_atTop_of_re_neg {α β ccp h μ s Ω : ℝ} {u : ℝ → ℝ × ℝ × ℝ} {z₀ : ℂ}
    (hu : IsCoherent2Sol α β ccp h μ s Ω u) (hmem : ∀ ξ, (u ξ).1 ∈ Set.Ioo 0 Real.pi)
    (hθ : Tendsto (fun ξ ↦ (u ξ).1) atTop (𝓝 Real.pi)) (hre : z₀.re < 0) :
    ¬Tendsto (fun ξ ↦ ((u ξ).2.1 : ℂ) + Complex.I * ((u ξ).2.2 : ℂ)) atTop (𝓝 z₀) := by
  intro hz
  have hp : Tendsto (fun ξ ↦ (u ξ).2.1) atTop (𝓝 z₀.re) := by
    convert (Complex.continuous_re.tendsto z₀).comp hz using 1; funext ξ; simp
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (hp.eventually (gt_mem_nhds hre))
  have hu_comp := (isCoherent2Sol_iff_components α β ccp h μ s Ω u).mp hu
  obtain ⟨ξ₁_raw, hξ₁_ev⟩ := Filter.eventually_atTop.mp (hθ.eventually (lt_mem_nhds (hmem T).2))
  set ξ₁ := max ξ₁_raw (T + 1)
  have hlt : T < ξ₁ := (by linarith : T < T + 1).trans_le (le_max_right _ _)
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun ξ ↦ (u ξ).1)
    (fun ξ ↦ Real.sin (u ξ).1 * (u ξ).2.1) hlt
    (fun ξ _ ↦ (hu_comp ξ).1.continuousAt.continuousWithinAt) (fun ξ _ ↦ (hu_comp ξ).1)
  have hneg := mul_neg_of_pos_of_neg (Real.sin_pos_of_pos_of_lt_pi (hmem c).1 (hmem c).2)
    (hT c hc_mem.1.le)
  have hpos := div_pos (sub_pos.mpr (hξ₁_ev ξ₁ (le_max_left _ _))) (sub_pos.mpr hlt)
  linarith

/-- Characterization of $\mathrm{Im}\,\gamma^0 < 0$ for $\alpha > 0$: equivalent to
$\beta^+ / \alpha - s^2 / 2 < \Omega$. -/
theorem gamma0_im_neg_iff {α β ccp h μ s Ω : ℝ} (hα : 0 < α) :
    (gamma0 α β ccp h μ s Ω).im < 0 ↔ betaPlus β ccp / α - s ^ 2 / 2 < Ω := by
  rw [← chartGamma_zero, chartGamma_apply, cpow_half_im_neg_iff,
    (chartDiscr_zero_re_im (β := β) (ccp := ccp) (h := h) (μ := μ) (s := s) (Ω := Ω) hα.ne').2]
  exact ⟨fun hlt ↦ by nlinarith, fun hlt ↦ by nlinarith⟩

/-- Characterization of $0 < \mathrm{Im}\,\gamma^0$ for $\alpha > 0$: equivalent to
$\Omega < \beta^+ / \alpha - s^2 / 2$, or $\Omega = \beta^+ / \alpha - s^2 / 2$ and
$\Omega < h - \mu + \frac{s^2}{4}(\alpha^2 - 1)$. -/
theorem gamma0_im_pos_iff {α β ccp h μ s Ω : ℝ} (hα : 0 < α) :
    0 < (gamma0 α β ccp h μ s Ω).im ↔
      Ω < betaPlus β ccp / α - s ^ 2 / 2 ∨
        (Ω = betaPlus β ccp / α - s ^ 2 / 2 ∧ Ω < h - μ + s ^ 2 / 4 * (α ^ 2 - 1)) := by
  rw [← chartGamma_zero, chartGamma_apply, cpow_half_im_pos_iff]
  obtain ⟨hre, him⟩ := chartDiscr_zero_re_im (β := β) (ccp := ccp) (h := h) (μ := μ) (s := s)
    (Ω := Ω) hα.ne'
  rw [him, hre]
  constructor
  · rintro (hpos | ⟨h0, hneg⟩)
    · exact Or.inl (by nlinarith)
    · exact Or.inr ⟨by nlinarith, by linarith⟩
  · rintro (hlt | ⟨rfl, hlt⟩)
    · exact Or.inl (by nlinarith)
    · exact Or.inr ⟨by ring, by linarith⟩

/-- Proposition 2 (asymptotic selection of $Z^0_-$ as $\xi \to -\infty$): for $c_p \in (-1, 1)$,
$\mathrm{Im}\,\gamma^0 \neq 0$, and $\mathrm{Re}\,z^0_+ < 0$, every solution `u` with
$\theta(\xi) \in (0, \pi)$ and $\theta(\xi) \to 0$ as $\xi \to -\infty$ satisfies
$(p + \mathrm{i} q)(\xi) \to z^0_-$ and $u(\xi) \to Z^0_-$ as $\xi \to -\infty$. -/
theorem prop_equilibrium_selection_atBot_z0Minus {α β ccp h μ s Ω : ℝ} {u : ℝ → ℝ × ℝ × ℝ}
    (hccp : ccp ∈ Set.Ioo (-1 : ℝ) 1) (hγ : (gamma0 α β ccp h μ s Ω).im ≠ 0)
    (hzp_re : (z0Plus α β ccp h μ s Ω).re < 0) (hu : IsCoherent2Sol α β ccp h μ s Ω u)
    (hmem : ∀ ξ, (u ξ).1 ∈ Set.Ioo 0 Real.pi) (hθ : Tendsto (fun ξ ↦ (u ξ).1) atBot (𝓝 0)) :
    Tendsto (fun ξ ↦ ((u ξ).2.1 : ℂ) + Complex.I * ((u ξ).2.2 : ℂ)) atBot
        (𝓝 (z0Minus α β ccp h μ s Ω)) ∧
      Tendsto u atBot (𝓝 (Z0Minus α β ccp h μ s Ω)) :=
  (tendsto_chartZero_dichotomy_atBot hccp hγ hu hθ).resolve_right fun hp ↦
    not_tendsto_z_atBot_of_re_neg hu hmem hθ hzp_re hp.1

/-- Proposition 2 in the parameter regime $\Omega > \beta^+ / \alpha - s^2 / 2$ ($\alpha > 0$,
$\mathrm{Im}\,\gamma^0 < 0$) and $\mathrm{Re}\,z^0_+ < 0$: $(p + \mathrm{i} q)(\xi) \to z^0_-$
and $u(\xi) \to Z^0_-$ as $\xi \to -\infty$. -/
theorem prop_equilibrium_selection_atBot_gt {α β ccp h μ s Ω : ℝ} {u : ℝ → ℝ × ℝ × ℝ}
    (hα : 0 < α) (hccp : ccp ∈ Set.Ioo (-1 : ℝ) 1)
    (hΩ : betaPlus β ccp / α - s ^ 2 / 2 < Ω) (hzp_re : (z0Plus α β ccp h μ s Ω).re < 0)
    (hu : IsCoherent2Sol α β ccp h μ s Ω u) (hmem : ∀ ξ, (u ξ).1 ∈ Set.Ioo 0 Real.pi)
    (hθ : Tendsto (fun ξ ↦ (u ξ).1) atBot (𝓝 0)) :
    Tendsto (fun ξ ↦ ((u ξ).2.1 : ℂ) + Complex.I * ((u ξ).2.2 : ℂ)) atBot
        (𝓝 (z0Minus α β ccp h μ s Ω)) ∧
      Tendsto u atBot (𝓝 (Z0Minus α β ccp h μ s Ω)) :=
  prop_equilibrium_selection_atBot_z0Minus hccp ((gamma0_im_neg_iff hα).mpr hΩ).ne hzp_re hu hmem hθ

/-- Proposition 2 (asymptotic selection of $Z^0_+$ as $\xi \to -\infty$): for $c_p \in (-1, 1)$,
$\mathrm{Im}\,\gamma^0 \neq 0$, and $\mathrm{Re}\,z^0_- < 0$, every solution `u` with
$\theta(\xi) \in (0, \pi)$ and $\theta(\xi) \to 0$ as $\xi \to -\infty$ satisfies
$(p + \mathrm{i} q)(\xi) \to z^0_+$ and $u(\xi) \to Z^0_+$ as $\xi \to -\infty$. -/
theorem prop_equilibrium_selection_atBot_z0Plus {α β ccp h μ s Ω : ℝ} {u : ℝ → ℝ × ℝ × ℝ}
    (hccp : ccp ∈ Set.Ioo (-1 : ℝ) 1) (hγ : (gamma0 α β ccp h μ s Ω).im ≠ 0)
    (hzm_re : (z0Minus α β ccp h μ s Ω).re < 0) (hu : IsCoherent2Sol α β ccp h μ s Ω u)
    (hmem : ∀ ξ, (u ξ).1 ∈ Set.Ioo 0 Real.pi) (hθ : Tendsto (fun ξ ↦ (u ξ).1) atBot (𝓝 0)) :
    Tendsto (fun ξ ↦ ((u ξ).2.1 : ℂ) + Complex.I * ((u ξ).2.2 : ℂ)) atBot
        (𝓝 (z0Plus α β ccp h μ s Ω)) ∧
      Tendsto u atBot (𝓝 (Z0Plus α β ccp h μ s Ω)) :=
  (tendsto_chartZero_dichotomy_atBot hccp hγ hu hθ).resolve_left fun hm ↦
    not_tendsto_z_atBot_of_re_neg hu hmem hθ hzm_re hm.1

/-- Proposition 2 in the parameter regime $\Omega < \beta^+ / \alpha - s^2 / 2$ (or equality with
$\Omega < h - \mu + \frac{s^2}{4}(\alpha^2 - 1)$) for $\alpha > 0$ and $\mathrm{Re}\,z^0_- < 0$:
$(p + \mathrm{i} q)(\xi) \to z^0_+$ and $u(\xi) \to Z^0_+$ as $\xi \to -\infty$. -/
theorem prop_equilibrium_selection_atBot_lt {α β ccp h μ s Ω : ℝ} {u : ℝ → ℝ × ℝ × ℝ}
    (hα : 0 < α) (hccp : ccp ∈ Set.Ioo (-1 : ℝ) 1)
    (hΩ : Ω < betaPlus β ccp / α - s ^ 2 / 2 ∨
      (Ω = betaPlus β ccp / α - s ^ 2 / 2 ∧ Ω < h - μ + s ^ 2 / 4 * (α ^ 2 - 1)))
    (hzm_re : (z0Minus α β ccp h μ s Ω).re < 0) (hu : IsCoherent2Sol α β ccp h μ s Ω u)
    (hmem : ∀ ξ, (u ξ).1 ∈ Set.Ioo 0 Real.pi) (hθ : Tendsto (fun ξ ↦ (u ξ).1) atBot (𝓝 0)) :
    Tendsto (fun ξ ↦ ((u ξ).2.1 : ℂ) + Complex.I * ((u ξ).2.2 : ℂ)) atBot
        (𝓝 (z0Plus α β ccp h μ s Ω)) ∧
      Tendsto u atBot (𝓝 (Z0Plus α β ccp h μ s Ω)) :=
  prop_equilibrium_selection_atBot_z0Plus hccp
    ((gamma0_im_pos_iff hα).mpr hΩ).ne' hzm_re hu hmem hθ

/-- Symmetric $\xi \to +\infty$ saddle selection on $\{\theta = \pi\}$ when
$\mathrm{Im}\,\gamma^\pi \neq 0$ and $\mathrm{Re}\,z^\pi_+ < 0$. -/
theorem prop_equilibrium_selection_atTop_zPiMinus {α β ccp h μ s Ω : ℝ} {u : ℝ → ℝ × ℝ × ℝ}
    (hccp : ccp ∈ Set.Ioo (-1 : ℝ) 1) (hγ : (gammaPi α β ccp h μ s Ω).im ≠ 0)
    (hzp_re : (zPiPlus α β ccp h μ s Ω).re < 0) (hu : IsCoherent2Sol α β ccp h μ s Ω u)
    (hmem : ∀ ξ, (u ξ).1 ∈ Set.Ioo 0 Real.pi)
    (hθ : Tendsto (fun ξ ↦ (u ξ).1) atTop (𝓝 Real.pi)) :
    Tendsto (fun ξ ↦ ((u ξ).2.1 : ℂ) + Complex.I * ((u ξ).2.2 : ℂ)) atTop
        (𝓝 (zPiMinus α β ccp h μ s Ω)) ∧
      Tendsto u atTop (𝓝 (ZPiMinus α β ccp h μ s Ω)) :=
  (tendsto_chartPi_dichotomy_atTop hccp hγ hu hθ).resolve_right fun hp ↦
    not_tendsto_z_atTop_of_re_neg hu hmem hθ hzp_re hp.1

/-- Symmetric $\xi \to +\infty$ saddle selection on $\{\theta = \pi\}$ when
$\mathrm{Im}\,\gamma^\pi \neq 0$ and $\mathrm{Re}\,z^\pi_- < 0$. -/
theorem prop_equilibrium_selection_atTop_zPiPlus {α β ccp h μ s Ω : ℝ} {u : ℝ → ℝ × ℝ × ℝ}
    (hccp : ccp ∈ Set.Ioo (-1 : ℝ) 1) (hγ : (gammaPi α β ccp h μ s Ω).im ≠ 0)
    (hzm_re : (zPiMinus α β ccp h μ s Ω).re < 0) (hu : IsCoherent2Sol α β ccp h μ s Ω u)
    (hmem : ∀ ξ, (u ξ).1 ∈ Set.Ioo 0 Real.pi)
    (hθ : Tendsto (fun ξ ↦ (u ξ).1) atTop (𝓝 Real.pi)) :
    Tendsto (fun ξ ↦ ((u ξ).2.1 : ℂ) + Complex.I * ((u ξ).2.2 : ℂ)) atTop
        (𝓝 (zPiPlus α β ccp h μ s Ω)) ∧
      Tendsto u atTop (𝓝 (ZPiPlus α β ccp h μ s Ω)) :=
  (tendsto_chartPi_dichotomy_atTop hccp hγ hu hθ).resolve_left fun hm ↦
    not_tendsto_z_atTop_of_re_neg hu hmem hθ hzm_re hm.1

/-- Automatic flatness of domain walls away from the center bifurcations: whenever
$c_p \in (-1, 1)$, $\mathrm{Im}\,\gamma^0 \neq 0$, and $\mathrm{Im}\,\gamma^\pi \neq 0$, every
domain wall converges to chart equilibria at both $\pm \infty$ and therefore satisfies
`IsFlatDomainWall`. -/
theorem IsDomainWall.isFlatDomainWall_of_im_ne_zero {α β ccp h μ s Ω : ℝ} {u : ℝ → ℝ × ℝ × ℝ}
    (hu : IsDomainWall α β ccp h μ s Ω u) (hccp : ccp ∈ Set.Ioo (-1 : ℝ) 1)
    (hγ0 : (gamma0 α β ccp h μ s Ω).im ≠ 0) (hγpi : (gammaPi α β ccp h μ s Ω).im ≠ 0) :
    IsFlatDomainWall α β ccp h μ s Ω u := by
  have hlim_abs : ∀ {z₀ : ℂ} {l : Filter ℝ},
      Tendsto (fun ξ ↦ ((u ξ).2.1 : ℂ) + Complex.I * ((u ξ).2.2 : ℂ)) l (𝓝 z₀) →
      HasAbsLimitInExtReal (fun ξ ↦ (u ξ).2.2) l := fun {z₀ l} hz ↦ by
    rw [hasAbsLimitInExtReal_iff]; left; refine ⟨|z₀.im|, ?_⟩
    have hq : Tendsto (fun ξ ↦ (u ξ).2.2) l (𝓝 z₀.im) := by
      convert (Complex.continuous_im.tendsto z₀).comp hz using 1; funext ξ; simp
    exact (continuous_abs.tendsto z₀.im).comp hq
  rw [isFlatDomainWall_iff]; refine ⟨hu, ?_⟩
  rcases (isDomainWall_iff _ _ _ _ _ _ _ _).mp hu with hr | hl
  · obtain ⟨hsol, _, hbot, htop⟩ := (isRightDomainWall_iff _ _ _ _ _ _ _ _).mp hr
    refine ⟨?_, ?_⟩
    · rcases tendsto_chartZero_dichotomy_atBot hccp hγ0 hsol hbot with h | h <;> exact hlim_abs h.1
    · rcases tendsto_chartPi_dichotomy_atTop hccp hγpi hsol htop with h | h <;> exact hlim_abs h.1
  · obtain ⟨hsol, _, hbot, htop⟩ := (isLeftDomainWall_iff _ _ _ _ _ _ _ _).mp hl
    refine ⟨?_, ?_⟩
    · rcases tendsto_chartPi_dichotomy_atBot hccp hγpi hsol hbot with h | h <;> exact hlim_abs h.1
    · rcases tendsto_chartZero_dichotomy_atTop hccp hγ0 hsol htop with h | h <;> exact hlim_abs h.1

/-- Counterexample witnesses to the unamended `z^0_-`/`z^0_+` bracket swap and weak boundary
inequality `≤` in Proposition 2 (`main.tex:485`):
1. At `(α, β, c_p, h, μ, s, Ω) = (1, 0, 0, 1, -1, 1/2, 1/2)`, we have `Ω > β^+/α - s^2/2` and
   `homDWProfile (-1) 1` is a right domain wall converging to `z^0_- = 1 ≠ z^0_+ = -3/2 - i/2`.
2. At `(α, β, c_p, h, μ, s, Ω) = (1, 0, 0, -1, -1, -1/2, -1/2)`, we have `Ω < β^+/α - s^2/2` and
   `homDWProfile (-1) 1` is a right domain wall converging to `z^0_+ = 1 ≠ z^0_- = -1/2 + i/2`.
3. At the equality boundary `(1, 0, 0, -1, -1, 0, 0)`, `Ω = β^+/α - s^2/2` and
   `Ω = h - μ + s^2/4 * (α^2 - 1)`, yet `γ^0 = 0` and `z^0_+ = z^0_- = 0`. -/
theorem prop_equilibriumconnection_paper_counterexample :
    (betaPlus 0 0 / 1 - (1 / 2 : ℝ) ^ 2 / 2 < (1 / 2 : ℝ) ∧
      IsRightDomainWall 1 0 0 1 (-1) (1 / 2) (1 / 2) (homDWProfile (-1) 1) ∧
      Tendsto (fun ξ ↦ ((homDWProfile (-1) 1 ξ).2.1 : ℂ) +
        Complex.I * ((homDWProfile (-1) 1 ξ).2.2 : ℂ)) atBot
        (𝓝 (z0Minus 1 0 0 1 (-1) (1 / 2) (1 / 2))) ∧
      ¬Tendsto (fun ξ ↦ ((homDWProfile (-1) 1 ξ).2.1 : ℂ) +
        Complex.I * ((homDWProfile (-1) 1 ξ).2.2 : ℂ)) atBot
        (𝓝 (z0Plus 1 0 0 1 (-1) (1 / 2) (1 / 2)))) ∧
    (((-1 / 2 : ℝ) < betaPlus 0 0 / 1 - (-1 / 2 : ℝ) ^ 2 / 2) ∧
      IsRightDomainWall 1 0 0 (-1) (-1) (-1 / 2) (-1 / 2) (homDWProfile (-1) 1) ∧
      Tendsto (fun ξ ↦ ((homDWProfile (-1) 1 ξ).2.1 : ℂ) +
        Complex.I * ((homDWProfile (-1) 1 ξ).2.2 : ℂ)) atBot
        (𝓝 (z0Plus 1 0 0 (-1) (-1) (-1 / 2) (-1 / 2))) ∧
      ¬Tendsto (fun ξ ↦ ((homDWProfile (-1) 1 ξ).2.1 : ℂ) +
        Complex.I * ((homDWProfile (-1) 1 ξ).2.2 : ℂ)) atBot
        (𝓝 (z0Minus 1 0 0 (-1) (-1) (-1 / 2) (-1 / 2)))) ∧
    ((0 : ℝ) = betaPlus 0 0 / 1 - (0 : ℝ) ^ 2 / 2 ∧
      (0 : ℝ) = (-1 : ℝ) - (-1 : ℝ) + (0 : ℝ) ^ 2 / 4 * ((1 : ℝ) ^ 2 - 1) ∧
      gamma0 1 0 0 (-1) (-1) 0 0 = 0 ∧
      z0Plus 1 0 0 (-1) (-1) 0 0 = z0Minus 1 0 0 (-1) (-1) 0 0) := by
  have hz_eq : (fun ξ ↦ ((homDWProfile (-1) 1 ξ).2.1 : ℂ) +
      Complex.I * ((homDWProfile (-1) 1 ξ).2.2 : ℂ)) = fun _ ↦ (1 : ℂ) := by
    funext ξ; simp [homDWProfile_apply]
  have hr1 : IsRightDomainWall 1 0 0 1 (-1) (1 / 2) (1 / 2) (homDWProfile (-1) 1) := by
    have h0 := (homDWProfile_one_isRightDomainWall (α := 1) (β := 0) (h := 1) (μ := -1)
      (by norm_num)).1
    have hs : s0Param 1 0 1 (-1) = 1 / 2 := by rw [s0Param_apply]; norm_num
    have hO : omega0Param 1 0 1 = 1 / 2 := by rw [omega0Param_apply]; norm_num
    rwa [hs, hO] at h0
  have hγ_pos : gamma0 1 0 0 1 (-1) (1 / 2) (1 / 2) =
      (((1 / 2 : ℝ) : ℂ) - Complex.I * ((5 / 2 : ℝ) : ℂ)) := by
    have hdisc : -4 * chartC 1 0 0 1 (-1) (1 / 2) 0 - chartB 1 (1 / 2) ^ 2 =
        (((1 / 2 : ℝ) : ℂ) - Complex.I * ((5 / 2 : ℝ) : ℂ)) ^ 2 := by
      rw [chartC_apply, chartB_apply, chartA_apply, Real.cos_zero]
      apply Complex.ext <;> simp [sq] <;> norm_num
    rw [gamma0_apply, hdisc, show (1 : ℂ) / 2 = 2⁻¹ by norm_num]
    exact Complex.sq_cpow_two_inv (by simp)
  have hz0m_1 : z0Minus 1 0 0 1 (-1) (1 / 2) (1 / 2) = 1 := by
    rw [z0Minus_apply, hγ_pos, chartB_apply]; apply Complex.ext <;> simp; norm_num
  have hz0p_ne : z0Plus 1 0 0 1 (-1) (1 / 2) (1 / 2) ≠ 1 := by
    rw [z0Plus_apply, hγ_pos, chartB_apply]; intro h0
    have hre := congrArg Complex.re h0; simp at hre; norm_num at hre
  have hr2 : IsRightDomainWall 1 0 0 (-1) (-1) (-1 / 2) (-1 / 2) (homDWProfile (-1) 1) := by
    have h0 := (homDWProfile_one_isRightDomainWall (α := 1) (β := 0) (h := -1) (μ := -1)
      (by norm_num)).1
    have hs : s0Param 1 0 (-1) (-1) = -1 / 2 := by rw [s0Param_apply]; norm_num
    have hO : omega0Param 1 0 (-1) = -1 / 2 := by rw [omega0Param_apply]; norm_num
    rwa [hs, hO] at h0
  have hγ_neg : gamma0 1 0 0 (-1) (-1) (-1 / 2) (-1 / 2) =
      (((1 / 2 : ℝ) : ℂ) + Complex.I * ((3 / 2 : ℝ) : ℂ)) := by
    have hdisc : -4 * chartC 1 0 0 (-1) (-1) (-1 / 2) 0 - chartB 1 (-1 / 2) ^ 2 =
        (((1 / 2 : ℝ) : ℂ) + Complex.I * ((3 / 2 : ℝ) : ℂ)) ^ 2 := by
      rw [chartC_apply, chartB_apply, chartA_apply, Real.cos_zero]
      apply Complex.ext <;> simp [sq] <;> norm_num
    rw [gamma0_apply, hdisc, show (1 : ℂ) / 2 = 2⁻¹ by norm_num]
    exact Complex.sq_cpow_two_inv (by simp)
  have hz0p_2 : z0Plus 1 0 0 (-1) (-1) (-1 / 2) (-1 / 2) = 1 := by
    rw [z0Plus_apply, hγ_neg, chartB_apply]; apply Complex.ext <;> simp <;> norm_num
  have hz0m_ne : z0Minus 1 0 0 (-1) (-1) (-1 / 2) (-1 / 2) ≠ 1 := by
    rw [z0Minus_apply, hγ_neg, chartB_apply]; intro h0
    have hre := congrArg Complex.re h0; simp at hre; norm_num at hre
  have hγ_bd : gamma0 1 0 0 (-1) (-1) 0 0 = 0 := by
    have hdisc : -4 * chartC 1 0 0 (-1) (-1) 0 0 - chartB 1 0 ^ 2 = 0 := by
      rw [chartC_apply, chartB_apply, chartA_apply, Real.cos_zero]; simp
    rw [gamma0_apply, hdisc, Complex.zero_cpow (by norm_num)]
  refine ⟨⟨by simp [betaPlus_apply]; norm_num, hr1, ?_, ?_⟩,
    ⟨by simp [betaPlus_apply]; norm_num, hr2, ?_, ?_⟩,
    ⟨by simp [betaPlus_apply], by norm_num, hγ_bd, ?_⟩⟩
  · rw [hz_eq, hz0m_1]; exact tendsto_const_nhds
  · rw [hz_eq]; exact fun ht ↦ hz0p_ne (tendsto_nhds_unique tendsto_const_nhds ht).symm
  · rw [hz_eq, hz0p_2]; exact tendsto_const_nhds
  · rw [hz_eq]; exact fun ht ↦ hz0m_ne (tendsto_nhds_unique tendsto_const_nhds ht).symm
  · simp [z0Plus_apply, z0Minus_apply]

end Papers.arxiv_1907_07470

end
