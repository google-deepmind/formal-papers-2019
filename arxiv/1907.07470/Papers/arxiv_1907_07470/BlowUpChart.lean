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
public import Papers.arxiv_1907_07470.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Blow-Up Chart Complex Riccati Fibers, Equilibria, and Zero-Speed Conditions

This module formalizes §§2.1.1(1)–(3) (`main.tex` lines 332–426) of `arXiv:1907.07470v2`,
proved under standard Lean axioms:
1. Complex Riccati fiber ODE, quadratic factorization, and explicit solutions (Lemma 1).
2. Constant equilibrium trajectories `Z0Plus`, `Z0Minus`, `ZPiPlus`, `ZPiMinus` (Remark 3).
3. Möbius linearization, heteroclinic orbits, isochronous centers, unbounded amplitude near the
   invariant line, non-convergence witness, and zero-speed conditions `(8)`–`(9)` (Lemma 2).

## Main declarations

* `Papers.arxiv_1907_07470.IsFiberRiccatiSol`, `fiberRiccati_iff_real_parts`,
  `fiberRiccatiTanProfile`, `fiberRiccati_explicit_tan_hasDerivAt`,
  `exists_delta0_fiberRiccatiTanProfile`, `fiberRiccati_explicit_theta_pi_div_two`: complex
  Riccati fiber ODE and explicit solutions (`lem:explicit`, `eq:explicitsol`).
* `Papers.arxiv_1907_07470.isCoherent2Sol_const_Z0Plus`, `isCoherent2Sol_const_Z0Minus`,
  `isCoherent2Sol_const_ZPiPlus`, `isCoherent2Sol_const_ZPiMinus`: constant equilibrium solutions
  on the blow-up charts (`rem:equilibria`).
* `Papers.arxiv_1907_07470.fiberRiccati_heteroclinic_im_pos`,
  `fiberRiccati_heteroclinic_im_neg`, `fiberRiccati_invariant_line_iff`,
  `fiberRiccatiCenterSol`, `fiberRiccatiCenterSol_isPeriodic`,
  `fiberRiccatiCenterSol_iSup_norm_tendsto_atTop`, `lem_chartconnections_period_counterexample`,
  `gamma0_zero_speed_im_ne_zero_iff`, `gammaPi_zero_speed_im_ne_zero_iff`: fiber
  heteroclinic/center dichotomy (`lem:chartconnections`), constant-period counterexample, and
  zero-speed asymptotic conditions.

## Source correspondence

* `main.tex`, Section 2.1.1 (`sec:blow-up`, `lem:explicit`,
  `rem:equilibria`, `lem:chartconnections`, `eq:frequenzyzerospeedleft`,
  `eq:frequenzyzerospeedright`, lines 332–426) of `arXiv:1907.07470v2`.

## Source notes

* `main.tex:384-386` (`lem:chartconnections`, `arXiv:1907.07470v2`) states that in the center case
  ($\mathrm{Im}\,\gamma^\theta = 0$, $\mathrm{Re}\,\gamma^\theta \neq 0$) the period of periodic
  orbits close to the invariant line $\{q = s / (2 A(\theta))\}$ tends to infinity. In fact every
  non-equilibrium periodic orbit on the fixed-$\theta$ fiber is isochronous with constant minimal
  period $2 \pi / |\mathrm{Re}\,\gamma^\theta|$ (`fiberRiccatiCenterSol_isPeriodic`, witnessed
  concretely by `lem_chartconnections_period_counterexample`), while the orbit amplitude
  $\sup_\xi \|z(\xi)\|$ diverges to $+\infty$ (`fiberRiccatiCenterSol_iSup_norm_tendsto_atTop`).
-/

public section

namespace Papers.arxiv_1907_07470

open Filter Topology

/-! ### Internal Calculus, Complex-Power, and Periodicity Helpers -/

private lemma hasDerivAt_const_mul_complex (c : ℂ) {g : ℝ → ℂ} {g' : ℂ} {ξ : ℝ}
    (hg : HasDerivAt g g' ξ) : HasDerivAt (fun η ↦ c * g η) (c * g') ξ := by
  convert (hasDerivAt_const ξ c).mul hg using 1; ring

private lemma hasDerivAt_comp_complex {f : ℂ → ℂ} {g : ℝ → ℂ} {f' g' : ℂ} {ξ : ℝ}
    (hf : HasDerivAt f f' (g ξ)) (hg : HasDerivAt g g' ξ) :
    HasDerivAt (fun η ↦ f (g η)) (f' * g') ξ := by
  have h1 := hf.complexToReal_fderiv.comp_hasDerivAt ξ hg
  change HasDerivAt (fun η ↦ f (g η)) ((f' • (1 : ℂ →L[ℝ] ℂ)) g') ξ at h1
  simpa only [FunLike.coe_smul, Pi.smul_apply, one_apply_eq_self, smul_eq_mul] using h1

private lemma hasDerivAt_of_re_im {p q : ℝ → ℝ} {p' q' ξ : ℝ}
    (hp : HasDerivAt p p' ξ) (hq : HasDerivAt q q' ξ) :
    HasDerivAt (fun η ↦ (p η : ℂ) + Complex.I * (q η : ℂ))
      ((p' : ℂ) + Complex.I * (q' : ℂ)) ξ :=
  hp.ofReal_comp.add (hasDerivAt_const_mul_complex Complex.I hq.ofReal_comp)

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

private lemma cpow_half_im_ne_zero_iff {w : ℂ} :
    (w ^ ((1 : ℂ) / 2)).im ≠ 0 ↔ w.im ≠ 0 ∨ (w.im = 0 ∧ w.re < 0) := by
  rw [ne_eq, cpow_half_im_eq_zero_iff]; by_cases him : w.im = 0 <;> simp [him]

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

private lemma not_tendsto_of_periodic_ne {α : Type*} [TopologicalSpace α] [T2Space α]
    {f : ℝ → α} {T ξ₀ : ℝ} (hper : Function.Periodic f T) (hT : 0 < T)
    (hne : f (ξ₀ + T / 2) ≠ f ξ₀) :
    (¬∃ L, Tendsto f atTop (𝓝 L)) ∧ (¬∃ L, Tendsto f atBot (𝓝 L)) := by
  refine ⟨not_tendsto_atTop_of_periodic_ne hper hT hne, fun ⟨L, hL⟩ ↦ ?_⟩
  have hper' : Function.Periodic (fun x ↦ f (-x)) T := fun x ↦ by
    have h := (hper (-x - T)).symm; rwa [show -x - T + T = -x by ring, ← neg_add'] at h
  exact not_tendsto_atTop_of_periodic_ne hper' hT (a := -(ξ₀ + T / 2)) (b := -ξ₀)
    (by simpa using hne) ⟨L, hL.comp tendsto_neg_atTop_atBot⟩

/-! ### 1. Complex Riccati Fiber ODE and Explicit Solutions (Lemma 1) -/

/-- Solution predicate for the scalar complex Riccati fiber equation
$z'(\xi) = A(\theta) z(\xi)^2 + B(\alpha, s) z(\xi) + C^\theta$ at fixed parameter $\theta$. -/
def IsFiberRiccatiSol (α β ccp h μ s Ω θ : ℝ) (z : ℝ → ℂ) : Prop :=
  ∀ ξ, HasDerivAt z ((chartA θ : ℂ) * z ξ ^ 2 + chartB α s * z ξ + chartC α β ccp h μ Ω θ) ξ

theorem isFiberRiccatiSol_def :
    IsFiberRiccatiSol = fun (α β ccp h μ s Ω θ : ℝ) (z : ℝ → ℂ) ↦
      ∀ ξ, HasDerivAt z
        ((chartA θ : ℂ) * z ξ ^ 2 + chartB α s * z ξ + chartC α β ccp h μ Ω θ) ξ := by rfl

@[simp] theorem isFiberRiccatiSol_iff (α β ccp h μ s Ω θ : ℝ) (z : ℝ → ℂ) :
    IsFiberRiccatiSol α β ccp h μ s Ω θ z ↔
      ∀ ξ, HasDerivAt z
        ((chartA θ : ℂ) * z ξ ^ 2 + chartB α s * z ξ + chartC α β ccp h μ Ω θ) ξ := by rfl

/-- Squaring `chartGamma` recovers `chartDiscr = 4 A C^θ - B^2`. -/
theorem chartGamma_sq (α β ccp h μ s Ω θ : ℝ) :
    chartGamma α β ccp h μ s Ω θ ^ 2 = chartDiscr α β ccp h μ s Ω θ := by
  rw [chartGamma_apply]; exact cpow_half_sq _

/-- Difference $z^\theta_+ - z^\theta_- = \mathrm{i} \gamma^\theta / A(\theta)$ between the two
fiber equilibria. -/
theorem chartEquilPlus_sub_chartEquilMinus (α β ccp h μ s Ω θ : ℝ) :
    chartEquilPlus α β ccp h μ s Ω θ - chartEquilMinus α β ccp h μ s Ω θ =
      Complex.I * chartGamma α β ccp h μ s Ω θ / (chartA θ : ℂ) := by
  rw [chartEquilPlus_apply, chartEquilMinus_apply]; ring

/-- Quadratic factorization $A z^2 + B z + C^\theta = A (z - z^\theta_+)(z - z^\theta_-)$ when
$A(\theta) \neq 0$. -/
theorem fiberRiccati_poly_factor {α β ccp h μ s Ω θ : ℝ} (hA : chartA θ ≠ 0) (z : ℂ) :
    (chartA θ : ℂ) * z ^ 2 + chartB α s * z + chartC α β ccp h μ Ω θ =
      (chartA θ : ℂ) * (z - chartEquilPlus α β ccp h μ s Ω θ) *
        (z - chartEquilMinus α β ccp h μ s Ω θ) := by
  have hAc : (chartA θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA
  have hγ2 : chartGamma α β ccp h μ s Ω θ ^ 2 =
      4 * (chartA θ : ℂ) * chartC α β ccp h μ Ω θ - chartB α s ^ 2 := by
    rw [chartGamma_sq, chartDiscr_apply]
  rw [chartEquilPlus_apply, chartEquilMinus_apply]; field_simp [hAc]
  linear_combination -hγ2 + chartGamma α β ccp h μ s Ω θ ^ 2 * Complex.I_sq

/-- For $A(\theta) \neq 0$, the roots of the complex Riccati right-hand side are precisely
$z^\theta_+$ and $z^\theta_-$. -/
theorem fiberRiccati_equilibria_iff {α β ccp h μ s Ω θ : ℝ} (hA : chartA θ ≠ 0) (z : ℂ) :
    (chartA θ : ℂ) * z ^ 2 + chartB α s * z + chartC α β ccp h μ Ω θ = 0 ↔
      z = chartEquilPlus α β ccp h μ s Ω θ ∨ z = chartEquilMinus α β ccp h μ s Ω θ := by
  rw [fiberRiccati_poly_factor hA, mul_assoc, mul_eq_zero,
    or_iff_right (Complex.ofReal_ne_zero.mpr hA), mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Real and imaginary parts of the complex Riccati fiber right-hand side
$A(\theta) z^2 + B(\alpha, s) z + C^\theta$ for $z = p + \mathrm{i} q$. -/
theorem fiberRiccati_rhs_re_im (α β ccp h μ s Ω θ p q : ℝ) :
    let z : ℂ := (p : ℂ) + Complex.I * (q : ℂ)
    let rhs : ℂ := (chartA θ : ℂ) * z ^ 2 + chartB α s * z + chartC α β ccp h μ Ω θ
    rhs.re = h - Ω - α * s * p + s * q - (p ^ 2 - q ^ 2 + μ) * Real.cos θ ∧
      rhs.im = α * Ω - β / (1 + ccp * Real.cos θ) - s * p - α * s * q -
        2 * p * q * Real.cos θ := by
  have hden : 1 - chartA θ * ccp = 1 + ccp * Real.cos θ := by rw [chartA_apply]; ring
  dsimp only; rw [chartC_apply, hden, chartB_apply]
  simp only [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  rw [chartA_apply]; exact ⟨by ring, by ring⟩

/-- Lemma 1 (ODE equivalence): for fixed $\theta \in \mathbb{R}$, the real $(p, q)$ subsystem of
`coherent2Field` is equivalent to `IsFiberRiccatiSol` for $z(\xi) = p(\xi) + \mathrm{i} q(\xi)$. -/
theorem fiberRiccati_iff_real_parts (α β ccp h μ s Ω θ : ℝ) (p q : ℝ → ℝ) :
    (∀ ξ,
      HasDerivAt p
        (h - Ω - α * s * p ξ + s * q ξ - (p ξ ^ 2 - q ξ ^ 2 + μ) * Real.cos θ) ξ ∧
      HasDerivAt q
        (α * Ω - β / (1 + ccp * Real.cos θ) - s * p ξ - α * s * q ξ -
          2 * p ξ * q ξ * Real.cos θ) ξ) ↔
      IsFiberRiccatiSol α β ccp h μ s Ω θ (fun ξ ↦ (p ξ : ℂ) + Complex.I * (q ξ : ℂ)) := by
  rw [isFiberRiccatiSol_iff]; refine forall_congr' fun ξ ↦ ?_
  obtain ⟨hre, him⟩ := fiberRiccati_rhs_re_im α β ccp h μ s Ω θ (p ξ) (q ξ)
  refine ⟨fun ⟨hp, hq⟩ ↦ ?_, fun hz ↦ ?_⟩
  · convert hasDerivAt_of_re_im hp hq using 1
    rw [← hre, ← him]; exact Complex.ext (by simp) (by simp)
  · refine ⟨?_, ?_⟩
    · rw [← hre]; simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt ξ hz
    · rw [← him]; simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt ξ hz

/-- Equivalence between `IsCoherent2Sol` on $\{\theta = 0\}$ and `IsFiberRiccatiSol` at
$\theta = 0$. -/
theorem isCoherent2Sol_chartZero_iff_fiberRiccati (α β ccp h μ s Ω : ℝ) (p q : ℝ → ℝ) :
    IsCoherent2Sol α β ccp h μ s Ω (fun ξ ↦ (0, p ξ, q ξ)) ↔
      IsFiberRiccatiSol α β ccp h μ s Ω 0 (fun ξ ↦ (p ξ : ℂ) + Complex.I * (q ξ : ℂ)) := by
  rw [isCoherent2Sol_chartZero_iff, ← fiberRiccati_iff_real_parts]; simp [Real.cos_zero]

/-- Equivalence between `IsCoherent2Sol` on $\{\theta = \pi\}$ and `IsFiberRiccatiSol` at
$\theta = \pi$. -/
theorem isCoherent2Sol_chartPi_iff_fiberRiccati (α β ccp h μ s Ω : ℝ) (p q : ℝ → ℝ) :
    IsCoherent2Sol α β ccp h μ s Ω (fun ξ ↦ (Real.pi, p ξ, q ξ)) ↔
      IsFiberRiccatiSol α β ccp h μ s Ω Real.pi (fun ξ ↦ (p ξ : ℂ) + Complex.I * (q ξ : ℂ)) := by
  rw [isCoherent2Sol_chartPi_iff, ← fiberRiccati_iff_real_parts]
  refine forall_congr' fun ξ ↦ ?_
  simp only [Real.cos_pi, mul_neg_one, sub_neg_eq_add, ← sub_eq_add_neg]

/-- Explicit complex tangent profile
$z(\xi) = \frac{\gamma^\theta}{2 A(\theta)} \tan(\frac{\gamma^\theta}{2}\xi + \delta_0) -
\frac{B}{2 A(\theta)}$ of Lemma 1 (`\eqref{eq:explicitsol}`). -/
noncomputable def fiberRiccatiTanProfile (α β ccp h μ s Ω θ : ℝ) (δ₀ : ℂ) (ξ : ℝ) : ℂ :=
  chartGamma α β ccp h μ s Ω θ / (2 * (chartA θ : ℂ)) *
      Complex.tan (chartGamma α β ccp h μ s Ω θ / 2 * (ξ : ℂ) + δ₀) -
    chartB α s / (2 * (chartA θ : ℂ))

theorem fiberRiccatiTanProfile_def :
    fiberRiccatiTanProfile = fun (α β ccp h μ s Ω θ : ℝ) (δ₀ : ℂ) (ξ : ℝ) ↦
      chartGamma α β ccp h μ s Ω θ / (2 * (chartA θ : ℂ)) *
          Complex.tan (chartGamma α β ccp h μ s Ω θ / 2 * (ξ : ℂ) + δ₀) -
        chartB α s / (2 * (chartA θ : ℂ)) := by rfl

@[simp] theorem fiberRiccatiTanProfile_apply (α β ccp h μ s Ω θ : ℝ) (δ₀ : ℂ) (ξ : ℝ) :
    fiberRiccatiTanProfile α β ccp h μ s Ω θ δ₀ ξ =
      chartGamma α β ccp h μ s Ω θ / (2 * (chartA θ : ℂ)) *
          Complex.tan (chartGamma α β ccp h μ s Ω θ / 2 * (ξ : ℂ) + δ₀) -
        chartB α s / (2 * (chartA θ : ℂ)) := by rfl

/-- Lemma 1 (`\eqref{eq:explicitsol}`): away from poles of `Complex.tan`, `fiberRiccatiTanProfile`
satisfies the complex Riccati fiber derivative at `ξ`. -/
theorem fiberRiccati_explicit_tan_hasDerivAt {α β ccp h μ s Ω θ : ℝ} {δ₀ : ℂ} {ξ : ℝ}
    (hA : chartA θ ≠ 0)
    (hcos : Complex.cos (chartGamma α β ccp h μ s Ω θ / 2 * (ξ : ℂ) + δ₀) ≠ 0) :
    HasDerivAt (fiberRiccatiTanProfile α β ccp h μ s Ω θ δ₀)
      ((chartA θ : ℂ) * fiberRiccatiTanProfile α β ccp h μ s Ω θ δ₀ ξ ^ 2 +
        chartB α s * fiberRiccatiTanProfile α β ccp h μ s Ω θ δ₀ ξ +
        chartC α β ccp h μ Ω θ) ξ := by
  have hAc : (chartA θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA
  set γ := chartGamma α β ccp h μ s Ω θ; set w := γ / 2 * (ξ : ℂ) + δ₀
  have hw : HasDerivAt (fun η : ℝ ↦ γ / 2 * (η : ℂ) + δ₀) (γ / 2) ξ := by
    simpa only [id_eq, Complex.ofReal_one, mul_one] using
      ((hasDerivAt_const_mul_complex (γ / 2) (hasDerivAt_id ξ).ofReal_comp).add_const δ₀)
  have hprof := (hasDerivAt_const_mul_complex (γ / (2 * (chartA θ : ℂ)))
    (hasDerivAt_comp_complex (g := fun η : ℝ ↦ γ / 2 * (η : ℂ) + δ₀)
      (Complex.hasDerivAt_tan hcos) hw)).sub_const (chartB α s / (2 * (chartA θ : ℂ)))
  have hsec : 1 / Complex.cos w ^ 2 = 1 + Complex.tan w ^ 2 := by
    rw [Complex.tan_eq_sin_div_cos]; field_simp [hcos]
    linear_combination -(Complex.sin_sq_add_cos_sq w)
  have hγ2 : γ ^ 2 = 4 * (chartA θ : ℂ) * chartC α β ccp h μ Ω θ - chartB α s ^ 2 := by
    dsimp [γ]; rw [chartGamma_sq, chartDiscr_apply]
  simp_rw [fiberRiccatiTanProfile_def]; convert hprof using 1
  change (chartA θ : ℂ) * (γ / (2 * (chartA θ : ℂ)) * Complex.tan w -
      chartB α s / (2 * (chartA θ : ℂ))) ^ 2 +
    chartB α s * (γ / (2 * (chartA θ : ℂ)) * Complex.tan w -
      chartB α s / (2 * (chartA θ : ℂ))) +
    chartC α β ccp h μ Ω θ =
    γ / (2 * (chartA θ : ℂ)) * (1 / Complex.cos w ^ 2 * (γ / 2))
  rw [hsec]; field_simp [hAc]; linear_combination -hγ2

/-- Lemma 1 (initial-value matching): for $A(\theta) \neq 0$ and $\gamma^\theta \neq 0$, a phase
$\delta_0 \in \mathbb{C}$ matching $z(\xi_0) = z_0$ exists iff $z_0 \notin \{z^\theta_+,
z^\theta_-\}$. -/
theorem exists_delta0_fiberRiccatiTanProfile {α β ccp h μ s Ω θ : ℝ}
    (hA : chartA θ ≠ 0) (hγ : chartGamma α β ccp h μ s Ω θ ≠ 0) (ξ₀ : ℝ) (z₀ : ℂ) :
    (∃ δ₀ : ℂ,
      Complex.cos (chartGamma α β ccp h μ s Ω θ / 2 * (ξ₀ : ℂ) + δ₀) ≠ 0 ∧
        fiberRiccatiTanProfile α β ccp h μ s Ω θ δ₀ ξ₀ = z₀) ↔
      z₀ ≠ chartEquilPlus α β ccp h μ s Ω θ ∧ z₀ ≠ chartEquilMinus α β ccp h μ s Ω θ := by
  have hAc : (chartA θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA
  set γ := chartGamma α β ccp h μ s Ω θ
  set u : ℂ := (2 * (chartA θ : ℂ) * z₀ + chartB α s) / γ
  constructor
  · rintro ⟨δ₀, hcos, hz₀⟩; rw [fiberRiccatiTanProfile_apply] at hz₀
    set w₀ := γ / 2 * (ξ₀ : ℂ) + δ₀
    have htan_eq : Complex.tan w₀ = u := by
      set t := Complex.tan w₀
      have hz₀' : γ / (2 * (chartA θ : ℂ)) * t - chartB α s / (2 * (chartA θ : ℂ)) = z₀ := hz₀
      have hm := congrArg (· * (2 * (chartA θ : ℂ))) hz₀'
      field_simp [hAc] at hm
      dsimp [u]; rw [eq_div_iff hγ]; change t * γ = _; linear_combination hm
    have hno_i : ∀ σ : ℂ, σ ^ 2 = -1 → Complex.tan w₀ ≠ σ := fun σ hσ ht ↦ by
      rw [Complex.tan_eq_sin_div_cos, div_eq_iff hcos] at ht
      have h1 := Complex.sin_sq_add_cos_sq w₀; rw [ht, mul_pow, hσ] at h1
      exact zero_ne_one (by linear_combination h1)
    refine ⟨fun hp ↦ hno_i Complex.I Complex.I_sq ?_,
      fun hm ↦ hno_i (-Complex.I) (by simp [Complex.I_sq]) ?_⟩
    · rw [htan_eq]; dsimp [u]; rw [hp, chartEquilPlus_apply]; field_simp [hAc, hγ]; ring
    · rw [htan_eq]; dsimp [u]; rw [hm, chartEquilMinus_apply]; field_simp [hAc, hγ]; ring
  · rintro ⟨hzp, hzm⟩
    have hu_pm : ∀ σ : ℂ, σ ^ 2 = 1 →
        (σ = 1 → 1 + Complex.I * u ≠ 0) ∧ (σ = -1 → 1 - Complex.I * u ≠ 0) := fun σ _ ↦
      ⟨fun rfl h0 ↦ hzp (by
        have h1 : (1 + Complex.I * u) * γ = 0 := by rw [h0, zero_mul]
        dsimp [u] at h1; field_simp [hγ] at h1; rw [chartEquilPlus_apply]; field_simp [hAc]
        linear_combination -Complex.I * h1 + (2 * (chartA θ : ℂ) * z₀ + chartB α s) * Complex.I_sq),
       fun rfl h0 ↦ hzm (by
        have h1 : (1 - Complex.I * u) * γ = 0 := by rw [h0, zero_mul]
        dsimp [u] at h1; field_simp [hγ] at h1; rw [chartEquilMinus_apply]; field_simp [hAc]
        linear_combination Complex.I * h1 + (2 * (chartA θ : ℂ) * z₀ + chartB α s) * Complex.I_sq)⟩
    have hu_pos : 1 + Complex.I * u ≠ 0 := (hu_pm 1 (one_pow 2)).1 rfl
    have hu_neg : 1 - Complex.I * u ≠ 0 := (hu_pm (-1) (neg_one_sq)).2 rfl
    set ζ := (1 + Complex.I * u) / (1 - Complex.I * u)
    set w := Complex.log ζ / (2 * Complex.I); set E := Complex.exp (w * Complex.I)
    have hE0 : E ≠ 0 := Complex.exp_ne_zero _
    have hE2 : E ^ 2 = ζ := by
      rw [show E ^ 2 = Complex.exp (2 * (w * Complex.I)) by rw [sq, ← Complex.exp_add]; ring_nf,
        show 2 * (w * Complex.I) = Complex.log ζ by dsimp [w]; field_simp [Complex.I_ne_zero],
        Complex.exp_log (div_ne_zero hu_pos hu_neg)]
    have hE2_add : E ^ 2 + 1 ≠ 0 := by
      rw [hE2]; dsimp [ζ]; rw [div_add_one hu_neg]
      exact div_ne_zero (by ring_nf; exact two_ne_zero) hu_neg
    have hEinv : Complex.exp (-w * Complex.I) = E⁻¹ := by rw [neg_mul]; exact Complex.exp_neg _
    have hw_eq : γ / 2 * (ξ₀ : ℂ) + (w - γ / 2 * (ξ₀ : ℂ)) = w := by ring
    refine ⟨w - γ / 2 * (ξ₀ : ℂ), ?_, ?_⟩
    · rw [hw_eq, Complex.cos, hEinv]; intro h0
      have hm := congrArg (· * (2 * E)) h0
      change (E + E⁻¹) / 2 * (2 * E) = 0 * (2 * E) at hm
      exact hE2_add (by field_simp [hE0] at hm; linear_combination hm)
    · rw [fiberRiccatiTanProfile_apply, hw_eq]
      have htan_u : Complex.tan w = u := by
        rw [Complex.tan_eq_sin_div_cos, Complex.sin, Complex.cos, hEinv]
        change (E⁻¹ - E) * Complex.I / 2 / ((E + E⁻¹) / 2) = u
        rw [show (E⁻¹ - E) * Complex.I / 2 / ((E + E⁻¹) / 2) =
            -(E ^ 2 - 1) * Complex.I / (E ^ 2 + 1) by field_simp [hE0, hE2_add]; ring, hE2]
        have hζ1 : ζ + 1 ≠ 0 := hE2 ▸ hE2_add
        dsimp [ζ] at hζ1 ⊢; field_simp [hu_neg, hζ1]; linear_combination -2 * u * Complex.I_sq
      rw [htan_u]; dsimp [u]; field_simp [hAc, hγ]; ring

/-- Lemma 1 at $\theta = \pi / 2$ ($A(\pi / 2) = 0$): for $s \neq 0$, the affine-exponential
profile solves `IsFiberRiccatiSol` globally and matches $z(\xi_0) = z_0$. -/
theorem fiberRiccati_explicit_theta_pi_div_two {α β ccp h μ s Ω : ℝ} (hs : s ≠ 0)
    (ξ₀ : ℝ) (z₀ : ℂ) :
    let B := chartB α s
    let C := chartC α β ccp h μ Ω (Real.pi / 2)
    let z := fun ξ : ℝ ↦ (z₀ + C / B) * Complex.exp (B * ((ξ - ξ₀ : ℝ) : ℂ)) - C / B
    IsFiberRiccatiSol α β ccp h μ s Ω (Real.pi / 2) z ∧ z ξ₀ = z₀ := by
  intro B C z
  have hB0 : B ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0; simp [B, chartB_apply, hs] at him
  refine ⟨?_, by dsimp [z]; simp⟩
  rw [isFiberRiccatiSol_iff]; intro ξ
  have hA0 : chartA (Real.pi / 2) = 0 := by simp [chartA_apply, Real.cos_pi_div_two]
  have harg : HasDerivAt (fun η : ℝ ↦ B * ((η - ξ₀ : ℝ) : ℂ)) B ξ := by
    simpa only [id_eq, Complex.ofReal_one, mul_one] using
      hasDerivAt_const_mul_complex B ((hasDerivAt_id ξ).sub_const ξ₀).ofReal_comp
  convert (hasDerivAt_const_mul_complex (z₀ + C / B)
    (hasDerivAt_comp_complex (Complex.hasDerivAt_exp _) harg)).sub_const (C / B) using 1
  dsimp [z]; rw [hA0]; simp only [Complex.ofReal_zero, zero_mul, zero_add]
  field_simp [hB0]; ring

/-! ### 2. Blow-Up Chart Equilibria (Remark 3) -/

private lemma isCoherent2Sol_const_of_equil {α β ccp h μ s Ω θ : ℝ} {z : ℂ}
    (hsin : Real.sin θ = 0) (hA : chartA θ ≠ 0)
    (heq : z = chartEquilPlus α β ccp h μ s Ω θ ∨ z = chartEquilMinus α β ccp h μ s Ω θ) :
    IsCoherent2Sol α β ccp h μ s Ω (fun _ ↦ (θ, z.re, z.im)) := by
  rw [isCoherent2Sol_iff_components]
  have hz_reim : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := Complex.ext (by simp) (by simp)
  have hroot := (fiberRiccati_equilibria_iff hA z).mpr heq
  have hpq : IsFiberRiccatiSol α β ccp h μ s Ω θ (fun _ ↦ (z.re : ℂ) + Complex.I * (z.im : ℂ)) := by
    rw [isFiberRiccatiSol_iff]; intro ξ; rw [hz_reim, hroot]
    simpa only [hz_reim, hroot] using (hasDerivAt_const ξ z)
  have hpq_r :=
    (fiberRiccati_iff_real_parts α β ccp h μ s Ω θ (fun _ ↦ z.re) (fun _ ↦ z.im)).mpr hpq
  intro ξ; exact ⟨by rw [hsin, zero_mul]; exact hasDerivAt_const ξ θ, (hpq_r ξ).1, (hpq_r ξ).2⟩

/-- Constant trajectories at `Z0Plus` solve `IsCoherent2Sol` (Remark 3). -/
theorem isCoherent2Sol_const_Z0Plus (α β ccp h μ s Ω : ℝ) :
    IsCoherent2Sol α β ccp h μ s Ω (fun _ ↦ Z0Plus α β ccp h μ s Ω) := by
  simp_rw [Z0Plus_apply]
  exact isCoherent2Sol_const_of_equil Real.sin_zero (by simp [chartA_apply])
    (Or.inl (chartEquilPlus_zero _ _ _ _ _ _ _).symm)

/-- Constant trajectories at `Z0Minus` solve `IsCoherent2Sol` (Remark 3). -/
theorem isCoherent2Sol_const_Z0Minus (α β ccp h μ s Ω : ℝ) :
    IsCoherent2Sol α β ccp h μ s Ω (fun _ ↦ Z0Minus α β ccp h μ s Ω) := by
  simp_rw [Z0Minus_apply]
  exact isCoherent2Sol_const_of_equil Real.sin_zero (by simp [chartA_apply])
    (Or.inr (chartEquilMinus_zero _ _ _ _ _ _ _).symm)

/-- Constant trajectories at `ZPiPlus` solve `IsCoherent2Sol` (Remark 3). -/
theorem isCoherent2Sol_const_ZPiPlus (α β ccp h μ s Ω : ℝ) :
    IsCoherent2Sol α β ccp h μ s Ω (fun _ ↦ ZPiPlus α β ccp h μ s Ω) := by
  simp_rw [ZPiPlus_apply]
  exact isCoherent2Sol_const_of_equil Real.sin_pi (by simp [chartA_apply])
    (Or.inl (chartEquilPlus_pi _ _ _ _ _ _ _).symm)

/-- Constant trajectories at `ZPiMinus` solve `IsCoherent2Sol` (Remark 3). -/
theorem isCoherent2Sol_const_ZPiMinus (α β ccp h μ s Ω : ℝ) :
    IsCoherent2Sol α β ccp h μ s Ω (fun _ ↦ ZPiMinus α β ccp h μ s Ω) := by
  simp_rw [ZPiMinus_apply]
  exact isCoherent2Sol_const_of_equil Real.sin_pi (by simp [chartA_apply])
    (Or.inr (chartEquilMinus_pi _ _ _ _ _ _ _).symm)

theorem coherent2Field_Z0Plus (α β ccp h μ s Ω : ℝ) :
    coherent2Field α β ccp h μ s Ω (Z0Plus α β ccp h μ s Ω) = 0 :=
  ((isCoherent2Sol_iff _ _ _ _ _ _ _ _).mp
    (isCoherent2Sol_const_Z0Plus α β ccp h μ s Ω) 0).unique (hasDerivAt_const 0 _)

theorem coherent2Field_Z0Minus (α β ccp h μ s Ω : ℝ) :
    coherent2Field α β ccp h μ s Ω (Z0Minus α β ccp h μ s Ω) = 0 :=
  ((isCoherent2Sol_iff _ _ _ _ _ _ _ _).mp
    (isCoherent2Sol_const_Z0Minus α β ccp h μ s Ω) 0).unique (hasDerivAt_const 0 _)

theorem coherent2Field_ZPiPlus (α β ccp h μ s Ω : ℝ) :
    coherent2Field α β ccp h μ s Ω (ZPiPlus α β ccp h μ s Ω) = 0 :=
  ((isCoherent2Sol_iff _ _ _ _ _ _ _ _).mp
    (isCoherent2Sol_const_ZPiPlus α β ccp h μ s Ω) 0).unique (hasDerivAt_const 0 _)

theorem coherent2Field_ZPiMinus (α β ccp h μ s Ω : ℝ) :
    coherent2Field α β ccp h μ s Ω (ZPiMinus α β ccp h μ s Ω) = 0 :=
  ((isCoherent2Sol_iff _ _ _ _ _ _ _ _).mp
    (isCoherent2Sol_const_ZPiMinus α β ccp h μ s Ω) 0).unique (hasDerivAt_const 0 _)

/-! ### 3. Heteroclinic & Isochronous Center Orbits (Lemma 2) and Zero-Speed Conditions -/

private lemma eq_zero_of_linear_ode_right {f g : ℝ → ℂ} {ξ₀ ξ : ℝ} (hle : ξ₀ ≤ ξ)
    (hg : Continuous g) (hf : ∀ t, HasDerivAt f (g t * f t) t) (h0 : f ξ₀ = 0) : f ξ = 0 := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc ξ₀ ξ) hg.continuousOn
  set K := max M 0; set φ := fun t ↦ Real.exp (-2 * K * (t - ξ₀)) * Complex.normSq (f t)
  have hφ_deriv : ∀ t, HasDerivAt φ
      (Real.exp (-2 * K * (t - ξ₀)) * (2 * (g t).re - 2 * K) * Complex.normSq (f t)) t := by
    intro t
    have hexp : HasDerivAt (fun s ↦ Real.exp (-2 * K * (s - ξ₀)))
        (Real.exp (-2 * K * (t - ξ₀)) * (-2 * K)) t := by
      convert (((hasDerivAt_id t).sub_const ξ₀).const_mul (-2 * K)).exp using 1 <;>
        simp [id_eq, mul_one]
    have hnsq := hasDerivAt_normSq (hf t)
    have hre_id : (star (f t) * (g t * f t)).re = (g t).re * Complex.normSq (f t) := by
      simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.normSq_apply]; ring
    rw [hre_id] at hnsq; convert hexp.mul hnsq using 1; ring
  have hant : AntitoneOn φ (Set.Icc ξ₀ ξ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc ξ₀ ξ)
      (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hφ_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [(hφ_deriv t).deriv]
    have hre_le : (g t).re ≤ K := (le_abs_self _).trans
      ((Complex.abs_re_le_norm _).trans ((hM t ⟨ht.1.le, ht.2.le⟩).trans (le_max_left M 0)))
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)) (Complex.normSq_nonneg _)
  have hle0 := hant ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  simp only [φ, h0, map_zero, mul_zero] at hle0
  exact Complex.normSq_eq_zero.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hle0 (Real.exp_pos _)) (Complex.normSq_nonneg _))

private lemma eq_zero_of_linear_ode_complex {f g : ℝ → ℂ} {ξ₀ : ℝ} (hg : Continuous g)
    (hf : ∀ ξ, HasDerivAt f (g ξ * f ξ) ξ) (h0 : f ξ₀ = 0) : ∀ ξ, f ξ = 0 := fun ξ ↦ by
  rcases le_total ξ₀ ξ with hle | hle
  · exact eq_zero_of_linear_ode_right hle hg hf h0
  · have hneg : ∀ t, HasDerivAt (fun s ↦ f (-s)) (-g (-t) * f (-t)) t := fun t ↦ by
      have hc := (hf (-t)).scomp t (hasDerivAt_neg t)
      change HasDerivAt (fun s ↦ f (-s)) ((-1 : ℝ) • (g (-t) * f (-t))) t at hc
      convert hc using 1; rw [neg_one_smul]; ring
    simpa using eq_zero_of_linear_ode_right (ξ₀ := -ξ₀) (ξ := -ξ) (neg_le_neg hle)
      (by fun_prop) hneg (by simpa using h0)

/-- Every global solution of `IsFiberRiccatiSol` is continuous. -/
theorem fiberRiccati_continuous {α β ccp h μ s Ω θ : ℝ} {z : ℝ → ℂ}
    (hz : IsFiberRiccatiSol α β ccp h μ s Ω θ z) : Continuous z :=
  (show Differentiable ℝ z from fun ξ ↦
    ((isFiberRiccatiSol_iff _ _ _ _ _ _ _ _ _).mp hz ξ).differentiableAt).continuous

private lemma fiberRiccati_eq_const_of_root {α β ccp h μ s Ω θ : ℝ} {z : ℝ → ℂ} {r : ℂ} {ξ₀ : ℝ}
    (hz : IsFiberRiccatiSol α β ccp h μ s Ω θ z)
    (hroot : (chartA θ : ℂ) * r ^ 2 + chartB α s * r + chartC α β ccp h μ Ω θ = 0)
    (h0 : z ξ₀ = r) : ∀ ξ, z ξ = r := fun ξ ↦ by
  have hzc := fiberRiccati_continuous hz
  have hdf : ∀ η, HasDerivAt (fun t ↦ z t - r)
      (((chartA θ : ℂ) * (z η + r) + chartB α s) * (z η - r)) η := fun η ↦ by
    convert (((isFiberRiccatiSol_iff _ _ _ _ _ _ _ _ _).mp hz) η).sub_const r using 1
    linear_combination -hroot
  exact sub_eq_zero.mp (eq_zero_of_linear_ode_complex (by fun_prop) hdf (sub_eq_zero.mpr h0) ξ)

/-- Whenever $A(\theta) \neq 0$ and $\gamma^\theta \neq 0$, the two fiber equilibria $z^\theta_+$
and $z^\theta_-$ are distinct. -/
theorem chartEquil_ne_of_gamma_ne {α β ccp h μ s Ω θ : ℝ}
    (hA : chartA θ ≠ 0) (hγ : chartGamma α β ccp h μ s Ω θ ≠ 0) :
    chartEquilPlus α β ccp h μ s Ω θ ≠ chartEquilMinus α β ccp h μ s Ω θ := fun heq ↦ by
  have hAc : (chartA θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA
  have hd := chartEquilPlus_sub_chartEquilMinus α β ccp h μ s Ω θ
  rw [sub_eq_zero.mpr heq] at hd
  have hm := congrArg (· * (chartA θ : ℂ)) hd.symm
  rw [div_mul_cancel₀ _ hAc, zero_mul] at hm; exact mul_ne_zero Complex.I_ne_zero hγ hm

private lemma moebius_exp_sol {α β ccp h μ s Ω θ ξ₀ : ℝ} (hA : chartA θ ≠ 0) {w₀ : ℂ}
    (h1w : ∀ ξ, 1 - w₀ * Complex.exp (Complex.I * chartGamma α β ccp h μ s Ω θ *
      ((ξ - ξ₀ : ℝ) : ℂ)) ≠ 0) :
    IsFiberRiccatiSol α β ccp h μ s Ω θ fun ξ ↦
      let w := w₀ * Complex.exp (Complex.I * chartGamma α β ccp h μ s Ω θ * ((ξ - ξ₀ : ℝ) : ℂ))
      (chartEquilPlus α β ccp h μ s Ω θ - w * chartEquilMinus α β ccp h μ s Ω θ) / (1 - w) := by
  rw [isFiberRiccatiSol_iff]; intro ξ; set γ := chartGamma α β ccp h μ s Ω θ
  set zp := chartEquilPlus α β ccp h μ s Ω θ; set zm := chartEquilMinus α β ccp h μ s Ω θ
  set wf : ℝ → ℂ := fun η ↦ w₀ * Complex.exp (Complex.I * γ * ((η - ξ₀ : ℝ) : ℂ))
  have hAc : (chartA θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA
  have harg : HasDerivAt (fun η : ℝ ↦ Complex.I * γ * ((η - ξ₀ : ℝ) : ℂ)) (Complex.I * γ) ξ := by
    simpa only [id_eq, Complex.ofReal_one, mul_one] using
      hasDerivAt_const_mul_complex (Complex.I * γ) ((hasDerivAt_id ξ).sub_const ξ₀).ofReal_comp
  have hw_d : HasDerivAt wf (Complex.I * γ * wf ξ) ξ := by
    convert hasDerivAt_const_mul_complex w₀
      (hasDerivAt_comp_complex (Complex.hasDerivAt_exp _) harg) using 1
    dsimp [wf]; ring
  set w := wf ξ
  have h1wf : 1 - w ≠ 0 := h1w ξ
  convert ((hasDerivAt_const ξ zp).sub (hw_d.mul_const zm)).div
    ((hasDerivAt_const ξ (1 : ℂ)).sub hw_d) h1wf using 1
  rw [fiberRiccati_poly_factor hA]
  change (chartA θ : ℂ) * ((zp - w * zm) / (1 - w) - zp) * ((zp - w * zm) / (1 - w) - zm) =
    ((0 - Complex.I * γ * w * zm) * (1 - w) - (zp - w * zm) * (0 - Complex.I * γ * w)) /
      (1 - w) ^ 2
  have hp : (zp - w * zm) / (1 - w) - zp = w * (zp - zm) / (1 - w) := by
    field_simp [h1wf]; ring
  have hm : (zp - w * zm) / (1 - w) - zm = (zp - zm) / (1 - w) := by
    field_simp [h1wf]; ring
  have hdiff := chartEquilPlus_sub_chartEquilMinus α β ccp h μ s Ω θ
  have hdiff' : zp * (chartA θ : ℂ) - zm * (chartA θ : ℂ) = Complex.I * γ := by
    have h1 := congrArg (· * (chartA θ : ℂ)) hdiff
    rw [div_mul_cancel₀ _ hAc] at h1; linear_combination h1
  rw [hp, hm, hdiff]; field_simp [h1wf, hAc]
  linear_combination -(w * Complex.I * γ) * hdiff'

private lemma fiberRiccati_moebius_rep {α β ccp h μ s Ω θ : ℝ} {z : ℝ → ℂ}
    (hA : chartA θ ≠ 0) (hγ : chartGamma α β ccp h μ s Ω θ ≠ 0)
    (hz : IsFiberRiccatiSol α β ccp h μ s Ω θ z) (hnc : ∃ ξ₁ ξ₂, z ξ₁ ≠ z ξ₂) :
    let zp := chartEquilPlus α β ccp h μ s Ω θ
    let zm := chartEquilMinus α β ccp h μ s Ω θ
    let w₀ := (z 0 - zp) / (z 0 - zm)
    let w := fun ξ : ℝ ↦ w₀ * Complex.exp (Complex.I * chartGamma α β ccp h μ s Ω θ * (ξ : ℂ))
    w₀ ≠ 0 ∧ (∀ ξ, z ξ = (zp - w ξ * zm) / (1 - w ξ)) ∧
      (∀ ξ, z ξ = (zp * (w ξ)⁻¹ - zm) / ((w ξ)⁻¹ - 1)) := by
  intro zp zm w₀ w; obtain ⟨ξ₁, ξ₂, h12⟩ := hnc
  have hAc : (chartA θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA
  have hdiff_eq := chartEquilPlus_sub_chartEquilMinus α β ccp h μ s Ω θ
  have hpm_ne := chartEquil_ne_of_gamma_ne hA hγ
  have hnep : ∀ ξ, z ξ ≠ zp := fun ξ h0 ↦ h12 (by
    have hall := fiberRiccati_eq_const_of_root hz
      ((fiberRiccati_equilibria_iff hA zp).mpr (Or.inl rfl)) h0; rw [hall ξ₁, hall ξ₂])
  have hnem : ∀ ξ, z ξ ≠ zm := fun ξ h0 ↦ h12 (by
    have hall := fiberRiccati_eq_const_of_root hz
      ((fiberRiccati_equilibria_iff hA zm).mpr (Or.inr rfl)) h0; rw [hall ξ₁, hall ξ₂])
  have hw₀ : w₀ ≠ 0 := div_ne_zero (sub_ne_zero.mpr (hnep 0)) (sub_ne_zero.mpr (hnem 0))
  set wf : ℝ → ℂ := fun η ↦ (z η - zp) / (z η - zm)
  have hwf_deriv : ∀ η, HasDerivAt wf (Complex.I * chartGamma α β ccp h μ s Ω θ * wf η) η := by
    intro η; have hzm0 : z η - zm ≠ 0 := sub_ne_zero.mpr (hnem η)
    have hzp_d := (((isFiberRiccatiSol_iff _ _ _ _ _ _ _ _ _).mp hz) η).sub_const zp
    have hzm_d := (((isFiberRiccatiSol_iff _ _ _ _ _ _ _ _ _).mp hz) η).sub_const zm
    rw [fiberRiccati_poly_factor hA] at hzp_d hzm_d
    convert hzp_d.div hzm_d hzm0 using 1
    have hdi : Complex.I * chartGamma α β ccp h μ s Ω θ = (chartA θ : ℂ) * (zp - zm) := by
      rw [hdiff_eq]; field_simp [hAc]
    dsimp [wf]; rw [hdi]; field_simp [hzm0]; ring
  set qf : ℝ → ℂ := fun η ↦
    wf η * Complex.exp (-(Complex.I * chartGamma α β ccp h μ s Ω θ) * (η : ℂ))
  have hqf_deriv : ∀ η, HasDerivAt qf 0 η := fun η ↦ by
    have harg : HasDerivAt (fun t : ℝ ↦ -(Complex.I * chartGamma α β ccp h μ s Ω θ) * (t : ℂ))
        (-(Complex.I * chartGamma α β ccp h μ s Ω θ)) η := by
      simpa only [id_eq, Complex.ofReal_one, mul_one] using hasDerivAt_const_mul_complex
        (-(Complex.I * chartGamma α β ccp h μ s Ω θ)) (hasDerivAt_id η).ofReal_comp
    convert (hwf_deriv η).mul (hasDerivAt_comp_complex (Complex.hasDerivAt_exp _) harg) using 1
    ring
  have hw_eq : ∀ ξ, wf ξ = w ξ := fun ξ ↦ by
    have hc := is_const_of_deriv_eq_zero
      (fun η ↦ (hqf_deriv η).differentiableAt) (fun η ↦ (hqf_deriv η).deriv) ξ 0
    rw [show qf 0 = w₀ by simp [qf, wf, w₀]] at hc
    have hm := congrArg (· * Complex.exp (Complex.I * chartGamma α β ccp h μ s Ω θ * (ξ : ℂ))) hc
    dsimp [qf] at hm; rw [mul_assoc, ← Complex.exp_add] at hm
    rwa [show -(Complex.I * chartGamma α β ccp h μ s Ω θ) * (ξ : ℂ) +
        Complex.I * chartGamma α β ccp h μ s Ω θ * (ξ : ℂ) = 0 by ring,
      Complex.exp_zero, mul_one] at hm
  have hw_ne_one : ∀ ξ, w ξ ≠ 1 := fun ξ h1 ↦ by
    rw [← hw_eq ξ, div_eq_one_iff_eq (sub_ne_zero.mpr (hnem ξ))] at h1
    exact hpm_ne (by linear_combination -h1)
  have hz_w : ∀ ξ, z ξ = (zp - w ξ * zm) / (1 - w ξ) := fun ξ ↦ by
    have hdiv := hw_eq ξ; rw [div_eq_iff (sub_ne_zero.mpr (hnem ξ))] at hdiv
    rw [eq_div_iff (sub_ne_zero.mpr (hw_ne_one ξ).symm)]; linear_combination hdiv
  refine ⟨hw₀, hz_w, fun ξ ↦ ?_⟩
  have hw_ne : w ξ ≠ 0 := mul_ne_zero hw₀ (Complex.exp_ne_zero _)
  have h1w : 1 - w ξ ≠ 0 := sub_ne_zero.mpr (hw_ne_one ξ).symm
  have hinv1 : (w ξ)⁻¹ - 1 ≠ 0 := fun h0 ↦ hw_ne_one ξ (inv_eq_one.mp (sub_eq_zero.mp h0))
  rw [hz_w ξ, div_eq_div_iff h1w hinv1]; field_simp [hw_ne]

private lemma fiberRiccati_heteroclinic_core {α β ccp h μ s Ω θ : ℝ} {z : ℝ → ℂ}
    (hA : chartA θ ≠ 0) (hγ_ne : (chartGamma α β ccp h μ s Ω θ).im ≠ 0)
    (hz : IsFiberRiccatiSol α β ccp h μ s Ω θ z) (hnc : ∃ ξ₁ ξ₂, z ξ₁ ≠ z ξ₂) :
    let w₀ := (z 0 - chartEquilPlus α β ccp h μ s Ω θ) /
      (z 0 - chartEquilMinus α β ccp h μ s Ω θ)
    let w : ℝ → ℂ := fun ξ ↦
      w₀ * Complex.exp (Complex.I * chartGamma α β ccp h μ s Ω θ * (ξ : ℂ))
    (0 < (chartGamma α β ccp h μ s Ω θ).im →
      Tendsto w atTop (𝓝 0) ∧ Tendsto (fun ξ ↦ (w ξ)⁻¹) atBot (𝓝 0)) ∧
      ((chartGamma α β ccp h μ s Ω θ).im < 0 →
        Tendsto w atBot (𝓝 0) ∧ Tendsto (fun ξ ↦ (w ξ)⁻¹) atTop (𝓝 0)) ∧
      (∀ ξ, z ξ = (chartEquilPlus α β ccp h μ s Ω θ -
          w ξ * chartEquilMinus α β ccp h μ s Ω θ) / (1 - w ξ)) ∧
      (∀ ξ, z ξ = (chartEquilPlus α β ccp h μ s Ω θ * (w ξ)⁻¹ -
          chartEquilMinus α β ccp h μ s Ω θ) / ((w ξ)⁻¹ - 1)) := by
  intro w₀ w
  obtain ⟨_, hz_w, hz_inv⟩ := fiberRiccati_moebius_rep hA (fun h0 ↦ hγ_ne (by simp [h0])) hz hnc
  have hre_Iγ : ∀ ξ : ℝ, (Complex.I * chartGamma α β ccp h μ s Ω θ * (ξ : ℂ)).re =
      -(chartGamma α β ccp h μ s Ω θ).im * ξ := fun ξ ↦ by simp [Complex.mul_re, Complex.mul_im]
  have hnorm_w : ∀ ξ, ‖w ξ‖ = ‖w₀‖ * Real.exp (-((chartGamma α β ccp h μ s Ω θ).im * ξ)) :=
    fun ξ ↦ by simp [w, Complex.norm_exp, hre_Iγ]
  have hnorm_inv : ∀ ξ, ‖(w ξ)⁻¹‖ = ‖w₀‖⁻¹ * Real.exp ((chartGamma α β ccp h μ s Ω θ).im * ξ) :=
    fun ξ ↦ by rw [norm_inv]; simp [w, Complex.norm_exp, ← Real.exp_neg, mul_comm]
  refine ⟨fun hp ↦ ⟨?_, ?_⟩, fun hn ↦ ⟨?_, ?_⟩, hz_w, hz_inv⟩ <;>
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
  · simpa [hnorm_w, neg_mul] using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hp tendsto_id)))
  · simpa [hnorm_inv] using tendsto_const_nhds.mul
      (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot hp tendsto_id))
  · simpa [hnorm_w, mul_comm] using tendsto_const_nhds.mul
      (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot (neg_pos.mpr hn) tendsto_id))
  · simpa [hnorm_inv, neg_mul] using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop (neg_pos.mpr hn) tendsto_id)))

/-- Lemma 2 (heteroclinic case $\mathrm{Im}\,\gamma^\theta > 0$): for $A(\theta) \neq 0$, every
non-constant global solution of `IsFiberRiccatiSol` connects $z^\theta_-$ as $\xi \to -\infty$ to
$z^\theta_+$ as $\xi \to +\infty$. -/
theorem fiberRiccati_heteroclinic_im_pos {α β ccp h μ s Ω θ : ℝ} {z : ℝ → ℂ}
    (hA : chartA θ ≠ 0) (hγ : 0 < (chartGamma α β ccp h μ s Ω θ).im)
    (hz : IsFiberRiccatiSol α β ccp h μ s Ω θ z) (hnc : ∃ ξ₁ ξ₂, z ξ₁ ≠ z ξ₂) :
    Tendsto z atBot (𝓝 (chartEquilMinus α β ccp h μ s Ω θ)) ∧
      Tendsto z atTop (𝓝 (chartEquilPlus α β ccp h μ s Ω θ)) := by
  obtain ⟨hp, _, hz_w, hz_inv⟩ := fiberRiccati_heteroclinic_core hA hγ.ne' hz hnc
  refine ⟨(funext hz_inv).symm ▸ ?_, (funext hz_w).symm ▸ ?_⟩
  · simpa [Pi.div_def] using ((tendsto_const_nhds.mul (hp hγ).2).sub tendsto_const_nhds).div
      ((hp hγ).2.sub tendsto_const_nhds) (by norm_num : (0 : ℂ) - 1 ≠ 0)
  · simpa [Pi.div_def] using (tendsto_const_nhds.sub ((hp hγ).1.mul tendsto_const_nhds)).div
      (tendsto_const_nhds.sub (hp hγ).1) (by norm_num : (1 : ℂ) - 0 ≠ 0)

/-- Lemma 2 (heteroclinic case $\mathrm{Im}\,\gamma^\theta < 0$): for $A(\theta) \neq 0$, every
non-constant global solution of `IsFiberRiccatiSol` connects $z^\theta_+$ as $\xi \to -\infty$ to
$z^\theta_-$ as $\xi \to +\infty$. -/
theorem fiberRiccati_heteroclinic_im_neg {α β ccp h μ s Ω θ : ℝ} {z : ℝ → ℂ}
    (hA : chartA θ ≠ 0) (hγ : (chartGamma α β ccp h μ s Ω θ).im < 0)
    (hz : IsFiberRiccatiSol α β ccp h μ s Ω θ z) (hnc : ∃ ξ₁ ξ₂, z ξ₁ ≠ z ξ₂) :
    Tendsto z atBot (𝓝 (chartEquilPlus α β ccp h μ s Ω θ)) ∧
      Tendsto z atTop (𝓝 (chartEquilMinus α β ccp h μ s Ω θ)) := by
  obtain ⟨_, hn, hz_w, hz_inv⟩ := fiberRiccati_heteroclinic_core hA hγ.ne hz hnc
  refine ⟨(funext hz_w).symm ▸ ?_, (funext hz_inv).symm ▸ ?_⟩
  · simpa [Pi.div_def] using (tendsto_const_nhds.sub ((hn hγ).1.mul tendsto_const_nhds)).div
      (tendsto_const_nhds.sub (hn hγ).1) (by norm_num : (1 : ℂ) - 0 ≠ 0)
  · simpa [Pi.div_def] using ((tendsto_const_nhds.mul (hn hγ).2).sub tendsto_const_nhds).div
      ((hn hγ).2.sub tendsto_const_nhds) (by norm_num : (0 : ℂ) - 1 ≠ 0)

/-- Flow-invariance of the horizontal line $\{\mathrm{Im}\,z = s / (2 A(\theta))\}$ when
$\mathrm{Im}\,(4 A C^\theta - B^2) = 0$ ($A(\theta) \neq 0$). -/
theorem fiberRiccati_invariant_line_of_discr_im {α β ccp h μ s Ω θ : ℝ} {z : ℝ → ℂ}
    (hA : chartA θ ≠ 0) (hdisc : (chartDiscr α β ccp h μ s Ω θ).im = 0)
    (hz : IsFiberRiccatiSol α β ccp h μ s Ω θ z) :
    (∃ ξ₀, (z ξ₀).im = s / (2 * chartA θ)) ↔ ∀ ξ, (z ξ).im = s / (2 * chartA θ) := by
  refine ⟨?_, fun hall ↦ ⟨0, hall 0⟩⟩; rintro ⟨ξ₀, h0⟩
  have hC_im : (chartC α β ccp h μ Ω θ).im = α * s ^ 2 / (2 * chartA θ) := by
    rw [chartDiscr_apply, chartB_apply] at hdisc
    have hL : (4 * (chartA θ : ℂ) * chartC α β ccp h μ Ω θ -
        (-(((α : ℂ) + Complex.I) * (s : ℂ))) ^ 2).im =
        4 * chartA θ * (chartC α β ccp h μ Ω θ).im - 2 * α * s ^ 2 := by
      simp only [sq, Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.neg_re,
        Complex.neg_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]; ring
    rw [eq_div_iff (mul_ne_zero two_ne_zero hA)]; linarith
  have hzc := fiberRiccati_continuous hz
  set y₀ : ℝ := s / (2 * chartA θ)
  set f : ℝ → ℂ := fun ξ ↦ (((z ξ).im - y₀ : ℝ) : ℂ)
  set g : ℝ → ℂ := fun ξ ↦ ((2 * chartA θ * (z ξ).re - α * s : ℝ) : ℂ)
  have hf_deriv : ∀ ξ, HasDerivAt f (g ξ * f ξ) ξ := fun ξ ↦ by
    have hrhs : ((chartA θ : ℂ) * z ξ ^ 2 + chartB α s * z ξ + chartC α β ccp h μ Ω θ).im =
        (2 * chartA θ * (z ξ).re - α * s) * ((z ξ).im - y₀) := by
      rw [chartB_apply]
      simp only [sq, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.neg_re,
        Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im]
      rw [hC_im]; dsimp [y₀]; field_simp [hA]; ring
    have him_d : HasDerivAt (fun η ↦ (z η).im)
        ((2 * chartA θ * (z ξ).re - α * s) * ((z ξ).im - y₀)) ξ := by
      rw [← hrhs]
      exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt ξ
        (((isFiberRiccatiSol_iff _ _ _ _ _ _ _ _ _).mp hz) ξ)
    convert (him_d.sub_const y₀).ofReal_comp using 1; dsimp [g, f]; push_cast; ring
  have hall := eq_zero_of_linear_ode_complex (by dsimp [g]; fun_prop) hf_deriv
    (by dsimp [f]; rw [h0, sub_self, Complex.ofReal_zero])
  intro ξ; have hξ := congrArg Complex.re (hall ξ)
  simp only [f, Complex.ofReal_re, Complex.zero_re] at hξ; linarith

/-- Flow-invariance of the horizontal line $\{\mathrm{Im}\,z = s / (2 A(\theta))\}$ when
$\mathrm{Im}\,\gamma^\theta = 0$ ($A(\theta) \neq 0$). -/
theorem fiberRiccati_invariant_line_iff {α β ccp h μ s Ω θ : ℝ} {z : ℝ → ℂ}
    (hA : chartA θ ≠ 0) (him : (chartGamma α β ccp h μ s Ω θ).im = 0)
    (hz : IsFiberRiccatiSol α β ccp h μ s Ω θ z) :
    (∃ ξ₀, (z ξ₀).im = s / (2 * chartA θ)) ↔ ∀ ξ, (z ξ).im = s / (2 * chartA θ) :=
  fiberRiccati_invariant_line_of_discr_im hA
    (cpow_half_im_eq_zero_iff.mp (chartGamma_apply α β ccp h μ s Ω θ ▸ him)).1 hz

/-- Strict invariance of the lower open half-plane $\{\mathrm{Im}\,z < s / (2 A(\theta))\}$ when
$\mathrm{Im}\,\gamma^\theta = 0$ and $A(\theta) \neq 0$. -/
theorem fiberRiccati_halfplane_lt {α β ccp h μ s Ω θ : ℝ} {z : ℝ → ℂ} {ξ₀ : ℝ}
    (hA : chartA θ ≠ 0) (him : (chartGamma α β ccp h μ s Ω θ).im = 0)
    (hz : IsFiberRiccatiSol α β ccp h μ s Ω θ z) (h0 : (z ξ₀).im < s / (2 * chartA θ)) :
    ∀ ξ, (z ξ).im < s / (2 * chartA θ) := fun ξ ↦ by
  by_contra hge
  obtain ⟨ξ₁, _, hξ₁⟩ := intermediate_value_uIcc
    (Complex.continuous_im.comp (fiberRiccati_continuous hz)).continuousOn
    (Set.Icc_subset_uIcc ⟨h0.le, not_lt.mp hge⟩)
  exact (((fiberRiccati_invariant_line_iff hA him hz).mp ⟨ξ₁, hξ₁⟩) ξ₀).not_lt h0

/-- Strict invariance of the upper open half-plane $\{\mathrm{Im}\,z > s / (2 A(\theta))\}$ when
$\mathrm{Im}\,\gamma^\theta = 0$ and $A(\theta) \neq 0$. -/
theorem fiberRiccati_halfplane_gt {α β ccp h μ s Ω θ : ℝ} {z : ℝ → ℂ} {ξ₀ : ℝ}
    (hA : chartA θ ≠ 0) (him : (chartGamma α β ccp h μ s Ω θ).im = 0)
    (hz : IsFiberRiccatiSol α β ccp h μ s Ω θ z) (h0 : s / (2 * chartA θ) < (z ξ₀).im) :
    ∀ ξ, s / (2 * chartA θ) < (z ξ).im := fun ξ ↦ by
  by_contra hle
  obtain ⟨ξ₁, _, hξ₁⟩ := intermediate_value_uIcc (a := ξ) (b := ξ₀)
    (Complex.continuous_im.comp (fiberRiccati_continuous hz)).continuousOn
    (Set.Icc_subset_uIcc ⟨not_lt.mp hle, h0.le⟩)
  exact (((fiberRiccati_invariant_line_iff hA him hz).mp ⟨ξ₁, hξ₁⟩) ξ₀).symm.not_lt h0

/-- Explicit Möbius-exponential periodic solution of the fiber Riccati equation with initial data
$z(\xi_0) = z_0$. -/
noncomputable def fiberRiccatiCenterSol (α β ccp h μ s Ω θ ξ₀ : ℝ) (z₀ : ℂ) (ξ : ℝ) : ℂ :=
  let zp := chartEquilPlus α β ccp h μ s Ω θ
  let zm := chartEquilMinus α β ccp h μ s Ω θ
  let w := (z₀ - zp) / (z₀ - zm) *
    Complex.exp (Complex.I * chartGamma α β ccp h μ s Ω θ * ((ξ - ξ₀ : ℝ) : ℂ))
  (zp - w * zm) / (1 - w)

theorem fiberRiccatiCenterSol_def :
    fiberRiccatiCenterSol = fun (α β ccp h μ s Ω θ ξ₀ : ℝ) (z₀ : ℂ) (ξ : ℝ) ↦
      let zp := chartEquilPlus α β ccp h μ s Ω θ
      let zm := chartEquilMinus α β ccp h μ s Ω θ
      let w := (z₀ - zp) / (z₀ - zm) *
        Complex.exp (Complex.I * chartGamma α β ccp h μ s Ω θ * ((ξ - ξ₀ : ℝ) : ℂ))
      (zp - w * zm) / (1 - w) := by rfl

@[simp] theorem fiberRiccatiCenterSol_apply (α β ccp h μ s Ω θ ξ₀ : ℝ) (z₀ : ℂ) (ξ : ℝ) :
    fiberRiccatiCenterSol α β ccp h μ s Ω θ ξ₀ z₀ ξ =
      (chartEquilPlus α β ccp h μ s Ω θ -
        ((z₀ - chartEquilPlus α β ccp h μ s Ω θ) / (z₀ - chartEquilMinus α β ccp h μ s Ω θ) *
          Complex.exp (Complex.I * chartGamma α β ccp h μ s Ω θ * ((ξ - ξ₀ : ℝ) : ℂ))) *
          chartEquilMinus α β ccp h μ s Ω θ) /
        (1 - (z₀ - chartEquilPlus α β ccp h μ s Ω θ) /
          (z₀ - chartEquilMinus α β ccp h μ s Ω θ) *
          Complex.exp (Complex.I * chartGamma α β ccp h μ s Ω θ * ((ξ - ξ₀ : ℝ) : ℂ))) := by rfl

private lemma center_equil_re_im {α β ccp h μ s Ω θ : ℝ}
    (hA : chartA θ ≠ 0) (him : (chartGamma α β ccp h μ s Ω θ).im = 0) :
    chartEquilPlus α β ccp h μ s Ω θ =
        ((α * s / (2 * chartA θ) : ℝ) : ℂ) +
          Complex.I * (((s + (chartGamma α β ccp h μ s Ω θ).re) / (2 * chartA θ) : ℝ) : ℂ) ∧
      chartEquilMinus α β ccp h μ s Ω θ =
        ((α * s / (2 * chartA θ) : ℝ) : ℂ) +
          Complex.I * (((s - (chartGamma α β ccp h μ s Ω θ).re) / (2 * chartA θ) : ℝ) : ℂ) := by
  have hγ : chartGamma α β ccp h μ s Ω θ = ((chartGamma α β ccp h μ s Ω θ).re : ℂ) :=
    Complex.ext rfl (by simpa using him)
  have hAc : (chartA θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA
  refine ⟨?_, ?_⟩
  · rw [chartEquilPlus_apply, hγ, chartB_apply]; push_cast
    apply Complex.ext
    · simp only [Complex.div_re, Complex.add_re, Complex.neg_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
        Complex.im_ofNat, Complex.div_im, Complex.add_im, Complex.neg_im,
        Complex.mul_im, Complex.normSq_apply]
      field_simp [hA]; ring
    · simp only [Complex.div_im, Complex.add_re, Complex.neg_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
        Complex.im_ofNat, Complex.div_re, Complex.add_im, Complex.neg_im,
        Complex.mul_im, Complex.normSq_apply]
      field_simp [hA]; ring
  · rw [chartEquilMinus_apply, hγ, chartB_apply]; push_cast
    apply Complex.ext
    · simp only [Complex.div_re, Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
        Complex.im_ofNat, Complex.div_im, Complex.add_im, Complex.sub_im, Complex.neg_im,
        Complex.mul_im, Complex.normSq_apply]
      field_simp [hA]; ring
    · simp only [Complex.div_im, Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
        Complex.im_ofNat, Complex.div_re, Complex.add_im, Complex.sub_im, Complex.neg_im,
        Complex.mul_im, Complex.normSq_apply]
      field_simp [hA]; ring

private lemma center_normSq_diff_identity {α β ccp h μ s Ω θ : ℝ}
    (hA : chartA θ ≠ 0) (him : (chartGamma α β ccp h μ s Ω θ).im = 0) (z₀ : ℂ) :
    Complex.normSq (z₀ - chartEquilMinus α β ccp h μ s Ω θ) -
        Complex.normSq (z₀ - chartEquilPlus α β ccp h μ s Ω θ) =
      2 * ((chartGamma α β ccp h μ s Ω θ).re / chartA θ) * (z₀.im - s / (2 * chartA θ)) := by
  obtain ⟨hzp, hzm⟩ := center_equil_re_im hA him; rw [hzp, hzm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, mul_zero, one_mul, zero_mul, sub_zero, zero_add]
  field_simp [hA]; ring

/-- Lemma 2 (isochronous center case $\mathrm{Im}\,\gamma^\theta = 0$, $\mathrm{Re}\,\gamma^\theta
\neq 0$): for $z_0 \notin \{z^\theta_+, z^\theta_-\}$ with
$\mathrm{Im}\,z_0 \neq s / (2 A(\theta))$, `fiberRiccatiCenterSol` is a global periodic solution
of `IsFiberRiccatiSol` with constant minimal period $T = 2 \pi / |\mathrm{Re}\,\gamma^\theta|$,
bounded range, and no limit at $\pm \infty$. -/
theorem fiberRiccatiCenterSol_isPeriodic {α β ccp h μ s Ω θ ξ₀ : ℝ} {z₀ : ℂ}
    (hA : chartA θ ≠ 0) (him : (chartGamma α β ccp h μ s Ω θ).im = 0)
    (hre : (chartGamma α β ccp h μ s Ω θ).re ≠ 0)
    (hzp : z₀ ≠ chartEquilPlus α β ccp h μ s Ω θ)
    (hzm : z₀ ≠ chartEquilMinus α β ccp h μ s Ω θ)
    (hline : z₀.im ≠ s / (2 * chartA θ)) :
    let z := fiberRiccatiCenterSol α β ccp h μ s Ω θ ξ₀ z₀
    let T := 2 * Real.pi / |(chartGamma α β ccp h μ s Ω θ).re|
    IsFiberRiccatiSol α β ccp h μ s Ω θ z ∧ z ξ₀ = z₀ ∧
      (∀ ξ, (z ξ).im ≠ s / (2 * chartA θ)) ∧ Function.Periodic z T ∧
      (∀ p > 0, Function.Periodic z p → T ≤ p) ∧
      BddAbove (Set.range fun ξ ↦ ‖z ξ‖) ∧
      (¬∃ L, Tendsto z atTop (𝓝 L)) ∧ (¬∃ L, Tendsto z atBot (𝓝 L)) := by
  intro z T; set zp := chartEquilPlus α β ccp h μ s Ω θ; set zm := chartEquilMinus α β ccp h μ s Ω θ
  set g := (chartGamma α β ccp h μ s Ω θ).re; set w₀ := (z₀ - zp) / (z₀ - zm)
  set w := fun ξ ↦
    w₀ * Complex.exp (Complex.I * chartGamma α β ccp h μ s Ω θ * ((ξ - ξ₀ : ℝ) : ℂ))
  have hγ_real : chartGamma α β ccp h μ s Ω θ = (g : ℂ) := Complex.ext rfl (by simpa using him)
  have hpm_ne := chartEquil_ne_of_gamma_ne hA (hγ_real ▸ Complex.ofReal_ne_zero.mpr hre)
  have hw₀_ne : w₀ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hzp) (sub_ne_zero.mpr hzm)
  have hw₀_norm_ne : ‖w₀‖ ≠ 1 := fun h1 ↦ by
    have hns : Complex.normSq w₀ = 1 := by rw [Complex.normSq_eq_norm_sq, h1, one_pow]
    rw [map_div₀, div_eq_one_iff_eq
      (fun h0 ↦ sub_ne_zero.mpr hzm (Complex.normSq_eq_zero.mp h0))] at hns
    have hid := center_normSq_diff_identity hA him z₀; rw [hns, sub_self] at hid
    exact mul_ne_zero (mul_ne_zero two_ne_zero (div_ne_zero hre hA)) (sub_ne_zero.mpr hline)
      hid.symm
  have h1w_ne : ∀ ξ, 1 - w ξ ≠ 0 := fun ξ h0 ↦ by
    have hre0 : (Complex.I * chartGamma α β ccp h μ s Ω θ * ((ξ - ξ₀ : ℝ) : ℂ)).re = 0 := by
      rw [hγ_real]; simp [Complex.mul_re, Complex.mul_im]
    have hn : ‖w ξ‖ = ‖w₀‖ := by
      simp only [w, norm_mul, Complex.norm_exp, hre0, Real.exp_zero, mul_one]
    rw [(sub_eq_zero.mp h0).symm, norm_one] at hn; exact hw₀_norm_ne hn.symm
  have hz_sol : IsFiberRiccatiSol α β ccp h μ s Ω θ z := moebius_exp_sol hA h1w_ne
  have hz_ξ₀ : z ξ₀ = z₀ := by
    have hw0 : w ξ₀ = w₀ := by simp [w, sub_self, Complex.exp_zero]
    change (zp - w ξ₀ * zm) / (1 - w ξ₀) = z₀; rw [hw0]
    have h1w0 : 1 - w₀ ≠ 0 := hw0 ▸ h1w_ne ξ₀
    dsimp [w₀] at h1w0 ⊢; rw [div_eq_iff h1w0]; field_simp [sub_ne_zero.mpr hzm]; ring
  have hz_noline : ∀ ξ, (z ξ).im ≠ s / (2 * chartA θ) := fun ξ h_on ↦ hline (by
    rw [← hz_ξ₀]; exact ((fiberRiccati_invariant_line_iff hA him hz_sol).mp ⟨ξ, h_on⟩) ξ₀)
  have hT_pos : 0 < T := div_pos Real.two_pi_pos (abs_pos.mpr hre)
  have hw_inj : ∀ a b, z a = z b → w a = w b := fun a b hab ↦ by
    change (zp - w a * zm) / (1 - w a) = (zp - w b * zm) / (1 - w b) at hab
    rw [div_eq_div_iff (h1w_ne a) (h1w_ne b)] at hab
    exact sub_eq_zero.mp ((mul_eq_zero.mp
      (by linear_combination hab : (zp - zm) * (w a - w b) = 0)).resolve_left
        (sub_ne_zero.mpr hpm_ne))
  have hper : Function.Periodic z T := fun ξ ↦ by
    have hexp1 : Complex.exp (Complex.I * chartGamma α β ccp h μ s Ω θ * (T : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff, hγ_real]
      rcases lt_or_gt_of_ne hre with hn | hp
      · refine ⟨-1, ?_⟩; dsimp [T]; rw [abs_of_neg hn]; push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hre]
      · refine ⟨1, ?_⟩; dsimp [T]; rw [abs_of_pos hp]; push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hre]
    have hw_per : w (ξ + T) = w ξ := by
      dsimp [w]
      rw [show Complex.I * chartGamma α β ccp h μ s Ω θ * (((ξ + T) - ξ₀ : ℝ) : ℂ) =
          Complex.I * chartGamma α β ccp h μ s Ω θ * ((ξ - ξ₀ : ℝ) : ℂ) +
            Complex.I * chartGamma α β ccp h μ s Ω θ * (T : ℂ) by push_cast; ring,
        Complex.exp_add, hexp1, mul_one]
    change (zp - w (ξ + T) * zm) / (1 - w (ξ + T)) = (zp - w ξ * zm) / (1 - w ξ); rw [hw_per]
  have hmin : ∀ p > 0, Function.Periodic z p → T ≤ p := fun p hp hp_per ↦ by
    have hw_eq_p := hw_inj _ _ (hp_per ξ₀)
    have hexp1 : Complex.exp (Complex.I * chartGamma α β ccp h μ s Ω θ * (p : ℂ)) = 1 := by
      have hw0 : w ξ₀ = w₀ := by simp [w, sub_self, Complex.exp_zero]
      have hwp : w (ξ₀ + p) = w₀ *
          Complex.exp (Complex.I * chartGamma α β ccp h μ s Ω θ * (p : ℂ)) := by
        dsimp [w]; congr 2; push_cast; ring
      rw [hwp, hw0] at hw_eq_p; exact mul_left_cancel₀ hw₀_ne (by simpa using hw_eq_p)
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp1
    have him_eq := congrArg Complex.im hn; rw [hγ_real] at him_eq
    have him_clean : g * p = (n : ℝ) * (2 * Real.pi) := by
      simpa [Complex.mul_im, Complex.mul_re] using him_eq
    have hn_ne : n ≠ 0 := fun hn0 ↦ by
      subst hn0; simp only [Int.cast_zero, zero_mul] at him_clean
      exact mul_ne_zero hre hp.ne' him_clean
    have habs_eq : |g| * p = |(n : ℝ)| * (2 * Real.pi) := by
      have h1 := congrArg abs him_clean
      rwa [abs_mul, abs_of_pos hp, abs_mul, abs_of_pos Real.two_pi_pos] at h1
    have hn_ge : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn_ne
    change 2 * Real.pi / |g| ≤ p; rw [div_le_iff₀' (abs_pos.mpr hre), habs_eq]
    nlinarith [Real.two_pi_pos]
  have hbdd : BddAbove (Set.range fun ξ ↦ ‖z ξ‖) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 0 T)
      (continuous_norm.comp (fiberRiccati_continuous hz_sol)).continuousOn
    refine ⟨M, ?_⟩; rintro _ ⟨ξ, rfl⟩; set k : ℤ := ⌊ξ / T⌋
    have hk_le : (k : ℝ) * T ≤ ξ := (le_div_iff₀ hT_pos).mp (Int.floor_le (ξ / T))
    have hk_lt : ξ - (k : ℝ) * T ≤ T := by
      have h1 := (Int.lt_floor_add_one (ξ / T)).le
      rw [div_le_iff₀ hT_pos, add_mul, one_mul] at h1; linarith
    have hsh : z (ξ - (k : ℝ) * T) = z ξ := by
      simpa [zsmul_eq_mul] using hper.sub_zsmul_eq (x := ξ) k
    change ‖z ξ‖ ≤ M; rw [← hsh]
    simpa [Real.norm_eq_abs, abs_norm] using hM (ξ - (k : ℝ) * T) ⟨by linarith, hk_lt⟩
  have hneq_half : z (ξ₀ + T / 2) ≠ z ξ₀ := fun heq ↦ by
    have hw_eq_h := hw_inj _ _ heq
    have hw0 : w ξ₀ = w₀ := by simp [w, sub_self, Complex.exp_zero]
    have hwh : w (ξ₀ + T / 2) = -w₀ := by
      have harg : Complex.I * chartGamma α β ccp h μ s Ω θ * (((ξ₀ + T / 2) - ξ₀ : ℝ) : ℂ) =
          if 0 < g then (Real.pi : ℂ) * Complex.I else -((Real.pi : ℂ) * Complex.I) := by
        split_ifs with hpos
        · rw [hγ_real]; dsimp [T]; rw [abs_of_pos hpos]; push_cast
          field_simp [Complex.ofReal_ne_zero.mpr hre]; ring
        · have hneg : g < 0 := lt_of_le_of_ne (not_lt.mp hpos) hre
          rw [hγ_real]; dsimp [T]; rw [abs_of_neg hneg]; push_cast
          field_simp [Complex.ofReal_ne_zero.mpr hre]; ring
      dsimp [w]; rw [harg]; split_ifs
      · rw [Complex.exp_pi_mul_I]; ring
      · rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    rw [hwh, hw0] at hw_eq_h; exact hw₀_ne (by linear_combination -hw_eq_h / 2)
  obtain ⟨hnot_top, hnot_bot⟩ := not_tendsto_of_periodic_ne hper hT_pos hneq_half
  exact ⟨hz_sol, hz_ξ₀, hz_noline, hper, hmin, hbdd, hnot_top, hnot_bot⟩

/-- Lemma 2 (diverging amplitude near the invariant line): while the minimal period of every
periodic orbit in the center case equals $2 \pi / |\mathrm{Re}\,\gamma^\theta|$, the orbit
amplitude $\sup_\xi \|z(\xi)\|$ diverges to $+\infty$ as $\mathrm{Im}\,z_0 \to s / (2 A(\theta))$
from either half-plane. -/
theorem fiberRiccatiCenterSol_iSup_norm_tendsto_atTop {α β ccp h μ s Ω θ ξ₀ : ℝ}
    (hA : chartA θ ≠ 0) (him : (chartGamma α β ccp h μ s Ω θ).im = 0)
    (hre : (chartGamma α β ccp h μ s Ω θ).re ≠ 0) :
    Tendsto (fun z₀ : ℂ ↦ ⨆ ξ : ℝ, ‖fiberRiccatiCenterSol α β ccp h μ s Ω θ ξ₀ z₀ ξ‖)
      (Filter.comap Complex.im (𝓝[≠] (s / (2 * chartA θ)))) atTop := by
  set y₀ := s / (2 * chartA θ); set g := (chartGamma α β ccp h μ s Ω θ).re
  set r := g / (2 * chartA θ); set zp := chartEquilPlus α β ccp h μ s Ω θ
  set zm := chartEquilMinus α β ccp h μ s Ω θ
  have hr_ne : r ≠ 0 := div_ne_zero hre (mul_ne_zero two_ne_zero hA)
  have hr_pos : 0 < |r| := abs_pos.mpr hr_ne
  obtain ⟨hzp_eq, hzm_eq⟩ := center_equil_re_im hA him
  have hzp_im : zp.im = y₀ + r := by
    have h1 := congrArg Complex.im hzp_eq
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add] at h1
    change zp.im = (s + g) / (2 * chartA θ) at h1; dsimp [y₀, r, g]; rw [h1]; ring
  have hzm_im : zm.im = y₀ - r := by
    have h1 := congrArg Complex.im hzm_eq
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add] at h1
    change zm.im = (s - g) / (2 * chartA θ) at h1; dsimp [y₀, r, g]; rw [h1]; ring
  have hpm_norm : ‖zp - zm‖ = 2 * |r| := by
    have hγ : chartGamma α β ccp h μ s Ω θ = (g : ℂ) := Complex.ext rfl (by simpa using him)
    dsimp [zp, zm]; rw [chartEquilPlus_sub_chartEquilMinus, hγ]
    simp only [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    dsimp [r]; rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    field_simp [abs_ne_zero.mpr hA]
  rw [Filter.tendsto_atTop]; intro B
  set M := max B 0 + ‖zm‖ + 1; have hM_pos : 0 < M := by positivity
  set δ := min (|r| / 2) (r ^ 2 / (8 * M))
  have hδ_pos : 0 < δ :=
    lt_min (half_pos hr_pos) (div_pos (sq_pos_of_ne_zero hr_ne) (by positivity))
  have hnhds : {y : ℝ | y ≠ y₀ ∧ |y - y₀| < δ} ∈ 𝓝[≠] y₀ := by
    rw [mem_nhdsWithin]
    refine ⟨Metric.ball y₀ δ, Metric.isOpen_ball, Metric.mem_ball_self hδ_pos, ?_⟩
    rintro y ⟨hy_ball, hy_ne⟩; exact ⟨hy_ne, by simpa [Real.dist_eq] using hy_ball⟩
  rw [Filter.eventually_comap]
  filter_upwards [hnhds] with y ⟨hy_ne, hy_lt⟩ z₀ hz₀_im
  subst hz₀_im; set dy := z₀.im - y₀; have hdy_ne : dy ≠ 0 := sub_ne_zero.mpr hy_ne
  have hdy_r2 : |dy| < |r| / 2 := hy_lt.trans_le (min_le_left _ _)
  have hdy_M : |dy| < r ^ 2 / (8 * M) := hy_lt.trans_le (min_le_right _ _)
  have hzp_ne : z₀ ≠ zp := fun heq ↦ by
    have : |dy| = |r| := by dsimp [dy]; rw [heq, hzp_im, add_sub_cancel_left]
    linarith
  have hzm_ne : z₀ ≠ zm := fun heq ↦ by
    have : |dy| = |r| := by dsimp [dy]; rw [heq, hzm_im, show y₀ - r - y₀ = -r by ring, abs_neg]
    linarith
  obtain ⟨_, _, _, _, _, hbdd, _, _⟩ :=
    fiberRiccatiCenterSol_isPeriodic (ξ₀ := ξ₀) hA him hre hzp_ne hzm_ne hy_ne
  set w₀ := (z₀ - zp) / (z₀ - zm)
  have hzm_norm_ge : |r| / 2 ≤ ‖z₀ - zm‖ := by
    have hle1 : |dy + r| ≤ ‖z₀ - zm‖ := by
      rw [← show (z₀ - zm).im = dy + r by dsimp [dy]; rw [hzm_im]; ring]
      exact Complex.abs_im_le_norm _
    linarith [show |r| - |dy| ≤ |dy + r| by
      simpa [sub_neg_eq_add, add_comm] using abs_sub_abs_le_abs_sub r (-dy)]
  have hzp_norm_ge : |r| / 2 ≤ ‖z₀ - zp‖ := by
    have hle1 : |dy - r| ≤ ‖z₀ - zp‖ := by
      rw [← show (z₀ - zp).im = dy - r by dsimp [dy]; rw [hzp_im]; ring]
      exact Complex.abs_im_le_norm _
    linarith [show |r| - |dy| ≤ |dy - r| by simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub r dy]
  have h1w_abs_lt : |1 - ‖w₀‖| < 2 * |r| / M := by
    have hzm_pos : 0 < ‖z₀ - zm‖ := lt_of_lt_of_le (half_pos hr_pos) hzm_norm_ge
    have hsum_pos : 0 < ‖z₀ - zm‖ + ‖z₀ - zp‖ := by linarith
    have hdiff_sq : ‖z₀ - zm‖ ^ 2 - ‖z₀ - zp‖ ^ 2 = 4 * r * dy := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        center_normSq_diff_identity hA him z₀]
      dsimp [r, g, dy, y₀]; field_simp [hA]; ring
    have h1w_eq : |1 - ‖w₀‖| = 4 * |r| * |dy| / (‖z₀ - zm‖ * (‖z₀ - zm‖ + ‖z₀ - zp‖)) := by
      dsimp [w₀]; rw [norm_div]
      rw [show 1 - ‖z₀ - zp‖ / ‖z₀ - zm‖ =
          (‖z₀ - zm‖ ^ 2 - ‖z₀ - zp‖ ^ 2) / (‖z₀ - zm‖ * (‖z₀ - zm‖ + ‖z₀ - zp‖)) by
        field_simp [hzm_pos.ne', hsum_pos.ne']; ring, hdiff_sq, abs_div,
        abs_of_pos (mul_pos hzm_pos hsum_pos), abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hstep1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 4 * |r| * |dy|)
      (by positivity : 0 < |r| ^ 2 / 2)
      (by nlinarith : |r| ^ 2 / 2 ≤ ‖z₀ - zm‖ * (‖z₀ - zm‖ + ‖z₀ - zp‖))
    have hstep2 : 4 * |r| * |dy| / (|r| ^ 2 / 2) = 8 * |dy| / |r| := by
      field_simp [hr_pos.ne']; ring
    have hstep3 : 8 * |dy| / |r| < 2 * |r| / M := by
      rw [div_lt_div_iff₀ hr_pos hM_pos]
      have hm := (lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * M)).mp hdy_M
      have hr2 : r ^ 2 = |r| * |r| := by rw [← sq_abs, sq]
      nlinarith
    linarith
  have h1w_ne : (1 : ℝ) - ‖w₀‖ ≠ 0 := fun h0 ↦ by
    have hns : Complex.normSq w₀ = 1 := by
      rw [Complex.normSq_eq_norm_sq, show ‖w₀‖ = 1 by linarith, one_pow]
    rw [map_div₀, div_eq_one_iff_eq
      fun hz0 ↦ sub_ne_zero.mpr hzm_ne (Complex.normSq_eq_zero.mp hz0)] at hns
    have hid := center_normSq_diff_identity hA him z₀; rw [hns, sub_self] at hid
    exact mul_ne_zero (mul_ne_zero two_ne_zero (div_ne_zero hre hA)) hdy_ne hid.symm
  set ξ₁ := ξ₀ - Complex.arg w₀ / g
  have hw_ξ₁ : w₀ * Complex.exp (Complex.I * chartGamma α β ccp h μ s Ω θ * ((ξ₁ - ξ₀ : ℝ) : ℂ)) =
      (‖w₀‖ : ℂ) := by
    have hγ : chartGamma α β ccp h μ s Ω θ = (g : ℂ) := Complex.ext rfl (by simpa using him)
    rw [show Complex.I * chartGamma α β ccp h μ s Ω θ * ((ξ₁ - ξ₀ : ℝ) : ℂ) =
      -((Complex.arg w₀ : ℂ) * Complex.I) by
        rw [hγ]; dsimp [ξ₁]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hre]; ring]
    nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I w₀]
    rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have hz_ξ₁ : fiberRiccatiCenterSol α β ccp h μ s Ω θ ξ₀ z₀ ξ₁ =
      zm + (zp - zm) / ((1 - ‖w₀‖ : ℝ) : ℂ) := by
    rw [fiberRiccatiCenterSol_apply]
    change (zp - (w₀ * Complex.exp
        (Complex.I * chartGamma α β ccp h μ s Ω θ * ((ξ₁ - ξ₀ : ℝ) : ℂ))) * zm) /
      (1 - w₀ * Complex.exp
        (Complex.I * chartGamma α β ccp h μ s Ω θ * ((ξ₁ - ξ₀ : ℝ) : ℂ))) = _
    rw [hw_ξ₁]; push_cast; field_simp [show (1 : ℂ) - (‖w₀‖ : ℂ) ≠ 0 by exact_mod_cast h1w_ne]; ring
  have hnorm_ξ₁ : B ≤ ‖fiberRiccatiCenterSol α β ccp h μ s Ω θ ξ₀ z₀ ξ₁‖ := by
    rw [hz_ξ₁]
    have htri := norm_sub_norm_le ((zp - zm) / ((1 - ‖w₀‖ : ℝ) : ℂ)) (-zm)
    simp only [sub_neg_eq_add, norm_neg] at htri
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, hpm_norm, add_comm] at htri
    have hquot : M ≤ 2 * |r| / |1 - ‖w₀‖| := by
      rw [le_div_iff₀ (abs_pos.mpr h1w_ne)]; linarith [(lt_div_iff₀ hM_pos).mp h1w_abs_lt]
    have hBM : B ≤ M - ‖zm‖ := by dsimp [M]; linarith [le_max_left B 0]
    linarith
  exact hnorm_ξ₁.trans (le_ciSup hbdd ξ₁)

/-- Counterexample witness to the diverging-period claim in Lemma 2 (`lem:chartconnections`,
`main.tex:384-386`): at the center-case parameter tuple
$(\alpha, \beta, c_p, h, \mu, s, \Omega, \theta) = (1, 0, 0, 2, -1, 0, 0, \pi)$ (satisfying all
standing assumptions $\alpha > 0$, $\mu < 0$, $c_p \in (-1, 1)$, $A(\pi) = 1 \neq 0$,
$\mathrm{Im}\,\gamma^\pi = 0$, $\mathrm{Re}\,\gamma^\pi = 2 \neq 0$), for every initial point
$z_0 = \mathrm{i} y$ arbitrarily close to the invariant line $\{q = 0\}$ with $0 < |y| < 1$, the
solution `fiberRiccatiCenterSol` is periodic with **constant** minimal period $\pi$ (independent of
$y$, hence not tending to $+\infty$ as $y \to 0$), while its amplitude $\sup_\xi \|z(\xi)\|$
diverges to $+\infty$ as $y \to 0$. -/
theorem lem_chartconnections_period_counterexample :
    chartA Real.pi = 1 ∧
      chartGamma 1 0 0 2 (-1) 0 0 Real.pi = 2 ∧
      (∀ y : ℝ, y ≠ 0 → |y| < 1 →
        let z := fiberRiccatiCenterSol 1 0 0 2 (-1) 0 0 Real.pi 0 (Complex.I * (y : ℂ))
        IsFiberRiccatiSol 1 0 0 2 (-1) 0 0 Real.pi z ∧
          z 0 = Complex.I * (y : ℂ) ∧
          Function.Periodic z Real.pi ∧
          (∀ p > 0, Function.Periodic z p → Real.pi ≤ p)) ∧
      Tendsto
        (fun y : ℝ ↦ ⨆ ξ : ℝ,
          ‖fiberRiccatiCenterSol 1 0 0 2 (-1) 0 0 Real.pi 0 (Complex.I * (y : ℂ)) ξ‖)
        (𝓝[≠] 0) atTop := by
  have hA : chartA Real.pi = 1 := by simp [chartA_apply]
  have hγ : chartGamma 1 0 0 2 (-1) 0 0 Real.pi = 2 := by
    have hdisc : chartDiscr 1 0 0 2 (-1) 0 0 Real.pi = (2 : ℂ) ^ 2 := by
      rw [chartDiscr_apply, chartC_apply, chartB_apply, hA]
      apply Complex.ext <;> simp [sq]; norm_num
    rw [chartGamma_apply, hdisc, show (1 : ℂ) / 2 = 2⁻¹ by norm_num]
    exact Complex.sq_cpow_two_inv (by simp)
  have him : (chartGamma 1 0 0 2 (-1) 0 0 Real.pi).im = 0 := by rw [hγ]; simp
  have hre : (chartGamma 1 0 0 2 (-1) 0 0 Real.pi).re = 2 := by rw [hγ]; simp
  have hzp : chartEquilPlus 1 0 0 2 (-1) 0 0 Real.pi = Complex.I := by
    rw [chartEquilPlus_apply, hA, hγ, chartB_apply]
    apply Complex.ext <;> simp
  have hzm : chartEquilMinus 1 0 0 2 (-1) 0 0 Real.pi = -Complex.I := by
    rw [chartEquilMinus_apply, hA, hγ, chartB_apply]
    apply Complex.ext <;> simp
  refine ⟨hA, hγ, ?_, ?_⟩
  · intro y hy0 hy1
    have hzp_ne : Complex.I * (y : ℂ) ≠ chartEquilPlus 1 0 0 2 (-1) 0 0 Real.pi := by
      rw [hzp]; intro heq
      have him_eq := congrArg Complex.im heq
      simp at him_eq
      linarith [abs_lt.mp hy1]
    have hzm_ne : Complex.I * (y : ℂ) ≠ chartEquilMinus 1 0 0 2 (-1) 0 0 Real.pi := by
      rw [hzm]; intro heq
      have him_eq := congrArg Complex.im heq
      simp at him_eq
      linarith [abs_lt.mp hy1]
    have hline : (Complex.I * (y : ℂ)).im ≠ 0 / (2 * chartA Real.pi) := by
      simpa [hA] using hy0
    obtain ⟨hsol, hz0, _, hper, hmin, _, _, _⟩ := fiberRiccatiCenterSol_isPeriodic
      (α := 1) (β := 0) (ccp := 0) (h := 2) (μ := -1) (s := 0) (Ω := 0) (θ := Real.pi) (ξ₀ := 0)
      (z₀ := Complex.I * (y : ℂ)) (by rw [hA]; norm_num) him (by rw [hre]; norm_num)
      hzp_ne hzm_ne hline
    have hT : 2 * Real.pi / |(chartGamma 1 0 0 2 (-1) 0 0 Real.pi).re| = Real.pi := by
      rw [hre, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    rw [hT] at hper hmin
    exact ⟨hsol, hz0, hper, hmin⟩
  · have htend := fiberRiccatiCenterSol_iSup_norm_tendsto_atTop
      (α := 1) (β := 0) (ccp := 0) (h := 2) (μ := -1) (s := 0) (Ω := 0) (θ := Real.pi) (ξ₀ := 0)
      (by rw [hA]; norm_num) him (by rw [hre]; norm_num)
    have hmap : Tendsto (fun y : ℝ ↦ Complex.I * (y : ℂ)) (𝓝[≠] 0)
        (Filter.comap Complex.im (𝓝[≠] (0 / (2 * chartA Real.pi)))) := by
      rw [hA, zero_div, Filter.tendsto_comap_iff]
      convert (tendsto_id : Tendsto (fun x : ℝ ↦ x) (𝓝[≠] 0) (𝓝[≠] 0)) using 1
      ext y; simp
    exact htend.comp hmap

/-- Real and imaginary parts of the north-pole chart discriminant `chartDiscr ... 0` for
$\alpha \neq 0$. -/
theorem chartDiscr_zero_re_im {α β ccp h μ s Ω : ℝ} (hα : α ≠ 0) :
    (chartDiscr α β ccp h μ s Ω 0).re = 4 * (Ω - (h - μ + s ^ 2 / 4 * (α ^ 2 - 1))) ∧
      (chartDiscr α β ccp h μ s Ω 0).im = -4 * α * (Ω - (betaPlus β ccp / α - s ^ 2 / 2)) := by
  rw [chartDiscr_apply, chartC_apply, chartB_apply, chartA_apply, Real.cos_zero, betaPlus_apply]
  have h1 : 1 - -(1 : ℝ) * ccp = 1 + ccp := by ring
  rw [h1]
  simp only [sq, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, sub_zero,
    add_zero, zero_add]
  exact ⟨by ring, by field_simp [hα]; ring⟩

/-- Real and imaginary parts of the south-pole chart discriminant `chartDiscr ... Real.pi` for
$\alpha \neq 0$. -/
theorem chartDiscr_pi_re_im {α β ccp h μ s Ω : ℝ} (hα : α ≠ 0) :
    (chartDiscr α β ccp h μ s Ω Real.pi).re =
        4 * ((h + μ + s ^ 2 / 4 * (1 - α ^ 2)) - Ω) ∧
      (chartDiscr α β ccp h μ s Ω Real.pi).im =
        4 * α * (Ω - (betaMinus β ccp / α + s ^ 2 / 2)) := by
  rw [chartDiscr_apply, chartC_apply, chartB_apply, chartA_apply, Real.cos_pi, betaMinus_apply]
  have h1 : 1 - -(-1 : ℝ) * ccp = 1 - ccp := by ring
  rw [h1]
  simp only [sq, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, sub_zero,
    add_zero, zero_add]
  exact ⟨by ring, by field_simp [hα]; ring⟩

/-- Zero-speed ($\eqref{eq:frequenzyzerospeedleft}$, $s = 0$) condition for heteroclinic dynamics
on $\{\theta = 0\}$ when $\alpha > 0$. -/
theorem gamma0_zero_speed_im_ne_zero_iff {α β ccp h μ Ω : ℝ} (hα : 0 < α) :
    (gamma0 α β ccp h μ 0 Ω).im ≠ 0 ↔
      Ω ≠ betaPlus β ccp / α ∨ (Ω = betaPlus β ccp / α ∧ Ω < h - μ) := by
  rw [← chartGamma_zero, chartGamma_apply, cpow_half_im_ne_zero_iff]
  obtain ⟨hre, him⟩ := chartDiscr_zero_re_im (β := β) (ccp := ccp) (h := h) (μ := μ) (s := 0)
    (Ω := Ω) hα.ne'
  rw [him, hre]
  have h4α : -4 * α ≠ 0 := by linarith
  have him0 : -4 * α * (Ω - (betaPlus β ccp / α - 0 ^ 2 / 2)) = 0 ↔ Ω = betaPlus β ccp / α := by
    rw [mul_eq_zero, or_iff_right h4α]; constructor <;> intro h1 <;> linarith
  rw [ne_eq, him0]
  exact or_congr_right (and_congr_right fun _ ↦ ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩)

/-- Zero-speed ($\eqref{eq:frequenzyzerospeedright}$, $s = 0$) condition for heteroclinic dynamics
on $\{\theta = \pi\}$ when $\alpha > 0$. -/
theorem gammaPi_zero_speed_im_ne_zero_iff {α β ccp h μ Ω : ℝ} (hα : 0 < α) :
    (gammaPi α β ccp h μ 0 Ω).im ≠ 0 ↔
      Ω ≠ betaMinus β ccp / α ∨ (Ω = betaMinus β ccp / α ∧ h + μ < Ω) := by
  rw [← chartGamma_pi, chartGamma_apply, cpow_half_im_ne_zero_iff]
  obtain ⟨hre, him⟩ := chartDiscr_pi_re_im (β := β) (ccp := ccp) (h := h) (μ := μ) (s := 0)
    (Ω := Ω) hα.ne'
  rw [him, hre]
  have h4α : 4 * α ≠ 0 := by linarith
  have him0 : 4 * α * (Ω - (betaMinus β ccp / α + 0 ^ 2 / 2)) = 0 ↔ Ω = betaMinus β ccp / α := by
    rw [mul_eq_zero, or_iff_right h4α]; constructor <;> intro h1 <;> linarith
  rw [ne_eq, him0]
  exact or_congr_right (and_congr_right fun _ ↦ ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩)

end Papers.arxiv_1907_07470

end


