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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rectangular Simple-Pole Contour Evaluation for Exponential-Logistic Integrals

This module proves the complex rectangular Cauchy residue identities on `(-∞, ξ]` and `ℝ` for
`exp(λ x) / (1 + exp(k x))` using `dslope` removable-singularity subtraction at the simple pole
`z₀ = (π / k) i`, forming the shared contour-integration backbone for Appendices 6.1 and 6.2 of
`arXiv:1907.07470v2` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1907_07470

open MeasureTheory Set Filter

/-! ## Definitions and Basic API -/

/-- Hyperbolic denominator factor `exp(π / α) - exp(-π / α)` appearing in the center-case
contour residue formulas. -/
noncomputable def centerRho (α : ℝ) : ℝ :=
  Real.exp (Real.pi / α) - Real.exp (-(Real.pi / α))

/-- Unapplied equation lemma for `centerRho`. -/
theorem centerRho_def :
    centerRho = fun α ↦ Real.exp (Real.pi / α) - Real.exp (-(Real.pi / α)) := by rfl

/-- Pointwise evaluation of `centerRho`. -/
@[simp]
theorem centerRho_apply (α : ℝ) :
    centerRho α = Real.exp (Real.pi / α) - Real.exp (-(Real.pi / α)) := by rfl

/-- Strict positivity of `centerRho α` for `0 < α`. -/
theorem centerRho_pos {α : ℝ} (hα : 0 < α) : 0 < centerRho α := by
  rw [centerRho_apply, sub_pos, Real.exp_lt_exp]
  have hpi : 0 < Real.pi / α := div_pos Real.pi_pos hα
  linarith

/-- Non-vanishing of `centerRho α` for `0 < α`. -/
theorem centerRho_ne_zero {α : ℝ} (hα : 0 < α) : centerRho α ≠ 0 :=
  (centerRho_pos hα).ne'


/-! ## Rectangular Simple-Pole Contour Evaluation -/

private lemma log_sub_log_neg_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    Complex.log w - Complex.log (-w) = Real.pi * Complex.I := by
  apply Complex.ext
  · simp [Complex.log_re]
  · simp [Complex.log_im, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hw]

private lemma log_sub_log_neg_of_im_neg {w : ℂ} (hw : w.im < 0) :
    Complex.log w - Complex.log (-w) = -(Real.pi * Complex.I) := by
  apply Complex.ext
  · simp [Complex.log_re]
  · simp [Complex.log_im, Complex.arg_neg_eq_arg_add_pi_of_im_neg hw]

private lemma integral_boundary_rect_inv_sub_imag {ξ₀ ξ H y₀ : ℝ}
    (hξ₀ : ξ₀ < 0) (hξ : 0 < ξ) (hy₀ : 0 < y₀) (hH : y₀ < H) :
    (∫ x : ℝ in ξ₀..ξ, ((x : ℂ) - (y₀ : ℂ) * Complex.I)⁻¹) -
      (∫ x : ℝ in ξ₀..ξ, ((x : ℂ) + (H : ℂ) * Complex.I - (y₀ : ℂ) * Complex.I)⁻¹) +
      Complex.I * (∫ y : ℝ in (0 : ℝ)..H,
        ((ξ : ℂ) + (y : ℂ) * Complex.I - (y₀ : ℂ) * Complex.I)⁻¹) -
      Complex.I * (∫ y : ℝ in (0 : ℝ)..H,
        ((ξ₀ : ℂ) + (y : ℂ) * Complex.I - (y₀ : ℂ) * Complex.I)⁻¹) =
      2 * Real.pi * Complex.I := by
  have hb_slit : ∀ x : ℝ, ((x : ℂ) - (y₀ : ℂ) * Complex.I) ∈ Complex.slitPlane := by
    intro x
    rw [Complex.slitPlane_eq_union]
    right
    simp [hy₀.ne']
  have ht_slit :
      ∀ x : ℝ, ((x : ℂ) + (H : ℂ) * Complex.I - (y₀ : ℂ) * Complex.I) ∈ Complex.slitPlane := by
    intro x
    rw [Complex.slitPlane_eq_union]
    right
    simp [sub_ne_zero.mpr hH.ne']
  have hr_slit :
      ∀ y : ℝ, ((ξ : ℂ) + (y : ℂ) * Complex.I - (y₀ : ℂ) * Complex.I) ∈ Complex.slitPlane := by
    intro y
    rw [Complex.slitPlane_eq_union]
    left
    simp [hξ]
  have hl_slit : ∀ y : ℝ,
      (-((ξ₀ : ℂ) + (y : ℂ) * Complex.I - (y₀ : ℂ) * Complex.I)) ∈ Complex.slitPlane := by
    intro y
    rw [Complex.slitPlane_eq_union]
    left
    simp [hξ₀]
  have hb : ∫ x : ℝ in ξ₀..ξ, ((x : ℂ) - (y₀ : ℂ) * Complex.I)⁻¹ =
      Complex.log ((ξ : ℂ) - (y₀ : ℂ) * Complex.I) -
        Complex.log ((ξ₀ : ℂ) - (y₀ : ℂ) * Complex.I) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x _
      have hd : HasDerivAt (fun t : ℝ ↦ (t : ℂ) - (y₀ : ℂ) * Complex.I) 1 x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).sub_const ((y₀ : ℂ) * Complex.I)
      simpa [one_div] using hd.clog_real (hb_slit x)
    · refine Continuous.intervalIntegrable ?_ ξ₀ ξ
      exact (Complex.continuous_ofReal.sub continuous_const).inv₀
        fun x ↦ Complex.slitPlane_ne_zero (hb_slit x)
  have ht : ∫ x : ℝ in ξ₀..ξ,
        ((x : ℂ) + (H : ℂ) * Complex.I - (y₀ : ℂ) * Complex.I)⁻¹ =
      Complex.log ((ξ : ℂ) + (H : ℂ) * Complex.I - (y₀ : ℂ) * Complex.I) -
        Complex.log ((ξ₀ : ℂ) + (H : ℂ) * Complex.I - (y₀ : ℂ) * Complex.I) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x _
      have hd : HasDerivAt
          (fun t : ℝ ↦ (t : ℂ) + (H : ℂ) * Complex.I - (y₀ : ℂ) * Complex.I) 1 x := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).add_const
          ((H : ℂ) * Complex.I)).sub_const ((y₀ : ℂ) * Complex.I)
      simpa [one_div] using hd.clog_real (ht_slit x)
    · refine Continuous.intervalIntegrable ?_ ξ₀ ξ
      exact ((Complex.continuous_ofReal.add continuous_const).sub continuous_const).inv₀
        fun x ↦ Complex.slitPlane_ne_zero (ht_slit x)
  have hr : Complex.I * (∫ y : ℝ in (0 : ℝ)..H,
        ((ξ : ℂ) + (y : ℂ) * Complex.I - (y₀ : ℂ) * Complex.I)⁻¹) =
      Complex.log ((ξ : ℂ) + (H : ℂ) * Complex.I - (y₀ : ℂ) * Complex.I) -
        Complex.log ((ξ : ℂ) - (y₀ : ℂ) * Complex.I) := by
    rw [← intervalIntegral.integral_const_mul]
    have h0 : (ξ : ℂ) + ((0 : ℝ) : ℂ) * Complex.I - (y₀ : ℂ) * Complex.I =
        (ξ : ℂ) - (y₀ : ℂ) * Complex.I := by simp
    rw [← h0]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro y _
      have hd : HasDerivAt
          (fun t : ℝ ↦ (ξ : ℂ) + (t : ℂ) * Complex.I - (y₀ : ℂ) * Complex.I) Complex.I y := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) Complex.I y := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I
        simpa using (h1.const_add (ξ : ℂ)).sub_const ((y₀ : ℂ) * Complex.I)
      simpa [div_eq_mul_inv] using hd.clog_real (hr_slit y)
    · refine Continuous.intervalIntegrable ?_ 0 H
      exact continuous_const.mul (((continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const).inv₀
        fun y ↦ Complex.slitPlane_ne_zero (hr_slit y))
  have hl : Complex.I * (∫ y : ℝ in (0 : ℝ)..H,
        ((ξ₀ : ℂ) + (y : ℂ) * Complex.I - (y₀ : ℂ) * Complex.I)⁻¹) =
      Complex.log (-((ξ₀ : ℂ) + (H : ℂ) * Complex.I - (y₀ : ℂ) * Complex.I)) -
        Complex.log (-((ξ₀ : ℂ) - (y₀ : ℂ) * Complex.I)) := by
    rw [← intervalIntegral.integral_const_mul]
    have h0 : -((ξ₀ : ℂ) + ((0 : ℝ) : ℂ) * Complex.I - (y₀ : ℂ) * Complex.I) =
        -((ξ₀ : ℂ) - (y₀ : ℂ) * Complex.I) := by simp
    rw [← h0]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro y _
      have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) Complex.I y := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I
      have h2 : HasDerivAt
          (fun t : ℝ ↦ (ξ₀ : ℂ) + (t : ℂ) * Complex.I - (y₀ : ℂ) * Complex.I) Complex.I y := by
        simpa using (h1.const_add (ξ₀ : ℂ)).sub_const ((y₀ : ℂ) * Complex.I)
      have hd : HasDerivAt
          (fun t : ℝ ↦ -((ξ₀ : ℂ) + (t : ℂ) * Complex.I - (y₀ : ℂ) * Complex.I))
          (-Complex.I) y := h2.neg
      have hclog := hd.clog_real (hl_slit y)
      have hdiv : (-Complex.I) / -((ξ₀ : ℂ) + (y : ℂ) * Complex.I - (y₀ : ℂ) * Complex.I) =
          Complex.I * ((ξ₀ : ℂ) + (y : ℂ) * Complex.I - (y₀ : ℂ) * Complex.I)⁻¹ := by
        rw [neg_div_neg_eq, div_eq_mul_inv]
      rwa [hdiv] at hclog
    · refine Continuous.intervalIntegrable ?_ 0 H
      exact continuous_const.mul (((continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const).inv₀
        fun y h ↦ Complex.slitPlane_ne_zero (hl_slit y) (neg_eq_zero.mpr h))
  rw [hb, ht, hr, hl]
  have hw2 : 0 < ((ξ₀ : ℂ) + (H : ℂ) * Complex.I - (y₀ : ℂ) * Complex.I).im := by
    simp [sub_pos.mpr hH]
  have hw1 : ((ξ₀ : ℂ) - (y₀ : ℂ) * Complex.I).im < 0 := by
    simp [hy₀]
  have hdiff :
      (Complex.log ((ξ : ℂ) - (y₀ : ℂ) * Complex.I) -
          Complex.log ((ξ₀ : ℂ) - (y₀ : ℂ) * Complex.I)) -
        (Complex.log ((ξ : ℂ) + (H : ℂ) * Complex.I - (y₀ : ℂ) * Complex.I) -
          Complex.log ((ξ₀ : ℂ) + (H : ℂ) * Complex.I - (y₀ : ℂ) * Complex.I)) +
        (Complex.log ((ξ : ℂ) + (H : ℂ) * Complex.I - (y₀ : ℂ) * Complex.I) -
          Complex.log ((ξ : ℂ) - (y₀ : ℂ) * Complex.I)) -
        (Complex.log (-((ξ₀ : ℂ) + (H : ℂ) * Complex.I - (y₀ : ℂ) * Complex.I)) -
          Complex.log (-((ξ₀ : ℂ) - (y₀ : ℂ) * Complex.I))) =
      (Complex.log ((ξ₀ : ℂ) + (H : ℂ) * Complex.I - (y₀ : ℂ) * Complex.I) -
        Complex.log (-((ξ₀ : ℂ) + (H : ℂ) * Complex.I - (y₀ : ℂ) * Complex.I))) -
      (Complex.log ((ξ₀ : ℂ) - (y₀ : ℂ) * Complex.I) -
        Complex.log (-((ξ₀ : ℂ) - (y₀ : ℂ) * Complex.I))) := by ring
  rw [hdiff, log_sub_log_neg_of_im_pos hw2, log_sub_log_neg_of_im_neg hw1]
  ring

private lemma one_add_cexp_mul_ne_zero_of_mem_rect {k ξ₀ ξ : ℝ} (hk : 0 < k) {z : ℂ}
    (hz : z ∈ Set.uIcc ξ₀ ξ ×ℂ Set.uIcc 0 (2 * Real.pi / k))
    (hne : z ≠ ((Real.pi / k : ℝ) : ℂ) * Complex.I) :
    1 + Complex.exp ((k : ℂ) * z) ≠ 0 := by
  intro hzero
  have hexp : Complex.exp ((k : ℂ) * z) = -1 := eq_neg_of_add_eq_zero_right hzero
  have hnorm : ‖Complex.exp ((k : ℂ) * z)‖ = 1 := by simp [hexp]
  rw [Complex.norm_exp, ← Real.exp_zero] at hnorm
  have hre_mul : ((k : ℂ) * z).re = 0 := Real.exp_injective hnorm
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre_mul
  have hz_re : z.re = 0 := (mul_eq_zero.mp hre_mul).resolve_left hk.ne'
  have hH_nonneg : 0 ≤ 2 * Real.pi / k := by positivity
  have hz_im_mem : z.im ∈ Set.Icc 0 (2 * Real.pi / k) := by
    simpa [Set.uIcc_of_le hH_nonneg] using hz.2
  have hkz : (k : ℂ) * z = ((k * z.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [hz_re]
    · simp [hz_re]
  have hcos : Real.cos (k * z.im) = -1 := by
    have hre := congrArg Complex.re (hkz ▸ hexp)
    simpa only [Complex.exp_ofReal_mul_I_re, Complex.neg_re, Complex.one_re] using hre
  have hhalf : Real.cos (k * z.im / 2) = 0 := by
    have htwo : Real.cos (2 * (k * z.im / 2)) = -1 := by
      convert hcos using 2
      ring
    rw [Real.cos_two_mul] at htwo
    have hsq : Real.cos (k * z.im / 2) ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hsq
  have hmem1 : k * z.im / 2 ∈ Set.Icc 0 Real.pi := by
    constructor
    · have : 0 ≤ z.im := hz_im_mem.1
      positivity
    · have hle : k * z.im ≤ k * (2 * Real.pi / k) :=
        mul_le_mul_of_nonneg_left hz_im_mem.2 hk.le
      have hsimp : k * (2 * Real.pi / k) = 2 * Real.pi := by field_simp [hk.ne']
      linarith
  have hmem2 : Real.pi / 2 ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  have heq_half : k * z.im / 2 = Real.pi / 2 :=
    Real.strictAntiOn_cos.injOn hmem1 hmem2 (hhalf.trans Real.cos_pi_div_two.symm)
  have hz_im : z.im = Real.pi / k := by
    have h1 : k * z.im = Real.pi := by linarith
    exact (eq_div_iff hk.ne').mpr (by linarith)
  apply hne
  apply Complex.ext <;> simp [hz_re, hz_im]

private lemma integral_rect_exp_div_one_add_exp {k ξ₀ ξ : ℝ}
    (hk : 0 < k) (hξ₀ : ξ₀ < 0) (hξ : 0 < ξ) (lam : ℂ) :
    (1 - Complex.exp (2 * Real.pi * Complex.I * lam / k)) *
        (∫ x : ℝ in ξ₀..ξ, Complex.exp (lam * x) / (1 + Complex.exp ((k : ℂ) * x))) +
      Complex.I * (∫ y : ℝ in (0 : ℝ)..(2 * Real.pi / k),
        Complex.exp (lam * ((ξ : ℂ) + (y : ℂ) * Complex.I)) /
          (1 + Complex.exp ((k : ℂ) * ((ξ : ℂ) + (y : ℂ) * Complex.I)))) -
      Complex.I * (∫ y : ℝ in (0 : ℝ)..(2 * Real.pi / k),
        Complex.exp (lam * ((ξ₀ : ℂ) + (y : ℂ) * Complex.I)) /
          (1 + Complex.exp ((k : ℂ) * ((ξ₀ : ℂ) + (y : ℂ) * Complex.I)))) =
      -(2 * Real.pi * Complex.I / k) * Complex.exp (Real.pi * Complex.I * lam / k) := by
  set H : ℝ := 2 * Real.pi / k
  set y₀ : ℝ := Real.pi / k
  set z₀ : ℂ := (y₀ : ℂ) * Complex.I
  set N : ℂ → ℂ := fun z ↦ Complex.exp (lam * z)
  set D : ℂ → ℂ := fun z ↦ 1 + Complex.exp ((k : ℂ) * z)
  set Q : ℂ → ℂ := dslope D z₀
  set P : ℂ → ℂ := fun z ↦ N z * Q z₀ - N z₀ * Q z
  set R : ℂ → ℂ := dslope P z₀
  set h : ℂ → ℂ := fun z ↦ R z / (Q z * Q z₀)
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hkz₀ : (k : ℂ) * z₀ = Real.pi * Complex.I := by
    simp only [z₀, y₀]
    push_cast
    field_simp [hkC]
  have hDz₀ : D z₀ = 0 := by
    simp [D, hkz₀, Complex.exp_pi_mul_I]
  have hD_deriv : HasDerivAt D (-(k : ℂ)) z₀ := by
    have h1 : HasDerivAt (fun z : ℂ ↦ (k : ℂ) * z) (k : ℂ) z₀ := by
      simpa using (hasDerivAt_id z₀).const_mul (k : ℂ)
    have h2 : HasDerivAt D (Complex.exp ((k : ℂ) * z₀) * (k : ℂ)) z₀ := by
      simpa [D] using (h1.cexp).const_add (1 : ℂ)
    rw [hkz₀, Complex.exp_pi_mul_I] at h2
    simpa using h2
  have hQz₀ : Q z₀ = -(k : ℂ) := by
    rw [show Q z₀ = deriv D z₀ from dslope_same D z₀, hD_deriv.deriv]
  have hQz₀_ne : Q z₀ ≠ 0 := by simp [hQz₀, hkC]
  have hD_diff : Differentiable ℂ D :=
    differentiable_const _ |>.add ((differentiable_id.const_mul (k : ℂ)).cexp)
  have hN_diff : Differentiable ℂ N := (differentiable_id.const_mul lam).cexp
  have hQ_diff : Differentiable ℂ Q := by
    rw [← Complex.analyticOnNhd_univ_iff_differentiable]
    exact (Complex.analyticOnNhd_univ_iff_differentiable.mpr hD_diff).dslope z₀
  have hP_diff : Differentiable ℂ P :=
    (hN_diff.mul_const (Q z₀)).sub ((differentiable_const (N z₀)).mul hQ_diff)
  have hR_diff : Differentiable ℂ R := by
    rw [← Complex.analyticOnNhd_univ_iff_differentiable]
    exact (Complex.analyticOnNhd_univ_iff_differentiable.mpr hP_diff).dslope z₀
  have hDQ : ∀ z : ℂ, (z - z₀) * Q z = D z := by
    intro z
    by_cases hz : z = z₀
    · simp [hz, hDz₀]
    · simp [Q, dslope_of_ne D hz, slope_def_field, hDz₀, mul_div_cancel₀ _ (sub_ne_zero.mpr hz)]
  have hPR : ∀ z : ℂ, (z - z₀) * R z = P z := by
    intro z
    have hPz₀ : P z₀ = 0 := by simp [P]
    by_cases hz : z = z₀
    · simp [hz, hPz₀]
    · simp [R, dslope_of_ne P hz, slope_def_field, hPz₀, mul_div_cancel₀ _ (sub_ne_zero.mpr hz)]
  have hQ_ne : ∀ z ∈ Set.uIcc ξ₀ ξ ×ℂ Set.uIcc 0 H, Q z ≠ 0 := by
    intro z hz hQz
    by_cases heq : z = z₀
    · exact hQz₀_ne (heq ▸ hQz)
    · have hDz := one_add_cexp_mul_ne_zero_of_mem_rect hk hz heq
      have hDz0 : D z = 0 := by rw [← hDQ z, hQz, mul_zero]
      exact hDz hDz0
  have hh_diff : DifferentiableOn ℂ h (Set.uIcc ξ₀ ξ ×ℂ Set.uIcc 0 H) :=
    hR_diff.differentiableOn.div
      ((hQ_diff.mul (differentiable_const (Q z₀))).differentiableOn)
      fun z hz ↦ mul_ne_zero (hQ_ne z hz) hQz₀_ne
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn h
    (ξ₀ : ℂ) ((ξ : ℂ) + (H : ℂ) * Complex.I) (by simpa using hh_diff)
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_zero, Complex.add_re,
    Complex.mul_re, Complex.I_re, mul_zero, sub_zero, Complex.I_im, mul_one, add_zero,
    Complex.add_im, Complex.mul_im, zero_add, zero_mul, smul_eq_mul] at hcauchy
  set c₁ : ℂ := N z₀ / Q z₀
  have hh_eq : ∀ z ∈ Set.uIcc ξ₀ ξ ×ℂ Set.uIcc 0 H, z ≠ z₀ →
      h z = N z / D z - c₁ * (z - z₀)⁻¹ := by
    intro z hz hne
    have hsub : z - z₀ ≠ 0 := sub_ne_zero.mpr hne
    have hQz : Q z ≠ 0 := hQ_ne z hz
    calc
      h z = ((z - z₀) * R z) / ((z - z₀) * Q z * Q z₀) := by
        simp only [h]
        field_simp [hsub, hQz, hQz₀_ne]
      _ = (N z * Q z₀ - N z₀ * Q z) / (D z * Q z₀) := by rw [hPR z, hDQ z]
      _ = N z / D z - c₁ * (z - z₀)⁻¹ := by
        rw [← hDQ z]
        simp only [c₁]
        field_simp [hsub, hQz, hQz₀_ne]
  have hy₀_pos : 0 < y₀ := div_pos Real.pi_pos hk
  have hy₀_lt_H : y₀ < H := by
    have h2 : H = 2 * y₀ := by simp [H, y₀, mul_div_assoc]
    linarith
  have hH_pos : 0 < H := lt_trans hy₀_pos hy₀_lt_H
  have hbot_mem : ∀ x ∈ Set.uIcc ξ₀ ξ, (x : ℂ) ∈ Set.uIcc ξ₀ ξ ×ℂ Set.uIcc 0 H :=
    fun x hx ↦ ⟨by simpa using hx, by simp [Set.left_mem_uIcc]⟩
  have htop_mem :
      ∀ x ∈ Set.uIcc ξ₀ ξ, (x : ℂ) + (H : ℂ) * Complex.I ∈ Set.uIcc ξ₀ ξ ×ℂ Set.uIcc 0 H :=
    fun x hx ↦ ⟨by simpa using hx, by simp [Set.right_mem_uIcc]⟩
  have hright_mem :
      ∀ y ∈ Set.uIcc 0 H, (ξ : ℂ) + (y : ℂ) * Complex.I ∈ Set.uIcc ξ₀ ξ ×ℂ Set.uIcc 0 H :=
    fun y hy ↦ ⟨by simp [Set.right_mem_uIcc], by simpa using hy⟩
  have hleft_mem :
      ∀ y ∈ Set.uIcc 0 H, (ξ₀ : ℂ) + (y : ℂ) * Complex.I ∈ Set.uIcc ξ₀ ξ ×ℂ Set.uIcc 0 H :=
    fun y hy ↦ ⟨by simp [Set.left_mem_uIcc], by simpa using hy⟩
  have hbot_ne : ∀ x : ℝ, (x : ℂ) ≠ z₀ := by
    intro x heq
    have h0 := congrArg Complex.im heq
    simp only [Complex.ofReal_im, z₀, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      mul_one, Complex.I_re, mul_zero, add_zero] at h0
    exact hy₀_pos.ne h0
  have htop_ne : ∀ x : ℝ, (x : ℂ) + (H : ℂ) * Complex.I ≠ z₀ := by
    intro x heq
    have h0 := congrArg Complex.im heq
    simp only [z₀, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at h0
    exact hy₀_lt_H.ne' h0
  have hright_ne : ∀ y : ℝ, (ξ : ℂ) + (y : ℂ) * Complex.I ≠ z₀ := by
    intro y heq
    have h0 := congrArg Complex.re heq
    simp only [z₀, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at h0
    exact hξ.ne' h0
  have hleft_ne : ∀ y : ℝ, (ξ₀ : ℂ) + (y : ℂ) * Complex.I ≠ z₀ := by
    intro y heq
    have h0 := congrArg Complex.re heq
    simp only [z₀, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at h0
    exact hξ₀.ne h0
  have hint_bot_f : IntervalIntegrable (fun x : ℝ ↦ N x / D x) volume ξ₀ ξ := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    exact (hN_diff.continuous.comp Complex.continuous_ofReal).continuousAt.div
      (hD_diff.continuous.comp Complex.continuous_ofReal).continuousAt
      (one_add_cexp_mul_ne_zero_of_mem_rect hk (hbot_mem x hx) (hbot_ne x)) |>.continuousWithinAt
  have hint_bot_p : IntervalIntegrable (fun x : ℝ ↦ c₁ * ((x : ℂ) - z₀)⁻¹) volume ξ₀ ξ := by
    refine Continuous.intervalIntegrable ?_ ξ₀ ξ
    exact continuous_const.mul ((Complex.continuous_ofReal.sub continuous_const).inv₀
      fun x ↦ sub_ne_zero.mpr (hbot_ne x))
  have hint_top_f : IntervalIntegrable
      (fun x : ℝ ↦ N ((x : ℂ) + (H : ℂ) * Complex.I) / D ((x : ℂ) + (H : ℂ) * Complex.I))
      volume ξ₀ ξ := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    have hc : Continuous fun t : ℝ ↦ (t : ℂ) + (H : ℂ) * Complex.I :=
      Complex.continuous_ofReal.add continuous_const
    exact (hN_diff.continuous.comp hc).continuousAt.div
      (hD_diff.continuous.comp hc).continuousAt
      (one_add_cexp_mul_ne_zero_of_mem_rect hk (htop_mem x hx) (htop_ne x)) |>.continuousWithinAt
  have hint_top_p : IntervalIntegrable
      (fun x : ℝ ↦ c₁ * ((x : ℂ) + (H : ℂ) * Complex.I - z₀)⁻¹) volume ξ₀ ξ := by
    refine Continuous.intervalIntegrable ?_ ξ₀ ξ
    exact continuous_const.mul (((Complex.continuous_ofReal.add continuous_const).sub
      continuous_const).inv₀ fun x ↦ sub_ne_zero.mpr (htop_ne x))
  have hint_right_f : IntervalIntegrable
      (fun y : ℝ ↦ N ((ξ : ℂ) + (y : ℂ) * Complex.I) / D ((ξ : ℂ) + (y : ℂ) * Complex.I))
      volume 0 H := by
    apply ContinuousOn.intervalIntegrable
    intro y hy
    have hc : Continuous fun t : ℝ ↦ (ξ : ℂ) + (t : ℂ) * Complex.I :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact (hN_diff.continuous.comp hc).continuousAt.div
      (hD_diff.continuous.comp hc).continuousAt
      (one_add_cexp_mul_ne_zero_of_mem_rect hk (hright_mem y hy) (hright_ne y))
      |>.continuousWithinAt
  have hint_right_p : IntervalIntegrable
      (fun y : ℝ ↦ c₁ * ((ξ : ℂ) + (y : ℂ) * Complex.I - z₀)⁻¹) volume 0 H := by
    refine Continuous.intervalIntegrable ?_ 0 H
    exact continuous_const.mul (((continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const).inv₀
      fun y ↦ sub_ne_zero.mpr (hright_ne y))
  have hint_left_f : IntervalIntegrable
      (fun y : ℝ ↦ N ((ξ₀ : ℂ) + (y : ℂ) * Complex.I) / D ((ξ₀ : ℂ) + (y : ℂ) * Complex.I))
      volume 0 H := by
    apply ContinuousOn.intervalIntegrable
    intro y hy
    have hc : Continuous fun t : ℝ ↦ (ξ₀ : ℂ) + (t : ℂ) * Complex.I :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact (hN_diff.continuous.comp hc).continuousAt.div
      (hD_diff.continuous.comp hc).continuousAt
      (one_add_cexp_mul_ne_zero_of_mem_rect hk (hleft_mem y hy) (hleft_ne y))
      |>.continuousWithinAt
  have hint_left_p : IntervalIntegrable
      (fun y : ℝ ↦ c₁ * ((ξ₀ : ℂ) + (y : ℂ) * Complex.I - z₀)⁻¹) volume 0 H := by
    refine Continuous.intervalIntegrable ?_ 0 H
    exact continuous_const.mul (((continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const).inv₀
      fun y ↦ sub_ne_zero.mpr (hleft_ne y))
  have h_bot : (∫ x : ℝ in ξ₀..ξ, h x) =
      (∫ x : ℝ in ξ₀..ξ, N x / D x) -
        c₁ * (∫ x : ℝ in ξ₀..ξ, ((x : ℂ) - z₀)⁻¹) := by
    rw [intervalIntegral.integral_congr fun x hx ↦ hh_eq x (hbot_mem x hx) (hbot_ne x),
      intervalIntegral.integral_sub hint_bot_f hint_bot_p, intervalIntegral.integral_const_mul]
  have h_top : (∫ x : ℝ in ξ₀..ξ, h ((x : ℂ) + (H : ℂ) * Complex.I)) =
      (∫ x : ℝ in ξ₀..ξ, N ((x : ℂ) + (H : ℂ) * Complex.I) /
        D ((x : ℂ) + (H : ℂ) * Complex.I)) -
        c₁ * (∫ x : ℝ in ξ₀..ξ, ((x : ℂ) + (H : ℂ) * Complex.I - z₀)⁻¹) := by
    rw [intervalIntegral.integral_congr
      fun x hx ↦ hh_eq _ (htop_mem x hx) (htop_ne x),
      intervalIntegral.integral_sub hint_top_f hint_top_p, intervalIntegral.integral_const_mul]
  have h_right : (∫ y : ℝ in (0 : ℝ)..H, h ((ξ : ℂ) + (y : ℂ) * Complex.I)) =
      (∫ y : ℝ in (0 : ℝ)..H, N ((ξ : ℂ) + (y : ℂ) * Complex.I) /
        D ((ξ : ℂ) + (y : ℂ) * Complex.I)) -
        c₁ * (∫ y : ℝ in (0 : ℝ)..H, ((ξ : ℂ) + (y : ℂ) * Complex.I - z₀)⁻¹) := by
    rw [intervalIntegral.integral_congr
      fun y hy ↦ hh_eq _ (hright_mem y hy) (hright_ne y),
      intervalIntegral.integral_sub hint_right_f hint_right_p, intervalIntegral.integral_const_mul]
  have h_left : (∫ y : ℝ in (0 : ℝ)..H, h ((ξ₀ : ℂ) + (y : ℂ) * Complex.I)) =
      (∫ y : ℝ in (0 : ℝ)..H, N ((ξ₀ : ℂ) + (y : ℂ) * Complex.I) /
        D ((ξ₀ : ℂ) + (y : ℂ) * Complex.I)) -
        c₁ * (∫ y : ℝ in (0 : ℝ)..H, ((ξ₀ : ℂ) + (y : ℂ) * Complex.I - z₀)⁻¹) := by
    rw [intervalIntegral.integral_congr
      fun y hy ↦ hh_eq _ (hleft_mem y hy) (hleft_ne y),
      intervalIntegral.integral_sub hint_left_f hint_left_p, intervalIntegral.integral_const_mul]
  rw [h_bot, h_top, h_right, h_left] at hcauchy
  have hpole := integral_boundary_rect_inv_sub_imag hξ₀ hξ hy₀_pos hy₀_lt_H
  have htop_shift : (∫ x : ℝ in ξ₀..ξ, N ((x : ℂ) + (H : ℂ) * Complex.I) /
        D ((x : ℂ) + (H : ℂ) * Complex.I)) =
      Complex.exp (2 * Real.pi * Complex.I * lam / k) *
        (∫ x : ℝ in ξ₀..ξ, N x / D x) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hkH : (k : ℂ) * ((x : ℂ) + (H : ℂ) * Complex.I) =
        (k : ℂ) * x + 2 * Real.pi * Complex.I := by
      simp only [H]
      push_cast
      field_simp [hkC]
    have hD_per : D ((x : ℂ) + (H : ℂ) * Complex.I) = D x := by
      simp [D, hkH, Complex.exp_add, Complex.exp_two_pi_mul_I]
    have hlamH : lam * ((x : ℂ) + (H : ℂ) * Complex.I) =
        2 * Real.pi * Complex.I * lam / k + lam * x := by
      simp only [H]
      push_cast
      field_simp [hkC]
      ring
    simp [N, hD_per, hlamH, Complex.exp_add, mul_div_assoc]
  rw [htop_shift] at hcauchy
  have hc₁_val : c₁ * (2 * Real.pi * Complex.I) =
      -(2 * Real.pi * Complex.I / k) * Complex.exp (Real.pi * Complex.I * lam / k) := by
    have hlamz₀ : lam * z₀ = Real.pi * Complex.I * lam / k := by
      simp only [z₀, y₀]
      push_cast
      ring
    simp only [c₁, N, hQz₀, hlamz₀]
    field_simp [hkC]
  have hlin :
      (1 - Complex.exp (2 * Real.pi * Complex.I * lam / k)) * (∫ x : ℝ in ξ₀..ξ, N x / D x) +
        Complex.I * (∫ y : ℝ in (0 : ℝ)..H, N ((ξ : ℂ) + (y : ℂ) * Complex.I) /
          D ((ξ : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in (0 : ℝ)..H, N ((ξ₀ : ℂ) + (y : ℂ) * Complex.I) /
          D ((ξ₀ : ℂ) + (y : ℂ) * Complex.I)) =
      ((∫ x : ℝ in ξ₀..ξ, N x / D x) -
          c₁ * (∫ x : ℝ in ξ₀..ξ, ((x : ℂ) - z₀)⁻¹) -
        (Complex.exp (2 * Real.pi * Complex.I * lam / k) * (∫ x : ℝ in ξ₀..ξ, N x / D x) -
          c₁ * (∫ x : ℝ in ξ₀..ξ, ((x : ℂ) + (H : ℂ) * Complex.I - z₀)⁻¹)) +
        Complex.I * ((∫ y : ℝ in (0 : ℝ)..H, N ((ξ : ℂ) + (y : ℂ) * Complex.I) /
            D ((ξ : ℂ) + (y : ℂ) * Complex.I)) -
          c₁ * (∫ y : ℝ in (0 : ℝ)..H, ((ξ : ℂ) + (y : ℂ) * Complex.I - z₀)⁻¹)) -
        Complex.I * ((∫ y : ℝ in (0 : ℝ)..H, N ((ξ₀ : ℂ) + (y : ℂ) * Complex.I) /
            D ((ξ₀ : ℂ) + (y : ℂ) * Complex.I)) -
          c₁ * (∫ y : ℝ in (0 : ℝ)..H, ((ξ₀ : ℂ) + (y : ℂ) * Complex.I - z₀)⁻¹))) +
      c₁ * ((∫ x : ℝ in ξ₀..ξ, ((x : ℂ) - z₀)⁻¹) -
        (∫ x : ℝ in ξ₀..ξ, ((x : ℂ) + (H : ℂ) * Complex.I - z₀)⁻¹) +
        Complex.I * (∫ y : ℝ in (0 : ℝ)..H, ((ξ : ℂ) + (y : ℂ) * Complex.I - z₀)⁻¹) -
        Complex.I * (∫ y : ℝ in (0 : ℝ)..H, ((ξ₀ : ℂ) + (y : ℂ) * Complex.I - z₀)⁻¹)) := by ring
  have hgoal := hlin.trans (by rw [hcauchy, zero_add, hpole, hc₁_val])
  simpa only [N, D, H] using hgoal

/-- Integrability of `exp(λ x) / (1 + exp(k x))` on `(-∞, ξ]` for `0 < Re(λ)`. -/
theorem integrableOn_Iic_cexp_div_one_add_cexp {k : ℝ} {lam : ℂ} (hre : 0 < lam.re)
    (ξ : ℝ) :
    IntegrableOn
      (fun x : ℝ ↦ Complex.exp (lam * x) / (1 + Complex.exp ((k : ℂ) * x))) (Set.Iic ξ) := by
  refine (integrableOn_exp_mul_Iic hre ξ).mono' ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    refine (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).div
      (continuous_const.add (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))) fun x ↦ ?_
    have hpos : (0 : ℝ) < 1 + Real.exp (k * x) := by positivity
    exact_mod_cast hpos.ne'
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    have hdenom : 1 + Complex.exp ((k : ℂ) * x) = ((1 + Real.exp (k * x) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [norm_div, Complex.norm_exp, hdenom, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 1 + Real.exp (k * x))]
    have hre_x : (lam * (x : ℂ)).re = lam.re * x := by simp
    rw [hre_x]
    exact div_le_self (Real.exp_pos _).le (by linarith [Real.exp_pos (k * x)])

/-- Half-line rectangular contour identity for `exp(λ x) / (1 + exp(k x))` on `(-∞, ξ]`. -/
theorem integral_Iic_exp_div_one_add_exp {k ξ : ℝ}
    (hk : 0 < k) (hξ : 0 < ξ) {lam : ℂ} (hre : 0 < lam.re) :
    (1 - Complex.exp (2 * Real.pi * Complex.I * lam / k)) *
        (∫ x : ℝ in Set.Iic ξ, Complex.exp (lam * x) / (1 + Complex.exp ((k : ℂ) * x))) +
      Complex.I * (∫ y : ℝ in (0 : ℝ)..(2 * Real.pi / k),
        Complex.exp (lam * ((ξ : ℂ) + (y : ℂ) * Complex.I)) /
          (1 + Complex.exp ((k : ℂ) * ((ξ : ℂ) + (y : ℂ) * Complex.I)))) =
      -(2 * Real.pi * Complex.I / k) * Complex.exp (Real.pi * Complex.I * lam / k) := by
  set H : ℝ := 2 * Real.pi / k
  have hH_pos : 0 < H := div_pos (by positivity) hk
  have hint := integrableOn_Iic_cexp_div_one_add_cexp (k := k) hre ξ
  have htend_I1 := MeasureTheory.intervalIntegral_tendsto_integral_Iic ξ hint tendsto_id
  have htend_left : Tendsto (fun ξ₀ : ℝ ↦ ∫ y : ℝ in (0 : ℝ)..H,
      Complex.exp (lam * ((ξ₀ : ℂ) + (y : ℂ) * Complex.I)) /
        (1 + Complex.exp ((k : ℂ) * ((ξ₀ : ℂ) + (y : ℂ) * Complex.I)))) atBot (nhds 0) := by
    have h1mk : 0 < 1 - Real.exp (-k) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    refine squeeze_zero_norm' (a := fun ξ₀ ↦
      Real.exp (|lam.im| * H) / (1 - Real.exp (-k)) * H * Real.exp (lam.re * ξ₀)) ?_ ?_
    · filter_upwards [eventually_le_atBot (-1 : ℝ)] with ξ₀ hξ₀
      have hbound : ∀ y ∈ Set.Ioc 0 H,
          ‖Complex.exp (lam * ((ξ₀ : ℂ) + (y : ℂ) * Complex.I)) /
            (1 + Complex.exp ((k : ℂ) * ((ξ₀ : ℂ) + (y : ℂ) * Complex.I)))‖ ≤
            Real.exp (|lam.im| * H) / (1 - Real.exp (-k)) * Real.exp (lam.re * ξ₀) := by
        intro y hy
        rw [norm_div, Complex.norm_exp]
        have hnum_re : (lam * ((ξ₀ : ℂ) + (y : ℂ) * Complex.I)).re =
            lam.re * ξ₀ + (-lam.im * y) := by simp; ring
        rw [hnum_re, Real.exp_add]
        have him_le : -lam.im * y ≤ |lam.im| * H := by
          calc
            -lam.im * y ≤ |lam.im| * y :=
              mul_le_mul_of_nonneg_right (neg_le_abs _) hy.1.le
            _ ≤ |lam.im| * H := mul_le_mul_of_nonneg_left hy.2 (abs_nonneg _)
        have hden_ge : 1 - Real.exp (-k) ≤
            ‖(1 : ℂ) + Complex.exp ((k : ℂ) * ((ξ₀ : ℂ) + (y : ℂ) * Complex.I))‖ := by
          have htri := norm_sub_norm_le (1 : ℂ)
            (-Complex.exp ((k : ℂ) * ((ξ₀ : ℂ) + (y : ℂ) * Complex.I)))
          simp only [sub_neg_eq_add, norm_one, norm_neg, Complex.norm_exp] at htri
          have hk_re : ((k : ℂ) * ((ξ₀ : ℂ) + (y : ℂ) * Complex.I)).re = k * ξ₀ := by simp
          rw [hk_re] at htri
          have hexp_le : Real.exp (k * ξ₀) ≤ Real.exp (-k) :=
            Real.exp_le_exp.mpr (by nlinarith)
          linarith
        calc
          Real.exp (lam.re * ξ₀) * Real.exp (-lam.im * y) /
              ‖(1 : ℂ) + Complex.exp ((k : ℂ) * ((ξ₀ : ℂ) + (y : ℂ) * Complex.I))‖
            ≤ Real.exp (lam.re * ξ₀) * Real.exp (|lam.im| * H) / (1 - Real.exp (-k)) := by
              refine div_le_div₀ (by positivity) ?_ h1mk hden_ge
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr him_le) (Real.exp_pos _).le
          _ = Real.exp (|lam.im| * H) / (1 - Real.exp (-k)) * Real.exp (lam.re * ξ₀) := by ring
      have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun y : ℝ ↦ Complex.exp (lam * ((ξ₀ : ℂ) + (y : ℂ) * Complex.I)) /
          (1 + Complex.exp ((k : ℂ) * ((ξ₀ : ℂ) + (y : ℂ) * Complex.I))))
        (C := Real.exp (|lam.im| * H) / (1 - Real.exp (-k)) * Real.exp (lam.re * ξ₀))
        (a := 0) (b := H) (by simpa [Set.uIoc_of_le hH_pos.le] using hbound)
      simpa [abs_of_pos hH_pos, mul_assoc, mul_left_comm, mul_comm] using hint_norm
    · have hmul : Tendsto (fun ξ₀ : ℝ ↦ lam.re * ξ₀) atBot atBot := by
        have h1 : Tendsto (fun ξ₀ : ℝ ↦ -(lam.re * (-ξ₀))) atBot atBot :=
          tendsto_neg_atTop_atBot.comp
            ((tendsto_id.const_mul_atTop hre).comp tendsto_neg_atBot_atTop)
        simpa using h1
      have hexp0 : Tendsto (fun ξ₀ : ℝ ↦ Real.exp (lam.re * ξ₀)) atBot (nhds 0) :=
        Real.tendsto_exp_atBot.comp hmul
      simpa using hexp0.const_mul (Real.exp (|lam.im| * H) / (1 - Real.exp (-k)) * H)
  have htend_lhs :=
    ((htend_I1.const_mul (1 - Complex.exp (2 * Real.pi * Complex.I * lam / k))).add_const
      (Complex.I * (∫ y : ℝ in (0 : ℝ)..H,
        Complex.exp (lam * ((ξ : ℂ) + (y : ℂ) * Complex.I)) /
          (1 + Complex.exp ((k : ℂ) * ((ξ : ℂ) + (y : ℂ) * Complex.I)))))).sub
      (htend_left.const_mul Complex.I)
  have hev : (fun ξ₀ : ℝ ↦
      (1 - Complex.exp (2 * Real.pi * Complex.I * lam / k)) *
          (∫ x : ℝ in ξ₀..ξ, Complex.exp (lam * x) / (1 + Complex.exp ((k : ℂ) * x))) +
        Complex.I * (∫ y : ℝ in (0 : ℝ)..H,
          Complex.exp (lam * ((ξ : ℂ) + (y : ℂ) * Complex.I)) /
            (1 + Complex.exp ((k : ℂ) * ((ξ : ℂ) + (y : ℂ) * Complex.I)))) -
        Complex.I * (∫ y : ℝ in (0 : ℝ)..H,
          Complex.exp (lam * ((ξ₀ : ℂ) + (y : ℂ) * Complex.I)) /
            (1 + Complex.exp ((k : ℂ) * ((ξ₀ : ℂ) + (y : ℂ) * Complex.I))))) =ᶠ[atBot]
      fun _ ↦ -(2 * Real.pi * Complex.I / k) * Complex.exp (Real.pi * Complex.I * lam / k) := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with ξ₀ hξ₀
    exact integral_rect_exp_div_one_add_exp hk hξ₀ hξ lam
  have hlim := tendsto_nhds_unique (htend_lhs.congr' hev) tendsto_const_nhds
  simpa [H] using hlim

/-- Full-line integrability of `exp(λ x) / (1 + exp(k x))` on `ℝ` for `0 < Re(λ) < k`. -/
theorem integrable_cexp_div_one_add_cexp {k : ℝ} {lam : ℂ}
    (hre₀ : 0 < lam.re) (hre₁ : lam.re < k) :
    Integrable (fun x : ℝ ↦ Complex.exp (lam * x) / (1 + Complex.exp ((k : ℂ) * x))) := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  refine (integrableOn_Iic_cexp_div_one_add_cexp hre₀ 0).union ?_
  refine (integrableOn_exp_mul_Ioi (sub_neg.mpr hre₁) 0).mono' ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    refine (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).div
      (continuous_const.add (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))) fun x ↦ ?_
    have hpos : (0 : ℝ) < 1 + Real.exp (k * x) := by positivity
    exact_mod_cast hpos.ne'
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    have hdenom : 1 + Complex.exp ((k : ℂ) * x) = ((1 + Real.exp (k * x) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [norm_div, Complex.norm_exp, hdenom, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 1 + Real.exp (k * x))]
    have hre_x : (lam * (x : ℂ)).re = lam.re * x := by simp
    rw [hre_x]
    calc
      Real.exp (lam.re * x) / (1 + Real.exp (k * x))
        ≤ Real.exp (lam.re * x) / Real.exp (k * x) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) (by linarith)
      _ = Real.exp ((lam.re - k) * x) := by rw [← Real.exp_sub]; ring_nf

/-- Full-line rectangular contour residue identity for `exp(λ x) / (1 + exp(k x))` on `ℝ`. -/
theorem integral_univ_exp_div_one_add_exp {k : ℝ} (hk : 0 < k) {lam : ℂ}
    (hre₀ : 0 < lam.re) (hre₁ : lam.re < k) :
    (1 - Complex.exp (2 * Real.pi * Complex.I * lam / k)) *
        (∫ x : ℝ, Complex.exp (lam * x) / (1 + Complex.exp ((k : ℂ) * x))) =
      -(2 * Real.pi * Complex.I / k) * Complex.exp (Real.pi * Complex.I * lam / k) := by
  set H : ℝ := 2 * Real.pi / k
  set f : ℝ → ℂ := fun x ↦ Complex.exp (lam * x) / (1 + Complex.exp ((k : ℂ) * x))
  have hH_pos : 0 < H := div_pos (by positivity) hk
  have hf_int : Integrable f := integrable_cexp_div_one_add_cexp hre₀ hre₁
  have htend_Iic : Tendsto (fun ξ : ℝ ↦ ∫ x in Set.Iic ξ, f x) atTop (nhds (∫ x, f x)) := by
    have hsplit : ∀ ξ : ℝ, (∫ x in Set.Iic ξ, f x) = (∫ x, f x) - (∫ x in Set.Ioi ξ, f x) := by
      intro ξ
      have hc := MeasureTheory.integral_add_compl measurableSet_Iic hf_int (s := Set.Iic ξ)
      rw [Set.compl_Iic] at hc
      exact eq_sub_of_add_eq hc
    simp_rw [hsplit]
    simpa using tendsto_const_nhds.sub
      (MeasureTheory.tendsto_integral_Ioi_zero (f := f) (μ := volume) tendsto_id)
  have htend_right : Tendsto (fun ξ : ℝ ↦ ∫ y : ℝ in (0 : ℝ)..H,
      Complex.exp (lam * ((ξ : ℂ) + (y : ℂ) * Complex.I)) /
        (1 + Complex.exp ((k : ℂ) * ((ξ : ℂ) + (y : ℂ) * Complex.I)))) atTop (nhds 0) := by
    have h1mk : 0 < 1 - Real.exp (-k) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    refine squeeze_zero_norm' (a := fun ξ ↦
      Real.exp (|lam.im| * H) / (1 - Real.exp (-k)) * H * Real.exp ((lam.re - k) * ξ)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with ξ hξ
      have hbound : ∀ y ∈ Set.Ioc 0 H,
          ‖Complex.exp (lam * ((ξ : ℂ) + (y : ℂ) * Complex.I)) /
            (1 + Complex.exp ((k : ℂ) * ((ξ : ℂ) + (y : ℂ) * Complex.I)))‖ ≤
            Real.exp (|lam.im| * H) / (1 - Real.exp (-k)) * Real.exp ((lam.re - k) * ξ) := by
        intro y hy
        rw [norm_div, Complex.norm_exp]
        have hnum_re : (lam * ((ξ : ℂ) + (y : ℂ) * Complex.I)).re =
            lam.re * ξ + (-lam.im * y) := by simp; ring
        rw [hnum_re, Real.exp_add]
        have him_le : -lam.im * y ≤ |lam.im| * H := by
          calc
            -lam.im * y ≤ |lam.im| * y :=
              mul_le_mul_of_nonneg_right (neg_le_abs _) hy.1.le
            _ ≤ |lam.im| * H := mul_le_mul_of_nonneg_left hy.2 (abs_nonneg _)
        have hden_ge : Real.exp (k * ξ) * (1 - Real.exp (-k)) ≤
            ‖(1 : ℂ) + Complex.exp ((k : ℂ) * ((ξ : ℂ) + (y : ℂ) * Complex.I))‖ := by
          have htri := norm_sub_norm_le
            (Complex.exp ((k : ℂ) * ((ξ : ℂ) + (y : ℂ) * Complex.I))) (-1 : ℂ)
          simp only [sub_neg_eq_add, add_comm _ (1 : ℂ), norm_neg, norm_one,
            Complex.norm_exp] at htri
          have hk_re : ((k : ℂ) * ((ξ : ℂ) + (y : ℂ) * Complex.I)).re = k * ξ := by simp
          rw [hk_re] at htri
          have hexp_ge : 1 ≤ Real.exp (k * ξ) * Real.exp (-k) := by
            rw [← Real.exp_add, Real.one_le_exp_iff]
            nlinarith
          nlinarith
        have hden_pos : 0 < Real.exp (k * ξ) * (1 - Real.exp (-k)) := by positivity
        calc
          Real.exp (lam.re * ξ) * Real.exp (-lam.im * y) /
              ‖(1 : ℂ) + Complex.exp ((k : ℂ) * ((ξ : ℂ) + (y : ℂ) * Complex.I))‖
            ≤ Real.exp (lam.re * ξ) * Real.exp (|lam.im| * H) /
                (Real.exp (k * ξ) * (1 - Real.exp (-k))) := by
              refine div_le_div₀ (by positivity) ?_ hden_pos hden_ge
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr him_le) (Real.exp_pos _).le
          _ = Real.exp (|lam.im| * H) / (1 - Real.exp (-k)) *
                (Real.exp (lam.re * ξ) / Real.exp (k * ξ)) := by
              field_simp [h1mk.ne']
          _ = Real.exp (|lam.im| * H) / (1 - Real.exp (-k)) *
                Real.exp ((lam.re - k) * ξ) := by rw [← Real.exp_sub]; ring_nf
      have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun y : ℝ ↦ Complex.exp (lam * ((ξ : ℂ) + (y : ℂ) * Complex.I)) /
          (1 + Complex.exp ((k : ℂ) * ((ξ : ℂ) + (y : ℂ) * Complex.I))))
        (C := Real.exp (|lam.im| * H) / (1 - Real.exp (-k)) * Real.exp ((lam.re - k) * ξ))
        (a := 0) (b := H) (by simpa [Set.uIoc_of_le hH_pos.le] using hbound)
      simpa [abs_of_pos hH_pos, mul_assoc, mul_left_comm, mul_comm] using hint_norm
    · have hmul : Tendsto (fun ξ : ℝ ↦ (lam.re - k) * ξ) atTop atBot := by
        have h1 : Tendsto (fun ξ : ℝ ↦ -((k - lam.re) * ξ)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (sub_pos.mpr hre₁))
        refine h1.congr fun ξ ↦ ?_
        ring
      have hexp0 : Tendsto (fun ξ : ℝ ↦ Real.exp ((lam.re - k) * ξ)) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp hmul
      simpa using hexp0.const_mul (Real.exp (|lam.im| * H) / (1 - Real.exp (-k)) * H)
  have htend_lhs :=
    (htend_Iic.const_mul (1 - Complex.exp (2 * Real.pi * Complex.I * lam / k))).add
      (htend_right.const_mul Complex.I)
  have hev : (fun ξ : ℝ ↦
      (1 - Complex.exp (2 * Real.pi * Complex.I * lam / k)) * (∫ x in Set.Iic ξ, f x) +
        Complex.I * (∫ y : ℝ in (0 : ℝ)..H,
          Complex.exp (lam * ((ξ : ℂ) + (y : ℂ) * Complex.I)) /
            (1 + Complex.exp ((k : ℂ) * ((ξ : ℂ) + (y : ℂ) * Complex.I))))) =ᶠ[atTop]
      fun _ ↦ -(2 * Real.pi * Complex.I / k) * Complex.exp (Real.pi * Complex.I * lam / k) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ξ hξ
    exact integral_Iic_exp_div_one_add_exp hk hξ hre₀
  have hlim := tendsto_nhds_unique (htend_lhs.congr' hev) tendsto_const_nhds
  simpa [f, H] using hlim


end Papers.arxiv_1907_07470

end
