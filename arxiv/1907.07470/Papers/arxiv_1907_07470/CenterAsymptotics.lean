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

public import Papers.arxiv_1907_07470.CenterIntegrals

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Center-Case Variation Asymptotics and Quadratic Form (Appendix 6.1)

This module proves the `ξ → +∞` limits of the vertical contour remainders `centerI2` and `centerJ2`
and derives the asymptotic oscillatory expansion and negative-definite binary quadratic form for
`(centerVarP, centerVarQ)` (Appendix 6.1 of `arXiv:1907.07470v2`), proved under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_1907_07470

open MeasureTheory Set Filter

/-- Second component `(u_η(ξ) · δ_η)_2` of the parameter variation in the center case. -/
noncomputable def centerVarP (α β μ ξ dcc ds dh : ℝ) : ℝ :=
  (-(β / α) * centerIC α μ ξ - 2 * β * centerJS α μ ξ) * dcc +
    (-(Real.sqrt (-μ) / α) * (2 + α ^ 2) * centerIC α μ ξ -
      Real.sqrt (-μ) * centerIS α μ ξ) * ds +
    centerIC α μ ξ * dh

/-- Unapplied equation lemma for `centerVarP`. -/
theorem centerVarP_def :
    centerVarP = fun α β μ ξ dcc ds dh ↦
      (-(β / α) * centerIC α μ ξ - 2 * β * centerJS α μ ξ) * dcc +
        (-(Real.sqrt (-μ) / α) * (2 + α ^ 2) * centerIC α μ ξ -
          Real.sqrt (-μ) * centerIS α μ ξ) * ds +
        centerIC α μ ξ * dh := by rfl

/-- Pointwise evaluation of `centerVarP`. -/
@[simp]
theorem centerVarP_apply (α β μ ξ dcc ds dh : ℝ) :
    centerVarP α β μ ξ dcc ds dh =
      (-(β / α) * centerIC α μ ξ - 2 * β * centerJS α μ ξ) * dcc +
        (-(Real.sqrt (-μ) / α) * (2 + α ^ 2) * centerIC α μ ξ -
          Real.sqrt (-μ) * centerIS α μ ξ) * ds +
        centerIC α μ ξ * dh := by rfl

/-- Third component `(u_η(ξ) · δ_η)_3` of the parameter variation in the center case. -/
noncomputable def centerVarQ (α β μ ξ dcc ds dh : ℝ) : ℝ :=
  (-(β / α) * centerIS α μ ξ + 2 * β * centerJC α μ ξ) * dcc +
    (-(Real.sqrt (-μ) / α) * (2 + α ^ 2) * centerIS α μ ξ +
      Real.sqrt (-μ) * centerIC α μ ξ) * ds +
    centerIS α μ ξ * dh

/-- Unapplied equation lemma for `centerVarQ`. -/
theorem centerVarQ_def :
    centerVarQ = fun α β μ ξ dcc ds dh ↦
      (-(β / α) * centerIS α μ ξ + 2 * β * centerJC α μ ξ) * dcc +
        (-(Real.sqrt (-μ) / α) * (2 + α ^ 2) * centerIS α μ ξ +
          Real.sqrt (-μ) * centerIC α μ ξ) * ds +
        centerIS α μ ξ * dh := by rfl

/-- Pointwise evaluation of `centerVarQ`. -/
@[simp]
theorem centerVarQ_apply (α β μ ξ dcc ds dh : ℝ) :
    centerVarQ α β μ ξ dcc ds dh =
      (-(β / α) * centerIS α μ ξ + 2 * β * centerJC α μ ξ) * dcc +
        (-(Real.sqrt (-μ) / α) * (2 + α ^ 2) * centerIS α μ ξ +
          Real.sqrt (-μ) * centerIC α μ ξ) * ds +
        centerIS α μ ξ * dh := by rfl


/-- Complex limit of `centerI2 α μ ξ` as `ξ → +∞`. -/
theorem tendsto_centerI2_atTop {α μ : ℝ} (hα : 0 < α) (hμ : μ < 0) :
    Tendsto (fun ξ ↦ centerI2 α μ ξ) atTop
      (nhds (Complex.I * ((α / (2 * Real.sqrt (-μ)) *
        (1 - Real.exp (-(2 * Real.pi / α))) : ℝ) : ℂ))) := by
  have hH_smu : 0 < Real.sqrt (-μ) := Real.sqrt_pos.mpr (neg_pos.mpr hμ)
  set smu : ℝ := Real.sqrt (-μ)
  have hk : 0 < 2 * smu := by positivity
  set k : ℝ := 2 * smu
  set s0 : ℝ := k / α
  have hs0 : 0 < s0 := by positivity
  set H : ℝ := Real.pi / smu
  have hH : 0 < H := by positivity
  have hbase_int : ∫ y in (0 : ℝ)..H, Complex.I * (Real.exp (-s0 * y) : ℂ) =
      Complex.I * ((α / (2 * smu) * (1 - Real.exp (-(2 * Real.pi / α))) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hftc : ∫ y in (0 : ℝ)..H, (Real.exp (-s0 * y) : ℂ) =
        ((-(1 / s0) * Real.exp (-s0 * H) - -(1 / s0) * Real.exp (-s0 * 0) : ℝ) : ℂ) := by
      have hr : ∫ y in (0 : ℝ)..H, Real.exp (-s0 * y) =
          -(1 / s0) * Real.exp (-s0 * H) - -(1 / s0) * Real.exp (-s0 * 0) := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun y ↦ -(1 / s0) * Real.exp (-s0 * y))
        · intro y _
          have hd := (((hasDerivAt_id' y).const_mul (-s0)).exp).const_mul (-(1 / s0))
          refine hd.congr_deriv ?_
          field_simp [hs0.ne']
        · exact (Real.continuous_exp.comp
            (continuous_const.mul continuous_id)).intervalIntegrable 0 H
      rw [← hr, intervalIntegral.integral_ofReal]
    rw [hftc]
    congr 1
    have hs0H : -s0 * H = -(2 * Real.pi / α) := by
      simp only [s0, H, k]; field_simp [hH_smu.ne', hα.ne']
    rw [hs0H, mul_zero, Real.exp_zero]
    simp only [s0, k]
    field_simp [hα.ne', hH_smu.ne']
    ring
  have hrem_tend : Tendsto (fun ξ : ℝ ↦
      ∫ y in (0 : ℝ)..H,
        (Complex.I * (Real.exp (-s0 * y) : ℂ) /
          (1 + Complex.exp (-(k : ℂ) * ((ξ : ℂ) + Complex.I * (y : ℂ)))) ^ 2 -
        Complex.I * (Real.exp (-s0 * y) : ℂ))) atTop (nhds 0) := by
    have h1mk : 0 < 1 - Real.exp (-k) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    refine squeeze_zero_norm' (a := fun ξ ↦
      3 * H / (1 - Real.exp (-k)) ^ 2 * Real.exp (-k * ξ)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with ξ hξ
      have hbound : ∀ y ∈ Set.Ioc 0 H,
          ‖Complex.I * (Real.exp (-s0 * y) : ℂ) /
              (1 + Complex.exp (-(k : ℂ) * ((ξ : ℂ) + Complex.I * (y : ℂ)))) ^ 2 -
            Complex.I * (Real.exp (-s0 * y) : ℂ)‖ ≤
            3 / (1 - Real.exp (-k)) ^ 2 * Real.exp (-k * ξ) := by
        intro y hy
        set w : ℂ := Complex.exp (-(k : ℂ) * ((ξ : ℂ) + Complex.I * (y : ℂ)))
        have hw_norm : ‖w‖ = Real.exp (-k * ξ) := by
          simp [w, Complex.norm_exp]
        have hw_le1 : ‖w‖ ≤ 1 := by
          rw [hw_norm]; exact Real.exp_le_one_iff.mpr (by nlinarith)
        have h1pw_ne : 1 + w ≠ 0 := one_add_cexp_neg_mul_ne_zero hk (by linarith) y
        have h1pw_ge : 1 - Real.exp (-k) ≤ ‖1 + w‖ := by
          have htri := norm_sub_norm_le (1 : ℂ) (-w)
          simp only [sub_neg_eq_add, norm_one, norm_neg, hw_norm] at htri
          have hexp_le : Real.exp (-k * ξ) ≤ Real.exp (-k) :=
            Real.exp_le_exp.mpr (by nlinarith)
          linarith
        have hdiff_alg : Complex.I * (Real.exp (-s0 * y) : ℂ) / (1 + w) ^ 2 -
            Complex.I * (Real.exp (-s0 * y) : ℂ) =
            Complex.I * (Real.exp (-s0 * y) : ℂ) * (-(2 * w + w ^ 2)) / (1 + w) ^ 2 := by
          field_simp [h1pw_ne]
          ring
        rw [hdiff_alg, norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          norm_neg, norm_pow]
        have hexp_y : Real.exp (-s0 * y) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hy.1])
        have hnum_le : ‖2 * w + w ^ 2‖ ≤ 3 * Real.exp (-k * ξ) := by
          calc
            ‖2 * w + w ^ 2‖ ≤ ‖2 * w‖ + ‖w ^ 2‖ := norm_add_le _ _
            _ = 2 * ‖w‖ + ‖w‖ * ‖w‖ := by simp [sq]
            _ ≤ 2 * ‖w‖ + 1 * ‖w‖ := by nlinarith [norm_nonneg w]
            _ = 3 * Real.exp (-k * ξ) := by rw [hw_norm]; ring
        have hden_sq : (1 - Real.exp (-k)) ^ 2 ≤ ‖1 + w‖ ^ 2 :=
          pow_le_pow_left₀ h1mk.le h1pw_ge 2
        calc
          Real.exp (-s0 * y) * ‖2 * w + w ^ 2‖ / ‖1 + w‖ ^ 2
            ≤ 1 * (3 * Real.exp (-k * ξ)) / (1 - Real.exp (-k)) ^ 2 := by
              refine div_le_div₀ (by positivity) ?_ (sq_pos_of_pos h1mk) hden_sq
              exact mul_le_mul hexp_y hnum_le (norm_nonneg _) zero_le_one
          _ = 3 / (1 - Real.exp (-k)) ^ 2 * Real.exp (-k * ξ) := by ring
      have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun y : ℝ ↦ Complex.I * (Real.exp (-s0 * y) : ℂ) /
          (1 + Complex.exp (-(k : ℂ) * ((ξ : ℂ) + Complex.I * (y : ℂ)))) ^ 2 -
          Complex.I * (Real.exp (-s0 * y) : ℂ))
        (C := 3 / (1 - Real.exp (-k)) ^ 2 * Real.exp (-k * ξ))
        (a := 0) (b := H) (by simpa [Set.uIoc_of_le hH.le] using hbound)
      rw [sub_zero, abs_of_pos hH] at hint_norm
      exact hint_norm.trans_eq (by ring)
    · have hmul : Tendsto (fun ξ : ℝ ↦ -k * ξ) atTop atBot := by
        have h1 : Tendsto (fun ξ : ℝ ↦ -(k * ξ)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hk)
        exact h1.congr fun ξ ↦ by ring
      simpa using (Real.tendsto_exp_atBot.comp hmul).const_mul
        (3 * H / (1 - Real.exp (-k)) ^ 2)
  have hint_tend : Tendsto (fun ξ : ℝ ↦
      ∫ y in (0 : ℝ)..H, Complex.I * (Real.exp (-s0 * y) : ℂ) /
        (1 + Complex.exp (-(k : ℂ) * ((ξ : ℂ) + Complex.I * (y : ℂ)))) ^ 2) atTop
      (nhds (Complex.I * ((α / (2 * smu) *
        (1 - Real.exp (-(2 * Real.pi / α))) : ℝ) : ℂ))) := by
    have hev : (fun ξ : ℝ ↦
        ∫ y in (0 : ℝ)..H, Complex.I * (Real.exp (-s0 * y) : ℂ) /
          (1 + Complex.exp (-(k : ℂ) * ((ξ : ℂ) + Complex.I * (y : ℂ)))) ^ 2) =ᶠ[atTop]
        fun ξ : ℝ ↦
          (∫ y in (0 : ℝ)..H,
            (Complex.I * (Real.exp (-s0 * y) : ℂ) /
              (1 + Complex.exp (-(k : ℂ) * ((ξ : ℂ) + Complex.I * (y : ℂ)))) ^ 2 -
            Complex.I * (Real.exp (-s0 * y) : ℂ))) +
          (∫ y in (0 : ℝ)..H, Complex.I * (Real.exp (-s0 * y) : ℂ)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ξ hξ
      have h1 : IntervalIntegrable (fun y : ℝ ↦
          Complex.I * (Real.exp (-s0 * y) : ℂ) /
            (1 + Complex.exp (-(k : ℂ) * ((ξ : ℂ) + Complex.I * (y : ℂ)))) ^ 2) volume 0 H := by
        refine Continuous.intervalIntegrable ?_ 0 H
        have hEc : Continuous fun y : ℝ ↦
            Complex.exp (-(k : ℂ) * ((ξ : ℂ) + Complex.I * (y : ℂ))) :=
          Complex.continuous_exp.comp (continuous_const.mul (continuous_const.add
            (continuous_const.mul Complex.continuous_ofReal)))
        exact (continuous_const.mul (Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).div
          ((continuous_const.add hEc).pow 2)
          fun y ↦ pow_ne_zero 2 (one_add_cexp_neg_mul_ne_zero hk hξ y)
      have h2 : IntervalIntegrable
          (fun y : ℝ ↦ Complex.I * (Real.exp (-s0 * y) : ℂ)) volume 0 H :=
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 H
      rw [intervalIntegral.integral_sub h1 h2, sub_add_cancel]
    rw [← hbase_int]
    simpa [zero_add] using (hrem_tend.add tendsto_const_nhds).congr' hev.symm
  have hpref : Tendsto (fun ξ : ℝ ↦ (((1 + Real.exp (-k * ξ)) ^ 2 : ℝ) : ℂ)) atTop (nhds 1) := by
    have hmul : Tendsto (fun ξ : ℝ ↦ -k * ξ) atTop atBot := by
      have h1 : Tendsto (fun ξ : ℝ ↦ -(k * ξ)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hk)
      exact h1.congr fun ξ ↦ by ring
    have hr : Tendsto (fun ξ : ℝ ↦ (1 + Real.exp (-k * ξ)) ^ 2) atTop (nhds ((1 + 0) ^ 2)) :=
      ((tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp hmul)).pow 2)
    rw [add_zero, one_pow] at hr
    have hc : Tendsto (fun ξ : ℝ ↦ (((1 + Real.exp (-k * ξ)) ^ 2 : ℝ) : ℂ)) atTop
        (nhds ((1 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 1).comp hr
    simpa only [Complex.ofReal_one] using hc
  have hprod := hpref.mul hint_tend
  rw [one_mul] at hprod
  refine hprod.congr fun ξ ↦ ?_
  rw [centerI2_apply]
  dsimp only [k, smu, s0, H]
  have hkξ : -(2 * Real.sqrt (-μ)) * ξ = -2 * Real.sqrt (-μ) * ξ := by ring
  rw [hkξ]
  congr 1
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  have hkC : -((2 * Real.sqrt (-μ) : ℝ) : ℂ) = -2 * (Real.sqrt (-μ) : ℂ) := by push_cast; ring
  rw [hkC]

/-- Limit of `(centerI2 α μ ξ).re` as `ξ → +∞`. -/
theorem tendsto_centerI2_re_atTop {α μ : ℝ} (hα : 0 < α) (hμ : μ < 0) :
    Tendsto (fun ξ ↦ (centerI2 α μ ξ).re) atTop (nhds 0) := by
  have h := (Complex.continuous_re.tendsto _).comp (tendsto_centerI2_atTop hα hμ)
  simpa only [Function.comp_def, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_self] using h

/-- Limit of `(centerI2 α μ ξ).im` as `ξ → +∞`. -/
theorem tendsto_centerI2_im_atTop {α μ : ℝ} (hα : 0 < α) (hμ : μ < 0) :
    Tendsto (fun ξ ↦ (centerI2 α μ ξ).im) atTop
      (nhds (α / (2 * Real.sqrt (-μ)) * (1 - Real.exp (-(2 * Real.pi / α))))) := by
  have h := (Complex.continuous_im.tendsto _).comp (tendsto_centerI2_atTop hα hμ)
  simpa only [Function.comp_def, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add] using h

/-- Limit of `centerJ2 α μ ξ` as `ξ → +∞`. -/
theorem tendsto_centerJ2_atTop {α μ : ℝ} (hα : 0 < α) (hμ : μ < 0) :
    Tendsto (fun ξ ↦ centerJ2 α μ ξ) atTop (nhds 0) := by
  have hev : (fun ξ : ℝ ↦
      -(((1 - Real.exp (-(2 * Real.pi / α))) / (4 * Real.sqrt (-μ)) : ℝ) : ℂ) -
        (Complex.I / (2 * (α : ℂ))) * centerI2 α μ ξ) =ᶠ[atTop]
      fun ξ ↦ centerJ2 α μ ξ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ξ hξ
    exact (centerJ2_eq_sub_centerI2 hα hμ hξ).symm
  have ht := (tendsto_const_nhds (x := -(((1 - Real.exp (-(2 * Real.pi / α))) /
      (4 * Real.sqrt (-μ)) : ℝ) : ℂ))).sub
    ((tendsto_centerI2_atTop hα hμ).const_mul (Complex.I / (2 * (α : ℂ))))
  have hlim0 :
      -(((1 - Real.exp (-(2 * Real.pi / α))) / (4 * Real.sqrt (-μ)) : ℝ) : ℂ) -
        (Complex.I / (2 * (α : ℂ))) *
          (Complex.I * ((α / (2 * Real.sqrt (-μ)) *
            (1 - Real.exp (-(2 * Real.pi / α))) : ℝ) : ℂ)) = 0 := by
    have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    have hsmu : 0 < Real.sqrt (-μ) := Real.sqrt_pos.mpr (neg_pos.mpr hμ)
    have hsmuC : (Real.sqrt (-μ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsmu.ne'
    push_cast
    field_simp [hαC, hsmuC]
    ring_nf; simp only [Complex.I_sq]; ring
  rw [hlim0] at ht
  exact ht.congr' hev

private lemma tendsto_exp_sq_sub_one_mul_bdd {k : ℝ} (hk : 0 < k) {g : ℝ → ℝ}
    (hg : ∀ ξ, |g ξ| ≤ 1) :
    Tendsto (fun ξ ↦ ((1 + Real.exp (-k * ξ)) ^ 2 - 1) * g ξ) atTop (nhds 0) := by
  have hmul : Tendsto (fun ξ : ℝ ↦ -k * ξ) atTop atBot := by
    have h1 : Tendsto (fun ξ : ℝ ↦ -(k * ξ)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hk)
    exact h1.congr fun ξ ↦ by ring
  have hexp : Tendsto (fun ξ : ℝ ↦ |(1 + Real.exp (-k * ξ)) ^ 2 - 1|) atTop (nhds 0) := by
    have h1 : Tendsto (fun ξ : ℝ ↦ (1 + Real.exp (-k * ξ)) ^ 2 - 1) atTop (nhds 0) := by
      have h0 := (((tendsto_const_nhds (x := (1 : ℝ))).add
        (Real.tendsto_exp_atBot.comp hmul)).pow 2).sub_const 1
      rwa [add_zero, one_pow, sub_self] at h0
    simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto 0).comp h1
  refine squeeze_zero_norm (a := fun ξ ↦ |(1 + Real.exp (-k * ξ)) ^ 2 - 1|) (fun ξ ↦ ?_) hexp
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hg ξ)

/-- Asymptotic oscillatory expansion of `centerVarP` as `ξ → +∞`. -/
theorem tendsto_centerVarP_sub_osc_atTop {α β μ : ℝ} (hα : 0 < α) (hμ : μ < 0)
    (dcc ds dh : ℝ) :
    Tendsto (fun ξ ↦
      centerVarP α β μ ξ dcc ds dh - (α / 2 * ds) -
        (Real.pi / centerRho α) *
          ((-dh / (α * Real.sqrt (-μ)) + 2 / α ^ 2 * ds) *
              Real.cos (-(2 * Real.sqrt (-μ) / α) * ξ) +
            (-dh / Real.sqrt (-μ) + (3 + α ^ 2) / α * ds) *
              Real.sin (-(2 * Real.sqrt (-μ) / α) * ξ))) atTop (nhds 0) := by
  set smu : ℝ := Real.sqrt (-μ)
  have hsmu : 0 < smu := Real.sqrt_pos.mpr (neg_pos.mpr hμ)
  let k : ℝ := 2 * smu
  have hk : 0 < k := by positivity
  have h1m_pos : 0 < 1 - Real.exp (-(2 * Real.pi / α)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [show 0 < 2 * Real.pi / α by positivity]))
  have hrho : centerRho α ≠ 0 := centerRho_ne_zero hα
  set A : ℝ := (Real.pi / centerRho α) * (-dh / (α * smu) + 2 / α ^ 2 * ds)
  set B : ℝ := (Real.pi / centerRho α) * (-dh / smu + (3 + α ^ 2) / α * ds)
  have hev : (fun ξ : ℝ ↦
      A * (((1 + Real.exp (-k * ξ)) ^ 2 - 1) * Real.cos (-(2 * smu / α) * ξ)) +
      B * (((1 + Real.exp (-k * ξ)) ^ 2 - 1) * Real.sin (-(2 * smu / α) * ξ)) +
      ((smu / α * (2 + α ^ 2) * ds - dh) / (1 - Real.exp (-(2 * Real.pi / α)))) *
        (centerI2 α μ ξ).re +
      (smu * ds / (1 - Real.exp (-(2 * Real.pi / α)))) *
        ((centerI2 α μ ξ).im -
          α / (2 * smu) * (1 - Real.exp (-(2 * Real.pi / α))))) =ᶠ[atTop]
      fun ξ ↦
        centerVarP α β μ ξ dcc ds dh - (α / 2 * ds) -
          (Real.pi / centerRho α) *
            ((-dh / (α * smu) + 2 / α ^ 2 * ds) * Real.cos (-(2 * smu / α) * ξ) +
              (-dh / smu + (3 + α ^ 2) / α * ds) * Real.sin (-(2 * smu / α) * ξ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ξ hξ
    rw [centerVarP_apply, centerJS_eq_neg_centerIC hα hμ ξ,
      centerIC_eq hα hμ hξ, centerIS_eq hα hμ hξ]
    have hkξ : -k * ξ = -2 * Real.sqrt (-μ) * ξ := by dsimp [k, smu]; ring
    rw [hkξ]
    dsimp only [A, B, smu]
    have hsmu0 : Real.sqrt (-μ) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hμ)).ne'
    set E2pi : ℝ := Real.exp (-(2 * Real.pi / α))
    have h1m0 : 1 - E2pi ≠ 0 := h1m_pos.ne'
    field_simp [hα.ne', hsmu0, hrho, h1m0]
    ring
  have ht1 := (tendsto_exp_sq_sub_one_mul_bdd hk
    (fun ξ ↦ Real.abs_cos_le_one (-(2 * smu / α) * ξ))).const_mul A
  have ht2 := (tendsto_exp_sq_sub_one_mul_bdd hk
    (fun ξ ↦ Real.abs_sin_le_one (-(2 * smu / α) * ξ))).const_mul B
  have ht3 := (tendsto_centerI2_re_atTop hα hμ).const_mul
    ((smu / α * (2 + α ^ 2) * ds - dh) / (1 - Real.exp (-(2 * Real.pi / α))))
  have ht4 := ((tendsto_centerI2_im_atTop hα hμ).sub_const
    (α / (2 * Real.sqrt (-μ)) * (1 - Real.exp (-(2 * Real.pi / α))))).const_mul
    (smu * ds / (1 - Real.exp (-(2 * Real.pi / α))))
  have hsum := ((ht1.add ht2).add ht3).add ht4
  simp only [mul_zero, add_zero, sub_self] at hsum
  exact hsum.congr' hev

/-- Asymptotic oscillatory expansion of `centerVarQ` as `ξ → +∞`. -/
theorem tendsto_centerVarQ_sub_osc_atTop {α β μ : ℝ} (hα : 0 < α) (hμ : μ < 0)
    (dcc ds dh : ℝ) :
    Tendsto (fun ξ ↦
      centerVarQ α β μ ξ dcc ds dh -
        (β / (2 * Real.sqrt (-μ)) * dcc + (2 + α ^ 2) / 2 * ds -
          α / (2 * Real.sqrt (-μ)) * dh) -
        (Real.pi / centerRho α) *
          ((dh / Real.sqrt (-μ) - (3 + α ^ 2) / α * ds) *
              Real.cos (-(2 * Real.sqrt (-μ) / α) * ξ) +
            (-dh / (α * Real.sqrt (-μ)) + 2 / α ^ 2 * ds) *
              Real.sin (-(2 * Real.sqrt (-μ) / α) * ξ))) atTop (nhds 0) := by
  set smu : ℝ := Real.sqrt (-μ)
  have hsmu : 0 < smu := Real.sqrt_pos.mpr (neg_pos.mpr hμ)
  let k : ℝ := 2 * smu
  have hk : 0 < k := by positivity
  have h1m_pos : 0 < 1 - Real.exp (-(2 * Real.pi / α)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [show 0 < 2 * Real.pi / α by positivity]))
  have hrho : centerRho α ≠ 0 := centerRho_ne_zero hα
  set C : ℝ := (Real.pi / centerRho α) * (dh / smu - (3 + α ^ 2) / α * ds)
  set A : ℝ := (Real.pi / centerRho α) * (-dh / (α * smu) + 2 / α ^ 2 * ds)
  have hev : (fun ξ : ℝ ↦
      C * (((1 + Real.exp (-k * ξ)) ^ 2 - 1) * Real.cos (-(2 * smu / α) * ξ)) +
      A * (((1 + Real.exp (-k * ξ)) ^ 2 - 1) * Real.sin (-(2 * smu / α) * ξ)) +
      (-(smu * ds) / (1 - Real.exp (-(2 * Real.pi / α)))) * (centerI2 α μ ξ).re +
      ((smu / α * (2 + α ^ 2) * ds - dh) / (1 - Real.exp (-(2 * Real.pi / α)))) *
        ((centerI2 α μ ξ).im -
          α / (2 * smu) * (1 - Real.exp (-(2 * Real.pi / α))))) =ᶠ[atTop]
      fun ξ ↦
        centerVarQ α β μ ξ dcc ds dh -
          (β / (2 * smu) * dcc + (2 + α ^ 2) / 2 * ds - α / (2 * smu) * dh) -
          (Real.pi / centerRho α) *
            ((dh / smu - (3 + α ^ 2) / α * ds) * Real.cos (-(2 * smu / α) * ξ) +
              (-dh / (α * smu) + 2 / α ^ 2 * ds) * Real.sin (-(2 * smu / α) * ξ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ξ hξ
    rw [centerVarQ_apply, centerJC_eq_add_centerIS hα hμ ξ,
      centerIC_eq hα hμ hξ, centerIS_eq hα hμ hξ]
    have hkξ : -k * ξ = -2 * Real.sqrt (-μ) * ξ := by dsimp [k, smu]; ring
    rw [hkξ]
    dsimp only [C, A, smu]
    have hsmu0 : Real.sqrt (-μ) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hμ)).ne'
    set E2pi : ℝ := Real.exp (-(2 * Real.pi / α))
    have h1m0 : 1 - E2pi ≠ 0 := h1m_pos.ne'
    field_simp [hα.ne', hsmu0, hrho, h1m0]
    ring
  have ht1 := (tendsto_exp_sq_sub_one_mul_bdd hk
    (fun ξ ↦ Real.abs_cos_le_one (-(2 * smu / α) * ξ))).const_mul C
  have ht2 := (tendsto_exp_sq_sub_one_mul_bdd hk
    (fun ξ ↦ Real.abs_sin_le_one (-(2 * smu / α) * ξ))).const_mul A
  have ht3 := (tendsto_centerI2_re_atTop hα hμ).const_mul
    (-(smu * ds) / (1 - Real.exp (-(2 * Real.pi / α))))
  have ht4 := ((tendsto_centerI2_im_atTop hα hμ).sub_const
    (α / (2 * Real.sqrt (-μ)) * (1 - Real.exp (-(2 * Real.pi / α))))).const_mul
    ((smu / α * (2 + α ^ 2) * ds - dh) / (1 - Real.exp (-(2 * Real.pi / α))))
  have hsum := ((ht1.add ht2).add ht3).add ht4
  simp only [mul_zero, add_zero, sub_self] at hsum
  exact hsum.congr' hev

/-- Combined asymptotic oscillatory expansion of `(centerVarP, centerVarQ)` as `ξ → +∞`. -/
theorem tendsto_centerVar_sub_osc_atTop {α β μ : ℝ} (hα : 0 < α) (hμ : μ < 0)
    (dcc ds dh : ℝ) :
    Tendsto (fun ξ ↦
      centerVarP α β μ ξ dcc ds dh - (α / 2 * ds) -
        (Real.pi / centerRho α) *
          ((-dh / (α * Real.sqrt (-μ)) + 2 / α ^ 2 * ds) *
              Real.cos (-(2 * Real.sqrt (-μ) / α) * ξ) +
            (-dh / Real.sqrt (-μ) + (3 + α ^ 2) / α * ds) *
              Real.sin (-(2 * Real.sqrt (-μ) / α) * ξ))) atTop (nhds 0) ∧
    Tendsto (fun ξ ↦
      centerVarQ α β μ ξ dcc ds dh -
        (β / (2 * Real.sqrt (-μ)) * dcc + (2 + α ^ 2) / 2 * ds -
          α / (2 * Real.sqrt (-μ)) * dh) -
        (Real.pi / centerRho α) *
          ((dh / Real.sqrt (-μ) - (3 + α ^ 2) / α * ds) *
              Real.cos (-(2 * Real.sqrt (-μ) / α) * ξ) +
            (-dh / (α * Real.sqrt (-μ)) + 2 / α ^ 2 * ds) *
              Real.sin (-(2 * Real.sqrt (-μ) / α) * ξ))) atTop (nhds 0) :=
  ⟨tendsto_centerVarP_sub_osc_atTop hα hμ dcc ds dh,
    tendsto_centerVarQ_sub_osc_atTop hα hμ dcc ds dh⟩

/-- Quadratic asymptotic limit of the center-case variation around the perturbed equilibrium
derivative as `ξ → +∞`, yielding the negative-definite binary quadratic form in `(ds, dh)`. -/
theorem tendsto_centerVar_sub_equilDeriv_sq_atTop {α β μ : ℝ} (hα : 0 < α) (hμ : μ < 0)
    (dcc ds dh : ℝ) :
    Tendsto (fun ξ ↦
      -(α / Real.sqrt (-μ)) *
        ((centerVarP α β μ ξ dcc ds dh - (α / 2 * ds)) ^ 2 +
          (centerVarQ α β μ ξ dcc ds dh -
            (β / (2 * Real.sqrt (-μ)) * dcc + (2 + α ^ 2) / 2 * ds -
              α / (2 * Real.sqrt (-μ)) * dh)) ^ 2)) atTop
      (nhds (-(1 + α ^ 2) ^ 2 * (4 + α ^ 2) * Real.pi ^ 2 /
          (α ^ 3 * centerRho α ^ 2 * Real.sqrt (-μ)) * ds ^ 2 -
        2 * (1 + α ^ 2) * (2 + α ^ 2) * Real.pi ^ 2 /
          (α ^ 2 * centerRho α ^ 2 * μ) * ds * dh +
        (1 + α ^ 2) * Real.pi ^ 2 /
          (α * centerRho α ^ 2 * μ * Real.sqrt (-μ)) * dh ^ 2)) := by
  set smu : ℝ := Real.sqrt (-μ)
  have hsmu : 0 < smu := Real.sqrt_pos.mpr (neg_pos.mpr hμ)
  have hsmu_sq : smu ^ 2 = -μ := Real.sq_sqrt (by linarith)
  set A : ℝ := (Real.pi / centerRho α) * (-dh / (α * smu) + 2 / α ^ 2 * ds)
  set B : ℝ := (Real.pi / centerRho α) * (-dh / smu + (3 + α ^ 2) / α * ds)
  set oscP : ℝ → ℝ := fun ξ ↦
    A * Real.cos (-(2 * smu / α) * ξ) + B * Real.sin (-(2 * smu / α) * ξ)
  set oscQ : ℝ → ℝ := fun ξ ↦
    -B * Real.cos (-(2 * smu / α) * ξ) + A * Real.sin (-(2 * smu / α) * ξ)
  set errP : ℝ → ℝ := fun ξ ↦ centerVarP α β μ ξ dcc ds dh - (α / 2 * ds) - oscP ξ
  set errQ : ℝ → ℝ := fun ξ ↦
    centerVarQ α β μ ξ dcc ds dh -
      (β / (2 * smu) * dcc + (2 + α ^ 2) / 2 * ds - α / (2 * smu) * dh) - oscQ ξ
  have herrP : Tendsto errP atTop (nhds 0) := by
    refine (tendsto_centerVarP_sub_osc_atTop (β := β) hα hμ dcc ds dh).congr fun ξ ↦ ?_
    simp only [errP, oscP, A, B, smu]; ring
  have herrQ : Tendsto errQ atTop (nhds 0) := by
    refine (tendsto_centerVarQ_sub_osc_atTop (β := β) hα hμ dcc ds dh).congr fun ξ ↦ ?_
    simp only [errQ, oscQ, A, B, smu]; ring
  have hoscP_mul : Tendsto (fun ξ ↦ errP ξ * (2 * oscP ξ + errP ξ)) atTop (nhds 0) := by
    have hb : ∀ ξ, |2 * oscP ξ| ≤ 2 * (|A| + |B|) := by
      intro ξ
      rw [abs_mul, abs_of_pos two_pos]
      refine mul_le_mul_of_nonneg_left ?_ two_pos.le
      calc
        |A * Real.cos (-(2 * smu / α) * ξ) + B * Real.sin (-(2 * smu / α) * ξ)|
          ≤ |A * Real.cos (-(2 * smu / α) * ξ)| + |B * Real.sin (-(2 * smu / α) * ξ)| :=
            abs_add_le _ _
        _ ≤ |A| * 1 + |B| * 1 := by
            gcongr
            · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
            · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
        _ = |A| + |B| := by ring
    have ht1 : Tendsto (fun ξ ↦ errP ξ * (2 * oscP ξ)) atTop (nhds 0) := by
      refine squeeze_zero_norm (a := fun ξ ↦ |errP ξ| * (2 * (|A| + |B|))) (fun ξ ↦ ?_) ?_
      · rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hb ξ) (abs_nonneg _)
      · simpa using (continuous_abs.continuousAt.tendsto.comp herrP).mul_const (2 * (|A| + |B|))
    simpa [mul_add] using ht1.add (herrP.mul herrP)
  have hoscQ_mul : Tendsto (fun ξ ↦ errQ ξ * (2 * oscQ ξ + errQ ξ)) atTop (nhds 0) := by
    have hb : ∀ ξ, |2 * oscQ ξ| ≤ 2 * (|B| + |A|) := by
      intro ξ
      rw [abs_mul, abs_of_pos two_pos]
      refine mul_le_mul_of_nonneg_left ?_ two_pos.le
      calc
        |-B * Real.cos (-(2 * smu / α) * ξ) + A * Real.sin (-(2 * smu / α) * ξ)|
          ≤ |-B * Real.cos (-(2 * smu / α) * ξ)| + |A * Real.sin (-(2 * smu / α) * ξ)| :=
            abs_add_le _ _
        _ ≤ |B| * 1 + |A| * 1 := by
            gcongr
            · rw [abs_mul, abs_neg]
              exact mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
            · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
        _ = |B| + |A| := by ring
    have ht1 : Tendsto (fun ξ ↦ errQ ξ * (2 * oscQ ξ)) atTop (nhds 0) := by
      refine squeeze_zero_norm (a := fun ξ ↦ |errQ ξ| * (2 * (|B| + |A|))) (fun ξ ↦ ?_) ?_
      · rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hb ξ) (abs_nonneg _)
      · simpa using (continuous_abs.continuousAt.tendsto.comp herrQ).mul_const (2 * (|B| + |A|))
    simpa [mul_add] using ht1.add (herrQ.mul herrQ)
  have hident : ∀ ξ : ℝ,
      (centerVarP α β μ ξ dcc ds dh - (α / 2 * ds)) ^ 2 +
        (centerVarQ α β μ ξ dcc ds dh -
          (β / (2 * smu) * dcc + (2 + α ^ 2) / 2 * ds - α / (2 * smu) * dh)) ^ 2 =
      (A ^ 2 + B ^ 2) + errP ξ * (2 * oscP ξ + errP ξ) + errQ ξ * (2 * oscQ ξ + errQ ξ) := by
    intro ξ
    have hp : centerVarP α β μ ξ dcc ds dh - (α / 2 * ds) = oscP ξ + errP ξ := by
      simp [errP]
    have hq : centerVarQ α β μ ξ dcc ds dh -
        (β / (2 * smu) * dcc + (2 + α ^ 2) / 2 * ds - α / (2 * smu) * dh) = oscQ ξ + errQ ξ := by
      simp [errQ]
    rw [hp, hq]
    have hcs := Real.cos_sq_add_sin_sq (-(2 * smu / α) * ξ)
    simp only [oscP, oscQ]
    linear_combination (A ^ 2 + B ^ 2) * hcs
  have hsq_tend : Tendsto (fun ξ ↦
      -(α / smu) * ((centerVarP α β μ ξ dcc ds dh - (α / 2 * ds)) ^ 2 +
        (centerVarQ α β μ ξ dcc ds dh -
          (β / (2 * smu) * dcc + (2 + α ^ 2) / 2 * ds - α / (2 * smu) * dh)) ^ 2))
      atTop (nhds (-(α / smu) * (A ^ 2 + B ^ 2))) := by
    simp_rw [hident]
    simpa using ((tendsto_const_nhds.add hoscP_mul).add hoscQ_mul).const_mul (-(α / smu))
  have htarget_eq : -(α / smu) * (A ^ 2 + B ^ 2) =
      -(1 + α ^ 2) ^ 2 * (4 + α ^ 2) * Real.pi ^ 2 /
          (α ^ 3 * centerRho α ^ 2 * smu) * ds ^ 2 -
        2 * (1 + α ^ 2) * (2 + α ^ 2) * Real.pi ^ 2 /
          (α ^ 2 * centerRho α ^ 2 * μ) * ds * dh +
        (1 + α ^ 2) * Real.pi ^ 2 /
          (α * centerRho α ^ 2 * μ * smu) * dh ^ 2 := by
    have hrho : centerRho α ≠ 0 := centerRho_ne_zero hα
    simp only [A, B]
    field_simp [hα.ne', hsmu.ne', hrho, hμ.ne]
    have hμ_eq : μ = -smu ^ 2 := by linarith
    rw [hμ_eq]
    ring
  rwa [htarget_eq] at hsq_tend

end Papers.arxiv_1907_07470

end
