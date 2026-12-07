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

public import Papers.arxiv_1907_07470.ContourBase

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Center-Case Contour Integrals and Quadratic Asymptotics (Appendix 6.1)

This module evaluates the center-case variation integrals `centerIC`, `centerIS`, `centerJC`, and
`centerJS` via integration by parts and rectangular contour residues (`ContourBase`), proves the
asymptotic limits of the vertical-segment remainders `centerI2` and `centerJ2`, and derives the
oscillatory and quadratic-form asymptotics of `(centerVarP, centerVarQ)` as `ξ → +∞` (Appendix 6.1
of `arXiv:1907.07470v2`), proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1907_07470

open MeasureTheory Set Filter

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ (f t : ℂ)) (f' : ℂ) x :=
  (Complex.ofRealCLM.hasFDerivAt).comp_hasDerivAt x hf

/-- Cosine variation integral `I_C(ξ)` on `(-∞, ξ]` in the center case. -/
noncomputable def centerIC (α μ ξ : ℝ) : ℝ :=
  ∫ τ in Set.Iic ξ,
    (1 + Real.exp (-2 * Real.sqrt (-μ) * ξ)) ^ 2 /
      (1 + Real.exp (-2 * Real.sqrt (-μ) * τ)) ^ 2 *
      Real.cos (-(2 * Real.sqrt (-μ) / α) * (ξ - τ))

/-- Unapplied equation lemma for `centerIC`. -/
theorem centerIC_def :
    centerIC = fun α μ ξ ↦
      ∫ τ in Set.Iic ξ,
        (1 + Real.exp (-2 * Real.sqrt (-μ) * ξ)) ^ 2 /
          (1 + Real.exp (-2 * Real.sqrt (-μ) * τ)) ^ 2 *
          Real.cos (-(2 * Real.sqrt (-μ) / α) * (ξ - τ)) := by rfl

/-- Pointwise evaluation of `centerIC`. -/
@[simp]
theorem centerIC_apply (α μ ξ : ℝ) :
    centerIC α μ ξ =
      ∫ τ in Set.Iic ξ,
        (1 + Real.exp (-2 * Real.sqrt (-μ) * ξ)) ^ 2 /
          (1 + Real.exp (-2 * Real.sqrt (-μ) * τ)) ^ 2 *
          Real.cos (-(2 * Real.sqrt (-μ) / α) * (ξ - τ)) := by rfl

/-- Sine variation integral `I_S(ξ)` on `(-∞, ξ]` in the center case. -/
noncomputable def centerIS (α μ ξ : ℝ) : ℝ :=
  ∫ τ in Set.Iic ξ,
    (1 + Real.exp (-2 * Real.sqrt (-μ) * ξ)) ^ 2 /
      (1 + Real.exp (-2 * Real.sqrt (-μ) * τ)) ^ 2 *
      Real.sin (-(2 * Real.sqrt (-μ) / α) * (ξ - τ))

/-- Unapplied equation lemma for `centerIS`. -/
theorem centerIS_def :
    centerIS = fun α μ ξ ↦
      ∫ τ in Set.Iic ξ,
        (1 + Real.exp (-2 * Real.sqrt (-μ) * ξ)) ^ 2 /
          (1 + Real.exp (-2 * Real.sqrt (-μ) * τ)) ^ 2 *
          Real.sin (-(2 * Real.sqrt (-μ) / α) * (ξ - τ)) := by rfl

/-- Pointwise evaluation of `centerIS`. -/
@[simp]
theorem centerIS_apply (α μ ξ : ℝ) :
    centerIS α μ ξ =
      ∫ τ in Set.Iic ξ,
        (1 + Real.exp (-2 * Real.sqrt (-μ) * ξ)) ^ 2 /
          (1 + Real.exp (-2 * Real.sqrt (-μ) * τ)) ^ 2 *
          Real.sin (-(2 * Real.sqrt (-μ) / α) * (ξ - τ)) := by rfl

/-- Cubic-denominator cosine variation integral `J_C(ξ)` on `(-∞, ξ]` in the center case. -/
noncomputable def centerJC (α μ ξ : ℝ) : ℝ :=
  ∫ τ in Set.Iic ξ,
    Real.exp (-2 * Real.sqrt (-μ) * τ) * (1 + Real.exp (-2 * Real.sqrt (-μ) * ξ)) ^ 2 /
      (1 + Real.exp (-2 * Real.sqrt (-μ) * τ)) ^ 3 *
      Real.cos (-(2 * Real.sqrt (-μ) / α) * (ξ - τ))

/-- Unapplied equation lemma for `centerJC`. -/
theorem centerJC_def :
    centerJC = fun α μ ξ ↦
      ∫ τ in Set.Iic ξ,
        Real.exp (-2 * Real.sqrt (-μ) * τ) * (1 + Real.exp (-2 * Real.sqrt (-μ) * ξ)) ^ 2 /
          (1 + Real.exp (-2 * Real.sqrt (-μ) * τ)) ^ 3 *
          Real.cos (-(2 * Real.sqrt (-μ) / α) * (ξ - τ)) := by rfl

/-- Pointwise evaluation of `centerJC`. -/
@[simp]
theorem centerJC_apply (α μ ξ : ℝ) :
    centerJC α μ ξ =
      ∫ τ in Set.Iic ξ,
        Real.exp (-2 * Real.sqrt (-μ) * τ) * (1 + Real.exp (-2 * Real.sqrt (-μ) * ξ)) ^ 2 /
          (1 + Real.exp (-2 * Real.sqrt (-μ) * τ)) ^ 3 *
          Real.cos (-(2 * Real.sqrt (-μ) / α) * (ξ - τ)) := by rfl

/-- Cubic-denominator sine variation integral `J_S(ξ)` on `(-∞, ξ]` in the center case. -/
noncomputable def centerJS (α μ ξ : ℝ) : ℝ :=
  ∫ τ in Set.Iic ξ,
    Real.exp (-2 * Real.sqrt (-μ) * τ) * (1 + Real.exp (-2 * Real.sqrt (-μ) * ξ)) ^ 2 /
      (1 + Real.exp (-2 * Real.sqrt (-μ) * τ)) ^ 3 *
      Real.sin (-(2 * Real.sqrt (-μ) / α) * (ξ - τ))

/-- Unapplied equation lemma for `centerJS`. -/
theorem centerJS_def :
    centerJS = fun α μ ξ ↦
      ∫ τ in Set.Iic ξ,
        Real.exp (-2 * Real.sqrt (-μ) * τ) * (1 + Real.exp (-2 * Real.sqrt (-μ) * ξ)) ^ 2 /
          (1 + Real.exp (-2 * Real.sqrt (-μ) * τ)) ^ 3 *
          Real.sin (-(2 * Real.sqrt (-μ) / α) * (ξ - τ)) := by rfl

/-- Pointwise evaluation of `centerJS`. -/
@[simp]
theorem centerJS_apply (α μ ξ : ℝ) :
    centerJS α μ ξ =
      ∫ τ in Set.Iic ξ,
        Real.exp (-2 * Real.sqrt (-μ) * τ) * (1 + Real.exp (-2 * Real.sqrt (-μ) * ξ)) ^ 2 /
          (1 + Real.exp (-2 * Real.sqrt (-μ) * τ)) ^ 3 *
          Real.sin (-(2 * Real.sqrt (-μ) / α) * (ξ - τ)) := by rfl

/-- Right vertical contour segment integral `I_2(ξ)` for `I(ξ)`. -/
noncomputable def centerI2 (α μ ξ : ℝ) : ℂ :=
  (((1 + Real.exp (-2 * Real.sqrt (-μ) * ξ)) ^ 2 : ℝ) : ℂ) *
    ∫ y in (0 : ℝ)..(Real.pi / Real.sqrt (-μ)),
      Complex.I * (Real.exp (-(2 * Real.sqrt (-μ) / α) * y) : ℂ) /
        (1 + Complex.exp (-2 * (Real.sqrt (-μ) : ℂ) * ((ξ : ℂ) + Complex.I * (y : ℂ)))) ^ 2

/-- Unapplied equation lemma for `centerI2`. -/
theorem centerI2_def :
    centerI2 = fun α μ ξ ↦
      (((1 + Real.exp (-2 * Real.sqrt (-μ) * ξ)) ^ 2 : ℝ) : ℂ) *
        ∫ y in (0 : ℝ)..(Real.pi / Real.sqrt (-μ)),
          Complex.I * (Real.exp (-(2 * Real.sqrt (-μ) / α) * y) : ℂ) /
            (1 + Complex.exp
              (-2 * (Real.sqrt (-μ) : ℂ) * ((ξ : ℂ) + Complex.I * (y : ℂ)))) ^ 2 := by rfl

/-- Pointwise evaluation of `centerI2`. -/
@[simp]
theorem centerI2_apply (α μ ξ : ℝ) :
    centerI2 α μ ξ =
      (((1 + Real.exp (-2 * Real.sqrt (-μ) * ξ)) ^ 2 : ℝ) : ℂ) *
        ∫ y in (0 : ℝ)..(Real.pi / Real.sqrt (-μ)),
          Complex.I * (Real.exp (-(2 * Real.sqrt (-μ) / α) * y) : ℂ) /
            (1 + Complex.exp
              (-2 * (Real.sqrt (-μ) : ℂ) * ((ξ : ℂ) + Complex.I * (y : ℂ)))) ^ 2 := by rfl

/-- Right vertical contour segment integral `J_2(ξ)` for `J(ξ)`. -/
noncomputable def centerJ2 (α μ ξ : ℝ) : ℂ :=
  (((1 + Real.exp (-2 * Real.sqrt (-μ) * ξ)) ^ 2 : ℝ) : ℂ) *
    ∫ y in (0 : ℝ)..(Real.pi / Real.sqrt (-μ)),
      Complex.I *
          Complex.exp (-2 * (Real.sqrt (-μ) : ℂ) * ((ξ : ℂ) + Complex.I * (y : ℂ))) *
          (Real.exp (-(2 * Real.sqrt (-μ) / α) * y) : ℂ) /
        (1 + Complex.exp (-2 * (Real.sqrt (-μ) : ℂ) * ((ξ : ℂ) + Complex.I * (y : ℂ)))) ^ 3

/-- Unapplied equation lemma for `centerJ2`. -/
theorem centerJ2_def :
    centerJ2 = fun α μ ξ ↦
      (((1 + Real.exp (-2 * Real.sqrt (-μ) * ξ)) ^ 2 : ℝ) : ℂ) *
        ∫ y in (0 : ℝ)..(Real.pi / Real.sqrt (-μ)),
          Complex.I *
              Complex.exp (-2 * (Real.sqrt (-μ) : ℂ) * ((ξ : ℂ) + Complex.I * (y : ℂ))) *
              (Real.exp (-(2 * Real.sqrt (-μ) / α) * y) : ℂ) /
            (1 + Complex.exp
              (-2 * (Real.sqrt (-μ) : ℂ) * ((ξ : ℂ) + Complex.I * (y : ℂ)))) ^ 3 := by rfl

/-- Pointwise evaluation of `centerJ2`. -/
@[simp]
theorem centerJ2_apply (α μ ξ : ℝ) :
    centerJ2 α μ ξ =
      (((1 + Real.exp (-2 * Real.sqrt (-μ) * ξ)) ^ 2 : ℝ) : ℂ) *
        ∫ y in (0 : ℝ)..(Real.pi / Real.sqrt (-μ)),
          Complex.I *
              Complex.exp (-2 * (Real.sqrt (-μ) : ℂ) * ((ξ : ℂ) + Complex.I * (y : ℂ))) *
              (Real.exp (-(2 * Real.sqrt (-μ) / α) * y) : ℂ) /
            (1 + Complex.exp
              (-2 * (Real.sqrt (-μ) : ℂ) * ((ξ : ℂ) + Complex.I * (y : ℂ)))) ^ 3 := by rfl


/-! ## Center-Case Integrals: Integrability, Residue Evaluation, and Asymptotics -/

private lemma ofReal_integral_add_I_mul {f g : ℝ → ℝ} {ν : Measure ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν) :
    ((∫ x, f x ∂ν : ℝ) : ℂ) + Complex.I * ((∫ x, g x ∂ν : ℝ) : ℂ) =
      ∫ x, ((f x : ℂ) + Complex.I * (g x : ℂ)) ∂ν := by
  have hfC : Integrable (fun x ↦ (f x : ℂ)) ν := Complex.ofRealCLM.integrable_comp hf
  have hgC : Integrable (fun x ↦ (g x : ℂ)) ν := Complex.ofRealCLM.integrable_comp hg
  rw [integral_add hfC (hgC.const_mul Complex.I), integral_const_mul]
  simp [integral_complex_ofReal]

private lemma integrableOn_Iic_of_le_exp {k : ℝ} (hk : 0 < k) (ξ C : ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) (hb : ∀ τ, |f τ| ≤ C * Real.exp (k * τ)) :
    IntegrableOn f (Set.Iic ξ) := by
  refine ((integrableOn_exp_mul_Iic hk ξ).const_mul C).mono' hf.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun τ ↦ by simpa [Real.norm_eq_abs] using hb τ

private lemma two_sqrt_neg_pos {μ : ℝ} (hμ : μ < 0) : 0 < 2 * Real.sqrt (-μ) := by
  have h : 0 < Real.sqrt (-μ) := Real.sqrt_pos.mpr (neg_pos.mpr hμ)
  positivity

/-- Integrability of the `centerIC` integrand on `(-∞, ξ]` for `μ < 0`. -/
theorem integrableOn_centerIC_integrand {μ : ℝ} (hμ : μ < 0) (α ξ : ℝ) :
    IntegrableOn
      (fun τ ↦ (1 + Real.exp (-2 * Real.sqrt (-μ) * ξ)) ^ 2 /
        (1 + Real.exp (-2 * Real.sqrt (-μ) * τ)) ^ 2 *
        Real.cos (-(2 * Real.sqrt (-μ) / α) * (ξ - τ)))
      (Set.Iic ξ) := by
  set k : ℝ := 2 * Real.sqrt (-μ)
  have hk : 0 < k := two_sqrt_neg_pos hμ
  refine integrableOn_Iic_of_le_exp hk ξ ((1 + Real.exp (-k * ξ)) ^ 2) ?_ fun τ ↦ ?_
  · refine ((continuous_const.div ?_ fun τ ↦ by positivity).mul
      (Real.continuous_cos.comp (continuous_const.mul (continuous_const.sub continuous_id))))
    exact (continuous_const.add (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).pow 2
  · have hkξ : -2 * Real.sqrt (-μ) * ξ = -(k * ξ) := by ring
    have hkτ : -2 * Real.sqrt (-μ) * τ = -(k * τ) := by ring
    have hkξ' : -k * ξ = -(k * ξ) := by ring
    rw [abs_mul, abs_div, abs_of_pos (by positivity), abs_of_pos (by positivity), hkξ, hkτ, hkξ']
    have he : Real.exp (-(k * τ)) ≤ (1 + Real.exp (-(k * τ))) ^ 2 := by
      nlinarith [Real.exp_pos (-(k * τ)), sq_nonneg (Real.exp (-(k * τ)))]
    calc
      (1 + Real.exp (-(k * ξ))) ^ 2 / (1 + Real.exp (-(k * τ))) ^ 2 *
          |Real.cos (-(k / α) * (ξ - τ))|
        ≤ (1 + Real.exp (-(k * ξ))) ^ 2 / (1 + Real.exp (-(k * τ))) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
      _ ≤ (1 + Real.exp (-(k * ξ))) ^ 2 / Real.exp (-(k * τ)) := by
          rw [mul_one]
          exact div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) he
      _ = (1 + Real.exp (-(k * ξ))) ^ 2 * Real.exp (k * τ) := by
          rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg]

/-- Integrability of the `centerIS` integrand on `(-∞, ξ]` for `μ < 0`. -/
theorem integrableOn_centerIS_integrand {μ : ℝ} (hμ : μ < 0) (α ξ : ℝ) :
    IntegrableOn
      (fun τ ↦ (1 + Real.exp (-2 * Real.sqrt (-μ) * ξ)) ^ 2 /
        (1 + Real.exp (-2 * Real.sqrt (-μ) * τ)) ^ 2 *
        Real.sin (-(2 * Real.sqrt (-μ) / α) * (ξ - τ)))
      (Set.Iic ξ) := by
  set k : ℝ := 2 * Real.sqrt (-μ)
  have hk : 0 < k := two_sqrt_neg_pos hμ
  refine integrableOn_Iic_of_le_exp hk ξ ((1 + Real.exp (-k * ξ)) ^ 2) ?_ fun τ ↦ ?_
  · refine ((continuous_const.div ?_ fun τ ↦ by positivity).mul
      (Real.continuous_sin.comp (continuous_const.mul (continuous_const.sub continuous_id))))
    exact (continuous_const.add (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).pow 2
  · have hkξ : -2 * Real.sqrt (-μ) * ξ = -(k * ξ) := by ring
    have hkτ : -2 * Real.sqrt (-μ) * τ = -(k * τ) := by ring
    have hkξ' : -k * ξ = -(k * ξ) := by ring
    rw [abs_mul, abs_div, abs_of_pos (by positivity), abs_of_pos (by positivity), hkξ, hkτ, hkξ']
    have he : Real.exp (-(k * τ)) ≤ (1 + Real.exp (-(k * τ))) ^ 2 := by
      nlinarith [Real.exp_pos (-(k * τ)), sq_nonneg (Real.exp (-(k * τ)))]
    calc
      (1 + Real.exp (-(k * ξ))) ^ 2 / (1 + Real.exp (-(k * τ))) ^ 2 *
          |Real.sin (-(k / α) * (ξ - τ))|
        ≤ (1 + Real.exp (-(k * ξ))) ^ 2 / (1 + Real.exp (-(k * τ))) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
      _ ≤ (1 + Real.exp (-(k * ξ))) ^ 2 / Real.exp (-(k * τ)) := by
          rw [mul_one]
          exact div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) he
      _ = (1 + Real.exp (-(k * ξ))) ^ 2 * Real.exp (k * τ) := by
          rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg]

/-- Integrability of the `centerJC` integrand on `(-∞, ξ]` for `μ < 0`. -/
theorem integrableOn_centerJC_integrand {μ : ℝ} (hμ : μ < 0) (α ξ : ℝ) :
    IntegrableOn
      (fun τ ↦ Real.exp (-2 * Real.sqrt (-μ) * τ) *
        (1 + Real.exp (-2 * Real.sqrt (-μ) * ξ)) ^ 2 /
        (1 + Real.exp (-2 * Real.sqrt (-μ) * τ)) ^ 3 *
        Real.cos (-(2 * Real.sqrt (-μ) / α) * (ξ - τ)))
      (Set.Iic ξ) := by
  set k : ℝ := 2 * Real.sqrt (-μ)
  have hk : 0 < k := two_sqrt_neg_pos hμ
  refine integrableOn_Iic_of_le_exp hk ξ ((1 + Real.exp (-k * ξ)) ^ 2) ?_ fun τ ↦ ?_
  · refine ((((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).mul continuous_const).div ?_
        fun τ ↦ by positivity).mul
      (Real.continuous_cos.comp (continuous_const.mul (continuous_const.sub continuous_id))))
    exact (continuous_const.add (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).pow 3
  · have h_eq : (-2 * Real.sqrt (-μ) * τ) = -(k * τ) := by ring
    have hkξ : (-2 * Real.sqrt (-μ) * ξ) = -k * ξ := by ring
    rw [abs_mul, abs_div,
      abs_of_pos (by positivity : 0 < Real.exp (-2 * Real.sqrt (-μ) * τ) *
        (1 + Real.exp (-2 * Real.sqrt (-μ) * ξ)) ^ 2),
      abs_of_pos (by positivity : 0 < (1 + Real.exp (-2 * Real.sqrt (-μ) * τ)) ^ 3),
      h_eq, hkξ]
    have he2 : Real.exp (-(k * τ)) ^ 2 ≤ (1 + Real.exp (-(k * τ))) ^ 3 := by
      have hp := Real.exp_pos (-(k * τ))
      nlinarith [sq_nonneg (Real.exp (-(k * τ))), mul_pos hp (sq_pos_of_pos hp)]
    calc
      Real.exp (-(k * τ)) * (1 + Real.exp (-k * ξ)) ^ 2 /
          (1 + Real.exp (-(k * τ))) ^ 3 * |Real.cos (-(k / α) * (ξ - τ))|
        ≤ Real.exp (-(k * τ)) * (1 + Real.exp (-k * ξ)) ^ 2 /
            (1 + Real.exp (-(k * τ))) ^ 3 * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
      _ ≤ Real.exp (-(k * τ)) * (1 + Real.exp (-k * ξ)) ^ 2 /
            Real.exp (-(k * τ)) ^ 2 := by
          rw [mul_one]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) he2
      _ = (1 + Real.exp (-k * ξ)) ^ 2 * Real.exp (k * τ) := by
          have hp : Real.exp (-(k * τ)) ≠ 0 := (Real.exp_pos _).ne'
          have hinv : Real.exp (k * τ) = (Real.exp (-(k * τ)))⁻¹ := by
            rw [← Real.exp_neg, neg_neg]
          rw [hinv]; field_simp [hp]

/-- Integrability of the `centerJS` integrand on `(-∞, ξ]` for `μ < 0`. -/
theorem integrableOn_centerJS_integrand {μ : ℝ} (hμ : μ < 0) (α ξ : ℝ) :
    IntegrableOn
      (fun τ ↦ Real.exp (-2 * Real.sqrt (-μ) * τ) *
        (1 + Real.exp (-2 * Real.sqrt (-μ) * ξ)) ^ 2 /
        (1 + Real.exp (-2 * Real.sqrt (-μ) * τ)) ^ 3 *
        Real.sin (-(2 * Real.sqrt (-μ) / α) * (ξ - τ)))
      (Set.Iic ξ) := by
  set k : ℝ := 2 * Real.sqrt (-μ)
  have hk : 0 < k := two_sqrt_neg_pos hμ
  refine integrableOn_Iic_of_le_exp hk ξ ((1 + Real.exp (-k * ξ)) ^ 2) ?_ fun τ ↦ ?_
  · refine ((((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).mul continuous_const).div ?_
        fun τ ↦ by positivity).mul
      (Real.continuous_sin.comp (continuous_const.mul (continuous_const.sub continuous_id))))
    exact (continuous_const.add (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).pow 3
  · have h_eq : (-2 * Real.sqrt (-μ) * τ) = -(k * τ) := by ring
    have hkξ : (-2 * Real.sqrt (-μ) * ξ) = -k * ξ := by ring
    rw [abs_mul, abs_div,
      abs_of_pos (by positivity : 0 < Real.exp (-2 * Real.sqrt (-μ) * τ) *
        (1 + Real.exp (-2 * Real.sqrt (-μ) * ξ)) ^ 2),
      abs_of_pos (by positivity : 0 < (1 + Real.exp (-2 * Real.sqrt (-μ) * τ)) ^ 3),
      h_eq, hkξ]
    have he2 : Real.exp (-(k * τ)) ^ 2 ≤ (1 + Real.exp (-(k * τ))) ^ 3 := by
      have hp := Real.exp_pos (-(k * τ))
      nlinarith [sq_nonneg (Real.exp (-(k * τ))), mul_pos hp (sq_pos_of_pos hp)]
    calc
      Real.exp (-(k * τ)) * (1 + Real.exp (-k * ξ)) ^ 2 /
          (1 + Real.exp (-(k * τ))) ^ 3 * |Real.sin (-(k / α) * (ξ - τ))|
        ≤ Real.exp (-(k * τ)) * (1 + Real.exp (-k * ξ)) ^ 2 /
            (1 + Real.exp (-(k * τ))) ^ 3 * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
      _ ≤ Real.exp (-(k * τ)) * (1 + Real.exp (-k * ξ)) ^ 2 /
            Real.exp (-(k * τ)) ^ 2 := by
          rw [mul_one]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) he2
      _ = (1 + Real.exp (-k * ξ)) ^ 2 * Real.exp (k * τ) := by
          have hp : Real.exp (-(k * τ)) ≠ 0 := (Real.exp_pos _).ne'
          have hinv : Real.exp (k * τ) = (Real.exp (-(k * τ)))⁻¹ := by
            rw [← Real.exp_neg, neg_neg]
          rw [hinv]; field_simp [hp]

/-- Exact integration-by-parts identity expressing `centerJC` in terms of `centerIS`. -/
theorem centerJC_eq_add_centerIS {α μ : ℝ} (hα : 0 < α) (hμ : μ < 0) (ξ : ℝ) :
    centerJC α μ ξ = 1 / (4 * Real.sqrt (-μ)) + centerIS α μ ξ / (2 * α) := by
  have hsmu : 0 < Real.sqrt (-μ) := Real.sqrt_pos.mpr (neg_pos.mpr hμ)
  set smu : ℝ := Real.sqrt (-μ)
  have hk : 0 < 2 * smu := two_sqrt_neg_pos hμ
  set k : ℝ := 2 * smu
  set s0 : ℝ := k / α
  set u : ℝ → ℝ := fun τ ↦
    (1 + Real.exp (-k * ξ)) ^ 2 / (2 * k * (1 + Real.exp (-k * τ)) ^ 2) *
      Real.cos (-s0 * (ξ - τ))
  set u' : ℝ → ℝ := fun τ ↦
    (Real.exp (-k * τ) * (1 + Real.exp (-k * ξ)) ^ 2 / (1 + Real.exp (-k * τ)) ^ 3 *
      Real.cos (-s0 * (ξ - τ))) -
    (1 / (2 * α)) * ((1 + Real.exp (-k * ξ)) ^ 2 / (1 + Real.exp (-k * τ)) ^ 2 *
      Real.sin (-s0 * (ξ - τ)))
  have hderiv : ∀ τ ∈ Set.Iic ξ, HasDerivAt u (u' τ) τ := by
    intro τ _
    have hexp : HasDerivAt (fun t ↦ Real.exp (-k * t)) (-k * Real.exp (-k * τ)) τ := by
      simpa [mul_comm] using ((hasDerivAt_id τ).const_mul (-k)).exp
    have hden : HasDerivAt (fun t ↦ 2 * k * (1 + Real.exp (-k * t)) ^ 2)
        (2 * k * (2 * (1 + Real.exp (-k * τ)) * (-k * Real.exp (-k * τ)))) τ := by
      have hsq := (hexp.const_add 1).pow 2
      simpa [pow_one] using hsq.const_mul (2 * k)
    have hfrac : HasDerivAt
        (fun t ↦ (1 + Real.exp (-k * ξ)) ^ 2 / (2 * k * (1 + Real.exp (-k * t)) ^ 2))
        (Real.exp (-k * τ) * (1 + Real.exp (-k * ξ)) ^ 2 /
          (1 + Real.exp (-k * τ)) ^ 3) τ := by
      have h0 := (hasDerivAt_const τ ((1 + Real.exp (-k * ξ)) ^ 2)).div hden (by positivity)
      refine h0.congr_deriv ?_
      have hd_pos : 0 < 1 + Real.exp (-k * τ) := by positivity
      field_simp [hk.ne', hd_pos.ne']
      ring
    have hang : HasDerivAt (fun t ↦ -s0 * (ξ - t)) s0 τ := by
      simpa using ((hasDerivAt_const τ ξ).sub (hasDerivAt_id τ)).const_mul (-s0)
    have hcos : HasDerivAt (fun t ↦ Real.cos (-s0 * (ξ - t)))
        (-Real.sin (-s0 * (ξ - τ)) * s0) τ := hang.cos
    refine (hfrac.mul hcos).congr_deriv ?_
    simp only [u', s0]
    have hd_pos : 0 < 1 + Real.exp (-k * τ) := by positivity
    field_simp [hk.ne', hα.ne', hd_pos.ne']
    ring
  have hu'_int : IntegrableOn u' (Set.Iic ξ) := by
    have h1 := integrableOn_centerJC_integrand hμ α ξ
    have h2 := (integrableOn_centerIS_integrand hμ α ξ).const_mul (1 / (2 * α))
    refine (h1.sub h2).congr_fun (fun τ _ ↦ ?_) measurableSet_Iic
    simp only [u', k, smu, s0, Pi.sub_apply]
    ring_nf
  have hutend : Tendsto u atBot (nhds 0) := by
    refine squeeze_zero_norm (a := fun τ ↦
      (1 + Real.exp (-k * ξ)) ^ 2 / (2 * k) * Real.exp (k * τ)) (fun τ ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by positivity),
        abs_of_pos (by positivity)]
      have he : Real.exp (-k * τ) ≤ (1 + Real.exp (-k * τ)) ^ 2 := by
        nlinarith [Real.exp_pos (-k * τ), sq_nonneg (Real.exp (-k * τ))]
      calc
        (1 + Real.exp (-k * ξ)) ^ 2 / (2 * k * (1 + Real.exp (-k * τ)) ^ 2) *
            |Real.cos (-s0 * (ξ - τ))|
          ≤ (1 + Real.exp (-k * ξ)) ^ 2 / (2 * k * (1 + Real.exp (-k * τ)) ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
        _ ≤ (1 + Real.exp (-k * ξ)) ^ 2 / (2 * k * Real.exp (-k * τ)) := by
            rw [mul_one]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left he (by positivity))
        _ = (1 + Real.exp (-k * ξ)) ^ 2 / (2 * k) * Real.exp (k * τ) := by
            rw [div_mul_eq_div_div, div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring
    · have hmul : Tendsto (fun τ : ℝ ↦ k * τ) atBot atBot := by
        have h1 : Tendsto (fun τ : ℝ ↦ -(k * (-τ))) atBot atBot :=
          tendsto_neg_atTop_atBot.comp
            ((tendsto_id.const_mul_atTop hk).comp tendsto_neg_atBot_atTop)
        simpa using h1
      simpa using (Real.tendsto_exp_atBot.comp hmul).const_mul
        ((1 + Real.exp (-k * ξ)) ^ 2 / (2 * k))
  have hftc := MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto' hderiv hu'_int hutend
  have huξ : u ξ = 1 / (4 * smu) := by
    simp only [u, sub_self, mul_zero, Real.cos_zero, mul_one, k]
    have hd_pos : 0 < 1 + Real.exp (-(2 * smu) * ξ) := by positivity
    field_simp [hsmu.ne', hd_pos.ne']
    ring
  have hsplit : ∫ τ in Set.Iic ξ, u' τ = centerJC α μ ξ - (1 / (2 * α)) * centerIS α μ ξ := by
    have h1 := integrableOn_centerJC_integrand hμ α ξ
    have h2 := (integrableOn_centerIS_integrand hμ α ξ).const_mul (1 / (2 * α))
    have heq : EqOn u' (fun τ ↦
        (Real.exp (-2 * smu * τ) * (1 + Real.exp (-2 * smu * ξ)) ^ 2 /
          (1 + Real.exp (-2 * smu * τ)) ^ 3 * Real.cos (-(2 * smu / α) * (ξ - τ))) -
        (1 / (2 * α)) * ((1 + Real.exp (-2 * smu * ξ)) ^ 2 /
          (1 + Real.exp (-2 * smu * τ)) ^ 2 * Real.sin (-(2 * smu / α) * (ξ - τ))))
        (Set.Iic ξ) := by
      intro τ _
      have hang : -s0 * (ξ - τ) = -(2 * smu / α) * (ξ - τ) := by simp [s0, k]
      have hkτ : -k * τ = -2 * smu * τ := by simp [k]
      have hkξ : -k * ξ = -2 * smu * ξ := by simp [k]
      simp only [u', hang, hkτ, hkξ]
    rw [setIntegral_congr_fun measurableSet_Iic heq, integral_sub h1 h2, integral_const_mul,
      centerJC_apply, centerIS_apply]
  rw [hsplit, huξ, sub_zero] at hftc
  dsimp only [smu] at hftc
  linear_combination hftc

/-- Exact integration-by-parts identity expressing `centerJS` in terms of `centerIC`. -/
theorem centerJS_eq_neg_centerIC {α μ : ℝ} (hα : 0 < α) (hμ : μ < 0) (ξ : ℝ) :
    centerJS α μ ξ = -centerIC α μ ξ / (2 * α) := by
  set smu : ℝ := Real.sqrt (-μ)
  have hsmu : 0 < smu := Real.sqrt_pos.mpr (neg_pos.mpr hμ)
  set k : ℝ := 2 * smu
  have hk : 0 < k := by positivity
  set s0 : ℝ := k / α
  set u : ℝ → ℝ := fun τ ↦
    (1 + Real.exp (-k * ξ)) ^ 2 / (2 * k * (1 + Real.exp (-k * τ)) ^ 2) *
      Real.sin (-s0 * (ξ - τ))
  set u' : ℝ → ℝ := fun τ ↦
    (Real.exp (-k * τ) * (1 + Real.exp (-k * ξ)) ^ 2 / (1 + Real.exp (-k * τ)) ^ 3 *
      Real.sin (-s0 * (ξ - τ))) +
    (1 / (2 * α)) * ((1 + Real.exp (-k * ξ)) ^ 2 / (1 + Real.exp (-k * τ)) ^ 2 *
      Real.cos (-s0 * (ξ - τ)))
  have hderiv : ∀ τ ∈ Set.Iic ξ, HasDerivAt u (u' τ) τ := by
    intro τ _
    have hexp : HasDerivAt (fun t ↦ Real.exp (-k * t)) (-k * Real.exp (-k * τ)) τ := by
      simpa [mul_comm] using ((hasDerivAt_id τ).const_mul (-k)).exp
    have hden : HasDerivAt (fun t ↦ 2 * k * (1 + Real.exp (-k * t)) ^ 2)
        (2 * k * (2 * (1 + Real.exp (-k * τ)) * (-k * Real.exp (-k * τ)))) τ := by
      have hsq := (hexp.const_add 1).pow 2
      simpa [pow_one] using hsq.const_mul (2 * k)
    have hfrac : HasDerivAt
        (fun t ↦ (1 + Real.exp (-k * ξ)) ^ 2 / (2 * k * (1 + Real.exp (-k * t)) ^ 2))
        (Real.exp (-k * τ) * (1 + Real.exp (-k * ξ)) ^ 2 /
          (1 + Real.exp (-k * τ)) ^ 3) τ := by
      have h0 := (hasDerivAt_const τ ((1 + Real.exp (-k * ξ)) ^ 2)).div hden (by positivity)
      refine h0.congr_deriv ?_
      have hd_pos : 0 < 1 + Real.exp (-k * τ) := by positivity
      field_simp [hk.ne', hd_pos.ne']
      ring
    have hang : HasDerivAt (fun t ↦ -s0 * (ξ - t)) s0 τ := by
      simpa using ((hasDerivAt_const τ ξ).sub (hasDerivAt_id τ)).const_mul (-s0)
    have hsin : HasDerivAt (fun t ↦ Real.sin (-s0 * (ξ - t)))
        (Real.cos (-s0 * (ξ - τ)) * s0) τ := hang.sin
    refine (hfrac.mul hsin).congr_deriv ?_
    simp only [u', s0]
    have hd_pos : 0 < 1 + Real.exp (-k * τ) := by positivity
    field_simp [hk.ne', hα.ne', hd_pos.ne']
  have hu'_int : IntegrableOn u' (Set.Iic ξ) := by
    have h1 := integrableOn_centerJS_integrand hμ α ξ
    have h2 := (integrableOn_centerIC_integrand hμ α ξ).const_mul (1 / (2 * α))
    refine (h1.add h2).congr_fun (fun τ _ ↦ ?_) measurableSet_Iic
    simp only [u', k, smu, s0, Pi.add_apply]
    ring_nf
  have hutend : Tendsto u atBot (nhds 0) := by
    refine squeeze_zero_norm (a := fun τ ↦
      (1 + Real.exp (-k * ξ)) ^ 2 / (2 * k) * Real.exp (k * τ)) (fun τ ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by positivity),
        abs_of_pos (by positivity)]
      have he : Real.exp (-k * τ) ≤ (1 + Real.exp (-k * τ)) ^ 2 := by
        nlinarith [Real.exp_pos (-k * τ), sq_nonneg (Real.exp (-k * τ))]
      calc
        (1 + Real.exp (-k * ξ)) ^ 2 / (2 * k * (1 + Real.exp (-k * τ)) ^ 2) *
            |Real.sin (-s0 * (ξ - τ))|
          ≤ (1 + Real.exp (-k * ξ)) ^ 2 / (2 * k * (1 + Real.exp (-k * τ)) ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
        _ ≤ (1 + Real.exp (-k * ξ)) ^ 2 / (2 * k * Real.exp (-k * τ)) := by
            rw [mul_one]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left he (by positivity))
        _ = (1 + Real.exp (-k * ξ)) ^ 2 / (2 * k) * Real.exp (k * τ) := by
            rw [div_mul_eq_div_div, div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring
    · have hmul : Tendsto (fun τ : ℝ ↦ k * τ) atBot atBot := by
        have h1 : Tendsto (fun τ : ℝ ↦ -(k * (-τ))) atBot atBot :=
          tendsto_neg_atTop_atBot.comp
            ((tendsto_id.const_mul_atTop hk).comp tendsto_neg_atBot_atTop)
        simpa using h1
      simpa using (Real.tendsto_exp_atBot.comp hmul).const_mul
        ((1 + Real.exp (-k * ξ)) ^ 2 / (2 * k))
  have hftc := MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto' hderiv hu'_int hutend
  have huξ : u ξ = 0 := by simp [u]
  have hsplit : ∫ τ in Set.Iic ξ, u' τ = centerJS α μ ξ + (1 / (2 * α)) * centerIC α μ ξ := by
    have h1 := integrableOn_centerJS_integrand hμ α ξ
    have h2 := (integrableOn_centerIC_integrand hμ α ξ).const_mul (1 / (2 * α))
    have heq : EqOn u' (fun τ ↦
        (Real.exp (-2 * smu * τ) * (1 + Real.exp (-2 * smu * ξ)) ^ 2 /
          (1 + Real.exp (-2 * smu * τ)) ^ 3 * Real.sin (-(2 * smu / α) * (ξ - τ))) +
        (1 / (2 * α)) * ((1 + Real.exp (-2 * smu * ξ)) ^ 2 /
          (1 + Real.exp (-2 * smu * τ)) ^ 2 * Real.cos (-(2 * smu / α) * (ξ - τ))))
        (Set.Iic ξ) := by
      intro τ _
      have hang : -s0 * (ξ - τ) = -(2 * smu / α) * (ξ - τ) := by simp [s0, k]
      have hkτ : -k * τ = -2 * smu * τ := by simp [k]
      have hkξ : -k * ξ = -2 * smu * ξ := by simp [k]
      simp only [u', hang, hkτ, hkξ]
    rw [setIntegral_congr_fun measurableSet_Iic heq, integral_add h1 h2, integral_const_mul,
      centerJS_apply, centerIC_apply]
  rw [hsplit, huξ, sub_zero] at hftc
  linear_combination hftc

/-- Non-vanishing of `1 + exp(-k (ξ + i y))` on the right half-plane `0 < ξ` for `0 < k`. -/
theorem one_add_cexp_neg_mul_ne_zero {k ξ : ℝ} (hk : 0 < k) (hξ : 0 < ξ) (y : ℝ) :
    1 + Complex.exp (-(k : ℂ) * ((ξ : ℂ) + Complex.I * (y : ℂ))) ≠ 0 := by
  intro h0
  have hexp : Complex.exp (-(k : ℂ) * ((ξ : ℂ) + Complex.I * (y : ℂ))) = -1 :=
    eq_neg_of_add_eq_zero_right h0
  have hnorm : ‖Complex.exp (-(k : ℂ) * ((ξ : ℂ) + Complex.I * (y : ℂ)))‖ = 1 := by
    have hn := congrArg norm hexp
    rwa [norm_neg, norm_one] at hn
  rw [Complex.norm_exp] at hnorm
  have hre : (-(k : ℂ) * ((ξ : ℂ) + Complex.I * (y : ℂ))).re = -k * ξ := by simp
  rw [hre] at hnorm
  have hlt : Real.exp (-k * ξ) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  linarith

/-- Exact integration-by-parts relation between the vertical-segment remainders `centerJ2` and
`centerI2`. -/
theorem centerJ2_eq_sub_centerI2 {α μ ξ : ℝ} (hα : 0 < α) (hμ : μ < 0) (hξ : 0 < ξ) :
    centerJ2 α μ ξ =
      -(((1 - Real.exp (-(2 * Real.pi / α))) / (4 * Real.sqrt (-μ)) : ℝ) : ℂ) -
        (Complex.I / (2 * (α : ℂ))) * centerI2 α μ ξ := by
  set smu : ℝ := Real.sqrt (-μ)
  have hsmu : 0 < smu := Real.sqrt_pos.mpr (neg_pos.mpr hμ)
  set k : ℝ := 2 * smu
  have hk : 0 < k := by positivity
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  set s0 : ℝ := 2 * smu / α
  set H : ℝ := Real.pi / smu
  set E : ℝ → ℂ := fun y ↦ Complex.exp (-2 * (smu : ℂ) * ((ξ : ℂ) + Complex.I * (y : ℂ)))
  have hE_ne : ∀ y : ℝ, 1 + E y ≠ 0 := by
    intro y
    have heq : -2 * (smu : ℂ) * ((ξ : ℂ) + Complex.I * (y : ℂ)) =
        -(k : ℂ) * ((ξ : ℂ) + Complex.I * (y : ℂ)) := by push_cast [k]; ring
    dsimp only [E]
    rw [heq]
    exact one_add_cexp_neg_mul_ne_zero hk hξ y
  set G : ℝ → ℂ := fun y ↦ (Real.exp (-s0 * y) : ℂ) / ((2 * (k : ℂ)) * (1 + E y) ^ 2)
  set jInt : ℝ → ℂ := fun y ↦
    Complex.I * E y * (Real.exp (-s0 * y) : ℂ) / (1 + E y) ^ 3
  set iInt : ℝ → ℂ := fun y ↦
    Complex.I * (Real.exp (-s0 * y) : ℂ) / (1 + E y) ^ 2
  have hG_deriv : ∀ y : ℝ, HasDerivAt G (jInt y + (Complex.I / (2 * (α : ℂ))) * iInt y) y := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ ↦ (Real.exp (-s0 * t) : ℂ))
        (-(s0 : ℂ) * (Real.exp (-s0 * y) : ℂ)) y := by
      have hr : HasDerivAt (fun t : ℝ ↦ Real.exp (-s0 * t)) (-s0 * Real.exp (-s0 * y)) y := by
        simpa [mul_comm] using ((hasDerivAt_id y).const_mul (-s0)).exp
      simpa using hasDerivAt_ofReal_comp hr
    have hE_d : HasDerivAt E (-(k : ℂ) * Complex.I * E y) y := by
      have hz : HasDerivAt (fun t : ℝ ↦ -2 * (smu : ℂ) * ((ξ : ℂ) + Complex.I * (t : ℂ)))
          (-(k : ℂ) * Complex.I) y := by
        have ht : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I y := by
          simpa [mul_comm] using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul Complex.I
        have hsum := ((ht.const_add (ξ : ℂ)).const_mul (-2 * (smu : ℂ)))
        exact hsum.congr_deriv (by simp [k])
      simpa [E, mul_comm, mul_left_comm, mul_assoc] using hz.cexp
    have hden_d : HasDerivAt (fun t : ℝ ↦ (2 * (k : ℂ)) * (1 + E t) ^ 2)
        ((2 * (k : ℂ)) * (2 * (1 + E y) * (-(k : ℂ) * Complex.I * E y))) y := by
      simpa [pow_one] using ((hE_d.const_add (1 : ℂ)).pow 2).const_mul (2 * (k : ℂ))
    have hden_ne : (2 * (k : ℂ)) * (1 + E y) ^ 2 ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero two_ne_zero hkC) (pow_ne_zero 2 (hE_ne y))
    refine (h1.div hden_d hden_ne).congr_deriv ?_
    have hs0 : (s0 : ℂ) = (k : ℂ) / (α : ℂ) := by simp [s0, k]
    have h1E : 1 + E y ≠ 0 := hE_ne y
    simp only [jInt, iInt, hs0]
    field_simp [hkC, hαC, h1E]
    ring_nf; simp only [Complex.I_sq]; ring
  have hj_int : IntervalIntegrable jInt volume 0 H := by
    refine Continuous.intervalIntegrable ?_ 0 H
    have hEc : Continuous E := Complex.continuous_exp.comp
      (continuous_const.mul (continuous_const.add
        (continuous_const.mul Complex.continuous_ofReal)))
    exact ((continuous_const.mul hEc).mul
      (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).div
      ((continuous_const.add hEc).pow 3) fun y ↦ pow_ne_zero 3 (hE_ne y)
  have hi_int : IntervalIntegrable iInt volume 0 H := by
    refine Continuous.intervalIntegrable ?_ 0 H
    have hEc : Continuous E := Complex.continuous_exp.comp
      (continuous_const.mul (continuous_const.add
        (continuous_const.mul Complex.continuous_ofReal)))
    exact (continuous_const.mul
      (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).div
      ((continuous_const.add hEc).pow 2) fun y ↦ pow_ne_zero 2 (hE_ne y)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ hG_deriv y) (hj_int.add (hi_int.const_mul _))
  rw [intervalIntegral.integral_add hj_int (hi_int.const_mul _),
    intervalIntegral.integral_const_mul] at hftc
  have hEH : E H = (Real.exp (-2 * smu * ξ) : ℂ) := by
    have hexp_arg : -2 * (smu : ℂ) * ((ξ : ℂ) + Complex.I * (H : ℂ)) =
        ((-2 * smu * ξ : ℝ) : ℂ) - 2 * Real.pi * Complex.I := by
      simp only [H]
      have hsmuC : (smu : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsmu.ne'
      push_cast
      field_simp [hsmuC]
      ring
    dsimp only [E]
    rw [hexp_arg, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg,
      Complex.exp_two_pi_mul_I, inv_one, mul_one, Complex.ofReal_exp]
  have hE0 : E 0 = (Real.exp (-2 * smu * ξ) : ℂ) := by
    simp [E, Complex.ofReal_exp]
  have hs0H : -s0 * H = -(2 * Real.pi / α) := by
    simp only [s0, H]
    field_simp [hsmu.ne', hα.ne']
  have hdiff : (((1 + Real.exp (-2 * smu * ξ)) ^ 2 : ℝ) : ℂ) * (G H - G 0) =
      -(((1 - Real.exp (-(2 * Real.pi / α))) / (4 * smu) : ℝ) : ℂ) := by
    simp only [G, hEH, hE0, hs0H, mul_zero, Real.exp_zero, k]
    have hr : (1 + Real.exp (-2 * smu * ξ)) ^ 2 *
        (Real.exp (-(2 * Real.pi / α)) / (2 * (2 * smu) * (1 + Real.exp (-2 * smu * ξ)) ^ 2) -
          1 / (2 * (2 * smu) * (1 + Real.exp (-2 * smu * ξ)) ^ 2)) =
        -((1 - Real.exp (-(2 * Real.pi / α))) / (4 * smu)) := by
      have hd : 1 + Real.exp (-2 * smu * ξ) ≠ 0 := by positivity
      field_simp [hsmu.ne', hd]
      ring
    exact_mod_cast hr
  have hmul := congrArg ((((1 + Real.exp (-2 * smu * ξ)) ^ 2 : ℝ) : ℂ) * ·) hftc
  rw [hdiff, mul_add] at hmul
  have hj_def : centerJ2 α μ ξ =
      (((1 + Real.exp (-2 * smu * ξ)) ^ 2 : ℝ) : ℂ) * (∫ y in (0 : ℝ)..H, jInt y) := by
    simp [centerJ2_apply, jInt, E, H, s0, smu]
  have hi_def : centerI2 α μ ξ =
      (((1 + Real.exp (-2 * smu * ξ)) ^ 2 : ℝ) : ℂ) * (∫ y in (0 : ℝ)..H, iInt y) := by
    simp [centerI2_apply, iInt, E, H, s0, smu]
  rw [hj_def, hi_def]
  linear_combination hmul

private lemma centerIC_add_I_centerIS_contour {α μ ξ : ℝ}
    (hα : 0 < α) (hμ : μ < 0) (hξ : 0 < ξ) :
    ((centerIC α μ ξ : ℂ) + Complex.I * (centerIS α μ ξ : ℂ)) +
        centerI2 α μ ξ / (1 - (Real.exp (-(2 * Real.pi / α)) : ℂ)) =
      ((Real.pi * (1 + Real.exp (-2 * Real.sqrt (-μ) * ξ)) ^ 2 /
          (α * Real.sqrt (-μ) * centerRho α) : ℝ) : ℂ) *
        (-1 + (α : ℂ) * Complex.I) *
        Complex.exp (((-(2 * Real.sqrt (-μ) / α) * ξ : ℝ) : ℂ) * Complex.I) := by
  set smu : ℝ := Real.sqrt (-μ)
  have hsmu : 0 < smu := Real.sqrt_pos.mpr (neg_pos.mpr hμ)
  set k : ℝ := 2 * smu
  have hk : 0 < k := by positivity
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hsmuC : (smu : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsmu.ne'
  set s0 : ℝ := k / α
  set H : ℝ := Real.pi / smu
  have hH_eq : H = 2 * Real.pi / k := by simp only [H, k]; field_simp [hsmu.ne']
  set lam : ℂ := (k : ℂ) + Complex.I * (s0 : ℂ)
  have hlam_re : 0 < lam.re := by simp [lam, hk]
  -- Step 1: Complex combination of centerIC and centerIS via IBP on (-∞, ξ]
  have hcomb_I : (centerIC α μ ξ : ℂ) + Complex.I * (centerIS α μ ξ : ℂ) =
      (((1 + Real.exp (-k * ξ)) ^ 2 : ℝ) : ℂ) *
        ∫ τ in Set.Iic ξ,
          Complex.exp (((-s0 * (ξ - τ) : ℝ) : ℂ) * Complex.I) /
            (((1 + Real.exp (-k * τ)) ^ 2 : ℝ) : ℂ) := by
    rw [centerIC_apply, centerIS_apply,
      ofReal_integral_add_I_mul (integrableOn_centerIC_integrand hμ α ξ)
        (integrableOn_centerIS_integrand hμ α ξ), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Iic fun τ _ ↦ ?_
    have hang : (-(2 * smu / α) * (ξ - τ)) = -s0 * (ξ - τ) := by simp [s0, k]
    have hkξ : -2 * smu * ξ = -k * ξ := by simp [k]
    have hkτ : -2 * smu * τ = -k * τ := by simp [k]
    rw [hang, hkξ, hkτ, Complex.exp_ofReal_mul_I]
    push_cast
    ring
  set F₁ : ℝ → ℂ := fun τ ↦
    ((1 / (k * (1 + Real.exp (-k * τ))) : ℝ) : ℂ) *
      Complex.exp (((-s0 * (ξ - τ) : ℝ) : ℂ) * Complex.I)
  set g1 : ℝ → ℂ := fun τ ↦
    (1 + Complex.I / (α : ℂ)) *
      Complex.exp (((-s0 * ξ : ℝ) : ℂ) * Complex.I) *
      (Complex.exp (lam * τ) / (1 + Complex.exp ((k : ℂ) * τ)))
  set f1 : ℝ → ℂ := fun τ ↦
    Complex.exp (((-s0 * (ξ - τ) : ℝ) : ℂ) * Complex.I) /
      (((1 + Real.exp (-k * τ)) ^ 2 : ℝ) : ℂ)
  have hF₁_deriv : ∀ τ ∈ Set.Iic ξ, HasDerivAt F₁ (g1 τ - f1 τ) τ := by
    intro τ _
    have hr1 : HasDerivAt (fun t : ℝ ↦ 1 / (k * (1 + Real.exp (-k * t))))
        (Real.exp (-k * τ) / (1 + Real.exp (-k * τ)) ^ 2) τ := by
      have hexp : HasDerivAt (fun t ↦ Real.exp (-k * t)) (-k * Real.exp (-k * τ)) τ := by
        simpa [mul_comm] using ((hasDerivAt_id τ).const_mul (-k)).exp
      have hden : HasDerivAt (fun t ↦ k * (1 + Real.exp (-k * t)))
          (k * (-k * Real.exp (-k * τ))) τ := (hexp.const_add 1).const_mul k
      have hd_pos : 0 < 1 + Real.exp (-k * τ) := by positivity
      refine ((hasDerivAt_const τ (1 : ℝ)).div hden (by positivity)).congr_deriv ?_
      field_simp [hk.ne', hd_pos.ne']
      ring
    have hc1 : HasDerivAt (fun t : ℝ ↦ ((1 / (k * (1 + Real.exp (-k * t))) : ℝ) : ℂ))
        ((Real.exp (-k * τ) / (1 + Real.exp (-k * τ)) ^ 2 : ℝ) : ℂ) τ :=
      hasDerivAt_ofReal_comp hr1
    have hang : HasDerivAt (fun t : ℝ ↦ (((-s0 * (ξ - t) : ℝ) : ℂ) * Complex.I))
        ((s0 : ℂ) * Complex.I) τ := by
      have hr : HasDerivAt (fun t : ℝ ↦ -s0 * (ξ - t)) s0 τ := by
        simpa using ((hasDerivAt_const τ ξ).sub (hasDerivAt_id τ)).const_mul (-s0)
      simpa using (hasDerivAt_ofReal_comp hr).mul_const Complex.I
    have hc2 := hang.cexp
    refine (hc1.mul hc2).congr_deriv ?_
    have hexp_split : Complex.exp (lam * τ) =
        Complex.exp ((k : ℂ) * τ) * Complex.exp (((s0 * τ : ℝ) : ℂ) * Complex.I) := by
      have hl : lam * τ = (k : ℂ) * τ + ((s0 * τ : ℝ) : ℂ) * Complex.I := by
        simp [lam]; ring
      rw [hl, Complex.exp_add]
    have hexp_ang : Complex.exp (((-s0 * (ξ - τ) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((-s0 * ξ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((s0 * τ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    have hexp_k : Complex.exp ((k : ℂ) * τ) * (Real.exp (-k * τ) : ℂ) = 1 := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      have h0 : (k : ℂ) * τ + ↑(-k * τ) = 0 := by push_cast; ring
      rw [h0, Complex.exp_zero]
    have hd_pos : 0 < 1 + Real.exp (-k * τ) := by positivity
    have hdC : ((1 + Real.exp (-k * τ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    have hdCpos : 1 + Complex.exp ((k : ℂ) * τ) ≠ 0 := by
      have hp : (0 : ℝ) < 1 + Real.exp (k * τ) := by positivity
      have heq : 1 + Complex.exp ((k : ℂ) * τ) = ((1 + Real.exp (k * τ) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [heq]; exact_mod_cast hp.ne'
    have h_ident : Complex.exp ((k : ℂ) * τ) / (1 + Complex.exp ((k : ℂ) * τ)) =
        1 / ((1 + Real.exp (-k * τ) : ℝ) : ℂ) := by
      rw [div_eq_div_iff hdCpos hdC]
      calc
        Complex.exp ((k : ℂ) * τ) * ↑(1 + Real.exp (-k * τ))
          = Complex.exp ((k : ℂ) * τ) +
              Complex.exp ((k : ℂ) * τ) * (Real.exp (-k * τ) : ℂ) := by push_cast; ring
        _ = 1 * (1 + Complex.exp ((k : ℂ) * τ)) := by rw [hexp_k]; ring
    have hs0_eq : (s0 : ℂ) = (k : ℂ) / (α : ℂ) := by simp [s0]
    simp only [g1, f1, hexp_split, hexp_ang]
    rw [mul_div_right_comm, h_ident, hs0_eq]
    push_cast
    field_simp [hkC, hαC, hdC]
    ring
  have hg1_int : IntegrableOn g1 (Set.Iic ξ) :=
    (integrableOn_Iic_cexp_div_one_add_cexp (k := k) hlam_re ξ).const_mul _
  have hf1_int : IntegrableOn f1 (Set.Iic ξ) := by
    refine ((integrableOn_exp_mul_Iic hk ξ)).mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      refine (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).mul
          continuous_const)).div
        (Complex.continuous_ofReal.comp
          ((continuous_const.add (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).pow 2)) fun τ ↦ ?_
      have hp : (0 : ℝ) < (1 + Real.exp (-k * τ)) ^ 2 := by positivity
      exact_mod_cast hp.ne'
    · refine Filter.Eventually.of_forall fun τ ↦ ?_
      simp only [f1, norm_div, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (1 + Real.exp (-k * τ)) ^ 2)]
      have he : Real.exp (-k * τ) ≤ (1 + Real.exp (-k * τ)) ^ 2 := by
        nlinarith [Real.exp_pos (-k * τ), sq_nonneg (Real.exp (-k * τ))]
      calc
        1 / (1 + Real.exp (-k * τ)) ^ 2 ≤ 1 / Real.exp (-k * τ) :=
          div_le_div_of_nonneg_left zero_le_one (Real.exp_pos _) he
        _ = Real.exp (k * τ) := by rw [one_div, ← Real.exp_neg, neg_mul, neg_neg]
  have hF₁_tend : Tendsto F₁ atBot (nhds 0) := by
    refine squeeze_zero_norm (a := fun τ ↦ (1 / k) * Real.exp (k * τ)) (fun τ ↦ ?_) ?_
    · simp only [F₁, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (k * (1 + Real.exp (-k * τ))))]
      have he : Real.exp (-k * τ) ≤ 1 + Real.exp (-k * τ) := by linarith
      calc
        1 / (k * (1 + Real.exp (-k * τ))) ≤ 1 / (k * Real.exp (-k * τ)) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity)
            (mul_le_mul_of_nonneg_left he hk.le)
        _ = (1 / k) * Real.exp (k * τ) := by
          rw [one_div, mul_inv, one_div, ← Real.exp_neg, neg_mul, neg_neg]
    · have hmul : Tendsto (fun τ : ℝ ↦ k * τ) atBot atBot := by
        have h1 : Tendsto (fun τ : ℝ ↦ -(k * (-τ))) atBot atBot :=
          tendsto_neg_atTop_atBot.comp
            ((tendsto_id.const_mul_atTop hk).comp tendsto_neg_atBot_atTop)
        simpa using h1
      simpa using (Real.tendsto_exp_atBot.comp hmul).const_mul (1 / k)
  have hftc1 := MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto'
    hF₁_deriv (hg1_int.sub hf1_int) hF₁_tend
  rw [integral_sub hg1_int hf1_int, sub_zero] at hftc1
  have hF₁ξ : F₁ ξ = ((1 / (k * (1 + Real.exp (-k * ξ))) : ℝ) : ℂ) := by simp [F₁]
  rw [hF₁ξ] at hftc1
  -- Step 2: IBP on [0, H] for centerI2
  set E : ℝ → ℂ := fun y ↦ Complex.exp (-(k : ℂ) * ((ξ : ℂ) + Complex.I * (y : ℂ)))
  have hE_ne : ∀ y : ℝ, 1 + E y ≠ 0 := one_add_cexp_neg_mul_ne_zero hk hξ
  set G₁ : ℝ → ℂ := fun y ↦ (Real.exp (-s0 * y) : ℂ) / ((k : ℂ) * (1 + E y))
  set g2 : ℝ → ℂ := fun y ↦
    (1 + Complex.I / (α : ℂ)) * Complex.exp (((-s0 * ξ : ℝ) : ℂ) * Complex.I) *
      (Complex.I * (Complex.exp (lam * ((ξ : ℂ) + (y : ℂ) * Complex.I)) /
        (1 + Complex.exp ((k : ℂ) * ((ξ : ℂ) + (y : ℂ) * Complex.I)))))
  set f2 : ℝ → ℂ := fun y ↦ Complex.I * (Real.exp (-s0 * y) : ℂ) / (1 + E y) ^ 2
  have h1pEk_ne : ∀ y : ℝ, 1 + Complex.exp ((k : ℂ) * ((ξ : ℂ) + (y : ℂ) * Complex.I)) ≠ 0 := by
    intro y h0
    have hexp : Complex.exp ((k : ℂ) * ((ξ : ℂ) + (y : ℂ) * Complex.I)) = -1 :=
      eq_neg_of_add_eq_zero_right h0
    have hnorm : ‖Complex.exp ((k : ℂ) * ((ξ : ℂ) + (y : ℂ) * Complex.I))‖ = 1 := by simp [hexp]
    rw [Complex.norm_exp] at hnorm
    have hre : ((k : ℂ) * ((ξ : ℂ) + (y : ℂ) * Complex.I)).re = k * ξ := by simp
    rw [hre] at hnorm
    have hgt : 1 < Real.exp (k * ξ) := Real.one_lt_exp_iff.mpr (by nlinarith)
    linarith
  have hG₁_deriv : ∀ y : ℝ, HasDerivAt G₁ (g2 y - f2 y) y := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ ↦ (Real.exp (-s0 * t) : ℂ))
        (-(s0 : ℂ) * (Real.exp (-s0 * y) : ℂ)) y := by
      have hr : HasDerivAt (fun t : ℝ ↦ Real.exp (-s0 * t)) (-s0 * Real.exp (-s0 * y)) y := by
        simpa [mul_comm] using ((hasDerivAt_id y).const_mul (-s0)).exp
      simpa using hasDerivAt_ofReal_comp hr
    have hE_d : HasDerivAt E (-(k : ℂ) * Complex.I * E y) y := by
      have hz : HasDerivAt (fun t : ℝ ↦ -(k : ℂ) * ((ξ : ℂ) + Complex.I * (t : ℂ)))
          (-(k : ℂ) * Complex.I) y := by
        have ht : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I y := by
          simpa [mul_comm] using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul Complex.I
        refine ((ht.const_add (ξ : ℂ)).const_mul (-(k : ℂ))).congr_deriv (by ring)
      simpa [E, mul_comm, mul_left_comm, mul_assoc] using hz.cexp
    have hden_d : HasDerivAt (fun t : ℝ ↦ (k : ℂ) * (1 + E t))
        ((k : ℂ) * (-(k : ℂ) * Complex.I * E y)) y :=
      (hE_d.const_add (1 : ℂ)).const_mul (k : ℂ)
    refine (h1.div hden_d (mul_ne_zero hkC (hE_ne y))).congr_deriv ?_
    set z : ℂ := (ξ : ℂ) + (y : ℂ) * Complex.I
    have hz_eq : (ξ : ℂ) + Complex.I * (y : ℂ) = z := by simp [z, mul_comm]
    have hexp_lam : Complex.exp (((-s0 * ξ : ℝ) : ℂ) * Complex.I) * Complex.exp (lam * z) =
        Complex.exp ((k : ℂ) * z) * (Real.exp (-s0 * y) : ℂ) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [lam, z]
      push_cast
      ring_nf; simp only [Complex.I_sq]; ring
    have hexp_inv : Complex.exp ((k : ℂ) * z) * E y = 1 := by
      simp only [E, hz_eq, ← Complex.exp_add]
      have h0 : (k : ℂ) * z + -(k : ℂ) * z = 0 := by ring
      rw [h0, Complex.exp_zero]
    have h_ident : Complex.exp ((k : ℂ) * z) / (1 + Complex.exp ((k : ℂ) * z)) =
        1 / (1 + E y) := by
      rw [div_eq_div_iff (h1pEk_ne y) (hE_ne y)]
      calc
        Complex.exp ((k : ℂ) * z) * (1 + E y)
          = Complex.exp ((k : ℂ) * z) + Complex.exp ((k : ℂ) * z) * E y := by ring
        _ = 1 * (1 + Complex.exp ((k : ℂ) * z)) := by rw [hexp_inv]; ring
    have hg2_simp : g2 y =
        (1 + Complex.I / (α : ℂ)) * Complex.I * (Real.exp (-s0 * y) : ℂ) / (1 + E y) := by
      calc
        g2 y = (1 + Complex.I / (α : ℂ)) * Complex.I *
            (Complex.exp (((-s0 * ξ : ℝ) : ℂ) * Complex.I) * Complex.exp (lam * z)) /
            (1 + Complex.exp ((k : ℂ) * z)) := by simp [g2, z]; ring
        _ = (1 + Complex.I / (α : ℂ)) * Complex.I * (Real.exp (-s0 * y) : ℂ) *
            (Complex.exp ((k : ℂ) * z) / (1 + Complex.exp ((k : ℂ) * z))) := by
            rw [hexp_lam]; ring
        _ = (1 + Complex.I / (α : ℂ)) * Complex.I * (Real.exp (-s0 * y) : ℂ) / (1 + E y) := by
            rw [h_ident]; ring
    have hs0_eq : (s0 : ℂ) = (k : ℂ) / (α : ℂ) := by simp [s0]
    rw [hg2_simp]
    simp only [f2, hs0_eq]
    have h1E : 1 + E y ≠ 0 := hE_ne y
    field_simp [hkC, hαC, h1E]
    ring_nf; simp only [Complex.I_sq]; ring
  have hg2_int : IntervalIntegrable g2 volume 0 H := by
    refine Continuous.intervalIntegrable ?_ 0 H
    have hzc : Continuous fun y : ℝ ↦ (ξ : ℂ) + (y : ℂ) * Complex.I :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact continuous_const.mul (continuous_const.mul
      ((Complex.continuous_exp.comp (continuous_const.mul hzc)).div
        (continuous_const.add (Complex.continuous_exp.comp (continuous_const.mul hzc)))
        h1pEk_ne))
  have hf2_int : IntervalIntegrable f2 volume 0 H := by
    refine Continuous.intervalIntegrable ?_ 0 H
    have hEc : Continuous E := Complex.continuous_exp.comp
      (continuous_const.mul (continuous_const.add
        (continuous_const.mul Complex.continuous_ofReal)))
    exact (continuous_const.mul (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).div
      ((continuous_const.add hEc).pow 2) fun y ↦ pow_ne_zero 2 (hE_ne y)
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ hG₁_deriv y) (hg2_int.sub hf2_int)
  rw [intervalIntegral.integral_sub hg2_int hf2_int] at hftc2
  have hEH : E H = (Real.exp (-k * ξ) : ℂ) := by
    have hexp_arg : -(k : ℂ) * ((ξ : ℂ) + Complex.I * (H : ℂ)) =
        ((-k * ξ : ℝ) : ℂ) - 2 * Real.pi * Complex.I := by
      simp only [H, k]
      push_cast
      field_simp [hsmuC]
      ring
    dsimp only [E]
    rw [hexp_arg, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg,
      Complex.exp_two_pi_mul_I, inv_one, mul_one, Complex.ofReal_exp]
  have hE0 : E 0 = (Real.exp (-k * ξ) : ℂ) := by simp [E, Complex.ofReal_exp]
  have hs0H : -s0 * H = -(2 * Real.pi / α) := by
    simp only [s0, H, k]; field_simp [hsmu.ne', hα.ne']
  have hG₁_diff : G₁ H - G₁ 0 =
      -((1 - (Real.exp (-(2 * Real.pi / α)) : ℂ)) *
        ((1 / (k * (1 + Real.exp (-k * ξ))) : ℝ) : ℂ)) := by
    simp only [G₁, hEH, hE0, hs0H, mul_zero, Real.exp_zero, Complex.ofReal_one]
    have hd : (1 : ℂ) + (Real.exp (-k * ξ) : ℂ) ≠ 0 := by
      have hp : (0 : ℝ) < 1 + Real.exp (-k * ξ) := by positivity
      exact_mod_cast hp.ne'
    push_cast
    field_simp [hkC, hd]
    ring
  rw [hG₁_diff] at hftc2
  -- Step 3: Combine with integral_Iic_exp_div_one_add_exp
  have hrect := integral_Iic_exp_div_one_add_exp hk hξ hlam_re
  have h2pilam : 2 * Real.pi * Complex.I * lam / k =
      2 * Real.pi * Complex.I + ((-(2 * Real.pi / α) : ℝ) : ℂ) := by
    simp only [lam, s0]
    push_cast
    field_simp [hkC, hαC]
    ring_nf; simp only [Complex.I_sq]; ring
  have hpilam : Real.pi * Complex.I * lam / k =
      Real.pi * Complex.I + ((-(Real.pi / α) : ℝ) : ℂ) := by
    simp only [lam, s0]
    push_cast
    field_simp [hkC, hαC]
    ring_nf; simp only [Complex.I_sq]; ring
  have hexp2pi : Complex.exp (2 * Real.pi * Complex.I * lam / k) =
      (Real.exp (-(2 * Real.pi / α)) : ℂ) := by
    rw [h2pilam, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul, Complex.ofReal_exp]
  have hexppi : Complex.exp (Real.pi * Complex.I * lam / k) =
      -(Real.exp (-(Real.pi / α)) : ℂ) := by
    rw [hpilam, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul, Complex.ofReal_exp]
  rw [hexp2pi, hexppi, ← hH_eq] at hrect
  have h1m_pos : 0 < 1 - Real.exp (-(2 * Real.pi / α)) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    have : 0 < 2 * Real.pi / α := by positivity
    linarith
  have h1mC_ne : (1 : ℂ) - (Real.exp (-(2 * Real.pi / α)) : ℂ) ≠ 0 := by
    exact_mod_cast h1m_pos.ne'
  have hg1_int_eq : ∫ τ in Set.Iic ξ, g1 τ =
      (1 + Complex.I / (α : ℂ)) * Complex.exp (((-s0 * ξ : ℝ) : ℂ) * Complex.I) *
        (∫ τ in Set.Iic ξ, Complex.exp (lam * τ) / (1 + Complex.exp ((k : ℂ) * τ))) := by
    simp only [g1, integral_const_mul]
  have hg2_int_eq : ∫ y in (0 : ℝ)..H, g2 y =
      (1 + Complex.I / (α : ℂ)) * Complex.exp (((-s0 * ξ : ℝ) : ℂ) * Complex.I) *
        (Complex.I * ∫ y in (0 : ℝ)..H,
          Complex.exp (lam * ((ξ : ℂ) + (y : ℂ) * Complex.I)) /
            (1 + Complex.exp ((k : ℂ) * ((ξ : ℂ) + (y : ℂ) * Complex.I)))) := by
    simp only [g2, intervalIntegral.integral_const_mul]
  have hi2_eq : centerI2 α μ ξ =
      (((1 + Real.exp (-k * ξ)) ^ 2 : ℝ) : ℂ) * (∫ y in (0 : ℝ)..H, f2 y) := by
    dsimp only [centerI2, f2, E, H, s0, k, smu]
    have hkξ : -2 * Real.sqrt (-μ) * ξ = -(2 * Real.sqrt (-μ)) * ξ := by ring
    rw [hkξ]
    congr 1
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have hkC : -2 * (Real.sqrt (-μ) : ℂ) = -((2 * Real.sqrt (-μ) : ℝ) : ℂ) := by push_cast; ring
    rw [hkC]
  have hrho_rel : (Real.exp (-(Real.pi / α)) : ℂ) /
        (1 - (Real.exp (-(2 * Real.pi / α)) : ℂ)) =
      1 / (centerRho α : ℂ) := by
    have hrhoC : (centerRho α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (centerRho_ne_zero hα)
    rw [div_eq_div_iff h1mC_ne hrhoC, one_mul, centerRho_apply]
    push_cast
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have h0 : (-(Real.pi / α : ℂ)) + (Real.pi / α : ℂ) = 0 := by ring
    have h2 : (-(Real.pi / α : ℂ)) + (-(Real.pi / α : ℂ)) = -(2 * (Real.pi : ℂ) / α) := by ring
    rw [h0, h2, Complex.exp_zero]
  have hf1_val : ∫ τ in Set.Iic ξ, f1 τ =
      (∫ τ in Set.Iic ξ, g1 τ) - ((1 / (k * (1 + Real.exp (-k * ξ))) : ℝ) : ℂ) := by
    linear_combination -hftc1
  have hf2_val : ∫ y in (0 : ℝ)..H, f2 y =
      (∫ y in (0 : ℝ)..H, g2 y) +
        (1 - (Real.exp (-(2 * Real.pi / α)) : ℂ)) *
          ((1 / (k * (1 + Real.exp (-k * ξ))) : ℝ) : ℂ) := by
    linear_combination -hftc2
  rw [hcomb_I, show f1 = _ from rfl, hf1_val, hi2_eq, hf2_val, hg1_int_eq, hg2_int_eq]
  set A1 := ∫ τ in Set.Iic ξ, Complex.exp (lam * τ) / (1 + Complex.exp ((k : ℂ) * τ))
  set A2 := Complex.I * ∫ y in (0 : ℝ)..H,
    Complex.exp (lam * ((ξ : ℂ) + (y : ℂ) * Complex.I)) /
      (1 + Complex.exp ((k : ℂ) * ((ξ : ℂ) + (y : ℂ) * Complex.I)))
  have hA_sum : A1 + A2 / (1 - (Real.exp (-(2 * Real.pi / α)) : ℂ)) =
      (2 * Real.pi * Complex.I / (k : ℂ)) * (1 / (centerRho α : ℂ)) := by
    have hA1 : A1 + A2 / (1 - (Real.exp (-(2 * Real.pi / α)) : ℂ)) =
        ((1 - (Real.exp (-(2 * Real.pi / α)) : ℂ)) * A1 + A2) /
          (1 - (Real.exp (-(2 * Real.pi / α)) : ℂ)) := by
      field_simp [h1mC_ne]
    rw [hA1, hrect]
    have hmul : (-(2 * (Real.pi : ℂ) * Complex.I / (k : ℂ)) * -(Real.exp (-(Real.pi / α)) : ℂ)) /
          (1 - (Real.exp (-(2 * Real.pi / α)) : ℂ)) =
        (2 * (Real.pi : ℂ) * Complex.I / (k : ℂ)) *
          ((Real.exp (-(Real.pi / α)) : ℂ) / (1 - (Real.exp (-(2 * Real.pi / α)) : ℂ))) := by ring
    rw [hmul, hrho_rel]
  have hcancel :
      (((1 + Real.exp (-k * ξ)) ^ 2 : ℝ) : ℂ) *
          ((1 + Complex.I / (α : ℂ)) * Complex.exp (((-s0 * ξ : ℝ) : ℂ) * Complex.I) * A1 -
            ((1 / (k * (1 + Real.exp (-k * ξ))) : ℝ) : ℂ)) +
        (((1 + Real.exp (-k * ξ)) ^ 2 : ℝ) : ℂ) *
          ((1 + Complex.I / (α : ℂ)) * Complex.exp (((-s0 * ξ : ℝ) : ℂ) * Complex.I) * A2 +
            (1 - (Real.exp (-(2 * Real.pi / α)) : ℂ)) *
              ((1 / (k * (1 + Real.exp (-k * ξ))) : ℝ) : ℂ)) /
          (1 - (Real.exp (-(2 * Real.pi / α)) : ℂ)) =
      (((1 + Real.exp (-k * ξ)) ^ 2 : ℝ) : ℂ) *
        (1 + Complex.I / (α : ℂ)) * Complex.exp (((-s0 * ξ : ℝ) : ℂ) * Complex.I) *
        (A1 + A2 / (1 - (Real.exp (-(2 * Real.pi / α)) : ℂ))) := by
    field_simp [h1mC_ne]
    ring
  rw [hcancel, hA_sum]
  have hrhoC : (centerRho α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (centerRho_ne_zero hα)
  have hk_def : -2 * Real.sqrt (-μ) * ξ = -k * ξ := by simp [k, smu]
  have hs0_def : -(2 * Real.sqrt (-μ) / α) * ξ = -s0 * ξ := by simp [s0, k, smu]
  rw [hk_def, hs0_def]
  set P : ℝ := (1 + Real.exp (-k * ξ)) ^ 2
  set Q : ℂ := Complex.exp (((-s0 * ξ : ℝ) : ℂ) * Complex.I)
  have hcast_rhs : ((Real.pi * P / (α * Real.sqrt (-μ) * centerRho α) : ℝ) : ℂ) =
      (Real.pi : ℂ) * (P : ℂ) / ((α : ℂ) * (smu : ℂ) * (centerRho α : ℂ)) := by
    simp [smu]
  rw [hcast_rhs]
  have hk_val : (k : ℂ) = 2 * (smu : ℂ) := by simp [k]
  rw [hk_val]
  field_simp [hαC, hsmuC, hrhoC]
  ring_nf; simp only [Complex.I_sq]; ring

/-- Exact contour-residue formula for `centerIC α μ ξ` when `0 < α`, `μ < 0`, and `0 < ξ`. -/
theorem centerIC_eq {α μ ξ : ℝ} (hα : 0 < α) (hμ : μ < 0) (hξ : 0 < ξ) :
    centerIC α μ ξ =
      Real.pi * (1 + Real.exp (-2 * Real.sqrt (-μ) * ξ)) ^ 2 /
          (α * Real.sqrt (-μ) * centerRho α) *
        (-Real.cos (-(2 * Real.sqrt (-μ) / α) * ξ) -
          α * Real.sin (-(2 * Real.sqrt (-μ) / α) * ξ)) -
      (centerI2 α μ ξ).re / (1 - Real.exp (-(2 * Real.pi / α))) := by
  have h1 : (1 - (Real.exp (-(2 * Real.pi / α)) : ℂ)) =
      ((1 - Real.exp (-(2 * Real.pi / α)) : ℝ) : ℂ) := by push_cast; rfl
  have hc2 := congrArg Complex.re (centerIC_add_I_centerIS_contour hα hμ hξ)
  rw [h1, Complex.exp_ofReal_mul_I] at hc2
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, one_mul, Complex.ofReal_im, sub_self, add_zero, Complex.div_ofReal_re,
    Complex.neg_re, Complex.one_re, Complex.add_im, Complex.neg_im, Complex.one_im,
    Complex.mul_im] at hc2
  linarith

/-- Exact contour-residue formula for `centerIS α μ ξ` when `0 < α`, `μ < 0`, and `0 < ξ`. -/
theorem centerIS_eq {α μ ξ : ℝ} (hα : 0 < α) (hμ : μ < 0) (hξ : 0 < ξ) :
    centerIS α μ ξ =
      Real.pi * (1 + Real.exp (-2 * Real.sqrt (-μ) * ξ)) ^ 2 /
          (α * Real.sqrt (-μ) * centerRho α) *
        (α * Real.cos (-(2 * Real.sqrt (-μ) / α) * ξ) -
          Real.sin (-(2 * Real.sqrt (-μ) / α) * ξ)) -
      (centerI2 α μ ξ).im / (1 - Real.exp (-(2 * Real.pi / α))) := by
  have h1 : (1 - (Real.exp (-(2 * Real.pi / α)) : ℂ)) =
      ((1 - Real.exp (-(2 * Real.pi / α)) : ℝ) : ℂ) := by push_cast; rfl
  have hc := congrArg Complex.im (centerIC_add_I_centerIS_contour hα hμ hξ)
  rw [h1, Complex.exp_ofReal_mul_I] at hc
  simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.I_re,
    zero_mul, Complex.I_im, one_mul, Complex.ofReal_re, Complex.div_ofReal_im,
    Complex.mul_re, Complex.neg_im, Complex.one_im, Complex.add_re, Complex.neg_re,
    Complex.one_re] at hc
  linarith

/-- Exact contour-residue formula for `centerJC α μ ξ` when `0 < α`, `μ < 0`, and `0 < ξ`. -/
theorem centerJC_eq {α μ ξ : ℝ} (hα : 0 < α) (hμ : μ < 0) (hξ : 0 < ξ) :
    centerJC α μ ξ =
      Real.pi * (1 + Real.exp (-2 * Real.sqrt (-μ) * ξ)) ^ 2 /
          (2 * α ^ 2 * Real.sqrt (-μ) * centerRho α) *
        (α * Real.cos (-(2 * Real.sqrt (-μ) / α) * ξ) -
           Real.sin (-(2 * Real.sqrt (-μ) / α) * ξ)) -
      (centerJ2 α μ ξ).re / (1 - Real.exp (-(2 * Real.pi / α))) := by
  have hj2 := congrArg Complex.re (centerJ2_eq_sub_centerI2 hα hμ hξ)
  have hi_div : (Complex.I / (2 * (α : ℂ))) = Complex.I * ((1 / (2 * α) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hi_div] at hj2
  simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, zero_mul, Complex.I_im, one_mul, Complex.ofReal_im, sub_zero,
    Complex.mul_im] at hj2
  have hsmu : 0 < Real.sqrt (-μ) := Real.sqrt_pos.mpr (neg_pos.mpr hμ)
  rw [centerJC_eq_add_centerIS hα hμ ξ, centerIS_eq hα hμ hξ, hj2]
  set E2pi : ℝ := Real.exp (-(2 * Real.pi / α))
  have h1m : 1 - E2pi ≠ 0 := by
    have hp : 0 < 2 * Real.pi / α := by positivity
    exact (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
  have hrho : centerRho α ≠ 0 := centerRho_ne_zero hα
  field_simp [hα.ne', hsmu.ne', h1m, hrho]
  ring

/-- Exact contour-residue formula for `centerJS α μ ξ` when `0 < α`, `μ < 0`, and `0 < ξ`. -/
theorem centerJS_eq {α μ ξ : ℝ} (hα : 0 < α) (hμ : μ < 0) (hξ : 0 < ξ) :
    centerJS α μ ξ =
      Real.pi * (1 + Real.exp (-2 * Real.sqrt (-μ) * ξ)) ^ 2 /
          (2 * α ^ 2 * Real.sqrt (-μ) * centerRho α) *
        (Real.cos (-(2 * Real.sqrt (-μ) / α) * ξ) +
          α * Real.sin (-(2 * Real.sqrt (-μ) / α) * ξ)) -
      (centerJ2 α μ ξ).im / (1 - Real.exp (-(2 * Real.pi / α))) := by
  have hj2 := congrArg Complex.im (centerJ2_eq_sub_centerI2 hα hμ hξ)
  have hi_div : (Complex.I / (2 * (α : ℂ))) = Complex.I * ((1 / (2 * α) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hi_div] at hj2
  simp only [Complex.sub_im, Complex.neg_im, Complex.ofReal_im, neg_zero, zero_sub,
    Complex.mul_im, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul,
    Complex.ofReal_re, zero_add, sub_zero] at hj2
  have hsmu : 0 < Real.sqrt (-μ) := Real.sqrt_pos.mpr (neg_pos.mpr hμ)
  rw [centerJS_eq_neg_centerIC hα hμ ξ, centerIC_eq hα hμ hξ, hj2]
  set E2pi : ℝ := Real.exp (-(2 * Real.pi / α))
  have h1m : 1 - E2pi ≠ 0 := by
    have hp : 0 < 2 * Real.pi / α := by positivity
    exact (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
  have hrho : centerRho α ≠ 0 := centerRho_ne_zero hα
  field_simp [hα.ne', hsmu.ne', h1m, hrho]
  ring

end Papers.arxiv_1907_07470

end
