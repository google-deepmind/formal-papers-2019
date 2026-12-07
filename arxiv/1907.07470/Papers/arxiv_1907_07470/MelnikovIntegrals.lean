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

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_1907_07470.ContourBase

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Melnikov Contour Integrals and Determinant Non-Degeneracy (Appendix 6.2)

This module defines and evaluates the full-line Melnikov integrals `melnikovICC`, `melnikovICS`,
`melnikovIC`, and `melnikovIS`, the `2 × 3` Melnikov derivative matrix `melnikovMatrix`, and its
`(s, Ω)` column submatrix `melnikovCol23Matrix` for `arXiv:1907.07470v2`. Using integration by
parts on `ℝ` and the rectangular simple-pole contour identity from `ContourBase`, we derive the
closed-form residue formulas on `0 < s₀ < 2 √(-μ) / α`, evaluate the zero-speed case `s₀ = 0`,
and establish strict positivity of `det(melnikovCol23Matrix)` and invertibility across the full
codimension-two regime `0 ≤ s₀ < 2 √(-μ) / α`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1907_07470.melnikovICC`, `melnikovICS`, `melnikovIC`, `melnikovIS`: full-line
  Melnikov integrals for the codimension-two bifurcation analysis.
* `Papers.arxiv_1907_07470.melnikovMatrix`, `melnikovCol23Matrix`: full `2 × 3` Melnikov
  derivative matrix with respect to `(c, s, Ω)` and its `2 × 2` `(s, Ω)` submatrix.
* `Papers.arxiv_1907_07470.integrable_melnikovIC_integrand`, `integrable_melnikovIS_integrand`,
  `integrable_melnikovICC_integrand`, `integrable_melnikovICS_integrand`: full-line integrability
  on `ℝ` for `|α s₀| < 2 √(-μ)` and `μ < 0`.
* `Papers.arxiv_1907_07470.melnikovICC_add_I_melnikovICS_eq`, `melnikovICC_eq_of_IC_IS`,
  `melnikovICS_eq_of_IC_IS`: integration-by-parts reduction of `(I_{CC}, I_{CS})` to `(I_C, I_S)`.
* `Papers.arxiv_1907_07470.melnikovIC_zero`, `melnikovIS_zero`, `melnikovICC_zero`,
  `melnikovICS_zero`, `melnikovMatrix_zero`: exact evaluations at zero speed `s₀ = 0`.
* `Papers.arxiv_1907_07470.melnikovIC_eq`, `melnikovIS_eq`, `melnikovICC_eq`, `melnikovICS_eq`:
  closed-form contour-residue formulas for `0 < s₀ < 2 √(-μ) / α`.
* `Papers.arxiv_1907_07470.melnikovCol23Matrix_det_eq`, `melnikov_sq_sum_eq`,
  `melnikovCol23Matrix_det_pos`, `melnikovCol23Matrix_isUnit`: determinant identities, strict
  positivity, and invertibility across `0 ≤ s₀ < 2 √(-μ) / α`.

## Source correspondence

* Appendix 6.2, `\eqref{eq:melnikov integral}`, `\eqref{eq:splitting function}`,
  `\eqref{eq:melnikovzerospeed}` (`main.tex:1109-1152`) of
  `arXiv:1907.07470v2`.

## Source notes

* In `main.tex:1135` (`arXiv:1907.07470v2`), the first numerator
  term of `I_{CS}` omits a leading minus sign (`-(1 - α^2)` rather than `(1 - α^2)`); see
  `melnikovICS_eq` and `melnikovICS_paper_sign_counterexample`.
* In `main.tex:1141` (`arXiv:1907.07470v2`), the display formula
  for `(α I_S - I_C)^2 + (I_S + α I_C)^2` omits the positive denominator
  `4 μ^2 (1 + exp(2 π s₀ / √(-μ)) - 2 exp(π s₀ / √(-μ)) cos(π α s₀ / √(-μ)))`; see
  `melnikov_sq_sum_eq` and `melnikov_sq_sum_paper_denom_counterexample`.
-/

public section

namespace Papers.arxiv_1907_07470

open MeasureTheory Set Filter

/-- Melnikov integral `I_{CC}` for the codimension-two bifurcation analysis. -/
noncomputable def melnikovICC (α μ s0 : ℝ) : ℝ :=
  ∫ ξ : ℝ,
    (1 - Real.exp (2 * Real.sqrt (-μ) * ξ)) *
      Real.exp (α * s0 * ξ + 2 * Real.sqrt (-μ) * ξ) * Real.cos (-s0 * ξ) /
      (1 + Real.exp (2 * Real.sqrt (-μ) * ξ)) ^ 3

/-- Unapplied equation lemma for `melnikovICC`. -/
theorem melnikovICC_def :
    melnikovICC = fun α μ s0 ↦
      ∫ ξ : ℝ,
        (1 - Real.exp (2 * Real.sqrt (-μ) * ξ)) *
          Real.exp (α * s0 * ξ + 2 * Real.sqrt (-μ) * ξ) * Real.cos (-s0 * ξ) /
          (1 + Real.exp (2 * Real.sqrt (-μ) * ξ)) ^ 3 := by rfl

/-- Pointwise evaluation of `melnikovICC`. -/
@[simp]
theorem melnikovICC_apply (α μ s0 : ℝ) :
    melnikovICC α μ s0 =
      ∫ ξ : ℝ,
        (1 - Real.exp (2 * Real.sqrt (-μ) * ξ)) *
          Real.exp (α * s0 * ξ + 2 * Real.sqrt (-μ) * ξ) * Real.cos (-s0 * ξ) /
          (1 + Real.exp (2 * Real.sqrt (-μ) * ξ)) ^ 3 := by rfl

/-- Melnikov integral `I_{CS}` for the codimension-two bifurcation analysis. -/
noncomputable def melnikovICS (α μ s0 : ℝ) : ℝ :=
  ∫ ξ : ℝ,
    (1 - Real.exp (2 * Real.sqrt (-μ) * ξ)) *
      Real.exp (α * s0 * ξ + 2 * Real.sqrt (-μ) * ξ) * Real.sin (-s0 * ξ) /
      (1 + Real.exp (2 * Real.sqrt (-μ) * ξ)) ^ 3

/-- Unapplied equation lemma for `melnikovICS`. -/
theorem melnikovICS_def :
    melnikovICS = fun α μ s0 ↦
      ∫ ξ : ℝ,
        (1 - Real.exp (2 * Real.sqrt (-μ) * ξ)) *
          Real.exp (α * s0 * ξ + 2 * Real.sqrt (-μ) * ξ) * Real.sin (-s0 * ξ) /
          (1 + Real.exp (2 * Real.sqrt (-μ) * ξ)) ^ 3 := by rfl

/-- Pointwise evaluation of `melnikovICS`. -/
@[simp]
theorem melnikovICS_apply (α μ s0 : ℝ) :
    melnikovICS α μ s0 =
      ∫ ξ : ℝ,
        (1 - Real.exp (2 * Real.sqrt (-μ) * ξ)) *
          Real.exp (α * s0 * ξ + 2 * Real.sqrt (-μ) * ξ) * Real.sin (-s0 * ξ) /
          (1 + Real.exp (2 * Real.sqrt (-μ) * ξ)) ^ 3 := by rfl

/-- Melnikov integral `I_C` for the codimension-two bifurcation analysis. -/
noncomputable def melnikovIC (α μ s0 : ℝ) : ℝ :=
  ∫ ξ : ℝ,
    Real.exp (α * s0 * ξ) * Real.cos (-s0 * ξ) /
      ((1 + Real.exp (2 * Real.sqrt (-μ) * ξ)) * (1 + Real.exp (-2 * Real.sqrt (-μ) * ξ)))

/-- Unapplied equation lemma for `melnikovIC`. -/
theorem melnikovIC_def :
    melnikovIC = fun α μ s0 ↦
      ∫ ξ : ℝ,
        Real.exp (α * s0 * ξ) * Real.cos (-s0 * ξ) /
          ((1 + Real.exp (2 * Real.sqrt (-μ) * ξ)) *
            (1 + Real.exp (-2 * Real.sqrt (-μ) * ξ))) := by rfl

/-- Pointwise evaluation of `melnikovIC`. -/
@[simp]
theorem melnikovIC_apply (α μ s0 : ℝ) :
    melnikovIC α μ s0 =
      ∫ ξ : ℝ,
        Real.exp (α * s0 * ξ) * Real.cos (-s0 * ξ) /
          ((1 + Real.exp (2 * Real.sqrt (-μ) * ξ)) *
            (1 + Real.exp (-2 * Real.sqrt (-μ) * ξ))) := by rfl

/-- Melnikov integral `I_S` for the codimension-two bifurcation analysis. -/
noncomputable def melnikovIS (α μ s0 : ℝ) : ℝ :=
  ∫ ξ : ℝ,
    Real.exp (α * s0 * ξ) * Real.sin (-s0 * ξ) /
      ((1 + Real.exp (2 * Real.sqrt (-μ) * ξ)) * (1 + Real.exp (-2 * Real.sqrt (-μ) * ξ)))

/-- Unapplied equation lemma for `melnikovIS`. -/
theorem melnikovIS_def :
    melnikovIS = fun α μ s0 ↦
      ∫ ξ : ℝ,
        Real.exp (α * s0 * ξ) * Real.sin (-s0 * ξ) /
          ((1 + Real.exp (2 * Real.sqrt (-μ) * ξ)) *
            (1 + Real.exp (-2 * Real.sqrt (-μ) * ξ))) := by rfl

/-- Pointwise evaluation of `melnikovIS`. -/
@[simp]
theorem melnikovIS_apply (α μ s0 : ℝ) :
    melnikovIS α μ s0 =
      ∫ ξ : ℝ,
        Real.exp (α * s0 * ξ) * Real.sin (-s0 * ξ) /
          ((1 + Real.exp (2 * Real.sqrt (-μ) * ξ)) *
            (1 + Real.exp (-2 * Real.sqrt (-μ) * ξ))) := by rfl

/-- Submatrix formed by the second and third columns `(s, Ω)` of the Melnikov derivative matrix. -/
noncomputable def melnikovCol23Matrix (α μ s0 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![α * Real.sqrt (-μ) * melnikovIS α μ s0 - Real.sqrt (-μ) * melnikovIC α μ s0,
      melnikovIS α μ s0 + α * melnikovIC α μ s0],
    ![-α * Real.sqrt (-μ) * melnikovIC α μ s0 - Real.sqrt (-μ) * melnikovIS α μ s0,
      -melnikovIC α μ s0 + α * melnikovIS α μ s0]]

/-- Unapplied equation lemma for `melnikovCol23Matrix`. -/
theorem melnikovCol23Matrix_def :
    melnikovCol23Matrix = fun α μ s0 ↦
      Matrix.of ![![α * Real.sqrt (-μ) * melnikovIS α μ s0 - Real.sqrt (-μ) * melnikovIC α μ s0,
          melnikovIS α μ s0 + α * melnikovIC α μ s0],
        ![-α * Real.sqrt (-μ) * melnikovIC α μ s0 - Real.sqrt (-μ) * melnikovIS α μ s0,
          -melnikovIC α μ s0 + α * melnikovIS α μ s0]] := by rfl

/-- Pointwise evaluation of `melnikovCol23Matrix`. -/
@[simp]
theorem melnikovCol23Matrix_apply (α μ s0 : ℝ) :
    melnikovCol23Matrix α μ s0 =
      Matrix.of ![![α * Real.sqrt (-μ) * melnikovIS α μ s0 - Real.sqrt (-μ) * melnikovIC α μ s0,
          melnikovIS α μ s0 + α * melnikovIC α μ s0],
        ![-α * Real.sqrt (-μ) * melnikovIC α μ s0 - Real.sqrt (-μ) * melnikovIS α μ s0,
          -melnikovIC α μ s0 + α * melnikovIS α μ s0]] := by rfl


/-- Full `2 × 3` Melnikov derivative matrix `M_η(η₀)` with respect to `(c, s, Ω)`
(`\eqref{eq:melnikov integral}`). -/
noncomputable def melnikovMatrix (α β μ s0 : ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![β * melnikovICC α μ s0,
      α * Real.sqrt (-μ) * melnikovIS α μ s0 - Real.sqrt (-μ) * melnikovIC α μ s0,
      melnikovIS α μ s0 + α * melnikovIC α μ s0],
    ![β * melnikovICS α μ s0,
      -α * Real.sqrt (-μ) * melnikovIC α μ s0 - Real.sqrt (-μ) * melnikovIS α μ s0,
      -melnikovIC α μ s0 + α * melnikovIS α μ s0]]

/-- Unapplied equation lemma for `melnikovMatrix`. -/
theorem melnikovMatrix_def :
    melnikovMatrix = fun α β μ s0 ↦
      Matrix.of ![![β * melnikovICC α μ s0,
          α * Real.sqrt (-μ) * melnikovIS α μ s0 - Real.sqrt (-μ) * melnikovIC α μ s0,
          melnikovIS α μ s0 + α * melnikovIC α μ s0],
        ![β * melnikovICS α μ s0,
          -α * Real.sqrt (-μ) * melnikovIC α μ s0 - Real.sqrt (-μ) * melnikovIS α μ s0,
          -melnikovIC α μ s0 + α * melnikovIS α μ s0]] := by rfl

/-- Pointwise evaluation of `melnikovMatrix`. -/
@[simp]
theorem melnikovMatrix_apply (α β μ s0 : ℝ) :
    melnikovMatrix α β μ s0 =
      Matrix.of ![![β * melnikovICC α μ s0,
          α * Real.sqrt (-μ) * melnikovIS α μ s0 - Real.sqrt (-μ) * melnikovIC α μ s0,
          melnikovIS α μ s0 + α * melnikovIC α μ s0],
        ![β * melnikovICS α μ s0,
          -α * Real.sqrt (-μ) * melnikovIC α μ s0 - Real.sqrt (-μ) * melnikovIS α μ s0,
          -melnikovIC α μ s0 + α * melnikovIS α μ s0]] := by rfl

/-- The second and third columns of `melnikovMatrix` form `melnikovCol23Matrix`. -/
theorem melnikovMatrix_submatrix_succ (α β μ s0 : ℝ) :
    (melnikovMatrix α β μ s0).submatrix id Fin.succ = melnikovCol23Matrix α μ s0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-! ## Full-Line Integrability -/

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ (f t : ℂ)) (f' : ℂ) x :=
  (Complex.ofRealCLM.hasFDerivAt).comp_hasDerivAt x hf

private lemma ofReal_integral_add_I_mul {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    ((∫ x, f x : ℝ) : ℂ) + Complex.I * ((∫ x, g x : ℝ) : ℂ) =
      ∫ x, ((f x : ℂ) + Complex.I * (g x : ℂ)) := by
  have hfC : Integrable (fun x ↦ (f x : ℂ)) := Complex.ofRealCLM.integrable_comp hf
  have hgC : Integrable (fun x ↦ (g x : ℂ)) := Complex.ofRealCLM.integrable_comp hg
  rw [integral_add hfC (hgC.const_mul Complex.I), integral_const_mul]
  simp [integral_complex_ofReal]

private lemma two_sqrt_neg_pos {μ : ℝ} (hμ : μ < 0) : 0 < 2 * Real.sqrt (-μ) := by
  have h : 0 < Real.sqrt (-μ) := Real.sqrt_pos.mpr (neg_pos.mpr hμ)
  positivity

private lemma div_one_add_exp_mul_neg (a k ξ : ℝ) :
    a / ((1 + Real.exp (k * ξ)) * (1 + Real.exp (-k * ξ))) =
      a * Real.exp (k * ξ) / (1 + Real.exp (k * ξ)) ^ 2 := by
  have he : Real.exp (k * ξ) * Real.exp (-k * ξ) = 1 := by
    rw [← Real.exp_add]
    have h0 : k * ξ + -k * ξ = 0 := by ring
    rw [h0, Real.exp_zero]
  have hd1 : 0 < (1 + Real.exp (k * ξ)) * (1 + Real.exp (-k * ξ)) := by positivity
  have hd2 : 0 < (1 + Real.exp (k * ξ)) ^ 2 := by positivity
  rw [div_eq_div_iff hd1.ne' hd2.ne']
  linear_combination -a * (1 + Real.exp (k * ξ)) * he

private lemma integrable_of_le_exp_split {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : r₂ < 0)
    {f : ℝ → ℝ} (hf : Continuous f)
    (hbot : ∀ ξ ≤ 0, |f ξ| ≤ Real.exp (r₁ * ξ))
    (htop : ∀ ξ, 0 < ξ → |f ξ| ≤ Real.exp (r₂ * ξ)) :
    Integrable f := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_exp_mul_Iic hr₁ 0).mono' hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with ξ hξ
    simpa [Real.norm_eq_abs] using hbot ξ hξ
  · refine (integrableOn_exp_mul_Ioi hr₂ 0).mono' hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    simpa [Real.norm_eq_abs] using htop ξ hξ

private lemma tendsto_zero_of_norm_le_exp_atBot {E : Type*} [SeminormedAddCommGroup E]
    {r : ℝ} (hr : 0 < r) (C : ℝ) {f : ℝ → E} (hb : ∀ ξ, ‖f ξ‖ ≤ C * Real.exp (r * ξ)) :
    Tendsto f atBot (nhds 0) := by
  refine squeeze_zero_norm hb ?_
  have hmul : Tendsto (fun ξ : ℝ ↦ r * ξ) atBot atBot := by
    have h1 : Tendsto (fun ξ : ℝ ↦ -(r * (-ξ))) atBot atBot :=
      tendsto_neg_atTop_atBot.comp
        ((tendsto_id.const_mul_atTop hr).comp tendsto_neg_atBot_atTop)
    simpa using h1
  simpa using (Real.tendsto_exp_atBot.comp hmul).const_mul C

private lemma tendsto_zero_of_norm_le_exp_atTop {E : Type*} [SeminormedAddCommGroup E]
    {r : ℝ} (hr : r < 0) (C : ℝ) {f : ℝ → E} (hb : ∀ ξ, ‖f ξ‖ ≤ C * Real.exp (r * ξ)) :
    Tendsto f atTop (nhds 0) := by
  refine squeeze_zero_norm hb ?_
  have hmul : Tendsto (fun ξ : ℝ ↦ r * ξ) atTop atBot := by
    have h1 : Tendsto (fun ξ : ℝ ↦ -((-r) * ξ)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (neg_pos.mpr hr))
    simpa using h1
  simpa using (Real.tendsto_exp_atBot.comp hmul).const_mul C

private lemma integrable_melnikov_quad_aux {α μ s0 : ℝ} (hμ : μ < 0)
    (hs0 : |α * s0| < 2 * Real.sqrt (-μ)) {trig : ℝ → ℝ}
    (htrig_cont : Continuous trig) (htrig_le : ∀ ξ, |trig ξ| ≤ 1) :
    Integrable (fun ξ : ℝ ↦
      Real.exp (α * s0 * ξ) * trig ξ /
        ((1 + Real.exp (2 * Real.sqrt (-μ) * ξ)) *
          (1 + Real.exp (-2 * Real.sqrt (-μ) * ξ)))) := by
  set k : ℝ := 2 * Real.sqrt (-μ)
  have hk : 0 < k := two_sqrt_neg_pos hμ
  have habs := abs_lt.mp hs0
  refine integrable_of_le_exp_split (r₁ := α * s0 + k) (r₂ := α * s0 - k)
    (by linarith) (by linarith) ?_ (fun ξ _ ↦ ?_) (fun ξ hξ ↦ ?_)
  · refine ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul htrig_cont).div
      ?_ fun ξ ↦ by positivity
    exact (continuous_const.add (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).mul
      (continuous_const.add (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  · have hnk : -2 * Real.sqrt (-μ) * ξ = -(k * ξ) := by ring
    have hd_pos : 0 < (1 + Real.exp (k * ξ)) * (1 + Real.exp (-(k * ξ))) := by positivity
    rw [hnk, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hd_pos]
    have hden : Real.exp (-(k * ξ)) ≤ (1 + Real.exp (k * ξ)) * (1 + Real.exp (-(k * ξ))) := by
      nlinarith [Real.exp_pos (k * ξ), Real.exp_pos (-(k * ξ))]
    calc
      Real.exp (α * s0 * ξ) * |trig ξ| /
          ((1 + Real.exp (k * ξ)) * (1 + Real.exp (-(k * ξ))))
        ≤ Real.exp (α * s0 * ξ) * 1 / Real.exp (-(k * ξ)) := by
          refine div_le_div₀ (by positivity) ?_ (Real.exp_pos _) hden
          exact mul_le_mul_of_nonneg_left (htrig_le ξ) (Real.exp_pos _).le
      _ = Real.exp ((α * s0 + k) * ξ) := by
          rw [mul_one, div_eq_mul_inv, ← Real.exp_neg, neg_neg, ← Real.exp_add]; ring_nf
  · have hnk : -2 * Real.sqrt (-μ) * ξ = -(k * ξ) := by ring
    have he_gt : 1 < Real.exp (k * ξ) := Real.one_lt_exp_iff.mpr (mul_pos hk hξ)
    have hd_pos : 0 < (1 + Real.exp (k * ξ)) * (1 + Real.exp (-(k * ξ))) := by positivity
    rw [hnk, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hd_pos]
    have hden : Real.exp (k * ξ) ≤ (1 + Real.exp (k * ξ)) * (1 + Real.exp (-(k * ξ))) := by
      nlinarith [Real.exp_pos (k * ξ), Real.exp_pos (-(k * ξ))]
    calc
      Real.exp (α * s0 * ξ) * |trig ξ| /
          ((1 + Real.exp (k * ξ)) * (1 + Real.exp (-(k * ξ))))
        ≤ Real.exp (α * s0 * ξ) * 1 / Real.exp (k * ξ) := by
          refine div_le_div₀ (by positivity) ?_ (zero_lt_one.trans he_gt) hden
          exact mul_le_mul_of_nonneg_left (htrig_le ξ) (Real.exp_pos _).le
      _ = Real.exp ((α * s0 - k) * ξ) := by
          rw [mul_one, ← Real.exp_sub]; ring_nf

private lemma integrable_melnikov_cubic_aux {α μ s0 : ℝ} (hμ : μ < 0)
    (hs0 : |α * s0| < 2 * Real.sqrt (-μ)) {trig : ℝ → ℝ}
    (htrig_cont : Continuous trig) (htrig_le : ∀ ξ, |trig ξ| ≤ 1) :
    Integrable (fun ξ : ℝ ↦
      (1 - Real.exp (2 * Real.sqrt (-μ) * ξ)) *
        Real.exp (α * s0 * ξ + 2 * Real.sqrt (-μ) * ξ) * trig ξ /
        (1 + Real.exp (2 * Real.sqrt (-μ) * ξ)) ^ 3) := by
  set k : ℝ := 2 * Real.sqrt (-μ)
  have hk : 0 < k := two_sqrt_neg_pos hμ
  have habs := abs_lt.mp hs0
  refine integrable_of_le_exp_split (r₁ := α * s0 + k) (r₂ := α * s0 - k)
    (by linarith) (by linarith) ?_ (fun ξ hξ ↦ ?_) (fun ξ hξ ↦ ?_)
  · refine (((continuous_const.sub (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).mul
        (Real.continuous_exp.comp ((continuous_const.mul continuous_id).add
          (continuous_const.mul continuous_id)))).mul htrig_cont).div ?_
      fun ξ ↦ by positivity
    exact (continuous_const.add (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).pow 3
  · have hd_pos : 0 < (1 + Real.exp (k * ξ)) ^ 3 := by positivity
    have he_le : Real.exp (k * ξ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hk.le hξ)
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (Real.exp_pos (α * s0 * ξ + k * ξ)),
      abs_of_pos hd_pos]
    have h1m : |1 - Real.exp (k * ξ)| ≤ 1 + Real.exp (k * ξ) := by
      rw [abs_of_nonneg (sub_nonneg.mpr he_le)]
      linarith [Real.exp_pos (k * ξ)]
    have hden : 1 + Real.exp (k * ξ) ≤ (1 + Real.exp (k * ξ)) ^ 3 := by
      have hp := Real.exp_pos (k * ξ)
      nlinarith [sq_nonneg (Real.exp (k * ξ)), mul_pos hp (sq_pos_of_pos hp)]
    calc
      |1 - Real.exp (k * ξ)| * Real.exp (α * s0 * ξ + k * ξ) * |trig ξ| /
          (1 + Real.exp (k * ξ)) ^ 3
        ≤ (1 + Real.exp (k * ξ)) * Real.exp (α * s0 * ξ + k * ξ) * 1 /
            (1 + Real.exp (k * ξ)) := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) hden
          exact mul_le_mul (mul_le_mul_of_nonneg_right h1m (Real.exp_pos _).le)
            (htrig_le ξ) (abs_nonneg _) (by positivity)
      _ = Real.exp ((α * s0 + k) * ξ) := by
          have hd : 1 + Real.exp (k * ξ) ≠ 0 := by positivity
          have hexp : Real.exp (α * s0 * ξ + k * ξ) = Real.exp ((α * s0 + k) * ξ) := by ring_nf
          rw [hexp]; field_simp [hd]
  · have hd_pos : 0 < (1 + Real.exp (k * ξ)) ^ 3 := by positivity
    have he_gt : 1 < Real.exp (k * ξ) := Real.one_lt_exp_iff.mpr (mul_pos hk hξ)
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (Real.exp_pos (α * s0 * ξ + k * ξ)),
      abs_of_pos hd_pos]
    have h1m : |1 - Real.exp (k * ξ)| ≤ 1 + Real.exp (k * ξ) := by
      rw [abs_of_neg (sub_neg.mpr he_gt)]
      linarith
    have hden : (1 + Real.exp (k * ξ)) * Real.exp (k * ξ) ^ 2 ≤ (1 + Real.exp (k * ξ)) ^ 3 := by
      have hp := Real.exp_pos (k * ξ)
      nlinarith [sq_nonneg (Real.exp (k * ξ)), mul_pos hp (sq_pos_of_pos hp)]
    calc
      |1 - Real.exp (k * ξ)| * Real.exp (α * s0 * ξ + k * ξ) * |trig ξ| /
          (1 + Real.exp (k * ξ)) ^ 3
        ≤ (1 + Real.exp (k * ξ)) * Real.exp (α * s0 * ξ + k * ξ) * 1 /
            ((1 + Real.exp (k * ξ)) * Real.exp (k * ξ) ^ 2) := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) hden
          exact mul_le_mul (mul_le_mul_of_nonneg_right h1m (Real.exp_pos _).le)
            (htrig_le ξ) (abs_nonneg _) (by positivity)
      _ = Real.exp ((α * s0 - k) * ξ) := by
          have hd : 1 + Real.exp (k * ξ) ≠ 0 := by positivity
          have he2 : Real.exp (k * ξ) ^ 2 = Real.exp (2 * k * ξ) := by
            rw [sq, ← Real.exp_add]; ring_nf
          rw [mul_one, mul_div_mul_left _ _ hd, he2, ← Real.exp_sub]; ring_nf

/-- Full-line integrability of the `melnikovIC` integrand for `μ < 0` and
`|α * s0| < 2 * √(-μ)`. -/
theorem integrable_melnikovIC_integrand {α μ s0 : ℝ} (hμ : μ < 0)
    (hs0 : |α * s0| < 2 * Real.sqrt (-μ)) :
    Integrable (fun ξ : ℝ ↦
      Real.exp (α * s0 * ξ) * Real.cos (-s0 * ξ) /
        ((1 + Real.exp (2 * Real.sqrt (-μ) * ξ)) *
          (1 + Real.exp (-2 * Real.sqrt (-μ) * ξ)))) := by
  exact integrable_melnikov_quad_aux hμ hs0
    (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    fun _ ↦ Real.abs_cos_le_one _

/-- Full-line integrability of the `melnikovIS` integrand for `μ < 0` and
`|α * s0| < 2 * √(-μ)`. -/
theorem integrable_melnikovIS_integrand {α μ s0 : ℝ} (hμ : μ < 0)
    (hs0 : |α * s0| < 2 * Real.sqrt (-μ)) :
    Integrable (fun ξ : ℝ ↦
      Real.exp (α * s0 * ξ) * Real.sin (-s0 * ξ) /
        ((1 + Real.exp (2 * Real.sqrt (-μ) * ξ)) *
          (1 + Real.exp (-2 * Real.sqrt (-μ) * ξ)))) := by
  exact integrable_melnikov_quad_aux hμ hs0
    (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    fun _ ↦ Real.abs_sin_le_one _

/-- Full-line integrability of the `melnikovICC` integrand for `μ < 0` and
`|α * s0| < 2 * √(-μ)`. -/
theorem integrable_melnikovICC_integrand {α μ s0 : ℝ} (hμ : μ < 0)
    (hs0 : |α * s0| < 2 * Real.sqrt (-μ)) :
    Integrable (fun ξ : ℝ ↦
      (1 - Real.exp (2 * Real.sqrt (-μ) * ξ)) *
        Real.exp (α * s0 * ξ + 2 * Real.sqrt (-μ) * ξ) * Real.cos (-s0 * ξ) /
        (1 + Real.exp (2 * Real.sqrt (-μ) * ξ)) ^ 3) := by
  exact integrable_melnikov_cubic_aux hμ hs0
    (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    fun _ ↦ Real.abs_cos_le_one _

/-- Full-line integrability of the `melnikovICS` integrand for `μ < 0` and
`|α * s0| < 2 * √(-μ)`. -/
theorem integrable_melnikovICS_integrand {α μ s0 : ℝ} (hμ : μ < 0)
    (hs0 : |α * s0| < 2 * Real.sqrt (-μ)) :
    Integrable (fun ξ : ℝ ↦
      (1 - Real.exp (2 * Real.sqrt (-μ) * ξ)) *
        Real.exp (α * s0 * ξ + 2 * Real.sqrt (-μ) * ξ) * Real.sin (-s0 * ξ) /
        (1 + Real.exp (2 * Real.sqrt (-μ) * ξ)) ^ 3) := by
  exact integrable_melnikov_cubic_aux hμ hs0
    (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    fun _ ↦ Real.abs_sin_le_one _

/-! ## Integration-by-Parts Reduction of `(melnikovICC, melnikovICS)` -/

private lemma cexp_melnikov_arg (α μ s0 ξ : ℝ) :
    Complex.exp ((((α : ℂ) - Complex.I) * (s0 : ℂ) + 2 * (Real.sqrt (-μ) : ℂ)) * ξ) =
      (Real.exp (α * s0 * ξ) : ℂ) * (Real.exp (2 * Real.sqrt (-μ) * ξ) : ℂ) *
        ((Real.cos (-s0 * ξ) : ℂ) + (Real.sin (-s0 * ξ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_ofReal_mul_I, Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma melnikov_g1_pointwise (α μ s0 ξ : ℝ) :
    ((Real.exp (α * s0 * ξ) * Real.cos (-s0 * ξ) /
        ((1 + Real.exp (2 * Real.sqrt (-μ) * ξ)) *
          (1 + Real.exp (-2 * Real.sqrt (-μ) * ξ))) : ℝ) : ℂ) +
      Complex.I * ((Real.exp (α * s0 * ξ) * Real.sin (-s0 * ξ) /
        ((1 + Real.exp (2 * Real.sqrt (-μ) * ξ)) *
          (1 + Real.exp (-2 * Real.sqrt (-μ) * ξ))) : ℝ) : ℂ) =
      Complex.exp ((((α : ℂ) - Complex.I) * (s0 : ℂ) + 2 * (Real.sqrt (-μ) : ℂ)) * ξ) /
        (1 + (Real.exp (2 * Real.sqrt (-μ) * ξ) : ℂ)) ^ 2 := by
  have hnk : -2 * Real.sqrt (-μ) * ξ = -(2 * Real.sqrt (-μ)) * ξ := by ring
  rw [hnk, div_one_add_exp_mul_neg, div_one_add_exp_mul_neg, cexp_melnikov_arg]
  push_cast
  ring

private lemma melnikov_g2_pointwise (α μ s0 ξ : ℝ) :
    (((1 - Real.exp (2 * Real.sqrt (-μ) * ξ)) *
        Real.exp (α * s0 * ξ + 2 * Real.sqrt (-μ) * ξ) * Real.cos (-s0 * ξ) /
        (1 + Real.exp (2 * Real.sqrt (-μ) * ξ)) ^ 3 : ℝ) : ℂ) +
      Complex.I * (((1 - Real.exp (2 * Real.sqrt (-μ) * ξ)) *
        Real.exp (α * s0 * ξ + 2 * Real.sqrt (-μ) * ξ) * Real.sin (-s0 * ξ) /
        (1 + Real.exp (2 * Real.sqrt (-μ) * ξ)) ^ 3 : ℝ) : ℂ) =
      (1 - (Real.exp (2 * Real.sqrt (-μ) * ξ) : ℂ)) *
        Complex.exp ((((α : ℂ) - Complex.I) * (s0 : ℂ) + 2 * (Real.sqrt (-μ) : ℂ)) * ξ) /
        (1 + (Real.exp (2 * Real.sqrt (-μ) * ξ) : ℂ)) ^ 3 := by
  rw [Real.exp_add, cexp_melnikov_arg]
  push_cast
  ring

private lemma integrable_melnikov_g1 {α μ s0 : ℝ} (hμ : μ < 0)
    (hs0 : |α * s0| < 2 * Real.sqrt (-μ)) :
    Integrable (fun ξ : ℝ ↦
      Complex.exp ((((α : ℂ) - Complex.I) * (s0 : ℂ) + 2 * (Real.sqrt (-μ) : ℂ)) * ξ) /
        (1 + (Real.exp (2 * Real.sqrt (-μ) * ξ) : ℂ)) ^ 2) := by
  have hc := Complex.ofRealCLM.integrable_comp (integrable_melnikovIC_integrand hμ hs0)
  have hs := (Complex.ofRealCLM.integrable_comp
    (integrable_melnikovIS_integrand hμ hs0)).const_mul Complex.I
  refine (hc.add hs).congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
  simpa only [Pi.add_apply, Complex.ofRealCLM_apply] using melnikov_g1_pointwise α μ s0 ξ

private lemma melnikovIC_add_I_melnikovIS_integral {α μ s0 : ℝ} (hμ : μ < 0)
    (hs0 : |α * s0| < 2 * Real.sqrt (-μ)) :
    (melnikovIC α μ s0 : ℂ) + Complex.I * (melnikovIS α μ s0 : ℂ) =
      ∫ ξ : ℝ,
        Complex.exp ((((α : ℂ) - Complex.I) * (s0 : ℂ) + 2 * (Real.sqrt (-μ) : ℂ)) * ξ) /
          (1 + (Real.exp (2 * Real.sqrt (-μ) * ξ) : ℂ)) ^ 2 := by
  rw [melnikovIC_apply, melnikovIS_apply,
    ofReal_integral_add_I_mul (integrable_melnikovIC_integrand hμ hs0)
      (integrable_melnikovIS_integrand hμ hs0)]
  exact integral_congr_ae (Filter.Eventually.of_forall (melnikov_g1_pointwise α μ s0))

private lemma melnikovICC_add_I_melnikovICS_integral {α μ s0 : ℝ} (hμ : μ < 0)
    (hs0 : |α * s0| < 2 * Real.sqrt (-μ)) :
    (melnikovICC α μ s0 : ℂ) + Complex.I * (melnikovICS α μ s0 : ℂ) =
      ∫ ξ : ℝ,
        (1 - (Real.exp (2 * Real.sqrt (-μ) * ξ) : ℂ)) *
          Complex.exp ((((α : ℂ) - Complex.I) * (s0 : ℂ) + 2 * (Real.sqrt (-μ) : ℂ)) * ξ) /
          (1 + (Real.exp (2 * Real.sqrt (-μ) * ξ) : ℂ)) ^ 3 := by
  rw [melnikovICC_apply, melnikovICS_apply,
    ofReal_integral_add_I_mul (integrable_melnikovICC_integrand hμ hs0)
      (integrable_melnikovICS_integrand hμ hs0)]
  exact integral_congr_ae (Filter.Eventually.of_forall (melnikov_g2_pointwise α μ s0))

/-- Complex integration-by-parts identity reducing `melnikovICC + i * melnikovICS` to
`melnikovIC + i * melnikovIS` on `|α * s0| < 2 * √(-μ)` for `μ < 0`. -/
theorem melnikovICC_add_I_melnikovICS_eq {α μ s0 : ℝ} (hμ : μ < 0)
    (hs0 : |α * s0| < 2 * Real.sqrt (-μ)) :
    ((melnikovICC α μ s0 : ℂ) + Complex.I * (melnikovICS α μ s0 : ℂ)) =
      -(((α : ℂ) - Complex.I) * (s0 : ℂ) / (2 * (Real.sqrt (-μ) : ℂ))) *
        ((melnikovIC α μ s0 : ℂ) + Complex.I * (melnikovIS α μ s0 : ℂ)) := by
  set smu : ℝ := Real.sqrt (-μ)
  have hsmu : 0 < smu := Real.sqrt_pos.mpr (neg_pos.mpr hμ)
  set k : ℝ := 2 * smu
  have hk : 0 < k := by positivity
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have habs := abs_lt.mp hs0
  set lam : ℂ := ((α : ℂ) - Complex.I) * (s0 : ℂ)
  set H₂ : ℝ → ℂ := fun ξ ↦
    Complex.exp ((lam + (k : ℂ)) * ξ) / ((k : ℂ) * (1 + (Real.exp (k * ξ) : ℂ)) ^ 2)
  set g₁ : ℝ → ℂ := fun ξ ↦
    Complex.exp ((lam + (k : ℂ)) * ξ) / (1 + (Real.exp (k * ξ) : ℂ)) ^ 2
  set g₂ : ℝ → ℂ := fun ξ ↦
    (1 - (Real.exp (k * ξ) : ℂ)) * Complex.exp ((lam + (k : ℂ)) * ξ) /
      (1 + (Real.exp (k * ξ) : ℂ)) ^ 3
  have hderiv : ∀ ξ : ℝ, HasDerivAt H₂ (g₂ ξ + (lam / (k : ℂ)) * g₁ ξ) ξ := by
    intro ξ
    have hc_id : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 ξ := by
      simpa using hasDerivAt_ofReal_comp (hasDerivAt_id' ξ)
    have hnum : HasDerivAt (fun t : ℝ ↦ Complex.exp ((lam + (k : ℂ)) * t))
        ((lam + (k : ℂ)) * Complex.exp ((lam + (k : ℂ)) * ξ)) ξ :=
      (hc_id.const_mul (lam + (k : ℂ))).cexp.congr_deriv (by ring)
    have hexpR : HasDerivAt (fun t : ℝ ↦ (Real.exp (k * t) : ℂ))
        ((k : ℂ) * (Real.exp (k * ξ) : ℂ)) ξ := by
      have hr : HasDerivAt (fun t : ℝ ↦ Real.exp (k * t)) (k * Real.exp (k * ξ)) ξ :=
        ((hasDerivAt_id' ξ).const_mul k).exp.congr_deriv (by ring)
      simpa using hasDerivAt_ofReal_comp hr
    have hden : HasDerivAt (fun t : ℝ ↦ (k : ℂ) * (1 + (Real.exp (k * t) : ℂ)) ^ 2)
        ((k : ℂ) * (2 * (1 + (Real.exp (k * ξ) : ℂ)) * ((k : ℂ) * (Real.exp (k * ξ) : ℂ)))) ξ := by
      simpa [pow_one] using ((hexpR.const_add (1 : ℂ)).pow 2).const_mul (k : ℂ)
    have h1E : (1 : ℂ) + (Real.exp (k * ξ) : ℂ) ≠ 0 := by
      have hp : (0 : ℝ) < 1 + Real.exp (k * ξ) := by positivity
      exact_mod_cast hp.ne'
    refine (hnum.div hden (mul_ne_zero hkC (pow_ne_zero 2 h1E))).congr_deriv ?_
    simp only [g₁, g₂]
    set EL : ℂ := Complex.exp ((lam + (k : ℂ)) * ξ)
    set E : ℂ := (Real.exp (k * ξ) : ℂ)
    field_simp [hkC, h1E]
    ring
  have hg₁_int : Integrable g₁ := by
    refine (integrable_melnikov_g1 hμ hs0).congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
    have hkC_eq : (k : ℂ) = 2 * (Real.sqrt (-μ) : ℂ) := by simp [k, smu]
    simp [g₁, lam, hkC_eq, k, smu]
  have hg₂_int : Integrable g₂ := by
    have hc := Complex.ofRealCLM.integrable_comp (integrable_melnikovICC_integrand hμ hs0)
    have hs := (Complex.ofRealCLM.integrable_comp
      (integrable_melnikovICS_integrand hμ hs0)).const_mul Complex.I
    refine (hc.add hs).congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
    have hkC_eq : (k : ℂ) = 2 * (Real.sqrt (-μ) : ℂ) := by simp [k, smu]
    simpa only [Pi.add_apply, Complex.ofRealCLM_apply, g₂, lam, hkC_eq, k, smu] using
      melnikov_g2_pointwise α μ s0 ξ
  have hre : ∀ ξ : ℝ, ((lam + (k : ℂ)) * (ξ : ℂ)).re = (α * s0 + k) * ξ := by
    intro ξ; simp [lam]
  have hbot : Tendsto H₂ atBot (nhds 0) := by
    refine tendsto_zero_of_norm_le_exp_atBot (r := α * s0 + k) (by linarith) (1 / k) fun ξ ↦ ?_
    have hden_eq : (k : ℂ) * (1 + (Real.exp (k * ξ) : ℂ)) ^ 2 =
        ((k * (1 + Real.exp (k * ξ)) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    simp only [H₂, norm_div, Complex.norm_exp, hre, hden_eq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < k * (1 + Real.exp (k * ξ)) ^ 2)]
    have hge : k ≤ k * (1 + Real.exp (k * ξ)) ^ 2 := by
      have hp := Real.exp_pos (k * ξ)
      nlinarith [sq_nonneg (Real.exp (k * ξ))]
    calc
      Real.exp ((α * s0 + k) * ξ) / (k * (1 + Real.exp (k * ξ)) ^ 2)
        ≤ Real.exp ((α * s0 + k) * ξ) / k :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le hk hge
      _ = 1 / k * Real.exp ((α * s0 + k) * ξ) := by ring
  have htop : Tendsto H₂ atTop (nhds 0) := by
    refine tendsto_zero_of_norm_le_exp_atTop (r := α * s0 - k) (by linarith) (1 / k) fun ξ ↦ ?_
    have hden_eq : (k : ℂ) * (1 + (Real.exp (k * ξ) : ℂ)) ^ 2 =
        ((k * (1 + Real.exp (k * ξ)) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    simp only [H₂, norm_div, Complex.norm_exp, hre, hden_eq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < k * (1 + Real.exp (k * ξ)) ^ 2)]
    have hge : k * Real.exp (k * ξ) ^ 2 ≤ k * (1 + Real.exp (k * ξ)) ^ 2 := by
      nlinarith [Real.exp_pos (k * ξ), hk]
    calc
      Real.exp ((α * s0 + k) * ξ) / (k * (1 + Real.exp (k * ξ)) ^ 2)
        ≤ Real.exp ((α * s0 + k) * ξ) / (k * Real.exp (k * ξ) ^ 2) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hge
      _ = 1 / k * Real.exp ((α * s0 - k) * ξ) := by
          have he : Real.exp ((α * s0 + k) * ξ) =
              Real.exp ((α * s0 - k) * ξ) * Real.exp (k * ξ) ^ 2 := by
            rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
          have hp : Real.exp (k * ξ) ≠ 0 := (Real.exp_pos _).ne'
          rw [he]; field_simp [hk.ne', hp]
  have hftc := MeasureTheory.integral_of_hasDerivAt_of_tendsto
    hderiv (hg₂_int.add (hg₁_int.const_mul _)) hbot htop
  rw [integral_add hg₂_int (hg₁_int.const_mul _), integral_const_mul, sub_self] at hftc
  have h1 : ∫ ξ, g₁ ξ = (melnikovIC α μ s0 : ℂ) + Complex.I * (melnikovIS α μ s0 : ℂ) := by
    rw [melnikovIC_add_I_melnikovIS_integral hμ hs0]
    congr 1; ext ξ
    have hkC_eq : (k : ℂ) = 2 * (Real.sqrt (-μ) : ℂ) := by simp [k, smu]
    simp [g₁, lam, hkC_eq, k, smu]
  have h2 : ∫ ξ, g₂ ξ = (melnikovICC α μ s0 : ℂ) + Complex.I * (melnikovICS α μ s0 : ℂ) := by
    rw [melnikovICC_add_I_melnikovICS_integral hμ hs0]
    congr 1; ext ξ
    have hkC_eq : (k : ℂ) = 2 * (Real.sqrt (-μ) : ℂ) := by simp [k, smu]
    simp [g₂, lam, hkC_eq, k, smu]
  rw [h1, h2] at hftc
  have hk_val : (k : ℂ) = 2 * (Real.sqrt (-μ) : ℂ) := by simp [k, smu]
  dsimp only [lam] at hftc
  rw [hk_val] at hftc
  linear_combination hftc

/-- Real-part corollary expressing `melnikovICC` in terms of `melnikovIC` and `melnikovIS`. -/
theorem melnikovICC_eq_of_IC_IS {α μ s0 : ℝ} (hμ : μ < 0)
    (hs0 : |α * s0| < 2 * Real.sqrt (-μ)) :
    melnikovICC α μ s0 =
      -(s0 / (2 * Real.sqrt (-μ))) * (α * melnikovIC α μ s0 + melnikovIS α μ s0) := by
  have hc := melnikovICC_add_I_melnikovICS_eq hμ hs0
  have hfac : -(((α : ℂ) - Complex.I) * (s0 : ℂ) / (2 * (Real.sqrt (-μ) : ℂ))) =
      ((-(s0 / (2 * Real.sqrt (-μ))) : ℝ) : ℂ) * ((α : ℂ) - Complex.I) := by
    push_cast; ring
  rw [hfac] at hc
  have hre := congrArg Complex.re hc
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.I_re, Complex.I_im] at hre
  linear_combination hre

/-- Imaginary-part corollary expressing `melnikovICS` in terms of `melnikovIC` and `melnikovIS`. -/
theorem melnikovICS_eq_of_IC_IS {α μ s0 : ℝ} (hμ : μ < 0)
    (hs0 : |α * s0| < 2 * Real.sqrt (-μ)) :
    melnikovICS α μ s0 =
      s0 / (2 * Real.sqrt (-μ)) * (melnikovIC α μ s0 - α * melnikovIS α μ s0) := by
  have hc := melnikovICC_add_I_melnikovICS_eq hμ hs0
  have hfac : -(((α : ℂ) - Complex.I) * (s0 : ℂ) / (2 * (Real.sqrt (-μ) : ℂ))) =
      ((-(s0 / (2 * Real.sqrt (-μ))) : ℝ) : ℂ) * ((α : ℂ) - Complex.I) := by
    push_cast; ring
  rw [hfac] at hc
  have him := congrArg Complex.im hc
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.I_re, Complex.I_im] at him
  linear_combination him

/-! ## Zero-Speed Evaluations (`s0 = 0`) -/

/-- At zero speed `s0 = 0`, `melnikovIC α μ 0 = 1 / (2 * √(-μ))` for `μ < 0`. -/
theorem melnikovIC_zero {α μ : ℝ} (hμ : μ < 0) :
    melnikovIC α μ 0 = 1 / (2 * Real.sqrt (-μ)) := by
  set smu : ℝ := Real.sqrt (-μ)
  have hsmu : 0 < smu := Real.sqrt_pos.mpr (neg_pos.mpr hμ)
  set k : ℝ := 2 * smu
  have hk : 0 < k := by positivity
  set u : ℝ → ℝ := fun ξ ↦ 1 / (k * (1 + Real.exp (-k * ξ)))
  set u' : ℝ → ℝ := fun ξ ↦ 1 / ((1 + Real.exp (k * ξ)) * (1 + Real.exp (-k * ξ)))
  have hderiv : ∀ ξ : ℝ, HasDerivAt u (u' ξ) ξ := by
    intro ξ
    have hexp : HasDerivAt (fun t ↦ Real.exp (-k * t)) (-k * Real.exp (-k * ξ)) ξ :=
      ((hasDerivAt_id' ξ).const_mul (-k)).exp.congr_deriv (by ring)
    have hden : HasDerivAt (fun t ↦ k * (1 + Real.exp (-k * t)))
        (k * (-k * Real.exp (-k * ξ))) ξ := (hexp.const_add 1).const_mul k
    have hd_pos : 0 < 1 + Real.exp (-k * ξ) := by positivity
    refine ((hasDerivAt_const ξ (1 : ℝ)).div hden (by positivity)).congr_deriv ?_
    have hu' : u' ξ = Real.exp (-k * ξ) / (1 + Real.exp (-k * ξ)) ^ 2 := by
      have h1 := div_one_add_exp_mul_neg 1 (-k) ξ
      have hneg : - -k * ξ = k * ξ := by ring
      rw [hneg, one_mul] at h1
      simpa [u', mul_comm] using h1
    rw [hu']
    set E : ℝ := Real.exp (-k * ξ)
    have h1E : 1 + E ≠ 0 := hd_pos.ne'
    field_simp [hk.ne', h1E]
    ring
  have hu'_int : Integrable u' := by
    have hs0 : |α * (0 : ℝ)| < 2 * Real.sqrt (-μ) := by simp [smu, hsmu]
    refine (integrable_melnikovIC_integrand hμ hs0).congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
    simp only [u', k, smu, mul_zero, zero_mul, Real.exp_zero, neg_zero, Real.cos_zero, mul_one]
    have hnk : -2 * Real.sqrt (-μ) * ξ = -(2 * Real.sqrt (-μ)) * ξ := by ring
    rw [hnk]
  have hbot : Tendsto u atBot (nhds 0) := by
    refine tendsto_zero_of_norm_le_exp_atBot hk (1 / k) fun ξ ↦ ?_
    rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < u ξ)]
    have hge : k * Real.exp (-k * ξ) ≤ k * (1 + Real.exp (-k * ξ)) := by linarith
    calc
      1 / (k * (1 + Real.exp (-k * ξ)))
        ≤ 1 / (k * Real.exp (-k * ξ)) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) hge
      _ = 1 / k * Real.exp (k * ξ) := by
          rw [one_div, mul_inv, one_div, ← Real.exp_neg, neg_mul, neg_neg]
  have htop : Tendsto u atTop (nhds (1 / k)) := by
    have hexp0 : Tendsto (fun ξ : ℝ ↦ Real.exp (-k * ξ)) atTop (nhds 0) :=
      tendsto_zero_of_norm_le_exp_atTop (r := -k) (by linarith) 1 fun ξ ↦ by
        simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hden_tend : Tendsto (fun ξ : ℝ ↦ k * (1 + Real.exp (-k * ξ))) atTop (nhds k) := by
      simpa using (hexp0.const_add (1 : ℝ)).const_mul k
    exact tendsto_const_nhds.div hden_tend hk.ne'
  have hftc := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv hu'_int hbot htop
  rw [sub_zero] at hftc
  have heq : melnikovIC α μ 0 = ∫ ξ, u' ξ := by
    rw [melnikovIC_apply]
    congr 1; ext ξ
    simp only [u', k, smu, mul_zero, zero_mul, Real.exp_zero, neg_zero, Real.cos_zero, mul_one]
    have hnk : -2 * Real.sqrt (-μ) * ξ = -(2 * Real.sqrt (-μ)) * ξ := by ring
    rw [hnk]
  rw [heq, hftc]

/-- At zero speed `s0 = 0`, `melnikovIS α μ 0 = 0`. -/
theorem melnikovIS_zero (α μ : ℝ) : melnikovIS α μ 0 = 0 := by
  simp [melnikovIS_apply]

/-- At zero speed `s0 = 0`, `melnikovICC α μ 0 = 0`. -/
theorem melnikovICC_zero (α μ : ℝ) : melnikovICC α μ 0 = 0 := by
  by_cases hμ : μ < 0
  · have hs0 : |α * (0 : ℝ)| < 2 * Real.sqrt (-μ) := by
      have hsmu : 0 < Real.sqrt (-μ) := Real.sqrt_pos.mpr (neg_pos.mpr hμ)
      simp [hsmu]
    rw [melnikovICC_eq_of_IC_IS hμ hs0]
    ring
  · have h0 : Real.sqrt (-μ) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
    simp [melnikovICC_apply, h0]

/-- At zero speed `s0 = 0`, `melnikovICS α μ 0 = 0`. -/
theorem melnikovICS_zero (α μ : ℝ) : melnikovICS α μ 0 = 0 := by
  simp [melnikovICS_apply]

/-- Explicit zero-speed evaluation of `melnikovMatrix α β μ 0` (`\eqref{eq:melnikovzerospeed}`). -/
theorem melnikovMatrix_zero {α β μ : ℝ} (hμ : μ < 0) :
    melnikovMatrix α β μ 0 =
      Matrix.of ![![0, -(1 / 2), α / (2 * Real.sqrt (-μ))],
        ![0, -(α / 2), -(1 / (2 * Real.sqrt (-μ)))]] := by
  have hsmu : Real.sqrt (-μ) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hμ)).ne'
  rw [melnikovMatrix_apply, melnikovICC_zero, melnikovICS_zero, melnikovIS_zero,
    melnikovIC_zero hμ]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hsmu]

/-! ## Contour Residue Evaluation for `0 < s0 < 2 * √(-μ) / α` -/

private lemma melnikovDenom_pos {μ s0 : ℝ} (hμ : μ < 0) (hs0_pos : 0 < s0) (α : ℝ) :
    0 < 1 + Real.exp (2 * Real.pi * s0 / Real.sqrt (-μ)) -
      2 * Real.exp (Real.pi * s0 / Real.sqrt (-μ)) *
        Real.cos (Real.pi * α * s0 / Real.sqrt (-μ)) := by
  have hsmu : 0 < Real.sqrt (-μ) := Real.sqrt_pos.mpr (neg_pos.mpr hμ)
  set E1 : ℝ := Real.exp (Real.pi * s0 / Real.sqrt (-μ))
  have hE1_gt : 1 < E1 := Real.one_lt_exp_iff.mpr (by positivity)
  have hE2 : Real.exp (2 * Real.pi * s0 / Real.sqrt (-μ)) = E1 ^ 2 := by
    dsimp only [E1]
    rw [sq, ← Real.exp_add]
    congr 1; ring
  have hcos : Real.cos (Real.pi * α * s0 / Real.sqrt (-μ)) ≤ 1 := Real.cos_le_one _
  have hle : 2 * E1 * Real.cos (Real.pi * α * s0 / Real.sqrt (-μ)) ≤ 2 * E1 * 1 :=
    mul_le_mul_of_nonneg_left hcos (by linarith)
  have hsq : 0 < (E1 - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hE1_gt)
  rw [hE2]
  linarith

private lemma abs_mul_lt_two_sqrt_neg {α μ s0 : ℝ} (hα : 0 < α) (hs0_pos : 0 < s0)
    (hs0_lt : s0 < 2 * Real.sqrt (-μ) / α) :
    |α * s0| < 2 * Real.sqrt (-μ) := by
  rw [abs_of_pos (mul_pos hα hs0_pos), mul_comm]
  exact (lt_div_iff₀ hα).mp hs0_lt

private lemma melnikovIC_add_I_melnikovIS_ibp {α μ s0 : ℝ} (hα : 0 < α) (hμ : μ < 0)
    (hs0_pos : 0 < s0) (hs0_lt : s0 < 2 * Real.sqrt (-μ) / α) :
    (melnikovIC α μ s0 : ℂ) + Complex.I * (melnikovIS α μ s0 : ℂ) =
      (((α : ℂ) - Complex.I) * (s0 : ℂ) / (2 * (Real.sqrt (-μ) : ℂ))) *
        ∫ ξ : ℝ,
          Complex.exp (((α : ℂ) - Complex.I) * (s0 : ℂ) * ξ) /
            (1 + Complex.exp (((2 * Real.sqrt (-μ) : ℝ) : ℂ) * ξ)) := by
  set smu : ℝ := Real.sqrt (-μ)
  have hsmu : 0 < smu := Real.sqrt_pos.mpr (neg_pos.mpr hμ)
  set k : ℝ := 2 * smu
  have hk : 0 < k := by positivity
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  set lam : ℂ := ((α : ℂ) - Complex.I) * (s0 : ℂ)
  have hlam_re : lam.re = α * s0 := by simp [lam]
  have hre₀ : 0 < lam.re := by rw [hlam_re]; positivity
  have hre₁ : lam.re < k := by rw [hlam_re, mul_comm]; exact (lt_div_iff₀ hα).mp hs0_lt
  have hs0_abs : |α * s0| < 2 * Real.sqrt (-μ) := abs_mul_lt_two_sqrt_neg hα hs0_pos hs0_lt
  set F₁ : ℝ → ℂ := fun ξ ↦ Complex.exp (lam * ξ) / ((k : ℂ) * (1 + (Real.exp (k * ξ) : ℂ)))
  set f₀ : ℝ → ℂ := fun ξ ↦ Complex.exp (lam * ξ) / (1 + Complex.exp ((k : ℂ) * ξ))
  set g₁ : ℝ → ℂ := fun ξ ↦
    Complex.exp ((lam + (k : ℂ)) * ξ) / (1 + (Real.exp (k * ξ) : ℂ)) ^ 2
  have hF₁_deriv : ∀ ξ : ℝ, HasDerivAt F₁ ((lam / (k : ℂ)) * f₀ ξ - g₁ ξ) ξ := by
    intro ξ
    have hc_id : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 ξ := by
      simpa using hasDerivAt_ofReal_comp (hasDerivAt_id' ξ)
    have hnum : HasDerivAt (fun t : ℝ ↦ Complex.exp (lam * t)) (lam * Complex.exp (lam * ξ)) ξ :=
      (hc_id.const_mul lam).cexp.congr_deriv (by ring)
    have hexpR : HasDerivAt (fun t : ℝ ↦ (Real.exp (k * t) : ℂ))
        ((k : ℂ) * (Real.exp (k * ξ) : ℂ)) ξ := by
      have hr : HasDerivAt (fun t : ℝ ↦ Real.exp (k * t)) (k * Real.exp (k * ξ)) ξ :=
        ((hasDerivAt_id' ξ).const_mul k).exp.congr_deriv (by ring)
      simpa using hasDerivAt_ofReal_comp hr
    have hden : HasDerivAt (fun t : ℝ ↦ (k : ℂ) * (1 + (Real.exp (k * t) : ℂ)))
        ((k : ℂ) * ((k : ℂ) * (Real.exp (k * ξ) : ℂ))) ξ :=
      (hexpR.const_add (1 : ℂ)).const_mul (k : ℂ)
    have h1E : (1 : ℂ) + (Real.exp (k * ξ) : ℂ) ≠ 0 := by
      have hp : (0 : ℝ) < 1 + Real.exp (k * ξ) := by positivity
      exact_mod_cast hp.ne'
    refine (hnum.div hden (mul_ne_zero hkC h1E)).congr_deriv ?_
    have hexp_k : Complex.exp ((k : ℂ) * (ξ : ℂ)) = (Real.exp (k * ξ) : ℂ) := by
      rw [← Complex.ofReal_mul, Complex.ofReal_exp]
    have hexp_lk : Complex.exp ((lam + (k : ℂ)) * (ξ : ℂ)) =
        Complex.exp (lam * ξ) * (Real.exp (k * ξ) : ℂ) := by
      rw [add_mul, Complex.exp_add, hexp_k]
    simp only [f₀, g₁, hexp_k, hexp_lk]
    set EL : ℂ := Complex.exp (lam * ξ)
    set E : ℂ := (Real.exp (k * ξ) : ℂ)
    field_simp [hkC, h1E]
  have hf₀_int : Integrable f₀ := integrable_cexp_div_one_add_cexp hre₀ hre₁
  have hg₁_int : Integrable g₁ := by
    refine (integrable_melnikov_g1 hμ hs0_abs).congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
    have hkC_eq : (k : ℂ) = 2 * (Real.sqrt (-μ) : ℂ) := by simp [k, smu]
    simp [g₁, lam, hkC_eq, k, smu]
  have hre_x : ∀ ξ : ℝ, (lam * (ξ : ℂ)).re = α * s0 * ξ := by
    intro ξ; simp [lam]
  have hF₁_bot : Tendsto F₁ atBot (nhds 0) := by
    refine tendsto_zero_of_norm_le_exp_atBot (r := α * s0) (mul_pos hα hs0_pos) (1 / k) fun ξ ↦ ?_
    have hden_eq : (k : ℂ) * (1 + (Real.exp (k * ξ) : ℂ)) =
        ((k * (1 + Real.exp (k * ξ)) : ℝ) : ℂ) := by push_cast; rfl
    simp only [F₁, norm_div, Complex.norm_exp, hre_x, hden_eq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < k * (1 + Real.exp (k * ξ)))]
    have hge : k ≤ k * (1 + Real.exp (k * ξ)) := by nlinarith [Real.exp_pos (k * ξ), hk]
    calc
      Real.exp (α * s0 * ξ) / (k * (1 + Real.exp (k * ξ)))
        ≤ Real.exp (α * s0 * ξ) / k :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le hk hge
      _ = 1 / k * Real.exp (α * s0 * ξ) := by ring
  have hF₁_top : Tendsto F₁ atTop (nhds 0) := by
    refine tendsto_zero_of_norm_le_exp_atTop (r := α * s0 - k)
      (by linarith [hlam_re ▸ hre₁]) (1 / k) fun ξ ↦ ?_
    have hden_eq : (k : ℂ) * (1 + (Real.exp (k * ξ) : ℂ)) =
        ((k * (1 + Real.exp (k * ξ)) : ℝ) : ℂ) := by push_cast; rfl
    simp only [F₁, norm_div, Complex.norm_exp, hre_x, hden_eq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < k * (1 + Real.exp (k * ξ)))]
    have hge : k * Real.exp (k * ξ) ≤ k * (1 + Real.exp (k * ξ)) := by linarith
    calc
      Real.exp (α * s0 * ξ) / (k * (1 + Real.exp (k * ξ)))
        ≤ Real.exp (α * s0 * ξ) / (k * Real.exp (k * ξ)) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hge
      _ = 1 / k * Real.exp ((α * s0 - k) * ξ) := by
          have he : Real.exp (α * s0 * ξ) =
              Real.exp ((α * s0 - k) * ξ) * Real.exp (k * ξ) := by
            rw [← Real.exp_add]; congr 1; ring
          have hp : Real.exp (k * ξ) ≠ 0 := (Real.exp_pos _).ne'
          rw [he]; field_simp [hk.ne', hp]
  have hftc := MeasureTheory.integral_of_hasDerivAt_of_tendsto
    hF₁_deriv ((hf₀_int.const_mul _).sub hg₁_int) hF₁_bot hF₁_top
  rw [integral_sub (hf₀_int.const_mul _) hg₁_int, integral_const_mul, sub_self] at hftc
  have h1 : (melnikovIC α μ s0 : ℂ) + Complex.I * (melnikovIS α μ s0 : ℂ) = ∫ ξ, g₁ ξ := by
    rw [melnikovIC_add_I_melnikovIS_integral hμ hs0_abs]
    congr 1; ext ξ
    have hkC_eq : (k : ℂ) = 2 * (Real.sqrt (-μ) : ℂ) := by simp [k, smu]
    simp [g₁, lam, hkC_eq, k, smu]
  have hlam_k : lam / (k : ℂ) = ((α : ℂ) - Complex.I) * (s0 : ℂ) / (2 * (Real.sqrt (-μ) : ℂ)) := by
    simp [lam, k, smu]
  rw [h1]
  rw [hlam_k] at hftc
  dsimp only [f₀, lam, k, smu] at hftc
  linear_combination -hftc

private lemma melnikovIC_add_I_melnikovIS_eq {α μ s0 : ℝ} (hα : 0 < α) (hμ : μ < 0)
    (hs0_pos : 0 < s0) (hs0_lt : s0 < 2 * Real.sqrt (-μ) / α) :
    (melnikovIC α μ s0 : ℂ) + Complex.I * (melnikovIS α μ s0 : ℂ) =
      ((Real.pi * s0 * Real.exp (Real.pi * s0 / (2 * Real.sqrt (-μ))) / (2 * μ) /
          (1 + Real.exp (2 * Real.pi * s0 / Real.sqrt (-μ)) -
            2 * Real.exp (Real.pi * s0 / Real.sqrt (-μ)) *
              Real.cos (Real.pi * α * s0 / Real.sqrt (-μ))) : ℝ) : ℂ) *
        (1 + (α : ℂ) * Complex.I) *
        ((((1 - Real.exp (Real.pi * s0 / Real.sqrt (-μ))) *
              Real.cos (Real.pi * α * s0 / (2 * Real.sqrt (-μ))) : ℝ) : ℂ) +
          Complex.I *
            (((1 + Real.exp (Real.pi * s0 / Real.sqrt (-μ))) *
              Real.sin (Real.pi * α * s0 / (2 * Real.sqrt (-μ))) : ℝ) : ℂ)) := by
  set smu : ℝ := Real.sqrt (-μ)
  have hsmu : 0 < smu := Real.sqrt_pos.mpr (neg_pos.mpr hμ)
  have hsmuC : (smu : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsmu.ne'
  have hμC : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne
  set k : ℝ := 2 * smu
  have hk : 0 < k := by positivity
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  set lam : ℂ := ((α : ℂ) - Complex.I) * (s0 : ℂ)
  have hlam_re : lam.re = α * s0 := by simp [lam]
  have hre₀ : 0 < lam.re := by rw [hlam_re]; positivity
  have hre₁ : lam.re < k := by rw [hlam_re, mul_comm]; exact (lt_div_iff₀ hα).mp hs0_lt
  set f₀ : ℝ → ℂ := fun ξ ↦ Complex.exp (lam * ξ) / (1 + Complex.exp ((k : ℂ) * ξ))
  have hg₁_val : (melnikovIC α μ s0 : ℂ) + Complex.I * (melnikovIS α μ s0 : ℂ) =
      (lam / (k : ℂ)) * ∫ ξ, f₀ ξ := by
    rw [melnikovIC_add_I_melnikovIS_ibp hα hμ hs0_pos hs0_lt]
    have hk_val : (k : ℂ) = 2 * (Real.sqrt (-μ) : ℂ) := by simp [k, smu]
    simp [lam, f₀, hk_val, k, smu]
  have hrect := integral_univ_exp_div_one_add_exp hk hre₀ hre₁
  set σ : ℝ := Real.pi * s0 / (2 * smu)
  set φ : ℝ := Real.pi * α * s0 / (2 * smu)
  set E0 : ℝ := Real.exp σ
  set E1 : ℝ := Real.exp (Real.pi * s0 / smu)
  set E2 : ℝ := Real.exp (2 * Real.pi * s0 / smu)
  set D : ℝ := 1 + E2 - 2 * E1 * Real.cos (Real.pi * α * s0 / smu)
  have hD_pos : 0 < D := melnikovDenom_pos hμ hs0_pos α
  have hD_ne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_pos.ne'
  have hpilam : Real.pi * Complex.I * lam / (k : ℂ) = (σ : ℂ) + (φ : ℂ) * Complex.I := by
    simp only [lam, σ, φ, k]
    push_cast
    field_simp [hsmuC]
    ring_nf; simp only [Complex.I_sq]; ring
  have h2pilam : 2 * Real.pi * Complex.I * lam / (k : ℂ) =
      ((Real.pi * s0 / smu : ℝ) : ℂ) + (((2 * φ : ℝ) : ℂ) * Complex.I) := by
    simp only [lam, φ, k]
    push_cast
    field_simp [hsmuC]
    ring_nf; simp only [Complex.I_sq]; ring
  have hexp_pi : Complex.exp (Real.pi * Complex.I * lam / (k : ℂ)) =
      (E0 : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
    rw [hpilam, Complex.exp_add, Complex.ofReal_exp]
  have hexp_2pi : Complex.exp (2 * Real.pi * Complex.I * lam / (k : ℂ)) =
      (E1 : ℂ) * Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I) := by
    rw [h2pilam, Complex.exp_add, Complex.ofReal_exp]
  rw [hexp_pi, hexp_2pi] at hrect
  set Wp : ℂ := Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I)
  set Wn : ℂ := Complex.exp (((-(2 * φ) : ℝ) : ℂ) * Complex.I)
  have hW_mul : Wp * Wn = 1 := by
    dsimp only [Wp, Wn]
    rw [← Complex.exp_add]
    have h0 : ((2 * φ : ℝ) : ℂ) * Complex.I + ((-(2 * φ) : ℝ) : ℂ) * Complex.I = 0 := by
      push_cast; ring
    rw [h0, Complex.exp_zero]
  have hW_add : Wp + Wn = (2 * Real.cos (Real.pi * α * s0 / smu) : ℂ) := by
    have h2φ : 2 * φ = Real.pi * α * s0 / smu := by dsimp only [φ]; ring
    dsimp only [Wp, Wn]
    rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, h2φ]
    push_cast; ring
  have hE1_sq : E1 ^ 2 = E2 := by
    dsimp only [E1, E2]
    rw [sq, ← Real.exp_add]
    congr 1; ring
  have hconj_den : (1 - (E1 : ℂ) * Wp) * (1 - (E1 : ℂ) * Wn) = (D : ℂ) := by
    have hexpand : (1 - (E1 : ℂ) * Wp) * (1 - (E1 : ℂ) * Wn) =
        1 + (E1 : ℂ) ^ 2 * (Wp * Wn) - (E1 : ℂ) * (Wp + Wn) := by ring
    rw [hexpand, hW_mul, hW_add, mul_one]
    dsimp only [D]
    rw [← hE1_sq]
    push_cast; ring
  set Z : ℂ := (((1 - E1) * Real.cos φ : ℝ) : ℂ) +
    Complex.I * (((1 + E1) * Real.sin φ : ℝ) : ℂ)
  have hconj_num : Complex.exp ((φ : ℂ) * Complex.I) * (1 - (E1 : ℂ) * Wn) = Z := by
    have hprod : Complex.exp ((φ : ℂ) * Complex.I) * Wn =
        Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) := by
      dsimp only [Wn]
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    dsimp only [Z]
    rw [mul_sub, mul_one, ← mul_assoc, mul_comm _ (E1 : ℂ), mul_assoc, hprod,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hDf₀ : (D : ℂ) * (∫ x, f₀ x) =
      -(2 * Real.pi * Complex.I / (k : ℂ)) * (E0 : ℂ) * Z := by
    calc
      (D : ℂ) * (∫ x, f₀ x)
        = (1 - (E1 : ℂ) * Wn) * ((1 - (E1 : ℂ) * Wp) * (∫ x, f₀ x)) := by
          rw [← hconj_den]; ring
      _ = (1 - (E1 : ℂ) * Wn) *
            (-(2 * Real.pi * Complex.I / (k : ℂ)) * ((E0 : ℂ) *
              Complex.exp ((φ : ℂ) * Complex.I))) := by
          rw [show (∫ x, f₀ x) = _ from rfl, hrect]
      _ = -(2 * Real.pi * Complex.I / (k : ℂ)) * (E0 : ℂ) *
            (Complex.exp ((φ : ℂ) * Complex.I) * (1 - (E1 : ℂ) * Wn)) := by ring
      _ = _ := by rw [hconj_num]
  have hf₀_val : ∫ x, f₀ x =
      (-(2 * Real.pi * Complex.I / (k : ℂ)) * (E0 : ℂ) / (D : ℂ)) * Z := by
    apply mul_left_cancel₀ hD_ne
    rw [hDf₀]
    field_simp [hD_ne, hkC]
  have hpre : (lam / (k : ℂ)) * (-(2 * Real.pi * Complex.I / (k : ℂ)) * (E0 : ℂ) / (D : ℂ)) =
      ((Real.pi * s0 * E0 / (2 * μ) / D : ℝ) : ℂ) * (1 + (α : ℂ) * Complex.I) := by
    have hk2 : (k : ℂ) ^ 2 = -4 * (μ : ℂ) := by
      have hr : k ^ 2 = -4 * μ := by
        dsimp only [k]
        nlinarith [Real.sq_sqrt (neg_pos.mpr hμ).le]
      exact_mod_cast hr
    dsimp only [lam]
    push_cast
    field_simp [hkC, hμC, hD_ne]
    rw [show (k : ℂ) ^ 2 = -4 * (μ : ℂ) from hk2]
    ring_nf; simp only [Complex.I_sq]; ring
  rw [hg₁_val, show (∫ ξ, f₀ ξ) = _ from hf₀_val, ← mul_assoc, hpre]

/-- Exact contour-residue formula for `melnikovIC α μ s0` when `0 < α`, `μ < 0`, and
`0 < s0 < 2 * √(-μ) / α`. -/
theorem melnikovIC_eq {α μ s0 : ℝ} (hα : 0 < α) (hμ : μ < 0)
    (hs0_pos : 0 < s0) (hs0_lt : s0 < 2 * Real.sqrt (-μ) / α) :
    melnikovIC α μ s0 =
      Real.pi * s0 * Real.exp (Real.pi * s0 / (2 * Real.sqrt (-μ))) / (2 * μ) *
        ((1 - Real.exp (Real.pi * s0 / Real.sqrt (-μ))) *
            Real.cos (Real.pi * α * s0 / (2 * Real.sqrt (-μ))) -
          α * (1 + Real.exp (Real.pi * s0 / Real.sqrt (-μ))) *
            Real.sin (Real.pi * α * s0 / (2 * Real.sqrt (-μ)))) /
        (1 + Real.exp (2 * Real.pi * s0 / Real.sqrt (-μ)) -
          2 * Real.exp (Real.pi * s0 / Real.sqrt (-μ)) *
            Real.cos (Real.pi * α * s0 / Real.sqrt (-μ))) := by
  have hre := congrArg Complex.re (melnikovIC_add_I_melnikovIS_eq hα hμ hs0_pos hs0_lt)
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im] at hre
  linear_combination hre

/-- Exact contour-residue formula for `melnikovIS α μ s0` when `0 < α`, `μ < 0`, and
`0 < s0 < 2 * √(-μ) / α`. -/
theorem melnikovIS_eq {α μ s0 : ℝ} (hα : 0 < α) (hμ : μ < 0)
    (hs0_pos : 0 < s0) (hs0_lt : s0 < 2 * Real.sqrt (-μ) / α) :
    melnikovIS α μ s0 =
      Real.pi * s0 * Real.exp (Real.pi * s0 / (2 * Real.sqrt (-μ))) / (2 * μ) *
        (α * (1 - Real.exp (Real.pi * s0 / Real.sqrt (-μ))) *
            Real.cos (Real.pi * α * s0 / (2 * Real.sqrt (-μ))) +
          (1 + Real.exp (Real.pi * s0 / Real.sqrt (-μ))) *
            Real.sin (Real.pi * α * s0 / (2 * Real.sqrt (-μ)))) /
        (1 + Real.exp (2 * Real.pi * s0 / Real.sqrt (-μ)) -
          2 * Real.exp (Real.pi * s0 / Real.sqrt (-μ)) *
            Real.cos (Real.pi * α * s0 / Real.sqrt (-μ))) := by
  have him := congrArg Complex.im (melnikovIC_add_I_melnikovIS_eq hα hμ hs0_pos hs0_lt)
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im] at him
  linear_combination him

/-- Exact contour-residue formula for `melnikovICC α μ s0` when `0 < α`, `μ < 0`, and
`0 < s0 < 2 * √(-μ) / α`. -/
theorem melnikovICC_eq {α μ s0 : ℝ} (hα : 0 < α) (hμ : μ < 0)
    (hs0_pos : 0 < s0) (hs0_lt : s0 < 2 * Real.sqrt (-μ) / α) :
    melnikovICC α μ s0 =
      Real.pi * s0 ^ 2 * Real.sqrt (-μ) *
          Real.exp (Real.pi * s0 / (2 * Real.sqrt (-μ))) / (4 * μ ^ 2) *
        (2 * α * (1 - Real.exp (Real.pi * s0 / Real.sqrt (-μ))) *
            Real.cos (Real.pi * α * s0 / (2 * Real.sqrt (-μ))) +
          (1 - α ^ 2) * (1 + Real.exp (Real.pi * s0 / Real.sqrt (-μ))) *
            Real.sin (Real.pi * α * s0 / (2 * Real.sqrt (-μ)))) /
        (1 + Real.exp (2 * Real.pi * s0 / Real.sqrt (-μ)) -
          2 * Real.exp (Real.pi * s0 / Real.sqrt (-μ)) *
            Real.cos (Real.pi * α * s0 / Real.sqrt (-μ))) := by
  have hs0_abs := abs_mul_lt_two_sqrt_neg hα hs0_pos hs0_lt
  rw [melnikovICC_eq_of_IC_IS hμ hs0_abs, melnikovIC_eq hα hμ hs0_pos hs0_lt,
    melnikovIS_eq hα hμ hs0_pos hs0_lt]
  have hD_ne : (1 + Real.exp (2 * Real.pi * s0 / Real.sqrt (-μ)) -
      2 * Real.exp (Real.pi * s0 / Real.sqrt (-μ)) *
        Real.cos (Real.pi * α * s0 / Real.sqrt (-μ))) ≠ 0 :=
    (melnikovDenom_pos hμ hs0_pos α).ne'
  set smu : ℝ := Real.sqrt (-μ)
  have hsmu : 0 < smu := Real.sqrt_pos.mpr (neg_pos.mpr hμ)
  have hμ_eq : μ = -smu ^ 2 := by
    have hsq := Real.sq_sqrt (neg_pos.mpr hμ).le
    linarith
  set E0 : ℝ := Real.exp (Real.pi * s0 / (2 * smu))
  set E1 : ℝ := Real.exp (Real.pi * s0 / smu)
  set C1 : ℝ := Real.cos (Real.pi * α * s0 / (2 * smu))
  set S1 : ℝ := Real.sin (Real.pi * α * s0 / (2 * smu))
  set D : ℝ := 1 + Real.exp (2 * Real.pi * s0 / smu) -
    2 * E1 * Real.cos (Real.pi * α * s0 / smu)
  field_simp [hsmu.ne', hμ.ne, hD_ne]
  rw [hμ_eq]
  ring

/-- Exact contour-residue formula for `melnikovICS α μ s0` when `0 < α`, `μ < 0`, and
`0 < s0 < 2 * √(-μ) / α` (with the amended leading minus sign on `1 - α^2`). -/
theorem melnikovICS_eq {α μ s0 : ℝ} (hα : 0 < α) (hμ : μ < 0)
    (hs0_pos : 0 < s0) (hs0_lt : s0 < 2 * Real.sqrt (-μ) / α) :
    melnikovICS α μ s0 =
      Real.pi * s0 ^ 2 * Real.sqrt (-μ) *
          Real.exp (Real.pi * s0 / (2 * Real.sqrt (-μ))) / (4 * μ ^ 2) *
        (-(1 - α ^ 2) * (1 - Real.exp (Real.pi * s0 / Real.sqrt (-μ))) *
            Real.cos (Real.pi * α * s0 / (2 * Real.sqrt (-μ))) +
          2 * α * (1 + Real.exp (Real.pi * s0 / Real.sqrt (-μ))) *
            Real.sin (Real.pi * α * s0 / (2 * Real.sqrt (-μ)))) /
        (1 + Real.exp (2 * Real.pi * s0 / Real.sqrt (-μ)) -
          2 * Real.exp (Real.pi * s0 / Real.sqrt (-μ)) *
            Real.cos (Real.pi * α * s0 / Real.sqrt (-μ))) := by
  have hs0_abs := abs_mul_lt_two_sqrt_neg hα hs0_pos hs0_lt
  rw [melnikovICS_eq_of_IC_IS hμ hs0_abs, melnikovIC_eq hα hμ hs0_pos hs0_lt,
    melnikovIS_eq hα hμ hs0_pos hs0_lt]
  have hD_ne : (1 + Real.exp (2 * Real.pi * s0 / Real.sqrt (-μ)) -
      2 * Real.exp (Real.pi * s0 / Real.sqrt (-μ)) *
        Real.cos (Real.pi * α * s0 / Real.sqrt (-μ))) ≠ 0 :=
    (melnikovDenom_pos hμ hs0_pos α).ne'
  set smu : ℝ := Real.sqrt (-μ)
  have hsmu : 0 < smu := Real.sqrt_pos.mpr (neg_pos.mpr hμ)
  have hμ_eq : μ = -smu ^ 2 := by
    have hsq := Real.sq_sqrt (neg_pos.mpr hμ).le
    linarith
  set E0 : ℝ := Real.exp (Real.pi * s0 / (2 * smu))
  set E1 : ℝ := Real.exp (Real.pi * s0 / smu)
  set C1 : ℝ := Real.cos (Real.pi * α * s0 / (2 * smu))
  set S1 : ℝ := Real.sin (Real.pi * α * s0 / (2 * smu))
  set D : ℝ := 1 + Real.exp (2 * Real.pi * s0 / smu) -
    2 * E1 * Real.cos (Real.pi * α * s0 / smu)
  field_simp [hsmu.ne', hμ.ne, hD_ne]
  rw [hμ_eq]
  ring

/-! ## Determinant Formulas and Strict Positivity -/

/-- Determinant of `melnikovCol23Matrix` as `√(-μ)` times the sum of squares of its rotated
entries. -/
theorem melnikovCol23Matrix_det_eq (α μ s0 : ℝ) :
    (melnikovCol23Matrix α μ s0).det =
      Real.sqrt (-μ) *
        ((α * melnikovIS α μ s0 - melnikovIC α μ s0) ^ 2 +
          (melnikovIS α μ s0 + α * melnikovIC α μ s0) ^ 2) := by
  rw [melnikovCol23Matrix_apply, Matrix.det_fin_two_of]
  ring

/-- Factored determinant identity
`(melnikovCol23Matrix α μ s0).det = √(-μ) * (1 + α^2) * (I_C^2 + I_S^2)`. -/
theorem melnikovCol23Matrix_det_eq_mul_sq_add_sq (α μ s0 : ℝ) :
    (melnikovCol23Matrix α μ s0).det =
      Real.sqrt (-μ) * (1 + α ^ 2) *
        (melnikovIC α μ s0 ^ 2 + melnikovIS α μ s0 ^ 2) := by
  rw [melnikovCol23Matrix_det_eq]
  ring

/-- Closed-form identity for `(α I_S - I_C)^2 + (I_S + α I_C)^2` on `0 < s0 < 2 * √(-μ) / α`
(retaining the positive denominator `4 μ^2 D`). -/
theorem melnikov_sq_sum_eq {α μ s0 : ℝ} (hα : 0 < α) (hμ : μ < 0)
    (hs0_pos : 0 < s0) (hs0_lt : s0 < 2 * Real.sqrt (-μ) / α) :
    (α * melnikovIS α μ s0 - melnikovIC α μ s0) ^ 2 +
        (melnikovIS α μ s0 + α * melnikovIC α μ s0) ^ 2 =
      (1 + α ^ 2) ^ 2 * Real.pi ^ 2 * s0 ^ 2 *
          Real.exp (Real.pi * s0 / Real.sqrt (-μ)) /
        (4 * μ ^ 2 *
          (1 + Real.exp (2 * Real.pi * s0 / Real.sqrt (-μ)) -
            2 * Real.exp (Real.pi * s0 / Real.sqrt (-μ)) *
              Real.cos (Real.pi * α * s0 / Real.sqrt (-μ)))) := by
  have hbf : (α * melnikovIS α μ s0 - melnikovIC α μ s0) ^ 2 +
      (melnikovIS α μ s0 + α * melnikovIC α μ s0) ^ 2 =
      (1 + α ^ 2) * (melnikovIC α μ s0 ^ 2 + melnikovIS α μ s0 ^ 2) := by ring
  rw [hbf, melnikovIC_eq hα hμ hs0_pos hs0_lt, melnikovIS_eq hα hμ hs0_pos hs0_lt]
  have hD_pos := melnikovDenom_pos hμ hs0_pos α
  set smu : ℝ := Real.sqrt (-μ)
  set φ : ℝ := Real.pi * α * s0 / (2 * smu)
  set E0 : ℝ := Real.exp (Real.pi * s0 / (2 * smu))
  set E1 : ℝ := Real.exp (Real.pi * s0 / smu)
  set E2 : ℝ := Real.exp (2 * Real.pi * s0 / smu)
  set D : ℝ := 1 + E2 - 2 * E1 * Real.cos (Real.pi * α * s0 / smu)
  have hE0_sq : E0 ^ 2 = E1 := by
    dsimp only [E0, E1]
    rw [sq, ← Real.exp_add]
    congr 1; ring
  have hE1_sq : E1 ^ 2 = E2 := by
    dsimp only [E1, E2]
    rw [sq, ← Real.exp_add]
    congr 1; ring
  have htrig : ((1 - E1) * Real.cos φ) ^ 2 + ((1 + E1) * Real.sin φ) ^ 2 = D := by
    have h2φ : Real.pi * α * s0 / smu = 2 * φ := by dsimp only [φ]; ring
    dsimp only [D]
    rw [← hE1_sq, h2φ, Real.cos_two_mul']
    linear_combination (1 + E1 ^ 2) * Real.cos_sq_add_sin_sq φ
  have hD_ne : D ≠ 0 := hD_pos.ne'
  set C1 : ℝ := Real.cos φ
  set S1 : ℝ := Real.sin φ
  field_simp [hμ.ne, hD_ne]
  have hnum : ((1 - E1) * C1 - α * (1 + E1) * S1) ^ 2 +
      (α * (1 - E1) * C1 + (1 + E1) * S1) ^ 2 =
      (1 + α ^ 2) * (((1 - E1) * C1) ^ 2 + ((1 + E1) * S1) ^ 2) := by ring
  rw [hE0_sq, hnum, htrig]
  ring

/-- At zero speed `s0 = 0`, `(melnikovCol23Matrix α μ 0).det = (1 + α^2) / (4 * √(-μ))` for
`μ < 0`. -/
theorem melnikovCol23Matrix_det_zero {α μ : ℝ} (hμ : μ < 0) :
    (melnikovCol23Matrix α μ 0).det = (1 + α ^ 2) / (4 * Real.sqrt (-μ)) := by
  have hsmu : Real.sqrt (-μ) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hμ)).ne'
  rw [melnikovCol23Matrix_det_eq_mul_sq_add_sq, melnikovIC_zero hμ, melnikovIS_zero]
  field_simp [hsmu]
  ring

/-- Strict positivity of `(melnikovCol23Matrix α μ s0).det` across the entire codimension-two
regime `0 ≤ s0 < 2 * √(-μ) / α` (covering both `s0 = 0` and `0 < s0 < 2 * √(-μ) / α`). -/
theorem melnikovCol23Matrix_det_pos {α μ s0 : ℝ} (hα : 0 < α) (hμ : μ < 0)
    (hs0_nonneg : 0 ≤ s0) (hs0_lt : s0 < 2 * Real.sqrt (-μ) / α) :
    0 < (melnikovCol23Matrix α μ s0).det := by
  have hsmu : 0 < Real.sqrt (-μ) := Real.sqrt_pos.mpr (neg_pos.mpr hμ)
  rcases eq_or_lt_of_le hs0_nonneg with rfl | hs0_pos
  · rw [melnikovCol23Matrix_det_zero hμ]
    positivity
  · rw [melnikovCol23Matrix_det_eq, melnikov_sq_sum_eq hα hμ hs0_pos hs0_lt]
    have hD_pos := melnikovDenom_pos hμ hs0_pos α
    have hμ_sq : 0 < μ ^ 2 := sq_pos_of_ne_zero hμ.ne
    positivity

/-- Invertibility (`IsUnit`) of `melnikovCol23Matrix α μ s0` across `0 ≤ s0 < 2 * √(-μ) / α`. -/
theorem melnikovCol23Matrix_isUnit {α μ s0 : ℝ} (hα : 0 < α) (hμ : μ < 0)
    (hs0_nonneg : 0 ≤ s0) (hs0_lt : s0 < 2 * Real.sqrt (-μ) / α) :
    IsUnit (melnikovCol23Matrix α μ s0) := by
  exact (Matrix.isUnit_iff_isUnit_det _).mpr
    (melnikovCol23Matrix_det_pos hα hμ hs0_nonneg hs0_lt).ne'.isUnit

/-! ## Discrepancy Counterexample Witnesses -/

/-- Counterexample witness at `α = 1 / 2`, `μ = -1`, `s0 = 1` (`0 < s0 < 2 * √(-μ) / α = 4`)
showing that `melnikovICS (1 / 2) (-1) 1` does not equal the unamended `+(1 - α^2)` display
formula in `main.tex:1135`. -/
theorem melnikovICS_paper_sign_counterexample :
    melnikovICS (1 / 2) (-1) 1 ≠
      Real.pi * (1 : ℝ) ^ 2 * Real.sqrt (-(-1 : ℝ)) *
          Real.exp (Real.pi * 1 / (2 * Real.sqrt (-(-1 : ℝ)))) / (4 * (-1 : ℝ) ^ 2) *
        ((1 - (1 / 2 : ℝ) ^ 2) * (1 - Real.exp (Real.pi * 1 / Real.sqrt (-(-1 : ℝ)))) *
            Real.cos (Real.pi * (1 / 2) * 1 / (2 * Real.sqrt (-(-1 : ℝ)))) +
          2 * (1 / 2 : ℝ) * (1 + Real.exp (Real.pi * 1 / Real.sqrt (-(-1 : ℝ)))) *
            Real.sin (Real.pi * (1 / 2) * 1 / (2 * Real.sqrt (-(-1 : ℝ))))) /
        (1 + Real.exp (2 * Real.pi * 1 / Real.sqrt (-(-1 : ℝ))) -
          2 * Real.exp (Real.pi * 1 / Real.sqrt (-(-1 : ℝ))) *
            Real.cos (Real.pi * (1 / 2) * 1 / Real.sqrt (-(-1 : ℝ)))) := by
  have hsmu : Real.sqrt (-(-1 : ℝ)) = 1 := by norm_num
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hμ : (-1 : ℝ) < 0 := by norm_num
  have hs0_pos : (0 : ℝ) < 1 := by norm_num
  have hs0_lt : (1 : ℝ) < 2 * Real.sqrt (-(-1 : ℝ)) / (1 / 2) := by rw [hsmu]; norm_num
  intro heq
  rw [melnikovICS_eq hα hμ hs0_pos hs0_lt] at heq
  have hD_pos : 0 < 1 + Real.exp (2 * Real.pi * 1 / Real.sqrt (-(-1 : ℝ))) -
      2 * Real.exp (Real.pi * 1 / Real.sqrt (-(-1 : ℝ))) *
        Real.cos (Real.pi * (1 / 2) * 1 / Real.sqrt (-(-1 : ℝ))) :=
    melnikovDenom_pos hμ hs0_pos (1 / 2)
  have hpre_pos : 0 < Real.pi * (1 : ℝ) ^ 2 * Real.sqrt (-(-1 : ℝ)) *
      Real.exp (Real.pi * 1 / (2 * Real.sqrt (-(-1 : ℝ)))) / (4 * (-1 : ℝ) ^ 2) := by
    rw [hsmu]; positivity
  have hnum_eq := mul_left_cancel₀ hpre_pos.ne' ((div_left_inj₀ hD_pos.ne').mp heq)
  have hterm_zero : (1 - (1 / 2 : ℝ) ^ 2) *
      (1 - Real.exp (Real.pi * 1 / Real.sqrt (-(-1 : ℝ)))) *
      Real.cos (Real.pi * (1 / 2) * 1 / (2 * Real.sqrt (-(-1 : ℝ)))) = 0 := by linarith
  rw [hsmu] at hterm_zero
  have hang : Real.pi * (1 / 2) * 1 / (2 * 1) = Real.pi / 4 := by ring
  have hpi1 : Real.pi * 1 / 1 = Real.pi := by ring
  rw [hang, hpi1, Real.cos_pi_div_four] at hterm_zero
  have h1m_neg : 1 - Real.exp Real.pi < 0 :=
    sub_neg.mpr (Real.one_lt_exp_iff.mpr Real.pi_pos)
  have hcos_pos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  have hprod_neg : (1 - (1 / 2 : ℝ) ^ 2) * (1 - Real.exp Real.pi) * (Real.sqrt 2 / 2) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) h1m_neg) hcos_pos
  exact hprod_neg.ne hterm_zero

/-- Counterexample witness at `α = 1 / 2`, `μ = -1`, `s0 = 1` (`0 < s0 < 2 * √(-μ) / α = 4`)
showing that `(α I_S - I_C)^2 + (I_S + α I_C)^2` does not equal the unamended denominator-free
expression in `main.tex:1141`. -/
theorem melnikov_sq_sum_paper_denom_counterexample :
    ((1 / 2 : ℝ) * melnikovIS (1 / 2) (-1) 1 - melnikovIC (1 / 2) (-1) 1) ^ 2 +
        (melnikovIS (1 / 2) (-1) 1 + (1 / 2 : ℝ) * melnikovIC (1 / 2) (-1) 1) ^ 2 ≠
      (1 + (1 / 2 : ℝ) ^ 2) ^ 2 * Real.pi ^ 2 * (1 : ℝ) ^ 2 *
        Real.exp (Real.pi * 1 / Real.sqrt (-(-1 : ℝ))) := by
  have hsmu : Real.sqrt (-(-1 : ℝ)) = 1 := by norm_num
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hμ : (-1 : ℝ) < 0 := by norm_num
  have hs0_pos : (0 : ℝ) < 1 := by norm_num
  have hs0_lt : (1 : ℝ) < 2 * Real.sqrt (-(-1 : ℝ)) / (1 / 2) := by rw [hsmu]; norm_num
  intro heq
  rw [melnikov_sq_sum_eq hα hμ hs0_pos hs0_lt, hsmu] at heq
  have hang : Real.pi * (1 / 2) * 1 / 1 = Real.pi / 2 := by ring
  rw [hang, Real.cos_pi_div_two] at heq
  set N : ℝ := (1 + (1 / 2 : ℝ) ^ 2) ^ 2 * Real.pi ^ 2 * (1 : ℝ) ^ 2 *
    Real.exp (Real.pi * 1 / 1)
  have hN_pos : 0 < N := by dsimp only [N]; positivity
  set D : ℝ := 4 * (-1 : ℝ) ^ 2 *
    (1 + Real.exp (2 * Real.pi * 1 / 1) - 2 * Real.exp (Real.pi * 1 / 1) * 0)
  have hD_gt : 4 < D := by
    dsimp only [D]
    have hp : 0 < Real.exp (2 * Real.pi * 1 / 1) := Real.exp_pos _
    linarith
  have hD_ne : D ≠ 0 := by linarith
  have hmul : N = N * D := (div_eq_iff hD_ne).mp heq
  have hone : 1 = D := mul_left_cancel₀ hN_pos.ne' (by linarith)
  linarith

end Papers.arxiv_1907_07470

end
