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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Papers.arxiv_1907_07470.HalfLineManifold

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Right-Half-Line Perron Linear Operator (`arXiv:1907.07470`)

This module constructs the Banach spaces `RightBCF` and `RightBCF3` on `[0, ∞)` together with the
bounded linear Perron integral operator `rightPerronOp` inverting `w' - A_R(ξ) w = g` subject to
`w₁(0) = 0` along `homDWProfile μ₀ 1` in the codimension-2 regime `0 ≤ s₀ < 2 √(-μ₀) / α₀`, and
proves its norm/tail bounds, differentiation formulas, left-inverse uniqueness, and constant-shift
FTC identity for `arXiv:1907.07470v2`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1907_07470.RightBCF`, `RightBCF3`, `rightTheta0`, `rightTheta0Deriv`, `rightExt`:
  bounded continuous function space on `[0, ∞)`, unperturbed profile, and continuous extension.
* `Papers.arxiv_1907_07470.rightPerronPQ`, `rightPerronTheta`, `rightPerronOp`: `(p, q)`-block,
  `θ`-component, and full bounded linear right-half-line Perron operator.
* `Papers.arxiv_1907_07470.norm_rightPerronPQ_le`, `rightPerronPQ_tail_le`,
  `norm_rightPerronTheta_le`, `rightPerronTheta_tail_le`, `rightPerronOp_hasDerivWithinAt`,
  `rightPerronOp_left_inverse`, `rightPerronPQ_A23_const`: norm/tail bounds, ODE right-inverse
  property, uniqueness, and constant-shift identity.
-/

public section

namespace Papers.arxiv_1907_07470

open Filter Topology MeasureTheory Set
open scoped ContDiff BoundedContinuousFunction

/-! ### 1. Right-Half-Line Perron Linear Operator on `RightBCF` -/

/-- Banach space of bounded continuous real-valued functions on `[0, ∞)`. -/
abbrev RightBCF : Type := BoundedContinuousFunction (Set.Ici (0 : ℝ)) ℝ

/-- Product Banach space `(RightBCF)³` for perturbations around the unperturbed domain wall. -/
abbrev RightBCF3 : Type := RightBCF × RightBCF × RightBCF

/-- Unperturbed heteroclinic meridian profile `θ₀(ξ) = 2 arctan(exp(κ ξ))`. -/
noncomputable def rightTheta0 (κ ξ : ℝ) : ℝ := 2 * Real.arctan (Real.exp (κ * ξ))

theorem rightTheta0_def :
    rightTheta0 = fun κ ξ : ℝ ↦ 2 * Real.arctan (Real.exp (κ * ξ)) := by rfl
@[simp] theorem rightTheta0_apply (κ ξ : ℝ) :
    rightTheta0 κ ξ = 2 * Real.arctan (Real.exp (κ * ξ)) := by rfl

/-- Derivative `θ₀'(ξ) = 2 κ exp(-κ ξ) / (1 + exp(-2 κ ξ))` of `rightTheta0`. -/
noncomputable def rightTheta0Deriv (κ ξ : ℝ) : ℝ :=
  2 * κ * Real.exp (-κ * ξ) / (1 + Real.exp (-2 * κ * ξ))

theorem rightTheta0Deriv_def :
    rightTheta0Deriv = fun κ ξ : ℝ ↦
      2 * κ * Real.exp (-κ * ξ) / (1 + Real.exp (-2 * κ * ξ)) := by rfl
@[simp] theorem rightTheta0Deriv_apply (κ ξ : ℝ) :
    rightTheta0Deriv κ ξ = 2 * κ * Real.exp (-κ * ξ) / (1 + Real.exp (-2 * κ * ξ)) := by rfl

/-- Canonical continuous extension of `g : RightBCF` to `ℝ` via clamping `τ ↦ max τ 0`. -/
noncomputable def rightExt (g : RightBCF) (τ : ℝ) : ℝ := g ⟨max τ 0, le_max_right τ 0⟩

theorem rightExt_def :
    rightExt = fun (g : RightBCF) (τ : ℝ) ↦ g ⟨max τ 0, le_max_right τ 0⟩ := by rfl
@[simp] theorem rightExt_apply (g : RightBCF) (τ : ℝ) :
    rightExt g τ = g ⟨max τ 0, le_max_right τ 0⟩ := by rfl

/-- Strict positivity of `rightTheta0Deriv κ ξ` for `0 < κ`. -/
theorem rightTheta0Deriv_pos {κ : ℝ} (hκ : 0 < κ) (ξ : ℝ) : 0 < rightTheta0Deriv κ ξ := by
  rw [rightTheta0Deriv_apply]; positivity

private lemma continuous_rightTheta0Deriv (κ : ℝ) : Continuous (rightTheta0Deriv κ) := by
  simp_rw [rightTheta0Deriv_def]
  exact (by fun_prop : Continuous fun ξ ↦ 2 * κ * Real.exp (-κ * ξ)).div
    (by fun_prop : Continuous fun ξ ↦ 1 + Real.exp (-2 * κ * ξ)) (fun _ ↦ by positivity)

/-- Exponential formula for `sin (rightTheta0 κ ξ)`. -/
theorem sin_rightTheta0 (κ ξ : ℝ) :
    Real.sin (rightTheta0 κ ξ) = 2 * Real.exp (-κ * ξ) / (1 + Real.exp (-2 * κ * ξ)) := by
  set e := Real.exp (κ * ξ); have he : e ≠ 0 := Real.exp_ne_zero _
  have h1 : Real.sin (2 * Real.arctan e) = 2 * e / (1 + e ^ 2) := by
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    calc 2 * (e / Real.sqrt (1 + e ^ 2)) * (1 / Real.sqrt (1 + e ^ 2))
        = 2 * e / (Real.sqrt (1 + e ^ 2) ^ 2) := by ring
      _ = 2 * e / (1 + e ^ 2) := by rw [Real.sq_sqrt (by positivity)]
  rw [rightTheta0_apply, h1, show Real.exp (-κ * ξ) = e⁻¹ by
      rw [show -κ * ξ = -(κ * ξ) by ring, Real.exp_neg],
    show Real.exp (-2 * κ * ξ) = (e ^ 2)⁻¹ by
      rw [show -2 * κ * ξ = -(κ * ξ + κ * ξ) by ring, Real.exp_neg, Real.exp_add, ← sq]]
  field_simp [he]; ring

/-- Exponential formula for `cos (rightTheta0 κ ξ)`. -/
theorem cos_rightTheta0 (κ ξ : ℝ) :
    Real.cos (rightTheta0 κ ξ) = (1 - Real.exp (2 * κ * ξ)) / (1 + Real.exp (2 * κ * ξ)) := by
  set e := Real.exp (κ * ξ)
  have hcos : Real.cos (2 * Real.arctan e) = (1 - e ^ 2) / (1 + e ^ 2) := by
    rw [Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow, Real.sq_sqrt (by positivity)]
    have hpos : 0 < 1 + e ^ 2 := by positivity
    field_simp [hpos.ne']; ring
  rw [rightTheta0_apply, hcos, show 2 * κ * ξ = κ * ξ + κ * ξ by ring, Real.exp_add, ← sq]

private lemma rightTheta0Deriv_eq_mul_sin (κ ξ : ℝ) :
    rightTheta0Deriv κ ξ = κ * Real.sin (rightTheta0 κ ξ) := by
  rw [sin_rightTheta0, rightTheta0Deriv_apply]; ring

/-- Derivative of `rightTheta0 κ` at `ξ`. -/
theorem hasDerivAt_rightTheta0 (κ ξ : ℝ) :
    HasDerivAt (rightTheta0 κ) (rightTheta0Deriv κ ξ) ξ := by
  have h1 := (((hasDerivAt_id' ξ).const_mul κ).congr_deriv (mul_one κ) |>.exp).arctan.const_mul 2
  refine h1.congr_deriv ?_
  have he : Real.exp (κ * ξ) ≠ 0 := Real.exp_ne_zero _
  rw [rightTheta0Deriv_apply, show Real.exp (-κ * ξ) = (Real.exp (κ * ξ))⁻¹ by
      rw [show -κ * ξ = -(κ * ξ) by ring, Real.exp_neg],
    show Real.exp (-2 * κ * ξ) = (Real.exp (κ * ξ) ^ 2)⁻¹ by
      rw [show -2 * κ * ξ = -(κ * ξ + κ * ξ) by ring, Real.exp_neg, Real.exp_add, ← sq]]
  field_simp [he]; ring

private lemma hasDerivAt_rightTheta0Deriv (κ ξ : ℝ) :
    HasDerivAt (rightTheta0Deriv κ)
      (κ * Real.cos (rightTheta0 κ ξ) * rightTheta0Deriv κ ξ) ξ := by
  rw [show rightTheta0Deriv κ = fun τ ↦ κ * Real.sin (rightTheta0 κ τ) from
    funext (rightTheta0Deriv_eq_mul_sin κ)]
  refine (((hasDerivAt_rightTheta0 κ ξ).sin).const_mul κ).congr_deriv ?_
  rw [rightTheta0Deriv_eq_mul_sin]; ring

private lemma rightTheta0Deriv_ratio_le {κ τ ξ : ℝ} (hκ : 0 < κ) (hτ : 0 ≤ τ) :
    rightTheta0Deriv κ ξ / rightTheta0Deriv κ τ ≤ 2 * Real.exp (-κ * (ξ - τ)) := by
  have h1 : 1 ≤ 1 + Real.exp (-2 * κ * ξ) := by linarith [Real.exp_pos (-2 * κ * ξ)]
  have h2 : 1 + Real.exp (-2 * κ * τ) ≤ 2 := by
    linarith [Real.exp_le_one_iff.mpr (by nlinarith : -2 * κ * τ ≤ 0)]
  have hrat : (1 + Real.exp (-2 * κ * τ)) / (1 + Real.exp (-2 * κ * ξ)) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hid : rightTheta0Deriv κ ξ / rightTheta0Deriv κ τ =
      ((1 + Real.exp (-2 * κ * τ)) / (1 + Real.exp (-2 * κ * ξ))) * Real.exp (-κ * (ξ - τ)) := by
    rw [rightTheta0Deriv_apply, rightTheta0Deriv_apply]
    calc (2 * κ * Real.exp (-κ * ξ) / (1 + Real.exp (-2 * κ * ξ))) /
          (2 * κ * Real.exp (-κ * τ) / (1 + Real.exp (-2 * κ * τ)))
        = ((1 + Real.exp (-2 * κ * τ)) / (1 + Real.exp (-2 * κ * ξ))) *
            (Real.exp (-κ * ξ) / Real.exp (-κ * τ)) := by field_simp [hκ.ne']
      _ = ((1 + Real.exp (-2 * κ * τ)) / (1 + Real.exp (-2 * κ * ξ))) *
            Real.exp (-κ * (ξ - τ)) := by rw [← Real.exp_sub]; ring_nf
  rw [hid]; exact mul_le_mul_of_nonneg_right hrat (Real.exp_pos _).le

/-- Strict positivity of the variational integrating factor `varRadius α s κ ξ`. -/
theorem varRadius_pos (α s κ ξ : ℝ) : 0 < varRadius α s κ ξ := by
  rw [varRadius_apply]; positivity

private lemma varRadius_eq_neg_exp (α s κ ξ : ℝ) :
    varRadius α s κ ξ = (1 + Real.exp (-2 * κ * ξ)) ^ 2 * Real.exp ((2 * κ - α * s) * ξ) := by
  rw [varRadius_apply]
  have hsum : 1 + Real.exp (2 * κ * ξ) = Real.exp (2 * κ * ξ) * (1 + Real.exp (-2 * κ * ξ)) := by
    rw [mul_add, mul_one, ← Real.exp_add, show 2 * κ * ξ + -2 * κ * ξ = 0 by ring,
      Real.exp_zero, add_comm]
  rw [hsum, mul_pow, mul_assoc, mul_comm (Real.exp (2 * κ * ξ) ^ 2),
    show Real.exp (2 * κ * ξ) ^ 2 = Real.exp (4 * κ * ξ) by
      rw [sq, ← Real.exp_add]; congr 1; ring,
    mul_assoc ((1 + Real.exp (-2 * κ * ξ)) ^ 2), ← Real.exp_add]
  congr 2; ring

private lemma varRadius_inv_le (α s κ τ : ℝ) :
    (varRadius α s κ τ)⁻¹ ≤ Real.exp (-(2 * κ - α * s) * τ) := by
  rw [varRadius_eq_neg_exp, mul_inv, ← Real.exp_neg,
    show -((2 * κ - α * s) * τ) = -(2 * κ - α * s) * τ by ring]
  have hge : 1 ≤ (1 + Real.exp (-2 * κ * τ)) ^ 2 := by nlinarith [Real.exp_pos (-2 * κ * τ)]
  simpa using mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hge) (Real.exp_pos _).le

private lemma varRadius_ratio_le {α s κ ξ τ : ℝ} (hκ : 0 < κ) (hξ : 0 ≤ ξ) :
    varRadius α s κ ξ / varRadius α s κ τ ≤ 4 * Real.exp (-(2 * κ - α * s) * (τ - ξ)) := by
  rw [varRadius_eq_neg_exp, varRadius_eq_neg_exp, mul_div_mul_comm]
  have h1 : 1 ≤ (1 + Real.exp (-2 * κ * τ)) ^ 2 := by nlinarith [Real.exp_pos (-2 * κ * τ)]
  have h2 : 1 + Real.exp (-2 * κ * ξ) ≤ 2 := by
    linarith [Real.exp_le_one_iff.mpr (by nlinarith : -2 * κ * ξ ≤ 0)]
  have h0 : 0 ≤ 1 + Real.exp (-2 * κ * ξ) := by positivity
  have hsq : (1 + Real.exp (-2 * κ * ξ)) ^ 2 / (1 + Real.exp (-2 * κ * τ)) ^ 2 ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  rw [← Real.exp_sub, show (2 * κ - α * s) * ξ - (2 * κ - α * s) * τ =
    -(2 * κ - α * s) * (τ - ξ) by ring]
  exact mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le

private lemma hasDerivAt_varRadius (α s κ ξ : ℝ) :
    HasDerivAt (varRadius α s κ)
      (-(α * s + 2 * κ * Real.cos (rightTheta0 κ ξ)) * varRadius α s κ ξ) ξ := by
  have he :=
    ((((hasDerivAt_id' ξ).const_mul (2 * κ)).congr_deriv (mul_one _)).exp).const_add 1
  have h1 := he.mul he
  have h2 :=
    (((hasDerivAt_id' ξ).const_mul (-(2 * κ + α * s))).congr_deriv (mul_one _)).exp
  rw [varRadius_def]
  refine ((h1.mul h2).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by simp [sq])).congr_deriv
    ?_
  dsimp only [Pi.mul_apply]
  rw [cos_rightTheta0]
  have hpos : 1 + Real.exp (2 * κ * ξ) ≠ 0 := by positivity
  field_simp [hpos]; ring

/-- Composition law for `varRot`. -/
theorem varRot_add (φ₁ φ₂ : ℝ) (v : ℝ × ℝ) :
    varRot φ₁ (varRot φ₂ v) = varRot (φ₁ + φ₂) v := by
  ext <;> simp [varRot_apply, Real.cos_add, Real.sin_add] <;> ring

/-- Zero-angle identity for `varRot`. -/
theorem varRot_zero (v : ℝ × ℝ) : varRot 0 v = v := by simp [varRot_apply]

private lemma varRot_neg (φ : ℝ) (v : ℝ × ℝ) : varRot φ (-v) = -varRot φ v := by
  ext <;> simp [varRot_apply] <;> ring

/-- Scalar linearity of `varRot`. -/
theorem varRot_smul (φ c : ℝ) (v : ℝ × ℝ) : varRot φ (c • v) = c • varRot φ v := by
  ext <;> simp [varRot_apply] <;> ring

private lemma norm_varRot_le (φ : ℝ) (v : ℝ × ℝ) : ‖varRot φ v‖ ≤ 2 * ‖v‖ := by
  have hc := Real.abs_cos_le_one φ; have hs := Real.abs_sin_le_one φ
  have h1 := norm_fst_le v; have h2 := norm_snd_le v
  rw [Real.norm_eq_abs] at h1 h2
  rw [Prod.norm_def, max_le_iff]; simp only [varRot_apply, Real.norm_eq_abs]
  constructor
  · calc |Real.cos φ * v.1 - Real.sin φ * v.2| ≤ |Real.cos φ| * |v.1| + |Real.sin φ| * |v.2| := by
          rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
      _ ≤ 1 * ‖v‖ + 1 * ‖v‖ := by gcongr
      _ = 2 * ‖v‖ := by ring
  · calc |Real.sin φ * v.1 + Real.cos φ * v.2| ≤ |Real.sin φ| * |v.1| + |Real.cos φ| * |v.2| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ 1 * ‖v‖ + 1 * ‖v‖ := by gcongr
      _ = 2 * ‖v‖ := by ring

private lemma hasDerivAt_varRot_neg_mul {s : ℝ} {g : ℝ → ℝ × ℝ} {g' : ℝ × ℝ} {ξ : ℝ}
    (hg : HasDerivAt g g' ξ) :
    HasDerivAt (fun τ ↦ varRot (-s * τ) (g τ))
      ((s * (varRot (-s * ξ) (g ξ)).2, -s * (varRot (-s * ξ) (g ξ)).1) +
        varRot (-s * ξ) g') ξ := by
  have hφ : HasDerivAt (fun τ ↦ -s * τ) (-s) ξ := by simpa using (hasDerivAt_id ξ).const_mul (-s)
  have h1 := (hφ.cos.mul hg.fst).sub (hφ.sin.mul hg.snd)
  have h2 := (hφ.sin.mul hg.fst).add (hφ.cos.mul hg.snd)
  rw [show (fun τ ↦ varRot (-s * τ) (g τ)) = fun τ ↦
      (Real.cos (-s * τ) * (g τ).1 - Real.sin (-s * τ) * (g τ).2,
        Real.sin (-s * τ) * (g τ).1 + Real.cos (-s * τ) * (g τ).2) from
    funext fun τ ↦ varRot_apply _ _]
  refine (h1.prodMk h2).congr_deriv ?_
  ext <;> simp [varRot_apply] <;> ring

private lemma hasDerivAt_varRot_pos_mul {s : ℝ} {g : ℝ → ℝ × ℝ} {g' : ℝ × ℝ} {ξ : ℝ}
    (hg : HasDerivAt g g' ξ) :
    HasDerivAt (fun τ ↦ varRot (s * τ) (g τ))
      ((-s * (varRot (s * ξ) (g ξ)).2, s * (varRot (s * ξ) (g ξ)).1) +
        varRot (s * ξ) g') ξ := by
  simpa [neg_neg] using hasDerivAt_varRot_neg_mul (s := -s) hg

private lemma continuous_rightExt (g : RightBCF) : Continuous (rightExt g) :=
  g.continuous.comp (Continuous.subtype_mk (continuous_id.max continuous_const) _)

/-- Pointwise bound on `rightExt g τ`. -/
theorem norm_rightExt_le (g : RightBCF) (τ : ℝ) : |rightExt g τ| ≤ ‖g‖ := by
  simpa [Real.norm_eq_abs] using g.norm_coe_le_norm ⟨max τ 0, le_max_right τ 0⟩

/-- On `[0, ∞)`, `rightExt g τ` equals `g ⟨τ, hτ⟩`. -/
theorem rightExt_of_nonneg (g : RightBCF) {τ : ℝ} (hτ : 0 ≤ τ) :
    rightExt g τ = g ⟨τ, hτ⟩ := by
  rw [rightExt_apply]; exact congrArg g (Subtype.ext (max_eq_left hτ))

private noncomputable def rightPQKernel (α₀ s₀ κ₀ : ℝ) (g₂ g₃ : RightBCF) (τ : ℝ) : ℝ × ℝ :=
  (varRadius α₀ s₀ κ₀ τ)⁻¹ • varRot (s₀ * τ) (rightExt g₂ τ, rightExt g₃ τ)

private lemma continuous_rightPQKernel (α₀ s₀ κ₀ : ℝ) (g₂ g₃ : RightBCF) :
    Continuous (rightPQKernel α₀ s₀ κ₀ g₂ g₃) := by
  rw [show rightPQKernel α₀ s₀ κ₀ g₂ g₃ = fun τ ↦
    (varRadius α₀ s₀ κ₀ τ)⁻¹ • varRot (s₀ * τ) (rightExt g₂ τ, rightExt g₃ τ) from rfl]
  simp_rw [varRot_def]
  have h1 : Continuous (fun τ ↦ varRadius α₀ s₀ κ₀ τ) := by simp_rw [varRadius_def]; fun_prop
  have h2 := continuous_rightExt g₂
  have h3 := continuous_rightExt g₃
  exact (h1.inv₀ fun τ ↦ (varRadius_pos α₀ s₀ κ₀ τ).ne').smul
    (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul h2 |>.sub
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul h3)).prodMk
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul h2 |>.add
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul h3)))

private lemma norm_rightPQKernel_le {α₀ s₀ κ₀ : ℝ} (g₂ g₃ : RightBCF) (τ : ℝ) :
    ‖rightPQKernel α₀ s₀ κ₀ g₂ g₃ τ‖ ≤
      2 * max ‖g₂‖ ‖g₃‖ * Real.exp (-(2 * κ₀ - α₀ * s₀) * τ) := by
  have hrad := varRadius_inv_le α₀ s₀ κ₀ τ
  have hrot : ‖varRot (s₀ * τ) (rightExt g₂ τ, rightExt g₃ τ)‖ ≤ 2 * max ‖g₂‖ ‖g₃‖ := by
    refine (norm_varRot_le _ _).trans ?_
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    gcongr <;> exact norm_rightExt_le _ _
  calc ‖rightPQKernel α₀ s₀ κ₀ g₂ g₃ τ‖
      = (varRadius α₀ s₀ κ₀ τ)⁻¹ *
          ‖varRot (s₀ * τ) (rightExt g₂ τ, rightExt g₃ τ)‖ := by
        rw [rightPQKernel, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (varRadius_pos _ _ _ _).le)]
    _ ≤ Real.exp (-(2 * κ₀ - α₀ * s₀) * τ) * (2 * max ‖g₂‖ ‖g₃‖) := by gcongr
    _ = _ := by ring

private lemma integrableOn_rightPQKernel {α₀ s₀ κ₀ : ℝ}
    (hν : 0 < 2 * κ₀ - α₀ * s₀) (g₂ g₃ : RightBCF) (a : ℝ) :
    IntegrableOn (rightPQKernel α₀ s₀ κ₀ g₂ g₃) (Set.Ici a) := by
  have hcont := continuous_rightPQKernel α₀ s₀ κ₀ g₂ g₃
  have h0 : IntegrableOn (rightPQKernel α₀ s₀ κ₀ g₂ g₃) (Set.Ici 0) := by
    have hexp_oi : IntegrableOn
        (fun τ : ℝ ↦ 2 * max ‖g₂‖ ‖g₃‖ * Real.exp (-(2 * κ₀ - α₀ * s₀) * τ)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (a := -(2 * κ₀ - α₀ * s₀)) (by linarith) 0).const_mul
        (2 * max ‖g₂‖ ‖g₃‖)
    have hexp : IntegrableOn
        (fun τ : ℝ ↦ 2 * max ‖g₂‖ ‖g₃‖ * Real.exp (-(2 * κ₀ - α₀ * s₀) * τ)) (Set.Ici 0) := by
      rwa [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    refine hexp.mono' hcont.aestronglyMeasurable.restrict ?_
    filter_upwards with τ
    exact norm_rightPQKernel_le g₂ g₃ τ
  rcases le_or_gt 0 a with ha | ha
  · exact h0.mono_set (Ici_subset_Ici.mpr ha)
  · have hcompact : IntegrableOn (rightPQKernel α₀ s₀ κ₀ g₂ g₃) (Set.Icc a 0) :=
      hcont.continuousOn.integrableOn_Icc
    have hunion : Set.Ici a = Set.Icc a 0 ∪ Set.Ici 0 := by
      ext τ; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc]
      exact ⟨fun h ↦ (le_total τ 0).imp (fun h0 ↦ ⟨h, h0⟩) id,
        fun h ↦ h.elim (·.1) (fun h0 ↦ ha.le.trans h0)⟩
    rw [hunion]
    exact hcompact.union h0

/-- Right-half-line `(p, q)` Perron integral operator `I_{R,23}(g₂, g₃)(ξ)`. -/
noncomputable def rightPerronPQ (α₀ s₀ κ₀ : ℝ) (g₂ g₃ : RightBCF) (ξ : ℝ) : ℝ × ℝ :=
  -(varRadius α₀ s₀ κ₀ ξ • varRot (-s₀ * ξ)
    (∫ τ in Set.Ici ξ, (varRadius α₀ s₀ κ₀ τ)⁻¹ •
      varRot (s₀ * τ) (rightExt g₂ τ, rightExt g₃ τ)))

theorem rightPerronPQ_def :
    rightPerronPQ = fun α₀ s₀ κ₀ (g₂ g₃ : RightBCF) (ξ : ℝ) ↦
      -(varRadius α₀ s₀ κ₀ ξ • varRot (-s₀ * ξ)
        (∫ τ in Set.Ici ξ, (varRadius α₀ s₀ κ₀ τ)⁻¹ •
          varRot (s₀ * τ) (rightExt g₂ τ, rightExt g₃ τ))) := by rfl
@[simp] theorem rightPerronPQ_apply (α₀ s₀ κ₀ : ℝ) (g₂ g₃ : RightBCF) (ξ : ℝ) :
    rightPerronPQ α₀ s₀ κ₀ g₂ g₃ ξ =
      -(varRadius α₀ s₀ κ₀ ξ • varRot (-s₀ * ξ)
        (∫ τ in Set.Ici ξ, (varRadius α₀ s₀ κ₀ τ)⁻¹ •
          varRot (s₀ * τ) (rightExt g₂ τ, rightExt g₃ τ))) := by rfl

/-- Single-integral representation of `rightPerronPQ` over `Set.Ici ξ`. -/
theorem rightPerronPQ_eq_integral {α₀ s₀ κ₀ : ℝ}
    (hν : 0 < 2 * κ₀ - α₀ * s₀) (g₂ g₃ : RightBCF) (ξ : ℝ) :
    rightPerronPQ α₀ s₀ κ₀ g₂ g₃ ξ =
      -∫ τ in Set.Ici ξ, (varRadius α₀ s₀ κ₀ ξ / varRadius α₀ s₀ κ₀ τ) •
        varRot (-s₀ * (ξ - τ)) (rightExt g₂ τ, rightExt g₃ τ) := by
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    varRadius α₀ s₀ κ₀ ξ •
      (LinearMap.toContinuousLinearMap
        { toFun := varRot (-s₀ * ξ)
          map_add' := fun u v ↦ by ext <;> simp [varRot_apply] <;> ring
          map_smul' := fun c u ↦ by ext <;> simp [varRot_apply] <;> ring })
  have hint := integrableOn_rightPQKernel hν g₂ g₃ ξ
  have hcomp := L.integral_comp_comm hint
  rw [rightPerronPQ_apply]; congr 1
  change L (∫ τ in Set.Ici ξ, rightPQKernel α₀ s₀ κ₀ g₂ g₃ τ) = _
  rw [← hcomp]
  refine setIntegral_congr_fun measurableSet_Ici fun τ _ ↦ ?_
  change varRadius α₀ s₀ κ₀ ξ • varRot (-s₀ * ξ)
      ((varRadius α₀ s₀ κ₀ τ)⁻¹ • varRot (s₀ * τ) (rightExt g₂ τ, rightExt g₃ τ)) = _
  rw [varRot_smul, smul_smul, varRot_add, ← div_eq_mul_inv,
    show -s₀ * ξ + s₀ * τ = -s₀ * (ξ - τ) by ring]

/-- Tail sup-norm bound on `rightPerronPQ` over `[T, ∞)` for `0 ≤ T ≤ ξ`. -/
theorem rightPerronPQ_tail_le {α₀ s₀ κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hν : 0 < 2 * κ₀ - α₀ * s₀) (g₂ g₃ : RightBCF) {ξ T B : ℝ}
    (hT0 : 0 ≤ T) (hTξ : T ≤ ξ) (_hB : 0 ≤ B)
    (hg : ∀ τ ≥ T, max |rightExt g₂ τ| |rightExt g₃ τ| ≤ B) :
    ‖rightPerronPQ α₀ s₀ κ₀ g₂ g₃ ξ‖ ≤ 8 / (2 * κ₀ - α₀ * s₀) * B := by
  have hξ : 0 ≤ ξ := hT0.trans hTξ
  rw [rightPerronPQ_eq_integral hν g₂ g₃ ξ, norm_neg]
  let ν := 2 * κ₀ - α₀ * s₀
  have hν' : ν ≠ 0 := hν.ne'
  have hint_g : IntegrableOn
      (fun τ : ℝ ↦ 8 * B * Real.exp (-ν * (τ - ξ))) (Set.Ioi ξ) := by
    have h0 : IntegrableOn
        (fun τ : ℝ ↦ 8 * B * Real.exp (ν * ξ) * Real.exp (-ν * τ)) (Set.Ioi ξ) :=
      (integrableOn_exp_mul_Ioi (a := -ν) (by linarith) ξ).const_mul
        (8 * B * Real.exp (ν * ξ))
    refine h0.congr_fun (fun τ _ ↦ ?_) measurableSet_Ioi
    dsimp only; rw [mul_assoc (8 * B), ← Real.exp_add]; congr 2; ring
  have hI : ∫ τ in Set.Ici ξ, 8 * B * Real.exp (-ν * (τ - ξ)) = 8 * B / ν := by
    have hbot : Tendsto (fun R : ℝ ↦ -(8 * B / ν) * Real.exp (-ν * (R - ξ))) atTop (𝓝 0) := by
      have hexp : Tendsto (fun R : ℝ ↦ Real.exp (-ν * (R - ξ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (by linarith)
            (tendsto_atTop_add_const_right _ _ tendsto_id))
      simpa using (tendsto_const_nhds (x := -(8 * B / ν))).mul hexp
    have hd : ∀ R ∈ Set.Ici ξ,
        HasDerivAt (fun x : ℝ ↦ -(8 * B / ν) * Real.exp (-ν * (x - ξ)))
          (8 * B * Real.exp (-ν * (R - ξ))) R := fun R _ ↦ by
      have hid : HasDerivAt (fun x ↦ -ν * (x - ξ)) (-ν) R := by
        simpa using ((hasDerivAt_id R).sub_const ξ).const_mul (-ν)
      refine (hid.exp.const_mul (-(8 * B / ν))).congr_deriv ?_
      field_simp [hν']
    rw [integral_Ici_eq_integral_Ioi, integral_Ioi_of_hasDerivAt_of_tendsto' hd hint_g hbot]
    simp
  have hint_g_ici : IntegrableOn
      (fun τ : ℝ ↦ 8 * B * Real.exp (-ν * (τ - ξ))) (Set.Ici ξ) := by
    rwa [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_of_nonneg ?_ hint_g_ici ?_).trans_eq ?_)
  · exact ae_of_all _ fun _ ↦ norm_nonneg _
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with τ (hτ : ξ ≤ τ)
    have hrad := varRadius_ratio_le (α := α₀) (s := s₀) (τ := τ) hκ₀ hξ
    have hrot : ‖varRot (-s₀ * (ξ - τ)) (rightExt g₂ τ, rightExt g₃ τ)‖ ≤ 2 * B := by
      refine (norm_varRot_le _ _).trans ?_
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hg τ (hTξ.trans hτ)) zero_le_two
    have hrad_nn : 0 ≤ varRadius α₀ s₀ κ₀ ξ / varRadius α₀ s₀ κ₀ τ :=
      div_nonneg (varRadius_pos _ _ _ _).le (varRadius_pos _ _ _ _).le
    calc ‖(varRadius α₀ s₀ κ₀ ξ / varRadius α₀ s₀ κ₀ τ) •
            varRot (-s₀ * (ξ - τ)) (rightExt g₂ τ, rightExt g₃ τ)‖
        = (varRadius α₀ s₀ κ₀ ξ / varRadius α₀ s₀ κ₀ τ) *
            ‖varRot (-s₀ * (ξ - τ)) (rightExt g₂ τ, rightExt g₃ τ)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hrad_nn]
      _ ≤ (4 * Real.exp (-ν * (τ - ξ))) * (2 * B) := by gcongr
      _ = 8 * B * Real.exp (-ν * (τ - ξ)) := by ring
  · rw [hI]; ring

/-- Uniform norm bound on `rightPerronPQ` for `ξ ≥ 0`. -/
theorem norm_rightPerronPQ_le {α₀ s₀ κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hν : 0 < 2 * κ₀ - α₀ * s₀) (g₂ g₃ : RightBCF) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ‖rightPerronPQ α₀ s₀ κ₀ g₂ g₃ ξ‖ ≤ 8 / (2 * κ₀ - α₀ * s₀) * max ‖g₂‖ ‖g₃‖ :=
  rightPerronPQ_tail_le hκ₀ hν g₂ g₃ le_rfl hξ (le_max_of_le_left (norm_nonneg g₂))
    fun τ _ ↦ max_le_max (norm_rightExt_le g₂ τ) (norm_rightExt_le g₃ τ)

/-- Additivity of `rightPerronPQ` in its forcing pair `(g₂, g₃)`. -/
theorem rightPerronPQ_add {α₀ s₀ κ₀ : ℝ} (hν : 0 < 2 * κ₀ - α₀ * s₀)
    (g₂ g₂' g₃ g₃' : RightBCF) (ξ : ℝ) :
    rightPerronPQ α₀ s₀ κ₀ (g₂ + g₂') (g₃ + g₃') ξ =
      rightPerronPQ α₀ s₀ κ₀ g₂ g₃ ξ + rightPerronPQ α₀ s₀ κ₀ g₂' g₃' ξ := by
  have hint1 := integrableOn_rightPQKernel hν g₂ g₃ ξ
  have hint2 := integrableOn_rightPQKernel hν g₂' g₃' ξ
  have hker : rightPQKernel α₀ s₀ κ₀ (g₂ + g₂') (g₃ + g₃') =
      fun η ↦ rightPQKernel α₀ s₀ κ₀ g₂ g₃ η + rightPQKernel α₀ s₀ κ₀ g₂' g₃' η := by
    funext η; ext <;> simp [rightPQKernel, rightExt, varRot_apply] <;> ring
  simp only [rightPerronPQ_apply]
  change -(varRadius α₀ s₀ κ₀ ξ • varRot (-s₀ * ξ)
      (∫ η in Set.Ici ξ, rightPQKernel α₀ s₀ κ₀ (g₂ + g₂') (g₃ + g₃') η)) = _
  rw [hker, integral_add hint1 hint2]
  ext <;> simp [rightPQKernel, varRot_apply] <;> ring


private lemma hasDerivAt_rightPerronPQ {α₀ s₀ κ₀ : ℝ}
    (hν : 0 < 2 * κ₀ - α₀ * s₀) (g₂ g₃ : RightBCF) (ξ : ℝ) :
    HasDerivAt (rightPerronPQ α₀ s₀ κ₀ g₂ g₃)
      ((-(α₀ * s₀ + 2 * κ₀ * Real.cos (rightTheta0 κ₀ ξ)) *
          (rightPerronPQ α₀ s₀ κ₀ g₂ g₃ ξ).1 + s₀ * (rightPerronPQ α₀ s₀ κ₀ g₂ g₃ ξ).2 +
          rightExt g₂ ξ,
        -s₀ * (rightPerronPQ α₀ s₀ κ₀ g₂ g₃ ξ).1 -
          (α₀ * s₀ + 2 * κ₀ * Real.cos (rightTheta0 κ₀ ξ)) *
            (rightPerronPQ α₀ s₀ κ₀ g₂ g₃ ξ).2 + rightExt g₃ ξ)) ξ := by
  let F := rightPQKernel α₀ s₀ κ₀ g₂ g₃
  have hF_cont : Continuous F := continuous_rightPQKernel α₀ s₀ κ₀ g₂ g₃
  have hF_int0 : IntegrableOn F (Set.Ici 0) := integrableOn_rightPQKernel hν g₂ g₃ 0
  let C₀ := ∫ τ in Set.Ici (0 : ℝ), F τ
  let J : ℝ → ℝ × ℝ := fun x ↦ C₀ - ∫ τ in (0 : ℝ)..x, F τ
  have hJ_eq : ∀ x, ∫ τ in Set.Ici x, F τ = J x := fun x ↦ by
    have hsplit := intervalIntegral.integral_Ici_sub_Ici' hF_int0
      (integrableOn_rightPQKernel hν g₂ g₃ x)
    dsimp [J, C₀]; rw [← hsplit]; abel
  have hJ_d : HasDerivAt J (-F ξ) ξ := by
    have hint : HasDerivAt (fun x ↦ ∫ τ in (0 : ℝ)..x, F τ) (F ξ) ξ :=
      (intervalIntegral.integral_hasStrictDerivAt_right
        (hF_cont.intervalIntegrable 0 ξ) (hF_cont.stronglyMeasurableAtFilter _ _)
        hF_cont.continuousAt).hasDerivAt
    simpa using (hasDerivAt_const ξ C₀).fun_sub hint
  have hrot_d := hasDerivAt_varRot_neg_mul (s := s₀) hJ_d
  have hrad_d := hasDerivAt_varRadius α₀ s₀ κ₀ ξ
  have hfun_eq : rightPerronPQ α₀ s₀ κ₀ g₂ g₃ =
      fun x ↦ -(varRadius α₀ s₀ κ₀ x • varRot (-s₀ * x) (J x)) := by
    funext x; rw [rightPerronPQ_apply]
    exact congrArg (fun v ↦ -(varRadius α₀ s₀ κ₀ x • varRot (-s₀ * x) v)) (hJ_eq x)
  rw [hfun_eq]
  have hprod := (hrad_d.smul hrot_d).fun_neg
  refine hprod.congr_deriv ?_
  have hcancel : varRadius α₀ s₀ κ₀ ξ • varRot (-s₀ * ξ) (F ξ) =
      (rightExt g₂ ξ, rightExt g₃ ξ) := by
    dsimp [F, rightPQKernel]
    rw [varRot_smul, smul_smul, mul_inv_cancel₀ (varRadius_pos _ _ _ _).ne', one_smul,
      varRot_add, show -s₀ * ξ + s₀ * ξ = 0 by ring, varRot_zero]
  have hvarRot_neg : varRot (-s₀ * ξ) (-F ξ) = -varRot (-s₀ * ξ) (F ξ) := varRot_neg _ _
  ext
  · have hc1 := congrArg Prod.fst hcancel
    have hr1 := congrArg Prod.fst hvarRot_neg
    simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, varRot_apply] at hc1 hr1 ⊢
    rw [hr1, ← hc1]; ring
  · have hc2 := congrArg Prod.snd hcancel
    have hr2 := congrArg Prod.snd hvarRot_neg
    simp only [Prod.fst_neg, Prod.snd_neg, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, varRot_apply] at hc2 hr2 ⊢
    rw [hr2, ← hc2]; ring

private lemma rightPerronPQ_left_inverse {α₀ s₀ κ₀ : ℝ}
    (hν : 0 < 2 * κ₀ - α₀ * s₀) {v : ℝ → ℝ × ℝ} {g₂ g₃ : RightBCF}
    (hv_bdd : ∃ B, ∀ ξ ≥ 0, ‖v ξ‖ ≤ B)
    (hv_d : ∀ ξ ≥ 0, HasDerivWithinAt v
      ((-(α₀ * s₀ + 2 * κ₀ * Real.cos (rightTheta0 κ₀ ξ)) * (v ξ).1 + s₀ * (v ξ).2 +
          rightExt g₂ ξ,
        -s₀ * (v ξ).1 - (α₀ * s₀ + 2 * κ₀ * Real.cos (rightTheta0 κ₀ ξ)) * (v ξ).2 +
          rightExt g₃ ξ))
      (Set.Ici 0) ξ)
    {ξ : ℝ} (hξ : 0 ≤ ξ) :
    v ξ = rightPerronPQ α₀ s₀ κ₀ g₂ g₃ ξ := by
  obtain ⟨B, hB⟩ := hv_bdd
  let z : ℝ → ℝ × ℝ := fun τ ↦ (varRadius α₀ s₀ κ₀ τ)⁻¹ • varRot (s₀ * τ) (v τ)
  have hz_cont : ContinuousWithinAt z (Set.Ici ξ) ξ := by
    have hrad : ContinuousAt (fun τ ↦ (varRadius α₀ s₀ κ₀ τ)⁻¹) ξ :=
      ((hasDerivAt_varRadius α₀ s₀ κ₀ ξ).continuousAt).inv₀ (varRadius_pos _ _ _ _).ne'
    have hv_c : ContinuousWithinAt v (Set.Ici ξ) ξ :=
      (hv_d ξ hξ).continuousWithinAt.mono (Ici_subset_Ici.mpr hξ)
    have hrot_c : ContinuousWithinAt (fun τ ↦ varRot (s₀ * τ) (v τ)) (Set.Ici ξ) ξ := by
      simp_rw [varRot_def]
      exact (((Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).continuousWithinAt.mul hv_c.fst).sub
        ((Real.continuous_sin.comp
        (continuous_const.mul continuous_id)).continuousWithinAt.mul hv_c.snd)).prodMk
        (((Real.continuous_sin.comp
        (continuous_const.mul continuous_id)).continuousWithinAt.mul hv_c.fst).add
        ((Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).continuousWithinAt.mul hv_c.snd))
    exact hrad.continuousWithinAt.smul hrot_c
  have hz_d : ∀ τ ∈ Set.Ioi ξ, HasDerivAt z (rightPQKernel α₀ s₀ κ₀ g₂ g₃ τ) τ := by
    intro τ (hτ : ξ < τ)
    have hv_at := (hv_d τ (hξ.trans hτ.le)).hasDerivAt (Ici_mem_nhds (hξ.trans_lt hτ))
    have hrad : HasDerivAt (fun t ↦ (varRadius α₀ s₀ κ₀ t)⁻¹)
        ((α₀ * s₀ + 2 * κ₀ * Real.cos (rightTheta0 κ₀ τ)) * (varRadius α₀ s₀ κ₀ τ)⁻¹) τ := by
      refine ((hasDerivAt_varRadius α₀ s₀ κ₀ τ).inv (varRadius_pos _ _ _ _).ne').congr_deriv ?_
      have hr : varRadius α₀ s₀ κ₀ τ ≠ 0 := (varRadius_pos _ _ _ _).ne'
      field_simp [hr]
    have hrot := hasDerivAt_varRot_pos_mul (s := s₀) hv_at
    refine (hrad.smul hrot).congr_deriv ?_
    ext <;> simp only [rightPQKernel, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, varRot_apply] <;> ring
  have hz_tendsto : Tendsto z atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (g := fun τ ↦ Real.exp (-(2 * κ₀ - α₀ * s₀) * τ) * (2 * max B 0))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
      have hrad := varRadius_inv_le α₀ s₀ κ₀ τ
      have hrot : ‖varRot (s₀ * τ) (v τ)‖ ≤ 2 * max B 0 :=
        (norm_varRot_le _ _).trans (by gcongr; exact (hB τ hτ).trans (le_max_left _ _))
      calc ‖z τ‖
          = (varRadius α₀ s₀ κ₀ τ)⁻¹ * ‖varRot (s₀ * τ) (v τ)‖ := by
            dsimp [z]
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (varRadius_pos _ _ _ _).le)]
        _ ≤ Real.exp (-(2 * κ₀ - α₀ * s₀) * τ) * (2 * max B 0) := by gcongr
    · have hexp : Tendsto (fun τ : ℝ ↦ Real.exp (-(2 * κ₀ - α₀ * s₀) * τ)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
      simpa using hexp.mul_const (2 * max B 0)
  have hint_oi : IntegrableOn (rightPQKernel α₀ s₀ κ₀ g₂ g₃) (Set.Ioi ξ) :=
    (integrableOn_rightPQKernel hν g₂ g₃ ξ).mono_set Ioi_subset_Ici_self
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hz_cont hz_d hint_oi hz_tendsto
  rw [zero_sub, ← integral_Ici_eq_integral_Ioi] at hftc
  rw [rightPerronPQ_apply]
  change v ξ = -(varRadius α₀ s₀ κ₀ ξ •
    varRot (-s₀ * ξ) (∫ τ in Set.Ici ξ, rightPQKernel α₀ s₀ κ₀ g₂ g₃ τ))
  rw [hftc, varRot_neg, smul_neg, neg_neg]
  dsimp [z]
  rw [varRot_smul, smul_smul, mul_inv_cancel₀ (varRadius_pos _ _ _ _).ne', one_smul, varRot_add,
    show -s₀ * ξ + s₀ * ξ = 0 by ring, varRot_zero]

/-- Right-half-line `θ` Perron integral operator `I_{R,1}(g₁, g₂, g₃)(ξ)`. -/
noncomputable def rightPerronTheta (α₀ s₀ κ₀ : ℝ) (g₁ g₂ g₃ : RightBCF) (ξ : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..ξ, (rightTheta0Deriv κ₀ ξ / rightTheta0Deriv κ₀ τ) *
    (Real.sin (rightTheta0 κ₀ τ) * (rightPerronPQ α₀ s₀ κ₀ g₂ g₃ τ).1 + rightExt g₁ τ)

theorem rightPerronTheta_def :
    rightPerronTheta = fun α₀ s₀ κ₀ (g₁ g₂ g₃ : RightBCF) (ξ : ℝ) ↦
      ∫ τ in (0 : ℝ)..ξ, (rightTheta0Deriv κ₀ ξ / rightTheta0Deriv κ₀ τ) *
        (Real.sin (rightTheta0 κ₀ τ) * (rightPerronPQ α₀ s₀ κ₀ g₂ g₃ τ).1 + rightExt g₁ τ) :=
  by rfl
@[simp] theorem rightPerronTheta_apply (α₀ s₀ κ₀ : ℝ) (g₁ g₂ g₃ : RightBCF) (ξ : ℝ) :
    rightPerronTheta α₀ s₀ κ₀ g₁ g₂ g₃ ξ =
      ∫ τ in (0 : ℝ)..ξ, (rightTheta0Deriv κ₀ ξ / rightTheta0Deriv κ₀ τ) *
        (Real.sin (rightTheta0 κ₀ τ) * (rightPerronPQ α₀ s₀ κ₀ g₂ g₃ τ).1 + rightExt g₁ τ) :=
  by rfl

private lemma rightPerronTheta_zero (α₀ s₀ κ₀ : ℝ) (g₁ g₂ g₃ : RightBCF) :
    rightPerronTheta α₀ s₀ κ₀ g₁ g₂ g₃ 0 = 0 := by
  simp

private lemma rightPerronTheta_eq_mul_integral {α₀ s₀ κ₀ : ℝ} (g₁ g₂ g₃ : RightBCF) (ξ : ℝ) :
    rightPerronTheta α₀ s₀ κ₀ g₁ g₂ g₃ ξ =
      rightTheta0Deriv κ₀ ξ * ∫ τ in (0 : ℝ)..ξ, (rightTheta0Deriv κ₀ τ)⁻¹ *
        (Real.sin (rightTheta0 κ₀ τ) * (rightPerronPQ α₀ s₀ κ₀ g₂ g₃ τ).1 + rightExt g₁ τ) := by
  rw [rightPerronTheta_apply]
  trans ∫ τ in (0 : ℝ)..ξ, rightTheta0Deriv κ₀ ξ * ((rightTheta0Deriv κ₀ τ)⁻¹ *
      (Real.sin (rightTheta0 κ₀ τ) * (rightPerronPQ α₀ s₀ κ₀ g₂ g₃ τ).1 + rightExt g₁ τ))
  · exact intervalIntegral.integral_congr fun τ _ ↦ by ring
  · exact intervalIntegral.integral_const_mul _ _

private lemma continuous_rightPerronPQ {α₀ s₀ κ₀ : ℝ}
    (hν : 0 < 2 * κ₀ - α₀ * s₀) (g₂ g₃ : RightBCF) :
    Continuous (rightPerronPQ α₀ s₀ κ₀ g₂ g₃) :=
  (show Differentiable ℝ (rightPerronPQ α₀ s₀ κ₀ g₂ g₃) from
    fun ξ ↦ (hasDerivAt_rightPerronPQ hν g₂ g₃ ξ).differentiableAt).continuous

/-- Uniform norm bound on `rightPerronTheta` for `ξ ≥ 0`. -/
theorem norm_rightPerronTheta_le {α₀ s₀ κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hν : 0 < 2 * κ₀ - α₀ * s₀) (g₁ g₂ g₃ : RightBCF) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    |rightPerronTheta α₀ s₀ κ₀ g₁ g₂ g₃ ξ| ≤
      (2 / κ₀) * (8 / (2 * κ₀ - α₀ * s₀) * max ‖g₂‖ ‖g₃‖ + ‖g₁‖) := by
  let M := 8 / (2 * κ₀ - α₀ * s₀) * max ‖g₂‖ ‖g₃‖ + ‖g₁‖
  have hM : 0 ≤ M := by
    have h0 : 0 ≤ 8 / (2 * κ₀ - α₀ * s₀) := div_nonneg (by norm_num) hν.le
    positivity
  have hcont : Continuous (fun τ ↦ (rightTheta0Deriv κ₀ ξ / rightTheta0Deriv κ₀ τ) *
      (Real.sin (rightTheta0 κ₀ τ) * (rightPerronPQ α₀ s₀ κ₀ g₂ g₃ τ).1 + rightExt g₁ τ)) := by
    have hd := continuous_rightTheta0Deriv κ₀
    have hsin : Continuous (fun τ ↦ Real.sin (rightTheta0 κ₀ τ)) :=
      Real.continuous_sin.comp (by simp_rw [rightTheta0_def]; fun_prop)
    exact ((continuous_const.div hd (fun τ ↦ (rightTheta0Deriv_pos hκ₀ τ).ne')).mul
      ((hsin.mul (continuous_fst.comp (continuous_rightPerronPQ hν g₂ g₃))).add
        (continuous_rightExt g₁)))
  have hcont_exp : Continuous (fun τ : ℝ ↦ 2 * M * Real.exp (-κ₀ * (ξ - τ))) := by fun_prop
  have hI : ∫ τ in (0 : ℝ)..ξ, 2 * M * Real.exp (-κ₀ * (ξ - τ)) =
      2 * M / κ₀ * (1 - Real.exp (-κ₀ * ξ)) := by
    have hd : ∀ τ, HasDerivAt (fun t ↦ 2 * M / κ₀ * Real.exp (-κ₀ * (ξ - t)))
        (2 * M * Real.exp (-κ₀ * (ξ - τ))) τ := fun τ ↦ by
      have hid : HasDerivAt (fun t ↦ -κ₀ * (ξ - t)) κ₀ τ := by
        simpa using ((hasDerivAt_id τ).const_sub ξ).const_mul (-κ₀)
      refine (hid.exp.const_mul (2 * M / κ₀)).congr_deriv ?_
      field_simp [hκ₀.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd τ)
      (hcont_exp.intervalIntegrable 0 ξ)]
    simp; ring
  have hbound : ∫ τ in (0 : ℝ)..ξ, ‖(rightTheta0Deriv κ₀ ξ / rightTheta0Deriv κ₀ τ) *
      (Real.sin (rightTheta0 κ₀ τ) * (rightPerronPQ α₀ s₀ κ₀ g₂ g₃ τ).1 + rightExt g₁ τ)‖ ≤
      ∫ τ in (0 : ℝ)..ξ, 2 * M * Real.exp (-κ₀ * (ξ - τ)) := by
    refine intervalIntegral.integral_mono_on hξ (hcont.norm.intervalIntegrable 0 ξ)
      (hcont_exp.intervalIntegrable 0 ξ) fun τ hτ ↦ ?_
    have hrat := rightTheta0Deriv_ratio_le (ξ := ξ) hκ₀ hτ.1
    have hrat_nn : 0 ≤ rightTheta0Deriv κ₀ ξ / rightTheta0Deriv κ₀ τ :=
      div_nonneg (rightTheta0Deriv_pos hκ₀ ξ).le (rightTheta0Deriv_pos hκ₀ τ).le
    have hpq : |(rightPerronPQ α₀ s₀ κ₀ g₂ g₃ τ).1| ≤
        8 / (2 * κ₀ - α₀ * s₀) * max ‖g₂‖ ‖g₃‖ :=
      (norm_fst_le _).trans (norm_rightPerronPQ_le hκ₀ hν g₂ g₃ hτ.1)
    have hg1 := norm_rightExt_le g₁ τ
    have hsin : |Real.sin (rightTheta0 κ₀ τ)| ≤ 1 := Real.abs_sin_le_one _
    have hterm : |Real.sin (rightTheta0 κ₀ τ) * (rightPerronPQ α₀ s₀ κ₀ g₂ g₃ τ).1 +
        rightExt g₁ τ| ≤ M := by
      calc _ ≤ |Real.sin (rightTheta0 κ₀ τ)| * |(rightPerronPQ α₀ s₀ κ₀ g₂ g₃ τ).1| +
            |rightExt g₁ τ| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
        _ ≤ 1 * (8 / (2 * κ₀ - α₀ * s₀) * max ‖g₂‖ ‖g₃‖) + ‖g₁‖ := by gcongr
        _ = M := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hrat_nn]
    calc (rightTheta0Deriv κ₀ ξ / rightTheta0Deriv κ₀ τ) *
          |Real.sin (rightTheta0 κ₀ τ) * (rightPerronPQ α₀ s₀ κ₀ g₂ g₃ τ).1 + rightExt g₁ τ|
        ≤ (2 * Real.exp (-κ₀ * (ξ - τ))) * M := by gcongr
      _ = 2 * M * Real.exp (-κ₀ * (ξ - τ)) := by ring
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm hξ).trans
    (hbound.trans (hI.le.trans ?_))
  have hexp_pos : 0 < Real.exp (-κ₀ * ξ) := Real.exp_pos _
  have h1 : 1 - Real.exp (-κ₀ * ξ) ≤ 1 := by linarith
  have h2 : 2 * M / κ₀ * (1 - Real.exp (-κ₀ * ξ)) ≤ 2 * M / κ₀ * 1 :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith [show 2 * M / κ₀ * 1 = 2 / κ₀ * M by ring]

/-- Tail sup-norm bound on `rightPerronTheta` splitting `[0, ξ] = [0, T] ∪ [T, ξ]`. -/
theorem rightPerronTheta_tail_le {α₀ s₀ κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hν : 0 < 2 * κ₀ - α₀ * s₀) (g₁ g₂ g₃ : RightBCF) {ξ T B M : ℝ}
    (hT0 : 0 ≤ T) (hTξ : T ≤ ξ) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (h_tail : ∀ τ ≥ T, |Real.sin (rightTheta0 κ₀ τ) *
      (rightPerronPQ α₀ s₀ κ₀ g₂ g₃ τ).1 + rightExt g₁ τ| ≤ B)
    (h_all : ∀ τ ≥ 0, |Real.sin (rightTheta0 κ₀ τ) *
      (rightPerronPQ α₀ s₀ κ₀ g₂ g₃ τ).1 + rightExt g₁ τ| ≤ M) :
    |rightPerronTheta α₀ s₀ κ₀ g₁ g₂ g₃ ξ| ≤
      2 / κ₀ * B + 2 / κ₀ * M * Real.exp (-κ₀ * (ξ - T)) := by
  let ker : ℝ → ℝ := fun τ ↦ (rightTheta0Deriv κ₀ ξ / rightTheta0Deriv κ₀ τ) *
    (Real.sin (rightTheta0 κ₀ τ) * (rightPerronPQ α₀ s₀ κ₀ g₂ g₃ τ).1 + rightExt g₁ τ)
  have hcont : Continuous ker := by
    have hd := continuous_rightTheta0Deriv κ₀
    have hsin : Continuous (fun τ ↦ Real.sin (rightTheta0 κ₀ τ)) :=
      Real.continuous_sin.comp (by simp_rw [rightTheta0_def]; fun_prop)
    exact ((continuous_const.div hd (fun τ ↦ (rightTheta0Deriv_pos hκ₀ τ).ne')).mul
      ((hsin.mul (continuous_fst.comp (continuous_rightPerronPQ hν g₂ g₃))).add
        (continuous_rightExt g₁)))
  have hsplit : rightPerronTheta α₀ s₀ κ₀ g₁ g₂ g₃ ξ =
      (∫ τ in (0 : ℝ)..T, ker τ) + ∫ τ in T..ξ, ker τ := by
    rw [rightPerronTheta_apply]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 T) (hcont.intervalIntegrable T ξ)).symm
  have hseg : ∀ {a b C : ℝ}, 0 ≤ a → a ≤ b → 0 ≤ C →
      (∀ τ ∈ Set.Icc a b, |Real.sin (rightTheta0 κ₀ τ) *
        (rightPerronPQ α₀ s₀ κ₀ g₂ g₃ τ).1 + rightExt g₁ τ| ≤ C) →
      |∫ τ in a..b, ker τ| ≤
        2 * C / κ₀ * (Real.exp (-κ₀ * (ξ - b)) - Real.exp (-κ₀ * (ξ - a))) := by
    intro a b C ha hab _ hbd
    have hcexp : Continuous (fun τ : ℝ ↦ 2 * C * Real.exp (-κ₀ * (ξ - τ))) := by fun_prop
    have hI : ∫ τ in a..b, 2 * C * Real.exp (-κ₀ * (ξ - τ)) =
        2 * C / κ₀ * (Real.exp (-κ₀ * (ξ - b)) - Real.exp (-κ₀ * (ξ - a))) := by
      have hd : ∀ τ, HasDerivAt (fun t ↦ 2 * C / κ₀ * Real.exp (-κ₀ * (ξ - t)))
          (2 * C * Real.exp (-κ₀ * (ξ - τ))) τ := fun τ ↦ by
        have hid : HasDerivAt (fun t ↦ -κ₀ * (ξ - t)) κ₀ τ := by
          simpa using ((hasDerivAt_id τ).const_sub ξ).const_mul (-κ₀)
        refine (hid.exp.const_mul (2 * C / κ₀)).congr_deriv ?_
        field_simp [hκ₀.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd τ)
        (hcexp.intervalIntegrable a b)]
      ring
    have hm : ∫ τ in a..b, ‖ker τ‖ ≤ ∫ τ in a..b, 2 * C * Real.exp (-κ₀ * (ξ - τ)) := by
      refine intervalIntegral.integral_mono_on hab (hcont.norm.intervalIntegrable a b)
        (hcexp.intervalIntegrable a b) fun τ hτ ↦ ?_
      have hrat := rightTheta0Deriv_ratio_le (ξ := ξ) hκ₀ (ha.trans hτ.1)
      have hrat_nn : 0 ≤ rightTheta0Deriv κ₀ ξ / rightTheta0Deriv κ₀ τ :=
        div_nonneg (rightTheta0Deriv_pos hκ₀ ξ).le (rightTheta0Deriv_pos hκ₀ τ).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hrat_nn]
      calc (rightTheta0Deriv κ₀ ξ / rightTheta0Deriv κ₀ τ) *
            |Real.sin (rightTheta0 κ₀ τ) * (rightPerronPQ α₀ s₀ κ₀ g₂ g₃ τ).1 + rightExt g₁ τ|
          ≤ (2 * Real.exp (-κ₀ * (ξ - τ))) * C := mul_le_mul hrat (hbd τ hτ) (abs_nonneg _)
            (by positivity)
        _ = 2 * C * Real.exp (-κ₀ * (ξ - τ)) := by ring
    rw [← Real.norm_eq_abs]
    exact (intervalIntegral.norm_integral_le_integral_norm hab).trans (hm.trans_eq hI)
  have h1 : |∫ τ in (0 : ℝ)..T, ker τ| ≤ 2 / κ₀ * M * Real.exp (-κ₀ * (ξ - T)) := by
    refine (hseg le_rfl hT0 hM fun τ hτ ↦ h_all τ hτ.1).trans ?_
    have hexp : 0 < Real.exp (-κ₀ * (ξ - 0)) := Real.exp_pos _
    have hsub : Real.exp (-κ₀ * (ξ - T)) - Real.exp (-κ₀ * (ξ - 0)) ≤
        Real.exp (-κ₀ * (ξ - T)) := by linarith
    calc 2 * M / κ₀ * (Real.exp (-κ₀ * (ξ - T)) - Real.exp (-κ₀ * (ξ - 0)))
        ≤ 2 * M / κ₀ * Real.exp (-κ₀ * (ξ - T)) :=
          mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = 2 / κ₀ * M * Real.exp (-κ₀ * (ξ - T)) := by ring
  have h2 : |∫ τ in T..ξ, ker τ| ≤ 2 / κ₀ * B := by
    refine (hseg hT0 hTξ hB fun τ hτ ↦ h_tail τ hτ.1).trans ?_
    have hexp : 0 < Real.exp (-κ₀ * (ξ - T)) := Real.exp_pos _
    have hsub : Real.exp (-κ₀ * (ξ - ξ)) - Real.exp (-κ₀ * (ξ - T)) ≤ 1 := by
      rw [sub_self, mul_zero, Real.exp_zero]; linarith
    calc 2 * B / κ₀ * (Real.exp (-κ₀ * (ξ - ξ)) - Real.exp (-κ₀ * (ξ - T)))
        ≤ 2 * B / κ₀ * 1 := mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = 2 / κ₀ * B := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)


private lemma hasDerivAt_rightPerronTheta {α₀ s₀ κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hν : 0 < 2 * κ₀ - α₀ * s₀) (g₁ g₂ g₃ : RightBCF) (ξ : ℝ) :
    HasDerivAt (rightPerronTheta α₀ s₀ κ₀ g₁ g₂ g₃)
      (κ₀ * Real.cos (rightTheta0 κ₀ ξ) * rightPerronTheta α₀ s₀ κ₀ g₁ g₂ g₃ ξ +
        Real.sin (rightTheta0 κ₀ ξ) * (rightPerronPQ α₀ s₀ κ₀ g₂ g₃ ξ).1 + rightExt g₁ ξ) ξ := by
  let ker : ℝ → ℝ := fun τ ↦ (rightTheta0Deriv κ₀ τ)⁻¹ *
    (Real.sin (rightTheta0 κ₀ τ) * (rightPerronPQ α₀ s₀ κ₀ g₂ g₃ τ).1 + rightExt g₁ τ)
  have hker_cont : Continuous ker := by
    have hd := continuous_rightTheta0Deriv κ₀
    have hsin : Continuous (fun τ ↦ Real.sin (rightTheta0 κ₀ τ)) :=
      Real.continuous_sin.comp (by simp_rw [rightTheta0_def]; fun_prop)
    exact (hd.inv₀ fun τ ↦ (rightTheta0Deriv_pos hκ₀ τ).ne').mul
      ((hsin.mul (continuous_fst.comp (continuous_rightPerronPQ hν g₂ g₃))).add
        (continuous_rightExt g₁))
  have hK_d : HasDerivAt (fun x ↦ ∫ τ in (0 : ℝ)..x, ker τ) (ker ξ) ξ :=
    (intervalIntegral.integral_hasStrictDerivAt_right
      (hker_cont.intervalIntegrable 0 ξ) (hker_cont.stronglyMeasurableAtFilter _ _)
      hker_cont.continuousAt).hasDerivAt
  have hfun_eq : rightPerronTheta α₀ s₀ κ₀ g₁ g₂ g₃ =
      fun x ↦ rightTheta0Deriv κ₀ x * ∫ τ in (0 : ℝ)..x, ker τ :=
    funext (rightPerronTheta_eq_mul_integral g₁ g₂ g₃)
  rw [hfun_eq]
  have hprod := (hasDerivAt_rightTheta0Deriv κ₀ ξ).mul hK_d
  refine hprod.congr_deriv ?_
  have hpos := (rightTheta0Deriv_pos hκ₀ ξ).ne'
  have hval : rightPerronTheta α₀ s₀ κ₀ g₁ g₂ g₃ ξ =
      rightTheta0Deriv κ₀ ξ * ∫ τ in (0 : ℝ)..ξ, ker τ :=
    rightPerronTheta_eq_mul_integral g₁ g₂ g₃ ξ
  have hid : rightTheta0Deriv κ₀ ξ * ker ξ =
      Real.sin (rightTheta0 κ₀ ξ) * (rightPerronPQ α₀ s₀ κ₀ g₂ g₃ ξ).1 + rightExt g₁ ξ := by
    dsimp [ker]; field_simp [hpos]
  dsimp only; rw [mul_assoc (κ₀ * Real.cos (rightTheta0 κ₀ ξ)), ← hval, hid]; ring

private lemma rightPerronTheta_left_inverse {α₀ s₀ κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hν : 0 < 2 * κ₀ - α₀ * s₀) {v₁ : ℝ → ℝ} {v₂₃ : ℝ → ℝ × ℝ} {g₁ g₂ g₃ : RightBCF}
    (hv₂₃ : ∀ ξ ≥ 0, v₂₃ ξ = rightPerronPQ α₀ s₀ κ₀ g₂ g₃ ξ)
    (hv₁_0 : v₁ 0 = 0)
    (hv₁_d : ∀ ξ ≥ 0, HasDerivWithinAt v₁
      (κ₀ * Real.cos (rightTheta0 κ₀ ξ) * v₁ ξ +
        Real.sin (rightTheta0 κ₀ ξ) * (v₂₃ ξ).1 + rightExt g₁ ξ) (Set.Ici 0) ξ)
    {ξ : ℝ} (hξ : 0 ≤ ξ) :
    v₁ ξ = rightPerronTheta α₀ s₀ κ₀ g₁ g₂ g₃ ξ := by
  let y : ℝ → ℝ := fun τ ↦ v₁ τ / rightTheta0Deriv κ₀ τ
  have hy_cont : ContinuousOn y (Set.Icc 0 ξ) := fun τ hτ ↦
    ((hv₁_d τ hτ.1).continuousWithinAt.mono Icc_subset_Ici_self).div
      ((hasDerivAt_rightTheta0Deriv κ₀ τ).continuousAt.continuousWithinAt)
      (rightTheta0Deriv_pos hκ₀ τ).ne'
  let ker : ℝ → ℝ := fun τ ↦ (rightTheta0Deriv κ₀ τ)⁻¹ *
    (Real.sin (rightTheta0 κ₀ τ) * (rightPerronPQ α₀ s₀ κ₀ g₂ g₃ τ).1 + rightExt g₁ τ)
  have hker_cont : Continuous ker := by
    have hd := continuous_rightTheta0Deriv κ₀
    have hsin : Continuous (fun τ ↦ Real.sin (rightTheta0 κ₀ τ)) :=
      Real.continuous_sin.comp (by simp_rw [rightTheta0_def]; fun_prop)
    exact (hd.inv₀ fun τ ↦ (rightTheta0Deriv_pos hκ₀ τ).ne').mul
      ((hsin.mul (continuous_fst.comp (continuous_rightPerronPQ hν g₂ g₃))).add
        (continuous_rightExt g₁))
  have hy_d : ∀ τ ∈ Set.Ioo 0 ξ, HasDerivAt y (ker τ) τ := fun τ hτ ↦ by
    have hv_at := (hv₁_d τ hτ.1.le).hasDerivAt (Ici_mem_nhds hτ.1)
    have hd_at := hasDerivAt_rightTheta0Deriv κ₀ τ
    refine (hv_at.div hd_at (rightTheta0Deriv_pos hκ₀ τ).ne').congr_deriv ?_
    have hpos := (rightTheta0Deriv_pos hκ₀ τ).ne'
    dsimp [ker]; rw [← hv₂₃ τ hτ.1.le]; field_simp [hpos]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hξ hy_cont hy_d
    (hker_cont.intervalIntegrable 0 ξ)
  rw [rightPerronTheta_eq_mul_integral]
  have hy0 : y 0 = 0 := by simp [y, hv₁_0]
  rw [hy0, sub_zero] at hftc
  change v₁ ξ = rightTheta0Deriv κ₀ ξ * ∫ τ in (0 : ℝ)..ξ, ker τ
  rw [hftc]; dsimp [y]
  exact (mul_div_cancel₀ _ (rightTheta0Deriv_pos hκ₀ ξ).ne').symm

/-- Continuous linear Perron integral operator `RightBCF3 →L[ℝ] RightBCF3` inverting
`w ↦ w' - A_R(ξ) w` subject to `w₁(0) = 0`. -/
noncomputable def rightPerronOp (α₀ s₀ κ₀ : ℝ) (hκ₀ : 0 < κ₀)
    (hν : 0 < 2 * κ₀ - α₀ * s₀) : RightBCF3 →L[ℝ] RightBCF3 :=
  let C₂₃ : ℝ := 8 / (2 * κ₀ - α₀ * s₀)
  let C₁ : ℝ := 2 / κ₀ * (C₂₃ + 1)
  let op : RightBCF3 →ₗ[ℝ] RightBCF3 :=
    { toFun := fun g ↦
        (BoundedContinuousFunction.ofNormedAddCommGroup
          (fun τ : Set.Ici (0 : ℝ) ↦ rightPerronTheta α₀ s₀ κ₀ g.1 g.2.1 g.2.2 τ.1)
          ((show Differentiable ℝ (rightPerronTheta α₀ s₀ κ₀ g.1 g.2.1 g.2.2) from
            fun ξ ↦ (hasDerivAt_rightPerronTheta hκ₀ hν g.1 g.2.1 g.2.2 ξ).differentiableAt
            ).continuous.comp continuous_subtype_val)
          (C₁ * ‖g‖)
          (fun τ ↦ by
            rw [Real.norm_eq_abs]
            refine (norm_rightPerronTheta_le hκ₀ hν g.1 g.2.1 g.2.2 τ.2).trans ?_
            have h1 : ‖g.1‖ ≤ ‖g‖ := norm_fst_le g
            have h2 : ‖g.2.1‖ ≤ ‖g‖ := (norm_fst_le g.2).trans (norm_snd_le g)
            have h3 : ‖g.2.2‖ ≤ ‖g‖ := (norm_snd_le g.2).trans (norm_snd_le g)
            have hC23 : 0 ≤ C₂₃ := div_nonneg (by norm_num) hν.le
            have hmax : max ‖g.2.1‖ ‖g.2.2‖ ≤ ‖g‖ := max_le h2 h3
            calc 2 / κ₀ * (C₂₃ * max ‖g.2.1‖ ‖g.2.2‖ + ‖g.1‖)
                ≤ 2 / κ₀ * (C₂₃ * ‖g‖ + ‖g‖) := by gcongr
              _ = C₁ * ‖g‖ := by dsimp [C₁]; ring),
         BoundedContinuousFunction.ofNormedAddCommGroup
          (fun τ : Set.Ici (0 : ℝ) ↦ (rightPerronPQ α₀ s₀ κ₀ g.2.1 g.2.2 τ.1).1)
          ((continuous_fst.comp (continuous_rightPerronPQ hν g.2.1 g.2.2)).comp
            continuous_subtype_val)
          (C₂₃ * ‖g‖)
          (fun τ ↦ by
            rw [Real.norm_eq_abs]
            refine ((norm_fst_le _).trans (norm_rightPerronPQ_le hκ₀ hν g.2.1 g.2.2 τ.2)).trans ?_
            have h2 : ‖g.2.1‖ ≤ ‖g‖ := (norm_fst_le g.2).trans (norm_snd_le g)
            have h3 : ‖g.2.2‖ ≤ ‖g‖ := (norm_snd_le g.2).trans (norm_snd_le g)
            have hC23 : 0 ≤ C₂₃ := div_nonneg (by norm_num) hν.le
            exact mul_le_mul_of_nonneg_left (max_le h2 h3) hC23),
         BoundedContinuousFunction.ofNormedAddCommGroup
          (fun τ : Set.Ici (0 : ℝ) ↦ (rightPerronPQ α₀ s₀ κ₀ g.2.1 g.2.2 τ.1).2)
          ((continuous_snd.comp (continuous_rightPerronPQ hν g.2.1 g.2.2)).comp
            continuous_subtype_val)
          (C₂₃ * ‖g‖)
          (fun τ ↦ by
            rw [Real.norm_eq_abs]
            refine ((norm_snd_le _).trans (norm_rightPerronPQ_le hκ₀ hν g.2.1 g.2.2 τ.2)).trans ?_
            have h2 : ‖g.2.1‖ ≤ ‖g‖ := (norm_fst_le g.2).trans (norm_snd_le g)
            have h3 : ‖g.2.2‖ ≤ ‖g‖ := (norm_snd_le g.2).trans (norm_snd_le g)
            have hC23 : 0 ≤ C₂₃ := div_nonneg (by norm_num) hν.le
            exact mul_le_mul_of_nonneg_left (max_le h2 h3) hC23))
      map_add' := fun f g ↦ by
        have hpq : ∀ τ : ℝ, rightPerronPQ α₀ s₀ κ₀ (f.2.1 + g.2.1) (f.2.2 + g.2.2) τ =
            rightPerronPQ α₀ s₀ κ₀ f.2.1 f.2.2 τ +
              rightPerronPQ α₀ s₀ κ₀ g.2.1 g.2.2 τ := fun τ ↦ by
          have hint1 := integrableOn_rightPQKernel hν f.2.1 f.2.2 τ
          have hint2 := integrableOn_rightPQKernel hν g.2.1 g.2.2 τ
          have hker : rightPQKernel α₀ s₀ κ₀ (f.2.1 + g.2.1) (f.2.2 + g.2.2) =
              fun η ↦ rightPQKernel α₀ s₀ κ₀ f.2.1 f.2.2 η +
                rightPQKernel α₀ s₀ κ₀ g.2.1 g.2.2 η := by
            funext η; ext <;> simp [rightPQKernel, rightExt, varRot_apply] <;> ring
          simp only [rightPerronPQ_apply]
          change -(varRadius α₀ s₀ κ₀ τ • varRot (-s₀ * τ)
              (∫ η in Set.Ici τ, rightPQKernel α₀ s₀ κ₀ (f.2.1 + g.2.1) (f.2.2 + g.2.2) η)) = _
          rw [hker, integral_add hint1 hint2]
          ext <;> simp [rightPQKernel, varRot_apply] <;> ring
        have hth : ∀ τ : ℝ, rightPerronTheta α₀ s₀ κ₀ (f.1 + g.1) (f.2.1 + g.2.1)
            (f.2.2 + g.2.2) τ =
            rightPerronTheta α₀ s₀ κ₀ f.1 f.2.1 f.2.2 τ +
              rightPerronTheta α₀ s₀ κ₀ g.1 g.2.1 g.2.2 τ := fun τ ↦ by
          have hadd : ∀ η,
              (rightTheta0Deriv κ₀ τ / rightTheta0Deriv κ₀ η) *
                (Real.sin (rightTheta0 κ₀ η) *
                  (rightPerronPQ α₀ s₀ κ₀ (f.2.1 + g.2.1) (f.2.2 + g.2.2) η).1 +
                  rightExt (f.1 + g.1) η) =
              (rightTheta0Deriv κ₀ τ / rightTheta0Deriv κ₀ η) *
                (Real.sin (rightTheta0 κ₀ η) *
                  (rightPerronPQ α₀ s₀ κ₀ f.2.1 f.2.2 η).1 + rightExt f.1 η) +
              (rightTheta0Deriv κ₀ τ / rightTheta0Deriv κ₀ η) *
                (Real.sin (rightTheta0 κ₀ η) *
                  (rightPerronPQ α₀ s₀ κ₀ g.2.1 g.2.2 η).1 + rightExt g.1 η) := fun η ↦ by
            rw [hpq η]; simp [rightExt]; ring
          have hd := continuous_rightTheta0Deriv κ₀
          have hsin : Continuous (fun η ↦ Real.sin (rightTheta0 κ₀ η)) :=
            Real.continuous_sin.comp (by simp_rw [rightTheta0_def]; fun_prop)
          have hcf : Continuous (fun η ↦ (rightTheta0Deriv κ₀ τ / rightTheta0Deriv κ₀ η) *
              (Real.sin (rightTheta0 κ₀ η) * (rightPerronPQ α₀ s₀ κ₀ f.2.1 f.2.2 η).1 +
                rightExt f.1 η)) :=
            (continuous_const.div hd (fun η ↦ (rightTheta0Deriv_pos hκ₀ η).ne')).mul
              ((hsin.mul (continuous_fst.comp (continuous_rightPerronPQ hν f.2.1 f.2.2))).add
                (continuous_rightExt f.1))
          have hcg : Continuous (fun η ↦ (rightTheta0Deriv κ₀ τ / rightTheta0Deriv κ₀ η) *
              (Real.sin (rightTheta0 κ₀ η) * (rightPerronPQ α₀ s₀ κ₀ g.2.1 g.2.2 η).1 +
                rightExt g.1 η)) :=
            (continuous_const.div hd (fun η ↦ (rightTheta0Deriv_pos hκ₀ η).ne')).mul
              ((hsin.mul (continuous_fst.comp (continuous_rightPerronPQ hν g.2.1 g.2.2))).add
                (continuous_rightExt g.1))
          simp_rw [rightPerronTheta_apply, hadd]
          exact intervalIntegral.integral_add
            (hcf.intervalIntegrable 0 τ) (hcg.intervalIntegrable 0 τ)
        refine Prod.ext (BoundedContinuousFunction.ext fun τ ↦ hth τ.1)
          (Prod.ext (BoundedContinuousFunction.ext fun τ ↦ congrArg Prod.fst (hpq τ.1))
            (BoundedContinuousFunction.ext fun τ ↦ congrArg Prod.snd (hpq τ.1)))
      map_smul' := fun c f ↦ by
        have hpq : ∀ τ : ℝ, rightPerronPQ α₀ s₀ κ₀ (c • f.2.1) (c • f.2.2) τ =
            c • rightPerronPQ α₀ s₀ κ₀ f.2.1 f.2.2 τ := fun τ ↦ by
          have hker : rightPQKernel α₀ s₀ κ₀ (c • f.2.1) (c • f.2.2) =
              fun η ↦ c • rightPQKernel α₀ s₀ κ₀ f.2.1 f.2.2 η := by
            funext η; ext <;> simp [rightPQKernel, rightExt, varRot_apply] <;> ring
          simp only [rightPerronPQ_apply]
          change -(varRadius α₀ s₀ κ₀ τ • varRot (-s₀ * τ)
              (∫ η in Set.Ici τ, rightPQKernel α₀ s₀ κ₀ (c • f.2.1) (c • f.2.2) η)) = _
          rw [hker, integral_smul]
          ext <;> simp [rightPQKernel, varRot_apply] <;> ring
        have hth : ∀ τ : ℝ, rightPerronTheta α₀ s₀ κ₀ (c • f.1) (c • f.2.1) (c • f.2.2) τ =
            c * rightPerronTheta α₀ s₀ κ₀ f.1 f.2.1 f.2.2 τ := fun τ ↦ by
          have hsm : ∀ η,
              (rightTheta0Deriv κ₀ τ / rightTheta0Deriv κ₀ η) *
                (Real.sin (rightTheta0 κ₀ η) *
                  (rightPerronPQ α₀ s₀ κ₀ (c • f.2.1) (c • f.2.2) η).1 +
                  rightExt (c • f.1) η) =
              c * ((rightTheta0Deriv κ₀ τ / rightTheta0Deriv κ₀ η) *
                (Real.sin (rightTheta0 κ₀ η) *
                  (rightPerronPQ α₀ s₀ κ₀ f.2.1 f.2.2 η).1 + rightExt f.1 η)) := fun η ↦ by
            rw [hpq η]; simp [rightExt]; ring
          simp_rw [rightPerronTheta_apply, hsm, intervalIntegral.integral_const_mul]
        refine Prod.ext (BoundedContinuousFunction.ext fun τ ↦ hth τ.1)
          (Prod.ext (BoundedContinuousFunction.ext fun τ ↦ congrArg Prod.fst (hpq τ.1))
            (BoundedContinuousFunction.ext fun τ ↦ congrArg Prod.snd (hpq τ.1))) }
  op.mkContinuous (max C₁ C₂₃) fun g ↦ by
    have hC23 : 0 ≤ C₂₃ := div_nonneg (by norm_num) hν.le
    have hC1 : 0 ≤ C₁ := mul_nonneg (by positivity) (by linarith)
    rw [Prod.norm_def, max_le_iff]
    refine ⟨?_, ?_⟩
    · refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun η ↦ ?_
      simp only [op, LinearMap.coe_mk, AddHom.coe_mk,
        BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      rw [Real.norm_eq_abs]
      refine (norm_rightPerronTheta_le hκ₀ hν g.1 g.2.1 g.2.2 η.2).trans ?_
      have h1 : ‖g.1‖ ≤ ‖g‖ := norm_fst_le g
      have h2 : ‖g.2.1‖ ≤ ‖g‖ := (norm_fst_le g.2).trans (norm_snd_le g)
      have h3 : ‖g.2.2‖ ≤ ‖g‖ := (norm_snd_le g.2).trans (norm_snd_le g)
      have hmax : max ‖g.2.1‖ ‖g.2.2‖ ≤ ‖g‖ := max_le h2 h3
      calc 2 / κ₀ * (C₂₃ * max ‖g.2.1‖ ‖g.2.2‖ + ‖g.1‖)
          ≤ 2 / κ₀ * (C₂₃ * ‖g‖ + ‖g‖) := by gcongr
        _ = C₁ * ‖g‖ := by dsimp [C₁]; ring
        _ ≤ max C₁ C₂₃ * ‖g‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg g)
    · rw [Prod.norm_def, max_le_iff]
      constructor
      · refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun τ ↦ ?_
        simp only [op, LinearMap.coe_mk, AddHom.coe_mk,
          BoundedContinuousFunction.coe_ofNormedAddCommGroup]
        rw [Real.norm_eq_abs]
        refine ((norm_fst_le _).trans (norm_rightPerronPQ_le hκ₀ hν g.2.1 g.2.2 τ.2)).trans ?_
        have h2 : ‖g.2.1‖ ≤ ‖g‖ := (norm_fst_le g.2).trans (norm_snd_le g)
        have h3 : ‖g.2.2‖ ≤ ‖g‖ := (norm_snd_le g.2).trans (norm_snd_le g)
        calc C₂₃ * max ‖g.2.1‖ ‖g.2.2‖ ≤ C₂₃ * ‖g‖ :=
              mul_le_mul_of_nonneg_left (max_le h2 h3) hC23
          _ ≤ max C₁ C₂₃ * ‖g‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg g)
      · refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun τ ↦ ?_
        simp only [op, LinearMap.coe_mk, AddHom.coe_mk,
          BoundedContinuousFunction.coe_ofNormedAddCommGroup]
        rw [Real.norm_eq_abs]
        refine ((norm_snd_le _).trans (norm_rightPerronPQ_le hκ₀ hν g.2.1 g.2.2 τ.2)).trans ?_
        have h2 : ‖g.2.1‖ ≤ ‖g‖ := (norm_fst_le g.2).trans (norm_snd_le g)
        have h3 : ‖g.2.2‖ ≤ ‖g‖ := (norm_snd_le g.2).trans (norm_snd_le g)
        calc C₂₃ * max ‖g.2.1‖ ‖g.2.2‖ ≤ C₂₃ * ‖g‖ :=
              mul_le_mul_of_nonneg_left (max_le h2 h3) hC23
          _ ≤ max C₁ C₂₃ * ‖g‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg g)

/-- Pointwise evaluation of `rightPerronOp` on `[0, ∞)`. -/
@[simp] theorem rightPerronOp_apply (α₀ s₀ κ₀ : ℝ) (hκ₀ : 0 < κ₀)
    (hν : 0 < 2 * κ₀ - α₀ * s₀) (g : RightBCF3) (τ : Set.Ici (0 : ℝ)) :
    ((rightPerronOp α₀ s₀ κ₀ hκ₀ hν g).1 τ,
     (rightPerronOp α₀ s₀ κ₀ hκ₀ hν g).2.1 τ,
     (rightPerronOp α₀ s₀ κ₀ hκ₀ hν g).2.2 τ) =
      (rightPerronTheta α₀ s₀ κ₀ g.1 g.2.1 g.2.2 τ.1,
       (rightPerronPQ α₀ s₀ κ₀ g.2.1 g.2.2 τ.1).1,
       (rightPerronPQ α₀ s₀ κ₀ g.2.1 g.2.2 τ.1).2) := by
  simp [rightPerronOp]

/-- At `ξ = 0`, the `θ`-component of `rightPerronOp` vanishes. -/
theorem rightPerronOp_zero_theta (α₀ s₀ κ₀ : ℝ) (hκ₀ : 0 < κ₀)
    (hν : 0 < 2 * κ₀ - α₀ * s₀) (g : RightBCF3) :
    (rightPerronOp α₀ s₀ κ₀ hκ₀ hν g).1 ⟨0, le_rfl⟩ = 0 := by
  have h := congrArg Prod.fst (rightPerronOp_apply α₀ s₀ κ₀ hκ₀ hν g ⟨0, le_rfl⟩)
  simpa only [rightPerronTheta_zero] using h

/-- Right-inverse ODE identity for `rightPerronOp` on `Set.Ici 0`. -/
theorem rightPerronOp_hasDerivWithinAt (α₀ s₀ κ₀ : ℝ) (hκ₀ : 0 < κ₀)
    (hν : 0 < 2 * κ₀ - α₀ * s₀) (g : RightBCF3) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    let w := rightPerronOp α₀ s₀ κ₀ hκ₀ hν g
    let wFn : ℝ → ℝ × ℝ × ℝ := fun t ↦
      (rightExt w.1 t, rightExt w.2.1 t, rightExt w.2.2 t)
    HasDerivWithinAt wFn
      (κ₀ * Real.cos (rightTheta0 κ₀ ξ) * (wFn ξ).1 +
          Real.sin (rightTheta0 κ₀ ξ) * (wFn ξ).2.1 + rightExt g.1 ξ,
       -(α₀ * s₀ + 2 * κ₀ * Real.cos (rightTheta0 κ₀ ξ)) * (wFn ξ).2.1 +
          s₀ * (wFn ξ).2.2 + rightExt g.2.1 ξ,
       -s₀ * (wFn ξ).2.1 -
          (α₀ * s₀ + 2 * κ₀ * Real.cos (rightTheta0 κ₀ ξ)) * (wFn ξ).2.2 + rightExt g.2.2 ξ)
      (Set.Ici 0) ξ := by
  intro w wFn
  let ref : ℝ → ℝ × ℝ × ℝ := fun t ↦
    (rightPerronTheta α₀ s₀ κ₀ g.1 g.2.1 g.2.2 t,
     (rightPerronPQ α₀ s₀ κ₀ g.2.1 g.2.2 t).1,
     (rightPerronPQ α₀ s₀ κ₀ g.2.1 g.2.2 t).2)
  have href_d : HasDerivAt ref
      (κ₀ * Real.cos (rightTheta0 κ₀ ξ) * (ref ξ).1 +
          Real.sin (rightTheta0 κ₀ ξ) * (ref ξ).2.1 + rightExt g.1 ξ,
       -(α₀ * s₀ + 2 * κ₀ * Real.cos (rightTheta0 κ₀ ξ)) * (ref ξ).2.1 +
          s₀ * (ref ξ).2.2 + rightExt g.2.1 ξ,
       -s₀ * (ref ξ).2.1 -
          (α₀ * s₀ + 2 * κ₀ * Real.cos (rightTheta0 κ₀ ξ)) * (ref ξ).2.2 + rightExt g.2.2 ξ) ξ :=
    (hasDerivAt_rightPerronTheta hκ₀ hν g.1 g.2.1 g.2.2 ξ).prodMk
      (hasDerivAt_rightPerronPQ hν g.2.1 g.2.2 ξ)
  have heq : Set.EqOn wFn ref (Set.Ici 0) := fun t ht ↦ by
    dsimp [wFn, ref]
    rw [rightExt_of_nonneg _ ht, rightExt_of_nonneg _ ht, rightExt_of_nonneg _ ht]
    exact rightPerronOp_apply α₀ s₀ κ₀ hκ₀ hν g ⟨t, ht⟩
  simpa only [heq hξ] using href_d.hasDerivWithinAt.congr heq (heq hξ)

/-- Left-inverse uniqueness of `rightPerronOp` for bounded solutions on `[0, ∞)` with
`w.1 ⟨0, le_rfl⟩ = 0`. -/
theorem rightPerronOp_left_inverse (α₀ s₀ κ₀ : ℝ) (hκ₀ : 0 < κ₀)
    (hν : 0 < 2 * κ₀ - α₀ * s₀) {w g : RightBCF3}
    (hw0 : w.1 ⟨0, le_rfl⟩ = 0)
    (hw_d : ∀ ξ ≥ 0,
      let wFn : ℝ → ℝ × ℝ × ℝ := fun t ↦
        (rightExt w.1 t, rightExt w.2.1 t, rightExt w.2.2 t)
      HasDerivWithinAt wFn
        (κ₀ * Real.cos (rightTheta0 κ₀ ξ) * (wFn ξ).1 +
            Real.sin (rightTheta0 κ₀ ξ) * (wFn ξ).2.1 + rightExt g.1 ξ,
         -(α₀ * s₀ + 2 * κ₀ * Real.cos (rightTheta0 κ₀ ξ)) * (wFn ξ).2.1 +
            s₀ * (wFn ξ).2.2 + rightExt g.2.1 ξ,
         -s₀ * (wFn ξ).2.1 -
            (α₀ * s₀ + 2 * κ₀ * Real.cos (rightTheta0 κ₀ ξ)) * (wFn ξ).2.2 + rightExt g.2.2 ξ)
        (Set.Ici 0) ξ) :
    w = rightPerronOp α₀ s₀ κ₀ hκ₀ hν g := by
  let wFn : ℝ → ℝ × ℝ × ℝ := fun t ↦ (rightExt w.1 t, rightExt w.2.1 t, rightExt w.2.2 t)
  have hpq : ∀ ξ ≥ 0, (wFn ξ).2 = rightPerronPQ α₀ s₀ κ₀ g.2.1 g.2.2 ξ := fun ξ hξ ↦
    rightPerronPQ_left_inverse hν
      ⟨max ‖w.2.1‖ ‖w.2.2‖, fun τ _ ↦ by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        exact max_le_max (norm_rightExt_le w.2.1 τ) (norm_rightExt_le w.2.2 τ)⟩
      (fun τ hτ ↦ (hw_d τ hτ).snd) hξ
  have hth : ∀ ξ ≥ 0, (wFn ξ).1 = rightPerronTheta α₀ s₀ κ₀ g.1 g.2.1 g.2.2 ξ := fun ξ hξ ↦
    rightPerronTheta_left_inverse hκ₀ hν hpq
      (by simp [hw0]) (fun τ hτ ↦ (hw_d τ hτ).fst) hξ
  refine Prod.ext (BoundedContinuousFunction.ext fun τ ↦ ?_)
    (Prod.ext (BoundedContinuousFunction.ext fun τ ↦ ?_)
      (BoundedContinuousFunction.ext fun τ ↦ ?_))
  · have h1 := hth τ.1 τ.2
    rw [show (wFn τ.1).1 = w.1 τ from rightExt_of_nonneg w.1 τ.2] at h1
    exact h1.trans (congrArg Prod.fst (rightPerronOp_apply α₀ s₀ κ₀ hκ₀ hν g τ)).symm
  · have h2 := congrArg Prod.fst (hpq τ.1 τ.2)
    rw [show (wFn τ.1).2.1 = w.2.1 τ from rightExt_of_nonneg w.2.1 τ.2] at h2
    exact h2.trans (congrArg (fun x ↦ x.2.1) (rightPerronOp_apply α₀ s₀ κ₀ hκ₀ hν g τ)).symm
  · have h3 := congrArg Prod.snd (hpq τ.1 τ.2)
    rw [show (wFn τ.1).2.2 = w.2.2 τ from rightExt_of_nonneg w.2.2 τ.2] at h3
    exact h3.trans (congrArg (fun x ↦ x.2.2) (rightPerronOp_apply α₀ s₀ κ₀ hκ₀ hν g τ)).symm

/-- FTC cancellation identity: the negated right-Perron `(p, q)` integral maps the
constant-shift forcing `A₂₃(τ) c` to `-c`. -/
theorem rightPerronPQ_A23_const {α₀ s₀ κ₀ : ℝ} (hν : 0 < 2 * κ₀ - α₀ * s₀)
    (c : ℝ × ℝ) {ξ : ℝ} :
    -(∫ τ in Set.Ici ξ, (varRadius α₀ s₀ κ₀ ξ / varRadius α₀ s₀ κ₀ τ) •
      varRot (-s₀ * (ξ - τ))
        (-(α₀ * s₀ + 2 * κ₀ * Real.cos (rightTheta0 κ₀ τ)) • c +
          (s₀ * c.2, -s₀ * c.1))) = -c := by
  let ν := 2 * κ₀ - α₀ * s₀
  let F : ℝ → ℝ × ℝ := fun τ ↦ (varRadius α₀ s₀ κ₀ τ)⁻¹ • varRot (s₀ * τ) c
  let G : ℝ → ℝ × ℝ := fun τ ↦ (varRadius α₀ s₀ κ₀ τ)⁻¹ • varRot (s₀ * τ)
    ((α₀ * s₀ + 2 * κ₀ * Real.cos (rightTheta0 κ₀ τ)) • c + (-s₀ * c.2, s₀ * c.1))
  have hF_d : ∀ τ, HasDerivAt F (G τ) τ := fun τ ↦ by
    have hrad : HasDerivAt (fun t ↦ (varRadius α₀ s₀ κ₀ t)⁻¹)
        ((α₀ * s₀ + 2 * κ₀ * Real.cos (rightTheta0 κ₀ τ)) *
          (varRadius α₀ s₀ κ₀ τ)⁻¹) τ := by
      refine ((hasDerivAt_varRadius α₀ s₀ κ₀ τ).inv
        (varRadius_pos _ _ _ _).ne').congr_deriv ?_
      have hr : varRadius α₀ s₀ κ₀ τ ≠ 0 := (varRadius_pos _ _ _ _).ne'
      field_simp [hr]
    have hrot := hasDerivAt_varRot_pos_mul (s := s₀) (hasDerivAt_const τ c)
    refine (hrad.smul hrot).congr_deriv ?_
    ext <;> simp only [G, varRot_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero] <;> ring
  have hG_cont : Continuous G := by
    have hrad : Continuous (fun τ ↦ (varRadius α₀ s₀ κ₀ τ)⁻¹) :=
      (by simp_rw [varRadius_def]; fun_prop : Continuous (varRadius α₀ s₀ κ₀)).inv₀
        fun τ ↦ (varRadius_pos _ _ _ _).ne'
    have hcos : Continuous (fun τ ↦ Real.cos (rightTheta0 κ₀ τ)) :=
      Real.continuous_cos.comp (by simp_rw [rightTheta0_def]; fun_prop)
    have hw : Continuous (fun τ ↦
        (α₀ * s₀ + 2 * κ₀ * Real.cos (rightTheta0 κ₀ τ)) • c + (-s₀ * c.2, s₀ * c.1)) :=
      ((continuous_const.add (continuous_const.mul hcos)).smul continuous_const).add
        continuous_const
    simp_rw [G, varRot_def]
    exact hrad.smul
      ((((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hw.fst).sub
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul hw.snd)).prodMk
        (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul hw.fst).add
          ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hw.snd)))
  let M : ℝ := 2 * ((|α₀ * s₀| + 2 * |κ₀| + |s₀|) * ‖c‖)
  have hG_int_ioi : IntegrableOn G (Set.Ioi ξ) := by
    have hexp : IntegrableOn (fun τ : ℝ ↦ M * Real.exp (-ν * τ)) (Set.Ioi ξ) :=
      (integrableOn_exp_mul_Ioi (a := -ν) (by linarith) ξ).const_mul M
    refine hexp.mono' hG_cont.aestronglyMeasurable.restrict ?_
    filter_upwards with τ
    have hcos : |α₀ * s₀ + 2 * κ₀ * Real.cos (rightTheta0 κ₀ τ)| ≤ |α₀ * s₀| + 2 * |κ₀| := by
      refine (abs_add_le _ _).trans ?_
      rw [mul_assoc (2 : ℝ) κ₀, abs_mul (2 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul κ₀]
      nlinarith [Real.abs_cos_le_one (rightTheta0 κ₀ τ), abs_nonneg κ₀]
    have h1 : ‖(α₀ * s₀ + 2 * κ₀ * Real.cos (rightTheta0 κ₀ τ)) • c‖ ≤
        (|α₀ * s₀| + 2 * |κ₀|) * ‖c‖ := by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hcos (norm_nonneg c)
    have h2 : ‖(-s₀ * c.2, s₀ * c.1)‖ ≤ |s₀| * ‖c‖ := by
      rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_neg, abs_mul]
      exact ⟨mul_le_mul_of_nonneg_left (norm_snd_le c) (abs_nonneg _),
        mul_le_mul_of_nonneg_left (norm_fst_le c) (abs_nonneg _)⟩
    have hw_norm : ‖varRot (s₀ * τ)
        ((α₀ * s₀ + 2 * κ₀ * Real.cos (rightTheta0 κ₀ τ)) • c + (-s₀ * c.2, s₀ * c.1))‖ ≤ M := by
      refine (norm_varRot_le _ _).trans ?_
      calc 2 * ‖(α₀ * s₀ + 2 * κ₀ * Real.cos (rightTheta0 κ₀ τ)) • c + (-s₀ * c.2, s₀ * c.1)‖
          ≤ 2 * ((|α₀ * s₀| + 2 * |κ₀|) * ‖c‖ + |s₀| * ‖c‖) := by
            gcongr; exact (norm_add_le _ _).trans (add_le_add h1 h2)
        _ = M := by dsimp [M]; ring
    rw [show ‖G τ‖ = (varRadius α₀ s₀ κ₀ τ)⁻¹ * ‖varRot (s₀ * τ)
        ((α₀ * s₀ + 2 * κ₀ * Real.cos (rightTheta0 κ₀ τ)) • c + (-s₀ * c.2, s₀ * c.1))‖ by
      dsimp [G]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (varRadius_pos _ _ _ _).le)]]
    exact (mul_le_mul (varRadius_inv_le α₀ s₀ κ₀ τ) hw_norm (norm_nonneg _)
      (Real.exp_pos _).le).trans_eq (mul_comm _ _)
  have hG_int_ici : IntegrableOn G (Set.Ici ξ) := by
    rwa [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  have hF_tendsto : Tendsto F atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (g := fun τ ↦ 2 * ‖c‖ * Real.exp (-ν * τ))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun τ ↦ ?_) ?_
    · rw [show ‖F τ‖ = (varRadius α₀ s₀ κ₀ τ)⁻¹ * ‖varRot (s₀ * τ) c‖ by
        dsimp [F]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (varRadius_pos _ _ _ _).le)]]
      exact (mul_le_mul (varRadius_inv_le α₀ s₀ κ₀ τ) (norm_varRot_le _ _) (norm_nonneg _)
        (Real.exp_pos _).le).trans_eq (mul_comm _ _)
    · have hexp : Tendsto (fun τ : ℝ ↦ Real.exp (-ν * τ)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
      simpa using (tendsto_const_nhds (x := 2 * ‖c‖)).mul hexp
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto' (fun τ _ ↦ hF_d τ) hG_int_ioi hF_tendsto
  rw [zero_sub, ← integral_Ici_eq_integral_Ioi] at hFTC
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    varRadius α₀ s₀ κ₀ ξ •
      (LinearMap.toContinuousLinearMap
        { toFun := varRot (-s₀ * ξ)
          map_add' := fun u v ↦ by ext <;> simp [varRot_apply] <;> ring
          map_smul' := fun r u ↦ by ext <;> simp [varRot_apply] <;> ring })
  have hM := congrArg L hFTC
  rw [← L.integral_comp_comm hG_int_ici] at hM
  have hRHS : L (-F ξ) = -c := by
    rw [map_neg]; congr 1
    change varRadius α₀ s₀ κ₀ ξ • varRot (-s₀ * ξ)
      ((varRadius α₀ s₀ κ₀ ξ)⁻¹ • varRot (s₀ * ξ) c) = c
    rw [varRot_smul, smul_smul, mul_inv_cancel₀ (varRadius_pos _ _ _ _).ne', one_smul,
      varRot_add, show -s₀ * ξ + s₀ * ξ = 0 by ring, varRot_zero]
  rw [hRHS] at hM
  refine Eq.trans ?_ hM
  rw [← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ici fun τ _ ↦ ?_
  change -((varRadius α₀ s₀ κ₀ ξ / varRadius α₀ s₀ κ₀ τ) • varRot (-s₀ * (ξ - τ))
      (-(α₀ * s₀ + 2 * κ₀ * Real.cos (rightTheta0 κ₀ τ)) • c + (s₀ * c.2, -s₀ * c.1))) =
    varRadius α₀ s₀ κ₀ ξ • varRot (-s₀ * ξ) (G τ)
  dsimp only [G]
  rw [varRot_smul, smul_smul, varRot_add, ← div_eq_mul_inv,
    show -s₀ * ξ + s₀ * τ = -s₀ * (ξ - τ) by ring]
  ext <;> simp [varRot_apply] <;> ring

end Papers.arxiv_1907_07470

end
