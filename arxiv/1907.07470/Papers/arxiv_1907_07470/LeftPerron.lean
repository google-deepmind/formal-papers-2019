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
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Papers.arxiv_1907_07470.HalfLineManifold
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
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
# Left Half-Line Perron Linear Operator (`arXiv:1907.07470`)

This module constructs the Banach spaces `LeftBCF` and `LeftBCF3` on $(-\infty, 0]$ together with
the bounded linear Perron integral operator `leftPerronOp` inverting the linearized ODE along
the explicit homogeneous domain wall `homDWProfile μ₀ 1`, proves its tail-decay estimates,
differentiation formulas, left-inverse uniqueness, and constant-shift FTC identity, all under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_1907_07470.LeftBCF`, `LeftBCF3`, `leftExt`: bounded continuous function space
  on $(-\infty, 0]$ and continuous clamping extension to $\mathbb{R}$.
* `Papers.arxiv_1907_07470.leftPerron23`, `leftPerron1`, `leftPerronOp`: $(p, q)$-block,
  $\theta$-component, and full bounded linear left Perron operator.
* `Papers.arxiv_1907_07470.norm_leftPerron23_tail_le`, `norm_leftPerron1_tail_le`,
  `leftPerronOp_hasDerivWithinAt`, `leftPerronOp_left_inverse`, `leftPerron23_A23_const`:
  tail bounds, ODE right-inverse property, uniqueness, and constant-shift identity.
-/

public section

namespace Papers.arxiv_1907_07470

open Filter Topology MeasureTheory Set
open scoped ContDiff BoundedContinuousFunction

/-- Space of bounded continuous real-valued functions on $(-\infty, 0]$. -/
abbrev LeftBCF : Type := (Set.Iic (0 : ℝ)) →ᵇ ℝ

/-- Three-component Banach product space for perturbations $(\delta\theta, \delta p, \delta q)$ on
$(-\infty, 0]$. -/
abbrev LeftBCF3 : Type := LeftBCF × LeftBCF × LeftBCF

/-- Clamping projection $\tau \mapsto \min(\tau, 0)$ into `Set.Iic 0`. -/
noncomputable def clampIic (τ : ℝ) : Set.Iic (0 : ℝ) := ⟨min τ 0, min_le_right τ 0⟩

theorem clampIic_def :
    clampIic = fun τ : ℝ ↦ (⟨min τ 0, min_le_right τ 0⟩ : Set.Iic (0 : ℝ)) := by rfl

@[simp] theorem clampIic_apply (τ : ℝ) :
    clampIic τ = (⟨min τ 0, min_le_right τ 0⟩ : Set.Iic (0 : ℝ)) := by rfl

/-- Canonical continuous extension of `g : LeftBCF` to `ℝ` via `τ ↦ g (clampIic τ)`. -/
noncomputable def leftExt (g : LeftBCF) (τ : ℝ) : ℝ := g (clampIic τ)

theorem leftExt_def : leftExt = fun (g : LeftBCF) (τ : ℝ) ↦ g (clampIic τ) := by rfl

@[simp] theorem leftExt_apply (g : LeftBCF) (τ : ℝ) : leftExt g τ = g (clampIic τ) := by rfl

/-- Pointwise evaluation of a `LeftBCF3` tuple on `ℝ` via `clampIic`. -/
noncomputable def evalLeft3 (w : LeftBCF3) (ξ : ℝ) : ℝ × ℝ × ℝ :=
  (w.1 (clampIic ξ), w.2.1 (clampIic ξ), w.2.2 (clampIic ξ))

theorem evalLeft3_def :
    evalLeft3 = fun (w : LeftBCF3) (ξ : ℝ) ↦
      (w.1 (clampIic ξ), w.2.1 (clampIic ξ), w.2.2 (clampIic ξ)) := by rfl

@[simp] theorem evalLeft3_apply (w : LeftBCF3) (ξ : ℝ) :
    evalLeft3 w ξ = (w.1 (clampIic ξ), w.2.1 (clampIic ξ), w.2.2 (clampIic ξ)) := by rfl

/-- Linearized ODE coefficient matrix $A_L(\xi) v$ along `homDWProfile μ₀ 1`. -/
noncomputable def leftLinMat (α₀ s₀ κ₀ ξ : ℝ) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let θ := 2 * Real.arctan (Real.exp (κ₀ * ξ))
  (κ₀ * Real.cos θ * v.1 + Real.sin θ * v.2.1,
   -(α₀ * s₀ + 2 * κ₀ * Real.cos θ) * v.2.1 + s₀ * v.2.2,
   -s₀ * v.2.1 - (α₀ * s₀ + 2 * κ₀ * Real.cos θ) * v.2.2)

theorem leftLinMat_def :
    leftLinMat = fun (α₀ s₀ κ₀ ξ : ℝ) (v : ℝ × ℝ × ℝ) ↦
      let θ := 2 * Real.arctan (Real.exp (κ₀ * ξ))
      (κ₀ * Real.cos θ * v.1 + Real.sin θ * v.2.1,
       -(α₀ * s₀ + 2 * κ₀ * Real.cos θ) * v.2.1 + s₀ * v.2.2,
       -s₀ * v.2.1 - (α₀ * s₀ + 2 * κ₀ * Real.cos θ) * v.2.2) := by rfl

@[simp] theorem leftLinMat_apply (α₀ s₀ κ₀ ξ : ℝ) (v : ℝ × ℝ × ℝ) :
    leftLinMat α₀ s₀ κ₀ ξ v =
      let θ := 2 * Real.arctan (Real.exp (κ₀ * ξ))
      (κ₀ * Real.cos θ * v.1 + Real.sin θ * v.2.1,
       -(α₀ * s₀ + 2 * κ₀ * Real.cos θ) * v.2.1 + s₀ * v.2.2,
       -s₀ * v.2.1 - (α₀ * s₀ + 2 * κ₀ * Real.cos θ) * v.2.2) := by rfl

private lemma continuous_clampIic : Continuous clampIic :=
  (continuous_id.min continuous_const).subtype_mk _
private lemma continuous_leftExt (g : LeftBCF) : Continuous (leftExt g) :=
  g.continuous.comp continuous_clampIic
private lemma abs_leftExt_le (g : LeftBCF) (τ : ℝ) : |leftExt g τ| ≤ ‖g‖ := by
  rw [leftExt]; simpa [Real.norm_eq_abs] using g.norm_coe_le_norm (clampIic τ)

/-- Exact exponential identity for $\sin(2 \arctan(e^x))$. -/
theorem sin_two_arctan_exp (x : ℝ) :
    Real.sin (2 * Real.arctan (Real.exp x)) = 2 * Real.exp x / (1 + Real.exp (2 * x)) := by
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hpos : 0 < 1 + Real.exp x ^ 2 := by positivity
  rw [show 2 * (Real.exp x / Real.sqrt (1 + Real.exp x ^ 2)) *
        (1 / Real.sqrt (1 + Real.exp x ^ 2)) =
      2 * Real.exp x / Real.sqrt (1 + Real.exp x ^ 2) ^ 2 by ring,
    Real.sq_sqrt hpos.le,
    show Real.exp (2 * x) = Real.exp x ^ 2 by rw [two_mul, Real.exp_add, sq]]

/-- Exact exponential identity for $\cos(2 \arctan(e^x))$. -/
theorem cos_two_arctan_exp (x : ℝ) :
    Real.cos (2 * Real.arctan (Real.exp x)) =
      (1 - Real.exp (2 * x)) / (1 + Real.exp (2 * x)) := by
  rw [Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow,
    Real.sq_sqrt (by positivity : 0 ≤ 1 + Real.exp x ^ 2),
    show Real.exp (2 * x) = Real.exp x ^ 2 by rw [two_mul, Real.exp_add, sq]]
  field_simp [show 1 + Real.exp x ^ 2 ≠ 0 by positivity]; ring

/-- Derivative of the unperturbed heteroclinic profile
$\tau \mapsto 2\arctan(\exp(\kappa_0\tau))$. -/
theorem hasDerivAt_homTheta (κ₀ ξ : ℝ) :
    HasDerivAt (fun τ ↦ 2 * Real.arctan (Real.exp (κ₀ * τ)))
      (κ₀ * Real.sin (2 * Real.arctan (Real.exp (κ₀ * ξ)))) ξ := by
  have h1 : HasDerivAt (fun τ ↦ κ₀ * τ) κ₀ ξ := by simpa using (hasDerivAt_id ξ).const_mul κ₀
  refine (h1.exp.arctan.const_mul 2).congr_deriv ?_
  rw [sin_two_arctan_exp, show 2 * (κ₀ * ξ) = κ₀ * ξ + κ₀ * ξ by ring, Real.exp_add, ← sq]; ring

private lemma hasDerivAt_homThetaDeriv (κ₀ ξ : ℝ) :
    HasDerivAt (fun τ ↦ κ₀ * Real.sin (2 * Real.arctan (Real.exp (κ₀ * τ))))
      (κ₀ * Real.cos (2 * Real.arctan (Real.exp (κ₀ * ξ))) *
        (κ₀ * Real.sin (2 * Real.arctan (Real.exp (κ₀ * ξ))))) ξ := by
  convert ((hasDerivAt_homTheta κ₀ ξ).sin).const_mul κ₀ using 1; ring

private lemma homThetaDeriv_pos {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (ξ : ℝ) :
    0 < κ₀ * Real.sin (2 * Real.arctan (Real.exp (κ₀ * ξ))) := by
  rw [sin_two_arctan_exp]; positivity

private lemma homThetaDeriv_ratio_le {κ₀ : ℝ} (hκ₀ : 0 < κ₀) {ξ τ : ℝ} (hτ0 : τ ≤ 0) :
    (κ₀ * Real.sin (2 * Real.arctan (Real.exp (κ₀ * ξ)))) /
      (κ₀ * Real.sin (2 * Real.arctan (Real.exp (κ₀ * τ)))) ≤ 2 * Real.exp (-κ₀ * (τ - ξ)) := by
  rw [sin_two_arctan_exp, sin_two_arctan_exp]
  have hexp_τ : Real.exp (2 * (κ₀ * τ)) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
  have h1 : (1 + Real.exp (2 * (κ₀ * τ))) / (1 + Real.exp (2 * (κ₀ * ξ))) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith [Real.exp_pos (2 * (κ₀ * ξ))]
  have hE : Real.exp (κ₀ * ξ) / Real.exp (κ₀ * τ) = Real.exp (-κ₀ * (τ - ξ)) := by
    rw [← Real.exp_sub]; congr 1; ring
  have hratio :
      (κ₀ * (2 * Real.exp (κ₀ * ξ) / (1 + Real.exp (2 * (κ₀ * ξ))))) /
        (κ₀ * (2 * Real.exp (κ₀ * τ) / (1 + Real.exp (2 * (κ₀ * τ))))) =
      Real.exp (-κ₀ * (τ - ξ)) *
        ((1 + Real.exp (2 * (κ₀ * τ))) / (1 + Real.exp (2 * (κ₀ * ξ)))) := by
    rw [← hE]; field_simp [hκ₀.ne', Real.exp_ne_zero,
      show 1 + Real.exp (2 * (κ₀ * ξ)) ≠ 0 by positivity,
      show 1 + Real.exp (2 * (κ₀ * τ)) ≠ 0 by positivity]
  rw [hratio]
  exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans_eq (mul_comm _ _)

private lemma varRadius_pos (α₀ s₀ κ₀ ξ : ℝ) : 0 < varRadius α₀ s₀ κ₀ ξ := by
  rw [varRadius_apply]; positivity

private lemma varRadius_inv_le (α₀ s₀ κ₀ τ : ℝ) :
    (varRadius α₀ s₀ κ₀ τ)⁻¹ ≤ Real.exp ((2 * κ₀ + α₀ * s₀) * τ) := by
  rw [varRadius_apply, mul_inv, ← Real.exp_neg,
    show -(-(2 * κ₀ + α₀ * s₀) * τ) = (2 * κ₀ + α₀ * s₀) * τ by ring]
  have hge : 1 ≤ (1 + Real.exp (2 * κ₀ * τ)) ^ 2 := by nlinarith [Real.exp_pos (2 * κ₀ * τ)]
  simpa using mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hge) (Real.exp_pos _).le

private lemma varRadius_ratio_le {α₀ s₀ κ₀ : ℝ} (hκ₀ : 0 < κ₀) {ξ τ : ℝ} (_hξ0 : ξ ≤ 0) :
    varRadius α₀ s₀ κ₀ ξ / varRadius α₀ s₀ κ₀ τ ≤
      4 * Real.exp (-(2 * κ₀ + α₀ * s₀) * (ξ - τ)) := by
  rw [varRadius_apply, varRadius_apply, mul_div_mul_comm]
  have hexp_ξ : Real.exp (2 * κ₀ * ξ) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
  have hden : 1 ≤ 1 + Real.exp (2 * κ₀ * τ) := by linarith [Real.exp_pos (2 * κ₀ * τ)]
  have hq : (1 + Real.exp (2 * κ₀ * ξ)) / (1 + Real.exp (2 * κ₀ * τ)) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hq2 : (1 + Real.exp (2 * κ₀ * ξ)) ^ 2 / (1 + Real.exp (2 * κ₀ * τ)) ^ 2 ≤ 4 := by
    rw [← div_pow]; have : 0 ≤ (1 + Real.exp (2 * κ₀ * ξ)) / (1 + Real.exp (2 * κ₀ * τ)) := by
      positivity
    nlinarith
  rw [show Real.exp (-(2 * κ₀ + α₀ * s₀) * ξ) / Real.exp (-(2 * κ₀ + α₀ * s₀) * τ) =
    Real.exp (-(2 * κ₀ + α₀ * s₀) * (ξ - τ)) by rw [← Real.exp_sub]; congr 1; ring]
  exact mul_le_mul_of_nonneg_right hq2 (Real.exp_pos _).le

private lemma hasDerivAt_varRadius (α₀ s₀ κ₀ ξ : ℝ) :
    HasDerivAt (varRadius α₀ s₀ κ₀)
      (-(α₀ * s₀ + 2 * κ₀ * Real.cos (2 * Real.arctan (Real.exp (κ₀ * ξ)))) *
        varRadius α₀ s₀ κ₀ ξ) ξ := by
  simp_rw [varRadius_def]
  have h1 : HasDerivAt (fun τ ↦ (1 + Real.exp (2 * κ₀ * τ)) ^ 2)
      (2 * (1 + Real.exp (2 * κ₀ * ξ)) * (Real.exp (2 * κ₀ * ξ) * (2 * κ₀))) ξ := by
    convert (((by simpa using (hasDerivAt_id ξ).const_mul (2 * κ₀) :
      HasDerivAt (fun τ ↦ 2 * κ₀ * τ) (2 * κ₀) ξ).exp).const_add 1).pow 2 using 1; simp
  have h2 : HasDerivAt (fun τ ↦ Real.exp (-(2 * κ₀ + α₀ * s₀) * τ))
      (Real.exp (-(2 * κ₀ + α₀ * s₀) * ξ) * (-(2 * κ₀ + α₀ * s₀))) ξ :=
    (by simpa using (hasDerivAt_id ξ).const_mul (-(2 * κ₀ + α₀ * s₀)) :
      HasDerivAt (fun τ ↦ -(2 * κ₀ + α₀ * s₀) * τ) (-(2 * κ₀ + α₀ * s₀)) ξ).exp
  refine (h1.mul h2).congr_deriv ?_
  rw [cos_two_arctan_exp, show 2 * (κ₀ * ξ) = 2 * κ₀ * ξ by ring]
  field_simp [show 1 + Real.exp (2 * κ₀ * ξ) ≠ 0 by positivity]; ring

private lemma hasDerivAt_varRadius_inv (α₀ s₀ κ₀ ξ : ℝ) :
    HasDerivAt (fun τ ↦ (varRadius α₀ s₀ κ₀ τ)⁻¹)
      ((α₀ * s₀ + 2 * κ₀ * Real.cos (2 * Real.arctan (Real.exp (κ₀ * ξ)))) *
        (varRadius α₀ s₀ κ₀ ξ)⁻¹) ξ := by
  refine ((hasDerivAt_varRadius α₀ s₀ κ₀ ξ).inv (varRadius_pos α₀ s₀ κ₀ ξ).ne').congr_deriv ?_
  field_simp [(varRadius_pos α₀ s₀ κ₀ ξ).ne']

private lemma varRot_add (a b : ℝ) (v : ℝ × ℝ) : varRot (a + b) v = varRot a (varRot b v) := by
  ext <;> simp [varRot_apply, Real.cos_add, Real.sin_add] <;> ring
private lemma varRot_smul (φ c : ℝ) (v : ℝ × ℝ) : varRot φ (c • v) = c • varRot φ v := by
  ext <;> simp [varRot_apply] <;> ring
private lemma varRot_zero (v : ℝ × ℝ) : varRot 0 v = v := by ext <;> simp [varRot_apply]

private lemma norm_varRot_le (φ : ℝ) (v : ℝ × ℝ) : ‖varRot φ v‖ ≤ 2 * ‖v‖ := by
  have hv1 := (Real.norm_eq_abs v.1) ▸ norm_fst_le v
  have hv2 := (Real.norm_eq_abs v.2) ▸ norm_snd_le v
  have hc := Real.abs_cos_le_one φ; have hs := Real.abs_sin_le_one φ
  rw [Prod.norm_def, max_le_iff]; simp only [varRot_apply, Real.norm_eq_abs]
  exact ⟨(abs_sub _ _).trans (by
      rw [abs_mul, abs_mul]; nlinarith [abs_nonneg v.1, abs_nonneg v.2]),
    (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul]; nlinarith [abs_nonneg v.1, abs_nonneg v.2])⟩

private noncomputable def varRotCLM (φ : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  LinearMap.mkContinuous
    { toFun := varRot φ
      map_add' := fun u v ↦ by ext <;> simp [varRot_apply] <;> ring
      map_smul' := fun c v ↦ by ext <;> simp [varRot_apply] <;> ring } 2 (norm_varRot_le φ)

private lemma hasDerivWithinAt_varRot_mul (c : ℝ) (v : ℝ → ℝ × ℝ) (v' : ℝ × ℝ) (s : Set ℝ)
    (ξ : ℝ) (hv : HasDerivWithinAt v v' s ξ) :
    HasDerivWithinAt (fun τ ↦ varRot (c * τ) (v τ))
      ((-c * (varRot (c * ξ) (v ξ)).2, c * (varRot (c * ξ) (v ξ)).1) +
        varRot (c * ξ) v') s ξ := by
  have hlin : HasDerivAt (fun τ ↦ c * τ) c ξ := by simpa using (hasDerivAt_id ξ).const_mul c
  have hc := (by convert hlin.cos using 1; ring :
    HasDerivAt (fun τ ↦ Real.cos (c * τ)) (-c * Real.sin (c * ξ)) ξ).hasDerivWithinAt (s := s)
  have hs := (by convert hlin.sin using 1; ring :
    HasDerivAt (fun τ ↦ Real.sin (c * τ)) (c * Real.cos (c * ξ)) ξ).hasDerivWithinAt (s := s)
  have hv1 : HasDerivWithinAt (fun τ ↦ (v τ).1) v'.1 s ξ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt ξ hv
  have hv2 : HasDerivWithinAt (fun τ ↦ (v τ).2) v'.2 s ξ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt ξ hv
  have d1 : HasDerivWithinAt (fun τ ↦ Real.cos (c * τ) * (v τ).1 - Real.sin (c * τ) * (v τ).2)
      (-c * (varRot (c * ξ) (v ξ)).2 + (varRot (c * ξ) v').1) s ξ := by
    convert (hc.mul hv1).sub (hs.mul hv2) using 1; simp; ring
  have d2 : HasDerivWithinAt (fun τ ↦ Real.sin (c * τ) * (v τ).1 + Real.cos (c * τ) * (v τ).2)
      (c * (varRot (c * ξ) (v ξ)).1 + (varRot (c * ξ) v').2) s ξ := by
    convert (hs.mul hv1).add (hc.mul hv2) using 1; simp; ring
  simp_rw [varRot_def]
  exact (HasDerivWithinAt.prodMk d1 d2).congr_deriv
    (by ext <;> simp only [varRot_apply, Prod.fst_add, Prod.snd_add])

private lemma norm_inv_varRadius_rot_le (α₀ s₀ κ₀ τ : ℝ) (v : ℝ × ℝ) :
    ‖(varRadius α₀ s₀ κ₀ τ)⁻¹ • varRot (s₀ * τ) v‖ ≤
      2 * ‖v‖ * Real.exp ((2 * κ₀ + α₀ * s₀) * τ) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (varRadius_pos _ _ _ _))]
  exact (mul_le_mul (varRadius_inv_le α₀ s₀ κ₀ τ) (norm_varRot_le _ _)
    (norm_nonneg _) (Real.exp_pos _).le).trans_eq (mul_comm _ _)

private lemma tendsto_inv_varRadius_rot {α₀ s₀ κ₀ : ℝ} (hlam : 0 < 2 * κ₀ + α₀ * s₀)
    {v : ℝ → ℝ × ℝ} {M : ℝ} (hbdd : ∀ τ ≤ 0, ‖v τ‖ ≤ M) :
    Tendsto (fun τ ↦ (varRadius α₀ s₀ κ₀ τ)⁻¹ • varRot (s₀ * τ) (v τ)) atBot (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun τ ↦ 2 * max M 0 * Real.exp ((2 * κ₀ + α₀ * s₀) * τ)) atBot (𝓝 0) := by
    simpa [mul_zero] using
      (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot hlam tendsto_id)).const_mul _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ((eventually_le_atBot 0).mono fun τ hτ ↦ ?_)
  exact (norm_inv_varRadius_rot_le α₀ s₀ κ₀ τ (v τ)).trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((hbdd τ hτ).trans (le_max_left _ _)) (by norm_num))
    (Real.exp_pos _).le

/-- $(p, q)$-block Perron integral operator on `LeftBCF` over $(-\infty, \xi]$. -/
noncomputable def leftPerron23 (α₀ s₀ κ₀ : ℝ) (g₂ g₃ : LeftBCF) (ξ : ℝ) : ℝ × ℝ :=
  ∫ τ in Set.Iic ξ, (varRadius α₀ s₀ κ₀ ξ / varRadius α₀ s₀ κ₀ τ) •
    varRot (-s₀ * (ξ - τ)) (g₂ ⟨min τ 0, min_le_right τ 0⟩, g₃ ⟨min τ 0, min_le_right τ 0⟩)

/-- Unapplied equation lemma for `leftPerron23`. -/
theorem leftPerron23_def :
    leftPerron23 = fun α₀ s₀ κ₀ g₂ g₃ ξ ↦
      ∫ τ in Set.Iic ξ, (varRadius α₀ s₀ κ₀ ξ / varRadius α₀ s₀ κ₀ τ) •
        varRot (-s₀ * (ξ - τ))
          (g₂ ⟨min τ 0, min_le_right τ 0⟩, g₃ ⟨min τ 0, min_le_right τ 0⟩) := by rfl

/-- Pointwise evaluation of `leftPerron23`. -/
@[simp] theorem leftPerron23_apply (α₀ s₀ κ₀ : ℝ) (g₂ g₃ : LeftBCF) (ξ : ℝ) :
    leftPerron23 α₀ s₀ κ₀ g₂ g₃ ξ =
      ∫ τ in Set.Iic ξ, (varRadius α₀ s₀ κ₀ ξ / varRadius α₀ s₀ κ₀ τ) •
        varRot (-s₀ * (ξ - τ))
          (g₂ ⟨min τ 0, min_le_right τ 0⟩, g₃ ⟨min τ 0, min_le_right τ 0⟩) := by rfl

private noncomputable def perron23Kernel (α₀ s₀ κ₀ : ℝ) (g₂ g₃ : LeftBCF) (τ : ℝ) : ℝ × ℝ :=
  (varRadius α₀ s₀ κ₀ τ)⁻¹ • varRot (s₀ * τ) (leftExt g₂ τ, leftExt g₃ τ)

private lemma continuous_perron23Kernel (α₀ s₀ κ₀ : ℝ) (g₂ g₃ : LeftBCF) :
    Continuous (perron23Kernel α₀ s₀ κ₀ g₂ g₃) := by
  have hr : Continuous (fun τ ↦ (varRadius α₀ s₀ κ₀ τ)⁻¹) :=
    Continuous.inv₀ (by simp_rw [varRadius_def]; fun_prop) fun τ ↦ (varRadius_pos _ _ _ _).ne'
  have hg2 := continuous_leftExt g₂; have hg3 := continuous_leftExt g₃
  exact hr.smul (by simp_rw [varRot_def]; fun_prop)

private lemma integrableOn_perron23Kernel {α₀ s₀ κ₀ : ℝ} (hα₀ : 0 < α₀) (hs₀ : 0 ≤ s₀)
    (hκ₀ : 0 < κ₀) (g₂ g₃ : LeftBCF) (ξ : ℝ) :
    IntegrableOn (perron23Kernel α₀ s₀ κ₀ g₂ g₃) (Set.Iic ξ) := by
  have hlam : 0 < 2 * κ₀ + α₀ * s₀ := by positivity
  refine ((_root_.integrableOn_exp_mul_Iic hlam ξ).const_mul (2 * max ‖g₂‖ ‖g₃‖)).mono'
    (continuous_perron23Kernel α₀ s₀ κ₀ g₂ g₃).aestronglyMeasurable
    (Eventually.of_forall fun τ ↦ ?_)
  have hv : ‖(leftExt g₂ τ, leftExt g₃ τ)‖ ≤ max ‖g₂‖ ‖g₃‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le_max (abs_leftExt_le g₂ τ) (abs_leftExt_le g₃ τ)
  exact (norm_inv_varRadius_rot_le α₀ s₀ κ₀ τ _).trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hv (by norm_num)) (Real.exp_pos _).le

private lemma perron23_factor_eq (α₀ s₀ κ₀ : ℝ) (g₂ g₃ : LeftBCF) (ξ τ : ℝ) :
    (varRadius α₀ s₀ κ₀ ξ • varRotCLM (-s₀ * ξ)) (perron23Kernel α₀ s₀ κ₀ g₂ g₃ τ) =
      (varRadius α₀ s₀ κ₀ ξ / varRadius α₀ s₀ κ₀ τ) •
        varRot (-s₀ * (ξ - τ)) (leftExt g₂ τ, leftExt g₃ τ) := by
  simp only [smul_apply, varRotCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    perron23Kernel, varRot_smul, smul_smul, ← varRot_add, div_eq_mul_inv,
    show -s₀ * ξ + s₀ * τ = -s₀ * (ξ - τ) by ring]

private lemma integrableOn_leftPerron23_integrand {α₀ s₀ κ₀ : ℝ} (hα₀ : 0 < α₀)
    (hs₀ : 0 ≤ s₀) (hκ₀ : 0 < κ₀) (g₂ g₃ : LeftBCF) (ξ : ℝ) :
    IntegrableOn (fun τ ↦ (varRadius α₀ s₀ κ₀ ξ / varRadius α₀ s₀ κ₀ τ) •
      varRot (-s₀ * (ξ - τ)) (leftExt g₂ τ, leftExt g₃ τ)) (Set.Iic ξ) :=
  IntegrableOn.congr_fun ((varRadius α₀ s₀ κ₀ ξ • varRotCLM (-s₀ * ξ)).integrable_comp
    (integrableOn_perron23Kernel hα₀ hs₀ hκ₀ g₂ g₃ ξ))
    (fun τ _ ↦ perron23_factor_eq α₀ s₀ κ₀ g₂ g₃ ξ τ) measurableSet_Iic

/-- Tail sup-norm bound on `leftPerron23` over $(-\infty, T]$ for $T \le 0$. -/
theorem norm_leftPerron23_tail_le {α₀ s₀ κ₀ : ℝ} (hα₀ : 0 < α₀) (hs₀ : 0 ≤ s₀)
    (hκ₀ : 0 < κ₀) (g₂ g₃ : LeftBCF) {ξ T B : ℝ} (hξT : ξ ≤ T) (hT0 : T ≤ 0) (_hB : 0 ≤ B)
    (hg : ∀ τ ≤ T, max |leftExt g₂ τ| |leftExt g₃ τ| ≤ B) :
    ‖leftPerron23 α₀ s₀ κ₀ g₂ g₃ ξ‖ ≤ 8 / (2 * κ₀ + α₀ * s₀) * B := by
  set lam23 := 2 * κ₀ + α₀ * s₀; have hlam : 0 < lam23 := by positivity
  have hle : ∫ τ in Set.Iic ξ, ‖(varRadius α₀ s₀ κ₀ ξ / varRadius α₀ s₀ κ₀ τ) •
      varRot (-s₀ * (ξ - τ)) (leftExt g₂ τ, leftExt g₃ τ)‖ ≤
      ∫ τ in Set.Iic ξ, 8 * B * Real.exp (-lam23 * ξ) * Real.exp (lam23 * τ) := by
    refine setIntegral_mono_on (integrableOn_leftPerron23_integrand hα₀ hs₀ hκ₀ g₂ g₃ ξ).norm
      ((_root_.integrableOn_exp_mul_Iic hlam ξ).const_mul _) measurableSet_Iic fun τ hτ ↦ ?_
    have hv : ‖(leftExt g₂ τ, leftExt g₃ τ)‖ ≤ B := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact hg τ ((hτ : τ ≤ ξ).trans hξT)
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos (varRadius_pos _ _ _ _) (varRadius_pos _ _ _ _))]
    calc _ ≤ (4 * Real.exp (-lam23 * (ξ - τ))) * (2 * B) :=
          mul_le_mul (varRadius_ratio_le (α₀ := α₀) (s₀ := s₀) hκ₀ (hξT.trans hT0) (τ := τ))
            ((norm_varRot_le _ _).trans (mul_le_mul_of_nonneg_left hv (by norm_num)))
            (norm_nonneg _) (by positivity)
      _ = 8 * B * Real.exp (-lam23 * ξ) * Real.exp (lam23 * τ) := by
          rw [show Real.exp (-lam23 * (ξ - τ)) = Real.exp (-lam23 * ξ) * Real.exp (lam23 * τ) by
            rw [← Real.exp_add]; congr 1; ring]; ring
  calc ‖leftPerron23 α₀ s₀ κ₀ g₂ g₃ ξ‖
      ≤ _ := norm_integral_le_integral_norm _
    _ ≤ ∫ τ in Set.Iic ξ, 8 * B * Real.exp (-lam23 * ξ) * Real.exp (lam23 * τ) := hle
    _ = 8 / lam23 * B := by
        rw [integral_const_mul, _root_.integral_exp_mul_Iic hlam ξ, mul_div_assoc',
          mul_assoc (8 * B), ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
        ring

private lemma hasDerivAt_leftPerron23 {α₀ s₀ κ₀ : ℝ} (hα₀ : 0 < α₀) (hs₀ : 0 ≤ s₀)
    (hκ₀ : 0 < κ₀) (g₂ g₃ : LeftBCF) (ξ : ℝ) :
    HasDerivAt (leftPerron23 α₀ s₀ κ₀ g₂ g₃)
      (-(α₀ * s₀ + 2 * κ₀ * Real.cos (2 * Real.arctan (Real.exp (κ₀ * ξ)))) •
          leftPerron23 α₀ s₀ κ₀ g₂ g₃ ξ +
        (s₀ * (leftPerron23 α₀ s₀ κ₀ g₂ g₃ ξ).2, -s₀ * (leftPerron23 α₀ s₀ κ₀ g₂ g₃ ξ).1) +
        (leftExt g₂ ξ, leftExt g₃ ξ)) ξ := by
  set F := perron23Kernel α₀ s₀ κ₀ g₂ g₃; have hFc := continuous_perron23Kernel α₀ s₀ κ₀ g₂ g₃
  set Y : ℝ → ℝ × ℝ := fun x ↦ ∫ τ in Set.Iic x, F τ
  have hY_d : HasDerivAt Y (F ξ) ξ := by
    rw [show Y = fun x ↦ (∫ τ in Set.Iic (0 : ℝ), F τ) + ∫ τ in (0 : ℝ)..x, F τ from
      funext fun x ↦ sub_eq_iff_eq_add'.mp (intervalIntegral.integral_Iic_sub_Iic
        (integrableOn_perron23Kernel hα₀ hs₀ hκ₀ g₂ g₃ 0)
        (integrableOn_perron23Kernel hα₀ hs₀ hκ₀ g₂ g₃ x))]
    exact (intervalIntegral.integral_hasDerivAt_right (hFc.intervalIntegrable 0 ξ)
      (hFc.stronglyMeasurableAtFilter _ _) hFc.continuousAt).const_add _
  have hrot_d : HasDerivAt (fun x ↦ varRot (-s₀ * x) (Y x))
      ((s₀ * (varRot (-s₀ * ξ) (Y ξ)).2, -s₀ * (varRot (-s₀ * ξ) (Y ξ)).1) +
        varRot (-s₀ * ξ) (F ξ)) ξ := by
    simpa using (hasDerivWithinAt_varRot_mul (-s₀) Y (F ξ) univ ξ
      hY_d.hasDerivWithinAt).hasDerivAt Filter.univ_mem
  have hfn_eq : leftPerron23 α₀ s₀ κ₀ g₂ g₃ =
      fun x ↦ varRadius α₀ s₀ κ₀ x • varRot (-s₀ * x) (Y x) := funext fun x ↦ by
    rw [leftPerron23_apply]
    change ∫ τ in Set.Iic x, (varRadius α₀ s₀ κ₀ x / varRadius α₀ s₀ κ₀ τ) •
        varRot (-s₀ * (x - τ)) (leftExt g₂ τ, leftExt g₃ τ) =
      (varRadius α₀ s₀ κ₀ x • varRotCLM (-s₀ * x)) (Y x)
    rw [← (varRadius α₀ s₀ κ₀ x • varRotCLM (-s₀ * x)).integral_comp_comm
      (integrableOn_perron23Kernel hα₀ hs₀ hκ₀ g₂ g₃ x)]
    exact setIntegral_congr_fun measurableSet_Iic fun τ _ ↦
      (perron23_factor_eq α₀ s₀ κ₀ g₂ g₃ x τ).symm
  refine (((hasDerivAt_varRadius α₀ s₀ κ₀ ξ).smul hrot_d).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ congrFun hfn_eq x)).congr_deriv ?_
  have hF_eval : varRadius α₀ s₀ κ₀ ξ • varRot (-s₀ * ξ) (F ξ) =
      (leftExt g₂ ξ, leftExt g₃ ξ) := by
    simp only [F, perron23Kernel]; rw [varRot_smul, smul_smul,
      mul_inv_cancel₀ (varRadius_pos α₀ s₀ κ₀ ξ).ne', one_smul, ← varRot_add,
      show -s₀ * ξ + s₀ * ξ = 0 by ring, varRot_zero]
  have hl1 := congrArg Prod.fst (congrFun hfn_eq ξ).symm
  have hl2 := congrArg Prod.snd (congrFun hfn_eq ξ).symm
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hl1 hl2
  rw [smul_add, hF_eval]; ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  · linear_combination -(α₀ * s₀ + 2 * κ₀ * Real.cos (2 * Real.arctan (Real.exp (κ₀ * ξ)))) *
      hl1 + s₀ * hl2
  · linear_combination -(α₀ * s₀ + 2 * κ₀ * Real.cos (2 * Real.arctan (Real.exp (κ₀ * ξ)))) *
      hl2 - s₀ * hl1

/-- Additivity of `leftPerron23` in its forcing pair `(g₂, g₃)`. -/
theorem leftPerron23_add {α₀ s₀ κ₀ : ℝ} (hα₀ : 0 < α₀) (hs₀ : 0 ≤ s₀) (hκ₀ : 0 < κ₀)
    (g₂ g₂' g₃ g₃' : LeftBCF) (ξ : ℝ) :
    leftPerron23 α₀ s₀ κ₀ (g₂ + g₂') (g₃ + g₃') ξ =
      leftPerron23 α₀ s₀ κ₀ g₂ g₃ ξ + leftPerron23 α₀ s₀ κ₀ g₂' g₃' ξ := by
  simp only [leftPerron23_apply]
  change (∫ τ in Set.Iic ξ, (varRadius α₀ s₀ κ₀ ξ / varRadius α₀ s₀ κ₀ τ) •
      varRot (-s₀ * (ξ - τ)) (leftExt (g₂ + g₂') τ, leftExt (g₃ + g₃') τ)) =
    (∫ τ in Set.Iic ξ, (varRadius α₀ s₀ κ₀ ξ / varRadius α₀ s₀ κ₀ τ) •
      varRot (-s₀ * (ξ - τ)) (leftExt g₂ τ, leftExt g₃ τ)) +
    (∫ τ in Set.Iic ξ, (varRadius α₀ s₀ κ₀ ξ / varRadius α₀ s₀ κ₀ τ) •
      varRot (-s₀ * (ξ - τ)) (leftExt g₂' τ, leftExt g₃' τ))
  rw [← integral_add (integrableOn_leftPerron23_integrand hα₀ hs₀ hκ₀ g₂ g₃ ξ)
    (integrableOn_leftPerron23_integrand hα₀ hs₀ hκ₀ g₂' g₃' ξ)]
  refine setIntegral_congr_fun measurableSet_Iic fun τ _ ↦ ?_
  ext <;> simp only [leftExt, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, varRot_apply, add_apply] <;> ring

private lemma leftPerron23_smul (α₀ s₀ κ₀ c : ℝ) (g₂ g₃ : LeftBCF) (ξ : ℝ) :
    leftPerron23 α₀ s₀ κ₀ (c • g₂) (c • g₃) ξ = c • leftPerron23 α₀ s₀ κ₀ g₂ g₃ ξ := by
  simp only [leftPerron23_apply]; rw [← integral_smul c]
  refine setIntegral_congr_fun measurableSet_Iic fun τ _ ↦ ?_
  rw [smul_comm]; congr 1
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, varRot_apply, smul_apply] <;> ring

/-- $\theta$-component Perron integral operator on `LeftBCF3` over $[\xi, 0]$. -/
noncomputable def leftPerron1 (α₀ s₀ κ₀ : ℝ) (g₁ g₂ g₃ : LeftBCF) (ξ : ℝ) : ℝ :=
  -∫ τ in ξ..0,
    ((κ₀ * Real.sin (2 * Real.arctan (Real.exp (κ₀ * ξ)))) /
      (κ₀ * Real.sin (2 * Real.arctan (Real.exp (κ₀ * τ))))) *
    (Real.sin (2 * Real.arctan (Real.exp (κ₀ * τ))) * (leftPerron23 α₀ s₀ κ₀ g₂ g₃ τ).1 +
      g₁ ⟨min τ 0, min_le_right τ 0⟩)

/-- Unapplied equation lemma for `leftPerron1`. -/
theorem leftPerron1_def :
    leftPerron1 = fun α₀ s₀ κ₀ g₁ g₂ g₃ ξ ↦
      -∫ τ in ξ..0,
        ((κ₀ * Real.sin (2 * Real.arctan (Real.exp (κ₀ * ξ)))) /
          (κ₀ * Real.sin (2 * Real.arctan (Real.exp (κ₀ * τ))))) *
        (Real.sin (2 * Real.arctan (Real.exp (κ₀ * τ))) * (leftPerron23 α₀ s₀ κ₀ g₂ g₃ τ).1 +
          g₁ ⟨min τ 0, min_le_right τ 0⟩) := by rfl

/-- Pointwise evaluation of `leftPerron1`. -/
@[simp] theorem leftPerron1_apply (α₀ s₀ κ₀ : ℝ) (g₁ g₂ g₃ : LeftBCF) (ξ : ℝ) :
    leftPerron1 α₀ s₀ κ₀ g₁ g₂ g₃ ξ =
      -∫ τ in ξ..0,
        ((κ₀ * Real.sin (2 * Real.arctan (Real.exp (κ₀ * ξ)))) /
          (κ₀ * Real.sin (2 * Real.arctan (Real.exp (κ₀ * τ))))) *
        (Real.sin (2 * Real.arctan (Real.exp (κ₀ * τ))) * (leftPerron23 α₀ s₀ κ₀ g₂ g₃ τ).1 +
          g₁ ⟨min τ 0, min_le_right τ 0⟩) := by rfl

private lemma continuous_leftPerron23 {α₀ s₀ κ₀ : ℝ} (hα₀ : 0 < α₀) (hs₀ : 0 ≤ s₀)
    (hκ₀ : 0 < κ₀) (g₂ g₃ : LeftBCF) : Continuous (leftPerron23 α₀ s₀ κ₀ g₂ g₃) :=
  (show Differentiable ℝ (leftPerron23 α₀ s₀ κ₀ g₂ g₃) from
    fun ξ ↦ (hasDerivAt_leftPerron23 hα₀ hs₀ hκ₀ g₂ g₃ ξ).differentiableAt).continuous

private lemma hasDerivAt_leftPerron1 {α₀ s₀ κ₀ : ℝ} (hα₀ : 0 < α₀) (hs₀ : 0 ≤ s₀)
    (hκ₀ : 0 < κ₀) (g₁ g₂ g₃ : LeftBCF) (ξ : ℝ) :
    HasDerivAt (leftPerron1 α₀ s₀ κ₀ g₁ g₂ g₃)
      (κ₀ * Real.cos (2 * Real.arctan (Real.exp (κ₀ * ξ))) *
          leftPerron1 α₀ s₀ κ₀ g₁ g₂ g₃ ξ +
        Real.sin (2 * Real.arctan (Real.exp (κ₀ * ξ))) *
          (leftPerron23 α₀ s₀ κ₀ g₂ g₃ ξ).1 + leftExt g₁ ξ) ξ := by
  set dθ : ℝ → ℝ := fun τ ↦ κ₀ * Real.sin (2 * Real.arctan (Real.exp (κ₀ * τ)))
  set h : ℝ → ℝ := fun τ ↦
    Real.sin (2 * Real.arctan (Real.exp (κ₀ * τ))) * (leftPerron23 α₀ s₀ κ₀ g₂ g₃ τ).1 +
      leftExt g₁ τ
  set F : ℝ → ℝ := fun τ ↦ (dθ τ)⁻¹ * h τ
  have hdθ_c : Continuous dθ := by dsimp [dθ]; fun_prop
  have h23_c := continuous_leftPerron23 hα₀ hs₀ hκ₀ g₂ g₃
  have hh_c : Continuous h := ((Real.continuous_sin.comp ((Real.continuous_arctan.comp
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))).const_mul 2)).mul
    (continuous_fst.comp h23_c)).add (continuous_leftExt g₁)
  have hFc : Continuous F := (hdθ_c.inv₀ fun τ ↦ (homThetaDeriv_pos hκ₀ τ).ne').mul hh_c
  have hI_d := intervalIntegral.integral_hasDerivAt_right (hFc.intervalIntegrable 0 ξ)
    (hFc.stronglyMeasurableAtFilter _ _) hFc.continuousAt
  have hfn_eq : leftPerron1 α₀ s₀ κ₀ g₁ g₂ g₃ = fun x ↦ dθ x * ∫ τ in (0 : ℝ)..x, F τ :=
    funext fun x ↦ by
      rw [leftPerron1_apply, intervalIntegral.integral_symm 0 x, neg_neg,
        ← intervalIntegral.integral_const_mul (dθ x)]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      simp [F, dθ, h, leftExt, clampIic, div_eq_mul_inv, mul_assoc]
  refine (((hasDerivAt_homThetaDeriv κ₀ ξ).mul hI_d).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by
      simp only [Pi.mul_apply]; exact congrFun hfn_eq x)).congr_deriv ?_
  rw [congrFun hfn_eq ξ, show dθ ξ * F ξ = h ξ by
    dsimp [F]; rw [← mul_assoc, mul_inv_cancel₀ (homThetaDeriv_pos hκ₀ ξ).ne', one_mul]]
  dsimp [h]; ring

private lemma continuous_leftPerron1 {α₀ s₀ κ₀ : ℝ} (hα₀ : 0 < α₀) (hs₀ : 0 ≤ s₀)
    (hκ₀ : 0 < κ₀) (g₁ g₂ g₃ : LeftBCF) : Continuous (leftPerron1 α₀ s₀ κ₀ g₁ g₂ g₃) :=
  (show Differentiable ℝ (leftPerron1 α₀ s₀ κ₀ g₁ g₂ g₃) from
    fun ξ ↦ (hasDerivAt_leftPerron1 hα₀ hs₀ hκ₀ g₁ g₂ g₃ ξ).differentiableAt).continuous

private noncomputable def leftPerron1Ker (α₀ s₀ κ₀ : ℝ) (g₁ g₂ g₃ : LeftBCF) (ξ τ : ℝ) : ℝ :=
  ((κ₀ * Real.sin (2 * Real.arctan (Real.exp (κ₀ * ξ)))) /
    (κ₀ * Real.sin (2 * Real.arctan (Real.exp (κ₀ * τ))))) *
  (Real.sin (2 * Real.arctan (Real.exp (κ₀ * τ))) * (leftPerron23 α₀ s₀ κ₀ g₂ g₃ τ).1 +
    leftExt g₁ τ)

private lemma continuous_leftPerron1Ker {α₀ s₀ κ₀ : ℝ} (hα₀ : 0 < α₀) (hs₀ : 0 ≤ s₀)
    (hκ₀ : 0 < κ₀) (g₁ g₂ g₃ : LeftBCF) (ξ : ℝ) :
    Continuous (leftPerron1Ker α₀ s₀ κ₀ g₁ g₂ g₃ ξ) := by
  have hdθ : Continuous (fun τ ↦ κ₀ * Real.sin (2 * Real.arctan (Real.exp (κ₀ * τ)))) := by
    fun_prop
  exact (continuous_const.div hdθ fun τ ↦ (homThetaDeriv_pos hκ₀ τ).ne').mul
    ((((by fun_prop : Continuous fun τ ↦ Real.sin (2 * Real.arctan (Real.exp (κ₀ * τ))))).mul
      (continuous_fst.comp (continuous_leftPerron23 hα₀ hs₀ hκ₀ g₂ g₃))).add
      (continuous_leftExt g₁))

private lemma norm_integral_leftPerron1Ker_le {α₀ s₀ κ₀ : ℝ} (hα₀ : 0 < α₀) (hs₀ : 0 ≤ s₀)
    (hκ₀ : 0 < κ₀) (g₁ g₂ g₃ : LeftBCF) {ξ a b C : ℝ} (hab : a ≤ b) (hb0 : b ≤ 0) (_hC : 0 ≤ C)
    (hbd : ∀ τ ∈ Set.Icc a b, |Real.sin (2 * Real.arctan (Real.exp (κ₀ * τ))) *
      (leftPerron23 α₀ s₀ κ₀ g₂ g₃ τ).1 + leftExt g₁ τ| ≤ C) :
    |∫ τ in a..b, leftPerron1Ker α₀ s₀ κ₀ g₁ g₂ g₃ ξ τ| ≤
      2 * C * ((Real.exp (-κ₀ * (a - ξ)) - Real.exp (-κ₀ * (b - ξ))) / κ₀) := by
  have hKc := continuous_leftPerron1Ker hα₀ hs₀ hκ₀ g₁ g₂ g₃ ξ
  have hint : ∫ τ in a..b, Real.exp (-κ₀ * (τ - ξ)) =
      (Real.exp (-κ₀ * (a - ξ)) - Real.exp (-κ₀ * (b - ξ))) / κ₀ := by
    have hd : ∀ τ ∈ Set.uIcc a b,
        HasDerivAt (fun t ↦ -κ₀⁻¹ * Real.exp (-κ₀ * (t - ξ))) (Real.exp (-κ₀ * (τ - ξ))) τ :=
      fun τ _ ↦ by
        convert (((by simpa using ((hasDerivAt_id τ).sub_const ξ).const_mul (-κ₀) :
          HasDerivAt (fun t ↦ -κ₀ * (t - ξ)) (-κ₀) τ)).exp).const_mul (-κ₀⁻¹) using 1
        field_simp [hκ₀.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous (fun t ↦ Real.exp (-κ₀ * (t - ξ)))).intervalIntegrable a b)]
    ring
  have hle : ∫ τ in a..b, ‖leftPerron1Ker α₀ s₀ κ₀ g₁ g₂ g₃ ξ τ‖ ≤
      ∫ τ in a..b, 2 * C * Real.exp (-κ₀ * (τ - ξ)) := by
    refine intervalIntegral.integral_mono_on hab (hKc.norm.intervalIntegrable a b)
      ((by fun_prop :
        Continuous (fun τ ↦ 2 * C * Real.exp (-κ₀ * (τ - ξ)))).intervalIntegrable a b)
      fun τ hτ ↦ ?_
    rw [Real.norm_eq_abs, leftPerron1Ker, abs_mul,
      abs_of_pos (div_pos (homThetaDeriv_pos hκ₀ ξ) (homThetaDeriv_pos hκ₀ τ))]
    exact (mul_le_mul (homThetaDeriv_ratio_le hκ₀ (hτ.2.trans hb0)) (hbd τ hτ)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  calc |∫ τ in a..b, leftPerron1Ker α₀ s₀ κ₀ g₁ g₂ g₃ ξ τ|
      ≤ ∫ τ in a..b, ‖leftPerron1Ker α₀ s₀ κ₀ g₁ g₂ g₃ ξ τ‖ :=
        (Real.norm_eq_abs _).symm ▸ intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ τ in a..b, 2 * C * Real.exp (-κ₀ * (τ - ξ)) := hle
    _ = _ := by rw [intervalIntegral.integral_const_mul, hint]

/-- Tail sup-norm bound on `leftPerron1` splitting $[\xi, 0] = [\xi, T] \cup [T, 0]$. -/
theorem norm_leftPerron1_tail_le {α₀ s₀ κ₀ : ℝ} (hα₀ : 0 < α₀) (hs₀ : 0 ≤ s₀)
    (hκ₀ : 0 < κ₀) (g₁ g₂ g₃ : LeftBCF) {ξ T B M : ℝ} (hξT : ξ ≤ T) (hT0 : T ≤ 0)
    (hB : 0 ≤ B) (hM : 0 ≤ M)
    (h_tail : ∀ τ ≤ T, |Real.sin (2 * Real.arctan (Real.exp (κ₀ * τ))) *
      (leftPerron23 α₀ s₀ κ₀ g₂ g₃ τ).1 + leftExt g₁ τ| ≤ B)
    (h_all : ∀ τ ≤ 0, |Real.sin (2 * Real.arctan (Real.exp (κ₀ * τ))) *
      (leftPerron23 α₀ s₀ κ₀ g₂ g₃ τ).1 + leftExt g₁ τ| ≤ M) :
    |leftPerron1 α₀ s₀ κ₀ g₁ g₂ g₃ ξ| ≤ 2 / κ₀ * B + 2 / κ₀ * M * Real.exp (κ₀ * (ξ - T)) := by
  have hKc := continuous_leftPerron1Ker hα₀ hs₀ hκ₀ g₁ g₂ g₃ ξ
  rw [leftPerron1_apply, abs_neg]; change |∫ τ in ξ..0, leftPerron1Ker α₀ s₀ κ₀ g₁ g₂ g₃ ξ τ| ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hKc.intervalIntegrable ξ T) (hKc.intervalIntegrable T 0)]
  have h1 : |∫ τ in ξ..T, leftPerron1Ker α₀ s₀ κ₀ g₁ g₂ g₃ ξ τ| ≤ 2 / κ₀ * B := by
    refine (norm_integral_leftPerron1Ker_le hα₀ hs₀ hκ₀ g₁ g₂ g₃ hξT hT0 hB
      fun τ hτ ↦ h_tail τ hτ.2).trans ?_
    simp only [sub_self, mul_zero, Real.exp_zero]
    have : 0 < Real.exp (-κ₀ * (T - ξ)) := Real.exp_pos _
    exact (by gcongr :
        2 * B * ((1 - Real.exp (-κ₀ * (T - ξ))) / κ₀) ≤ 2 * B * ((1 - 0) / κ₀)).trans_eq
      (by ring)
  have h2 : |∫ τ in T..0, leftPerron1Ker α₀ s₀ κ₀ g₁ g₂ g₃ ξ τ| ≤
      2 / κ₀ * M * Real.exp (κ₀ * (ξ - T)) := by
    refine (norm_integral_leftPerron1Ker_le hα₀ hs₀ hκ₀ g₁ g₂ g₃ hT0 le_rfl hM
      fun τ hτ ↦ h_all τ hτ.2).trans ?_
    rw [show -κ₀ * (T - ξ) = κ₀ * (ξ - T) by ring]
    have : 0 < Real.exp (-κ₀ * (0 - ξ)) := Real.exp_pos _
    exact (by gcongr : 2 * M * ((Real.exp (κ₀ * (ξ - T)) - Real.exp (-κ₀ * (0 - ξ))) / κ₀) ≤
      2 * M * ((Real.exp (κ₀ * (ξ - T)) - 0) / κ₀)).trans_eq (by ring)
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma norm_leftPerron1_le {α₀ s₀ κ₀ : ℝ} (hα₀ : 0 < α₀) (hs₀ : 0 ≤ s₀) (hκ₀ : 0 < κ₀)
    (g : LeftBCF3) {ξ : ℝ} (hξ : ξ ≤ 0) :
    |leftPerron1 α₀ s₀ κ₀ g.1 g.2.1 g.2.2 ξ| ≤
      4 / κ₀ * (8 / (2 * κ₀ + α₀ * s₀) * max ‖g.2.1‖ ‖g.2.2‖ + ‖g.1‖) := by
  set B := 8 / (2 * κ₀ + α₀ * s₀) * max ‖g.2.1‖ ‖g.2.2‖ + ‖g.1‖
  have h_all : ∀ τ ≤ 0, |Real.sin (2 * Real.arctan (Real.exp (κ₀ * τ))) *
      (leftPerron23 α₀ s₀ κ₀ g.2.1 g.2.2 τ).1 + leftExt g.1 τ| ≤ B := fun τ hτ ↦ by
    have hp1 : |(leftPerron23 α₀ s₀ κ₀ g.2.1 g.2.2 τ).1| ≤
        8 / (2 * κ₀ + α₀ * s₀) * max ‖g.2.1‖ ‖g.2.2‖ := by
      simpa only [Real.norm_eq_abs] using (norm_fst_le _).trans (norm_leftPerron23_tail_le
        hα₀ hs₀ hκ₀ g.2.1 g.2.2 hτ le_rfl (by positivity) fun η _ ↦
        max_le_max (abs_leftExt_le g.2.1 η) (abs_leftExt_le g.2.2 η))
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]; nlinarith [Real.abs_sin_le_one (2 * Real.arctan (Real.exp (κ₀ * τ))),
      abs_leftExt_le g.1 τ, abs_nonneg (leftPerron23 α₀ s₀ κ₀ g.2.1 g.2.2 τ).1]
  have hexp : Real.exp (κ₀ * (ξ - 0)) ≤ 1 := by
    rw [Real.exp_le_one_iff, sub_zero]; exact mul_nonpos_of_nonneg_of_nonpos hκ₀.le hξ
  refine (norm_leftPerron1_tail_le hα₀ hs₀ hκ₀ g.1 g.2.1 g.2.2 hξ le_rfl (by positivity)
    (by positivity) h_all h_all).trans ?_
  calc 2 / κ₀ * B + 2 / κ₀ * B * Real.exp (κ₀ * (ξ - 0))
      ≤ 2 / κ₀ * B + 2 / κ₀ * B * 1 := by gcongr
    _ = 4 / κ₀ * B := by ring

private lemma leftPerron1_add {α₀ s₀ κ₀ : ℝ} (hα₀ : 0 < α₀) (hs₀ : 0 ≤ s₀) (hκ₀ : 0 < κ₀)
    (g₁ g₁' g₂ g₂' g₃ g₃' : LeftBCF) (ξ : ℝ) :
    leftPerron1 α₀ s₀ κ₀ (g₁ + g₁') (g₂ + g₂') (g₃ + g₃') ξ =
      leftPerron1 α₀ s₀ κ₀ g₁ g₂ g₃ ξ + leftPerron1 α₀ s₀ κ₀ g₁' g₂' g₃' ξ := by
  simp only [leftPerron1_apply]
  change -∫ τ in ξ..0, leftPerron1Ker α₀ s₀ κ₀ (g₁ + g₁') (g₂ + g₂') (g₃ + g₃') ξ τ =
    -(∫ τ in ξ..0, leftPerron1Ker α₀ s₀ κ₀ g₁ g₂ g₃ ξ τ) +
      -(∫ τ in ξ..0, leftPerron1Ker α₀ s₀ κ₀ g₁' g₂' g₃' ξ τ)
  rw [← neg_add, ← intervalIntegral.integral_add
    ((continuous_leftPerron1Ker hα₀ hs₀ hκ₀ g₁ g₂ g₃ ξ).intervalIntegrable ξ 0)
    ((continuous_leftPerron1Ker hα₀ hs₀ hκ₀ g₁' g₂' g₃' ξ).intervalIntegrable ξ 0)]
  congr 1; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  simp only [leftPerron1Ker, leftPerron23_add hα₀ hs₀ hκ₀, Prod.fst_add, leftExt, add_apply]; ring

private lemma leftPerron1_smul (α₀ s₀ κ₀ c : ℝ) (g₁ g₂ g₃ : LeftBCF) (ξ : ℝ) :
    leftPerron1 α₀ s₀ κ₀ (c • g₁) (c • g₂) (c • g₃) ξ = c * leftPerron1 α₀ s₀ κ₀ g₁ g₂ g₃ ξ := by
  simp only [leftPerron1_apply]; rw [mul_neg, ← intervalIntegral.integral_const_mul c]; congr 1
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  simp only [leftPerron23_smul, Prod.smul_fst, smul_eq_mul, smul_apply]; ring

/-- Bounded linear left Perron operator `LeftBCF3 →L[ℝ] LeftBCF3` solving the linearized ODE
along `homDWProfile μ₀ 1` on $(-\infty, 0]$ with vanishing first component at $\xi = 0$. -/
noncomputable def leftPerronOp (α₀ s₀ κ₀ : ℝ) (hα₀ : 0 < α₀) (hs₀ : 0 ≤ s₀) (hκ₀ : 0 < κ₀) :
    LeftBCF3 →L[ℝ] LeftBCF3 :=
  let c23 := 8 / (2 * κ₀ + α₀ * s₀); let C := max (4 / κ₀ * (c23 + 1)) c23
  let h23 : ∀ (g₂ g₃ : LeftBCF) {ξ : ℝ}, ξ ≤ 0 →
      ‖leftPerron23 α₀ s₀ κ₀ g₂ g₃ ξ‖ ≤ c23 * max ‖g₂‖ ‖g₃‖ := fun g₂ g₃ {ξ} hξ ↦
    norm_leftPerron23_tail_le hα₀ hs₀ hκ₀ g₂ g₃ hξ le_rfl (by positivity) fun τ _ ↦
      max_le_max (abs_leftExt_le g₂ τ) (abs_leftExt_le g₃ τ)
  let mk1 : LeftBCF3 → LeftBCF := fun g ↦ BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ξ : Set.Iic (0 : ℝ) ↦ leftPerron1 α₀ s₀ κ₀ g.1 g.2.1 g.2.2 ξ.1)
    ((continuous_leftPerron1 hα₀ hs₀ hκ₀ g.1 g.2.1 g.2.2).comp continuous_subtype_val)
    (4 / κ₀ * (c23 * max ‖g.2.1‖ ‖g.2.2‖ + ‖g.1‖)) fun ξ ↦ by
      rw [Real.norm_eq_abs]; exact norm_leftPerron1_le hα₀ hs₀ hκ₀ g ξ.2
  let mk23 : (π : ℝ × ℝ → ℝ) → Continuous π → (∀ v, |π v| ≤ ‖v‖) → LeftBCF → LeftBCF → LeftBCF :=
    fun π hπc hπn g₂ g₃ ↦ BoundedContinuousFunction.ofNormedAddCommGroup
      (fun ξ : Set.Iic (0 : ℝ) ↦ π (leftPerron23 α₀ s₀ κ₀ g₂ g₃ ξ.1))
      ((hπc.comp (continuous_leftPerron23 hα₀ hs₀ hκ₀ g₂ g₃)).comp continuous_subtype_val)
      (c23 * max ‖g₂‖ ‖g₃‖) fun ξ ↦ by
        rw [Real.norm_eq_abs]; exact (hπn _).trans (h23 g₂ g₃ ξ.2)
  LinearMap.mkContinuous
    { toFun := fun g ↦
        (mk1 g, mk23 Prod.fst continuous_fst (fun v ↦ norm_fst_le v) g.2.1 g.2.2,
          mk23 Prod.snd continuous_snd (fun v ↦ norm_snd_le v) g.2.1 g.2.2)
      map_add' := fun g h ↦ Prod.ext
        (BoundedContinuousFunction.ext fun ξ ↦
          leftPerron1_add hα₀ hs₀ hκ₀ g.1 h.1 g.2.1 h.2.1 g.2.2 h.2.2 ξ.1)
        (Prod.ext
          (BoundedContinuousFunction.ext fun ξ ↦
            congrArg Prod.fst (leftPerron23_add hα₀ hs₀ hκ₀ g.2.1 h.2.1 g.2.2 h.2.2 ξ.1))
          (BoundedContinuousFunction.ext fun ξ ↦
            congrArg Prod.snd (leftPerron23_add hα₀ hs₀ hκ₀ g.2.1 h.2.1 g.2.2 h.2.2 ξ.1)))
      map_smul' := fun c g ↦ Prod.ext
        (BoundedContinuousFunction.ext fun ξ ↦ leftPerron1_smul α₀ s₀ κ₀ c g.1 g.2.1 g.2.2 ξ.1)
        (Prod.ext
          (BoundedContinuousFunction.ext fun ξ ↦
            congrArg Prod.fst (leftPerron23_smul α₀ s₀ κ₀ c g.2.1 g.2.2 ξ.1))
          (BoundedContinuousFunction.ext fun ξ ↦
            congrArg Prod.snd (leftPerron23_smul α₀ s₀ κ₀ c g.2.1 g.2.2 ξ.1))) }
    C fun g ↦ by
      have hc23_nn : 0 ≤ c23 := by positivity
      have hm : max ‖g.2.1‖ ‖g.2.2‖ ≤ ‖g‖ :=
        max_le ((norm_fst_le g.2).trans (norm_snd_le g)) ((norm_snd_le g.2).trans (norm_snd_le g))
      have hg1 : ‖g.1‖ ≤ ‖g‖ := norm_fst_le g
      rw [Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff]
      refine ⟨(BoundedContinuousFunction.norm_le (by positivity)).mpr fun ξ ↦ ?_,
        (BoundedContinuousFunction.norm_le (by positivity)).mpr fun ξ ↦ ?_,
        (BoundedContinuousFunction.norm_le (by positivity)).mpr fun ξ ↦ ?_⟩
      · simp only [mk1, Real.norm_eq_abs]
        exact (norm_leftPerron1_le hα₀ hs₀ hκ₀ g ξ.2).trans (by
          calc 4 / κ₀ * (c23 * max ‖g.2.1‖ ‖g.2.2‖ + ‖g.1‖) ≤ 4 / κ₀ * (c23 * ‖g‖ + ‖g‖) := by
                gcongr
            _ = 4 / κ₀ * (c23 + 1) * ‖g‖ := by ring
            _ ≤ C * ‖g‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg g))
      · simp only [mk23, Real.norm_eq_abs]
        exact (norm_fst_le _).trans ((h23 g.2.1 g.2.2 ξ.2).trans
          ((mul_le_mul_of_nonneg_left hm hc23_nn).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg g))))
      · simp only [mk23, Real.norm_eq_abs]
        exact (norm_snd_le _).trans ((h23 g.2.1 g.2.2 ξ.2).trans
          ((mul_le_mul_of_nonneg_left hm hc23_nn).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg g))))

/-- Evaluation of the first component of `leftPerronOp` on `Set.Iic 0`. -/
@[simp] theorem leftPerronOp_apply_fst {α₀ s₀ κ₀ : ℝ} (hα₀ : 0 < α₀) (hs₀ : 0 ≤ s₀)
    (hκ₀ : 0 < κ₀) (g : LeftBCF3) (ξ : Set.Iic (0 : ℝ)) :
    (leftPerronOp α₀ s₀ κ₀ hα₀ hs₀ hκ₀ g).1 ξ =
      leftPerron1 α₀ s₀ κ₀ g.1 g.2.1 g.2.2 ξ.1 := by
  simp [leftPerronOp]

/-- Evaluation of the second component of `leftPerronOp` on `Set.Iic 0`. -/
@[simp] theorem leftPerronOp_apply_snd_fst {α₀ s₀ κ₀ : ℝ} (hα₀ : 0 < α₀) (hs₀ : 0 ≤ s₀)
    (hκ₀ : 0 < κ₀) (g : LeftBCF3) (ξ : Set.Iic (0 : ℝ)) :
    (leftPerronOp α₀ s₀ κ₀ hα₀ hs₀ hκ₀ g).2.1 ξ =
      (leftPerron23 α₀ s₀ κ₀ g.2.1 g.2.2 ξ.1).1 := by
  simp [leftPerronOp]

/-- Evaluation of the third component of `leftPerronOp` on `Set.Iic 0`. -/
@[simp] theorem leftPerronOp_apply_snd_snd {α₀ s₀ κ₀ : ℝ} (hα₀ : 0 < α₀) (hs₀ : 0 ≤ s₀)
    (hκ₀ : 0 < κ₀) (g : LeftBCF3) (ξ : Set.Iic (0 : ℝ)) :
    (leftPerronOp α₀ s₀ κ₀ hα₀ hs₀ hκ₀ g).2.2 ξ =
      (leftPerron23 α₀ s₀ κ₀ g.2.1 g.2.2 ξ.1).2 := by
  simp [leftPerronOp]

/-- Right-inverse ODE identity for `leftPerronOp` on `Set.Iic 0`. -/
theorem leftPerronOp_hasDerivWithinAt {α₀ s₀ κ₀ : ℝ} (hα₀ : 0 < α₀) (hs₀ : 0 ≤ s₀)
    (hκ₀ : 0 < κ₀) (g : LeftBCF3) {ξ : ℝ} (hξ : ξ ≤ 0) :
    HasDerivWithinAt (evalLeft3 (leftPerronOp α₀ s₀ κ₀ hα₀ hs₀ hκ₀ g))
      (leftLinMat α₀ s₀ κ₀ ξ (evalLeft3 (leftPerronOp α₀ s₀ κ₀ hα₀ hs₀ hκ₀ g) ξ) +
        evalLeft3 g ξ) (Set.Iic 0) ξ := by
  have heq : Set.EqOn (evalLeft3 (leftPerronOp α₀ s₀ κ₀ hα₀ hs₀ hκ₀ g))
      (fun τ ↦ (leftPerron1 α₀ s₀ κ₀ g.1 g.2.1 g.2.2 τ,
        leftPerron23 α₀ s₀ κ₀ g.2.1 g.2.2 τ)) (Set.Iic 0) := fun τ hτ ↦ by
    simp [evalLeft3, clampIic, min_eq_left hτ]
  have hd1 := (hasDerivAt_leftPerron1 hα₀ hs₀ hκ₀ g.1 g.2.1 g.2.2 ξ).hasDerivWithinAt
    (s := Set.Iic 0)
  have hd23 := (hasDerivAt_leftPerron23 hα₀ hs₀ hκ₀ g.2.1 g.2.2 ξ).hasDerivWithinAt
    (s := Set.Iic 0)
  refine ((HasDerivWithinAt.prodMk hd1 hd23).congr heq (heq hξ)).congr_deriv ?_
  simp only [evalLeft3, leftLinMat, leftExt, clampIic, min_eq_left hξ,
    leftPerronOp_apply_fst, leftPerronOp_apply_snd_fst, leftPerronOp_apply_snd_snd]
  ext <;> simp; ring

private lemma eq_const_of_hasDerivWithinAt_zero_Iic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : ∀ ξ ≤ 0, HasDerivWithinAt f 0 (Set.Iic 0) ξ)
    {ξ : ℝ} (hξ : ξ ≤ 0) : f ξ = f 0 :=
  (convex_Iic (0 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun x hx ↦ (hf x hx).differentiableWithinAt)
    (fun x hx ↦ by
      rw [(hf x hx).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Iic 0 x hx)]
      ext1; simp)
    hξ le_rfl

/-- Left-inverse uniqueness of `leftPerronOp` for bounded solutions on $(-\infty, 0]$ with
`w.1 ⟨0, le_rfl⟩ = 0`. -/
theorem leftPerronOp_left_inverse {α₀ s₀ κ₀ : ℝ} (hα₀ : 0 < α₀) (hs₀ : 0 ≤ s₀)
    (hκ₀ : 0 < κ₀) {w g : LeftBCF3} (hw0 : w.1 ⟨0, le_rfl⟩ = 0)
    (hw_d : ∀ ξ ≤ 0, HasDerivWithinAt (evalLeft3 w)
      (leftLinMat α₀ s₀ κ₀ ξ (evalLeft3 w ξ) + evalLeft3 g ξ) (Set.Iic 0) ξ) :
    w = leftPerronOp α₀ s₀ κ₀ hα₀ hs₀ hκ₀ g := by
  set p := leftPerronOp α₀ s₀ κ₀ hα₀ hs₀ hκ₀ g
  set d : ℝ → ℝ × ℝ × ℝ := fun ξ ↦ evalLeft3 w ξ - evalLeft3 p ξ
  have hd_d : ∀ ξ ≤ 0, HasDerivWithinAt d (leftLinMat α₀ s₀ κ₀ ξ (d ξ)) (Set.Iic 0) ξ := by
    intro ξ hξ
    have hp : HasDerivWithinAt (evalLeft3 p)
        (leftLinMat α₀ s₀ κ₀ ξ (evalLeft3 p ξ) + evalLeft3 g ξ) (Set.Iic 0) ξ :=
      leftPerronOp_hasDerivWithinAt hα₀ hs₀ hκ₀ g hξ
    refine ((hw_d ξ hξ).sub hp).congr_deriv ?_
    ext <;> simp only [d, evalLeft3_apply, leftLinMat_apply, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub] <;> ring
  set Y : ℝ → ℝ × ℝ := fun ξ ↦ (varRadius α₀ s₀ κ₀ ξ)⁻¹ • varRot (s₀ * ξ) (d ξ).2
  have hY_d : ∀ ξ ≤ 0, HasDerivWithinAt Y 0 (Set.Iic 0) ξ := fun ξ hξ ↦ by
    have hv := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt ξ
      (hd_d ξ hξ)
    have hv' : HasDerivWithinAt (fun τ ↦ (d τ).2)
        (-(α₀ * s₀ + 2 * κ₀ * Real.cos (2 * Real.arctan (Real.exp (κ₀ * ξ)))) • (d ξ).2 +
          (s₀ * (d ξ).2.2, -s₀ * (d ξ).2.1)) (Set.Iic 0) ξ :=
      hv.congr_deriv (by ext <;> simp [leftLinMat]; ring)
    refine ((hasDerivAt_varRadius_inv α₀ s₀ κ₀ ξ).hasDerivWithinAt.smul
      (hasDerivWithinAt_varRot_mul s₀ (fun τ ↦ (d τ).2) _ (Set.Iic 0) ξ hv')).congr_deriv ?_
    ext <;> simp only [varRot_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, Prod.fst_zero, Prod.snd_zero] <;> ring
  have hY_const : ∀ ξ ≤ 0, Y ξ = Y 0 := fun ξ hξ ↦ eq_const_of_hasDerivWithinAt_zero_Iic hY_d hξ
  have hbdd : ∀ ξ ≤ 0, ‖(d ξ).2‖ ≤ max ‖w.2.1 - p.2.1‖ ‖w.2.2 - p.2.2‖ := fun ξ _ ↦ by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le_max (by simpa [d, evalLeft3, leftExt] using abs_leftExt_le (w.2.1 - p.2.1) ξ)
      (by simpa [d, evalLeft3, leftExt] using abs_leftExt_le (w.2.2 - p.2.2) ξ)
  have hY0 : Y 0 = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr' ((eventually_le_atBot 0).mono fun ξ hξ ↦ (hY_const ξ hξ).symm))
    (tendsto_inv_varRadius_rot (by positivity) hbdd)
  have hd23 : ∀ ξ ≤ 0, (d ξ).2 = 0 := fun ξ hξ ↦ by
    have h0 := congrArg (varRot (-s₀ * ξ))
      ((smul_eq_zero_iff_right (inv_ne_zero (varRadius_pos α₀ s₀ κ₀ ξ).ne')).mp
        ((hY_const ξ hξ).trans hY0))
    rw [← varRot_add, show -s₀ * ξ + s₀ * ξ = 0 by ring, varRot_zero] at h0
    simpa [Prod.zero_eq_mk] using h0
  set dθ : ℝ → ℝ := fun τ ↦ κ₀ * Real.sin (2 * Real.arctan (Real.exp (κ₀ * τ)))
  have hZ_d : ∀ ξ ≤ 0, HasDerivWithinAt (fun τ ↦ (d τ).1 / dθ τ) 0 (Set.Iic 0) ξ := fun ξ hξ ↦ by
    have h1 : HasDerivWithinAt (fun τ ↦ (d τ).1)
        (κ₀ * Real.cos (2 * Real.arctan (Real.exp (κ₀ * ξ))) * (d ξ).1) (Set.Iic 0) ξ := by
      refine ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt ξ
        (hd_d ξ hξ)).congr_deriv ?_
      simp [leftLinMat, congrArg Prod.fst (hd23 ξ hξ)]
    refine (h1.div ((hasDerivAt_homThetaDeriv κ₀ ξ).hasDerivWithinAt (s := Set.Iic 0))
      (homThetaDeriv_pos hκ₀ ξ).ne').congr_deriv ?_
    field_simp [(homThetaDeriv_pos hκ₀ ξ).ne']; ring
  have hd1 : ∀ ξ ≤ 0, (d ξ).1 = 0 := fun ξ hξ ↦
    (div_eq_zero_iff.mp ((eq_const_of_hasDerivWithinAt_zero_Iic hZ_d hξ).trans (by
      simp [d, evalLeft3, clampIic, hw0, p]))).resolve_right (homThetaDeriv_pos hκ₀ ξ).ne'
  refine Prod.ext (BoundedContinuousFunction.ext fun ξ ↦ ?_)
    (Prod.ext (BoundedContinuousFunction.ext fun ξ ↦ ?_)
      (BoundedContinuousFunction.ext fun ξ ↦ ?_))
  · simpa [d, evalLeft3, clampIic, min_eq_left ξ.2, sub_eq_zero] using hd1 ξ.1 ξ.2
  · simpa [d, evalLeft3, clampIic, min_eq_left ξ.2, sub_eq_zero] using
      congrArg Prod.fst (hd23 ξ.1 ξ.2)
  · simpa [d, evalLeft3, clampIic, min_eq_left ξ.2, sub_eq_zero] using
      congrArg Prod.snd (hd23 ξ.1 ξ.2)

/-- FTC cancellation identity: `leftPerron23` maps the constant-shift forcing $A_{23}(\tau) c$ to
$-c$. -/
theorem leftPerron23_A23_const {α₀ s₀ κ₀ : ℝ} (hα₀ : 0 < α₀) (hs₀ : 0 ≤ s₀) (hκ₀ : 0 < κ₀)
    (c : ℝ × ℝ) {ξ : ℝ} :
    ∫ τ in Set.Iic ξ, (varRadius α₀ s₀ κ₀ ξ / varRadius α₀ s₀ κ₀ τ) •
      varRot (-s₀ * (ξ - τ))
        (-(α₀ * s₀ + 2 * κ₀ * Real.cos (2 * Real.arctan (Real.exp (κ₀ * τ)))) • c +
          (s₀ * c.2, -s₀ * c.1)) = -c := by
  set F : ℝ → ℝ × ℝ := fun τ ↦ (varRadius α₀ s₀ κ₀ τ)⁻¹ • varRot (s₀ * τ) c
  set G : ℝ → ℝ × ℝ := fun τ ↦ (varRadius α₀ s₀ κ₀ τ)⁻¹ • varRot (s₀ * τ)
    ((α₀ * s₀ + 2 * κ₀ * Real.cos (2 * Real.arctan (Real.exp (κ₀ * τ)))) • c +
      (-s₀ * c.2, s₀ * c.1))
  have hF_d : ∀ τ, HasDerivAt F (G τ) τ := fun τ ↦ by
    have hrot := (hasDerivWithinAt_varRot_mul s₀ (fun _ ↦ c) 0 univ τ
      (hasDerivAt_const τ c).hasDerivWithinAt).hasDerivAt Filter.univ_mem
    convert (hasDerivAt_varRadius_inv α₀ s₀ κ₀ τ).smul hrot using 1
    ext <;> simp [G, varRot_apply] <;> ring
  have hlam : 0 < 2 * κ₀ + α₀ * s₀ := by positivity
  have hG_int : IntegrableOn G (Set.Iic ξ) := by
    have hr : Continuous (fun τ ↦ (varRadius α₀ s₀ κ₀ τ)⁻¹) :=
      Continuous.inv₀ (by simp_rw [varRadius_def]; fun_prop) fun τ ↦ (varRadius_pos _ _ _ _).ne'
    refine ((_root_.integrableOn_exp_mul_Iic hlam ξ).const_mul
      (2 * ((α₀ * s₀ + 2 * κ₀ + s₀) * ‖c‖))).mono'
      (hr.smul (by simp_rw [varRot_def]; fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun τ ↦ ?_)
    have hcos : |α₀ * s₀ + 2 * κ₀ * Real.cos (2 * Real.arctan (Real.exp (κ₀ * τ)))| ≤
        α₀ * s₀ + 2 * κ₀ := (abs_add_le _ _).trans <| by
      rw [abs_of_nonneg (mul_nonneg hα₀.le hs₀), abs_mul, abs_of_pos (by positivity)]
      nlinarith [Real.abs_cos_le_one (2 * Real.arctan (Real.exp (κ₀ * τ)))]
    have h1 : ‖(α₀ * s₀ + 2 * κ₀ * Real.cos (2 * Real.arctan (Real.exp (κ₀ * τ)))) • c‖ ≤
        (α₀ * s₀ + 2 * κ₀) * ‖c‖ := by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hcos (norm_nonneg c)
    have h2 : ‖(-s₀ * c.2, s₀ * c.1)‖ ≤ s₀ * ‖c‖ := by
      rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_mul, abs_of_nonneg hs₀]
      exact ⟨mul_le_mul_of_nonneg_left (norm_snd_le c) hs₀,
        mul_le_mul_of_nonneg_left (norm_fst_le c) hs₀⟩
    exact (norm_inv_varRadius_rot_le α₀ s₀ κ₀ τ _).trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by linarith)) (by norm_num))
      (Real.exp_pos _).le
  have hFTC := MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto'
    (fun τ _ ↦ hF_d τ) hG_int (tendsto_inv_varRadius_rot hlam (v := fun _ ↦ c) fun _ _ ↦ le_rfl)
  rw [sub_zero] at hFTC
  have hM := congrArg (varRadius α₀ s₀ κ₀ ξ • varRotCLM (-s₀ * ξ)) hFTC
  rw [← ContinuousLinearMap.integral_comp_comm _ hG_int] at hM
  have hRHS : (varRadius α₀ s₀ κ₀ ξ • varRotCLM (-s₀ * ξ)) (F ξ) = c := by
    simp only [smul_apply, varRotCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk, F]
    rw [varRot_smul, smul_smul, mul_inv_cancel₀ (varRadius_pos α₀ s₀ κ₀ ξ).ne', one_smul,
      ← varRot_add, show -s₀ * ξ + s₀ * ξ = 0 by ring, varRot_zero]
  rw [hRHS] at hM; refine Eq.trans ?_ (congrArg Neg.neg hM); rw [← integral_neg]
  refine setIntegral_congr_fun measurableSet_Iic fun τ _ ↦ ?_
  simp only [smul_apply, varRotCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    G]
  rw [varRot_smul, smul_smul, ← varRot_add, div_eq_mul_inv,
    show -s₀ * ξ + s₀ * τ = -s₀ * (ξ - τ) by ring, ← smul_neg]
  congr 1; ext <;> simp [varRot_apply] <;> ring

end Papers.arxiv_1907_07470

end
