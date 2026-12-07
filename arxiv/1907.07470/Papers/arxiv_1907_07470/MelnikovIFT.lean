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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Papers.arxiv_1907_07470.LeftUniqueness
public import Papers.arxiv_1907_07470.RightManifoldIFT
public import Papers.arxiv_1907_07470.MelnikovIntegrals

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Codimension-2 Melnikov Shooting, IFT Domain Wall Family, and Local Uniqueness (`arXiv:1907.07470`)

This module constructs the codimension-2 Melnikov shooting function `melnikovShoot` measuring the
splitting of the $C^\infty$ local unstable manifold `leftManifoldSol` and local stable manifold
`rightManifoldSol` at the phase section $\{\theta = \pi / 2\}$ across the entire codimension-2
regime $0 \le s_0 < 2\sqrt{-\mu_0}/\alpha_0$ (including zero speed $s_0 = 0$). We prove that its
exact Fréchet derivative with respect to $(c_p, s, \Omega)$ equals `melnikovMatrix`
(`\eqref{eq:melnikov integral}`, `\eqref{eq:splitting function}`, `\eqref{eq:melnikovzerospeed}`),
deduce invertibility of the $(s, \Omega)$-Jacobian `melnikovCol23Matrix` via
`melnikovCol23Matrix_isUnit`, apply `ContDiffAt.implicitFunction` to obtain smooth parameters
`(s*(P5), Ω*(P5))` (`codim2SelectSO`), glue the half-line manifolds into a smooth family of flat
right-connecting domain walls (`codim2DW`), prove local uniqueness up to spatial translation
(`codim2DW_localUnique`), and verify the zero-speed vanishing first derivative in $c_p$ as well as
the exact homogeneity witness at $\beta = 0$, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1907_07470.Param5`, `mergeParam`, `baseParam5`, `melnikovShoot`: 5-tuple physical
  parameters `(ccp, α, β, h, μ)` and normalized Melnikov splitting function at $\xi = 0$.
* `Papers.arxiv_1907_07470.melnikovShoot_baseParam7`, `contDiffAt_melnikovShoot`,
  `fderiv_melnikovShoot_c_s_omega`, `fderiv_melnikovShoot_s_omega`,
  `fderiv_melnikovShoot_s_omega_isInvertible`: vanishing at `baseParam7`, $C^\infty$ smoothness,
  exact Melnikov Jacobian identity, and invertibility of the $(s, \Omega)$ block across
  $0 \le s_0 < 2\sqrt{-\mu_0}/\alpha_0$.
* `Papers.arxiv_1907_07470.codim2SelectSO`, `codim2SelectSO_baseParam5`,
  `contDiffAt_codim2SelectSO`, `codim2SelectSO_eq_iff`, `codim2Param7`, `codim2DW`,
  `codim2DW_baseParam5`, `contDiffAt_codim2DW`, `codim2DW_isRightDomainWall_and_flat`,
  `codim2DW_tendsto_Z0Minus_ZPiMinus`: smooth implicit selection $(s^\ast, \Omega^\ast)$ and glued
  flat right-connecting domain wall family.
* `Papers.arxiv_1907_07470.codim2DW_localUnique`: local uniqueness of `(s, Ω)` and of the
  profile up to unique small spatial shift in $[-1/2, 1/2]$.
* `Papers.arxiv_1907_07470.fderiv_codim2SelectSO_ccp_zero_speed`, `codim2_beta_zero_exact`:
  zero-speed vanishing first $c_p$-derivative and exact $\beta = 0$ homogeneity witness.
-/

public section

namespace Papers.arxiv_1907_07470

open Filter Topology MeasureTheory Set
open scoped ContDiff

/-! ### 1. Parameter Splitting and Melnikov Shooting Function -/

/-- Reduced 5-tuple parameter vector `(ccp, α, β, h, μ)` with speed and frequency `(s, Ω)` split
out as implicit variables. -/
abbrev Param5 : Type := ℝ × ℝ × ℝ × ℝ × ℝ

/-- Merge physical parameters `P5 = (ccp, α, β, h, μ)` with `(s, Ω)` into a full `Param7`. -/
def mergeParam (P5 : Param5) (sΩ : ℝ × ℝ) : Param7 :=
  (P5.1, P5.2.1, P5.2.2.1, P5.2.2.2.1, P5.2.2.2.2, sΩ.1, sΩ.2)

/-- Unapplied equation lemma for `mergeParam`. -/
theorem mergeParam_def :
    mergeParam = fun (P5 : Param5) (sΩ : ℝ × ℝ) ↦
      (P5.1, P5.2.1, P5.2.2.1, P5.2.2.2.1, P5.2.2.2.2, sΩ.1, sΩ.2) := by rfl

/-- Pointwise evaluation of `mergeParam`. -/
@[simp] theorem mergeParam_apply (P5 : Param5) (sΩ : ℝ × ℝ) :
    mergeParam P5 sΩ = (P5.1, P5.2.1, P5.2.2.1, P5.2.2.2.1, P5.2.2.2.2, sΩ.1, sΩ.2) := by rfl

/-- Base physical 5-tuple `(0, α₀, β₀, h₀, μ₀)` at $c_p = 0$. -/
def baseParam5 (α₀ β₀ h₀ μ₀ : ℝ) : Param5 := (0, α₀, β₀, h₀, μ₀)

/-- Unapplied equation lemma for `baseParam5`. -/
theorem baseParam5_def :
    baseParam5 = fun α₀ β₀ h₀ μ₀ : ℝ ↦ (0, α₀, β₀, h₀, μ₀) := by rfl

/-- Pointwise evaluation of `baseParam5`. -/
@[simp] theorem baseParam5_apply (α₀ β₀ h₀ μ₀ : ℝ) :
    baseParam5 α₀ β₀ h₀ μ₀ = (0, α₀, β₀, h₀, μ₀) := by rfl

/-- Merging `baseParam5` with `(s₀, Ω₀)` recovers `baseParam7`. -/
theorem mergeParam_baseParam5 (α₀ β₀ h₀ μ₀ : ℝ) :
    mergeParam (baseParam5 α₀ β₀ h₀ μ₀) (s0Param α₀ β₀ h₀ μ₀, omega0Param α₀ β₀ h₀) =
      baseParam7 α₀ β₀ h₀ μ₀ := by simp [baseParam7_apply]

private noncomputable def mergeParamCLM : Param5 × (ℝ × ℝ) →L[ℝ] Param7 :=
  let p1 := ContinuousLinearMap.fst ℝ Param5 (ℝ × ℝ)
  let p2 := ContinuousLinearMap.snd ℝ Param5 (ℝ × ℝ)
  let c1 := (ContinuousLinearMap.fst ℝ ℝ _).comp p1
  let c2 := (ContinuousLinearMap.fst ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp p1)
  let c3 := (ContinuousLinearMap.fst ℝ ℝ _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp p1))
  let c4 := (ContinuousLinearMap.fst ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp p1)))
  let c5 := (ContinuousLinearMap.snd ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp p1)))
  let c6 := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp p2
  let c7 := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp p2
  c1.prod (c2.prod (c3.prod (c4.prod (c5.prod (c6.prod c7)))))

private lemma mergeParamCLM_apply (p : Param5 × (ℝ × ℝ)) :
    mergeParamCLM p = mergeParam p.1 p.2 := rfl

private noncomputable def swapDiv4CLM : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((1 / 4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((1 / 4 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)

private lemma swapDiv4CLM_apply (d : ℝ × ℝ) : swapDiv4CLM d = (d.2 / 4, d.1 / 4) := by
  ext <;> simp [swapDiv4CLM, div_eq_mul_inv, mul_comm]

/-- Normalized codimension-2 Melnikov shooting function at the phase section $\theta(0) = \pi / 2$.
Swapping the $(p, q)$ components and dividing by $r(0) = 4$ aligns its $(c_p, s, \Omega)$ Fréchet
derivative exactly with `melnikovMatrix`. -/
noncomputable def melnikovShoot (α₀ β₀ h₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) (P : Param7) : ℝ × ℝ :=
  let d := (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P 0).2 -
    (rightManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P 0).2
  (d.2 / 4, d.1 / 4)

/-- Unapplied equation lemma for `melnikovShoot`. -/
theorem melnikovShoot_def (α₀ β₀ h₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    melnikovShoot α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi = fun P : Param7 ↦
      let d := (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P 0).2 -
        (rightManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P 0).2
      (d.2 / 4, d.1 / 4) := by rfl

/-- Pointwise evaluation of `melnikovShoot`. -/
@[simp] theorem melnikovShoot_apply (α₀ β₀ h₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) (P : Param7) :
    melnikovShoot α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi P =
      let d := (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P 0).2 -
        (rightManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P 0).2
      (d.2 / 4, d.1 / 4) := by rfl

/-- At the unperturbed parameter `baseParam7`, the left and right manifolds coincide with
`homDWProfile μ₀ 1`, so `melnikovShoot` vanishes. -/
theorem melnikovShoot_baseParam7 {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    melnikovShoot α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi (baseParam7 α₀ β₀ h₀ μ₀) = (0, 0) := by
  rw [melnikovShoot_apply, leftManifoldSol_baseParam7 hα₀ hμ₀ hs₀ le_rfl,
    rightManifoldSol_baseParam7 hα₀ hμ₀ hs₀_hi le_rfl]
  simp

/-- $C^\infty$ smoothness of `melnikovShoot` at `baseParam7`. -/
theorem contDiffAt_melnikovShoot {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    ContDiffAt ℝ (⊤ : ℕ∞) (melnikovShoot α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi)
      (baseParam7 α₀ β₀ h₀ μ₀) := by
  have hsub := ((contDiffAt_leftManifoldSol hα₀ hμ₀ hs₀ 0).snd).sub
    ((contDiffAt_rightManifoldSol hα₀ hμ₀ hs₀_hi 0).snd)
  have hcomp := swapDiv4CLM.contDiff.contDiffAt.comp (baseParam7 α₀ β₀ h₀ μ₀) hsub
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun P ↦ ?_)
  simp [swapDiv4CLM_apply]

private lemma contDiffAt_melnikovShoot_merged {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : Param5 × (ℝ × ℝ) ↦
        melnikovShoot α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi (mergeParam p.1 p.2))
      (baseParam5 α₀ β₀ h₀ μ₀, (s0Param α₀ β₀ h₀ μ₀, omega0Param α₀ β₀ h₀)) := by
  exact cdAt_comp (mergeParamCLM.contDiff.contDiffAt)
    (contDiffAt_melnikovShoot hα₀ hμ₀ hs₀ hs₀_hi) (mergeParam_baseParam5 α₀ β₀ h₀ μ₀)

private lemma varRadius_zero (α s κ : ℝ) : varRadius α s κ 0 = 4 := by
  simp only [varRadius_apply, mul_zero, Real.exp_zero, mul_one]
  norm_num

private lemma inv_varRadius_eq_quad (α s κ τ : ℝ) :
    (varRadius α s κ τ)⁻¹ =
      Real.exp (α * s * τ) /
        ((1 + Real.exp (2 * κ * τ)) * (1 + Real.exp (-2 * κ * τ))) := by
  rw [varRadius_apply]
  have h1 : 0 < 1 + Real.exp (2 * κ * τ) := by positivity
  have h2 : 0 < 1 + Real.exp (-2 * κ * τ) := by positivity
  have he1 : 0 < Real.exp (-(2 * κ + α * s) * τ) := Real.exp_pos _
  have he2 : Real.exp (2 * κ * τ) * Real.exp (-2 * κ * τ) = 1 := by
    rw [← Real.exp_add, show 2 * κ * τ + -2 * κ * τ = 0 by ring, Real.exp_zero]
  have he3 : Real.exp (α * s * τ) * Real.exp (-(2 * κ + α * s) * τ) =
      Real.exp (-2 * κ * τ) := by
    rw [← Real.exp_add]; congr 1; ring
  have hden1 : (1 + Real.exp (2 * κ * τ)) ^ 2 * Real.exp (-(2 * κ + α * s) * τ) ≠ 0 := by
    positivity
  have hden2 : (1 + Real.exp (2 * κ * τ)) * (1 + Real.exp (-2 * κ * τ)) ≠ 0 := by positivity
  rw [inv_eq_one_div, div_eq_div_iff hden1 hden2]
  calc 1 * ((1 + Real.exp (2 * κ * τ)) * (1 + Real.exp (-2 * κ * τ)))
      = (1 + Real.exp (2 * κ * τ)) ^ 2 * Real.exp (-2 * κ * τ) := by
        linear_combination -(1 + Real.exp (2 * κ * τ)) * he2
    _ = Real.exp (α * s * τ) *
          ((1 + Real.exp (2 * κ * τ)) ^ 2 * Real.exp (-(2 * κ + α * s) * τ)) := by
        linear_combination -(1 + Real.exp (2 * κ * τ)) ^ 2 * he3

private lemma ctheta_mul_inv_varRadius_eq_cubic (α s κ τ : ℝ) :
    (1 - Real.exp (2 * κ * τ)) / (1 + Real.exp (2 * κ * τ)) * (varRadius α s κ τ)⁻¹ =
      (1 - Real.exp (2 * κ * τ)) * Real.exp (α * s * τ + 2 * κ * τ) /
        (1 + Real.exp (2 * κ * τ)) ^ 3 := by
  rw [varRadius_apply, inv_eq_one_div, div_mul_div_comm, mul_one]
  have h1 : 0 < 1 + Real.exp (2 * κ * τ) := by positivity
  have he1 : 0 < Real.exp (-(2 * κ + α * s) * τ) := Real.exp_pos _
  have he2 : Real.exp (α * s * τ + 2 * κ * τ) * Real.exp (-(2 * κ + α * s) * τ) = 1 := by
    rw [← Real.exp_add, show α * s * τ + 2 * κ * τ + -(2 * κ + α * s) * τ = 0 by ring,
      Real.exp_zero]
  have hden1 : (1 + Real.exp (2 * κ * τ)) *
      ((1 + Real.exp (2 * κ * τ)) ^ 2 * Real.exp (-(2 * κ + α * s) * τ)) ≠ 0 := by positivity
  have hden2 : (1 + Real.exp (2 * κ * τ)) ^ 3 ≠ 0 := by positivity
  rw [div_eq_div_iff hden1 hden2]
  linear_combination -(1 - Real.exp (2 * κ * τ)) * (1 + Real.exp (2 * κ * τ)) ^ 3 * he2

private lemma abs_alpha_s0_lt {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    |α₀ * s0Param α₀ β₀ h₀ μ₀| < 2 * Real.sqrt (-μ₀) := by
  rw [abs_of_nonneg (mul_nonneg hα₀.le hs₀), mul_comm]
  exact (lt_div_iff₀ hα₀).mp hs₀_hi

/-- Exact Melnikov Jacobian identity (`\eqref{eq:melnikov integral}`,
`\eqref{eq:splitting function}`): the Fréchet derivative of `melnikovShoot` at `baseParam7` in any
direction `(dcc, 0, 0, 0, 0, ds, dΩ)` equals `melnikovMatrix α₀ β₀ μ₀ s₀` applied to
`![dcc, ds, dΩ]`. -/
theorem fderiv_melnikovShoot_c_s_omega {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) (dcc ds dΩ : ℝ) :
    fderiv ℝ (melnikovShoot α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi) (baseParam7 α₀ β₀ h₀ μ₀)
        (dcc, 0, 0, 0, 0, ds, dΩ) =
      ((melnikovMatrix α₀ β₀ μ₀ (s0Param α₀ β₀ h₀ μ₀)).mulVec ![dcc, ds, dΩ] 0,
       (melnikovMatrix α₀ β₀ μ₀ (s0Param α₀ β₀ h₀ μ₀)).mulVec ![dcc, ds, dΩ] 1) := by
  set P₀ := baseParam7 α₀ β₀ h₀ μ₀
  set κ₀ := Real.sqrt (-μ₀)
  set s₀ := s0Param α₀ β₀ h₀ μ₀
  set Ω₀ := omega0Param α₀ β₀ h₀
  set ΔP : Param7 := (dcc, 0, 0, 0, 0, ds, dΩ)
  set L : Param7 → ℝ × ℝ := fun P ↦ (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P 0).2
  set R : Param7 → ℝ × ℝ := fun P ↦ (rightManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P 0).2
  have hL_d : DifferentiableAt ℝ L P₀ :=
    ((contDiffAt_leftManifoldSol hα₀ hμ₀ hs₀ 0).snd).differentiableAt (by simp)
  have hR_d : DifferentiableAt ℝ R P₀ :=
    ((contDiffAt_rightManifoldSol hα₀ hμ₀ hs₀_hi 0).snd).differentiableAt (by simp)
  have hshoot_d : HasFDerivAt (melnikovShoot α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi)
      (swapDiv4CLM.comp (fderiv ℝ L P₀ - fderiv ℝ R P₀)) P₀ := by
    refine (swapDiv4CLM.hasFDerivAt.comp P₀
      (hL_d.hasFDerivAt.sub hR_d.hasFDerivAt)).congr_of_eventuallyEq
      (Eventually.of_forall fun P ↦ ?_)
    simp [swapDiv4CLM_apply, L, R]
  rw [hshoot_d.fderiv, ContinuousLinearMap.comp_apply, sub_apply]
  have hL_int := fderiv_leftManifoldSol_pq_apply hα₀ hμ₀ hs₀ (le_rfl : (0 : ℝ) ≤ 0) ΔP
  have hR_int := fderiv_rightManifoldSol_pq_apply hα₀ hμ₀ hs₀_hi (le_rfl : (0 : ℝ) ≤ 0) ΔP
  change swapDiv4CLM (fderiv ℝ L P₀ ΔP - fderiv ℝ R P₀ ΔP) = _
  rw [show fderiv ℝ L P₀ ΔP = _ from hL_int, show fderiv ℝ R P₀ ΔP = _ from hR_int, sub_neg_eq_add]
  set g : ℝ → ℝ × ℝ := fun τ ↦
    (varRadius α₀ s₀ κ₀ 0 / varRadius α₀ s₀ κ₀ τ) •
      varRot (-s₀ * (0 - τ)) (varForcingPQ α₀ β₀ s₀ Ω₀ κ₀ τ ΔP)
  set eCC : ℝ → ℝ := fun τ ↦
    (1 - Real.exp (2 * κ₀ * τ)) * Real.exp (α₀ * s₀ * τ + 2 * κ₀ * τ) * Real.cos (-s₀ * τ) /
      (1 + Real.exp (2 * κ₀ * τ)) ^ 3
  set eCS : ℝ → ℝ := fun τ ↦
    (1 - Real.exp (2 * κ₀ * τ)) * Real.exp (α₀ * s₀ * τ + 2 * κ₀ * τ) * Real.sin (-s₀ * τ) /
      (1 + Real.exp (2 * κ₀ * τ)) ^ 3
  set eC : ℝ → ℝ := fun τ ↦
    Real.exp (α₀ * s₀ * τ) * Real.cos (-s₀ * τ) /
      ((1 + Real.exp (2 * κ₀ * τ)) * (1 + Real.exp (-2 * κ₀ * τ)))
  set eS : ℝ → ℝ := fun τ ↦
    Real.exp (α₀ * s₀ * τ) * Real.sin (-s₀ * τ) /
      ((1 + Real.exp (2 * κ₀ * τ)) * (1 + Real.exp (-2 * κ₀ * τ)))
  have habs := abs_alpha_s0_lt hα₀ hs₀ hs₀_hi
  have hiCC : Integrable eCC := integrable_melnikovICC_integrand hμ₀ habs
  have hiCS : Integrable eCS := integrable_melnikovICS_integrand hμ₀ habs
  have hiC : Integrable eC := integrable_melnikovIC_integrand hμ₀ habs
  have hiS : Integrable eS := integrable_melnikovIS_integrand hμ₀ habs
  have hpt1 : ∀ τ : ℝ, (swapDiv4CLM (g τ)).1 =
      (β₀ * dcc) * eCC τ + (α₀ * κ₀ * ds + dΩ) * eS τ + (-κ₀ * ds + α₀ * dΩ) * eC τ := fun τ ↦ by
    have hcos : Real.cos (-s₀ * (0 - τ)) = Real.cos (-s₀ * τ) := by
      rw [show -s₀ * (0 - τ) = -(-s₀ * τ) by ring, Real.cos_neg]
    have hsin : Real.sin (-s₀ * (0 - τ)) = -Real.sin (-s₀ * τ) := by
      rw [show -s₀ * (0 - τ) = -(-s₀ * τ) by ring, Real.sin_neg]
    have hr := inv_varRadius_eq_quad α₀ s₀ κ₀ τ
    have hc := ctheta_mul_inv_varRadius_eq_cubic α₀ s₀ κ₀ τ
    simp only [swapDiv4CLM_apply, g, varRadius_zero, varRot_apply, varForcingPQ_apply, ΔP,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hcos, hsin, eCC, eC, eS]
    have h1 : (varRadius α₀ s₀ κ₀ τ)⁻¹ * Real.cos (-s₀ * τ) =
        Real.exp (α₀ * s₀ * τ) * Real.cos (-s₀ * τ) /
          ((1 + Real.exp (2 * κ₀ * τ)) * (1 + Real.exp (-2 * κ₀ * τ))) := by
      rw [hr]; ring
    have h2 : (varRadius α₀ s₀ κ₀ τ)⁻¹ * Real.sin (-s₀ * τ) =
        Real.exp (α₀ * s₀ * τ) * Real.sin (-s₀ * τ) /
          ((1 + Real.exp (2 * κ₀ * τ)) * (1 + Real.exp (-2 * κ₀ * τ))) := by
      rw [hr]; ring
    have h3 : (1 - Real.exp (2 * κ₀ * τ)) / (1 + Real.exp (2 * κ₀ * τ)) *
          (varRadius α₀ s₀ κ₀ τ)⁻¹ * Real.cos (-s₀ * τ) =
        (1 - Real.exp (2 * κ₀ * τ)) * Real.exp (α₀ * s₀ * τ + 2 * κ₀ * τ) * Real.cos (-s₀ * τ) /
          (1 + Real.exp (2 * κ₀ * τ)) ^ 3 := by
      rw [hc]; ring
    rw [← h1, ← h2, ← h3]; ring
  have hpt2 : ∀ τ : ℝ, (swapDiv4CLM (g τ)).2 =
      (β₀ * dcc) * eCS τ + (-κ₀ * ds + α₀ * dΩ) * eS τ + (-α₀ * κ₀ * ds - dΩ) * eC τ := fun τ ↦ by
    have hcos : Real.cos (-s₀ * (0 - τ)) = Real.cos (-s₀ * τ) := by
      rw [show -s₀ * (0 - τ) = -(-s₀ * τ) by ring, Real.cos_neg]
    have hsin : Real.sin (-s₀ * (0 - τ)) = -Real.sin (-s₀ * τ) := by
      rw [show -s₀ * (0 - τ) = -(-s₀ * τ) by ring, Real.sin_neg]
    have hr := inv_varRadius_eq_quad α₀ s₀ κ₀ τ
    have hc := ctheta_mul_inv_varRadius_eq_cubic α₀ s₀ κ₀ τ
    simp only [swapDiv4CLM_apply, g, varRadius_zero, varRot_apply, varForcingPQ_apply, ΔP,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hcos, hsin, eCS, eC, eS]
    have h1 : (varRadius α₀ s₀ κ₀ τ)⁻¹ * Real.cos (-s₀ * τ) =
        Real.exp (α₀ * s₀ * τ) * Real.cos (-s₀ * τ) /
          ((1 + Real.exp (2 * κ₀ * τ)) * (1 + Real.exp (-2 * κ₀ * τ))) := by
      rw [hr]; ring
    have h2 : (varRadius α₀ s₀ κ₀ τ)⁻¹ * Real.sin (-s₀ * τ) =
        Real.exp (α₀ * s₀ * τ) * Real.sin (-s₀ * τ) /
          ((1 + Real.exp (2 * κ₀ * τ)) * (1 + Real.exp (-2 * κ₀ * τ))) := by
      rw [hr]; ring
    have h3 : (1 - Real.exp (2 * κ₀ * τ)) / (1 + Real.exp (2 * κ₀ * τ)) *
          (varRadius α₀ s₀ κ₀ τ)⁻¹ * Real.sin (-s₀ * τ) =
        (1 - Real.exp (2 * κ₀ * τ)) * Real.exp (α₀ * s₀ * τ + 2 * κ₀ * τ) * Real.sin (-s₀ * τ) /
          (1 + Real.exp (2 * κ₀ * τ)) ^ 3 := by
      rw [hc]; ring
    rw [← h1, ← h2, ← h3]; ring
  have hsg1 : Integrable (fun τ ↦ (swapDiv4CLM (g τ)).1) := by
    have : (fun τ ↦ (swapDiv4CLM (g τ)).1) = fun τ ↦
        (β₀ * dcc) * eCC τ + (α₀ * κ₀ * ds + dΩ) * eS τ + (-κ₀ * ds + α₀ * dΩ) * eC τ :=
      funext hpt1
    rw [this]; exact ((hiCC.const_mul _).add (hiS.const_mul _)).add (hiC.const_mul _)
  have hsg2 : Integrable (fun τ ↦ (swapDiv4CLM (g τ)).2) := by
    have : (fun τ ↦ (swapDiv4CLM (g τ)).2) = fun τ ↦
        (β₀ * dcc) * eCS τ + (-κ₀ * ds + α₀ * dΩ) * eS τ + (-α₀ * κ₀ * ds - dΩ) * eC τ :=
      funext hpt2
    rw [this]; exact ((hiCS.const_mul _).add (hiS.const_mul _)).add (hiC.const_mul _)
  have hg_int : Integrable g := by
    have heq : g = fun τ ↦ (4 * (swapDiv4CLM (g τ)).2, 4 * (swapDiv4CLM (g τ)).1) :=
      funext fun τ ↦ by ext <;> simp [swapDiv4CLM_apply] <;> ring
    rw [heq]; exact (hsg2.const_mul 4).prodMk (hsg1.const_mul 4)
  have hcomb : (∫ τ in Set.Iic (0 : ℝ), g τ) + (∫ τ in Set.Ici (0 : ℝ), g τ) = ∫ τ, g τ := by
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi,
      ← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hg_int.integrableOn hg_int.integrableOn,
      Set.Iic_union_Ioi, MeasureTheory.setIntegral_univ]
  change swapDiv4CLM ((∫ τ in Set.Iic (0 : ℝ), g τ) + (∫ τ in Set.Ici (0 : ℝ), g τ)) = _
  rw [hcomb, ← swapDiv4CLM.integral_comp_comm hg_int]
  have hsg_int : Integrable (fun τ ↦ swapDiv4CLM (g τ)) := swapDiv4CLM.integrable_comp hg_int
  have hfst : (∫ τ, swapDiv4CLM (g τ)).1 = ∫ τ, (swapDiv4CLM (g τ)).1 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm hsg_int).symm
  have hsnd : (∫ τ, swapDiv4CLM (g τ)).2 = ∫ τ, (swapDiv4CLM (g τ)).2 :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm hsg_int).symm
  refine Prod.ext ?_ ?_
  · have hi12 : Integrable (fun τ ↦ (β₀ * dcc) * eCC τ + (α₀ * κ₀ * ds + dΩ) * eS τ) :=
      (hiCC.const_mul _).add (hiS.const_mul _)
    rw [hfst, show (fun τ ↦ (swapDiv4CLM (g τ)).1) = fun τ ↦
        (β₀ * dcc) * eCC τ + (α₀ * κ₀ * ds + dΩ) * eS τ + (-κ₀ * ds + α₀ * dΩ) * eC τ from
      funext hpt1,
      integral_add hi12 (hiC.const_mul _),
      integral_add (hiCC.const_mul _) (hiS.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, melnikovMatrix_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, melnikovICC_apply, melnikovIC_apply, melnikovIS_apply]
    dsimp only [eCC, eC, eS, κ₀, s₀]; ring
  · have hi12 : Integrable (fun τ ↦ (β₀ * dcc) * eCS τ + (-κ₀ * ds + α₀ * dΩ) * eS τ) :=
      (hiCS.const_mul _).add (hiS.const_mul _)
    rw [hsnd, show (fun τ ↦ (swapDiv4CLM (g τ)).2) = fun τ ↦
        (β₀ * dcc) * eCS τ + (-κ₀ * ds + α₀ * dΩ) * eS τ + (-α₀ * κ₀ * ds - dΩ) * eC τ from
      funext hpt2,
      integral_add hi12 (hiC.const_mul _),
      integral_add (hiCS.const_mul _) (hiS.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, melnikovMatrix_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, melnikovICS_apply, melnikovIC_apply, melnikovIS_apply]
    dsimp only [eCS, eC, eS, κ₀, s₀]; ring

/-- Partial derivative of `melnikovShoot ∘ mergeParam` in `(s, Ω)` at `(baseParam5, (s₀, Ω₀))`
equals `melnikovCol23Matrix α₀ μ₀ s₀`. -/
theorem fderiv_melnikovShoot_s_omega {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) (ds dΩ : ℝ) :
    fderiv ℝ (fun p : Param5 × (ℝ × ℝ) ↦
        melnikovShoot α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi (mergeParam p.1 p.2))
      (baseParam5 α₀ β₀ h₀ μ₀, (s0Param α₀ β₀ h₀ μ₀, omega0Param α₀ β₀ h₀))
      (0, (ds, dΩ)) =
      ((melnikovCol23Matrix α₀ μ₀ (s0Param α₀ β₀ h₀ μ₀)).mulVec ![ds, dΩ] 0,
       (melnikovCol23Matrix α₀ μ₀ (s0Param α₀ β₀ h₀ μ₀)).mulVec ![ds, dΩ] 1) := by
  set p₀ : Param5 × (ℝ × ℝ) := (baseParam5 α₀ β₀ h₀ μ₀, (s0Param α₀ β₀ h₀ μ₀, omega0Param α₀ β₀ h₀))
  have hp₀ : mergeParamCLM p₀ = baseParam7 α₀ β₀ h₀ μ₀ := mergeParam_baseParam5 α₀ β₀ h₀ μ₀
  have hsh_d : DifferentiableAt ℝ (melnikovShoot α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi)
      (mergeParamCLM p₀) := by
    rw [hp₀]; exact (contDiffAt_melnikovShoot hα₀ hμ₀ hs₀ hs₀_hi).differentiableAt (by simp)
  have hcomp : HasFDerivAt
      (fun p : Param5 × (ℝ × ℝ) ↦
        melnikovShoot α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi (mergeParam p.1 p.2))
      ((fderiv ℝ (melnikovShoot α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi)
        (baseParam7 α₀ β₀ h₀ μ₀)).comp mergeParamCLM) p₀ := by
    rw [← hp₀]
    exact hsh_d.hasFDerivAt.comp p₀ mergeParamCLM.hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hmerge : mergeParamCLM (0, (ds, dΩ)) = (0, 0, 0, 0, 0, ds, dΩ) := rfl
  rw [hmerge, fderiv_melnikovShoot_c_s_omega hα₀ hμ₀ hs₀ hs₀_hi 0 ds dΩ]
  ext <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
    melnikovMatrix_apply, melnikovCol23Matrix_apply]

private noncomputable def mat2CLM (M : Matrix (Fin 2) (Fin 2) ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (M 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + M 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (M 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + M 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma mat2CLM_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    mat2CLM M v = (M.mulVec ![v.1, v.2] 0, M.mulVec ![v.1, v.2] 1) := by
  ext <;> simp [mat2CLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma mat2CLM_isInvertible_of_isUnit {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsUnit M) :
    (mat2CLM M).IsInvertible := by
  have hdet : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M).mp hM).ne_zero
  let N : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![M 1 1 / M.det, -M 0 1 / M.det], ![-M 1 0 / M.det, M 0 0 / M.det]]
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toLinearMap := (mat2CLM M).toLinearMap
      invFun := mat2CLM N
      left_inv := fun ⟨x, y⟩ ↦ by
        change mat2CLM N (mat2CLM M (x, y)) = (x, y)
        ext <;> simp only [mat2CLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, N, Matrix.of_apply] <;>
          field_simp [hdet] <;> rw [Matrix.det_fin_two] <;> ring
      right_inv := fun ⟨x, y⟩ ↦ by
        change mat2CLM M (mat2CLM N (x, y)) = (x, y)
        ext <;> simp only [mat2CLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, N, Matrix.of_apply] <;>
          field_simp [hdet] <;> rw [Matrix.det_fin_two] <;> ring
      continuous_toFun := (mat2CLM M).continuous
      continuous_invFun := (mat2CLM N).continuous }
  exact ⟨e, rfl⟩

/-- Invertibility of the `(s, Ω)` partial Fréchet derivative of `melnikovShoot ∘ mergeParam` at
`(baseParam5, (s₀, Ω₀))` across the entire codimension-2 regime
$0 \le s_0 < 2\sqrt{-\mu_0}/\alpha_0$ (including $s_0 = 0$). -/
theorem fderiv_melnikovShoot_s_omega_isInvertible {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    (fderiv ℝ (fun p : Param5 × (ℝ × ℝ) ↦
        melnikovShoot α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi (mergeParam p.1 p.2))
      (baseParam5 α₀ β₀ h₀ μ₀, (s0Param α₀ β₀ h₀ μ₀, omega0Param α₀ β₀ h₀)) ∘L
      ContinuousLinearMap.inr ℝ Param5 (ℝ × ℝ)).IsInvertible := by
  have heq : fderiv ℝ (fun p : Param5 × (ℝ × ℝ) ↦
        melnikovShoot α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi (mergeParam p.1 p.2))
      (baseParam5 α₀ β₀ h₀ μ₀, (s0Param α₀ β₀ h₀ μ₀, omega0Param α₀ β₀ h₀)) ∘L
      ContinuousLinearMap.inr ℝ Param5 (ℝ × ℝ) =
      mat2CLM (melnikovCol23Matrix α₀ μ₀ (s0Param α₀ β₀ h₀ μ₀)) := by
    refine ContinuousLinearMap.ext fun ⟨ds, dΩ⟩ ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      fderiv_melnikovShoot_s_omega hα₀ hμ₀ hs₀ hs₀_hi ds dΩ, mat2CLM_apply]
  rw [heq]
  exact mat2CLM_isInvertible_of_isUnit (melnikovCol23Matrix_isUnit hα₀ hμ₀ hs₀ hs₀_hi)

/-! ### 2. Smooth Implicit Parameter Selection `(s*, Ω*)` and Glued Domain Wall Family -/

/-- Smooth ($C^\infty$) codimension-2 implicit parameter selection `P5 ↦ (s*(P5), Ω*(P5))` solving
`melnikovShoot (mergeParam P5 (s*, Ω*)) = (0, 0)` near `baseParam5`. -/
noncomputable def codim2SelectSO (α₀ β₀ h₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) : Param5 → ℝ × ℝ :=
  (contDiffAt_melnikovShoot_merged hα₀ hμ₀ hs₀ hs₀_hi).implicitFunction (by simp)
    (fderiv_melnikovShoot_s_omega_isInvertible hα₀ hμ₀ hs₀ hs₀_hi)

/-- At `baseParam5`, `codim2SelectSO` returns `(s₀, Ω₀)`. -/
theorem codim2SelectSO_baseParam5 {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    codim2SelectSO α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi (baseParam5 α₀ β₀ h₀ μ₀) =
      (s0Param α₀ β₀ h₀ μ₀, omega0Param α₀ β₀ h₀) :=
  ContDiffAt.implicitFunction_apply_self _ _ _

/-- $C^\infty$ smoothness of `codim2SelectSO` at `baseParam5`. -/
theorem contDiffAt_codim2SelectSO {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    ContDiffAt ℝ (⊤ : ℕ∞) (codim2SelectSO α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi)
      (baseParam5 α₀ β₀ h₀ μ₀) :=
  ContDiffAt.contDiffAt_implicitFunction _ _ _

/-- Local equivalence: near `(baseParam5, (s₀, Ω₀))`, `melnikovShoot (mergeParam P5 sΩ) = (0, 0)`
holds if and only if `sΩ = codim2SelectSO P5`. -/
theorem codim2SelectSO_eq_iff {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    ∀ᶠ p : Param5 × (ℝ × ℝ) in
        𝓝 (baseParam5 α₀ β₀ h₀ μ₀, (s0Param α₀ β₀ h₀ μ₀, omega0Param α₀ β₀ h₀)),
      melnikovShoot α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi (mergeParam p.1 p.2) = (0, 0) ↔
        p.2 = codim2SelectSO α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi p.1 := by
  have hev := (contDiffAt_melnikovShoot_merged hα₀ hμ₀ hs₀ hs₀_hi
    ).eventually_apply_eq_iff_implicitFunction (by simp)
    (fderiv_melnikovShoot_s_omega_isInvertible hα₀ hμ₀ hs₀ hs₀_hi)
  filter_upwards [hev] with p hp
  rw [mergeParam_baseParam5, melnikovShoot_baseParam7 hα₀ hμ₀ hs₀ hs₀_hi] at hp
  exact hp.trans eq_comm

/-- For `P5` near `baseParam5`, `melnikovShoot` vanishes at `mergeParam P5 (codim2SelectSO P5)`. -/
theorem melnikovShoot_codim2SelectSO_eventually {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    ∀ᶠ P5 in 𝓝 (baseParam5 α₀ β₀ h₀ μ₀),
      melnikovShoot α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi
        (mergeParam P5 (codim2SelectSO α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi P5)) = (0, 0) := by
  have hev := (contDiffAt_melnikovShoot_merged hα₀ hμ₀ hs₀ hs₀_hi
    ).eventually_apply_implicitFunction (by simp)
    (fderiv_melnikovShoot_s_omega_isInvertible hα₀ hμ₀ hs₀ hs₀_hi)
  filter_upwards [hev] with P5 hP5
  rwa [mergeParam_baseParam5, melnikovShoot_baseParam7 hα₀ hμ₀ hs₀ hs₀_hi] at hP5

/-- Full 7-tuple parameters `codim2Param7 P5 = mergeParam P5 (codim2SelectSO P5)` along the
codimension-2 manifold. -/
noncomputable def codim2Param7 (α₀ β₀ h₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) (P5 : Param5) : Param7 :=
  mergeParam P5 (codim2SelectSO α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi P5)

/-- Unapplied equation lemma for `codim2Param7`. -/
theorem codim2Param7_def (α₀ β₀ h₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    codim2Param7 α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi = fun P5 : Param5 ↦
      mergeParam P5 (codim2SelectSO α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi P5) := by rfl

/-- Pointwise evaluation of `codim2Param7`. -/
@[simp] theorem codim2Param7_apply (α₀ β₀ h₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) (P5 : Param5) :
    codim2Param7 α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi P5 =
      mergeParam P5 (codim2SelectSO α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi P5) := by rfl

/-- At `baseParam5`, `codim2Param7` equals `baseParam7`. -/
theorem codim2Param7_baseParam5 {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    codim2Param7 α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi (baseParam5 α₀ β₀ h₀ μ₀) =
      baseParam7 α₀ β₀ h₀ μ₀ := by
  rw [codim2Param7_apply, codim2SelectSO_baseParam5, mergeParam_baseParam5]

/-- $C^\infty$ smoothness of `codim2Param7` at `baseParam5`. -/
theorem contDiffAt_codim2Param7 {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    ContDiffAt ℝ (⊤ : ℕ∞) (codim2Param7 α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi)
      (baseParam5 α₀ β₀ h₀ μ₀) := by
  rw [codim2Param7_def]
  exact mergeParamCLM.contDiff.contDiffAt.comp _
    (contDiffAt_id.prodMk (contDiffAt_codim2SelectSO hα₀ hμ₀ hs₀ hs₀_hi))

/-- Glued codimension-2 domain wall profile obtained by matching `leftManifoldSol` on $(-\infty, 0]$
and `rightManifoldSol` on $(0, +\infty)$ at the selected parameters `codim2Param7 P5`. -/
noncomputable def codim2DW (α₀ β₀ h₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀)
    (P5 : Param5) : ℝ → ℝ × ℝ × ℝ :=
  let P := codim2Param7 α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi P5
  glueTraj (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P)
    (rightManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P)

/-- Unapplied equation lemma for `codim2DW`. -/
theorem codim2DW_def (α₀ β₀ h₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    codim2DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi = fun P5 : Param5 ↦
      let P := codim2Param7 α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi P5
      glueTraj (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P)
        (rightManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P) := by rfl

/-- Pointwise evaluation of `codim2DW`. -/
@[simp] theorem codim2DW_apply (α₀ β₀ h₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) (P5 : Param5) (ξ : ℝ) :
    codim2DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi P5 ξ =
      glueTraj (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀
          (codim2Param7 α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi P5))
        (rightManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi
          (codim2Param7 α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi P5)) ξ := by rfl

/-- At `baseParam5`, `codim2DW` recovers the explicit homogeneous domain wall
`homDWProfile μ₀ 1`. -/
theorem codim2DW_baseParam5 {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    codim2DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi (baseParam5 α₀ β₀ h₀ μ₀) =
      homDWProfile μ₀ 1 := by
  funext ξ
  rw [codim2DW_apply, codim2Param7_baseParam5]
  by_cases hξ : ξ ≤ 0
  · rw [glueTraj_of_le hξ, leftManifoldSol_baseParam7 hα₀ hμ₀ hs₀ hξ]
  · rw [glueTraj_of_gt (lt_of_not_ge hξ),
      rightManifoldSol_baseParam7 hα₀ hμ₀ hs₀_hi (le_of_lt (lt_of_not_ge hξ))]

/-- For every spatial point $\xi \in \mathbb{R}$, $P_5 \mapsto \mathrm{codim2DW}(\dots, P_5, \xi)$
is $C^\infty$ smooth at `baseParam5`. -/
theorem contDiffAt_codim2DW {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) (ξ : ℝ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun P5 ↦ codim2DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi P5 ξ)
      (baseParam5 α₀ β₀ h₀ μ₀) := by
  have hP := contDiffAt_codim2Param7 hα₀ hμ₀ hs₀ hs₀_hi
  have hbase := codim2Param7_baseParam5 hα₀ hμ₀ hs₀ hs₀_hi
  by_cases hξ : ξ ≤ 0
  · have heq : (fun P5 ↦ codim2DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi P5 ξ) =
        fun P5 ↦ leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀
          (codim2Param7 α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi P5) ξ := funext fun P5 ↦ by
      rw [codim2DW_apply, glueTraj_of_le hξ]
    rw [heq]
    exact cdAt_comp hP (contDiffAt_leftManifoldSol hα₀ hμ₀ hs₀ ξ) hbase
  · have heq : (fun P5 ↦ codim2DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi P5 ξ) =
        fun P5 ↦ rightManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi
          (codim2Param7 α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi P5) ξ := funext fun P5 ↦ by
      rw [codim2DW_apply, glueTraj_of_gt (lt_of_not_ge hξ)]
    rw [heq]
    exact cdAt_comp hP (contDiffAt_rightManifoldSol hα₀ hμ₀ hs₀_hi ξ) hbase

/-- For `P5` near `baseParam5`, `codim2DW` satisfies the phase normalization
$\theta(0) = \pi / 2$. -/
theorem codim2DW_zero_theta {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    ∀ᶠ P5 in 𝓝 (baseParam5 α₀ β₀ h₀ μ₀),
      (codim2DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi P5 0).1 = Real.pi / 2 := by
  have hP_tend : Tendsto (codim2Param7 α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi)
      (𝓝 (baseParam5 α₀ β₀ h₀ μ₀)) (𝓝 (baseParam7 α₀ β₀ h₀ μ₀)) := by
    rw [← codim2Param7_baseParam5 hα₀ hμ₀ hs₀ hs₀_hi]
    exact (contDiffAt_codim2Param7 hα₀ hμ₀ hs₀ hs₀_hi).continuousAt
  filter_upwards [hP_tend.eventually (leftManifoldSol_zero_theta hα₀ hμ₀ hs₀)] with P5 h0
  simpa [codim2DW_apply, glueTraj_of_le le_rfl] using h0

/-- For `P5` near `baseParam5` across the entire codimension-2 regime
$0 \le s_0 < 2\sqrt{-\mu_0}/\alpha_0$ (including $s_0 = 0$), `codim2DW ... P5` is a flat
right-connecting domain wall converging to `E0Saddle` at $-\infty$ and `EPiSaddleCodim2` at
$+\infty$. -/
theorem codim2DW_isRightDomainWall_and_flat {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    ∀ᶠ P5 in 𝓝 (baseParam5 α₀ β₀ h₀ μ₀),
      let P := codim2Param7 α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi P5
      IsRightDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
          (codim2DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi P5) ∧
        IsFlatDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
          (codim2DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi P5) ∧
        Tendsto (codim2DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi P5) atBot (𝓝 (E0Saddle P)) ∧
        Tendsto (codim2DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi P5) atTop (𝓝 (EPiSaddleCodim2 P)) := by
  have hP_tend : Tendsto (codim2Param7 α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi)
      (𝓝 (baseParam5 α₀ β₀ h₀ μ₀)) (𝓝 (baseParam7 α₀ β₀ h₀ μ₀)) := by
    rw [← codim2Param7_baseParam5 hα₀ hμ₀ hs₀ hs₀_hi]
    exact (contDiffAt_codim2Param7 hα₀ hμ₀ hs₀ hs₀_hi).continuousAt
  filter_upwards [melnikovShoot_codim2SelectSO_eventually hα₀ hμ₀ hs₀ hs₀_hi,
    hP_tend.eventually (leftManifoldSol_zero_theta hα₀ hμ₀ hs₀),
    hP_tend.eventually (rightManifoldSol_zero_theta hα₀ hμ₀ hs₀_hi),
    hP_tend.eventually (leftManifoldSol_hasDerivWithinAt hα₀ hμ₀ hs₀),
    hP_tend.eventually (rightManifoldSol_hasDerivWithinAt hα₀ hμ₀ hs₀_hi),
    hP_tend.eventually (leftManifoldSol_theta_mem_Ioo hα₀ hμ₀ hs₀),
    hP_tend.eventually (rightManifoldSol_theta_mem_Ioo hα₀ hμ₀ hs₀_hi),
    hP_tend.eventually (leftManifoldSol_tendsto_atBot hα₀ hμ₀ hs₀),
    hP_tend.eventually (rightManifoldSol_tendsto_atTop hα₀ hμ₀ hs₀_hi)] with
      P5 hsh hL0 hR0 hLd hRd hLmem hRmem hLlim hRlim
  set P := codim2Param7 α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi P5
  have hmatch_pq : (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P 0).2 =
      (rightManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P 0).2 := by
    rw [← codim2Param7_apply, melnikovShoot_apply, Prod.mk.injEq] at hsh
    have h1 : ((leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P 0).2 -
        (rightManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P 0).2).1 = 0 := by linarith [hsh.2]
    have h2 : ((leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P 0).2 -
        (rightManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P 0).2).2 = 0 := by linarith [hsh.1]
    exact sub_eq_zero.mp (Prod.ext h1 h2)
  have hmatch : leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P 0 =
      rightManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P 0 :=
    Prod.ext (hL0.trans hR0.symm) hmatch_pq
  have hsol : IsCoherent2Sol P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
      (codim2DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi P5) :=
    isCoherent2Sol_glueTraj hLd hRd hmatch
  have hmem : ∀ ξ, (codim2DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi P5 ξ).1 ∈ Set.Ioo 0 Real.pi := by
    intro ξ
    rw [codim2DW_apply]
    by_cases hξ : ξ ≤ 0
    · rw [glueTraj_of_le hξ]; exact hLmem ξ hξ
    · rw [glueTraj_of_gt (lt_of_not_ge hξ)]; exact hRmem ξ (le_of_lt (lt_of_not_ge hξ))
  have hbot : Tendsto (codim2DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi P5) atBot (𝓝 (E0Saddle P)) := by
    refine hLlim.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with ξ hξ
    rw [codim2DW_apply, glueTraj_of_le hξ]
  have htop : Tendsto (codim2DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi P5) atTop
      (𝓝 (EPiSaddleCodim2 P)) := by
    refine hRlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ξ hξ
    rw [codim2DW_apply, glueTraj_of_gt hξ]
  have hθ_bot : Tendsto (fun ξ ↦ (codim2DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi P5 ξ).1)
      atBot (𝓝 0) := by
    have h1 := (continuous_fst.tendsto (E0Saddle P)).comp hbot
    simpa only [Function.comp_def, E0Saddle_apply] using h1
  have hθ_top : Tendsto (fun ξ ↦ (codim2DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi P5 ξ).1)
      atTop (𝓝 Real.pi) := by
    have h1 := (continuous_fst.tendsto (EPiSaddleCodim2 P)).comp htop
    simpa only [Function.comp_def, EPiSaddleCodim2_apply] using h1
  have hrdw : IsRightDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
      (codim2DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi P5) :=
    (isRightDomainWall_iff _ _ _ _ _ _ _ _).mpr ⟨hsol, hmem, hθ_bot, hθ_top⟩
  have hq_bot : HasAbsLimitInExtReal
      (fun ξ ↦ (codim2DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi P5 ξ).2.2) atBot :=
    (hasAbsLimitInExtReal_iff _ _).mpr <| Or.inl ⟨|(E0Saddle P).2.2|,
      ((continuous_abs.comp (continuous_snd.comp continuous_snd)).tendsto (E0Saddle P)).comp hbot⟩
  have hq_top : HasAbsLimitInExtReal
      (fun ξ ↦ (codim2DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi P5 ξ).2.2) atTop :=
    (hasAbsLimitInExtReal_iff _ _).mpr <| Or.inl ⟨|(EPiSaddleCodim2 P).2.2|,
      ((continuous_abs.comp (continuous_snd.comp continuous_snd)).tendsto
        (EPiSaddleCodim2 P)).comp htop⟩
  have hflat : IsFlatDomainWall P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
      (codim2DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi P5) :=
    (isFlatDomainWall_iff _ _ _ _ _ _ _ _).mpr
      ⟨(isDomainWall_iff _ _ _ _ _ _ _ _).mpr (Or.inl hrdw), hq_bot, hq_top⟩
  exact ⟨hrdw, hflat, hbot, htop⟩

/-- When $0 < s_0 < 2\sqrt{-\mu_0}/\alpha_0$, `codim2DW` converges asymptotically to `Z0Minus` at
$-\infty$ and `ZPiMinus` at $+\infty$ for `P5` near `baseParam5`. -/
theorem codim2DW_tendsto_Z0Minus_ZPiMinus {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀_pos : 0 < s0Param α₀ β₀ h₀ μ₀)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    ∀ᶠ P5 in 𝓝 (baseParam5 α₀ β₀ h₀ μ₀),
      let P := codim2Param7 α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_pos.le hs₀_hi P5
      Tendsto (codim2DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_pos.le hs₀_hi P5) atBot
          (𝓝 (Z0Minus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2)) ∧
        Tendsto (codim2DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_pos.le hs₀_hi P5) atTop
          (𝓝 (ZPiMinus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2)) := by
  have hP_tend : Tendsto (codim2Param7 α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_pos.le hs₀_hi)
      (𝓝 (baseParam5 α₀ β₀ h₀ μ₀)) (𝓝 (baseParam7 α₀ β₀ h₀ μ₀)) := by
    rw [← codim2Param7_baseParam5 hα₀ hμ₀ hs₀_pos.le hs₀_hi]
    exact (contDiffAt_codim2Param7 hα₀ hμ₀ hs₀_pos.le hs₀_hi).continuousAt
  filter_upwards [codim2DW_isRightDomainWall_and_flat hα₀ hμ₀ hs₀_pos.le hs₀_hi,
    hP_tend.eventually (eventually_E0Saddle_eq_Z0Minus hα₀ hμ₀ hs₀_pos),
    hP_tend.eventually (eventually_EPiSaddleCodim2_eq_ZPiMinus hα₀ hμ₀ hs₀_pos hs₀_hi)] with
      P5 hdw hE0 hEPi
  rw [EPiMinus_apply] at hEPi
  exact ⟨hE0 ▸ hdw.2.2.1, hEPi ▸ hdw.2.2.2⟩

/-! ### 3. Local Uniqueness up to Spatial Translation -/

/-- Local uniqueness in the codimension-2 regime: for `P5` near `baseParam5` and `(s, Ω)` in a
small ball around `(s₀, Ω₀)`, any global solution of `coherent2Field` staying uniformly close to
`homDWProfile μ₀ 1` on $\mathbb{R}$ forces `(s, Ω) = codim2SelectSO P5` and equals `codim2DW P5`
after a unique spatial shift $\xi_0 \in [-1/2, 1/2]$. -/
theorem codim2DW_localUnique {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    ∃ δ > 0, ∃ δsΩ > 0, ∀ᶠ P5 in 𝓝 (baseParam5 α₀ β₀ h₀ μ₀),
      ∀ sΩ ∈ Metric.ball (s0Param α₀ β₀ h₀ μ₀, omega0Param α₀ β₀ h₀) δsΩ,
      ∀ u : ℝ → ℝ × ℝ × ℝ,
        let P := mergeParam P5 sΩ
        IsCoherent2Sol P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 u →
        (∀ ξ : ℝ, dist (u ξ) (homDWProfile μ₀ 1 ξ) < δ) →
        sΩ = codim2SelectSO α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi P5 ∧
          ∃! ξ₀ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
            translateSol ξ₀ u = codim2DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi P5 := by
  obtain ⟨δL, hδL, hUL⟩ := exists_shift_eq_leftManifoldSol hα₀ hμ₀ hs₀
  obtain ⟨δR, hδR, hUR⟩ := exists_shift_eq_rightManifoldSol hα₀ hμ₀ hs₀_hi
  set P5₀ := baseParam5 α₀ β₀ h₀ μ₀
  set sΩ₀ := (s0Param α₀ β₀ h₀ μ₀, omega0Param α₀ β₀ h₀)
  set κ₀ := Real.sqrt (-μ₀)
  have hκ₀ : 0 < κ₀ := Real.sqrt_pos.mpr (neg_pos.mpr hμ₀)
  let θ_mhalf := (homDWProfile μ₀ 1 (-1 / 2)).1
  let θ_phalf := (homDWProfile μ₀ 1 (1 / 2)).1
  have hθ_mhalf_pos : 0 < θ_mhalf := by
    dsimp [θ_mhalf]; rw [homDWProfile_apply]
    exact mul_pos two_pos (Real.arctan_pos.mpr (Real.exp_pos _))
  have hθ_phalf_lt : θ_phalf < Real.pi := by
    dsimp [θ_phalf]; rw [homDWProfile_apply]
    linarith [Real.arctan_lt_pi_div_two (Real.exp (1 * κ₀ * (1 / 2)))]
  let δ : ℝ := min (min δL δR) (min (κ₀ / 2) (min (θ_mhalf / 2) ((Real.pi - θ_phalf) / 2)))
  have hδ : 0 < δ := lt_min (lt_min hδL hδR)
    (lt_min (by positivity) (lt_min (by linarith) (by linarith)))
  have hmerge_tend : Tendsto (fun p : Param5 × (ℝ × ℝ) ↦ mergeParam p.1 p.2)
      (𝓝 (P5₀, sΩ₀)) (𝓝 (baseParam7 α₀ β₀ h₀ μ₀)) := by
    rw [← mergeParam_baseParam5 α₀ β₀ h₀ μ₀]
    exact mergeParamCLM.continuous.tendsto (P5₀, sΩ₀)
  have hall : ∀ᶠ p : Param5 × (ℝ × ℝ) in 𝓝 (P5₀, sΩ₀),
      (∀ u : ℝ → ℝ × ℝ × ℝ,
        let P := mergeParam p.1 p.2
        IsCoherent2Sol P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 u →
        (∀ ξ ≤ 1, dist (u ξ) (homDWProfile μ₀ 1 ξ) < δL) →
        ∃! ξ₀ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), (translateSol ξ₀ u 0).1 = Real.pi / 2 ∧
          ∀ ξ ≤ 0, translateSol ξ₀ u ξ = leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P ξ) ∧
      (∀ u : ℝ → ℝ × ℝ × ℝ,
        let P := mergeParam p.1 p.2
        IsCoherent2Sol P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 u →
        (∀ ξ ≥ -1, dist (u ξ) (homDWProfile μ₀ 1 ξ) < δR) →
        ∃! ξ₀ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), (translateSol ξ₀ u 0).1 = Real.pi / 2 ∧
          ∀ ξ ≥ 0, translateSol ξ₀ u ξ = rightManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P ξ) ∧
      (melnikovShoot α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi (mergeParam p.1 p.2) = (0, 0) ↔
        p.2 = codim2SelectSO α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi p.1) := by
    filter_upwards [hmerge_tend.eventually hUL, hmerge_tend.eventually hUR,
      codim2SelectSO_eq_iff hα₀ hμ₀ hs₀ hs₀_hi] with p hL hR hiff
    exact ⟨hL, hR, hiff⟩
  rw [nhds_prod_eq] at hall
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hall
  obtain ⟨δsΩ, hδsΩ, hball⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨δ, hδ, δsΩ, hδsΩ, ?_⟩
  filter_upwards [hU] with P5 hPU sΩ hsΩ u
  dsimp only
  intro hu_sol hu_dist
  obtain ⟨hL, hR, hiff⟩ := hUV (Set.mk_mem_prod hPU (hball hsΩ))
  set P := mergeParam P5 sΩ
  have hδL_le : δ ≤ δL := (min_le_left _ _).trans (min_le_left _ _)
  have hδR_le : δ ≤ δR := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨ξL, ⟨hξL_mem, hξL_pi2, hξL_eq⟩, _⟩ :=
    hL u hu_sol (fun ξ _ ↦ (hu_dist ξ).trans_le hδL_le)
  obtain ⟨ξR, ⟨hξR_mem, hξR_pi2, hξR_eq⟩, _⟩ :=
    hR u hu_sol (fun ξ _ ↦ (hu_dist ξ).trans_le hδR_le)
  have hu_comp := (isCoherent2Sol_iff_components _ _ _ _ _ _ _ _).mp hu_sol
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun t ↦
    ((isCoherent2Sol_iff _ _ _ _ _ _ _ _).mp hu_sol t).continuousAt
  have hmono : StrictMonoOn (fun ξ ↦ (u ξ).1) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_fst.comp hu_cont).continuousOn
      fun ξ hξ ↦ by
        rw [interior_Icc] at hξ
        have hξI := Ioo_subset_Icc_self hξ
        rw [(hu_comp ξ).1.deriv]
        have hn : ‖u ξ - homDWProfile μ₀ 1 ξ‖ ≤ δ :=
          (dist_eq_norm _ _).symm.trans_le (hu_dist ξ).le
        have h1 := (norm_fst_le (u ξ - homDWProfile μ₀ 1 ξ)).trans hn
        have h2 := ((norm_fst_le _).trans (norm_snd_le (u ξ - homDWProfile μ₀ 1 ξ))).trans hn
        have hm1 : θ_mhalf ≤ (homDWProfile μ₀ 1 ξ).1 := by
          dsimp [θ_mhalf]; simp only [homDWProfile_apply]
          linarith [Real.arctan_mono (Real.exp_le_exp.mpr (by nlinarith [hξI.1] :
            1 * κ₀ * (-1 / 2) ≤ 1 * κ₀ * ξ))]
        have hm2 : (homDWProfile μ₀ 1 ξ).1 ≤ θ_phalf := by
          dsimp [θ_phalf]; simp only [homDWProfile_apply]
          linarith [Real.arctan_mono (Real.exp_le_exp.mpr (by nlinarith [hξI.2] :
            1 * κ₀ * ξ ≤ 1 * κ₀ * (1 / 2)))]
        have hδ1 : δ ≤ θ_mhalf / 2 :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        have hδ2 : δ ≤ (Real.pi - θ_phalf) / 2 :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        have hδκ : δ ≤ κ₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
        simp only [homDWProfile_apply, one_mul] at hm1 hm2
        have ha1 := abs_le.mp (by simpa [Real.norm_eq_abs] using h1)
        have ha2 := abs_le.mp (by simpa [homDWProfile_apply, Real.norm_eq_abs, κ₀] using h2)
        exact mul_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)) (by linarith)
  have hξ_eq : ξL = ξR := by
    have h1 : (u ξL).1 = Real.pi / 2 := by simpa [translateSol_apply] using hξL_pi2
    have h2 : (u ξR).1 = Real.pi / 2 := by simpa [translateSol_apply] using hξR_pi2
    exact hmono.injOn hξL_mem hξR_mem (h1.trans h2.symm)
  subst hξ_eq
  have hmatch0 : leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P 0 =
      rightManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P 0 :=
    (hξL_eq 0 le_rfl).symm.trans (hξR_eq 0 le_rfl)
  have hshoot0 : melnikovShoot α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi P = (0, 0) := by
    rw [melnikovShoot_apply, hmatch0]; simp
  have hsΩ_eq : sΩ = codim2SelectSO α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi P5 := hiff.mp hshoot0
  have hP_eq : P = codim2Param7 α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi P5 := by
    rw [codim2Param7_apply, ← hsΩ_eq]
  have htr_eq : translateSol ξL u = codim2DW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi P5 := by
    funext ξ
    rw [codim2DW_apply, ← hP_eq]
    by_cases hξ : ξ ≤ 0
    · rw [glueTraj_of_le hξ]; exact hξL_eq ξ hξ
    · rw [glueTraj_of_gt (lt_of_not_ge hξ)]; exact hξR_eq ξ (le_of_lt (lt_of_not_ge hξ))
  refine ⟨hsΩ_eq, ξL, ⟨hξL_mem, htr_eq⟩, fun ξ' ⟨hξ'_mem, htr'⟩ ↦ ?_⟩
  have hval : (u ξ').1 = (u ξL).1 := by
    have h0 := congrArg (fun f : ℝ → ℝ × ℝ × ℝ ↦ (f 0).1) (htr'.trans htr_eq.symm)
    simpa [translateSol_apply] using h0
  exact hmono.injOn hξ'_mem hξL_mem hval

/-! ### 4. Zero-Speed Derivative Formula and Exact `β = 0` Homogeneity Witness -/

/-- Zero-speed ($s_0 = 0$) first-order independence (`\eqref{eq:melnikovzerospeed}`,
`main.tex:828, 1148-1152`): when $s_0 = 0$, the first column of `melnikovMatrix` vanishes, so
$\left.\frac{\mathrm{d}}{\mathrm{d} c_p}(s^\ast, \Omega^\ast)\right|_{c_p = 0} = (0, 0)$. -/
theorem fderiv_codim2SelectSO_ccp_zero_speed {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀)
    (hs₀_zero : s0Param α₀ β₀ h₀ μ₀ = 0) :
    deriv (fun ccp ↦ codim2SelectSO α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi (ccp, α₀, β₀, h₀, μ₀)) 0 =
      (0, 0) := by
  set P5Line : ℝ → Param5 := fun ccp ↦ (ccp, α₀, β₀, h₀, μ₀)
  set g : ℝ → ℝ × ℝ := fun ccp ↦ codim2SelectSO α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi (P5Line ccp)
  have hP5_d : HasDerivAt P5Line (1, 0, 0, 0, 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk ((hasDerivAt_const (0 : ℝ) α₀).prodMk
      ((hasDerivAt_const (0 : ℝ) β₀).prodMk ((hasDerivAt_const (0 : ℝ) h₀).prodMk
        (hasDerivAt_const (0 : ℝ) μ₀))))
  have hg_cd : ContDiffAt ℝ (⊤ : ℕ∞) g 0 :=
    cdAt_comp (contDiffAt_id.prodMk (contDiffAt_const.prodMk
      (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_const))))
      (contDiffAt_codim2SelectSO hα₀ hμ₀ hs₀ hs₀_hi) rfl
  have hg_d : HasDerivAt g (deriv g 0) 0 := (hg_cd.differentiableAt (by simp)).hasDerivAt
  set γ : ℝ → Param7 := fun ccp ↦ mergeParam (P5Line ccp) (g ccp)
  have hγ_d : HasDerivAt γ (1, 0, 0, 0, 0, (deriv g 0).1, (deriv g 0).2) 0 :=
    (mergeParamCLM.hasFDerivAt.comp_hasDerivAt 0 (hP5_d.prodMk hg_d))
  have hγ0 : γ 0 = baseParam7 α₀ β₀ h₀ μ₀ := by
    change mergeParam (baseParam5 α₀ β₀ h₀ μ₀)
      (codim2SelectSO α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi (baseParam5 α₀ β₀ h₀ μ₀)) =
      baseParam7 α₀ β₀ h₀ μ₀
    rw [codim2SelectSO_baseParam5, mergeParam_baseParam5]
  have hsh_d := ((contDiffAt_melnikovShoot hα₀ hμ₀ hs₀ hs₀_hi).differentiableAt
    (by simp)).hasFDerivAt
  have hcomp_d : HasDerivAt (fun ccp ↦ melnikovShoot α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi (γ ccp))
      (fderiv ℝ (melnikovShoot α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi) (baseParam7 α₀ β₀ h₀ μ₀)
        (1, 0, 0, 0, 0, (deriv g 0).1, (deriv g 0).2)) 0 := by
    have hc := (hγ0 ▸ hsh_d).comp_hasDerivAt 0 hγ_d
    exact hc.congr_deriv (by rw [hγ0])
  have hev0 : (fun ccp ↦ melnikovShoot α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi (γ ccp)) =ᶠ[𝓝 0]
      fun _ ↦ (0, 0) :=
    hP5_d.continuousAt.eventually (melnikovShoot_codim2SelectSO_eventually hα₀ hμ₀ hs₀ hs₀_hi)
  have hzero : fderiv ℝ (melnikovShoot α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi) (baseParam7 α₀ β₀ h₀ μ₀)
      (1, 0, 0, 0, 0, (deriv g 0).1, (deriv g 0).2) = (0, 0) :=
    hcomp_d.unique ((hasDerivAt_const (0 : ℝ) ((0 : ℝ), (0 : ℝ))).congr_of_eventuallyEq hev0)
  rw [fderiv_melnikovShoot_c_s_omega hα₀ hμ₀ hs₀ hs₀_hi, hs₀_zero,
    melnikovMatrix_zero hμ₀, Prod.mk.injEq] at hzero
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, zero_mul, zero_add] at hzero
  have hκ_ne : Real.sqrt (-μ₀) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hμ₀)).ne'
  have h1α_ne : 1 + α₀ ^ 2 ≠ 0 := by positivity
  set ds := (deriv g 0).1; set dΩ := (deriv g 0).2
  have hd1 : -ds + α₀ / Real.sqrt (-μ₀) * dΩ = 0 := by
    have h := hzero.1; field_simp [hκ_ne] at h ⊢; linarith
  have hd2 : -α₀ * ds - 1 / Real.sqrt (-μ₀) * dΩ = 0 := by
    have h := hzero.2; field_simp [hκ_ne] at h ⊢; linarith
  have hds0 : ds = 0 := by
    have hcomb : -(1 + α₀ ^ 2) * ds = 0 := by
      linear_combination hd1 + α₀ * hd2
    exact (mul_eq_zero.mp hcomb).resolve_left (neg_ne_zero.mpr h1α_ne)
  have hdΩ0 : dΩ = 0 := by
    simp only [hds0, mul_zero, zero_sub, neg_eq_zero] at hd2
    exact (mul_eq_zero.mp hd2).resolve_left (one_div_ne_zero hκ_ne)
  exact Prod.ext hds0 hdΩ0

/-- Exact $\beta = 0$ homogeneity and flatness witness: when $\beta_0 = 0$, the LLGS blow-up ODE is
independent of $c_p$, so for all sufficiently small $c_p$ the implicit codimension-2 selection
remains constant at $(s_0, \Omega_0)$ and `codim2DW` coincides identically with the explicit
homogeneous domain wall `homDWProfile μ₀ 1`. -/
theorem codim2_beta_zero_exact {α₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ 0 h₀ μ₀)
    (hs₀_hi : s0Param α₀ 0 h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    ∀ᶠ ccp : ℝ in 𝓝 0,
      codim2SelectSO α₀ 0 h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi (ccp, α₀, 0, h₀, μ₀) =
        (s0Param α₀ 0 h₀ μ₀, omega0Param α₀ 0 h₀) ∧
      codim2DW α₀ 0 h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi (ccp, α₀, 0, h₀, μ₀) = homDWProfile μ₀ 1 ∧
      IsHomogeneousDomainWall α₀ 0 ccp h₀ μ₀ (s0Param α₀ 0 h₀ μ₀) (omega0Param α₀ 0 h₀)
        (codim2DW α₀ 0 h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi (ccp, α₀, 0, h₀, μ₀)) := by
  obtain ⟨δ, hδ, δsΩ, hδsΩ, huniq⟩ := codim2DW_localUnique (β₀ := 0) hα₀ hμ₀ hs₀ hs₀_hi
  set P5Line : ℝ → Param5 := fun ccp ↦ (ccp, α₀, 0, h₀, μ₀)
  have hP5_c : ContinuousAt P5Line 0 :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hhom := homDWProfile_one_isRightDomainWall (α := α₀) (β := 0) (h := h₀) hμ₀
  obtain ⟨h0sol, hmem, hbot, htop⟩ := (isRightDomainWall_iff _ _ _ _ _ _ _ _).mp hhom.1
  filter_upwards [hP5_c.eventually huniq,
    hP5_c.eventually (codim2DW_zero_theta (β₀ := 0) hα₀ hμ₀ hs₀ hs₀_hi)] with ccp hU h0
  have hsol_ccp : IsCoherent2Sol α₀ 0 ccp h₀ μ₀ (s0Param α₀ 0 h₀ μ₀) (omega0Param α₀ 0 h₀)
      (homDWProfile μ₀ 1) := by
    rw [isCoherent2Sol_iff] at h0sol ⊢
    intro ξ
    simpa [coherent2Field_apply] using h0sol ξ
  have hmem_ball : (s0Param α₀ 0 h₀ μ₀, omega0Param α₀ 0 h₀) ∈
      Metric.ball (s0Param α₀ 0 h₀ μ₀, omega0Param α₀ 0 h₀) δsΩ :=
    Metric.mem_ball_self hδsΩ
  obtain ⟨hsΩ_eq, ξ₀, ⟨_, htr_eq⟩, _⟩ :=
    hU _ hmem_ball (homDWProfile μ₀ 1) hsol_ccp (fun ξ ↦ by simpa using hδ)
  have hξ₀_zero : ξ₀ = 0 := by
    have hval := congrArg (fun f : ℝ → ℝ × ℝ × ℝ ↦ (f 0).1) htr_eq
    rw [h0, translateSol_apply, zero_add, homDWProfile_apply] at hval
    have harc : Real.arctan (Real.exp (1 * Real.sqrt (-μ₀) * ξ₀)) = Real.arctan 1 := by
      rw [Real.arctan_one]; linarith
    have hexp : Real.exp (1 * Real.sqrt (-μ₀) * ξ₀) = 1 := Real.arctan_injective harc
    have hmul : 1 * Real.sqrt (-μ₀) * ξ₀ = 0 :=
      Real.exp_injective (hexp.trans Real.exp_zero.symm)
    have hκ_ne : Real.sqrt (-μ₀) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hμ₀)).ne'
    simpa [one_mul, hκ_ne] using hmul
  have hdw_eq : codim2DW α₀ 0 h₀ μ₀ hα₀ hμ₀ hs₀ hs₀_hi (ccp, α₀, 0, h₀, μ₀) =
      homDWProfile μ₀ 1 := by
    rw [← htr_eq, hξ₀_zero]
    funext ξ; simp [translateSol_apply]
  have hrdw_ccp : IsRightDomainWall α₀ 0 ccp h₀ μ₀ (s0Param α₀ 0 h₀ μ₀) (omega0Param α₀ 0 h₀)
      (homDWProfile μ₀ 1) :=
    (isRightDomainWall_iff _ _ _ _ _ _ _ _).mpr ⟨hsol_ccp, hmem, hbot, htop⟩
  refine ⟨hsΩ_eq.symm, hdw_eq, ?_⟩
  rw [hdw_eq, isHomogeneousDomainWall_iff, isDomainWall_iff]
  exact ⟨Or.inl hrdw_ccp, fun ξ ↦ by simp [homDWProfile_apply]⟩

end Papers.arxiv_1907_07470

end
