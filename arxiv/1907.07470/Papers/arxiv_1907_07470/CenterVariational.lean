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

public import Papers.arxiv_1907_07470.CenterAsymptotics
public import Papers.arxiv_1907_07470.RightFlowAsymptotics

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Center-Case Variational Analysis and Smooth Vector-Field API (`arXiv:1907.07470`)

This module constructs the center-case family `centerSol` on the codimension-1 surface
$\Omega = \beta^- / \alpha + s^2 / 2$, proves strict negative-definiteness of the leading
binary quadratic form `centerQuadForm`, establishes the exact first-order parameter variation
`(centerVarP, centerVarQ)` at the upper center-bifurcation base point
$\eta_0 = (0, 2\sqrt{-\mu_0}/\alpha_0, h^\ast)$, and provides the calculus, ODE-comparison,
vector-field (`centerField`), and Hamiltonian (`centerH`, `centerHFactor`) regularity API used
in the cubic-remainder expansion, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1907_07470.centerParamMap`, `centerSol`, `centerQuadForm`,
  `centerHamiltonianLim`: center-case parameter embedding, glued trajectory, binary quadratic
  form, and asymptotic Hamiltonian limit.
* `Papers.arxiv_1907_07470.centerQuadForm_neg_def`: strict negative-definiteness of
  `centerQuadForm` for $\alpha > 0$, $\mu < 0$.
* `Papers.arxiv_1907_07470.fderiv_centerSol_pq_eq_centerVar`: exact identification of the
  parameter Fréchet derivative of `(centerSol ... η ξ).2` at $\eta_0$ with
  `(centerVarP, centerVarQ)` for all $\xi \ge 0$.
* `Papers.arxiv_1907_07470.dot3`, `sq3`, `sqrt_le_exp_of_hasDerivAt_le`, `taylor_zero_sq_div`,
  `centerField`, `centerHFactor`, `centerH`: reusable 3-vector, ODE-comparison, and smooth
  center-coordinate regularity helpers.
-/

public section

namespace Papers.arxiv_1907_07470

open Filter Topology MeasureTheory Set

/-! ### 1. Center-Case Parameter Map, Glued Trajectory, and Quadratic Form -/

/-- Center-case 3-parameter embedding $\eta = (c_p, s, h) \mapsto
(c_p, \alpha_0, \beta_0, h, \mu_0, s, \beta^- / \alpha_0 + s^2 / 2)$ into `Param7`. -/
noncomputable def centerParamMap (α₀ β₀ μ₀ : ℝ) (η : ℝ × ℝ × ℝ) : Param7 :=
  (η.1, α₀, β₀, η.2.2, μ₀, η.2.1, betaMinus β₀ η.1 / α₀ + η.2.1 ^ 2 / 2)

theorem centerParamMap_def :
    centerParamMap = fun (α₀ β₀ μ₀ : ℝ) (η : ℝ × ℝ × ℝ) ↦
      (η.1, α₀, β₀, η.2.2, μ₀, η.2.1, betaMinus β₀ η.1 / α₀ + η.2.1 ^ 2 / 2) := by rfl

@[simp] theorem centerParamMap_apply (α₀ β₀ μ₀ : ℝ) (η : ℝ × ℝ × ℝ) :
    centerParamMap α₀ β₀ μ₀ η =
      (η.1, α₀, β₀, η.2.2, μ₀, η.2.1, betaMinus β₀ η.1 / α₀ + η.2.1 ^ 2 / 2) := by rfl

private theorem s0Param_hUpperThreshold_val {α₀ β₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0) :
    s0Param α₀ β₀ (hUpperThreshold α₀ β₀ μ₀) μ₀ = 2 * Real.sqrt (-μ₀) / α₀ := by
  have hκ : 0 < Real.sqrt (-μ₀) := Real.sqrt_pos.mpr (neg_pos.mpr hμ₀)
  have hκ2 : Real.sqrt (-μ₀) ^ 2 = -μ₀ := Real.sq_sqrt (neg_pos.mpr hμ₀).le
  simp only [s0Param_apply, hUpperThreshold_apply]
  field_simp [hα₀.ne', hκ.ne', (by positivity : 1 + α₀ ^ 2 ≠ 0)]; nlinarith

/-- Positivity of `s0Param` at `hUpperThreshold`. -/
theorem s0Param_hUpperThreshold_pos {α₀ β₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0) :
    0 < s0Param α₀ β₀ (hUpperThreshold α₀ β₀ μ₀) μ₀ := by
  rw [s0Param_hUpperThreshold_val hα₀ hμ₀]
  have hκ : 0 < Real.sqrt (-μ₀) := Real.sqrt_pos.mpr (neg_pos.mpr hμ₀); positivity

private theorem omega0Param_hUpperThreshold_val {α₀ β₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0) :
    omega0Param α₀ β₀ (hUpperThreshold α₀ β₀ μ₀) =
      betaMinus β₀ 0 / α₀ + (2 * Real.sqrt (-μ₀) / α₀) ^ 2 / 2 := by
  have hκ2 : Real.sqrt (-μ₀) ^ 2 = -μ₀ := Real.sq_sqrt (neg_pos.mpr hμ₀).le
  simp only [omega0Param_apply, hUpperThreshold_apply, betaMinus_apply, sub_zero, div_one]
  field_simp [hα₀.ne', (by positivity : 1 + α₀ ^ 2 ≠ 0)]; nlinarith

/-- At $\eta_0 = (0, 2\sqrt{-\mu_0}/\alpha_0, h^\ast)$, `centerParamMap` reproduces
`baseParam7 α₀ β₀ h^\ast μ₀`. -/
theorem centerParamMap_base {α₀ β₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0) :
    centerParamMap α₀ β₀ μ₀ (0, 2 * Real.sqrt (-μ₀) / α₀, hUpperThreshold α₀ β₀ μ₀) =
      baseParam7 α₀ β₀ (hUpperThreshold α₀ β₀ μ₀) μ₀ := by
  simp only [centerParamMap_apply, baseParam7_apply,
    s0Param_hUpperThreshold_val hα₀ hμ₀, omega0Param_hUpperThreshold_val hα₀ hμ₀]

/-- Center-case glued trajectory on $\mathbb{R}$ obtained by joining `leftManifoldSol` on
$(-\infty, 0]$ with the smooth forward flow `rightFlowSol` on $[0, +\infty)$. -/
noncomputable def centerSol (α₀ β₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (η : ℝ × ℝ × ℝ) : ℝ → ℝ × ℝ × ℝ :=
  let P := centerParamMap α₀ β₀ μ₀ η
  let uL := leftManifoldSol α₀ β₀ (hUpperThreshold α₀ β₀ μ₀) μ₀ hα₀ hμ₀
    (s0Param_hUpperThreshold_pos hα₀ hμ₀).le P
  glueTraj uL (rightFlowSol P (uL 0))

theorem centerSol_def (α₀ β₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0) :
    centerSol α₀ β₀ μ₀ hα₀ hμ₀ = fun η ↦
      let P := centerParamMap α₀ β₀ μ₀ η
      let uL := leftManifoldSol α₀ β₀ (hUpperThreshold α₀ β₀ μ₀) μ₀ hα₀ hμ₀
        (s0Param_hUpperThreshold_pos hα₀ hμ₀).le P
      glueTraj uL (rightFlowSol P (uL 0)) := by rfl

@[simp] theorem centerSol_apply (α₀ β₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (η : ℝ × ℝ × ℝ) (ξ : ℝ) :
    centerSol α₀ β₀ μ₀ hα₀ hμ₀ η ξ =
      let P := centerParamMap α₀ β₀ μ₀ η
      let uL := leftManifoldSol α₀ β₀ (hUpperThreshold α₀ β₀ μ₀) μ₀ hα₀ hμ₀
        (s0Param_hUpperThreshold_pos hα₀ hμ₀).le P
      glueTraj uL (rightFlowSol P (uL 0)) ξ := by rfl

/-- For every $\xi \ge 0$, `centerSol` agrees with `rightFlowSol` started at `uL 0`. -/
theorem centerSol_eq_rightFlowSol_of_nonneg {α₀ β₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (η : ℝ × ℝ × ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    centerSol α₀ β₀ μ₀ hα₀ hμ₀ η ξ =
      rightFlowSol (centerParamMap α₀ β₀ μ₀ η)
        (leftManifoldSol α₀ β₀ (hUpperThreshold α₀ β₀ μ₀) μ₀ hα₀ hμ₀
          (s0Param_hUpperThreshold_pos hα₀ hμ₀).le (centerParamMap α₀ β₀ μ₀ η) 0) ξ := by
  rw [centerSol_apply]
  rcases hξ.eq_or_lt with rfl | hpos
  · simp
  · exact glueTraj_of_gt hpos

/-- At the base point $\eta_0 = (0, 2\sqrt{-\mu_0}/\alpha_0, h^\ast)$, `centerSol` equals the
explicit homogeneous domain wall `homDWProfile μ₀ 1` on all of $\mathbb{R}$. -/
theorem centerSol_base {α₀ β₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0) (ξ : ℝ) :
    centerSol α₀ β₀ μ₀ hα₀ hμ₀
      (0, 2 * Real.sqrt (-μ₀) / α₀, hUpperThreshold α₀ β₀ μ₀) ξ = homDWProfile μ₀ 1 ξ := by
  set h₀ := hUpperThreshold α₀ β₀ μ₀; set P₀ := baseParam7 α₀ β₀ h₀ μ₀
  rw [centerSol_apply, centerParamMap_base hα₀ hμ₀]
  rcases le_or_gt ξ 0 with hle | hgt
  · rw [glueTraj_of_le hle]
    exact leftManifoldSol_baseParam7 hα₀ hμ₀ (s0Param_hUpperThreshold_pos hα₀ hμ₀).le hle
  · rw [glueTraj_of_gt hgt,
      leftManifoldSol_baseParam7 hα₀ hμ₀ (s0Param_hUpperThreshold_pos hα₀ hμ₀).le le_rfl]
    have hsol : IsCoherent2Sol P₀.2.1 P₀.2.2.1 P₀.1 P₀.2.2.2.1 P₀.2.2.2.2.1
        P₀.2.2.2.2.2.1 P₀.2.2.2.2.2.2 (homDWProfile μ₀ 1) := by
      simpa only [P₀, baseParam7_apply] using
        ((isRightDomainWall_iff _ _ _ _ _ _ _ _).mp (homDWProfile_one_isRightDomainWall hμ₀).1).1
    exact rightFlowSol_eq_of_isCoherent2Sol (P := P₀) (by simp [P₀]) hsol rfl ξ

/-- Leading binary quadratic form $Q_{\mathrm{center}}(\Delta s, \Delta h)$ in the center-case
asymptotic energy expansion (`eq:second order approx`). -/
noncomputable def centerQuadForm (α μ ds dh : ℝ) : ℝ :=
  -(1 + α ^ 2) ^ 2 * (4 + α ^ 2) * Real.pi ^ 2 /
      (α ^ 3 * centerRho α ^ 2 * Real.sqrt (-μ)) * ds ^ 2 -
    2 * (1 + α ^ 2) * (2 + α ^ 2) * Real.pi ^ 2 /
      (α ^ 2 * centerRho α ^ 2 * μ) * ds * dh +
    (1 + α ^ 2) * Real.pi ^ 2 /
      (α * centerRho α ^ 2 * μ * Real.sqrt (-μ)) * dh ^ 2

theorem centerQuadForm_def :
    centerQuadForm = fun α μ ds dh : ℝ ↦
      -(1 + α ^ 2) ^ 2 * (4 + α ^ 2) * Real.pi ^ 2 /
          (α ^ 3 * centerRho α ^ 2 * Real.sqrt (-μ)) * ds ^ 2 -
        2 * (1 + α ^ 2) * (2 + α ^ 2) * Real.pi ^ 2 /
          (α ^ 2 * centerRho α ^ 2 * μ) * ds * dh +
        (1 + α ^ 2) * Real.pi ^ 2 /
          (α * centerRho α ^ 2 * μ * Real.sqrt (-μ)) * dh ^ 2 := by rfl

@[simp] theorem centerQuadForm_apply (α μ ds dh : ℝ) :
    centerQuadForm α μ ds dh =
      -(1 + α ^ 2) ^ 2 * (4 + α ^ 2) * Real.pi ^ 2 /
          (α ^ 3 * centerRho α ^ 2 * Real.sqrt (-μ)) * ds ^ 2 -
        2 * (1 + α ^ 2) * (2 + α ^ 2) * Real.pi ^ 2 /
          (α ^ 2 * centerRho α ^ 2 * μ) * ds * dh +
        (1 + α ^ 2) * Real.pi ^ 2 /
          (α * centerRho α ^ 2 * μ * Real.sqrt (-μ)) * dh ^ 2 := by rfl

/-- Strict negative-definiteness of `centerQuadForm` for $\alpha > 0$ and $\mu < 0$. -/
theorem centerQuadForm_neg_def {α μ : ℝ} (hα : 0 < α) (hμ : μ < 0) :
    ∃ c_Q > 0, ∀ ds dh : ℝ, centerQuadForm α μ ds dh ≤ -c_Q * (ds ^ 2 + dh ^ 2) := by
  set smu := Real.sqrt (-μ)
  have hsmu : 0 < smu := Real.sqrt_pos.mpr (neg_pos.mpr hμ)
  have hsmu_sq : smu ^ 2 = -μ := Real.sq_sqrt (neg_pos.mpr hμ).le
  have hrho : centerRho α ≠ 0 := centerRho_ne_zero hα
  set K : ℝ := (Real.pi / centerRho α) ^ 2 * (1 + α ^ 2) ^ 2
  have hK : 0 < K := by
    have := Real.pi_pos; have := sq_pos_of_ne_zero hrho; dsimp [K]; positivity
  set Cs : ℝ := (1 + α ^ 2) * α ^ 2 / K
  set Ch : ℝ := ((3 + α ^ 2) ^ 2 * α ^ 2 + 4) * smu ^ 2 / K
  have hCs : 0 < Cs := by dsimp [Cs]; positivity
  have hCh : 0 < Ch := by dsimp [Ch]; positivity
  refine ⟨α / (smu * (Cs + Ch)), by positivity, fun ds dh ↦ ?_⟩
  set A : ℝ := (Real.pi / centerRho α) * (-dh / (α * smu) + 2 / α ^ 2 * ds)
  set B : ℝ := (Real.pi / centerRho α) * (-dh / smu + (3 + α ^ 2) / α * ds)
  have hQ_eq : centerQuadForm α μ ds dh = -(α / smu) * (A ^ 2 + B ^ 2) := by
    rw [centerQuadForm_apply]; simp only [A, B]
    rw [show Real.sqrt (-μ) = smu from rfl, show μ = -smu ^ 2 by linarith]
    field_simp [hα.ne', hsmu.ne', hrho]; ring
  have hcomb1 : B - α * A = (Real.pi / centerRho α) * ((1 + α ^ 2) / α) * ds := by
    simp only [A, B]; field_simp [hα.ne', hsmu.ne', hrho]; ring
  have hcomb2 : (3 + α ^ 2) * α * A - 2 * B =
      -(Real.pi / centerRho α) * ((1 + α ^ 2) / smu) * dh := by
    simp only [A, B]; field_simp [hα.ne', hsmu.ne', hrho]; ring
  have hds_le : ds ^ 2 ≤ Cs * (A ^ 2 + B ^ 2) := by
    have hcs1 : (B - α * A) ^ 2 ≤ (1 + α ^ 2) * (A ^ 2 + B ^ 2) := by
      nlinarith [sq_nonneg (A + α * B)]
    rw [hcomb1] at hcs1
    have h1 : K / α ^ 2 * ds ^ 2 ≤ (1 + α ^ 2) * (A ^ 2 + B ^ 2) := by
      convert hcs1 using 1; dsimp [K]; field_simp [hα.ne', hrho]
    rw [show Cs * (A ^ 2 + B ^ 2) = (1 + α ^ 2) * (A ^ 2 + B ^ 2) / (K / α ^ 2) by
      dsimp [Cs]; field_simp [hK.ne', hα.ne']]
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hdh_le : dh ^ 2 ≤ Ch * (A ^ 2 + B ^ 2) := by
    have hcs2 : ((3 + α ^ 2) * α * A - 2 * B) ^ 2 ≤
        ((3 + α ^ 2) ^ 2 * α ^ 2 + 4) * (A ^ 2 + B ^ 2) := by
      nlinarith [sq_nonneg (2 * A + (3 + α ^ 2) * α * B)]
    rw [hcomb2] at hcs2
    have h1 : K / smu ^ 2 * dh ^ 2 ≤ ((3 + α ^ 2) ^ 2 * α ^ 2 + 4) * (A ^ 2 + B ^ 2) := by
      convert hcs2 using 1; dsimp [K]; field_simp [hsmu.ne', hrho]
    rw [show Ch * (A ^ 2 + B ^ 2) =
        ((3 + α ^ 2) ^ 2 * α ^ 2 + 4) * (A ^ 2 + B ^ 2) / (K / smu ^ 2) by
      dsimp [Ch]; field_simp [hK.ne', hsmu.ne']]
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hsum : (ds ^ 2 + dh ^ 2) / (Cs + Ch) ≤ A ^ 2 + B ^ 2 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  rw [hQ_eq]
  have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ α / smu by positivity)
  have heq : -(α / (smu * (Cs + Ch))) * (ds ^ 2 + dh ^ 2) =
      -(α / smu * ((ds ^ 2 + dh ^ 2) / (Cs + Ch))) := by
    field_simp [hsmu.ne', (by positivity : Cs + Ch ≠ 0)]
  linarith

/-- Asymptotic limit $H_{\lim}(\eta) = \lim_{\xi \to +\infty} \tilde{H}(p(\xi;\eta), q(\xi;\eta))$
of the relative south-pole Hamiltonian along `centerSol`. -/
noncomputable def centerHamiltonianLim (α₀ β₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (η : ℝ × ℝ × ℝ) : ℝ :=
  Filter.limUnder atTop (fun ξ ↦
    let P := centerParamMap α₀ β₀ μ₀ η
    let u := centerSol α₀ β₀ μ₀ hα₀ hμ₀ η
    hamiltonianPiDiff P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1
      P.2.2.2.2.2.2 (u ξ).2.1 (u ξ).2.2)

theorem centerHamiltonianLim_def (α₀ β₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0) :
    centerHamiltonianLim α₀ β₀ μ₀ hα₀ hμ₀ = fun η ↦
      Filter.limUnder atTop (fun ξ ↦
        let P := centerParamMap α₀ β₀ μ₀ η
        let u := centerSol α₀ β₀ μ₀ hα₀ hμ₀ η
        hamiltonianPiDiff P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1
          P.2.2.2.2.2.2 (u ξ).2.1 (u ξ).2.2) := by rfl

@[simp] theorem centerHamiltonianLim_apply (α₀ β₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (η : ℝ × ℝ × ℝ) :
    centerHamiltonianLim α₀ β₀ μ₀ hα₀ hμ₀ η =
      Filter.limUnder atTop (fun ξ ↦
        let P := centerParamMap α₀ β₀ μ₀ η
        let u := centerSol α₀ β₀ μ₀ hα₀ hμ₀ η
        hamiltonianPiDiff P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1
          P.2.2.2.2.2.2 (u ξ).2.1 (u ξ).2.2) := by rfl

/-! ### 2. Calculus, Schwarz Symmetry, and ODE Comparison API -/

/-- Differentiability of a partial derivative in the second variable for a $C^{n+1}$ bivariate
function. -/
theorem contDiffAt_deriv_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} {x : ℝ × ℝ} {n : ℕ} (hF : ContDiffAt ℝ ((n + 1 : ℕ) : ℕ∞) F x) :
    ContDiffAt ℝ (n : ℕ∞) (fun p : ℝ × ℝ ↦ deriv (fun t ↦ F (p.1, t)) p.2) x := by
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 x, deriv (fun t ↦ F (p.1, t)) p.2 = fderiv ℝ F p (0, 1) :=
    (hF.eventually (by simp)).mono fun p hp ↦
      ((hp.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
  exact ((ContinuousLinearMap.apply ℝ E ((0 : ℝ), (1 : ℝ))).contDiff.contDiffAt.comp x
    (hF.fderiv_right (by norm_cast))).congr_of_eventuallyEq hev

/-- Schwarz symmetry for mixed partial derivatives of a $C^2$ bivariate function at `(τ, t₀)`. -/
theorem hasDerivAt_deriv_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} {τ t₀ : ℝ} (hF : ContDiffAt ℝ (2 : ℕ) F (τ, t₀)) :
    HasDerivAt (fun τ' ↦ deriv (fun t ↦ F (τ', t)) t₀)
      (deriv (fun t ↦ deriv (fun τ' ↦ F (τ', t)) τ) t₀) τ := by
  have hfd_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (τ, t₀), HasFDerivAt F (fderiv ℝ F p) p :=
    (hF.eventually (by simp)).mono fun p hp ↦ (hp.differentiableAt (by simp)).hasFDerivAt
  have hfd2 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (τ, t₀)) (τ, t₀) :=
    ((hF.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)).hasFDerivAt
  have hsym := second_derivative_symmetric_of_eventually_of_real hfd_ev hfd2 ((1 : ℝ), (0 : ℝ))
    ((0 : ℝ), (1 : ℝ))
  have h1_eq : (fun τ' ↦ deriv (fun t ↦ F (τ', t)) t₀) =ᶠ[𝓝 τ]
      (fun τ' ↦ fderiv ℝ F (τ', t₀) (0, 1)) :=
    (((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually hfd_ev).mono
      fun τ' h ↦ (h.comp_hasDerivAt t₀ ((hasDerivAt_const t₀ τ').prodMk (hasDerivAt_id t₀))).deriv
  have h2_eq : (fun t ↦ deriv (fun τ' ↦ F (τ', t)) τ) =ᶠ[𝓝 t₀]
      (fun t ↦ fderiv ℝ F (τ, t) (1, 0)) :=
    (((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually hfd_ev).mono
      fun t h ↦ (h.comp_hasDerivAt τ ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ t))).deriv
  have hd1 := (ContinuousLinearMap.apply ℝ E ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt τ
    (hfd2.comp_hasDerivAt τ ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ t₀)))
  have hd2 := (ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt t₀
    (hfd2.comp_hasDerivAt t₀ ((hasDerivAt_const t₀ τ).prodMk (hasDerivAt_id t₀)))
  rw [(hd2.congr_of_eventuallyEq h2_eq).deriv, ContinuousLinearMap.apply_apply, ← hsym]
  exact (hd1.congr_deriv (ContinuousLinearMap.apply_apply _ _)).congr_of_eventuallyEq h1_eq

/-- Chain-rule formulas for the first three derivatives of a composition `Φ ∘ x`. -/
theorem hasDerivAt_iteratedDeriv_comp_123
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : E → F} {x : ℝ → E} {t : ℝ}
    (hΦ : ContDiffAt ℝ (3 : ℕ) Φ (x t)) (hx : ContDiffAt ℝ (3 : ℕ) x t) :
    deriv (Φ ∘ x) t = fderiv ℝ Φ (x t) (deriv x t) ∧
    iteratedDeriv 2 (Φ ∘ x) t =
      fderiv ℝ (fderiv ℝ Φ) (x t) (deriv x t) (deriv x t) +
        fderiv ℝ Φ (x t) (iteratedDeriv 2 x t) ∧
    iteratedDeriv 3 (Φ ∘ x) t =
      fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) (x t) (deriv x t) (deriv x t) (deriv x t) +
        fderiv ℝ (fderiv ℝ Φ) (x t) (iteratedDeriv 2 x t) (deriv x t) +
        fderiv ℝ (fderiv ℝ Φ) (x t) (deriv x t) (iteratedDeriv 2 x t) +
        fderiv ℝ (fderiv ℝ Φ) (x t) (deriv x t) (iteratedDeriv 2 x t) +
        fderiv ℝ Φ (x t) (iteratedDeriv 3 x t) := by
  have hx_ev := hx.eventually (by simp)
  have hΦ_ev := hx.continuousAt.eventually (hΦ.eventually (by simp))
  have h1_ev : ∀ᶠ s in 𝓝 t, deriv (Φ ∘ x) s = fderiv ℝ Φ (x s) (deriv x s) := by
    filter_upwards [hx_ev, hΦ_ev] with s hxs hΦs
    exact ((hΦs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      (hxs.differentiableAt (by simp)).hasDerivAt).deriv
  have hd_x1 : ∀ᶠ s in 𝓝 t, HasDerivAt x (deriv x s) s :=
    hx_ev.mono fun s hxs ↦ (hxs.differentiableAt (by simp)).hasDerivAt
  have hd_x2 : ∀ᶠ s in 𝓝 t, HasDerivAt (deriv x) (iteratedDeriv 2 x s) s :=
    hx_ev.mono fun s hxs ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((hxs.derivWithin (m := 2) (by norm_cast)).differentiableAt (by simp)).hasDerivAt
  have hd_x3 : HasDerivAt (iteratedDeriv 2 x) (iteratedDeriv 3 x t) t := by
    have h2eq : iteratedDeriv 2 x = deriv (deriv x) :=
      funext fun s ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [iteratedDeriv_succ (n := 2), h2eq]
    exact (((hx.derivWithin (m := 2) (by norm_cast)).derivWithin (m := 1)
      (by norm_cast)).differentiableAt (by simp)).hasDerivAt
  have h2_ev : ∀ᶠ s in 𝓝 t, iteratedDeriv 2 (Φ ∘ x) s =
      fderiv ℝ (fderiv ℝ Φ) (x s) (deriv x s) (deriv x s) +
        fderiv ℝ Φ (x s) (iteratedDeriv 2 x s) := by
    filter_upwards [h1_ev.eventually_nhds, hΦ_ev, hd_x1, hd_x2] with s h1s hΦs hx1 hx2
    have hfd2 := ((hΦs.fderiv_right (m := 2) (by norm_cast)).differentiableAt (by simp)).hasFDerivAt
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (((hfd2.comp_hasDerivAt s hx1).clm_apply hx2).congr_of_eventuallyEq h1s).deriv
  have hfd2_t := ((hΦ.fderiv_right (m := 2) (by norm_cast)).differentiableAt (by simp)).hasFDerivAt
  have hfd3_t := (((hΦ.fderiv_right (m := 2) (by norm_cast)).fderiv_right (m := 1)
    (by norm_cast)).differentiableAt (by simp)).hasFDerivAt
  have hd_t1 : HasDerivAt (fun u ↦ fderiv ℝ (fderiv ℝ Φ) (x u) (deriv x u) (deriv x u))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) (x t) (deriv x t) (deriv x t) (deriv x t) +
        fderiv ℝ (fderiv ℝ Φ) (x t) (iteratedDeriv 2 x t) (deriv x t) +
        fderiv ℝ (fderiv ℝ Φ) (x t) (deriv x t) (iteratedDeriv 2 x t)) t := by
    simpa [add_apply] using
      ((hfd3_t.comp_hasDerivAt t hd_x1.self_of_nhds).clm_apply hd_x2.self_of_nhds).clm_apply
        hd_x2.self_of_nhds
  have hd_t2 := (hfd2_t.comp_hasDerivAt t hd_x1.self_of_nhds).clm_apply hd_x3
  refine ⟨h1_ev.self_of_nhds, h2_ev.self_of_nhds, ?_⟩
  rw [iteratedDeriv_succ, ((hd_t1.add hd_t2).congr_of_eventuallyEq h2_ev).deriv]; abel

/-- Uniform $O(\|v\|)$, $O(\|v\|^2)$, and $O(\|v\|^3)$ derivative bounds along affine rays
$s \mapsto x_0 + s v$ near a $C^3$ point $x_0$. -/
theorem exists_ball_deriv3_bounds_affine
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {x₀ : E} (hg : ContDiffAt ℝ (3 : ℕ) g x₀) :
    ∃ δ > 0, ∃ M > 0, ∀ v : E, ‖v‖ < δ → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ (3 : ℕ) (fun s ↦ g (x₀ + s • v)) t ∧
      ‖deriv (fun s ↦ g (x₀ + s • v)) t‖ ≤ M * ‖v‖ ∧
      ‖iteratedDeriv 2 (fun s ↦ g (x₀ + s • v)) t‖ ≤ M * ‖v‖ ^ 2 ∧
      ‖iteratedDeriv 3 (fun s ↦ g (x₀ + s • v)) t‖ ≤ M * ‖v‖ ^ 3 := by
  have hc1 := (hg.fderiv_right (m := 2) (by norm_cast)).continuousAt
  have hc2 := ((hg.fderiv_right (m := 2) (by norm_cast)).fderiv_right (m := 1)
    (by norm_cast)).continuousAt
  have hc3 := (((hg.fderiv_right (m := 2) (by norm_cast)).fderiv_right (m := 1)
    (by norm_cast)).fderiv_right (m := 0) (by norm_cast)).continuousAt
  let M : ℝ := max (max ‖fderiv ℝ g x₀‖ ‖fderiv ℝ (fderiv ℝ g) x₀‖)
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x₀‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hb1 : ∀ᶠ y in 𝓝 x₀, ‖fderiv ℝ g y‖ < M := hc1.norm.eventually (Iio_mem_nhds (by
    dsimp [M]; linarith [le_max_left ‖fderiv ℝ g x₀‖ ‖fderiv ℝ (fderiv ℝ g) x₀‖,
      le_max_left (max ‖fderiv ℝ g x₀‖ ‖fderiv ℝ (fderiv ℝ g) x₀‖)
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x₀‖]))
  have hb2 : ∀ᶠ y in 𝓝 x₀, ‖fderiv ℝ (fderiv ℝ g) y‖ < M := hc2.norm.eventually (Iio_mem_nhds (by
    dsimp [M]; linarith [le_max_right ‖fderiv ℝ g x₀‖ ‖fderiv ℝ (fderiv ℝ g) x₀‖,
      le_max_left (max ‖fderiv ℝ g x₀‖ ‖fderiv ℝ (fderiv ℝ g) x₀‖)
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x₀‖]))
  have hb3 : ∀ᶠ y in 𝓝 x₀, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) y‖ < M :=
    hc3.norm.eventually (Iio_mem_nhds (by
      dsimp [M]; linarith [le_max_right (max ‖fderiv ℝ g x₀‖ ‖fderiv ℝ (fderiv ℝ g) x₀‖)
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x₀‖]))
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.eventually_nhds_iff.mp ((hg.eventually (by simp)).and (hb1.and (hb2.and hb3)))
  refine ⟨δ, hδ, M, hM, fun v hv t ht ↦ ?_⟩
  let γ : ℝ → E := fun s ↦ x₀ + s • v
  have hγ_mem : dist (γ t) x₀ < δ := by
    rw [dist_eq_norm, show γ t - x₀ = t • v by dsimp [γ]; abel, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans_lt hv
  obtain ⟨hgt, h1t, h2t, h3t⟩ := hball hγ_mem
  have hγ_cd : ContDiff ℝ (3 : ℕ) γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hγ1 : ∀ s, deriv γ s = v := fun s ↦ by
    simpa [γ] using (((hasDerivAt_id s).smul_const v).const_add x₀).deriv
  have hγ2 : ∀ s, iteratedDeriv 2 γ s = 0 := fun s ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hγ1, deriv_const]
  have hγ3 : iteratedDeriv 3 γ t = 0 := by
    rw [iteratedDeriv_succ, funext hγ2, deriv_const]
  obtain ⟨hd1, hd2, hd3⟩ := hasDerivAt_iteratedDeriv_comp_123 hgt hγ_cd.contDiffAt
  refine ⟨hgt.comp t hγ_cd.contDiffAt, ?_, ?_, ?_⟩
  · change ‖deriv (g ∘ γ) t‖ ≤ M * ‖v‖; rw [hd1, hγ1]
    exact (ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right h1t.le (norm_nonneg _))
  · change ‖iteratedDeriv 2 (g ∘ γ) t‖ ≤ M * ‖v‖ ^ 2
    rw [hd2, hγ1, hγ2, map_zero, add_zero]
    have h1 : ‖fderiv ℝ (fderiv ℝ g) (γ t) v v‖ ≤ ‖fderiv ℝ (fderiv ℝ g) (γ t) v‖ * ‖v‖ :=
      ContinuousLinearMap.le_opNorm _ v
    have h2 : ‖fderiv ℝ (fderiv ℝ g) (γ t) v‖ ≤ ‖fderiv ℝ (fderiv ℝ g) (γ t)‖ * ‖v‖ :=
      ContinuousLinearMap.le_opNorm _ v
    nlinarith [norm_nonneg v, h1, h2, h2t.le]
  · change ‖iteratedDeriv 3 (g ∘ γ) t‖ ≤ M * ‖v‖ ^ 3
    rw [hd3, hγ1, hγ2, hγ3]; simp only [map_zero, zero_apply, add_zero]
    have h1 : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (γ t) v v v‖ ≤
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (γ t) v v‖ * ‖v‖ :=
      ContinuousLinearMap.le_opNorm _ v
    have h2 : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (γ t) v v‖ ≤
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (γ t) v‖ * ‖v‖ :=
      ContinuousLinearMap.le_opNorm _ v
    have h3 : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (γ t) v‖ ≤
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (γ t)‖ * ‖v‖ :=
      ContinuousLinearMap.le_opNorm _ v
    have h4 : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (γ t) v v v‖ ≤
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (γ t)‖ * ‖v‖ ^ 3 := by
      have hv0 := norm_nonneg v
      calc ‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (γ t) v v v‖
          ≤ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (γ t) v v‖ * ‖v‖ := h1
        _ ≤ (‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (γ t) v‖ * ‖v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right h2 hv0
        _ ≤ ((‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (γ t)‖ * ‖v‖) * ‖v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hv0) hv0
        _ = ‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (γ t)‖ * ‖v‖ ^ 3 := by ring
    exact h4.trans (mul_le_mul_of_nonneg_right h3t.le (by positivity))

/-- Euclidean inner product on `ℝ × ℝ × ℝ`. -/
def dot3 (v w : ℝ × ℝ × ℝ) : ℝ := v.1 * w.1 + v.2.1 * w.2.1 + v.2.2 * w.2.2

/-- Unapplied equation lemma for `dot3`. -/
theorem dot3_def :
    dot3 = fun v w : ℝ × ℝ × ℝ ↦ v.1 * w.1 + v.2.1 * w.2.1 + v.2.2 * w.2.2 := by rfl

/-- Pointwise evaluation of `dot3`. -/
@[simp] theorem dot3_apply (v w : ℝ × ℝ × ℝ) :
    dot3 v w = v.1 * w.1 + v.2.1 * w.2.1 + v.2.2 * w.2.2 := by rfl

/-- Squared Euclidean norm on `ℝ × ℝ × ℝ`. -/
def sq3 (v : ℝ × ℝ × ℝ) : ℝ := v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2

/-- Unapplied equation lemma for `sq3`. -/
theorem sq3_def :
    sq3 = fun v : ℝ × ℝ × ℝ ↦ v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 := by rfl

/-- Pointwise evaluation of `sq3`. -/
@[simp] theorem sq3_apply (v : ℝ × ℝ × ℝ) :
    sq3 v = v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 := by rfl

/-- Nonnegativity of `sq3`. -/
theorem sq3_nonneg (v : ℝ × ℝ × ℝ) : 0 ≤ sq3 v := by dsimp [sq3]; positivity

/-- Cauchy–Schwarz inequality for `dot3` and `sq3`. -/
theorem dot3_le_sqrt_mul_sqrt (v w : ℝ × ℝ × ℝ) :
    dot3 v w ≤ Real.sqrt (sq3 v) * Real.sqrt (sq3 w) := by
  have hcs : dot3 v w ^ 2 ≤ sq3 v * sq3 w := by
    dsimp [dot3, sq3]
    nlinarith [sq_nonneg (v.1 * w.2.1 - v.2.1 * w.1),
      sq_nonneg (v.1 * w.2.2 - v.2.2 * w.1), sq_nonneg (v.2.1 * w.2.2 - v.2.2 * w.2.1)]
  have hrhs : (Real.sqrt (sq3 v) * Real.sqrt (sq3 w)) ^ 2 = sq3 v * sq3 w := by
    rw [mul_pow, Real.sq_sqrt (sq3_nonneg v), Real.sq_sqrt (sq3_nonneg w)]
  have habs := sq_le_sq.mp (hcs.trans_eq hrhs.symm)
  rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at habs
  exact (le_abs_self _).trans habs

/-- Product sup-norm bound by the Euclidean norm `Real.sqrt (sq3 v)`. -/
theorem norm_le_sqrt_sq3 (v : ℝ × ℝ × ℝ) : ‖v‖ ≤ Real.sqrt (sq3 v) := by
  rw [Prod.norm_def, Prod.norm_def]; simp only [Real.norm_eq_abs, max_le_iff]
  refine ⟨?_, ?_, ?_⟩ <;>
    exact (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt (by dsimp [sq3]; nlinarith))

/-- Euclidean norm `Real.sqrt (sq3 v)` bound by `2 * ‖v‖`. -/
theorem sqrt_sq3_le_two_mul_norm (v : ℝ × ℝ × ℝ) : Real.sqrt (sq3 v) ≤ 2 * ‖v‖ := by
  have h1 : v.1 ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
      (by simpa [Real.norm_eq_abs] using norm_fst_le v) 2
  have h2 : v.2.1 ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
      (by simpa [Real.norm_eq_abs] using (norm_fst_le v.2).trans (norm_snd_le v)) 2
  have h3 : v.2.2 ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
      (by simpa [Real.norm_eq_abs] using (norm_snd_le v.2).trans (norm_snd_le v)) 2
  exact (Real.sqrt_le_sqrt (by dsimp [sq3]; nlinarith)).trans_eq (Real.sqrt_sq (by positivity))

/-- Derivative of `s ↦ sq3 (v s)`. -/
theorem hasDerivAt_sq3 {v : ℝ → ℝ × ℝ × ℝ} {v' : ℝ × ℝ × ℝ} {τ : ℝ}
    (hv : HasDerivAt v v' τ) : HasDerivAt (fun s ↦ sq3 (v s)) (2 * dot3 (v τ) v') τ := by
  have h1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt τ hv
  have h2 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt τ hv
  have h3 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt τ hv
  exact (((h1.pow 2).add (h2.pow 2)).add (h3.pow 2)).congr_deriv (by dsimp [dot3]; ring)

/-- Unified linear-ODE comparison lemma for slow growth (`a < b`) and exponential decay
(`a < b < 0`). -/
theorem sqrt_le_exp_of_hasDerivAt_le {V V' : ℝ → ℝ} {T₀ a b C_g : ℝ}
    (hab : a < b) (hCg : 0 ≤ C_g) (hV_nn : ∀ τ ≥ T₀, 0 ≤ V τ)
    (hVd : ∀ τ ≥ T₀, HasDerivAt V (V' τ) τ)
    (hle : ∀ τ ≥ T₀, V' τ ≤ 2 * a * V τ + 2 * Real.sqrt (V τ) * (C_g * Real.exp (b * τ)))
    {τ : ℝ} (hτ : T₀ ≤ τ) :
    Real.sqrt (V τ) ≤
      (Real.exp (-b * T₀) * Real.sqrt (V T₀) + C_g / (b - a)) * Real.exp (b * τ) := by
  set ρ : ℝ := b - a; have hρ : 0 < ρ := sub_pos.mpr hab
  let W : ℝ → ℝ := fun s ↦ Real.exp (-2 * b * s) * V s
  let W' : ℝ → ℝ := fun s ↦ Real.exp (-2 * b * s) * (V' s - 2 * b * V s)
  have hWd : ∀ s ∈ Set.Ici T₀, HasDerivWithinAt W (W' s) (Set.Ici s) s := fun s hs ↦ by
    have hexp : HasDerivAt (fun u ↦ Real.exp (-2 * b * u)) (-2 * b * Real.exp (-2 * b * s)) s := by
      simpa [mul_comm] using (((hasDerivAt_id s).const_mul (-2 * b)).exp)
    exact ((hexp.mul (hVd s hs)).congr_deriv (by dsimp [W']; ring)).hasDerivWithinAt
  have hW_cont : ContinuousOn W (Set.Ici T₀) := fun s hs ↦
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.mul
      (hVd s hs).continuousAt).continuousWithinAt
  have hWle : ∀ s ∈ Set.Ici T₀, W' s ≤ -ρ * W s + C_g ^ 2 / ρ := fun s hs ↦ by
    have hρs := Real.sq_sqrt hρ.le; have hVs := Real.sq_sqrt (hV_nn s hs)
    have he2 : Real.exp (b * s) ^ 2 = Real.exp (2 * b * s) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hyoung : 2 * Real.sqrt (V s) * (C_g * Real.exp (b * s)) ≤
        ρ * V s + (C_g ^ 2 / ρ) * Real.exp (2 * b * s) := by
      have hsq : 0 ≤ (Real.sqrt ρ * Real.sqrt (V s) - C_g * Real.exp (b * s) / Real.sqrt ρ) ^ 2 :=
        sq_nonneg _
      have hexp' : (Real.sqrt ρ * Real.sqrt (V s) - C_g * Real.exp (b * s) / Real.sqrt ρ) ^ 2 =
          ρ * V s - 2 * Real.sqrt (V s) * (C_g * Real.exp (b * s)) +
            (C_g ^ 2 / ρ) * Real.exp (2 * b * s) := by
        rw [sub_sq, mul_pow, div_pow, mul_pow, hρs, hVs, he2]
        field_simp [(Real.sqrt_pos.mpr hρ).ne', hρ.ne']
      linarith
    have hV' : V' s - 2 * b * V s ≤ -ρ * V s + (C_g ^ 2 / ρ) * Real.exp (2 * b * s) := by
      have := hle s hs; dsimp [ρ]; linarith
    have hprod : Real.exp (-2 * b * s) * Real.exp (2 * b * s) = 1 := by
      rw [← Real.exp_add, show -2 * b * s + 2 * b * s = 0 by ring, Real.exp_zero]
    have hmul := mul_le_mul_of_nonneg_left hV' (Real.exp_pos (-2 * b * s)).le
    have hrhs_eq : Real.exp (-2 * b * s) * (-ρ * V s + C_g ^ 2 / ρ * Real.exp (2 * b * s)) =
        -ρ * W s + C_g ^ 2 / ρ := by
      dsimp [W]
      calc Real.exp (-2 * b * s) * (-ρ * V s + C_g ^ 2 / ρ * Real.exp (2 * b * s))
          = -ρ * (Real.exp (-2 * b * s) * V s) +
              C_g ^ 2 / ρ * (Real.exp (-2 * b * s) * Real.exp (2 * b * s)) := by ring
        _ = -ρ * (Real.exp (-2 * b * s) * V s) + C_g ^ 2 / ρ := by rw [hprod, mul_one]
    exact hmul.trans_eq hrhs_eq
  have hcmp := ODE.le_affine_exp_of_hasDerivWithinAt_le hρ hW_cont hWd hWle hτ
  have hexp_le1 : Real.exp (-ρ * (τ - T₀)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hW_bd : W τ ≤ W T₀ + C_g ^ 2 / ρ ^ 2 := by
    have h1 : W T₀ * Real.exp (-ρ * (τ - T₀)) ≤ W T₀ :=
      mul_le_of_le_one_right (mul_nonneg (Real.exp_pos _).le (hV_nn T₀ le_rfl)) hexp_le1
    have h2 : (C_g ^ 2 / ρ / ρ) * (1 - Real.exp (-ρ * (τ - T₀))) ≤ C_g ^ 2 / ρ ^ 2 := by
      rw [div_div, ← sq]
      exact mul_le_of_le_one_right (by positivity) (by linarith [Real.exp_pos (-ρ * (τ - T₀))])
    linarith
  have hV_bd : V τ ≤ (Real.exp (-b * T₀) * Real.sqrt (V T₀) + C_g / ρ) ^ 2 *
      Real.exp (2 * b * τ) := by
    have hmul := mul_le_mul_of_nonneg_right hW_bd (Real.exp_pos (2 * b * τ)).le
    rw [show W τ * Real.exp (2 * b * τ) = V τ by
      dsimp [W]; rw [mul_comm, ← mul_assoc, ← Real.exp_add,
        show 2 * b * τ + -2 * b * τ = 0 by ring, Real.exp_zero, one_mul]] at hmul
    have hWT : W T₀ = (Real.exp (-b * T₀) * Real.sqrt (V T₀)) ^ 2 := by
      dsimp [W]; rw [mul_pow, ← Real.exp_nat_mul, Real.sq_sqrt (hV_nn T₀ le_rfl)]; congr 2; ring
    have hcross : 0 ≤ 2 * (Real.exp (-b * T₀) * Real.sqrt (V T₀)) * (C_g / ρ) := by positivity
    exact hmul.trans (mul_le_mul_of_nonneg_right
      (by rw [hWT, add_sq, div_pow]; linarith) (Real.exp_pos _).le)
  have hrhs_sq : ((Real.exp (-b * T₀) * Real.sqrt (V T₀) + C_g / ρ) * Real.exp (b * τ)) ^ 2 =
      (Real.exp (-b * T₀) * Real.sqrt (V T₀) + C_g / ρ) ^ 2 * Real.exp (2 * b * τ) := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  exact (Real.sqrt_le_sqrt (hV_bd.trans_eq hrhs_sq.symm)).trans_eq (Real.sqrt_sq (by positivity))

/-- Exponential tail increment bound: if $|f'(s)| \le M e^{-\lambda s}$ for all $s \ge T_0$
with $\lambda > 0$, then $|f(\tau) - f(T_0)| \le (M / \lambda) e^{-\lambda T_0}$ for all
$\tau \ge T_0$. -/
theorem abs_sub_le_of_hasDerivAt_abs_le_exp {f f' : ℝ → ℝ} {T₀ M lam : ℝ}
    (hlam : 0 < lam) (hM : 0 ≤ M) (hd : ∀ s ≥ T₀, HasDerivAt f (f' s) s)
    (hbd : ∀ s ≥ T₀, |f' s| ≤ M * Real.exp (-lam * s)) {τ : ℝ} (hτ : T₀ ≤ τ) :
    |f τ - f T₀| ≤ M / lam * Real.exp (-lam * T₀) := by
  have hexp_d : ∀ s : ℝ, HasDerivAt (fun u ↦ M / lam * Real.exp (-lam * u))
      (-(M * Real.exp (-lam * s))) s := fun s ↦ by
    have h1 := ((hasDerivAt_id' s).const_mul (-lam)).exp.const_mul (M / lam)
    refine h1.congr_deriv ?_; field_simp [hlam.ne']
  have hup : f τ - f T₀ ≤ M / lam * Real.exp (-lam * T₀) := by
    let V : ℝ → ℝ := fun s ↦ f s + M / lam * Real.exp (-lam * s)
    have hVd : ∀ s ∈ Set.Ici T₀,
        HasDerivWithinAt V (f' s - M * Real.exp (-lam * s)) (Set.Ici s) s :=
      fun s hs ↦ (((hd s hs).add (hexp_d s)).congr_deriv (by ring)).hasDerivWithinAt
    have hcmp := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0)
      (fun s hs ↦ ((hd s hs).continuousAt.add (by fun_prop)).continuousWithinAt) hVd
      (fun s hs ↦ by simp only [neg_zero, zero_mul]; linarith [(abs_le.mp (hbd s hs)).2]) hτ
    have : 0 ≤ M / lam * Real.exp (-lam * τ) := by positivity
    simp only [Pi.add_apply, neg_zero, zero_mul, Real.exp_zero, mul_one] at hcmp; linarith
  have hlo : -(f τ - f T₀) ≤ M / lam * Real.exp (-lam * T₀) := by
    let V : ℝ → ℝ := fun s ↦ -f s + M / lam * Real.exp (-lam * s)
    have hVd : ∀ s ∈ Set.Ici T₀,
        HasDerivWithinAt V (-f' s - M * Real.exp (-lam * s)) (Set.Ici s) s :=
      fun s hs ↦ ((((hd s hs).neg).add (hexp_d s)).congr_deriv (by ring)).hasDerivWithinAt
    have hcmp := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0)
      (fun s hs ↦ (((hd s hs).continuousAt.neg).add (by fun_prop)).continuousWithinAt) hVd
      (fun s hs ↦ by simp only [neg_zero, zero_mul]; linarith [(abs_le.mp (hbd s hs)).1]) hτ
    have : 0 ≤ M / lam * Real.exp (-lam * τ) := by positivity
    simp only [Pi.add_apply, Pi.neg_apply, neg_zero, zero_mul, Real.exp_zero, mul_one] at hcmp
    linarith
  exact abs_le.mpr ⟨by linarith, hup⟩

/-- Second-order Taylor jet at `0` of $f(t) = -(a(t)^2 + b(t)^2) / d(t)$ when $a(0) = b(0) = 0$
and $d(0) \neq 0$. -/
theorem taylor_zero_sq_div {a b d : ℝ → ℝ}
    (ha : ContDiffAt ℝ (2 : ℕ) a 0) (hb : ContDiffAt ℝ (2 : ℕ) b 0)
    (hd : ContDiffAt ℝ (2 : ℕ) d 0) (ha0 : a 0 = 0) (hb0 : b 0 = 0) (hd0 : d 0 ≠ 0) :
    let f : ℝ → ℝ := fun t ↦ -(a t ^ 2 + b t ^ 2) / d t
    f 0 = 0 ∧ deriv f 0 = 0 ∧
      iteratedDeriv 2 f 0 = -2 / d 0 * (deriv a 0 ^ 2 + deriv b 0 ^ 2) := by
  intro f
  let N : ℝ → ℝ := fun t ↦ -(a t ^ 2 + b t ^ 2)
  have hN_d : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt N (-(2 * a t * deriv a t + 2 * b t * deriv b t)) t := by
    filter_upwards [ha.eventually (by simp), hb.eventually (by simp)] with t hat hbt
    exact ((((hat.differentiableAt (by simp)).hasDerivAt.pow 2).add
      ((hbt.differentiableAt (by simp)).hasDerivAt.pow 2)).neg).congr_deriv (by ring)
  have hf_d : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt f ((-(2 * a t * deriv a t + 2 * b t * deriv b t) * d t -
        N t * deriv d t) / d t ^ 2) t := by
    filter_upwards [hN_d, hd.eventually (by simp),
      hd.continuousAt.eventually (isOpen_ne.mem_nhds hd0)] with t hNt hdt hdne
    exact hNt.div (hdt.differentiableAt (by simp)).hasDerivAt hdne
  have ha1 := (ha.differentiableAt (by simp)).hasDerivAt
  have hb1 := (hb.differentiableAt (by simp)).hasDerivAt
  have hd1 := (hd.differentiableAt (by simp)).hasDerivAt
  have ha2 := ((ha.derivWithin (m := 1) (by norm_cast)).differentiableAt (by simp)).hasDerivAt
  have hb2 := ((hb.derivWithin (m := 1) (by norm_cast)).differentiableAt (by simp)).hasDerivAt
  have hd2 := ((hd.derivWithin (m := 1) (by norm_cast)).differentiableAt (by simp)).hasDerivAt
  have hN0 : N 0 = 0 := by simp [N, ha0, hb0]
  have hnum_d : HasDerivAt
      (fun t ↦ -(2 * a t * deriv a t + 2 * b t * deriv b t) * d t - N t * deriv d t)
      (-(2 * deriv a 0 ^ 2 + 2 * deriv b 0 ^ 2) * d 0) 0 := by
    refine (((((ha1.const_mul 2).mul ha2).add ((hb1.const_mul 2).mul hb2)).neg.mul hd1).sub
      (hN_d.self_of_nhds.mul hd2)).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, ha0, hb0, hN0]; ring
  have hq_d : HasDerivAt
      (fun t ↦ (-(2 * a t * deriv a t + 2 * b t * deriv b t) * d t - N t * deriv d t) / d t ^ 2)
      (-2 / d 0 * (deriv a 0 ^ 2 + deriv b 0 ^ 2)) 0 := by
    refine (hnum_d.div (hd1.pow 2) (pow_ne_zero 2 hd0)).congr_deriv ?_
    simp only [Pi.pow_apply, ha0, hb0, hN0]; field_simp [hd0]; ring
  refine ⟨by simp [f, ha0, hb0], by rw [hf_d.self_of_nhds.deriv]; simp [N, ha0, hb0], ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hq_d.congr_of_eventuallyEq (hf_d.mono fun t h ↦ h.deriv)).deriv

/-! ### 3. Exact First-Order Parameter Variation at $\eta_0$ (`centerVarP`, `centerVarQ`) -/

/-- Exact Fréchet derivative of `centerParamMap α₀ β₀ μ₀` at the upper center bifurcation base
point $\eta_0 = (0, 2\sqrt{-\mu_0}/\alpha_0, h^\ast)$. -/
theorem hasFDerivAt_centerParamMap {α₀ β₀ μ₀ : ℝ} (_hα₀ : 0 < α₀) (_hμ₀ : μ₀ < 0) :
    let η₀ := (0, 2 * Real.sqrt (-μ₀) / α₀, hUpperThreshold α₀ β₀ μ₀)
    let L : (ℝ × ℝ × ℝ) →L[ℝ] Param7 :=
      LinearMap.toContinuousLinearMap
        { toFun := fun Δη ↦ (Δη.1, 0, 0, Δη.2.2, 0, Δη.2.1,
            β₀ / α₀ * Δη.1 + (2 * Real.sqrt (-μ₀) / α₀) * Δη.2.1)
          map_add' := fun u v ↦ by ext <;> simp; ring
          map_smul' := fun c u ↦ by ext <;> simp; ring }
    HasFDerivAt (centerParamMap α₀ β₀ μ₀) L η₀ := by
  intro η₀ L
  have hc : HasFDerivAt (fun η : ℝ × ℝ × ℝ ↦ η.1)
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) η₀ := hasFDerivAt_fst
  have hs : HasFDerivAt (fun η : ℝ × ℝ × ℝ ↦ η.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) η₀ :=
    hasFDerivAt_fst.comp η₀ hasFDerivAt_snd
  have hh : HasFDerivAt (fun η : ℝ × ℝ × ℝ ↦ η.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) η₀ :=
    hasFDerivAt_snd.comp η₀ hasFDerivAt_snd
  have hbm : HasFDerivAt (fun η : ℝ × ℝ × ℝ ↦ betaMinus β₀ η.1 / α₀)
      ((β₀ / α₀) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) η₀ := by
    have hbm_eq : (fun η : ℝ × ℝ × ℝ ↦ betaMinus β₀ η.1 / α₀) =
        fun η ↦ β₀ / (1 - η.1) / α₀ :=
      funext fun η ↦ by rw [betaMinus_apply]
    rw [hbm_eq]
    have h1 : HasDerivAt (fun c : ℝ ↦ β₀ / (1 - c) / α₀) (β₀ / α₀) 0 := by
      have hd1 : HasDerivAt (fun c : ℝ ↦ 1 - c) (-1) 0 :=
        ((hasDerivAt_id' (0 : ℝ)).const_sub 1).congr_deriv (by ring)
      exact (((hasDerivAt_const (0 : ℝ) β₀).div hd1 (by norm_num)).div_const α₀).congr_deriv
        (by ring)
    refine (h1.hasFDerivAt.comp η₀ hc).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [mul_comm]
  have hs2 : HasFDerivAt (fun η : ℝ × ℝ × ℝ ↦ η.2.1 ^ 2 / 2)
      ((2 * Real.sqrt (-μ₀) / α₀) •
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) η₀ := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) (2 * Real.sqrt (-μ₀) / α₀)
        (2 * Real.sqrt (-μ₀) / α₀) := ((hasDerivAt_pow 2 _).div_const 2).congr_deriv (by ring)
    refine (h1.hasFDerivAt.comp η₀ hs).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [mul_comm]
  have hprod := hc.prodMk ((hasFDerivAt_const α₀ η₀).prodMk ((hasFDerivAt_const β₀ η₀).prodMk
    (hh.prodMk ((hasFDerivAt_const μ₀ η₀).prodMk (hs.prodMk (hbm.add hs2))))))
  refine hprod.congr_fderiv (ContinuousLinearMap.ext fun ⟨dcc, ds, dh⟩ ↦ ?_)
  ext <;> simp [L]

private lemma varRadius_center_eq {α₀ κ₀ : ℝ} (hα₀ : α₀ ≠ 0) (x : ℝ) :
    varRadius α₀ (2 * κ₀ / α₀) κ₀ x = (1 + Real.exp (-2 * κ₀ * x)) ^ 2 := by
  rw [varRadius_apply, mul_div_cancel₀ _ hα₀,
    show -(2 * κ₀ + 2 * κ₀) * x = ((2 : ℕ) : ℝ) * (-2 * κ₀ * x) by push_cast; ring,
    Real.exp_nat_mul, ← mul_pow]
  congr 1
  rw [add_mul, one_mul, ← Real.exp_add, show 2 * κ₀ * x + -2 * κ₀ * x = 0 by ring, Real.exp_zero,
    add_comm]

private lemma varRot_add (φ ψ : ℝ) (v : ℝ × ℝ) :
    varRot φ (varRot ψ v) = varRot (φ + ψ) v := by
  ext <;> simp only [varRot_apply]
  · linear_combination v.1 * (Real.cos_add φ ψ).symm - v.2 * (Real.sin_add φ ψ).symm
  · linear_combination v.1 * (Real.sin_add φ ψ).symm + v.2 * (Real.cos_add φ ψ).symm

private lemma varForcingPQ_center_eq {α₀ β₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (_hμ₀ : μ₀ < 0)
    (τ dcc ds dh : ℝ) :
    let κ₀ := Real.sqrt (-μ₀); let s₀ := 2 * κ₀ / α₀
    let Ω₀ := omega0Param α₀ β₀ (hUpperThreshold α₀ β₀ μ₀)
    let ΔP : Param7 := (dcc, 0, 0, dh, 0, ds, β₀ / α₀ * dcc + s₀ * ds)
    varForcingPQ α₀ β₀ s₀ Ω₀ κ₀ τ ΔP =
      (-(β₀ / α₀) * dcc - (κ₀ / α₀) * (2 + α₀ ^ 2) * ds + dh,
       (2 * β₀ * Real.exp (-2 * κ₀ * τ) / (1 + Real.exp (-2 * κ₀ * τ))) * dcc + κ₀ * ds) := by
  intro κ₀ s₀ Ω₀ ΔP
  have h1p : 0 < 1 + Real.exp (2 * κ₀ * τ) := by positivity
  have h1m : 0 < 1 + Real.exp (-2 * κ₀ * τ) := by positivity
  have hexp : Real.exp (2 * κ₀ * τ) * Real.exp (-2 * κ₀ * τ) = 1 := by
    rw [← Real.exp_add, show 2 * κ₀ * τ + -2 * κ₀ * τ = 0 by ring, Real.exp_zero]
  rw [varForcingPQ_apply]; ext
  · dsimp [ΔP, s₀]; field_simp [hα₀.ne']; ring
  · dsimp [ΔP, s₀]
    have h1c : 1 + (1 - Real.exp (2 * κ₀ * τ)) / (1 + Real.exp (2 * κ₀ * τ)) =
        2 * Real.exp (-2 * κ₀ * τ) / (1 + Real.exp (-2 * κ₀ * τ)) := by
      field_simp [h1p.ne', h1m.ne']
      rw [show -(2 * κ₀ * τ) = -2 * κ₀ * τ by ring]
      linear_combination -2 * hexp
    have hαβ : α₀ * (β₀ / α₀ * dcc + 2 * κ₀ / α₀ * ds) = β₀ * dcc + 2 * κ₀ * ds := by
      field_simp [hα₀.ne']
    linear_combination hαβ + β₀ * dcc * h1c

private lemma integrableOn_center_kernel {κ₀ ω ξ : ℝ} (hκ₀ : 0 < κ₀) :
    IntegrableOn (fun τ ↦ (1 + Real.exp (-2 * κ₀ * ξ)) ^ 2 / (1 + Real.exp (-2 * κ₀ * τ)) ^ 2 *
      Real.cos (ω * (ξ - τ))) (Set.Iic ξ) ∧
    IntegrableOn (fun τ ↦ (1 + Real.exp (-2 * κ₀ * ξ)) ^ 2 / (1 + Real.exp (-2 * κ₀ * τ)) ^ 2 *
      Real.sin (ω * (ξ - τ))) (Set.Iic ξ) ∧
    IntegrableOn (fun τ ↦ Real.exp (-2 * κ₀ * τ) * (1 + Real.exp (-2 * κ₀ * ξ)) ^ 2 /
      (1 + Real.exp (-2 * κ₀ * τ)) ^ 3 * Real.cos (ω * (ξ - τ))) (Set.Iic ξ) ∧
    IntegrableOn (fun τ ↦ Real.exp (-2 * κ₀ * τ) * (1 + Real.exp (-2 * κ₀ * ξ)) ^ 2 /
      (1 + Real.exp (-2 * κ₀ * τ)) ^ 3 * Real.sin (ω * (ξ - τ))) (Set.Iic ξ) := by
  have hint := (integrableOn_exp_mul_Iic (by positivity : 0 < 4 * κ₀) ξ).const_mul
    ((1 + Real.exp (-2 * κ₀ * ξ)) ^ 2)
  have hden : ∀ τ : ℝ, 1 / (1 + Real.exp (-2 * κ₀ * τ)) ^ 2 ≤ Real.exp (4 * κ₀ * τ) := fun τ ↦ by
    have h2 : Real.exp (-4 * κ₀ * τ) ≤ (1 + Real.exp (-2 * κ₀ * τ)) ^ 2 := by
      have := pow_le_pow_left₀ (Real.exp_pos _).le
        (by linarith : Real.exp (-2 * κ₀ * τ) ≤ 1 + Real.exp (-2 * κ₀ * τ)) 2
      rwa [← Real.exp_nat_mul, show (2 : ℕ) * (-2 * κ₀ * τ) = -4 * κ₀ * τ by ring] at this
    rw [div_le_iff₀ (by positivity)]
    have h1 : Real.exp (4 * κ₀ * τ) * Real.exp (-4 * κ₀ * τ) = 1 := by
      rw [← Real.exp_add, show 4 * κ₀ * τ + -4 * κ₀ * τ = 0 by ring, Real.exp_zero]
    nlinarith [Real.exp_pos (4 * κ₀ * τ)]
  have hmk : ∀ (w t : ℝ → ℝ), Continuous w → Continuous t →
      (∀ τ, |w τ| ≤ (1 + Real.exp (-2 * κ₀ * ξ)) ^ 2 * Real.exp (4 * κ₀ * τ)) →
      (∀ τ, |t τ| ≤ 1) → IntegrableOn (fun τ ↦ w τ * t τ) (Set.Iic ξ) := fun w t hw ht hwb htb ↦
    hint.mono' (hw.mul ht).aestronglyMeasurable (ae_of_all _ fun τ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (htb τ)).trans (hwb τ))
  have hw1 : Continuous (fun τ ↦ (1 + Real.exp (-2 * κ₀ * ξ)) ^ 2 /
      (1 + Real.exp (-2 * κ₀ * τ)) ^ 2) := by fun_prop (disch := intro τ; positivity)
  have hw2 : Continuous (fun τ ↦ Real.exp (-2 * κ₀ * τ) * (1 + Real.exp (-2 * κ₀ * ξ)) ^ 2 /
      (1 + Real.exp (-2 * κ₀ * τ)) ^ 3) := by fun_prop (disch := intro τ; positivity)
  have hb1 : ∀ τ, |(1 + Real.exp (-2 * κ₀ * ξ)) ^ 2 / (1 + Real.exp (-2 * κ₀ * τ)) ^ 2| ≤
      (1 + Real.exp (-2 * κ₀ * ξ)) ^ 2 * Real.exp (4 * κ₀ * τ) := fun τ ↦ by
    rw [abs_of_pos (by positivity), div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (hden τ) (by positivity)
  have hb2 : ∀ τ, |Real.exp (-2 * κ₀ * τ) * (1 + Real.exp (-2 * κ₀ * ξ)) ^ 2 /
      (1 + Real.exp (-2 * κ₀ * τ)) ^ 3| ≤
      (1 + Real.exp (-2 * κ₀ * ξ)) ^ 2 * Real.exp (4 * κ₀ * τ) := fun τ ↦ by
    rw [abs_of_pos (by positivity), show Real.exp (-2 * κ₀ * τ) * (1 + Real.exp (-2 * κ₀ * ξ)) ^ 2 /
      (1 + Real.exp (-2 * κ₀ * τ)) ^ 3 = (Real.exp (-2 * κ₀ * τ) / (1 + Real.exp (-2 * κ₀ * τ))) *
      ((1 + Real.exp (-2 * κ₀ * ξ)) ^ 2 * (1 / (1 + Real.exp (-2 * κ₀ * τ)) ^ 2)) by
        field_simp [(by positivity : 1 + Real.exp (-2 * κ₀ * τ) ≠ 0)]]
    exact (mul_le_of_le_one_left (by positivity)
      ((div_le_one (by positivity)).mpr (by linarith))).trans
      (mul_le_mul_of_nonneg_left (hden τ) (by positivity))
  exact ⟨hmk _ _ hw1 (by fun_prop) hb1 fun _ ↦ Real.abs_cos_le_one _,
    hmk _ _ hw1 (by fun_prop) hb1 fun _ ↦ Real.abs_sin_le_one _,
    hmk _ _ hw2 (by fun_prop) hb2 fun _ ↦ Real.abs_cos_le_one _,
    hmk _ _ hw2 (by fun_prop) hb2 fun _ ↦ Real.abs_sin_le_one _⟩

private lemma integral_centerVar_eq {α₀ β₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (ξ dcc ds dh : ℝ) :
    let κ₀ := Real.sqrt (-μ₀); let s₀ := 2 * κ₀ / α₀
    let Ω₀ := omega0Param α₀ β₀ (hUpperThreshold α₀ β₀ μ₀)
    let ΔP : Param7 := (dcc, 0, 0, dh, 0, ds, β₀ / α₀ * dcc + s₀ * ds)
    IntegrableOn (fun τ ↦ (varRadius α₀ s₀ κ₀ ξ / varRadius α₀ s₀ κ₀ τ) •
        varRot (-s₀ * (ξ - τ)) (varForcingPQ α₀ β₀ s₀ Ω₀ κ₀ τ ΔP)) (Set.Iic ξ) ∧
    (∫ τ in Set.Iic ξ, (varRadius α₀ s₀ κ₀ ξ / varRadius α₀ s₀ κ₀ τ) •
        varRot (-s₀ * (ξ - τ)) (varForcingPQ α₀ β₀ s₀ Ω₀ κ₀ τ ΔP)) =
      (centerVarP α₀ β₀ μ₀ ξ dcc ds dh, centerVarQ α₀ β₀ μ₀ ξ dcc ds dh) := by
  intro κ₀ s₀ Ω₀ ΔP
  obtain ⟨hIC, hIS, hJC, hJS⟩ := integrableOn_center_kernel (κ₀ := κ₀) (ω := -s₀) (ξ := ξ)
    (Real.sqrt_pos.mpr (neg_pos.mpr hμ₀))
  set c₁ := -(β₀ / α₀) * dcc - (κ₀ / α₀) * (2 + α₀ ^ 2) * ds + dh
  set c₂ := 2 * β₀ * dcc; set c₃ := κ₀ * ds
  have hf1 : (fun τ ↦ ((varRadius α₀ s₀ κ₀ ξ / varRadius α₀ s₀ κ₀ τ) •
      varRot (-s₀ * (ξ - τ)) (varForcingPQ α₀ β₀ s₀ Ω₀ κ₀ τ ΔP)).1) = fun τ ↦
      c₁ * ((1 + Real.exp (-2 * κ₀ * ξ)) ^ 2 / (1 + Real.exp (-2 * κ₀ * τ)) ^ 2 *
        Real.cos (-s₀ * (ξ - τ))) - c₂ * (Real.exp (-2 * κ₀ * τ) *
        (1 + Real.exp (-2 * κ₀ * ξ)) ^ 2 / (1 + Real.exp (-2 * κ₀ * τ)) ^ 3 *
        Real.sin (-s₀ * (ξ - τ))) - c₃ * ((1 + Real.exp (-2 * κ₀ * ξ)) ^ 2 /
        (1 + Real.exp (-2 * κ₀ * τ)) ^ 2 * Real.sin (-s₀ * (ξ - τ))) := funext fun τ ↦ by
    rw [varRadius_center_eq hα₀.ne', varRadius_center_eq hα₀.ne',
      varForcingPQ_center_eq hα₀ hμ₀ τ dcc ds dh]
    simp only [Prod.smul_fst, smul_eq_mul, varRot_apply]
    dsimp [c₁, c₂, c₃, κ₀]
    field_simp [(by positivity : 1 + Real.exp (-2 * Real.sqrt (-μ₀) * τ) ≠ 0)]; ring
  have hf2 : (fun τ ↦ ((varRadius α₀ s₀ κ₀ ξ / varRadius α₀ s₀ κ₀ τ) •
      varRot (-s₀ * (ξ - τ)) (varForcingPQ α₀ β₀ s₀ Ω₀ κ₀ τ ΔP)).2) = fun τ ↦
      c₁ * ((1 + Real.exp (-2 * κ₀ * ξ)) ^ 2 / (1 + Real.exp (-2 * κ₀ * τ)) ^ 2 *
        Real.sin (-s₀ * (ξ - τ))) + c₂ * (Real.exp (-2 * κ₀ * τ) *
        (1 + Real.exp (-2 * κ₀ * ξ)) ^ 2 / (1 + Real.exp (-2 * κ₀ * τ)) ^ 3 *
        Real.cos (-s₀ * (ξ - τ))) + c₃ * ((1 + Real.exp (-2 * κ₀ * ξ)) ^ 2 /
        (1 + Real.exp (-2 * κ₀ * τ)) ^ 2 * Real.cos (-s₀ * (ξ - τ))) := funext fun τ ↦ by
    rw [varRadius_center_eq hα₀.ne', varRadius_center_eq hα₀.ne',
      varForcingPQ_center_eq hα₀ hμ₀ τ dcc ds dh]
    simp only [Prod.smul_snd, smul_eq_mul, varRot_apply]
    dsimp [c₁, c₂, c₃, κ₀]
    field_simp [(by positivity : 1 + Real.exp (-2 * Real.sqrt (-μ₀) * τ) ≠ 0)]; ring
  have h12 : IntegrableOn (fun τ ↦
      c₁ * ((1 + Real.exp (-2 * κ₀ * ξ)) ^ 2 / (1 + Real.exp (-2 * κ₀ * τ)) ^ 2 *
        Real.cos (-s₀ * (ξ - τ))) - c₂ * (Real.exp (-2 * κ₀ * τ) *
        (1 + Real.exp (-2 * κ₀ * ξ)) ^ 2 / (1 + Real.exp (-2 * κ₀ * τ)) ^ 3 *
        Real.sin (-s₀ * (ξ - τ)))) (Set.Iic ξ) := (hIC.const_mul c₁).sub (hJS.const_mul c₂)
  have h12' : IntegrableOn (fun τ ↦
      c₁ * ((1 + Real.exp (-2 * κ₀ * ξ)) ^ 2 / (1 + Real.exp (-2 * κ₀ * τ)) ^ 2 *
        Real.sin (-s₀ * (ξ - τ))) + c₂ * (Real.exp (-2 * κ₀ * τ) *
        (1 + Real.exp (-2 * κ₀ * ξ)) ^ 2 / (1 + Real.exp (-2 * κ₀ * τ)) ^ 3 *
        Real.cos (-s₀ * (ξ - τ)))) (Set.Iic ξ) := (hIS.const_mul c₁).add (hJC.const_mul c₂)
  have hint : IntegrableOn (fun τ ↦ (varRadius α₀ s₀ κ₀ ξ / varRadius α₀ s₀ κ₀ τ) •
      varRot (-s₀ * (ξ - τ)) (varForcingPQ α₀ β₀ s₀ Ω₀ κ₀ τ ΔP)) (Set.Iic ξ) :=
    Integrable.prodMk (hf1 ▸ h12.sub (hIS.const_mul c₃)) (hf2 ▸ h12'.add (hIC.const_mul c₃))
  refine ⟨hint, ?_⟩; ext
  · change (ContinuousLinearMap.fst ℝ ℝ ℝ) _ = _
    rw [← ContinuousLinearMap.integral_comp_comm (ContinuousLinearMap.fst ℝ ℝ ℝ) hint]
    simp only [ContinuousLinearMap.coe_fst', hf1]
    rw [integral_sub h12 (hIS.const_mul c₃), integral_sub (hIC.const_mul c₁) (hJS.const_mul c₂),
      integral_const_mul, integral_const_mul, integral_const_mul,
      centerVarP_apply, centerIC_apply, centerIS_apply, centerJS_apply]
    dsimp [c₁, c₂, c₃, s₀, κ₀]; ring
  · change (ContinuousLinearMap.snd ℝ ℝ ℝ) _ = _
    rw [← ContinuousLinearMap.integral_comp_comm (ContinuousLinearMap.snd ℝ ℝ ℝ) hint]
    simp only [ContinuousLinearMap.coe_snd', hf2]
    rw [integral_add h12' (hIC.const_mul c₃), integral_add (hIS.const_mul c₁) (hJC.const_mul c₂),
      integral_const_mul, integral_const_mul, integral_const_mul,
      centerVarQ_apply, centerIC_apply, centerIS_apply, centerJC_apply]
    dsimp [c₁, c₂, c₃, s₀, κ₀]; ring

/-- Exact parameter Fréchet derivative of `(centerSol ... η ξ).2` at the upper bifurcation base
point $\eta_0 = (0, 2\sqrt{-\mu_0}/\alpha_0, h^\ast)$ for every $\xi \ge 0$, matching the
explicit contour-integral variation `(centerVarP, centerVarQ)`. -/
theorem fderiv_centerSol_pq_eq_centerVar {α₀ β₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    {ξ : ℝ} (hξ : 0 ≤ ξ) (dcc ds dh : ℝ) :
    fderiv ℝ (fun η ↦ (centerSol α₀ β₀ μ₀ hα₀ hμ₀ η ξ).2)
      (0, 2 * Real.sqrt (-μ₀) / α₀, hUpperThreshold α₀ β₀ μ₀) (dcc, ds, dh) =
      (centerVarP α₀ β₀ μ₀ ξ dcc ds dh, centerVarQ α₀ β₀ μ₀ ξ dcc ds dh) := by
  set h₀ := hUpperThreshold α₀ β₀ μ₀; set κ₀ := Real.sqrt (-μ₀); set s₀ := 2 * κ₀ / α₀
  set Ω₀ := omega0Param α₀ β₀ h₀; set η₀ : ℝ × ℝ × ℝ := (0, s₀, h₀)
  set Δη : ℝ × ℝ × ℝ := (dcc, ds, dh); set P₀ := baseParam7 α₀ β₀ h₀ μ₀
  set hs₀_le := (s0Param_hUpperThreshold_pos hα₀ hμ₀).le
  have hκ₀ : 0 < κ₀ := Real.sqrt_pos.mpr (neg_pos.mpr hμ₀)
  have hκ2 : κ₀ ^ 2 = -μ₀ := Real.sq_sqrt (neg_pos.mpr hμ₀).le
  have hs0_eq : s0Param α₀ β₀ h₀ μ₀ = s₀ := s0Param_hUpperThreshold_val hα₀ hμ₀
  have hPm0 : centerParamMap α₀ β₀ μ₀ η₀ = P₀ := centerParamMap_base hα₀ hμ₀
  have hL := hasFDerivAt_centerParamMap (β₀ := β₀) hα₀ hμ₀
  set ΔP : Param7 := (dcc, 0, 0, dh, 0, ds, β₀ / α₀ * dcc + s₀ * ds)
  have hP_cd : ContDiffAt ℝ (⊤ : ℕ∞) (centerParamMap α₀ β₀ μ₀) η₀ := by
    rw [centerParamMap_def]
    simp_rw [betaMinus_apply]
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun η : ℝ × ℝ × ℝ ↦ η.1) η₀ := by fun_prop
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun η : ℝ × ℝ × ℝ ↦ η.2.1) η₀ := by fun_prop
    have h3 : ContDiffAt ℝ (⊤ : ℕ∞) (fun η : ℝ × ℝ × ℝ ↦ η.2.2) η₀ := by fun_prop
    exact h1.prodMk ((contDiffAt_const (c := α₀)).prodMk ((contDiffAt_const (c := β₀)).prodMk
      (h3.prodMk ((contDiffAt_const (c := μ₀)).prodMk (h2.prodMk
        ((((contDiffAt_const (c := β₀)).div ((contDiffAt_const (c := (1 : ℝ))).sub h1)
          (by simp [η₀])).div_const α₀).add ((h2.pow 2).div_const 2)))))))
  have huL_cd : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun η ↦ leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_le (centerParamMap α₀ β₀ μ₀ η) 0) η₀ := by
    have h0 : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun P ↦ leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_le P 0) P₀ :=
      contDiffAt_leftManifoldSol hα₀ hμ₀ hs₀_le 0
    rw [← hPm0] at h0; exact h0.comp η₀ hP_cd
  have hhom_sol : IsCoherent2Sol α₀ β₀ 0 h₀ μ₀ (s0Param α₀ β₀ h₀ μ₀) (omega0Param α₀ β₀ h₀)
      (homDWProfile μ₀ 1) :=
    ((isRightDomainWall_iff _ _ _ _ _ _ _ _).mp (homDWProfile_one_isRightDomainWall hμ₀).1).1
  have hhom_solP₀ : IsCoherent2Sol P₀.2.1 P₀.2.2.1 P₀.1 P₀.2.2.2.1 P₀.2.2.2.2.1
      P₀.2.2.2.2.2.1 P₀.2.2.2.2.2.2 (homDWProfile μ₀ 1) := by
    simpa only [P₀, baseParam7_apply] using hhom_sol
  have hflow_cd : ∀ τ : ℝ, ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q : Param7 × (ℝ × ℝ × ℝ) × ℝ ↦ rightFlowSol q.1 q.2.1 q.2.2)
      (P₀, homDWProfile μ₀ 1 0, τ) := fun τ ↦
    (contDiffAt_rightFlowSol_of_hasDerivAt (P := P₀) (x₀ := homDWProfile μ₀ 1 0)
      (a := min 0 τ - 1) (b := max 0 τ + 1) (by simp [P₀]) (by linarith) (by linarith) rfl
      fun t _ ↦ (isCoherent2Sol_iff _ _ _ _ _ _ _ _).mp hhom_solP₀ t).2
  have huL0 : leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_le P₀ 0 = homDWProfile μ₀ 1 0 :=
    leftManifoldSol_baseParam7 hα₀ hμ₀ hs₀_le le_rfl
  let Φ : ℝ × ℝ → ℝ × ℝ × ℝ := fun p ↦
    let P := centerParamMap α₀ β₀ μ₀ (η₀ + p.2 • Δη)
    rightFlowSol P (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_le P 0) p.1
  have hΦ_cd : ∀ τ : ℝ, ContDiffAt ℝ (⊤ : ℕ∞) Φ (τ, 0) := fun τ ↦ by
    have hγ : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ η₀ + p.2 • Δη) (τ, 0) :=
      contDiffAt_const.add ((contDiffAt_snd (n := (⊤ : ℕ∞))).smul contDiffAt_const)
    have hγ0 : η₀ + (0 : ℝ) • Δη = η₀ := by simp
    have hpt : (centerParamMap α₀ β₀ μ₀ (η₀ + (0 : ℝ) • Δη),
        leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_le
          (centerParamMap α₀ β₀ μ₀ (η₀ + (0 : ℝ) • Δη)) 0, τ) =
        (P₀, homDWProfile μ₀ 1 0, τ) := by simp only [hγ0, hPm0, huL0]
    have h1 := (hγ0.symm ▸ hP_cd).comp (τ, 0) hγ
    have h2 := (hγ0.symm ▸ huL_cd).comp (τ, 0) hγ
    have hflow' : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun q : Param7 × (ℝ × ℝ × ℝ) × ℝ ↦ rightFlowSol q.1 q.2.1 q.2.2)
        (centerParamMap α₀ β₀ μ₀ (η₀ + (0 : ℝ) • Δη),
          leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_le
            (centerParamMap α₀ β₀ μ₀ (η₀ + (0 : ℝ) • Δη)) 0, τ) := by
      rw [hpt]; exact hflow_cd τ
    exact hflow'.comp (τ, 0) (h1.prodMk (h2.prodMk contDiffAt_fst))
  have hΦ_at0 : ∀ τ : ℝ, Φ (τ, 0) = homDWProfile μ₀ 1 τ := fun τ ↦ by
    simp only [Φ, zero_smul, add_zero, hPm0, huL0]
    exact rightFlowSol_eq_of_isCoherent2Sol (P := P₀) (by simp [P₀]) hhom_solP₀ rfl τ
  have hΦ_ode : ∀ τ ≥ 0, ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (fun τ' ↦ Φ (τ', t))
        (coherent2Field α₀ β₀ (η₀ + t • Δη).1 (η₀ + t • Δη).2.2 μ₀ (η₀ + t • Δη).2.1
          (betaMinus β₀ (η₀ + t • Δη).1 / α₀ + (η₀ + t • Δη).2.1 ^ 2 / 2) (Φ (τ, t))) τ := by
    obtain ⟨δP, hδP, δx, hδx, _, _, _, _, _, _, _, _, _, _, hdic⟩ :=
      rightFlow_center_dichotomy (h₀ := h₀) hα₀ hμ₀ (by rw [hs0_eq])
    have hγc : ContinuousAt (fun t : ℝ ↦ η₀ + t • Δη) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hγ0 : η₀ + (0 : ℝ) • Δη = η₀ := by simp
    have hP2c : ContinuousAt (fun t : ℝ ↦ centerParamMap α₀ β₀ μ₀ (η₀ + t • Δη)) 0 :=
      ContinuousAt.comp (g := centerParamMap α₀ β₀ μ₀) (by rw [hγ0]; exact hP_cd.continuousAt) hγc
    have hP_ev : ∀ᶠ t : ℝ in 𝓝 0, centerParamMap α₀ β₀ μ₀ (η₀ + t • Δη) ∈ Metric.ball P₀ δP :=
      hP2c.eventually (Metric.isOpen_ball.mem_nhds (by
        simp only [Metric.mem_ball, hγ0, hPm0, dist_self]; exact hδP))
    have hx_ev : ∀ᶠ t : ℝ in 𝓝 0,
        leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_le (centerParamMap α₀ β₀ μ₀ (η₀ + t • Δη)) 0 ∈
          Metric.ball (homDWProfile μ₀ 1 0) δx :=
      (ContinuousAt.comp
          (g := fun η ↦ leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_le (centerParamMap α₀ β₀ μ₀ η) 0)
          (by rw [hγ0]; exact huL_cd.continuousAt) hγc).eventually
        (Metric.isOpen_ball.mem_nhds (by
          simp only [Function.comp_def, Metric.mem_ball, hγ0, hPm0, huL0, dist_self]; exact hδx))
    have h0_lt : betaMinus β₀ η₀.1 / α₀ + η₀.2.1 ^ 2 / 2 <
        η₀.2.2 + μ₀ + η₀.2.1 ^ 2 / 4 * (1 - α₀ ^ 2) := by
      simp only [η₀, betaMinus_apply, sub_zero, div_one, h₀, hUpperThreshold_apply, s₀]
      have hpos : 0 < κ₀ ^ 2 / α₀ ^ 2 := by positivity
      field_simp [hα₀.ne'] at hpos ⊢; nlinarith
    have hc_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
        betaMinus β₀ (η₀ + t • Δη).1 / α₀ + (η₀ + t • Δη).2.1 ^ 2 / 2 <
          (η₀ + t • Δη).2.2 + μ₀ + (η₀ + t • Δη).2.1 ^ 2 / 4 * (1 - α₀ ^ 2) :=
      ((((hγc.snd.snd.add continuousAt_const).add
        (((hγc.snd.fst.pow 2).div_const 4).mul continuousAt_const)).sub
        hP2c.snd.snd.snd.snd.snd.snd).eventually
        (Ioi_mem_nhds (by simpa [sub_pos] using h0_lt))).mono fun _ ht ↦ sub_pos.mp ht
    intro τ hτ
    filter_upwards [hP_ev, hx_ev, hc_ev] with t hPt hxt hct
    exact ((hdic _ hPt rfl hct _ hxt).1 τ hτ).1
  let w : ℝ → ℝ × ℝ := fun τ ↦ deriv (fun t ↦ (Φ (τ, t)).2) 0
  have hw_fderiv : ∀ τ ≥ 0,
      fderiv ℝ (fun η ↦ (centerSol α₀ β₀ μ₀ hα₀ hμ₀ η τ).2) η₀ Δη = w τ := fun τ hτ ↦ by
    have h0 := hflow_cd τ; rw [← huL0, ← hPm0] at h0
    have hdiff :=
      ((h0.comp η₀ (hP_cd.prodMk (huL_cd.prodMk contDiffAt_const))).snd).differentiableAt
        (by simp)
    have hline : HasDerivAt (fun t : ℝ ↦ η₀ + t • Δη) Δη 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Δη).const_add η₀
    have hγ0 : η₀ + (0 : ℝ) • Δη = η₀ := by simp
    have hcomp := ((hγ0 ▸ hdiff.hasFDerivAt).comp_hasDerivAt 0 hline).deriv
    have heq : (fun η ↦ (centerSol α₀ β₀ μ₀ hα₀ hμ₀ η τ).2) = fun η ↦
        (rightFlowSol (centerParamMap α₀ β₀ μ₀ η)
          (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_le (centerParamMap α₀ β₀ μ₀ η) 0) τ).2 :=
      funext fun η ↦ congrArg Prod.snd (centerSol_eq_rightFlowSol_of_nonneg hα₀ hμ₀ η hτ)
    rw [heq]; simpa only [w, Φ, hγ0, Function.comp_def] using hcomp.symm
  have hw_ode : ∀ τ ≥ 0, HasDerivAt w
      ((-(α₀ * s₀ + 2 * κ₀ * ((1 - Real.exp (2 * κ₀ * τ)) / (1 + Real.exp (2 * κ₀ * τ)))) *
          (w τ).1 + s₀ * (w τ).2,
        -s₀ * (w τ).1 - (α₀ * s₀ + 2 * κ₀ * ((1 - Real.exp (2 * κ₀ * τ)) /
          (1 + Real.exp (2 * κ₀ * τ)))) * (w τ).2) +
        varForcingPQ α₀ β₀ s₀ Ω₀ κ₀ τ ΔP) τ := fun τ hτ ↦ by
    have hsw := hasDerivAt_deriv_snd (((hΦ_cd τ).snd).of_le (by simp))
    have hθ0_cos : Real.cos (2 * Real.arctan (Real.exp (κ₀ * τ))) =
        (1 - Real.exp (2 * κ₀ * τ)) / (1 + Real.exp (2 * κ₀ * τ)) := by
      rw [Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow, Real.sq_sqrt (by positivity),
        show Real.exp (κ₀ * τ) ^ 2 = Real.exp (2 * κ₀ * τ) by
          rw [← Real.exp_nat_mul]; congr 1; ring]
      field_simp [(by positivity : 1 + Real.exp (2 * κ₀ * τ) ≠ 0)]; ring
    have hev_d : (fun t ↦ deriv (fun τ' ↦ (Φ (τ', t)).2) τ) =ᶠ[𝓝 (0 : ℝ)]
        fun t ↦ (coherent2Field α₀ β₀ (η₀ + t • Δη).1 (η₀ + t • Δη).2.2 μ₀ (η₀ + t • Δη).2.1
          (betaMinus β₀ (η₀ + t • Δη).1 / α₀ + (η₀ + t • Δη).2.1 ^ 2 / 2) (Φ (τ, t))).2 :=
      (hΦ_ode τ hτ).mono fun t ht ↦
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt τ ht).deriv
    have hΦt_d := (((hΦ_cd τ).comp (0 : ℝ) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by simp)).hasDerivAt
    have hθ_d := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt 0 hΦt_d
    have hΦ2_d' : HasDerivAt (fun t ↦ (Φ (τ, t)).2) (w τ) 0 := by
      have h := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt 0 hΦt_d
      exact h.congr_deriv h.deriv.symm
    have hp_d : HasDerivAt (fun t ↦ (Φ (τ, t)).2.1) (w τ).1 0 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hΦ2_d'
    have hq_d : HasDerivAt (fun t ↦ (Φ (τ, t)).2.2) (w τ).2 0 :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hΦ2_d'
    have hγ_d : HasDerivAt (fun t : ℝ ↦ η₀ + t • Δη) Δη 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Δη).const_add η₀
    have hc_d : HasDerivAt (fun t : ℝ ↦ (η₀ + t • Δη).1) dcc 0 :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt 0 hγ_d
    have hs_d : HasDerivAt (fun t : ℝ ↦ (η₀ + t • Δη).2.1) ds 0 :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt 0 hγ_d
    have hh_d : HasDerivAt (fun t : ℝ ↦ (η₀ + t • Δη).2.2) dh 0 :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt 0 hγ_d
    have hΩ_d : HasDerivAt (fun t : ℝ ↦
        betaMinus β₀ (η₀ + t • Δη).1 / α₀ + (η₀ + t • Δη).2.1 ^ 2 / 2)
        (β₀ / α₀ * dcc + s₀ * ds) 0 := by
      have hbm : HasDerivAt (fun t : ℝ ↦ betaMinus β₀ (η₀ + t • Δη).1 / α₀) (β₀ / α₀ * dcc) 0 := by
        simp_rw [betaMinus_apply]
        refine (((hasDerivAt_const (0 : ℝ) β₀).div (hc_d.const_sub 1)
          (by simp [η₀])).div_const α₀).congr_deriv ?_
        simp only [zero_smul, add_zero, η₀]; ring
      exact (hbm.add ((hs_d.pow 2).div_const 2)).congr_deriv (by
        simp only [zero_smul, add_zero, η₀]; ring)
    have hΦ0 := hΦ_at0 τ
    have hp0 : (Φ (τ, 0)).2.1 = κ₀ := by simp [hΦ0, κ₀]
    have hq0 : (Φ (τ, 0)).2.2 = 0 := by simp [hΦ0]
    have hθ0 : (Φ (τ, 0)).1 = 2 * Real.arctan (Real.exp (κ₀ * τ)) := by simp [hΦ0, κ₀]
    have hcos_d := hθ_d.cos
    have hf2_d : HasDerivAt (fun t ↦ (η₀ + t • Δη).2.2 -
        (betaMinus β₀ (η₀ + t • Δη).1 / α₀ + (η₀ + t • Δη).2.1 ^ 2 / 2) -
        α₀ * (η₀ + t • Δη).2.1 * (Φ (τ, t)).2.1 + (η₀ + t • Δη).2.1 * (Φ (τ, t)).2.2 -
        ((Φ (τ, t)).2.1 ^ 2 - (Φ (τ, t)).2.2 ^ 2 + μ₀) * Real.cos (Φ (τ, t)).1)
        ((-(α₀ * s₀ + 2 * κ₀ * ((1 - Real.exp (2 * κ₀ * τ)) / (1 + Real.exp (2 * κ₀ * τ)))) *
            (w τ).1 + s₀ * (w τ).2) + (varForcingPQ α₀ β₀ s₀ Ω₀ κ₀ τ ΔP).1) 0 := by
      refine ((((hh_d.sub hΩ_d).sub ((hs_d.const_mul α₀).mul hp_d)).add (hs_d.mul hq_d)).sub
        ((((hp_d.pow 2).sub (hq_d.pow 2)).add_const μ₀).mul hcos_d)).congr_deriv ?_
      simp only [Function.comp_def, ContinuousLinearMap.coe_fst', Pi.sub_apply, Pi.pow_apply,
        zero_smul, add_zero, hp0, hq0, hθ0, hθ0_cos, varForcingPQ_apply, ΔP, η₀]
      rw [show κ₀ ^ 2 - 0 ^ 2 + μ₀ = 0 by linarith]; ring
    have hf3_d : HasDerivAt (fun t ↦
        α₀ * (betaMinus β₀ (η₀ + t • Δη).1 / α₀ + (η₀ + t • Δη).2.1 ^ 2 / 2) -
        β₀ / (1 + (η₀ + t • Δη).1 * Real.cos (Φ (τ, t)).1) -
        (η₀ + t • Δη).2.1 * (Φ (τ, t)).2.1 - α₀ * (η₀ + t • Δη).2.1 * (Φ (τ, t)).2.2 -
        2 * (Φ (τ, t)).2.1 * (Φ (τ, t)).2.2 * Real.cos (Φ (τ, t)).1)
        ((-s₀ * (w τ).1 - (α₀ * s₀ + 2 * κ₀ * ((1 - Real.exp (2 * κ₀ * τ)) /
            (1 + Real.exp (2 * κ₀ * τ)))) * (w τ).2) + (varForcingPQ α₀ β₀ s₀ Ω₀ κ₀ τ ΔP).2) 0 := by
      have hdiv_d := (hasDerivAt_const (0 : ℝ) β₀).div
        ((hc_d.mul hcos_d).const_add 1) (by simp [η₀])
      refine (((((hΩ_d.const_mul α₀).sub hdiv_d).sub (hs_d.mul hp_d)).sub
        ((hs_d.const_mul α₀).mul hq_d)).sub
        (((hp_d.const_mul 2).mul hq_d).mul hcos_d)).congr_deriv ?_
      simp only [Function.comp_def, ContinuousLinearMap.coe_fst', Pi.mul_apply, zero_smul, add_zero,
        hp0, hq0, hθ0, hθ0_cos, varForcingPQ_apply, ΔP, η₀]; ring
    rw [((hf2_d.prodMk hf3_d).congr_of_eventuallyEq (hev_d.mono fun t ht ↦ by
      dsimp only at ht ⊢; rw [ht, coherent2Field_apply])).deriv] at hsw
    exact hsw
  let Y : ℝ → ℝ × ℝ := fun τ ↦ (varRadius α₀ s₀ κ₀ τ)⁻¹ • varRot (s₀ * τ) (w τ)
  let G : ℝ → ℝ × ℝ := fun τ ↦
    (varRadius α₀ s₀ κ₀ τ)⁻¹ • varRot (s₀ * τ) (varForcingPQ α₀ β₀ s₀ Ω₀ κ₀ τ ΔP)
  have hY_d : ∀ τ ≥ 0, HasDerivAt Y (G τ) τ := fun τ hτ ↦ by
    have hr_pos : 0 < varRadius α₀ s₀ κ₀ τ := by rw [varRadius_apply]; positivity
    have hr_d : HasDerivAt (varRadius α₀ s₀ κ₀)
        (-(α₀ * s₀ + 2 * κ₀ * ((1 - Real.exp (2 * κ₀ * τ)) / (1 + Real.exp (2 * κ₀ * τ)))) *
          varRadius α₀ s₀ κ₀ τ) τ := by
      simp_rw [varRadius_def]
      have he1 : HasDerivAt (fun x ↦ 1 + Real.exp (2 * κ₀ * x))
          (2 * κ₀ * Real.exp (2 * κ₀ * τ)) τ := by
        simpa [mul_comm] using (((hasDerivAt_id τ).const_mul (2 * κ₀)).exp).const_add 1
      have he2 : HasDerivAt (fun x ↦ Real.exp (-(2 * κ₀ + α₀ * s₀) * x))
          (-(2 * κ₀ + α₀ * s₀) * Real.exp (-(2 * κ₀ + α₀ * s₀) * τ)) τ := by
        simpa [mul_comm] using ((hasDerivAt_id τ).const_mul (-(2 * κ₀ + α₀ * s₀))).exp
      refine ((he1.pow 2).mul he2).congr_deriv ?_
      simp only [Pi.pow_apply]
      field_simp [(by positivity : 1 + Real.exp (2 * κ₀ * τ) ≠ 0)]; ring
    have hri_d : HasDerivAt (fun x ↦ (varRadius α₀ s₀ κ₀ x)⁻¹)
        ((α₀ * s₀ + 2 * κ₀ * ((1 - Real.exp (2 * κ₀ * τ)) / (1 + Real.exp (2 * κ₀ * τ)))) *
          (varRadius α₀ s₀ κ₀ τ)⁻¹) τ := by
      refine (hr_d.inv hr_pos.ne').congr_deriv ?_
      field_simp [hr_pos.ne']
    have hw1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ (hw_ode τ hτ)
    have hw2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ (hw_ode τ hτ)
    have hc_d : HasDerivAt (fun x ↦ Real.cos (s₀ * x)) (-s₀ * Real.sin (s₀ * τ)) τ := by
      simpa [mul_comm] using ((hasDerivAt_id τ).const_mul s₀).cos
    have hs_d : HasDerivAt (fun x ↦ Real.sin (s₀ * x)) (s₀ * Real.cos (s₀ * τ)) τ := by
      simpa [mul_comm] using ((hasDerivAt_id τ).const_mul s₀).sin
    have hrot_d : HasDerivAt (fun x ↦ varRot (s₀ * x) (w x))
        ((-s₀ * (varRot (s₀ * τ) (w τ)).2, s₀ * (varRot (s₀ * τ) (w τ)).1) +
          varRot (s₀ * τ) ((-(α₀ * s₀ + 2 * κ₀ * ((1 - Real.exp (2 * κ₀ * τ)) /
              (1 + Real.exp (2 * κ₀ * τ)))) * (w τ).1 + s₀ * (w τ).2,
            -s₀ * (w τ).1 - (α₀ * s₀ + 2 * κ₀ * ((1 - Real.exp (2 * κ₀ * τ)) /
              (1 + Real.exp (2 * κ₀ * τ)))) * (w τ).2) +
            varForcingPQ α₀ β₀ s₀ Ω₀ κ₀ τ ΔP)) τ := by
      simp_rw [varRot_def]
      refine (((hc_d.mul hw1).sub (hs_d.mul hw2)).prodMk
        ((hs_d.mul hw1).add (hc_d.mul hw2))).congr_deriv ?_
      ext <;> simp only [Function.comp_def, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', Prod.fst_add, Prod.snd_add] <;> ring
    refine (hri_d.smul hrot_d).congr_deriv ?_
    ext <;> simp only [G, varRot_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] <;> ring
  have hG_cont : Continuous G := by
    have h1 : Continuous (fun τ ↦ (varRadius α₀ s₀ κ₀ τ)⁻¹) :=
      Continuous.inv₀ (by simp_rw [varRadius_def]; fun_prop)
        fun τ ↦ by rw [varRadius_apply]; positivity
    have h2 : Continuous (fun τ ↦ varForcingPQ α₀ β₀ s₀ Ω₀ κ₀ τ ΔP) := by
      have : (fun τ ↦ varForcingPQ α₀ β₀ s₀ Ω₀ κ₀ τ ΔP) = fun τ ↦
          (-(β₀ / α₀) * dcc - (κ₀ / α₀) * (2 + α₀ ^ 2) * ds + dh,
           (2 * β₀ * Real.exp (-2 * κ₀ * τ) / (1 + Real.exp (-2 * κ₀ * τ))) * dcc + κ₀ * ds) :=
        funext fun τ ↦ varForcingPQ_center_eq hα₀ hμ₀ τ dcc ds dh
      rw [this]; fun_prop (disch := intro τ; positivity)
    exact h1.smul (by simp_rw [varRot_def]; fun_prop)
  let hrotCLM : ∀ φ : ℝ, (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun φ ↦
    LinearMap.toContinuousLinearMap
      { toFun := varRot φ
        map_add' := fun u v ↦ by ext <;> simp [varRot_apply] <;> ring
        map_smul' := fun c u ↦ by ext <;> simp [varRot_apply] <;> ring }
  have hr0 : varRadius α₀ s₀ κ₀ 0 ≠ 0 :=
    (show 0 < varRadius α₀ s₀ κ₀ 0 by rw [varRadius_apply]; positivity).ne'
  have hG_int0 : IntegrableOn G (Set.Iic (0 : ℝ)) := by
    have h0 : IntegrableOn _ (Set.Iic (0 : ℝ)) :=
      (integral_centerVar_eq (β₀ := β₀) hα₀ hμ₀ 0 dcc ds dh).1
    refine IntegrableOn.congr_fun (h0.smul (varRadius α₀ s₀ κ₀ 0)⁻¹) (fun τ _ ↦ ?_)
      measurableSet_Iic
    simp only [G, Pi.smul_apply, smul_smul, zero_sub, neg_mul_neg]
    rw [div_eq_mul_inv (varRadius α₀ s₀ κ₀ 0), ← mul_assoc, inv_mul_cancel₀ hr0, one_mul]
  have hY0 : Y 0 = ∫ τ in Set.Iic (0 : ℝ), G τ := by
    have hw0_eq : w 0 = fderiv ℝ (fun P ↦ (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_le P 0).2)
        P₀ ΔP := by
      rw [← hw_fderiv 0 le_rfl, show (fun η ↦ (centerSol α₀ β₀ μ₀ hα₀ hμ₀ η 0).2) =
        (fun P ↦ (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_le P 0).2) ∘ centerParamMap α₀ β₀ μ₀ by
        funext η; simp only [centerSol_apply, glueTraj_of_le le_rfl, Function.comp_def]; rfl]
      have hL1 := (((contDiffAt_leftManifoldSol hα₀ hμ₀ hs₀_le 0).snd).differentiableAt
        (by simp)).hasFDerivAt
      change HasFDerivAt _ _ P₀ at hL1
      rw [← hPm0] at hL1; rw [(hL1.comp η₀ hL).fderiv]; rfl
    have hf0 := fderiv_leftManifoldSol_pq_apply hα₀ hμ₀ hs₀_le (le_rfl : (0 : ℝ) ≤ 0) ΔP
    rw [hs0_eq] at hf0
    have hY0_eq : (varRadius α₀ s₀ κ₀ 0 • hrotCLM 0) (∫ τ in Set.Iic (0 : ℝ), G τ) = w 0 := by
      rw [← (varRadius α₀ s₀ κ₀ 0 • hrotCLM 0).integral_comp_comm hG_int0, hw0_eq, hf0]
      refine setIntegral_congr_fun measurableSet_Iic fun τ _ ↦ ?_
      simp only [G, hrotCLM, smul_apply, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, varRot_apply]
      ext <;> simp [div_eq_mul_inv] <;> ring
    have hrot0 : ∀ v : ℝ × ℝ, varRot 0 v = v := fun v ↦ by ext <;> simp [varRot_apply]
    simpa only [Y, mul_zero, smul_apply, hrotCLM, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, hrot0, smul_smul, inv_mul_cancel₀ hr0, one_smul] using
      congrArg (fun v : ℝ × ℝ ↦ (varRadius α₀ s₀ κ₀ 0)⁻¹ • v) hY0_eq.symm
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ hτ ↦ hY_d τ (by rw [Set.uIcc_of_le hξ] at hτ; exact hτ.1))
    (hG_cont.intervalIntegrable 0 ξ)
  have hG_int_Ioc : IntegrableOn G (Set.Ioc 0 ξ) :=
    hG_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hunion := Set.Iic_union_Ioc_eq_Iic hξ
  have hYξ : Y ξ = ∫ τ in Set.Iic ξ, G τ := by
    rw [show Y ξ = Y 0 + ∫ τ in (0 : ℝ)..ξ, G τ by rw [hftc]; abel, hY0,
      intervalIntegral.integral_of_le hξ, ← hunion,
      setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hG_int0 hG_int_Ioc]
  have hrξ : varRadius α₀ s₀ κ₀ ξ ≠ 0 :=
    (show 0 < varRadius α₀ s₀ κ₀ ξ by rw [varRadius_apply]; positivity).ne'
  have hwξ_pull : w ξ = (varRadius α₀ s₀ κ₀ ξ • hrotCLM (-s₀ * ξ)) (Y ξ) := by
    simp only [Y, smul_apply, map_smul, smul_smul, inv_mul_cancel₀ hrξ, one_smul]
    simp only [hrotCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      varRot_add, neg_mul, neg_add_cancel]
    ext <;> simp [varRot_apply]
  rw [hw_fderiv ξ hξ, hwξ_pull, hYξ,
    ← (varRadius α₀ s₀ κ₀ ξ • hrotCLM (-s₀ * ξ)).integral_comp_comm
      (hunion ▸ hG_int0.union hG_int_Ioc),
    ← (integral_centerVar_eq (β₀ := β₀) hα₀ hμ₀ ξ dcc ds dh).2]
  refine setIntegral_congr_fun measurableSet_Iic fun τ _ ↦ ?_
  simp only [G, smul_apply, map_smul, smul_smul, hrotCLM, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, varRot_add]
  rw [div_eq_mul_inv (varRadius α₀ s₀ κ₀ ξ), mul_comm (varRadius α₀ s₀ κ₀ τ)⁻¹]
  congr 2; ring

/-! ### 4. Uniform Variational Bounds and Cubic-Remainder Energy Expansion -/

/-- Parameterized vector field `(θ, p, q) ↦ coherent2Field ...` evaluated on the center surface
$\Omega = \beta^{-} / \alpha_0 + s^2 / 2$. -/
noncomputable def centerField (α₀ β₀ μ₀ : ℝ) (x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    ℝ × ℝ × ℝ :=
  let P := centerParamMap α₀ β₀ μ₀ x.2
  coherent2Field P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 x.1

theorem centerField_def (α₀ β₀ μ₀ : ℝ) :
    centerField α₀ β₀ μ₀ = fun x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
      let P := centerParamMap α₀ β₀ μ₀ x.2
      coherent2Field P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 x.1 := by
  rfl

@[simp] theorem centerField_apply (α₀ β₀ μ₀ : ℝ) (x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    centerField α₀ β₀ μ₀ x =
      let P := centerParamMap α₀ β₀ μ₀ x.2
      coherent2Field P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 x.1 := by
  rfl

private lemma contDiffAt_center_parts {α₀ β₀ : ℝ} {u η : ℝ × ℝ × ℝ}
    (hccp : η.1 ∈ Set.Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ z.1.1) (u, η) ∧
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ z.1.2.1) (u, η) ∧
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ z.1.2.2) (u, η) ∧
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ z.2.1) (u, η) ∧
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ z.2.2.1) (u, η) ∧
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ z.2.2.2) (u, η) ∧
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ betaMinus β₀ z.2.1 / α₀ + z.2.2.1 ^ 2 / 2)
      (u, η) := by
  have hθ : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ z.1.1) (u, η) := by fun_prop
  have hp : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ z.1.2.1) (u, η) := by fun_prop
  have hq : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ z.1.2.2) (u, η) := by fun_prop
  have hc : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ z.2.1) (u, η) := by fun_prop
  have hs : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ z.2.2.1) (u, η) := by fun_prop
  have hh : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ z.2.2.2) (u, η) := by fun_prop
  have h1mc : 1 - η.1 ≠ 0 := by linarith [hccp.2]
  have hΩ : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ betaMinus β₀ z.2.1 / α₀ + z.2.2.1 ^ 2 / 2)
      (u, η) := by
    have hbm : (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
        betaMinus β₀ z.2.1 / α₀ + z.2.2.1 ^ 2 / 2) =
        fun z ↦ β₀ / (1 - z.2.1) / α₀ + z.2.2.1 ^ 2 / 2 :=
      funext fun z ↦ by rw [betaMinus_apply]
    rw [hbm]
    exact (((contDiffAt_const (c := β₀)).div ((contDiffAt_const (c := (1 : ℝ))).sub hc)
      h1mc).div_const α₀).add ((hs.pow 2).div_const 2)
  exact ⟨hθ, hp, hq, hc, hs, hh, hΩ⟩

/-- Smoothness (`C^∞`) of `centerField` whenever `c_+ ∈ (-1, 1)`. -/
theorem contDiffAt_centerField {α₀ β₀ μ₀ : ℝ}
    {u η : ℝ × ℝ × ℝ} (hccp : η.1 ∈ Set.Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ (⊤ : ℕ∞) (centerField α₀ β₀ μ₀) (u, η) := by
  obtain ⟨hθ, hp, hq, hc, hs, hh, hΩ⟩ := contDiffAt_center_parts (α₀ := α₀) (β₀ := β₀) hccp
  have hcos := Real.contDiff_cos.contDiffAt.comp (u, η) hθ
  have hsin := Real.contDiff_sin.contDiffAt.comp (u, η) hθ
  have hdiv := (contDiffAt_const (c := β₀)).div
    ((contDiffAt_const (c := (1 : ℝ))).add (hc.mul hcos))
    (one_add_ccp_mul_cos_pos hccp u.1).ne'
  rw [centerField_def]; simp_rw [centerParamMap_apply, coherent2Field_apply]
  exact (hsin.mul hp).prodMk
    (((((hh.sub hΩ).sub (((contDiffAt_const (c := α₀)).mul hs).mul hp)).add (hs.mul hq)).sub
      ((((hp.pow 2).sub (hq.pow 2)).add (contDiffAt_const (c := μ₀))).mul hcos)).prodMk
    ((((((contDiffAt_const (c := α₀)).mul hΩ).sub hdiv).sub (hs.mul hp)).sub
      (((contDiffAt_const (c := α₀)).mul hs).mul hq)).sub
        ((((contDiffAt_const (c := (2 : ℝ))).mul hp).mul hq).mul hcos)))

/-- Explicit Jacobian action of `centerField` along a state perturbation `(v, 0)`. -/
theorem fderiv_centerField_u {α₀ β₀ μ₀ : ℝ} {u η v : ℝ × ℝ × ℝ}
    (hccp : η.1 ∈ Set.Ioo (-1 : ℝ) 1) :
    fderiv ℝ (centerField α₀ β₀ μ₀) (u, η) (v, 0) =
      (Real.cos u.1 * u.2.1 * v.1 + Real.sin u.1 * v.2.1,
       (u.2.1 ^ 2 - u.2.2 ^ 2 + μ₀) * Real.sin u.1 * v.1 +
         (-(α₀ * η.2.1) - 2 * u.2.1 * Real.cos u.1) * v.2.1 +
         (η.2.1 + 2 * u.2.2 * Real.cos u.1) * v.2.2,
       (-β₀ * η.1 * Real.sin u.1 / (1 + η.1 * Real.cos u.1) ^ 2 +
         2 * u.2.1 * u.2.2 * Real.sin u.1) * v.1 +
         (-η.2.1 - 2 * u.2.2 * Real.cos u.1) * v.2.1 +
         (-(α₀ * η.2.1) - 2 * u.2.1 * Real.cos u.1) * v.2.2) := by
  have hline : HasDerivAt (fun t : ℝ ↦ (u + t • v, η)) (v, 0) 0 :=
    (show HasDerivAt (fun t : ℝ ↦ u + t • v) v 0 by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u).prodMk
        (hasDerivAt_const 0 η)
  have hθ : HasDerivAt (fun t : ℝ ↦ (u + t • v).1) v.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add u.1
  have hp : HasDerivAt (fun t : ℝ ↦ (u + t • v).2.1) v.2.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.1).const_add u.2.1
  have hq : HasDerivAt (fun t : ℝ ↦ (u + t • v).2.2) v.2.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.2).const_add u.2.2
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (u + t • v).1) (-Real.sin u.1 * v.1) 0 :=
    hθ.cos.congr_deriv (by simp)
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (u + t • v).1) (Real.cos u.1 * v.1) 0 :=
    hθ.sin.congr_deriv (by simp)
  set Ω := betaMinus β₀ η.1 / α₀ + η.2.1 ^ 2 / 2
  have hden_ne : 1 + η.1 * Real.cos u.1 ≠ 0 := (one_add_ccp_mul_cos_pos hccp u.1).ne'
  have hc1 := hsin.mul hp
  have hc2 := (((hasDerivAt_const (0 : ℝ) (η.2.2 - Ω)).sub (hp.const_mul (α₀ * η.2.1))).add
    (hq.const_mul η.2.1)).sub ((((hp.pow 2).sub (hq.pow 2)).add_const μ₀).mul hcos)
  have hc3 := ((((hasDerivAt_const (0 : ℝ) (α₀ * Ω)).sub
    ((hasDerivAt_const (0 : ℝ) β₀).div ((hcos.const_mul η.1).const_add 1)
      (by simpa using hden_ne))).sub
    (hp.const_mul η.2.1)).sub (hq.const_mul (α₀ * η.2.1))).sub
    (((hp.const_mul 2).mul hq).mul hcos)
  have hcomp_d : HasDerivAt (fun t : ℝ ↦ centerField α₀ β₀ μ₀ (u + t • v, η))
      (Real.cos u.1 * u.2.1 * v.1 + Real.sin u.1 * v.2.1,
       (u.2.1 ^ 2 - u.2.2 ^ 2 + μ₀) * Real.sin u.1 * v.1 +
         (-(α₀ * η.2.1) - 2 * u.2.1 * Real.cos u.1) * v.2.1 +
         (η.2.1 + 2 * u.2.2 * Real.cos u.1) * v.2.2,
       (-β₀ * η.1 * Real.sin u.1 / (1 + η.1 * Real.cos u.1) ^ 2 +
         2 * u.2.1 * u.2.2 * Real.sin u.1) * v.1 +
         (-η.2.1 - 2 * u.2.2 * Real.cos u.1) * v.2.1 +
         (-(α₀ * η.2.1) - 2 * u.2.1 * Real.cos u.1) * v.2.2) 0 := by
    refine ((hc1.prodMk (hc2.prodMk hc3)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · simp only [centerField_apply, centerParamMap_apply, coherent2Field_apply, Ω,
        Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
    · ext <;> simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, zero_smul, add_zero]
      · ring
      · ring
      · field_simp [hden_ne]; ring
  have hcomp1 := (((contDiffAt_centerField (α₀ := α₀) (β₀ := β₀) (μ₀ := μ₀) (u := u)
    hccp).differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt_of_eq 0 hline (by simp)
  exact hcomp1.unique hcomp_d

/-- Quadratic one-sided growth bound on `dot3 v (D_u centerField (u, η) v)` near the
homogeneous domain wall where `cos θ * p ≤ 0`. -/
theorem dot3_fderiv_centerField_u_le {α₀ β₀ μ₀ ε : ℝ} {u η v : ℝ × ℝ × ℝ}
    (hccp : η.1 ∈ Set.Ioo (-1 : ℝ) 1) (hcos_p : Real.cos u.1 * u.2.1 ≤ 0)
    (hdiag : |-(α₀ * η.2.1) - 2 * u.2.1 * Real.cos u.1| ≤ ε / 2)
    (hcross : |Real.sin u.1| * (|1 + u.2.1 ^ 2 - u.2.2 ^ 2 + μ₀| +
      |-β₀ * η.1 / (1 + η.1 * Real.cos u.1) ^ 2 + 2 * u.2.1 * u.2.2|) ≤ ε / 2) :
    dot3 v (fderiv ℝ (centerField α₀ β₀ μ₀) (u, η) (v, 0)) ≤ ε * sq3 v := by
  rw [fderiv_centerField_u hccp]
  suffices (Real.cos u.1 * u.2.1) * v.1 ^ 2 +
      (-(α₀ * η.2.1) - 2 * u.2.1 * Real.cos u.1) * (v.2.1 ^ 2 + v.2.2 ^ 2) +
      Real.sin u.1 * (1 + u.2.1 ^ 2 - u.2.2 ^ 2 + μ₀) * (v.1 * v.2.1) +
      Real.sin u.1 * (-β₀ * η.1 / (1 + η.1 * Real.cos u.1) ^ 2 + 2 * u.2.1 * u.2.2) *
        (v.1 * v.2.2) ≤ ε * sq3 v by
    convert this using 1; simp only [dot3_apply]; ring
  have h1 : (Real.cos u.1 * u.2.1) * v.1 ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hcos_p (sq_nonneg _)
  have h2 : (-(α₀ * η.2.1) - 2 * u.2.1 * Real.cos u.1) * (v.2.1 ^ 2 + v.2.2 ^ 2) ≤
      (ε / 2) * sq3 v :=
    (mul_le_mul_of_nonneg_right (abs_le.mp hdiag).2 (by positivity)).trans
      (mul_le_mul_of_nonneg_left (by simp only [sq3_apply]; linarith [sq_nonneg v.1])
        ((abs_nonneg _).trans hdiag))
  have hv12 : |v.1 * v.2.1| ≤ sq3 v := by
    rw [abs_mul, sq3_apply]
    nlinarith [sq_nonneg (|v.1| - |v.2.1|), sq_abs v.1, sq_abs v.2.1, sq_nonneg v.2.2]
  have hv13 : |v.1 * v.2.2| ≤ sq3 v := by
    rw [abs_mul, sq3_apply]
    nlinarith [sq_nonneg (|v.1| - |v.2.2|), sq_abs v.1, sq_abs v.2.2, sq_nonneg v.2.1]
  have ha := le_abs_self (Real.sin u.1 * (1 + u.2.1 ^ 2 - u.2.2 ^ 2 + μ₀) * (v.1 * v.2.1))
  have hb := le_abs_self (Real.sin u.1 * (-β₀ * η.1 / (1 + η.1 * Real.cos u.1) ^ 2 +
    2 * u.2.1 * u.2.2) * (v.1 * v.2.2))
  rw [abs_mul, abs_mul] at ha hb
  have ha' := mul_le_mul_of_nonneg_left hv12
    (mul_nonneg (abs_nonneg (Real.sin u.1)) (abs_nonneg (1 + u.2.1 ^ 2 - u.2.2 ^ 2 + μ₀)))
  have hb' := mul_le_mul_of_nonneg_left hv13
    (mul_nonneg (abs_nonneg (Real.sin u.1))
      (abs_nonneg (-β₀ * η.1 / (1 + η.1 * Real.cos u.1) ^ 2 + 2 * u.2.1 * u.2.2)))
  nlinarith [mul_le_mul_of_nonneg_right hcross (sq3_nonneg v)]

/-- Smooth factor multiplying `1 + cos θ` in the derivative of `hamiltonianPiDiff` along
center-surface `(eq:coherent2)` trajectories. -/
noncomputable def centerHFactor (α₀ β₀ μ₀ : ℝ) (x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) : ℝ :=
  let θ := x.1.1; let p := x.1.2.1; let q := x.1.2.2
  let ccp := x.2.1; let s := x.2.2.1; let h := x.2.2.2
  let Ω := betaMinus β₀ ccp / α₀ + s ^ 2 / 2
  let r2 := h + μ₀ + s ^ 2 / 4 * (1 - α₀ ^ 2) - Ω
  let dHp := 2 * (p - α₀ * s / 2) / (q - s / 2)
  let dHq := (-(p - α₀ * s / 2) ^ 2 + (q - s / 2) ^ 2 - r2) / (q - s / 2) ^ 2
  dHp * (-(p ^ 2 - q ^ 2 + μ₀)) +
    dHq * (β₀ * ccp / ((1 + ccp * Real.cos θ) * (1 - ccp)) - 2 * p * q)

theorem centerHFactor_def (α₀ β₀ μ₀ : ℝ) :
    centerHFactor α₀ β₀ μ₀ = fun x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
      let θ := x.1.1; let p := x.1.2.1; let q := x.1.2.2
      let ccp := x.2.1; let s := x.2.2.1; let h := x.2.2.2
      let Ω := betaMinus β₀ ccp / α₀ + s ^ 2 / 2
      let r2 := h + μ₀ + s ^ 2 / 4 * (1 - α₀ ^ 2) - Ω
      let dHp := 2 * (p - α₀ * s / 2) / (q - s / 2)
      let dHq := (-(p - α₀ * s / 2) ^ 2 + (q - s / 2) ^ 2 - r2) / (q - s / 2) ^ 2
      dHp * (-(p ^ 2 - q ^ 2 + μ₀)) +
        dHq * (β₀ * ccp / ((1 + ccp * Real.cos θ) * (1 - ccp)) - 2 * p * q) := by rfl

@[simp] theorem centerHFactor_apply (α₀ β₀ μ₀ : ℝ) (x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    centerHFactor α₀ β₀ μ₀ x =
      let θ := x.1.1; let p := x.1.2.1; let q := x.1.2.2
      let ccp := x.2.1; let s := x.2.2.1; let h := x.2.2.2
      let Ω := betaMinus β₀ ccp / α₀ + s ^ 2 / 2
      let r2 := h + μ₀ + s ^ 2 / 4 * (1 - α₀ ^ 2) - Ω
      let dHp := 2 * (p - α₀ * s / 2) / (q - s / 2)
      let dHq := (-(p - α₀ * s / 2) ^ 2 + (q - s / 2) ^ 2 - r2) / (q - s / 2) ^ 2
      dHp * (-(p ^ 2 - q ^ 2 + μ₀)) +
        dHq * (β₀ * ccp / ((1 + ccp * Real.cos θ) * (1 - ccp)) - 2 * p * q) := by rfl

/-- Smoothness (`C^∞`) of `centerHFactor` whenever `c_+ ∈ (-1, 1)` and `q ≠ s / 2`. -/
theorem contDiffAt_centerHFactor {α₀ β₀ μ₀ : ℝ}
    {u η : ℝ × ℝ × ℝ} (hccp : η.1 ∈ Set.Ioo (-1 : ℝ) 1) (hq : u.2.2 ≠ η.2.1 / 2) :
    ContDiffAt ℝ (⊤ : ℕ∞) (centerHFactor α₀ β₀ μ₀) (u, η) := by
  obtain ⟨hθ, hp, hq', hc, hs, hh, hΩ⟩ := contDiffAt_center_parts (α₀ := α₀) (β₀ := β₀) hccp
  have h1mc : 1 - η.1 ≠ 0 := by linarith [hccp.2]
  have hqne : u.2.2 - η.2.1 / 2 ≠ 0 := sub_ne_zero.mpr hq
  have hr2 := ((hh.add (contDiffAt_const (c := μ₀))).add
    (((hs.pow 2).div_const 4).mul (contDiffAt_const (c := 1 - α₀ ^ 2)))).sub hΩ
  have hden := hq'.sub (hs.div_const 2)
  have hdp := ((contDiffAt_const (c := (2 : ℝ))).mul
    (hp.sub (((contDiffAt_const (c := α₀)).mul hs).div_const 2))).div hden hqne
  have hdq := (((((hp.sub (((contDiffAt_const (c := α₀)).mul hs).div_const 2)).pow 2).neg).add
    (hden.pow 2)).sub hr2).div (hden.pow 2) (pow_ne_zero 2 hqne)
  have hcos := Real.contDiff_cos.contDiffAt.comp (u, η) hθ
  have hfrac := ((contDiffAt_const (c := β₀)).mul hc).div
    (((contDiffAt_const (c := (1 : ℝ))).add (hc.mul hcos)).mul
      ((contDiffAt_const (c := (1 : ℝ))).sub hc))
    (mul_ne_zero (one_add_ccp_mul_cos_pos hccp u.1).ne' h1mc)
  rw [centerHFactor_def]
  exact (hdp.mul (((hp.pow 2).sub (hq'.pow 2)).add (contDiffAt_const (c := μ₀))).neg).add
    (hdq.mul (hfrac.sub (((contDiffAt_const (c := (2 : ℝ))).mul hp).mul hq')))

/-- Center-surface Hamiltonian difference `hamiltonianPiDiff` evaluated as a function of
`(u, η)`. -/
noncomputable def centerH (α₀ β₀ μ₀ : ℝ) (x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) : ℝ :=
  let P := centerParamMap α₀ β₀ μ₀ x.2
  hamiltonianPiDiff P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1
    P.2.2.2.2.2.2 x.1.2.1 x.1.2.2

theorem centerH_def (α₀ β₀ μ₀ : ℝ) :
    centerH α₀ β₀ μ₀ = fun x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
      let P := centerParamMap α₀ β₀ μ₀ x.2
      hamiltonianPiDiff P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1
        P.2.2.2.2.2.2 x.1.2.1 x.1.2.2 := by rfl

@[simp] theorem centerH_apply (α₀ β₀ μ₀ : ℝ) (x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    centerH α₀ β₀ μ₀ x =
      let P := centerParamMap α₀ β₀ μ₀ x.2
      hamiltonianPiDiff P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1
        P.2.2.2.2.2.2 x.1.2.1 x.1.2.2 := by rfl

/-- Smoothness (`C^∞`) of `centerH` near any point with `c_+ ∈ (-1, 1)`, `q ≠ s / 2`, and
strictly positive center discriminant `R_-^2 > 0`. -/
theorem contDiffAt_centerH {α₀ β₀ μ₀ : ℝ} (hα₀ : 0 < α₀) {u η : ℝ × ℝ × ℝ}
    (hccp : η.1 ∈ Set.Ioo (-1 : ℝ) 1) (hq : u.2.2 ≠ η.2.1 / 2)
    (hcenter : betaMinus β₀ η.1 / α₀ + η.2.1 ^ 2 / 2 <
      η.2.2 + μ₀ + η.2.1 ^ 2 / 4 * (1 - α₀ ^ 2)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (centerH α₀ β₀ μ₀) (u, η) := by
  obtain ⟨_, hp, hq', _, hs, hh, hΩ⟩ :=
    contDiffAt_center_parts (α₀ := α₀) (β₀ := β₀) (u := u) hccp
  have hr2 := ((hh.add (contDiffAt_const (c := μ₀))).add
    (((hs.pow 2).div_const 4).mul (contDiffAt_const (c := 1 - α₀ ^ 2)))).sub hΩ
  have hr := hr2.sqrt (sub_pos.mpr hcenter).ne'
  have hformula : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
      -((z.1.2.1 - α₀ * z.2.2.1 / 2) ^ 2 +
        (z.1.2.2 - (z.2.2.1 / 2 - Real.sqrt (z.2.2.2 + μ₀ + z.2.2.1 ^ 2 / 4 * (1 - α₀ ^ 2) -
          (betaMinus β₀ z.2.1 / α₀ + z.2.2.1 ^ 2 / 2)))) ^ 2) / (z.2.2.1 / 2 - z.1.2.2))
      (u, η) :=
    ((((hp.sub (((contDiffAt_const (c := α₀)).mul hs).div_const 2)).pow 2).add
      ((hq'.sub ((hs.div_const 2).sub hr)).pow 2)).neg).div
      ((hs.div_const 2).sub hq') (sub_ne_zero.mpr hq.symm)
  have hev : ∀ᶠ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) in 𝓝 (u, η),
      centerH α₀ β₀ μ₀ z = -((z.1.2.1 - α₀ * z.2.2.1 / 2) ^ 2 +
        (z.1.2.2 - (z.2.2.1 / 2 - Real.sqrt (z.2.2.2 + μ₀ + z.2.2.1 ^ 2 / 4 * (1 - α₀ ^ 2) -
          (betaMinus β₀ z.2.1 / α₀ + z.2.2.1 ^ 2 / 2)))) ^ 2) /
        (z.2.2.1 / 2 - z.1.2.2) := by
    have hq_ev := ((hs.div_const 2).sub hq').continuousAt.eventually
      (isOpen_ne.mem_nhds (sub_ne_zero.mpr hq.symm))
    have hc_ev := hr2.continuousAt.eventually (Ioi_mem_nhds (sub_pos.mpr hcenter))
    filter_upwards [hq_ev, hc_ev] with z hqz hcz
    exact (center_hamiltonianPiDiff_eq hα₀ rfl (sub_pos.mp hcz)).2.2.2.2 _ _
      (sub_ne_zero.mp hqz).symm
  exact hformula.congr_of_eventuallyEq hev

end Papers.arxiv_1907_07470
end
