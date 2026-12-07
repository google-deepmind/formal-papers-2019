module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isam Al-Darabsah, Sue Ann Campbell, "A
   Phase Model with Large Time Delayed Coupling", arXiv:1910.03435v4,
   https://arxiv.org/abs/1910.03435, DOI: https://doi.org/10.1016/j.physd.2020.132559. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1910_03435.Stability
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Order.Interval.Set.Basic

import PaperLib.Analysis.Bifurcation.ScalarNormalForm
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Bifurcation Conditions (1)--(3), Contour Derivatives, and Condition (2) Saddle-Node

This module formalizes the potential double-zero bifurcation conditions (1)--(3), the phase-locking
contour function $F(\tau, \omega)$, the saddle-node fold curve and instability at condition (2),
and the tangency characterization of condition (3) from Section 3.1 of Isam Al-Darabsah and Sue Ann
Campbell, *"A Phase Model with Large Time Delayed Coupling"* (`arXiv:1910.03435v4`), in Lean with
standard Lean axioms.

## Main declarations

- `Papers.arxiv_1910_03435.IsBifurcationCondOne`,
  `Papers.arxiv_1910_03435.IsBifurcationCondTwo`,
  `Papers.arxiv_1910_03435.IsBifurcationCondThree`,
  `Papers.arxiv_1910_03435.double_zero_root_iff_bifurcation_conditions`: potential bifurcation
  conditions (1)--(3) and equivalence with double zero roots of $\Delta(\lambda; \eta)$.
- `Papers.arxiv_1910_03435.bifContourF`, `Papers.arxiv_1910_03435.hasDerivAt_bifContourF_omega`,
  `Papers.arxiv_1910_03435.hasDerivAt_bifContourF_tau`,
  `Papers.arxiv_1910_03435.bifContourF_tau_at_condTwo`,
  `Papers.arxiv_1910_03435.iteratedDeriv_two_bifContourF_omega`,
  `Papers.arxiv_1910_03435.bif_condTwo_saddleNode_and_instability`: saddle-node fold curve at
  condition (2) and spectral instability along the fold.
- `Papers.arxiv_1910_03435.bif_condThree_tangency_iff`: tangency characterization of
  bifurcation condition (3).

## Source correspondence

Corresponds to Section 3.1 of `AC_I_arxiv_Final.tex` (`arXiv:1910.03435v4`):
- Section 3.1 conditions (1)--(3): `IsBifurcationCondOne`, `IsBifurcationCondTwo`,
  `IsBifurcationCondThree`, `double_zero_root_iff_bifurcation_conditions`.
- Section 3.1 contour derivatives and Condition (2)/(3) equations: `bifContourF`,
  `hasDerivAt_bifContourF_omega`, `hasDerivAt_bifContourF_tau`, `bifContourF_tau_at_condTwo`,
  `iteratedDeriv_two_bifContourF_omega`, `bif_condTwo_saddleNode_and_instability`,
  `bif_condThree_tangency_iff`.

## Formalization notes

- In Section 3.1 (body Footnote 1, line 812 of `AC_I_arxiv_Final.tex`), the second partial
  derivative $F_{\omega\omega}(\omega^*, \psi^*; \tau^*)$ of
  $F(\omega, \psi^*; \tau) = \omega - \frac{1}{\Omega} H(\psi^* - \omega\eta - \Omega\tau)$
  with $\eta = \varepsilon\Omega\tau$ is written as
  $-(\eta^*)^2 H''(\psi^* - \omega^*\eta^* - \Omega\tau^*)$, omitting the factor $1/\Omega$; the
  exact identity $-\frac{(\eta^*)^2}{\Omega} H''(\psi^* - \omega^*\eta^* - \Omega\tau^*)$ is
  proved in `iteratedDeriv_two_bifContourF_omega`.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_1910_03435

/-! ### Section 3.1: Potential bifurcation conditions (1)--(3) -/

/-- First potential bifurcation condition for in-phase ($\psi = 0$) or anti-phase ($\psi = \pi$)
states: $H'(\psi - \omega\eta - \Omega\tau) = 0$ where $\eta = \varepsilon\Omega\tau$. -/
def IsBifurcationCondOne (Ω ε τ ω ψ : ℝ) (H : ℝ → ℝ) : Prop :=
  (ψ = 0 ∨ ψ = Real.pi) ∧ deriv H (ψ - ω * (ε * Ω * τ) - Ω * τ) = 0

theorem isBifurcationCondOne_def (Ω ε τ ω ψ : ℝ) (H : ℝ → ℝ) :
    IsBifurcationCondOne Ω ε τ ω ψ H =
      ((ψ = 0 ∨ ψ = Real.pi) ∧ deriv H (ψ - ω * (ε * Ω * τ) - Ω * τ) = 0) :=
  rfl

@[simp, grind =]
theorem isBifurcationCondOne_iff (Ω ε τ ω ψ : ℝ) (H : ℝ → ℝ) :
    IsBifurcationCondOne Ω ε τ ω ψ H ↔
      (ψ = 0 ∨ ψ = Real.pi) ∧ deriv H (ψ - ω * (ε * Ω * τ) - Ω * τ) = 0 :=
  Iff.rfl

/-- Second potential bifurcation condition for in-phase ($\psi = 0$) or anti-phase ($\psi = \pi$)
states: $1 + \eta \cdot \frac{1}{\Omega} H'(\psi - \omega\eta - \Omega\tau) = 0$ where
$\eta = \varepsilon\Omega\tau$. -/
def IsBifurcationCondTwo (Ω ε τ ω ψ : ℝ) (H : ℝ → ℝ) : Prop :=
  (ψ = 0 ∨ ψ = Real.pi) ∧
    1 + (ε * Ω * τ) * ((1 / Ω) * deriv H (ψ - ω * (ε * Ω * τ) - Ω * τ)) = 0

theorem isBifurcationCondTwo_def (Ω ε τ ω ψ : ℝ) (H : ℝ → ℝ) :
    IsBifurcationCondTwo Ω ε τ ω ψ H =
      ((ψ = 0 ∨ ψ = Real.pi) ∧
        1 + (ε * Ω * τ) * ((1 / Ω) * deriv H (ψ - ω * (ε * Ω * τ) - Ω * τ)) = 0) :=
  rfl

@[simp, grind =]
theorem isBifurcationCondTwo_iff (Ω ε τ ω ψ : ℝ) (H : ℝ → ℝ) :
    IsBifurcationCondTwo Ω ε τ ω ψ H ↔
      (ψ = 0 ∨ ψ = Real.pi) ∧
        1 + (ε * Ω * τ) * ((1 / Ω) * deriv H (ψ - ω * (ε * Ω * τ) - Ω * τ)) = 0 :=
  Iff.rfl

/-- Third potential bifurcation condition: $a b \neq 0$ and $\eta = -\frac{a + b}{2 a b}$ where
$\eta = \varepsilon\Omega\tau$ and $a, b$ are the effective coupling slopes. -/
def IsBifurcationCondThree (Ω ε τ ω ψ : ℝ) (H : ℝ → ℝ) : Prop :=
  let a := couplingSlopeA Ω (ε * Ω * τ) τ H ω ψ
  let b := couplingSlopeB Ω (ε * Ω * τ) τ H ω ψ
  a * b ≠ 0 ∧ ε * Ω * τ = -(a + b) / (2 * a * b)

theorem isBifurcationCondThree_def (Ω ε τ ω ψ : ℝ) (H : ℝ → ℝ) :
    IsBifurcationCondThree Ω ε τ ω ψ H =
      (let a := couplingSlopeA Ω (ε * Ω * τ) τ H ω ψ
       let b := couplingSlopeB Ω (ε * Ω * τ) τ H ω ψ
       a * b ≠ 0 ∧ ε * Ω * τ = -(a + b) / (2 * a * b)) :=
  rfl

@[simp, grind =]
theorem isBifurcationCondThree_iff (Ω ε τ ω ψ : ℝ) (H : ℝ → ℝ) :
    IsBifurcationCondThree Ω ε τ ω ψ H ↔
      (let a := couplingSlopeA Ω (ε * Ω * τ) τ H ω ψ
       let b := couplingSlopeB Ω (ε * Ω * τ) τ H ω ψ
       a * b ≠ 0 ∧ ε * Ω * τ = -(a + b) / (2 * a * b)) :=
  Iff.rfl

/-- Equivalence between double zero roots of the characteristic quasipolynomial
$\Delta(\lambda; \eta)$ for $\eta = \varepsilon\Omega\tau > 0$ and the potential bifurcation
conditions: for $\psi \in \{0, \pi\}$, $\lambda = 0$ is a double root if and only if condition (1)
or condition (2) holds; for general $\psi$, $\lambda = 0$ is a double root if and only if
condition (3) holds or $a = b = 0$. -/
theorem double_zero_root_iff_bifurcation_conditions {Ω ε τ ω ψ : ℝ} {H : ℝ → ℝ}
    (hΩ : 0 < Ω) (hη : 0 < ε * Ω * τ) (hH : Function.Periodic H (2 * Real.pi))
    (hdiff₁ : DifferentiableAt ℝ H (ψ - ω * (ε * Ω * τ) - Ω * τ))
    (hdiff₂ : DifferentiableAt ℝ H (-ψ - ω * (ε * Ω * τ) - Ω * τ)) :
    let η := ε * Ω * τ
    let a := couplingSlopeA Ω η τ H ω ψ
    let b := couplingSlopeB Ω η τ H ω ψ
    ((ψ = 0 ∨ ψ = Real.pi) →
      ((deriv (charQuasipoly a b η) 0 = 0 ∧
          iteratedDeriv 2 (charQuasipoly a b η) 0 ≠ 0) ↔
        IsBifurcationCondOne Ω ε τ ω ψ H ∨ IsBifurcationCondTwo Ω ε τ ω ψ H)) ∧
    ((deriv (charQuasipoly a b η) 0 = 0 ∧
        iteratedDeriv 2 (charQuasipoly a b η) 0 ≠ 0) ↔
      IsBifurcationCondThree Ω ε τ ω ψ H ∨ (a = 0 ∧ b = 0)) := by
  intro η a b
  have hrep := (prop_3_4_repaired (a := a) (b := b) hη).2.2.1
  have hgen :
      (deriv (charQuasipoly a b η) 0 = 0 ∧ iteratedDeriv 2 (charQuasipoly a b η) 0 ≠ 0) ↔
        IsBifurcationCondThree Ω ε τ ω ψ H ∨ (a = 0 ∧ b = 0) := by
    rw [hrep, or_comm, isBifurcationCondThree_iff]
  refine ⟨fun hψ ↦ ?_, hgen⟩
  rw [hgen]
  have hab : a = b := by
    have hd1 : deriv H (ψ - ω * η - Ω * τ) = deriv H (-ψ - ω * η - Ω * τ) := by
      rcases hψ with rfl | rfl
      · simp
      · have hcomp : HasDerivAt (fun x ↦ H (x - 2 * Real.pi))
            (deriv H (-Real.pi - ω * η - Ω * τ)) (Real.pi - ω * η - Ω * τ) := by
          have hsub : HasDerivAt (fun x : ℝ ↦ x - 2 * Real.pi) 1 (Real.pi - ω * η - Ω * τ) :=
            (hasDerivAt_id _).sub_const (2 * Real.pi)
          have harg : (Real.pi - ω * η - Ω * τ) - 2 * Real.pi = -Real.pi - ω * η - Ω * τ := by
            ring
          have h2 : HasDerivAt H (deriv H (-Real.pi - ω * η - Ω * τ))
              ((Real.pi - ω * η - Ω * τ) - 2 * Real.pi) := by
            rw [harg]
            exact hdiff₂.hasDerivAt
          exact (h2.comp (Real.pi - ω * η - Ω * τ) hsub).congr_deriv (mul_one _)
        have hfun : (fun x ↦ H (x - 2 * Real.pi)) = H := funext fun x ↦ hH.sub_eq x
        rw [hfun] at hcomp
        exact hdiff₁.hasDerivAt.unique hcomp
    dsimp only [a, b]
    rw [couplingSlopeA_def, couplingSlopeB_def, hd1]
  have h0_iff : (a = 0 ∧ b = 0) ↔ IsBifurcationCondOne Ω ε τ ω ψ H := by
    rw [← hab, and_self]
    dsimp only [a]
    rw [couplingSlopeA_def, mul_eq_zero, or_iff_right (one_div_pos.mpr hΩ).ne',
      isBifurcationCondOne_iff]
    exact (and_iff_right hψ).symm
  have h3_iff : IsBifurcationCondThree Ω ε τ ω ψ H ↔ IsBifurcationCondTwo Ω ε τ ω ψ H := by
    rw [isBifurcationCondThree_iff, isBifurcationCondTwo_iff]
    dsimp only
    have ha_def : (1 / Ω) * deriv H (ψ - ω * (ε * Ω * τ) - Ω * τ) = a := rfl
    have ha_def' : couplingSlopeA Ω (ε * Ω * τ) τ H ω ψ = a := rfl
    have hb_def' : couplingSlopeB Ω (ε * Ω * τ) τ H ω ψ = b := rfl
    have hη_def : ε * Ω * τ = η := rfl
    rw [ha_def', hb_def', ha_def, hη_def, ← hab, and_iff_right hψ]
    constructor
    · rintro ⟨haa, hη_eq⟩
      have ha : a ≠ 0 := mul_self_ne_zero.mp haa
      rw [hη_eq]
      field_simp
      norm_num
    · intro h1
      have ha : a ≠ 0 := fun ha0 ↦ by rw [ha0, mul_zero, add_zero] at h1; exact one_ne_zero h1
      refine ⟨mul_ne_zero ha ha, ?_⟩
      field_simp
      linarith
  rw [or_comm]
  exact or_congr h0_iff h3_iff

/-! ### Section 3.1: Contour function, derivatives, and saddle-node bifurcation -/

/-- Phase-locking contour function
$F(\tau, \omega) = \omega - \frac{1}{\Omega} H(\psi - \omega\varepsilon\Omega\tau - \Omega\tau)$
for fixed $\Omega, \varepsilon, \psi$. -/
noncomputable def bifContourF (Ω ε ψ : ℝ) (H : ℝ → ℝ) (τ ω : ℝ) : ℝ :=
  ω - (1 / Ω) * H (ψ - ω * (ε * Ω * τ) - Ω * τ)

theorem bifContourF_def (Ω ε ψ : ℝ) (H : ℝ → ℝ) (τ ω : ℝ) :
    bifContourF Ω ε ψ H τ ω = ω - (1 / Ω) * H (ψ - ω * (ε * Ω * τ) - Ω * τ) := rfl

@[simp, grind =]
theorem bifContourF_apply (Ω ε ψ : ℝ) (H : ℝ → ℝ) (τ ω : ℝ) :
    bifContourF Ω ε ψ H τ ω = ω - (1 / Ω) * H (ψ - ω * (ε * Ω * τ) - Ω * τ) := rfl

/-- Partial derivative of `bifContourF` with respect to frequency deviation $\omega$:
$\frac{\partial F}{\partial \omega} =
  1 + \varepsilon\tau H'(\psi - \omega\varepsilon\Omega\tau - \Omega\tau)$. -/
theorem hasDerivAt_bifContourF_omega {Ω ε ψ τ ω : ℝ} {H : ℝ → ℝ} (hΩ : Ω ≠ 0)
    (hH : DifferentiableAt ℝ H (ψ - ω * (ε * Ω * τ) - Ω * τ)) :
    HasDerivAt (fun ω' ↦ bifContourF Ω ε ψ H τ ω')
      (1 + ε * τ * deriv H (ψ - ω * (ε * Ω * τ) - Ω * τ)) ω := by
  have harg : HasDerivAt (fun ω' : ℝ ↦ ψ - ω' * (ε * Ω * τ) - Ω * τ) (-(ε * Ω * τ)) ω :=
    ((((hasDerivAt_id ω).mul_const (ε * Ω * τ)).const_sub ψ).sub_const (Ω * τ)).congr_deriv
      (by ring)
  have hfull := (hasDerivAt_id ω).sub ((hH.hasDerivAt.comp ω harg).const_mul (1 / Ω))
  refine hfull.congr_deriv ?_
  field_simp
  ring

/-- Partial derivative of `bifContourF` with respect to time delay $\tau$:
$\frac{\partial F}{\partial \tau} =
  (1 + \varepsilon\omega) H'(\psi - \omega\varepsilon\Omega\tau - \Omega\tau)$. -/
theorem hasDerivAt_bifContourF_tau {Ω ε ψ τ ω : ℝ} {H : ℝ → ℝ} (hΩ : Ω ≠ 0)
    (hH : DifferentiableAt ℝ H (ψ - ω * (ε * Ω * τ) - Ω * τ)) :
    HasDerivAt (fun τ' ↦ bifContourF Ω ε ψ H τ' ω)
      ((1 + ε * ω) * deriv H (ψ - ω * (ε * Ω * τ) - Ω * τ)) τ := by
  have harg : HasDerivAt (fun τ' : ℝ ↦ ψ - ω * (ε * Ω * τ') - Ω * τ')
      (-(ω * (ε * Ω) + Ω)) τ :=
    (((((hasDerivAt_id τ).const_mul (ε * Ω)).const_mul ω).const_sub ψ).sub
      ((hasDerivAt_id τ).const_mul Ω)).congr_deriv (by ring)
  have hfull := (hasDerivAt_const τ ω).sub ((hH.hasDerivAt.comp τ harg).const_mul (1 / Ω))
  refine hfull.congr_deriv ?_
  field_simp
  ring

/-- At bifurcation condition (2) with $\eta = \varepsilon\Omega\tau \neq 0$ and $\Omega \neq 0$,
$\frac{\partial F}{\partial \tau} = -\frac{\Omega(1 + \varepsilon\omega)}{\eta}$. -/
theorem bifContourF_tau_at_condTwo {Ω ε τ ω ψ : ℝ} {H : ℝ → ℝ}
    (hΩ : Ω ≠ 0) (hη : ε * Ω * τ ≠ 0)
    (hH : DifferentiableAt ℝ H (ψ - ω * (ε * Ω * τ) - Ω * τ))
    (hcond : IsBifurcationCondTwo Ω ε τ ω ψ H) :
    deriv (fun τ' ↦ bifContourF Ω ε ψ H τ' ω) τ = -Ω * (1 + ε * ω) / (ε * Ω * τ) := by
  rw [(hasDerivAt_bifContourF_tau hΩ hH).deriv]
  have hd : 1 + (ε * Ω * τ) * ((1 / Ω) * deriv H (ψ - ω * (ε * Ω * τ) - Ω * τ)) = 0 :=
    (isBifurcationCondTwo_iff Ω ε τ ω ψ H).mp hcond |>.2
  have hετ : ε * τ ≠ 0 := fun h ↦ hη (by rw [mul_right_comm, h, zero_mul])
  have hderiv_eq : deriv H (ψ - ω * (ε * Ω * τ) - Ω * τ) = -Ω / (ε * Ω * τ) := by
    have h2 : (ε * τ) * deriv H (ψ - ω * (ε * Ω * τ) - Ω * τ) = -1 := by
      have hmul : (ε * τ) * deriv H (ψ - ω * (ε * Ω * τ) - Ω * τ) =
          (ε * Ω * τ) * ((1 / Ω) * deriv H (ψ - ω * (ε * Ω * τ) - Ω * τ)) := by field_simp
      linarith
    calc
      deriv H (ψ - ω * (ε * Ω * τ) - Ω * τ) = -1 / (ε * τ) := eq_div_of_mul_eq hετ (by linarith)
      _ = -Ω / (ε * Ω * τ) := by field_simp
  rw [hderiv_eq]
  ring

/-- Second partial derivative of `bifContourF` with respect to $\omega$:
$\frac{\partial^2 F}{\partial \omega^2} =
  -\frac{\eta^2}{\Omega} H''(\psi - \omega\eta - \Omega\tau)$
for $\Omega \neq 0$ and $C^2$ interaction $H$. -/
theorem iteratedDeriv_two_bifContourF_omega {Ω ε ψ τ ω : ℝ} {H : ℝ → ℝ} (hΩ : Ω ≠ 0)
    (hH : ContDiffAt ℝ 2 H (ψ - ω * (ε * Ω * τ) - Ω * τ)) :
    iteratedDeriv 2 (fun ω' ↦ bifContourF Ω ε ψ H τ ω') ω =
      -((ε * Ω * τ) ^ 2 / Ω) * iteratedDeriv 2 H (ψ - ω * (ε * Ω * τ) - Ω * τ) := by
  let θ : ℝ → ℝ := fun ω' ↦ ψ - ω' * (ε * Ω * τ) - Ω * τ
  have hθ_cont : Continuous θ := by dsimp [θ]; fun_prop
  have hdiff_ev : ∀ᶠ y in 𝓝 (θ ω), DifferentiableAt ℝ H y := by
    have h1 : ContDiffAt ℝ 1 H (θ ω) := hH.of_le (by norm_num)
    filter_upwards [h1.eventually (by simp)] with y hy
    exact hy.differentiableAt one_ne_zero
  have hev_deriv : deriv (fun ω' ↦ bifContourF Ω ε ψ H τ ω') =ᶠ[𝓝 ω]
      fun ω' ↦ 1 + ε * τ * deriv H (θ ω') := by
    filter_upwards [hθ_cont.continuousAt.preimage_mem_nhds hdiff_ev] with ω' hω'
    exact (hasDerivAt_bifContourF_omega hΩ hω').deriv
  have hdH_diff : DifferentiableAt ℝ (deriv H) (θ ω) :=
    (hH.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hθ_deriv : HasDerivAt θ (-(ε * Ω * τ)) ω :=
    ((((hasDerivAt_id ω).mul_const (ε * Ω * τ)).const_sub ψ).sub_const (Ω * τ)).congr_deriv
      (by ring)
  have hd2 : HasDerivAt (fun ω' ↦ 1 + ε * τ * deriv H (θ ω'))
      (0 + ε * τ * (deriv (deriv H) (θ ω) * (-(ε * Ω * τ)))) ω :=
    (hasDerivAt_const ω 1).add ((hdH_diff.hasDerivAt.comp ω hθ_deriv).const_mul (ε * τ))
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev_deriv.deriv_eq, hd2.deriv,
    iteratedDeriv_succ, iteratedDeriv_one]
  dsimp [θ]
  field_simp
  ring

private theorem contDiff_bifContourF {Ω ε ψ : ℝ} {H : ℝ → ℝ} {n : ℕ∞} (hH : ContDiff ℝ n H) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ bifContourF Ω ε ψ H p.1 p.2) := by
  change ContDiff ℝ n (fun p : ℝ × ℝ ↦ p.2 - (1 / Ω) * H (ψ - p.2 * (ε * Ω * p.1) - Ω * p.1))
  exact contDiff_snd.sub
    (contDiff_const.mul
      (hH.comp
        ((contDiff_const.sub (contDiff_snd.mul (contDiff_const.mul contDiff_fst))).sub
          (contDiff_const.mul contDiff_fst))))

/-- Saddle-node fold branch and spectral instability at bifurcation condition (2): for a $C^3$
$2\pi$-periodic interaction $H$, $\psi^* \in \{0, \pi\}$, $\Omega > 0$, $\varepsilon > 0$,
$\tau^* > 0$ solving $F(\tau^*, \omega^*) = 0$ with $1 + \eta^* H'(\theta^*)/\Omega = 0$,
$1 + \varepsilon\omega^* \neq 0$, and $H''(\theta^*) \neq 0$, there exists a smooth local fold
curve $\omega \mapsto \tau(\omega)$ near $\omega^*$ with $\tau(\omega^*) = \tau^*$,
$\tau'(\omega^*) = 0$, $\tau''(\omega^*) \neq 0$, exact local zero-set equivalence
$F(\tau, \omega) = 0 \iff \tau = \tau(\omega)$, and every state $(\tau(\omega), \omega)$ in a
neighborhood satisfies $H' < 0$ and is spectrally unstable with a strictly positive real root. -/
theorem bif_condTwo_saddleNode_and_instability {Ω ε τStar ωStar ψStar : ℝ} {H : ℝ → ℝ}
    (hΩ : 0 < Ω) (hε : 0 < ε) (hτ : 0 < τStar)
    (hψ : ψStar = 0 ∨ ψStar = Real.pi)
    (hH_c3 : ContDiff ℝ 3 H) (hH_per : Function.Periodic H (2 * Real.pi))
    (hF : bifContourF Ω ε ψStar H τStar ωStar = 0)
    (hcond : IsBifurcationCondTwo Ω ε τStar ωStar ψStar H)
    (hω_ne : 1 + ε * ωStar ≠ 0)
    (hH2 : iteratedDeriv 2 H (ψStar - ωStar * (ε * Ω * τStar) - Ω * τStar) ≠ 0) :
    ∃ δ > (0 : ℝ), ∃ η > (0 : ℝ), ∃ τCurve : ℝ → ℝ,
      ContDiffOn ℝ 3 τCurve (Set.Ioo (ωStar - δ) (ωStar + δ)) ∧
      τCurve ωStar = τStar ∧
      deriv τCurve ωStar = 0 ∧
      deriv (deriv τCurve) ωStar ≠ 0 ∧
      (∀ τ ∈ Set.Ioo (τStar - η) (τStar + η),
        ∀ ω ∈ Set.Ioo (ωStar - δ) (ωStar + δ),
          bifContourF Ω ε ψStar H τ ω = 0 ↔ τ = τCurve ω) ∧
      (∀ ω ∈ Set.Ioo (ωStar - δ) (ωStar + δ),
        0 < τCurve ω ∧
        deriv H (ψStar - ω * (ε * Ω * τCurve ω) - Ω * τCurve ω) < 0 ∧
        ¬ Dynamics.IsSpectrallyStableDelayedPair
            (couplingSlopeA Ω (ε * Ω * τCurve ω) (τCurve ω) H ω ψStar)
            (couplingSlopeB Ω (ε * Ω * τCurve ω) (τCurve ω) H ω ψStar)
            (ε * Ω * τCurve ω) ∧
        (∃ x : ℝ, 0 < x ∧
          charQuasipoly
            (couplingSlopeA Ω (ε * Ω * τCurve ω) (τCurve ω) H ω ψStar)
            (couplingSlopeB Ω (ε * Ω * τCurve ω) (τCurve ω) H ω ψStar)
            (ε * Ω * τCurve ω) (x : ℂ) = 0)) := by
  let f : ℝ × ℝ → ℝ := fun p ↦ bifContourF Ω ε ψStar H p.1 p.2
  have hf : ContDiffOn ℝ 3 f Set.univ := (contDiff_bifContourF hH_c3).contDiffOn
  have hH_c1 : ContDiff ℝ 1 H := hH_c3.of_le (by norm_num)
  have hdiffStar : DifferentiableAt ℝ H (ψStar - ωStar * (ε * Ω * τStar) - Ω * τStar) :=
    hH_c1.differentiable one_ne_zero _
  have hηStar_pos : 0 < ε * Ω * τStar := mul_pos (mul_pos hε hΩ) hτ
  have hd_cond :
      1 + (ε * Ω * τStar) * ((1 / Ω) * deriv H (ψStar - ωStar * (ε * Ω * τStar) - Ω * τStar)) =
        0 :=
    (isBifurcationCondTwo_iff Ω ε τStar ωStar ψStar H).mp hcond |>.2
  have hx0 : deriv (fun ω ↦ f (τStar, ω)) ωStar = 0 := by
    change deriv (fun ω ↦ bifContourF Ω ε ψStar H τStar ω) ωStar = 0
    rw [(hasDerivAt_bifContourF_omega hΩ.ne' hdiffStar).deriv]
    have hΩ_ne := hΩ.ne'
    have hmul :
        1 + (ε * Ω * τStar) * ((1 / Ω) * deriv H (ψStar - ωStar * (ε * Ω * τStar) - Ω * τStar)) =
          1 + ε * τStar * deriv H (ψStar - ωStar * (ε * Ω * τStar) - Ω * τStar) := by
      field_simp
    linarith
  have hμ : deriv (fun τ ↦ f (τ, ωStar)) τStar ≠ 0 := by
    change deriv (fun τ ↦ bifContourF Ω ε ψStar H τ ωStar) τStar ≠ 0
    rw [bifContourF_tau_at_condTwo hΩ.ne' hηStar_pos.ne' hdiffStar hcond]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hΩ.ne') hω_ne) hηStar_pos.ne'
  have hxx : deriv (deriv (fun ω ↦ f (τStar, ω))) ωStar ≠ 0 := by
    change deriv (deriv (fun ω ↦ bifContourF Ω ε ψStar H τStar ω)) ωStar ≠ 0
    rw [← iteratedDeriv_one, ← iteratedDeriv_succ',
      iteratedDeriv_two_bifContourF_omega hΩ.ne'
        ((hH_c3.contDiffAt (n := 3)).of_le (by norm_num))]
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 hηStar_pos.ne') hΩ.ne')) hH2
  obtain ⟨δ₁, hδ₁, η, hη, _, τCurve, hτC, hτC0, -, hiff, hd1, -, hd2_ne, -⟩ :=
    Bifurcation.exists_saddleNode_branch isOpen_univ (Set.mem_univ (τStar, ωStar))
      (by norm_num : (2 : ℕ∞) ≤ 3) hf hF hx0 hμ hxx
  have hd_negStar : deriv H (ψStar - ωStar * (ε * Ω * τStar) - Ω * τStar) < 0 := by
    have hΩ_ne := hΩ.ne'
    have hd_eq : deriv H (ψStar - ωStar * (ε * Ω * τStar) - Ω * τStar) =
        -Ω / (ε * Ω * τStar) := by
      rw [one_div_mul_eq_div] at hd_cond
      have hdiv : deriv H (ψStar - ωStar * (ε * Ω * τStar) - Ω * τStar) / Ω =
          -1 / (ε * Ω * τStar) := eq_div_of_mul_eq hηStar_pos.ne' (by linarith)
      field_simp at hdiv ⊢
      linarith
    rw [hd_eq]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hΩ) hηStar_pos
  have hτC_cont : ContinuousAt τCurve ωStar :=
    hτC.continuousOn.continuousAt
      (Ioo_mem_nhds (sub_lt_self ωStar hδ₁) (lt_add_of_pos_right ωStar hδ₁))
  have hφ_cont : ContinuousAt
      (fun ω ↦ deriv H (ψStar - ω * (ε * Ω * τCurve ω) - Ω * τCurve ω)) ωStar :=
    hH_c1.continuous_deriv_one.continuousAt.comp
      ((continuousAt_const.sub (continuousAt_id.mul (continuousAt_const.mul hτC_cont))).sub
        (continuousAt_const.mul hτC_cont))
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp
    ((hτC_cont.eventually (lt_mem_nhds (hτC0.symm ▸ hτ))).and
      (hφ_cont.eventually (gt_mem_nhds (by simpa [hτC0] using hd_negStar))))
  let δ := min δ₁ r
  have hsub₁ : Set.Ioo (ωStar - δ) (ωStar + δ) ⊆ Set.Ioo (ωStar - δ₁) (ωStar + δ₁) :=
    fun ω hω ↦ ⟨by linarith [hω.1, min_le_left δ₁ r], by linarith [hω.2, min_le_left δ₁ r]⟩
  refine ⟨δ, lt_min hδ₁ hr_pos, η, hη, τCurve, hτC.mono hsub₁, hτC0, hd1, hd2_ne,
    fun τ hτ_in ω hω_in ↦ hiff τ hτ_in ω (hsub₁ hω_in), fun ω hω_in ↦ ?_⟩
  have hω_ball : ω ∈ Metric.ball ωStar r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hω_in.1, min_le_right δ₁ r], by linarith [hω_in.2, min_le_right δ₁ r]⟩
  obtain ⟨hτω_pos, hdω_neg⟩ := hr_ball hω_ball
  have hrem := remark_3_2_inPhase_antiPhase_stability (τ := τCurve ω) (ω := ω) hψ hH_per
    (hH_c1.differentiable one_ne_zero _) hΩ (mul_pos (mul_pos hε hΩ) hτω_pos)
  refine ⟨hτω_pos, hdω_neg, ?_, hrem.2.2.mpr hdω_neg⟩
  rw [hrem.2.1]
  linarith

/-- Tangency characterization of Condition (3): letting
$a = \frac{1}{\Omega} H'(\psi - \omega\eta - \Omega\tau)$ and
$b = \frac{1}{\Omega} H'(-\psi - \omega\eta - \Omega\tau)$ with $\eta = \varepsilon\Omega\tau$,
the Jacobian determinant of $((\omega, \psi) \mapsto (F(\tau, \omega, \psi),
F(\tau, \omega, -\psi)))$ equals
$(1 + \eta a) b + a (1 + \eta b) = a + b + 2\eta a b$; hence when $a b \neq 0$, tangency of the
two curves coincides with `IsBifurcationCondThree Ω ε τ ω ψ H`. -/
theorem bif_condThree_tangency_iff {Ω ε τ ω ψ : ℝ} {H : ℝ → ℝ} (hΩ : Ω ≠ 0)
    (hdiff₁ : DifferentiableAt ℝ H (ψ - ω * (ε * Ω * τ) - Ω * τ))
    (hdiff₂ : DifferentiableAt ℝ H (-ψ - ω * (ε * Ω * τ) - Ω * τ)) :
    let η := ε * Ω * τ
    let a := couplingSlopeA Ω η τ H ω ψ
    let b := couplingSlopeB Ω η τ H ω ψ
    HasFDerivAt (fun p : ℝ × ℝ ↦
        (bifContourF Ω ε p.2 H τ p.1, bifContourF Ω ε (-p.2) H τ p.1))
      (ContinuousLinearMap.prod
        ((1 + η * a) • ContinuousLinearMap.fst ℝ ℝ ℝ -
          a • ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((1 + η * b) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          b • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (ω, ψ) ∧
    ((1 + η * a) * b + a * (1 + η * b) = a + b + 2 * η * a * b) ∧
    (a * b ≠ 0 →
      ((1 + η * a) * b + a * (1 + η * b) = 0 ↔ IsBifurcationCondThree Ω ε τ ω ψ H)) := by
  intro η a b
  have hL₁ : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 - p.1 * η - Ω * τ)
      (ContinuousLinearMap.snd ℝ ℝ ℝ - η • ContinuousLinearMap.fst ℝ ℝ ℝ) (ω, ψ) := by
    have hd := (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (ω, ψ))).sub
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (ω, ψ))).const_mul η)).sub_const (Ω * τ)
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ by simp [mul_comm])).congr_fderiv
      ?_
    apply ContinuousLinearMap.ext
    rintro ⟨dω, dψ⟩
    simp [mul_comm]
  have hL₂ : HasFDerivAt (fun p : ℝ × ℝ ↦ -p.2 - p.1 * η - Ω * τ)
      (-ContinuousLinearMap.snd ℝ ℝ ℝ - η • ContinuousLinearMap.fst ℝ ℝ ℝ) (ω, ψ) := by
    have hd := ((((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (ω, ψ))).neg).sub
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (ω, ψ))).const_mul η)).sub_const (Ω * τ)
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ by simp [mul_comm])).congr_fderiv
      ?_
    apply ContinuousLinearMap.ext
    rintro ⟨dω, dψ⟩
    simp [mul_comm]
  have hF₁ : HasFDerivAt (fun p : ℝ × ℝ ↦ bifContourF Ω ε p.2 H τ p.1)
      ((1 + η * a) • ContinuousLinearMap.fst ℝ ℝ ℝ - a • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (ω, ψ) := by
    have hcomp := ((hdiff₁.hasDerivAt.hasFDerivAt.comp (ω, ψ) hL₁).const_mul (1 / Ω))
    have hsub := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (ω, ψ))).sub hcomp
    refine hsub.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨dω, dψ⟩
    simp only [sub_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      smul_eq_mul, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    dsimp [a]
    rw [couplingSlopeA_def, show ψ - ω * (ε * Ω * τ) - Ω * τ = ψ - ω * η - Ω * τ from rfl]
    field_simp
    ring
  have hF₂ : HasFDerivAt (fun p : ℝ × ℝ ↦ bifContourF Ω ε (-p.2) H τ p.1)
      ((1 + η * b) • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (ω, ψ) := by
    have hcomp := ((hdiff₂.hasDerivAt.hasFDerivAt.comp (ω, ψ) hL₂).const_mul (1 / Ω))
    have hsub := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (ω, ψ))).sub hcomp
    refine hsub.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨dω, dψ⟩
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      smul_eq_mul, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', neg_apply]
    dsimp [b]
    rw [couplingSlopeB_def, show -ψ - ω * (ε * Ω * τ) - Ω * τ = -ψ - ω * η - Ω * τ from rfl]
    field_simp
    ring
  refine ⟨hF₁.prodMk hF₂, by ring, fun hab ↦ ?_⟩
  rw [isBifurcationCondThree_iff]
  dsimp only
  have hdet : (1 + η * a) * b + a * (1 + η * b) = a + b + 2 * η * a * b := by ring
  rw [hdet, and_iff_right hab]
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hab
  have hb0 : b ≠ 0 := right_ne_zero_of_mul hab
  have ha_eq : couplingSlopeA Ω (ε * Ω * τ) τ H ω ψ = a := rfl
  have hb_eq : couplingSlopeB Ω (ε * Ω * τ) τ H ω ψ = b := rfl
  constructor
  · intro h0
    have h1 : (ε * Ω * τ) * (2 * a * b) = -(a + b) := by linarith
    exact (eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero ha0) hb0)).mpr h1
  · intro hη
    rw [ha_eq, hb_eq] at hη
    have hmul : (ε * Ω * τ) * (2 * a * b) = -(a + b) := by
      rw [hη]
      field_simp
    linarith

end Papers.arxiv_1910_03435
