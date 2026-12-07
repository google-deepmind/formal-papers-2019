module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Winter Sinkala, Andrew Otieno,
   "Conservation laws for a mathematical model of HIV transmission", arXiv:1904.02925 (v1),
   https://arxiv.org/abs/1904.02925. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_1904_02925.IbragimovFormalism

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Anderson's HIV/AIDS Transmission ODE System and Adjoint Equations

Formalization of the nonlinear HIV transmission differential equation system (Equation (1.1),
Section 1) and the derivation of its linear adjoint system (Equations (4.1) and (4.3),
Section 4) from Sinkala and Otieno (`arXiv:1904.02925v1`).

## Main declarations

* `HIVParameters`: epidemiological rate parameters $(\beta, c, \mu, \nu)$, with abbreviations
  `HIVParameters.delta` ($\delta = c$) and `HIVParameters.alpha` ($\alpha = \mu + \beta c$).
* `totalPop`, `infectionTerm`: total cohort size $u^1 + u^2 + u^3$ and nonlinear incidence rate
  $\frac{\beta c u^1 u^2}{u^1 + u^2 + u^3}$.
* `hivRhs`, `hivF1`, `hivF2`, `hivF3`, `hivODE`, `hivODE_isSolutionAt_iff`: the three-component
  first-order nonlinear HIV transmission ODE system (Equation (1.1)).
* `differentiableAt_hivRhs`: differentiability of the vector field away from $u^1 + u^2 + u^3 = 0$.
* `hivLagrangian`, `hivAdjointRhs1`, `hivAdjointRhs2`, `hivAdjointRhs3`,
  `hivAdjointResidual_zero_eq`, `hivAdjointResidual_one_eq`, `hivAdjointResidual_two_eq`:
  formal Lagrangian $L = \sum_{\beta=1}^3 v^\beta F_\beta$ and derivation of the explicit linear
  adjoint ODE system (Equation (4.3)) via the Euler–Lagrange equations (Equation (4.1)).

## Source correspondence

* Section 1: HIV/AIDS transmission system (Equation (1.1)).
* Section 4: formal Lagrangian (Equation (4.10)) and adjoint ODE system (Equations (4.1) and (4.3)).

## Formalization notes

* Equation (4.10) prints two sign misprints when expanding $v^\beta F_\beta$, whereas the
  adjoint system (Equation (4.3)) agrees exactly with the true formal Lagrangian
  $L = \sum_{\beta=1}^3 v^\beta F_\beta$. See `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1904_02925

section ModelDefinitions

/-- Epidemiological rate parameters $(\beta, c, \mu, \nu)$ of Anderson's HIV/AIDS transmission
model (Equation (1.1)). -/
@[ext]
structure HIVParameters where
  /-- Transmission probability per sexual contact $\beta$. -/
  beta : ℝ
  /-- Mean rate of sexual partner change $c$ (also denoted $\delta$ in Equation (4.3)). -/
  c : ℝ
  /-- Natural departure / non-AIDS mortality rate $\mu$. -/
  mu : ℝ
  /-- Rate of progression from HIV infection to AIDS $\nu$. -/
  nu : ℝ

/-- Mean partner-change rate $\delta = c$ (Equations (4.3) and (4.22)). -/
abbrev HIVParameters.delta (p : HIVParameters) : ℝ := p.c

/-- Effective removal rate $\alpha = \mu + \beta c$ in the third compartment (Equations (4.3) and
(4.22)). -/
abbrev HIVParameters.alpha (p : HIVParameters) : ℝ := p.mu + p.beta * p.c

/-- Total active cohort size $S(u) = u^1 + u^2 + u^3$. -/
@[expose]
def totalPop (u : Fin 3 → ℝ) : ℝ :=
  u 0 + u 1 + u 2

/-- Unfolding lemma for `totalPop`. -/
theorem totalPop_def (u : Fin 3 → ℝ) : totalPop u = u 0 + u 1 + u 2 := rfl

/-- Nonlinear incidence / force-of-infection term $\frac{\beta c u^1 u^2}{u^1 + u^2 + u^3}$
(Equation (1.1)). -/
@[expose]
noncomputable def infectionTerm (p : HIVParameters) (u : Fin 3 → ℝ) : ℝ :=
  p.beta * p.c * u 0 * u 1 / totalPop u

/-- Unfolding lemma for `infectionTerm`. -/
theorem infectionTerm_def (p : HIVParameters) (u : Fin 3 → ℝ) :
    infectionTerm p u = p.beta * p.c * u 0 * u 1 / totalPop u := rfl

/-- Right-hand side vector field $f(t, u)$ of the autonomous HIV ODE system (Equation (1.1)). -/
@[expose]
noncomputable def hivRhs (p : HIVParameters) : Fin 3 → ℝ → (Fin 3 → ℝ) → ℝ
  | 0, _, u => -infectionTerm p u - p.mu * u 0
  | 1, _, u => infectionTerm p u - (p.nu + p.mu) * u 1
  | 2, _, u => p.nu * u 1 - (p.mu + p.beta * p.c) * u 2

/-- First equation residual $F_1(t, u, \dot{u}) = \dot{u}^1 + \frac{\beta c u^1 u^2}{u^1+u^2+u^3}
+ \mu u^1$ (Equation (1.1)). -/
@[expose]
noncomputable def hivF1 (p : HIVParameters) (_ : ℝ) (u du : Fin 3 → ℝ) : ℝ :=
  du 0 + infectionTerm p u + p.mu * u 0

/-- Second equation residual $F_2(t, u, \dot{u}) = \dot{u}^2 - \frac{\beta c u^1 u^2}{u^1+u^2+u^3}
+ (\nu + \mu) u^2$ (Equation (1.1)). -/
@[expose]
noncomputable def hivF2 (p : HIVParameters) (_ : ℝ) (u du : Fin 3 → ℝ) : ℝ :=
  du 1 - infectionTerm p u + (p.nu + p.mu) * u 1

/-- Third equation residual $F_3(t, u, \dot{u}) = \dot{u}^3 - \nu u^2 + (\mu + \beta c) u^3$
(Equation (1.1)). -/
@[expose]
noncomputable def hivF3 (p : HIVParameters) (_ : ℝ) (u du : Fin 3 → ℝ) : ℝ :=
  du 2 - p.nu * u 1 + (p.mu + p.beta * p.c) * u 2

/-- Anderson's HIV transmission model packaged as a `FirstOrderODE (Fin 3)` (Equation (1.1)). -/
@[expose]
noncomputable def hivODE (p : HIVParameters) : FirstOrderODE (Fin 3) where
  residual α t u du := du α - hivRhs p α t u

/-- Component `0` of `hivODE` agrees with `hivF1`. -/
theorem hivODE_residual_zero (p : HIVParameters) (t : ℝ) (u du : Fin 3 → ℝ) :
    (hivODE p).residual 0 t u du = hivF1 p t u du := by
  change du 0 - (-infectionTerm p u - p.mu * u 0) = du 0 + infectionTerm p u + p.mu * u 0
  ring

/-- Component `1` of `hivODE` agrees with `hivF2`. -/
theorem hivODE_residual_one (p : HIVParameters) (t : ℝ) (u du : Fin 3 → ℝ) :
    (hivODE p).residual 1 t u du = hivF2 p t u du := by
  change du 1 - (infectionTerm p u - (p.nu + p.mu) * u 1) =
    du 1 - infectionTerm p u + (p.nu + p.mu) * u 1
  ring

/-- Component `2` of `hivODE` agrees with `hivF3`. -/
theorem hivODE_residual_two (p : HIVParameters) (t : ℝ) (u du : Fin 3 → ℝ) :
    (hivODE p).residual 2 t u du = hivF3 p t u du := by
  change du 2 - (p.nu * u 1 - (p.mu + p.beta * p.c) * u 2) =
    du 2 - p.nu * u 1 + (p.mu + p.beta * p.c) * u 2
  ring

/-- Componentwise characterization of solutions to Anderson's HIV model (Equation (1.1)). -/
theorem hivODE_isSolutionAt_iff (p : HIVParameters) (u du : ℝ → Fin 3 → ℝ) (t : ℝ) :
    (hivODE p).IsSolutionAt u du t ↔
      (∀ α : Fin 3, HasDerivAt (fun s ↦ u s α) (du t α) t) ∧
        du t 0 = -infectionTerm p (u t) - p.mu * u t 0 ∧
        du t 1 = infectionTerm p (u t) - (p.nu + p.mu) * u t 1 ∧
        du t 2 = p.nu * u t 1 - (p.mu + p.beta * p.c) * u t 2 := by
  constructor
  · rintro ⟨hd, hres⟩
    refine ⟨hd, ?_, ?_, ?_⟩
    · have h0 := hres 0
      rw [hivODE_residual_zero, hivF1] at h0
      linarith
    · have h1 := hres 1
      rw [hivODE_residual_one, hivF2] at h1
      linarith
    · have h2 := hres 2
      rw [hivODE_residual_two, hivF3] at h2
      linarith
  · rintro ⟨hd, h0, h1, h2⟩
    refine ⟨hd, fun α ↦ ?_⟩
    rcases α with ⟨_ | _ | _ | n, hn⟩
    · change (hivODE p).residual 0 t (u t) (du t) = 0
      rw [hivODE_residual_zero, hivF1]; linarith
    · change (hivODE p).residual 1 t (u t) (du t) = 0
      rw [hivODE_residual_one, hivF2]; linarith
    · change (hivODE p).residual 2 t (u t) (du t) = 0
      rw [hivODE_residual_two, hivF3]; linarith
    · omega

end ModelDefinitions

section PartialDerivativesAndAdjoint

private lemma totalPop_update_zero (u : Fin 3 → ℝ) (r : ℝ) :
    totalPop (Function.update u 0 r) = r + (u 1 + u 2) := by
  simp only [totalPop_def, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
  ring

private lemma totalPop_update_one (u : Fin 3 → ℝ) (r : ℝ) :
    totalPop (Function.update u 1 r) = (u 0 + u 2) + r := by
  simp only [totalPop_def, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
    Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
  ring

private lemma totalPop_update_two (u : Fin 3 → ℝ) (r : ℝ) :
    totalPop (Function.update u 2 r) = (u 0 + u 1) + r := by
  simp only [totalPop_def, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]

private lemma hasDerivAt_infectionTerm_zero (p : HIVParameters) (u : Fin 3 → ℝ)
    (hS : totalPop u ≠ 0) :
    HasDerivAt (fun r ↦ infectionTerm p (Function.update u 0 r))
      (p.beta * p.c * u 1 * (u 1 + u 2) / (totalPop u) ^ 2) (u 0) := by
  have hfun : (fun r ↦ infectionTerm p (Function.update u 0 r)) =
      (fun r ↦ (p.beta * p.c * u 1 * r) / (r + (u 1 + u 2))) := by
    funext r
    simp only [infectionTerm_def, totalPop_update_zero, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0)]
    ring
  rw [hfun]
  have hnum : HasDerivAt (fun r : ℝ ↦ p.beta * p.c * u 1 * r) (p.beta * p.c * u 1 * 1) (u 0) :=
    (hasDerivAt_id (u 0)).const_mul _
  have hden : HasDerivAt (fun r : ℝ ↦ r + (u 1 + u 2)) 1 (u 0) :=
    (hasDerivAt_id (u 0)).add_const (u 1 + u 2)
  have hden0 : u 0 + (u 1 + u 2) ≠ 0 := by
    intro h
    apply hS
    rw [totalPop_def]
    linarith
  convert hnum.div hden hden0 using 1
  rw [totalPop_def]
  simp only [add_assoc]
  field_simp
  ring

private lemma hasDerivAt_infectionTerm_one (p : HIVParameters) (u : Fin 3 → ℝ)
    (hS : totalPop u ≠ 0) :
    HasDerivAt (fun r ↦ infectionTerm p (Function.update u 1 r))
      (p.beta * p.c * u 0 * (u 0 + u 2) / (totalPop u) ^ 2) (u 1) := by
  have hfun : (fun r ↦ infectionTerm p (Function.update u 1 r)) =
      (fun r ↦ (p.beta * p.c * u 0 * r) / ((u 0 + u 2) + r)) := by
    funext r
    simp only [infectionTerm_def, totalPop_update_one, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1)]
  rw [hfun]
  have hnum : HasDerivAt (fun r : ℝ ↦ p.beta * p.c * u 0 * r) (p.beta * p.c * u 0 * 1) (u 1) :=
    (hasDerivAt_id (u 1)).const_mul _
  have hden : HasDerivAt (fun r : ℝ ↦ (u 0 + u 2) + r) 1 (u 1) :=
    (hasDerivAt_id (u 1)).const_add (u 0 + u 2)
  have hden0 : (u 0 + u 2) + u 1 ≠ 0 := by
    intro h
    apply hS
    rw [totalPop_def]
    linarith
  convert hnum.div hden hden0 using 1
  rw [totalPop_def]
  have hsum : u 0 + u 2 + u 1 = u 0 + u 1 + u 2 := by ring
  rw [hsum]
  field_simp
  ring

private lemma hasDerivAt_infectionTerm_two (p : HIVParameters) (u : Fin 3 → ℝ)
    (hS : totalPop u ≠ 0) :
    HasDerivAt (fun r ↦ infectionTerm p (Function.update u 2 r))
      (-(p.beta * p.c * u 0 * u 1 / (totalPop u) ^ 2)) (u 2) := by
  have hfun : (fun r ↦ infectionTerm p (Function.update u 2 r)) =
      (fun r ↦ (p.beta * p.c * u 0 * u 1) / ((u 0 + u 1) + r)) := by
    funext r
    simp only [infectionTerm_def, totalPop_update_two,
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
  rw [hfun]
  have hnum : HasDerivAt (fun _ : ℝ ↦ p.beta * p.c * u 0 * u 1) 0 (u 2) :=
    hasDerivAt_const _ _
  have hden : HasDerivAt (fun r : ℝ ↦ (u 0 + u 1) + r) 1 (u 2) :=
    (hasDerivAt_id (u 2)).const_add (u 0 + u 1)
  have hden0 : (u 0 + u 1) + u 2 ≠ 0 := hS
  convert hnum.div hden hden0 using 1
  rw [totalPop_def]
  field_simp
  ring

/-- Differentiability of `hivRhs p β` at any state `u` with nonzero total population
`totalPop u ≠ 0`. -/
theorem differentiableAt_hivRhs (p : HIVParameters) (β : Fin 3) (t : ℝ) (u : Fin 3 → ℝ)
    (hS : totalPop u ≠ 0) :
    DifferentiableAt ℝ (fun q : ℝ × (Fin 3 → ℝ) ↦ hivRhs p β q.1 q.2) (t, u) := by
  have h0 : DifferentiableAt ℝ (fun q : ℝ × (Fin 3 → ℝ) ↦ q.2 0) (t, u) :=
    (differentiableAt_pi.mp differentiableAt_snd) 0
  have h1 : DifferentiableAt ℝ (fun q : ℝ × (Fin 3 → ℝ) ↦ q.2 1) (t, u) :=
    (differentiableAt_pi.mp differentiableAt_snd) 1
  have h2 : DifferentiableAt ℝ (fun q : ℝ × (Fin 3 → ℝ) ↦ q.2 2) (t, u) :=
    (differentiableAt_pi.mp differentiableAt_snd) 2
  have htot : DifferentiableAt ℝ (fun q : ℝ × (Fin 3 → ℝ) ↦ totalPop q.2) (t, u) :=
    (h0.add h1).add h2
  have hinf : DifferentiableAt ℝ (fun q : ℝ × (Fin 3 → ℝ) ↦ infectionTerm p q.2) (t, u) := by
    have hfun : (fun q : ℝ × (Fin 3 → ℝ) ↦ infectionTerm p q.2) =
        (fun q ↦ p.beta * p.c * q.2 0 * q.2 1 * (totalPop q.2)⁻¹) := by
      funext q
      simp [infectionTerm_def, div_eq_mul_inv]
    rw [hfun]
    exact (((differentiableAt_const _).mul h0).mul h1).mul (htot.inv hS)
  rcases β with ⟨_ | _ | _ | n, hn⟩
  · exact (hinf.neg).sub ((differentiableAt_const _).mul h0)
  · exact hinf.sub ((differentiableAt_const _).mul h1)
  · exact ((differentiableAt_const _).mul h1).sub ((differentiableAt_const _).mul h2)
  · omega

/-- Partial derivative $\partial_{u^1} f_1(t, u)$. -/
theorem partialU_hivRhs_0_0 (p : HIVParameters) (t : ℝ) (u : Fin 3 → ℝ)
    (hS : totalPop u ≠ 0) :
    partialU (hivRhs p 0) 0 t u =
      -(p.beta * p.c * u 1 * (u 1 + u 2) / (totalPop u) ^ 2 + p.mu) := by
  rw [partialU_def]
  have hfun : (fun r ↦ hivRhs p 0 t (Function.update u 0 r)) =
      (fun r ↦ -infectionTerm p (Function.update u 0 r) - p.mu * r) := by
    funext r; simp [hivRhs]
  rw [hfun]
  have hd : HasDerivAt (fun r ↦ -infectionTerm p (Function.update u 0 r) - p.mu * r)
      (-(p.beta * p.c * u 1 * (u 1 + u 2) / (totalPop u) ^ 2) - p.mu * 1) (u 0) :=
    ((hasDerivAt_infectionTerm_zero p u hS).neg).sub ((hasDerivAt_id (u 0)).const_mul p.mu)
  rw [hd.deriv]
  ring

/-- Partial derivative $\partial_{u^2} f_1(t, u)$. -/
theorem partialU_hivRhs_0_1 (p : HIVParameters) (t : ℝ) (u : Fin 3 → ℝ)
    (hS : totalPop u ≠ 0) :
    partialU (hivRhs p 0) 1 t u = -(p.beta * p.c * u 0 * (u 0 + u 2) / (totalPop u) ^ 2) := by
  rw [partialU_def]
  have hfun : (fun r ↦ hivRhs p 0 t (Function.update u 1 r)) =
      (fun r ↦ -infectionTerm p (Function.update u 1 r) - p.mu * u 0) := by
    funext r; simp [hivRhs]
  rw [hfun]
  have hd : HasDerivAt (fun r ↦ -infectionTerm p (Function.update u 1 r) - p.mu * u 0)
      (-(p.beta * p.c * u 0 * (u 0 + u 2) / (totalPop u) ^ 2)) (u 1) :=
    ((hasDerivAt_infectionTerm_one p u hS).neg).sub_const (p.mu * u 0)
  exact hd.deriv

/-- Partial derivative $\partial_{u^3} f_1(t, u)$. -/
theorem partialU_hivRhs_0_2 (p : HIVParameters) (t : ℝ) (u : Fin 3 → ℝ)
    (hS : totalPop u ≠ 0) :
    partialU (hivRhs p 0) 2 t u = p.beta * p.c * u 0 * u 1 / (totalPop u) ^ 2 := by
  rw [partialU_def]
  have hfun : (fun r ↦ hivRhs p 0 t (Function.update u 2 r)) =
      (fun r ↦ -infectionTerm p (Function.update u 2 r) - p.mu * u 0) := by
    funext r; simp [hivRhs]
  rw [hfun]
  have hd : HasDerivAt (fun r ↦ -infectionTerm p (Function.update u 2 r) - p.mu * u 0)
      (- -(p.beta * p.c * u 0 * u 1 / (totalPop u) ^ 2)) (u 2) :=
    ((hasDerivAt_infectionTerm_two p u hS).neg).sub_const (p.mu * u 0)
  rw [hd.deriv]
  ring

/-- Partial derivative $\partial_{u^1} f_2(t, u)$. -/
theorem partialU_hivRhs_1_0 (p : HIVParameters) (t : ℝ) (u : Fin 3 → ℝ)
    (hS : totalPop u ≠ 0) :
    partialU (hivRhs p 1) 0 t u = p.beta * p.c * u 1 * (u 1 + u 2) / (totalPop u) ^ 2 := by
  rw [partialU_def]
  have hfun : (fun r ↦ hivRhs p 1 t (Function.update u 0 r)) =
      (fun r ↦ infectionTerm p (Function.update u 0 r) - (p.nu + p.mu) * u 1) := by
    funext r; simp [hivRhs]
  rw [hfun]
  have hd : HasDerivAt (fun r ↦ infectionTerm p (Function.update u 0 r) - (p.nu + p.mu) * u 1)
      (p.beta * p.c * u 1 * (u 1 + u 2) / (totalPop u) ^ 2) (u 0) :=
    (hasDerivAt_infectionTerm_zero p u hS).sub_const _
  exact hd.deriv

/-- Partial derivative $\partial_{u^2} f_2(t, u)$. -/
theorem partialU_hivRhs_1_1 (p : HIVParameters) (t : ℝ) (u : Fin 3 → ℝ)
    (hS : totalPop u ≠ 0) :
    partialU (hivRhs p 1) 1 t u =
      p.beta * p.c * u 0 * (u 0 + u 2) / (totalPop u) ^ 2 - (p.nu + p.mu) := by
  rw [partialU_def]
  have hfun : (fun r ↦ hivRhs p 1 t (Function.update u 1 r)) =
      (fun r ↦ infectionTerm p (Function.update u 1 r) - (p.nu + p.mu) * r) := by
    funext r; simp [hivRhs]
  rw [hfun]
  have hd : HasDerivAt (fun r ↦ infectionTerm p (Function.update u 1 r) - (p.nu + p.mu) * r)
      (p.beta * p.c * u 0 * (u 0 + u 2) / (totalPop u) ^ 2 - (p.nu + p.mu) * 1) (u 1) :=
    (hasDerivAt_infectionTerm_one p u hS).sub ((hasDerivAt_id (u 1)).const_mul (p.nu + p.mu))
  rw [hd.deriv]
  ring

/-- Partial derivative $\partial_{u^3} f_2(t, u)$. -/
theorem partialU_hivRhs_1_2 (p : HIVParameters) (t : ℝ) (u : Fin 3 → ℝ)
    (hS : totalPop u ≠ 0) :
    partialU (hivRhs p 1) 2 t u = -(p.beta * p.c * u 0 * u 1 / (totalPop u) ^ 2) := by
  rw [partialU_def]
  have hfun : (fun r ↦ hivRhs p 1 t (Function.update u 2 r)) =
      (fun r ↦ infectionTerm p (Function.update u 2 r) - (p.nu + p.mu) * u 1) := by
    funext r; simp [hivRhs]
  rw [hfun]
  have hd : HasDerivAt (fun r ↦ infectionTerm p (Function.update u 2 r) - (p.nu + p.mu) * u 1)
      (-(p.beta * p.c * u 0 * u 1 / (totalPop u) ^ 2)) (u 2) :=
    (hasDerivAt_infectionTerm_two p u hS).sub_const _
  exact hd.deriv

/-- Partial derivative $\partial_{u^1} f_3(t, u)$. -/
theorem partialU_hivRhs_2_0 (p : HIVParameters) (t : ℝ) (u : Fin 3 → ℝ) :
    partialU (hivRhs p 2) 0 t u = 0 := by
  rw [partialU_def]
  have hfun : (fun r ↦ hivRhs p 2 t (Function.update u 0 r)) =
      (fun _ ↦ p.nu * u 1 - (p.mu + p.beta * p.c) * u 2) := by
    funext r; simp [hivRhs]
  rw [hfun, deriv_const]

/-- Partial derivative $\partial_{u^2} f_3(t, u)$. -/
theorem partialU_hivRhs_2_1 (p : HIVParameters) (t : ℝ) (u : Fin 3 → ℝ) :
    partialU (hivRhs p 2) 1 t u = p.nu := by
  rw [partialU_def]
  have hfun : (fun r ↦ hivRhs p 2 t (Function.update u 1 r)) =
      (fun r ↦ p.nu * r - (p.mu + p.beta * p.c) * u 2) := by
    funext r; simp [hivRhs]
  rw [hfun]
  have hd : HasDerivAt (fun r ↦ p.nu * r - (p.mu + p.beta * p.c) * u 2) (p.nu * 1) (u 1) :=
    ((hasDerivAt_id (u 1)).const_mul p.nu).sub_const ((p.mu + p.beta * p.c) * u 2)
  rw [hd.deriv]
  ring

/-- Partial derivative $\partial_{u^3} f_3(t, u)$. -/
theorem partialU_hivRhs_2_2 (p : HIVParameters) (t : ℝ) (u : Fin 3 → ℝ) :
    partialU (hivRhs p 2) 2 t u = -(p.mu + p.beta * p.c) := by
  rw [partialU_def]
  have hfun : (fun r ↦ hivRhs p 2 t (Function.update u 2 r)) =
      (fun r ↦ p.nu * u 1 - (p.mu + p.beta * p.c) * r) := by
    funext r; simp [hivRhs]
  rw [hfun]
  have hd : HasDerivAt (fun r ↦ p.nu * u 1 - (p.mu + p.beta * p.c) * r)
      (-((p.mu + p.beta * p.c) * 1)) (u 2) :=
    ((hasDerivAt_id (u 2)).const_mul (p.mu + p.beta * p.c)).const_sub (p.nu * u 1)
  rw [hd.deriv]
  ring

/-- Formal Lagrangian $L = v^1 F_1 + v^2 F_2 + v^3 F_3$ for Anderson's HIV model (Equations (3.8)
and (4.10)). -/
@[expose]
noncomputable def hivLagrangian (p : HIVParameters) (t : ℝ) (u v du : Fin 3 → ℝ) : ℝ :=
  formalLagrangian (hivODE p) t u v du

/-- Explicit right-hand side for $dv^1/dt$ in the adjoint system (Equation (4.3), line 282). -/
@[expose]
noncomputable def hivAdjointRhs1 (p : HIVParameters) (u v : Fin 3 → ℝ) : ℝ :=
  v 0 * (u 1 * p.beta * p.delta / totalPop u -
      u 0 * u 1 * p.beta * p.delta / (totalPop u) ^ 2 + p.mu) -
    v 1 * u 1 * (u 1 + u 2) * p.beta * p.delta / (totalPop u) ^ 2

/-- Explicit right-hand side for $dv^2/dt$ in the adjoint system (Equation (4.3), line 283). -/
@[expose]
noncomputable def hivAdjointRhs2 (p : HIVParameters) (u v : Fin 3 → ℝ) : ℝ :=
  v 1 * (p.mu + p.nu - u 0 * (u 0 + u 2) * p.beta * p.delta / (totalPop u) ^ 2) +
    v 0 * u 0 * (u 0 + u 2) * p.beta * p.delta / (totalPop u) ^ 2 - v 2 * p.nu

/-- Explicit right-hand side for $dv^3/dt$ in the adjoint system (Equation (4.3), line 284). -/
@[expose]
noncomputable def hivAdjointRhs3 (p : HIVParameters) (u v : Fin 3 → ℝ) : ℝ :=
  v 2 * p.alpha - v 0 * u 0 * u 1 * p.beta * p.delta / (totalPop u) ^ 2 +
    v 1 * u 0 * u 1 * p.beta * p.delta / (totalPop u) ^ 2

/-- Partial derivative $\partial_{u^\alpha} F_\beta$ for `hivODE`. -/
theorem partialU1_hivODE_eq (p : HIVParameters) (β α : Fin 3) (t : ℝ) (u du : Fin 3 → ℝ) :
    partialU1 ((hivODE p).residual β) α t u du = -partialU (hivRhs p β) α t u := by
  rw [partialU1_def, partialU_def]
  have hfun : (fun r ↦ (hivODE p).residual β t (Function.update u α r) du) =
      (fun r ↦ du β + (-hivRhs p β t (Function.update u α r))) := by
    funext r
    simp only [hivODE]
    ring
  rw [hfun, deriv_const_add]
  exact deriv.neg

/-- Partial derivative $\partial_{\dot{u}^\alpha} F_\beta = \delta_{\beta\alpha}$ for `hivODE`. -/
theorem partialDU_hivODE_eq (p : HIVParameters) (β α : Fin 3) (t : ℝ) (u du : Fin 3 → ℝ) :
    partialDU ((hivODE p).residual β) α t u du = if β = α then 1 else 0 := by
  rw [partialDU_def]
  by_cases hβα : β = α
  · subst hβα
    have hfun : (fun r ↦ (hivODE p).residual β t u (Function.update du β r)) =
        (fun r ↦ r - hivRhs p β t u) := by
      funext r; simp [hivODE]
    rw [hfun]
    simp
  · have hfun : (fun r ↦ (hivODE p).residual β t u (Function.update du α r)) =
        (fun _ ↦ du β - hivRhs p β t u) := by
      funext r; simp [hivODE, Function.update, hβα]
    rw [hfun, deriv_const, ite_eq_right]
    intro h
    exact absurd h hβα

private lemma adjointResidual_hivODE_simp (p : HIVParameters) (α : Fin 3)
    (t : ℝ) (u v du dv ddu : Fin 3 → ℝ) :
    adjointResidual (hivODE p) α t u v du dv ddu =
      -(v 0 * partialU (hivRhs p 0) α t u + v 1 * partialU (hivRhs p 1) α t u +
        v 2 * partialU (hivRhs p 2) α t u) - dv α := by
  simp only [adjointResidual, partialU1_hivODE_eq, partialDU_hivODE_eq, Fin.sum_univ_three]
  have htd : ∀ β : Fin 3,
      totalDeriv1 (fun _ _ _ ↦ if β = α then (1 : ℝ) else 0) t u du ddu = 0 := by
    intro β
    simp [totalDeriv1_def, partialT1_def, partialU1_def, partialDU_def]
  simp only [htd, mul_zero, add_zero, sub_zero]
  rcases α with ⟨_ | _ | _ | n, hn⟩
  · simp; ring
  · simp; ring
  · simp; ring
  · omega

/-- Equivalence between the first Euler–Lagrange adjoint equation $F_1^* = 0$ (Equation (4.1)) and
the explicit ODE for $dv^1/dt$ in Equation (4.3). -/
theorem hivAdjointResidual_zero_eq (p : HIVParameters) (t : ℝ) (u v du dv ddu : Fin 3 → ℝ)
    (hS : totalPop u ≠ 0) :
    adjointResidual (hivODE p) 0 t u v du dv ddu = 0 ↔ dv 0 = hivAdjointRhs1 p u v := by
  rw [adjointResidual_hivODE_simp, partialU_hivRhs_0_0 p t u hS, partialU_hivRhs_1_0 p t u hS,
    partialU_hivRhs_2_0]
  have hid : -(v 0 * -(p.beta * p.c * u 1 * (u 1 + u 2) / (totalPop u) ^ 2 + p.mu) +
      v 1 * (p.beta * p.c * u 1 * (u 1 + u 2) / (totalPop u) ^ 2) + v 2 * 0) =
      hivAdjointRhs1 p u v := by
    simp only [hivAdjointRhs1, HIVParameters.delta]
    rw [totalPop_def]
    field_simp
    ring
  rw [hid]
  constructor <;> intro h <;> linarith

/-- Equivalence between the second Euler–Lagrange adjoint equation $F_2^* = 0$ (Equation (4.1)) and
the explicit ODE for $dv^2/dt$ in Equation (4.3). -/
theorem hivAdjointResidual_one_eq (p : HIVParameters) (t : ℝ) (u v du dv ddu : Fin 3 → ℝ)
    (hS : totalPop u ≠ 0) :
    adjointResidual (hivODE p) 1 t u v du dv ddu = 0 ↔ dv 1 = hivAdjointRhs2 p u v := by
  rw [adjointResidual_hivODE_simp, partialU_hivRhs_0_1 p t u hS, partialU_hivRhs_1_1 p t u hS,
    partialU_hivRhs_2_1]
  have hid : -(v 0 * -(p.beta * p.c * u 0 * (u 0 + u 2) / (totalPop u) ^ 2) +
      v 1 * (p.beta * p.c * u 0 * (u 0 + u 2) / (totalPop u) ^ 2 - (p.nu + p.mu)) +
      v 2 * p.nu) = hivAdjointRhs2 p u v := by
    simp only [hivAdjointRhs2, HIVParameters.delta]
    ring
  rw [hid]
  constructor <;> intro h <;> linarith

/-- Equivalence between the third Euler–Lagrange adjoint equation $F_3^* = 0$ (Equation (4.1)) and
the explicit ODE for $dv^3/dt$ in Equation (4.3). -/
theorem hivAdjointResidual_two_eq (p : HIVParameters) (t : ℝ) (u v du dv ddu : Fin 3 → ℝ)
    (hS : totalPop u ≠ 0) :
    adjointResidual (hivODE p) 2 t u v du dv ddu = 0 ↔ dv 2 = hivAdjointRhs3 p u v := by
  rw [adjointResidual_hivODE_simp, partialU_hivRhs_0_2 p t u hS, partialU_hivRhs_1_2 p t u hS,
    partialU_hivRhs_2_2]
  have hid : -(v 0 * (p.beta * p.c * u 0 * u 1 / (totalPop u) ^ 2) +
      v 1 * -(p.beta * p.c * u 0 * u 1 / (totalPop u) ^ 2) +
      v 2 * -(p.mu + p.beta * p.c)) = hivAdjointRhs3 p u v := by
    simp only [hivAdjointRhs3, HIVParameters.delta, HIVParameters.alpha]
    ring
  rw [hid]
  constructor <;> intro h <;> linarith

end PartialDerivativesAndAdjoint

end Papers.arxiv_1904_02925
