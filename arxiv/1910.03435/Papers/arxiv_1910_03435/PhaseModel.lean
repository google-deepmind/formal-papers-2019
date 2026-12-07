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

public import PaperLib.Dynamics.PhaseReduction.DelayedCharacteristic
public import PaperLib.Dynamics.PhaseReduction.DelayedLocking
public import PaperLib.Dynamics.PhaseReduction.DelayedReduction
public import PaperLib.Dynamics.PhaseReduction.DelayedSpectrum
public import Papers.arxiv_1910_03435.Stability
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Order.IntermediateValue

/-!
# Physical Oscillator System, Phase Model, and Phase-Locked States

This module formalizes Sections 1--2 (Eqs. (13)--(28), Proposition 2.1, and Remark 2.1) of Isam
Al-Darabsah and Sue Ann Campbell, *"A Phase Model with Large Time Delayed Coupling"*
(`arXiv:1910.03435v4`), in Lean with standard Lean axioms. The Appendix A perturbation and
Fredholm-orthogonality phase reduction is formalized in `Papers.arxiv_1910_03435.PhaseReduction`.

## Main declarations

- `Papers.arxiv_1910_03435.IsUncoupledOscillatorSol`,
  `Papers.arxiv_1910_03435.IsFullDelayedPairSol`,
  `Papers.arxiv_1910_03435.isFullDelayedPairSol_zero_coupling`: uncoupled limit-cycle ODEs and
  weakly coupled delayed oscillator pairs on real inner-product spaces.
- `Papers.arxiv_1910_03435.interactionFunH`,
  `Papers.arxiv_1910_03435.periodic_interactionFunH`,
  `Papers.arxiv_1910_03435.hasDerivAt_interactionFunH`,
  `Papers.arxiv_1910_03435.contDiff_interactionFunH`: delayed phase interaction function $H$,
  $2\pi$-periodicity, integral-sign differentiation, and $C^n$ regularity (including $n = \infty$).
- `Papers.arxiv_1910_03435.IsPhaseModelSol`, `Papers.arxiv_1910_03435.isPhaseModelSol_iff`,
  `Papers.arxiv_1910_03435.totalOscillatorPhase`,
  `Papers.arxiv_1910_03435.totalOscillatorPhase_sub`,
  `Papers.arxiv_1910_03435.isPhaseModelSol_iff_totalPhaseSol`: reduced delayed phase model with
  rescaled delay $\eta = \varepsilon\Omega\tau$, total oscillator phase reconstruction, and
  equivalence with the fast-time total-phase ODEs.
- `Papers.arxiv_1910_03435.phaseLockedAnsatz`, `Papers.arxiv_1910_03435.lockResidualF`,
  `Papers.arxiv_1910_03435.IsPhaseLockedState`,
  `Papers.arxiv_1910_03435.isPhaseLockedState_iff_delayedPhaseLockResidual`,
  `Papers.arxiv_1910_03435.isPhaseModelSol_phaseLocked_iff`,
  `Papers.arxiv_1910_03435.isPhaseLockedState_iff_sub`,
  `Papers.arxiv_1910_03435.isPhaseLockedState_zero_iff`,
  `Papers.arxiv_1910_03435.isPhaseLockedState_pi_iff`: phase-locked ansatz, algebraic locking
  equations, and difference/in-phase/anti-phase reductions.
- `Papers.arxiv_1910_03435.exists_inPhase_freq_of_periodic`,
  `Papers.arxiv_1910_03435.exists_antiPhase_freq_of_periodic`,
  `Papers.arxiv_1910_03435.lockResidualFDerivOmega`,
  `Papers.arxiv_1910_03435.hasDerivAt_lockResidualF_omega`,
  `Papers.arxiv_1910_03435.exists_three_inPhase_freq_of_deriv_lt`,
  `Papers.arxiv_1910_03435.exists_three_antiPhase_freq_of_deriv_lt`,
  `Papers.arxiv_1910_03435.isPhaseLockedState_neg`,
  `Papers.arxiv_1910_03435.isPhaseLockedState_two_pi_sub`,
  `Papers.arxiv_1910_03435.prop_2_1`,
  `Papers.arxiv_1910_03435.remark_2_1_inPhase_antiPhase_period`: unconditional intermediate-value
  existence of in-phase and anti-phase frequencies, negative-slope multiplicity, out-of-phase
  pairing symmetry, Proposition 2.1, and Remark 2.1 waveform periodicity.

## Source correspondence

Corresponds to Sections 1--2 of `AC_I_arxiv_Final.tex` (`arXiv:1910.03435v4`):
- Eqs. (13)--(14): `totalOscillatorPhase`, `totalOscillatorPhase_sub`,
  `hasDerivAt_totalOscillatorPhase`, `isPhaseModelSol_iff_totalPhaseSol`.
- Eq. (16): `IsUncoupledOscillatorSol`, `isUncoupledOscillatorSol_iff`.
- Eq. (17): `IsFullDelayedPairSol`, `isFullDelayedPairSol_iff`,
  `isFullDelayedPairSol_zero_coupling`.
- Eq. (19): `interactionFunH`, `periodic_interactionFunH`, `hasDerivAt_interactionFunH`,
  `contDiff_interactionFunH`.
- Eq. (20): `IsPhaseModelSol`, `isPhaseModelSol_iff`.
- Eqs. (21)--(24): `phaseLockedAnsatz`, `lockResidualF`, `IsPhaseLockedState`,
  `isPhaseLockedState_iff_delayedPhaseLockResidual`, `isPhaseModelSol_phaseLocked_iff`.
- Eqs. (25)--(27): `isPhaseLockedState_iff_sub`, `isPhaseLockedState_zero_iff`,
  `isPhaseLockedState_pi_iff`.
- Eq. (28) and multiplicity: `exists_inPhase_freq_of_periodic`,
  `exists_antiPhase_freq_of_periodic`, `lockResidualFDerivOmega`, `hasDerivAt_lockResidualF_omega`,
  `exists_three_inPhase_freq_of_deriv_lt`, `exists_three_antiPhase_freq_of_deriv_lt`.
- Proposition 2.1 and Remark 2.1: `isPhaseLockedState_neg`, `isPhaseLockedState_two_pi_sub`,
  `prop_2_1`, `remark_2_1_inPhase_antiPhase_period`.
-/

@[expose] public section

open Filter Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_1910_03435

/-! ### Physical DDE, delayed phase interaction function, and phase model -/

section PhysicalAndPhaseModel

/-- Solution predicate for an uncoupled oscillator $\dot{X}(\rho) = F(X(\rho))$ on a real
normed space. -/
def IsUncoupledOscillatorSol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (X : ℝ → E) : Prop :=
  ∀ ρ : ℝ, HasDerivAt X (F (X ρ)) ρ

theorem isUncoupledOscillatorSol_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (X : ℝ → E) :
    IsUncoupledOscillatorSol F X = (∀ ρ : ℝ, HasDerivAt X (F (X ρ)) ρ) :=
  rfl

@[simp, grind =]
theorem isUncoupledOscillatorSol_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (X : ℝ → E) :
    IsUncoupledOscillatorSol F X ↔ ∀ ρ : ℝ, HasDerivAt X (F (X ρ)) ρ :=
  Iff.rfl

/-- Solution predicate for two identical weakly coupled oscillators interacting across a time
delay $\tau$:
$\dot{X}_1(\rho) = F(X_1(\rho)) + \varepsilon G(X_1(\rho), X_2(\rho - \tau))$ and
$\dot{X}_2(\rho) = F(X_2(\rho)) + \varepsilon G(X_2(\rho), X_1(\rho - \tau))$. -/
def IsFullDelayedPairSol {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → E) (G : E → E → E) (ε τ : ℝ) (X₁ X₂ : ℝ → E) : Prop :=
  Dynamics.IsDelayedCoupledOscillatorSol F F G G ε τ X₁ X₂

theorem isFullDelayedPairSol_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → E) (G : E → E → E) (ε τ : ℝ) (X₁ X₂ : ℝ → E) :
    IsFullDelayedPairSol F G ε τ X₁ X₂ =
      Dynamics.IsDelayedCoupledOscillatorSol F F G G ε τ X₁ X₂ :=
  rfl

@[simp, grind =]
theorem isFullDelayedPairSol_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → E) (G : E → E → E) (ε τ : ℝ) (X₁ X₂ : ℝ → E) :
    IsFullDelayedPairSol F G ε τ X₁ X₂ ↔
      ∀ ρ : ℝ,
        HasDerivAt X₁ (F (X₁ ρ) + ε • G (X₁ ρ) (X₂ (ρ - τ))) ρ ∧
        HasDerivAt X₂ (F (X₂ ρ) + ε • G (X₂ ρ) (X₁ (ρ - τ))) ρ :=
  Dynamics.isDelayedCoupledOscillatorSol_iff F F G G ε τ X₁ X₂

/-- At zero coupling ($\varepsilon = 0$), a solution pair of the coupled delayed system decouples
into two independent solutions of the uncoupled oscillator ODE. -/
theorem isFullDelayedPairSol_zero_coupling {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (F : E → E) (G : E → E → E) (τ : ℝ) (X₁ X₂ : ℝ → E) :
    IsFullDelayedPairSol F G 0 τ X₁ X₂ ↔
      IsUncoupledOscillatorSol F X₁ ∧ IsUncoupledOscillatorSol F X₂ := by
  rw [isFullDelayedPairSol_iff, isUncoupledOscillatorSol_iff, isUncoupledOscillatorSol_iff]
  simp only [zero_smul, add_zero, forall_and]

/-- Delayed phase interaction function
$H(\phi) = \frac{1}{2\pi} \int_0^{2\pi}
  \langle Z(\rho), G(\hat{X}(\rho), \hat{X}(\rho + \phi)) \rangle\,d\rho$
obtained by averaging the adjoint sensitivity $Z$ against the coupling vector field $G$ along a
$2\pi$-periodic limit cycle $\hat{X}$. -/
noncomputable def interactionFunH {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Z Xhat : ℝ → E) (G : E → E → E) (ϕ : ℝ) : ℝ :=
  Dynamics.pairwisePhaseCoupling Z Xhat G ϕ

theorem interactionFunH_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Z Xhat : ℝ → E) (G : E → E → E) :
    interactionFunH Z Xhat G = Dynamics.pairwisePhaseCoupling Z Xhat G :=
  rfl

@[simp, grind =]
theorem interactionFunH_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Z Xhat : ℝ → E) (G : E → E → E) (ϕ : ℝ) :
    interactionFunH Z Xhat G ϕ =
      Dynamics.phaseAverage (fun ρ ↦ ⟪Z ρ, G (Xhat ρ) (Xhat (ρ + ϕ))⟫) :=
  rfl

/-- When the limit-cycle parametrization $\hat{X}$ is $2\pi$-periodic, the delayed phase
interaction function `interactionFunH Z Xhat G` is $2\pi$-periodic. -/
theorem periodic_interactionFunH {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Z : ℝ → E) {Xhat : ℝ → E} (hXhat : Function.Periodic Xhat (2 * Real.pi))
    (G : E → E → E) :
    Function.Periodic (interactionFunH Z Xhat G) (2 * Real.pi) :=
  Dynamics.periodic_heteroPairwisePhaseCoupling Z Xhat hXhat G

/-- Differentiation under the integral sign for `interactionFunH` when $Z$, $\hat{X}$, and $G$
are $C^1$. -/
theorem hasDerivAt_interactionFunH {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Z Xhat : ℝ → E} {G : E → E → E}
    (hZ : ContDiff ℝ 1 Z) (hXhat : ContDiff ℝ 1 Xhat)
    (hG : ContDiff ℝ 1 (Function.uncurry G)) (ϕ : ℝ) :
    HasDerivAt (interactionFunH Z Xhat G)
      (Dynamics.phaseAverage (fun ρ ↦
        ⟪Z ρ, fderiv ℝ (G (Xhat ρ)) (Xhat (ρ + ϕ)) (deriv Xhat (ρ + ϕ))⟫)) ϕ :=
  Dynamics.hasDerivAt_pairwisePhaseCoupling hZ hXhat hG ϕ

/-- Higher-order parametric regularity ($C^n$, including $n = \infty$) of `interactionFunH` when
$Z$, $\hat{X}$, and $G$ are $C^n$. -/
theorem contDiff_interactionFunH {n : ℕ∞} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Z Xhat : ℝ → E} {G : E → E → E}
    (hZ : ContDiff ℝ n Z) (hXhat : ContDiff ℝ n Xhat)
    (hG : ContDiff ℝ n (Function.uncurry G)) :
    ContDiff ℝ n (interactionFunH Z Xhat G) :=
  Dynamics.contDiff_pairwisePhaseCoupling hZ hXhat hG

/-- Solution predicate for the reduced two-oscillator delayed phase deviation model
$\dot{\varphi}_1(t) = \frac{1}{\Omega} H(\varphi_2(t - \eta) - \varphi_1(t) - \Omega\tau)$,
$\dot{\varphi}_2(t) = \frac{1}{\Omega} H(\varphi_1(t - \eta) - \varphi_2(t) - \Omega\tau)$
with rescaled delay $\eta = \varepsilon\Omega\tau$. -/
def IsPhaseModelSol (Ω ε τ : ℝ) (H : ℝ → ℝ) (φ₁ φ₂ : ℝ → ℝ) : Prop :=
  Dynamics.IsDelayedPhasePairSol 0 0 (1 / Ω) (ε * Ω * τ)
    (fun x ↦ H (x - Ω * τ)) (fun x ↦ H (x - Ω * τ)) φ₁ φ₂

theorem isPhaseModelSol_def (Ω ε τ : ℝ) (H : ℝ → ℝ) (φ₁ φ₂ : ℝ → ℝ) :
    IsPhaseModelSol Ω ε τ H φ₁ φ₂ =
      Dynamics.IsDelayedPhasePairSol 0 0 (1 / Ω) (ε * Ω * τ)
        (fun x ↦ H (x - Ω * τ)) (fun x ↦ H (x - Ω * τ)) φ₁ φ₂ :=
  rfl

@[simp, grind =]
theorem isPhaseModelSol_iff (Ω ε τ : ℝ) (H : ℝ → ℝ) (φ₁ φ₂ : ℝ → ℝ) :
    IsPhaseModelSol Ω ε τ H φ₁ φ₂ ↔
      ∀ t : ℝ,
        HasDerivAt φ₁ ((1 / Ω) * H (φ₂ (t - ε * Ω * τ) - φ₁ t - Ω * τ)) t ∧
        HasDerivAt φ₂ ((1 / Ω) * H (φ₁ (t - ε * Ω * τ) - φ₂ t - Ω * τ)) t := by
  rw [isPhaseModelSol_def, Dynamics.isDelayedPhasePairSol_iff]
  simp only [zero_add]

/-- Total oscillator phase $\theta(\xi; \omega, \psi) = \Omega \xi + (\omega(\varepsilon\Omega\xi)
+ \psi)$ combining fast natural oscillation $\Omega\xi$ with slow phase deviation on slow time
$t = \varepsilon\Omega\xi$. -/
def totalOscillatorPhase (Ω ε ω ψ ξ : ℝ) : ℝ :=
  Ω * ξ + (ω * (ε * Ω * ξ) + ψ)

theorem totalOscillatorPhase_def (Ω ε ω ψ ξ : ℝ) :
    totalOscillatorPhase Ω ε ω ψ ξ = Ω * ξ + (ω * (ε * Ω * ξ) + ψ) :=
  rfl

@[simp, grind =]
theorem totalOscillatorPhase_apply (Ω ε ω ψ ξ : ℝ) :
    totalOscillatorPhase Ω ε ω ψ ξ = Ω * ξ + (ω * (ε * Ω * ξ) + ψ) :=
  rfl

/-- Along a phase-locked state with frequency deviation $\omega$ and phase shift $\psi$, the
difference between the total oscillator phases $\theta_2(\xi) - \theta_1(\xi)$ equals $\psi$ for
all fast times $\xi \in \mathbb{R}$. -/
theorem totalOscillatorPhase_sub (Ω ε ω ψ ξ : ℝ) :
    totalOscillatorPhase Ω ε ω ψ ξ - totalOscillatorPhase Ω ε ω 0 ξ = ψ := by
  simp only [totalOscillatorPhase_apply]
  ring

/-- Total phase difference between two oscillators with phase offsets $\psi_1$ and $\psi_2$. -/
theorem totalOscillatorPhase_sub_phase (Ω ε ω ψ₁ ψ₂ ξ : ℝ) :
    totalOscillatorPhase Ω ε ω ψ₂ ξ - totalOscillatorPhase Ω ε ω ψ₁ ξ = ψ₂ - ψ₁ := by
  simp only [totalOscillatorPhase_apply]
  ring

/-- Instantaneous angular frequency $\frac{d\theta}{d\xi} = \Omega + \varepsilon\Omega\omega$
along a linearly drifting phase deviation. -/
theorem hasDerivAt_totalOscillatorPhase (Ω ε ω ψ ξ : ℝ) :
    HasDerivAt (totalOscillatorPhase Ω ε ω ψ) (Ω + ε * Ω * ω) ξ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ Ω * x) Ω ξ := by
    simpa using (hasDerivAt_id ξ).const_mul Ω
  have h2 : HasDerivAt (fun x : ℝ ↦ (ω * (ε * Ω)) * x + ψ) (ω * (ε * Ω)) ξ := by
    simpa using ((hasDerivAt_id ξ).const_mul (ω * (ε * Ω))).add_const ψ
  have hadd := h1.add h2
  refine (hadd.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv (by ring)
  simp only [Pi.add_apply, totalOscillatorPhase_apply]
  ring

/-- Equivalence between the slow-time phase-deviation model `IsPhaseModelSol Ω ε τ H φ₁ φ₂` and
the fast-time total-phase differential equations for
$\theta_i(\xi) = \Omega \xi + \varphi_i(\varepsilon \Omega \xi)$ whenever $\varepsilon \neq 0$ and
$\Omega \neq 0$. -/
theorem isPhaseModelSol_iff_totalPhaseSol {Ω ε τ : ℝ} (hΩ : Ω ≠ 0) (hε : ε ≠ 0)
    (H φ₁ φ₂ : ℝ → ℝ) :
    let θ₁ : ℝ → ℝ := fun ξ ↦ Ω * ξ + φ₁ (ε * Ω * ξ)
    let θ₂ : ℝ → ℝ := fun ξ ↦ Ω * ξ + φ₂ (ε * Ω * ξ)
    (∀ ξ : ℝ,
      HasDerivAt θ₁ (Ω + ε * H (θ₂ (ξ - τ) - θ₁ ξ)) ξ ∧
      HasDerivAt θ₂ (Ω + ε * H (θ₁ (ξ - τ) - θ₂ ξ)) ξ) ↔
      IsPhaseModelSol Ω ε τ H φ₁ φ₂ := by
  intro θ₁ θ₂
  rw [isPhaseModelSol_iff]
  have hdiff_arg : ∀ ξ : ℝ,
      θ₂ (ξ - τ) - θ₁ ξ = φ₂ (ε * Ω * ξ - ε * Ω * τ) - φ₁ (ε * Ω * ξ) - Ω * τ := fun ξ ↦ by
    dsimp [θ₁, θ₂]; rw [show ε * Ω * (ξ - τ) = ε * Ω * ξ - ε * Ω * τ by ring]; ring
  have hdiff_arg' : ∀ ξ : ℝ,
      θ₁ (ξ - τ) - θ₂ ξ = φ₁ (ε * Ω * ξ - ε * Ω * τ) - φ₂ (ε * Ω * ξ) - Ω * τ := fun ξ ↦ by
    dsimp [θ₁, θ₂]; rw [show ε * Ω * (ξ - τ) = ε * Ω * ξ - ε * Ω * τ by ring]; ring
  have hεΩ : ε * Ω ≠ 0 := mul_ne_zero hε hΩ
  constructor
  · intro h t
    let ξ := (ε * Ω)⁻¹ * t
    have ht : ε * Ω * ξ = t := by simp only [ξ]; field_simp
    obtain ⟨h1, h2⟩ := h ξ
    have hinv : HasDerivAt (fun s : ℝ ↦ (ε * Ω)⁻¹ * s) (ε * Ω)⁻¹ t := by
      simpa using (hasDerivAt_id t).const_mul (ε * Ω)⁻¹
    have hΩs : HasDerivAt (fun s : ℝ ↦ Ω * ((ε * Ω)⁻¹ * s)) (Ω * (ε * Ω)⁻¹) t := by
      simpa [mul_assoc] using (hasDerivAt_id t).const_mul (Ω * (ε * Ω)⁻¹)
    have hcomp1 : HasDerivAt (fun s : ℝ ↦ θ₁ ((ε * Ω)⁻¹ * s) - Ω * ((ε * Ω)⁻¹ * s))
        ((ε * Ω)⁻¹ * (Ω + ε * H (θ₂ (ξ - τ) - θ₁ ξ)) - Ω * (ε * Ω)⁻¹) t :=
      (((h1.scomp t hinv).sub hΩs).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by rw [smul_eq_mul])
    have hcomp2 : HasDerivAt (fun s : ℝ ↦ θ₂ ((ε * Ω)⁻¹ * s) - Ω * ((ε * Ω)⁻¹ * s))
        ((ε * Ω)⁻¹ * (Ω + ε * H (θ₁ (ξ - τ) - θ₂ ξ)) - Ω * (ε * Ω)⁻¹) t :=
      (((h2.scomp t hinv).sub hΩs).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by rw [smul_eq_mul])
    have hfun1 : (fun s : ℝ ↦ θ₁ ((ε * Ω)⁻¹ * s) - Ω * ((ε * Ω)⁻¹ * s)) = φ₁ := funext fun s ↦ by
      dsimp [θ₁]; rw [show ε * Ω * ((ε * Ω)⁻¹ * s) = s by field_simp]; ring
    have hfun2 : (fun s : ℝ ↦ θ₂ ((ε * Ω)⁻¹ * s) - Ω * ((ε * Ω)⁻¹ * s)) = φ₂ := funext fun s ↦ by
      dsimp [θ₂]; rw [show ε * Ω * ((ε * Ω)⁻¹ * s) = s by field_simp]; ring
    rw [hfun1, hdiff_arg ξ, ht] at hcomp1
    rw [hfun2, hdiff_arg' ξ, ht] at hcomp2
    exact ⟨hcomp1.congr_deriv (by field_simp; ring), hcomp2.congr_deriv (by field_simp; ring)⟩
  · intro h ξ
    obtain ⟨h1, h2⟩ := h (ε * Ω * ξ)
    have hmul : HasDerivAt (fun r : ℝ ↦ ε * Ω * r) (ε * Ω) ξ := by
      simpa using (hasDerivAt_id ξ).const_mul (ε * Ω)
    have hΩr : HasDerivAt (fun r : ℝ ↦ Ω * r) Ω ξ := by
      simpa using (hasDerivAt_id ξ).const_mul Ω
    have hc1 := hΩr.add (h1.comp ξ hmul)
    have hc2 := hΩr.add (h2.comp ξ hmul)
    refine ⟨?_, ?_⟩
    · refine (hc1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      rw [hdiff_arg ξ]
      field_simp
    · refine (hc2.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      rw [hdiff_arg' ξ]
      field_simp

end PhysicalAndPhaseModel

/-! ### Phase-locked solutions, multiplicity, and pairing symmetry -/

section PhaseLockedSolutions

private theorem periodic_sub_const {H : ℝ → ℝ}
    (hH : Function.Periodic H (2 * Real.pi)) (c : ℝ) :
    Function.Periodic (fun x : ℝ ↦ H (x - c)) (2 * Real.pi) := by
  intro x
  dsimp only
  have heq : x + 2 * Real.pi - c = (x - c) + 2 * Real.pi := by ring
  rw [heq, hH (x - c)]

private theorem contDiff_sub_const {n : WithTop ℕ∞} {H : ℝ → ℝ}
    (hH : ContDiff ℝ n H) (c : ℝ) :
    ContDiff ℝ n (fun x : ℝ ↦ H (x - c)) :=
  hH.comp (contDiff_id.sub contDiff_const)

/-- Linear phase-locked deviation ansatz $\varphi(t) = \omega t + \psi$ with frequency deviation
$\omega$ and phase offset $\psi$. -/
def phaseLockedAnsatz (ω ψ t : ℝ) : ℝ :=
  Dynamics.phaseLockedPhase ω ψ t

theorem phaseLockedAnsatz_def (ω ψ t : ℝ) :
    phaseLockedAnsatz ω ψ t = ω * t + ψ :=
  rfl

@[simp, grind =]
theorem phaseLockedAnsatz_apply (ω ψ t : ℝ) :
    phaseLockedAnsatz ω ψ t = ω * t + ψ :=
  rfl

/-- Derivative of the linear phase-locked ansatz $t \mapsto \omega t + \psi$. -/
theorem hasDerivAt_phaseLockedAnsatz (ω ψ t : ℝ) :
    HasDerivAt (phaseLockedAnsatz ω ψ) ω t :=
  Dynamics.hasDerivAt_phaseLockedPhase ω ψ t

/-- Algebraic phase-locking residual
$F(\omega, \psi) = \omega - \frac{1}{\Omega} H(\psi - \omega(\varepsilon\Omega\tau) - \Omega\tau)$.
-/
noncomputable def lockResidualF (Ω ε τ : ℝ) (H : ℝ → ℝ) (ω ψ : ℝ) : ℝ :=
  ω - (1 / Ω) * H (ψ - ω * (ε * Ω * τ) - Ω * τ)

theorem lockResidualF_def (Ω ε τ : ℝ) (H : ℝ → ℝ) (ω ψ : ℝ) :
    lockResidualF Ω ε τ H ω ψ = ω - (1 / Ω) * H (ψ - ω * (ε * Ω * τ) - Ω * τ) :=
  rfl

@[simp, grind =]
theorem lockResidualF_apply (Ω ε τ : ℝ) (H : ℝ → ℝ) (ω ψ : ℝ) :
    lockResidualF Ω ε τ H ω ψ = ω - (1 / Ω) * H (ψ - ω * (ε * Ω * τ) - Ω * τ) :=
  rfl

/-- Algebraic phase-locking system $F(\omega, \psi) = 0$ and $F(\omega, -\psi) = 0$ for a
frequency deviation $\omega$ and constant phase difference $\psi$. -/
def IsPhaseLockedState (Ω ε τ : ℝ) (H : ℝ → ℝ) (ω ψ : ℝ) : Prop :=
  lockResidualF Ω ε τ H ω ψ = 0 ∧ lockResidualF Ω ε τ H ω (-ψ) = 0

theorem isPhaseLockedState_def (Ω ε τ : ℝ) (H : ℝ → ℝ) (ω ψ : ℝ) :
    IsPhaseLockedState Ω ε τ H ω ψ =
      (lockResidualF Ω ε τ H ω ψ = 0 ∧ lockResidualF Ω ε τ H ω (-ψ) = 0) :=
  rfl

@[simp, grind =]
theorem isPhaseLockedState_iff (Ω ε τ : ℝ) (H : ℝ → ℝ) (ω ψ : ℝ) :
    IsPhaseLockedState Ω ε τ H ω ψ ↔
      lockResidualF Ω ε τ H ω ψ = 0 ∧ lockResidualF Ω ε τ H ω (-ψ) = 0 :=
  Iff.rfl

/-- Equivalence between `IsPhaseLockedState` and `Dynamics.delayedPhaseLockResidual` with
rescaled coupling strength $1 / \Omega$, rescaled delay $\eta = \varepsilon\Omega\tau$, and
phase-shifted interaction $x \mapsto H(x - \Omega\tau)$. -/
theorem isPhaseLockedState_iff_delayedPhaseLockResidual
    (Ω ε τ : ℝ) (H : ℝ → ℝ) (ω ψ : ℝ) :
    IsPhaseLockedState Ω ε τ H ω ψ ↔
      Dynamics.delayedPhaseLockResidual 0 0 (1 / Ω) (ε * Ω * τ)
        (fun x ↦ H (x - Ω * τ)) (fun x ↦ H (x - Ω * τ)) ω ψ := by
  rw [isPhaseLockedState_iff, Dynamics.delayedPhaseLockResidual_iff]
  simp only [lockResidualF_apply, zero_add, sub_eq_zero]

/-- The ansatz $\varphi_1(t) = \omega t$, $\varphi_2(t) = \omega t + \psi$ solves the delayed phase
model if and only if $(\omega, \psi)$ satisfies `IsPhaseLockedState`. -/
theorem isPhaseModelSol_phaseLocked_iff (Ω ε τ : ℝ) (H : ℝ → ℝ) (ω ψ : ℝ) :
    IsPhaseModelSol Ω ε τ H (phaseLockedAnsatz ω 0) (phaseLockedAnsatz ω ψ) ↔
      IsPhaseLockedState Ω ε τ H ω ψ := by
  rw [isPhaseModelSol_def, isPhaseLockedState_iff_delayedPhaseLockResidual]
  have h := Dynamics.isDelayedPhasePairSol_phaseLocked_iff 0 0 (1 / Ω) (ε * Ω * τ)
    (fun x ↦ H (x - Ω * τ)) (fun x ↦ H (x - Ω * τ)) ω 0 ψ
  rw [sub_zero] at h
  exact h

/-- Difference form of the phase-locking equations when $\Omega \neq 0$:
$H(\psi - \omega\eta - \Omega\tau) - H(-\psi - \omega\eta - \Omega\tau) = 0$ together with
$F(\omega, \psi) = 0$. -/
theorem isPhaseLockedState_iff_sub {Ω : ℝ} (hΩ : Ω ≠ 0) (ε τ : ℝ) (H : ℝ → ℝ) (ω ψ : ℝ) :
    IsPhaseLockedState Ω ε τ H ω ψ ↔
      H (ψ - ω * (ε * Ω * τ) - Ω * τ) - H (-ψ - ω * (ε * Ω * τ) - Ω * τ) = 0 ∧
        lockResidualF Ω ε τ H ω ψ = 0 := by
  rw [isPhaseLockedState_iff_delayedPhaseLockResidual, Dynamics.delayedPhaseLockResidual_iff_sub]
  have hinv : (1 / Ω) ≠ 0 := one_div_ne_zero hΩ
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have hmul : (1 / Ω) *
          (H (-ψ - ω * (ε * Ω * τ) - Ω * τ) - H (ψ - ω * (ε * Ω * τ) - Ω * τ)) = 0 := by
        linarith
      have hsub : H (-ψ - ω * (ε * Ω * τ) - Ω * τ) - H (ψ - ω * (ε * Ω * τ) - Ω * τ) = 0 :=
        (mul_eq_zero.mp hmul).resolve_left hinv
      linarith
    · rw [lockResidualF_apply, sub_eq_zero]
      rw [zero_add] at h2
      exact h2
  · rintro ⟨hsub, h2⟩
    rw [lockResidualF_apply, sub_eq_zero] at h2
    refine ⟨?_, ?_⟩
    · have heq : H (-ψ - ω * (ε * Ω * τ) - Ω * τ) = H (ψ - ω * (ε * Ω * τ) - Ω * τ) := by
        linarith
      rw [heq]
      ring
    · rw [zero_add]
      exact h2

/-- For in-phase locking ($\psi = 0$), the two locking equations coincide with $F(\omega, 0) = 0$.
-/
theorem isPhaseLockedState_zero_iff (Ω ε τ : ℝ) (H : ℝ → ℝ) (ω : ℝ) :
    IsPhaseLockedState Ω ε τ H ω 0 ↔ lockResidualF Ω ε τ H ω 0 = 0 := by
  simp only [isPhaseLockedState_iff, neg_zero, and_self]

/-- For anti-phase locking ($\psi = \pi$) with $2\pi$-periodic $H$, the two locking equations
coincide with $F(\omega, \pi) = 0$. -/
theorem isPhaseLockedState_pi_iff (Ω ε τ : ℝ) {H : ℝ → ℝ}
    (hH : Function.Periodic H (2 * Real.pi)) (ω : ℝ) :
    IsPhaseLockedState Ω ε τ H ω Real.pi ↔ lockResidualF Ω ε τ H ω Real.pi = 0 := by
  have hper : H (-Real.pi - ω * (ε * Ω * τ) - Ω * τ) =
      H (Real.pi - ω * (ε * Ω * τ) - Ω * τ) := by
    have hadd : -Real.pi - ω * (ε * Ω * τ) - Ω * τ + 2 * Real.pi =
        Real.pi - ω * (ε * Ω * τ) - Ω * τ := by ring
    have h := hH (-Real.pi - ω * (ε * Ω * τ) - Ω * τ)
    rw [hadd] at h
    exact h.symm
  simp only [isPhaseLockedState_iff, lockResidualF_apply, hper, and_self]

/-- Unconditional intermediate-value existence of an in-phase ($\psi = 0$) frequency deviation
$\omega$ for any $\Omega \neq 0$ and any continuous $2\pi$-periodic interaction function $H$. -/
theorem exists_inPhase_freq_of_periodic {Ω : ℝ} (hΩ : Ω ≠ 0) (ε τ : ℝ) {H : ℝ → ℝ}
    (hH_cont : Continuous H) (hH_per : Function.Periodic H (2 * Real.pi)) :
    ∃ ω : ℝ, IsPhaseLockedState Ω ε τ H ω 0 := by
  have hcont : Continuous (fun x : ℝ ↦ H (x - Ω * τ)) :=
    hH_cont.comp (continuous_id.sub continuous_const)
  have hper : Function.Periodic (fun x : ℝ ↦ H (x - Ω * τ)) (2 * Real.pi) :=
    periodic_sub_const hH_per (Ω * τ)
  obtain ⟨ω, hω⟩ := Dynamics.exists_inPhase_freq_of_periodic 0 (1 / Ω) (ε * Ω * τ) hcont hper
  rw [Dynamics.delayedPhaseLockResidual_iff] at hω
  refine ⟨ω, (isPhaseLockedState_iff_sub hΩ ε τ H ω 0).mpr ⟨by simp, ?_⟩⟩
  rw [lockResidualF_apply, sub_eq_zero, ← zero_add ((1 / Ω) * _)]
  exact hω.1

/-- Unconditional intermediate-value existence of an anti-phase ($\psi = \pi$) frequency deviation
$\omega$ for any $\Omega \neq 0$ and any continuous $2\pi$-periodic interaction function $H$. -/
theorem exists_antiPhase_freq_of_periodic {Ω : ℝ} (hΩ : Ω ≠ 0) (ε τ : ℝ) {H : ℝ → ℝ}
    (hH_cont : Continuous H) (hH_per : Function.Periodic H (2 * Real.pi)) :
    ∃ ω : ℝ, IsPhaseLockedState Ω ε τ H ω Real.pi := by
  have hcont : Continuous (fun x : ℝ ↦ H (x - Ω * τ)) :=
    hH_cont.comp (continuous_id.sub continuous_const)
  have hper : Function.Periodic (fun x : ℝ ↦ H (x - Ω * τ)) (2 * Real.pi) :=
    periodic_sub_const hH_per (Ω * τ)
  obtain ⟨ω, hω⟩ := Dynamics.exists_antiPhase_freq_of_periodic 0 (1 / Ω) (ε * Ω * τ) hcont hper
  rw [Dynamics.delayedPhaseLockResidual_iff] at hω
  refine ⟨ω, (isPhaseLockedState_iff_sub hΩ ε τ H ω Real.pi).mpr ⟨?_, ?_⟩⟩
  · have hadd : -Real.pi - ω * (ε * Ω * τ) - Ω * τ + 2 * Real.pi =
        Real.pi - ω * (ε * Ω * τ) - Ω * τ := by ring
    have h := hH_per (-Real.pi - ω * (ε * Ω * τ) - Ω * τ)
    rw [hadd] at h
    rw [h, sub_self]
  · rw [lockResidualF_apply, sub_eq_zero, ← zero_add ((1 / Ω) * _)]
    exact hω.1

/-- Partial derivative $\partial_\omega F(\omega, \psi) = 1 + \varepsilon\tau H'(\psi -
\omega(\varepsilon\Omega\tau) - \Omega\tau)$ of the algebraic locking map with respect to $\omega$.
-/
noncomputable def lockResidualFDerivOmega (Ω ε τ : ℝ) (H : ℝ → ℝ) (ω ψ : ℝ) : ℝ :=
  1 + ε * τ * deriv H (ψ - ω * (ε * Ω * τ) - Ω * τ)

theorem lockResidualFDerivOmega_def (Ω ε τ : ℝ) (H : ℝ → ℝ) (ω ψ : ℝ) :
    lockResidualFDerivOmega Ω ε τ H ω ψ =
      1 + ε * τ * deriv H (ψ - ω * (ε * Ω * τ) - Ω * τ) :=
  rfl

@[simp, grind =]
theorem lockResidualFDerivOmega_apply (Ω ε τ : ℝ) (H : ℝ → ℝ) (ω ψ : ℝ) :
    lockResidualFDerivOmega Ω ε τ H ω ψ =
      1 + ε * τ * deriv H (ψ - ω * (ε * Ω * τ) - Ω * τ) :=
  rfl

/-- Differentiation of $\omega \mapsto F(\omega, \psi)$ when $\Omega \neq 0$ and $H$ is
differentiable at $\psi - \omega(\varepsilon\Omega\tau) - \Omega\tau$. -/
theorem hasDerivAt_lockResidualF_omega {Ω : ℝ} (hΩ : Ω ≠ 0) (ε τ : ℝ) {H : ℝ → ℝ}
    {ω ψ : ℝ} (hH : DifferentiableAt ℝ H (ψ - ω * (ε * Ω * τ) - Ω * τ)) :
    HasDerivAt (fun x : ℝ ↦ lockResidualF Ω ε τ H x ψ)
      (lockResidualFDerivOmega Ω ε τ H ω ψ) ω := by
  let g : ℝ → ℝ := fun x ↦ ψ - x * (ε * Ω * τ) - Ω * τ
  have hg : HasDerivAt g (-(ε * Ω * τ)) ω := by
    have h1 : HasDerivAt (fun x : ℝ ↦ ψ - x * (ε * Ω * τ)) (-(ε * Ω * τ)) ω := by
      simpa using ((hasDerivAt_id ω).mul_const (ε * Ω * τ)).const_sub ψ
    simpa [g] using h1.sub_const (Ω * τ)
  have hcomp : HasDerivAt (fun x : ℝ ↦ H (g x)) (deriv H (g ω) * (-(ε * Ω * τ))) ω :=
    hH.hasDerivAt.comp ω hg
  have hsub : HasDerivAt (fun x : ℝ ↦ x - (1 / Ω) * H (g x))
      (1 - (1 / Ω) * (deriv H (g ω) * (-(ε * Ω * τ)))) ω :=
    (hasDerivAt_id ω).sub (hcomp.const_mul (1 / Ω))
  have hfun : (fun x : ℝ ↦ x - (1 / Ω) * H (g x)) =
      fun x : ℝ ↦ lockResidualF Ω ε τ H x ψ := by
    ext x
    rfl
  rw [hfun] at hsub
  refine hsub.congr_deriv ?_
  rw [lockResidualFDerivOmega_def]
  change 1 - (1 / Ω) * (deriv H (ψ - ω * (ε * Ω * τ) - Ω * τ) * (-(ε * Ω * τ))) =
    1 + ε * τ * deriv H (ψ - ω * (ε * Ω * τ) - Ω * τ)
  field_simp [hΩ]
  ring

/-- Negative-slope multiplicity for in-phase states ($\psi = 0$): if $H$ is $C^1$ and
$2\pi$-periodic, $\Omega \neq 0$, and at some in-phase solution $\overline{\omega}$ we have
$\partial_\omega F(\overline{\omega}, 0) < 0$, then there exist at least three distinct in-phase
frequency deviations $\omega_1 < \overline{\omega} < \omega_2$. -/
theorem exists_three_inPhase_freq_of_deriv_lt {Ω : ℝ} (hΩ : Ω ≠ 0)
    (ε τ ω₀ : ℝ) {H : ℝ → ℝ}
    (hH_c1 : ContDiff ℝ 1 H) (hH_per : Function.Periodic H (2 * Real.pi))
    (hroot : IsPhaseLockedState Ω ε τ H ω₀ 0)
    (hderiv : lockResidualFDerivOmega Ω ε τ H ω₀ 0 < 0) :
    ∃ ω₁ ω₂ : ℝ, ω₁ < ω₀ ∧ ω₀ < ω₂ ∧
      IsPhaseLockedState Ω ε τ H ω₁ 0 ∧
      IsPhaseLockedState Ω ε τ H ω₂ 0 := by
  let H_shift : ℝ → ℝ := fun x ↦ H (x - Ω * τ)
  have hH_c1' : ContDiff ℝ 1 H_shift := contDiff_sub_const hH_c1 (Ω * τ)
  have hH_per' : Function.Periodic H_shift (2 * Real.pi) := periodic_sub_const hH_per (Ω * τ)
  have hroot' := (isPhaseLockedState_iff_delayedPhaseLockResidual Ω ε τ H ω₀ 0).mp hroot
  have hderiv_eq : 1 + (1 / Ω) * (ε * Ω * τ) * deriv H_shift (-ω₀ * (ε * Ω * τ)) =
      lockResidualFDerivOmega Ω ε τ H ω₀ 0 := by
    have hd : deriv H_shift (-ω₀ * (ε * Ω * τ)) =
        deriv H (0 - ω₀ * (ε * Ω * τ) - Ω * τ) := by
      dsimp [H_shift]
      rw [deriv_comp_sub_const H (Ω * τ) (-ω₀ * (ε * Ω * τ))]
      ring_nf
    rw [lockResidualFDerivOmega_def, hd]
    field_simp [hΩ]
  have hderiv' : 1 + (1 / Ω) * (ε * Ω * τ) * deriv H_shift (-ω₀ * (ε * Ω * τ)) < 0 :=
    hderiv_eq ▸ hderiv
  obtain ⟨ω₁, ω₂, hlt₁, hlt₂, h₁, h₂⟩ :=
    Dynamics.exists_three_inPhase_freq_of_deriv_lt hH_c1' hH_per' hroot' hderiv'
  exact ⟨ω₁, ω₂, hlt₁, hlt₂,
    (isPhaseLockedState_iff_delayedPhaseLockResidual Ω ε τ H ω₁ 0).mpr h₁,
    (isPhaseLockedState_iff_delayedPhaseLockResidual Ω ε τ H ω₂ 0).mpr h₂⟩

/-- Negative-slope multiplicity for anti-phase states ($\psi = \pi$): if $H$ is $C^1$ and
$2\pi$-periodic, $\Omega \neq 0$, and at some anti-phase solution $\overline{\omega}$ we have
$\partial_\omega F(\overline{\omega}, \pi) < 0$, then there exist at least three distinct anti-phase
frequency deviations $\omega_1 < \overline{\omega} < \omega_2$. -/
theorem exists_three_antiPhase_freq_of_deriv_lt {Ω : ℝ} (hΩ : Ω ≠ 0)
    (ε τ ω₀ : ℝ) {H : ℝ → ℝ}
    (hH_c1 : ContDiff ℝ 1 H) (hH_per : Function.Periodic H (2 * Real.pi))
    (hroot : IsPhaseLockedState Ω ε τ H ω₀ Real.pi)
    (hderiv : lockResidualFDerivOmega Ω ε τ H ω₀ Real.pi < 0) :
    ∃ ω₁ ω₂ : ℝ, ω₁ < ω₀ ∧ ω₀ < ω₂ ∧
      IsPhaseLockedState Ω ε τ H ω₁ Real.pi ∧
      IsPhaseLockedState Ω ε τ H ω₂ Real.pi := by
  let H_shift : ℝ → ℝ := fun x ↦ H (x - Ω * τ)
  have hH_c1' : ContDiff ℝ 1 H_shift := contDiff_sub_const hH_c1 (Ω * τ)
  have hH_per' : Function.Periodic H_shift (2 * Real.pi) := periodic_sub_const hH_per (Ω * τ)
  have hroot' := (isPhaseLockedState_iff_delayedPhaseLockResidual Ω ε τ H ω₀ Real.pi).mp hroot
  have hderiv_eq : 1 + (1 / Ω) * (ε * Ω * τ) * deriv H_shift (Real.pi - ω₀ * (ε * Ω * τ)) =
      lockResidualFDerivOmega Ω ε τ H ω₀ Real.pi := by
    have hd : deriv H_shift (Real.pi - ω₀ * (ε * Ω * τ)) =
        deriv H (Real.pi - ω₀ * (ε * Ω * τ) - Ω * τ) := by
      dsimp [H_shift]
      rw [deriv_comp_sub_const H (Ω * τ) (Real.pi - ω₀ * (ε * Ω * τ))]
    rw [lockResidualFDerivOmega_def, hd]
    field_simp [hΩ]
  have hderiv' : 1 + (1 / Ω) * (ε * Ω * τ) * deriv H_shift (Real.pi - ω₀ * (ε * Ω * τ)) < 0 :=
    hderiv_eq ▸ hderiv
  obtain ⟨ω₁, ω₂, hlt₁, hlt₂, h₁, h₂⟩ :=
    Dynamics.exists_three_antiPhase_freq_of_deriv_lt hH_c1' hH_per' hroot' hderiv'
  exact ⟨ω₁, ω₂, hlt₁, hlt₂,
    (isPhaseLockedState_iff_delayedPhaseLockResidual Ω ε τ H ω₁ Real.pi).mpr h₁,
    (isPhaseLockedState_iff_delayedPhaseLockResidual Ω ε τ H ω₂ Real.pi).mpr h₂⟩

/-- Phase-negation pairing symmetry $\psi \mapsto -\psi$ of phase-locked states. -/
theorem isPhaseLockedState_neg (Ω ε τ : ℝ) (H : ℝ → ℝ) (ω ψ : ℝ) :
    IsPhaseLockedState Ω ε τ H ω (-ψ) ↔ IsPhaseLockedState Ω ε τ H ω ψ := by
  simp only [isPhaseLockedState_iff, neg_neg]
  exact and_comm

/-- Reflection pairing symmetry $\psi \mapsto 2\pi - \psi$ of phase-locked states when $H$ is
$2\pi$-periodic. -/
theorem isPhaseLockedState_two_pi_sub (Ω ε τ : ℝ) {H : ℝ → ℝ}
    (hH : Function.Periodic H (2 * Real.pi)) (ω ψ : ℝ) :
    IsPhaseLockedState Ω ε τ H ω (2 * Real.pi - ψ) ↔ IsPhaseLockedState Ω ε τ H ω ψ := by
  rw [isPhaseLockedState_iff_delayedPhaseLockResidual,
    isPhaseLockedState_iff_delayedPhaseLockResidual]
  exact Dynamics.delayedPhaseLockResidual_two_pi_sub 0 (1 / Ω) (ε * Ω * τ)
    (periodic_sub_const hH (Ω * τ)) ω ψ

/-- Existence and out-of-phase pairing of phase-locked solutions: for any $\Omega \neq 0$ and any
continuous $2\pi$-periodic interaction function $H$, both in-phase ($\psi^* = 0$) and anti-phase
($\psi^* = \pi$) solutions exist, and any out-of-phase solution $(\omega^*, \psi^*)$ with
$\psi^* \in (0, \pi)$ is paired with $(\omega^*, 2\pi - \psi^*)$ where
$2\pi - \psi^* \in (\pi, 2\pi)$. -/
theorem prop_2_1 {Ω : ℝ} (hΩ : Ω ≠ 0) (ε τ : ℝ) {H : ℝ → ℝ}
    (hH_cont : Continuous H) (hH_per : Function.Periodic H (2 * Real.pi)) :
    (∃ ω₀ : ℝ, lockResidualF Ω ε τ H ω₀ 0 = 0 ∧
      IsPhaseLockedState Ω ε τ H ω₀ 0 ∧
      IsPhaseModelSol Ω ε τ H (phaseLockedAnsatz ω₀ 0) (phaseLockedAnsatz ω₀ 0)) ∧
    (∃ ωpi : ℝ, lockResidualF Ω ε τ H ωpi Real.pi = 0 ∧
      IsPhaseLockedState Ω ε τ H ωpi Real.pi ∧
      IsPhaseModelSol Ω ε τ H (phaseLockedAnsatz ωpi 0) (phaseLockedAnsatz ωpi Real.pi)) ∧
    (∀ ω ψ : ℝ, ψ ∈ Set.Ioo 0 Real.pi →
      IsPhaseLockedState Ω ε τ H ω ψ →
      (2 * Real.pi - ψ) ∈ Set.Ioo Real.pi (2 * Real.pi) ∧
        IsPhaseLockedState Ω ε τ H ω (2 * Real.pi - ψ) ∧
        IsPhaseModelSol Ω ε τ H
          (phaseLockedAnsatz ω 0) (phaseLockedAnsatz ω (2 * Real.pi - ψ))) := by
  obtain ⟨ω₀, hω₀⟩ := exists_inPhase_freq_of_periodic hΩ ε τ hH_cont hH_per
  obtain ⟨ωpi, hωpi⟩ := exists_antiPhase_freq_of_periodic hΩ ε τ hH_cont hH_per
  refine ⟨⟨ω₀, (isPhaseLockedState_zero_iff Ω ε τ H ω₀).mp hω₀, hω₀,
      (isPhaseModelSol_phaseLocked_iff Ω ε τ H ω₀ 0).mpr hω₀⟩,
    ⟨ωpi, (isPhaseLockedState_pi_iff Ω ε τ hH_per ωpi).mp hωpi, hωpi,
      (isPhaseModelSol_phaseLocked_iff Ω ε τ H ωpi Real.pi).mpr hωpi⟩,
    fun ω ψ hψ hlock ↦ ?_⟩
  have hlock_refl : IsPhaseLockedState Ω ε τ H ω (2 * Real.pi - ψ) :=
    (isPhaseLockedState_two_pi_sub Ω ε τ hH_per ω ψ).mpr hlock
  exact ⟨Dynamics.two_pi_sub_mem_Ioo_pi_two_pi hψ.1 hψ.2, hlock_refl,
    (isPhaseModelSol_phaseLocked_iff Ω ε τ H ω (2 * Real.pi - ψ)).mpr hlock_refl⟩

/-- In-phase and anti-phase waveform periodicity: for a $2\pi$-periodic orbit parametrization
$\gamma : \mathbb{R} \to E$ evaluated along the total oscillator phases
$\theta_1(\xi) = \mathrm{totalOscillatorPhase}\,\Omega\,\varepsilon\,\omega\,0\,\xi$ and
$\theta_2(\xi) = \mathrm{totalOscillatorPhase}\,\Omega\,\varepsilon\,\omega\,\psi\,\xi$:
(1) for every in-phase state ($\psi = 2\pi k$, $k \in \mathbb{Z}$), the two oscillators share
identical waveforms $\gamma(\theta_2(\xi)) = \gamma(\theta_1(\xi))$ for all $\xi \in \mathbb{R}$;
(2) for the anti-phase state ($\psi = \pi$) with nonzero collective frequency
$\Omega_{\mathrm{tot}} = \Omega + \varepsilon\Omega\omega \neq 0$, the waveform
$\xi \mapsto \gamma(\theta_1(\xi))$ has period $2\pi / \Omega_{\mathrm{tot}}$ and the second
oscillator lags/leads by exactly one half-period:
$\gamma(\theta_2(\xi)) = \gamma(\theta_1(\xi + \pi / \Omega_{\mathrm{tot}}))$. -/
theorem remark_2_1_inPhase_antiPhase_period {E : Type*} {γ : ℝ → E}
    (hγ : Function.Periodic γ (2 * Real.pi)) (Ω ε ω : ℝ)
    (hΩtot : Ω + ε * Ω * ω ≠ 0) :
    (∀ (k : ℤ) (ξ : ℝ),
      γ (totalOscillatorPhase Ω ε ω ((k : ℝ) * (2 * Real.pi)) ξ) =
        γ (totalOscillatorPhase Ω ε ω 0 ξ)) ∧
    Function.Periodic (fun ξ ↦ γ (totalOscillatorPhase Ω ε ω 0 ξ))
      (2 * Real.pi / (Ω + ε * Ω * ω)) ∧
    (∀ ξ : ℝ,
      γ (totalOscillatorPhase Ω ε ω Real.pi ξ) =
        γ (totalOscillatorPhase Ω ε ω 0 (ξ + Real.pi / (Ω + ε * Ω * ω)))) := by
  refine ⟨fun k ξ ↦ ?_, fun ξ ↦ ?_, fun ξ ↦ ?_⟩
  · have heq : totalOscillatorPhase Ω ε ω ((k : ℝ) * (2 * Real.pi)) ξ =
        totalOscillatorPhase Ω ε ω 0 ξ + k * (2 * Real.pi) := by
      simp only [totalOscillatorPhase_apply]
      ring
    rw [heq]
    exact hγ.int_mul k (totalOscillatorPhase Ω ε ω 0 ξ)
  · dsimp only
    have heq : totalOscillatorPhase Ω ε ω 0 (ξ + 2 * Real.pi / (Ω + ε * Ω * ω)) =
        totalOscillatorPhase Ω ε ω 0 ξ + 2 * Real.pi := by
      simp only [totalOscillatorPhase_apply]
      have hmul : Ω * (ξ + 2 * Real.pi / (Ω + ε * Ω * ω)) +
          (ω * (ε * Ω * (ξ + 2 * Real.pi / (Ω + ε * Ω * ω))) + 0) =
          (Ω * ξ + ω * (ε * Ω * ξ)) +
            (Ω + ε * Ω * ω) * (2 * Real.pi / (Ω + ε * Ω * ω)) := by ring
      rw [hmul, mul_div_cancel₀ _ hΩtot]
      ring
    rw [heq, hγ (totalOscillatorPhase Ω ε ω 0 ξ)]
  · have heq : totalOscillatorPhase Ω ε ω 0 (ξ + Real.pi / (Ω + ε * Ω * ω)) =
        totalOscillatorPhase Ω ε ω Real.pi ξ := by
      simp only [totalOscillatorPhase_apply]
      have hmul : Ω * (ξ + Real.pi / (Ω + ε * Ω * ω)) +
          (ω * (ε * Ω * (ξ + Real.pi / (Ω + ε * Ω * ω))) + 0) =
          (Ω * ξ + ω * (ε * Ω * ξ)) +
            (Ω + ε * Ω * ω) * (Real.pi / (Ω + ε * Ω * ω)) := by ring
      rw [hmul, mul_div_cancel₀ _ hΩtot]
      ring
    rw [heq]

/-- Reflection pairing $\psi \mapsto 2\pi - \psi$ preserves the phase-locked equations and
exchanges the effective linearized coupling slopes $a$ and $b$. -/
theorem couplingSlope_pair_symmetry_of_phaseLocked (Ω ε τ : ℝ) {H : ℝ → ℝ}
    (hH : Function.Periodic H (2 * Real.pi)) (ω ψ : ℝ) :
    (IsPhaseLockedState Ω ε τ H ω (2 * Real.pi - ψ) ↔ IsPhaseLockedState Ω ε τ H ω ψ) ∧
    couplingSlopeA Ω (ε * Ω * τ) τ H ω (2 * Real.pi - ψ) =
      couplingSlopeB Ω (ε * Ω * τ) τ H ω ψ ∧
    couplingSlopeB Ω (ε * Ω * τ) τ H ω (2 * Real.pi - ψ) =
      couplingSlopeA Ω (ε * Ω * τ) τ H ω ψ := by
  have hsym := remark_3_1_pair_symmetry_of_periodic (Ω := Ω) (η := ε * Ω * τ) (τ := τ)
    (ω := ω) (ψ := ψ) hH
  exact ⟨isPhaseLockedState_two_pi_sub Ω ε τ hH ω ψ, hsym.1, hsym.2.1⟩

end PhaseLockedSolutions

end Papers.arxiv_1910_03435
