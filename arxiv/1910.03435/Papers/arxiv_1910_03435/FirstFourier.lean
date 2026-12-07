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

public import PaperLib.Dynamics.PhaseReduction.DelayedLocking
public import Papers.arxiv_1910_03435.Bifurcation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# First-Fourier-Mode Phase Interaction Reduction and Multiplicity Trichotomy

This module formalizes the first-Fourier-mode phase interaction analysis (Eqs. (38)--(42)) from
Section 3.1 of Isam Al-Darabsah and Sue Ann Campbell, *"A Phase Model with Large Time Delayed
Coupling"* (`arXiv:1910.03435v4`), in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_1910_03435.firstFourierH`, `Papers.arxiv_1910_03435.firstFourierA`,
  `Papers.arxiv_1910_03435.firstFourierB`: first-Fourier-mode interaction function and
  delay-shifted trigonometric coefficients $A(\omega), B(\omega)$.
- `Papers.arxiv_1910_03435.firstFourier_lock_eqs_iff`,
  `Papers.arxiv_1910_03435.firstFourier_inPhase_antiPhase_iff`,
  `Papers.arxiv_1910_03435.firstFourier_outOfPhase_cos_eq`,
  `Papers.arxiv_1910_03435.firstFourier_outOfPhase_trichotomy`,
  `Papers.arxiv_1910_03435.firstFourier_inPhase_antiPhase_deriv_eq_A`: locking equations,
  out-of-phase cosine formula, three-case out-of-phase multiplicity trichotomy, and derivative
  identities.
- `Papers.arxiv_1910_03435.exists_firstFourier_outOfPhase_witness`,
  `Papers.arxiv_1910_03435.exists_firstFourier_pitchfork_witness`: concrete large-delay
  out-of-phase and pitchfork bifurcation witnesses.

## Source correspondence

Corresponds to Section 3.1, Eqs. (38)--(42) of `AC_I_arxiv_Final.tex` (`arXiv:1910.03435v4`):
- `firstFourierH`, `firstFourierA`, `firstFourierB`, `firstFourier_lock_eqs_iff`,
  `firstFourier_inPhase_antiPhase_iff`, `firstFourier_outOfPhase_cos_eq`,
  `firstFourier_outOfPhase_trichotomy`, `firstFourier_inPhase_antiPhase_deriv_eq_A`,
  `exists_firstFourier_outOfPhase_witness`, `exists_firstFourier_pitchfork_witness`.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_1910_03435

/-! ### Section 3.1: First-Fourier-mode reduction -/

/-- First-Fourier-mode phase interaction function
$H(\phi) = a_0 + a_1 \cos\phi + b_1 \sin\phi$. -/
noncomputable def firstFourierH (a₀ a₁ b₁ ϕ : ℝ) : ℝ :=
  Dynamics.firstFourierCoupling a₀ a₁ b₁ ϕ

theorem firstFourierH_def (a₀ a₁ b₁ ϕ : ℝ) :
    firstFourierH a₀ a₁ b₁ ϕ = Dynamics.firstFourierCoupling a₀ a₁ b₁ ϕ := rfl

@[simp, grind =]
theorem firstFourierH_apply (a₀ a₁ b₁ ϕ : ℝ) :
    firstFourierH a₀ a₁ b₁ ϕ = a₀ + a₁ * Real.cos ϕ + b₁ * Real.sin ϕ := rfl

/-- Delay-shifted sine coefficient
$A(\omega) = b_1 \cos(\omega\eta + \Omega\tau) + a_1 \sin(\omega\eta + \Omega\tau)$
where $\eta = \varepsilon\Omega\tau$. -/
noncomputable def firstFourierA (Ω ε τ a₁ b₁ ω : ℝ) : ℝ :=
  b₁ * Real.cos (ω * (ε * Ω * τ) + Ω * τ) + a₁ * Real.sin (ω * (ε * Ω * τ) + Ω * τ)

theorem firstFourierA_def (Ω ε τ a₁ b₁ ω : ℝ) :
    firstFourierA Ω ε τ a₁ b₁ ω =
      b₁ * Real.cos (ω * (ε * Ω * τ) + Ω * τ) + a₁ * Real.sin (ω * (ε * Ω * τ) + Ω * τ) := rfl

@[simp, grind =]
theorem firstFourierA_apply (Ω ε τ a₁ b₁ ω : ℝ) :
    firstFourierA Ω ε τ a₁ b₁ ω =
      b₁ * Real.cos (ω * (ε * Ω * τ) + Ω * τ) + a₁ * Real.sin (ω * (ε * Ω * τ) + Ω * τ) := rfl

/-- Delay-shifted cosine coefficient
$B(\omega) = a_1 \cos(\omega\eta + \Omega\tau) - b_1 \sin(\omega\eta + \Omega\tau)$
where $\eta = \varepsilon\Omega\tau$. -/
noncomputable def firstFourierB (Ω ε τ a₁ b₁ ω : ℝ) : ℝ :=
  a₁ * Real.cos (ω * (ε * Ω * τ) + Ω * τ) - b₁ * Real.sin (ω * (ε * Ω * τ) + Ω * τ)

theorem firstFourierB_def (Ω ε τ a₁ b₁ ω : ℝ) :
    firstFourierB Ω ε τ a₁ b₁ ω =
      a₁ * Real.cos (ω * (ε * Ω * τ) + Ω * τ) - b₁ * Real.sin (ω * (ε * Ω * τ) + Ω * τ) := rfl

@[simp, grind =]
theorem firstFourierB_apply (Ω ε τ a₁ b₁ ω : ℝ) :
    firstFourierB Ω ε τ a₁ b₁ ω =
      a₁ * Real.cos (ω * (ε * Ω * τ) + Ω * τ) - b₁ * Real.sin (ω * (ε * Ω * τ) + Ω * τ) := rfl

private theorem firstFourierH_shift_eq (a₀ a₁ b₁ δ ϕ : ℝ) :
    firstFourierH a₀ a₁ b₁ (ϕ - δ) = Dynamics.firstFourierCoupling a₀
      (a₁ * Real.cos δ - b₁ * Real.sin δ) (a₁ * Real.sin δ + b₁ * Real.cos δ) ϕ := by
  simp only [firstFourierH_apply, Dynamics.firstFourierCoupling_apply, Real.cos_sub, Real.sin_sub]
  ring

private theorem firstFourier_lock_iff_delayedPhaseLockResidual
    (Ω ε τ a₀ a₁ b₁ ω ψ : ℝ) :
    (bifContourF Ω ε ψ (firstFourierH a₀ a₁ b₁) τ ω = 0 ∧
      bifContourF Ω ε (-ψ) (firstFourierH a₀ a₁ b₁) τ ω = 0) ↔
    Dynamics.delayedPhaseLockResidual 0 0 (1 / Ω) (ε * Ω * τ)
      (Dynamics.firstFourierCoupling a₀
        (a₁ * Real.cos (Ω * τ) - b₁ * Real.sin (Ω * τ))
        (a₁ * Real.sin (Ω * τ) + b₁ * Real.cos (Ω * τ)))
      (Dynamics.firstFourierCoupling a₀
        (a₁ * Real.cos (Ω * τ) - b₁ * Real.sin (Ω * τ))
        (a₁ * Real.sin (Ω * τ) + b₁ * Real.cos (Ω * τ))) ω ψ := by
  rw [Dynamics.delayedPhaseLockResidual_iff]
  simp only [bifContourF_apply, zero_add, ← firstFourierH_shift_eq]
  exact and_congr sub_eq_zero sub_eq_zero

private theorem firstFourier_shifted_A_eq (Ω ε τ a₁ b₁ ω : ℝ) :
    (a₁ * Real.cos (Ω * τ) - b₁ * Real.sin (Ω * τ)) * Real.sin (ω * (ε * Ω * τ)) +
      (a₁ * Real.sin (Ω * τ) + b₁ * Real.cos (Ω * τ)) * Real.cos (ω * (ε * Ω * τ)) =
      firstFourierA Ω ε τ a₁ b₁ ω := by
  simp only [firstFourierA_apply, Real.sin_add, Real.cos_add]; ring

private theorem firstFourier_shifted_B_eq (Ω ε τ a₁ b₁ ω : ℝ) :
    (a₁ * Real.cos (Ω * τ) - b₁ * Real.sin (Ω * τ)) * Real.cos (ω * (ε * Ω * τ)) -
      (a₁ * Real.sin (Ω * τ) + b₁ * Real.cos (Ω * τ)) * Real.sin (ω * (ε * Ω * τ)) =
      firstFourierB Ω ε τ a₁ b₁ ω := by
  simp only [firstFourierB_apply, Real.sin_add, Real.cos_add]; ring

/-- First-Fourier-mode phase-locking equations: for $\Omega \neq 0$, $(\omega, \psi)$ solves
the delayed phase-locking system for $H(\phi) = a_0 + a_1\cos\phi + b_1\sin\phi$ if and only if
$\Omega\omega = a_0 + A(\omega)\sin\psi + B(\omega)\cos\psi$ and $0 = 2 A(\omega)\sin\psi$. -/
theorem firstFourier_lock_eqs_iff {Ω ε τ a₀ a₁ b₁ ω ψ : ℝ} (hΩ : Ω ≠ 0) :
    (bifContourF Ω ε ψ (firstFourierH a₀ a₁ b₁) τ ω = 0 ∧
      bifContourF Ω ε (-ψ) (firstFourierH a₀ a₁ b₁) τ ω = 0) ↔
    Ω * ω = a₀ + firstFourierA Ω ε τ a₁ b₁ ω * Real.sin ψ +
        firstFourierB Ω ε τ a₁ b₁ ω * Real.cos ψ ∧
      0 = 2 * firstFourierA Ω ε τ a₁ b₁ ω * Real.sin ψ := by
  rw [firstFourier_lock_iff_delayedPhaseLockResidual,
    Dynamics.firstFourier_phaseLock_iff (one_div_ne_zero hΩ),
    firstFourier_shifted_A_eq, firstFourier_shifted_B_eq]
  constructor
  · rintro ⟨_, hω⟩
    refine ⟨?_, by linarith⟩
    have hmul := congrArg (Ω * ·) hω
    have hsimp : Ω * (0 + 1 / Ω * (a₀ + firstFourierB Ω ε τ a₁ b₁ ω * Real.cos ψ)) =
        a₀ + firstFourierB Ω ε τ a₁ b₁ ω * Real.cos ψ := by field_simp; ring
    linarith
  · rintro ⟨hΩω, _⟩
    refine ⟨by linarith, ?_⟩
    have hΩω' : Ω * ω = a₀ + firstFourierB Ω ε τ a₁ b₁ ω * Real.cos ψ := by linarith
    field_simp; linarith

/-- In-phase ($\psi = 0$) and anti-phase ($\psi = \pi$) frequency equations for the
first-Fourier-mode interaction: $\Omega\omega - a_0 = B(\omega)$ for $\psi = 0$ and
$\Omega\omega - a_0 = -B(\omega)$ for $\psi = \pi$. -/
theorem firstFourier_inPhase_antiPhase_iff {Ω ε τ a₀ a₁ b₁ ω : ℝ} (hΩ : Ω ≠ 0) :
    (bifContourF Ω ε 0 (firstFourierH a₀ a₁ b₁) τ ω = 0 ↔
      Ω * ω - a₀ = firstFourierB Ω ε τ a₁ b₁ ω) ∧
    (bifContourF Ω ε Real.pi (firstFourierH a₀ a₁ b₁) τ ω = 0 ↔
      Ω * ω - a₀ = -firstFourierB Ω ε τ a₁ b₁ ω) := by
  have hpi_arg : ∀ a b : ℝ, -Real.pi - a - b = Real.pi - a - b - 2 * Real.pi := fun a b ↦ by ring
  have hpi_eq : bifContourF Ω ε (-Real.pi) (firstFourierH a₀ a₁ b₁) τ ω =
      bifContourF Ω ε Real.pi (firstFourierH a₀ a₁ b₁) τ ω := by
    simp only [bifContourF_apply, firstFourierH_apply, hpi_arg, Real.cos_sub_two_pi,
      Real.sin_sub_two_pi]
  have h0 := firstFourier_lock_eqs_iff (Ω := Ω) (ε := ε) (τ := τ) (a₀ := a₀) (a₁ := a₁)
    (b₁ := b₁) (ω := ω) (ψ := 0) hΩ
  have hpi := firstFourier_lock_eqs_iff (Ω := Ω) (ε := ε) (τ := τ) (a₀ := a₀) (a₁ := a₁)
    (b₁ := b₁) (ω := ω) (ψ := Real.pi) hΩ
  simp only [neg_zero, and_self, Real.sin_zero, mul_zero, add_zero, Real.cos_zero, mul_one,
    and_true] at h0
  rw [hpi_eq, and_self] at hpi
  simp only [Real.sin_pi, mul_zero, add_zero, Real.cos_pi, mul_neg, mul_one, and_true] at hpi
  exact ⟨h0.trans sub_eq_iff_eq_add'.symm, hpi.trans ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩

/-- Out-of-phase cosine formula for the first-Fourier-mode interaction: on any phase-locked
state with $\Omega \neq 0$, $B(\omega) \neq 0$, and $\sin\psi \neq 0$, we have $A(\omega) = 0$
and $\cos\psi = \frac{\Omega\omega - a_0}{B(\omega)}$. -/
theorem firstFourier_outOfPhase_cos_eq {Ω ε τ a₀ a₁ b₁ ω ψ : ℝ} (hΩ : Ω ≠ 0)
    (hB : firstFourierB Ω ε τ a₁ b₁ ω ≠ 0) (hsin : Real.sin ψ ≠ 0)
    (hlock : bifContourF Ω ε ψ (firstFourierH a₀ a₁ b₁) τ ω = 0 ∧
      bifContourF Ω ε (-ψ) (firstFourierH a₀ a₁ b₁) τ ω = 0) :
    firstFourierA Ω ε τ a₁ b₁ ω = 0 ∧
      Real.cos ψ = (Ω * ω - a₀) / firstFourierB Ω ε τ a₁ b₁ ω := by
  have hB' : (a₁ * Real.cos (Ω * τ) - b₁ * Real.sin (Ω * τ)) * Real.cos (ω * (ε * Ω * τ)) -
      (a₁ * Real.sin (Ω * τ) + b₁ * Real.cos (Ω * τ)) * Real.sin (ω * (ε * Ω * τ)) ≠ 0 := by
    rwa [firstFourier_shifted_B_eq]
  obtain ⟨hA', hcos'⟩ := Dynamics.firstFourier_outOfPhase_cos_eq (one_div_ne_zero hΩ) hB' hsin
    ((firstFourier_lock_iff_delayedPhaseLockResidual Ω ε τ a₀ a₁ b₁ ω ψ).mp hlock)
  rw [firstFourier_shifted_A_eq] at hA'; rw [firstFourier_shifted_B_eq] at hcos'
  refine ⟨hA', ?_⟩; rw [hcos']; field_simp; ring

/-- Three-case out-of-phase multiplicity trichotomy for the first-Fourier-mode interaction when
$\Omega \neq 0$, $A(\omega) = 0$, and $B(\omega) \neq 0$:
1. if $|\Omega\omega - a_0| < |B(\omega)|$, two distinct solutions $\psi^* \in (0, \pi)$ and
   $2\pi - \psi^* \in (\pi, 2\pi)$ exhaust all solutions in $[0, 2\pi]$;
2. if $|\Omega\omega - a_0| = |B(\omega)|$, there is a unique solution in $[0, 2\pi)$ ($\psi = 0$
   when $\Omega\omega - a_0 = B(\omega)$ and $\psi = \pi$ when $\Omega\omega - a_0 = -B(\omega)$);
3. if $|B(\omega)| < |\Omega\omega - a_0|$, no real solution $\psi$ exists. -/
theorem firstFourier_outOfPhase_trichotomy {Ω ε τ a₀ a₁ b₁ ω : ℝ} (hΩ : Ω ≠ 0)
    (hA : firstFourierA Ω ε τ a₁ b₁ ω = 0) (hB : firstFourierB Ω ε τ a₁ b₁ ω ≠ 0) :
    let B := firstFourierB Ω ε τ a₁ b₁ ω
    let r := Ω * ω - a₀
    let H := firstFourierH a₀ a₁ b₁
    (|r| < |B| →
      ∃ ψStar ∈ Set.Ioo 0 Real.pi,
        ψStar ≠ 2 * Real.pi - ψStar ∧
        (2 * Real.pi - ψStar) ∈ Set.Ioo Real.pi (2 * Real.pi) ∧
        (bifContourF Ω ε ψStar H τ ω = 0 ∧ bifContourF Ω ε (-ψStar) H τ ω = 0) ∧
        (bifContourF Ω ε (2 * Real.pi - ψStar) H τ ω = 0 ∧
          bifContourF Ω ε (-(2 * Real.pi - ψStar)) H τ ω = 0) ∧
        ∀ ψ ∈ Set.Icc 0 (2 * Real.pi),
          (bifContourF Ω ε ψ H τ ω = 0 ∧ bifContourF Ω ε (-ψ) H τ ω = 0) →
            ψ = ψStar ∨ ψ = 2 * Real.pi - ψStar) ∧
    (|r| = |B| →
      (∃! ψ : ℝ, ψ ∈ Set.Ico 0 (2 * Real.pi) ∧
        (bifContourF Ω ε ψ H τ ω = 0 ∧ bifContourF Ω ε (-ψ) H τ ω = 0)) ∧
      (r = B → bifContourF Ω ε 0 H τ ω = 0) ∧
      (r = -B → bifContourF Ω ε Real.pi H τ ω = 0)) ∧
    (|B| < |r| → ¬ ∃ ψ : ℝ, bifContourF Ω ε ψ H τ ω = 0 ∧ bifContourF Ω ε (-ψ) H τ ω = 0) := by
  intro B r H
  have hA' : (a₁ * Real.cos (Ω * τ) - b₁ * Real.sin (Ω * τ)) * Real.sin (ω * (ε * Ω * τ)) +
      (a₁ * Real.sin (Ω * τ) + b₁ * Real.cos (Ω * τ)) * Real.cos (ω * (ε * Ω * τ)) = 0 := by
    rwa [firstFourier_shifted_A_eq]
  have hB' : (a₁ * Real.cos (Ω * τ) - b₁ * Real.sin (Ω * τ)) * Real.cos (ω * (ε * Ω * τ)) -
      (a₁ * Real.sin (Ω * τ) + b₁ * Real.cos (Ω * τ)) * Real.sin (ω * (ε * Ω * τ)) ≠ 0 := by
    rwa [firstFourier_shifted_B_eq]
  have htri := Dynamics.firstFourier_outOfPhase_trichotomy
    (ω₀ := 0) (a₀ := a₀) (one_div_ne_zero hΩ) hA' hB'
  dsimp only at htri
  rw [show (ω - 0) / (1 / Ω) - a₀ = r by dsimp [r]; field_simp; ring,
    firstFourier_shifted_B_eq Ω ε τ a₁ b₁ ω] at htri
  simp_rw [← firstFourier_lock_iff_delayedPhaseLockResidual Ω ε τ a₀ a₁ b₁ ω] at htri
  refine ⟨htri.1, fun heq ↦ ?_, htri.2.2⟩
  obtain ⟨huniq, h0, hpi⟩ := htri.2.1 heq
  exact ⟨huniq, fun hrB ↦ (h0 hrB).1, fun hrB ↦ (hpi hrB).1⟩

/-- Derivatives of the first-Fourier-mode interaction at $\psi = 0$ and $\psi = \pi$:
$H'(-\omega\eta - \Omega\tau) = A(\omega)$ and $H'(\pi - \omega\eta - \Omega\tau) = -A(\omega)$
where $\eta = \varepsilon\Omega\tau$. -/
theorem firstFourier_inPhase_antiPhase_deriv_eq_A (Ω ε τ a₀ a₁ b₁ ω : ℝ) :
    deriv (firstFourierH a₀ a₁ b₁) (-ω * (ε * Ω * τ) - Ω * τ) =
      firstFourierA Ω ε τ a₁ b₁ ω ∧
    deriv (firstFourierH a₀ a₁ b₁) (Real.pi - ω * (ε * Ω * τ) - Ω * τ) =
      -firstFourierA Ω ε τ a₁ b₁ ω := by
  have hd : ∀ ϕ : ℝ, deriv (firstFourierH a₀ a₁ b₁) ϕ = -a₁ * Real.sin ϕ + b₁ * Real.cos ϕ :=
    fun ϕ ↦ Dynamics.deriv_firstFourierCoupling a₀ a₁ b₁ ϕ
  refine ⟨?_, ?_⟩
  · rw [hd, firstFourierA_apply,
      show -ω * (ε * Ω * τ) - Ω * τ = -(ω * (ε * Ω * τ) + Ω * τ) by ring,
      Real.sin_neg, Real.cos_neg]
    ring
  · rw [hd, firstFourierA_apply,
      show Real.pi - ω * (ε * Ω * τ) - Ω * τ = Real.pi - (ω * (ε * Ω * τ) + Ω * τ) by ring,
      Real.sin_pi_sub, Real.cos_pi_sub]
    ring

/-- Concrete large-delay out-of-phase witness for first-Fourier-mode coupling: with
$\Omega = 1$, $\varepsilon = 1$, $\tau = \pi$, $a_0 = 0$, $a_1 = 2$, $b_1 = 0$, and $\omega = 1$,
$\psi^* = \pi / 3 \in (0, \pi)$ and $2\pi - \psi^* = 5\pi / 3$ solve the locking equations. -/
theorem exists_firstFourier_outOfPhase_witness :
    ∃ Ω ε τ a₀ a₁ b₁ ω ψ : ℝ,
      0 < Ω ∧ 0 < ε ∧ 0 < τ ∧
      ψ ∈ Set.Ioo 0 Real.pi ∧
      ψ ≠ 2 * Real.pi - ψ ∧
      bifContourF Ω ε ψ (firstFourierH a₀ a₁ b₁) τ ω = 0 ∧
      bifContourF Ω ε (-ψ) (firstFourierH a₀ a₁ b₁) τ ω = 0 ∧
      bifContourF Ω ε (2 * Real.pi - ψ) (firstFourierH a₀ a₁ b₁) τ ω = 0 := by
  refine ⟨1, 1, Real.pi, 0, 2, 0, 1, Real.pi / 3,
    zero_lt_one, zero_lt_one, Real.pi_pos,
    ⟨div_pos Real.pi_pos (by norm_num), by linarith [Real.pi_pos]⟩,
    by linarith [Real.pi_pos], ?_, ?_, ?_⟩
  · simp only [bifContourF_apply, firstFourierH_apply, one_div_one, one_mul, mul_one, zero_add,
      zero_mul, add_zero]
    rw [show Real.pi / 3 - Real.pi - Real.pi = Real.pi / 3 - 2 * Real.pi by ring,
      Real.cos_sub_two_pi, Real.cos_pi_div_three]; norm_num
  · simp only [bifContourF_apply, firstFourierH_apply, one_div_one, one_mul, mul_one, zero_add,
      zero_mul, add_zero]
    rw [show -(Real.pi / 3) - Real.pi - Real.pi = -(Real.pi / 3) - 2 * Real.pi by ring,
      Real.cos_sub_two_pi, Real.cos_neg, Real.cos_pi_div_three]; norm_num
  · simp only [bifContourF_apply, firstFourierH_apply, one_div_one, one_mul, mul_one, zero_add,
      zero_mul, add_zero]
    rw [show 2 * Real.pi - Real.pi / 3 - Real.pi - Real.pi = -(Real.pi / 3) by ring,
      Real.cos_neg, Real.cos_pi_div_three]; norm_num

/-- Concrete large-delay pitchfork bifurcation witness for first-Fourier-mode coupling: with
$\Omega = 1$, $\varepsilon = 1$, $H(\phi) = \cos\phi$, and $\tau^* = \pi$, the in-phase state
$(\omega^*, \psi^*) = (1, 0)$ satisfies condition (1) ($A(\omega^*) = 0$) and
$(\Omega\omega^* - a_0)/B(\omega^*) = 1$, splitting into $\pm \psi_{\mathrm{out}}(\tau)$ for
$\tau \in (\pi, 2\pi)$ with $\psi_{\mathrm{out}}(\tau) \to 0$ as $\tau \to \pi^+$. -/
theorem exists_firstFourier_pitchfork_witness :
    ∃ Ω ε τStar a₀ a₁ b₁ ωStar : ℝ,
      0 < Ω ∧ 0 < ε ∧ 0 < τStar ∧
      bifContourF Ω ε 0 (firstFourierH a₀ a₁ b₁) τStar ωStar = 0 ∧
      IsBifurcationCondOne Ω ε τStar ωStar 0 (firstFourierH a₀ a₁ b₁) ∧
      firstFourierA Ω ε τStar a₁ b₁ ωStar = 0 ∧
      (Ω * ωStar - a₀) / firstFourierB Ω ε τStar a₁ b₁ ωStar = 1 ∧
      (∀ τ ∈ Set.Ioo (Real.pi / 2) Real.pi,
        let ωOut := 2 * Real.pi / τ - 1
        firstFourierA Ω ε τ a₁ b₁ ωOut = 0 ∧
        |firstFourierB Ω ε τ a₁ b₁ ωOut| < |Ω * ωOut - a₀|) ∧
      (let ωOut : ℝ → ℝ := fun τ ↦ 2 * Real.pi / τ - 1
       let ψOut : ℝ → ℝ := fun τ ↦ Real.arccos (2 * Real.pi / τ - 1)
       (∀ τ ∈ Set.Ioo Real.pi (2 * Real.pi),
         ψOut τ ∈ Set.Ioo 0 Real.pi ∧
         bifContourF Ω ε (ψOut τ) (firstFourierH a₀ a₁ b₁) τ (ωOut τ) = 0 ∧
         bifContourF Ω ε (-ψOut τ) (firstFourierH a₀ a₁ b₁) τ (ωOut τ) = 0 ∧
         bifContourF Ω ε (2 * Real.pi - ψOut τ) (firstFourierH a₀ a₁ b₁) τ (ωOut τ) = 0) ∧
       Filter.Tendsto ψOut (𝓝[>] τStar) (𝓝 0) ∧
       Filter.Tendsto ωOut (𝓝[>] τStar) (𝓝 ωStar)) := by
  refine ⟨1, 1, Real.pi, 0, 1, 0, 1, zero_lt_one, zero_lt_one, Real.pi_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [bifContourF_apply, firstFourierH_apply]
  · rw [isBifurcationCondOne_iff]
    refine ⟨Or.inl rfl, ?_⟩
    rw [show (0 : ℝ) - 1 * (1 * 1 * Real.pi) - 1 * Real.pi = -(2 * Real.pi) by ring]
    change deriv (Dynamics.firstFourierCoupling 0 1 0) (-(2 * Real.pi)) = 0
    rw [Dynamics.deriv_firstFourierCoupling]; simp
  · simp [firstFourierA_apply]
  · simp [firstFourierB_apply]
  · intro τ hτ_in
    dsimp only
    have hτ_pos : 0 < τ := lt_trans (half_pos Real.pi_pos) hτ_in.1
    have hmul : (2 * Real.pi / τ - 1) * (1 * τ) + 1 * τ = 2 * Real.pi := by field_simp; ring
    refine ⟨?_, ?_⟩
    · simp only [firstFourierA_apply, mul_one]; rw [hmul]; simp
    · simp only [firstFourierB_apply, one_mul, mul_one]
      rw [show (2 * Real.pi / τ - 1) * τ + τ = 2 * Real.pi by field_simp; ring]
      simp only [Real.cos_two_pi, Real.sin_two_pi, mul_zero, sub_zero, abs_one]
      have hgt1 : 1 < 2 * Real.pi / τ - 1 := by
        rw [lt_sub_iff_add_lt, one_add_one_eq_two, lt_div_iff₀ hτ_pos]; linarith [hτ_in.2]
      exact lt_of_lt_of_le hgt1 (le_abs_self _)
  · dsimp only
    have hdiv : Filter.Tendsto (fun τ : ℝ ↦ 2 * Real.pi / τ)
        (𝓝 Real.pi) (𝓝 (2 * Real.pi / Real.pi)) :=
      tendsto_const_nhds.div tendsto_id Real.pi_pos.ne'
    have hω_lim : Filter.Tendsto (fun τ : ℝ ↦ 2 * Real.pi / τ - 1) (𝓝 Real.pi) (𝓝 1) := by
      have hsub := hdiv.sub_const (1 : ℝ)
      rwa [show 2 * Real.pi / Real.pi - 1 = (1 : ℝ) by field_simp; ring] at hsub
    refine ⟨fun τ hτ_in ↦ ?_, ?_, hω_lim.mono_left nhdsWithin_le_nhds⟩
    · have hτ_pos : 0 < τ := lt_trans Real.pi_pos hτ_in.1
      have h_gt0 : 0 < 2 * Real.pi / τ - 1 := by
        rw [sub_pos, lt_div_iff₀ hτ_pos, one_mul]; exact hτ_in.2
      have h_lt1 : 2 * Real.pi / τ - 1 < 1 := by
        rw [sub_lt_iff_lt_add, one_add_one_eq_two, div_lt_iff₀ hτ_pos]; linarith [hτ_in.1]
      have hcos_eq : Real.cos (Real.arccos (2 * Real.pi / τ - 1)) = 2 * Real.pi / τ - 1 :=
        Real.cos_arccos (by linarith) h_lt1.le
      refine ⟨⟨Real.arccos_pos.mpr h_lt1, Real.arccos_lt_pi.mpr (by linarith)⟩, ?_, ?_, ?_⟩
      · simp only [bifContourF_apply, firstFourierH_apply, one_div_one, one_mul, zero_add,
          zero_mul, add_zero]
        rw [show Real.arccos (2 * Real.pi / τ - 1) - (2 * Real.pi / τ - 1) * τ - τ =
          Real.arccos (2 * Real.pi / τ - 1) - 2 * Real.pi by field_simp; ring,
          Real.cos_sub_two_pi, hcos_eq, sub_self]
      · simp only [bifContourF_apply, firstFourierH_apply, one_div_one, one_mul, zero_add,
          zero_mul, add_zero]
        rw [show -Real.arccos (2 * Real.pi / τ - 1) - (2 * Real.pi / τ - 1) * τ - τ =
          -Real.arccos (2 * Real.pi / τ - 1) - 2 * Real.pi by field_simp; ring,
          Real.cos_sub_two_pi, Real.cos_neg, hcos_eq, sub_self]
      · simp only [bifContourF_apply, firstFourierH_apply, one_div_one, one_mul, zero_add,
          zero_mul, add_zero]
        rw [show 2 * Real.pi - Real.arccos (2 * Real.pi / τ - 1) - (2 * Real.pi / τ - 1) * τ - τ =
          -Real.arccos (2 * Real.pi / τ - 1) by field_simp; ring,
          Real.cos_neg, hcos_eq, sub_self]
    · have harc := (Real.continuous_arccos.continuousAt.tendsto).comp hω_lim
      rw [Real.arccos_one] at harc; exact harc.mono_left nhdsWithin_le_nhds

end Papers.arxiv_1910_03435
