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
public import PaperLib.Dynamics.PhaseReduction.DelayedSpectrum
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Linear Stability Analysis of Phase-Locked Solutions

This module formalizes Section 3 (Eqs. (29)--(35), Propositions 3.1--3.6, Remarks 3.1--3.2, and
Figure 3) of Isam Al-Darabsah and Sue Ann Campbell, *"A Phase Model with Large Time Delayed
Coupling"* (`arXiv:1910.03435v4`), in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_1910_03435.couplingSlopeA`, `Papers.arxiv_1910_03435.couplingSlopeB`: effective
  linearized coupling slopes $a$ and $b$ around a phase-locked state $(\omega, \psi)$, with `_def`,
  `_apply`, `HasDerivAt`, and directional-perturbation lemmas.
- `Papers.arxiv_1910_03435.IsLinearizedPhaseSol`,
  `Papers.arxiv_1910_03435.IsScaledLinearizedPhaseSol`,
  `Papers.arxiv_1910_03435.isScaledLinearizedPhaseSol_iff`,
  `Papers.arxiv_1910_03435.isScaledLinearizedPhaseSol_iff_isLinearizedPhaseSol`: unscaled and
  delay-rescaled linearized delay-differential systems.
- `Papers.arxiv_1910_03435.charQuasipoly`, `Papers.arxiv_1910_03435.charFactorF`,
  `Papers.arxiv_1910_03435.charFactorG`,
  `Papers.arxiv_1910_03435.charQuasipoly_eq_sub_factors`,
  `Papers.arxiv_1910_03435.charQuasipoly_eq_zero_iff_factor_eq`,
  `Papers.arxiv_1910_03435.exists_ne_zero_scaledLinearizedPhaseSol_exp_iff`: characteristic
  quasipolynomial $\Delta(\lambda; \eta)$ and exponential mode characterization.
- `Papers.arxiv_1910_03435.prop_3_1_eq`, `Papers.arxiv_1910_03435.prop_3_1_i`,
  `Papers.arxiv_1910_03435.prop_3_1_ii`, `Papers.arxiv_1910_03435.prop_3_1_iii`: degenerate
  coupling classification ($a b = 0$).
- `Papers.arxiv_1910_03435.prop_3_2_i`, `Papers.arxiv_1910_03435.prop_3_2_ii`,
  `Papers.arxiv_1910_03435.prop_3_2_iii`: existence of strictly positive real roots for
  $\eta > 0$.
- `Papers.arxiv_1910_03435.prop_3_3`, `Papers.arxiv_1910_03435.prop_3_5`: left-half-plane
  spectral bounds ($\mathrm{Re}(\lambda) \le 0$) for $\eta \ge 0$.
- `Papers.arxiv_1910_03435.prop_3_4_repaired`,
  `Papers.arxiv_1910_03435.prop_3_4_counterexample`: repaired zero-root multiplicity
  classification and genuine phase-model counterexample to the unrepaired necessity claim.
- `Papers.arxiv_1910_03435.prop_3_6`, `Papers.arxiv_1910_03435.prop_3_6_re_eq_zero`: absence of
  nonzero purely imaginary roots for all real parameters.
- `Papers.arxiv_1910_03435.remark_3_1_asymptotic_stability`,
  `Papers.arxiv_1910_03435.remark_3_1_pair_symmetry`,
  `Papers.arxiv_1910_03435.remark_3_2_inPhase_antiPhase_stability`,
  `Papers.arxiv_1910_03435.section_3_stability_trichotomy`: asymptotic stability regimes,
  $2\pi - \psi$ pair symmetry, in-phase/anti-phase stability criteria, and complete stability
  trichotomy.

## Source correspondence

Corresponds to Section 3 (prior to Subsection 3.1) of `AC_I_arxiv_Final.tex`
(`arXiv:1910.03435v4`):
- Eqs. (29)--(30): `couplingSlopeA`, `couplingSlopeB`, `IsLinearizedPhaseSol`,
  `linearized_phase_perturbation_hasDerivAt`.
- Eq. (31): `IsScaledLinearizedPhaseSol`, `isScaledLinearizedPhaseSol_iff_isLinearizedPhaseSol`.
- Eqs. (32)--(34): `charQuasipoly`, `charFactorF`, `charFactorG`, `charQuasipoly_eq_sub_factors`,
  `charQuasipoly_eq_zero_iff_factor_eq`, `exists_ne_zero_scaledLinearizedPhaseSol_exp_iff`.
- Proposition 3.1: `prop_3_1_eq`, `prop_3_1_i`, `prop_3_1_ii`, `prop_3_1_iii`.
- Proposition 3.2: `prop_3_2_i`, `prop_3_2_ii`, `prop_3_2_iii`.
- Proposition 3.3 (and Eq. (35)): `prop_3_3`.
- Proposition 3.4: `prop_3_4_repaired`, `prop_3_4_counterexample`.
- Proposition 3.5: `prop_3_5`.
- Proposition 3.6: `prop_3_6`, `prop_3_6_re_eq_zero`.
- Remark 3.1: `remark_3_1_asymptotic_stability`, `remark_3_1_pair_symmetry`,
  `remark_3_1_pair_symmetry_of_periodic`.
- Remark 3.2: `remark_3_2_inPhase_antiPhase_stability`.
- Figure 3 root-distribution summary: `section_3_isSpectrallyStable_iff`,
  `section_3_exists_pos_real_root_iff`, `section_3_stability_trichotomy`.

## Formalization notes

- Proposition 3.4 (lines 670--678 of `AC_I_arxiv_Final.tex`) states that $\lambda = 0$ is a double
  root of $\Delta(\lambda; \eta) = 0$ (Eq. (32)) only when (i) $a b > 0$ and $a + b < 0$ or
  (ii) $a b < 0$ and $a + b > 0$. Because the proof divides by $2 a b$ to solve
  $\Delta'(0; \eta) = \eta(a + b + 2\eta a b) = 0$ for $\eta^* = -(a + b) / (2 a b)$, it omits the
  degenerate case $a = b = 0$ (where $a b = 0$, $a + b = 0$, $\Delta'(0; \eta) = 0$, and
  $\Delta''(0; \eta) = 2 \neq 0$ for every $\eta > 0$). `prop_3_4_repaired` gives the complete
  necessary and sufficient characterization, and `prop_3_4_counterexample` exhibits a smooth
  $2\pi$-periodic phase model ($\Omega = 1$, $\varepsilon = 1 / (2\pi)$, $\tau = 2\pi$,
  $\eta = \varepsilon\Omega\tau = 1$, $H(\phi) = \cos(\phi + 1)$) at the phase-locked state
  $(\omega^*, \psi^*) = (1, 0)$ where $\lambda = 0$ is a double root while $a = b = 0$.
-/

@[expose] public section

namespace Papers.arxiv_1910_03435

/-! ### Effective coupling slopes and linearized DDE system -/

/-- Effective coupling slope $a = \frac{1}{\Omega} H'(\psi - \omega\eta - \Omega\tau)$ of the
first oscillator around a phase-locked state $(\omega, \psi)$. -/
noncomputable def couplingSlopeA (Ω η τ : ℝ) (H : ℝ → ℝ) (ω ψ : ℝ) : ℝ :=
  (1 / Ω) * deriv H (ψ - ω * η - Ω * τ)

theorem couplingSlopeA_def (Ω η τ : ℝ) (H : ℝ → ℝ) (ω ψ : ℝ) :
    couplingSlopeA Ω η τ H ω ψ = (1 / Ω) * deriv H (ψ - ω * η - Ω * τ) :=
  rfl

@[simp, grind =]
theorem couplingSlopeA_apply (Ω η τ : ℝ) (H : ℝ → ℝ) (ω ψ : ℝ) :
    couplingSlopeA Ω η τ H ω ψ = Ω⁻¹ * deriv H (ψ - ω * η - Ω * τ) :=
  one_div Ω ▸ rfl

/-- Evaluation of `couplingSlopeA` from an explicit `HasDerivAt` witness for `H`. -/
theorem couplingSlopeA_eq_of_hasDerivAt {Ω η τ d : ℝ} {H : ℝ → ℝ} {ω ψ : ℝ}
    (hH : HasDerivAt H d (ψ - ω * η - Ω * τ)) :
    couplingSlopeA Ω η τ H ω ψ = (1 / Ω) * d := by
  rw [couplingSlopeA_def, hH.deriv]

/-- Derivative witness for `H` at `ψ - ω * η - Ω * τ` in terms of `couplingSlopeA`. -/
theorem hasDerivAt_of_couplingSlopeA {Ω η τ : ℝ} {H : ℝ → ℝ} {ω ψ : ℝ} (hΩ : Ω ≠ 0)
    (hH : DifferentiableAt ℝ H (ψ - ω * η - Ω * τ)) :
    HasDerivAt H (Ω * couplingSlopeA Ω η τ H ω ψ) (ψ - ω * η - Ω * τ) := by
  refine hH.hasDerivAt.congr_deriv ?_
  rw [couplingSlopeA_def]
  field_simp

/-- Effective coupling slope $b = \frac{1}{\Omega} H'(-\psi - \omega\eta - \Omega\tau)$ of the
second oscillator around a phase-locked state $(\omega, \psi)$. -/
noncomputable def couplingSlopeB (Ω η τ : ℝ) (H : ℝ → ℝ) (ω ψ : ℝ) : ℝ :=
  (1 / Ω) * deriv H (-ψ - ω * η - Ω * τ)

theorem couplingSlopeB_def (Ω η τ : ℝ) (H : ℝ → ℝ) (ω ψ : ℝ) :
    couplingSlopeB Ω η τ H ω ψ = (1 / Ω) * deriv H (-ψ - ω * η - Ω * τ) :=
  rfl

@[simp, grind =]
theorem couplingSlopeB_apply (Ω η τ : ℝ) (H : ℝ → ℝ) (ω ψ : ℝ) :
    couplingSlopeB Ω η τ H ω ψ = Ω⁻¹ * deriv H (-ψ - ω * η - Ω * τ) :=
  one_div Ω ▸ rfl

/-- Evaluation of `couplingSlopeB` from an explicit `HasDerivAt` witness for `H`. -/
theorem couplingSlopeB_eq_of_hasDerivAt {Ω η τ d : ℝ} {H : ℝ → ℝ} {ω ψ : ℝ}
    (hH : HasDerivAt H d (-ψ - ω * η - Ω * τ)) :
    couplingSlopeB Ω η τ H ω ψ = (1 / Ω) * d := by
  rw [couplingSlopeB_def, hH.deriv]

/-- Derivative witness for `H` at `-ψ - ω * η - Ω * τ` in terms of `couplingSlopeB`. -/
theorem hasDerivAt_of_couplingSlopeB {Ω η τ : ℝ} {H : ℝ → ℝ} {ω ψ : ℝ} (hΩ : Ω ≠ 0)
    (hH : DifferentiableAt ℝ H (-ψ - ω * η - Ω * τ)) :
    HasDerivAt H (Ω * couplingSlopeB Ω η τ H ω ψ) (-ψ - ω * η - Ω * τ) := by
  refine hH.hasDerivAt.congr_deriv ?_
  rw [couplingSlopeB_def]
  field_simp

/-- First-order variational derivative of the delayed phase-interaction vector field along
perturbations $\varphi_1(t) = \omega t + \varepsilon u_1(t)$,
$\varphi_2(t) = \omega t + \psi + \varepsilon u_2(t)$ at $\varepsilon = 0$, yielding the linear
coefficients $-a u_1(t) + a u_2(t - \eta)$ and $-b u_2(t) + b u_1(t - \eta)$. -/
theorem linearized_phase_perturbation_hasDerivAt {Ω η τ ω ψ t : ℝ} {H u₁ u₂ : ℝ → ℝ}
    (hH₁ : DifferentiableAt ℝ H (ψ - ω * η - Ω * τ))
    (hH₂ : DifferentiableAt ℝ H (-ψ - ω * η - Ω * τ)) :
    let a := couplingSlopeA Ω η τ H ω ψ
    let b := couplingSlopeB Ω η τ H ω ψ
    HasDerivAt
      (fun ε : ℝ ↦
        (1 / Ω) * H ((ω * (t - η) + ψ + ε * u₂ (t - η)) - (ω * t + ε * u₁ t) - Ω * τ))
      (-a * u₁ t + a * u₂ (t - η)) 0 ∧
    HasDerivAt
      (fun ε : ℝ ↦
        (1 / Ω) * H ((ω * (t - η) + ε * u₁ (t - η)) - (ω * t + ψ + ε * u₂ t) - Ω * τ))
      (-b * u₂ t + b * u₁ (t - η)) 0 := by
  refine ⟨?_, ?_⟩
  · have harg : HasDerivAt
        (fun ε : ℝ ↦
          (ω * (t - η) + ψ + ε * u₂ (t - η)) - (ω * t + ε * u₁ t) - Ω * τ)
        (u₂ (t - η) - u₁ t) 0 := by
      have h1 : HasDerivAt (fun ε : ℝ ↦ ε * u₂ (t - η)) (u₂ (t - η)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (u₂ (t - η))
      have h2 : HasDerivAt (fun ε : ℝ ↦ ε * u₁ t) (u₁ t) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (u₁ t)
      have hfull : HasDerivAt
          (fun ε : ℝ ↦ (ψ - ω * η - Ω * τ) + (ε * u₂ (t - η) - ε * u₁ t))
          (u₂ (t - η) - u₁ t) 0 :=
        (h1.sub h2).const_add (ψ - ω * η - Ω * τ)
      refine hfull.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ ?_)
      ring
    have hcomp : HasDerivAt
        (fun ε : ℝ ↦
          H ((ω * (t - η) + ψ + ε * u₂ (t - η)) - (ω * t + ε * u₁ t) - Ω * τ))
        (deriv H (ψ - ω * η - Ω * τ) * (u₂ (t - η) - u₁ t)) 0 := by
      have h0 : (ω * (t - η) + ψ + (0 : ℝ) * u₂ (t - η)) - (ω * t + (0 : ℝ) * u₁ t) - Ω * τ =
          ψ - ω * η - Ω * τ := by ring
      have hH₁' : HasDerivAt H (deriv H (ψ - ω * η - Ω * τ))
          ((ω * (t - η) + ψ + (0 : ℝ) * u₂ (t - η)) - (ω * t + (0 : ℝ) * u₁ t) - Ω * τ) := by
        rw [h0]
        exact hH₁.hasDerivAt
      exact hH₁'.comp 0 harg
    refine (hcomp.const_mul (1 / Ω)).congr_deriv ?_
    rw [couplingSlopeA_def]
    ring
  · have harg : HasDerivAt
        (fun ε : ℝ ↦
          (ω * (t - η) + ε * u₁ (t - η)) - (ω * t + ψ + ε * u₂ t) - Ω * τ)
        (u₁ (t - η) - u₂ t) 0 := by
      have h1 : HasDerivAt (fun ε : ℝ ↦ ε * u₁ (t - η)) (u₁ (t - η)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (u₁ (t - η))
      have h2 : HasDerivAt (fun ε : ℝ ↦ ε * u₂ t) (u₂ t) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (u₂ t)
      have hfull : HasDerivAt
          (fun ε : ℝ ↦ (-ψ - ω * η - Ω * τ) + (ε * u₁ (t - η) - ε * u₂ t))
          (u₁ (t - η) - u₂ t) 0 :=
        (h1.sub h2).const_add (-ψ - ω * η - Ω * τ)
      refine hfull.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ ?_)
      ring
    have hcomp : HasDerivAt
        (fun ε : ℝ ↦
          H ((ω * (t - η) + ε * u₁ (t - η)) - (ω * t + ψ + ε * u₂ t) - Ω * τ))
        (deriv H (-ψ - ω * η - Ω * τ) * (u₁ (t - η) - u₂ t)) 0 := by
      have h0 : (ω * (t - η) + (0 : ℝ) * u₁ (t - η)) - (ω * t + ψ + (0 : ℝ) * u₂ t) - Ω * τ =
          -ψ - ω * η - Ω * τ := by ring
      have hH₂' : HasDerivAt H (deriv H (-ψ - ω * η - Ω * τ))
          ((ω * (t - η) + (0 : ℝ) * u₁ (t - η)) - (ω * t + ψ + (0 : ℝ) * u₂ t) - Ω * τ) := by
        rw [h0]
        exact hH₂.hasDerivAt
      exact hH₂'.comp 0 harg
    refine (hcomp.const_mul (1 / Ω)).congr_deriv ?_
    rw [couplingSlopeB_def]
    ring

/-- Unscaled linearized delay-differential system
$u_1'(t) = -a u_1(t) + a u_2(t - \eta)$, $u_2'(t) = -b u_2(t) + b u_1(t - \eta)$. -/
def IsLinearizedPhaseSol (a b η : ℝ) (u₁ u₂ : ℝ → ℂ) : Prop :=
  Dynamics.IsDelayedPairSol a b η u₁ u₂

theorem isLinearizedPhaseSol_def (a b η : ℝ) (u₁ u₂ : ℝ → ℂ) :
    IsLinearizedPhaseSol a b η u₁ u₂ = Dynamics.IsDelayedPairSol a b η u₁ u₂ :=
  rfl

@[simp, grind =]
theorem isLinearizedPhaseSol_iff (a b η : ℝ) (u₁ u₂ : ℝ → ℂ) :
    IsLinearizedPhaseSol a b η u₁ u₂ ↔
      ∀ t : ℝ,
        HasDerivAt u₁ (-(a : ℂ) * u₁ t + (a : ℂ) * u₂ (t - η)) t ∧
        HasDerivAt u₂ (-(b : ℂ) * u₂ t + (b : ℂ) * u₁ (t - η)) t :=
  Dynamics.isDelayedPairSol_iff a b η u₁ u₂

/-- Delay-rescaled linearized delay-differential system
$U_1'(s) = -\eta a U_1(s) + \eta a U_2(s - 1)$, $U_2'(s) = -\eta b U_2(s) + \eta b U_1(s - 1)$. -/
def IsScaledLinearizedPhaseSol (a b η : ℝ) (U₁ U₂ : ℝ → ℂ) : Prop :=
  Dynamics.IsScaledDelayedPairSol a b η U₁ U₂

theorem isScaledLinearizedPhaseSol_def (a b η : ℝ) (U₁ U₂ : ℝ → ℂ) :
    IsScaledLinearizedPhaseSol a b η U₁ U₂ = Dynamics.IsScaledDelayedPairSol a b η U₁ U₂ :=
  rfl

@[simp, grind =]
theorem isScaledLinearizedPhaseSol_iff (a b η : ℝ) (U₁ U₂ : ℝ → ℂ) :
    IsScaledLinearizedPhaseSol a b η U₁ U₂ ↔
      ∀ s : ℝ,
        HasDerivAt U₁ (-(η : ℂ) * (a : ℂ) * U₁ s + (η : ℂ) * (a : ℂ) * U₂ (s - 1)) s ∧
        HasDerivAt U₂ (-(η : ℂ) * (b : ℂ) * U₂ s + (η : ℂ) * (b : ℂ) * U₁ (s - 1)) s :=
  Dynamics.isScaledDelayedPairSol_iff a b η U₁ U₂

/-- Time-rescaling equivalence $\eta s = t$, $U_j(s) = u_j(t)$ for $\eta \neq 0$. -/
theorem isScaledLinearizedPhaseSol_iff_isLinearizedPhaseSol {a b η : ℝ} (hη : η ≠ 0)
    (u₁ u₂ : ℝ → ℂ) :
    IsScaledLinearizedPhaseSol a b η (fun s ↦ u₁ (η * s)) (fun s ↦ u₂ (η * s)) ↔
      IsLinearizedPhaseSol a b η u₁ u₂ :=
  Dynamics.isScaledDelayedPairSol_iff_isDelayedPairSol hη u₁ u₂

/-! ### Characteristic quasipolynomial and auxiliary factor functions -/

/-- Characteristic quasipolynomial
$\Delta(\lambda; \eta) = \lambda^2 + \eta(a + b)\lambda + \eta^2 a b (1 - \mathrm{e}^{-2\lambda})$.
-/
noncomputable def charQuasipoly (a b η : ℝ) (z : ℂ) : ℂ :=
  Dynamics.delayedPairCharQuasipoly a b η z

theorem charQuasipoly_def (a b η : ℝ) :
    charQuasipoly a b η = Dynamics.delayedPairCharQuasipoly a b η :=
  rfl

@[simp, grind =]
theorem charQuasipoly_apply (a b η : ℝ) (z : ℂ) :
    charQuasipoly a b η z =
      z ^ 2 + (η : ℂ) * ((a : ℂ) + (b : ℂ)) * z +
        (η : ℂ) ^ 2 * (a : ℂ) * (b : ℂ) * (1 - Complex.exp (-2 * z)) :=
  Dynamics.delayedPairCharQuasipoly_apply a b η z

theorem charQuasipoly_zero (a b η : ℝ) : charQuasipoly a b η 0 = 0 :=
  Dynamics.delayedPairCharQuasipoly_zero a b η

/-- Polynomial factor $f(\lambda) = (\lambda + \eta a)(\lambda + \eta b)$ in the characteristic
decomposition. -/
noncomputable def charFactorF (a b η : ℝ) (z : ℂ) : ℂ :=
  (z + (η : ℂ) * (a : ℂ)) * (z + (η : ℂ) * (b : ℂ))

theorem charFactorF_def (a b η : ℝ) (z : ℂ) :
    charFactorF a b η z = (z + (η : ℂ) * (a : ℂ)) * (z + (η : ℂ) * (b : ℂ)) :=
  rfl

@[simp, grind =]
theorem charFactorF_apply (a b η : ℝ) (z : ℂ) :
    charFactorF a b η z = (z + (η : ℂ) * (a : ℂ)) * (z + (η : ℂ) * (b : ℂ)) :=
  rfl

theorem charFactorF_zero (a b η : ℝ) :
    charFactorF a b η 0 = (η : ℂ) ^ 2 * (a : ℂ) * (b : ℂ) := by
  simp only [charFactorF_apply, zero_add]
  ring

/-- Exponential factor $g(\lambda) = \eta^2 a b \mathrm{e}^{-2\lambda}$ in the characteristic
decomposition. -/
noncomputable def charFactorG (a b η : ℝ) (z : ℂ) : ℂ :=
  (η : ℂ) ^ 2 * (a : ℂ) * (b : ℂ) * Complex.exp (-2 * z)

theorem charFactorG_def (a b η : ℝ) (z : ℂ) :
    charFactorG a b η z = (η : ℂ) ^ 2 * (a : ℂ) * (b : ℂ) * Complex.exp (-2 * z) :=
  rfl

@[simp, grind =]
theorem charFactorG_apply (a b η : ℝ) (z : ℂ) :
    charFactorG a b η z = (η : ℂ) ^ 2 * (a : ℂ) * (b : ℂ) * Complex.exp (-2 * z) :=
  rfl

theorem charFactorG_zero (a b η : ℝ) :
    charFactorG a b η 0 = (η : ℂ) ^ 2 * (a : ℂ) * (b : ℂ) := by
  simp

/-- Additive decomposition $\Delta(\lambda; \eta) = f(\lambda) - g(\lambda)$. -/
theorem charQuasipoly_eq_sub_factors (a b η : ℝ) (z : ℂ) :
    charQuasipoly a b η z = charFactorF a b η z - charFactorG a b η z := by
  rw [charQuasipoly_def, Dynamics.delayedPairCharQuasipoly_eq_sub, charFactorF_apply,
    charFactorG_apply]

/-- Characteristic root equivalence $\Delta(\lambda; \eta) = 0 \iff f(\lambda) = g(\lambda)$. -/
theorem charQuasipoly_eq_zero_iff_factor_eq (a b η : ℝ) (z : ℂ) :
    charQuasipoly a b η z = 0 ↔ charFactorF a b η z = charFactorG a b η z := by
  rw [charQuasipoly_eq_sub_factors, sub_eq_zero]

/-- Nontrivial exponential modes $s \mapsto (v_0 \mathrm{e}^{z s}, v_1 \mathrm{e}^{z s})$ solve
the delay-rescaled linearized system if and only if $\Delta(z; \eta) = 0$. -/
theorem exists_ne_zero_scaledLinearizedPhaseSol_exp_iff (a b η : ℝ) (z : ℂ) :
    (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      IsScaledLinearizedPhaseSol a b η
        (fun s ↦ v 0 * Complex.exp (z * (s : ℂ)))
        (fun s ↦ v 1 * Complex.exp (z * (s : ℂ)))) ↔
      charQuasipoly a b η z = 0 := by
  simp only [isScaledLinearizedPhaseSol_def, charQuasipoly_def]
  exact Dynamics.exists_ne_zero_isScaledDelayedPairSol_exp_iff a b η z

/-! ### Degenerate coupling classification (`a * b = 0`) -/

/-- When $a b = 0$, the characteristic quasipolynomial reduces to the quadratic polynomial
$\lambda (\lambda + \eta(a + b))$. -/
theorem prop_3_1_eq {a b η : ℝ} (hab : a * b = 0) (z : ℂ) :
    charQuasipoly a b η z = z * (z + (η : ℂ) * ((a : ℂ) + (b : ℂ))) := by
  rw [charQuasipoly_apply]
  have habC : (a : ℂ) * (b : ℂ) = 0 := by exact_mod_cast hab
  have hzero : (η : ℂ) ^ 2 * (a : ℂ) * (b : ℂ) * (1 - Complex.exp (-2 * z)) = 0 := by
    rw [mul_assoc ((η : ℂ) ^ 2), habC, mul_zero, zero_mul]
  rw [hzero, add_zero]
  ring

/-- Degenerate coupling ($a b = 0$) with $\eta > 0$ and $a + b < 0$: $\Delta(\lambda; \eta) = 0$
has a unique positive real root $-\eta(a + b) > 0$, and $\lambda = 0$ is a simple root. -/
theorem prop_3_1_i {a b η : ℝ} (hη : 0 < η) (hab : a * b = 0) (hadd : a + b < 0) :
    0 < -η * (a + b) ∧
    (∀ z : ℂ, charQuasipoly a b η z = 0 ↔ z = 0 ∨ z = ((-η * (a + b) : ℝ) : ℂ)) ∧
    (∃! x : ℝ, 0 < x ∧ charQuasipoly a b η (x : ℂ) = 0) ∧
    deriv (charQuasipoly a b η) 0 ≠ 0 := by
  have hpos : 0 < -η * (a + b) := by nlinarith
  have hroots : ∀ z : ℂ,
      charQuasipoly a b η z = 0 ↔ z = 0 ∨ z = ((-η * (a + b) : ℝ) : ℂ) := by
    intro z
    rw [charQuasipoly_def, Dynamics.delayedPairCharQuasipoly_eq_zero_of_mul_eq_zero hab z]
    have hcast : -((η * (a + b) : ℝ) : ℂ) = ((-η * (a + b) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast]
  refine ⟨hpos, hroots, ?_, ?_⟩
  · refine ⟨-η * (a + b), ⟨hpos, (hroots _).mpr (Or.inr rfl)⟩, ?_⟩
    rintro x ⟨hx_pos, hx_root⟩
    rcases (hroots (x : ℂ)).mp hx_root with hx0 | hxeq
    · exact absurd (Complex.ofReal_eq_zero.mp hx0) hx_pos.ne'
    · exact Complex.ofReal_injective hxeq
  · rw [charQuasipoly_def, Dynamics.deriv_delayedPairCharQuasipoly_zero, Complex.ofReal_ne_zero]
    have hlin : a + b + 2 * η * a * b = a + b := by
      calc
        a + b + 2 * η * a * b = a + b + 2 * η * (a * b) := by ring
        _ = a + b := by rw [hab, mul_zero, add_zero]
    rw [hlin]
    exact mul_ne_zero hη.ne' hadd.ne

/-- Degenerate coupling ($a b = 0$) with $\eta > 0$ and $a + b = 0$: we have $a = b = 0$,
$\lambda = 0$ is the unique root, and $\lambda = 0$ has multiplicity two. -/
theorem prop_3_1_ii {a b η : ℝ} (hη : 0 < η) (hab : a * b = 0) (hadd : a + b = 0) :
    (a = 0 ∧ b = 0) ∧
    (∀ z : ℂ, charQuasipoly a b η z = 0 ↔ z = 0) ∧
    deriv (charQuasipoly a b η) 0 = 0 ∧
    iteratedDeriv 2 (charQuasipoly a b η) 0 ≠ 0 := by
  have hab0 : a = 0 ∧ b = 0 := by
    rcases mul_eq_zero.mp hab with rfl | rfl
    · exact ⟨rfl, by linarith⟩
    · exact ⟨by linarith, rfl⟩
  have hcrit : 0 ≤ a + b ∧ a + b + 2 * η * a * b = 0 := ⟨hadd.ge, by simp [hab0.1, hab0.2]⟩
  rcases Dynamics.spectral_stability_trichotomy_of_pos hη (a := a) (b := b) with
    ⟨_, hno, _⟩ | ⟨_, _, _, hd0, hd2, _⟩ | ⟨_, hno, _⟩
  · exact absurd hcrit hno
  · refine ⟨hab0, fun z ↦ ?_, hd0, hd2⟩
    rw [charQuasipoly_def]
    exact Dynamics.delayedPairCharQuasipoly_mul_eq_zero_add_eq_zero hab hadd z
  · exact absurd hcrit hno

/-- Degenerate coupling ($a b = 0$) with $\eta > 0$ and $a + b > 0$: $\Delta(\lambda; \eta) = 0$
has a unique negative real root $-\eta(a + b) < 0$, $\lambda = 0$ is a simple root, and
$(a, b, \eta)$ is spectrally stable. -/
theorem prop_3_1_iii {a b η : ℝ} (hη : 0 < η) (hab : a * b = 0) (hadd : 0 < a + b) :
    -η * (a + b) < 0 ∧
    (∀ z : ℂ, charQuasipoly a b η z = 0 ↔ z = 0 ∨ z = ((-η * (a + b) : ℝ) : ℂ)) ∧
    (∃! x : ℝ, x < 0 ∧ charQuasipoly a b η (x : ℂ) = 0) ∧
    deriv (charQuasipoly a b η) 0 ≠ 0 ∧
    Dynamics.IsSpectrallyStableDelayedPair a b η := by
  have hneg : -η * (a + b) < 0 := by nlinarith
  have hroots : ∀ z : ℂ,
      charQuasipoly a b η z = 0 ↔ z = 0 ∨ z = ((-η * (a + b) : ℝ) : ℂ) := by
    intro z
    rw [charQuasipoly_def, Dynamics.delayedPairCharQuasipoly_eq_zero_of_mul_eq_zero hab z]
    have hcast : -((η * (a + b) : ℝ) : ℂ) = ((-η * (a + b) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast]
  refine ⟨hneg, hroots, ?_, ?_, ?_⟩
  · refine ⟨-η * (a + b), ⟨hneg, (hroots _).mpr (Or.inr rfl)⟩, ?_⟩
    rintro x ⟨hx_neg, hx_root⟩
    rcases (hroots (x : ℂ)).mp hx_root with hx0 | hxeq
    · exact absurd (Complex.ofReal_eq_zero.mp hx0) hx_neg.ne
    · exact Complex.ofReal_injective hxeq
  · rw [charQuasipoly_def, Dynamics.deriv_delayedPairCharQuasipoly_zero, Complex.ofReal_ne_zero]
    have hlin : a + b + 2 * η * a * b = a + b := by
      calc
        a + b + 2 * η * a * b = a + b + 2 * η * (a * b) := by ring
        _ = a + b := by rw [hab, mul_zero, add_zero]
    rw [hlin]
    exact mul_ne_zero hη.ne' hadd.ne'
  · rw [Dynamics.isSpectrallyStableDelayedPair_iff_of_pos hη]
    have hlin : a + b + 2 * η * a * b = a + b := by
      calc
        a + b + 2 * η * a * b = a + b + 2 * η * (a * b) := by ring
        _ = a + b := by rw [hab, mul_zero, add_zero]
    exact ⟨hadd, hlin.symm ▸ hadd⟩

/-! ### Existence of positive real roots (`η > 0`) -/

/-- When $\eta > 0$, $a b > 0$, and $a + b < 0$ (so $a < 0$ and $b < 0$), there exists a real root
$x > -\eta a > 0$ of $\Delta(x; \eta) = 0$. -/
theorem prop_3_2_i {a b η : ℝ} (hη : 0 < η) (hab : 0 < a * b) (hadd : a + b < 0) :
    ∃ x : ℝ, -η * a < x ∧ 0 < x ∧ charQuasipoly a b η (x : ℂ) = 0 := by
  have ha_neg : a < 0 := by
    by_contra! ha
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp at hab
    · have hb_pos : 0 < b := pos_of_mul_pos_right hab ha_pos.le
      linarith
  let x₀ : ℝ := -η * a
  have hx₀_pos : 0 < x₀ := by dsimp [x₀]; nlinarith
  let f : ℝ → ℝ := fun x ↦ (x + η * a) * (x + η * b) - η ^ 2 * a * b * Real.exp (-2 * x)
  have hf_eq : ∀ x : ℝ, charQuasipoly a b η (x : ℂ) = (f x : ℂ) := by
    intro x
    rw [charQuasipoly_eq_sub_factors, charFactorF_apply, charFactorG_apply]
    have hexp : Complex.exp (-2 * (x : ℂ)) = ((Real.exp (-2 * x) : ℝ) : ℂ) := by
      have harg : (-2 * (x : ℂ)) = ((-2 * x : ℝ) : ℂ) := by push_cast; ring
      rw [harg, Complex.ofReal_exp]
    rw [hexp]
    dsimp [f]
    push_cast
    ring
  have hηab_pos : 0 < η ^ 2 * a * b := by
    have : η ^ 2 * a * b = η ^ 2 * (a * b) := by ring
    rw [this]
    exact mul_pos (sq_pos_of_pos hη) hab
  have hfx₀_neg : f x₀ < 0 := by
    dsimp [f, x₀]
    have hexp_pos : 0 < Real.exp (-2 * (-η * a)) := Real.exp_pos _
    nlinarith
  let R : ℝ := max (x₀ + 1) (-η * (a + b) + 1)
  have hx₀_lt_R : x₀ < R := lt_of_lt_of_le (lt_add_one x₀) (le_max_left _ _)
  have hR_pos : 0 < R := lt_trans hx₀_pos hx₀_lt_R
  have hfR_pos : 0 < f R := by
    have h1 : 0 < R + η * (a + b) := by
      have := le_max_right (x₀ + 1) (-η * (a + b) + 1)
      linarith
    have hpoly_pos : 0 < R ^ 2 + η * (a + b) * R := by
      have : R ^ 2 + η * (a + b) * R = R * (R + η * (a + b)) := by ring
      rw [this]
      exact mul_pos hR_pos h1
    have hexp_lt : Real.exp (-2 * R) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hexpand : f R = R ^ 2 + η * (a + b) * R + η ^ 2 * a * b * (1 - Real.exp (-2 * R)) := by
      dsimp [f]
      ring
    rw [hexpand]
    nlinarith
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  obtain ⟨x, hx_mem, hfx⟩ :=
    intermediate_value_Icc hx₀_lt_R.le hf_cont.continuousOn ⟨hfx₀_neg.le, hfR_pos.le⟩
  have hx_ne : x ≠ x₀ := by
    rintro rfl
    linarith
  have hx_gt : x₀ < x := lt_of_le_of_ne hx_mem.1 (Ne.symm hx_ne)
  refine ⟨x, hx_gt, lt_trans hx₀_pos hx_gt, ?_⟩
  rw [hf_eq x, hfx, Complex.ofReal_zero]

/-- When $\eta > 0$, $a b < 0$, and $a + b \le 0$, there exists a strictly positive real root
$x > 0$ of $\Delta(x; \eta) = 0$. -/
theorem prop_3_2_ii {a b η : ℝ} (hη : 0 < η) (hab : a * b < 0) (hadd : a + b ≤ 0) :
    ∃ x : ℝ, 0 < x ∧ charQuasipoly a b η (x : ℂ) = 0 := by
  simp only [charQuasipoly_def]
  exact Dynamics.exists_pos_real_root_of_mul_neg_add_nonpos hη hab hadd

/-- When $\eta > 0$, $a b < 0$, $a + b > 0$, and $a + b + 2\eta a b < 0$, there exists a strictly
positive real root $x > 0$ of $\Delta(x; \eta) = 0$. -/
theorem prop_3_2_iii {a b η : ℝ} (hη : 0 < η) (hab : a * b < 0) (hadd : 0 < a + b)
    (hcrit : a + b + 2 * η * a * b < 0) :
    ∃ x : ℝ, 0 < x ∧ charQuasipoly a b η (x : ℂ) = 0 := by
  simp only [charQuasipoly_def]
  exact Dynamics.exists_pos_real_root_of_mul_neg_add_pos_crit_neg hη hab hadd hcrit

/-! ### Left-half-plane spectral bounds (`η ≥ 0`) -/

/-- When $\eta \ge 0$, $a b > 0$, and $a + b > 0$, every root $z$ of $\Delta(z; \eta) = 0$
satisfies $\mathrm{Re}(z) \le 0$. -/
theorem prop_3_3 {a b η : ℝ} (hη : 0 ≤ η) (hab : 0 < a * b) (hadd : 0 < a + b)
    (z : ℂ) (hz : charQuasipoly a b η z = 0) : z.re ≤ 0 := by
  rw [charQuasipoly_def] at hz
  exact Dynamics.re_le_zero_of_mul_pos_add_pos hη hab hadd hz

/-! ### Zero-root multiplicity: repaired theorem and phase-model counterexample -/

/-- Complete zero-root multiplicity classification for $\eta > 0$: $\lambda = 0$ is always a root,
is simple if and only if $a + b + 2\eta a b \neq 0$, is a double root
($\Delta'(0; \eta) = 0 \wedge \Delta''(0; \eta) \neq 0$) if and only if either $a = b = 0$ or
$a b \neq 0$ and $\eta = -(a + b) / (2 a b)$, and for $a b \neq 0$ the critical delay ratio
$-(a + b) / (2 a b)$ is strictly positive if and only if
$(a b > 0 \wedge a + b < 0) \vee (a b < 0 \wedge a + b > 0)$. -/
theorem prop_3_4_repaired {a b η : ℝ} (hη : 0 < η) :
    charQuasipoly a b η 0 = 0 ∧
    (deriv (charQuasipoly a b η) 0 ≠ 0 ↔ a + b + 2 * η * a * b ≠ 0) ∧
    ((deriv (charQuasipoly a b η) 0 = 0 ∧
        iteratedDeriv 2 (charQuasipoly a b η) 0 ≠ 0) ↔
      (a = 0 ∧ b = 0) ∨ (a * b ≠ 0 ∧ η = -(a + b) / (2 * a * b))) ∧
    (a * b ≠ 0 → (0 < -(a + b) / (2 * a * b) ↔
      (0 < a * b ∧ a + b < 0) ∨ (a * b < 0 ∧ 0 < a + b))) := by
  refine ⟨charQuasipoly_zero a b η, ?_, ?_, ?_⟩
  · rw [charQuasipoly_def, Dynamics.deriv_delayedPairCharQuasipoly_zero, Complex.ofReal_ne_zero,
      mul_ne_zero_iff]
    exact and_iff_right hη.ne'
  · rw [charQuasipoly_def]
    constructor
    · rintro ⟨hd0, _⟩
      rcases (Dynamics.deriv_delayedPairCharQuasipoly_zero_eq_zero_iff a b η).mp hd0 with
        rfl | hab0 | ⟨hab, hcrit⟩
      · exact absurd rfl hη.ne'
      · exact Or.inl hab0
      · rw [Dynamics.critDelayRatio_apply] at hcrit
        exact Or.inr ⟨hab, hcrit⟩
    · intro h
      have hd0 : deriv (Dynamics.delayedPairCharQuasipoly a b η) 0 = 0 := by
        rw [Dynamics.deriv_delayedPairCharQuasipoly_zero_eq_zero_iff]
        rcases h with hab0 | ⟨hab, hcrit⟩
        · exact Or.inr (Or.inl hab0)
        · rw [← Dynamics.critDelayRatio_apply] at hcrit
          exact Or.inr (Or.inr ⟨hab, hcrit⟩)
      exact ⟨hd0,
        Dynamics.iteratedDeriv_two_delayedPairCharQuasipoly_zero_ne_zero_of_deriv_eq_zero hd0⟩
  · intro hab
    rw [← Dynamics.critDelayRatio_apply, Dynamics.critDelayRatio_pos_iff hab, or_comm]

/-- Genuine phase-model counterexample to the unguarded nonzero-product necessity claim for double
zero roots: for $\Omega = 1$, $\varepsilon = 1 / (2\pi)$, $\tau = 2\pi$,
$\eta = \varepsilon\Omega\tau = 1$, smooth $2\pi$-periodic interaction $H(\phi) = \cos(\phi + 1)$,
and in-phase locked state $(\omega^*, \psi^*) = (1, 0)$, the effective slopes satisfy $a = b = 0$,
giving a double zero root while neither $(a b > 0 \wedge a + b < 0)$ nor
$(a b < 0 \wedge a + b > 0)$ holds. -/
theorem prop_3_4_counterexample :
    ∃ (Ω ε τ : ℝ) (H : ℝ → ℝ) (ω ψ : ℝ),
      0 < Ω ∧ 0 < ε ∧ 0 < τ ∧
      ContDiff ℝ ⊤ H ∧ Function.Periodic H (2 * Real.pi) ∧
      ω = (1 / Ω) * H (ψ - ω * (ε * Ω * τ) - Ω * τ) ∧
      ω = (1 / Ω) * H (-ψ - ω * (ε * Ω * τ) - Ω * τ) ∧
      let η := ε * Ω * τ
      let a := couplingSlopeA Ω η τ H ω ψ
      let b := couplingSlopeB Ω η τ H ω ψ
      charQuasipoly a b η 0 = 0 ∧
      deriv (charQuasipoly a b η) 0 = 0 ∧
      iteratedDeriv 2 (charQuasipoly a b η) 0 ≠ 0 ∧
      ¬ ((0 < a * b ∧ a + b < 0) ∨ (a * b < 0 ∧ 0 < a + b)) := by
  let H : ℝ → ℝ := fun φ ↦ Real.cos (φ + 1)
  have hpi2 : (2 * Real.pi) ≠ 0 := by positivity [Real.pi_pos]
  have hη : (1 / (2 * Real.pi)) * 1 * (2 * Real.pi) = 1 := by
    field_simp
  have hH_smooth : ContDiff ℝ ⊤ H :=
    Real.contDiff_cos.comp (contDiff_id.add contDiff_const)
  have hH_per : Function.Periodic H (2 * Real.pi) := by
    intro φ
    dsimp [H]
    have hshift : φ + 2 * Real.pi + 1 = (φ + 1) + 2 * Real.pi := by ring
    rw [hshift, Real.cos_add_two_pi]
  have hlock : (1 : ℝ) = (1 / (1 : ℝ)) * H (0 - 1 * 1 - 1 * (2 * Real.pi)) := by
    dsimp [H]
    have harg : (0 : ℝ) - 1 * 1 - 1 * (2 * Real.pi) + 1 = -(2 * Real.pi) := by ring
    rw [one_div_one, one_mul, harg, Real.cos_neg, Real.cos_two_pi]
  have hderiv : deriv H (-1 - 2 * Real.pi) = 0 := by
    have hlin : HasDerivAt (fun x : ℝ ↦ x + 1) 1 (-1 - 2 * Real.pi) := by
      simpa using (hasDerivAt_id (-1 - 2 * Real.pi)).add_const (1 : ℝ)
    have hcos : HasDerivAt H (-Real.sin ((-1 - 2 * Real.pi) + 1)) (-1 - 2 * Real.pi) := by
      have hc := (Real.hasDerivAt_cos ((-1 - 2 * Real.pi) + 1)).comp (-1 - 2 * Real.pi) hlin
      exact hc.congr_deriv (mul_one _)
    rw [hcos.deriv]
    have harg : (-1 - 2 * Real.pi : ℝ) + 1 = -(2 * Real.pi) := by ring
    rw [harg, Real.sin_neg, Real.sin_two_pi]
    ring
  have ha : couplingSlopeA 1 1 (2 * Real.pi) H 1 0 = 0 := by
    rw [couplingSlopeA_def]
    have harg : (0 : ℝ) - 1 * 1 - 1 * (2 * Real.pi) = -1 - 2 * Real.pi := by ring
    rw [harg, hderiv, mul_zero]
  have hb : couplingSlopeB 1 1 (2 * Real.pi) H 1 0 = 0 := by
    rw [couplingSlopeB_def]
    have harg : -(0 : ℝ) - 1 * 1 - 1 * (2 * Real.pi) = -1 - 2 * Real.pi := by ring
    rw [harg, hderiv, mul_zero]
  refine ⟨1, 1 / (2 * Real.pi), 2 * Real.pi, H, 1, 0,
    zero_lt_one, one_div_pos.mpr (by positivity [Real.pi_pos]), by positivity [Real.pi_pos],
    hH_smooth, hH_per, ?_, ?_, ?_⟩
  · rw [hη]
    exact hlock
  · rw [hη]
    simpa using hlock
  · dsimp only
    rw [hη, ha, hb]
    refine ⟨charQuasipoly_zero 0 0 1, ?_, ?_, by norm_num⟩
    · rw [charQuasipoly_def, Dynamics.deriv_delayedPairCharQuasipoly_zero]
      simp
    · rw [charQuasipoly_def, Dynamics.iteratedDeriv_two_delayedPairCharQuasipoly_zero]
      norm_num

/-! ### Left-half-plane bound for `a * b < 0` and exclusion of pure imaginary roots -/

/-- When $\eta \ge 0$, $a b < 0$, $a + b > 0$, and $a + b + 2\eta a b \ge 0$, every root $z$ of
$\Delta(z; \eta) = 0$ satisfies $\mathrm{Re}(z) \le 0$. -/
theorem prop_3_5 {a b η : ℝ} (hη : 0 ≤ η) (hab : a * b < 0) (hadd : 0 < a + b)
    (hcrit : 0 ≤ a + b + 2 * η * a * b) (z : ℂ) (hz : charQuasipoly a b η z = 0) :
    z.re ≤ 0 := by
  by_contra! hx_pos
  have hz_ne : z ≠ 0 := by
    rintro rfl
    simp at hx_pos
  have hquad : z * (z + ((η * (a + b) : ℝ) : ℂ)) =
      -((η ^ 2 * a * b : ℝ) : ℂ) * (1 - Complex.exp (-2 * z)) := by
    rw [charQuasipoly_apply] at hz
    push_cast
    linear_combination hz
  have h1_sub_exp : ‖(1 : ℂ) - Complex.exp (-2 * z)‖ ≤ 2 * ‖z‖ := by
    have hre2 : (-2 * z).re ≤ 0 := by
      simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        zero_mul, sub_zero]
      linarith
    have hconv : Convex ℝ {w : ℂ | w.re ≤ 0} := fun x hx y hy c d hc hd _ ↦ by
      change (c • x + d • y).re ≤ 0
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hc hx)
        (mul_nonpos_of_nonneg_of_nonpos hd hy)
    have hlip : ‖Complex.exp 0 - Complex.exp (-2 * z)‖ ≤ ‖(0 : ℂ) - -2 * z‖ := by
      simpa only [one_mul] using hconv.norm_image_sub_le_of_norm_deriv_le (C := 1)
        (fun _ _ ↦ Complex.differentiableAt_exp)
        (fun w hw ↦ by rw [Complex.deriv_exp, Complex.norm_exp]; exact Real.exp_le_one_iff.mpr hw)
        hre2 (by simp)
    simpa [Complex.exp_zero] using hlip
  have hη2ab_nonneg : 0 ≤ -(η ^ 2 * a * b) := by
    nlinarith [sq_nonneg η]
  have hnorm_lhs : ‖z‖ * ‖z + ((η * (a + b) : ℝ) : ℂ)‖ ≤ η * (a + b) * ‖z‖ := by
    have hnorm_eq := congrArg norm hquad
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonpos (by nlinarith [sq_nonneg η] : η ^ 2 * a * b ≤ 0)] at hnorm_eq
    calc
      ‖z‖ * ‖z + ((η * (a + b) : ℝ) : ℂ)‖
        = -(η ^ 2 * a * b) * ‖(1 : ℂ) - Complex.exp (-2 * z)‖ := hnorm_eq
      _ ≤ -(η ^ 2 * a * b) * (2 * ‖z‖) :=
          mul_le_mul_of_nonneg_left h1_sub_exp hη2ab_nonneg
      _ ≤ η * (a + b) * ‖z‖ := by
          have h2 : -(2 * η ^ 2 * a * b) ≤ η * (a + b) := by nlinarith
          nlinarith [norm_nonneg z]
  have hdisk : ‖z + ((η * (a + b) : ℝ) : ℂ)‖ ≤ η * (a + b) :=
    le_of_mul_le_mul_left (by simpa [mul_comm] using hnorm_lhs) (norm_pos_iff.mpr hz_ne)
  have hrad_nonneg : 0 ≤ η * (a + b) := mul_nonneg hη hadd.le
  have hre_lt : η * (a + b) < ‖z + ((η * (a + b) : ℝ) : ℂ)‖ := by
    calc
      η * (a + b) < z.re + η * (a + b) := by linarith
      _ = (z + ((η * (a + b) : ℝ) : ℂ)).re := by simp
      _ ≤ |(z + ((η * (a + b) : ℝ) : ℂ)).re| := le_abs_self _
      _ ≤ ‖z + ((η * (a + b) : ℝ) : ℂ)‖ := Complex.abs_re_le_norm _
  linarith

/-- For all real parameters $a, b, \eta$, the characteristic equation $\Delta(\lambda; \eta) = 0$
has no nonzero purely imaginary roots $\lambda = \mathrm{i} y$ ($y \neq 0$). -/
theorem prop_3_6 {a b η : ℝ} (y : ℝ) (hy : y ≠ 0) :
    charQuasipoly a b η ((y : ℂ) * Complex.I) ≠ 0 := by
  rw [charQuasipoly_def]
  exact Dynamics.ne_zero_of_purelyImag a b η hy

/-- Any root of $\Delta(z; \eta) = 0$ on the imaginary axis ($\mathrm{Re}(z) = 0$) is $z = 0$. -/
theorem prop_3_6_re_eq_zero {a b η : ℝ} {z : ℂ}
    (hz : charQuasipoly a b η z = 0) (hre : z.re = 0) : z = 0 := by
  rw [charQuasipoly_def] at hz
  exact Dynamics.eq_zero_of_re_eq_zero hz hre

/-! ### Remarks 3.1 & 3.2 and complete Section 3 stability trichotomy -/

private theorem periodic_deriv_of_periodic {H : ℝ → ℝ} {T : ℝ}
    (hH : Function.Periodic H T) : Function.Periodic (deriv H) T := by
  intro x
  have hfun : (fun y ↦ H (y + T)) = H := funext hH
  rw [← deriv_comp_add_const H T x, hfun]

/-- Sufficient spectral stability regimes for $\eta > 0$: either $a > 0 \wedge b > 0$, or
$a b < 0 \wedge a + b + 2\eta a b > 0$. -/
theorem remark_3_1_asymptotic_stability {a b η : ℝ} (hη : 0 < η)
    (h : (0 < a ∧ 0 < b) ∨ (a * b < 0 ∧ 0 < a + b ∧ 0 < a + b + 2 * η * a * b)) :
    Dynamics.IsSpectrallyStableDelayedPair a b η := by
  rcases h with ⟨ha, hb⟩ | ⟨hab, _, hcrit⟩
  · exact Dynamics.isSpectrallyStableDelayedPair_of_pos_pos ha hb hη
  · exact Dynamics.isSpectrallyStableDelayedPair_of_mul_neg hη hab hcrit

/-- Pair symmetry $\psi \mapsto 2\pi - \psi$ when $H'$ is $2\pi$-periodic: replacing $\psi$ by
$2\pi - \psi$ exchanges the effective coupling slopes $a$ and $b$ and therefore preserves spectral
stability. -/
theorem remark_3_1_pair_symmetry {Ω η τ ω ψ : ℝ} {H : ℝ → ℝ}
    (hH : Function.Periodic (deriv H) (2 * Real.pi)) :
    couplingSlopeA Ω η τ H ω (2 * Real.pi - ψ) = couplingSlopeB Ω η τ H ω ψ ∧
    couplingSlopeB Ω η τ H ω (2 * Real.pi - ψ) = couplingSlopeA Ω η τ H ω ψ ∧
    (Dynamics.IsSpectrallyStableDelayedPair
        (couplingSlopeA Ω η τ H ω (2 * Real.pi - ψ))
        (couplingSlopeB Ω η τ H ω (2 * Real.pi - ψ)) η ↔
      Dynamics.IsSpectrallyStableDelayedPair
        (couplingSlopeA Ω η τ H ω ψ)
        (couplingSlopeB Ω η τ H ω ψ) η) := by
  have ha : couplingSlopeA Ω η τ H ω (2 * Real.pi - ψ) = couplingSlopeB Ω η τ H ω ψ := by
    rw [couplingSlopeA_def, couplingSlopeB_def]
    have harg : 2 * Real.pi - ψ - ω * η - Ω * τ = (-ψ - ω * η - Ω * τ) + 2 * Real.pi := by
      ring
    rw [harg, hH]
  have hb : couplingSlopeB Ω η τ H ω (2 * Real.pi - ψ) = couplingSlopeA Ω η τ H ω ψ := by
    rw [couplingSlopeB_def, couplingSlopeA_def]
    have harg : -(2 * Real.pi - ψ) - ω * η - Ω * τ = (ψ - ω * η - Ω * τ) - 2 * Real.pi := by
      ring
    rw [harg, hH.sub_eq]
  refine ⟨ha, hb, ?_⟩
  rw [ha, hb, Dynamics.isSpectrallyStableDelayedPair_comm]

/-- Pair symmetry $\psi \mapsto 2\pi - \psi$ deduced directly from $2\pi$-periodicity of $H$. -/
theorem remark_3_1_pair_symmetry_of_periodic {Ω η τ ω ψ : ℝ} {H : ℝ → ℝ}
    (hH : Function.Periodic H (2 * Real.pi)) :
    couplingSlopeA Ω η τ H ω (2 * Real.pi - ψ) = couplingSlopeB Ω η τ H ω ψ ∧
    couplingSlopeB Ω η τ H ω (2 * Real.pi - ψ) = couplingSlopeA Ω η τ H ω ψ ∧
    (Dynamics.IsSpectrallyStableDelayedPair
        (couplingSlopeA Ω η τ H ω (2 * Real.pi - ψ))
        (couplingSlopeB Ω η τ H ω (2 * Real.pi - ψ)) η ↔
      Dynamics.IsSpectrallyStableDelayedPair
        (couplingSlopeA Ω η τ H ω ψ)
        (couplingSlopeB Ω η τ H ω ψ) η) :=
  remark_3_1_pair_symmetry (periodic_deriv_of_periodic hH)

/-- In-phase ($\psi = 0$) and anti-phase ($\psi = \pi$) stability criterion: for $2\pi$-periodic
$H$ differentiable at $\psi - \omega\eta - \Omega\tau$ with $\Omega > 0$ and $\eta > 0$, we have
$a = b = \frac{1}{\Omega} H'(\psi - \omega\eta - \Omega\tau)$, spectral stability holds if and
only if $H'(\psi - \omega\eta - \Omega\tau) > 0$, and an unstable positive real root exists if and
only if $H'(\psi - \omega\eta - \Omega\tau) < 0$. -/
theorem remark_3_2_inPhase_antiPhase_stability {Ω η τ ω ψ : ℝ} {H : ℝ → ℝ}
    (hψ : ψ = 0 ∨ ψ = Real.pi) (hH : Function.Periodic H (2 * Real.pi))
    (hdiff : DifferentiableAt ℝ H (ψ - ω * η - Ω * τ)) (hΩ : 0 < Ω) (hη : 0 < η) :
    let a := couplingSlopeA Ω η τ H ω ψ
    let b := couplingSlopeB Ω η τ H ω ψ
    a = b ∧
    (Dynamics.IsSpectrallyStableDelayedPair a b η ↔ 0 < deriv H (ψ - ω * η - Ω * τ)) ∧
    ((∃ x : ℝ, 0 < x ∧ charQuasipoly a b η (x : ℂ) = 0) ↔
      deriv H (ψ - ω * η - Ω * τ) < 0) := by
  have hd := hdiff.hasDerivAt
  set d := deriv H (ψ - ω * η - Ω * τ)
  have ha_eq : couplingSlopeA Ω η τ H ω ψ = (1 / Ω) * d :=
    couplingSlopeA_eq_of_hasDerivAt hd
  have hab : couplingSlopeA Ω η τ H ω ψ = couplingSlopeB Ω η τ H ω ψ := by
    rw [couplingSlopeA_def, couplingSlopeB_def]
    rcases hψ with rfl | rfl
    · simp
    · have hper := periodic_deriv_of_periodic hH
      have harg : -Real.pi - ω * η - Ω * τ = (Real.pi - ω * η - Ω * τ) - 2 * Real.pi := by
        ring
      rw [harg, hper.sub_eq]
  refine ⟨hab, ?_, ?_⟩
  · rw [← hab, Dynamics.isSpectrallyStableDelayedPair_iff_of_pos hη, ha_eq]
    constructor
    · rintro ⟨hadd, _⟩
      have ha_pos : 0 < (1 / Ω) * d := by linarith
      exact (mul_pos_iff_of_pos_left (one_div_pos.mpr hΩ)).mp ha_pos
    · intro hd_pos
      have ha_pos : 0 < (1 / Ω) * d := mul_pos (one_div_pos.mpr hΩ) hd_pos
      have hsq : 0 ≤ 2 * η * ((1 / Ω) * d) * ((1 / Ω) * d) := by positivity
      exact ⟨by linarith, by linarith⟩
  · simp only [charQuasipoly_def, ← hab, Dynamics.exists_pos_real_root_iff hη, ha_eq]
    constructor
    · intro h
      have hsq : 0 ≤ 2 * η * ((1 / Ω) * d) * ((1 / Ω) * d) := by
        have h1 : 0 ≤ 2 * η * ((1 / Ω) * d) ^ 2 := by positivity
        linarith [show 2 * η * ((1 / Ω) * d) * ((1 / Ω) * d) = 2 * η * ((1 / Ω) * d) ^ 2 by ring]
      have hadd_neg : (1 / Ω) * d + (1 / Ω) * d < 0 := by
        rcases h with h1 | h2 <;> linarith
      have ha_neg : (1 / Ω) * d < 0 := by linarith
      have hd_eq : d = Ω * ((1 / Ω) * d) := by field_simp
      rw [hd_eq]
      exact mul_neg_of_pos_of_neg hΩ ha_neg
    · intro hd_neg
      have ha_neg : (1 / Ω) * d < 0 := mul_neg_of_pos_of_neg (one_div_pos.mpr hΩ) hd_neg
      exact Or.inl (by linarith)

/-- Exact algebraic characterization of spectral stability for $\eta > 0$. -/
theorem section_3_isSpectrallyStable_iff {a b η : ℝ} (hη : 0 < η) :
    Dynamics.IsSpectrallyStableDelayedPair a b η ↔ 0 < a + b ∧ 0 < a + b + 2 * η * a * b :=
  Dynamics.isSpectrallyStableDelayedPair_iff_of_pos hη

/-- Exact algebraic characterization of positive real root existence for $\eta > 0$. -/
theorem section_3_exists_pos_real_root_iff {a b η : ℝ} (hη : 0 < η) :
    (∃ x : ℝ, 0 < x ∧ charQuasipoly a b η (x : ℂ) = 0) ↔
      a + b < 0 ∨ a + b + 2 * η * a * b < 0 := by
  simp only [charQuasipoly_def]
  exact Dynamics.exists_pos_real_root_iff hη

/-- Complete root-distribution and stability trichotomy across $(a, b) \in \mathbb{R}^2$ for
$\eta > 0$: every parameter pair is either spectrally stable, on the critical double-zero
boundary with all nonzero roots in the open left half-plane, or spectrally unstable with a
positive real root. -/
theorem section_3_stability_trichotomy {a b η : ℝ} (hη : 0 < η) :
    (Dynamics.IsSpectrallyStableDelayedPair a b η ∧
      ¬ (0 ≤ a + b ∧ a + b + 2 * η * a * b = 0) ∧
      ¬ ∃ x : ℝ, 0 < x ∧ charQuasipoly a b η (x : ℂ) = 0) ∨
    (¬ Dynamics.IsSpectrallyStableDelayedPair a b η ∧
      (0 ≤ a + b ∧ a + b + 2 * η * a * b = 0) ∧
      (∀ z : ℂ, charQuasipoly a b η z = 0 → z ≠ 0 → z.re < 0) ∧
      deriv (charQuasipoly a b η) 0 = 0 ∧
      iteratedDeriv 2 (charQuasipoly a b η) 0 ≠ 0 ∧
      ¬ ∃ x : ℝ, 0 < x ∧ charQuasipoly a b η (x : ℂ) = 0) ∨
    (¬ Dynamics.IsSpectrallyStableDelayedPair a b η ∧
      ¬ (0 ≤ a + b ∧ a + b + 2 * η * a * b = 0) ∧
      (∃ x : ℝ, 0 < x ∧ charQuasipoly a b η (x : ℂ) = 0)) := by
  simp only [charQuasipoly_def]
  exact Dynamics.spectral_stability_trichotomy_of_pos hη

end Papers.arxiv_1910_03435
