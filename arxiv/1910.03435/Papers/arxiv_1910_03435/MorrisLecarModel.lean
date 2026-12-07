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
public import Papers.arxiv_1910_03435.PhaseModel
public import Papers.arxiv_1910_03435.Stability
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Coupled Delayed Morris--Lecar Model and Four-Harmonic Interaction Functions

This module formalizes the coupled delayed Morris--Lecar neural oscillator definitions,
regularity, equivalence with the general delayed oscillator pair on $\mathbb{R}^2$,
four-harmonic interaction functions, and certified trigonometric evaluation bounds from Section 4
of Isam Al-Darabsah and Sue Ann Campbell, *"A Phase Model with Large Time Delayed Coupling"*
(`arXiv:1910.03435v4`), in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_1910_03435.MorrisLecarNeuron`, `Papers.arxiv_1910_03435.morrisLecarSetI`,
  `Papers.arxiv_1910_03435.morrisLecarSetII`: dimensionless Morris--Lecar parameter structure
  and concrete non-degenerate parameter sets I (SNIC regime) and II (Hopf regime).
- `Papers.arxiv_1910_03435.mlMInf`, `Papers.arxiv_1910_03435.mlWInf`,
  `Papers.arxiv_1910_03435.mlLambda`, `Papers.arxiv_1910_03435.mlVectorField`,
  `Papers.arxiv_1910_03435.mlDiffusiveCoupling`,
  `Papers.arxiv_1910_03435.IsMorrisLecarDelayedSol`,
  `Papers.arxiv_1910_03435.IsNormalizedMorrisLecarDelayedSol`,
  `Papers.arxiv_1910_03435.isNormalizedMorrisLecarDelayedSol_iff`,
  `Papers.arxiv_1910_03435.mlEuclideanEquiv`,
  `Papers.arxiv_1910_03435.mlVectorFieldE`,
  `Papers.arxiv_1910_03435.mlDiffusiveCouplingE`,
  `Papers.arxiv_1910_03435.isMorrisLecarDelayedSol_iff_isFullDelayedPairSol`,
  `Papers.arxiv_1910_03435.isNormalizedMorrisLecarDelayedSol_iff_isFullDelayedPairSol`: coupled
  delayed Morris--Lecar DDEs, $C^\infty$ smoothness, time-rescaling equivalence, and exact
  identification with `IsFullDelayedPairSol` on `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_1910_03435.fourHarmonicH`, `Papers.arxiv_1910_03435.fourHarmonicHDeriv`,
  `Papers.arxiv_1910_03435.fourHarmonicHSecondDeriv`, `Papers.arxiv_1910_03435.phaseH_I`,
  `Papers.arxiv_1910_03435.phaseH_II`, `Papers.arxiv_1910_03435.IsMLLockedState`:
  four-harmonic Fourier interaction functions and phase-locking equations.
- `Papers.arxiv_1910_03435.TrigBoxQ`, `Papers.arxiv_1910_03435.trig_approx_of_trigBoxQ`,
  `Papers.arxiv_1910_03435.fourHarmonicH_eval_bound_of_trigBoxQ`,
  `Papers.arxiv_1910_03435.fourHarmonicHDeriv_eval_bound_of_trigBoxQ`: certified rational
  quadrant-reduction and four-harmonic Taylor evaluation bounds.

## Source correspondence

Corresponds to Section 4 and Section 4.1 of `AC_I_arxiv_Final.tex` (`arXiv:1910.03435v4`):
- Eqs. (47)--(48): `MorrisLecarNeuron`, `morrisLecarSetI`, `morrisLecarSetII`, `mlMInf`,
  `mlWInf`, `mlLambda`, `mlVectorField`, `mlDiffusiveCoupling`, `IsMorrisLecarDelayedSol`,
  `IsNormalizedMorrisLecarDelayedSol`, `contDiff_mlMInf`, `contDiff_mlWInf`, `contDiff_mlLambda`,
  `contDiff_mlVectorField`, `isNormalizedMorrisLecarDelayedSol_iff`,
  `isMorrisLecarDelayedSol_iff_isFullDelayedPairSol`,
  `isNormalizedMorrisLecarDelayedSol_iff_isFullDelayedPairSol`.
- Eq. (49): `fourHarmonicH`, `fourHarmonicHDeriv`, `fourHarmonicHSecondDeriv`, `phaseH_I`,
  `phaseH_II`, `IsMLLockedState`.

## Formalization notes

- In Section 4.2 (lines 1304--1307 of `AC_I_arxiv_Final.tex`), the text prints
  $\omega^*_1 = \omega^*_3 = 0.14125$ and $\omega^*_2 = \omega^*_4 = 0.14125$ for the four
  out-of-phase solutions at $\tau = 2205$ with $\psi^*_1 = 1.85996$ and $\psi^*_2 = 2.13981$.
  While $(\omega_1^*, \psi_1^*) \approx (0.141246, 1.859957)$ is accurate for the first pair,
  $(0.14125, 2.13981)$ does not satisfy Eq. (53) (`setII_outOfPhase_printed_omega2_not_root`), as
  the true second branch has frequency deviation
  $\omega_2^* = \omega_4^* \approx 3.286269 \in [3284/1000, 3289/1000]$
  (`setII_tau2205_outOfPhase_solutions`).
-/

@[expose] public section

namespace Papers.arxiv_1910_03435

/-! ### Coupled delayed Morris--Lecar model and time-rescaling equivalence -/

/-- Dimensionless parameters for a pair of diffusively delay-coupled Morris--Lecar neural
oscillators with natural limit-cycle frequency $\Omega$ and coupling strength $\varepsilon$. -/
@[ext] structure MorrisLecarNeuron where
  /-- Applied external current $I_{\mathrm{app}}$. -/
  iApp : ℝ
  /-- Calcium conductance $g_{\mathrm{Ca}}$. -/
  gCa : ℝ
  /-- Calcium reversal potential $v_{\mathrm{Ca}}$. -/
  vCa : ℝ
  /-- Potassium conductance $g_{\mathrm{K}}$. -/
  gK : ℝ
  /-- Potassium reversal potential $v_{\mathrm{K}}$. -/
  vK : ℝ
  /-- Leak conductance $g_{\mathrm{L}}$. -/
  gL : ℝ
  /-- Leak reversal potential $v_{\mathrm{L}}$. -/
  vL : ℝ
  /-- Half-activation voltage $\nu_1$ of the fast calcium gating variable. -/
  v₁ : ℝ
  /-- Slope factor $\nu_2$ of the fast calcium gating variable. -/
  v₂ : ℝ
  /-- Half-activation voltage $\nu_3$ of the slow potassium gating variable. -/
  v₃ : ℝ
  /-- Slope factor $\nu_4$ of the slow potassium gating variable. -/
  v₄ : ℝ
  /-- Time-scale rate constant $\varphi$ of the recovery variable. -/
  φ : ℝ
  /-- Natural angular frequency $\Omega$ of the uncoupled limit cycle. -/
  Ω : ℝ
  /-- Diffusive coupling strength $\varepsilon$. -/
  ε : ℝ

/-- Dimensionless Morris--Lecar Parameter Set I (saddle-node on invariant circle regime) with
natural frequency $\Omega = 0.2632$ and weak coupling $\varepsilon = 0.05$. -/
noncomputable def morrisLecarSetI : MorrisLecarNeuron where
  iApp := 9 / 100; gCa := 1; vCa := 1; gK := 2; vK := -7 / 10; gL := 1 / 2; vL := -1 / 2
  v₁ := -1 / 100; v₂ := 15 / 100; v₃ := 1 / 10; v₄ := 145 / 1000
  φ := 333 / 1000; Ω := 2632 / 10000; ε := 5 / 100

/-- Dimensionless Morris--Lecar Parameter Set II (supercritical Hopf regime) with natural
frequency $\Omega = 0.455$ and weak coupling $\varepsilon = 0.001$. -/
noncomputable def morrisLecarSetII : MorrisLecarNeuron where
  iApp := 351 / 1000; gCa := 1; vCa := 1; gK := 2; vK := -7 / 10; gL := 1 / 2; vL := -1 / 2
  v₁ := -1 / 100; v₂ := 15 / 100; v₃ := 0; v₄ := 3 / 10
  φ := 2 / 10; Ω := 455 / 1000; ε := 1 / 1000

theorem morrisLecarSetI_nondegenerate :
    morrisLecarSetI.v₂ ≠ 0 ∧ morrisLecarSetI.v₄ ≠ 0 ∧
      morrisLecarSetI.Ω ≠ 0 ∧ morrisLecarSetI.ε ≠ 0 := by
  norm_num [morrisLecarSetI]

theorem morrisLecarSetII_nondegenerate :
    morrisLecarSetII.v₂ ≠ 0 ∧ morrisLecarSetII.v₄ ≠ 0 ∧
      morrisLecarSetII.Ω ≠ 0 ∧ morrisLecarSetII.ε ≠ 0 := by
  norm_num [morrisLecarSetII]

@[simp, grind =] theorem morrisLecarSetI_omega : morrisLecarSetI.Ω = 2632 / 10000 := rfl
@[simp, grind =] theorem morrisLecarSetI_eps : morrisLecarSetI.ε = 5 / 100 := rfl
@[simp, grind =] theorem morrisLecarSetII_omega : morrisLecarSetII.Ω = 455 / 1000 := rfl
@[simp, grind =] theorem morrisLecarSetII_eps : morrisLecarSetII.ε = 1 / 1000 := rfl

/-- Steady-state calcium activation function
$m_\infty(v) = \frac{1}{2}\bigl(1 + \tanh((v - \nu_1)/\nu_2)\bigr)$. -/
noncomputable def mlMInf (p : MorrisLecarNeuron) (v : ℝ) : ℝ :=
  (1 / 2) * (1 + Real.tanh ((v - p.v₁) / p.v₂))

theorem mlMInf_def (p : MorrisLecarNeuron) (v : ℝ) :
    mlMInf p v = (1 / 2) * (1 + Real.tanh ((v - p.v₁) / p.v₂)) := rfl

@[simp, grind =] theorem mlMInf_apply (p : MorrisLecarNeuron) (v : ℝ) :
    mlMInf p v = (1 / 2) * (1 + Real.tanh ((v - p.v₁) / p.v₂)) := rfl

/-- Steady-state potassium activation function
$w_\infty(v) = \frac{1}{2}\bigl(1 + \tanh((v - \nu_3)/\nu_4)\bigr)$. -/
noncomputable def mlWInf (p : MorrisLecarNeuron) (v : ℝ) : ℝ :=
  (1 / 2) * (1 + Real.tanh ((v - p.v₃) / p.v₄))

theorem mlWInf_def (p : MorrisLecarNeuron) (v : ℝ) :
    mlWInf p v = (1 / 2) * (1 + Real.tanh ((v - p.v₃) / p.v₄)) := rfl

@[simp, grind =] theorem mlWInf_apply (p : MorrisLecarNeuron) (v : ℝ) :
    mlWInf p v = (1 / 2) * (1 + Real.tanh ((v - p.v₃) / p.v₄)) := rfl

/-- Voltage-dependent potassium relaxation rate
$\lambda(v) = \cosh\bigl((v - \nu_3)/(2\nu_4)\bigr)$. -/
noncomputable def mlLambda (p : MorrisLecarNeuron) (v : ℝ) : ℝ :=
  Real.cosh ((v - p.v₃) / (2 * p.v₄))

theorem mlLambda_def (p : MorrisLecarNeuron) (v : ℝ) :
    mlLambda p v = Real.cosh ((v - p.v₃) / (2 * p.v₄)) := rfl

@[simp, grind =] theorem mlLambda_apply (p : MorrisLecarNeuron) (v : ℝ) :
    mlLambda p v = Real.cosh ((v - p.v₃) / (2 * p.v₄)) := rfl

/-- Single-neuron Morris--Lecar vector field $F(v, w) = (F_1(v, w), F_2(v, w))$. -/
noncomputable def mlVectorField (p : MorrisLecarNeuron) (x : ℝ × ℝ) : ℝ × ℝ :=
  (p.iApp - p.gCa * mlMInf p x.1 * (x.1 - p.vCa) - p.gK * x.2 * (x.1 - p.vK) -
      p.gL * (x.1 - p.vL),
    p.φ * mlLambda p x.1 * (mlWInf p x.1 - x.2))

theorem mlVectorField_def (p : MorrisLecarNeuron) (x : ℝ × ℝ) :
    mlVectorField p x =
      (p.iApp - p.gCa * mlMInf p x.1 * (x.1 - p.vCa) - p.gK * x.2 * (x.1 - p.vK) -
          p.gL * (x.1 - p.vL),
        p.φ * mlLambda p x.1 * (mlWInf p x.1 - x.2)) := rfl

@[simp, grind =] theorem mlVectorField_apply (p : MorrisLecarNeuron) (x : ℝ × ℝ) :
    mlVectorField p x =
      (p.iApp - p.gCa * mlMInf p x.1 * (x.1 - p.vCa) - p.gK * x.2 * (x.1 - p.vK) -
          p.gL * (x.1 - p.vL),
        p.φ * mlLambda p x.1 * (mlWInf p x.1 - x.2)) := rfl

/-- Diffusive voltage coupling operator $G((v_1, w_1), (v_2, w_2)) = (-(v_2 - v_1), 0)$. -/
def mlDiffusiveCoupling (x y : ℝ × ℝ) : ℝ × ℝ := (-(y.1 - x.1), 0)

theorem mlDiffusiveCoupling_def (x y : ℝ × ℝ) :
    mlDiffusiveCoupling x y = (-(y.1 - x.1), 0) := rfl

@[simp, grind =] theorem mlDiffusiveCoupling_apply (x y : ℝ × ℝ) :
    mlDiffusiveCoupling x y = (-(y.1 - x.1), 0) := rfl

/-- Unnormalized coupled delayed Morris--Lecar system for trajectories
$x_i(t) = (v_i(t), w_i(t))$ ($i = 1, 2$) with coupling delay $\tau$. -/
def IsMorrisLecarDelayedSol (p : MorrisLecarNeuron) (τ : ℝ)
    (x₁ x₂ : ℝ → ℝ × ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt x₁ (mlVectorField p (x₁ t) + p.ε • mlDiffusiveCoupling (x₁ t) (x₂ (t - τ))) t ∧
    HasDerivAt x₂ (mlVectorField p (x₂ t) + p.ε • mlDiffusiveCoupling (x₂ t) (x₁ (t - τ))) t

theorem isMorrisLecarDelayedSol_def (p : MorrisLecarNeuron) (τ : ℝ) (x₁ x₂ : ℝ → ℝ × ℝ) :
    IsMorrisLecarDelayedSol p τ x₁ x₂ =
      (∀ t : ℝ,
        HasDerivAt x₁
          (mlVectorField p (x₁ t) + p.ε • mlDiffusiveCoupling (x₁ t) (x₂ (t - τ))) t ∧
        HasDerivAt x₂
          (mlVectorField p (x₂ t) + p.ε • mlDiffusiveCoupling (x₂ t) (x₁ (t - τ))) t) := rfl

@[simp, grind =]
theorem isMorrisLecarDelayedSol_iff (p : MorrisLecarNeuron) (τ : ℝ) (x₁ x₂ : ℝ → ℝ × ℝ) :
    IsMorrisLecarDelayedSol p τ x₁ x₂ ↔
      ∀ t : ℝ,
        HasDerivAt x₁
          (mlVectorField p (x₁ t) + p.ε • mlDiffusiveCoupling (x₁ t) (x₂ (t - τ))) t ∧
        HasDerivAt x₂
          (mlVectorField p (x₂ t) + p.ε • mlDiffusiveCoupling (x₂ t) (x₁ (t - τ))) t := Iff.rfl

/-- Frequency-normalized coupled delayed Morris--Lecar system with unit uncoupled frequency
and rescaled delay $\Omega \tau$. -/
def IsNormalizedMorrisLecarDelayedSol (p : MorrisLecarNeuron) (τ : ℝ)
    (y₁ y₂ : ℝ → ℝ × ℝ) : Prop :=
  ∀ s : ℝ,
    HasDerivAt y₁
      ((1 / p.Ω) • mlVectorField p (y₁ s) +
        (p.ε / p.Ω) • mlDiffusiveCoupling (y₁ s) (y₂ (s - p.Ω * τ))) s ∧
    HasDerivAt y₂
      ((1 / p.Ω) • mlVectorField p (y₂ s) +
        (p.ε / p.Ω) • mlDiffusiveCoupling (y₂ s) (y₁ (s - p.Ω * τ))) s

theorem isNormalizedMorrisLecarDelayedSol_def (p : MorrisLecarNeuron) (τ : ℝ)
    (y₁ y₂ : ℝ → ℝ × ℝ) :
    IsNormalizedMorrisLecarDelayedSol p τ y₁ y₂ =
      (∀ s : ℝ,
        HasDerivAt y₁
          ((1 / p.Ω) • mlVectorField p (y₁ s) +
            (p.ε / p.Ω) • mlDiffusiveCoupling (y₁ s) (y₂ (s - p.Ω * τ))) s ∧
        HasDerivAt y₂
          ((1 / p.Ω) • mlVectorField p (y₂ s) +
            (p.ε / p.Ω) • mlDiffusiveCoupling (y₂ s) (y₁ (s - p.Ω * τ))) s) := rfl

@[simp, grind =]
theorem isNormalizedMorrisLecarDelayedSol_iff_eq (p : MorrisLecarNeuron) (τ : ℝ)
    (y₁ y₂ : ℝ → ℝ × ℝ) :
    IsNormalizedMorrisLecarDelayedSol p τ y₁ y₂ ↔
      ∀ s : ℝ,
        HasDerivAt y₁
          ((1 / p.Ω) • mlVectorField p (y₁ s) +
            (p.ε / p.Ω) • mlDiffusiveCoupling (y₁ s) (y₂ (s - p.Ω * τ))) s ∧
        HasDerivAt y₂
          ((1 / p.Ω) • mlVectorField p (y₂ s) +
            (p.ε / p.Ω) • mlDiffusiveCoupling (y₂ s) (y₁ (s - p.Ω * τ))) s := Iff.rfl

private theorem contDiff_tanh {n : WithTop ℕ∞} : ContDiff ℝ n Real.tanh := by
  rw [show (Real.tanh : ℝ → ℝ) = fun x ↦ Real.sinh x / Real.cosh x from
    funext Real.tanh_eq_sinh_div_cosh]
  exact Real.contDiff_sinh.div Real.contDiff_cosh (fun x ↦ (Real.cosh_pos x).ne')

/-- Smoothness ($C^\infty$) of `mlMInf` whenever $\nu_2 \neq 0$. -/
theorem contDiff_mlMInf {p : MorrisLecarNeuron} (hv₂ : p.v₂ ≠ 0) :
    ContDiff ℝ ⊤ (mlMInf p) :=
  contDiff_const.mul (contDiff_const.add
    (contDiff_tanh.comp ((contDiff_id.sub contDiff_const).div contDiff_const (fun _ ↦ hv₂))))

/-- Smoothness ($C^\infty$) of `mlWInf` whenever $\nu_4 \neq 0$. -/
theorem contDiff_mlWInf {p : MorrisLecarNeuron} (hv₄ : p.v₄ ≠ 0) :
    ContDiff ℝ ⊤ (mlWInf p) :=
  contDiff_const.mul (contDiff_const.add
    (contDiff_tanh.comp ((contDiff_id.sub contDiff_const).div contDiff_const (fun _ ↦ hv₄))))

/-- Smoothness ($C^\infty$) of `mlLambda` whenever $\nu_4 \neq 0$. -/
theorem contDiff_mlLambda {p : MorrisLecarNeuron} (hv₄ : p.v₄ ≠ 0) :
    ContDiff ℝ ⊤ (mlLambda p) :=
  Real.contDiff_cosh.comp
    ((contDiff_id.sub contDiff_const).div contDiff_const (fun _ ↦ mul_ne_zero two_ne_zero hv₄))

/-- Smoothness ($C^\infty$) of the Morris--Lecar vector field `mlVectorField` whenever
$\nu_2 \neq 0$ and $\nu_4 \neq 0$. -/
theorem contDiff_mlVectorField {p : MorrisLecarNeuron} (hv₂ : p.v₂ ≠ 0) (hv₄ : p.v₄ ≠ 0) :
    ContDiff ℝ ⊤ (mlVectorField p) := by
  have hfst : ContDiff ℝ ⊤ (fun x : ℝ × ℝ ↦ x.1) := contDiff_fst
  have hsnd : ContDiff ℝ ⊤ (fun x : ℝ × ℝ ↦ x.2) := contDiff_snd
  have hm := (contDiff_mlMInf hv₂).comp hfst
  have hw := (contDiff_mlWInf hv₄).comp hfst
  have hlam := (contDiff_mlLambda hv₄).comp hfst
  refine (((contDiff_const.sub ((contDiff_const.mul hm).mul (hfst.sub contDiff_const))).sub
    ((contDiff_const.mul hsnd).mul (hfst.sub contDiff_const))).sub
    (contDiff_const.mul (hfst.sub contDiff_const))).prodMk
    ((contDiff_const.mul hlam).mul (hw.sub hsnd))

/-- Smoothness ($C^\infty$) of the diffusive coupling operator `mlDiffusiveCoupling`. -/
theorem contDiff_mlDiffusiveCoupling :
    ContDiff ℝ ⊤ (Function.uncurry mlDiffusiveCoupling) :=
  ((contDiff_fst.comp contDiff_snd).sub (contDiff_fst.comp contDiff_fst)).neg.prodMk contDiff_const

/-- Smoothness ($C^\infty$) of the frequency-normalized vector field
$x \mapsto \Omega^{-1} F(x)$ whenever $\nu_2 \neq 0$, $\nu_4 \neq 0$, and $\Omega \neq 0$. -/
theorem contDiff_mlNormalizedVectorField {p : MorrisLecarNeuron}
    (hv₂ : p.v₂ ≠ 0) (hv₄ : p.v₄ ≠ 0) (hΩ : p.Ω ≠ 0) :
    ContDiff ℝ ⊤ (fun x : ℝ × ℝ ↦ (1 / p.Ω) • mlVectorField p x) :=
  (contDiff_const.div contDiff_const (fun _ ↦ hΩ)).smul (contDiff_mlVectorField hv₂ hv₄)

private theorem hasDerivAt_rescaled_pair_iff {Ω : ℝ} (hΩ : Ω ≠ 0)
    (x : ℝ → ℝ × ℝ) (v : ℝ × ℝ) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ x (u / Ω)) ((1 / Ω) • v) s ↔ HasDerivAt x v (s / Ω) := by
  constructor
  · intro h
    have hmul : HasDerivAt (fun t : ℝ ↦ Ω * t) Ω (s / Ω) := by
      simpa using (hasDerivAt_id (s / Ω)).const_mul Ω
    have h' : HasDerivAt (fun u : ℝ ↦ x (u / Ω)) ((1 / Ω) • v) (Ω * (s / Ω)) := by
      rwa [mul_div_cancel₀ s hΩ]
    have hcomp := h'.scomp (s / Ω) hmul
    have heq : ((fun u : ℝ ↦ x (u / Ω)) ∘ fun t : ℝ ↦ Ω * t) = x :=
      funext fun t ↦ congrArg x (mul_div_cancel_left₀ t hΩ)
    have hsmul : Ω • ((1 / Ω) • v) = v := by
      rw [smul_smul, mul_one_div_cancel hΩ, one_smul]
    change HasDerivAt ((fun u : ℝ ↦ x (u / Ω)) ∘ fun t : ℝ ↦ Ω * t)
      (Ω • ((1 / Ω) • v)) (s / Ω) at hcomp
    rwa [heq, hsmul] at hcomp
  · intro h
    exact h.scomp s (by simpa [one_div] using (hasDerivAt_id s).div_const Ω)

/-- Time-rescaling equivalence $s = \Omega t$ between the unnormalized delayed Morris--Lecar
system and the unit-frequency normalized system for $\Omega \neq 0$. -/
theorem isNormalizedMorrisLecarDelayedSol_iff {p : MorrisLecarNeuron} (hΩ : p.Ω ≠ 0)
    (τ : ℝ) (x₁ x₂ : ℝ → ℝ × ℝ) :
    IsNormalizedMorrisLecarDelayedSol p τ
        (fun s ↦ x₁ (s / p.Ω)) (fun s ↦ x₂ (s / p.Ω)) ↔
      IsMorrisLecarDelayedSol p τ x₁ x₂ := by
  rw [isNormalizedMorrisLecarDelayedSol_iff_eq, isMorrisLecarDelayedSol_iff]
  have hdelay : ∀ s : ℝ, (s - p.Ω * τ) / p.Ω = s / p.Ω - τ := fun s ↦ by field_simp
  have hsmul : ∀ u v : ℝ × ℝ,
      (1 / p.Ω) • u + (p.ε / p.Ω) • v = (1 / p.Ω) • (u + p.ε • v) := fun u v ↦ by
    rw [smul_add, smul_smul]; congr 2; ring
  simp_rw [hdelay, hsmul, hasDerivAt_rescaled_pair_iff hΩ]
  exact ⟨fun h t ↦ by simpa [mul_div_cancel_left₀ t hΩ] using h (p.Ω * t), fun h s ↦ h (s / p.Ω)⟩

/-- Continuous linear equivalence identifying the planar state space $\mathbb{R} \times \mathbb{R}$
with the inner-product space `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def mlEuclideanEquiv : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let toLin : (ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x.1, x.2]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  let invLin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun v ↦ (v 0, v 1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  LinearEquiv.toContinuousLinearEquiv
    { toLin with
      invFun := invLin
      left_inv := fun ⟨a, b⟩ ↦ by
        change ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b] 0,
          (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b] 1) = (a, b)
        simp
      right_inv := fun v ↦ by
        ext i
        fin_cases i <;>
          change ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![v 0, v 1] _) = v _ <;>
          simp }

@[simp, grind =] theorem mlEuclideanEquiv_apply_zero (x : ℝ × ℝ) :
    mlEuclideanEquiv x 0 = x.1 := by
  simp [mlEuclideanEquiv]

@[simp, grind =] theorem mlEuclideanEquiv_apply_one (x : ℝ × ℝ) :
    mlEuclideanEquiv x 1 = x.2 := by
  simp [mlEuclideanEquiv]

@[simp, grind =] theorem mlEuclideanEquiv_symm_apply (v : EuclideanSpace ℝ (Fin 2)) :
    mlEuclideanEquiv.symm v = (v 0, v 1) := rfl

/-- Single-neuron Morris--Lecar vector field transported to `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def mlVectorFieldE (p : MorrisLecarNeuron) (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  mlEuclideanEquiv (mlVectorField p (mlEuclideanEquiv.symm v))

theorem mlVectorFieldE_def (p : MorrisLecarNeuron) (v : EuclideanSpace ℝ (Fin 2)) :
    mlVectorFieldE p v = mlEuclideanEquiv (mlVectorField p (mlEuclideanEquiv.symm v)) := rfl

@[simp, grind =] theorem mlVectorFieldE_apply (p : MorrisLecarNeuron)
    (v : EuclideanSpace ℝ (Fin 2)) :
    mlVectorFieldE p v = mlEuclideanEquiv (mlVectorField p (mlEuclideanEquiv.symm v)) := rfl

/-- Diffusive voltage coupling operator transported to `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def mlDiffusiveCouplingE (u v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  mlEuclideanEquiv (mlDiffusiveCoupling (mlEuclideanEquiv.symm u) (mlEuclideanEquiv.symm v))

theorem mlDiffusiveCouplingE_def (u v : EuclideanSpace ℝ (Fin 2)) :
    mlDiffusiveCouplingE u v =
      mlEuclideanEquiv (mlDiffusiveCoupling (mlEuclideanEquiv.symm u) (mlEuclideanEquiv.symm v)) :=
  rfl

@[simp, grind =] theorem mlDiffusiveCouplingE_apply (u v : EuclideanSpace ℝ (Fin 2)) :
    mlDiffusiveCouplingE u v =
      mlEuclideanEquiv (mlDiffusiveCoupling (mlEuclideanEquiv.symm u) (mlEuclideanEquiv.symm v)) :=
  rfl

/-- Exact identification of the unnormalized coupled delayed Morris--Lecar system
`IsMorrisLecarDelayedSol` with the general delayed oscillator pair `IsFullDelayedPairSol` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isMorrisLecarDelayedSol_iff_isFullDelayedPairSol (p : MorrisLecarNeuron) (τ : ℝ)
    (x₁ x₂ : ℝ → ℝ × ℝ) :
    IsMorrisLecarDelayedSol p τ x₁ x₂ ↔
      IsFullDelayedPairSol (mlVectorFieldE p) mlDiffusiveCouplingE p.ε τ
        (fun t ↦ mlEuclideanEquiv (x₁ t)) (fun t ↦ mlEuclideanEquiv (x₂ t)) := by
  rw [isMorrisLecarDelayedSol_iff, isFullDelayedPairSol_iff]
  have hcomp : ∀ (x : ℝ → ℝ × ℝ) (v : ℝ × ℝ) (t : ℝ),
      HasDerivAt x v t ↔
        HasDerivAt (fun s ↦ mlEuclideanEquiv (x s)) (mlEuclideanEquiv v) t := by
    intro x v t
    constructor
    · intro h
      exact mlEuclideanEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h
    · intro h
      have hback := mlEuclideanEquiv.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h
      have hfun : (mlEuclideanEquiv.symm ∘ fun s ↦ mlEuclideanEquiv (x s)) = x :=
        funext fun s ↦ mlEuclideanEquiv.symm_apply_apply (x s)
      simpa [hfun] using hback
  have hrhs : ∀ (u w : ℝ × ℝ),
      mlEuclideanEquiv (mlVectorField p u + p.ε • mlDiffusiveCoupling u w) =
        mlVectorFieldE p (mlEuclideanEquiv u) +
          p.ε • mlDiffusiveCouplingE (mlEuclideanEquiv u) (mlEuclideanEquiv w) := fun u w ↦ by
    simp only [map_add, map_smul, mlVectorFieldE_apply, mlDiffusiveCouplingE_apply,
      ContinuousLinearEquiv.symm_apply_apply]
  refine forall_congr' fun t ↦ ?_
  rw [hcomp x₁ _ t, hcomp x₂ _ t, hrhs, hrhs]

/-- Exact identification of the frequency-normalized coupled delayed Morris--Lecar system
`IsNormalizedMorrisLecarDelayedSol` with `IsFullDelayedPairSol` on `EuclideanSpace ℝ (Fin 2)`
for vector field $\frac{1}{\Omega} F$, coupling operator $\frac{1}{\Omega} G$, coupling strength
$\varepsilon$, and rescaled delay $\Omega\tau$. -/
theorem isNormalizedMorrisLecarDelayedSol_iff_isFullDelayedPairSol (p : MorrisLecarNeuron) (τ : ℝ)
    (y₁ y₂ : ℝ → ℝ × ℝ) :
    IsNormalizedMorrisLecarDelayedSol p τ y₁ y₂ ↔
      IsFullDelayedPairSol (fun v ↦ (1 / p.Ω) • mlVectorFieldE p v)
        (fun u v ↦ (1 / p.Ω) • mlDiffusiveCouplingE u v) p.ε (p.Ω * τ)
        (fun s ↦ mlEuclideanEquiv (y₁ s)) (fun s ↦ mlEuclideanEquiv (y₂ s)) := by
  rw [isNormalizedMorrisLecarDelayedSol_iff_eq, isFullDelayedPairSol_iff]
  have hcomp : ∀ (y : ℝ → ℝ × ℝ) (v : ℝ × ℝ) (s : ℝ),
      HasDerivAt y v s ↔
        HasDerivAt (fun r ↦ mlEuclideanEquiv (y r)) (mlEuclideanEquiv v) s := by
    intro y v s
    constructor
    · intro h
      exact mlEuclideanEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s h
    · intro h
      have hback := mlEuclideanEquiv.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s h
      have hfun : (mlEuclideanEquiv.symm ∘ fun r ↦ mlEuclideanEquiv (y r)) = y :=
        funext fun r ↦ mlEuclideanEquiv.symm_apply_apply (y r)
      simpa [hfun] using hback
  have hrhs : ∀ (u w : ℝ × ℝ),
      mlEuclideanEquiv ((1 / p.Ω) • mlVectorField p u + (p.ε / p.Ω) • mlDiffusiveCoupling u w) =
        (1 / p.Ω) • mlVectorFieldE p (mlEuclideanEquiv u) +
          p.ε • ((1 / p.Ω) • mlDiffusiveCouplingE (mlEuclideanEquiv u) (mlEuclideanEquiv w)) := by
    intro u w
    simp only [map_add, map_smul, mlVectorFieldE_apply, mlDiffusiveCouplingE_apply,
      ContinuousLinearEquiv.symm_apply_apply, smul_smul]
    congr 2
    ring
  refine forall_congr' fun s ↦ ?_
  rw [hcomp y₁ _ s, hcomp y₂ _ s, hrhs, hrhs]

/-! ### Four-harmonic Fourier interaction functions and phase-locking -/

/-- Four-harmonic $2\pi$-periodic Fourier phase-interaction function
$H(\phi) = a_0 + \sum_{k=1}^4 (a_k \cos(k\phi) + b_k \sin(k\phi))$. -/
noncomputable def fourHarmonicH (a₀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ ϕ : ℝ) : ℝ :=
  a₀ + a₁ * Real.cos ϕ + a₂ * Real.cos (2 * ϕ) + a₃ * Real.cos (3 * ϕ) +
    a₄ * Real.cos (4 * ϕ) + b₁ * Real.sin ϕ + b₂ * Real.sin (2 * ϕ) +
    b₃ * Real.sin (3 * ϕ) + b₄ * Real.sin (4 * ϕ)

theorem fourHarmonicH_def (a₀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ ϕ : ℝ) :
    fourHarmonicH a₀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ ϕ =
      a₀ + a₁ * Real.cos ϕ + a₂ * Real.cos (2 * ϕ) + a₃ * Real.cos (3 * ϕ) +
        a₄ * Real.cos (4 * ϕ) + b₁ * Real.sin ϕ + b₂ * Real.sin (2 * ϕ) +
        b₃ * Real.sin (3 * ϕ) + b₄ * Real.sin (4 * ϕ) := rfl

@[simp, grind =] theorem fourHarmonicH_apply (a₀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ ϕ : ℝ) :
    fourHarmonicH a₀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ ϕ =
      a₀ + a₁ * Real.cos ϕ + a₂ * Real.cos (2 * ϕ) + a₃ * Real.cos (3 * ϕ) +
        a₄ * Real.cos (4 * ϕ) + b₁ * Real.sin ϕ + b₂ * Real.sin (2 * ϕ) +
        b₃ * Real.sin (3 * ϕ) + b₄ * Real.sin (4 * ϕ) := rfl

/-- First derivative $H'(\phi) = \sum_{k=1}^4 (-k a_k \sin(k\phi) + k b_k \cos(k\phi))$ of a
four-harmonic Fourier interaction function. -/
noncomputable def fourHarmonicHDeriv (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ ϕ : ℝ) : ℝ :=
  -a₁ * Real.sin ϕ - 2 * a₂ * Real.sin (2 * ϕ) - 3 * a₃ * Real.sin (3 * ϕ) -
    4 * a₄ * Real.sin (4 * ϕ) + b₁ * Real.cos ϕ + 2 * b₂ * Real.cos (2 * ϕ) +
    3 * b₃ * Real.cos (3 * ϕ) + 4 * b₄ * Real.cos (4 * ϕ)

theorem fourHarmonicHDeriv_def (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ ϕ : ℝ) :
    fourHarmonicHDeriv a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ ϕ =
      -a₁ * Real.sin ϕ - 2 * a₂ * Real.sin (2 * ϕ) - 3 * a₃ * Real.sin (3 * ϕ) -
        4 * a₄ * Real.sin (4 * ϕ) + b₁ * Real.cos ϕ + 2 * b₂ * Real.cos (2 * ϕ) +
        3 * b₃ * Real.cos (3 * ϕ) + 4 * b₄ * Real.cos (4 * ϕ) := rfl

@[simp, grind =] theorem fourHarmonicHDeriv_apply (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ ϕ : ℝ) :
    fourHarmonicHDeriv a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ ϕ =
      -a₁ * Real.sin ϕ - 2 * a₂ * Real.sin (2 * ϕ) - 3 * a₃ * Real.sin (3 * ϕ) -
        4 * a₄ * Real.sin (4 * ϕ) + b₁ * Real.cos ϕ + 2 * b₂ * Real.cos (2 * ϕ) +
        3 * b₃ * Real.cos (3 * ϕ) + 4 * b₄ * Real.cos (4 * ϕ) := rfl

/-- Second derivative $H''(\phi) = \sum_{k=1}^4 (-k^2 a_k \cos(k\phi) - k^2 b_k \sin(k\phi))$ of
a four-harmonic Fourier interaction function. -/
noncomputable def fourHarmonicHSecondDeriv (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ ϕ : ℝ) : ℝ :=
  -a₁ * Real.cos ϕ - 4 * a₂ * Real.cos (2 * ϕ) - 9 * a₃ * Real.cos (3 * ϕ) -
    16 * a₄ * Real.cos (4 * ϕ) - b₁ * Real.sin ϕ - 4 * b₂ * Real.sin (2 * ϕ) -
    9 * b₃ * Real.sin (3 * ϕ) - 16 * b₄ * Real.sin (4 * ϕ)

theorem fourHarmonicHSecondDeriv_def (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ ϕ : ℝ) :
    fourHarmonicHSecondDeriv a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ ϕ =
      -a₁ * Real.cos ϕ - 4 * a₂ * Real.cos (2 * ϕ) - 9 * a₃ * Real.cos (3 * ϕ) -
        16 * a₄ * Real.cos (4 * ϕ) - b₁ * Real.sin ϕ - 4 * b₂ * Real.sin (2 * ϕ) -
        9 * b₃ * Real.sin (3 * ϕ) - 16 * b₄ * Real.sin (4 * ϕ) := rfl

@[simp, grind =] theorem fourHarmonicHSecondDeriv_apply (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ ϕ : ℝ) :
    fourHarmonicHSecondDeriv a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ ϕ =
      -a₁ * Real.cos ϕ - 4 * a₂ * Real.cos (2 * ϕ) - 9 * a₃ * Real.cos (3 * ϕ) -
        16 * a₄ * Real.cos (4 * ϕ) - b₁ * Real.sin ϕ - 4 * b₂ * Real.sin (2 * ϕ) -
        9 * b₃ * Real.sin (3 * ϕ) - 16 * b₄ * Real.sin (4 * ϕ) := rfl

private theorem cos_int_mul_add_two_pi (k : ℤ) (ϕ : ℝ) :
    Real.cos ((k : ℝ) * (ϕ + 2 * Real.pi)) = Real.cos ((k : ℝ) * ϕ) := by
  rw [show (k : ℝ) * (ϕ + 2 * Real.pi) = (k : ℝ) * ϕ + (k : ℤ) * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi]

private theorem sin_int_mul_add_two_pi (k : ℤ) (ϕ : ℝ) :
    Real.sin ((k : ℝ) * (ϕ + 2 * Real.pi)) = Real.sin ((k : ℝ) * ϕ) := by
  rw [show (k : ℝ) * (ϕ + 2 * Real.pi) = (k : ℝ) * ϕ + (k : ℤ) * (2 * Real.pi) by ring,
    Real.sin_add_int_mul_two_pi]

/-- Periodicity ($2\pi$-periodic) of `fourHarmonicH`. -/
theorem periodic_fourHarmonicH (a₀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ) :
    Function.Periodic (fourHarmonicH a₀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄) (2 * Real.pi) := by
  intro ϕ
  have c2 := cos_int_mul_add_two_pi 2 ϕ; have s2 := sin_int_mul_add_two_pi 2 ϕ
  have c3 := cos_int_mul_add_two_pi 3 ϕ; have s3 := sin_int_mul_add_two_pi 3 ϕ
  have c4 := cos_int_mul_add_two_pi 4 ϕ; have s4 := sin_int_mul_add_two_pi 4 ϕ
  norm_num at c2 s2 c3 s3 c4 s4
  simp only [fourHarmonicH_apply, Real.cos_add_two_pi, Real.sin_add_two_pi, c2, s2, c3, s3, c4, s4]

/-- Smoothness ($C^n$, including $n = \infty$) of `fourHarmonicH`. -/
theorem contDiff_fourHarmonicH {n : WithTop ℕ∞} (a₀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ) :
    ContDiff ℝ n (fourHarmonicH a₀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄) := by
  have hc : ∀ k : ℝ, ContDiff ℝ n (fun ϕ : ℝ ↦ Real.cos (k * ϕ)) := fun k ↦
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hs : ∀ k : ℝ, ContDiff ℝ n (fun ϕ : ℝ ↦ Real.sin (k * ϕ)) := fun k ↦
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  change ContDiff ℝ n (fun ϕ : ℝ ↦
    a₀ + a₁ * Real.cos ϕ + a₂ * Real.cos (2 * ϕ) + a₃ * Real.cos (3 * ϕ) +
      a₄ * Real.cos (4 * ϕ) + b₁ * Real.sin ϕ + b₂ * Real.sin (2 * ϕ) +
      b₃ * Real.sin (3 * ϕ) + b₄ * Real.sin (4 * ϕ))
  exact ((((((((contDiff_const.add (contDiff_const.mul Real.contDiff_cos)).add
    (contDiff_const.mul (hc 2))).add (contDiff_const.mul (hc 3))).add
    (contDiff_const.mul (hc 4))).add (contDiff_const.mul Real.contDiff_sin)).add
    (contDiff_const.mul (hs 2))).add (contDiff_const.mul (hs 3))).add
    (contDiff_const.mul (hs 4)))

private theorem hasDerivAt_cos_mul (k ϕ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.cos (k * x)) (-k * Real.sin (k * ϕ)) ϕ :=
  ((Real.hasDerivAt_cos (k * ϕ)).scomp ϕ
    (by simpa using (hasDerivAt_id ϕ).const_mul k)).congr_deriv (by ring)

private theorem hasDerivAt_sin_mul (k ϕ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.sin (k * x)) (k * Real.cos (k * ϕ)) ϕ :=
  ((Real.hasDerivAt_sin (k * ϕ)).scomp ϕ
    (by simpa using (hasDerivAt_id ϕ).const_mul k)).congr_deriv (by ring)

/-- Exact analytic derivative of `fourHarmonicH`. -/
theorem hasDerivAt_fourHarmonicH (a₀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ ϕ : ℝ) :
    HasDerivAt (fourHarmonicH a₀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄)
      (fourHarmonicHDeriv a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ ϕ) ϕ := by
  have hsum := (((((((((Real.hasDerivAt_cos ϕ).const_mul a₁).const_add a₀).add
    ((hasDerivAt_cos_mul 2 ϕ).const_mul a₂)).add
    ((hasDerivAt_cos_mul 3 ϕ).const_mul a₃)).add
    ((hasDerivAt_cos_mul 4 ϕ).const_mul a₄)).add
    ((Real.hasDerivAt_sin ϕ).const_mul b₁)).add
    ((hasDerivAt_sin_mul 2 ϕ).const_mul b₂)).add
    ((hasDerivAt_sin_mul 3 ϕ).const_mul b₃)).add
    ((hasDerivAt_sin_mul 4 ϕ).const_mul b₄)
  exact hsum.congr_deriv (by rw [fourHarmonicHDeriv_apply]; ring)

@[simp] theorem deriv_fourHarmonicH (a₀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ ϕ : ℝ) :
    deriv (fourHarmonicH a₀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄) ϕ =
      fourHarmonicHDeriv a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ ϕ :=
  (hasDerivAt_fourHarmonicH a₀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ ϕ).deriv

/-- Exact analytic second derivative of `fourHarmonicH`. -/
theorem hasDerivAt_fourHarmonicHDeriv (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ ϕ : ℝ) :
    HasDerivAt (fourHarmonicHDeriv a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄)
      (fourHarmonicHSecondDeriv a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ ϕ) ϕ := by
  have hsum := (((((((((Real.hasDerivAt_sin ϕ).const_mul (-a₁)).add
    ((hasDerivAt_sin_mul 2 ϕ).const_mul (-2 * a₂))).add
    ((hasDerivAt_sin_mul 3 ϕ).const_mul (-3 * a₃))).add
    ((hasDerivAt_sin_mul 4 ϕ).const_mul (-4 * a₄))).add
    ((Real.hasDerivAt_cos ϕ).const_mul b₁)).add
    ((hasDerivAt_cos_mul 2 ϕ).const_mul (2 * b₂))).add
    ((hasDerivAt_cos_mul 3 ϕ).const_mul (3 * b₃))).add
    ((hasDerivAt_cos_mul 4 ϕ).const_mul (4 * b₄)))
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_) |>.congr_deriv ?_
  · simp only [Pi.add_apply, fourHarmonicHDeriv_apply]; ring
  · rw [fourHarmonicHSecondDeriv_apply]; ring

@[simp] theorem deriv_fourHarmonicHDeriv (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ ϕ : ℝ) :
    deriv (fourHarmonicHDeriv a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄) ϕ =
      fourHarmonicHSecondDeriv a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ ϕ :=
  (hasDerivAt_fourHarmonicHDeriv a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ ϕ).deriv

/-- Four-harmonic Fourier interaction function $H_I(\phi)$ for Morris--Lecar Parameter Set I. -/
noncomputable def phaseH_I (ϕ : ℝ) : ℝ :=
  fourHarmonicH (2915252 / 1000000) (-2684797 / 1000000) (-3278022 / 10000000)
    (5596774 / 100000000) (351635 / 10000000) (4908449 / 1000000)
    (-7020183 / 10000000) (-9934668 / 100000000) (-1104474 / 100000000) ϕ

theorem phaseH_I_def (ϕ : ℝ) :
    phaseH_I ϕ = fourHarmonicH (2915252 / 1000000) (-2684797 / 1000000) (-3278022 / 10000000)
      (5596774 / 100000000) (351635 / 10000000) (4908449 / 1000000)
      (-7020183 / 10000000) (-9934668 / 100000000) (-1104474 / 100000000) ϕ := rfl

@[simp, grind =] theorem phaseH_I_apply (ϕ : ℝ) :
    phaseH_I ϕ = fourHarmonicH (2915252 / 1000000) (-2684797 / 1000000) (-3278022 / 10000000)
      (5596774 / 100000000) (351635 / 10000000) (4908449 / 1000000)
      (-7020183 / 10000000) (-9934668 / 100000000) (-1104474 / 100000000) ϕ := rfl

theorem periodic_phaseH_I : Function.Periodic phaseH_I (2 * Real.pi) :=
  periodic_fourHarmonicH _ _ _ _ _ _ _ _ _

theorem contDiff_phaseH_I {n : WithTop ℕ∞} : ContDiff ℝ n phaseH_I :=
  contDiff_fourHarmonicH _ _ _ _ _ _ _ _ _

/-- Four-harmonic Fourier interaction function $H_{II}(\phi)$ for Morris--Lecar Parameter Set II.
-/
noncomputable def phaseH_II (ϕ : ℝ) : ℝ :=
  fourHarmonicH (6271561 / 10000000) (-5209326 / 10000000) (-8538575 / 100000000)
    (-5648281 / 1000000000) (-2642404 / 10000000000) (1595618 / 1000000)
    (-4727176 / 100000000) (-301241 / 100000000) (-2760313 / 1000000000) ϕ

theorem phaseH_II_def (ϕ : ℝ) :
    phaseH_II ϕ = fourHarmonicH (6271561 / 10000000) (-5209326 / 10000000) (-8538575 / 100000000)
      (-5648281 / 1000000000) (-2642404 / 10000000000) (1595618 / 1000000)
      (-4727176 / 100000000) (-301241 / 100000000) (-2760313 / 1000000000) ϕ := rfl

@[simp, grind =] theorem phaseH_II_apply (ϕ : ℝ) :
    phaseH_II ϕ = fourHarmonicH (6271561 / 10000000) (-5209326 / 10000000) (-8538575 / 100000000)
      (-5648281 / 1000000000) (-2642404 / 10000000000) (1595618 / 1000000)
      (-4727176 / 100000000) (-301241 / 100000000) (-2760313 / 1000000000) ϕ := rfl

theorem periodic_phaseH_II : Function.Periodic phaseH_II (2 * Real.pi) :=
  periodic_fourHarmonicH _ _ _ _ _ _ _ _ _

theorem contDiff_phaseH_II {n : WithTop ℕ∞} : ContDiff ℝ n phaseH_II :=
  contDiff_fourHarmonicH _ _ _ _ _ _ _ _ _

/-- Phase-locked state $(\omega, \psi)$ of the delayed phase-deviation model associated with
Morris--Lecar parameters $p$, coupling delay $\tau$, and interaction function $H$, where
$\eta = \varepsilon \Omega \tau$. -/
def IsMLLockedState (p : MorrisLecarNeuron) (τ : ℝ) (H : ℝ → ℝ) (ω ψ : ℝ) : Prop :=
  ω = (1 / p.Ω) * H (ψ - ω * (p.ε * p.Ω * τ) - p.Ω * τ) ∧
  ω = (1 / p.Ω) * H (-ψ - ω * (p.ε * p.Ω * τ) - p.Ω * τ)

theorem isMLLockedState_def (p : MorrisLecarNeuron) (τ : ℝ) (H : ℝ → ℝ) (ω ψ : ℝ) :
    IsMLLockedState p τ H ω ψ =
      (ω = (1 / p.Ω) * H (ψ - ω * (p.ε * p.Ω * τ) - p.Ω * τ) ∧
       ω = (1 / p.Ω) * H (-ψ - ω * (p.ε * p.Ω * τ) - p.Ω * τ)) := rfl

@[simp, grind =]
theorem isMLLockedState_iff (p : MorrisLecarNeuron) (τ : ℝ) (H : ℝ → ℝ) (ω ψ : ℝ) :
    IsMLLockedState p τ H ω ψ ↔
      ω = (1 / p.Ω) * H (ψ - ω * (p.ε * p.Ω * τ) - p.Ω * τ) ∧
      ω = (1 / p.Ω) * H (-ψ - ω * (p.ε * p.Ω * τ) - p.Ω * τ) := Iff.rfl

/-- Equivalence between `IsMLLockedState` and `Dynamics.delayedPhaseLockResidual` with
effective coupling strength $\Omega^{-1}$, effective phase delay $\eta = \varepsilon\Omega\tau$,
and phase-shifted interaction function $\phi \mapsto H(\phi - \Omega\tau)$. -/
theorem isMLLockedState_iff_delayedPhaseLockResidual
    (p : MorrisLecarNeuron) (τ : ℝ) (H : ℝ → ℝ) (ω ψ : ℝ) :
    IsMLLockedState p τ H ω ψ ↔
      Dynamics.delayedPhaseLockResidual 0 0 (1 / p.Ω) (p.ε * p.Ω * τ)
        (fun φ ↦ H (φ - p.Ω * τ)) (fun φ ↦ H (φ - p.Ω * τ)) ω ψ := by
  rw [isMLLockedState_iff, Dynamics.delayedPhaseLockResidual_iff]
  simp only [zero_add]

/-- Reflection symmetry $\psi \mapsto 2\pi - \psi$ for `IsMLLockedState` when $H$ is
$2\pi$-periodic. -/
theorem isMLLockedState_two_pi_sub (p : MorrisLecarNeuron) (τ : ℝ) {H : ℝ → ℝ}
    (hH : Function.Periodic H (2 * Real.pi)) (ω ψ : ℝ) :
    IsMLLockedState p τ H ω (2 * Real.pi - ψ) ↔ IsMLLockedState p τ H ω ψ := by
  rw [isMLLockedState_iff_delayedPhaseLockResidual, isMLLockedState_iff_delayedPhaseLockResidual]
  refine Dynamics.delayedPhaseLockResidual_two_pi_sub 0 (1 / p.Ω) (p.ε * p.Ω * τ) ?_ ω ψ
  intro φ; dsimp only
  rw [show (φ + 2 * Real.pi) - p.Ω * τ = (φ - p.Ω * τ) + 2 * Real.pi by ring, hH]

/-! ### Elementary Taylor bounds and angle reduction modulo $\pi/2$ -/

private theorem abs_add4_le (a b c d : ℝ) :
    |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  have t1 := abs_add_le (a + b + c) d; have t2 := abs_add_le (a + b) c; have t3 := abs_add_le a b
  linarith

private theorem abs_add8_le (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ) :
    |a₁ + a₂ + a₃ + a₄ + b₁ + b₂ + b₃ + b₄| ≤
      |a₁| + |a₂| + |a₃| + |a₄| + |b₁| + |b₂| + |b₃| + |b₄| := by
  have t1 := abs_add_le (a₁ + a₂ + a₃ + a₄ + b₁ + b₂ + b₃) b₄
  have t2 := abs_add_le (a₁ + a₂ + a₃ + a₄ + b₁ + b₂) b₃
  have t3 := abs_add_le (a₁ + a₂ + a₃ + a₄ + b₁) b₂
  have t4 := abs_add_le (a₁ + a₂ + a₃ + a₄) b₁
  have t5 := abs_add4_le a₁ a₂ a₃ a₄
  linarith

private theorem nonneg_of_hasDerivAt_nonneg {P Q : ℝ → ℝ} (hP0 : P 0 = 0)
    (hPQ : ∀ t, HasDerivAt P (Q t) t) (hQ : ∀ t, 0 ≤ t → 0 ≤ Q t)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ P x := by
  have hdiff : Differentiable ℝ P := fun t ↦ (hPQ t).differentiableAt
  have hmono : MonotoneOn P (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun t ht ↦ (hPQ t).deriv ▸ hQ t (interior_subset ht)
  simpa [hP0] using hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx

private theorem sin_le_self_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x - Real.sin x :=
  nonneg_of_hasDerivAt_nonneg (by simp) (fun t ↦ (hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
    (fun t _ ↦ sub_nonneg.mpr (Real.cos_le_one t)) hx

private theorem one_sub_sq_le_cos_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.cos x - (1 - x ^ 2 / 2) :=
  nonneg_of_hasDerivAt_nonneg (by norm_num) (fun t ↦ ((Real.hasDerivAt_cos t).sub
    ((hasDerivAt_const t 1).sub ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv (by ring))
    (fun _ ↦ sin_le_self_nonneg) hx

private theorem sub_cube_le_sin_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.sin x - (x - x ^ 3 / 6) :=
  nonneg_of_hasDerivAt_nonneg (by norm_num) (fun t ↦ ((Real.hasDerivAt_sin t).sub
    ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv (by ring))
    (fun _ ↦ one_sub_sq_le_cos_nonneg) hx

private theorem cos_le_deg4_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x :=
  nonneg_of_hasDerivAt_nonneg (by norm_num) (fun t ↦ ((((hasDerivAt_const t 1).sub
    ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24)).sub
    (Real.hasDerivAt_cos t)).congr_deriv (by ring)) (fun _ ↦ sub_cube_le_sin_nonneg) hx

private theorem sin_le_deg5_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x :=
  nonneg_of_hasDerivAt_nonneg (by norm_num) (fun t ↦ ((((hasDerivAt_id t).sub
    ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 5 t).div_const 120)).sub
    (Real.hasDerivAt_sin t)).congr_deriv (by ring)) (fun _ ↦ cos_le_deg4_nonneg) hx

private theorem deg6_le_cos_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) :=
  nonneg_of_hasDerivAt_nonneg (by norm_num) (fun t ↦ ((Real.hasDerivAt_cos t).sub
    ((((hasDerivAt_const t 1).sub ((hasDerivAt_pow 2 t).div_const 2)).add
    ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720))).congr_deriv
    (by ring)) (fun _ ↦ sin_le_deg5_nonneg) hx

private theorem deg7_le_sin_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) :=
  nonneg_of_hasDerivAt_nonneg (by norm_num) (fun t ↦ ((Real.hasDerivAt_sin t).sub
    ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
    ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040))).congr_deriv
    (by ring)) (fun _ ↦ deg6_le_cos_nonneg) hx

private theorem cos_le_deg8_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - Real.cos x :=
  nonneg_of_hasDerivAt_nonneg (by norm_num) (fun t ↦ (((((hasDerivAt_const t 1).sub
    ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24)).sub
    ((hasDerivAt_pow 6 t).div_const 720)).add ((hasDerivAt_pow 8 t).div_const 40320) |>.sub
    (Real.hasDerivAt_cos t)).congr_deriv (by ring)) (fun _ ↦ deg7_le_sin_nonneg) hx

private theorem sin_le_deg9_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880) - Real.sin x :=
  nonneg_of_hasDerivAt_nonneg (by norm_num) (fun t ↦ (((((hasDerivAt_id t).sub
    ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 5 t).div_const 120)).sub
    ((hasDerivAt_pow 7 t).div_const 5040)).add ((hasDerivAt_pow 9 t).div_const 362880) |>.sub
    (Real.hasDerivAt_sin t)).congr_deriv (by ring)) (fun _ ↦ cos_le_deg8_nonneg) hx

private noncomputable def cosTaylor6 (x : ℝ) : ℝ := 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720
private noncomputable def sinTaylor7 (x : ℝ) : ℝ := x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040

private theorem abs_pow_div_le {z M : ℝ} (hz : |z| ≤ 1) {n : ℕ} (hM : 0 < M) :
    |z ^ n / M| ≤ 1 / M := by
  rw [abs_div, abs_pow, abs_of_pos hM]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (abs_nonneg z) hz) hM.le

private theorem abs_cos_sub_cosTaylor6_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.cos x - cosTaylor6 x| ≤ 1 / 40320 := by
  have hlo := deg6_le_cos_nonneg (abs_nonneg x); have hhi := cos_le_deg8_nonneg (abs_nonneg x)
  have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
  rw [Real.cos_abs, show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring,
    show |x| ^ 6 = (|x| ^ 2) ^ 3 by ring, hsq] at hlo
  rw [Real.cos_abs, show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring,
    show |x| ^ 6 = (|x| ^ 2) ^ 3 by ring, show |x| ^ 8 = (|x| ^ 2) ^ 4 by ring, hsq] at hhi
  have hx8 : x ^ 8 ≤ 1 := by
    have h1 : x ^ 2 ≤ 1 := by nlinarith [abs_le.mp hx]
    calc x ^ 8 = (x ^ 2) ^ 4 := by ring
      _ ≤ 1 ^ 4 := pow_le_pow_left₀ (sq_nonneg x) h1 4
      _ = 1 := one_pow 4
  rw [cosTaylor6]; exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem abs_sin_sub_sinTaylor7_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.sin x - sinTaylor7 x| ≤ 1 / 362880 := by
  rcases le_total 0 x with hx0 | hx0
  · have hlo := deg7_le_sin_nonneg hx0; have hhi := sin_le_deg9_nonneg hx0
    have hx9 : x ^ 9 ≤ 1 := pow_le_one₀ hx0 (abs_le.mp hx).2
    rw [sinTaylor7]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hnx0 : 0 ≤ -x := neg_nonneg.mpr hx0
    have hlo := deg7_le_sin_nonneg hnx0; have hhi := sin_le_deg9_nonneg hnx0
    have hnx9 : (-x) ^ 9 ≤ 1 := pow_le_one₀ hnx0 (neg_le.mp (abs_le.mp hx).1)
    rw [Real.sin_neg] at hlo hhi; rw [sinTaylor7]; exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem abs_cosTaylor6_sub_le {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |cosTaylor6 x - cosTaylor6 y| ≤ 2 * |x - y| := by
  have hd : ∀ z : ℝ, HasDerivAt cosTaylor6 (-z + z ^ 3 / 6 - z ^ 5 / 120) z := fun z ↦
    ((((hasDerivAt_const z 1).sub ((hasDerivAt_pow 2 z).div_const 2)).add
      ((hasDerivAt_pow 4 z).div_const 24)).sub ((hasDerivAt_pow 6 z).div_const 720)).congr_deriv
      (by ring)
  have hbd : ∀ z ∈ Set.Icc (-1 : ℝ) 1, ‖deriv cosTaylor6 z‖ ≤ 2 := fun z hz ↦ by
    rw [(hd z).deriv, Real.norm_eq_abs]; have hz1 := abs_le.mpr hz
    have h3 := abs_pow_div_le hz1 (n := 3) (by norm_num : (0 : ℝ) < 6)
    have h5 := abs_pow_div_le hz1 (n := 5) (by norm_num : (0 : ℝ) < 120)
    have t1 := abs_sub (-z + z ^ 3 / 6) (z ^ 5 / 120)
    have t2 := abs_add_le (-z) (z ^ 3 / 6); rw [abs_neg] at t2; linarith
  simpa [Real.norm_eq_abs, mul_comm] using
    (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ (hd z).differentiableAt) hbd (abs_le.mp hy) (abs_le.mp hx)

private theorem abs_sinTaylor7_sub_le {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |sinTaylor7 x - sinTaylor7 y| ≤ 2 * |x - y| := by
  have hd : ∀ z : ℝ, HasDerivAt sinTaylor7 (1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720) z :=
    fun z ↦ ((((hasDerivAt_id z).sub ((hasDerivAt_pow 3 z).div_const 6)).add
      ((hasDerivAt_pow 5 z).div_const 120)).sub ((hasDerivAt_pow 7 z).div_const 5040)).congr_deriv
      (by ring)
  have hbd : ∀ z ∈ Set.Icc (-1 : ℝ) 1, ‖deriv sinTaylor7 z‖ ≤ 2 := fun z hz ↦ by
    rw [(hd z).deriv, Real.norm_eq_abs]; have hz1 := abs_le.mpr hz
    have h2 := abs_pow_div_le hz1 (n := 2) (by norm_num : (0 : ℝ) < 2)
    have h4 := abs_pow_div_le hz1 (n := 4) (by norm_num : (0 : ℝ) < 24)
    have h6 := abs_pow_div_le hz1 (n := 6) (by norm_num : (0 : ℝ) < 720)
    have t1 := abs_sub (1 - z ^ 2 / 2 + z ^ 4 / 24) (z ^ 6 / 720)
    have t2 := abs_add_le (1 - z ^ 2 / 2) (z ^ 4 / 24)
    have t3 := abs_sub (1 : ℝ) (z ^ 2 / 2); rw [abs_one] at t3; linarith
  simpa [Real.norm_eq_abs, mul_comm] using
    (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ (hd z).differentiableAt) hbd (abs_le.mp hy) (abs_le.mp hx)

private noncomputable def reducedCos (r : Fin 4) (δ : ℝ) : ℝ :=
  if r.val = 0 then Real.cos δ else if r.val = 1 then -Real.sin δ
  else if r.val = 2 then -Real.cos δ else Real.sin δ

private noncomputable def reducedSin (r : Fin 4) (δ : ℝ) : ℝ :=
  if r.val = 0 then Real.sin δ else if r.val = 1 then Real.cos δ
  else if r.val = 2 then -Real.sin δ else -Real.cos δ

private noncomputable def reducedCosPoly (r : Fin 4) (δ : ℝ) : ℝ :=
  if r.val = 0 then cosTaylor6 δ else if r.val = 1 then -sinTaylor7 δ
  else if r.val = 2 then -cosTaylor6 δ else sinTaylor7 δ

private noncomputable def reducedSinPoly (r : Fin 4) (δ : ℝ) : ℝ :=
  if r.val = 0 then sinTaylor7 δ else if r.val = 1 then cosTaylor6 δ
  else if r.val = 2 then -sinTaylor7 δ else -cosTaylor6 δ

/-- Quadrant-reduced rational Taylor polynomial for $\cos(\delta + r\pi/2)$. -/
def reducedCosPolyQ (r : Fin 4) (δ : ℚ) : ℚ :=
  let c := 1 - δ ^ 2 / 2 + δ ^ 4 / 24 - δ ^ 6 / 720
  let s := δ - δ ^ 3 / 6 + δ ^ 5 / 120 - δ ^ 7 / 5040
  if r.val = 0 then c else if r.val = 1 then -s else if r.val = 2 then -c else s

/-- Quadrant-reduced rational Taylor polynomial for $\sin(\delta + r\pi/2)$. -/
def reducedSinPolyQ (r : Fin 4) (δ : ℚ) : ℚ :=
  let c := 1 - δ ^ 2 / 2 + δ ^ 4 / 24 - δ ^ 6 / 720
  let s := δ - δ ^ 3 / 6 + δ ^ 5 / 120 - δ ^ 7 / 5040
  if r.val = 0 then s else if r.val = 1 then c else if r.val = 2 then -s else -c

private theorem reducedCosPolyQ_coe (r : Fin 4) (δ : ℚ) :
    (reducedCosPolyQ r δ : ℝ) = reducedCosPoly r (δ : ℝ) := by
  fin_cases r <;> simp [reducedCosPolyQ, reducedCosPoly, cosTaylor6, sinTaylor7]

private theorem reducedSinPolyQ_coe (r : Fin 4) (δ : ℚ) :
    (reducedSinPolyQ r δ : ℝ) = reducedSinPoly r (δ : ℝ) := by
  fin_cases r <;> simp [reducedSinPolyQ, reducedSinPoly, cosTaylor6, sinTaylor7]

private theorem cos_and_sin_eq_reduced (θ : ℝ) (m : ℤ) (r : Fin 4) :
    let δ := θ - ((4 * m + (r : ℤ) : ℤ) : ℝ) * (Real.pi / 2)
    Real.cos θ = reducedCos r δ ∧ Real.sin θ = reducedSin r δ := by
  intro δ; fin_cases r <;> simp only [reducedCos, reducedSin, ↓reduceIte]
  · rw [show θ = δ + m * (2 * Real.pi) by dsimp [δ]; push_cast; ring,
      Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]; exact ⟨rfl, rfl⟩
  · rw [show θ = (δ + Real.pi / 2) + m * (2 * Real.pi) by dsimp [δ]; push_cast; ring,
      Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; exact ⟨rfl, rfl⟩
  · rw [show θ = (δ + Real.pi) + m * (2 * Real.pi) by dsimp [δ]; push_cast; ring,
      Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
      Real.cos_add_pi, Real.sin_add_pi]; exact ⟨rfl, rfl⟩
  · rw [show θ = (δ - Real.pi / 2) + (m + 1 : ℤ) * (2 * Real.pi) by dsimp [δ]; push_cast; ring,
      Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
      Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]; exact ⟨rfl, rfl⟩

private theorem abs_neg_sub_neg (a b : ℝ) : |-a - -b| = |a - b| := by
  rw [show -a - -b = -(a - b) by ring, abs_neg]

private theorem reduced_sub_poly_le (r : Fin 4) {δ : ℝ} (hδ : |δ| ≤ 1) :
    |reducedCos r δ - reducedCosPoly r δ| ≤ 1 / 40320 ∧
      |reducedSin r δ - reducedSinPoly r δ| ≤ 1 / 40320 := by
  have hc := abs_cos_sub_cosTaylor6_le hδ
  have hs := (abs_sin_sub_sinTaylor7_le hδ).trans (by norm_num : (1 / 362880 : ℝ) ≤ 1 / 40320)
  fin_cases r <;>
    simp only [reducedCos, reducedSin, reducedCosPoly, reducedSinPoly, Nat.reduceEqDiff, ↓reduceIte]
  · exact ⟨hc, hs⟩
  · rw [abs_neg_sub_neg]; exact ⟨hs, hc⟩
  · rw [abs_neg_sub_neg, abs_neg_sub_neg]; exact ⟨hc, hs⟩
  · rw [abs_neg_sub_neg]; exact ⟨hs, hc⟩

private theorem reducedPoly_sub_le (r : Fin 4) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |reducedCosPoly r x - reducedCosPoly r y| ≤ 2 * |x - y| ∧
      |reducedSinPoly r x - reducedSinPoly r y| ≤ 2 * |x - y| := by
  have hc := abs_cosTaylor6_sub_le hx hy; have hs := abs_sinTaylor7_sub_le hx hy
  fin_cases r <;> simp only [reducedCosPoly, reducedSinPoly, Nat.reduceEqDiff, ↓reduceIte]
  · exact ⟨hc, hs⟩
  · rw [abs_neg_sub_neg]; exact ⟨hs, hc⟩
  · rw [abs_neg_sub_neg, abs_neg_sub_neg]; exact ⟨hc, hs⟩
  · rw [abs_neg_sub_neg]; exact ⟨hs, hc⟩

/-- Certified rational quadrant-reduction certificate `TrigBoxQ θ m r δ₀ c s`: verifies that
$\theta - (4m + r)\frac{\pi}{2} \approx \delta_0 \in [-4/5, 4/5]$ and that $(c, s) \in [-1, 1]^2$
approximate $(\cos\theta, \sin\theta)$ via degree-6/7 reduced Taylor polynomials. -/
def TrigBoxQ (θ : ℚ) (m : ℤ) (r : Fin 4) (δ₀ c s : ℚ) : Prop :=
  |δ₀| ≤ 4 / 5 ∧ |(4 * (m : ℚ) + (r.val : ℚ))| ≤ 1000 ∧
  |θ - (4 * (m : ℚ) + (r.val : ℚ)) *
    (3141592653589793238465 / (2 * 10 ^ 21)) - δ₀| ≤ 5 / 10 ^ 7 ∧
  |reducedCosPolyQ r δ₀ - c| ≤ 1 / 10 ^ 6 ∧
  |reducedSinPolyQ r δ₀ - s| ≤ 1 / 10 ^ 6 ∧ |c| ≤ 1 ∧ |s| ≤ 1

@[simp, grind =] theorem trigBoxQ_iff (θ : ℚ) (m : ℤ) (r : Fin 4) (δ₀ c s : ℚ) :
    TrigBoxQ θ m r δ₀ c s ↔
      |δ₀| ≤ 4 / 5 ∧ |(4 * (m : ℚ) + (r.val : ℚ))| ≤ 1000 ∧
      |θ - (4 * (m : ℚ) + (r.val : ℚ)) *
        (3141592653589793238465 / (2 * 10 ^ 21)) - δ₀| ≤ 5 / 10 ^ 7 ∧
      |reducedCosPolyQ r δ₀ - c| ≤ 1 / 10 ^ 6 ∧
      |reducedSinPolyQ r δ₀ - s| ≤ 1 / 10 ^ 6 ∧ |c| ≤ 1 ∧ |s| ≤ 1 := Iff.rfl

@[simp, grind =] theorem reducedCosPolyQ_apply (r : Fin 4) (δ : ℚ) :
    reducedCosPolyQ r δ =
      let c := 1 - δ ^ 2 / 2 + δ ^ 4 / 24 - δ ^ 6 / 720
      let s := δ - δ ^ 3 / 6 + δ ^ 5 / 120 - δ ^ 7 / 5040
      if r.val = 0 then c else if r.val = 1 then -s else if r.val = 2 then -c else s := rfl

@[simp, grind =] theorem reducedSinPolyQ_apply (r : Fin 4) (δ : ℚ) :
    reducedSinPolyQ r δ =
      let c := 1 - δ ^ 2 / 2 + δ ^ 4 / 24 - δ ^ 6 / 720
      let s := δ - δ ^ 3 / 6 + δ ^ 5 / 120 - δ ^ 7 / 5040
      if r.val = 0 then s else if r.val = 1 then c else if r.val = 2 then -s else -c := rfl

/-- Rigorous real-analytic error bound $|\cos\theta - c| \le 3 \cdot 10^{-5}$ and
$|\sin\theta - s| \le 3 \cdot 10^{-5}$ implied by `TrigBoxQ θ m r δ₀ c s`. -/
theorem trig_approx_of_trigBoxQ {θ δ₀ c s : ℚ} {m : ℤ} {r : Fin 4}
    (htrig : TrigBoxQ θ m r δ₀ c s) :
    |Real.cos (θ : ℝ) - (c : ℝ)| ≤ 3 / 10 ^ 5 ∧
      |Real.sin (θ : ℝ) - (s : ℝ)| ≤ 3 / 10 ^ 5 ∧ |(c : ℝ)| ≤ 1 ∧ |(s : ℝ)| ≤ 1 := by
  rcases htrig with ⟨hδ₀q, hkq, hθq, hcq, hsq, hc1q, hs1q⟩
  have castLe : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ (y : ℝ) := fun h ↦ Rat.cast_le.mpr h
  have hδ₀ : |(δ₀ : ℝ)| ≤ 4 / 5 := by have h := castLe hδ₀q; push_cast at h; exact h
  have hδ₀_le : |(δ₀ : ℝ)| ≤ 1 := hδ₀.trans (by norm_num)
  have hk : |(4 * (m : ℝ) + ((r : ℤ) : ℝ))| ≤ 1000 := by
    have h := castLe hkq; push_cast at h; exact h
  have hθ : |(θ : ℝ) - (4 * (m : ℝ) + ((r : ℤ) : ℝ)) *
      (3141592653589793238465 / (2 * 10 ^ 21)) - (δ₀ : ℝ)| ≤ 5 / 10 ^ 7 := by
    have h := castLe hθq; push_cast at h; exact h
  have hc : |reducedCosPoly r (δ₀ : ℝ) - (c : ℝ)| ≤ 1 / 10 ^ 6 := by
    have h := castLe hcq; push_cast at h; rwa [reducedCosPolyQ_coe] at h
  have hs : |reducedSinPoly r (δ₀ : ℝ) - (s : ℝ)| ≤ 1 / 10 ^ 6 := by
    have h := castLe hsq; push_cast at h; rwa [reducedSinPolyQ_coe] at h
  have hc1 : |(c : ℝ)| ≤ 1 := by have h := castLe hc1q; push_cast at h; exact h
  have hs1 : |(s : ℝ)| ≤ 1 := by have h := castLe hs1q; push_cast at h; exact h
  set k : ℝ := 4 * (m : ℝ) + ((r : ℤ) : ℝ)
  set piMid : ℝ := 3141592653589793238465 / 10 ^ 21
  have hpi : |Real.pi - piMid| ≤ 1 / (2 * 10 ^ 20) := by
    have h1 := Real.pi_gt_d20; have h2 := Real.pi_lt_d20
    exact abs_le.mpr ⟨by norm_num [piMid]; linarith, by norm_num [piMid]; linarith⟩
  set δ : ℝ := (θ : ℝ) - ((4 * m + (r : ℤ) : ℤ) : ℝ) * (Real.pi / 2)
  have hk_eq : ((4 * m + (r : ℤ) : ℤ) : ℝ) = k := by push_cast; rfl
  have hδ_diff : |δ - (δ₀ : ℝ)| ≤ 1 / 10 ^ 6 := by
    have heq : δ - (δ₀ : ℝ) =
        ((θ : ℝ) - k * (piMid / 2) - (δ₀ : ℝ)) - k * ((Real.pi - piMid) / 2) := by
      dsimp [δ, piMid]; rw [hk_eq]; ring
    rw [heq]
    have htri := abs_sub ((θ : ℝ) - k * (piMid / 2) - (δ₀ : ℝ)) (k * ((Real.pi - piMid) / 2))
    have hmul : |k * ((Real.pi - piMid) / 2)| ≤ 5 / 10 ^ 7 := by
      rw [abs_mul, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
      calc |k| * (|Real.pi - piMid| / 2)
          ≤ 1000 * ((1 / (2 * 10 ^ 20)) / 2) := by gcongr
        _ ≤ 5 / 10 ^ 7 := by norm_num
    linarith
  have hδ_le : |δ| ≤ 1 := by
    have htri : |δ| ≤ |δ - (δ₀ : ℝ)| + |(δ₀ : ℝ)| := by
      simpa using abs_add_le (δ - (δ₀ : ℝ)) (δ₀ : ℝ)
    linarith
  obtain ⟨hcos_eq, hsin_eq⟩ := cos_and_sin_eq_reduced (θ : ℝ) m r
  obtain ⟨hred_cos, hred_sin⟩ := reduced_sub_poly_le r hδ_le
  obtain ⟨hpoly_cos, hpoly_sin⟩ := reducedPoly_sub_le r hδ_le hδ₀_le
  refine ⟨?_, ?_, hc1, hs1⟩
  · rw [hcos_eq]
    have t1 := abs_sub_le (reducedCos r δ) (reducedCosPoly r δ) (c : ℝ)
    have t2 := abs_sub_le (reducedCosPoly r δ) (reducedCosPoly r (δ₀ : ℝ)) (c : ℝ)
    linarith
  · rw [hsin_eq]
    have t1 := abs_sub_le (reducedSin r δ) (reducedSinPoly r δ) (s : ℝ)
    have t2 := abs_sub_le (reducedSinPoly r δ) (reducedSinPoly r (δ₀ : ℝ)) (s : ℝ)
    linarith

/-! ### Four-harmonic polynomial evaluation bounds -/

private noncomputable def fourHarmonicPoly (a₀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c s : ℝ) : ℝ :=
  let c₂ := 2 * c ^ 2 - 1; let s₂ := 2 * s * c
  let c₃ := 4 * c ^ 3 - 3 * c; let s₃ := 3 * s - 4 * s ^ 3
  let c₄ := 2 * c₂ ^ 2 - 1; let s₄ := 2 * s₂ * c₂
  a₀ + a₁ * c + a₂ * c₂ + a₃ * c₃ + a₄ * c₄ + b₁ * s + b₂ * s₂ + b₃ * s₃ + b₄ * s₄

/-- Rational Chebyshev/multiple-angle polynomial surrogate for `fourHarmonicH` evaluated at
$(c, s) \approx (\cos\theta, \sin\theta)$. -/
def fourHarmonicPolyQ (a₀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c s : ℚ) : ℚ :=
  let c₂ := 2 * c ^ 2 - 1; let s₂ := 2 * s * c
  let c₃ := 4 * c ^ 3 - 3 * c; let s₃ := 3 * s - 4 * s ^ 3
  let c₄ := 2 * c₂ ^ 2 - 1; let s₄ := 2 * s₂ * c₂
  a₀ + a₁ * c + a₂ * c₂ + a₃ * c₃ + a₄ * c₄ + b₁ * s + b₂ * s₂ + b₃ * s₃ + b₄ * s₄

@[simp, grind =] theorem fourHarmonicPolyQ_apply (a₀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c s : ℚ) :
    fourHarmonicPolyQ a₀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c s =
      let c₂ := 2 * c ^ 2 - 1; let s₂ := 2 * s * c
      let c₃ := 4 * c ^ 3 - 3 * c; let s₃ := 3 * s - 4 * s ^ 3
      let c₄ := 2 * c₂ ^ 2 - 1; let s₄ := 2 * s₂ * c₂
      a₀ + a₁ * c + a₂ * c₂ + a₃ * c₃ + a₄ * c₄ + b₁ * s + b₂ * s₂ + b₃ * s₃ + b₄ * s₄ := rfl

private theorem fourHarmonicPolyQ_coe (a₀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c s : ℚ) :
    (fourHarmonicPolyQ a₀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c s : ℝ) =
      fourHarmonicPoly a₀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c s := by
  simp only [fourHarmonicPolyQ, fourHarmonicPoly]; push_cast; rfl

private noncomputable def fourHarmonicDerivPoly (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c s : ℝ) : ℝ :=
  let c₂ := 2 * c ^ 2 - 1; let s₂ := 2 * s * c
  let c₃ := 4 * c ^ 3 - 3 * c; let s₃ := 3 * s - 4 * s ^ 3
  let c₄ := 2 * c₂ ^ 2 - 1; let s₄ := 2 * s₂ * c₂
  (-a₁) * s - 2 * a₂ * s₂ - 3 * a₃ * s₃ - 4 * a₄ * s₄ +
    b₁ * c + 2 * b₂ * c₂ + 3 * b₃ * c₃ + 4 * b₄ * c₄

/-- Rational Chebyshev/multiple-angle polynomial surrogate for `fourHarmonicHDeriv` evaluated at
$(c, s) \approx (\cos\theta, \sin\theta)$. -/
def fourHarmonicDerivPolyQ (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c s : ℚ) : ℚ :=
  let c₂ := 2 * c ^ 2 - 1; let s₂ := 2 * s * c
  let c₃ := 4 * c ^ 3 - 3 * c; let s₃ := 3 * s - 4 * s ^ 3
  let c₄ := 2 * c₂ ^ 2 - 1; let s₄ := 2 * s₂ * c₂
  (-a₁) * s - 2 * a₂ * s₂ - 3 * a₃ * s₃ - 4 * a₄ * s₄ +
    b₁ * c + 2 * b₂ * c₂ + 3 * b₃ * c₃ + 4 * b₄ * c₄

@[simp, grind =] theorem fourHarmonicDerivPolyQ_apply (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c s : ℚ) :
    fourHarmonicDerivPolyQ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c s =
      let c₂ := 2 * c ^ 2 - 1; let s₂ := 2 * s * c
      let c₃ := 4 * c ^ 3 - 3 * c; let s₃ := 3 * s - 4 * s ^ 3
      let c₄ := 2 * c₂ ^ 2 - 1; let s₄ := 2 * s₂ * c₂
      (-a₁) * s - 2 * a₂ * s₂ - 3 * a₃ * s₃ - 4 * a₄ * s₄ +
        b₁ * c + 2 * b₂ * c₂ + 3 * b₃ * c₃ + 4 * b₄ * c₄ := rfl

private theorem fourHarmonicDerivPolyQ_coe (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c s : ℚ) :
    (fourHarmonicDerivPolyQ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c s : ℝ) =
      fourHarmonicDerivPoly a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c s := by
  simp only [fourHarmonicDerivPolyQ, fourHarmonicDerivPoly]; push_cast; rfl

private theorem abs_sq_add_mul_add_sq_le {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |u ^ 2 + u * v + v ^ 2| ≤ 3 := by
  have t1 := abs_add_le (u ^ 2 + u * v) (v ^ 2); have t2 := abs_add_le (u ^ 2) (u * v)
  rw [abs_of_nonneg (sq_nonneg v)] at t1
  rw [abs_of_nonneg (sq_nonneg u), abs_mul u v] at t2
  have hu2 : u ^ 2 ≤ 1 := by nlinarith [abs_le.mp hu]
  have hv2 : v ^ 2 ≤ 1 := by nlinarith [abs_le.mp hv]
  have huv : |u| * |v| ≤ 1 := by calc |u| * |v| ≤ 1 * 1 := by gcongr
    _ = 1 := one_mul 1
  linarith

private theorem trig_multiples_approx {θ c s : ℝ}
    (hc : |Real.cos θ - c| ≤ 3 / 10 ^ 5) (hs : |Real.sin θ - s| ≤ 3 / 10 ^ 5)
    (hc1 : |c| ≤ 1) (hs1 : |s| ≤ 1) :
    let c₂ := 2 * c ^ 2 - 1; let s₂ := 2 * s * c
    let c₃ := 4 * c ^ 3 - 3 * c; let s₃ := 3 * s - 4 * s ^ 3
    let c₄ := 2 * c₂ ^ 2 - 1; let s₄ := 2 * s₂ * c₂
    |Real.cos (2 * θ) - c₂| ≤ 12 / 10 ^ 5 ∧ |Real.sin (2 * θ) - s₂| ≤ 12 / 10 ^ 5 ∧
    |Real.cos (3 * θ) - c₃| ≤ 45 / 10 ^ 5 ∧ |Real.sin (3 * θ) - s₃| ≤ 45 / 10 ^ 5 ∧
    |Real.cos (4 * θ) - c₄| ≤ 50 / 10 ^ 5 ∧ |Real.sin (4 * θ) - s₄| ≤ 50 / 10 ^ 5 := by
  intro c₂ s₂ c₃ s₃ c₄ s₄
  have hcos1 := Real.abs_cos_le_one θ; have hsin1 := Real.abs_sin_le_one θ
  have hc2 : |Real.cos (2 * θ) - c₂| ≤ 12 / 10 ^ 5 := by
    rw [Real.cos_two_mul, show 2 * Real.cos θ ^ 2 - 1 - c₂ =
      2 * (Real.cos θ - c) * (Real.cos θ + c) by dsimp [c₂]; ring,
      abs_mul, abs_mul, abs_of_pos zero_lt_two]
    calc 2 * |Real.cos θ - c| * |Real.cos θ + c|
        ≤ 2 * (3 / 10 ^ 5) * 2 := by gcongr; exact (abs_add_le _ _).trans (by linarith)
      _ = 12 / 10 ^ 5 := by norm_num
  have hs2 : |Real.sin (2 * θ) - s₂| ≤ 12 / 10 ^ 5 := by
    rw [Real.sin_two_mul, show 2 * Real.sin θ * Real.cos θ - s₂ =
      2 * ((Real.sin θ - s) * Real.cos θ + s * (Real.cos θ - c)) by dsimp [s₂]; ring,
      abs_mul, abs_of_pos zero_lt_two]
    have htri := abs_add_le ((Real.sin θ - s) * Real.cos θ) (s * (Real.cos θ - c))
    rw [abs_mul, abs_mul] at htri
    have h1 : |Real.sin θ - s| * |Real.cos θ| ≤ (3 / 10 ^ 5) * 1 := by gcongr
    have h2 : |s| * |Real.cos θ - c| ≤ 1 * (3 / 10 ^ 5) := by gcongr
    linarith
  have hc3 : |Real.cos (3 * θ) - c₃| ≤ 45 / 10 ^ 5 := by
    set q : ℝ := 4 * (Real.cos θ ^ 2 + Real.cos θ * c + c ^ 2) - 3
    rw [Real.cos_three_mul, show 4 * Real.cos θ ^ 3 - 3 * Real.cos θ - c₃ =
      (Real.cos θ - c) * q by dsimp [c₃, q]; ring, abs_mul]
    have htri := abs_sub (4 * (Real.cos θ ^ 2 + Real.cos θ * c + c ^ 2)) (3 : ℝ)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos (by norm_num : (0 : ℝ) < 3)] at htri
    have hbd : |q| ≤ 15 := by
      have hsq := abs_sq_add_mul_add_sq_le hcos1 hc1; dsimp [q]; linarith
    calc |Real.cos θ - c| * |q| ≤ (3 / 10 ^ 5) * 15 := by gcongr
      _ = 45 / 10 ^ 5 := by norm_num
  have hs3 : |Real.sin (3 * θ) - s₃| ≤ 45 / 10 ^ 5 := by
    set q : ℝ := 3 - 4 * (Real.sin θ ^ 2 + Real.sin θ * s + s ^ 2)
    rw [Real.sin_three_mul, show 3 * Real.sin θ - 4 * Real.sin θ ^ 3 - s₃ =
      (Real.sin θ - s) * q by dsimp [s₃, q]; ring, abs_mul]
    have htri := abs_sub (3 : ℝ) (4 * (Real.sin θ ^ 2 + Real.sin θ * s + s ^ 2))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos (by norm_num : (0 : ℝ) < 3)] at htri
    have hbd : |q| ≤ 15 := by
      have hsq := abs_sq_add_mul_add_sq_le hsin1 hs1; dsimp [q]; linarith
    calc |Real.sin θ - s| * |q| ≤ (3 / 10 ^ 5) * 15 := by gcongr
      _ = 45 / 10 ^ 5 := by norm_num
  have hcos2_1 := Real.abs_cos_le_one (2 * θ); have hsin2_1 := Real.abs_sin_le_one (2 * θ)
  have hc2_1 : |c₂| ≤ 1 + 12 / 10 ^ 5 := by
    have htri := abs_sub (Real.cos (2 * θ)) (Real.cos (2 * θ) - c₂)
    rw [show Real.cos (2 * θ) - (Real.cos (2 * θ) - c₂) = c₂ by ring] at htri; linarith
  have hs2_1 : |s₂| ≤ 1 + 12 / 10 ^ 5 := by
    have htri := abs_sub (Real.sin (2 * θ)) (Real.sin (2 * θ) - s₂)
    rw [show Real.sin (2 * θ) - (Real.sin (2 * θ) - s₂) = s₂ by ring] at htri; linarith
  have hc4 : |Real.cos (4 * θ) - c₄| ≤ 50 / 10 ^ 5 := by
    rw [show (4 : ℝ) * θ = 2 * (2 * θ) by ring, Real.cos_two_mul,
      show 2 * Real.cos (2 * θ) ^ 2 - 1 - c₄ =
        2 * (Real.cos (2 * θ) - c₂) * (Real.cos (2 * θ) + c₂) by dsimp [c₄]; ring,
      abs_mul, abs_mul, abs_of_pos zero_lt_two]
    calc 2 * |Real.cos (2 * θ) - c₂| * |Real.cos (2 * θ) + c₂|
        ≤ 2 * (12 / 10 ^ 5) * (2 + 12 / 10 ^ 5) := by
          gcongr; exact (abs_add_le _ _).trans (by linarith)
      _ ≤ 50 / 10 ^ 5 := by norm_num
  have hs4 : |Real.sin (4 * θ) - s₄| ≤ 50 / 10 ^ 5 := by
    rw [show (4 : ℝ) * θ = 2 * (2 * θ) by ring, Real.sin_two_mul,
      show 2 * Real.sin (2 * θ) * Real.cos (2 * θ) - s₄ =
        2 * ((Real.sin (2 * θ) - s₂) * Real.cos (2 * θ) + s₂ * (Real.cos (2 * θ) - c₂)) by
      dsimp [s₄]; ring, abs_mul, abs_of_pos zero_lt_two]
    have htri := abs_add_le ((Real.sin (2 * θ) - s₂) * Real.cos (2 * θ))
      (s₂ * (Real.cos (2 * θ) - c₂))
    rw [abs_mul, abs_mul] at htri
    have h1 : |Real.sin (2 * θ) - s₂| * |Real.cos (2 * θ)| ≤ (12 / 10 ^ 5) * 1 := by gcongr
    have h2 : |s₂| * |Real.cos (2 * θ) - c₂| ≤ (1 + 12 / 10 ^ 5) * (12 / 10 ^ 5) := by gcongr
    linarith
  exact ⟨hc2, hs2, hc3, hs3, hc4, hs4⟩

/-- Certified evaluation bound for `fourHarmonicH` from `TrigBoxQ θ m r δ₀ c s`. -/
theorem fourHarmonicH_eval_bound_of_trigBoxQ
    (a₀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ err : ℚ) {θ δ₀ c s : ℚ} {m : ℤ} {r : Fin 4}
    (htrig : TrigBoxQ θ m r δ₀ c s)
    (herr : (|a₁| * 3 + |a₂| * 12 + |a₃| * 45 + |a₄| * 50 +
      |b₁| * 3 + |b₂| * 12 + |b₃| * 45 + |b₄| * 50) / 10 ^ 5 ≤ err) :
    |fourHarmonicH a₀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ (θ : ℝ) -
        (fourHarmonicPolyQ a₀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c s : ℝ)| ≤ (err : ℝ) := by
  obtain ⟨hc, hs, hc1, hs1⟩ := trig_approx_of_trigBoxQ htrig
  obtain ⟨hc2, hs2, hc3, hs3, hc4, hs4⟩ := trig_multiples_approx hc hs hc1 hs1
  rw [fourHarmonicPolyQ_coe, fourHarmonicH_apply, fourHarmonicPoly]
  set c₂ : ℝ := 2 * (c : ℝ) ^ 2 - 1; set s₂ : ℝ := 2 * (s : ℝ) * (c : ℝ)
  set c₃ : ℝ := 4 * (c : ℝ) ^ 3 - 3 * (c : ℝ); set s₃ : ℝ := 3 * (s : ℝ) - 4 * (s : ℝ) ^ 3
  set c₄ : ℝ := 2 * c₂ ^ 2 - 1; set s₄ : ℝ := 2 * s₂ * c₂
  rw [show ((a₀ : ℝ) + a₁ * Real.cos θ + a₂ * Real.cos (2 * θ) + a₃ * Real.cos (3 * θ) +
      a₄ * Real.cos (4 * θ) + b₁ * Real.sin θ + b₂ * Real.sin (2 * θ) +
      b₃ * Real.sin (3 * θ) + b₄ * Real.sin (4 * θ)) -
      ((a₀ : ℝ) + a₁ * c + a₂ * c₂ + a₃ * c₃ + a₄ * c₄ +
        b₁ * s + b₂ * s₂ + b₃ * s₃ + b₄ * s₄) =
      a₁ * (Real.cos θ - c) + a₂ * (Real.cos (2 * θ) - c₂) + a₃ * (Real.cos (3 * θ) - c₃) +
      a₄ * (Real.cos (4 * θ) - c₄) + b₁ * (Real.sin θ - s) + b₂ * (Real.sin (2 * θ) - s₂) +
      b₃ * (Real.sin (3 * θ) - s₃) + b₄ * (Real.sin (4 * θ) - s₄) by ring]
  have htri := abs_add8_le ((a₁ : ℝ) * (Real.cos θ - c)) ((a₂ : ℝ) * (Real.cos (2 * θ) - c₂))
    ((a₃ : ℝ) * (Real.cos (3 * θ) - c₃)) ((a₄ : ℝ) * (Real.cos (4 * θ) - c₄))
    ((b₁ : ℝ) * (Real.sin θ - s)) ((b₂ : ℝ) * (Real.sin (2 * θ) - s₂))
    ((b₃ : ℝ) * (Real.sin (3 * θ) - s₃)) ((b₄ : ℝ) * (Real.sin (4 * θ) - s₄))
  simp only [abs_mul] at htri
  have herrR : (|(a₁ : ℝ)| * 3 + |(a₂ : ℝ)| * 12 + |(a₃ : ℝ)| * 45 + |(a₄ : ℝ)| * 50 +
      |(b₁ : ℝ)| * 3 + |(b₂ : ℝ)| * 12 + |(b₃ : ℝ)| * 45 + |(b₄ : ℝ)| * 50) / 10 ^ 5 ≤
      (err : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr herr; push_cast at h; exact h
  have hring : |(a₁ : ℝ)| * (3 / 10 ^ 5) + |(a₂ : ℝ)| * (12 / 10 ^ 5) +
      |(a₃ : ℝ)| * (45 / 10 ^ 5) + |(a₄ : ℝ)| * (50 / 10 ^ 5) + |(b₁ : ℝ)| * (3 / 10 ^ 5) +
      |(b₂ : ℝ)| * (12 / 10 ^ 5) + |(b₃ : ℝ)| * (45 / 10 ^ 5) + |(b₄ : ℝ)| * (50 / 10 ^ 5) =
      (|(a₁ : ℝ)| * 3 + |(a₂ : ℝ)| * 12 + |(a₃ : ℝ)| * 45 + |(a₄ : ℝ)| * 50 +
        |(b₁ : ℝ)| * 3 + |(b₂ : ℝ)| * 12 + |(b₃ : ℝ)| * 45 + |(b₄ : ℝ)| * 50) / 10 ^ 5 := by ring
  linarith [mul_le_mul_of_nonneg_left hc (abs_nonneg (a₁ : ℝ)),
    mul_le_mul_of_nonneg_left hc2 (abs_nonneg (a₂ : ℝ)),
    mul_le_mul_of_nonneg_left hc3 (abs_nonneg (a₃ : ℝ)),
    mul_le_mul_of_nonneg_left hc4 (abs_nonneg (a₄ : ℝ)),
    mul_le_mul_of_nonneg_left hs (abs_nonneg (b₁ : ℝ)),
    mul_le_mul_of_nonneg_left hs2 (abs_nonneg (b₂ : ℝ)),
    mul_le_mul_of_nonneg_left hs3 (abs_nonneg (b₃ : ℝ)),
    mul_le_mul_of_nonneg_left hs4 (abs_nonneg (b₄ : ℝ))]

/-- Certified evaluation bound for `fourHarmonicHDeriv` from `TrigBoxQ θ m r δ₀ c s`. -/
theorem fourHarmonicHDeriv_eval_bound_of_trigBoxQ
    (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ err : ℚ) {θ δ₀ c s : ℚ} {m : ℤ} {r : Fin 4}
    (htrig : TrigBoxQ θ m r δ₀ c s)
    (herr : (|a₁| * 3 + 2 * |a₂| * 12 + 3 * |a₃| * 45 + 4 * |a₄| * 50 +
      |b₁| * 3 + 2 * |b₂| * 12 + 3 * |b₃| * 45 + 4 * |b₄| * 50) / 10 ^ 5 ≤ err) :
    |fourHarmonicHDeriv a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ (θ : ℝ) -
        (fourHarmonicDerivPolyQ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c s : ℝ)| ≤ (err : ℝ) := by
  obtain ⟨hc, hs, hc1, hs1⟩ := trig_approx_of_trigBoxQ htrig
  obtain ⟨hc2, hs2, hc3, hs3, hc4, hs4⟩ := trig_multiples_approx hc hs hc1 hs1
  rw [fourHarmonicDerivPolyQ_coe, fourHarmonicHDeriv_apply, fourHarmonicDerivPoly]
  set c₂ : ℝ := 2 * (c : ℝ) ^ 2 - 1; set s₂ : ℝ := 2 * (s : ℝ) * (c : ℝ)
  set c₃ : ℝ := 4 * (c : ℝ) ^ 3 - 3 * (c : ℝ); set s₃ : ℝ := 3 * (s : ℝ) - 4 * (s : ℝ) ^ 3
  set c₄ : ℝ := 2 * c₂ ^ 2 - 1; set s₄ : ℝ := 2 * s₂ * c₂
  rw [show (-(a₁ : ℝ) * Real.sin θ - 2 * a₂ * Real.sin (2 * θ) - 3 * a₃ * Real.sin (3 * θ) -
      4 * a₄ * Real.sin (4 * θ) + b₁ * Real.cos θ + 2 * b₂ * Real.cos (2 * θ) +
      3 * b₃ * Real.cos (3 * θ) + 4 * b₄ * Real.cos (4 * θ)) -
      ((-a₁ : ℝ) * s - 2 * a₂ * s₂ - 3 * a₃ * s₃ - 4 * a₄ * s₄ +
        b₁ * c + 2 * b₂ * c₂ + 3 * b₃ * c₃ + 4 * b₄ * c₄) =
      (-(a₁ : ℝ)) * (Real.sin θ - s) + (-2 * a₂) * (Real.sin (2 * θ) - s₂) +
      (-3 * a₃) * (Real.sin (3 * θ) - s₃) + (-4 * a₄) * (Real.sin (4 * θ) - s₄) +
      b₁ * (Real.cos θ - c) + (2 * b₂) * (Real.cos (2 * θ) - c₂) +
      (3 * b₃) * (Real.cos (3 * θ) - c₃) + (4 * b₄) * (Real.cos (4 * θ) - c₄) by ring]
  have htri := abs_add8_le ((-(a₁ : ℝ)) * (Real.sin θ - s))
    ((-2 * (a₂ : ℝ)) * (Real.sin (2 * θ) - s₂)) ((-3 * (a₃ : ℝ)) * (Real.sin (3 * θ) - s₃))
    ((-4 * (a₄ : ℝ)) * (Real.sin (4 * θ) - s₄)) ((b₁ : ℝ) * (Real.cos θ - c))
    ((2 * (b₂ : ℝ)) * (Real.cos (2 * θ) - c₂)) ((3 * (b₃ : ℝ)) * (Real.cos (3 * θ) - c₃))
    ((4 * (b₄ : ℝ)) * (Real.cos (4 * θ) - c₄))
  simp only [abs_mul, abs_neg] at htri
  have h2 : |(2 : ℝ)| = 2 := abs_of_pos zero_lt_two
  have h3 : |(3 : ℝ)| = 3 := abs_of_pos (by norm_num)
  have h4 : |(4 : ℝ)| = 4 := abs_of_pos (by norm_num)
  rw [h2, h3, h4] at htri
  have herrR : (|(a₁ : ℝ)| * 3 + 2 * |(a₂ : ℝ)| * 12 + 3 * |(a₃ : ℝ)| * 45 +
      4 * |(a₄ : ℝ)| * 50 + |(b₁ : ℝ)| * 3 + 2 * |(b₂ : ℝ)| * 12 +
      3 * |(b₃ : ℝ)| * 45 + 4 * |(b₄ : ℝ)| * 50) / 10 ^ 5 ≤ (err : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr herr; push_cast at h; exact h
  have hring : |(a₁ : ℝ)| * (3 / 10 ^ 5) + 2 * |(a₂ : ℝ)| * (12 / 10 ^ 5) +
      3 * |(a₃ : ℝ)| * (45 / 10 ^ 5) + 4 * |(a₄ : ℝ)| * (50 / 10 ^ 5) +
      |(b₁ : ℝ)| * (3 / 10 ^ 5) + 2 * |(b₂ : ℝ)| * (12 / 10 ^ 5) +
      3 * |(b₃ : ℝ)| * (45 / 10 ^ 5) + 4 * |(b₄ : ℝ)| * (50 / 10 ^ 5) =
      (|(a₁ : ℝ)| * 3 + 2 * |(a₂ : ℝ)| * 12 + 3 * |(a₃ : ℝ)| * 45 + 4 * |(a₄ : ℝ)| * 50 +
        |(b₁ : ℝ)| * 3 + 2 * |(b₂ : ℝ)| * 12 + 3 * |(b₃ : ℝ)| * 45 +
        4 * |(b₄ : ℝ)| * 50) / 10 ^ 5 := by ring
  linarith [mul_le_mul_of_nonneg_left hs (abs_nonneg (a₁ : ℝ)),
    mul_le_mul_of_nonneg_left hs2 (by positivity : 0 ≤ 2 * |(a₂ : ℝ)|),
    mul_le_mul_of_nonneg_left hs3 (by positivity : 0 ≤ 3 * |(a₃ : ℝ)|),
    mul_le_mul_of_nonneg_left hs4 (by positivity : 0 ≤ 4 * |(a₄ : ℝ)|),
    mul_le_mul_of_nonneg_left hc (abs_nonneg (b₁ : ℝ)),
    mul_le_mul_of_nonneg_left hc2 (by positivity : 0 ≤ 2 * |(b₂ : ℝ)|),
    mul_le_mul_of_nonneg_left hc3 (by positivity : 0 ≤ 3 * |(b₃ : ℝ)|),
    mul_le_mul_of_nonneg_left hc4 (by positivity : 0 ≤ 4 * |(b₄ : ℝ)|)]

/-- Uniform second-derivative bound $|H''(\phi)| \le B$ for a four-harmonic interaction function
from its weighted coefficient $\ell^1$ sum. -/
theorem abs_fourHarmonicHSecondDeriv_le (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ B ϕ : ℝ)
    (hB : |a₁| + 4 * |a₂| + 9 * |a₃| + 16 * |a₄| +
      |b₁| + 4 * |b₂| + 9 * |b₃| + 16 * |b₄| ≤ B) :
    |fourHarmonicHSecondDeriv a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ ϕ| ≤ B := by
  rw [fourHarmonicHSecondDeriv_apply, show -a₁ * Real.cos ϕ - 4 * a₂ * Real.cos (2 * ϕ) -
      9 * a₃ * Real.cos (3 * ϕ) - 16 * a₄ * Real.cos (4 * ϕ) - b₁ * Real.sin ϕ -
      4 * b₂ * Real.sin (2 * ϕ) - 9 * b₃ * Real.sin (3 * ϕ) - 16 * b₄ * Real.sin (4 * ϕ) =
      (-a₁) * Real.cos ϕ + (-4 * a₂) * Real.cos (2 * ϕ) +
      (-9 * a₃) * Real.cos (3 * ϕ) + (-16 * a₄) * Real.cos (4 * ϕ) +
      (-b₁) * Real.sin ϕ + (-4 * b₂) * Real.sin (2 * ϕ) +
      (-9 * b₃) * Real.sin (3 * ϕ) + (-16 * b₄) * Real.sin (4 * ϕ) by ring]
  have htri := abs_add8_le ((-a₁) * Real.cos ϕ) ((-4 * a₂) * Real.cos (2 * ϕ))
    ((-9 * a₃) * Real.cos (3 * ϕ)) ((-16 * a₄) * Real.cos (4 * ϕ))
    ((-b₁) * Real.sin ϕ) ((-4 * b₂) * Real.sin (2 * ϕ))
    ((-9 * b₃) * Real.sin (3 * ϕ)) ((-16 * b₄) * Real.sin (4 * ϕ))
  simp only [abs_mul, abs_neg] at htri
  have h4 : |(4 : ℝ)| = 4 := abs_of_pos (by norm_num)
  have h9 : |(9 : ℝ)| = 9 := abs_of_pos (by norm_num)
  have h16 : |(16 : ℝ)| = 16 := abs_of_pos (by norm_num)
  rw [h4, h9, h16] at htri
  linarith [mul_le_mul_of_nonneg_left (Real.abs_cos_le_one ϕ) (abs_nonneg a₁),
    mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (2 * ϕ)) (by positivity : 0 ≤ 4 * |a₂|),
    mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (3 * ϕ)) (by positivity : 0 ≤ 9 * |a₃|),
    mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (4 * ϕ)) (by positivity : 0 ≤ 16 * |a₄|),
    mul_le_mul_of_nonneg_left (Real.abs_sin_le_one ϕ) (abs_nonneg b₁),
    mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (2 * ϕ)) (by positivity : 0 ≤ 4 * |b₂|),
    mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (3 * ϕ)) (by positivity : 0 ≤ 9 * |b₃|),
    mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (4 * ϕ)) (by positivity : 0 ≤ 16 * |b₄|)]


end Papers.arxiv_1910_03435
