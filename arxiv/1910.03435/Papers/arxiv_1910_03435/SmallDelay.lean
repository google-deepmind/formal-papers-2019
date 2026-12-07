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
public import PaperLib.Dynamics.PhaseReduction.DelayedSmallDelay
public import PaperLib.Dynamics.PhaseReduction.DelayedSpectrum
public import Papers.arxiv_1910_03435.Bifurcation
public import Papers.arxiv_1910_03435.Stability
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Compactness.Compact

/-!
# Small-Delay Model Comparison and Stability Reduction

This module formalizes Section 3.2 (Eqs. (43)--(46) and Remark 3.3) of Isam Al-Darabsah and Sue
Ann Campbell, *"A Phase Model with Large Time Delayed Coupling"* (`arXiv:1910.03435v4`), in Lean
with standard Lean axioms.

## Main declarations

- `Papers.arxiv_1910_03435.IsSmallDelayPhasePairSol`,
  `Papers.arxiv_1910_03435.smallDelayPhaseDiff_hasDerivAt`,
  `Papers.arxiv_1910_03435.smallDelayPhaseDiff_printed_prefactor_counterexample`,
  `Papers.arxiv_1910_03435.smallDelaySlopeSum`,
  `Papers.arxiv_1910_03435.smallDelayReducedCharPoly`,
  `Papers.arxiv_1910_03435.smallDelayFullCharPoly`,
  `Papers.arxiv_1910_03435.remark_3_3_zero_eigenvalue`,
  `Papers.arxiv_1910_03435.smallDelay_existsUnique_inPhase_freq`,
  `Papers.arxiv_1910_03435.smallDelay_existsUnique_antiPhase_freq`,
  `Papers.arxiv_1910_03435.smallDelay_stability_reduces_to_slopeSum`,
  `Papers.arxiv_1910_03435.smallDelay_slopes_tendsto`,
  `Papers.arxiv_1910_03435.smallDelay_phaseModel_stability_reduces_to_slopeSum`: small-delay
  phase-difference ODE, prefactor counterexample, zero-eigenvalue comparison, frequency uniqueness,
  and stability.

## Source correspondence

Corresponds to Section 3.2 of `AC_I_arxiv_Final.tex` (`arXiv:1910.03435v4`):
- Eqs. (43)--(46) and Remark 3.3: `IsSmallDelayPhasePairSol`, `smallDelayPhaseDiff_hasDerivAt`,
  `smallDelayPhaseDiff_printed_prefactor_counterexample`, `smallDelaySlopeSum`,
  `smallDelayReducedCharPoly`, `smallDelayFullCharPoly`, `remark_3_3_zero_eigenvalue`,
  `smallDelay_existsUnique_inPhase_freq`, `smallDelay_existsUnique_antiPhase_freq`,
  `smallDelay_stability_reduces_to_slopeSum`, `smallDelay_slopes_tendsto`,
  `smallDelay_phaseModel_stability_reduces_to_slopeSum`.

## Formalization notes

- In Section 3.2, Eq. (44) (line 899 of `AC_I_arxiv_Final.tex`), subtracting the two equations of
  Eq. (43) yields $\frac{d\phi}{dt} = -\frac{1}{\Omega}[H(\phi - \Omega\tau) -
  H(-\phi - \Omega\tau)]$ rather than $-2\varepsilon[H(\phi - \Omega\tau) -
  H(-\phi - \Omega\tau)]$, and Eq. (45) (line 905) omits the $1/\Omega$ factor in
  $\overline{a}, \overline{b}$ relative to $a, b$ in Eq. (30); the exact identities are formalized
  in `smallDelayPhaseDiff_hasDerivAt` and `smallDelaySlopeSum`, and
  `smallDelayPhaseDiff_printed_prefactor_counterexample` exhibits a smooth global solution of
  `IsSmallDelayPhasePairSol` refuting the $-2\varepsilon$ prefactor.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_1910_03435

/-! ### Section 3.2: Small-delay model comparison and Remark 3.3 -/

/-- Solution predicate for the small-delay coupled phase-oscillator system on the slow timescale:
$\dot{\varphi}_1(t) = \frac{1}{\Omega} H(\varphi_2(t) - \varphi_1(t) - \Omega\tau)$ and
$\dot{\varphi}_2(t) = \frac{1}{\Omega} H(\varphi_1(t) - \varphi_2(t) - \Omega\tau)$. -/
def IsSmallDelayPhasePairSol (Ω τ : ℝ) (H : ℝ → ℝ) (φ₁ φ₂ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt φ₁ ((1 / Ω) * H (φ₂ t - φ₁ t - Ω * τ)) t ∧
    HasDerivAt φ₂ ((1 / Ω) * H (φ₁ t - φ₂ t - Ω * τ)) t

theorem isSmallDelayPhasePairSol_def (Ω τ : ℝ) (H : ℝ → ℝ) (φ₁ φ₂ : ℝ → ℝ) :
    IsSmallDelayPhasePairSol Ω τ H φ₁ φ₂ = (∀ t : ℝ,
      HasDerivAt φ₁ ((1 / Ω) * H (φ₂ t - φ₁ t - Ω * τ)) t ∧
      HasDerivAt φ₂ ((1 / Ω) * H (φ₁ t - φ₂ t - Ω * τ)) t) := rfl

@[simp, grind =]
theorem isSmallDelayPhasePairSol_iff (Ω τ : ℝ) (H : ℝ → ℝ) (φ₁ φ₂ : ℝ → ℝ) :
    IsSmallDelayPhasePairSol Ω τ H φ₁ φ₂ ↔ ∀ t : ℝ,
      HasDerivAt φ₁ ((1 / Ω) * H (φ₂ t - φ₁ t - Ω * τ)) t ∧
      HasDerivAt φ₂ ((1 / Ω) * H (φ₁ t - φ₂ t - Ω * τ)) t := Iff.rfl

/-- Phase-difference ODE for the small-delay coupled pair:
$\frac{d}{dt}(\varphi_2(t) - \varphi_1(t)) =
  -\frac{1}{\Omega}\bigl(H(\phi(t) - \Omega\tau) - H(-\phi(t) - \Omega\tau)\bigr)$. -/
theorem smallDelayPhaseDiff_hasDerivAt {Ω τ : ℝ} {H φ₁ φ₂ : ℝ → ℝ}
    (hsol : IsSmallDelayPhasePairSol Ω τ H φ₁ φ₂) (t : ℝ) :
    HasDerivAt (fun s ↦ φ₂ s - φ₁ s)
      (-(1 / Ω) * (H ((φ₂ t - φ₁ t) - Ω * τ) - H (-(φ₂ t - φ₁ t) - Ω * τ))) t := by
  have hsub := (hsol t).2.sub (hsol t).1
  rw [show φ₁ t - φ₂ t - Ω * τ = -(φ₂ t - φ₁ t) - Ω * τ by ring] at hsub
  exact hsub.congr_deriv (by ring)

/-- Counterexample refuting the $-2\varepsilon$ prefactor for the slow-time small-delay
phase-difference equation: with $\Omega = 1$, $\varepsilon = 1 / 10$, $\tau = 0$, smooth
$2\pi$-periodic coupling $H = \sin$, and global $C^\infty$ trajectories
$\varphi_1(t) = \arctan(\mathrm{e}^{-2t})$ and $\varphi_2(t) = -\arctan(\mathrm{e}^{-2t})$,
$(\varphi_1, \varphi_2)$ solves `IsSmallDelayPhasePairSol Ω τ H φ₁ φ₂` for all $t \in \mathbb{R}$,
yet at $t = 0$ the phase difference $\phi(t) = \varphi_2(t) - \varphi_1(t)$ satisfies
$\phi'(0) = 2 \neq \frac{2}{5} = -2\varepsilon\bigl(H(\phi(0) - \Omega\tau) -
H(-\phi(0) - \Omega\tau)\bigr)$. -/
theorem smallDelayPhaseDiff_printed_prefactor_counterexample :
    ∃ (Ω ε τ : ℝ) (H φ₁ φ₂ : ℝ → ℝ),
      0 < Ω ∧ 0 < ε ∧ 0 ≤ τ ∧
      ContDiff ℝ ⊤ H ∧
      Function.Periodic H (2 * Real.pi) ∧
      ContDiff ℝ ⊤ φ₁ ∧
      ContDiff ℝ ⊤ φ₂ ∧
      IsSmallDelayPhasePairSol Ω τ H φ₁ φ₂ ∧
      deriv (fun s ↦ φ₂ s - φ₁ s) 0 ≠
        -2 * ε * (H ((φ₂ 0 - φ₁ 0) - Ω * τ) - H (-(φ₂ 0 - φ₁ 0) - Ω * τ)) := by
  let φ₁ : ℝ → ℝ := fun t ↦ Real.arctan (Real.exp (-2 * t))
  let φ₂ : ℝ → ℝ := fun t ↦ -Real.arctan (Real.exp (-2 * t))
  have hsin_two_arctan : ∀ u : ℝ, Real.sin (2 * Real.arctan u) = 2 * u / (1 + u ^ 2) := fun u ↦ by
    rw [two_mul, Real.sin_add, Real.sin_arctan, Real.cos_arctan]
    have hsq : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
    field_simp [Real.sqrt_ne_zero'.mpr (by positivity : 0 < 1 + u ^ 2)]
    rw [hsq]
    ring
  have hderiv_φ₁ : ∀ t : ℝ,
      HasDerivAt φ₁ (-(2 * Real.exp (-2 * t) / (1 + Real.exp (-2 * t) ^ 2))) t :=
    fun t ↦ by
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
      exact (hexp.arctan).congr_deriv (by ring)
  have hsol : IsSmallDelayPhasePairSol 1 0 Real.sin φ₁ φ₂ := by
    intro t
    have hd1 := hderiv_φ₁ t
    have hd2 := (hderiv_φ₁ t).neg
    have hdiff1 : φ₂ t - φ₁ t - 1 * 0 = -(2 * Real.arctan (Real.exp (-2 * t))) := by
      dsimp [φ₁, φ₂]; ring
    have hdiff2 : φ₁ t - φ₂ t - 1 * 0 = 2 * Real.arctan (Real.exp (-2 * t)) := by
      dsimp [φ₁, φ₂]; ring
    refine ⟨hd1.congr_deriv ?_, hd2.congr_deriv ?_⟩
    · rw [hdiff1, Real.sin_neg, hsin_two_arctan]; ring
    · rw [hdiff2, hsin_two_arctan]; ring
  have hφ₁_smooth : ContDiff ℝ ⊤ φ₁ :=
    Real.contDiff_arctan.comp (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  refine ⟨1, 1 / 10, 0, Real.sin, φ₁, φ₂, zero_lt_one, by norm_num, le_rfl, Real.contDiff_sin,
    Real.sin_periodic, hφ₁_smooth, hφ₁_smooth.neg, hsol, ?_⟩
  have hderiv0 := (smallDelayPhaseDiff_hasDerivAt hsol 0).deriv
  rw [hderiv0]
  have hφ0 : φ₂ 0 - φ₁ 0 = -(Real.pi / 2) := by
    simp [φ₁, φ₂, Real.arctan_one]; ring
  rw [hφ0]
  simp only [mul_zero, sub_zero, neg_neg, Real.sin_neg, Real.sin_pi_div_two]
  norm_num

/-- Small-delay stability slope sum $\widehat{H}'(\phi^*) =
$\frac{1}{\Omega}\bigl(H'(\phi^* - \Omega\tau) + H'(-\phi^* - \Omega\tau)\bigr)$. -/
noncomputable def smallDelaySlopeSum (Ω τ φStar : ℝ) (H : ℝ → ℝ) : ℝ :=
  (1 / Ω) * (deriv H (φStar - Ω * τ) + deriv H (-φStar - Ω * τ))

theorem smallDelaySlopeSum_def (Ω τ φStar : ℝ) (H : ℝ → ℝ) : smallDelaySlopeSum Ω τ φStar H =
    (1 / Ω) * (deriv H (φStar - Ω * τ) + deriv H (-φStar - Ω * τ)) := rfl

@[simp, grind =]
theorem smallDelaySlopeSum_apply (Ω τ φStar : ℝ) (H : ℝ → ℝ) : smallDelaySlopeSum Ω τ φStar H =
    (1 / Ω) * (deriv H (φStar - Ω * τ) + deriv H (-φStar - Ω * τ)) := rfl

/-- Reduced 1D small-delay characteristic polynomial $\lambda + \widehat{H}'(\phi^*)$. -/
noncomputable def smallDelayReducedCharPoly (Ω τ φStar : ℝ) (H : ℝ → ℝ) (z : ℂ) : ℂ :=
  z + (smallDelaySlopeSum Ω τ φStar H : ℂ)

theorem smallDelayReducedCharPoly_def (Ω τ φStar : ℝ) (H : ℝ → ℝ) (z : ℂ) :
    smallDelayReducedCharPoly Ω τ φStar H z = z + (smallDelaySlopeSum Ω τ φStar H : ℂ) := rfl

@[simp, grind =]
theorem smallDelayReducedCharPoly_apply (Ω τ φStar : ℝ) (H : ℝ → ℝ) (z : ℂ) :
    smallDelayReducedCharPoly Ω τ φStar H z = z + (smallDelaySlopeSum Ω τ φStar H : ℂ) := rfl

/-- Full 2D small-delay characteristic polynomial $\lambda(\lambda + \widehat{H}'(\phi^*))$. -/
noncomputable def smallDelayFullCharPoly (Ω τ φStar : ℝ) (H : ℝ → ℝ) (z : ℂ) : ℂ :=
  z * (z + (smallDelaySlopeSum Ω τ φStar H : ℂ))

theorem smallDelayFullCharPoly_def (Ω τ φStar : ℝ) (H : ℝ → ℝ) (z : ℂ) :
    smallDelayFullCharPoly Ω τ φStar H z = z * (z + (smallDelaySlopeSum Ω τ φStar H : ℂ)) := rfl

@[simp, grind =]
theorem smallDelayFullCharPoly_apply (Ω τ φStar : ℝ) (H : ℝ → ℝ) (z : ℂ) :
    smallDelayFullCharPoly Ω τ φStar H z = z * (z + (smallDelaySlopeSum Ω τ φStar H : ℂ)) := rfl

/-- Eigenvalue comparison between the 2D small-delay phase system and the 1D phase-difference
equation: $\lambda = 0$ is always a root of $\lambda(\lambda + \widehat{H}'(\phi^*))$
with second root $-\widehat{H}'(\phi^*)$, whereas $\lambda + \widehat{H}'(\phi^*)$ has unique
root $-\widehat{H}'(\phi^*)$ and omits $\lambda = 0$ whenever $\widehat{H}'(\phi^*) \neq 0$. -/
theorem remark_3_3_zero_eigenvalue (Ω τ φStar : ℝ) (H : ℝ → ℝ) :
    smallDelayFullCharPoly Ω τ φStar H 0 = 0 ∧
    (∀ z : ℂ, smallDelayFullCharPoly Ω τ φStar H z =
      z * smallDelayReducedCharPoly Ω τ φStar H z) ∧
    (∀ z : ℂ, smallDelayFullCharPoly Ω τ φStar H z = 0 ↔
      z = 0 ∨ z = (-(smallDelaySlopeSum Ω τ φStar H) : ℂ)) ∧
    (∀ z : ℂ, smallDelayReducedCharPoly Ω τ φStar H z = 0 ↔
      z = (-(smallDelaySlopeSum Ω τ φStar H) : ℂ)) ∧
    (smallDelaySlopeSum Ω τ φStar H ≠ 0 →
      smallDelayReducedCharPoly Ω τ φStar H 0 ≠ 0) :=
  ⟨by simp, fun _ ↦ by simp, fun _ ↦ by
      simp [smallDelayFullCharPoly_apply, mul_eq_zero, add_eq_zero_iff_eq_neg],
    fun _ ↦ by simp [smallDelayReducedCharPoly_apply, add_eq_zero_iff_eq_neg],
    fun hne ↦ by simpa [smallDelayReducedCharPoly_apply] using Complex.ofReal_eq_zero.not.mpr hne⟩

private theorem bifContourF_iff_delayedPhaseLockResidual_smallDelay
    {Ω ε τ ψ ω : ℝ} {H : ℝ → ℝ} (hε : ε ≠ 0)
    (hH_per : Function.Periodic H (2 * Real.pi)) (hψ : ψ = 0 ∨ ψ = Real.pi) :
    bifContourF Ω ε ψ H τ ω = 0 ↔
      Dynamics.delayedPhaseLockResidual 1 1 (ε / Ω) (Ω * τ) H H (1 + ε * ω) ψ := by
  rw [bifContourF_apply, Dynamics.delayedPhaseLockResidual_iff]
  have hH_sym : H (-ψ - ω * (ε * Ω * τ) - Ω * τ) = H (ψ - ω * (ε * Ω * τ) - Ω * τ) := by
    rcases hψ with rfl | rfl
    · simp
    · rw [show -Real.pi - ω * (ε * Ω * τ) - Ω * τ =
        (Real.pi - ω * (ε * Ω * τ) - Ω * τ) - 2 * Real.pi by ring, hH_per.sub_eq]
  rw [show ψ - (1 + ε * ω) * (Ω * τ) = ψ - ω * (ε * Ω * τ) - Ω * τ by ring,
    show -ψ - (1 + ε * ω) * (Ω * τ) = -ψ - ω * (ε * Ω * τ) - Ω * τ by ring, hH_sym, and_self]
  constructor
  · intro h
    have hω : 1 + ε * ω = 1 + ε * ((1 / Ω) * H (ψ - ω * (ε * Ω * τ) - Ω * τ)) := by
      linear_combination ε * h
    rw [hω]; ring
  · intro h
    exact sub_eq_zero.mpr (mul_left_cancel₀ hε (by linear_combination h :
      ε * ω = ε * ((1 / Ω) * H (ψ - ω * (ε * Ω * τ) - Ω * τ))))

private theorem existsUnique_comp_affine {ε : ℝ} (hε : ε ≠ 0) (P : ℝ → Prop) :
    (∃! Ω' : ℝ, P Ω') ↔ (∃! ω : ℝ, P (1 + ε * ω)) := by
  have hid : ∀ Ω' : ℝ, 1 + ε * ((Ω' - 1) / ε) = Ω' := fun Ω' ↦ by field_simp; ring
  refine ⟨fun ⟨Ω', hP, huniq⟩ ↦ ⟨(Ω' - 1) / ε, by dsimp only; rwa [hid Ω'], fun ω hω ↦ ?_⟩,
    fun ⟨ω, hP, huniq⟩ ↦ ⟨1 + ε * ω, hP, fun Ω' hΩ' ↦ ?_⟩⟩
  · have h1 : 1 + ε * ω = Ω' := huniq (1 + ε * ω) hω; field_simp; linarith
  · have hω_eq : (Ω' - 1) / ε = ω := huniq ((Ω' - 1) / ε) (by dsimp only; rwa [hid Ω'])
    calc Ω' = 1 + ε * ((Ω' - 1) / ε) := (hid Ω').symm
      _ = 1 + ε * ω := by rw [hω_eq]

private theorem exists_smallDelay_bound_of_contDiff_periodic {ε : ℝ} (hε : ε ≠ 0) {H : ℝ → ℝ}
    (hH_c1 : ContDiff ℝ 1 H) (hH_per : Function.Periodic H (2 * Real.pi)) :
    ∃ M ≥ (0 : ℝ), ∃ τ₀ > (0 : ℝ),
      (∀ x : ℝ, |deriv H x| ≤ M) ∧ (∀ τ ∈ Set.Ioo 0 τ₀, |ε * τ| * M < 1) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc 0 (2 * Real.pi)) hH_c1.continuous_deriv_one.continuousOn
  have hd_per : Function.Periodic (deriv H) (2 * Real.pi) := fun x ↦ by
    have hd := (hH_c1.differentiable one_ne_zero (x + 2 * Real.pi)).hasDerivAt.comp x
      ((hasDerivAt_id x).add_const (2 * Real.pi))
    have hfun : (H ∘ fun t : ℝ ↦ id t + 2 * Real.pi) = H := funext fun t ↦ hH_per t
    rw [hfun, mul_one] at hd; exact hd.unique (hH_c1.differentiable one_ne_zero x).hasDerivAt
  let M := max M₀ 0
  have hden_pos : 0 < |ε| * (M + 1) := mul_pos (abs_pos.mpr hε) (by linarith [le_max_right M₀ 0])
  refine ⟨M, le_max_right M₀ 0, 1 / (|ε| * (M + 1)), one_div_pos.mpr hden_pos, fun x ↦ ?_,
    fun τ hτ_in ↦ ?_⟩
  · obtain ⟨y, hy, hy_eq⟩ := hd_per.exists_mem_Ico₀ Real.two_pi_pos x
    rw [hy_eq]
    exact (by simpa [Real.norm_eq_abs] using hM₀ y (Set.Ico_subset_Icc_self hy) :
      |deriv H y| ≤ M₀).trans (le_max_left M₀ 0)
  · rw [abs_mul, abs_of_pos hτ_in.1]
    have hlt : τ * (|ε| * (M + 1)) < 1 := (lt_div_iff₀ hden_pos).mp hτ_in.2
    have hle : |ε| * τ * M ≤ |ε| * τ * (M + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (abs_nonneg ε) hτ_in.1.le)
    linarith

/-- Unique in-phase ($\psi = 0$) frequency deviation for explicit small-delay contraction bound
$|\varepsilon\tau| M < 1$. -/
theorem smallDelay_existsUnique_inPhase_freq_of_bound {Ω ε τ M : ℝ} {H : ℝ → ℝ}
    (hΩ : Ω ≠ 0) (hε : ε ≠ 0)
    (hH_diff : Differentiable ℝ H) (hH_per : Function.Periodic H (2 * Real.pi))
    (hM : ∀ x : ℝ, |deriv H x| ≤ M) (hsmall : |ε * τ| * M < 1) :
    ∃! ω : ℝ, bifContourF Ω ε 0 H τ ω = 0 := by
  have hsmall' : |(ε / Ω) * (Ω * τ)| * M < 1 := by
    rwa [show (ε / Ω) * (Ω * τ) = ε * τ by field_simp]
  have huniq := Dynamics.existsUnique_inPhase_freq_of_small_delay
    (ω₀ := 1) (ε := ε / Ω) (τ := Ω * τ) hH_diff hH_per hM hsmall'
  rw [existsUnique_comp_affine hε] at huniq
  exact (existsUnique_congr fun ω ↦
    (bifContourF_iff_delayedPhaseLockResidual_smallDelay hε hH_per (Or.inl rfl)).symm).mp huniq

/-- For any $\Omega \neq 0$, $\varepsilon \neq 0$, and $C^1$ $2\pi$-periodic interaction $H$,
there exists $\tau_0 > 0$ such that for every $\tau \in (0, \tau_0)$, a unique in-phase ($\psi = 0$)
frequency deviation $\omega$ exists. -/
theorem smallDelay_existsUnique_inPhase_freq {Ω ε : ℝ} {H : ℝ → ℝ}
    (hΩ : Ω ≠ 0) (hε : ε ≠ 0)
    (hH_c1 : ContDiff ℝ 1 H) (hH_per : Function.Periodic H (2 * Real.pi)) :
    ∃ τ₀ > (0 : ℝ), ∀ τ ∈ Set.Ioo 0 τ₀, ∃! ω : ℝ, bifContourF Ω ε 0 H τ ω = 0 := by
  obtain ⟨M, _, τ₀, hτ₀, hM, hsmall⟩ := exists_smallDelay_bound_of_contDiff_periodic hε hH_c1 hH_per
  exact ⟨τ₀, hτ₀, fun τ hτ_in ↦ smallDelay_existsUnique_inPhase_freq_of_bound hΩ hε
    (hH_c1.differentiable one_ne_zero) hH_per hM (hsmall τ hτ_in)⟩

/-- Unique anti-phase ($\psi = \pi$) frequency deviation for explicit small-delay contraction
bound $|\varepsilon\tau| M < 1$. -/
theorem smallDelay_existsUnique_antiPhase_freq_of_bound {Ω ε τ M : ℝ} {H : ℝ → ℝ}
    (hΩ : Ω ≠ 0) (hε : ε ≠ 0)
    (hH_diff : Differentiable ℝ H) (hH_per : Function.Periodic H (2 * Real.pi))
    (hM : ∀ x : ℝ, |deriv H x| ≤ M) (hsmall : |ε * τ| * M < 1) :
    ∃! ω : ℝ, bifContourF Ω ε Real.pi H τ ω = 0 := by
  have hsmall' : |(ε / Ω) * (Ω * τ)| * M < 1 := by
    rwa [show (ε / Ω) * (Ω * τ) = ε * τ by field_simp]
  have huniq := Dynamics.existsUnique_antiPhase_freq_of_small_delay
    (ω₀ := 1) (ε := ε / Ω) (τ := Ω * τ) hH_diff hH_per hM hsmall'
  rw [existsUnique_comp_affine hε] at huniq
  exact (existsUnique_congr fun ω ↦
    (bifContourF_iff_delayedPhaseLockResidual_smallDelay hε hH_per (Or.inr rfl)).symm).mp huniq

/-- For any $\Omega \neq 0$, $\varepsilon \neq 0$, and $C^1$ $2\pi$-periodic interaction $H$,
there exists $\tau_0 > 0$ such that for every $\tau \in (0, \tau_0)$, a unique anti-phase
($\psi = \pi$) frequency deviation $\omega$ exists. -/
theorem smallDelay_existsUnique_antiPhase_freq {Ω ε : ℝ} {H : ℝ → ℝ}
    (hΩ : Ω ≠ 0) (hε : ε ≠ 0)
    (hH_c1 : ContDiff ℝ 1 H) (hH_per : Function.Periodic H (2 * Real.pi)) :
    ∃ τ₀ > (0 : ℝ), ∀ τ ∈ Set.Ioo 0 τ₀, ∃! ω : ℝ, bifContourF Ω ε Real.pi H τ ω = 0 := by
  obtain ⟨M, _, τ₀, hτ₀, hM, hsmall⟩ := exists_smallDelay_bound_of_contDiff_periodic hε hH_c1 hH_per
  exact ⟨τ₀, hτ₀, fun τ hτ_in ↦ smallDelay_existsUnique_antiPhase_freq_of_bound hΩ hε
    (hH_c1.differentiable one_ne_zero) hH_per hM (hsmall τ hτ_in)⟩

/-- Small-delay spectral stability reduction: whenever $a + b \neq 0$, for all sufficiently small
$\eta > 0$, spectral stability of the delayed pair agrees with $0 < a + b$, and existence of a
positive real characteristic root agrees with $a + b < 0$. -/
theorem smallDelay_stability_reduces_to_slopeSum {a b : ℝ} (hab : a + b ≠ 0) :
    ∃ η₀ > (0 : ℝ), ∀ η ∈ Set.Ioo 0 η₀,
      (Dynamics.IsSpectrallyStableDelayedPair a b η ↔ 0 < a + b) ∧
      ((∃ x : ℝ, 0 < x ∧ charQuasipoly a b η (x : ℂ) = 0) ↔ a + b < 0) := by
  rcases lt_or_gt_of_ne hab with hneg | hpos
  · refine ⟨1, zero_lt_one, fun η hη ↦ ?_⟩
    rw [section_3_isSpectrallyStable_iff hη.1, section_3_exists_pos_real_root_iff hη.1]
    exact ⟨⟨fun h ↦ h.1, fun h ↦ absurd h hneg.asymm⟩, ⟨fun _ ↦ hneg, fun _ ↦ Or.inl hneg⟩⟩
  · have hden_pos : 0 < 2 * |a * b| + 1 := by positivity
    refine ⟨(a + b) / (2 * |a * b| + 1), div_pos hpos hden_pos, fun η hη ↦ ?_⟩
    have hcrit_pos : 0 < a + b + 2 * η * a * b := by
      have hlt : η * (2 * |a * b| + 1) < a + b := (lt_div_iff₀ hden_pos).mp hη.2
      have hle : 2 * η * |a * b| ≤ η * (2 * |a * b| + 1) := by nlinarith [hη.1]
      have h2 : |2 * η * (a * b)| = 2 * η * |a * b| := by
        rw [abs_mul, abs_of_pos (mul_pos two_pos hη.1)]
      linarith [neg_abs_le (2 * η * (a * b))]
    rw [section_3_isSpectrallyStable_iff hη.1, section_3_exists_pos_real_root_iff hη.1]
    exact ⟨⟨fun _ ↦ hpos, fun _ ↦ ⟨hpos, hcrit_pos⟩⟩,
      ⟨fun h ↦ by rcases h with h1 | h2 <;> linarith, fun h ↦ absurd h hpos.asymm⟩⟩

/-- Small-delay convergence of effective coupling slopes: for $C^1$ interaction $H$, as
$\eta \to 0$, `couplingSlopeA Ω η τ H ω ψ` converges to $\frac{1}{\Omega} H'(\psi - \Omega\tau)$,
`couplingSlopeB Ω η τ H ω ψ` converges to $\frac{1}{\Omega} H'(-\psi - \Omega\tau)$, and their
sum converges to `smallDelaySlopeSum Ω τ ψ H`. -/
theorem smallDelay_slopes_tendsto (Ω τ ω ψ : ℝ) {H : ℝ → ℝ} (hH : ContDiff ℝ 1 H) :
    Filter.Tendsto (fun η ↦ couplingSlopeA Ω η τ H ω ψ) (𝓝 0)
      (𝓝 ((1 / Ω) * deriv H (ψ - Ω * τ))) ∧
    Filter.Tendsto (fun η ↦ couplingSlopeB Ω η τ H ω ψ) (𝓝 0)
      (𝓝 ((1 / Ω) * deriv H (-ψ - Ω * τ))) ∧
    Filter.Tendsto (fun η ↦ couplingSlopeA Ω η τ H ω ψ + couplingSlopeB Ω η τ H ω ψ) (𝓝 0)
      (𝓝 (smallDelaySlopeSum Ω τ ψ H)) := by
  have hd_cont : Continuous (deriv H) := hH.continuous_deriv_one
  have hA : Filter.Tendsto (fun η ↦ couplingSlopeA Ω η τ H ω ψ) (𝓝 0)
      (𝓝 ((1 / Ω) * deriv H (ψ - Ω * τ))) := by
    simpa [couplingSlopeA_apply] using tendsto_const_nhds.mul
      (hd_cont.continuousAt.tendsto.comp
        (by simpa using (by fun_prop : Continuous fun η : ℝ ↦ ψ - ω * η - Ω * τ).tendsto 0))
  have hB : Filter.Tendsto (fun η ↦ couplingSlopeB Ω η τ H ω ψ) (𝓝 0)
      (𝓝 ((1 / Ω) * deriv H (-ψ - Ω * τ))) := by
    simpa [couplingSlopeB_apply] using tendsto_const_nhds.mul
      (hd_cont.continuousAt.tendsto.comp
        (by simpa using (by fun_prop : Continuous fun η : ℝ ↦ -ψ - ω * η - Ω * τ).tendsto 0))
  exact ⟨hA, hB, by simpa [smallDelaySlopeSum_apply, mul_add] using hA.add hB⟩

/-- Small-delay spectral stability reduction along the delayed phase model: for $C^1$ interaction
$H$ with `smallDelaySlopeSum Ω τ ψ H ≠ 0`, for all sufficiently small $\eta > 0$, spectral
stability of `(couplingSlopeA Ω η τ H ω ψ, couplingSlopeB Ω η τ H ω ψ)` agrees with
`0 < smallDelaySlopeSum Ω τ ψ H`. -/
theorem smallDelay_phaseModel_stability_reduces_to_slopeSum {Ω τ ω ψ : ℝ} {H : ℝ → ℝ}
    (hH : ContDiff ℝ 1 H) (hsum : smallDelaySlopeSum Ω τ ψ H ≠ 0) :
    ∃ η₀ > (0 : ℝ), ∀ η ∈ Set.Ioo 0 η₀,
      let a := couplingSlopeA Ω η τ H ω ψ
      let b := couplingSlopeB Ω η τ H ω ψ
      (Dynamics.IsSpectrallyStableDelayedPair a b η ↔ 0 < smallDelaySlopeSum Ω τ ψ H) ∧
      ((∃ x : ℝ, 0 < x ∧ charQuasipoly a b η (x : ℂ) = 0) ↔
        smallDelaySlopeSum Ω τ ψ H < 0) := by
  obtain ⟨hA, hB, hAB⟩ := smallDelay_slopes_tendsto Ω τ ω ψ hH
  have h0 : Filter.Tendsto (fun η : ℝ ↦ 2 * η) (𝓝 0) (𝓝 0) := by
    simpa using (by fun_prop : Continuous fun η : ℝ ↦ 2 * η).tendsto 0
  have hcrit : Filter.Tendsto
      (fun η ↦ couplingSlopeA Ω η τ H ω ψ + couplingSlopeB Ω η τ H ω ψ +
        2 * η * couplingSlopeA Ω η τ H ω ψ * couplingSlopeB Ω η τ H ω ψ)
      (𝓝 0) (𝓝 (smallDelaySlopeSum Ω τ ψ H)) := by
    simpa using hAB.add ((h0.mul hA).mul hB)
  rcases lt_or_gt_of_ne hsum with hneg | hpos
  · obtain ⟨η₀, hη₀, hball⟩ := Metric.mem_nhds_iff.mp (hAB.eventually (gt_mem_nhds hneg))
    refine ⟨η₀, hη₀, fun η hη ↦ ?_⟩
    have hAB_neg : couplingSlopeA Ω η τ H ω ψ + couplingSlopeB Ω η τ H ω ψ < 0 :=
      hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hη.1]; exact hη.2)
    dsimp only; rw [section_3_isSpectrallyStable_iff hη.1, section_3_exists_pos_real_root_iff hη.1]
    exact ⟨⟨fun h ↦ absurd h.1 hAB_neg.asymm, fun h ↦ absurd h hneg.asymm⟩,
      ⟨fun _ ↦ hneg, fun _ ↦ Or.inl hAB_neg⟩⟩
  · obtain ⟨η₀, hη₀, hball⟩ := Metric.mem_nhds_iff.mp
      ((hAB.eventually (lt_mem_nhds hpos)).and (hcrit.eventually (lt_mem_nhds hpos)))
    refine ⟨η₀, hη₀, fun η hη ↦ ?_⟩
    obtain ⟨hAB_pos, hcrit_pos⟩ :=
      hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hη.1]; exact hη.2)
    dsimp only; rw [section_3_isSpectrallyStable_iff hη.1, section_3_exists_pos_real_root_iff hη.1]
    exact ⟨⟨fun _ ↦ hpos, fun _ ↦ ⟨hAB_pos, hcrit_pos⟩⟩,
      ⟨fun h ↦ by rcases h with h1 | h2 <;> linarith, fun h ↦ absurd h hpos.asymm⟩⟩

end Papers.arxiv_1910_03435
