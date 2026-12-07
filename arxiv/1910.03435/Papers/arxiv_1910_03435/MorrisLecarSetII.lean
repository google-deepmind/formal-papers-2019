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
public import Papers.arxiv_1910_03435.Bifurcation
public import Papers.arxiv_1910_03435.MorrisLecarModel
public import Papers.arxiv_1910_03435.SmallDelay
public import Papers.arxiv_1910_03435.Stability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Morris--Lecar Parameter Set II: Out-of-Phase Branches and Small-Delay Uniqueness

This module formalizes Sections 4.2 and 4.3 of Isam Al-Darabsah and Sue Ann Campbell, *"A Phase
Model with Large Time Delayed Coupling"* (`arXiv:1910.03435v4`), in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_1910_03435.setII_tau2205_outOfPhase_solutions`: certified Banach contraction
  existence and spectral instability (with a strictly positive real characteristic root) of all
  four out-of-phase locked states $(\omega_1^*, \psi_1^*)$, $(\omega_1^*, 2\pi - \psi_1^*)$,
  $(\omega_2^*, \psi_2^*)$, and $(\omega_2^*, 2\pi - \psi_2^*)$ for Morris--Lecar Parameter
  Set II at $\tau = 2205$.
- `Papers.arxiv_1910_03435.setII_outOfPhase_printed_omega2_not_root`: explicit refutation of
  the printed frequency deviation $\omega_2^* = 0.14125$ on the second out-of-phase branch
  at $\psi_2^* = 2.13981$.
- `Papers.arxiv_1910_03435.abs_deriv_phaseH_II_le_two`: uniform derivative bound
  $|H_{II}'(\phi)| \le 2$ for all $\phi \in \mathbb{R}$.
- `Papers.arxiv_1910_03435.setII_smallDelay_unique_inPhase_and_antiPhase`: uniqueness of both
  the in-phase ($\psi = 0$) and anti-phase ($\psi = \pi$) collective frequency deviations for
  Morris--Lecar Parameter Set II across all small delays $\tau \in (0, 15)$.
- `Papers.arxiv_1910_03435.setII_smallDelay_stability_switch_witness`: certified opposite
  spectral stability and delay-induced stability switching between the unique in-phase and
  anti-phase locked states across $\tau_1 = 1 \in (0, 15)$ and $\tau_2 = 6 \in (0, 15)$.

## Source correspondence

Corresponds to Sections 4.2 and 4.3 of `AC_I_arxiv_Final.tex` (`arXiv:1910.03435v4`):
- Section 4.2, Eq. (53): `setII_tau2205_outOfPhase_solutions`,
  `setII_outOfPhase_printed_omega2_not_root`.
- Section 4.3 (and Remark 4.1): `abs_deriv_phaseH_II_le_two`,
  `setII_smallDelay_unique_inPhase_and_antiPhase`,
  `setII_smallDelay_stability_switch_witness`.

## Formalization notes

- In Section 4.2 (lines 1304--1307 of `AC_I_arxiv_Final.tex`), the text states
  $\psi^*_1 = 1.85996$, $\psi^*_2 = 2.13981$, $\omega^*_1 = \omega^*_3 = 0.14125$, and
  $\omega^*_2 = \omega^*_4 = 0.14125$. While $(\omega_1^*, \psi_1^*) \approx (0.141246, 1.859957)$
  is accurate for the first pair, the second branch does not have $\omega_2^* = 0.14125$
  (`setII_outOfPhase_printed_omega2_not_root`); solving Eq. (53) near $\psi_2^* \approx 2.139810$
  gives $\omega_2^* = \omega_4^* \approx 3.286269 \in [3284/1000, 3289/1000]$
  (`setII_tau2205_outOfPhase_solutions`).
-/

@[expose] public section

namespace Papers.arxiv_1910_03435

/-! ### Section 4.3: Uniform derivative bound on $H_{II}$ and small-delay uniqueness -/

private noncomputable def phaseH_IIDeriv (ϕ : ℝ) : ℝ :=
  fourHarmonicHDeriv (-5209326 / 10000000) (-8538575 / 100000000)
    (-5648281 / 1000000000) (-2642404 / 10000000000) (1595618 / 1000000)
    (-4727176 / 100000000) (-301241 / 100000000) (-2760313 / 1000000000) ϕ

private theorem deriv_phaseH_II_eq (ϕ : ℝ) : deriv phaseH_II ϕ = phaseH_IIDeriv ϕ := by
  have hfun : phaseH_II = fourHarmonicH (6271561 / 10000000) (-5209326 / 10000000)
      (-8538575 / 100000000) (-5648281 / 1000000000) (-2642404 / 10000000000)
      (1595618 / 1000000) (-4727176 / 100000000) (-301241 / 100000000)
      (-2760313 / 1000000000) := funext phaseH_II_apply
  rw [hfun]; exact deriv_fourHarmonicH _ _ _ _ _ _ _ _ _ ϕ

private theorem abs_harmonic_mode_le {u v θ r : ℝ} (hr : 0 ≤ r) (hsq : u ^ 2 + v ^ 2 ≤ r ^ 2) :
    |u * Real.sin θ + v * Real.cos θ| ≤ r := by
  have hid : (u * Real.sin θ + v * Real.cos θ) ^ 2 + (u * Real.cos θ - v * Real.sin θ) ^ 2 =
      (u ^ 2 + v ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
  rw [Real.sin_sq_add_cos_sq, mul_one] at hid
  exact abs_le.mpr
    (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (u * Real.cos θ - v * Real.sin θ)]) hr)

private theorem abs_add4_le' (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  have t1 := abs_add_le (a + b + c) d; have t2 := abs_add_le (a + b) c; have t3 := abs_add_le a b
  linarith

/-- Uniform first-derivative bound $|H_{II}'(\phi)| \le 2$ for all $\phi \in \mathbb{R}$,
established via mode-by-mode Cauchy--Schwarz bounds on the four Fourier harmonics. -/
theorem abs_deriv_phaseH_II_le_two (ϕ : ℝ) : |deriv phaseH_II ϕ| ≤ 2 := by
  rw [deriv_phaseH_II_eq, phaseH_IIDeriv, fourHarmonicHDeriv_apply]
  set m₁ : ℝ := (5209326 / 10000000 : ℝ) * Real.sin ϕ + (1595618 / 1000000) * Real.cos ϕ
  set m₂ : ℝ := (2 * (8538575 / 100000000 : ℝ)) * Real.sin (2 * ϕ) +
    (2 * (-4727176 / 100000000)) * Real.cos (2 * ϕ)
  set m₃ : ℝ := (3 * (5648281 / 1000000000 : ℝ)) * Real.sin (3 * ϕ) +
    (3 * (-301241 / 100000000)) * Real.cos (3 * ϕ)
  set m₄ : ℝ := (4 * (2642404 / 10000000000 : ℝ)) * Real.sin (4 * ϕ) +
    (4 * (-2760313 / 1000000000)) * Real.cos (4 * ϕ)
  have h1 : |m₁| ≤ 168 / 100 := abs_harmonic_mode_le (by norm_num) (by norm_num)
  have h2 : |m₂| ≤ 20 / 100 := abs_harmonic_mode_le (by norm_num) (by norm_num)
  have h3 : |m₃| ≤ 10 / 100 := abs_harmonic_mode_le (by norm_num) (by norm_num)
  have h4 : |m₄| ≤ 2 / 100 := abs_harmonic_mode_le (by norm_num) (by norm_num)
  have htri := abs_add4_le' m₁ m₂ m₃ m₄
  have heq : -(-5209326 / 10000000 : ℝ) * Real.sin ϕ - 2 * (-8538575 / 100000000) *
      Real.sin (2 * ϕ) - 3 * (-5648281 / 1000000000) * Real.sin (3 * ϕ) -
      4 * (-2642404 / 10000000000) * Real.sin (4 * ϕ) + (1595618 / 1000000) * Real.cos ϕ +
      2 * (-4727176 / 100000000) * Real.cos (2 * ϕ) + 3 * (-301241 / 100000000) *
      Real.cos (3 * ϕ) + 4 * (-2760313 / 1000000000) * Real.cos (4 * ϕ) =
      m₁ + m₂ + m₃ + m₄ := by dsimp [m₁, m₂, m₃, m₄]; ring
  rw [heq]; linarith

private theorem mlSetII_bifContourF_iff_locked {ψ : ℝ} (hψ : ψ = 0 ∨ ψ = Real.pi)
    (τ ω : ℝ) :
    bifContourF morrisLecarSetII.Ω morrisLecarSetII.ε ψ phaseH_II τ ω = 0 ↔
      IsMLLockedState morrisLecarSetII τ phaseH_II ω ψ := by
  rw [bifContourF_apply, isMLLockedState_iff, sub_eq_zero]
  have hsym : phaseH_II (-ψ - ω * (morrisLecarSetII.ε * morrisLecarSetII.Ω * τ) -
      morrisLecarSetII.Ω * τ) =
      phaseH_II (ψ - ω * (morrisLecarSetII.ε * morrisLecarSetII.Ω * τ) -
        morrisLecarSetII.Ω * τ) := by
    rcases hψ with rfl | rfl
    · simp only [neg_zero]
    · rw [show -Real.pi - ω * (morrisLecarSetII.ε * morrisLecarSetII.Ω * τ) -
        morrisLecarSetII.Ω * τ = (Real.pi - ω * (morrisLecarSetII.ε * morrisLecarSetII.Ω * τ) -
        morrisLecarSetII.Ω * τ) - 2 * Real.pi by ring, periodic_phaseH_II.sub_eq]
  rw [hsym, and_self]

/-- Uniqueness of in-phase ($\psi = 0$) and anti-phase ($\psi = \pi$) collective frequency
deviations $\omega^*$ for Morris--Lecar Parameter Set II ($\Omega = 0.455$, $\varepsilon = 0.001$)
across all small delays $\tau \in (0, 15)$. -/
theorem setII_smallDelay_unique_inPhase_and_antiPhase (τ : ℝ) (hτ : τ ∈ Set.Ioo (0 : ℝ) 15) :
    (∃! ω : ℝ, IsMLLockedState morrisLecarSetII τ phaseH_II ω 0) ∧
    (∃! ω : ℝ, IsMLLockedState morrisLecarSetII τ phaseH_II ω Real.pi) := by
  have hΩ : morrisLecarSetII.Ω ≠ 0 := by norm_num [morrisLecarSetII_omega]
  have hε : morrisLecarSetII.ε ≠ 0 := by norm_num [morrisLecarSetII_eps]
  have hdiff : Differentiable ℝ phaseH_II :=
    (contDiff_phaseH_II (n := ⊤)).differentiable (by decide)
  have hsmall : |morrisLecarSetII.ε * τ| * 2 < 1 := by
    rw [abs_of_pos (mul_pos (by norm_num [morrisLecarSetII_eps] : 0 < morrisLecarSetII.ε) hτ.1)]
    have hε_eq : morrisLecarSetII.ε = 1 / 1000 := by norm_num [morrisLecarSetII_eps]
    rw [hε_eq]; linarith [hτ.2]
  refine ⟨?_, ?_⟩
  · exact (existsUnique_congr fun ω ↦ mlSetII_bifContourF_iff_locked (Or.inl rfl) τ ω).mp
      (smallDelay_existsUnique_inPhase_freq_of_bound hΩ hε hdiff periodic_phaseH_II
        abs_deriv_phaseH_II_le_two hsmall)
  · exact (existsUnique_congr fun ω ↦ mlSetII_bifContourF_iff_locked (Or.inr rfl) τ ω).mp
      (smallDelay_existsUnique_antiPhase_freq_of_bound hΩ hε hdiff periodic_phaseH_II
        abs_deriv_phaseH_II_le_two hsmall)

/-! ### Section 4.2: Out-of-phase branches and erratum refutation at $\tau = 2205$ -/

private theorem exists_fixed_point_of_box_contraction
    (Φ₁ Φ₂ D₁₁ D₁₂ D₂₁ D₂₂ : ℝ → ℝ → ℝ)
    (ω_lo ω_hi ψ_lo ψ_hi L₁₁ L₁₂ L₂₁ L₂₂ : ℝ)
    (hr_pos : 0 < (ω_hi - ω_lo) / 2)
    (hψ_eq : ψ_hi - ψ_lo = ω_hi - ω_lo)
    (hD₁₁ : ∀ ω ∈ Set.Icc ω_lo ω_hi, ∀ ψ ∈ Set.Icc ψ_lo ψ_hi,
      HasDerivAt (fun x ↦ Φ₁ x ψ) (D₁₁ ω ψ) ω ∧ |D₁₁ ω ψ| ≤ L₁₁)
    (hD₁₂ : ∀ ω ∈ Set.Icc ω_lo ω_hi, ∀ ψ ∈ Set.Icc ψ_lo ψ_hi,
      HasDerivAt (fun y ↦ Φ₁ ω y) (D₁₂ ω ψ) ψ ∧ |D₁₂ ω ψ| ≤ L₁₂)
    (hD₂₁ : ∀ ω ∈ Set.Icc ω_lo ω_hi, ∀ ψ ∈ Set.Icc ψ_lo ψ_hi,
      HasDerivAt (fun x ↦ Φ₂ x ψ) (D₂₁ ω ψ) ω ∧ |D₂₁ ω ψ| ≤ L₂₁)
    (hD₂₂ : ∀ ω ∈ Set.Icc ω_lo ω_hi, ∀ ψ ∈ Set.Icc ψ_lo ψ_hi,
      HasDerivAt (fun y ↦ Φ₂ ω y) (D₂₂ ω ψ) ψ ∧ |D₂₂ ω ψ| ≤ L₂₂)
    (hL₁ : L₁₁ + L₁₂ ≤ 1 / 4) (hL₂ : L₂₁ + L₂₂ ≤ 1 / 4)
    (hc₁ : |Φ₁ ((ω_lo + ω_hi) / 2) ((ψ_lo + ψ_hi) / 2) - (ω_lo + ω_hi) / 2| ≤
      (3 / 4) * ((ω_hi - ω_lo) / 2))
    (hc₂ : |Φ₂ ((ω_lo + ω_hi) / 2) ((ψ_lo + ψ_hi) / 2) - (ψ_lo + ψ_hi) / 2| ≤
      (3 / 4) * ((ω_hi - ω_lo) / 2)) :
    ∃ ω ∈ Set.Icc ω_lo ω_hi, ∃ ψ ∈ Set.Icc ψ_lo ψ_hi, Φ₁ ω ψ = ω ∧ Φ₂ ω ψ = ψ := by
  let S : Set (ℝ × ℝ) := Set.Icc ω_lo ω_hi ×ˢ Set.Icc ψ_lo ψ_hi
  let r : ℝ := (ω_hi - ω_lo) / 2
  let ω_mid : ℝ := (ω_lo + ω_hi) / 2
  let ψ_mid : ℝ := (ψ_lo + ψ_hi) / 2
  have hω_mid_mem : ω_mid ∈ Set.Icc ω_lo ω_hi :=
    ⟨by dsimp [ω_mid]; linarith, by dsimp [ω_mid]; linarith⟩
  have hψ_mid_mem : ψ_mid ∈ Set.Icc ψ_lo ψ_hi :=
    ⟨by dsimp [ψ_mid]; linarith, by dsimp [ψ_mid]; linarith⟩
  have hL₁₁ : 0 ≤ L₁₁ := (abs_nonneg _).trans (hD₁₁ ω_mid hω_mid_mem ψ_mid hψ_mid_mem).2
  have hL₁₂ : 0 ≤ L₁₂ := (abs_nonneg _).trans (hD₁₂ ω_mid hω_mid_mem ψ_mid hψ_mid_mem).2
  have hL₂₁ : 0 ≤ L₂₁ := (abs_nonneg _).trans (hD₂₁ ω_mid hω_mid_mem ψ_mid hψ_mid_mem).2
  have hL₂₂ : 0 ≤ L₂₂ := (abs_nonneg _).trans (hD₂₂ ω_mid hω_mid_mem ψ_mid hψ_mid_mem).2
  have hmid : (ω_mid, ψ_mid) ∈ S := ⟨hω_mid_mem, hψ_mid_mem⟩
  have hLip : ∀ p ∈ S, ∀ q ∈ S,
      ‖(Φ₁ q.1 q.2, Φ₂ q.1 q.2) - (Φ₁ p.1 p.2, Φ₂ p.1 p.2)‖ ≤ (1 / 4 : ℝ) * ‖q - p‖ := by
    rintro ⟨ω, ψ⟩ ⟨hω, hψ⟩ ⟨ω', ψ'⟩ ⟨hω', hψ'⟩
    have hm11 : |Φ₁ ω' ψ' - Φ₁ ω ψ'| ≤ L₁₁ * |ω' - ω| := by
      simpa [Real.norm_eq_abs] using (convex_Icc ω_lo ω_hi).norm_image_sub_le_of_norm_deriv_le
        (fun z hz ↦ (hD₁₁ z hz ψ' hψ').1.differentiableAt)
        (fun z hz ↦ (by
          rw [(hD₁₁ z hz ψ' hψ').1.deriv, Real.norm_eq_abs]
          exact (hD₁₁ z hz ψ' hψ').2)) hω hω'
    have hm12 : |Φ₁ ω ψ' - Φ₁ ω ψ| ≤ L₁₂ * |ψ' - ψ| := by
      simpa [Real.norm_eq_abs] using (convex_Icc ψ_lo ψ_hi).norm_image_sub_le_of_norm_deriv_le
        (fun z hz ↦ (hD₁₂ ω hω z hz).1.differentiableAt)
        (fun z hz ↦ (by
          rw [(hD₁₂ ω hω z hz).1.deriv, Real.norm_eq_abs]
          exact (hD₁₂ ω hω z hz).2)) hψ hψ'
    have hm21 : |Φ₂ ω' ψ' - Φ₂ ω ψ'| ≤ L₂₁ * |ω' - ω| := by
      simpa [Real.norm_eq_abs] using (convex_Icc ω_lo ω_hi).norm_image_sub_le_of_norm_deriv_le
        (fun z hz ↦ (hD₂₁ z hz ψ' hψ').1.differentiableAt)
        (fun z hz ↦ (by
          rw [(hD₂₁ z hz ψ' hψ').1.deriv, Real.norm_eq_abs]
          exact (hD₂₁ z hz ψ' hψ').2)) hω hω'
    have hm22 : |Φ₂ ω ψ' - Φ₂ ω ψ| ≤ L₂₂ * |ψ' - ψ| := by
      simpa [Real.norm_eq_abs] using (convex_Icc ψ_lo ψ_hi).norm_image_sub_le_of_norm_deriv_le
        (fun z hz ↦ (hD₂₂ ω hω z hz).1.differentiableAt)
        (fun z hz ↦ (by
          rw [(hD₂₂ ω hω z hz).1.deriv, Real.norm_eq_abs]
          exact (hD₂₂ ω hω z hz).2)) hψ hψ'
    have hnw : |ω' - ω| ≤ ‖(ω', ψ') - (ω, ψ)‖ := le_max_left _ _
    have hnψ : |ψ' - ψ| ≤ ‖(ω', ψ') - (ω, ψ)‖ := le_max_right _ _
    have hn0 : 0 ≤ ‖(ω', ψ') - (ω, ψ)‖ := norm_nonneg _
    have hcomp1 : |Φ₁ ω' ψ' - Φ₁ ω ψ| ≤ (1 / 4 : ℝ) * ‖(ω', ψ') - (ω, ψ)‖ := by
      have htri := abs_sub_le (Φ₁ ω' ψ') (Φ₁ ω ψ') (Φ₁ ω ψ)
      nlinarith
    have hcomp2 : |Φ₂ ω' ψ' - Φ₂ ω ψ| ≤ (1 / 4 : ℝ) * ‖(ω', ψ') - (ω, ψ)‖ := by
      have htri := abs_sub_le (Φ₂ ω' ψ') (Φ₂ ω ψ') (Φ₂ ω ψ)
      nlinarith
    exact max_le hcomp1 hcomp2
  have hself : ∀ p ∈ S, (Φ₁ p.1 p.2, Φ₂ p.1 p.2) ∈ S := by
    rintro ⟨ω, ψ⟩ ⟨hω, hψ⟩
    have hdist : ‖(ω, ψ) - (ω_mid, ψ_mid)‖ ≤ r :=
      max_le (abs_le.mpr ⟨by dsimp [ω_mid, r]; linarith [hω.1, hω.2],
        by dsimp [ω_mid, r]; linarith [hω.1, hω.2]⟩)
        (abs_le.mpr ⟨by dsimp [ψ_mid, r]; linarith [hψ.1, hψ.2],
          by dsimp [ψ_mid, r]; linarith [hψ.1, hψ.2]⟩)
    have hL : ‖(Φ₁ ω ψ, Φ₂ ω ψ) - (Φ₁ ω_mid ψ_mid, Φ₂ ω_mid ψ_mid)‖ ≤
        (1 / 4 : ℝ) * ‖(ω, ψ) - (ω_mid, ψ_mid)‖ :=
      hLip (ω_mid, ψ_mid) hmid (ω, ψ) ⟨hω, hψ⟩
    have hL1 : |Φ₁ ω ψ - Φ₁ ω_mid ψ_mid| ≤ (1 / 4 : ℝ) * r :=
      (le_max_left _ _).trans (hL.trans (mul_le_mul_of_nonneg_left hdist (by norm_num)))
    have hL2 : |Φ₂ ω ψ - Φ₂ ω_mid ψ_mid| ≤ (1 / 4 : ℝ) * r :=
      (le_max_right _ _).trans (hL.trans (mul_le_mul_of_nonneg_left hdist (by norm_num)))
    have hr1 : |Φ₁ ω ψ - ω_mid| ≤ r := calc
      |Φ₁ ω ψ - ω_mid| ≤ |Φ₁ ω ψ - Φ₁ ω_mid ψ_mid| + |Φ₁ ω_mid ψ_mid - ω_mid| :=
        abs_sub_le _ _ _
      _ ≤ (1 / 4 : ℝ) * r + (3 / 4) * r := add_le_add hL1 hc₁
      _ = r := by ring
    have hr2 : |Φ₂ ω ψ - ψ_mid| ≤ r := calc
      |Φ₂ ω ψ - ψ_mid| ≤ |Φ₂ ω ψ - Φ₂ ω_mid ψ_mid| + |Φ₂ ω_mid ψ_mid - ψ_mid| :=
        abs_sub_le _ _ _
      _ ≤ (1 / 4 : ℝ) * r + (3 / 4) * r := add_le_add hL2 hc₂
      _ = r := by ring
    exact ⟨⟨by dsimp [ω_mid, r] at hr1; linarith [(abs_le.mp hr1).1],
        by dsimp [ω_mid, r] at hr1; linarith [(abs_le.mp hr1).2]⟩,
      ⟨by dsimp [ψ_mid, r] at hr2; linarith [(abs_le.mp hr2).1],
        by dsimp [ψ_mid, r] at hr2; linarith [(abs_le.mp hr2).2]⟩⟩
  let T : S → S := fun ⟨p, hp⟩ ↦ ⟨(Φ₁ p.1 p.2, Φ₂ p.1 p.2), hself p hp⟩
  let K : NNReal := ⟨1 / 4, by norm_num⟩
  have hcontract : ContractingWith K T := by
    refine ⟨by change (1 / 4 : ℝ) < 1; norm_num, fun ⟨p, hp⟩ ⟨q, hq⟩ ↦ ?_⟩
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ (K : ℝ))]
    exact ENNReal.ofReal_le_ofReal (hLip q hq p hp)
  have hcompS : CompleteSpace S := (isClosed_Icc.prod isClosed_Icc).completeSpace_coe
  have : Nonempty S := ⟨⟨(ω_mid, ψ_mid), hmid⟩⟩
  have hfix_pt := ContractingWith.fixedPoint_isFixedPt hcontract
  rcases hmem : ContractingWith.fixedPoint T hcontract with ⟨⟨ω, ψ⟩, hω, hψ⟩
  have hfix' : (Φ₁ ω ψ, Φ₂ ω ψ) = (ω, ψ) := by
    have h1 := Subtype.ext_iff.mp hfix_pt
    simpa [T, hmem] using h1
  exact ⟨ω, hω, ψ, hψ, (Prod.ext_iff.mp hfix').1, (Prod.ext_iff.mp hfix').2⟩

private theorem abs_phaseH_IISecondDeriv_le (ϕ : ℝ) :
    |deriv phaseH_IIDeriv ϕ| ≤ 3 := by
  have hfun : phaseH_IIDeriv = fourHarmonicHDeriv (-5209326 / 10000000) (-8538575 / 100000000)
      (-5648281 / 1000000000) (-2642404 / 10000000000) (1595618 / 1000000)
      (-4727176 / 100000000) (-301241 / 100000000) (-2760313 / 1000000000) := rfl
  rw [hfun, deriv_fourHarmonicHDeriv]
  exact abs_fourHarmonicHSecondDeriv_le _ _ _ _ _ _ _ _ 3 ϕ (by norm_num [abs_neg, abs_of_pos])

private theorem phaseH_IIDeriv_sub_le (x y : ℝ) :
    |phaseH_IIDeriv x - phaseH_IIDeriv y| ≤ 3 * |x - y| := by
  have hdiff : Differentiable ℝ phaseH_IIDeriv := fun z ↦
    (hasDerivAt_fourHarmonicHDeriv _ _ _ _ _ _ _ _ z).differentiableAt
  simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ hdiff z) (fun z _ ↦ by simpa [Real.norm_eq_abs] using abs_phaseH_IISecondDeriv_le z)
    (Set.mem_univ y) (Set.mem_univ x)

private def phaseH_IIPolyQ (c s : ℚ) : ℚ :=
  fourHarmonicPolyQ (6271561 / 10000000) (-5209326 / 10000000) (-8538575 / 100000000)
    (-5648281 / 1000000000) (-2642404 / 10000000000) (1595618 / 1000000)
    (-4727176 / 100000000) (-301241 / 100000000) (-2760313 / 1000000000) c s

private def phaseH_IIDerivPolyQ (c s : ℚ) : ℚ :=
  fourHarmonicDerivPolyQ (-5209326 / 10000000) (-8538575 / 100000000)
    (-5648281 / 1000000000) (-2642404 / 10000000000) (1595618 / 1000000)
    (-4727176 / 100000000) (-301241 / 100000000) (-2760313 / 1000000000) c s

private theorem phaseH_II_eval_bound {θ δ₀ c s : ℚ} {m : ℤ} {r : Fin 4}
    (htrig : TrigBoxQ θ m r δ₀ c s) :
    |phaseH_II (θ : ℝ) - (phaseH_IIPolyQ c s : ℝ)| ≤ 2 / 10 ^ 4 := by
  have h := fourHarmonicH_eval_bound_of_trigBoxQ (6271561 / 10000000) (-5209326 / 10000000)
    (-8538575 / 100000000) (-5648281 / 1000000000) (-2642404 / 10000000000)
    (1595618 / 1000000) (-4727176 / 100000000) (-301241 / 100000000)
    (-2760313 / 1000000000) (2 / 10 ^ 4) htrig (by norm_num [abs_neg, abs_of_pos])
  rw [phaseH_II_apply, phaseH_IIPolyQ]; push_cast at h ⊢; simp only [neg_div] at h ⊢; exact h

private theorem phaseH_IIDeriv_eval_bound {θ δ₀ c s : ℚ} {m : ℤ} {r : Fin 4}
    (htrig : TrigBoxQ θ m r δ₀ c s) :
    |phaseH_IIDeriv (θ : ℝ) - (phaseH_IIDerivPolyQ c s : ℝ)| ≤ 3 / 10 ^ 4 := by
  have h := fourHarmonicHDeriv_eval_bound_of_trigBoxQ (-5209326 / 10000000)
    (-8538575 / 100000000) (-5648281 / 1000000000) (-2642404 / 10000000000)
    (1595618 / 1000000) (-4727176 / 100000000) (-301241 / 100000000)
    (-2760313 / 1000000000) (3 / 10 ^ 4) htrig (by norm_num [abs_neg, abs_of_pos])
  rw [phaseH_IIDeriv, phaseH_IIDerivPolyQ]; push_cast at h ⊢; simp only [neg_div] at h ⊢; exact h

private def setIITheta1Q (ω ψ : ℚ) : ℚ :=
  ψ - ω * ((1 / 1000) * (455 / 1000) * 2205) - (455 / 1000) * 2205

private def setIITheta2Q (ω ψ : ℚ) : ℚ :=
  -ψ - ω * ((1 / 1000) * (455 / 1000) * 2205) - (455 / 1000) * 2205

private theorem setIITheta1Q_coe (ω ψ : ℚ) :
    (setIITheta1Q ω ψ : ℝ) =
      (ψ : ℝ) - (ω : ℝ) * (morrisLecarSetII.ε * morrisLecarSetII.Ω * 2205) -
        morrisLecarSetII.Ω * 2205 := by
  simp only [setIITheta1Q, morrisLecarSetII_omega, morrisLecarSetII_eps]; push_cast; rfl

private theorem setIITheta2Q_coe (ω ψ : ℚ) :
    (setIITheta2Q ω ψ : ℝ) =
      -(ψ : ℝ) - (ω : ℝ) * (morrisLecarSetII.ε * morrisLecarSetII.Ω * 2205) -
        morrisLecarSetII.Ω * 2205 := by
  simp only [setIITheta2Q, morrisLecarSetII_omega, morrisLecarSetII_eps]; push_cast; rfl

private theorem setII_outOfPhase_branch_exists
    (ω₀ ψ₀ m₁₁ m₁₂ m₂₁ m₂₂ : ℚ)
    (m₁ : ℤ) (r₁ : Fin 4) (δ₁ c₁ s₁ : ℚ)
    (m₂ : ℤ) (r₂ : Fin 4) (δ₂ c₂ s₂ : ℚ)
    (hm_bd : |m₁₁| ≤ 1 / 5 ∧ |m₁₂| ≤ 1 / 5 ∧ |m₂₁| ≤ 1 / 5 ∧ |m₂₂| ≤ 1 / 5)
    (hdet : m₁₁ * m₂₂ - m₁₂ * m₂₁ ≠ 0)
    (ht1 : TrigBoxQ (setIITheta1Q ω₀ ψ₀) m₁ r₁ δ₁ c₁ s₁)
    (ht2 : TrigBoxQ (setIITheta2Q ω₀ ψ₀) m₂ r₂ δ₂ c₂ s₂)
    (hg1_bd : |ω₀ - (1000 / 455) * phaseH_IIPolyQ c₁ s₁| ≤ 1 / 10 ^ 4)
    (hg2_bd : |ω₀ - (1000 / 455) * phaseH_IIPolyQ c₂ s₂| ≤ 1 / 10 ^ 4)
    (he00 : |1 - m₁₁ * (1 + (2205 / 1000) * phaseH_IIDerivPolyQ c₁ s₁) -
      m₁₂ * (1 + (2205 / 1000) * phaseH_IIDerivPolyQ c₂ s₂)| ≤ 1 / 10 ^ 3)
    (he01 : |-m₁₁ * (-(1000 / 455) * phaseH_IIDerivPolyQ c₁ s₁) -
      m₁₂ * ((1000 / 455) * phaseH_IIDerivPolyQ c₂ s₂)| ≤ 1 / 10 ^ 3)
    (he10 : |-m₂₁ * (1 + (2205 / 1000) * phaseH_IIDerivPolyQ c₁ s₁) -
      m₂₂ * (1 + (2205 / 1000) * phaseH_IIDerivPolyQ c₂ s₂)| ≤ 1 / 10 ^ 3)
    (he11 : |1 - m₂₁ * (-(1000 / 455) * phaseH_IIDerivPolyQ c₁ s₁) -
      m₂₂ * ((1000 / 455) * phaseH_IIDerivPolyQ c₂ s₂)| ≤ 1 / 10 ^ 3) :
    ∃ ω ∈ Set.Icc ((ω₀ : ℝ) - 1 / 500) ((ω₀ : ℝ) + 1 / 500),
      ∃ ψ ∈ Set.Icc ((ψ₀ : ℝ) - 1 / 500) ((ψ₀ : ℝ) + 1 / 500),
        IsMLLockedState morrisLecarSetII 2205 phaseH_II ω ψ := by
  let Ω : ℝ := morrisLecarSetII.Ω
  let η : ℝ := morrisLecarSetII.ε * morrisLecarSetII.Ω * 2205
  let θ₁ : ℝ → ℝ → ℝ := fun ω ψ ↦ ψ - ω * η - Ω * 2205
  let θ₂ : ℝ → ℝ → ℝ := fun ω ψ ↦ -ψ - ω * η - Ω * 2205
  let G₁ : ℝ → ℝ → ℝ := fun ω ψ ↦ ω - (1 / Ω) * phaseH_II (θ₁ ω ψ)
  let G₂ : ℝ → ℝ → ℝ := fun ω ψ ↦ ω - (1 / Ω) * phaseH_II (θ₂ ω ψ)
  let Φ₁ : ℝ → ℝ → ℝ := fun ω ψ ↦ ω - ((m₁₁ : ℝ) * G₁ ω ψ + (m₁₂ : ℝ) * G₂ ω ψ)
  let Φ₂ : ℝ → ℝ → ℝ := fun ω ψ ↦ ψ - ((m₂₁ : ℝ) * G₁ ω ψ + (m₂₂ : ℝ) * G₂ ω ψ)
  have hH_deriv : ∀ t : ℝ, HasDerivAt phaseH_II (phaseH_IIDeriv t) t := by
    intro t
    have hfun : phaseH_II = fourHarmonicH (6271561 / 10000000) (-5209326 / 10000000)
        (-8538575 / 100000000) (-5648281 / 1000000000) (-2642404 / 10000000000)
        (1595618 / 1000000) (-4727176 / 100000000) (-301241 / 100000000)
        (-2760313 / 1000000000) := funext phaseH_II_apply
    rw [hfun]; exact hasDerivAt_fourHarmonicH _ _ _ _ _ _ _ _ _ t
  have hG₁_ω : ∀ ω ψ, HasDerivAt (fun x ↦ G₁ x ψ) (1 + (η / Ω) * phaseH_IIDeriv (θ₁ ω ψ)) ω := by
    intro ω ψ
    have hlin : HasDerivAt (fun x ↦ ψ - x * η - Ω * 2205) (-η) ω := by
      simpa using ((hasDerivAt_const ω ψ).sub ((hasDerivAt_id ω).mul_const η)).sub_const (Ω * 2205)
    have hc := ((hH_deriv (θ₁ ω ψ)).comp ω hlin).const_mul (1 / Ω)
    exact ((hasDerivAt_id ω).sub hc).congr_deriv (by dsimp [θ₁]; ring)
  have hG₁_ψ : ∀ ω ψ, HasDerivAt (fun y ↦ G₁ ω y) (-(1 / Ω) * phaseH_IIDeriv (θ₁ ω ψ)) ψ := by
    intro ω ψ
    have hlin : HasDerivAt (fun y ↦ y - ω * η - Ω * 2205) 1 ψ := by
      simpa using ((hasDerivAt_id ψ).sub_const (ω * η)).sub_const (Ω * 2205)
    have hc := ((hH_deriv (θ₁ ω ψ)).comp ψ hlin).const_mul (1 / Ω)
    exact ((hasDerivAt_const ψ ω).sub hc).congr_deriv (by dsimp [θ₁]; ring)
  have hG₂_ω : ∀ ω ψ, HasDerivAt (fun x ↦ G₂ x ψ) (1 + (η / Ω) * phaseH_IIDeriv (θ₂ ω ψ)) ω := by
    intro ω ψ
    have hlin : HasDerivAt (fun x ↦ -ψ - x * η - Ω * 2205) (-η) ω := by
      simpa using ((hasDerivAt_const ω (-ψ)).sub ((hasDerivAt_id ω).mul_const η)).sub_const
        (Ω * 2205)
    have hc := ((hH_deriv (θ₂ ω ψ)).comp ω hlin).const_mul (1 / Ω)
    exact ((hasDerivAt_id ω).sub hc).congr_deriv (by dsimp [θ₂]; ring)
  have hG₂_ψ : ∀ ω ψ, HasDerivAt (fun y ↦ G₂ ω y) ((1 / Ω) * phaseH_IIDeriv (θ₂ ω ψ)) ψ := by
    intro ω ψ
    have hlin : HasDerivAt (fun y ↦ -y - ω * η - Ω * 2205) (-1) ψ := by
      simpa using ((hasDerivAt_id ψ).neg.sub_const (ω * η)).sub_const (Ω * 2205)
    have hc := ((hH_deriv (θ₂ ω ψ)).comp ψ hlin).const_mul (1 / Ω)
    exact ((hasDerivAt_const ψ ω).sub hc).congr_deriv (by dsimp [θ₂]; ring)
  let D₁₁ : ℝ → ℝ → ℝ := fun ω ψ ↦
    1 - (m₁₁ : ℝ) * (1 + (η / Ω) * phaseH_IIDeriv (θ₁ ω ψ)) -
      (m₁₂ : ℝ) * (1 + (η / Ω) * phaseH_IIDeriv (θ₂ ω ψ))
  let D₁₂ : ℝ → ℝ → ℝ := fun ω ψ ↦
    -(m₁₁ : ℝ) * (-(1 / Ω) * phaseH_IIDeriv (θ₁ ω ψ)) -
      (m₁₂ : ℝ) * ((1 / Ω) * phaseH_IIDeriv (θ₂ ω ψ))
  let D₂₁ : ℝ → ℝ → ℝ := fun ω ψ ↦
    -(m₂₁ : ℝ) * (1 + (η / Ω) * phaseH_IIDeriv (θ₁ ω ψ)) -
      (m₂₂ : ℝ) * (1 + (η / Ω) * phaseH_IIDeriv (θ₂ ω ψ))
  let D₂₂ : ℝ → ℝ → ℝ := fun ω ψ ↦
    1 - (m₂₁ : ℝ) * (-(1 / Ω) * phaseH_IIDeriv (θ₁ ω ψ)) -
      (m₂₂ : ℝ) * ((1 / Ω) * phaseH_IIDeriv (θ₂ ω ψ))
  have hηΩ : η / Ω = 2205 / 1000 := by norm_num [η, Ω, morrisLecarSetII_omega, morrisLecarSetII_eps]
  have h1Ω : 1 / Ω = 1000 / 455 := by norm_num [Ω, morrisLecarSetII_omega]
  have hη_le : η ≤ 5 / 4 := by norm_num [η, morrisLecarSetII_omega, morrisLecarSetII_eps]
  have castLe : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ (y : ℝ) := fun h ↦ Rat.cast_le.mpr h
  have hm11 : |(m₁₁ : ℝ)| ≤ 1 / 5 := by have h := castLe hm_bd.1; push_cast at h; exact h
  have hm12 : |(m₁₂ : ℝ)| ≤ 1 / 5 := by have h := castLe hm_bd.2.1; push_cast at h; exact h
  have hm21 : |(m₂₁ : ℝ)| ≤ 1 / 5 := by have h := castLe hm_bd.2.2.1; push_cast at h; exact h
  have hm22 : |(m₂₂ : ℝ)| ≤ 1 / 5 := by have h := castLe hm_bd.2.2.2; push_cast at h; exact h
  have hd1_var : ∀ ω ∈ Set.Icc ((ω₀ : ℝ) - 1 / 500) ((ω₀ : ℝ) + 1 / 500),
      ∀ ψ ∈ Set.Icc ((ψ₀ : ℝ) - 1 / 500) ((ψ₀ : ℝ) + 1 / 500),
      |phaseH_IIDeriv (θ₁ ω ψ) - (phaseH_IIDerivPolyQ c₁ s₁ : ℝ)| ≤ 2 / 100 := by
    intro ω hω ψ hψ
    have hev := phaseH_IIDeriv_eval_bound ht1
    have hmvt := phaseH_IIDeriv_sub_le (θ₁ ω ψ) (setIITheta1Q ω₀ ψ₀ : ℝ)
    have hθ_eq : θ₁ ω ψ - (setIITheta1Q ω₀ ψ₀ : ℝ) = (ψ - (ψ₀ : ℝ)) - η * (ω - (ω₀ : ℝ)) := by
      rw [setIITheta1Q_coe]; dsimp [θ₁, Ω, η]; ring
    have hθ_le : |θ₁ ω ψ - (setIITheta1Q ω₀ ψ₀ : ℝ)| ≤ 9 / 2000 := by
      rw [hθ_eq]
      have htri := abs_sub (ψ - (ψ₀ : ℝ)) (η * (ω - (ω₀ : ℝ)))
      rw [abs_mul, abs_of_pos (by
        norm_num [η, morrisLecarSetII_omega, morrisLecarSetII_eps] : 0 < η)] at htri
      have hψ' : |ψ - (ψ₀ : ℝ)| ≤ 1 / 500 := abs_le.mpr ⟨by linarith [hψ.1], by linarith [hψ.2]⟩
      have hω' : |ω - (ω₀ : ℝ)| ≤ 1 / 500 := abs_le.mpr ⟨by linarith [hω.1], by linarith [hω.2]⟩
      have hmul : η * |ω - (ω₀ : ℝ)| ≤ (5 / 4) * (1 / 500) :=
        mul_le_mul hη_le hω' (abs_nonneg _) (by norm_num)
      linarith
    have hmvt' : |phaseH_IIDeriv (θ₁ ω ψ) - phaseH_IIDeriv (setIITheta1Q ω₀ ψ₀ : ℝ)| ≤
        3 * (9 / 2000) := hmvt.trans (by gcongr)
    calc |phaseH_IIDeriv (θ₁ ω ψ) - (phaseH_IIDerivPolyQ c₁ s₁ : ℝ)|
        ≤ |phaseH_IIDeriv (θ₁ ω ψ) - phaseH_IIDeriv (setIITheta1Q ω₀ ψ₀ : ℝ)| +
          |phaseH_IIDeriv (setIITheta1Q ω₀ ψ₀ : ℝ) - (phaseH_IIDerivPolyQ c₁ s₁ : ℝ)| :=
          abs_sub_le _ _ _
      _ ≤ 3 * (9 / 2000) + 3 / 10 ^ 4 := add_le_add hmvt' hev
      _ ≤ 2 / 100 := by norm_num
  have hd2_var : ∀ ω ∈ Set.Icc ((ω₀ : ℝ) - 1 / 500) ((ω₀ : ℝ) + 1 / 500),
      ∀ ψ ∈ Set.Icc ((ψ₀ : ℝ) - 1 / 500) ((ψ₀ : ℝ) + 1 / 500),
      |phaseH_IIDeriv (θ₂ ω ψ) - (phaseH_IIDerivPolyQ c₂ s₂ : ℝ)| ≤ 2 / 100 := by
    intro ω hω ψ hψ
    have hev := phaseH_IIDeriv_eval_bound ht2
    have hmvt := phaseH_IIDeriv_sub_le (θ₂ ω ψ) (setIITheta2Q ω₀ ψ₀ : ℝ)
    have hθ_eq : θ₂ ω ψ - (setIITheta2Q ω₀ ψ₀ : ℝ) = -(ψ - (ψ₀ : ℝ)) - η * (ω - (ω₀ : ℝ)) := by
      rw [setIITheta2Q_coe]; dsimp [θ₂, Ω, η]; ring
    have hθ_le : |θ₂ ω ψ - (setIITheta2Q ω₀ ψ₀ : ℝ)| ≤ 9 / 2000 := by
      rw [hθ_eq]
      have htri := abs_sub (-(ψ - (ψ₀ : ℝ))) (η * (ω - (ω₀ : ℝ)))
      rw [abs_neg, abs_mul, abs_of_pos (by
        norm_num [η, morrisLecarSetII_omega, morrisLecarSetII_eps] : 0 < η)] at htri
      have hψ' : |ψ - (ψ₀ : ℝ)| ≤ 1 / 500 := abs_le.mpr ⟨by linarith [hψ.1], by linarith [hψ.2]⟩
      have hω' : |ω - (ω₀ : ℝ)| ≤ 1 / 500 := abs_le.mpr ⟨by linarith [hω.1], by linarith [hω.2]⟩
      have hmul : η * |ω - (ω₀ : ℝ)| ≤ (5 / 4) * (1 / 500) :=
        mul_le_mul hη_le hω' (abs_nonneg _) (by norm_num)
      linarith
    have hmvt' : |phaseH_IIDeriv (θ₂ ω ψ) - phaseH_IIDeriv (setIITheta2Q ω₀ ψ₀ : ℝ)| ≤
        3 * (9 / 2000) := hmvt.trans (by gcongr)
    calc |phaseH_IIDeriv (θ₂ ω ψ) - (phaseH_IIDerivPolyQ c₂ s₂ : ℝ)|
        ≤ |phaseH_IIDeriv (θ₂ ω ψ) - phaseH_IIDeriv (setIITheta2Q ω₀ ψ₀ : ℝ)| +
          |phaseH_IIDeriv (setIITheta2Q ω₀ ψ₀ : ℝ) - (phaseH_IIDerivPolyQ c₂ s₂ : ℝ)| :=
          abs_sub_le _ _ _
      _ ≤ 3 * (9 / 2000) + 3 / 10 ^ 4 := add_le_add hmvt' hev
      _ ≤ 2 / 100 := by norm_num
  have hmid_ω : ((ω₀ : ℝ) - 1 / 500 + ((ω₀ : ℝ) + 1 / 500)) / 2 = (ω₀ : ℝ) := by ring
  have hmid_ψ : ((ψ₀ : ℝ) - 1 / 500 + ((ψ₀ : ℝ) + 1 / 500)) / 2 = (ψ₀ : ℝ) := by ring
  have hr_eq : (((ω₀ : ℝ) + 1 / 500) - ((ω₀ : ℝ) - 1 / 500)) / 2 = 1 / 500 := by ring
  have hcG1 : |G₁ (ω₀ : ℝ) (ψ₀ : ℝ)| ≤ 1 / 1000 := by
    have hev := phaseH_II_eval_bound ht1
    have hq := castLe hg1_bd; push_cast at hq
    dsimp only [G₁, θ₁, Ω, η]; rw [← setIITheta1Q_coe ω₀ ψ₀]
    have h1Ω' : (1 / morrisLecarSetII.Ω : ℝ) = 1000 / 455 := by norm_num [morrisLecarSetII_omega]
    rw [h1Ω']
    have heq : (ω₀ : ℝ) - (1000 / 455) * phaseH_II (setIITheta1Q ω₀ ψ₀ : ℝ) =
        ((ω₀ : ℝ) - (1000 / 455) * (phaseH_IIPolyQ c₁ s₁ : ℝ)) -
          (1000 / 455) * (phaseH_II (setIITheta1Q ω₀ ψ₀ : ℝ) - (phaseH_IIPolyQ c₁ s₁ : ℝ)) := by
      ring
    rw [heq]
    have htri := abs_sub ((ω₀ : ℝ) - (1000 / 455) * (phaseH_IIPolyQ c₁ s₁ : ℝ))
      ((1000 / 455) * (phaseH_II (setIITheta1Q ω₀ ψ₀ : ℝ) - (phaseH_IIPolyQ c₁ s₁ : ℝ)))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1000 / 455)] at htri
    calc |(ω₀ : ℝ) - (1000 / 455) * (phaseH_IIPolyQ c₁ s₁ : ℝ) -
          (1000 / 455) * (phaseH_II (setIITheta1Q ω₀ ψ₀ : ℝ) - (phaseH_IIPolyQ c₁ s₁ : ℝ))|
        ≤ |(ω₀ : ℝ) - (1000 / 455) * (phaseH_IIPolyQ c₁ s₁ : ℝ)| +
          (1000 / 455) * |phaseH_II (setIITheta1Q ω₀ ψ₀ : ℝ) - (phaseH_IIPolyQ c₁ s₁ : ℝ)| := htri
      _ ≤ 1 / 10 ^ 4 + (1000 / 455) * (2 / 10 ^ 4) := by gcongr
      _ ≤ 1 / 1000 := by norm_num
  have hcG2 : |G₂ (ω₀ : ℝ) (ψ₀ : ℝ)| ≤ 1 / 1000 := by
    have hev := phaseH_II_eval_bound ht2
    have hq := castLe hg2_bd; push_cast at hq
    dsimp only [G₂, θ₂, Ω, η]; rw [← setIITheta2Q_coe ω₀ ψ₀]
    have h1Ω' : (1 / morrisLecarSetII.Ω : ℝ) = 1000 / 455 := by norm_num [morrisLecarSetII_omega]
    rw [h1Ω']
    have heq : (ω₀ : ℝ) - (1000 / 455) * phaseH_II (setIITheta2Q ω₀ ψ₀ : ℝ) =
        ((ω₀ : ℝ) - (1000 / 455) * (phaseH_IIPolyQ c₂ s₂ : ℝ)) -
          (1000 / 455) * (phaseH_II (setIITheta2Q ω₀ ψ₀ : ℝ) - (phaseH_IIPolyQ c₂ s₂ : ℝ)) := by
      ring
    rw [heq]
    have htri := abs_sub ((ω₀ : ℝ) - (1000 / 455) * (phaseH_IIPolyQ c₂ s₂ : ℝ))
      ((1000 / 455) * (phaseH_II (setIITheta2Q ω₀ ψ₀ : ℝ) - (phaseH_IIPolyQ c₂ s₂ : ℝ)))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1000 / 455)] at htri
    calc |(ω₀ : ℝ) - (1000 / 455) * (phaseH_IIPolyQ c₂ s₂ : ℝ) -
          (1000 / 455) * (phaseH_II (setIITheta2Q ω₀ ψ₀ : ℝ) - (phaseH_IIPolyQ c₂ s₂ : ℝ))|
        ≤ |(ω₀ : ℝ) - (1000 / 455) * (phaseH_IIPolyQ c₂ s₂ : ℝ)| +
          (1000 / 455) * |phaseH_II (setIITheta2Q ω₀ ψ₀ : ℝ) - (phaseH_IIPolyQ c₂ s₂ : ℝ)| := htri
      _ ≤ 1 / 10 ^ 4 + (1000 / 455) * (2 / 10 ^ 4) := by gcongr
      _ ≤ 1 / 1000 := by norm_num
  have hΦ₁_mid : |Φ₁ (ω₀ : ℝ) (ψ₀ : ℝ) - (ω₀ : ℝ)| ≤ (3 / 4) * (1 / 500) := by
    rw [show Φ₁ (ω₀ : ℝ) (ψ₀ : ℝ) - (ω₀ : ℝ) = -((m₁₁ : ℝ) * G₁ ω₀ ψ₀ + (m₁₂ : ℝ) * G₂ ω₀ ψ₀) by
      dsimp [Φ₁]; ring, abs_neg]
    have htri := abs_add_le ((m₁₁ : ℝ) * G₁ ω₀ ψ₀) ((m₁₂ : ℝ) * G₂ ω₀ ψ₀)
    rw [abs_mul, abs_mul] at htri
    have p1 : |(m₁₁ : ℝ)| * |G₁ ω₀ ψ₀| ≤ (1 / 5) * (1 / 1000) := by gcongr
    have p2 : |(m₁₂ : ℝ)| * |G₂ ω₀ ψ₀| ≤ (1 / 5) * (1 / 1000) := by gcongr
    linarith
  have hΦ₂_mid : |Φ₂ (ω₀ : ℝ) (ψ₀ : ℝ) - (ψ₀ : ℝ)| ≤ (3 / 4) * (1 / 500) := by
    rw [show Φ₂ (ω₀ : ℝ) (ψ₀ : ℝ) - (ψ₀ : ℝ) = -((m₂₁ : ℝ) * G₁ ω₀ ψ₀ + (m₂₂ : ℝ) * G₂ ω₀ ψ₀) by
      dsimp [Φ₂]; ring, abs_neg]
    have htri := abs_add_le ((m₂₁ : ℝ) * G₁ ω₀ ψ₀) ((m₂₂ : ℝ) * G₂ ω₀ ψ₀)
    rw [abs_mul, abs_mul] at htri
    have p1 : |(m₂₁ : ℝ)| * |G₁ ω₀ ψ₀| ≤ (1 / 5) * (1 / 1000) := by gcongr
    have p2 : |(m₂₂ : ℝ)| * |G₂ ω₀ ψ₀| ≤ (1 / 5) * (1 / 1000) := by gcongr
    linarith
  obtain ⟨ω, hω, ψ, hψ, hfix1, hfix2⟩ := exists_fixed_point_of_box_contraction
    Φ₁ Φ₂ D₁₁ D₁₂ D₂₁ D₂₂ ((ω₀ : ℝ) - 1 / 500) ((ω₀ : ℝ) + 1 / 500)
    ((ψ₀ : ℝ) - 1 / 500) ((ψ₀ : ℝ) + 1 / 500) (1 / 10) (1 / 10) (1 / 10) (1 / 10)
    (by linarith) (by ring)
    (fun ω hω ψ hψ ↦ ⟨((hasDerivAt_id ω).sub (((hG₁_ω ω ψ).const_mul _).add
        ((hG₂_ω ω ψ).const_mul _))).congr_deriv (by dsimp [D₁₁]; ring), by
      have heq : D₁₁ ω ψ =
          (1 - (m₁₁ : ℝ) * (1 + (2205 / 1000) * (phaseH_IIDerivPolyQ c₁ s₁ : ℝ)) -
            (m₁₂ : ℝ) * (1 + (2205 / 1000) * (phaseH_IIDerivPolyQ c₂ s₂ : ℝ))) -
          (m₁₁ : ℝ) * (2205 / 1000) *
            (phaseH_IIDeriv (θ₁ ω ψ) - (phaseH_IIDerivPolyQ c₁ s₁ : ℝ)) -
          (m₁₂ : ℝ) * (2205 / 1000) *
            (phaseH_IIDeriv (θ₂ ω ψ) - (phaseH_IIDerivPolyQ c₂ s₂ : ℝ)) := by
        dsimp [D₁₁]; rw [hηΩ]; ring
      rw [heq]
      have h0 : |1 - (m₁₁ : ℝ) * (1 + (2205 / 1000) * (phaseH_IIDerivPolyQ c₁ s₁ : ℝ)) -
          (m₁₂ : ℝ) * (1 + (2205 / 1000) * (phaseH_IIDerivPolyQ c₂ s₂ : ℝ))| ≤ 1 / 10 ^ 3 := by
        have h := castLe he00; push_cast at h; exact h
      have htri := abs_add_le
        ((1 - (m₁₁ : ℝ) * (1 + (2205 / 1000) * (phaseH_IIDerivPolyQ c₁ s₁ : ℝ)) -
          (m₁₂ : ℝ) * (1 + (2205 / 1000) * (phaseH_IIDerivPolyQ c₂ s₂ : ℝ))) -
          (m₁₁ : ℝ) * (2205 / 1000) * (phaseH_IIDeriv (θ₁ ω ψ) - (phaseH_IIDerivPolyQ c₁ s₁ : ℝ)))
        (-(m₁₂ : ℝ) * (2205 / 1000) * (phaseH_IIDeriv (θ₂ ω ψ) - (phaseH_IIDerivPolyQ c₂ s₂ : ℝ)))
      have htri2 := abs_sub
        (1 - (m₁₁ : ℝ) * (1 + (2205 / 1000) * (phaseH_IIDerivPolyQ c₁ s₁ : ℝ)) -
          (m₁₂ : ℝ) * (1 + (2205 / 1000) * (phaseH_IIDerivPolyQ c₂ s₂ : ℝ)))
        ((m₁₁ : ℝ) * (2205 / 1000) * (phaseH_IIDeriv (θ₁ ω ψ) - (phaseH_IIDerivPolyQ c₁ s₁ : ℝ)))
      have b1 : |(m₁₁ : ℝ) * (2205 / 1000) *
          (phaseH_IIDeriv (θ₁ ω ψ) - (phaseH_IIDerivPolyQ c₁ s₁ : ℝ))| ≤
          (1 / 5) * (2205 / 1000) * (2 / 100) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2205 / 1000)]
        have := hd1_var ω hω ψ hψ; gcongr
      have b2 : |-(m₁₂ : ℝ) * (2205 / 1000) *
          (phaseH_IIDeriv (θ₂ ω ψ) - (phaseH_IIDerivPolyQ c₂ s₂ : ℝ))| ≤
          (1 / 5) * (2205 / 1000) * (2 / 100) := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2205 / 1000)]
        have := hd2_var ω hω ψ hψ; gcongr
      have hsub_eq :
          (1 - (m₁₁ : ℝ) * (1 + (2205 / 1000) * (phaseH_IIDerivPolyQ c₁ s₁ : ℝ)) -
            (m₁₂ : ℝ) * (1 + (2205 / 1000) * (phaseH_IIDerivPolyQ c₂ s₂ : ℝ))) -
          (m₁₁ : ℝ) * (2205 / 1000) * (phaseH_IIDeriv (θ₁ ω ψ) - (phaseH_IIDerivPolyQ c₁ s₁ : ℝ)) -
          (m₁₂ : ℝ) * (2205 / 1000) * (phaseH_IIDeriv (θ₂ ω ψ) - (phaseH_IIDerivPolyQ c₂ s₂ : ℝ)) =
          ((1 - (m₁₁ : ℝ) * (1 + (2205 / 1000) * (phaseH_IIDerivPolyQ c₁ s₁ : ℝ)) -
            (m₁₂ : ℝ) * (1 + (2205 / 1000) * (phaseH_IIDerivPolyQ c₂ s₂ : ℝ))) -
          (m₁₁ : ℝ) * (2205 / 1000) * (phaseH_IIDeriv (θ₁ ω ψ) - (phaseH_IIDerivPolyQ c₁ s₁ : ℝ))) +
          (-(m₁₂ : ℝ) * (2205 / 1000) *
            (phaseH_IIDeriv (θ₂ ω ψ) - (phaseH_IIDerivPolyQ c₂ s₂ : ℝ))) := by ring
      rw [hsub_eq]; linarith⟩)
    (fun ω hω ψ hψ ↦ ⟨((hasDerivAt_const ψ ω).sub (((hG₁_ψ ω ψ).const_mul _).add
        ((hG₂_ψ ω ψ).const_mul _))).congr_deriv (by dsimp [D₁₂]; ring), by
      have heq : D₁₂ ω ψ =
          (-(m₁₁ : ℝ) * (-(1000 / 455) * (phaseH_IIDerivPolyQ c₁ s₁ : ℝ)) -
            (m₁₂ : ℝ) * ((1000 / 455) * (phaseH_IIDerivPolyQ c₂ s₂ : ℝ))) +
          ((m₁₁ : ℝ) * (1000 / 455) *
            (phaseH_IIDeriv (θ₁ ω ψ) - (phaseH_IIDerivPolyQ c₁ s₁ : ℝ)) -
          (m₁₂ : ℝ) * (1000 / 455) *
            (phaseH_IIDeriv (θ₂ ω ψ) - (phaseH_IIDerivPolyQ c₂ s₂ : ℝ))) := by
        dsimp [D₁₂]; rw [h1Ω]; ring
      rw [heq]
      have h0 : |-(m₁₁ : ℝ) * (-(1000 / 455) * (phaseH_IIDerivPolyQ c₁ s₁ : ℝ)) -
          (m₁₂ : ℝ) * ((1000 / 455) * (phaseH_IIDerivPolyQ c₂ s₂ : ℝ))| ≤ 1 / 10 ^ 3 := by
        have h := castLe he01; push_cast at h; exact h
      have htri := abs_add_le
        (-(m₁₁ : ℝ) * (-(1000 / 455) * (phaseH_IIDerivPolyQ c₁ s₁ : ℝ)) -
          (m₁₂ : ℝ) * ((1000 / 455) * (phaseH_IIDerivPolyQ c₂ s₂ : ℝ)))
        ((m₁₁ : ℝ) * (1000 / 455) * (phaseH_IIDeriv (θ₁ ω ψ) - (phaseH_IIDerivPolyQ c₁ s₁ : ℝ)) -
          (m₁₂ : ℝ) * (1000 / 455) * (phaseH_IIDeriv (θ₂ ω ψ) - (phaseH_IIDerivPolyQ c₂ s₂ : ℝ)))
      have htri2 := abs_sub
        ((m₁₁ : ℝ) * (1000 / 455) * (phaseH_IIDeriv (θ₁ ω ψ) - (phaseH_IIDerivPolyQ c₁ s₁ : ℝ)))
        ((m₁₂ : ℝ) * (1000 / 455) * (phaseH_IIDeriv (θ₂ ω ψ) - (phaseH_IIDerivPolyQ c₂ s₂ : ℝ)))
      have b1 : |(m₁₁ : ℝ) * (1000 / 455) *
          (phaseH_IIDeriv (θ₁ ω ψ) - (phaseH_IIDerivPolyQ c₁ s₁ : ℝ))| ≤
          (1 / 5) * (1000 / 455) * (2 / 100) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1000 / 455)]
        have := hd1_var ω hω ψ hψ; gcongr
      have b2 : |(m₁₂ : ℝ) * (1000 / 455) *
          (phaseH_IIDeriv (θ₂ ω ψ) - (phaseH_IIDerivPolyQ c₂ s₂ : ℝ))| ≤
          (1 / 5) * (1000 / 455) * (2 / 100) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1000 / 455)]
        have := hd2_var ω hω ψ hψ; gcongr
      linarith⟩)
    (fun ω hω ψ hψ ↦ ⟨((hasDerivAt_const ω ψ).sub (((hG₁_ω ω ψ).const_mul _).add
        ((hG₂_ω ω ψ).const_mul _))).congr_deriv (by dsimp [D₂₁]; ring), by
      have heq : D₂₁ ω ψ =
          (-(m₂₁ : ℝ) * (1 + (2205 / 1000) * (phaseH_IIDerivPolyQ c₁ s₁ : ℝ)) -
            (m₂₂ : ℝ) * (1 + (2205 / 1000) * (phaseH_IIDerivPolyQ c₂ s₂ : ℝ))) -
          ((m₂₁ : ℝ) * (2205 / 1000) *
            (phaseH_IIDeriv (θ₁ ω ψ) - (phaseH_IIDerivPolyQ c₁ s₁ : ℝ)) +
          (m₂₂ : ℝ) * (2205 / 1000) *
            (phaseH_IIDeriv (θ₂ ω ψ) - (phaseH_IIDerivPolyQ c₂ s₂ : ℝ))) := by
        dsimp [D₂₁]; rw [hηΩ]; ring
      rw [heq]
      have h0 : |-(m₂₁ : ℝ) * (1 + (2205 / 1000) * (phaseH_IIDerivPolyQ c₁ s₁ : ℝ)) -
          (m₂₂ : ℝ) * (1 + (2205 / 1000) * (phaseH_IIDerivPolyQ c₂ s₂ : ℝ))| ≤ 1 / 10 ^ 3 := by
        have h := castLe he10; push_cast at h; exact h
      have htri := abs_sub
        (-(m₂₁ : ℝ) * (1 + (2205 / 1000) * (phaseH_IIDerivPolyQ c₁ s₁ : ℝ)) -
          (m₂₂ : ℝ) * (1 + (2205 / 1000) * (phaseH_IIDerivPolyQ c₂ s₂ : ℝ)))
        ((m₂₁ : ℝ) * (2205 / 1000) * (phaseH_IIDeriv (θ₁ ω ψ) - (phaseH_IIDerivPolyQ c₁ s₁ : ℝ)) +
          (m₂₂ : ℝ) * (2205 / 1000) * (phaseH_IIDeriv (θ₂ ω ψ) - (phaseH_IIDerivPolyQ c₂ s₂ : ℝ)))
      have htri2 := abs_add_le
        ((m₂₁ : ℝ) * (2205 / 1000) * (phaseH_IIDeriv (θ₁ ω ψ) - (phaseH_IIDerivPolyQ c₁ s₁ : ℝ)))
        ((m₂₂ : ℝ) * (2205 / 1000) * (phaseH_IIDeriv (θ₂ ω ψ) - (phaseH_IIDerivPolyQ c₂ s₂ : ℝ)))
      have b1 : |(m₂₁ : ℝ) * (2205 / 1000) *
          (phaseH_IIDeriv (θ₁ ω ψ) - (phaseH_IIDerivPolyQ c₁ s₁ : ℝ))| ≤
          (1 / 5) * (2205 / 1000) * (2 / 100) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2205 / 1000)]
        have := hd1_var ω hω ψ hψ; gcongr
      have b2 : |(m₂₂ : ℝ) * (2205 / 1000) *
          (phaseH_IIDeriv (θ₂ ω ψ) - (phaseH_IIDerivPolyQ c₂ s₂ : ℝ))| ≤
          (1 / 5) * (2205 / 1000) * (2 / 100) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2205 / 1000)]
        have := hd2_var ω hω ψ hψ; gcongr
      linarith⟩)
    (fun ω hω ψ hψ ↦ ⟨((hasDerivAt_id ψ).sub (((hG₁_ψ ω ψ).const_mul _).add
        ((hG₂_ψ ω ψ).const_mul _))).congr_deriv (by dsimp [D₂₂]; ring), by
      have heq : D₂₂ ω ψ =
          (1 - (m₂₁ : ℝ) * (-(1000 / 455) * (phaseH_IIDerivPolyQ c₁ s₁ : ℝ)) -
            (m₂₂ : ℝ) * ((1000 / 455) * (phaseH_IIDerivPolyQ c₂ s₂ : ℝ))) +
          ((m₂₁ : ℝ) * (1000 / 455) *
            (phaseH_IIDeriv (θ₁ ω ψ) - (phaseH_IIDerivPolyQ c₁ s₁ : ℝ)) -
          (m₂₂ : ℝ) * (1000 / 455) *
            (phaseH_IIDeriv (θ₂ ω ψ) - (phaseH_IIDerivPolyQ c₂ s₂ : ℝ))) := by
        dsimp [D₂₂]; rw [h1Ω]; ring
      rw [heq]
      have h0 : |1 - (m₂₁ : ℝ) * (-(1000 / 455) * (phaseH_IIDerivPolyQ c₁ s₁ : ℝ)) -
          (m₂₂ : ℝ) * ((1000 / 455) * (phaseH_IIDerivPolyQ c₂ s₂ : ℝ))| ≤ 1 / 10 ^ 3 := by
        have h := castLe he11; push_cast at h; exact h
      have htri := abs_add_le
        (1 - (m₂₁ : ℝ) * (-(1000 / 455) * (phaseH_IIDerivPolyQ c₁ s₁ : ℝ)) -
          (m₂₂ : ℝ) * ((1000 / 455) * (phaseH_IIDerivPolyQ c₂ s₂ : ℝ)))
        ((m₂₁ : ℝ) * (1000 / 455) * (phaseH_IIDeriv (θ₁ ω ψ) - (phaseH_IIDerivPolyQ c₁ s₁ : ℝ)) -
          (m₂₂ : ℝ) * (1000 / 455) * (phaseH_IIDeriv (θ₂ ω ψ) - (phaseH_IIDerivPolyQ c₂ s₂ : ℝ)))
      have htri2 := abs_sub
        ((m₂₁ : ℝ) * (1000 / 455) * (phaseH_IIDeriv (θ₁ ω ψ) - (phaseH_IIDerivPolyQ c₁ s₁ : ℝ)))
        ((m₂₂ : ℝ) * (1000 / 455) * (phaseH_IIDeriv (θ₂ ω ψ) - (phaseH_IIDerivPolyQ c₂ s₂ : ℝ)))
      have b1 : |(m₂₁ : ℝ) * (1000 / 455) *
          (phaseH_IIDeriv (θ₁ ω ψ) - (phaseH_IIDerivPolyQ c₁ s₁ : ℝ))| ≤
          (1 / 5) * (1000 / 455) * (2 / 100) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1000 / 455)]
        have := hd1_var ω hω ψ hψ; gcongr
      have b2 : |(m₂₂ : ℝ) * (1000 / 455) *
          (phaseH_IIDeriv (θ₂ ω ψ) - (phaseH_IIDerivPolyQ c₂ s₂ : ℝ))| ≤
          (1 / 5) * (1000 / 455) * (2 / 100) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1000 / 455)]
        have := hd2_var ω hω ψ hψ; gcongr
      linarith⟩)
    (by norm_num) (by norm_num)
    (by simpa [hmid_ω, hmid_ψ, hr_eq] using hΦ₁_mid)
    (by simpa [hmid_ω, hmid_ψ, hr_eq] using hΦ₂_mid)
  have hM1 : (m₁₁ : ℝ) * G₁ ω ψ + (m₁₂ : ℝ) * G₂ ω ψ = 0 := by dsimp [Φ₁] at hfix1; linarith
  have hM2 : (m₂₁ : ℝ) * G₁ ω ψ + (m₂₂ : ℝ) * G₂ ω ψ = 0 := by dsimp [Φ₂] at hfix2; linarith
  have hdetR : (m₁₁ : ℝ) * m₂₂ - m₁₂ * m₂₁ ≠ 0 := by exact_mod_cast hdet
  have hG1 : G₁ ω ψ = 0 := by
    have hnum : ((m₁₁ : ℝ) * m₂₂ - m₁₂ * m₂₁) * G₁ ω ψ = 0 := by
      linear_combination (m₂₂ : ℝ) * hM1 - (m₁₂ : ℝ) * hM2
    exact (mul_eq_zero.mp hnum).resolve_left hdetR
  have hG2 : G₂ ω ψ = 0 := by
    have hnum : ((m₁₁ : ℝ) * m₂₂ - m₁₂ * m₂₁) * G₂ ω ψ = 0 := by
      linear_combination -(m₂₁ : ℝ) * hM1 + (m₁₁ : ℝ) * hM2
    exact (mul_eq_zero.mp hnum).resolve_left hdetR
  refine ⟨ω, hω, ψ, hψ, ?_⟩
  rw [isMLLockedState_iff]
  exact ⟨sub_eq_zero.mp hG1, sub_eq_zero.mp hG2⟩

private theorem outOfPhase_unstable_of_slopes_neg_prod
    (ω ψ d₁ d₂ : ℝ) (hd₁ : |deriv phaseH_II (ψ - ω * (morrisLecarSetII.ε *
        morrisLecarSetII.Ω * 2205) - morrisLecarSetII.Ω * 2205) - d₁| ≤ 1 / 10)
    (hd₂ : |deriv phaseH_II (-ψ - ω * (morrisLecarSetII.ε *
        morrisLecarSetII.Ω * 2205) - morrisLecarSetII.Ω * 2205) - d₂| ≤ 1 / 10)
    (hcrit : ∀ u v : ℝ, |u - d₁| ≤ 1 / 10 → |v - d₂| ≤ 1 / 10 →
      (1000 / 455) * (u + v) + 2 * ((1 / 1000) * (455 / 1000) * 2205) *
        ((1000 / 455) * u) * ((1000 / 455) * v) < 0) :
    let η := morrisLecarSetII.ε * morrisLecarSetII.Ω * 2205
    (∃ x : ℝ, 0 < x ∧ charQuasipoly
      (couplingSlopeA morrisLecarSetII.Ω η 2205 phaseH_II ω ψ)
      (couplingSlopeB morrisLecarSetII.Ω η 2205 phaseH_II ω ψ) η (x : ℂ) = 0) ∧
    (∃ x : ℝ, 0 < x ∧ charQuasipoly
      (couplingSlopeA morrisLecarSetII.Ω η 2205 phaseH_II ω (2 * Real.pi - ψ))
      (couplingSlopeB morrisLecarSetII.Ω η 2205 phaseH_II ω (2 * Real.pi - ψ)) η (x : ℂ) = 0) := by
  intro η
  have hdiff : Differentiable ℝ phaseH_II :=
    (contDiff_phaseH_II (n := ⊤)).differentiable (by decide)
  have ha : couplingSlopeA morrisLecarSetII.Ω η 2205 phaseH_II ω ψ =
      (1000 / 455) * deriv phaseH_II (ψ - ω * η - morrisLecarSetII.Ω * 2205) := by
    rw [couplingSlopeA_eq_of_hasDerivAt (hdiff _).hasDerivAt]
    have h1Ω : (1 / morrisLecarSetII.Ω : ℝ) = 1000 / 455 := by norm_num [morrisLecarSetII_omega]
    rw [h1Ω]
  have hb : couplingSlopeB morrisLecarSetII.Ω η 2205 phaseH_II ω ψ =
      (1000 / 455) * deriv phaseH_II (-ψ - ω * η - morrisLecarSetII.Ω * 2205) := by
    rw [couplingSlopeB_eq_of_hasDerivAt (hdiff _).hasDerivAt]
    have h1Ω : (1 / morrisLecarSetII.Ω : ℝ) = 1000 / 455 := by norm_num [morrisLecarSetII_omega]
    rw [h1Ω]
  have hη_eq : η = (1 / 1000) * (455 / 1000) * 2205 := by
    norm_num [η, morrisLecarSetII_omega, morrisLecarSetII_eps]
  have hη_pos : 0 < η := by rw [hη_eq]; norm_num
  have hneg : couplingSlopeA morrisLecarSetII.Ω η 2205 phaseH_II ω ψ +
      couplingSlopeB morrisLecarSetII.Ω η 2205 phaseH_II ω ψ +
      2 * η * couplingSlopeA morrisLecarSetII.Ω η 2205 phaseH_II ω ψ *
        couplingSlopeB morrisLecarSetII.Ω η 2205 phaseH_II ω ψ < 0 := by
    have hcrit0 := hcrit _ _ hd₁ hd₂
    rw [ha, hb]
    simp only [η, morrisLecarSetII_omega, morrisLecarSetII_eps] at hcrit0 ⊢
    linarith
  have hneg' : couplingSlopeB morrisLecarSetII.Ω η 2205 phaseH_II ω ψ +
      couplingSlopeA morrisLecarSetII.Ω η 2205 phaseH_II ω ψ +
      2 * η * couplingSlopeB morrisLecarSetII.Ω η 2205 phaseH_II ω ψ *
        couplingSlopeA morrisLecarSetII.Ω η 2205 phaseH_II ω ψ < 0 := by
    linarith [show couplingSlopeB morrisLecarSetII.Ω η 2205 phaseH_II ω ψ +
        couplingSlopeA morrisLecarSetII.Ω η 2205 phaseH_II ω ψ +
        2 * η * couplingSlopeB morrisLecarSetII.Ω η 2205 phaseH_II ω ψ *
          couplingSlopeA morrisLecarSetII.Ω η 2205 phaseH_II ω ψ =
        couplingSlopeA morrisLecarSetII.Ω η 2205 phaseH_II ω ψ +
        couplingSlopeB morrisLecarSetII.Ω η 2205 phaseH_II ω ψ +
        2 * η * couplingSlopeA morrisLecarSetII.Ω η 2205 phaseH_II ω ψ *
          couplingSlopeB morrisLecarSetII.Ω η 2205 phaseH_II ω ψ by ring]
  have hsym := remark_3_1_pair_symmetry_of_periodic (Ω := morrisLecarSetII.Ω)
    (η := η) (τ := 2205) (ω := ω) (ψ := ψ) periodic_phaseH_II
  refine ⟨?_, ?_⟩
  · exact (section_3_exists_pos_real_root_iff hη_pos).mpr (Or.inr hneg)
  · rw [hsym.1, hsym.2.1]
    exact (section_3_exists_pos_real_root_iff hη_pos).mpr (Or.inr hneg')

private theorem deriv_outOfPhase_box_bound
    (ω₀ ψ₀ d₁ d₂ c₁ s₁ c₂ s₂ : ℚ) (m₁ : ℤ) (r₁ : Fin 4) (δ₁ : ℚ)
    (m₂ : ℤ) (r₂ : Fin 4) (δ₂ : ℚ)
    (ht1 : TrigBoxQ (setIITheta1Q ω₀ ψ₀) m₁ r₁ δ₁ c₁ s₁)
    (ht2 : TrigBoxQ (setIITheta2Q ω₀ ψ₀) m₂ r₂ δ₂ c₂ s₂)
    (hp1 : |phaseH_IIDerivPolyQ c₁ s₁ - d₁| ≤ 1 / 1000)
    (hp2 : |phaseH_IIDerivPolyQ c₂ s₂ - d₂| ≤ 1 / 1000)
    {ω ψ : ℝ} (hω : ω ∈ Set.Icc ((ω₀ : ℝ) - 1 / 500) ((ω₀ : ℝ) + 1 / 500))
    (hψ : ψ ∈ Set.Icc ((ψ₀ : ℝ) - 1 / 500) ((ψ₀ : ℝ) + 1 / 500)) :
    |deriv phaseH_II (ψ - ω * (morrisLecarSetII.ε * morrisLecarSetII.Ω * 2205) -
      morrisLecarSetII.Ω * 2205) - (d₁ : ℝ)| ≤ 1 / 10 ∧
    |deriv phaseH_II (-ψ - ω * (morrisLecarSetII.ε * morrisLecarSetII.Ω * 2205) -
      morrisLecarSetII.Ω * 2205) - (d₂ : ℝ)| ≤ 1 / 10 := by
  rw [deriv_phaseH_II_eq, deriv_phaseH_II_eq]
  have e1 := phaseH_IIDeriv_eval_bound ht1
  have e2 := phaseH_IIDeriv_eval_bound ht2
  have p1 : |(phaseH_IIDerivPolyQ c₁ s₁ : ℝ) - (d₁ : ℝ)| ≤ 1 / 1000 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hp1; push_cast at h; exact h
  have p2 : |(phaseH_IIDerivPolyQ c₂ s₂ : ℝ) - (d₂ : ℝ)| ≤ 1 / 1000 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hp2; push_cast at h; exact h
  have hωd : |ω - (ω₀ : ℝ)| ≤ 1 / 500 := abs_le.mpr ⟨by linarith [hω.1], by linarith [hω.2]⟩
  have hψd : |ψ - (ψ₀ : ℝ)| ≤ 1 / 500 := abs_le.mpr ⟨by linarith [hψ.1], by linarith [hψ.2]⟩
  have hη_pos : 0 < morrisLecarSetII.ε * morrisLecarSetII.Ω * 2205 := by
    norm_num [morrisLecarSetII_omega, morrisLecarSetII_eps]
  have hη_le : morrisLecarSetII.ε * morrisLecarSetII.Ω * 2205 ≤ 5 / 4 := by
    norm_num [morrisLecarSetII_omega, morrisLecarSetII_eps]
  have m1 := phaseH_IIDeriv_sub_le
    (ψ - ω * (morrisLecarSetII.ε * morrisLecarSetII.Ω * 2205) - morrisLecarSetII.Ω * 2205)
    (setIITheta1Q ω₀ ψ₀ : ℝ)
  have m2 := phaseH_IIDeriv_sub_le
    (-ψ - ω * (morrisLecarSetII.ε * morrisLecarSetII.Ω * 2205) - morrisLecarSetII.Ω * 2205)
    (setIITheta2Q ω₀ ψ₀ : ℝ)
  have d1_le : |(ψ - ω * (morrisLecarSetII.ε * morrisLecarSetII.Ω * 2205) -
      morrisLecarSetII.Ω * 2205) - (setIITheta1Q ω₀ ψ₀ : ℝ)| ≤ 9 / 2000 := by
    rw [setIITheta1Q_coe ω₀ ψ₀, show (ψ - ω * (morrisLecarSetII.ε * morrisLecarSetII.Ω * 2205) -
        morrisLecarSetII.Ω * 2205) - ((ψ₀ : ℝ) - (ω₀ : ℝ) * (morrisLecarSetII.ε *
        morrisLecarSetII.Ω * 2205) - morrisLecarSetII.Ω * 2205) =
        (ψ - (ψ₀ : ℝ)) - (morrisLecarSetII.ε * morrisLecarSetII.Ω * 2205) * (ω - (ω₀ : ℝ)) by
      ring]
    have htri := abs_sub (ψ - (ψ₀ : ℝ))
      ((morrisLecarSetII.ε * morrisLecarSetII.Ω * 2205) * (ω - (ω₀ : ℝ)))
    rw [abs_mul, abs_of_pos hη_pos] at htri
    nlinarith
  have d2_le : |(-ψ - ω * (morrisLecarSetII.ε * morrisLecarSetII.Ω * 2205) -
      morrisLecarSetII.Ω * 2205) - (setIITheta2Q ω₀ ψ₀ : ℝ)| ≤ 9 / 2000 := by
    rw [setIITheta2Q_coe ω₀ ψ₀, show (-ψ - ω * (morrisLecarSetII.ε * morrisLecarSetII.Ω * 2205) -
        morrisLecarSetII.Ω * 2205) - (-(ψ₀ : ℝ) - (ω₀ : ℝ) * (morrisLecarSetII.ε *
        morrisLecarSetII.Ω * 2205) - morrisLecarSetII.Ω * 2205) =
        -(ψ - (ψ₀ : ℝ)) - (morrisLecarSetII.ε * morrisLecarSetII.Ω * 2205) * (ω - (ω₀ : ℝ)) by
      ring]
    have htri := abs_sub (-(ψ - (ψ₀ : ℝ)))
      ((morrisLecarSetII.ε * morrisLecarSetII.Ω * 2205) * (ω - (ω₀ : ℝ)))
    rw [abs_neg, abs_mul, abs_of_pos hη_pos] at htri
    nlinarith
  have t1a := abs_sub_le
    (phaseH_IIDeriv (ψ - ω * (morrisLecarSetII.ε * morrisLecarSetII.Ω * 2205) -
      morrisLecarSetII.Ω * 2205))
    (phaseH_IIDeriv (setIITheta1Q ω₀ ψ₀ : ℝ)) (d₁ : ℝ)
  have t1b := abs_sub_le (phaseH_IIDeriv (setIITheta1Q ω₀ ψ₀ : ℝ))
    (phaseH_IIDerivPolyQ c₁ s₁ : ℝ) (d₁ : ℝ)
  have t2a := abs_sub_le
    (phaseH_IIDeriv (-ψ - ω * (morrisLecarSetII.ε * morrisLecarSetII.Ω * 2205) -
      morrisLecarSetII.Ω * 2205))
    (phaseH_IIDeriv (setIITheta2Q ω₀ ψ₀ : ℝ)) (d₂ : ℝ)
  have t2b := abs_sub_le (phaseH_IIDeriv (setIITheta2Q ω₀ ψ₀ : ℝ))
    (phaseH_IIDerivPolyQ c₂ s₂ : ℝ) (d₂ : ℝ)
  exact ⟨by linarith, by linarith⟩

/-- For Morris--Lecar Parameter Set II ($\Omega = 0.455$, $\varepsilon = 0.001$) at delay
$\tau = 2205$, there exist four distinct out-of-phase phase-locked solutions
$(\omega_1^*, \psi_1^*)$, $(\omega_1^*, 2\pi - \psi_1^*)$, $(\omega_2^*, \psi_2^*)$, and
$(\omega_2^*, 2\pi - \psi_2^*)$ with $\psi_1^*, \psi_2^* \in (0, \pi)$,
$\omega_1^* \in (0.139, 0.144)$, $\psi_1^* \in (1.857, 1.862)$,
$\omega_2^* \in (3.284, 3.289)$, and $\psi_2^* \in (2.137, 2.142)$, and all four solutions
are spectrally unstable with a strictly positive real characteristic root. -/
theorem setII_tau2205_outOfPhase_solutions :
    let η := morrisLecarSetII.ε * morrisLecarSetII.Ω * 2205
    ∃ ω₁ ψ₁ ω₂ ψ₂ : ℝ,
      ψ₁ ∈ Set.Ioo 0 Real.pi ∧ ψ₂ ∈ Set.Ioo 0 Real.pi ∧
      (2 * Real.pi - ψ₁) ∈ Set.Ioo Real.pi (2 * Real.pi) ∧
      (2 * Real.pi - ψ₂) ∈ Set.Ioo Real.pi (2 * Real.pi) ∧
      ω₁ ∈ Set.Icc (139 / 1000 : ℝ) (144 / 1000) ∧
      ψ₁ ∈ Set.Icc (1857 / 1000 : ℝ) (1862 / 1000) ∧
      ω₂ ∈ Set.Icc (3284 / 1000 : ℝ) (3289 / 1000) ∧
      ψ₂ ∈ Set.Icc (2137 / 1000 : ℝ) (2142 / 1000) ∧
      ψ₁ < ψ₂ ∧
      IsMLLockedState morrisLecarSetII 2205 phaseH_II ω₁ ψ₁ ∧
      IsMLLockedState morrisLecarSetII 2205 phaseH_II ω₁ (2 * Real.pi - ψ₁) ∧
      IsMLLockedState morrisLecarSetII 2205 phaseH_II ω₂ ψ₂ ∧
      IsMLLockedState morrisLecarSetII 2205 phaseH_II ω₂ (2 * Real.pi - ψ₂) ∧
      (∃ x : ℝ, 0 < x ∧ charQuasipoly
        (couplingSlopeA morrisLecarSetII.Ω η 2205 phaseH_II ω₁ ψ₁)
        (couplingSlopeB morrisLecarSetII.Ω η 2205 phaseH_II ω₁ ψ₁) η (x : ℂ) = 0) ∧
      (∃ x : ℝ, 0 < x ∧ charQuasipoly
        (couplingSlopeA morrisLecarSetII.Ω η 2205 phaseH_II ω₁ (2 * Real.pi - ψ₁))
        (couplingSlopeB morrisLecarSetII.Ω η 2205 phaseH_II ω₁ (2 * Real.pi - ψ₁)) η
        (x : ℂ) = 0) ∧
      (∃ x : ℝ, 0 < x ∧ charQuasipoly
        (couplingSlopeA morrisLecarSetII.Ω η 2205 phaseH_II ω₂ ψ₂)
        (couplingSlopeB morrisLecarSetII.Ω η 2205 phaseH_II ω₂ ψ₂) η (x : ℂ) = 0) ∧
      (∃ x : ℝ, 0 < x ∧ charQuasipoly
        (couplingSlopeA morrisLecarSetII.Ω η 2205 phaseH_II ω₂ (2 * Real.pi - ψ₂))
        (couplingSlopeB morrisLecarSetII.Ω η 2205 phaseH_II ω₂ (2 * Real.pi - ψ₂)) η
        (x : ℂ) = 0) := by
  have ht1_b1 : TrigBoxQ (setIITheta1Q (70623 / 500000) (1859957 / 1000000))
      (-160) 2 (6113049 / 10000000) (-818899 / 1000000) (-35871 / 62500) := by
    norm_num [trigBoxQ_iff, setIITheta1Q, reducedCosPolyQ_apply, reducedSinPolyQ_apply,
      abs_neg, abs_of_pos]
  have ht2_b1 : TrigBoxQ (setIITheta2Q (70623 / 500000) (1859957 / 1000000))
      (-160) 0 (82459 / 2500000) (31233 / 31250) (16489 / 500000) := by
    norm_num [trigBoxQ_iff, setIITheta2Q, reducedCosPolyQ_apply, reducedSinPolyQ_apply,
      abs_neg, abs_of_pos]
  obtain ⟨ω₁, hω₁_box, ψ₁, hψ₁_box, hlock₁⟩ := setII_outOfPhase_branch_exists
    (70623 / 500000) (1859957 / 1000000)
    (-15287 / 100000) (7523 / 50000) (19941 / 100000) (10491 / 100000)
    (-160) 2 (6113049 / 10000000) (-818899 / 1000000) (-35871 / 62500)
    (-160) 0 (82459 / 2500000) (31233 / 31250) (16489 / 500000)
    (by norm_num [abs_neg, abs_of_pos]) (by norm_num) ht1_b1 ht2_b1
    (by norm_num [phaseH_IIPolyQ, fourHarmonicPolyQ_apply, abs_neg, abs_of_pos])
    (by norm_num [phaseH_IIPolyQ, fourHarmonicPolyQ_apply, abs_neg, abs_of_pos])
    (by norm_num [phaseH_IIDerivPolyQ, fourHarmonicDerivPolyQ_apply, abs_neg, abs_of_pos])
    (by norm_num [phaseH_IIDerivPolyQ, fourHarmonicDerivPolyQ_apply, abs_neg, abs_of_pos])
    (by norm_num [phaseH_IIDerivPolyQ, fourHarmonicDerivPolyQ_apply, abs_neg, abs_of_pos])
    (by norm_num [phaseH_IIDerivPolyQ, fourHarmonicDerivPolyQ_apply, abs_neg, abs_of_pos])
  have ht1_b2 : TrigBoxQ (setIITheta1Q (3286269 / 1000000) (213981 / 100000))
      (-160) 1 (-6933687 / 10000000) (159783 / 250000) (96137 / 125000) := by
    norm_num [trigBoxQ_iff, setIITheta1Q, reducedCosPolyQ_apply, reducedSinPolyQ_apply,
      abs_neg, abs_of_pos]
  have ht2_b2 : TrigBoxQ (setIITheta2Q (3286269 / 1000000) (213981 / 100000))
      (-161) 2 (-2605997 / 10000000) (-241559 / 250000) (12883 / 50000) := by
    norm_num [trigBoxQ_iff, setIITheta2Q, reducedCosPolyQ_apply, reducedSinPolyQ_apply,
      abs_neg, abs_of_pos]
  obtain ⟨ω₂, hω₂_box, ψ₂, hψ₂_box, hlock₂⟩ := setII_outOfPhase_branch_exists
    (3286269 / 1000000) (213981 / 100000)
    (13983 / 100000) (-14601 / 100000) (-9957 / 100000) (-117 / 625)
    (-160) 1 (-6933687 / 10000000) (159783 / 250000) (96137 / 125000)
    (-161) 2 (-2605997 / 10000000) (-241559 / 250000) (12883 / 50000)
    (by norm_num [abs_neg, abs_of_pos]) (by norm_num) ht1_b2 ht2_b2
    (by norm_num [phaseH_IIPolyQ, fourHarmonicPolyQ_apply, abs_neg, abs_of_pos])
    (by norm_num [phaseH_IIPolyQ, fourHarmonicPolyQ_apply, abs_neg, abs_of_pos])
    (by norm_num [phaseH_IIDerivPolyQ, fourHarmonicDerivPolyQ_apply, abs_neg, abs_of_pos])
    (by norm_num [phaseH_IIDerivPolyQ, fourHarmonicDerivPolyQ_apply, abs_neg, abs_of_pos])
    (by norm_num [phaseH_IIDerivPolyQ, fourHarmonicDerivPolyQ_apply, abs_neg, abs_of_pos])
    (by norm_num [phaseH_IIDerivPolyQ, fourHarmonicDerivPolyQ_apply, abs_neg, abs_of_pos])
  have hpi_gt := Real.pi_gt_d4
  have hω₁ : ω₁ ∈ Set.Icc (139 / 1000 : ℝ) (144 / 1000) :=
    ⟨by linarith [hω₁_box.1], by linarith [hω₁_box.2]⟩
  have hψ₁ : ψ₁ ∈ Set.Icc (1857 / 1000 : ℝ) (1862 / 1000) :=
    ⟨by linarith [hψ₁_box.1], by linarith [hψ₁_box.2]⟩
  have hω₂ : ω₂ ∈ Set.Icc (3284 / 1000 : ℝ) (3289 / 1000) :=
    ⟨by linarith [hω₂_box.1], by linarith [hω₂_box.2]⟩
  have hψ₂ : ψ₂ ∈ Set.Icc (2137 / 1000 : ℝ) (2142 / 1000) :=
    ⟨by linarith [hψ₂_box.1], by linarith [hψ₂_box.2]⟩
  have hlock₃ : IsMLLockedState morrisLecarSetII 2205 phaseH_II ω₁ (2 * Real.pi - ψ₁) :=
    (isMLLockedState_two_pi_sub morrisLecarSetII 2205 periodic_phaseH_II ω₁ ψ₁).mpr hlock₁
  have hlock₄ : IsMLLockedState morrisLecarSetII 2205 phaseH_II ω₂ (2 * Real.pi - ψ₂) :=
    (isMLLockedState_two_pi_sub morrisLecarSetII 2205 periodic_phaseH_II ω₂ ψ₂).mpr hlock₂
  have hd_box1 := deriv_outOfPhase_box_bound (70623 / 500000) (1859957 / 1000000)
    (-1487 / 1000) (1511 / 1000) (-818899 / 1000000) (-35871 / 62500)
    (31233 / 31250) (16489 / 500000) (-160) 2 (6113049 / 10000000) (-160) 0 (82459 / 2500000)
    ht1_b1 ht2_b1
    (by norm_num [phaseH_IIDerivPolyQ, fourHarmonicDerivPolyQ_apply, abs_neg, abs_of_pos])
    (by norm_num [phaseH_IIDerivPolyQ, fourHarmonicDerivPolyQ_apply, abs_neg, abs_of_pos])
    hω₁_box hψ₁_box
  have hd_box2 := deriv_outOfPhase_box_bound (3286269 / 1000000) (213981 / 100000)
    (1632 / 1000) (-1563 / 1000) (159783 / 250000) (96137 / 125000)
    (-241559 / 250000) (12883 / 50000) (-160) 1 (-6933687 / 10000000) (-161) 2 (-2605997 / 10000000)
    ht1_b2 ht2_b2
    (by norm_num [phaseH_IIDerivPolyQ, fourHarmonicDerivPolyQ_apply, abs_neg, abs_of_pos])
    (by norm_num [phaseH_IIDerivPolyQ, fourHarmonicDerivPolyQ_apply, abs_neg, abs_of_pos])
    hω₂_box hψ₂_box
  push_cast at hd_box1 hd_box2
  obtain ⟨hu1, hu3⟩ := outOfPhase_unstable_of_slopes_neg_prod ω₁ ψ₁ (-1487 / 1000) (1511 / 1000)
    hd_box1.1 hd_box1.2 (fun u v hu hv ↦ by
      rcases abs_le.mp hu with ⟨hu_lo, hu_hi⟩
      rcases abs_le.mp hv with ⟨hv_lo, hv_hi⟩
      nlinarith)
  obtain ⟨hu2, hu4⟩ := outOfPhase_unstable_of_slopes_neg_prod ω₂ ψ₂ (1632 / 1000) (-1563 / 1000)
    hd_box2.1 hd_box2.2 (fun u v hu hv ↦ by
      rcases abs_le.mp hu with ⟨hu_lo, hu_hi⟩
      rcases abs_le.mp hv with ⟨hv_lo, hv_hi⟩
      nlinarith)
  exact ⟨ω₁, ψ₁, ω₂, ψ₂, ⟨by linarith [hψ₁.1], by linarith [hψ₁.2]⟩,
    ⟨by linarith [hψ₂.1], by linarith [hψ₂.2]⟩, ⟨by linarith [hψ₁.2], by linarith [hψ₁.1]⟩,
    ⟨by linarith [hψ₂.2], by linarith [hψ₂.1]⟩, hω₁, hψ₁, hω₂, hψ₂, by linarith [hψ₁.2, hψ₂.1],
    hlock₁, hlock₃, hlock₂, hlock₄, hu1, hu3, hu2, hu4⟩

/-- Refutation of the printed frequency deviation $\omega_2^* = 0.14125$ on the second
out-of-phase branch: for Morris--Lecar Parameter Set II at $\tau = 2205$ and $\psi_2^* = 2.13981$,
the pair $(\omega, \psi) = (0.14125, 2.13981)$ fails to satisfy the out-of-phase phase-locking
system `IsMLLockedState morrisLecarSetII 2205 phaseH_II (14125 / 100000) (213981 / 100000)`. -/
theorem setII_outOfPhase_printed_omega2_not_root :
    ¬ IsMLLockedState morrisLecarSetII 2205 phaseH_II (14125 / 100000) (213981 / 100000) := by
  rw [isMLLockedState_iff]
  rintro ⟨h1, _⟩
  have htrig : TrigBoxQ (setIITheta1Q (14125 / 100000) (213981 / 100000))
      (-160) 3 (-849553 / 1250000) (-125703 / 200000) (-194449 / 250000) := by
    norm_num [trigBoxQ_iff, setIITheta1Q, reducedCosPolyQ_apply, reducedSinPolyQ_apply,
      abs_neg, abs_of_pos]
  have hev := phaseH_II_eval_bound htrig
  have hpoly : (phaseH_IIPolyQ (-125703 / 200000) (-194449 / 250000) : ℝ) ≤ -3 / 10 := by
    have h : phaseH_IIPolyQ (-125703 / 200000) (-194449 / 250000) ≤ -3 / 10 := by
      norm_num [phaseH_IIPolyQ, fourHarmonicPolyQ_apply]
    have h' := (Rat.cast_le (K := ℝ)).mpr h; push_cast at h'; exact h'
  rw [setIITheta1Q_coe] at hev
  have hΩ : (1 / morrisLecarSetII.Ω : ℝ) = 1000 / 455 := by norm_num [morrisLecarSetII_omega]
  rw [hΩ] at h1
  linarith [(abs_le.mp hev).2]

private theorem abs_phaseH_II_le_three (ϕ : ℝ) : |phaseH_II ϕ| ≤ 3 := by
  rw [phaseH_II_apply, fourHarmonicH_apply]
  have htri : |6271561 / 10000000 + (-5209326 / 10000000) * Real.cos ϕ +
      (-8538575 / 100000000) * Real.cos (2 * ϕ) + (-5648281 / 1000000000) * Real.cos (3 * ϕ) +
      (-2642404 / 10000000000) * Real.cos (4 * ϕ) + (1595618 / 1000000) * Real.sin ϕ +
      (-4727176 / 100000000) * Real.sin (2 * ϕ) + (-301241 / 100000000) * Real.sin (3 * ϕ) +
      (-2760313 / 1000000000) * Real.sin (4 * ϕ)| ≤
      |6271561 / 10000000| +
      (|(-5209326 / 10000000) * Real.cos ϕ| + |(-8538575 / 100000000) * Real.cos (2 * ϕ)| +
        |(-5648281 / 1000000000) * Real.cos (3 * ϕ)| +
        |(-2642404 / 10000000000) * Real.cos (4 * ϕ)| +
        |(1595618 / 1000000) * Real.sin ϕ| + |(-4727176 / 100000000) * Real.sin (2 * ϕ)| +
        |(-301241 / 100000000) * Real.sin (3 * ϕ)| +
        |(-2760313 / 1000000000) * Real.sin (4 * ϕ)|) := by
    have t0 := abs_add_le (6271561 / 10000000 : ℝ)
      ((-5209326 / 10000000) * Real.cos ϕ + (-8538575 / 100000000) * Real.cos (2 * ϕ) +
        (-5648281 / 1000000000) * Real.cos (3 * ϕ) + (-2642404 / 10000000000) * Real.cos (4 * ϕ) +
        (1595618 / 1000000) * Real.sin ϕ + (-4727176 / 100000000) * Real.sin (2 * ϕ) +
        (-301241 / 100000000) * Real.sin (3 * ϕ) + (-2760313 / 1000000000) * Real.sin (4 * ϕ))
    have t1 := abs_add_le
      ((-5209326 / 10000000 : ℝ) * Real.cos ϕ + (-8538575 / 100000000) * Real.cos (2 * ϕ) +
        (-5648281 / 1000000000) * Real.cos (3 * ϕ) + (-2642404 / 10000000000) * Real.cos (4 * ϕ) +
        (1595618 / 1000000) * Real.sin ϕ + (-4727176 / 100000000) * Real.sin (2 * ϕ) +
        (-301241 / 100000000) * Real.sin (3 * ϕ))
      ((-2760313 / 1000000000) * Real.sin (4 * ϕ))
    have t2 := abs_add_le
      ((-5209326 / 10000000 : ℝ) * Real.cos ϕ + (-8538575 / 100000000) * Real.cos (2 * ϕ) +
        (-5648281 / 1000000000) * Real.cos (3 * ϕ) + (-2642404 / 10000000000) * Real.cos (4 * ϕ) +
        (1595618 / 1000000) * Real.sin ϕ + (-4727176 / 100000000) * Real.sin (2 * ϕ))
      ((-301241 / 100000000) * Real.sin (3 * ϕ))
    have t3 := abs_add_le
      ((-5209326 / 10000000 : ℝ) * Real.cos ϕ + (-8538575 / 100000000) * Real.cos (2 * ϕ) +
        (-5648281 / 1000000000) * Real.cos (3 * ϕ) + (-2642404 / 10000000000) * Real.cos (4 * ϕ) +
        (1595618 / 1000000) * Real.sin ϕ)
      ((-4727176 / 100000000) * Real.sin (2 * ϕ))
    have t4 := abs_add_le
      ((-5209326 / 10000000 : ℝ) * Real.cos ϕ + (-8538575 / 100000000) * Real.cos (2 * ϕ) +
        (-5648281 / 1000000000) * Real.cos (3 * ϕ) + (-2642404 / 10000000000) * Real.cos (4 * ϕ))
      ((1595618 / 1000000) * Real.sin ϕ)
    have t5 := abs_add4_le'
      ((-5209326 / 10000000 : ℝ) * Real.cos ϕ) ((-8538575 / 100000000) * Real.cos (2 * ϕ))
      ((-5648281 / 1000000000) * Real.cos (3 * ϕ)) ((-2642404 / 10000000000) * Real.cos (4 * ϕ))
    rw [show 6271561 / 10000000 + (-5209326 / 10000000) * Real.cos ϕ +
        (-8538575 / 100000000) * Real.cos (2 * ϕ) + (-5648281 / 1000000000) * Real.cos (3 * ϕ) +
        (-2642404 / 10000000000) * Real.cos (4 * ϕ) + (1595618 / 1000000) * Real.sin ϕ +
        (-4727176 / 100000000) * Real.sin (2 * ϕ) + (-301241 / 100000000) * Real.sin (3 * ϕ) +
        (-2760313 / 1000000000) * Real.sin (4 * ϕ) =
        6271561 / 10000000 + ((-5209326 / 10000000) * Real.cos ϕ +
          (-8538575 / 100000000) * Real.cos (2 * ϕ) +
          (-5648281 / 1000000000) * Real.cos (3 * ϕ) +
          (-2642404 / 10000000000) * Real.cos (4 * ϕ) +
          (1595618 / 1000000) * Real.sin ϕ + (-4727176 / 100000000) * Real.sin (2 * ϕ) +
          (-301241 / 100000000) * Real.sin (3 * ϕ) +
          (-2760313 / 1000000000) * Real.sin (4 * ϕ)) by ring]
    linarith
  simp only [abs_mul] at htri
  have c1 := Real.abs_cos_le_one ϕ
  have c2 := Real.abs_cos_le_one (2 * ϕ)
  have c3 := Real.abs_cos_le_one (3 * ϕ)
  have c4 := Real.abs_cos_le_one (4 * ϕ)
  have s1 := Real.abs_sin_le_one ϕ
  have s2 := Real.abs_sin_le_one (2 * ϕ)
  have s3 := Real.abs_sin_le_one (3 * ϕ)
  have s4 := Real.abs_sin_le_one (4 * ϕ)
  norm_num [abs_neg, abs_of_pos] at htri ⊢
  linarith

/-- Certified opposite stability and delay-induced stability switching for Morris--Lecar Parameter
Set II on the small-delay interval $\tau \in (0, 15)$: there exist delays $\tau_1 = 1 \in (0, 15)$
and $\tau_2 = 6 \in (0, 15)$ such that at $\tau_1$ the unique in-phase state ($\psi = 0$) is
spectrally stable while the unique anti-phase state ($\psi = \pi$) is spectrally unstable with a
strictly positive real characteristic root, whereas at $\tau_2$ the unique in-phase state is
spectrally unstable with a strictly positive real characteristic root while the unique anti-phase
state is spectrally stable. -/
theorem setII_smallDelay_stability_switch_witness :
    ∃ τ₁ ∈ Set.Ioo (0 : ℝ) 15, ∃ τ₂ ∈ Set.Ioo (0 : ℝ) 15,
      τ₁ < τ₂ ∧
      (∃! ω₀₁ : ℝ, IsMLLockedState morrisLecarSetII τ₁ phaseH_II ω₀₁ 0) ∧
      (∃! ωπ₁ : ℝ, IsMLLockedState morrisLecarSetII τ₁ phaseH_II ωπ₁ Real.pi) ∧
      (∃! ω₀₂ : ℝ, IsMLLockedState morrisLecarSetII τ₂ phaseH_II ω₀₂ 0) ∧
      (∃! ωπ₂ : ℝ, IsMLLockedState morrisLecarSetII τ₂ phaseH_II ωπ₂ Real.pi) ∧
      (∀ ω : ℝ, IsMLLockedState morrisLecarSetII τ₁ phaseH_II ω 0 →
        let η := morrisLecarSetII.ε * morrisLecarSetII.Ω * τ₁
        Dynamics.IsSpectrallyStableDelayedPair
          (couplingSlopeA morrisLecarSetII.Ω η τ₁ phaseH_II ω 0)
          (couplingSlopeB morrisLecarSetII.Ω η τ₁ phaseH_II ω 0) η) ∧
      (∀ ω : ℝ, IsMLLockedState morrisLecarSetII τ₁ phaseH_II ω Real.pi →
        let η := morrisLecarSetII.ε * morrisLecarSetII.Ω * τ₁
        ∃ x : ℝ, 0 < x ∧ charQuasipoly
          (couplingSlopeA morrisLecarSetII.Ω η τ₁ phaseH_II ω Real.pi)
          (couplingSlopeB morrisLecarSetII.Ω η τ₁ phaseH_II ω Real.pi) η (x : ℂ) = 0) ∧
      (∀ ω : ℝ, IsMLLockedState morrisLecarSetII τ₂ phaseH_II ω 0 →
        let η := morrisLecarSetII.ε * morrisLecarSetII.Ω * τ₂
        ∃ x : ℝ, 0 < x ∧ charQuasipoly
          (couplingSlopeA morrisLecarSetII.Ω η τ₂ phaseH_II ω 0)
          (couplingSlopeB morrisLecarSetII.Ω η τ₂ phaseH_II ω 0) η (x : ℂ) = 0) ∧
      (∀ ω : ℝ, IsMLLockedState morrisLecarSetII τ₂ phaseH_II ω Real.pi →
        let η := morrisLecarSetII.ε * morrisLecarSetII.Ω * τ₂
        Dynamics.IsSpectrallyStableDelayedPair
          (couplingSlopeA morrisLecarSetII.Ω η τ₂ phaseH_II ω Real.pi)
          (couplingSlopeB morrisLecarSetII.Ω η τ₂ phaseH_II ω Real.pi) η) := by
  have hτ₁ : (1 : ℝ) ∈ Set.Ioo (0 : ℝ) 15 := ⟨by norm_num, by norm_num⟩
  have hτ₂ : (6 : ℝ) ∈ Set.Ioo (0 : ℝ) 15 := ⟨by norm_num, by norm_num⟩
  obtain ⟨hu₀₁, huπ₁⟩ := setII_smallDelay_unique_inPhase_and_antiPhase 1 hτ₁
  obtain ⟨hu₀₂, huπ₂⟩ := setII_smallDelay_unique_inPhase_and_antiPhase 6 hτ₂
  have hΩ_pos : 0 < morrisLecarSetII.Ω := by norm_num [morrisLecarSetII_omega]
  have hdiff : Differentiable ℝ phaseH_II :=
    (contDiff_phaseH_II (n := ⊤)).differentiable (by decide)
  have hω_bd : ∀ τ ψ ω : ℝ, IsMLLockedState morrisLecarSetII τ phaseH_II ω ψ → |ω| ≤ 7 := by
    intro τ ψ ω hlock
    rw [isMLLockedState_iff] at hlock
    rw [hlock.1, abs_mul, abs_of_pos (one_div_pos.mpr hΩ_pos)]
    have hH := abs_phaseH_II_le_three
      (ψ - ω * (morrisLecarSetII.ε * morrisLecarSetII.Ω * τ) - morrisLecarSetII.Ω * τ)
    have h1Ω : (1 / morrisLecarSetII.Ω : ℝ) = 1000 / 455 := by norm_num [morrisLecarSetII_omega]
    rw [h1Ω]; linarith
  have hpi_bd : |Real.pi - (314159 / 100000 : ℝ)| ≤ 1 / 100000 := by
    have h1 := Real.pi_gt_d20; have h2 := Real.pi_lt_d20
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hd_01 : 1 / 2 ≤ phaseH_IIDeriv (-455 / 1000 : ℝ) := by
    let c : ℚ := reducedCosPolyQ 0 (-455 / 1000)
    let s : ℚ := reducedSinPolyQ 0 (-455 / 1000)
    have htrig : TrigBoxQ (-455 / 1000) 0 0 (-455 / 1000) c s := by
      norm_num [c, s, trigBoxQ_iff, reducedCosPolyQ_apply, reducedSinPolyQ_apply,
        abs_neg, abs_of_pos]
    have hev := phaseH_IIDeriv_eval_bound htrig
    have hpoly : (9 / 10 : ℝ) ≤ (phaseH_IIDerivPolyQ c s : ℝ) := by
      have h : (9 / 10 : ℚ) ≤ phaseH_IIDerivPolyQ c s := by
        norm_num [c, s, phaseH_IIDerivPolyQ, fourHarmonicDerivPolyQ_apply,
          reducedCosPolyQ_apply, reducedSinPolyQ_apply]
      have h' := (Rat.cast_le (K := ℝ)).mpr h; push_cast at h'; exact h'
    push_cast at hev
    linarith [(abs_le.mp hev).1]
  have hd_pi1 : phaseH_IIDeriv (268659 / 100000 : ℝ) ≤ -1 / 2 := by
    let δ₀ : ℚ := 268659 / 100000 - 2 * (3141592653589793238465 / (2 * 10 ^ 21))
    let c : ℚ := reducedCosPolyQ 2 δ₀
    let s : ℚ := reducedSinPolyQ 2 δ₀
    have htrig : TrigBoxQ (268659 / 100000) 0 2 δ₀ c s := by
      norm_num [δ₀, c, s, trigBoxQ_iff, reducedCosPolyQ_apply, reducedSinPolyQ_apply,
        abs_neg, abs_of_pos]
    have hev := phaseH_IIDeriv_eval_bound htrig
    have hpoly : (phaseH_IIDerivPolyQ c s : ℝ) ≤ -1 := by
      have h : phaseH_IIDerivPolyQ c s ≤ -1 := by
        norm_num [δ₀, c, s, phaseH_IIDerivPolyQ, fourHarmonicDerivPolyQ_apply,
          reducedCosPolyQ_apply, reducedSinPolyQ_apply]
      have h' := (Rat.cast_le (K := ℝ)).mpr h; push_cast at h'; exact h'
    push_cast at hev
    linarith [(abs_le.mp hev).2]
  have hd_02 : phaseH_IIDeriv (-273 / 100 : ℝ) ≤ -1 / 2 := by
    let δ₀ : ℚ := -273 / 100 - (-2) * (3141592653589793238465 / (2 * 10 ^ 21))
    let c : ℚ := reducedCosPolyQ 2 δ₀
    let s : ℚ := reducedSinPolyQ 2 δ₀
    have htrig : TrigBoxQ (-273 / 100) (-1) 2 δ₀ c s := by
      norm_num [δ₀, c, s, trigBoxQ_iff, reducedCosPolyQ_apply, reducedSinPolyQ_apply,
        abs_neg, abs_of_pos]
    have hev := phaseH_IIDeriv_eval_bound htrig
    have hpoly : (phaseH_IIDerivPolyQ c s : ℝ) ≤ -1 := by
      have h : phaseH_IIDerivPolyQ c s ≤ -1 := by
        norm_num [δ₀, c, s, phaseH_IIDerivPolyQ, fourHarmonicDerivPolyQ_apply,
          reducedCosPolyQ_apply, reducedSinPolyQ_apply]
      have h' := (Rat.cast_le (K := ℝ)).mpr h; push_cast at h'; exact h'
    push_cast at hev
    linarith [(abs_le.mp hev).2]
  have hd_pi2 : 1 / 2 ≤ phaseH_IIDeriv (41159 / 100000 : ℝ) := by
    let c : ℚ := reducedCosPolyQ 0 (41159 / 100000)
    let s : ℚ := reducedSinPolyQ 0 (41159 / 100000)
    have htrig : TrigBoxQ (41159 / 100000) 0 0 (41159 / 100000) c s := by
      norm_num [c, s, trigBoxQ_iff, reducedCosPolyQ_apply, reducedSinPolyQ_apply,
        abs_neg, abs_of_pos]
    have hev := phaseH_IIDeriv_eval_bound htrig
    have hpoly : (1 : ℝ) ≤ (phaseH_IIDerivPolyQ c s : ℝ) := by
      have h : (1 : ℚ) ≤ phaseH_IIDerivPolyQ c s := by
        norm_num [c, s, phaseH_IIDerivPolyQ, fourHarmonicDerivPolyQ_apply,
          reducedCosPolyQ_apply, reducedSinPolyQ_apply]
      have h' := (Rat.cast_le (K := ℝ)).mpr h; push_cast at h'; exact h'
    push_cast at hev
    linarith [(abs_le.mp hev).1]
  refine ⟨1, hτ₁, 6, hτ₂, by norm_num, hu₀₁, huπ₁, hu₀₂, huπ₂,
    fun ω hlock ↦ ?_, fun ω hlock ↦ ?_, fun ω hlock ↦ ?_, fun ω hlock ↦ ?_⟩
  · dsimp only
    have hη : 0 < morrisLecarSetII.ε * morrisLecarSetII.Ω * 1 := by
      norm_num [morrisLecarSetII_omega, morrisLecarSetII_eps]
    rw [(remark_3_2_inPhase_antiPhase_stability (Or.inl rfl) periodic_phaseH_II
      (hdiff _) hΩ_pos hη).2.1, deriv_phaseH_II_eq]
    have hω := hω_bd 1 0 ω hlock
    have hdist : |(0 - ω * (morrisLecarSetII.ε * morrisLecarSetII.Ω * 1) -
        morrisLecarSetII.Ω * 1) - (-455 / 1000 : ℝ)| ≤ 1 / 100 := by
      rw [show (0 - ω * (morrisLecarSetII.ε * morrisLecarSetII.Ω * 1) -
          morrisLecarSetII.Ω * 1) - (-455 / 1000 : ℝ) = -(ω * (455 / 1000000)) by
        rw [morrisLecarSetII_omega, morrisLecarSetII_eps]; ring,
        abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 455 / 1000000)]
      linarith
    have hlip := phaseH_IIDeriv_sub_le
      (0 - ω * (morrisLecarSetII.ε * morrisLecarSetII.Ω * 1) - morrisLecarSetII.Ω * 1)
      (-455 / 1000)
    linarith [(abs_le.mp hlip).1]
  · dsimp only
    have hη : 0 < morrisLecarSetII.ε * morrisLecarSetII.Ω * 1 := by
      norm_num [morrisLecarSetII_omega, morrisLecarSetII_eps]
    rw [(remark_3_2_inPhase_antiPhase_stability (Or.inr rfl) periodic_phaseH_II
      (hdiff _) hΩ_pos hη).2.2, deriv_phaseH_II_eq]
    have hω := hω_bd 1 Real.pi ω hlock
    have hdist : |(Real.pi - ω * (morrisLecarSetII.ε * morrisLecarSetII.Ω * 1) -
        morrisLecarSetII.Ω * 1) - (268659 / 100000 : ℝ)| ≤ 1 / 100 := by
      rw [show (Real.pi - ω * (morrisLecarSetII.ε * morrisLecarSetII.Ω * 1) -
          morrisLecarSetII.Ω * 1) - (268659 / 100000 : ℝ) =
          (Real.pi - 314159 / 100000) - ω * (455 / 1000000) by
        rw [morrisLecarSetII_omega, morrisLecarSetII_eps]; ring]
      have htri := abs_sub (Real.pi - 314159 / 100000) (ω * (455 / 1000000))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 455 / 1000000)] at htri
      linarith
    have hlip := phaseH_IIDeriv_sub_le
      (Real.pi - ω * (morrisLecarSetII.ε * morrisLecarSetII.Ω * 1) - morrisLecarSetII.Ω * 1)
      (268659 / 100000)
    linarith [(abs_le.mp hlip).2]
  · dsimp only
    have hη : 0 < morrisLecarSetII.ε * morrisLecarSetII.Ω * 6 := by
      norm_num [morrisLecarSetII_omega, morrisLecarSetII_eps]
    rw [(remark_3_2_inPhase_antiPhase_stability (Or.inl rfl) periodic_phaseH_II
      (hdiff _) hΩ_pos hη).2.2, deriv_phaseH_II_eq]
    have hω := hω_bd 6 0 ω hlock
    have hdist : |(0 - ω * (morrisLecarSetII.ε * morrisLecarSetII.Ω * 6) -
        morrisLecarSetII.Ω * 6) - (-273 / 100 : ℝ)| ≤ 1 / 50 := by
      rw [show (0 - ω * (morrisLecarSetII.ε * morrisLecarSetII.Ω * 6) -
          morrisLecarSetII.Ω * 6) - (-273 / 100 : ℝ) = -(ω * (273 / 100000)) by
        rw [morrisLecarSetII_omega, morrisLecarSetII_eps]; ring,
        abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 273 / 100000)]
      linarith
    have hlip := phaseH_IIDeriv_sub_le
      (0 - ω * (morrisLecarSetII.ε * morrisLecarSetII.Ω * 6) - morrisLecarSetII.Ω * 6)
      (-273 / 100)
    linarith [(abs_le.mp hlip).2]
  · dsimp only
    have hη : 0 < morrisLecarSetII.ε * morrisLecarSetII.Ω * 6 := by
      norm_num [morrisLecarSetII_omega, morrisLecarSetII_eps]
    rw [(remark_3_2_inPhase_antiPhase_stability (Or.inr rfl) periodic_phaseH_II
      (hdiff _) hΩ_pos hη).2.1, deriv_phaseH_II_eq]
    have hω := hω_bd 6 Real.pi ω hlock
    have hdist : |(Real.pi - ω * (morrisLecarSetII.ε * morrisLecarSetII.Ω * 6) -
        morrisLecarSetII.Ω * 6) - (41159 / 100000 : ℝ)| ≤ 1 / 50 := by
      rw [show (Real.pi - ω * (morrisLecarSetII.ε * morrisLecarSetII.Ω * 6) -
          morrisLecarSetII.Ω * 6) - (41159 / 100000 : ℝ) =
          (Real.pi - 314159 / 100000) - ω * (273 / 100000) by
        rw [morrisLecarSetII_omega, morrisLecarSetII_eps]; ring]
      have htri := abs_sub (Real.pi - 314159 / 100000) (ω * (273 / 100000))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 273 / 100000)] at htri
      linarith
    have hlip := phaseH_IIDeriv_sub_le
      (Real.pi - ω * (morrisLecarSetII.ε * morrisLecarSetII.Ω * 6) - morrisLecarSetII.Ω * 6)
      (41159 / 100000)
    linarith [(abs_le.mp hlip).1]

end Papers.arxiv_1910_03435
