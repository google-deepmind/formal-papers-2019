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

public import Papers.arxiv_1907_07470.RightExtension
public import Papers.arxiv_1907_07470.LeftUniqueness

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Forward Right-Flow Asymptotics, Center Dichotomy, and Transition Notes (`arXiv:1907.07470`)

This module proves the $\xi \to +\infty$ asymptotic behavior of the smooth parametric forward flow
`rightFlowSol` in the trapping regime $2\sqrt{-\mu_0}/\alpha_0 \le s_0$ and
$\Omega \le \beta^- / \alpha + s^2 / 2$, all under standard Lean axioms:

1. **Codimension-0 right asymptotics ($\Omega < \beta^- / \alpha + s^2/2$)**: exponential damping of
   the south-pole Möbius ratio `mobiusRho` forces convergence `rightFlowSol P x₀ → ZPiMinus` and
   right-hand flatness `HasAbsLimitInExtReal (fun ξ ↦ (rightFlowSol P x₀ ξ).2.2) atTop`.
2. **Center right asymptotics ($\Omega = \beta^- / \alpha + s^2/2$ and
   $\Omega < h + \mu + \frac{s^2}{4}(1 - \alpha^2)$)**: exact negative-semidefinite representation
   of `hamiltonianPiDiff`, partial derivatives of `hamiltonianPi`, exponential decay of
   $\frac{\mathrm{d}}{\mathrm{d}\xi}\tilde{H}$, existence of a limit $H_{\lim} \le 0$, and the
   flatness/convergence dichotomy (via Barbalat's lemma) showing both convergence to `ZPiMinus` and
   `HasAbsLimitInExtReal` are equivalent to $\tilde{H} \to 0$.
3. **Counterexample witness for `cor:transition` (`main.tex:649`)**: explicit parameter witnesses
   refuting both the reversed inequality $\Omega > s^2/2 + \beta^- / \alpha$ (which yields 2D
   unstable in-chart eigenvalues $\mathrm{Re}\,\nu_{k,-}^\pi > 0$) and the $(1 + \alpha^2)$ sign
   typo.

## Main declarations

* `Papers.arxiv_1907_07470.gammaPi_im_neg_of_lt`, `gammaPi_im_pos_of_gt`,
  `tendsto_mobiusRho_zero_of_im_neg`, `rightFlow_codim0_limit`: codimension-0 forward convergence
  to `ZPiMinus` and flatness at $+\infty$.
* `Papers.arxiv_1907_07470.center_hamiltonianPiDiff_eq`, `hasDerivAt_hamiltonianPi_p`,
  `hasDerivAt_hamiltonianPi_q`, `hasDerivAt_hamiltonianPiDiff_along_coherent2`,
  `exists_tendsto_hamiltonianPiDiff_atTop`,
  `tendsto_ZPiMinus_iff_hamiltonianPiDiff_tendsto_zero`,
  `hasAbsLimitInExtReal_iff_hamiltonianPiDiff_tendsto_zero`, `rightFlow_center_dichotomy`:
  center-case Hamiltonian identities, derivative bounds, and flatness dichotomy.
* `Papers.arxiv_1907_07470.cor_transition_paper_counterexample`: counterexample witness for the
  two printed discrepancies in `cor:transition` (`main.tex:649`).
-/

public section

namespace Papers.arxiv_1907_07470

open Filter Topology Set

/-! ### 1. Internal Helpers: Complex Roots, Möbius Estimates, and Uniform Trapping Bounds -/

private noncomputable abbrev c2FieldP (P : Param7) :=
  coherent2Field P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
private noncomputable abbrev zPiMP (P : Param7) :=
  zPiMinus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
private noncomputable abbrev zPiPP (P : Param7) :=
  zPiPlus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
private noncomputable abbrev gamPiP (P : Param7) :=
  gammaPi P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2

private lemma hasDerivAt_snd_fst {f : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {ξ : ℝ}
    (hf : HasDerivAt f v ξ) : HasDerivAt (fun η ↦ (f η).2.1) v.2.1 ξ :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt ξ hf

private lemma hasDerivAt_snd_snd {f : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {ξ : ℝ}
    (hf : HasDerivAt f v ξ) : HasDerivAt (fun η ↦ (f η).2.2) v.2.2 ξ :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt ξ hf

private lemma cpow_half_eq_ofReal_sqrt {w : ℂ} (him : w.im = 0) (hre : 0 ≤ w.re) :
    w ^ ((1 : ℂ) / 2) = (Real.sqrt w.re : ℂ) := by
  rw [show w = (w.re : ℂ) from Complex.ext rfl (by simpa using him),
    show ((1 : ℂ) / 2) = (((1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow hre, ← Real.sqrt_eq_rpow, Complex.ofReal_re]

private lemma cpow_half_im_neg_iff {w : ℂ} : (w ^ ((1 : ℂ) / 2)).im < 0 ↔ w.im < 0 := by
  by_cases hw : w = 0
  · subst hw; simp
  · have him_eq : (w ^ ((1 : ℂ) / 2)).im =
        Real.exp ((Complex.log w).re / 2) * Real.sin (Complex.arg w / 2) := by
      rw [Complex.cpow_def_of_ne_zero hw, show Complex.log w * ((1 : ℂ) / 2) =
          (((Complex.log w).re / 2 : ℝ) : ℂ) + (((Complex.arg w / 2 : ℝ) : ℂ) * Complex.I) by
        rw [Complex.log_re, Complex.log]; push_cast; ring,
        Complex.exp_add_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
    have hexp : 0 < Real.exp ((Complex.log w).re / 2) := Real.exp_pos _
    have hsin : Real.sin (Complex.arg w / 2) < 0 ↔ Complex.arg w / 2 < 0 :=
      ⟨fun hs ↦ by by_contra hge; exact hs.not_ge (Real.sin_nonneg_of_mem_Icc
        ⟨not_lt.mp hge, by linarith [Complex.arg_le_pi w]⟩),
       fun ha ↦ Real.sin_neg_of_neg_of_neg_pi_lt ha (by linarith [Complex.neg_pi_lt_arg w])⟩
    rw [him_eq, mul_neg_iff, hsin, div_neg_iff]
    simp [hexp, hexp.not_gt, (by norm_num : (0 : ℝ) < 2), (by norm_num : ¬(2 : ℝ) < 0),
      Complex.arg_neg_iff]

private lemma cpow_half_im_eq_zero_iff {w : ℂ} :
    (w ^ ((1 : ℂ) / 2)).im = 0 ↔ w.im = 0 ∧ 0 ≤ w.re := by
  constructor
  · intro him; have hsq := cpow_half_sq w
    rw [show w ^ ((1 : ℂ) / 2) = (((w ^ ((1 : ℂ) / 2)).re : ℝ) : ℂ) from
      Complex.ext rfl (by simpa using him)] at hsq
    rw [← hsq]
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by ring, by nlinarith⟩
  · rintro ⟨him, hre⟩; rw [cpow_half_eq_ofReal_sqrt him hre, Complex.ofReal_im]

private lemma cpow_half_im_pos_iff {w : ℂ} :
    0 < (w ^ ((1 : ℂ) / 2)).im ↔ 0 < w.im ∨ (w.im = 0 ∧ w.re < 0) := by
  rw [← not_le, le_iff_lt_or_eq, not_or, cpow_half_im_neg_iff, cpow_half_im_eq_zero_iff]
  rcases lt_trichotomy w.im 0 with h | h | h
  · simp [h, h.ne, h.not_gt]
  · simp [h]
  · simp [h, h.ne', h.not_gt]

private lemma mobiusRho_denom_ge {P : Param7} (z : ℂ) :
    ‖zPiPP P - zPiMP P‖ ^ 2 / 2 ≤
      Complex.normSq (z - zPiMP P) + Complex.normSq (z - zPiPP P) := by
  have htri : ‖zPiPP P - zPiMP P‖ ≤ ‖z - zPiMP P‖ + ‖z - zPiPP P‖ := by
    simpa [sub_sub_sub_cancel_left] using norm_sub_le (z - zPiMP P) (z - zPiPP P)
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg (zPiPP P - zPiMP P), sq_nonneg (‖z - zPiMP P‖ - ‖z - zPiPP P‖)]

private lemma mobiusRho_nonneg (P : Param7) (z : ℂ) : 0 ≤ mobiusRho P z := by
  rw [mobiusRho_apply]
  exact div_nonneg (Complex.normSq_nonneg _)
    (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))

private lemma norm_sub_zPiMinus_le_of_mobiusRho_lt_half {P : Param7} {ρ₀ : ℝ}
    (hρ₀_nn : 0 ≤ ρ₀) (hρ₀_lt : ρ₀ < 1 / 2) (hne : zPiPP P ≠ zPiMP P) {z : ℂ}
    (hρ : mobiusRho P z ≤ ρ₀) :
    let k := Real.sqrt (ρ₀ / (1 - ρ₀))
    ‖z - zPiMP P‖ ≤ (k / (1 - k)) * ‖zPiPP P - zPiMP P‖ := by
  intro k
  set zm := zPiMP P; set zp := zPiPP P
  set D := Complex.normSq (z - zm) + Complex.normSq (z - zp)
  have hd_pos : 0 < ‖zp - zm‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) (mobiusRho_denom_ge (P := P) z)
  have hk_lt : k < 1 := (Real.sqrt_lt' zero_lt_one).mpr
    (by simpa using (div_lt_one (by linarith)).mpr (by linarith))
  have hk_sq : k ^ 2 = ρ₀ / (1 - ρ₀) := Real.sq_sqrt (div_nonneg hρ₀_nn (by linarith))
  rw [mobiusRho_apply, div_le_iff₀ hD_pos] at hρ
  have hsq_le : ‖z - zm‖ ^ 2 ≤ k ^ 2 * ‖z - zp‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, hk_sq, div_mul_eq_mul_div,
      le_div_iff₀ (by linarith)]
    linarith
  have hnorm_le : ‖z - zm‖ ≤ k * ‖z - zp‖ := by
    have h_abs : |‖z - zm‖| ≤ |k * ‖z - zp‖| := by rw [← sq_le_sq, mul_pow]; exact hsq_le
    rwa [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))] at h_abs
  have htri : ‖z - zp‖ ≤ ‖z - zm‖ + ‖zp - zm‖ := by
    simpa [sub_sub_sub_cancel_left, norm_sub_rev] using norm_add_le (z - zm) (zm - zp)
  have hmul : ‖z - zm‖ * (1 - k) ≤ k * ‖zp - zm‖ := by
    linarith [hnorm_le.trans (mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg _))]
  exact ((le_div_iff₀ (sub_pos.mpr hk_lt)).mpr hmul).trans_eq (by ring)

private lemma hasDerivAt_normSq {f : ℝ → ℂ} {f' : ℂ} {ξ : ℝ} (hf : HasDerivAt f f' ξ) :
    HasDerivAt (fun η ↦ Complex.normSq (f η)) (2 * (star (f ξ) * f').re) ξ := by
  convert (Complex.reCLM.hasFDerivAt.comp_hasDerivAt ξ hf).mul
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt ξ hf) |>.add
    ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt ξ hf).mul
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt ξ hf)) using 1
  · funext η; exact Complex.normSq_apply (f η)
  · simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.reCLM_apply, Complex.imCLM_apply, Function.comp_apply]; ring

private lemma hasDerivAt_mobiusRho {P : Param7} {u : ℝ → ℝ × ℝ × ℝ} {ξ : ℝ}
    (hne : zPiPP P ≠ zPiMP P) (hu : HasDerivAt u (c2FieldP P (u ξ)) ξ) :
    let zm := zPiMP P; let zp := zPiPP P; let γ := gamPiP P
    let z : ℝ → ℂ := fun η ↦ ((u η).2.1 : ℂ) + Complex.I * ((u η).2.2 : ℂ)
    let R := (chartA (u ξ).1 - chartA Real.pi : ℂ) * z ξ ^ 2 +
      (chartC P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.2 (u ξ).1 -
        chartC P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.2 Real.pi)
    let D := Complex.normSq (z ξ - zm) + Complex.normSq (z ξ - zp)
    HasDerivAt (fun η ↦ mobiusRho P (z η))
      (2 * γ.im * mobiusRho P (z ξ) * (1 - mobiusRho P (z ξ)) +
        2 * ((zm - zp) * star (z ξ - zp) * star (z ξ - zm) * R).re / D ^ 2) ξ := by
  intro zm zp γ z R D
  have hd_pos : 0 < ‖zp - zm‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) (mobiusRho_denom_ge (P := P) (z ξ))
  let z' : ℂ := (chartA (u ξ).1 : ℂ) * z ξ ^ 2 + chartB P.2.1 P.2.2.2.2.2.1 * z ξ +
    chartC P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.2 (u ξ).1
  have hz_d : HasDerivAt z z' ξ := by
    obtain ⟨hre, him⟩ := fiberRiccati_rhs_re_im P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1
      P.2.2.2.2.2.1 P.2.2.2.2.2.2 (u ξ).1 (u ξ).2.1 (u ξ).2.2
    refine ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ξ hu.snd.fst).add
      ((hasDerivAt_const ξ Complex.I).mul
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ξ hu.snd.snd))).congr_deriv ?_
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofRealCLM_apply,
        zero_mul, one_mul, zero_add, coherent2Field_apply]
    · dsimp [z', z] at hre ⊢; linarith
    · dsimp [z', z] at him ⊢; linarith
  have hU_d := hasDerivAt_normSq (hz_d.sub_const zm)
  have hV_d := hasDerivAt_normSq (hz_d.sub_const zp)
  let U := Complex.normSq (z ξ - zm); let V := Complex.normSq (z ξ - zp)
  simp_rw [mobiusRho_def]
  refine (hU_d.div (hU_d.add hV_d) hD_pos.ne').congr_deriv ?_
  have hz'_split : z' = (chartA Real.pi : ℂ) * (z ξ - zp) * (z ξ - zm) + R := by
    have hfac := fiberRiccati_poly_factor (α := P.2.1) (β := P.2.2.1) (ccp := P.1)
      (h := P.2.2.2.1) (μ := P.2.2.2.2.1) (s := P.2.2.2.2.2.1) (Ω := P.2.2.2.2.2.2)
      (θ := Real.pi) (by simp [chartA_apply]) (z ξ)
    rw [chartEquilPlus_pi, chartEquilMinus_pi] at hfac; dsimp [z', R]; rw [← hfac]; ring
  have hpoly : (V : ℂ) * star (z ξ - zm) - (U : ℂ) * star (z ξ - zp) =
      (zm - zp) * star (z ξ - zp) * star (z ξ - zm) := by
    dsimp [U, V]; rw [← Complex.mul_conj (z ξ - zp), ← Complex.mul_conj (z ξ - zm)]; ring
  have hmain_term : (zm - zp) * star (z ξ - zp) * star (z ξ - zm) *
        ((chartA Real.pi : ℂ) * (z ξ - zp) * (z ξ - zm)) = (-Complex.I * γ) * V * U := by
    have hdiff := chartEquilPlus_sub_chartEquilMinus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1
      P.2.2.2.2.2.1 P.2.2.2.2.2.2 Real.pi
    rw [chartEquilPlus_pi, chartEquilMinus_pi, chartGamma_pi] at hdiff
    have hAzm : (chartA Real.pi : ℂ) * (zm - zp) = -Complex.I * γ := by
      rw [show zm - zp = -(zp - zm) by ring, hdiff]
      have hAc : (chartA Real.pi : ℂ) ≠ 0 := by simp [chartA_apply]
      dsimp [γ, gamPiP]; field_simp [hAc]
    dsimp [U, V]; rw [← Complex.mul_conj (z ξ - zp), ← Complex.mul_conj (z ξ - zm)]
    change (zm - zp) * starRingEnd ℂ (z ξ - zp) * starRingEnd ℂ (z ξ - zm) *
        ((chartA Real.pi : ℂ) * (z ξ - zp) * (z ξ - zm)) =
      (-Complex.I * γ) * ((z ξ - zp) * starRingEnd ℂ (z ξ - zp)) *
        ((z ξ - zm) * starRingEnd ℂ (z ξ - zm))
    linear_combination (z ξ - zp) * starRingEnd ℂ (z ξ - zp) *
      ((z ξ - zm) * starRingEnd ℂ (z ξ - zm)) * hAzm
  have hnum_re : 2 * (star (z ξ - zm) * z').re * D -
        U * (2 * (star (z ξ - zm) * z').re + 2 * (star (z ξ - zp) * z').re) =
      2 * (((V : ℂ) * star (z ξ - zm) - (U : ℂ) * star (z ξ - zp)) * z').re := by
    have h1 : V * (star (z ξ - zm) * z').re = ((V : ℂ) * star (z ξ - zm) * z').re := by
      rw [mul_assoc, Complex.re_ofReal_mul]
    have h2 : U * (star (z ξ - zp) * z').re = ((U : ℂ) * star (z ξ - zp) * z').re := by
      rw [mul_assoc, Complex.re_ofReal_mul]
    change 2 * (star (z ξ - zm) * z').re * (U + V) -
      U * (2 * (star (z ξ - zm) * z').re + 2 * (star (z ξ - zp) * z').re) = _
    rw [sub_mul, Complex.sub_re, ← h1, ← h2]; ring
  have hmain_re : (-Complex.I * γ * (V : ℂ) * (U : ℂ)).re = γ.im * V * U := by
    simp [Complex.mul_re, Complex.mul_im]
  have hρ1m : 2 * γ.im * (U / D) * (1 - U / D) = 2 * γ.im * V * U / D ^ 2 := by
    have hUV : U + V ≠ 0 := hD_pos.ne'
    change 2 * γ.im * (U / (U + V)) * (1 - U / (U + V)) = 2 * γ.im * V * U / (U + V) ^ 2
    field_simp [hUV]; ring
  have hmt : ((zm - zp) * star (z ξ - zp) * star (z ξ - zm) *
        ((chartA Real.pi : ℂ) * (z ξ - zp) * (z ξ - zm) + R)).re =
      (-Complex.I * γ * (V : ℂ) * (U : ℂ)).re +
        ((zm - zp) * star (z ξ - zp) * star (z ξ - zm) * R).re := by
    rw [mul_add, Complex.add_re, hmain_term]
  change (2 * (star (z ξ - zm) * z').re * D -
      U * (2 * (star (z ξ - zm) * z').re + 2 * (star (z ξ - zp) * z').re)) / D ^ 2 =
    2 * γ.im * (U / D) * (1 - U / D) +
      2 * ((zm - zp) * star (z ξ - zp) * star (z ξ - zm) * R).re / D ^ 2
  rw [hnum_re, hpoly, hz'_split, hmt, hmain_re, hρ1m, ← add_div]; ring

private lemma abs_chartA_sub_pi_le (θ : ℝ) : |chartA θ - chartA Real.pi| ≤ |Real.pi - θ| := by
  calc |chartA θ - chartA Real.pi| = |Real.cos Real.pi - Real.cos θ| := by
        simp [chartA_apply]; ring_nf
    _ ≤ |Real.pi - θ| := Real.abs_cos_sub_cos_le Real.pi θ

private lemma one_add_cos_bounds (θ : ℝ) :
    0 ≤ 1 + Real.cos θ ∧ 1 + Real.cos θ ≤ (Real.pi - θ) ^ 2 / 2 := by
  have heq : 1 + Real.cos θ = 2 * Real.sin ((Real.pi - θ) / 2) ^ 2 := by
    have h1 : Real.cos (Real.pi - θ) = 1 - 2 * Real.sin ((Real.pi - θ) / 2) ^ 2 := by
      have h2 := Real.cos_two_mul' ((Real.pi - θ) / 2)
      rw [show 2 * ((Real.pi - θ) / 2) = Real.pi - θ by ring] at h2
      linarith [Real.sin_sq_add_cos_sq ((Real.pi - θ) / 2)]
    rw [Real.cos_pi_sub] at h1; linarith
  refine ⟨by rw [heq]; positivity, ?_⟩
  rw [heq]
  have hs : Real.sin ((Real.pi - θ) / 2) ^ 2 ≤ ((Real.pi - θ) / 2) ^ 2 := by
    rw [← sq_abs (Real.sin _), ← sq_abs ((Real.pi - θ) / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  linarith

private lemma norm_mobius_err_le {P : Param7} {θ : ℝ} {z : ℂ} {d_lo c_lo M_z M_μ M_β : ℝ}
    (hd_lo : 0 < d_lo) (hc_lo : 0 < c_lo) (hccp : c_lo ≤ 1 - |P.1|)
    (hd : d_lo ≤ ‖zPiPP P - zPiMP P‖) (hz : ‖z‖ ≤ M_z) (hμ : |P.2.2.2.2.1| ≤ M_μ)
    (hβ : |P.2.2.1| ≤ M_β) :
    let zm := zPiMP P; let zp := zPiPP P
    let R := (chartA θ - chartA Real.pi : ℂ) * z ^ 2 +
      (chartC P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.2 θ -
        chartC P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.2 Real.pi)
    let D := Complex.normSq (z - zm) + Complex.normSq (z - zp)
    |2 * ((zm - zp) * star (z - zp) * star (z - zm) * R).re / D ^ 2| ≤
      (2 / d_lo) * (M_z ^ 2 + M_μ + M_β / c_lo ^ 2) * |Real.pi - θ| := by
  intro zm zp R D
  have hA_le := abs_chartA_sub_pi_le θ
  have hden : ∀ η : ℝ, c_lo ≤ 1 - P.1 * chartA η := fun η ↦ by
    have h1 : |P.1 * chartA η| ≤ |P.1| := by
      rw [abs_mul, chartA_apply, abs_neg]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one η)
    linarith [(abs_le.mp h1).2]
  have hd1 : 1 - P.1 * chartA θ ≠ 0 := by linarith [hden θ]
  have hd2 : 1 - P.1 * chartA Real.pi ≠ 0 := by linarith [hden Real.pi]
  have hMβ : 0 ≤ M_β := (abs_nonneg P.2.2.1).trans hβ
  have hC_eq : chartC P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.2 θ -
      chartC P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.2 Real.pi =
      (((chartA θ - chartA Real.pi) * P.2.2.2.2.1 : ℝ) : ℂ) + Complex.I *
        (((-P.2.2.1 * P.1 * (chartA θ - chartA Real.pi) /
          ((1 - P.1 * chartA θ) * (1 - P.1 * chartA Real.pi))) : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero,
        chartC_apply]; ring
    · simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, one_mul, zero_mul, zero_add, chartC_apply]
      rw [mul_comm (chartA θ) P.1, mul_comm (chartA Real.pi) P.1]
      field_simp [hd1, hd2]; ring
  have hC_le : ‖chartC P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.2 θ -
      chartC P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.2 Real.pi‖ ≤
      (M_μ + M_β / c_lo ^ 2) * |Real.pi - θ| := by
    rw [hC_eq]
    have hre : ‖(((chartA θ - chartA Real.pi) * P.2.2.2.2.1 : ℝ) : ℂ)‖ ≤ M_μ * |Real.pi - θ| := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul hA_le hμ (abs_nonneg _) (abs_nonneg _)).trans_eq (mul_comm _ _)
    have him : ‖Complex.I * (((-P.2.2.1 * P.1 * (chartA θ - chartA Real.pi) /
        ((1 - P.1 * chartA θ) * (1 - P.1 * chartA Real.pi))) : ℝ) : ℂ)‖ ≤
        M_β / c_lo ^ 2 * |Real.pi - θ| := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_mul, abs_mul, abs_mul, abs_neg,
        abs_of_pos (by linarith [hden θ] : 0 < 1 - P.1 * chartA θ),
        abs_of_pos (by linarith [hden Real.pi] : 0 < 1 - P.1 * chartA Real.pi)]
      have hnum : |P.2.2.1| * |P.1| * |chartA θ - chartA Real.pi| ≤ M_β * 1 * |Real.pi - θ| :=
        mul_le_mul (mul_le_mul hβ (by linarith) (abs_nonneg _) hMβ) hA_le
          (abs_nonneg _) (by positivity)
      have hden_ge : c_lo ^ 2 ≤ (1 - P.1 * chartA θ) * (1 - P.1 * chartA Real.pi) := by
        nlinarith [hden θ, hden Real.pi]
      exact (div_le_div₀ (by positivity) hnum (sq_pos_of_pos hc_lo) hden_ge).trans_eq (by ring)
    exact (norm_add_le _ _).trans ((add_le_add hre him).trans_eq (by ring))
  have h1 : ‖((chartA θ - chartA Real.pi : ℝ) : ℂ) * z ^ 2‖ ≤ M_z ^ 2 * |Real.pi - θ| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    exact (mul_le_mul hA_le (pow_le_pow_left₀ (norm_nonneg _) hz 2)
      (by positivity) (abs_nonneg _)).trans_eq (mul_comm _ _)
  have hR_le : ‖R‖ ≤ (M_z ^ 2 + M_μ + M_β / c_lo ^ 2) * |Real.pi - θ| := by
    dsimp only [R]; rw [← Complex.ofReal_sub]
    exact (norm_add_le _ _).trans ((add_le_add h1 hC_le).trans_eq (by ring))
  have hD_ge : d_lo ^ 2 / 2 ≤ D :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hd_lo.le hd 2) (by norm_num)).trans
      (mobiusRho_denom_ge (P := P) z)
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_ge
  have hamgm : 2 * ‖z - zp‖ * ‖z - zm‖ ≤ D := by
    dsimp [D]; rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    nlinarith [sq_nonneg (‖z - zp‖ - ‖z - zm‖)]
  have hre_le : |((zm - zp) * star (z - zp) * star (z - zm) * R).re| ≤
      ‖zp - zm‖ * ‖z - zp‖ * ‖z - zm‖ * ‖R‖ := by
    refine (Complex.abs_re_le_norm _).trans_eq ?_
    change ‖(zm - zp) * starRingEnd ℂ (z - zp) * starRingEnd ℂ (z - zm) * R‖ = _
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, norm_sub_rev zm zp]
  have hratio : ‖zp - zm‖ / D ≤ 2 / d_lo := by
    rw [div_le_div_iff₀ hD_pos hd_lo]
    have hD_ge' : ‖zp - zm‖ ^ 2 ≤ 2 * D := by linarith [mobiusRho_denom_ge (P := P) z]
    have h2 : ‖zp - zm‖ * d_lo ≤ ‖zp - zm‖ ^ 2 := by nlinarith [norm_nonneg (zp - zm), hd]
    linarith
  have herr_abs : |2 * ((zm - zp) * star (z - zp) * star (z - zm) * R).re / D ^ 2| ≤
      (2 / d_lo) * ‖R‖ := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hD_pos), abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (sq_pos_of_pos hD_pos)]
    calc 2 * |((zm - zp) * star (z - zp) * star (z - zm) * R).re|
        ≤ 2 * (‖zp - zm‖ * ‖z - zp‖ * ‖z - zm‖ * ‖R‖) := by gcongr
      _ = ‖zp - zm‖ * (2 * ‖z - zp‖ * ‖z - zm‖) * ‖R‖ := by ring
      _ ≤ ‖zp - zm‖ * D * ‖R‖ := by gcongr
      _ = (‖zp - zm‖ / D) * ‖R‖ * D ^ 2 := by field_simp [hD_pos.ne']
      _ ≤ (2 / d_lo) * ‖R‖ * D ^ 2 := by gcongr
  exact herr_abs.trans ((mul_le_mul_of_nonneg_left hR_le (by positivity)).trans_eq (by ring))

private lemma continuousAt_gammaPi_of_slitPlane {P₀ : Param7} (hP : P₀.1 ≠ 1)
    (hslit : chartDiscr P₀.2.1 P₀.2.2.1 P₀.1 P₀.2.2.2.1 P₀.2.2.2.2.1 P₀.2.2.2.2.2.1
      P₀.2.2.2.2.2.2 Real.pi ∈ Complex.slitPlane) :
    ContinuousAt gamPiP P₀ :=
  ((cdAt_cpow_half hslit).comp P₀ (cdAt_chartDiscr P₀ Real.pi
    (by simp only [chartA_apply, Real.cos_pi, neg_neg, one_mul]; exact sub_ne_zero.mpr hP.symm))
    ).continuousAt.congr (Eventually.of_forall fun P ↦ by
      simp [gamPiP, gammaPi_apply, chartDiscr_apply, chartA_apply])

private lemma continuousAt_zPiMinus_of_slitPlane {P₀ : Param7} (hP : P₀.1 ≠ 1)
    (hslit : chartDiscr P₀.2.1 P₀.2.2.1 P₀.1 P₀.2.2.2.1 P₀.2.2.2.2.1 P₀.2.2.2.2.2.1
      P₀.2.2.2.2.2.2 Real.pi ∈ Complex.slitPlane) :
    ContinuousAt zPiMP P₀ :=
  ((cdAt_chartB P₀).continuousAt.neg.sub
    ((continuousAt_const : ContinuousAt (fun _ : Param7 ↦ Complex.I) P₀).mul
      (continuousAt_gammaPi_of_slitPlane hP hslit))).mul
    (continuousAt_const : ContinuousAt (fun _ : Param7 ↦ (2 : ℂ)⁻¹) P₀) |>.congr
    (Eventually.of_forall fun P ↦ by simp [zPiMP, zPiMinus_apply, div_eq_mul_inv])

private lemma continuousAt_zPiPlus_of_slitPlane {P₀ : Param7} (hP : P₀.1 ≠ 1)
    (hslit : chartDiscr P₀.2.1 P₀.2.2.1 P₀.1 P₀.2.2.2.1 P₀.2.2.2.2.1 P₀.2.2.2.2.2.1
      P₀.2.2.2.2.2.2 Real.pi ∈ Complex.slitPlane) :
    ContinuousAt zPiPP P₀ :=
  ((cdAt_chartB P₀).continuousAt.neg.add
    ((continuousAt_const : ContinuousAt (fun _ : Param7 ↦ Complex.I) P₀).mul
      (continuousAt_gammaPi_of_slitPlane hP hslit))).mul
    (continuousAt_const : ContinuousAt (fun _ : Param7 ↦ (2 : ℂ)⁻¹) P₀) |>.congr
    (Eventually.of_forall fun P ↦ by simp [zPiPP, zPiPlus_apply, div_eq_mul_inv])

/-- Refined uniform trapping neighborhood supplying parameter bounds (`|c_p| ≤ 1/2`, `0 < α`,
`d₀/2 ≤ ‖z^\pi_+ - z^\pi_-‖ ≤ 2 d₀`) and uniform fiber bounds `‖z(ξ)‖ ≤ M_z` on `[T₀, ∞)`. -/
private lemma exists_uniform_rightFlow_trapping_refined {α₀ β₀ h₀ μ₀ : ℝ}
    (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀_lo : 2 * Real.sqrt (-μ₀) / α₀ ≤ s0Param α₀ β₀ h₀ μ₀) :
    let P₀ := baseParam7 α₀ β₀ h₀ μ₀
    ∃ δP > 0, ∃ δx > 0, ∃ T₀ ≥ 0, ∃ ρ₀ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∃ cθ > 0, ∃ C_tr > 0, ∃ c_q > 0, ∃ d_lo > 0, ∃ M_z > 0, ∃ M_μ > 0, ∃ M_β > 0,
        ∀ P ∈ Metric.ball P₀ δP,
          (|P.1| ≤ 1 / 2 ∧ 0 < P.2.1 ∧ |P.2.2.2.2.1| ≤ M_μ ∧ |P.2.2.1| ≤ M_β ∧
            d_lo ≤ ‖zPiPP P - zPiMP P‖ ∧ zPiPP P ≠ zPiMP P) ∧
          (P.2.2.2.2.2.2 ≤ betaMinus P.2.2.1 P.1 / P.2.1 + P.2.2.2.2.2.1 ^ 2 / 2 →
            ∀ x₀ ∈ Metric.ball (homDWProfile μ₀ 1 0) δx,
              (∀ ξ ≥ 0,
                HasDerivAt (rightFlowSol P x₀) (c2FieldP P (rightFlowSol P x₀ ξ)) ξ ∧
                ContDiffAt ℝ (⊤ : ℕ∞)
                  (fun q : Param7 × (ℝ × ℝ × ℝ) × ℝ ↦ rightFlowSol q.1 q.2.1 q.2.2)
                  (P, x₀, ξ)) ∧
              (∀ ξ ≥ 0, (rightFlowSol P x₀ ξ).1 ∈ Set.Ioo 0 Real.pi) ∧
              Tendsto (fun ξ ↦ (rightFlowSol P x₀ ξ).1) atTop (𝓝 Real.pi) ∧
              (∀ ξ ≥ T₀, 0 < Real.pi - (rightFlowSol P x₀ ξ).1 ∧
                Real.pi - (rightFlowSol P x₀ ξ).1 ≤ C_tr * Real.exp (-cθ * ξ)) ∧
              (∀ ξ ≥ T₀,
                mobiusRho P ((rightFlowSol P x₀ ξ).2.1 +
                  Complex.I * (rightFlowSol P x₀ ξ).2.2) ≤ ρ₀ ∧
                (rightFlowSol P x₀ ξ).2.2 ≤ P.2.2.2.2.2.1 / 2 - c_q ∧
                ‖((rightFlowSol P x₀ ξ).2.1 : ℂ) +
                  Complex.I * ((rightFlowSol P x₀ ξ).2.2 : ℂ)‖ ≤ M_z)) := by
  intro P₀
  obtain ⟨δP0, hδP0, δx, hδx, T₀, hT₀, ρ₀, hρ₀, cθ, hcθ, C_tr, hC_tr, c_q, hc_q, htrap⟩ :=
    exists_uniform_rightFlow_trapping hα₀ hμ₀ hs₀_lo
  set κ₀ := Real.sqrt (-μ₀); set s₀ := s0Param α₀ β₀ h₀ μ₀; set Ω₀ := omega0Param α₀ β₀ h₀
  have hP0_eq : P₀ = (0, α₀, β₀, h₀, μ₀, s₀, Ω₀) := baseParam7_apply α₀ β₀ h₀ μ₀
  have hκ₀ : 0 < κ₀ := Real.sqrt_pos.mpr (by linarith)
  have hs₀ : 0 < s₀ := lt_of_lt_of_le (div_pos (by positivity) hα₀) hs₀_lo
  have hroot_g : gammaPi α₀ β₀ 0 h₀ μ₀ s₀ Ω₀ =
      (s₀ : ℂ) - Complex.I * ((α₀ * s₀ - 2 * κ₀ : ℝ) : ℂ) := by
    have hr := (sq_mem_slitPlane_and_cpow_half
      (w := (s₀ : ℂ) - Complex.I * ((α₀ * s₀ - 2 * κ₀ : ℝ) : ℂ)) (by simpa using hs₀)).2
    rw [gammaPi_apply, show 4 * chartC α₀ β₀ 0 h₀ μ₀ Ω₀ Real.pi - chartB α₀ s₀ ^ 2 =
      chartDiscr α₀ β₀ 0 h₀ μ₀ s₀ Ω₀ Real.pi by simp [chartDiscr_apply],
      chartDiscr_pi_base_eq_sq hμ₀, hr]
  have hzm₀ : zPiMP P₀ = (κ₀ : ℂ) := by
    change zPiMinus P₀.2.1 P₀.2.2.1 P₀.1 P₀.2.2.2.1 P₀.2.2.2.2.1 P₀.2.2.2.2.2.1 P₀.2.2.2.2.2.2 = _
    rw [hP0_eq, zPiMinus_apply, hroot_g, chartB_apply]; apply Complex.ext <;> simp
  have hzp₀ : zPiPP P₀ = ((α₀ * s₀ - κ₀ : ℝ) : ℂ) + Complex.I * (s₀ : ℂ) := by
    change zPiPlus P₀.2.1 P₀.2.2.1 P₀.1 P₀.2.2.2.1 P₀.2.2.2.2.1 P₀.2.2.2.2.2.1 P₀.2.2.2.2.2.2 = _
    rw [hP0_eq, zPiPlus_apply, hroot_g, chartB_apply]; apply Complex.ext <;> simp; ring
  set d₀ := ‖zPiPP P₀ - zPiMP P₀‖
  have hd₀ : 0 < d₀ := by
    have hge : s₀ ≤ d₀ := by
      dsimp [d₀]; rw [hzp₀, hzm₀]
      simpa [abs_of_pos hs₀] using Complex.abs_im_le_norm
        (((α₀ * s₀ - κ₀ : ℝ) : ℂ) + Complex.I * (s₀ : ℂ) - (κ₀ : ℂ))
    exact lt_of_lt_of_le hs₀ hge
  have hslit₀ : chartDiscr P₀.2.1 P₀.2.2.1 P₀.1 P₀.2.2.2.1 P₀.2.2.2.2.1 P₀.2.2.2.2.2.1
      P₀.2.2.2.2.2.2 Real.pi ∈ Complex.slitPlane := by
    simpa [hP0_eq, s₀, Ω₀] using chartDiscr_pi_mem_slitPlane hμ₀ hs₀
  have hcd_zm := continuousAt_zPiMinus_of_slitPlane (by simp [P₀]) hslit₀
  have hcd_zp := continuousAt_zPiPlus_of_slitPlane (by simp [P₀]) hslit₀
  let M_μ : ℝ := |μ₀| + 1; let M_β : ℝ := |β₀| + 1
  let k₀ : ℝ := Real.sqrt (ρ₀ / (1 - ρ₀))
  have hk₀_lt : k₀ < 1 := (Real.sqrt_lt' zero_lt_one).mpr
    (by simpa using (div_lt_one (by linarith [hρ₀.2])).mpr (by linarith [hρ₀.2]))
  let M_z : ℝ := (k₀ / (1 - k₀)) * (2 * d₀) + κ₀ + 1
  have hM_z : 0 < M_z := by
    have : 0 ≤ (k₀ / (1 - k₀)) * (2 * d₀) :=
      mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (sub_pos.mpr hk₀_lt).le) (by positivity)
    linarith
  have hP_ev : ∀ᶠ P : Param7 in 𝓝 P₀,
      |P.1| ≤ 1 / 2 ∧ 0 < P.2.1 ∧ |P.2.2.2.2.1| ≤ M_μ ∧ |P.2.2.1| ≤ M_β ∧
      d₀ / 2 ≤ ‖zPiPP P - zPiMP P‖ ∧ ‖zPiPP P - zPiMP P‖ ≤ 2 * d₀ ∧
      ‖zPiMP P‖ ≤ κ₀ + 1 := by
    have hd_c : ContinuousAt (fun P : Param7 ↦ ‖zPiPP P - zPiMP P‖) P₀ := (hcd_zp.sub hcd_zm).norm
    have hzm_n : ‖zPiMP P₀‖ < κ₀ + 1 := by
      rw [hzm₀, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ₀]; linarith
    filter_upwards [
      ((by fun_prop : ContinuousAt (fun P : Param7 ↦ |P.1|) P₀).eventually
        (Iio_mem_nhds (by simp [P₀] : |P₀.1| < 1 / 2))).mono fun _ h ↦ h.le,
      (by fun_prop : ContinuousAt (fun P : Param7 ↦ P.2.1) P₀).eventually
        (Ioi_mem_nhds (by simpa [hP0_eq] using hα₀ : 0 < P₀.2.1)),
      ((by fun_prop : ContinuousAt (fun P : Param7 ↦ |P.2.2.2.2.1|) P₀).eventually
        (Iio_mem_nhds (by simp [hP0_eq, M_μ] : |P₀.2.2.2.2.1| < M_μ))).mono fun _ h ↦ h.le,
      ((by fun_prop : ContinuousAt (fun P : Param7 ↦ |P.2.2.1|) P₀).eventually
        (Iio_mem_nhds (by simp [hP0_eq, M_β] : |P₀.2.2.1| < M_β))).mono fun _ h ↦ h.le,
      (hd_c.eventually (Ioi_mem_nhds (half_lt_self hd₀ : d₀ / 2 < d₀))).mono fun _ h ↦ h.le,
      (hd_c.eventually (Iio_mem_nhds (lt_two_mul_self hd₀ : d₀ < 2 * d₀))).mono fun _ h ↦ h.le,
      (hcd_zm.norm.eventually (Iio_mem_nhds hzm_n)).mono fun _ h ↦ h.le]
      with P h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨δP1, hδP1, hP_ball⟩ := Metric.eventually_nhds_iff_ball.mp hP_ev
  refine ⟨min δP0 δP1, lt_min hδP0 hδP1, δx, hδx, T₀, hT₀, ρ₀, hρ₀, cθ, hcθ, C_tr, hC_tr,
    c_q, hc_q, d₀ / 2, half_pos hd₀, M_z, hM_z, M_μ, by positivity, M_β, by positivity,
    fun P hP ↦ ?_⟩
  have hP0_m : P ∈ Metric.ball P₀ δP0 :=
    Metric.mem_ball.mpr ((Metric.mem_ball.mp hP).trans_le (min_le_left _ _))
  have hP1_m : P ∈ Metric.ball P₀ δP1 :=
    Metric.mem_ball.mpr ((Metric.mem_ball.mp hP).trans_le (min_le_right _ _))
  obtain ⟨hccp, hαP, hμP, hβP, hd_loP, hd_hiP, hzmP⟩ := hP_ball P hP1_m
  have hneP : zPiPP P ≠ zPiMP P := fun heq ↦ by
    have : 0 < ‖zPiPP P - zPiMP P‖ := lt_of_lt_of_le (half_pos hd₀) hd_loP
    rw [heq, sub_self, norm_zero] at this; linarith
  refine ⟨⟨hccp, hαP, hμP, hβP, hd_loP, hneP⟩, fun hΩP x₀ hx₀ ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := htrap P hP0_m hΩP x₀ hx₀
  refine ⟨h1, h2, h3, h4, fun ξ hξ ↦ ⟨(h5 ξ hξ).1, (h5 ξ hξ).2.1, ?_⟩⟩
  set zξ : ℂ := ((rightFlowSol P x₀ ξ).2.1 : ℂ) + Complex.I * ((rightFlowSol P x₀ ξ).2.2 : ℂ)
  have hsub := norm_sub_zPiMinus_le_of_mobiusRho_lt_half hρ₀.1.le hρ₀.2 hneP (h5 ξ hξ).1
  have hsub' : ‖zξ - zPiMP P‖ ≤ (k₀ / (1 - k₀)) * (2 * d₀) :=
    hsub.trans (mul_le_mul_of_nonneg_left hd_hiP
      (div_nonneg (Real.sqrt_nonneg _) (sub_pos.mpr hk₀_lt).le))
  calc ‖zξ‖ = ‖(zξ - zPiMP P) + zPiMP P‖ := by ring_nf
    _ ≤ ‖zξ - zPiMP P‖ + ‖zPiMP P‖ := norm_add_le _ _
    _ ≤ M_z := by dsimp [M_z]; linarith

/-! ### 2. Codimension-0 Right Asymptotics (`Ω < β⁻/α + s²/2`) -/

/-- Sign of `Im γ^\pi`: when $\alpha > 0$ and $\Omega < \beta^- / \alpha + s^2 / 2$,
$\mathrm{Im}\,\gamma^\pi < 0$. -/
theorem gammaPi_im_neg_of_lt {α β ccp h μ s Ω : ℝ} (hα : 0 < α)
    (hΩ : Ω < betaMinus β ccp / α + s ^ 2 / 2) :
    (gammaPi α β ccp h μ s Ω).im < 0 := by
  rw [← chartGamma_pi, chartGamma_apply, cpow_half_im_neg_iff,
    (chartDiscr_pi_re_im (β := β) (ccp := ccp) (h := h) (μ := μ) (s := s) (Ω := Ω) hα.ne').2]
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hΩ)

/-- Opposite sign of `Im γ^\pi`: when $\alpha > 0$ and $\Omega > \beta^- / \alpha + s^2 / 2$,
$\mathrm{Im}\,\gamma^\pi > 0$. -/
theorem gammaPi_im_pos_of_gt {α β ccp h μ s Ω : ℝ} (hα : 0 < α)
    (hΩ : betaMinus β ccp / α + s ^ 2 / 2 < Ω) :
    0 < (gammaPi α β ccp h μ s Ω).im := by
  rw [← chartGamma_pi, chartGamma_apply, cpow_half_im_pos_iff]
  left
  rw [(chartDiscr_pi_re_im (β := β) (ccp := ccp) (h := h) (μ := μ) (s := s) (Ω := Ω) hα.ne').2]
  exact mul_pos (by positivity) (sub_pos.mpr hΩ)

/-- Exponential damping of `mobiusRho` when $\mathrm{Im}\,\gamma^\pi < 0$ along a trapped forward
solution: `mobiusRho → 0`, `u → ZPiMinus`, and `|q|` has a finite limit at $+\infty$. -/
theorem tendsto_mobiusRho_zero_of_im_neg {P : Param7} {u : ℝ → ℝ × ℝ × ℝ}
    {T₀ ρ₀ cθ C_tr d_lo M_z M_μ M_β : ℝ}
    (hT₀ : 0 ≤ T₀) (hρ₀ : ρ₀ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hcθ : 0 < cθ) (hC_tr : 0 < C_tr)
    (hd_lo : 0 < d_lo) (hccp : |P.1| ≤ 1 / 2) (hμ : |P.2.2.2.2.1| ≤ M_μ) (hβ : |P.2.2.1| ≤ M_β)
    (hd : d_lo ≤ ‖zPiPlus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 -
      zPiMinus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2‖)
    (hγ : (gammaPi P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2).im < 0)
    (hsol : ∀ ξ ≥ T₀, HasDerivAt u (coherent2Field P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1
      P.2.2.2.2.2.1 P.2.2.2.2.2.2 (u ξ)) ξ)
    (hθ_lim : Tendsto (fun ξ ↦ (u ξ).1) atTop (𝓝 Real.pi))
    (hθ_exp : ∀ ξ ≥ T₀, 0 < Real.pi - (u ξ).1 ∧ Real.pi - (u ξ).1 ≤ C_tr * Real.exp (-cθ * ξ))
    (hρ_le : ∀ ξ ≥ T₀, mobiusRho P ((u ξ).2.1 + Complex.I * (u ξ).2.2) ≤ ρ₀)
    (hz_le : ∀ ξ ≥ T₀, ‖((u ξ).2.1 : ℂ) + Complex.I * ((u ξ).2.2 : ℂ)‖ ≤ M_z) :
    Tendsto (fun ξ ↦ mobiusRho P ((u ξ).2.1 + Complex.I * (u ξ).2.2)) atTop (𝓝 0) ∧
      Tendsto u atTop
        (𝓝 (ZPiMinus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2)) ∧
      HasAbsLimitInExtReal (fun ξ ↦ (u ξ).2.2) atTop := by
  have hne : zPiPP P ≠ zPiMP P := fun heq ↦ by
    have : 0 < ‖zPiPP P - zPiMP P‖ := lt_of_lt_of_le hd_lo hd
    rw [heq, sub_self, norm_zero] at this; linarith
  let z : ℝ → ℂ := fun ξ ↦ ((u ξ).2.1 : ℂ) + Complex.I * ((u ξ).2.2 : ℂ)
  let ρ : ℝ → ℝ := fun ξ ↦ mobiusRho P (z ξ)
  let lam : ℝ := -(gamPiP P).im
  have hlam : 0 < lam := neg_pos.mpr hγ
  let r : ℝ := min (lam / 2) cθ
  have hr_pos : 0 < r := lt_min (half_pos hlam) hcθ
  have hlam_r : 0 < lam - r := by linarith [min_le_left (lam / 2) cθ]
  let C_err : ℝ := (2 / d_lo) * (M_z ^ 2 + M_μ + M_β / (1 / 2 : ℝ) ^ 2)
  have hMμ_nn : 0 ≤ M_μ := (abs_nonneg _).trans hμ
  have hMβ_nn : 0 ≤ M_β := (abs_nonneg _).trans hβ
  have hC_err_nn : 0 ≤ C_err := by positivity
  let C_E : ℝ := C_err * C_tr
  have hC_E_nn : 0 ≤ C_E := mul_nonneg hC_err_nn hC_tr.le
  let B : ℝ := C_E / (lam - r)
  let W : ℝ → ℝ := fun ξ ↦ ρ ξ - B * Real.exp (-r * ξ)
  let Rf : ℝ → ℂ := fun ξ ↦ (chartA (u ξ).1 - chartA Real.pi : ℂ) * z ξ ^ 2 +
    (chartC P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.2 (u ξ).1 -
      chartC P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.2 Real.pi)
  let Df : ℝ → ℝ := fun ξ ↦ Complex.normSq (z ξ - zPiMP P) + Complex.normSq (z ξ - zPiPP P)
  let W' : ℝ → ℝ := fun ξ ↦
    2 * (gamPiP P).im * ρ ξ * (1 - ρ ξ) +
      2 * ((zPiMP P - zPiPP P) * star (z ξ - zPiPP P) * star (z ξ - zPiMP P) * Rf ξ).re /
        Df ξ ^ 2 +
      B * r * Real.exp (-r * ξ)
  have hWd : ∀ ξ ≥ T₀, HasDerivAt W (W' ξ) ξ := fun ξ hξ ↦ by
    have hρd := hasDerivAt_mobiusRho hne (hsol ξ hξ)
    have hexp : HasDerivAt (fun η ↦ B * Real.exp (-r * η)) (-(B * r * Real.exp (-r * ξ))) ξ := by
      have hid : HasDerivAt (fun η ↦ -r * η) (-r) ξ := by
        simpa using (hasDerivAt_id ξ).const_mul (-r)
      exact (hid.exp.const_mul B).congr_deriv (by ring)
    exact (hρd.sub hexp).congr_deriv (by dsimp [W']; ring)
  have hW_le : ∀ ξ ≥ T₀, W' ξ ≤ -lam * W ξ := fun ξ hξ ↦ by
    have hρ_nn : 0 ≤ ρ ξ := mobiusRho_nonneg P (z ξ)
    have h1m : 1 / 2 ≤ 1 - ρ ξ := by linarith [hρ_le ξ hξ, hρ₀.2]
    have hmain : 2 * (gamPiP P).im * ρ ξ * (1 - ρ ξ) ≤ -lam * ρ ξ := by
      have hprod : 0 ≤ 2 * ρ ξ := by linarith
      have h1 : 2 * ρ ξ * (1 / 2) ≤ 2 * ρ ξ * (1 - ρ ξ) := mul_le_mul_of_nonneg_left h1m hprod
      have h2 := mul_le_mul_of_nonpos_left h1 hγ.le
      dsimp [lam]; linarith
    have herr := norm_mobius_err_le (θ := (u ξ).1) (z := z ξ) hd_lo (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith) hd (hz_le ξ hξ) hμ hβ
    have hθ_abs : |Real.pi - (u ξ).1| = Real.pi - (u ξ).1 := abs_of_pos (hθ_exp ξ hξ).1
    have herr_exp : 2 * ((zPiMP P - zPiPP P) * star (z ξ - zPiPP P) *
          star (z ξ - zPiMP P) * Rf ξ).re / Df ξ ^ 2 ≤ C_E * Real.exp (-r * ξ) := by
      have hle1 : 2 * ((zPiMP P - zPiPP P) * star (z ξ - zPiPP P) *
            star (z ξ - zPiMP P) * Rf ξ).re / Df ξ ^ 2 ≤ C_err * (Real.pi - (u ξ).1) := by
        have := (le_abs_self _).trans herr; rwa [hθ_abs] at this
      have hle2 : C_err * (Real.pi - (u ξ).1) ≤ C_E * Real.exp (-cθ * ξ) := by
        rw [show C_E * Real.exp (-cθ * ξ) = C_err * (C_tr * Real.exp (-cθ * ξ)) by
          dsimp only [C_E]; ring]
        exact mul_le_mul_of_nonneg_left (hθ_exp ξ hξ).2 hC_err_nn
      have hexp_le : Real.exp (-cθ * ξ) ≤ Real.exp (-r * ξ) :=
        Real.exp_le_exp.mpr (by nlinarith [min_le_right (lam / 2) cθ, hT₀.trans hξ])
      exact hle1.trans (hle2.trans (mul_le_mul_of_nonneg_left hexp_le hC_E_nn))
    have hBr : C_E + B * r = lam * B := by dsimp [B]; field_simp [hlam_r.ne']; ring
    dsimp only [W', W]
    have hsum : (C_E + B * r) * Real.exp (-r * ξ) = lam * (B * Real.exp (-r * ξ)) := by
      rw [hBr]; ring
    linarith
  have hW_bound : ∀ ξ ≥ T₀, W ξ ≤ W T₀ * Real.exp (-lam * (ξ - T₀)) := fun ξ hξ ↦
    ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (fun s hs ↦ (hWd s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hWd s hs).hasDerivWithinAt)
      (fun s hs ↦ hW_le s hs) hξ
  have hρ_lim : Tendsto ρ atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun ξ ↦ W T₀ * Real.exp (-lam * (ξ - T₀)) + B * Real.exp (-r * ξ))
      (eventually_ge_atTop T₀ |>.mono fun ξ _ ↦ mobiusRho_nonneg P (z ξ))
      (eventually_ge_atTop T₀ |>.mono fun ξ hξ ↦ by dsimp [W] at hW_bound; linarith [hW_bound ξ hξ])
      ?_
    have h1 : Tendsto (fun ξ ↦ W T₀ * Real.exp (-lam * (ξ - T₀))) atTop (𝓝 0) := by
      have hsub : Tendsto (fun ξ ↦ -lam * (ξ - T₀)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos hlam)
          (tendsto_atTop_add_const_right atTop (-T₀) tendsto_id)
      simpa using (Real.tendsto_exp_atBot.comp hsub).const_mul (W T₀)
    have h2 : Tendsto (fun ξ ↦ B * Real.exp (-r * ξ)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos hr_pos) tendsto_id)).const_mul B
    simpa using h1.add h2
  have hz_lim : Tendsto z atTop (𝓝 (zPiMP P)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let kFn : ℝ → ℝ := fun ξ ↦ Real.sqrt (ρ ξ / (1 - ρ ξ))
    have hk_lim : Tendsto kFn atTop (𝓝 0) := by
      have hq : Tendsto (fun ξ ↦ ρ ξ / (1 - ρ ξ)) atTop (𝓝 0) := by
        convert hρ_lim.div ((tendsto_const_nhds (x := (1 : ℝ))).sub hρ_lim) (by norm_num) using 1
        norm_num
      simpa [kFn, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hq
    have hrat_lim : Tendsto (fun ξ ↦ (kFn ξ / (1 - kFn ξ)) * ‖zPiPP P - zPiMP P‖) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun ξ ↦ kFn ξ / (1 - kFn ξ)) atTop (𝓝 0) := by
        convert hk_lim.div ((tendsto_const_nhds (x := (1 : ℝ))).sub hk_lim) (by norm_num) using 1
        norm_num
      simpa using hdiv.mul_const ‖zPiPP P - zPiMP P‖
    exact squeeze_zero' (eventually_ge_atTop T₀ |>.mono fun ξ _ ↦ norm_nonneg _)
      (eventually_ge_atTop T₀ |>.mono fun ξ hξ ↦
        norm_sub_zPiMinus_le_of_mobiusRho_lt_half (mobiusRho_nonneg P (z ξ))
          ((hρ_le ξ hξ).trans_lt hρ₀.2) hne le_rfl) hrat_lim
  have hp_lim : Tendsto (fun ξ ↦ (u ξ).2.1) atTop (𝓝 (zPiMP P).re) := by
    convert (Complex.continuous_re.tendsto _).comp hz_lim using 1; funext ξ; simp [z]
  have hq_lim : Tendsto (fun ξ ↦ (u ξ).2.2) atTop (𝓝 (zPiMP P).im) := by
    convert (Complex.continuous_im.tendsto _).comp hz_lim using 1; funext ξ; simp [z]
  refine ⟨hρ_lim, ?_, (hasAbsLimitInExtReal_iff _ _).mpr
    (Or.inl ⟨|(zPiMP P).im|, (continuous_abs.tendsto _).comp hq_lim⟩)⟩
  rw [ZPiMinus_apply]
  exact hθ_lim.prodMk_nhds (hp_lim.prodMk_nhds hq_lim)

/-- Uniform codimension-0 forward convergence theorem for `rightFlowSol` in the regime
$2\sqrt{-\mu_0}/\alpha_0 \le s_0$ and $\Omega < \beta^- / \alpha + s^2 / 2$: every nearby
trajectory extends $C^\infty$-smoothly to $[0, \infty)$, stays in $\theta \in (0, \pi)$,
converges to `ZPiMinus`, and is flat at $+\infty$. -/
theorem rightFlow_codim0_limit {α₀ β₀ h₀ μ₀ : ℝ}
    (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀_lo : 2 * Real.sqrt (-μ₀) / α₀ ≤ s0Param α₀ β₀ h₀ μ₀) :
    let P₀ := baseParam7 α₀ β₀ h₀ μ₀
    ∃ δP > 0, ∃ δx > 0, ∃ T₀ ≥ 0, ∃ cθ > 0, ∃ C_tr > 0, ∃ c_q > 0,
      ∀ P ∈ Metric.ball P₀ δP,
        P.2.2.2.2.2.2 < betaMinus P.2.2.1 P.1 / P.2.1 + P.2.2.2.2.2.1 ^ 2 / 2 →
        ∀ x₀ ∈ Metric.ball (homDWProfile μ₀ 1 0) δx,
          (∀ ξ ≥ 0,
            HasDerivAt (rightFlowSol P x₀)
              (coherent2Field P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1
                P.2.2.2.2.2.2 (rightFlowSol P x₀ ξ)) ξ ∧
            ContDiffAt ℝ (⊤ : ℕ∞)
              (fun q : Param7 × (ℝ × ℝ × ℝ) × ℝ ↦ rightFlowSol q.1 q.2.1 q.2.2)
              (P, x₀, ξ)) ∧
          (∀ ξ ≥ 0, (rightFlowSol P x₀ ξ).1 ∈ Set.Ioo 0 Real.pi) ∧
          (∀ ξ ≥ T₀, 0 < Real.pi - (rightFlowSol P x₀ ξ).1 ∧
            Real.pi - (rightFlowSol P x₀ ξ).1 ≤ C_tr * Real.exp (-cθ * ξ)) ∧
          (∀ ξ ≥ T₀, (rightFlowSol P x₀ ξ).2.2 ≤ P.2.2.2.2.2.1 / 2 - c_q) ∧
          Tendsto (rightFlowSol P x₀) atTop
            (𝓝 (ZPiMinus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1
              P.2.2.2.2.2.2)) ∧
          HasAbsLimitInExtReal (fun ξ ↦ (rightFlowSol P x₀ ξ).2.2) atTop := by
  intro P₀
  obtain ⟨δP, hδP, δx, hδx, T₀, hT₀, ρ₀, hρ₀, cθ, hcθ, C_tr, hC_tr, c_q, hc_q,
    d_lo, hd_lo, M_z, _, M_μ, _, M_β, _, href⟩ :=
    exists_uniform_rightFlow_trapping_refined hα₀ hμ₀ hs₀_lo
  refine ⟨δP, hδP, δx, hδx, T₀, hT₀, cθ, hcθ, C_tr, hC_tr, c_q, hc_q,
    fun P hP hΩ x₀ hx₀ ↦ ?_⟩
  obtain ⟨⟨hccp, hαP, hμP, hβP, hd_loP, _⟩, htr⟩ := href P hP
  obtain ⟨hsol, hθ_Ioo, hθ_lim, hθ_exp, htr_all⟩ := htr hΩ.le x₀ hx₀
  have hγ : (gamPiP P).im < 0 := gammaPi_im_neg_of_lt hαP hΩ
  obtain ⟨_, hu_lim, hflat⟩ := tendsto_mobiusRho_zero_of_im_neg hT₀ hρ₀ hcθ hC_tr hd_lo hccp hμP
    hβP hd_loP hγ (fun ξ hξ ↦ (hsol ξ (hT₀.trans hξ)).1) hθ_lim hθ_exp
    (fun ξ hξ ↦ (htr_all ξ hξ).1) (fun ξ hξ ↦ (htr_all ξ hξ).2.2)
  exact ⟨hsol, hθ_Ioo, hθ_exp, fun ξ hξ ↦ (htr_all ξ hξ).2.1, hu_lim, hflat⟩

/-! ### 3. Center-Case Hamiltonian Identities, Derivative Bounds, and Flatness Dichotomy -/

/-- Exact center-case algebraic identities for `gammaPi`, `ZPiMinus`, `hamiltonianPi`, and
`hamiltonianPiDiff`: when $\alpha > 0$, $\Omega = \beta^- / \alpha + s^2/2$, and
$\Omega < h + \mu + \frac{s^2}{4}(1 - \alpha^2)$, letting
$r = \sqrt{h + \mu + \frac{s^2}{4}(1 - \alpha^2) - \Omega} > 0$, we have
$\gamma^\pi = 2r$, $Z^\pi_- = (\pi, \alpha s / 2, s / 2 - r)$, $H^\pi(Z^\pi_-) = -2r$, and
$\tilde{H}(p, q) = -\frac{(p - \alpha s / 2)^2 + (q - (s / 2 - r))^2}{s / 2 - q}$ for all
$q \neq s / 2$. -/
theorem center_hamiltonianPiDiff_eq {α β ccp h μ s Ω : ℝ} (hα : 0 < α)
    (hΩ : Ω = betaMinus β ccp / α + s ^ 2 / 2)
    (hcenter : Ω < h + μ + s ^ 2 / 4 * (1 - α ^ 2)) :
    let r := Real.sqrt (h + μ + s ^ 2 / 4 * (1 - α ^ 2) - Ω)
    0 < r ∧
      gammaPi α β ccp h μ s Ω = ((2 * r : ℝ) : ℂ) ∧
      (ZPiMinus α β ccp h μ s Ω).2 = (α * s / 2, s / 2 - r) ∧
      hamiltonianPi α β ccp h μ s (ZPiMinus α β ccp h μ s Ω).2.1
        (ZPiMinus α β ccp h μ s Ω).2.2 = -2 * r ∧
      ∀ p q : ℝ, q ≠ s / 2 →
        hamiltonianPiDiff α β ccp h μ s Ω p q =
          -((p - α * s / 2) ^ 2 + (q - (s / 2 - r)) ^ 2) / (s / 2 - q) := by
  intro r
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (sub_pos.mpr hcenter)
  have hr_sq : r ^ 2 = h + μ + s ^ 2 / 4 * (1 - α ^ 2) - Ω :=
    Real.sq_sqrt (sub_pos.mpr hcenter).le
  obtain ⟨hre_d, him_d⟩ := chartDiscr_pi_re_im (β := β) (ccp := ccp) (h := h) (μ := μ)
    (s := s) (Ω := Ω) hα.ne'
  have him0 : (chartDiscr α β ccp h μ s Ω Real.pi).im = 0 := by rw [him_d, hΩ]; ring
  have hre_eq : (chartDiscr α β ccp h μ s Ω Real.pi).re = (2 * r) ^ 2 := by
    rw [hre_d]; linarith
  have hγ : gammaPi α β ccp h μ s Ω = ((2 * r : ℝ) : ℂ) := by
    rw [← chartGamma_pi, chartGamma_apply,
      cpow_half_eq_ofReal_sqrt him0 (by rw [hre_eq]; positivity),
      hre_eq, Real.sqrt_sq (by positivity)]
  have hZ2 : (ZPiMinus α β ccp h μ s Ω).2 = (α * s / 2, s / 2 - r) := by
    rw [ZPiMinus_apply, zPiMinus_apply, chartB_apply, hγ]
    ext <;> simp; ring
  have hH_num : ∀ p q : ℝ,
      p ^ 2 + q ^ 2 - α * s * p - s * q + h - betaMinus β ccp / α + μ =
        (p - α * s / 2) ^ 2 + (q - s / 2) ^ 2 + r ^ 2 := fun p q ↦ by
    linarith [hΩ, hr_sq]
  have hH_at : hamiltonianPi α β ccp h μ s (ZPiMinus α β ccp h μ s Ω).2.1
      (ZPiMinus α β ccp h μ s Ω).2.2 = -2 * r := by
    rw [show (ZPiMinus α β ccp h μ s Ω).2.1 = α * s / 2 from congrArg Prod.fst hZ2,
      show (ZPiMinus α β ccp h μ s Ω).2.2 = s / 2 - r from congrArg Prod.snd hZ2,
      hamiltonianPi_apply, hH_num]
    have hden : s / 2 - r - s / 2 ≠ 0 := by linarith
    field_simp [hden]; ring
  refine ⟨hr_pos, hγ, hZ2, hH_at, fun p q hq_ne ↦ ?_⟩
  rw [hamiltonianPiDiff_apply, hH_at, hamiltonianPi_apply, hH_num]
  have hden2 : s / 2 - q ≠ 0 := sub_ne_zero.mpr hq_ne.symm
  rw [show q - s / 2 = -(s / 2 - q) by ring, div_neg, eq_div_iff hden2,
    sub_mul, neg_mul, div_mul_cancel₀ _ hden2]
  ring

/-- Exact partial derivative $\partial_p H^\pi(p, q) = \frac{2(p - \alpha s / 2)}{q - s / 2}$ for
$q \neq s / 2$. -/
theorem hasDerivAt_hamiltonianPi_p {α β ccp h μ s p q : ℝ} (hq : q ≠ s / 2) :
    HasDerivAt (fun p' ↦ hamiltonianPi α β ccp h μ s p' q)
      (2 * (p - α * s / 2) / (q - s / 2)) p := by
  simp_rw [hamiltonianPi_apply]
  have hnum : HasDerivAt
      (fun p' ↦ p' ^ 2 + q ^ 2 - α * s * p' - s * q + h - betaMinus β ccp / α + μ)
      (2 * p - α * s) p := by
    have h1 := ((hasDerivAt_pow 2 p).add_const (q ^ 2)).sub ((hasDerivAt_id p).const_mul (α * s))
    exact (((h1.sub_const (s * q)).add_const h).sub_const (betaMinus β ccp / α)).add_const μ
      |>.congr_deriv (by ring)
  exact (hnum.div_const (q - s / 2)).congr_deriv (by
    have hden : q - s / 2 ≠ 0 := sub_ne_zero.mpr hq
    field_simp [hden])

/-- Exact partial derivative
$\partial_q H^\pi(p, q) = \frac{-(p - \alpha s / 2)^2 + (q - s / 2)^2 - r^2}{(q - s / 2)^2}$
in the center case for $q \neq s / 2$. -/
theorem hasDerivAt_hamiltonianPi_q {α β ccp h μ s Ω p q : ℝ}
    (hΩ : Ω = betaMinus β ccp / α + s ^ 2 / 2)
    (hcenter : Ω < h + μ + s ^ 2 / 4 * (1 - α ^ 2)) (hq : q ≠ s / 2) :
    let r := Real.sqrt (h + μ + s ^ 2 / 4 * (1 - α ^ 2) - Ω)
    HasDerivAt (fun q' ↦ hamiltonianPi α β ccp h μ s p q')
      ((-(p - α * s / 2) ^ 2 + (q - s / 2) ^ 2 - r ^ 2) / (q - s / 2) ^ 2) q := by
  intro r
  have hr_sq : r ^ 2 = h + μ + s ^ 2 / 4 * (1 - α ^ 2) - Ω :=
    Real.sq_sqrt (sub_pos.mpr hcenter).le
  have hden : q - s / 2 ≠ 0 := sub_ne_zero.mpr hq
  simp_rw [hamiltonianPi_apply]
  have hnum : HasDerivAt
      (fun q' ↦ p ^ 2 + q' ^ 2 - α * s * p - s * q' + h - betaMinus β ccp / α + μ)
      (2 * q - s) q := by
    have h1 := (((hasDerivAt_pow 2 q).const_add (p ^ 2)).sub_const (α * s * p)).sub
      ((hasDerivAt_id' q).const_mul s)
    exact ((h1.add_const h).sub_const (betaMinus β ccp / α)).add_const μ |>.congr_deriv (by ring)
  refine (hnum.div ((hasDerivAt_id' q).sub_const (s / 2)) hden).congr_deriv ?_
  have hH_eq : p ^ 2 + q ^ 2 - α * s * p - s * q + h - betaMinus β ccp / α + μ =
      (p - α * s / 2) ^ 2 + (q - s / 2) ^ 2 + r ^ 2 := by linarith [hΩ, hr_sq]
  rw [hH_eq]; field_simp [hden]; ring

/-- Exact time derivative of `hamiltonianPiDiff` along any solution of `coherent2Field` in the
center regime: all chart-$\{\theta = \pi\}$ terms cancel identically, leaving an exact factor of
$1 + \cos \theta(\xi) = O((\pi - \theta(\xi))^2)$. -/
theorem hasDerivAt_hamiltonianPiDiff_along_coherent2 {α β ccp h μ s Ω ξ : ℝ}
    {u : ℝ → ℝ × ℝ × ℝ} (hα : α ≠ 0) (hccp : ccp ∈ Set.Ioo (-1 : ℝ) 1)
    (hΩ : Ω = betaMinus β ccp / α + s ^ 2 / 2)
    (hcenter : Ω < h + μ + s ^ 2 / 4 * (1 - α ^ 2)) (hq : (u ξ).2.2 ≠ s / 2)
    (hu : HasDerivAt u (coherent2Field α β ccp h μ s Ω (u ξ)) ξ) :
    let r := Real.sqrt (h + μ + s ^ 2 / 4 * (1 - α ^ 2) - Ω)
    let θ := (u ξ).1; let p := (u ξ).2.1; let q := (u ξ).2.2
    let dHp := 2 * (p - α * s / 2) / (q - s / 2)
    let dHq := (-(p - α * s / 2) ^ 2 + (q - s / 2) ^ 2 - r ^ 2) / (q - s / 2) ^ 2
    HasDerivAt (fun η ↦ hamiltonianPiDiff α β ccp h μ s Ω (u η).2.1 (u η).2.2)
      ((1 + Real.cos θ) * (dHp * (-(p ^ 2 - q ^ 2 + μ)) +
        dHq * (β * ccp / ((1 + ccp * Real.cos θ) * (1 - ccp)) - 2 * p * q))) ξ := by
  intro r θ p q dHp dHq
  have hr_sq : r ^ 2 = h + μ + s ^ 2 / 4 * (1 - α ^ 2) - Ω :=
    Real.sq_sqrt (sub_pos.mpr hcenter).le
  have hden_q : q - s / 2 ≠ 0 := sub_ne_zero.mpr hq
  have hden_c1 : 1 + ccp * Real.cos θ ≠ 0 := (one_add_ccp_mul_cos_pos hccp θ).ne'
  have hden_c2 : 1 - ccp ≠ 0 := by linarith [hccp.2]
  have hp_d : HasDerivAt (fun η ↦ (u η).2.1)
      (h - Ω - α * s * p + s * q - (p ^ 2 - q ^ 2 + μ) * Real.cos θ) ξ := by
    simpa [coherent2Field_apply, θ, p, q] using hasDerivAt_snd_fst hu
  have hq_d : HasDerivAt (fun η ↦ (u η).2.2)
      (α * Ω - β / (1 + ccp * Real.cos θ) - s * p - α * s * q - 2 * p * q * Real.cos θ) ξ := by
    simpa [coherent2Field_apply, θ, p, q] using hasDerivAt_snd_snd hu
  set p' := h - Ω - α * s * p + s * q - (p ^ 2 - q ^ 2 + μ) * Real.cos θ
  set q' := α * Ω - β / (1 + ccp * Real.cos θ) - s * p - α * s * q - 2 * p * q * Real.cos θ
  have hnum_d : HasDerivAt
      (fun η ↦ (u η).2.1 ^ 2 + (u η).2.2 ^ 2 - α * s * (u η).2.1 - s * (u η).2.2 +
        h - betaMinus β ccp / α + μ)
      (2 * p * p' + 2 * q * q' - α * s * p' - s * q') ξ := by
    have h1 := ((hp_d.pow 2).add (hq_d.pow 2)).sub (hp_d.const_mul (α * s))
    have h2 := ((h1.sub (hq_d.const_mul s)).add_const h).sub_const (betaMinus β ccp / α)
    exact (h2.add_const μ).congr_deriv (by ring)
  simp_rw [hamiltonianPiDiff_apply, hamiltonianPi_apply]
  refine ((hnum_d.div (hq_d.sub_const (s / 2)) hden_q).sub_const _).congr_deriv ?_
  have hH_eq : p ^ 2 + q ^ 2 - α * s * p - s * q + h - betaMinus β ccp / α + μ =
      (p - α * s / 2) ^ 2 + (q - s / 2) ^ 2 + r ^ 2 := by linarith [hΩ, hr_sq]
  have hαΩ : α * Ω = betaMinus β ccp + α * s ^ 2 / 2 := by
    have h1 := congrArg (fun x ↦ α * x) hΩ
    field_simp [hα] at h1 ⊢; linarith
  have hp'_split : p' = ((p - α * s / 2) ^ 2 - (q - s / 2) ^ 2 + r ^ 2) +
      (1 + Real.cos θ) * (-(p ^ 2 - q ^ 2 + μ)) := by
    dsimp [p']; linarith [hr_sq]
  have hq'_split : q' = 2 * (p - α * s / 2) * (q - s / 2) +
      (1 + Real.cos θ) * (β * ccp / ((1 + ccp * Real.cos θ) * (1 - ccp)) - 2 * p * q) := by
    dsimp [q']; rw [hαΩ, betaMinus_apply]
    field_simp [hden_c1, hden_c2]; ring
  change ((2 * p * p' + 2 * q * q' - α * s * p' - s * q') * (q - s / 2) -
      (p ^ 2 + q ^ 2 - α * s * p - s * q + h - betaMinus β ccp / α + μ) * q') / (q - s / 2) ^ 2 =
    (1 + Real.cos θ) * (dHp * (-(p ^ 2 - q ^ 2 + μ)) +
      dHq * (β * ccp / ((1 + ccp * Real.cos θ) * (1 - ccp)) - 2 * p * q))
  rw [hH_eq, hp'_split, hq'_split]
  dsimp [dHp, dHq]
  field_simp [hden_q, hden_c1, hden_c2]; ring

/-- Exponential derivative bound and existence of the asymptotic limit $H_{\lim} \le 0$ of
`hamiltonianPiDiff` along a trapped forward solution in the center regime. -/
theorem exists_tendsto_hamiltonianPiDiff_atTop {α β ccp h μ s Ω T₀ cθ C_tr c_q M_z : ℝ}
    {u : ℝ → ℝ × ℝ × ℝ} (hα : 0 < α) (hccp : ccp ∈ Set.Ioo (-1 : ℝ) 1)
    (hΩ : Ω = betaMinus β ccp / α + s ^ 2 / 2)
    (hcenter : Ω < h + μ + s ^ 2 / 4 * (1 - α ^ 2))
    (hcθ : 0 < cθ) (hC_tr : 0 < C_tr) (hc_q : 0 < c_q) (hM_z : 0 ≤ M_z)
    (hsol : ∀ ξ ≥ T₀, HasDerivAt u (coherent2Field α β ccp h μ s Ω (u ξ)) ξ)
    (hθ_exp : ∀ ξ ≥ T₀, 0 < Real.pi - (u ξ).1 ∧ Real.pi - (u ξ).1 ≤ C_tr * Real.exp (-cθ * ξ))
    (hq_le : ∀ ξ ≥ T₀, (u ξ).2.2 ≤ s / 2 - c_q)
    (hp_bd : ∀ ξ ≥ T₀, |(u ξ).2.1| ≤ M_z) (hq_bd : ∀ ξ ≥ T₀, |(u ξ).2.2| ≤ M_z) :
    (∃ C_H > 0, ∀ ξ ≥ T₀, ∃ H' : ℝ,
      HasDerivAt (fun η ↦ hamiltonianPiDiff α β ccp h μ s Ω (u η).2.1 (u η).2.2) H' ξ ∧
        |H'| ≤ C_H * Real.exp (-2 * cθ * ξ)) ∧
      ∃ H_lim : ℝ, H_lim ≤ 0 ∧
        Tendsto (fun ξ ↦ hamiltonianPiDiff α β ccp h μ s Ω (u ξ).2.1 (u ξ).2.2) atTop
          (𝓝 H_lim) := by
  set H : ℝ → ℝ := fun ξ ↦ hamiltonianPiDiff α β ccp h μ s Ω (u ξ).2.1 (u ξ).2.2
  set r := Real.sqrt (h + μ + s ^ 2 / 4 * (1 - α ^ 2) - Ω)
  obtain ⟨hr_pos, _, _, _, hH_form⟩ := center_hamiltonianPiDiff_eq hα hΩ hcenter
  have h1m_ccp : 0 < 1 - |ccp| := by
    have : |ccp| < 1 := abs_lt.mpr hccp; linarith
  have h1mc_pos : 0 < 1 - ccp := by linarith [hccp.2]
  let Mp : ℝ := M_z + |α * s / 2|
  let Mq : ℝ := M_z + |s / 2|
  let Bp : ℝ := 2 * Mp / c_q
  let Bq : ℝ := (Mp ^ 2 + Mq ^ 2 + r ^ 2) / c_q ^ 2
  let Bf : ℝ := Bp * (M_z ^ 2 + M_z ^ 2 + |μ|) +
    Bq * (|β| * |ccp| / ((1 - |ccp|) * (1 - ccp)) + 2 * M_z ^ 2)
  let C_H : ℝ := Bf * (C_tr ^ 2 / 2) + 1
  have hC_H : 0 < C_H := by
    have : 0 ≤ Mp := by positivity
    have : 0 ≤ Mq := by positivity
    have : 0 ≤ Bp := by positivity
    have : 0 ≤ Bq := by positivity
    have : 0 ≤ Bf := by positivity
    dsimp [C_H]; positivity
  have hderiv_bd : ∀ ξ ≥ T₀, ∃ H' : ℝ, HasDerivAt H H' ξ ∧ |H'| ≤ C_H * Real.exp (-2 * cθ * ξ) := by
    intro ξ hξ
    have hq_lt : (u ξ).2.2 < s / 2 := by linarith [hq_le ξ hξ]
    refine ⟨_, hasDerivAt_hamiltonianPiDiff_along_coherent2 hα.ne' hccp hΩ hcenter hq_lt.ne
      (hsol ξ hξ), ?_⟩
    set θ := (u ξ).1; set p := (u ξ).2.1; set q := (u ξ).2.2
    have hq_dist : c_q ≤ |q - s / 2| := by
      rw [abs_of_neg (sub_neg.mpr hq_lt)]; linarith [hq_le ξ hξ]
    have hp_m : |p - α * s / 2| ≤ Mp :=
      (abs_sub _ _).trans (add_le_add (hp_bd ξ hξ) le_rfl)
    have hq_m : |q - s / 2| ≤ Mq :=
      (abs_sub _ _).trans (add_le_add (hq_bd ξ hξ) le_rfl)
    have hdHp : |2 * (p - α * s / 2) / (q - s / 2)| ≤ Bp := by
      rw [abs_div, abs_mul, abs_of_pos two_pos]
      exact div_le_div₀ (by positivity) (by nlinarith) hc_q hq_dist
    have hdHq : |(-(p - α * s / 2) ^ 2 + (q - s / 2) ^ 2 - r ^ 2) / (q - s / 2) ^ 2| ≤ Bq := by
      rw [abs_div, abs_pow]
      have hnum : |-(p - α * s / 2) ^ 2 + (q - s / 2) ^ 2 - r ^ 2| ≤ Mp ^ 2 + Mq ^ 2 + r ^ 2 := by
        have h1 : |(p - α * s / 2) ^ 2| ≤ Mp ^ 2 := by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hp_m 2
        have h2 : |(q - s / 2) ^ 2| ≤ Mq ^ 2 := by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hq_m 2
        have h3 : |r ^ 2| = r ^ 2 := abs_of_nonneg (sq_nonneg r)
        have htri := (abs_sub (-(p - α * s / 2) ^ 2 + (q - s / 2) ^ 2) (r ^ 2)).trans
          (add_le_add (abs_add_le (-(p - α * s / 2) ^ 2) ((q - s / 2) ^ 2)) le_rfl)
        rw [abs_neg] at htri; linarith
      exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos hc_q)
        (pow_le_pow_left₀ hc_q.le hq_dist 2)
    have hfp : |-(p ^ 2 - q ^ 2 + μ)| ≤ M_z ^ 2 + M_z ^ 2 + |μ| := by
      rw [abs_neg]
      have hp2 : |p ^ 2| ≤ M_z ^ 2 := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hp_bd ξ hξ) 2
      have hq2 : |q ^ 2| ≤ M_z ^ 2 := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hq_bd ξ hξ) 2
      have htri := (abs_add_le (p ^ 2 - q ^ 2) μ).trans
        (add_le_add (abs_sub (p ^ 2) (q ^ 2)) le_rfl)
      linarith
    have hfq : |β * ccp / ((1 + ccp * Real.cos θ) * (1 - ccp)) - 2 * p * q| ≤
        |β| * |ccp| / ((1 - |ccp|) * (1 - ccp)) + 2 * M_z ^ 2 := by
      have hden_ge : 1 - |ccp| ≤ 1 + ccp * Real.cos θ := by
        have h1 : |ccp * Real.cos θ| ≤ |ccp| := by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ)
        linarith [(abs_le.mp h1).1]
      have h1 : |β * ccp / ((1 + ccp * Real.cos θ) * (1 - ccp))| ≤
          |β| * |ccp| / ((1 - |ccp|) * (1 - ccp)) := by
        rw [abs_div, abs_mul, abs_mul, abs_of_pos (one_add_ccp_mul_cos_pos hccp θ),
          abs_of_pos h1mc_pos]
        exact div_le_div₀ (by positivity) le_rfl (mul_pos h1m_ccp h1mc_pos)
          (mul_le_mul_of_nonneg_right hden_ge h1mc_pos.le)
      have h2 : |2 * p * q| ≤ 2 * M_z ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos, sq]
        have := mul_le_mul (hp_bd ξ hξ) (hq_bd ξ hξ) (abs_nonneg _) hM_z
        linarith
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    have hfac : |2 * (p - α * s / 2) / (q - s / 2) * -(p ^ 2 - q ^ 2 + μ) +
        (-(p - α * s / 2) ^ 2 + (q - s / 2) ^ 2 - r ^ 2) / (q - s / 2) ^ 2 *
          (β * ccp / ((1 + ccp * Real.cos θ) * (1 - ccp)) - 2 * p * q)| ≤ Bf := by
      have h1 := mul_le_mul hdHp hfp (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul hdHq hfq (abs_nonneg _) (by positivity)
      have htri := abs_add_le (2 * (p - α * s / 2) / (q - s / 2) * -(p ^ 2 - q ^ 2 + μ))
        ((-(p - α * s / 2) ^ 2 + (q - s / 2) ^ 2 - r ^ 2) / (q - s / 2) ^ 2 *
          (β * ccp / ((1 + ccp * Real.cos θ) * (1 - ccp)) - 2 * p * q))
      rw [abs_mul, abs_mul] at htri; dsimp [Bf]; linarith
    have hcos_bd := one_add_cos_bounds θ
    have hcos_exp : 1 + Real.cos θ ≤ (C_tr ^ 2 / 2) * Real.exp (-2 * cθ * ξ) := by
      have hsq := pow_le_pow_left₀ (hθ_exp ξ hξ).1.le (hθ_exp ξ hξ).2 2
      have hexp2 : Real.exp (-cθ * ξ) ^ 2 = Real.exp (-2 * cθ * ξ) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [mul_pow, hexp2] at hsq
      linarith [hcos_bd.2]
    rw [abs_mul, abs_of_nonneg hcos_bd.1]
    have hBf_nn : 0 ≤ Bf := (abs_nonneg _).trans hfac
    calc (1 + Real.cos θ) * |_ + _|
        ≤ ((C_tr ^ 2 / 2) * Real.exp (-2 * cθ * ξ)) * Bf :=
          mul_le_mul hcos_exp hfac (abs_nonneg _) (by positivity)
      _ = (Bf * (C_tr ^ 2 / 2)) * Real.exp (-2 * cθ * ξ) := by ring
      _ ≤ C_H * Real.exp (-2 * cθ * ξ) := by
          dsimp [C_H]; nlinarith [Real.exp_pos (-2 * cθ * ξ)]
  refine ⟨⟨C_H, hC_H, hderiv_bd⟩, ?_⟩
  let F : ℝ → ℝ := fun ξ ↦ H ξ + (C_H / (2 * cθ)) * Real.exp (-2 * cθ * ξ)
  have hF_deriv : ∀ ξ ≥ T₀, ∃ F' : ℝ, HasDerivAt F F' ξ ∧ F' ≤ 0 := fun ξ hξ ↦ by
    obtain ⟨H', hHd, hHbd⟩ := hderiv_bd ξ hξ
    have hexp : HasDerivAt (fun η ↦ (C_H / (2 * cθ)) * Real.exp (-2 * cθ * η))
        (-(C_H * Real.exp (-2 * cθ * ξ))) ξ := by
      have hid : HasDerivAt (fun η ↦ -2 * cθ * η) (-2 * cθ) ξ := by
        simpa using (hasDerivAt_id ξ).const_mul (-2 * cθ)
      refine (hid.exp.const_mul (C_H / (2 * cθ))).congr_deriv ?_
      field_simp [hcθ.ne']
    refine ⟨H' - C_H * Real.exp (-2 * cθ * ξ), (hHd.add hexp).congr_deriv (by ring), ?_⟩
    linarith [(abs_le.mp hHbd).2]
  have hF_cont : ContinuousOn F (Ici T₀) := fun ξ hξ ↦ by
    obtain ⟨_, hFd, _⟩ := hF_deriv ξ hξ; exact hFd.continuousAt.continuousWithinAt
  have hF_anti : AntitoneOn F (Ici T₀) := fun a ha b _ hab ↦ by
    choose F' hFd hFle using fun s (hs : T₀ ≤ s) ↦ hF_deriv s hs
    have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (V := F)
      (V' := fun s ↦ if hs : T₀ ≤ s then F' s hs else 0) (a := a) (lam := 0)
      (hF_cont.mono (fun _ hs ↦ ha.trans hs))
      (fun s hs ↦ by
        have hs' : T₀ ≤ s := ha.trans hs
        simpa [hs'] using (hFd s hs').hasDerivWithinAt)
      (fun s hs ↦ by
        have hs' : T₀ ≤ s := ha.trans hs
        simpa [hs'] using hFle s hs')
      hab
    simpa using hle
  have hH_nonpos : ∀ ξ ≥ T₀, H ξ ≤ 0 := fun ξ hξ ↦ by
    have hq_lt : (u ξ).2.2 < s / 2 := by linarith [hq_le ξ hξ]
    dsimp [H]; rw [hH_form _ _ hq_lt.ne]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sub_pos.mpr hq_lt).le
  have hF_bdd : BddBelow (F '' Ici T₀) := by
    let B_lo : ℝ := -((Mp ^ 2 + (Mq + r) ^ 2) / c_q)
    refine ⟨B_lo, ?_⟩
    rintro _ ⟨ξ, hξ, rfl⟩
    have hq_lt : (u ξ).2.2 < s / 2 := by linarith [hq_le ξ hξ]
    have hH_ge : B_lo ≤ H ξ := by
      dsimp [H, B_lo]; rw [hH_form _ _ hq_lt.ne, neg_div]
      refine neg_le_neg (div_le_div₀ (by positivity) ?_ hc_q (by linarith [hq_le ξ hξ]))
      have hp1 : ((u ξ).2.1 - α * s / 2) ^ 2 ≤ Mp ^ 2 := by
        rw [← sq_abs ((u ξ).2.1 - α * s / 2)]
        have hab : |(u ξ).2.1 - α * s / 2| ≤ Mp :=
          (abs_sub _ _).trans (add_le_add (hp_bd ξ hξ) le_rfl)
        exact pow_le_pow_left₀ (abs_nonneg _) hab 2
      have hq1 : ((u ξ).2.2 - (s / 2 - r)) ^ 2 ≤ (Mq + r) ^ 2 := by
        rw [← sq_abs ((u ξ).2.2 - (s / 2 - r))]
        have hab : |(u ξ).2.2 - (s / 2 - r)| ≤ Mq + r := by
          rw [show (u ξ).2.2 - (s / 2 - r) = ((u ξ).2.2 - s / 2) + r by ring]
          exact (abs_add_le _ _).trans (add_le_add
            ((abs_sub _ _).trans (add_le_add (hq_bd ξ hξ) le_rfl)) (by rw [abs_of_pos hr_pos]))
        exact pow_le_pow_left₀ (abs_nonneg _) hab 2
      linarith
    have hexp_nn : 0 ≤ (C_H / (2 * cθ)) * Real.exp (-2 * cθ * ξ) := by positivity
    dsimp [F]; linarith
  let H_lim : ℝ := sInf (F '' Ici T₀)
  have hF_lim : Tendsto F atTop (𝓝 H_lim) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    have hne : (F '' Ici T₀).Nonempty := ⟨F T₀, T₀, le_rfl, rfl⟩
    obtain ⟨_, ⟨T₁, hT₁, rfl⟩, hLT⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right H_lim hε)
    refine ⟨max T₀ T₁, fun ξ hξ ↦ ?_⟩
    have hξ0 : T₀ ≤ ξ := (le_max_left _ _).trans hξ
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hF_bdd ⟨ξ, hξ0, rfl⟩))]
    linarith [hF_anti hT₁ hξ0 ((le_max_right _ _).trans hξ)]
  have hH_lim : Tendsto H atTop (𝓝 H_lim) := by
    have hexp0 : Tendsto (fun ξ ↦ (C_H / (2 * cθ)) * Real.exp (-2 * cθ * ξ)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (by linarith : -2 * cθ < 0) tendsto_id)).const_mul
        (C_H / (2 * cθ))
    simpa [F] using hF_lim.sub hexp0
  exact ⟨H_lim, le_of_tendsto hH_lim (eventually_ge_atTop T₀ |>.mono hH_nonpos), hH_lim⟩

/-- Center-case convergence equivalence: along a trapped trajectory with $\theta \to \pi$ and
$q \le s / 2 - c_q$, convergence `u → ZPiMinus` is equivalent to `hamiltonianPiDiff → 0`. -/
theorem tendsto_ZPiMinus_iff_hamiltonianPiDiff_tendsto_zero {α β ccp h μ s Ω T₀ c_q M_z : ℝ}
    {u : ℝ → ℝ × ℝ × ℝ} (hα : 0 < α)
    (hΩ : Ω = betaMinus β ccp / α + s ^ 2 / 2)
    (hcenter : Ω < h + μ + s ^ 2 / 4 * (1 - α ^ 2)) (hc_q : 0 < c_q) (hM_z : 0 ≤ M_z)
    (hθ_lim : Tendsto (fun ξ ↦ (u ξ).1) atTop (𝓝 Real.pi))
    (hq_le : ∀ ξ ≥ T₀, (u ξ).2.2 ≤ s / 2 - c_q)
    (hq_bd : ∀ ξ ≥ T₀, |(u ξ).2.2| ≤ M_z) :
    Tendsto u atTop (𝓝 (ZPiMinus α β ccp h μ s Ω)) ↔
      Tendsto (fun ξ ↦ hamiltonianPiDiff α β ccp h μ s Ω (u ξ).2.1 (u ξ).2.2) atTop (𝓝 0) := by
  set r := Real.sqrt (h + μ + s ^ 2 / 4 * (1 - α ^ 2) - Ω)
  obtain ⟨hr_pos, _, hZ2, _, hH_form⟩ := center_hamiltonianPiDiff_eq hα hΩ hcenter
  have hZ_eq : ZPiMinus α β ccp h μ s Ω = (Real.pi, α * s / 2, s / 2 - r) :=
    Prod.ext (by simp [ZPiMinus_apply]) hZ2
  constructor
  · intro hu_lim
    rw [hZ_eq] at hu_lim
    have hp_lim : Tendsto (fun ξ ↦ (u ξ).2.1) atTop (𝓝 (α * s / 2)) :=
      (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hu_lim
    have hq_lim : Tendsto (fun ξ ↦ (u ξ).2.2) atTop (𝓝 (s / 2 - r)) :=
      (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hu_lim
    have hnum : Tendsto (fun ξ ↦ -(((u ξ).2.1 - α * s / 2) ^ 2 +
        ((u ξ).2.2 - (s / 2 - r)) ^ 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun ξ ↦ ((u ξ).2.1 - α * s / 2) ^ 2) atTop (𝓝 0) := by
        simpa using (hp_lim.sub_const (α * s / 2)).pow 2
      have h2 : Tendsto (fun ξ ↦ ((u ξ).2.2 - (s / 2 - r)) ^ 2) atTop (𝓝 0) := by
        simpa using (hq_lim.sub_const (s / 2 - r)).pow 2
      simpa using (h1.add h2).neg
    have hden : Tendsto (fun ξ ↦ s / 2 - (u ξ).2.2) atTop (𝓝 r) := by
      simpa [sub_sub_cancel] using (tendsto_const_nhds (x := s / 2)).sub hq_lim
    have hquot : Tendsto (fun ξ ↦ -(((u ξ).2.1 - α * s / 2) ^ 2 +
        ((u ξ).2.2 - (s / 2 - r)) ^ 2) / (s / 2 - (u ξ).2.2)) atTop (𝓝 0) := by
      convert hnum.div hden hr_pos.ne' using 1; simp
    refine hquot.congr' (eventually_ge_atTop T₀ |>.mono fun ξ hξ ↦ ?_)
    exact (hH_form _ _ (by linarith [hq_le ξ hξ])).symm
  · intro hH_lim
    let Mq : ℝ := |s / 2| + M_z + 1
    have hMq_pos : 0 < Mq := by positivity
    have hsq_lim : Tendsto (fun ξ ↦ ((u ξ).2.1 - α * s / 2) ^ 2 +
        ((u ξ).2.2 - (s / 2 - r)) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero' (g := fun ξ ↦ Mq * (-hamiltonianPiDiff α β ccp h μ s Ω
          (u ξ).2.1 (u ξ).2.2))
        (eventually_ge_atTop T₀ |>.mono fun _ _ ↦ by positivity)
        (eventually_ge_atTop T₀ |>.mono fun ξ hξ ↦ ?_)
        (by simpa using hH_lim.neg.const_mul Mq)
      have hq_lt : (u ξ).2.2 < s / 2 := by linarith [hq_le ξ hξ]
      rw [hH_form _ _ hq_lt.ne, neg_div, neg_neg]
      have hden_le : s / 2 - (u ξ).2.2 ≤ Mq := by
        have := (abs_le.mp (hq_bd ξ hξ)).1
        dsimp [Mq]; linarith [le_abs_self (s / 2)]
      have hpos_d : 0 < s / 2 - (u ξ).2.2 := sub_pos.mpr hq_lt
      calc ((u ξ).2.1 - α * s / 2) ^ 2 + ((u ξ).2.2 - (s / 2 - r)) ^ 2
          = (s / 2 - (u ξ).2.2) * ((((u ξ).2.1 - α * s / 2) ^ 2 +
              ((u ξ).2.2 - (s / 2 - r)) ^ 2) / (s / 2 - (u ξ).2.2)) :=
            (mul_div_cancel₀ _ hpos_d.ne').symm
        _ ≤ Mq * _ := mul_le_mul_of_nonneg_right hden_le (by positivity)
    have hp_lim : Tendsto (fun ξ ↦ (u ξ).2.1) atTop (𝓝 (α * s / 2)) := by
      have hp2 : Tendsto (fun ξ ↦ ((u ξ).2.1 - α * s / 2) ^ 2) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ sq_nonneg _) (fun ξ ↦ le_add_of_nonneg_right (sq_nonneg _)) hsq_lim
      have habs : Tendsto (fun ξ ↦ |(u ξ).2.1 - α * s / 2|) atTop (𝓝 0) := by
        have := (Real.continuous_sqrt.tendsto 0).comp hp2
        simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using this
      rw [tendsto_iff_norm_sub_tendsto_zero]; simpa [Real.norm_eq_abs] using habs
    have hq_lim : Tendsto (fun ξ ↦ (u ξ).2.2) atTop (𝓝 (s / 2 - r)) := by
      have hq2 : Tendsto (fun ξ ↦ ((u ξ).2.2 - (s / 2 - r)) ^ 2) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ sq_nonneg _) (fun ξ ↦ le_add_of_nonneg_left (sq_nonneg _)) hsq_lim
      have habs : Tendsto (fun ξ ↦ |(u ξ).2.2 - (s / 2 - r)|) atTop (𝓝 0) := by
        have := (Real.continuous_sqrt.tendsto 0).comp hq2
        simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using this
      rw [tendsto_iff_norm_sub_tendsto_zero]; simpa [Real.norm_eq_abs] using habs
    rw [hZ_eq]
    exact hθ_lim.prodMk_nhds (hp_lim.prodMk_nhds hq_lim)

private lemma exists_tendsto_of_continuousOn_of_tendsto_abs {f : ℝ → ℝ} {T₀ a : ℝ}
    (hf : ContinuousOn f (Ici T₀)) (habs : Tendsto (fun ξ ↦ |f ξ|) atTop (𝓝 a)) :
    ∃ L : ℝ, Tendsto f atTop (𝓝 L) := by
  have ha_nn : 0 ≤ a := ge_of_tendsto' habs fun ξ ↦ abs_nonneg (f ξ)
  rcases ha_nn.eq_or_lt with rfl | ha_pos
  · exact ⟨0, tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)⟩
  · obtain ⟨T₁, hT₁⟩ :=
      (habs.eventually (Ioi_mem_nhds (half_lt_self ha_pos))).exists_forall_of_atTop
    let T := max T₀ T₁
    have hne : ∀ ξ ≥ T, f ξ ≠ 0 := fun ξ hξ h0 ↦ by
      have := hT₁ ξ ((le_max_right _ _).trans hξ); rw [h0, abs_zero] at this; linarith
    have hT_ne : f T ≠ 0 := hne T le_rfl
    rcases lt_or_gt_of_ne hT_ne with hneg | hpos
    · have hall_neg : ∀ ξ ≥ T, f ξ < 0 := fun ξ hξ ↦ by
        by_contra hge; push Not at hge
        have hsub : Icc T ξ ⊆ Ici T₀ := fun _ hr ↦ (le_max_left _ _).trans hr.1
        obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hξ (hf.mono hsub) ⟨hneg.le, hge⟩
        exact hne c hc.1 hc0
      refine ⟨-a, habs.neg.congr' (eventually_ge_atTop T |>.mono fun ξ hξ ↦ ?_)⟩
      rw [abs_of_neg (hall_neg ξ hξ), neg_neg]
    · have hall_pos : ∀ ξ ≥ T, 0 < f ξ := fun ξ hξ ↦ by
        by_contra hle; push Not at hle
        have hsub : Icc T ξ ⊆ Ici T₀ := fun _ hr ↦ (le_max_left _ _).trans hr.1
        obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hξ (hf.mono hsub) ⟨hle, hpos.le⟩
        exact hne c hc.1 hc0
      refine ⟨a, habs.congr' (eventually_ge_atTop T |>.mono fun ξ hξ ↦ ?_)⟩
      exact abs_of_pos (hall_pos ξ hξ)

/-- Center-case flatness / non-flatness dichotomy (two-step Barbalat argument): along a trapped
forward solution in the center regime, `HasAbsLimitInExtReal (fun ξ ↦ (u ξ).2.2) atTop` holds if
and only if `hamiltonianPiDiff (u ξ).2.1 (u ξ).2.2 → 0` (equivalently `u → ZPiMinus`). -/
theorem hasAbsLimitInExtReal_iff_hamiltonianPiDiff_tendsto_zero
    {α β ccp h μ s Ω T₀ c_q M_z : ℝ} {u : ℝ → ℝ × ℝ × ℝ}
    (hα : 0 < α) (hccp : ccp ∈ Set.Ioo (-1 : ℝ) 1)
    (hΩ : Ω = betaMinus β ccp / α + s ^ 2 / 2)
    (hcenter : Ω < h + μ + s ^ 2 / 4 * (1 - α ^ 2)) (hc_q : 0 < c_q) (hM_z : 0 ≤ M_z)
    (hsol : ∀ ξ ≥ T₀, HasDerivAt u (coherent2Field α β ccp h μ s Ω (u ξ)) ξ)
    (hθ_Ioo : ∀ ξ ≥ T₀, (u ξ).1 ∈ Set.Ioo 0 Real.pi)
    (hθ_lim : Tendsto (fun ξ ↦ (u ξ).1) atTop (𝓝 Real.pi))
    (hq_le : ∀ ξ ≥ T₀, (u ξ).2.2 ≤ s / 2 - c_q)
    (hp_bd : ∀ ξ ≥ T₀, |(u ξ).2.1| ≤ M_z) (hq_bd : ∀ ξ ≥ T₀, |(u ξ).2.2| ≤ M_z) :
    HasAbsLimitInExtReal (fun ξ ↦ (u ξ).2.2) atTop ↔
      Tendsto (fun ξ ↦ hamiltonianPiDiff α β ccp h μ s Ω (u ξ).2.1 (u ξ).2.2) atTop (𝓝 0) := by
  have hequiv := tendsto_ZPiMinus_iff_hamiltonianPiDiff_tendsto_zero hα hΩ hcenter hc_q hM_z
    hθ_lim hq_le hq_bd
  constructor
  · intro hflat
    rw [hasAbsLimitInExtReal_iff] at hflat
    have habs_lim : ∃ a : ℝ, Tendsto (fun ξ ↦ |(u ξ).2.2|) atTop (𝓝 a) := by
      rcases hflat with hfin | hinf
      · exact hfin
      · exfalso
        obtain ⟨T₁, hT₁⟩ := (tendsto_atTop.mp hinf (M_z + 1)).exists_forall_of_atTop
        have h1 := hT₁ (max T₀ T₁) (le_max_right _ _)
        have h2 := hq_bd (max T₀ T₁) (le_max_left _ _)
        linarith
    obtain ⟨a, habs⟩ := habs_lim
    have hu_cont : ContinuousOn u (Ici T₀) := fun ξ hξ ↦ (hsol ξ hξ).continuousAt.continuousWithinAt
    obtain ⟨qstar, hq_lim⟩ :=
      exists_tendsto_of_continuousOn_of_tendsto_abs hu_cont.snd.snd habs
    have hqstar_lt : qstar < s / 2 := by
      have hle : qstar ≤ s / 2 - c_q :=
        le_of_tendsto hq_lim (eventually_ge_atTop T₀ |>.mono hq_le)
      linarith
    let F := coherent2Field α β ccp h μ s Ω
    let K_box : Set (ℝ × ℝ × ℝ) :=
      Set.Icc 0 Real.pi ×ˢ (Set.Icc (-M_z) M_z ×ˢ Set.Icc (-M_z) M_z)
    have hK_comp : IsCompact K_box :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hu_K : ∀ ξ ≥ T₀, u ξ ∈ K_box := fun ξ hξ ↦
      ⟨⟨(hθ_Ioo ξ hξ).1.le, (hθ_Ioo ξ hξ).2.le⟩, abs_le.mp (hp_bd ξ hξ), abs_le.mp (hq_bd ξ hξ)⟩
    have hF_cont : Continuous F := (contDiff_coherent2Field hccp).continuous
    obtain ⟨M_f, hM_f⟩ := (hK_comp.image hF_cont).isBounded.exists_norm_le
    have hu_lip : ∀ s₁ ∈ Ici T₀, ∀ t₁ ∈ Ici T₀, ‖u t₁ - u s₁‖ ≤ M_f * |t₁ - s₁| :=
      fun s₁ hs₁ t₁ ht₁ ↦ by
        simpa only [Real.norm_eq_abs] using
          (convex_Ici T₀).norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun r hr ↦ (hsol r hr).hasDerivWithinAt)
            (fun r hr ↦ hM_f (F (u r)) ⟨u r, hu_K r hr, rfl⟩) hs₁ ht₁
    have hM_f_nn : 0 ≤ M_f := by
      have := hM_f (F (u T₀)) ⟨u T₀, hu_K T₀ le_rfl, rfl⟩; exact (norm_nonneg _).trans this
    have hu_uc : UniformContinuousOn u (Ici T₀) := Metric.uniformContinuousOn_iff.mpr fun ε hε ↦ by
      refine ⟨ε / (M_f + 1), by positivity, fun x hx y hy hxy ↦ ?_⟩
      rw [dist_eq_norm] at hxy ⊢
      calc ‖u x - u y‖ ≤ M_f * |x - y| := hu_lip y hy x hx
        _ ≤ (M_f + 1) * |x - y| := by nlinarith [abs_nonneg (x - y)]
        _ < (M_f + 1) * (ε / (M_f + 1)) := by
            rw [Real.norm_eq_abs] at hxy; exact mul_lt_mul_of_pos_left hxy (by positivity)
        _ = ε := by field_simp [(by positivity : M_f + 1 ≠ 0)]
    have hFu_uc : UniformContinuousOn (fun ξ ↦ F (u ξ)) (Ici T₀) :=
      (hK_comp.uniformContinuousOn_of_continuous hF_cont.continuousOn).comp hu_uc hu_K
    have hq'_uc : UniformContinuousOn (fun ξ ↦ (F (u ξ)).2.2) (Ici T₀) :=
      (uniformContinuous_snd.comp uniformContinuous_snd).comp_uniformContinuousOn hFu_uc
    have hp'_uc : UniformContinuousOn (fun ξ ↦ (F (u ξ)).2.1) (Ici T₀) :=
      (uniformContinuous_fst.comp uniformContinuous_snd).comp_uniformContinuousOn hFu_uc
    have hq'_lim : Tendsto (fun ξ ↦ (F (u ξ)).2.2) atTop (𝓝 0) :=
      ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt hu_cont.snd.snd hq_lim
        (fun ξ hξ ↦ (hasDerivAt_snd_snd (hsol ξ hξ)).hasDerivWithinAt) hq'_uc
    have h1m_ccp : 0 < 1 - |ccp| := by have := abs_lt.mpr hccp; linarith
    have h1mc_pos : 0 < 1 - ccp := by linarith [hccp.2]
    let Rq : ℝ → ℝ := fun ξ ↦ (1 + Real.cos (u ξ).1) *
      (β * ccp / ((1 + ccp * Real.cos (u ξ).1) * (1 - ccp)) - 2 * (u ξ).2.1 * (u ξ).2.2)
    have hRq_lim : Tendsto Rq atTop (𝓝 0) := by
      let Bq_r : ℝ := |β| * |ccp| / ((1 - |ccp|) * (1 - ccp)) + 2 * M_z ^ 2
      have h1c_lim : Tendsto (fun ξ ↦ 1 + Real.cos (u ξ).1) atTop (𝓝 0) := by
        have := (Real.continuous_cos.tendsto Real.pi).comp hθ_lim
        simpa [Real.cos_pi] using (tendsto_const_nhds (x := (1 : ℝ))).add this
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (g := fun ξ ↦ (1 + Real.cos (u ξ).1) * Bq_r)
        (eventually_ge_atTop T₀ |>.mono fun _ _ ↦ norm_nonneg _)
        (eventually_ge_atTop T₀ |>.mono fun ξ hξ ↦ ?_)
        (by simpa using h1c_lim.mul_const Bq_r)
      rw [Real.norm_eq_abs]; dsimp [Rq]
      rw [abs_mul, abs_of_nonneg (one_add_cos_bounds (u ξ).1).1]
      refine mul_le_mul_of_nonneg_left ?_ (one_add_cos_bounds (u ξ).1).1
      have hden_ge : 1 - |ccp| ≤ 1 + ccp * Real.cos (u ξ).1 := by
        have h1 : |ccp * Real.cos (u ξ).1| ≤ |ccp| := by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
        linarith [(abs_le.mp h1).1]
      have h1 : |β * ccp / ((1 + ccp * Real.cos (u ξ).1) * (1 - ccp))| ≤
          |β| * |ccp| / ((1 - |ccp|) * (1 - ccp)) := by
        rw [abs_div, abs_mul, abs_mul, abs_of_pos (one_add_ccp_mul_cos_pos hccp _),
          abs_of_pos h1mc_pos]
        exact div_le_div₀ (by positivity) le_rfl (mul_pos h1m_ccp h1mc_pos)
          (mul_le_mul_of_nonneg_right hden_ge h1mc_pos.le)
      have h2 : |2 * (u ξ).2.1 * (u ξ).2.2| ≤ 2 * M_z ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos, sq]
        linarith [mul_le_mul (hp_bd ξ hξ) (hq_bd ξ hξ) (abs_nonneg _) hM_z]
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    have hαΩ : α * Ω = betaMinus β ccp + α * s ^ 2 / 2 := by
      have := congrArg (fun x ↦ α * x) hΩ; field_simp [hα.ne'] at this ⊢; linarith
    have hq'_split : ∀ ξ, (F (u ξ)).2.2 =
        2 * ((u ξ).2.1 - α * s / 2) * ((u ξ).2.2 - s / 2) + Rq ξ := fun ξ ↦ by
      dsimp [F, Rq]; rw [coherent2Field_apply, hαΩ, betaMinus_apply]
      have hc1 : 1 + ccp * Real.cos (u ξ).1 ≠ 0 := (one_add_ccp_mul_cos_pos hccp _).ne'
      field_simp [hc1, h1mc_pos.ne']; ring
    have hprod_lim : Tendsto (fun ξ ↦ 2 * ((u ξ).2.1 - α * s / 2) * ((u ξ).2.2 - s / 2))
        atTop (𝓝 0) := by
      have := hq'_lim.sub hRq_lim
      simpa [hq'_split] using this
    have hp_lim : Tendsto (fun ξ ↦ (u ξ).2.1) atTop (𝓝 (α * s / 2)) := by
      have hden_lim : Tendsto (fun ξ ↦ 2 * ((u ξ).2.2 - s / 2)) atTop
          (𝓝 (2 * (qstar - s / 2))) := (hq_lim.sub_const (s / 2)).const_mul 2
      have hden_ne : 2 * (qstar - s / 2) ≠ 0 := by linarith
      have hsub_lim : Tendsto (fun ξ ↦ (u ξ).2.1 - α * s / 2) atTop (𝓝 0) := by
        have hq := hprod_lim.div hden_lim hden_ne
        rw [zero_div] at hq
        refine hq.congr' (eventually_ge_atTop T₀ |>.mono fun ξ hξ ↦ ?_)
        have hq_ne : 2 * ((u ξ).2.2 - s / 2) ≠ 0 := by linarith [hq_le ξ hξ]
        simp only [Pi.div_apply]
        rw [show 2 * ((u ξ).2.1 - α * s / 2) * ((u ξ).2.2 - s / 2) =
          ((u ξ).2.1 - α * s / 2) * (2 * ((u ξ).2.2 - s / 2)) by ring,
          mul_div_cancel_right₀ _ hq_ne]
      simpa using hsub_lim.add_const (α * s / 2)
    have hp'_lim : Tendsto (fun ξ ↦ (F (u ξ)).2.1) atTop (𝓝 0) :=
      ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt hu_cont.snd.fst hp_lim
        (fun ξ hξ ↦ (hasDerivAt_snd_fst (hsol ξ hξ)).hasDerivWithinAt) hp'_uc
    set r := Real.sqrt (h + μ + s ^ 2 / 4 * (1 - α ^ 2) - Ω)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (sub_pos.mpr hcenter)
    have hr_sq : r ^ 2 = h + μ + s ^ 2 / 4 * (1 - α ^ 2) - Ω :=
      Real.sq_sqrt (sub_pos.mpr hcenter).le
    have hp'_lim2 : Tendsto (fun ξ ↦ (F (u ξ)).2.1) atTop (𝓝 (r ^ 2 - (qstar - s / 2) ^ 2)) := by
      have hlim_u : Tendsto u atTop (𝓝 (Real.pi, α * s / 2, qstar)) :=
        hθ_lim.prodMk_nhds (hp_lim.prodMk_nhds hq_lim)
      have hcont_p' : Continuous (fun v : ℝ × ℝ × ℝ ↦ (F v).2.1) :=
        (continuous_fst.comp continuous_snd).comp hF_cont
      have hlim := (hcont_p'.tendsto _).comp hlim_u
      have hval : (F (Real.pi, α * s / 2, qstar)).2.1 = r ^ 2 - (qstar - s / 2) ^ 2 := by
        change (coherent2Field α β ccp h μ s Ω (Real.pi, α * s / 2, qstar)).2.1 = _
        rw [coherent2Field_apply, Real.cos_pi]; linarith [hr_sq]
      rwa [hval] at hlim
    have hsq_eq : (qstar - s / 2) ^ 2 = r ^ 2 := by
      linarith [tendsto_nhds_unique hp'_lim hp'_lim2]
    have hqstar_eq : qstar = s / 2 - r := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with h1 | h2 <;> linarith
    obtain ⟨_, _, hZ2, _, _⟩ := center_hamiltonianPiDiff_eq hα hΩ hcenter
    have hZ_eq : ZPiMinus α β ccp h μ s Ω = (Real.pi, α * s / 2, s / 2 - r) :=
      Prod.ext (by simp [ZPiMinus_apply]) hZ2
    have hu_Z : Tendsto u atTop (𝓝 (ZPiMinus α β ccp h μ s Ω)) := by
      rw [hZ_eq]
      exact hθ_lim.prodMk_nhds (hp_lim.prodMk_nhds (hqstar_eq ▸ hq_lim))
    exact hequiv.mp hu_Z
  · intro hH_lim
    have hu_Z := hequiv.mpr hH_lim
    have hq_lim : Tendsto (fun ξ ↦ (u ξ).2.2) atTop (𝓝 (ZPiMinus α β ccp h μ s Ω).2.2) :=
      (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hu_Z
    exact (hasAbsLimitInExtReal_iff _ _).mpr
      (Or.inl ⟨|(ZPiMinus α β ccp h μ s Ω).2.2|, (continuous_abs.tendsto _).comp hq_lim⟩)

/-- Uniform center-case forward dichotomy for `rightFlowSol` in the regime
$2\sqrt{-\mu_0}/\alpha_0 \le s_0$, $\Omega = \beta^- / \alpha + s^2/2$, and
$\Omega < h + \mu + \frac{s^2}{4}(1 - \alpha^2)$: every nearby trajectory extends $C^\infty$ to
$[0, \infty)$, stays strictly inside $\{q \le s/2 - c_q\}$, has an asymptotic energy limit
$H_{\lim} \le 0$, and satisfies the exact equivalence between convergence to `ZPiMinus`, right-hand
flatness `HasAbsLimitInExtReal`, and $\tilde{H} \to 0$. -/
theorem rightFlow_center_dichotomy {α₀ β₀ h₀ μ₀ : ℝ}
    (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀_lo : 2 * Real.sqrt (-μ₀) / α₀ ≤ s0Param α₀ β₀ h₀ μ₀) :
    let P₀ := baseParam7 α₀ β₀ h₀ μ₀
    ∃ δP > 0, ∃ δx > 0, ∃ T₀ ≥ 0, ∃ cθ > 0, ∃ C_tr > 0, ∃ c_q > 0, ∃ M_z > 0,
      ∀ P ∈ Metric.ball P₀ δP,
        P.2.2.2.2.2.2 = betaMinus P.2.2.1 P.1 / P.2.1 + P.2.2.2.2.2.1 ^ 2 / 2 →
        P.2.2.2.2.2.2 < P.2.2.2.1 + P.2.2.2.2.1 +
          P.2.2.2.2.2.1 ^ 2 / 4 * (1 - P.2.1 ^ 2) →
        ∀ x₀ ∈ Metric.ball (homDWProfile μ₀ 1 0) δx,
          (∀ ξ ≥ 0,
            HasDerivAt (rightFlowSol P x₀)
              (coherent2Field P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1
                P.2.2.2.2.2.2 (rightFlowSol P x₀ ξ)) ξ ∧
            ContDiffAt ℝ (⊤ : ℕ∞)
              (fun q : Param7 × (ℝ × ℝ × ℝ) × ℝ ↦ rightFlowSol q.1 q.2.1 q.2.2)
              (P, x₀, ξ)) ∧
          (∀ ξ ≥ 0, (rightFlowSol P x₀ ξ).1 ∈ Set.Ioo 0 Real.pi) ∧
          Tendsto (fun ξ ↦ (rightFlowSol P x₀ ξ).1) atTop (𝓝 Real.pi) ∧
          (∀ ξ ≥ T₀, 0 < Real.pi - (rightFlowSol P x₀ ξ).1 ∧
            Real.pi - (rightFlowSol P x₀ ξ).1 ≤ C_tr * Real.exp (-cθ * ξ)) ∧
          (∀ ξ ≥ T₀,
            (rightFlowSol P x₀ ξ).2.2 ≤ P.2.2.2.2.2.1 / 2 - c_q ∧
            |(rightFlowSol P x₀ ξ).2.1| ≤ M_z ∧
            |(rightFlowSol P x₀ ξ).2.2| ≤ M_z) ∧
          (∃ H_lim : ℝ, H_lim ≤ 0 ∧
            Tendsto (fun ξ ↦ hamiltonianPiDiff P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1
              P.2.2.2.2.2.1 P.2.2.2.2.2.2 (rightFlowSol P x₀ ξ).2.1 (rightFlowSol P x₀ ξ).2.2)
              atTop (𝓝 H_lim)) ∧
          (Tendsto (rightFlowSol P x₀) atTop
              (𝓝 (ZPiMinus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1
                P.2.2.2.2.2.2)) ↔
            Tendsto (fun ξ ↦ hamiltonianPiDiff P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1
              P.2.2.2.2.2.1 P.2.2.2.2.2.2 (rightFlowSol P x₀ ξ).2.1 (rightFlowSol P x₀ ξ).2.2)
              atTop (𝓝 0)) ∧
          (HasAbsLimitInExtReal (fun ξ ↦ (rightFlowSol P x₀ ξ).2.2) atTop ↔
            Tendsto (fun ξ ↦ hamiltonianPiDiff P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1
              P.2.2.2.2.2.1 P.2.2.2.2.2.2 (rightFlowSol P x₀ ξ).2.1 (rightFlowSol P x₀ ξ).2.2)
              atTop (𝓝 0)) := by
  intro P₀
  obtain ⟨δP, hδP, δx, hδx, T₀, hT₀, _, _, cθ, hcθ, C_tr, hC_tr, c_q, hc_q,
    _, _, M_z, hM_z, _, _, _, _, href⟩ :=
    exists_uniform_rightFlow_trapping_refined hα₀ hμ₀ hs₀_lo
  refine ⟨δP, hδP, δx, hδx, T₀, hT₀, cθ, hcθ, C_tr, hC_tr, c_q, hc_q, M_z, hM_z,
    fun P hP hΩ hcenter x₀ hx₀ ↦ ?_⟩
  obtain ⟨⟨hccp_abs, hαP, _, _, _, _⟩, htr⟩ := href P hP
  have hccpP : P.1 ∈ Set.Ioo (-1 : ℝ) 1 := by
    have := abs_le.mp hccp_abs; exact ⟨by linarith, by linarith⟩
  obtain ⟨hsol, hθ_Ioo, hθ_lim, hθ_exp, htr_all⟩ := htr hΩ.le x₀ hx₀
  have hp_bd : ∀ ξ ≥ T₀, |(rightFlowSol P x₀ ξ).2.1| ≤ M_z := fun ξ hξ ↦ by
    simpa using (Complex.abs_re_le_norm (((rightFlowSol P x₀ ξ).2.1 : ℂ) +
      Complex.I * ((rightFlowSol P x₀ ξ).2.2 : ℂ))).trans (htr_all ξ hξ).2.2
  have hq_bd : ∀ ξ ≥ T₀, |(rightFlowSol P x₀ ξ).2.2| ≤ M_z := fun ξ hξ ↦ by
    simpa using (Complex.abs_im_le_norm (((rightFlowSol P x₀ ξ).2.1 : ℂ) +
      Complex.I * ((rightFlowSol P x₀ ξ).2.2 : ℂ))).trans (htr_all ξ hξ).2.2
  have hq_le : ∀ ξ ≥ T₀, (rightFlowSol P x₀ ξ).2.2 ≤ P.2.2.2.2.2.1 / 2 - c_q :=
    fun ξ hξ ↦ (htr_all ξ hξ).2.1
  have hH_ex := (exists_tendsto_hamiltonianPiDiff_atTop hαP hccpP hΩ hcenter hcθ hC_tr hc_q
    hM_z.le (fun ξ hξ ↦ (hsol ξ (hT₀.trans hξ)).1) hθ_exp hq_le hp_bd hq_bd).2
  have hZ_iff := tendsto_ZPiMinus_iff_hamiltonianPiDiff_tendsto_zero hαP hΩ hcenter hc_q hM_z.le
    hθ_lim hq_le hq_bd
  have hfl_iff := hasAbsLimitInExtReal_iff_hamiltonianPiDiff_tendsto_zero hαP hccpP hΩ hcenter
    hc_q hM_z.le (fun ξ hξ ↦ (hsol ξ (hT₀.trans hξ)).1)
    (fun ξ hξ ↦ hθ_Ioo ξ (hT₀.trans hξ)) hθ_lim hq_le hp_bd hq_bd
  exact ⟨hsol, hθ_Ioo, hθ_lim, hθ_exp, fun ξ hξ ↦ ⟨hq_le ξ hξ, hp_bd ξ hξ, hq_bd ξ hξ⟩,
    hH_ex, hZ_iff, hfl_iff⟩

/-! ### 4. Counterexample Witness for `cor:transition` (`main.tex:649`) -/

/-- Counterexample witness refuting both printed typos in Corollary 1 (`cor:transition`,
`main.tex:649, 653`):
1. **Reversed inequality $\Omega > s^2 / 2 + \beta^- / \alpha$**: perturbing $\Omega$ from
   $\Omega_0 = 2$ to $\Omega = 3$ at the center-case base $(\alpha, \beta, c_p, h, \mu, s) =
   (1, 0, 0, 4, -1, 2)$ ($h = h^\ast = 4$) satisfies $\Omega > \beta^- / \alpha + s^2/2$, yet
   $\mathrm{Im}\,\gamma^\pi > 0$ so the in-chart eigenvalues $-\mathrm{i}\gamma^\pi$ at
   `ZPiMinus` have strictly **positive** real part $\mathrm{Re}(-\mathrm{i}\gamma^\pi) > 0$
   (2D unstable, not 2D stable).
2. **`+ \alpha^2` sign typo**: at $(1, 0, 0, 5/2, -1, 2, 2)$, both
   $\Omega = \beta^- / \alpha + s^2/2$ and $\Omega < h + \mu + \frac{s^2}{4}(1 + \alpha^2)$ hold,
   yet $\mathrm{Im}\,\gamma^\pi > 0$ and no non-constant periodic orbits exist on
   $\{\theta = \pi\}$.
-/
theorem cor_transition_paper_counterexample :
    ((4 : ℝ) = hUpperThreshold 1 0 (-1) ∧
      betaMinus 0 0 / 1 + 2 ^ 2 / 2 < (3 : ℝ) ∧
      HasFDerivAt (coherent2Field 1 0 0 4 (-1) 2 3)
        (chartLinearizationCLM (-(zPiMinus 1 0 0 4 (-1) 2 3).re)
          (-(Complex.I * gammaPi 1 0 0 4 (-1) 2 3)))
        (ZPiMinus 1 0 0 4 (-1) 2 3) ∧
      0 < (gammaPi 1 0 0 4 (-1) 2 3).im ∧
      0 < (-(Complex.I * gammaPi 1 0 0 4 (-1) 2 3)).re) ∧
    ((2 : ℝ) = betaMinus 0 0 / 1 + 2 ^ 2 / 2 ∧
      (2 : ℝ) < 5 / 2 + (-1 : ℝ) + 2 ^ 2 / 4 * (1 + 1 ^ 2) ∧
      0 < (gammaPi 1 0 0 (5 / 2) (-1) 2 2).im ∧
      ∀ p q : ℝ → ℝ,
        IsCoherent2Sol 1 0 0 (5 / 2) (-1) 2 2 (fun ξ ↦ (Real.pi, p ξ, q ξ)) →
        ∀ T > 0, Function.Periodic (fun ξ ↦ (p ξ, q ξ)) T →
          ∀ ξ₁ ξ₂, (p ξ₁, q ξ₁) = (p ξ₂, q ξ₂)) := by
  have hgt : betaMinus 0 0 / 1 + 2 ^ 2 / 2 < (3 : ℝ) := by simp [betaMinus_apply]; norm_num
  have him : 0 < (gammaPi 1 0 0 4 (-1) 2 3).im := gammaPi_im_pos_of_gt zero_lt_one hgt
  have hre : 0 < (-(Complex.I * gammaPi 1 0 0 4 (-1) 2 3)).re := by
    simpa [Complex.mul_re] using him
  obtain ⟨hb1, hb2, _, hb4, hb5⟩ := prop_hamilton_pi_sign_counterexample
  exact ⟨⟨by simp [hUpperThreshold_apply]; norm_num, hgt,
      hasFDerivAt_coherent2Field_ZPiMinus ⟨by norm_num, by norm_num⟩, him, hre⟩,
    ⟨hb1, hb2, hb4, hb5⟩⟩

end Papers.arxiv_1907_07470
end
