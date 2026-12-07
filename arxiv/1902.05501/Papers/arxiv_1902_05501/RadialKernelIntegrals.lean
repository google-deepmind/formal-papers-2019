module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Carley, "Closed-form evaluation of
   potential integrals in the Boundary Element Method", arXiv:1902.05501,
   https://arxiv.org/abs/1902.05501. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1902_05501.LogTrigIntegrals
public import Papers.arxiv_1902_05501.ReferenceTrianglePolar

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Radial and Angular Kernel Integrals, Recursions, and Normal Derivatives

Formalizes Sections 3.1–3.2 (Eqs. (11a)–(20)) and Appendix A recursion relations
(Eqs. (36)–(39) and (41)–(43)) of Michael Carley, *Closed-form evaluation of potential integrals
in the Boundary Element Method*, `arXiv:1902.05501v1`.

## Main declarations

* **Inner radial integrals and $J_q$ recursion** (Eqs. (12)–(15)): `innerRadialK0`,
  `innerRadialKxy`, `innerJ`, proving exact closed-form radial integration (`innerRadialK0_eq`,
  `innerRadialK0_polar_eq`, `innerRadialKxy_eq`, `innerJ_succ_eq`, `innerJ_zero_eq`, and
  `innerJ_zero_polar_eq`).
* **2D angular kernel integrals and recursions** (Eqs. (11a)–(11c), (16a)–(16c), (36)–(38),
  (41)–(42)): `kernelK0`, `kernelKx`, `kernelKy`, `angularICos`, `angularISin`, proving their
  reductions to the trigonometric families of Appendix A (`kernelK0_eq`, `kernelKx_eq`,
  `kernelKy_eq`, `angularICos_zero_eq`, `angularICos_succ_eq`, `angularISin_zero_eq`,
  `angularISin_succ_eq`).
* **Normal derivatives and hypersingular second derivative** (Eqs. (17)–(20), (39), (43)):
  `hasDerivAt_kernelK0_of_pos`, `hasDerivAt_kernelK0_of_neg`, `hasDerivAt_angularICos_succ_of_pos`,
  `hasDerivAt_angularICos_succ_of_neg`, `hasDerivAt_angularISin_succ_of_pos`,
  `hasDerivAt_angularISin_succ_of_neg`, `hasDerivAt_kernelKx_of_pos`,
  `hasDerivAt_kernelKx_of_neg`, `hasDerivAt_kernelKy_of_pos`, `hasDerivAt_kernelKy_of_neg`,
  and the Burton–Miller hypersingular second derivative `hasDerivAt_deriv_kernelK0_of_pos` and
  `hasDerivAt_deriv_kernelK0_of_neg`.

## Source correspondence

* `Manuscript.tex`, Section 3.1 (`sec:analysis:basic`, Eqs. (11a)–(19), lines 496–775), Section 3.2
  (`sec:analysis:hyper`, Eq. (20), lines 776–820), and Appendix A (`sec:basic:integrals`,
  Eqs. (36)–(39) and (41)–(43), lines 1240–1294):
  - Eqs. (11a)–(11c) (`equ:analysis:k:1`, `equ:analysis:k0:1`, lines 603–623) and Eqs. (16a)–(16c)
    (lines 682–723): `kernelK0`, `kernelKx`, `kernelKy`, `kernelK0_eq`, `kernelKx_eq`,
    `kernelKy_eq`.
  - Eqs. (12)–(15) (lines 627–678): `innerRadialK0`, `innerRadialKxy`, `innerJ`,
    `innerJ_eq_t_integral`, `innerJ_succ_eq`, `innerJ_zero_eq`, `innerJ_zero_polar_eq`.
  - Eqs. (17)–(19) (`equ:analysis:dk:0`, `equ:analysis:dk:x`, `equ:terms:dz:1`, lines 727–769):
    `hasDerivAt_kernelK0_of_pos`/`_neg`, `hasDerivAt_kernelKx_of_pos`/`_neg`,
    `hasDerivAt_kernelKy_of_pos`/`_neg`.
  - Eq. (20) (`equ:analysis:d2k:0`, lines 799–820): `hasDerivAt_deriv_kernelK0_of_pos`/`_neg`.

## Formalization notes

* Section 3.1, Eq. (12) (line 633): the evaluated upper limit prints $R$ in place of
  $\overline{R} = (\overline{r}^2 + z^2)^{1/2}$ before substituting
  $\overline{R} = S\Delta/\cos\theta$; `innerRadialK0_eq` evaluates the upper limit at
  `RDist rbar z`.
-/

public section

open Filter MeasureTheory Real Set
open scoped Real Interval Topology

namespace Papers.arxiv_1902_05501

noncomputable section

/-! ### 1. Inner radial integrals and J_q recursion (lines 627–678) -/

/-- Inner radial integral $k^q \int_0^{\overline{r}} (R - |z|)^q \frac{r}{R}\,\mathrm{d}r$
entering $K_{q,0}$ (line 628). -/
def innerRadialK0 (k z rbar : ℝ) (q : ℕ) : ℝ :=
  k ^ q * ∫ r in (0 : ℝ)..rbar, (RDist r z - |z|) ^ q * (r / RDist r z)

/-- Inner radial integral $k^q \int_0^{\overline{r}} (R - |z|)^q \frac{r^2}{R}\,\mathrm{d}r$
entering $K_{q,x}$ and $K_{q,y}$ (line 639). -/
def innerRadialKxy (k z rbar : ℝ) (q : ℕ) : ℝ :=
  k ^ q * ∫ r in (0 : ℝ)..rbar, (RDist r z - |z|) ^ q * (r ^ 2 / RDist r z)

/-- Auxiliary radial integral $J_q = \frac{k^q}{2} \int_0^{\overline{r}}
\frac{(R - |z|)^{q+1}}{R}\,\mathrm{d}r$, equivalent via $t = \sqrt{R + |z|}$ to
$k^q \int_{\sqrt{2|z|}}^{\sqrt{\overline{R} + |z|}} (t^2 - 2|z|)^{q + 1/2}\,\mathrm{d}t$
(line 653). -/
def innerJ (k z rbar : ℝ) (q : ℕ) : ℝ :=
  (k ^ q / 2) * ∫ r in (0 : ℝ)..rbar, (RDist r z - |z|) ^ (q + 1) / RDist r z

/-- Definitional unfolding of `innerRadialK0`. -/
theorem innerRadialK0_def (k z rbar : ℝ) (q : ℕ) :
    innerRadialK0 k z rbar q =
      k ^ q * ∫ r in (0 : ℝ)..rbar, (RDist r z - |z|) ^ q * (r / RDist r z) := by rfl

/-- Definitional unfolding of `innerRadialKxy`. -/
theorem innerRadialKxy_def (k z rbar : ℝ) (q : ℕ) :
    innerRadialKxy k z rbar q =
      k ^ q * ∫ r in (0 : ℝ)..rbar, (RDist r z - |z|) ^ q * (r ^ 2 / RDist r z) := by rfl

/-- Definitional unfolding of `innerJ`. -/
theorem innerJ_def (k z rbar : ℝ) (q : ℕ) :
    innerJ k z rbar q =
      (k ^ q / 2) * ∫ r in (0 : ℝ)..rbar, (RDist r z - |z|) ^ (q + 1) / RDist r z := by rfl

@[simp, grind =] lemma innerRadialK0_neg_z (k z rbar : ℝ) (q : ℕ) :
    innerRadialK0 k (-z) rbar q = innerRadialK0 k z rbar q := by
  simp [innerRadialK0, RDist_def]

@[simp, grind =] lemma innerRadialKxy_neg_z (k z rbar : ℝ) (q : ℕ) :
    innerRadialKxy k (-z) rbar q = innerRadialKxy k z rbar q := by
  simp [innerRadialKxy, RDist_def]

@[simp, grind =] lemma innerJ_neg_z (k z rbar : ℝ) (q : ℕ) :
    innerJ k (-z) rbar q = innerJ k z rbar q := by
  simp [innerJ, RDist_def]

private lemma hasDerivAt_RDist_fst {z : ℝ} (hz : z ≠ 0) (r : ℝ) :
    HasDerivAt (fun x ↦ RDist x z) (r / RDist r z) r := by
  have hpos : 0 < r ^ 2 + z ^ 2 := by positivity
  have hd : HasDerivAt (fun x ↦ x ^ 2 + z ^ 2) ((2 : ℕ) * r ^ (2 - 1)) r :=
    (hasDerivAt_pow 2 r).add_const (z ^ 2)
  have hR : RDist r z ≠ 0 := (RDist_pos_of_ne_zero (Or.inr hz)).ne'
  rw [RDist_def] at hR
  simp only [RDist_def]
  refine (hd.sqrt hpos.ne').congr_deriv ?_
  field_simp [hR]; ring

private lemma continuous_RDist_fst (z : ℝ) : Continuous (fun r ↦ RDist r z) := by
  simp only [RDist_def]; fun_prop

/-- Exact closed-form evaluation of `innerRadialK0` for $z \neq 0$ (line 633):
$k^q \int_0^{\overline{r}} (R - |z|)^q \frac{r}{R}\,\mathrm{d}r =
\frac{k^q (R(\overline{r}, z) - |z|)^{q+1}}{q + 1}$. -/
theorem innerRadialK0_eq {z : ℝ} (hz : z ≠ 0) (k rbar : ℝ) (q : ℕ) :
    innerRadialK0 k z rbar q = k ^ q * (RDist rbar z - |z|) ^ (q + 1) / (q + 1 : ℝ) := by
  have hq : (q + 1 : ℝ) ≠ 0 := by positivity
  have hcont : Continuous (fun r ↦ (RDist r z - |z|) ^ q * (r / RDist r z)) := by
    refine (((continuous_RDist_fst z).sub continuous_const).pow q).mul ?_
    exact continuous_id.div (continuous_RDist_fst z) fun r ↦
      (RDist_pos_of_ne_zero (Or.inr hz)).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := rbar)
    (f := fun r ↦ (RDist r z - |z|) ^ (q + 1) / (q + 1 : ℝ))
    (fun r _ ↦ by
      have hd := (((hasDerivAt_RDist_fst hz r).sub_const |z|).pow (q + 1)).div_const (q + 1 : ℝ)
      refine hd.congr_deriv ?_
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      field_simp [hq])
    (hcont.intervalIntegrable 0 rbar)
  have h0 : RDist 0 z = |z| := by
    rw [RDist_def, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
  rw [innerRadialK0, hftc, h0, sub_self, zero_pow (Nat.succ_ne_zero q), zero_div, sub_zero]
  ring

/-- Polar form of `innerRadialK0` along $\overline{r}(\theta) = s / \cos\theta$ (line 635):
$k^q \int_0^{\overline{r}(\theta)} (R - |z|)^q \frac{r}{R}\,\mathrm{d}r =
\frac{S (k S)^q}{q + 1} \left(\frac{\Delta}{\cos\theta} - \alpha\right)^{q+1}$. -/
theorem innerRadialK0_polar_eq {s z θ : ℝ} (hs : 0 < s) (hz : z ≠ 0)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) (k : ℝ) (q : ℕ) :
    innerRadialK0 k z (rBarPolar s θ) q =
      (slantHeightS s z * (k * slantHeightS s z) ^ q / (q + 1 : ℝ)) *
        (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) := by
  rw [innerRadialK0_eq hz, ← RBarPolar_eq_RDist hs z hθ, RBarPolar_sub_abs_eq hs z θ, mul_pow]
  ring

/-- Exact reduction of `innerRadialKxy` to $J_q$ for $z \neq 0$ (line 642):
$k^q \int_0^{\overline{r}} (R - |z|)^q \frac{r^2}{R}\,\mathrm{d}r =
\frac{k^q \overline{r}}{q + 2}(R(\overline{r}, z) - |z|)^{q+1} + \frac{2|z|}{q + 2} J_q$. -/
theorem innerRadialKxy_eq {z : ℝ} (hz : z ≠ 0) (k rbar : ℝ) (q : ℕ) :
    innerRadialKxy k z rbar q =
      (k ^ q * rbar / (q + 2 : ℝ)) * (RDist rbar z - |z|) ^ (q + 1) +
        (2 * |z| / (q + 2 : ℝ)) * innerJ k z rbar q := by
  have hq : (q + 2 : ℝ) ≠ 0 := by positivity
  have hR_ne : ∀ r : ℝ, RDist r z ≠ 0 := fun r ↦ (RDist_pos_of_ne_zero (Or.inr hz)).ne'
  have hcont1 : Continuous (fun r ↦ (RDist r z - |z|) ^ q * (r ^ 2 / RDist r z)) := by
    refine (((continuous_RDist_fst z).sub continuous_const).pow q).mul ?_
    exact (continuous_pow 2).div (continuous_RDist_fst z) hR_ne
  have hcont2 : Continuous (fun r ↦ (RDist r z - |z|) ^ (q + 1) / RDist r z) :=
    (((continuous_RDist_fst z).sub continuous_const).pow (q + 1)).div
      (continuous_RDist_fst z) hR_ne
  have hi1 : IntervalIntegrable (fun r ↦ (RDist r z - |z|) ^ q * (r ^ 2 / RDist r z))
      volume 0 rbar := hcont1.intervalIntegrable 0 rbar
  have hi2 : IntervalIntegrable (fun r ↦ (RDist r z - |z|) ^ (q + 1) / RDist r z)
      volume 0 rbar := hcont2.intervalIntegrable 0 rbar
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := rbar)
    (f := fun r ↦ (r / (q + 2 : ℝ)) * (RDist r z - |z|) ^ (q + 1))
    (f' := fun r ↦ (RDist r z - |z|) ^ q * (r ^ 2 / RDist r z) -
      (|z| / (q + 2 : ℝ)) * ((RDist r z - |z|) ^ (q + 1) / RDist r z))
    (fun r _ ↦ by
      have hd1 : HasDerivAt (fun x ↦ x / (q + 2 : ℝ)) (1 / (q + 2 : ℝ)) r :=
        (hasDerivAt_id r).div_const (q + 2 : ℝ)
      have hd2 := ((hasDerivAt_RDist_fst hz r).sub_const |z|).pow (q + 1)
      refine (hd1.mul hd2).congr_deriv ?_
      dsimp only [Pi.pow_apply]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      have hRsq : RDist r z ^ 2 = r ^ 2 + z ^ 2 := RDist_sq r z
      have habs : |z| ^ 2 = z ^ 2 := sq_abs z
      field_simp [hq, hR_ne r]
      linear_combination (RDist r z - |z|) ^ q * (hRsq - habs))
    (hi1.sub (hi2.const_mul (|z| / (q + 2 : ℝ))))
  rw [intervalIntegral.integral_sub hi1 (hi2.const_mul _), intervalIntegral.integral_const_mul,
    zero_div, zero_mul, sub_zero] at hftc
  rw [innerRadialKxy, innerJ, sub_eq_iff_eq_add.mp hftc]
  ring

/-- Upward recursion for $J_{q+1}$ in terms of $J_q$ for $z \neq 0$ (line 661):
$J_{q+1} = \frac{k^{q+1}\overline{r}}{2(q+2)}(\overline{R} - |z|)^{q+1} -
k|z|\frac{2q+3}{q+2} J_q$. -/
theorem innerJ_succ_eq {z : ℝ} (hz : z ≠ 0) (k rbar : ℝ) (q : ℕ) :
    innerJ k z rbar (q + 1) =
      (k ^ (q + 1) * rbar / (2 * (q + 2 : ℝ))) * (RDist rbar z - |z|) ^ (q + 1) -
        k * |z| * ((2 * (q : ℝ) + 3) / (q + 2 : ℝ)) * innerJ k z rbar q := by
  have hq : (q + 2 : ℝ) ≠ 0 := by positivity
  have hR_ne : ∀ r : ℝ, RDist r z ≠ 0 := fun r ↦ (RDist_pos_of_ne_zero (Or.inr hz)).ne'
  have hcont1 : Continuous (fun r ↦ (RDist r z - |z|) ^ (q + 2) / RDist r z) :=
    (((continuous_RDist_fst z).sub continuous_const).pow (q + 2)).div
      (continuous_RDist_fst z) hR_ne
  have hcont2 : Continuous (fun r ↦ (RDist r z - |z|) ^ (q + 1) / RDist r z) :=
    (((continuous_RDist_fst z).sub continuous_const).pow (q + 1)).div
      (continuous_RDist_fst z) hR_ne
  have hi1 : IntervalIntegrable (fun r ↦ (RDist r z - |z|) ^ (q + 2) / RDist r z)
      volume 0 rbar := hcont1.intervalIntegrable 0 rbar
  have hi2 : IntervalIntegrable (fun r ↦ (RDist r z - |z|) ^ (q + 1) / RDist r z)
      volume 0 rbar := hcont2.intervalIntegrable 0 rbar
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := rbar)
    (f := fun r ↦ (r / (q + 2 : ℝ)) * (RDist r z - |z|) ^ (q + 1))
    (f' := fun r ↦ (RDist r z - |z|) ^ (q + 2) / RDist r z +
      (|z| * (2 * (q : ℝ) + 3) / (q + 2 : ℝ)) * ((RDist r z - |z|) ^ (q + 1) / RDist r z))
    (fun r _ ↦ by
      have hd1 : HasDerivAt (fun x ↦ x / (q + 2 : ℝ)) (1 / (q + 2 : ℝ)) r :=
        (hasDerivAt_id r).div_const (q + 2 : ℝ)
      have hd2 := ((hasDerivAt_RDist_fst hz r).sub_const |z|).pow (q + 1)
      refine (hd1.mul hd2).congr_deriv ?_
      dsimp only [Pi.pow_apply]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      have hRsq : RDist r z ^ 2 = r ^ 2 + z ^ 2 := RDist_sq r z
      have habs : |z| ^ 2 = z ^ 2 := sq_abs z
      field_simp [hq, hR_ne r]
      linear_combination -((q : ℝ) + 1) * (RDist r z - |z|) ^ q * (hRsq - habs))
    (hi1.add (hi2.const_mul _))
  rw [intervalIntegral.integral_add hi1 (hi2.const_mul _), intervalIntegral.integral_const_mul,
    zero_div, zero_mul, sub_zero] at hftc
  rw [innerJ, innerJ, pow_succ, eq_sub_of_add_eq hftc]
  field_simp

/-- Seed evaluation of $J_0$ for $z \neq 0$ and $0 \le \overline{r}$ (line 672):
$J_0 = \frac{\overline{r}}{2} - \frac{|z|}{2} \log\frac{R(\overline{r}, z) + \overline{r}}{|z|}$. -/
theorem innerJ_zero_eq {z rbar : ℝ} (hz : z ≠ 0) (hrbar : 0 ≤ rbar) (k : ℝ) :
    innerJ k z rbar 0 =
      rbar / 2 - (|z| / 2) * Real.log ((RDist rbar z + rbar) / |z|) := by
  have habs_pos : 0 < |z| := abs_pos.mpr hz
  have hR_pos : ∀ r : ℝ, 0 < RDist r z := fun r ↦ RDist_pos_of_ne_zero (Or.inr hz)
  have hsum_pos : ∀ r ∈ [[(0 : ℝ), rbar]], 0 < RDist r z + r := by
    intro r hr
    rw [Set.uIcc_of_le hrbar] at hr
    linarith [hR_pos r, hr.1]
  have hcont : Continuous (fun r ↦ (RDist r z - |z|) ^ 1 / RDist r z) :=
    (((continuous_RDist_fst z).sub continuous_const).pow 1).div
      (continuous_RDist_fst z) fun r ↦ (hR_pos r).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := rbar)
    (f := fun r ↦ r - |z| * Real.log (RDist r z + r))
    (fun r hr ↦ by
      have hd1 := ((hasDerivAt_RDist_fst hz r).add (hasDerivAt_id r)).log (hsum_pos r hr).ne'
      refine ((hasDerivAt_id r).sub (hd1.const_mul |z|)).congr_deriv ?_
      dsimp only [Pi.add_apply, id_eq]
      have hRsq : RDist r z ^ 2 = r ^ 2 + z ^ 2 := RDist_sq r z
      have habs : |z| ^ 2 = z ^ 2 := sq_abs z
      field_simp [(hR_pos r).ne', (hsum_pos r hr).ne']
      ring)
    (hcont.intervalIntegrable 0 rbar)
  have h0 : RDist 0 z = |z| := by
    rw [RDist_def, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
  rw [innerJ, pow_zero, zero_add, hftc, h0, add_zero, zero_sub,
    Real.log_div (hsum_pos rbar (Set.right_mem_uIcc)).ne' habs_pos.ne']
  ring

/-- Polar trigonometric seed evaluation of $J_0$ (line 675):
$J_0 = \frac{s}{2\cos\theta} + \frac{|z|}{4}\log\frac{\Delta - \alpha'}{\Delta + \alpha'}$. -/
theorem innerJ_zero_polar_eq {s z θ : ℝ} (hs : 0 < s) (hz : z ≠ 0)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) (k : ℝ) :
    innerJ k z (rBarPolar s θ) 0 =
      s / (2 * Real.cos θ) +
        (|z| / 4) * Real.log
          ((deltaFactor (alphaParam s z) θ - alphaPrime (alphaParam s z)) /
            (deltaFactor (alphaParam s z) θ + alphaPrime (alphaParam s z))) := by
  have hcos := Real.cos_pos_of_mem_Ioo hθ
  have hrbar_nn : 0 ≤ rBarPolar s θ := by rw [rBarPolar_def]; exact div_nonneg hs.le hcos.le
  have hα0 := alphaParam_pos hs hz
  have hα1 := alphaParam_lt_one hs z
  have hS := slantHeightS_pos hs z
  have hap := alphaPrime_alphaParam hs z
  have hsub_pos := deltaFactor_sub_alphaPrime_pos hα0 hα1 hθ
  have hadd_pos := deltaFactor_add_alphaPrime_pos hα0.le hα1 θ
  rw [innerJ_zero_eq hz hrbar_nn k, ← RBarPolar_eq_RDist hs z hθ, rBarPolar_def, RBarPolar_def]
  have hratio : (deltaFactor (alphaParam s z) θ - alphaPrime (alphaParam s z)) /
      (deltaFactor (alphaParam s z) θ + alphaPrime (alphaParam s z)) =
      (((slantHeightS s z * deltaFactor (alphaParam s z) θ / Real.cos θ + s / Real.cos θ) /
        |z|) ^ (2 : ℕ))⁻¹ := by
    rw [hap, alphaParam_def]
    have hdsq := deltaFactor_sq hα0.le hα1 θ
    rw [alphaParam_sq] at hdsq
    rw [alphaParam_def] at hdsq
    have htrig := Real.sin_sq_add_cos_sq θ
    have hsin_sq : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := eq_sub_of_add_eq htrig
    have hSsq : slantHeightS s z ^ 2 = s ^ 2 + z ^ 2 := slantHeightS_sq s z
    have habs_sq : |z| ^ 2 = z ^ 2 := sq_abs z
    rw [← habs_sq] at hdsq
    have hd1 := deltaFactor_pos hα0.le hα1 θ
    rw [alphaParam_def] at hd1
    have hden_ne : deltaFactor (|z| / slantHeightS s z) θ + s / slantHeightS s z ≠ 0 := by
      rw [← alphaParam_def, ← hap]; exact hadd_pos.ne'
    have hbig_ne : slantHeightS s z * deltaFactor (|z| / slantHeightS s z) θ / Real.cos θ +
        s / Real.cos θ ≠ 0 :=
      (add_pos (div_pos (mul_pos hS hd1) hcos) (div_pos hs hcos)).ne'
    have hden2_ne : slantHeightS s z * deltaFactor (|z| / slantHeightS s z) θ + s ≠ 0 :=
      (add_pos (mul_pos hS hd1) hs).ne'
    field_simp [hcos.ne', hS.ne', (abs_pos.mpr hz).ne', hden_ne, hbig_ne, hden2_ne]
    ring_nf
    rw [div_eq_mul_inv] at hdsq
    rw [hdsq, hsin_sq]
    field_simp [hS.ne']
    rw [hSsq, habs_sq]
    ring
  rw [hratio, Real.log_inv, Real.log_pow]
  push_cast
  ring

/-- Change-of-variables equivalence connecting `innerJ` to the $t = \sqrt{R + |z|}$ integral of
Section 3.1 (`sec:analysis:basic`, `Manuscript.tex:653-656`):
$J_q = k^q \int_{\sqrt{2|z|}}^{\sqrt{\overline{R} + |z|}} (t^2 - 2|z|)^{q + 1/2}\,\mathrm{d}t$. -/
theorem innerJ_eq_t_integral {z rbar : ℝ} (hz : z ≠ 0) (hrbar : 0 ≤ rbar) (k : ℝ) (q : ℕ) :
    innerJ k z rbar q =
      k ^ q * ∫ t in Real.sqrt (2 * |z|)..Real.sqrt (RDist rbar z + |z|),
        (t ^ 2 - 2 * |z|) ^ ((q : ℝ) + 1 / 2) := by
  let φ : ℝ → ℝ := fun r ↦ Real.sqrt (RDist r z + |z|)
  let φ' : ℝ → ℝ := fun r ↦ r / (2 * RDist r z * φ r)
  let f : ℝ → ℝ := fun t ↦ (t ^ 2 - 2 * |z|) ^ ((q : ℝ) + 1 / 2)
  have hR_pos : ∀ r : ℝ, 0 < RDist r z := fun _ ↦ RDist_pos_of_ne_zero (Or.inr hz)
  have hφ_arg_pos : ∀ r : ℝ, 0 < RDist r z + |z| := fun r ↦
    add_pos (hR_pos r) (abs_pos.mpr hz)
  have hφ_pos : ∀ r : ℝ, 0 < φ r := fun r ↦ Real.sqrt_pos.mpr (hφ_arg_pos r)
  have hφ_cont : Continuous φ := ((continuous_RDist_fst z).add continuous_const).sqrt
  have hφ'_cont : Continuous φ' :=
    continuous_id.div ((continuous_const.mul (continuous_RDist_fst z)).mul hφ_cont)
      fun r ↦ mul_ne_zero (mul_ne_zero two_ne_zero (hR_pos r).ne') (hφ_pos r).ne'
  have hf_cont : Continuous f :=
    ((continuous_pow 2).sub continuous_const).rpow_const fun _ ↦ Or.inr (by positivity)
  have hderiv : ∀ r ∈ [[(0 : ℝ), rbar]], HasDerivAt φ (φ' r) r := fun r _ ↦ by
    refine (((hasDerivAt_RDist_fst hz r).add_const |z|).sqrt
      (hφ_arg_pos r).ne').congr_deriv ?_
    dsimp only [φ', φ]; ring
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := rbar)
    hderiv hφ'_cont.continuousOn hf_cont.continuousOn
  have hφ0 : φ 0 = Real.sqrt (2 * |z|) := by
    simp [φ, RDist_def, Real.sqrt_sq_eq_abs, two_mul]
  have hcongr : ∫ r in (0 : ℝ)..rbar, f (φ r) * φ' r =
      (1 / 2 : ℝ) * ∫ r in (0 : ℝ)..rbar, (RDist r z - |z|) ^ (q + 1) / RDist r z := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le hrbar] at hr
    have hR_ge : |z| ≤ RDist r z := by
      rw [RDist_def, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
    have hd_nn : 0 ≤ RDist r z - |z| := sub_nonneg.mpr hR_ge
    have hφ_sq : φ r ^ 2 - 2 * |z| = RDist r z - |z| := by
      dsimp only [φ]; rw [Real.sq_sqrt (hφ_arg_pos r).le]; ring
    have hr_sq : r ^ 2 = (RDist r z - |z|) * (RDist r z + |z|) := by
      have h1 := RDist_sq r z; have h2 : |z| ^ 2 = z ^ 2 := sq_abs z; linarith
    have hr_eq : r = Real.sqrt (RDist r z - |z|) * φ r := by
      calc r = Real.sqrt (r ^ 2) := (Real.sqrt_sq hr.1).symm
        _ = Real.sqrt ((RDist r z - |z|) * (RDist r z + |z|)) := by rw [hr_sq]
        _ = Real.sqrt (RDist r z - |z|) * φ r := Real.sqrt_mul hd_nn _
    have hrpow : (RDist r z - |z|) ^ ((q : ℝ) + 1 / 2) * Real.sqrt (RDist r z - |z|) =
        (RDist r z - |z|) ^ (q + 1) := by
      rw [Real.sqrt_eq_rpow]
      rcases eq_or_lt_of_le hd_nn with hzero | hpos
      · rw [← hzero, Real.zero_rpow (by positivity), zero_mul, zero_pow (Nat.succ_ne_zero q)]
      · rw [← Real.rpow_add hpos, show ((q : ℝ) + 1 / 2) + 1 / 2 = ((q + 1 : ℕ) : ℝ) by
          push_cast; ring, Real.rpow_natCast]
    dsimp only [f, φ']
    rw [hφ_sq]
    have hφr_ne : φ r ≠ 0 := (hφ_pos r).ne'
    have hRr_ne : RDist r z ≠ 0 := (hR_pos r).ne'
    calc (RDist r z - |z|) ^ ((q : ℝ) + 1 / 2) * (r / (2 * RDist r z * φ r))
        = (RDist r z - |z|) ^ ((q : ℝ) + 1 / 2) *
            ((Real.sqrt (RDist r z - |z|) * φ r) / (2 * RDist r z * φ r)) :=
            congrArg (fun u ↦
              (RDist r z - |z|) ^ ((q : ℝ) + 1 / 2) * (u / (2 * RDist r z * φ r))) hr_eq
      _ = ((RDist r z - |z|) ^ ((q : ℝ) + 1 / 2) * Real.sqrt (RDist r z - |z|)) /
            (2 * RDist r z) := by field_simp [hφr_ne, hRr_ne]
      _ = 1 / 2 * ((RDist r z - |z|) ^ (q + 1) / RDist r z) := by rw [hrpow]; ring
  change ∫ r in (0 : ℝ)..rbar, f (φ r) * φ' r = _ at hsub
  rw [innerJ_def, ← hφ0, ← hsub, hcongr]; ring

/-! ### 2. 2D angular kernel integrals K_{q,0}, K_{q,x}, K_{q,y} and I_{q,c}, I_{q,s} -/

/-- Angular kernel integral $K_{q,0} = k^q \int_a^b \int_0^{\overline{r}(\theta)}
(R - |z|)^q \frac{r}{R}\,\mathrm{d}r\,\mathrm{d}\theta$ (line 607). -/
def kernelK0 (k s z a b : ℝ) (q : ℕ) : ℝ :=
  ∫ θ in a..b, innerRadialK0 k z (rBarPolar s θ) q

/-- Angular cosine-moment kernel integral $K_{q,x} = k^q \int_a^b \int_0^{\overline{r}(\theta)}
(R - |z|)^q \frac{r^2}{R}\,\mathrm{d}r \cos\theta\,\mathrm{d}\theta$ (line 612). -/
def kernelKx (k s z a b : ℝ) (q : ℕ) : ℝ :=
  ∫ θ in a..b, innerRadialKxy k z (rBarPolar s θ) q * Real.cos θ

/-- Angular sine-moment kernel integral $K_{q,y} = k^q \int_a^b \int_0^{\overline{r}(\theta)}
(R - |z|)^q \frac{r^2}{R}\,\mathrm{d}r \sin\theta\,\mathrm{d}\theta$ (line 617). -/
def kernelKy (k s z a b : ℝ) (q : ℕ) : ℝ :=
  ∫ θ in a..b, innerRadialKxy k z (rBarPolar s θ) q * Real.sin θ

/-- Auxiliary cosine angular integral $I_{q,c} = \int_a^b J_q \cos\theta\,\mathrm{d}\theta$
(line 714). -/
def angularICos (k s z a b : ℝ) (q : ℕ) : ℝ :=
  ∫ θ in a..b, innerJ k z (rBarPolar s θ) q * Real.cos θ

/-- Auxiliary sine angular integral $I_{q,s} = \int_a^b J_q \sin\theta\,\mathrm{d}\theta$
(line 718). -/
def angularISin (k s z a b : ℝ) (q : ℕ) : ℝ :=
  ∫ θ in a..b, innerJ k z (rBarPolar s θ) q * Real.sin θ

/-- Definitional unfolding of `kernelK0`. -/
theorem kernelK0_def (k s z a b : ℝ) (q : ℕ) :
    kernelK0 k s z a b q = ∫ θ in a..b, innerRadialK0 k z (rBarPolar s θ) q := by rfl

/-- Definitional unfolding of `kernelKx`. -/
theorem kernelKx_def (k s z a b : ℝ) (q : ℕ) :
    kernelKx k s z a b q = ∫ θ in a..b, innerRadialKxy k z (rBarPolar s θ) q * Real.cos θ := by rfl

/-- Definitional unfolding of `kernelKy`. -/
theorem kernelKy_def (k s z a b : ℝ) (q : ℕ) :
    kernelKy k s z a b q = ∫ θ in a..b, innerRadialKxy k z (rBarPolar s θ) q * Real.sin θ := by rfl

/-- Definitional unfolding of `angularICos`. -/
theorem angularICos_def (k s z a b : ℝ) (q : ℕ) :
    angularICos k s z a b q = ∫ θ in a..b, innerJ k z (rBarPolar s θ) q * Real.cos θ := by rfl

/-- Definitional unfolding of `angularISin`. -/
theorem angularISin_def (k s z a b : ℝ) (q : ℕ) :
    angularISin k s z a b q = ∫ θ in a..b, innerJ k z (rBarPolar s θ) q * Real.sin θ := by rfl

@[simp, grind =] lemma kernelK0_neg_z (k s z a b : ℝ) (q : ℕ) :
    kernelK0 k s (-z) a b q = kernelK0 k s z a b q := by
  simp [kernelK0]

@[simp, grind =] lemma kernelKx_neg_z (k s z a b : ℝ) (q : ℕ) :
    kernelKx k s (-z) a b q = kernelKx k s z a b q := by
  simp [kernelKx]

@[simp, grind =] lemma kernelKy_neg_z (k s z a b : ℝ) (q : ℕ) :
    kernelKy k s (-z) a b q = kernelKy k s z a b q := by
  simp [kernelKy]

@[simp, grind =] lemma angularICos_neg_z (k s z a b : ℝ) (q : ℕ) :
    angularICos k s (-z) a b q = angularICos k s z a b q := by
  simp [angularICos]

@[simp, grind =] lemma angularISin_neg_z (k s z a b : ℝ) (q : ℕ) :
    angularISin k s (-z) a b q = angularISin k s z a b q := by
  simp [angularISin]

private lemma continuousOn_secDeltaRatio_sub_alpha {s z a b : ℝ}
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) :
    ContinuousOn (fun θ ↦ secDeltaRatio (alphaParam s z) θ - alphaParam s z) [[a, b]] := by
  have hsub := uIcc_subset_Ioo_pi_div_two ha hb
  simp only [secDeltaRatio_def]
  exact ((continuous_deltaFactor _).continuousOn.div Real.continuous_cos.continuousOn
    fun θ hθ ↦ (Real.cos_pos_of_mem_Ioo (hsub hθ)).ne').sub continuousOn_const

private lemma continuousOn_innerJ {s z a b : ℝ} (hs : 0 < s)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) (k : ℝ) (q : ℕ) :
    ContinuousOn (fun θ ↦ innerJ k z (rBarPolar s θ) q) [[a, b]] := by
  have hsub := uIcc_subset_Ioo_pi_div_two ha hb
  have hrbar_cont : ContinuousOn (rBarPolar s) [[a, b]] := by
    rw [show rBarPolar s = fun θ ↦ s / Real.cos θ from funext (rBarPolar_def s)]
    exact continuousOn_const.div Real.continuous_cos.continuousOn fun θ hθ ↦
      (Real.cos_pos_of_mem_Ioo (hsub hθ)).ne'
  by_cases hz : z = 0
  · subst hz
    have hfun : ∀ θ ∈ [[a, b]], innerJ k 0 (rBarPolar s θ) q =
        (k ^ q / (2 * (q + 1 : ℝ))) * rBarPolar s θ ^ (q + 1) := by
      intro θ hθ
      have hpos : 0 < rBarPolar s θ := by
        rw [rBarPolar_def]; exact div_pos hs (Real.cos_pos_of_mem_Ioo (hsub hθ))
      have hR0 : ∀ r : ℝ, 0 ≤ r → RDist r 0 = r := fun r hr ↦ by
        rw [RDist_def, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hr]
      have hcongr : ∫ r in (0 : ℝ)..(rBarPolar s θ),
          (RDist r 0 - |(0 : ℝ)|) ^ (q + 1) / RDist r 0 =
          ∫ r in (0 : ℝ)..(rBarPolar s θ), r ^ q := by
        rw [intervalIntegral.integral_of_le hpos.le, intervalIntegral.integral_of_le hpos.le]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
        rw [hR0 r hr.1.le, abs_zero, sub_zero, pow_succ, mul_div_cancel_right₀ _ hr.1.ne']
      rw [innerJ, hcongr, integral_pow, zero_pow (Nat.succ_ne_zero q), sub_zero]
      field_simp
    exact (continuousOn_const.mul (hrbar_cont.pow (q + 1))).congr hfun
  · induction q with
    | zero =>
      refine ContinuousOn.congr ?_ fun θ hθ ↦ innerJ_zero_eq hz
        (by rw [rBarPolar_def]; exact div_nonneg hs.le (Real.cos_pos_of_mem_Ioo (hsub hθ)).le) k
      refine (hrbar_cont.div_const 2).sub (continuousOn_const.mul (ContinuousOn.log ?_ ?_))
      · refine (((continuous_RDist_fst z).comp_continuousOn hrbar_cont).add hrbar_cont).div_const _
      · intro θ hθ
        have hpos : 0 < rBarPolar s θ := by
          rw [rBarPolar_def]; exact div_pos hs (Real.cos_pos_of_mem_Ioo (hsub hθ))
        exact (div_pos (add_pos (RDist_pos_of_ne_zero (Or.inr hz)) hpos) (abs_pos.mpr hz)).ne'
    | succ q ih =>
      refine ContinuousOn.congr ?_ fun θ _ ↦ innerJ_succ_eq hz k (rBarPolar s θ) q
      have ht1 : ContinuousOn
          (fun θ ↦ (k ^ (q + 1) * rBarPolar s θ / (2 * ((q : ℝ) + 2))) *
            (RDist (rBarPolar s θ) z - |z|) ^ (q + 1)) [[a, b]] :=
        (((continuousOn_const.mul hrbar_cont).div_const _).mul
          ((((continuous_RDist_fst z).comp_continuousOn hrbar_cont).sub
            continuousOn_const).pow (q + 1)))
      have ht2 : ContinuousOn
          (fun θ ↦ k * |z| * ((2 * (q : ℝ) + 3) / ((q : ℝ) + 2)) *
            innerJ k z (rBarPolar s θ) q) [[a, b]] :=
        continuousOn_const.mul ih
      exact ht1.sub ht2

/-- Reduction of $K_{q,0}$ to the first family of Appendix A (line 684):
$K_{q,0} = \frac{S (k S)^q}{q + 1} \int_a^b
\left(\frac{\Delta}{\cos\theta} - \alpha\right)^{q+1}\,\mathrm{d}\theta$. -/
theorem kernelK0_eq {s z a b : ℝ} (hs : 0 < s) (hz : z ≠ 0)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) (k : ℝ) (q : ℕ) :
    kernelK0 k s z a b q =
      (slantHeightS s z * (k * slantHeightS s z) ^ q / (q + 1 : ℝ)) *
        ∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) := by
  have hsub := uIcc_subset_Ioo_pi_div_two ha hb
  rw [kernelK0, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun θ hθ ↦ innerRadialK0_polar_eq hs hz (hsub hθ) k q

/-- Reduction of $K_{q,x}$ to $I_{q,c}$ and the first family of Appendix A (line 692):
$K_{q,x} = \frac{s S (k S)^q}{q + 2} \int_a^b
\left(\frac{\Delta}{\cos\theta} - \alpha\right)^{q+1}\,\mathrm{d}\theta +
\frac{2|z|}{q + 2} I_{q,c}$. -/
theorem kernelKx_eq {s z a b : ℝ} (hs : 0 < s) (hz : z ≠ 0)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) (k : ℝ) (q : ℕ) :
    kernelKx k s z a b q =
      (s * slantHeightS s z * (k * slantHeightS s z) ^ q / (q + 2 : ℝ)) *
          (∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1)) +
        (2 * |z| / (q + 2 : ℝ)) * angularICos k s z a b q := by
  have hsub := uIcc_subset_Ioo_pi_div_two ha hb
  have hint1 : IntervalIntegrable
      (fun θ ↦ (s * slantHeightS s z * (k * slantHeightS s z) ^ q / (q + 2 : ℝ)) *
        (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1)) volume a b :=
    (continuousOn_const.mul
      ((continuousOn_secDeltaRatio_sub_alpha ha hb).pow (q + 1))).intervalIntegrable
  have hint2 : IntervalIntegrable
      (fun θ ↦ (2 * |z| / (q + 2 : ℝ)) * (innerJ k z (rBarPolar s θ) q * Real.cos θ))
      volume a b :=
    (continuousOn_const.mul
      ((continuousOn_innerJ hs ha hb k q).mul Real.continuous_cos.continuousOn)).intervalIntegrable
  rw [kernelKx, angularICos, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hint1 hint2]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  have hcos := (Real.cos_pos_of_mem_Ioo (hsub hθ)).ne'
  rw [innerRadialKxy_eq hz, ← RBarPolar_eq_RDist hs z (hsub hθ), RBarPolar_sub_abs_eq hs z θ,
    rBarPolar_def, mul_pow]
  field_simp [hcos]; ring

/-- Reduction of $K_{q,y}$ to $I_{q,s}$ and the second family of Appendix A (line 705):
$K_{q,y} = \frac{s S (k S)^q}{q + 2} \int_a^b
\left(\frac{\Delta}{\cos\theta} - \alpha\right)^{q+1}\frac{\sin\theta}{\cos\theta}\,\mathrm{d}\theta
+ \frac{2|z|}{q + 2} I_{q,s}$. -/
theorem kernelKy_eq {s z a b : ℝ} (hs : 0 < s) (hz : z ≠ 0)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) (k : ℝ) (q : ℕ) :
    kernelKy k s z a b q =
      (s * slantHeightS s z * (k * slantHeightS s z) ^ q / (q + 2 : ℝ)) *
          (∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
            (Real.sin θ / Real.cos θ)) +
        (2 * |z| / (q + 2 : ℝ)) * angularISin k s z a b q := by
  have hsub := uIcc_subset_Ioo_pi_div_two ha hb
  have htan_cont : ContinuousOn (fun θ ↦ Real.sin θ / Real.cos θ) [[a, b]] :=
    Real.continuous_sin.continuousOn.div Real.continuous_cos.continuousOn fun θ hθ ↦
      (Real.cos_pos_of_mem_Ioo (hsub hθ)).ne'
  have hint1 : IntervalIntegrable
      (fun θ ↦ (s * slantHeightS s z * (k * slantHeightS s z) ^ q / (q + 2 : ℝ)) *
        ((secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
          (Real.sin θ / Real.cos θ))) volume a b :=
    (continuousOn_const.mul
      (((continuousOn_secDeltaRatio_sub_alpha ha hb).pow (q + 1)).mul
        htan_cont)).intervalIntegrable
  have hint2 : IntervalIntegrable
      (fun θ ↦ (2 * |z| / (q + 2 : ℝ)) * (innerJ k z (rBarPolar s θ) q * Real.sin θ))
      volume a b :=
    (continuousOn_const.mul
      ((continuousOn_innerJ hs ha hb k q).mul Real.continuous_sin.continuousOn)).intervalIntegrable
  rw [kernelKy, angularISin, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hint1 hint2]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  have hcos := (Real.cos_pos_of_mem_Ioo (hsub hθ)).ne'
  rw [innerRadialKxy_eq hz, ← RBarPolar_eq_RDist hs z (hsub hθ), RBarPolar_sub_abs_eq hs z θ,
    rBarPolar_def, mul_pow]
  field_simp [hcos]; ring

/-- Closed-form seed identity $I_{0,c} = \frac{s}{2}(b - a) + \frac{|z|}{4} L_c$ (line 1245). -/
theorem angularICos_zero_eq {s z a b : ℝ} (hs : 0 < s) (hz : z ≠ 0)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) (k : ℝ) :
    angularICos k s z a b 0 = baseICos s z a b := by
  have hsub := uIcc_subset_Ioo_pi_div_two ha hb
  have hα0 := alphaParam_pos hs hz
  have hα1 := alphaParam_lt_one hs z
  have hlog_cont : ContinuousOn
      (fun θ ↦ Real.log
        ((deltaFactor (alphaParam s z) θ - alphaPrime (alphaParam s z)) /
          (deltaFactor (alphaParam s z) θ + alphaPrime (alphaParam s z)))) [[a, b]] := by
    refine ContinuousOn.log ?_ fun θ hθ ↦ ?_
    · exact ((continuous_deltaFactor _).continuousOn.sub continuousOn_const).div
        ((continuous_deltaFactor _).continuousOn.add continuousOn_const) fun θ _ ↦
        (deltaFactor_add_alphaPrime_pos hα0.le hα1 θ).ne'
    · exact (div_pos (deltaFactor_sub_alphaPrime_pos hα0 hα1 (hsub hθ))
        (deltaFactor_add_alphaPrime_pos hα0.le hα1 θ)).ne'
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ s / 2) volume a b :=
    continuousOn_const.intervalIntegrable
  have hint2 : IntervalIntegrable
      (fun θ ↦ (|z| / 4) * (Real.cos θ *
        Real.log ((deltaFactor (alphaParam s z) θ - alphaPrime (alphaParam s z)) /
          (deltaFactor (alphaParam s z) θ + alphaPrime (alphaParam s z))))) volume a b :=
    (continuousOn_const.mul (Real.continuous_cos.continuousOn.mul hlog_cont)).intervalIntegrable
  have hconst : s / 2 * (b - a) = ∫ _ : ℝ in a..b, s / 2 := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  simp only [alphaParam_def, slantHeightS_def] at hint2
  rw [angularICos, baseICos_def, logCosIntegral_def, hconst,
    ← intervalIntegral.integral_const_mul (|z| / 4), ← intervalIntegral.integral_add hint1 hint2]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  have hcos := (Real.cos_pos_of_mem_Ioo (hsub hθ)).ne'
  rw [innerJ_zero_polar_eq hs hz (hsub hθ) k, alphaParam_def, slantHeightS_def]
  field_simp [hcos]

/-- Upward recursion for $I_{q+1,c}$ (line 1242):
$I_{q+1,c} = \frac{s (k S)^{q+1}}{2(q + 2)} \int_a^b
\left(\frac{\Delta}{\cos\theta} - \alpha\right)^{q+1}\,\mathrm{d}\theta -
k |z| \frac{2q + 3}{q + 2} I_{q,c}$. -/
theorem angularICos_succ_eq {s z a b : ℝ} (hs : 0 < s) (hz : z ≠ 0)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) (k : ℝ) (q : ℕ) :
    angularICos k s z a b (q + 1) =
      (s * (k * slantHeightS s z) ^ (q + 1) / (2 * (q + 2 : ℝ))) *
          (∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1)) -
        k * |z| * ((2 * (q : ℝ) + 3) / (q + 2 : ℝ)) * angularICos k s z a b q := by
  have hsub := uIcc_subset_Ioo_pi_div_two ha hb
  have hint1 : IntervalIntegrable
      (fun θ ↦ (s * (k * slantHeightS s z) ^ (q + 1) / (2 * (q + 2 : ℝ))) *
        (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1)) volume a b :=
    (continuousOn_const.mul
      ((continuousOn_secDeltaRatio_sub_alpha ha hb).pow (q + 1))).intervalIntegrable
  have hint2 : IntervalIntegrable
      (fun θ ↦ k * |z| * ((2 * (q : ℝ) + 3) / (q + 2 : ℝ)) *
        (innerJ k z (rBarPolar s θ) q * Real.cos θ)) volume a b :=
    (continuousOn_const.mul
      ((continuousOn_innerJ hs ha hb k q).mul Real.continuous_cos.continuousOn)).intervalIntegrable
  rw [angularICos, angularICos, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hint1 hint2]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  have hcos := (Real.cos_pos_of_mem_Ioo (hsub hθ)).ne'
  rw [innerJ_succ_eq hz, ← RBarPolar_eq_RDist hs z (hsub hθ), RBarPolar_sub_abs_eq hs z θ,
    rBarPolar_def, mul_pow]
  field_simp [hcos]; ring

/-- Closed-form seed identity $I_{0,s} = -\frac{s}{2}(\log\cos b - \log\cos a) +
\frac{|z|}{4} L_s$ (line 1274). -/
theorem angularISin_zero_eq {s z a b : ℝ} (hs : 0 < s) (hz : z ≠ 0)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) (k : ℝ) :
    angularISin k s z a b 0 = baseISin s z a b := by
  have hsub := uIcc_subset_Ioo_pi_div_two ha hb
  have hα0 := alphaParam_pos hs hz
  have hα1 := alphaParam_lt_one hs z
  have hlog_cont : ContinuousOn
      (fun θ ↦ Real.log
        ((deltaFactor (alphaParam s z) θ - alphaPrime (alphaParam s z)) /
          (deltaFactor (alphaParam s z) θ + alphaPrime (alphaParam s z)))) [[a, b]] := by
    refine ContinuousOn.log ?_ fun θ hθ ↦ ?_
    · exact ((continuous_deltaFactor _).continuousOn.sub continuousOn_const).div
        ((continuous_deltaFactor _).continuousOn.add continuousOn_const) fun θ _ ↦
        (deltaFactor_add_alphaPrime_pos hα0.le hα1 θ).ne'
    · exact (div_pos (deltaFactor_sub_alphaPrime_pos hα0 hα1 (hsub hθ))
        (deltaFactor_add_alphaPrime_pos hα0.le hα1 θ)).ne'
  have htan_cont : ContinuousOn (fun θ ↦ Real.sin θ / Real.cos θ) [[a, b]] :=
    Real.continuous_sin.continuousOn.div Real.continuous_cos.continuousOn
      fun θ hθ ↦ (Real.cos_pos_of_mem_Ioo (hsub hθ)).ne'
  have hint1 : IntervalIntegrable (fun θ ↦ (s / 2) * (Real.sin θ / Real.cos θ)) volume a b :=
    (continuousOn_const.mul htan_cont).intervalIntegrable
  have hint2 : IntervalIntegrable
      (fun θ ↦ (|z| / 4) * (Real.sin θ *
        Real.log ((deltaFactor (alphaParam s z) θ - alphaPrime (alphaParam s z)) /
          (deltaFactor (alphaParam s z) θ + alphaPrime (alphaParam s z))))) volume a b :=
    (continuousOn_const.mul (Real.continuous_sin.continuousOn.mul hlog_cont)).intervalIntegrable
  simp only [alphaParam_def, slantHeightS_def] at hint2
  have htan_int : ∫ θ in a..b, (s / 2) * (Real.sin θ / Real.cos θ) =
      -(s / 2) * (Real.log (Real.cos b) - Real.log (Real.cos a)) := by
    rw [intervalIntegral.integral_const_mul]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
      (f := fun θ ↦ -Real.log (Real.cos θ))
      (fun θ hθ ↦ by
        have hcos := (Real.cos_pos_of_mem_Ioo (hsub hθ)).ne'
        refine ((Real.hasDerivAt_cos θ).log hcos).neg.congr_deriv ?_; field_simp [hcos])
      htan_cont.intervalIntegrable
    rw [hftc]; ring
  rw [angularISin, baseISin_def, logSinIntegral_def,
    ← htan_int, ← intervalIntegral.integral_const_mul (|z| / 4),
    ← intervalIntegral.integral_add hint1 hint2]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  have hcos := (Real.cos_pos_of_mem_Ioo (hsub hθ)).ne'
  rw [innerJ_zero_polar_eq hs hz (hsub hθ) k, alphaParam_def, slantHeightS_def]
  field_simp [hcos]

/-- Upward recursion for $I_{q+1,s}$ (line 1268):
$I_{q+1,s} = \frac{s (k S)^{q+1}}{2(q + 2)} \int_a^b
\left(\frac{\Delta}{\cos\theta} - \alpha\right)^{q+1}\frac{\sin\theta}{\cos\theta}\,\mathrm{d}\theta
- k |z| \frac{2q + 3}{q + 2} I_{q,s}$. -/
theorem angularISin_succ_eq {s z a b : ℝ} (hs : 0 < s) (hz : z ≠ 0)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) (k : ℝ) (q : ℕ) :
    angularISin k s z a b (q + 1) =
      (s * (k * slantHeightS s z) ^ (q + 1) / (2 * (q + 2 : ℝ))) *
          (∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
            (Real.sin θ / Real.cos θ)) -
        k * |z| * ((2 * (q : ℝ) + 3) / (q + 2 : ℝ)) * angularISin k s z a b q := by
  have hsub := uIcc_subset_Ioo_pi_div_two ha hb
  have htan_cont : ContinuousOn (fun θ ↦ Real.sin θ / Real.cos θ) [[a, b]] :=
    Real.continuous_sin.continuousOn.div Real.continuous_cos.continuousOn fun θ hθ ↦
      (Real.cos_pos_of_mem_Ioo (hsub hθ)).ne'
  have hint1 : IntervalIntegrable
      (fun θ ↦ (s * (k * slantHeightS s z) ^ (q + 1) / (2 * (q + 2 : ℝ))) *
        ((secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
          (Real.sin θ / Real.cos θ))) volume a b :=
    (continuousOn_const.mul
      (((continuousOn_secDeltaRatio_sub_alpha ha hb).pow (q + 1)).mul
        htan_cont)).intervalIntegrable
  have hint2 : IntervalIntegrable
      (fun θ ↦ k * |z| * ((2 * (q : ℝ) + 3) / (q + 2 : ℝ)) *
        (innerJ k z (rBarPolar s θ) q * Real.sin θ)) volume a b :=
    (continuousOn_const.mul
      ((continuousOn_innerJ hs ha hb k q).mul Real.continuous_sin.continuousOn)).intervalIntegrable
  rw [angularISin, angularISin, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hint1 hint2]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  have hcos := (Real.cos_pos_of_mem_Ioo (hsub hθ)).ne'
  rw [innerJ_succ_eq hz, ← RBarPolar_eq_RDist hs z (hsub hθ), RBarPolar_sub_abs_eq hs z θ,
    rBarPolar_def, mul_pow]
  field_simp [hcos]; ring

/-! ### 3. Normal derivatives and Burton–Miller hypersingular derivative
(lines 729–820, 1246–1287) -/

private lemma hasDerivAt_intervalIntegral_le {a b z₀ δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    {F F' : ℝ → ℝ → ℝ}
    (hF_cont : ∀ z ∈ Metric.ball z₀ δ, ContinuousOn (F z) (Icc a b))
    (hF'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2)
      (Metric.closedBall z₀ (δ / 2) ×ˢ Icc a b))
    (hdiff : ∀ z ∈ Metric.ball z₀ δ, ∀ θ ∈ Icc a b, HasDerivAt (F · θ) (F' z θ) z) :
    HasDerivAt (fun z ↦ ∫ θ in a..b, F z θ) (∫ θ in a..b, F' z₀ θ) z₀ := by
  have hcb_sub : Metric.closedBall z₀ (δ / 2) ⊆ Metric.ball z₀ δ :=
    Metric.closedBall_subset_ball (by linarith)
  have hcomp : IsCompact (Metric.closedBall z₀ (δ / 2) ×ˢ Icc a b) :=
    (ProperSpace.isCompact_closedBall z₀ (δ / 2)).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hF'_cont
  have hz₀_mem : z₀ ∈ Metric.closedBall z₀ (δ / 2) := Metric.mem_closedBall_self (by positivity)
  have hF'_z₀_cont : ContinuousOn (F' z₀) (Icc a b) :=
    hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun θ hθ ↦ ⟨hz₀_mem, hθ⟩
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.closedBall z₀ (δ / 2)) (μ := volume.restrict (Ioc a b))
    (Metric.closedBall_mem_nhds z₀ (by positivity))
    (by
      filter_upwards [Metric.ball_mem_nhds z₀ hδ] with z hz
      exact ((hF_cont z hz).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioc)
    ((hF_cont z₀ (hcb_sub hz₀_mem)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    ((hF'_z₀_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ z hz
      exact hC (z, θ) ⟨hz, Set.Ioc_subset_Icc_self hθ⟩)
    (integrable_const C)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ z hz
      exact hdiff z (hcb_sub hz) θ (Set.Ioc_subset_Icc_self hθ))
  simpa only [intervalIntegral.integral_of_le hab] using hmain.2

private lemma hasDerivAt_intervalIntegral_of_continuousOn
    {a b z₀ δ : ℝ} (hδ : 0 < δ) {F F' : ℝ → ℝ → ℝ}
    (hF_cont : ∀ z ∈ Metric.ball z₀ δ, ContinuousOn (F z) [[a, b]])
    (hF'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2)
      (Metric.closedBall z₀ (δ / 2) ×ˢ [[a, b]]))
    (hdiff : ∀ z ∈ Metric.ball z₀ δ, ∀ θ ∈ [[a, b]], HasDerivAt (F · θ) (F' z θ) z) :
    HasDerivAt (fun z ↦ ∫ θ in a..b, F z θ) (∫ θ in a..b, F' z₀ θ) z₀ := by
  rcases le_total a b with hab | hba
  · rw [Set.uIcc_of_le hab] at hF_cont hF'_cont hdiff
    exact hasDerivAt_intervalIntegral_le hab hδ hF_cont hF'_cont hdiff
  · rw [Set.uIcc_of_ge hba] at hF_cont hF'_cont hdiff
    have h := (hasDerivAt_intervalIntegral_le hba hδ hF_cont hF'_cont hdiff).neg
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_) |>.congr_deriv ?_
    · dsimp only [Pi.neg_apply]; rw [intervalIntegral.integral_symm b a]
    · rw [intervalIntegral.integral_symm b a]

private lemma hasDerivAt_RBarPolar_snd {s : ℝ} (hs : 0 < s) {θ : ℝ}
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) (z : ℝ) :
    HasDerivAt (fun w ↦ RBarPolar s w θ) (z / RBarPolar s z θ) z := by
  have hcos := Real.cos_pos_of_mem_Ioo hθ
  have hR_pos : 0 < RBarPolar s z θ := by
    rw [RBarPolar_def]
    exact div_pos (mul_pos (slantHeightS_pos hs z)
      (deltaFactor_pos (alphaParam_nonneg s z) (alphaParam_lt_one hs z) θ)) hcos
  have hfun : ∀ w : ℝ, RBarPolar s w θ = Real.sqrt (rBarPolar s θ ^ 2 + w ^ 2) := by
    intro w
    rw [RBarPolar_eq_RDist hs w hθ, RDist_def]
  simp_rw [hfun]
  have hd : HasDerivAt (fun w ↦ rBarPolar s θ ^ 2 + w ^ 2) (0 + 2 * z ^ (2 - 1)) z :=
    (hasDerivAt_const z _).add (hasDerivAt_pow 2 z)
  have hpos : 0 < rBarPolar s θ ^ 2 + z ^ 2 := by
    rw [rBarPolar_def]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (div_pos hs hcos)) (sq_nonneg z)
  refine (hd.sqrt hpos.ne').congr_deriv ?_
  have hR_eq : Real.sqrt (rBarPolar s θ ^ 2 + z ^ 2) = RBarPolar s z θ := (hfun z).symm
  rw [hR_eq]; field_simp [hR_pos.ne']; ring

private lemma continuousOn_RBarPolar_prod {s a b : ℝ} (hs : 0 < s)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ RBarPolar s p.1 p.2) (univ ×ˢ [[a, b]]) := by
  have hsub := uIcc_subset_Ioo_pi_div_two ha hb
  have heq : EqOn (fun p : ℝ × ℝ ↦ RBarPolar s p.1 p.2)
      (fun p : ℝ × ℝ ↦ Real.sqrt (rBarPolar s p.2 ^ 2 + p.1 ^ 2)) (univ ×ˢ [[a, b]]) :=
    fun p hp ↦ by dsimp only; rw [RBarPolar_eq_RDist hs p.1 (hsub hp.2), RDist_def]
  refine ContinuousOn.congr ?_ heq
  have hrbar : ContinuousOn (fun p : ℝ × ℝ ↦ rBarPolar s p.2) (univ ×ˢ [[a, b]]) := by
    simp only [rBarPolar_def]
    exact continuousOn_const.div (Real.continuous_cos.comp continuous_snd).continuousOn
      fun p hp ↦ (Real.cos_pos_of_mem_Ioo (hsub hp.2)).ne'
  exact ((hrbar.pow 2).add (continuous_fst.pow 2).continuousOn).sqrt

private lemma hasDerivAt_RBarPolar_sub_self_pow {s : ℝ} (hs : 0 < s) {θ : ℝ}
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) (z : ℝ) (m : ℕ) :
    HasDerivAt (fun w ↦ (RBarPolar s w θ - w) ^ (m + 1))
      (-((m + 1 : ℝ) * ((RBarPolar s z θ - z) ^ (m + 1) / RBarPolar s z θ))) z := by
  have hcos := Real.cos_pos_of_mem_Ioo hθ
  have hR_pos : 0 < RBarPolar s z θ := by
    rw [RBarPolar_def]
    exact div_pos (mul_pos (slantHeightS_pos hs z)
      (deltaFactor_pos (alphaParam_nonneg s z) (alphaParam_lt_one hs z) θ)) hcos
  have hd := ((hasDerivAt_RBarPolar_snd hs hθ z).sub (hasDerivAt_id z)).pow (m + 1)
  refine hd.congr_deriv ?_
  simp only [Pi.sub_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, id_eq]
  field_simp [hR_pos.ne']; ring

private lemma RBarPolar_sub_pow_div_RBarPolar_eq {s z θ : ℝ} (hs : 0 < s) (hz : 0 < z)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) (m : ℕ) :
    (RBarPolar s z θ - z) ^ (m + 1) / RBarPolar s z θ =
      slantHeightS s z ^ m *
        ((secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (m + 1) *
          (Real.cos θ / deltaFactor (alphaParam s z) θ)) := by
  have hS := (slantHeightS_pos hs z).ne'
  have hd := (deltaFactor_pos (alphaParam_nonneg s z) (alphaParam_lt_one hs z) θ).ne'
  have hcos := (Real.cos_pos_of_mem_Ioo hθ).ne'
  have hsub : RBarPolar s z θ - z =
      slantHeightS s z * (secDeltaRatio (alphaParam s z) θ - alphaParam s z) := by
    simpa [abs_of_pos hz] using RBarPolar_sub_abs_eq hs z θ
  rw [hsub, RBarPolar_def, mul_pow, pow_succ]
  field_simp [hS, hd, hcos]

private lemma RBarPolar_pos_on_uIcc {s a b : ℝ} (hs : 0 < s)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2))
    (w θ : ℝ) (hθ : θ ∈ [[a, b]]) : 0 < RBarPolar s w θ := by
  have hsub := uIcc_subset_Ioo_pi_div_two ha hb
  rw [RBarPolar_def]
  exact div_pos (mul_pos (slantHeightS_pos hs w)
    (deltaFactor_pos (alphaParam_nonneg s w) (alphaParam_lt_one hs w) θ))
    (Real.cos_pos_of_mem_Ioo (hsub hθ))

/-- Normal $z$-derivative of $K_{q,0}$ for $z > 0$ (Eq. (17)):
$\frac{\partial K_{q,0}}{\partial z} = -(k S)^q \int_a^b
\left(\frac{\Delta}{\cos\theta} - \alpha\right)^{q+1}
\frac{\cos\theta}{\Delta}\,\mathrm{d}\theta$. -/
theorem hasDerivAt_kernelK0_of_pos {s z a b : ℝ} (hs : 0 < s) (hz : 0 < z)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) (k : ℝ) (q : ℕ) :
    HasDerivAt (fun w ↦ kernelK0 k s w a b q)
      (-(k * slantHeightS s z) ^ q *
        ∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
          (Real.cos θ / deltaFactor (alphaParam s z) θ)) z := by
  have hsub := uIcc_subset_Ioo_pi_div_two ha hb
  have hq : (q + 1 : ℝ) ≠ 0 := by positivity
  have hR_pos := RBarPolar_pos_on_uIcc hs ha hb
  have hR_prod := continuousOn_RBarPolar_prod hs ha hb
  have hF_eq : ∀ w ∈ Metric.ball z (z / 2), kernelK0 k s w a b q =
      ∫ θ in a..b, (k ^ q / (q + 1 : ℝ)) * (RBarPolar s w θ - w) ^ (q + 1) := by
    intro w hw
    have hw_pos : 0 < w := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hw; linarith
    rw [kernelK0]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [innerRadialK0_eq hw_pos.ne', ← RBarPolar_eq_RDist hs w (hsub hθ), abs_of_pos hw_pos]
    ring
  have hd_int := hasDerivAt_intervalIntegral_of_continuousOn (a := a) (b := b) (z₀ := z)
    (δ := z / 2) (by positivity)
    (F := fun w θ ↦ (k ^ q / (q + 1 : ℝ)) * (RBarPolar s w θ - w) ^ (q + 1))
    (F' := fun w θ ↦ -(k ^ q * ((RBarPolar s w θ - w) ^ (q + 1) / RBarPolar s w θ)))
    (fun w _ ↦ by
      have hRw : ContinuousOn (fun θ ↦ RBarPolar s w θ) [[a, b]] :=
        hR_prod.comp (continuous_const.prodMk continuous_id).continuousOn
          fun θ hθ ↦ ⟨mem_univ w, hθ⟩
      exact continuousOn_const.mul ((hRw.sub continuousOn_const).pow (q + 1)))
    (by
      have hRp : ContinuousOn (fun p : ℝ × ℝ ↦ RBarPolar s p.1 p.2)
          (Metric.closedBall z (z / 2 / 2) ×ˢ [[a, b]]) :=
        hR_prod.mono (Set.prod_mono_left (Set.subset_univ _))
      exact (((hRp.sub continuous_fst.continuousOn).pow (q + 1)).div hRp
        fun p hp ↦ (hR_pos p.1 p.2 hp.2).ne').const_mul (k ^ q) |>.neg)
    (fun w _ θ hθ ↦ by
      refine ((hasDerivAt_RBarPolar_sub_self_pow hs (hsub hθ) w q).const_mul
        (k ^ q / (q + 1 : ℝ))).congr_deriv ?_
      field_simp [hq])
  refine (hd_int.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Metric.ball_mem_nhds z (by positivity)) hF_eq)).congr_deriv ?_
  have hcongr : ∫ θ in a..b, -(k ^ q * ((RBarPolar s z θ - z) ^ (q + 1) / RBarPolar s z θ)) =
      -(k * slantHeightS s z) ^ q *
        ∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
          (Real.cos θ / deltaFactor (alphaParam s z) θ) := by
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
    have hi : ∫ θ in a..b, (RBarPolar s z θ - z) ^ (q + 1) / RBarPolar s z θ =
        ∫ θ in a..b, slantHeightS s z ^ q *
          ((secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
            (Real.cos θ / deltaFactor (alphaParam s z) θ)) :=
      intervalIntegral.integral_congr fun θ hθ ↦
        RBarPolar_sub_pow_div_RBarPolar_eq hs hz (hsub hθ) q
    rw [hi, intervalIntegral.integral_const_mul, mul_pow]
    ring
  exact hcongr

/-- Normal $z$-derivative of $K_{q,0}$ for $z < 0$ (Eq. (17)). -/
theorem hasDerivAt_kernelK0_of_neg {s z a b : ℝ} (hs : 0 < s) (hz : z < 0)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) (k : ℝ) (q : ℕ) :
    HasDerivAt (fun w ↦ kernelK0 k s w a b q)
      ((k * slantHeightS s z) ^ q *
        ∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
          (Real.cos θ / deltaFactor (alphaParam s z) θ)) z := by
  have hd := (hasDerivAt_kernelK0_of_pos hs (neg_pos.mpr hz) ha hb k q).comp z (hasDerivAt_neg z)
  have hfun : (fun w ↦ kernelK0 k s (-w) a b q) = fun w ↦ kernelK0 k s w a b q := by
    ext w; exact kernelK0_neg_z k s w a b q
  change HasDerivAt (fun w ↦ kernelK0 k s (-w) a b q) _ z at hd
  rw [hfun] at hd
  convert hd using 1
  simp only [slantHeightS_def, alphaParam_def, neg_sq, abs_neg]
  ring

/-- Burton–Miller hypersingular second $z$-derivative $\partial^2 K_{q,0}/\partial z^2$ for
$z > 0$ (Eq. (20)):
$\frac{\partial^2 K_{q,0}}{\partial z^2} = \frac{(k S)^q}{S} \left[
\alpha \int_a^b \left(\frac{\Delta}{\cos\theta} - \alpha\right)^{q+1}
\frac{\cos^3\theta}{\Delta^3}\,\mathrm{d}\theta +
(q + 1) \int_a^b \left(\frac{\Delta}{\cos\theta} - \alpha\right)^{q+1}
\frac{\cos^2\theta}{\Delta^2}\,\mathrm{d}\theta \right]$. -/
theorem hasDerivAt_deriv_kernelK0_of_pos {s z a b : ℝ} (hs : 0 < s) (hz : 0 < z)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) (k : ℝ) (q : ℕ) :
    HasDerivAt (fun w ↦ deriv (fun u ↦ kernelK0 k s u a b q) w)
      (((k * slantHeightS s z) ^ q / slantHeightS s z) *
        (alphaParam s z *
            (∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
              (Real.cos θ / deltaFactor (alphaParam s z) θ) ^ 3) +
          (q + 1 : ℝ) *
            (∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
              (Real.cos θ / deltaFactor (alphaParam s z) θ) ^ 2))) z := by
  have hsub := uIcc_subset_Ioo_pi_div_two ha hb
  have hR_pos := RBarPolar_pos_on_uIcc hs ha hb
  have hR_prod := continuousOn_RBarPolar_prod hs ha hb
  have hderiv_eq : ∀ w ∈ Metric.ball z (z / 2),
      deriv (fun u ↦ kernelK0 k s u a b q) w =
        ∫ θ in a..b, -(k ^ q * ((RBarPolar s w θ - w) ^ (q + 1) / RBarPolar s w θ)) := by
    intro w hw
    have hw_pos : 0 < w := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hw; linarith
    rw [(hasDerivAt_kernelK0_of_pos hs hw_pos ha hb k q).deriv,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [RBarPolar_sub_pow_div_RBarPolar_eq hs hw_pos (hsub hθ) q, mul_pow]
    ring
  have hd_int := hasDerivAt_intervalIntegral_of_continuousOn (a := a) (b := b) (z₀ := z)
    (δ := z / 2) (by positivity)
    (F := fun w θ ↦ -(k ^ q * ((RBarPolar s w θ - w) ^ (q + 1) / RBarPolar s w θ)))
    (F' := fun w θ ↦ k ^ q *
      (w * ((RBarPolar s w θ - w) ^ (q + 1) / RBarPolar s w θ ^ 3) +
        (q + 1 : ℝ) * ((RBarPolar s w θ - w) ^ (q + 1) / RBarPolar s w θ ^ 2)))
    (fun w _ ↦ by
      have hRw : ContinuousOn (fun θ ↦ RBarPolar s w θ) [[a, b]] :=
        hR_prod.comp (continuous_const.prodMk continuous_id).continuousOn
          fun θ hθ ↦ ⟨mem_univ w, hθ⟩
      exact (((hRw.sub continuousOn_const).pow (q + 1)).div hRw
        fun θ hθ ↦ (hR_pos w θ hθ).ne').const_mul (k ^ q) |>.neg)
    (by
      have hRp : ContinuousOn (fun p : ℝ × ℝ ↦ RBarPolar s p.1 p.2)
          (Metric.closedBall z (z / 2 / 2) ×ˢ [[a, b]]) :=
        hR_prod.mono (Set.prod_mono_left (Set.subset_univ _))
      have hnum : ContinuousOn (fun p : ℝ × ℝ ↦ (RBarPolar s p.1 p.2 - p.1) ^ (q + 1))
          (Metric.closedBall z (z / 2 / 2) ×ˢ [[a, b]]) :=
        (hRp.sub continuous_fst.continuousOn).pow (q + 1)
      have ht1 : ContinuousOn
          (fun p : ℝ × ℝ ↦ p.1 * ((RBarPolar s p.1 p.2 - p.1) ^ (q + 1) /
            RBarPolar s p.1 p.2 ^ 3))
          (Metric.closedBall z (z / 2 / 2) ×ˢ [[a, b]]) :=
        continuous_fst.continuousOn.mul
          (hnum.div (hRp.pow 3) fun p hp ↦ pow_ne_zero 3 (hR_pos p.1 p.2 hp.2).ne')
      have ht2 : ContinuousOn
          (fun p : ℝ × ℝ ↦ (q + 1 : ℝ) * ((RBarPolar s p.1 p.2 - p.1) ^ (q + 1) /
            RBarPolar s p.1 p.2 ^ 2))
          (Metric.closedBall z (z / 2 / 2) ×ˢ [[a, b]]) :=
        continuousOn_const.mul
          (hnum.div (hRp.pow 2) fun p hp ↦ pow_ne_zero 2 (hR_pos p.1 p.2 hp.2).ne')
      exact (ht1.add ht2).const_mul (k ^ q))
    (fun w _ θ hθ ↦ by
      have hRp := hR_pos w θ hθ
      have hd1 := hasDerivAt_RBarPolar_sub_self_pow hs (hsub hθ) w q
      have hd2 := hasDerivAt_RBarPolar_snd hs (hsub hθ) w
      refine ((hd1.div hd2 hRp.ne').const_mul (k ^ q)).neg.congr_deriv ?_
      field_simp [hRp.ne']; ring)
  refine (hd_int.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Metric.ball_mem_nhds z (by positivity)) hderiv_eq)).congr_deriv ?_
  have hS := (slantHeightS_pos hs z).ne'
  have hd_pos := fun θ (hθ : θ ∈ [[a, b]]) ↦
    (deltaFactor_pos (alphaParam_nonneg s z) (alphaParam_lt_one hs z) θ).ne'
  have hcos_ne := fun θ (hθ : θ ∈ [[a, b]]) ↦ (Real.cos_pos_of_mem_Ioo (hsub hθ)).ne'
  have hint_a : IntervalIntegrable
      (fun θ ↦ (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
        (Real.cos θ / deltaFactor (alphaParam s z) θ) ^ 3) volume a b :=
    (((continuousOn_secDeltaRatio_sub_alpha ha hb).pow (q + 1)).mul
      ((Real.continuous_cos.continuousOn.div (continuous_deltaFactor _).continuousOn
        fun θ hθ ↦ hd_pos θ hθ).pow 3)).intervalIntegrable
  have hint_b : IntervalIntegrable
      (fun θ ↦ (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
        (Real.cos θ / deltaFactor (alphaParam s z) θ) ^ 2) volume a b :=
    (((continuousOn_secDeltaRatio_sub_alpha ha hb).pow (q + 1)).mul
      ((Real.continuous_cos.continuousOn.div (continuous_deltaFactor _).continuousOn
        fun θ hθ ↦ hd_pos θ hθ).pow 2)).intervalIntegrable
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hint_a.const_mul _) (hint_b.const_mul _),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  have hsub_z : RBarPolar s z θ - z =
      slantHeightS s z * (secDeltaRatio (alphaParam s z) θ - alphaParam s z) := by
    simpa [abs_of_pos hz] using RBarPolar_sub_abs_eq hs z θ
  rw [hsub_z, RBarPolar_def, alphaParam_def, abs_of_pos hz, mul_pow,
    mul_pow k (slantHeightS s z), pow_succ]
  field_simp [hS, hd_pos θ hθ, hcos_ne θ hθ]

/-- Burton–Miller hypersingular second $z$-derivative $\partial^2 K_{q,0}/\partial z^2$ for
$z < 0$ (Eq. (20)). -/
theorem hasDerivAt_deriv_kernelK0_of_neg {s z a b : ℝ} (hs : 0 < s) (hz : z < 0)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) (k : ℝ) (q : ℕ) :
    HasDerivAt (fun w ↦ deriv (fun u ↦ kernelK0 k s u a b q) w)
      (((k * slantHeightS s z) ^ q / slantHeightS s z) *
        (alphaParam s z *
            (∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
              (Real.cos θ / deltaFactor (alphaParam s z) θ) ^ 3) +
          (q + 1 : ℝ) *
            (∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
              (Real.cos θ / deltaFactor (alphaParam s z) θ) ^ 2))) z := by
  have hd := ((hasDerivAt_deriv_kernelK0_of_pos hs (neg_pos.mpr hz) ha hb k q).comp z
    (hasDerivAt_neg z)).neg
  have hfun : (fun w ↦ -deriv (fun u ↦ kernelK0 k s u a b q) (-w)) =
      fun w ↦ deriv (fun u ↦ kernelK0 k s u a b q) w := by
    ext w
    have hcomp : deriv (fun u ↦ kernelK0 k s (-u) a b q) w =
        -deriv (fun u ↦ kernelK0 k s u a b q) (-w) :=
      deriv_comp_neg (fun u ↦ kernelK0 k s u a b q) w
    have hev : (fun u ↦ kernelK0 k s (-u) a b q) = fun u ↦ kernelK0 k s u a b q := by
      ext u; exact kernelK0_neg_z k s u a b q
    rw [← hcomp, hev]
  change HasDerivAt (fun w ↦ -deriv (fun u ↦ kernelK0 k s u a b q) (-w)) _ z at hd
  rw [hfun] at hd
  convert hd using 1
  simp only [slantHeightS_def, alphaParam_def, neg_sq, abs_neg]
  ring

private lemma hasDerivAt_angPow_of_pos {s z a b : ℝ} (hs : 0 < s) (hz : 0 < z)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) (q : ℕ) :
    HasDerivAt
      (fun w ↦ slantHeightS s w ^ (q + 1) *
        ∫ θ in a..b, (secDeltaRatio (alphaParam s w) θ - alphaParam s w) ^ (q + 1))
      (-((q + 1 : ℝ) * slantHeightS s z ^ q *
        ∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
          (Real.cos θ / deltaFactor (alphaParam s z) θ))) z := by
  have hsub := uIcc_subset_Ioo_pi_div_two ha hb
  have hR_pos := RBarPolar_pos_on_uIcc hs ha hb
  have hR_prod := continuousOn_RBarPolar_prod hs ha hb
  have hF_eq : ∀ w ∈ Metric.ball z (z / 2),
      slantHeightS s w ^ (q + 1) *
        (∫ θ in a..b, (secDeltaRatio (alphaParam s w) θ - alphaParam s w) ^ (q + 1)) =
      ∫ θ in a..b, (RBarPolar s w θ - w) ^ (q + 1) := by
    intro w hw
    have hw_pos : 0 < w := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hw; linarith
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hsub_w : RBarPolar s w θ - w =
        slantHeightS s w * (secDeltaRatio (alphaParam s w) θ - alphaParam s w) := by
      simpa [abs_of_pos hw_pos] using RBarPolar_sub_abs_eq hs w θ
    rw [hsub_w, mul_pow]
  have hd_int := hasDerivAt_intervalIntegral_of_continuousOn (a := a) (b := b) (z₀ := z)
    (δ := z / 2) (by positivity)
    (F := fun w θ ↦ (RBarPolar s w θ - w) ^ (q + 1))
    (F' := fun w θ ↦ -((q + 1 : ℝ) * ((RBarPolar s w θ - w) ^ (q + 1) / RBarPolar s w θ)))
    (fun w _ ↦ by
      have hRw : ContinuousOn (fun θ ↦ RBarPolar s w θ) [[a, b]] :=
        hR_prod.comp (continuous_const.prodMk continuous_id).continuousOn
          fun θ hθ ↦ ⟨mem_univ w, hθ⟩
      exact (hRw.sub continuousOn_const).pow (q + 1))
    (by
      have hRp : ContinuousOn (fun p : ℝ × ℝ ↦ RBarPolar s p.1 p.2)
          (Metric.closedBall z (z / 2 / 2) ×ˢ [[a, b]]) :=
        hR_prod.mono (Set.prod_mono_left (Set.subset_univ _))
      exact (((hRp.sub continuous_fst.continuousOn).pow (q + 1)).div hRp
        fun p hp ↦ (hR_pos p.1 p.2 hp.2).ne').const_mul (q + 1 : ℝ) |>.neg)
    (fun w _ θ hθ ↦ hasDerivAt_RBarPolar_sub_self_pow hs (hsub hθ) w q)
  refine (hd_int.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Metric.ball_mem_nhds z (by positivity)) hF_eq)).congr_deriv ?_
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
  have hi : ∫ θ in a..b, (RBarPolar s z θ - z) ^ (q + 1) / RBarPolar s z θ =
      ∫ θ in a..b, slantHeightS s z ^ q *
        ((secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
          (Real.cos θ / deltaFactor (alphaParam s z) θ)) :=
    intervalIntegral.integral_congr fun θ hθ ↦ RBarPolar_sub_pow_div_RBarPolar_eq hs hz (hsub hθ) q
  rw [hi, intervalIntegral.integral_const_mul]
  ring

private lemma hasDerivAt_angPowTan_of_pos {s z a b : ℝ} (hs : 0 < s) (hz : 0 < z)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) (q : ℕ) :
    HasDerivAt
      (fun w ↦ slantHeightS s w ^ (q + 1) *
        ∫ θ in a..b, (secDeltaRatio (alphaParam s w) θ - alphaParam s w) ^ (q + 1) *
          (Real.sin θ / Real.cos θ))
      (-((q + 1 : ℝ) * slantHeightS s z ^ q *
        ∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
          (Real.sin θ / deltaFactor (alphaParam s z) θ))) z := by
  have hsub := uIcc_subset_Ioo_pi_div_two ha hb
  have hR_pos := RBarPolar_pos_on_uIcc hs ha hb
  have htan_cont : ContinuousOn (fun θ ↦ Real.sin θ / Real.cos θ) [[a, b]] :=
    Real.continuous_sin.continuousOn.div Real.continuous_cos.continuousOn fun θ hθ ↦
      (Real.cos_pos_of_mem_Ioo (hsub hθ)).ne'
  have hR_prod := continuousOn_RBarPolar_prod hs ha hb
  have hF_eq : ∀ w ∈ Metric.ball z (z / 2),
      slantHeightS s w ^ (q + 1) *
        (∫ θ in a..b, (secDeltaRatio (alphaParam s w) θ - alphaParam s w) ^ (q + 1) *
          (Real.sin θ / Real.cos θ)) =
      ∫ θ in a..b, (RBarPolar s w θ - w) ^ (q + 1) * (Real.sin θ / Real.cos θ) := by
    intro w hw
    have hw_pos : 0 < w := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hw; linarith
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hsub_w : RBarPolar s w θ - w =
        slantHeightS s w * (secDeltaRatio (alphaParam s w) θ - alphaParam s w) := by
      simpa [abs_of_pos hw_pos] using RBarPolar_sub_abs_eq hs w θ
    rw [hsub_w, mul_pow]; ring
  have hd_int := hasDerivAt_intervalIntegral_of_continuousOn (a := a) (b := b) (z₀ := z)
    (δ := z / 2) (by positivity)
    (F := fun w θ ↦ (RBarPolar s w θ - w) ^ (q + 1) * (Real.sin θ / Real.cos θ))
    (F' := fun w θ ↦ -((q + 1 : ℝ) * ((RBarPolar s w θ - w) ^ (q + 1) / RBarPolar s w θ)) *
      (Real.sin θ / Real.cos θ))
    (fun w _ ↦ by
      have hRw : ContinuousOn (fun θ ↦ RBarPolar s w θ) [[a, b]] :=
        hR_prod.comp (continuous_const.prodMk continuous_id).continuousOn
          fun θ hθ ↦ ⟨mem_univ w, hθ⟩
      exact ((hRw.sub continuousOn_const).pow (q + 1)).mul htan_cont)
    (by
      have hRp : ContinuousOn (fun p : ℝ × ℝ ↦ RBarPolar s p.1 p.2)
          (Metric.closedBall z (z / 2 / 2) ×ˢ [[a, b]]) :=
        hR_prod.mono (Set.prod_mono_left (Set.subset_univ _))
      have htan2 : ContinuousOn (fun p : ℝ × ℝ ↦ Real.sin p.2 / Real.cos p.2)
          (Metric.closedBall z (z / 2 / 2) ×ˢ [[a, b]]) :=
        htan_cont.comp continuous_snd.continuousOn fun p hp ↦ hp.2
      exact ((((hRp.sub continuous_fst.continuousOn).pow (q + 1)).div hRp
        fun p hp ↦ (hR_pos p.1 p.2 hp.2).ne').const_mul (q + 1 : ℝ) |>.neg).mul htan2)
    (fun w _ θ hθ ↦
      (hasDerivAt_RBarPolar_sub_self_pow hs (hsub hθ) w q).mul_const (Real.sin θ / Real.cos θ))
  refine (hd_int.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Metric.ball_mem_nhds z (by positivity)) hF_eq)).congr_deriv ?_
  have hi : ∫ θ in a..b, -((q + 1 : ℝ) * ((RBarPolar s z θ - z) ^ (q + 1) / RBarPolar s z θ)) *
      (Real.sin θ / Real.cos θ) =
      ∫ θ in a..b, -((q + 1 : ℝ) * slantHeightS s z ^ q) *
        ((secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
          (Real.sin θ / deltaFactor (alphaParam s z) θ)) := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    have hcos := (Real.cos_pos_of_mem_Ioo (hsub hθ)).ne'
    rw [RBarPolar_sub_pow_div_RBarPolar_eq hs hz (hsub hθ) q]
    field_simp [hcos]
  rw [hi, intervalIntegral.integral_const_mul]
  ring

private lemma differentiableAt_abs_ne {z : ℝ} (hz : z ≠ 0) :
    DifferentiableAt ℝ (fun w : ℝ ↦ |w|) z := by
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · exact (differentiableAt_id.neg).congr_of_eventuallyEq
      (by filter_upwards [gt_mem_nhds hneg] with w hw; exact abs_of_neg hw)
  · exact differentiableAt_id.congr_of_eventuallyEq
      (by filter_upwards [lt_mem_nhds hpos] with w hw; exact abs_of_pos hw)

private lemma deriv_neg_of_even {f : ℝ → ℝ} (heven : ∀ w, f (-w) = f w) (z : ℝ) :
    deriv f (-z) = -deriv f z := by
  have hcomp := deriv_comp_neg f z
  have hev : (fun w ↦ f (-w)) = f := funext heven
  rw [hev] at hcomp; linarith

/-- Differentiability of $z \mapsto I_{q,c}(z)$ for $z \neq 0$, $s > 0$, and
$a, b \in (-\pi/2, \pi/2)$. -/
theorem differentiableAt_angularICos {s z a b : ℝ} (hs : 0 < s) (hz : z ≠ 0)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) (k : ℝ) (q : ℕ) :
    DifferentiableAt ℝ (fun w ↦ angularICos k s w a b q) z := by
  induction q generalizing z with
  | zero =>
    have hev : (fun w ↦ angularICos k s w a b 0) =ᶠ[𝓝 z] fun w ↦ baseICos s w a b := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      exact angularICos_zero_eq hs hw ha hb k
    have hdiff0 : DifferentiableAt ℝ (fun w ↦ baseICos s w a b) z := by
      rcases lt_or_gt_of_ne hz with hneg | hpos
      · exact (hasDerivAt_baseICos_of_neg hs hneg ha hb).differentiableAt
      · exact (hasDerivAt_baseICos_of_pos hs hpos ha hb).differentiableAt
    exact hdiff0.congr_of_eventuallyEq hev
  | succ q ih =>
    have hev : (fun w ↦ angularICos k s w a b (q + 1)) =ᶠ[𝓝 z] fun w ↦
        (s * k ^ (q + 1) / (2 * (q + 2 : ℝ))) *
          (slantHeightS s w ^ (q + 1) *
            ∫ θ in a..b, (secDeltaRatio (alphaParam s w) θ - alphaParam s w) ^ (q + 1)) -
        (k * ((2 * (q : ℝ) + 3) / (q + 2 : ℝ))) * (|w| * angularICos k s w a b q) := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      rw [angularICos_succ_eq hs hw ha hb k q, mul_pow]
      set I := ∫ θ in a..b, (secDeltaRatio (alphaParam s w) θ - alphaParam s w) ^ (q + 1)
      ring
    have hdiff_pow : DifferentiableAt ℝ
        (fun w ↦ slantHeightS s w ^ (q + 1) *
          ∫ θ in a..b, (secDeltaRatio (alphaParam s w) θ - alphaParam s w) ^ (q + 1)) z := by
      rcases lt_or_gt_of_ne hz with hneg | hpos
      · have hd := ((hasDerivAt_angPow_of_pos hs (neg_pos.mpr hneg) ha hb q).comp z
          (hasDerivAt_neg z)).differentiableAt
        exact hd.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun w ↦ by simp [slantHeightS_def, alphaParam_def])
      · exact (hasDerivAt_angPow_of_pos hs hpos ha hb q).differentiableAt
    exact ((hdiff_pow.const_mul _).sub
      (((differentiableAt_abs_ne hz).mul (ih hz)).const_mul _)).congr_of_eventuallyEq hev

/-- Differentiability of $z \mapsto I_{q,s}(z)$ for $z \neq 0$, $s > 0$, and
$a, b \in (-\pi/2, \pi/2)$. -/
theorem differentiableAt_angularISin {s z a b : ℝ} (hs : 0 < s) (hz : z ≠ 0)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) (k : ℝ) (q : ℕ) :
    DifferentiableAt ℝ (fun w ↦ angularISin k s w a b q) z := by
  induction q generalizing z with
  | zero =>
    have hev : (fun w ↦ angularISin k s w a b 0) =ᶠ[𝓝 z] fun w ↦ baseISin s w a b := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      exact angularISin_zero_eq hs hw ha hb k
    have hdiff0 : DifferentiableAt ℝ (fun w ↦ baseISin s w a b) z := by
      rcases lt_or_gt_of_ne hz with hneg | hpos
      · exact (hasDerivAt_baseISin_of_neg hs hneg ha hb).differentiableAt
      · exact (hasDerivAt_baseISin_of_pos hs hpos ha hb).differentiableAt
    exact hdiff0.congr_of_eventuallyEq hev
  | succ q ih =>
    have hev : (fun w ↦ angularISin k s w a b (q + 1)) =ᶠ[𝓝 z] fun w ↦
        (s * k ^ (q + 1) / (2 * (q + 2 : ℝ))) *
          (slantHeightS s w ^ (q + 1) *
            ∫ θ in a..b, (secDeltaRatio (alphaParam s w) θ - alphaParam s w) ^ (q + 1) *
              (Real.sin θ / Real.cos θ)) -
        (k * ((2 * (q : ℝ) + 3) / (q + 2 : ℝ))) * (|w| * angularISin k s w a b q) := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      rw [angularISin_succ_eq hs hw ha hb k q, mul_pow]
      set I := ∫ θ in a..b, (secDeltaRatio (alphaParam s w) θ - alphaParam s w) ^ (q + 1) *
        (Real.sin θ / Real.cos θ)
      ring
    have hdiff_pow : DifferentiableAt ℝ
        (fun w ↦ slantHeightS s w ^ (q + 1) *
          ∫ θ in a..b, (secDeltaRatio (alphaParam s w) θ - alphaParam s w) ^ (q + 1) *
            (Real.sin θ / Real.cos θ)) z := by
      rcases lt_or_gt_of_ne hz with hneg | hpos
      · have hd := ((hasDerivAt_angPowTan_of_pos hs (neg_pos.mpr hneg) ha hb q).comp z
          (hasDerivAt_neg z)).differentiableAt
        exact hd.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun w ↦ by simp [slantHeightS_def, alphaParam_def])
      · exact (hasDerivAt_angPowTan_of_pos hs hpos ha hb q).differentiableAt
    exact ((hdiff_pow.const_mul _).sub
      (((differentiableAt_abs_ne hz).mul (ih hz)).const_mul _)).congr_of_eventuallyEq hev

/-- Normal $z$-derivative recursion $\partial I_{q+1,c}/\partial z$ for $z > 0$ (line 1246):
$\frac{\partial I_{q+1,c}}{\partial z} =
-\frac{s}{2S}(kS)^{q+1}\frac{q+1}{q+2} \int_a^b
\left(\frac{\Delta}{\cos\theta} - \alpha\right)^{q+1}\frac{\cos\theta}{\Delta}\,\mathrm{d}\theta -
\frac{2q+3}{q+2} k I_{q,c} - k z \frac{2q+3}{q+2} \frac{\partial I_{q,c}}{\partial z}$. -/
theorem hasDerivAt_angularICos_succ_of_pos {s z a b : ℝ} (hs : 0 < s) (hz : 0 < z)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) (k : ℝ) (q : ℕ) :
    HasDerivAt (fun w ↦ angularICos k s w a b (q + 1))
      (-(s / (2 * slantHeightS s z)) * (k * slantHeightS s z) ^ (q + 1) *
          ((q + 1 : ℝ) / (q + 2 : ℝ)) *
          (∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
            (Real.cos θ / deltaFactor (alphaParam s z) θ)) -
        ((2 * (q : ℝ) + 3) / (q + 2 : ℝ)) * k * angularICos k s z a b q -
        k * z * ((2 * (q : ℝ) + 3) / (q + 2 : ℝ)) *
          deriv (fun w ↦ angularICos k s w a b q) z) z := by
  have hev : (fun w ↦ angularICos k s w a b (q + 1)) =ᶠ[𝓝 z] fun w ↦
      (s * k ^ (q + 1) / (2 * (q + 2 : ℝ))) *
        (slantHeightS s w ^ (q + 1) *
          ∫ θ in a..b, (secDeltaRatio (alphaParam s w) θ - alphaParam s w) ^ (q + 1)) -
      (k * ((2 * (q : ℝ) + 3) / (q + 2 : ℝ))) * (w * angularICos k s w a b q) := by
    filter_upwards [lt_mem_nhds hz] with w hw
    rw [angularICos_succ_eq hs hw.ne' ha hb k q, abs_of_pos hw, mul_pow]
    set I := ∫ θ in a..b, (secDeltaRatio (alphaParam s w) θ - alphaParam s w) ^ (q + 1)
    ring
  have hd1 := (hasDerivAt_angPow_of_pos hs hz ha hb q).const_mul
    (s * k ^ (q + 1) / (2 * (q + 2 : ℝ)))
  have hd2 := ((hasDerivAt_id z).mul
    (differentiableAt_angularICos hs hz.ne' ha hb k q).hasDerivAt).const_mul
    (k * ((2 * (q : ℝ) + 3) / (q + 2 : ℝ)))
  refine ((hd1.sub hd2).congr_of_eventuallyEq hev).congr_deriv ?_
  have hS := (slantHeightS_pos hs z).ne'
  dsimp only [Pi.mul_apply, id_eq]
  set I := ∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
    (Real.cos θ / deltaFactor (alphaParam s z) θ)
  rw [mul_pow]; field_simp [hS]; ring

/-- Normal $z$-derivative recursion $\partial I_{q+1,c}/\partial z$ for $z < 0$ (line 1246). -/
theorem hasDerivAt_angularICos_succ_of_neg {s z a b : ℝ} (hs : 0 < s) (hz : z < 0)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) (k : ℝ) (q : ℕ) :
    HasDerivAt (fun w ↦ angularICos k s w a b (q + 1))
      ((s / (2 * slantHeightS s z)) * (k * slantHeightS s z) ^ (q + 1) *
          ((q + 1 : ℝ) / (q + 2 : ℝ)) *
          (∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
            (Real.cos θ / deltaFactor (alphaParam s z) θ)) +
        ((2 * (q : ℝ) + 3) / (q + 2 : ℝ)) * k * angularICos k s z a b q -
        k * |z| * ((2 * (q : ℝ) + 3) / (q + 2 : ℝ)) *
          deriv (fun w ↦ angularICos k s w a b q) z) z := by
  have hd := (hasDerivAt_angularICos_succ_of_pos hs (neg_pos.mpr hz) ha hb k q).comp z
    (hasDerivAt_neg z)
  have hfun : (fun w ↦ angularICos k s (-w) a b (q + 1)) =
      fun w ↦ angularICos k s w a b (q + 1) := funext fun w ↦ angularICos_neg_z k s w a b (q + 1)
  change HasDerivAt (fun w ↦ angularICos k s (-w) a b (q + 1)) _ z at hd
  rw [hfun] at hd
  convert hd using 1
  rw [deriv_neg_of_even (fun w ↦ angularICos_neg_z k s w a b q) z, abs_of_neg hz]
  simp only [slantHeightS_def, alphaParam_def, angularICos_neg_z, neg_sq, abs_neg]; ring

/-- Normal $z$-derivative recursion $\partial I_{q+1,s}/\partial z$ for $z > 0$ (line 1275):
$\frac{\partial I_{q+1,s}}{\partial z} =
-\frac{s}{2S}(kS)^{q+1}\frac{q+1}{q+2} \int_a^b
\left(\frac{\Delta}{\cos\theta} - \alpha\right)^{q+1}\frac{\sin\theta}{\Delta}\,\mathrm{d}\theta -
\frac{2q+3}{q+2} k I_{q,s} - k z \frac{2q+3}{q+2} \frac{\partial I_{q,s}}{\partial z}$. -/
theorem hasDerivAt_angularISin_succ_of_pos {s z a b : ℝ} (hs : 0 < s) (hz : 0 < z)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) (k : ℝ) (q : ℕ) :
    HasDerivAt (fun w ↦ angularISin k s w a b (q + 1))
      (-(s / (2 * slantHeightS s z)) * (k * slantHeightS s z) ^ (q + 1) *
          ((q + 1 : ℝ) / (q + 2 : ℝ)) *
          (∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
            (Real.sin θ / deltaFactor (alphaParam s z) θ)) -
        ((2 * (q : ℝ) + 3) / (q + 2 : ℝ)) * k * angularISin k s z a b q -
        k * z * ((2 * (q : ℝ) + 3) / (q + 2 : ℝ)) *
          deriv (fun w ↦ angularISin k s w a b q) z) z := by
  have hev : (fun w ↦ angularISin k s w a b (q + 1)) =ᶠ[𝓝 z] fun w ↦
      (s * k ^ (q + 1) / (2 * (q + 2 : ℝ))) *
        (slantHeightS s w ^ (q + 1) *
          ∫ θ in a..b, (secDeltaRatio (alphaParam s w) θ - alphaParam s w) ^ (q + 1) *
            (Real.sin θ / Real.cos θ)) -
      (k * ((2 * (q : ℝ) + 3) / (q + 2 : ℝ))) * (w * angularISin k s w a b q) := by
    filter_upwards [lt_mem_nhds hz] with w hw
    rw [angularISin_succ_eq hs hw.ne' ha hb k q, abs_of_pos hw, mul_pow]
    set I := ∫ θ in a..b, (secDeltaRatio (alphaParam s w) θ - alphaParam s w) ^ (q + 1) *
      (Real.sin θ / Real.cos θ)
    ring
  have hd1 := (hasDerivAt_angPowTan_of_pos hs hz ha hb q).const_mul
    (s * k ^ (q + 1) / (2 * (q + 2 : ℝ)))
  have hd2 := ((hasDerivAt_id z).mul
    (differentiableAt_angularISin hs hz.ne' ha hb k q).hasDerivAt).const_mul
    (k * ((2 * (q : ℝ) + 3) / (q + 2 : ℝ)))
  refine ((hd1.sub hd2).congr_of_eventuallyEq hev).congr_deriv ?_
  have hS := (slantHeightS_pos hs z).ne'
  dsimp only [Pi.mul_apply, id_eq]
  set I := ∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
    (Real.sin θ / deltaFactor (alphaParam s z) θ)
  rw [mul_pow]; field_simp [hS]; ring

/-- Normal $z$-derivative recursion $\partial I_{q+1,s}/\partial z$ for $z < 0$ (line 1275). -/
theorem hasDerivAt_angularISin_succ_of_neg {s z a b : ℝ} (hs : 0 < s) (hz : z < 0)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) (k : ℝ) (q : ℕ) :
    HasDerivAt (fun w ↦ angularISin k s w a b (q + 1))
      ((s / (2 * slantHeightS s z)) * (k * slantHeightS s z) ^ (q + 1) *
          ((q + 1 : ℝ) / (q + 2 : ℝ)) *
          (∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
            (Real.sin θ / deltaFactor (alphaParam s z) θ)) +
        ((2 * (q : ℝ) + 3) / (q + 2 : ℝ)) * k * angularISin k s z a b q -
        k * |z| * ((2 * (q : ℝ) + 3) / (q + 2 : ℝ)) *
          deriv (fun w ↦ angularISin k s w a b q) z) z := by
  have hd := (hasDerivAt_angularISin_succ_of_pos hs (neg_pos.mpr hz) ha hb k q).comp z
    (hasDerivAt_neg z)
  have hfun : (fun w ↦ angularISin k s (-w) a b (q + 1)) =
      fun w ↦ angularISin k s w a b (q + 1) := funext fun w ↦ angularISin_neg_z k s w a b (q + 1)
  change HasDerivAt (fun w ↦ angularISin k s (-w) a b (q + 1)) _ z at hd
  rw [hfun] at hd
  convert hd using 1
  rw [deriv_neg_of_even (fun w ↦ angularISin_neg_z k s w a b q) z, abs_of_neg hz]
  simp only [slantHeightS_def, alphaParam_def, angularISin_neg_z, neg_sq, abs_neg]; ring

/-- Normal $z$-derivative of $K_{q,x}$ for $z > 0$ (Eq. (18)):
$\frac{\partial K_{q,x}}{\partial z} =
-s (kS)^q \frac{q+1}{q+2} \int_a^b
\left(\frac{\Delta}{\cos\theta} - \alpha\right)^{q+1}\frac{\cos\theta}{\Delta}\,\mathrm{d}\theta +
\frac{2}{q+2} I_{q,c} + \frac{2 z}{q+2} \frac{\partial I_{q,c}}{\partial z}$. -/
theorem hasDerivAt_kernelKx_of_pos {s z a b : ℝ} (hs : 0 < s) (hz : 0 < z)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) (k : ℝ) (q : ℕ) :
    HasDerivAt (fun w ↦ kernelKx k s w a b q)
      (-(s * (k * slantHeightS s z) ^ q * ((q + 1 : ℝ) / (q + 2 : ℝ))) *
          (∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
            (Real.cos θ / deltaFactor (alphaParam s z) θ)) +
        (2 / (q + 2 : ℝ)) * angularICos k s z a b q +
        (2 * z / (q + 2 : ℝ)) * deriv (fun w ↦ angularICos k s w a b q) z) z := by
  have hev : (fun w ↦ kernelKx k s w a b q) =ᶠ[𝓝 z] fun w ↦
      (s * k ^ q / (q + 2 : ℝ)) *
        (slantHeightS s w ^ (q + 1) *
          ∫ θ in a..b, (secDeltaRatio (alphaParam s w) θ - alphaParam s w) ^ (q + 1)) +
      (2 / (q + 2 : ℝ)) * (w * angularICos k s w a b q) := by
    filter_upwards [lt_mem_nhds hz] with w hw
    rw [kernelKx_eq hs hw.ne' ha hb k q, abs_of_pos hw, mul_pow]
    set I := ∫ θ in a..b, (secDeltaRatio (alphaParam s w) θ - alphaParam s w) ^ (q + 1)
    ring
  have hd1 := (hasDerivAt_angPow_of_pos hs hz ha hb q).const_mul (s * k ^ q / (q + 2 : ℝ))
  have hd2 := ((hasDerivAt_id z).mul
    (differentiableAt_angularICos hs hz.ne' ha hb k q).hasDerivAt).const_mul (2 / (q + 2 : ℝ))
  refine ((hd1.add hd2).congr_of_eventuallyEq hev).congr_deriv ?_
  dsimp only [Pi.mul_apply, id_eq]
  set I := ∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
    (Real.cos θ / deltaFactor (alphaParam s z) θ)
  rw [mul_pow]; ring

/-- Normal $z$-derivative of $K_{q,x}$ for $z < 0$ (Eq. (18)). -/
theorem hasDerivAt_kernelKx_of_neg {s z a b : ℝ} (hs : 0 < s) (hz : z < 0)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) (k : ℝ) (q : ℕ) :
    HasDerivAt (fun w ↦ kernelKx k s w a b q)
      ((s * (k * slantHeightS s z) ^ q * ((q + 1 : ℝ) / (q + 2 : ℝ))) *
          (∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
            (Real.cos θ / deltaFactor (alphaParam s z) θ)) -
        (2 / (q + 2 : ℝ)) * angularICos k s z a b q +
        (2 * |z| / (q + 2 : ℝ)) * deriv (fun w ↦ angularICos k s w a b q) z) z := by
  have hd := (hasDerivAt_kernelKx_of_pos hs (neg_pos.mpr hz) ha hb k q).comp z (hasDerivAt_neg z)
  have hfun : (fun w ↦ kernelKx k s (-w) a b q) = fun w ↦ kernelKx k s w a b q :=
    funext fun w ↦ kernelKx_neg_z k s w a b q
  change HasDerivAt (fun w ↦ kernelKx k s (-w) a b q) _ z at hd
  rw [hfun] at hd
  convert hd using 1
  rw [deriv_neg_of_even (fun w ↦ angularICos_neg_z k s w a b q) z, abs_of_neg hz]
  simp only [slantHeightS_def, alphaParam_def, angularICos_neg_z, neg_sq, abs_neg]; ring

/-- Normal $z$-derivative of $K_{q,y}$ for $z > 0$ (Eq. (19)):
$\frac{\partial K_{q,y}}{\partial z} =
-s (kS)^q \frac{q+1}{q+2} \int_a^b
\left(\frac{\Delta}{\cos\theta} - \alpha\right)^{q+1}\frac{\sin\theta}{\Delta}\,\mathrm{d}\theta +
\frac{2}{q+2} I_{q,s} + \frac{2 z}{q+2} \frac{\partial I_{q,s}}{\partial z}$. -/
theorem hasDerivAt_kernelKy_of_pos {s z a b : ℝ} (hs : 0 < s) (hz : 0 < z)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) (k : ℝ) (q : ℕ) :
    HasDerivAt (fun w ↦ kernelKy k s w a b q)
      (-(s * (k * slantHeightS s z) ^ q * ((q + 1 : ℝ) / (q + 2 : ℝ))) *
          (∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
            (Real.sin θ / deltaFactor (alphaParam s z) θ)) +
        (2 / (q + 2 : ℝ)) * angularISin k s z a b q +
        (2 * z / (q + 2 : ℝ)) * deriv (fun w ↦ angularISin k s w a b q) z) z := by
  have hev : (fun w ↦ kernelKy k s w a b q) =ᶠ[𝓝 z] fun w ↦
      (s * k ^ q / (q + 2 : ℝ)) *
        (slantHeightS s w ^ (q + 1) *
          ∫ θ in a..b, (secDeltaRatio (alphaParam s w) θ - alphaParam s w) ^ (q + 1) *
            (Real.sin θ / Real.cos θ)) +
      (2 / (q + 2 : ℝ)) * (w * angularISin k s w a b q) := by
    filter_upwards [lt_mem_nhds hz] with w hw
    rw [kernelKy_eq hs hw.ne' ha hb k q, abs_of_pos hw, mul_pow]
    set I := ∫ θ in a..b, (secDeltaRatio (alphaParam s w) θ - alphaParam s w) ^ (q + 1) *
      (Real.sin θ / Real.cos θ)
    ring
  have hd1 := (hasDerivAt_angPowTan_of_pos hs hz ha hb q).const_mul (s * k ^ q / (q + 2 : ℝ))
  have hd2 := ((hasDerivAt_id z).mul
    (differentiableAt_angularISin hs hz.ne' ha hb k q).hasDerivAt).const_mul (2 / (q + 2 : ℝ))
  refine ((hd1.add hd2).congr_of_eventuallyEq hev).congr_deriv ?_
  dsimp only [Pi.mul_apply, id_eq]
  set I := ∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
    (Real.sin θ / deltaFactor (alphaParam s z) θ)
  rw [mul_pow]; ring

/-- Normal $z$-derivative of $K_{q,y}$ for $z < 0$ (Eq. (19)). -/
theorem hasDerivAt_kernelKy_of_neg {s z a b : ℝ} (hs : 0 < s) (hz : z < 0)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) (k : ℝ) (q : ℕ) :
    HasDerivAt (fun w ↦ kernelKy k s w a b q)
      ((s * (k * slantHeightS s z) ^ q * ((q + 1 : ℝ) / (q + 2 : ℝ))) *
          (∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
            (Real.sin θ / deltaFactor (alphaParam s z) θ)) -
        (2 / (q + 2 : ℝ)) * angularISin k s z a b q +
        (2 * |z| / (q + 2 : ℝ)) * deriv (fun w ↦ angularISin k s w a b q) z) z := by
  have hd := (hasDerivAt_kernelKy_of_pos hs (neg_pos.mpr hz) ha hb k q).comp z (hasDerivAt_neg z)
  have hfun : (fun w ↦ kernelKy k s (-w) a b q) = fun w ↦ kernelKy k s w a b q :=
    funext fun w ↦ kernelKy_neg_z k s w a b q
  change HasDerivAt (fun w ↦ kernelKy k s (-w) a b q) _ z at hd
  rw [hfun] at hd
  convert hd using 1
  rw [deriv_neg_of_even (fun w ↦ angularISin_neg_z k s w a b q) z, abs_of_neg hz]
  simp only [slantHeightS_def, alphaParam_def, angularISin_neg_z, neg_sq, abs_neg]; ring

end

end Papers.arxiv_1902_05501

end
