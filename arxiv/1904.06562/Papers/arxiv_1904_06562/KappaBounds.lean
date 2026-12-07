module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Cao, Jianfeng Lu, "Tensorization of the
   strong data processing inequality for quantum chi-square divergences", arXiv:1904.06562 (v2),
   https://arxiv.org/abs/1904.06562v2, DOI: https://doi.org/10.22331/q-2019-10-28-199. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1904_06562.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Operator-Monotone Weight Bounds in $\mathcal{K}$ (`arXiv:1904.06562`)

Proofs of the benchmark weight-function memberships in $\mathcal{K}$, ordering relations, and
sharp Hiai–Ruskai extremal bounds from Sections 2.1, 2.2, and 5.1 of Yu Cao and Jianfeng Lu,
*Tensorization of the strong data processing inequality for quantum chi-square divergences*
(`arXiv:1904.06562v2`):

- Membership of $\kappa_{1/2}$, mean $\alpha$-divergence weights $\kappa_{\alpha}$ ($\alpha \in
  [0, 1]$), $\kappa_{\max}$, and $\kappa_{\min}$ in $\mathcal{K}$.
- Symmetry $\kappa_{1 - \alpha} = \kappa_{\alpha}$, monotonicity of $\alpha \mapsto
  \kappa_{\alpha}(x)$ on $[0, 1/2]$, and the lower bound $\kappa_{1/2} \le \kappa_{\alpha}$.
- Sharp Hiai–Ruskai bounds $\kappa_{\min}(x) \le \kappa(x) \le \kappa_{\max}(x)$ for every
  $\kappa \in \mathcal{K}$ and $x > 0$, proved via operator monotonicity and scalar concavity of
  $x \mapsto \kappa(x^{-1})$ and $x \mapsto \kappa(x)^{-1}$.
- Wigner–Yanase–Dyson benchmarks $\beta = 3/2$ (including its closed-form square-root formula,
  explicit $\kappa_{1/2}$ excess, and Stieltjes integral representation for operator monotonicity)
  and $\beta = 2$ ($\kappa^{\mathrm{WYD}}_2 = \kappa_{\max}$).

## Main declarations

- `isOperatorKappa_kappaHalf`
- `kappaAlpha_one_sub`, `isOperatorKappa_kappaAlpha`, `kappaAlpha_antitoneOn`,
  `kappaHalf_le_kappaAlpha`
- `isOperatorKappa_kappaMax`, `kappaHalf_le_kappaMax`, `isOperatorKappa_kappaMin`
- `kappaMin_le_of_isOperatorKappa`, `le_kappaMax_of_isOperatorKappa`
- `kappaWYD_three_halves_eq_sqrt`, `kappaWYD_three_halves_eq`,
  `kappaHalf_le_kappaWYD_three_halves`, `isOperatorKappa_kappaWYD_three_halves`
- `kappaWYD_two_eq_kappaMax`, `isOperatorKappa_kappaWYD_two`, `kappaHalf_le_kappaWYD_two`

## Source correspondence

Cites `main.tex` (`arXiv:1904.06562v2`):
-  (lines 484–490): `isOperatorKappa_kappaHalf`.
- ,  (lines 531–545): `kappaAlpha_one_sub`,
  `isOperatorKappa_kappaAlpha`, `kappaAlpha_antitoneOn`, `kappaHalf_le_kappaAlpha`.
-  (lines 550–564, 570): `kappaWYD_three_halves_eq_sqrt`,
  `kappaWYD_three_halves_eq`, `kappaHalf_le_kappaWYD_three_halves`,
  `isOperatorKappa_kappaWYD_three_halves`, `kappaWYD_two_eq_kappaMax`,
  `isOperatorKappa_kappaWYD_two`, `kappaHalf_le_kappaWYD_two`.
- Extremal bounds (lines 566–569, 1341, 1344): `isOperatorKappa_kappaMax`, `kappaHalf_le_kappaMax`,
  `isOperatorKappa_kappaMin`, `kappaMin_le_of_isOperatorKappa`, `le_kappaMax_of_isOperatorKappa`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_1904_06562

open Complex Matrix Filter MeasureTheory Set PaperLib
open scoped ComplexOrder Topology

private lemma isOperatorMonotoneOn_congr {J : Set ℝ} {f g : ℝ → ℝ} (hfg : Set.EqOn f g J)
    (hf : ContinuousLinearMap.IsOperatorMonotoneOn.{0} J f) :
    ContinuousLinearMap.IsOperatorMonotoneOn.{0} J g := by
  rw [ContinuousLinearMap.isOperatorMonotoneOn_iff]
  refine ⟨hf.continuousOn.congr fun x hx ↦ (hfg hx).symm, fun E _ _ _ A B hA hB hsA hsB hAB ↦ ?_⟩
  rw [cfc_congr fun x hx ↦ (hfg (hsA hx)).symm, cfc_congr fun x hx ↦ (hfg (hsB hx)).symm]
  exact hf.le hA hB hsA hsB hAB

private lemma kappaAlpha_factor {α x : ℝ} (hx : 0 < x) :
    let w := x ^ (1 / 2 - α)
    kappaAlpha α x = kappaHalf x * ((w + w⁻¹) / 2) := by
  intro w
  have h1 : x ^ (-α) = x ^ (-(1 / 2 : ℝ)) * w := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have h2 : x ^ (α - 1) = x ^ (-(1 / 2 : ℝ)) * w⁻¹ := by
    rw [← Real.rpow_neg hx.le, ← Real.rpow_add hx]
    congr 1
    ring
  rw [kappaAlpha_apply, kappaHalf_apply, h1, h2]
  ring

private lemma kappaMax_eq_kappaAlpha_zero {x : ℝ} (hx : x ≠ 0) :
    kappaMax x = kappaAlpha 0 x := by
  rw [kappaMax_apply, kappaAlpha_apply, neg_zero, Real.rpow_zero, zero_sub, Real.rpow_neg_one]
  field_simp
  ring

/-! ### $\kappa_{1/2}$, $\kappa_{\alpha}$, $\kappa_{\max}$, and $\kappa_{\min}$ -/

/-- The symmetric weight function $\kappa_{1/2}(x) = x^{-1/2}$ belongs to $\mathcal{K}$
(`arXiv:1904.06562`, §2.1). -/
theorem isOperatorKappa_kappaHalf : IsOperatorKappa kappaHalf := by
  rw [isOperatorKappa_iff]
  refine ⟨fun x hx ↦ ?_, ?_, ?_, fun x hx ↦ ?_⟩
  · rw [kappaHalf_apply]
    exact Real.rpow_pos_of_pos hx _
  · have hneg : (-kappaHalf) = fun x : ℝ ↦ -(x ^ (-(1 / 2 : ℝ))) := by
      ext x
      simp [kappaHalf_apply]
    rw [hneg]
    exact ContinuousLinearMap.isOperatorMonotoneOn_neg_rpow_neg.{0} ⟨by norm_num, by norm_num⟩
  · simp [kappaHalf_apply]
  · have hx0 : 0 < x := hx
    rw [kappaHalf_apply, kappaHalf_apply, Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le,
      neg_neg, ← Real.rpow_one_add' hx0.le (by norm_num : (1 : ℝ) + (-(1 / 2 : ℝ)) ≠ 0)]
    congr 1
    norm_num

/-- Symmetry $\kappa_{1-\alpha} = \kappa_{\alpha}$ for all $\alpha \in \mathbb{R}$. -/
theorem kappaAlpha_one_sub (α : ℝ) : kappaAlpha (1 - α) = kappaAlpha α := by
  ext x
  simp only [kappaAlpha_apply]
  rw [show -(1 - α) = α - 1 by ring, show (1 - α) - 1 = -α by ring, add_comm]

/-- For every $\alpha \in [0, 1]$, the mean $\alpha$-divergence weight $\kappa_{\alpha}$ belongs
to $\mathcal{K}$ (`arXiv:1904.06562`, `eg::chi_alpha`). -/
theorem isOperatorKappa_kappaAlpha {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    IsOperatorKappa (kappaAlpha α) := by
  rw [isOperatorKappa_iff]
  refine ⟨fun x hx ↦ ?_, ?_, ?_, fun x hx ↦ ?_⟩
  · rw [kappaAlpha_apply]
    have h1 : 0 < x ^ (-α) := Real.rpow_pos_of_pos hx _
    have h2 : 0 < x ^ (α - 1) := Real.rpow_pos_of_pos hx _
    positivity
  · have h1α : 1 - α ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hα.2, sub_le_self 1 hα.1⟩
    have hneg : (-kappaAlpha α) =
        (1 / 2 : ℝ) • ((fun x : ℝ ↦ -(x ^ (-α))) + (fun x : ℝ ↦ -(x ^ (-(1 - α))))) := by
      ext x
      simp only [Pi.neg_apply, Pi.smul_apply, Pi.add_apply, kappaAlpha_apply, smul_eq_mul]
      rw [show -(1 - α) = α - 1 by ring]
      ring
    rw [hneg]
    exact ((ContinuousLinearMap.isOperatorMonotoneOn_neg_rpow_neg.{0} hα).add
      (ContinuousLinearMap.isOperatorMonotoneOn_neg_rpow_neg.{0} h1α)).smul (by norm_num)
  · simp [kappaAlpha_apply]
  · have hx0 : 0 < x := hx
    rw [kappaAlpha_apply, kappaAlpha_apply, Real.inv_rpow hx0.le, Real.inv_rpow hx0.le,
      ← Real.rpow_neg hx0.le, ← Real.rpow_neg hx0.le, neg_neg,
      show -(α - 1) = 1 - α by ring]
    have ha : x * x ^ (-α) = x ^ (1 - α) := by
      calc x * x ^ (-α) = x ^ (1 : ℝ) * x ^ (-α) := by rw [Real.rpow_one]
        _ = x ^ (1 + (-α)) := (Real.rpow_add hx0 _ _).symm
        _ = x ^ (1 - α) := by ring_nf
    have hb : x * x ^ (α - 1) = x ^ α := by
      calc x * x ^ (α - 1) = x ^ (1 : ℝ) * x ^ (α - 1) := by rw [Real.rpow_one]
        _ = x ^ (1 + (α - 1)) := (Real.rpow_add hx0 _ _).symm
        _ = x ^ α := by ring_nf
    rw [mul_div_assoc', mul_add, ha, hb, add_comm]

/-- For every fixed $x > 0$, the function $\alpha \mapsto \kappa_{\alpha}(x)$ is antitone on
$[0, 1/2]$ (`arXiv:1904.06562`, `eg::chi_alpha`). -/
theorem kappaAlpha_antitoneOn {x : ℝ} (hx : 0 < x) :
    AntitoneOn (fun α ↦ kappaAlpha α x) (Set.Icc (0 : ℝ) (1 / 2)) := by
  intro α hα β hβ hab
  dsimp only
  rw [kappaAlpha_factor hx, kappaAlpha_factor hx]
  refine mul_le_mul_of_nonneg_left ?_ (by rw [kappaHalf_apply]; exact Real.rpow_nonneg hx.le _)
  refine div_le_div_of_nonneg_right ?_ zero_le_two
  set wα : ℝ := x ^ (1 / 2 - α)
  set wβ : ℝ := x ^ (1 / 2 - β)
  have hwα : 0 < wα := Real.rpow_pos_of_pos hx _
  have hwβ : 0 < wβ := Real.rpow_pos_of_pos hx _
  have hexp_le : 1 / 2 - β ≤ 1 / 2 - α := sub_le_sub_left hab _
  have hβ_nonneg : 0 ≤ 1 / 2 - β := sub_nonneg.mpr hβ.2
  rw [← sub_nonneg]
  rcases le_total 1 x with hx1 | hx1
  · have hwβ1 : 1 ≤ wβ := Real.one_le_rpow hx1 hβ_nonneg
    have hwβα : wβ ≤ wα := Real.rpow_le_rpow_of_exponent_le hx1 hexp_le
    have hprod : 1 ≤ wα * wβ := one_le_mul_of_one_le_of_one_le (hwβ1.trans hwβα) hwβ1
    have hid : wα + wα⁻¹ - (wβ + wβ⁻¹) = (wα - wβ) * (wα * wβ - 1) / (wα * wβ) := by
      field_simp
      ring
    rw [hid]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hwβα) (sub_nonneg.mpr hprod))
      (mul_pos hwα hwβ).le
  · have hwβ1 : wβ ≤ 1 := Real.rpow_le_one hx.le hx1 hβ_nonneg
    have hwαβ : wα ≤ wβ := Real.rpow_le_rpow_of_exponent_ge hx hx1 hexp_le
    have hprod : wα * wβ ≤ 1 := (mul_le_of_le_one_left hwβ.le (hwαβ.trans hwβ1)).trans hwβ1
    have hid : wα + wα⁻¹ - (wβ + wβ⁻¹) = (wβ - wα) * (1 - wα * wβ) / (wα * wβ) := by
      field_simp
      ring
    rw [hid]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hwαβ) (sub_nonneg.mpr hprod))
      (mul_pos hwα hwβ).le

/-- Lower bound $\kappa_{1/2}(x) \le \kappa_{\alpha}(x)$ for all $\alpha \in \mathbb{R}$ and
$x > 0$ (`arXiv:1904.06562`, `eg::chi_alpha`). -/
theorem kappaHalf_le_kappaAlpha (α : ℝ) {x : ℝ} (hx : 0 < x) :
    kappaHalf x ≤ kappaAlpha α x := by
  rw [kappaAlpha_factor hx]
  set w : ℝ := x ^ (1 / 2 - α)
  have hw : 0 < w := Real.rpow_pos_of_pos hx _
  have hhalf_pos : 0 < kappaHalf x := by
    rw [kappaHalf_apply]
    exact Real.rpow_pos_of_pos hx _
  have hge : 1 ≤ (w + w⁻¹) / 2 := by
    rw [← sub_nonneg]
    have hid : (w + w⁻¹) / 2 - 1 = (w - 1) ^ 2 / (2 * w) := by
      field_simp
      ring
    rw [hid]
    positivity
  simpa using mul_le_mul_of_nonneg_left hge hhalf_pos.le

/-- The maximal weight function $\kappa_{\max}(x) = \frac{1 + x}{2x}$ belongs to $\mathcal{K}$
(`arXiv:1904.06562`, §2.2). -/
theorem isOperatorKappa_kappaMax : IsOperatorKappa kappaMax := by
  have h0 := isOperatorKappa_kappaAlpha (α := 0) ⟨le_rfl, zero_le_one⟩
  rw [isOperatorKappa_iff] at h0 ⊢
  refine ⟨fun x hx ↦ ?_, ?_, ?_, fun x hx ↦ ?_⟩
  · rw [kappaMax_eq_kappaAlpha_zero (Set.mem_Ioi.mp hx).ne']
    exact h0.1 x hx
  · refine isOperatorMonotoneOn_congr (fun x hx ↦ ?_) h0.2.1
    dsimp only [Pi.neg_apply]
    rw [kappaMax_eq_kappaAlpha_zero (Set.mem_Ioi.mp hx).ne']
  · simp [kappaMax_apply]
  · have hx0 : x ≠ 0 := (Set.mem_Ioi.mp hx).ne'
    rw [kappaMax_apply, kappaMax_apply]
    field_simp
    ring

/-- Pointwise comparison $\kappa_{1/2}(x) \le \kappa_{\max}(x)$ for all $x > 0$. -/
theorem kappaHalf_le_kappaMax {x : ℝ} (hx : 0 < x) : kappaHalf x ≤ kappaMax x := by
  rw [kappaMax_eq_kappaAlpha_zero hx.ne']
  exact kappaHalf_le_kappaAlpha 0 hx

/-- The minimal weight function $\kappa_{\min}(x) = \frac{2}{1 + x}$ belongs to $\mathcal{K}$
(`arXiv:1904.06562`, §5.1). -/
theorem isOperatorKappa_kappaMin : IsOperatorKappa kappaMin := by
  rw [isOperatorKappa_iff]
  refine ⟨fun x hx ↦ ?_, ?_, ?_, fun x hx ↦ ?_⟩
  · rw [kappaMin_apply]
    have hx0 : 0 < x := hx
    positivity
  · have hneg : (-kappaMin) = (2 : ℝ) • fun x : ℝ ↦ -(x + 1)⁻¹ := by
      ext x
      simp only [Pi.neg_apply, Pi.smul_apply, kappaMin_apply, smul_eq_mul]
      ring
    rw [hneg]
    exact (ContinuousLinearMap.isOperatorMonotoneOn_neg_inv_add_const.{0} zero_le_one).smul
      zero_le_two
  · norm_num [kappaMin_apply]
  · have hx0 : x ≠ 0 := (Set.mem_Ioi.mp hx).ne'
    rw [kappaMin_apply, kappaMin_apply]
    field_simp
    ring

/-! ### Hiai–Ruskai Extremal Bounds -/

/-- Lower Hiai–Ruskai extremal bound: $\kappa_{\min}(x) \le \kappa(x)$ for every
$\kappa \in \mathcal{K}$ and $x > 0$ (`arXiv:1904.06562`, §5.1). -/
theorem kappaMin_le_of_isOperatorKappa {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ) {x : ℝ}
    (hx : 0 < x) : kappaMin x ≤ κ x := by
  rw [isOperatorKappa_iff] at hκ
  rcases hκ with ⟨hpos, hom, hone, hsymm⟩
  have hconc : ConcaveOn ℝ (Set.Ioi 0) (fun t ↦ (κ t)⁻¹) :=
    (hom.inv_neg hpos).concaveOn_Ioi fun t ht ↦ (inv_pos.mpr (hpos t ht)).le
  have ha : 0 ≤ (1 + x)⁻¹ := (inv_pos.mpr (by linarith)).le
  have hb : 0 ≤ x * (1 + x)⁻¹ := mul_nonneg hx.le ha
  have hab : (1 + x)⁻¹ + x * (1 + x)⁻¹ = 1 := by
    field_simp
  have hpt := hconc.2 hx (inv_pos.mpr hx) ha hb hab
  have hmix : (1 + x)⁻¹ • x + (x * (1 + x)⁻¹) • x⁻¹ = 1 := by
    simp only [smul_eq_mul]
    field_simp
    ring
  have hk_pos : 0 < κ x := hpos x hx
  have hkinv : κ x⁻¹ = x * κ x := (hsymm x hx).symm
  dsimp only at hpt
  rw [hmix, hone, inv_one] at hpt
  simp only [smul_eq_mul] at hpt
  rw [hkinv, mul_inv] at hpt
  have hle : 2 * (1 + x)⁻¹ * (κ x)⁻¹ ≤ 1 := by
    have heq : (1 + x)⁻¹ * (κ x)⁻¹ + x * (1 + x)⁻¹ * (x⁻¹ * (κ x)⁻¹) =
        2 * (1 + x)⁻¹ * (κ x)⁻¹ := by
      field_simp
      ring
    linarith [hpt]
  have hmul := mul_le_mul_of_nonneg_right hle hk_pos.le
  rw [mul_assoc, inv_mul_cancel₀ hk_pos.ne', mul_one, one_mul] at hmul
  simpa [kappaMin_apply, div_eq_mul_inv] using hmul

/-- Upper Hiai–Ruskai extremal bound: $\kappa(x) \le \kappa_{\max}(x)$ for every
$\kappa \in \mathcal{K}$ and $x > 0$ (`arXiv:1904.06562`, §2.2 & §5.1). -/
theorem le_kappaMax_of_isOperatorKappa {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ) {x : ℝ}
    (hx : 0 < x) : κ x ≤ kappaMax x := by
  rw [isOperatorKappa_iff] at hκ
  rcases hκ with ⟨hpos, hom, hone, hsymm⟩
  have hconc : ConcaveOn ℝ (Set.Ioi 0) (fun t ↦ κ t⁻¹) :=
    hom.comp_neg_inv.concaveOn_Ioi fun t ht ↦ (hpos t⁻¹ (inv_pos.mpr ht)).le
  have ha : 0 ≤ (1 + x)⁻¹ := (inv_pos.mpr (by linarith)).le
  have hb : 0 ≤ x * (1 + x)⁻¹ := mul_nonneg hx.le ha
  have hab : (1 + x)⁻¹ + x * (1 + x)⁻¹ = 1 := by
    field_simp
  have hpt := hconc.2 hx (inv_pos.mpr hx) ha hb hab
  have hmix : (1 + x)⁻¹ • x + (x * (1 + x)⁻¹) • x⁻¹ = 1 := by
    simp only [smul_eq_mul]
    field_simp
    ring
  dsimp only at hpt
  rw [hmix, inv_one, hone] at hpt
  simp only [smul_eq_mul, inv_inv, ← hsymm x hx] at hpt
  have hle : 2 * x * (1 + x)⁻¹ * κ x ≤ 1 := by
    have heq : (1 + x)⁻¹ * (x * κ x) + x * (1 + x)⁻¹ * κ x = 2 * x * (1 + x)⁻¹ * κ x := by ring
    linarith [hpt]
  have hcoef : 0 < 2 * x * (1 + x)⁻¹ := by positivity
  have hdiv := (le_div_iff₀' hcoef).mpr hle
  rw [kappaMax_apply]
  refine hdiv.trans_eq ?_
  field_simp

/-! ### Wigner–Yanase–Dyson Benchmarks $\beta = 3/2$ and $\beta = 2$ -/

/-- Closed-form square-root formula for $\kappa_{3/2}^{\mathrm{WYD}}(x)$ on $x > 0$
(`arXiv:1904.06562`, §2.2). -/
theorem kappaWYD_three_halves_eq_sqrt {x : ℝ} (hx : 0 < x) :
    kappaWYD (3 / 2) x = (4 / 3) * (1 + √x + x) / (√x * (1 + √x) ^ 2) := by
  by_cases hx1 : x = 1
  · subst hx1
    rw [kappaWYD_one]
    norm_num
  · set s : ℝ := √x
    have hs : 0 < s := Real.sqrt_pos.mpr hx
    have hs_sq : s ^ 2 = x := Real.sq_sqrt hx.le
    have hs1 : s ≠ 1 := fun h ↦ hx1 (by rw [← hs_sq, h]; norm_num)
    have hr32 : x ^ (3 / 2 : ℝ) = s ^ 3 := by
      rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hx, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
      calc x * s = s ^ 2 * s := by rw [hs_sq]
        _ = s ^ 3 := by ring
    have hrn12 : x ^ (1 - (3 / 2 : ℝ)) = s⁻¹ := by
      rw [show (1 - (3 / 2 : ℝ)) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hx.le,
        ← Real.sqrt_eq_rpow]
    rw [kappaWYD_apply]
    split_ifs
    rw [hr32, hrn12, ← hs_sq]
    have h1s : 1 + s ≠ 0 := by linarith
    have h1s2 : 1 - s ^ 2 ≠ 0 := by
      rw [hs_sq]
      exact sub_ne_zero.mpr (Ne.symm hx1)
    field_simp [hs.ne', h1s, h1s2]
    ring

/-- Explicit decomposition of $\kappa_{3/2}^{\mathrm{WYD}}(x)$ above $\kappa_{1/2}(x)$ for
$x > 0$, $x \ne 1$ (`arXiv:1904.06562`, §2.2). -/
theorem kappaWYD_three_halves_eq {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) :
    kappaWYD (3 / 2) x =
      kappaHalf x + (x ^ (-(1 / 2 : ℝ)) * (√x - 1) ^ 4) / (3 * (1 - x) ^ 2) := by
  rw [kappaWYD_three_halves_eq_sqrt hx, kappaHalf_apply, Real.rpow_neg hx.le,
    ← Real.sqrt_eq_rpow]
  set s : ℝ := √x
  have hs : 0 < s := Real.sqrt_pos.mpr hx
  have hs_sq : s ^ 2 = x := Real.sq_sqrt hx.le
  have h1s : 1 + s ≠ 0 := by linarith
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
  rw [← hs_sq] at h1x ⊢
  field_simp [hs.ne', h1s, h1x]
  ring

/-- Pointwise comparison $\kappa_{1/2}(x) \le \kappa_{3/2}^{\mathrm{WYD}}(x)$ for all $x > 0$
(`arXiv:1904.06562`, §2.2). -/
theorem kappaHalf_le_kappaWYD_three_halves {x : ℝ} (hx : 0 < x) :
    kappaHalf x ≤ kappaWYD (3 / 2) x := by
  by_cases hx1 : x = 1
  · subst hx1
    simp [kappaHalf_apply]
  · rw [kappaWYD_three_halves_eq hx hx1]
    exact le_add_of_nonneg_right (by positivity)

private def wyd32Weight (u : ℝ) : ℝ :=
  (8 / (3 * Real.pi)) * ((1 + u ^ 4) / (1 + u ^ 2) ^ 2)

private def wyd32Kernel (u x : ℝ) : ℝ :=
  wyd32Weight u * (-(x + u ^ 2)⁻¹)

private lemma tendsto_div_one_add_sq_atTop :
    Tendsto (fun u : ℝ ↦ u / (1 + u ^ 2)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun u : ℝ ↦ u⁻¹ / (u⁻¹ ^ 2 + 1)) atTop (𝓝 (0 / (0 ^ 2 + 1))) :=
    tendsto_inv_atTop_zero.div ((tendsto_inv_atTop_zero.pow 2).add tendsto_const_nhds)
      (by norm_num)
  rw [zero_div] at hlim
  refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ ?_)
  field_simp [hu.ne']

private lemma tendsto_wyd32_antideriv_one_tail_atTop :
    Tendsto (fun u : ℝ ↦ (u - u ^ 3) / (4 * (1 + u ^ 2) ^ 2)) atTop (𝓝 0) := by
  have hlim :
      Tendsto (fun u : ℝ ↦ (u⁻¹ ^ 3 - u⁻¹) / (4 * (u⁻¹ ^ 2 + 1) ^ 2)) atTop
        (𝓝 ((0 ^ 3 - 0) / (4 * (0 ^ 2 + 1) ^ 2))) :=
    ((tendsto_inv_atTop_zero.pow 3).sub tendsto_inv_atTop_zero).div
      (tendsto_const_nhds.mul (((tendsto_inv_atTop_zero.pow 2).add tendsto_const_nhds).pow 2))
      (by norm_num)
  rw [show (0 ^ 3 - 0 : ℝ) / (4 * (0 ^ 2 + 1) ^ 2) = 0 by norm_num] at hlim
  refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ ?_)
  field_simp [hu.ne']

private lemma hasDerivAt_arctan_div_const {r u : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.arctan (t / r) / r) ((r ^ 2 + u ^ 2)⁻¹) u := by
  have hd : HasDerivAt (fun t : ℝ ↦ t / r) r⁻¹ u := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id u).mul_const r⁻¹
  have hd2 := (hd.arctan).div_const r
  convert hd2 using 1
  have hpos : 1 + (u / r) ^ 2 ≠ 0 := by positivity
  have hpos2 : r ^ 2 + u ^ 2 ≠ 0 := by
    have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
    positivity
  field_simp [hr, hpos, hpos2]

private lemma hasDerivAt_div_add_arctan (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t / (1 + t ^ 2) + Real.arctan t) (2 / (1 + u ^ 2) ^ 2) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * u) u := by
    have h := (hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_id u).pow 2)
    rwa [zero_add, Nat.cast_ofNat, pow_one, id_eq, mul_one] at h
  have h2 : HasDerivAt (fun t : ℝ ↦ t / (1 + t ^ 2))
      ((1 * (1 + u ^ 2) - u * (2 * u)) / (1 + u ^ 2) ^ 2) u :=
    (hasDerivAt_id u).div h1 (by positivity)
  convert h2.add (Real.hasDerivAt_arctan u) using 1
  have hpos : 1 + u ^ 2 ≠ 0 := by positivity
  field_simp [hpos]
  ring

private lemma wyd32_rational_integral {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun u : ℝ ↦ (1 + u ^ 4) / ((1 + u ^ 2) ^ 2 * (x + u ^ 2))) (Set.Ioi 0) ∧
      ∫ u in Set.Ioi (0 : ℝ), (1 + u ^ 4) / ((1 + u ^ 2) ^ 2 * (x + u ^ 2)) =
        (Real.pi / 2) * ((1 + √x + x) / (√x * (1 + √x) ^ 2)) := by
  set f : ℝ → ℝ := fun u ↦ (1 + u ^ 4) / ((1 + u ^ 2) ^ 2 * (x + u ^ 2))
  have hf_nonneg : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ f u := fun u _ ↦ by
    dsimp only [f]
    positivity
  by_cases hx1 : x = 1
  · subst hx1
    let G : ℝ → ℝ := fun u ↦ (3 / 4) * Real.arctan u + (u - u ^ 3) / (4 * (1 + u ^ 2) ^ 2)
    have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt G (f u) u := fun u _ ↦ by
      have hd_num : HasDerivAt (fun t : ℝ ↦ t - t ^ 3) (1 - 3 * u ^ 2) u := by
        have h := (hasDerivAt_id u).sub ((hasDerivAt_id u).pow 3)
        rwa [Nat.cast_ofNat, id_eq, mul_one] at h
      have hd_sq : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * u) u := by
        have h := (hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_id u).pow 2)
        rwa [zero_add, Nat.cast_ofNat, pow_one, id_eq, mul_one] at h
      have hd_den : HasDerivAt (fun t : ℝ ↦ 4 * (1 + t ^ 2) ^ 2)
          (4 * (2 * (1 + u ^ 2) ^ 1 * (2 * u))) u :=
        (hd_sq.pow 2).const_mul 4
      have hd_tail := hd_num.div hd_den (by positivity)
      have hd_all := ((Real.hasDerivAt_arctan u).const_mul (3 / 4)).add hd_tail
      convert hd_all using 1
      dsimp only [f]
      have hpos : 1 + u ^ 2 ≠ 0 := by positivity
      field_simp [hpos]
      ring
    have hlim : Tendsto G atTop (𝓝 ((Real.pi / 2) * ((1 + √1 + 1) / (√1 * (1 + √1) ^ 2)))) := by
      have ht1 : Tendsto (fun u : ℝ ↦ (3 / 4) * Real.arctan u) atTop
          (𝓝 ((3 / 4) * (Real.pi / 2))) :=
        (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).const_mul (3 / 4)
      have hsum := ht1.add tendsto_wyd32_antideriv_one_tail_atTop
      convert hsum using 2
      norm_num
      ring
    have hG0 : G 0 = 0 := by simp [G]
    refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hf_nonneg hlim, ?_⟩
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hf_nonneg hlim, hG0, sub_zero]
  · set r : ℝ := √x
    have hr : 0 < r := Real.sqrt_pos.mpr hx
    have hr_sq : r ^ 2 = x := Real.sq_sqrt hx.le
    have hr2_ne : 1 - r ^ 2 ≠ 0 := sub_ne_zero.mpr (by rw [hr_sq]; exact Ne.symm hx1)
    let A : ℝ := (1 + r ^ 4) / (1 - r ^ 2) ^ 2
    let B : ℝ := -(2 * r ^ 2) / (1 - r ^ 2) ^ 2
    let C : ℝ := -(1 / (1 - r ^ 2))
    let G : ℝ → ℝ := fun u ↦
      A * (Real.arctan (u / r) / r) + B * Real.arctan u + C * (u / (1 + u ^ 2) + Real.arctan u)
    have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt G (f u) u := fun u _ ↦ by
      have h1 := (hasDerivAt_arctan_div_const (u := u) hr.ne').const_mul A
      have h2 := (Real.hasDerivAt_arctan' u).const_mul B
      have h3 := (hasDerivAt_div_add_arctan u).const_mul C
      convert (h1.add h2).add h3 using 1
      dsimp only [f, A, B, C]
      rw [← hr_sq]
      have h1u : 1 + u ^ 2 ≠ 0 := by positivity
      have hru : r ^ 2 + u ^ 2 ≠ 0 := by positivity
      field_simp [hr2_ne, h1u, hru]
      ring
    have hlim : Tendsto G atTop (𝓝 ((Real.pi / 2) * ((1 + r + r ^ 2) / (r * (1 + r) ^ 2)))) := by
      have harc_top : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
        tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
      have hu_div : Tendsto (fun u : ℝ ↦ u / r) atTop atTop :=
        tendsto_id.atTop_div_const hr
      have ht1 : Tendsto (fun u : ℝ ↦ A * (Real.arctan (u / r) / r)) atTop
          (𝓝 (A * ((Real.pi / 2) / r))) :=
        (((harc_top.comp hu_div).div_const r).const_mul A)
      have ht2 : Tendsto (fun u : ℝ ↦ B * Real.arctan u) atTop (𝓝 (B * (Real.pi / 2))) :=
        harc_top.const_mul B
      have ht3 : Tendsto (fun u : ℝ ↦ C * (u / (1 + u ^ 2) + Real.arctan u)) atTop
          (𝓝 (C * (0 + Real.pi / 2))) :=
        ((tendsto_div_one_add_sq_atTop.add harc_top).const_mul C)
      have hsum := (ht1.add ht2).add ht3
      convert hsum using 2
      dsimp only [A, B, C]
      have h1r : 1 + r ≠ 0 := by positivity
      field_simp [hr.ne', hr2_ne, h1r]
      ring
    have hG0 : G 0 = 0 := by simp [G]
    refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hf_nonneg hlim, ?_⟩
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hf_nonneg hlim, hG0, sub_zero, hr_sq]

private lemma wyd32_integrable_and_integral {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun u : ℝ ↦ wyd32Weight u * (x + u ^ 2)⁻¹) (Set.Ioi 0) ∧
      ∫ u in Set.Ioi (0 : ℝ), wyd32Kernel u x = -kappaWYD (3 / 2) x := by
  obtain ⟨hint, heval⟩ := wyd32_rational_integral hx
  have hfun : (fun u : ℝ ↦ wyd32Weight u * (x + u ^ 2)⁻¹) =
      fun u : ℝ ↦ (8 / (3 * Real.pi)) * ((1 + u ^ 4) / ((1 + u ^ 2) ^ 2 * (x + u ^ 2))) := by
    ext u
    rw [wyd32Weight]
    have h1u : 1 + u ^ 2 ≠ 0 := by positivity
    have hxu : x + u ^ 2 ≠ 0 := by positivity
    field_simp [h1u, hxu]
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact hint.const_mul _
  · have hker : (fun u : ℝ ↦ wyd32Kernel u x) =
        fun u : ℝ ↦ -(wyd32Weight u * (x + u ^ 2)⁻¹) := by
      ext u
      rw [wyd32Kernel]
      ring
    rw [hker, integral_neg, hfun, integral_const_mul, heval, kappaWYD_three_halves_eq_sqrt hx]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsqrt : √x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    have h1s : 1 + √x ≠ 0 := by positivity
    field_simp [hpi, hsqrt, h1s]
    norm_num

/-- The Wigner–Yanase–Dyson weight $\kappa_{3/2}^{\mathrm{WYD}}$ belongs to $\mathcal{K}$
(`arXiv:1904.06562`, §2.2). -/
theorem isOperatorKappa_kappaWYD_three_halves : IsOperatorKappa (kappaWYD (3 / 2)) := by
  rw [isOperatorKappa_iff]
  refine ⟨fun x hx ↦ ?_, ?_, kappaWYD_one (3 / 2), fun x hx ↦ ?_⟩
  · have hhalf : 0 < kappaHalf x := by
      rw [kappaHalf_apply]
      exact Real.rpow_pos_of_pos hx _
    exact hhalf.trans_le (kappaHalf_le_kappaWYD_three_halves hx)
  · have hcont_each : ∀ u : ℝ, ContinuousOn (wyd32Kernel u) (Set.Ioi 0) := fun u ↦ by
      unfold wyd32Kernel
      refine continuousOn_const.mul (ContinuousOn.neg ?_)
      exact (continuousOn_id.add continuousOn_const).inv₀ fun x hx ↦
        (add_pos_of_pos_of_nonneg hx (sq_nonneg u)).ne'
    have hg : ∀ᵐ u ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        ContinuousLinearMap.IsOperatorMonotoneOn.{0} (Set.Ioi 0) (wyd32Kernel u) := by
      refine Eventually.of_forall fun u ↦ ?_
      have hw : 0 ≤ wyd32Weight u := by
        rw [wyd32Weight]
        positivity
      change ContinuousLinearMap.IsOperatorMonotoneOn.{0} (Set.Ioi 0)
        (wyd32Weight u • fun x : ℝ ↦ -(x + u ^ 2)⁻¹)
      exact (ContinuousLinearMap.isOperatorMonotoneOn_neg_inv_add_const.{0} (sq_nonneg u)).smul hw
    have hcont_rhs :
        ContinuousOn (fun x : ℝ ↦ -((4 / 3) * (1 + √x + x) / (√x * (1 + √x) ^ 2)))
          (Set.Ioi 0) := by
      refine ContinuousOn.neg ?_
      refine (continuousOn_const.mul ((continuousOn_const.add
        Real.continuous_sqrt.continuousOn).add continuousOn_id)).div
        (Real.continuous_sqrt.continuousOn.mul
          ((continuousOn_const.add Real.continuous_sqrt.continuousOn).pow 2)) ?_
      intro x hx
      have hs : 0 < √x := Real.sqrt_pos.mpr hx
      positivity
    have hcont_int :
        ContinuousOn (fun x : ℝ ↦ ∫ u in Set.Ioi (0 : ℝ), wyd32Kernel u x) (Set.Ioi 0) := by
      refine hcont_rhs.congr fun x hx ↦ ?_
      rw [(wyd32_integrable_and_integral hx).2, kappaWYD_three_halves_eq_sqrt hx]
    have hmeas : ∀ ⦃K : Set ℝ⦄ [CompactSpace K] (hKJ : K ⊆ Set.Ioi 0),
        AEStronglyMeasurable (fun u : ℝ ↦ (⟨fun x : K ↦ wyd32Kernel u x.1,
          ((hcont_each u).mono hKJ).domRestrict⟩ : C(K, ℝ)))
          (volume.restrict (Set.Ioi (0 : ℝ))) := by
      intro K _ hKJ
      have hcont_uncurry :
          Continuous (Function.uncurry fun (u : ℝ) (x : K) ↦ wyd32Kernel u x.1) := by
        change Continuous (fun p : ℝ × K ↦ wyd32Kernel p.1 p.2.1)
        have hweight : Continuous (fun p : ℝ × K ↦ wyd32Weight p.1) := by
          unfold wyd32Weight
          refine continuous_const.mul ((continuous_const.add (continuous_fst.pow 4)).div
            ((continuous_const.add (continuous_fst.pow 2)).pow 2) fun p ↦ ?_)
          positivity
        have hker : Continuous (fun p : ℝ × K ↦ -((p.2 : ℝ) + p.1 ^ 2)⁻¹) := by
          refine Continuous.neg ((continuous_subtype_val.comp continuous_snd |>.add
            (continuous_fst.pow 2)).inv₀ fun p ↦ ?_)
          exact (add_pos_of_pos_of_nonneg (hKJ p.2.2) (sq_nonneg p.1)).ne'
        exact hweight.mul hker
      exact (ContinuousMap.continuous_of_continuous_uncurry _ hcont_uncurry).aestronglyMeasurable
    have hbdd : ∀ ⦃K : Set ℝ⦄, IsCompact K → K ⊆ Set.Ioi 0 →
        ∃ b : ℝ → ℝ, Integrable b (volume.restrict (Set.Ioi (0 : ℝ))) ∧
          ∀ᵐ u ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ x ∈ K, |wyd32Kernel u x| ≤ b u := by
      intro K hK hKJ
      rcases K.eq_empty_or_nonempty with rfl | hKne
      · exact ⟨fun _ ↦ 0, integrable_zero _ _ _, Eventually.of_forall fun _ _ hx ↦ hx.elim⟩
      · set m : ℝ := sInf K
        have hm_mem : m ∈ K := hK.sInf_mem hKne
        have hm_pos : 0 < m := hKJ hm_mem
        refine ⟨fun u ↦ wyd32Weight u * (m + u ^ 2)⁻¹,
          (wyd32_integrable_and_integral hm_pos).1, Eventually.of_forall fun u x hxK ↦ ?_⟩
        have hmx : m ≤ x := csInf_le hK.bddBelow hxK
        have hw : 0 ≤ wyd32Weight u := by
          rw [wyd32Weight]
          positivity
        have hden : 0 < m + u ^ 2 := add_pos_of_pos_of_nonneg hm_pos (sq_nonneg u)
        have hinv : (x + u ^ 2)⁻¹ ≤ (m + u ^ 2)⁻¹ :=
          inv_anti₀ hden (add_le_add_left hmx _)
        rw [wyd32Kernel, abs_mul, abs_neg, abs_of_nonneg hw,
          abs_of_nonneg (inv_nonneg.mpr (hden.le.trans (add_le_add_left hmx _)))]
        exact mul_le_mul_of_nonneg_left hinv hw
    have hint_om := ContinuousLinearMap.isOperatorMonotoneOn_integral
      (volume.restrict (Set.Ioi (0 : ℝ))) hcont_each hg hcont_int hmeas hbdd
    exact isOperatorMonotoneOn_congr
      (fun x hx ↦ (wyd32_integrable_and_integral hx).2) hint_om
  · have hx0 : 0 < x := hx
    rw [kappaWYD_three_halves_eq_sqrt hx0, kappaWYD_three_halves_eq_sqrt (inv_pos.mpr hx0),
      Real.sqrt_inv x]
    set s : ℝ := √x
    have hs : 0 < s := Real.sqrt_pos.mpr hx0
    have hs_sq : s ^ 2 = x := Real.sq_sqrt hx0.le
    rw [← hs_sq]
    have h1s : 1 + s ≠ 0 := by positivity
    have h1sinv : 1 + s⁻¹ ≠ 0 := by positivity
    field_simp [hs.ne', h1s, h1sinv]
    ring

/-- Identification $\kappa_{2}^{\mathrm{WYD}}(x) = \kappa_{\max}(x)$ for all $x > 0$
(`arXiv:1904.06562`, §2.2). -/
theorem kappaWYD_two_eq_kappaMax {x : ℝ} (hx : 0 < x) : kappaWYD 2 x = kappaMax x := by
  by_cases hx1 : x = 1
  · subst hx1
    rw [kappaWYD_one]
    norm_num [kappaMax_apply]
  · rw [kappaWYD_apply]
    split_ifs
    rw [kappaMax_apply]
    have h2 : x ^ (2 : ℝ) = x ^ (2 : ℕ) := Real.rpow_two x
    have hn1 : x ^ (1 - (2 : ℝ)) = x⁻¹ := by
      rw [show (1 - (2 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
    rw [h2, hn1]
    have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
    field_simp [hx.ne', h1x]
    ring

/-- The Wigner–Yanase–Dyson weight $\kappa_{2}^{\mathrm{WYD}}$ belongs to $\mathcal{K}$
(`arXiv:1904.06562`, §2.2). -/
theorem isOperatorKappa_kappaWYD_two : IsOperatorKappa (kappaWYD 2) := by
  have hmax := isOperatorKappa_kappaMax
  rw [isOperatorKappa_iff] at hmax ⊢
  refine ⟨fun x hx ↦ ?_, ?_, kappaWYD_one 2, fun x hx ↦ ?_⟩
  · rw [kappaWYD_two_eq_kappaMax hx]
    exact hmax.1 x hx
  · refine isOperatorMonotoneOn_congr (fun x hx ↦ ?_) hmax.2.1
    dsimp only [Pi.neg_apply]
    rw [kappaWYD_two_eq_kappaMax hx]
  · have hx0 : 0 < x := hx
    rw [kappaWYD_two_eq_kappaMax hx0, kappaWYD_two_eq_kappaMax (inv_pos.mpr hx0)]
    exact hmax.2.2.2 x hx

/-- Pointwise comparison $\kappa_{1/2}(x) \le \kappa_{2}^{\mathrm{WYD}}(x)$ for all $x > 0$
(`arXiv:1904.06562`, §2.2). -/
theorem kappaHalf_le_kappaWYD_two {x : ℝ} (hx : 0 < x) : kappaHalf x ≤ kappaWYD 2 x := by
  rw [kappaWYD_two_eq_kappaMax hx]
  exact kappaHalf_le_kappaMax hx

end Papers.arxiv_1904_06562
