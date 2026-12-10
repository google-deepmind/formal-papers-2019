module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bienstock, Minchan Jeong, Apurv
   Shukla, Se-Young Yun, "Robust Streaming PCA", arXiv:1902.03223 (v4),
   https://arxiv.org/abs/1902.03223. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Minchan Jeong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import PaperLib.Probability.Concentration.MatrixBernstein.Unbounded
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sub-exponential matrix Bernstein for block averages

Theorem 13 of arXiv:1902.03223v4 in its equivalent confidence-parameter form.
The canonical Klochkov–Zhivotovskiy inequality is applied to the genuine independent
symmetric summands. `max 2 V.intrinsicDim` also covers zero variance without dividing
by its norm. The universal constant is chosen before the dimensions and the law.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ENNReal

/-- Rescaling the matrix variance to a block average preserves the Bernstein
square-root term with the exact normalization by the block size. -/
theorem bernstein_sqrt_average {B : ℕ} (hB : 0 < B) {v V s : ℝ}
    (hV : 0 ≤ V) (hbound : V ≤ (B : ℝ) * v) (hs : 0 ≤ s) :
    Real.sqrt (V * s) / B ≤ Real.sqrt (v * s / B) := by
  have hBreal : (0 : ℝ) < B := by exact_mod_cast hB
  have hv : 0 ≤ v := by nlinarith
  have hrad : 0 ≤ v * s / B := by positivity
  have hsq : ((B : ℝ) * Real.sqrt (v * s / B)) ^ 2 = (B : ℝ) * v * s := by
    rw [mul_pow, Real.sq_sqrt hrad]
    field_simp
  apply (div_le_iff₀ hBreal).mpr
  calc
    Real.sqrt (V * s) ≤ Real.sqrt ((B : ℝ) * v * s) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hbound hs)
    _ = Real.sqrt (((B : ℝ) * Real.sqrt (v * s / B)) ^ 2) := congrArg Real.sqrt hsq.symm
    _ = Real.sqrt (v * s / B) * B := by
      rw [Real.sqrt_sq (mul_nonneg hBreal.le (Real.sqrt_nonneg _)), mul_comm]

/-- Sub-exponential matrix Bernstein for averages, with one absolute constant
valid for every dimension, independent sample, variance proxy, and confidence. -/
theorem exists_matrix_bernstein_average :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {p B : ℕ} (X : Fin B → Ω → Matrix (Fin p) (Fin p) ℝ)
        (V : Matrix (Fin p) (Fin p) ℝ) {v M : ℝ},
        0 < B → iIndepFun X μ → (∀ i, AEMeasurable (X i) μ) →
        (∀ i, ∀ᵐ ω ∂μ, (X i ω).IsSymm) → (∀ i, ∫ ω, X i ω ∂μ = 0) →
        V.PosSemidef → (∑ i : Fin B, ∫ ω, (X i ω) ^ 2 ∂μ) ≤ V →
        ‖V‖ ≤ (B : ℝ) * v → 0 ≤ M →
        MemOrliczPsi 1 (fun ω ↦ ⨆ i : Fin B, ‖X i ω‖) μ →
        psiOrliczNorm 1 (fun ω ↦ ⨆ i : Fin B, ‖X i ω‖) μ ≤ M →
        ∀ t : ℝ, 0 < t →
          1 - Real.exp (-t) ≤ μ.real {ω | ‖(B : ℝ)⁻¹ • ∑ i : Fin B, X i ω‖ ≤
            C * (Real.sqrt (v * (t + Real.log (max 2 V.intrinsicDim)) / B) +
              M * (t + Real.log (max 2 V.intrinsicDim)) / B)} := by
  obtain ⟨C, hC, hbern⟩ := Matrix.exists_unbounded_intrinsic_matrix_bernstein_of_var
  refine ⟨C, hC, fun {Ω} _ {μ} _ {p B} X V {v M} hB hind hXm hXsym hXmean hV hvar
    hvarnorm hM hMmem hMle t ht ↦ ?_⟩
  have hBreal : (0 : ℝ) < B := by exact_mod_cast hB
  have hlog : 0 < Real.log (max 2 V.intrinsicDim) :=
    Real.log_pos (by linarith [le_max_left (2 : ℝ) V.intrinsicDim])
  have hs : 0 ≤ t + Real.log (max 2 V.intrinsicDim) := by linarith
  have hsqrt := bernstein_sqrt_average hB (norm_nonneg V) hvarnorm hs
  refine (hbern hind hXm hXsym hXmean hV hvar hM hMmem hMle t ht).trans
    (measureReal_mono fun ω hω ↦ ?_)
  -- Membership in the confidence event unfolds to its defining norm inequality.
  change ‖∑ i : Fin B, X i ω‖ ≤
    C * (Real.sqrt (‖V‖ * (t + Real.log (max 2 V.intrinsicDim))) +
      M * (t + Real.log (max 2 V.intrinsicDim))) at hω
  -- The target event has the same definitional membership predicate.
  change ‖(B : ℝ)⁻¹ • ∑ i : Fin B, X i ω‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hBreal)]
  calc
    _ = ‖∑ i : Fin B, X i ω‖ / B := by rw [div_eq_mul_inv, mul_comm]
    _ ≤ (C * (Real.sqrt (‖V‖ * (t + Real.log (max 2 V.intrinsicDim))) +
        M * (t + Real.log (max 2 V.intrinsicDim)))) / B :=
      div_le_div_of_nonneg_right hω hBreal.le
    _ = C * (Real.sqrt (‖V‖ * (t + Real.log (max 2 V.intrinsicDim))) / B +
        M * (t + Real.log (max 2 V.intrinsicDim)) / B) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hsqrt le_rfl) hC.le

/-- The quadratic Bernstein exponent makes its confidence radius strictly smaller
than a positive target. Both scale terms are controlled by the same denominator. -/
theorem bernstein_confidence_radius_lt {C v M t : ℝ}
    (hC : 1 ≤ C) (hv : 0 ≤ v) (hM : 0 ≤ M) (ht : 0 < t)
    (hDpos : 0 < v + M * t) :
    let u := t ^ 2 / (16 * C ^ 2 * (v + M * t))
    C * (Real.sqrt (v * u) + M * u) < t := by
  have hCpos : 0 < C := by linarith
  let u := t ^ 2 / (16 * C ^ 2 * (v + M * t))
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  have hDu : (v + M * t) * u = t ^ 2 / (16 * C ^ 2) := by
    dsimp [u]
    field_simp [hDpos.ne', hCpos.ne']
  have hrad : v * u ≤ (t / (4 * C)) ^ 2 := by
    have hle := mul_le_mul_of_nonneg_right
      (show v ≤ v + M * t from le_add_of_nonneg_right (mul_nonneg hM ht.le)) hu
    rw [hDu] at hle
    convert hle using 1
    field_simp
    norm_num
  have hroot : Real.sqrt (v * u) ≤ t / (4 * C) :=
    (Real.sqrt_le_sqrt hrad).trans_eq (Real.sqrt_sq (by positivity))
  have hMu : M * u ≤ t / (16 * C ^ 2) := by
    have hle := mul_le_mul_of_nonneg_right (show M * t ≤ v + M * t by linarith) hu
    rw [hDu] at hle
    have heq : (t ^ 2 / (16 * C ^ 2)) / t = t / (16 * C ^ 2) := by field_simp
    rw [← heq]
    apply (le_div_iff₀ ht).mpr
    nlinarith
  have hle := mul_le_mul_of_nonneg_left (add_le_add hroot hMu) hCpos.le
  have heq : C * (t / (4 * C) + t / (16 * C ^ 2)) = t / 4 + t / (16 * C) := by
    field_simp
  rw [heq] at hle
  have hdiv : t / (16 * C) ≤ t / 16 :=
    div_le_div_of_nonneg_left ht.le (by norm_num) (by nlinarith)
  linarith

/-- Confidence-parameter Bernstein bounds imply the source's denominator-form
tail on its positive-denominator domain. The threshold event is non-strict,
including at zero when the variance scale is positive. -/
theorem bernstein_confidence_to_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Ω → ℝ} (hS : AEMeasurable S μ)
    {C v M r : ℝ} (hC : 1 ≤ C) (hv : 0 ≤ v) (hM : 0 ≤ M) (hr : 2 ≤ r)
    (hconf : ∀ s : ℝ, 0 < s → 1 - Real.exp (-s) ≤
      μ.real {ω | S ω ≤ C * (Real.sqrt (v * (s + Real.log r)) + M * (s + Real.log r))})
    {t : ℝ} (ht : 0 ≤ t) (hDpos : 0 < v + M * t) :
    μ.real {ω | t ≤ S ω} ≤ r * Real.exp (-(t ^ 2 / (16 * C ^ 2 * (v + M * t)))) := by
  have hCpos : 0 < C := by linarith
  have hrpos : 0 < r := by linarith
  have hprob : μ.real {ω | t ≤ S ω} ≤ 1 := by simp
  let u := t ^ 2 / (16 * C ^ 2 * (v + M * t))
  have hu : 0 ≤ u := by dsimp [u]; positivity
  by_cases hulog : u ≤ Real.log r
  · have hexp := Real.exp_le_exp.mpr (neg_le_neg hulog)
    have hone : r * Real.exp (-Real.log r) = 1 := by
      rw [Real.exp_neg, Real.exp_log hrpos, mul_inv_cancel₀ hrpos.ne']
    exact hprob.trans (hone.symm.trans_le (mul_le_mul_of_nonneg_left hexp hrpos.le))
  have hs : 0 < u - Real.log r := sub_pos.mpr (not_le.mp hulog)
  have hlogpos : 0 < Real.log r := Real.log_pos (by linarith)
  have htpos : 0 < t := by
    by_contra hn
    have htzero : t = 0 := le_antisymm (not_lt.mp hn) ht
    have huzero : u = 0 := by simp [u, htzero]
    linarith
  have hR := bernstein_confidence_radius_lt hC hv hM htpos hDpos
  have hconfidence := hconf (u - Real.log r) hs
  rw [sub_add_cancel] at hconfidence
  have hsum := measureReal_add_measureReal_compl₀ (μ := μ)
    (nullMeasurableSet_le hS
      (aemeasurable_const (b := C * (Real.sqrt (v * u) + M * u))))
  simp only [Set.compl_ofPred, not_le, probReal_univ] at hsum
  have htail : μ.real {ω | C * (Real.sqrt (v * u) + M * u) < S ω} ≤
      Real.exp (-(u - Real.log r)) := by linarith
  have hsub : {ω | t ≤ S ω} ⊆ {ω | C * (Real.sqrt (v * u) + M * u) < S ω} :=
    fun _ hω ↦ hR.trans_le hω
  have hexp : Real.exp (-(u - Real.log r)) = r * Real.exp (-u) := by
    rw [show -(u - Real.log r) = Real.log r + -u by ring,
      Real.exp_add, Real.exp_log hrpos]
  exact (measureReal_mono hsub).trans (htail.trans_eq hexp)

/-- Denominator form of source Theorem 13 for actual block averages. The
canonical effective-rank regularization also permits zero variance whenever the
combined denominator is positive. For nonzero variance its prefactor differs
from the source's effective rank by at most an absolute factor two. -/
theorem exists_matrix_bernstein_average_tail :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {p B : ℕ} (X : Fin B → Ω → Matrix (Fin p) (Fin p) ℝ)
        (V : Matrix (Fin p) (Fin p) ℝ) {v M : ℝ},
        0 < B → iIndepFun X μ → (∀ i, AEMeasurable (X i) μ) →
        (∀ i, ∀ᵐ ω ∂μ, (X i ω).IsSymm) → (∀ i, ∫ ω, X i ω ∂μ = 0) →
        V.PosSemidef → (∑ i : Fin B, ∫ ω, (X i ω) ^ 2 ∂μ) ≤ V →
        ‖V‖ ≤ (B : ℝ) * v → 0 ≤ M →
        MemOrliczPsi 1 (fun ω ↦ ⨆ i : Fin B, ‖X i ω‖) μ →
        psiOrliczNorm 1 (fun ω ↦ ⨆ i : Fin B, ‖X i ω‖) μ ≤ M →
        ∀ t : ℝ, 0 ≤ t → 0 < v + M * t →
          μ.real {ω | t ≤ ‖(B : ℝ)⁻¹ • ∑ i : Fin B, X i ω‖} ≤
            max 2 V.intrinsicDim * Real.exp (-((B : ℝ) * t ^ 2 / (c * (v + M * t)))) := by
  obtain ⟨C₀, hC₀, hconf⟩ := exists_matrix_bernstein_average
  let C := max 1 C₀
  have hC : 1 ≤ C := le_max_left _ _
  have hCpos : 0 < C := by linarith
  refine ⟨16 * C ^ 2, by positivity, fun {Ω} _ {μ} _ {p B} X V {v M} hB hind hXm
    hXsym hXmean hV hvar hvarnorm hM hMmem hMle t ht hDpos ↦ ?_⟩
  have hBreal : (0 : ℝ) < B := by exact_mod_cast hB
  have hv : 0 ≤ v := by nlinarith [norm_nonneg V]
  have hS : AEMeasurable (fun ω ↦ ‖(B : ℝ)⁻¹ • ∑ i : Fin B, X i ω‖) μ :=
    continuous_norm.measurable.comp_aemeasurable
      ((continuous_const_smul (B : ℝ)⁻¹).measurable.comp_aemeasurable
        (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hXm i))
  have hconfidence : ∀ s : ℝ, 0 < s → 1 - Real.exp (-s) ≤
      μ.real {ω | ‖(B : ℝ)⁻¹ • ∑ i : Fin B, X i ω‖ ≤
        C * (Real.sqrt ((v / B) * (s + Real.log (max 2 V.intrinsicDim))) +
          (M / B) * (s + Real.log (max 2 V.intrinsicDim)))} := by
    intro s hs
    refine (hconf X V hB hind hXm hXsym hXmean hV hvar hvarnorm hM hMmem hMle s hs).trans
      (measureReal_mono fun ω hω ↦ ?_)
    have hlog : 0 < Real.log (max 2 V.intrinsicDim) :=
      Real.log_pos (by linarith [le_max_left (2 : ℝ) V.intrinsicDim])
    have hnn : 0 ≤ Real.sqrt (v * (s + Real.log (max 2 V.intrinsicDim)) / B) +
        M * (s + Real.log (max 2 V.intrinsicDim)) / B := by positivity
    have hle := hω.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C₀) hnn)
    -- Expose membership in the enlarged confidence event.
    change ‖(B : ℝ)⁻¹ • ∑ i : Fin B, X i ω‖ ≤ _
    simpa only [div_mul_eq_mul_div] using hle
  have hDscaled : 0 < v / (B : ℝ) + M / B * t := by
    rw [show v / (B : ℝ) + M / B * t = (v + M * t) / B by ring]
    exact div_pos hDpos hBreal
  have htail := bernstein_confidence_to_tail hS hC (div_nonneg hv hBreal.le)
    (div_nonneg hM hBreal.le) (le_max_left 2 V.intrinsicDim) hconfidence ht hDscaled
  have hexponent : t ^ 2 / (16 * C ^ 2 * (v / B + M / B * t)) =
      (B : ℝ) * t ^ 2 / (16 * C ^ 2 * (v + M * t)) := by
    rw [show v / (B : ℝ) + M / B * t = (v + M * t) / B by ring,
      ← mul_div_assoc, div_div_eq_mul_div]
    ring
  simpa only [hexponent] using htail

/-- The paper's `C r` prefactor, with `C = 2`, for the nonzero-variance setting
where the effective rank is defined by division by a positive operator norm. -/
theorem exists_matrix_bernstein_average_tail_nonzero :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {p B : ℕ} (X : Fin B → Ω → Matrix (Fin p) (Fin p) ℝ)
        (V : Matrix (Fin p) (Fin p) ℝ) {v M : ℝ},
        0 < B → iIndepFun X μ → (∀ i, AEMeasurable (X i) μ) →
        (∀ i, ∀ᵐ ω ∂μ, (X i ω).IsSymm) → (∀ i, ∫ ω, X i ω ∂μ = 0) →
        V.PosSemidef → V ≠ 0 → (∑ i : Fin B, ∫ ω, (X i ω) ^ 2 ∂μ) ≤ V →
        ‖V‖ ≤ (B : ℝ) * v → 0 ≤ M →
        MemOrliczPsi 1 (fun ω ↦ ⨆ i : Fin B, ‖X i ω‖) μ →
        psiOrliczNorm 1 (fun ω ↦ ⨆ i : Fin B, ‖X i ω‖) μ ≤ M →
        ∀ t : ℝ, 0 ≤ t →
          μ.real {ω | t ≤ ‖(B : ℝ)⁻¹ • ∑ i : Fin B, X i ω‖} ≤
            2 * V.intrinsicDim * Real.exp (-((B : ℝ) * t ^ 2 / (c * (v + M * t)))) := by
  obtain ⟨c, hc, htail⟩ := exists_matrix_bernstein_average_tail
  refine ⟨c, hc, fun {Ω} _ {μ} _ {p B} X V {v M} hB hind hXm hXsym hXmean hV hVzero
    hvar hvarnorm hM hMmem hMle t ht ↦ ?_⟩
  have hr := hV.one_le_intrinsicDim_of_ne_zero hVzero
  have hmax : max 2 V.intrinsicDim ≤ 2 * V.intrinsicDim := max_le (by linarith) (by linarith)
  have hv : 0 < v := by
    have hVpos := norm_pos_iff.mpr hVzero
    have hBreal : (0 : ℝ) < B := by exact_mod_cast hB
    nlinarith
  have hDpos := add_pos_of_pos_of_nonneg hv (mul_nonneg hM ht)
  exact (htail X V hB hind hXm hXsym hXmean hV hvar hvarnorm hM hMmem hMle
    t ht hDpos).trans
    (mul_le_mul_of_nonneg_right hmax (Real.exp_pos _).le)

end

end

end Papers.arxiv_1902_03223
