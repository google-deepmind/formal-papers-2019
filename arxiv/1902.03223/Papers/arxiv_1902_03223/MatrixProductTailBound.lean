module

/-
Copyright (c) 2026 Minchan Jeong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bienstock, Minchan Jeong, Apurv
   Shukla, Se-Young Yun, "Robust Streaming PCA", arXiv:1902.03223 (v4),
   https://arxiv.org/abs/1902.03223. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MatrixProductTail
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concentration of near-identity matrix products

Lemma 22 of arXiv:1902.03223v4, using the genuine independent matrix product and
its Bochner expectation. The paper's standing `p > 2k ≥ 2` implies `p ≥ 3`.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator ENNReal

/-- Product-growth envelope for a block with `B` near-identity factors. -/
theorem near_identity_growth_le_exp {B : ℕ} (hB : 0 < B) {a : ℝ} (ha : 0 ≤ a) :
    (1 + a / B) ^ B ≤ Real.exp a := by
  have hBreal : (0 : ℝ) < B := by exact_mod_cast hB
  calc
    (1 + a / B) ^ B ≤ (Real.exp (a / B)) ^ B :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (a / B)]) B
    _ = Real.exp a := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp

/-- Source Lemma 22 before choosing the failure probability: independent bounded
perturbations of the identity satisfy the advertised sub-Gaussian product tail. -/
theorem near_identity_product_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p B : ℕ} (hp : 3 ≤ p) (hB : 0 < B)
    (Z : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ)
    (hind : iIndepFun (fun i : Fin B ↦ Z i) μ)
    (hZint : ∀ i < B, Integrable (Z i) μ) {a M u : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hmean : ∀ i < B, ‖∫ ω, Z i ω ∂μ‖ ≤ a)
    (hdev : ∀ i < B, ∀ᵐ ω ∂μ, ‖Z i ω - ∫ ω', Z i ω' ∂μ‖ ≤ M)
    (hu : 0 ≤ u) (hue : u ≤ Real.exp 1) :
    μ.real {ω | Real.exp a * u <
      ‖Matrix.reverseProd (fun i ↦ 1 + (B : ℝ)⁻¹ • Z i ω) B -
        ∫ ω', Matrix.reverseProd (fun i ↦ 1 + (B : ℝ)⁻¹ • Z i ω') B ∂μ‖} ≤
      (p : ℝ) * Real.exp (-u ^ 2 / (2 * Real.exp 1 ^ 2 * (M ^ 2 / B))) := by
  have hBreal : (0 : ℝ) < B := by exact_mod_cast hB
  let _ : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  let Y : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ := fun i ω ↦ 1 + (B : ℝ)⁻¹ • Z i ω
  have hYind : iIndepFun (fun i : Fin B ↦ Y i) μ :=
    hind.comp (fun _ A ↦ 1 + (B : ℝ)⁻¹ • A) (fun _ ↦ by fun_prop)
  have hZsmul : ∀ i < B, Integrable (fun ω ↦ (B : ℝ)⁻¹ • Z i ω) μ := by
    intro i hi
    exact (hZint i hi).fun_smul_eNorm (B : ℝ)⁻¹
  have hYint : ∀ i < B, Integrable (Y i) μ :=
    fun i hi ↦ (integrable_const _).add (hZsmul i hi)
  have hYmean : ∀ i < B, ∫ ω, Y i ω ∂μ = 1 + (B : ℝ)⁻¹ • ∫ ω, Z i ω ∂μ := by
    intro i hi
    dsimp [Y]
    rw [integral_add (integrable_const _) (hZsmul i hi),
      integral_const, integral_smul, probReal_univ, one_smul]
  have hmean_bound : ∀ i < B, ‖∫ ω, Y i ω ∂μ‖ ≤ 1 + a / B := by
    intro i hi
    rw [hYmean i hi]
    have hone : ‖(1 : Matrix (Fin p) (Fin p) ℝ)‖ ≤ 1 := (norm_one : ‖(1 : Matrix _ _ ℝ)‖ = 1).le
    calc
      _ ≤ ‖(1 : Matrix (Fin p) (Fin p) ℝ)‖ + ‖(B : ℝ)⁻¹ • ∫ ω, Z i ω ∂μ‖ := norm_add_le _ _
      _ ≤ 1 + a / B := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hBreal)]
        have h := mul_le_mul_of_nonneg_left (hmean i hi) (inv_nonneg.mpr hBreal.le)
        simpa only [div_eq_mul_inv, mul_comm] using add_le_add hone h
  have hdev_bound : ∀ i < B, ∀ᵐ ω ∂μ,
      ‖Y i ω - ∫ ω', Y i ω' ∂μ‖ ≤ M / B := by
    intro i hi
    filter_upwards [hdev i hi] with ω hω
    rw [hYmean i hi]
    change ‖(1 + (B : ℝ)⁻¹ • Z i ω) -
      (1 + (B : ℝ)⁻¹ • ∫ ω', Z i ω' ∂μ)‖ ≤ M / B
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hBreal)]
    simpa only [div_eq_mul_inv, mul_comm] using
      mul_le_mul_of_nonneg_left hω (inv_nonneg.mpr hBreal.le)
  have htail := measureReal_norm_reverseProd_sub_ge_le_of_one_le hYind hYint
    (m := fun _ ↦ 1 + a / B) (σ := fun _ ↦ M / B)
    (fun _ _ ↦ le_add_of_nonneg_right (div_nonneg ha hBreal.le))
    (fun _ _ ↦ div_nonneg hM hBreal.le)
    hmean_bound hdev_bound hu hue
  have hsum : (∑ i ∈ Finset.range B, (M / (B : ℝ)) ^ 2) = M ^ 2 / B := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have hdim : max (p : ℝ) (Real.exp 1) = p := by
    apply max_eq_left
    have hpReal : (3 : ℝ) ≤ p := by exact_mod_cast hp
    exact Real.exp_one_lt_three.le.trans hpReal
  simp only [Finset.prod_const, Finset.card_range, Fintype.card_fin, hsum, hdim] at htail
  have hfactor := near_identity_growth_le_exp hB ha
  have hsub : {ω | Real.exp a * u <
      ‖Matrix.reverseProd (fun i ↦ Y i ω) B - ∫ ω', Matrix.reverseProd (fun i ↦ Y i ω') B ∂μ‖} ⊆
      {ω | (1 + a / B) ^ B * u ≤ ‖Matrix.reverseProd (fun i ↦ Y i ω) B -
        Matrix.reverseProd (fun i ↦ ∫ ω', Y i ω' ∂μ) B‖} := by
    intro ω hω
    rw [← (integral_reverseProd_eq hYind hYint).2]
    exact (mul_le_mul_of_nonneg_right hfactor hu).trans hω.le
  exact (measureReal_mono hsub).trans htail

/-- Lemma 22 with the source's chosen failure probability and exact square-root
threshold. The entire matrix product is centered by its actual expectation. -/
theorem near_identity_product_failure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p B : ℕ} (hp : 3 ≤ p) (hB : 0 < B)
    (Z : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ)
    (hind : iIndepFun (fun i : Fin B ↦ Z i) μ)
    (hZint : ∀ i < B, Integrable (Z i) μ) {a M π₀ : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hmean : ∀ i < B, ‖∫ ω, Z i ω ∂μ‖ ≤ a)
    (hdev : ∀ i < B, ∀ᵐ ω ∂μ, ‖Z i ω - ∫ ω', Z i ω' ∂μ‖ ≤ M)
    (hπ₀ : (p : ℝ) * Real.exp (-(B : ℝ) / (2 * M ^ 2)) ≤ π₀) :
    μ.real {ω | Real.exp a *
        Real.sqrt ((2 * Real.exp 1 ^ 2 * M ^ 2 / B) * Real.log ((p : ℝ) / π₀)) <
      ‖Matrix.reverseProd (fun i ↦ 1 + (B : ℝ)⁻¹ • Z i ω) B -
        ∫ ω', Matrix.reverseProd (fun i ↦ 1 + (B : ℝ)⁻¹ • Z i ω') B ∂μ‖} ≤ π₀ := by
  by_cases hπ₀one : 1 ≤ π₀
  · have hprob : μ.real {ω | Real.exp a *
        Real.sqrt ((2 * Real.exp 1 ^ 2 * M ^ 2 / B) * Real.log ((p : ℝ) / π₀)) <
        ‖Matrix.reverseProd (fun i ↦ 1 + (B : ℝ)⁻¹ • Z i ω) B -
          ∫ ω', Matrix.reverseProd (fun i ↦ 1 + (B : ℝ)⁻¹ • Z i ω') B ∂μ‖} ≤ 1 := by
      simp
    exact hprob.trans hπ₀one
  have hpReal : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hpPos : (0 : ℝ) < p := by linarith
  have hBreal : (0 : ℝ) < B := by exact_mod_cast hB
  have hπ₀pos : 0 < π₀ := (mul_pos hpPos (Real.exp_pos _)).trans_le hπ₀
  have hπ₀lt : π₀ < 1 := not_le.mp hπ₀one
  have hMpos : 0 < M := by
    by_contra hn
    have hz : M = 0 := le_antisymm (not_lt.mp hn) hM
    simp only [hz, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, div_zero, Real.exp_zero, mul_one] at hπ₀
    linarith
  have hlog0 : 0 ≤ Real.log ((p : ℝ) / π₀) := by
    apply Real.log_nonneg
    exact (one_le_div hπ₀pos).mpr (by linarith)
  have hlogLe : Real.log ((p : ℝ) / π₀) ≤ (B : ℝ) / (2 * M ^ 2) := by
    have he : Real.exp (-(B : ℝ) / (2 * M ^ 2)) ≤ π₀ / p :=
      (le_div_iff₀ hpPos).mpr (by simpa only [mul_comm] using hπ₀)
    have hl := Real.log_le_log (Real.exp_pos _) he
    rw [Real.log_exp, Real.log_div hπ₀pos.ne' hpPos.ne'] at hl
    rw [neg_div] at hl
    rw [Real.log_div hpPos.ne' hπ₀pos.ne']
    linarith
  let u := Real.sqrt ((2 * Real.exp 1 ^ 2 * M ^ 2 / B) * Real.log ((p : ℝ) / π₀))
  have hcoef : 0 ≤ 2 * Real.exp 1 ^ 2 * M ^ 2 / (B : ℝ) := by positivity
  have hue : u ≤ Real.exp 1 := by
    have hrad : (2 * Real.exp 1 ^ 2 * M ^ 2 / B) * Real.log ((p : ℝ) / π₀) ≤
        Real.exp 1 ^ 2 := by
      calc
        _ ≤ (2 * Real.exp 1 ^ 2 * M ^ 2 / B) * ((B : ℝ) / (2 * M ^ 2)) :=
          mul_le_mul_of_nonneg_left hlogLe hcoef
        _ = _ := by field_simp [hBreal.ne', hMpos.ne']
    exact (Real.sqrt_le_sqrt hrad).trans_eq (Real.sqrt_sq (Real.exp_pos 1).le)
  have hu2 : u ^ 2 = (2 * Real.exp 1 ^ 2 * M ^ 2 / B) * Real.log ((p : ℝ) / π₀) :=
    Real.sq_sqrt (mul_nonneg hcoef hlog0)
  have hexponent : -u ^ 2 / (2 * Real.exp 1 ^ 2 * (M ^ 2 / B)) =
      -Real.log ((p : ℝ) / π₀) := by
    rw [hu2]
    field_simp [hBreal.ne', hMpos.ne', (Real.exp_pos 1).ne']
  have htail := near_identity_product_tail hp hB Z hind hZint ha hM hmean hdev
    (Real.sqrt_nonneg _) hue
  rw [hexponent, Real.exp_neg, Real.exp_log (div_pos hpPos hπ₀pos)] at htail
  have hcancel : (p : ℝ) * ((p : ℝ) / π₀)⁻¹ = π₀ := by field_simp
  simpa only [hcancel] using htail

end

end

end Papers.arxiv_1902_03223
