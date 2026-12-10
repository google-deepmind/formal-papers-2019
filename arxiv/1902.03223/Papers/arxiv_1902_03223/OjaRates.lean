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

public import Papers.arxiv_1902_03223.UpperBoundRates
public import Papers.arxiv_1902_03223.OjaBlockBound
public import Papers.arxiv_1902_03223.RatioBounds

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer block budgets for the actual Oja iteration

The retained conditioning bias is included explicitly. The chosen budget also
reserves enough drift to apply the common amplification theorem to the actual
powered covariance gap. All hypotheses below are numerical parameter conditions.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

/-- The stochastic scale under the square root in the finite Oja product bound. -/
def ojaVarianceScale (p k T : ℕ) (K κ δ μ σ : ℝ) : ℝ :=
  2 * Real.exp 1 ^ 2 * ojaCenteredNormScale p k T K κ δ μ σ ^ 2 *
    Real.log ((p : ℝ) * (T : ℝ) ^ 2)

theorem ojaVarianceScale_def (p k T : ℕ) (K κ δ μ σ : ℝ) :
    ojaVarianceScale p k T K κ δ μ σ =
      2 * Real.exp 1 ^ 2 * ojaCenteredNormScale p k T K κ δ μ σ ^ 2 *
        Real.log ((p : ℝ) * (T : ℝ) ^ 2) := by rfl

/-- Positive signal strength and a nontrivial dimension give a positive product weight. -/
theorem ojaVarianceScale_pos {p k T : ℕ} {K κ δ μ σ : ℝ}
    (hp : 1 < p) (hT : 0 < T) (hδ : 0 < δ) (hμ : 1 ≤ μ) :
    0 < ojaVarianceScale p k T K κ δ μ σ := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hlog : 0 < Real.log ((p : ℝ) * (T : ℝ) ^ 2) :=
    Real.log_pos (hpR.trans_le
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hT1)))
  have hM := ojaCenteredNormScale_pos (p := p) (k := k) (T := T) (K := K) (κ := κ)
    (σ := σ) hδ hμ
  rw [ojaVarianceScale_def]
  positivity

/-- A finite error budget with an explicit reserve for temporal eigenspace drift. -/
def ojaBudget (a b w Γ : ℝ) (B : ℕ) : ℝ :=
  Real.exp (a + b) * (2 * Real.sqrt (w / B) + 3 * (B : ℝ) * Γ + 2 * b)

theorem ojaBudget_def (a b w Γ : ℝ) (B : ℕ) :
    ojaBudget a b w Γ B =
      Real.exp (a + b) * (2 * Real.sqrt (w / B) + 3 * (B : ℝ) * Γ + 2 * b) := by rfl

/-- The padded budget dominates the error radius of the actual coordinate model. -/
theorem ojaBlockErrorRadius_le_ojaBudget (p k T B : ℕ) (K κ δ μ σ : ℝ)
    {Γ : ℝ} (ha : 0 ≤ μ * δ + σ ^ 2) (hΓ : 0 ≤ Γ) :
    ojaBlockErrorRadius p k T B K κ δ Γ μ σ ≤
      ojaBudget (μ * δ + σ ^ 2) (ojaBiasScale p k T K κ δ μ σ)
        (ojaVarianceScale p k T K κ δ μ σ) Γ B := by
  have hb : 0 ≤ ojaBiasScale p k T K κ δ μ σ := by
    rw [ojaBiasScale_def]
    exact ojaTruncationBias_nonneg ha p T
  have hlogarg : (p : ℝ) / (1 / (T : ℝ) ^ 2) = (p : ℝ) * (T : ℝ) ^ 2 := by
    simp only [div_eq_mul_inv, one_mul, inv_inv]
  rw [ojaBlockErrorRadius_def, ojaStochasticRadius_def, ojaBudget_def,
    ojaVarianceScale_def, hlogarg]
  have heq (u v : ℝ) : (u / B) * v = u * v / B := by ring
  rw [heq]
  have hd : 0 ≤ (B : ℝ) * Γ := mul_nonneg (Nat.cast_nonneg B) hΓ
  have hs := Real.sqrt_nonneg
    (2 * Real.exp 1 ^ 2 * ojaCenteredNormScale p k T K κ δ μ σ ^ 2 *
      Real.log ((p : ℝ) * (T : ℝ) ^ 2) / B)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

theorem ojaBudget_pos {a b w Γ : ℝ} {B : ℕ}
    (hb : 0 ≤ b) (hw : 0 < w) (hΓ : 0 ≤ Γ) (hB : 0 < B) :
    0 < ojaBudget a b w Γ B := by
  rw [ojaBudget_def]
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hs : 0 < Real.sqrt (w / B) := Real.sqrt_pos.mpr (div_pos hw hBR)
  positivity

/-- Any desired finite minimum block length follows from a cubic scalar condition. -/
theorem balancedBlockLength_ge_of_cubic {w Γ m : ℝ}
    (hw : 0 < w) (hΓ : 0 < Γ) (hsize : Γ ^ 2 * m ^ 3 ≤ w) :
    m ≤ (balancedBlockLength w Γ : ℝ) := by
  have hcube : (Γ * m) ^ 3 ≤ Γ * w := by
    have h := mul_le_mul_of_nonneg_left hsize hΓ.le
    nlinarith
  have hroot : Γ * m ≤ Real.signedCbrt (Γ * w) := by
    simpa only [Real.signedCbrt_cube] using Real.strictMono_signedCbrt.monotone hcube
  apply le_trans _ (balancedBlockLength_bounds hw hΓ).1
  apply (le_div_iff₀ hΓ).mpr
  nlinarith

/-- The actual product concentration block-size condition for the rounded optimizer. -/
theorem balancedBlockLength_oja_size {w Γ : ℝ} (hw : 0 < w) (hΓ : 0 < Γ)
    (hsize : Γ ^ 2 * w ^ 2 ≤ Real.exp 1 ^ 6) :
    w / Real.exp 1 ^ 2 ≤ (balancedBlockLength w Γ : ℝ) := by
  apply balancedBlockLength_ge_of_cubic hw hΓ
  have he : 0 < Real.exp 1 ^ 6 := by positivity
  have heq : Γ ^ 2 * (w / Real.exp 1 ^ 2) ^ 3 =
      Γ ^ 2 * w ^ 3 / Real.exp 1 ^ 6 := by ring
  rw [heq]
  apply (div_le_iff₀ he).mpr
  have h := mul_le_mul_of_nonneg_right hsize hw.le
  nlinarith

/-- The scalar balanced-size inequality gives the actual finite product-concentration block. -/
theorem balancedBlockLength_oja_model_size {p k T : ℕ} {K κ δ μ σ Γ : ℝ}
    (hw : 0 < ojaVarianceScale p k T K κ δ μ σ) (hΓ : 0 < Γ)
    (hsize : Γ ^ 2 * ojaVarianceScale p k T K κ δ μ σ ^ 2 ≤ Real.exp 1 ^ 6) :
    2 * ojaCenteredNormScale p k T K κ δ μ σ ^ 2 *
      Real.log ((p : ℝ) * (T : ℝ) ^ 2) ≤
        (balancedBlockLength (ojaVarianceScale p k T K κ δ μ σ) Γ : ℝ) := by
  have h := balancedBlockLength_oja_size hw hΓ hsize
  have heq : ojaVarianceScale p k T K κ δ μ σ / Real.exp 1 ^ 2 =
      2 * ojaCenteredNormScale p k T K κ δ μ σ ^ 2 *
        Real.log ((p : ℝ) * (T : ℝ) ^ 2) := by
    rw [ojaVarianceScale_def]
    field_simp
  rwa [heq] at h

/-- The integer block budget retains the bias and the source cube-root rate. -/
theorem balancedBlockLength_oja_budget {a b w Γ : ℝ}
    (hw : 0 < w) (hΓ : 0 < Γ) (hround : Γ ^ 2 ≤ w) :
    ojaBudget a b w Γ (balancedBlockLength w Γ) ≤
      Real.exp (a + b) * (8 * Real.signedCbrt (Γ * w) + 2 * b) := by
  rw [ojaBudget_def]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have h := balancedBlockLength_npm_budget hw hΓ (by norm_num : (0 : ℝ) ≤ 1) hround
  norm_num only [mul_one] at h
  linarith

/-- When the retained bias is below the cube-root term, it changes only the constant. -/
theorem balancedBlockLength_oja_budget_simplified {a b w Γ : ℝ}
    (hw : 0 < w) (hΓ : 0 < Γ) (hround : Γ ^ 2 ≤ w)
    (hbias : b ≤ Real.signedCbrt (Γ * w)) :
    ojaBudget a b w Γ (balancedBlockLength w Γ) ≤
      10 * Real.exp (a + b) * Real.signedCbrt (Γ * w) := by
  apply (balancedBlockLength_oja_budget hw hΓ hround).trans
  have he := Real.exp_pos (a + b)
  nlinarith

/-- An explicit cubic small-drift condition supplies the amplification budget. -/
theorem balancedBlockLength_oja_budget_le {a b w Γ δ : ℝ}
    (hw : 0 < w) (hΓ : 0 < Γ) (hround : Γ ^ 2 ≤ w)
    (hbias : b ≤ Real.signedCbrt (Γ * w))
    (hsmall : Γ * w ≤ (δ / (160 * Real.exp (a + b))) ^ 3) :
    ojaBudget a b w Γ (balancedBlockLength w Γ) ≤ δ / 16 := by
  have hr : Real.signedCbrt (Γ * w) ≤ δ / (160 * Real.exp (a + b)) := by
    simpa only [Real.signedCbrt_cube] using Real.strictMono_signedCbrt.monotone hsmall
  have hden : 0 < 160 * Real.exp (a + b) := by positivity
  have hprod := (le_div_iff₀ hden).mp hr
  apply (balancedBlockLength_oja_budget_simplified hw hΓ hround hbias).trans
  nlinarith

/-- The budget contains enough drift after the powered spectral gap is substituted. -/
theorem ojaBudget_drift_reserve {a b w Γ : ℝ} (B : ℕ)
    (hb : 0 ≤ b) (hΓ : 0 ≤ Γ) :
    (5 / 2 : ℝ) * Real.exp (a + b) * ((B : ℝ) * Γ) ≤ ojaBudget a b w Γ B := by
  rw [ojaBudget_def]
  have hd : 0 ≤ (B : ℝ) * Γ := mul_nonneg (Nat.cast_nonneg B) hΓ
  have hs := Real.sqrt_nonneg (w / B)
  have he := Real.exp_pos (a + b)
  nlinarith

/-- The same finite budget controls drift between neighboring endpoint eigenspaces. -/
theorem ojaBudget_block_drift_le {a b w Γ δ : ℝ} {B : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hΓ : 0 ≤ Γ)
    (hbudget : ojaBudget a b w Γ B ≤ δ / 16) : (B : ℝ) * Γ ≤ δ / 4 := by
  have hr := ojaBudget_drift_reserve (a := a) (w := w) B hb hΓ
  have he : 1 ≤ Real.exp (a + b) := Real.one_le_exp_iff.mpr (add_nonneg ha hb)
  have hd : 0 ≤ (B : ℝ) * Γ := mul_nonneg (Nat.cast_nonneg B) hΓ
  have hm := mul_le_mul_of_nonneg_right he hd
  nlinarith

/-- All common amplification hypotheses from the original Oja scalar budget and
the finite powered-gap inequalities. -/
theorem ojaBudget_amplification_regime {a b w Γ δ g noise : ℝ} {B : ℕ}
    (hδ : 0 < δ) (hB : 0 < B) (hb : 0 ≤ b) (hw : 0 < w) (hΓ : 0 ≤ Γ)
    (hgap : δ ≤ g) (hgapUpper : g ≤ δ * Real.exp (a + b))
    (hnoise : 0 ≤ noise) (hratio : (12 / 17 : ℝ) * noise ≤ g)
    (hbudget : ojaBudget a b w Γ B ≤ δ / 16) :
    AmplificationRegime g noise (ojaBudget a b w Γ B)
      (4 * ojaBudget a b w Γ B / g) (2 * ((B : ℝ) * Γ) / δ) := by
  have hg : 0 < g := hδ.trans_le hgap
  have hΛ := ojaBudget_pos (a := a) hb hw hΓ hB
  have hd : 0 ≤ (B : ℝ) * Γ := mul_nonneg (Nat.cast_nonneg B) hΓ
  refine ⟨hg, hnoise, div_pos (by positivity) hg,
    div_nonneg (by positivity) hδ.le, rfl, ?_, ?_, hratio⟩
  · linarith
  · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 5)).mpr
    rw [div_mul_eq_mul_div]
    apply (div_le_div_iff₀ hδ hg).mpr
    have hupper := mul_le_mul_of_nonneg_left hgapUpper hd
    have hreserve := mul_le_mul_of_nonneg_right
      (ojaBudget_drift_reserve (a := a) (w := w) B hb hΓ) hδ.le
    nlinarith

end

end

end Papers.arxiv_1902_03223
