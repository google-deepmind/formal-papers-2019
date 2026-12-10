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

public import Papers.arxiv_1902_03223.PackedPaths

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian hard families in the paper's actual statistical model

The packing, orthonormal paths, temporal admissibility, terminal separation,
and observation-law KL bounds are all constructed here. The remaining scalar
budget conditions are discharged for the paper's rates in the final assembly.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal Matrix Matrix.Norms.Frobenius

private theorem log_packing_le {m N : ℕ} (hcard : 2 ^ m ≤ N) :
    Real.log ((2 : ℝ) ^ m) ≤ Real.log N := by
  apply Real.log_le_log (pow_pos (by norm_num) m)
  exact_mod_cast hcard

/-- An explicit drifting Gaussian family yields a minimax lower bound once its
corrected scalar information budget fits inside one quarter of the log packing size. -/
theorem terminal_gaussian_packing_lower_bound (m q T : ℕ) (hm : 2 ≤ m) (hT : 0 < T)
    {ε duration δ Γ μ κ σ : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) (hd : 0 < duration)
    (hδ : 0 < δ) (hΓ : 0 ≤ Γ) (hμ : 1 ≤ μ) (hκ : 0 < κ)
    (hκsq : (8 : ℝ) / 3 ≤ κ ^ 2) (hσ : 0 < σ)
    (hdrift : δ * (6 * ε / duration) ≤ Γ)
    (hbudget : δ ^ 2 / (4 * σ ^ 2 * (σ ^ 2 + δ)) *
      min (T : ℝ) (duration + 1) * (2 * ε ^ 2) ≤ Real.log ((2 : ℝ) ^ m) / 4) :
    ENNReal.ofReal (3 * ε / 128) ≤
      iidPcaMinimaxRisk ((1 + m) + q) (1 + q) T δ Γ μ κ σ hT := by
  obtain ⟨N, hcard, M, hM, hsep⟩ := exists_oneDirection_packing m q (by omega) hε0 hε
  have hN : 4 ≤ N := by
    have hpow : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    omega
  let U : Fin N → Fin T → SignalMatrix ((1 + m) + q) (1 + q) :=
    fun i ↦ terminalFramePath q T duration (M i)
  let V : Fin T → SignalMatrix ((1 + m) + q) (1 + q) :=
    fun _ ↦ oneDirectionFrame q (0 : Matrix (Fin m) (Fin 1) ℝ)
  have hU : ∀ i t, (U i t).IsOrthonormalCols :=
    fun i t ↦ terminalFramePath_orthonormal q T hd (hM i) hε t
  have hV : ∀ t, (V t).IsOrthonormalCols := fun _ ↦
    Matrix.isOrthonormalCols_iff.mpr (oneDirectionFrame_zero_orthonormal m q)
  have hA : ∀ i, InTemporalUncertainty δ Γ μ (fun t ↦ Real.sqrt δ • U i t) :=
    fun i ↦ terminalFramePath_temporal q T hd (hM i) hε hδ.le hμ hdrift
  have hB : InTemporalUncertainty δ Γ μ (fun t ↦ Real.sqrt δ • V t) :=
    anchorFrame_temporal m q T hδ.le hΓ hμ
  let θ : Fin N → IidPCAParameter ((1 + m) + q) (1 + q) T δ Γ μ κ :=
    fun i ↦ gaussianIidPCAParameter (fun t ↦ Real.sqrt δ • U i t) (hA i) hκ hκsq
  let Q := (gaussianPCAParameter (fun t ↦ Real.sqrt δ • V t) hB hκ hκsq).law σ
  let β := δ ^ 2 / (4 * σ ^ 2 * (σ ^ 2 + δ)) *
    min (T : ℝ) (duration + 1) * (2 * ε ^ 2)
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hβbudget : β ≤ Real.log N / 4 :=
    hbudget.trans (div_le_div_of_nonneg_right (log_packing_le hcard) (by norm_num))
  have hseparation : ∀ i j, i ≠ j → (3 / 16 : ℝ) * ε ≤
      ‖signalProjection ((θ i).val.signal (terminalIndex T hT)) -
        signalProjection ((θ j).val.signal (terminalIndex T hT))‖ := by
    intro i j hij
    simp only [θ, gaussianIidPCAParameter_val, gaussianPCAParameter_signal]
    rw [isotropic_projection_distance (hU i _) (hU j _) hδ]
    simpa only [U, terminalFramePath_terminal] using hsep i j hij
  have hkl : ∀ i, klDiv ((θ i).val.law σ) Q ≤ ENNReal.ofReal β := by
    intro i
    simp only [θ, gaussianIidPCAParameter_val, Q]
    rw [klDiv_isotropic_gaussian_paths (U i) V (hU i) hV (hA i) hB hδ.le hσ hκ hκsq]
    apply ENNReal.ofReal_le_ofReal
    have hsum := terminalFramePath_anchor_sum_le q T hd (hM i) hε
    have hcoeff : 0 ≤ δ ^ 2 / (4 * σ ^ 2 * (σ ^ 2 + δ)) := by positivity
    have h := mul_le_mul_of_nonneg_left hsum hcoeff
    simpa only [U, V, β, mul_assoc] using h
  have h := iidPcaMinimaxRisk_ge_separation_div_eight hT hδ hN θ
    (by positivity : 0 ≤ (3 / 16 : ℝ) * ε) hβ hβbudget hseparation Q hkl
  have heq : ((3 / 16 : ℝ) * ε) / 8 = 3 * ε / 128 := by ring
  rwa [heq] at h

/-- A constant orthonormal signal path belongs to the temporal uncertainty set. -/
theorem constantFrame_temporal {p k T : ℕ} {U : SignalMatrix p k}
    (hU : U.IsOrthonormalCols) (hk : 0 < k) {δ Γ μ : ℝ}
    (hδ : 0 ≤ δ) (hΓ : 0 ≤ Γ) (hμ : 1 ≤ μ) :
    InTemporalUncertainty δ Γ μ (fun _ : Fin T ↦ Real.sqrt δ • U) := by
  apply isotropic_inTemporalUncertainty (fun _ ↦ hU) hk hδ hμ
  intro t u htu
  simpa using hΓ

/-- For stationary isotropic Gaussian signals, a one-step projector bound accumulates
linearly over the actual independent observation law. -/
private theorem stationary_isotropic_gaussian_kl_le {p k T : ℕ}
    {U V : SignalMatrix p k} (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    {δ Γ μ κ σ b : ℝ}
    (hA : InTemporalUncertainty δ Γ μ (fun _ : Fin T ↦ Real.sqrt δ • U))
    (hB : InTemporalUncertainty δ Γ μ (fun _ : Fin T ↦ Real.sqrt δ • V))
    (hδ : 0 ≤ δ) (hσ : 0 < σ) (hκ : 0 < κ) (hκsq : (8 : ℝ) / 3 ≤ κ ^ 2)
    (hbound : ‖U * Uᵀ - V * Vᵀ‖ ^ 2 ≤ b) :
    klDiv ((gaussianPCAParameter _ hA hκ hκsq).law σ)
        ((gaussianPCAParameter _ hB hκ hκsq).law σ) ≤
      ENNReal.ofReal (δ ^ 2 / (4 * σ ^ 2 * (σ ^ 2 + δ)) * (T : ℝ) * b) := by
  rw [klDiv_isotropic_gaussian_paths (fun _ ↦ U) (fun _ ↦ V)
    (fun _ ↦ hU) (fun _ ↦ hV) hA hB hδ hσ hκ hκsq]
  apply ENNReal.ofReal_le_ofReal
  have hcoeff : 0 ≤ δ ^ 2 / (4 * σ ^ 2 * (σ ^ 2 + δ)) := by positivity
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_assoc] using
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg T)) hcoeff

/-- The stationary Gaussian family supplies the finite-sample part, including zero drift. -/
theorem stationary_gaussian_packing_lower_bound (m q T : ℕ) (hm : 2 ≤ m) (hT : 0 < T)
    {ε δ Γ μ κ σ : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 4)
    (hδ : 0 < δ) (hΓ : 0 ≤ Γ) (hμ : 1 ≤ μ) (hκ : 0 < κ)
    (hκsq : (8 : ℝ) / 3 ≤ κ ^ 2) (hσ : 0 < σ)
    (hbudget : δ ^ 2 / (4 * σ ^ 2 * (σ ^ 2 + δ)) *
      (T : ℝ) * (2 * ε ^ 2) ≤ Real.log ((2 : ℝ) ^ m) / 4) :
    ENNReal.ofReal (3 * ε / 128) ≤
      iidPcaMinimaxRisk ((1 + m) + q) (1 + q) T δ Γ μ κ σ hT := by
  obtain ⟨N, hcard, M, hM, hsep⟩ := exists_oneDirection_packing m q (by omega) hε0 hε
  have hN : 4 ≤ N := by
    have hpow : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    omega
  let U : Fin N → SignalMatrix ((1 + m) + q) (1 + q) := fun i ↦ oneDirectionFrame q (M i)
  let V : SignalMatrix ((1 + m) + q) (1 + q) :=
    oneDirectionFrame q (0 : Matrix (Fin m) (Fin 1) ℝ)
  have hU : ∀ i, (U i).IsOrthonormalCols := by
    intro i
    apply Matrix.isOrthonormalCols_iff.mpr
    simpa only [one_smul] using oneDirectionFrame_scaled_orthonormal q (hM i) hε
      (a := 1) (by norm_num) le_rfl
  have hV : V.IsOrthonormalCols :=
    Matrix.isOrthonormalCols_iff.mpr (oneDirectionFrame_zero_orthonormal m q)
  have hA : ∀ i, InTemporalUncertainty δ Γ μ
      (fun _ : Fin T ↦ Real.sqrt δ • U i) :=
    fun i ↦ constantFrame_temporal (hU i) (by omega) hδ.le hΓ hμ
  have hB : InTemporalUncertainty δ Γ μ (fun _ : Fin T ↦ Real.sqrt δ • V) :=
    constantFrame_temporal hV (by omega) hδ.le hΓ hμ
  let θ : Fin N → IidPCAParameter ((1 + m) + q) (1 + q) T δ Γ μ κ :=
    fun i ↦ gaussianIidPCAParameter (fun _ ↦ Real.sqrt δ • U i) (hA i) hκ hκsq
  let Q := (gaussianPCAParameter (fun _ ↦ Real.sqrt δ • V) hB hκ hκsq).law σ
  let β := δ ^ 2 / (4 * σ ^ 2 * (σ ^ 2 + δ)) * (T : ℝ) * (2 * ε ^ 2)
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hβbudget : β ≤ Real.log N / 4 :=
    hbudget.trans (div_le_div_of_nonneg_right (log_packing_le hcard) (by norm_num))
  have hseparation : ∀ i j, i ≠ j → (3 / 16 : ℝ) * ε ≤
      ‖signalProjection ((θ i).val.signal (terminalIndex T hT)) -
        signalProjection ((θ j).val.signal (terminalIndex T hT))‖ := by
    intro i j hij
    simp only [θ, gaussianIidPCAParameter_val, gaussianPCAParameter_signal]
    rw [isotropic_projection_distance (hU i) (hU j) hδ]
    exact hsep i j hij
  have hkl : ∀ i, klDiv ((θ i).val.law σ) Q ≤ ENNReal.ofReal β := by
    intro i
    simp only [θ, gaussianIidPCAParameter_val, Q]
    apply stationary_isotropic_gaussian_kl_le (hU i) hV (hA i) hB hδ.le hσ hκ hκsq
    simpa only [one_smul] using oneDirectionFrame_anchor_bound q (hM i) hε
      (a := 1) (by norm_num) le_rfl
  have h := iidPcaMinimaxRisk_ge_separation_div_eight hT hδ hN θ
    (by positivity : 0 ≤ (3 / 16 : ℝ) * ε) hβ hβbudget hseparation Q hkl
  have heq : ((3 / 16 : ℝ) * ε) / 8 = 3 * ε / 128 := by ring
  rwa [heq] at h

end

end

end Papers.arxiv_1902_03223
