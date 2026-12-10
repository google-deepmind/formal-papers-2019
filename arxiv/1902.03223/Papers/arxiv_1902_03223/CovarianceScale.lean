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

public import Papers.arxiv_1902_03223.Models

import TauCeti.Analysis.Matrix.Trace.Rank
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full-model covariance scales and temporal drift

The effective trace and operator scales are derived from the original temporal
uncertainty set. The proofs do not restrict the signal to isotropic spikes.
Long-interval drift follows from the genuine consecutive-index constraints.
-/

namespace Papers.arxiv_1902_03223

public section

open scoped Matrix

/-- The signal covariance operator scale is the source's largest singular-value bound. -/
theorem InTemporalUncertainty.signalCovariance_spectralNorm_le {p k T : ℕ}
    {δ Γ μ : ℝ} {A : Fin T → SignalMatrix p k} (hA : InTemporalUncertainty δ Γ μ A)
    (t : Fin T) : Matrix.spectralNorm (signalCovariance (A t)) ≤ μ * δ := by
  rw [← Matrix.singularValue_zero_eq_spectralNorm]
  exact hA.spectral_bound t

/-- The full observation covariance has operator scale at most `μδ+σ²`. -/
theorem InTemporalUncertainty.observationCovariance_spectralNorm_le {p k T : ℕ}
    {δ Γ μ : ℝ} {A : Fin T → SignalMatrix p k} (hA : InTemporalUncertainty δ Γ μ A)
    (σ : ℝ) (t : Fin T) :
    Matrix.spectralNorm (observationCovariance (A t) σ) ≤ μ * δ + σ ^ 2 := by
  have hI : (1 : Matrix (Fin p) (Fin p) ℝ).IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    simp
  rw [observationCovariance_def]
  apply (Matrix.spectralNorm_add_le _ _).trans
  apply add_le_add (hA.signalCovariance_spectralNorm_le t)
  rw [Matrix.spectralNorm_smul, abs_of_nonneg (sq_nonneg σ)]
  exact mul_le_of_le_one_right (sq_nonneg σ) hI.spectralNorm_le_one

open scoped Matrix.Norms.L2Operator in
/-- The signal covariance trace uses rank `k`, rather than the ambient dimension. -/
theorem InTemporalUncertainty.signalCovariance_trace_le {p k T : ℕ}
    {δ Γ μ : ℝ} {A : Fin T → SignalMatrix p k} (hA : InTemporalUncertainty δ Γ μ A)
    (t : Fin T) : (signalCovariance (A t)).trace ≤ (k : ℝ) * (μ * δ) := by
  have hrank : (signalCovariance (A t)).rank ≤ k := by
    rw [signalCovariance_def, Matrix.rank_self_mul_transpose]
    simpa using Matrix.rank_le_card_width (A t)
  have hrank' : ((signalCovariance (A t)).rank : ℝ) ≤ k := by exact_mod_cast hrank
  have htrace := Matrix.norm_trace_le_rank_mul_l2_opNorm (signalCovariance (A t))
  rw [Real.norm_eq_abs, ← Matrix.spectralNorm_eq_l2OpNorm] at htrace
  calc
    (signalCovariance (A t)).trace ≤ |(signalCovariance (A t)).trace| := le_abs_self _
    _ ≤ ((signalCovariance (A t)).rank : ℝ) *
        Matrix.spectralNorm (signalCovariance (A t)) := htrace
    _ ≤ (k : ℝ) * Matrix.spectralNorm (signalCovariance (A t)) :=
      mul_le_mul_of_nonneg_right hrank' (Matrix.spectralNorm_nonneg _)
    _ ≤ (k : ℝ) * (μ * δ) :=
      mul_le_mul_of_nonneg_left (hA.signalCovariance_spectralNorm_le t) (Nat.cast_nonneg k)

/-- The exact effective-trace scale in the source's concentration parameters. -/
theorem InTemporalUncertainty.observationCovariance_trace_le {p k T : ℕ}
    {δ Γ μ : ℝ} {A : Fin T → SignalMatrix p k} (hA : InTemporalUncertainty δ Γ μ A)
    (σ : ℝ) (t : Fin T) :
    (observationCovariance (A t) σ).trace ≤ (k : ℝ) * (μ * δ) + p * σ ^ 2 := by
  rw [observationCovariance_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one]
  simp only [Fintype.card_fin, smul_eq_mul]
  nlinarith [hA.signalCovariance_trace_le t]

/-- Consecutive drift constraints telescope over any actual finite time interval. -/
theorem InTemporalUncertainty.signalCovariance_drift_le {p k T : ℕ}
    {δ Γ μ : ℝ} {A : Fin T → SignalMatrix p k} (hA : InTemporalUncertainty δ Γ μ A)
    (s t : Fin T) (hst : s.val ≤ t.val) :
    Matrix.spectralNorm (signalCovariance (A t) - signalCovariance (A s)) ≤
      ((t.val - s.val : ℕ) : ℝ) * Γ := by
  have hsegment : ∀ (n : ℕ) (u : Fin T), u.val = s.val + n →
      Matrix.spectralNorm (signalCovariance (A u) - signalCovariance (A s)) ≤ (n : ℝ) * Γ := by
    intro n
    induction n with
    | zero =>
      intro u hu
      have heq : u = s := Fin.ext (by simpa using hu)
      simp [heq]
    | succ n ih =>
      intro u hu
      have hn : s.val + n < T := by omega
      let v : Fin T := ⟨s.val + n, hn⟩
      have hstep := hA.step_drift v u
        (by dsimp [v]; omega)
      have hprev := ih v rfl
      have hsplit : signalCovariance (A u) - signalCovariance (A s) =
          (signalCovariance (A u) - signalCovariance (A v)) +
            (signalCovariance (A v) - signalCovariance (A s)) := by abel
      rw [hsplit]
      apply (Matrix.spectralNorm_add_le _ _).trans
      have hsum := add_le_add hstep hprev
      push_cast
      nlinarith
  exact hsegment (t.val - s.val) t (Nat.add_sub_of_le hst).symm

/-- Observation covariance differences have exactly the same temporal drift. -/
theorem InTemporalUncertainty.observationCovariance_drift_le {p k T : ℕ}
    {δ Γ μ : ℝ} {A : Fin T → SignalMatrix p k} (hA : InTemporalUncertainty δ Γ μ A)
    (σ : ℝ) (s t : Fin T) (hst : s.val ≤ t.val) :
    Matrix.spectralNorm (observationCovariance (A t) σ - observationCovariance (A s) σ) ≤
      ((t.val - s.val : ℕ) : ℝ) * Γ := by
  simpa only [observationCovariance_def, add_sub_add_right_eq_sub] using
    hA.signalCovariance_drift_le s t hst

private theorem sum_block_time_lags (B : ℕ) :
    (∑ j : Fin B, ((B - 1 - j.val : ℕ) : ℝ)) * 2 = (B : ℝ) * ((B - 1 : ℕ) : ℝ) := by
  let e : Fin B ≃ Fin B :=
    { toFun := Fin.rev
      invFun := Fin.rev
      left_inv := Fin.rev_rev
      right_inv := Fin.rev_rev }
  have hrev : (∑ j : Fin B, ((B - 1 - j.val : ℕ) : ℝ)) =
      ∑ j : Fin B, (j.val : ℝ) := by
    calc
      _ = ∑ j : Fin B, ((e j).val : ℝ) := by
        apply Finset.sum_congr rfl
        intro j _
        congr 1
        -- Evaluate the reversed Fin index as the natural number `B - (j.val + 1)`.
        change B - 1 - j.val = B - (j.val + 1)
        omega
      _ = _ := Equiv.sum_comp e (fun j : Fin B ↦ (j.val : ℝ))
  rw [hrev, Fin.sum_univ_eq_sum_range]
  rw [← Nat.cast_sum]
  exact_mod_cast Finset.sum_range_id_mul_two B

open scoped Matrix.Norms.L2Operator in
/-- The exact mean drift of a complete block is at most `(B-1)Γ/2`. All indices
refer to the actual finite trajectory and the endpoint is the block's final observation. -/
theorem InTemporalUncertainty.block_covariance_drift_le {p k T B : ℕ}
    {δ Γ μ : ℝ} {A : Fin T → SignalMatrix p k} (hA : InTemporalUncertainty δ Γ μ A)
    (σ : ℝ) (hB : 0 < B) (offset : ℕ) (index : Fin B → Fin T) (last : Fin T)
    (hindex : ∀ j, (index j).val = offset + j.val) (hlast : last.val = offset + B - 1) :
    Matrix.spectralNorm
        ((B : ℝ)⁻¹ • ∑ j : Fin B, observationCovariance (A (index j)) σ -
          observationCovariance (A last) σ) ≤ ((B - 1 : ℕ) : ℝ) * Γ / 2 := by
  have hBpos : 0 < (B : ℝ) := by exact_mod_cast hB
  let C := fun j : Fin B ↦ observationCovariance (A (index j)) σ -
    observationCovariance (A last) σ
  have hC (j : Fin B) : Matrix.spectralNorm (C j) ≤ ((B - 1 - j.val : ℕ) : ℝ) * Γ := by
    have hj := j.isLt
    have hi := hindex j
    have hord : (index j).val ≤ last.val := by omega
    have hdiff : last.val - (index j).val = B - 1 - j.val := by omega
    dsimp [C]
    rw [Matrix.spectralNorm_sub_rev, ← hdiff]
    exact hA.observationCovariance_drift_le σ (index j) last hord
  have heq : (B : ℝ)⁻¹ • ∑ j : Fin B, observationCovariance (A (index j)) σ -
      observationCovariance (A last) σ = (B : ℝ)⁻¹ • ∑ j : Fin B, C j := by
    dsimp [C]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hBpos.ne', one_smul]
  have hsum : Matrix.spectralNorm (∑ j : Fin B, C j) ≤
      ∑ j : Fin B, Matrix.spectralNorm (C j) := by
    simp only [Matrix.spectralNorm_eq_l2OpNorm]
    exact norm_sum_le _ _
  rw [heq, Matrix.spectralNorm_smul, abs_of_nonneg (inv_nonneg.mpr hBpos.le)]
  calc
    _ ≤ (B : ℝ)⁻¹ * ∑ j : Fin B, Matrix.spectralNorm (C j) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hBpos.le)
    _ ≤ (B : ℝ)⁻¹ * ∑ j : Fin B, ((B - 1 - j.val : ℕ) : ℝ) * Γ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hC j)
        (inv_nonneg.mpr hBpos.le)
    _ = ((B - 1 : ℕ) : ℝ) * Γ / 2 := by
      rw [← Finset.sum_mul]
      have hs := sum_block_time_lags B
      have he : (∑ j : Fin B, ((B - 1 - j.val : ℕ) : ℝ)) =
          (B : ℝ) * ((B - 1 : ℕ) : ℝ) / 2 := by linarith
      rw [he]
      field_simp

end

end Papers.arxiv_1902_03223
