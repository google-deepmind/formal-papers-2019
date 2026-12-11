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

public import Papers.arxiv_1902_03223.OjaBlockBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The actual population trajectory for Oja's algorithm

The powered population matrices inherit the true signal subspaces. Their
signal/noise values and consecutive-frame drift are derived from the original
finite covariance trajectory, including the exact integer block endpoints.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open scoped Matrix

/-- The exact noise eigenvalue of one population Oja block. -/
def ojaNoiseLevel (B : ℕ) (σ : ℝ) : ℝ := (1 + σ ^ 2 / B) ^ B

theorem ojaNoiseLevel_def (B : ℕ) (σ : ℝ) :
    ojaNoiseLevel B σ = (1 + σ ^ 2 / B) ^ B := by rfl

/-- The exact guaranteed signal/noise gap of one population Oja block. -/
def ojaSpectralGap (B : ℕ) (δ σ : ℝ) : ℝ :=
  (1 + (δ + σ ^ 2) / B) ^ B - ojaNoiseLevel B σ

theorem ojaSpectralGap_def (B : ℕ) (δ σ : ℝ) :
    ojaSpectralGap B δ σ = (1 + (δ + σ ^ 2) / B) ^ B - ojaNoiseLevel B σ := by rfl

/-- Extend a finite complete-block sequence by its last block. This changes no
factor used in the finite convergence theorem. -/
def completeBlockAt {T B n : ℕ} (hblocks : T / B = n + 1) (i : ℕ) : Fin (T / B) :=
  ⟨min i n, by rw [hblocks]; omega⟩

theorem completeBlockAt_val {T B n : ℕ} (hblocks : T / B = n + 1) (i : ℕ) :
    (completeBlockAt hblocks i).val = min i n := by rfl

theorem completeBlockAt_val_of_le {T B n : ℕ} (hblocks : T / B = n + 1)
    {i : ℕ} (hi : i ≤ n) : (completeBlockAt hblocks i).val = i := by
  rw [completeBlockAt_val, min_eq_left hi]

/-- Adjacent complete blocks have endpoint indices separated by exactly `B`. -/
theorem completeBlockAt_endpoint_step {T B n : ℕ} (hB : 0 < B)
    (hblocks : T / B = n + 1) {i : ℕ} (hi : i + 1 ≤ n) :
    (completeBlockLast hB (completeBlockAt hblocks i)).val ≤
        (completeBlockLast hB (completeBlockAt hblocks (i + 1))).val ∧
      (completeBlockLast hB (completeBlockAt hblocks (i + 1))).val -
        (completeBlockLast hB (completeBlockAt hblocks i)).val = B := by
  rw [completeBlockLast_val, completeBlockLast_val,
    completeBlockAt_val_of_le hblocks (by omega : i ≤ n),
    completeBlockAt_val_of_le hblocks hi, Nat.add_mul, one_mul]
  constructor <;> omega

/-- With a complete final block, its endpoint is exactly the terminal observation. -/
theorem completeBlockAt_terminal {T B n : ℕ} (hB : 0 < B)
    (hblocks : T / B = n + 1) (horizon : T = (n + 1) * B) (hT : 0 < T) :
    completeBlockLast hB (completeBlockAt hblocks n) = terminalIndex T hT := by
  apply Fin.ext
  rw [completeBlockLast_val, completeBlockAt_val_of_le hblocks le_rfl, terminalIndex_val,
    horizon, Nat.add_mul, one_mul]

/-- The last complete block precedes the true endpoint by fewer than one block. -/
theorem completeBlockAt_terminal_lag {T B n : ℕ} (hB : 0 < B)
    (hblocks : T / B = n + 1) (hT : 0 < T) :
    (completeBlockLast hB (completeBlockAt hblocks n)).val ≤ (terminalIndex T hT).val ∧
      (terminalIndex T hT).val -
        (completeBlockLast hB (completeBlockAt hblocks n)).val ≤ B := by
  have hmod := Nat.mod_add_div T B
  rw [Nat.mul_comm B (T / B), hblocks, Nat.add_mul, one_mul] at hmod
  have hr := Nat.mod_lt T hB
  rw [completeBlockLast_val, completeBlockAt_val_of_le hblocks le_rfl, terminalIndex_val]
  constructor <;> omega

/-- All matrix hypotheses for the drifting-power analysis follow from the actual
signal path. The only drift restriction is the explicit scalar Davis--Kahan guard. -/
theorem exists_oja_population_trajectory_at_last_block {p k T B n : ℕ} {δ Γ μ κ : ℝ}
    (hkp : k < p) (hB : 0 < B) (hδ : 0 < δ)
    (hblocks : T / B = n + 1)
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ)
    (hsmall : (B : ℝ) * Γ ≤ δ / 4) :
    ∃ (Q : ℕ → Matrix (Fin p) (Fin p) ℝ) (d : ℕ → Fin p → ℝ),
      (∀ i, Matrix.IsAbsSortedEigendecomp
        (ojaBlockPopulation θ σ hB (completeBlockAt hblocks i)) (Q i) (d i)) ∧
      (∀ i, ojaSpectralGap B δ σ + ojaNoiseLevel B σ ≤
        (ojaBlockPopulation θ σ hB (completeBlockAt hblocks i)).singularValue (k - 1)) ∧
      (∀ i, (ojaBlockPopulation θ σ hB (completeBlockAt hblocks i)).singularValue k =
        ojaNoiseLevel B σ) ∧
      (∀ i, i + 1 ≤ n → Matrix.spectralNorm
        ((Matrix.complCols k hkp.le (Q (i + 1)))ᵀ * Matrix.topCols k hkp.le (Q i)) ≤
          2 * ((B : ℝ) * Γ) / δ) ∧
      Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)
        (Matrix.topCols k hkp.le (Q n) * (Matrix.topCols k hkp.le (Q n))ᵀ) =
          signalProjection (θ.signal (completeBlockLast hB (completeBlockAt hblocks n))) := by
  classical
  have htemporal := (inTemporalUncertainty_iff δ Γ μ θ.signal).mp θ.temporal
  have hBreal : (0 : ℝ) < B := by exact_mod_cast hB
  let t := fun i ↦ completeBlockLast hB (completeBlockAt hblocks i)
  have hexists (i : ℕ) := exists_observation_eigendecomp htemporal.1 hkp hδ
    (θ.signal (t i)) (htemporal.2.1 (t i)) σ
  choose Q e hQ hsignal hnoise hprojection using hexists
  let d := fun i j ↦ (1 + (B : ℝ)⁻¹ * e i j) ^ B
  have hvalue (i : ℕ) (j : Fin p) :
      (ojaBlockPopulation θ σ hB (completeBlockAt hblocks i)).singularValue j =
        (1 + (observationCovariance (θ.signal (t i)) σ).singularValue j / B) ^ B := by
    rw [ojaBlockPopulation_def]
    simpa only [t, div_eq_mul_inv, mul_comm] using
      positive_affine_power_singularValue (hQ i)
        (observationCovariance_posSemidef (θ.signal (t i)) σ)
        (inv_nonneg.mpr hBreal.le) B j
  refine ⟨Q, d, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [ojaBlockPopulation_def]
    exact positive_affine_power_eigendecomp (hQ i)
      (observationCovariance_posSemidef (θ.signal (t i)) σ)
      (inv_nonneg.mpr hBreal.le) B
  · intro i
    rw [ojaSpectralGap_def, sub_add_cancel, hvalue i ⟨k - 1, by omega⟩]
    apply pow_le_pow_left₀ (by positivity)
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (hsignal i) hBreal.le)
  · intro i
    rw [hvalue i ⟨k, hkp⟩, hnoise i, ojaNoiseLevel_def]
  · intro i hi
    have hstep := completeBlockAt_endpoint_step hB hblocks hi
    have hD := θ.temporal.observationCovariance_drift_le σ (t i) (t (i + 1)) hstep.1
    rw [hstep.2, Matrix.spectralNorm_sub_rev] at hD
    apply covariance_eigenframe_drift htemporal.1 hkp (hQ i) (hQ (i + 1)) hδ _ hD hsmall
    rw [hnoise i]
    linarith [hsignal i]
  · exact hprojection n

/-- A complete final block targets exactly the terminal signal. -/
theorem exists_oja_population_trajectory {p k T B n : ℕ} {δ Γ μ κ : ℝ}
    (hkp : k < p) (hB : 0 < B) (hδ : 0 < δ) (hT : 0 < T)
    (horizon : T = (n + 1) * B) (hblocks : T / B = n + 1)
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ)
    (hsmall : (B : ℝ) * Γ ≤ δ / 4) :
    ∃ (Q : ℕ → Matrix (Fin p) (Fin p) ℝ) (d : ℕ → Fin p → ℝ),
      (∀ i, Matrix.IsAbsSortedEigendecomp
        (ojaBlockPopulation θ σ hB (completeBlockAt hblocks i)) (Q i) (d i)) ∧
      (∀ i, ojaSpectralGap B δ σ + ojaNoiseLevel B σ ≤
        (ojaBlockPopulation θ σ hB (completeBlockAt hblocks i)).singularValue (k - 1)) ∧
      (∀ i, (ojaBlockPopulation θ σ hB (completeBlockAt hblocks i)).singularValue k =
        ojaNoiseLevel B σ) ∧
      (∀ i, i + 1 ≤ n → Matrix.spectralNorm
        ((Matrix.complCols k hkp.le (Q (i + 1)))ᵀ * Matrix.topCols k hkp.le (Q i)) ≤
          2 * ((B : ℝ) * Γ) / δ) ∧
      Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)
        (Matrix.topCols k hkp.le (Q n) * (Matrix.topCols k hkp.le (Q n))ᵀ) =
          signalProjection (θ.signal (terminalIndex T hT)) := by
  obtain ⟨Q, d, hQ, hgap, htail, hdrift, hproj⟩ :=
    exists_oja_population_trajectory_at_last_block hkp hB hδ hblocks θ σ hsmall
  refine ⟨Q, d, hQ, hgap, htail, hdrift, ?_⟩
  simpa only [completeBlockAt_terminal hB hblocks horizon hT] using hproj

end

end

end Papers.arxiv_1902_03223
