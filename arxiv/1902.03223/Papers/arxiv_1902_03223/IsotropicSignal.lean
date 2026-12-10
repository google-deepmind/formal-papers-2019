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
import TauCeti.Analysis.Matrix.SingularValues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Isotropic signals in the temporal uncertainty class

These lemmas connect the hard instances in Appendix C to the genuine matrix and
statistical objects in Definitions 1--2. In particular, the estimand is the
orthogonal projection onto the actual signal range, and the observation map uses
the continuous-functional-calculus square root of the actual covariance.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

/-- The covariance of an isotropic signal is its scaled orthogonal projector. -/
theorem signalCovariance_sqrt_smul {p k : ℕ} (U : SignalMatrix p k)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    signalCovariance (Real.sqrt δ • U) = δ • (U * Uᵀ) := by
  simp only [signalCovariance_def, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, ← sq, Real.sq_sqrt hδ]

/-- Every nonzero singular value of an isotropic signal covariance is the spike size. -/
theorem isotropic_signalCovariance_singularValue {p k : ℕ}
    {U : SignalMatrix p k} (hU : U.IsOrthonormalCols) {δ : ℝ} (hδ : 0 ≤ δ)
    {i : ℕ} (hi : i < k) :
    (signalCovariance (Real.sqrt δ • U)).singularValue i = δ := by
  rw [signalCovariance_sqrt_smul U hδ]
  have hfactor : δ • (U * Uᵀ) = U * (δ • (1 : Matrix (Fin k) (Fin k) ℝ)) * Uᵀ := by
    simp [Matrix.mul_smul, Matrix.smul_mul]
  rw [hfactor, hU.singularValue_mul_transpose_right, hU.singularValue_mul_left]
  have hdiagonal : δ • (1 : Matrix (Fin k) (Fin k) ℝ) = Matrix.diagonal (fun _ ↦ δ) := by
    ext a b
    by_cases hab : a = b <;> simp [hab]
  rw [hdiagonal, Matrix.singularValue_def]
  exact Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
    (Matrix.diagonal fun _ : Fin k ↦ δ) (fun _ ↦ δ) (fun _ ↦ hδ)
    (fun _ _ _ ↦ le_rfl) 1 1 (by simp) ⟨i, hi⟩

/-- Scaling a full column frame by a positive signal size leaves its true column space
unchanged, so its target is exactly the frame's orthogonal projector. -/
theorem signalProjection_sqrt_smul {p k : ℕ} {U : SignalMatrix p k}
    (hU : U.IsOrthonormalCols) {δ : ℝ} (hδ : 0 < δ) :
    signalProjection (Real.sqrt δ • U) =
      Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) (U * Uᵀ) := by
  rw [signalProjection_def]
  have hmap : LinearMap.toContinuousLinearMap (U * Uᵀ).toEuclideanLin =
      Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) (U * Uᵀ) := by
    apply ContinuousLinearMap.ext
    intro x
    exact (Matrix.toEuclideanCLM_apply (U * Uᵀ) x).symm
  have hproj := hU.toEuclideanLin_mul_transpose_eq_starProjection
  rw [hmap] at hproj
  simpa only [map_smul, LinearMap.range_smul _ _ (Real.sqrt_pos.mpr hδ).ne'] using
    hproj.symm

/-- Covariance drift in isotropic signals is the spike size times projector drift. -/
theorem isotropic_covariance_drift {p k : ℕ} (U V : SignalMatrix p k)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    Matrix.spectralNorm (signalCovariance (Real.sqrt δ • U) -
      signalCovariance (Real.sqrt δ • V)) =
      δ * Matrix.spectralNorm (U * Uᵀ - V * Vᵀ) := by
  rw [signalCovariance_sqrt_smul U hδ, signalCovariance_sqrt_smul V hδ,
    ← smul_sub, Matrix.spectralNorm_smul, abs_of_nonneg hδ]

/-- An orthonormal frame path with the stated projector drift is a member of the
paper's full temporal uncertainty class, including its upper spectral constraint. -/
theorem isotropic_inTemporalUncertainty {p k T : ℕ} {U : Fin T → SignalMatrix p k}
    (hU : ∀ t, (U t).IsOrthonormalCols) (hk : 0 < k)
    {δ Γ μ : ℝ} (hδ : 0 ≤ δ) (hμ : 1 ≤ μ)
    (hdrift : ∀ t u : Fin T, t.val + 1 = u.val →
      δ * Matrix.spectralNorm (U u * (U u)ᵀ - U t * (U t)ᵀ) ≤ Γ) :
    InTemporalUncertainty δ Γ μ (fun t ↦ Real.sqrt δ • U t) := by
  refine { rank_pos := hk, gap := ?_, spectral_bound := ?_, step_drift := ?_ }
  · intro t
    rw [isotropic_signalCovariance_singularValue (hU t) hδ (Nat.sub_lt hk (by decide))]
  · intro t
    rw [isotropic_signalCovariance_singularValue (hU t) hδ hk]
    nlinarith
  · intro t u htu
    rw [isotropic_covariance_drift (U u) (U t) hδ]
    exact hdrift t u htu

/-- Switching between two actual orthonormal frames preserves temporal admissibility
whenever their scaled projector distance fits the drift budget. -/
theorem isotropic_switch_inTemporalUncertainty {p k T : ℕ}
    {U V : SignalMatrix p k} (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    (hk : 0 < k) {δ Γ μ : ℝ} (hδ : 0 ≤ δ) (hμ : 1 ≤ μ) (τ : Fin T)
    (hdrift : δ * Matrix.spectralNorm (U * Uᵀ - V * Vᵀ) ≤ Γ) :
    InTemporalUncertainty δ Γ μ
      (fun t : Fin T ↦ Real.sqrt δ • if t = τ then V else U) := by
  have hΓ : 0 ≤ Γ := (mul_nonneg hδ (Matrix.spectralNorm_nonneg _)).trans hdrift
  have hreverse : δ * Matrix.spectralNorm (V * Vᵀ - U * Uᵀ) ≤ Γ := by
    rwa [Matrix.spectralNorm_sub_rev]
  apply isotropic_inTemporalUncertainty
    (fun t ↦ by
      by_cases ht : t = τ
      · simpa only [ite_eq_left ht] using hV
      · simpa only [ite_eq_right ht] using hU) hk hδ hμ
  intro t u _
  by_cases ht : t = τ <;> by_cases hu : u = τ
  · simpa [ht, hu, Matrix.spectralNorm_eq_l2OpNorm] using hΓ
  · simpa only [ite_eq_left ht, ite_eq_right hu] using hdrift
  · simpa only [ite_eq_right ht, ite_eq_left hu] using hreverse
  · simpa [ht, hu, Matrix.spectralNorm_eq_l2OpNorm] using hΓ

/-- The exact positive square root of an isotropic spiked covariance. This identity
is needed to compare observations from the atomic hard instances, whose noise is
not rotation invariant. -/
theorem isotropic_observationCovariance_sqrt {p k : ℕ} {U : SignalMatrix p k}
    (hU : U.IsOrthonormalCols) {δ : ℝ} (hδ : 0 ≤ δ) (σ : ℝ) :
    CFC.sqrt (observationCovariance (Real.sqrt δ • U) σ) =
      |σ| • (1 : Matrix (Fin p) (Fin p) ℝ) +
        (Real.sqrt (δ + σ ^ 2) - |σ|) • (U * Uᵀ) := by
  let P := U * Uᵀ
  let a := |σ|
  let b := Real.sqrt (δ + σ ^ 2) - |σ|
  have hP : P * P = P := by
    dsimp [P]
    calc
      U * Uᵀ * (U * Uᵀ) = U * (Uᵀ * U) * Uᵀ := by simp [Matrix.mul_assoc]
      _ = U * Uᵀ := by rw [Matrix.isOrthonormalCols_iff.mp hU]; simp
  have ha : 0 ≤ a := abs_nonneg σ
  have hb : 0 ≤ b := by
    dsimp [b]
    have habs : Real.sqrt (σ ^ 2) ≤ Real.sqrt (δ + σ ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    rw [Real.sqrt_sq_eq_abs] at habs
    linarith
  have hPpos : P.PosSemidef := by
    simpa [P] using Matrix.posSemidef_self_mul_conjTranspose U
  have hBpos : (a • (1 : Matrix (Fin p) (Fin p) ℝ) + b • P).PosSemidef :=
    (Matrix.PosSemidef.one.smul ha).add (hPpos.smul hb)
  have ha2 : a * a = σ ^ 2 := by dsimp [a]; nlinarith [sq_abs σ]
  have hb2 : a * b + b * a + b * b = δ := by
    have hsqrt := Real.sq_sqrt (show 0 ≤ δ + σ ^ 2 by positivity)
    dsimp [a, b]
    nlinarith [sq_abs σ]
  apply CFC.sqrt_unique (hb := hBpos.nonneg)
  -- Expand the square of the proposed positive square root using the local scalar names.
  change (a • (1 : Matrix (Fin p) (Fin p) ℝ) + b • P) * (a • 1 + b • P) = _
  rw [observationCovariance_def, signalCovariance_sqrt_smul U hδ]
  -- Write the covariance in terms of its actual signal projector `P`.
  change (a • (1 : Matrix (Fin p) (Fin p) ℝ) + b • P) * (a • 1 + b • P) =
    δ • P + σ ^ 2 • 1
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.one_mul, Matrix.mul_one, hP]
  rw [ha2]
  calc
    σ ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ) + (a * b) • P +
        ((b * a) • P + (b * b) • P) =
        (a * b + b * a + b * b) • P + σ ^ 2 • 1 := by module
    _ = δ • P + σ ^ 2 • 1 := by rw [hb2]

end

end

end Papers.arxiv_1902_03223
