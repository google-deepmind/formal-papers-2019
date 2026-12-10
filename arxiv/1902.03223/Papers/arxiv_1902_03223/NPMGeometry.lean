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
public import Papers.arxiv_1902_03223.RatioBounds
public import PaperLib.Analysis.Matrix.MagnitudeDavisKahan

import Papers.arxiv_1902_03223.CovarianceScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Actual covariance eigenspaces for the noisy power method

The spectral gap, noise eigenvalues, and target projector are derived from the
full signal matrix, with no isotropic-spike restriction. The scalar regime has
an explicit margin for temporal drift and for integer block lengths.
-/

namespace Papers.arxiv_1902_03223

public section

open scoped Matrix

/-- Adding isotropic noise preserves the eigenvectors and shifts every eigenvalue. -/
theorem observationCovariance_eigendecomp {p k : ℕ} (A : SignalMatrix p k) (σ : ℝ)
    {Q : Matrix (Fin p) (Fin p) ℝ} {d : Fin p → ℝ}
    (hQ : Matrix.IsAbsSortedEigendecomp (signalCovariance A) Q d) :
    Matrix.IsAbsSortedEigendecomp (observationCovariance A σ) Q (fun i ↦ d i + σ ^ 2) := by
  have hd (i : Fin p) : 0 ≤ d i := by
    obtain ⟨hnonneg, _⟩ := hQ.posSemidef_eq_singularValue
      (signalCovariance_posSemidef A) i
    exact hnonneg
  rw [Matrix.isAbsSortedEigendecomp_def]
  refine ⟨hQ.mem_orthogonalGroup, ?_, ?_⟩
  · have hdiag : Matrix.diagonal (fun i ↦ d i + σ ^ 2) =
        Matrix.diagonal d + σ ^ 2 • 1 := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
    rw [hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hQ.mul_transpose, ← hQ.decomp, observationCovariance_def]
  · intro i j hij
    -- Expand antitonicity of the shifted diagonal into an absolute-value comparison.
    change |d j + σ ^ 2| ≤ |d i + σ ^ 2|
    rw [abs_of_nonneg (add_nonneg (hd i) (sq_nonneg σ)),
      abs_of_nonneg (add_nonneg (hd j) (sq_nonneg σ))]
    have hanti := hQ.antitone_abs hij
    -- Unfold antitonicity of the original absolute eigenvalue sequence.
    change |d j| ≤ |d i| at hanti
    rw [abs_of_nonneg (hd i), abs_of_nonneg (hd j)] at hanti
    linarith

/-- The left Gram matrix and the signal have exactly the same Euclidean range. -/
theorem range_signalCovariance_eq {p k : ℕ} (A : SignalMatrix p k) :
    LinearMap.range (signalCovariance A).toEuclideanLin = LinearMap.range A.toEuclideanLin := by
  have hle : LinearMap.range (signalCovariance A).toEuclideanLin ≤
      LinearMap.range A.toEuclideanLin := by
    rintro v ⟨x, rfl⟩
    refine ⟨Aᵀ.toEuclideanLin x, ?_⟩
    simp only [signalCovariance_def, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
      LinearMap.comp_apply]
  apply Submodule.eq_of_le_of_finrank_eq hle
  rw [← Matrix.rank_eq_finrank_range_toEuclideanLin,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin, signalCovariance_def,
    Matrix.rank_self_mul_transpose]

/-- The canonical leading covariance eigenvectors span the original signal columns. -/
theorem range_signal_topCols {p k : ℕ} (hkp : k ≤ p) (A : SignalMatrix p k)
    (hrank : A.rank = k) :
    LinearMap.range (Matrix.topCols k hkp
      (Matrix.absEigenvectorMatrix (signalCovariance_posSemidef A).isHermitian)).toEuclideanLin =
      LinearMap.range A.toEuclideanLin := by
  let hS := signalCovariance_posSemidef A
  let Q := Matrix.absEigenvectorMatrix hS.isHermitian
  let U := Matrix.topCols k hkp Q
  let F := Matrix.absTruncatedFactor hS.isHermitian k hkp
  have hQ := Matrix.isAbsSortedEigendecomp_absEigendecomp hS.isHermitian
  have hU : U.IsOrthonormalCols := Matrix.topCols_isOrthonormalCols k hkp hQ.mem_orthogonalGroup
  have hrS : (signalCovariance A).rank ≤ k := by
    rw [signalCovariance_def, Matrix.rank_self_mul_transpose, hrank]
  have hF : F * Fᵀ = signalCovariance A :=
    Matrix.absTruncatedFactor_mul_transpose_eq_of_posSemidef hS k hkp hrS
  let D := Matrix.diagonal (fun i : Fin k ↦
    Real.sqrt |Matrix.absEigenvalues hS.isHermitian (Fin.castLE hkp i)|)
  have hfactor : signalCovariance A = U * (D * Fᵀ) := by
    rw [← hF]
    have hFdef : F = U * D := Matrix.absTruncatedFactor_def hS.isHermitian k hkp
    rw [hFdef, Matrix.mul_assoc]
  have hle : LinearMap.range (signalCovariance A).toEuclideanLin ≤
      LinearMap.range U.toEuclideanLin := by
    rintro v ⟨x, rfl⟩
    refine ⟨(D * Fᵀ).toEuclideanLin x, ?_⟩
    rw [hfactor]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  rw [range_signalCovariance_eq] at hle
  apply (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [← Matrix.rank_eq_finrank_range_toEuclideanLin,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin, hrank, hU.rank_eq_card, Fintype.card_fin]

/-- Genuine endpoint eigendecomposition, exact noise eigenvalue, and target projection. -/
theorem exists_observation_eigendecomp {p k : ℕ} (hk : 0 < k) (hkp : k < p)
    {δ : ℝ} (hδ : 0 < δ) (A : SignalMatrix p k)
    (hstrength : δ ≤ (signalCovariance A).singularValue (k - 1)) (σ : ℝ) :
    ∃ (Q : Matrix (Fin p) (Fin p) ℝ) (d : Fin p → ℝ),
      Matrix.IsAbsSortedEigendecomp (observationCovariance A σ) Q d ∧
      δ + σ ^ 2 ≤ (observationCovariance A σ).singularValue (k - 1) ∧
      (observationCovariance A σ).singularValue k = σ ^ 2 ∧
      Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) (Matrix.topCols k hkp.le Q *
        (Matrix.topCols k hkp.le Q)ᵀ) = signalProjection A := by
  let hS := signalCovariance_posSemidef A
  let Q := Matrix.absEigenvectorMatrix hS.isHermitian
  let d := Matrix.absEigenvalues hS.isHermitian
  have hQ : Matrix.IsAbsSortedEigendecomp (signalCovariance A) Q d :=
    Matrix.isAbsSortedEigendecomp_absEigendecomp hS.isHermitian
  have hshift := observationCovariance_eigendecomp A σ hQ
  have hrS : (signalCovariance A).rank ≤ k := by
    rw [signalCovariance_def, Matrix.rank_self_mul_transpose]
    simpa using Matrix.rank_le_card_width A
  have hrank : A.rank = k := by
    have hp := (Matrix.singularValue_pos_iff (signalCovariance A) (k - 1)).mp
      (hδ.trans_le hstrength)
    rw [signalCovariance_def, Matrix.rank_self_mul_transpose] at hp hrS
    omega
  have hvalue (i : Fin p) :
      (observationCovariance A σ).singularValue i.val =
        (signalCovariance A).singularValue i.val + σ ^ 2 := by
    obtain ⟨_, hshiftValue⟩ :=
      hshift.posSemidef_eq_singularValue (observationCovariance_posSemidef A σ) i
    obtain ⟨_, hsignalValue⟩ := hQ.posSemidef_eq_singularValue hS i
    rw [← hshiftValue, hsignalValue]
  refine ⟨Q, fun i ↦ d i + σ ^ 2, hshift, ?_, ?_, ?_⟩
  · rw [hvalue ⟨k - 1, by omega⟩]
    -- Evaluate the Fin index `k - 1` in the shifted singular-value identity.
    change δ + σ ^ 2 ≤ (signalCovariance A).singularValue (k - 1) + σ ^ 2
    linarith
  · rw [hvalue ⟨k, hkp⟩, Matrix.singularValue_eq_zero_of_rank_le hrS, zero_add]
  · have hU := Matrix.topCols_isOrthonormalCols k hkp.le hQ.mem_orthogonalGroup
    have hproj := hU.toEuclideanLin_mul_transpose_eq_starProjection
    have heq : LinearMap.toContinuousLinearMap
          (Matrix.topCols k hkp.le Q * (Matrix.topCols k hkp.le Q)ᵀ).toEuclideanLin =
        Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) (Matrix.topCols k hkp.le Q *
          (Matrix.topCols k hkp.le Q)ᵀ) := by
      apply ContinuousLinearMap.ext
      intro x
      exact (Matrix.toEuclideanCLM_apply _ x).symm
    rw [heq] at hproj
    have hrange : LinearMap.range (Matrix.topCols k hkp.le Q).toEuclideanLin =
        LinearMap.range A.toEuclideanLin := range_signal_topCols hkp.le A hrank
    simpa only [hrange, signalProjection_def] using hproj

/-- Actual covariance eigenframes drift by at most twice the covariance drift divided
by the positive gap. The small-drift guard is explicit. -/
theorem covariance_eigenframe_drift {p k : ℕ} (hk : 0 < k) (hkp : k < p)
    {M N Q R : Matrix (Fin p) (Fin p) ℝ} {d e : Fin p → ℝ}
    (hQ : Matrix.IsAbsSortedEigendecomp M Q d)
    (hR : Matrix.IsAbsSortedEigendecomp N R e) {δ D : ℝ}
    (hδ : 0 < δ) (hgap : δ ≤ M.singularValue (k - 1) - M.singularValue k)
    (hD : Matrix.spectralNorm (M - N) ≤ D) (hsmall : D ≤ δ / 4) :
    Matrix.spectralNorm ((Matrix.complCols k hkp.le R)ᵀ * Matrix.topCols k hkp.le Q) ≤
      2 * D / δ := by
  let g := M.singularValue (k - 1) - M.singularValue k
  have hg : 0 < g := hδ.trans_le hgap
  have hD0 : 0 ≤ D := (Matrix.spectralNorm_nonneg _).trans hD
  have hs0 : 0 < Real.sqrt 2 := by positivity
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hslo : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by nlinarith
  have hshi : Real.sqrt 2 ≤ 2 := by nlinarith
  have hinv : 1 / Real.sqrt 2 ≤ (3 / 4 : ℝ) := by
    apply (div_le_iff₀ hs0).mpr
    linarith
  have hpert : Matrix.spectralNorm (M - N) ≤ (1 - 1 / Real.sqrt 2) * g := by
    calc
      _ ≤ D := hD
      _ ≤ δ / 4 := hsmall
      _ ≤ g / 4 := by linarith
      _ ≤ (1 - 1 / Real.sqrt 2) * g := by
        nlinarith [mul_nonneg (by linarith : 0 ≤ 3 / 4 - 1 / Real.sqrt 2) hg.le]
  have hprev := hQ.abs_eigenvalue_eq_singularValue ⟨k - 1, by omega⟩
  have hnext := hQ.abs_eigenvalue_eq_singularValue ⟨k, hkp⟩
  have hgap' : |d ⟨k, hkp⟩| < |d ⟨k - 1, by omega⟩| := by
    rw [hprev, hnext]
    exact sub_pos.mp hg
  have hbound := Matrix.magnitudeDavisKahan_spectral hk hkp hQ hR hgap' (by
    simpa only [hprev, hnext] using hpert)
  rw [hprev, hnext] at hbound
  have hprod : Matrix.spectralNorm ((M - N) * Matrix.topCols k hkp.le Q) ≤ D := by
    apply (Matrix.spectralNorm_mul_le _ _).trans
    apply le_trans _ hD
    exact mul_le_of_le_one_right (Matrix.spectralNorm_nonneg _)
      (Matrix.topCols_isOrthonormalCols k hkp.le hQ.mem_orthogonalGroup).spectralNorm_le_one
  calc
    _ ≤ Real.sqrt 2 * Matrix.spectralNorm ((M - N) * Matrix.topCols k hkp.le Q) / g := hbound
    _ ≤ 2 * D / g := by
      apply div_le_div_of_nonneg_right _ hg.le
      exact mul_le_mul hshi hprod (Matrix.spectralNorm_nonneg _) (by norm_num)
    _ ≤ 2 * D / δ := div_le_div_of_nonneg_left (by positivity) hδ hgap

/-- The same eigenspace estimate in projector distance. -/
theorem covariance_projector_drift {p k : ℕ} (hk : 0 < k) (hkp : k < p)
    {M N Q R : Matrix (Fin p) (Fin p) ℝ} {d e : Fin p → ℝ}
    (hQ : Matrix.IsAbsSortedEigendecomp M Q d)
    (hR : Matrix.IsAbsSortedEigendecomp N R e) {δ D : ℝ}
    (hδ : 0 < δ) (hgap : δ ≤ M.singularValue (k - 1) - M.singularValue k)
    (hD : Matrix.spectralNorm (M - N) ≤ D) (hsmall : D ≤ δ / 4) :
    Matrix.spectralNorm (Matrix.topCols k hkp.le Q * (Matrix.topCols k hkp.le Q)ᵀ -
      Matrix.topCols k hkp.le R * (Matrix.topCols k hkp.le R)ᵀ) ≤ 2 * D / δ := by
  rw [Matrix.spectralNorm_proj_sub_eq_spectralNorm_compl_transpose_mul
    (Matrix.topCols_isOrthonormalCols k hkp.le hQ.mem_orthogonalGroup)
    (Matrix.topCols_isOrthonormalCols k hkp.le hR.mem_orthogonalGroup)
    (Matrix.complCols_isOrthonormalCols k hkp.le hR.mem_orthogonalGroup)
    (Matrix.topCols_mul_transpose_add_complCols k hkp.le hR.mem_orthogonalGroup)]
  exact covariance_eigenframe_drift hk hkp hQ hR hδ hgap hD hsmall

open scoped Matrix.Norms.L2Operator in
/-- Projection drift along the actual finite signal trajectory, including an
incomplete terminal block. The target is the original signal column space. -/
theorem InTemporalUncertainty.projection_drift_le {p k T : ℕ} {δ Γ μ D : ℝ}
    {A : Fin T → SignalMatrix p k} (hA : InTemporalUncertainty δ Γ μ A)
    (hk : 0 < k) (hkp : k < p) (hδ : 0 < δ) (s t : Fin T) (hst : s.val ≤ t.val)
    (hD : ((t.val - s.val : ℕ) : ℝ) * Γ ≤ D) (hsmall : D ≤ δ / 4) :
    ‖signalProjection (A t) - signalProjection (A s)‖ ≤ 2 * D / δ := by
  have hstrength := hA.gap
  obtain ⟨Qs, ds, hQs, _, htailS, hprojS⟩ :=
    exists_observation_eigendecomp hk hkp hδ (A s) (hstrength s) 0
  obtain ⟨Qt, dt, hQt, hgapT, htailT, hprojT⟩ :=
    exists_observation_eigendecomp hk hkp hδ (A t) (hstrength t) 0
  rw [← hprojT, ← hprojS, ← map_sub, Matrix.l2_opNorm_toEuclideanCLM,
    ← Matrix.spectralNorm_eq_l2OpNorm]
  apply covariance_projector_drift hk hkp hQt hQs hδ ?_ ?_ hsmall
  · rw [htailT]
    simpa only [zero_pow (by decide : 2 ≠ 0), sub_zero, add_zero] using hgapT
  · exact (hA.observationCovariance_drift_le 0 s t hst).trans hD

/-- A concrete sufficient regime for the actual noisy-power matrices. -/
theorem npm_amplification_regime {δ noise Λ D : ℝ}
    (hδ : 0 < δ) (hnoise : 0 < noise) (hD : 0 < D)
    (hbudget : Λ ≤ δ / 16) (hdrift : (5 / 2 : ℝ) * D ≤ Λ)
    (hgap : (12 / 17 : ℝ) * noise ≤ δ) :
    AmplificationRegime δ noise Λ (4 * Λ / δ) (2 * D / δ) := by
  have hΛ : 0 < Λ := lt_of_lt_of_le (mul_pos (by norm_num) hD) hdrift
  refine ⟨hδ, hnoise.le, div_pos (mul_pos (by norm_num) hΛ) hδ,
    (div_pos (mul_pos (by norm_num) hD) hδ).le, rfl, hbudget, ?_, hgap⟩
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 5)).mpr
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hδ]
  nlinarith

/-- The sufficient regime also includes zero observation noise and zero temporal
drift, as soon as the chosen stochastic error budget is positive. -/
theorem npm_amplification_regime_nonneg {δ noise Λ D : ℝ}
    (hδ : 0 < δ) (hnoise : 0 ≤ noise) (hΛ : 0 < Λ) (hD : 0 ≤ D)
    (hbudget : Λ ≤ δ / 16) (hdrift : (5 / 2 : ℝ) * D ≤ Λ)
    (hgap : (12 / 17 : ℝ) * noise ≤ δ) :
    AmplificationRegime δ noise Λ (4 * Λ / δ) (2 * D / δ) := by
  refine ⟨hδ, hnoise, div_pos (mul_pos (by norm_num) hΛ) hδ,
    div_nonneg (mul_nonneg (by norm_num) hD) hδ.le, rfl, hbudget, ?_, hgap⟩
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 5)).mpr
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hδ]
  nlinarith

end

end Papers.arxiv_1902_03223
