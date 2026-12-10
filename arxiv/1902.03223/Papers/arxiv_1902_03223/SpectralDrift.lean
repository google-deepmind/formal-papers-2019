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

public import PaperLib.Analysis.Matrix.MagnitudeDavisKahan

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Covariance eigenspace drift

Lemma 7 is used for positive-semidefinite covariance matrices. The positive
gap-minus-perturbation denominator is explicit, as required for its fraction
to be a perturbation upper bound. The subspaces are the leading columns of
canonical magnitude-ordered eigendecompositions; positive semidefiniteness
identifies this order with decreasing eigenvalues. A Sylvester residual
argument gives the exact constant one without a stronger perturbation bound.
-/

namespace Papers.arxiv_1902_03223

public section

open Matrix
open scoped Matrix ComplexOrder

open scoped Matrix.Norms.L2Operator in
private theorem covariance_diagonal_norm_le {n : ℕ} (d : Fin n → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hd : ∀ i, |d i| ≤ c) : spectralNorm (diagonal d) ≤ c := by
  rw [spectralNorm_eq_l2OpNorm, l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hc).mpr fun i ↦ by simpa only [Real.norm_eq_abs] using hd i

/-- A positive lower bound on a diagonal's entries gives the same lower bound on
right multiplication, in spectral norm. -/
private theorem covariance_diagonal_product_norm_lower {r k : ℕ}
    (X : Matrix (Fin r) (Fin k) ℝ) (d : Fin k → ℝ) {α : ℝ}
    (hα : 0 < α) (hd : ∀ i, α ≤ d i) :
    α * spectralNorm X ≤ spectralNorm (X * diagonal d) := by
  let Dinv := diagonal (fun i ↦ (d i)⁻¹)
  have hDinv : diagonal d * Dinv = 1 := by
    rw [diagonal_mul_diagonal]
    convert diagonal_one with i
    exact mul_inv_cancel₀ (ne_of_gt (lt_of_lt_of_le hα (hd i)))
  have hDnorm : spectralNorm Dinv ≤ α⁻¹ :=
    covariance_diagonal_norm_le _ (inv_nonneg.mpr hα.le) fun i ↦ by
      rw [abs_inv, abs_of_nonneg (hα.le.trans (hd i))]
      exact inv_anti₀ hα (hd i)
  have hX : spectralNorm X ≤ spectralNorm (X * diagonal d) * α⁻¹ := calc
    spectralNorm X = spectralNorm ((X * diagonal d) * Dinv) := by
      rw [Matrix.mul_assoc, hDinv, Matrix.mul_one]
    _ ≤ spectralNorm (X * diagonal d) * spectralNorm Dinv := spectralNorm_mul_le _ _
    _ ≤ spectralNorm (X * diagonal d) * α⁻¹ :=
      mul_le_mul_of_nonneg_left hDnorm (spectralNorm_nonneg _)
  have hm := mul_le_mul_of_nonneg_right hX hα.le
  rwa [mul_assoc, inv_mul_cancel₀ hα.ne', mul_one, mul_comm] at hm

/-- The overlap of the two spectral subspaces solves a Sylvester equation whose
residual is the covariance perturbation restricted to those subspaces. -/
theorem covariance_sylvester_residual {p k : ℕ} (hkp : k ≤ p)
    {M N U V : Matrix (Fin p) (Fin p) ℝ} {lam mu : Fin p → ℝ}
    (hU : IsAbsSortedEigendecomp M U lam)
    (hV : IsAbsSortedEigendecomp (M + N) V mu) :
    ((complCols k hkp V)ᵀ * topCols k hkp U) *
        diagonal (fun i : Fin k ↦ lam (Fin.castLE hkp i)) -
      diagonal (fun j : Fin (p - k) ↦ mu ⟨k + j.val, by omega⟩) *
        ((complCols k hkp V)ᵀ * topCols k hkp U) =
      (complCols k hkp V)ᵀ * ((M - (M + N)) * topCols k hkp U) := by
  rw [Matrix.sub_mul, Matrix.mul_sub, ← Matrix.mul_assoc (complCols k hkp V)ᵀ,
    Matrix.mul_assoc (complCols k hkp V)ᵀ M, hU.mul_topCols hkp,
    ← Matrix.mul_assoc (complCols k hkp V)ᵀ (M + N),
    hV.complCols_transpose_mul hkp, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Orthogonal restriction does not enlarge the Sylvester residual. -/
theorem covariance_sylvester_residual_norm_le {p k : ℕ} (hkp : k ≤ p)
    {M N U V : Matrix (Fin p) (Fin p) ℝ} {lam mu : Fin p → ℝ}
    (hU : IsAbsSortedEigendecomp M U lam)
    (hV : IsAbsSortedEigendecomp (M + N) V mu) :
    spectralNorm
      (((complCols k hkp V)ᵀ * topCols k hkp U) *
          diagonal (fun i : Fin k ↦ lam (Fin.castLE hkp i)) -
        diagonal (fun j : Fin (p - k) ↦ mu ⟨k + j.val, by omega⟩) *
          ((complCols k hkp V)ᵀ * topCols k hkp U)) ≤ spectralNorm N := by
  rw [covariance_sylvester_residual hkp hU hV]
  calc
    _ ≤ spectralNorm ((M - (M + N)) * topCols k hkp U) :=
      (spectralNorm_mul_le _ _).trans <| mul_le_of_le_one_left
        (spectralNorm_nonneg _) (by
          rw [spectralNorm_transpose]
          exact (complCols_isOrthonormalCols k hkp
            hV.mem_orthogonalGroup).spectralNorm_le_one)
    _ ≤ spectralNorm (M - (M + N)) :=
      (spectralNorm_mul_le _ _).trans <| mul_le_of_le_one_right
        (spectralNorm_nonneg _) (topCols_isOrthonormalCols k hkp
          hU.mem_orthogonalGroup).spectralNorm_le_one
    _ = spectralNorm N := by rw [spectralNorm_sub_rev, add_sub_cancel_left]

/-- Lemma 7 on the covariance domain, with the necessary positive-denominator guard. -/
theorem covariance_davisKahan {p k : ℕ} (hk : 0 < k) (hkp : k < p)
    {M N U V : Matrix (Fin p) (Fin p) ℝ} {lam mu : Fin p → ℝ}
    (hM : M.PosSemidef) (hMN : (M + N).PosSemidef)
    (hU : IsAbsSortedEigendecomp M U lam)
    (hV : IsAbsSortedEigendecomp (M + N) V mu)
    (hgap : Matrix.spectralNorm N < M.singularValue (k - 1) - M.singularValue k) :
    Matrix.spectralNorm
      (topCols k hkp.le U * (topCols k hkp.le U)ᵀ -
        topCols k hkp.le V * (topCols k hkp.le V)ᵀ) ≤
      Matrix.spectralNorm N /
        (M.singularValue (k - 1) - M.singularValue k - Matrix.spectralNorm N) := by
  let α := M.singularValue (k - 1)
  let β := M.singularValue k
  let ε := spectralNorm N
  let X := (complCols k hkp.le V)ᵀ * topCols k hkp.le U
  let D₁ := diagonal (fun i : Fin k ↦ lam (Fin.castLE hkp.le i))
  let D₂ := diagonal (fun j : Fin (p - k) ↦ mu ⟨k + j.val, by omega⟩)
  have hα : 0 < α := by
    have := singularValue_nonneg M k
    have := spectralNorm_nonneg N
    dsimp only [α]
    linarith
  have htop (i : Fin k) : α ≤ lam (Fin.castLE hkp.le i) := by
    obtain ⟨_, hvalue⟩ := hU.posSemidef_eq_singularValue hM (Fin.castLE hkp.le i)
    rw [hvalue]
    exact M.singularValue_antitone (by simp only [Fin.val_castLE]; omega)
  have hbot (j : Fin (p - k)) : |mu ⟨k + j.val, by omega⟩| ≤ β + ε := by
    obtain ⟨hμnonneg, hμvalue⟩ :=
      hV.posSemidef_eq_singularValue hMN ⟨k + j.val, by omega⟩
    rw [abs_of_nonneg hμnonneg, hμvalue]
    obtain ⟨hw, _⟩ := abs_sub_le_iff.mp (abs_singularValue_sub_le (M + N) M k)
    rw [add_sub_cancel_left] at hw
    have ho := (M + N).singularValue_antitone (Nat.le_add_right k j.val)
    exact ho.trans (by dsimp only [β, ε]; linarith)
  have hXD₁ : α * spectralNorm X ≤ spectralNorm (X * D₁) :=
    covariance_diagonal_product_norm_lower X _ hα htop
  have hD₂X : spectralNorm (D₂ * X) ≤ (β + ε) * spectralNorm X :=
    (spectralNorm_mul_le _ _).trans <| mul_le_mul_of_nonneg_right
      (covariance_diagonal_norm_le _
        (add_nonneg (singularValue_nonneg M k) (spectralNorm_nonneg N)) hbot)
      (spectralNorm_nonneg _)
  have hup : spectralNorm (X * D₁ - D₂ * X) ≤ ε :=
    covariance_sylvester_residual_norm_le hkp.le hU hV
  have htri : spectralNorm (X * D₁) ≤
      spectralNorm (X * D₁ - D₂ * X) + spectralNorm (D₂ * X) := by
    simpa only [sub_add_cancel] using
      spectralNorm_add_le (X * D₁ - D₂ * X) (D₂ * X)
  rw [spectralNorm_proj_sub_eq_spectralNorm_compl_transpose_mul
    (topCols_isOrthonormalCols k hkp.le hU.mem_orthogonalGroup)
    (topCols_isOrthonormalCols k hkp.le hV.mem_orthogonalGroup)
    (complCols_isOrthonormalCols k hkp.le hV.mem_orthogonalGroup)
    (topCols_mul_transpose_add_complCols k hkp.le hV.mem_orthogonalGroup)]
  -- The overlap and the three spectral scales are the local abbreviations defined above.
  change spectralNorm X ≤ ε / (α - β - ε)
  apply (le_div_iff₀ (sub_pos.mpr hgap)).mpr
  nlinarith

/-- The denominator guard cannot be omitted even for positive-definite matrices with a
strict positive eigengap. Taking `M = N = diag(4,1)` makes the printed right side `-4`. -/
theorem lemma7_unguarded_counterexample :
    ∃ M N U V : Matrix (Fin 2) (Fin 2) ℝ,
      ∃ lam mu : Fin 2 → ℝ,
        M.PosDef ∧ (M + N).PosDef ∧
        Matrix.IsAbsSortedEigendecomp M U lam ∧
        Matrix.IsAbsSortedEigendecomp (M + N) V mu ∧
        0 < M.singularValue 0 - M.singularValue 1 ∧ 0 < Matrix.spectralNorm N ∧
        ¬Matrix.spectralNorm
          (Matrix.topCols 1 (by decide) U * (Matrix.topCols 1 (by decide) U)ᵀ -
            Matrix.topCols 1 (by decide) V * (Matrix.topCols 1 (by decide) V)ᵀ) ≤
          Matrix.spectralNorm N /
            (M.singularValue 0 - M.singularValue 1 - Matrix.spectralNorm N) := by
  let d : Fin 2 → ℝ := ![4, 1]
  let M := Matrix.diagonal d
  have hd : ∀ i, 0 < d i := by intro i; fin_cases i <;> norm_num [d]
  have hM : M.PosDef := Matrix.posDef_diagonal_iff.mpr hd
  have hMM : (M + M).PosDef := by
    have heq : M + M = Matrix.diagonal (fun i ↦ d i + d i) := by
      rw [Matrix.diagonal_add]
    rw [heq]
    exact Matrix.posDef_diagonal_iff.mpr fun i ↦ add_pos (hd i) (hd i)
  have hD : Matrix.IsAbsSortedEigendecomp M 1 d := by
    rw [Matrix.isAbsSortedEigendecomp_def]
    refine ⟨by simp, by simp [M], ?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [d] at *
  have hs0 : M.singularValue 0 = 4 := by
    simpa [d] using (hD.abs_eigenvalue_eq_singularValue (0 : Fin 2)).symm
  have hs1 : M.singularValue 1 = 1 := by
    simpa [d] using (hD.abs_eigenvalue_eq_singularValue (1 : Fin 2)).symm
  have hn : Matrix.spectralNorm M = 4 := by
    rw [← Matrix.singularValue_zero_eq_spectralNorm, hs0]
  obtain ⟨U, lam, hU⟩ := Matrix.exists_isAbsSortedEigendecomp hM.isHermitian
  obtain ⟨V, mu, hV⟩ := Matrix.exists_isAbsSortedEigendecomp hMM.isHermitian
  refine ⟨M, M, U, V, lam, mu, hM, hMM, hU, hV, ?_, ?_, ?_⟩
  · rw [hs0, hs1]
    norm_num
  · rw [hn]
    norm_num
  · rw [hs0, hs1, hn]
    have hnonneg := Matrix.spectralNorm_nonneg
      (Matrix.topCols 1 (by decide) U * (Matrix.topCols 1 (by decide) U)ᵀ -
        Matrix.topCols 1 (by decide) V * (Matrix.topCols 1 (by decide) V)ᵀ)
    norm_num
    linarith

end

end Papers.arxiv_1902_03223
