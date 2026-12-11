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

public import Papers.arxiv_1902_03223.SubspaceGeometry
public import Papers.arxiv_1902_03223.RatioBounds
public import PaperLib.Analysis.Matrix.MagnitudeDavisKahan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Per-vector amplification

Lemma 15 and Corollary 16 of arXiv:1902.03223v4. The leading and trailing frames
are slices of a genuine ordered orthogonal eigendecomposition. The norm bounds
are proved from the diagonal action and the spectral norm of the perturbation.
The per-vector estimates also hold for magnitude-ordered symmetric matrices,
which includes the positive definite matrices in the paper.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open scoped Matrix InnerProductSpace

private theorem euclidean_mul_apply {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private theorem diagonal_norm_lower {n : ℕ} (d : Fin n → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hd : ∀ i, c ≤ |d i|) (x : EuclideanSpace ℝ (Fin n)) :
    c * ‖x‖ ≤ ‖(Matrix.diagonal d).toEuclideanLin x‖ := by
  apply (sq_le_sq₀ (mul_nonneg hc (norm_nonneg x)) (norm_nonneg _)).mp
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hdi : c ^ 2 ≤ d i ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ hc (hd i) 2
  have hcoord : ((Matrix.diagonal d).toEuclideanLin x).ofLp i = d i * x.ofLp i := by
    exact Matrix.mulVec_diagonal d x.ofLp i
  simpa only [hcoord, Real.norm_eq_abs, sq_abs, mul_pow] using
    mul_le_mul_of_nonneg_right hdi (sq_nonneg (x.ofLp i))

private theorem diagonal_norm_upper {n : ℕ} (d : Fin n → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hd : ∀ i, |d i| ≤ c) (x : EuclideanSpace ℝ (Fin n)) :
    ‖(Matrix.diagonal d).toEuclideanLin x‖ ≤ c * ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg x))).mp
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hdi : d i ^ 2 ≤ c ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (d i)) (hd i) 2
  have hcoord : ((Matrix.diagonal d).toEuclideanLin x).ofLp i = d i * x.ofLp i := by
    exact Matrix.mulVec_diagonal d x.ofLp i
  simpa only [hcoord, Real.norm_eq_abs, sq_abs, mul_pow] using
    mul_le_mul_of_nonneg_right hdi (sq_nonneg (x.ofLp i))

/-- An orthonormal coordinate frame has a contractive transpose. -/
theorem orthonormal_transpose_norm_apply_le {p k : ℕ} {U : Matrix (Fin p) (Fin k) ℝ}
    (hU : U.IsOrthonormalCols) (x : EuclideanSpace ℝ (Fin p)) :
    ‖Uᵀ.toEuclideanLin x‖ ≤ ‖x‖ := by
  calc
    ‖Uᵀ.toEuclideanLin x‖ ≤ Matrix.spectralNorm Uᵀ * ‖x‖ :=
      Matrix.norm_toEuclideanLin_le_spectralNorm Uᵀ x
    _ = Matrix.spectralNorm U * ‖x‖ := by rw [Matrix.spectralNorm_transpose]
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hU.spectralNorm_le_one (norm_nonneg x)
    _ = ‖x‖ := one_mul _

/-- The leading eigenblock expands every leading coordinate vector by at least
the last leading singular value. -/
theorem top_eigenblock_norm_lower {p k : ℕ} (hk : 0 < k) (hkp : k ≤ p)
    {M Q : Matrix (Fin p) (Fin p) ℝ} {d : Fin p → ℝ}
    (hQ : Matrix.IsAbsSortedEigendecomp M Q d) (x : EuclideanSpace ℝ (Fin p)) :
    M.singularValue (k - 1) * ‖(Matrix.topCols k hkp Q)ᵀ.toEuclideanLin x‖ ≤
      ‖((Matrix.topCols k hkp Q)ᵀ * M).toEuclideanLin x‖ := by
  have haction : (Matrix.topCols k hkp Q)ᵀ * M =
      Matrix.diagonal (fun i ↦ d (Fin.castLE hkp i)) * (Matrix.topCols k hkp Q)ᵀ := by
    have h := congrArg Matrix.transpose (hQ.mul_topCols hkp)
    rwa [Matrix.transpose_mul, hQ.isSymm.eq, Matrix.transpose_mul,
      Matrix.diagonal_transpose] at h
  rw [haction, euclidean_mul_apply]
  apply diagonal_norm_lower _ (Matrix.singularValue_nonneg M (k - 1))
  intro i
  have hindex : Fin.castLE hkp i ≤ (⟨k - 1, by omega⟩ : Fin p) := by
    apply Fin.le_iff_val_le_val.mpr
    simp only [Fin.val_castLE]
    omega
  have h := hQ.antitone_abs hindex
  simpa only [hQ.abs_eigenvalue_eq_singularValue ⟨k - 1, by omega⟩] using h

/-- The trailing eigenblock expands every trailing coordinate vector by at most
the first trailing singular value. -/
theorem compl_eigenblock_norm_upper {p k : ℕ} (hkp : k < p)
    {M Q : Matrix (Fin p) (Fin p) ℝ} {d : Fin p → ℝ}
    (hQ : Matrix.IsAbsSortedEigendecomp M Q d) (x : EuclideanSpace ℝ (Fin p)) :
    ‖((Matrix.complCols k hkp.le Q)ᵀ * M).toEuclideanLin x‖ ≤
      M.singularValue k * ‖(Matrix.complCols k hkp.le Q)ᵀ.toEuclideanLin x‖ := by
  rw [hQ.complCols_transpose_mul, euclidean_mul_apply]
  apply diagonal_norm_upper _ (Matrix.singularValue_nonneg M k)
  intro i
  have hindex : (⟨k, hkp⟩ : Fin p) ≤ ⟨k + i.val, by omega⟩ := by
    exact Nat.le_add_right k i.val
  have h := hQ.antitone_abs hindex
  simpa only [hQ.abs_eigenvalue_eq_singularValue ⟨k, hkp⟩] using h

/-- Lemma 15, in homogeneous form: the spectral perturbation subtracts at most
`Λ‖x‖` from the signal floor and adds at most `Λ‖x‖` to the complement ceiling. -/
theorem perVector_amplification {p k : ℕ} (hk : 0 < k) (hkp : k < p)
    {M Q E : Matrix (Fin p) (Fin p) ℝ} {d : Fin p → ℝ}
    (hQ : Matrix.IsAbsSortedEigendecomp M Q d) {Λ : ℝ}
    (hE : Matrix.spectralNorm E ≤ Λ) (x : EuclideanSpace ℝ (Fin p)) :
    M.singularValue (k - 1) * ‖(Matrix.topCols k hkp.le Q)ᵀ.toEuclideanLin x‖ -
        Λ * ‖x‖ ≤ ‖((Matrix.topCols k hkp.le Q)ᵀ * (M + E)).toEuclideanLin x‖ ∧
    ‖((Matrix.complCols k hkp.le Q)ᵀ * (M + E)).toEuclideanLin x‖ ≤
      M.singularValue k * ‖(Matrix.complCols k hkp.le Q)ᵀ.toEuclideanLin x‖ +
        Λ * ‖x‖ := by
  have hnoise : ‖E.toEuclideanLin x‖ ≤ Λ * ‖x‖ :=
    (Matrix.norm_toEuclideanLin_le_spectralNorm E x).trans
      (mul_le_mul_of_nonneg_right hE (norm_nonneg x))
  have htop := Matrix.topCols_isOrthonormalCols k hkp.le hQ.mem_orthogonalGroup
  have hcompl := Matrix.complCols_isOrthonormalCols k hkp.le hQ.mem_orthogonalGroup
  have htopnoise : ‖((Matrix.topCols k hkp.le Q)ᵀ * E).toEuclideanLin x‖ ≤ Λ * ‖x‖ := by
    rw [euclidean_mul_apply]
    exact (orthonormal_transpose_norm_apply_le htop _).trans hnoise
  have hcomplnoise : ‖((Matrix.complCols k hkp.le Q)ᵀ * E).toEuclideanLin x‖ ≤
      Λ * ‖x‖ := by
    rw [euclidean_mul_apply]
    exact (orthonormal_transpose_norm_apply_le hcompl _).trans hnoise
  constructor
  · have hfloor := top_eigenblock_norm_lower hk hkp.le hQ x
    have htriangle := norm_add_le
      (((Matrix.topCols k hkp.le Q)ᵀ * M).toEuclideanLin x +
        ((Matrix.topCols k hkp.le Q)ᵀ * E).toEuclideanLin x)
      (-((Matrix.topCols k hkp.le Q)ᵀ * E).toEuclideanLin x)
    simp only [add_neg_cancel_right, norm_neg] at htriangle
    rw [Matrix.mul_add, map_add, LinearMap.add_apply]
    linarith
  · have hceiling := compl_eigenblock_norm_upper hkp hQ x
    rw [Matrix.mul_add, map_add, LinearMap.add_apply]
    exact (norm_add_le _ _).trans (add_le_add hceiling hcomplnoise)

/-- The unit-vector form stated as Lemma 15 in the source. -/
theorem perVector_amplification_unit {p k : ℕ} (hk : 0 < k) (hkp : k < p)
    {M Q E : Matrix (Fin p) (Fin p) ℝ} {d : Fin p → ℝ}
    (hQ : Matrix.IsAbsSortedEigendecomp M Q d) {Λ : ℝ}
    (hE : Matrix.spectralNorm E ≤ Λ) (x : EuclideanSpace ℝ (Fin p)) (hx : ‖x‖ = 1) :
    M.singularValue (k - 1) * ‖(Matrix.topCols k hkp.le Q)ᵀ.toEuclideanLin x‖ -
        Λ ≤ ‖((Matrix.topCols k hkp.le Q)ᵀ * (M + E)).toEuclideanLin x‖ ∧
    ‖((Matrix.complCols k hkp.le Q)ᵀ * (M + E)).toEuclideanLin x‖ ≤
      M.singularValue k * ‖(Matrix.complCols k hkp.le Q)ᵀ.toEuclideanLin x‖ + Λ := by
  simpa only [hx, mul_one] using perVector_amplification hk hkp hQ hE x

/-- Corollary 16: the signal floor is positive in the standing regime, so the
complement-to-signal ratio may be bounded by dividing the two genuine norm bounds. -/
theorem perVector_ratio {p k : ℕ} (hk : 0 < k) (hkp : k < p)
    {M Q E : Matrix (Fin p) (Fin p) ℝ} {d : Fin p → ℝ}
    (hQ : Matrix.IsAbsSortedEigendecomp M Q d) {δ noise Λ ε η : ℝ}
    (hreg : AmplificationRegime δ noise Λ ε η)
    (hgap : δ + noise ≤ M.singularValue (k - 1)) (hE : Matrix.spectralNorm E ≤ Λ)
    (x : EuclideanSpace ℝ (Fin p)) (hx : ‖x‖ = 1)
    (hangle : Real.sqrt (1 - (ε + η) ^ 2) ≤
      ‖(Matrix.topCols k hkp.le Q)ᵀ.toEuclideanLin x‖) :
    0 < M.singularValue (k - 1) * ‖(Matrix.topCols k hkp.le Q)ᵀ.toEuclideanLin x‖ - Λ ∧
    ‖((Matrix.complCols k hkp.le Q)ᵀ * (M + E)).toEuclideanLin x‖ /
        ‖((Matrix.topCols k hkp.le Q)ᵀ * (M + E)).toEuclideanLin x‖ ≤
      (M.singularValue k * ‖(Matrix.complCols k hkp.le Q)ᵀ.toEuclideanLin x‖ + Λ) /
        (M.singularValue (k - 1) * ‖(Matrix.topCols k hkp.le Q)ᵀ.toEuclideanLin x‖ - Λ) := by
  have hlarge : (δ + noise) * (19 / 20 : ℝ) ≤
      M.singularValue (k - 1) * ‖(Matrix.topCols k hkp.le Q)ᵀ.toEuclideanLin x‖ :=
    mul_le_mul hgap (hreg.sqrt_combined_lower.trans hangle) (by norm_num)
      (Matrix.singularValue_nonneg M (k - 1))
  have hpositive : 0 < M.singularValue (k - 1) *
      ‖(Matrix.topCols k hkp.le Q)ᵀ.toEuclideanLin x‖ - Λ := by
    linarith [hreg.budget_le, hreg.gap_pos, hreg.noise_nonneg]
  have hbounds := perVector_amplification_unit hk hkp hQ hE x hx
  refine ⟨hpositive, ?_⟩
  exact (div_le_div_of_nonneg_left (norm_nonneg _) hpositive hbounds.1).trans
    (div_le_div_of_nonneg_right hbounds.2 hpositive.le)

end

end

end Papers.arxiv_1902_03223
