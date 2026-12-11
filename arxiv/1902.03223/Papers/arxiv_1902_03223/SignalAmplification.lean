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

public import Papers.arxiv_1902_03223.PerVectorAmplification
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signal amplification

Proposition 19 of arXiv:1902.03223v4. This file transfers the per-vector bounds to
an entire nearby signal frame. Singular values and projector distances remain
those of the actual matrices throughout the argument.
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

/-- A projector-distance bound gives the exact lower bound on the last
cross-Gram singular value. -/
theorem cross_singularValue_lower_of_distance_le {p k : ℕ} (hk : 0 < k)
    {U W : Matrix (Fin p) (Fin k) ℝ} (hU : U.IsOrthonormalCols)
    (hW : W.IsOrthonormalCols) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρone : ρ < 1)
    (hdist : Matrix.spectralNorm (U * Uᵀ - W * Wᵀ) ≤ ρ) :
    Real.sqrt (1 - ρ ^ 2) ≤ (Uᵀ * W).singularValue (k - 1) := by
  have hnonneg := Matrix.singularValue_nonneg (Uᵀ * W) (k - 1)
  have hone := Matrix.singularValue_transpose_mul_le_one
    (Matrix.mem_stiefelMatrixSet_iff.mpr hU) (Matrix.mem_stiefelMatrixSet_iff.mpr hW)
    (k - 1)
  have hrad : 0 ≤ 1 - (Uᵀ * W).singularValue (k - 1) ^ 2 := by nlinarith
  rw [projector_distance_eq_sqrt_cross_singularValue hk hU hW] at hdist
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hdist 2
  rw [Real.sq_sqrt hrad] at hsq
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) hnonneg).mp
  rw [Real.sq_sqrt (show 0 ≤ 1 - ρ ^ 2 by nlinarith)]
  linarith

/-- Every vector in a nearby frame has the leading floor and trailing ceiling
specified by the same projector-distance bound. -/
theorem frame_coordinate_bounds {p k : ℕ} (hk : 0 < k)
    {U W : Matrix (Fin p) (Fin k) ℝ} {Up : Matrix (Fin p) (Fin (p - k)) ℝ}
    (hU : U.IsOrthonormalCols) (hW : W.IsOrthonormalCols) (hUp : Up.IsOrthonormalCols)
    (hsum : U * Uᵀ + Up * Upᵀ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρone : ρ < 1)
    (hdist : Matrix.spectralNorm (U * Uᵀ - W * Wᵀ) ≤ ρ)
    (z : EuclideanSpace ℝ (Fin k)) :
    Real.sqrt (1 - ρ ^ 2) * ‖z‖ ≤ ‖(Uᵀ * W).toEuclideanLin z‖ ∧
      ‖(Upᵀ * W).toEuclideanLin z‖ ≤ ρ * ‖z‖ := by
  constructor
  · exact (mul_le_mul_of_nonneg_right
      (cross_singularValue_lower_of_distance_le hk hU hW hρ hρone hdist)
      (norm_nonneg z)).trans
        (Matrix.singularValue_min_mul_norm_le_norm_apply hk (Uᵀ * W) z)
  · have hcross := Matrix.spectralNorm_proj_sub_eq_spectralNorm_compl_transpose_mul
      hW hU hUp hsum
    rw [Matrix.spectralNorm_sub_rev] at hcross
    have hnorm : Matrix.spectralNorm (Upᵀ * W) ≤ ρ := hcross.symm.trans_le hdist
    exact (Matrix.norm_toEuclideanLin_le_spectralNorm (Upᵀ * W) z).trans
      (mul_le_mul_of_nonneg_right hnorm (norm_nonneg z))

/-- Signal and complement coordinates of the multiplied frame have homogeneous
bounds, uniformly over every coefficient vector. -/
theorem signal_vector_bounds {p k : ℕ} (hk : 0 < k) (hkp : k < p)
    {M Q E : Matrix (Fin p) (Fin p) ℝ} {d : Fin p → ℝ}
    (hQ : Matrix.IsAbsSortedEigendecomp M Q d)
    {W : Matrix (Fin p) (Fin k) ℝ} (hW : W.IsOrthonormalCols)
    {Λ ρ : ℝ} (hE : Matrix.spectralNorm E ≤ Λ) (hρ : 0 ≤ ρ) (hρone : ρ < 1)
    (hdist : Matrix.spectralNorm
      (Matrix.topCols k hkp.le Q * (Matrix.topCols k hkp.le Q)ᵀ - W * Wᵀ) ≤ ρ)
    (z : EuclideanSpace ℝ (Fin k)) :
    (M.singularValue (k - 1) * Real.sqrt (1 - ρ ^ 2) - Λ) * ‖z‖ ≤
        ‖((Matrix.topCols k hkp.le Q)ᵀ * ((M + E) * W)).toEuclideanLin z‖ ∧
    ‖((Matrix.complCols k hkp.le Q)ᵀ * ((M + E) * W)).toEuclideanLin z‖ ≤
      (M.singularValue k * ρ + Λ) * ‖z‖ := by
  have htop := Matrix.topCols_isOrthonormalCols k hkp.le hQ.mem_orthogonalGroup
  have hcompl := Matrix.complCols_isOrthonormalCols k hkp.le hQ.mem_orthogonalGroup
  have hsum := Matrix.topCols_mul_transpose_add_complCols k hkp.le hQ.mem_orthogonalGroup
  have hcoords := frame_coordinate_bounds hk htop hW hcompl hsum hρ hρone hdist z
  have hb := perVector_amplification hk hkp hQ hE (W.toEuclideanLin z)
  rw [hW.norm_toEuclideanLin] at hb
  simp only [euclidean_mul_apply] at hcoords ⊢
  simp only [euclidean_mul_apply] at hb
  constructor
  · have hm := mul_le_mul_of_nonneg_left hcoords.1
      (Matrix.singularValue_nonneg M (k - 1))
    nlinarith [hb.1]
  · have hm := mul_le_mul_of_nonneg_left hcoords.2 (Matrix.singularValue_nonneg M k)
    nlinarith [hb.2]

/-- A uniform lower stretch bound controls the actual last singular value. -/
theorem singularValue_lower_of_norm_apply {p k : ℕ} (hk : 0 < k)
    (X : Matrix (Fin p) (Fin k) ℝ) {c : ℝ}
    (h : ∀ z : EuclideanSpace ℝ (Fin k), c * ‖z‖ ≤ ‖X.toEuclideanLin z‖) :
    c ≤ X.singularValue (k - 1) := by
  let i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin k))) :=
    ⟨k - 1, by simpa only [finrank_euclideanSpace, Fintype.card_fin] using
      Nat.sub_lt hk (by decide : 0 < 1)⟩
  have hbound := h (X.toEuclideanLin.rightSingularBasis i)
  rw [OrthonormalBasis.norm_eq_one, mul_one,
    LinearMap.norm_apply_rightSingularBasis] at hbound
  exact hbound

/-- The first assertion of Proposition 19: the actual last singular value of the
multiplied signal frame stays above the signal floor. -/
theorem signal_amplification_singularValue {p k : ℕ} (hk : 0 < k) (hkp : k < p)
    {M Q E : Matrix (Fin p) (Fin p) ℝ} {d : Fin p → ℝ}
    (hQ : Matrix.IsAbsSortedEigendecomp M Q d)
    {W : Matrix (Fin p) (Fin k) ℝ} (hW : W.IsOrthonormalCols)
    {δ noise Λ ε η : ℝ} (hreg : AmplificationRegime δ noise Λ ε η)
    (hgap : δ + noise ≤ M.singularValue (k - 1)) (hE : Matrix.spectralNorm E ≤ Λ)
    (hdist : Matrix.spectralNorm
      (Matrix.topCols k hkp.le Q * (Matrix.topCols k hkp.le Q)ᵀ - W * Wᵀ) ≤ ε + η) :
    Real.sqrt (1 - (ε + η) ^ 2) * (δ + noise) - Λ ≤
      ((M + E) * W).singularValue (k - 1) := by
  have hr : 0 ≤ ε + η := (add_pos_of_pos_of_nonneg hreg.epsilon_pos hreg.eta_nonneg).le
  have hrone : ε + η < 1 := by linarith [hreg.combined_le_three_tenths]
  have htop := Matrix.topCols_isOrthonormalCols k hkp.le hQ.mem_orthogonalGroup
  apply singularValue_lower_of_norm_apply hk
  intro z
  have hb := (signal_vector_bounds hk hkp hQ hW hE hr hrone hdist z).1
  have hproj := orthonormal_transpose_norm_apply_le htop (((M + E) * W).toEuclideanLin z)
  rw [← euclidean_mul_apply] at hproj
  have hm := mul_le_mul_of_nonneg_right hgap hreg.sqrt_combined_pos.le
  have hmz := mul_le_mul_of_nonneg_right hm (norm_nonneg z)
  nlinarith

/-- The signal floor is positive, so the multiplication preserves full column rank. -/
theorem signal_amplification_rank {p k : ℕ} (hk : 0 < k) (hkp : k < p)
    {M Q E : Matrix (Fin p) (Fin p) ℝ} {d : Fin p → ℝ}
    (hQ : Matrix.IsAbsSortedEigendecomp M Q d)
    {W : Matrix (Fin p) (Fin k) ℝ} (hW : W.IsOrthonormalCols)
    {δ noise Λ ε η : ℝ} (hreg : AmplificationRegime δ noise Λ ε η)
    (hgap : δ + noise ≤ M.singularValue (k - 1)) (hE : Matrix.spectralNorm E ≤ Λ)
    (hdist : Matrix.spectralNorm
      (Matrix.topCols k hkp.le Q * (Matrix.topCols k hkp.le Q)ᵀ - W * Wᵀ) ≤ ε + η) :
    ((M + E) * W).rank = k := by
  have hpos := (signal_floor_pos hreg).trans_le
    (signal_amplification_singularValue hk hkp hQ hW hreg hgap hE hdist)
  have hrank := (Matrix.singularValue_pos_iff ((M + E) * W) (k - 1)).mp hpos
  have hupper : ((M + E) * W).rank ≤ k := by
    simpa only [Fintype.card_fin] using Matrix.rank_le_card_width ((M + E) * W)
  omega

private theorem component_bound {a b n ε : ℝ} (hb : 0 ≤ b)
    (hn : 0 ≤ n) (hε : 0 ≤ ε) (hεone : ε ≤ 1)
    (hsplit : a ^ 2 + b ^ 2 = n ^ 2)
    (hangle : b * Real.sqrt (1 - ε ^ 2) ≤ a * ε) : b ≤ ε * n := by
  have hrad : 0 ≤ 1 - ε ^ 2 := by nlinarith
  have hsq := pow_le_pow_left₀ (mul_nonneg hb (Real.sqrt_nonneg _)) hangle 2
  apply (sq_le_sq₀ hb (mul_nonneg hε hn)).mp
  calc
    b ^ 2 = (b * Real.sqrt (1 - ε ^ 2)) ^ 2 + ε ^ 2 * b ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hrad]
      ring
    _ ≤ (a * ε) ^ 2 + ε ^ 2 * b ^ 2 := add_le_add hsq le_rfl
    _ = (ε * n) ^ 2 := by simp only [mul_pow]; rw [← hsplit]; ring

/-- Every direction in the output range lies in the tightened signal cone. -/
theorem signal_amplification_cone {p k : ℕ} (hk : 0 < k) (hkp : k < p)
    {M Q E : Matrix (Fin p) (Fin p) ℝ} {d : Fin p → ℝ}
    (hQ : Matrix.IsAbsSortedEigendecomp M Q d)
    {W : Matrix (Fin p) (Fin k) ℝ} (hW : W.IsOrthonormalCols)
    {δ noise Λ ε η : ℝ} (hreg : AmplificationRegime δ noise Λ ε η)
    (hgap : δ + noise ≤ M.singularValue (k - 1)) (htail : M.singularValue k = noise)
    (hE : Matrix.spectralNorm E ≤ Λ)
    (hdist : Matrix.spectralNorm
      (Matrix.topCols k hkp.le Q * (Matrix.topCols k hkp.le Q)ᵀ - W * Wᵀ) ≤ ε + η)
    (z : EuclideanSpace ℝ (Fin k)) :
    ‖((Matrix.complCols k hkp.le Q)ᵀ * ((M + E) * W)).toEuclideanLin z‖ ≤
      ε * ‖((M + E) * W).toEuclideanLin z‖ := by
  have hr : 0 ≤ ε + η := (add_pos_of_pos_of_nonneg hreg.epsilon_pos hreg.eta_nonneg).le
  have hrone : ε + η < 1 := by linarith [hreg.combined_le_three_tenths]
  have hb := signal_vector_bounds hk hkp hQ hW hE hr hrone hdist z
  rw [htail] at hb
  have hupper := mul_le_mul_of_nonneg_right hb.2 hreg.sqrt_epsilon_pos.le
  have hlower := mul_le_mul_of_nonneg_right hb.1 hreg.epsilon_pos.le
  have hmargin := mul_le_mul_of_nonneg_right (signal_cross_margin hreg hgap).le
    (norm_nonneg z)
  have hangle :
      ‖((Matrix.complCols k hkp.le Q)ᵀ * ((M + E) * W)).toEuclideanLin z‖ *
          Real.sqrt (1 - ε ^ 2) ≤
        ‖((Matrix.topCols k hkp.le Q)ᵀ * ((M + E) * W)).toEuclideanLin z‖ * ε := by
    nlinarith
  have hsum := Matrix.topCols_mul_transpose_add_complCols k hkp.le hQ.mem_orthogonalGroup
  have hsplit := subspace_pythagoras _ _ hsum (((M + E) * W).toEuclideanLin z)
  simp only [← euclidean_mul_apply] at hsplit
  exact component_bound (norm_nonneg _) (norm_nonneg _)
    hreg.epsilon_pos.le (by linarith [hreg.epsilon_le]) hsplit hangle

/-- A full-rank rectangular matrix has a genuine orthonormal frame with the same
Euclidean column space. The witness comes from the canonical singular-subspace API. -/
theorem exists_orthonormal_frame_of_rank {p k : ℕ} (hkp : k ≤ p)
    {X : Matrix (Fin p) (Fin k) ℝ} (hrank : X.rank = k) :
    ∃ B : Matrix (Fin p) (Fin k) ℝ, B.IsOrthonormalCols ∧
      LinearMap.range B.toEuclideanLin = LinearMap.range X.toEuclideanLin := by
  obtain ⟨B, hB⟩ := Matrix.exists_isTopLeftSingularBasis X
    (by simpa only [Fintype.card_fin] using hkp)
  obtain ⟨hBo, hBX⟩ := (Matrix.isTopLeftSingularBasis_iff_of_rank_eq hrank B).mp hB
  have hrange : LinearMap.range X.toEuclideanLin ≤ LinearMap.range B.toEuclideanLin := by
    rintro _ ⟨x, rfl⟩
    refine ⟨(Bᵀ * X).toEuclideanLin x, ?_⟩
    rw [← euclidean_mul_apply, ← Matrix.mul_assoc, hBX]
  have hdim : Module.finrank ℝ (LinearMap.range X.toEuclideanLin) =
      Module.finrank ℝ (LinearMap.range B.toEuclideanLin) := by
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin X,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin B, hrank, hBo.rank_eq]
  exact ⟨B, hBo, (Submodule.eq_of_le_of_finrank_eq hrange hdim).symm⟩

/-- The distance conclusion of Proposition 19 holds for every orthonormal basis
of the multiplied frame's actual column space. -/
theorem signal_amplification_distance {p k : ℕ} (hk : 0 < k) (hkp : k < p)
    {M Q E : Matrix (Fin p) (Fin p) ℝ} {d : Fin p → ℝ}
    (hQ : Matrix.IsAbsSortedEigendecomp M Q d)
    {W : Matrix (Fin p) (Fin k) ℝ} (hW : W.IsOrthonormalCols)
    {δ noise Λ ε η : ℝ} (hreg : AmplificationRegime δ noise Λ ε η)
    (hgap : δ + noise ≤ M.singularValue (k - 1)) (htail : M.singularValue k = noise)
    (hE : Matrix.spectralNorm E ≤ Λ)
    (hdist : Matrix.spectralNorm
      (Matrix.topCols k hkp.le Q * (Matrix.topCols k hkp.le Q)ᵀ - W * Wᵀ) ≤ ε + η)
    {B : Matrix (Fin p) (Fin k) ℝ} (hB : B.IsOrthonormalCols)
    (hrange : LinearMap.range B.toEuclideanLin =
      LinearMap.range ((M + E) * W).toEuclideanLin) :
    Matrix.spectralNorm
      (Matrix.topCols k hkp.le Q * (Matrix.topCols k hkp.le Q)ᵀ - B * Bᵀ) ≤ ε := by
  have htop := Matrix.topCols_isOrthonormalCols k hkp.le hQ.mem_orthogonalGroup
  have hcompl := Matrix.complCols_isOrthonormalCols k hkp.le hQ.mem_orthogonalGroup
  have hsum := Matrix.topCols_mul_transpose_add_complCols k hkp.le hQ.mem_orthogonalGroup
  have hcross := Matrix.spectralNorm_proj_sub_eq_spectralNorm_compl_transpose_mul
    hB htop hcompl hsum
  rw [Matrix.spectralNorm_sub_rev] at hcross
  rw [hcross]
  apply (Matrix.spectralNorm_le_iff hreg.epsilon_pos.le).mpr
  intro z
  have hmem : B.toEuclideanLin z ∈ LinearMap.range ((M + E) * W).toEuclideanLin := by
    rw [← hrange]
    exact ⟨z, rfl⟩
  obtain ⟨w, hw⟩ := hmem
  have hcone := signal_amplification_cone hk hkp hQ hW hreg hgap htail hE hdist w
  simpa only [euclidean_mul_apply, hw, hB.norm_toEuclideanLin] using hcone

/-- Proposition 19, including existence of the output orthonormal frame: the
signal stays full rank, retains its singular-value floor, and its actual column
space returns from distance `ε + η` to distance at most `ε`. -/
theorem signal_amplification {p k : ℕ} (hk : 0 < k) (hkp : k < p)
    {M Q E : Matrix (Fin p) (Fin p) ℝ} {d : Fin p → ℝ}
    (hQ : Matrix.IsAbsSortedEigendecomp M Q d)
    {W : Matrix (Fin p) (Fin k) ℝ} (hW : W.IsOrthonormalCols)
    {δ noise Λ ε η : ℝ} (hreg : AmplificationRegime δ noise Λ ε η)
    (hgap : δ + noise ≤ M.singularValue (k - 1)) (htail : M.singularValue k = noise)
    (hE : Matrix.spectralNorm E ≤ Λ)
    (hdist : Matrix.spectralNorm
      (Matrix.topCols k hkp.le Q * (Matrix.topCols k hkp.le Q)ᵀ - W * Wᵀ) ≤ ε + η) :
    Real.sqrt (1 - (ε + η) ^ 2) * (δ + noise) - Λ ≤
        ((M + E) * W).singularValue (k - 1) ∧
    ∃ B : Matrix (Fin p) (Fin k) ℝ, B.IsOrthonormalCols ∧
      LinearMap.range B.toEuclideanLin = LinearMap.range ((M + E) * W).toEuclideanLin ∧
      Matrix.spectralNorm
        (Matrix.topCols k hkp.le Q * (Matrix.topCols k hkp.le Q)ᵀ - B * Bᵀ) ≤ ε := by
  have hrank := signal_amplification_rank hk hkp hQ hW hreg hgap hE hdist
  obtain ⟨B, hB, hrange⟩ := exists_orthonormal_frame_of_rank hkp.le hrank
  exact ⟨signal_amplification_singularValue hk hkp hQ hW hreg hgap hE hdist,
    B, hB, hrange, signal_amplification_distance hk hkp hQ hW hreg hgap htail hE hdist hB hrange⟩

end

end

end Papers.arxiv_1902_03223
