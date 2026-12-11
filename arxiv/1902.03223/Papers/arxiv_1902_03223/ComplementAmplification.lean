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

public import Papers.arxiv_1902_03223.SignalAmplification
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orthogonal amplification

Proposition 18 of arXiv:1902.03223v4. The complement frame is constructed in the
preimage of the given target range. The construction works even when the
perturbed multiplication matrix is singular.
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

private theorem inner_transpose {p k : ℕ} (A : Matrix (Fin p) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin k)) (y : EuclideanSpace ℝ (Fin p)) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  have hconj : Aᵀ = Aᴴ := by ext i j; simp
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

/-- A square linear map has an orthonormal `(p-k)`-frame mapped into any prescribed
orthonormal `(p-k)`-dimensional target range. No invertibility assumption is needed. -/
theorem exists_complement_preimage_frame {p k : ℕ} (hkp : k ≤ p)
    (F : Matrix (Fin p) (Fin p) ℝ) {Y : Matrix (Fin p) (Fin (p - k)) ℝ}
    (hY : Y.IsOrthonormalCols) :
    ∃ N : Matrix (Fin p) (Fin (p - k)) ℝ, N.IsOrthonormalCols ∧
      LinearMap.range (F * N).toEuclideanLin ≤ LinearMap.range Y.toEuclideanLin := by
  have hYcomp := Matrix.exists_isOrthonormalCols_compl hY
  obtain ⟨Yp, _, _, hYsum⟩ := hYcomp
  let C := Ypᵀ * F
  obtain ⟨B, hB⟩ := Matrix.exists_isTopLeftSingularBasis Cᵀ
    (by simpa only [Fintype.card_fin] using hkp)
  have hBo := (Matrix.isTopLeftSingularBasis_def Cᵀ k B).mp hB
  obtain ⟨N, hN, hBN, _⟩ := Matrix.exists_isOrthonormalCols_compl hBo.1
  have hrank : Cᵀ.rank ≤ k := by
    rw [Matrix.rank_transpose]
    have h : C.rank ≤ p - (p - k) := by
      simpa only [Fintype.card_fin] using Matrix.rank_le_card_height C
    omega
  have hszero := Matrix.singularValue_eq_zero_of_rank_le hrank
  have hCN : C * N = 0 := by
    apply Matrix.toEuclideanLin.injective
    apply LinearMap.ext
    intro z
    rw [map_zero, LinearMap.zero_apply, euclidean_mul_apply]
    have hmem : N.toEuclideanLin z ∈ (LinearMap.range B.toEuclideanLin)ᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro _ ⟨w, rfl⟩
      rw [inner_transpose, ← euclidean_mul_apply, hBN]
      simp
    have hb := hBo.2.2.2 (N.toEuclideanLin z) hmem
    rw [Matrix.transpose_transpose, hszero, zero_mul] at hb
    exact norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))
  have hzero : Ypᵀ * (F * N) = 0 := by
    simpa only [C, Matrix.mul_assoc] using hCN
  have hfactor : F * N = Y * (Yᵀ * (F * N)) := by
    calc
      F * N = 1 * (F * N) := (Matrix.one_mul _).symm
      _ = (Y * Yᵀ + Yp * Ypᵀ) * (F * N) := by rw [hYsum]
      _ = Y * (Yᵀ * (F * N)) := by
        rw [Matrix.add_mul]
        simp only [Matrix.mul_assoc, hzero, Matrix.mul_zero, add_zero]
  refine ⟨N, hN, ?_⟩
  rintro _ ⟨x, rfl⟩
  refine ⟨(Yᵀ * (F * N)).toEuclideanLin x, ?_⟩
  rw [← euclidean_mul_apply, ← hfactor]

/-- A frame-overlap bound controls every direction in that frame's actual range. -/
theorem range_coordinate_bound {p k r : ℕ} (U : Matrix (Fin p) (Fin k) ℝ)
    {Y : Matrix (Fin p) (Fin r) ℝ} (hY : Y.IsOrthonormalCols) {ρ : ℝ}
    (hoverlap : Matrix.spectralNorm (Uᵀ * Y) ≤ ρ)
    {y : EuclideanSpace ℝ (Fin p)} (hy : y ∈ LinearMap.range Y.toEuclideanLin) :
    ‖Uᵀ.toEuclideanLin y‖ ≤ ρ * ‖y‖ := by
  obtain ⟨z, rfl⟩ := hy
  rw [hY.norm_toEuclideanLin, ← euclidean_mul_apply]
  exact (Matrix.norm_toEuclideanLin_le_spectralNorm (Uᵀ * Y) z).trans
    (mul_le_mul_of_nonneg_right hoverlap (norm_nonneg z))

/-- Every preimage of the admissible target range has leading component at most
`ε` times its norm. This is the strict-margin step in Proposition 18. -/
theorem complement_preimage_coordinate_bound {p k : ℕ} (hk : 0 < k) (hkp : k < p)
    {M Q E : Matrix (Fin p) (Fin p) ℝ} {d : Fin p → ℝ}
    (hQ : Matrix.IsAbsSortedEigendecomp M Q d)
    {Y : Matrix (Fin p) (Fin (p - k)) ℝ} (hY : Y.IsOrthonormalCols)
    {δ noise Λ ε η : ℝ} (hreg : AmplificationRegime δ noise Λ ε η)
    (hgap : δ + noise ≤ M.singularValue (k - 1)) (htail : M.singularValue k = noise)
    (hE : Matrix.spectralNorm E ≤ Λ)
    (hoverlap : Matrix.spectralNorm ((Matrix.topCols k hkp.le Q)ᵀ * Y) ≤ ε + η)
    (x : EuclideanSpace ℝ (Fin p))
    (himage : (M + E).toEuclideanLin x ∈ LinearMap.range Y.toEuclideanLin) :
    ‖(Matrix.topCols k hkp.le Q)ᵀ.toEuclideanLin x‖ ≤ ε * ‖x‖ := by
  by_cases hx : x = 0
  · subst x
    simp
  by_contra hnot
  have hbad := lt_of_not_ge hnot
  have hsum := Matrix.topCols_mul_transpose_add_complCols k hkp.le hQ.mem_orthogonalGroup
  have hsplit := subspace_pythagoras _ _ hsum x
  have hepsrad : 0 ≤ 1 - ε ^ 2 := by
    nlinarith [hreg.epsilon_pos, hreg.epsilon_le]
  have hbad_sq := pow_le_pow_left₀ (mul_nonneg hreg.epsilon_pos.le (norm_nonneg x))
    hbad.le 2
  have hcomp : ‖(Matrix.complCols k hkp.le Q)ᵀ.toEuclideanLin x‖ ≤
      Real.sqrt (1 - ε ^ 2) * ‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg hreg.sqrt_epsilon_pos.le (norm_nonneg x))).mp
    rw [mul_pow, Real.sq_sqrt hepsrad]
    nlinarith
  have hb := perVector_amplification hk hkp hQ hE x
  rw [htail] at hb
  have hlead := mul_le_mul_of_nonneg_left hbad.le
    (Matrix.singularValue_nonneg M (k - 1))
  have htrail := mul_le_mul_of_nonneg_left hcomp hreg.noise_nonneg
  have hfloor : (M.singularValue (k - 1) * ε - Λ) * ‖x‖ ≤
      ‖((Matrix.topCols k hkp.le Q)ᵀ * (M + E)).toEuclideanLin x‖ := by
    nlinarith [hb.1]
  have hceiling : ‖((Matrix.complCols k hkp.le Q)ᵀ * (M + E)).toEuclideanLin x‖ ≤
      (noise * Real.sqrt (1 - ε ^ 2) + Λ) * ‖x‖ := by
    nlinarith [hb.2]
  have hr : 0 ≤ ε + η := (add_pos_of_pos_of_nonneg hreg.epsilon_pos hreg.eta_nonneg).le
  have hrone : ε + η < 1 := by linarith [hreg.combined_le_three_tenths]
  have hsmall := range_coordinate_bound _ hY hoverlap himage
  have htilt := subspace_tilt_bound _ _ hsum ((M + E).toEuclideanLin x) hr hrone hsmall
  have htilt' := (le_div_iff₀ hreg.sqrt_combined_pos).mp htilt
  have hsmallq := mul_le_mul_of_nonneg_right hsmall hreg.sqrt_combined_pos.le
  have htiltr := mul_le_mul_of_nonneg_left htilt' hr
  have hfloorq := mul_le_mul_of_nonneg_right hfloor hreg.sqrt_combined_pos.le
  have hceilingr := mul_le_mul_of_nonneg_left hceiling hr
  have hmargin := mul_lt_mul_of_pos_right (complement_cross_margin hreg hgap)
    (norm_pos_iff.mpr hx)
  simp only [← euclidean_mul_apply] at hsmallq htiltr
  nlinarith

/-- Every preimage direction has the complement ceiling inflated by the exact
tilt factor, as asserted in Proposition 18. -/
theorem complement_preimage_norm_bound {p k : ℕ} (hk : 0 < k) (hkp : k < p)
    {M Q E : Matrix (Fin p) (Fin p) ℝ} {d : Fin p → ℝ}
    (hQ : Matrix.IsAbsSortedEigendecomp M Q d)
    {Y : Matrix (Fin p) (Fin (p - k)) ℝ} (hY : Y.IsOrthonormalCols)
    {δ noise Λ ε η : ℝ} (hreg : AmplificationRegime δ noise Λ ε η)
    (htail : M.singularValue k = noise) (hE : Matrix.spectralNorm E ≤ Λ)
    (hoverlap : Matrix.spectralNorm ((Matrix.topCols k hkp.le Q)ᵀ * Y) ≤ ε + η)
    (x : EuclideanSpace ℝ (Fin p))
    (himage : (M + E).toEuclideanLin x ∈ LinearMap.range Y.toEuclideanLin) :
    ‖(M + E).toEuclideanLin x‖ ≤
      ((noise + Λ) / Real.sqrt (1 - (ε + η) ^ 2)) * ‖x‖ := by
  have hsum := Matrix.topCols_mul_transpose_add_complCols k hkp.le hQ.mem_orthogonalGroup
  have hcompl := Matrix.complCols_isOrthonormalCols k hkp.le hQ.mem_orthogonalGroup
  have hr : 0 ≤ ε + η := (add_pos_of_pos_of_nonneg hreg.epsilon_pos hreg.eta_nonneg).le
  have hrone : ε + η < 1 := by linarith [hreg.combined_le_three_tenths]
  have hsmall := range_coordinate_bound _ hY hoverlap himage
  have htilt := subspace_tilt_bound _ _ hsum ((M + E).toEuclideanLin x) hr hrone hsmall
  have hceiling := (perVector_amplification hk hkp hQ hE x).2
  rw [htail] at hceiling
  have hnorm := mul_le_mul_of_nonneg_left
    (orthonormal_transpose_norm_apply_le hcompl x) hreg.noise_nonneg
  have hbound : ‖((Matrix.complCols k hkp.le Q)ᵀ * (M + E)).toEuclideanLin x‖ ≤
      (noise + Λ) * ‖x‖ := by nlinarith
  simp only [← euclidean_mul_apply] at htilt
  calc
    ‖(M + E).toEuclideanLin x‖ ≤
        ((noise + Λ) * ‖x‖) / Real.sqrt (1 - (ε + η) ^ 2) :=
      htilt.trans (div_le_div_of_nonneg_right hbound hreg.sqrt_combined_pos.le)
    _ = ((noise + Λ) / Real.sqrt (1 - (ε + η) ^ 2)) * ‖x‖ := by ring

/-- Proposition 18: a genuine complement frame maps into the prescribed target
range, has leading overlap at most `ε`, and satisfies the complement norm ceiling. -/
theorem orthogonal_amplification {p k : ℕ} (hk : 0 < k) (hkp : k < p)
    {M Q E : Matrix (Fin p) (Fin p) ℝ} {d : Fin p → ℝ}
    (hQ : Matrix.IsAbsSortedEigendecomp M Q d)
    {Y : Matrix (Fin p) (Fin (p - k)) ℝ} (hY : Y.IsOrthonormalCols)
    {δ noise Λ ε η : ℝ} (hreg : AmplificationRegime δ noise Λ ε η)
    (hgap : δ + noise ≤ M.singularValue (k - 1)) (htail : M.singularValue k = noise)
    (hE : Matrix.spectralNorm E ≤ Λ)
    (hoverlap : Matrix.spectralNorm ((Matrix.topCols k hkp.le Q)ᵀ * Y) ≤ ε + η) :
    ∃ N : Matrix (Fin p) (Fin (p - k)) ℝ, N.IsOrthonormalCols ∧
      LinearMap.range ((M + E) * N).toEuclideanLin ≤ LinearMap.range Y.toEuclideanLin ∧
      Matrix.spectralNorm ((Matrix.topCols k hkp.le Q)ᵀ * N) ≤ ε ∧
      Matrix.spectralNorm ((M + E) * N) ≤
        (noise + Λ) / Real.sqrt (1 - (ε + η) ^ 2) := by
  obtain ⟨N, hN, hrange⟩ := exists_complement_preimage_frame hkp.le (M + E) hY
  have himage (z : EuclideanSpace ℝ (Fin (p - k))) :
      (M + E).toEuclideanLin (N.toEuclideanLin z) ∈ LinearMap.range Y.toEuclideanLin := by
    rw [← euclidean_mul_apply]
    exact hrange ⟨z, rfl⟩
  refine ⟨N, hN, hrange, ?_, ?_⟩
  · apply (Matrix.spectralNorm_le_iff hreg.epsilon_pos.le).mpr
    intro z
    have h := complement_preimage_coordinate_bound hk hkp hQ hY hreg hgap htail hE
      hoverlap (N.toEuclideanLin z) (himage z)
    simpa only [euclidean_mul_apply, hN.norm_toEuclideanLin] using h
  · apply (Matrix.spectralNorm_le_iff
      (div_pos (add_pos_of_nonneg_of_pos hreg.noise_nonneg hreg.budget_pos)
            hreg.sqrt_combined_pos).le).mpr
    intro z
    have h := complement_preimage_norm_bound hk hkp hQ hY hreg htail hE hoverlap
      (N.toEuclideanLin z) (himage z)
    simpa only [euclidean_mul_apply, hN.norm_toEuclideanLin] using h

end

end

end Papers.arxiv_1902_03223
