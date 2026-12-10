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

public import Papers.arxiv_1902_03223.ProductContraction
public import Papers.arxiv_1902_03223.OjaPopulation

import Papers.arxiv_1902_03223.MatrixProductTailBound
import TauCeti.Analysis.Matrix.L2OpNorm
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability through Oja's actual incomplete final block

Oja processes every observation, including the suffix shorter than one complete
analysis block. A well-conditioned population update preserving the target
subspace transports the prefix estimate, with the actual suffix perturbation
retained explicitly. No divisibility of the time horizon is required.
-/

namespace Papers.arxiv_1902_03223

public section

open scoped Matrix

/-- Projecting an orthonormal frame onto another column span loses at most the
operator distance between their projectors. -/
theorem orthonormal_projection_residual_le {p k : ℕ}
    {U Q : Matrix (Fin p) (Fin k) ℝ} (hQ : Q.IsOrthonormalCols) :
    Matrix.spectralNorm (Q - U * (Uᵀ * Q)) ≤
      Matrix.spectralNorm (U * Uᵀ - Q * Qᵀ) := by
  have hsplit : Q - U * (Uᵀ * Q) = (Q * Qᵀ - U * Uᵀ) * Q := by
    rw [Matrix.sub_mul]
    simp only [Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp hQ, Matrix.mul_one]
  rw [hsplit]
  apply (Matrix.spectralNorm_mul_le _ _).trans
  rw [Matrix.spectralNorm_sub_rev]
  exact mul_le_of_le_one_right (Matrix.spectralNorm_nonneg _) hQ.spectralNorm_le_one

/-- A noncontracting population update preserves a half-unit singular-value floor
when the incoming projector is within one half of the target. -/
theorem suffix_projected_update_singularValue_lower {p k : ℕ} (hk : 0 < k)
    {U Q : Matrix (Fin p) (Fin k) ℝ} (hQ : Q.IsOrthonormalCols)
    (G : Matrix (Fin p) (Fin p) ℝ)
    (hGfloor : ∀ x : EuclideanSpace ℝ (Fin p), ‖x‖ ≤ ‖G.toEuclideanLin x‖)
    (hsmall : Matrix.spectralNorm (U * Uᵀ - Q * Qᵀ) ≤ 1 / 2) :
    (1 / 2 : ℝ) ≤ (G * (U * (Uᵀ * Q))).singularValue (k - 1) := by
  let S := U * (Uᵀ * Q)
  have hresid := orthonormal_projection_residual_le (U := U) hQ
  apply singularValue_lower_of_norm_apply hk
  intro x
  have heq : Q.toEuclideanLin x = S.toEuclideanLin x + (Q - S).toEuclideanLin x := by
    simp only [map_sub, LinearMap.sub_apply]
    abel
  have htriangle := norm_add_le (S.toEuclideanLin x) ((Q - S).toEuclideanLin x)
  rw [← heq, hQ.norm_toEuclideanLin] at htriangle
  have hres := (Matrix.norm_toEuclideanLin_le_spectralNorm (Q - S) x).trans
    (mul_le_mul_of_nonneg_right hresid (norm_nonneg x))
  have hfloor := hGfloor (S.toEuclideanLin x)
  rw [euclidean_mul_apply]
  nlinarith [mul_le_mul_of_nonneg_right hsmall (norm_nonneg x)]

/-- Wedin's bound for the small-error branch of suffix subspace transport. -/
theorem suffix_subspace_stability_of_small_error {p k : ℕ} (hk : 0 < k)
    {U Q V : Matrix (Fin p) (Fin k) ℝ} (hU : U.IsOrthonormalCols)
    (hQ : Q.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    (F G : Matrix (Fin p) (Fin p) ℝ)
    (hVrange : LinearMap.range V.toEuclideanLin = LinearMap.range (F * Q).toEuclideanLin)
    (hGfloor : ∀ x : EuclideanSpace ℝ (Fin p), ‖x‖ ≤ ‖G.toEuclideanLin x‖)
    (hGU : LinearMap.range (G * U).toEuclideanLin ≤ LinearMap.range U.toEuclideanLin)
    {m Λ : ℝ} (hm : 1 ≤ m) (hG : Matrix.spectralNorm G ≤ m)
    (herror : Matrix.spectralNorm (F - G) ≤ Λ)
    (hsmall : Matrix.spectralNorm (U * Uᵀ - Q * Qᵀ) ≤ 1 / 2) :
    Matrix.spectralNorm (U * Uᵀ - V * Vᵀ) ≤
      4 * (m * Matrix.spectralNorm (U * Uᵀ - Q * Qᵀ) + Λ) := by
  let d := Matrix.spectralNorm (U * Uᵀ - Q * Qᵀ)
  have hd : 0 ≤ d := Matrix.spectralNorm_nonneg _
  have hΛ : 0 ≤ Λ := (Matrix.spectralNorm_nonneg _).trans herror
  let S := U * (Uᵀ * Q)
  let A := G * S
  have hresid := orthonormal_projection_residual_le (U := U) hQ
  have hAmin : (1 / 2 : ℝ) ≤ A.singularValue (k - 1) :=
    suffix_projected_update_singularValue_lower hk hQ G hGfloor hsmall
  have hApos : 0 < A.singularValue (k - 1) := by linarith
  have hArank : A.rank = k := by
    have hlo := (Matrix.singularValue_pos_iff A (k - 1)).mp hApos
    have hhi : A.rank ≤ k := by simpa using Matrix.rank_le_card_width A
    omega
  have hArange : LinearMap.range A.toEuclideanLin ≤ LinearMap.range U.toEuclideanLin := by
    rintro y ⟨x, rfl⟩
    apply hGU
    refine ⟨(Uᵀ * Q).toEuclideanLin x, ?_⟩
    simp only [A, S, euclidean_mul_apply]
  have hAtop := top_basis_of_range_le hArank hU hArange
  have hVtop := top_basis_of_range_le (rank_eq_of_orthonormal_range hV hVrange)
    hV hVrange.ge
  have hwedin := Matrix.spectralNorm_proj_sub_le_two_mul_div hk hArank hAtop hVtop
  have hdiff : F * Q - A = (F - G) * Q + G * (Q - S) := by
    simp only [A, Matrix.sub_mul, Matrix.mul_sub]
    abel
  have hdist : Matrix.spectralNorm (F * Q - A) ≤ m * d + Λ := by
    rw [hdiff]
    apply (Matrix.spectralNorm_add_le _ _).trans
    have hfirst : Matrix.spectralNorm ((F - G) * Q) ≤ Λ := by
      apply (Matrix.spectralNorm_mul_le _ _).trans
      exact (mul_le_of_le_one_right (Matrix.spectralNorm_nonneg _)
        hQ.spectralNorm_le_one).trans herror
    have hsecond : Matrix.spectralNorm (G * (Q - S)) ≤ m * d := by
      apply (Matrix.spectralNorm_mul_le _ _).trans
      exact mul_le_mul hG hresid (Matrix.spectralNorm_nonneg _) (by linarith)
    linarith
  calc
    _ ≤ 2 * Matrix.spectralNorm (F * Q - A) / A.singularValue (k - 1) := hwedin
    _ ≤ 2 * (m * d + Λ) / A.singularValue (k - 1) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdist (by norm_num)) hApos.le
    _ ≤ 2 * (m * d + Λ) / (1 / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hAmin
    _ = _ := by ring

/-- A genuine final matrix update preserves a previously estimated subspace up
to its population norm and its actual perturbation. This bound also applies to
large prior errors, using the exact upper bound one on projector distance. -/
theorem suffix_subspace_stability {p k : ℕ} (hk : 0 < k)
    {U Q V : Matrix (Fin p) (Fin k) ℝ} (hU : U.IsOrthonormalCols)
    (hQ : Q.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    (F G : Matrix (Fin p) (Fin p) ℝ)
    (hVrange : LinearMap.range V.toEuclideanLin = LinearMap.range (F * Q).toEuclideanLin)
    (hGfloor : ∀ x : EuclideanSpace ℝ (Fin p), ‖x‖ ≤ ‖G.toEuclideanLin x‖)
    (hGU : LinearMap.range (G * U).toEuclideanLin ≤ LinearMap.range U.toEuclideanLin)
    {m Λ : ℝ} (hm : 1 ≤ m) (hG : Matrix.spectralNorm G ≤ m)
    (herror : Matrix.spectralNorm (F - G) ≤ Λ) :
    Matrix.spectralNorm (U * Uᵀ - V * Vᵀ) ≤
      4 * (m * Matrix.spectralNorm (U * Uᵀ - Q * Qᵀ) + Λ) := by
  let d := Matrix.spectralNorm (U * Uᵀ - Q * Qᵀ)
  have hd : 0 ≤ d := Matrix.spectralNorm_nonneg _
  have hΛ : 0 ≤ Λ := (Matrix.spectralNorm_nonneg _).trans herror
  by_cases hsmall : d ≤ 1 / 2
  · exact suffix_subspace_stability_of_small_error hk hU hQ hV F G hVrange
      hGfloor hGU hm hG herror hsmall
  · have hunit := projector_distance_le_one hk hU hV
    have hmul : d ≤ m * d := by nlinarith [mul_nonneg (sub_nonneg.mpr hm) hd]
    -- The abbreviation `d` is the incoming projector distance in the conclusion.
    change Matrix.spectralNorm (U * Uᵀ - V * Vᵀ) ≤ 4 * (m * d + Λ)
    linarith

open scoped Matrix.Norms.L2Operator in
/-- A suffix population power has least stretch at least one, preserves the true
leading eigenspace, and has norm at most `exp(a)` even when its length is zero. -/
theorem positive_affine_power_suffix_control {p k B q : ℕ}
    (hkp : k < p) (hB : 0 < B) (hq : q ≤ B)
    {M R : Matrix (Fin p) (Fin p) ℝ} {d : Fin p → ℝ}
    (hR : Matrix.IsAbsSortedEigendecomp M R d) (hM : M.PosSemidef)
    {a : ℝ} (ha : 0 ≤ a) (hMa : Matrix.spectralNorm M ≤ a) :
    let G := (1 + (B : ℝ)⁻¹ • M) ^ q
    (∀ x : EuclideanSpace ℝ (Fin p), ‖x‖ ≤ ‖G.toEuclideanLin x‖) ∧
      LinearMap.range (G * Matrix.topCols k hkp.le R).toEuclideanLin ≤
        LinearMap.range (Matrix.topCols k hkp.le R).toEuclideanLin ∧
      Matrix.spectralNorm G ≤ Real.exp a := by
  let G := (1 + (B : ℝ)⁻¹ • M) ^ q
  have hBreal : 0 < (B : ℝ) := by exact_mod_cast hB
  have hinv : 0 ≤ (B : ℝ)⁻¹ := inv_nonneg.mpr hBreal.le
  have hp : 0 < p := lt_of_le_of_lt (Nat.zero_le k) hkp
  have hvalue := positive_affine_power_singularValue hR hM hinv q
    ⟨p - 1, Nat.sub_lt hp (by decide)⟩
  have hmin : 1 ≤ G.singularValue (p - 1) := by
    rw [hvalue]
    exact one_le_pow₀ (by
      have hnonneg := mul_nonneg hinv (Matrix.singularValue_nonneg M (p - 1))
      linarith)
  have hfloor (x : EuclideanSpace ℝ (Fin p)) : ‖x‖ ≤ ‖G.toEuclideanLin x‖ := by
    calc
      ‖x‖ = 1 * ‖x‖ := (one_mul _).symm
      _ ≤ G.singularValue (p - 1) * ‖x‖ :=
        mul_le_mul_of_nonneg_right hmin (norm_nonneg x)
      _ ≤ _ := Matrix.singularValue_min_mul_norm_le_norm_apply hp G x
  have hpower := positive_affine_power_eigendecomp hR hM hinv q
  have hrange : LinearMap.range (G * Matrix.topCols k hkp.le R).toEuclideanLin ≤
      LinearMap.range (Matrix.topCols k hkp.le R).toEuclideanLin := by
    rw [hpower.mul_topCols hkp.le]
    rintro y ⟨x, rfl⟩
    refine ⟨(Matrix.diagonal (fun i : Fin k ↦
      (1 + (B : ℝ)⁻¹ * d (Fin.castLE hkp.le i)) ^ q)).toEuclideanLin x, ?_⟩
    rw [euclidean_mul_apply]
  have hbase : ‖1 + (B : ℝ)⁻¹ • M‖ ≤ 1 + a / B := by
    have hnorm : ‖M‖ ≤ a := by simpa only [Matrix.spectralNorm_eq_l2OpNorm] using hMa
    simpa only [div_eq_mul_inv, mul_comm] using matrix_one_add_smul_norm_le M hinv hnorm
  have hnorm : Matrix.spectralNorm G ≤ Real.exp a := by
    rw [Matrix.spectralNorm_eq_l2OpNorm]
    calc
      ‖G‖ ≤ (1 + a / B) ^ q :=
        matrix_power_norm_le _ (by positivity) hbase q
      _ ≤ (1 + a / B) ^ B :=
        pow_le_pow_right₀ (le_add_of_nonneg_right (div_nonneg ha hBreal.le)) hq
      _ ≤ Real.exp a := near_identity_growth_le_exp hB ha
  exact ⟨hfloor, hrange, hnorm⟩

/-- The final partial Oja block has the same subspace stability bound as a full
block, at its original learning rate `1/B`; its population exponent is its own length. -/
theorem positive_affine_power_suffix_stability {p k B q : ℕ}
    (hk : 0 < k) (hkp : k < p) (hB : 0 < B) (hq : q ≤ B)
    {M R : Matrix (Fin p) (Fin p) ℝ} {d : Fin p → ℝ}
    (hR : Matrix.IsAbsSortedEigendecomp M R d) (hM : M.PosSemidef)
    {Q V : Matrix (Fin p) (Fin k) ℝ} (hQ : Q.IsOrthonormalCols)
    (hV : V.IsOrthonormalCols) (F : Matrix (Fin p) (Fin p) ℝ)
    (hVrange : LinearMap.range V.toEuclideanLin = LinearMap.range (F * Q).toEuclideanLin)
    {a Λ : ℝ} (ha : 0 ≤ a) (hMa : Matrix.spectralNorm M ≤ a)
    (herror : Matrix.spectralNorm (F - (1 + (B : ℝ)⁻¹ • M) ^ q) ≤ Λ) :
    Matrix.spectralNorm (Matrix.topCols k hkp.le R * (Matrix.topCols k hkp.le R)ᵀ - V * Vᵀ) ≤
      4 * (Real.exp a * Matrix.spectralNorm
        (Matrix.topCols k hkp.le R * (Matrix.topCols k hkp.le R)ᵀ - Q * Qᵀ) + Λ) := by
  obtain ⟨hfloor, hrange, hnorm⟩ :=
    positive_affine_power_suffix_control hkp hB hq hR hM ha hMa
  exact suffix_subspace_stability hk
    (Matrix.topCols_isOrthonormalCols k hkp.le hR.mem_orthogonalGroup) hQ hV F _
    hVrange hfloor hrange (Real.one_le_exp_iff.mpr ha) hnorm herror

end

end Papers.arxiv_1902_03223
