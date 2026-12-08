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

public import Papers.arxiv_1902_03223.FrameChains
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Contraction of the actual matrix product

The deterministic conclusion of Theorem 20 of arXiv:1902.03223v4. The backward and
forward frames are chosen before the initialization matrix. The conclusion keeps
the actual initialization overlap ratio; its random tail is a separate argument.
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

/-- The least column singular value is supermultiplicative for these dimensions. -/
theorem singularValue_mul_lower {p k : ℕ} (hk : 0 < k)
    (A : Matrix (Fin p) (Fin k) ℝ) (B : Matrix (Fin k) (Fin k) ℝ) :
    A.singularValue (k - 1) * B.singularValue (k - 1) ≤
      (A * B).singularValue (k - 1) := by
  apply singularValue_lower_of_norm_apply hk
  intro z
  rw [euclidean_mul_apply, mul_assoc]
  exact (mul_le_mul_of_nonneg_left
    (Matrix.singularValue_min_mul_norm_le_norm_apply hk B z)
    (A.singularValue_nonneg (k - 1))).trans
      (Matrix.singularValue_min_mul_norm_le_norm_apply hk A (B.toEuclideanLin z))

/-- An orthonormal frame for a genuine column range certifies its full rank. -/
theorem rank_eq_of_orthonormal_range {p k : ℕ} {B X : Matrix (Fin p) (Fin k) ℝ}
    (hB : B.IsOrthonormalCols)
    (hrange : LinearMap.range B.toEuclideanLin = LinearMap.range X.toEuclideanLin) :
    X.rank = k := by
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin X, ← hrange,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin B, hB.rank_eq]

/-- A full-rank matrix has every orthonormal frame of its range as a top basis. -/
theorem top_basis_of_range_le {p k : ℕ} {B X : Matrix (Fin p) (Fin k) ℝ}
    (hrank : X.rank = k) (hB : B.IsOrthonormalCols)
    (hrange : LinearMap.range X.toEuclideanLin ≤ LinearMap.range B.toEuclideanLin) :
    Matrix.IsTopLeftSingularBasis X k B := by
  apply (Matrix.isTopLeftSingularBasis_iff_of_rank_eq hrank B).mpr
  refine ⟨hB, ?_⟩
  simpa only [Matrix.mul_assoc] using (frame_factorization_of_range_le hB hrange).symm

/-- Equal-dimensional orthogonal projectors are at distance at most one. -/
theorem projector_distance_le_one {p k : ℕ} (hk : 0 < k)
    {U V : Matrix (Fin p) (Fin k) ℝ} (hU : U.IsOrthonormalCols)
    (hV : V.IsOrthonormalCols) : Matrix.spectralNorm (U * Uᵀ - V * Vᵀ) ≤ 1 := by
  rw [projector_distance_eq_sqrt_cross_singularValue hk hU hV]
  calc
    Real.sqrt (1 - (Uᵀ * V).singularValue (k - 1) ^ 2) ≤ Real.sqrt 1 :=
      Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))
    _ = 1 := Real.sqrt_one

/-- Product subspace error in terms of the actual initial signal/complement
coordinates. A rank-`k` Wedin bound yields the source's factor two. -/
theorem product_subspace_contraction {p k : ℕ} (hk : 0 < k)
    (P : Matrix (Fin p) (Fin p) ℝ) (W₀ X₀ : Matrix (Fin p) (Fin k) ℝ)
    (N : Matrix (Fin p) (Fin (p - k)) ℝ)
    (hsum : W₀ * W₀ᵀ + N * Nᵀ = 1)
    {W B : Matrix (Fin p) (Fin k) ℝ} (hW : W.IsOrthonormalCols)
    (hB : B.IsOrthonormalCols)
    (hWrange : LinearMap.range W.toEuclideanLin = LinearMap.range (P * W₀).toEuclideanLin)
    (hBrange : LinearMap.range B.toEuclideanLin = LinearMap.range (P * X₀).toEuclideanLin)
    (hP : 0 < (P * W₀).singularValue (k - 1))
    (hcross : 0 < (W₀ᵀ * X₀).singularValue (k - 1)) :
    Matrix.spectralNorm (W * Wᵀ - B * Bᵀ) ≤
      min 1 (2 * (Matrix.spectralNorm (P * N) / (P * W₀).singularValue (k - 1)) *
        (Matrix.spectralNorm (Nᵀ * X₀) / (W₀ᵀ * X₀).singularValue (k - 1))) := by
  let A := (P * W₀) * (W₀ᵀ * X₀)
  let D := (P * N) * (Nᵀ * X₀)
  have hsplit : P * X₀ = A + D := by
    have h := congrArg (fun Z ↦ P * Z * X₀) hsum
    simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc,
      A, D] using h.symm
  have hAmin := singularValue_mul_lower hk (P * W₀) (W₀ᵀ * X₀)
  have hApos : 0 < A.singularValue (k - 1) := (mul_pos hP hcross).trans_le hAmin
  have hArank : A.rank = k := by
    have hlt := (Matrix.singularValue_pos_iff A (k - 1)).mp hApos
    have hle : A.rank ≤ k := by
      simpa only [Fintype.card_fin] using Matrix.rank_le_card_width A
    omega
  have hArange : LinearMap.range A.toEuclideanLin ≤ LinearMap.range W.toEuclideanLin := by
    rw [hWrange]
    rintro _ ⟨z, rfl⟩
    exact ⟨(W₀ᵀ * X₀).toEuclideanLin z, (euclidean_mul_apply _ _ z).symm⟩
  have hAtop := top_basis_of_range_le hArank hW hArange
  have hBtop := top_basis_of_range_le (rank_eq_of_orthonormal_range hB hBrange)
    hB hBrange.ge
  have hwedin := Matrix.spectralNorm_proj_sub_le_two_mul_div hk hArank hAtop hBtop
  have hnoise : Matrix.spectralNorm (P * X₀ - A) ≤
      Matrix.spectralNorm (P * N) * Matrix.spectralNorm (Nᵀ * X₀) := by
    rw [hsplit, add_sub_cancel_left]
    exact Matrix.spectralNorm_mul_le _ _
  have hquot : 2 * Matrix.spectralNorm (P * X₀ - A) / A.singularValue (k - 1) ≤
      2 * (Matrix.spectralNorm (P * N) / (P * W₀).singularValue (k - 1)) *
        (Matrix.spectralNorm (Nᵀ * X₀) / (W₀ᵀ * X₀).singularValue (k - 1)) := by
    calc
      _ ≤ (2 * (Matrix.spectralNorm (P * N) * Matrix.spectralNorm (Nᵀ * X₀))) /
          A.singularValue (k - 1) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnoise zero_le_two) hApos.le
      _ ≤ (2 * (Matrix.spectralNorm (P * N) * Matrix.spectralNorm (Nᵀ * X₀))) /
          ((P * W₀).singularValue (k - 1) * (W₀ᵀ * X₀).singularValue (k - 1)) :=
        div_le_div_of_nonneg_left
          (mul_nonneg zero_le_two (mul_nonneg (Matrix.spectralNorm_nonneg _)
            (Matrix.spectralNorm_nonneg _))) (mul_pos hP hcross) hAmin
      _ = _ := by field_simp
  exact le_min (projector_distance_le_one hk hW hB) (hwedin.trans hquot)

/-- The two geometric product bounds have precisely the inverse gain ratio. -/
theorem product_ratio_le_gain_pow {δ noise Λ ε η a b : ℝ}
    (hreg : AmplificationRegime δ noise Λ ε η) (L : ℕ)
    (ha : a ≤ ((noise + Λ) / Real.sqrt (1 - (ε + η) ^ 2)) ^ L)
    (hb : (Real.sqrt (1 - (ε + η) ^ 2) * (δ + noise) - Λ) ^ L ≤ b) :
    a / b ≤ (amplificationGain δ noise Λ ε η)⁻¹ ^ L := by
  have hf := signal_floor_pos hreg
  have hc := div_pos (add_pos_of_nonneg_of_pos hreg.noise_nonneg hreg.budget_pos)
    hreg.sqrt_combined_pos
  have hbpos := (pow_pos hf L).trans_le hb
  rw [amplificationGain_eq_floor_div_ceiling hreg, inv_div, div_pow]
  exact (div_le_div_of_nonneg_right ha hbpos.le).trans
    (div_le_div_of_nonneg_left (pow_nonneg hc.le L) (pow_pos hf L) hb)

/-- Deterministic conclusion of Theorem 20, retaining the true initialization
overlap ratio. The comparison frames depend only on the finite block sequence;
they are fixed before the arbitrary initializer and output basis are quantified. -/
theorem deterministic_power_method_bound {p k : ℕ} (hk : 0 < k) (hkp : k < p)
    (M Q E : ℕ → Matrix (Fin p) (Fin p) ℝ) (d : ℕ → Fin p → ℝ)
    {δ noise Λ ε η : ℝ} (hreg : AmplificationRegime δ noise Λ ε η) (n : ℕ)
    (hQ : ∀ i ≤ n, Matrix.IsAbsSortedEigendecomp (M i) (Q i) (d i))
    (hgap : ∀ i ≤ n, δ + noise ≤ (M i).singularValue (k - 1))
    (htail : ∀ i ≤ n, (M i).singularValue k = noise)
    (hE : ∀ i ≤ n, Matrix.spectralNorm (E i) ≤ Λ)
    (hdrift : ∀ i, i + 1 ≤ n → Matrix.spectralNorm
      ((Matrix.complCols k hkp.le (Q (i + 1)))ᵀ * Matrix.topCols k hkp.le (Q i)) ≤ η) :
    ∃ (N : Matrix (Fin p) (Fin (p - k)) ℝ) (W₀ : Matrix (Fin p) (Fin k) ℝ),
      N.IsOrthonormalCols ∧ W₀.IsOrthonormalCols ∧ W₀ᵀ * N = 0 ∧
      W₀ * W₀ᵀ + N * Nᵀ = 1 ∧
      0 < (Matrix.reverseProd (fun i ↦ M i + E i) (n + 1) * W₀).singularValue (k - 1) ∧
      ∀ X₀ B : Matrix (Fin p) (Fin k) ℝ, B.IsOrthonormalCols →
        LinearMap.range B.toEuclideanLin = LinearMap.range
          (Matrix.reverseProd (fun i ↦ M i + E i) (n + 1) * X₀).toEuclideanLin →
        0 < (W₀ᵀ * X₀).singularValue (k - 1) →
        Matrix.spectralNorm
          (Matrix.topCols k hkp.le (Q n) * (Matrix.topCols k hkp.le (Q n))ᵀ - B * Bᵀ) ≤
          ε + min 1 (2 * (amplificationGain δ noise Λ ε η)⁻¹ ^ (n + 1) *
            (Matrix.spectralNorm (Nᵀ * X₀) / (W₀ᵀ * X₀).singularValue (k - 1))) := by
  obtain ⟨N, W₀, W, hN, hW₀, hW, horth, hsum, hWrange, hnear, hNbound, hWbound, _⟩ :=
    two_frame_product_bounds hk hkp M Q E d hreg n hQ hgap htail hE hdrift
  have hP := (pow_pos (signal_floor_pos hreg) (n + 1)).trans_le hWbound
  refine ⟨N, W₀, hN, hW₀, horth, hsum, hP, ?_⟩
  intro X₀ B hB hBrange hcross
  have hcontract := product_subspace_contraction hk
    (Matrix.reverseProd (fun i ↦ M i + E i) (n + 1)) W₀ X₀ N hsum hW hB hWrange
      hBrange hP hcross
  have hratio := product_ratio_le_gain_pow hreg (n + 1) hNbound hWbound
  have hratio_nonneg := div_nonneg (Matrix.spectralNorm_nonneg (Nᵀ * X₀)) hcross.le
  have hproduct := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hratio zero_le_two) hratio_nonneg
  have hmin := min_le_min (le_refl (1 : ℝ)) hproduct
  exact (projector_distance_triangle (Matrix.topCols k hkp.le (Q n)) W B).trans
    (add_le_add hnear (hcontract.trans hmin))

end

end

end Papers.arxiv_1902_03223
