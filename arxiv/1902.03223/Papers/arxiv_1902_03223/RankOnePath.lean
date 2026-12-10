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

public import PaperLib.Topology.Grassmannian.StiefelPacking

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A genuine rank-one Stiefel path with controlled speed

Scaling the lower block of the canonical Stiefel chart gives a path from its
anchor to each packed direction. The bound here controls actual projector
motion, and therefore the paper's covariance drift after isotropic scaling.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open scoped Matrix MatrixOrder Matrix.Norms.Frobenius

private theorem frobenius_sq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖M‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, M i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [pow_two]

/-- Every point on the scaled Stiefel path stays inside the chart's genuine domain. -/
theorem scaled_stiefel_spectral_lt_one {m r : ℕ} {M : Matrix (Fin m) (Fin r) ℝ}
    {ε a : ℝ} (hM : ‖M‖ ≤ ε) (hε : ε ≤ 1 / 4) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Matrix.spectralNorm (a • M) < 1 := by
  calc
    Matrix.spectralNorm (a • M) ≤ ‖a • M‖ := Matrix.spectralNorm_le_frobenius_norm _
    _ = a * ‖M‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha0]
    _ ≤ ‖M‖ := mul_le_of_le_one_left (norm_nonneg M) ha1
    _ ≤ ε := hM
    _ < 1 := by linarith

private theorem rankOne_sqrt_nonneg {m : ℕ} (M : Matrix (Fin m) (Fin 1) ℝ) :
    0 ≤ Matrix.stiefelSqrt M 0 0 := by
  rw [Matrix.stiefelSqrt_def]
  exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).diag_nonneg

private theorem rankOne_sqrt_sq {m : ℕ} {M : Matrix (Fin m) (Fin 1) ℝ}
    (hM : Matrix.spectralNorm M < 1) :
    (Matrix.stiefelSqrt M 0 0) ^ 2 = 1 - ‖M‖ ^ 2 := by
  have h := congrArg (fun A : Matrix (Fin 1) (Fin 1) ℝ ↦ A 0 0)
    (Matrix.stiefelSqrt_mul_self hM)
  rw [frobenius_sq]
  simpa [Matrix.mul_apply, pow_two] using h

private theorem rankOne_scaled_sqrt_sq {m : ℕ} {M : Matrix (Fin m) (Fin 1) ℝ}
    {ε a : ℝ} (hM : ‖M‖ ≤ ε) (hε : ε ≤ 1 / 4) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (Matrix.stiefelSqrt (a • M) 0 0) ^ 2 = 1 - a ^ 2 * ‖M‖ ^ 2 := by
  rw [rankOne_sqrt_sq (scaled_stiefel_spectral_lt_one hM hε ha0 ha1),
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

private theorem rankOne_scaled_sqrt_ge_half {m : ℕ} {M : Matrix (Fin m) (Fin 1) ℝ}
    {ε a : ℝ} (hM : ‖M‖ ≤ ε) (hε : ε ≤ 1 / 4) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (1 : ℝ) / 2 ≤ Matrix.stiefelSqrt (a • M) 0 0 := by
  have hε0 := (norm_nonneg M).trans hM
  have hs := rankOne_scaled_sqrt_sq hM hε ha0 ha1
  have hc := rankOne_sqrt_nonneg (a • M)
  have hn : ‖M‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg M) hM 2
  have ha : a ^ 2 ≤ 1 := by nlinarith
  have hprod : a ^ 2 * ‖M‖ ^ 2 ≤ ε ^ 2 := by
    calc
      a ^ 2 * ‖M‖ ^ 2 ≤ ‖M‖ ^ 2 := mul_le_of_le_one_left (sq_nonneg _) ha
      _ ≤ ε ^ 2 := hn
  nlinarith [sq_nonneg (Matrix.stiefelSqrt (a • M) 0 0 - 1 / 2)]

private theorem rankOne_scaled_sqrt_lipschitz {m : ℕ}
    {M : Matrix (Fin m) (Fin 1) ℝ} {ε a b : ℝ}
    (hM : ‖M‖ ≤ ε) (hε : ε ≤ 1 / 4)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |Matrix.stiefelSqrt (a • M) 0 0 - Matrix.stiefelSqrt (b • M) 0 0| ≤
      2 * ε ^ 2 * |a - b| := by
  let ca := Matrix.stiefelSqrt (a • M) 0 0
  let cb := Matrix.stiefelSqrt (b • M) 0 0
  have hca : ca ^ 2 = 1 - a ^ 2 * ‖M‖ ^ 2 := rankOne_scaled_sqrt_sq hM hε ha0 ha1
  have hcb : cb ^ 2 = 1 - b ^ 2 * ‖M‖ ^ 2 := rankOne_scaled_sqrt_sq hM hε hb0 hb1
  have hca0 : 1 / 2 ≤ ca := rankOne_scaled_sqrt_ge_half hM hε ha0 ha1
  have hcb0 : 1 / 2 ≤ cb := rankOne_scaled_sqrt_ge_half hM hε hb0 hb1
  have hsum : 0 ≤ ca + cb := by linarith
  have hfactor : |ca - cb| * (ca + cb) = |a - b| * (a + b) * ‖M‖ ^ 2 := by
    calc
      |ca - cb| * (ca + cb) = |(ca - cb) * (ca + cb)| := by
        rw [abs_mul, abs_of_nonneg hsum]
      _ = |(b - a) * (b + a) * ‖M‖ ^ 2| := by congr 1; nlinarith
      _ = |a - b| * (a + b) * ‖M‖ ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (add_nonneg hb0 ha0),
          abs_of_nonneg (sq_nonneg ‖M‖), abs_sub_comm]
        ring
  have hn : ‖M‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg M) hM 2
  -- Use `ca` and `cb` for the two scalar Stiefel square-root entries.
  change |ca - cb| ≤ _
  calc
    |ca - cb| ≤ |ca - cb| * (ca + cb) := by
      nlinarith [abs_nonneg (ca - cb)]
    _ = |a - b| * (a + b) * ‖M‖ ^ 2 := hfactor
    _ ≤ |a - b| * 2 * ε ^ 2 := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (by linarith : a + b ≤ 2) (abs_nonneg _)
      · exact hn
      · exact sq_nonneg _
      · positivity
    _ = 2 * ε ^ 2 * |a - b| := by ring

private theorem rankOne_chart_sub_sq {m : ℕ} (M N : Matrix (Fin m) (Fin 1) ℝ) :
    ‖Matrix.stiefelChart M - Matrix.stiefelChart N‖ ^ 2 =
      (Matrix.stiefelSqrt M 0 0 - Matrix.stiefelSqrt N 0 0) ^ 2 + ‖M - N‖ ^ 2 := by
  rw [frobenius_sq, frobenius_sq, Fin.sum_univ_add]
  simp [Matrix.sub_apply]

/-- A quantitative speed bound for the actual one-column orthonormal frame path. -/
theorem rankOne_stiefelChart_lipschitz {m : ℕ} {M : Matrix (Fin m) (Fin 1) ℝ}
    {ε a b : ℝ} (hM : ‖M‖ ≤ ε) (hε : ε ≤ 1 / 4)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ‖Matrix.stiefelChart (a • M) - Matrix.stiefelChart (b • M)‖ ≤
      3 * ε * |a - b| := by
  have hε0 := (norm_nonneg M).trans hM
  have hc := rankOne_scaled_sqrt_lipschitz hM hε ha0 ha1 hb0 hb1
  have hs := rankOne_chart_sub_sq (a • M) (b • M)
  have hsum : ‖Matrix.stiefelChart (a • M) - Matrix.stiefelChart (b • M)‖ ≤
      |Matrix.stiefelSqrt (a • M) 0 0 - Matrix.stiefelSqrt (b • M) 0 0| +
        ‖a • M - b • M‖ := by
    have hp := mul_nonneg
      (abs_nonneg (Matrix.stiefelSqrt (a • M) 0 0 - Matrix.stiefelSqrt (b • M) 0 0))
      (norm_nonneg (a • M - b • M))
    have habs := sq_abs
      (Matrix.stiefelSqrt (a • M) 0 0 - Matrix.stiefelSqrt (b • M) 0 0)
    nlinarith [norm_nonneg (Matrix.stiefelChart (a • M) - Matrix.stiefelChart (b • M)),
      norm_nonneg (a • M - b • M),
      abs_nonneg (Matrix.stiefelSqrt (a • M) 0 0 - Matrix.stiefelSqrt (b • M) 0 0)]
  have hbottom : ‖a • M - b • M‖ ≤ ε * |a - b| := by
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right hM (abs_nonneg _)
  have hscale : 2 * ε ^ 2 * |a - b| ≤ 2 * ε * |a - b| := by
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    nlinarith
  linarith

/-- The genuine projector path has speed at most six times the packing radius.
This is the drift estimate needed by the rounded discrete window construction. -/
theorem rankOne_stiefelChart_projector_lipschitz {m : ℕ}
    {M : Matrix (Fin m) (Fin 1) ℝ} {ε a b : ℝ}
    (hM : ‖M‖ ≤ ε) (hε : ε ≤ 1 / 4)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ‖Matrix.stiefelChart (a • M) * (Matrix.stiefelChart (a • M))ᵀ -
      Matrix.stiefelChart (b • M) * (Matrix.stiefelChart (b • M))ᵀ‖ ≤
      6 * ε * |a - b| := by
  let U := Matrix.stiefelChart (a • M)
  let V := Matrix.stiefelChart (b • M)
  have hU : U.IsOrthonormalCols := Matrix.isOrthonormalCols_stiefelChart
    (scaled_stiefel_spectral_lt_one hM hε ha0 ha1)
  have hV : V.IsOrthonormalCols := Matrix.isOrthonormalCols_stiefelChart
    (scaled_stiefel_spectral_lt_one hM hε hb0 hb1)
  have hdecomp : U * Uᵀ - V * Vᵀ = (U - V) * Uᵀ + V * (U - V)ᵀ := by
    rw [Matrix.sub_mul, Matrix.transpose_sub, Matrix.mul_sub]
    abel
  have hframe := rankOne_stiefelChart_lipschitz hM hε ha0 ha1 hb0 hb1
  -- Use the local scaled frames `U` and `V` for their projector difference.
  change ‖U * Uᵀ - V * Vᵀ‖ ≤ _
  calc
    ‖U * Uᵀ - V * Vᵀ‖ = ‖(U - V) * Uᵀ + V * (U - V)ᵀ‖ := congrArg norm hdecomp
    _ ≤ ‖(U - V) * Uᵀ‖ + ‖V * (U - V)ᵀ‖ := norm_add_le _ _
    _ = 2 * ‖U - V‖ := by
      rw [hU.frobenius_norm_mul_transpose_right, hV.frobenius_norm_mul_left_eq,
        Matrix.frobenius_norm_transpose]
      ring
    _ ≤ 6 * ε * |a - b| := by dsimp [U, V]; linarith

end

end

end Papers.arxiv_1902_03223
