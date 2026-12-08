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

public import Papers.arxiv_1902_03223.Algorithms
import Mathlib.Tactic.Positivity

/-!
# Grouping the genuine Oja updates

The reverse product is partitioned into consecutive complete blocks without
changing its order. The algorithm's successive QR normalizations preserve its
actual output subspace, so its projector agrees with the normalized product.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator

/-- Two orthonormal frames with the same Euclidean range have the same actual
orthogonal projector, regardless of the chosen frame coordinates. -/
theorem orthonormal_projectors_eq_of_range_eq {p k r : ℕ}
    {U : Matrix (Fin p) (Fin k) ℝ} {V : Matrix (Fin p) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    (hrange : LinearMap.range U.toEuclideanLin = LinearMap.range V.toEuclideanLin) :
    U * Uᵀ = V * Vᵀ := by
  have hUP := hU.toEuclideanLin_mul_transpose_eq_starProjection
  simp only [hrange] at hUP
  have h := hUP.trans hV.toEuclideanLin_mul_transpose_eq_starProjection.symm
  apply Matrix.toEuclideanLin.injective
  exact congrArg ContinuousLinearMap.toLinearMap h

/-- The continuous-linear-map loss is exactly the genuine matrix spectral norm. -/
theorem norm_toEuclideanCLM_sub_eq_spectralNorm {p : ℕ}
    (P Q : Matrix (Fin p) (Fin p) ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) P -
      Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) Q‖ =
      Matrix.spectralNorm (P - Q) := by
  rw [← map_sub, Matrix.l2_opNorm_toEuclideanCLM, Matrix.spectralNorm_eq_l2OpNorm]

/-- Splitting a chronological product at a fixed observation index. -/
theorem reverse_product_add {p : ℕ} (F : ℕ → Matrix (Fin p) (Fin p) ℝ)
    (s n : ℕ) :
    Matrix.reverseProd F (s + n) =
      Matrix.reverseProd (fun i ↦ F (s + i)) n * Matrix.reverseProd F s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, Matrix.reverseProd_succ, Matrix.reverseProd_succ, ih, Matrix.mul_assoc]

/-- Grouping consecutive factors into blocks preserves the full reverse product exactly. -/
theorem reverse_product_grouped {p : ℕ} (F : ℕ → Matrix (Fin p) (Fin p) ℝ)
    (B L : ℕ) :
    Matrix.reverseProd (fun ℓ ↦ Matrix.reverseProd (fun i ↦ F (ℓ * B + i)) B) L =
      Matrix.reverseProd F (L * B) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Matrix.reverseProd_succ, ih, Nat.succ_mul, reverse_product_add]

/-- Splitting the actual Oja execution preserves the exact suffix action on its
current output subspace, including a suffix of length zero. -/
theorem range_ojaIterate_add {p k T : ℕ} (hkp : k ≤ p) {ζ : ℝ} (hζ : 0 ≤ ζ)
    (x : ObservationPath p T) {G : SignalMatrix p k}
    (hG : G ∈ Matrix.fullColRankMatrixSet p k) (s q : ℕ) :
    LinearMap.range (ojaIterate hkp ζ x G (s + q)).toEuclideanLin =
      LinearMap.range (Matrix.reverseProd (fun i ↦ ojaMultiplier ζ (streamAt x (s + i))) q *
        ojaIterate hkp ζ x G s).toEuclideanLin := by
  rw [range_ojaIterate hkp hζ x hG (s + q), reverse_product_add, Matrix.mul_assoc]
  exact range_mul_eq_of_range_eq _ (range_ojaIterate hkp hζ x hG s).symm

/-- The unnormalized Oja product preserves full column rank at every time. -/
theorem oja_product_fullRank {p k T : ℕ} {ζ : ℝ} (hζ : 0 ≤ ζ)
    (x : ObservationPath p T) {G : SignalMatrix p k}
    (hG : G ∈ Matrix.fullColRankMatrixSet p k) (t : ℕ) :
    Matrix.reverseProd (fun i ↦ ojaMultiplier ζ (streamAt x i)) t * G ∈
      Matrix.fullColRankMatrixSet p k := by
  induction t with
  | zero => simpa using hG
  | succ t ih =>
    rw [Matrix.reverseProd_succ, Matrix.mul_assoc]
    exact fullRank_mul_of_isUnit (ojaMultiplier_posDef hζ _).isUnit ih

/-- A positive number of actual Oja updates gives an orthonormal output frame. -/
theorem ojaIterate_isOrthonormalCols_of_pos {p k T : ℕ} (hkp : k ≤ p) (ζ : ℝ)
    (x : ObservationPath p T) (G : SignalMatrix p k) {t : ℕ} (ht : 0 < t) :
    (ojaIterate hkp ζ x G t).IsOrthonormalCols := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  exact ojaIterate_succ_isOrthonormalCols hkp ζ x G s

/-- The actual iterate and the QR-normalized product have identical projectors
for every full-rank start; no probabilistic or spectral event is needed. -/
theorem ojaIterate_projector_eq_normalized_product {p k T : ℕ} (hkp : k ≤ p)
    {ζ : ℝ} (hζ : 0 ≤ ζ) (x : ObservationPath p T) {G : SignalMatrix p k}
    (hG : G ∈ Matrix.fullColRankMatrixSet p k) {t : ℕ} (ht : 0 < t) :
    ojaIterate hkp ζ x G t * (ojaIterate hkp ζ x G t)ᵀ =
      normalizeFrame hkp (Matrix.reverseProd (fun i ↦ ojaMultiplier ζ (streamAt x i)) t * G) *
        (normalizeFrame hkp
          (Matrix.reverseProd (fun i ↦ ojaMultiplier ζ (streamAt x i)) t * G))ᵀ := by
  apply orthonormal_projectors_eq_of_range_eq
    (ojaIterate_isOrthonormalCols_of_pos hkp ζ x G ht) (normalizeFrame_isOrthonormalCols hkp _)
  rw [range_ojaIterate hkp hζ x hG t,
    range_normalizeFrame hkp (oja_product_fullRank hζ x hG t)]

/-- Grouped population analysis addresses the genuine per-observation Oja output. -/
theorem ojaIterate_projector_eq_grouped_product {p k T B L : ℕ} (hkp : k ≤ p)
    (hB : 0 < B) (hL : 0 < L) (x : ObservationPath p T) {G : SignalMatrix p k}
    (hG : G ∈ Matrix.fullColRankMatrixSet p k) :
    ojaIterate hkp (B : ℝ)⁻¹ x G (L * B) *
        (ojaIterate hkp (B : ℝ)⁻¹ x G (L * B))ᵀ =
      normalizeFrame hkp (Matrix.reverseProd (fun ℓ ↦ Matrix.reverseProd
          (fun i ↦ ojaMultiplier (B : ℝ)⁻¹ (streamAt x (ℓ * B + i))) B) L * G) *
        (normalizeFrame hkp (Matrix.reverseProd (fun ℓ ↦ Matrix.reverseProd
          (fun i ↦ ojaMultiplier (B : ℝ)⁻¹ (streamAt x (ℓ * B + i))) B) L * G))ᵀ := by
  rw [reverse_product_grouped (fun i ↦ ojaMultiplier (B : ℝ)⁻¹ (streamAt x i)) B L]
  exact ojaIterate_projector_eq_normalized_product hkp (by positivity) x hG
    (Nat.mul_pos hL hB)

end

end

end Papers.arxiv_1902_03223
