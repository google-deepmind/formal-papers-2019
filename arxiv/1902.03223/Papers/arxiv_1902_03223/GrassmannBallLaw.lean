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

public import Papers.arxiv_1902_03223.GrassmannModel
public import PaperLib.Probability.RandomMatrix.HaarBlockLaw
public import PaperLib.Analysis.Matrix.MagnitudeDavisKahan

import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic.Abel

/-!
# Grassmannian balls and actual Haar block laws

This module connects the canonical probability measure on orthogonal projections
to the marginal law of a rectangular block of a Haar orthogonal matrix. The
distance is the operator norm of the genuine projector difference.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Matrix

/-- Orthogonal conjugation preserves the actual projection metric. -/
theorem orthConjProj_dist {p k : ℕ} (Q : Matrix.orthogonalGroup (Fin p) ℝ)
    (P R : PrincipalSubspace p k) :
    dist (orthConjProj Q P) (orthConjProj Q R) = dist P R := by
  simp only [Subtype.dist_eq, dist_eq_norm]
  rw [coe_orthConjProj, coe_orthConjProj, ← ContinuousLinearMap.comp_sub,
    ← ContinuousLinearMap.sub_comp]
  have hcast (e : Observation p ≃ₗᵢ[ℝ] Observation p) :
      LinearMap.toContinuousLinearMap e.toLinearEquiv.toLinearMap =
        (e : Observation p →L[ℝ] Observation p) := by ext x; rfl
  rw [hcast, hcast]
  rw [ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

/-- Every center of the Grassmannian has the same open-ball probability. -/
theorem grassmannian_ball_center_independent {p k : ℕ} (hk : k ≤ p)
    (P R : PrincipalSubspace p k) (r : ℝ) :
    grassmannianMeasure p k hk (Metric.ball P r) =
      grassmannianMeasure p k hk (Metric.ball R r) := by
  obtain ⟨Q, hQ⟩ := exists_orthConjProj_eq P R
  have hpre : orthConjProj Q ⁻¹' Metric.ball R r = Metric.ball P r := by
    ext S
    rw [Set.mem_preimage, Metric.mem_ball, ← hQ, orthConjProj_dist, Metric.mem_ball]
  have hmp := measurePreserving_orthConjProj p k hk Q
  rw [← hpre]
  exact hmp.measure_preimage measurableSet_ball.nullMeasurableSet

/-- The Haar orbit of any fixed projection is the canonical Grassmannian measure. -/
theorem map_orthConjProj_eq_grassmannianMeasure {p k : ℕ} (hk : k ≤ p)
    (P : PrincipalSubspace p k) :
    (orthogonalHaarProbMeasure p).map (fun Q ↦ orthConjProj Q P) =
      grassmannianMeasure p k hk := by
  obtain ⟨R, hR⟩ := exists_orthConjProj_eq (stdCoordProj p k hk) P
  rw [← hR]
  have hcomp : (fun Q ↦ orthConjProj Q (orthConjProj R (stdCoordProj p k hk))) =
      (fun Q ↦ orthConjProj Q (stdCoordProj p k hk)) ∘ (· * R) := by
    ext Q
    simp
  rw [hcomp, ← Measure.map_map (measurable_orthConjProj_left _) (measurable_mul_const R),
    map_mul_right_eq_self, grassmannianMeasure_def]

private theorem coordinateFrame_projector {p k : ℕ} (hk : k ≤ p) :
    let U := Matrix.topCols k hk (1 : Matrix (Fin p) (Fin p) ℝ)
    U * Uᵀ = Matrix.diagonal (fun i : Fin p ↦ if i.val < k then 1 else 0) := by
  dsimp
  ext i j
  simp only [Matrix.mul_apply, Matrix.topCols_apply, Matrix.transpose_apply, Matrix.one_apply]
  by_cases hi : i.val < k
  · let a : Fin k := ⟨i.val, hi⟩
    have ha : Fin.castLE hk a = i := Fin.ext rfl
    rw [Finset.sum_eq_single a]
    · simp [ha, hi, Matrix.diagonal_apply, eq_comm]
    · intro b _ hba
      have hib : i ≠ Fin.castLE hk b := by
        intro h
        apply hba
        apply Fin.ext
        exact (congrArg Fin.val h).symm
      simp [hib]
    · simp
  · have hib (a : Fin k) : i ≠ Fin.castLE hk a := by
      intro h
      apply hi
      have hv := congrArg Fin.val h
      exact hv ▸ a.isLt
    simp [hib, hi, Matrix.diagonal_apply]

/-- The canonical coordinate projection is exactly the matrix frame projector. -/
theorem stdCoordProj_eq_frameProjector {p k : ℕ} (hk : k ≤ p) :
    (stdCoordProj p k hk).val =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.topCols k hk (1 : Matrix (Fin p) (Fin p) ℝ) *
          (Matrix.topCols k hk (1 : Matrix (Fin p) (Fin p) ℝ))ᵀ) := by
  rw [coordinateFrame_projector hk]
  ext x i
  rw [stdCoordProj_apply_ofLp]
  by_cases hi : i.val < k <;> simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, hi]

private theorem orthogonalMap_eq_matrix {p : ℕ}
    (Q : Matrix.orthogonalGroup (Fin p) ℝ) :
    (orthToLinearIsometryEquiv Q).toContinuousLinearMap =
      Matrix.toEuclideanCLM (𝕜 := ℝ) Q.val := by
  ext x i
  simp [orthToLinearIsometryEquiv_apply, Matrix.mulVec, dotProduct]

private theorem orthogonalMap_symm_eq_matrix {p : ℕ}
    (Q : Matrix.orthogonalGroup (Fin p) ℝ) :
    (orthToLinearIsometryEquiv Q).symm.toContinuousLinearMap =
      Matrix.toEuclideanCLM (𝕜 := ℝ) Q.valᵀ := by
  have h := orthogonalMap_eq_matrix Q⁻¹
  simpa only [map_inv, LinearIsometryEquiv.inv_def, Matrix.UnitaryGroup.inv_val,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

private theorem orthConjProj_matrix {p k : ℕ}
    (Q : Matrix.orthogonalGroup (Fin p) ℝ) (P : PrincipalSubspace p k)
    (A : Matrix (Fin p) (Fin p) ℝ) (hA : P.val = Matrix.toEuclideanCLM (𝕜 := ℝ) A) :
    (orthConjProj Q P).val = Matrix.toEuclideanCLM (𝕜 := ℝ) (Q.val * A * Q.valᵀ) := by
  rw [coe_orthConjProj, orthogonalMap_eq_matrix, orthogonalMap_symm_eq_matrix, hA]
  -- View composition of continuous linear maps as multiplication of endomorphisms.
  change Matrix.toEuclideanCLM (𝕜 := ℝ) Q.val *
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A * Matrix.toEuclideanCLM (𝕜 := ℝ) Q.valᵀ) = _
  rw [← map_mul, ← map_mul, Matrix.mul_assoc]

private theorem mul_coordinateFrame {p k : ℕ} (hk : k ≤ p)
    (A : Matrix (Fin p) (Fin p) ℝ) :
    A * Matrix.topCols k hk (1 : Matrix (Fin p) (Fin p) ℝ) = Matrix.topCols k hk A := by
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply]

/-- Orthogonally moving the coordinate projection gives the first columns' projector. -/
theorem orthConjProj_stdCoord_eq_frameProjector {p k : ℕ} (hk : k ≤ p)
    (Q : Matrix.orthogonalGroup (Fin p) ℝ) :
    (orthConjProj Q (stdCoordProj p k hk)).val =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.topCols k hk Q.val * (Matrix.topCols k hk Q.val)ᵀ) := by
  rw [orthConjProj_matrix Q _ _ (stdCoordProj_eq_frameProjector hk),
    ← mul_coordinateFrame hk Q.val, Matrix.transpose_mul]
  congr 1
  simp only [Matrix.mul_assoc]

/-- The complementary coordinate plane, represented in its exact rank-`k` carrier. -/
def complementaryCoordProj (p k : ℕ) (hk : k ≤ p) : PrincipalSubspace p k :=
  ⟨(stdCoordProj p (p - k) (Nat.sub_le p k)).val.orthCompl, by
    simpa only [finrank_euclideanSpace_fin, Nat.sub_sub_self hk] using
      orthCompl_mem_projectionGrassmannian (stdCoordProj p (p - k) (Nat.sub_le p k)).property⟩

/-- A Haar orbit of the complementary coordinate plane has complementary frame projector. -/
theorem orthConjProj_complementaryCoord_eq {p k : ℕ} (hk : k ≤ p)
    (Q : Matrix.orthogonalGroup (Fin p) ℝ) :
    (orthConjProj Q (complementaryCoordProj p k hk)).val =
      1 - Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.topCols (p - k) (Nat.sub_le p k) Q.val *
          (Matrix.topCols (p - k) (Nat.sub_le p k) Q.val)ᵀ) := by
  have heq : (orthConjProj Q (complementaryCoordProj p k hk)).val =
      (orthConjProj Q (stdCoordProj p (p - k) (Nat.sub_le p k))).val.orthCompl := by
    ext x
    simp [complementaryCoordProj, ContinuousLinearMap.orthCompl_apply, map_sub]
  rw [heq, ContinuousLinearMap.orthCompl_eq_one_sub,
    orthConjProj_stdCoord_eq_frameProjector]

private theorem coordinateFrame_cross {p k j : ℕ} (hk : k ≤ p) (hj : j ≤ p)
    (A : Matrix (Fin p) (Fin p) ℝ) :
    (Matrix.topCols k hk (1 : Matrix (Fin p) (Fin p) ℝ))ᵀ * Matrix.topCols j hj A =
      Matrix.upperLeftBlock k j hk hj A := by
  ext a b
  simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]

/-- Distance to a complementary Haar frame is exactly the norm of its rectangular cross block. -/
theorem dist_stdCoord_orthConj_complementaryCoord {p k : ℕ} (hk : k ≤ p)
    (Q : Matrix.orthogonalGroup (Fin p) ℝ) :
    dist (stdCoordProj p k hk) (orthConjProj Q (complementaryCoordProj p k hk)) =
      Matrix.spectralNorm (Matrix.upperLeftBlock k (p - k) hk (Nat.sub_le p k) Q.val) := by
  let U := Matrix.topCols k hk (1 : Matrix (Fin p) (Fin p) ℝ)
  let V := Matrix.topCols (p - k) (Nat.sub_le p k) Q.val
  have hU : U.IsOrthonormalCols := Matrix.topCols_isOrthonormalCols k hk (by simp)
  have hV : V.IsOrthonormalCols :=
    Matrix.topCols_isOrthonormalCols (p - k) (Nat.sub_le p k) Q.property
  obtain ⟨W, hW, _, hVW⟩ : ∃ W : SignalMatrix p k,
      W.IsOrthonormalCols ∧ Vᵀ * W = 0 ∧ V * Vᵀ + W * Wᵀ = 1 := by
    have h := Matrix.exists_isOrthonormalCols_compl (m := p) (r := p - k) hV
    rw [Nat.sub_sub_self hk] at h
    exact h
  have hcomp : 1 - Matrix.toEuclideanCLM (𝕜 := ℝ) (V * Vᵀ) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (W * Wᵀ) := by
    have hm : (1 : Matrix (Fin p) (Fin p) ℝ) - V * Vᵀ = W * Wᵀ := by
      rw [← hVW]
      abel
    rw [← map_one (Matrix.toEuclideanCLM (𝕜 := ℝ)), ← map_sub, hm]
  have hnorm (A : Matrix (Fin p) (Fin p) ℝ) :
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ = Matrix.spectralNorm A := by
    rw [Matrix.spectralNorm_def]
    congr 1
  simp only [Subtype.dist_eq, dist_eq_norm]
  rw [stdCoordProj_eq_frameProjector, orthConjProj_complementaryCoord_eq]
  -- Use the local frames `U` and `V` for the coordinate and complementary projectors.
  change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (U * Uᵀ) -
    (1 - Matrix.toEuclideanCLM (𝕜 := ℝ) (V * Vᵀ))‖ = _
  rw [hcomp, ← map_sub, hnorm,
    Matrix.spectralNorm_proj_sub_eq_spectralNorm_compl_transpose_mul hU hW hV
      (by simpa only [add_comm] using hVW)]
  rw [← Matrix.spectralNorm_transpose (Vᵀ * U), Matrix.transpose_mul,
    Matrix.transpose_transpose]
  exact congrArg Matrix.spectralNorm (coordinateFrame_cross hk (Nat.sub_le p k) Q.val)

private theorem continuous_blockSpectralNorm (m n : ℕ) :
    Continuous (fun A : Matrix (Fin m) (Fin n) ℝ ↦ Matrix.spectralNorm A) := by
  have hcont := (LinearMap.continuous_of_finiteDimensional
    ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) (n := Fin n)).trans
      LinearMap.toContinuousLinearMap).toLinearMap).norm
  exact hcont.congr fun A ↦ by simp [Matrix.spectralNorm_def]

/-- The Haar probability of a Grassmannian open ball is a rectangular-block density integral. -/
theorem grassmannian_ball_eq_block_density {p k : ℕ} (hk : k ≤ p)
    (P : PrincipalSubspace p k) (r : ℝ) :
    grassmannianMeasure p k hk (Metric.ball P r) =
      ∫⁻ Z in {Z : Matrix (Fin k) (Fin (p - k)) ℝ | Matrix.spectralNorm Z < r},
        TauCeti.Probability.haarBlockPDF p k (p - k) Z ∂volume := by
  rw [grassmannian_ball_center_independent hk P (stdCoordProj p k hk) r]
  rw [← map_orthConjProj_eq_grassmannianMeasure hk (complementaryCoordProj p k hk),
    Measure.map_apply (measurable_orthConjProj_left _) measurableSet_ball]
  have hset : MeasurableSet
      {Z : Matrix (Fin k) (Fin (p - k)) ℝ | Matrix.spectralNorm Z < r} :=
    measurableSet_lt (continuous_blockSpectralNorm k (p - k)).measurable measurable_const
  have hblock : Measurable (fun Q : Matrix.orthogonalGroup (Fin p) ℝ ↦
      Matrix.upperLeftBlock k (p - k) hk (Nat.sub_le p k) Q.val) :=
    (Matrix.measurable_upperLeftBlock k (p - k) hk
      (Nat.sub_le p k)).comp measurable_subtype_coe
  rw [← withDensity_apply _ hset,
    ← TauCeti.Probability.map_upperLeftBlock_orthogonalHaarProb
      (by omega : k + (p - k) ≤ p), Measure.map_apply hblock hset]
  congr 1
  ext Q
  simp only [Set.mem_preimage, Metric.mem_ball, Set.mem_ofPred_eq]
  rw [dist_comm, dist_stdCoord_orthConj_complementaryCoord]

/-- Every center of the Grassmannian has the same closed-ball probability. -/
theorem grassmannian_closedBall_center_independent {p k : ℕ} (hk : k ≤ p)
    (P R : PrincipalSubspace p k) (r : ℝ) :
    grassmannianMeasure p k hk (Metric.closedBall P r) =
      grassmannianMeasure p k hk (Metric.closedBall R r) := by
  obtain ⟨Q, hQ⟩ := exists_orthConjProj_eq P R
  have hpre : orthConjProj Q ⁻¹' Metric.closedBall R r = Metric.closedBall P r := by
    ext S
    rw [Set.mem_preimage, Metric.mem_closedBall, ← hQ, orthConjProj_dist,
      Metric.mem_closedBall]
  have hmp := measurePreserving_orthConjProj p k hk Q
  rw [← hpre]
  exact hmp.measure_preimage measurableSet_closedBall.nullMeasurableSet

/-- The closed-ball version of the exact Grassmannian-to-Haar-block law. -/
theorem grassmannian_closedBall_eq_block_density {p k : ℕ} (hk : k ≤ p)
    (P : PrincipalSubspace p k) (r : ℝ) :
    grassmannianMeasure p k hk (Metric.closedBall P r) =
      ∫⁻ Z in {Z : Matrix (Fin k) (Fin (p - k)) ℝ | Matrix.spectralNorm Z ≤ r},
        TauCeti.Probability.haarBlockPDF p k (p - k) Z ∂volume := by
  rw [grassmannian_closedBall_center_independent hk P (stdCoordProj p k hk) r]
  rw [← map_orthConjProj_eq_grassmannianMeasure hk (complementaryCoordProj p k hk),
    Measure.map_apply (measurable_orthConjProj_left _) measurableSet_closedBall]
  have hset : MeasurableSet
      {Z : Matrix (Fin k) (Fin (p - k)) ℝ | Matrix.spectralNorm Z ≤ r} :=
    measurableSet_le (continuous_blockSpectralNorm k (p - k)).measurable measurable_const
  have hblock : Measurable (fun Q : Matrix.orthogonalGroup (Fin p) ℝ ↦
      Matrix.upperLeftBlock k (p - k) hk (Nat.sub_le p k) Q.val) :=
    (Matrix.measurable_upperLeftBlock k (p - k) hk
      (Nat.sub_le p k)).comp measurable_subtype_coe
  rw [← withDensity_apply _ hset,
    ← TauCeti.Probability.map_upperLeftBlock_orthogonalHaarProb
      (by omega : k + (p - k) ≤ p), Measure.map_apply hblock hset]
  congr 1
  ext Q
  simp only [Set.mem_preimage, Metric.mem_closedBall, Set.mem_ofPred_eq]
  rw [dist_comm, dist_stdCoord_orthConj_complementaryCoord]

end

end

end Papers.arxiv_1902_03223
