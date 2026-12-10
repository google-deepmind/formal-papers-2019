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

public import Papers.arxiv_1902_03223.DriftingPowerMethod
public import PaperLib.Optimization.MatrixCompletion.Basic
import Papers.arxiv_1902_03223.OjaGrouping
import TauCeti.Analysis.Matrix.OrthogonalRows
import PaperLib.MeasureTheory.Geometric.GrassmannianMeasure

/-!
# The uniform orthonormal initialization in Theorem 20

The canonical Stiefel Haar probability is the law of the genuine Gaussian QR
frame. Normalizing before multiplying preserves the product's column space.
These facts transfer the quantitative Gaussian theorem to the source's
uniformly distributed orthonormal start.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Matrix Matrix.Norms.L2Operator ENNReal

/-- Orthogonal changes of ambient coordinates commute with QR on full-rank input. -/
theorem normalizeFrame_mul_orthogonal {p k : ℕ} (hkp : k ≤ p)
    (U : Matrix.orthogonalGroup (Fin p) ℝ) {G : SignalMatrix p k}
    (hG : G ∈ Matrix.fullColRankMatrixSet p k) :
    normalizeFrame hkp ((U : Matrix (Fin p) (Fin p) ℝ) * G) =
      (U : Matrix (Fin p) (Fin p) ℝ) * normalizeFrame hkp G := by
  have hUU := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp U.property
  have hdet := Matrix.isUnit_det_of_left_inverse hUU
  have hUG : (U : Matrix (Fin p) (Fin p) ℝ) * G ∈
      Matrix.fullColRankMatrixSet p k := by
    rw [Matrix.mem_fullColRankMatrixSet_iff_rank_eq,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hdet]
    exact Matrix.mem_fullColRankMatrixSet_iff_rank_eq.mp hG
  have hQ : ((U : Matrix (Fin p) (Fin p) ℝ) * Matrix.qrFactorQ G) ∈
      Matrix.stiefelMatrixSet (Fin p) (Fin k) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff,
      Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (Matrix.qrFactorQ G),
      hUU, Matrix.one_mul]
    exact Matrix.isOrthonormalCols_iff.mp
      (Matrix.mem_stiefelMatrixSet_iff.mp (Matrix.qrFactorQ_mem_stiefelMatrixSet hG))
  rw [normalizeFrame_of_fullRank hkp hUG, normalizeFrame_of_fullRank hkp hG]
  apply Matrix.qrFactorQ_eq_of_qr hQ (Matrix.isUpperTriangular_qrFactorR hG)
    (Matrix.qrFactorR_diag_pos hG)
  rw [Matrix.mul_assoc, Matrix.qrFactorQ_mul_qrFactorR hG]

private theorem stiefel_frame_extension {p k : ℕ} (hkp : k ≤ p)
    {V : SignalMatrix p k} (hV : V.IsOrthonormalCols) :
    ∃ Q : Matrix.orthogonalGroup (Fin p) ℝ, Matrix.stiefelProj hkp Q = V := by
  obtain ⟨Q, hQ, hQV⟩ := Matrix.exists_mul_conjTranspose_eq_one_and_submatrix_eq Vᵀ
    (Fin.castLE_injective hkp) (by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
        using Matrix.isOrthonormalCols_iff.mp hV)
  let U : Matrix.orthogonalGroup (Fin p) ℝ :=
    ⟨Qᵀ, (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mpr (by
      simpa only [Matrix.transpose_transpose, Matrix.conjTranspose_eq_transpose_of_trivial]
        using hQ)⟩
  refine ⟨U, ?_⟩
  ext i j
  simpa only [Matrix.stiefelProj_apply, U, Matrix.transpose_apply, Matrix.submatrix_apply,
    id_eq] using congrArg (fun A ↦ A j i) hQV

private theorem normalizedGaussian_orthonormal {p k : ℕ} (hkp : k ≤ p) :
    ∀ᵐ V ∂(stdGaussianMatrix p k).map (normalizeFrame hkp), V.IsOrthonormalCols := by
  have hset : MeasurableSet {V : SignalMatrix p k | V.IsOrthonormalCols} := by
    simp only [Matrix.isOrthonormalCols_iff]
    exact (isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id)
      continuous_const).measurableSet
  exact (ae_map_iff (measurable_normalizeFrame hkp).aemeasurable hset).mpr
    (ae_of_all _ (normalizeFrame_isOrthonormalCols hkp))

/-- Gaussian QR retains the ambient orthogonal invariance of the Gaussian input law. -/
theorem map_normalizeFrame_stdGaussianMatrix_invariant {p k : ℕ} (hkp : k ≤ p)
    (Q : Matrix.orthogonalGroup (Fin p) ℝ) :
    ((stdGaussianMatrix p k).map (normalizeFrame hkp)).map
        (fun V ↦ (Q : Matrix (Fin p) (Fin p) ℝ) * V) =
      (stdGaussianMatrix p k).map (normalizeFrame hkp) := by
  have hnorm := measurable_normalizeFrame hkp
  have hm : Measurable (fun V : SignalMatrix p k ↦
      (Q : Matrix (Fin p) (Fin p) ℝ) * V) :=
    (continuous_const.matrix_mul continuous_id).measurable
  have hmp := measurePreserving_mul_left_stdGaussianMatrix (n := k)
    ((Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp Q.property)
  rw [Measure.map_map hm hnorm]
  have hae : ((fun V : SignalMatrix p k ↦
      (Q : Matrix (Fin p) (Fin p) ℝ) * V) ∘ normalizeFrame hkp) =ᵐ[
        stdGaussianMatrix p k]
      (normalizeFrame hkp ∘ fun G ↦ (Q : Matrix (Fin p) (Fin p) ℝ) * G) := by
    filter_upwards [ae_fullRank_stdGaussianMatrix hkp] with G hG
    exact (normalizeFrame_mul_orthogonal hkp Q hG).symm
  rw [Measure.map_congr hae, ← Measure.map_map hnorm hmp.measurable, hmp.map_eq]

/-- Averaging the orbit of any orthonormal frame gives the same Stiefel Haar integral. -/
theorem orthogonal_orbit_lintegral {p k : ℕ} (hkp : k ≤ p)
    {V : SignalMatrix p k} (hV : V.IsOrthonormalCols)
    (f : SignalMatrix p k → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ Q, f ((Q : Matrix (Fin p) (Fin p) ℝ) * V) ∂Matrix.orthogonalHaarProb p) =
      ∫⁻ W, f W ∂Matrix.stiefelHaarProb p k hkp := by
  have : (Matrix.orthogonalHaarProb p).IsMulRightInvariant := by
    rw [MeasureTheory.eq_orthogonalHaarProbMeasure_of_isMulLeftInvariant p
      (Matrix.orthogonalHaarProb p)]
    infer_instance
  obtain ⟨Q₀, hQ₀⟩ := stiefel_frame_extension hkp hV
  rw [← hQ₀]
  simp_rw [← Matrix.stiefelProj_mul]
  -- The orbit is right translation by the orthogonal extension, followed by Stiefel projection.
  change ∫⁻ Q, (f ∘ Matrix.stiefelProj hkp) (Q * Q₀) ∂Matrix.orthogonalHaarProb p = _
  rw [← lintegral_map (hf.comp (Matrix.measurable_stiefelProj hkp))
    (measurable_mul_const Q₀), map_mul_right_eq_self (Matrix.orthogonalHaarProb p) Q₀]
  rw [Matrix.stiefelHaarProb_def, lintegral_map hf (Matrix.measurable_stiefelProj hkp)]
  rfl

/-- An invariant frame law is unchanged by averaging its integrals over the orthogonal group. -/
theorem invariant_frame_lintegral_average {p k : ℕ} (ν : Measure (SignalMatrix p k))
    (hinv : ∀ Q : Matrix.orthogonalGroup (Fin p) ℝ,
      ν.map (fun V ↦ (Q : Matrix (Fin p) (Fin p) ℝ) * V) = ν)
    (f : SignalMatrix p k → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ V, f V ∂ν = ∫⁻ Q, (∫⁻ V, f ((Q : Matrix (Fin p) (Fin p) ℝ) * V) ∂ν)
      ∂Matrix.orthogonalHaarProb p := by
  have heq (Q : Matrix.orthogonalGroup (Fin p) ℝ) :
      ∫⁻ V, f ((Q : Matrix (Fin p) (Fin p) ℝ) * V) ∂ν = ∫⁻ V, f V ∂ν := by
    have hm : Measurable (fun V : SignalMatrix p k ↦
        (Q : Matrix (Fin p) (Fin p) ℝ) * V) :=
      (continuous_const.matrix_mul continuous_id).measurable
    rw [← lintegral_map hf hm, hinv Q]
  simp_rw [heq, lintegral_const, measure_univ, mul_one]

/-- Orthogonal invariance uniquely determines a probability measure supported on Stiefel frames. -/
theorem stiefelHaarProb_eq_of_invariant {p k : ℕ} (hkp : k ≤ p)
    (ν : Measure (SignalMatrix p k)) [IsProbabilityMeasure ν]
    (hνorth : ∀ᵐ V ∂ν, V.IsOrthonormalCols)
    (hinv : ∀ Q : Matrix.orthogonalGroup (Fin p) ℝ,
      ν.map (fun V ↦ (Q : Matrix (Fin p) (Fin p) ℝ) * V) = ν) :
    ν = Matrix.stiefelHaarProb p k hkp := by
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  have hact : Measurable (fun z : SignalMatrix p k × Matrix.orthogonalGroup (Fin p) ℝ ↦
      f ((z.snd : Matrix (Fin p) (Fin p) ℝ) * z.fst)) :=
    hf.comp ((continuous_subtype_val.comp continuous_snd).matrix_mul
      continuous_fst).measurable
  have horbit : ∀ᵐ V ∂ν,
      (∫⁻ Q, f ((Q : Matrix (Fin p) (Fin p) ℝ) * V) ∂Matrix.orthogonalHaarProb p) =
        ∫⁻ W, f W ∂Matrix.stiefelHaarProb p k hkp := by
    filter_upwards [hνorth] with V hV
    exact orthogonal_orbit_lintegral hkp hV f hf
  rw [invariant_frame_lintegral_average ν hinv f hf,
    (lintegral_lintegral_swap hact.aemeasurable).symm,
    lintegral_congr_ae horbit, lintegral_const, measure_univ, mul_one]

/-- QR of an actual standard Gaussian matrix has the canonical uniform Stiefel law. -/
theorem map_normalizeFrame_stdGaussianMatrix {p k : ℕ} (hkp : k ≤ p) :
    (stdGaussianMatrix p k).map (normalizeFrame hkp) = Matrix.stiefelHaarProb p k hkp := by
  have : IsProbabilityMeasure ((stdGaussianMatrix p k).map (normalizeFrame hkp)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_normalizeFrame hkp).aemeasurable).mpr inferInstance
  exact stiefelHaarProb_eq_of_invariant hkp _ (normalizedGaussian_orthonormal hkp)
    (map_normalizeFrame_stdGaussianMatrix_invariant hkp)

/-- Initial QR normalization does not alter the final product subspace whenever
the raw initial matrix and the multiplied matrix both have full column rank. -/
theorem normalized_product_projector_eq {p k : ℕ} (hkp : k ≤ p)
    (P : Matrix (Fin p) (Fin p) ℝ) {G : SignalMatrix p k}
    (hG : G ∈ Matrix.fullColRankMatrixSet p k)
    (hPG : P * G ∈ Matrix.fullColRankMatrixSet p k) :
    normalizeFrame hkp (P * normalizeFrame hkp G) *
        (normalizeFrame hkp (P * normalizeFrame hkp G))ᵀ =
      normalizeFrame hkp (P * G) * (normalizeFrame hkp (P * G))ᵀ := by
  have hrange := matrix_range_mul_eq P (range_normalizeFrame hkp hG)
  have hrank : P * normalizeFrame hkp G ∈ Matrix.fullColRankMatrixSet p k := by
    rw [Matrix.mem_fullColRankMatrixSet_iff_rank_eq,
      Matrix.rank_eq_finrank_range_toEuclideanLin, hrange,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact Matrix.mem_fullColRankMatrixSet_iff_rank_eq.mp hPG
  apply orthonormal_projectors_eq_of_range_eq
    (normalizeFrame_isOrthonormalCols hkp _) (normalizeFrame_isOrthonormalCols hkp _)
  exact (range_normalizeFrame hkp hrank).trans
    (hrange.trans (range_normalizeFrame hkp hPG).symm)

/-- Uniform Stiefel and raw Gaussian initializers give exactly the same final
projector-loss tail for any fixed product of rank at least `k`. -/
theorem normalized_product_haar_tail_eq_gaussian {p k : ℕ} (hkp : k ≤ p)
    (P : Matrix (Fin p) (Fin p) ℝ) (hrank : k ≤ P.rank)
    (U : SignalMatrix p k) (r : ℝ) :
    (Matrix.stiefelHaarProb p k hkp).real {V | r < Matrix.spectralNorm
      (U * Uᵀ - normalizeFrame hkp (P * V) * (normalizeFrame hkp (P * V))ᵀ)} =
    (stdGaussianMatrix p k).real {G | r < Matrix.spectralNorm
      (U * Uᵀ - normalizeFrame hkp (P * G) * (normalizeFrame hkp (P * G))ᵀ)} := by
  have hframe : Measurable (fun V : SignalMatrix p k ↦ normalizeFrame hkp (P * V)) :=
    (measurable_normalizeFrame hkp).comp
      (continuous_const.matrix_mul continuous_id).measurable
  have hmatrix : Measurable (fun V : SignalMatrix p k ↦
      U * Uᵀ - normalizeFrame hkp (P * V) * (normalizeFrame hkp (P * V))ᵀ) := by
    exact measurable_const.sub ((continuous_fst.matrix_mul continuous_snd).measurable.comp
      (hframe.prodMk (continuous_id.matrix_transpose.measurable.comp hframe)))
  have hset : MeasurableSet {V : SignalMatrix p k | r < Matrix.spectralNorm
      (U * Uᵀ - normalizeFrame hkp (P * V) * (normalizeFrame hkp (P * V))ᵀ)} := by
    simpa only [Matrix.spectralNorm_eq_l2OpNorm] using
      measurableSet_lt measurable_const hmatrix.norm
  rw [← map_normalizeFrame_stdGaussianMatrix hkp, Measure.real,
    Measure.map_apply (measurable_normalizeFrame hkp) hset, Measure.real]
  congr 1
  apply measure_congr
  filter_upwards [ae_fullRank_stdGaussianMatrix hkp,
    ae_fullRank_mul_stdGaussianMatrix P hrank] with G hG hPG
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, normalized_product_projector_eq hkp P hG hPG]

/-- Theorem 20 for the source's uniformly random orthonormal start, expressed
using the canonical Stiefel Haar probability and explicit universal constants. -/
theorem drifting_power_method_uniform {p k : ℕ} (hk : 0 < k) (hkp : k < p)
    (M Q E : ℕ → Matrix (Fin p) (Fin p) ℝ) (d : ℕ → Fin p → ℝ)
    {δ noise Λ ε η : ℝ} (hreg : AmplificationRegime δ noise Λ ε η) (n : ℕ)
    (hQ : ∀ i ≤ n, Matrix.IsAbsSortedEigendecomp (M i) (Q i) (d i))
    (hgap : ∀ i ≤ n, δ + noise ≤ (M i).singularValue (k - 1))
    (htail : ∀ i ≤ n, (M i).singularValue k = noise)
    (hE : ∀ i ≤ n, Matrix.spectralNorm (E i) ≤ Λ)
    (hdrift : ∀ i, i + 1 ≤ n → Matrix.spectralNorm
      ((Matrix.complCols k hkp.le (Q (i + 1)))ᵀ * Matrix.topCols k hkp.le (Q i)) ≤ η)
    {τ : ℝ} (hτ : 0 < τ) :
    (Matrix.stiefelHaarProb p k hkp.le).real {V |
      ε + 6 * Real.exp 1 * (amplificationGain δ noise Λ ε η)⁻¹ ^ (n + 1) * τ *
          Real.sqrt ((p : ℝ) * k) <
        Matrix.spectralNorm
          (Matrix.topCols k hkp.le (Q n) * (Matrix.topCols k hkp.le (Q n))ᵀ -
            normalizeFrame hkp.le (Matrix.reverseProd (fun i ↦ M i + E i) (n + 1) * V) *
              (normalizeFrame hkp.le
                (Matrix.reverseProd (fun i ↦ M i + E i) (n + 1) * V))ᵀ)} ≤
      τ⁻¹ + Real.exp (-(p : ℝ) / 2) := by
  obtain ⟨_, _, _, _, _, _, hP, _⟩ :=
    deterministic_power_method_bound hk hkp M Q E d hreg n hQ hgap htail hE hdrift
  rw [normalized_product_haar_tail_eq_gaussian hkp.le _
    (rank_ge_of_signal_singularValue_pos hk hP)]
  exact drifting_power_method hk hkp M Q E d hreg n hQ hgap htail hE hdrift hτ

end

end

end Papers.arxiv_1902_03223
