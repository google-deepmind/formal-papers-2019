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

public import Papers.arxiv_1902_03223.MatrixPreliminaries
public import Papers.arxiv_1902_03223.GrassmannBallLaw
public import PaperLib.Probability.RandomMatrix.HaarBlockLaw
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Proposition 11: the exact spectral-ball volume bounds

For a `k × (p-k)` block of a Haar orthogonal matrix, the canonical block density
is a positive dimension-dependent constant times `det(I-ZZᵀ)^(-1/2)`. On the
operator-norm radius-`r` ball, its determinant lies between `(1-r²)^k` and one.
Lebesgue scaling supplies exactly the power `k(p-k)`. No volume estimate is
introduced as a hypothesis, and the measure is the actual Haar probability law.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Matrix ComplexOrder Matrix.Norms.L2Operator

/-- The canonical product Lebesgue measure on matrices is additive Haar measure. -/
local instance matrixVolumeIsAddHaarMeasure (m n : ℕ) :
    (volume : Measure (Matrix (Fin m) (Fin n) ℝ)).IsAddHaarMeasure := by
  let e : (Fin m → Fin n → ℝ) ≃L[ℝ] Matrix (Fin m) (Fin n) ℝ :=
    (Matrix.ofLinearEquiv ℝ (m := Fin m) (n := Fin n)).toContinuousLinearEquiv
  rw [(Matrix.volume_preserving_ofMeasurableEquiv (Fin m) (Fin n) ℝ).map_eq.symm]
  exact e.isAddHaarMeasure_map volume

/-- The open spectral-norm ball in the genuine rectangular matrix space. -/
def matrixSpectralBall (m n : ℕ) (r : ℝ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  {Z | Matrix.spectralNorm Z < r}

theorem matrixSpectralBall_def (m n : ℕ) (r : ℝ) :
    matrixSpectralBall m n r = {Z | Matrix.spectralNorm Z < r} := by rfl

theorem matrixSpectralBall_eq_ball (m n : ℕ) (r : ℝ) :
    matrixSpectralBall m n r = Metric.ball (0 : Matrix (Fin m) (Fin n) ℝ) r := by
  ext Z
  simp only [matrixSpectralBall_def, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right,
    Matrix.spectralNorm_eq_l2OpNorm]

theorem measurableSet_matrixSpectralBall (m n : ℕ) (r : ℝ) :
    MeasurableSet (matrixSpectralBall m n r) := by
  rw [matrixSpectralBall_eq_ball]
  exact measurableSet_ball

/-- Exact Lebesgue scaling in all `mn` matrix coordinates, also in dimension zero. -/
theorem matrixSpectralBall_volume (m n : ℕ) {r : ℝ} (hr : 0 < r) :
    volume (matrixSpectralBall m n r) =
      ENNReal.ofReal (r ^ (m * n)) * volume (matrixSpectralBall m n 1) := by
  simpa only [matrixSpectralBall_eq_ball, Module.finrank_matrix, Fintype.card_fin,
    Module.finrank_self, mul_one] using
    Measure.addHaar_ball_of_pos (volume : Measure (Matrix (Fin m) (Fin n) ℝ)) 0 hr

theorem matrixSpectralBall_volume_ne_top (m n : ℕ) (r : ℝ) :
    volume (matrixSpectralBall m n r) ≠ ⊤ := by
  rw [matrixSpectralBall_eq_ball]
  exact measure_ball_lt_top.ne

theorem matrixSpectralBall_volume_real_pos (m n : ℕ) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (matrixSpectralBall m n r) := by
  apply ENNReal.toReal_pos
  · rw [matrixSpectralBall_eq_ball]
    exact (Metric.measure_ball_pos volume 0 hr).ne'
  · exact matrixSpectralBall_volume_ne_top m n r

/-- The exact normalizer in the square-complement Haar-block density. -/
def grassmannBlockNormalizer (p k : ℕ) : ℝ :=
  TauCeti.multivariateGamma k ((p : ℝ) / 2) /
    (Real.pi ^ (((k : ℝ) * (p - k : ℕ)) / 2) *
      TauCeti.multivariateGamma k ((k : ℝ) / 2))

theorem grassmannBlockNormalizer_def (p k : ℕ) :
    grassmannBlockNormalizer p k =
      TauCeti.multivariateGamma k ((p : ℝ) / 2) /
        (Real.pi ^ (((k : ℝ) * (p - k : ℕ)) / 2) *
          TauCeti.multivariateGamma k ((k : ℝ) / 2)) := by rfl

theorem grassmannBlockNormalizer_pos {p k : ℕ} (hk : k ≤ p) :
    0 < grassmannBlockNormalizer p k := by
  have hkreal : (k : ℝ) ≤ p := by exact_mod_cast hk
  rw [grassmannBlockNormalizer_def]
  exact div_pos (TauCeti.multivariateGamma_pos (by linarith))
    (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (TauCeti.multivariateGamma_pos (by linarith)))

/-- Determinants of the actual matrix-block Gram complement are bounded by the
extreme eigenvalue constraints of the spectral ball. -/
theorem spectralBall_gram_complement_det_bounds {m n : ℕ}
    {Z : Matrix (Fin m) (Fin n) ℝ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hZ : Matrix.spectralNorm Z ≤ r) :
    (1 - r ^ 2) ^ m ≤ (1 - Z * Zᵀ).det ∧ (1 - Z * Zᵀ).det ≤ 1 := by
  have hB : (Z * Zᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose Z
  have hnorm : Matrix.spectralNorm (Z * Zᵀ) = Matrix.spectralNorm Z ^ 2 := by
    simpa only [Matrix.transpose_transpose, Matrix.spectralNorm_transpose] using
      Matrix.spectralNorm_transpose_mul_self Zᵀ
  have heig (i : Fin m) : hB.isHermitian.eigenvalues i ≤ r ^ 2 := by
    have hi := norm_le_pi_norm hB.isHermitian.eigenvalues i
    rw [Real.norm_of_nonneg (hB.eigenvalues_nonneg i),
      ← hB.isHermitian.l2_opNorm_eq_norm_eigenvalues,
      ← Matrix.spectralNorm_eq_l2OpNorm, hnorm] at hi
    exact hi.trans (pow_le_pow_left₀ (Matrix.spectralNorm_nonneg Z) hZ 2)
  have hbase : 0 < 1 - r ^ 2 := by nlinarith
  have hdet : (1 - Z * Zᵀ).det = ∏ i : Fin m, (1 - hB.isHermitian.eigenvalues i) := by
    simpa only [one_smul, one_mul, RCLike.ofReal_real_eq_id, id_eq] using
      hB.isHermitian.det_one_sub_smul (1 : ℝ)
  rw [hdet]
  constructor
  · have h := Finset.prod_le_prod₀ (s := Finset.univ)
      (f := fun _ : Fin m ↦ 1 - r ^ 2)
      (g := fun i ↦ 1 - hB.isHermitian.eigenvalues i)
      (fun _ _ ↦ hbase.le) (fun i _ ↦ sub_le_sub_left (heig i) 1)
    simpa using h
  · have h := Finset.prod_le_prod₀ (s := Finset.univ)
      (f := fun i : Fin m ↦ 1 - hB.isHermitian.eigenvalues i) (g := fun _ ↦ (1 : ℝ))
      (fun i _ ↦ (hbase.trans_le (sub_le_sub_left (heig i) 1)).le)
      (fun i _ ↦ sub_le_self 1 (hB.eigenvalues_nonneg i))
    simpa using h

/-- The exact Haar-block density specialized to complementary dimensions. -/
theorem grassmannBlockPDF_eq {p k : ℕ} (hk : k ≤ p)
    {Z : Matrix (Fin k) (Fin (p - k)) ℝ} (hZ : Matrix.spectralNorm Z < 1) :
    haarBlockPDF p k (p - k) Z =
      ENNReal.ofReal (grassmannBlockNormalizer p k * (1 - Z * Zᵀ).det ^ (-(1 : ℝ) / 2)) := by
  have hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Z * Zᵀ)‖ < 1 := by
    rw [Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.spectralNorm_eq_l2OpNorm]
    have heq : Matrix.spectralNorm (Z * Zᵀ) = Matrix.spectralNorm Z ^ 2 := by
      simpa only [Matrix.transpose_transpose, Matrix.spectralNorm_transpose] using
        Matrix.spectralNorm_transpose_mul_self Zᵀ
    rw [heq]
    nlinarith [Matrix.spectralNorm_nonneg Z]
  rw [haarBlockPDF_def, haarBlockPDFReal_of_norm_lt (by omega) hnorm,
    grassmannBlockNormalizer_def, Nat.cast_sub hk]
  rw [show (p : ℝ) - (p - k) = k by ring]
  congr 2
  congr 1
  ring

/-- The Haar-block density lies between a common constant and that constant
divided by `(1-r²)^(k/2)` throughout the actual spectral ball. -/
theorem grassmannBlockPDF_bounds {p k : ℕ} (hk : k ≤ p) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) {Z : Matrix (Fin k) (Fin (p - k)) ℝ}
    (hZ : Matrix.spectralNorm Z < r) :
    ENNReal.ofReal (grassmannBlockNormalizer p k) ≤ haarBlockPDF p k (p - k) Z ∧
      haarBlockPDF p k (p - k) Z ≤
        ENNReal.ofReal (grassmannBlockNormalizer p k / (1 - r ^ 2) ^ ((k : ℝ) / 2)) := by
  have hC := grassmannBlockNormalizer_pos hk
  have hbase : 0 < 1 - r ^ 2 := by nlinarith
  obtain ⟨hlo, hup⟩ := spectralBall_gram_complement_det_bounds hr0.le hr1 hZ.le
  have hdpos : 0 < (1 - Z * Zᵀ).det := (pow_pos hbase k).trans_le hlo
  have hweightLo : 1 ≤ (1 - Z * Zᵀ).det ^ (-(1 : ℝ) / 2) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hdpos hup (by norm_num)
  have hweightHi : (1 - Z * Zᵀ).det ^ (-(1 : ℝ) / 2) ≤
      1 / (1 - r ^ 2) ^ ((k : ℝ) / 2) := by
    calc
      _ ≤ ((1 - r ^ 2) ^ k) ^ (-(1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (pow_pos hbase k) hlo (by norm_num)
      _ = _ := by
        rw [← Real.rpow_natCast_mul hbase.le]
        rw [show (k : ℝ) * (-(1 : ℝ) / 2) = -((k : ℝ) / 2) by ring,
          Real.rpow_neg hbase.le]
        exact (one_div _).symm
  rw [grassmannBlockPDF_eq hk (hZ.trans hr1)]
  constructor
  · apply ENNReal.ofReal_le_ofReal
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hweightLo hC.le
  · apply ENNReal.ofReal_le_ofReal
    simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hweightHi hC.le

/-- The positive dimension-dependent constant in Proposition 11. -/
def grassmannBallConstant (p k : ℕ) : ℝ :=
  grassmannBlockNormalizer p k * volume.real (matrixSpectralBall k (p - k) 1)

theorem grassmannBallConstant_def (p k : ℕ) :
    grassmannBallConstant p k =
      grassmannBlockNormalizer p k * volume.real (matrixSpectralBall k (p - k) 1) := by rfl

theorem grassmannBallConstant_pos {p k : ℕ} (hk : k ≤ p) :
    0 < grassmannBallConstant p k := by
  rw [grassmannBallConstant_def]
  exact mul_pos (grassmannBlockNormalizer_pos hk)
    (matrixSpectralBall_volume_real_pos _ _ (by norm_num))

/-- Integrating a constant over the spectral ball exposes its exact dimension factor. -/
theorem matrixSpectralBall_lintegral_const (m n : ℕ) {r a : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a) :
    (∫⁻ _ in matrixSpectralBall m n r, ENNReal.ofReal a ∂volume) =
      ENNReal.ofReal (a * r ^ (m * n) * volume.real (matrixSpectralBall m n 1)) := by
  rw [setLIntegral_const, matrixSpectralBall_volume m n hr,
    ← ENNReal.ofReal_toReal (matrixSpectralBall_volume_ne_top m n 1), ← mul_assoc,
    ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul (mul_nonneg ha (pow_nonneg hr.le _))]
  rfl

/-- Exact integration of the density bounds, with the same constant on both sides. -/
theorem grassmannBlock_lintegral_bounds {p k : ℕ} (hk : k ≤ p) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    ENNReal.ofReal (grassmannBallConstant p k * r ^ (k * (p - k))) ≤
      ∫⁻ Z in matrixSpectralBall k (p - k) r, haarBlockPDF p k (p - k) Z ∂volume ∧
    (∫⁻ Z in matrixSpectralBall k (p - k) r, haarBlockPDF p k (p - k) Z ∂volume) ≤
      ENNReal.ofReal (grassmannBallConstant p k * r ^ (k * (p - k)) /
        (1 - r ^ 2) ^ ((k : ℝ) / 2)) := by
  have hC := (grassmannBlockNormalizer_pos hk).le
  have hbase : 0 < 1 - r ^ 2 := by nlinarith
  have hden := (Real.rpow_pos_of_pos hbase ((k : ℝ) / 2)).le
  have hlo := setLIntegral_mono' (μ := volume)
    (f := fun _ ↦ ENNReal.ofReal (grassmannBlockNormalizer p k))
    (g := haarBlockPDF p k (p - k)) (measurableSet_matrixSpectralBall k (p - k) r)
    (fun Z hZ ↦ by
      obtain ⟨hlower, _⟩ := grassmannBlockPDF_bounds hk hr0 hr1 hZ
      exact hlower)
  have hup := setLIntegral_mono' (μ := volume)
    (f := haarBlockPDF p k (p - k))
    (g := fun _ ↦ ENNReal.ofReal
      (grassmannBlockNormalizer p k / (1 - r ^ 2) ^ ((k : ℝ) / 2)))
    (measurableSet_matrixSpectralBall k (p - k) r)
    (fun Z hZ ↦ by
      obtain ⟨_, hupper⟩ := grassmannBlockPDF_bounds hk hr0 hr1 hZ
      exact hupper)
  rw [matrixSpectralBall_lintegral_const _ _ hr0 hC] at hlo
  rw [matrixSpectralBall_lintegral_const _ _ hr0 (div_nonneg hC hden)] at hup
  constructor
  · convert hlo using 1
    rw [grassmannBallConstant_def]
    congr 1
    ring
  · convert hup using 1
    rw [grassmannBallConstant_def]
    congr 1
    ring

/-- The boundary of a positive-radius spectral ball has zero product Lebesgue measure. -/
theorem matrixSpectralBall_restrict_closed_eq {m n : ℕ} {r : ℝ} (hr : r ≠ 0) :
    (volume : Measure (Matrix (Fin m) (Fin n) ℝ)).restrict
        {Z | Matrix.spectralNorm Z ≤ r} = volume.restrict (matrixSpectralBall m n r) := by
  have hset : {Z : Matrix (Fin m) (Fin n) ℝ | Matrix.spectralNorm Z ≤ r} =
      Metric.closedBall 0 r := by
    ext Z
    simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right,
      Matrix.spectralNorm_eq_l2OpNorm]
  rw [hset, matrixSpectralBall_eq_ball]
  exact Measure.restrict_closedBall_eq_restrict_ball_of_ne_zero volume 0 hr

/-- Proposition 11 for the canonical Haar probability, in extended nonnegative reals. -/
theorem proposition11_ball_ennreal {p k : ℕ} (hk : k ≤ p)
    (P : PrincipalSubspace p k) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ENNReal.ofReal (grassmannBallConstant p k * r ^ (k * (p - k))) ≤
        grassmannianMeasure p k hk (Metric.ball P r) ∧
      grassmannianMeasure p k hk (Metric.ball P r) ≤
        ENNReal.ofReal (grassmannBallConstant p k * r ^ (k * (p - k)) /
          (1 - r ^ 2) ^ ((k : ℝ) / 2)) := by
  simpa only [grassmannian_ball_eq_block_density, matrixSpectralBall_def] using
    grassmannBlock_lintegral_bounds hk hr0 hr1

/-- Proposition 11 with an explicit strictly positive constant, for every center and radius. -/
theorem proposition11_ball {p k : ℕ} (hk : k ≤ p) (P : PrincipalSubspace p k)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    grassmannBallConstant p k * r ^ (k * (p - k)) ≤
        (grassmannianMeasure p k hk).real (Metric.ball P r) ∧
      (grassmannianMeasure p k hk).real (Metric.ball P r) ≤
        grassmannBallConstant p k * r ^ (k * (p - k)) /
          (1 - r ^ 2) ^ ((k : ℝ) / 2) := by
  obtain ⟨hlo, hup⟩ := proposition11_ball_ennreal hk P hr0 hr1
  have hnum : 0 ≤ grassmannBallConstant p k * r ^ (k * (p - k)) :=
    mul_nonneg (grassmannBallConstant_pos hk).le (pow_nonneg hr0.le _)
  have hbase : 0 < 1 - r ^ 2 := by nlinarith
  constructor
  · have h := ENNReal.toReal_mono (measure_ne_top _ _) hlo
    simpa only [measureReal_def, ENNReal.toReal_ofReal hnum] using h
  · have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hup
    simpa only [measureReal_def, ENNReal.toReal_ofReal
      (div_nonneg hnum (Real.rpow_pos_of_pos hbase _).le)] using h

/-- **Proposition 11 (volume of `d₂` balls).** One positive dimension-dependent
constant gives both bounds uniformly over the genuine Grassmannian and `0<r<1`. -/
theorem proposition11 {p k : ℕ} (hk : k ≤ p) :
    ∃ c : ℝ, 0 < c ∧ ∀ (P : PrincipalSubspace p k) (r : ℝ), 0 < r → r < 1 →
      c * r ^ (k * (p - k)) ≤ (grassmannianMeasure p k hk).real (Metric.ball P r) ∧
        (grassmannianMeasure p k hk).real (Metric.ball P r) ≤
          c * r ^ (k * (p - k)) / (1 - r ^ 2) ^ ((k : ℝ) / 2) := by
  exact ⟨grassmannBallConstant p k, grassmannBallConstant_pos hk,
    fun P _ hr0 hr1 ↦ proposition11_ball hk P hr0 hr1⟩

/-- Positive-radius Grassmannian balls have zero boundary probability under Haar measure. -/
theorem grassmannian_closedBall_eq_ball {p k : ℕ} (hk : k ≤ p)
    (P : PrincipalSubspace p k) {r : ℝ} (hr : r ≠ 0) :
    grassmannianMeasure p k hk (Metric.closedBall P r) =
      grassmannianMeasure p k hk (Metric.ball P r) := by
  rw [grassmannian_closedBall_eq_block_density, grassmannian_ball_eq_block_density]
  rw [matrixSpectralBall_restrict_closed_eq hr, matrixSpectralBall_def]

/-- Proposition 11 for closed balls, with the same explicit constant as for open balls. -/
theorem proposition11_closedBall {p k : ℕ} (hk : k ≤ p)
    (P : PrincipalSubspace p k) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    grassmannBallConstant p k * r ^ (k * (p - k)) ≤
        (grassmannianMeasure p k hk).real (Metric.closedBall P r) ∧
      (grassmannianMeasure p k hk).real (Metric.closedBall P r) ≤
        grassmannBallConstant p k * r ^ (k * (p - k)) /
          (1 - r ^ 2) ^ ((k : ℝ) / 2) := by
  -- Unfold `Measure.real` in both bounds before rewriting the closed-ball measure.
  change _ ≤ (grassmannianMeasure p k hk (Metric.closedBall P r)).toReal ∧
    (grassmannianMeasure p k hk (Metric.closedBall P r)).toReal ≤ _
  rw [grassmannian_closedBall_eq_ball hk P hr0.ne']
  exact proposition11_ball hk P hr0 hr1

end

end

end Papers.arxiv_1902_03223
