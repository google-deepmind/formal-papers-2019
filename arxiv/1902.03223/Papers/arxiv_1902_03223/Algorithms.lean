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

public import Papers.arxiv_1902_03223.CoordinateRotation
public import Papers.arxiv_1902_03223.Models
public import PaperLib.Analysis.Matrix.QRSmooth
public import PaperLib.Analysis.Matrix.StiefelQR
public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import PaperLib.Probability.Concentration.MatrixProduct
public import TauCeti.Analysis.Matrix.MeasurableSpace

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# The noisy power method and Oja's iteration

The update matrices are the actual sample covariance and rank-one observation updates. The
normalization uses the canonical positive-diagonal QR factor, and agrees with normalized
Gram–Schmidt whenever the input columns are independent. A fixed coordinate frame completes
the algorithm on deficient inputs; the resulting normalization is a measurable total map.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory Matrix
open scoped Matrix Matrix.Norms.Frobenius

/-- A measurable total version of the source's Gram–Schmidt normalization. The exceptional
rank-deficient input is assigned a fixed valid frame. -/
def normalizeFrame {p k : ℕ} (hkp : k ≤ p) (Y : SignalMatrix p k) : SignalMatrix p k := by
  classical
  exact if Y ∈ Matrix.fullColRankMatrixSet p k then Matrix.qrFactorQ Y
    else coordinateFrame (Fin.castLEEmb hkp)

theorem normalizeFrame_of_fullRank {p k : ℕ} (hkp : k ≤ p) {Y : SignalMatrix p k}
    (hY : Y ∈ Matrix.fullColRankMatrixSet p k) : normalizeFrame hkp Y = Matrix.qrFactorQ Y := by
  simp only [normalizeFrame, ite_eq_left hY]

/-- Every normalized output has exactly orthonormal columns, including on exceptional inputs. -/
theorem normalizeFrame_isOrthonormalCols {p k : ℕ} (hkp : k ≤ p) (Y : SignalMatrix p k) :
    (normalizeFrame hkp Y).IsOrthonormalCols := by
  by_cases hY : Y ∈ Matrix.fullColRankMatrixSet p k
  · rw [normalizeFrame_of_fullRank hkp hY]
    exact Matrix.mem_stiefelMatrixSet_iff.mp (Matrix.qrFactorQ_mem_stiefelMatrixSet hY)
  · simpa only [normalizeFrame, ite_eq_right hY] using
      coordinateFrame_isOrthonormalCols (Fin.castLEEmb hkp)

/-- The total normalization is measurable because QR is continuous on the open full-rank set. -/
theorem measurable_normalizeFrame {p k : ℕ} (hkp : k ≤ p) :
    Measurable (normalizeFrame hkp) := by
  classical
  let : BorelSpace (Matrix (Fin p) (Fin k) ℝ) :=
    inferInstanceAs (BorelSpace (Fin p → Fin k → ℝ))
  have hcont : ContinuousOn (fun Y : SignalMatrix p k ↦ Matrix.qrFactorQ Y)
      (Matrix.fullColRankMatrixSet p k) := (Matrix.contDiffOn_qrFactorQ p k).continuousOn
  have hset : MeasurableSet (Matrix.fullColRankMatrixSet p k) :=
    (Matrix.isOpen_fullColRankMatrixSet p k).measurableSet
  exact hcont.measurable_piecewise continuous_const.continuousOn hset

/-- Normalization fixes every already orthonormal input. -/
theorem normalizeFrame_self {p k : ℕ} (hkp : k ≤ p) {Y : SignalMatrix p k}
    (hY : Y.IsOrthonormalCols) : normalizeFrame hkp Y = Y := by
  have hmem := Matrix.mem_stiefelMatrixSet_iff.mpr hY
  rw [normalizeFrame_of_fullRank hkp
    (Matrix.stiefelMatrixSet_subset_fullColRankMatrixSet p k hmem)]
  exact Matrix.qrFactorQ_of_mem_stiefelMatrixSet hmem

/-- On full-rank input, this is exactly the canonical normalized Gram–Schmidt algorithm. -/
theorem normalizeFrame_eq_stiefelQR {p k : ℕ} (hkp : k ≤ p) {Y : SignalMatrix p k}
    (hY : Y ∈ Matrix.fullColRankMatrixSet p k) : normalizeFrame hkp Y = Matrix.stiefelQR Y := by
  rw [normalizeFrame_of_fullRank hkp hY]
  have hrank : Y.rank = Fintype.card (Fin k) := by
    simpa using Matrix.mem_fullColRankMatrixSet_iff_rank_eq.mp hY
  apply Matrix.qrFactorQ_eq_of_qr (Matrix.stiefelQR_mem_stiefelMatrixSet_of_rank_eq_card hrank)
  · intro i j hij
    exact Matrix.stiefelQRR_eq_zero_of_lt Y hij
  · exact Matrix.stiefelQRR_diag_pos_of_rank_eq_card hrank
  · exact (Matrix.stiefelQR_mul_stiefelQRR_of_rank_eq_card hrank).symm

/-- Positive-diagonal QR reconstructs its input by an invertible right factor. -/
theorem normalizeFrame_mul_qrFactorR {p k : ℕ} (hkp : k ≤ p) {Y : SignalMatrix p k}
    (hY : Y ∈ Matrix.fullColRankMatrixSet p k) :
    normalizeFrame hkp Y * Matrix.qrFactorR Y = Y := by
  rw [normalizeFrame_of_fullRank hkp hY]
  exact Matrix.qrFactorQ_mul_qrFactorR hY

/-- Normalization preserves the actual Euclidean column space whenever Gram–Schmidt is
well-defined. -/
theorem range_normalizeFrame {p k : ℕ} (hkp : k ≤ p) {Y : SignalMatrix p k}
    (hY : Y ∈ Matrix.fullColRankMatrixSet p k) :
    LinearMap.range (normalizeFrame hkp Y).toEuclideanLin = LinearMap.range Y.toEuclideanLin := by
  have hQ := normalizeFrame_isOrthonormalCols hkp Y
  have hrec := normalizeFrame_mul_qrFactorR hkp hY
  have hle : LinearMap.range Y.toEuclideanLin ≤
      LinearMap.range (normalizeFrame hkp Y).toEuclideanLin := by
    rintro v ⟨x, rfl⟩
    refine ⟨(Matrix.qrFactorR Y).toEuclideanLin x, ?_⟩
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply] using
      congrArg (fun A : SignalMatrix p k ↦ A.toEuclideanLin x) hrec
  apply (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [← Matrix.rank_eq_finrank_range_toEuclideanLin,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin, hQ.rank_eq_card,
    Matrix.mem_fullColRankMatrixSet_iff_rank_eq.mp hY, Fintype.card_fin]

/-- A finite observation path, extended by zero after its actual time horizon. Active blocks
only use the original indices. -/
def streamAt {p T : ℕ} (x : ObservationPath p T) (t : ℕ) : Observation p :=
  if ht : t < T then x ⟨t, ht⟩ else 0

theorem streamAt_eq {p T : ℕ} (x : ObservationPath p T) (t : Fin T) :
    streamAt x t.val = x t := by
  simp [streamAt, t.isLt]

theorem continuous_streamAt {p T : ℕ} (t : ℕ) :
    Continuous (fun x : ObservationPath p T ↦ streamAt x t) := by
  unfold streamAt
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

/-- The block data matrix whose columns are the next `B` observations, in chronological order. -/
def blockData {p T : ℕ} (B : ℕ) (x : ObservationPath p T) (ℓ : ℕ) :
    Matrix (Fin p) (Fin B) ℝ := fun i j ↦ streamAt x (ℓ * B + j.val) i

/-- The genuine block empirical covariance used by the noisy power method. -/
def npmBlock {p T : ℕ} (B : ℕ) (x : ObservationPath p T) (ℓ : ℕ) :
    Matrix (Fin p) (Fin p) ℝ := Matrix.sampleCovariance (blockData B x ℓ)

theorem npmBlock_eq_sum {p T : ℕ} (B : ℕ) (x : ObservationPath p T) (ℓ : ℕ) :
    npmBlock B x ℓ = (B : ℝ)⁻¹ • ∑ j : Fin B,
      Matrix.vecMulVec (streamAt x (ℓ * B + j.val)).ofLp
        (streamAt x (ℓ * B + j.val)).ofLp := by
  rw [npmBlock, Matrix.sampleCovariance_eq_sampleSecondMoment, TauCeti.sampleSecondMoment_def,
    TauCeti.finiteMean_eq_inv_smul_sum]
  simp [blockData]

/-- Every block covariance is a continuous function of the observed sample path. -/
theorem continuous_npmBlock {p T : ℕ} (B ℓ : ℕ) :
    Continuous (fun x : ObservationPath p T ↦ npmBlock B x ℓ) := by
  simp only [npmBlock_eq_sum]
  have hs : Continuous (fun x : ObservationPath p T ↦ ∑ j : Fin B,
      Matrix.vecMulVec (streamAt x (ℓ * B + j.val)).ofLp
        (streamAt x (ℓ * B + j.val)).ofLp) := by
    apply continuous_finsetSum
    intro j _
    apply continuous_pi
    intro i
    apply continuous_pi
    intro a
    exact ((PiLp.continuous_apply 2 _ i).comp (continuous_streamAt _)).mul
      ((PiLp.continuous_apply 2 _ a).comp (continuous_streamAt _))
  exact (continuous_const : Continuous (fun _ : ObservationPath p T ↦ (B : ℝ)⁻¹)).smul hs

/-- The actual per-observation Oja multiplier. -/
def ojaMultiplier {p : ℕ} (ζ : ℝ) (x : Observation p) : Matrix (Fin p) (Fin p) ℝ :=
  1 + ζ • Matrix.vecMulVec x.ofLp x.ofLp

theorem ojaMultiplier_def {p : ℕ} (ζ : ℝ) (x : Observation p) :
    ojaMultiplier ζ x = 1 + ζ • Matrix.vecMulVec x.ofLp x.ofLp := by rfl

/-- The rank-one Oja update depends continuously on its observation. -/
theorem continuous_ojaMultiplier {p : ℕ} (ζ : ℝ) :
    Continuous (ojaMultiplier (p := p) ζ) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [ojaMultiplier_def, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply]
  exact continuous_const.add
    (((PiLp.continuous_apply 2 _ i).mul (PiLp.continuous_apply 2 _ j)).const_smul ζ)

/-- At a nonnegative learning rate every Oja multiplier is positive definite, even for a zero
observation. Thus normalization is well-defined for full-column-rank input. -/
theorem ojaMultiplier_posDef {p : ℕ} {ζ : ℝ} (hζ : 0 ≤ ζ) (x : Observation p) :
    (ojaMultiplier ζ x).PosDef := by
  rw [ojaMultiplier_def]
  apply Matrix.PosDef.one.add_posSemidef
  simpa only [star_trivial] using (Matrix.posSemidef_vecMulVec_self_star x.ofLp).smul hζ

/-- An invertible left multiplier preserves full column rank. -/
theorem fullRank_mul_of_isUnit {p k : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    {Q : SignalMatrix p k} (hM : IsUnit M) (hQ : Q ∈ Matrix.fullColRankMatrixSet p k) :
    M * Q ∈ Matrix.fullColRankMatrixSet p k := by
  rw [Matrix.mem_fullColRankMatrixSet_iff_mulVec_injective] at hQ ⊢
  simpa only [Matrix.mulVec_mulVec, Function.comp_def] using
    (Matrix.mulVec_injective_of_isUnit hM).comp hQ

/-- NPM, including the source's raw starting matrix and one Gram–Schmidt normalization after
each block multiplication. -/
def npmIterate {p k T : ℕ} (hkp : k ≤ p) (B : ℕ) (x : ObservationPath p T)
    (Q₀ : SignalMatrix p k) : ℕ → SignalMatrix p k
  | 0 => Q₀
  | ℓ + 1 => normalizeFrame hkp (npmBlock B x ℓ * npmIterate hkp B x Q₀ ℓ)

/-- Oja's iteration, including the source's raw starting matrix. -/
def ojaIterate {p k T : ℕ} (hkp : k ≤ p) (ζ : ℝ) (x : ObservationPath p T)
    (Q₀ : SignalMatrix p k) : ℕ → SignalMatrix p k
  | 0 => Q₀
  | t + 1 => normalizeFrame hkp (ojaMultiplier ζ (streamAt x t) * ojaIterate hkp ζ x Q₀ t)

theorem npmIterate_zero {p k T : ℕ} (hkp : k ≤ p) (B : ℕ)
    (x : ObservationPath p T) (Q₀ : SignalMatrix p k) : npmIterate hkp B x Q₀ 0 = Q₀ := by rfl

theorem npmIterate_succ {p k T : ℕ} (hkp : k ≤ p) (B : ℕ)
    (x : ObservationPath p T) (Q₀ : SignalMatrix p k) (ℓ : ℕ) :
    npmIterate hkp B x Q₀ (ℓ + 1) =
      normalizeFrame hkp (npmBlock B x ℓ * npmIterate hkp B x Q₀ ℓ) := by rfl

theorem ojaIterate_zero {p k T : ℕ} (hkp : k ≤ p) (ζ : ℝ)
    (x : ObservationPath p T) (Q₀ : SignalMatrix p k) : ojaIterate hkp ζ x Q₀ 0 = Q₀ := by rfl

theorem ojaIterate_succ {p k T : ℕ} (hkp : k ≤ p) (ζ : ℝ)
    (x : ObservationPath p T) (Q₀ : SignalMatrix p k) (t : ℕ) :
    ojaIterate hkp ζ x Q₀ (t + 1) =
      normalizeFrame hkp (ojaMultiplier ζ (streamAt x t) * ojaIterate hkp ζ x Q₀ t) := by rfl

/-- Every NPM iterate after an update has orthonormal columns. -/
theorem npmIterate_succ_isOrthonormalCols {p k T : ℕ} (hkp : k ≤ p) (B : ℕ)
    (x : ObservationPath p T) (Q₀ : SignalMatrix p k) (ℓ : ℕ) :
    (npmIterate hkp B x Q₀ (ℓ + 1)).IsOrthonormalCols :=
  normalizeFrame_isOrthonormalCols hkp _

/-- Every Oja iterate after an update has orthonormal columns. -/
theorem ojaIterate_succ_isOrthonormalCols {p k T : ℕ} (hkp : k ≤ p) (ζ : ℝ)
    (x : ObservationPath p T) (Q₀ : SignalMatrix p k) (t : ℕ) :
    (ojaIterate hkp ζ x Q₀ (t + 1)).IsOrthonormalCols :=
  normalizeFrame_isOrthonormalCols hkp _

/-- NPM is a measurable function of both its observations and its random initialization. -/
theorem measurable_npmIterate {p k T : ℕ} (hkp : k ≤ p) (B ℓ : ℕ) :
    Measurable (fun z : ObservationPath p T × SignalMatrix p k ↦
      npmIterate hkp B z.1 z.2 ℓ) := by
  induction ℓ with
  | zero => exact measurable_snd
  | succ ℓ ih =>
    simp only [npmIterate_succ]
    exact (measurable_normalizeFrame hkp).comp (TauCeti.measurable_matrix_mul.comp
      ((((continuous_npmBlock B ℓ).measurable).comp measurable_fst).prodMk ih))

/-- Oja's iteration is measurable in its observations and initialization. -/
theorem measurable_ojaIterate {p k T : ℕ} (hkp : k ≤ p) (ζ : ℝ) (t : ℕ) :
    Measurable (fun z : ObservationPath p T × SignalMatrix p k ↦
      ojaIterate hkp ζ z.1 z.2 t) := by
  induction t with
  | zero => exact measurable_snd
  | succ t ih =>
    simp only [ojaIterate_succ]
    exact (measurable_normalizeFrame hkp).comp (TauCeti.measurable_matrix_mul.comp
      (((((continuous_ojaMultiplier ζ).comp (continuous_streamAt t)).measurable).comp
        measurable_fst).prodMk ih))

/-- Oja's iterates retain full rank for every observation sequence. -/
theorem ojaIterate_fullRank {p k T : ℕ} (hkp : k ≤ p) (ζ : ℝ)
    (x : ObservationPath p T) {Q₀ : SignalMatrix p k}
    (hQ₀ : Q₀ ∈ Matrix.fullColRankMatrixSet p k) (t : ℕ) :
    ojaIterate hkp ζ x Q₀ t ∈ Matrix.fullColRankMatrixSet p k := by
  cases t with
  | zero => exact hQ₀
  | succ t =>
    exact Matrix.stiefelMatrixSet_subset_fullColRankMatrixSet p k
      (Matrix.mem_stiefelMatrixSet_iff.mpr (ojaIterate_succ_isOrthonormalCols hkp ζ x Q₀ t))

/-- At a nonnegative learning rate, every Oja normalization uses its genuine QR branch. -/
theorem ojaIterate_update_fullRank {p k T : ℕ} (hkp : k ≤ p) {ζ : ℝ} (hζ : 0 ≤ ζ)
    (x : ObservationPath p T) {Q₀ : SignalMatrix p k}
    (hQ₀ : Q₀ ∈ Matrix.fullColRankMatrixSet p k) (t : ℕ) :
    ojaMultiplier ζ (streamAt x t) * ojaIterate hkp ζ x Q₀ t ∈
      Matrix.fullColRankMatrixSet p k :=
  fullRank_mul_of_isUnit (ojaMultiplier_posDef hζ _).isUnit
    (ojaIterate_fullRank hkp ζ x hQ₀ t)

/-- Applying the same left multiplier to two bases of the same subspace gives the same range. -/
theorem range_mul_eq_of_range_eq {p k : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    {Q R : SignalMatrix p k}
    (hQR : LinearMap.range Q.toEuclideanLin = LinearMap.range R.toEuclideanLin) :
    LinearMap.range (M * Q).toEuclideanLin = LinearMap.range (M * R).toEuclideanLin := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.range_comp] at *
  rw [hQR]

/-- The implemented Oja iterate spans the actual chronological product applied to its start. -/
theorem range_ojaIterate {p k T : ℕ} (hkp : k ≤ p) {ζ : ℝ} (hζ : 0 ≤ ζ)
    (x : ObservationPath p T) {Q₀ : SignalMatrix p k}
    (hQ₀ : Q₀ ∈ Matrix.fullColRankMatrixSet p k) (t : ℕ) :
    LinearMap.range (ojaIterate hkp ζ x Q₀ t).toEuclideanLin =
      LinearMap.range (Matrix.reverseProd (fun u ↦ ojaMultiplier ζ (streamAt x u)) t *
        Q₀).toEuclideanLin := by
  induction t with
  | zero => simp only [ojaIterate_zero, Matrix.reverseProd_zero, Matrix.one_mul]
  | succ t ih =>
    rw [ojaIterate_succ, range_normalizeFrame hkp (ojaIterate_update_fullRank hkp hζ x hQ₀ t),
      Matrix.reverseProd_succ, Matrix.mul_assoc]
    exact range_mul_eq_of_range_eq _ ih

/-- On every full-rank execution, NPM spans the chronological product of its actual empirical
covariance blocks. The later deterministic analysis establishes this rank condition on its good
event. -/
theorem range_npmIterate {p k T : ℕ} (hkp : k ≤ p) (B : ℕ)
    (x : ObservationPath p T) (Q₀ : SignalMatrix p k) (L : ℕ)
    (hrank : ∀ ℓ < L, npmBlock B x ℓ * npmIterate hkp B x Q₀ ℓ ∈
      Matrix.fullColRankMatrixSet p k) :
    LinearMap.range (npmIterate hkp B x Q₀ L).toEuclideanLin =
      LinearMap.range (Matrix.reverseProd (npmBlock B x) L * Q₀).toEuclideanLin := by
  induction L with
  | zero => simp only [npmIterate_zero, Matrix.reverseProd_zero, Matrix.one_mul]
  | succ L ih =>
    rw [npmIterate_succ, range_normalizeFrame hkp (hrank L (Nat.lt_succ_self L)),
      Matrix.reverseProd_succ, Matrix.mul_assoc]
    exact range_mul_eq_of_range_eq _ (ih fun ℓ hℓ ↦ hrank ℓ (Nat.lt_trans hℓ (Nat.lt_succ_self L)))

/-- Full rank of the final unnormalized NPM product already guarantees that every earlier
normalization was well-defined. In particular the implemented output spans that product, with
no assumption about individual algorithm updates. -/
theorem range_npmIterate_of_product_fullRank {p k T : ℕ} (hkp : k ≤ p) (B : ℕ)
    (x : ObservationPath p T) (Q₀ : SignalMatrix p k) (L : ℕ)
    (hprod : Matrix.reverseProd (npmBlock B x) L * Q₀ ∈
      Matrix.fullColRankMatrixSet p k) :
    LinearMap.range (npmIterate hkp B x Q₀ L).toEuclideanLin =
      LinearMap.range (Matrix.reverseProd (npmBlock B x) L * Q₀).toEuclideanLin := by
  induction L with
  | zero => simp only [npmIterate_zero, Matrix.reverseProd_zero, Matrix.one_mul]
  | succ L ih =>
    have hterminal : (npmBlock B x L * (Matrix.reverseProd (npmBlock B x) L * Q₀)).rank = k := by
      simpa only [Matrix.reverseProd_succ, Matrix.mul_assoc] using
        Matrix.mem_fullColRankMatrixSet_iff_rank_eq.mp hprod
    have hpref : Matrix.reverseProd (npmBlock B x) L * Q₀ ∈
        Matrix.fullColRankMatrixSet p k := by
      rw [Matrix.mem_fullColRankMatrixSet_iff_rank_eq]
      have hle := Matrix.rank_mul_le_right (npmBlock B x L)
        (Matrix.reverseProd (npmBlock B x) L * Q₀)
      rw [hterminal] at hle
      exact le_antisymm (Matrix.rank_le_width _) hle
    have hstep := range_mul_eq_of_range_eq (npmBlock B x L) (ih hpref)
    have hraw : npmBlock B x L * npmIterate hkp B x Q₀ L ∈
        Matrix.fullColRankMatrixSet p k := by
      rw [Matrix.mem_fullColRankMatrixSet_iff_rank_eq,
        Matrix.rank_eq_finrank_range_toEuclideanLin, hstep,
        ← Matrix.rank_eq_finrank_range_toEuclideanLin]
      exact hterminal
    rw [npmIterate_succ, range_normalizeFrame hkp hraw,
      Matrix.reverseProd_succ, Matrix.mul_assoc]
    exact hstep

end

end

end Papers.arxiv_1902_03223
