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

public import Papers.arxiv_1902_03223.Algorithms
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import TauCeti.Probability.Distributions.MatrixNormal.Rank

import Mathlib.Tactic.FunProp
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.Matrix

/-!
# Genuine Gaussian initialization and almost-sure output rank

The source initializes an actual rectangular matrix with independent standard normal entries.
For every fixed multiplier of rank at least `k`, its product with that start has full column rank
almost surely. The statement also holds conditionally for multipliers determined by independent
observations, and therefore justifies the NPM normalization on the analysis event.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Matrix

/-- The source's raw Gaussian initialization has full column rank almost surely. -/
theorem ae_fullRank_stdGaussianMatrix {p k : ℕ} (hkp : k ≤ p) :
    ∀ᵐ Q : SignalMatrix p k ∂stdGaussianMatrix p k,
      Q ∈ Matrix.fullColRankMatrixSet p k := by
  rw [stdGaussianMatrix_def]
  filter_upwards [ae_rank_eq_min_matrixNormalMeasure_of_posDef
    (0 : SignalMatrix p k) Matrix.PosDef.one Matrix.PosDef.one] with Q hQ
  rw [Matrix.mem_fullColRankMatrixSet_iff_rank_eq]
  simpa only [Fintype.card_fin, min_eq_right hkp] using hQ

/-- Multiplying the genuine Gaussian initializer by a fixed rank-at-least-`k` matrix preserves
the `k` independent columns almost surely, even when the multiplier is singular. -/
theorem ae_fullRank_mul_stdGaussianMatrix {p k : ℕ} (P : Matrix (Fin p) (Fin p) ℝ)
    (hrank : k ≤ P.rank) :
    ∀ᵐ Q : SignalMatrix p k ∂stdGaussianMatrix p k,
      P * Q ∈ Matrix.fullColRankMatrixSet p k := by
  have hcov : (P * Pᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose P
  have hmap : (stdGaussianMatrix p k).map (fun Q ↦ P * Q) =
      matrixNormalMeasure (0 : SignalMatrix p k) (P * Pᵀ) 1 := by
    rw [stdGaussianMatrix_def]
    simpa only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.transpose_one,
      Matrix.one_mul, add_zero] using map_mul_mul_add_matrixNormalMeasure
        (0 : SignalMatrix p k) Matrix.PosSemidef.one Matrix.PosSemidef.one
        P (1 : Matrix (Fin k) (Fin k) ℝ) 0
  have hraw := ae_rank_eq_min_matrixNormalMeasure_right_one (n := Fin k) hcov
  rw [Matrix.rank_self_mul_transpose, Fintype.card_fin, min_eq_right hrank, ← hmap] at hraw
  have hae : ∀ᵐ Q : SignalMatrix p k ∂stdGaussianMatrix p k, (P * Q).rank = k :=
    (ae_map_iff (by fun_prop) (Matrix.measurableSet_setOfPred_rank_eq k)).mp hraw
  exact hae.mono fun _ hQ ↦ Matrix.mem_fullColRankMatrixSet_iff_rank_eq.mpr hQ

/-- Independent Gaussian initialization jointly with the paper's actual observation law. -/
def initializedObservationLaw {p k T : ℕ} {δ Γ μ κ : ℝ}
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ) :
    Measure (ObservationPath p T × SignalMatrix p k) :=
  (θ.law σ).prod (stdGaussianMatrix p k)

theorem initializedObservationLaw_def {p k T : ℕ} {δ Γ μ κ : ℝ}
    (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ) :
    initializedObservationLaw θ σ = (θ.law σ).prod (stdGaussianMatrix p k) := by rfl

instance {p k T : ℕ} {δ Γ μ κ : ℝ} (θ : PCAParameter p k T δ Γ μ κ) (σ : ℝ) :
    IsProbabilityMeasure (initializedObservationLaw θ σ) := by
  unfold initializedObservationLaw
  infer_instance

/-- Conditional full rank for a multiplier chosen from data independently of initialization. -/
theorem ae_fullRank_mul_independentGaussian {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {p k : ℕ}
    {P : Ω → Matrix (Fin p) (Fin p) ℝ} (hP : Measurable P) :
    ∀ᵐ z : Ω × SignalMatrix p k ∂ν.prod (stdGaussianMatrix p k),
      k ≤ (P z.1).rank → P z.1 * z.2 ∈ Matrix.fullColRankMatrixSet p k := by
  have hm : Measurable (fun z : Ω × SignalMatrix p k ↦ P z.1 * z.2) :=
    TauCeti.measurable_matrix_mul.comp ((hP.comp measurable_fst).prodMk measurable_snd)
  have hset : MeasurableSet {z : Ω × SignalMatrix p k |
      k ≤ (P z.1).rank → (P z.1 * z.2).rank = k} := by
    have hless : MeasurableSet {z : Ω × SignalMatrix p k | (P z.1).rank < k} := by
      cases k with
      | zero => simp
      | succ k =>
        simpa only [Nat.lt_succ_iff, Set.preimage_ofPred_eq, Function.comp_apply] using
          (Matrix.measurableSet_setOfPred_rank_le k).preimage (hP.comp measurable_fst)
    have heq := (Matrix.measurableSet_setOfPred_rank_eq k).preimage hm
    simpa only [Set.preimage_ofPred_eq, ← Set.ofPred_or, imp_iff_not_or, not_le] using
      hless.union heq
  have hae : ∀ᵐ z : Ω × SignalMatrix p k ∂ν.prod (stdGaussianMatrix p k),
      k ≤ (P z.1).rank → (P z.1 * z.2).rank = k := by
    rw [Measure.ae_prod_iff_ae_ae hset]
    exact Filter.Eventually.of_forall fun ω ↦ by
      by_cases hω : k ≤ (P ω).rank
      · exact (ae_fullRank_mul_stdGaussianMatrix (P ω) hω).mono fun _ h ↦
          fun _ ↦ Matrix.mem_fullColRankMatrixSet_iff_rank_eq.mp h
      · exact Filter.Eventually.of_forall fun _ h ↦ (hω h).elim
  exact hae.mono fun _ hz hrank ↦ Matrix.mem_fullColRankMatrixSet_iff_rank_eq.mpr (hz hrank)

end

end

end Papers.arxiv_1902_03223
