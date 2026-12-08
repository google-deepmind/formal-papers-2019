/-
Copyright (c) 2026 Minchan Jeong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1902_03223.CovarianceMoments
public import Papers.arxiv_1902_03223.MatrixBernsteinBound

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bienstock, Minchan Jeong, Apurv
   Shukla, Se-Young Yun, "Robust Streaming PCA", arXiv:1902.03223 (v4),
   https://arxiv.org/abs/1902.03223. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Covariance concentration from the actual vector distribution

This specializes unbounded matrix Bernstein using derived moments of covariance-adaptively
sub-Gaussian observations. The trace and largest covariance eigenvalue remain distinct.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix MatrixOrder Matrix.Norms.L2Operator

/-- Independent centered sub-Gaussian observations obey a covariance Bernstein bound. The
matrix variance and maximum-norm Orlicz hypotheses are proved from vector-level assumptions. -/
theorem exists_covariance_average_concentration :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {p B : ℕ} (X : Fin B → Ω → Observation p) {K R S : ℝ},
        0 < B → 0 ≤ R → 0 ≤ S → iIndepFun X μ →
        (∀ i, AEMeasurable (X i) μ) → (∀ i, IsSubgaussianCovVec (X i) μ K) →
        (∀ i, (TauCeti.covMatrix (μ.map (X i))).trace ≤ R) →
        (∀ i, ‖TauCeti.covMatrix (μ.map (X i))‖ ≤ S) →
        ∀ t : ℝ, 0 < t →
          1 - Real.exp (-t) ≤ μ.real {ω |
            ‖(B : ℝ)⁻¹ • ∑ i : Fin B,
              (observationOuter (X i ω) - TauCeti.covMatrix (μ.map (X i)))‖ ≤
            C * (Real.sqrt (2 * K ^ 4 * R * S * (t + Real.log (max 2 (p : ℝ))) / B) +
              (D * (K ^ 2 * R + S / Real.log 2) * Real.log ((max B 2 : ℕ) : ℝ)) *
                (t + Real.log (max 2 (p : ℝ))) / B)} := by
  obtain ⟨C, hC, hbern⟩ := exists_matrix_bernstein_average
  obtain ⟨D, hD, hmax⟩ := exists_max_norm_orlicz_bound
  refine ⟨C, D, hC, hD, fun {Ω} _ {μ} _ {p B} X {K R S} hB hR hS hind hXm
    hX htrace hnorm t ht ↦ ?_⟩
  let Y (i : Fin B) (ω : Ω) : Matrix (Fin p) (Fin p) ℝ :=
    observationOuter (X i ω) - TauCeti.covMatrix (μ.map (X i))
  let V : Matrix (Fin p) (Fin p) ℝ := ∑ i : Fin B, ∫ ω, (Y i ω) ^ 2 ∂μ
  let v : ℝ := 2 * K ^ 4 * R * S
  let M : ℝ := D * (K ^ 2 * R + S / Real.log 2) * Real.log ((max B 2 : ℕ) : ℝ)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogB : 0 ≤ Real.log ((max B 2 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ max B 2 by omega))
  have hv : 0 ≤ v := by dsimp only [v]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hYm (i : Fin B) : AEMeasurable (Y i) μ :=
    ((continuous_observationOuter p).measurable.comp_aemeasurable (hXm i)).sub_const _
  have hYsm (i : Fin B) : AEStronglyMeasurable (Y i) μ :=
    ((continuous_observationOuter p).comp_aestronglyMeasurable
      (hX i).2.1.aestronglyMeasurable).sub aestronglyMeasurable_const
  have hYsymm (i : Fin B) (ω : Ω) : (Y i ω).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp ((observationOuter_posSemidef (X i ω)).isHermitian.sub
      (TauCeti.isHermitian_covMatrix (μ.map (X i))))
  have hYmean (i : Fin B) : (∫ ω, Y i ω ∂μ) = 0 := by
    dsimp only [Y]
    rw [integral_sub (integrable_observationOuter (hX i).2.1) (integrable_const _),
      integral_observationOuter (hX i).2.1 (hX i).2.2.1, integral_const, probReal_univ,
      one_smul, sub_self]
  have hYind : iIndepFun Y μ := hind.comp
    (fun i z ↦ observationOuter z - TauCeti.covMatrix (μ.map (X i)))
    (fun _ ↦ (continuous_observationOuter p).measurable.sub_const _)
  have hV : V.PosSemidef := by
    apply Matrix.posSemidef_sum Finset.univ
    intro i _
    apply Matrix.PosSemidef.integral (ae_of_all μ fun ω ↦ ?_)
    simpa only [sq, Matrix.conjTranspose_eq_transpose_of_trivial, (hYsymm i ω).eq] using
      Matrix.posSemidef_conjTranspose_mul_self (Y i ω)
  have hvar_i (i : Fin B) : ‖∫ ω, (Y i ω) ^ 2 ∂μ‖ ≤ v := by
    exact (norm_integral_centered_observationOuter_sq_le (hX i)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (htrace i) (by positivity)) (hnorm i)
        (norm_nonneg _) (by positivity))
  have hvar : ‖V‖ ≤ (B : ℝ) * v := by
    calc
      ‖V‖ ≤ ∑ i : Fin B, ‖∫ ω, (Y i ω) ^ 2 ∂μ‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin B, v := Finset.sum_le_sum fun i _ ↦ hvar_i i
      _ = (B : ℝ) * v := by simp
  have hpsi (i : Fin B) :
      MemOrliczPsi 1 (fun ω ↦ ‖Y i ω‖) μ ∧
        psiOrliczNorm 1 (fun ω ↦ ‖Y i ω‖) μ ≤ K ^ 2 * R + S / Real.log 2 := by
    obtain ⟨hmem, hbound⟩ := centered_observationOuter_orlicz_bound (hX i)
    exact ⟨hmem, hbound.trans (add_le_add
      (mul_le_mul_of_nonneg_left (htrace i) (sq_nonneg _))
      (div_le_div_of_nonneg_right (hnorm i) hlog2.le))⟩
  obtain ⟨hmaxmem, hmaxnorm⟩ := hmax Y hB (by positivity : 0 ≤ K ^ 2 * R + S / Real.log 2)
    hYsm (fun i ↦ (hpsi i).1) (fun i ↦ (hpsi i).2)
  have hp := hbern Y V hB hYind hYm (fun i ↦ ae_of_all μ (hYsymm i)) hYmean hV le_rfl
    hvar hM hmaxmem hmaxnorm t ht
  have hdim : V.intrinsicDim ≤ (p : ℝ) := by simpa using hV.intrinsicDim_le_card
  have hlog : Real.log (max 2 V.intrinsicDim) ≤ Real.log (max 2 (p : ℝ)) :=
    Real.log_le_log (by linarith [le_max_left (2 : ℝ) V.intrinsicDim])
      (max_le_max_left 2 hdim)
  refine hp.trans (measureReal_mono fun ω hω ↦ ?_)
  change ‖(B : ℝ)⁻¹ • ∑ i : Fin B, Y i ω‖ ≤ _ at hω ⊢
  apply hω.trans
  dsimp only [v, M] at hv hM ⊢
  gcongr

end

end

end Papers.arxiv_1902_03223
