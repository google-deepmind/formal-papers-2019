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
public import Papers.arxiv_1902_03223.NPMGeometry
import Papers.arxiv_1902_03223.IsotropicSignal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A nondegenerate joint witness for the drifting power method

The actual rank-one signal in dimension three, positive observation noise, zero
perturbations, and a stationary eigenframe jointly satisfy Theorem 20. The raw
initializer has the genuine Gaussian matrix law. After 21 blocks the theorem
gives a strictly nontrivial probability bound for projector error above one half.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory TauCeti.Probability
open scoped Matrix ENNReal

/-- The explicit amplification regime reaches error threshold one half after 21 blocks. -/
private theorem driftingPowerWitness_threshold :
    (1 / 4 : ℝ) + 6 * Real.exp 1 *
      (amplificationGain 1 1 (1 / 16) (1 / 4) (1 / 20))⁻¹ ^ 21 * 2 * Real.sqrt 3 <
      1 / 2 := by
  let β := amplificationGain 1 1 (1 / 16) (1 / 4) (1 / 20)
  have hβ : 0 < β := by
    have hb := amplificationGain_gt_ten_sevenths amplificationRegime_witness
    dsimp [β]
    linarith
  have hβinv : β⁻¹ ≤ (7 / 10 : ℝ) :=
    (amplificationGain_inv_lt amplificationRegime_witness).le
  have hroot : Real.sqrt 3 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  calc
    _ ≤ 1 / 4 + 6 * 3 * (7 / 10 : ℝ) ^ 21 * 2 * 2 := by
      gcongr
      · exact Real.exp_one_lt_three.le
    _ < _ := by norm_num

/-- The actual Gaussian tail estimate for dimension three is strictly below one. -/
private theorem driftingPowerWitness_failure_lt_one :
    (2 : ℝ)⁻¹ + Real.exp (-(3 : ℝ) / 2) < 1 := by
  have hexp : (2 : ℝ) < Real.exp (3 / 2) := by
    linarith [Real.add_one_le_exp (3 / 2)]
  have hinv : (Real.exp (3 / 2))⁻¹ < (2 : ℝ)⁻¹ :=
    (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr hexp
  rw [show -(3 : ℝ) / 2 = -(3 / 2) by ring, Real.exp_neg]
  norm_num at hinv ⊢
  linarith

/-- All standing scalar and matrix hypotheses of Theorem 20 hold simultaneously
for a positive-definite covariance and the actual Gaussian initialization. The
failure estimate is strictly below one for a nontrivial error threshold. -/
theorem drifting_power_method_joint_witness :
    ∃ (A : SignalMatrix 3 1) (Q : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ),
      A.IsOrthonormalCols ∧ (observationCovariance A 1).PosDef ∧
      AmplificationRegime 1 1 (1 / 16) (1 / 4) (1 / 20) ∧
      Matrix.IsAbsSortedEigendecomp (observationCovariance A 1) Q d ∧
      2 ≤ (observationCovariance A 1).singularValue 0 ∧
      (observationCovariance A 1).singularValue 1 = 1 ∧
      Matrix.spectralNorm ((Matrix.complCols 1 (by decide) Q)ᵀ *
        Matrix.topCols 1 (by decide) Q) ≤ 1 / 20 ∧
      (stdGaussianMatrix 3 1).real {G |
        (1 / 2 : ℝ) < Matrix.spectralNorm
          (Matrix.topCols 1 (by decide) Q * (Matrix.topCols 1 (by decide) Q)ᵀ -
            normalizeFrame (by decide)
                (Matrix.reverseProd (fun _ ↦ observationCovariance A 1) 21 * G) *
              (normalizeFrame (by decide)
                (Matrix.reverseProd (fun _ ↦ observationCovariance A 1) 21 * G))ᵀ)} < 1 := by
  let A : SignalMatrix 3 1 := coordinateFrame (Fin.castLEEmb (by decide))
  have hA : A.IsOrthonormalCols := coordinateFrame_isOrthonormalCols _
  have hstrength : (1 : ℝ) ≤ (signalCovariance A).singularValue (1 - 1) := by
    have hs := isotropic_signalCovariance_singularValue hA (by norm_num : (0 : ℝ) ≤ 1)
      (i := 0) (by decide)
    simpa using hs.ge
  obtain ⟨Q, d, hQ, hsignal, hnoise, _⟩ :=
    exists_observation_eigendecomp (by decide) (by decide) (by norm_num : (0 : ℝ) < 1)
      A hstrength 1
  have hsignal' : (2 : ℝ) ≤ (observationCovariance A 1).singularValue 0 := by
    norm_num at hsignal
    exact hsignal
  have hnoise' : (observationCovariance A 1).singularValue 1 = 1 := by simpa using hnoise
  have hdrift : Matrix.spectralNorm ((Matrix.complCols 1 (by decide) Q)ᵀ *
      Matrix.topCols 1 (by decide) Q) ≤ (1 / 20 : ℝ) := by
    rw [Matrix.complCols_transpose_mul_topCols 1 (by decide) hQ.mem_orthogonalGroup,
      Matrix.spectralNorm_zero]
    norm_num
  refine ⟨A, Q, d, hA, observationCovariance_posDef A (by norm_num),
    amplificationRegime_witness, hQ, hsignal', hnoise', hdrift, ?_⟩
  have hprob := drifting_power_method (by decide : 0 < 1) (by decide : 1 < 3)
    (fun _ ↦ observationCovariance A 1) (fun _ ↦ Q) (fun _ ↦ 0) (fun _ ↦ d)
    amplificationRegime_witness 20 (fun _ _ ↦ hQ) (fun _ _ ↦ by norm_num; exact hsignal')
    (fun _ _ ↦ by simpa using hnoise')
    (fun _ _ ↦ by rw [Matrix.spectralNorm_zero]; norm_num) (fun _ _ ↦ hdrift)
    (by norm_num : (0 : ℝ) < 2)
  simp only [add_zero, Nat.cast_ofNat, Nat.cast_one, mul_one] at hprob
  apply lt_of_le_of_lt _ driftingPowerWitness_failure_lt_one
  apply le_trans _ hprob
  exact measureReal_mono (fun G hG ↦ driftingPowerWitness_threshold.trans hG)

end

end

end Papers.arxiv_1902_03223
