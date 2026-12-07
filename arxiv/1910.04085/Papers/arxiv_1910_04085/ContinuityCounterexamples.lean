module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guillaume Staerman, Pavlo Mozharovskyi, and Stephan Clémençon, "The Area of the Convex Hull of
Sampled Curves: a Robust Functional Statistical Depth Measure", arXiv:1910.04085 (v1, 2019),
https://arxiv.org/abs/1910.04085v2. Original paper copyright (c) 2019 Guillaume Staerman, Pavlo
Mozharovskyi, and Stephan Clémençon, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_1910_04085.Counterexamples

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Monotonicity, Degeneracy, and Measure-Continuity Counterexamples for ACH Depth

This module establishes the remaining negative results in Proposition 3.1 of
Staerman, Mozharovskyi, and Clémençon (`arXiv:1910.04085v2`) together with the boundary
counterexamples documenting why `J = 1` fails non-degeneracy and why atomic distributions fail
Lévy-Prokhorov continuity in `P`:

- **Failure of monotonic decrease from the deepest curve (Proposition 3.1,
  Appendix A.5.2, `Robust_FSD_arxiv.tex:227,556-573`)**:
  `Papers.arxiv_1910_04085.not_isDecreasingFromDeepestDepth_achDepth`,
  `Papers.arxiv_1910_04085.not_isDecreasingFromDeepestDepth_avgAchDepth`,
  `Papers.arxiv_1910_04085.not_isDecreasingFromDeepestDepth_achDepth_two`, and
  `Papers.arxiv_1910_04085.not_isDecreasingFromDeepestDepth_avgAchDepth_two`.
- **Degeneracy at degree `J = 1` (Proposition 3.1, Section 2.2,
  `Robust_FSD_arxiv.tex:151,227`)**:
  `Papers.arxiv_1910_04085.not_isNonDegenerateDepth_achDepth_one` and
  `Papers.arxiv_1910_04085.not_isNonDegenerateDepth_avgAchDepth_one`.
- **Discontinuity in `P` at atomic distributions (Proposition 3.1, Section 2.2,
  Appendix A.2, `Robust_FSD_arxiv.tex:162-163,227,475-490`)**:
  `Papers.arxiv_1910_04085.not_isContinuousAtMeasureDepth_achDepth_dirac_zero` and
  `Papers.arxiv_1910_04085.not_isContinuousAtMeasureDepth_avgAchDepth_dirac_zero`.
- **Failure of uniform continuity in `P` across non-atomic measures (Proposition 3.1,
  Section 2.2, Appendix A.2, `Robust_FSD_arxiv.tex:162-163,227,475-490`)**:
  `Papers.arxiv_1910_04085.not_isUniformlyContinuousOnMeasuresDepth_achDepth_nonatomic` and
  `Papers.arxiv_1910_04085.not_isUniformlyContinuousOnMeasuresDepth_avgAchDepth_nonatomic`.

## Source correspondence

Source: `Robust_FSD_arxiv.tex` (`arXiv:1910.04085v2`).

- Proposition 3.1, Section 2.2, Appendix A.2, and Appendix A.5.2
  (`Decreasing w.r.t. the deepest point`, `Robust_FSD_arxiv.tex:151,162-163,227,475-490,556-573`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open Filter Finset MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_1910_04085

/-! ### Failure of Monotonic Decrease from the Deepest Curve (Appendix A.5.2) -/

private noncomputable def decBaseCurves : Fin 3 → Curve :=
  ![0, ContinuousMap.const (Set.Icc (0 : ℝ) 1) 1, ContinuousMap.const (Set.Icc (0 : ℝ) 1) (-1)]

private noncomputable def decSampleProb : ProbabilityMeasure Curve :=
  mapProb (uniformFinProb (by decide : 1 ≤ 3)) decBaseCurves
    (measurable_of_finite decBaseCurves)

private noncomputable def decMidCurve : Curve :=
  ContinuousMap.const (Set.Icc (0 : ℝ) 1) (3 / 2)

private noncomputable def decFarCurve : Curve where
  toFun t := 2 - |4 * (t : ℝ) - 2|
  continuous_toFun :=
    continuous_const.sub ((continuous_const.mul continuous_subtype_val).sub continuous_const).abs

@[simp]
private lemma decFarCurve_apply (t : Set.Icc (0 : ℝ) 1) :
    decFarCurve t = 2 - |4 * (t : ℝ) - 2| :=
  rfl

private lemma decFarCurve_mem_Icc (t : Set.Icc (0 : ℝ) 1) :
    0 ≤ decFarCurve t ∧ decFarCurve t ≤ 2 := by
  have habs : |4 * (t : ℝ) - 2| ≤ 2 := abs_le.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  simp only [decFarCurve_apply]
  exact ⟨by linarith, by linarith [abs_nonneg (4 * (t : ℝ) - 2)]⟩

private lemma decFarCurve_le_tent (b : ℝ) (hb : 0 ≤ b) (t : Set.Icc (0 : ℝ) 1) :
    decFarCurve t ≤ b + (2 - b) * (1 - |2 * (t : ℝ) - 1|) := by
  have habs : |4 * (t : ℝ) - 2| = 2 * |2 * (t : ℝ) - 1| := by
    rw [show (4 * (t : ℝ) - 2 : ℝ) = 2 * (2 * (t : ℝ) - 1) by ring, abs_mul,
      abs_of_pos zero_lt_two]
  have hmul : 0 ≤ b * |2 * (t : ℝ) - 1| := mul_nonneg hb (abs_nonneg _)
  simp only [decFarCurve_apply, habs]
  linarith

private lemma dist_curve_coe_le (f g : Curve) (t : Set.Icc (0 : ℝ) 1) :
    |f t - g t| ≤ dist f g := by
  rw [dist_eq_norm, ← ContinuousMap.sub_apply]
  exact ContinuousMap.norm_coe_le_norm (f - g) t

private lemma dist_decMid_zero : dist decMidCurve 0 = 3 / 2 := by
  refine le_antisymm ?_ ?_
  · rw [ContinuousMap.dist_le (by norm_num)]
    intro t
    rw [Real.dist_eq, decMidCurve, ContinuousMap.const_apply, ContinuousMap.zero_apply, sub_zero]
    norm_num
  · let tZero : Set.Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
    have h := dist_curve_coe_le decMidCurve 0 tZero
    simp only [decMidCurve, ContinuousMap.const_apply, ContinuousMap.zero_apply, sub_zero] at h
    exact (le_abs_self (3 / 2 : ℝ)).trans h

private lemma dist_decMid_decFar : dist decMidCurve decFarCurve = 3 / 2 := by
  refine le_antisymm ?_ ?_
  · rw [ContinuousMap.dist_le (by norm_num)]
    intro t
    obtain ⟨h0, h2⟩ := decFarCurve_mem_Icc t
    rw [Real.dist_eq, abs_le]
    simp only [decMidCurve, ContinuousMap.const_apply]
    exact ⟨by linarith, by linarith⟩
  · let tZero : Set.Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
    have h := dist_curve_coe_le decMidCurve decFarCurve tZero
    simp only [decMidCurve, ContinuousMap.const_apply, decFarCurve_apply, tZero] at h
    norm_num at h
    exact h

private lemma dist_decFar_zero : dist decFarCurve 0 = 2 := by
  refine le_antisymm ?_ ?_
  · rw [ContinuousMap.dist_le (by norm_num)]
    intro t
    obtain ⟨h0, h2⟩ := decFarCurve_mem_Icc t
    rw [Real.dist_eq, ContinuousMap.zero_apply, sub_zero, abs_of_nonneg h0]
    exact h2
  · let tHalf : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
    have h := dist_curve_coe_le decFarCurve 0 tHalf
    simp only [decFarCurve_apply, ContinuousMap.zero_apply, sub_zero, tHalf] at h
    norm_num at h
    exact h

private lemma achKernel_decBase_single (w : Curve) (i : Fin 3) :
    achKernel 1 w (fun _ : Fin 1 ↦ decBaseCurves i) = 0 := by
  rw [achKernel_def, dite_eq_left (le_refl 1)]
  fin_cases i
  · rw [volumeReal_hullGraphBody_const_eq (le_refl 1) _ 0 (fun _ _ ↦ rfl)]
    norm_num
  · rw [volumeReal_hullGraphBody_const_eq (le_refl 1) _ 1 (fun _ _ ↦ rfl)]
    norm_num
  · rw [volumeReal_hullGraphBody_const_eq (le_refl 1) _ (-1) (fun _ _ ↦ rfl)]
    norm_num

private lemma achDepth_decSampleProb_one (w : Curve) :
    achDepth 1 w decSampleProb = 0 := by
  rw [decSampleProb, achDepth_uniformFinProb_one, Fin.sum_univ_three]
  simp [achKernel_decBase_single]

private lemma achDepth_decSampleProb_two_le (w : Curve) :
    achDepth 2 w decSampleProb ≤ 2 / 3 := by
  rw [decSampleProb, achDepth_uniformFinProb_two]
  simp only [Fin.sum_univ_three, achKernel_two_diag, achKernel_decBase_single]
  have h01 : achKernel 2 w ![decBaseCurves 0, decBaseCurves 1] ≤ 1 := achKernel_le_one 2 w _
  have h02 : achKernel 2 w ![decBaseCurves 0, decBaseCurves 2] ≤ 1 := achKernel_le_one 2 w _
  have h10 : achKernel 2 w ![decBaseCurves 1, decBaseCurves 0] ≤ 1 := achKernel_le_one 2 w _
  have h12 : achKernel 2 w ![decBaseCurves 1, decBaseCurves 2] ≤ 1 := achKernel_le_one 2 w _
  have h20 : achKernel 2 w ![decBaseCurves 2, decBaseCurves 0] ≤ 1 := achKernel_le_one 2 w _
  have h21 : achKernel 2 w ![decBaseCurves 2, decBaseCurves 1] ≤ 1 := achKernel_le_one 2 w _
  linarith

private lemma volumeReal_decPair_01 :
    volume.real (hullGraphBody (by decide : 1 ≤ 2) ![decBaseCurves 0, decBaseCurves 1] :
      Set (EuclideanSpace ℝ (Fin 2))) = 1 := by
  have h := volumeReal_hullGraphBody_rect_eq (by decide : 1 ≤ 2)
    ![decBaseCurves 0, decBaseCurves 1] 0 1 zero_le_one
    (fun k _ ↦ by fin_cases k <;> simp [decBaseCurves])
    (fun k _ ↦ by fin_cases k <;> simp [decBaseCurves])
    (planePt_mem_convexHull_hullGraphSet _ 0 0 rfl (by simp [decBaseCurves]))
    (planePt_mem_convexHull_hullGraphSet _ 0 1 rfl (by simp [decBaseCurves]))
    (planePt_mem_convexHull_hullGraphSet _ 1 0 rfl (by simp [decBaseCurves]))
    (planePt_mem_convexHull_hullGraphSet _ 1 1 rfl (by simp [decBaseCurves]))
  linarith

private lemma volumeReal_decPair_02 :
    volume.real (hullGraphBody (by decide : 1 ≤ 2) ![decBaseCurves 0, decBaseCurves 2] :
      Set (EuclideanSpace ℝ (Fin 2))) = 1 := by
  have h := volumeReal_hullGraphBody_rect_eq (by decide : 1 ≤ 2)
    ![decBaseCurves 0, decBaseCurves 2] (-1) 0 (by norm_num)
    (fun k _ ↦ by fin_cases k <;> simp [decBaseCurves])
    (fun k _ ↦ by fin_cases k <;> simp [decBaseCurves])
    (planePt_mem_convexHull_hullGraphSet _ 1 0 rfl (by simp [decBaseCurves]))
    (planePt_mem_convexHull_hullGraphSet _ 1 1 rfl (by simp [decBaseCurves]))
    (planePt_mem_convexHull_hullGraphSet _ 0 0 rfl (by simp [decBaseCurves]))
    (planePt_mem_convexHull_hullGraphSet _ 0 1 rfl (by simp [decBaseCurves]))
  linarith

private lemma volumeReal_decPair_12 :
    volume.real (hullGraphBody (by decide : 1 ≤ 2) ![decBaseCurves 1, decBaseCurves 2] :
      Set (EuclideanSpace ℝ (Fin 2))) = 2 := by
  have h := volumeReal_hullGraphBody_rect_eq (by decide : 1 ≤ 2)
    ![decBaseCurves 1, decBaseCurves 2] (-1) 1 (by norm_num)
    (fun k _ ↦ by fin_cases k <;> simp [decBaseCurves])
    (fun k _ ↦ by fin_cases k <;> simp [decBaseCurves])
    (planePt_mem_convexHull_hullGraphSet _ 1 0 rfl (by simp [decBaseCurves]))
    (planePt_mem_convexHull_hullGraphSet _ 1 1 rfl (by simp [decBaseCurves]))
    (planePt_mem_convexHull_hullGraphSet _ 0 0 rfl (by simp [decBaseCurves]))
    (planePt_mem_convexHull_hullGraphSet _ 0 1 rfl (by simp [decBaseCurves]))
  linarith

private lemma achKernel_decPair_zero_01 :
    achKernel 2 0 ![decBaseCurves 0, decBaseCurves 1] = 1 := by
  rw [achKernel_def, dite_eq_left (by decide : 1 ≤ 2), volumeReal_decPair_01]
  have hden := volumeReal_hullGraphBody_rect_eq (by decide : 1 ≤ 3)
    (appendCurve ![decBaseCurves 0, decBaseCurves 1] 0) 0 1 zero_le_one
    (fun k _ ↦ by fin_cases k <;> simp [appendCurve_def, decBaseCurves])
    (fun k _ ↦ by fin_cases k <;> simp [appendCurve_def, decBaseCurves])
    (planePt_mem_convexHull_hullGraphSet _ 0 0 rfl (by simp [appendCurve_def, decBaseCurves]))
    (planePt_mem_convexHull_hullGraphSet _ 0 1 rfl (by simp [appendCurve_def, decBaseCurves]))
    (planePt_mem_convexHull_hullGraphSet _ 1 0 rfl (by simp [appendCurve_def, decBaseCurves]))
    (planePt_mem_convexHull_hullGraphSet _ 1 1 rfl (by simp [appendCurve_def, decBaseCurves]))
  rw [hden]
  norm_num

private lemma achKernel_decPair_zero_02 :
    achKernel 2 0 ![decBaseCurves 0, decBaseCurves 2] = 1 := by
  rw [achKernel_def, dite_eq_left (by decide : 1 ≤ 2), volumeReal_decPair_02]
  have hden := volumeReal_hullGraphBody_rect_eq (by decide : 1 ≤ 3)
    (appendCurve ![decBaseCurves 0, decBaseCurves 2] 0) (-1) 0 (by norm_num)
    (fun k _ ↦ by fin_cases k <;> simp [appendCurve_def, decBaseCurves])
    (fun k _ ↦ by fin_cases k <;> simp [appendCurve_def, decBaseCurves])
    (planePt_mem_convexHull_hullGraphSet _ 1 0 rfl (by simp [appendCurve_def, decBaseCurves]))
    (planePt_mem_convexHull_hullGraphSet _ 1 1 rfl (by simp [appendCurve_def, decBaseCurves]))
    (planePt_mem_convexHull_hullGraphSet _ 0 0 rfl (by simp [appendCurve_def, decBaseCurves]))
    (planePt_mem_convexHull_hullGraphSet _ 0 1 rfl (by simp [appendCurve_def, decBaseCurves]))
  rw [hden]
  norm_num

private lemma achKernel_decPair_zero_12 :
    achKernel 2 0 ![decBaseCurves 1, decBaseCurves 2] = 1 := by
  rw [achKernel_def, dite_eq_left (by decide : 1 ≤ 2), volumeReal_decPair_12]
  have hden := volumeReal_hullGraphBody_rect_eq (by decide : 1 ≤ 3)
    (appendCurve ![decBaseCurves 1, decBaseCurves 2] 0) (-1) 1 (by norm_num)
    (fun k _ ↦ by fin_cases k <;> simp [appendCurve_def, decBaseCurves])
    (fun k _ ↦ by fin_cases k <;> simp [appendCurve_def, decBaseCurves])
    (planePt_mem_convexHull_hullGraphSet _ 1 0 rfl (by simp [appendCurve_def, decBaseCurves]))
    (planePt_mem_convexHull_hullGraphSet _ 1 1 rfl (by simp [appendCurve_def, decBaseCurves]))
    (planePt_mem_convexHull_hullGraphSet _ 0 0 rfl (by simp [appendCurve_def, decBaseCurves]))
    (planePt_mem_convexHull_hullGraphSet _ 0 1 rfl (by simp [appendCurve_def, decBaseCurves]))
  rw [hden]
  norm_num

private lemma achDepth_decSampleProb_eq (w : Curve) :
    achDepth 2 w decSampleProb =
      (2 * (achKernel 2 w ![decBaseCurves 0, decBaseCurves 1] +
        achKernel 2 w ![decBaseCurves 0, decBaseCurves 2] +
        achKernel 2 w ![decBaseCurves 1, decBaseCurves 2])) / 9 := by
  rw [decSampleProb, achDepth_uniformFinProb_two]
  simp only [Fin.sum_univ_three, achKernel_two_diag, achKernel_decBase_single]
  rw [achKernel_two_swap _ (decBaseCurves 0) (decBaseCurves 1),
    achKernel_two_swap _ (decBaseCurves 0) (decBaseCurves 2),
    achKernel_two_swap _ (decBaseCurves 1) (decBaseCurves 2)]
  ring

private lemma achDepth_decSampleProb_zero_two :
    achDepth 2 0 decSampleProb = 2 / 3 := by
  rw [achDepth_decSampleProb_eq, achKernel_decPair_zero_01, achKernel_decPair_zero_02,
    achKernel_decPair_zero_12]
  norm_num

private lemma achKernel_decPair_mid_01 :
    achKernel 2 decMidCurve ![decBaseCurves 0, decBaseCurves 1] = 2 / 3 := by
  rw [achKernel_def, dite_eq_left (by decide : 1 ≤ 2), volumeReal_decPair_01]
  have hden := volumeReal_hullGraphBody_rect_eq (by decide : 1 ≤ 3)
    (appendCurve ![decBaseCurves 0, decBaseCurves 1] decMidCurve) 0 (3 / 2) (by norm_num)
    (fun k _ ↦ by
      fin_cases k
      · simp [appendCurve_def, decBaseCurves]
      · simp [appendCurve_def, decBaseCurves]
      · simp [appendCurve_def, decMidCurve]; norm_num)
    (fun k _ ↦ by
      fin_cases k
      · simp [appendCurve_def, decBaseCurves]; norm_num
      · simp [appendCurve_def, decBaseCurves]; norm_num
      · simp [appendCurve_def, decMidCurve])
    (planePt_mem_convexHull_hullGraphSet _ 0 0 rfl (by simp [appendCurve_def, decBaseCurves]))
    (planePt_mem_convexHull_hullGraphSet _ 0 1 rfl (by simp [appendCurve_def, decBaseCurves]))
    (planePt_mem_convexHull_hullGraphSet _ 2 0 rfl (by simp [appendCurve_def, decMidCurve]))
    (planePt_mem_convexHull_hullGraphSet _ 2 1 rfl (by simp [appendCurve_def, decMidCurve]))
  rw [hden]
  norm_num

private lemma achKernel_decPair_mid_02 :
    achKernel 2 decMidCurve ![decBaseCurves 0, decBaseCurves 2] = 2 / 5 := by
  rw [achKernel_def, dite_eq_left (by decide : 1 ≤ 2), volumeReal_decPair_02]
  have hden := volumeReal_hullGraphBody_rect_eq (by decide : 1 ≤ 3)
    (appendCurve ![decBaseCurves 0, decBaseCurves 2] decMidCurve) (-1) (3 / 2) (by norm_num)
    (fun k _ ↦ by
      fin_cases k
      · simp [appendCurve_def, decBaseCurves]
      · simp [appendCurve_def, decBaseCurves]
      · simp [appendCurve_def, decMidCurve]; norm_num)
    (fun k _ ↦ by
      fin_cases k
      · simp [appendCurve_def, decBaseCurves]; norm_num
      · simp [appendCurve_def, decBaseCurves]; norm_num
      · simp [appendCurve_def, decMidCurve])
    (planePt_mem_convexHull_hullGraphSet _ 1 0 rfl (by simp [appendCurve_def, decBaseCurves]))
    (planePt_mem_convexHull_hullGraphSet _ 1 1 rfl (by simp [appendCurve_def, decBaseCurves]))
    (planePt_mem_convexHull_hullGraphSet _ 2 0 rfl (by simp [appendCurve_def, decMidCurve]))
    (planePt_mem_convexHull_hullGraphSet _ 2 1 rfl (by simp [appendCurve_def, decMidCurve]))
  rw [hden]
  norm_num

private lemma achKernel_decPair_mid_12 :
    achKernel 2 decMidCurve ![decBaseCurves 1, decBaseCurves 2] = 4 / 5 := by
  rw [achKernel_def, dite_eq_left (by decide : 1 ≤ 2), volumeReal_decPair_12]
  have hden := volumeReal_hullGraphBody_rect_eq (by decide : 1 ≤ 3)
    (appendCurve ![decBaseCurves 1, decBaseCurves 2] decMidCurve) (-1) (3 / 2) (by norm_num)
    (fun k _ ↦ by
      fin_cases k
      · simp [appendCurve_def, decBaseCurves]
      · simp [appendCurve_def, decBaseCurves]
      · simp [appendCurve_def, decMidCurve]; norm_num)
    (fun k _ ↦ by
      fin_cases k
      · simp [appendCurve_def, decBaseCurves]; norm_num
      · simp [appendCurve_def, decBaseCurves]; norm_num
      · simp [appendCurve_def, decMidCurve])
    (planePt_mem_convexHull_hullGraphSet _ 1 0 rfl (by simp [appendCurve_def, decBaseCurves]))
    (planePt_mem_convexHull_hullGraphSet _ 1 1 rfl (by simp [appendCurve_def, decBaseCurves]))
    (planePt_mem_convexHull_hullGraphSet _ 2 0 rfl (by simp [appendCurve_def, decMidCurve]))
    (planePt_mem_convexHull_hullGraphSet _ 2 1 rfl (by simp [appendCurve_def, decMidCurve]))
  rw [hden]
  norm_num

private lemma achDepth_decSampleProb_mid_two :
    achDepth 2 decMidCurve decSampleProb = 56 / 135 := by
  rw [achDepth_decSampleProb_eq, achKernel_decPair_mid_01, achKernel_decPair_mid_02,
    achKernel_decPair_mid_12]
  norm_num

private lemma achKernel_decPair_far_01 :
    achKernel 2 decFarCurve ![decBaseCurves 0, decBaseCurves 1] = 2 / 3 := by
  rw [achKernel_def, dite_eq_left (by decide : 1 ≤ 2), volumeReal_decPair_01]
  have hden := volumeReal_hullGraphBody_tent_band_eq (by decide : 1 ≤ 3)
    (appendCurve ![decBaseCurves 0, decBaseCurves 1] decFarCurve) 0 1 2 zero_le_one one_le_two
    (fun k t ↦ by
      fin_cases k
      · simp [appendCurve_def, decBaseCurves]
      · simp [appendCurve_def, decBaseCurves]
      · exact (decFarCurve_mem_Icc t).1)
    (fun k t ↦ by
      have habs : |2 * (t : ℝ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
      fin_cases k
      · simp [appendCurve_def, decBaseCurves]; linarith
      · simp [appendCurve_def, decBaseCurves]; linarith
      · exact decFarCurve_le_tent 1 zero_le_one t)
    (planePt_mem_convexHull_hullGraphSet _ 0 0 rfl (by simp [appendCurve_def, decBaseCurves]))
    (planePt_mem_convexHull_hullGraphSet _ 0 1 rfl (by simp [appendCurve_def, decBaseCurves]))
    (planePt_mem_convexHull_hullGraphSet _ 1 0 rfl (by simp [appendCurve_def, decBaseCurves]))
    (planePt_mem_convexHull_hullGraphSet _ 2 ⟨1 / 2, by norm_num⟩ rfl
      (by simp [appendCurve_def, decFarCurve]; norm_num))
    (planePt_mem_convexHull_hullGraphSet _ 1 1 rfl (by simp [appendCurve_def, decBaseCurves]))
  rw [hden]
  norm_num

private lemma achKernel_decPair_far_02 :
    achKernel 2 decFarCurve ![decBaseCurves 0, decBaseCurves 2] = 1 / 2 := by
  rw [achKernel_def, dite_eq_left (by decide : 1 ≤ 2), volumeReal_decPair_02]
  have hden := volumeReal_hullGraphBody_tent_band_eq (by decide : 1 ≤ 3)
    (appendCurve ![decBaseCurves 0, decBaseCurves 2] decFarCurve)
    (-1) 0 2 (by norm_num) (by norm_num)
    (fun k t ↦ by
      fin_cases k
      · simp [appendCurve_def, decBaseCurves]
      · simp [appendCurve_def, decBaseCurves]
      · change -1 ≤ decFarCurve t
        linarith [(decFarCurve_mem_Icc t).1])
    (fun k t ↦ by
      have habs : |2 * (t : ℝ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
      fin_cases k
      · simp [appendCurve_def, decBaseCurves]; linarith
      · simp [appendCurve_def, decBaseCurves]; linarith
      · exact decFarCurve_le_tent 0 le_rfl t)
    (planePt_mem_convexHull_hullGraphSet _ 1 0 rfl (by simp [appendCurve_def, decBaseCurves]))
    (planePt_mem_convexHull_hullGraphSet _ 1 1 rfl (by simp [appendCurve_def, decBaseCurves]))
    (planePt_mem_convexHull_hullGraphSet _ 0 0 rfl (by simp [appendCurve_def, decBaseCurves]))
    (planePt_mem_convexHull_hullGraphSet _ 2 ⟨1 / 2, by norm_num⟩ rfl
      (by simp [appendCurve_def, decFarCurve]; norm_num))
    (planePt_mem_convexHull_hullGraphSet _ 0 1 rfl (by simp [appendCurve_def, decBaseCurves]))
  rw [hden]
  norm_num

private lemma achKernel_decPair_far_12 :
    achKernel 2 decFarCurve ![decBaseCurves 1, decBaseCurves 2] = 4 / 5 := by
  rw [achKernel_def, dite_eq_left (by decide : 1 ≤ 2), volumeReal_decPair_12]
  have hden := volumeReal_hullGraphBody_tent_band_eq (by decide : 1 ≤ 3)
    (appendCurve ![decBaseCurves 1, decBaseCurves 2] decFarCurve)
    (-1) 1 2 (by norm_num) one_le_two
    (fun k t ↦ by
      fin_cases k
      · simp [appendCurve_def, decBaseCurves]
      · simp [appendCurve_def, decBaseCurves]
      · change -1 ≤ decFarCurve t
        linarith [(decFarCurve_mem_Icc t).1])
    (fun k t ↦ by
      have habs : |2 * (t : ℝ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
      fin_cases k
      · simp [appendCurve_def, decBaseCurves]; linarith
      · simp [appendCurve_def, decBaseCurves]; linarith
      · exact decFarCurve_le_tent 1 zero_le_one t)
    (planePt_mem_convexHull_hullGraphSet _ 1 0 rfl (by simp [appendCurve_def, decBaseCurves]))
    (planePt_mem_convexHull_hullGraphSet _ 1 1 rfl (by simp [appendCurve_def, decBaseCurves]))
    (planePt_mem_convexHull_hullGraphSet _ 0 0 rfl (by simp [appendCurve_def, decBaseCurves]))
    (planePt_mem_convexHull_hullGraphSet _ 2 ⟨1 / 2, by norm_num⟩ rfl
      (by simp [appendCurve_def, decFarCurve]; norm_num))
    (planePt_mem_convexHull_hullGraphSet _ 0 1 rfl (by simp [appendCurve_def, decBaseCurves]))
  rw [hden]
  norm_num

private lemma achDepth_decSampleProb_far_two :
    achDepth 2 decFarCurve decSampleProb = 59 / 135 := by
  rw [achDepth_decSampleProb_eq, achKernel_decPair_far_01, achKernel_decPair_far_02,
    achKernel_decPair_far_12]
  norm_num

private lemma convexHull_union_eq_of_convexHull_eq {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {A B C : Set E} (h : convexHull ℝ A = convexHull ℝ B) :
    convexHull ℝ (A ∪ C) = convexHull ℝ (B ∪ C) := by
  refine le_antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
    (convexHull_min ?_ (convex_convexHull ℝ _))
  · rintro p (hp | hp)
    · exact convexHull_mono Set.subset_union_left (h ▸ subset_convexHull ℝ A hp)
    · exact subset_convexHull ℝ (B ∪ C) (Or.inr hp)
  · rintro p (hp | hp)
    · exact convexHull_mono Set.subset_union_left (h.symm ▸ subset_convexHull ℝ B hp)
    · exact subset_convexHull ℝ (A ∪ C) (Or.inr hp)

private lemma achKernel_eq_of_convexHull_eq {j₁ j₂ : ℕ} (hj₁ : 1 ≤ j₁) (hj₂ : 1 ≤ j₂)
    {xs₁ : Fin j₁ → Curve} {xs₂ : Fin j₂ → Curve} (w : Curve)
    (h : convexHull ℝ (hullGraphSet xs₁) = convexHull ℝ (hullGraphSet xs₂)) :
    achKernel j₁ w xs₁ = achKernel j₂ w xs₂ := by
  rw [achKernel_def, dite_eq_left hj₁, achKernel_def, dite_eq_left hj₂]
  have hnum : volume.real (hullGraphBody hj₁ xs₁ : Set (EuclideanSpace ℝ (Fin 2))) =
      volume.real (hullGraphBody hj₂ xs₂ : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [coe_hullGraphBody, coe_hullGraphBody, h]
  have hden : volume.real (hullGraphBody (Nat.succ_pos j₁) (appendCurve xs₁ w) :
        Set (EuclideanSpace ℝ (Fin 2))) =
      volume.real (hullGraphBody (Nat.succ_pos j₂) (appendCurve xs₂ w) :
        Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [coe_hullGraphBody, coe_hullGraphBody, hullGraphSet_appendCurve, hullGraphSet_appendCurve,
      convexHull_union_eq_of_convexHull_eq h]
  rw [hnum, hden]

private lemma curveGraph_decBase0_subset_convexHull_12 :
    curveGraph (decBaseCurves 0) ⊆
      convexHull ℝ (hullGraphSet ![decBaseCurves 1, decBaseCurves 2]) := by
  rw [curveGraph_eq_range]
  rintro _ ⟨t, rfl⟩
  have h1 : planePt (t : ℝ) 1 ∈ convexHull ℝ (hullGraphSet ![decBaseCurves 1, decBaseCurves 2]) :=
    planePt_mem_convexHull_hullGraphSet _ 0 t rfl (by simp [decBaseCurves])
  have h2 : planePt (t : ℝ) (-1) ∈
      convexHull ℝ (hullGraphSet ![decBaseCurves 1, decBaseCurves 2]) :=
    planePt_mem_convexHull_hullGraphSet _ 1 t rfl (by simp [decBaseCurves])
  simpa [decBaseCurves] using planePt_vert_mem_convexHull (by norm_num) (by norm_num) h2 h1

private lemma hullGraphSet_eq_pair_of_two {j : ℕ} (ωs : Fin j → Fin 3) {a b : Fin 3}
    (hab : ∀ k : Fin j, ωs k = a ∨ ωs k = b)
    (ha : ∃ k : Fin j, ωs k = a) (hb : ∃ k : Fin j, ωs k = b) :
    hullGraphSet (fun k ↦ decBaseCurves (ωs k)) =
      hullGraphSet ![decBaseCurves a, decBaseCurves b] := by
  apply Set.Subset.antisymm
  · refine Set.iUnion_subset fun k ↦ ?_
    rcases hab k with hka | hkb
    · exact Set.subset_iUnion_of_subset (0 : Fin 2) (by simp [hka])
    · exact Set.subset_iUnion_of_subset (1 : Fin 2) (by simp [hkb])
  · refine Set.iUnion_subset fun i ↦ ?_
    fin_cases i
    · obtain ⟨k, hk⟩ := ha
      exact Set.subset_iUnion_of_subset k (by simp [hk])
    · obtain ⟨k, hk⟩ := hb
      exact Set.subset_iUnion_of_subset k (by simp [hk])

private lemma dec_convexHull_cases {j : ℕ} (hj : 1 ≤ j) (ωs : Fin j → Fin 3) :
    (∃ a : Fin 3, ∀ k : Fin j, ωs k = a) ∨
      convexHull ℝ (hullGraphSet (fun k ↦ decBaseCurves (ωs k))) =
        convexHull ℝ (hullGraphSet ![decBaseCurves 0, decBaseCurves 1]) ∨
      convexHull ℝ (hullGraphSet (fun k ↦ decBaseCurves (ωs k))) =
        convexHull ℝ (hullGraphSet ![decBaseCurves 0, decBaseCurves 2]) ∨
      convexHull ℝ (hullGraphSet (fun k ↦ decBaseCurves (ωs k))) =
        convexHull ℝ (hullGraphSet ![decBaseCurves 1, decBaseCurves 2]) := by
  have htri : ∀ k : Fin j, ωs k = 0 ∨ ωs k = 1 ∨ ωs k = 2 := fun k ↦ by
    generalize ωs k = c
    fin_cases c <;> simp
  by_cases h0 : ∃ k : Fin j, ωs k = 0 <;>
    by_cases h1 : ∃ k : Fin j, ωs k = 1 <;>
    by_cases h2 : ∃ k : Fin j, ωs k = 2
  · right; right; right
    refine le_antisymm (convexHull_min ?_ (convex_convexHull ℝ _)) (convexHull_mono ?_)
    · refine Set.iUnion_subset fun k ↦ ?_
      rcases htri k with hk | hk | hk
      · simpa [hk] using curveGraph_decBase0_subset_convexHull_12
      · dsimp only; rw [hk]
        exact (Set.subset_iUnion_of_subset (0 : Fin 2) (by simp)).trans (subset_convexHull ℝ _)
      · dsimp only; rw [hk]
        exact (Set.subset_iUnion_of_subset (1 : Fin 2) (by simp)).trans (subset_convexHull ℝ _)
    · refine Set.iUnion_subset fun i ↦ ?_
      fin_cases i
      · obtain ⟨k, hk⟩ := h1; exact Set.subset_iUnion_of_subset k (by simp [hk])
      · obtain ⟨k, hk⟩ := h2; exact Set.subset_iUnion_of_subset k (by simp [hk])
  · right; left
    rw [hullGraphSet_eq_pair_of_two ωs (fun k ↦ by
      rcases htri k with hk | hk | hk
      · exact Or.inl hk
      · exact Or.inr hk
      · exact absurd ⟨k, hk⟩ h2) h0 h1]
  · right; right; left
    rw [hullGraphSet_eq_pair_of_two ωs (fun k ↦ by
      rcases htri k with hk | hk | hk
      · exact Or.inl hk
      · exact absurd ⟨k, hk⟩ h1
      · exact Or.inr hk) h0 h2]
  · left
    refine ⟨0, fun k ↦ ?_⟩
    rcases htri k with hk | hk | hk
    · exact hk
    · exact absurd ⟨k, hk⟩ h1
    · exact absurd ⟨k, hk⟩ h2
  · right; right; right
    rw [hullGraphSet_eq_pair_of_two ωs (fun k ↦ by
      rcases htri k with hk | hk | hk
      · exact absurd ⟨k, hk⟩ h0
      · exact Or.inl hk
      · exact Or.inr hk) h1 h2]
  · left
    refine ⟨1, fun k ↦ ?_⟩
    rcases htri k with hk | hk | hk
    · exact absurd ⟨k, hk⟩ h0
    · exact hk
    · exact absurd ⟨k, hk⟩ h2
  · left
    refine ⟨2, fun k ↦ ?_⟩
    rcases htri k with hk | hk | hk
    · exact absurd ⟨k, hk⟩ h0
    · exact absurd ⟨k, hk⟩ h1
    · exact hk
  · exfalso
    let k₀ : Fin j := ⟨0, hj⟩
    rcases htri k₀ with hk | hk | hk
    · exact h0 ⟨k₀, hk⟩
    · exact h1 ⟨k₀, hk⟩
    · exact h2 ⟨k₀, hk⟩

private lemma achKernel_dec_const_eq_zero {j : ℕ} (hj : 1 ≤ j) (w : Curve) {a : Fin 3}
    {ωs : Fin j → Fin 3} (ha : ∀ k : Fin j, ωs k = a) :
    achKernel j w (fun k ↦ decBaseCurves (ωs k)) = 0 := by
  rw [achKernel_def, dite_eq_left hj]
  have hconst : ∃ c : ℝ, ∀ k : Fin j, ∀ t : Set.Icc (0 : ℝ) 1, decBaseCurves (ωs k) t = c := by
    fin_cases a
    · exact ⟨0, fun k _ ↦ by simp [ha k, decBaseCurves]⟩
    · exact ⟨1, fun k _ ↦ by simp [ha k, decBaseCurves]⟩
    · exact ⟨-1, fun k _ ↦ by simp [ha k, decBaseCurves]⟩
  obtain ⟨c, hc⟩ := hconst
  rw [volumeReal_hullGraphBody_const_eq hj _ c hc, zero_div]

private lemma achDepth_decSampleProb_le_zero {j : ℕ} (hj : 1 ≤ j) (w : Curve) :
    achDepth j w decSampleProb ≤ achDepth j 0 decSampleProb := by
  rw [decSampleProb, achDepth_uniformFinProb, achDepth_uniformFinProb]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ωs _ ↦ ?_) (by positivity)
  rcases dec_convexHull_cases hj ωs with ⟨a, ha⟩ | h01 | h02 | h12
  · rw [achKernel_dec_const_eq_zero hj w ha, achKernel_dec_const_eq_zero hj 0 ha]
  · rw [achKernel_eq_of_convexHull_eq hj (by decide : 1 ≤ 2) 0 h01, achKernel_decPair_zero_01]
    exact achKernel_le_one j w _
  · rw [achKernel_eq_of_convexHull_eq hj (by decide : 1 ≤ 2) 0 h02, achKernel_decPair_zero_02]
    exact achKernel_le_one j w _
  · rw [achKernel_eq_of_convexHull_eq hj (by decide : 1 ≤ 2) 0 h12, achKernel_decPair_zero_12]
    exact achKernel_le_one j w _

private lemma achDepth_decSampleProb_mid_lt_far {j : ℕ} (hj : 2 ≤ j) :
    achDepth j decMidCurve decSampleProb < achDepth j decFarCurve decSampleProb := by
  have hj1 : 1 ≤ j := by omega
  rw [decSampleProb, achDepth_uniformFinProb, achDepth_uniformFinProb]
  have hle : ∀ ωs : Fin j → Fin 3,
      achKernel j decMidCurve (fun k ↦ decBaseCurves (ωs k)) ≤
        achKernel j decFarCurve (fun k ↦ decBaseCurves (ωs k)) := fun ωs ↦ by
    rcases dec_convexHull_cases hj1 ωs with ⟨a, ha⟩ | h01 | h02 | h12
    · rw [achKernel_dec_const_eq_zero hj1 decMidCurve ha,
        achKernel_dec_const_eq_zero hj1 decFarCurve ha]
    · rw [achKernel_eq_of_convexHull_eq hj1 (by decide : 1 ≤ 2) decMidCurve h01,
        achKernel_eq_of_convexHull_eq hj1 (by decide : 1 ≤ 2) decFarCurve h01,
        achKernel_decPair_mid_01, achKernel_decPair_far_01]
    · rw [achKernel_eq_of_convexHull_eq hj1 (by decide : 1 ≤ 2) decMidCurve h02,
        achKernel_eq_of_convexHull_eq hj1 (by decide : 1 ≤ 2) decFarCurve h02,
        achKernel_decPair_mid_02, achKernel_decPair_far_02]
      norm_num
    · rw [achKernel_eq_of_convexHull_eq hj1 (by decide : 1 ≤ 2) decMidCurve h12,
        achKernel_eq_of_convexHull_eq hj1 (by decide : 1 ≤ 2) decFarCurve h12,
        achKernel_decPair_mid_12, achKernel_decPair_far_12]
  let ω₀ : Fin j → Fin 3 := fun k ↦ if k.1 = 0 then 0 else 2
  have h02_eq : hullGraphSet (fun k ↦ decBaseCurves (ω₀ k)) =
      hullGraphSet ![decBaseCurves 0, decBaseCurves 2] :=
    hullGraphSet_eq_pair_of_two ω₀ (fun k ↦ by
      dsimp [ω₀]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl])
      ⟨⟨0, hj1⟩, by simp [ω₀]⟩ ⟨⟨1, hj⟩, by simp [ω₀]⟩
  have h02 : convexHull ℝ (hullGraphSet (fun k ↦ decBaseCurves (ω₀ k))) =
      convexHull ℝ (hullGraphSet ![decBaseCurves 0, decBaseCurves 2]) :=
    congrArg (convexHull ℝ) h02_eq
  have hlt : achKernel j decMidCurve (fun k ↦ decBaseCurves (ω₀ k)) <
      achKernel j decFarCurve (fun k ↦ decBaseCurves (ω₀ k)) := by
    rw [achKernel_eq_of_convexHull_eq hj1 (by decide : 1 ≤ 2) decMidCurve h02,
      achKernel_eq_of_convexHull_eq hj1 (by decide : 1 ≤ 2) decFarCurve h02,
      achKernel_decPair_mid_02, achKernel_decPair_far_02]
    norm_num
  have hsum : ∑ ωs : Fin j → Fin 3, achKernel j decMidCurve (fun k ↦ decBaseCurves (ωs k)) <
      ∑ ωs : Fin j → Fin 3, achKernel j decFarCurve (fun k ↦ decBaseCurves (ωs k)) :=
    Finset.sum_lt_sum (fun ωs _ ↦ hle ωs) ⟨ω₀, Finset.mem_univ ω₀, hlt⟩
  exact mul_lt_mul_of_pos_left hsum (by positivity)

private lemma dec_dist_min :
    0 < min (dist decMidCurve 0) (dist decMidCurve decFarCurve) := by
  rw [dist_decMid_zero, dist_decMid_decFar]
  norm_num

private lemma dec_dist_max :
    max (dist decMidCurve 0) (dist decMidCurve decFarCurve) < dist decFarCurve 0 := by
  rw [dist_decMid_zero, dist_decMid_decFar, dist_decFar_zero]
  norm_num

/-- For every `1 ≤ J`, degree-`J` population ACH depth `achDepth J` does not satisfy
`IsDecreasingFromDeepestDepth` (Proposition 3.1, Appendix A.5.2,
`Robust_FSD_arxiv.tex:227,556-573`): for `decSampleProb`, `0` maximizes
`achDepth J · decSampleProb`, yet `decFarCurve` is strictly further from `0` than `decMidCurve`
without having strictly smaller depth. -/
theorem not_isDecreasingFromDeepestDepth_achDepth {J : ℕ} (hJ : 1 ≤ J) :
    ¬ IsDecreasingFromDeepestDepth (achDepth J) := by
  intro hdec
  rw [isDecreasingFromDeepestDepth_def] at hdec
  have hbdd : BddAbove (Set.range fun w : Curve ↦ achDepth J w decSampleProb) :=
    ⟨1, by rintro _ ⟨w, rfl⟩; exact achDepth_le_one J w decSampleProb⟩
  have hsup : achDepth J 0 decSampleProb =
      sSup (Set.range fun w : Curve ↦ achDepth J w decSampleProb) :=
    le_antisymm (le_csSup hbdd (Set.mem_range_self 0))
      (csSup_le (Set.range_nonempty _) fun y ⟨w, hw⟩ ↦ by
        rw [← hw]
        exact achDepth_decSampleProb_le_zero hJ w)
  have hlt := (hdec decSampleProb 0 decFarCurve decMidCurve hsup dec_dist_min dec_dist_max).1
  rcases eq_or_lt_of_le hJ with rfl | hJ2
  · rw [achDepth_decSampleProb_one, achDepth_decSampleProb_one] at hlt
    exact lt_irrefl 0 hlt
  · exact absurd hlt (not_lt_of_ge (achDepth_decSampleProb_mid_lt_far hJ2).le)

/-- For every `1 ≤ J`, average population ACH depth `avgAchDepth J` does not satisfy
`IsDecreasingFromDeepestDepth` (Proposition 3.1, Appendix A.5.2,
`Robust_FSD_arxiv.tex:227,556-573`). -/
theorem not_isDecreasingFromDeepestDepth_avgAchDepth {J : ℕ} (hJ : 1 ≤ J) :
    ¬ IsDecreasingFromDeepestDepth (avgAchDepth J) := by
  intro hdec
  rw [isDecreasingFromDeepestDepth_def] at hdec
  have hbdd : BddAbove (Set.range fun w : Curve ↦ avgAchDepth J w decSampleProb) :=
    ⟨1, by rintro _ ⟨w, rfl⟩; exact avgAchDepth_le_one J w decSampleProb⟩
  have hsup : avgAchDepth J 0 decSampleProb =
      sSup (Set.range fun w : Curve ↦ avgAchDepth J w decSampleProb) := by
    refine le_antisymm (le_csSup hbdd (Set.mem_range_self 0))
      (csSup_le (Set.range_nonempty _) fun y ⟨w, hw⟩ ↦ ?_)
    dsimp only at hw
    rw [← hw, avgAchDepth_def, avgAchDepth_def]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j hj ↦ achDepth_decSampleProb_le_zero (Finset.mem_Icc.mp hj).1 w)
      (by positivity)
  have hlt := (hdec decSampleProb 0 decFarCurve decMidCurve hsup dec_dist_min dec_dist_max).1
  rcases eq_or_lt_of_le hJ with rfl | hJ2
  · simp only [avgAchDepth_def, Finset.Icc_self, Finset.sum_singleton,
      achDepth_decSampleProb_one, mul_zero] at hlt
    exact lt_irrefl 0 hlt
  · have hle :
        avgAchDepth J decMidCurve decSampleProb ≤ avgAchDepth J decFarCurve decSampleProb := by
      rw [avgAchDepth_def, avgAchDepth_def]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (by positivity)
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      rcases eq_or_lt_of_le hj1 with rfl | hj2
      · rw [achDepth_decSampleProb_one, achDepth_decSampleProb_one]
      · exact (achDepth_decSampleProb_mid_lt_far hj2).le
    exact absurd hlt (not_lt_of_ge hle)

/-- Degree-`2` population ACH depth `achDepth 2` does not satisfy
`IsDecreasingFromDeepestDepth` (Proposition 3.1, Appendix A.5.2,
`Robust_FSD_arxiv.tex:227,556-573`). -/
theorem not_isDecreasingFromDeepestDepth_achDepth_two :
    ¬ IsDecreasingFromDeepestDepth (achDepth 2) := by
  intro hdec
  rw [isDecreasingFromDeepestDepth_def] at hdec
  have hbdd : BddAbove (Set.range fun w : Curve ↦ achDepth 2 w decSampleProb) :=
    ⟨2 / 3, by rintro _ ⟨w, rfl⟩; exact achDepth_decSampleProb_two_le w⟩
  have hsup : achDepth 2 0 decSampleProb =
      sSup (Set.range fun w : Curve ↦ achDepth 2 w decSampleProb) :=
    le_antisymm (le_csSup hbdd (Set.mem_range_self 0))
      (csSup_le (Set.range_nonempty _) fun y ⟨w, hw⟩ ↦ by
        rw [← hw]
        exact (achDepth_decSampleProb_two_le w).trans_eq achDepth_decSampleProb_zero_two.symm)
  have hlt := (hdec decSampleProb 0 decFarCurve decMidCurve hsup dec_dist_min dec_dist_max).1
  rw [achDepth_decSampleProb_far_two, achDepth_decSampleProb_mid_two] at hlt
  norm_num at hlt

/-- Average population ACH depth `avgAchDepth 2` does not satisfy
`IsDecreasingFromDeepestDepth` (Proposition 3.1, Appendix A.5.2,
`Robust_FSD_arxiv.tex:227,556-573`). -/
theorem not_isDecreasingFromDeepestDepth_avgAchDepth_two :
    ¬ IsDecreasingFromDeepestDepth (avgAchDepth 2) := by
  intro hdec
  rw [isDecreasingFromDeepestDepth_def] at hdec
  have havg_eq : ∀ w : Curve, avgAchDepth 2 w decSampleProb = (achDepth 2 w decSampleProb) / 2 := by
    intro w
    rw [avgAchDepth_def, show Finset.Icc 1 2 = insert 1 {2} from rfl]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton,
      achDepth_decSampleProb_one, zero_add]
    ring
  have hbdd : BddAbove (Set.range fun w : Curve ↦ avgAchDepth 2 w decSampleProb) :=
    ⟨1 / 3, by
      rintro y ⟨w, hw⟩
      dsimp only at hw
      rw [← hw, havg_eq w]
      linarith [achDepth_decSampleProb_two_le w]⟩
  have h0 : avgAchDepth 2 0 decSampleProb = 1 / 3 := by
    rw [havg_eq 0, achDepth_decSampleProb_zero_two]
    norm_num
  have hsup : avgAchDepth 2 0 decSampleProb =
      sSup (Set.range fun w : Curve ↦ avgAchDepth 2 w decSampleProb) :=
    le_antisymm (le_csSup hbdd (Set.mem_range_self 0))
      (csSup_le (Set.range_nonempty _) fun y ⟨w, hw⟩ ↦ by
        dsimp only at hw
        rw [← hw, h0, havg_eq w]
        linarith [achDepth_decSampleProb_two_le w])
  have hlt := (hdec decSampleProb 0 decFarCurve decMidCurve hsup dec_dist_min dec_dist_max).1
  rw [havg_eq decFarCurve, havg_eq decMidCurve, achDepth_decSampleProb_far_two,
    achDepth_decSampleProb_mid_two] at hlt
  norm_num at hlt

/-! ### Non-Degeneracy Failure at `J = 1` (Proposition 3.1 Boundary Note) -/

private noncomputable def lineRayCurve (u : ℝ) : Curve where
  toFun t := u * (t : ℝ)
  continuous_toFun := continuous_const.mul continuous_subtype_val

@[simp]
private lemma lineRayCurve_apply (u : ℝ) (t : Set.Icc (0 : ℝ) 1) :
    lineRayCurve u t = u * (t : ℝ) :=
  rfl

private lemma continuous_lineRayCurve : Continuous lineRayCurve := by
  rw [Metric.continuous_iff]
  intro u₀ ε hε
  refine ⟨ε, hε, fun {u} hu ↦ ?_⟩
  rw [ContinuousMap.dist_lt_iff hε]
  intro t
  rw [Real.dist_eq, lineRayCurve_apply, lineRayCurve_apply, ← sub_mul, abs_mul]
  have ht : |(t : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [t.2.1], t.2.2⟩
  exact (mul_le_of_le_one_right (abs_nonneg _) ht).trans_lt hu

private lemma injOn_lineRayCurve : Set.InjOn lineRayCurve (Set.Icc (0 : ℝ) 1) := by
  intro u₁ _ u₂ _ heq
  let tOne : Set.Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  have h := DFunLike.congr_fun heq tOne
  simpa [tOne] using h

private noncomputable def lineRayProb : ProbabilityMeasure Curve :=
  mapProb (uniformIccProb 0 1 zero_lt_one) lineRayCurve continuous_lineRayCurve.measurable

private lemma nullSingletonClass_lineRayProb :
    NullSingletonClass (lineRayProb : Measure Curve) :=
  nullSingletonClass_mapProb_Icc zero_lt_one lineRayCurve
    continuous_lineRayCurve.measurable injOn_lineRayCurve

private lemma achDepth_lineRayProb_one (x : Curve) :
    achDepth 1 x lineRayProb = 0 := by
  rw [lineRayProb, achDepth_mapProb_one]
  have hzero : ∀ u : ℝ, achKernel 1 x (fun _ : Fin 1 ↦ lineRayCurve u) = 0 := fun u ↦ by
    rw [achKernel_def, dite_eq_left (le_refl 1)]
    have hvol0 : volume.real (hullGraphBody (le_refl 1) (fun _ : Fin 1 ↦ lineRayCurve u) :
        Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
      let g : ℝ → ℝ := fun t ↦ u * t + 0
      have hg_cont : Continuous g := (continuous_const.mul continuous_id).add continuous_const
      refine le_antisymm ?_ measureReal_nonneg
      calc volume.real (hullGraphBody (le_refl 1) (fun _ : Fin 1 ↦ lineRayCurve u) :
            Set (EuclideanSpace ℝ (Fin 2)))
          ≤ ∫ t in Set.Icc (0 : ℝ) 1, (g t - g t) :=
            volumeReal_hullGraphBody_le_integral (le_refl 1) _ hg_cont.measurable
              hg_cont.measurable
              ⟨convex_Icc 0 1, fun t₁ _ t₂ _ a b _ _ _ ↦ le_of_eq (by simp [g, smul_eq_mul]; ring)⟩
              ⟨convex_Icc 0 1, fun t₁ _ t₂ _ a b _ _ _ ↦ le_of_eq (by simp [g, smul_eq_mul]; ring)⟩
              (fun _ t ↦ by simp [g]) (fun _ t ↦ by simp [g])
              hg_cont.continuousOn.integrableOn_Icc hg_cont.continuousOn.integrableOn_Icc
        _ = 0 := by simp
    rw [hvol0, zero_div]
  simp_rw [hzero]
  simp

/-- Degree-`1` population ACH depth `achDepth 1` fails `IsNonDegenerateDepth`
(Proposition 3.1, Section 2.2, `Robust_FSD_arxiv.tex:151,227`): for the
non-atomic distribution `lineRayProb` supported on linear functions `t ↦ u * t`,
`achDepth 1 x lineRayProb = 0` for every `x : Curve`. -/
theorem not_isNonDegenerateDepth_achDepth_one :
    ¬ IsNonDegenerateDepth (achDepth 1) := by
  intro hnd
  rw [isNonDegenerateDepth_def] at hnd
  have hlt := hnd lineRayProb nullSingletonClass_lineRayProb
  have hrange : (Set.range fun x : Curve ↦ achDepth 1 x lineRayProb) = {0} := by
    ext y
    simp only [Set.mem_range, achDepth_lineRayProb_one, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩
  rw [hrange, csInf_singleton, csSup_singleton] at hlt
  exact lt_irrefl 0 hlt

/-- Average population ACH depth `avgAchDepth 1` fails `IsNonDegenerateDepth` since
`avgAchDepth 1 = achDepth 1`
(Proposition 3.1, Section 2.2, `Robust_FSD_arxiv.tex:151,227`). -/
theorem not_isNonDegenerateDepth_avgAchDepth_one :
    ¬ IsNonDegenerateDepth (avgAchDepth 1) := by
  intro hnd
  rw [isNonDegenerateDepth_def] at hnd
  have hlt := hnd lineRayProb nullSingletonClass_lineRayProb
  have havg : ∀ x : Curve, avgAchDepth 1 x lineRayProb = 0 := fun x ↦ by
    rw [avgAchDepth_def, Finset.Icc_self, Finset.sum_singleton, achDepth_lineRayProb_one, mul_zero]
  have hrange : (Set.range fun x : Curve ↦ avgAchDepth 1 x lineRayProb) = {0} := by
    ext y
    simp only [Set.mem_range, havg, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩
  rw [hrange, csInf_singleton, csSup_singleton] at hlt
  exact lt_irrefl 0 hlt

/-! ### Scaled Tent Curves and Atomic Measure-Continuity Counterexamples -/

private noncomputable def scaledTentCurve (c : ℝ) : Curve where
  toFun t := c * (1 - |2 * (t : ℝ) - 1|)
  continuous_toFun := continuous_const.mul
    (continuous_const.sub ((continuous_const.mul continuous_subtype_val).sub continuous_const).abs)

@[simp]
private lemma scaledTentCurve_apply (c : ℝ) (t : Set.Icc (0 : ℝ) 1) :
    scaledTentCurve c t = c * (1 - |2 * (t : ℝ) - 1|) :=
  rfl

private lemma dist_scaledTentCurve_zero (c : ℝ) : dist (scaledTentCurve c) 0 ≤ |c| := by
  rw [ContinuousMap.dist_le (abs_nonneg c)]
  intro t
  rw [Real.dist_eq, ContinuousMap.zero_apply, sub_zero, scaledTentCurve_apply, abs_mul]
  have habs0 : 0 ≤ |2 * (t : ℝ) - 1| := abs_nonneg _
  have habs1 : |2 * (t : ℝ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  have habs2 : |1 - (|2 * (t : ℝ) - 1|)| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  exact mul_le_of_le_one_right (abs_nonneg c) habs2

private lemma continuous_scaledTentCurve : Continuous scaledTentCurve := by
  rw [Metric.continuous_iff]
  intro c₀ ε hε
  refine ⟨ε, hε, fun {c} hc ↦ ?_⟩
  have hsub : scaledTentCurve c - scaledTentCurve c₀ = scaledTentCurve (c - c₀) := by
    ext t
    simp only [ContinuousMap.sub_apply, scaledTentCurve_apply]
    ring
  rw [dist_eq_norm, hsub, ← dist_zero_right]
  exact (dist_scaledTentCurve_zero (c - c₀)).trans_lt (by simpa [Real.dist_eq] using hc)

private lemma injOn_scaledTentCurve (s : Set ℝ) : Set.InjOn scaledTentCurve s := by
  intro c₁ _ c₂ _ heq
  let tHalf : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  have h := DFunLike.congr_fun heq tHalf
  simpa [tHalf] using h

private lemma scaledTentCurve_bounds {c : ℝ} (hc : 0 ≤ c) (t : Set.Icc (0 : ℝ) 1) :
    0 ≤ scaledTentCurve c t ∧ scaledTentCurve c t ≤ c * (1 - |2 * (t : ℝ) - 1|) := by
  have habs : |2 * (t : ℝ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  simp only [scaledTentCurve_apply]
  exact ⟨mul_nonneg hc (sub_nonneg.mpr habs), le_rfl⟩

private lemma achKernel_scaledTent_zero {j : ℕ} (hj : 1 ≤ j) {c : Fin j → ℝ}
    (hc : ∀ k : Fin j, 0 < c k) :
    achKernel j 0 (fun k ↦ scaledTentCurve (c k)) = 1 := by
  rw [achKernel_def, dite_eq_left hj]
  let k₀ : Fin j := ⟨0, hj⟩
  let M : ℝ := Finset.univ.sup' ⟨k₀, Finset.mem_univ k₀⟩ c
  obtain ⟨k_max, _, hk_max⟩ := Finset.exists_mem_eq_sup' ⟨k₀, Finset.mem_univ k₀⟩ c
  have hM_eq : c k_max = M := hk_max.symm
  have hk_le : ∀ k : Fin j, c k ≤ M := fun k ↦ Finset.le_sup' c (Finset.mem_univ k)
  have hM_pos : 0 < M := hM_eq ▸ hc k_max
  have hnum : volume.real (hullGraphBody hj (fun k ↦ scaledTentCurve (c k)) :
      Set (EuclideanSpace ℝ (Fin 2))) = M / 2 := by
    have h := volumeReal_hullGraphBody_tent_band_eq hj (fun k ↦ scaledTentCurve (c k))
      0 0 M le_rfl hM_pos.le
      (fun k t ↦ (scaledTentCurve_bounds (hc k).le t).1)
      (fun k t ↦ by
        have h1 : 0 ≤ 1 - |2 * (t : ℝ) - 1| :=
          sub_nonneg.mpr (abs_le.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩)
        simpa [scaledTentCurve_apply] using mul_le_mul_of_nonneg_right (hk_le k) h1)
      (planePt_mem_convexHull_hullGraphSet _ k_max 0 rfl
        (by simp only [scaledTentCurve_apply]; norm_num))
      (planePt_mem_convexHull_hullGraphSet _ k_max 1 rfl
        (by simp only [scaledTentCurve_apply]; norm_num))
      (planePt_mem_convexHull_hullGraphSet _ k_max 0 rfl
        (by simp only [scaledTentCurve_apply]; norm_num))
      (planePt_mem_convexHull_hullGraphSet _ k_max ⟨1 / 2, by norm_num⟩ rfl
        (by simp only [scaledTentCurve_apply, hM_eq]; norm_num))
      (planePt_mem_convexHull_hullGraphSet _ k_max 1 rfl
        (by simp only [scaledTentCurve_apply]; norm_num))
    linarith
  have hden : volume.real (hullGraphBody (Nat.succ_pos j)
      (appendCurve (fun k ↦ scaledTentCurve (c k)) 0) :
      Set (EuclideanSpace ℝ (Fin 2))) = M / 2 := by
    have h := volumeReal_hullGraphBody_tent_band_eq (Nat.succ_pos j)
      (appendCurve (fun k ↦ scaledTentCurve (c k)) 0) 0 0 M le_rfl hM_pos.le
      (fun k t ↦ by
        rcases eq_or_ne k (Fin.last j) with rfl | hne
        · simp [appendCurve_def]
        · let i : Fin j := ⟨k.1, Fin.val_lt_last hne⟩
          have hk_eq : k = i.castSucc := Fin.ext rfl
          simpa [appendCurve_def, hk_eq] using (scaledTentCurve_bounds (hc i).le t).1)
      (fun k t ↦ by
        have h1 : 0 ≤ 1 - |2 * (t : ℝ) - 1| :=
          sub_nonneg.mpr (abs_le.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩)
        rcases eq_or_ne k (Fin.last j) with rfl | hne
        · simpa [appendCurve_def] using mul_nonneg hM_pos.le h1
        · let i : Fin j := ⟨k.1, Fin.val_lt_last hne⟩
          have hk_eq : k = i.castSucc := Fin.ext rfl
          simpa [appendCurve_def, hk_eq, scaledTentCurve_apply] using
            mul_le_mul_of_nonneg_right (hk_le i) h1)
      (planePt_mem_convexHull_hullGraphSet _ k_max.castSucc 0 rfl
        (by simp only [appendCurve_def, Fin.snoc_castSucc, scaledTentCurve_apply]; norm_num))
      (planePt_mem_convexHull_hullGraphSet _ k_max.castSucc 1 rfl
        (by simp only [appendCurve_def, Fin.snoc_castSucc, scaledTentCurve_apply]; norm_num))
      (planePt_mem_convexHull_hullGraphSet _ k_max.castSucc 0 rfl
        (by simp only [appendCurve_def, Fin.snoc_castSucc, scaledTentCurve_apply]; norm_num))
      (planePt_mem_convexHull_hullGraphSet _ k_max.castSucc ⟨1 / 2, by norm_num⟩ rfl
        (by simp only [appendCurve_def, Fin.snoc_castSucc, scaledTentCurve_apply, hM_eq]; norm_num))
      (planePt_mem_convexHull_hullGraphSet _ k_max.castSucc 1 rfl
        (by simp only [appendCurve_def, Fin.snoc_castSucc, scaledTentCurve_apply]; norm_num))
    linarith
  rw [hnum, hden]
  exact div_self (half_pos hM_pos).ne'

private noncomputable def diracProb (x : Curve) : ProbabilityMeasure Curve :=
  ⟨Measure.dirac x, Measure.dirac.isProbabilityMeasure⟩

@[simp]
private lemma coe_diracProb (x : Curve) : (diracProb x : Measure Curve) = Measure.dirac x :=
  rfl

private lemma piProb_dirac (j : ℕ) (x₀ : Curve) :
    (piProb (diracProb x₀) : Measure (Fin j → Curve)) =
      Measure.dirac (fun _ : Fin j ↦ x₀) := by
  rw [piProb_def]
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  by_cases hx : (fun _ : Fin j ↦ x₀) ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem hx, Pi.one_apply]
    symm
    refine Finset.prod_eq_one fun k _ ↦ ?_
    have hk : x₀ ∈ s k := hx k (Set.mem_univ k)
    rw [coe_diracProb, Measure.dirac_apply' _ (hs k), Set.indicator_of_mem hk, Pi.one_apply]
  · rw [Set.indicator_of_notMem hx]
    simp only [Set.mem_pi, Set.mem_univ, forall_const, not_forall] at hx
    obtain ⟨k, hk⟩ := hx
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    rw [coe_diracProb, Measure.dirac_apply' _ (hs k), Set.indicator_of_notMem hk]

private lemma achDepth_dirac (j : ℕ) (x x₀ : Curve) :
    achDepth j x (diracProb x₀) = achKernel j x (fun _ : Fin j ↦ x₀) := by
  rw [achDepth_def, piProb_dirac]
  exact integral_dirac (achKernel j x) _

private lemma levyProkhorovDist_dirac_le (x y : Curve) :
    levyProkhorovDist (diracProb x : Measure Curve)
      (diracProb y : Measure Curve) ≤ dist x y := by
  refine MeasureTheory.levyProkhorovDist_le_of_forall_le _ _ dist_nonneg fun ε B hε _ ↦ ?_
  by_cases hx : x ∈ B
  · have hy : y ∈ Metric.thickening ε B :=
      Metric.mem_thickening_iff.mpr ⟨x, hx, by rw [dist_comm]; exact hε⟩
    have hdx : (diracProb x : Measure Curve) B = 1 := by simp [coe_diracProb, hx]
    have hdy : (diracProb y : Measure Curve) (Metric.thickening ε B) = 1 := by
      simp [coe_diracProb, hy]
    rw [hdx, hdy]
    exact le_add_of_nonneg_right zero_le
  · have hdx : (diracProb x : Measure Curve) B = 0 := by simp [coe_diracProb, hx]
    rw [hdx]
    exact bot_le

private lemma tendsto_diracProb_scaledTent :
    Tendsto
      (fun n : ℕ ↦ LevyProkhorov.ofMeasure (diracProb (scaledTentCurve ((n + 1 : ℝ)⁻¹))))
      atTop (𝓝 (LevyProkhorov.ofMeasure (diracProb 0))) := by
  rw [tendsto_iff_dist_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  change levyProkhorovDist (diracProb (scaledTentCurve ((n + 1 : ℝ)⁻¹)) : Measure Curve)
    (diracProb 0 : Measure Curve) < ε
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hN_le : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
  have hcurve : dist (scaledTentCurve ((n + 1 : ℝ)⁻¹)) 0 < ε := by
    calc dist (scaledTentCurve ((n + 1 : ℝ)⁻¹)) 0
        ≤ |((n + 1 : ℝ)⁻¹)| := dist_scaledTentCurve_zero _
      _ = 1 / ((n : ℝ) + 1) := by rw [abs_of_pos (inv_pos.mpr hn_pos), one_div]
      _ ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hN_le
      _ < ε := hN
  exact (levyProkhorovDist_dirac_le _ _).trans_lt hcurve

/-- For every `1 ≤ J`, `achDepth J 0` fails continuity with respect to the Lévy-Prokhorov distance
at the Dirac mass at `0` (Proposition 3.1, Section 2.2, Appendix A.2,
`Robust_FSD_arxiv.tex:162-163,227,475-490`). -/
theorem not_isContinuousAtMeasureDepth_achDepth_dirac_zero {J : ℕ} (hJ : 1 ≤ J) :
    ¬ IsContinuousAtMeasureDepth (achDepth J)
      (⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩ : ProbabilityMeasure Curve) := by
  change ¬ IsContinuousAtMeasureDepth (achDepth J) (diracProb 0)
  intro hcont
  rw [isContinuousAtMeasureDepth_def] at hcont
  have hlimVal := (hcont 0).tendsto.comp tendsto_diracProb_scaledTent
  have hzero : achDepth J 0 (diracProb 0) = 0 := by
    rw [achDepth_dirac, achKernel_def, dite_eq_left hJ,
      volumeReal_hullGraphBody_const_eq hJ _ 0 (fun _ _ ↦ rfl), zero_div]
  have hone : ∀ n : ℕ, achDepth J 0 (diracProb (scaledTentCurve ((n + 1 : ℝ)⁻¹))) = 1 :=
    fun n ↦ by
      rw [achDepth_dirac]
      exact achKernel_scaledTent_zero hJ (fun _ ↦ by positivity)
  simp_rw [Function.comp_def, hone, hzero] at hlimVal
  exact one_ne_zero (tendsto_const_nhds_iff.mp hlimVal)

/-- For every `1 ≤ J`, `avgAchDepth J 0` fails continuity with respect to the Lévy-Prokhorov
distance at the Dirac mass at `0` (Proposition 3.1, Section 2.2, Appendix A.2,
`Robust_FSD_arxiv.tex:162-163,227,475-490`). -/
theorem not_isContinuousAtMeasureDepth_avgAchDepth_dirac_zero {J : ℕ} (hJ : 1 ≤ J) :
    ¬ IsContinuousAtMeasureDepth (avgAchDepth J)
      (⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩ : ProbabilityMeasure Curve) := by
  change ¬ IsContinuousAtMeasureDepth (avgAchDepth J) (diracProb 0)
  intro hcont
  rw [isContinuousAtMeasureDepth_def] at hcont
  have hlimVal := (hcont 0).tendsto.comp tendsto_diracProb_scaledTent
  have hzero : avgAchDepth J 0 (diracProb 0) = 0 := by
    rw [avgAchDepth_def]
    have hterm : ∀ j ∈ Finset.Icc 1 J, achDepth j 0 (diracProb 0) = 0 := by
      intro j hj
      rw [achDepth_dirac, achKernel_def, dite_eq_left (Finset.mem_Icc.mp hj).1,
        volumeReal_hullGraphBody_const_eq (Finset.mem_Icc.mp hj).1 _ 0 (fun _ _ ↦ rfl), zero_div]
    rw [Finset.sum_eq_zero hterm, mul_zero]
  have hone : ∀ n : ℕ, avgAchDepth J 0 (diracProb (scaledTentCurve ((n + 1 : ℝ)⁻¹))) = 1 :=
    fun n ↦ by
      rw [avgAchDepth_def]
      have hterm : ∀ j ∈ Finset.Icc 1 J,
          achDepth j 0 (diracProb (scaledTentCurve ((n + 1 : ℝ)⁻¹))) = 1 := by
        intro j hj
        rw [achDepth_dirac]
        exact achKernel_scaledTent_zero (Finset.mem_Icc.mp hj).1 (fun _ ↦ by positivity)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
        nsmul_eq_mul, mul_one, inv_mul_cancel₀ (Nat.cast_pos.mpr hJ).ne']
  simp_rw [Function.comp_def, hone, hzero] at hlimVal
  exact one_ne_zero (tendsto_const_nhds_iff.mp hlimVal)

/-! ### Failure of Uniform Continuity in `P` on Non-Atomic Measures (Proposition 3.1) -/

private lemma levyProkhorovDist_le_of_closedBall (P Q : ProbabilityMeasure Curve)
    {r : ℝ} (hr : 0 ≤ r)
    (hP : (P : Measure Curve) (Metric.closedBall (0 : Curve) r) = 1)
    (hQ : (Q : Measure Curve) (Metric.closedBall (0 : Curve) r) = 1) :
    levyProkhorovDist (P : Measure Curve) (Q : Measure Curve) ≤ 2 * r := by
  refine MeasureTheory.levyProkhorovDist_le_of_forall_le _ _ (by positivity) fun ε B hε _ ↦ ?_
  by_cases hne : (B ∩ Metric.closedBall (0 : Curve) r).Nonempty
  · obtain ⟨x₀, hx₀B, hx₀Ball⟩ := hne
    rw [Metric.mem_closedBall, dist_zero_right] at hx₀Ball
    have hsub : Metric.closedBall (0 : Curve) r ⊆ Metric.thickening ε B := by
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      refine Metric.mem_thickening_iff.mpr ⟨x₀, hx₀B, ?_⟩
      calc dist y x₀
          ≤ dist y 0 + dist 0 x₀ := dist_triangle y 0 x₀
        _ = ‖y‖ + ‖x₀‖ := by rw [dist_zero_right, dist_zero_left]
        _ ≤ r + r := add_le_add hy hx₀Ball
        _ = 2 * r := (two_mul r).symm
        _ < ε := hε
    have hQ1 : (1 : ℝ≥0∞) ≤ (Q : Measure Curve) (Metric.thickening ε B) :=
      hQ ▸ measure_mono hsub
    exact (prob_le_one.trans hQ1).trans le_self_add
  · have hsub : B ⊆ (Metric.closedBall (0 : Curve) r)ᶜ := by
      intro x hxB hxBall
      exact hne ⟨x, hxB, hxBall⟩
    have hP0 : (P : Measure Curve) B = 0 := by
      refine measure_mono_null hsub ?_
      rw [prob_compl_eq_one_sub measurableSet_closedBall, hP, tsub_self]
    rw [hP0]
    exact bot_le

private lemma mapProb_uniformIcc01_eq_one {f : ℝ → Curve} (hf : Measurable f)
    {S : Set Curve} (hS : MeasurableSet S) (hsub : Set.Icc (0 : ℝ) 1 ⊆ f ⁻¹' S) :
    (mapProb (uniformIccProb 0 1 zero_lt_one) f hf : Measure Curve) S = 1 := by
  have hunif : (uniformIccProb 0 1 zero_lt_one : Measure ℝ) (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [uniformIccProb_apply zero_lt_one, Set.inter_self, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one, inv_one, one_mul]
  have hle : (1 : ℝ≥0∞) ≤ (mapProb (uniformIccProb 0 1 zero_lt_one) f hf : Measure Curve) S := by
    rw [coe_mapProb, Measure.map_apply hf hS]
    exact hunif ▸ measure_mono hsub
  exact le_antisymm prob_le_one hle

private noncomputable def unifFlatCurve (r u : ℝ) : Curve :=
  ContinuousMap.const (Set.Icc (0 : ℝ) 1) (r / 2 + (r / 8) * u)

private lemma continuous_unifFlatCurve (r : ℝ) : Continuous (unifFlatCurve r) := by
  rw [Metric.continuous_iff]
  intro u₀ ε hε
  have hr_pos : 0 < |r / 8| + 1 := by positivity
  refine ⟨ε / (|r / 8| + 1), div_pos hε hr_pos, fun {u} hu ↦ ?_⟩
  rw [ContinuousMap.dist_lt_iff hε]
  intro _
  rw [Real.dist_eq] at hu ⊢
  simp only [unifFlatCurve, ContinuousMap.const_apply]
  have heq : (r / 2 + (r / 8) * u) - (r / 2 + (r / 8) * u₀) = (r / 8) * (u - u₀) := by ring
  rw [heq, abs_mul]
  calc |r / 8| * |u - u₀|
      ≤ (|r / 8| + 1) * |u - u₀| := by gcongr; linarith
    _ < (|r / 8| + 1) * (ε / (|r / 8| + 1)) := mul_lt_mul_of_pos_left hu hr_pos
    _ = ε := mul_div_cancel₀ ε hr_pos.ne'

private lemma injOn_unifFlatCurve {r : ℝ} (hr : 0 < r) :
    Set.InjOn (unifFlatCurve r) (Set.Icc (0 : ℝ) 1) := by
  intro u₁ _ u₂ _ heq
  have h := DFunLike.congr_fun heq ⟨0, left_mem_Icc.mpr zero_le_one⟩
  simp only [unifFlatCurve, ContinuousMap.const_apply] at h
  have h1 : (r / 8) * u₁ = (r / 8) * u₂ := by linarith
  exact mul_left_cancel₀ (by positivity) h1

private noncomputable def unifFlatProb (r : ℝ) : ProbabilityMeasure Curve :=
  mapProb (uniformIccProb 0 1 zero_lt_one) (unifFlatCurve r)
    (continuous_unifFlatCurve r).measurable

private lemma nullSingletonClass_unifFlatProb {r : ℝ} (hr : 0 < r) :
    NullSingletonClass (unifFlatProb r : Measure Curve) :=
  nullSingletonClass_mapProb_Icc zero_lt_one (unifFlatCurve r)
    (continuous_unifFlatCurve r).measurable (injOn_unifFlatCurve hr)

private lemma unifFlatProb_closedBall {r : ℝ} (hr : 0 < r) :
    (unifFlatProb r : Measure Curve) (Metric.closedBall (0 : Curve) r) = 1 := by
  refine mapProb_uniformIcc01_eq_one (continuous_unifFlatCurve r).measurable
    measurableSet_closedBall fun u hu ↦ ?_
  rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, ContinuousMap.norm_le _ hr.le]
  intro _
  simp only [unifFlatCurve, ContinuousMap.const_apply, Real.norm_eq_abs]
  rw [abs_le]
  constructor <;> nlinarith [hu.1, hu.2]

private lemma achDepth_unifFlatProb_le {j : ℕ} (hj : 1 ≤ j) {r : ℝ} (hr : 0 < r) :
    achDepth j 0 (unifFlatProb r) ≤ 1 / 4 := by
  let B : Set Curve := unifFlatCurve r '' Set.Icc (0 : ℝ) 1
  have hB_cpt : IsCompact B := isCompact_Icc.image (continuous_unifFlatCurve r)
  have hB_meas : MeasurableSet B := hB_cpt.isClosed.measurableSet
  have hPB : (unifFlatProb r : Measure Curve) B = 1 :=
    mapProb_uniformIcc01_eq_one (continuous_unifFlatCurve r).measurable hB_meas
      (Set.subset_preimage_image _ _)
  let U : Set (Fin j → Curve) := Set.univ.pi (fun _ : Fin j ↦ B)
  have hU_meas : MeasurableSet U := MeasurableSet.univ_pi fun _ ↦ hB_meas
  have hpiU : (piProb (unifFlatProb r) : Measure (Fin j → Curve)) U = 1 := by
    rw [piProb_def, Measure.pi_pi]
    exact Finset.prod_eq_one fun _ _ ↦ hPB
  have hae : ∀ᵐ xs : Fin j → Curve ∂piProb (unifFlatProb r), xs ∈ U := by
    rw [ae_iff]
    change (piProb (unifFlatProb r) : Measure (Fin j → Curve)) Uᶜ = 0
    rw [prob_compl_eq_one_sub hU_meas, hpiU, tsub_self]
  have hker : ∀ xs ∈ U, achKernel j 0 xs ≤ 1 / 4 := by
    intro xs hxs
    have hex : ∀ k : Fin j, ∃ u ∈ Set.Icc (0 : ℝ) 1, xs k = unifFlatCurve r u := fun k ↦ by
      simpa [B, eq_comm] using hxs k (Set.mem_univ k)
    choose u hu hxs_eq using hex
    have hnum : volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) ≤ r / 8 := by
      calc volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2)))
          ≤ ∫ _t in Set.Icc (0 : ℝ) 1, ((5 * r / 8 : ℝ) - r / 2) :=
            volumeReal_hullGraphBody_le_integral hj xs measurable_const measurable_const
              (convexOn_const (r / 2) (convex_Icc 0 1))
              (concaveOn_const (5 * r / 8) (convex_Icc 0 1))
              (fun k t ↦ by
                rw [hxs_eq k]
                simp only [unifFlatCurve, ContinuousMap.const_apply]
                nlinarith [(hu k).1])
              (fun k t ↦ by
                rw [hxs_eq k]
                simp only [unifFlatCurve, ContinuousMap.const_apply]
                nlinarith [(hu k).2])
              (integrableOn_const (hs := measure_Icc_lt_top.ne))
              (integrableOn_const (hs := measure_Icc_lt_top.ne))
        _ = r / 8 := by simp; ring
    have hden : r / 2 ≤ volume.real (hullGraphBody (Nat.succ_pos j) (appendCurve xs 0) :
        Set (EuclideanSpace ℝ (Fin 2))) := by
      let k₀ : Fin j := ⟨0, hj⟩
      let c₀ : ℝ := r / 2 + (r / 8) * u k₀
      have hc₀_ge : r / 2 ≤ c₀ := by dsimp [c₀]; nlinarith [(hu k₀).1]
      have hbot0 : planePt 0 0 ∈ convexHull ℝ (hullGraphSet (appendCurve xs 0)) :=
        planePt_mem_convexHull_hullGraphSet _ (Fin.last j) 0 rfl (by simp [appendCurve_def])
      have hbot1 : planePt 1 0 ∈ convexHull ℝ (hullGraphSet (appendCurve xs 0)) :=
        planePt_mem_convexHull_hullGraphSet _ (Fin.last j) 1 rfl (by simp [appendCurve_def])
      have htop0 : planePt 0 c₀ ∈ convexHull ℝ (hullGraphSet (appendCurve xs 0)) :=
        planePt_mem_convexHull_hullGraphSet _ k₀.castSucc 0 rfl
          (by simp [appendCurve_def, hxs_eq k₀, unifFlatCurve, c₀])
      have htop1 : planePt 1 c₀ ∈ convexHull ℝ (hullGraphSet (appendCurve xs 0)) :=
        planePt_mem_convexHull_hullGraphSet _ k₀.castSucc 1 rfl
          (by simp [appendCurve_def, hxs_eq k₀, unifFlatCurve, c₀])
      have hsub := volumeReal_subrect_le_hullGraphBody (Nat.succ_pos j) (appendCurve xs 0)
        hbot0 hbot1 htop0 htop1 le_rfl (by linarith) hc₀_ge
      linarith
    rw [achKernel_def, dite_eq_left hj]
    calc volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) /
          volume.real (hullGraphBody (Nat.succ_pos j) (appendCurve xs 0) :
            Set (EuclideanSpace ℝ (Fin 2)))
        ≤ (r / 8) / (r / 2) := div_le_div₀ (by positivity) hnum (half_pos hr) hden
      _ = 1 / 4 := by field_simp [hr.ne']; ring
  have hint : Integrable (achKernel j 0) (piProb (unifFlatProb r)) :=
    Integrable.of_bound (measurable_achKernel j 0).aestronglyMeasurable 1
      (ae_of_all _ fun xs ↦ by rw [Real.norm_eq_abs]; exact abs_achKernel_le_one j 0 xs)
  rw [achDepth_def]
  calc ∫ xs, achKernel j 0 xs ∂piProb (unifFlatProb r)
      ≤ ∫ _xs, (1 / 4 : ℝ) ∂piProb (unifFlatProb r) :=
        integral_mono_ae hint (integrable_const (1 / 4)) (hae.mono hker)
    _ = 1 / 4 := by simp

private noncomputable def unifTentCurve (r u : ℝ) : Curve :=
  scaledTentCurve ((r / 2) * (1 + u))

private lemma continuous_unifTentCurve (r : ℝ) : Continuous (unifTentCurve r) :=
  continuous_scaledTentCurve.comp (continuous_const.mul (continuous_const.add continuous_id))

private lemma injOn_unifTentCurve {r : ℝ} (hr : 0 < r) :
    Set.InjOn (unifTentCurve r) (Set.Icc (0 : ℝ) 1) := by
  intro u₁ _ u₂ _ heq
  have h := injOn_scaledTentCurve Set.univ (Set.mem_univ _) (Set.mem_univ _) heq
  have hr2 : r / 2 ≠ 0 := (half_pos hr).ne'
  have h1 : 1 + u₁ = 1 + u₂ := mul_left_cancel₀ hr2 h
  linarith

private noncomputable def unifTentProb (r : ℝ) : ProbabilityMeasure Curve :=
  mapProb (uniformIccProb 0 1 zero_lt_one) (unifTentCurve r)
    (continuous_unifTentCurve r).measurable

private lemma nullSingletonClass_unifTentProb {r : ℝ} (hr : 0 < r) :
    NullSingletonClass (unifTentProb r : Measure Curve) :=
  nullSingletonClass_mapProb_Icc zero_lt_one (unifTentCurve r)
    (continuous_unifTentCurve r).measurable (injOn_unifTentCurve hr)

private lemma unifTentProb_closedBall {r : ℝ} (hr : 0 < r) :
    (unifTentProb r : Measure Curve) (Metric.closedBall (0 : Curve) r) = 1 := by
  refine mapProb_uniformIcc01_eq_one (continuous_unifTentCurve r).measurable
    measurableSet_closedBall fun u hu ↦ ?_
  rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, ContinuousMap.norm_le _ hr.le]
  intro t
  simp only [unifTentCurve, scaledTentCurve_apply, Real.norm_eq_abs]
  have habs1 : |2 * (t : ℝ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  have hc_nn : 0 ≤ (r / 2) * (1 + u) := by nlinarith [hu.1]
  have h1_nn : 0 ≤ 1 - |2 * (t : ℝ) - 1| := sub_nonneg.mpr habs1
  rw [abs_mul, abs_of_nonneg hc_nn, abs_of_nonneg h1_nn]
  nlinarith [hu.1, hu.2, abs_nonneg (2 * (t : ℝ) - 1)]

private lemma achDepth_unifTentProb_eq_one {j : ℕ} (hj : 1 ≤ j) {r : ℝ} (hr : 0 < r) :
    achDepth j 0 (unifTentProb r) = 1 := by
  let B : Set Curve := unifTentCurve r '' Set.Icc (0 : ℝ) 1
  have hB_cpt : IsCompact B := isCompact_Icc.image (continuous_unifTentCurve r)
  have hB_meas : MeasurableSet B := hB_cpt.isClosed.measurableSet
  have hPB : (unifTentProb r : Measure Curve) B = 1 :=
    mapProb_uniformIcc01_eq_one (continuous_unifTentCurve r).measurable hB_meas
      (Set.subset_preimage_image _ _)
  let U : Set (Fin j → Curve) := Set.univ.pi (fun _ : Fin j ↦ B)
  have hU_meas : MeasurableSet U := MeasurableSet.univ_pi fun _ ↦ hB_meas
  have hpiU : (piProb (unifTentProb r) : Measure (Fin j → Curve)) U = 1 := by
    rw [piProb_def, Measure.pi_pi]
    exact Finset.prod_eq_one fun _ _ ↦ hPB
  have hae : (fun xs : Fin j → Curve ↦ achKernel j 0 xs) =ᵐ[piProb (unifTentProb r)]
      fun _ ↦ (1 : ℝ) := by
    have hsub : {xs : Fin j → Curve | ¬ achKernel j 0 xs = 1} ⊆ Uᶜ := by
      intro xs hne hxs
      apply hne
      have hex : ∀ k : Fin j, ∃ u ∈ Set.Icc (0 : ℝ) 1, xs k = unifTentCurve r u := fun k ↦ by
        simpa [B, eq_comm] using hxs k (Set.mem_univ k)
      choose u hu hxs_eq using hex
      have hfun : xs = fun k ↦ scaledTentCurve ((r / 2) * (1 + u k)) := funext hxs_eq
      rw [hfun]
      exact achKernel_scaledTent_zero hj fun k ↦ by nlinarith [(hu k).1]
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null hsub ?_
    rw [prob_compl_eq_one_sub hU_meas, hpiU, tsub_self]
  rw [achDepth_def, integral_congr_ae hae]
  simp

/-- For every `1 ≤ J`, `achDepth J` fails uniform continuity in `P` with respect to the
Lévy-Prokhorov distance even when restricted to non-atomic distributions (Proposition 3.1,
Section 2.2, Appendix A.2, `Robust_FSD_arxiv.tex:162-163,227,475-490`). -/
theorem not_isUniformlyContinuousOnMeasuresDepth_achDepth_nonatomic {J : ℕ} (hJ : 1 ≤ J) :
    ¬ IsUniformlyContinuousOnMeasuresDepth (achDepth J)
      {P : ProbabilityMeasure Curve | NullSingletonClass (P : Measure Curve)} := by
  intro huc
  rw [isUniformlyContinuousOnMeasuresDepth_def] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc 0 (1 / 2) (by norm_num)
  let r : ℝ := min (δ / 3) 1
  have hr_pos : 0 < r := lt_min (by positivity) zero_lt_one
  have hP1 : unifFlatProb r ∈
      {P : ProbabilityMeasure Curve | NullSingletonClass (P : Measure Curve)} :=
    nullSingletonClass_unifFlatProb hr_pos
  have hP2 : unifTentProb r ∈
      {P : ProbabilityMeasure Curve | NullSingletonClass (P : Measure Curve)} :=
    nullSingletonClass_unifTentProb hr_pos
  have hdist : levyProkhorovDist (unifFlatProb r : Measure Curve)
      (unifTentProb r : Measure Curve) < δ := by
    have hle := levyProkhorovDist_le_of_closedBall (unifFlatProb r) (unifTentProb r) hr_pos.le
      (unifFlatProb_closedBall hr_pos) (unifTentProb_closedBall hr_pos)
    have hr_le : r ≤ δ / 3 := min_le_left _ _
    linarith
  have hdiff := hδ (unifFlatProb r) hP1 (unifTentProb r) hP2 hdist
  have h1 : achDepth J 0 (unifFlatProb r) ≤ 1 / 4 := achDepth_unifFlatProb_le hJ hr_pos
  have h2 : achDepth J 0 (unifTentProb r) = 1 := achDepth_unifTentProb_eq_one hJ hr_pos
  rw [h2] at hdiff
  linarith [(abs_sub_lt_iff.mp hdiff).2]

/-- For every `1 ≤ J`, `avgAchDepth J` fails uniform continuity in `P` with respect to the
Lévy-Prokhorov distance even when restricted to non-atomic distributions (Proposition 3.1,
Section 2.2, Appendix A.2, `Robust_FSD_arxiv.tex:162-163,227,475-490`). -/
theorem not_isUniformlyContinuousOnMeasuresDepth_avgAchDepth_nonatomic {J : ℕ} (hJ : 1 ≤ J) :
    ¬ IsUniformlyContinuousOnMeasuresDepth (avgAchDepth J)
      {P : ProbabilityMeasure Curve | NullSingletonClass (P : Measure Curve)} := by
  intro huc
  rw [isUniformlyContinuousOnMeasuresDepth_def] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc 0 (1 / 2) (by norm_num)
  let r : ℝ := min (δ / 3) 1
  have hr_pos : 0 < r := lt_min (by positivity) zero_lt_one
  have hP1 : unifFlatProb r ∈
      {P : ProbabilityMeasure Curve | NullSingletonClass (P : Measure Curve)} :=
    nullSingletonClass_unifFlatProb hr_pos
  have hP2 : unifTentProb r ∈
      {P : ProbabilityMeasure Curve | NullSingletonClass (P : Measure Curve)} :=
    nullSingletonClass_unifTentProb hr_pos
  have hdist : levyProkhorovDist (unifFlatProb r : Measure Curve)
      (unifTentProb r : Measure Curve) < δ := by
    have hle := levyProkhorovDist_le_of_closedBall (unifFlatProb r) (unifTentProb r) hr_pos.le
      (unifFlatProb_closedBall hr_pos) (unifTentProb_closedBall hr_pos)
    have hr_le : r ≤ δ / 3 := min_le_left _ _
    linarith
  have hdiff := hδ (unifFlatProb r) hP1 (unifTentProb r) hP2 hdist
  have h1 : avgAchDepth J 0 (unifFlatProb r) ≤ 1 / 4 := by
    rw [avgAchDepth_def]
    have hsum : ∑ j ∈ Finset.Icc 1 J, achDepth j 0 (unifFlatProb r) ≤
        ∑ _j ∈ Finset.Icc 1 J, (1 / 4 : ℝ) :=
      Finset.sum_le_sum fun j hj ↦ achDepth_unifFlatProb_le (Finset.mem_Icc.mp hj).1 hr_pos
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum
    have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
    calc (J : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 J, achDepth j 0 (unifFlatProb r)
        ≤ (J : ℝ)⁻¹ * ((J : ℝ) * (1 / 4)) := by gcongr
      _ = 1 / 4 := by field_simp [hJ_pos.ne']
  have h2 : avgAchDepth J 0 (unifTentProb r) = 1 := by
    rw [avgAchDepth_def]
    have hterm : ∀ j ∈ Finset.Icc 1 J, achDepth j 0 (unifTentProb r) = 1 := fun j hj ↦
      achDepth_unifTentProb_eq_one (Finset.mem_Icc.mp hj).1 hr_pos
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, mul_one, inv_mul_cancel₀ (Nat.cast_pos.mpr hJ).ne']
  rw [h2] at hdiff
  linarith [(abs_sub_lt_iff.mp hdiff).2]

end Papers.arxiv_1910_04085

end
