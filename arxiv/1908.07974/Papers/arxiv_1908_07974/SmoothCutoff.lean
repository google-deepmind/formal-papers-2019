module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Okyere, J. D. Ankamah, A. K. Hunkpe, D.
   Mensah, "Deterministic Epidemic Models For Ebola Infection With Time-dependent Controls",
   arXiv:1908.07974v2, https://arxiv.org/abs/1908.07974v2. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Smooth $C^1$ Box Cutoffs on $\mathbb{R}$ and Euclidean Spaces

This module defines a smooth $C^1$ cubic-Hermite clamp `smoothClamp` on `ℝ` and its coordinatewise
extension `boxCutoff` on `EuclideanSpace ℝ (Fin d)`, equal to the identity on `[-R, R]^d` and
globally bounded in value and Jacobian, enabling local-to-global reductions for finite-horizon
optimal control on compact invariant boxes.

## Main declarations

- `Papers.arxiv_1908_07974.smoothClamp`, `Papers.arxiv_1908_07974.smoothClampDeriv`: smooth
  $C^1$ cubic-Hermite cutoff on `ℝ` and its continuous derivative.
- `Papers.arxiv_1908_07974.contDiff_smoothClamp`: global $C^1$ regularity of `smoothClamp R`.
- `Papers.arxiv_1908_07974.boxCutoff`: coordinatewise $C^1$ box cutoff on
  `EuclideanSpace ℝ (Fin d)`.
- `Papers.arxiv_1908_07974.contDiff_boxCutoff`,
  `Papers.arxiv_1908_07974.opNorm_fderiv_boxCutoff_le`: global $C^1$ regularity and unit
  operator-norm Jacobian bound for `boxCutoff R`.

## Source correspondence

Smooth box-truncation infrastructure supporting the Pontryagin optimality systems of Theorems 1–5
in E. Okyere, J. D. Ankamah, A. K. Hunkpe, and D. Mensah, *Deterministic Epidemic Models For Ebola
Infection With Time-dependent Controls* (`arXiv:1908.07974v2`).
-/

public section

open Filter Set TopologicalSpace
open scoped Topology

namespace Papers.arxiv_1908_07974

/-- Smooth $C^1$ cubic-Hermite clamp on `ℝ` equal to `x` on `[-R, R]` and constant outside
`[-R - 1, R + 1]`. -/
noncomputable def smoothClamp (R x : ℝ) : ℝ :=
  if x ≤ -R - 1 then -R - 1 / 3
  else if x < -R then -R - (-R - x) + (-R - x) ^ 2 - (1 / 3 : ℝ) * (-R - x) ^ 3
  else if x ≤ R then x
  else if x < R + 1 then R + (x - R) - (x - R) ^ 2 + (1 / 3 : ℝ) * (x - R) ^ 3
  else R + 1 / 3

/-- Continuous derivative of `smoothClamp R`. -/
noncomputable def smoothClampDeriv (R x : ℝ) : ℝ :=
  if x ≤ -R - 1 then 0
  else if x < -R then (1 - (-R - x)) ^ 2
  else if x ≤ R then 1
  else if x < R + 1 then (1 - (x - R)) ^ 2
  else 0

/-- On `[-R, R]`, `smoothClamp R x = x`. -/
lemma smoothClamp_eq_of_mem_Icc {R x : ℝ} (hx : x ∈ Icc (-R) R) :
    smoothClamp R x = x := by
  have h1 : ¬ x ≤ -R - 1 := by linarith [hx.1]
  have h2 : ¬ x < -R := not_lt.mpr hx.1
  simp [smoothClamp, h1, h2, hx.2]

/-- On `[-R, R]`, `smoothClampDeriv R x = 1`. -/
lemma smoothClampDeriv_eq_of_mem_Icc {R x : ℝ} (hx : x ∈ Icc (-R) R) :
    smoothClampDeriv R x = 1 := by
  have h1 : ¬ x ≤ -R - 1 := by linarith [hx.1]
  have h2 : ¬ x < -R := not_lt.mpr hx.1
  simp [smoothClampDeriv, h1, h2, hx.2]

/-- Global range bound `smoothClamp R x ∈ [-R - 1 / 3, R + 1 / 3]` for `0 ≤ R`. -/
lemma smoothClamp_mem_Icc {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    smoothClamp R x ∈ Icc (-R - 1 / 3) (R + 1 / 3) := by
  by_cases h1 : x ≤ -R - 1
  · simp only [smoothClamp, h1, ↓reduceIte, mem_Icc]; constructor <;> linarith
  by_cases h2 : x < -R
  · simp only [smoothClamp, h1, h2, ↓reduceIte, mem_Icc]
    have ht0 : 0 ≤ -R - x := by linarith
    have ht1 : -R - x ≤ 1 := by linarith
    have hpoly : 0 ≤ -R - x - (-R - x) ^ 2 + (1 / 3 : ℝ) * (-R - x) ^ 3 := by
      nlinarith [sq_nonneg (-R - x)]
    have hpoly_le : -R - x - (-R - x) ^ 2 + (1 / 3 : ℝ) * (-R - x) ^ 3 ≤ 1 / 3 := by
      have hfac : (1 / 3 : ℝ) - (-R - x - (-R - x) ^ 2 + (1 / 3 : ℝ) * (-R - x) ^ 3) =
          (1 / 3 : ℝ) * (1 - (-R - x)) ^ 3 := by ring
      have hcube : 0 ≤ (1 - (-R - x)) ^ 3 := pow_nonneg (by linarith) 3
      linarith
    constructor <;> linarith
  by_cases h3 : x ≤ R
  · simp only [smoothClamp, h1, h2, h3, ↓reduceIte, mem_Icc]; constructor <;> linarith
  by_cases h4 : x < R + 1
  · simp only [smoothClamp, h1, h2, h3, h4, ↓reduceIte, mem_Icc]
    have ht0 : 0 ≤ x - R := by linarith
    have ht1 : x - R ≤ 1 := by linarith
    have hpoly : 0 ≤ x - R - (x - R) ^ 2 + (1 / 3 : ℝ) * (x - R) ^ 3 := by
      nlinarith [sq_nonneg (x - R)]
    have hpoly_le : x - R - (x - R) ^ 2 + (1 / 3 : ℝ) * (x - R) ^ 3 ≤ 1 / 3 := by
      have hfac : (1 / 3 : ℝ) - (x - R - (x - R) ^ 2 + (1 / 3 : ℝ) * (x - R) ^ 3) =
          (1 / 3 : ℝ) * (1 - (x - R)) ^ 3 := by ring
      have hcube : 0 ≤ (1 - (x - R)) ^ 3 := pow_nonneg (by linarith) 3
      linarith
    constructor <;> linarith
  · simp only [smoothClamp, h1, h2, h3, h4, ↓reduceIte, mem_Icc]; constructor <;> linarith

/-- Global derivative bound `smoothClampDeriv R x ∈ [0, 1]`. -/
lemma smoothClampDeriv_mem_Icc (R x : ℝ) :
    smoothClampDeriv R x ∈ Icc (0 : ℝ) 1 := by
  by_cases h1 : x ≤ -R - 1
  · simp [smoothClampDeriv, h1]
  by_cases h2 : x < -R
  · simp only [smoothClampDeriv, h1, h2, ↓reduceIte, mem_Icc]
    refine ⟨sq_nonneg _, ?_⟩
    have h0 : 0 ≤ 1 - (-R - x) := by linarith
    have hle : 1 - (-R - x) ≤ 1 := by linarith
    nlinarith
  by_cases h3 : x ≤ R
  · simp [smoothClampDeriv, h1, h2, h3]
  by_cases h4 : x < R + 1
  · simp only [smoothClampDeriv, h1, h2, h3, h4, ↓reduceIte, mem_Icc]
    refine ⟨sq_nonneg _, ?_⟩
    have h0 : 0 ≤ 1 - (x - R) := by linarith
    have hle : 1 - (x - R) ≤ 1 := by linarith
    nlinarith
  · simp [smoothClampDeriv, h1, h2, h3, h4]

private lemma hasDerivAt_rightRamp (R x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ R + (s - R) - (s - R) ^ 2 + (1 / 3 : ℝ) * (s - R) ^ 3)
      ((1 - (x - R)) ^ 2) x := by
  have hsub : HasDerivAt (fun s : ℝ ↦ s - R) 1 x := (hasDerivAt_id x).sub_const R
  have hp2 : HasDerivAt (fun s : ℝ ↦ (s - R) ^ 2) (2 * (x - R) ^ 1 * 1) x := hsub.pow 2
  have hp3 : HasDerivAt (fun s : ℝ ↦ (s - R) ^ 3) (3 * (x - R) ^ 2 * 1) x := hsub.pow 3
  refine (((hasDerivAt_const x R).add hsub).sub hp2 |>.add
    (hp3.const_mul (1 / 3 : ℝ))).congr_deriv ?_
  ring

private lemma hasDerivAt_leftRamp (R x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -R - (-R - s) + (-R - s) ^ 2 - (1 / 3 : ℝ) * (-R - s) ^ 3)
      ((1 - (-R - x)) ^ 2) x := by
  have hsub : HasDerivAt (fun s : ℝ ↦ -R - s) (-1) x := (hasDerivAt_id x).const_sub (-R)
  have hp2 : HasDerivAt (fun s : ℝ ↦ (-R - s) ^ 2) (2 * (-R - x) ^ 1 * (-1)) x := hsub.pow 2
  have hp3 : HasDerivAt (fun s : ℝ ↦ (-R - s) ^ 3) (3 * (-R - x) ^ 2 * (-1)) x := hsub.pow 3
  refine (((hasDerivAt_const x (-R)).sub hsub).add hp2 |>.sub
    (hp3.const_mul (1 / 3 : ℝ))).congr_deriv ?_
  ring

private lemma hasDerivAt_of_left_right {f fL fR : ℝ → ℝ} {f' x : ℝ}
    (hfL : HasDerivAt fL f' x) (hfR : HasDerivAt fR f' x)
    (heqL : f =ᶠ[𝓝[≤] x] fL) (heqR : f =ᶠ[𝓝[≥] x] fR) :
    HasDerivAt f f' x := by
  have hL : HasDerivWithinAt f f' (Iic x) x :=
    hfL.hasDerivWithinAt.congr_of_eventuallyEq heqL (heqL.self_of_nhdsWithin le_rfl)
  have hR : HasDerivWithinAt f f' (Ici x) x :=
    hfR.hasDerivWithinAt.congr_of_eventuallyEq heqR (heqR.self_of_nhdsWithin le_rfl)
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]
  exact hL.union hR

private lemma continuousAt_of_left_right {g gL gR : ℝ → ℝ} {x : ℝ}
    (hgL : ContinuousAt gL x) (hgR : ContinuousAt gR x)
    (heqL : g =ᶠ[𝓝[≤] x] gL) (heqR : g =ᶠ[𝓝[≥] x] gR) :
    ContinuousAt g x := by
  have hL : ContinuousWithinAt g (Iic x) x :=
    hgL.continuousWithinAt.congr_of_eventuallyEq heqL (heqL.self_of_nhdsWithin le_rfl)
  have hR : ContinuousWithinAt g (Ici x) x :=
    hgR.continuousWithinAt.congr_of_eventuallyEq heqR (heqR.self_of_nhdsWithin le_rfl)
  rw [← continuousWithinAt_univ, ← Iic_union_Ici]
  exact hL.union hR

private lemma smoothClamp_eq_leftRamp_of_mem_Icc {R s : ℝ} (hR : 0 ≤ R)
    (hs : s ∈ Icc (-R - 1) (-R)) :
    smoothClamp R s = -R - (-R - s) + (-R - s) ^ 2 - (1 / 3 : ℝ) * (-R - s) ^ 3 := by
  by_cases h1 : s ≤ -R - 1
  · have hEq : s = -R - 1 := le_antisymm h1 hs.1
    subst hEq; simp only [smoothClamp, le_refl, ↓reduceIte]; ring
  by_cases h2 : s < -R
  · simp [smoothClamp, h1, h2]
  · have hEq : s = -R := le_antisymm hs.2 (not_lt.mp h2)
    have hle : -R ≤ R := by linarith
    subst hEq; simp only [smoothClamp, h1, h2, hle, ↓reduceIte]; ring

private lemma smoothClamp_eq_rightRamp_of_mem_Icc {R s : ℝ} (hR : 0 ≤ R)
    (hs : s ∈ Icc R (R + 1)) :
    smoothClamp R s = R + (s - R) - (s - R) ^ 2 + (1 / 3 : ℝ) * (s - R) ^ 3 := by
  have h1 : ¬ s ≤ -R - 1 := by linarith [hs.1]
  have h2 : ¬ s < -R := by linarith [hs.1]
  by_cases h3 : s ≤ R
  · have hEq : s = R := le_antisymm h3 hs.1
    subst hEq; simp only [smoothClamp, h1, h2, le_refl, ↓reduceIte]; ring
  by_cases h4 : s < R + 1
  · simp [smoothClamp, h1, h2, h3, h4]
  · have hEq : s = R + 1 := le_antisymm hs.2 (not_lt.mp h4)
    subst hEq; simp only [smoothClamp, h1, h2, h3, h4, ↓reduceIte]; ring

private lemma smoothClampDeriv_eq_leftRamp_of_mem_Icc {R s : ℝ} (hR : 0 ≤ R)
    (hs : s ∈ Icc (-R - 1) (-R)) :
    smoothClampDeriv R s = (1 - (-R - s)) ^ 2 := by
  by_cases h1 : s ≤ -R - 1
  · have hEq : s = -R - 1 := le_antisymm h1 hs.1
    subst hEq; simp only [smoothClampDeriv, le_refl, ↓reduceIte]; ring
  by_cases h2 : s < -R
  · simp [smoothClampDeriv, h1, h2]
  · have hEq : s = -R := le_antisymm hs.2 (not_lt.mp h2)
    have hle : -R ≤ R := by linarith
    subst hEq; simp only [smoothClampDeriv, h1, h2, hle, ↓reduceIte]; ring

private lemma smoothClampDeriv_eq_rightRamp_of_mem_Icc {R s : ℝ} (hR : 0 ≤ R)
    (hs : s ∈ Icc R (R + 1)) :
    smoothClampDeriv R s = (1 - (s - R)) ^ 2 := by
  have h1 : ¬ s ≤ -R - 1 := by linarith [hs.1]
  have h2 : ¬ s < -R := by linarith [hs.1]
  by_cases h3 : s ≤ R
  · have hEq : s = R := le_antisymm h3 hs.1
    subst hEq; simp only [smoothClampDeriv, h1, h2, le_refl, ↓reduceIte]; ring
  by_cases h4 : s < R + 1
  · simp [smoothClampDeriv, h1, h2, h3, h4]
  · have hEq : s = R + 1 := le_antisymm hs.2 (not_lt.mp h4)
    subst hEq; simp only [smoothClampDeriv, h1, h2, h3, h4, ↓reduceIte]; ring

/-- `smoothClamp R` is differentiable everywhere with derivative `smoothClampDeriv R`. -/
lemma hasDerivAt_smoothClamp {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    HasDerivAt (smoothClamp R) (smoothClampDeriv R x) x := by
  by_cases h1 : x < -R - 1
  · have hval : smoothClampDeriv R x = 0 := by simp [smoothClampDeriv, h1.le]
    rw [hval]
    refine (hasDerivAt_const x (-R - 1 / 3)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h1] with s hs
    simp [smoothClamp, hs.le]
  push Not at h1
  rcases eq_or_lt_of_le h1 with rfl | h1_lt
  · have hval : smoothClampDeriv R (-R - 1) = 0 := by simp [smoothClampDeriv]
    rw [hval]
    refine hasDerivAt_of_left_right (hasDerivAt_const (-R - 1) (-R - 1 / 3))
      ((hasDerivAt_leftRamp R (-R - 1)).congr_deriv (by ring)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≤ -R - 1)
      simp [smoothClamp, hs]
    · filter_upwards [Icc_mem_nhdsGE (show -R - 1 < -R by linarith)] with s hs
      exact smoothClamp_eq_leftRamp_of_mem_Icc hR hs
  by_cases h2 : x < -R
  · have hval : smoothClampDeriv R x = (1 - (-R - x)) ^ 2 := by
      simp [smoothClampDeriv, not_le.mpr h1_lt, h2]
    rw [hval]
    refine (hasDerivAt_leftRamp R x).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h1_lt h2] with s hs
    simp [smoothClamp, not_le.mpr hs.1, hs.2]
  push Not at h2
  rcases eq_or_lt_of_le h2 with rfl | h2_lt
  · have hval : smoothClampDeriv R (-R) = 1 :=
      smoothClampDeriv_eq_of_mem_Icc ⟨le_rfl, by linarith⟩
    rw [hval]
    rcases eq_or_lt_of_le hR with rfl | hR_pos
    · have h0L : -0 - 1 < (-0 : ℝ) := by norm_num
      have h0R : (-0 : ℝ) < -0 + 1 := by norm_num
      refine hasDerivAt_of_left_right ((hasDerivAt_leftRamp 0 (-0)).congr_deriv (by ring))
        ((hasDerivAt_rightRamp 0 (-0)).congr_deriv (by ring)) ?_ ?_
      · filter_upwards [Icc_mem_nhdsLE h0L] with s hs
        exact smoothClamp_eq_leftRamp_of_mem_Icc le_rfl hs
      · filter_upwards [Icc_mem_nhdsGE h0R] with s hs
        exact smoothClamp_eq_rightRamp_of_mem_Icc le_rfl (by simpa using hs)
    · refine hasDerivAt_of_left_right ((hasDerivAt_leftRamp R (-R)).congr_deriv (by ring))
        (hasDerivAt_id (-R)) ?_ ?_
      · filter_upwards [Icc_mem_nhdsLE (show -R - 1 < -R by linarith)] with s hs
        exact smoothClamp_eq_leftRamp_of_mem_Icc hR hs
      · filter_upwards [Icc_mem_nhdsGE (show -R < R by linarith)] with s hs
        exact smoothClamp_eq_of_mem_Icc hs
  by_cases h3 : x < R
  · have hval : smoothClampDeriv R x = 1 :=
      smoothClampDeriv_eq_of_mem_Icc ⟨h2_lt.le, h3.le⟩
    rw [hval]
    refine (hasDerivAt_id x).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h2_lt h3] with s hs
    exact smoothClamp_eq_of_mem_Icc ⟨hs.1.le, hs.2.le⟩
  push Not at h3
  rcases eq_or_lt_of_le h3 with rfl | h3_lt
  · have hval : smoothClampDeriv R R = 1 :=
      smoothClampDeriv_eq_of_mem_Icc ⟨by linarith, le_rfl⟩
    rw [hval]
    refine hasDerivAt_of_left_right (hasDerivAt_id R)
      ((hasDerivAt_rightRamp R R).congr_deriv (by ring)) ?_ ?_
    · filter_upwards [Icc_mem_nhdsLE (show -R < R by linarith)] with s hs
      exact smoothClamp_eq_of_mem_Icc hs
    · filter_upwards [Icc_mem_nhdsGE (show R < R + 1 by linarith)] with s hs
      exact smoothClamp_eq_rightRamp_of_mem_Icc hR hs
  by_cases h4 : x < R + 1
  · have h1' : ¬ x ≤ -R - 1 := by linarith
    have h2' : ¬ x < -R := by linarith
    have h3' : ¬ x ≤ R := not_le.mpr h3_lt
    have hval : smoothClampDeriv R x = (1 - (x - R)) ^ 2 := by
      simp [smoothClampDeriv, h1', h2', h3', h4]
    rw [hval]
    refine (hasDerivAt_rightRamp R x).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h3_lt h4] with s hs
    have hs1 : ¬ s ≤ -R - 1 := by linarith [hs.1]
    have hs2 : ¬ s < -R := by linarith [hs.1]
    simp [smoothClamp, hs1, hs2, not_le.mpr hs.1, hs.2]
  push Not at h4
  have h1' : ¬ x ≤ -R - 1 := by linarith
  have h2' : ¬ x < -R := by linarith
  have h3' : ¬ x ≤ R := by linarith
  rcases eq_or_lt_of_le h4 with rfl | h4_lt
  · have hval : smoothClampDeriv R (R + 1) = 0 := by
      simp [smoothClampDeriv, h1', h2', h3']
    rw [hval]
    refine hasDerivAt_of_left_right
      ((hasDerivAt_rightRamp R (R + 1)).congr_deriv (by ring))
      (hasDerivAt_const (R + 1) (R + 1 / 3)) ?_ ?_
    · filter_upwards [Icc_mem_nhdsLE (show R < R + 1 by linarith)] with s hs
      exact smoothClamp_eq_rightRamp_of_mem_Icc hR hs
    · filter_upwards [self_mem_nhdsWithin] with s (hs : R + 1 ≤ s)
      have hs1 : ¬ s ≤ -R - 1 := by linarith
      have hs2 : ¬ s < -R := by linarith
      have hs3 : ¬ s ≤ R := by linarith
      simp [smoothClamp, hs1, hs2, hs3, not_lt.mpr hs]
  · have hval : smoothClampDeriv R x = 0 := by
      simp [smoothClampDeriv, h1', h2', h3', not_lt.mpr h4]
    rw [hval]
    refine (hasDerivAt_const x (R + 1 / 3)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h4_lt] with s (hs : R + 1 < s)
    have hs1 : ¬ s ≤ -R - 1 := by linarith
    have hs2 : ¬ s < -R := by linarith
    have hs3 : ¬ s ≤ R := by linarith
    simp [smoothClamp, hs1, hs2, hs3, not_lt.mpr hs.le]

/-- `smoothClampDeriv R` is continuous everywhere for `0 ≤ R`. -/
lemma continuous_smoothClampDeriv {R : ℝ} (hR : 0 ≤ R) :
    Continuous (smoothClampDeriv R) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hcontL : Continuous (fun s : ℝ ↦ (1 - (-R - s)) ^ 2) := by fun_prop
  have hcontR : Continuous (fun s : ℝ ↦ (1 - (s - R)) ^ 2) := by fun_prop
  by_cases h1 : x < -R - 1
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds h1] with s hs
    simp [smoothClampDeriv, hs.le]
  push Not at h1
  rcases eq_or_lt_of_le h1 with rfl | h1_lt
  · refine continuousAt_of_left_right (continuousAt_const (y := (0 : ℝ))) hcontL.continuousAt ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≤ -R - 1)
      simp [smoothClampDeriv, hs]
    · filter_upwards [Icc_mem_nhdsGE (show -R - 1 < -R by linarith)] with s hs
      exact smoothClampDeriv_eq_leftRamp_of_mem_Icc hR hs
  by_cases h2 : x < -R
  · refine hcontL.continuousAt.congr ?_
    filter_upwards [Ioo_mem_nhds h1_lt h2] with s hs
    simp [smoothClampDeriv, not_le.mpr hs.1, hs.2]
  push Not at h2
  rcases eq_or_lt_of_le h2 with rfl | h2_lt
  · rcases eq_or_lt_of_le hR with rfl | hR_pos
    · have h0L : -0 - 1 < (-0 : ℝ) := by norm_num
      have h0R : (-0 : ℝ) < -0 + 1 := by norm_num
      refine continuousAt_of_left_right hcontL.continuousAt hcontR.continuousAt ?_ ?_
      · filter_upwards [Icc_mem_nhdsLE h0L] with s hs
        exact smoothClampDeriv_eq_leftRamp_of_mem_Icc le_rfl hs
      · filter_upwards [Icc_mem_nhdsGE h0R] with s hs
        exact smoothClampDeriv_eq_rightRamp_of_mem_Icc le_rfl (by simpa using hs)
    · refine continuousAt_of_left_right hcontL.continuousAt
        (continuousAt_const (y := (1 : ℝ))) ?_ ?_
      · filter_upwards [Icc_mem_nhdsLE (show -R - 1 < -R by linarith)] with s hs
        exact smoothClampDeriv_eq_leftRamp_of_mem_Icc hR hs
      · filter_upwards [Icc_mem_nhdsGE (show -R < R by linarith)] with s hs
        exact smoothClampDeriv_eq_of_mem_Icc hs
  by_cases h3 : x < R
  · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [Ioo_mem_nhds h2_lt h3] with s hs
    exact (smoothClampDeriv_eq_of_mem_Icc ⟨hs.1.le, hs.2.le⟩).symm
  push Not at h3
  rcases eq_or_lt_of_le h3 with rfl | h3_lt
  · refine continuousAt_of_left_right (continuousAt_const (y := (1 : ℝ))) hcontR.continuousAt ?_ ?_
    · filter_upwards [Icc_mem_nhdsLE (show -R < R by linarith)] with s hs
      exact smoothClampDeriv_eq_of_mem_Icc hs
    · filter_upwards [Icc_mem_nhdsGE (show R < R + 1 by linarith)] with s hs
      exact smoothClampDeriv_eq_rightRamp_of_mem_Icc hR hs
  by_cases h4 : x < R + 1
  · refine hcontR.continuousAt.congr ?_
    filter_upwards [Ioo_mem_nhds h3_lt h4] with s hs
    have hs1 : ¬ s ≤ -R - 1 := by linarith [hs.1]
    have hs2 : ¬ s < -R := by linarith [hs.1]
    simp [smoothClampDeriv, hs1, hs2, not_le.mpr hs.1, hs.2]
  push Not at h4
  rcases eq_or_lt_of_le h4 with rfl | h4_lt
  · refine continuousAt_of_left_right hcontR.continuousAt (continuousAt_const (y := (0 : ℝ))) ?_ ?_
    · filter_upwards [Icc_mem_nhdsLE (show R < R + 1 by linarith)] with s hs
      exact smoothClampDeriv_eq_rightRamp_of_mem_Icc hR hs
    · filter_upwards [self_mem_nhdsWithin] with s (hs : R + 1 ≤ s)
      have hs1 : ¬ s ≤ -R - 1 := by linarith
      have hs2 : ¬ s < -R := by linarith
      have hs3 : ¬ s ≤ R := by linarith
      simp [smoothClampDeriv, hs1, hs2, hs3, not_lt.mpr hs]
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Ioi_mem_nhds h4_lt] with s (hs : R + 1 < s)
    have hs1 : ¬ s ≤ -R - 1 := by linarith
    have hs2 : ¬ s < -R := by linarith
    have hs3 : ¬ s ≤ R := by linarith
    simp [smoothClampDeriv, hs1, hs2, hs3, not_lt.mpr hs.le]

/-- `smoothClamp R` is `C^1` on `ℝ` when `0 ≤ R`. -/
lemma contDiff_smoothClamp {R : ℝ} (hR : 0 ≤ R) : ContDiff ℝ 1 (smoothClamp R) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_smoothClamp hR x).differentiableAt, ?_⟩
  have heq : deriv (smoothClamp R) = smoothClampDeriv R :=
    funext fun x ↦ (hasDerivAt_smoothClamp hR x).deriv
  rw [heq]
  exact continuous_smoothClampDeriv hR

/-- Coordinatewise smooth $C^1$ box cutoff on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def boxCutoff {d : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun k ↦ smoothClamp R (x k)

@[simp]
lemma boxCutoff_apply {d : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    boxCutoff R x k = smoothClamp R (x k) := rfl

/-- On `[-R, R]^d`, `boxCutoff R x = x`. -/
lemma boxCutoff_eq_of_mem_box {d : ℕ} {R : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ k, x k ∈ Icc (-R) R) : boxCutoff R x = x := by
  ext k; exact smoothClamp_eq_of_mem_Icc (hx k)

/-- Global box range `boxCutoff R x k ∈ [-R - 1 / 3, R + 1 / 3]` for `0 ≤ R`. -/
lemma boxCutoff_mem_box {d : ℕ} {R : ℝ} (hR : 0 ≤ R) (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    boxCutoff R x k ∈ Icc (-R - 1 / 3) (R + 1 / 3) :=
  smoothClamp_mem_Icc hR (x k)

/-- `boxCutoff R` is `C^1` on `EuclideanSpace ℝ (Fin d)` when `0 ≤ R`. -/
lemma contDiff_boxCutoff {d : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    ContDiff ℝ 1 (boxCutoff R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := by
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearEquiv
  have heq : (boxCutoff R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      e.symm ∘ fun x : EuclideanSpace ℝ (Fin d) ↦ fun k : Fin d ↦ smoothClamp R (e x k) := rfl
  rw [heq]
  refine e.symm.contDiff.comp ?_
  rw [contDiff_pi]
  intro k
  have hk : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ e x k) :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) k).contDiff.comp e.contDiff
  exact (contDiff_smoothClamp hR).comp hk

/-- Coordinate action of `fderiv ℝ (boxCutoff R) x`. -/
lemma fderiv_boxCutoff_apply {d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (x v : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    fderiv ℝ (boxCutoff R) x v k = smoothClampDeriv R (x k) * v k := by
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearEquiv
  let projK : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) k).comp e.toContinuousLinearMap
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ boxCutoff R y k)
      (projK.comp (fderiv ℝ (boxCutoff R) x)) x :=
    projK.hasFDerivAt.comp x
      ((contDiff_boxCutoff hR).differentiable one_ne_zero x).hasFDerivAt
  have hcoord : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ smoothClamp R (projK y))
      ((smoothClampDeriv R (x k)) • projK) x :=
    (hasDerivAt_smoothClamp hR (projK x)).comp_hasFDerivAt (x := x) projK.hasFDerivAt
  have huniq := hcomp.unique hcoord
  have happ := DFunLike.congr_fun huniq v
  simpa [projK, e, smul_eq_mul] using happ

/-- Operator norm bound `‖fderiv ℝ (boxCutoff R) x‖ ≤ 1` for `0 ≤ R`. -/
lemma opNorm_fderiv_boxCutoff_le {d : ℕ} {R : ℝ} (hR : 0 ≤ R) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (boxCutoff R) x‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [fderiv_boxCutoff_apply hR, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_pow]
  have hd := smoothClampDeriv_mem_Icc R (x k)
  have habs : |smoothClampDeriv R (x k)| ≤ 1 := abs_le.mpr ⟨by linarith [hd.1], hd.2⟩
  have hsq : |smoothClampDeriv R (x k)| ^ 2 ≤ 1 := by
    nlinarith [abs_nonneg (smoothClampDeriv R (x k))]
  nlinarith [sq_nonneg |v k|]

/-- On the open box `(-R, R)^d`, `fderiv ℝ (boxCutoff R) x = id`. -/
lemma fderiv_boxCutoff_eq_id_of_mem_Ioo_box {d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ k, x k ∈ Ioo (-R) R) :
    fderiv ℝ (boxCutoff R) x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  ext v k
  rw [fderiv_boxCutoff_apply hR,
    smoothClampDeriv_eq_of_mem_Icc ⟨(hx k).1.le, (hx k).2.le⟩, one_mul]
  rfl

end Papers.arxiv_1908_07974
