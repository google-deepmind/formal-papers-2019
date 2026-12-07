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

public import Papers.arxiv_1908_07974.EpidemicModels

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Probability-Simplex Invariance for Controlled SIR & SEIR Models

This module establishes total population conservation (`sum = 1`) and `[0, 1]^3` / `[0, 1]^4`
probability-simplex forward invariance for controlled Carathéodory SIR and SEIR trajectories of E.
Okyere, J. D. Ankamah, A. K. Hunkpe, and D. Mensah (`arXiv:1908.07974v2`):

- Total proportion conservation (`s(t) + i(t) + r(t) = 1` and `s(t) + e(t) + i(t) + r(t) = 1`)
  along controlled Carathéodory SIR and SEIR trajectories
  (`isCaratheodorySIRTraj_sum_eq_one`, `isCaratheodorySEIRTraj_sum_eq_one`).
- Forward invariance of `[0, 1]^3` and `[0, 1]^4` for controlled Carathéodory SIR and SEIR
  trajectories starting in the probability simplex (`mem_box_of_isCaratheodorySIRTraj`,
  `mem_box_of_isCaratheodorySEIRTraj`).

## Main declarations

- `Papers.arxiv_1908_07974.isCaratheodorySIRTraj_sum_eq_one`,
  `Papers.arxiv_1908_07974.mem_box_of_isCaratheodorySIRTraj`.
- `Papers.arxiv_1908_07974.isCaratheodorySEIRTraj_sum_eq_one`,
  `Papers.arxiv_1908_07974.mem_box_of_isCaratheodorySEIRTraj`.

## Source correspondence

State-space simplex conservation and nonnegativity for the controlled systems `(5)`, `(14)`, `(23)`,
`(29)`, and `(35)` in `arXiv:1908.07974v2`.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace Papers.arxiv_1908_07974

/-! ### Integrability Helpers for Controlled SIR & SEIR Vector Fields -/

/-- Integrability of the controlled SIR vector field along a continuous path with `[0, 1]`-valued
measurable controls on `[a, b]`. -/
lemma integrableOn_sirControlledField {ν δ a b : ℝ}
    {u₁ u₂ : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx_cont : ContinuousOn x (Icc a b))
    (hu₁ : AEStronglyMeasurable u₁ (volume.restrict (Icc a b)))
    (hu₂ : AEStronglyMeasurable u₂ (volume.restrict (Icc a b)))
    (hu_bnd : ∀ t ∈ Icc a b, u₁ t ∈ Icc (0 : ℝ) 1 ∧ u₂ t ∈ Icc (0 : ℝ) 1) :
    IntegrableOn (fun τ ↦ sirControlledField ν δ (x τ) (u₁ τ) (u₂ τ)) (Icc a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
  let B : ℝ := (|ν| * C ^ 2 + C) + (|ν| * C ^ 2 + |δ| * C + C) + (|δ| * C + C + C)
  have hbd : ∀ τ ∈ Icc a b, ‖sirControlledField ν δ (x τ) (u₁ τ) (u₂ τ)‖ ≤ B := by
    intro τ hτ
    have hx0 : |x τ 0| ≤ C := by
      have h0 := PiLp.norm_apply_le (x τ) 0; rw [Real.norm_eq_abs] at h0; exact h0.trans (hC τ hτ)
    have hx1 : |x τ 1| ≤ C := by
      have h1 := PiLp.norm_apply_le (x τ) 1; rw [Real.norm_eq_abs] at h1; exact h1.trans (hC τ hτ)
    have hu1_b : |u₁ τ| ≤ 1 := abs_le.mpr ⟨by linarith [(hu_bnd τ hτ).1.1], (hu_bnd τ hτ).1.2⟩
    have hu2_b : |u₂ τ| ≤ 1 := abs_le.mpr ⟨by linarith [(hu_bnd τ hτ).2.1], (hu_bnd τ hτ).2.2⟩
    have hC0 : 0 ≤ C := (abs_nonneg _).trans hx0
    have h01 : |x τ 0| * |x τ 1| ≤ C * C := mul_le_mul hx0 hx1 (abs_nonneg _) hC0
    have hν01 : |ν| * (|x τ 0| * |x τ 1|) ≤ |ν| * (C * C) :=
      mul_le_mul_of_nonneg_left h01 (abs_nonneg ν)
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ k : Fin 3, ‖sirControlledField ν δ (x τ) (u₁ τ) (u₂ τ) k‖ ^ 2 ≤ B ^ 2 := by
      simp only [Fin.sum_univ_three, sirControlledField_zero, sirControlledField_one,
        sirControlledField_two, Real.norm_eq_abs]
      have b0 : |-ν * x τ 0 * x τ 1 - u₂ τ * x τ 0| ≤ |ν| * C ^ 2 + C := by
        calc |-ν * x τ 0 * x τ 1 - u₂ τ * x τ 0|
          _ ≤ |-ν * x τ 0 * x τ 1| + |u₂ τ * x τ 0| := abs_sub _ _
          _ = |ν| * (|x τ 0| * |x τ 1|) + |u₂ τ| * |x τ 0| := by simp [abs_mul, abs_neg]; ring
          _ ≤ |ν| * (C * C) + 1 * C := by
              nlinarith [abs_nonneg (x τ 0)]
          _ = |ν| * C ^ 2 + C := by ring
      have b1 : |ν * x τ 0 * x τ 1 - δ * x τ 1 - u₁ τ * x τ 1| ≤ |ν| * C ^ 2 + |δ| * C + C := by
        calc |ν * x τ 0 * x τ 1 - δ * x τ 1 - u₁ τ * x τ 1|
          _ ≤ |ν * x τ 0 * x τ 1 - δ * x τ 1| + |u₁ τ * x τ 1| := abs_sub _ _
          _ ≤ |ν * x τ 0 * x τ 1| + |δ * x τ 1| + |u₁ τ * x τ 1| := by
              linarith [abs_sub (ν * x τ 0 * x τ 1) (δ * x τ 1)]
          _ = |ν| * (|x τ 0| * |x τ 1|) + |δ| * |x τ 1| + |u₁ τ| * |x τ 1| := by
              simp [abs_mul]; ring
          _ ≤ |ν| * (C * C) + |δ| * C + 1 * C := by
              nlinarith [abs_nonneg δ, abs_nonneg (x τ 1)]
          _ = |ν| * C ^ 2 + |δ| * C + C := by ring
      have b2 : |δ * x τ 1 + u₁ τ * x τ 1 + u₂ τ * x τ 0| ≤ |δ| * C + C + C := by
        calc |δ * x τ 1 + u₁ τ * x τ 1 + u₂ τ * x τ 0|
          _ ≤ |δ * x τ 1 + u₁ τ * x τ 1| + |u₂ τ * x τ 0| := abs_add_le _ _
          _ ≤ |δ * x τ 1| + |u₁ τ * x τ 1| + |u₂ τ * x τ 0| := by
              linarith [abs_add_le (δ * x τ 1) (u₁ τ * x τ 1)]
          _ = |δ| * |x τ 1| + |u₁ τ| * |x τ 1| + |u₂ τ| * |x τ 0| := by simp [abs_mul]
          _ ≤ |δ| * C + 1 * C + 1 * C := by
              nlinarith [abs_nonneg δ, abs_nonneg (x τ 0), abs_nonneg (x τ 1)]
          _ = |δ| * C + C + C := by ring
      dsimp only [B]
      nlinarith [abs_nonneg (-ν * x τ 0 * x τ 1 - u₂ τ * x τ 0),
        abs_nonneg (ν * x τ 0 * x τ 1 - δ * x τ 1 - u₁ τ * x τ 1),
        abs_nonneg (δ * x τ 1 + u₁ τ * x τ 1 + u₂ τ * x τ 0)]
    have hB0 : 0 ≤ B := by
      dsimp only [B]; nlinarith [abs_nonneg ν, abs_nonneg δ, sq_nonneg C]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hB0)
  refine (integrableOn_const (C := B) (hs := measure_Icc_lt_top.ne)).mono' ?_
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hbd))
  have hc0 : AEStronglyMeasurable (fun τ ↦ x τ 0) (volume.restrict (Icc a b)) :=
    (coord_continuousOn hx_cont 0).aestronglyMeasurable measurableSet_Icc
  have hc1 : AEStronglyMeasurable (fun τ ↦ x τ 1) (volume.restrict (Icc a b)) :=
    (coord_continuousOn hx_cont 1).aestronglyMeasurable measurableSet_Icc
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv
  have hm0 := ((hc0.const_mul (-ν)).mul hc1).sub (hu₂.mul hc0)
  have hm1 := (((hc0.const_mul ν).mul hc1).sub (hc1.const_mul δ)).sub (hu₁.mul hc1)
  have hm2 := ((hc1.const_mul δ).add (hu₁.mul hc1)).add (hu₂.mul hc0)
  have hvec : AEStronglyMeasurable (fun τ ↦ ![
      -ν * x τ 0 * x τ 1 - u₂ τ * x τ 0,
      ν * x τ 0 * x τ 1 - δ * x τ 1 - u₁ τ * x τ 1,
      δ * x τ 1 + u₁ τ * x τ 1 + u₂ τ * x τ 0]) (volume.restrict (Icc a b)) := by
    have heq : (fun τ ↦ ![
        -ν * x τ 0 * x τ 1 - u₂ τ * x τ 0,
        ν * x τ 0 * x τ 1 - δ * x τ 1 - u₁ τ * x τ 1,
        δ * x τ 1 + u₁ τ * x τ 1 + u₂ τ * x τ 0]) =
        fun τ ↦
          Pi.single (0 : Fin 3) (-ν * x τ 0 * x τ 1 - u₂ τ * x τ 0) +
          Pi.single (1 : Fin 3) (ν * x τ 0 * x τ 1 - δ * x τ 1 - u₁ τ * x τ 1) +
          Pi.single (2 : Fin 3) (δ * x τ 1 + u₁ τ * x τ 1 + u₂ τ * x τ 0) := by
      ext τ k; fin_cases k <;> simp
    rw [heq]
    let s3 (k : Fin 3) :=
      (ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) k).continuous
    exact ((s3 0 |>.comp_aestronglyMeasurable hm0).add
      (s3 1 |>.comp_aestronglyMeasurable hm1)).add
      (s3 2 |>.comp_aestronglyMeasurable hm2)
  exact e.symm.continuous.comp_aestronglyMeasurable hvec

/-- Integrability of the controlled SEIR vector field along a continuous path with `[0, 1]`-valued
measurable controls on `[a, b]`. -/
lemma integrableOn_seirControlledField {ν ρ δ a b : ℝ}
    {u₁ u₂ : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hx_cont : ContinuousOn x (Icc a b))
    (hu₁ : AEStronglyMeasurable u₁ (volume.restrict (Icc a b)))
    (hu₂ : AEStronglyMeasurable u₂ (volume.restrict (Icc a b)))
    (hu_bnd : ∀ t ∈ Icc a b, u₁ t ∈ Icc (0 : ℝ) 1 ∧ u₂ t ∈ Icc (0 : ℝ) 1) :
    IntegrableOn (fun τ ↦ seirControlledField ν ρ δ (x τ) (u₁ τ) (u₂ τ)) (Icc a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
  let B : ℝ := (|ν| * C ^ 2 + C) + (|ν| * C ^ 2 + |ρ| * C) +
    (|ρ| * C + |δ| * C + C) + (|δ| * C + C + C)
  have hbd : ∀ τ ∈ Icc a b, ‖seirControlledField ν ρ δ (x τ) (u₁ τ) (u₂ τ)‖ ≤ B := by
    intro τ hτ
    have hx0 : |x τ 0| ≤ C := by
      have h0 := PiLp.norm_apply_le (x τ) 0; rw [Real.norm_eq_abs] at h0; exact h0.trans (hC τ hτ)
    have hx1 : |x τ 1| ≤ C := by
      have h1 := PiLp.norm_apply_le (x τ) 1; rw [Real.norm_eq_abs] at h1; exact h1.trans (hC τ hτ)
    have hx2 : |x τ 2| ≤ C := by
      have h2 := PiLp.norm_apply_le (x τ) 2; rw [Real.norm_eq_abs] at h2; exact h2.trans (hC τ hτ)
    have hu1_b : |u₁ τ| ≤ 1 := abs_le.mpr ⟨by linarith [(hu_bnd τ hτ).1.1], (hu_bnd τ hτ).1.2⟩
    have hu2_b : |u₂ τ| ≤ 1 := abs_le.mpr ⟨by linarith [(hu_bnd τ hτ).2.1], (hu_bnd τ hτ).2.2⟩
    have hC0 : 0 ≤ C := (abs_nonneg _).trans hx0
    have h02 : |x τ 0| * |x τ 2| ≤ C * C := mul_le_mul hx0 hx2 (abs_nonneg _) hC0
    have hν02 : |ν| * (|x τ 0| * |x τ 2|) ≤ |ν| * (C * C) :=
      mul_le_mul_of_nonneg_left h02 (abs_nonneg ν)
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ k : Fin 4, ‖seirControlledField ν ρ δ (x τ) (u₁ τ) (u₂ τ) k‖ ^ 2 ≤ B ^ 2 := by
      simp only [Fin.sum_univ_four, seirControlledField_zero, seirControlledField_one,
        seirControlledField_two, seirControlledField_three, Real.norm_eq_abs]
      have b0 : |-ν * x τ 0 * x τ 2 - u₂ τ * x τ 0| ≤ |ν| * C ^ 2 + C := by
        calc |-ν * x τ 0 * x τ 2 - u₂ τ * x τ 0|
          _ ≤ |-ν * x τ 0 * x τ 2| + |u₂ τ * x τ 0| := abs_sub _ _
          _ = |ν| * (|x τ 0| * |x τ 2|) + |u₂ τ| * |x τ 0| := by simp [abs_mul, abs_neg]; ring
          _ ≤ |ν| * (C * C) + 1 * C := by
              nlinarith [abs_nonneg (x τ 0)]
          _ = |ν| * C ^ 2 + C := by ring
      have b1 : |ν * x τ 0 * x τ 2 - ρ * x τ 1| ≤ |ν| * C ^ 2 + |ρ| * C := by
        calc |ν * x τ 0 * x τ 2 - ρ * x τ 1|
          _ ≤ |ν * x τ 0 * x τ 2| + |ρ * x τ 1| := abs_sub _ _
          _ = |ν| * (|x τ 0| * |x τ 2|) + |ρ| * |x τ 1| := by simp [abs_mul]; ring
          _ ≤ |ν| * (C * C) + |ρ| * C := by
              nlinarith [abs_nonneg ρ, abs_nonneg (x τ 1)]
          _ = |ν| * C ^ 2 + |ρ| * C := by ring
      have b2 : |ρ * x τ 1 - δ * x τ 2 - u₁ τ * x τ 2| ≤ |ρ| * C + |δ| * C + C := by
        calc |ρ * x τ 1 - δ * x τ 2 - u₁ τ * x τ 2|
          _ ≤ |ρ * x τ 1 - δ * x τ 2| + |u₁ τ * x τ 2| := abs_sub _ _
          _ ≤ |ρ * x τ 1| + |δ * x τ 2| + |u₁ τ * x τ 2| := by
              linarith [abs_sub (ρ * x τ 1) (δ * x τ 2)]
          _ = |ρ| * |x τ 1| + |δ| * |x τ 2| + |u₁ τ| * |x τ 2| := by simp [abs_mul]
          _ ≤ |ρ| * C + |δ| * C + 1 * C := by
              nlinarith [abs_nonneg ρ, abs_nonneg δ, abs_nonneg (x τ 1), abs_nonneg (x τ 2)]
          _ = |ρ| * C + |δ| * C + C := by ring
      have b3 : |δ * x τ 2 + u₁ τ * x τ 2 + u₂ τ * x τ 0| ≤ |δ| * C + C + C := by
        calc |δ * x τ 2 + u₁ τ * x τ 2 + u₂ τ * x τ 0|
          _ ≤ |δ * x τ 2 + u₁ τ * x τ 2| + |u₂ τ * x τ 0| := abs_add_le _ _
          _ ≤ |δ * x τ 2| + |u₁ τ * x τ 2| + |u₂ τ * x τ 0| := by
              linarith [abs_add_le (δ * x τ 2) (u₁ τ * x τ 2)]
          _ = |δ| * |x τ 2| + |u₁ τ| * |x τ 2| + |u₂ τ| * |x τ 0| := by simp [abs_mul]
          _ ≤ |δ| * C + 1 * C + 1 * C := by
              nlinarith [abs_nonneg δ, abs_nonneg (x τ 0), abs_nonneg (x τ 2)]
          _ = |δ| * C + C + C := by ring
      dsimp only [B]
      nlinarith [abs_nonneg (-ν * x τ 0 * x τ 2 - u₂ τ * x τ 0),
        abs_nonneg (ν * x τ 0 * x τ 2 - ρ * x τ 1),
        abs_nonneg (ρ * x τ 1 - δ * x τ 2 - u₁ τ * x τ 2),
        abs_nonneg (δ * x τ 2 + u₁ τ * x τ 2 + u₂ τ * x τ 0)]
    have hB0 : 0 ≤ B := by
      dsimp only [B]; nlinarith [abs_nonneg ν, abs_nonneg ρ, abs_nonneg δ, sq_nonneg C]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hB0)
  refine (integrableOn_const (C := B) (hs := measure_Icc_lt_top.ne)).mono' ?_
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hbd))
  have hc0 : AEStronglyMeasurable (fun τ ↦ x τ 0) (volume.restrict (Icc a b)) :=
    (coord_continuousOn hx_cont 0).aestronglyMeasurable measurableSet_Icc
  have hc1 : AEStronglyMeasurable (fun τ ↦ x τ 1) (volume.restrict (Icc a b)) :=
    (coord_continuousOn hx_cont 1).aestronglyMeasurable measurableSet_Icc
  have hc2 : AEStronglyMeasurable (fun τ ↦ x τ 2) (volume.restrict (Icc a b)) :=
    (coord_continuousOn hx_cont 2).aestronglyMeasurable measurableSet_Icc
  let e : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] (Fin 4 → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toContinuousLinearEquiv
  have hm0 := ((hc0.const_mul (-ν)).mul hc2).sub (hu₂.mul hc0)
  have hm1 := ((hc0.const_mul ν).mul hc2).sub (hc1.const_mul ρ)
  have hm2 := ((hc1.const_mul ρ).sub (hc2.const_mul δ)).sub (hu₁.mul hc2)
  have hm3 := ((hc2.const_mul δ).add (hu₁.mul hc2)).add (hu₂.mul hc0)
  have hvec : AEStronglyMeasurable (fun τ ↦ ![
      -ν * x τ 0 * x τ 2 - u₂ τ * x τ 0,
      ν * x τ 0 * x τ 2 - ρ * x τ 1,
      ρ * x τ 1 - δ * x τ 2 - u₁ τ * x τ 2,
      δ * x τ 2 + u₁ τ * x τ 2 + u₂ τ * x τ 0]) (volume.restrict (Icc a b)) := by
    have heq : (fun τ ↦ ![
        -ν * x τ 0 * x τ 2 - u₂ τ * x τ 0,
        ν * x τ 0 * x τ 2 - ρ * x τ 1,
        ρ * x τ 1 - δ * x τ 2 - u₁ τ * x τ 2,
        δ * x τ 2 + u₁ τ * x τ 2 + u₂ τ * x τ 0]) =
        fun τ ↦
          Pi.single (0 : Fin 4) (-ν * x τ 0 * x τ 2 - u₂ τ * x τ 0) +
          Pi.single (1 : Fin 4) (ν * x τ 0 * x τ 2 - ρ * x τ 1) +
          Pi.single (2 : Fin 4) (ρ * x τ 1 - δ * x τ 2 - u₁ τ * x τ 2) +
          Pi.single (3 : Fin 4) (δ * x τ 2 + u₁ τ * x τ 2 + u₂ τ * x τ 0) := by
      ext τ k; fin_cases k <;> simp
    rw [heq]
    let s4 (k : Fin 4) :=
      (ContinuousLinearMap.single ℝ (fun _ : Fin 4 ↦ ℝ) k).continuous
    exact (((s4 0 |>.comp_aestronglyMeasurable hm0).add
      (s4 1 |>.comp_aestronglyMeasurable hm1)).add
      (s4 2 |>.comp_aestronglyMeasurable hm2)).add
      (s4 3 |>.comp_aestronglyMeasurable hm3)
  exact e.symm.continuous.comp_aestronglyMeasurable hvec

/-! ### Controlled SIR Simplex Invariance -/

/-- Conservation of total population proportion `s(t) + i(t) + r(t) = 1` along any controlled
Carathéodory SIR trajectory starting with `s₀ + i₀ + r₀ = 1`. -/
theorem isCaratheodorySIRTraj_sum_eq_one {ν δ tf s₀ i₀ r₀ : ℝ}
    {u₁ u₂ : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu₁ : AEStronglyMeasurable u₁ (volume.restrict (Icc 0 tf)))
    (hu₂ : AEStronglyMeasurable u₂ (volume.restrict (Icc 0 tf)))
    (hu_bnd : ∀ t ∈ Icc 0 tf, u₁ t ∈ Icc (0 : ℝ) 1 ∧ u₂ t ∈ Icc (0 : ℝ) 1)
    (hx : IsCaratheodorySIRTraj ν δ tf s₀ i₀ r₀ u₁ u₂ x) (hsum0 : s₀ + i₀ + r₀ = 1) :
    ∀ t ∈ Icc 0 tf, x t 0 + x t 1 + x t 2 = 1 := by
  have hx_cont := hx.continuousOn
  have hx_sol := hx.eq_add_integral
  have hall_int := integrableOn_sirControlledField (ν := ν) (δ := δ) hx_cont hu₁ hu₂ hu_bnd
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv
  let pK (k : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) k).comp e.toContinuousLinearMap
  intro t ht
  have hf_int : IntervalIntegrable
      (fun τ ↦ sirControlledField ν δ (x τ) (u₁ τ) (u₂ τ)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hall_int.mono_set (Icc_subset_Icc_right ht.2))
  have hxt := hx_sol t ht
  have hs_eq : x t 0 = s₀ + ∫ τ in (0 : ℝ)..t, (-ν * x τ 0 * x τ 1 - u₂ τ * x τ 0) := by
    rw [congrArg (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 0) hxt, PiLp.add_apply, sirVec_zero,
      coord_intervalIntegral hf_int 0]; rfl
  have hi_eq : x t 1 = i₀ + ∫ τ in (0 : ℝ)..t, (ν * x τ 0 * x τ 1 - δ * x τ 1 - u₁ τ * x τ 1) := by
    rw [congrArg (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 1) hxt, PiLp.add_apply, sirVec_one,
      coord_intervalIntegral hf_int 1]; rfl
  have hr_eq : x t 2 = r₀ + ∫ τ in (0 : ℝ)..t, (δ * x τ 1 + u₁ τ * x τ 1 + u₂ τ * x τ 0) := by
    rw [congrArg (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 2) hxt, PiLp.add_apply, sirVec_two,
      coord_intervalIntegral hf_int 2]; rfl
  let intK (k : Fin 3) : IntervalIntegrable
      (fun τ ↦ sirControlledField ν δ (x τ) (u₁ τ) (u₂ τ) k) volume 0 t :=
    ⟨(pK k).integrable_comp hf_int.1, (pK k).integrable_comp hf_int.2⟩
  have hsum_int :
      (∫ τ in (0 : ℝ)..t, (-ν * x τ 0 * x τ 1 - u₂ τ * x τ 0)) +
      (∫ τ in (0 : ℝ)..t, (ν * x τ 0 * x τ 1 - δ * x τ 1 - u₁ τ * x τ 1)) +
      (∫ τ in (0 : ℝ)..t, (δ * x τ 1 + u₁ τ * x τ 1 + u₂ τ * x τ 0)) = 0 := by
    have i0 : IntervalIntegrable (fun τ ↦ -ν * x τ 0 * x τ 1 - u₂ τ * x τ 0) volume 0 t := intK 0
    have i1 : IntervalIntegrable
        (fun τ ↦ ν * x τ 0 * x τ 1 - δ * x τ 1 - u₁ τ * x τ 1) volume 0 t := intK 1
    have i2 : IntervalIntegrable
        (fun τ ↦ δ * x τ 1 + u₁ τ * x τ 1 + u₂ τ * x τ 0) volume 0 t := intK 2
    rw [← intervalIntegral.integral_add i0 i1,
      ← intervalIntegral.integral_add (i0.add i1) i2]
    have hzero : (fun τ ↦ (-ν * x τ 0 * x τ 1 - u₂ τ * x τ 0) +
        (ν * x τ 0 * x τ 1 - δ * x τ 1 - u₁ τ * x τ 1) +
        (δ * x τ 1 + u₁ τ * x τ 1 + u₂ τ * x τ 0)) = fun _ ↦ (0 : ℝ) := by
      ext τ; ring
    rw [hzero, intervalIntegral.integral_zero]
  linarith

/-- Forward invariance of `[0, 1]^3` for controlled Carathéodory SIR trajectories starting in
the probability simplex (`s₀, i₀, r₀ ≥ 0`, `s₀ + i₀ + r₀ = 1`) with `ν, δ ≥ 0` and `[0, 1]`-valued
measurable controls. -/
theorem mem_box_of_isCaratheodorySIRTraj {ν δ tf s₀ i₀ r₀ : ℝ} (htf : 0 ≤ tf)
    (hν : 0 ≤ ν) (hδ : 0 ≤ δ) (hs₀ : 0 ≤ s₀) (hi₀ : 0 ≤ i₀) (hr₀ : 0 ≤ r₀)
    (hsum0 : s₀ + i₀ + r₀ = 1) {u₁ u₂ : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu₁ : AEStronglyMeasurable u₁ (volume.restrict (Icc 0 tf)))
    (hu₂ : AEStronglyMeasurable u₂ (volume.restrict (Icc 0 tf)))
    (hu_bnd : ∀ t ∈ Icc 0 tf, u₁ t ∈ Icc (0 : ℝ) 1 ∧ u₂ t ∈ Icc (0 : ℝ) 1)
    (hx : IsCaratheodorySIRTraj ν δ tf s₀ i₀ r₀ u₁ u₂ x) :
    ∀ t ∈ Icc 0 tf, ∀ k : Fin 3, x t k ∈ Icc (0 : ℝ) 1 := by
  have hx_cont := hx.continuousOn
  have hx_sol := hx.eq_add_integral
  have hsum := isCaratheodorySIRTraj_sum_eq_one hu₁ hu₂ hu_bnd hx hsum0
  have hall_int := integrableOn_sirControlledField (ν := ν) (δ := δ) hx_cont hu₁ hu₂ hu_bnd
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv
  let pK (k : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) k).comp e.toContinuousLinearMap
  have h0_eq : x 0 = sirVec s₀ i₀ r₀ := by simpa using hx_sol 0 (left_mem_Icc.mpr htf)
  have hf0_all : IntegrableOn (fun τ ↦ -ν * x τ 0 * x τ 1 - u₂ τ * x τ 0) (Icc 0 tf) :=
    (pK 0).integrable_comp hall_int
  have hf1_all : IntegrableOn (fun τ ↦ ν * x τ 0 * x τ 1 - δ * x τ 1 - u₁ τ * x τ 1) (Icc 0 tf) :=
    (pK 1).integrable_comp hall_int
  have hf2_all : IntegrableOn (fun τ ↦ δ * x τ 1 + u₁ τ * x τ 1 + u₂ τ * x τ 0) (Icc 0 tf) :=
    (pK 2).integrable_comp hall_int
  have hu1_int : IntegrableOn u₁ (Icc 0 tf) := by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono' hu₁ ?_
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun τ hτ ↦ ?_)
    rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [(hu_bnd τ hτ).1.1], (hu_bnd τ hτ).1.2⟩
  have hu2_int : IntegrableOn u₂ (Icc 0 tf) := by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono' hu₂ ?_
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun τ hτ ↦ ?_)
    rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [(hu_bnd τ hτ).2.1], (hu_bnd τ hτ).2.2⟩
  have hs_nn : ∀ t ∈ Icc 0 tf, 0 ≤ x t 0 := by
    have hg_s_int : IntegrableOn (fun τ ↦ ν * ‖x τ 1‖ + u₂ τ) (Icc 0 tf) :=
      ((coord_continuousOn hx_cont 1).norm.integrableOn_Icc.const_mul ν).add hu2_int
    refine nonneg_on_Icc_of_sub_le_integral htf (coord_continuousOn hx_cont 0)
      (by simp [h0_eq, hs₀]) hg_s_int
      fun a b M ha hab hbt hfa hnonpos hM ↦ ?_
    have hint_ab : IntervalIntegrable (fun τ ↦ -ν * x τ 0 * x τ 1 - u₂ τ * x τ 0) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (hf0_all.mono_set (Icc_subset_Icc ha hbt))
    have hdiff : x b 0 - x a 0 = ∫ τ in a..b, (-ν * x τ 0 * x τ 1 - u₂ τ * x τ 0) := by
      have ha_int : IntervalIntegrable
          (fun τ ↦ sirControlledField ν δ (x τ) (u₁ τ) (u₂ τ)) volume 0 a :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr
          (hall_int.mono_set (Icc_subset_Icc_right (hab.trans hbt)))
      have hab_vec : x b - x a = ∫ τ in a..b, sirControlledField ν δ (x τ) (u₁ τ) (u₂ τ) := by
        rw [hx_sol b ⟨ha.trans hab, hbt⟩, hx_sol a ⟨ha, hab.trans hbt⟩, add_sub_add_left_eq_sub,
          sub_eq_iff_eq_add', intervalIntegral.integral_add_adjacent_intervals ha_int
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
              (hall_int.mono_set (Icc_subset_Icc ha hbt)))]
      rw [← PiLp.sub_apply, congrArg (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 0) hab_vec,
        coord_intervalIntegral ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
          (hall_int.mono_set (Icc_subset_Icc ha hbt))) 0]
      rfl
    have hg_ab : IntervalIntegrable (fun τ ↦ M * (ν * ‖x τ 1‖ + u₂ τ)) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        ((hg_s_int.mono_set (Icc_subset_Icc ha hbt)).const_mul M)
    have hneg_int : IntervalIntegrable (fun τ ↦ ν * x τ 0 * x τ 1 + u₂ τ * x τ 0) volume a b := by
      convert hint_ab.neg using 1
      ext τ; simp only [Pi.neg_apply]; ring
    have hle_int : ∫ τ in a..b, (ν * x τ 0 * x τ 1 + u₂ τ * x τ 0) ≤
        ∫ τ in a..b, M * (ν * ‖x τ 1‖ + u₂ τ) := by
      refine intervalIntegral.integral_mono_on hab hneg_int hg_ab fun τ hτ ↦ ?_
      have hτ' : τ ∈ Icc 0 tf := ⟨ha.trans hτ.1, hτ.2.trans hbt⟩
      have h1 : ν * x τ 0 * x τ 1 ≤ ν * (-x τ 0) * ‖x τ 1‖ := by
        have h_abs : x τ 0 * x τ 1 ≤ (-x τ 0) * ‖x τ 1‖ := by
          calc x τ 0 * x τ 1 = (-x τ 0) * (-x τ 1) := by ring
            _ ≤ (-x τ 0) * ‖x τ 1‖ :=
                mul_le_mul_of_nonneg_left (neg_le_abs _) (by linarith [hnonpos τ hτ])
        have h_mul := mul_le_mul_of_nonneg_left h_abs hν
        linarith [show ν * (x τ 0 * x τ 1) = ν * x τ 0 * x τ 1 by ring,
          show ν * ((-x τ 0) * ‖x τ 1‖) = ν * (-x τ 0) * ‖x τ 1‖ by ring]
      have h2 : u₂ τ * x τ 0 ≤ u₂ τ * (-x τ 0) :=
        mul_le_mul_of_nonneg_left (by linarith [hnonpos τ hτ]) (hu_bnd τ hτ').2.1
      have h3 : (ν * ‖x τ 1‖ + u₂ τ) * (-x τ 0) ≤ (ν * ‖x τ 1‖ + u₂ τ) * M :=
        mul_le_mul_of_nonneg_left (hM τ hτ)
          (add_nonneg (mul_nonneg hν (norm_nonneg _)) (hu_bnd τ hτ').2.1)
      have hdist : M * (ν * ‖x τ 1‖ + u₂ τ) = (ν * ‖x τ 1‖ + u₂ τ) * M := by ring
      linarith
    have hneg_eq : (∫ τ in a..b, (ν * x τ 0 * x τ 1 + u₂ τ * x τ 0)) =
        -(∫ τ in a..b, (-ν * x τ 0 * x τ 1 - u₂ τ * x τ 0)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun τ _ ↦ by ring
    rw [hneg_eq, intervalIntegral.integral_const_mul] at hle_int
    linarith
  have hi_nn : ∀ t ∈ Icc 0 tf, 0 ≤ x t 1 := by
    have hg_i_int : IntegrableOn (fun τ ↦ ν * ‖x τ 0‖ + δ + u₁ τ) (Icc 0 tf) :=
      (((coord_continuousOn hx_cont 0).norm.integrableOn_Icc.const_mul ν).add
        (integrableOn_const (C := δ) (hs := measure_Icc_lt_top.ne))).add hu1_int
    refine nonneg_on_Icc_of_sub_le_integral htf (coord_continuousOn hx_cont 1)
      (by simp [h0_eq, hi₀]) hg_i_int
      fun a b M ha hab hbt hfa hnonpos hM ↦ ?_
    have hint_ab : IntervalIntegrable
        (fun τ ↦ ν * x τ 0 * x τ 1 - δ * x τ 1 - u₁ τ * x τ 1) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (hf1_all.mono_set (Icc_subset_Icc ha hbt))
    have hdiff : x b 1 - x a 1 = ∫ τ in a..b, (ν * x τ 0 * x τ 1 - δ * x τ 1 - u₁ τ * x τ 1) := by
      have ha_int : IntervalIntegrable
          (fun τ ↦ sirControlledField ν δ (x τ) (u₁ τ) (u₂ τ)) volume 0 a :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr
          (hall_int.mono_set (Icc_subset_Icc_right (hab.trans hbt)))
      have hab_vec : x b - x a = ∫ τ in a..b, sirControlledField ν δ (x τ) (u₁ τ) (u₂ τ) := by
        rw [hx_sol b ⟨ha.trans hab, hbt⟩, hx_sol a ⟨ha, hab.trans hbt⟩, add_sub_add_left_eq_sub,
          sub_eq_iff_eq_add', intervalIntegral.integral_add_adjacent_intervals ha_int
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
              (hall_int.mono_set (Icc_subset_Icc ha hbt)))]
      rw [← PiLp.sub_apply, congrArg (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 1) hab_vec,
        coord_intervalIntegral ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
          (hall_int.mono_set (Icc_subset_Icc ha hbt))) 1]
      rfl
    have hg_ab : IntervalIntegrable (fun τ ↦ M * (ν * ‖x τ 0‖ + δ + u₁ τ)) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        ((hg_i_int.mono_set (Icc_subset_Icc ha hbt)).const_mul M)
    have hle_int : ∫ τ in a..b, (-(ν * x τ 0 * x τ 1 - δ * x τ 1 - u₁ τ * x τ 1)) ≤
        ∫ τ in a..b, M * (ν * ‖x τ 0‖ + δ + u₁ τ) := by
      refine intervalIntegral.integral_mono_on hab hint_ab.neg hg_ab fun τ hτ ↦ ?_
      have hτ' : τ ∈ Icc 0 tf := ⟨ha.trans hτ.1, hτ.2.trans hbt⟩
      have h1 : ν * (-x τ 1) * x τ 0 ≤ ν * (-x τ 1) * ‖x τ 0‖ :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg hν (by linarith [hnonpos τ hτ]))
      have h2 : (δ + u₁ τ) * x τ 1 ≤ (δ + u₁ τ) * (-x τ 1) :=
        mul_le_mul_of_nonneg_left (by linarith [hnonpos τ hτ])
          (add_nonneg hδ (hu_bnd τ hτ').1.1)
      have h3 : (ν * ‖x τ 0‖ + δ + u₁ τ) * (-x τ 1) ≤ (ν * ‖x τ 0‖ + δ + u₁ τ) * M :=
        mul_le_mul_of_nonneg_left (hM τ hτ)
          (add_nonneg (add_nonneg (mul_nonneg hν (norm_nonneg _)) hδ) (hu_bnd τ hτ').1.1)
      have hneg_eq : -(ν * x τ 0 * x τ 1 - δ * x τ 1 - u₁ τ * x τ 1) =
          ν * (-x τ 1) * x τ 0 + (δ + u₁ τ) * x τ 1 := by ring
      have hdist1 : (ν * ‖x τ 0‖ + δ + u₁ τ) * (-x τ 1) =
          ν * (-x τ 1) * ‖x τ 0‖ + (δ + u₁ τ) * (-x τ 1) := by ring
      have hdist2 : M * (ν * ‖x τ 0‖ + δ + u₁ τ) = (ν * ‖x τ 0‖ + δ + u₁ τ) * M := by ring
      linarith
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hle_int
    linarith
  have hr_nn : ∀ t ∈ Icc 0 tf, 0 ≤ x t 2 := by
    intro t ht
    have hxt := hx_sol t ht
    have hr_eq : x t 2 = r₀ + ∫ τ in (0 : ℝ)..t, (δ * x τ 1 + u₁ τ * x τ 1 + u₂ τ * x τ 0) := by
      rw [congrArg (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 2) hxt, PiLp.add_apply, sirVec_two,
        coord_intervalIntegral ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hall_int.mono_set (Icc_subset_Icc_right ht.2))) 2]
      rfl
    have hint_nn : 0 ≤ ∫ τ in (0 : ℝ)..t, (δ * x τ 1 + u₁ τ * x τ 1 + u₂ τ * x τ 0) := by
      refine intervalIntegral.integral_nonneg ht.1 fun τ hτ ↦ ?_
      have hτ' : τ ∈ Icc 0 tf := ⟨hτ.1, hτ.2.trans ht.2⟩
      exact add_nonneg (add_nonneg (mul_nonneg hδ (hi_nn τ hτ'))
        (mul_nonneg (hu_bnd τ hτ').1.1 (hi_nn τ hτ')))
        (mul_nonneg (hu_bnd τ hτ').2.1 (hs_nn τ hτ'))
    linarith
  intro t ht k
  have hst := hsum t ht
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl
  · exact ⟨hs_nn t ht, by linarith [hi_nn t ht, hr_nn t ht]⟩
  · exact ⟨hi_nn t ht, by linarith [hs_nn t ht, hr_nn t ht]⟩
  · exact ⟨hr_nn t ht, by linarith [hs_nn t ht, hi_nn t ht]⟩

/-! ### Controlled SEIR Simplex Invariance -/

/-- Conservation of total population proportion `s(t) + e(t) + i(t) + r(t) = 1` along any
controlled Carathéodory SEIR trajectory starting with `s₀ + e₀ + i₀ + r₀ = 1`. -/
theorem isCaratheodorySEIRTraj_sum_eq_one {ν ρ δ tf s₀ e₀ i₀ r₀ : ℝ}
    {u₁ u₂ : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hu₁ : AEStronglyMeasurable u₁ (volume.restrict (Icc 0 tf)))
    (hu₂ : AEStronglyMeasurable u₂ (volume.restrict (Icc 0 tf)))
    (hu_bnd : ∀ t ∈ Icc 0 tf, u₁ t ∈ Icc (0 : ℝ) 1 ∧ u₂ t ∈ Icc (0 : ℝ) 1)
    (hx : IsCaratheodorySEIRTraj ν ρ δ tf s₀ e₀ i₀ r₀ u₁ u₂ x)
    (hsum0 : s₀ + e₀ + i₀ + r₀ = 1) :
    ∀ t ∈ Icc 0 tf, x t 0 + x t 1 + x t 2 + x t 3 = 1 := by
  have hx_cont := hx.continuousOn
  have hx_sol := hx.eq_add_integral
  have hall_int :=
    integrableOn_seirControlledField (ν := ν) (ρ := ρ) (δ := δ) hx_cont hu₁ hu₂ hu_bnd
  let e : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] (Fin 4 → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toContinuousLinearEquiv
  let pK (k : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) k).comp e.toContinuousLinearMap
  intro t ht
  have hf_int : IntervalIntegrable
      (fun τ ↦ seirControlledField ν ρ δ (x τ) (u₁ τ) (u₂ τ)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hall_int.mono_set (Icc_subset_Icc_right ht.2))
  have hxt := hx_sol t ht
  have hs_eq : x t 0 = s₀ + ∫ τ in (0 : ℝ)..t, (-ν * x τ 0 * x τ 2 - u₂ τ * x τ 0) := by
    rw [congrArg (fun q : EuclideanSpace ℝ (Fin 4) ↦ q 0) hxt, PiLp.add_apply, seirVec_zero,
      coord_intervalIntegral hf_int 0]; rfl
  have he_eq : x t 1 = e₀ + ∫ τ in (0 : ℝ)..t, (ν * x τ 0 * x τ 2 - ρ * x τ 1) := by
    rw [congrArg (fun q : EuclideanSpace ℝ (Fin 4) ↦ q 1) hxt, PiLp.add_apply, seirVec_one,
      coord_intervalIntegral hf_int 1]; rfl
  have hi_eq : x t 2 = i₀ + ∫ τ in (0 : ℝ)..t, (ρ * x τ 1 - δ * x τ 2 - u₁ τ * x τ 2) := by
    rw [congrArg (fun q : EuclideanSpace ℝ (Fin 4) ↦ q 2) hxt, PiLp.add_apply, seirVec_two,
      coord_intervalIntegral hf_int 2]; rfl
  have hr_eq : x t 3 = r₀ + ∫ τ in (0 : ℝ)..t, (δ * x τ 2 + u₁ τ * x τ 2 + u₂ τ * x τ 0) := by
    rw [congrArg (fun q : EuclideanSpace ℝ (Fin 4) ↦ q 3) hxt, PiLp.add_apply, seirVec_three,
      coord_intervalIntegral hf_int 3]; rfl
  let intK (k : Fin 4) : IntervalIntegrable
      (fun τ ↦ seirControlledField ν ρ δ (x τ) (u₁ τ) (u₂ τ) k) volume 0 t :=
    ⟨(pK k).integrable_comp hf_int.1, (pK k).integrable_comp hf_int.2⟩
  have i0 : IntervalIntegrable (fun τ ↦ -ν * x τ 0 * x τ 2 - u₂ τ * x τ 0) volume 0 t := intK 0
  have i1 : IntervalIntegrable (fun τ ↦ ν * x τ 0 * x τ 2 - ρ * x τ 1) volume 0 t := intK 1
  have i2 : IntervalIntegrable
      (fun τ ↦ ρ * x τ 1 - δ * x τ 2 - u₁ τ * x τ 2) volume 0 t := intK 2
  have i3 : IntervalIntegrable
      (fun τ ↦ δ * x τ 2 + u₁ τ * x τ 2 + u₂ τ * x τ 0) volume 0 t := intK 3
  have hi01 : IntervalIntegrable
      (fun τ ↦ (-ν * x τ 0 * x τ 2 - u₂ τ * x τ 0) + (ν * x τ 0 * x τ 2 - ρ * x τ 1)) volume 0 t :=
    i0.add i1
  have hsum_int :
      (∫ τ in (0 : ℝ)..t, (-ν * x τ 0 * x τ 2 - u₂ τ * x τ 0)) +
      (∫ τ in (0 : ℝ)..t, (ν * x τ 0 * x τ 2 - ρ * x τ 1)) +
      (∫ τ in (0 : ℝ)..t, (ρ * x τ 1 - δ * x τ 2 - u₁ τ * x τ 2)) +
      (∫ τ in (0 : ℝ)..t, (δ * x τ 2 + u₁ τ * x τ 2 + u₂ τ * x τ 0)) = 0 := by
    rw [← intervalIntegral.integral_add i0 i1,
      ← intervalIntegral.integral_add hi01 i2,
      ← intervalIntegral.integral_add (hi01.add i2) i3]
    have hzero : (fun τ ↦ (-ν * x τ 0 * x τ 2 - u₂ τ * x τ 0) +
        (ν * x τ 0 * x τ 2 - ρ * x τ 1) +
        (ρ * x τ 1 - δ * x τ 2 - u₁ τ * x τ 2) +
        (δ * x τ 2 + u₁ τ * x τ 2 + u₂ τ * x τ 0)) = fun _ ↦ (0 : ℝ) := by
      ext τ; ring
    rw [hzero, intervalIntegral.integral_zero]
  linarith

private lemma last_zero_of_continuousOn {h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hh : ContinuousOn h (Icc a b)) (ha : 0 ≤ h a) (hb : h b < 0) :
    ∃ c ∈ Icc a b, h c = 0 ∧ ∀ τ ∈ Icc c b, h τ ≤ 0 := by
  let S : Set ℝ := Icc a b ∩ h ⁻¹' Ici 0
  have hS_ne : S.Nonempty := ⟨a, left_mem_Icc.mpr hab, ha⟩
  have hS_bdd : BddAbove S := ⟨b, fun _ hτ ↦ hτ.1.2⟩
  have hS_closed : IsClosed S := hh.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hcS : sSup S ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hcb : sSup S < b := by
    refine lt_of_le_of_ne hcS.1.2 fun heq ↦ ?_
    have hmem : b ∈ h ⁻¹' Ici 0 := heq ▸ hcS.2
    simp only [Set.mem_preimage, Set.mem_Ici] at hmem
    linarith
  have hioc_neg : ∀ τ ∈ Ioc (sSup S) b, h τ < 0 := fun τ hτ ↦ by
    by_contra hge; push Not at hge
    exact not_lt_of_ge (le_csSup hS_bdd ⟨⟨hcS.1.1.trans hτ.1.le, hτ.2⟩, hge⟩) hτ.1
  have hsup_le : h (sSup S) ≤ 0 := by
    have hcl : sSup S ∈ closure (Ioc (sSup S) b) := by
      rw [closure_Ioc hcb.ne]; exact left_mem_Icc.mpr hcb.le
    have hsub : closure (Ioc (sSup S) b) ⊆ Icc a b ∩ h ⁻¹' Iic 0 :=
      (hh.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).closure_subset_iff.mpr
        fun τ hτ ↦ ⟨⟨hcS.1.1.trans hτ.1.le, hτ.2⟩, (hioc_neg τ hτ).le⟩
    exact (hsub hcl).2
  refine ⟨sSup S, hcS.1, le_antisymm hsup_le hcS.2, fun τ hτ ↦ ?_⟩
  rcases eq_or_lt_of_le hτ.1 with rfl | hlt
  · exact hsup_le
  · exact (hioc_neg τ ⟨hlt, hτ.2⟩).le

/-- Forward invariance of `[0, 1]^4` for controlled Carathéodory SEIR trajectories starting in
the probability simplex (`s₀, e₀, i₀, r₀ ≥ 0`, `s₀ + e₀ + i₀ + r₀ = 1`) with `ν, ρ, δ ≥ 0` and
`[0, 1]`-valued measurable controls. -/
theorem mem_box_of_isCaratheodorySEIRTraj {ν ρ δ tf s₀ e₀ i₀ r₀ : ℝ} (htf : 0 ≤ tf)
    (hν : 0 ≤ ν) (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ)
    (hs₀ : 0 ≤ s₀) (he₀ : 0 ≤ e₀) (hi₀ : 0 ≤ i₀) (hr₀ : 0 ≤ r₀)
    (hsum0 : s₀ + e₀ + i₀ + r₀ = 1) {u₁ u₂ : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hu₁ : AEStronglyMeasurable u₁ (volume.restrict (Icc 0 tf)))
    (hu₂ : AEStronglyMeasurable u₂ (volume.restrict (Icc 0 tf)))
    (hu_bnd : ∀ t ∈ Icc 0 tf, u₁ t ∈ Icc (0 : ℝ) 1 ∧ u₂ t ∈ Icc (0 : ℝ) 1)
    (hx : IsCaratheodorySEIRTraj ν ρ δ tf s₀ e₀ i₀ r₀ u₁ u₂ x) :
    ∀ t ∈ Icc 0 tf, ∀ k : Fin 4, x t k ∈ Icc (0 : ℝ) 1 := by
  have hx_cont := hx.continuousOn
  have hx_sol := hx.eq_add_integral
  have hsum := isCaratheodorySEIRTraj_sum_eq_one hu₁ hu₂ hu_bnd hx hsum0
  have hall_int :=
    integrableOn_seirControlledField (ν := ν) (ρ := ρ) (δ := δ) hx_cont hu₁ hu₂ hu_bnd
  let e : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] (Fin 4 → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toContinuousLinearEquiv
  let pK (k : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) k).comp e.toContinuousLinearMap
  have h0_eq : x 0 = seirVec s₀ e₀ i₀ r₀ := by simpa using hx_sol 0 (left_mem_Icc.mpr htf)
  have hf0_all : IntegrableOn (fun τ ↦ -ν * x τ 0 * x τ 2 - u₂ τ * x τ 0) (Icc 0 tf) :=
    (pK 0).integrable_comp hall_int
  have hf1_all : IntegrableOn (fun τ ↦ ν * x τ 0 * x τ 2 - ρ * x τ 1) (Icc 0 tf) :=
    (pK 1).integrable_comp hall_int
  have hf2_all : IntegrableOn (fun τ ↦ ρ * x τ 1 - δ * x τ 2 - u₁ τ * x τ 2) (Icc 0 tf) :=
    (pK 2).integrable_comp hall_int
  have hu1_int : IntegrableOn u₁ (Icc 0 tf) := by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono' hu₁ ?_
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun τ hτ ↦ ?_)
    rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [(hu_bnd τ hτ).1.1], (hu_bnd τ hτ).1.2⟩
  have hu2_int : IntegrableOn u₂ (Icc 0 tf) := by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono' hu₂ ?_
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun τ hτ ↦ ?_)
    rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [(hu_bnd τ hτ).2.1], (hu_bnd τ hτ).2.2⟩
  have hs_nn : ∀ t ∈ Icc 0 tf, 0 ≤ x t 0 := by
    have hg_s_int : IntegrableOn (fun τ ↦ ν * ‖x τ 2‖ + u₂ τ) (Icc 0 tf) :=
      ((coord_continuousOn hx_cont 2).norm.integrableOn_Icc.const_mul ν).add hu2_int
    refine nonneg_on_Icc_of_sub_le_integral htf (coord_continuousOn hx_cont 0)
      (by simp [h0_eq, hs₀]) hg_s_int
      fun a b M ha hab hbt hfa hnonpos hM ↦ ?_
    have hint_ab : IntervalIntegrable (fun τ ↦ -ν * x τ 0 * x τ 2 - u₂ τ * x τ 0) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (hf0_all.mono_set (Icc_subset_Icc ha hbt))
    have hdiff : x b 0 - x a 0 = ∫ τ in a..b, (-ν * x τ 0 * x τ 2 - u₂ τ * x τ 0) := by
      have ha_int : IntervalIntegrable
          (fun τ ↦ seirControlledField ν ρ δ (x τ) (u₁ τ) (u₂ τ)) volume 0 a :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr
          (hall_int.mono_set (Icc_subset_Icc_right (hab.trans hbt)))
      have hab_vec : x b - x a = ∫ τ in a..b, seirControlledField ν ρ δ (x τ) (u₁ τ) (u₂ τ) := by
        rw [hx_sol b ⟨ha.trans hab, hbt⟩, hx_sol a ⟨ha, hab.trans hbt⟩, add_sub_add_left_eq_sub,
          sub_eq_iff_eq_add', intervalIntegral.integral_add_adjacent_intervals ha_int
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
              (hall_int.mono_set (Icc_subset_Icc ha hbt)))]
      rw [← PiLp.sub_apply, congrArg (fun q : EuclideanSpace ℝ (Fin 4) ↦ q 0) hab_vec,
        coord_intervalIntegral ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
          (hall_int.mono_set (Icc_subset_Icc ha hbt))) 0]
      rfl
    have hg_ab : IntervalIntegrable (fun τ ↦ M * (ν * ‖x τ 2‖ + u₂ τ)) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        ((hg_s_int.mono_set (Icc_subset_Icc ha hbt)).const_mul M)
    have hneg_int : IntervalIntegrable (fun τ ↦ ν * x τ 0 * x τ 2 + u₂ τ * x τ 0) volume a b := by
      convert hint_ab.neg using 1
      ext τ; simp only [Pi.neg_apply]; ring
    have hle_int : ∫ τ in a..b, (ν * x τ 0 * x τ 2 + u₂ τ * x τ 0) ≤
        ∫ τ in a..b, M * (ν * ‖x τ 2‖ + u₂ τ) := by
      refine intervalIntegral.integral_mono_on hab hneg_int hg_ab fun τ hτ ↦ ?_
      have hτ' : τ ∈ Icc 0 tf := ⟨ha.trans hτ.1, hτ.2.trans hbt⟩
      have h1 : ν * x τ 0 * x τ 2 ≤ ν * (-x τ 0) * ‖x τ 2‖ := by
        have h_abs : x τ 0 * x τ 2 ≤ (-x τ 0) * ‖x τ 2‖ := by
          calc x τ 0 * x τ 2 = (-x τ 0) * (-x τ 2) := by ring
            _ ≤ (-x τ 0) * ‖x τ 2‖ :=
                mul_le_mul_of_nonneg_left (neg_le_abs _) (by linarith [hnonpos τ hτ])
        have h_mul := mul_le_mul_of_nonneg_left h_abs hν
        linarith [show ν * (x τ 0 * x τ 2) = ν * x τ 0 * x τ 2 by ring,
          show ν * ((-x τ 0) * ‖x τ 2‖) = ν * (-x τ 0) * ‖x τ 2‖ by ring]
      have h2 : u₂ τ * x τ 0 ≤ u₂ τ * (-x τ 0) :=
        mul_le_mul_of_nonneg_left (by linarith [hnonpos τ hτ]) (hu_bnd τ hτ').2.1
      have h3 : (ν * ‖x τ 2‖ + u₂ τ) * (-x τ 0) ≤ (ν * ‖x τ 2‖ + u₂ τ) * M :=
        mul_le_mul_of_nonneg_left (hM τ hτ)
          (add_nonneg (mul_nonneg hν (norm_nonneg _)) (hu_bnd τ hτ').2.1)
      have hdist : M * (ν * ‖x τ 2‖ + u₂ τ) = (ν * ‖x τ 2‖ + u₂ τ) * M := by ring
      linarith
    have hneg_eq : (∫ τ in a..b, (ν * x τ 0 * x τ 2 + u₂ τ * x τ 0)) =
        -(∫ τ in a..b, (-ν * x τ 0 * x τ 2 - u₂ τ * x τ 0)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun τ _ ↦ by ring
    rw [hneg_eq, intervalIntegral.integral_const_mul] at hle_int
    linarith
  let g_ei : ℝ → ℝ := fun τ ↦ ν * ‖x τ 0‖ + ρ + δ + u₁ τ
  have hg_ei_int : IntegrableOn g_ei (Icc 0 tf) :=
    ((((coord_continuousOn hx_cont 0).norm.integrableOn_Icc.const_mul ν).add
      (integrableOn_const (C := ρ) (hs := measure_Icc_lt_top.ne))).add
      (integrableOn_const (C := δ) (hs := measure_Icc_lt_top.ne))).add hu1_int
  have hei_nn : ∀ t ∈ Icc 0 tf, 0 ≤ min (x t 1) (x t 2) := by
    refine nonneg_on_Icc_of_sub_le_integral htf
      (fun t ht ↦ (coord_continuousOn hx_cont 1 t ht).min (coord_continuousOn hx_cont 2 t ht))
      (le_min (by simp [h0_eq, he₀]) (by simp [h0_eq, hi₀])) hg_ei_int
      fun a b M ha hab hbt hfa hnonpos hM ↦ ?_
    have hM0 : 0 ≤ M := by linarith [hM a (left_mem_Icc.mpr hab)]
    have hg_nonneg : ∀ τ ∈ Icc a b, 0 ≤ M * g_ei τ := fun τ hτ ↦ by
      have hτ' : τ ∈ Icc 0 tf := ⟨ha.trans hτ.1, hτ.2.trans hbt⟩
      exact mul_nonneg hM0 (add_nonneg (add_nonneg (add_nonneg
        (mul_nonneg hν (norm_nonneg _)) hρ) hδ) (hu_bnd τ hτ').1.1)
    have h_eb : -x b 1 ≤ ∫ τ in a..b, M * g_ei τ := by
      rcases le_or_gt 0 (x b 1) with hb1 | hb1
      · calc -x b 1 ≤ 0 := by linarith
          _ ≤ ∫ τ in a..b, M * g_ei τ := intervalIntegral.integral_nonneg hab hg_nonneg
      · have ha1 : 0 ≤ x a 1 := by
          have := min_le_left (x a 1) (x a 2); dsimp only at hfa; linarith
        obtain ⟨c, hc, hce, hc_neg⟩ := last_zero_of_continuousOn hab
          ((coord_continuousOn hx_cont 1).mono (Icc_subset_Icc ha hbt)) ha1 hb1
        have hdiff : x b 1 - x c 1 = ∫ τ in c..b, (ν * x τ 0 * x τ 2 - ρ * x τ 1) := by
          have hc_int : IntervalIntegrable
              (fun τ ↦ seirControlledField ν ρ δ (x τ) (u₁ τ) (u₂ τ)) volume 0 c :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le (ha.trans hc.1)).mpr
              (hall_int.mono_set (Icc_subset_Icc_right (hc.2.trans hbt)))
          have hcb_vec :
              x b - x c = ∫ τ in c..b, seirControlledField ν ρ δ (x τ) (u₁ τ) (u₂ τ) := by
            rw [hx_sol b ⟨ha.trans hab, hbt⟩, hx_sol c ⟨ha.trans hc.1, hc.2.trans hbt⟩,
              add_sub_add_left_eq_sub, sub_eq_iff_eq_add',
              intervalIntegral.integral_add_adjacent_intervals hc_int
                ((intervalIntegrable_iff_integrableOn_Icc_of_le hc.2).mpr
                  (hall_int.mono_set (Icc_subset_Icc (ha.trans hc.1) hbt)))]
          rw [← PiLp.sub_apply, congrArg (fun q : EuclideanSpace ℝ (Fin 4) ↦ q 1) hcb_vec,
            coord_intervalIntegral ((intervalIntegrable_iff_integrableOn_Icc_of_le hc.2).mpr
              (hall_int.mono_set (Icc_subset_Icc (ha.trans hc.1) hbt))) 1]
          rfl
        have hint_cb : IntervalIntegrable (fun τ ↦ ν * x τ 0 * x τ 2 - ρ * x τ 1) volume c b :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hc.2).mpr
            (hf1_all.mono_set (Icc_subset_Icc (ha.trans hc.1) hbt))
        have hg_cb : IntervalIntegrable (fun τ ↦ M * g_ei τ) volume c b :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hc.2).mpr
            ((hg_ei_int.mono_set (Icc_subset_Icc (ha.trans hc.1) hbt)).const_mul M)
        have hle_cb : ∫ τ in c..b, (-(ν * x τ 0 * x τ 2 - ρ * x τ 1)) ≤
            ∫ τ in c..b, M * g_ei τ := by
          refine intervalIntegral.integral_mono_on hc.2 hint_cb.neg hg_cb fun τ hτ ↦ ?_
          have hτab : τ ∈ Icc a b := ⟨hc.1.trans hτ.1, hτ.2⟩
          have hτ' : τ ∈ Icc 0 tf := ⟨ha.trans hτab.1, hτab.2.trans hbt⟩
          have hM2 : -x τ 2 ≤ M := by
            have := min_le_right (x τ 1) (x τ 2); linarith [hM τ hτab]
          have h1 : ν * x τ 0 * (-x τ 2) ≤ ν * ‖x τ 0‖ * M := by
            rcases le_total 0 (-x τ 2) with hx2 | hx2
            · exact mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self _) hν) hM2 hx2
                (mul_nonneg hν (norm_nonneg _))
            · calc ν * x τ 0 * (-x τ 2) ≤ 0 :=
                  mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hν (hs_nn τ hτ')) hx2
                _ ≤ ν * ‖x τ 0‖ * M :=
                  mul_nonneg (mul_nonneg hν (norm_nonneg _)) hM0
          have h2 : ρ * x τ 1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hρ (hc_neg τ hτ)
          have h3 : 0 ≤ (ρ + δ + u₁ τ) * M :=
            mul_nonneg (add_nonneg (add_nonneg hρ hδ) (hu_bnd τ hτ').1.1) hM0
          have hneg_eq : -(ν * x τ 0 * x τ 2 - ρ * x τ 1) =
              ν * x τ 0 * (-x τ 2) + ρ * x τ 1 := by ring
          have hdist : M * g_ei τ = ν * ‖x τ 0‖ * M + (ρ + δ + u₁ τ) * M := by
            dsimp only [g_ei]; ring
          linarith
        have hg_ac : IntervalIntegrable (fun τ ↦ M * g_ei τ) volume a c :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hc.1).mpr
            ((hg_ei_int.mono_set (Icc_subset_Icc ha (hc.2.trans hbt))).const_mul M)
        have hsplit : (∫ τ in a..c, M * g_ei τ) + (∫ τ in c..b, M * g_ei τ) =
            ∫ τ in a..b, M * g_ei τ :=
          intervalIntegral.integral_add_adjacent_intervals hg_ac hg_cb
        have h_ac_nn : 0 ≤ ∫ τ in a..c, M * g_ei τ :=
          intervalIntegral.integral_nonneg hc.1 fun τ hτ ↦ hg_nonneg τ ⟨hτ.1, hτ.2.trans hc.2⟩
        rw [intervalIntegral.integral_neg] at hle_cb
        linarith
    have h_ib : -x b 2 ≤ ∫ τ in a..b, M * g_ei τ := by
      rcases le_or_gt 0 (x b 2) with hb2 | hb2
      · calc -x b 2 ≤ 0 := by linarith
          _ ≤ ∫ τ in a..b, M * g_ei τ := intervalIntegral.integral_nonneg hab hg_nonneg
      · have ha2 : 0 ≤ x a 2 := by
          have := min_le_right (x a 1) (x a 2); dsimp only at hfa; linarith
        obtain ⟨c, hc, hci, hc_neg⟩ := last_zero_of_continuousOn hab
          ((coord_continuousOn hx_cont 2).mono (Icc_subset_Icc ha hbt)) ha2 hb2
        have hdiff : x b 2 - x c 2 = ∫ τ in c..b, (ρ * x τ 1 - δ * x τ 2 - u₁ τ * x τ 2) := by
          have hc_int : IntervalIntegrable
              (fun τ ↦ seirControlledField ν ρ δ (x τ) (u₁ τ) (u₂ τ)) volume 0 c :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le (ha.trans hc.1)).mpr
              (hall_int.mono_set (Icc_subset_Icc_right (hc.2.trans hbt)))
          have hcb_vec :
              x b - x c = ∫ τ in c..b, seirControlledField ν ρ δ (x τ) (u₁ τ) (u₂ τ) := by
            rw [hx_sol b ⟨ha.trans hab, hbt⟩, hx_sol c ⟨ha.trans hc.1, hc.2.trans hbt⟩,
              add_sub_add_left_eq_sub, sub_eq_iff_eq_add',
              intervalIntegral.integral_add_adjacent_intervals hc_int
                ((intervalIntegrable_iff_integrableOn_Icc_of_le hc.2).mpr
                  (hall_int.mono_set (Icc_subset_Icc (ha.trans hc.1) hbt)))]
          rw [← PiLp.sub_apply, congrArg (fun q : EuclideanSpace ℝ (Fin 4) ↦ q 2) hcb_vec,
            coord_intervalIntegral ((intervalIntegrable_iff_integrableOn_Icc_of_le hc.2).mpr
              (hall_int.mono_set (Icc_subset_Icc (ha.trans hc.1) hbt))) 2]
          rfl
        have hint_cb : IntervalIntegrable
            (fun τ ↦ ρ * x τ 1 - δ * x τ 2 - u₁ τ * x τ 2) volume c b :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hc.2).mpr
            (hf2_all.mono_set (Icc_subset_Icc (ha.trans hc.1) hbt))
        have hg_cb : IntervalIntegrable (fun τ ↦ M * g_ei τ) volume c b :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hc.2).mpr
            ((hg_ei_int.mono_set (Icc_subset_Icc (ha.trans hc.1) hbt)).const_mul M)
        have hle_cb : ∫ τ in c..b, (-(ρ * x τ 1 - δ * x τ 2 - u₁ τ * x τ 2)) ≤
            ∫ τ in c..b, M * g_ei τ := by
          refine intervalIntegral.integral_mono_on hc.2 hint_cb.neg hg_cb fun τ hτ ↦ ?_
          have hτab : τ ∈ Icc a b := ⟨hc.1.trans hτ.1, hτ.2⟩
          have hτ' : τ ∈ Icc 0 tf := ⟨ha.trans hτab.1, hτab.2.trans hbt⟩
          have hM1 : -x τ 1 ≤ M := by
            have := min_le_left (x τ 1) (x τ 2); linarith [hM τ hτab]
          have h1 : ρ * (-x τ 1) ≤ ρ * M := mul_le_mul_of_nonneg_left hM1 hρ
          have h2 : (δ + u₁ τ) * x τ 2 ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (add_nonneg hδ (hu_bnd τ hτ').1.1) (hc_neg τ hτ)
          have h3 : 0 ≤ (ν * ‖x τ 0‖ + δ + u₁ τ) * M :=
            mul_nonneg (add_nonneg (add_nonneg (mul_nonneg hν (norm_nonneg _)) hδ)
              (hu_bnd τ hτ').1.1) hM0
          have hneg_eq : -(ρ * x τ 1 - δ * x τ 2 - u₁ τ * x τ 2) =
              ρ * (-x τ 1) + (δ + u₁ τ) * x τ 2 := by ring
          have hdist : M * g_ei τ = ρ * M + (ν * ‖x τ 0‖ + δ + u₁ τ) * M := by
            dsimp only [g_ei]; ring
          linarith
        have hg_ac : IntervalIntegrable (fun τ ↦ M * g_ei τ) volume a c :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hc.1).mpr
            ((hg_ei_int.mono_set (Icc_subset_Icc ha (hc.2.trans hbt))).const_mul M)
        have hsplit : (∫ τ in a..c, M * g_ei τ) + (∫ τ in c..b, M * g_ei τ) =
            ∫ τ in a..b, M * g_ei τ :=
          intervalIntegral.integral_add_adjacent_intervals hg_ac hg_cb
        have h_ac_nn : 0 ≤ ∫ τ in a..c, M * g_ei τ :=
          intervalIntegral.integral_nonneg hc.1 fun τ hτ ↦ hg_nonneg τ ⟨hτ.1, hτ.2.trans hc.2⟩
        rw [intervalIntegral.integral_neg] at hle_cb
        linarith
    rw [intervalIntegral.integral_const_mul] at h_eb h_ib
    have hmin_neg : -min (x b 1) (x b 2) = max (-x b 1) (-x b 2) := by
      rcases le_total (x b 1) (x b 2) with h | h
      · rw [min_eq_left h, max_eq_left (neg_le_neg h)]
      · rw [min_eq_right h, max_eq_right (neg_le_neg h)]
    rw [hmin_neg]
    exact max_le h_eb h_ib
  have he_nn : ∀ t ∈ Icc 0 tf, 0 ≤ x t 1 := fun t ht ↦ (le_min_iff.mp (hei_nn t ht)).1
  have hi_nn : ∀ t ∈ Icc 0 tf, 0 ≤ x t 2 := fun t ht ↦ (le_min_iff.mp (hei_nn t ht)).2
  have hr_nn : ∀ t ∈ Icc 0 tf, 0 ≤ x t 3 := by
    intro t ht
    have hxt := hx_sol t ht
    have hr_eq : x t 3 = r₀ + ∫ τ in (0 : ℝ)..t, (δ * x τ 2 + u₁ τ * x τ 2 + u₂ τ * x τ 0) := by
      rw [congrArg (fun q : EuclideanSpace ℝ (Fin 4) ↦ q 3) hxt, PiLp.add_apply, seirVec_three,
        coord_intervalIntegral ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hall_int.mono_set (Icc_subset_Icc_right ht.2))) 3]
      rfl
    have hint_nn : 0 ≤ ∫ τ in (0 : ℝ)..t, (δ * x τ 2 + u₁ τ * x τ 2 + u₂ τ * x τ 0) := by
      refine intervalIntegral.integral_nonneg ht.1 fun τ hτ ↦ ?_
      have hτ' : τ ∈ Icc 0 tf := ⟨hτ.1, hτ.2.trans ht.2⟩
      exact add_nonneg (add_nonneg (mul_nonneg hδ (hi_nn τ hτ'))
        (mul_nonneg (hu_bnd τ hτ').1.1 (hi_nn τ hτ')))
        (mul_nonneg (hu_bnd τ hτ').2.1 (hs_nn τ hτ'))
    linarith
  intro t ht k
  have hst := hsum t ht
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl | rfl
  · exact ⟨hs_nn t ht, by linarith [he_nn t ht, hi_nn t ht, hr_nn t ht]⟩
  · exact ⟨he_nn t ht, by linarith [hs_nn t ht, hi_nn t ht, hr_nn t ht]⟩
  · exact ⟨hi_nn t ht, by linarith [hs_nn t ht, he_nn t ht, hr_nn t ht]⟩
  · exact ⟨hr_nn t ht, by linarith [hs_nn t ht, he_nn t ht, hi_nn t ht]⟩

end Papers.arxiv_1908_07974
