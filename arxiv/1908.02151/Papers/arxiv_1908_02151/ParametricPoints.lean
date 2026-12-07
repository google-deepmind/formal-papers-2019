module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanley Rabinowitz, "Relationships Between
   Six Incircles", arXiv:1908.02151 (v2), https://arxiv.org/abs/1908.02151v2. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Papers.arxiv_1908_02151.Basic
public import Papers.arxiv_1908_02151.TrigModel

import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Geometry.Euclidean.Volume.Triangle

/-!
# Linear and One-Parameter Reciprocal Inradius Families

This module formalizes Section 7 of Stanley Rabinowitz, *Relationships Between Six Incircles*
(`arXiv:1908.02151v2`, lines 497–631), establishing linear and one-parameter reciprocal inradius
identities for the six cevian subtriangles `T_1, ..., T_6` of an interior point `M ∈ T.interior`,
together with explicit Euclidean plane witnesses demonstrating joint non-vacuity.

## Main definitions

* `Papers.arxiv_1908_02151.trigDiff73`: trigonometric residual controlling
  `1 / r_1 + 1 / r_4 + 1 / r_6 - (1 / r_2 + 1 / r_3 + 1 / r_5)` after cancellation of `MA` and `MD`.
* `Papers.arxiv_1908_02151.trigDiff72`: trigonometric residual controlling
  `1 / r_1 + 1 / r_3 + 1 / r_4 - (1 / r_2 + 1 / r_5 + 1 / r_6)`.
* `Papers.arxiv_1908_02151.witnessTriangle`, `Papers.arxiv_1908_02151.witnessPoint`: explicit
  Euclidean plane triangle and interior point realizing any admissible angle quadruple
  `(a, b, c, d)`.

## Main statements

* `Papers.arxiv_1908_02151.thm_linear`: for `(a, b, c, d) = (π / 18, π / 6, 4π / 9, π / 9)`,
  `5 * r_1 + 6 * r_2 + r_4 = r_3 + 3 * r_5 + 15 * r_6`.
* `Papers.arxiv_1908_02151.thm_6thinvIncircles`: for `(a, b, c, d) = (4t, 5t, 3t, 2t)`,
  `1 / r_1 + 1 / r_3 + 1 / r_4 = 1 / r_2 + 1 / r_5 + 1 / r_6`.
* `Papers.arxiv_1908_02151.thm_5invIncircles_case1` ..
  `Papers.arxiv_1908_02151.thm_5invIncircles_case5` and
  `Papers.arxiv_1908_02151.thm_5invIncircles`: all five one-parameter families of Figure
  `fig:parametric1` satisfy `1 / r_1 + 1 / r_4 + 1 / r_6 = 1 / r_2 + 1 / r_3 + 1 / r_5`.
* `Papers.arxiv_1908_02151.exists_interior_point_with_angles`,
  `Papers.arxiv_1908_02151.witness_thm_linear`,
  `Papers.arxiv_1908_02151.witness_thm_6thinvIncircles`,
  `Papers.arxiv_1908_02151.witness_thm_5invIncircles_case1` ..
  `Papers.arxiv_1908_02151.witness_thm_5invIncircles_case5`: concrete Euclidean plane
  witnesses in `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

* `sixIncircles.tex`:
  - Section 7 (`Other Points`, lines 497–631): Theorems ,
    , and , and Figures
    , , and .

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1908_02151

open Affine Affine.Simplex EuclideanGeometry

section Theorem71Linear

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private lemma sin_pi_div_two_add (x : ℝ) : Real.sin (Real.pi / 2 + x) = Real.cos x := by
  rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring

private lemma pow_three_eq_mul_sq (x : ℝ) : x ^ 3 = x * x ^ 2 := by ring
private lemma pow_four_eq_sq_sq (x : ℝ) : x ^ 4 = (x ^ 2) ^ 2 := by ring
private lemma pow_five_eq_mul_sq (x : ℝ) : x ^ 5 = x * (x ^ 2) ^ 2 := by ring
private lemma pow_six_eq_sq_cube (x : ℝ) : x ^ 6 = (x ^ 2) ^ 3 := by ring
private lemma pow_seven_eq_mul_sq (x : ℝ) : x ^ 7 = x * (x ^ 2) ^ 3 := by ring
private lemma pow_eight_eq_sq_four (x : ℝ) : x ^ 8 = (x ^ 2) ^ 4 := by ring
private lemma pow_nine_eq_mul_sq (x : ℝ) : x ^ 9 = x * (x ^ 2) ^ 4 := by ring
private lemma pow_ten_eq_sq_five (x : ℝ) : x ^ 10 = (x ^ 2) ^ 5 := by ring
private lemma pow_eleven_eq_mul_sq (x : ℝ) : x ^ 11 = x * (x ^ 2) ^ 5 := by ring
private lemma pow_twelve_eq_sq_six (x : ℝ) : x ^ 12 = (x ^ 2) ^ 6 := by ring
private lemma pow_thirteen_eq_mul_sq (x : ℝ) : x ^ 13 = x * (x ^ 2) ^ 6 := by ring
private lemma pow_fourteen_eq_sq_seven (x : ℝ) : x ^ 14 = (x ^ 2) ^ 7 := by ring

private lemma pow_four_eq_mul_cube (x : ℝ) : x ^ 4 = x * x ^ 3 := by ring
private lemma pow_five_eq_sq_mul_cube (x : ℝ) : x ^ 5 = x ^ 2 * x ^ 3 := by ring
private lemma pow_six_eq_cube_sq (x : ℝ) : x ^ 6 = (x ^ 3) ^ 2 := by ring
private lemma pow_seven_eq_mul_cube_sq (x : ℝ) : x ^ 7 = x * (x ^ 3) ^ 2 := by ring
private lemma pow_eight_eq_sq_mul_cube_sq (x : ℝ) : x ^ 8 = x ^ 2 * (x ^ 3) ^ 2 := by ring
private lemma pow_nine_eq_cube_cube (x : ℝ) : x ^ 9 = (x ^ 3) ^ 3 := by ring
private lemma pow_ten_eq_mul_cube_cube (x : ℝ) : x ^ 10 = x * (x ^ 3) ^ 3 := by ring

private lemma sin_pi_div_eighteen_cubed :
    Real.sin (Real.pi / 18) ^ 3 = (6 * Real.sin (Real.pi / 18) - 1) / 8 := by
  have h1 := Real.sin_three_mul (Real.pi / 18)
  rw [show 3 * (Real.pi / 18) = Real.pi / 6 by ring, Real.sin_pi_div_six] at h1; linarith

private lemma cos_pi_div_eighteen_sq :
    Real.cos (Real.pi / 18) ^ 2 = 1 - Real.sin (Real.pi / 18) ^ 2 := by
  linarith [Real.sin_sq_add_cos_sq (Real.pi / 18)]

private lemma sqrt_three_eq_cos_pi_div_eighteen :
    Real.sqrt 3 = (2 - 8 * Real.sin (Real.pi / 18) ^ 2) * Real.cos (Real.pi / 18) := by
  have h1 := Real.cos_three_mul (Real.pi / 18)
  rw [show 3 * (Real.pi / 18) = Real.pi / 6 by ring, Real.cos_pi_div_six,
    pow_three_eq_mul_sq, cos_pi_div_eighteen_sq] at h1; linarith

private lemma sin_pi_div_nine_eq :
    Real.sin (Real.pi / 9) = 2 * Real.sin (Real.pi / 18) * Real.cos (Real.pi / 18) := by
  rw [show Real.pi / 9 = 2 * (Real.pi / 18) by ring, Real.sin_two_mul]

private lemma cos_pi_div_nine_eq :
    Real.cos (Real.pi / 9) = 1 - 2 * Real.sin (Real.pi / 18) ^ 2 := by
  rw [show Real.pi / 9 = 2 * (Real.pi / 18) by ring, Real.cos_two_mul, cos_pi_div_eighteen_sq]; ring

private lemma sin_four_pi_div_nine_eq : Real.sin (4 * Real.pi / 9) = Real.cos (Real.pi / 18) := by
  rw [show 4 * Real.pi / 9 = Real.pi / 2 - Real.pi / 18 by ring, Real.sin_pi_div_two_sub]

private lemma sin_five_pi_div_nine_eq : Real.sin (5 * Real.pi / 9) = Real.cos (Real.pi / 18) := by
  rw [show 5 * Real.pi / 9 = Real.pi / 2 + Real.pi / 18 by ring, sin_pi_div_two_add]

private lemma sin_eleven_pi_div_eighteen_eq :
    Real.sin (11 * Real.pi / 18) = 1 - 2 * Real.sin (Real.pi / 18) ^ 2 := by
  rw [show 11 * Real.pi / 18 = Real.pi / 2 + Real.pi / 9 by ring,
    sin_pi_div_two_add, cos_pi_div_nine_eq]

private lemma sin_thirteen_pi_div_eighteen_eq :
    Real.sin (13 * Real.pi / 18) =
      1 - 8 * Real.sin (Real.pi / 18) ^ 2 * Real.cos (Real.pi / 18) ^ 2 := by
  rw [show 13 * Real.pi / 18 = Real.pi / 2 + 2 * (Real.pi / 9) by ring,
    sin_pi_div_two_add, Real.cos_two_mul, cos_pi_div_nine_eq, cos_pi_div_eighteen_sq]; ring

private lemma sin_seven_pi_div_nine_eq :
    Real.sin (7 * Real.pi / 9) = 4 * Real.sin (Real.pi / 18) * Real.cos (Real.pi / 18) *
      (1 - 2 * Real.sin (Real.pi / 18) ^ 2) := by
  rw [show 7 * Real.pi / 9 = Real.pi - 2 * (Real.pi / 9) by ring,
    Real.sin_pi_sub, Real.sin_two_mul, sin_pi_div_nine_eq, cos_pi_div_nine_eq]; ring

private lemma sin_two_pi_div_nine_eq :
    Real.sin (2 * Real.pi / 9) = 4 * Real.sin (Real.pi / 18) * Real.cos (Real.pi / 18) *
      (1 - 2 * Real.sin (Real.pi / 18) ^ 2) := by
  rw [show 2 * Real.pi / 9 = Real.pi - 7 * Real.pi / 9 by ring, Real.sin_pi_sub,
    sin_seven_pi_div_nine_eq]

private lemma cs_pow_rel {c s : ℝ} (hc2 : c ^ 2 = 1 - s ^ 2) (hs3 : s ^ 3 = (6 * s - 1) / 8) :
    c ^ 3 = c * (1 - s ^ 2) ∧ c ^ 4 = (1 - s ^ 2) ^ 2 ∧ c ^ 5 = c * (1 - s ^ 2) ^ 2 ∧
    s ^ 4 = s * ((6 * s - 1) / 8) ∧ s ^ 5 = s ^ 2 * ((6 * s - 1) / 8) ∧
    s ^ 6 = ((6 * s - 1) / 8) ^ 2 ∧ s ^ 7 = s * ((6 * s - 1) / 8) ^ 2 ∧
    s ^ 8 = s ^ 2 * ((6 * s - 1) / 8) ^ 2 ∧ s ^ 9 = ((6 * s - 1) / 8) ^ 3 ∧
    s ^ 10 = s * ((6 * s - 1) / 8) ^ 3 ∧ s ^ 12 = ((6 * s - 1) / 8) ^ 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pow_three_eq_mul_sq, hc2]
  · rw [pow_four_eq_sq_sq, hc2]
  · rw [pow_five_eq_mul_sq, hc2]
  · rw [pow_four_eq_mul_cube, hs3]
  · rw [pow_five_eq_sq_mul_cube, hs3]
  · rw [pow_six_eq_cube_sq, hs3]
  · rw [pow_seven_eq_mul_cube_sq, hs3]
  · rw [pow_eight_eq_sq_mul_cube_sq, hs3]
  · rw [pow_nine_eq_cube_cube, hs3]
  · rw [pow_ten_eq_mul_cube_cube, hs3]
  · rw [show (12 : ℕ) = 3 * 4 by norm_num, pow_mul, hs3]

private lemma dist_MA_linear_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior)
    (ha : anglePBA T M = Real.pi / 18) (hb : anglePBC T M = Real.pi / 6)
    (hc : anglePCB T M = 4 * Real.pi / 9) (hd : anglePCA T M = Real.pi / 9) :
    dist M (T.points 0) = 2 * T.circumradius * ((Real.sqrt 3 / 6) *
      (1 + Real.sin (Real.pi / 18) - 2 * Real.sin (Real.pi / 18) ^ 2)) /
      (1 - 2 * Real.sin (Real.pi / 18) ^ 2) := by
  rw [dist_MA_eq T hM, ha, hb, hc, hd,
    show Real.pi / 6 + 4 * Real.pi / 9 = 11 * Real.pi / 18 by ring,
    show 4 * Real.pi / 9 + Real.pi / 9 = 5 * Real.pi / 9 by ring,
    show Real.pi / 18 + Real.pi / 6 + 4 * Real.pi / 9 + Real.pi / 9 = 7 * Real.pi / 9 by ring,
    sin_five_pi_div_nine_eq, sin_eleven_pi_div_eighteen_eq, sin_seven_pi_div_nine_eq,
    sin_four_pi_div_nine_eq, sqrt_three_eq_cos_pi_div_eighteen]
  have hs_pos : 0 < Real.sin (Real.pi / 18) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hc_pos : 0 < Real.cos (Real.pi / 18) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h28 : 0 < 2 - 8 * Real.sin (Real.pi / 18) ^ 2 :=
    pos_of_mul_pos_left
      (by linarith [sqrt_three_eq_cos_pi_div_eighteen,
        Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]) hc_pos.le
  have hc2 := cos_pi_div_eighteen_sq; have hs3 := sin_pi_div_eighteen_cubed
  generalize Real.sin (Real.pi / 18) = s at hs_pos h28 hc2 hs3 ⊢
  generalize Real.cos (Real.pi / 18) = c at hc_pos hc2 ⊢
  have ⟨_, hc4, _, hs4, hs5, hs6, hs7, hs8, hs9, hs10, _⟩ := cs_pow_rel hc2 hs3
  have hrad_eq : (c * (1 - 2 * s ^ 2) * c - 4 * s * c * (1 - 2 * s ^ 2) * c) ^ 2 +
      (c * (1 - 2 * s ^ 2) * s) ^ 2 = ((2 - 8 * s ^ 2) * c / 6 * (1 + s - 2 * s ^ 2)) ^ 2 := by
    ring_nf; rw [hc4, hc2]
    ring_nf; rw [hs10, hs9, hs8, hs7, hs6, hs5, hs4, hs3]
    ring_nf; rw [hs4, hs3]
    ring
  have hpos_factor : 0 < 1 + s - 2 * s ^ 2 := by nlinarith
  rw [hrad_eq, Real.sqrt_sq (by positivity)]

private lemma thm_linear_r1 {R s c : ℝ} (hR : 0 < R) (hs : 0 < s) (hc : 0 < c)
    (h12s : 0 < 1 - 2 * s ^ 2) (h14s : 0 < 1 - 4 * s ^ 2) (h28 : 0 < 2 - 8 * s ^ 2)
    (hpos_factor : 0 < 1 + s - 2 * s ^ 2)
    (hdenom_pos : 0 < 4 * s * c * (1 - 2 * s ^ 2) * c * (1 - 2 * s ^ 2) -
      1 / 2 * c * (4 * s * c * (1 - 2 * s ^ 2)))
    (hc2 : c ^ 2 = 1 - s ^ 2) (hs3 : s ^ 3 = (6 * s - 1) / 8) :
    2 * R ^ 2 * (4 * s * c * (1 - 2 * s ^ 2)) ^ 2 * s * (1 / 2) * c ^ 2 * c /
      ((1 - 2 * s ^ 2) * (4 * s * c * (1 - 2 * s ^ 2) * c * (1 - 2 * s ^ 2) -
        1 / 2 * c * (4 * s * c * (1 - 2 * s ^ 2)))) /
      ((2 * R * (4 * s * c * (1 - 2 * s ^ 2)) * c / (1 - 2 * s ^ 2) +
        2 * R * ((2 - 8 * s ^ 2) * c / 6 * (1 + s - 2 * s ^ 2)) / (1 - 2 * s ^ 2) *
          (1 / 2 * c * (4 * s * c * (1 - 2 * s ^ 2))) /
          (4 * s * c * (1 - 2 * s ^ 2) * c * (1 - 2 * s ^ 2) -
            1 / 2 * c * (4 * s * c * (1 - 2 * s ^ 2))) +
        2 * R * (4 * s * c * (1 - 2 * s ^ 2)) * (s * c * c) /
          (4 * s * c * (1 - 2 * s ^ 2) * c * (1 - 2 * s ^ 2) -
            1 / 2 * c * (4 * s * c * (1 - 2 * s ^ 2)))) / 2) =
      R * (4 * c * s ^ 2 + 4 * c * s - 2 * c + 2 * s + 1) := by
  have ⟨_, _, _, hs4, hs5, hs6, hs7, hs8, hs9, _, _⟩ := cs_pow_rel hc2 hs3
  have hden_fac : 4 * s * c * (1 - 2 * s ^ 2) * c * (1 - 2 * s ^ 2) -
      1 / 2 * c * (4 * s * c * (1 - 2 * s ^ 2)) =
      2 * s * c ^ 2 * (1 - 2 * s ^ 2) * (1 - 4 * s ^ 2) := by ring
  rw [div_eq_iff (by positivity), hden_fac]
  field_simp [h12s.ne', h14s.ne']
  ring_nf
  simp only [hc2]
  ring_nf
  simp only [hs9, hs8, hs7, hs6, hs5, hs4, hs3]
  ring_nf
  simp only [hs4, hs3]
  ring

private lemma thm_linear_r2 {R s c : ℝ} (hR : 0 < R) (hs : 0 < s) (hc : 0 < c)
    (h12s : 0 < 1 - 2 * s ^ 2) (h14s : 0 < 1 - 4 * s ^ 2) (h28 : 0 < 2 - 8 * s ^ 2)
    (hpos_factor : 0 < 1 + s - 2 * s ^ 2)
    (hdenom_pos : 0 < 4 * s * c * (1 - 2 * s ^ 2) * c * (1 - 2 * s ^ 2) -
      1 / 2 * c * (4 * s * c * (1 - 2 * s ^ 2)))
    (hc2 : c ^ 2 = 1 - s ^ 2) (hs3 : s ^ 3 = (6 * s - 1) / 8) :
    2 * R ^ 2 * (4 * s * c * (1 - 2 * s ^ 2)) ^ 2 * (1 / 2) ^ 2 * c *
      (2 * s * c) * (4 * s * c * (1 - 2 * s ^ 2)) /
      ((1 - 2 * s ^ 2) * (4 * s * c * (1 - 2 * s ^ 2) * c * (1 - 2 * s ^ 2) -
        1 / 2 * c * (4 * s * c * (1 - 2 * s ^ 2)))) /
      ((2 * R * (4 * s * c * (1 - 2 * s ^ 2)) * (1 / 2) / (1 - 2 * s ^ 2) +
        2 * R * ((2 - 8 * s ^ 2) * c / 6 * (1 + s - 2 * s ^ 2)) / (1 - 2 * s ^ 2) *
          (1 / 2 * c * (4 * s * c * (1 - 2 * s ^ 2))) /
          (4 * s * c * (1 - 2 * s ^ 2) * c * (1 - 2 * s ^ 2) -
            1 / 2 * c * (4 * s * c * (1 - 2 * s ^ 2))) +
        2 * R * (4 * s * c * (1 - 2 * s ^ 2)) *
          (1 / 2 * (2 * s * c) * (4 * s * c * (1 - 2 * s ^ 2))) /
          (4 * s * c * (1 - 2 * s ^ 2) * c * (1 - 2 * s ^ 2) -
            1 / 2 * c * (4 * s * c * (1 - 2 * s ^ 2)))) / 2) =
      R * s := by
  have ⟨_, _, _, hs4, hs5, hs6, _, hs8, _, _, _⟩ := cs_pow_rel hc2 hs3
  have hden_fac : 4 * s * c * (1 - 2 * s ^ 2) * c * (1 - 2 * s ^ 2) -
      1 / 2 * c * (4 * s * c * (1 - 2 * s ^ 2)) =
      2 * s * c ^ 2 * (1 - 2 * s ^ 2) * (1 - 4 * s ^ 2) := by ring
  rw [div_eq_iff (by positivity), hden_fac]
  field_simp [h12s.ne', h14s.ne']
  ring_nf
  simp only [hc2]
  ring_nf
  simp only [hs8, hs6, hs5, hs4, hs3]
  ring_nf
  simp only [hs4, hs3]
  ring

private lemma thm_linear_r3 {R s c : ℝ} (hR : 0 < R) (hs : 0 < s) (hc : 0 < c)
    (h12s : 0 < 1 - 2 * s ^ 2) (h13 : 0 < 1 - 8 * s ^ 2 * c ^ 2)
    (_h1s2' : 1 - s - s ^ 2 * 2 ≠ 0)
    (hc2 : c ^ 2 = 1 - s ^ 2) (hs3 : s ^ 3 = (6 * s - 1) / 8) :
    2 * R ^ 2 * (4 * s * c * (1 - 2 * s ^ 2)) ^ 2 * (1 / 2) ^ 2 *
      (2 * s * c) / ((1 - 2 * s ^ 2) * (1 - 8 * s ^ 2 * c ^ 2)) /
      ((2 * R * (4 * s * c * (1 - 2 * s ^ 2)) * (1 / 2) / (1 - 2 * s ^ 2) +
        2 * R * (4 * s * c * (1 - 2 * s ^ 2)) * (1 / 2) * (2 * s * c) /
          ((1 - 8 * s ^ 2 * c ^ 2) * (1 - 2 * s ^ 2)) +
        2 * R * (4 * s * c * (1 - 2 * s ^ 2)) * (1 / 2) /
          (1 - 8 * s ^ 2 * c ^ 2)) / 2) =
      R * (12 * c * s ^ 2 - 8 * c * s + c - 2 * s ^ 2 + 4 * s - 1 / 2) := by
  have ⟨hc3, _, _, hs4, hs5, hs6, _, _, _, _, _⟩ := cs_pow_rel hc2 hs3
  have h13' : 1 - s ^ 2 * c ^ 2 * 8 ≠ 0 := by intro h; apply h13.ne'; linear_combination h
  rw [div_eq_iff (by positivity), show 1 - 8 * s ^ 2 * c ^ 2 = 1 - s ^ 2 * c ^ 2 * 8 by ring]
  field_simp [h12s.ne', h13', _h1s2']
  ring_nf
  simp only [hc3, hc2]
  ring_nf
  simp only [hs6, hs5, hs4, hs3]
  ring_nf
  simp only [hs3]
  ring

private lemma thm_linear_r4 {R s c : ℝ} (hR : 0 < R) (hs : 0 < s) (hc : 0 < c)
    (h12s : 0 < 1 - 2 * s ^ 2) (h13 : 0 < 1 - 8 * s ^ 2 * c ^ 2) (h28 : 0 < 2 - 8 * s ^ 2)
    (hpos_factor : 0 < 1 + s - 2 * s ^ 2)
    (hc2 : c ^ 2 = 1 - s ^ 2) (hs3 : s ^ 3 = (6 * s - 1) / 8) :
    2 * R ^ 2 * (4 * s * c * (1 - 2 * s ^ 2)) * c * s * (1 / 2) *
      (2 * s * c) / ((1 - 2 * s ^ 2) * (1 - 8 * s ^ 2 * c ^ 2)) /
      ((2 * R * ((2 - 8 * s ^ 2) * c / 6 * (1 + s - 2 * s ^ 2)) / (1 - 2 * s ^ 2) +
        2 * R * (4 * s * c * (1 - 2 * s ^ 2)) * (1 / 2) * (2 * s * c) /
          ((1 - 8 * s ^ 2 * c ^ 2) * (1 - 2 * s ^ 2)) +
        2 * R * c * s / (1 - 8 * s ^ 2 * c ^ 2)) / 2) =
      R * (12 * c * s ^ 2 - 8 * c * s + c + 4 * s ^ 2 - 3 * s + 1 / 2) := by
  have ⟨hc3, _, _, hs4, hs5, hs6, hs7, hs8, hs9, hs10, _⟩ := cs_pow_rel hc2 hs3
  have h13' : 1 - s ^ 2 * c ^ 2 * 8 ≠ 0 := by intro h; apply h13.ne'; linear_combination h
  rw [div_eq_iff (by positivity), show 1 - 8 * s ^ 2 * c ^ 2 = 1 - s ^ 2 * c ^ 2 * 8 by ring]
  field_simp [h12s.ne', h13']
  ring_nf
  simp only [hc3, hc2]
  ring_nf
  simp only [hs10, hs9, hs8, hs7, hs6, hs5, hs4, hs3]
  ring_nf
  simp only [hs4, hs3]
  ring

private lemma thm_linear_r5 {R s c : ℝ} (hR : 0 < R) (hs : 0 < s) (hc : 0 < c)
    (h12s : 0 < 1 - 2 * s ^ 2) (h28 : 0 < 2 - 8 * s ^ 2)
    (hpos_factor : 0 < 1 + s - 2 * s ^ 2)
    (hc2 : c ^ 2 = 1 - s ^ 2) (hs3 : s ^ 3 = (6 * s - 1) / 8) :
    2 * R ^ 2 * (4 * s * c * (1 - 2 * s ^ 2)) *
      (4 * s * c * (1 - 2 * s ^ 2)) * s * c * (2 * s * c) /
      ((1 - 2 * s ^ 2) * ((2 - 8 * s ^ 2) * c / 2)) /
      ((2 * R * ((2 - 8 * s ^ 2) * c / 6 * (1 + s - 2 * s ^ 2)) / (1 - 2 * s ^ 2) +
        2 * R * (4 * s * c * (1 - 2 * s ^ 2)) * c * s /
          ((2 - 8 * s ^ 2) * c / 2 * (1 - 2 * s ^ 2)) +
        2 * R * (4 * s * c * (1 - 2 * s ^ 2)) * (2 * s * c) /
          ((2 - 8 * s ^ 2) * c / 2)) / 2) =
      R * (2 * s ^ 2 + 3 * s - 1 / 2) := by
  have ⟨_, _, _, hs4, hs5, hs6, hs7, hs8, _, hs10, _⟩ := cs_pow_rel hc2 hs3
  have h28' : 2 - s ^ 2 * 8 ≠ 0 := by intro h; apply h28.ne'; linear_combination h
  have hden_ne : (2 * R * ((2 - 8 * s ^ 2) * c / 6 * (1 + s - 2 * s ^ 2)) / (1 - 2 * s ^ 2) +
      2 * R * (4 * s * c * (1 - 2 * s ^ 2)) * c * s /
        ((2 - 8 * s ^ 2) * c / 2 * (1 - 2 * s ^ 2)) +
      2 * R * (4 * s * c * (1 - 2 * s ^ 2)) * (2 * s * c) /
        ((2 - 8 * s ^ 2) * c / 2)) / 2 ≠ 0 := by
    have h1 : 0 < 2 * R * ((2 - 8 * s ^ 2) * c / 6 * (1 + s - 2 * s ^ 2)) / (1 - 2 * s ^ 2) := by
      positivity
    have h2 : 0 < 2 * R * (4 * s * c * (1 - 2 * s ^ 2)) * c * s /
        ((2 - 8 * s ^ 2) * c / 2 * (1 - 2 * s ^ 2)) := by positivity
    have h3 : 0 < 2 * R * (4 * s * c * (1 - 2 * s ^ 2)) * (2 * s * c) /
        ((2 - 8 * s ^ 2) * c / 2) := by positivity
    linarith
  rw [div_eq_iff hden_ne]
  field_simp [h12s.ne', hc.ne', h28']
  ring_nf
  simp only [hc2]
  ring_nf
  simp only [hs10, hs8, hs7, hs6, hs5, hs4, hs3]
  ring_nf
  simp only [hs4, hs3]
  ring

private lemma thm_linear_r6 {R s c : ℝ} (hR : 0 < R) (hs : 0 < s) (hc : 0 < c)
    (h12s : 0 < 1 - 2 * s ^ 2) (h28 : 0 < 2 - 8 * s ^ 2)
    (_hr3_pos : 0 < (2 - 8 * s ^ 2) * c / 2)
    (hc2 : c ^ 2 = 1 - s ^ 2) (hs3 : s ^ 3 = (6 * s - 1) / 8) :
    2 * R ^ 2 * (4 * s * c * (1 - 2 * s ^ 2)) ^ 2 * s * c ^ 2 /
      ((1 - 2 * s ^ 2) * ((2 - 8 * s ^ 2) * c / 2)) /
      ((2 * R * (4 * s * c * (1 - 2 * s ^ 2)) * c / (1 - 2 * s ^ 2) +
        2 * R * (4 * s * c * (1 - 2 * s ^ 2)) * c * s /
          ((2 - 8 * s ^ 2) * c / 2 * (1 - 2 * s ^ 2)) +
        2 * R * (4 * s * c * (1 - 2 * s ^ 2)) * c /
          ((2 - 8 * s ^ 2) * c / 2)) / 2) =
      R * (4 * c * s ^ 2 / 3 + 4 * c * s / 3 - 2 * c / 3 + 1 / 2) := by
  have ⟨_, _, _, hs4, hs5, hs6, _, _, _, _, _⟩ := cs_pow_rel hc2 hs3
  have h28' : 2 - s ^ 2 * 8 ≠ 0 := by intro h; apply h28.ne'; linear_combination h
  rw [div_eq_iff (by positivity)]
  field_simp [h12s.ne', _hr3_pos.ne', h28']
  ring_nf
  simp only [hc2]
  ring_nf
  simp only [hs6, hs5, hs4, hs3]
  ring_nf
  simp only [hs3]
  ring

/-- **Section 7**: If `M` is an interior point of `△ABC` with
`∠ M B A = 10° = π / 18`, `∠ M B C = 30° = π / 6`, `∠ M C B = 80° = 4π / 9`, and
`∠ M C A = 20° = π / 9`, then `5 r_1 + 6 r_2 + r_4 = r_3 + 3 r_5 + 15 r_6`. -/
theorem thm_linear (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior)
    (ha : anglePBA T M = Real.pi / 18) (hb : anglePBC T M = Real.pi / 6)
    (hc : anglePCB T M = 4 * Real.pi / 9) (hd : anglePCA T M = Real.pi / 9) :
    5 * (cevianSubtriangle1 T hM).inradius + 6 * (cevianSubtriangle2 T hM).inradius +
        (cevianSubtriangle4 T hM).inradius =
      (cevianSubtriangle3 T hM).inradius + 3 * (cevianSubtriangle5 T hM).inradius +
        15 * (cevianSubtriangle6 T hM).inradius := by
  have hMA := dist_MA_linear_eq T hM ha hb hc hd
  rw [subInradius1_eq, subInradius2_eq, subInradius3_eq, subInradius4_eq, subInradius5_eq,
    subInradius6_eq, subSemiperimeter1_eq_half_sum, subSemiperimeter2_eq_half_sum,
    subSemiperimeter3_eq_half_sum, subSemiperimeter4_eq_half_sum, subSemiperimeter5_eq_half_sum,
    subSemiperimeter6_eq_half_sum, subArea1_trig_eq, subArea2_trig_eq, subArea3_trig_eq,
    subArea4_trig_eq, subArea5_trig_eq, subArea6_trig_eq, dist_MD_eq T hM, dist_MB_eq T hM,
    dist_MC_eq T hM, dist_ME_eq T hM, dist_MF_eq T hM, dist_BD_eq T hM, dist_CD_eq T hM,
    dist_CE_eq T hM, dist_AE_eq T hM, dist_AF_eq T hM, dist_BF_eq T hM, hMA, ha, hb, hc, hd,
    show Real.pi / 18 + Real.pi / 6 + 4 * Real.pi / 9 + Real.pi / 9 = 7 * Real.pi / 9 by ring,
    show Real.pi / 18 + Real.pi / 6 + 4 * Real.pi / 9 = 2 * Real.pi / 3 by ring,
    show Real.pi / 6 + 4 * Real.pi / 9 + Real.pi / 9 = 13 * Real.pi / 18 by ring,
    show Real.pi / 18 + Real.pi / 6 = 2 * Real.pi / 9 by ring,
    show 4 * Real.pi / 9 + Real.pi / 9 = 5 * Real.pi / 9 by ring,
    show Real.pi / 6 + 4 * Real.pi / 9 = 11 * Real.pi / 18 by ring,
    show Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_three],
    Real.sin_pi_div_six, sin_pi_div_nine_eq, sin_two_pi_div_nine_eq, sin_four_pi_div_nine_eq,
    sin_five_pi_div_nine_eq, sin_eleven_pi_div_eighteen_eq, sin_thirteen_pi_div_eighteen_eq,
    sin_seven_pi_div_nine_eq]
  have hs_pos : 0 < Real.sin (Real.pi / 18) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hc_pos : 0 < Real.cos (Real.pi / 18) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h12s : 0 < 1 - 2 * Real.sin (Real.pi / 18) ^ 2 := by
    have : 0 < Real.cos (Real.pi / 9) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    linarith [cos_pi_div_nine_eq]
  have h13 : 0 < 1 - 8 * Real.sin (Real.pi / 18) ^ 2 * Real.cos (Real.pi / 18) ^ 2 := by
    have : 0 < Real.sin (13 * Real.pi / 18) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    linarith [sin_thirteen_pi_div_eighteen_eq]
  have h28 : 0 < 2 - 8 * Real.sin (Real.pi / 18) ^ 2 :=
    pos_of_mul_pos_left
      (by linarith [sqrt_three_eq_cos_pi_div_eighteen,
        Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]) hc_pos.le
  have h14s : 0 < 1 - 4 * Real.sin (Real.pi / 18) ^ 2 := by linarith
  have hc2 := cos_pi_div_eighteen_sq; have hs3 := sin_pi_div_eighteen_cubed
  rw [sqrt_three_eq_cos_pi_div_eighteen]
  generalize Real.sin (Real.pi / 18) = s at hs_pos h12s h13 h28 h14s hc2 hs3 ⊢
  generalize Real.cos (Real.pi / 18) = c at hc_pos h13 hc2 ⊢
  have hdenom_pos : 0 < 4 * s * c * (1 - 2 * s ^ 2) * c * (1 - 2 * s ^ 2) -
      1 / 2 * c * (4 * s * c * (1 - 2 * s ^ 2)) := by
    have hf : 4 * s * c * (1 - 2 * s ^ 2) * c * (1 - 2 * s ^ 2) -
        1 / 2 * c * (4 * s * c * (1 - 2 * s ^ 2)) =
        2 * s * c ^ 2 * (1 - 2 * s ^ 2) * (1 - 4 * s ^ 2) := by ring
    rw [hf]; positivity
  have hr3_pos : 0 < (2 - 8 * s ^ 2) * c / 2 := by positivity
  have hpos_factor : 0 < 1 + s - 2 * s ^ 2 := by nlinarith
  have h1s2' : 1 - s - s ^ 2 * 2 ≠ 0 := by
    have : 1 - s - 2 * s ^ 2 ≠ 0 := by
      have : s < 1 / 5 := by nlinarith
      have : 1 / 6 < s := by nlinarith
      nlinarith
    intro h; apply this; linear_combination h
  have hR_pos := T.circumradius_pos
  rw [thm_linear_r1 hR_pos hs_pos hc_pos h12s h14s h28 hpos_factor hdenom_pos hc2 hs3,
    thm_linear_r2 hR_pos hs_pos hc_pos h12s h14s h28 hpos_factor hdenom_pos hc2 hs3,
    thm_linear_r3 hR_pos hs_pos hc_pos h12s h13 h1s2' hc2 hs3,
    thm_linear_r4 hR_pos hs_pos hc_pos h12s h13 h28 hpos_factor hc2 hs3,
    thm_linear_r5 hR_pos hs_pos hc_pos h12s h28 hpos_factor hc2 hs3,
    thm_linear_r6 hR_pos hs_pos hc_pos h12s h28 hr3_pos hc2 hs3]
  ring

end Theorem71Linear

section ReciprocalInradiusReduction

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Trigonometric residual controlling `1 / r_1 + 1 / r_4 + 1 / r_6 - (1 / r_2 + 1 / r_3 + 1 / r_5)`
after cancellation of `MA` and `MD` and scaling by `2 * T.circumradius`. -/
noncomputable def trigDiff73 (a b c d : ℝ) : ℝ :=
  (Real.sin (a + b) * Real.sin (c + d) * Real.sin (b + c) -
    Real.sin b * Real.sin c * Real.sin (a + b + c + d)) *
    (Real.sin d * Real.sin (a + b) - Real.sin a * Real.sin (c + d)) /
    (Real.sin (a + b + c + d) * Real.sin a * Real.sin b * Real.sin c * Real.sin d *
      Real.sin (a + b) * Real.sin (c + d)) +
  1 / (Real.sin a * Real.sin (c + d)) -
  (Real.sin (b + c + d) + Real.sin d) / (Real.sin (a + b + c + d) * Real.sin b * Real.sin d) +
  (Real.sin (a + b + c) + Real.sin a) / (Real.sin (a + b + c + d) * Real.sin a * Real.sin c) -
  1 / (Real.sin d * Real.sin (a + b))

/-- Trigonometric residual controlling `1 / r_1 + 1 / r_3 + 1 / r_4 - (1 / r_2 + 1 / r_5 + 1 / r_6)`
after cancellation of `MA` and `MD` and scaling by `2 * T.circumradius`. -/
noncomputable def trigDiff72 (a b c d : ℝ) : ℝ :=
  trigDiff73 a b c d +
    2 * ((Real.sin (b + c + d) + Real.sin d + Real.sin (b + c)) /
          (Real.sin (a + b + c + d) * Real.sin b * Real.sin d) -
        (Real.sin (a + b + c) + Real.sin a + Real.sin (b + c)) /
          (Real.sin (a + b + c + d) * Real.sin a * Real.sin c))

private lemma sin_alt_cancel (a b c d : ℝ) :
    Real.sin b * Real.sin d * Real.sin (a + b) - Real.sin a * Real.sin c * Real.sin (c + d) +
      Real.sin c * Real.sin (a + b) * Real.sin (b + c + d) -
      Real.sin b * Real.sin (c + d) * Real.sin (a + b + c) = 0 := by
  simp only [Real.sin_add, Real.cos_add]; ring_nf
  have hb : Real.cos b ^ 2 = 1 - Real.sin b ^ 2 := by linarith [Real.sin_sq_add_cos_sq b]
  have hc : Real.cos c ^ 2 = 1 - Real.sin c ^ 2 := by linarith [Real.sin_sq_add_cos_sq c]
  simp only [hb, hc]; ring

private lemma sin_interior_angles_ne_zero (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    Real.sin (anglePBA T M) ≠ 0 ∧ Real.sin (anglePBC T M) ≠ 0 ∧
      Real.sin (anglePCB T M) ≠ 0 ∧ Real.sin (anglePCA T M) ≠ 0 := by
  have ha0 := anglePBA_pos T hM; have hb0 := anglePBC_pos T hM
  have hc0 := anglePCB_pos T hM; have hd0 := anglePCA_pos T hM
  have hlt := sum_interior_angles_lt_pi T hM
  exact ⟨(Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith)).ne',
    (Real.sin_pos_of_pos_of_lt_pi hb0 (by linarith)).ne',
    (Real.sin_pos_of_pos_of_lt_pi hc0 (by linarith)).ne',
    (Real.sin_pos_of_pos_of_lt_pi hd0 (by linarith)).ne'⟩

private lemma inv_subInradius_alt_sum_73 (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    1 / (cevianSubtriangle1 T hM).inradius + 1 / (cevianSubtriangle4 T hM).inradius +
        1 / (cevianSubtriangle6 T hM).inradius -
      (1 / (cevianSubtriangle2 T hM).inradius + 1 / (cevianSubtriangle3 T hM).inradius +
        1 / (cevianSubtriangle5 T hM).inradius) =
      (2 * T.circumradius)⁻¹ *
        trigDiff73 (anglePBA T M) (anglePBC T M) (anglePCB T M) (anglePCA T M) := by
  obtain ⟨ha, hb, hc, hd⟩ := sin_interior_angles_ne_zero T hM
  obtain ⟨hab, hcd, hbc, habc, hbcd, habcd⟩ := sin_angle_sums_pos T hM
  have hden : Real.sin (anglePBA T M + anglePBC T M) *
      Real.sin (anglePCB T M + anglePCA T M) * Real.sin (anglePBC T M + anglePCB T M) -
      Real.sin (anglePBC T M) * Real.sin (anglePCB T M) *
        Real.sin (anglePBA T M + anglePBC T M + anglePCB T M + anglePCA T M) ≠ 0 := by
    have ha0 := anglePBA_pos T hM; have hb0 := anglePBC_pos T hM
    have hc0 := anglePCB_pos T hM; have hd0 := anglePCA_pos T hM
    have hlt := sum_interior_angles_lt_pi T hM
    have hpos : 0 < Real.sin (anglePBA T M) * Real.sin (anglePCB T M) *
        Real.sin (anglePCB T M + anglePCA T M) + Real.sin (anglePBC T M) *
          Real.sin (anglePCA T M) * Real.sin (anglePBA T M + anglePBC T M) := by
      have ha' := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith)
      have hb' := Real.sin_pos_of_pos_of_lt_pi hb0 (by linarith)
      have hc' := Real.sin_pos_of_pos_of_lt_pi hc0 (by linarith)
      have hd' := Real.sin_pos_of_pos_of_lt_pi hd0 (by linarith)
      positivity
    have hid : Real.sin (anglePBA T M + anglePBC T M) *
        Real.sin (anglePCB T M + anglePCA T M) * Real.sin (anglePBC T M + anglePCB T M) -
        Real.sin (anglePBC T M) * Real.sin (anglePCB T M) *
          Real.sin (anglePBA T M + anglePBC T M + anglePCB T M + anglePCA T M) =
        Real.sin (anglePBA T M) * Real.sin (anglePCB T M) *
          Real.sin (anglePCB T M + anglePCA T M) + Real.sin (anglePBC T M) *
          Real.sin (anglePCA T M) * Real.sin (anglePBA T M + anglePBC T M) := by
      simp only [Real.sin_add, Real.cos_add]; ring_nf
      have hb2 : Real.cos (anglePBC T M) ^ 2 = 1 - Real.sin (anglePBC T M) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (anglePBC T M)]
      have hc2 : Real.cos (anglePCB T M) ^ 2 = 1 - Real.sin (anglePCB T M) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (anglePCB T M)]
      simp only [hb2, hc2]; ring
    rw [hid]; exact hpos.ne'
  have hden_eq : Real.sin (anglePBA T M + anglePBC T M) *
      Real.sin (anglePCB T M + anglePCA T M) * Real.sin (anglePBC T M + anglePCB T M) -
      Real.sin (anglePBC T M) * Real.sin (anglePCB T M) *
        Real.sin (anglePBA T M + anglePBC T M + anglePCB T M + anglePCA T M) =
      Real.sin (anglePBA T M + anglePBC T M) *
      Real.sin (anglePBC T M + anglePCB T M) * Real.sin (anglePCB T M + anglePCA T M) -
      Real.sin (anglePBA T M + anglePBC T M + anglePCB T M + anglePCA T M) *
        Real.sin (anglePCB T M) * Real.sin (anglePBC T M) := by ring
  have hden' : Real.sin (anglePBA T M + anglePBC T M) *
      Real.sin (anglePBC T M + anglePCB T M) * Real.sin (anglePCB T M + anglePCA T M) -
      Real.sin (anglePBA T M + anglePBC T M + anglePCB T M + anglePCA T M) *
        Real.sin (anglePCB T M) * Real.sin (anglePBC T M) ≠ 0 := by
    rw [← hden_eq]; exact hden
  rw [inv_subInradius1_eq, inv_subInradius2_eq, inv_subInradius3_eq, inv_subInradius4_eq,
    inv_subInradius5_eq, inv_subInradius6_eq, subSemiperimeter1_eq_half_sum,
    subSemiperimeter2_eq_half_sum, subSemiperimeter3_eq_half_sum, subSemiperimeter4_eq_half_sum,
    subSemiperimeter5_eq_half_sum, subSemiperimeter6_eq_half_sum, subArea1_trig_eq,
    subArea2_trig_eq, subArea3_trig_eq, subArea4_trig_eq, subArea5_trig_eq, subArea6_trig_eq,
    dist_MD_eq T hM, dist_MB_eq T hM, dist_MC_eq T hM, dist_ME_eq T hM, dist_MF_eq T hM,
    dist_BD_eq T hM, dist_CD_eq T hM, dist_CE_eq T hM, dist_AE_eq T hM, dist_AF_eq T hM,
    dist_BF_eq T hM, trigDiff73, hden_eq]
  have hMA_cancel :
      Real.sin (anglePBA T M + anglePBC T M) * Real.sin (anglePCB T M) *
          Real.sin (anglePBC T M + anglePCB T M + anglePCA T M) +
        Real.sin (anglePBA T M + anglePBC T M) * Real.sin (anglePBC T M) *
          Real.sin (anglePCA T M) -
        Real.sin (anglePCB T M + anglePCA T M) * Real.sin (anglePCB T M) *
          Real.sin (anglePBA T M) -
        Real.sin (anglePCB T M + anglePCA T M) * Real.sin (anglePBC T M) *
          Real.sin (anglePBA T M + anglePBC T M + anglePCB T M) = 0 := by
    have h1 : Real.sin (anglePCB T M) *
          Real.sin (anglePBC T M + anglePCB T M + anglePCA T M) +
        Real.sin (anglePBC T M) * Real.sin (anglePCA T M) =
        Real.sin (anglePBC T M + anglePCB T M) * Real.sin (anglePCB T M + anglePCA T M) := by
      have hc2 : Real.cos (anglePCB T M) ^ 2 = 1 - Real.sin (anglePCB T M) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (anglePCB T M)]
      rw [show anglePBC T M + anglePCB T M + anglePCA T M =
        (anglePBC T M + anglePCB T M) + anglePCA T M by ring]
      simp only [Real.sin_add, Real.cos_add]; ring_nf; simp only [hc2]; ring
    have h2 : Real.sin (anglePBC T M) *
          Real.sin (anglePBA T M + anglePBC T M + anglePCB T M) +
        Real.sin (anglePCB T M) * Real.sin (anglePBA T M) =
        Real.sin (anglePBC T M + anglePCB T M) * Real.sin (anglePBA T M + anglePBC T M) := by
      have hb2 : Real.cos (anglePBC T M) ^ 2 = 1 - Real.sin (anglePBC T M) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (anglePBC T M)]
      rw [show anglePBA T M + anglePBC T M + anglePCB T M =
        anglePBA T M + (anglePBC T M + anglePCB T M) by ring]
      simp only [Real.sin_add, Real.cos_add]; ring_nf; simp only [hb2]; ring
    linear_combination Real.sin (anglePBA T M + anglePBC T M) * h1 -
      Real.sin (anglePCB T M + anglePCA T M) * h2
  generalize hd_eq : Real.sin (anglePBA T M + anglePBC T M) *
      Real.sin (anglePBC T M + anglePCB T M) * Real.sin (anglePCB T M + anglePCA T M) -
      Real.sin (anglePBA T M + anglePBC T M + anglePCB T M + anglePCA T M) *
        Real.sin (anglePCB T M) * Real.sin (anglePBC T M) = d at hden' ⊢
  field_simp [T.circumradius_pos.ne', ha, hb, hc, hd, hab.ne', hcd.ne', hbc.ne',
    habc.ne', hbcd.ne', habcd.ne', hden']
  subst hd_eq
  linear_combination
    Real.sin (anglePBC T M + anglePCB T M) * dist M (T.points 0) * hMA_cancel

private lemma inv_subInradius_alt_sum_72 (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    1 / (cevianSubtriangle1 T hM).inradius + 1 / (cevianSubtriangle3 T hM).inradius +
        1 / (cevianSubtriangle4 T hM).inradius -
      (1 / (cevianSubtriangle2 T hM).inradius + 1 / (cevianSubtriangle5 T hM).inradius +
        1 / (cevianSubtriangle6 T hM).inradius) =
      (2 * T.circumradius)⁻¹ *
        trigDiff72 (anglePBA T M) (anglePBC T M) (anglePCB T M) (anglePCA T M) := by
  have h73 := inv_subInradius_alt_sum_73 T hM
  obtain ⟨ha, hb, hc, hd⟩ := sin_interior_angles_ne_zero T hM
  obtain ⟨_, _, hbc, habc, hbcd, habcd⟩ := sin_angle_sums_pos T hM
  have hr3 : 1 / (cevianSubtriangle3 T hM).inradius = (2 * T.circumradius)⁻¹ *
      ((Real.sin (anglePBC T M + anglePCB T M + anglePCA T M) +
          Real.sin (anglePCA T M) + Real.sin (anglePBC T M + anglePCB T M)) /
        (Real.sin (anglePBA T M + anglePBC T M + anglePCB T M + anglePCA T M) *
          Real.sin (anglePBC T M) * Real.sin (anglePCA T M))) := by
    rw [inv_subInradius3_eq T hM, subSemiperimeter3_eq_half_sum T hM, subArea3_trig_eq T hM,
      dist_MC_eq T hM, dist_ME_eq T hM, dist_CE_eq T hM]
    field_simp [T.circumradius_pos.ne', hb, hd, hbc.ne', hbcd.ne', habcd.ne']
  have hr6 : 1 / (cevianSubtriangle6 T hM).inradius = (2 * T.circumradius)⁻¹ *
      ((Real.sin (anglePBA T M + anglePBC T M + anglePCB T M) +
          Real.sin (anglePBA T M) + Real.sin (anglePBC T M + anglePCB T M)) /
        (Real.sin (anglePBA T M + anglePBC T M + anglePCB T M + anglePCA T M) *
          Real.sin (anglePBA T M) * Real.sin (anglePCB T M))) := by
    rw [inv_subInradius6_eq T hM, subSemiperimeter6_eq_half_sum T hM, subArea6_trig_eq T hM,
      dist_MB_eq T hM, dist_MF_eq T hM, dist_BF_eq T hM]
    field_simp [T.circumradius_pos.ne', ha, hc, hbc.ne', habc.ne', habcd.ne']
  rw [trigDiff72]; linear_combination h73 + 2 * hr3 - 2 * hr6

end ReciprocalInradiusReduction

section WeierstrassTrigIdentities

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private lemma cos_two_mul_poly (t : ℝ) : Real.cos (2 * t) = 1 - 2 * Real.sin t ^ 2 := by
  rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq t]
private lemma cos_three_mul_poly (t : ℝ) :
    Real.cos (3 * t) = Real.cos t * (1 - 4 * Real.sin t ^ 2) := by
  have hc2 : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
  rw [Real.cos_three_mul, pow_three_eq_mul_sq, hc2]; ring
private lemma sin_four_mul_poly (t : ℝ) :
    Real.sin (4 * t) = 4 * Real.sin t * Real.cos t * (1 - 2 * Real.sin t ^ 2) := by
  rw [show 4 * t = 2 * (2 * t) by ring, Real.sin_two_mul, Real.sin_two_mul, cos_two_mul_poly]
  ring
private lemma cos_four_mul_poly (t : ℝ) :
    Real.cos (4 * t) = 1 - 8 * Real.sin t ^ 2 + 8 * Real.sin t ^ 4 := by
  rw [show 4 * t = 2 * (2 * t) by ring, Real.cos_two_mul, cos_two_mul_poly]; ring
private lemma sin_five_mul_poly (t : ℝ) :
    Real.sin (5 * t) = 5 * Real.sin t - 20 * Real.sin t ^ 3 + 16 * Real.sin t ^ 5 := by
  have hc2 : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
  rw [show 5 * t = 3 * t + 2 * t by ring, Real.sin_add, Real.sin_three_mul, cos_two_mul_poly,
    cos_three_mul_poly, Real.sin_two_mul]
  linear_combination (2 * Real.sin t - 8 * Real.sin t ^ 3) * hc2
private lemma cos_five_mul_poly (t : ℝ) :
    Real.cos (5 * t) = Real.cos t * (1 - 12 * Real.sin t ^ 2 + 16 * Real.sin t ^ 4) := by
  rw [show 5 * t = 3 * t + 2 * t by ring, Real.cos_add, cos_three_mul_poly, cos_two_mul_poly,
    Real.sin_three_mul, Real.sin_two_mul]
  ring
private lemma sin_six_mul_poly (t : ℝ) :
    Real.sin (6 * t) = 2 * Real.cos t * (3 * Real.sin t - 16 * Real.sin t ^ 3 +
      16 * Real.sin t ^ 5) := by
  rw [show 6 * t = 2 * (3 * t) by ring, Real.sin_two_mul, Real.sin_three_mul, cos_three_mul_poly]
  ring
private lemma cos_six_mul_poly (t : ℝ) :
    Real.cos (6 * t) = 1 - 18 * Real.sin t ^ 2 + 48 * Real.sin t ^ 4 - 32 * Real.sin t ^ 6 := by
  have hc2 : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
  rw [show 6 * t = 2 * (3 * t) by ring, Real.cos_two_mul, cos_three_mul_poly]
  linear_combination 2 * (1 - 4 * Real.sin t ^ 2) ^ 2 * hc2
private lemma sin_seven_mul_poly (t : ℝ) :
    Real.sin (7 * t) = 7 * Real.sin t - 56 * Real.sin t ^ 3 + 112 * Real.sin t ^ 5 -
      64 * Real.sin t ^ 7 := by
  have hc2 : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
  rw [show 7 * t = 4 * t + 3 * t by ring, Real.sin_add, sin_four_mul_poly, cos_three_mul_poly,
    cos_four_mul_poly, Real.sin_three_mul]
  linear_combination 4 * Real.sin t * (1 - 2 * Real.sin t ^ 2) * (1 - 4 * Real.sin t ^ 2) * hc2
private lemma cos_seven_mul_poly (t : ℝ) :
    Real.cos (7 * t) = Real.cos t * (1 - 24 * Real.sin t ^ 2 + 80 * Real.sin t ^ 4 -
      64 * Real.sin t ^ 6) := by
  rw [show 7 * t = 4 * t + 3 * t by ring, Real.cos_add, cos_four_mul_poly, cos_three_mul_poly,
    sin_four_mul_poly, Real.sin_three_mul]
  ring
private lemma sin_eight_mul_poly (t : ℝ) :
    Real.sin (8 * t) = 8 * Real.sin t * Real.cos t * (1 - 2 * Real.sin t ^ 2) *
      (1 - 8 * Real.sin t ^ 2 + 8 * Real.sin t ^ 4) := by
  rw [show 8 * t = 2 * (4 * t) by ring, Real.sin_two_mul, sin_four_mul_poly, cos_four_mul_poly]
  ring
private lemma sin_nine_mul_poly (t : ℝ) :
    Real.sin (9 * t) = 9 * Real.sin t - 120 * Real.sin t ^ 3 + 432 * Real.sin t ^ 5 -
      576 * Real.sin t ^ 7 + 256 * Real.sin t ^ 9 := by
  have hc2 : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
  rw [show 9 * t = 5 * t + 4 * t by ring, Real.sin_add, sin_five_mul_poly, cos_four_mul_poly,
    cos_five_mul_poly, sin_four_mul_poly]
  linear_combination 4 * Real.sin t * (1 - 2 * Real.sin t ^ 2) *
    (1 - 12 * Real.sin t ^ 2 + 16 * Real.sin t ^ 4) * hc2
private lemma sin_ten_mul_poly (t : ℝ) :
    Real.sin (10 * t) = 2 * Real.cos t *
      (5 * Real.sin t - 20 * Real.sin t ^ 3 + 16 * Real.sin t ^ 5) *
      (1 - 12 * Real.sin t ^ 2 + 16 * Real.sin t ^ 4) := by
  rw [show 10 * t = 2 * (5 * t) by ring, Real.sin_two_mul, sin_five_mul_poly, cos_five_mul_poly]
  ring
private lemma sin_twelve_mul_poly (t : ℝ) :
    Real.sin (12 * t) = 4 * Real.cos t *
      (3 * Real.sin t - 16 * Real.sin t ^ 3 + 16 * Real.sin t ^ 5) *
      (1 - 18 * Real.sin t ^ 2 + 48 * Real.sin t ^ 4 - 32 * Real.sin t ^ 6) := by
  rw [show 12 * t = 2 * (6 * t) by ring, Real.sin_two_mul, sin_six_mul_poly, cos_six_mul_poly]
  ring
private lemma sin_fourteen_mul_poly (t : ℝ) :
    Real.sin (14 * t) = 2 * Real.cos t *
      (7 * Real.sin t - 56 * Real.sin t ^ 3 + 112 * Real.sin t ^ 5 - 64 * Real.sin t ^ 7) *
      (1 - 24 * Real.sin t ^ 2 + 80 * Real.sin t ^ 4 - 64 * Real.sin t ^ 6) := by
  rw [show 14 * t = 2 * (7 * t) by ring, Real.sin_two_mul, sin_seven_mul_poly, cos_seven_mul_poly]
  ring

private lemma sin_four_mul (t : ℝ) :
    Real.sin (4 * t) = 2 * Real.sin (2 * t) * Real.cos (2 * t) := by
  rw [show 4 * t = 2 * (2 * t) by ring, Real.sin_two_mul]
private lemma cos_four_mul (t : ℝ) : Real.cos (4 * t) = 2 * Real.cos (2 * t) ^ 2 - 1 := by
  rw [show 4 * t = 2 * (2 * t) by ring, Real.cos_two_mul]
private lemma sin_five_mul (t : ℝ) :
    Real.sin (5 * t) =
      Real.sin (3 * t) * Real.cos (2 * t) + Real.cos (3 * t) * Real.sin (2 * t) := by
  rw [show 5 * t = 3 * t + 2 * t by ring, Real.sin_add]
private lemma cos_five_mul (t : ℝ) :
    Real.cos (5 * t) =
      Real.cos (3 * t) * Real.cos (2 * t) - Real.sin (3 * t) * Real.sin (2 * t) := by
  rw [show 5 * t = 3 * t + 2 * t by ring, Real.cos_add]
private lemma sin_six_mul (t : ℝ) :
    Real.sin (6 * t) = 2 * Real.sin (3 * t) * Real.cos (3 * t) := by
  rw [show 6 * t = 2 * (3 * t) by ring, Real.sin_two_mul]

private lemma sin_mul_ne_zero {k t : ℝ} (hk : 0 < k) (ht0 : 0 < t) (ht1 : k * t < Real.pi) :
    Real.sin (k * t) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (mul_pos hk ht0) ht1).ne'
private lemma cos_mul_ne_zero {k t : ℝ} (hk : 0 < k) (ht0 : 0 < t) (ht1 : k * t < Real.pi / 2) :
    Real.cos (k * t) ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], ht1⟩).ne'

/-- **Section 7**: If `M` is an interior point of `△ABC` with
`∠ M B A = 4t`, `∠ M B C = 5t`, `∠ M C B = 3t`, and `∠ M C A = 2t`, then
`1 / r_1 + 1 / r_3 + 1 / r_4 = 1 / r_2 + 1 / r_5 + 1 / r_6`. -/
theorem thm_6thinvIncircles (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) (t : ℝ)
    (ha : anglePBA T M = 4 * t) (hb : anglePBC T M = 5 * t)
    (hc : anglePCB T M = 3 * t) (hd : anglePCA T M = 2 * t) :
    1 / (cevianSubtriangle1 T hM).inradius + 1 / (cevianSubtriangle3 T hM).inradius +
        1 / (cevianSubtriangle4 T hM).inradius =
      1 / (cevianSubtriangle2 T hM).inradius + 1 / (cevianSubtriangle5 T hM).inradius +
        1 / (cevianSubtriangle6 T hM).inradius := by
  have ht0 : 0 < t := by linarith [anglePBA_pos T hM]
  have ht1 : 14 * t < Real.pi := by linarith [sum_interior_angles_lt_pi T hM]
  have hdiff := inv_subInradius_alt_sum_72 T hM
  have hs : ∀ k : ℝ, 0 < k → k ≤ 14 → Real.sin (k * t) ≠ 0 := fun k hk0 hk14 ↦
    sin_mul_ne_zero hk0 ht0 (by nlinarith)
  have hs' : ∀ k : ℝ, 0 < k → k ≤ 14 → Real.sin (t * k) ≠ 0 := fun k hk0 hk14 ↦ by
    rw [mul_comm]; exact hs k hk0 hk14
  have hzero : trigDiff72 (4 * t) (5 * t) (3 * t) (2 * t) = 0 := by
    rw [trigDiff72, trigDiff73,
      show 4 * t + 5 * t = 9 * t by ring, show 3 * t + 2 * t = 5 * t by ring,
      show 5 * t + 3 * t = 8 * t by ring, show 8 * t + 2 * t = 10 * t by ring,
      show 9 * t + 3 * t = 12 * t by ring, show 12 * t + 2 * t = 14 * t by ring]
    field_simp [hs 14 (by norm_num) (by norm_num), hs 12 (by norm_num) (by norm_num),
      hs 10 (by norm_num) (by norm_num), hs 9 (by norm_num) (by norm_num),
      hs 8 (by norm_num) (by norm_num), hs 5 (by norm_num) (by norm_num),
      hs 4 (by norm_num) (by norm_num), hs 3 (by norm_num) (by norm_num),
      hs 2 (by norm_num) (by norm_num), hs' 14 (by norm_num) (by norm_num),
      hs' 12 (by norm_num) (by norm_num), hs' 10 (by norm_num) (by norm_num),
      hs' 9 (by norm_num) (by norm_num), hs' 8 (by norm_num) (by norm_num),
      hs' 5 (by norm_num) (by norm_num), hs' 4 (by norm_num) (by norm_num),
      hs' 3 (by norm_num) (by norm_num), hs' 2 (by norm_num) (by norm_num)]
    simp only [mul_comm t]
    simp only [Real.sin_two_mul, Real.sin_three_mul, sin_four_mul_poly, sin_five_mul_poly,
      sin_eight_mul_poly, sin_nine_mul_poly, sin_ten_mul_poly, sin_twelve_mul_poly,
      sin_fourteen_mul_poly]
    ring_nf
  rw [ha, hb, hc, hd, hzero, mul_zero] at hdiff; linarith

private lemma inv_subInradius_alt_73_of (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior)
    {a b c d : ℝ} (ha : anglePBA T M = a) (hb : anglePBC T M = b)
    (hc : anglePCB T M = c) (hd : anglePCA T M = d) (hzero : trigDiff73 a b c d = 0) :
    1 / (cevianSubtriangle1 T hM).inradius + 1 / (cevianSubtriangle4 T hM).inradius +
        1 / (cevianSubtriangle6 T hM).inradius =
      1 / (cevianSubtriangle2 T hM).inradius + 1 / (cevianSubtriangle3 T hM).inradius +
        1 / (cevianSubtriangle5 T hM).inradius := by
  have hdiff := inv_subInradius_alt_sum_73 T hM
  rw [ha, hb, hc, hd, hzero, mul_zero] at hdiff; linarith

private lemma weierstrass_half_tan_props {t : ℝ} (ht0 : 0 < t) (ht1 : t < Real.pi / 2)
    (hst : Real.sin t ≠ 0) (hct : Real.cos t ≠ 0) :
    1 + Real.tan (t / 2) ^ 2 ≠ 0 ∧
      Real.sin t = 2 * Real.tan (t / 2) / (1 + Real.tan (t / 2) ^ 2) ∧
      Real.cos t = (1 - Real.tan (t / 2) ^ 2) / (1 + Real.tan (t / 2) ^ 2) ∧
      Real.tan (t / 2) ≠ 0 ∧ 1 - Real.tan (t / 2) ^ 2 ≠ 0 := by
  have hden : 1 + Real.tan (t / 2) ^ 2 ≠ 0 := by positivity
  have hw_s := sin_eq_two_tan_half (θ := t) (by linarith) (by linarith)
  have hw_c := cos_eq_one_sub_tan_half_sq (θ := t) (by linarith) (by linarith)
  refine ⟨hden, hw_s, hw_c, ?_, ?_⟩
  · intro h; apply hst; rw [hw_s, h, mul_zero, zero_div]
  · intro h; apply hct; rw [hw_c, h, zero_div]

private lemma trigDiff73_case1 (t : ℝ) (ht0 : 0 < t) (ht1 : t < Real.pi / 6) :
    trigDiff73 t (2 * t) (Real.pi / 3 - 2 * t) (Real.pi / 6 - t) = 0 := by
  have hst : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos])).ne'
  have hs2t := sin_mul_ne_zero (by norm_num : (0 : ℝ) < 2) ht0 (by linarith [Real.pi_pos])
  have hs3t := sin_mul_ne_zero (by norm_num : (0 : ℝ) < 3) ht0 (by linarith [Real.pi_pos])
  have hc3t := cos_mul_ne_zero (by norm_num : (0 : ℝ) < 3) ht0 (by linarith)
  have hct : Real.cos t ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩).ne'
  have hsc : Real.sqrt 3 / 2 * Real.cos (2 * t) - 1 / 2 * Real.sin (2 * t) ≠ 0 := by
    have h := (Real.sin_pos_of_pos_of_lt_pi (x := Real.pi / 3 - 2 * t)
      (by linarith) (by linarith [Real.pi_pos])).ne'
    rwa [Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three] at h
  have hsd : 1 / 2 * Real.cos t - Real.sqrt 3 / 2 * Real.sin t ≠ 0 := by
    have h := (Real.sin_pos_of_pos_of_lt_pi (x := Real.pi / 6 - t)
      (by linarith) (by linarith [Real.pi_pos])).ne'
    rwa [Real.sin_sub, Real.sin_pi_div_six, Real.cos_pi_div_six] at h
  obtain ⟨hden, hw_s, hw_c, hu0, hu1⟩ :=
    weierstrass_half_tan_props ht0 (by linarith [Real.pi_pos]) hst hct
  have hs3u0 : (1 + Real.tan (t / 2) ^ 2) ^ 2 * 3 - 2 ^ 2 * Real.tan (t / 2) ^ 2 * 4 ≠ 0 := by
    intro h; apply hs3t; rw [Real.sin_three_mul, hw_s]; field_simp [hden]
    linear_combination 2 * Real.tan (t / 2) * h
  have hc3u0 : (1 - Real.tan (t / 2) ^ 2) ^ 2 * 4 - (1 + Real.tan (t / 2) ^ 2) ^ 2 * 3 ≠ 0 := by
    intro h; apply hc3t; rw [Real.cos_three_mul, hw_c]; field_simp [hden]
    linear_combination (1 - Real.tan (t / 2) ^ 2) * h
  have hsc_u0 : -(Real.tan (t / 2) * 4) - Real.tan (t / 2) ^ 2 * Real.sqrt 3 * 6 +
      Real.tan (t / 2) ^ 3 * 4 + Real.tan (t / 2) ^ 4 * Real.sqrt 3 + Real.sqrt 3 ≠ 0 := by
    intro h; apply hsc
    rw [Real.cos_two_mul, Real.sin_two_mul, hw_s, hw_c]; field_simp [hden]; linarith
  have hsd_u0 : 1 - Real.tan (t / 2) * Real.sqrt 3 * 2 - Real.tan (t / 2) ^ 2 ≠ 0 := by
    intro h; apply hsd; rw [hw_s, hw_c]; field_simp [hden]; linarith
  rw [trigDiff73, show t + 2 * t = 3 * t by ring,
    show Real.pi / 3 - 2 * t + (Real.pi / 6 - t) = Real.pi / 2 - 3 * t by ring,
    show 2 * t + (Real.pi / 3 - 2 * t) = Real.pi / 3 by ring,
    show Real.pi / 3 + (Real.pi / 6 - t) = Real.pi / 2 - t by ring,
    show 3 * t + (Real.pi / 3 - 2 * t) = Real.pi / 3 + t by ring,
    show Real.pi / 3 + t + (Real.pi / 6 - t) = Real.pi / 2 by ring,
    Real.sin_pi_div_two, Real.sin_pi_div_three, Real.sin_pi_div_two_sub,
    Real.sin_pi_div_two_sub, Real.sin_sub, Real.sin_sub, Real.sin_add,
    Real.sin_pi_div_three, Real.cos_pi_div_three, Real.sin_pi_div_six, Real.cos_pi_div_six]
  field_simp [hst, hs2t, hs3t, hc3t, hsc, hsd]
  rw [show t * 2 = 2 * t by ring, Real.sin_three_mul, Real.cos_three_mul,
    Real.sin_two_mul, Real.cos_two_mul, hw_s, hw_c]
  generalize Real.tan (t / 2) = u at hden hu0 hu1 hs3u0 hc3u0 hsc_u0 hsd_u0 ⊢
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsc_sd : -(u * 10) + u ^ 2 * Real.sqrt 3 + u ^ 3 * 44 - u ^ 4 * Real.sqrt 3 -
      u ^ 5 * 10 - u ^ 6 * Real.sqrt 3 + Real.sqrt 3 ≠ 0 := by
    have hfac : -(u * 10) + u ^ 2 * Real.sqrt 3 + u ^ 3 * 44 - u ^ 4 * Real.sqrt 3 -
        u ^ 5 * 10 - u ^ 6 * Real.sqrt 3 + Real.sqrt 3 =
        (-(u * 4) - u ^ 2 * Real.sqrt 3 * 6 + u ^ 3 * 4 + u ^ 4 * Real.sqrt 3 + Real.sqrt 3) *
          (1 - u * Real.sqrt 3 * 2 - u ^ 2) := by
      ring_nf; simp only [hsq3]; ring
    rw [hfac]; exact mul_ne_zero hsc_u0 hsd_u0
  have hsc_u0' : Real.sqrt 3 * (2 * (1 - u ^ 2) ^ 2 - (1 + u ^ 2) ^ 2) -
      2 ^ 2 * u * (1 - u ^ 2) ≠ 0 := by
    convert hsc_u0 using 1; ring
  have hsd_u0' : 1 - u ^ 2 - 2 * u * Real.sqrt 3 ≠ 0 := by
    convert hsd_u0 using 1; ring
  field_simp [hden, hu0, hu1, hs3u0, hc3u0, hsc_u0', hsd_u0', hsc_sd]
  ring_nf; simp only [hsq3]; ring

private lemma trigDiff73_case2 (t : ℝ) (ht0 : 0 < t) (ht1 : t < Real.pi / 6) :
    trigDiff73 (Real.pi / 2 - t) (Real.pi / 3 - t) t (2 * t) = 0 := by
  have hst : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos])).ne'
  have hs2t := sin_mul_ne_zero (by norm_num : (0 : ℝ) < 2) ht0 (by linarith [Real.pi_pos])
  have hs3t := sin_mul_ne_zero (by norm_num : (0 : ℝ) < 3) ht0 (by linarith [Real.pi_pos])
  have hct : Real.cos t ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩).ne'
  have hsb : Real.sqrt 3 / 2 * Real.cos t - 1 / 2 * Real.sin t ≠ 0 := by
    have h := (Real.sin_pos_of_pos_of_lt_pi (x := Real.pi / 3 - t)
      (by linarith) (by linarith [Real.pi_pos])).ne'
    rwa [Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three] at h
  have hsab : 1 / 2 * Real.cos (2 * t) + Real.sqrt 3 / 2 * Real.sin (2 * t) ≠ 0 := by
    have h := (Real.sin_pos_of_pos_of_lt_pi (x := Real.pi / 6 + 2 * t)
      (by linarith [Real.pi_pos]) (by linarith)).ne'
    rwa [Real.sin_add, Real.sin_pi_div_six, Real.cos_pi_div_six] at h
  have hsabcd : 1 / 2 * Real.cos t - Real.sqrt 3 / 2 * Real.sin t ≠ 0 := by
    have h := (Real.cos_pos_of_mem_Ioo (x := Real.pi / 3 + t)
      ⟨by linarith [Real.pi_pos], by linarith⟩).ne'
    rwa [Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three] at h
  have hcos_gt : Real.cos (Real.pi / 3 + t) < Real.cos (3 * t) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) (by linarith)
  rw [Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three] at hcos_gt
  have hP0 : 2 * (Real.cos (3 * t) - (1 / 2 * Real.cos t - Real.sqrt 3 / 2 * Real.sin t)) ≠ 0 := by
    linarith
  obtain ⟨hden, hw_s, hw_c, hu0, hu1⟩ :=
    weierstrass_half_tan_props ht0 (by linarith [Real.pi_pos]) hst hct
  have hs3u0 : (1 + Real.tan (t / 2) ^ 2) ^ 2 * 3 - 2 ^ 2 * Real.tan (t / 2) ^ 2 * 4 ≠ 0 := by
    intro h; apply hs3t; rw [Real.sin_three_mul, hw_s]; field_simp [hden]
    linear_combination 2 * Real.tan (t / 2) * h
  have hsb_u0 : Real.sqrt 3 * (1 - Real.tan (t / 2) ^ 2) - 2 * Real.tan (t / 2) ≠ 0 := by
    intro h; apply hsb; rw [hw_s, hw_c]; field_simp [hden]; linarith
  have hsab_u0 : 1 + Real.tan (t / 2) * Real.sqrt 3 * 4 - Real.tan (t / 2) ^ 2 * 6 -
      Real.tan (t / 2) ^ 3 * Real.sqrt 3 * 4 + Real.tan (t / 2) ^ 4 ≠ 0 := by
    intro h; apply hsab
    rw [Real.cos_two_mul, Real.sin_two_mul, hw_s, hw_c]; field_simp [hden]; linarith
  have hsabcd_u0 : 1 - Real.tan (t / 2) ^ 2 - Real.sqrt 3 * 2 * Real.tan (t / 2) ≠ 0 := by
    intro h; apply hsabcd; rw [hw_s, hw_c]; field_simp [hden]; linear_combination h
  have hPu0 : 1 + Real.tan (t / 2) * Real.sqrt 3 * 2 - Real.tan (t / 2) ^ 2 * 31 +
      Real.tan (t / 2) ^ 3 * Real.sqrt 3 * 4 + Real.tan (t / 2) ^ 4 * 31 +
      Real.tan (t / 2) ^ 5 * Real.sqrt 3 * 2 - Real.tan (t / 2) ^ 6 ≠ 0 := by
    intro h; apply hP0
    rw [Real.cos_three_mul, hw_s, hw_c]; field_simp [hden]; linear_combination h
  rw [trigDiff73,
    show Real.pi / 2 - t + (Real.pi / 3 - t) = Real.pi - (Real.pi / 6 + 2 * t) by ring,
    show t + 2 * t = 3 * t by ring, show Real.pi / 3 - t + t = Real.pi / 3 by ring,
    show Real.pi - (Real.pi / 6 + 2 * t) + t = Real.pi - (Real.pi / 6 + t) by ring,
    show Real.pi - (Real.pi / 6 + t) + 2 * t = Real.pi / 2 + (Real.pi / 3 + t) by ring,
    Real.sin_pi_sub, Real.sin_pi_sub, Real.sin_pi_div_two_sub, sin_pi_div_two_add,
    Real.sin_pi_div_three, Real.sin_sub, Real.sin_add, Real.sin_add, Real.sin_add, Real.cos_add,
    Real.sin_pi_div_three, Real.cos_pi_div_three, Real.sin_pi_div_six, Real.cos_pi_div_six]
  field_simp [hst, hs2t, hs3t, hct, hsb, hsab, hsabcd]
  rw [show t * 3 = 3 * t by ring, Real.sin_three_mul, Real.sin_two_mul, Real.cos_two_mul,
    hw_s, hw_c]
  generalize Real.tan (t / 2) = u at hden hu0 hu1 hs3u0 hsb_u0 hsab_u0 hsabcd_u0 hPu0 ⊢
  have hsab_u0' : 2 * (1 - u ^ 2) ^ 2 - (1 + u ^ 2) ^ 2 +
      Real.sqrt 3 * 2 ^ 2 * u * (1 - u ^ 2) ≠ 0 := by
    convert hsab_u0 using 1; ring
  field_simp [hden, hu0, hu1, hs3u0, hsb_u0, hsab_u0', hsabcd_u0, hPu0]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcb3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    rw [pow_three_eq_mul_sq, hsq3]; ring
  ring_nf; simp only [hsq3, hcb3]; ring

private lemma trigDiff73_case3 (t : ℝ) (ht0 : 0 < t) (ht1 : t < Real.pi / 10) :
    trigDiff73 (2 * t) t (3 * t) (Real.pi / 2 - t) = 0 := by
  have hst : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos])).ne'
  have hs2t := sin_mul_ne_zero (by norm_num : (0 : ℝ) < 2) ht0 (by linarith [Real.pi_pos])
  have hs3t := sin_mul_ne_zero (by norm_num : (0 : ℝ) < 3) ht0 (by linarith [Real.pi_pos])
  have hct0 : Real.cos t ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩).ne'
  have hc2t0 := cos_mul_ne_zero (by norm_num : (0 : ℝ) < 2) ht0 (by linarith)
  have hc5t0 := cos_mul_ne_zero (by norm_num : (0 : ℝ) < 5) ht0 (by linarith)
  have hden : 1 + Real.tan (t / 2) ^ 2 ≠ 0 := by positivity
  have hw_s := sin_eq_two_tan_half (θ := t) (by linarith) (by linarith)
  have hw_c := cos_eq_one_sub_tan_half_sq (θ := t) (by linarith) (by linarith)
  have hu1 : 1 - Real.tan (t / 2) ^ 2 ≠ 0 := by
    intro h; apply hct0; rw [hw_c, h, zero_div]
  have hu2 : 1 - Real.tan (t / 2) ^ 2 * 6 + Real.tan (t / 2) ^ 4 ≠ 0 := by
    intro h; apply hc2t0; rw [Real.cos_two_mul, hw_c]; field_simp [hden]; linarith
  have hu5 : 1 - Real.tan (t / 2) ^ 2 * 44 + Real.tan (t / 2) ^ 4 * 166 -
      Real.tan (t / 2) ^ 6 * 44 + Real.tan (t / 2) ^ 8 ≠ 0 := by
    intro h; apply hc5t0
    rw [cos_five_mul, Real.cos_three_mul, Real.cos_two_mul, Real.sin_three_mul, Real.sin_two_mul,
      hw_s, hw_c]
    field_simp [hden]; linear_combination (1 - Real.tan (t / 2) ^ 2) * h
  rw [trigDiff73, show 2 * t + t = 3 * t by ring,
    show 3 * t + (Real.pi / 2 - t) = Real.pi / 2 + 2 * t by ring,
    show t + 3 * t = 4 * t by ring,
    show 4 * t + (Real.pi / 2 - t) = Real.pi / 2 + 3 * t by ring,
    show 3 * t + 3 * t = 6 * t by ring,
    show 6 * t + (Real.pi / 2 - t) = Real.pi / 2 + 5 * t by ring,
    Real.sin_pi_div_two_sub, sin_pi_div_two_add, sin_pi_div_two_add, sin_pi_div_two_add]
  field_simp [hst, hs2t, hs3t, hct0, hc2t0, hc5t0]
  rw [show t * 6 = 6 * t by ring, show t * 5 = 5 * t by ring,
    show t * 4 = 4 * t by ring, show t * 2 = 2 * t by ring,
    sin_six_mul, cos_five_mul, sin_four_mul,
    Real.sin_three_mul, Real.cos_three_mul, Real.sin_two_mul, Real.cos_two_mul, hw_s, hw_c]
  generalize Real.tan (t / 2) = u at hden hu1 hu2 hu5 ⊢
  have hd2 : 2 * (1 - u ^ 2) ^ 2 - (1 + u ^ 2) ^ 2 ≠ 0 := by
    intro h; apply hu2; linear_combination h
  have hd5 : (2 * (1 - u ^ 2) ^ 2 - (1 + u ^ 2) ^ 2) * ((1 - u ^ 2) ^ 2 * 4 - (1 + u ^ 2) ^ 2 * 3) -
      2 ^ 3 * u ^ 2 * ((1 + u ^ 2) ^ 2 * 3 - 2 ^ 2 * u ^ 2 * 4) ≠ 0 := by
    intro h; apply hu5; linear_combination h
  field_simp [hden, hu1, hd2, hd5]; ring

private lemma trigDiff73_case4 (t : ℝ) (ht0 : 0 < t) (ht1 : t < Real.pi / 4) :
    trigDiff73 t t (Real.pi / 2 - t) (Real.pi / 4) = 0 := by
  have hst_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos])
  have hct_pos : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hs2t := sin_mul_ne_zero (by norm_num : (0 : ℝ) < 2) ht0 (by linarith [Real.pi_pos])
  have hr2 : Real.sqrt 2 / 2 ≠ 0 := by positivity
  have hcd : Real.sqrt 2 / 2 * Real.cos t + Real.sqrt 2 / 2 * Real.sin t ≠ 0 := by positivity
  have habcd0 : Real.sqrt 2 / 2 * Real.cos t - Real.sqrt 2 / 2 * Real.sin t ≠ 0 := by
    have h := (Real.cos_pos_of_mem_Ioo (x := Real.pi / 4 + t)
      ⟨by linarith [Real.pi_pos], by linarith⟩).ne'
    rwa [Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four] at h
  have hden : 1 + Real.tan (t / 2) ^ 2 ≠ 0 := by positivity
  have hw_s := sin_eq_two_tan_half (θ := t) (by linarith) (by linarith)
  have hw_c := cos_eq_one_sub_tan_half_sq (θ := t) (by linarith) (by linarith)
  have hquad : 1 - Real.tan (t / 2) * 2 - Real.tan (t / 2) ^ 2 ≠ 0 := by
    intro h; apply habcd0; rw [hw_s, hw_c]; field_simp [hden]; linear_combination Real.sqrt 2 * h
  rw [trigDiff73, show t + t = 2 * t by ring,
    show Real.pi / 2 - t + Real.pi / 4 = Real.pi / 2 + (Real.pi / 4 - t) by ring,
    show t + (Real.pi / 2 - t) = Real.pi / 2 by ring,
    show Real.pi / 2 + Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
    show 2 * t + (Real.pi / 2 - t) = Real.pi / 2 + t by ring,
    show Real.pi / 2 + t + Real.pi / 4 = Real.pi / 2 + (Real.pi / 4 + t) by ring,
    Real.sin_pi_div_two, Real.sin_pi_sub, Real.sin_pi_div_four,
    Real.sin_pi_div_two_sub, sin_pi_div_two_add, sin_pi_div_two_add, sin_pi_div_two_add,
    Real.cos_sub, Real.cos_add, Real.sin_pi_div_four, Real.cos_pi_div_four]
  field_simp [hst_pos.ne', hct_pos.ne', hs2t, hr2, hcd, habcd0]
  rw [Real.sin_two_mul, hw_s, hw_c]
  generalize Real.tan (t / 2) = u at hden hquad ⊢
  have hq' : 1 - u ^ 2 - 2 * u ≠ 0 := by intro h; apply hquad; linarith
  field_simp [hden, hq']; ring

private lemma trigDiff73_case5 (t : ℝ) (ht0 : 0 < t) (ht1 : t < Real.pi / 15) :
    trigDiff73 (3 * t) (Real.pi / 6 - t) (Real.pi / 2 - 3 * t) (6 * t) = 0 := by
  have hst : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos])).ne'
  have hct : Real.cos t ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩).ne'
  have hs3t := sin_mul_ne_zero (by norm_num : (0 : ℝ) < 3) ht0 (by linarith [Real.pi_pos])
  have hs6t := sin_mul_ne_zero (by norm_num : (0 : ℝ) < 6) ht0 (by linarith [Real.pi_pos])
  have hc3t := cos_mul_ne_zero (by norm_num : (0 : ℝ) < 3) ht0 (by linarith)
  have hsb0 : 1 / 2 * Real.cos t - Real.sqrt 3 / 2 * Real.sin t ≠ 0 := by
    have h := (Real.sin_pos_of_pos_of_lt_pi (x := Real.pi / 6 - t)
      (by linarith) (by linarith [Real.pi_pos])).ne'
    rwa [Real.sin_sub, Real.sin_pi_div_six, Real.cos_pi_div_six] at h
  have hsab0 : 1 / 2 * Real.cos (2 * t) + Real.sqrt 3 / 2 * Real.sin (2 * t) ≠ 0 := by
    have h := (Real.sin_pos_of_pos_of_lt_pi (x := Real.pi / 6 + 2 * t)
      (by linarith [Real.pi_pos]) (by linarith)).ne'
    rwa [Real.sin_add, Real.sin_pi_div_six, Real.cos_pi_div_six] at h
  have hsabcd0 : Real.sqrt 3 / 2 * Real.cos (5 * t) - 1 / 2 * Real.sin (5 * t) ≠ 0 := by
    have h := (Real.sin_pos_of_pos_of_lt_pi (x := Real.pi / 3 - 5 * t)
      (by linarith) (by linarith [Real.pi_pos])).ne'
    rwa [Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three] at h
  obtain ⟨hden, hw_s, hw_c, hu0, hu1⟩ :=
    weierstrass_half_tan_props ht0 (by linarith [Real.pi_pos]) hst hct
  have hc3u0 : (1 - Real.tan (t / 2) ^ 2) ^ 2 * 4 - (1 + Real.tan (t / 2) ^ 2) ^ 2 * 3 ≠ 0 := by
    intro h; apply hc3t; rw [Real.cos_three_mul, hw_c]; field_simp [hden]
    linear_combination (1 - Real.tan (t / 2) ^ 2) * h
  have hs3u0 : (1 + Real.tan (t / 2) ^ 2) ^ 2 * 3 - 2 ^ 2 * Real.tan (t / 2) ^ 2 * 4 ≠ 0 := by
    intro h; apply hs3t; rw [Real.sin_three_mul, hw_s]; field_simp [hden]
    linear_combination 2 * Real.tan (t / 2) * h
  have hsb : 1 - Real.tan (t / 2) * Real.sqrt 3 * 2 - Real.tan (t / 2) ^ 2 ≠ 0 := by
    intro h; apply hsb0; rw [hw_s, hw_c]; field_simp [hden]; linarith
  have hsab : 1 + Real.tan (t / 2) * Real.sqrt 3 * 4 - Real.tan (t / 2) ^ 2 * 6 -
      Real.tan (t / 2) ^ 3 * Real.sqrt 3 * 4 + Real.tan (t / 2) ^ 4 ≠ 0 := by
    intro h; apply hsab0
    rw [Real.cos_two_mul, Real.sin_two_mul, hw_s, hw_c]; field_simp [hden]; linarith
  have hsabcd : Real.sqrt 3 - Real.tan (t / 2) * 10 -
      Real.sqrt 3 * Real.tan (t / 2) ^ 2 * 45 + Real.tan (t / 2) ^ 3 * 120 +
      Real.sqrt 3 * Real.tan (t / 2) ^ 4 * 210 - Real.tan (t / 2) ^ 5 * 252 -
      Real.sqrt 3 * Real.tan (t / 2) ^ 6 * 210 + Real.tan (t / 2) ^ 7 * 120 +
      Real.sqrt 3 * Real.tan (t / 2) ^ 8 * 45 - Real.tan (t / 2) ^ 9 * 10 -
      Real.sqrt 3 * Real.tan (t / 2) ^ 10 ≠ 0 := by
    intro h; apply hsabcd0
    rw [cos_five_mul, sin_five_mul, Real.cos_three_mul, Real.sin_three_mul,
      Real.cos_two_mul, Real.sin_two_mul, hw_s, hw_c]
    field_simp [hden]; linarith
  rw [trigDiff73, show 3 * t + (Real.pi / 6 - t) = Real.pi / 6 + 2 * t by ring,
    show Real.pi / 2 - 3 * t + 6 * t = Real.pi / 2 + 3 * t by ring,
    show Real.pi / 6 - t + (Real.pi / 2 - 3 * t) = Real.pi / 2 + (Real.pi / 6 - 4 * t) by ring,
    show Real.pi / 2 + (Real.pi / 6 - 4 * t) + 6 * t = Real.pi - (Real.pi / 3 - 2 * t) by ring,
    show Real.pi / 6 + 2 * t + (Real.pi / 2 - 3 * t) = Real.pi / 2 + (Real.pi / 6 - t) by ring,
    show Real.pi / 2 + (Real.pi / 6 - t) + 6 * t = Real.pi - (Real.pi / 3 - 5 * t) by ring,
    Real.sin_pi_sub, Real.sin_pi_sub, Real.sin_pi_div_two_sub,
    sin_pi_div_two_add, sin_pi_div_two_add, sin_pi_div_two_add,
    Real.sin_sub, Real.sin_add, Real.sin_sub, Real.sin_sub, Real.cos_sub, Real.cos_sub,
    Real.sin_pi_div_six, Real.cos_pi_div_six, Real.sin_pi_div_three, Real.cos_pi_div_three]
  field_simp [hs3t, hs6t, hc3t, hsb0, hsab0, hsabcd0]
  rw [show t * 6 = 6 * t by ring, show t * 5 = 5 * t by ring,
    show t * 4 = 4 * t by ring, show t * 3 = 3 * t by ring,
    sin_six_mul, sin_five_mul, cos_five_mul, sin_four_mul, cos_four_mul,
    Real.sin_three_mul, Real.cos_three_mul, Real.sin_two_mul, Real.cos_two_mul, hw_s, hw_c]
  generalize Real.tan (t / 2) = u at hden hu0 hu1 hc3u0 hs3u0 hsb hsab hsabcd ⊢
  have hd1 : 1 - u ^ 2 - 2 * u * Real.sqrt 3 ≠ 0 := by intro h; apply hsb; linear_combination h
  have hd2 : 2 * (1 - u ^ 2) ^ 2 - (1 + u ^ 2) ^ 2 + 2 ^ 2 * u * (1 - u ^ 2) * Real.sqrt 3 ≠ 0 := by
    intro h; apply hsab; linear_combination h
  have hd5 : (1 - u ^ 2) * Real.sqrt 3 *
      ((2 * (1 - u ^ 2) ^ 2 - (1 + u ^ 2) ^ 2) * ((1 - u ^ 2) ^ 2 * 4 - (1 + u ^ 2) ^ 2 * 3) -
        2 ^ 3 * u ^ 2 * ((1 + u ^ 2) ^ 2 * 3 - 2 ^ 2 * u ^ 2 * 4)) -
      2 * u * ((2 * (1 - u ^ 2) ^ 2 - (1 + u ^ 2) ^ 2) * ((1 + u ^ 2) ^ 2 * 3 - 2 ^ 2 * u ^ 2 * 4) +
        2 * (1 - u ^ 2) ^ 2 * ((1 - u ^ 2) ^ 2 * 4 - (1 + u ^ 2) ^ 2 * 3)) ≠ 0 := by
    intro h; apply hsabcd; linear_combination h
  field_simp [hden, hu0, hu1, hc3u0, hs3u0, hd1, hd2, hd5]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcb3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    rw [pow_three_eq_mul_sq, hsq3]; ring
  ring_nf; simp only [hsq3, hcb3]; ring

/-- **Section 7 (, Case 1 of `fig:parametric1`)**:
`(a, b, c, d) = (t, 2t, π / 3 - 2t, π / 6 - t)`. -/
theorem thm_5invIncircles_case1 (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) (t : ℝ)
    (ha : anglePBA T M = t) (hb : anglePBC T M = 2 * t)
    (hc : anglePCB T M = Real.pi / 3 - 2 * t) (hd : anglePCA T M = Real.pi / 6 - t) :
    1 / (cevianSubtriangle1 T hM).inradius + 1 / (cevianSubtriangle4 T hM).inradius +
        1 / (cevianSubtriangle6 T hM).inradius =
      1 / (cevianSubtriangle2 T hM).inradius + 1 / (cevianSubtriangle3 T hM).inradius +
        1 / (cevianSubtriangle5 T hM).inradius :=
  inv_subInradius_alt_73_of T hM ha hb hc hd
    (trigDiff73_case1 t (by linarith [anglePBA_pos T hM]) (by linarith [anglePCA_pos T hM]))

/-- **Section 7 (, Case 2 of `fig:parametric1`)**:
`(a, b, c, d) = (π / 2 - t, π / 3 - t, t, 2t)`. -/
theorem thm_5invIncircles_case2 (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) (t : ℝ)
    (ha : anglePBA T M = Real.pi / 2 - t) (hb : anglePBC T M = Real.pi / 3 - t)
    (hc : anglePCB T M = t) (hd : anglePCA T M = 2 * t) :
    1 / (cevianSubtriangle1 T hM).inradius + 1 / (cevianSubtriangle4 T hM).inradius +
        1 / (cevianSubtriangle6 T hM).inradius =
      1 / (cevianSubtriangle2 T hM).inradius + 1 / (cevianSubtriangle3 T hM).inradius +
        1 / (cevianSubtriangle5 T hM).inradius :=
  inv_subInradius_alt_73_of T hM ha hb hc hd
    (trigDiff73_case2 t (by linarith [anglePCB_pos T hM])
      (by linarith [sum_interior_angles_lt_pi T hM]))

/-- **Section 7 (, Case 3 of `fig:parametric1`)**:
`(a, b, c, d) = (2t, t, 3t, π / 2 - t)`. -/
theorem thm_5invIncircles_case3 (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) (t : ℝ)
    (ha : anglePBA T M = 2 * t) (hb : anglePBC T M = t)
    (hc : anglePCB T M = 3 * t) (hd : anglePCA T M = Real.pi / 2 - t) :
    1 / (cevianSubtriangle1 T hM).inradius + 1 / (cevianSubtriangle4 T hM).inradius +
        1 / (cevianSubtriangle6 T hM).inradius =
      1 / (cevianSubtriangle2 T hM).inradius + 1 / (cevianSubtriangle3 T hM).inradius +
        1 / (cevianSubtriangle5 T hM).inradius :=
  inv_subInradius_alt_73_of T hM ha hb hc hd
    (trigDiff73_case3 t (by linarith [anglePBC_pos T hM])
      (by linarith [sum_interior_angles_lt_pi T hM]))

/-- **Section 7 (, Case 4 of `fig:parametric1`)**:
`(a, b, c, d) = (t, t, π / 2 - t, π / 4)`. -/
theorem thm_5invIncircles_case4 (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) (t : ℝ)
    (ha : anglePBA T M = t) (hb : anglePBC T M = t)
    (hc : anglePCB T M = Real.pi / 2 - t) (hd : anglePCA T M = Real.pi / 4) :
    1 / (cevianSubtriangle1 T hM).inradius + 1 / (cevianSubtriangle4 T hM).inradius +
        1 / (cevianSubtriangle6 T hM).inradius =
      1 / (cevianSubtriangle2 T hM).inradius + 1 / (cevianSubtriangle3 T hM).inradius +
        1 / (cevianSubtriangle5 T hM).inradius :=
  inv_subInradius_alt_73_of T hM ha hb hc hd
    (trigDiff73_case4 t (by linarith [anglePBA_pos T hM])
      (by linarith [sum_interior_angles_lt_pi T hM]))

/-- **Section 7 (, Case 5 of `fig:parametric1`)**:
`(a, b, c, d) = (3t, π / 6 - t, π / 2 - 3t, 6t)`. -/
theorem thm_5invIncircles_case5 (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) (t : ℝ)
    (ha : anglePBA T M = 3 * t) (hb : anglePBC T M = Real.pi / 6 - t)
    (hc : anglePCB T M = Real.pi / 2 - 3 * t) (hd : anglePCA T M = 6 * t) :
    1 / (cevianSubtriangle1 T hM).inradius + 1 / (cevianSubtriangle4 T hM).inradius +
        1 / (cevianSubtriangle6 T hM).inradius =
      1 / (cevianSubtriangle2 T hM).inradius + 1 / (cevianSubtriangle3 T hM).inradius +
        1 / (cevianSubtriangle5 T hM).inradius :=
  inv_subInradius_alt_73_of T hM ha hb hc hd
    (trigDiff73_case5 t (by linarith [anglePBA_pos T hM])
      (by linarith [sum_interior_angles_lt_pi T hM]))

/-- **Section 7**: If `M` is an interior point of `△ABC` whose
angle quadruple `(∠ M B A, ∠ M B C, ∠ M C B, ∠ M C A)` belongs to any of the five
one-parameter families depicted in Figure `fig:parametric1`, then
`1 / r_1 + 1 / r_4 + 1 / r_6 = 1 / r_2 + 1 / r_3 + 1 / r_5`. -/
theorem thm_5invIncircles (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) (t : ℝ)
    (hcases :
      (anglePBA T M = t ∧ anglePBC T M = 2 * t ∧
        anglePCB T M = Real.pi / 3 - 2 * t ∧ anglePCA T M = Real.pi / 6 - t) ∨
      (anglePBA T M = Real.pi / 2 - t ∧ anglePBC T M = Real.pi / 3 - t ∧
        anglePCB T M = t ∧ anglePCA T M = 2 * t) ∨
      (anglePBA T M = 2 * t ∧ anglePBC T M = t ∧
        anglePCB T M = 3 * t ∧ anglePCA T M = Real.pi / 2 - t) ∨
      (anglePBA T M = t ∧ anglePBC T M = t ∧
        anglePCB T M = Real.pi / 2 - t ∧ anglePCA T M = Real.pi / 4) ∨
      (anglePBA T M = 3 * t ∧ anglePBC T M = Real.pi / 6 - t ∧
        anglePCB T M = Real.pi / 2 - 3 * t ∧ anglePCA T M = 6 * t)) :
    1 / (cevianSubtriangle1 T hM).inradius + 1 / (cevianSubtriangle4 T hM).inradius +
        1 / (cevianSubtriangle6 T hM).inradius =
      1 / (cevianSubtriangle2 T hM).inradius + 1 / (cevianSubtriangle3 T hM).inradius +
        1 / (cevianSubtriangle5 T hM).inradius := by
  rcases hcases with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ |
    ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩
  · exact thm_5invIncircles_case1 T hM t ha hb hc hd
  · exact thm_5invIncircles_case2 T hM t ha hb hc hd
  · exact thm_5invIncircles_case3 T hM t ha hb hc hd
  · exact thm_5invIncircles_case4 T hM t ha hb hc hd
  · exact thm_5invIncircles_case5 T hM t ha hb hc hd

end WeierstrassTrigIdentities

section EuclideanPlaneWitnesses

open scoped RealInnerProductSpace

private noncomputable def unitRayVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

private lemma inner_unitRayVec (θ₁ θ₂ : ℝ) :
    ⟪unitRayVec θ₁, unitRayVec θ₂⟫ = Real.cos (θ₁ - θ₂) := by
  simp only [unitRayVec, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
  rw [Real.cos_sub]; ring

private lemma norm_unitRayVec (θ : ℝ) : ‖unitRayVec θ‖ = 1 := by
  have hsq : ‖unitRayVec θ‖ ^ 2 = 1 := by
    simp only [unitRayVec, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [Real.cos_sq_add_sin_sq θ]
  nlinarith [norm_nonneg (unitRayVec θ)]

private lemma angle_unitRayVec {θ₁ θ₂ : ℝ} (h0 : 0 ≤ θ₁ - θ₂) (hpi : θ₁ - θ₂ ≤ Real.pi) :
    InnerProductGeometry.angle (unitRayVec θ₁) (unitRayVec θ₂) = θ₁ - θ₂ := by
  rw [InnerProductGeometry.angle, inner_unitRayVec, norm_unitRayVec, norm_unitRayVec,
    mul_one, div_one, Real.arccos_cos h0 hpi]

/-- Explicit Euclidean plane triangle `△ABC` with `B = (0, 0)`, `C = (1, 0)`, and vertex `A`
determined by base angles `∠ A B C = a + b` and `∠ A C B = c + d`. -/
noncomputable def witnessTriangle (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (habcd : a + b + c + d < Real.pi) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) where
  points := ![
    (Real.sin (c + d) / Real.sin (a + b + c + d)) • unitRayVec (a + b),
    WithLp.toLp 2 ![0, 0],
    WithLp.toLp 2 ![1, 0]]
  independent := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw hp
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw
      (WithLp.toLp 2 ![0, 0])] at hp
    have hs1 : 0 < Real.sin (c + d) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hs2 : 0 < Real.sin (a + b + c + d) := Real.sin_pos_of_pos_of_lt_pi (by linarith) habcd
    have hs3 : 0 < Real.sin (a + b) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hw' : w 0 + w 1 + w 2 = 0 := by simpa [Fin.sum_univ_three] using hw
    have hc1 : w 0 * (Real.sin (c + d) / Real.sin (a + b + c + d) * Real.sin (a + b)) = 0 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hp
      simpa [Fin.sum_univ_three, vsub_eq_sub, unitRayVec] using this
    have hc0 :
        w 0 * (Real.sin (c + d) / Real.sin (a + b + c + d) * Real.cos (a + b)) + w 2 = 0 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hp
      simpa [Fin.sum_univ_three, vsub_eq_sub, unitRayVec] using this
    have hw0 : w 0 = 0 := by
      rcases mul_eq_zero.mp hc1 with h | h
      · exact h
      · exfalso; have : 0 < Real.sin (c + d) / Real.sin (a + b + c + d) * Real.sin (a + b) := by
          positivity
        linarith
    have hw2 : w 2 = 0 := by rw [hw0, zero_mul, zero_add] at hc0; exact hc0
    have hw1 : w 1 = 0 := by linarith
    intro i; fin_cases i <;> assumption

/-- Explicit interior point `M` in `witnessTriangle a b c d` realizing the cevian angle quadruple
`(a, b, c, d)`. -/
noncomputable def witnessPoint (b c : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (Real.sin c / Real.sin (b + c)) • unitRayVec b

/-- **Joint Non-Vacuity Theorem**: Every admissible angle quadruple `(a, b, c, d)` with
`a, b, c, d > 0` and `a + b + c + d < π` is realized by an explicit non-degenerate triangle
`T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))` and interior point `M ∈ T.interior`. -/
theorem exists_interior_point_with_angles {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (habcd : a + b + c + d < Real.pi) :
    ∃ (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (M : EuclideanSpace ℝ (Fin 2))
      (_ : M ∈ T.interior),
      anglePBA T M = a ∧ anglePBC T M = b ∧ anglePCB T M = c ∧ anglePCA T M = d := by
  let T := witnessTriangle a b c d ha hb hc hd habcd
  let M := witnessPoint b c
  have hs_ab : 0 < Real.sin (a + b) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs_cd : 0 < Real.sin (c + d) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs_bc : 0 < Real.sin (b + c) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs_abcd : 0 < Real.sin (a + b + c + d) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) habcd
  have hs_a : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hs_b : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb (by linarith)
  have hs_c : 0 < Real.sin c := Real.sin_pos_of_pos_of_lt_pi hc (by linarith)
  have hs_d : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd (by linarith)
  let den := Real.sin (b + c) * Real.sin (a + b) * Real.sin (c + d)
  have hden : 0 < den := by positivity
  let w0 := Real.sin b * Real.sin c * Real.sin (a + b + c + d) / den
  let w1 := Real.sin b * Real.sin d * Real.sin (a + b) / den
  let w2 := Real.sin a * Real.sin c * Real.sin (c + d) / den
  have hw_sum : w0 + w1 + w2 = 1 := by
    have h1 : Real.sin (a + b + c + d) =
        Real.sin (a + b) * Real.cos (c + d) + Real.cos (a + b) * Real.sin (c + d) := by
      rw [show a + b + c + d = (a + b) + (c + d) by ring, Real.sin_add]
    have h2 : Real.sin (a + b) * Real.cos b - Real.cos (a + b) * Real.sin b = Real.sin a := by
      rw [Real.sin_add, Real.cos_add]; linear_combination Real.sin a * Real.sin_sq_add_cos_sq b
    have h3 : Real.sin (c + d) * Real.sin (b + c) - Real.sin b * Real.sin c * Real.cos (c + d) =
        Real.sin c * Real.cos b * Real.sin (c + d) + Real.sin b * Real.sin d := by
      have hsub : Real.sin (c + d) * Real.cos c - Real.cos (c + d) * Real.sin c = Real.sin d := by
        rw [← Real.sin_sub]; ring_nf
      rw [Real.sin_add b c]; linear_combination Real.sin b * hsub
    dsimp only [w0, w1, w2]; field_simp [hden.ne']; dsimp only [den]
    linear_combination -Real.sin (a + b) * h3 - Real.sin c * Real.sin (c + d) * h2 +
      Real.sin b * Real.sin c * h1
  have hw0 : 0 < w0 := by dsimp only [w0]; positivity
  have hw1 : 0 < w1 := by dsimp only [w1]; positivity
  have hw2 : 0 < w2 := by dsimp only [w2]; positivity
  have hM_comb : Finset.univ.affineCombination ℝ T.points ![w0, w1, w2] = M := by
    rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _
      (by simpa [Fin.sum_univ_three] using hw_sum) (WithLp.toLp 2 ![0, 0])]
    ext i; fin_cases i
    · suffices w0 * (Real.sin (c + d) / Real.sin (a + b + c + d) * Real.cos (a + b)) + w2 =
          Real.sin c / Real.sin (b + c) * Real.cos b by
        simpa [T, M, witnessTriangle, witnessPoint, unitRayVec, Fin.sum_univ_three,
          vsub_eq_sub, vadd_eq_add]
      have h2 : Real.sin (a + b) * Real.cos b - Real.cos (a + b) * Real.sin b = Real.sin a := by
        rw [Real.sin_add, Real.cos_add]; linear_combination Real.sin a * Real.sin_sq_add_cos_sq b
      dsimp only [w0, w2]; field_simp [hs_bc.ne', hs_abcd.ne', hs_ab.ne']; dsimp only [den]
      rw [← h2]; ring
    · suffices w0 * (Real.sin (c + d) / Real.sin (a + b + c + d) * Real.sin (a + b)) =
          Real.sin c / Real.sin (b + c) * Real.sin b by
        simpa [T, M, witnessTriangle, witnessPoint, unitRayVec, Fin.sum_univ_three,
          vsub_eq_sub, vadd_eq_add]
      dsimp only [w0]; field_simp [hs_bc.ne', hs_abcd.ne', hs_ab.ne', hs_cd.ne']; dsimp only [den]
      ring
  have hM_int : M ∈ T.interior := by
    rw [← hM_comb, T.affineCombination_mem_interior_iff
      (by simpa [Fin.sum_univ_three] using hw_sum)]
    intro i; fin_cases i <;> exact ⟨by dsimp; linarith, by dsimp; linarith⟩
  have hMB : M -ᵥ T.points 1 = (Real.sin c / Real.sin (b + c)) • unitRayVec b := by
    ext i; fin_cases i <;> simp [T, M, witnessTriangle, witnessPoint, vsub_eq_sub]
  have hAB : T.points 0 -ᵥ T.points 1 =
      (Real.sin (c + d) / Real.sin (a + b + c + d)) • unitRayVec (a + b) := by
    ext i; fin_cases i <;> simp [T, witnessTriangle, vsub_eq_sub]
  have hCB : T.points 2 -ᵥ T.points 1 = unitRayVec 0 := by
    ext i; fin_cases i <;> simp [T, witnessTriangle, unitRayVec, vsub_eq_sub]
  have hMC : M -ᵥ T.points 2 = (Real.sin b / Real.sin (b + c)) • unitRayVec (Real.pi - c) := by
    ext i; fin_cases i <;>
      simp [T, M, witnessTriangle, witnessPoint, unitRayVec, vsub_eq_sub,
        Real.cos_pi_sub, Real.sin_pi_sub]
    · field_simp [hs_bc.ne']; rw [Real.sin_add]; ring
    · ring
  have hBC : T.points 1 -ᵥ T.points 2 = unitRayVec Real.pi := by
    ext i; fin_cases i <;> simp [T, witnessTriangle, unitRayVec, vsub_eq_sub]
  have hAC : T.points 0 -ᵥ T.points 2 =
      (Real.sin (a + b) / Real.sin (a + b + c + d)) • unitRayVec (Real.pi - (c + d)) := by
    ext i; fin_cases i <;>
      simp [T, witnessTriangle, unitRayVec, vsub_eq_sub, Real.cos_pi_sub, Real.sin_pi_sub]
    · field_simp [hs_abcd.ne']
      rw [show a + b + c + d = (a + b) + (c + d) by ring, Real.sin_add (a + b) (c + d)]; ring
    · ring
  refine ⟨T, M, hM_int, ?_, ?_, ?_, ?_⟩
  · rw [anglePBA_def, EuclideanGeometry.angle, hMB, hAB,
      InnerProductGeometry.angle_smul_left_of_pos _ _ (div_pos hs_c hs_bc),
      InnerProductGeometry.angle_smul_right_of_pos _ _ (div_pos hs_cd hs_abcd),
      InnerProductGeometry.angle_comm, angle_unitRayVec (by linarith) (by linarith)]; ring
  · rw [anglePBC_def, EuclideanGeometry.angle, hMB, hCB,
      InnerProductGeometry.angle_smul_left_of_pos _ _ (div_pos hs_c hs_bc),
      angle_unitRayVec (by linarith) (by linarith)]; ring
  · rw [anglePCB_def, EuclideanGeometry.angle, hMC, hBC,
      InnerProductGeometry.angle_smul_left_of_pos _ _ (div_pos hs_b hs_bc),
      InnerProductGeometry.angle_comm, angle_unitRayVec (by linarith) (by linarith)]; ring
  · rw [anglePCA_def, EuclideanGeometry.angle, hMC, hAC,
      InnerProductGeometry.angle_smul_left_of_pos _ _ (div_pos hs_b hs_bc),
      InnerProductGeometry.angle_smul_right_of_pos _ _ (div_pos hs_ab hs_abcd),
      angle_unitRayVec (by linarith) (by linarith)]; ring

/-- Concrete non-vacuity witness in `EuclideanSpace ℝ (Fin 2)` for Theorem 7.1 (`thm_linear`). -/
theorem witness_thm_linear :
    ∃ (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (M : EuclideanSpace ℝ (Fin 2))
      (hM : M ∈ T.interior),
      anglePBA T M = Real.pi / 18 ∧ anglePBC T M = Real.pi / 6 ∧
      anglePCB T M = 4 * Real.pi / 9 ∧ anglePCA T M = Real.pi / 9 ∧
      5 * (cevianSubtriangle1 T hM).inradius + 6 * (cevianSubtriangle2 T hM).inradius +
          (cevianSubtriangle4 T hM).inradius =
        (cevianSubtriangle3 T hM).inradius + 3 * (cevianSubtriangle5 T hM).inradius +
          15 * (cevianSubtriangle6 T hM).inradius := by
  obtain ⟨T, M, hM, ha, hb, hc, hd⟩ := exists_interior_point_with_angles
    (a := Real.pi / 18) (b := Real.pi / 6) (c := 4 * Real.pi / 9) (d := Real.pi / 9)
    (by positivity) (by positivity) (by positivity) (by positivity) (by linarith [Real.pi_pos])
  exact ⟨T, M, hM, ha, hb, hc, hd, thm_linear T hM ha hb hc hd⟩

/-- Concrete non-vacuity witness in `EuclideanSpace ℝ (Fin 2)` for Theorem 7.2
(`thm_6thinvIncircles`) at `t = π / 18`. -/
theorem witness_thm_6thinvIncircles :
    ∃ (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (M : EuclideanSpace ℝ (Fin 2))
      (hM : M ∈ T.interior),
      anglePBA T M = 4 * (Real.pi / 18) ∧ anglePBC T M = 5 * (Real.pi / 18) ∧
      anglePCB T M = 3 * (Real.pi / 18) ∧ anglePCA T M = 2 * (Real.pi / 18) ∧
      1 / (cevianSubtriangle1 T hM).inradius + 1 / (cevianSubtriangle3 T hM).inradius +
          1 / (cevianSubtriangle4 T hM).inradius =
        1 / (cevianSubtriangle2 T hM).inradius + 1 / (cevianSubtriangle5 T hM).inradius +
          1 / (cevianSubtriangle6 T hM).inradius := by
  obtain ⟨T, M, hM, ha, hb, hc, hd⟩ := exists_interior_point_with_angles
    (a := 4 * (Real.pi / 18)) (b := 5 * (Real.pi / 18))
    (c := 3 * (Real.pi / 18)) (d := 2 * (Real.pi / 18))
    (by positivity) (by positivity) (by positivity) (by positivity) (by linarith [Real.pi_pos])
  exact ⟨T, M, hM, ha, hb, hc, hd, thm_6thinvIncircles T hM (Real.pi / 18) ha hb hc hd⟩

private lemma witness_thm_5invIncircles_of (t a b c d : ℝ)
    (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c) (hd0 : 0 < d) (habcd : a + b + c + d < Real.pi)
    (hcases :
      (a = t ∧ b = 2 * t ∧ c = Real.pi / 3 - 2 * t ∧ d = Real.pi / 6 - t) ∨
      (a = Real.pi / 2 - t ∧ b = Real.pi / 3 - t ∧ c = t ∧ d = 2 * t) ∨
      (a = 2 * t ∧ b = t ∧ c = 3 * t ∧ d = Real.pi / 2 - t) ∨
      (a = t ∧ b = t ∧ c = Real.pi / 2 - t ∧ d = Real.pi / 4) ∨
      (a = 3 * t ∧ b = Real.pi / 6 - t ∧ c = Real.pi / 2 - 3 * t ∧ d = 6 * t)) :
    ∃ (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (M : EuclideanSpace ℝ (Fin 2))
      (hM : M ∈ T.interior),
      1 / (cevianSubtriangle1 T hM).inradius + 1 / (cevianSubtriangle4 T hM).inradius +
          1 / (cevianSubtriangle6 T hM).inradius =
        1 / (cevianSubtriangle2 T hM).inradius + 1 / (cevianSubtriangle3 T hM).inradius +
          1 / (cevianSubtriangle5 T hM).inradius := by
  obtain ⟨T, M, hM, ha, hb, hc, hd⟩ :=
    exists_interior_point_with_angles (a := a) (b := b) (c := c) (d := d) ha0 hb0 hc0 hd0 habcd
  refine ⟨T, M, hM, thm_5invIncircles T hM t ?_⟩
  rw [ha, hb, hc, hd]; exact hcases

/-- Concrete non-vacuity witness in `EuclideanSpace ℝ (Fin 2)` for Theorem 7.3, Case 1. -/
theorem witness_thm_5invIncircles_case1 :
    ∃ (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (M : EuclideanSpace ℝ (Fin 2))
      (hM : M ∈ T.interior),
      1 / (cevianSubtriangle1 T hM).inradius + 1 / (cevianSubtriangle4 T hM).inradius +
          1 / (cevianSubtriangle6 T hM).inradius =
        1 / (cevianSubtriangle2 T hM).inradius + 1 / (cevianSubtriangle3 T hM).inradius +
          1 / (cevianSubtriangle5 T hM).inradius :=
  witness_thm_5invIncircles_of (Real.pi / 12) (Real.pi / 12) (2 * (Real.pi / 12))
    (Real.pi / 3 - 2 * (Real.pi / 12)) (Real.pi / 6 - Real.pi / 12)
    (by positivity) (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) (Or.inl ⟨rfl, rfl, rfl, rfl⟩)

/-- Concrete non-vacuity witness in `EuclideanSpace ℝ (Fin 2)` for Theorem 7.3, Case 2. -/
theorem witness_thm_5invIncircles_case2 :
    ∃ (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (M : EuclideanSpace ℝ (Fin 2))
      (hM : M ∈ T.interior),
      1 / (cevianSubtriangle1 T hM).inradius + 1 / (cevianSubtriangle4 T hM).inradius +
          1 / (cevianSubtriangle6 T hM).inradius =
        1 / (cevianSubtriangle2 T hM).inradius + 1 / (cevianSubtriangle3 T hM).inradius +
          1 / (cevianSubtriangle5 T hM).inradius :=
  witness_thm_5invIncircles_of (Real.pi / 12) (Real.pi / 2 - Real.pi / 12)
    (Real.pi / 3 - Real.pi / 12) (Real.pi / 12) (2 * (Real.pi / 12))
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by positivity) (by positivity)
    (by linarith [Real.pi_pos]) (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))

/-- Concrete non-vacuity witness in `EuclideanSpace ℝ (Fin 2)` for Theorem 7.3, Case 3. -/
theorem witness_thm_5invIncircles_case3 :
    ∃ (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (M : EuclideanSpace ℝ (Fin 2))
      (hM : M ∈ T.interior),
      1 / (cevianSubtriangle1 T hM).inradius + 1 / (cevianSubtriangle4 T hM).inradius +
          1 / (cevianSubtriangle6 T hM).inradius =
        1 / (cevianSubtriangle2 T hM).inradius + 1 / (cevianSubtriangle3 T hM).inradius +
          1 / (cevianSubtriangle5 T hM).inradius :=
  witness_thm_5invIncircles_of (Real.pi / 12) (2 * (Real.pi / 12)) (Real.pi / 12)
    (3 * (Real.pi / 12)) (Real.pi / 2 - Real.pi / 12)
    (by positivity) (by positivity) (by positivity) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))

/-- Concrete non-vacuity witness in `EuclideanSpace ℝ (Fin 2)` for Theorem 7.3, Case 4. -/
theorem witness_thm_5invIncircles_case4 :
    ∃ (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (M : EuclideanSpace ℝ (Fin 2))
      (hM : M ∈ T.interior),
      1 / (cevianSubtriangle1 T hM).inradius + 1 / (cevianSubtriangle4 T hM).inradius +
          1 / (cevianSubtriangle6 T hM).inradius =
        1 / (cevianSubtriangle2 T hM).inradius + 1 / (cevianSubtriangle3 T hM).inradius +
          1 / (cevianSubtriangle5 T hM).inradius :=
  witness_thm_5invIncircles_of (Real.pi / 12) (Real.pi / 12) (Real.pi / 12)
    (Real.pi / 2 - Real.pi / 12) (Real.pi / 4)
    (by positivity) (by positivity) (by linarith [Real.pi_pos]) (by positivity)
    (by linarith [Real.pi_pos]) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))

/-- Concrete non-vacuity witness in `EuclideanSpace ℝ (Fin 2)` for Theorem 7.3, Case 5. -/
theorem witness_thm_5invIncircles_case5 :
    ∃ (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (M : EuclideanSpace ℝ (Fin 2))
      (hM : M ∈ T.interior),
      1 / (cevianSubtriangle1 T hM).inradius + 1 / (cevianSubtriangle4 T hM).inradius +
          1 / (cevianSubtriangle6 T hM).inradius =
        1 / (cevianSubtriangle2 T hM).inradius + 1 / (cevianSubtriangle3 T hM).inradius +
          1 / (cevianSubtriangle5 T hM).inradius :=
  witness_thm_5invIncircles_of (Real.pi / 24) (3 * (Real.pi / 24))
    (Real.pi / 6 - Real.pi / 24) (Real.pi / 2 - 3 * (Real.pi / 24)) (6 * (Real.pi / 24))
    (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by positivity)
    (by linarith [Real.pi_pos]) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))))

end EuclideanPlaneWitnesses

end Papers.arxiv_1908_02151
