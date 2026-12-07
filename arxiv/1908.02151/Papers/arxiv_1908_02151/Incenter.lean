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

public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Papers.arxiv_1908_02151.Basic
public import Papers.arxiv_1908_02151.TrigModel

import Mathlib.Geometry.Euclidean.Angle.Incenter
import Mathlib.Geometry.Euclidean.Volume.Triangle

/-!
# The Incenter and Six Cevian Incircles

This module formalizes Section 6 of Stanley Rabinowitz, *Relationships Between Six Incircles*
(`arXiv:1908.02151v2`, lines 309–490), analyzing the inradii `r_1, ..., r_6` of the six cevian
subtriangles `T_1, ..., T_6` when `M = T.incenter ∈ T.interior`.

## Main statements

* `Papers.arxiv_1908_02151.incenter_mem_interior`: `T.incenter ∈ T.interior`.
* `Papers.arxiv_1908_02151.anglePBA_incenter_eq_anglePBC`,
  `Papers.arxiv_1908_02151.anglePCB_incenter_eq_anglePCA`,
  `Papers.arxiv_1908_02151.half_angles_incenter_sum_eq_pi_div_two`: half-angle identities at
  `T.incenter`.
* `Papers.arxiv_1908_02151.eq_trig`,
  `Papers.arxiv_1908_02151.subInradius6_div_subInradius1_eq_cot`,
  `Papers.arxiv_1908_02151.subInradius2_div_subInradius3_eq_cot`,
  `subInradius4_div_subInradius5_eq_cot`: cotangent ratio formula and rational cotangent
  identities for `r_6 / r_1`, `r_2 / r_3`, and
  `r_4 / r_5`.
* `Papers.arxiv_1908_02151.thm_incenter60`: `1 / r_1 + 1 / r_4 + 1 / r_5 =`
  `1 / r_2 + 1 / r_3 + 1 / r_6` when `∠ A B C = π / 3`.
* `Papers.arxiv_1908_02151.thm_incenter120`, `Papers.arxiv_1908_02151.thm_incenter120_div`:
  `r_1 * r_2 * r_3 + r_3 * r_4 * r_5 + r_3 * r_4 * r_6 =`
  `r_1 * r_3 * r_4 + r_2 * r_3 * r_4 + r_4 * r_5 * r_6` and its divided form when
  `∠ A B C = 2 * π / 3`.
* `Papers.arxiv_1908_02151.subInradius1_thirty_sixty_ninety` ..
  `Papers.arxiv_1908_02151.subInradius6_thirty_sixty_ninety`,
  `Papers.arxiv_1908_02151.thm_incenter306090`: exact radical formulas and all five identities
  in a `30°–60°–90°` triangle.

## Source correspondence

* `sixIncircles.tex`, Section 6 (`The Incenter`, lines 309–490):
  , , ,
  , and lines 466–474.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1908_02151

open Affine Affine.Simplex EuclideanGeometry
open scoped Real

local notation "subT1" => cevianSubtriangle1
local notation "subT2" => cevianSubtriangle2
local notation "subT3" => cevianSubtriangle3
local notation "subT4" => cevianSubtriangle4
local notation "subT5" => cevianSubtriangle5
local notation "subT6" => cevianSubtriangle6

section IncenterAngles

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- The incenter `T.incenter` of any Euclidean triangle `T` lies strictly in `T.interior`. -/
theorem incenter_mem_interior (T : Affine.Triangle ℝ P) : T.incenter ∈ T.interior :=
  T.incenter_mem_interior

/-- At `M = T.incenter`, `anglePBA T T.incenter = ∠ A B C / 2`. -/
theorem anglePBA_incenter_eq (T : Affine.Triangle ℝ P) :
    anglePBA T T.incenter = ∠ (T.points 0) (T.points 1) (T.points 2) / 2 := by
  rw [anglePBA_def, angle_comm]
  exact T.angle_incenter_eq_angle_div_two (i₁ := 1) (i₂ := 0) (i₃ := 2)
    (by decide) (by decide) (by decide)

/-- At `M = T.incenter`, `anglePBC T T.incenter = ∠ A B C / 2`. -/
theorem anglePBC_incenter_eq (T : Affine.Triangle ℝ P) :
    anglePBC T T.incenter = ∠ (T.points 0) (T.points 1) (T.points 2) / 2 := by
  rw [anglePBC_def, angle_comm, T.angle_incenter_eq_angle_div_two (i₁ := 1) (i₂ := 2) (i₃ := 0)
    (by decide) (by decide) (by decide), angle_comm]

/-- The incenter bisects `∠ A B C`: `anglePBA T T.incenter = anglePBC T T.incenter`. -/
theorem anglePBA_incenter_eq_anglePBC (T : Affine.Triangle ℝ P) :
    anglePBA T T.incenter = anglePBC T T.incenter := by
  rw [anglePBA_incenter_eq, anglePBC_incenter_eq]

/-- At `M = T.incenter`, `anglePCB T T.incenter = ∠ B C A / 2`. -/
theorem anglePCB_incenter_eq (T : Affine.Triangle ℝ P) :
    anglePCB T T.incenter = ∠ (T.points 1) (T.points 2) (T.points 0) / 2 := by
  rw [anglePCB_def, angle_comm]
  exact T.angle_incenter_eq_angle_div_two (i₁ := 2) (i₂ := 1) (i₃ := 0)
    (by decide) (by decide) (by decide)

/-- At `M = T.incenter`, `anglePCA T T.incenter = ∠ B C A / 2`. -/
theorem anglePCA_incenter_eq (T : Affine.Triangle ℝ P) :
    anglePCA T T.incenter = ∠ (T.points 1) (T.points 2) (T.points 0) / 2 := by
  rw [anglePCA_def, angle_comm, T.angle_incenter_eq_angle_div_two (i₁ := 2) (i₂ := 0) (i₃ := 1)
    (by decide) (by decide) (by decide), angle_comm]

/-- The incenter bisects `∠ B C A`: `anglePCB T T.incenter = anglePCA T T.incenter`. -/
theorem anglePCB_incenter_eq_anglePCA (T : Affine.Triangle ℝ P) :
    anglePCB T T.incenter = anglePCA T T.incenter := by
  rw [anglePCB_incenter_eq, anglePCA_incenter_eq]

/-- At `M = T.incenter`, `∠ I A B = ∠ B A C / 2`. -/
theorem angle_IAB_incenter_eq (T : Affine.Triangle ℝ P) :
    ∠ T.incenter (T.points 0) (T.points 1) = ∠ (T.points 1) (T.points 0) (T.points 2) / 2 := by
  rw [angle_comm]
  exact T.angle_incenter_eq_angle_div_two (i₁ := 0) (i₂ := 1) (i₃ := 2)
    (by decide) (by decide) (by decide)

/-- At `M = T.incenter`, `∠ I A C = ∠ B A C / 2`. -/
theorem angle_IAC_incenter_eq (T : Affine.Triangle ℝ P) :
    ∠ T.incenter (T.points 0) (T.points 2) = ∠ (T.points 1) (T.points 0) (T.points 2) / 2 := by
  rw [angle_comm, T.angle_incenter_eq_angle_div_two (i₁ := 0) (i₂ := 2) (i₃ := 1)
    (by decide) (by decide) (by decide), angle_comm]

/-- The three half-angles at the vertices of `T` sum to `π / 2`. -/
theorem half_angles_incenter_sum_eq_pi_div_two (T : Affine.Triangle ℝ P) :
    ∠ T.incenter (T.points 0) (T.points 1) + anglePBC T T.incenter + anglePCB T T.incenter =
      π / 2 := by
  have hA := angle_BAC_eq T T.incenter_mem_interior
  rw [angle_IAB_incenter_eq, hA, anglePBA_incenter_eq_anglePBC, anglePCB_incenter_eq_anglePCA]
  ring

end IncenterAngles

section CotangentHelpers

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private def cycleLeftPerm : Equiv.Perm (Fin 3) where
  toFun | 0 => 2 | 1 => 0 | 2 => 1
  invFun | 0 => 1 | 1 => 2 | 2 => 0
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma cot_pos {θ : ℝ} (h0 : 0 < θ) (hlt : θ < π / 2) : 0 < Real.cot θ := by
  rw [Real.cot_eq_cos_div_sin]
  exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩)
    (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos]))

private lemma sqrt_two_three_powers :
    Real.sqrt 2 ^ 2 = 2 ∧ Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 ∧ Real.sqrt 2 ^ 4 = 4 ∧
      Real.sqrt 3 ^ 2 = 3 ∧ Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 ∧ Real.sqrt 3 ^ 4 = 9 ∧
      Real.sqrt 6 = Real.sqrt 3 * Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨h2, ?_, ?_, h3, ?_, ?_, ?_⟩
  · rw [pow_succ, h2]
  · rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, h2]; norm_num
  · rw [pow_succ, h3]
  · rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, h3]; norm_num
  · rw [show (6 : ℝ) = 3 * 2 by norm_num, Real.sqrt_mul (by norm_num)]

private lemma sin_cos_pi_div_twelve :
    Real.sin (π / 12) = (Real.sqrt 6 - Real.sqrt 2) / 4 ∧
      Real.cos (π / 12) = (Real.sqrt 6 + Real.sqrt 2) / 4 := by
  refine ⟨?_, ?_⟩
  · rw [show π / 12 = π / 3 - π / 4 by ring, Real.sin_sub,
      Real.sin_pi_div_three, Real.cos_pi_div_three, Real.sin_pi_div_four,
      Real.cos_pi_div_four, sqrt_two_three_powers.2.2.2.2.2.2]; ring
  · rw [show π / 12 = π / 3 - π / 4 by ring, Real.cos_sub,
      Real.sin_pi_div_three, Real.cos_pi_div_three, Real.sin_pi_div_four,
      Real.cos_pi_div_four, sqrt_two_three_powers.2.2.2.2.2.2]; ring

private lemma cot_pi_div_four_sub {θ : ℝ} (h0 : 0 < θ) (hlt : θ < π / 4) :
    Real.cot (π / 4 - θ) = (Real.cot θ + 1) / (Real.cot θ - 1) ∧ 1 < Real.cot θ := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hdiff : 0 < Real.cos θ - Real.sin θ := by
    have hpos : 0 < Real.sin (π / 4 - θ) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four] at hpos
    have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num); nlinarith
  refine ⟨?_, by rw [Real.cot_eq_cos_div_sin, one_lt_div hs]; linarith⟩
  rw [Real.cot_eq_cos_div_sin, Real.cos_sub, Real.sin_sub,
    Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cot_eq_cos_div_sin]
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hs.ne', h2, hdiff.ne']

private lemma exact_cot_values :
    Real.cot (π / 6) = Real.sqrt 3 ∧ Real.cot (π / 8) = Real.sqrt 2 + 1 ∧
      Real.cot (π / 12) = 2 + Real.sqrt 3 ∧
      Real.cot (π / 24) = 2 + Real.sqrt 2 + Real.sqrt 3 + Real.sqrt 6 ∧
      Real.cot (5 * π / 24) = 2 - Real.sqrt 2 - Real.sqrt 3 + Real.sqrt 6 := by
  obtain ⟨hsq2, _, _, hsq3, _, _, h6⟩ := sqrt_two_three_powers
  obtain ⟨hs12, hc12⟩ := sin_cos_pi_div_twelve
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsub : Real.sqrt 3 - 1 ≠ 0 := by
    have : 1 < Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hcot12 : Real.cot (π / 12) = 2 + Real.sqrt 3 := by
    rw [Real.cot_eq_cos_div_sin, hc12, hs12, h6]
    field_simp [h2, hsub]; ring_nf; simp only [hsq3]; ring
  have hcot8 : Real.cot (π / 8) = Real.sqrt 2 + 1 := by
    have hs : Real.sin (π / 8) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
    have hc : Real.cos (π / 8) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
    have hsin := Real.sin_pi_div_four; have hcos := Real.cos_pi_div_four
    rw [show π / 4 = 2 * (π / 8) by ring, Real.sin_two_mul] at hsin
    rw [show π / 4 = 2 * (π / 8) by ring, Real.cos_two_mul] at hcos
    have hlin : Real.cos (π / 8) - (Real.sqrt 2 + 1) * Real.sin (π / 8) = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hc)
      linear_combination 2 * hcos - 2 * (Real.sqrt 2 + 1) * hsin - hsq2
    rw [Real.cot_eq_cos_div_sin, div_eq_iff hs]; linarith
  have hcot24 : Real.cot (π / 24) = 2 + Real.sqrt 2 + Real.sqrt 3 + Real.sqrt 6 := by
    have hs : Real.sin (π / 24) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
    have hc : Real.cos (π / 24) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
    have hcalc : Real.cot (π / 24) = (1 + Real.cos (π / 12)) / Real.sin (π / 12) := by
      calc Real.cot (π / 24) = Real.cos (π / 24) / Real.sin (π / 24) := Real.cot_eq_cos_div_sin _
        _ = (2 * Real.cos (π / 24) ^ 2) / (2 * Real.sin (π / 24) * Real.cos (π / 24)) := by
            field_simp [hs, hc]
        _ = (1 + Real.cos (π / 12)) / Real.sin (π / 12) := by
            rw [show π / 12 = 2 * (π / 24) by ring, Real.sin_two_mul, Real.cos_two_mul]; ring
    rw [hcalc, hc12, hs12, h6]; field_simp [h2, hsub]; ring_nf; simp only [hsq2, hsq3]; ring
  refine ⟨by rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_six, Real.sin_pi_div_six]; ring,
    hcot8, hcot12, hcot24, ?_⟩
  rw [show 5 * π / 24 = π / 4 - π / 24 by ring,
    (cot_pi_div_four_sub (by positivity) (by linarith [Real.pi_pos])).1, hcot24]
  have hden : 2 + Real.sqrt 2 + Real.sqrt 3 + Real.sqrt 6 - 1 ≠ 0 := by
    have := Real.sqrt_nonneg 2; have := Real.sqrt_nonneg 3; have := Real.sqrt_nonneg 6; linarith
  field_simp [hden]; rw [h6]; ring_nf; simp only [hsq2, hsq3]; ring

private lemma triangle_not_collinear (t : Affine.Triangle ℝ P) :
    ¬ Collinear ℝ ({t.points 0, t.points 1, t.points 2} : Set P) := by
  intro hcol
  have hmem : t.points 0 ∈ affineSpan ℝ ({t.points 1, t.points 2} : Set P) :=
    hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp)
      (t.independent.injective.ne (by decide : (1 : Fin 3) ≠ 2))
  have hsub : ({t.points 1, t.points 2} : Set P) ⊆ t.points '' (Set.univ \ {0}) := by
    rintro x (rfl | rfl); exacts [⟨1, by simp, rfl⟩, ⟨2, by simp, rfl⟩]
  exact t.independent.notMem_affineSpan_sdiff (0 : Fin 3) Set.univ (affineSpan_mono ℝ hsub hmem)

private lemma cot_half_add_cot_half {θ₁ θ₂ : ℝ} (h1 : 0 < θ₁) (h2 : 0 < θ₂)
    (hsum : θ₁ + θ₂ < π) :
    Real.cot (θ₁ / 2) + Real.cot (θ₂ / 2) =
      (Real.sin (θ₁ + θ₂) + Real.sin θ₁ + Real.sin θ₂) / (Real.sin θ₁ * Real.sin θ₂) := by
  have hsx : Real.sin (θ₁ / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (half_pos h1) (by linarith [Real.pi_pos])).ne'
  have hsy : Real.sin (θ₂ / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (half_pos h2) (by linarith [Real.pi_pos])).ne'
  have hcx : Real.cos (θ₁ / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hcy : Real.cos (θ₂ / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have _ := Real.sin_sq_add_cos_sq (θ₁ / 2); have _ := Real.sin_sq_add_cos_sq (θ₂ / 2)
  rw [show θ₁ = 2 * (θ₁ / 2) by ring, show θ₂ = 2 * (θ₂ / 2) by ring,
    Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.sin_add (2 * (θ₁ / 2)) (2 * (θ₂ / 2)),
    Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul, Real.cos_two_mul]
  field_simp [hsx, hsy, hcx, hcy]; ring

private lemma dist_div_inradius_eq_cot_add_cot (t : Affine.Triangle ℝ P) :
    dist (t.points 0) (t.points 1) / t.inradius =
      Real.cot (∠ (t.points 1) (t.points 0) (t.points 2) / 2) +
        Real.cot (∠ (t.points 0) (t.points 1) (t.points 2) / 2) := by
  set θ₀ := ∠ (t.points 1) (t.points 0) (t.points 2)
  set θ₁ := ∠ (t.points 0) (t.points 1) (t.points 2)
  set θ₂ := ∠ (t.points 0) (t.points 2) (t.points 1)
  set c := dist (t.points 0) (t.points 1)
  have hpi : θ₀ + θ₁ + θ₂ = π := by
    have h := angle_add_angle_add_angle_eq_pi (t.points 2)
      (t.independent.injective.ne (by decide : (1 : Fin 3) ≠ 0))
    dsimp only [θ₀, θ₁, θ₂]
    linarith [angle_comm (t.points 1) (t.points 2) (t.points 0),
      angle_comm (t.points 2) (t.points 0) (t.points 1)]
  have hncol := triangle_not_collinear t
  have hncol0 : ¬ Collinear ℝ ({t.points 1, t.points 0, t.points 2} : Set P) :=
    mt (fun hc ↦ hc.subset (by grind)) hncol
  have hncol2 : ¬ Collinear ℝ ({t.points 0, t.points 2, t.points 1} : Set P) :=
    mt (fun hc ↦ hc.subset (by grind)) hncol
  have hs0_ne : Real.sin θ₀ ≠ 0 := (sin_pos_of_not_collinear hncol0).ne'
  have hs1_ne : Real.sin θ₁ ≠ 0 := (sin_pos_of_not_collinear hncol).ne'
  have hs2_ne : Real.sin θ₂ ≠ 0 := (sin_pos_of_not_collinear hncol2).ne'
  have hc_ne : c ≠ 0 := dist_ne_zero.mpr (t.independent.injective.ne (by decide))
  have ha : dist (t.points 1) (t.points 2) = c * Real.sin θ₀ / Real.sin θ₂ := by
    have h := (law_sin (t.points 2) (t.points 0) (t.points 1)).symm
    rw [angle_comm (t.points 2) (t.points 0) (t.points 1),
      angle_comm (t.points 1) (t.points 2) (t.points 0), mul_comm (Real.sin θ₀),
      mul_comm (Real.sin θ₂)] at h
    exact (eq_div_iff hs2_ne).mpr h
  have hb : dist (t.points 2) (t.points 0) = c * Real.sin θ₁ / Real.sin θ₂ := by
    have h := (law_sin (t.points 2) (t.points 1) (t.points 0)).symm
    rw [angle_comm (t.points 2) (t.points 1) (t.points 0), dist_comm (t.points 1) (t.points 0),
      dist_comm (t.points 0) (t.points 2), mul_comm (Real.sin θ₁), mul_comm (Real.sin θ₂)] at h
    exact (eq_div_iff hs2_ne).mpr h
  have hvol : t.volume = 2⁻¹ * c * (c * Real.sin θ₁ / Real.sin θ₂) * Real.sin θ₀ := by
    have h := t.volume_eq_mul_sin (i₁ := 1) (i₂ := 0) (i₃ := 2) (by decide) (by decide) (by decide)
    rw [dist_comm (t.points 1) (t.points 0), dist_comm (t.points 0) (t.points 2), hb] at h; exact h
  have hs2_eq : Real.sin θ₂ = Real.sin (θ₀ + θ₁) := by
    rw [show θ₂ = π - (θ₀ + θ₁) by linarith, Real.sin_pi_sub]
  dsimp only [θ₀, θ₁, θ₂, c] at hs0_ne hs1_ne hs2_ne hc_ne hs2_eq ha hb hvol ⊢
  rw [cot_half_add_cot_half (angle_pos_of_not_collinear hncol0)
      (angle_pos_of_not_collinear hncol) (by linarith [angle_pos_of_not_collinear hncol2]),
    ← hs2_eq, inradius_eq_volume_div_semiperimeter, semiperimeter_def, ha, hb, hvol]
  field_simp [hc_ne, hs0_ne, hs1_ne, hs2_ne]

private lemma sbtw_point_incenter_cevian (T : Affine.Triangle ℝ P)
    (hM : T.incenter ∈ T.interior) (i : Fin 3) :
    Sbtw ℝ (T.points i) T.incenter (T.cevianPoint T.incenter i) := by
  have hnotMem : T.points i ∉ affineSpan ℝ (Set.range (T.faceOpposite i).points) := by
    have h := T.notMem_affineSpan_faceOpposite_of_barycentric i
      (mem_affineSpan ℝ (Set.mem_range_self i))
    rw [T.barycentricCoord_points i, Pi.single_eq_same] at h; exact h one_ne_zero
  have hne : T.cevianPoint T.incenter i ≠ T.points i := fun heq ↦
    hnotMem (heq ▸ T.cevianPoint_mem_affineSpan_faceOpposite hM i)
  have hsb : Sbtw ℝ (T.cevianPoint T.incenter i)
      (AffineMap.lineMap (T.cevianPoint T.incenter i) (T.points i)
        (T.barycentricCoord T.incenter i)) (T.points i) := by
    rw [sbtw_lineMap_iff]
    exact ⟨hne, T.barycentricCoord_pos_of_mem_interior hM i,
      T.barycentricCoord_lt_one_of_mem_interior hM i⟩
  rw [T.lineMap_cevianPoint_self hM i] at hsb; exact hsb.symm

private lemma sbtw_cevianPoint_incenter (T : Affine.Triangle ℝ P)
    (hM : T.incenter ∈ T.interior) (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Sbtw ℝ (T.points j) (T.cevianPoint T.incenter i) (T.points k) := by
  have hsum := T.sum_barycentricCoord_eq_one
    (T.closedInterior_subset_affineSpan (T.interior_subset_closedInterior hM))
  have hden : 0 < 1 - T.barycentricCoord T.incenter i :=
    sub_pos.mpr (T.barycentricCoord_lt_one_of_mem_interior hM i)
  have hjk_sum : T.barycentricCoord T.incenter j + T.barycentricCoord T.incenter k =
      1 - T.barycentricCoord T.incenter i := by
    rw [Fin.sum_univ_three] at hsum
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hjk <;> dsimp <;> linarith
  have hceq : T.cevianPoint T.incenter i = AffineMap.lineMap (T.points j) (T.points k)
      (T.barycentricCoord T.incenter k / (1 - T.barycentricCoord T.incenter i)) := by
    rw [T.cevianPoint_def T.incenter i,
      ← Finset.univ.affineCombination_affineCombinationLineMapWeights T.points
        (Finset.mem_univ j) (Finset.mem_univ k)
        (T.barycentricCoord T.incenter k / (1 - T.barycentricCoord T.incenter i))]
    congr 1; ext t
    have ht : t = i ∨ t = j ∨ t = k := by
      fin_cases t <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hjk ⊢
    rcases ht with rfl | rfl | rfl
    · simp [hij, hik]
    · rw [ite_eq_right hij.symm, Finset.affineCombinationLineMapWeights_apply_left hjk]
      field_simp [hden.ne']; linarith
    · rw [ite_eq_right hik.symm, Finset.affineCombinationLineMapWeights_apply_right hjk]
  rw [hceq, sbtw_lineMap_iff]
  refine ⟨T.independent.injective.ne hjk,
    div_pos (T.barycentricCoord_pos_of_mem_interior hM k) hden, ?_⟩
  rw [div_lt_one hden]; linarith [T.barycentricCoord_pos_of_mem_interior hM j]

private lemma incenter_wing_cot (T : Affine.Triangle ℝ P)
    (hM : T.incenter ∈ T.interior) (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (t : Affine.Triangle ℝ P) (hp0 : t.points 0 = T.points j) (hp1 : t.points 1 = T.incenter)
    (hp2 : t.points 2 = T.cevianPoint T.incenter i) :
    dist T.incenter (T.points j) / t.inradius =
      Real.cot (∠ T.incenter (T.points j) (T.points k) / 2) +
        Real.cot ((∠ T.incenter (T.points i) (T.points j) +
          ∠ T.incenter (T.points j) (T.points i)) / 2) := by
  have hang_j : ∠ (t.points 1) (t.points 0) (t.points 2) =
      ∠ T.incenter (T.points j) (T.points k) := by
    rw [hp0, hp1, hp2]; exact (sbtw_cevianPoint_incenter T hM i j k hij hik hjk).angle_eq_right _
  have hang_I : ∠ (t.points 0) (t.points 1) (t.points 2) =
      ∠ T.incenter (T.points i) (T.points j) + ∠ T.incenter (T.points j) (T.points i) := by
    rw [hp0, hp1, hp2]
    have hext := exterior_angle_eq_angle_add_angle (p₃ := T.points j)
      (T.cevianPoint T.incenter i) (sbtw_point_incenter_cevian T hM i).symm
    rw [hext, angle_comm (T.points j) (T.points i) T.incenter, add_comm]
  have h := dist_div_inradius_eq_cot_add_cot t
  rw [hang_j, hang_I, hp0, hp1, dist_comm] at h; exact h

private lemma incenter_right_wing_cot (T : Affine.Triangle ℝ P)
    (hM : T.incenter ∈ T.interior) (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (t : Affine.Triangle ℝ P) (hp0 : t.points 0 = T.incenter)
    (hp1 : t.points 1 = T.cevianPoint T.incenter i) (hp2 : t.points 2 = T.points k) :
    dist T.incenter (T.points k) / t.inradius =
      Real.cot (∠ T.incenter (T.points k) (T.points j) / 2) +
        Real.cot ((∠ T.incenter (T.points i) (T.points k) +
          ∠ T.incenter (T.points k) (T.points i)) / 2) := by
  let t' := t.reindex cycleLeftPerm.symm
  rw [← t.inradius_reindex cycleLeftPerm.symm]
  exact incenter_wing_cot T hM i k j hik hij hjk.symm t'
    (by simp [t', cycleLeftPerm, hp2]) (by simp [t', cycleLeftPerm, hp0])
    (by simp [t', cycleLeftPerm, hp1])

private lemma subInradius_cot_formulas (T : Affine.Triangle ℝ P)
    (hM : T.incenter ∈ T.interior) :
    let a := ∠ T.incenter (T.points 0) (T.points 1) / 2
    let b := anglePBC T T.incenter / 2
    let c := anglePCB T T.incenter / 2
    dist T.incenter (T.points 1) / (subT1 T hM).inradius = Real.cot b + Real.cot (a + b) ∧
      dist T.incenter (T.points 2) / (subT2 T hM).inradius = Real.cot c + Real.cot (c + a) ∧
      dist T.incenter (T.points 2) / (subT3 T hM).inradius = Real.cot c + Real.cot (b + c) ∧
      dist T.incenter (T.points 0) / (subT4 T hM).inradius = Real.cot a + Real.cot (a + b) ∧
      dist T.incenter (T.points 0) / (subT5 T hM).inradius = Real.cot a + Real.cot (c + a) ∧
      dist T.incenter (T.points 1) / (subT6 T hM).inradius = Real.cot b + Real.cot (b + c) := by
  dsimp only
  have p1 := cevianSubtriangle1_points T hM; have p2 := cevianSubtriangle2_points T hM
  have p3 := cevianSubtriangle3_points T hM; have p4 := cevianSubtriangle4_points T hM
  have p5 := cevianSubtriangle5_points T hM; have p6 := cevianSubtriangle6_points T hM
  have h1 := incenter_wing_cot T hM 0 1 2 (by decide) (by decide) (by decide) _ p1.1 p1.2.1 p1.2.2
  have h2 := incenter_right_wing_cot T hM 0 1 2 (by decide) (by decide) (by decide) _
    p2.1 p2.2.1 p2.2.2
  have h3 := incenter_wing_cot T hM 1 2 0 (by decide) (by decide) (by decide) _ p3.1 p3.2.1 p3.2.2
  have h4 := incenter_right_wing_cot T hM 1 2 0 (by decide) (by decide) (by decide) _
    p4.1 p4.2.1 p4.2.2
  have h5 := incenter_wing_cot T hM 2 0 1 (by decide) (by decide) (by decide) _ p5.1 p5.2.1 p5.2.2
  have h6 := incenter_right_wing_cot T hM 2 0 1 (by decide) (by decide) (by decide) _
    p6.1 p6.2.1 p6.2.2
  have hBA : ∠ T.incenter (T.points 1) (T.points 0) = anglePBC T T.incenter := by
    rw [← anglePBA_def, anglePBA_incenter_eq_anglePBC]
  have hCA : ∠ T.incenter (T.points 2) (T.points 0) = anglePCB T T.incenter := by
    rw [← anglePCA_def, anglePCB_incenter_eq_anglePCA]
  have hAC : ∠ T.incenter (T.points 0) (T.points 2) = ∠ T.incenter (T.points 0) (T.points 1) := by
    rw [angle_IAC_incenter_eq, angle_IAB_incenter_eq]
  rw [← anglePBC_def, hBA] at h1; rw [← anglePCB_def, hAC, hCA] at h2
  rw [← anglePCB_def, hCA, ← anglePBC_def] at h3; rw [hAC, hBA] at h4
  rw [hCA, hAC] at h5; rw [← anglePBC_def, ← anglePCB_def, hBA] at h6
  exact ⟨by rw [h1]; congr 1; ring, by rw [h2]; congr 1; ring, by rw [h3]; congr 1; ring,
    by rw [h4]; congr 1; ring, by rw [h5]; congr 1; ring, by rw [h6]; congr 1; ring⟩

end CotangentHelpers

section CotangentParametrization

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private lemma incenter_quarter_angles_bounds (T : Affine.Triangle ℝ P)
    (hM : T.incenter ∈ T.interior) :
    let a := ∠ T.incenter (T.points 0) (T.points 1) / 2
    let b := anglePBC T T.incenter / 2
    let c := anglePCB T T.incenter / 2
    0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = π / 4 := by
  dsimp only
  have hb0 : 0 < anglePBC T T.incenter := anglePBC_pos T hM
  have hc0 : 0 < anglePCB T T.incenter := anglePCB_pos T hM
  have hsum0 := half_angles_incenter_sum_eq_pi_div_two T
  have ha0 : 0 < ∠ T.incenter (T.points 0) (T.points 1) := by
    rw [angle_IAB_incenter_eq]
    have hA := angle_BAC_eq T hM; have hlt := sum_interior_angles_lt_pi T hM; linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma cot_add_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x + y < π / 2) :
    Real.cot (x + y) = (Real.cot x * Real.cot y - 1) / (Real.cot x + Real.cot y) := by
  have hsx : Real.sin x ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.pi_pos])).ne'
  have hsy : Real.sin y ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hy (by linarith [Real.pi_pos])).ne'
  have hsxy : Real.sin (x + y) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])).ne'
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
    Real.cos_add, Real.sin_add]
  field_simp [hsx, hsy, hsxy]; ring

private lemma ratio_of_common_num {d r₁ r₂ x y : ℝ} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (hx : x ≠ 0) (h₁ : d / r₁ = x) (h₂ : d / r₂ = y) : r₁ / r₂ = y / x := by
  have hd1 : d = x * r₁ := (div_eq_iff hr₁).mp h₁
  have hd2 : d = y * r₂ := (div_eq_iff hr₂).mp h₂
  rw [div_eq_div_iff hr₂ hx]; linarith

/-- **Section 6**: With half-angles `2a = ∠ I A B`, `2b = ∠ I B C`, and
`2c = ∠ I C B` at the incenter `I = T.incenter`,
`r_6 / r_1 = (cot b + cot (a + b)) / (cot b + cot (b + c))`. -/
theorem eq_trig (T : Affine.Triangle ℝ P) (hM : T.incenter ∈ T.interior) :
    let a := ∠ T.incenter (T.points 0) (T.points 1) / 2
    let b := anglePBC T T.incenter / 2
    let c := anglePCB T T.incenter / 2
    (subT6 T hM).inradius / (subT1 T hM).inradius =
      (Real.cot b + Real.cot (a + b)) / (Real.cot b + Real.cot (b + c)) := by
  dsimp only
  obtain ⟨h1, _, _, _, _, h6⟩ := subInradius_cot_formulas T hM
  have hden : Real.cot (anglePBC T T.incenter / 2) +
      Real.cot (anglePBC T T.incenter / 2 + anglePCB T T.incenter / 2) ≠ 0 := by
    rw [← h6]; exact (div_pos (dist_pos.mpr (T.incenter_ne_point 1)) (subT6 T hM).inradius_pos).ne'
  exact ratio_of_common_num (subT6 T hM).inradius_pos.ne' (subT1 T hM).inradius_pos.ne' hden h6 h1

/-- **Section 6 (Cotangent formula for `r_6 / r_1`)**: Writing `C_a = cot a` and `C_b = cot b`,
`r_6 / r_1 = ((C_a - 1) * (C_b ^ 2 + 2 * C_a * C_b - 1)) /`
`((C_a + C_b) * (1 + C_a - C_b + C_a * C_b))`. -/
theorem subInradius6_div_subInradius1_eq_cot (T : Affine.Triangle ℝ P)
    (hM : T.incenter ∈ T.interior) :
    let ca := Real.cot (∠ T.incenter (T.points 0) (T.points 1) / 2)
    let cb := Real.cot (anglePBC T T.incenter / 2)
    (subT6 T hM).inradius / (subT1 T hM).inradius =
      ((ca - 1) * (cb ^ 2 + 2 * ca * cb - 1)) / ((ca + cb) * (1 + ca - cb + ca * cb)) := by
  dsimp only
  obtain ⟨ha, hb, hc, hsum⟩ := incenter_quarter_angles_bounds T hM
  have heq := eq_trig T hM; dsimp only at heq
  set a := ∠ T.incenter (T.points 0) (T.points 1) / 2
  set b := anglePBC T T.incenter / 2
  set c := anglePCB T T.incenter / 2
  obtain ⟨hcot_bc, hca_gt⟩ := cot_pi_div_four_sub ha (by linarith)
  have hcb_gt : 1 < Real.cot b := (cot_pi_div_four_sub hb (by linarith)).2
  rw [heq, show b + c = π / 4 - a by linarith, hcot_bc,
    cot_add_eq ha hb (by linarith [Real.pi_pos])]
  have hca_ne : Real.cot a - 1 ≠ 0 := by linarith
  have hcab_ne : Real.cot a + Real.cot b ≠ 0 := by linarith
  have hden2 : 1 + Real.cot a - Real.cot b + Real.cot a * Real.cot b ≠ 0 := by nlinarith
  have hden1 : Real.cot b + (Real.cot a + 1) / (Real.cot a - 1) ≠ 0 :=
    (add_pos (by linarith) (div_pos (by linarith) (by linarith))).ne'
  rw [div_eq_div_iff hden1 (mul_ne_zero hcab_ne hden2)]
  field_simp [hca_ne, hcab_ne]; ring

/-- **Section 6 (Cotangent formula for `r_2 / r_3`)**: Writing `C_a = cot a` and `C_b = cot b`,
`r_2 / r_3 = ((C_b - 1) * (C_b * C_a ^ 2 - 2 * C_a - C_b)) /`
`((C_a - 1) * (C_a * C_b ^ 2 - 2 * C_b - C_a))`. -/
theorem subInradius2_div_subInradius3_eq_cot (T : Affine.Triangle ℝ P)
    (hM : T.incenter ∈ T.interior) :
    let ca := Real.cot (∠ T.incenter (T.points 0) (T.points 1) / 2)
    let cb := Real.cot (anglePBC T T.incenter / 2)
    (subT2 T hM).inradius / (subT3 T hM).inradius =
      ((cb - 1) * (cb * ca ^ 2 - 2 * ca - cb)) / ((ca - 1) * (ca * cb ^ 2 - 2 * cb - ca)) := by
  dsimp only
  obtain ⟨_, h2, h3, _, _, _⟩ := subInradius_cot_formulas T hM
  obtain ⟨ha, hb, hc, hsum⟩ := incenter_quarter_angles_bounds T hM
  set a := ∠ T.incenter (T.points 0) (T.points 1) / 2
  set b := anglePBC T T.incenter / 2
  set c := anglePCB T T.incenter / 2
  have hden : Real.cot c + Real.cot (c + a) ≠ 0 :=
    (add_pos (cot_pos hc (by linarith)) (cot_pos (by linarith) (by linarith))).ne'
  have hratio := ratio_of_common_num (subT2 T hM).inradius_pos.ne' (subT3 T hM).inradius_pos.ne'
    hden h2 h3
  obtain ⟨hcot_c, hcab_gt1⟩ := cot_pi_div_four_sub (by linarith : 0 < a + b) (by linarith)
  rw [cot_add_eq ha hb (by linarith [Real.pi_pos])] at hcab_gt1
  obtain ⟨hcot_bc, hca_gt⟩ := cot_pi_div_four_sub ha (by linarith)
  obtain ⟨hcot_ca, hcb_gt⟩ := cot_pi_div_four_sub hb (by linarith)
  rw [hratio, show b + c = π / 4 - a by linarith, show c + a = π / 4 - b by linarith,
    show c = π / 4 - (a + b) by linarith, hcot_c, hcot_bc, hcot_ca,
    cot_add_eq ha hb (by linarith [Real.pi_pos])]
  have hca_ne : Real.cot a - 1 ≠ 0 := by linarith
  have hcb_ne : Real.cot b - 1 ≠ 0 := by linarith
  have hcab_ne : Real.cot a + Real.cot b ≠ 0 := by linarith
  have hab_sub_pos : 0 < Real.cot a * Real.cot b - 1 - (Real.cot a + Real.cot b) := by
    have hlt := (one_lt_div (by linarith)).mp hcab_gt1
    linarith
  have hab_sub_ne : Real.cot a * Real.cot b - 1 - (Real.cot a + Real.cot b) ≠ 0 := hab_sub_pos.ne'
  have hden2 : Real.cot a * Real.cot b ^ 2 - 2 * Real.cot b - Real.cot a ≠ 0 := by
    have hid : Real.cot a * Real.cot b ^ 2 - 2 * Real.cot b - Real.cot a =
        Real.cot b * (Real.cot a * Real.cot b - 1 - (Real.cot a + Real.cot b)) +
          (Real.cot b - 1) * Real.cot a + Real.cot b * (Real.cot b - 1) := by ring
    nlinarith
  have hfrac : ((Real.cot a * Real.cot b - 1) / (Real.cot a + Real.cot b) + 1) /
      ((Real.cot a * Real.cot b - 1) / (Real.cot a + Real.cot b) - 1) =
      (Real.cot a * Real.cot b - 1 + (Real.cot a + Real.cot b)) /
        (Real.cot a * Real.cot b - 1 - (Real.cot a + Real.cot b)) := by
    have hne : (Real.cot a * Real.cot b - 1) / (Real.cot a + Real.cot b) - 1 ≠ 0 := by
      intro h
      have h1 := (div_eq_one_iff_eq hcab_ne).mp (sub_eq_zero.mp h)
      linarith
    rw [div_eq_div_iff hne hab_sub_ne]
    field_simp [hcab_ne]
  rw [hfrac]
  have hden1 : (Real.cot a * Real.cot b - 1 + (Real.cot a + Real.cot b)) /
      (Real.cot a * Real.cot b - 1 - (Real.cot a + Real.cot b)) +
      (Real.cot b + 1) / (Real.cot b - 1) ≠ 0 :=
    (add_pos (div_pos (by linarith) hab_sub_pos)
      (div_pos (by linarith) (by linarith))).ne'
  rw [div_eq_div_iff hden1 (mul_ne_zero hca_ne hden2)]
  field_simp [hca_ne, hcb_ne, hab_sub_ne]; ring

/-- **Section 6 (Cotangent formula for `r_4 / r_5`)**: Writing `C_a = cot a` and `C_b = cot b`,
`r_4 / r_5 = ((C_a + C_b) * (1 - C_a + C_b + C_a * C_b)) /`
`((C_b - 1) * (C_a ^ 2 + 2 * C_a * C_b - 1))`. -/
theorem subInradius4_div_subInradius5_eq_cot (T : Affine.Triangle ℝ P)
    (hM : T.incenter ∈ T.interior) :
    let ca := Real.cot (∠ T.incenter (T.points 0) (T.points 1) / 2)
    let cb := Real.cot (anglePBC T T.incenter / 2)
    (subT4 T hM).inradius / (subT5 T hM).inradius =
      ((ca + cb) * (1 - ca + cb + ca * cb)) / ((cb - 1) * (ca ^ 2 + 2 * ca * cb - 1)) := by
  dsimp only
  obtain ⟨_, _, _, h4, h5, _⟩ := subInradius_cot_formulas T hM
  obtain ⟨ha, hb, hc, hsum⟩ := incenter_quarter_angles_bounds T hM
  set a := ∠ T.incenter (T.points 0) (T.points 1) / 2
  set b := anglePBC T T.incenter / 2
  set c := anglePCB T T.incenter / 2
  have hden : Real.cot a + Real.cot (a + b) ≠ 0 :=
    (add_pos (cot_pos ha (by linarith)) (cot_pos (by linarith) (by linarith))).ne'
  have hratio := ratio_of_common_num (subT4 T hM).inradius_pos.ne' (subT5 T hM).inradius_pos.ne'
    hden h4 h5
  obtain ⟨hcot_ca, hcb_gt⟩ := cot_pi_div_four_sub hb (by linarith)
  have hca_gt : 1 < Real.cot a := (cot_pi_div_four_sub ha (by linarith)).2
  rw [hratio, show c + a = π / 4 - b by linarith, hcot_ca,
    cot_add_eq ha hb (by linarith [Real.pi_pos])]
  have hcb_ne : Real.cot b - 1 ≠ 0 := by linarith
  have hcab_ne : Real.cot a + Real.cot b ≠ 0 := by linarith
  have hden2 : Real.cot a ^ 2 + 2 * Real.cot a * Real.cot b - 1 ≠ 0 := by nlinarith
  have hden1 : Real.cot a + (Real.cot a * Real.cot b - 1) / (Real.cot a + Real.cot b) ≠ 0 :=
    (add_pos (by linarith) (div_pos (by nlinarith) (by linarith))).ne'
  field_simp [hcb_ne, hcab_ne, hden1, hden2]; ring

end CotangentParametrization

section SpecialTriangles

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private lemma inv_subInradius_trig_formulas (T : Affine.Triangle ℝ P)
    (hM : T.incenter ∈ T.interior) :
    let a := ∠ T.incenter (T.points 0) (T.points 1) / 2
    let b := anglePBC T T.incenter / 2
    let c := anglePCB T T.incenter / 2
    let D := 2 * T.circumradius
    1 / (subT1 T hM).inradius =
        Real.sin (2 * b + 2 * c) * (Real.cot b + Real.cot (a + b)) /
          (D * Real.sin (4 * a) * Real.sin (2 * c)) ∧
      1 / (subT2 T hM).inradius =
        Real.sin (2 * b + 2 * c) * (Real.cot c + Real.cot (c + a)) /
          (D * Real.sin (4 * a) * Real.sin (2 * b)) ∧
      1 / (subT3 T hM).inradius =
        Real.sin (2 * b + 2 * c) * (Real.cot c + Real.cot (b + c)) /
          (D * Real.sin (4 * a) * Real.sin (2 * b)) ∧
      1 / (subT4 T hM).inradius =
        Real.sin (2 * c + 2 * a) * (Real.cot a + Real.cot (a + b)) /
          (D * Real.sin (4 * b) * Real.sin (2 * c)) ∧
      1 / (subT5 T hM).inradius =
        Real.sin (2 * c + 2 * a) * (Real.cot a + Real.cot (c + a)) /
          (D * Real.sin (4 * b) * Real.sin (2 * c)) ∧
      1 / (subT6 T hM).inradius =
        Real.sin (2 * b + 2 * c) * (Real.cot b + Real.cot (b + c)) /
          (D * Real.sin (4 * a) * Real.sin (2 * c)) := by
  dsimp only
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := subInradius_cot_formulas T hM
  obtain ⟨ha, hb, hc, hsum⟩ := incenter_quarter_angles_bounds T hM
  set a := ∠ T.incenter (T.points 0) (T.points 1) / 2
  set b := anglePBC T T.incenter / 2
  set c := anglePCB T T.incenter / 2
  have hMB := dist_MB_eq T hM; have hMC := dist_MC_eq T hM
  have hangA : anglePBA T T.incenter = 2 * b := by
    rw [anglePBA_incenter_eq_anglePBC]; dsimp only [b]; ring
  have hangB : anglePBC T T.incenter = 2 * b := by dsimp only [b]; ring
  have hangC : anglePCB T T.incenter = 2 * c := by dsimp only [c]; ring
  have hangD : anglePCA T T.incenter = 2 * c := by
    rw [← anglePCB_incenter_eq_anglePCA]; dsimp only [c]; ring
  have h4a : Real.sin (2 * b + 2 * b + 2 * c + 2 * c) = Real.sin (4 * a) := by
    rw [show 2 * b + 2 * b + 2 * c + 2 * c = π - 4 * a by linarith, Real.sin_pi_sub]
  rw [hangA, hangB, hangC, hangD, h4a] at hMB hMC
  have hsin_ca : Real.sin (2 * c + 2 * a) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])).ne'
  have hsin_ab : Real.sin (2 * a + 2 * b) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])).ne'
  have hMA : dist T.incenter (T.points 0) =
      2 * T.circumradius * Real.sin (4 * b) * Real.sin (2 * c) / Real.sin (2 * c + 2 * a) := by
    have hlaw := law_sin (T.points 1) T.incenter (T.points 0)
    have hAIB : ∠ (T.points 0) T.incenter (T.points 1) = π - (2 * a + 2 * b) := by
      have htri := angle_add_angle_add_angle_eq_pi (T.points 1) (T.incenter_ne_point 0).symm
      rw [angle_comm (T.points 0) (T.points 1) T.incenter, ← anglePBA_def, hangA,
        angle_comm (T.points 1) T.incenter (T.points 0)] at htri
      have hIAB : ∠ T.incenter (T.points 0) (T.points 1) = 2 * a := by dsimp only [a]; ring
      linarith
    have hAB := dist_AB_eq T hM
    rw [hangC, hangD, show 2 * c + 2 * c = 4 * c by ring] at hAB
    rw [angle_comm (T.points 1) T.incenter (T.points 0), hAIB, Real.sin_pi_sub,
      angle_comm (T.points 0) (T.points 1) T.incenter, ← anglePBA_def, hangA, hAB] at hlaw
    have hsin4c : Real.sin (4 * c) = 2 * Real.sin (2 * c) * Real.sin (2 * a + 2 * b) := by
      rw [show 4 * c = 2 * (2 * c) by ring, Real.sin_two_mul,
        show 2 * a + 2 * b = π / 2 - 2 * c by linarith, Real.sin_pi_div_two_sub]
    have hsin4b : Real.sin (4 * b) = 2 * Real.sin (2 * b) * Real.sin (2 * c + 2 * a) := by
      rw [show 4 * b = 2 * (2 * b) by ring, Real.sin_two_mul,
        show 2 * c + 2 * a = π / 2 - 2 * b by linarith, Real.sin_pi_div_two_sub]
    rw [hsin4c] at hlaw
    rw [hsin4b]
    have hMA_eq : dist T.incenter (T.points 0) =
        4 * T.circumradius * Real.sin (2 * b) * Real.sin (2 * c) := by
      apply mul_left_cancel₀ hsin_ab; linarith
    rw [hMA_eq, eq_div_iff hsin_ca]; ring
  have hMB_pos : 0 < dist T.incenter (T.points 1) := dist_pos.mpr (T.incenter_ne_point 1)
  have hMC_pos : 0 < dist T.incenter (T.points 2) := dist_pos.mpr (T.incenter_ne_point 2)
  have hMA_pos : 0 < dist T.incenter (T.points 0) := dist_pos.mpr (T.incenter_ne_point 0)
  have hrecip : ∀ {d r num : ℝ}, d ≠ 0 → d / r = num → 1 / r = num / d := by
    intro d r num hd h
    calc 1 / r = (d / d) / r := by rw [div_self hd]
      _ = (d / r) / d := by rw [div_div, div_div, mul_comm d r]
      _ = num / d := by rw [h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrecip hMB_pos.ne' h1, hMB, div_div_eq_mul_div, mul_comm (Real.cot _ + _)]
  · rw [hrecip hMC_pos.ne' h2, hMC, div_div_eq_mul_div, mul_comm (Real.cot _ + _)]
  · rw [hrecip hMC_pos.ne' h3, hMC, div_div_eq_mul_div, mul_comm (Real.cot _ + _)]
  · rw [hrecip hMA_pos.ne' h4, hMA, div_div_eq_mul_div, mul_comm (Real.cot _ + _)]
  · rw [hrecip hMA_pos.ne' h5, hMA, div_div_eq_mul_div, mul_comm (Real.cot _ + _)]
  · rw [hrecip hMB_pos.ne' h6, hMB, div_div_eq_mul_div, mul_comm (Real.cot _ + _)]

private lemma thm_incenter60_alg {R x y s3 u1 u2 u3 u4 u5 u6 : ℝ}
    (hpyth : x ^ 2 + y ^ 2 = 1) (hs3 : s3 ^ 2 = 3)
    (hR : R ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hyx0 : y ^ 2 - x ^ 2 ≠ 0)
    (hden : s3 * (y ^ 2 - x ^ 2) - 2 * x * y ≠ 0)
    (hyx1 : y + (2 + s3) * x ≠ 0) (hyx2 : y - s3 * x ≠ 0) (hyx3 : y - x ≠ 0) (hs3_ne : s3 ≠ 0)
    (hu1 : u1 = (y ^ 2 - x ^ 2) * ((2 + s3) + ((2 + s3) * y - x) / (y + (2 + s3) * x)) /
      (2 * R * (4 * x * y * (y ^ 2 - x ^ 2)) * ((s3 * (y ^ 2 - x ^ 2) - 2 * x * y) / 2)))
    (hu2 : u2 = (y ^ 2 - x ^ 2) * ((s3 * y + x) / (y - s3 * x) + s3) /
      (2 * R * (4 * x * y * (y ^ 2 - x ^ 2)) * (1 / 2)))
    (hu3 : u3 = (y ^ 2 - x ^ 2) * ((s3 * y + x) / (y - s3 * x) + (y + x) / (y - x)) /
      (2 * R * (4 * x * y * (y ^ 2 - x ^ 2)) * (1 / 2)))
    (hu4 : u4 = (s3 / 2) * (y / x + ((2 + s3) * y - x) / (y + (2 + s3) * x)) /
      (2 * R * (s3 / 2) * ((s3 * (y ^ 2 - x ^ 2) - 2 * x * y) / 2)))
    (hu5 : u5 = (s3 / 2) * (y / x + s3) /
      (2 * R * (s3 / 2) * ((s3 * (y ^ 2 - x ^ 2) - 2 * x * y) / 2)))
    (hu6 : u6 = (y ^ 2 - x ^ 2) * ((2 + s3) + (y + x) / (y - x)) /
      (2 * R * (4 * x * y * (y ^ 2 - x ^ 2)) * ((s3 * (y ^ 2 - x ^ 2) - 2 * x * y) / 2))) :
    u1 + u4 + u5 = u2 + u3 + u6 := by
  have hden_u1 : 4 * R * x * y * (y + (2 + s3) * x) * (s3 * (y ^ 2 - x ^ 2) - 2 * x * y) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hR) hx) hy)
      hyx1) hden
  have hden_u2 : 4 * R * x * y * (y - s3 * x) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hR) hx) hy) hyx2
  have hden_u3 : 4 * R * x * y * (y - s3 * x) * (y - x) ≠ 0 := mul_ne_zero hden_u2 hyx3
  have hden_u4 : R * x * (y + (2 + s3) * x) * (s3 * (y ^ 2 - x ^ 2) - 2 * x * y) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hR hx) hyx1) hden
  have hden_u5 : R * x * (s3 * (y ^ 2 - x ^ 2) - 2 * x * y) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hR hx) hden
  have hden_u6 : 4 * R * x * y * (y - x) * (s3 * (y ^ 2 - x ^ 2) - 2 * x * y) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hR) hx) hy)
      hyx3) hden
  have hu1' : u1 = ((2 + s3) * (y + (2 + s3) * x) + ((2 + s3) * y - x)) /
      (4 * R * x * y * (y + (2 + s3) * x) * (s3 * (y ^ 2 - x ^ 2) - 2 * x * y)) := by
    rw [hu1, div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hR)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx) hy) hyx0))
      (div_ne_zero hden (by norm_num))) hden_u1]
    have h1 : ((2 + s3) + ((2 + s3) * y - x) / (y + (2 + s3) * x)) * (y + (2 + s3) * x) =
        (2 + s3) * (y + (2 + s3) * x) + ((2 + s3) * y - x) := by
      rw [add_mul, div_mul_cancel₀ _ hyx1]
    linear_combination (4 * R * x * y * (y ^ 2 - x ^ 2) * (s3 * (y ^ 2 - x ^ 2) - 2 * x * y)) * h1
  have hu2' : u2 = ((s3 * y + x) + s3 * (y - s3 * x)) / (4 * R * x * y * (y - s3 * x)) := by
    rw [hu2, div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hR)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx) hy) hyx0)) (by norm_num)) hden_u2]
    have h1 : ((s3 * y + x) / (y - s3 * x) + s3) * (y - s3 * x) =
        (s3 * y + x) + s3 * (y - s3 * x) := by
      rw [add_mul, div_mul_cancel₀ _ hyx2]
    linear_combination (4 * R * x * y * (y ^ 2 - x ^ 2)) * h1
  have hu3' : u3 = ((s3 * y + x) * (y - x) + (y + x) * (y - s3 * x)) /
      (4 * R * x * y * (y - s3 * x) * (y - x)) := by
    rw [hu3, div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hR)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx) hy) hyx0)) (by norm_num)) hden_u3]
    have h1 : ((s3 * y + x) / (y - s3 * x) + (y + x) / (y - x)) *
        ((y - s3 * x) * (y - x)) = (s3 * y + x) * (y - x) + (y + x) * (y - s3 * x) := by
      calc _ = ((s3 * y + x) / (y - s3 * x) * (y - s3 * x)) * (y - x) +
            ((y + x) / (y - x) * (y - x)) * (y - s3 * x) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hyx2, div_mul_cancel₀ _ hyx3]
    linear_combination (4 * R * x * y * (y ^ 2 - x ^ 2)) * h1
  have hu4' : u4 = (y * (y + (2 + s3) * x) + x * ((2 + s3) * y - x)) /
      (R * x * (y + (2 + s3) * x) * (s3 * (y ^ 2 - x ^ 2) - 2 * x * y)) := by
    rw [hu4, div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hR)
      (div_ne_zero hs3_ne (by norm_num))) (div_ne_zero hden (by norm_num))) hden_u4]
    have h1 : (y / x + ((2 + s3) * y - x) / (y + (2 + s3) * x)) * (x * (y + (2 + s3) * x)) =
        y * (y + (2 + s3) * x) + x * ((2 + s3) * y - x) := by
      calc _ = (y / x * x) * (y + (2 + s3) * x) +
            (((2 + s3) * y - x) / (y + (2 + s3) * x) * (y + (2 + s3) * x)) * x := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hx, div_mul_cancel₀ _ hyx1]; ring
    linear_combination (R * (s3 / 2) * (s3 * (y ^ 2 - x ^ 2) - 2 * x * y)) * h1
  have hu5' : u5 = (y + s3 * x) / (R * x * (s3 * (y ^ 2 - x ^ 2) - 2 * x * y)) := by
    rw [hu5, div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hR)
      (div_ne_zero hs3_ne (by norm_num))) (div_ne_zero hden (by norm_num))) hden_u5]
    field_simp [hx, hs3_ne]
  have hu6' : u6 = ((2 + s3) * (y - x) + (y + x)) /
      (4 * R * x * y * (y - x) * (s3 * (y ^ 2 - x ^ 2) - 2 * x * y)) := by
    rw [hu6, div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hR)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx) hy) hyx0))
      (div_ne_zero hden (by norm_num))) hden_u6]
    field_simp [hyx0, hyx3]
  set D := 4 * R * x * y * (y + (2 + s3) * x) * (y - s3 * x) * (y - x) *
    (s3 * (y ^ 2 - x ^ 2) - 2 * x * y)
  have hD : D ≠ 0 := by
    dsimp only [D]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) hR) hx) hy) hyx1) hyx2) hyx3) hden
  apply mul_left_cancel₀ hD
  have hp1 : D * u1 = ((2 + s3) * (y + (2 + s3) * x) + ((2 + s3) * y - x)) *
      (y - s3 * x) * (y - x) := by
    rw [hu1']
    have hD1 : D = ((y - s3 * x) * (y - x)) *
        (4 * R * x * y * (y + (2 + s3) * x) * (s3 * (y ^ 2 - x ^ 2) - 2 * x * y)) := by
      dsimp only [D]; ring
    rw [hD1, mul_assoc, mul_div_cancel₀ _ hden_u1]; ring
  have hp4 : D * u4 = 4 * y * (y * (y + (2 + s3) * x) + x * ((2 + s3) * y - x)) *
      (y - s3 * x) * (y - x) := by
    rw [hu4']
    have hD4 : D = (4 * y * (y - s3 * x) * (y - x)) *
        (R * x * (y + (2 + s3) * x) * (s3 * (y ^ 2 - x ^ 2) - 2 * x * y)) := by
      dsimp only [D]; ring
    rw [hD4, mul_assoc, mul_div_cancel₀ _ hden_u4]; ring
  have hp5 : D * u5 = 4 * y * (y + s3 * x) * (y + (2 + s3) * x) *
      (y - s3 * x) * (y - x) := by
    rw [hu5']
    have hD5 : D = (4 * y * (y + (2 + s3) * x) * (y - s3 * x) * (y - x)) *
        (R * x * (s3 * (y ^ 2 - x ^ 2) - 2 * x * y)) := by
      dsimp only [D]; ring
    rw [hD5, mul_assoc, mul_div_cancel₀ _ hden_u5]; ring
  have hp2 : D * u2 = ((s3 * y + x) + s3 * (y - s3 * x)) *
      (y + (2 + s3) * x) * (y - x) * (s3 * (y ^ 2 - x ^ 2) - 2 * x * y) := by
    rw [hu2']
    have hD2 : D = ((y + (2 + s3) * x) * (y - x) * (s3 * (y ^ 2 - x ^ 2) - 2 * x * y)) *
        (4 * R * x * y * (y - s3 * x)) := by
      dsimp only [D]; ring
    rw [hD2, mul_assoc, mul_div_cancel₀ _ hden_u2]; ring
  have hp3 : D * u3 = ((s3 * y + x) * (y - x) + (y + x) * (y - s3 * x)) *
      (y + (2 + s3) * x) * (s3 * (y ^ 2 - x ^ 2) - 2 * x * y) := by
    rw [hu3']
    have hD3 : D = ((y + (2 + s3) * x) * (s3 * (y ^ 2 - x ^ 2) - 2 * x * y)) *
        (4 * R * x * y * (y - s3 * x) * (y - x)) := by
      dsimp only [D]; ring
    rw [hD3, mul_assoc, mul_div_cancel₀ _ hden_u3]; ring
  have hp6 : D * u6 = ((2 + s3) * (y - x) + (y + x)) *
      (y + (2 + s3) * x) * (y - s3 * x) := by
    rw [hu6']
    have hD6 : D = ((y + (2 + s3) * x) * (y - s3 * x)) *
        (4 * R * x * y * (y - x) * (s3 * (y ^ 2 - x ^ 2) - 2 * x * y)) := by
      dsimp only [D]; ring
    rw [hD6, mul_assoc, mul_div_cancel₀ _ hden_u6]; ring
  rw [mul_add, mul_add, mul_add, mul_add, hp1, hp4, hp5, hp2, hp3, hp6]
  have hcube3 : s3 ^ 3 = 3 * s3 := by linear_combination s3 * hs3
  have hfourth3 : s3 ^ 4 = 9 := by linear_combination (s3 ^ 2 + 3) * hs3
  ring_nf; rw [hfourth3, hcube3, hs3]; ring_nf
  linear_combination ((-1 - s3) * y ^ 3 + (9 + 3 * s3) * x * y ^ 2 +
    (-5 - 5 * s3) * x ^ 2 * y + (-3 - s3) * x ^ 3) * hpyth

/-- **Section 6**: If `M = T.incenter` and `∠ A B C = π / 3`, then
`1 / r_1 + 1 / r_4 + 1 / r_5 = 1 / r_2 + 1 / r_3 + 1 / r_6`. -/
theorem thm_incenter60 (T : Affine.Triangle ℝ P) (hM : T.incenter ∈ T.interior)
    (hB : ∠ (T.points 0) (T.points 1) (T.points 2) = π / 3) :
    1 / (subT1 T hM).inradius + 1 / (subT4 T hM).inradius + 1 / (subT5 T hM).inradius =
      1 / (subT2 T hM).inradius + 1 / (subT3 T hM).inradius + 1 / (subT6 T hM).inradius := by
  have htrigs := inv_subInradius_trig_formulas T hM
  have hbounds := incenter_quarter_angles_bounds T hM
  have hb_val : anglePBC T T.incenter / 2 = π / 12 := by rw [anglePBC_incenter_eq, hB]; ring
  generalize ∠ T.incenter (T.points 0) (T.points 1) / 2 = a at htrigs hbounds
  generalize anglePBC T T.incenter / 2 = b at htrigs hbounds hb_val
  generalize anglePCB T T.incenter / 2 = c at htrigs hbounds
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩ := htrigs
  obtain ⟨ha, hb, hc, hsum⟩ := hbounds
  have hc_val : c = π / 6 - a := by linarith
  have hang : 2 * b + 2 * c = π / 2 - 2 * a ∧ 2 * c + 2 * a = π / 3 ∧
      2 * b = π / 6 ∧ 4 * b = π / 3 ∧ 2 * c = π / 3 - 2 * a ∧ 4 * a = 2 * (2 * a) ∧
      b + c = π / 4 - a ∧ c + a = π / 6 :=
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by ring,
      by linarith, by linarith⟩
  rw [hang.1, hang.2.2.2.2.1, hb_val, hang.2.2.2.2.2.1] at hr1
  rw [hang.1, hang.2.2.2.2.1, hang.2.2.2.2.2.2.1, hb_val, hang.2.2.2.2.2.1] at hr6
  rw [hang.1, hang.2.2.1, hang.2.2.2.2.2.2.2, hc_val, hang.2.2.2.2.2.1] at hr2
  rw [hang.1, hang.2.2.1, hang.2.2.2.2.2.2.1, hc_val, hang.2.2.2.2.2.1] at hr3
  rw [hang.2.1, hang.2.2.2.1, hang.2.2.2.2.1, hb_val] at hr4
  rw [hang.2.1, hang.2.2.2.1, hang.2.2.2.2.1, hang.2.2.2.2.2.2.2] at hr5
  have hsx : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos])
  have hsy : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hcos2a_pos : 0 < Real.cos a ^ 2 - Real.sin a ^ 2 := by
    have hpos : 0 < Real.sin (π / 4 - a) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four] at hpos
    have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num); nlinarith
  obtain ⟨hsq2, _, _, hsq3, _, _, h6⟩ := sqrt_two_three_powers
  obtain ⟨hs12, hc12⟩ := sin_cos_pi_div_twelve
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hyx1 : Real.cos a + (2 + Real.sqrt 3) * Real.sin a ≠ 0 := by positivity
  have hyx2 : Real.cos a - Real.sqrt 3 * Real.sin a ≠ 0 := by
    have hpos : 0 < Real.sin (π / 6 - a) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    rw [Real.sin_sub, Real.sin_pi_div_six, Real.cos_pi_div_six] at hpos; linarith
  have hyx3 : Real.cos a - Real.sin a ≠ 0 := by
    have hpos : 0 < Real.sin (π / 4 - a) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four] at hpos
    have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num); nlinarith
  have hsin4a : Real.sin (2 * (2 * a)) =
      4 * Real.sin a * Real.cos a * (Real.cos a ^ 2 - Real.sin a ^ 2) := by
    rw [Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul]
    linear_combination 4 * Real.sin a * Real.cos a * Real.sin_sq_add_cos_sq a
  have hsin_pi3_2a : Real.sin (π / 3 - 2 * a) =
      (Real.sqrt 3 * (Real.cos a ^ 2 - Real.sin a ^ 2) - 2 * Real.sin a * Real.cos a) / 2 := by
    rw [Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three,
      Real.sin_two_mul, Real.cos_two_mul]
    linear_combination (Real.sqrt 3 / 2) * Real.sin_sq_add_cos_sq a
  have hsin_pi3_2a_ne :
      Real.sqrt 3 * (Real.cos a ^ 2 - Real.sin a ^ 2) - 2 * Real.sin a * Real.cos a ≠ 0 := by
    have hpos : 0 < Real.sin (π / 3 - 2 * a) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    rw [hsin_pi3_2a] at hpos; linarith
  have hcot_ab : Real.cot (a + π / 12) =
      ((2 + Real.sqrt 3) * Real.cos a - Real.sin a) /
        (Real.cos a + (2 + Real.sqrt 3) * Real.sin a) := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_add, Real.sin_add, hc12, hs12, h6]
    have hnum_eq : (Real.cos a * ((Real.sqrt 3 * Real.sqrt 2 + Real.sqrt 2) / 4) -
        Real.sin a * ((Real.sqrt 3 * Real.sqrt 2 - Real.sqrt 2) / 4)) /
        (Real.sin a * ((Real.sqrt 3 * Real.sqrt 2 + Real.sqrt 2) / 4) +
          Real.cos a * ((Real.sqrt 3 * Real.sqrt 2 - Real.sqrt 2) / 4)) =
        ((Real.sqrt 2 / 4 * (Real.sqrt 3 - 1)) * ((2 + Real.sqrt 3) * Real.cos a - Real.sin a)) /
          ((Real.sqrt 2 / 4 * (Real.sqrt 3 - 1)) *
            (Real.cos a + (2 + Real.sqrt 3) * Real.sin a)) := by
      congr 1 <;> (ring_nf; rw [hsq3]; ring)
    have hfac_ne : Real.sqrt 2 / 4 * (Real.sqrt 3 - 1) ≠ 0 := by
      refine mul_ne_zero (by positivity) ?_
      have : 1 < Real.sqrt 3 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    rw [hnum_eq, mul_div_mul_left _ _ hfac_ne]
  have hcot_c : Real.cot (π / 6 - a) =
      (Real.sqrt 3 * Real.cos a + Real.sin a) / (Real.cos a - Real.sqrt 3 * Real.sin a) := by
    have hs : Real.sin (π / 6 - a) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])).ne'
    rw [Real.cot_eq_cos_div_sin, Real.cos_sub, Real.sin_sub,
      Real.cos_pi_div_six, Real.sin_pi_div_six]; field_simp [hs, hyx2]
  have hcot_bc : Real.cot (π / 4 - a) = (Real.cos a + Real.sin a) / (Real.cos a - Real.sin a) := by
    have hs : Real.sin (π / 4 - a) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])).ne'
    rw [Real.cot_eq_cos_div_sin, Real.cos_sub, Real.sin_sub,
      Real.cos_pi_div_four, Real.sin_pi_div_four]; field_simp [hs, h2, hyx3]
  rw [Real.sin_pi_div_two_sub, Real.cos_two_mul', hsin4a, hsin_pi3_2a,
    exact_cot_values.2.2.1, hcot_ab] at hr1
  rw [Real.sin_pi_div_two_sub, Real.cos_two_mul', hsin4a, hsin_pi3_2a,
    exact_cot_values.2.2.1, hcot_bc] at hr6
  rw [Real.sin_pi_div_two_sub, Real.cos_two_mul', hsin4a, Real.sin_pi_div_six,
    exact_cot_values.1, hcot_c] at hr2
  rw [Real.sin_pi_div_two_sub, Real.cos_two_mul', hsin4a, Real.sin_pi_div_six,
    hcot_bc, hcot_c] at hr3
  rw [Real.sin_pi_div_three, hsin_pi3_2a, Real.cot_eq_cos_div_sin a, hcot_ab] at hr4
  rw [Real.sin_pi_div_three, hsin_pi3_2a, Real.cot_eq_cos_div_sin a,
    exact_cot_values.1] at hr5
  exact thm_incenter60_alg (Real.sin_sq_add_cos_sq a) hsq3 T.circumradius_pos.ne'
    hsx.ne' hsy.ne' hcos2a_pos.ne' hsin_pi3_2a_ne hyx1 hyx2 hyx3 h3 hr1 hr2 hr3 hr4 hr5 hr6

private lemma thm_incenter120_alg {R x y s3 u1 u2 u3 u4 u5 u6 : ℝ}
    (hpyth : x ^ 2 + y ^ 2 = 1) (hs3 : s3 ^ 2 = 3)
    (hR : R ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hyx0 : y ^ 2 - x ^ 2 ≠ 0)
    (hden : y ^ 2 - x ^ 2 - 2 * s3 * x * y ≠ 0)
    (hyx1 : y + s3 * x ≠ 0) (hyx2 : y - x ≠ 0) (hyx3 : y - (2 + s3) * x ≠ 0) (hs3_ne : s3 ≠ 0)
    (hu1 : u1 = (y ^ 2 - x ^ 2) * (s3 + (s3 * y - x) / (y + s3 * x)) /
      (2 * R * (4 * x * y * (y ^ 2 - x ^ 2)) * ((y ^ 2 - x ^ 2 - 2 * s3 * x * y) / 2)))
    (hu2 : u2 = (y ^ 2 - x ^ 2) * (((2 + s3) * y + x) / (y - (2 + s3) * x) + (2 + s3)) /
      (2 * R * (4 * x * y * (y ^ 2 - x ^ 2)) * (s3 / 2)))
    (hu3 : u3 = (y ^ 2 - x ^ 2) * (((2 + s3) * y + x) / (y - (2 + s3) * x) + (y + x) / (y - x)) /
      (2 * R * (4 * x * y * (y ^ 2 - x ^ 2)) * (s3 / 2)))
    (hu4 : u4 = (1 / 2) * (y / x + (s3 * y - x) / (y + s3 * x)) /
      (2 * R * (s3 / 2) * ((y ^ 2 - x ^ 2 - 2 * s3 * x * y) / 2)))
    (hu5 : u5 = (1 / 2) * (y / x + (2 + s3)) /
      (2 * R * (s3 / 2) * ((y ^ 2 - x ^ 2 - 2 * s3 * x * y) / 2)))
    (hu6 : u6 = (y ^ 2 - x ^ 2) * (s3 + (y + x) / (y - x)) /
      (2 * R * (4 * x * y * (y ^ 2 - x ^ 2)) * ((y ^ 2 - x ^ 2 - 2 * s3 * x * y) / 2))) :
    u4 * u5 * u6 + u1 * u2 * u6 + u1 * u2 * u5 = u2 * u5 * u6 + u1 * u5 * u6 + u1 * u2 * u3 := by
  have hyx1' : y + x * s3 ≠ 0 := by intro h; apply hyx1; linear_combination h
  have hden_u1 : 4 * R * x * y * (y + s3 * x) * (y ^ 2 - x ^ 2 - 2 * s3 * x * y) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hR) hx) hy)
      hyx1) hden
  have hden_u2 : 4 * R * s3 * x * y * (y - (2 + s3) * x) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hR) hs3_ne) hx)
      hy) hyx3
  have hden_u3 : 4 * R * s3 * x * y * (y - (2 + s3) * x) * (y - x) ≠ 0 :=
    mul_ne_zero hden_u2 hyx2
  have hden_u4 : R * s3 * x * (y + s3 * x) * (y ^ 2 - x ^ 2 - 2 * s3 * x * y) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hR hs3_ne) hx) hyx1) hden
  have hden_u5 : R * s3 * x * (y ^ 2 - x ^ 2 - 2 * s3 * x * y) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hR hs3_ne) hx) hden
  have hden_u6 : 4 * R * x * y * (y - x) * (y ^ 2 - x ^ 2 - 2 * s3 * x * y) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hR) hx) hy)
      hyx2) hden
  have hu1' : u1 = (s3 * (y + s3 * x) + (s3 * y - x)) /
      (4 * R * x * y * (y + s3 * x) * (y ^ 2 - x ^ 2 - 2 * s3 * x * y)) := by
    rw [hu1, div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hR)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx) hy) hyx0))
      (div_ne_zero hden (by norm_num))) hden_u1]
    field_simp [hyx0, hyx1, hyx1']
  have hu2' : u2 = (((2 + s3) * y + x) + (2 + s3) * (y - (2 + s3) * x)) /
      (4 * R * s3 * x * y * (y - (2 + s3) * x)) := by
    rw [hu2, div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hR)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx) hy) hyx0))
      (div_ne_zero hs3_ne (by norm_num))) hden_u2]
    have h1 : (((2 + s3) * y + x) / (y - (2 + s3) * x) + (2 + s3)) * (y - (2 + s3) * x) =
        ((2 + s3) * y + x) + (2 + s3) * (y - (2 + s3) * x) := by
      rw [add_mul, div_mul_cancel₀ _ hyx3]
    linear_combination (4 * R * s3 * x * y * (y ^ 2 - x ^ 2)) * h1
  have hu3' : u3 = (((2 + s3) * y + x) * (y - x) + (y + x) * (y - (2 + s3) * x)) /
      (4 * R * s3 * x * y * (y - (2 + s3) * x) * (y - x)) := by
    rw [hu3, div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hR)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx) hy) hyx0))
      (div_ne_zero hs3_ne (by norm_num))) hden_u3]
    have h1 : (((2 + s3) * y + x) / (y - (2 + s3) * x) + (y + x) / (y - x)) *
        ((y - (2 + s3) * x) * (y - x)) =
        ((2 + s3) * y + x) * (y - x) + (y + x) * (y - (2 + s3) * x) := by
      calc _ = (((2 + s3) * y + x) / (y - (2 + s3) * x) * (y - (2 + s3) * x)) * (y - x) +
            ((y + x) / (y - x) * (y - x)) * (y - (2 + s3) * x) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hyx3, div_mul_cancel₀ _ hyx2]
    linear_combination (4 * R * s3 * x * y * (y ^ 2 - x ^ 2)) * h1
  have hu4' : u4 = (y * (y + s3 * x) + x * (s3 * y - x)) /
      (R * s3 * x * (y + s3 * x) * (y ^ 2 - x ^ 2 - 2 * s3 * x * y)) := by
    rw [hu4, div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hR)
      (div_ne_zero hs3_ne (by norm_num))) (div_ne_zero hden (by norm_num))) hden_u4]
    have h1 : (y / x + (s3 * y - x) / (y + s3 * x)) * (x * (y + s3 * x)) =
        y * (y + s3 * x) + x * (s3 * y - x) := by
      calc _ = (y / x * x) * (y + s3 * x) +
            ((s3 * y - x) / (y + s3 * x) * (y + s3 * x)) * x := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hx, div_mul_cancel₀ _ hyx1]; ring
    linear_combination (R * (s3 / 2) * (y ^ 2 - x ^ 2 - 2 * s3 * x * y)) * h1
  have hu5' : u5 = (y + (2 + s3) * x) / (R * s3 * x * (y ^ 2 - x ^ 2 - 2 * s3 * x * y)) := by
    rw [hu5, div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hR)
      (div_ne_zero hs3_ne (by norm_num))) (div_ne_zero hden (by norm_num))) hden_u5]
    field_simp [hx, hs3_ne]
  have hu6' : u6 = (s3 * (y - x) + (y + x)) /
      (4 * R * x * y * (y - x) * (y ^ 2 - x ^ 2 - 2 * s3 * x * y)) := by
    rw [hu6, div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hR)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx) hy) hyx0))
      (div_ne_zero hden (by norm_num))) hden_u6]
    field_simp [hyx0, hyx2]
  set D := 64 * R ^ 3 * s3 ^ 2 * x ^ 3 * y ^ 3 * (y - x) * (y + s3 * x) *
    (y - (2 + s3) * x) ^ 2 * (y ^ 2 - x ^ 2 - 2 * s3 * x * y) ^ 3
  have hD : D ≠ 0 := by
    dsimp only [D]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hR))
        (pow_ne_zero 2 hs3_ne)) (pow_ne_zero 3 hx)) (pow_ne_zero 3 hy)) hyx2) hyx1)
      (pow_ne_zero 2 hyx3)) (pow_ne_zero 3 hden)
  apply mul_left_cancel₀ hD
  have hclear : ∀ (F : ℝ) {N1 D1 N2 D2 N3 D3 : ℝ}, D1 ≠ 0 → D2 ≠ 0 → D3 ≠ 0 →
      D = F * (D1 * D2 * D3) → D * ((N1 / D1) * (N2 / D2) * (N3 / D3)) = F * (N1 * N2 * N3) := by
    intro F N1 D1 N2 D2 N3 D3 hd1 hd2 hd3 hDF
    rw [hDF, div_mul_div_comm, div_mul_div_comm, mul_assoc,
      mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero hd1 hd2) hd3)]
  have hp1 : D * (u4 * u5 * u6) =
      16 * y ^ 2 * (s3 * x + 2 * x - y) ^ 2 * (s3 * x + 2 * x + y) *
        (-2 * s3 * x * y + x ^ 2 - y ^ 2) * (s3 * x - s3 * y - x - y) := by
    rw [hu4', hu5', hu6', hclear (16 * y ^ 2 * (y - (2 + s3) * x) ^ 2)
      hden_u4 hden_u5 hden_u6 (by dsimp only [D]; ring)]; ring
  have hp2 : D * (u1 * u2 * u6) =
      s3 * (s3 * x + 2 * x - y) * (s3 ^ 2 * x + 2 * s3 * y - x) *
        (2 * s3 * x * y + x ^ 2 - y ^ 2) * (s3 * x - s3 * y - x - y) *
        (s3 ^ 2 * x + 4 * s3 * x - 2 * s3 * y + 3 * x - 4 * y) := by
    rw [hu1', hu2', hu6', hclear (s3 * (y - (2 + s3) * x) * (y ^ 2 - x ^ 2 - 2 * s3 * x * y))
      hden_u1 hden_u2 hden_u6 (by dsimp only [D]; ring)]; ring
  have hp3 : D * (u1 * u2 * u5) =
      4 * y * (x - y) * (s3 * x + 2 * x - y) * (s3 * x + 2 * x + y) *
        (s3 ^ 2 * x + 2 * s3 * y - x) * (2 * s3 * x * y + x ^ 2 - y ^ 2) *
        (s3 ^ 2 * x + 4 * s3 * x - 2 * s3 * y + 3 * x - 4 * y) := by
    rw [hu1', hu2', hu5',
      hclear (4 * y * (y - x) * (y - (2 + s3) * x) * (y ^ 2 - x ^ 2 - 2 * s3 * x * y))
        hden_u1 hden_u2 hden_u5 (by dsimp only [D]; ring)]; ring
  have hp4 : D * (u2 * u5 * u6) =
      4 * y * (s3 * x + y) * (s3 * x + 2 * x - y) * (s3 * x + 2 * x + y) *
        (2 * s3 * x * y + x ^ 2 - y ^ 2) * (s3 * x - s3 * y - x - y) *
        (s3 ^ 2 * x + 4 * s3 * x - 2 * s3 * y + 3 * x - 4 * y) := by
    rw [hu2', hu5', hu6',
      hclear (4 * y * (y + s3 * x) * (y - (2 + s3) * x) * (y ^ 2 - x ^ 2 - 2 * s3 * x * y))
        hden_u2 hden_u5 hden_u6 (by dsimp only [D]; ring)]; ring
  have hp5 : D * (u1 * u5 * u6) =
      -4 * s3 * y * (s3 * x + 2 * x - y) ^ 2 * (s3 * x + 2 * x + y) *
        (s3 ^ 2 * x + 2 * s3 * y - x) * (s3 * x - s3 * y - x - y) := by
    rw [hu1', hu5', hu6', hclear (4 * s3 * y * (y - (2 + s3) * x) ^ 2)
      hden_u1 hden_u5 hden_u6 (by dsimp only [D]; ring)]; ring
  have hp6 : D * (u1 * u2 * u3) =
      (s3 ^ 2 * x + 2 * s3 * y - x) * (2 * s3 * x * y + x ^ 2 - y ^ 2) ^ 2 *
        (s3 ^ 2 * x + 4 * s3 * x - 2 * s3 * y + 3 * x - 4 * y) *
        (s3 * x ^ 2 + 2 * s3 * x * y - s3 * y ^ 2 + 3 * x ^ 2 + 2 * x * y - 3 * y ^ 2) := by
    rw [hu1', hu2', hu3', hclear ((y ^ 2 - x ^ 2 - 2 * s3 * x * y) ^ 2)
      hden_u1 hden_u2 hden_u3 (by dsimp only [D]; ring)]; ring
  rw [mul_add, mul_add, mul_add, mul_add, hp1, hp2, hp3, hp4, hp5, hp6]
  ring_nf
  rw [show s3 ^ 8 = 81 by linear_combination (s3 ^ 6 + 3 * s3 ^ 4 + 9 * s3 ^ 2 + 27) * hs3,
    show s3 ^ 7 = 27 * s3 by linear_combination (s3 ^ 5 + 3 * s3 ^ 3 + 9 * s3) * hs3,
    show s3 ^ 6 = 27 by linear_combination (s3 ^ 4 + 3 * s3 ^ 2 + 9) * hs3,
    show s3 ^ 5 = 9 * s3 by linear_combination (s3 ^ 3 + 3 * s3) * hs3,
    show s3 ^ 4 = 9 by linear_combination (s3 ^ 2 + 3) * hs3,
    show s3 ^ 3 = 3 * s3 by linear_combination s3 * hs3, hs3]
  ring_nf
  linear_combination ((-36 * s3 - 60) * x ^ 6 + (-168 * s3 - 312) * x ^ 5 * y +
    (876 * s3 + 1572) * x ^ 4 * y ^ 2 + (1200 * s3 + 2064) * x ^ 3 * y ^ 3 +
    (-1020 * s3 - 1860) * x ^ 2 * y ^ 4 + (216 * s3 + 456) * x * y ^ 5 +
    (-12 * s3 - 36) * y ^ 6) * hpyth

private lemma thm_incenter120_trig_coords (T : Affine.Triangle ℝ P) (hM : T.incenter ∈ T.interior)
    (hB : ∠ (T.points 0) (T.points 1) (T.points 2) = 2 * π / 3) :
    ∃ a : ℝ,
      let x := Real.sin a
      let y := Real.cos a
      let s3 := Real.sqrt 3
      let R := T.circumradius
      x ≠ 0 ∧ y ≠ 0 ∧ y ^ 2 - x ^ 2 ≠ 0 ∧
      y ^ 2 - x ^ 2 - 2 * s3 * x * y ≠ 0 ∧
      y + s3 * x ≠ 0 ∧ y - x ≠ 0 ∧ y - (2 + s3) * x ≠ 0 ∧
      1 / (subT1 T hM).inradius = (y ^ 2 - x ^ 2) * (s3 + (s3 * y - x) / (y + s3 * x)) /
        (2 * R * (4 * x * y * (y ^ 2 - x ^ 2)) * ((y ^ 2 - x ^ 2 - 2 * s3 * x * y) / 2)) ∧
      1 / (subT2 T hM).inradius = (y ^ 2 - x ^ 2) *
        (((2 + s3) * y + x) / (y - (2 + s3) * x) + (2 + s3)) /
        (2 * R * (4 * x * y * (y ^ 2 - x ^ 2)) * (s3 / 2)) ∧
      1 / (subT3 T hM).inradius = (y ^ 2 - x ^ 2) *
        (((2 + s3) * y + x) / (y - (2 + s3) * x) + (y + x) / (y - x)) /
        (2 * R * (4 * x * y * (y ^ 2 - x ^ 2)) * (s3 / 2)) ∧
      1 / (subT4 T hM).inradius = (1 / 2) * (y / x + (s3 * y - x) / (y + s3 * x)) /
        (2 * R * (s3 / 2) * ((y ^ 2 - x ^ 2 - 2 * s3 * x * y) / 2)) ∧
      1 / (subT5 T hM).inradius = (1 / 2) * (y / x + (2 + s3)) /
        (2 * R * (s3 / 2) * ((y ^ 2 - x ^ 2 - 2 * s3 * x * y) / 2)) ∧
      1 / (subT6 T hM).inradius = (y ^ 2 - x ^ 2) * (s3 + (y + x) / (y - x)) /
        (2 * R * (4 * x * y * (y ^ 2 - x ^ 2)) * ((y ^ 2 - x ^ 2 - 2 * s3 * x * y) / 2)) := by
  have htrigs := inv_subInradius_trig_formulas T hM
  have hbounds := incenter_quarter_angles_bounds T hM
  have hb_val : anglePBC T T.incenter / 2 = π / 6 := by rw [anglePBC_incenter_eq, hB]; ring
  generalize ∠ T.incenter (T.points 0) (T.points 1) / 2 = a at htrigs hbounds
  generalize anglePBC T T.incenter / 2 = b at htrigs hbounds hb_val
  generalize anglePCB T T.incenter / 2 = c at htrigs hbounds
  obtain ⟨hr1_eq, hr2_eq, hr3_eq, hr4_eq, hr5_eq, hr6_eq⟩ := htrigs
  obtain ⟨ha, hb, hc, hsum⟩ := hbounds
  refine ⟨a, ?_⟩
  dsimp only
  have hsx : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos])
  have hsy : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hcos2a_pos : 0 < Real.cos a ^ 2 - Real.sin a ^ 2 := by
    have hpos : 0 < Real.sin (π / 4 - a) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four] at hpos
    have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num); nlinarith
  have hsin4a : Real.sin (2 * (2 * a)) =
      4 * Real.sin a * Real.cos a * (Real.cos a ^ 2 - Real.sin a ^ 2) := by
    rw [Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul]
    linear_combination 4 * Real.sin a * Real.cos a * Real.sin_sq_add_cos_sq a
  have hsin_pi6_2a : Real.sin (π / 6 - 2 * a) =
      (Real.cos a ^ 2 - Real.sin a ^ 2 - 2 * Real.sqrt 3 * Real.sin a * Real.cos a) / 2 := by
    rw [Real.sin_sub, Real.sin_pi_div_six, Real.cos_pi_div_six, Real.sin_two_mul, Real.cos_two_mul]
    linear_combination (1 / 2) * Real.sin_sq_add_cos_sq a
  have hden : Real.cos a ^ 2 - Real.sin a ^ 2 - 2 * Real.sqrt 3 * Real.sin a * Real.cos a ≠ 0 := by
    have hpos : 0 < Real.sin (π / 6 - 2 * a) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    rw [hsin_pi6_2a] at hpos; linarith
  have hsin_2pi3 : Real.sin (2 * π / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  obtain ⟨hsq2, _, _, hsq3, _, _, h6⟩ := sqrt_two_three_powers
  obtain ⟨hs12, hc12⟩ := sin_cos_pi_div_twelve
  have hyx1 : Real.cos a + Real.sqrt 3 * Real.sin a ≠ 0 := by positivity
  have hyx2 : Real.cos a - Real.sin a ≠ 0 := by
    have hpos : 0 < Real.sin (π / 4 - a) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four] at hpos
    have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num); nlinarith
  have hyx3 : Real.cos a - (2 + Real.sqrt 3) * Real.sin a ≠ 0 := by
    have hs : 0 < Real.sin (π / 12 - a) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    rw [Real.sin_sub, hs12, hc12, h6] at hs
    have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hmul : 0 < Real.sqrt 2 * (Real.sqrt 3 + 1) *
        ((Real.sqrt 3 * Real.sqrt 2 - Real.sqrt 2) / 4 * Real.cos a -
          (Real.sqrt 3 * Real.sqrt 2 + Real.sqrt 2) / 4 * Real.sin a) :=
      mul_pos (mul_pos h2 (by positivity)) hs
    have hmul_eq : Real.sqrt 2 * (Real.sqrt 3 + 1) *
        ((Real.sqrt 3 * Real.sqrt 2 - Real.sqrt 2) / 4 * Real.cos a -
          (Real.sqrt 3 * Real.sqrt 2 + Real.sqrt 2) / 4 * Real.sin a) =
        Real.cos a - (2 + Real.sqrt 3) * Real.sin a := by
      ring_nf; rw [hsq2, hsq3]; ring
    rw [hmul_eq] at hmul; exact hmul.ne'
  have hcot_ab : Real.cot (a + π / 6) =
      (Real.sqrt 3 * Real.cos a - Real.sin a) / (Real.cos a + Real.sqrt 3 * Real.sin a) := by
    have hs : Real.sin (a + π / 6) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])).ne'
    rw [Real.cot_eq_cos_div_sin, Real.cos_add, Real.sin_add,
      Real.cos_pi_div_six, Real.sin_pi_div_six]; field_simp [hs]; ring
  have hcot_bc : Real.cot (π / 4 - a) = (Real.cos a + Real.sin a) / (Real.cos a - Real.sin a) := by
    have hs : Real.sin (π / 4 - a) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])).ne'
    rw [Real.cot_eq_cos_div_sin, Real.cos_sub, Real.sin_sub,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hs, h2]
  have hcot_c : Real.cot (π / 12 - a) =
      ((2 + Real.sqrt 3) * Real.cos a + Real.sin a) /
        (Real.cos a - (2 + Real.sqrt 3) * Real.sin a) := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_sub, Real.sin_sub, hc12, hs12, h6]
    have hnum_eq : ((Real.sqrt 3 * Real.sqrt 2 + Real.sqrt 2) / 4 * Real.cos a +
        (Real.sqrt 3 * Real.sqrt 2 - Real.sqrt 2) / 4 * Real.sin a) /
        ((Real.sqrt 3 * Real.sqrt 2 - Real.sqrt 2) / 4 * Real.cos a -
          (Real.sqrt 3 * Real.sqrt 2 + Real.sqrt 2) / 4 * Real.sin a) =
        ((Real.sqrt 2 / 4 * (Real.sqrt 3 - 1)) * ((2 + Real.sqrt 3) * Real.cos a + Real.sin a)) /
          ((Real.sqrt 2 / 4 * (Real.sqrt 3 - 1)) *
            (Real.cos a - (2 + Real.sqrt 3) * Real.sin a)) := by
      congr 1 <;> (ring_nf; rw [hsq3]; ring)
    have hfac_ne : Real.sqrt 2 / 4 * (Real.sqrt 3 - 1) ≠ 0 := by
      refine mul_ne_zero (by positivity) ?_
      have : 1 < Real.sqrt 3 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    rw [hnum_eq, mul_div_mul_left _ _ hfac_ne]
  have hsub : 2 * b + 2 * c = π / 2 - 2 * a ∧ 2 * c + 2 * a = π / 6 ∧
      c = π / 12 - a ∧ 2 * (π / 6) = π / 3 ∧ 4 * (π / 6) = 2 * π / 3 ∧
      2 * (π / 12 - a) = π / 6 - 2 * a ∧ 4 * a = 2 * (2 * a) ∧
      π / 6 + (π / 12 - a) = π / 4 - a ∧ π / 12 - a + a = π / 12 :=
    ⟨by linarith, by linarith, by linarith, by ring, by ring, by ring, by ring,
      by linarith, by linarith⟩
  rw [hsub.1, hsub.2.2.1, hb_val, hsub.2.2.2.2.2.1, hsub.2.2.2.2.2.2.1,
    Real.sin_pi_div_two_sub, Real.cos_two_mul', hsin4a, hsin_pi6_2a,
    exact_cot_values.1, hcot_ab] at hr1_eq
  rw [hsub.1, hsub.2.2.1, hb_val, hsub.2.2.2.2.2.1, hsub.2.2.2.2.2.2.1,
    hsub.2.2.2.2.2.2.2.1, Real.sin_pi_div_two_sub, Real.cos_two_mul', hsin4a, hsin_pi6_2a,
    exact_cot_values.1, hcot_bc] at hr6_eq
  rw [hsub.1, hsub.2.2.1, hb_val, hsub.2.2.2.1, hsub.2.2.2.2.2.2.1,
    hsub.2.2.2.2.2.2.2.2, Real.sin_pi_div_two_sub, Real.cos_two_mul', hsin4a,
    Real.sin_pi_div_three, exact_cot_values.2.2.1, hcot_c] at hr2_eq
  rw [hsub.1, hsub.2.2.1, hb_val, hsub.2.2.2.1, hsub.2.2.2.2.2.2.1,
    hsub.2.2.2.2.2.2.2.1, Real.sin_pi_div_two_sub, Real.cos_two_mul', hsin4a,
    Real.sin_pi_div_three, hcot_bc, hcot_c] at hr3_eq
  rw [hsub.2.1, hsub.2.2.1, hb_val, hsub.2.2.2.2.1, hsub.2.2.2.2.2.1,
    Real.sin_pi_div_six, hsin_2pi3, hsin_pi6_2a, Real.cot_eq_cos_div_sin a, hcot_ab] at hr4_eq
  rw [hsub.2.1, hsub.2.2.1, hb_val, hsub.2.2.2.2.1, hsub.2.2.2.2.2.1,
    hsub.2.2.2.2.2.2.2.2, Real.sin_pi_div_six, hsin_2pi3, hsin_pi6_2a,
    exact_cot_values.2.2.1, Real.cot_eq_cos_div_sin a] at hr5_eq
  exact ⟨hsx.ne', hsy.ne', hcos2a_pos.ne', hden, hyx1, hyx2, hyx3,
    hr1_eq, hr2_eq, hr3_eq, hr4_eq, hr5_eq, hr6_eq⟩

/-- **Section 6**: If `M = T.incenter` and `∠ A B C = 2 * π / 3`, then
`r_1 * r_2 * r_3 + r_3 * r_4 * r_5 + r_3 * r_4 * r_6 =`
`r_1 * r_3 * r_4 + r_2 * r_3 * r_4 + r_4 * r_5 * r_6`. -/
theorem thm_incenter120 (T : Affine.Triangle ℝ P) (hM : T.incenter ∈ T.interior)
    (hB : ∠ (T.points 0) (T.points 1) (T.points 2) = 2 * π / 3) :
    (subT1 T hM).inradius * (subT2 T hM).inradius * (subT3 T hM).inradius +
        (subT3 T hM).inradius * (subT4 T hM).inradius * (subT5 T hM).inradius +
        (subT3 T hM).inradius * (subT4 T hM).inradius * (subT6 T hM).inradius =
      (subT1 T hM).inradius * (subT3 T hM).inradius * (subT4 T hM).inradius +
        (subT2 T hM).inradius * (subT3 T hM).inradius * (subT4 T hM).inradius +
        (subT4 T hM).inradius * (subT5 T hM).inradius * (subT6 T hM).inradius := by
  have hr1 : (subT1 T hM).inradius ≠ 0 := (subT1 T hM).inradius_pos.ne'
  have hr2 : (subT2 T hM).inradius ≠ 0 := (subT2 T hM).inradius_pos.ne'
  have hr3 : (subT3 T hM).inradius ≠ 0 := (subT3 T hM).inradius_pos.ne'
  have hr4 : (subT4 T hM).inradius ≠ 0 := (subT4 T hM).inradius_pos.ne'
  have hr5 : (subT5 T hM).inradius ≠ 0 := (subT5 T hM).inradius_pos.ne'
  have hr6 : (subT6 T hM).inradius ≠ 0 := (subT6 T hM).inradius_pos.ne'
  suffices hinv :
      (1 / (subT4 T hM).inradius) * (1 / (subT5 T hM).inradius) * (1 / (subT6 T hM).inradius) +
        (1 / (subT1 T hM).inradius) * (1 / (subT2 T hM).inradius) * (1 / (subT6 T hM).inradius) +
        (1 / (subT1 T hM).inradius) * (1 / (subT2 T hM).inradius) * (1 / (subT5 T hM).inradius) =
      (1 / (subT2 T hM).inradius) * (1 / (subT5 T hM).inradius) * (1 / (subT6 T hM).inradius) +
        (1 / (subT1 T hM).inradius) * (1 / (subT5 T hM).inradius) * (1 / (subT6 T hM).inradius) +
        (1 / (subT1 T hM).inradius) * (1 / (subT2 T hM).inradius) * (1 / (subT3 T hM).inradius) by
    field_simp [hr1, hr2, hr3, hr4, hr5, hr6] at hinv; linarith
  obtain ⟨a, hsx, hsy, hcos2a, hden, hyx1, hyx2, hyx3, hr1_eq, hr2_eq, hr3_eq,
    hr4_eq, hr5_eq, hr6_eq⟩ := thm_incenter120_trig_coords T hM hB
  exact thm_incenter120_alg (Real.sin_sq_add_cos_sq a) (Real.sq_sqrt (by norm_num))
    T.circumradius_pos.ne' hsx hsy hcos2a hden hyx1 hyx2 hyx3
    (Real.sqrt_pos.mpr (by norm_num)).ne' hr1_eq hr2_eq hr3_eq hr4_eq hr5_eq hr6_eq

/-- **Section 6 (, divided form)**: If `M = T.incenter` and
`∠ A B C = 2 * π / 3`, then `r_1 + r_2 + r_5 * r_6 / r_3 = r_5 + r_6 + r_1 * r_2 / r_4`. -/
theorem thm_incenter120_div (T : Affine.Triangle ℝ P) (hM : T.incenter ∈ T.interior)
    (hB : ∠ (T.points 0) (T.points 1) (T.points 2) = 2 * π / 3) :
    (subT1 T hM).inradius + (subT2 T hM).inradius +
        (subT5 T hM).inradius * (subT6 T hM).inradius / (subT3 T hM).inradius =
      (subT5 T hM).inradius + (subT6 T hM).inradius +
        (subT1 T hM).inradius * (subT2 T hM).inradius / (subT4 T hM).inradius := by
  have hmain := thm_incenter120 T hM hB
  have hr3 : (subT3 T hM).inradius ≠ 0 := (subT3 T hM).inradius_pos.ne'
  have hr4 : (subT4 T hM).inradius ≠ 0 := (subT4 T hM).inradius_pos.ne'
  field_simp [hr3, hr4]; linarith

private lemma thirty_sixty_ninety_ratios_and_inradii (T : Affine.Triangle ℝ P)
    (hM : T.incenter ∈ T.interior)
    (hB : ∠ (T.points 0) (T.points 1) (T.points 2) = π / 6)
    (hC : ∠ (T.points 1) (T.points 2) (T.points 0) = π / 3) :
    ((2 * T.circumradius) / (subT1 T hM).inradius =
        2 + 2 * Real.sqrt 2 + 2 * Real.sqrt 3 + 2 * Real.sqrt 6 ∧
      (2 * T.circumradius) / (subT2 T hM).inradius = 4 + 2 * Real.sqrt 2 + 4 * Real.sqrt 3 ∧
      (2 * T.circumradius) / (subT3 T hM).inradius =
        6 + Real.sqrt 2 + 4 * Real.sqrt 3 + Real.sqrt 6 ∧
      (2 * T.circumradius) / (subT4 T hM).inradius =
        2 + 4 * Real.sqrt 2 + 2 * Real.sqrt 3 + 2 * Real.sqrt 6 ∧
      (2 * T.circumradius) / (subT5 T hM).inradius = 6 + 2 * Real.sqrt 3 + 2 * Real.sqrt 6 ∧
      (2 * T.circumradius) / (subT6 T hM).inradius =
        4 + 3 * Real.sqrt 2 + 2 * Real.sqrt 3 + Real.sqrt 6) ∧
    ((subT1 T hM).inradius = (2 * T.circumradius) * ((Real.sqrt 2 - 1) * (Real.sqrt 3 - 1) / 4) ∧
      (subT2 T hM).inradius =
        (2 * T.circumradius) * ((-10 - 7 * Real.sqrt 2 + 6 * Real.sqrt 3 + 4 * Real.sqrt 6) / 4) ∧
      (subT3 T hM).inradius =
        (2 * T.circumradius) * ((9 - 7 * Real.sqrt 2 - 5 * Real.sqrt 3 + 4 * Real.sqrt 6) / 4) ∧
      (subT4 T hM).inradius =
        (2 * T.circumradius) * ((-4 - Real.sqrt 2 + 2 * Real.sqrt 3 + Real.sqrt 6) / 8) ∧
      (subT5 T hM).inradius =
        (2 * T.circumradius) * ((-3 * Real.sqrt 2 + 2 * Real.sqrt 3 + Real.sqrt 6) / 24) ∧
      (subT6 T hM).inradius = (2 * T.circumradius) * ((1 + Real.sqrt 3 - Real.sqrt 6) / 4)) := by
  obtain ⟨hr1_eq, hr2_eq, hr3_eq, hr4_eq, hr5_eq, hr6_eq⟩ := inv_subInradius_trig_formulas T hM
  obtain ⟨_, _, _, hsum⟩ := incenter_quarter_angles_bounds T hM
  set a := ∠ T.incenter (T.points 0) (T.points 1) / 2
  set b := anglePBC T T.incenter / 2
  set c := anglePCB T T.incenter / 2
  have hb_val : b = π / 24 := by dsimp only [b]; rw [anglePBC_incenter_eq, hB]; ring
  have hc_val : c = π / 12 := by dsimp only [c]; rw [anglePCB_incenter_eq, hC]; ring
  have ha_val : a = π / 8 := by linarith
  obtain ⟨hs12, hc12⟩ := sin_cos_pi_div_twelve
  obtain ⟨hcot6, hcot8, hcot12, hcot24, hcot524⟩ := exact_cot_values
  have hsin_5pi12 : Real.sin (5 * π / 12) = (Real.sqrt 6 + Real.sqrt 2) / 4 := by
    rw [show 5 * π / 12 = π / 2 - π / 12 by ring, Real.sin_pi_div_two_sub, hc12]
  have hang : 2 * (π / 24) = π / 12 ∧ 2 * (π / 12) = π / 6 ∧ π / 12 + π / 6 = π / 4 ∧
      π / 6 + 2 * (π / 8) = 5 * π / 12 ∧ 4 * (π / 8) = π / 2 ∧ 4 * (π / 24) = π / 6 ∧
      π / 8 + π / 24 = π / 6 ∧ π / 24 + π / 12 = π / 8 ∧ π / 12 + π / 8 = 5 * π / 24 :=
    ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
  simp only [ha_val, hb_val, hc_val, hang, Real.sin_pi_div_two, Real.sin_pi_div_four,
    Real.sin_pi_div_six, hs12, hsin_5pi12, hcot8, hcot12, hcot24, hcot524, hcot6]
    at hr1_eq hr2_eq hr3_eq hr4_eq hr5_eq hr6_eq
  obtain ⟨hsq2, _, _, hsq3, _, _, h6⟩ := sqrt_two_three_powers
  have hR : T.circumradius ≠ 0 := T.circumradius_pos.ne'
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsub3 : Real.sqrt 3 - 1 ≠ 0 := by
    have : 1 < Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hd : (2 * T.circumradius) / (subT1 T hM).inradius =
        2 + 2 * Real.sqrt 2 + 2 * Real.sqrt 3 + 2 * Real.sqrt 6 ∧
      (2 * T.circumradius) / (subT2 T hM).inradius = 4 + 2 * Real.sqrt 2 + 4 * Real.sqrt 3 ∧
      (2 * T.circumradius) / (subT3 T hM).inradius =
        6 + Real.sqrt 2 + 4 * Real.sqrt 3 + Real.sqrt 6 ∧
      (2 * T.circumradius) / (subT4 T hM).inradius =
        2 + 4 * Real.sqrt 2 + 2 * Real.sqrt 3 + 2 * Real.sqrt 6 ∧
      (2 * T.circumradius) / (subT5 T hM).inradius = 6 + 2 * Real.sqrt 3 + 2 * Real.sqrt 6 ∧
      (2 * T.circumradius) / (subT6 T hM).inradius =
        4 + 3 * Real.sqrt 2 + 2 * Real.sqrt 3 + Real.sqrt 6 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [div_eq_mul_one_div, hr1_eq, h6]; field_simp [hR, h2]; ring_nf; simp only [hsq2]; ring
    · rw [div_eq_mul_one_div, hr2_eq, h6]; field_simp [hR, h2, hsub3]; ring_nf
      simp only [hsq3]; ring
    · rw [div_eq_mul_one_div, hr3_eq, h6]; field_simp [hR, h2, hsub3]; ring_nf
      simp only [hsq3]; ring
    · rw [div_eq_mul_one_div, hr4_eq, h6]; field_simp [hR, h2, hsub3]; ring_nf
      simp only [hsq2, hsq3]; ring
    · rw [div_eq_mul_one_div, hr5_eq, h6]; field_simp [hR, h2, hsub3]; ring_nf
      simp only [hsq2, hsq3]; ring
    · rw [div_eq_mul_one_div, hr6_eq, h6]; field_simp [hR, h2]; ring_nf; simp only [hsq2]; ring
  rcases hd with ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩
  have inv_to_eq : ∀ {r d c : ℝ}, r ≠ 0 → (2 * T.circumradius) / r = d →
      c * d = 1 → r = (2 * T.circumradius) * c := fun {r _ _} hr hdiv hcd ↦ by
    rw [(div_eq_iff hr).mp hdiv]; linear_combination -r * hcd
  refine ⟨⟨hd1, hd2, hd3, hd4, hd5, hd6⟩, ?_⟩
  refine ⟨inv_to_eq (subT1 T hM).inradius_pos.ne' hd1 ?_,
    inv_to_eq (subT2 T hM).inradius_pos.ne' hd2 ?_,
    inv_to_eq (subT3 T hM).inradius_pos.ne' hd3 ?_,
    inv_to_eq (subT4 T hM).inradius_pos.ne' hd4 ?_,
    inv_to_eq (subT5 T hM).inradius_pos.ne' hd5 ?_,
    inv_to_eq (subT6 T hM).inradius_pos.ne' hd6 ?_⟩ <;>
    (rw [h6]; ring_nf; simp only [hsq2, hsq3]; ring)

/-- **Section 6 (, `r_1`)**: In a `30°–60°–90°` triangle (`∠ B = π / 6`,
`∠ C = π / 3`), `r_1 = (2 * R) * ((√2 - 1) * (√3 - 1) / 4)`. -/
theorem subInradius1_thirty_sixty_ninety (T : Affine.Triangle ℝ P)
    (hM : T.incenter ∈ T.interior) (hB : ∠ (T.points 0) (T.points 1) (T.points 2) = π / 6)
    (hC : ∠ (T.points 1) (T.points 2) (T.points 0) = π / 3) :
    (subT1 T hM).inradius = (2 * T.circumradius) * ((Real.sqrt 2 - 1) * (Real.sqrt 3 - 1) / 4) :=
  (thirty_sixty_ninety_ratios_and_inradii T hM hB hC).2.1

/-- **Section 6 (, `r_2`)**: In a `30°–60°–90°` triangle (`∠ B = π / 6`,
`∠ C = π / 3`), `r_2 = (2 * R) * ((-10 - 7 * √2 + 6 * √3 + 4 * √6) / 4)`. -/
theorem subInradius2_thirty_sixty_ninety (T : Affine.Triangle ℝ P)
    (hM : T.incenter ∈ T.interior) (hB : ∠ (T.points 0) (T.points 1) (T.points 2) = π / 6)
    (hC : ∠ (T.points 1) (T.points 2) (T.points 0) = π / 3) :
    (subT2 T hM).inradius =
      (2 * T.circumradius) * ((-10 - 7 * Real.sqrt 2 + 6 * Real.sqrt 3 + 4 * Real.sqrt 6) / 4) :=
  (thirty_sixty_ninety_ratios_and_inradii T hM hB hC).2.2.1

/-- **Section 6 (, `r_3`)**: In a `30°–60°–90°` triangle (`∠ B = π / 6`,
`∠ C = π / 3`), `r_3 = (2 * R) * ((9 - 7 * √2 - 5 * √3 + 4 * √6) / 4)`. -/
theorem subInradius3_thirty_sixty_ninety (T : Affine.Triangle ℝ P)
    (hM : T.incenter ∈ T.interior) (hB : ∠ (T.points 0) (T.points 1) (T.points 2) = π / 6)
    (hC : ∠ (T.points 1) (T.points 2) (T.points 0) = π / 3) :
    (subT3 T hM).inradius =
      (2 * T.circumradius) * ((9 - 7 * Real.sqrt 2 - 5 * Real.sqrt 3 + 4 * Real.sqrt 6) / 4) :=
  (thirty_sixty_ninety_ratios_and_inradii T hM hB hC).2.2.2.1

/-- **Section 6 (, `r_4`)**: In a `30°–60°–90°` triangle (`∠ B = π / 6`,
`∠ C = π / 3`), `r_4 = (2 * R) * ((-4 - √2 + 2 * √3 + √6) / 8)`. -/
theorem subInradius4_thirty_sixty_ninety (T : Affine.Triangle ℝ P)
    (hM : T.incenter ∈ T.interior) (hB : ∠ (T.points 0) (T.points 1) (T.points 2) = π / 6)
    (hC : ∠ (T.points 1) (T.points 2) (T.points 0) = π / 3) :
    (subT4 T hM).inradius =
      (2 * T.circumradius) * ((-4 - Real.sqrt 2 + 2 * Real.sqrt 3 + Real.sqrt 6) / 8) :=
  (thirty_sixty_ninety_ratios_and_inradii T hM hB hC).2.2.2.2.1

/-- **Section 6 (, `r_5`)**: In a `30°–60°–90°` triangle (`∠ B = π / 6`,
`∠ C = π / 3`), `r_5 = (2 * R) * ((-3 * √2 + 2 * √3 + √6) / 24)`. -/
theorem subInradius5_thirty_sixty_ninety (T : Affine.Triangle ℝ P)
    (hM : T.incenter ∈ T.interior) (hB : ∠ (T.points 0) (T.points 1) (T.points 2) = π / 6)
    (hC : ∠ (T.points 1) (T.points 2) (T.points 0) = π / 3) :
    (subT5 T hM).inradius =
      (2 * T.circumradius) * ((-3 * Real.sqrt 2 + 2 * Real.sqrt 3 + Real.sqrt 6) / 24) :=
  (thirty_sixty_ninety_ratios_and_inradii T hM hB hC).2.2.2.2.2.1

/-- **Section 6 (, `r_6`)**: In a `30°–60°–90°` triangle (`∠ B = π / 6`,
`∠ C = π / 3`), `r_6 = (2 * R) * ((1 + √3 - √6) / 4)`. -/
theorem subInradius6_thirty_sixty_ninety (T : Affine.Triangle ℝ P)
    (hM : T.incenter ∈ T.interior) (hB : ∠ (T.points 0) (T.points 1) (T.points 2) = π / 6)
    (hC : ∠ (T.points 1) (T.points 2) (T.points 0) = π / 3) :
    (subT6 T hM).inradius = (2 * T.circumradius) * ((1 + Real.sqrt 3 - Real.sqrt 6) / 4) :=
  (thirty_sixty_ninety_ratios_and_inradii T hM hB hC).2.2.2.2.2.2

private lemma scaled_pow_div_eq (k : ℕ) (D a r : ℝ) : D ^ k * (a / r ^ k) = a * (D / r) ^ k := by
  rw [div_pow]; ring

/-- **Section 6 (, quartic identity)**:
`2 / r_1 ^ 4 + 8 / r_3 ^ 4 + 6 / r_4 ^ 4 + 5 / r_5 ^ 4 = 14 / r_2 ^ 4 + 20 / r_6 ^ 4`. -/
theorem thm_incenter306090_quartic (T : Affine.Triangle ℝ P) (hM : T.incenter ∈ T.interior)
    (hB : ∠ (T.points 0) (T.points 1) (T.points 2) = π / 6)
    (hC : ∠ (T.points 1) (T.points 2) (T.points 0) = π / 3) :
    2 / (subT1 T hM).inradius ^ 4 + 8 / (subT3 T hM).inradius ^ 4 +
        6 / (subT4 T hM).inradius ^ 4 + 5 / (subT5 T hM).inradius ^ 4 =
      14 / (subT2 T hM).inradius ^ 4 + 20 / (subT6 T hM).inradius ^ 4 := by
  obtain ⟨⟨hd1, hd2, hd3, hd4, hd5, hd6⟩, _⟩ := thirty_sixty_ninety_ratios_and_inradii T hM hB hC
  obtain ⟨hsq2, hcube2, hfourth2, hsq3, hcube3, hfourth3, h6⟩ := sqrt_two_three_powers
  apply mul_left_cancel₀ (pow_ne_zero 4 (mul_ne_zero two_ne_zero T.circumradius_pos.ne'))
  simp only [mul_add, scaled_pow_div_eq 4, hd1, hd2, hd3, hd4, hd5, hd6, h6]
  ring_nf; rw [hfourth2, hcube2, hsq2, hfourth3, hcube3, hsq3]; ring

/-- **Section 6 (, quadratic identity)**:
`3 / r_1 ^ 2 + 3 / r_2 ^ 2 + 3 / r_4 ^ 2 = 3 / r_3 ^ 2 + 2 / r_5 ^ 2 + 3 / r_6 ^ 2`. -/
theorem thm_incenter306090_quad (T : Affine.Triangle ℝ P) (hM : T.incenter ∈ T.interior)
    (hB : ∠ (T.points 0) (T.points 1) (T.points 2) = π / 6)
    (hC : ∠ (T.points 1) (T.points 2) (T.points 0) = π / 3) :
    3 / (subT1 T hM).inradius ^ 2 + 3 / (subT2 T hM).inradius ^ 2 +
        3 / (subT4 T hM).inradius ^ 2 =
      3 / (subT3 T hM).inradius ^ 2 + 2 / (subT5 T hM).inradius ^ 2 +
        3 / (subT6 T hM).inradius ^ 2 := by
  obtain ⟨⟨hd1, hd2, hd3, hd4, hd5, hd6⟩, _⟩ := thirty_sixty_ninety_ratios_and_inradii T hM hB hC
  obtain ⟨hsq2, _, _, hsq3, _, _, h6⟩ := sqrt_two_three_powers
  apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero two_ne_zero T.circumradius_pos.ne'))
  simp only [mul_add, scaled_pow_div_eq 2, hd1, hd2, hd3, hd4, hd5, hd6, h6]
  ring_nf; rw [hsq2, hsq3]; ring

/-- **Section 6 (, reciprocal identity)**:
`2 / r_1 + 2 / r_2 + 1 / r_5 + 1 / r_6 = 3 / r_3 + 2 / r_4`. -/
theorem thm_incenter306090_recip (T : Affine.Triangle ℝ P) (hM : T.incenter ∈ T.interior)
    (hB : ∠ (T.points 0) (T.points 1) (T.points 2) = π / 6)
    (hC : ∠ (T.points 1) (T.points 2) (T.points 0) = π / 3) :
    2 / (subT1 T hM).inradius + 2 / (subT2 T hM).inradius +
        1 / (subT5 T hM).inradius + 1 / (subT6 T hM).inradius =
      3 / (subT3 T hM).inradius + 2 / (subT4 T hM).inradius := by
  obtain ⟨⟨hd1, hd2, hd3, hd4, hd5, hd6⟩, _⟩ := thirty_sixty_ninety_ratios_and_inradii T hM hB hC
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero T.circumradius_pos.ne')
  have hrew : ∀ a r : ℝ, (2 * T.circumradius) * (a / r) = a * ((2 * T.circumradius) / r) :=
    fun _ _ ↦ by ring
  simp only [mul_add, hrew, hd1, hd2, hd3, hd4, hd5, hd6]; ring

/-- **Section 6 (, linear identity)**:
`3 * r_1 + 5 * r_3 + 55 * r_4 + 22 * r_6 = 4 * r_2 + 75 * r_5`. -/
theorem thm_incenter306090_linear (T : Affine.Triangle ℝ P) (hM : T.incenter ∈ T.interior)
    (hB : ∠ (T.points 0) (T.points 1) (T.points 2) = π / 6)
    (hC : ∠ (T.points 1) (T.points 2) (T.points 0) = π / 3) :
    3 * (subT1 T hM).inradius + 5 * (subT3 T hM).inradius +
        55 * (subT4 T hM).inradius + 22 * (subT6 T hM).inradius =
      4 * (subT2 T hM).inradius + 75 * (subT5 T hM).inradius := by
  obtain ⟨_, ⟨h1, h2, h3, h4, h5, h6⟩⟩ := thirty_sixty_ninety_ratios_and_inradii T hM hB hC
  rw [h1, h2, h3, h4, h5, h6, sqrt_two_three_powers.2.2.2.2.2.2]; ring

/-- **Section 6 (, bilinear identity)**:
`2 * r_1 * r_3 + 3 * r_2 * r_4 + 9 * r_5 * r_1 + 9 * r_6 * r_2 = 27 * r_3 * r_5 + r_4 * r_6`. -/
theorem thm_incenter306090_bilinear (T : Affine.Triangle ℝ P) (hM : T.incenter ∈ T.interior)
    (hB : ∠ (T.points 0) (T.points 1) (T.points 2) = π / 6)
    (hC : ∠ (T.points 1) (T.points 2) (T.points 0) = π / 3) :
    2 * (subT1 T hM).inradius * (subT3 T hM).inradius +
        3 * (subT2 T hM).inradius * (subT4 T hM).inradius +
        9 * (subT5 T hM).inradius * (subT1 T hM).inradius +
        9 * (subT6 T hM).inradius * (subT2 T hM).inradius =
      27 * (subT3 T hM).inradius * (subT5 T hM).inradius +
        (subT4 T hM).inradius * (subT6 T hM).inradius := by
  obtain ⟨_, ⟨h1, h2, h3, h4, h5, h6⟩⟩ := thirty_sixty_ninety_ratios_and_inradii T hM hB hC
  obtain ⟨hsq2, _, _, hsq3, _, _, hsqrt6⟩ := sqrt_two_three_powers
  rw [h1, h2, h3, h4, h5, h6, hsqrt6]; ring_nf; rw [hsq2, hsq3]; ring

/-- **Section 6**: In a `30°–60°–90°` triangle (`∠ B = π / 6`,
`∠ C = π / 3`), all five polynomial and reciprocal identities between `r_1, ..., r_6` hold
simultaneously. -/
theorem thm_incenter306090 (T : Affine.Triangle ℝ P) (hM : T.incenter ∈ T.interior)
    (hB : ∠ (T.points 0) (T.points 1) (T.points 2) = π / 6)
    (hC : ∠ (T.points 1) (T.points 2) (T.points 0) = π / 3) :
    (2 / (subT1 T hM).inradius ^ 4 + 8 / (subT3 T hM).inradius ^ 4 +
        6 / (subT4 T hM).inradius ^ 4 + 5 / (subT5 T hM).inradius ^ 4 =
      14 / (subT2 T hM).inradius ^ 4 + 20 / (subT6 T hM).inradius ^ 4) ∧
    (3 / (subT1 T hM).inradius ^ 2 + 3 / (subT2 T hM).inradius ^ 2 +
        3 / (subT4 T hM).inradius ^ 2 =
      3 / (subT3 T hM).inradius ^ 2 + 2 / (subT5 T hM).inradius ^ 2 +
        3 / (subT6 T hM).inradius ^ 2) ∧
    (2 / (subT1 T hM).inradius + 2 / (subT2 T hM).inradius +
        1 / (subT5 T hM).inradius + 1 / (subT6 T hM).inradius =
      3 / (subT3 T hM).inradius + 2 / (subT4 T hM).inradius) ∧
    (3 * (subT1 T hM).inradius + 5 * (subT3 T hM).inradius +
        55 * (subT4 T hM).inradius + 22 * (subT6 T hM).inradius =
      4 * (subT2 T hM).inradius + 75 * (subT5 T hM).inradius) ∧
    (2 * (subT1 T hM).inradius * (subT3 T hM).inradius +
        3 * (subT2 T hM).inradius * (subT4 T hM).inradius +
        9 * (subT5 T hM).inradius * (subT1 T hM).inradius +
        9 * (subT6 T hM).inradius * (subT2 T hM).inradius =
      27 * (subT3 T hM).inradius * (subT5 T hM).inradius +
        (subT4 T hM).inradius * (subT6 T hM).inradius) :=
  ⟨thm_incenter306090_quartic T hM hB hC, thm_incenter306090_quad T hM hB hC,
   thm_incenter306090_recip T hM hB hC, thm_incenter306090_linear T hM hB hC,
   thm_incenter306090_bilinear T hM hB hC⟩

end SpecialTriangles

end Papers.arxiv_1908_02151
