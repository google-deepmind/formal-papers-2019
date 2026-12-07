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

public import Papers.arxiv_1908_02151.Basic
public import PaperLib.Geometry.Euclidean.CevianSimplex.Basic
public import PaperLib.Geometry.Euclidean.CevianSimplex.Volume
public import PaperLib.Geometry.Euclidean.Barycentric
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Simplex
public import Mathlib.Geometry.Euclidean.Angle.Sphere
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Geometry.Euclidean.MongePoint
public import Mathlib.Geometry.Euclidean.Similarity
public import Mathlib.Geometry.Euclidean.Simplex
public import Mathlib.Geometry.Euclidean.Volume.Def
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Centroid

import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.Triangle

/-!
# Classical Triangle Centers and Six Cevian Incircles

This module formalizes Sections 3, 4, and 5 of Stanley Rabinowitz, *Relationships Between Six
Incircles* (`arXiv:1908.02151v2`), analyzing the six cevian subtriangles `T_1, ..., T_6` when the
interior point `M ∈ T.interior` is the orthocenter, the centroid, or the circumcenter of a
Euclidean triangle `T`.

## Main statements

* **Section 3 (Orthocenter)**:
  * `Papers.arxiv_1908_02151.orthocenter_mem_interior_of_acuteAngled`: if `T.AcuteAngled`, then
    `T.orthocenter ∈ T.interior`.
  * `Papers.arxiv_1908_02151.subInradius1_div_dist_eq_subInradius4_div_dist`,
    `Papers.arxiv_1908_02151.subInradius3_div_dist_eq_subInradius6_div_dist`,
    `Papers.arxiv_1908_02151.subInradius5_div_dist_eq_subInradius2_div_dist`: similarity inradius
    proportions `r_1 / BH = r_4 / AH`, `r_3 / CH = r_6 / BH`, and `r_5 / AH = r_2 / CH`.
  * `Papers.arxiv_1908_02151.thm_orthocenter`: `r_1 * r_3 * r_5 = r_2 * r_4 * r_6`.
* **Section 4 (Centroid)**:
  * `Papers.arxiv_1908_02151.centroid_mem_interior`: `T.centroid ∈ T.interior`.
  * `Papers.arxiv_1908_02151.lemma_medians`: `K_1 = K_2 = K_3 = K_4 = K_5 = K_6`.
  * `Papers.arxiv_1908_02151.lemma_perims`: `s_1 + s_3 + s_5 = s_2 + s_4 + s_6`.
  * `Papers.arxiv_1908_02151.thm_centroid`:
    `1 / r_1 + 1 / r_3 + 1 / r_5 = 1 / r_2 + 1 / r_4 + 1 / r_6`.
  * `Papers.arxiv_1908_02151.thm_oddEvenReciprocals`: `R_1 * R_3 * R_5 = R_2 * R_4 * R_6`.
* **Section 5 (Circumcenter)**:
  * `Papers.arxiv_1908_02151.circumcenter_mem_interior_of_acuteAngled`: if `T.AcuteAngled`, then
    `T.circumcenter ∈ T.interior`.
  * `Papers.arxiv_1908_02151.lemma_circumtrig`: `R / r_1 = cot α + cot (β / 2)`.
  * `Papers.arxiv_1908_02151.thm_circumcenter`:
    `1 / r_1 + 1 / r_3 + 1 / r_5 = 1 / r_2 + 1 / r_4 + 1 / r_6`.
  * `Papers.arxiv_1908_02151.thm_circumcenter_circumradius_eq`: `R_1 = R_2`, `R_3 = R_4`, and
    `R_5 = R_6` (Section 5 unlabelled theorem).

## Source correspondence

* `sixIncircles.tex`:
  - Section 3 (`The Orthocenter`, lines 129–159): .
  - Section 4 (`The Centroid`, lines 161–227): , ,
    , .
  - Section 5 (`The Circumcenter`, lines 229–307): ,
    , and the unlabelled circumradius theorem.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1908_02151

open Affine Affine.Simplex EuclideanGeometry
open scoped Congruent Real

section GeneralHelpers

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private def cycleLeftPerm : Equiv.Perm (Fin 3) where
  toFun
    | 0 => 2
    | 1 => 0
    | 2 => 1
  invFun
    | 0 => 1
    | 1 => 2
    | 2 => 0
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma triangle_not_collinear (t : Affine.Triangle ℝ P) :
    ¬ Collinear ℝ ({t.points 0, t.points 1, t.points 2} : Set P) := by
  intro hcol
  have hmem : t.points 0 ∈ line[ℝ, t.points 1, t.points 2] :=
    hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp)
      (t.independent.injective.ne (by decide))
  have hnot := t.independent.notMem_affineSpan_sdiff (0 : Fin 3) Set.univ
  have hsub : ({t.points 1, t.points 2} : Set P) ⊆ t.points '' (Set.univ \ {0}) := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨1, by simp, rfl⟩
    · exact ⟨2, by simp, rfl⟩
  exact hnot (affineSpan_mono ℝ hsub hmem)

private lemma cevianPoint_eq_lineMap_vertices (T : Affine.Triangle ℝ P) {M : P}
    (hM : M ∈ T.interior) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    T.cevianPoint M i =
      AffineMap.lineMap (T.points j) (T.points k)
        (T.barycentricCoord M k / (1 - T.barycentricCoord M i)) := by
  have hM_span : M ∈ affineSpan ℝ (Set.range T.points) :=
    T.closedInterior_subset_affineSpan (T.interior_subset_closedInterior hM)
  have hsum : ∑ t : Fin 3, T.barycentricCoord M t = 1 := T.sum_barycentricCoord_eq_one hM_span
  have hne : 1 - T.barycentricCoord M i ≠ 0 :=
    sub_ne_zero.mpr (T.barycentricCoord_lt_one_of_mem_interior hM i).ne'
  have hjk_sum : T.barycentricCoord M j + T.barycentricCoord M k = 1 - T.barycentricCoord M i := by
    rw [Fin.sum_univ_three] at hsum
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hjk <;> dsimp <;> linarith
  rw [T.cevianPoint_def M i,
    ← Finset.univ.affineCombination_affineCombinationLineMapWeights T.points
      (Finset.mem_univ j) (Finset.mem_univ k)
      (T.barycentricCoord M k / (1 - T.barycentricCoord M i))]
  congr 1; ext t
  have ht : t = i ∨ t = j ∨ t = k := by
    fin_cases t <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hjk ⊢
  rcases ht with rfl | rfl | rfl
  · simp [hij, hik]
  · rw [ite_eq_right hij.symm, Finset.affineCombinationLineMapWeights_apply_left hjk]
    field_simp [hne]; linarith
  · rw [ite_eq_right hik.symm, Finset.affineCombinationLineMapWeights_apply_right hjk]

private lemma sbtw_cevianPoint (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Sbtw ℝ (T.points j) (T.cevianPoint M i) (T.points k) := by
  have hM_span : M ∈ affineSpan ℝ (Set.range T.points) :=
    T.closedInterior_subset_affineSpan (T.interior_subset_closedInterior hM)
  have hsum : ∑ t : Fin 3, T.barycentricCoord M t = 1 := T.sum_barycentricCoord_eq_one hM_span
  have hden : 0 < 1 - T.barycentricCoord M i :=
    sub_pos.mpr (T.barycentricCoord_lt_one_of_mem_interior hM i)
  have hjk_sum : T.barycentricCoord M j + T.barycentricCoord M k = 1 - T.barycentricCoord M i := by
    rw [Fin.sum_univ_three] at hsum
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hjk <;> dsimp <;> linarith
  rw [cevianPoint_eq_lineMap_vertices T hM hij hik hjk, sbtw_lineMap_iff]
  refine ⟨T.independent.injective.ne hjk,
    div_pos (T.barycentricCoord_pos_of_mem_interior hM k) hden, ?_⟩
  rw [div_lt_one hden]; linarith [T.barycentricCoord_pos_of_mem_interior hM j]

private lemma sbtw_point_self_cevianPoint (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior)
    (i : Fin 3) : Sbtw ℝ (T.points i) M (T.cevianPoint M i) := by
  have hnotMem : T.points i ∉ affineSpan ℝ (Set.range (T.faceOpposite i).points) := by
    have h := T.notMem_affineSpan_faceOpposite_of_barycentric i
      (mem_affineSpan ℝ (Set.mem_range_self i))
    rw [T.barycentricCoord_points i, Pi.single_eq_same] at h
    exact h one_ne_zero
  have hne : T.cevianPoint M i ≠ T.points i := fun heq ↦
    hnotMem (heq ▸ T.cevianPoint_mem_affineSpan_faceOpposite hM i)
  have hsb : Sbtw ℝ (T.cevianPoint M i)
      (AffineMap.lineMap (T.cevianPoint M i) (T.points i) (T.barycentricCoord M i))
      (T.points i) := by
    rw [sbtw_lineMap_iff]
    exact ⟨hne, T.barycentricCoord_pos_of_mem_interior hM i,
      T.barycentricCoord_lt_one_of_mem_interior hM i⟩
  rw [T.lineMap_cevianPoint_self hM i] at hsb
  exact hsb.symm

private lemma not_collinear_wing (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬ Collinear ℝ ({T.points j, M, T.cevianPoint M i} : Set P) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hjk
  · simpa using triangle_not_collinear (cevianSubtriangle1 T hM)
  · have h := triangle_not_collinear (cevianSubtriangle2 T hM)
    simp only [cevianSubtriangle2_points] at h
    exact mt (fun hc ↦ hc.subset (by grind)) h
  · have h := triangle_not_collinear (cevianSubtriangle4 T hM)
    simp only [cevianSubtriangle4_points] at h
    exact mt (fun hc ↦ hc.subset (by grind)) h
  · simpa using triangle_not_collinear (cevianSubtriangle3 T hM)
  · simpa using triangle_not_collinear (cevianSubtriangle5 T hM)
  · have h := triangle_not_collinear (cevianSubtriangle6 T hM)
    simp only [cevianSubtriangle6_points] at h
    exact mt (fun hc ↦ hc.subset (by grind)) h

private lemma innerFactors_pos_of_acuteAngled (T : Affine.Triangle ℝ P) (hT : T.AcuteAngled) :
    0 < innerFactorA (T.points 0) (T.points 1) (T.points 2) ∧
    0 < innerFactorB (T.points 0) (T.points 1) (T.points 2) ∧
    0 < innerFactorC (T.points 0) (T.points 1) (T.points 2) := by
  obtain ⟨hB, hC, hA⟩ := T.acuteAngled_iff_angle_lt.mp hT
  have hcos_inner : ∀ {X Y Z : P}, X ≠ Y → Z ≠ Y → ∠ X Y Z < π / 2 →
      0 < inner ℝ (X -ᵥ Y) (Z -ᵥ Y) := by
    intro X Y Z hXY hZY hlt
    have hcos : 0 < Real.cos (∠ X Y Z) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [angle_nonneg X Y Z], hlt⟩
    have hn1 : 0 < ‖X -ᵥ Y‖ := norm_pos_iff.mpr (vsub_ne_zero.mpr hXY)
    have hn2 : 0 < ‖Z -ᵥ Y‖ := norm_pos_iff.mpr (vsub_ne_zero.mpr hZY)
    have hcos' : 0 < Real.cos (InnerProductGeometry.angle (X -ᵥ Y) (Z -ᵥ Y)) := by
      simpa [EuclideanGeometry.angle] using hcos
    rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm (X -ᵥ Y) (Z -ᵥ Y)]
    exact mul_pos hcos' (mul_pos hn1 hn2)
  rw [innerFactorA_def, innerFactorB_def, innerFactorC_def]
  refine ⟨?_, ?_, ?_⟩
  · exact hcos_inner (T.independent.injective.ne (by decide))
      (T.independent.injective.ne (by decide)) (angle_comm (T.points 2) _ _ ▸ hA)
  · exact hcos_inner (T.independent.injective.ne (by decide))
      (T.independent.injective.ne (by decide)) (angle_comm (T.points 0) _ _ ▸ hB)
  · exact hcos_inner (T.independent.injective.ne (by decide))
      (T.independent.injective.ne (by decide)) (angle_comm (T.points 1) _ _ ▸ hC)

private lemma baryPoint_mem_interior_of_pos (T : Affine.Triangle ℝ P) {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    baryPoint (T.points 0) (T.points 1) (T.points 2) u v w ∈ T.interior := by
  have hsum : u + v + w ≠ 0 := by linarith
  have hp : ![T.points 0, T.points 1, T.points 2] = T.points := by ext i; fin_cases i <;> rfl
  rw [baryPoint_def, hp, T.affineCombination_mem_interior_iff (sum_baryWeights hsum)]
  have h0 : 0 < (u + v + w)⁻¹ * u := mul_pos (inv_pos.mpr (by linarith)) hu
  have h1 : 0 < (u + v + w)⁻¹ * v := mul_pos (inv_pos.mpr (by linarith)) hv
  have h2 : 0 < (u + v + w)⁻¹ * w := mul_pos (inv_pos.mpr (by linarith)) hw
  have htot := sum_baryWeights hsum
  rw [Fin.sum_univ_three, baryWeights_def] at htot
  dsimp at htot
  intro i
  rw [baryWeights_def]
  fin_cases i <;> dsimp <;> constructor <;> linarith

private lemma inradius_div_dist_eq_of_similar (t₁ t₂ : Affine.Triangle ℝ P)
    (hsim : Similar ![t₁.points 0, t₁.points 1, t₁.points 2]
      ![t₂.points 0, t₂.points 1, t₂.points 2]) :
    t₁.inradius / dist (t₁.points 0) (t₁.points 1) =
      t₂.inradius / dist (t₂.points 0) (t₂.points 1) := by
  rw [similar_iff_exists_pos_dist_eq] at hsim
  rcases hsim with ⟨k, hk_pos, hdist⟩
  have hd01 : dist (t₁.points 0) (t₁.points 1) = k * dist (t₂.points 0) (t₂.points 1) := hdist 0 1
  have hd12 : dist (t₁.points 1) (t₁.points 2) = k * dist (t₂.points 1) (t₂.points 2) := hdist 1 2
  have hd20 : dist (t₁.points 2) (t₁.points 0) = k * dist (t₂.points 2) (t₂.points 0) := hdist 2 0
  have hang : ∠ (t₁.points 0) (t₁.points 1) (t₁.points 2) =
      ∠ (t₂.points 0) (t₂.points 1) (t₂.points 2) :=
    (similar_iff_exists_pos_dist_eq.mpr ⟨k, hk_pos, hdist⟩).angle_eq
  have hs : semiperimeter t₁ = k * semiperimeter t₂ := by
    rw [semiperimeter_def, semiperimeter_def, hd01, hd12, hd20]; ring
  have hvol : t₁.volume = k ^ 2 * t₂.volume := by
    rw [t₁.volume_eq_mul_sin (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide),
      t₂.volume_eq_mul_sin (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide),
      hd01, hd12, hang]; ring
  have hd2_pos : dist (t₂.points 0) (t₂.points 1) ≠ 0 :=
    dist_ne_zero.mpr (t₂.independent.injective.ne (by decide))
  rw [inradius_eq_volume_div_semiperimeter, inradius_eq_volume_div_semiperimeter,
    hvol, hs, hd01]
  field_simp [hk_pos.ne', hd2_pos, (semiperimeter_pos t₂).ne']

private lemma circumradius_eq_prod_sides_div_four_mul_volume (t : Affine.Triangle ℝ P) :
    t.circumradius =
      (dist (t.points 0) (t.points 1) * dist (t.points 1) (t.points 2) *
        dist (t.points 2) (t.points 0)) / (4 * t.volume) := by
  have hsin := t.dist_div_sin_angle_eq_two_mul_circumradius (i₁ := 1) (i₂ := 0) (i₃ := 2)
    (by decide) (by decide) (by decide)
  have hvol := t.volume_eq_mul_sin (i₁ := 1) (i₂ := 0) (i₃ := 2)
    (by decide) (by decide) (by decide)
  have hsin_ne : Real.sin (∠ (t.points 1) (t.points 0) (t.points 2)) ≠ 0 :=
    sin_ne_zero_of_not_collinear (mt (fun hc ↦ hc.subset (by grind)) (triangle_not_collinear t))
  have ha : dist (t.points 1) (t.points 2) =
      2 * t.circumradius * Real.sin (∠ (t.points 1) (t.points 0) (t.points 2)) :=
    (div_eq_iff hsin_ne).mp hsin
  have hd01 : dist (t.points 0) (t.points 1) ≠ 0 :=
    dist_ne_zero.mpr (t.independent.injective.ne (by decide))
  have hd20 : dist (t.points 2) (t.points 0) ≠ 0 :=
    dist_ne_zero.mpr (t.independent.injective.ne (by decide))
  rw [hvol, ha, dist_comm (t.points 1) (t.points 0), dist_comm (t.points 0) (t.points 2)]
  field_simp [hsin_ne, t.circumradius_pos.ne', hd01, hd20]
  norm_num

private lemma cot_half_add_cot_half {θ₁ θ₂ : ℝ} (h1 : 0 < θ₁) (h2 : 0 < θ₂)
    (hsum : θ₁ + θ₂ < π) :
    Real.cot (θ₁ / 2) + Real.cot (θ₂ / 2) =
      (Real.sin (θ₁ + θ₂) + Real.sin θ₁ + Real.sin θ₂) / (Real.sin θ₁ * Real.sin θ₂) := by
  have hx0 : 0 < θ₁ / 2 := half_pos h1
  have hy0 : 0 < θ₂ / 2 := half_pos h2
  have hx_pi2 : θ₁ / 2 < π / 2 := by linarith
  have hy_pi2 : θ₂ / 2 < π / 2 := by linarith
  have hx_pi : θ₁ / 2 < π := by linarith [Real.pi_pos]
  have hy_pi : θ₂ / 2 < π := by linarith [Real.pi_pos]
  have hsx : Real.sin (θ₁ / 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hx0 hx_pi).ne'
  have hsy : Real.sin (θ₂ / 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hy0 hy_pi).ne'
  have hcx : Real.cos (θ₁ / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, hx_pi2⟩).ne'
  have hcy : Real.cos (θ₂ / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, hy_pi2⟩).ne'
  have hpyth1 := Real.sin_sq_add_cos_sq (θ₁ / 2)
  have hpyth2 := Real.sin_sq_add_cos_sq (θ₂ / 2)
  rw [show θ₁ = 2 * (θ₁ / 2) by ring, show θ₂ = 2 * (θ₂ / 2) by ring,
    Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.sin_add (2 * (θ₁ / 2)) (2 * (θ₂ / 2)),
    Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul, Real.cos_two_mul]
  field_simp [hsx, hsy, hcx, hcy]
  ring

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
  have hθ₀_pos : 0 < θ₀ := angle_pos_of_not_collinear hncol0
  have hθ₁_pos : 0 < θ₁ := angle_pos_of_not_collinear hncol
  have hsum_lt : θ₀ + θ₁ < π := by linarith [angle_pos_of_not_collinear hncol2]
  have hs0_ne : Real.sin θ₀ ≠ 0 := (sin_pos_of_not_collinear hncol0).ne'
  have hs1_ne : Real.sin θ₁ ≠ 0 := (sin_pos_of_not_collinear hncol).ne'
  have hs2_ne : Real.sin θ₂ ≠ 0 := (sin_pos_of_not_collinear hncol2).ne'
  have hc_ne : c ≠ 0 := dist_ne_zero.mpr (t.independent.injective.ne (by decide))
  have ha : dist (t.points 1) (t.points 2) = c * Real.sin θ₀ / Real.sin θ₂ := by
    have h := (law_sin (t.points 2) (t.points 0) (t.points 1)).symm
    rw [angle_comm (t.points 2) (t.points 0) (t.points 1),
      angle_comm (t.points 1) (t.points 2) (t.points 0),
      mul_comm (Real.sin (∠ (t.points 1) (t.points 0) (t.points 2))),
      mul_comm (Real.sin (∠ (t.points 0) (t.points 2) (t.points 1)))] at h
    exact (eq_div_iff hs2_ne).mpr h
  have hb : dist (t.points 2) (t.points 0) = c * Real.sin θ₁ / Real.sin θ₂ := by
    have h := (law_sin (t.points 2) (t.points 1) (t.points 0)).symm
    rw [angle_comm (t.points 2) (t.points 1) (t.points 0),
      dist_comm (t.points 1) (t.points 0), dist_comm (t.points 0) (t.points 2),
      mul_comm (Real.sin (∠ (t.points 0) (t.points 1) (t.points 2))),
      mul_comm (Real.sin (∠ (t.points 0) (t.points 2) (t.points 1)))] at h
    exact (eq_div_iff hs2_ne).mpr h
  have hvol : t.volume = 2⁻¹ * c * (c * Real.sin θ₁ / Real.sin θ₂) * Real.sin θ₀ := by
    have h := t.volume_eq_mul_sin (i₁ := 1) (i₂ := 0) (i₃ := 2)
      (by decide) (by decide) (by decide)
    rw [dist_comm (t.points 1) (t.points 0), dist_comm (t.points 0) (t.points 2), hb] at h
    exact h
  have hpi' : θ₂ = π - (θ₀ + θ₁) := by linarith
  have hs2_eq : Real.sin θ₂ = Real.sin (θ₀ + θ₁) := by rw [hpi', Real.sin_pi_sub]
  rw [cot_half_add_cot_half hθ₀_pos hθ₁_pos hsum_lt, ← hs2_eq,
    inradius_eq_volume_div_semiperimeter, semiperimeter_def, ha, hb, hvol]
  field_simp [hc_ne, hs0_ne, hs1_ne, hs2_ne]; ring

end GeneralHelpers

section OrthocenterSection

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- **Section 3 (Interiority of Orthocenter)**: If `T` is an acute-angled Euclidean triangle,
then its orthocenter `T.orthocenter` lies in `T.interior`. -/
theorem orthocenter_mem_interior_of_acuteAngled (T : Affine.Triangle ℝ P) (hT : T.AcuteAngled) :
    T.orthocenter ∈ T.interior := by
  obtain ⟨hA, hB, hC⟩ := innerFactors_pos_of_acuteAngled T hT
  rw [← baryOrthocenter_eq_orthocenter T, baryOrthocenter_def]
  exact baryPoint_mem_interior_of_pos T (mul_pos hB hC) (mul_pos hC hA) (mul_pos hA hB)

private lemma cevianPoint_orthocenter_eq_altitudeFoot (T : Affine.Triangle ℝ P)
    (hM : T.orthocenter ∈ T.interior) (i : Fin 3) :
    T.cevianPoint T.orthocenter i = T.altitudeFoot i := by
  refine (T.cevianPoint_unique hM i (T.altitudeFoot_mem_affineSpan_faceOpposite i) ?_).symm
  have hmem : T.orthocenter ∈ line[ℝ, T.altitudeFoot i, T.points i] := by
    rw [T.affineSpan_pair_altitudeFoot_eq_altitude i]; exact T.orthocenter_mem_altitude
  exact (collinear_insert_of_mem_affineSpan_pair hmem).subset (by grind)

private lemma orthocenter_wing_similar (T : Affine.Triangle ℝ P)
    (hM : T.orthocenter ∈ T.interior) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Similar ![T.points j, T.orthocenter, T.cevianPoint T.orthocenter i]
      ![T.points i, T.orthocenter, T.cevianPoint T.orthocenter j] := by
  set H := T.orthocenter; set Di := T.cevianPoint H i; set Dj := T.cevianPoint H j
  have hsb_i : Sbtw ℝ (T.points i) H Di := sbtw_point_self_cevianPoint T hM i
  have hsb_j : Sbtw ℝ (T.points j) H Dj := sbtw_point_self_cevianPoint T hM j
  have hvert : ∠ (T.points j) H Di = ∠ (T.points i) H Dj := by
    have h1 := angle_add_angle_eq_pi_of_angle_eq_pi Di hsb_j.angle₁₂₃_eq_pi
    have h2 := angle_add_angle_eq_pi_of_angle_eq_pi Dj hsb_i.angle₁₂₃_eq_pi
    rw [angle_comm Di H (T.points j)] at h1
    rw [angle_comm Dj H (T.points i), angle_comm Dj H Di] at h2
    linarith
  have hright_i : ∠ H Di (T.points j) = π / 2 := by
    have hortho : inner ℝ (T.points j -ᵥ Di) (T.points i -ᵥ Di) = 0 := by
      rw [show Di = T.altitudeFoot i from cevianPoint_orthocenter_eq_altitudeFoot T hM i]
      exact T.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero hij
    rw [angle_comm, hsb_i.symm.angle_eq_right (T.points j), EuclideanGeometry.angle,
      ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    exact hortho
  have hright_j : ∠ H Dj (T.points i) = π / 2 := by
    have hortho : inner ℝ (T.points i -ᵥ Dj) (T.points j -ᵥ Dj) = 0 := by
      rw [show Dj = T.altitudeFoot j from cevianPoint_orthocenter_eq_altitudeFoot T hM j]
      exact T.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero hij.symm
    rw [angle_comm, hsb_j.symm.angle_eq_right (T.points i), EuclideanGeometry.angle,
      ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    exact hortho
  exact similar_of_angle_angle (not_collinear_wing T hM hij hik hjk)
    hvert (hright_i.trans hright_j.symm)

/-- **Section 3 (Orthocenter Similarity Proportion 1–4)**: For `H = T.orthocenter ∈ T.interior`,
subtriangles `T_1` and `T_4` are similar, giving `r_1 / BH = r_4 / AH`. -/
theorem subInradius1_div_dist_eq_subInradius4_div_dist (T : Affine.Triangle ℝ P)
    (hM : T.orthocenter ∈ T.interior) :
    (cevianSubtriangle1 T hM).inradius / dist (T.points 1) T.orthocenter =
      (cevianSubtriangle4 T hM).inradius / dist (T.points 0) T.orthocenter := by
  let t₁ := cevianSubtriangle1 T hM
  let t₄ := (cevianSubtriangle4 T hM).reindex cycleLeftPerm.symm
  have hsim : Similar ![t₁.points 0, t₁.points 1, t₁.points 2]
      ![t₄.points 0, t₄.points 1, t₄.points 2] := by
    simpa [t₁, t₄, cycleLeftPerm] using
      orthocenter_wing_similar T hM (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  have h := inradius_div_dist_eq_of_similar t₁ t₄ hsim
  simpa [t₁, t₄, cycleLeftPerm] using h

/-- **Section 3 (Orthocenter Similarity Proportion 3–6)**: For `H = T.orthocenter ∈ T.interior`,
subtriangles `T_3` and `T_6` are similar, giving `r_3 / CH = r_6 / BH`. -/
theorem subInradius3_div_dist_eq_subInradius6_div_dist (T : Affine.Triangle ℝ P)
    (hM : T.orthocenter ∈ T.interior) :
    (cevianSubtriangle3 T hM).inradius / dist (T.points 2) T.orthocenter =
      (cevianSubtriangle6 T hM).inradius / dist (T.points 1) T.orthocenter := by
  let t₃ := cevianSubtriangle3 T hM
  let t₆ := (cevianSubtriangle6 T hM).reindex cycleLeftPerm.symm
  have hsim : Similar ![t₃.points 0, t₃.points 1, t₃.points 2]
      ![t₆.points 0, t₆.points 1, t₆.points 2] := by
    simpa [t₃, t₆, cycleLeftPerm] using
      orthocenter_wing_similar T hM (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)
  have h := inradius_div_dist_eq_of_similar t₃ t₆ hsim
  simpa [t₃, t₆, cycleLeftPerm] using h

/-- **Section 3 (Orthocenter Similarity Proportion 5–2)**: For `H = T.orthocenter ∈ T.interior`,
subtriangles `T_5` and `T_2` are similar, giving `r_5 / AH = r_2 / CH`. -/
theorem subInradius5_div_dist_eq_subInradius2_div_dist (T : Affine.Triangle ℝ P)
    (hM : T.orthocenter ∈ T.interior) :
    (cevianSubtriangle5 T hM).inradius / dist (T.points 0) T.orthocenter =
      (cevianSubtriangle2 T hM).inradius / dist (T.points 2) T.orthocenter := by
  let t₅ := cevianSubtriangle5 T hM
  let t₂ := (cevianSubtriangle2 T hM).reindex cycleLeftPerm.symm
  have hsim : Similar ![t₅.points 0, t₅.points 1, t₅.points 2]
      ![t₂.points 0, t₂.points 1, t₂.points 2] := by
    simpa [t₅, t₂, cycleLeftPerm] using
      orthocenter_wing_similar T hM (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)
  have h := inradius_div_dist_eq_of_similar t₅ t₂ hsim
  simpa [t₅, t₂, cycleLeftPerm] using h

/-- **Section 3**: When `M = T.orthocenter ∈ T.interior` (for
instance when `T.AcuteAngled`), the products of alternating cevian subtriangle inradii are equal:
`r_1 * r_3 * r_5 = r_2 * r_4 * r_6`. -/
theorem thm_orthocenter (T : Affine.Triangle ℝ P) (hM : T.orthocenter ∈ T.interior) :
    (cevianSubtriangle1 T hM).inradius * (cevianSubtriangle3 T hM).inradius *
        (cevianSubtriangle5 T hM).inradius =
      (cevianSubtriangle2 T hM).inradius * (cevianSubtriangle4 T hM).inradius *
        (cevianSubtriangle6 T hM).inradius := by
  have h14 := subInradius1_div_dist_eq_subInradius4_div_dist T hM
  have h36 := subInradius3_div_dist_eq_subInradius6_div_dist T hM
  have h52 := subInradius5_div_dist_eq_subInradius2_div_dist T hM
  have hd0 : dist (T.points 0) T.orthocenter ≠ 0 :=
    dist_ne_zero.mpr (sbtw_point_self_cevianPoint T hM 0).ne_left.symm
  have hd1 : dist (T.points 1) T.orthocenter ≠ 0 :=
    dist_ne_zero.mpr (sbtw_point_self_cevianPoint T hM 1).ne_left.symm
  have hd2 : dist (T.points 2) T.orthocenter ≠ 0 :=
    dist_ne_zero.mpr (sbtw_point_self_cevianPoint T hM 2).ne_left.symm
  have hprod :
      ((cevianSubtriangle1 T hM).inradius / dist (T.points 1) T.orthocenter) *
        ((cevianSubtriangle3 T hM).inradius / dist (T.points 2) T.orthocenter) *
        ((cevianSubtriangle5 T hM).inradius / dist (T.points 0) T.orthocenter) =
      ((cevianSubtriangle4 T hM).inradius / dist (T.points 0) T.orthocenter) *
        ((cevianSubtriangle6 T hM).inradius / dist (T.points 1) T.orthocenter) *
        ((cevianSubtriangle2 T hM).inradius / dist (T.points 2) T.orthocenter) := by
    rw [h14, h36, h52]
  field_simp [hd0, hd1, hd2] at hprod; linarith

end OrthocenterSection

section CentroidSection

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- **Section 4 (Interiority of Centroid)**: The centroid `T.centroid` of every Euclidean
triangle `T` lies in `T.interior`. -/
theorem centroid_mem_interior (T : Affine.Triangle ℝ P) : T.centroid ∈ T.interior := by
  rw [T.centroid_eq_affineCombination, T.affineCombination_mem_interior_iff]
  · intro i
    simp only [Finset.centroidWeights_apply, Finset.card_univ, Fintype.card_fin]
    norm_num
  · simp [Finset.centroidWeights_apply]

private lemma barycentricCoord_centroid (T : Affine.Triangle ℝ P) (i : Fin 3) :
    T.barycentricCoord T.centroid i = 1 / 3 := by
  rw [T.centroid_eq_affineCombination, T.barycentricCoord_affineCombination]
  · simp only [Finset.centroidWeights_apply, Finset.card_univ, Fintype.card_fin]
    norm_num
  · simp [Finset.centroidWeights_apply]

private lemma cevianPoint_centroid_eq_midpoint (T : Affine.Triangle ℝ P)
    (hM : T.centroid ∈ T.interior) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    T.cevianPoint T.centroid i = midpoint ℝ (T.points j) (T.points k) := by
  rw [cevianPoint_eq_lineMap_vertices T hM hij hik hjk, barycentricCoord_centroid,
    barycentricCoord_centroid, midpoint]
  congr 1; norm_num

private lemma volume_left_wing_centroid (T : Affine.Triangle ℝ P) (hM : T.centroid ∈ T.interior)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (t : Affine.Triangle ℝ P)
    (hp0 : t.points 0 = T.points j) (hp1 : t.points 1 = T.centroid)
    (hp2 : t.points 2 = T.cevianPoint T.centroid i) :
    t.volume = T.volume / 6 := by
  let sA : Affine.Triangle ℝ P := T.replaceVertex i T.centroid
    (T.notMem_affineSpan_faceOpposite_of_barycentric i
      (T.closedInterior_subset_affineSpan (T.interior_subset_closedInterior hM))
      (T.barycentricCoord_pos_of_mem_interior hM i).ne')
  have hsA_vol : sA.volume = T.volume / 3 := by
    rw [T.volume_replaceVertex_of_pos i T.centroid _
      (T.closedInterior_subset_affineSpan (T.interior_subset_closedInterior hM))
      (T.barycentricCoord_pos_of_mem_interior hM i), barycentricCoord_centroid]
    ring
  have hsA_i : sA.points i = T.centroid := replaceVertex_points_self _ _ _ _
  have hsA_j : sA.points j = T.points j := replaceVertex_points_of_ne _ _ _ _ hij.symm
  have hsA_k : sA.points k = T.points k := replaceVertex_points_of_ne _ _ _ _ hik.symm
  have hsA_eq : sA.volume = 2⁻¹ * dist (T.points j) T.centroid * dist (T.points j) (T.points k) *
      Real.sin (∠ T.centroid (T.points j) (T.points k)) := by
    rw [sA.volume_eq_mul_sin hij hik hjk, hsA_i, hsA_j, hsA_k, dist_comm T.centroid (T.points j)]
  have ht_eq : t.volume = 2⁻¹ * dist (T.points j) T.centroid *
      dist (T.points j) (T.cevianPoint T.centroid i) *
      Real.sin (∠ T.centroid (T.points j) (T.cevianPoint T.centroid i)) := by
    rw [t.volume_eq_mul_sin (i₁ := 1) (i₂ := 0) (i₃ := 2) (by decide) (by decide) (by decide),
      hp0, hp1, hp2, dist_comm T.centroid (T.points j)]
  rw [ht_eq, (sbtw_cevianPoint T hM hij hik hjk).angle_eq_right T.centroid,
    cevianPoint_centroid_eq_midpoint T hM hij hik hjk, dist_left_midpoint, Real.norm_two]
  linarith [show 2⁻¹ * dist (T.points j) T.centroid * (2⁻¹ * dist (T.points j) (T.points k)) *
      Real.sin (∠ T.centroid (T.points j) (T.points k)) = sA.volume / 2 by rw [hsA_eq]; ring]

private lemma volume_right_wing_centroid (T : Affine.Triangle ℝ P) (hM : T.centroid ∈ T.interior)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (t : Affine.Triangle ℝ P)
    (hp0 : t.points 0 = T.centroid) (hp1 : t.points 1 = T.cevianPoint T.centroid i)
    (hp2 : t.points 2 = T.points k) :
    t.volume = T.volume / 6 := by
  let t' : Affine.Triangle ℝ P := t.reindex cycleLeftPerm.symm
  have hvol : t'.volume = t.volume := volume_reindex t cycleLeftPerm.symm
  rw [← hvol]
  exact volume_left_wing_centroid T hM hik hij hjk.symm t'
    (by simp [t', cycleLeftPerm, hp2]) (by simp [t', cycleLeftPerm, hp0])
    (by simp [t', cycleLeftPerm, hp1])

/-- **Section 4**: When `M = T.centroid`, the six cevian subtriangles
all have the same area `K_1 = K_2 = K_3 = K_4 = K_5 = K_6` (each equal to `T.volume / 6`). -/
theorem lemma_medians (T : Affine.Triangle ℝ P) (hM : T.centroid ∈ T.interior) :
    (cevianSubtriangle1 T hM).volume = (cevianSubtriangle2 T hM).volume ∧
      (cevianSubtriangle2 T hM).volume = (cevianSubtriangle3 T hM).volume ∧
      (cevianSubtriangle3 T hM).volume = (cevianSubtriangle4 T hM).volume ∧
      (cevianSubtriangle4 T hM).volume = (cevianSubtriangle5 T hM).volume ∧
      (cevianSubtriangle5 T hM).volume = (cevianSubtriangle6 T hM).volume := by
  have h1 := volume_left_wing_centroid T hM (i := 0) (j := 1) (k := 2)
    (by decide) (by decide) (by decide)
    (cevianSubtriangle1 T hM) (cevianSubtriangle1_points T hM).1
    (cevianSubtriangle1_points T hM).2.1 (cevianSubtriangle1_points T hM).2.2
  have h2 := volume_right_wing_centroid T hM (i := 0) (j := 1) (k := 2)
    (by decide) (by decide) (by decide)
    (cevianSubtriangle2 T hM) (cevianSubtriangle2_points T hM).1
    (cevianSubtriangle2_points T hM).2.1 (cevianSubtriangle2_points T hM).2.2
  have h3 := volume_left_wing_centroid T hM (i := 1) (j := 2) (k := 0)
    (by decide) (by decide) (by decide)
    (cevianSubtriangle3 T hM) (cevianSubtriangle3_points T hM).1
    (cevianSubtriangle3_points T hM).2.1 (cevianSubtriangle3_points T hM).2.2
  have h4 := volume_right_wing_centroid T hM (i := 1) (j := 2) (k := 0)
    (by decide) (by decide) (by decide)
    (cevianSubtriangle4 T hM) (cevianSubtriangle4_points T hM).1
    (cevianSubtriangle4_points T hM).2.1 (cevianSubtriangle4_points T hM).2.2
  have h5 := volume_left_wing_centroid T hM (i := 2) (j := 0) (k := 1)
    (by decide) (by decide) (by decide)
    (cevianSubtriangle5 T hM) (cevianSubtriangle5_points T hM).1
    (cevianSubtriangle5_points T hM).2.1 (cevianSubtriangle5_points T hM).2.2
  have h6 := volume_right_wing_centroid T hM (i := 2) (j := 0) (k := 1)
    (by decide) (by decide) (by decide)
    (cevianSubtriangle6 T hM) (cevianSubtriangle6_points T hM).1
    (cevianSubtriangle6_points T hM).2.1 (cevianSubtriangle6_points T hM).2.2
  refine ⟨h1.trans h2.symm, h2.trans h3.symm, h3.trans h4.symm, h4.trans h5.symm, h5.trans h6.symm⟩

private lemma two_mul_subSemiperimeter_pair_eq (T : Affine.Triangle ℝ P)
    (hM : T.centroid ∈ T.interior) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (t₁ t₂ : Affine.Triangle ℝ P)
    (h10 : t₁.points 0 = T.points j) (h11 : t₁.points 1 = T.centroid)
    (h12 : t₁.points 2 = T.cevianPoint T.centroid i)
    (h20 : t₂.points 0 = T.centroid) (h21 : t₂.points 1 = T.cevianPoint T.centroid i)
    (h22 : t₂.points 2 = T.points k) :
    2 * semiperimeter t₁ - dist (T.points j) T.centroid =
      2 * semiperimeter t₂ - dist (T.points k) T.centroid := by
  have hDi := cevianPoint_centroid_eq_midpoint T hM hij hik hjk
  have hs1 := two_mul_semiperimeter t₁
  have hs2 := two_mul_semiperimeter t₂
  rw [h10, h11, h12, hDi, dist_comm (midpoint ℝ _ _) _, dist_left_midpoint, Real.norm_two] at hs1
  rw [h20, h21, h22, hDi, dist_comm (midpoint ℝ _ _) _, dist_right_midpoint, Real.norm_two] at hs2
  linarith

/-- **Section 4**: When `M = T.centroid`, the alternating sums of the
subtriangle semiperimeters are equal: `s_1 + s_3 + s_5 = s_2 + s_4 + s_6`. -/
theorem lemma_perims (T : Affine.Triangle ℝ P) (hM : T.centroid ∈ T.interior) :
    semiperimeter (cevianSubtriangle1 T hM) + semiperimeter (cevianSubtriangle3 T hM) +
        semiperimeter (cevianSubtriangle5 T hM) =
      semiperimeter (cevianSubtriangle2 T hM) + semiperimeter (cevianSubtriangle4 T hM) +
        semiperimeter (cevianSubtriangle6 T hM) := by
  have hp12 := two_mul_subSemiperimeter_pair_eq T hM (by decide) (by decide) (by decide)
    (cevianSubtriangle1 T hM) (cevianSubtriangle2 T hM)
    (cevianSubtriangle1_points T hM).1 (cevianSubtriangle1_points T hM).2.1
    (cevianSubtriangle1_points T hM).2.2 (cevianSubtriangle2_points T hM).1
    (cevianSubtriangle2_points T hM).2.1 (cevianSubtriangle2_points T hM).2.2
  have hp34 := two_mul_subSemiperimeter_pair_eq T hM (by decide) (by decide) (by decide)
    (cevianSubtriangle3 T hM) (cevianSubtriangle4 T hM)
    (cevianSubtriangle3_points T hM).1 (cevianSubtriangle3_points T hM).2.1
    (cevianSubtriangle3_points T hM).2.2 (cevianSubtriangle4_points T hM).1
    (cevianSubtriangle4_points T hM).2.1 (cevianSubtriangle4_points T hM).2.2
  have hp56 := two_mul_subSemiperimeter_pair_eq T hM (by decide) (by decide) (by decide)
    (cevianSubtriangle5 T hM) (cevianSubtriangle6 T hM)
    (cevianSubtriangle5_points T hM).1 (cevianSubtriangle5_points T hM).2.1
    (cevianSubtriangle5_points T hM).2.2 (cevianSubtriangle6_points T hM).1
    (cevianSubtriangle6_points T hM).2.1 (cevianSubtriangle6_points T hM).2.2
  linarith

/-- **Section 4**: When `M = T.centroid`, the alternating sums of the
reciprocals of the cevian subtriangle inradii are equal:
`1 / r_1 + 1 / r_3 + 1 / r_5 = 1 / r_2 + 1 / r_4 + 1 / r_6`. -/
theorem thm_centroid (T : Affine.Triangle ℝ P) (hM : T.centroid ∈ T.interior) :
    1 / (cevianSubtriangle1 T hM).inradius + 1 / (cevianSubtriangle3 T hM).inradius +
        1 / (cevianSubtriangle5 T hM).inradius =
      1 / (cevianSubtriangle2 T hM).inradius + 1 / (cevianSubtriangle4 T hM).inradius +
        1 / (cevianSubtriangle6 T hM).inradius := by
  obtain ⟨h12, h23, h34, h45, h56⟩ := lemma_medians T hM
  have hp := lemma_perims T hM
  rw [one_div, one_div, one_div, one_div, one_div, one_div,
    inv_inradius_eq_semiperimeter_div_volume, inv_inradius_eq_semiperimeter_div_volume,
    inv_inradius_eq_semiperimeter_div_volume, inv_inradius_eq_semiperimeter_div_volume,
    inv_inradius_eq_semiperimeter_div_volume, inv_inradius_eq_semiperimeter_div_volume,
    ← h56, ← h45, ← h34, ← h23, ← h12, ← add_div, ← add_div, ← add_div, ← add_div, hp]

private lemma circumradius_wing_pair_centroid (T : Affine.Triangle ℝ P)
    (hM : T.centroid ∈ T.interior) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (t₁ t₂ : Affine.Triangle ℝ P)
    (h10 : t₁.points 0 = T.points j) (h11 : t₁.points 1 = T.centroid)
    (h12 : t₁.points 2 = T.cevianPoint T.centroid i)
    (h20 : t₂.points 0 = T.centroid) (h21 : t₂.points 1 = T.cevianPoint T.centroid i)
    (h22 : t₂.points 2 = T.points k) :
    t₁.circumradius * (4 * t₁.volume) / dist (T.points j) T.centroid =
      t₂.circumradius * (4 * t₂.volume) / dist (T.points k) T.centroid := by
  have hDi := cevianPoint_centroid_eq_midpoint T hM hij hik hjk
  have hR1 := circumradius_eq_prod_sides_div_four_mul_volume t₁
  have hR2 := circumradius_eq_prod_sides_div_four_mul_volume t₂
  rw [h10, h11, h12, hDi, dist_comm (midpoint ℝ _ _) _, dist_left_midpoint, Real.norm_two] at hR1
  rw [h20, h21, h22, hDi, dist_comm (midpoint ℝ _ _) _, dist_right_midpoint, Real.norm_two] at hR2
  have hv1 : (4 * t₁.volume) ≠ 0 := by have := t₁.volume_pos; positivity
  have hv2 : (4 * t₂.volume) ≠ 0 := by have := t₂.volume_pos; positivity
  have hd_j : dist (T.points j) T.centroid ≠ 0 :=
    dist_ne_zero.mpr (sbtw_point_self_cevianPoint T hM j).ne_left.symm
  have hd_k : dist (T.points k) T.centroid ≠ 0 :=
    dist_ne_zero.mpr (sbtw_point_self_cevianPoint T hM k).ne_left.symm
  rw [hR1, hR2]
  field_simp [hv1, hv2, hd_j, hd_k]

/-- **Section 4**: When `M = T.centroid`, the products of
alternating cevian subtriangle circumradii are equal: `R_1 * R_3 * R_5 = R_2 * R_4 * R_6`. -/
theorem thm_oddEvenReciprocals (T : Affine.Triangle ℝ P) (hM : T.centroid ∈ T.interior) :
    (cevianSubtriangle1 T hM).circumradius * (cevianSubtriangle3 T hM).circumradius *
        (cevianSubtriangle5 T hM).circumradius =
      (cevianSubtriangle2 T hM).circumradius * (cevianSubtriangle4 T hM).circumradius *
        (cevianSubtriangle6 T hM).circumradius := by
  have hp12 := circumradius_wing_pair_centroid T hM (by decide) (by decide) (by decide)
    (cevianSubtriangle1 T hM) (cevianSubtriangle2 T hM)
    (cevianSubtriangle1_points T hM).1 (cevianSubtriangle1_points T hM).2.1
    (cevianSubtriangle1_points T hM).2.2 (cevianSubtriangle2_points T hM).1
    (cevianSubtriangle2_points T hM).2.1 (cevianSubtriangle2_points T hM).2.2
  have hp34 := circumradius_wing_pair_centroid T hM (by decide) (by decide) (by decide)
    (cevianSubtriangle3 T hM) (cevianSubtriangle4 T hM)
    (cevianSubtriangle3_points T hM).1 (cevianSubtriangle3_points T hM).2.1
    (cevianSubtriangle3_points T hM).2.2 (cevianSubtriangle4_points T hM).1
    (cevianSubtriangle4_points T hM).2.1 (cevianSubtriangle4_points T hM).2.2
  have hp56 := circumradius_wing_pair_centroid T hM (by decide) (by decide) (by decide)
    (cevianSubtriangle5 T hM) (cevianSubtriangle6 T hM)
    (cevianSubtriangle5_points T hM).1 (cevianSubtriangle5_points T hM).2.1
    (cevianSubtriangle5_points T hM).2.2 (cevianSubtriangle6_points T hM).1
    (cevianSubtriangle6_points T hM).2.1 (cevianSubtriangle6_points T hM).2.2
  have hK1 : (cevianSubtriangle1 T hM).volume ≠ 0 := (cevianSubtriangle1 T hM).volume_pos.ne'
  obtain ⟨hA12, hA23, hA34, hA45, hA56⟩ := lemma_medians T hM
  have hd0 : dist (T.points 0) T.centroid ≠ 0 :=
    dist_ne_zero.mpr (sbtw_point_self_cevianPoint T hM 0).ne_left.symm
  have hd1 : dist (T.points 1) T.centroid ≠ 0 :=
    dist_ne_zero.mpr (sbtw_point_self_cevianPoint T hM 1).ne_left.symm
  have hd2 : dist (T.points 2) T.centroid ≠ 0 :=
    dist_ne_zero.mpr (sbtw_point_self_cevianPoint T hM 2).ne_left.symm
  have hprod := congrArg₂ (· * ·) (congrArg₂ (· * ·) hp12 hp34) hp56
  rw [← hA56, ← hA45, ← hA34, ← hA23, ← hA12] at hprod
  field_simp [hK1, hd0, hd1, hd2] at hprod
  linarith

end CentroidSection

section CircumcenterSection

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- **Section 5 (Interiority of Circumcenter)**: If `T` is an acute-angled Euclidean triangle,
then its circumcenter `T.circumcenter` lies in `T.interior`. -/
theorem circumcenter_mem_interior_of_acuteAngled (T : Affine.Triangle ℝ P) (hT : T.AcuteAngled) :
    T.circumcenter ∈ T.interior := by
  obtain ⟨hA, hB, hC⟩ := innerFactors_pos_of_acuteAngled T hT
  have ha : 0 < ‖T.points 1 -ᵥ T.points 2‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (vsub_ne_zero.mpr (T.independent.injective.ne (by decide))))
  have hb : 0 < ‖T.points 2 -ᵥ T.points 0‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (vsub_ne_zero.mpr (T.independent.injective.ne (by decide))))
  have hc : 0 < ‖T.points 0 -ᵥ T.points 1‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (vsub_ne_zero.mpr (T.independent.injective.ne (by decide))))
  rw [← baryCircumcenter_eq_circumcenter T, baryCircumcenter_def]
  exact baryPoint_mem_interior_of_pos T (mul_pos ha hA) (mul_pos hb hB) (mul_pos hc hC)

private lemma circumradius_div_wing_inradius (T : Affine.Triangle ℝ P)
    (hM : T.circumcenter ∈ T.interior) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (t : Affine.Triangle ℝ P)
    (hp0 : t.points 0 = T.points j) (hp1 : t.points 1 = T.circumcenter)
    (hp2 : t.points 2 = T.cevianPoint T.circumcenter i) :
    T.circumradius / t.inradius =
      Real.cot (∠ T.circumcenter (T.points i) (T.points j)) +
        Real.cot (∠ T.circumcenter (T.points j) (T.points k) / 2) := by
  set O := T.circumcenter
  have hdist : dist (t.points 0) (t.points 1) = T.circumradius := by
    rw [hp0, hp1]; exact T.dist_circumcenter_eq_circumradius j
  have hang_j : ∠ (t.points 1) (t.points 0) (t.points 2) = ∠ O (T.points j) (T.points k) := by
    rw [hp0, hp1, hp2]; exact (sbtw_cevianPoint T hM hij hik hjk).angle_eq_right O
  have hang_O : ∠ (t.points 0) (t.points 1) (t.points 2) =
      2 * ∠ O (T.points i) (T.points j) := by
    rw [hp0, hp1, hp2]
    have hisosc : ∠ O (T.points j) (T.points i) = ∠ O (T.points i) (T.points j) :=
      angle_eq_angle_of_dist_eq
        ((T.dist_circumcenter_eq_circumradius' j).trans
          (T.dist_circumcenter_eq_circumradius' i).symm)
    have hext := exterior_angle_eq_angle_add_angle (p₃ := T.points j)
      (T.cevianPoint O i) (sbtw_point_self_cevianPoint T hM i).symm
    rw [angle_comm (T.points j) (T.points i) O, hisosc] at hext
    linarith
  have h := dist_div_inradius_eq_cot_add_cot t
  rw [hdist, hang_j, hang_O, mul_div_cancel_left₀ _ two_ne_zero, add_comm] at h
  exact h

/-- **Section 5**: When `M = T.circumcenter ∈ T.interior`, with
`α = ∠ M A B` and `β = ∠ M B C`, the ratio of the circumradius `R` of `T` to the first subtriangle
inradius `r_1` equals `cot α + cot (β / 2)`. -/
theorem lemma_circumtrig (T : Affine.Triangle ℝ P) (hM : T.circumcenter ∈ T.interior) :
    T.circumradius / (cevianSubtriangle1 T hM).inradius =
      Real.cot (∠ T.circumcenter (T.points 0) (T.points 1)) +
        Real.cot (∠ T.circumcenter (T.points 1) (T.points 2) / 2) := by
  obtain ⟨hp0, hp1, hp2⟩ := cevianSubtriangle1_points T hM
  exact circumradius_div_wing_inradius T hM 0 1 2 (by decide) (by decide) (by decide)
    (cevianSubtriangle1 T hM) hp0 hp1 hp2

private lemma circumradius_div_right_wing_inradius (T : Affine.Triangle ℝ P)
    (hM : T.circumcenter ∈ T.interior) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (t : Affine.Triangle ℝ P)
    (hp0 : t.points 0 = T.circumcenter) (hp1 : t.points 1 = T.cevianPoint T.circumcenter i)
    (hp2 : t.points 2 = T.points k) :
    T.circumradius / t.inradius =
      Real.cot (∠ T.circumcenter (T.points i) (T.points k)) +
        Real.cot (∠ T.circumcenter (T.points k) (T.points j) / 2) := by
  let t' := t.reindex cycleLeftPerm.symm
  rw [← t.inradius_reindex cycleLeftPerm.symm]
  exact circumradius_div_wing_inradius T hM i k j hik hij hjk.symm t'
    (by simp [t', cycleLeftPerm, hp2]) (by simp [t', cycleLeftPerm, hp0])
    (by simp [t', cycleLeftPerm, hp1])

/-- **Section 5**: When `M = T.circumcenter ∈ T.interior` (for
instance when `T.AcuteAngled`), the alternating sums of the reciprocals of the cevian subtriangle
inradii are equal: `1 / r_1 + 1 / r_3 + 1 / r_5 = 1 / r_2 + 1 / r_4 + 1 / r_6`. -/
theorem thm_circumcenter (T : Affine.Triangle ℝ P) (hM : T.circumcenter ∈ T.interior) :
    1 / (cevianSubtriangle1 T hM).inradius + 1 / (cevianSubtriangle3 T hM).inradius +
        1 / (cevianSubtriangle5 T hM).inradius =
      1 / (cevianSubtriangle2 T hM).inradius + 1 / (cevianSubtriangle4 T hM).inradius +
        1 / (cevianSubtriangle6 T hM).inradius := by
  set O := T.circumcenter; set R := T.circumradius
  have h1 := lemma_circumtrig T hM
  have h2 := circumradius_div_right_wing_inradius T hM 0 1 2 (by decide) (by decide) (by decide)
    (cevianSubtriangle2 T hM) (cevianSubtriangle2_points T hM).1
    (cevianSubtriangle2_points T hM).2.1 (cevianSubtriangle2_points T hM).2.2
  have h3 := circumradius_div_wing_inradius T hM 1 2 0 (by decide) (by decide) (by decide)
    (cevianSubtriangle3 T hM) (cevianSubtriangle3_points T hM).1
    (cevianSubtriangle3_points T hM).2.1 (cevianSubtriangle3_points T hM).2.2
  have h4 := circumradius_div_right_wing_inradius T hM 1 2 0 (by decide) (by decide) (by decide)
    (cevianSubtriangle4 T hM) (cevianSubtriangle4_points T hM).1
    (cevianSubtriangle4_points T hM).2.1 (cevianSubtriangle4_points T hM).2.2
  have h5 := circumradius_div_wing_inradius T hM 2 0 1 (by decide) (by decide) (by decide)
    (cevianSubtriangle5 T hM) (cevianSubtriangle5_points T hM).1
    (cevianSubtriangle5_points T hM).2.1 (cevianSubtriangle5_points T hM).2.2
  have h6 := circumradius_div_right_wing_inradius T hM 2 0 1 (by decide) (by decide) (by decide)
    (cevianSubtriangle6 T hM) (cevianSubtriangle6_points T hM).1
    (cevianSubtriangle6_points T hM).2.1 (cevianSubtriangle6_points T hM).2.2
  dsimp only [O, R] at *
  have hα : ∠ T.circumcenter (T.points 1) (T.points 0) =
      ∠ T.circumcenter (T.points 0) (T.points 1) :=
    angle_eq_angle_of_dist_eq
      ((T.dist_circumcenter_eq_circumradius' 1).trans (T.dist_circumcenter_eq_circumradius' 0).symm)
  have hβ : ∠ T.circumcenter (T.points 2) (T.points 1) =
      ∠ T.circumcenter (T.points 1) (T.points 2) :=
    angle_eq_angle_of_dist_eq
      ((T.dist_circumcenter_eq_circumradius' 2).trans (T.dist_circumcenter_eq_circumradius' 1).symm)
  have hγ : ∠ T.circumcenter (T.points 0) (T.points 2) =
      ∠ T.circumcenter (T.points 2) (T.points 0) :=
    angle_eq_angle_of_dist_eq
      ((T.dist_circumcenter_eq_circumradius' 0).trans (T.dist_circumcenter_eq_circumradius' 2).symm)
  rw [hγ, hβ] at h2; rw [hα, hγ] at h4; rw [hβ, hα] at h6
  apply mul_left_cancel₀ T.circumradius_pos.ne'
  calc
    T.circumradius * (1 / (cevianSubtriangle1 T hM).inradius +
        1 / (cevianSubtriangle3 T hM).inradius + 1 / (cevianSubtriangle5 T hM).inradius)
      = T.circumradius / (cevianSubtriangle1 T hM).inradius +
          T.circumradius / (cevianSubtriangle3 T hM).inradius +
          T.circumradius / (cevianSubtriangle5 T hM).inradius := by ring
    _ = T.circumradius / (cevianSubtriangle2 T hM).inradius +
          T.circumradius / (cevianSubtriangle4 T hM).inradius +
          T.circumradius / (cevianSubtriangle6 T hM).inradius := by linarith
    _ = T.circumradius * (1 / (cevianSubtriangle2 T hM).inradius +
          1 / (cevianSubtriangle4 T hM).inradius + 1 / (cevianSubtriangle6 T hM).inradius) := by
        ring

private lemma circumradius_wing_eq_of_circumcenter (T : Affine.Triangle ℝ P)
    (hM : T.circumcenter ∈ T.interior) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (t₁ t₂ : Affine.Triangle ℝ P)
    (h10 : t₁.points 0 = T.points j) (h11 : t₁.points 1 = T.circumcenter)
    (h12 : t₁.points 2 = T.cevianPoint T.circumcenter i)
    (h20 : t₂.points 0 = T.circumcenter) (h21 : t₂.points 1 = T.cevianPoint T.circumcenter i)
    (h22 : t₂.points 2 = T.points k) :
    t₁.circumradius = t₂.circumradius := by
  have hlaw1 := t₁.dist_div_sin_angle_eq_two_mul_circumradius (i₁ := 0) (i₂ := 2) (i₃ := 1)
    (by decide) (by decide) (by decide)
  have hlaw2 := t₂.dist_div_sin_angle_eq_two_mul_circumradius (i₁ := 0) (i₂ := 1) (i₃ := 2)
    (by decide) (by decide) (by decide)
  rw [h10, h11, h12, T.dist_circumcenter_eq_circumradius j] at hlaw1
  rw [h20, h21, h22, T.dist_circumcenter_eq_circumradius' k] at hlaw2
  have hsupp := angle_add_angle_eq_pi_of_angle_eq_pi T.circumcenter
    (sbtw_cevianPoint T hM hij hik hjk).angle₁₂₃_eq_pi
  rw [angle_comm T.circumcenter (T.cevianPoint T.circumcenter i) (T.points j)] at hsupp
  have hsin : Real.sin (∠ (T.points j) (T.cevianPoint T.circumcenter i) T.circumcenter) =
      Real.sin (∠ T.circumcenter (T.cevianPoint T.circumcenter i) (T.points k)) := by
    rw [show ∠ (T.points j) (T.cevianPoint T.circumcenter i) T.circumcenter =
      π - ∠ T.circumcenter (T.cevianPoint T.circumcenter i) (T.points k) by linarith,
      Real.sin_pi_sub]
  rw [hsin, hlaw2] at hlaw1
  linarith

/-- **Section 5 (Unlabelled Theorem)**: When `M = T.circumcenter ∈ T.interior`, each pair of
cevian subtriangles sharing a cevian segment has equal circumradii: `R_1 = R_2`, `R_3 = R_4`, and
`R_5 = R_6`. -/
theorem thm_circumcenter_circumradius_eq (T : Affine.Triangle ℝ P)
    (hM : T.circumcenter ∈ T.interior) :
    (cevianSubtriangle1 T hM).circumradius = (cevianSubtriangle2 T hM).circumradius ∧
      (cevianSubtriangle3 T hM).circumradius = (cevianSubtriangle4 T hM).circumradius ∧
      (cevianSubtriangle5 T hM).circumradius = (cevianSubtriangle6 T hM).circumradius := by
  refine ⟨?_, ?_, ?_⟩
  · exact circumradius_wing_eq_of_circumcenter T hM (by decide) (by decide) (by decide)
      (cevianSubtriangle1 T hM) (cevianSubtriangle2 T hM)
      (cevianSubtriangle1_points T hM).1 (cevianSubtriangle1_points T hM).2.1
      (cevianSubtriangle1_points T hM).2.2 (cevianSubtriangle2_points T hM).1
      (cevianSubtriangle2_points T hM).2.1 (cevianSubtriangle2_points T hM).2.2
  · exact circumradius_wing_eq_of_circumcenter T hM (by decide) (by decide) (by decide)
      (cevianSubtriangle3 T hM) (cevianSubtriangle4 T hM)
      (cevianSubtriangle3_points T hM).1 (cevianSubtriangle3_points T hM).2.1
      (cevianSubtriangle3_points T hM).2.2 (cevianSubtriangle4_points T hM).1
      (cevianSubtriangle4_points T hM).2.1 (cevianSubtriangle4_points T hM).2.2
  · exact circumradius_wing_eq_of_circumcenter T hM (by decide) (by decide) (by decide)
      (cevianSubtriangle5 T hM) (cevianSubtriangle6 T hM)
      (cevianSubtriangle5_points T hM).1 (cevianSubtriangle5_points T hM).2.1
      (cevianSubtriangle5_points T hM).2.2 (cevianSubtriangle6_points T hM).1
      (cevianSubtriangle6_points T hM).2.1 (cevianSubtriangle6_points T hM).2.2

end CircumcenterSection

end Papers.arxiv_1908_02151
