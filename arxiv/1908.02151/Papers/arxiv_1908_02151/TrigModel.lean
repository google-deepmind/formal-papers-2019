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

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_1908_02151.Basic

import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Geometry.Euclidean.Volume.Triangle

/-!
# Trigonometric Parameterization of Cevian Subtriangles

This module formalizes the general trigonometric parameterization of the six cevian subtriangles
of an interior point `M` of a Euclidean triangle `T` from Stanley Rabinowitz, *Relationships
Between Six Incircles* (`arXiv:1908.02151v2`, Section 6 and Section 7).

## Main definitions

* `Papers.arxiv_1908_02151.anglePBA`, `Papers.arxiv_1908_02151.anglePBC`,
  `Papers.arxiv_1908_02151.anglePCB`, `Papers.arxiv_1908_02151.anglePCA`: the four angles
  `a = ∠ M B A`, `b = ∠ M B C`, `c = ∠ M C B`, and `d = ∠ M C A`.

## Main statements

* `Papers.arxiv_1908_02151.sin_eq_two_tan_half`,
  `Papers.arxiv_1908_02151.cos_eq_one_sub_tan_half_sq`: Weierstrass half-angle tangent
  identities on `(-π, π)`.
* `Papers.arxiv_1908_02151.anglePBA_pos` .. `Papers.arxiv_1908_02151.angle_BAC_eq`: strict
  interior angle bounds and vertex angle decompositions.
* `Papers.arxiv_1908_02151.dist_AB_eq` .. `Papers.arxiv_1908_02151.dist_MD_eq`:
  trigonometric segment length formulas in terms of `T.circumradius` and `(a, b, c, d)`.
* `Papers.arxiv_1908_02151.subSemiperimeter1_eq_half_sum` ..
  `Papers.arxiv_1908_02151.inv_subInradius6_eq`: formulas for `s_i`, `K_i`, `r_i`, and `1 / r_i`.

## Source correspondence

* `sixIncircles.tex`:
  - Section 6 (`The Incenter`, lines 328–377) and Figure
  - Section 7 (`Other Points`, lines 511–579) and Figure .

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1908_02151

open Affine Affine.Simplex EuclideanGeometry

section Weierstrass

/-- Weierstrass half-angle tangent identity for sine on `(-π, π)`. -/
theorem sin_eq_two_tan_half {θ : ℝ} (h₁ : -Real.pi < θ) (h₂ : θ < Real.pi) :
    Real.sin θ = 2 * Real.tan (θ / 2) / (1 + Real.tan (θ / 2) ^ 2) := by
  have hcos : Real.cos (θ / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hden : 1 + Real.tan (θ / 2) ^ 2 ≠ 0 := by positivity
  calc Real.sin θ = Real.sin (2 * (θ / 2)) := by ring_nf
    _ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := Real.sin_two_mul (θ / 2)
    _ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) /
          (Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2) := by rw [Real.sin_sq_add_cos_sq, div_one]
    _ = 2 * Real.tan (θ / 2) / (1 + Real.tan (θ / 2) ^ 2) := by
        rw [Real.tan_eq_sin_div_cos]; field_simp [hcos, hden]; ring

/-- Weierstrass half-angle tangent identity for cosine on `(-π, π)`. -/
theorem cos_eq_one_sub_tan_half_sq {θ : ℝ} (h₁ : -Real.pi < θ) (h₂ : θ < Real.pi) :
    Real.cos θ = (1 - Real.tan (θ / 2) ^ 2) / (1 + Real.tan (θ / 2) ^ 2) := by
  have hcos : Real.cos (θ / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hden : 1 + Real.tan (θ / 2) ^ 2 ≠ 0 := by positivity
  have hnum : 2 * Real.cos (θ / 2) ^ 2 - 1 =
      (Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2) /
        (Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2) := by
    rw [Real.sin_sq_add_cos_sq, div_one]; linear_combination Real.sin_sq_add_cos_sq (θ / 2)
  calc Real.cos θ = Real.cos (2 * (θ / 2)) := by ring_nf
    _ = 2 * Real.cos (θ / 2) ^ 2 - 1 := Real.cos_two_mul (θ / 2)
    _ = (Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2) /
          (Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2) := hnum
    _ = (1 - Real.tan (θ / 2) ^ 2) / (1 + Real.tan (θ / 2) ^ 2) := by
        rw [Real.tan_eq_sin_div_cos]; field_simp [hcos, hden]; ring

end Weierstrass

section TrigAlgebra

private lemma sin_mul_sin_sub_sin_mul_sin (x y z : ℝ) :
    Real.sin (y + z) * Real.sin (x + y) - Real.sin x * Real.sin z =
      Real.sin y * Real.sin (x + y + z) := by
  rw [show x + y + z = (x + y) + z by ring, Real.sin_add (x + y) z, Real.sin_add y z,
    Real.sin_add x y, Real.cos_add x y]
  linear_combination Real.sin x * Real.sin z * Real.sin_sq_add_cos_sq y

private lemma sin_denom_eq (a b c d : ℝ) :
    Real.sin a * Real.sin c * Real.sin (c + d) + Real.sin b * Real.sin d * Real.sin (a + b) =
    Real.sin (a + b) * Real.sin (c + d) * Real.sin (b + c) -
      Real.sin b * Real.sin c * Real.sin (a + b + c + d) := by
  have h1 := sin_mul_sin_sub_sin_mul_sin a b c
  have h2 := sin_mul_sin_sub_sin_mul_sin (a + b) c d
  rw [show a + b + c + d = (a + b) + c + d by ring]
  linear_combination -Real.sin (c + d) * h1 - Real.sin b * h2

private lemma law_cos_trig_sq (X Y a : ℝ) :
    X ^ 2 + Y ^ 2 - 2 * X * Y * Real.cos a = (X * Real.cos a - Y) ^ 2 + (X * Real.sin a) ^ 2 := by
  linear_combination -X ^ 2 * Real.sin_sq_add_cos_sq a

end TrigAlgebra

section InteriorAngles

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Angle `a = ∠ M B A` between cevian `BM` and side `BA`. -/
noncomputable def anglePBA (T : Affine.Triangle ℝ P) (M : P) : ℝ := ∠ M (T.points 1) (T.points 0)
/-- Definitional unfolding of `anglePBA`. -/
theorem anglePBA_def (T : Affine.Triangle ℝ P) (M : P) :
    anglePBA T M = ∠ M (T.points 1) (T.points 0) := by unfold anglePBA; rfl
/-- Angle `b = ∠ M B C` between cevian `BM` and side `BC`. -/
noncomputable def anglePBC (T : Affine.Triangle ℝ P) (M : P) : ℝ := ∠ M (T.points 1) (T.points 2)
/-- Definitional unfolding of `anglePBC`. -/
theorem anglePBC_def (T : Affine.Triangle ℝ P) (M : P) :
    anglePBC T M = ∠ M (T.points 1) (T.points 2) := by unfold anglePBC; rfl
/-- Angle `c = ∠ M C B` between cevian `CM` and side `CB`. -/
noncomputable def anglePCB (T : Affine.Triangle ℝ P) (M : P) : ℝ := ∠ M (T.points 2) (T.points 1)
/-- Definitional unfolding of `anglePCB`. -/
theorem anglePCB_def (T : Affine.Triangle ℝ P) (M : P) :
    anglePCB T M = ∠ M (T.points 2) (T.points 1) := by unfold anglePCB; rfl
/-- Angle `d = ∠ M C A` between cevian `CM` and side `CA`. -/
noncomputable def anglePCA (T : Affine.Triangle ℝ P) (M : P) : ℝ := ∠ M (T.points 2) (T.points 0)
/-- Definitional unfolding of `anglePCA`. -/
theorem anglePCA_def (T : Affine.Triangle ℝ P) (M : P) :
    anglePCA T M = ∠ M (T.points 2) (T.points 0) := by unfold anglePCA; rfl

local notation "angA" => anglePBA
local notation "angB" => anglePBC
local notation "angC" => anglePCB
local notation "angD" => anglePCA

private lemma sbtw_lineMap {p₁ p₂ : P} (hne : p₁ ≠ p₂) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Sbtw ℝ p₁ (AffineMap.lineMap p₁ p₂ t) p₂ := by
  refine ⟨⟨t, ⟨ht0.le, ht1.le⟩, rfl⟩, ?_, ?_⟩
  · intro h; have h0 := congrArg (· -ᵥ p₁) h
    rw [AffineMap.lineMap_apply, vadd_vsub, vsub_self, smul_eq_zero, vsub_eq_zero_iff_eq] at h0
    exact h0.elim (fun ht ↦ ht0.ne' ht) (fun h1 ↦ hne h1.symm)
  · intro h; have h0 := congrArg (· -ᵥ p₂) h
    rw [AffineMap.lineMap_apply, vadd_vsub_assoc, ← neg_vsub_eq_vsub_rev p₂ p₁, vsub_self] at h0
    have h' : (t - 1) • (p₂ -ᵥ p₁) = (0 : V) := by
      rw [sub_smul, one_smul, sub_eq_add_neg]; exact h0
    exact (smul_eq_zero.mp h').elim (fun ht ↦ by linarith)
      (fun hp ↦ hne (vsub_eq_zero_iff_eq.mp hp).symm)

private lemma barycentricCoord_pair_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    T.barycentricCoord M j + T.barycentricCoord M k = 1 - T.barycentricCoord M i := by
  have hsum := T.sum_barycentricCoord_eq_one
    (T.closedInterior_subset_affineSpan (T.interior_subset_closedInterior hM))
  rw [Fin.sum_univ_three] at hsum
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hjk <;> dsimp <;> linarith

private lemma cevianPoint_eq_lineMap_side (T : Affine.Triangle ℝ P) {M : P}
    (hM : M ∈ T.interior) (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    T.cevianPoint M i = AffineMap.lineMap (T.points j) (T.points k)
      (T.barycentricCoord M k / (1 - T.barycentricCoord M i)) := by
  have hne : 1 - T.barycentricCoord M i ≠ 0 :=
    sub_ne_zero.mpr (T.barycentricCoord_lt_one_of_mem_interior hM i).ne'
  have hjk_sum := barycentricCoord_pair_eq T hM hij hik hjk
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

private lemma sbtw_cevianPoint_side (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Sbtw ℝ (T.points j) (T.cevianPoint M i) (T.points k) := by
  have hden : 0 < 1 - T.barycentricCoord M i :=
    sub_pos.mpr (T.barycentricCoord_lt_one_of_mem_interior hM i)
  have hjk_sum := barycentricCoord_pair_eq T hM hij hik hjk
  rw [cevianPoint_eq_lineMap_side T hM i j k hij hik hjk]
  refine sbtw_lineMap (T.independent.injective.ne hjk)
    (div_pos (T.barycentricCoord_pos_of_mem_interior hM k) hden) ?_
  rw [div_lt_one hden]; linarith [T.barycentricCoord_pos_of_mem_interior hM j]

private lemma sbtw_mem_interior_cevian (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior)
    (i : Fin 3) : Sbtw ℝ (T.cevianPoint M i) M (T.points i) := by
  have hne : T.cevianPoint M i ≠ T.points i := by
    intro h; have h1 := congrArg (fun p ↦ T.barycentricCoord p i) h
    rw [PaperLib.Affine.Simplex.barycentricCoord_cevianPoint T hM i,
      T.barycentricCoord_points i] at h1
    simp at h1
  have hlm := sbtw_lineMap hne (T.barycentricCoord_pos_of_mem_interior hM i)
    (T.barycentricCoord_lt_one_of_mem_interior hM i)
  rwa [T.lineMap_cevianPoint_self hM i] at hlm

private lemma not_collinear_interior_faceOpposite (T : Affine.Triangle ℝ P) {M : P}
    (hM : M ∈ T.interior) (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬Collinear ℝ ({M, T.points j, T.points k} : Set P) := by
  intro hcol
  apply T.notMem_affineSpan_faceOpposite_of_barycentric i
    (T.closedInterior_subset_affineSpan (T.interior_subset_closedInterior hM))
    (T.barycentricCoord_pos_of_mem_interior hM i).ne'
  refine affineSpan_mono ℝ ?_ (hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp)
    (T.independent.injective.ne hjk))
  rw [range_faceOpposite_points]; rintro p (rfl | rfl)
  · exact ⟨j, hij.symm, rfl⟩
  · exact ⟨k, hik.symm, rfl⟩

/-- The angle `a = ∠ M B A` is strictly positive for any interior point `M`. -/
theorem anglePBA_pos (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) : 0 < angA T M :=
  angle_pos_of_not_collinear
    (not_collinear_interior_faceOpposite T hM 2 1 0 (by decide) (by decide) (by decide))
/-- The angle `b = ∠ M B C` is strictly positive for any interior point `M`. -/
theorem anglePBC_pos (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) : 0 < angB T M :=
  angle_pos_of_not_collinear
    (not_collinear_interior_faceOpposite T hM 0 1 2 (by decide) (by decide) (by decide))
/-- The angle `c = ∠ M C B` is strictly positive for any interior point `M`. -/
theorem anglePCB_pos (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) : 0 < angC T M := by
  have hset : ({M, T.points 2, T.points 1} : Set P) = {M, T.points 1, T.points 2} := by
    ext x; simp [or_comm]
  have hnc : ¬Collinear ℝ ({M, T.points 2, T.points 1} : Set P) := by
    rw [hset]
    exact not_collinear_interior_faceOpposite T hM 0 1 2 (by decide) (by decide) (by decide)
  exact angle_pos_of_not_collinear hnc
/-- The angle `d = ∠ M C A` is strictly positive for any interior point `M`. -/
theorem anglePCA_pos (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) : 0 < angD T M :=
  angle_pos_of_not_collinear
    (not_collinear_interior_faceOpposite T hM 1 2 0 (by decide) (by decide) (by decide))

/-- Vertex angle decomposition `∠ A B C = a + b`. -/
theorem angle_ABC_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    ∠ (T.points 0) (T.points 1) (T.points 2) = angA T M + angB T M := by
  have hAEC := (sbtw_cevianPoint_side T hM 1 2 0 (by decide) (by decide) (by decide)).symm
  have hBME := (sbtw_mem_interior_cevian T hM 1).symm
  rw [← angle_add_angle_eq_of_sbtw hAEC, anglePBA_def, anglePBC_def,
    hBME.angle_eq_left (T.points 0), hBME.angle_eq_left (T.points 2),
    angle_comm (T.points 0) (T.points 1) (T.cevianPoint M 1)]
/-- Vertex angle decomposition `∠ B C A = c + d`. -/
theorem angle_BCA_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    ∠ (T.points 1) (T.points 2) (T.points 0) = angC T M + angD T M := by
  have hBFA := (sbtw_cevianPoint_side T hM 2 0 1 (by decide) (by decide) (by decide)).symm
  have hCMF := (sbtw_mem_interior_cevian T hM 2).symm
  rw [← angle_add_angle_eq_of_sbtw hBFA, anglePCB_def, anglePCA_def,
    hCMF.angle_eq_left (T.points 1), hCMF.angle_eq_left (T.points 0),
    angle_comm (T.points 1) (T.points 2) (T.cevianPoint M 2)]
/-- Vertex angle decomposition `∠ B A C = π - (a + b + c + d)`. -/
theorem angle_BAC_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    ∠ (T.points 1) (T.points 0) (T.points 2) =
      Real.pi - (angA T M + angB T M + angC T M + angD T M) := by
  have hsum := angle_add_angle_add_angle_eq_pi (T.points 2)
    (T.independent.injective.ne (by decide : (1 : Fin 3) ≠ 0))
  rw [angle_ABC_eq T hM, angle_BCA_eq T hM, angle_comm (T.points 2) (T.points 0) (T.points 1)]
    at hsum; linarith

/-- The sum `a + b + c + d` is strictly less than `π`. -/
theorem sum_interior_angles_lt_pi (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    angA T M + angB T M + angC T M + angD T M < Real.pi := by
  have htri : AffineIndependent ℝ ![T.points 1, T.points 0, T.points 2] := by
    convert T.independent.comp_embedding
      ⟨![1, 0, 2], fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp at h ⊢⟩ using 1
    ext i; fin_cases i <;> rfl
  have hpos : 0 < ∠ (T.points 1) (T.points 0) (T.points 2) :=
    angle_pos_of_not_collinear (affineIndependent_iff_not_collinear_set.mp htri)
  rw [angle_BAC_eq T hM] at hpos; linarith

private lemma sin_single_angles_pos (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    0 < Real.sin (angA T M) ∧ 0 < Real.sin (angB T M) ∧
    0 < Real.sin (angC T M) ∧ 0 < Real.sin (angD T M) := by
  have ha := anglePBA_pos T hM; have hb := anglePBC_pos T hM
  have hc := anglePCB_pos T hM; have hd := anglePCA_pos T hM
  have hlt := sum_interior_angles_lt_pi T hM
  exact ⟨Real.sin_pos_of_pos_of_lt_pi ha (by linarith),
    Real.sin_pos_of_pos_of_lt_pi hb (by linarith),
    Real.sin_pos_of_pos_of_lt_pi hc (by linarith),
    Real.sin_pos_of_pos_of_lt_pi hd (by linarith)⟩

/-- Positivity of the sines of all intermediate angle sums in `(a, b, c, d)`. -/
theorem sin_angle_sums_pos (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    0 < Real.sin (angA T M + angB T M) ∧ 0 < Real.sin (angC T M + angD T M) ∧
    0 < Real.sin (angB T M + angC T M) ∧ 0 < Real.sin (angA T M + angB T M + angC T M) ∧
    0 < Real.sin (angB T M + angC T M + angD T M) ∧
    0 < Real.sin (angA T M + angB T M + angC T M + angD T M) := by
  have ha := anglePBA_pos T hM; have hb := anglePBC_pos T hM
  have hc := anglePCB_pos T hM; have hd := anglePCA_pos T hM
  have hlt := sum_interior_angles_lt_pi T hM
  exact ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
    Real.sin_pos_of_pos_of_lt_pi (by linarith) hlt⟩

private lemma sin_denom_ne_zero (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    Real.sin (angA T M + angB T M) * Real.sin (angC T M + angD T M) *
      Real.sin (angB T M + angC T M) -
      Real.sin (angB T M) * Real.sin (angC T M) *
        Real.sin (angA T M + angB T M + angC T M + angD T M) ≠ 0 := by
  obtain ⟨ha, hb, hc, hd⟩ := sin_single_angles_pos T hM
  obtain ⟨hab, hcd, _, _, _, _⟩ := sin_angle_sums_pos T hM
  rw [← sin_denom_eq]; positivity

private lemma angle_FCA_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    ∠ (T.cevianPoint M 2) (T.points 2) (T.points 0) = angD T M := by
  rw [anglePCA_def, angle_comm M,
    (sbtw_mem_interior_cevian T hM 2).symm.angle_eq_right (T.points 0), angle_comm]

private lemma angle_EBA_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    ∠ (T.cevianPoint M 1) (T.points 1) (T.points 0) = angA T M := by
  rw [anglePBA_def, angle_comm M,
    (sbtw_mem_interior_cevian T hM 1).symm.angle_eq_right (T.points 0), angle_comm]

/-- Angle `∠ A F C = a + b + c`. -/
theorem angle_AFC_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    ∠ (T.points 0) (T.cevianPoint M 2) (T.points 2) = angA T M + angB T M + angC T M := by
  have hAFB := sbtw_cevianPoint_side T hM 2 0 1 (by decide) (by decide) (by decide)
  have hsum := angle_add_angle_add_angle_eq_pi (T.points 2) hAFB.ne_left
  have h1 : ∠ (T.points 2) (T.points 0) (T.cevianPoint M 2) =
      Real.pi - (angA T M + angB T M + angC T M + angD T M) := by
    rw [angle_comm, hAFB.angle_eq_left (T.points 2), angle_BAC_eq T hM]
  have h2 := angle_FCA_eq T hM; linarith
/-- Angle `∠ A E B = b + c + d`. -/
theorem angle_AEB_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    ∠ (T.points 0) (T.cevianPoint M 1) (T.points 1) = angB T M + angC T M + angD T M := by
  have hAEC := (sbtw_cevianPoint_side T hM 1 2 0 (by decide) (by decide) (by decide)).symm
  have hsum := angle_add_angle_add_angle_eq_pi (T.points 1) hAEC.ne_left
  have h1 : ∠ (T.points 1) (T.points 0) (T.cevianPoint M 1) =
      Real.pi - (angA T M + angB T M + angC T M + angD T M) := by
    rw [angle_comm, hAEC.angle_eq_left (T.points 1), angle_comm, angle_BAC_eq T hM]
  have h2 := angle_EBA_eq T hM; linarith
/-- Angle `∠ B M C = π - (b + c)`. -/
theorem angle_BMC_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    ∠ (T.points 1) M (T.points 2) = Real.pi - (angB T M + angC T M) := by
  have hsum := angle_add_angle_add_angle_eq_pi (T.points 2)
    (sbtw_mem_interior_cevian T hM 1).right_ne
  rw [← anglePBC_def, angle_comm (T.points 1) (T.points 2) M, ← anglePCB_def,
    angle_comm (T.points 2) M (T.points 1)] at hsum; linarith
/-- Exterior angle `∠ E M C = b + c`. -/
theorem angle_EMC_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    ∠ (T.cevianPoint M 1) M (T.points 2) = angB T M + angC T M := by
  have hsupp := angle_add_angle_eq_pi_of_angle_eq_pi (T.points 2)
    (sbtw_mem_interior_cevian T hM 1).symm.angle₁₂₃_eq_pi
  rw [angle_comm (T.points 2) M (T.points 1), angle_comm (T.points 2) M _,
    angle_BMC_eq T hM] at hsupp; linarith
/-- Exterior angle `∠ F M B = b + c`. -/
theorem angle_FMB_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    ∠ (T.cevianPoint M 2) M (T.points 1) = angB T M + angC T M := by
  have hsupp := angle_add_angle_eq_pi_of_angle_eq_pi (T.points 1)
    (sbtw_mem_interior_cevian T hM 2).symm.angle₁₂₃_eq_pi
  rw [angle_BMC_eq T hM, angle_comm (T.points 1) M (T.cevianPoint M 2)] at hsupp; linarith

end InteriorAngles

section SegmentLengths

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

local notation "angA" => anglePBA
local notation "angB" => anglePBC
local notation "angC" => anglePCB
local notation "angD" => anglePCA

/-- Side length `AB = 2 R sin(c + d)`. -/
theorem dist_AB_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    dist (T.points 0) (T.points 1) = 2 * T.circumradius * Real.sin (angC T M + angD T M) := by
  have h := T.dist_div_sin_angle_eq_two_mul_circumradius
    (by decide : (0 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 1)
  rw [angle_comm (T.points 0) (T.points 2) (T.points 1), angle_BCA_eq T hM] at h
  exact (div_eq_iff (sin_angle_sums_pos T hM).2.1.ne').mp h
/-- Side length `AC = 2 R sin(a + b)`. -/
theorem dist_AC_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    dist (T.points 0) (T.points 2) = 2 * T.circumradius * Real.sin (angA T M + angB T M) := by
  have h := T.dist_div_sin_angle_eq_two_mul_circumradius
    (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
  rw [angle_ABC_eq T hM] at h; exact (div_eq_iff (sin_angle_sums_pos T hM).1.ne').mp h
/-- Side length `BC = 2 R sin(a + b + c + d)`. -/
theorem dist_BC_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    dist (T.points 1) (T.points 2) =
      2 * T.circumradius * Real.sin (angA T M + angB T M + angC T M + angD T M) := by
  have h := T.dist_div_sin_angle_eq_two_mul_circumradius
    (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2)
  rw [angle_BAC_eq T hM, Real.sin_pi_sub] at h
  exact (div_eq_iff (sin_angle_sums_pos T hM).2.2.2.2.2.ne').mp h
/-- Side segment `AF = 2 R sin(a + b) sin d / sin(a + b + c)`. -/
theorem dist_AF_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    dist (T.points 0) (T.cevianPoint M 2) =
      2 * T.circumradius * Real.sin (angA T M + angB T M) * Real.sin (angD T M) /
        Real.sin (angA T M + angB T M + angC T M) := by
  have hlaw := law_sin (T.points 2) (T.cevianPoint M 2) (T.points 0)
  rw [angle_comm (T.points 2) (T.cevianPoint M 2) (T.points 0), angle_AFC_eq T hM,
    dist_comm (T.cevianPoint M 2) (T.points 0),
    angle_comm (T.points 0) (T.points 2) (T.cevianPoint M 2), angle_FCA_eq T hM,
    dist_AC_eq T hM] at hlaw
  apply (eq_div_iff (sin_angle_sums_pos T hM).2.2.2.1.ne').mpr; linarith
/-- Side segment `BF = 2 R sin(a + b + c + d) sin c / sin(a + b + c)`. -/
theorem dist_BF_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    dist (T.points 1) (T.cevianPoint M 2) =
      2 * T.circumradius * Real.sin (angA T M + angB T M + angC T M + angD T M) *
        Real.sin (angC T M) / Real.sin (angA T M + angB T M + angC T M) := by
  have hadd := dist_eq_add_dist_of_angle_eq_pi
    (sbtw_cevianPoint_side T hM 2 0 1 (by decide) (by decide) (by decide)).angle₁₂₃_eq_pi
  have hsin := (sin_angle_sums_pos T hM).2.2.2.1.ne'
  have hid := sin_mul_sin_sub_sin_mul_sin (angA T M + angB T M) (angC T M) (angD T M)
  rw [dist_AB_eq T hM, dist_AF_eq T hM] at hadd
  rw [show angA T M + angB T M + angC T M + angD T M =
    (angA T M + angB T M) + angC T M + angD T M by ring]
  field_simp [hsin] at hadd ⊢; linear_combination 2 * T.circumradius * hid - hadd
/-- Side segment `AE = 2 R sin(c + d) sin a / sin(b + c + d)`. -/
theorem dist_AE_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    dist (T.points 0) (T.cevianPoint M 1) =
      2 * T.circumradius * Real.sin (angC T M + angD T M) * Real.sin (angA T M) /
        Real.sin (angB T M + angC T M + angD T M) := by
  have hlaw := law_sin (T.points 1) (T.cevianPoint M 1) (T.points 0)
  rw [angle_comm (T.points 1) (T.cevianPoint M 1) (T.points 0), angle_AEB_eq T hM,
    dist_comm (T.cevianPoint M 1) (T.points 0),
    angle_comm (T.points 0) (T.points 1) (T.cevianPoint M 1), angle_EBA_eq T hM,
    dist_AB_eq T hM] at hlaw
  apply (eq_div_iff (sin_angle_sums_pos T hM).2.2.2.2.1.ne').mpr; linarith
/-- Side segment `CE = 2 R sin(a + b + c + d) sin b / sin(b + c + d)`. -/
theorem dist_CE_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    dist (T.points 2) (T.cevianPoint M 1) =
      2 * T.circumradius * Real.sin (angA T M + angB T M + angC T M + angD T M) *
        Real.sin (angB T M) / Real.sin (angB T M + angC T M + angD T M) := by
  have hadd := dist_eq_add_dist_of_angle_eq_pi
    (sbtw_cevianPoint_side T hM 1 2 0 (by decide) (by decide) (by decide)).angle₁₂₃_eq_pi
  have hsin := (sin_angle_sums_pos T hM).2.2.2.2.1.ne'
  have hid := sin_mul_sin_sub_sin_mul_sin (angC T M + angD T M) (angB T M) (angA T M)
  rw [dist_comm (T.points 2) (T.points 0), dist_AC_eq T hM, dist_AE_eq T hM] at hadd
  rw [show angC T M + angD T M + angB T M = angB T M + angC T M + angD T M by ring,
    show angB T M + angA T M = angA T M + angB T M by ring,
    show angB T M + angC T M + angD T M + angA T M =
      (angC T M + angD T M) + angB T M + angA T M by ring] at hid
  rw [show angA T M + angB T M + angC T M + angD T M =
    (angC T M + angD T M) + angB T M + angA T M by ring]
  field_simp [hsin] at hadd ⊢; linear_combination 2 * T.circumradius * hid - hadd
/-- Cevian segment `MB = 2 R sin(a + b + c + d) sin c / sin(b + c)`. -/
theorem dist_MB_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    dist M (T.points 1) =
      2 * T.circumradius * Real.sin (angA T M + angB T M + angC T M + angD T M) *
        Real.sin (angC T M) / Real.sin (angB T M + angC T M) := by
  have hlaw := law_sin (T.points 2) M (T.points 1)
  rw [angle_comm (T.points 2) M (T.points 1), angle_BMC_eq T hM, Real.sin_pi_sub,
    angle_comm (T.points 1) (T.points 2) M, ← anglePCB_def, dist_BC_eq T hM] at hlaw
  apply (eq_div_iff (sin_angle_sums_pos T hM).2.2.1.ne').mpr; linarith
/-- Cevian segment `MC = 2 R sin(a + b + c + d) sin b / sin(b + c)`. -/
theorem dist_MC_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    dist M (T.points 2) =
      2 * T.circumradius * Real.sin (angA T M + angB T M + angC T M + angD T M) *
        Real.sin (angB T M) / Real.sin (angB T M + angC T M) := by
  have hlaw := law_sin (T.points 1) M (T.points 2)
  rw [angle_BMC_eq T hM, Real.sin_pi_sub, angle_comm (T.points 2) (T.points 1) M,
    ← anglePBC_def, dist_comm (T.points 2) (T.points 1), dist_BC_eq T hM] at hlaw
  apply (eq_div_iff (sin_angle_sums_pos T hM).2.2.1.ne').mpr; linarith
/-- Cevian segment `ME` in terms of `CE`: `ME = CE * sin d / sin(b + c)`. -/
theorem dist_ME_eq_mul_CE (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    dist M (T.cevianPoint M 1) =
      dist (T.points 2) (T.cevianPoint M 1) * Real.sin (angD T M) /
        Real.sin (angB T M + angC T M) := by
  have hlaw := law_sin (T.points 2) M (T.cevianPoint M 1)
  have hCEA := sbtw_cevianPoint_side T hM 1 2 0 (by decide) (by decide) (by decide)
  have hMCE : ∠ (T.cevianPoint M 1) (T.points 2) M = angD T M := by
    rw [anglePCA_def, angle_comm]; exact hCEA.angle_eq_right M
  rw [angle_comm (T.points 2) M _, angle_EMC_eq T hM, hMCE,
    dist_comm (T.cevianPoint M 1) (T.points 2)] at hlaw
  apply (eq_div_iff (sin_angle_sums_pos T hM).2.2.1.ne').mpr; linarith
/-- Cevian segment `ME = 2 R sin(a + b + c + d) sin b sin d / (sin(b + c + d) sin(b + c))`. -/
theorem dist_ME_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    dist M (T.cevianPoint M 1) =
      2 * T.circumradius * Real.sin (angA T M + angB T M + angC T M + angD T M) *
        Real.sin (angB T M) * Real.sin (angD T M) /
        (Real.sin (angB T M + angC T M + angD T M) * Real.sin (angB T M + angC T M)) := by
  rw [dist_ME_eq_mul_CE T hM, dist_CE_eq T hM]; ring
/-- Cevian segment `MF` in terms of `BF`: `MF = BF * sin a / sin(b + c)`. -/
theorem dist_MF_eq_mul_BF (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    dist M (T.cevianPoint M 2) =
      dist (T.points 1) (T.cevianPoint M 2) * Real.sin (angA T M) /
        Real.sin (angB T M + angC T M) := by
  have hlaw := law_sin (T.points 1) M (T.cevianPoint M 2)
  have hBFA := (sbtw_cevianPoint_side T hM 2 0 1 (by decide) (by decide) (by decide)).symm
  have hMBF : ∠ (T.cevianPoint M 2) (T.points 1) M = angA T M := by
    rw [anglePBA_def, angle_comm]; exact hBFA.angle_eq_right M
  rw [angle_comm (T.points 1) M _, angle_FMB_eq T hM, hMBF,
    dist_comm (T.cevianPoint M 2) (T.points 1)] at hlaw
  apply (eq_div_iff (sin_angle_sums_pos T hM).2.2.1.ne').mpr; linarith
/-- Cevian segment `MF = 2 R sin(a + b + c + d) sin c sin a / (sin(a + b + c) sin(b + c))`. -/
theorem dist_MF_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    dist M (T.cevianPoint M 2) =
      2 * T.circumradius * Real.sin (angA T M + angB T M + angC T M + angD T M) *
        Real.sin (angC T M) * Real.sin (angA T M) /
        (Real.sin (angA T M + angB T M + angC T M) * Real.sin (angB T M + angC T M)) := by
  rw [dist_MF_eq_mul_BF T hM, dist_BF_eq T hM]; ring

private lemma dist_cevianPoint_side_left (T : Affine.Triangle ℝ P) {M : P}
    (hM : M ∈ T.interior) (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    dist (T.points j) (T.cevianPoint M i) =
      (T.barycentricCoord M k / (1 - T.barycentricCoord M i)) *
        dist (T.points j) (T.points k) := by
  have hpos : 0 < T.barycentricCoord M k / (1 - T.barycentricCoord M i) :=
    div_pos (T.barycentricCoord_pos_of_mem_interior hM k)
      (sub_pos.mpr (T.barycentricCoord_lt_one_of_mem_interior hM i))
  rw [cevianPoint_eq_lineMap_side T hM i j k hij hik hjk, AffineMap.lineMap_apply,
    dist_comm, dist_eq_norm_vsub V, vadd_vsub, norm_smul, Real.norm_eq_abs, abs_of_pos hpos,
    dist_comm, dist_eq_norm_vsub V]

private lemma dist_cevianPoint_side_right (T : Affine.Triangle ℝ P) {M : P}
    (hM : M ∈ T.interior) (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    dist (T.points k) (T.cevianPoint M i) =
      (T.barycentricCoord M j / (1 - T.barycentricCoord M i)) *
        dist (T.points j) (T.points k) := by
  have hjk_sum := barycentricCoord_pair_eq T hM hij hik hjk
  have hne : T.barycentricCoord M j + T.barycentricCoord M k ≠ 0 := by
    have := T.barycentricCoord_pos_of_mem_interior hM j
    have := T.barycentricCoord_pos_of_mem_interior hM k; positivity
  have hadd := dist_eq_add_dist_of_angle_eq_pi
    (sbtw_cevianPoint_side T hM i j k hij hik hjk).angle₁₂₃_eq_pi
  rw [dist_cevianPoint_side_left T hM i j k hij hik hjk] at hadd
  rw [← hjk_sum] at hadd ⊢; field_simp [hne] at hadd ⊢; linarith

/-- Ceva segment formula `BD = BF * AE * BC / (BF * AE + AF * CE)`. -/
theorem dist_BD_eq_ceva (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    dist (T.points 1) (T.cevianPoint M 0) =
      dist (T.points 1) (T.cevianPoint M 2) * dist (T.points 0) (T.cevianPoint M 1) *
        dist (T.points 1) (T.points 2) /
        (dist (T.points 1) (T.cevianPoint M 2) * dist (T.points 0) (T.cevianPoint M 1) +
          dist (T.points 0) (T.cevianPoint M 2) * dist (T.points 2) (T.cevianPoint M 1)) := by
  set l0 := T.barycentricCoord M 0 with hl0_def
  set l1 := T.barycentricCoord M 1 with hl1_def
  set l2 := T.barycentricCoord M 2 with hl2_def
  have hsum : l0 + l1 + l2 = 1 := by
    simpa [Fin.sum_univ_three] using T.sum_barycentricCoord_eq_one
      (T.closedInterior_subset_affineSpan (T.interior_subset_closedInterior hM))
  have hl0 : 0 < l0 := T.barycentricCoord_pos_of_mem_interior hM 0
  have hl1 : 0 < l1 := T.barycentricCoord_pos_of_mem_interior hM 1
  have hl2 : 0 < l2 := T.barycentricCoord_pos_of_mem_interior hM 2
  have h10 : 1 - l0 = l1 + l2 := by linarith
  have h11 : 1 - l1 = l0 + l2 := by linarith
  have h12 : 1 - l2 = l0 + l1 := by linarith
  rw [dist_cevianPoint_side_left T hM 0 1 2 (by decide) (by decide) (by decide),
    dist_cevianPoint_side_right T hM 2 0 1 (by decide) (by decide) (by decide),
    dist_cevianPoint_side_right T hM 1 2 0 (by decide) (by decide) (by decide),
    dist_cevianPoint_side_left T hM 2 0 1 (by decide) (by decide) (by decide),
    dist_cevianPoint_side_left T hM 1 2 0 (by decide) (by decide) (by decide)]
  simp only [← hl0_def, ← hl1_def, ← hl2_def, h10, h11, h12]
  field_simp [hl0.ne', hl1.ne', hl2.ne', (add_pos hl1 hl2).ne', (add_pos hl0 hl2).ne',
    (add_pos hl0 hl1).ne',
    (dist_pos.mpr (T.independent.injective.ne (by decide : (0 : Fin 3) ≠ 1))).ne',
    (dist_pos.mpr (T.independent.injective.ne (by decide : (2 : Fin 3) ≠ 0))).ne']; ring
/-- Ceva segment formula `CD = AF * CE * BC / (BF * AE + AF * CE)`. -/
theorem dist_CD_eq_ceva (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    dist (T.points 2) (T.cevianPoint M 0) =
      dist (T.points 0) (T.cevianPoint M 2) * dist (T.points 2) (T.cevianPoint M 1) *
        dist (T.points 1) (T.points 2) /
        (dist (T.points 1) (T.cevianPoint M 2) * dist (T.points 0) (T.cevianPoint M 1) +
          dist (T.points 0) (T.cevianPoint M 2) * dist (T.points 2) (T.cevianPoint M 1)) := by
  have hadd := dist_eq_add_dist_of_angle_eq_pi
    (sbtw_cevianPoint_side T hM 0 1 2 (by decide) (by decide) (by decide)).angle₁₂₃_eq_pi
  have hden : 0 < dist (T.points 1) (T.cevianPoint M 2) * dist (T.points 0) (T.cevianPoint M 1) +
      dist (T.points 0) (T.cevianPoint M 2) * dist (T.points 2) (T.cevianPoint M 1) := by
    have hBF := dist_pos.mpr
      (sbtw_cevianPoint_side T hM 2 0 1 (by decide) (by decide) (by decide)).right_ne
    have hAE := dist_pos.mpr
      (sbtw_cevianPoint_side T hM 1 2 0 (by decide) (by decide) (by decide)).right_ne
    exact add_pos_of_pos_of_nonneg (mul_pos hBF hAE) (mul_nonneg dist_nonneg dist_nonneg)
  rw [dist_BD_eq_ceva T hM] at hadd; field_simp [hden.ne'] at hadd ⊢; linarith
/-- Base segment `BD` in terms of `T.circumradius` and `(a, b, c, d)`. -/
theorem dist_BD_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    dist (T.points 1) (T.cevianPoint M 0) =
      2 * T.circumradius * Real.sin (angA T M + angB T M + angC T M + angD T M) *
        (Real.sin (angA T M) * Real.sin (angC T M) * Real.sin (angC T M + angD T M)) /
        (Real.sin (angA T M + angB T M) * Real.sin (angC T M + angD T M) *
          Real.sin (angB T M + angC T M) - Real.sin (angB T M) * Real.sin (angC T M) *
            Real.sin (angA T M + angB T M + angC T M + angD T M)) := by
  obtain ⟨hab, hcd, _, habc, hbcd, habcd⟩ := sin_angle_sums_pos T hM
  have hden := sin_denom_ne_zero T hM; rw [← sin_denom_eq] at hden
  rw [← sin_denom_eq, dist_BD_eq_ceva T hM, dist_BF_eq T hM, dist_AE_eq T hM, dist_BC_eq T hM,
    dist_AF_eq T hM, dist_CE_eq T hM]
  field_simp [T.circumradius_pos.ne', hab.ne', hcd.ne', habc.ne', hbcd.ne', habcd.ne', hden]
/-- Base segment `CD` in terms of `T.circumradius` and `(a, b, c, d)`. -/
theorem dist_CD_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    dist (T.points 2) (T.cevianPoint M 0) =
      2 * T.circumradius * Real.sin (angA T M + angB T M + angC T M + angD T M) *
        (Real.sin (angB T M) * Real.sin (angD T M) * Real.sin (angA T M + angB T M)) /
        (Real.sin (angA T M + angB T M) * Real.sin (angC T M + angD T M) *
          Real.sin (angB T M + angC T M) - Real.sin (angB T M) * Real.sin (angC T M) *
            Real.sin (angA T M + angB T M + angC T M + angD T M)) := by
  obtain ⟨hab, hcd, _, habc, hbcd, habcd⟩ := sin_angle_sums_pos T hM
  have hden := sin_denom_ne_zero T hM; rw [← sin_denom_eq] at hden
  rw [← sin_denom_eq, dist_CD_eq_ceva T hM, dist_BF_eq T hM, dist_AE_eq T hM, dist_BC_eq T hM,
    dist_AF_eq T hM, dist_CE_eq T hM]
  field_simp [T.circumradius_pos.ne', hab.ne', hcd.ne', habc.ne', hbcd.ne', habcd.ne', hden]
/-- Law of cosines formula for `MA = dist M (T.points 0)`. -/
theorem dist_MA_eq_sqrt_law_cos (T : Affine.Triangle ℝ P) (M : P) :
    dist M (T.points 0) =
      Real.sqrt (dist (T.points 0) (T.points 1) ^ 2 + dist M (T.points 1) ^ 2 -
        2 * dist (T.points 0) (T.points 1) * dist M (T.points 1) * Real.cos (angA T M)) := by
  have hcos := law_cos M (T.points 1) (T.points 0)
  rw [← anglePBA_def, ← sq, ← sq, ← sq] at hcos
  have hsq : dist M (T.points 0) ^ 2 = dist (T.points 0) (T.points 1) ^ 2 +
      dist M (T.points 1) ^ 2 -
      2 * dist (T.points 0) (T.points 1) * dist M (T.points 1) * Real.cos (angA T M) := by linarith
  rw [← hsq, Real.sqrt_sq dist_nonneg]
/-- Cevian segment `MA` in terms of `T.circumradius` and `(a, b, c, d)`. -/
theorem dist_MA_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    dist M (T.points 0) =
      2 * T.circumradius * Real.sqrt
        ((Real.sin (angC T M + angD T M) * Real.sin (angB T M + angC T M) * Real.cos (angA T M) -
          Real.sin (angA T M + angB T M + angC T M + angD T M) * Real.sin (angC T M)) ^ 2 +
          (Real.sin (angC T M + angD T M) * Real.sin (angB T M + angC T M) *
            Real.sin (angA T M)) ^ 2) / Real.sin (angB T M + angC T M) := by
  have hbc : 0 < Real.sin (angB T M + angC T M) := (sin_angle_sums_pos T hM).2.2.1
  have hR : 0 ≤ 2 * T.circumradius := by linarith [T.circumradius_pos]
  rw [dist_MA_eq_sqrt_law_cos, dist_AB_eq T hM, dist_MB_eq T hM]
  set X := Real.sin (angC T M + angD T M) * Real.sin (angB T M + angC T M)
  set Y := Real.sin (angA T M + angB T M + angC T M + angD T M) * Real.sin (angC T M)
  have hrad : (2 * T.circumradius * Real.sin (angC T M + angD T M)) ^ 2 +
      (2 * T.circumradius * Real.sin (angA T M + angB T M + angC T M + angD T M) *
        Real.sin (angC T M) / Real.sin (angB T M + angC T M)) ^ 2 -
      2 * (2 * T.circumradius * Real.sin (angC T M + angD T M)) *
        (2 * T.circumradius * Real.sin (angA T M + angB T M + angC T M + angD T M) *
          Real.sin (angC T M) / Real.sin (angB T M + angC T M)) * Real.cos (angA T M) =
      (2 * T.circumradius / Real.sin (angB T M + angC T M)) ^ 2 *
        ((X * Real.cos (angA T M) - Y) ^ 2 + (X * Real.sin (angA T M)) ^ 2) := by
    rw [← law_cos_trig_sq X Y (angA T M)]; dsimp only [X, Y]; field_simp [hbc.ne']
  rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hR hbc.le)]; ring
/-- Menelaus segment formula `MD = MA * BD * CE / (BC * AE)`. -/
theorem dist_MD_eq_menelaus (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    dist M (T.cevianPoint M 0) =
      dist M (T.points 0) * dist (T.points 1) (T.cevianPoint M 0) *
        dist (T.points 2) (T.cevianPoint M 1) /
        (dist (T.points 1) (T.points 2) * dist (T.points 0) (T.cevianPoint M 1)) := by
  have hl0 := (T.barycentricCoord_pos_of_mem_interior hM 0).ne'
  have hl2 := (T.barycentricCoord_pos_of_mem_interior hM 2).ne'
  have h10 : 1 - T.barycentricCoord M 0 ≠ 0 :=
    sub_ne_zero.mpr (T.barycentricCoord_lt_one_of_mem_interior hM 0).ne'
  have h11 : 1 - T.barycentricCoord M 1 ≠ 0 :=
    sub_ne_zero.mpr (T.barycentricCoord_lt_one_of_mem_interior hM 1).ne'
  have hMA : dist M (T.points 0) ≠ 0 :=
    dist_ne_zero.mpr (sbtw_mem_interior_cevian T hM 0).right_ne.symm
  have hratio := PaperLib.Affine.Simplex.dist_cevianPoint_div_dist_point T hM 0
  rw [div_eq_iff hMA] at hratio
  rw [hratio, dist_cevianPoint_side_left T hM 0 1 2 (by decide) (by decide) (by decide),
    dist_cevianPoint_side_left T hM 1 2 0 (by decide) (by decide) (by decide),
    dist_cevianPoint_side_right T hM 1 2 0 (by decide) (by decide) (by decide)]
  field_simp [hl0, hl2, h10, h11,
    (dist_pos.mpr (T.independent.injective.ne (by decide : (1 : Fin 3) ≠ 2))).ne',
    (dist_pos.mpr (T.independent.injective.ne (by decide : (2 : Fin 3) ≠ 0))).ne']
/-- Cevian segment `MD` in terms of `MA` and `(a, b, c, d)`. -/
theorem dist_MD_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    dist M (T.cevianPoint M 0) =
      dist M (T.points 0) * (Real.sin (angB T M) * Real.sin (angC T M) *
        Real.sin (angA T M + angB T M + angC T M + angD T M)) /
        (Real.sin (angA T M + angB T M) * Real.sin (angC T M + angD T M) *
          Real.sin (angB T M + angC T M) - Real.sin (angB T M) * Real.sin (angC T M) *
            Real.sin (angA T M + angB T M + angC T M + angD T M)) := by
  obtain ⟨ha, _, hc, _⟩ := sin_single_angles_pos T hM
  obtain ⟨hab, hcd, _, _, hbcd, habcd⟩ := sin_angle_sums_pos T hM
  rw [dist_MD_eq_menelaus T hM, dist_BD_eq T hM, dist_CE_eq T hM, dist_BC_eq T hM,
    dist_AE_eq T hM]
  field_simp [T.circumradius_pos.ne', ha.ne', hc.ne', hab.ne', hcd.ne', hbcd.ne', habcd.ne',
    sin_denom_ne_zero T hM]

end SegmentLengths

section SubtriangleInvariants

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

local notation "angA" => anglePBA
local notation "angB" => anglePBC
local notation "angC" => anglePCB
local notation "angD" => anglePCA

/-- Semiperimeter `s_1 = (MB + MD + BD) / 2` of `T_1`. -/
theorem subSemiperimeter1_eq_half_sum (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    semiperimeter (cevianSubtriangle1 T hM) = (dist M (T.points 1) +
      dist M (T.cevianPoint M 0) + dist (T.points 1) (T.cevianPoint M 0)) / 2 := by
  obtain ⟨h0, h1, h2⟩ := cevianSubtriangle1_points T hM
  rw [semiperimeter_def, h0, h1, h2, dist_comm (T.points 1) M, dist_comm (T.cevianPoint M 0) _]
/-- Semiperimeter `s_2 = (MC + MD + CD) / 2` of `T_2`. -/
theorem subSemiperimeter2_eq_half_sum (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    semiperimeter (cevianSubtriangle2 T hM) = (dist M (T.points 2) +
      dist M (T.cevianPoint M 0) + dist (T.points 2) (T.cevianPoint M 0)) / 2 := by
  obtain ⟨h0, h1, h2⟩ := cevianSubtriangle2_points T hM
  rw [semiperimeter_def, h0, h1, h2, dist_comm _ M, dist_comm (T.cevianPoint M 0) _]; ring
/-- Semiperimeter `s_3 = (MC + ME + CE) / 2` of `T_3`. -/
theorem subSemiperimeter3_eq_half_sum (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    semiperimeter (cevianSubtriangle3 T hM) = (dist M (T.points 2) +
      dist M (T.cevianPoint M 1) + dist (T.points 2) (T.cevianPoint M 1)) / 2 := by
  obtain ⟨h0, h1, h2⟩ := cevianSubtriangle3_points T hM
  rw [semiperimeter_def, h0, h1, h2, dist_comm _ M, dist_comm (T.cevianPoint M 1) _]
/-- Semiperimeter `s_4 = (MA + ME + AE) / 2` of `T_4`. -/
theorem subSemiperimeter4_eq_half_sum (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    semiperimeter (cevianSubtriangle4 T hM) = (dist M (T.points 0) +
      dist M (T.cevianPoint M 1) + dist (T.points 0) (T.cevianPoint M 1)) / 2 := by
  obtain ⟨h0, h1, h2⟩ := cevianSubtriangle4_points T hM
  rw [semiperimeter_def, h0, h1, h2, dist_comm _ M, dist_comm (T.cevianPoint M 1) _]; ring
/-- Semiperimeter `s_5 = (MA + MF + AF) / 2` of `T_5`. -/
theorem subSemiperimeter5_eq_half_sum (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    semiperimeter (cevianSubtriangle5 T hM) = (dist M (T.points 0) +
      dist M (T.cevianPoint M 2) + dist (T.points 0) (T.cevianPoint M 2)) / 2 := by
  obtain ⟨h0, h1, h2⟩ := cevianSubtriangle5_points T hM
  rw [semiperimeter_def, h0, h1, h2, dist_comm _ M, dist_comm (T.cevianPoint M 2) _]
/-- Semiperimeter `s_6 = (MB + MF + BF) / 2` of `T_6`. -/
theorem subSemiperimeter6_eq_half_sum (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    semiperimeter (cevianSubtriangle6 T hM) = (dist M (T.points 1) +
      dist M (T.cevianPoint M 2) + dist (T.points 1) (T.cevianPoint M 2)) / 2 := by
  obtain ⟨h0, h1, h2⟩ := cevianSubtriangle6_points T hM
  rw [semiperimeter_def, h0, h1, h2, dist_comm _ M, dist_comm (T.cevianPoint M 2) _]; ring

/-- Area formula `K_1 = (1 / 2) * MB * BD * sin b` for `T_1`. -/
theorem subArea1_eq_mul_sin (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    (cevianSubtriangle1 T hM).volume =
      2⁻¹ * dist M (T.points 1) * dist (T.points 1) (T.cevianPoint M 0) * Real.sin (angB T M) := by
  obtain ⟨h0, h1, h2⟩ := cevianSubtriangle1_points T hM
  have hBD := sbtw_cevianPoint_side T hM 0 1 2 (by decide) (by decide) (by decide)
  rw [(cevianSubtriangle1 T hM).volume_eq_mul_sin (i₁ := 1) (i₂ := 0) (i₃ := 2)
    (by decide) (by decide) (by decide), h0, h1, h2, hBD.angle_eq_right M, ← anglePBC_def]
/-- Area formula `K_2 = (1 / 2) * MC * CD * sin c` for `T_2`. -/
theorem subArea2_eq_mul_sin (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    (cevianSubtriangle2 T hM).volume =
      2⁻¹ * dist M (T.points 2) * dist (T.points 2) (T.cevianPoint M 0) * Real.sin (angC T M) := by
  obtain ⟨h0, h1, h2⟩ := cevianSubtriangle2_points T hM
  have hCD := (sbtw_cevianPoint_side T hM 0 1 2 (by decide) (by decide) (by decide)).symm
  rw [(cevianSubtriangle2 T hM).volume_eq_mul_sin (i₁ := 0) (i₂ := 2) (i₃ := 1)
    (by decide) (by decide) (by decide), h0, h1, h2, hCD.angle_eq_right M, ← anglePCB_def]
/-- Area formula `K_3 = (1 / 2) * MC * CE * sin d` for `T_3`. -/
theorem subArea3_eq_mul_sin (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    (cevianSubtriangle3 T hM).volume =
      2⁻¹ * dist M (T.points 2) * dist (T.points 2) (T.cevianPoint M 1) * Real.sin (angD T M) := by
  obtain ⟨h0, h1, h2⟩ := cevianSubtriangle3_points T hM
  have hCE := sbtw_cevianPoint_side T hM 1 2 0 (by decide) (by decide) (by decide)
  rw [(cevianSubtriangle3 T hM).volume_eq_mul_sin (i₁ := 1) (i₂ := 0) (i₃ := 2)
    (by decide) (by decide) (by decide), h0, h1, h2, hCE.angle_eq_right M, ← anglePCA_def]
/-- Area formula `K_4 = (1 / 2) * ME * AE * sin(b + c + d)` for `T_4`. -/
theorem subArea4_eq_mul_sin (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    (cevianSubtriangle4 T hM).volume =
      2⁻¹ * dist M (T.cevianPoint M 1) * dist (T.points 0) (T.cevianPoint M 1) *
        Real.sin (angB T M + angC T M + angD T M) := by
  obtain ⟨h0, h1, h2⟩ := cevianSubtriangle4_points T hM
  rw [(cevianSubtriangle4 T hM).volume_eq_mul_sin (i₁ := 0) (i₂ := 1) (i₃ := 2)
    (by decide) (by decide) (by decide), h0, h1, h2,
    (sbtw_mem_interior_cevian T hM 1).angle_eq_left (T.points 0),
    angle_comm (T.points 1) (T.cevianPoint M 1) (T.points 0),
    dist_comm (T.cevianPoint M 1) (T.points 0), angle_AEB_eq T hM]
/-- Area formula `K_5 = (1 / 2) * MF * AF * sin(a + b + c)` for `T_5`. -/
theorem subArea5_eq_mul_sin (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    (cevianSubtriangle5 T hM).volume =
      2⁻¹ * dist M (T.cevianPoint M 2) * dist (T.points 0) (T.cevianPoint M 2) *
        Real.sin (angA T M + angB T M + angC T M) := by
  obtain ⟨h0, h1, h2⟩ := cevianSubtriangle5_points T hM
  rw [(cevianSubtriangle5 T hM).volume_eq_mul_sin (i₁ := 1) (i₂ := 2) (i₃ := 0)
    (by decide) (by decide) (by decide), h0, h1, h2,
    (sbtw_mem_interior_cevian T hM 2).angle_eq_left (T.points 0),
    angle_comm (T.points 2) (T.cevianPoint M 2) (T.points 0),
    dist_comm (T.cevianPoint M 2) (T.points 0), angle_AFC_eq T hM]
/-- Area formula `K_6 = (1 / 2) * MB * BF * sin a` for `T_6`. -/
theorem subArea6_eq_mul_sin (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    (cevianSubtriangle6 T hM).volume =
      2⁻¹ * dist M (T.points 1) * dist (T.points 1) (T.cevianPoint M 2) * Real.sin (angA T M) := by
  obtain ⟨h0, h1, h2⟩ := cevianSubtriangle6_points T hM
  have hBF := (sbtw_cevianPoint_side T hM 2 0 1 (by decide) (by decide) (by decide)).symm
  rw [(cevianSubtriangle6 T hM).volume_eq_mul_sin (i₁ := 0) (i₂ := 2) (i₃ := 1)
    (by decide) (by decide) (by decide), h0, h1, h2, hBF.angle_eq_right M, ← anglePBA_def]

/-- Closed-form trigonometric formula for the area `K_1` of `T_1`. -/
theorem subArea1_trig_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    (cevianSubtriangle1 T hM).volume =
      2 * T.circumradius ^ 2 * Real.sin (angA T M + angB T M + angC T M + angD T M) ^ 2 *
        Real.sin (angA T M) * Real.sin (angB T M) * Real.sin (angC T M) ^ 2 *
        Real.sin (angC T M + angD T M) /
        (Real.sin (angB T M + angC T M) * (Real.sin (angA T M + angB T M) *
          Real.sin (angC T M + angD T M) * Real.sin (angB T M + angC T M) -
          Real.sin (angB T M) * Real.sin (angC T M) *
            Real.sin (angA T M + angB T M + angC T M + angD T M))) := by
  rw [subArea1_eq_mul_sin T hM, dist_MB_eq T hM, dist_BD_eq T hM]
  field_simp [(sin_angle_sums_pos T hM).2.2.1.ne', sin_denom_ne_zero T hM]
/-- Closed-form trigonometric formula for the area `K_2` of `T_2`. -/
theorem subArea2_trig_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    (cevianSubtriangle2 T hM).volume =
      2 * T.circumradius ^ 2 * Real.sin (angA T M + angB T M + angC T M + angD T M) ^ 2 *
        Real.sin (angB T M) ^ 2 * Real.sin (angC T M) * Real.sin (angD T M) *
        Real.sin (angA T M + angB T M) /
        (Real.sin (angB T M + angC T M) * (Real.sin (angA T M + angB T M) *
          Real.sin (angC T M + angD T M) * Real.sin (angB T M + angC T M) -
          Real.sin (angB T M) * Real.sin (angC T M) *
            Real.sin (angA T M + angB T M + angC T M + angD T M))) := by
  rw [subArea2_eq_mul_sin T hM, dist_MC_eq T hM, dist_CD_eq T hM]
  field_simp [(sin_angle_sums_pos T hM).2.2.1.ne', sin_denom_ne_zero T hM]
/-- Closed-form trigonometric formula for the area `K_3` of `T_3`. -/
theorem subArea3_trig_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    (cevianSubtriangle3 T hM).volume =
      2 * T.circumradius ^ 2 * Real.sin (angA T M + angB T M + angC T M + angD T M) ^ 2 *
        Real.sin (angB T M) ^ 2 * Real.sin (angD T M) /
        (Real.sin (angB T M + angC T M) * Real.sin (angB T M + angC T M + angD T M)) := by
  rw [subArea3_eq_mul_sin T hM, dist_MC_eq T hM, dist_CE_eq T hM]; ring
/-- Closed-form trigonometric formula for the area `K_4` of `T_4`. -/
theorem subArea4_trig_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    (cevianSubtriangle4 T hM).volume =
      2 * T.circumradius ^ 2 * Real.sin (angA T M + angB T M + angC T M + angD T M) *
        Real.sin (angC T M + angD T M) * Real.sin (angA T M) * Real.sin (angB T M) *
        Real.sin (angD T M) /
        (Real.sin (angB T M + angC T M) * Real.sin (angB T M + angC T M + angD T M)) := by
  rw [subArea4_eq_mul_sin T hM, dist_ME_eq T hM, dist_AE_eq T hM]
  field_simp [(sin_angle_sums_pos T hM).2.2.2.2.1.ne']
/-- Closed-form trigonometric formula for the area `K_5` of `T_5`. -/
theorem subArea5_trig_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    (cevianSubtriangle5 T hM).volume =
      2 * T.circumradius ^ 2 * Real.sin (angA T M + angB T M + angC T M + angD T M) *
        Real.sin (angA T M + angB T M) * Real.sin (angA T M) * Real.sin (angC T M) *
        Real.sin (angD T M) /
        (Real.sin (angB T M + angC T M) * Real.sin (angA T M + angB T M + angC T M)) := by
  rw [subArea5_eq_mul_sin T hM, dist_MF_eq T hM, dist_AF_eq T hM]
  field_simp [(sin_angle_sums_pos T hM).2.2.2.1.ne']
/-- Closed-form trigonometric formula for the area `K_6` of `T_6`. -/
theorem subArea6_trig_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    (cevianSubtriangle6 T hM).volume =
      2 * T.circumradius ^ 2 * Real.sin (angA T M + angB T M + angC T M + angD T M) ^ 2 *
        Real.sin (angA T M) * Real.sin (angC T M) ^ 2 /
        (Real.sin (angB T M + angC T M) * Real.sin (angA T M + angB T M + angC T M)) := by
  rw [subArea6_eq_mul_sin T hM, dist_MB_eq T hM, dist_BF_eq T hM]; ring

/-- Inradius formula `r_1 = K_1 / s_1` for `T_1`. -/
theorem subInradius1_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    (cevianSubtriangle1 T hM).inradius =
      (cevianSubtriangle1 T hM).volume / semiperimeter (cevianSubtriangle1 T hM) :=
  inradius_eq_volume_div_semiperimeter _
/-- Inradius formula `r_2 = K_2 / s_2` for `T_2`. -/
theorem subInradius2_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    (cevianSubtriangle2 T hM).inradius =
      (cevianSubtriangle2 T hM).volume / semiperimeter (cevianSubtriangle2 T hM) :=
  inradius_eq_volume_div_semiperimeter _
/-- Inradius formula `r_3 = K_3 / s_3` for `T_3`. -/
theorem subInradius3_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    (cevianSubtriangle3 T hM).inradius =
      (cevianSubtriangle3 T hM).volume / semiperimeter (cevianSubtriangle3 T hM) :=
  inradius_eq_volume_div_semiperimeter _
/-- Inradius formula `r_4 = K_4 / s_4` for `T_4`. -/
theorem subInradius4_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    (cevianSubtriangle4 T hM).inradius =
      (cevianSubtriangle4 T hM).volume / semiperimeter (cevianSubtriangle4 T hM) :=
  inradius_eq_volume_div_semiperimeter _
/-- Inradius formula `r_5 = K_5 / s_5` for `T_5`. -/
theorem subInradius5_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    (cevianSubtriangle5 T hM).inradius =
      (cevianSubtriangle5 T hM).volume / semiperimeter (cevianSubtriangle5 T hM) :=
  inradius_eq_volume_div_semiperimeter _
/-- Inradius formula `r_6 = K_6 / s_6` for `T_6`. -/
theorem subInradius6_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    (cevianSubtriangle6 T hM).inradius =
      (cevianSubtriangle6 T hM).volume / semiperimeter (cevianSubtriangle6 T hM) :=
  inradius_eq_volume_div_semiperimeter _

/-- Reciprocal inradius formula `1 / r_1 = s_1 / K_1` for `T_1`. -/
theorem inv_subInradius1_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    1 / (cevianSubtriangle1 T hM).inradius =
      semiperimeter (cevianSubtriangle1 T hM) / (cevianSubtriangle1 T hM).volume := by
  rw [one_div]; exact inv_inradius_eq_semiperimeter_div_volume _
/-- Reciprocal inradius formula `1 / r_2 = s_2 / K_2` for `T_2`. -/
theorem inv_subInradius2_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    1 / (cevianSubtriangle2 T hM).inradius =
      semiperimeter (cevianSubtriangle2 T hM) / (cevianSubtriangle2 T hM).volume := by
  rw [one_div]; exact inv_inradius_eq_semiperimeter_div_volume _
/-- Reciprocal inradius formula `1 / r_3 = s_3 / K_3` for `T_3`. -/
theorem inv_subInradius3_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    1 / (cevianSubtriangle3 T hM).inradius =
      semiperimeter (cevianSubtriangle3 T hM) / (cevianSubtriangle3 T hM).volume := by
  rw [one_div]; exact inv_inradius_eq_semiperimeter_div_volume _
/-- Reciprocal inradius formula `1 / r_4 = s_4 / K_4` for `T_4`. -/
theorem inv_subInradius4_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    1 / (cevianSubtriangle4 T hM).inradius =
      semiperimeter (cevianSubtriangle4 T hM) / (cevianSubtriangle4 T hM).volume := by
  rw [one_div]; exact inv_inradius_eq_semiperimeter_div_volume _
/-- Reciprocal inradius formula `1 / r_5 = s_5 / K_5` for `T_5`. -/
theorem inv_subInradius5_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    1 / (cevianSubtriangle5 T hM).inradius =
      semiperimeter (cevianSubtriangle5 T hM) / (cevianSubtriangle5 T hM).volume := by
  rw [one_div]; exact inv_inradius_eq_semiperimeter_div_volume _
/-- Reciprocal inradius formula `1 / r_6 = s_6 / K_6` for `T_6`. -/
theorem inv_subInradius6_eq (T : Affine.Triangle ℝ P) {M : P} (hM : M ∈ T.interior) :
    1 / (cevianSubtriangle6 T hM).inradius =
      semiperimeter (cevianSubtriangle6 T hM) / (cevianSubtriangle6 T hM).volume := by
  rw [one_div]; exact inv_inradius_eq_semiperimeter_div_volume _

end SubtriangleInvariants

end Papers.arxiv_1908_02151
