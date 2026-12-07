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
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Non-Maximality at the Center Counterexamples for ACH Functional Depth

This module proves that for every `1 ≤ J`, neither the degree-`J` population ACH depth
`achDepth J` nor the average population ACH depth `avgAchDepth J` satisfies maximality at the
center of symmetry `IsMaximalAtCenterDepth` (Proposition 3.1, Appendix A.5.1,
`Robust_FSD_arxiv.tex:227,537-554` of Staerman, Mozharovskyi, and Clémençon, `arXiv:1910.04085v2`):

- `not_isMaximalAtCenterDepth_achDepth` and `not_isMaximalAtCenterDepth_achDepth_two`
- `not_isMaximalAtCenterDepth_avgAchDepth` and `not_isMaximalAtCenterDepth_avgAchDepth_two`

Both results are witnessed by non-atomic (`NullSingletonClass`) probability distributions
(`symmWProb` at `J = 2`, and `symmWProbWith ε` for general `1 ≤ J`) on `Curve` that are centrally
symmetric around `0` (`IsPointSymmetricAround · 0`) yet achieve strictly greater depth at the
W-shaped curve `wCurve` than at `0`.

## Source correspondence

Source: `Robust_FSD_arxiv.tex` (`arXiv:1910.04085v2`).

- Proposition 3.1, Appendix A.5.1 (`Maximality at the center`,
  `Robust_FSD_arxiv.tex:227,537-554`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open Filter Finset MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_1910_04085

/-! ### W-Shaped Curve and Piecewise Convex Envelope -/

private noncomputable def wCurve : Curve where
  toFun t := 1 / 2 + abs (1 - 4 * |(t : ℝ) - 1 / 2|) / 2
  continuous_toFun := continuous_const.add
    (((continuous_const.sub (continuous_const.mul
      (continuous_subtype_val.sub continuous_const).abs)).abs).div_const 2)

@[simp]
private lemma wCurve_apply (t : Set.Icc (0 : ℝ) 1) :
    wCurve t = 1 / 2 + abs (1 - 4 * |(t : ℝ) - 1 / 2|) / 2 :=
  rfl

private noncomputable def loW (t : ℝ) : ℝ := max (1 - 2 * t) (max (1 / 2) (2 * t - 1))

private lemma convexOn_Icc_loW : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) loW := by
  have haff (m q : ℝ) : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t ↦ m * t + q) :=
    ⟨convex_Icc 0 1, fun t₁ _ t₂ _ a b _ _ hab ↦ le_of_eq (by
      simp only [smul_eq_mul]
      calc m * (a * t₁ + b * t₂) + q
          = m * (a * t₁ + b * t₂) + (a + b) * q := by rw [hab, one_mul]
        _ = a * (m * t₁ + q) + b * (m * t₂ + q) := by ring)⟩
  have hfun : loW =
      ((fun t ↦ (-2) * t + 1) ⊔ ((fun _ ↦ (1 / 2 : ℝ)) ⊔ (fun t ↦ 2 * t + (-1)))) := by
    ext t
    change max (1 - 2 * t) (max (1 / 2) (2 * t - 1)) =
      max ((-2) * t + 1) (max (1 / 2) (2 * t + (-1)))
    ring_nf
  rw [hfun]
  exact (haff (-2) 1).sup ((convexOn_const (1 / 2) (convex_Icc 0 1)).sup (haff 2 (-1)))

private lemma continuous_loW : Continuous loW :=
  ((continuous_const.sub (continuous_const.mul continuous_id)).max
    (continuous_const.max ((continuous_const.mul continuous_id).sub continuous_const)))

private lemma loW_le_wCurve (t : Set.Icc (0 : ℝ) 1) : loW (t : ℝ) ≤ wCurve t := by
  have h1 : 1 / 2 - (t : ℝ) ≤ |(t : ℝ) - 1 / 2| := by
    rw [← neg_sub (t : ℝ) (1 / 2)]
    exact neg_le_abs _
  have h2 : (t : ℝ) - 1 / 2 ≤ |(t : ℝ) - 1 / 2| := le_abs_self _
  have h3 : 4 * |(t : ℝ) - 1 / 2| - 1 ≤ abs (1 - 4 * |(t : ℝ) - 1 / 2|) := by
    rw [← neg_sub 1 (4 * |(t : ℝ) - 1 / 2|)]
    exact neg_le_abs _
  refine max_le ?_ (max_le ?_ ?_) <;> simp only [wCurve_apply]
  · linarith
  · linarith [abs_nonneg (1 - 4 * |(t : ℝ) - 1 / 2|)]
  · linarith

private lemma wCurve_le_one (t : Set.Icc (0 : ℝ) 1) : wCurve t ≤ 1 := by
  have ht : |(t : ℝ) - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  have h0 : 0 ≤ |(t : ℝ) - 1 / 2| := abs_nonneg _
  have habs : abs (1 - 4 * |(t : ℝ) - 1 / 2|) ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  simp only [wCurve_apply]
  linarith

private lemma loW_le_one {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : loW t ≤ 1 :=
  max_le (by linarith [ht.1]) (max_le (by norm_num) (by linarith [ht.2]))

private lemma integral_Icc_one_sub_loW :
    ∫ t in Set.Icc (0 : ℝ) 1, (1 - loW t) = 3 / 8 := by
  let f : ℝ → ℝ := fun t ↦ 1 - loW t
  have hf_cont : Continuous f := continuous_const.sub continuous_loW
  have h01 : ∫ t in (0 : ℝ)..(1 / 4), f t =
      (2 * ((1 / 4) * (1 / 4) / 2) + 0 * (1 / 4)) - (2 * (0 * 0 / 2) + 0 * 0) := by
    refine intervalIntegral_eq_of_eqOn (by norm_num) fun t ht ↦ ?_
    have hm1 : max (1 / 2 : ℝ) (2 * t - 1) ≤ 1 - 2 * t := max_le (by linarith [ht.2])
      (by linarith [ht.2])
    simp only [f, loW, max_eq_left hm1]
    ring
  have h13 : ∫ t in (1 / 4 : ℝ)..(3 / 4), f t =
      (0 * ((3 / 4) * (3 / 4) / 2) + (1 / 2) * (3 / 4)) -
      (0 * ((1 / 4) * (1 / 4) / 2) + (1 / 2) * (1 / 4)) := by
    refine intervalIntegral_eq_of_eqOn (by norm_num) fun t ht ↦ ?_
    have hm1 : (2 * t - 1 : ℝ) ≤ 1 / 2 := by linarith [ht.2]
    have hm2 : (1 - 2 * t : ℝ) ≤ 1 / 2 := by linarith [ht.1]
    simp only [f, loW, max_eq_left hm1, max_eq_right hm2]
    ring
  have h34 : ∫ t in (3 / 4 : ℝ)..1, f t =
      (-2 * (1 * 1 / 2) + 2 * 1) - (-2 * ((3 / 4) * (3 / 4) / 2) + 2 * (3 / 4)) := by
    refine intervalIntegral_eq_of_eqOn (by norm_num) fun t ht ↦ ?_
    have hm1 : (1 / 2 : ℝ) ≤ 2 * t - 1 := by linarith [ht.1]
    have hm2 : 1 - 2 * t ≤ 2 * t - 1 := by linarith [ht.1]
    simp only [f, loW, max_eq_right hm1, max_eq_right hm2]
    ring
  have hadj1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf_cont.continuousOn.intervalIntegrable (a := (0 : ℝ)) (b := 1 / 4))
    (hf_cont.continuousOn.intervalIntegrable (a := (1 / 4 : ℝ)) (b := 3 / 4))
  have hadj2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf_cont.continuousOn.intervalIntegrable (a := (0 : ℝ)) (b := 3 / 4))
    (hf_cont.continuousOn.intervalIntegrable (a := (3 / 4 : ℝ)) (b := 1))
  change ∫ t in Set.Icc (0 : ℝ) 1, f t = 3 / 8
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← hadj2, ← hadj1, h01, h13, h34]
  norm_num

private lemma volumeReal_wUpper_le {j : ℕ} (hj : 1 ≤ j) (xs : Fin j → Curve) {δ₁ δ₂ : ℝ}
    (hxs : ∀ k : Fin j, ∃ δ, δ₁ ≤ δ ∧ δ ≤ δ₂ ∧
      ∀ t : Set.Icc (0 : ℝ) 1, xs k t = wCurve t + δ) :
    volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) ≤
      3 / 8 + (δ₂ - δ₁) := by
  let lo : ℝ → ℝ := fun t ↦ loW t + δ₁
  let hi : ℝ → ℝ := fun _ ↦ 1 + δ₂
  have hlo_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) lo :=
    convexOn_Icc_loW.add (convexOn_const δ₁ (convex_Icc 0 1))
  have hle : volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) ≤
      ∫ t in Set.Icc (0 : ℝ) 1, (hi t - lo t) := by
    refine volumeReal_hullGraphBody_le_integral hj xs
      (continuous_loW.add continuous_const).measurable
      measurable_const hlo_conv (concaveOn_const (1 + δ₂) (convex_Icc 0 1)) ?_ ?_
      (continuous_loW.add continuous_const).continuousOn.integrableOn_Icc
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
    · intro k t
      obtain ⟨δ, h1, _, hk⟩ := hxs k
      dsimp only [lo]
      linarith [loW_le_wCurve t, hk t]
    · intro k t
      obtain ⟨δ, _, h2, hk⟩ := hxs k
      dsimp only [hi]
      linarith [wCurve_le_one t, hk t]
  have hint : ∫ t in Set.Icc (0 : ℝ) 1, (hi t - lo t) = 3 / 8 + (δ₂ - δ₁) := by
    have hfun : (fun t : ℝ ↦ hi t - lo t) = fun t ↦ (1 - loW t) + (δ₂ - δ₁) := by
      ext t
      dsimp only [lo, hi]
      ring
    rw [hfun, integral_add (f := fun t ↦ 1 - loW t) (g := fun _ ↦ δ₂ - δ₁)
      (continuous_const.sub continuous_loW).continuousOn.integrableOn_Icc
      (integrableOn_const (hs := measure_Icc_lt_top.ne)), integral_Icc_one_sub_loW]
    simp
  exact hle.trans_eq hint

private lemma volumeReal_wLower_le {j : ℕ} (hj : 1 ≤ j) (xs : Fin j → Curve) {δ₁ δ₂ : ℝ}
    (hxs : ∀ k : Fin j, ∃ δ, δ₁ ≤ δ ∧ δ ≤ δ₂ ∧
      ∀ t : Set.Icc (0 : ℝ) 1, xs k t = -(wCurve t + δ)) :
    volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) ≤
      3 / 8 + (δ₂ - δ₁) := by
  let lo : ℝ → ℝ := fun _ ↦ -1 - δ₂
  let hi : ℝ → ℝ := fun t ↦ -loW t - δ₁
  have hhi_conc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) hi := by
    refine ⟨convex_Icc 0 1, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
    simp only [hi, smul_eq_mul]
    have hpt : loW (a * t₁ + b * t₂) ≤ a * loW t₁ + b * loW t₂ := by
      simpa only [smul_eq_mul] using convexOn_Icc_loW.2 ht₁ ht₂ ha hb hab
    calc a * (-loW t₁ - δ₁) + b * (-loW t₂ - δ₁)
        = -(a * loW t₁ + b * loW t₂) - (a + b) * δ₁ := by ring
      _ ≤ -loW (a * t₁ + b * t₂) - (a + b) * δ₁ := sub_le_sub_right (neg_le_neg hpt) _
      _ = -loW (a * t₁ + b * t₂) - δ₁ := by rw [hab, one_mul]
  have hle : volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) ≤
      ∫ t in Set.Icc (0 : ℝ) 1, (hi t - lo t) := by
    refine volumeReal_hullGraphBody_le_integral hj xs measurable_const
      (continuous_loW.neg.sub continuous_const).measurable
      (convexOn_const (-1 - δ₂) (convex_Icc 0 1)) hhi_conc ?_ ?_
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (continuous_loW.neg.sub continuous_const).continuousOn.integrableOn_Icc
    · intro k t
      obtain ⟨δ, _, h2, hk⟩ := hxs k
      dsimp only [lo]
      linarith [wCurve_le_one t, hk t]
    · intro k t
      obtain ⟨δ, h1, _, hk⟩ := hxs k
      dsimp only [hi]
      linarith [loW_le_wCurve t, hk t]
  have hint : ∫ t in Set.Icc (0 : ℝ) 1, (hi t - lo t) = 3 / 8 + (δ₂ - δ₁) := by
    have hfun : (fun t : ℝ ↦ hi t - lo t) = fun t ↦ (1 - loW t) + (δ₂ - δ₁) := by
      ext t
      dsimp only [lo, hi]
      ring
    rw [hfun, integral_add (f := fun t ↦ 1 - loW t) (g := fun _ ↦ δ₂ - δ₁)
      (continuous_const.sub continuous_loW).continuousOn.integrableOn_Icc
      (integrableOn_const (hs := measure_Icc_lt_top.ne)), integral_Icc_one_sub_loW]
    simp
  exact hle.trans_eq hint

private lemma loW_affine_mem_convexHull {S : Set (EuclideanSpace ℝ (Fin 2))}
    {y0 y1 : ℝ} (h0 : planePt 0 y0 ∈ convexHull ℝ S)
    (h14 : planePt (1 / 4) y1 ∈ convexHull ℝ S)
    (h34 : planePt (3 / 4) y1 ∈ convexHull ℝ S)
    (h1 : planePt 1 y0 ∈ convexHull ℝ S)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    planePt t (y1 + (y0 - y1) * (2 * loW t - 1)) ∈ convexHull ℝ S := by
  rcases le_total t (1 / 4) with ht14 | ht14
  · have hm : max (1 / 2 : ℝ) (2 * t - 1) ≤ 1 - 2 * t := max_le (by linarith) (by linarith)
    have hseg := planePt_seg_mem_convexHull (by linarith : 0 ≤ 4 * t)
      (by linarith : 4 * t ≤ 1) h0 h14
    convert hseg using 2
    · ring
    · simp only [loW, max_eq_left hm]; ring
  · rcases le_total t (3 / 4) with ht34 | ht34
    · have hm1 : (2 * t - 1 : ℝ) ≤ 1 / 2 := by linarith
      have hm2 : (1 - 2 * t : ℝ) ≤ 1 / 2 := by linarith
      have hseg := planePt_seg_mem_convexHull (by linarith : 0 ≤ 2 * (t - 1 / 4))
        (by linarith : 2 * (t - 1 / 4) ≤ 1) h14 h34
      convert hseg using 2
      · ring
      · simp only [loW, max_eq_left hm1, max_eq_right hm2]; ring
    · have hm1 : (1 / 2 : ℝ) ≤ 2 * t - 1 := by linarith
      have hm2 : (1 - 2 * t : ℝ) ≤ 2 * t - 1 := by linarith
      have hseg := planePt_seg_mem_convexHull (by linarith : 0 ≤ 4 * (t - 3 / 4))
        (by linarith : 4 * (t - 3 / 4) ≤ 1) h34 h1
      convert hseg using 2
      · ring
      · simp only [loW, max_eq_right hm1, max_eq_right hm2]; ring

private lemma le_volumeReal_wUpper {j : ℕ} (hj : 1 ≤ j) (xs : Fin j → Curve) (k : Fin j) (δ : ℝ)
    (hk : ∀ t : Set.Icc (0 : ℝ) 1, xs k t = wCurve t + δ) :
    3 / 8 ≤ volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) := by
  have h0 : planePt 0 (1 + δ) ∈ convexHull ℝ (hullGraphSet xs) :=
    planePt_mem_convexHull_hullGraphSet xs k ⟨0, left_mem_Icc.mpr zero_le_one⟩ rfl
      (by rw [hk]; simp; norm_num)
  have h14 : planePt (1 / 4) (1 / 2 + δ) ∈ convexHull ℝ (hullGraphSet xs) :=
    planePt_mem_convexHull_hullGraphSet xs k ⟨1 / 4, by norm_num⟩ rfl
      (by rw [hk]; simp; norm_num)
  have h34 : planePt (3 / 4) (1 / 2 + δ) ∈ convexHull ℝ (hullGraphSet xs) :=
    planePt_mem_convexHull_hullGraphSet xs k ⟨3 / 4, by norm_num⟩ rfl
      (by rw [hk]; simp; norm_num)
  have h1 : planePt 1 (1 + δ) ∈ convexHull ℝ (hullGraphSet xs) :=
    planePt_mem_convexHull_hullGraphSet xs k ⟨1, right_mem_Icc.mpr zero_le_one⟩ rfl
      (by rw [hk]; simp; norm_num)
  let R : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ loW (p 0) + δ ≤ p 1 ∧ p 1 ≤ 1 + δ}
  have hsub : R ⊆ (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) := by
    dsimp only [R]
    refine verticalBand_subset_hullGraphBody hj xs
      (lo := fun t ↦ loW t + δ) (hi := fun _ ↦ 1 + δ) ?_ ?_
    · rintro t ⟨ht0, ht1⟩
      have hmem := loW_affine_mem_convexHull h0 h14 h34 h1 ht0 ht1
      convert hmem using 2; ring
    · rintro t ⟨ht0, ht1⟩
      have hseg := planePt_seg_mem_convexHull ht0 ht1 h0 h1
      convert hseg using 2 <;> ring
  have hvol_R : volume.real R = 3 / 8 := by
    have hvol_eq : volume.real {p : EuclideanSpace ℝ (Fin 2) |
        p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ loW (p 0) + δ ≤ p 1 ∧ p 1 ≤ 1 + δ} = 3 / 8 := by
      rw [EuclideanSpace.volumeReal_region_Icc (lo := fun t ↦ loW t + δ) (hi := fun _ ↦ 1 + δ)
        (continuous_loW.add continuous_const).measurable measurable_const
        (fun t ht ↦ by linarith [loW_le_one ht])
        (continuous_loW.add continuous_const).continuousOn.integrableOn_Icc
        (integrableOn_const (hs := measure_Icc_lt_top.ne))]
      have hfun : (fun t : ℝ ↦ (1 + δ) - (loW t + δ)) = fun t ↦ 1 - loW t := by ext t; ring
      rw [hfun, integral_Icc_one_sub_loW]
    exact hvol_eq
  exact hvol_R ▸ measureReal_mono hsub (hullGraphBody hj xs).isCompact.measure_ne_top

private lemma le_volumeReal_wLower {j : ℕ} (hj : 1 ≤ j) (xs : Fin j → Curve) (k : Fin j) (δ : ℝ)
    (hk : ∀ t : Set.Icc (0 : ℝ) 1, xs k t = -(wCurve t + δ)) :
    3 / 8 ≤ volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) := by
  have h0 : planePt 0 (-1 - δ) ∈ convexHull ℝ (hullGraphSet xs) :=
    planePt_mem_convexHull_hullGraphSet xs k ⟨0, left_mem_Icc.mpr zero_le_one⟩ rfl
      (by rw [hk]; simp [wCurve_apply]; norm_num; ring)
  have h14 : planePt (1 / 4) (-1 / 2 - δ) ∈ convexHull ℝ (hullGraphSet xs) :=
    planePt_mem_convexHull_hullGraphSet xs k ⟨1 / 4, by norm_num⟩ rfl
      (by rw [hk]; simp [wCurve_apply]; norm_num; ring)
  have h34 : planePt (3 / 4) (-1 / 2 - δ) ∈ convexHull ℝ (hullGraphSet xs) :=
    planePt_mem_convexHull_hullGraphSet xs k ⟨3 / 4, by norm_num⟩ rfl
      (by rw [hk]; simp [wCurve_apply]; norm_num; ring)
  have h1 : planePt 1 (-1 - δ) ∈ convexHull ℝ (hullGraphSet xs) :=
    planePt_mem_convexHull_hullGraphSet xs k ⟨1, right_mem_Icc.mpr zero_le_one⟩ rfl
      (by rw [hk]; simp [wCurve_apply]; norm_num; ring)
  let R : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ -1 - δ ≤ p 1 ∧ p 1 ≤ -loW (p 0) - δ}
  have hsub : R ⊆ (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) := by
    dsimp only [R]
    refine verticalBand_subset_hullGraphBody hj xs
      (lo := fun _ ↦ -1 - δ) (hi := fun t ↦ -loW t - δ) ?_ ?_
    · rintro t ⟨ht0, ht1⟩
      have hseg := planePt_seg_mem_convexHull ht0 ht1 h0 h1
      convert hseg using 2 <;> ring
    · rintro t ⟨ht0, ht1⟩
      have hmem := loW_affine_mem_convexHull h0 h14 h34 h1 ht0 ht1
      convert hmem using 2; ring
  have hvol_R : volume.real R = 3 / 8 := by
    have hvol_eq : volume.real {p : EuclideanSpace ℝ (Fin 2) |
        p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ -1 - δ ≤ p 1 ∧ p 1 ≤ -loW (p 0) - δ} = 3 / 8 := by
      rw [EuclideanSpace.volumeReal_region_Icc (lo := fun _ ↦ -1 - δ) (hi := fun t ↦ -loW t - δ)
        measurable_const (continuous_loW.neg.sub continuous_const).measurable
        (fun t ht ↦ by linarith [loW_le_one ht])
        (integrableOn_const (hs := measure_Icc_lt_top.ne))
        (continuous_loW.neg.sub continuous_const).continuousOn.integrableOn_Icc]
      have hfun : (fun t : ℝ ↦ (-loW t - δ) - (-1 - δ)) = fun t ↦ 1 - loW t := by ext t; ring
      rw [hfun, integral_Icc_one_sub_loW]
    exact hvol_eq
  exact hvol_R ▸ measureReal_mono hsub (hullGraphBody hj xs).isCompact.measure_ne_top

/-! ### Uniform `[0, 1]` Split-Integral Helpers -/

private lemma uniformIcc01_null_half :
    (uniformIccProb 0 1 zero_lt_one : Measure ℝ)
      {u | u ∉ Set.Ico (0 : ℝ) (1 / 2) ∧ u ∉ Set.Ioc (1 / 2 : ℝ) 1} = 0 := by
  have hsub : {u | u ∉ Set.Ico (0 : ℝ) (1 / 2) ∧ u ∉ Set.Ioc (1 / 2 : ℝ) 1} ∩ Set.Icc (0 : ℝ) 1 ⊆
      {(1 / 2 : ℝ)} := by
    intro u ⟨⟨hu0, hu1⟩, huIcc⟩
    rw [Set.mem_singleton_iff]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hu0 ⟨huIcc.1, hlt⟩
    · exact hu1 ⟨hgt, huIcc.2⟩
  rw [uniformIccProb_apply zero_lt_one, measure_mono_null hsub (measure_singleton _), mul_zero]

private lemma uniformIcc01_half_left :
    (uniformIccProb 0 1 zero_lt_one : Measure ℝ) (Set.Ico 0 (1 / 2)) = ENNReal.ofReal (1 / 2) := by
  have hinter : Set.Ico (0 : ℝ) (1 / 2) ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 (1 / 2) :=
    Set.inter_eq_left.mpr fun u hu ↦ ⟨hu.1, by linarith [hu.2]⟩
  rw [uniformIccProb_apply zero_lt_one, hinter, Real.volume_Ico]
  norm_num

private lemma uniformIcc01_half_right :
    (uniformIccProb 0 1 zero_lt_one : Measure ℝ) (Set.Ioc (1 / 2) 1) = ENNReal.ofReal (1 / 2) := by
  have hinter : Set.Ioc (1 / 2 : ℝ) 1 ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc (1 / 2) 1 :=
    Set.inter_eq_left.mpr fun u hu ↦ ⟨by linarith [hu.1], hu.2⟩
  rw [uniformIccProb_apply zero_lt_one, hinter, Real.volume_Ioc]
  norm_num

private lemma integrable_uniformIcc_const {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (s : Set ℝ) (hs : MeasurableSet s) (c : ℝ) :
    Integrable (s.indicator (fun _ ↦ c)) μ :=
  (integrable_indicator_iff hs).mpr (integrable_const c).integrableOn

private lemma integral_uniformIcc01_le_of_split {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ u : ℝ, 0 ≤ f u) (hf_le : ∀ u : ℝ, f u ≤ 1) {c₀ c₁ : ℝ}
    (hc0 : ∀ u ∈ Set.Ico (0 : ℝ) (1 / 2), f u ≤ c₀)
    (hc1 : ∀ u ∈ Set.Ioc (1 / 2 : ℝ) 1, f u ≤ c₁) :
    ∫ u : ℝ, f u ∂(uniformIccProb 0 1 zero_lt_one : Measure ℝ) ≤ (c₀ + c₁) / 2 := by
  let μ : Measure ℝ := (uniformIccProb 0 1 zero_lt_one : Measure ℝ)
  let A₀ : Set ℝ := Set.Ico 0 (1 / 2)
  let A₁ : Set ℝ := Set.Ioc (1 / 2) 1
  let E : Set ℝ := {u | u ∉ A₀ ∧ u ∉ A₁}
  have hE_meas : MeasurableSet E := measurableSet_Ico.compl.inter measurableSet_Ioc.compl
  let g : ℝ → ℝ := fun u ↦
    A₀.indicator (fun _ ↦ c₀) u + A₁.indicator (fun _ ↦ c₁) u + E.indicator (fun _ ↦ 1) u
  have hfg : ∀ u : ℝ, f u ≤ g u := fun u ↦ by
    by_cases hu0 : u ∈ A₀
    · have hu1 : u ∉ A₁ := fun h ↦ by linarith [hu0.2, h.1]
      have huE : u ∉ E := fun h ↦ h.1 hu0
      simp only [g, Set.indicator_of_mem hu0, Set.indicator_of_notMem hu1,
        Set.indicator_of_notMem huE, add_zero]
      exact hc0 u hu0
    · by_cases hu1 : u ∈ A₁
      · have huE : u ∉ E := fun h ↦ h.2 hu1
        simp only [g, Set.indicator_of_notMem hu0, Set.indicator_of_mem hu1,
          Set.indicator_of_notMem huE, zero_add, add_zero]
        exact hc1 u hu1
      · have huE : u ∈ E := ⟨hu0, hu1⟩
        simp only [g, Set.indicator_of_notMem hu0, Set.indicator_of_notMem hu1,
          Set.indicator_of_mem huE, zero_add]
        exact hf_le u
  have hint_f : Integrable f μ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [hf_nonneg u], hf_le u⟩)
  have hint_0 := integrable_uniformIcc_const (μ := μ) A₀ measurableSet_Ico c₀
  have hint_1 := integrable_uniformIcc_const (μ := μ) A₁ measurableSet_Ioc c₁
  have hint_E := integrable_uniformIcc_const (μ := μ) E hE_meas (1 : ℝ)
  have hmono : ∫ u, f u ∂μ ≤
      ∫ u, ((A₀.indicator (fun _ ↦ c₀) u + A₁.indicator (fun _ ↦ c₁) u) +
        E.indicator (fun _ ↦ 1) u) ∂μ :=
    integral_mono hint_f ((hint_0.add hint_1).add hint_E) hfg
  rw [integral_add (f := fun u ↦ A₀.indicator (fun _ ↦ c₀) u + A₁.indicator (fun _ ↦ c₁) u)
      (g := E.indicator (fun _ ↦ 1)) (hint_0.add hint_1) hint_E,
    integral_add (f := A₀.indicator (fun _ ↦ c₀)) (g := A₁.indicator (fun _ ↦ c₁)) hint_0 hint_1,
    integral_indicator measurableSet_Ico, integral_indicator measurableSet_Ioc,
    integral_indicator hE_meas, setIntegral_const, setIntegral_const, setIntegral_const,
    Measure.real, Measure.real, Measure.real, uniformIcc01_half_left,
    uniformIcc01_half_right, uniformIcc01_null_half] at hmono
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.toReal_zero, zero_mul, add_zero] at hmono
  linarith

private lemma le_integral_uniformIcc01_of_split {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ u : ℝ, 0 ≤ f u) (hf_le : ∀ u : ℝ, f u ≤ 1) {c₀ c₁ : ℝ}
    (hc0 : ∀ u ∈ Set.Ico (0 : ℝ) (1 / 2), c₀ ≤ f u)
    (hc1 : ∀ u ∈ Set.Ioc (1 / 2 : ℝ) 1, c₁ ≤ f u) :
    (c₀ + c₁) / 2 ≤ ∫ u : ℝ, f u ∂(uniformIccProb 0 1 zero_lt_one : Measure ℝ) := by
  let μ : Measure ℝ := (uniformIccProb 0 1 zero_lt_one : Measure ℝ)
  let A₀ : Set ℝ := Set.Ico 0 (1 / 2)
  let A₁ : Set ℝ := Set.Ioc (1 / 2) 1
  let g : ℝ → ℝ := fun u ↦ A₀.indicator (fun _ ↦ c₀) u + A₁.indicator (fun _ ↦ c₁) u
  have hgf : ∀ u : ℝ, g u ≤ f u := fun u ↦ by
    by_cases hu0 : u ∈ A₀
    · have hu1 : u ∉ A₁ := fun h ↦ by linarith [hu0.2, h.1]
      simp only [g, Set.indicator_of_mem hu0, Set.indicator_of_notMem hu1, add_zero]
      exact hc0 u hu0
    · by_cases hu1 : u ∈ A₁
      · simp only [g, Set.indicator_of_notMem hu0, Set.indicator_of_mem hu1, zero_add]
        exact hc1 u hu1
      · simp only [g, Set.indicator_of_notMem hu0, Set.indicator_of_notMem hu1, add_zero]
        exact hf_nonneg u
  have hint_f : Integrable f μ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [hf_nonneg u], hf_le u⟩)
  have hint_0 := integrable_uniformIcc_const (μ := μ) A₀ measurableSet_Ico c₀
  have hint_1 := integrable_uniformIcc_const (μ := μ) A₁ measurableSet_Ioc c₁
  have hmono : ∫ u, (A₀.indicator (fun _ ↦ c₀) u + A₁.indicator (fun _ ↦ c₁) u) ∂μ ≤
      ∫ u, f u ∂μ :=
    integral_mono (hint_0.add hint_1) hint_f hgf
  rw [integral_add (f := A₀.indicator (fun _ ↦ c₀)) (g := A₁.indicator (fun _ ↦ c₁)) hint_0 hint_1,
    integral_indicator measurableSet_Ico, integral_indicator measurableSet_Ioc,
    setIntegral_const, setIntegral_const, Measure.real, Measure.real,
    uniformIcc01_half_left, uniformIcc01_half_right] at hmono
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hmono
  linarith

private noncomputable def pi2Rect (P Q : Set ℝ) : Set (Fin 2 → ℝ) :=
  Set.univ.pi (fun k : Fin 2 ↦ if k = 0 then P else Q)

private lemma pi2Rect_mem_iff (P Q : Set ℝ) (u : Fin 2 → ℝ) :
    u ∈ pi2Rect P Q ↔ u 0 ∈ P ∧ u 1 ∈ Q := by
  simp only [pi2Rect, Set.mem_pi, Set.mem_univ, forall_const]
  exact ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1⟩,
    fun ⟨h0, h1⟩ k ↦ by fin_cases k <;> simp [h0, h1]⟩

private lemma measurableSet_pi2Rect {P Q : Set ℝ} (hP : MeasurableSet P) (hQ : MeasurableSet Q) :
    MeasurableSet (pi2Rect P Q) :=
  MeasurableSet.univ_pi fun k ↦ by fin_cases k <;> simp [hP, hQ]

private lemma pi2Rect_real {P Q : Set ℝ}
    (hP : (uniformIccProb 0 1 zero_lt_one : Measure ℝ) P = ENNReal.ofReal (1 / 2))
    (hQ : (uniformIccProb 0 1 zero_lt_one : Measure ℝ) Q = ENNReal.ofReal (1 / 2)) :
    (Measure.pi (fun _ : Fin 2 ↦ (uniformIccProb 0 1 zero_lt_one : Measure ℝ))).real (pi2Rect P Q) =
      1 / 4 := by
  rw [Measure.real, pi2Rect, Measure.pi_pi, Fin.prod_univ_two]
  simp [hP, hQ]
  norm_num

private noncomputable def split2DStep (c₀₀ c₀₁ c₁₀ c₁₁ : ℝ) (u : Fin 2 → ℝ) : ℝ :=
  (pi2Rect (Set.Ico 0 (1 / 2)) (Set.Ico 0 (1 / 2))).indicator (fun _ ↦ c₀₀) u +
  (pi2Rect (Set.Ico 0 (1 / 2)) (Set.Ioc (1 / 2) 1)).indicator (fun _ ↦ c₀₁) u +
  (pi2Rect (Set.Ioc (1 / 2) 1) (Set.Ico 0 (1 / 2))).indicator (fun _ ↦ c₁₀) u +
  (pi2Rect (Set.Ioc (1 / 2) 1) (Set.Ioc (1 / 2) 1)).indicator (fun _ ↦ c₁₁) u

private lemma integrable_pi2Rect_const {P Q : Set ℝ} (hP : MeasurableSet P) (hQ : MeasurableSet Q)
    (c : ℝ) :
    Integrable ((pi2Rect P Q).indicator (fun _ ↦ c))
      (Measure.pi (fun _ : Fin 2 ↦ (uniformIccProb 0 1 zero_lt_one : Measure ℝ))) :=
  (integrable_indicator_iff (measurableSet_pi2Rect hP hQ)).mpr (integrable_const c).integrableOn

private lemma integrable_split2DStep (c₀₀ c₀₁ c₁₀ c₁₁ : ℝ) :
    Integrable (split2DStep c₀₀ c₀₁ c₁₀ c₁₁)
      (Measure.pi (fun _ : Fin 2 ↦ (uniformIccProb 0 1 zero_lt_one : Measure ℝ))) :=
  (((integrable_pi2Rect_const (P := Set.Ico (0 : ℝ) (1 / 2)) (Q := Set.Ico (0 : ℝ) (1 / 2))
      measurableSet_Ico measurableSet_Ico c₀₀).add
    (integrable_pi2Rect_const (P := Set.Ico (0 : ℝ) (1 / 2)) (Q := Set.Ioc (1 / 2 : ℝ) 1)
      measurableSet_Ico measurableSet_Ioc c₀₁)).add
    (integrable_pi2Rect_const (P := Set.Ioc (1 / 2 : ℝ) 1) (Q := Set.Ico (0 : ℝ) (1 / 2))
      measurableSet_Ioc measurableSet_Ico c₁₀)).add
    (integrable_pi2Rect_const (P := Set.Ioc (1 / 2 : ℝ) 1) (Q := Set.Ioc (1 / 2 : ℝ) 1)
      measurableSet_Ioc measurableSet_Ioc c₁₁)

private lemma integral_split2DStep (c₀₀ c₀₁ c₁₀ c₁₁ : ℝ) :
    ∫ u : Fin 2 → ℝ, split2DStep c₀₀ c₀₁ c₁₀ c₁₁ u
      ∂Measure.pi (fun _ : Fin 2 ↦ (uniformIccProb 0 1 zero_lt_one : Measure ℝ)) =
      (c₀₀ + c₀₁ + c₁₀ + c₁₁) / 4 := by
  let f00 : (Fin 2 → ℝ) → ℝ :=
    (pi2Rect (Set.Ico 0 (1 / 2)) (Set.Ico 0 (1 / 2))).indicator (fun _ ↦ c₀₀)
  let f01 : (Fin 2 → ℝ) → ℝ :=
    (pi2Rect (Set.Ico 0 (1 / 2)) (Set.Ioc (1 / 2) 1)).indicator (fun _ ↦ c₀₁)
  let f10 : (Fin 2 → ℝ) → ℝ :=
    (pi2Rect (Set.Ioc (1 / 2) 1) (Set.Ico 0 (1 / 2))).indicator (fun _ ↦ c₁₀)
  let f11 : (Fin 2 → ℝ) → ℝ :=
    (pi2Rect (Set.Ioc (1 / 2) 1) (Set.Ioc (1 / 2) 1)).indicator (fun _ ↦ c₁₁)
  have hi00 : Integrable f00
      (Measure.pi (fun _ : Fin 2 ↦ (uniformIccProb 0 1 zero_lt_one : Measure ℝ))) :=
    integrable_pi2Rect_const (P := Set.Ico (0 : ℝ) (1 / 2))
      (Q := Set.Ico (0 : ℝ) (1 / 2)) measurableSet_Ico measurableSet_Ico c₀₀
  have hi01 : Integrable f01
      (Measure.pi (fun _ : Fin 2 ↦ (uniformIccProb 0 1 zero_lt_one : Measure ℝ))) :=
    integrable_pi2Rect_const (P := Set.Ico (0 : ℝ) (1 / 2))
      (Q := Set.Ioc (1 / 2 : ℝ) 1) measurableSet_Ico measurableSet_Ioc c₀₁
  have hi10 : Integrable f10
      (Measure.pi (fun _ : Fin 2 ↦ (uniformIccProb 0 1 zero_lt_one : Measure ℝ))) :=
    integrable_pi2Rect_const (P := Set.Ioc (1 / 2 : ℝ) 1)
      (Q := Set.Ico (0 : ℝ) (1 / 2)) measurableSet_Ioc measurableSet_Ico c₁₀
  have hi11 : Integrable f11
      (Measure.pi (fun _ : Fin 2 ↦ (uniformIccProb 0 1 zero_lt_one : Measure ℝ))) :=
    integrable_pi2Rect_const (P := Set.Ioc (1 / 2 : ℝ) 1)
      (Q := Set.Ioc (1 / 2 : ℝ) 1) measurableSet_Ioc measurableSet_Ioc c₁₁
  have hfun : split2DStep c₀₀ c₀₁ c₁₀ c₁₁ = fun u ↦ ((f00 u + f01 u) + f10 u) + f11 u := rfl
  rw [hfun,
    integral_add (f := fun u ↦ (f00 u + f01 u) + f10 u) (g := f11)
      ((hi00.add hi01).add hi10) hi11,
    integral_add (f := fun u ↦ f00 u + f01 u) (g := f10) (hi00.add hi01) hi10,
    integral_add (f := f00) (g := f01) hi00 hi01]
  simp only [f00, f01, f10, f11,
    integral_indicator (measurableSet_pi2Rect measurableSet_Ico measurableSet_Ico),
    integral_indicator (measurableSet_pi2Rect measurableSet_Ico measurableSet_Ioc),
    integral_indicator (measurableSet_pi2Rect measurableSet_Ioc measurableSet_Ico),
    integral_indicator (measurableSet_pi2Rect measurableSet_Ioc measurableSet_Ioc),
    setIntegral_const, smul_eq_mul,
    pi2Rect_real uniformIcc01_half_left uniformIcc01_half_left,
    pi2Rect_real uniformIcc01_half_left uniformIcc01_half_right,
    pi2Rect_real uniformIcc01_half_right uniformIcc01_half_left,
    pi2Rect_real uniformIcc01_half_right uniformIcc01_half_right]
  ring

private lemma split2DStep_eq_of_mem {c₀₀ c₀₁ c₁₀ c₁₁ : ℝ} {u : Fin 2 → ℝ}
    (hu0 : u 0 ∈ Set.Ico (0 : ℝ) (1 / 2) ∨ u 0 ∈ Set.Ioc (1 / 2 : ℝ) 1)
    (hu1 : u 1 ∈ Set.Ico (0 : ℝ) (1 / 2) ∨ u 1 ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    split2DStep c₀₀ c₀₁ c₁₀ c₁₁ u =
      if u 0 ∈ Set.Ico (0 : ℝ) (1 / 2) then
        (if u 1 ∈ Set.Ico (0 : ℝ) (1 / 2) then c₀₀ else c₀₁)
      else (if u 1 ∈ Set.Ico (0 : ℝ) (1 / 2) then c₁₀ else c₁₁) := by
  let A₀ := Set.Ico (0 : ℝ) (1 / 2)
  let A₁ := Set.Ioc (1 / 2 : ℝ) 1
  rcases hu0 with h0 | h0 <;> rcases hu1 with h1 | h1
  · have hn0 : u 0 ∉ A₁ := fun h ↦ by linarith [h0.2, h.1]
    have hn1 : u 1 ∉ A₁ := fun h ↦ by linarith [h1.2, h.1]
    have m00 : u ∈ pi2Rect A₀ A₀ := (pi2Rect_mem_iff A₀ A₀ u).mpr ⟨h0, h1⟩
    have m01 : u ∉ pi2Rect A₀ A₁ := fun h ↦ hn1 ((pi2Rect_mem_iff A₀ A₁ u).mp h).2
    have m10 : u ∉ pi2Rect A₁ A₀ := fun h ↦ hn0 ((pi2Rect_mem_iff A₁ A₀ u).mp h).1
    have m11 : u ∉ pi2Rect A₁ A₁ := fun h ↦ hn0 ((pi2Rect_mem_iff A₁ A₁ u).mp h).1
    dsimp only [split2DStep, A₀] at m00 m01 m10 m11 h0 h1 ⊢
    rw [Set.indicator_of_mem m00, Set.indicator_of_notMem m01,
      Set.indicator_of_notMem m10, Set.indicator_of_notMem m11,
      ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h0),
      ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h1)]
    ring
  · have hn0 : u 0 ∉ A₁ := fun h ↦ by linarith [h0.2, h.1]
    have hn1 : u 1 ∉ A₀ := fun h ↦ by linarith [h1.1, h.2]
    have m00 : u ∉ pi2Rect A₀ A₀ := fun h ↦ hn1 ((pi2Rect_mem_iff A₀ A₀ u).mp h).2
    have m01 : u ∈ pi2Rect A₀ A₁ := (pi2Rect_mem_iff A₀ A₁ u).mpr ⟨h0, h1⟩
    have m10 : u ∉ pi2Rect A₁ A₀ := fun h ↦ hn0 ((pi2Rect_mem_iff A₁ A₀ u).mp h).1
    have m11 : u ∉ pi2Rect A₁ A₁ := fun h ↦ hn0 ((pi2Rect_mem_iff A₁ A₁ u).mp h).1
    dsimp only [split2DStep, A₀] at m00 m01 m10 m11 h0 hn1 ⊢
    rw [Set.indicator_of_notMem m00, Set.indicator_of_mem m01,
      Set.indicator_of_notMem m10, Set.indicator_of_notMem m11,
      ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h0),
      ite_eq_right_iff.mpr fun hp ↦ False.elim (hn1 hp)]
    ring
  · have hn0 : u 0 ∉ A₀ := fun h ↦ by linarith [h0.1, h.2]
    have hn1 : u 1 ∉ A₁ := fun h ↦ by linarith [h1.2, h.1]
    have m00 : u ∉ pi2Rect A₀ A₀ := fun h ↦ hn0 ((pi2Rect_mem_iff A₀ A₀ u).mp h).1
    have m01 : u ∉ pi2Rect A₀ A₁ := fun h ↦ hn0 ((pi2Rect_mem_iff A₀ A₁ u).mp h).1
    have m10 : u ∈ pi2Rect A₁ A₀ := (pi2Rect_mem_iff A₁ A₀ u).mpr ⟨h0, h1⟩
    have m11 : u ∉ pi2Rect A₁ A₁ := fun h ↦ hn1 ((pi2Rect_mem_iff A₁ A₁ u).mp h).2
    dsimp only [split2DStep, A₀] at m00 m01 m10 m11 hn0 h1 ⊢
    rw [Set.indicator_of_notMem m00, Set.indicator_of_notMem m01,
      Set.indicator_of_mem m10, Set.indicator_of_notMem m11,
      ite_eq_right_iff.mpr fun hp ↦ False.elim (hn0 hp),
      ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h1)]
    ring
  · have hn0 : u 0 ∉ A₀ := fun h ↦ by linarith [h0.1, h.2]
    have hn1 : u 1 ∉ A₀ := fun h ↦ by linarith [h1.1, h.2]
    have m00 : u ∉ pi2Rect A₀ A₀ := fun h ↦ hn0 ((pi2Rect_mem_iff A₀ A₀ u).mp h).1
    have m01 : u ∉ pi2Rect A₀ A₁ := fun h ↦ hn0 ((pi2Rect_mem_iff A₀ A₁ u).mp h).1
    have m10 : u ∉ pi2Rect A₁ A₀ := fun h ↦ hn1 ((pi2Rect_mem_iff A₁ A₀ u).mp h).2
    have m11 : u ∈ pi2Rect A₁ A₁ := (pi2Rect_mem_iff A₁ A₁ u).mpr ⟨h0, h1⟩
    dsimp only [split2DStep, A₀] at m00 m01 m10 m11 hn0 hn1 ⊢
    rw [Set.indicator_of_notMem m00, Set.indicator_of_notMem m01,
      Set.indicator_of_notMem m10, Set.indicator_of_mem m11,
      ite_eq_right_iff.mpr fun hp ↦ False.elim (hn0 hp),
      ite_eq_right_iff.mpr fun hp ↦ False.elim (hn1 hp)]
    ring

private lemma split2DStep_eq_zero_of_not_mem {c₀₀ c₀₁ c₁₀ c₁₁ : ℝ} {u : Fin 2 → ℝ}
    (hu : (u 0 ∉ Set.Ico (0 : ℝ) (1 / 2) ∧ u 0 ∉ Set.Ioc (1 / 2 : ℝ) 1) ∨
      (u 1 ∉ Set.Ico (0 : ℝ) (1 / 2) ∧ u 1 ∉ Set.Ioc (1 / 2 : ℝ) 1)) :
    split2DStep c₀₀ c₀₁ c₁₀ c₁₁ u = 0 := by
  let A₀ := Set.Ico (0 : ℝ) (1 / 2)
  let A₁ := Set.Ioc (1 / 2 : ℝ) 1
  rcases hu with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have m00 : u ∉ pi2Rect A₀ A₀ := fun h ↦ h0 ((pi2Rect_mem_iff A₀ A₀ u).mp h).1
    have m01 : u ∉ pi2Rect A₀ A₁ := fun h ↦ h0 ((pi2Rect_mem_iff A₀ A₁ u).mp h).1
    have m10 : u ∉ pi2Rect A₁ A₀ := fun h ↦ h1 ((pi2Rect_mem_iff A₁ A₀ u).mp h).1
    have m11 : u ∉ pi2Rect A₁ A₁ := fun h ↦ h1 ((pi2Rect_mem_iff A₁ A₁ u).mp h).1
    dsimp only [split2DStep]
    rw [Set.indicator_of_notMem m00, Set.indicator_of_notMem m01,
      Set.indicator_of_notMem m10, Set.indicator_of_notMem m11]
    ring
  · have m00 : u ∉ pi2Rect A₀ A₀ := fun h ↦ h0 ((pi2Rect_mem_iff A₀ A₀ u).mp h).2
    have m01 : u ∉ pi2Rect A₀ A₁ := fun h ↦ h1 ((pi2Rect_mem_iff A₀ A₁ u).mp h).2
    have m10 : u ∉ pi2Rect A₁ A₀ := fun h ↦ h0 ((pi2Rect_mem_iff A₁ A₀ u).mp h).2
    have m11 : u ∉ pi2Rect A₁ A₁ := fun h ↦ h1 ((pi2Rect_mem_iff A₁ A₁ u).mp h).2
    dsimp only [split2DStep]
    rw [Set.indicator_of_notMem m00, Set.indicator_of_notMem m01,
      Set.indicator_of_notMem m10, Set.indicator_of_notMem m11]
    ring

private lemma integral_uniformIcc01_pi2_le_of_split {F : (Fin 2 → ℝ) → ℝ}
    (hF_meas : Measurable F) (hF_nonneg : ∀ u, 0 ≤ F u) (hF_le : ∀ u, F u ≤ 1)
    {c₀₀ c₀₁ c₁₀ c₁₁ : ℝ}
    (h00 : ∀ u, u 0 ∈ Set.Ico (0 : ℝ) (1 / 2) → u 1 ∈ Set.Ico (0 : ℝ) (1 / 2) → F u ≤ c₀₀)
    (h01 : ∀ u, u 0 ∈ Set.Ico (0 : ℝ) (1 / 2) → u 1 ∈ Set.Ioc (1 / 2 : ℝ) 1 → F u ≤ c₀₁)
    (h10 : ∀ u, u 0 ∈ Set.Ioc (1 / 2 : ℝ) 1 → u 1 ∈ Set.Ico (0 : ℝ) (1 / 2) → F u ≤ c₁₀)
    (h11 : ∀ u, u 0 ∈ Set.Ioc (1 / 2 : ℝ) 1 → u 1 ∈ Set.Ioc (1 / 2 : ℝ) 1 → F u ≤ c₁₁) :
    ∫ u : Fin 2 → ℝ, F u
      ∂Measure.pi (fun _ : Fin 2 ↦ (uniformIccProb 0 1 zero_lt_one : Measure ℝ)) ≤
      (c₀₀ + c₀₁ + c₁₀ + c₁₁) / 4 := by
  let μ : Measure ℝ := (uniformIccProb 0 1 zero_lt_one : Measure ℝ)
  let ν : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ μ)
  let A₀ : Set ℝ := Set.Ico 0 (1 / 2)
  let A₁ : Set ℝ := Set.Ioc (1 / 2) 1
  let E : Set ℝ := {u | u ∉ A₀ ∧ u ∉ A₁}
  have hE_meas : MeasurableSet E := measurableSet_Ico.compl.inter measurableSet_Ioc.compl
  let E2 : Set (Fin 2 → ℝ) := pi2Rect E Set.univ ∪ pi2Rect Set.univ E
  have hE2_meas : MeasurableSet E2 :=
    (measurableSet_pi2Rect hE_meas MeasurableSet.univ).union
      (measurableSet_pi2Rect MeasurableSet.univ hE_meas)
  have hE2_null : ν E2 = 0 := by
    have h1 : ν (pi2Rect E Set.univ) = 0 := by
      dsimp only [ν, pi2Rect]
      rw [Measure.pi_pi, Fin.prod_univ_two]
      change μ E * μ Set.univ = 0
      rw [uniformIcc01_null_half, zero_mul]
    have h2 : ν (pi2Rect Set.univ E) = 0 := by
      dsimp only [ν, pi2Rect]
      rw [Measure.pi_pi, Fin.prod_univ_two]
      change μ Set.univ * μ E = 0
      rw [uniformIcc01_null_half, mul_zero]
    exact measure_union_null h1 h2
  have hFg : ∀ u, F u ≤ split2DStep c₀₀ c₀₁ c₁₀ c₁₁ u + E2.indicator (fun _ ↦ 1) u := by
    intro u
    by_cases hE_u : u ∈ E2
    · have hbad : (u 0 ∉ A₀ ∧ u 0 ∉ A₁) ∨ (u 1 ∉ A₀ ∧ u 1 ∉ A₁) := by
        simpa only [E2, E, Set.mem_union, pi2Rect_mem_iff, Set.mem_univ, and_true, true_and,
          Set.mem_ofPred_eq] using hE_u
      rw [split2DStep_eq_zero_of_not_mem hbad, Set.indicator_of_mem hE_u, zero_add]
      exact hF_le u
    · have hgood : (u 0 ∈ A₀ ∨ u 0 ∈ A₁) ∧ (u 1 ∈ A₀ ∨ u 1 ∈ A₁) := by
        have h' := hE_u
        simp only [E2, E, Set.mem_union, pi2Rect_mem_iff, Set.mem_univ, and_true, true_and,
          Set.mem_ofPred_eq] at h'
        tauto
      rw [Set.indicator_of_notMem hE_u, add_zero, split2DStep_eq_of_mem hgood.1 hgood.2]
      split_ifs with h0 h1 h1
      · exact h00 u h0 h1
      · exact h01 u h0 (hgood.2.resolve_left h1)
      · exact h10 u (hgood.1.resolve_left h0) h1
      · exact h11 u (hgood.1.resolve_left h0) (hgood.2.resolve_left h1)
  have hint_F : Integrable F ν :=
    Integrable.of_bound hF_meas.aestronglyMeasurable 1
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [hF_nonneg u], hF_le u⟩)
  have hint_E2 : Integrable (E2.indicator (fun _ ↦ (1 : ℝ))) ν :=
    (integrable_indicator_iff hE2_meas).mpr (integrable_const (1 : ℝ)).integrableOn
  have hmono : ∫ u, F u ∂ν ≤
      ∫ u, (split2DStep c₀₀ c₀₁ c₁₀ c₁₁ u + E2.indicator (fun _ ↦ (1 : ℝ)) u) ∂ν :=
    integral_mono hint_F ((integrable_split2DStep c₀₀ c₀₁ c₁₀ c₁₁).add hint_E2) hFg
  rw [integral_add (f := split2DStep c₀₀ c₀₁ c₁₀ c₁₁)
      (g := E2.indicator (fun _ ↦ (1 : ℝ)))
      (integrable_split2DStep c₀₀ c₀₁ c₁₀ c₁₁) hint_E2,
    integral_split2DStep, integral_indicator hE2_meas, setIntegral_const] at hmono
  have hreal0 : (Measure.pi (fun _ : Fin 2 ↦ (uniformIccProb 0 1 zero_lt_one : Measure ℝ))).real
      E2 = 0 := by
    rw [Measure.real, show (Measure.pi (fun _ : Fin 2 ↦
      (uniformIccProb 0 1 zero_lt_one : Measure ℝ))) E2 = ν E2 from rfl, hE2_null,
      ENNReal.toReal_zero]
  change ∫ u, F u ∂ν ≤ (c₀₀ + c₀₁ + c₁₀ + c₁₁) / 4
  rw [smul_eq_mul, hreal0, zero_mul, add_zero] at hmono
  exact hmono

private lemma le_integral_uniformIcc01_pi2_of_split {F : (Fin 2 → ℝ) → ℝ}
    (hF_meas : Measurable F) (hF_nonneg : ∀ u, 0 ≤ F u) (hF_le : ∀ u, F u ≤ 1)
    {c₀₀ c₀₁ c₁₀ c₁₁ : ℝ}
    (h00 : ∀ u, u 0 ∈ Set.Ico (0 : ℝ) (1 / 2) → u 1 ∈ Set.Ico (0 : ℝ) (1 / 2) → c₀₀ ≤ F u)
    (h01 : ∀ u, u 0 ∈ Set.Ico (0 : ℝ) (1 / 2) → u 1 ∈ Set.Ioc (1 / 2 : ℝ) 1 → c₀₁ ≤ F u)
    (h10 : ∀ u, u 0 ∈ Set.Ioc (1 / 2 : ℝ) 1 → u 1 ∈ Set.Ico (0 : ℝ) (1 / 2) → c₁₀ ≤ F u)
    (h11 : ∀ u, u 0 ∈ Set.Ioc (1 / 2 : ℝ) 1 → u 1 ∈ Set.Ioc (1 / 2 : ℝ) 1 → c₁₁ ≤ F u) :
    (c₀₀ + c₀₁ + c₁₀ + c₁₁) / 4 ≤
      ∫ u : Fin 2 → ℝ, F u
        ∂Measure.pi (fun _ : Fin 2 ↦ (uniformIccProb 0 1 zero_lt_one : Measure ℝ)) := by
  let μ : Measure ℝ := (uniformIccProb 0 1 zero_lt_one : Measure ℝ)
  let ν : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ μ)
  let A₀ : Set ℝ := Set.Ico 0 (1 / 2)
  let A₁ : Set ℝ := Set.Ioc (1 / 2) 1
  have hgF : ∀ u, split2DStep c₀₀ c₀₁ c₁₀ c₁₁ u ≤ F u := by
    intro u
    by_cases hgood : (u 0 ∈ A₀ ∨ u 0 ∈ A₁) ∧ (u 1 ∈ A₀ ∨ u 1 ∈ A₁)
    · rw [split2DStep_eq_of_mem hgood.1 hgood.2]
      split_ifs with h0 h1 h1
      · exact h00 u h0 h1
      · exact h01 u h0 (hgood.2.resolve_left h1)
      · exact h10 u (hgood.1.resolve_left h0) h1
      · exact h11 u (hgood.1.resolve_left h0) (hgood.2.resolve_left h1)
    · have hbad : (u 0 ∉ A₀ ∧ u 0 ∉ A₁) ∨ (u 1 ∉ A₀ ∧ u 1 ∉ A₁) := by tauto
      rw [split2DStep_eq_zero_of_not_mem hbad]
      exact hF_nonneg u
  have hint_F : Integrable F ν :=
    Integrable.of_bound hF_meas.aestronglyMeasurable 1
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [hF_nonneg u], hF_le u⟩)
  have hmono := integral_mono (integrable_split2DStep c₀₀ c₀₁ c₁₀ c₁₁) hint_F hgF
  rwa [integral_split2DStep] at hmono

/-! ### Non-Atomic Point-Symmetric Distributions Witnessing Non-Maximality at `0` -/

private noncomputable def symmDeltaWith (ε u : ℝ) : ℝ := 2 * ε * (2 * u - 1 / 2)

private lemma symmDeltaWith_mem_Icc {ε : ℝ} (hε : 0 ≤ ε) (u : ℝ) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1 / 2) :
    -ε ≤ symmDeltaWith ε u ∧ symmDeltaWith ε u ≤ ε := by
  dsimp [symmDeltaWith]
  constructor <;> nlinarith

private noncomputable def symmWMapWith (ε u : ℝ) : Curve :=
  if u ≤ 1 / 2 then wCurve + ContinuousMap.const (Set.Icc (0 : ℝ) 1) (symmDeltaWith ε u)
  else -(wCurve + ContinuousMap.const (Set.Icc (0 : ℝ) 1) (symmDeltaWith ε (1 - u)))

private lemma symmWMapWith_apply_le {ε u : ℝ} (hu : u ≤ 1 / 2) (t : Set.Icc (0 : ℝ) 1) :
    symmWMapWith ε u t = wCurve t + symmDeltaWith ε u := by
  simp only [symmWMapWith, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hu),
    ContinuousMap.add_apply, ContinuousMap.const_apply]

private lemma symmWMapWith_apply_gt {ε u : ℝ} (hu : 1 / 2 < u) (t : Set.Icc (0 : ℝ) 1) :
    symmWMapWith ε u t = -(wCurve t + symmDeltaWith ε (1 - u)) := by
  simp only [symmWMapWith, ite_eq_right_iff.mpr fun hp ↦ False.elim ((not_le.mpr hu) hp),
    ContinuousMap.neg_apply, ContinuousMap.add_apply, ContinuousMap.const_apply]

private lemma symmWMapWith_bounds {ε : ℝ} (hε : 0 ≤ ε) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (t : Set.Icc (0 : ℝ) 1) :
    -1 - ε ≤ symmWMapWith ε u t ∧ symmWMapWith ε u t ≤ 1 + ε := by
  have hlo : (1 / 2 : ℝ) ≤ wCurve t := by
    simp only [wCurve_apply]
    linarith [abs_nonneg (1 - 4 * |(t : ℝ) - 1 / 2|)]
  have hhi : wCurve t ≤ 1 := wCurve_le_one t
  rcases lt_or_ge (1 / 2) u with hu | hu
  · obtain ⟨hd1, hd2⟩ := symmDeltaWith_mem_Icc hε (1 - u) (by linarith) (by linarith)
    rw [symmWMapWith_apply_gt hu]
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨hd1, hd2⟩ := symmDeltaWith_mem_Icc hε u hu0 hu
    rw [symmWMapWith_apply_le hu]
    exact ⟨by linarith, by linarith⟩

private lemma continuous_constCurve {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (fun u : ℝ ↦ ContinuousMap.const (Set.Icc (0 : ℝ) 1) (g u)) := by
  rw [Metric.continuous_iff]
  intro u₀ ε hε
  obtain ⟨δ, hδ, hu⟩ := Metric.continuous_iff.mp hg u₀ ε hε
  refine ⟨δ, hδ, fun {u} hdu ↦ ?_⟩
  rw [ContinuousMap.dist_lt_iff hε]
  intro _
  simpa only [ContinuousMap.const_apply] using hu u hdu

private lemma measurable_symmWMapWith (ε : ℝ) : Measurable (symmWMapWith ε) := by
  have hd1 : Continuous (symmDeltaWith ε) :=
    continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const)
  have hd2 : Continuous (fun u : ℝ ↦ symmDeltaWith ε (1 - u)) :=
    hd1.comp (continuous_const.sub continuous_id)
  have hc1 : Continuous (fun u : ℝ ↦
      wCurve + ContinuousMap.const (Set.Icc (0 : ℝ) 1) (symmDeltaWith ε u)) :=
    continuous_const.add (continuous_constCurve hd1)
  have hc2 : Continuous (fun u : ℝ ↦
      -(wCurve + ContinuousMap.const (Set.Icc (0 : ℝ) 1) (symmDeltaWith ε (1 - u)))) :=
    (continuous_const.add (continuous_constCurve hd2)).neg
  exact Measurable.piecewise measurableSet_Iic hc1.measurable hc2.measurable

private lemma injOn_symmWMapWith {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 400) :
    Set.InjOn (symmWMapWith ε) (Set.Icc (0 : ℝ) 1) := by
  intro u₁ hu₁ u₂ hu₂ heq
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have hw0 : wCurve t₀ = 1 := by simp [t₀]; norm_num
  have hval : symmWMapWith ε u₁ t₀ = symmWMapWith ε u₂ t₀ := DFunLike.congr_fun heq t₀
  rcases lt_or_ge (1 / 2) u₁ with h1 | h1 <;> rcases lt_or_ge (1 / 2) u₂ with h2 | h2
  · rw [symmWMapWith_apply_gt h1, symmWMapWith_apply_gt h2, hw0] at hval
    have hdelta : symmDeltaWith ε (1 - u₁) = symmDeltaWith ε (1 - u₂) := by linarith
    dsimp [symmDeltaWith] at hdelta
    have h12 : 2 * (1 - u₁) - 1 / 2 = 2 * (1 - u₂) - 1 / 2 :=
      mul_left_cancel₀ (by positivity) hdelta
    linarith
  · rw [symmWMapWith_apply_gt h1, symmWMapWith_apply_le h2, hw0] at hval
    obtain ⟨hd1, _⟩ := symmDeltaWith_mem_Icc hε0.le (1 - u₁) (by linarith [hu₁.2])
      (by linarith [hu₁.1])
    obtain ⟨hd2, _⟩ := symmDeltaWith_mem_Icc hε0.le u₂ hu₂.1 h2
    linarith
  · rw [symmWMapWith_apply_le h1, symmWMapWith_apply_gt h2, hw0] at hval
    obtain ⟨hd1, _⟩ := symmDeltaWith_mem_Icc hε0.le u₁ hu₁.1 h1
    obtain ⟨hd2, _⟩ := symmDeltaWith_mem_Icc hε0.le (1 - u₂) (by linarith [hu₂.2])
      (by linarith [hu₂.1])
    linarith
  · rw [symmWMapWith_apply_le h1, symmWMapWith_apply_le h2, hw0] at hval
    have hdelta : symmDeltaWith ε u₁ = symmDeltaWith ε u₂ := by linarith
    dsimp [symmDeltaWith] at hdelta
    have h12 : 2 * u₁ - 1 / 2 = 2 * u₂ - 1 / 2 := mul_left_cancel₀ (by positivity) hdelta
    linarith

private noncomputable def symmWProbWith (ε : ℝ) : ProbabilityMeasure Curve :=
  mapProb (uniformIccProb 0 1 zero_lt_one) (symmWMapWith ε) (measurable_symmWMapWith ε)

private noncomputable def symmWProb : ProbabilityMeasure Curve := symmWProbWith (1 / 400)

private lemma nullSingletonClass_symmWProbWith {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 400) :
    NullSingletonClass (symmWProbWith ε : Measure Curve) :=
  nullSingletonClass_mapProb_Icc zero_lt_one (symmWMapWith ε) (measurable_symmWMapWith ε)
    (injOn_symmWMapWith hε0 hε1)

private lemma uniformIccProb_map_one_sub :
    (uniformIccProb 0 1 zero_lt_one : Measure ℝ).map (fun u : ℝ ↦ 1 - u) =
      (uniformIccProb 0 1 zero_lt_one : Measure ℝ) := by
  let φ : ℝ → ℝ := fun u ↦ 1 - u
  have hφ_meas : Measurable φ := measurable_const.sub measurable_id
  ext s hs
  rw [Measure.map_apply hφ_meas hs, uniformIccProb_apply zero_lt_one,
    uniformIccProb_apply zero_lt_one]
  congr 1
  have hpre : φ ⁻¹' (s ∩ Set.Icc (0 : ℝ) 1) = (φ ⁻¹' s) ∩ Set.Icc (0 : ℝ) 1 := by
    ext u
    simp only [φ, Set.mem_preimage, Set.mem_inter_iff, Set.mem_Icc]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
  rw [← hpre, ← Measure.map_apply hφ_meas (hs.inter measurableSet_Icc),
    Measure.map_apply hφ_meas (hs.inter measurableSet_Icc)]
  let u : Set ℝ := s ∩ Set.Icc (0 : ℝ) 1
  let L : ℝ →ₗ[ℝ] ℝ := -LinearMap.id
  have himg : L '' (φ ⁻¹' u) = (-1 : ℝ) +ᵥ u := by
    ext y
    simp only [L, φ, LinearMap.neg_apply, LinearMap.id_apply, Set.mem_image, Set.mem_preimage,
      Set.mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨1 - x, hx, by ring⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨1 - z, by simpa [sub_sub_cancel] using hz, by ring⟩
  have hdet : |LinearMap.det L| = 1 := by
    have hsmul : L = (-1 : ℝ) • LinearMap.id := LinearMap.ext fun x ↦ by simp [L]
    rw [hsmul, LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one,
      abs_neg, abs_one]
  have hvol := Measure.addHaar_image_linearMap (volume : Measure ℝ) L (φ ⁻¹' u)
  rw [himg, measure_vadd, hdet, ENNReal.ofReal_one, one_mul] at hvol
  exact hvol.symm

private lemma isPointSymmetricAround_symmWProbWith (ε : ℝ) :
    IsPointSymmetricAround (symmWProbWith ε) 0 := by
  rw [isPointSymmetricAround_def]
  apply Subtype.ext
  change (pushforwardProb (centralReflect 0) (continuous_centralReflect 0) (symmWProbWith ε) :
      Measure Curve) = (symmWProbWith ε : Measure Curve)
  rw [coe_pushforwardProb, symmWProbWith, coe_mapProb,
    Measure.map_map (continuous_centralReflect 0).measurable (measurable_symmWMapWith ε)]
  have hae : (fun u : ℝ ↦ centralReflect 0 (symmWMapWith ε u)) =ᵐ[(uniformIccProb 0 1 zero_lt_one :
      Measure ℝ)] (fun u : ℝ ↦ symmWMapWith ε (1 - u)) := by
    dsimp only [Filter.EventuallyEq]
    rw [ae_iff]
    have hsub : {u : ℝ | ¬ centralReflect 0 (symmWMapWith ε u) = symmWMapWith ε (1 - u)} ⊆
        {(1 / 2 : ℝ)} := by
      intro u hu
      rw [Set.mem_singleton_iff]
      by_contra hne
      apply hu
      ext t
      rw [centralReflect_apply, ContinuousMap.zero_apply, mul_zero, zero_sub]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [symmWMapWith_apply_le hlt.le, symmWMapWith_apply_gt (by linarith : 1 / 2 < 1 - u)]
        dsimp [symmDeltaWith]; ring
      · rw [symmWMapWith_apply_gt hgt, symmWMapWith_apply_le (by linarith : 1 - u ≤ 1 / 2)]
        dsimp [symmDeltaWith]; ring
    refine measure_mono_null hsub ?_
    rw [uniformIccProb_apply zero_lt_one, measure_mono_null Set.inter_subset_left
      (measure_singleton _), mul_zero]
  let φ : ℝ → ℝ := fun u ↦ 1 - u
  have hφ_meas : Measurable φ := measurable_const.sub measurable_id
  change Measure.map (fun u : ℝ ↦ centralReflect 0 (symmWMapWith ε u))
      (uniformIccProb 0 1 zero_lt_one : Measure ℝ) = _
  rw [Measure.map_congr hae]
  change Measure.map (symmWMapWith ε ∘ φ) (uniformIccProb 0 1 zero_lt_one : Measure ℝ) = _
  rw [← Measure.map_map (measurable_symmWMapWith ε) hφ_meas, uniformIccProb_map_one_sub]

private lemma le_volumeReal_symmWWith_zero {j : ℕ} (hj : 1 ≤ j) (xs : Fin j → Curve)
    (k m : Fin j) {ε u : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 400) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hk : xs k = symmWMapWith ε u) (hm : xs m = 0) :
    399 / 400 ≤ volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) := by
  let tZero : Set.Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let tOne : Set.Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  have hm0 : planePt 0 0 ∈ convexHull ℝ (hullGraphSet xs) :=
    planePt_mem_convexHull_hullGraphSet xs m tZero rfl (by simp [hm])
  have hm1 : planePt 1 0 ∈ convexHull ℝ (hullGraphSet xs) :=
    planePt_mem_convexHull_hullGraphSet xs m tOne rfl (by simp [hm])
  rcases lt_or_ge (1 / 2) u with hu | hu
  · obtain ⟨hd1, _⟩ := symmDeltaWith_mem_Icc hε0 (1 - u) (by linarith) (by linarith)
    have hk0 : planePt 0 (-(1 + symmDeltaWith ε (1 - u))) ∈ convexHull ℝ (hullGraphSet xs) :=
      planePt_mem_convexHull_hullGraphSet xs k tZero rfl
        (by rw [hk, symmWMapWith_apply_gt hu]; simp [tZero]; norm_num)
    have hk1 : planePt 1 (-(1 + symmDeltaWith ε (1 - u))) ∈ convexHull ℝ (hullGraphSet xs) :=
      planePt_mem_convexHull_hullGraphSet xs k tOne rfl
        (by rw [hk, symmWMapWith_apply_gt hu]; simp [tOne]; norm_num)
    have h := volumeReal_subrect_le_hullGraphBody hj xs hk0 hk1 hm0 hm1
      (a' := -(399 / 400 : ℝ)) (b' := 0) (by linarith) (by norm_num) le_rfl
    linarith
  · obtain ⟨hd1, _⟩ := symmDeltaWith_mem_Icc hε0 u hu0 hu
    have hk0 : planePt 0 (1 + symmDeltaWith ε u) ∈ convexHull ℝ (hullGraphSet xs) :=
      planePt_mem_convexHull_hullGraphSet xs k tZero rfl
        (by rw [hk, symmWMapWith_apply_le hu]; simp [tZero]; norm_num)
    have hk1 : planePt 1 (1 + symmDeltaWith ε u) ∈ convexHull ℝ (hullGraphSet xs) :=
      planePt_mem_convexHull_hullGraphSet xs k tOne rfl
        (by rw [hk, symmWMapWith_apply_le hu]; simp [tOne]; norm_num)
    have h := volumeReal_subrect_le_hullGraphBody hj xs hm0 hm1 hk0 hk1
      (a' := 0) (b' := (399 / 400 : ℝ)) le_rfl (by norm_num) (by linarith)
    linarith

private lemma volumeReal_symmWWith_le_box {j : ℕ} (hj : 1 ≤ j) (xs : Fin j → Curve)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hxs : ∀ k : Fin j, xs k = wCurve ∨ ∃ u ∈ Set.Icc (0 : ℝ) 1, xs k = symmWMapWith ε u) :
    volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) ≤ 2 + 2 * ε := by
  have hle := volumeReal_hullGraphBody_le_integral hj xs measurable_const measurable_const
    (convexOn_const (-1 - ε) (convex_Icc 0 1))
    (concaveOn_const (1 + ε) (convex_Icc 0 1))
    (fun k t ↦ by
      rcases hxs k with hk | ⟨u, hu, hk⟩
      · rw [hk]; simp only [wCurve_apply]; linarith [abs_nonneg (1 - 4 * |(t : ℝ) - 1 / 2|)]
      · rw [hk]; exact (symmWMapWith_bounds hε hu.1 hu.2 t).1)
    (fun k t ↦ by
      rcases hxs k with hk | ⟨u, hu, hk⟩
      · rw [hk]; linarith [wCurve_le_one t]
      · rw [hk]; exact (symmWMapWith_bounds hε hu.1 hu.2 t).2)
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hint : ∫ _t in Set.Icc (0 : ℝ) 1, ((1 + ε : ℝ) - (-1 - ε)) = 2 + 2 * ε := by
    simp; ring
  exact hle.trans_eq hint

private lemma symmW_kernel_wCurve_ge {j : ℕ} (hj : 1 ≤ j) (xs : Fin j → Curve)
    {a b : ℝ} (ha_pos : 0 < a)
    (hnum : a ≤ volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))))
    (hden : volume.real (hullGraphBody (Nat.le_succ_of_le hj) (appendCurve xs wCurve) :
      Set (EuclideanSpace ℝ (Fin 2))) ≤ b) :
    a / b ≤ achKernel j wCurve xs := by
  rw [achKernel_def, dite_eq_left hj]
  have hden_pos : 0 < volume.real (hullGraphBody (Nat.le_succ_of_le hj) (appendCurve xs wCurve) :
      Set (EuclideanSpace ℝ (Fin 2))) :=
    ha_pos.trans_le (hnum.trans (ConvexBody.volumeReal_mono (hullGraphBody_le_appendCurve hj _ _)))
  exact div_le_div₀ (ha_pos.le.trans hnum) hnum hden_pos hden

private lemma pi_uniformIcc01_branch_real (j : ℕ) (S : Set ℝ)
    (hS : (uniformIccProb 0 1 zero_lt_one : Measure ℝ) S = ENNReal.ofReal (1 / 2)) :
    (Measure.pi (fun _ : Fin j ↦ (uniformIccProb 0 1 zero_lt_one : Measure ℝ))).real
      (Set.univ.pi (fun _ : Fin j ↦ S)) = (1 / 2 : ℝ) ^ j := by
  rw [Measure.real, Measure.pi_pi]
  simp [hS]

private lemma achDepth_symmWProbWith_zero_le {j : ℕ} (hj : 1 ≤ j) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 400) :
    achDepth j 0 (symmWProbWith ε) ≤ 1 - (26 / 21 : ℝ) * (1 / 2 : ℝ) ^ j := by
  let μ : Measure ℝ := (uniformIccProb 0 1 zero_lt_one : Measure ℝ)
  let ν : Measure (Fin j → ℝ) := Measure.pi (fun _ : Fin j ↦ μ)
  let F : (Fin j → ℝ) → ℝ := fun u ↦ achKernel j 0 (fun k ↦ symmWMapWith ε (u k))
  have hF_meas : Measurable F := (measurable_achKernel j 0).comp
    (measurable_pi_iff.mpr fun k ↦ (measurable_symmWMapWith ε).comp (measurable_pi_apply k))
  rw [symmWProbWith, achDepth_def, integral_piProb_mapProb _ _ _ j (measurable_achKernel j 0)]
  change ∫ u : Fin j → ℝ, F u ∂ν ≤ 1 - (26 / 21 : ℝ) * (1 / 2 : ℝ) ^ j
  let A₀ : Set ℝ := Set.Ico 0 (1 / 2)
  let A₁ : Set ℝ := Set.Ioc (1 / 2) 1
  let S₀ : Set (Fin j → ℝ) := Set.univ.pi (fun _ ↦ A₀)
  let S₁ : Set (Fin j → ℝ) := Set.univ.pi (fun _ ↦ A₁)
  have hS₀ : MeasurableSet S₀ := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hS₁ : MeasurableSet S₁ := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hdisj : Disjoint S₀ S₁ := Set.disjoint_left.mpr fun u h0 h1 ↦ by
    let k₀ : Fin j := ⟨0, hj⟩
    linarith [(h0 k₀ (Set.mem_univ _)).2, (h1 k₀ (Set.mem_univ _)).1]
  have hbound : ∀ (u : Fin j → ℝ),
      (∀ k, u k ∈ A₀) ∨ (∀ k, u k ∈ A₁) → F u ≤ 8 / 21 := by
    intro u hu
    rw [show F u = achKernel j 0 (fun k ↦ symmWMapWith ε (u k)) from rfl,
      achKernel_def, dite_eq_left hj]
    have hnum : volume.real (hullGraphBody hj (fun k ↦ symmWMapWith ε (u k)) :
        Set (EuclideanSpace ℝ (Fin 2))) ≤ 19 / 50 := by
      rcases hu with h0 | h1
      · have h := volumeReal_wUpper_le hj (fun k ↦ symmWMapWith ε (u k)) (δ₁ := -ε) (δ₂ := ε)
          fun k ↦ ⟨symmDeltaWith ε (u k),
            (symmDeltaWith_mem_Icc hε0 (u k) (h0 k).1 (h0 k).2.le).1,
            (symmDeltaWith_mem_Icc hε0 (u k) (h0 k).1 (h0 k).2.le).2,
            symmWMapWith_apply_le (h0 k).2.le⟩
        linarith
      · have h := volumeReal_wLower_le hj (fun k ↦ symmWMapWith ε (u k)) (δ₁ := -ε) (δ₂ := ε)
          fun k ↦ ⟨symmDeltaWith ε (1 - u k),
            (symmDeltaWith_mem_Icc hε0 (1 - u k) (by linarith [(h1 k).2])
              (by linarith [(h1 k).1])).1,
            (symmDeltaWith_mem_Icc hε0 (1 - u k) (by linarith [(h1 k).2])
              (by linarith [(h1 k).1])).2,
            symmWMapWith_apply_gt (h1 k).1⟩
        linarith
    let k₀ : Fin j := ⟨0, hj⟩
    have hu_k₀ : 0 ≤ u k₀ ∧ u k₀ ≤ 1 := by
      rcases hu with h0 | h1
      · exact ⟨(h0 k₀).1, by linarith [(h0 k₀).2]⟩
      · exact ⟨by linarith [(h1 k₀).1], (h1 k₀).2⟩
    have hden : 399 / 400 ≤ volume.real (hullGraphBody (Nat.succ_pos j)
        (appendCurve (fun k ↦ symmWMapWith ε (u k)) 0) :
        Set (EuclideanSpace ℝ (Fin 2))) :=
      le_volumeReal_symmWWith_zero (Nat.succ_pos j) _ k₀.castSucc (Fin.last j) hε0 hε1
        hu_k₀.1 hu_k₀.2 (by simp [appendCurve_def]) (by simp [appendCurve_def])
    calc volume.real (hullGraphBody hj (fun k ↦ symmWMapWith ε (u k)) :
          Set (EuclideanSpace ℝ (Fin 2))) /
          volume.real (hullGraphBody (Nat.succ_pos j)
            (appendCurve (fun k ↦ symmWMapWith ε (u k)) 0) :
            Set (EuclideanSpace ℝ (Fin 2)))
        ≤ (19 / 50) / (399 / 400) := div_le_div₀ (by norm_num) hnum (by norm_num) hden
      _ = 8 / 21 := by norm_num
  let g0 : (Fin j → ℝ) → ℝ := S₀.indicator (fun _ ↦ (8 / 21 : ℝ))
  let g1 : (Fin j → ℝ) → ℝ := S₁.indicator (fun _ ↦ (8 / 21 : ℝ))
  let gc : (Fin j → ℝ) → ℝ := (S₀ ∪ S₁)ᶜ.indicator (fun _ ↦ (1 : ℝ))
  let g : (Fin j → ℝ) → ℝ := fun u ↦ g0 u + g1 u + gc u
  have hfg : ∀ u, F u ≤ g u := fun u ↦ by
    by_cases h0 : u ∈ S₀
    · have h1 : u ∉ S₁ := Set.disjoint_left.mp hdisj h0
      have hc : u ∉ (S₀ ∪ S₁)ᶜ := fun hc ↦ hc (Or.inl h0)
      simp only [g, g0, g1, gc, Set.indicator_of_mem h0, Set.indicator_of_notMem h1,
        Set.indicator_of_notMem hc, add_zero]
      exact hbound u (Or.inl fun k ↦ h0 k (Set.mem_univ k))
    · by_cases h1 : u ∈ S₁
      · have hc : u ∉ (S₀ ∪ S₁)ᶜ := fun hc ↦ hc (Or.inr h1)
        simp only [g, g0, g1, gc, Set.indicator_of_notMem h0, Set.indicator_of_mem h1,
          Set.indicator_of_notMem hc, zero_add, add_zero]
        exact hbound u (Or.inr fun k ↦ h1 k (Set.mem_univ k))
      · have hc : u ∈ (S₀ ∪ S₁)ᶜ := by simp [h0, h1]
        simp only [g, g0, g1, gc, Set.indicator_of_notMem h0, Set.indicator_of_notMem h1,
          Set.indicator_of_mem hc, zero_add]
        exact achKernel_le_one j 0 _
  have hint_F : Integrable F ν :=
    Integrable.of_bound hF_meas.aestronglyMeasurable 1
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs]; exact abs_achKernel_le_one j 0 _)
  have hi0 : Integrable g0 ν := (integrable_indicator_iff hS₀).mpr (integrable_const _).integrableOn
  have hi1 : Integrable g1 ν := (integrable_indicator_iff hS₁).mpr (integrable_const _).integrableOn
  have hic : Integrable gc ν :=
    (integrable_indicator_iff (hS₀.union hS₁).compl).mpr (integrable_const _).integrableOn
  have hmono : ∫ u, F u ∂ν ≤ ∫ u, g u ∂ν :=
    integral_mono hint_F ((hi0.add hi1).add hic) hfg
  have hreal0 : ν.real S₀ = (1 / 2 : ℝ) ^ j :=
    pi_uniformIcc01_branch_real j A₀ uniformIcc01_half_left
  have hreal1 : ν.real S₁ = (1 / 2 : ℝ) ^ j :=
    pi_uniformIcc01_branch_real j A₁ uniformIcc01_half_right
  have hrealc : ν.real (S₀ ∪ S₁)ᶜ = 1 - 2 * (1 / 2 : ℝ) ^ j := by
    rw [measureReal_compl (hS₀.union hS₁), measureReal_union hdisj hS₁, hreal0, hreal1,
      Measure.real, measure_univ, ENNReal.toReal_one]
    ring
  have hint_g : ∫ u, g u ∂ν = 1 - (26 / 21 : ℝ) * (1 / 2 : ℝ) ^ j := by
    rw [integral_add (f := fun u ↦ g0 u + g1 u) (g := gc) (hi0.add hi1) hic,
      integral_add (f := g0) (g := g1) hi0 hi1]
    simp only [g0, g1, gc, integral_indicator hS₀, integral_indicator hS₁,
      integral_indicator (hS₀.union hS₁).compl, setIntegral_const, smul_eq_mul,
      hreal0, hreal1, hrealc]
    ring
  exact hmono.trans_eq hint_g

private lemma achDepth_symmWProbWith_wCurve_ge {j : ℕ} (hj : 1 ≤ j) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 400) :
    1 - (326 / 401 : ℝ) * (1 / 2 : ℝ) ^ j - 8 * ε ≤
      achDepth j wCurve (symmWProbWith ε) := by
  let μ : Measure ℝ := (uniformIccProb 0 1 zero_lt_one : Measure ℝ)
  let ν : Measure (Fin j → ℝ) := Measure.pi (fun _ : Fin j ↦ μ)
  let F : (Fin j → ℝ) → ℝ := fun u ↦ achKernel j wCurve (fun k ↦ symmWMapWith ε (u k))
  have hF_meas : Measurable F := (measurable_achKernel j wCurve).comp
    (measurable_pi_iff.mpr fun k ↦ (measurable_symmWMapWith ε).comp (measurable_pi_apply k))
  rw [symmWProbWith, achDepth_def, integral_piProb_mapProb _ _ _ j (measurable_achKernel j wCurve)]
  change 1 - (326 / 401 : ℝ) * (1 / 2 : ℝ) ^ j - 8 * ε ≤ ∫ u : Fin j → ℝ, F u ∂ν
  let A₀ : Set ℝ := Set.Ico 0 (1 / 2)
  let A₁ : Set ℝ := Set.Ioc (1 / 2) 1
  let S₀ : Set (Fin j → ℝ) := Set.univ.pi (fun _ ↦ A₀)
  let S₁ : Set (Fin j → ℝ) := Set.univ.pi (fun _ ↦ A₁)
  let Sg : Set (Fin j → ℝ) := Set.univ.pi (fun _ ↦ A₀ ∪ A₁)
  let Sm : Set (Fin j → ℝ) := Sg \ (S₀ ∪ S₁)
  have hS₀ : MeasurableSet S₀ := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hS₁ : MeasurableSet S₁ := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hSg : MeasurableSet Sg :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico.union measurableSet_Ioc
  have hSm : MeasurableSet Sm := hSg.diff (hS₀.union hS₁)
  have hdisj01 : Disjoint S₀ S₁ := Set.disjoint_left.mpr fun u h0 h1 ↦ by
    let k₀ : Fin j := ⟨0, hj⟩
    linarith [(h0 k₀ (Set.mem_univ _)).2, (h1 k₀ (Set.mem_univ _)).1]
  have hS₀_sub : S₀ ⊆ Sg := fun u hu k hk ↦ Or.inl (hu k hk)
  have hS₁_sub : S₁ ⊆ Sg := fun u hu k hk ↦ Or.inr (hu k hk)
  have hden_box : ∀ u ∈ Sg,
      volume.real (hullGraphBody (Nat.succ_pos j)
        (appendCurve (fun k ↦ symmWMapWith ε (u k)) wCurve) :
        Set (EuclideanSpace ℝ (Fin 2))) ≤ 2 + 2 * ε := by
    intro u hu
    refine volumeReal_symmWWith_le_box (Nat.succ_pos j) _ hε0.le fun k ↦ ?_
    rcases eq_or_ne k (Fin.last j) with rfl | hne
    · exact Or.inl (by simp [appendCurve_def])
    · let i : Fin j := ⟨k.1, Fin.val_lt_last hne⟩
      have hk_eq : k = i.castSucc := Fin.ext rfl
      refine Or.inr ⟨u i, ?_, by simp [appendCurve_def, hk_eq]⟩
      rcases hu i (Set.mem_univ i) with h0 | h1
      · exact ⟨h0.1, by linarith [h0.2]⟩
      · exact ⟨by linarith [h1.1], h1.2⟩
  have hbound0 : ∀ u ∈ S₀, 1 - 6 * ε ≤ F u := by
    intro u hu
    let k₀ : Fin j := ⟨0, hj⟩
    have hk₀ := hu k₀ (Set.mem_univ k₀)
    have hnum : 3 / 8 ≤ volume.real (hullGraphBody hj (fun k ↦ symmWMapWith ε (u k)) :
        Set (EuclideanSpace ℝ (Fin 2))) :=
      le_volumeReal_wUpper hj _ k₀ (symmDeltaWith ε (u k₀))
        (symmWMapWith_apply_le hk₀.2.le)
    have hden : volume.real (hullGraphBody (Nat.succ_pos j)
        (appendCurve (fun k ↦ symmWMapWith ε (u k)) wCurve) :
        Set (EuclideanSpace ℝ (Fin 2))) ≤ 3 / 8 + 2 * ε := by
      have h := volumeReal_wUpper_le (Nat.succ_pos j)
        (appendCurve (fun k ↦ symmWMapWith ε (u k)) wCurve) (δ₁ := -ε) (δ₂ := ε)
        fun k ↦ by
          rcases eq_or_ne k (Fin.last j) with rfl | hne
          · exact ⟨0, by linarith, hε0.le, fun t ↦ by simp [appendCurve_def]⟩
          · let i : Fin j := ⟨k.1, Fin.val_lt_last hne⟩
            have hk_eq : k = i.castSucc := Fin.ext rfl
            have hi := hu i (Set.mem_univ i)
            exact ⟨symmDeltaWith ε (u i),
              (symmDeltaWith_mem_Icc hε0.le (u i) hi.1 hi.2.le).1,
              (symmDeltaWith_mem_Icc hε0.le (u i) hi.1 hi.2.le).2,
              fun t ↦ by simp [appendCurve_def, hk_eq, symmWMapWith_apply_le hi.2.le]⟩
      linarith
    have hdiv : 1 - 6 * ε ≤ (3 / 8 : ℝ) / (3 / 8 + 2 * ε) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    exact hdiv.trans (symmW_kernel_wCurve_ge hj _ (by norm_num) hnum hden)
  have hbound1 : ∀ u ∈ S₁, (75 / 401 : ℝ) ≤ F u := by
    intro u hu
    let k₀ : Fin j := ⟨0, hj⟩
    have hk₀ := hu k₀ (Set.mem_univ k₀)
    have hnum : 3 / 8 ≤ volume.real (hullGraphBody hj (fun k ↦ symmWMapWith ε (u k)) :
        Set (EuclideanSpace ℝ (Fin 2))) :=
      le_volumeReal_wLower hj _ k₀ (symmDeltaWith ε (1 - u k₀))
        (symmWMapWith_apply_gt hk₀.1)
    have hden : volume.real (hullGraphBody (Nat.succ_pos j)
        (appendCurve (fun k ↦ symmWMapWith ε (u k)) wCurve) :
        Set (EuclideanSpace ℝ (Fin 2))) ≤ 401 / 200 := by
      have h := hden_box u (hS₁_sub hu)
      linarith
    exact (by norm_num : (75 / 401 : ℝ) = (3 / 8) / (401 / 200)).trans_le
      (symmW_kernel_wCurve_ge hj _ (by norm_num) hnum hden)
  have hboundm : ∀ u ∈ Sm, 1 - 2 * ε ≤ F u := by
    intro u hu
    have hu_g : u ∈ Sg := hu.1
    have hn0 : u ∉ S₀ := fun h ↦ hu.2 (Or.inl h)
    have hn1 : u ∉ S₁ := fun h ↦ hu.2 (Or.inr h)
    have hex0 : ∃ k₀ : Fin j, u k₀ ∈ A₀ := by
      by_contra hnone
      push Not at hnone
      apply hn1
      intro k _
      exact (hu_g k (Set.mem_univ k)).resolve_left (hnone k)
    have hex1 : ∃ k₁ : Fin j, u k₁ ∈ A₁ := by
      by_contra hnone
      push Not at hnone
      apply hn0
      intro k _
      exact (hu_g k (Set.mem_univ k)).resolve_right (hnone k)
    obtain ⟨k₀, hk₀⟩ := hex0
    obtain ⟨k₁, hk₁⟩ := hex1
    let tZero : Set.Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
    let tOne : Set.Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
    obtain ⟨hd01, _⟩ := symmDeltaWith_mem_Icc hε0.le (u k₀) hk₀.1 hk₀.2.le
    obtain ⟨_, hd12⟩ :=
      symmDeltaWith_mem_Icc hε0.le (1 - u k₁) (by linarith [hk₁.2]) (by linarith [hk₁.1])
    have h0_top : planePt 0 (1 + symmDeltaWith ε (u k₀)) ∈
        convexHull ℝ (hullGraphSet (fun k ↦ symmWMapWith ε (u k))) :=
      planePt_mem_convexHull_hullGraphSet _ k₀ tZero rfl
        (by simp [symmWMapWith_apply_le hk₀.2.le]; norm_num)
    have h1_top : planePt 1 (1 + symmDeltaWith ε (u k₀)) ∈
        convexHull ℝ (hullGraphSet (fun k ↦ symmWMapWith ε (u k))) :=
      planePt_mem_convexHull_hullGraphSet _ k₀ tOne rfl
        (by simp [symmWMapWith_apply_le hk₀.2.le]; norm_num)
    have h0_bot : planePt 0 (-(1 + symmDeltaWith ε (1 - u k₁))) ∈
        convexHull ℝ (hullGraphSet (fun k ↦ symmWMapWith ε (u k))) :=
      planePt_mem_convexHull_hullGraphSet _ k₁ tZero rfl
        (by simp [symmWMapWith_apply_gt hk₁.1]; norm_num)
    have h1_bot : planePt 1 (-(1 + symmDeltaWith ε (1 - u k₁))) ∈
        convexHull ℝ (hullGraphSet (fun k ↦ symmWMapWith ε (u k))) :=
      planePt_mem_convexHull_hullGraphSet _ k₁ tOne rfl
        (by simp [symmWMapWith_apply_gt hk₁.1]; norm_num)
    have hnum : 2 - 2 * ε ≤ volume.real (hullGraphBody hj (fun k ↦ symmWMapWith ε (u k)) :
        Set (EuclideanSpace ℝ (Fin 2))) := by
      have h := volumeReal_subrect_le_hullGraphBody hj (fun k ↦ symmWMapWith ε (u k))
        h0_bot h1_bot h0_top h1_top (a' := -1 + ε) (b' := 1 - ε)
        (by linarith) (by linarith) (by linarith)
      linarith
    have hdiv : 1 - 2 * ε ≤ (2 - 2 * ε) / (2 + 2 * ε) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    exact hdiv.trans (symmW_kernel_wCurve_ge hj _ (by linarith) hnum (hden_box u hu_g))
  let g0 : (Fin j → ℝ) → ℝ := S₀.indicator (fun _ ↦ (1 - 6 * ε : ℝ))
  let g1 : (Fin j → ℝ) → ℝ := S₁.indicator (fun _ ↦ (75 / 401 : ℝ))
  let gm : (Fin j → ℝ) → ℝ := Sm.indicator (fun _ ↦ (1 - 2 * ε : ℝ))
  let g : (Fin j → ℝ) → ℝ := fun u ↦ g0 u + g1 u + gm u
  have hgf : ∀ u, g u ≤ F u := fun u ↦ by
    by_cases h0 : u ∈ S₀
    · have h1 : u ∉ S₁ := Set.disjoint_left.mp hdisj01 h0
      have hm : u ∉ Sm := fun hm ↦ hm.2 (Or.inl h0)
      simp only [g, g0, g1, gm, Set.indicator_of_mem h0, Set.indicator_of_notMem h1,
        Set.indicator_of_notMem hm, add_zero]
      exact hbound0 u h0
    · by_cases h1 : u ∈ S₁
      · have hm : u ∉ Sm := fun hm ↦ hm.2 (Or.inr h1)
        simp only [g, g0, g1, gm, Set.indicator_of_notMem h0, Set.indicator_of_mem h1,
          Set.indicator_of_notMem hm, zero_add, add_zero]
        exact hbound1 u h1
      · by_cases hm : u ∈ Sm
        · simp only [g, g0, g1, gm, Set.indicator_of_notMem h0, Set.indicator_of_notMem h1,
            Set.indicator_of_mem hm, zero_add]
          exact hboundm u hm
        · simp only [g, g0, g1, gm, Set.indicator_of_notMem h0, Set.indicator_of_notMem h1,
            Set.indicator_of_notMem hm, add_zero]
          exact achKernel_nonneg j wCurve _
  have hint_F : Integrable F ν :=
    Integrable.of_bound hF_meas.aestronglyMeasurable 1
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs]; exact abs_achKernel_le_one j wCurve _)
  have hi0 : Integrable g0 ν := (integrable_indicator_iff hS₀).mpr (integrable_const _).integrableOn
  have hi1 : Integrable g1 ν := (integrable_indicator_iff hS₁).mpr (integrable_const _).integrableOn
  have him : Integrable gm ν := (integrable_indicator_iff hSm).mpr (integrable_const _).integrableOn
  have hmono : ∫ u, g u ∂ν ≤ ∫ u, F u ∂ν :=
    integral_mono ((hi0.add hi1).add him) hint_F hgf
  have hreal0 : ν.real S₀ = (1 / 2 : ℝ) ^ j :=
    pi_uniformIcc01_branch_real j A₀ uniformIcc01_half_left
  have hreal1 : ν.real S₁ = (1 / 2 : ℝ) ^ j :=
    pi_uniformIcc01_branch_real j A₁ uniformIcc01_half_right
  have hμg : μ (A₀ ∪ A₁) = 1 := by
    have hdisjA : Disjoint A₀ A₁ := Set.disjoint_left.mpr fun u h0 h1 ↦ by linarith [h0.2, h1.1]
    rw [measure_union hdisjA measurableSet_Ioc]
    change (uniformIccProb 0 1 zero_lt_one : Measure ℝ) A₀ +
      (uniformIccProb 0 1 zero_lt_one : Measure ℝ) A₁ = 1
    rw [uniformIcc01_half_left, uniformIcc01_half_right, ← ENNReal.ofReal_add (by norm_num)
      (by norm_num)]
    norm_num
  have hrealg : ν.real Sg = 1 := by
    rw [Measure.real, show ν Sg = ∏ _ : Fin j, μ (A₀ ∪ A₁) from Measure.pi_pi _ _, hμg,
      Finset.prod_const_one, ENNReal.toReal_one]
  have hrealm : ν.real Sm = 1 - 2 * (1 / 2 : ℝ) ^ j := by
    rw [Measure.real, show Sm = Sg \ (S₀ ∪ S₁) from rfl,
      measure_sdiff (Set.union_subset hS₀_sub hS₁_sub) (hS₀.union hS₁).nullMeasurableSet
        (measure_ne_top ν _),
      ENNReal.toReal_sub_of_le (measure_mono (Set.union_subset hS₀_sub hS₁_sub))
        (measure_ne_top ν Sg)]
    change ν.real Sg - ν.real (S₀ ∪ S₁) = 1 - 2 * (1 / 2 : ℝ) ^ j
    rw [hrealg, measureReal_union hdisj01 hS₁, hreal0, hreal1]
    ring
  have hint_g : ∫ u, g u ∂ν = (1 - 6 * ε) * (1 / 2 : ℝ) ^ j +
      (75 / 401 : ℝ) * (1 / 2 : ℝ) ^ j + (1 - 2 * ε) * (1 - 2 * (1 / 2 : ℝ) ^ j) := by
    rw [integral_add (f := fun u ↦ g0 u + g1 u) (g := gm) (hi0.add hi1) him,
      integral_add (f := g0) (g := g1) hi0 hi1]
    simp only [g0, g1, gm, integral_indicator hS₀, integral_indicator hS₁,
      integral_indicator hSm, setIntegral_const, smul_eq_mul, hreal0, hreal1, hrealm]
    ring
  have hp1 : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j := by positivity
  have halg : 1 - (326 / 401 : ℝ) * (1 / 2 : ℝ) ^ j - 8 * ε ≤ ∫ u, g u ∂ν := by
    rw [hint_g]
    nlinarith
  exact halg.trans hmono

private lemma achDepth_symmWProbWith_zero_lt_wCurve {j J : ℕ} (hj : 1 ≤ j) (hjJ : j ≤ J) :
    let ε : ℝ := (1 / 400 : ℝ) * (1 / 2 : ℝ) ^ J
    achDepth j 0 (symmWProbWith ε) < achDepth j wCurve (symmWProbWith ε) := by
  intro ε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 400 := by
    have hp : (1 / 2 : ℝ) ^ J ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp [ε]
    nlinarith
  have h0 := achDepth_symmWProbWith_zero_le hj hε0.le hε1
  have hw := achDepth_symmWProbWith_wCurve_ge hj hε0 hε1
  have hp_le : (1 / 2 : ℝ) ^ J ≤ (1 / 2 : ℝ) ^ j :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hjJ
  have hp_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
  have hdiff : 8 * ε < (26 / 21 - 326 / 401 : ℝ) * (1 / 2 : ℝ) ^ j := by
    dsimp [ε]
    nlinarith
  linarith

/-- Degree-`2` population ACH depth `achDepth 2` does not satisfy `IsMaximalAtCenterDepth`
(Proposition 3.1, Appendix A.5.1, `Robust_FSD_arxiv.tex:227,537-554`): the
non-atomic distribution `symmWProb` is point-symmetric around `0`, yet
`achDepth 2 0 symmWProb < achDepth 2 wCurve symmWProb`. -/
theorem not_isMaximalAtCenterDepth_achDepth_two : ¬ IsMaximalAtCenterDepth (achDepth 2) := by
  intro hmax
  rw [isMaximalAtCenterDepth_def] at hmax
  have hsup := hmax symmWProb 0
    (nullSingletonClass_symmWProbWith (by norm_num) le_rfl)
    (isPointSymmetricAround_symmWProbWith (1 / 400))
  have hbdd : BddAbove (Set.range fun x : Curve ↦ achDepth 2 x symmWProb) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact achDepth_le_one 2 x symmWProb
  have hle : achDepth 2 wCurve symmWProb ≤ achDepth 2 0 symmWProb :=
    hsup ▸ le_csSup hbdd (Set.mem_range_self wCurve)
  have h0 := achDepth_symmWProbWith_zero_le (by decide : 1 ≤ 2) (by norm_num) le_rfl
  have hw := achDepth_symmWProbWith_wCurve_ge (by decide : 1 ≤ 2) (by norm_num) le_rfl
  change achDepth 2 0 symmWProb ≤ _ at h0
  change _ ≤ achDepth 2 wCurve symmWProb at hw
  norm_num at h0 hw
  linarith

/-- Average population ACH depth `avgAchDepth 2` does not satisfy `IsMaximalAtCenterDepth`
(Proposition 3.1, Appendix A.5.1, `Robust_FSD_arxiv.tex:227,537-554`): for the
non-atomic point-symmetric distribution `symmWProb` around `0`,
`avgAchDepth 2 0 symmWProb < avgAchDepth 2 wCurve symmWProb`. -/
theorem not_isMaximalAtCenterDepth_avgAchDepth_two : ¬ IsMaximalAtCenterDepth (avgAchDepth 2) := by
  intro hmax
  rw [isMaximalAtCenterDepth_def] at hmax
  have hsup := hmax symmWProb 0
    (nullSingletonClass_symmWProbWith (by norm_num) le_rfl)
    (isPointSymmetricAround_symmWProbWith (1 / 400))
  have hbdd : BddAbove (Set.range fun x : Curve ↦ avgAchDepth 2 x symmWProb) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact avgAchDepth_le_one 2 x symmWProb
  have hle : avgAchDepth 2 wCurve symmWProb ≤ avgAchDepth 2 0 symmWProb :=
    hsup ▸ le_csSup hbdd (Set.mem_range_self wCurve)
  have h01 := achDepth_symmWProbWith_zero_le (le_refl 1) (by norm_num) le_rfl
  have h02 := achDepth_symmWProbWith_zero_le (by decide : 1 ≤ 2) (by norm_num) le_rfl
  have hw1 := achDepth_symmWProbWith_wCurve_ge (le_refl 1) (by norm_num) le_rfl
  have hw2 := achDepth_symmWProbWith_wCurve_ge (by decide : 1 ≤ 2) (by norm_num) le_rfl
  change achDepth 1 0 symmWProb ≤ _ at h01
  change achDepth 2 0 symmWProb ≤ _ at h02
  change _ ≤ achDepth 1 wCurve symmWProb at hw1
  change _ ≤ achDepth 2 wCurve symmWProb at hw2
  rw [avgAchDepth_def, avgAchDepth_def, show Finset.Icc 1 2 = insert 1 {2} from rfl] at hle
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
    Finset.sum_singleton] at hle
  norm_num at h01 h02 hw1 hw2
  linarith

/-- For every `1 ≤ J`, degree-`J` population ACH depth `achDepth J` does not satisfy
`IsMaximalAtCenterDepth` (Proposition 3.1, Appendix A.5.1,
`Robust_FSD_arxiv.tex:227,537-554`): the non-atomic distribution `symmWProbWith ε` (with
`ε = 1 / (400 * 2 ^ J)`) is point-symmetric around `0`, yet achieves strictly greater depth at
`wCurve` than at `0`. -/
theorem not_isMaximalAtCenterDepth_achDepth {J : ℕ} (hJ : 1 ≤ J) :
    ¬ IsMaximalAtCenterDepth (achDepth J) := by
  intro hmax
  rw [isMaximalAtCenterDepth_def] at hmax
  let ε : ℝ := (1 / 400 : ℝ) * (1 / 2 : ℝ) ^ J
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 400 := by
    have hp : (1 / 2 : ℝ) ^ J ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp [ε]
    nlinarith
  have hsup := hmax (symmWProbWith ε) 0 (nullSingletonClass_symmWProbWith hε0 hε1)
    (isPointSymmetricAround_symmWProbWith ε)
  have hbdd : BddAbove (Set.range fun x : Curve ↦ achDepth J x (symmWProbWith ε)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact achDepth_le_one J x (symmWProbWith ε)
  have hle : achDepth J wCurve (symmWProbWith ε) ≤ achDepth J 0 (symmWProbWith ε) :=
    hsup ▸ le_csSup hbdd (Set.mem_range_self wCurve)
  have hlt := achDepth_symmWProbWith_zero_lt_wCurve hJ le_rfl
  linarith

/-- For every `1 ≤ J`, average population ACH depth `avgAchDepth J` does not satisfy
`IsMaximalAtCenterDepth` (Proposition 3.1, Appendix A.5.1,
`Robust_FSD_arxiv.tex:227,537-554`): the non-atomic distribution `symmWProbWith ε` (with
`ε = 1 / (400 * 2 ^ J)`) is point-symmetric around `0`, yet achieves strictly greater depth at
`wCurve` than at `0`. -/
theorem not_isMaximalAtCenterDepth_avgAchDepth {J : ℕ} (hJ : 1 ≤ J) :
    ¬ IsMaximalAtCenterDepth (avgAchDepth J) := by
  intro hmax
  rw [isMaximalAtCenterDepth_def] at hmax
  let ε : ℝ := (1 / 400 : ℝ) * (1 / 2 : ℝ) ^ J
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 400 := by
    have hp : (1 / 2 : ℝ) ^ J ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp [ε]
    nlinarith
  have hsup := hmax (symmWProbWith ε) 0 (nullSingletonClass_symmWProbWith hε0 hε1)
    (isPointSymmetricAround_symmWProbWith ε)
  have hbdd : BddAbove (Set.range fun x : Curve ↦ avgAchDepth J x (symmWProbWith ε)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact avgAchDepth_le_one J x (symmWProbWith ε)
  have hle : avgAchDepth J wCurve (symmWProbWith ε) ≤ avgAchDepth J 0 (symmWProbWith ε) :=
    hsup ▸ le_csSup hbdd (Set.mem_range_self wCurve)
  have hsum : ∑ j ∈ Finset.Icc 1 J, achDepth j 0 (symmWProbWith ε) <
      ∑ j ∈ Finset.Icc 1 J, achDepth j wCurve (symmWProbWith ε) :=
    Finset.sum_lt_sum
      (fun j hj ↦ (achDepth_symmWProbWith_zero_lt_wCurve
        (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).le)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hJ⟩, achDepth_symmWProbWith_zero_lt_wCurve le_rfl hJ⟩
  have hJpos : (0 : ℝ) < (J : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hJ)
  rw [avgAchDepth_def, avgAchDepth_def] at hle
  linarith [mul_lt_mul_of_pos_left hsum hJpos]

end Papers.arxiv_1910_04085

end
