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

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_1910_04085.Properties

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Planar Convex-Hull Area Computations and Shift Non-Invariance Counterexamples

This module develops exact planar convex-hull area bounds for curve graphs, measure pushforward
and finite-uniform depth computation formulas on `Curve`, and the counterexamples
showing that ACH depth is not invariant under general functional shifts `x ↦ x + b` in
Proposition 3.1 of Staerman, Mozharovskyi, and Clémençon (`arXiv:1910.04085v2`):

- **Planar convex-hull area bounds and exact integrals**:
  `volumeReal_hullGraphBody_le_integral`,
  `planePt_mem_convexHull_hullGraphSet`,
  `planePt_seg_mem_convexHull`, `planePt_vert_mem_convexHull`,
  `volumeReal_rect_le_hullGraphBody`,
  `volumeReal_hullGraphBody_eq_of_hullGraphSet_eq`,
  `volumeReal_hullGraphBody_rect_eq`,
  `volumeReal_hullGraphBody_const_eq`, and
  `volumeReal_hullGraphBody_tent_band_eq`.
- **Probability measure helpers on `Curve`**: `uniformFinProb`,
  `uniformIccProb`, `uniformIccProb_apply`,
  `mapProb`, `coe_mapProb`,
  `integral_piProb_mapProb`, `achDepth_mapProb_one`,
  `achDepth_mapProb_two`, `achDepth_uniformFinProb`,
  `achDepth_uniformFinProb_one`, `achDepth_uniformFinProb_two`,
  `achKernel_two_diag`, `achKernel_two_swap`, and
  `nullSingletonClass_mapProb_Icc`.
- **Functional shift non-invariance (Proposition 3.1, Appendix A.1.1,
  `Robust_FSD_arxiv.tex:227,429-436`)**:
  `not_functionalShiftInvariant_achDepth_one`,
  `not_functionalShiftInvariant_achDepth_two`,
  `not_functionalShiftInvariant_avgAchDepth_two`, and
  `not_scalarAffineInvariant_at_zero`.

## Source correspondence

Source: `Robust_FSD_arxiv.tex` (`arXiv:1910.04085v2`).

- Proposition 3.1, Appendix A.1.1 (`The case of a, b \in \mathcal{X}` and the
  `a ≠ 0` guard in `Affine-invariance`, `Robust_FSD_arxiv.tex:426`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open Filter Finset MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_1910_04085

/-! ### Planar Convex-Hull Area Bounds and Exact Piecewise-Linear Integrals -/

private lemma convexOn_Icc_affine (m q : ℝ) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t ↦ m * t + q) :=
  ⟨convex_Icc 0 1, fun t₁ _ t₂ _ a b _ _ hab ↦ le_of_eq (by
    simp only [smul_eq_mul]
    calc m * (a * t₁ + b * t₂) + q
        = m * (a * t₁ + b * t₂) + (a + b) * q := by rw [hab, one_mul]
      _ = a * (m * t₁ + q) + b * (m * t₂ + q) := by ring)⟩

private lemma concaveOn_Icc_affine (m q : ℝ) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun t ↦ m * t + q) :=
  ⟨convex_Icc 0 1, fun t₁ _ t₂ _ a b _ _ hab ↦ le_of_eq (by
    simp only [smul_eq_mul]
    calc a * (m * t₁ + q) + b * (m * t₂ + q)
        = m * (a * t₁ + b * t₂) + (a + b) * q := by ring
      _ = m * (a * t₁ + b * t₂) + q := by rw [hab, one_mul])⟩

/-- Symmetric tent roof `t ↦ b + (c - b) * (1 - |2 * t - 1|)` is concave on `[0, 1]` for `b ≤ c`.
-/
private lemma concaveOn_Icc_tent_add {b c : ℝ} (hbc : b ≤ c) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun t ↦ b + (c - b) * (1 - |2 * t - 1|)) := by
  have hcb : 0 ≤ c - b := sub_nonneg.mpr hbc
  have hfun : (fun t : ℝ ↦ b + (c - b) * (1 - |2 * t - 1|)) =
      ((fun t ↦ 2 * (c - b) * t + b) ⊓ (fun t ↦ -2 * (c - b) * t + (2 * c - b))) := by
    ext t
    change b + (c - b) * (1 - |2 * t - 1|) =
      min (2 * (c - b) * t + b) (-2 * (c - b) * t + (2 * c - b))
    rcases le_total (2 * t - 1) 0 with ht | ht
    · have habs : |2 * t - 1| = 1 - 2 * t := by rw [abs_of_nonpos ht]; ring
      have hmin : 2 * (c - b) * t + b ≤ -2 * (c - b) * t + (2 * c - b) := by nlinarith
      rw [habs, min_eq_left hmin]
      ring
    · have habs : |2 * t - 1| = 2 * t - 1 := abs_of_nonneg ht
      have hmin : -2 * (c - b) * t + (2 * c - b) ≤ 2 * (c - b) * t + b := by nlinarith
      rw [habs, min_eq_right hmin]
      ring
  rw [hfun]
  exact (concaveOn_Icc_affine _ _).inf (concaveOn_Icc_affine _ _)

/-- Upper bound on `volume.real (hullGraphBody hj xs)` by the integral of `hi - lo` for any
convex lower envelope `lo` and concave upper envelope `hi`. -/
theorem volumeReal_hullGraphBody_le_integral {j : ℕ} (hj : 1 ≤ j) (xs : Fin j → Curve)
    {lo hi : ℝ → ℝ} (hlo_meas : Measurable lo) (hhi_meas : Measurable hi)
    (hlo_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) lo)
    (hhi_conc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) hi)
    (hlo_le : ∀ k : Fin j, ∀ t : Set.Icc (0 : ℝ) 1, lo t ≤ xs k t)
    (hle_hi : ∀ k : Fin j, ∀ t : Set.Icc (0 : ℝ) 1, xs k t ≤ hi t)
    (hlo_int : IntegrableOn lo (Set.Icc 0 1)) (hhi_int : IntegrableOn hi (Set.Icc 0 1)) :
    volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) ≤
      ∫ t in Set.Icc (0 : ℝ) 1, (hi t - lo t) := by
  let R : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ lo (p 0) ≤ p 1 ∧ p 1 ≤ hi (p 0)}
  have hR_conv : Convex ℝ R := by
    intro p hp q hq a b ha hb hab
    change (a • p + b • q) 0 ∈ Set.Icc (0 : ℝ) 1 ∧
      lo ((a • p + b • q) 0) ≤ (a • p + b • q) 1 ∧
      (a • p + b • q) 1 ≤ hi ((a • p + b • q) 0)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hlo_pt : lo (a * p 0 + b * q 0) ≤ a * lo (p 0) + b * lo (q 0) := by
      simpa only [smul_eq_mul] using hlo_conv.2 hp.1 hq.1 ha hb hab
    have hhi_pt : a * hi (p 0) + b * hi (q 0) ≤ hi (a * p 0 + b * q 0) := by
      simpa only [smul_eq_mul] using hhi_conc.2 hp.1 hq.1 ha hb hab
    refine ⟨⟨by nlinarith [hp.1.1, hq.1.1], by nlinarith [hp.1.2, hq.1.2]⟩, ?_, ?_⟩
    · exact hlo_pt.trans (by nlinarith [hp.2.1, hq.2.1])
    · exact (by nlinarith [hp.2.2, hq.2.2] :
        a * p 1 + b * q 1 ≤ a * hi (p 0) + b * hi (q 0)).trans hhi_pt
  have hsub : (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R := by
    rw [coe_hullGraphBody]
    refine convexHull_min ?_ hR_conv
    intro p hp
    rw [hullGraphSet_def, Set.mem_iUnion] at hp
    obtain ⟨k, hp_k⟩ := hp
    obtain ⟨t, h0, h1⟩ := (mem_curveGraph_iff (xs k) p).mp hp_k
    refine ⟨h0 ▸ t.2, ?_, ?_⟩ <;> rw [h0, h1]
    · exact hlo_le k t
    · exact hle_hi k t
  have hle_pt : ∀ t ∈ Set.Icc (0 : ℝ) 1, lo t ≤ hi t := fun t ht ↦
    (hlo_le ⟨0, hj⟩ ⟨t, ht⟩).trans (hle_hi ⟨0, hj⟩ ⟨t, ht⟩)
  let S : Set (ℝ × ℝ) := {q | q.1 ∈ Set.Icc (0 : ℝ) 1 ∧ lo q.1 ≤ q.2 ∧ q.2 ≤ hi q.1}
  have hS_meas : MeasurableSet S :=
    (measurable_fst measurableSet_Icc).inter
      ((measurableSet_le (hlo_meas.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hhi_meas.comp measurable_fst)))
  have hpre : R = EuclideanSpace.finTwoMeasurableEquiv ⁻¹' S := rfl
  have hslice : (fun t : ℝ ↦ (volume : Measure ℝ) (Prod.mk t ⁻¹' S)) =
      (Set.Icc (0 : ℝ) 1).indicator (fun t ↦ ENNReal.ofReal (hi t - lo t)) := by
    ext t
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · have hset : Prod.mk t ⁻¹' S = Set.Icc (lo t) (hi t) := by
        ext y
        simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc]
        exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨ht, h1, h2⟩⟩
      rw [Set.indicator_of_mem ht, hset, Real.volume_Icc]
    · have hset : Prod.mk t ⁻¹' S = ∅ := by
        ext y
        simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_and]
        intro hmem
        exact absurd hmem ht
      rw [Set.indicator_of_notMem ht, hset, measure_empty]
  have hnonneg : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 ≤ hi t - lo t :=
    ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ sub_nonneg.mpr (hle_pt t ht)
  have hint_nonneg : 0 ≤ ∫ t in Set.Icc (0 : ℝ) 1, (hi t - lo t) :=
    setIntegral_nonneg measurableSet_Icc fun t ht ↦ sub_nonneg.mpr (hle_pt t ht)
  have hvol_eq : volume R = ENNReal.ofReal (∫ t in Set.Icc (0 : ℝ) 1, (hi t - lo t)) := by
    rw [hpre, EuclideanSpace.measurePreserving_finTwoMeasurableEquiv.measure_preimage
      hS_meas.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_apply hS_meas,
      hslice, lintegral_indicator measurableSet_Icc,
      ← ofReal_integral_eq_lintegral_ofReal (f := fun t ↦ hi t - lo t) (hhi_int.sub hlo_int)
        hnonneg]
  calc volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2)))
      ≤ volume.real R := measureReal_mono hsub (hvol_eq ▸ ENNReal.ofReal_ne_top)
    _ = ∫ t in Set.Icc (0 : ℝ) 1, (hi t - lo t) := by
        rw [Measure.real, hvol_eq, ENNReal.toReal_ofReal hint_nonneg]

/-- Exact integral of an affine function `m * t + q` over `a..b` (`a ≤ b`) for any function
agreeing with `m * t + q` on `Set.Icc a b`. -/
theorem intervalIntegral_eq_of_eqOn {a b m q : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (heq : ∀ t ∈ Set.Icc a b, f t = m * t + q) :
    ∫ t in a..b, f t = (m * (b * b / 2) + q * b) - (m * (a * a / 2) + q * a) := by
  have hcongr : ∫ t in a..b, f t = ∫ t in a..b, (m * t + q) := by
    refine intervalIntegral.integral_congr fun t ht ↦ heq t ?_
    rwa [Set.uIcc_of_le hab] at ht
  rw [hcongr]
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ ↦ m * (x * x / 2) + q * x) (m * t + q) t := by
    intro t _
    have hm : HasDerivAt (fun x : ℝ ↦ x * x) (1 * t + t * 1) t :=
      (hasDerivAt_id t).mul (hasDerivAt_id t)
    have hd : HasDerivAt (fun x : ℝ ↦ m * (x * x / 2)) (m * ((1 * t + t * 1) / 2)) t :=
      (hm.div_const 2).const_mul m
    have hq : HasDerivAt (fun x : ℝ ↦ q * x) (q * 1) t := (hasDerivAt_id t).const_mul q
    have hadd := hd.add hq
    rwa [show m * ((1 * t + t * 1) / 2) + q * 1 = m * t + q by ring] at hadd
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul continuous_id).add continuous_const).continuousOn.intervalIntegrable

private lemma integral_Icc_tent_sub_const (a b c : ℝ) :
    ∫ t in Set.Icc (0 : ℝ) 1, ((b + (c - b) * (1 - |2 * t - 1|)) - a) =
      (b - a) + (c - b) / 2 := by
  let f : ℝ → ℝ := fun t ↦ (b + (c - b) * (1 - |2 * t - 1|)) - a
  have hf_cont : Continuous f := by
    have h1 : Continuous (fun t : ℝ ↦ 2 * t - 1) :=
      (continuous_const.mul continuous_id).sub continuous_const
    exact (continuous_const.add (continuous_const.mul (continuous_const.sub h1.abs))).sub
      continuous_const
  have h01 : ∫ t in (0 : ℝ)..(1 / 2), f t =
      (2 * (c - b) * ((1 / 2) * (1 / 2) / 2) + (b - a) * (1 / 2)) -
      (2 * (c - b) * (0 * 0 / 2) + (b - a) * 0) := by
    refine intervalIntegral_eq_of_eqOn (by norm_num) fun t ht ↦ ?_
    rw [Set.mem_Icc] at ht
    have hle : 2 * t - 1 ≤ 0 := by linarith [ht.2]
    have habs : |2 * t - 1| = 1 - 2 * t := by rw [abs_of_nonpos hle]; ring
    simp only [f, habs]
    ring
  have h12 : ∫ t in (1 / 2 : ℝ)..1, f t =
      (-2 * (c - b) * (1 * 1 / 2) + (2 * c - b - a) * 1) -
      (-2 * (c - b) * ((1 / 2) * (1 / 2) / 2) + (2 * c - b - a) * (1 / 2)) := by
    refine intervalIntegral_eq_of_eqOn (by norm_num) fun t ht ↦ ?_
    rw [Set.mem_Icc] at ht
    have hge : 0 ≤ 2 * t - 1 := by linarith [ht.1]
    have habs : |2 * t - 1| = 2 * t - 1 := abs_of_nonneg hge
    simp only [f, habs]
    ring
  have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf_cont.continuousOn.intervalIntegrable (a := (0 : ℝ)) (b := 1 / 2))
    (hf_cont.continuousOn.intervalIntegrable (a := (1 / 2 : ℝ)) (b := 1))
  change ∫ t in Set.Icc (0 : ℝ) 1, f t = (b - a) + (c - b) / 2
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← hadj, h01, h12]
  ring

/-- Canonical point on a curve graph belongs to the convex hull of `hullGraphSet xs`. -/
theorem planePt_mem_convexHull_hullGraphSet {j : ℕ} (xs : Fin j → Curve)
    (k : Fin j) (t : Set.Icc (0 : ℝ) 1) {τ y : ℝ} (hτ : (t : ℝ) = τ) (hy : xs k t = y) :
    planePt τ y ∈ convexHull ℝ (hullGraphSet xs) := by
  rw [← hτ, ← hy]
  exact subset_convexHull ℝ _ (Set.mem_iUnion.mpr ⟨k, planePt_mem_curveGraph (xs k) t⟩)

/-- Line-segment interpolation between two points in a planar convex hull. -/
theorem planePt_seg_mem_convexHull {S : Set (EuclideanSpace ℝ (Fin 2))}
    {t₀ y₀ t₁ y₁ u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (h₀ : planePt t₀ y₀ ∈ convexHull ℝ S) (h₁ : planePt t₁ y₁ ∈ convexHull ℝ S) :
    planePt ((1 - u) * t₀ + u * t₁) ((1 - u) * y₀ + u * y₁) ∈ convexHull ℝ S := by
  have heq : planePt ((1 - u) * t₀ + u * t₁) ((1 - u) * y₀ + u * y₁) =
      (1 - u) • planePt t₀ y₀ + u • planePt t₁ y₁ := by
    ext i
    fin_cases i <;> simp
  rw [heq]
  exact convex_convexHull ℝ S h₀ h₁ (sub_nonneg.mpr hu1) hu0 (sub_add_cancel 1 u)

/-- Vertical segment interpolation at fixed time `t` inside a planar convex hull. -/
theorem planePt_vert_mem_convexHull {S : Set (EuclideanSpace ℝ (Fin 2))}
    {t y₀ y₁ y : ℝ} (hy0 : y₀ ≤ y) (hy1 : y ≤ y₁)
    (h₀ : planePt t y₀ ∈ convexHull ℝ S) (h₁ : planePt t y₁ ∈ convexHull ℝ S) :
    planePt t y ∈ convexHull ℝ S := by
  by_cases h_eq : y₀ = y₁
  · exact (le_antisymm (h_eq ▸ hy1) hy0) ▸ h₀
  · have hpos : 0 < y₁ - y₀ := sub_pos.mpr (lt_of_le_of_ne (hy0.trans hy1) h_eq)
    have hne : y₁ - y₀ ≠ 0 := hpos.ne'
    have hseg := planePt_seg_mem_convexHull (div_nonneg (sub_nonneg.mpr hy0) hpos.le)
      ((div_le_one hpos).mpr (sub_le_sub_right hy1 y₀)) h₀ h₁
    convert hseg using 2
    · ring
    · field_simp
      ring

/-- Containment of a vertical curve-bounded band `{p | p 0 ∈ [0, 1] ∧ lo (p 0) ≤ p 1 ≤ hi (p 0)}`
inside `hullGraphBody hj xs`. -/
theorem verticalBand_subset_hullGraphBody {j : ℕ} (hj : 1 ≤ j)
    (xs : Fin j → Curve) {lo hi : ℝ → ℝ}
    (hbot : ∀ t ∈ Set.Icc (0 : ℝ) 1, planePt t (lo t) ∈ convexHull ℝ (hullGraphSet xs))
    (htop : ∀ t ∈ Set.Icc (0 : ℝ) 1, planePt t (hi t) ∈ convexHull ℝ (hullGraphSet xs)) :
    {p : EuclideanSpace ℝ (Fin 2) |
      p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ lo (p 0) ≤ p 1 ∧ p 1 ≤ hi (p 0)} ⊆
      (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [coe_hullGraphBody]
  rintro p ⟨ht, hloy, hyhi⟩
  have hp_eq : p = planePt (p 0) (p 1) := by
    ext i
    fin_cases i <;> rfl
  rw [hp_eq]
  exact planePt_vert_mem_convexHull hloy hyhi (hbot (p 0) ht) (htop (p 0) ht)

private lemma volumeReal_pentagon_le_hullGraphBody {j : ℕ} (hj : 1 ≤ j) (xs : Fin j → Curve)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (ha0 : planePt 0 a ∈ convexHull ℝ (hullGraphSet xs))
    (ha1 : planePt 1 a ∈ convexHull ℝ (hullGraphSet xs))
    (hb0 : planePt 0 b ∈ convexHull ℝ (hullGraphSet xs))
    (hc : planePt (1 / 2) c ∈ convexHull ℝ (hullGraphSet xs))
    (hb1 : planePt 1 b ∈ convexHull ℝ (hullGraphSet xs)) :
    (b - a) + (c - b) / 2 ≤
      volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) := by
  let hi : ℝ → ℝ := fun t ↦ b + (c - b) * (1 - |2 * t - 1|)
  let R : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ a ≤ p 1 ∧ p 1 ≤ hi (p 0)}
  have hsub : R ⊆ (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) := by
    dsimp only [R]
    refine verticalBand_subset_hullGraphBody hj xs (lo := fun _ ↦ a) (hi := hi) ?_ ?_
    · rintro t ⟨ht0, ht1⟩
      have hseg := planePt_seg_mem_convexHull ht0 ht1 ha0 ha1
      convert hseg using 2 <;> ring
    · rintro t ⟨ht0, ht1⟩
      rcases le_total t (1 / 2) with hth | hth
      · have habs : |2 * t - 1| = 1 - 2 * t := by rw [abs_of_nonpos (by linarith)]; ring
        have hseg := planePt_seg_mem_convexHull (by linarith : 0 ≤ 2 * t)
          (by linarith : 2 * t ≤ 1) hb0 hc
        convert hseg using 2
        · ring
        · simp only [hi, habs]
          ring
      · have habs : |2 * t - 1| = 2 * t - 1 := abs_of_nonneg (by linarith)
        have hseg := planePt_seg_mem_convexHull (by linarith : 0 ≤ 2 * (1 - t))
          (by linarith : 2 * (1 - t) ≤ 1) hb1 hc
        convert hseg using 2
        · ring
        · simp only [hi, habs]
          ring
  have hhi_cont : Continuous hi := by
    have h1 : Continuous (fun t : ℝ ↦ 2 * t - 1) :=
      (continuous_const.mul continuous_id).sub continuous_const
    exact continuous_const.add (continuous_const.mul (continuous_const.sub h1.abs))
  have hle_pt : ∀ t ∈ Set.Icc (0 : ℝ) 1, a ≤ hi t := fun t ht ↦ by
    have habs : |2 * t - 1| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hmul : 0 ≤ (c - b) * (1 - |2 * t - 1|) :=
      mul_nonneg (sub_nonneg.mpr hbc) (sub_nonneg.mpr habs)
    dsimp only [hi]
    linarith
  have hvol_R : volume.real R = (b - a) + (c - b) / 2 := by
    rw [EuclideanSpace.volumeReal_region_Icc measurable_const hhi_cont.measurable hle_pt
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) hhi_cont.continuousOn.integrableOn_Icc]
    exact integral_Icc_tent_sub_const a b c
  exact hvol_R ▸ measureReal_mono hsub (hullGraphBody hj xs).isCompact.measure_ne_top

/-- Lower bound on `volume.real (hullGraphBody hj xs)` from four corners of an axis-aligned
rectangle inside `convexHull ℝ (hullGraphSet xs)`. -/
theorem volumeReal_rect_le_hullGraphBody {j : ℕ} (hj : 1 ≤ j) (xs : Fin j → Curve)
    {a b : ℝ} (hab : a ≤ b)
    (ha0 : planePt 0 a ∈ convexHull ℝ (hullGraphSet xs))
    (ha1 : planePt 1 a ∈ convexHull ℝ (hullGraphSet xs))
    (hb0 : planePt 0 b ∈ convexHull ℝ (hullGraphSet xs))
    (hb1 : planePt 1 b ∈ convexHull ℝ (hullGraphSet xs)) :
    b - a ≤ volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hmid : planePt (1 / 2 : ℝ) b ∈ convexHull ℝ (hullGraphSet xs) := by
    have hseg := planePt_seg_mem_convexHull (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) hb0 hb1
    convert hseg using 2 <;> ring
  have h := volumeReal_pentagon_le_hullGraphBody hj xs hab le_rfl ha0 ha1 hb0 hmid hb1
  linarith

/-- Lower bound `b' - a'` on `volume.real (hullGraphBody hj xs)` for any sub-interval
`[a', b'] ⊆ [a, b]` between four rectangular corners inside `convexHull ℝ (hullGraphSet xs)`. -/
theorem volumeReal_subrect_le_hullGraphBody {j : ℕ} (hj : 1 ≤ j) (xs : Fin j → Curve)
    {a b : ℝ}
    (ha0 : planePt 0 a ∈ convexHull ℝ (hullGraphSet xs))
    (ha1 : planePt 1 a ∈ convexHull ℝ (hullGraphSet xs))
    (hb0 : planePt 0 b ∈ convexHull ℝ (hullGraphSet xs))
    (hb1 : planePt 1 b ∈ convexHull ℝ (hullGraphSet xs))
    {a' b' : ℝ} (haa' : a ≤ a') (ha'b' : a' ≤ b') (hb'b : b' ≤ b) :
    b' - a' ≤ volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) :=
  volumeReal_rect_le_hullGraphBody hj xs ha'b'
    (planePt_vert_mem_convexHull haa' (ha'b'.trans hb'b) ha0 hb0)
    (planePt_vert_mem_convexHull haa' (ha'b'.trans hb'b) ha1 hb1)
    (planePt_vert_mem_convexHull (haa'.trans ha'b') hb'b ha0 hb0)
    (planePt_vert_mem_convexHull (haa'.trans ha'b') hb'b ha1 hb1)

/-- Equality of `volume.real` of two `hullGraphBody` sets having the same `hullGraphSet`. -/
theorem volumeReal_hullGraphBody_eq_of_hullGraphSet_eq {j₁ j₂ : ℕ} (hj₁ : 1 ≤ j₁)
    (hj₂ : 1 ≤ j₂) {xs₁ : Fin j₁ → Curve} {xs₂ : Fin j₂ → Curve}
    (hset : hullGraphSet xs₁ = hullGraphSet xs₂) :
    volume.real (hullGraphBody hj₁ xs₁ : Set (EuclideanSpace ℝ (Fin 2))) =
      volume.real (hullGraphBody hj₂ xs₂ : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [coe_hullGraphBody, coe_hullGraphBody, hset]

/-- Exact rectangular area `b - a` for `hullGraphBody hj xs` bounded between constants `a ≤ b`. -/
theorem volumeReal_hullGraphBody_rect_eq {j : ℕ} (hj : 1 ≤ j) (xs : Fin j → Curve)
    (a b : ℝ) (hab : a ≤ b)
    (hlo : ∀ k : Fin j, ∀ t : Set.Icc (0 : ℝ) 1, a ≤ xs k t)
    (hhi : ∀ k : Fin j, ∀ t : Set.Icc (0 : ℝ) 1, xs k t ≤ b)
    (ha0 : planePt 0 a ∈ convexHull ℝ (hullGraphSet xs))
    (ha1 : planePt 1 a ∈ convexHull ℝ (hullGraphSet xs))
    (hb0 : planePt 0 b ∈ convexHull ℝ (hullGraphSet xs))
    (hb1 : planePt 1 b ∈ convexHull ℝ (hullGraphSet xs)) :
    volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) = b - a := by
  have hle : volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) ≤ b - a := by
    calc volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2)))
        ≤ ∫ _t in Set.Icc (0 : ℝ) 1, ((b : ℝ) - a) :=
          volumeReal_hullGraphBody_le_integral hj xs measurable_const measurable_const
            (convexOn_const a (convex_Icc 0 1)) (concaveOn_const b (convex_Icc 0 1)) hlo hhi
            (integrableOn_const (hs := measure_Icc_lt_top.ne))
            (integrableOn_const (hs := measure_Icc_lt_top.ne))
      _ = b - a := by simp
  exact le_antisymm hle (volumeReal_rect_le_hullGraphBody hj xs hab ha0 ha1 hb0 hb1)

/-- Zero area for `hullGraphBody hj xs` when every curve in `xs` equals a constant `c`. -/
theorem volumeReal_hullGraphBody_const_eq {j : ℕ} (hj : 1 ≤ j) (xs : Fin j → Curve)
    (c : ℝ) (hxs : ∀ k : Fin j, ∀ t : Set.Icc (0 : ℝ) 1, xs k t = c) :
    volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
  have h := volumeReal_hullGraphBody_rect_eq hj xs c c le_rfl
    (fun k t ↦ (hxs k t).ge) (fun k t ↦ (hxs k t).le)
    (planePt_mem_convexHull_hullGraphSet xs ⟨0, hj⟩ ⟨0, left_mem_Icc.mpr zero_le_one⟩ rfl
      (hxs ⟨0, hj⟩ _))
    (planePt_mem_convexHull_hullGraphSet xs ⟨0, hj⟩ ⟨1, right_mem_Icc.mpr zero_le_one⟩ rfl
      (hxs ⟨0, hj⟩ _))
    (planePt_mem_convexHull_hullGraphSet xs ⟨0, hj⟩ ⟨0, left_mem_Icc.mpr zero_le_one⟩ rfl
      (hxs ⟨0, hj⟩ _))
    (planePt_mem_convexHull_hullGraphSet xs ⟨0, hj⟩ ⟨1, right_mem_Icc.mpr zero_le_one⟩ rfl
      (hxs ⟨0, hj⟩ _))
  linarith

/-- Exact pentagon area `(b - a) + (c - b) / 2` for `hullGraphBody hj xs` bounded between a
horizontal baseline `a` and a symmetric tent roof from `b` to `c`. -/
theorem volumeReal_hullGraphBody_tent_band_eq {j : ℕ} (hj : 1 ≤ j) (xs : Fin j → Curve)
    (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c)
    (hlo : ∀ k : Fin j, ∀ t : Set.Icc (0 : ℝ) 1, a ≤ xs k t)
    (hhi : ∀ k : Fin j, ∀ t : Set.Icc (0 : ℝ) 1,
      xs k t ≤ b + (c - b) * (1 - |2 * (t : ℝ) - 1|))
    (ha0 : planePt 0 a ∈ convexHull ℝ (hullGraphSet xs))
    (ha1 : planePt 1 a ∈ convexHull ℝ (hullGraphSet xs))
    (hb0 : planePt 0 b ∈ convexHull ℝ (hullGraphSet xs))
    (hc : planePt (1 / 2) c ∈ convexHull ℝ (hullGraphSet xs))
    (hb1 : planePt 1 b ∈ convexHull ℝ (hullGraphSet xs)) :
    volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) =
      (b - a) + (c - b) / 2 := by
  let hi : ℝ → ℝ := fun t ↦ b + (c - b) * (1 - |2 * t - 1|)
  have hhi_cont : Continuous hi := by
    have h1 : Continuous (fun t : ℝ ↦ 2 * t - 1) :=
      (continuous_const.mul continuous_id).sub continuous_const
    exact continuous_const.add (continuous_const.mul (continuous_const.sub h1.abs))
  have hle : volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) ≤
      (b - a) + (c - b) / 2 := by
    calc volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2)))
        ≤ ∫ t in Set.Icc (0 : ℝ) 1, (hi t - a) :=
          volumeReal_hullGraphBody_le_integral hj xs measurable_const hhi_cont.measurable
            (convexOn_const a (convex_Icc 0 1)) (concaveOn_Icc_tent_add hbc) hlo hhi
            (integrableOn_const (hs := measure_Icc_lt_top.ne))
            hhi_cont.continuousOn.integrableOn_Icc
      _ = (b - a) + (c - b) / 2 := integral_Icc_tent_sub_const a b c
  exact le_antisymm hle (volumeReal_pentagon_le_hullGraphBody hj xs hab hbc ha0 ha1 hb0 hc hb1)

/-! ### Measure Helpers on `Curve` -/

/-- Discrete uniform probability measure on `Fin m` (`1 ≤ m`). -/
noncomputable def uniformFinProb {m : ℕ} (hm : 1 ≤ m) : ProbabilityMeasure (Fin m) :=
  ⟨((m : ℝ≥0∞)⁻¹) • Measure.count, ⟨by
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top m)⟩⟩

/-- Continuous uniform probability measure on `Set.Icc a b` (`a < b`). -/
noncomputable def uniformIccProb (a b : ℝ) (hab : a < b) : ProbabilityMeasure ℝ :=
  ⟨(ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Icc a b), ⟨by
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
    have hpos : 0 < b - a := sub_pos.mpr hab
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top⟩⟩

/-- Evaluation of `uniformIccProb a b hab` on a subset `s : Set ℝ`. -/
theorem uniformIccProb_apply {a b : ℝ} (hab : a < b) (s : Set ℝ) :
    (uniformIccProb a b hab : Measure ℝ) s =
      (ENNReal.ofReal (b - a))⁻¹ * volume (s ∩ Set.Icc a b) := by
  simp [uniformIccProb, Measure.restrict_apply' measurableSet_Icc]

/-- Pushforward of a probability measure `μ` along a measurable curve family `f : Ω → Curve`. -/
@[expose]
noncomputable def mapProb {Ω : Type*} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω)
    (f : Ω → Curve) (hf : Measurable f) : ProbabilityMeasure Curve :=
  ⟨(μ : Measure Ω).map f, (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance⟩

@[simp]
theorem coe_mapProb {Ω : Type*} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω)
    (f : Ω → Curve) (hf : Measurable f) :
    ((mapProb μ f hf : ProbabilityMeasure Curve) : Measure Curve) = (μ : Measure Ω).map f :=
  rfl

private lemma piProb_mapProb {Ω : Type*} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω)
    (f : Ω → Curve) (hf : Measurable f) (j : ℕ) :
    (piProb (mapProb μ f hf) : Measure (Fin j → Curve)) =
      (Measure.pi (fun _ : Fin j ↦ (μ : Measure Ω))).map (fun ωs k ↦ f (ωs k)) := by
  let g : (Fin j → Ω) → (Fin j → Curve) := fun ωs k ↦ f (ωs k)
  have hg : Measurable g := Measurable.of_eval fun k ↦ hf.comp (measurable_pi_apply k)
  rw [piProb_def]
  refine Measure.pi_eq (μ := fun _ : Fin j ↦ (mapProb μ f hf : Measure Curve))
    (μ' := (Measure.pi (fun _ : Fin j ↦ (μ : Measure Ω))).map g) fun s hs ↦ ?_
  have hpre : g ⁻¹' (Set.univ.pi s) = Set.univ.pi (fun k ↦ f ⁻¹' s k) := by
    ext ωs
    simp [g]
  rw [Measure.map_apply hg (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [coe_mapProb, Measure.map_apply hf (hs k)]

/-- Product expectation of a measurable functional under `piProb (mapProb μ f hf)`. -/
theorem integral_piProb_mapProb {Ω : Type*} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω)
    (f : Ω → Curve) (hf : Measurable f) (j : ℕ) {h : (Fin j → Curve) → ℝ}
    (hh : Measurable h) :
    ∫ xs, h xs ∂piProb (mapProb μ f hf) =
      ∫ ωs : Fin j → Ω, h (fun k ↦ f (ωs k)) ∂Measure.pi (fun _ : Fin j ↦ (μ : Measure Ω)) := by
  let g : (Fin j → Ω) → (Fin j → Curve) := fun ωs k ↦ f (ωs k)
  have hg : Measurable g := Measurable.of_eval fun k ↦ hf.comp (measurable_pi_apply k)
  rw [piProb_mapProb μ f hf j, integral_map hg.aemeasurable hh.aestronglyMeasurable]

/-- Degree-`1` population ACH depth of a mapped probability measure `mapProb μ f hf`. -/
theorem achDepth_mapProb_one {Ω : Type*} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω)
    (f : Ω → Curve) (hf : Measurable f) (x : Curve) :
    achDepth 1 x (mapProb μ f hf) =
      ∫ ω : Ω, achKernel 1 x (fun _ : Fin 1 ↦ f ω) ∂(μ : Measure Ω) := by
  rw [achDepth_def, integral_piProb_mapProb μ f hf 1 (measurable_achKernel 1 x)]
  let e : (Fin 1 → Ω) ≃ᵐ Ω := MeasurableEquiv.funUnique (Fin 1) Ω
  have hmp : MeasurePreserving e
      (Measure.pi (fun _ : Fin 1 ↦ (μ : Measure Ω))) (μ : Measure Ω) :=
    MeasureTheory.measurePreserving_funUnique (μ : Measure Ω) (Fin 1)
  rw [← hmp.integral_comp']
  refine integral_congr_ae (ae_of_all _ fun ωs ↦ ?_)
  have hfun : (fun k : Fin 1 ↦ f (ωs k)) = fun _ : Fin 1 ↦ f (e ωs) := by
    ext k
    fin_cases k
    rfl
  simp_rw [hfun]

/-- Degree-`2` population ACH depth of a mapped probability measure `mapProb μ f hf`. -/
theorem achDepth_mapProb_two {Ω : Type*} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω)
    (f : Ω → Curve) (hf : Measurable f) (x : Curve) :
    achDepth 2 x (mapProb μ f hf) =
      ∫ ωs : Fin 2 → Ω, achKernel 2 x ![f (ωs 0), f (ωs 1)]
        ∂Measure.pi (fun _ : Fin 2 ↦ (μ : Measure Ω)) := by
  rw [achDepth_def, integral_piProb_mapProb μ f hf 2 (measurable_achKernel 2 x)]
  refine integral_congr_ae (ae_of_all _ fun ωs ↦ ?_)
  have hfun : (fun k : Fin 2 ↦ f (ωs k)) = ![f (ωs 0), f (ωs 1)] := by
    ext k
    fin_cases k <;> rfl
  simp_rw [hfun]

/-- Degree-`j` population ACH depth of a finite uniform distribution on `m` curves. -/
theorem achDepth_uniformFinProb {m : ℕ} (hm : 1 ≤ m) (c : Fin m → Curve)
    (j : ℕ) (x : Curve) :
    achDepth j x (mapProb (uniformFinProb hm) c (measurable_of_finite c)) =
      ((m : ℝ) ^ j)⁻¹ * ∑ ωs : Fin j → Fin m, achKernel j x (fun k ↦ c (ωs k)) := by
  rw [achDepth_def, integral_piProb_mapProb (uniformFinProb hm) c (measurable_of_finite c) j
    (measurable_achKernel j x)]
  let ν : Measure (Fin j → Fin m) :=
    Measure.pi (fun _ : Fin j ↦ (uniformFinProb hm : Measure (Fin m)))
  have hsing : ∀ ωs : Fin j → Fin m, ν.real {ωs} = ((m : ℝ) ^ j)⁻¹ := by
    intro ωs
    have hpi : ({ωs} : Set (Fin j → Fin m)) = Set.univ.pi (fun k ↦ {ωs k}) := by
      ext τ
      simp [funext_iff]
    dsimp only [ν]
    rw [Measure.real, hpi, Measure.pi_pi]
    have hcoord : ∀ k : Fin j, (uniformFinProb hm : Measure (Fin m)) {ωs k} = (m : ℝ≥0∞)⁻¹ := by
      intro k
      simp [uniformFinProb]
    simp_rw [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_pow]
  change ∫ ωs : Fin j → Fin m, achKernel j x (fun k ↦ c (ωs k)) ∂ν = _
  rw [MeasureTheory.integral_fintype]
  · simp_rw [hsing, smul_eq_mul, ← Finset.mul_sum]
  · exact Integrable.of_bound (measurable_of_finite _).aestronglyMeasurable 1
      (ae_of_all _ fun ωs ↦ by rw [Real.norm_eq_abs]; exact abs_achKernel_le_one j x _)

/-- Degree-`1` population ACH depth of a finite uniform distribution on `m` curves. -/
theorem achDepth_uniformFinProb_one {m : ℕ} (hm : 1 ≤ m) (c : Fin m → Curve) (x : Curve) :
    achDepth 1 x (mapProb (uniformFinProb hm) c (measurable_of_finite c)) =
      (m : ℝ)⁻¹ * ∑ i : Fin m, achKernel 1 x (fun _ ↦ c i) := by
  rw [achDepth_uniformFinProb hm c 1 x, pow_one]
  congr 1
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin m)) _ _ fun ωs ↦ ?_
  have hfun : (fun k : Fin 1 ↦ c (ωs k)) = fun _ : Fin 1 ↦ c (ωs 0) := by
    ext k
    fin_cases k
    rfl
  rw [hfun]
  rfl

/-- Degree-`2` population ACH depth of a finite uniform distribution on `m` curves. -/
theorem achDepth_uniformFinProb_two {m : ℕ} (hm : 1 ≤ m) (c : Fin m → Curve) (x : Curve) :
    achDepth 2 x (mapProb (uniformFinProb hm) c (measurable_of_finite c)) =
      ((m : ℝ) ^ 2)⁻¹ * ∑ i : Fin m, ∑ k : Fin m, achKernel 2 x ![c i, c k] := by
  rw [achDepth_uniformFinProb hm c 2 x]
  congr 1
  rw [← Fintype.sum_prod_type']
  let e : (Fin 2 → Fin m) ≃ Fin m × Fin m :=
    { toFun := fun f ↦ (f 0, f 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun f ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun p ↦ by ext <;> rfl }
  refine Fintype.sum_equiv e _ _ fun ωs ↦ ?_
  have hfun : (fun r : Fin 2 ↦ c (ωs r)) = ![c (ωs 0), c (ωs 1)] := by
    ext r
    fin_cases r <;> rfl
  rw [hfun]
  rfl

/-- Diagonal reduction `achKernel 2 y₀ ![x, x] = achKernel 1 y₀ (fun _ ↦ x)`. -/
theorem achKernel_two_diag (y₀ x : Curve) :
    achKernel 2 y₀ ![x, x] = achKernel 1 y₀ (fun _ : Fin 1 ↦ x) := by
  rw [achKernel_def, dite_eq_left (by decide : 1 ≤ 2),
    achKernel_def, dite_eq_left (le_refl 1)]
  congr 1
  · refine volumeReal_hullGraphBody_eq_of_hullGraphSet_eq (by decide) (le_refl 1) ?_
    ext p
    simp [hullGraphSet_def]
  · refine volumeReal_hullGraphBody_eq_of_hullGraphSet_eq (by decide) (by decide) ?_
    ext p
    simp only [hullGraphSet_def, appendCurve_def, Set.mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩
      fin_cases k
      · exact ⟨0, hk⟩
      · exact ⟨0, hk⟩
      · exact ⟨1, hk⟩
    · rintro ⟨k, hk⟩
      fin_cases k
      · exact ⟨0, hk⟩
      · exact ⟨2, hk⟩

/-- Symmetry of the degree-`2` ACH kernel in its two sample curves. -/
theorem achKernel_two_swap (y₀ x₁ x₂ : Curve) :
    achKernel 2 y₀ ![x₂, x₁] = achKernel 2 y₀ ![x₁, x₂] := by
  have hperm : ![x₂, x₁] = ![x₁, x₂] ∘ Equiv.swap 0 1 := by
    ext i
    fin_cases i <;> rfl
  rw [hperm, achKernel_perm]

/-- Non-atomicity (`NullSingletonClass`) of `mapProb (uniformIccProb a b hab) f hf` whenever `f` is
injective on `Set.Icc a b`. -/
theorem nullSingletonClass_mapProb_Icc {a b : ℝ} (hab : a < b) (f : ℝ → Curve)
    (hf : Measurable f) (hinj : Set.InjOn f (Set.Icc a b)) :
    NullSingletonClass (mapProb (uniformIccProb a b hab) f hf : Measure Curve) := by
  classical
  refine ⟨fun y ↦ ?_⟩
  rw [coe_mapProb, Measure.map_apply hf (measurableSet_singleton y),
    uniformIccProb_apply hab (f ⁻¹' {y})]
  have hsub : (f ⁻¹' {y}) ∩ Set.Icc a b ⊆
      if h : ∃ u ∈ Set.Icc a b, f u = y then {h.choose} else ∅ := by
    intro u ⟨huy, huIcc⟩
    have hex : ∃ v ∈ Set.Icc a b, f v = y := ⟨u, huIcc, huy⟩
    rw [dite_eq_left hex, Set.mem_singleton_iff]
    exact hinj huIcc hex.choose_spec.1 (huy.trans hex.choose_spec.2.symm)
  have hvol0 : volume ((f ⁻¹' {y}) ∩ Set.Icc a b) = 0 := by
    refine measure_mono_null hsub ?_
    split_ifs
    · exact measure_singleton _
    · exact measure_empty
  rw [hvol0, mul_zero]

/-! ### Functional Shift Non-Invariance (Proposition 3.1, Appendix A.1.1) -/

private noncomputable def shiftBumpCurve : Curve where
  toFun t := max 0 (1 - 10 * |(t : ℝ) - 1 / 2|)
  continuous_toFun := continuous_const.max
    (continuous_const.sub (continuous_const.mul
      ((continuous_subtype_val.sub continuous_const).abs)))

private lemma shiftBumpCurve_nonneg (t : Set.Icc (0 : ℝ) 1) : 0 ≤ shiftBumpCurve t :=
  le_max_left 0 _

private lemma shiftBumpCurve_le_tent (t : Set.Icc (0 : ℝ) 1) :
    shiftBumpCurve t ≤ 1 - |2 * (t : ℝ) - 1| := by
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  refine max_le ?_ ?_
  · have habs : |2 * (t : ℝ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · have habs : |2 * (t : ℝ) - 1| = 2 * |(t : ℝ) - 1 / 2| := by
      rw [show (2 * (t : ℝ) - 1 : ℝ) = 2 * ((t : ℝ) - 1 / 2) by ring, abs_mul,
        abs_of_pos zero_lt_two]
    have hnonneg : 0 ≤ |(t : ℝ) - 1 / 2| := abs_nonneg _
    linarith

@[simp]
private lemma shiftBumpCurve_zero : shiftBumpCurve 0 = 0 := by
  simp only [shiftBumpCurve, ContinuousMap.coe_mk]
  norm_num

@[simp]
private lemma shiftBumpCurve_one : shiftBumpCurve 1 = 0 := by
  simp only [shiftBumpCurve, ContinuousMap.coe_mk]
  norm_num

private noncomputable def shiftBaseCurves : Fin 2 → Curve :=
  ![ContinuousMap.const (Set.Icc (0 : ℝ) 1) 1, ContinuousMap.const (Set.Icc (0 : ℝ) 1) 2]

private noncomputable def shiftSampleProb : ProbabilityMeasure Curve :=
  mapProb (uniformFinProb (by decide : 1 ≤ 2)) shiftBaseCurves
    (measurable_of_finite shiftBaseCurves)

private lemma pushforwardProb_shiftSampleProb :
    pushforwardProb (fun x : Curve ↦ x + shiftBumpCurve) (continuous_id.add continuous_const)
      shiftSampleProb =
      mapProb (uniformFinProb (by decide : 1 ≤ 2))
        (fun i ↦ shiftBaseCurves i + shiftBumpCurve)
        (measurable_of_finite (fun i ↦ shiftBaseCurves i + shiftBumpCurve)) := by
  apply Subtype.ext
  change (pushforwardProb (fun x : Curve ↦ x + shiftBumpCurve) (continuous_id.add continuous_const)
      shiftSampleProb : Measure Curve) =
    (mapProb (uniformFinProb (by decide : 1 ≤ 2))
      (fun i ↦ shiftBaseCurves i + shiftBumpCurve)
      (measurable_of_finite (fun i ↦ shiftBaseCurves i + shiftBumpCurve)) : Measure Curve)
  have hmeas : Measurable (fun x : Curve ↦ x + shiftBumpCurve) :=
    (continuous_id.add continuous_const).measurable
  rw [coe_pushforwardProb, shiftSampleProb, coe_mapProb, coe_mapProb,
    Measure.map_map hmeas (measurable_of_finite shiftBaseCurves)]
  rfl

private lemma volumeReal_shift_single (c : ℝ) :
    volume.real (hullGraphBody (le_refl 1)
      (fun _ : Fin 1 ↦ ContinuousMap.const (Set.Icc (0 : ℝ) 1) c + shiftBumpCurve) :
      Set (EuclideanSpace ℝ (Fin 2))) = 1 / 2 := by
  have h := volumeReal_hullGraphBody_tent_band_eq (le_refl 1)
    (fun _ : Fin 1 ↦ ContinuousMap.const (Set.Icc (0 : ℝ) 1) c + shiftBumpCurve)
    c c (c + 1) le_rfl (by norm_num)
    (fun _ t ↦ by simp [shiftBumpCurve_nonneg t])
    (fun _ t ↦ by simp; linarith [shiftBumpCurve_le_tent t])
    (planePt_mem_convexHull_hullGraphSet _ 0 0 rfl (by simp))
    (planePt_mem_convexHull_hullGraphSet _ 0 1 rfl (by simp))
    (planePt_mem_convexHull_hullGraphSet _ 0 0 rfl (by simp))
    (planePt_mem_convexHull_hullGraphSet _ 0 ⟨1 / 2, by norm_num⟩ rfl
      (by simp [shiftBumpCurve]))
    (planePt_mem_convexHull_hullGraphSet _ 0 1 rfl (by simp))
  linarith

private lemma volumeReal_shift_pair {a b : ℝ} (hab : a ≤ b) :
    volume.real (hullGraphBody (by decide : 1 ≤ 2)
      ![ContinuousMap.const (Set.Icc (0 : ℝ) 1) a + shiftBumpCurve,
        ContinuousMap.const (Set.Icc (0 : ℝ) 1) b + shiftBumpCurve] :
      Set (EuclideanSpace ℝ (Fin 2))) = (b - a) + 1 / 2 := by
  have h := volumeReal_hullGraphBody_tent_band_eq (by decide : 1 ≤ 2)
    ![ContinuousMap.const (Set.Icc (0 : ℝ) 1) a + shiftBumpCurve,
      ContinuousMap.const (Set.Icc (0 : ℝ) 1) b + shiftBumpCurve]
    a b (b + 1) hab (by norm_num)
    (fun k t ↦ by fin_cases k <;> simp <;> linarith [shiftBumpCurve_nonneg t])
    (fun k t ↦ by fin_cases k <;> simp <;> linarith [shiftBumpCurve_le_tent t])
    (planePt_mem_convexHull_hullGraphSet _ 0 0 rfl (by simp))
    (planePt_mem_convexHull_hullGraphSet _ 0 1 rfl (by simp))
    (planePt_mem_convexHull_hullGraphSet _ 1 0 rfl (by simp))
    (planePt_mem_convexHull_hullGraphSet _ 1 ⟨1 / 2, by norm_num⟩ rfl
      (by simp [shiftBumpCurve]))
    (planePt_mem_convexHull_hullGraphSet _ 1 1 rfl (by simp))
  linarith

private lemma volumeReal_shift_triple :
    volume.real (hullGraphBody (by decide : 1 ≤ 3)
      (appendCurve ![shiftBaseCurves 0 + shiftBumpCurve, shiftBaseCurves 1 + shiftBumpCurve]
        (0 + shiftBumpCurve)) : Set (EuclideanSpace ℝ (Fin 2))) = 5 / 2 := by
  have h := volumeReal_hullGraphBody_tent_band_eq (by decide : 1 ≤ 3)
    (appendCurve ![shiftBaseCurves 0 + shiftBumpCurve, shiftBaseCurves 1 + shiftBumpCurve]
      (0 + shiftBumpCurve))
    0 2 3 (by norm_num) (by norm_num)
    (fun k t ↦ by
      fin_cases k <;> simp [appendCurve_def, shiftBaseCurves] <;>
        linarith [shiftBumpCurve_nonneg t])
    (fun k t ↦ by
      fin_cases k <;> simp [appendCurve_def, shiftBaseCurves] <;>
        linarith [shiftBumpCurve_le_tent t])
    (planePt_mem_convexHull_hullGraphSet _ 2 0 rfl (by simp [appendCurve_def]))
    (planePt_mem_convexHull_hullGraphSet _ 2 1 rfl (by simp [appendCurve_def]))
    (planePt_mem_convexHull_hullGraphSet _ 1 0 rfl (by simp [appendCurve_def, shiftBaseCurves]))
    (planePt_mem_convexHull_hullGraphSet _ 1 ⟨1 / 2, by norm_num⟩ rfl
      (by simp [appendCurve_def, shiftBaseCurves, shiftBumpCurve]; norm_num))
    (planePt_mem_convexHull_hullGraphSet _ 1 1 rfl (by simp [appendCurve_def, shiftBaseCurves]))
  linarith

private lemma achDepth_shiftSampleProb_one :
    achDepth 1 0 shiftSampleProb = 0 := by
  rw [shiftSampleProb, achDepth_uniformFinProb_one, Fin.sum_univ_two]
  have h0 : achKernel 1 0 (fun _ : Fin 1 ↦ shiftBaseCurves 0) = 0 := by
    rw [achKernel_def, dite_eq_left (le_refl 1),
      volumeReal_hullGraphBody_const_eq (le_refl 1) _ 1 (fun _ _ ↦ rfl)]
    norm_num
  have h1 : achKernel 1 0 (fun _ : Fin 1 ↦ shiftBaseCurves 1) = 0 := by
    rw [achKernel_def, dite_eq_left (le_refl 1),
      volumeReal_hullGraphBody_const_eq (le_refl 1) _ 2 (fun _ _ ↦ rfl)]
    norm_num
  rw [h0, h1]
  norm_num

private lemma achDepth_shiftSampleProb_two :
    achDepth 2 0 shiftSampleProb = 1 / 4 := by
  rw [shiftSampleProb, achDepth_uniformFinProb_two]
  simp only [Fin.sum_univ_two, achKernel_two_diag]
  have h0 : achKernel 1 0 (fun _ : Fin 1 ↦ shiftBaseCurves 0) = 0 := by
    rw [achKernel_def, dite_eq_left (le_refl 1),
      volumeReal_hullGraphBody_const_eq (le_refl 1) _ 1 (fun _ _ ↦ rfl)]
    norm_num
  have h1 : achKernel 1 0 (fun _ : Fin 1 ↦ shiftBaseCurves 1) = 0 := by
    rw [achKernel_def, dite_eq_left (le_refl 1),
      volumeReal_hullGraphBody_const_eq (le_refl 1) _ 2 (fun _ _ ↦ rfl)]
    norm_num
  have h01 : achKernel 2 0 ![shiftBaseCurves 0, shiftBaseCurves 1] = 1 / 2 := by
    rw [achKernel_def, dite_eq_left (by decide : 1 ≤ 2)]
    have hnum := volumeReal_hullGraphBody_rect_eq (by decide : 1 ≤ 2)
      ![shiftBaseCurves 0, shiftBaseCurves 1] 1 2 (by norm_num)
      (fun k _ ↦ by fin_cases k <;> simp [shiftBaseCurves])
      (fun k _ ↦ by fin_cases k <;> simp [shiftBaseCurves])
      (planePt_mem_convexHull_hullGraphSet _ 0 ⟨0, left_mem_Icc.mpr zero_le_one⟩ rfl rfl)
      (planePt_mem_convexHull_hullGraphSet _ 0 ⟨1, right_mem_Icc.mpr zero_le_one⟩ rfl rfl)
      (planePt_mem_convexHull_hullGraphSet _ 1 ⟨0, left_mem_Icc.mpr zero_le_one⟩ rfl rfl)
      (planePt_mem_convexHull_hullGraphSet _ 1 ⟨1, right_mem_Icc.mpr zero_le_one⟩ rfl rfl)
    have hden := volumeReal_hullGraphBody_rect_eq (by decide : 1 ≤ 3)
      (appendCurve ![shiftBaseCurves 0, shiftBaseCurves 1] 0) 0 2 (by norm_num)
      (fun k _ ↦ by fin_cases k <;> simp [appendCurve_def, shiftBaseCurves])
      (fun k _ ↦ by fin_cases k <;> simp [appendCurve_def, shiftBaseCurves])
      (planePt_mem_convexHull_hullGraphSet _ 2 ⟨0, left_mem_Icc.mpr zero_le_one⟩ rfl
        (by simp [appendCurve_def]))
      (planePt_mem_convexHull_hullGraphSet _ 2 ⟨1, right_mem_Icc.mpr zero_le_one⟩ rfl
        (by simp [appendCurve_def]))
      (planePt_mem_convexHull_hullGraphSet _ 1 ⟨0, left_mem_Icc.mpr zero_le_one⟩ rfl
        (by simp [appendCurve_def, shiftBaseCurves]))
      (planePt_mem_convexHull_hullGraphSet _ 1 ⟨1, right_mem_Icc.mpr zero_le_one⟩ rfl
        (by simp [appendCurve_def, shiftBaseCurves]))
    rw [hnum, hden]
    norm_num
  rw [h0, h1, achKernel_two_swap _ (shiftBaseCurves 0) (shiftBaseCurves 1), h01]
  norm_num

private lemma achKernel_shifted_single (c : ℝ) (hc : 0 ≤ c) :
    achKernel 1 (0 + shiftBumpCurve)
      (fun _ : Fin 1 ↦ ContinuousMap.const (Set.Icc (0 : ℝ) 1) c + shiftBumpCurve) =
      (2 * c + 1)⁻¹ := by
  rw [achKernel_def, dite_eq_left (le_refl 1), volumeReal_shift_single c]
  have hden_eq : hullGraphSet
      (appendCurve (fun _ : Fin 1 ↦ ContinuousMap.const (Set.Icc (0 : ℝ) 1) c + shiftBumpCurve)
        (0 + shiftBumpCurve)) =
      hullGraphSet ![ContinuousMap.const (Set.Icc (0 : ℝ) 1) 0 + shiftBumpCurve,
        ContinuousMap.const (Set.Icc (0 : ℝ) 1) c + shiftBumpCurve] := by
    ext p
    simp only [hullGraphSet_def, appendCurve_def, Set.mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩
      fin_cases k
      · exact ⟨1, hk⟩
      · refine ⟨0, ?_⟩
        simpa [Fin.snoc] using hk
    · rintro ⟨k, hk⟩
      fin_cases k
      · refine ⟨1, ?_⟩
        simpa [Fin.snoc] using hk
      · exact ⟨0, hk⟩
  rw [volumeReal_hullGraphBody_eq_of_hullGraphSet_eq (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)
    hden_eq, volumeReal_shift_pair hc]
  have hne : c - 0 + 1 / 2 ≠ 0 := by linarith
  field_simp [hne]
  ring

private lemma achDepth_shiftedSampleProb_one :
    achDepth 1 (0 + shiftBumpCurve)
      (pushforwardProb (fun x : Curve ↦ x + shiftBumpCurve) (continuous_id.add continuous_const)
        shiftSampleProb) = 4 / 15 := by
  rw [pushforwardProb_shiftSampleProb, achDepth_uniformFinProb_one, Fin.sum_univ_two]
  have h0 : achKernel 1 (0 + shiftBumpCurve) (fun _ : Fin 1 ↦ shiftBaseCurves 0 + shiftBumpCurve) =
      1 / 3 :=
    (achKernel_shifted_single 1 zero_le_one).trans (by norm_num)
  have h1 : achKernel 1 (0 + shiftBumpCurve) (fun _ : Fin 1 ↦ shiftBaseCurves 1 + shiftBumpCurve) =
      1 / 5 :=
    (achKernel_shifted_single 2 (by norm_num)).trans (by norm_num)
  rw [h0, h1]
  norm_num

private lemma achDepth_shiftedSampleProb_two :
    achDepth 2 (0 + shiftBumpCurve)
      (pushforwardProb (fun x : Curve ↦ x + shiftBumpCurve) (continuous_id.add continuous_const)
        shiftSampleProb) = 13 / 30 := by
  rw [pushforwardProb_shiftSampleProb, achDepth_uniformFinProb_two]
  simp only [Fin.sum_univ_two, achKernel_two_diag]
  have h0 : achKernel 1 (0 + shiftBumpCurve) (fun _ : Fin 1 ↦ shiftBaseCurves 0 + shiftBumpCurve) =
      1 / 3 :=
    (achKernel_shifted_single 1 zero_le_one).trans (by norm_num)
  have h1 : achKernel 1 (0 + shiftBumpCurve) (fun _ : Fin 1 ↦ shiftBaseCurves 1 + shiftBumpCurve) =
      1 / 5 :=
    (achKernel_shifted_single 2 (by norm_num)).trans (by norm_num)
  have h01 : achKernel 2 (0 + shiftBumpCurve)
      ![shiftBaseCurves 0 + shiftBumpCurve, shiftBaseCurves 1 + shiftBumpCurve] = 3 / 5 := by
    rw [achKernel_def, dite_eq_left (by decide : 1 ≤ 2), volumeReal_shift_triple]
    have hnum : volume.real (hullGraphBody (by decide : 1 ≤ 2)
        ![shiftBaseCurves 0 + shiftBumpCurve, shiftBaseCurves 1 + shiftBumpCurve] :
        Set (EuclideanSpace ℝ (Fin 2))) = 3 / 2 :=
      (volumeReal_shift_pair (a := 1) (b := 2) (by norm_num)).trans (by norm_num)
    rw [hnum]
    norm_num
  rw [h0, h1, achKernel_two_swap _ (shiftBaseCurves 0 + shiftBumpCurve)
    (shiftBaseCurves 1 + shiftBumpCurve), h01]
  norm_num

/-- Degree-`1` population ACH depth `achDepth 1` is not invariant under functional shifts
`x ↦ x + b` for general `b : Curve`
(Proposition 3.1, Appendix A.1.1, `Robust_FSD_arxiv.tex:227,429-436`). -/
theorem not_functionalShiftInvariant_achDepth_one :
    ∃ (x b : Curve) (P : ProbabilityMeasure Curve),
      achDepth 1 x P ≠
        achDepth 1 (x + b) (pushforwardProb (· + b) (continuous_id.add continuous_const) P) := by
  refine ⟨0, shiftBumpCurve, shiftSampleProb, ?_⟩
  change achDepth 1 0 shiftSampleProb ≠ achDepth 1 (0 + shiftBumpCurve)
    (pushforwardProb (fun x : Curve ↦ x + shiftBumpCurve) (continuous_id.add continuous_const)
      shiftSampleProb)
  rw [achDepth_shiftSampleProb_one, achDepth_shiftedSampleProb_one]
  norm_num

/-- Degree-`2` population ACH depth `achDepth 2` is not invariant under functional shifts
`x ↦ x + b` for general `b : Curve`
(Proposition 3.1, Appendix A.1.1, `Robust_FSD_arxiv.tex:227,429-436`). -/
theorem not_functionalShiftInvariant_achDepth_two :
    ∃ (x b : Curve) (P : ProbabilityMeasure Curve),
      achDepth 2 x P ≠
        achDepth 2 (x + b) (pushforwardProb (· + b) (continuous_id.add continuous_const) P) := by
  refine ⟨0, shiftBumpCurve, shiftSampleProb, ?_⟩
  change achDepth 2 0 shiftSampleProb ≠ achDepth 2 (0 + shiftBumpCurve)
    (pushforwardProb (fun x : Curve ↦ x + shiftBumpCurve) (continuous_id.add continuous_const)
      shiftSampleProb)
  rw [achDepth_shiftSampleProb_two, achDepth_shiftedSampleProb_two]
  norm_num

/-- Average population ACH depth `avgAchDepth 2` is not invariant under functional shifts
`x ↦ x + b` for general `b : Curve`
(Proposition 3.1, Appendix A.1.1, `Robust_FSD_arxiv.tex:227,429-436`). -/
theorem not_functionalShiftInvariant_avgAchDepth_two :
    ∃ (x b : Curve) (P : ProbabilityMeasure Curve),
      avgAchDepth 2 x P ≠
        avgAchDepth 2 (x + b) (pushforwardProb (· + b) (continuous_id.add continuous_const) P) := by
  refine ⟨0, shiftBumpCurve, shiftSampleProb, ?_⟩
  change avgAchDepth 2 0 shiftSampleProb ≠ avgAchDepth 2 (0 + shiftBumpCurve)
    (pushforwardProb (fun x : Curve ↦ x + shiftBumpCurve) (continuous_id.add continuous_const)
      shiftSampleProb)
  rw [avgAchDepth_def, avgAchDepth_def, show Finset.Icc 1 2 = insert 1 {2} from rfl]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
  rw [achDepth_shiftSampleProb_one, achDepth_shiftSampleProb_two,
    achDepth_shiftedSampleProb_one, achDepth_shiftedSampleProb_two]
  norm_num

/-- Scalar affine invariance requires `a ≠ 0` (`Robust_FSD_arxiv.tex:426`): when `a = 0`, every
transformed curve collapses to the constant `b`, forcing the transformed depth to vanish while
`achDepth 2 0 shiftSampleProb = 1 / 4`. -/
theorem not_scalarAffineInvariant_at_zero (b : ℝ) :
    ∃ (x : Curve) (P : ProbabilityMeasure Curve),
      achDepth 2 x P ≠
        achDepth 2 (affineCurve 0 b x)
          (pushforwardProb (affineCurve 0 b) (continuous_affineCurve 0 b) P) := by
  refine ⟨0, shiftSampleProb, ?_⟩
  have hmap : pushforwardProb (affineCurve 0 b) (continuous_affineCurve 0 b) shiftSampleProb =
      mapProb (uniformFinProb (by decide : 1 ≤ 2))
        (fun i ↦ affineCurve 0 b (shiftBaseCurves i))
        (measurable_of_finite _) := by
    apply Subtype.ext
    change (pushforwardProb (affineCurve 0 b) (continuous_affineCurve 0 b) shiftSampleProb :
        Measure Curve) =
      (mapProb (uniformFinProb (by decide : 1 ≤ 2))
        (fun i ↦ affineCurve 0 b (shiftBaseCurves i)) (measurable_of_finite _) : Measure Curve)
    rw [coe_pushforwardProb, shiftSampleProb, coe_mapProb, coe_mapProb,
      Measure.map_map (continuous_affineCurve 0 b).measurable
        (measurable_of_finite shiftBaseCurves)]
    rfl
  have hzero : achDepth 2 (affineCurve 0 b 0)
      (pushforwardProb (affineCurve 0 b) (continuous_affineCurve 0 b) shiftSampleProb) = 0 := by
    rw [hmap, achDepth_uniformFinProb]
    have hker : ∀ ωs : Fin 2 → Fin 2,
        achKernel 2 (affineCurve 0 b 0) (fun k ↦ affineCurve 0 b (shiftBaseCurves (ωs k))) = 0 := by
      intro ωs
      rw [achKernel_def, dite_eq_left (by decide : 1 ≤ 2),
        volumeReal_hullGraphBody_const_eq (by decide : 1 ≤ 2) _ b
          (fun k _ ↦ by simp [affineCurve_apply]),
        zero_div]
    simp [hker]
  rw [achDepth_shiftSampleProb_two, hzero]
  norm_num

end Papers.arxiv_1910_04085

end
