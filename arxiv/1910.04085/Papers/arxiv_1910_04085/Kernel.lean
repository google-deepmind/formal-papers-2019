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

public import Papers.arxiv_1910_04085.Defs

import PaperLib.Geometry.Convex.Blaschke
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Hausdorff Continuity, Measurability, and Affine Invariance of the ACH Kernel

This module establishes the foundational analytical, geometric, and invariance properties of the
ACH depth kernel `achKernel` from Staerman, Mozharovskyi, and Clémençon
(`arXiv:1910.04085v2`):

- **Hausdorff continuity of bands and hulls
  (Lemma A.1, `Robust_FSD_arxiv.tex:576-581`)**:
  `hausdorffDist_curveGraph_le`, `hausdorffDist_hullGraphSet_le`,
  `lipschitzWith_one_hullGraphBody`, `hausdorffDist_planarBandSet_le`,
  `lipschitzWith_one_planarBand_append`, and
  `hausdorffDist_bandCurveSet_le`.
- **Continuity and measurability of the ACH kernel**:
  `continuous_volumeReal_hullGraphBody`,
  `continuous_volumeReal_hullGraphBody_append`,
  `continuous_achKernel_curve`, `measurable_achKernel`,
  `volumeReal_hullGraphBody_append_pos`, and
  `continuousAt_achKernel_of_ne`.
- **Scalar affine invariance (Proposition 3.1, `Robust_FSD_arxiv.tex:227-228`)**:
  `achKernel_affine`, `achDepth_affine`,
  `avgAchDepth_affine`, `isScalarAffineInvariantDepth_achDepth`, and
  `isScalarAffineInvariantDepth_avgAchDepth`.

## Source correspondence

Source: `Robust_FSD_arxiv.tex` (`arXiv:1910.04085v2`).

- Proposition 3.1 (scalar affine invariance), Appendix A.1.1:
  `achKernel_affine`, `achDepth_affine`, `avgAchDepth_affine`,
  `isScalarAffineInvariantDepth_achDepth`, `isScalarAffineInvariantDepth_avgAchDepth`.
- Appendix A.2: `continuous_achKernel_curve`,
  `measurable_achKernel`, `continuousAt_achKernel_of_ne`.
- Lemma A.1 (Appendix A.6): `hausdorffDist_planarBandSet_le`,
  `lipschitzWith_one_planarBand_append`, `hausdorffDist_bandCurveSet_le`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open Filter Finset MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_1910_04085

/-! ### Hausdorff Continuity of Curve Graphs, Planar Bands, and Convex Hulls -/

private lemma dist_planePt_same_time (t y₁ y₂ : ℝ) :
    dist (planePt t y₁) (planePt t y₂) = |y₁ - y₂| := by
  rw [PiLp.dist_eq_of_L2, Fin.sum_univ_two]
  simp only [planePt_zero, planePt_one, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, Real.dist_eq]
  exact Real.sqrt_sq (abs_nonneg (y₁ - y₂))

private lemma curve_abs_sub_le_dist (u v : Curve) (t : Set.Icc (0 : ℝ) 1) :
    |u t - v t| ≤ dist u v := by
  rw [dist_eq_norm, ← ContinuousMap.sub_apply]
  exact ContinuousMap.norm_coe_le_norm (u - v) t

/-- Hausdorff distance between the planar graphs of two continuous curves is bounded by `dist x y`.
-/
theorem hausdorffDist_curveGraph_le (x y : Curve) :
    Metric.hausdorffDist (curveGraph x) (curveGraph y) ≤ dist x y := by
  have hdir : ∀ u v : Curve, ∀ p ∈ curveGraph u, ∃ q ∈ curveGraph v, dist p q ≤ dist u v := by
    intro u v p hp
    obtain ⟨t, h0, h1⟩ := (mem_curveGraph_iff u p).mp hp
    refine ⟨planePt (t : ℝ) (v t), planePt_mem_curveGraph v t, ?_⟩
    have hp_eq : p = planePt (t : ℝ) (u t) := by
      ext i
      fin_cases i <;> simp [h0, h1]
    rw [hp_eq, dist_planePt_same_time]
    exact curve_abs_sub_le_dist u v t
  exact Metric.hausdorffDist_le_of_mem_dist dist_nonneg (hdir x y) (fun p hp ↦ by
    rw [dist_comm x y]
    exact hdir y x p hp)

/-- Hausdorff distance between finite unions of curve graphs is bounded by the `Pi` distance on
`Fin j → Curve`. -/
theorem hausdorffDist_hullGraphSet_le {j : ℕ} (xs ys : Fin j → Curve) :
    Metric.hausdorffDist (hullGraphSet xs) (hullGraphSet ys) ≤ dist xs ys := by
  have hdir : ∀ u v : Fin j → Curve, ∀ p ∈ hullGraphSet u,
      ∃ q ∈ hullGraphSet v, dist p q ≤ dist u v := by
    intro u v p hp
    rw [hullGraphSet_def, Set.mem_iUnion] at hp
    obtain ⟨k, hp_k⟩ := hp
    obtain ⟨t, h0, h1⟩ := (mem_curveGraph_iff (u k) p).mp hp_k
    refine ⟨planePt (t : ℝ) (v k t), Set.mem_iUnion.mpr ⟨k, planePt_mem_curveGraph (v k) t⟩, ?_⟩
    have hp_eq : p = planePt (t : ℝ) (u k t) := by
      ext i
      fin_cases i <;> simp [h0, h1]
    rw [hp_eq, dist_planePt_same_time]
    exact (curve_abs_sub_le_dist (u k) (v k) t).trans (dist_le_pi_dist u v k)
  exact Metric.hausdorffDist_le_of_mem_dist dist_nonneg (hdir xs ys) (fun p hp ↦ by
    rw [dist_comm xs ys]
    exact hdir ys xs p hp)

/-- The map `xs ↦ hullGraphNonemptyCompact hj xs` is `1`-Lipschitz. -/
theorem lipschitzWith_one_hullGraphNonemptyCompact {j : ℕ} (hj : 1 ≤ j) :
    LipschitzWith 1 (hullGraphNonemptyCompact hj) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro xs ys
  rw [NNReal.coe_one, one_mul, TopologicalSpace.NonemptyCompacts.dist_eq,
    coe_hullGraphNonemptyCompact, coe_hullGraphNonemptyCompact]
  exact hausdorffDist_hullGraphSet_le xs ys

/-- The convex-hull map `xs ↦ hullGraphBody hj xs` is `1`-Lipschitz into `ConvexBody`. -/
theorem lipschitzWith_one_hullGraphBody {j : ℕ} (hj : 1 ≤ j) :
    LipschitzWith 1 (hullGraphBody hj) := by
  have hcomp : hullGraphBody hj =
      TopologicalSpace.NonemptyCompacts.convexHullBody ∘ hullGraphNonemptyCompact hj := by
    ext xs p
    rfl
  rw [hcomp]
  simpa using (TopologicalSpace.NonemptyCompacts.lipschitzWith_one_convexHullBody (V :=
    EuclideanSpace ℝ (Fin 2))).comp (lipschitzWith_one_hullGraphNonemptyCompact hj)

/-- Appending a query curve `x ↦ appendCurve xs x` is `1`-Lipschitz. -/
theorem lipschitzWith_one_appendCurve {j : ℕ} (xs : Fin j → Curve) :
    LipschitzWith 1 (fun x : Curve ↦ appendCurve xs x) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro k
  rcases eq_or_ne k (Fin.last j) with rfl | hne
  · simp [appendCurve_def]
  · let i : Fin j := ⟨k.1, Fin.val_lt_last hne⟩
    have hk_eq : k = i.castSucc := Fin.ext rfl
    simp [appendCurve_def, hk_eq, dist_nonneg]

private lemma inf'_sub_inf'_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f g : ι → ℝ) {d : ℝ} (hd : ∀ i ∈ s, |f i - g i| ≤ d) :
    |s.inf' hs f - s.inf' hs g| ≤ d := by
  obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_inf' hs f
  obtain ⟨k, hk, hgk⟩ := Finset.exists_mem_eq_inf' hs g
  have hgi : s.inf' hs g ≤ g i := Finset.inf'_le g hi
  have hfk : s.inf' hs f ≤ f k := Finset.inf'_le f hk
  have hi_bd := abs_le.mp (hd i hi)
  have hk_bd := abs_le.mp (hd k hk)
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma sup'_sub_sup'_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f g : ι → ℝ) {d : ℝ} (hd : ∀ i ∈ s, |f i - g i| ≤ d) :
    |s.sup' hs f - s.sup' hs g| ≤ d := by
  obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_sup' hs f
  obtain ⟨k, hk, hgk⟩ := Finset.exists_mem_eq_sup' hs g
  have hgi : g i ≤ s.sup' hs g := Finset.le_sup' g hi
  have hfk : f k ≤ s.sup' hs f := Finset.le_sup' f hk
  have hi_bd := abs_le.mp (hd i hi)
  have hk_bd := abs_le.mp (hd k hk)
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma clamp_abs_sub_le {a b y d : ℝ} (hd : 0 ≤ d) (hab : a ≤ b)
    (ha : a ≤ y + d) (hb : y - d ≤ b) :
    |y - max a (min b y)| ≤ d := by
  rcases le_total y a with hya | hay
  · have hmin : min b y ≤ a := (min_le_right b y).trans hya
    rw [max_eq_left hmin, abs_of_nonpos (sub_nonpos.mpr hya)]
    linarith
  · rcases le_total y b with hyb | hby
    · rw [min_eq_right hyb, max_eq_right hay, sub_self, abs_zero]
      exact hd
    · rw [min_eq_left hby, max_eq_right hab, abs_of_nonneg (sub_nonneg.mpr hby)]
      linarith

/-- **Hausdorff Continuity of Planar Bands (Lemma A.1, `Robust_FSD_arxiv.tex:576-581`)**:
the planar band `planarBandSet hj xs` is `1`-Lipschitz in `xs` with respect to the Hausdorff
distance. -/
theorem hausdorffDist_planarBandSet_le {j : ℕ} (hj : 1 ≤ j) (xs ys : Fin j → Curve) :
    Metric.hausdorffDist (planarBandSet hj xs) (planarBandSet hj ys) ≤ dist xs ys := by
  have hdir : ∀ u v : Fin j → Curve, ∀ p ∈ planarBandSet hj u,
      ∃ q ∈ planarBandSet hj v, dist p q ≤ dist u v := by
    intro u v p hp
    rw [planarBandSet_def] at hp
    obtain ⟨t, h0, hlo, hhi⟩ := hp
    let loV : ℝ := Finset.univ.inf' ⟨⟨0, hj⟩, Finset.mem_univ _⟩ (fun k : Fin j ↦ v k t)
    let hiV : ℝ := Finset.univ.sup' ⟨⟨0, hj⟩, Finset.mem_univ _⟩ (fun k : Fin j ↦ v k t)
    have hlo_hi : loV ≤ hiV :=
      (Finset.inf'_le (fun k : Fin j ↦ v k t) (Finset.mem_univ ⟨0, hj⟩)).trans
        (Finset.le_sup' (fun k : Fin j ↦ v k t) (Finset.mem_univ ⟨0, hj⟩))
    let y' : ℝ := max loV (min hiV (p 1))
    refine ⟨planePt (t : ℝ) y', ?_, ?_⟩
    · rw [planarBandSet_def]
      refine ⟨t, planePt_zero _ _, ?_, ?_⟩
      · simp only [planePt_one, y']
        exact le_max_left _ _
      · simp only [planePt_one, y']
        exact max_le hlo_hi (min_le_left _ _)
    · have hp_eq : p = planePt (t : ℝ) (p 1) := by
        ext i
        fin_cases i <;> simp [h0]
      rw [hp_eq, dist_planePt_same_time]
      have hcoord : ∀ k : Fin j, |u k t - v k t| ≤ dist u v :=
        fun k ↦ (curve_abs_sub_le_dist (u k) (v k) t).trans (dist_le_pi_dist u v k)
      have hlo_diff := inf'_sub_inf'_le Finset.univ ⟨⟨0, hj⟩, Finset.mem_univ _⟩
        (fun k ↦ u k t) (fun k ↦ v k t) (fun k _ ↦ hcoord k)
      have hhi_diff := sup'_sub_sup'_le Finset.univ ⟨⟨0, hj⟩, Finset.mem_univ _⟩
        (fun k ↦ u k t) (fun k ↦ v k t) (fun k _ ↦ hcoord k)
      exact clamp_abs_sub_le dist_nonneg hlo_hi
        (by linarith [(abs_le.mp hlo_diff).1]) (by linarith [(abs_le.mp hhi_diff).2])
  exact Metric.hausdorffDist_le_of_mem_dist dist_nonneg (hdir xs ys) (fun p hp ↦ by
    rw [dist_comm xs ys]
    exact hdir ys xs p hp)

/-- The planar band `x ↦ planarBandNonemptyCompact (Nat.succ_pos j) (appendCurve xs x)` is
`1`-Lipschitz in `x : Curve` with respect to the Hausdorff distance (Lemma A.1,
`Robust_FSD_arxiv.tex:576-581`). -/
theorem lipschitzWith_one_planarBand_append {j : ℕ} (xs : Fin j → Curve) :
    LipschitzWith 1
      (fun x : Curve ↦ planarBandNonemptyCompact (Nat.succ_pos j) (appendCurve xs x)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [NNReal.coe_one, one_mul, TopologicalSpace.NonemptyCompacts.dist_eq,
    coe_planarBandNonemptyCompact, coe_planarBandNonemptyCompact]
  refine (hausdorffDist_planarBandSet_le (Nat.succ_pos j) (appendCurve xs x)
    (appendCurve xs y)).trans ?_
  simpa using (lipschitzWith_one_appendCurve xs).dist_le_mul x y

/-- **Hausdorff Continuity of Functional Bands (Lemma A.1, `Robust_FSD_arxiv.tex:576-581`)**:
in the Banach space `Curve`, the functional band `bandCurveSet hj xs` satisfies
`Metric.hausdorffDist (bandCurveSet hj xs) (bandCurveSet hj ys) ≤ dist xs ys`. -/
theorem hausdorffDist_bandCurveSet_le {j : ℕ} (hj : 1 ≤ j) (xs ys : Fin j → Curve) :
    Metric.hausdorffDist (bandCurveSet hj xs) (bandCurveSet hj ys) ≤ dist xs ys := by
  have hdir : ∀ u v : Fin j → Curve, ∀ z ∈ bandCurveSet hj u,
      ∃ w ∈ bandCurveSet hj v, dist z w ≤ dist u v := by
    intro u v z hz
    rw [bandCurveSet_def] at hz
    let loV : Set.Icc (0 : ℝ) 1 → ℝ := fun t ↦
      Finset.univ.inf' ⟨⟨0, hj⟩, Finset.mem_univ _⟩ (fun k : Fin j ↦ v k t)
    let hiV : Set.Icc (0 : ℝ) 1 → ℝ := fun t ↦
      Finset.univ.sup' ⟨⟨0, hj⟩, Finset.mem_univ _⟩ (fun k : Fin j ↦ v k t)
    have hlo_cont : Continuous loV := by
      rw [continuous_iff_continuousAt]
      intro t₀
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hmin : ∀ k : Fin j, ∃ δ > 0, ∀ t, dist t t₀ < δ → |v k t - v k t₀| < ε / 2 :=
        fun k ↦ Metric.continuousAt_iff.mp (v k).continuous.continuousAt (ε / 2) (half_pos hε)
      choose δ hδ_pos hδ using hmin
      let δ₀ : ℝ := Finset.univ.inf' ⟨⟨0, hj⟩, Finset.mem_univ _⟩ δ
      have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff _).mpr fun k _ ↦ hδ_pos k
      refine ⟨δ₀, hδ₀_pos, fun {t} ht ↦ ?_⟩
      rw [Real.dist_eq]
      exact (inf'_sub_inf'_le Finset.univ ⟨⟨0, hj⟩, Finset.mem_univ _⟩
        (fun k ↦ v k t) (fun k ↦ v k t₀) (fun k _ ↦ (hδ k t
          (lt_of_lt_of_le ht (Finset.inf'_le δ (Finset.mem_univ k)))).le)).trans_lt
        (half_lt_self hε)
    have hhi_cont : Continuous hiV := by
      rw [continuous_iff_continuousAt]
      intro t₀
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hmax : ∀ k : Fin j, ∃ δ > 0, ∀ t, dist t t₀ < δ → |v k t - v k t₀| < ε / 2 :=
        fun k ↦ Metric.continuousAt_iff.mp (v k).continuous.continuousAt (ε / 2) (half_pos hε)
      choose δ hδ_pos hδ using hmax
      let δ₀ : ℝ := Finset.univ.inf' ⟨⟨0, hj⟩, Finset.mem_univ _⟩ δ
      have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff _).mpr fun k _ ↦ hδ_pos k
      refine ⟨δ₀, hδ₀_pos, fun {t} ht ↦ ?_⟩
      rw [Real.dist_eq]
      exact (sup'_sub_sup'_le Finset.univ ⟨⟨0, hj⟩, Finset.mem_univ _⟩
        (fun k ↦ v k t) (fun k ↦ v k t₀) (fun k _ ↦ (hδ k t
          (lt_of_lt_of_le ht (Finset.inf'_le δ (Finset.mem_univ k)))).le)).trans_lt
        (half_lt_self hε)
    let w : Curve :=
      { toFun := fun t ↦ max (loV t) (min (hiV t) (z t))
        continuous_toFun := hlo_cont.max (hhi_cont.min z.continuous) }
    have hlo_hi : ∀ t : Set.Icc (0 : ℝ) 1, loV t ≤ hiV t := fun t ↦
      (Finset.inf'_le (fun k : Fin j ↦ v k t) (Finset.mem_univ ⟨0, hj⟩)).trans
        (Finset.le_sup' (fun k : Fin j ↦ v k t) (Finset.mem_univ ⟨0, hj⟩))
    have hcoord : ∀ t : Set.Icc (0 : ℝ) 1, |z t - w t| ≤ dist u v := by
      intro t
      have huv : ∀ k : Fin j, |u k t - v k t| ≤ dist u v :=
        fun k ↦ (curve_abs_sub_le_dist (u k) (v k) t).trans (dist_le_pi_dist u v k)
      have hlo_diff := inf'_sub_inf'_le Finset.univ ⟨⟨0, hj⟩, Finset.mem_univ _⟩
        (fun k ↦ u k t) (fun k ↦ v k t) (fun k _ ↦ huv k)
      have hhi_diff := sup'_sub_sup'_le Finset.univ ⟨⟨0, hj⟩, Finset.mem_univ _⟩
        (fun k ↦ u k t) (fun k ↦ v k t) (fun k _ ↦ huv k)
      exact clamp_abs_sub_le dist_nonneg (hlo_hi t)
        (by linarith [(hz t).1, (abs_le.mp hlo_diff).1])
        (by linarith [(hz t).2, (abs_le.mp hhi_diff).2])
    refine ⟨w, ?_, ?_⟩
    · rw [bandCurveSet_def]
      intro t
      exact ⟨le_max_left _ _, max_le (hlo_hi t) (min_le_left _ _)⟩
    · rw [ContinuousMap.dist_le dist_nonneg]
      intro t
      rw [Real.dist_eq]
      exact hcoord t
  exact Metric.hausdorffDist_le_of_mem_dist dist_nonneg (hdir xs ys) (fun z hz ↦ by
    rw [dist_comm xs ys]
    exact hdir ys xs z hz)

/-! ### Continuity and Measurability of Planar Hull Volumes and ACH Kernel -/

/-- Continuity of `xs ↦ volume.real (hullGraphBody hj xs)` on `Fin j → Curve` for `1 ≤ j`. -/
theorem continuous_volumeReal_hullGraphBody {j : ℕ} (hj : 1 ≤ j) :
    Continuous (fun xs : Fin j → Curve ↦
      volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2)))) :=
  (ConvexBody.volumeReal_continuous (E := EuclideanSpace ℝ (Fin 2))).comp
    (lipschitzWith_one_hullGraphBody hj).continuous

/-- Continuity of `x ↦ volume.real (hullGraphBody (j + 1) (appendCurve xs x))` on `Curve`. -/
theorem continuous_volumeReal_hullGraphBody_append {j : ℕ} (xs : Fin j → Curve) :
    Continuous (fun x : Curve ↦
      volume.real (hullGraphBody (Nat.succ_pos j) (appendCurve xs x) :
        Set (EuclideanSpace ℝ (Fin 2)))) :=
  (continuous_volumeReal_hullGraphBody (Nat.succ_pos j)).comp
    (lipschitzWith_one_appendCurve xs).continuous

private lemma continuous_appendCurve_left (j : ℕ) (x : Curve) :
    Continuous (fun xs : Fin j → Curve ↦ appendCurve xs x) := by
  have hlip : LipschitzWith 1 (fun xs : Fin j → Curve ↦ appendCurve xs x) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro xs ys
    rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
    intro k
    rcases eq_or_ne k (Fin.last j) with rfl | hne
    · simp [appendCurve_def]
    · let i : Fin j := ⟨k.1, Fin.val_lt_last hne⟩
      have hk_eq : k = i.castSucc := Fin.ext rfl
      simpa [appendCurve_def, hk_eq] using dist_le_pi_dist xs ys i
  exact hlip.continuous

/-- For every `j : ℕ` and fixed sample tuple `xs : Fin j → Curve`, the kernel `x ↦ achKernel j x xs`
is continuous on `Curve`. -/
theorem continuous_achKernel_curve (j : ℕ) (xs : Fin j → Curve) :
    Continuous (fun x : Curve ↦ achKernel j x xs) := by
  by_cases hj : 1 ≤ j
  · have hfun : (fun x : Curve ↦ achKernel j x xs) =
        fun x : Curve ↦
          volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) /
            volume.real (hullGraphBody (Nat.succ_pos j) (appendCurve xs x) :
              Set (EuclideanSpace ℝ (Fin 2))) := by
      ext x
      rw [achKernel_def]
      exact dite_eq_left hj
    rw [hfun]
    set num : ℝ := volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2)))
    by_cases hnum : num = 0
    · simp only [hnum, zero_div]
      exact continuous_const
    · have hnum_pos : 0 < num := lt_of_le_of_ne measureReal_nonneg (Ne.symm hnum)
      refine Continuous.div continuous_const (continuous_volumeReal_hullGraphBody_append xs)
        fun x ↦ ?_
      have hle : num ≤ volume.real (hullGraphBody (Nat.succ_pos j) (appendCurve xs x) :
          Set (EuclideanSpace ℝ (Fin 2))) :=
        ConvexBody.volumeReal_mono (hullGraphBody_le_appendCurve hj xs x)
      exact (hnum_pos.trans_le hle).ne'
  · have hfun : (fun x : Curve ↦ achKernel j x xs) = fun _ ↦ 0 := by
      ext x
      rw [achKernel_def]
      exact dite_eq_right hj
    rw [hfun]
    exact continuous_const

/-- For every `j : ℕ` and query curve `x : Curve`, `xs ↦ achKernel j x xs` is Borel measurable on
`Fin j → Curve`. -/
theorem measurable_achKernel (j : ℕ) (x : Curve) :
    Measurable (achKernel j x) := by
  by_cases hj : 1 ≤ j
  · have hfun : achKernel j x = fun xs : Fin j → Curve ↦
        volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) /
          volume.real (hullGraphBody (Nat.succ_pos j) (appendCurve xs x) :
            Set (EuclideanSpace ℝ (Fin 2))) := by
      ext xs
      rw [achKernel_def]
      exact dite_eq_left hj
    rw [hfun]
    have hcont_den : Continuous (fun xs : Fin j → Curve ↦
        volume.real (hullGraphBody (Nat.succ_pos j) (appendCurve xs x) :
          Set (EuclideanSpace ℝ (Fin 2)))) :=
      (continuous_volumeReal_hullGraphBody (Nat.succ_pos j)).comp (continuous_appendCurve_left j x)
    exact (continuous_volumeReal_hullGraphBody hj).measurable.div hcont_den.measurable
  · have hfun : achKernel j x = fun _ ↦ 0 := by
      ext xs
      rw [achKernel_def]
      exact dite_eq_right hj
    rw [hfun]
    exact measurable_const

/-- If `xs ≠ fun _ ↦ x`, the augmented convex hull `hullGraphBody (j + 1) (appendCurve xs x)` has
strictly positive planar Lebesgue measure. -/
theorem volumeReal_hullGraphBody_append_pos {j : ℕ} (x : Curve)
    {xs : Fin j → Curve} (hxs : xs ≠ fun _ ↦ x) :
    0 < volume.real (hullGraphBody (Nat.succ_pos j) (appendCurve xs x) :
      Set (EuclideanSpace ℝ (Fin 2))) := by
  have hex : ∃ k : Fin j, xs k ≠ x := by
    by_contra hall
    push Not at hall
    exact hxs (funext hall)
  obtain ⟨k, hk⟩ := hex
  have hsub : convexHull ℝ
      ({p : EuclideanSpace ℝ (Fin 2) | ∃ t : Set.Icc (0 : ℝ) 1, p 0 = (t : ℝ) ∧ p 1 = xs k t} ∪
       {p : EuclideanSpace ℝ (Fin 2) | ∃ t : Set.Icc (0 : ℝ) 1, p 0 = (t : ℝ) ∧ p 1 = x t}) ⊆
      (hullGraphBody (Nat.succ_pos j) (appendCurve xs x) : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [coe_hullGraphBody, hullGraphSet_appendCurve, hullGraphSet_def]
    refine convexHull_mono (Set.union_subset ?_ Set.subset_union_right)
    exact (Set.subset_iUnion (fun i : Fin j ↦ curveGraph (xs i)) k).trans Set.subset_union_left
  exact (EuclideanSpace.volumeReal_convexHull_graph_union_pos (xs k) x hk).trans_le
    (measureReal_mono hsub
      (hullGraphBody (Nat.succ_pos j) (appendCurve xs x)).isCompact.measure_ne_top)

/-- For `1 ≤ j` and fixed `x : Curve`, the kernel `achKernel j x` is continuous at every tuple
`xs ≠ fun _ ↦ x`. -/
theorem continuousAt_achKernel_of_ne {j : ℕ} (hj : 1 ≤ j) (x : Curve)
    {xs : Fin j → Curve} (hxs : xs ≠ fun _ ↦ x) :
    ContinuousAt (achKernel j x) xs := by
  have hfun : achKernel j x = fun ys : Fin j → Curve ↦
      volume.real (hullGraphBody hj ys : Set (EuclideanSpace ℝ (Fin 2))) /
        volume.real (hullGraphBody (Nat.succ_pos j) (appendCurve ys x) :
          Set (EuclideanSpace ℝ (Fin 2))) := by
    ext ys
    rw [achKernel_def]
    exact dite_eq_left hj
  rw [hfun]
  have hcont_den : Continuous (fun ys : Fin j → Curve ↦
      volume.real (hullGraphBody (Nat.succ_pos j) (appendCurve ys x) :
        Set (EuclideanSpace ℝ (Fin 2)))) :=
    (continuous_volumeReal_hullGraphBody (Nat.succ_pos j)).comp (continuous_appendCurve_left j x)
  exact (continuous_volumeReal_hullGraphBody hj).continuousAt.div hcont_den.continuousAt
    (volumeReal_hullGraphBody_append_pos x hxs).ne'

/-! ### Scalar Affine Invariance (Proposition 3.1) -/

private noncomputable def verticalLinearMap (a : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := planePt (p 0) (a * p 1)
  map_add' p q := by
    ext i
    fin_cases i
    · simp
    · simp only [Fin.mk_one, PiLp.add_apply, planePt_one]
      ring
  map_smul' c p := by
    ext i
    fin_cases i
    · simp
    · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, planePt_one]
      ring

private noncomputable def verticalAffineMap (a b : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := planePt 0 b + verticalLinearMap a p
  linear := verticalLinearMap a
  map_vadd' p v := by
    simp only [vadd_eq_add, map_add]
    abel

private lemma verticalAffineMap_apply (a b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    verticalAffineMap a b p = planePt (p 0) (a * p 1 + b) := by
  ext i
  fin_cases i
  · simp [verticalAffineMap, verticalLinearMap]
  · change (planePt 0 b + verticalLinearMap a p) 1 = a * p 1 + b
    simp [verticalLinearMap]
    ring

private lemma image_curveGraph_verticalAffineMap (a b : ℝ) (x : Curve) :
    verticalAffineMap a b '' curveGraph x = curveGraph (affineCurve a b x) := by
  ext q
  simp only [Set.mem_image, mem_curveGraph_iff, affineCurve_apply, verticalAffineMap_apply]
  constructor
  · rintro ⟨p, ⟨t, h0, h1⟩, rfl⟩
    exact ⟨t, by simp [h0], by simp [h1]⟩
  · rintro ⟨t, h0, h1⟩
    refine ⟨planePt (t : ℝ) (x t), ⟨t, planePt_zero _ _, planePt_one _ _⟩, ?_⟩
    ext i
    fin_cases i <;> simp [h0, h1]

private lemma volumeReal_hullGraphBody_affine {j : ℕ} (hj : 1 ≤ j) (a b : ℝ) (xs : Fin j → Curve) :
    volume.real (hullGraphBody hj (fun k ↦ affineCurve a b (xs k)) :
      Set (EuclideanSpace ℝ (Fin 2))) =
      |a| * volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hdet : LinearMap.det (verticalLinearMap a) = a := by
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    rw [← LinearMap.det_toMatrix e.toBasis (verticalLinearMap a), Matrix.det_fin_two]
    simp [e, verticalLinearMap, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr]
  have himg_set : verticalAffineMap a b '' hullGraphSet xs =
      hullGraphSet (fun k ↦ affineCurve a b (xs k)) := by
    rw [hullGraphSet_def, Set.image_iUnion, hullGraphSet_def]
    refine Set.iUnion_congr fun k ↦ image_curveGraph_verticalAffineMap a b (xs k)
  have himg_hull : (hullGraphBody hj (fun k ↦ affineCurve a b (xs k)) :
      Set (EuclideanSpace ℝ (Fin 2))) =
      planePt 0 b +ᵥ
        (verticalLinearMap a '' (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2)))) := by
    rw [coe_hullGraphBody, coe_hullGraphBody, ← himg_set, ← AffineMap.image_convexHull]
    ext q
    simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add, verticalAffineMap]
    exact ⟨fun ⟨p, hp, hpq⟩ ↦ ⟨_, ⟨p, hp, rfl⟩, hpq⟩,
      fun ⟨_, ⟨p, hp, rfl⟩, hpq⟩ ↦ ⟨p, hp, hpq⟩⟩
  rw [himg_hull, Measure.real, measure_vadd,
    Measure.addHaar_image_linearMap volume (verticalLinearMap a)
      (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))),
    hdet, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg a), ← Measure.real]

/-- Scalar affine invariance of the ACH kernel `achKernel` for all `a ≠ 0` and `b : ℝ`. -/
theorem achKernel_affine (j : ℕ) (x : Curve) (xs : Fin j → Curve) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    achKernel j (affineCurve a b x) (fun k ↦ affineCurve a b (xs k)) = achKernel j x xs := by
  rw [achKernel_def, achKernel_def]
  split_ifs with hj
  · have happ : appendCurve (fun k ↦ affineCurve a b (xs k)) (affineCurve a b x) =
        fun k ↦ affineCurve a b (appendCurve xs x k) := by
      ext k t
      rcases eq_or_ne k (Fin.last j) with rfl | hne
      · simp [appendCurve_def]
      · let i : Fin j := ⟨k.1, Fin.val_lt_last hne⟩
        have hk_eq : k = i.castSucc := Fin.ext rfl
        simp [appendCurve_def, hk_eq]
    rw [happ, volumeReal_hullGraphBody_affine hj a b xs,
      volumeReal_hullGraphBody_affine (Nat.succ_pos j) a b (appendCurve xs x),
      mul_div_mul_left _ _ (abs_ne_zero.mpr ha)]
  · rfl

private lemma map_piProb {j : ℕ} (f : Curve → Curve) (hf : Continuous f)
    (P : ProbabilityMeasure Curve) :
    (piProb P : Measure (Fin j → Curve)).map (fun xs k ↦ f (xs k)) =
      piProb (pushforwardProb f hf P) := by
  rw [piProb_def, piProb_def]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hmeas : Measurable (fun xs : Fin j → Curve ↦ fun k ↦ f (xs k)) :=
    Measurable.of_eval fun k ↦ hf.measurable.comp (measurable_pi_apply k)
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun xs : Fin j → Curve ↦ fun k ↦ f (xs k)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun k ↦ f ⁻¹' s k) := by
    ext xs
    simp
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [coe_pushforwardProb, Measure.map_apply hf.measurable (hs k)]

/-- Scalar affine invariance of population ACH depth `achDepth`
(Proposition 3.1, `Robust_FSD_arxiv.tex:227-228`). -/
theorem achDepth_affine (J : ℕ) (x : Curve) (P : ProbabilityMeasure Curve)
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    achDepth J x P = achDepth J (affineCurve a b x)
      (pushforwardProb (affineCurve a b) (continuous_affineCurve a b) P) := by
  rw [achDepth_def, achDepth_def, ← map_piProb (affineCurve a b) (continuous_affineCurve a b) P]
  have hmeas : Measurable (fun xs : Fin J → Curve ↦ fun k ↦ affineCurve a b (xs k)) :=
    Measurable.of_eval fun k ↦ (continuous_affineCurve a b).measurable.comp (measurable_pi_apply k)
  rw [integral_map hmeas.aemeasurable
    (measurable_achKernel J (affineCurve a b x)).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun xs ↦ ?_)
  exact (achKernel_affine J x xs ha b).symm

/-- Scalar affine invariance of average ACH depth `avgAchDepth`
(Proposition 3.1, `Robust_FSD_arxiv.tex:227-228`). -/
theorem avgAchDepth_affine (J : ℕ) (x : Curve) (P : ProbabilityMeasure Curve)
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    avgAchDepth J x P = avgAchDepth J (affineCurve a b x)
      (pushforwardProb (affineCurve a b) (continuous_affineCurve a b) P) := by
  rw [avgAchDepth_def, avgAchDepth_def]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ achDepth_affine j x P ha b

/-- `achDepth J` satisfies `IsScalarAffineInvariantDepth` for every `J : ℕ`
(Proposition 3.1, `Robust_FSD_arxiv.tex:227-228`). -/
theorem isScalarAffineInvariantDepth_achDepth (J : ℕ) :
    IsScalarAffineInvariantDepth (achDepth J) := by
  rw [isScalarAffineInvariantDepth_def]
  intro x P a b ha
  exact achDepth_affine J x P ha b

/-- `avgAchDepth J` satisfies `IsScalarAffineInvariantDepth` for every `J : ℕ`
(Proposition 3.1, `Robust_FSD_arxiv.tex:227-228`). -/
theorem isScalarAffineInvariantDepth_avgAchDepth (J : ℕ) :
    IsScalarAffineInvariantDepth (avgAchDepth J) := by
  rw [isScalarAffineInvariantDepth_def]
  intro x P a b ha
  exact avgAchDepth_affine J x P ha b

end Papers.arxiv_1910_04085

end
