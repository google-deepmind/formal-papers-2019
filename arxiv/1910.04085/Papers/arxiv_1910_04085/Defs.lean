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

public import PaperLib.Geometry.Convex.HausdorffVolume
public import PaperLib.Statistics.Asymptotic.UStatisticSLLN
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

import Mathlib.Topology.MetricSpace.Bounded

/-!
# Definitions for the Area of the Convex Hull (ACH) Functional Depth

This module defines the functional data space, planar curve-graph convex hulls, population and
empirical ACH depths, piecewise-linear curve reconstruction from discrete time grids, and the
functional statistical depth axioms from Staerman, Mozharovskyi, and Clémençon
(`arXiv:1910.04085v2`):

- `Curve`: the Banach space `C(Set.Icc (0 : ℝ) 1, ℝ)` of continuous curves on
  `[0, 1]`.
- `curveGraph`, `hullGraphSet`, `hullGraphBody`:
  planar graphs of curves in `EuclideanSpace ℝ (Fin 2)` and their convex hulls as `ConvexBody`
  elements.
- `bandCurveSet`, `planarBandSet`,
  `planarBandNonemptyCompact`: functional and planar curve bands.
- `achKernel`, `achDepth`, `avgAchDepth`:
  degree-`J` ACH depth `D_J(x, P)` and average ACH depth `\bar{D}_J(x, P)`
  (Definition 3.1, `Robust_FSD_arxiv.tex:187-197`).
- `empAchDepth`, `avgEmpAchDepth`: empirical $U$-statistic estimators
  `D_{J, n}(x)` and `\bar{D}_{J, n}(x)`
  (Eq. (2), `Robust_FSD_arxiv.tex:208-215`).
- `TimeGrid`, `piecewiseLinearInterp`,
  `sampledAchDepth`, `avgSampledAchDepth`: piecewise-linear
  reconstruction from sampled curves and the corresponding discrete-sampling depth estimators.
- `IsNonDegenerateDepth`, `IsScalarAffineInvariantDepth`,
  `IsPointSymmetricAround`, `IsMaximalAtCenterDepth`,
  `VanishesAtInfinityDepth`, `IsDecreasingFromDeepestDepth`,
  `IsContinuousInCurveDepth`, `IsContinuousAtMeasureDepth`,
  `IsUniformlyContinuousOnMeasuresDepth`: functional depth axioms.

## Source correspondence

Source: `Robust_FSD_arxiv.tex` (`arXiv:1910.04085v2`).

- Section 2.2: `Curve`, `IsNonDegenerateDepth`,
  `IsScalarAffineInvariantDepth`, `IsPointSymmetricAround`, `IsMaximalAtCenterDepth`,
  `VanishesAtInfinityDepth`, `IsDecreasingFromDeepestDepth`, `IsContinuousInCurveDepth`,
  `IsContinuousAtMeasureDepth`, `IsUniformlyContinuousOnMeasuresDepth`.
- Section 3, Definition 3.1, Eq. (2): `curveGraph`,
  `hullGraphSet`, `hullGraphBody`, `achKernel`, `achDepth`, `avgAchDepth`, `empAchDepth`,
  `avgEmpAchDepth`.
- Section 3.2: `TimeGrid`, `piecewiseLinearInterp`, `sampledAchDepth`,
  `avgSampledAchDepth`.
- Appendix A.6: `bandCurveSet`, `planarBandSet`, `planarBandNonemptyCompact`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open Filter Finset MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1910_04085

/-! ### Feature Space and Planar Curve Graphs -/

/-- The Kolmogorov space `C([0, 1], ℝ)` of real-valued continuous curves on `[0, 1]` equipped with
the supremum norm. -/
abbrev Curve : Type := C(Set.Icc (0 : ℝ) 1, ℝ)

/-- Canonical point `(t, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
noncomputable def planePt (t y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.finTwoMeasurableEquiv.symm (t, y)

@[simp]
theorem planePt_zero (t y : ℝ) : (planePt t y) 0 = t :=
  (EuclideanSpace.finTwoMeasurableEquiv_symm_apply (t, y)).1

@[simp]
theorem planePt_one (t y : ℝ) : (planePt t y) 1 = y :=
  (EuclideanSpace.finTwoMeasurableEquiv_symm_apply (t, y)).2

/-- Continuity of `(t, y) ↦ planePt t y`. -/
theorem continuous_planePt : Continuous (fun q : ℝ × ℝ ↦ planePt q.1 q.2) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd])

/-- The planar graph `{(t, x(t)) : t ∈ [0, 1]}` of a continuous curve `x : Curve` inside
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
def curveGraph (x : Curve) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ t : Set.Icc (0 : ℝ) 1, p 0 = (t : ℝ) ∧ p 1 = x t}

/-- Definitional unfolding of `curveGraph`. -/
theorem curveGraph_def (x : Curve) :
    curveGraph x = {p | ∃ t : Set.Icc (0 : ℝ) 1, p 0 = (t : ℝ) ∧ p 1 = x t} :=
  rfl

@[simp]
theorem mem_curveGraph_iff (x : Curve) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ curveGraph x ↔ ∃ t : Set.Icc (0 : ℝ) 1, p 0 = (t : ℝ) ∧ p 1 = x t :=
  Iff.rfl

theorem planePt_mem_curveGraph (x : Curve) (t : Set.Icc (0 : ℝ) 1) :
    planePt (t : ℝ) (x t) ∈ curveGraph x :=
  ⟨t, planePt_zero _ _, planePt_one _ _⟩

theorem curveGraph_eq_range (x : Curve) :
    curveGraph x = Set.range (fun t : Set.Icc (0 : ℝ) 1 ↦ planePt (t : ℝ) (x t)) := by
  ext p
  simp only [mem_curveGraph_iff, Set.mem_range]
  constructor
  · rintro ⟨t, h0, h1⟩
    refine ⟨t, ?_⟩
    ext i
    fin_cases i <;> simp [h0, h1]
  · rintro ⟨t, rfl⟩
    exact ⟨t, by simp, by simp⟩

theorem isCompact_curveGraph (x : Curve) : IsCompact (curveGraph x) := by
  rw [curveGraph_eq_range]
  exact isCompact_range (continuous_planePt.comp (continuous_subtype_val.prodMk x.continuous))

theorem curveGraph_nonempty (x : Curve) : (curveGraph x).Nonempty :=
  ⟨planePt 0 (x ⟨0, left_mem_Icc.mpr zero_le_one⟩),
    planePt_mem_curveGraph x ⟨0, left_mem_Icc.mpr zero_le_one⟩⟩

/-- Union of the planar graphs of a finite tuple of curves `xs : Fin j → Curve`. -/
@[expose]
def hullGraphSet {j : ℕ} (xs : Fin j → Curve) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ k : Fin j, curveGraph (xs k)

/-- Definitional unfolding of `hullGraphSet`. -/
theorem hullGraphSet_def {j : ℕ} (xs : Fin j → Curve) :
    hullGraphSet xs = ⋃ k : Fin j, curveGraph (xs k) :=
  rfl

theorem isCompact_hullGraphSet {j : ℕ} (xs : Fin j → Curve) : IsCompact (hullGraphSet xs) :=
  isCompact_iUnion fun k ↦ isCompact_curveGraph (xs k)

theorem hullGraphSet_nonempty {j : ℕ} (hj : 1 ≤ j) (xs : Fin j → Curve) :
    (hullGraphSet xs).Nonempty := by
  obtain ⟨p, hp⟩ := curveGraph_nonempty (xs ⟨0, hj⟩)
  exact ⟨p, Set.mem_iUnion.mpr ⟨⟨0, hj⟩, hp⟩⟩

/-- Nonempty compact planar graph union `hullGraphSet xs` as an element of
`TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin 2))`. -/
@[expose]
noncomputable def hullGraphNonemptyCompact {j : ℕ} (hj : 1 ≤ j) (xs : Fin j → Curve) :
    TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin 2)) :=
  ⟨⟨hullGraphSet xs, isCompact_hullGraphSet xs⟩, hullGraphSet_nonempty hj xs⟩

@[simp]
theorem coe_hullGraphNonemptyCompact {j : ℕ} (hj : 1 ≤ j) (xs : Fin j → Curve) :
    (hullGraphNonemptyCompact hj xs : Set (EuclideanSpace ℝ (Fin 2))) = hullGraphSet xs :=
  rfl

/-- Convex hull of the planar graphs of `xs : Fin j → Curve` (`1 ≤ j`) as a `ConvexBody` in
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
noncomputable def hullGraphBody {j : ℕ} (hj : 1 ≤ j) (xs : Fin j → Curve) :
    ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
  (hullGraphNonemptyCompact hj xs).convexHullBody

/-- Definitional unfolding of `hullGraphBody`. -/
theorem hullGraphBody_def {j : ℕ} (hj : 1 ≤ j) (xs : Fin j → Curve) :
    hullGraphBody hj xs = (hullGraphNonemptyCompact hj xs).convexHullBody :=
  rfl

@[simp]
theorem coe_hullGraphBody {j : ℕ} (hj : 1 ≤ j) (xs : Fin j → Curve) :
    (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) = convexHull ℝ (hullGraphSet xs) :=
  rfl

/-- Appending a query curve `x` to a `j`-tuple of curves `xs : Fin j → Curve`. -/
@[expose]
def appendCurve {j : ℕ} (xs : Fin j → Curve) (x : Curve) : Fin (j + 1) → Curve :=
  Fin.snoc xs x

/-- Definitional unfolding of `appendCurve`. -/
theorem appendCurve_def {j : ℕ} (xs : Fin j → Curve) (x : Curve) :
    appendCurve xs x = Fin.snoc xs x :=
  rfl

theorem hullGraphSet_appendCurve {j : ℕ} (xs : Fin j → Curve) (x : Curve) :
    hullGraphSet (appendCurve xs x) = hullGraphSet xs ∪ curveGraph x := by
  ext p
  simp only [hullGraphSet_def, appendCurve_def, Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨k, hk⟩
    rcases eq_or_ne k (Fin.last j) with rfl | hne
    · exact Or.inr (by simpa using hk)
    · let i : Fin j := ⟨k.1, Fin.val_lt_last hne⟩
      have hk_eq : k = i.castSucc := Fin.ext rfl
      rw [hk_eq, Fin.snoc_castSucc] at hk
      exact Or.inl ⟨i, hk⟩
  · rintro (⟨k, hk⟩ | hx)
    · exact ⟨k.castSucc, by simpa using hk⟩
    · exact ⟨Fin.last j, by simpa using hx⟩

theorem hullGraphBody_le_appendCurve {j : ℕ} (hj : 1 ≤ j) (xs : Fin j → Curve) (x : Curve) :
    hullGraphBody hj xs ≤ hullGraphBody (Nat.succ_pos j) (appendCurve xs x) := by
  change (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) ⊆
    (hullGraphBody (Nat.succ_pos j) (appendCurve xs x) : Set (EuclideanSpace ℝ (Fin 2)))
  rw [coe_hullGraphBody, coe_hullGraphBody, hullGraphSet_appendCurve]
  exact convexHull_mono Set.subset_union_left

/-! ### Functional and Planar Curve Bands -/

/-- Functional band `Band(xs)` in `Curve`: the set of continuous curves pointwise trapped between
the pointwise minimum and pointwise maximum of `xs : Fin j → Curve` (`1 ≤ j`). -/
@[expose]
def bandCurveSet {j : ℕ} (hj : 1 ≤ j) (xs : Fin j → Curve) : Set Curve :=
  {z | ∀ t : Set.Icc (0 : ℝ) 1,
    Finset.univ.inf' ⟨⟨0, hj⟩, Finset.mem_univ _⟩ (fun k : Fin j ↦ xs k t) ≤ z t ∧
      z t ≤ Finset.univ.sup' ⟨⟨0, hj⟩, Finset.mem_univ _⟩ (fun k : Fin j ↦ xs k t)}

/-- Definitional unfolding of `bandCurveSet`. -/
theorem bandCurveSet_def {j : ℕ} (hj : 1 ≤ j) (xs : Fin j → Curve) :
    bandCurveSet hj xs = {z | ∀ t : Set.Icc (0 : ℝ) 1,
      Finset.univ.inf' ⟨⟨0, hj⟩, Finset.mem_univ _⟩ (fun k : Fin j ↦ xs k t) ≤ z t ∧
        z t ≤ Finset.univ.sup' ⟨⟨0, hj⟩, Finset.mem_univ _⟩ (fun k : Fin j ↦ xs k t)} :=
  rfl

theorem bandCurveSet_nonempty {j : ℕ} (hj : 1 ≤ j) (xs : Fin j → Curve) :
    (bandCurveSet hj xs).Nonempty := by
  refine ⟨xs ⟨0, hj⟩, fun t ↦ ⟨?_, ?_⟩⟩
  · exact Finset.inf'_le (fun k : Fin j ↦ xs k t) (Finset.mem_univ ⟨0, hj⟩)
  · exact Finset.le_sup' (fun k : Fin j ↦ xs k t) (Finset.mem_univ ⟨0, hj⟩)

/-- Planar band region in `EuclideanSpace ℝ (Fin 2)` spanned by `xs : Fin j → Curve` (`1 ≤ j`). -/
@[expose]
def planarBandSet {j : ℕ} (hj : 1 ≤ j) (xs : Fin j → Curve) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ t : Set.Icc (0 : ℝ) 1, p 0 = (t : ℝ) ∧
    Finset.univ.inf' ⟨⟨0, hj⟩, Finset.mem_univ _⟩ (fun k : Fin j ↦ xs k t) ≤ p 1 ∧
      p 1 ≤ Finset.univ.sup' ⟨⟨0, hj⟩, Finset.mem_univ _⟩ (fun k : Fin j ↦ xs k t)}

/-- Definitional unfolding of `planarBandSet`. -/
theorem planarBandSet_def {j : ℕ} (hj : 1 ≤ j) (xs : Fin j → Curve) :
    planarBandSet hj xs = {p | ∃ t : Set.Icc (0 : ℝ) 1, p 0 = (t : ℝ) ∧
      Finset.univ.inf' ⟨⟨0, hj⟩, Finset.mem_univ _⟩ (fun k : Fin j ↦ xs k t) ≤ p 1 ∧
        p 1 ≤ Finset.univ.sup' ⟨⟨0, hj⟩, Finset.mem_univ _⟩ (fun k : Fin j ↦ xs k t)} :=
  rfl

private lemma continuous_finset_inf' {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.inf' hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd rfl (Finset.nonempty_iff_ne_empty.mp hs)
  | insert a s ha ih =>
      rcases s.eq_empty_or_nonempty with rfl | hs'
      · simpa using hf a (Finset.mem_insert_self a ∅)
      · have hfun : (fun x ↦ (insert a s).inf' hs (fun i ↦ f i x)) =
            fun x ↦ min (f a x) (s.inf' hs' (fun i ↦ f i x)) := by
          ext x
          refine le_antisymm ?_ ?_
          · exact le_min (Finset.inf'_le (fun i ↦ f i x) (Finset.mem_insert_self a s))
              (Finset.le_inf' _ _ fun i hi ↦
                Finset.inf'_le (fun k ↦ f k x) (Finset.mem_insert_of_mem hi))
          · refine Finset.le_inf' _ _ fun i hi ↦ ?_
            rcases Finset.mem_insert.mp hi with rfl | his
            · exact min_le_left _ _
            · exact (min_le_right _ _).trans (Finset.inf'_le (fun k ↦ f k x) his)
        rw [hfun]
        exact (hf a (Finset.mem_insert_self a s)).min
          (ih hs' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_sup' {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd rfl (Finset.nonempty_iff_ne_empty.mp hs)
  | insert a s ha ih =>
      rcases s.eq_empty_or_nonempty with rfl | hs'
      · simpa using hf a (Finset.mem_insert_self a ∅)
      · have hfun : (fun x ↦ (insert a s).sup' hs (fun i ↦ f i x)) =
            fun x ↦ max (f a x) (s.sup' hs' (fun i ↦ f i x)) := by
          ext x
          refine le_antisymm ?_ ?_
          · refine Finset.sup'_le _ _ fun i hi ↦ ?_
            rcases Finset.mem_insert.mp hi with rfl | his
            · exact le_max_left _ _
            · exact (Finset.le_sup' (fun k ↦ f k x) his).trans (le_max_right _ _)
          · exact max_le (Finset.le_sup' (fun i ↦ f i x) (Finset.mem_insert_self a s))
              (Finset.sup'_le _ _ fun i hi ↦
                Finset.le_sup' (fun k ↦ f k x) (Finset.mem_insert_of_mem hi))
        rw [hfun]
        exact (hf a (Finset.mem_insert_self a s)).max
          (ih hs' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem isCompact_planarBandSet {j : ℕ} (hj : 1 ≤ j) (xs : Fin j → Curve) :
    IsCompact (planarBandSet hj xs) := by
  let lo : Set.Icc (0 : ℝ) 1 → ℝ := fun t ↦
    Finset.univ.inf' ⟨⟨0, hj⟩, Finset.mem_univ _⟩ (fun k : Fin j ↦ xs k t)
  let hi : Set.Icc (0 : ℝ) 1 → ℝ := fun t ↦
    Finset.univ.sup' ⟨⟨0, hj⟩, Finset.mem_univ _⟩ (fun k : Fin j ↦ xs k t)
  have hlo : Continuous lo :=
    continuous_finset_inf' Finset.univ ⟨⟨0, hj⟩, Finset.mem_univ _⟩ _
      fun k _ ↦ (xs k).continuous
  have hhi : Continuous hi :=
    continuous_finset_sup' Finset.univ ⟨⟨0, hj⟩, Finset.mem_univ _⟩ _
      fun k _ ↦ (xs k).continuous
  let K : Set (Set.Icc (0 : ℝ) 1 × ℝ) := {q | q.2 ∈ Set.Icc (lo q.1) (hi q.1)}
  have hK_closed : IsClosed K :=
    (isClosed_le (hlo.comp continuous_fst) continuous_snd).inter
      (isClosed_le continuous_snd (hhi.comp continuous_fst))
  obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image hhi.continuousOn
  obtain ⟨m, hm⟩ := isCompact_univ.bddBelow_image hlo.continuousOn
  have hK_sub : K ⊆ Set.univ ×ˢ Set.Icc m M := by
    rintro ⟨t, y⟩ ⟨h1, h2⟩
    refine ⟨Set.mem_univ t, ?_, ?_⟩
    · exact (hm ⟨t, Set.mem_univ t, rfl⟩).trans h1
    · exact h2.trans (hM ⟨t, Set.mem_univ t, rfl⟩)
  have hK_cpt : IsCompact K :=
    (isCompact_univ.prod isCompact_Icc).of_isClosed_subset hK_closed hK_sub
  let φ : Set.Icc (0 : ℝ) 1 × ℝ → EuclideanSpace ℝ (Fin 2) := fun q ↦ planePt (q.1 : ℝ) q.2
  have hφ : Continuous φ :=
    continuous_planePt.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have himg : φ '' K = planarBandSet hj xs := by
    ext p
    simp only [Set.mem_image, K, planarBandSet_def, Set.mem_ofPred_eq, Set.mem_Icc, φ]
    constructor
    · rintro ⟨⟨t, y⟩, ⟨h1, h2⟩, rfl⟩
      exact ⟨t, by simp, by simpa using h1, by simpa using h2⟩
    · rintro ⟨t, h0, h1, h2⟩
      refine ⟨(t, p 1), ⟨h1, h2⟩, ?_⟩
      ext i
      fin_cases i <;> simp [h0]
  rw [← himg]
  exact hK_cpt.image hφ

theorem planarBandSet_nonempty {j : ℕ} (hj : 1 ≤ j) (xs : Fin j → Curve) :
    (planarBandSet hj xs).Nonempty := by
  obtain ⟨p, t, h0, h1⟩ := curveGraph_nonempty (xs ⟨0, hj⟩)
  refine ⟨p, t, h0, ?_, ?_⟩
  · rw [h1]
    exact Finset.inf'_le (fun k : Fin j ↦ xs k t) (Finset.mem_univ ⟨0, hj⟩)
  · rw [h1]
    exact Finset.le_sup' (fun k : Fin j ↦ xs k t) (Finset.mem_univ ⟨0, hj⟩)

/-- Nonempty compact planar band `planarBandSet hj xs` in `TopologicalSpace.NonemptyCompacts`. -/
@[expose]
noncomputable def planarBandNonemptyCompact {j : ℕ} (hj : 1 ≤ j) (xs : Fin j → Curve) :
    TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin 2)) :=
  ⟨⟨planarBandSet hj xs, isCompact_planarBandSet hj xs⟩, planarBandSet_nonempty hj xs⟩

@[simp]
theorem coe_planarBandNonemptyCompact {j : ℕ} (hj : 1 ≤ j) (xs : Fin j → Curve) :
    (planarBandNonemptyCompact hj xs : Set (EuclideanSpace ℝ (Fin 2))) = planarBandSet hj xs :=
  rfl

/-! ### ACH Kernel, Population Depth, and Empirical U-Statistics -/

/-- The degree-`j` ACH depth kernel `\Phi_x(y_1, ..., y_j)` defined as the area ratio
`\lambda(conv(graph({y_1, ..., y_j}))) / \lambda(conv(graph({y_1, ..., y_j, x})))`
(with `0` when `j = 0`; Definition 3.1, `Robust_FSD_arxiv.tex:187-197`). -/
@[expose]
noncomputable def achKernel (j : ℕ) (x : Curve) (xs : Fin j → Curve) : ℝ :=
  if hj : 1 ≤ j then
    volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) /
      volume.real (hullGraphBody (Nat.succ_pos j) (appendCurve xs x) :
        Set (EuclideanSpace ℝ (Fin 2)))
  else 0

/-- Definitional unfolding of `achKernel`. -/
theorem achKernel_def (j : ℕ) (x : Curve) (xs : Fin j → Curve) :
    achKernel j x xs =
      if hj : 1 ≤ j then
        volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) /
          volume.real (hullGraphBody (Nat.succ_pos j) (appendCurve xs x) :
            Set (EuclideanSpace ℝ (Fin 2)))
      else 0 :=
  rfl

theorem achKernel_nonneg (j : ℕ) (x : Curve) (xs : Fin j → Curve) :
    0 ≤ achKernel j x xs := by
  rw [achKernel_def]
  split_ifs
  · exact div_nonneg measureReal_nonneg measureReal_nonneg
  · exact le_rfl

theorem achKernel_le_one (j : ℕ) (x : Curve) (xs : Fin j → Curve) :
    achKernel j x xs ≤ 1 := by
  rw [achKernel_def]
  split_ifs with hj
  · exact div_le_one_of_le₀
      (ConvexBody.volumeReal_mono (hullGraphBody_le_appendCurve hj xs x)) measureReal_nonneg
  · exact zero_le_one

theorem abs_achKernel_le_one (j : ℕ) (x : Curve) (xs : Fin j → Curve) :
    |achKernel j x xs| ≤ 1 :=
  abs_le.mpr ⟨by linarith [achKernel_nonneg j x xs], achKernel_le_one j x xs⟩

theorem achKernel_perm {j : ℕ} (x : Curve) (xs : Fin j → Curve) (σ : Equiv.Perm (Fin j)) :
    achKernel j x (xs ∘ σ) = achKernel j x xs := by
  rw [achKernel_def, achKernel_def]
  split_ifs with hj
  · have hunion : (⋃ k : Fin j, curveGraph ((xs ∘ σ) k)) = ⋃ k : Fin j, curveGraph (xs k) := by
      ext p
      simp only [Set.mem_iUnion, Function.comp_apply]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨σ k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨σ.symm k, by simpa using hk⟩⟩
    have h1 : hullGraphBody hj (xs ∘ σ) = hullGraphBody hj xs := by
      apply ConvexBody.ext
      simp only [coe_hullGraphBody, hullGraphSet_def, hunion]
    have h2 : hullGraphBody (Nat.succ_pos j) (appendCurve (xs ∘ σ) x) =
        hullGraphBody (Nat.succ_pos j) (appendCurve xs x) := by
      apply ConvexBody.ext
      rw [coe_hullGraphBody, coe_hullGraphBody, hullGraphSet_appendCurve, hullGraphSet_appendCurve,
        hullGraphSet_def, hullGraphSet_def, hunion]
    rw [h1, h2]
  · rfl

/-- Product probability measure `P^{\otimes j}` on `Fin j → Curve`. -/
@[expose]
noncomputable def piProb {j : ℕ} (P : ProbabilityMeasure Curve) : Measure (Fin j → Curve) :=
  Measure.pi (fun _ : Fin j ↦ (P : Measure Curve))

/-- Definitional unfolding of `piProb`. -/
theorem piProb_def {j : ℕ} (P : ProbabilityMeasure Curve) :
    piProb P = Measure.pi (fun _ : Fin j ↦ (P : Measure Curve)) :=
  rfl

instance instIsProbabilityMeasurePiProb {j : ℕ} (P : ProbabilityMeasure Curve) :
    IsProbabilityMeasure (piProb P : Measure (Fin j → Curve)) := by
  rw [piProb_def]
  infer_instance

/-- The degree-`J` population ACH depth `D_J(x, P)` of curve `x` with respect to `P`
(Definition 3.1, `Robust_FSD_arxiv.tex:187-192`). -/
@[expose]
noncomputable def achDepth (J : ℕ) (x : Curve) (P : ProbabilityMeasure Curve) : ℝ :=
  ∫ xs, achKernel J x xs ∂piProb P

/-- Definitional unfolding of `achDepth`. -/
theorem achDepth_def (J : ℕ) (x : Curve) (P : ProbabilityMeasure Curve) :
    achDepth J x P = ∫ xs, achKernel J x xs ∂piProb P :=
  rfl

/-- The average ACH depth `\bar{D}_J(x, P) = J⁻¹ * ∑ j ∈ {1, ..., J}, D_j(x, P)`
(Definition 3.1, `Robust_FSD_arxiv.tex:193-197`). -/
@[expose]
noncomputable def avgAchDepth (J : ℕ) (x : Curve) (P : ProbabilityMeasure Curve) : ℝ :=
  (J : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 J, achDepth j x P

/-- Definitional unfolding of `avgAchDepth`. -/
theorem avgAchDepth_def (J : ℕ) (x : Curve) (P : ProbabilityMeasure Curve) :
    avgAchDepth J x P = (J : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 J, achDepth j x P :=
  rfl

theorem achDepth_nonneg (J : ℕ) (x : Curve) (P : ProbabilityMeasure Curve) :
    0 ≤ achDepth J x P :=
  integral_nonneg fun xs ↦ achKernel_nonneg J x xs

theorem achDepth_le_one (J : ℕ) (x : Curve) (P : ProbabilityMeasure Curve) :
    achDepth J x P ≤ 1 := by
  calc achDepth J x P
      ≤ ∫ _xs, (1 : ℝ) ∂piProb P :=
        integral_mono_of_nonneg (ae_of_all _ fun xs ↦ achKernel_nonneg J x xs)
          (integrable_const 1) (ae_of_all _ fun xs ↦ achKernel_le_one J x xs)
    _ = 1 := by simp

theorem avgAchDepth_nonneg (J : ℕ) (x : Curve) (P : ProbabilityMeasure Curve) :
    0 ≤ avgAchDepth J x P := by
  rw [avgAchDepth_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg J))
    (Finset.sum_nonneg fun j _ ↦ achDepth_nonneg j x P)

theorem avgAchDepth_le_one (J : ℕ) (x : Curve) (P : ProbabilityMeasure Curve) :
    avgAchDepth J x P ≤ 1 := by
  rw [avgAchDepth_def]
  by_cases hJ : J = 0
  · subst hJ
    simp
  · have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hJ)
    calc (J : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 J, achDepth j x P
        ≤ (J : ℝ)⁻¹ * ∑ _j ∈ Finset.Icc 1 J, (1 : ℝ) := by
          gcongr with j _
          exact achDepth_le_one j x P
      _ = (J : ℝ)⁻¹ * (J : ℝ) := by simp
      _ = 1 := inv_mul_cancel₀ hJ_pos.ne'

/-- Empirical degree-`J` ACH depth `D_{J, n}(x)` computed as the degree-`J` empirical
$U$-statistic `ProbabilityTheory.empiricalUStat` of `achKernel J x` over the first `n` sample
curves `X : ℕ → Curve` (Eq. (2), `Robust_FSD_arxiv.tex:208-211`). -/
@[expose]
noncomputable def empAchDepth (J n : ℕ) (x : Curve) (X : ℕ → Curve) : ℝ :=
  ProbabilityTheory.empiricalUStat J (achKernel J x) (fun i : Fin n ↦ X i)

/-- Definitional unfolding of `empAchDepth`. -/
theorem empAchDepth_def (J n : ℕ) (x : Curve) (X : ℕ → Curve) :
    empAchDepth J n x X =
      ProbabilityTheory.empiricalUStat J (achKernel J x) (fun i : Fin n ↦ X i) :=
  rfl

/-- Empirical average ACH depth `\bar{D}_{J, n}(x) = J⁻¹ * ∑ j ∈ {1, ..., J}, D_{j, n}(x)`
(`Robust_FSD_arxiv.tex:213-215`). -/
@[expose]
noncomputable def avgEmpAchDepth (J n : ℕ) (x : Curve) (X : ℕ → Curve) : ℝ :=
  (J : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 J, empAchDepth j n x X

/-- Definitional unfolding of `avgEmpAchDepth`. -/
theorem avgEmpAchDepth_def (J n : ℕ) (x : Curve) (X : ℕ → Curve) :
    avgEmpAchDepth J n x X = (J : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 J, empAchDepth j n x X :=
  rfl

/-! ### Discrete Sampling Grids and Piecewise-Linear Curve Reconstruction -/

/-- A finite strictly increasing sampling grid `0 = t₀ < t₁ < ... < t_steps = 1` on `[0, 1]` with
at least one subinterval (`1 ≤ steps`). -/
structure TimeGrid where
  /-- Number of subintervals (`steps + 1` time points). -/
  steps : ℕ
  /-- At least one subinterval (`steps + 1 ≥ 2` time points). -/
  hsteps : 1 ≤ steps
  /-- Sampling instants `t₀, ..., t_steps`. -/
  pts : Fin (steps + 1) → ℝ
  /-- Strict monotonicity `t₀ < t₁ < ... < t_steps`. -/
  strictMono : StrictMono pts
  /-- Left endpoint equals `0`. -/
  left_eq : pts 0 = 0
  /-- Right endpoint equals `1`. -/
  right_eq : pts ⟨steps, Nat.lt_succ_self steps⟩ = 1

/-- Mesh size `\max_{0 ≤ k < steps} (t_{k+1} - t_k)` of a sampling grid `g : TimeGrid`. -/
@[expose]
def TimeGrid.mesh (g : TimeGrid) : ℝ :=
  Finset.univ.sup' ⟨⟨0, g.hsteps⟩, Finset.mem_univ _⟩
    (fun k : Fin g.steps ↦ g.pts k.succ - g.pts k.castSucc)

/-- Definitional unfolding of `TimeGrid.mesh`. -/
theorem TimeGrid.mesh_def (g : TimeGrid) :
    g.mesh = Finset.univ.sup' ⟨⟨0, g.hsteps⟩, Finset.mem_univ _⟩
      (fun k : Fin g.steps ↦ g.pts k.succ - g.pts k.castSucc) :=
  rfl

theorem TimeGrid.sub_le_mesh (g : TimeGrid) (k : Fin g.steps) :
    g.pts k.succ - g.pts k.castSucc ≤ g.mesh :=
  Finset.le_sup' (fun j : Fin g.steps ↦ g.pts j.succ - g.pts j.castSucc) (Finset.mem_univ k)

theorem TimeGrid.mesh_pos (g : TimeGrid) : 0 < g.mesh := by
  let k₀ : Fin g.steps := ⟨0, g.hsteps⟩
  have hlt : g.pts k₀.castSucc < g.pts k₀.succ :=
    g.strictMono (Fin.castSucc_lt_succ)
  exact (sub_pos.mpr hlt).trans_le (g.sub_le_mesh k₀)

theorem TimeGrid.pts_mem_Icc (g : TimeGrid) (k : Fin (g.steps + 1)) :
    g.pts k ∈ Set.Icc (0 : ℝ) 1 := by
  rw [← g.left_eq, ← g.right_eq]
  refine ⟨g.strictMono.monotone (Fin.zero_le k), g.strictMono.monotone ?_⟩
  exact Fin.le_last k

/-- Piecewise-linear hat basis function `\Lambda_{g, k} : ℝ → ℝ` associated with node
`k : Fin (g.steps + 1)` of `g : TimeGrid`. -/
@[expose]
noncomputable def TimeGrid.hatBasis (g : TimeGrid) (k : Fin (g.steps + 1)) (t : ℝ) : ℝ :=
  if hk0 : k.1 = 0 then
    max 0 ((g.pts ⟨1, Nat.succ_le_succ g.hsteps⟩ - t) /
      (g.pts ⟨1, Nat.succ_le_succ g.hsteps⟩ - g.pts 0))
  else if hklast : k.1 = g.steps then
    max 0 ((t - g.pts ⟨g.steps - 1, Nat.lt_succ_of_le (Nat.sub_le g.steps 1)⟩) /
      (g.pts ⟨g.steps, Nat.lt_succ_self g.steps⟩ -
        g.pts ⟨g.steps - 1, Nat.lt_succ_of_le (Nat.sub_le g.steps 1)⟩))
  else
    max 0 (min
      ((t - g.pts ⟨k.1 - 1, by omega⟩) /
        (g.pts k - g.pts ⟨k.1 - 1, by omega⟩))
      ((g.pts ⟨k.1 + 1, by omega⟩ - t) /
        (g.pts ⟨k.1 + 1, by omega⟩ - g.pts k)))

/-- Definitional unfolding of `TimeGrid.hatBasis`. -/
theorem TimeGrid.hatBasis_def (g : TimeGrid) (k : Fin (g.steps + 1)) (t : ℝ) :
    g.hatBasis k t =
      if hk0 : k.1 = 0 then
        max 0 ((g.pts ⟨1, Nat.succ_le_succ g.hsteps⟩ - t) /
          (g.pts ⟨1, Nat.succ_le_succ g.hsteps⟩ - g.pts 0))
      else if hklast : k.1 = g.steps then
        max 0 ((t - g.pts ⟨g.steps - 1, Nat.lt_succ_of_le (Nat.sub_le g.steps 1)⟩) /
          (g.pts ⟨g.steps, Nat.lt_succ_self g.steps⟩ -
            g.pts ⟨g.steps - 1, Nat.lt_succ_of_le (Nat.sub_le g.steps 1)⟩))
      else
        max 0 (min
          ((t - g.pts ⟨k.1 - 1, by omega⟩) /
            (g.pts k - g.pts ⟨k.1 - 1, by omega⟩))
          ((g.pts ⟨k.1 + 1, by omega⟩ - t) /
            (g.pts ⟨k.1 + 1, by omega⟩ - g.pts k))) :=
  rfl

theorem TimeGrid.continuous_hatBasis (g : TimeGrid) (k : Fin (g.steps + 1)) :
    Continuous (g.hatBasis k) := by
  rw [show g.hatBasis k = fun t ↦ g.hatBasis k t from rfl]
  simp only [TimeGrid.hatBasis]
  split_ifs
  · fun_prop
  · fun_prop
  · refine continuous_const.max (Continuous.min ?_ ?_) <;> fun_prop

theorem TimeGrid.hatBasis_nonneg (g : TimeGrid) (k : Fin (g.steps + 1)) (t : ℝ) :
    0 ≤ g.hatBasis k t := by
  rw [g.hatBasis_def k t]
  split_ifs <;> exact le_max_left 0 _

/-- Piecewise-linear curve reconstruction `X'` obtained by linearly interpolating the sampled values
`(x(t₀), ..., x(t_steps))` across `g : TimeGrid`. -/
@[expose]
noncomputable def piecewiseLinearInterp (g : TimeGrid) (x : Curve) : Curve where
  toFun t := ∑ k : Fin (g.steps + 1), x ⟨g.pts k, g.pts_mem_Icc k⟩ * g.hatBasis k (t : ℝ)
  continuous_toFun := by
    have hfun : (fun t : Set.Icc (0 : ℝ) 1 ↦
        ∑ k : Fin (g.steps + 1), x ⟨g.pts k, g.pts_mem_Icc k⟩ * g.hatBasis k (t : ℝ)) =
        ∑ k : Fin (g.steps + 1),
          (fun t : Set.Icc (0 : ℝ) 1 ↦
            x ⟨g.pts k, g.pts_mem_Icc k⟩ * g.hatBasis k (t : ℝ)) := by
      ext t
      simp
    rw [hfun]
    refine Finset.sum_induction _ (fun (h : Set.Icc (0 : ℝ) 1 → ℝ) ↦ Continuous h)
      (fun _ _ ha hb ↦ ha.add hb) continuous_const fun k _ ↦ ?_
    exact continuous_const.mul ((g.continuous_hatBasis k).comp continuous_subtype_val)

/-- Definitional unfolding of `piecewiseLinearInterp`. -/
theorem piecewiseLinearInterp_apply (g : TimeGrid) (x : Curve) (t : Set.Icc (0 : ℝ) 1) :
    piecewiseLinearInterp g x t =
      ∑ k : Fin (g.steps + 1), x ⟨g.pts k, g.pts_mem_Icc k⟩ * g.hatBasis k (t : ℝ) :=
  rfl

/-- Empirical degree-`J` ACH depth `D'_{J, n}(x)` computed from piecewise-linear reconstructions
`X'_i = piecewiseLinearInterp (g i) (X i)` on sampling grids `g i`. -/
@[expose]
noncomputable def sampledAchDepth (J n : ℕ) (x : Curve) (g : ℕ → TimeGrid) (X : ℕ → Curve) : ℝ :=
  empAchDepth J n x (fun i ↦ piecewiseLinearInterp (g i) (X i))

/-- Definitional unfolding of `sampledAchDepth`. -/
theorem sampledAchDepth_def (J n : ℕ) (x : Curve) (g : ℕ → TimeGrid) (X : ℕ → Curve) :
    sampledAchDepth J n x g X =
      empAchDepth J n x (fun i ↦ piecewiseLinearInterp (g i) (X i)) :=
  rfl

/-- Empirical average ACH depth `\bar{D}'_{J, n}(x)` computed from piecewise-linear
reconstructions on sampling grids `g i`. -/
@[expose]
noncomputable def avgSampledAchDepth (J n : ℕ) (x : Curve) (g : ℕ → TimeGrid)
    (X : ℕ → Curve) : ℝ :=
  avgEmpAchDepth J n x (fun i ↦ piecewiseLinearInterp (g i) (X i))

/-- Definitional unfolding of `avgSampledAchDepth`. -/
theorem avgSampledAchDepth_def (J n : ℕ) (x : Curve) (g : ℕ → TimeGrid) (X : ℕ → Curve) :
    avgSampledAchDepth J n x g X =
      avgEmpAchDepth J n x (fun i ↦ piecewiseLinearInterp (g i) (X i)) :=
  rfl

/-! ### Functional Statistical Depth Axioms (Section 2.2) -/

/-- Non-degeneracy: for every non-atomic probability measure `P` on `Curve`,
`\inf_x D(x, P) < \sup_x D(x, P)`. -/
@[expose]
def IsNonDegenerateDepth (D : Curve → ProbabilityMeasure Curve → ℝ) : Prop :=
  ∀ P : ProbabilityMeasure Curve, NullSingletonClass (P : Measure Curve) →
    sInf (Set.range fun x : Curve ↦ D x P) < sSup (Set.range fun x : Curve ↦ D x P)

/-- Definitional unfolding of `IsNonDegenerateDepth`. -/
theorem isNonDegenerateDepth_def (D : Curve → ProbabilityMeasure Curve → ℝ) :
    IsNonDegenerateDepth D =
      (∀ P : ProbabilityMeasure Curve, NullSingletonClass (P : Measure Curve) →
        sInf (Set.range fun x : Curve ↦ D x P) < sSup (Set.range fun x : Curve ↦ D x P)) :=
  rfl

/-- Scalar affine transformation `x ↦ a • x + const b` on `Curve`. -/
@[expose]
def affineCurve (a b : ℝ) (x : Curve) : Curve where
  toFun t := a * x t + b
  continuous_toFun := (continuous_const.mul x.continuous).add continuous_const

@[simp]
theorem affineCurve_apply (a b : ℝ) (x : Curve) (t : Set.Icc (0 : ℝ) 1) :
    affineCurve a b x t = a * x t + b :=
  rfl

theorem continuous_affineCurve (a b : ℝ) : Continuous (affineCurve a b) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  by_cases ha : a = 0
  · refine ⟨1, zero_lt_one, fun {x} _ ↦ ?_⟩
    rw [ContinuousMap.dist_lt_iff hε]
    intro t
    simp [affineCurve_apply, ha, hε]
  · have ha_pos : 0 < |a| := abs_pos.mpr ha
    refine ⟨ε / |a|, div_pos hε ha_pos, fun {x} hx ↦ ?_⟩
    rw [ContinuousMap.dist_lt_iff hε]
    intro t
    rw [ContinuousMap.dist_lt_iff (div_pos hε ha_pos)] at hx
    have hxt := hx t
    rw [Real.dist_eq] at hxt ⊢
    calc |(a * x t + b) - (a * x₀ t + b)|
        = |a| * |x t - x₀ t| := by rw [show (a * x t + b) - (a * x₀ t + b) = a * (x t - x₀ t) by
            ring, abs_mul]
      _ < |a| * (ε / |a|) := mul_lt_mul_of_pos_left hxt ha_pos
      _ = ε := mul_div_cancel₀ ε ha_pos.ne'

/-- Pushforward of a `ProbabilityMeasure Curve` along a continuous map `f : Curve → Curve`. -/
@[expose]
noncomputable def pushforwardProb (f : Curve → Curve) (hf : Continuous f)
    (P : ProbabilityMeasure Curve) : ProbabilityMeasure Curve :=
  ⟨(P : Measure Curve).map f,
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance⟩

@[simp]
theorem coe_pushforwardProb (f : Curve → Curve) (hf : Continuous f)
    (P : ProbabilityMeasure Curve) :
    ((pushforwardProb f hf P : ProbabilityMeasure Curve) : Measure Curve) =
      (P : Measure Curve).map f :=
  rfl

/-- Scalar affine invariance: `D(x, P) = D(a x + b, P_{a X + b})` for all `a ≠ 0` and `b : ℝ`. -/
@[expose]
def IsScalarAffineInvariantDepth (D : Curve → ProbabilityMeasure Curve → ℝ) : Prop :=
  ∀ (x : Curve) (P : ProbabilityMeasure Curve) (a b : ℝ), a ≠ 0 →
    D x P = D (affineCurve a b x) (pushforwardProb (affineCurve a b) (continuous_affineCurve a b) P)

/-- Definitional unfolding of `IsScalarAffineInvariantDepth`. -/
theorem isScalarAffineInvariantDepth_def (D : Curve → ProbabilityMeasure Curve → ℝ) :
    IsScalarAffineInvariantDepth D =
      (∀ (x : Curve) (P : ProbabilityMeasure Curve) (a b : ℝ), a ≠ 0 →
        D x P = D (affineCurve a b x)
          (pushforwardProb (affineCurve a b) (continuous_affineCurve a b) P)) :=
  rfl

/-- Central reflection `x ↦ 2 • θ - x` around `θ : Curve`. -/
@[expose]
def centralReflect (θ x : Curve) : Curve :=
  affineCurve (-1) 0 (x - θ) + θ

@[simp]
theorem centralReflect_apply (θ x : Curve) (t : Set.Icc (0 : ℝ) 1) :
    centralReflect θ x t = 2 * θ t - x t := by
  simp only [centralReflect, ContinuousMap.add_apply, affineCurve_apply, ContinuousMap.sub_apply]
  ring

theorem continuous_centralReflect (θ : Curve) : Continuous (centralReflect θ) :=
  ((continuous_affineCurve (-1) 0).comp (continuous_id.sub continuous_const)).add continuous_const

/-- Central (point) symmetry of `P : ProbabilityMeasure Curve` around `θ : Curve`:
`2 • θ - X` has the same distribution as `X`. -/
@[expose]
def IsPointSymmetricAround (P : ProbabilityMeasure Curve) (θ : Curve) : Prop :=
  pushforwardProb (centralReflect θ) (continuous_centralReflect θ) P = P

/-- Definitional unfolding of `IsPointSymmetricAround`. -/
theorem isPointSymmetricAround_def (P : ProbabilityMeasure Curve) (θ : Curve) :
    IsPointSymmetricAround P θ =
      (pushforwardProb (centralReflect θ) (continuous_centralReflect θ) P = P) :=
  rfl

/-- Maximality at the center: for every non-atomic point-symmetric distribution `P` with center
`θ`, `D(θ, P) = \sup_x D(x, P)`. -/
@[expose]
def IsMaximalAtCenterDepth (D : Curve → ProbabilityMeasure Curve → ℝ) : Prop :=
  ∀ (P : ProbabilityMeasure Curve) (θ : Curve),
    NullSingletonClass (P : Measure Curve) → IsPointSymmetricAround P θ →
    D θ P = sSup (Set.range fun x : Curve ↦ D x P)

/-- Definitional unfolding of `IsMaximalAtCenterDepth`. -/
theorem isMaximalAtCenterDepth_def (D : Curve → ProbabilityMeasure Curve → ℝ) :
    IsMaximalAtCenterDepth D =
      (∀ (P : ProbabilityMeasure Curve) (θ : Curve),
        NullSingletonClass (P : Measure Curve) → IsPointSymmetricAround P θ →
        D θ P = sSup (Set.range fun x : Curve ↦ D x P)) :=
  rfl

/-- Vanishing at infinity: for every non-atomic `P`, `D(z, P) → \inf_x D(x, P)` as `‖z‖ → ∞`. -/
@[expose]
def VanishesAtInfinityDepth (D : Curve → ProbabilityMeasure Curve → ℝ) : Prop :=
  ∀ P : ProbabilityMeasure Curve, NullSingletonClass (P : Measure Curve) →
    Tendsto (fun z : Curve ↦ D z P) (Filter.comap norm atTop)
      (𝓝 (sInf (Set.range fun x : Curve ↦ D x P)))

/-- Definitional unfolding of `VanishesAtInfinityDepth`. -/
theorem vanishesAtInfinityDepth_def (D : Curve → ProbabilityMeasure Curve → ℝ) :
    VanishesAtInfinityDepth D =
      (∀ P : ProbabilityMeasure Curve, NullSingletonClass (P : Measure Curve) →
        Tendsto (fun z : Curve ↦ D z P) (Filter.comap norm atTop)
          (𝓝 (sInf (Set.range fun x : Curve ↦ D x P)))) :=
  rfl

/-- Decreasing with respect to the deepest point: if `z` maximizes `D(·, P)`, then
`D(x, P) < D(y, P) < D(z, P)` whenever `min(d(y, z), d(y, x)) > 0` and
`max(d(y, z), d(y, x)) < d(x, z)`. -/
@[expose]
def IsDecreasingFromDeepestDepth (D : Curve → ProbabilityMeasure Curve → ℝ) : Prop :=
  ∀ (P : ProbabilityMeasure Curve) (z x y : Curve),
    D z P = sSup (Set.range fun w : Curve ↦ D w P) →
    0 < min (dist y z) (dist y x) →
    max (dist y z) (dist y x) < dist x z →
    D x P < D y P ∧ D y P < D z P

/-- Definitional unfolding of `IsDecreasingFromDeepestDepth`. -/
theorem isDecreasingFromDeepestDepth_def (D : Curve → ProbabilityMeasure Curve → ℝ) :
    IsDecreasingFromDeepestDepth D =
      (∀ (P : ProbabilityMeasure Curve) (z x y : Curve),
        D z P = sSup (Set.range fun w : Curve ↦ D w P) →
        0 < min (dist y z) (dist y x) →
        max (dist y z) (dist y x) < dist x z →
        D x P < D y P ∧ D y P < D z P) :=
  rfl

/-- Continuity in `x`: for every non-atomic `P`, `x ↦ D(x, P)` is continuous wrt `‖·‖_∞`. -/
@[expose]
def IsContinuousInCurveDepth (D : Curve → ProbabilityMeasure Curve → ℝ) : Prop :=
  ∀ P : ProbabilityMeasure Curve, NullSingletonClass (P : Measure Curve) →
    Continuous (fun x : Curve ↦ D x P)

/-- Definitional unfolding of `IsContinuousInCurveDepth`. -/
theorem isContinuousInCurveDepth_def (D : Curve → ProbabilityMeasure Curve → ℝ) :
    IsContinuousInCurveDepth D =
      (∀ P : ProbabilityMeasure Curve, NullSingletonClass (P : Measure Curve) →
        Continuous (fun x : Curve ↦ D x P)) :=
  rfl

/-- Continuity in `P` at a distribution `P₀` with respect to the Lévy-Prokhorov distance. -/
@[expose]
def IsContinuousAtMeasureDepth (D : Curve → ProbabilityMeasure Curve → ℝ)
    (P₀ : ProbabilityMeasure Curve) : Prop :=
  ∀ x : Curve, ContinuousAt
    (fun Q : LevyProkhorov (ProbabilityMeasure Curve) ↦ D x Q.toMeasure)
    (LevyProkhorov.ofMeasure P₀)

/-- Definitional unfolding of `IsContinuousAtMeasureDepth`. -/
theorem isContinuousAtMeasureDepth_def (D : Curve → ProbabilityMeasure Curve → ℝ)
    (P₀ : ProbabilityMeasure Curve) :
    IsContinuousAtMeasureDepth D P₀ =
      (∀ x : Curve, ContinuousAt
        (fun Q : LevyProkhorov (ProbabilityMeasure Curve) ↦ D x Q.toMeasure)
        (LevyProkhorov.ofMeasure P₀)) :=
  rfl

/-- Uniform continuity in `P` with respect to the Lévy-Prokhorov distance across a class `S` of
probability measures. -/
@[expose]
def IsUniformlyContinuousOnMeasuresDepth (D : Curve → ProbabilityMeasure Curve → ℝ)
    (S : Set (ProbabilityMeasure Curve)) : Prop :=
  ∀ x : Curve, ∀ ε > 0, ∃ δ > 0, ∀ P ∈ S, ∀ Q ∈ S,
    levyProkhorovDist (P : Measure Curve) (Q : Measure Curve) < δ → |D x P - D x Q| < ε

/-- Definitional unfolding of `IsUniformlyContinuousOnMeasuresDepth`. -/
theorem isUniformlyContinuousOnMeasuresDepth_def (D : Curve → ProbabilityMeasure Curve → ℝ)
    (S : Set (ProbabilityMeasure Curve)) :
    IsUniformlyContinuousOnMeasuresDepth D S =
      (∀ x : Curve, ∀ ε > 0, ∃ δ > 0, ∀ P ∈ S, ∀ Q ∈ S,
        levyProkhorovDist (P : Measure Curve) (Q : Measure Curve) < δ → |D x P - D x Q| < ε) :=
  rfl

end Papers.arxiv_1910_04085

end
