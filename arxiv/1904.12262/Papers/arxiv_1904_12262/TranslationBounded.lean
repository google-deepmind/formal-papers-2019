module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Lev, Máté Matolcsi, "The Fuglede
   conjecture for convex domains is true in all dimensions", arXiv:1904.12262 (v4),
   https://arxiv.org/abs/1904.12262, DOI: https://doi.org/10.4310/acta.2022.v228.n2.a3. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeipSamplingInterpolation.BeurlingDensity.UniformlyDiscrete
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.MeasureTheory.Group.IntegralConvolution

import PaperLib.MeasureTheory.Integral.PeriodicCube
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Analysis.PSeries
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Preliminaries: Difference Sets, Translation-Bounded Measures, and Discrete Packing

Formalization of Sections 2.1, 2.2 (translation-bounded measures), and 2.3 (uniformly discrete and
relatively dense sets) of Nir Lev and Máté Matolcsi, *The Fuglede conjecture for convex domains is
true in all dimensions* (`arXiv:1904.12262v4`):
- Measure-theoretic difference set $\Delta(A)$ (`posDiffSet`, symmetry, openness, $A - A$ identity).
- Counting measure $\delta_\Lambda$ (`countingOn`), translation-bounded and uniformly
  translation-bounded measures (`IsTranslationBounded`, `IsUniformlyTranslationBounded`), temperate
  growth (`HasTemperateGrowth`), Schwartz pairing bounds, and finite-measure convolution closure.
- Uniformly discrete and relatively dense sets (`IsBallRelativelyDense`) with packing bounds and
  boundary-pair asymptotics (`tendsto_boundaryPair_div_ncard_zero`).

## Main declarations

- `Papers.arxiv_1904_12262.posDiffSet`, `Papers.arxiv_1904_12262.isOpen_posDiffSet`,
  `Papers.arxiv_1904_12262.posDiffSet_eq_sub_of_isOpen`
- `Papers.arxiv_1904_12262.countingOn`, `Papers.arxiv_1904_12262.IsTranslationBounded`,
  `Papers.arxiv_1904_12262.IsUniformlyTranslationBounded`,
  `Papers.arxiv_1904_12262.IsTranslationBounded.hasTemperateGrowth`
- `Papers.arxiv_1904_12262.IsBallRelativelyDense`,
  `Papers.arxiv_1904_12262.tendsto_boundaryPair_div_ncard_zero`

## Source correspondence
Compiled `main.tex` (`arXiv:1904.12262v4`): Section 2.1 (lines
538–550), Section 2.2 (lines 559–618), Section 2.3 (lines 679–689), and Section 3.1 (lines
941–954).
-/

public section

noncomputable section

namespace Papers.arxiv_1904_12262

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Pointwise RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Measure-theoretic difference set $\Delta(A)$ -/
section PosDiffSet
variable {d : ℕ}

/-- The measure-theoretic difference set $\Delta(A) = \{x \in \mathbb{R}^d :
m(A \cap (A + x)) > 0\}$. -/
@[expose] def posDiffSet (A : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | (0 : ℝ≥0∞) < volume (A ∩ (x +ᵥ A))}
/-- Definitional unfolding of `posDiffSet`. -/
theorem posDiffSet_def (A : Set (EuclideanSpace ℝ (Fin d))) :
    posDiffSet A = {x | (0 : ℝ≥0∞) < volume (A ∩ (x +ᵥ A))} := rfl
/-- Membership characterization of `posDiffSet`. -/
@[simp, grind =]
theorem mem_posDiffSet_iff {A : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ posDiffSet A ↔ (0 : ℝ≥0∞) < volume (A ∩ (x +ᵥ A)) := Iff.rfl
/-- If `0 < volume A`, then `0 ∈ posDiffSet A`. -/
theorem zero_mem_posDiffSet {A : Set (EuclideanSpace ℝ (Fin d))} (hA : 0 < volume A) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ posDiffSet A := by simpa [posDiffSet_def] using hA
/-- Symmetry of the measure-theoretic difference set: `-posDiffSet A = posDiffSet A`. -/
theorem neg_posDiffSet (A : Set (EuclideanSpace ℝ (Fin d))) : -posDiffSet A = posDiffSet A := by
  ext x; simp only [Set.mem_neg, mem_posDiffSet_iff]
  have htr : (-x) +ᵥ (A ∩ (x +ᵥ A)) = ((-x) +ᵥ A) ∩ A := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by simpa [add_comm, add_assoc] using h1,
        by simpa [neg_add_cancel_left] using h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by simpa [add_comm] using h1, by simpa [neg_add_cancel_left] using h2⟩⟩
  rw [Set.inter_comm, ← htr, measure_vadd]
/-- The measure-theoretic difference set is contained in the algebraic difference set `A - A`. -/
theorem posDiffSet_subset_sub (A : Set (EuclideanSpace ℝ (Fin d))) : posDiffSet A ⊆ A - A := by
  intro x hx
  have hne : (A ∩ (x +ᵥ A)).Nonempty := by
    by_contra hemp
    rw [mem_posDiffSet_iff, Set.not_nonempty_iff_eq_empty.mp hemp, measure_empty] at hx
    exact lt_irrefl _ hx
  obtain ⟨y, hyA, z, hzA, hyz⟩ := hne
  exact Set.mem_sub.mpr ⟨y, hyA, z, hzA,
    by change x + z = y at hyz; rw [← hyz, add_sub_cancel_right]⟩
/-- If `A` is bounded, then `posDiffSet A` is bounded. -/
theorem isBounded_posDiffSet {A : Set (EuclideanSpace ℝ (Fin d))} (hA : Bornology.IsBounded A) :
    Bornology.IsBounded (posDiffSet A) := (hA.sub hA).subset (posDiffSet_subset_sub A)
/-- For measurable `A` of finite volume and measurable `B`, `x ↦ volume.real ((x +ᵥ A) ∩ B)` is
continuous. -/
theorem continuous_volumeReal_vadd_inter {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) (hA_fin : volume A < ⊤) (hB : MeasurableSet B) :
    Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ volume.real ((x +ᵥ A) ∩ B) := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := A.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ)
  have hf_int : Integrable f volume := (integrableOn_const hA_fin.ne).integrable_indicator hA
  have hrep (x : EuclideanSpace ℝ (Fin d)) :
      volume.real ((x +ᵥ A) ∩ B) = ∫ z, B.indicator (fun y ↦ f (y - x)) z := by
    have hind : B.indicator (fun y ↦ f (y - x)) =
        ((x +ᵥ A) ∩ B).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) := by
      ext z; have hmem : z ∈ x +ᵥ A ↔ z - x ∈ A := by
        simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
      by_cases hzB : z ∈ B <;> by_cases hzA : z - x ∈ A <;> simp [f, hmem, hzB, hzA]
    rw [hind, integral_indicator_one ((hA.const_vadd x).inter hB)]
  rw [continuous_iff_continuousAt]; intro x₀; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
    (hf_int.continuous_integral_norm_translate_sub x₀).continuousAt ε hε
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  have hsmall : ∫ z, ‖f (z - x) - f (z - x₀)‖ < ε := by
    have h0 := hball hx
    simp only [sub_self, norm_zero, integral_zero, Real.dist_eq, sub_zero] at h0
    rwa [abs_of_nonneg (integral_nonneg fun z ↦ norm_nonneg _)] at h0
  have hx1 := (hf_int.comp_sub_right x).indicator hB
  have hx0 := (hf_int.comp_sub_right x₀).indicator hB
  rw [Real.dist_eq, hrep x, hrep x₀, ← integral_sub hx1 hx0, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans_lt ((integral_mono (hx1.sub hx0).norm
    ((hf_int.comp_sub_right x).sub (hf_int.comp_sub_right x₀)).norm fun z ↦ ?_).trans_lt hsmall)
  by_cases hzB : z ∈ B <;> simp [hzB]
/-- For a measurable set `A` of finite volume, `posDiffSet A` is open. -/
theorem isOpen_posDiffSet {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) (hA_fin : volume A < ⊤) : IsOpen (posDiffSet A) := by
  have heq : posDiffSet A = (fun x ↦ volume.real (A ∩ (x +ᵥ A))) ⁻¹' Set.Ioi 0 := by
    ext x; simp only [mem_posDiffSet_iff, Set.mem_preimage, Set.mem_Ioi, measureReal_def]
    have hfin : volume (A ∩ (x +ᵥ A)) ≠ ⊤ :=
      ((measure_mono Set.inter_subset_left).trans_lt hA_fin).ne
    exact ⟨fun h ↦ ENNReal.toReal_pos h.ne' hfin, fun h ↦ (ENNReal.toReal_pos_iff.mp h).1⟩
  rw [heq]; exact isOpen_Ioi.preimage (by
    simpa only [Set.inter_comm] using continuous_volumeReal_vadd_inter hA hA_fin hA)
/-- For an open set `A`, `posDiffSet A = A - A`. -/
theorem posDiffSet_eq_sub_of_isOpen {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsOpen A) :
    posDiffSet A = A - A := by
  refine Set.Subset.antisymm (posDiffSet_subset_sub A) fun x hx ↦ ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_sub.mp hx
  exact (hA.inter (hA.vadd _)).measure_pos volume ⟨a, ha, b, hb, by change (a - b) + b = a; abel⟩

end PosDiffSet

/-! ### 2. Counting measure on a subset -/
section CountingOn
variable {α : Type*} [MeasurableSpace α]

/-- Counting measure restricted to a subset `Λ : Set α`, representing
$\sum_{\lambda \in \Lambda} \delta_\lambda$. -/
@[expose] def countingOn (Λ : Set α) : Measure α := Measure.count.restrict Λ
/-- Definitional expansion of `countingOn`. -/
theorem countingOn_def (Λ : Set α) : countingOn Λ = Measure.count.restrict Λ := rfl
/-- The counting measure on the empty set is the zero measure. -/
@[simp, grind =] theorem countingOn_empty : countingOn (∅ : Set α) = 0 := by simp [countingOn_def]
/-- The counting measure on a singleton `{x}` is `Measure.dirac x`. -/
@[simp, grind =] theorem countingOn_singleton [MeasurableSingletonClass α] (x : α) :
    countingOn ({x} : Set α) = Measure.dirac x := by simp [countingOn_def]
/-- Evaluation of `countingOn Λ` on a measurable set `s`. -/
theorem countingOn_apply {Λ s : Set α} (hs : MeasurableSet s) :
    countingOn Λ s = Measure.count (s ∩ Λ) := by rw [countingOn_def, Measure.restrict_apply hs]
/-- Evaluation of `countingOn Λ` on a measurable set `s` when `s ∩ Λ` is finite. -/
theorem countingOn_apply_finite [MeasurableSingletonClass α] {Λ s : Set α}
    (hfin : (s ∩ Λ).Finite) (hs : MeasurableSet s) :
    countingOn Λ s = (hfin.toFinset.card : ℝ≥0∞) := by
  rw [countingOn_apply hs, Measure.count_apply_finite _ hfin]
/-- Counting measure on a union of disjoint measurable sets splits additively. -/
theorem countingOn_union_disjoint {Λ₁ Λ₂ : Set α} (hdisj : Disjoint Λ₁ Λ₂)
    (h₂ : MeasurableSet Λ₂) : countingOn (Λ₁ ∪ Λ₂) = countingOn Λ₁ + countingOn Λ₂ := by
  rw [countingOn_def, countingOn_def, countingOn_def, Measure.restrict_union hdisj h₂]
/-- Counting measure on a finite set `F : Finset α` equals `∑ x ∈ F, Measure.dirac x`. -/
theorem countingOn_finset [MeasurableSingletonClass α] (F : Finset α) :
    countingOn (F : Set α) = ∑ x ∈ F, Measure.dirac x := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih =>
    rw [Finset.coe_insert, Set.insert_eq,
      countingOn_union_disjoint (Set.disjoint_singleton_left.mpr ha) F.measurableSet,
      countingOn_singleton, Finset.sum_insert ha, ih]
/-- Counting measure on a countable set `Λ` equals `Measure.sum (fun l : Λ ↦ Measure.dirac l.1)`. -/
theorem countingOn_eq_sum [MeasurableSingletonClass α] {Λ : Set α} (hΛ : Λ.Countable) :
    let : Countable Λ := hΛ.to_subtype
    countingOn Λ = Measure.sum fun l : Λ ↦ Measure.dirac l.1 := by
  classical
  let : Countable Λ := hΛ.to_subtype; ext s hs
  rw [countingOn_apply hs, Measure.sum_apply _ hs, Measure.count_apply (hs.inter hΛ.measurableSet),
    show s ∩ Λ = Subtype.val '' {l : Λ | l.1 ∈ s} by
      ext x; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨x, h2⟩, h1, rfl⟩, fun ⟨⟨y, hy⟩, h1, h2⟩ ↦ h2 ▸ ⟨h1, hy⟩⟩,
    Subtype.val_injective.encard_image,
    show (∑' l : Λ, Measure.dirac l.1 s) = ∑' l : Λ, {l : Λ | l.1 ∈ s}.indicator (fun _ ↦ 1) l from
      tsum_congr fun l ↦ by by_cases h : l.1 ∈ s <;> simp [Measure.dirac_apply' _ hs, h],
    ← tsum_subtype {l : Λ | l.1 ∈ s} (fun _ ↦ (1 : ℝ≥0∞))]
  by_cases hfin : ({l : Λ | l.1 ∈ s}).Finite
  · let _ : Fintype {l : Λ // l.1 ∈ s} := hfin.fintype
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      hfin.encard_eq_coe_toFinset_card, ENat.toENNReal_coe, ← Set.Finite.card_toFinset hfin]
  · have : Infinite {l : Λ // l.1 ∈ s} := Set.infinite_coe_iff.mpr hfin
    rw [Set.Infinite.encard_eq hfin, ENat.toENNReal_top,
      ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
/-- Counting measure on a countable set `Λ` is `SFinite`. -/
theorem sfinite_countingOn_of_countable [MeasurableSingletonClass α] {Λ : Set α}
    (hΛ : Λ.Countable) : SFinite (countingOn Λ) := by
  let : Countable Λ := hΛ.to_subtype; rw [countingOn_eq_sum hΛ]; infer_instance
/-- Lebesgue integral against `countingOn Λ` for a countable set `Λ`. -/
theorem lintegral_countingOn [MeasurableSingletonClass α] {Λ : Set α} (hΛ : Λ.Countable)
    (f : α → ℝ≥0∞) : ∫⁻ x, f x ∂countingOn Λ = ∑' l : Λ, f l.1 := by
  rw [countingOn_def, lintegral_countable f hΛ]; exact tsum_congr fun _ ↦ by simp
/-- Bochner integral against `countingOn Λ` for a countable set `Λ` and integrable `f`. -/
theorem integral_countingOn [MeasurableSingletonClass α] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {Λ : Set α} (hΛ : Λ.Countable) {f : α → E}
    (hf : Integrable f (countingOn Λ)) : ∫ x, f x ∂countingOn Λ = ∑' l : Λ, f l.1 := by
  rw [countingOn_def] at hf ⊢; rw [setIntegral_countable f hΛ hf]; exact tsum_congr fun _ ↦ by simp
/-- Integrability against `countingOn Λ` for countable `Λ` equals norm summability on `Λ`. -/
theorem integrable_countingOn_iff [MeasurableSingletonClass α] {E : Type*} [NormedAddCommGroup E]
    {Λ : Set α} (hΛ : Λ.Countable) {f : α → E} :
    Integrable f (countingOn Λ) ↔ Summable fun l : Λ ↦ ‖f l.1‖ := by
  let : Countable Λ := hΛ.to_subtype
  have hmeas : AEStronglyMeasurable f (countingOn Λ) := by
    rw [countingOn_eq_sum hΛ]
    refine aestronglyMeasurable_sum_measure_iff.mpr fun l ↦
      (aestronglyMeasurable_const (b := f l.1)).congr (ae_iff.mpr ?_)
    exact measure_mono_null (fun x (hx : f l.1 ≠ f x) ↦ by
      simpa using mt (congrArg f) hx.symm) (by simp : Measure.dirac l.1 ({l.1} : Set α)ᶜ = 0)
  refine ⟨fun hf ↦ ?_, fun hsum ↦ ⟨hmeas, ?_⟩⟩
  · have hlt : (∑' l : Λ, ‖f l.1‖ₑ) < ⊤ := by
      have := hf.2; rwa [HasFiniteIntegral, lintegral_countingOn hΛ] at this
    exact NNReal.summable_coe.mpr
      (ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa [eNorm_eq_nnNorm] using hlt.ne))
  · rw [HasFiniteIntegral, lintegral_countingOn hΛ]
    simpa [eNorm_eq_nnNorm] using
      (ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp hsum)).lt_top
/-- Translating `countingOn Λ` by a constant pushes forward to `countingOn ((· + a) '' Λ)`. -/
theorem map_add_const_countingOn {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableSingletonClass G] [MeasurableAdd G] (Λ : Set G) (a : G) :
    (countingOn Λ).map (· + a) = countingOn ((· + a) '' Λ) := by
  ext s hs
  rw [Measure.map_apply (measurable_add_const a) hs,
    countingOn_apply (hs.preimage (measurable_add_const a)), countingOn_apply hs,
    show s ∩ ((· + a) '' Λ) = (· + a) '' (((· + a) ⁻¹' s) ∩ Λ) by
      ext x; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun ⟨h1, y, h2, hy⟩ ↦ ⟨y, ⟨hy.symm ▸ h1, h2⟩, hy⟩,
        fun ⟨y, ⟨h1, h2⟩, hy⟩ ↦ ⟨hy ▸ h1, y, h2, hy⟩⟩,
    Measure.count_injective_image (add_left_injective a)]
/-- Negating `countingOn Λ` pushes forward to `countingOn (-Λ)`. -/
theorem map_neg_countingOn {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableSingletonClass G] [MeasurableNeg G] (Λ : Set G) :
    (countingOn Λ).map Neg.neg = countingOn (-Λ) := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs, countingOn_apply (hs.preimage measurable_neg),
    countingOn_apply hs,
    show s ∩ (-Λ) = Neg.neg '' ((Neg.neg ⁻¹' s) ∩ Λ) by
      ext x; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_neg]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨-x, ⟨by simpa using h1, h2⟩, neg_neg x⟩,
        fun ⟨y, ⟨h1, h2⟩, hy⟩ ↦ ⟨hy ▸ h1, by simpa [← hy] using h2⟩⟩,
    Measure.count_injective_image neg_injective]

end CountingOn

/-! ### 3. Translation-bounded and uniformly translation-bounded measures -/
section TranslationBoundedDefs
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- A positive Borel measure `μ` on a normed additive group `E` is *translation-bounded* if the
measures of all translates of the open unit ball are uniformly bounded. -/
@[expose] def IsTranslationBounded (μ : Measure E) : Prop :=
  ∃ C : ℝ≥0, ∀ x : E, μ (Metric.ball x 1) ≤ C
/-- Definitional unfolding of `IsTranslationBounded`. -/
theorem isTranslationBounded_def (μ : Measure E) :
    IsTranslationBounded μ = (∃ C : ℝ≥0, ∀ x : E, μ (Metric.ball x 1) ≤ C) := rfl
/-- Characterization of `IsTranslationBounded`. -/
@[simp, grind =] theorem isTranslationBounded_iff {μ : Measure E} :
    IsTranslationBounded μ ↔ ∃ C : ℝ≥0, ∀ x : E, μ (Metric.ball x 1) ≤ C := Iff.rfl
/-- Every translation-bounded measure is locally finite. -/
theorem IsTranslationBounded.isLocallyFiniteMeasure {μ : Measure E} (hμ : IsTranslationBounded μ) :
    IsLocallyFiniteMeasure μ :=
  let ⟨_, hC⟩ := isTranslationBounded_iff.mp hμ
  ⟨fun x ↦ ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one,
    (hC x).trans_lt ENNReal.coe_lt_top⟩⟩
/-- Monotonicity of `IsTranslationBounded`. -/
theorem IsTranslationBounded.mono {μ ν : Measure E} (hle : μ ≤ ν)
    (hν : IsTranslationBounded ν) : IsTranslationBounded μ :=
  let ⟨C, hC⟩ := isTranslationBounded_iff.mp hν; ⟨C, fun x ↦ (hle _).trans (hC x)⟩
/-- The zero measure is translation-bounded. -/
theorem isTranslationBounded_zero : IsTranslationBounded (0 : Measure E) :=
  ⟨0, fun _ ↦ by simp⟩
/-- The sum of two translation-bounded measures is translation-bounded. -/
theorem IsTranslationBounded.add {μ ν : Measure E} (hμ : IsTranslationBounded μ)
    (hν : IsTranslationBounded ν) : IsTranslationBounded (μ + ν) :=
  let ⟨C₁, hC₁⟩ := isTranslationBounded_iff.mp hμ
  let ⟨C₂, hC₂⟩ := isTranslationBounded_iff.mp hν
  ⟨C₁ + C₂, fun x ↦ by rw [add_apply, ENNReal.coe_add]; exact add_le_add (hC₁ x) (hC₂ x)⟩
/-- Scaling a translation-bounded measure by `c : ℝ≥0` preserves translation boundedness. -/
theorem IsTranslationBounded.smul {μ : Measure E} (hμ : IsTranslationBounded μ) (c : ℝ≥0) :
    IsTranslationBounded ((c : ℝ≥0∞) • μ) :=
  let ⟨C, hC⟩ := isTranslationBounded_iff.mp hμ
  ⟨c * C, fun x ↦ by
    rw [smul_apply, smul_eq_mul, ENNReal.coe_mul]
    exact mul_le_mul_of_nonneg_left (hC x) (by positivity)⟩
/-- Every finite Borel measure is translation-bounded. -/
theorem isTranslationBounded_of_isFiniteMeasure (μ : Measure E) [IsFiniteMeasure μ] :
    IsTranslationBounded μ :=
  ⟨(μ Set.univ).toNNReal, fun _ ↦
    (measure_mono (Set.subset_univ _)).trans (ENNReal.coe_toNNReal (measure_ne_top μ Set.univ)).ge⟩
/-- Translating a translation-bounded measure preserves translation boundedness. -/
theorem IsTranslationBounded.map_add_const [OpensMeasurableSpace E] [MeasurableAdd₂ E]
    {μ : Measure E} (hμ : IsTranslationBounded μ) (a : E) :
    IsTranslationBounded (μ.map (· + a)) := by
  obtain ⟨C, hC⟩ := isTranslationBounded_iff.mp hμ; refine ⟨C, fun x ↦ ?_⟩
  rw [Measure.map_apply (measurable_add_const a) measurableSet_ball,
    show (fun y : E ↦ y + a) ⁻¹' Metric.ball x 1 = Metric.ball (x - a) 1 by
      ext y; simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm]
      rw [show y + a - x = y - (x - a) by abel]]
  exact hC (x - a)
/-- Reflecting a translation-bounded measure via `x ↦ -x` preserves translation boundedness. -/
theorem IsTranslationBounded.map_neg [OpensMeasurableSpace E] [MeasurableNeg E] {μ : Measure E}
    (hμ : IsTranslationBounded μ) : IsTranslationBounded (μ.map Neg.neg) := by
  obtain ⟨C, hC⟩ := isTranslationBounded_iff.mp hμ; refine ⟨C, fun x ↦ ?_⟩
  rw [Measure.map_apply measurable_neg measurableSet_ball,
    show Neg.neg ⁻¹' Metric.ball x 1 = Metric.ball (-x) 1 by
      ext y; simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, sub_neg_eq_add]
      rw [← norm_neg (-y - x)]; simp [add_comm]]
  exact hC (-x)
/-- Convolution of a translation-bounded measure with a finite measure is translation-bounded. -/
theorem IsTranslationBounded.conv_finite [OpensMeasurableSpace E] [SecondCountableTopology E]
    [MeasurableAdd₂ E] {μ ν : Measure E} (hμ : IsTranslationBounded μ)
    [IsFiniteMeasure ν] : IsTranslationBounded (μ ∗ ν) := by
  obtain ⟨C, hC⟩ := isTranslationBounded_iff.mp hμ; let _ := hμ.isLocallyFiniteMeasure
  refine ⟨C * (ν Set.univ).toNNReal, fun x ↦ ?_⟩
  have hmeas : Measurable (Function.uncurry fun a b : E ↦
      (Metric.ball x 1).indicator (1 : E → ℝ≥0∞) (a + b)) :=
    (measurable_one.indicator measurableSet_ball).comp measurable_add
  rw [← lintegral_indicator_one measurableSet_ball,
    Measure.lintegral_conv (measurable_one.indicator measurableSet_ball),
    lintegral_lintegral_swap hmeas.aemeasurable]
  refine (lintegral_mono fun b ↦ ?_).trans_eq (by
    rw [lintegral_const, ENNReal.coe_mul, ENNReal.coe_toNNReal (measure_ne_top ν Set.univ)])
  rw [show (fun a ↦ (Metric.ball x 1).indicator (1 : E → ℝ≥0∞) (a + b)) =
      (Metric.ball (x - b) 1).indicator 1 by
    ext a; have hmem : a + b ∈ Metric.ball x 1 ↔ a ∈ Metric.ball (x - b) 1 := by
      simp only [Metric.mem_ball, dist_eq_norm]; rw [show a + b - x = a - (x - b) by abel]
    by_cases h : a + b ∈ Metric.ball x 1 <;> simp [h, hmem.mp, mt hmem.mpr],
    lintegral_indicator_one measurableSet_ball]
  exact hC (x - b)
/-- A family of Borel measures `μs : ι → Measure E` is *uniformly translation-bounded* if a single
finite constant bounds `μs i (Metric.ball x 1)` uniformly in `i` and `x`. -/
@[expose] def IsUniformlyTranslationBounded {ι : Type*} (μs : ι → Measure E) : Prop :=
  ∃ C : ℝ≥0, ∀ (i : ι) (x : E), μs i (Metric.ball x 1) ≤ C
/-- Definitional unfolding of `IsUniformlyTranslationBounded`. -/
theorem isUniformlyTranslationBounded_def {ι : Type*} (μs : ι → Measure E) :
    IsUniformlyTranslationBounded μs = (∃ C : ℝ≥0, ∀ (i : ι) (x : E), μs i (Metric.ball x 1) ≤ C) :=
  rfl
/-- Characterization of `IsUniformlyTranslationBounded`. -/
@[simp, grind =] theorem isUniformlyTranslationBounded_iff {ι : Type*} {μs : ι → Measure E} :
    IsUniformlyTranslationBounded μs ↔
      ∃ C : ℝ≥0, ∀ (i : ι) (x : E), μs i (Metric.ball x 1) ≤ C := Iff.rfl
/-- Each measure in a uniformly translation-bounded family is translation-bounded. -/
theorem IsUniformlyTranslationBounded.isTranslationBounded {ι : Type*} {μs : ι → Measure E}
    (hμs : IsUniformlyTranslationBounded μs) (i : ι) : IsTranslationBounded (μs i) :=
  let ⟨C, hC⟩ := isUniformlyTranslationBounded_iff.mp hμs; ⟨C, hC i⟩
/-- Monotonicity of `IsUniformlyTranslationBounded`. -/
theorem IsUniformlyTranslationBounded.mono {ι : Type*} {μs νs : ι → Measure E}
    (hle : ∀ i, μs i ≤ νs i) (hνs : IsUniformlyTranslationBounded νs) :
    IsUniformlyTranslationBounded μs :=
  let ⟨C, hC⟩ := isUniformlyTranslationBounded_iff.mp hνs; ⟨C, fun i x ↦ (hle i _).trans (hC i x)⟩

end TranslationBoundedDefs

/-! ### 4. Finite-dimensional equivalences, temperate growth, and Schwartz pairings -/
section FiniteDimTranslationBounded
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- For a uniformly translation-bounded family, the mass of every translate of any compact set `K`
is uniformly bounded. -/
theorem IsUniformlyTranslationBounded.exists_forall_vadd_compact_le {ι : Type*}
    {μs : ι → Measure E} (hμs : IsUniformlyTranslationBounded μs) {K : Set E}
    (hK : IsCompact K) : ∃ C : ℝ≥0, ∀ (i : ι) (x : E), μs i (x +ᵥ K) ≤ C := by
  obtain ⟨C₀, hC₀⟩ := isUniformlyTranslationBounded_iff.mp hμs
  obtain ⟨F, -, hF_fin, hF⟩ := hK.elim_finite_subcover_image (fun _ _ ↦ Metric.isOpen_ball)
    fun y hy ↦ Set.mem_biUnion hy (Metric.mem_ball_self zero_lt_one)
  let Fs := hF_fin.toFinset; refine ⟨Fs.card * C₀, fun i x ↦ ?_⟩
  have hxK : x +ᵥ K ⊆ ⋃ y ∈ Fs, Metric.ball (x + y) 1 := by
    rintro z ⟨y, hy, rfl⟩; obtain ⟨w, hwF, hyw⟩ := Set.mem_iUnion₂.mp (hF hy)
    exact Set.mem_iUnion₂.mpr ⟨w, hF_fin.mem_toFinset.mpr hwF,
      by simpa [Metric.mem_ball, dist_eq_norm, vadd_eq_add] using hyw⟩
  exact ((measure_mono hxK).trans (measure_biUnion_finset_le _ _)).trans
    ((Finset.sum_le_sum fun y _ ↦ hC₀ i (x + y)).trans_eq (by simp [ENNReal.coe_mul]))
omit [BorelSpace E] in
/-- A family of measures on a finite-dimensional real normed space is uniformly translation-bounded
iff every radius `r > 0` admits a uniform bound on all `r`-balls. -/
theorem isUniformlyTranslationBounded_iff_forall_ball {ι : Type*} {μs : ι → Measure E} :
    IsUniformlyTranslationBounded μs ↔
      ∀ r : ℝ, 0 < r → ∃ C : ℝ≥0, ∀ (i : ι) (x : E), μs i (Metric.ball x r) ≤ C := by
  refine ⟨fun h r _ ↦ ?_, fun h ↦ h 1 zero_lt_one⟩
  obtain ⟨C, hC⟩ := h.exists_forall_vadd_compact_le (isCompact_closedBall (0 : E) r)
  exact ⟨C, fun i x ↦ (measure_mono fun y hy ↦ Set.mem_vadd_set.mpr ⟨y - x,
    by simpa [Metric.mem_closedBall, dist_eq_norm] using (Metric.mem_ball.mp hy).le,
    by simp⟩).trans (hC i x)⟩
omit [BorelSpace E] in
/-- A family of measures on a finite-dimensional real normed space is uniformly translation-bounded
iff some radius `r > 0` has a uniform bound on `r`-balls. -/
theorem isUniformlyTranslationBounded_iff_exists_ball {ι : Type*} {μs : ι → Measure E} :
    IsUniformlyTranslationBounded μs ↔
      ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ≥0, ∀ (i : ι) (x : E), μs i (Metric.ball x r) ≤ C := by
  refine ⟨fun h ↦ ⟨1, zero_lt_one, isUniformlyTranslationBounded_iff.mp h⟩,
    fun ⟨r, hr, C, hC⟩ ↦ ?_⟩
  obtain ⟨F, -, hF_fin, hF⟩ := (isCompact_closedBall (0 : E) 1).elim_finite_subcover_image
    (fun _ _ ↦ Metric.isOpen_ball) fun y hy ↦ Set.mem_biUnion hy (Metric.mem_ball_self hr)
  let Fs := hF_fin.toFinset; refine ⟨Fs.card * C, fun i x ↦ ?_⟩
  have hsub : Metric.ball x 1 ⊆ ⋃ y ∈ Fs, Metric.ball (x + y) r := fun z hz ↦ by
    obtain ⟨w, hwF, hzw⟩ := Set.mem_iUnion₂.mp (hF (by
      simpa [Metric.mem_closedBall, dist_eq_norm] using (Metric.mem_ball.mp hz).le))
    exact Set.mem_iUnion₂.mpr ⟨w, hF_fin.mem_toFinset.mpr hwF,
      by simpa [Metric.mem_ball, dist_eq_norm, sub_sub] using hzw⟩
  exact ((measure_mono hsub).trans (measure_biUnion_finset_le _ _)).trans
    ((Finset.sum_le_sum fun y _ ↦ hC i (x + y)).trans_eq (by simp [ENNReal.coe_mul]))
omit [BorelSpace E] in
/-- A measure on a finite-dimensional real normed space is translation-bounded iff every radius
`r > 0` admits a uniform bound on all `r`-balls. -/
theorem isTranslationBounded_iff_forall_ball {μ : Measure E} :
    IsTranslationBounded μ ↔ ∀ r : ℝ, 0 < r → ∃ C : ℝ≥0, ∀ x : E, μ (Metric.ball x r) ≤ C := by
  simpa [IsUniformlyTranslationBounded, IsTranslationBounded] using
    (isUniformlyTranslationBounded_iff_forall_ball (μs := fun _ : Unit ↦ μ))
omit [BorelSpace E] in
/-- A measure on a finite-dimensional real normed space is translation-bounded iff some radius
`r > 0` admits a uniform bound on all `r`-balls. -/
theorem isTranslationBounded_iff_exists_ball {μ : Measure E} :
    IsTranslationBounded μ ↔ ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ≥0, ∀ x : E, μ (Metric.ball x r) ≤ C := by
  simpa [IsUniformlyTranslationBounded, IsTranslationBounded] using
    (isUniformlyTranslationBounded_iff_exists_ball (μs := fun _ : Unit ↦ μ))
private lemma summable_one_add_norm_pi_int (d : ℕ) :
    Summable (fun k : Fin d → ℤ ↦
      (1 + ‖WithLp.toLp 2 (fun i ↦ (k i : ℝ))‖) ^ (-((2 * d : ℕ) : ℝ))) := by
  have hprod : Summable (fun k : Fin d → ℤ ↦ ∏ i : Fin d, (1 + |(k i : ℝ)|) ^ (-2 : ℝ)) := by
    have hbase : Summable (fun m : ℤ ↦ (1 + |(m : ℝ)|) ^ (-2 : ℝ)) := by
      simpa [Real.norm_eq_abs] using
        TauCeti.summable_one_add_abs_int_rpow (r := -2) (by norm_num)
    induction d with
    | zero => exact Summable.of_finite
    | succ n ih =>
      let e : (Fin (n + 1) → ℤ) ≃ ℤ × (Fin n → ℤ) :=
        { toFun := fun k ↦ (k 0, Fin.tail k), invFun := fun p ↦ Fin.cons p.1 p.2,
          left_inv := Fin.cons_self_tail, right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp }
      rw [← e.symm.summable_iff, Function.comp_def, show (fun p : ℤ × (Fin n → ℤ) ↦
          ∏ i : Fin (n + 1), (1 + |(e.symm p i : ℝ)|) ^ (-2 : ℝ)) =
          fun p ↦ (1 + |(p.1 : ℝ)|) ^ (-2 : ℝ) * ∏ i : Fin n, (1 + |(p.2 i : ℝ)|) ^ (-2 : ℝ) by
        ext ⟨_, _⟩; simp [e, Fin.prod_univ_succ]; ring]
      exact Summable.mul_of_nonneg hbase ih (fun _ ↦ by positivity)
        (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
  refine hprod.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  have hpow : ∏ i : Fin d, (1 + |(k i : ℝ)|) ≤ (1 + ‖WithLp.toLp 2 (fun j ↦ (k j : ℝ))‖) ^ d := by
    calc ∏ i : Fin d, (1 + |(k i : ℝ)|)
        ≤ ∏ _i : Fin d, (1 + ‖WithLp.toLp 2 (fun j ↦ (k j : ℝ))‖) := by
          gcongr with i _; simpa [Real.norm_eq_abs] using
            PiLp.norm_apply_le (WithLp.toLp 2 (fun j ↦ (k j : ℝ))) i
      _ = (1 + ‖WithLp.toLp 2 (fun j ↦ (k j : ℝ))‖) ^ d := by simp
  have h2 (a : ℝ) (ha : 0 < a) : a ^ (-2 : ℝ) = (a ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ha.le, Real.rpow_natCast]
  calc (1 + ‖WithLp.toLp 2 (fun i ↦ (k i : ℝ))‖) ^ (-((2 * d : ℕ) : ℝ))
      = ((1 + ‖WithLp.toLp 2 (fun i ↦ (k i : ℝ))‖) ^ d) ^ (-2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
    _ ≤ (∏ i : Fin d, (1 + |(k i : ℝ)|)) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (Finset.prod_pos fun _ _ ↦ by positivity) hpow (by norm_num)
    _ = ∏ i : Fin d, (1 + |(k i : ℝ)|) ^ (-2 : ℝ) := by
          rw [h2 _ (Finset.prod_pos fun _ _ ↦ by positivity), ← Finset.prod_pow,
            ← Finset.prod_inv_distrib]
          exact Finset.prod_congr rfl fun i _ ↦ (h2 _ (by positivity)).symm
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma schwartz_norm_mul_pow_le (ψ : 𝓢(E, ℂ)) (k : ℕ) (x : E) :
    (1 + ‖x‖) ^ k * ‖ψ x‖ ≤
      (2 : ℝ) ^ k * (SchwartzMap.seminorm ℝ 0 0 ψ + SchwartzMap.seminorm ℝ k 0 ψ) := by
  rcases le_total ‖x‖ 1 with hx | hx
  · exact (mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _)
      (by simpa using SchwartzMap.le_seminorm ℝ 0 0 ψ x) (norm_nonneg _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (apply_nonneg _ _)) (by positivity))
  · calc (1 + ‖x‖) ^ k * ‖ψ x‖ ≤ (2 : ℝ) ^ k * (‖x‖ ^ k * ‖ψ x‖) := by
          rw [← mul_assoc, ← mul_pow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (by linarith) _) (norm_nonneg _)
      _ ≤ (2 : ℝ) ^ k * SchwartzMap.seminorm ℝ k 0 ψ :=
          mul_le_mul_of_nonneg_left (by simpa using SchwartzMap.le_seminorm ℝ k 0 ψ x)
            (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (apply_nonneg _ _)) (by positivity)
/-- Uniform integrability bound of `(1 + ‖x‖) ^ (-(2 * finrank ℝ E))` across any uniformly
translation-bounded family of measures. -/
theorem IsUniformlyTranslationBounded.exists_integral_one_add_norm_pow_le {ι : Type*}
    {μs : ι → Measure E} (hμs : IsUniformlyTranslationBounded μs) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i : ι,
      Integrable (fun x : E ↦ (1 + ‖x‖) ^ (-((2 * Module.finrank ℝ E : ℕ) : ℝ))) (μs i) ∧
      ∫ x : E, (1 + ‖x‖) ^ (-((2 * Module.finrank ℝ E : ℕ) : ℝ)) ∂(μs i) ≤ M := by
  let d := Module.finrank ℝ E
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] E :=
    (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearEquiv.trans
      (Module.finBasis ℝ E).equivFun.symm.toContinuousLinearEquiv
  let K₀ : Set E := e '' MeasureTheory.unitCube d
  have hK₀ : IsCompact K₀ := (MeasureTheory.isCompact_unitCube d).image e.continuous
  obtain ⟨R₀_raw, hR₀_ball⟩ := hK₀.isBounded.subset_closedBall (0 : E)
  let R₀ := max R₀_raw 0; let M_symm := max ‖(e.symm : E →L[ℝ] EuclideanSpace ℝ (Fin d))‖ 1
  have hM_symm : 0 < M_symm := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let c := M_symm⁻¹
  have he_lower (v) : c * ‖v‖ ≤ ‖e v‖ := by
    rw [show ‖v‖ = ‖e.symm (e v)‖ by simp, inv_mul_le_iff₀ hM_symm]
    exact ((e.symm : E →L[ℝ] EuclideanSpace ℝ (Fin d)).le_opNorm (e v)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hunion : (⋃ k : Fin d → ℤ, e (MeasureTheory.zLatticeVec k) +ᵥ K₀) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr <|
      let z := e.symm x
      ⟨fun i ↦ ⌊z i⌋, e (z - MeasureTheory.zLatticeVec (fun i ↦ ⌊z i⌋)),
        ⟨z - MeasureTheory.zLatticeVec (fun i ↦ ⌊z i⌋), fun i ↦ by
          simp only [PiLp.sub_apply, MeasureTheory.zLatticeVec_apply]
          exact ⟨by linarith [Int.floor_le (z i)], by linarith [Int.lt_floor_add_one (z i)]⟩, rfl⟩,
        by simp [vadd_eq_add, z]⟩
  obtain ⟨C₀, hC₀⟩ := hμs.exists_forall_vadd_compact_le hK₀
  let f : E → ℝ := fun x ↦ (1 + ‖x‖) ^ (-((2 * d : ℕ) : ℝ))
  have hf_cont : Continuous f :=
    Continuous.rpow_const (continuous_const.add continuous_norm) fun _ ↦ Or.inl (by positivity)
  let α : ℝ := (1 / 2 : ℝ) * min (c / (1 + R₀)) 1
  have hα_pos : 0 < α :=
    mul_pos (by norm_num) (lt_min (div_pos (inv_pos.mpr hM_symm) (by positivity)) zero_lt_one)
  have hf_bound (k : Fin d → ℤ) (x : E) (hx : x ∈ e (MeasureTheory.zLatticeVec k) +ᵥ K₀) :
      f x ≤ α ^ (-((2 * d : ℕ) : ℝ)) *
        (1 + ‖MeasureTheory.zLatticeVec k‖) ^ (-((2 * d : ℕ) : ℝ)) := by
    obtain ⟨y, hy, rfl⟩ := hx
    have hR₀_nonneg : 0 ≤ R₀ := le_max_right _ _
    have hK₀_y : ‖y‖ ≤ R₀ := (mem_closedBall_zero_iff.mp (hR₀_ball hy)).trans (le_max_left _ _)
    have htri : ‖e (MeasureTheory.zLatticeVec k)‖ ≤
        ‖e (MeasureTheory.zLatticeVec k) +ᵥ y‖ + ‖y‖ := by
      simpa [vadd_eq_add] using norm_add_le (e (MeasureTheory.zLatticeVec k) + y) (-y)
    have hinvR : (1 + R₀)⁻¹ * R₀ ≤ 1 := by rw [inv_mul_le_iff₀ (by positivity), mul_one]; linarith
    have hinv : (1 + R₀)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h1 : α * (1 + ‖MeasureTheory.zLatticeVec k‖) ≤
        1 + ‖e (MeasureTheory.zLatticeVec k) +ᵥ y‖ := by
      calc α * (1 + ‖MeasureTheory.zLatticeVec k‖)
          = α + α * ‖MeasureTheory.zLatticeVec k‖ := by ring
        _ ≤ 1 / 2 + ((1 / 2 : ℝ) * (c / (1 + R₀))) * ‖MeasureTheory.zLatticeVec k‖ :=
            add_le_add ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans_eq
              (mul_one _)) (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) (norm_nonneg _))
        _ = 1 / 2 + (1 / 2 : ℝ) * (1 + R₀)⁻¹ * (c * ‖MeasureTheory.zLatticeVec k‖) := by ring
        _ ≤ 1 / 2 + (1 / 2 : ℝ) * (1 + R₀)⁻¹ * (‖e (MeasureTheory.zLatticeVec k) +ᵥ y‖ + R₀) := by
            gcongr; exact (he_lower _).trans (htri.trans (add_le_add_right hK₀_y _))
        _ = 1 / 2 + (1 / 2 : ℝ) * ((1 + R₀)⁻¹ * ‖e (MeasureTheory.zLatticeVec k) +ᵥ y‖) +
              (1 / 2 : ℝ) * ((1 + R₀)⁻¹ * R₀) := by ring
        _ ≤ 1 / 2 + (1 / 2 : ℝ) * (1 * ‖e (MeasureTheory.zLatticeVec k) +ᵥ y‖) + (1 / 2 : ℝ) * 1 :=
            by gcongr
        _ ≤ 1 + ‖e (MeasureTheory.zLatticeVec k) +ᵥ y‖ := by
            linarith [norm_nonneg (e (MeasureTheory.zLatticeVec k) +ᵥ y)]
    exact (Real.rpow_le_rpow_of_nonpos (mul_pos hα_pos (by positivity)) h1 (by simp)).trans_eq
      (Real.mul_rpow hα_pos.le (by positivity))
  let A : ℝ := α ^ (-((2 * d : ℕ) : ℝ)) * (C₀ : ℝ)
  have hsum_Z := summable_one_add_norm_pi_int d
  refine ⟨A * ∑' k : Fin d → ℤ, (1 + ‖MeasureTheory.zLatticeVec k‖) ^ (-((2 * d : ℕ) : ℝ)),
    mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity), fun i ↦ ?_⟩
  let _ := (hμs.isTranslationBounded i).isLocallyFiniteMeasure
  have hi_k (k : Fin d → ℤ) : IntegrableOn f (e (MeasureTheory.zLatticeVec k) +ᵥ K₀) (μs i) :=
    hf_cont.continuousOn.integrableOn_compact (hK₀.vadd _)
  have hint_norm (k : Fin d → ℤ) :
      ∫ x in e (MeasureTheory.zLatticeVec k) +ᵥ K₀, ‖f x‖ ∂(μs i) ≤
        A * (1 + ‖MeasureTheory.zLatticeVec k‖) ^ (-((2 * d : ℕ) : ℝ)) := by
    rw [← Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    refine (norm_setIntegral_le_of_norm_le_const ((hC₀ i _).trans_lt ENNReal.coe_lt_top)
      fun x hx ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by positivity)]
        exact hf_bound k x hx).trans
      ((mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal C₀.coe_nonneg
        (by simpa using hC₀ i (e (MeasureTheory.zLatticeVec k)))) (by positivity)).trans_eq
        (by dsimp [A]; ring))
  have hsum_int : Summable fun k : Fin d → ℤ ↦
      ∫ x in e (MeasureTheory.zLatticeVec k) +ᵥ K₀, ‖f x‖ ∂(μs i) :=
    (hsum_Z.mul_left A).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hint_norm
  have hint : Integrable f (μs i) :=
    integrableOn_univ.mp (hunion ▸ integrableOn_iUnion_of_summable_integral_norm hi_k hsum_int)
  refine ⟨hint, ?_⟩
  have hlint : ∫⁻ x, ENNReal.ofReal (f x) ∂(μs i) ≤
      ∑' k : Fin d → ℤ,
        ∫⁻ x in e (MeasureTheory.zLatticeVec k) +ᵥ K₀, ENNReal.ofReal (f x) ∂(μs i) := by
    rw [show ∫⁻ x, ENNReal.ofReal (f x) ∂(μs i) =
      ∫⁻ x in ⋃ k : Fin d → ℤ, e (MeasureTheory.zLatticeVec k) +ᵥ K₀,
        ENNReal.ofReal (f x) ∂(μs i) by rw [hunion, Measure.restrict_univ]]
    exact lintegral_iUnion_le _ _
  have hterm (k : Fin d → ℤ) :
      ∫⁻ x in e (MeasureTheory.zLatticeVec k) +ᵥ K₀, ENNReal.ofReal (f x) ∂(μs i) =
        ENNReal.ofReal (∫ x in e (MeasureTheory.zLatticeVec k) +ᵥ K₀, ‖f x‖ ∂(μs i)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi_k k) (ae_of_all _ fun _ ↦ by positivity)]
    congr 1; exact setIntegral_congr_fun ((hK₀.vadd _).measurableSet) fun x _ ↦
      (Real.norm_of_nonneg (by positivity)).symm
  simp_rw [hterm] at hlint
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity),
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsum_int]
    at hlint
  exact ((ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦
    norm_nonneg _)).mp hlint).trans
    ((hsum_int.tsum_le_tsum hint_norm (hsum_Z.mul_left A)).trans_eq tsum_mul_left)
/-- Every translation-bounded Borel measure on a finite-dimensional real normed space has temperate
growth, and thus defines a tempered distribution `μ.toTemperedDistribution`. -/
theorem IsTranslationBounded.hasTemperateGrowth {μ : Measure E} (hμ : IsTranslationBounded μ) :
    μ.HasTemperateGrowth :=
  ⟨2 * Module.finrank ℝ E,
    ((show IsUniformlyTranslationBounded (fun _ : Unit ↦ μ) from by
      simpa [IsUniformlyTranslationBounded] using hμ).exists_integral_one_add_norm_pow_le
      |>.choose_spec.2 ()).1⟩
/-- Uniform Schwartz pairing bound: for any uniformly translation-bounded family `μs` and any
Schwartz function `φ : 𝓢(E, ℂ)`, `∫ x, ‖φ (x - y)‖ ∂(μs i)` is uniformly bounded in `i` and `y`. -/
theorem IsUniformlyTranslationBounded.exists_integral_norm_sub_le {ι : Type*}
    {μs : ι → Measure E} (hμs : IsUniformlyTranslationBounded μs) (φ : 𝓢(E, ℂ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (i : ι) (y : E), ∫ x, ‖φ (x - y)‖ ∂(μs i) ≤ B := by
  let N := 2 * Module.finrank ℝ E
  obtain ⟨C₀, hC₀⟩ := isUniformlyTranslationBounded_iff.mp hμs
  let μs_shift : ι × E → Measure E := fun p ↦ (μs p.1).map (· - p.2)
  have hshift_utb : IsUniformlyTranslationBounded μs_shift := ⟨C₀, fun ⟨i, y⟩ x ↦ by
    rw [Measure.map_apply (measurable_sub_const y) measurableSet_ball,
      show (fun z : E ↦ z - y) ⁻¹' Metric.ball x 1 = Metric.ball (x + y) 1 by
        ext z; simp [Metric.mem_ball, dist_eq_norm, sub_add_eq_sub_sub, sub_right_comm]]
    exact hC₀ i (x + y)⟩
  obtain ⟨M, hM0, hM⟩ := hshift_utb.exists_integral_one_add_norm_pow_le
  let S : ℝ := (2 : ℝ) ^ N * (SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ N 0 φ)
  refine ⟨S * M, mul_nonneg (by positivity) hM0, fun i y ↦ ?_⟩
  have hpt (z : E) : ‖φ z‖ ≤ S * (1 + ‖z‖) ^ (-(N : ℝ)) := by
    calc ‖φ z‖ = (1 + ‖z‖) ^ (-(N : ℝ)) * ((1 + ‖z‖) ^ N * ‖φ z‖) := by
          rw [← Real.rpow_natCast (1 + ‖z‖) N, ← mul_assoc, ← Real.rpow_add (by positivity)]; simp
      _ ≤ S * (1 + ‖z‖) ^ (-(N : ℝ)) :=
          (mul_le_mul_of_nonneg_left (schwartz_norm_mul_pow_le φ N z) (by positivity)).trans_eq
            (mul_comm _ _)
  rw [show ∫ x, ‖φ (x - y)‖ ∂(μs i) = ∫ z, ‖φ z‖ ∂(μs_shift (i, y)) from
    (integral_map (measurable_sub_const y).aemeasurable
      φ.continuous.norm.aestronglyMeasurable).symm]
  exact ((integral_mono (Integrable.mono' ((hM (i, y)).1.const_mul S)
    φ.continuous.norm.aestronglyMeasurable (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt z))
    ((hM (i, y)).1.const_mul S) hpt).trans_eq (integral_const_mul _ _)).trans
    (mul_le_mul_of_nonneg_left (hM (i, y)).2 (by positivity))

end FiniteDimTranslationBounded

/-! ### 5. Uniformly discrete and relatively dense sets -/
section DiscreteAndRelativelyDense
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Volume-packing bound for finite subsets of a `δ`-uniformly discrete set inside a closed ball. -/
theorem finset_card_le_of_isUniformlyDiscreteWith_closedBall {δ : ℝ} {Λ : Set E}
    (hΛ : IsUniformlyDiscreteWith δ Λ) (x : E) (R : ℝ) {F : Finset E}
    (hFΛ : (F : Set E) ⊆ Λ) (hFR : (F : Set E) ⊆ Metric.closedBall x R) :
    (F.card : ℝ) ≤
      ((Module.finBasis ℝ E).addHaar (Metric.ball (0 : E) (max R 0 + δ / 2))).toReal /
        ((Module.finBasis ℝ E).addHaar (Metric.ball (0 : E) (δ / 2))).toReal := by
  let ν : Measure E := (Module.finBasis ℝ E).addHaar
  have hreal_pos : 0 < (ν (Metric.ball (0 : E) (δ / 2))).toReal := ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos ν (Metric.nonempty_ball.mpr (half_pos hΛ.pos))).ne'
    measure_ball_lt_top.ne
  have hdisj : (F : Set E).PairwiseDisjoint fun y ↦ Metric.ball y (δ / 2) :=
    fun y₁ hy₁ y₂ hy₂ hne ↦ by
      rw [Function.onFun, Set.disjoint_left]; intro z hz₁ hz₂
      have h1 : dist y₁ z < δ / 2 := by rw [dist_comm]; exact Metric.mem_ball.mp hz₁
      linarith [hΛ.le_dist (hFΛ hy₁) (hFΛ hy₂) hne, dist_triangle y₁ z y₂, Metric.mem_ball.mp hz₂]
  have hsub : (⋃ y ∈ F, Metric.ball y (δ / 2)) ⊆ Metric.ball x (max R 0 + δ / 2) := fun z hz ↦ by
    obtain ⟨y, hyF, hzy⟩ := Set.mem_iUnion₂.mp hz
    exact Metric.mem_ball.mpr ((dist_triangle z y x).trans_lt (by
      linarith [Metric.mem_ball.mp hzy,
        (Metric.mem_closedBall.mp (hFR hyF)).trans (le_max_left R 0)]))
  have henn : (F.card : ℝ≥0∞) * ν (Metric.ball (0 : E) (δ / 2)) ≤
      ν (Metric.ball (0 : E) (max R 0 + δ / 2)) := by
    calc (F.card : ℝ≥0∞) * ν (Metric.ball (0 : E) (δ / 2))
        = ν (⋃ y ∈ F, Metric.ball y (δ / 2)) := by
          rw [measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)]
          simp_rw [ν.addHaar_ball_center _ (δ / 2), Finset.sum_const, nsmul_eq_mul]
      _ ≤ ν (Metric.ball x (max R 0 + δ / 2)) := measure_mono hsub
      _ = ν (Metric.ball (0 : E) (max R 0 + δ / 2)) := ν.addHaar_ball_center x _
  have hreal := ENNReal.toReal_mono measure_ball_lt_top.ne henn
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
  exact (le_div_iff₀ hreal_pos).mpr hreal
/-- A uniformly discrete set has uniformly bounded intersections with all closed `R`-balls. -/
theorem exists_ncard_inter_closedBall_le_of_isUniformlyDiscrete {Λ : Set E}
    (hΛ : IsUniformlyDiscrete Λ) (R : ℝ) :
    ∃ K : ℕ, (∀ x : E, (Λ ∩ Metric.closedBall x R).Finite) ∧
      (∀ x : E, (Λ ∩ Metric.closedBall x R).ncard ≤ K) := by
  obtain ⟨δ, hδ⟩ := hΛ; let ν : Measure E := (Module.finBasis ℝ E).addHaar
  let M : ℝ := (ν (Metric.ball (0 : E) (max R 0 + δ / 2))).toReal /
    (ν (Metric.ball (0 : E) (δ / 2))).toReal
  have hfin (x : E) : (Λ ∩ Metric.closedBall x R).Finite := by
    by_contra hinf
    obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (Nat.floor M + 1)
    have hle := finset_card_le_of_isUniformlyDiscreteWith_closedBall hδ x R
      (hFsub.trans Set.inter_subset_left) (hFsub.trans Set.inter_subset_right)
    rw [hFcard] at hle; have := Nat.lt_floor_add_one M; push_cast at hle; linarith
  refine ⟨Nat.floor M, hfin, fun x ↦ ?_⟩
  rw [Set.ncard_def, (hfin x).encard_eq_coe_toFinset_card, ENat.toNat_natCast]
  exact Nat.le_floor (finset_card_le_of_isUniformlyDiscreteWith_closedBall hδ x R
    ((hfin x).coe_toFinset.subset.trans Set.inter_subset_left)
    ((hfin x).coe_toFinset.subset.trans Set.inter_subset_right))
/-- Every intersection of a uniformly discrete set with an open ball is finite. -/
theorem finite_inter_ball_of_isUniformlyDiscrete {Λ : Set E}
    (hΛ : IsUniformlyDiscrete Λ) (x : E) (r : ℝ) : (Λ ∩ Metric.ball x r).Finite :=
  ((exists_ncard_inter_closedBall_le_of_isUniformlyDiscrete hΛ r).choose_spec.1 x).subset
    (Set.inter_subset_inter_right _ Metric.ball_subset_closedBall)
/-- A uniformly discrete set has uniformly bounded intersections with all open `r`-balls. -/
theorem exists_ncard_inter_ball_le_of_isUniformlyDiscrete {Λ : Set E}
    (hΛ : IsUniformlyDiscrete Λ) (r : ℝ) :
    ∃ K : ℕ, ∀ x : E, (Λ ∩ Metric.ball x r).ncard ≤ K :=
  let ⟨K, hfin, hK⟩ := exists_ncard_inter_closedBall_le_of_isUniformlyDiscrete hΛ r
  ⟨K, fun x ↦ (Set.ncard_le_ncard
    (Set.inter_subset_inter_right _ Metric.ball_subset_closedBall) (hfin x)).trans (hK x)⟩
/-- Every uniformly discrete set in a finite-dimensional real normed space is countable. -/
theorem countable_of_isUniformlyDiscrete {Λ : Set E} (hΛ : IsUniformlyDiscrete Λ) :
    Λ.Countable := by
  have heq : Λ = ⋃ n : ℕ, Λ ∩ Metric.closedBall (0 : E) n := by
    ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun hx ↦ ⟨Nat.ceil ‖x‖, hx, Nat.le_ceil ‖x‖⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  exact heq ▸ Set.countable_iUnion fun n ↦
    ((exists_ncard_inter_closedBall_le_of_isUniformlyDiscrete hΛ n).choose_spec.1 0).countable
/-- The counting measure `countingOn Λ` on a uniformly discrete set is translation-bounded. -/
theorem isTranslationBounded_countingOn_of_isUniformlyDiscrete {Λ : Set E}
    (hΛ : IsUniformlyDiscrete Λ) : IsTranslationBounded (countingOn Λ) := by
  obtain ⟨K, hK⟩ := exists_ncard_inter_ball_le_of_isUniformlyDiscrete hΛ 1
  refine ⟨K, fun x ↦ ?_⟩
  have hfin : (Metric.ball x 1 ∩ Λ).Finite :=
    (finite_inter_ball_of_isUniformlyDiscrete hΛ x 1).subset fun _ hy ↦ ⟨hy.2, hy.1⟩
  rw [countingOn_apply_finite hfin measurableSet_ball,
    show hfin.toFinset.card = (Metric.ball x 1 ∩ Λ).ncard by
      rw [Set.ncard_def, hfin.encard_eq_coe_toFinset_card]; simp,
    Set.inter_comm]
  exact_mod_cast hK x
/-- A subset `Λ` of a pseudometric space is *relatively dense* if some radius `R > 0` has every
open `R`-ball meeting `Λ`. -/
@[expose] def IsBallRelativelyDense {X : Type*} [PseudoMetricSpace X] (Λ : Set X) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ x : X, (Λ ∩ Metric.ball x R).Nonempty
/-- Definitional unfolding of `IsBallRelativelyDense`. -/
theorem isBallRelativelyDense_def {X : Type*} [PseudoMetricSpace X] (Λ : Set X) :
    IsBallRelativelyDense Λ = (∃ R : ℝ, 0 < R ∧ ∀ x : X, (Λ ∩ Metric.ball x R).Nonempty) := rfl
/-- Characterization of `IsBallRelativelyDense`. -/
@[simp, grind =] theorem isBallRelativelyDense_iff {X : Type*} [PseudoMetricSpace X] {Λ : Set X} :
    IsBallRelativelyDense Λ ↔ ∃ R : ℝ, 0 < R ∧ ∀ x : X, (Λ ∩ Metric.ball x R).Nonempty := Iff.rfl
/-- Lower cardinality bound on `Λ ∩ Metric.ball 0 r` for a relatively dense, uniformly discrete
set `Λ`. -/
theorem IsBallRelativelyDense.ncard_inter_ball_ge {Λ : Set E}
    (hRD : IsBallRelativelyDense Λ) (hΛ : IsUniformlyDiscrete Λ) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, R < r →
      ((r - R) / R) ^ (Module.finrank ℝ E) ≤ ((Λ ∩ Metric.ball (0 : E) r).ncard : ℝ) := by
  let ν : Measure E := (Module.finBasis ℝ E).addHaar
  obtain ⟨R, hR, hcov⟩ := hRD; refine ⟨R, hR, fun r hr ↦ ?_⟩
  have hfin := finite_inter_ball_of_isUniformlyDiscrete hΛ (0 : E) r
  have hsub : Metric.ball (0 : E) (r - R) ⊆ ⋃ l ∈ hfin.toFinset, Metric.ball l R := fun x hx ↦ by
    obtain ⟨l, hlΛ, hxl⟩ := hcov x
    have hl_norm : dist l 0 < r :=
      (dist_triangle l x 0).trans_lt (by linarith [Metric.mem_ball.mp hx, Metric.mem_ball.mp hxl])
    exact Set.mem_iUnion₂.mpr ⟨l, hfin.mem_toFinset.mpr ⟨hlΛ, hl_norm⟩,
      by simpa [Metric.mem_ball, dist_comm] using hxl⟩
  have hvol_le : ν (Metric.ball (0 : E) (r - R)) ≤
      (hfin.toFinset.card : ℝ≥0∞) * ν (Metric.ball (0 : E) R) :=
    (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans_eq (by
      simp_rw [ν.addHaar_ball_center _ R, Finset.sum_const, nsmul_eq_mul]))
  rw [ν.addHaar_ball_of_pos _ (sub_pos.mpr hr), ENNReal.ofReal_pow (by linarith),
    ν.addHaar_ball_of_pos _ hR, ENNReal.ofReal_pow hR.le] at hvol_le
  have hreal_ineq := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) measure_ball_lt_top.ne)) hvol_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal hR.le] at hreal_ineq
  have hpos1 : 0 < (ν (Metric.ball (0 : E) 1)).toReal := ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos ν (Metric.nonempty_ball.mpr zero_lt_one)).ne'
    measure_ball_lt_top.ne
  rw [show (Λ ∩ Metric.ball (0 : E) r).ncard = hfin.toFinset.card by
    rw [Set.ncard_def, hfin.encard_eq_coe_toFinset_card]; simp,
    div_pow, div_le_iff₀ (pow_pos hR _)]
  exact le_of_mul_le_mul_right (by linarith [hreal_ineq]) hpos1
private lemma annulus_volume_diff_le (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (d : ℕ) :
    b ^ d - a ^ d ≤ (d : ℝ) * (b - a) * b ^ (d - 1) := by
  cases d with
  | zero => simp
  | succ n =>
    have hsum : ∑ i ∈ Finset.range (n + 1), b ^ i * a ^ (n - i) ≤
        ∑ _i ∈ Finset.range (n + 1), b ^ n := Finset.sum_le_sum fun i hi ↦
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab _)
        (pow_nonneg (ha.trans hab) _)).trans_eq
        (by rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))])
    calc b ^ (n + 1) - a ^ (n + 1)
        = (∑ i ∈ Finset.range (n + 1), b ^ i * a ^ (n - i)) * (b - a) := (geom_sum₂_mul b a _).symm
      _ ≤ (((n + 1 : ℕ) : ℝ) * b ^ n) * (b - a) :=
          mul_le_mul_of_nonneg_right (hsum.trans_eq (by simp)) (sub_nonneg.mpr hab)
      _ = ((n + 1 : ℕ) : ℝ) * (b - a) * b ^ (n + 1 - 1) := by simp; ring
/-- **Boundary-pair asymptotics** for a uniformly discrete and relatively dense set `Λ`: for any
fixed `s : ℝ`, the ratio of boundary pairs `(l, l') ∈ Λ × Λ` with `‖l‖ < r`, `‖l'‖ ≥ r`, and
`‖l' - l‖ < s` to `#(Λ ∩ ball 0 r)` tends to `0` as `r → ∞`. -/
theorem tendsto_boundaryPair_div_ncard_zero {Λ : Set E}
    (hΛ : IsUniformlyDiscrete Λ) (hRD : IsBallRelativelyDense Λ) (s : ℝ) :
    Tendsto (fun r : ℝ ↦
      (∑' l : ↥(Λ ∩ Metric.ball (0 : E) r),
        (((Λ \ Metric.ball (0 : E) r) ∩ Metric.ball l.1 s).ncard : ℝ)) /
      ((Λ ∩ Metric.ball (0 : E) r).ncard : ℝ)) atTop (𝓝 0) := by
  classical
  let ν : Measure E := (Module.finBasis ℝ E).addHaar
  obtain ⟨δ, hδ⟩ := hΛ; have hΛ' : IsUniformlyDiscrete Λ := hδ.isUniformlyDiscrete
  obtain ⟨Ks, hKs⟩ := exists_ncard_inter_ball_le_of_isUniformlyDiscrete hΛ' s
  obtain ⟨R, hR, hlower⟩ := hRD.ncard_inter_ball_ge hΛ'
  have hpos_1_real : 0 < (ν (Metric.ball (0 : E) 1)).toReal := ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos ν (Metric.nonempty_ball.mpr zero_lt_one)).ne'
    measure_ball_lt_top.ne
  by_cases hd0 : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hd0
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (max s 0)] with r hr
    have hempty : Λ \ Metric.ball (0 : E) r = ∅ := by
      ext y; simp [Subsingleton.elim y 0, (le_max_right s 0).trans_lt hr]
    simp [hempty]
  have hd_pos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hd0
  let d := Module.finrank ℝ E; let s' := max s 0
  let C_num : ℝ := (Ks : ℝ) * (δ / 2) ^ (-(d : ℝ)) * d * (s' + δ)
  let r₀ : ℝ := max (2 * R + 1) (s' + δ / 2 + 1)
  have h_bound (r : ℝ) (hr : r₀ ≤ r) :
      ‖(∑' l : ↥(Λ ∩ Metric.ball (0 : E) r),
        (((Λ \ Metric.ball (0 : E) r) ∩ Metric.ball l.1 s).ncard : ℝ)) /
      ((Λ ∩ Metric.ball (0 : E) r).ncard : ℝ)‖ ≤
      C_num * R ^ d * (r + δ / 2) ^ (d - 1) / (r - R) ^ d := by
    have hrR : R < r := by linarith [le_max_left (2 * R + 1) (s' + δ / 2 + 1)]
    have hrs : s' + δ / 2 < r := by linarith [le_max_right (2 * R + 1) (s' + δ / 2 + 1)]
    have hcard_ge := hlower r hrR
    have hcard_pos : (0 : ℝ) < (Λ ∩ Metric.ball (0 : E) r).ncard :=
      lt_of_lt_of_le (pow_pos (div_pos (sub_pos.mpr hrR) hR) _) hcard_ge
    have hfin_r := finite_inter_ball_of_isUniformlyDiscrete hΛ' (0 : E) r
    rw [Real.norm_of_nonneg (div_nonneg (tsum_nonneg fun _ ↦ Nat.cast_nonneg _) hcard_pos.le)]
    let F_ann := hfin_r.toFinset.filter fun l : E ↦ r - s' < ‖l‖
    have hsum_le_Fann : (∑' l : ↥(Λ ∩ Metric.ball (0 : E) r),
        (((Λ \ Metric.ball (0 : E) r) ∩ Metric.ball l.1 s).ncard : ℝ)) ≤
        (Ks : ℝ) * (F_ann.card : ℝ) := by
      have : Fintype ↥(Λ ∩ Metric.ball (0 : E) r) := hfin_r.fintype
      rw [tsum_fintype]
      have hterm_le (l : ↥(Λ ∩ Metric.ball (0 : E) r)) :
          (((Λ \ Metric.ball (0 : E) r) ∩ Metric.ball l.1 s).ncard : ℝ) ≤
            if l.1 ∈ F_ann then (Ks : ℝ) else 0 := by
        by_cases hl : l.1 ∈ F_ann
        · simp only [hl, ite_true]
          exact_mod_cast (Set.ncard_le_ncard (Set.inter_subset_inter_left _ Set.sdiff_subset)
            (finite_inter_ball_of_isUniformlyDiscrete hΛ' l.1 s)).trans (hKs l.1)
        · simp only [hl, ite_false]
          have hle_rs : ‖l.1‖ ≤ r - s' := le_of_not_gt fun hgt ↦
            hl (Finset.mem_filter.mpr ⟨hfin_r.mem_toFinset.mpr l.2, hgt⟩)
          have hempty : (Λ \ Metric.ball (0 : E) r) ∩ Metric.ball l.1 s = ∅ := by
            ext y; simp only [Set.mem_inter_iff, Set.mem_sdiff, Metric.mem_ball, dist_eq_norm,
              Set.mem_empty_iff_false, iff_false, not_and]
            rintro ⟨_, hyr⟩ hyl
            have hy_norm : ‖y‖ ≤ ‖y - l.1‖ + ‖l.1‖ := by
              simpa [sub_add_cancel] using norm_add_le (y - l.1) l.1
            have hy_lt : ‖y‖ < r := hy_norm.trans_lt (by linarith [le_max_left s 0])
            exact hyr (by simpa only [sub_zero] using hy_lt)
          simp [hempty]
      refine (Finset.sum_le_sum fun l _ ↦ hterm_le l).trans_eq ?_
      have hbi : (∑ l : ↥(Λ ∩ Metric.ball (0 : E) r), if l.1 ∈ F_ann then (Ks : ℝ) else 0) =
          ∑ l ∈ hfin_r.toFinset, if l ∈ F_ann then (Ks : ℝ) else 0 := by
        rw [← Finset.sum_coe_sort hfin_r.toFinset]
        exact Fintype.sum_equiv ⟨fun l ↦ ⟨l.1, hfin_r.mem_toFinset.mpr l.2⟩,
          fun l ↦ ⟨l.1, hfin_r.mem_toFinset.mp l.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ fun _ ↦ rfl
      rw [hbi, Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
        Finset.sum_const, nsmul_eq_mul, mul_comm]
    let a : ℝ := r - s' - δ / 2; let b : ℝ := r + δ / 2
    have ha_pos : 0 < a := by dsimp [a]; linarith
    have hab : a < b := by dsimp [a, b]; linarith [hδ.pos, le_max_right s 0]
    have hdisj_ann : (F_ann : Set E).PairwiseDisjoint fun y ↦ Metric.ball y (δ / 2) :=
      fun y₁ hy₁ y₂ hy₂ hne ↦ by
        rw [Function.onFun, Set.disjoint_left]; intro z hz₁ hz₂
        have h1 : dist y₁ z < δ / 2 := by rw [dist_comm]; exact Metric.mem_ball.mp hz₁
        linarith [hδ.le_dist (hfin_r.mem_toFinset.mp (Finset.filter_subset _ _ hy₁)).1
          (hfin_r.mem_toFinset.mp (Finset.filter_subset _ _ hy₂)).1 hne,
          dist_triangle y₁ z y₂, Metric.mem_ball.mp hz₂]
    have hsub_ann : (⋃ y ∈ F_ann, Metric.ball y (δ / 2)) ⊆
        Metric.ball (0 : E) b \ Metric.closedBall (0 : E) a := fun z hz ↦ by
      obtain ⟨y, hyF, hzy⟩ := Set.mem_iUnion₂.mp hz
      have hy_norm : ‖y‖ < r := by
        simpa [Metric.mem_ball, dist_zero_right] using
          (hfin_r.mem_toFinset.mp (Finset.filter_subset _ _ hyF)).2
      have hzy_norm : ‖z - y‖ < δ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hzy
      have hy_gt := (Finset.mem_filter.mp hyF).2
      have hz_up : ‖z‖ < b := by
        have := norm_add_le (z - y) y; rw [sub_add_cancel] at this; dsimp [b]; linarith
      have hz_lo : a < ‖z‖ := by
        have h := norm_add_le z (y - z); rw [add_sub_cancel, norm_sub_rev] at h; dsimp [a]; linarith
      exact ⟨by simpa [Metric.mem_ball, dist_zero_right] using hz_up,
        by simpa [Metric.mem_closedBall, dist_zero_right] using hz_lo.not_ge⟩
    have hvol_Fann : (F_ann.card : ℝ≥0∞) * ν (Metric.ball (0 : E) (δ / 2)) ≤
        ν (Metric.ball (0 : E) b) - ν (Metric.ball (0 : E) a) := by
      rw [show (F_ann.card : ℝ≥0∞) * ν (Metric.ball (0 : E) (δ / 2)) =
          ν (⋃ y ∈ F_ann, Metric.ball y (δ / 2)) by
        rw [measure_biUnion_finset hdisj_ann (fun _ _ ↦ measurableSet_ball)]
        simp_rw [ν.addHaar_ball_center _ (δ / 2), Finset.sum_const, nsmul_eq_mul]]
      refine (measure_mono hsub_ann).trans ?_
      rw [measure_sdiff (Metric.closedBall_subset_ball hab)
        measurableSet_closedBall.nullMeasurableSet measure_closedBall_lt_top.ne]
      exact tsub_le_tsub_left (measure_mono Metric.ball_subset_closedBall) _
    have hvol_real : (F_ann.card : ℝ) * (δ / 2) ^ d * (ν (Metric.ball (0 : E) 1)).toReal ≤
        (b ^ d - a ^ d) * (ν (Metric.ball (0 : E) 1)).toReal := by
      have hle_tr := ENNReal.toReal_mono (ENNReal.sub_ne_top measure_ball_lt_top.ne) hvol_Fann
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_sub_of_le (measure_mono (Metric.ball_subset_ball hab.le))
          measure_ball_lt_top.ne,
        ν.addHaar_ball_of_pos _ (half_pos hδ.pos), ν.addHaar_ball_of_pos _ ha_pos,
        ν.addHaar_ball_of_pos _ (ha_pos.trans hab),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg (half_pos hδ.pos).le _),
        ENNReal.toReal_ofReal (pow_nonneg ha_pos.le _),
        ENNReal.toReal_ofReal (pow_nonneg (ha_pos.trans hab).le _)] at hle_tr
      linarith
    have hFann_le : (F_ann.card : ℝ) ≤ (δ / 2) ^ (-(d : ℝ)) * d * (s' + δ) * b ^ (d - 1) := by
      have hdiff := annulus_volume_diff_le a b ha_pos.le hab.le d
      rw [show b - a = s' + δ by dsimp [a, b]; ring] at hdiff
      refine ((le_div_iff₀ (pow_pos (half_pos hδ.pos) d)).mpr
        ((le_of_mul_le_mul_right (by linarith [hvol_real]) hpos_1_real).trans hdiff)).trans_eq ?_
      rw [div_eq_mul_inv, ← Real.rpow_natCast (δ / 2) d,
        ← Real.rpow_neg (half_pos hδ.pos).le]; ring
    have hnum_le : (∑' l : ↥(Λ ∩ Metric.ball (0 : E) r),
        (((Λ \ Metric.ball (0 : E) r) ∩ Metric.ball l.1 s).ncard : ℝ)) ≤
        C_num * (r + δ / 2) ^ (d - 1) :=
      hsum_le_Fann.trans ((mul_le_mul_of_nonneg_left hFann_le (Nat.cast_nonneg _)).trans_eq
        (by dsimp [C_num, b]; ring))
    have hCnum_nonneg : 0 ≤ C_num := mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg (half_pos hδ.pos).le _)) (Nat.cast_nonneg _))
      (by linarith [hδ.pos, le_max_right s 0])
    have hcard_ge' : (r - R) ^ d / R ^ d ≤ ((Λ ∩ Metric.ball (0 : E) r).ncard : ℝ) := by
      simpa [div_pow] using hcard_ge
    exact (div_le_div₀ (mul_nonneg hCnum_nonneg (pow_nonneg (by linarith [hrR, hR, hδ.pos]) _))
      hnum_le (div_pos (pow_pos (sub_pos.mpr hrR) d) (pow_pos hR d)) hcard_ge').trans_eq
      (by rw [div_eq_mul_inv, inv_div]; ring)
  refine squeeze_zero_norm' (eventually_atTop.mpr ⟨r₀, h_bound⟩) ?_
  have hrew : (fun r : ℝ ↦ C_num * R ^ d * ((1 + (δ / 2) / r) ^ (d - 1) / (1 - R / r) ^ d) * r⁻¹)
      =ᶠ[atTop] fun r : ℝ ↦ C_num * R ^ d * (r + δ / 2) ^ (d - 1) / (r - R) ^ d := by
    filter_upwards [eventually_gt_atTop (max 0 R)] with r hr
    have hr0 : r ≠ 0 := ((le_max_left 0 R).trans_lt hr).ne'
    have hsub_ne : 1 - R / r ≠ 0 := by
      have : R / r < 1 := (div_lt_one ((le_max_left 0 R).trans_lt hr)).mpr
        ((le_max_right 0 R).trans_lt hr)
      linarith
    have hpow_d : r ^ d = r ^ (d - 1) * r := by
      conv_lhs => rw [show d = (d - 1) + 1 from (Nat.sub_add_cancel hd_pos).symm, pow_succ]
    rw [show r + δ / 2 = r * (1 + (δ / 2) / r) by field_simp,
      show r - R = r * (1 - R / r) by field_simp, mul_pow, mul_pow, hpow_d]
    field_simp [hr0, hsub_ne]
  refine Tendsto.congr' hrew ?_
  have h_num : Tendsto (fun r : ℝ ↦ (1 + (δ / 2) / r) ^ (d - 1)) atTop (𝓝 1) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := δ / 2)).div_atTop tendsto_id)).pow (d - 1))
  have h_den : Tendsto (fun r : ℝ ↦ (1 - R / r) ^ d) atTop (𝓝 1) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := R)).div_atTop tendsto_id)).pow d)
  simpa using ((tendsto_const_nhds.mul (h_num.div h_den one_ne_zero)).mul tendsto_inv_atTop_zero)

end DiscreteAndRelativelyDense

end Papers.arxiv_1904_12262
