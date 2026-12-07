module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Wallis, "Subrearrangement-invariant
   function spaces", arXiv:1903.04009v2, https://arxiv.org/abs/1903.04009v2. Original paper
   copyright (c) 2019-2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Order.CompleteLatticeIntervals
public import Papers.arxiv_1903_04009.MeasureIso

import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Order.IntermediateValue

/-!
# Initial Segments, $\mathbb{MO}$-Isomorphism Classification, and Ryff's Lemma

Continuation of the measure-theoretic appendix of Ben Wallis, *"Subrearrangement-invariant
function spaces"* (`arXiv:1903.04009v2`), proved under standard Lean axioms:

- `IsInitialSegment`, `exists_initialSegment_measure_eq`,
  `exists_initialSegment_measure_eq_ereal` (`Proposition 5.3`).
- `moTransformation`, `moTransformationExt`, `moTransformation_measurePreserving` (`Lemma 5.4`).
- `exists_null_moIso_Icc`, `exists_null_moIso_Icc_ereal`, `exists_null_moIso_Ioo`,
  `exists_null_moIso_posReal` (`Proposition 3.8`).
- `exists_measureIso_supp_of_equimeasurable_tendsto_zero` (`Proposition 5.5`).
-/

public section

open Set Function Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1903_04009

/-! ### Initial Segments of Prescribed Measure (`Proposition 5.3`) -/

/-- An initial segment `S` of a totally ordered set `E`. -/
def IsInitialSegment {α : Type*} [LinearOrder α] (S E : Set α) : Prop :=
  S ⊆ E ∧ ∀ x ∈ S, ∀ y ∈ E \ S, x < y

theorem isInitialSegment_def {α : Type*} [LinearOrder α] (S E : Set α) :
    IsInitialSegment S E ↔ S ⊆ E ∧ ∀ x ∈ S, ∀ y ∈ E \ S, x < y := Iff.rfl

theorem isInitialSegment_iff_forall_le {α : Type*} [LinearOrder α] (S E : Set α) :
    IsInitialSegment S E ↔ S ⊆ E ∧ ∀ x ∈ S, ∀ y ∈ E, y ≤ x → y ∈ S :=
  ⟨fun ⟨hSE, hlt⟩ => ⟨hSE, fun x hx y hy hyx =>
      by_contra fun hyS => absurd (hlt x hx y ⟨hy, hyS⟩) (not_lt.mpr hyx)⟩,
    fun ⟨hSE, hle⟩ => ⟨hSE, fun x hx y hy =>
      by_contra fun hle' => hy.2 (hle x hx y hy.1 (le_of_not_gt hle'))⟩⟩

theorem IsInitialSegment.subset {α : Type*} [LinearOrder α] {S E : Set α}
    (h : IsInitialSegment S E) : S ⊆ E := h.1

theorem IsInitialSegment.lt_of_mem_of_mem_diff {α : Type*} [LinearOrder α] {S E : Set α}
    (h : IsInitialSegment S E) {x y : α} (hx : x ∈ S) (hy : y ∈ E \ S) : x < y := h.2 x hx y hy

theorem IsInitialSegment.mem_of_le {α : Type*} [LinearOrder α] {S E : Set α}
    (h : IsInitialSegment S E) {x y : α} (hx : x ∈ S) (hy : y ∈ E) (hyx : y ≤ x) : y ∈ S :=
  (isInitialSegment_iff_forall_le S E).1 h |>.2 x hx y hy hyx

theorem IsInitialSegment.inter_Iic {α : Type*} [LinearOrder α] (E : Set α) (a : α) :
    IsInitialSegment (E ∩ Iic a) E :=
  ⟨inter_subset_left, fun _ hx _ hy => lt_of_le_of_lt hx.2 (lt_of_not_ge fun h => hy.2 ⟨hy.1, h⟩)⟩

theorem IsInitialSegment.empty {α : Type*} [LinearOrder α] (E : Set α) :
    IsInitialSegment ∅ E := ⟨empty_subset E, fun _ hx => False.elim hx⟩

theorem IsInitialSegment.self {α : Type*} [LinearOrder α] (E : Set α) :
    IsInitialSegment E E := ⟨Subset.rfl, fun _ _ _ hy => False.elim (hy.2 hy.1)⟩

private lemma measureReal_mono' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} (hst : s ⊆ t) (ht : μ t ≠ ∞) : μ.real s ≤ μ.real t :=
  ENNReal.toReal_mono ht (measure_mono hst)

private lemma measurePreserving_of_fun {α β : Type*}
    {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μα : @Measure α mα} {μβ : @Measure β mβ}
    (f : α → β) (h_meas : ∀ A : Set β, @MeasurableSet β mβ A → @MeasurableSet α mα (f ⁻¹' A))
    (h_vol : ∀ A : Set β, @MeasurableSet β mβ A → μα (f ⁻¹' A) = μβ A) :
    @MeasurePreserving α β mα mβ f μα μβ :=
  @MeasurePreserving.mk α β mα mβ f μα μβ h_meas <| @Measure.ext β mβ _ _ fun A hA => by
    rw [@Measure.map_apply α β mα mβ μα f h_meas A hA, h_vol A hA]

private lemma lebesgueSubMeasure_mp {A B : Set ℝ}
    (hA : NullMeasurableSet A volume) (hB : NullMeasurableSet B volume)
    (m : LebesgueSub A → LebesgueSub B)
    (h_meas : ∀ U : Set (LebesgueSub B), NullMeasurableSet (LebesgueSub.val '' U) volume →
      NullMeasurableSet (LebesgueSub.val '' (m ⁻¹' U)) volume)
    (h_vol : ∀ U : Set (LebesgueSub B),
      volume (LebesgueSub.val '' (m ⁻¹' U)) = volume (LebesgueSub.val '' U)) :
    MeasurePreserving m (lebesgueSubMeasure A) (lebesgueSubMeasure B) :=
  measurePreserving_of_fun m
    (fun U hU => (measurableSet_lebesgueSub_iff hA).2
      (h_meas U ((measurableSet_lebesgueSub_iff hB).1 hU)))
    (fun U _ => by rw [lebesgueSubMeasure_apply hA, lebesgueSubMeasure_apply hB, h_vol U])

private noncomputable def realCumulMeasure (E : Set ℝ) (x : ℝ) : ℝ := volume.real (E ∩ Iic x)

private lemma realCumulMeasure_monotone {E : Set ℝ} (hE_fin : volume E < ⊤) :
    Monotone (realCumulMeasure E) := fun _ _ hxy =>
  measureReal_mono' (inter_subset_inter_right E (Iic_subset_Iic.2 hxy))
    ((measure_mono inter_subset_left).trans_lt hE_fin).ne

private lemma volume_inter_Iic_eq_add {E : Set ℝ} (hE : NullMeasurableSet E)
    {y x : ℝ} (hyx : y ≤ x) : volume (E ∩ Iic x) = volume (E ∩ Iic y) + volume (E ∩ Ioc y x) := by
  have h_u : (E ∩ Iic y) ∪ (E ∩ Ioc y x) = E ∩ Iic x := by
    ext z; simp only [mem_union, mem_inter_iff, mem_Iic, mem_Ioc]
    refine ⟨fun h => h.elim (fun ⟨hz, hzy⟩ => ⟨hz, hzy.trans hyx⟩) (fun ⟨hz, _, hzx⟩ => ⟨hz, hzx⟩),
      fun ⟨hz, hzx⟩ => (le_or_gt z y).imp (fun h => ⟨hz, h⟩) (fun h => ⟨hz, h, hzx⟩)⟩
  have h_disj : Disjoint (E ∩ Iic y) (E ∩ Ioc y x) := disjoint_iff.2 (by
    ext z; simp only [mem_inter_iff, mem_Iic, mem_Ioc, bot_eq_empty, mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, h1⟩, _, h2, _⟩; linarith)
  rw [← h_u, measure_union₀ (hE.inter measurableSet_Ioc.nullMeasurableSet) h_disj.aedisjoint]

private lemma realCumulMeasure_lipschitz {E : Set ℝ} (hE : NullMeasurableSet E)
    (hE_fin : volume E < ⊤) : LipschitzWith 1 (realCumulMeasure E) := by
  refine LipschitzWith.of_le_add_mul 1 fun x y => ?_; rw [NNReal.coe_one, one_mul]
  rcases le_total x y with hxy | hyx
  · have := realCumulMeasure_monotone hE_fin hxy; have : 0 ≤ dist x y := dist_nonneg; linarith
  · have hf1 := ((measure_mono (inter_subset_left : E ∩ Iic y ⊆ E)).trans_lt hE_fin).ne
    have hf2 := ((measure_mono (inter_subset_left : E ∩ Ioc y x ⊆ E)).trans_lt hE_fin).ne
    have h_real : realCumulMeasure E x = realCumulMeasure E y + volume.real (E ∩ Ioc y x) := by
      simp only [realCumulMeasure, measureReal_def, volume_inter_Iic_eq_add hE hyx,
        ENNReal.toReal_add hf1 hf2]
    have h_le : volume.real (E ∩ Ioc y x) ≤ x - y :=
      (measureReal_mono' inter_subset_right measure_Ioc_lt_top.ne).trans_eq
        (by simp [measureReal_def, Real.volume_Ioc, hyx])
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hyx)]; linarith

private lemma realCumulMeasure_tendsto_neg_nat {E : Set ℝ} (hE : NullMeasurableSet E)
    (hE_fin : volume E < ⊤) : Tendsto (fun n : ℕ => realCumulMeasure E (-(n : ℝ))) atTop (𝓝 0) := by
  let s : ℕ → Set ℝ := fun n => E ∩ Iic (-(n : ℝ))
  have hs_inter : (⋂ n : ℕ, s n) = ∅ := by
    ext z; simp only [mem_iInter, mem_inter_iff, mem_Iic, mem_empty_iff_false, iff_false,
      not_forall, not_and, not_le, s]
    obtain ⟨n, hn⟩ := exists_nat_gt (-z); exact ⟨n, fun _ => by linarith⟩
  have h_tend :=
    tendsto_measure_iInter_atTop (fun n => hE.inter measurableSet_Iic.nullMeasurableSet)
      (fun _ _ hnm =>
        inter_subset_inter_right E (Iic_subset_Iic.2 (neg_le_neg (Nat.cast_le.2 hnm))))
      ⟨0, ((measure_mono inter_subset_left).trans_lt hE_fin).ne⟩
  rw [hs_inter, measure_empty] at h_tend
  change Tendsto (fun n : ℕ => volume (s n)) atTop (𝓝 0) at h_tend
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h_tend

private lemma realCumulMeasure_tendsto_nat {E : Set ℝ} (hE_fin : volume E < ⊤) :
    Tendsto (fun n : ℕ => realCumulMeasure E (n : ℝ)) atTop (𝓝 (volume.real E)) := by
  let s : ℕ → Set ℝ := fun n => E ∩ Iic (n : ℝ)
  have hs_mono : Monotone s :=
    fun _ _ hnm => inter_subset_inter_right E (Iic_subset_Iic.2 (Nat.cast_le.2 hnm))
  have hs_union : (⋃ n : ℕ, s n) = E := by
    ext z; simp only [mem_iUnion, mem_inter_iff, mem_Iic, s]
    exact ⟨fun ⟨_, hz, _⟩ => hz, fun hz => let ⟨n, hn⟩ := exists_nat_ge z; ⟨n, hz, hn⟩⟩
  have h_tend : Tendsto (fun n : ℕ => volume (s n)) atTop (𝓝 (volume E)) := by
    rw [← hs_union, hs_mono.measure_iUnion]
    exact tendsto_atTop_iSup fun _ _ hnm => measure_mono (hs_mono hnm)
  exact (ENNReal.tendsto_toReal hE_fin.ne).comp h_tend

/-- Every Lebesgue-measurable subset `E : Set ℝ` of finite measure admits a Lebesgue-measurable
initial segment of any prescribed measure `t ≤ volume E` (`Proposition 5.3`). -/
theorem exists_initialSegment_measure_eq {E : Set ℝ} (hE : NullMeasurableSet E volume)
    (hE_fin : volume E < ⊤) {t : ℝ≥0∞} (ht : t ≤ volume E) :
    ∃ S : Set ℝ, NullMeasurableSet S volume ∧ IsInitialSegment S E ∧ volume S = t := by
  by_cases h0 : t = 0
  · rw [h0]; exact ⟨∅, nullMeasurableSet_empty, IsInitialSegment.empty E, measure_empty⟩
  by_cases ht_eq : t = volume E
  · rw [ht_eq]; exact ⟨E, hE, IsInitialSegment.self E, rfl⟩
  have ht_pos : 0 < t := pos_iff_ne_zero.2 h0
  have ht_lt : t < volume E := lt_of_le_of_ne ht ht_eq
  have ht_fin : t ≠ ∞ := (ht_lt.trans hE_fin).ne
  obtain ⟨n₁, hn₁⟩ := ((realCumulMeasure_tendsto_neg_nat hE hE_fin).eventually
    (gt_mem_nhds (ENNReal.toReal_pos ht_pos.ne' ht_fin))).exists
  obtain ⟨n₂, hn₂⟩ := ((realCumulMeasure_tendsto_nat hE_fin).eventually
    (lt_mem_nhds ((ENNReal.toReal_lt_toReal ht_fin hE_fin.ne).2 ht_lt))).exists
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith : -(n₁ : ℝ) ≤ (n₂ : ℝ))
    (realCumulMeasure_lipschitz hE hE_fin).continuous.continuousOn ⟨hn₁.le, hn₂.le⟩
  refine ⟨E ∩ Iic x, hE.inter measurableSet_Iic.nullMeasurableSet,
    IsInitialSegment.inter_Iic E x, ?_⟩
  have h_sub_fin := ((measure_mono (inter_subset_left : E ∩ Iic x ⊆ E)).trans_lt hE_fin).ne
  rw [← ENNReal.ofReal_toReal h_sub_fin, ← ENNReal.ofReal_toReal ht_fin]
  exact congrArg ENNReal.ofReal hx

/-- Every Lebesgue-measurable subset `E : Set EReal` of finite measure admits a Lebesgue-measurable
initial segment of any prescribed measure `t ≤ erealMeasure E`
(`Proposition 5.3`). -/
theorem exists_initialSegment_measure_eq_ereal {E : Set EReal}
    (hE : @MeasurableSet EReal erealMeasurableSpace E) (hE_fin : erealMeasure E < ⊤)
    {t : ℝ≥0∞} (ht : t ≤ erealMeasure E) :
    ∃ S : Set EReal, @MeasurableSet EReal erealMeasurableSpace S ∧
      IsInitialSegment S E ∧ erealMeasure S = t := by
  let E' : Set ℝ := ((↑) : ℝ → EReal) ⁻¹' E
  have hE' : NullMeasurableSet E' := measurableSet_erealMeasurableSpace_iff.1 hE
  have hE'_vol : volume E' = erealMeasure E := (erealMeasure_apply hE).symm
  obtain ⟨S', hS'_mble, hS'_seg, hS'_vol⟩ :=
    exists_initialSegment_measure_eq hE' (hE'_vol ▸ hE_fin) (hE'_vol ▸ ht)
  let S : Set EReal := (((↑) : ℝ → EReal) '' S') ∪ (E ∩ {⊥})
  have h_pre_S : ((↑) : ℝ → EReal) ⁻¹' S = S' := by
    ext r; simp only [S, preimage_union, preimage_image_eq _ EReal.coe_injective, preimage_inter,
      mem_union, mem_inter_iff, mem_preimage, mem_singleton_iff, EReal.coe_ne_bot, and_false,
      or_false]
  have hS_mble : @MeasurableSet EReal erealMeasurableSpace S := by
    rw [measurableSet_erealMeasurableSpace_iff, h_pre_S]; exact hS'_mble
  refine ⟨S, hS_mble, ⟨?_, ?_⟩, ?_⟩
  · rintro z (⟨r, hr, rfl⟩ | ⟨hzE, _⟩) <;> [exact hS'_seg.subset hr; exact hzE]
  · intro x hx y hy
    have hy_ne_bot : y ≠ ⊥ := fun h => hy.2 (Or.inr ⟨hy.1, h⟩)
    rcases hx with ⟨r, hr, rfl⟩ | ⟨_, hx_bot⟩
    · by_cases hy_top : y = ⊤
      · rw [hy_top]; exact EReal.coe_lt_top r
      · have hy_eq : (y.toReal : EReal) = y := EReal.coe_toReal hy_top hy_ne_bot
        rw [← hy_eq, EReal.coe_lt_coe_iff]
        exact hS'_seg.lt_of_mem_of_mem_diff hr ⟨by simpa [E', mem_preimage, hy_eq] using hy.1,
          fun h => hy.2 (Or.inl ⟨y.toReal, h, hy_eq⟩)⟩
    · rw [hx_bot]; exact bot_lt_iff_ne_bot.mpr hy_ne_bot
  · rw [erealMeasure_apply hS_mble, h_pre_S, hS'_vol]

/-! ### Monotone Measure-Preserving Transformation (`Lemma 5.4`) -/

/-- Given a finite-measure subset `E : Set ℝ` and initial segments `E_t` of `E` of measure `t`,
`moTransformation` maps `x : LebesgueSub E` to
`inf {t ∈ [0, volume.real E] | x.val ∈ E_t t}` (`Lemma 5.4`). -/
noncomputable def moTransformation {E : Set ℝ} (_hE_fin : volume E < ⊤)
    (E_t : Icc (0 : ℝ) (volume.real E) → Set ℝ) (x : LebesgueSub E) :
    LebesgueSub (Icc (0 : ℝ) (volume.real E)) :=
  have : Fact (0 ≤ volume.real E) := ⟨ENNReal.toReal_nonneg⟩
  let val := sInf {t : Icc (0 : ℝ) (volume.real E) | x.val ∈ E_t t}
  ⟨val.1, val.2⟩

theorem moTransformation_coe_eq {E : Set ℝ} (_hE : NullMeasurableSet E volume)
    (hE_fin : volume E < ⊤) (E_t : Icc (0 : ℝ) (volume.real E) → Set ℝ)
    (h_seg : ∀ t, IsInitialSegment (E_t t) E)
    (h_vol : ∀ t, volume (E_t t) = ENNReal.ofReal t.1) (x : LebesgueSub E) :
    (moTransformation hE_fin E_t x : ℝ) = volume.real (E ∩ Iic x.val) := by
  have : Fact (0 ≤ volume.real E) := ⟨ENNReal.toReal_nonneg⟩
  let b := volume.real E; let L := volume.real (E ∩ Iic x.val)
  have hL_nonneg : 0 ≤ L := ENNReal.toReal_nonneg
  let L_sub : Icc (0 : ℝ) b := ⟨L, hL_nonneg, measureReal_mono' inter_subset_left hE_fin.ne⟩
  let S : Set (Icc (0 : ℝ) b) := {t : Icc (0 : ℝ) b | x.val ∈ E_t t}
  have h_lb : ∀ t ∈ S, L_sub ≤ t := by
    intro t ht; change L ≤ t.1; by_contra hlt
    have h_meas_le : volume (E ∩ Iic x.val) ≤ volume (E_t t) :=
      measure_mono fun y ⟨hyE, hyx⟩ => (h_seg t).mem_of_le ht hyE hyx
    rw [h_vol t] at h_meas_le
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_meas_le
    rw [ENNReal.toReal_ofReal t.2.1] at h1; exact hlt h1
  have h_eq : sInf S = L_sub := by
    refine le_antisymm ?_ (le_sInf h_lb); by_contra hlt
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (Subtype.coe_lt_coe.2 (lt_of_not_ge hlt))
    have hq_mem : (q : ℝ) ∈ Icc (0 : ℝ) b :=
      ⟨hL_nonneg.trans hq1.le, hq2.le.trans (sInf S).2.2⟩
    let q_sub : Icc (0 : ℝ) b := ⟨(q : ℝ), hq_mem⟩
    have hq_in_S : q_sub ∈ S := by
      change x.val ∈ E_t q_sub; by_contra hx_not
      have h_meas_le : volume (E_t q_sub) ≤ volume (E ∩ Iic x.val) := measure_mono fun y hy =>
        ⟨(h_seg q_sub).subset hy, ((h_seg q_sub).lt_of_mem_of_mem_diff hy ⟨x.mem, hx_not⟩).le⟩
      rw [h_vol q_sub] at h_meas_le
      have h1 := ENNReal.toReal_mono
        ((measure_mono (inter_subset_left : E ∩ Iic x.val ⊆ E)).trans_lt hE_fin).ne h_meas_le
      change (ENNReal.ofReal (q : ℝ)).toReal ≤ L at h1
      rw [ENNReal.toReal_ofReal hq_mem.1] at h1; exact absurd h1 (not_le.mpr hq1)
    exact absurd (sInf_le hq_in_S) (not_le.mpr hq2)
  exact congrArg Subtype.val h_eq

theorem moTransformation_monotone {E : Set ℝ} (hE : NullMeasurableSet E volume)
    (hE_fin : volume E < ⊤) (E_t : Icc (0 : ℝ) (volume.real E) → Set ℝ)
    (h_seg : ∀ t, IsInitialSegment (E_t t) E) (h_vol : ∀ t, volume (E_t t) = ENNReal.ofReal t.1) :
    Monotone (moTransformation hE_fin E_t) := fun x y hxy => by
  rw [← LebesgueSub.coe_le_coe, moTransformation_coe_eq hE hE_fin E_t h_seg h_vol x,
    moTransformation_coe_eq hE hE_fin E_t h_seg h_vol y]
  exact realCumulMeasure_monotone hE_fin hxy

private lemma volume_realCumulMeasure_eq_zero {E : Set ℝ} (hE : NullMeasurableSet E)
    (hE_fin : volume E < ⊤) (t : ℝ) : volume {x ∈ E | realCumulMeasure E x = t} = 0 := by
  let S : Set ℝ := {x ∈ E | realCumulMeasure E x = t}
  have hS_Icc : ∀ u v : ℝ, u ∈ S → v ∈ S → volume (S ∩ Icc u v) = 0 := by
    intro u v hu hv; rcases le_or_gt u v with huv | hvu
    · have hfu := ((measure_mono (inter_subset_left : E ∩ Iic u ⊆ E)).trans_lt hE_fin).ne
      have hfv := ((measure_mono (inter_subset_left : E ∩ Iic v ⊆ E)).trans_lt hE_fin).ne
      have h_eq_uv : volume (E ∩ Iic u) = volume (E ∩ Iic v) := by
        rw [← ENNReal.ofReal_toReal hfu, ← ENNReal.ofReal_toReal hfv]
        change ENNReal.ofReal (realCumulMeasure E u) = ENNReal.ofReal (realCumulMeasure E v)
        rw [hu.2, hv.2]
      have h_vol := volume_inter_Iic_eq_add hE huv; rw [← h_eq_uv] at h_vol
      have h_Ioc_zero : volume (E ∩ Ioc u v) = 0 := by
        have h := congrArg (· - volume (E ∩ Iic u)) h_vol
        rwa [tsub_self, ENNReal.add_sub_cancel_left hfu, eq_comm] at h
      have h_sub : S ∩ Icc u v ⊆ {u} ∪ (E ∩ Ioc u v) := by
        rintro z ⟨⟨hzE, _⟩, huz, hzv⟩
        rcases eq_or_lt_of_le huz with rfl | huz'
        · exact Or.inl rfl
        · exact Or.inr ⟨hzE, huz', hzv⟩
      have h_un : volume ({u} ∪ (E ∩ Ioc u v)) = 0 :=
        le_antisymm ((measure_union_le {u} (E ∩ Ioc u v)).trans
          (by rw [measure_singleton, h_Ioc_zero, add_zero])) bot_le
      exact measure_mono_null h_sub h_un
    · rw [Icc_eq_empty_of_lt hvu, inter_empty, measure_empty]
  have hS_bd : ∀ n : ℕ, volume (S ∩ Icc (-(n : ℝ)) (n : ℝ)) = 0 := by
    intro n; let S_n := S ∩ Icc (-(n : ℝ)) (n : ℝ)
    rcases eq_empty_or_nonempty S_n with h_emp | h_ne
    · change volume S_n = 0; rw [h_emp, measure_empty]
    · have h_bddB : BddBelow S_n := ⟨-(n : ℝ), fun _ hy => hy.2.1⟩
      have h_bddA : BddAbove S_n := ⟨(n : ℝ), fun _ hy => hy.2.2⟩
      let a := sInf S_n; let b := sSup S_n
      choose u huS hu_lt using fun k : ℕ =>
        exists_lt_of_csInf_lt h_ne (lt_add_of_pos_right a (by positivity : (0 : ℝ) < 1 / (k + 1)))
      choose v hvS hv_lt using fun k : ℕ =>
        exists_lt_of_lt_csSup h_ne (sub_lt_self b (by positivity : (0 : ℝ) < 1 / (k + 1)))
      have h_sub : S_n ⊆ ({a, b} : Set ℝ) ∪ ⋃ k : ℕ, (S ∩ Icc (u k) (v k)) := by
        intro y hy
        rcases eq_or_lt_of_le (csInf_le h_bddB hy) with rfl | hay'
        · exact Or.inl (Or.inl rfl)
        · rcases eq_or_lt_of_le (le_csSup h_bddA hy) with rfl | hyb'
          · exact Or.inl (Or.inr rfl)
          · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min (sub_pos.mpr hay') (sub_pos.mpr hyb'))
            exact Or.inr (mem_iUnion.2 ⟨k, hy.1,
              by linarith [hu_lt k, lt_of_lt_of_le hk (min_le_left _ _)],
              by linarith [hv_lt k, lt_of_lt_of_le hk (min_le_right _ _)]⟩)
      have hab_zero : volume ({a, b} : Set ℝ) = 0 :=
        le_antisymm ((measure_union_le {a} {b}).trans (by simp)) bot_le
      refine measure_mono_null h_sub (le_antisymm ((measure_union_le _ _).trans ?_) bot_le)
      rw [hab_zero, zero_add]
      exact (measure_iUnion_null fun k => hS_Icc (u k) (v k) (huS k).1 (hvS k).1).le
  have hS_eq : S = ⋃ n : ℕ, (S ∩ Icc (-(n : ℝ)) (n : ℝ)) := by
    ext y; simp only [mem_iUnion, mem_inter_iff, mem_Icc]
    refine ⟨fun hy => ?_, fun ⟨_, hy, _⟩ => hy⟩
    obtain ⟨n, hn⟩ := exists_nat_ge |y|; exact ⟨n, hy, neg_le_of_abs_le hn, le_of_abs_le hn⟩
  change volume S = 0; rw [hS_eq]; exact measure_iUnion_null hS_bd

private lemma measurePreserving_lebesgueSubMeasure_of_borel {E F : Set ℝ}
    (hE : NullMeasurableSet E) (hF : NullMeasurableSet F) (f : LebesgueSub E → LebesgueSub F)
    (hf : ∀ B : Set ℝ, MeasurableSet B →
      MeasurableSet (f ⁻¹' (LebesgueSub.val ⁻¹' B)) ∧
        lebesgueSubMeasure E (f ⁻¹' (LebesgueSub.val ⁻¹' B)) = volume (B ∩ F)) :
    MeasurePreserving f (lebesgueSubMeasure E) (lebesgueSubMeasure F) := by
  have h_approx : ∀ A : Set (LebesgueSub F), MeasurableSet A →
      MeasurableSet (f ⁻¹' A) ∧ lebesgueSubMeasure E (f ⁻¹' A) = lebesgueSubMeasure F A := by
    intro A hA; have hA_null := (measurableSet_lebesgueSub_iff hF).1 hA
    let C := toMeasurable volume (LebesgueSub.val '' A)
    let N := toMeasurable volume (C \ LebesgueSub.val '' A)
    have hCA_zero : volume (C \ LebesgueSub.val '' A) = 0 :=
      (ae_eq_set.1 hA_null.toMeasurable_ae_eq).1
    have hN_zero : volume N = 0 := (measure_toMeasurable _).trans hCA_zero
    have h_sub_C : f ⁻¹' A ⊆ f ⁻¹' (LebesgueSub.val ⁻¹' C) :=
      preimage_mono fun y hy => subset_toMeasurable volume _ ⟨y, hy, rfl⟩
    have h_diff_N : f ⁻¹' (LebesgueSub.val ⁻¹' C) \ f ⁻¹' A ⊆ f ⁻¹' (LebesgueSub.val ⁻¹' N) := by
      rintro x ⟨hxC, hxA⟩; refine subset_toMeasurable volume _ ⟨hxC, ?_⟩; rintro ⟨y, hyA, hyx⟩
      exact hxA (show f x ∈ A by convert hyA; exact LebesgueSub.ext hyx.symm)
    have h_diff_zero : lebesgueSubMeasure E (f ⁻¹' (LebesgueSub.val ⁻¹' C) \ f ⁻¹' A) = 0 :=
      measure_mono_null h_diff_N <| by
        rw [(hf N (measurableSet_toMeasurable volume _)).2]
        exact measure_mono_null inter_subset_left hN_zero
    have h_diff_mble : MeasurableSet (f ⁻¹' (LebesgueSub.val ⁻¹' C) \ f ⁻¹' A) := by
      rw [measurableSet_lebesgueSub_iff hE]
      exact NullMeasurableSet.of_null (by rwa [← lebesgueSubMeasure_apply hE])
    have h_mble_A : MeasurableSet (f ⁻¹' A) := by
      rw [← sdiff_sdiff_eq_self h_sub_C]
      exact (hf C (measurableSet_toMeasurable volume _)).1.diff h_diff_mble
    refine ⟨h_mble_A, ?_⟩
    have h_lhs : lebesgueSubMeasure E (f ⁻¹' A) = volume (C ∩ F) := by
      have h_m_u : lebesgueSubMeasure E (f ⁻¹' (LebesgueSub.val ⁻¹' C)) =
          lebesgueSubMeasure E (f ⁻¹' A) +
            lebesgueSubMeasure E (f ⁻¹' (LebesgueSub.val ⁻¹' C) \ f ⁻¹' A) := by
        nth_rw 1 [← union_sdiff_cancel h_sub_C]
        exact measure_union₀ h_diff_mble.nullMeasurableSet disjoint_sdiff_self_right.aedisjoint
      rw [h_diff_zero, add_zero] at h_m_u
      rw [← h_m_u, (hf C (measurableSet_toMeasurable volume _)).2]
    have h_rhs : lebesgueSubMeasure F A = volume (C ∩ F) := by
      rw [lebesgueSubMeasure_apply hF]
      have h_sub_CF : LebesgueSub.val '' A ⊆ C ∩ F :=
        subset_inter (subset_toMeasurable volume _)
          (fun _ ⟨y, _, hy⟩ => hy ▸ y.mem)
      have h_diff_CF : volume ((C ∩ F) \ LebesgueSub.val '' A) = 0 :=
        measure_mono_null (sdiff_subset_sdiff_left inter_subset_left) hCA_zero
      have h_m_u : volume (C ∩ F) =
          volume (LebesgueSub.val '' A) + volume ((C ∩ F) \ LebesgueSub.val '' A) := by
        nth_rw 1 [← union_sdiff_cancel h_sub_CF]
        exact measure_union₀ (NullMeasurableSet.of_null h_diff_CF)
          disjoint_sdiff_self_right.aedisjoint
      rw [h_diff_CF, add_zero] at h_m_u; exact h_m_u.symm
    exact h_lhs.trans h_rhs.symm
  refine ⟨fun A hA => (h_approx A hA).1, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply (fun B hB => (h_approx B hB).1) hA, (h_approx A hA).2]

theorem moTransformation_measurePreserving {E : Set ℝ} (hE : NullMeasurableSet E volume)
    (hE_fin : volume E < ⊤) (E_t : Icc (0 : ℝ) (volume.real E) → Set ℝ)
    (h_seg : ∀ t, IsInitialSegment (E_t t) E) (_h_meas : ∀ t, NullMeasurableSet (E_t t) volume)
    (h_vol : ∀ t, volume (E_t t) = ENNReal.ofReal t.1) :
    MeasurePreserving (moTransformation hE_fin E_t)
      (lebesgueSubMeasure E) (lebesgueSubMeasure (Icc (0 : ℝ) (volume.real E))) := by
  let b := volume.real E; let I := Icc (0 : ℝ) b
  have hI : NullMeasurableSet I := measurableSet_Icc.nullMeasurableSet
  let m := moTransformation hE_fin E_t; let M := realCumulMeasure E
  have hm_coe : ∀ x : LebesgueSub E, (m x : ℝ) = M x.val :=
    moTransformation_coe_eq hE hE_fin E_t h_seg h_vol
  have hM_meas : Measurable M := (realCumulMeasure_lipschitz hE hE_fin).continuous.measurable
  have hm_real_meas : Measurable (fun x : LebesgueSub E => (m x : ℝ)) := by
    rw [show (fun x : LebesgueSub E => (m x : ℝ)) = M ∘ LebesgueSub.val from funext hm_coe]
    intro B hB
    rw [measurableSet_lebesgueSub_iff hE, preimage_comp]
    have himg : (LebesgueSub.val '' (LebesgueSub.val ⁻¹' (M ⁻¹' B) : Set (LebesgueSub E)) :
        Set ℝ) = E ∩ M ⁻¹' B := by
      ext r
      exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨x.mem, hx⟩, fun ⟨hrE, hrB⟩ => ⟨⟨r, hrE⟩, hrB, rfl⟩⟩
    rw [himg]
    exact hE.inter (hM_meas hB).nullMeasurableSet
  let μ₁ : Measure ℝ := Measure.map (fun x : LebesgueSub E => (m x : ℝ)) (lebesgueSubMeasure E)
  let μ₂ : Measure ℝ := volume.restrict I
  have h_finite_μ₁ : IsFiniteMeasure μ₁ := ⟨by
    rw [Measure.map_apply hm_real_meas MeasurableSet.univ, preimage_univ,
      lebesgueSubMeasure_apply hE, image_univ, LebesgueSub.range_val]
    exact hE_fin⟩
  have h_eq_Iic : ∀ t : ℝ, μ₁ (Iic t) = μ₂ (Iic t) := by
    intro t
    rw [Measure.map_apply hm_real_meas measurableSet_Iic, lebesgueSubMeasure_apply hE,
      Measure.restrict_apply measurableSet_Iic]
    rcases lt_or_ge t 0 with ht0 | ht0
    · have h_emp1 : LebesgueSub.val '' ((fun x : LebesgueSub E => (m x : ℝ)) ⁻¹' Iic t) = ∅ := by
        ext z; simp only [mem_image, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false,
          not_exists]
        rintro x ⟨hx, _⟩; linarith [(m x).mem.1]
      have h_emp2 : Iic t ∩ I = ∅ := by
        ext z; simp only [mem_inter_iff, mem_Iic, mem_empty_iff_false, iff_false, not_and]
        intro hzt hzI; linarith [hzI.1]
      rw [h_emp1, h_emp2, measure_empty]
    · rcases le_or_gt b t with hbt | htb
      · have h_univ : LebesgueSub.val '' ((fun x : LebesgueSub E => (m x : ℝ)) ⁻¹' Iic t) = E := by
          ext z; simp only [mem_image, mem_preimage, mem_Iic]
          exact ⟨by rintro ⟨x, _, rfl⟩; exact x.mem,
            fun hz => ⟨⟨z, hz⟩, (m ⟨z, hz⟩).mem.2.trans hbt, rfl⟩⟩
        have h_sub_I : I ⊆ Iic t := fun z (hz : z ∈ I) => hz.2.trans hbt
        rw [h_univ, inter_eq_right.mpr h_sub_I, Real.volume_Icc, sub_zero]
        change volume E = ENNReal.ofReal (volume E).toReal; rw [ENNReal.ofReal_toReal hE_fin.ne]
      · let t_sub : I := ⟨t, ht0, htb.le⟩
        have h_inter : Iic t ∩ I = Icc 0 t := by
          ext z; simp only [mem_inter_iff, mem_Iic, mem_Icc, I]
          exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans htb.le⟩⟩
        rw [h_inter, Real.volume_Icc, sub_zero]
        have h_sub1 : E_t t_sub ⊆
            LebesgueSub.val '' ((fun x : LebesgueSub E => (m x : ℝ)) ⁻¹' Iic t) := by
          intro z hz; have : Fact (0 ≤ b) := ⟨ENNReal.toReal_nonneg⟩
          have hz_mem : (⟨z, (h_seg t_sub).subset hz⟩ : LebesgueSub E) ∈
              (fun x : LebesgueSub E => (m x : ℝ)) ⁻¹' Iic t :=
            sInf_le (s := {s : I | z ∈ E_t s}) hz
          exact ⟨⟨z, (h_seg t_sub).subset hz⟩, hz_mem, rfl⟩
        have h_sub2 : LebesgueSub.val '' ((fun x : LebesgueSub E => (m x : ℝ)) ⁻¹' Iic t) \
            E_t t_sub ⊆ {z ∈ E | M z = t} := by
          rintro z ⟨⟨⟨z', hzE⟩, hmz, rfl⟩, hz_not⟩
          refine ⟨hzE, le_antisymm (hm_coe ⟨z', hzE⟩ ▸ hmz) ?_⟩; by_contra hlt
          have h_meas_le : volume (E_t t_sub) ≤ volume (E ∩ Iic z') := measure_mono fun y hy =>
            ⟨(h_seg t_sub).subset hy, ((h_seg t_sub).lt_of_mem_of_mem_diff hy ⟨hzE, hz_not⟩).le⟩
          rw [h_vol t_sub] at h_meas_le
          have h1 : (ENNReal.ofReal t).toReal ≤ M z' := ENNReal.toReal_mono
            ((measure_mono (inter_subset_left : E ∩ Iic z' ⊆ E)).trans_lt hE_fin).ne h_meas_le
          rw [ENNReal.toReal_ofReal ht0] at h1; exact hlt h1
        have h_diff_zero : volume (LebesgueSub.val ''
            ((fun x : LebesgueSub E => (m x : ℝ)) ⁻¹' Iic t) \ E_t t_sub) = 0 :=
          measure_mono_null h_sub2 (volume_realCumulMeasure_eq_zero hE hE_fin t)
        have h_eq_vol : volume (LebesgueSub.val ''
            ((fun x : LebesgueSub E => (m x : ℝ)) ⁻¹' Iic t)) = volume (E_t t_sub) := by
          nth_rw 1 [← union_sdiff_cancel h_sub1]
          rw [measure_union₀ (NullMeasurableSet.of_null h_diff_zero)
            disjoint_sdiff_self_right.aedisjoint, h_diff_zero, add_zero]
        rw [h_eq_vol, h_vol t_sub]
  have h_mu_eq : μ₁ = μ₂ := Measure.ext_of_Iic μ₁ μ₂ h_eq_Iic
  refine measurePreserving_lebesgueSubMeasure_of_borel hE hI m fun B hB => ⟨hm_real_meas hB, ?_⟩
  rw [show m ⁻¹' (LebesgueSub.val ⁻¹' B) = (fun x : LebesgueSub E => (m x : ℝ)) ⁻¹' B from rfl,
    ← Measure.map_apply hm_real_meas hB]
  change μ₁ B = volume (B ∩ I)
  rw [h_mu_eq, Measure.restrict_apply hB]

/-- Continuous Lipschitz extension `M : ℝ → [0, volume.real E]` of `moTransformation`
(`Lemma 5.4`). -/
noncomputable def moTransformationExt {E : Set ℝ} (hE_fin : volume E < ⊤) (x : ℝ) :
    Icc (0 : ℝ) (volume.real E) :=
  ⟨volume.real (E ∩ Iic x), ENNReal.toReal_nonneg, measureReal_mono' inter_subset_left hE_fin.ne⟩

@[simp] theorem moTransformationExt_coe {E : Set ℝ} (hE_fin : volume E < ⊤) (x : ℝ) :
    (moTransformationExt hE_fin x : ℝ) = volume.real (E ∩ Iic x) := by
  unfold moTransformationExt; rfl

theorem moTransformationExt_eq_on {E : Set ℝ} (hE : NullMeasurableSet E volume)
    (hE_fin : volume E < ⊤) (E_t : Icc (0 : ℝ) (volume.real E) → Set ℝ)
    (h_seg : ∀ t, IsInitialSegment (E_t t) E)
    (h_vol : ∀ t, volume (E_t t) = ENNReal.ofReal t.1) (x : LebesgueSub E) :
    (moTransformationExt hE_fin x.val : ℝ) = (moTransformation hE_fin E_t x : ℝ) :=
  (moTransformation_coe_eq hE hE_fin E_t h_seg h_vol x).symm

theorem moTransformationExt_monotone {E : Set ℝ} (hE_fin : volume E < ⊤) :
    Monotone (moTransformationExt hE_fin) :=
  fun _ _ hxy => realCumulMeasure_monotone hE_fin hxy

theorem moTransformationExt_lipschitz {E : Set ℝ} (hE : NullMeasurableSet E volume)
    (hE_fin : volume E < ⊤) :
    LipschitzWith 1 (fun x : ℝ => (moTransformationExt hE_fin x : ℝ)) :=
  realCumulMeasure_lipschitz hE hE_fin

/-! ### $\mathbb{MO}$-Isomorphism to an Interval (`Proposition 3.8`) -/

private lemma nullMeasurableSet_image_of_lipschitz {M : ℝ → ℝ} (hM : LipschitzWith 1 M)
    {E : Set ℝ} (hE : NullMeasurableSet E) (hE_fin : volume E < ⊤) :
    NullMeasurableSet (M '' E) := by
  obtain ⟨B, hBE, hB_mble, hBE_ae⟩ := hE.exists_measurable_subset_ae_eq
  have hEB_zero : volume (E \ B) = 0 := (ae_eq_set.1 hBE_ae).2
  have hB_fin : volume B ≠ ∞ := ((measure_mono hBE).trans_lt hE_fin).ne
  choose K hKB hKc hK_vol using fun n : ℕ =>
    hB_mble.exists_isCompact_sdiff_lt hB_fin (by simp : (1 / ((n : ℝ≥0∞) + 1)) ≠ 0)
  let L : Set ℝ := E \ ⋃ n : ℕ, K n
  have hBK_zero : volume (B \ ⋃ n : ℕ, K n) = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (ENNReal.coe_pos.2 hε).ne'
    have h_le : volume (B \ ⋃ k : ℕ, K k) ≤ (n : ℝ≥0∞)⁻¹ :=
      (measure_mono (sdiff_subset_sdiff_right (subset_iUnion K n))).trans
        ((hK_vol n).le.trans (by rw [one_div]; exact ENNReal.inv_le_inv.2 (by simp)))
    exact h_le.trans (by simp [hn.le])
  have hL_zero : volume L = 0 := by
    refine measure_mono_null (fun x ⟨hxE, hxK⟩ => ?_) (le_antisymm
      ((measure_union_le (E \ B) (B \ ⋃ n : ℕ, K n)).trans (by rw [hEB_zero, hBK_zero, add_zero]))
      bot_le)
    by_cases hxB : x ∈ B <;> [exact Or.inr ⟨hxB, hxK⟩; exact Or.inl ⟨hxE, hxB⟩]
  have hE_eq : E = L ∪ ⋃ n : ℕ, K n := by
    ext x; refine ⟨fun hx => ?_, ?_⟩
    · by_cases hxK : x ∈ ⋃ n : ℕ, K n <;> [exact Or.inr hxK; exact Or.inl ⟨hx, hxK⟩]
    · rintro (⟨hxE, _⟩ | hxK)
      · exact hxE
      · obtain ⟨n, hn⟩ := mem_iUnion.1 hxK; exact hBE (hKB n hn)
  have hML_zero : volume (M '' L) = 0 := by
    rw [← hausdorffMeasure_real]
    exact le_antisymm
      ((hM.hausdorffMeasure_image_le zero_le_one L).trans (by simp [hL_zero])) bot_le
  rw [hE_eq, image_union, image_iUnion]
  exact (NullMeasurableSet.of_null hML_zero).union (NullMeasurableSet.iUnion fun n =>
    ((hKc n).image hM.continuous).isClosed.measurableSet.nullMeasurableSet)

private lemma measurePreserving_lebesgueSub_diff {A A₀ : Set ℝ}
    (hA : NullMeasurableSet A) (hA₀_mble : NullMeasurableSet A₀) (hA₀_zero : volume A₀ = 0) :
    MeasurePreserving (fun x : LebesgueSub (A \ A₀) => (⟨x.val, x.mem.1⟩ : LebesgueSub A))
      (lebesgueSubMeasure (A \ A₀)) (lebesgueSubMeasure A) := by
  have h_eq : ∀ U : Set (LebesgueSub A),
      LebesgueSub.val ''
          ((fun x : LebesgueSub (A \ A₀) => (⟨x.val, x.mem.1⟩ : LebesgueSub A)) ⁻¹' U) =
        (LebesgueSub.val '' U) \ A₀ := by
    intro U; ext z
    simp only [mem_image, mem_preimage, Set.mem_sdiff]
    constructor
    · rintro ⟨x, hxU, rfl⟩; exact ⟨⟨⟨x.val, x.mem.1⟩, hxU, rfl⟩, x.mem.2⟩
    · rintro ⟨⟨x, hxU, rfl⟩, hxA₀⟩; exact ⟨⟨x.val, x.mem, hxA₀⟩, hxU, rfl⟩
  refine lebesgueSubMeasure_mp (hA.diff hA₀_mble) hA _ (fun U hU => ?_) (fun U => ?_)
  · rw [h_eq]; exact hU.diff hA₀_mble
  · rw [h_eq, measure_sdiff_null hA₀_zero]

private lemma measurePreserving_lebesgueSub_eq {A B : Set ℝ}
    (_hA : NullMeasurableSet A) (_hB : NullMeasurableSet B) (hAB : A = B) :
    MeasurePreserving (fun x : LebesgueSub A => (⟨x.val, hAB ▸ x.mem⟩ : LebesgueSub B))
      (lebesgueSubMeasure A) (lebesgueSubMeasure B) := by
  subst hAB; exact MeasurePreserving.id _

private lemma moIso_restrict_compl_null {A B : Set ℝ}
    (hA : NullMeasurableSet A) (hB : NullMeasurableSet B)
    (iso : MOIso (lebesgueSubMeasure A) (lebesgueSubMeasure B))
    (A₀ : Set ℝ) (hA₀_mble : NullMeasurableSet A₀) (hA₀_zero : volume A₀ = 0) :
    ∃ B₀ ⊆ B, NullMeasurableSet B₀ ∧ volume B₀ = 0 ∧
      Nonempty (MOIso (lebesgueSubMeasure (A \ A₀)) (lebesgueSubMeasure (B \ B₀))) := by
  let S_A : Set (LebesgueSub A) := LebesgueSub.val ⁻¹' A₀
  let S_B : Set (LebesgueSub B) := iso '' S_A
  let B₀ : Set ℝ := LebesgueSub.val '' S_B
  have hSA_mble : MeasurableSet S_A := by
    rw [measurableSet_lebesgueSub_iff hA]
    have himg : (LebesgueSub.val '' (LebesgueSub.val ⁻¹' A₀ : Set (LebesgueSub A)) : Set ℝ) =
        A ∩ A₀ := by
      ext r
      exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨x.mem, hx⟩, fun ⟨hrA, hrA₀⟩ => ⟨⟨r, hrA⟩, hrA₀, rfl⟩⟩
    rw [himg]; exact hA.inter hA₀_mble
  have hB₀_zero : volume B₀ = 0 := by
    rw [← lebesgueSubMeasure_apply hB]
    have h1 := iso.toMeasureIso.measure_image hSA_mble.nullMeasurableSet
    rw [lebesgueSubMeasure_apply hA] at h1
    have himg : (LebesgueSub.val '' (LebesgueSub.val ⁻¹' A₀ : Set (LebesgueSub A)) : Set ℝ) =
        A ∩ A₀ := by
      ext r
      exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨x.mem, hx⟩, fun ⟨hrA, hrA₀⟩ => ⟨⟨r, hrA⟩, hrA₀, rfl⟩⟩
    rw [himg] at h1
    exact h1.trans (measure_mono_null inter_subset_right hA₀_zero)
  have hB₀_mble : NullMeasurableSet B₀ := NullMeasurableSet.of_null hB₀_zero
  have hAA₀ : NullMeasurableSet (A \ A₀) := hA.diff hA₀_mble
  have hBB₀ : NullMeasurableSet (B \ B₀) := hB.diff hB₀_mble
  let ιA : LebesgueSub (A \ A₀) → LebesgueSub A := fun x => ⟨x.val, x.mem.1⟩
  let ιB : LebesgueSub (B \ B₀) → LebesgueSub B := fun y => ⟨y.val, y.mem.1⟩
  have hιA_mp := measurePreserving_lebesgueSub_diff hA hA₀_mble hA₀_zero
  have hιB_mp := measurePreserving_lebesgueSub_diff hB hB₀_mble hB₀_zero
  let m : LebesgueSub (A \ A₀) → LebesgueSub (B \ B₀) := fun x =>
    ⟨(iso (ιA x)).val, (iso (ιA x)).mem, by
      rintro ⟨y, ⟨a, ha, hay⟩, hy_eq⟩
      have h_eq : a = ιA x := iso.toMeasureIso.injective (hay.trans (LebesgueSub.ext hy_eq))
      rw [h_eq] at ha
      exact x.mem.2 ha⟩
  have hm_bij : Function.Bijective m := by
    refine ⟨fun x₁ x₂ h => ?_, fun y => ?_⟩
    · have hval : (iso (ιA x₁)).val = (iso (ιA x₂)).val :=
        congrArg (fun z : LebesgueSub (B \ B₀) => z.val) h
      have heq : iso (ιA x₁) = iso (ιA x₂) := LebesgueSub.ext hval
      have hι : ιA x₁ = ιA x₂ := iso.toMeasureIso.injective heq
      exact LebesgueSub.ext (congrArg (fun z : LebesgueSub A => z.val) hι)
    · let x' := iso.symm (ιB y)
      have hx' : x'.val ∈ A \ A₀ := ⟨x'.mem, fun hx'A₀ => y.mem.2
        ⟨iso x', ⟨x', hx'A₀, rfl⟩,
          congrArg (fun z : LebesgueSub B => z.val) (iso.apply_symm_apply (ιB y))⟩⟩
      have hmval : (m ⟨x'.val, hx'⟩).val = y.val :=
        congrArg (fun z : LebesgueSub B => z.val) (iso.apply_symm_apply (ιB y))
      exact ⟨⟨x'.val, hx'⟩, LebesgueSub.ext hmval⟩
  have hm_mp :
      MeasurePreserving m (lebesgueSubMeasure (A \ A₀)) (lebesgueSubMeasure (B \ B₀)) := by
    have hV_aux : ∀ V : Set (LebesgueSub (B \ B₀)), MeasurableSet V →
        MeasurableSet (ιB '' V) ∧ m ⁻¹' V = ιA ⁻¹' (iso ⁻¹' (ιB '' V)) := by
      intro V hV; refine ⟨?_, ?_⟩
      · rw [measurableSet_lebesgueSub_iff hB]
        have h_eq : LebesgueSub.val '' (ιB '' V) = LebesgueSub.val '' V := by
          ext z; constructor
          · rintro ⟨_, ⟨y, hyV, rfl⟩, rfl⟩; exact ⟨y, hyV, rfl⟩
          · rintro ⟨y, hyV, rfl⟩; exact ⟨ιB y, ⟨y, hyV, rfl⟩, rfl⟩
        rw [h_eq]; exact (measurableSet_lebesgueSub_iff hBB₀).1 hV
      · ext x; simp only [mem_preimage, mem_image, m, ιA, ιB]
        refine ⟨fun h => ⟨m x, h, rfl⟩, fun ⟨y, hyV, hy_eq⟩ => ?_⟩
        have hmy : m x = y :=
          LebesgueSub.ext (congrArg (fun z : LebesgueSub B => z.val) hy_eq).symm
        change m x ∈ V; rw [hmy]; exact hyV
    refine measurePreserving_of_fun m (fun V hV => ?_) (fun V hV => ?_)
    · rw [(hV_aux V hV).2]; exact hιA_mp.measurable (iso.toMeasureIso.measurable (hV_aux V hV).1)
    · have hV' := (hV_aux V hV).1
      have h_preB : ιB ⁻¹' (ιB '' V) = V :=
        preimage_image_eq V fun _ _ h =>
          LebesgueSub.ext (congrArg (fun z : LebesgueSub B => z.val) h)
      have h1 := hιA_mp.measure_preimage (iso.toMeasureIso.measurable hV').nullMeasurableSet
      have h2 := iso.toMeasureIso.measure_preimage hV'.nullMeasurableSet
      have h3 : lebesgueSubMeasure (B \ B₀) V = lebesgueSubMeasure B (ιB '' V) := by
        have h := hιB_mp.measure_preimage hV'.nullMeasurableSet; rwa [h_preB] at h
      rw [(hV_aux V hV).2]; exact h1.trans (h2.trans h3.symm)
  exact ⟨B₀, fun _ ⟨y, _, hy⟩ => hy ▸ y.mem, hB₀_mble, hB₀_zero,
    ⟨moIsoOfBijectiveMonotoneMeasurePreserving hAA₀ hBB₀ m hm_bij
      (fun _ _ hx => iso.monotone_toFun hx) hm_mp⟩⟩

/-- Any Lebesgue-measurable subset `E : Set ℝ` of finite measure is $\mathbb{MO}$-isomorphic,
modulo measure-zero subsets, to `[0, volume.real E]`. -/
theorem exists_null_moIso_Icc {E : Set ℝ} (hE : NullMeasurableSet E volume)
    (hE_fin : volume E < ⊤) :
    ∃ E₀ ⊆ E, NullMeasurableSet E₀ volume ∧ volume E₀ = 0 ∧
      ∃ D₀ ⊆ Icc (0 : ℝ) (volume.real E), NullMeasurableSet D₀ volume ∧ volume D₀ = 0 ∧
        Nonempty (MOIso (lebesgueSubMeasure (E \ E₀))
          (lebesgueSubMeasure (Icc (0 : ℝ) (volume.real E) \ D₀))) := by
  let b := volume.real E; let I := Icc (0 : ℝ) b
  have hI : NullMeasurableSet I := measurableSet_Icc.nullMeasurableSet
  choose E_t hEt_mble hEt_seg hEt_vol using fun t : I =>
    exists_initialSegment_measure_eq hE hE_fin
      ((ENNReal.ofReal_le_ofReal t.2.2).trans_eq (ENNReal.ofReal_toReal hE_fin.ne))
  let m := moTransformation hE_fin E_t
  let M : ℝ → ℝ := fun x => (moTransformationExt hE_fin x : ℝ)
  have hm_eq : ∀ x : LebesgueSub E, (m x : ℝ) = M x.val :=
    moTransformation_coe_eq hE hE_fin E_t hEt_seg hEt_vol
  have hm_mono : Monotone m := moTransformation_monotone hE hE_fin E_t hEt_seg hEt_vol
  have hm_mp := moTransformation_measurePreserving hE hE_fin E_t hEt_seg hEt_mble hEt_vol
  let F : Set ℝ := M '' E
  have hFI : F ⊆ I := by rintro _ ⟨x, _, rfl⟩; exact (moTransformationExt hE_fin x).2
  have hF_mble : NullMeasurableSet F :=
    nullMeasurableSet_image_of_lipschitz (moTransformationExt_lipschitz hE hE_fin) hE hE_fin
  let mF : LebesgueSub E → LebesgueSub F := fun x => ⟨M x.val, ⟨x.val, x.mem, rfl⟩⟩
  have hmF_mp : MeasurePreserving mF (lebesgueSubMeasure E) (lebesgueSubMeasure F) := by
    have h_aux : ∀ A : Set (LebesgueSub F), MeasurableSet A →
        ∃ A_I : Set (LebesgueSub I), MeasurableSet A_I ∧
          mF ⁻¹' A = m ⁻¹' A_I ∧ lebesgueSubMeasure I A_I = lebesgueSubMeasure F A := by
      intro A hA
      let A_I : Set (LebesgueSub I) := LebesgueSub.val ⁻¹' (LebesgueSub.val '' A)
      have hS_sub : LebesgueSub.val '' A ⊆ I :=
        Subset.trans (fun _ ⟨y, _, hy⟩ => hy ▸ y.mem) hFI
      have hAI_mble : MeasurableSet A_I := by
        rw [measurableSet_lebesgueSub_iff hI]
        have himg : (LebesgueSub.val '' A_I : Set ℝ) = LebesgueSub.val '' A := by
          ext r; exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx,
            fun hr => ⟨⟨r, hS_sub hr⟩, hr, rfl⟩⟩
        rw [himg]
        exact (measurableSet_lebesgueSub_iff hF_mble).1 hA
      have himg : (LebesgueSub.val '' A_I : Set ℝ) = LebesgueSub.val '' A := by
        ext r; exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx,
          fun hr => ⟨⟨r, hS_sub hr⟩, hr, rfl⟩⟩
      refine ⟨A_I, hAI_mble, ?_, ?_⟩
      · ext x; simp only [mem_preimage, mem_image, A_I]
        refine ⟨fun h => ⟨mF x, h, (hm_eq x).symm⟩, fun ⟨y, hyA, hyx⟩ => ?_⟩
        have hmFy : mF x = y := LebesgueSub.ext ((hm_eq x).symm.trans hyx.symm)
        exact hmFy ▸ hyA
      · rw [lebesgueSubMeasure_apply hI, himg, lebesgueSubMeasure_apply hF_mble]
    refine measurePreserving_of_fun mF (fun A hA => ?_) (fun A hA => ?_)
    · obtain ⟨A_I, hAI_mble, h_pre, _⟩ := h_aux A hA; rw [h_pre]; exact hm_mp.measurable hAI_mble
    · obtain ⟨A_I, hAI_mble, h_pre, h_vol⟩ := h_aux A hA
      rw [h_pre, hm_mp.measure_preimage hAI_mble.nullMeasurableSet, h_vol]
  have hmF_mono : Monotone mF := fun x₁ x₂ h => by
    change M x₁.val ≤ M x₂.val; rw [← hm_eq x₁, ← hm_eq x₂]; exact hm_mono h
  obtain ⟨E₀_sub, hE₀_sub_zero, h_bij⟩ :=
    exists_null_bijective_of_surjective_monotone_measurePreserving
      hF_mble hE mF (fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩) hmF_mono hmF_mp
  let E₀ : Set ℝ := LebesgueSub.val '' E₀_sub
  have hE₀_zero : volume E₀ = 0 := by rwa [← lebesgueSubMeasure_apply hE]
  have hE₀_mble : NullMeasurableSet E₀ := NullMeasurableSet.of_null hE₀_zero
  let D₀ : Set ℝ := I \ F
  have hD₀_mble : NullMeasurableSet D₀ := hI.diff hF_mble
  have hD₀_zero : volume D₀ = 0 := by
    have hF_vol : volume F = volume I := by
      have h1 : volume F = lebesgueSubMeasure F univ := by
        rw [lebesgueSubMeasure_apply hF_mble, image_univ, LebesgueSub.range_val]
      have h2 := (hmF_mp.measure_preimage MeasurableSet.univ.nullMeasurableSet).symm
      rw [h1, h2, preimage_univ, lebesgueSubMeasure_apply hE, image_univ, LebesgueSub.range_val,
        Real.volume_Icc, sub_zero]
      exact (ENNReal.ofReal_toReal hE_fin.ne).symm
    rw [measure_sdiff hFI hF_mble (by rw [hF_vol, Real.volume_Icc]; exact ENNReal.ofReal_ne_top),
      hF_vol, tsub_self]
  have hIF_eq : I \ D₀ = F := sdiff_sdiff_eq_self hFI
  have hEE₀_mble : NullMeasurableSet (E \ E₀) := hE.diff hE₀_mble
  have hID₀_mble : NullMeasurableSet (I \ D₀) := hI.diff hD₀_mble
  let m_iso : LebesgueSub (E \ E₀) → LebesgueSub (I \ D₀) :=
    fun x => ⟨M x.val, hIF_eq ▸ ⟨x.val, x.mem.1, rfl⟩⟩
  have hm_iso_bij : Function.Bijective m_iso := by
    refine ⟨fun x₁ x₂ h => ?_, fun y => ?_⟩
    · have hM : (m_iso x₁ : ℝ) = (m_iso x₂ : ℝ) := congrArg LebesgueSub.val h
      have heq := h_bij.1 (a₁ := ⟨⟨x₁.val, x₁.mem.1⟩, fun h => x₁.mem.2 ⟨_, h, rfl⟩⟩)
        (a₂ := ⟨⟨x₂.val, x₂.mem.1⟩, fun h => x₂.mem.2 ⟨_, h, rfl⟩⟩) (LebesgueSub.ext hM)
      exact LebesgueSub.ext (congrArg (fun z => z.1.val) heq)
    · obtain ⟨⟨⟨x, hxE⟩, hx_not⟩, hx_eq⟩ := h_bij.2 ⟨y.val, hIF_eq ▸ y.mem⟩
      exact ⟨⟨x, hxE, fun ⟨z, hz, hzx⟩ => hx_not ((LebesgueSub.ext hzx : z = ⟨x, hxE⟩) ▸ hz)⟩,
        LebesgueSub.ext (show M x = y.val from congrArg LebesgueSub.val hx_eq)⟩
  have hm_iso_mono : Monotone m_iso := fun x₁ x₂ h => by
    change M x₁.val ≤ M x₂.val; rw [← hm_eq ⟨x₁.val, x₁.mem.1⟩, ← hm_eq ⟨x₂.val, x₂.mem.1⟩]
    exact hm_mono h
  have hm_iso_mp : MeasurePreserving m_iso
      (lebesgueSubMeasure (E \ E₀)) (lebesgueSubMeasure (I \ D₀)) :=
    (measurePreserving_lebesgueSub_eq hF_mble hID₀_mble hIF_eq.symm).comp
      (hmF_mp.comp (measurePreserving_lebesgueSub_diff hE hE₀_mble hE₀_zero))
  exact ⟨E₀, fun _ ⟨x, _, hx⟩ => hx ▸ x.mem, hE₀_mble, hE₀_zero, D₀, sdiff_subset, hD₀_mble,
    hD₀_zero, ⟨moIsoOfBijectiveMonotoneMeasurePreserving hEE₀_mble hID₀_mble
      m_iso hm_iso_bij hm_iso_mono hm_iso_mp⟩⟩

private def erealToRealMOIsoCongr {A A' : Set EReal} {B B' : Set ℝ} (hA : A = A') (hB : B = B')
    (e : MOIso (erealSubMeasure A) (lebesgueSubMeasure B)) :
    MOIso (erealSubMeasure A') (lebesgueSubMeasure B') := by subst hA hB; exact e

private def lebesgueMOIsoCongr {A A' B B' : Set ℝ} (hA : A = A') (hB : B = B')
    (e : MOIso (lebesgueSubMeasure A) (lebesgueSubMeasure B)) :
    MOIso (lebesgueSubMeasure A') (lebesgueSubMeasure B') := by subst hA hB; exact e

/-- Any Lebesgue-measurable subset `E : Set EReal` of finite measure is $\mathbb{MO}$-isomorphic,
modulo measure-zero subsets, to `[0, (erealMeasure E).toReal]`
(`Proposition 3.8`). -/
theorem exists_null_moIso_Icc_ereal {E : Set EReal}
    (hE : @MeasurableSet EReal erealMeasurableSpace E) (hE_fin : erealMeasure E < ⊤) :
    ∃ E₀ ⊆ E, @MeasurableSet EReal erealMeasurableSpace E₀ ∧ erealMeasure E₀ = 0 ∧
      ∃ D₀ ⊆ Icc (0 : ℝ) (erealMeasure E).toReal, NullMeasurableSet D₀ volume ∧ volume D₀ = 0 ∧
        Nonempty (MOIso (erealSubMeasure (E \ E₀))
          (lebesgueSubMeasure (Icc (0 : ℝ) (erealMeasure E).toReal \ D₀))) := by
  let E_real : Set ℝ := ((↑) : ℝ → EReal) ⁻¹' E
  have hE_real : NullMeasurableSet E_real := measurableSet_erealMeasurableSpace_iff.1 hE
  have hE_real_vol : volume E_real = erealMeasure E := (erealMeasure_apply hE).symm
  obtain ⟨E₀_real, hE₀_sub, hE₀_mble, hE₀_zero, D₀, hD₀_sub, hD₀_mble, hD₀_zero, ⟨iso_real⟩⟩ :=
    exists_null_moIso_Icc hE_real (hE_real_vol ▸ hE_fin)
  let E₀ : Set EReal := (E ∩ ({⊥, ⊤} : Set EReal)) ∪ (((↑) : ℝ → EReal) '' E₀_real)
  have hE₀_sub_E : E₀ ⊆ E := by rintro z (⟨hzE, _⟩ | ⟨r, hr, rfl⟩) <;> [exact hzE; exact hE₀_sub hr]
  have hE₀_mble_ereal : @MeasurableSet EReal erealMeasurableSpace E₀ := by
    refine @MeasurableSet.union EReal erealMeasurableSpace _ _
      (@MeasurableSet.inter EReal erealMeasurableSpace _ _ hE
        (measurableSet_ereal_bot.union measurableSet_ereal_top)) ?_
    rw [measurableSet_erealMeasurableSpace_iff, preimage_image_eq _ EReal.coe_injective]
    exact hE₀_mble
  have hE₀_zero_ereal : erealMeasure E₀ = 0 := by
    have h_pre : ((↑) : ℝ → EReal) ⁻¹' E₀ = E₀_real := by
      ext r; simp only [E₀, preimage_union, preimage_inter, preimage_image_eq _ EReal.coe_injective,
        mem_union, mem_inter_iff, mem_preimage, mem_insert_iff, mem_singleton_iff,
        EReal.coe_ne_bot, EReal.coe_ne_top, or_self, and_false, false_or]
    rw [erealMeasure_apply hE₀_mble_ereal, h_pre, hE₀_zero]
  have h_diff_eq : (E \ E₀) \ ({⊥, ⊤} : Set EReal) = E \ E₀ := by
    ext z; simp only [Set.mem_sdiff, E₀]; tauto
  have h_pre_diff : ((↑) : ℝ → EReal) ⁻¹' (E \ E₀) = E_real \ E₀_real := by
    ext r; simp only [E₀, E_real, Set.mem_sdiff, mem_union, mem_inter_iff, mem_preimage,
      mem_image, mem_insert_iff, mem_singleton_iff, EReal.coe_ne_bot, EReal.coe_ne_top, or_self,
      and_false, false_or, EReal.coe_eq_coe_iff, exists_eq_right]
  have hEE₀_mble : @MeasurableSet EReal erealMeasurableSpace (E \ E₀) :=
    @MeasurableSet.diff EReal erealMeasurableSpace _ _ hE hE₀_mble_ereal
  have h_iso1 := erealToRealMOIsoCongr h_diff_eq h_pre_diff (erealDiffBotTopMOIso hEE₀_mble)
  have h_vol_eq : volume.real E_real = (erealMeasure E).toReal :=
    congrArg ENNReal.toReal hE_real_vol
  have h_iso2 := lebesgueMOIsoCongr rfl
    (congrArg (fun r => Icc (0 : ℝ) r \ D₀) h_vol_eq) iso_real
  exact ⟨E₀, hE₀_sub_E, hE₀_mble_ereal, hE₀_zero_ereal, D₀, h_vol_eq ▸ hD₀_sub, hD₀_mble,
    hD₀_zero, ⟨h_iso1.trans h_iso2⟩⟩

/-- Any Lebesgue-measurable subset `E : Set ℝ` of finite measure `b := volume.real E` admits
measure-zero subsets `E₀ ⊆ E` and `D₀ ⊆ (0, b)` and an $\mathbb{MO}$-isomorphism from
`(0, b) \ D₀` to `E \ E₀`. -/
theorem exists_null_moIso_Ioo {E : Set ℝ} (hE : NullMeasurableSet E volume)
    (hE_fin : volume E < ⊤) :
    ∃ E₀ ⊆ E, NullMeasurableSet E₀ volume ∧ volume E₀ = 0 ∧
      ∃ D₀ ⊆ Ioo (0 : ℝ) (volume.real E), NullMeasurableSet D₀ volume ∧ volume D₀ = 0 ∧
        Nonempty (MOIso (lebesgueSubMeasure (Ioo (0 : ℝ) (volume.real E) \ D₀))
          (lebesgueSubMeasure (E \ E₀))) := by
  let b := volume.real E
  obtain ⟨E₀', hE₀'_sub, hE₀'_mble, hE₀'_zero, D₀', _, hD₀'_mble, hD₀'_zero, ⟨iso⟩⟩ :=
    exists_null_moIso_Icc hE hE_fin
  let D₀ : Set ℝ := D₀' ∩ Ioo (0 : ℝ) b
  have hD₀_mble : NullMeasurableSet D₀ := hD₀'_mble.inter measurableSet_Ioo.nullMeasurableSet
  have hD₀_zero : volume D₀ = 0 := measure_mono_null inter_subset_left hD₀'_zero
  let A : Set ℝ := Icc (0 : ℝ) b \ D₀'; let A' : Set ℝ := Ioo (0 : ℝ) b \ D₀
  have hA'_sub : A' ⊆ A := fun x ⟨hxIoo, hxD₀⟩ =>
    ⟨Ioo_subset_Icc_self hxIoo, fun hxD₀' => hxD₀ ⟨hxD₀', hxIoo⟩⟩
  have hAA'_zero : volume (A \ A') = 0 := by
    have h_sub : A \ A' ⊆ ({0, b} : Set ℝ) := by
      rintro x ⟨⟨hxIcc, hxD₀'⟩, hxA'⟩
      by_cases hxIoo : x ∈ Ioo (0 : ℝ) b
      · exact False.elim (hxA' ⟨hxIoo, fun h => hxD₀' h.1⟩)
      · rcases eq_or_lt_of_le hxIcc.1 with rfl | h0
        · exact Or.inl rfl
        · rcases eq_or_lt_of_le hxIcc.2 with rfl | hb
          · exact Or.inr rfl
          · exact False.elim (hxIoo ⟨h0, hb⟩)
    exact measure_mono_null h_sub (le_antisymm ((measure_union_le {0} {b}).trans (by simp)) bot_le)
  obtain ⟨E_end, hE_end_sub, hE_end_mble, hE_end_zero, ⟨iso'⟩⟩ :=
    moIso_restrict_compl_null (measurableSet_Icc.nullMeasurableSet.diff hD₀'_mble)
      (hE.diff hE₀'_mble) iso.symm (A \ A')
      ((measurableSet_Icc.nullMeasurableSet.diff hD₀'_mble).diff
        (measurableSet_Ioo.nullMeasurableSet.diff hD₀_mble)) hAA'_zero
  let E₀ : Set ℝ := E₀' ∪ E_end
  have hE₀_zero : volume E₀ = 0 := le_antisymm
    ((measure_union_le _ _).trans (by rw [hE₀'_zero, hE_end_zero, add_zero])) bot_le
  exact ⟨E₀, union_subset hE₀'_sub (hE_end_sub.trans sdiff_subset), hE₀'_mble.union hE_end_mble,
    hE₀_zero, D₀, inter_subset_right, hD₀_mble, hD₀_zero,
    ⟨lebesgueMOIsoCongr (sdiff_sdiff_eq_self hA'_sub) sdiff_sdiff iso'⟩⟩

/-- Subtype version of `exists_null_moIso_Ioo` on `PosRealLeb`: any finite-measure measurable
subset `E : Set PosRealLeb` admits null subsets `E₀ ⊆ E` and `D₀ ⊆ {x | x.val < b}`
(`b = (posRealLebMeasure E).toReal`) with an $\mathbb{MO}$-isomorphism between
`↥({x | x.val < b} \ D₀)` and `↥(E \ E₀)`. -/
theorem exists_null_moIso_posReal {E : Set PosRealLeb} (hE : MeasurableSet E)
    (hE_fin : posRealLebMeasure E < ⊤) :
    ∃ E₀ ⊆ E, MeasurableSet E₀ ∧ posRealLebMeasure E₀ = 0 ∧
      ∃ D₀ ⊆ {x : PosRealLeb | x.val < (posRealLebMeasure E).toReal},
        MeasurableSet D₀ ∧ posRealLebMeasure D₀ = 0 ∧
        Nonempty (MOIso
          (posRealLebMeasure.comap Subtype.val :
            Measure ↥({x : PosRealLeb | x.val < (posRealLebMeasure E).toReal} \ D₀))
          (posRealLebMeasure.comap Subtype.val : Measure ↥(E \ E₀))) := by
  have hIoi := measurableSet_Ioi (a := (0 : ℝ)).nullMeasurableSet (μ := volume)
  let E_r : Set ℝ := LebesgueSub.val '' E
  have hE_r : NullMeasurableSet E_r volume := (measurableSet_lebesgueSub_iff hIoi).1 hE
  have hE_r_vol : volume E_r = posRealLebMeasure E := (lebesgueSubMeasure_apply hIoi E).symm
  have hE_r_fin : volume E_r < ⊤ := hE_r_vol ▸ hE_fin
  obtain ⟨E₀_r, hE₀_sub, hE₀_mble, hE₀_zero, D₀_r, hD₀_sub, hD₀_mble, hD₀_zero, ⟨iso⟩⟩ :=
    exists_null_moIso_Ioo hE_r hE_r_fin
  let b : ℝ := (posRealLebMeasure E).toReal
  have hb_eq : volume.real E_r = b := congrArg ENNReal.toReal hE_r_vol
  let E₀ : Set PosRealLeb := LebesgueSub.val ⁻¹' E₀_r
  let D₀ : Set PosRealLeb := LebesgueSub.val ⁻¹' D₀_r
  have hE₀_E : E₀ ⊆ E := fun x hx => by
    obtain ⟨y, hy, hyx⟩ := hE₀_sub hx
    exact LebesgueSub.ext hyx ▸ hy
  have hD₀_B : D₀ ⊆ {x : PosRealLeb | x.val < b} := fun x hx =>
    hb_eq ▸ (hD₀_sub hx).2
  have himg_E₀ : LebesgueSub.val '' E₀ = E₀_r := by
    ext r; exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hr => by
      obtain ⟨y, _, hyr⟩ := hE₀_sub hr; exact ⟨⟨r, hyr ▸ y.mem⟩, hr, rfl⟩⟩
  have himg_D₀ : LebesgueSub.val '' D₀ = D₀_r := by
    ext r; exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hr =>
      ⟨⟨r, (hb_eq ▸ (hD₀_sub hr)).1⟩, hr, rfl⟩⟩
  have hE₀_meas : MeasurableSet E₀ := (measurableSet_lebesgueSub_iff hIoi).2 (himg_E₀ ▸ hE₀_mble)
  have hD₀_meas : MeasurableSet D₀ := (measurableSet_lebesgueSub_iff hIoi).2 (himg_D₀ ▸ hD₀_mble)
  have hE₀_null : posRealLebMeasure E₀ = 0 := by
    rw [lebesgueSubMeasure_apply hIoi, himg_E₀, hE₀_zero]
  have hD₀_null : posRealLebMeasure D₀ = 0 := by
    rw [lebesgueSubMeasure_apply hIoi, himg_D₀, hD₀_zero]
  let B : Set PosRealLeb := {x : PosRealLeb | x.val < b}
  have hB_meas : MeasurableSet B := by
    rw [measurableSet_lebesgueSub_iff hIoi]
    have himg : LebesgueSub.val '' B = Ioo 0 b := by
      ext r; exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨x.mem, hx⟩,
        fun ⟨hr0, hrb⟩ => ⟨⟨r, hr0⟩, hrb, rfl⟩⟩
    rw [himg]; exact measurableSet_Ioo.nullMeasurableSet
  have himg_BD : LebesgueSub.val '' (B \ D₀) = Ioo 0 (volume.real E_r) \ D₀_r := by
    rw [hb_eq]; ext r; constructor
    · rintro ⟨x, ⟨hxB, hxD₀⟩, rfl⟩; exact ⟨⟨x.mem, hxB⟩, hxD₀⟩
    · rintro ⟨⟨hr0, hrb⟩, hrD₀⟩; exact ⟨⟨r, hr0⟩, ⟨hrb, hrD₀⟩, rfl⟩
  have himg_EE : LebesgueSub.val '' (E \ E₀) = E_r \ E₀_r := by
    ext r; constructor
    · rintro ⟨x, ⟨hxE, hxE₀⟩, rfl⟩; exact ⟨⟨x, hxE, rfl⟩, hxE₀⟩
    · rintro ⟨⟨x, hxE, rfl⟩, hxE₀⟩; exact ⟨x, ⟨hxE, hxE₀⟩, rfl⟩
  let iso₁ := lebesgueSubSubtypeMOIso hIoi (B \ D₀) (hB_meas.diff hD₀_meas)
  let iso₂ := lebesgueMOIsoCongr himg_BD.symm himg_EE.symm iso
  let iso₃ := (lebesgueSubSubtypeMOIso hIoi (E \ E₀) (hE.diff hE₀_meas)).symm
  exact ⟨E₀, hE₀_E, hE₀_meas, hE₀_null, D₀, hD₀_B, hD₀_meas, hD₀_null,
    ⟨(iso₁.trans iso₂).trans iso₃⟩⟩

/-! ### Equimeasurable Null-Convergent Sequences (`Proposition 5.5` / Ryff's Lemma) -/

private lemma finite_pos_le_of_tendsto_zero {f : ℕ → ℝ≥0} (hf : Tendsto f atTop (𝓝 0))
    {v : ℝ≥0} (hv : 0 < v) : {n : ℕ | v ≤ f n}.Finite := by
  obtain ⟨N, hN⟩ := (hf.eventually (gt_mem_nhds hv)).exists_forall_of_atTop
  refine (Set.finite_lt_nat N).subset fun n hn => ?_
  by_contra hle; exact absurd (hn.trans_lt (hN n (not_lt.1 hle))) (lt_irrefl v)

private lemma ncard_eq_of_equimeasurable_tendsto_zero {f g : ℕ → ℝ≥0}
    (h_eq : ∀ s : ℝ≥0, Measure.count {n : ℕ | s < f n} = Measure.count {n : ℕ | s < g n})
    (hf : Tendsto f atTop (𝓝 0)) (hg : Tendsto g atTop (𝓝 0)) {v : ℝ≥0} (hv : 0 < v) :
    {n : ℕ | f n = v}.ncard = {n : ℕ | g n = v}.ncard := by
  have h_gt_fin : ∀ (h : ℕ → ℝ≥0) (hh : Tendsto h atTop (𝓝 0)) (s : ℝ≥0),
      0 < s → {n : ℕ | s < h n}.Finite :=
    fun h hh s hs => (finite_pos_le_of_tendsto_zero hh hs).subset fun _ hn => hn.le
  have h_gt_ncard : ∀ s : ℝ≥0, 0 < s → {n : ℕ | s < f n}.ncard = {n : ℕ | s < g n}.ncard := by
    intro s hs; have h_cnt := h_eq s
    rw [Measure.count_apply_finite _ (h_gt_fin f hf s hs),
      Measure.count_apply_finite _ (h_gt_fin g hg s hs),
      ← Set.ncard_eq_toFinset_card _ (h_gt_fin f hf s hs),
      ← Set.ncard_eq_toFinset_card _ (h_gt_fin g hg s hs)] at h_cnt
    exact Nat.cast_injective h_cnt
  let S_f := {n : ℕ | v / 2 < f n}; let S_g := {n : ℕ | v / 2 < g n}
  have hSf_fin : S_f.Finite := h_gt_fin f hf (v / 2) (half_pos hv)
  have hSg_fin : S_g.Finite := h_gt_fin g hg (v / 2) (half_pos hv)
  let vals : Finset ℝ≥0 := (hSf_fin.toFinset.image f ∪ hSg_fin.toFinset.image g).filter (· < v)
  obtain ⟨u, hu_half, hu_vals, hu_lt⟩ :
      ∃ u : ℝ≥0, v / 2 < u ∧ (∀ w ∈ vals, w < u) ∧ u < v := by
    by_cases hne : vals.Nonempty
    · let m₀ := max (v / 2) (vals.max' hne)
      have hm₀ : m₀ < v := max_lt (half_lt_self hv) (Finset.mem_filter.1 (vals.max'_mem hne)).2
      exact ⟨(m₀ + v) / 2, (le_max_left _ _).trans_lt (left_lt_add_div_two.2 hm₀),
        fun w hw => ((Finset.le_max' vals w hw).trans (le_max_right _ _)).trans_lt
          (left_lt_add_div_two.2 hm₀), add_div_two_lt_right.2 hm₀⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨(v / 2 + v) / 2, left_lt_add_div_two.2 (half_lt_self hv),
        fun w hw => by rw [hne] at hw; exact False.elim (Finset.notMem_empty w hw),
        add_div_two_lt_right.2 (half_lt_self hv)⟩
  have h_le_eq_gt : ∀ (h : ℕ → ℝ≥0) (h_sub : ∀ n, v / 2 < h n → h n < v → h n ∈ vals),
      {n : ℕ | v ≤ h n} = {n : ℕ | u < h n} := by
    intro h h_sub; ext n; simp only [mem_ofPred_eq]
    refine ⟨fun hn => hu_lt.trans_le hn, fun hn => ?_⟩; by_contra hlt
    exact absurd (hu_vals (h n) (h_sub n (hu_half.trans hn) (lt_of_not_ge hlt))) (not_lt.mpr hn.le)
  have hf_le_eq : {n : ℕ | v ≤ f n} = {n : ℕ | u < f n} :=
    h_le_eq_gt f fun n h1 h2 => Finset.mem_filter.2 ⟨Finset.mem_union_left _
      (Finset.mem_image_of_mem f (hSf_fin.mem_toFinset.2 h1)), h2⟩
  have hg_le_eq : {n : ℕ | v ≤ g n} = {n : ℕ | u < g n} :=
    h_le_eq_gt g fun n h1 h2 => Finset.mem_filter.2 ⟨Finset.mem_union_right _
      (Finset.mem_image_of_mem g (hSg_fin.mem_toFinset.2 h1)), h2⟩
  have h_le_ncard : {n : ℕ | v ≤ f n}.ncard = {n : ℕ | v ≤ g n}.ncard := by
    rw [hf_le_eq, hg_le_eq]; exact h_gt_ncard u (lt_trans (half_pos hv) hu_half)
  have h_sum : ∀ h : ℕ → ℝ≥0, Tendsto h atTop (𝓝 0) →
      {n : ℕ | h n = v}.ncard + {n : ℕ | v < h n}.ncard = {n : ℕ | v ≤ h n}.ncard := by
    intro h hh
    have h_split : {n : ℕ | h n = v} ∪ {n : ℕ | v < h n} = {n : ℕ | v ≤ h n} := by
      ext n; simp only [mem_union, mem_ofPred_eq, le_iff_eq_or_lt, eq_comm]
    have h_disj : Disjoint {n : ℕ | h n = v} {n : ℕ | v < h n} := disjoint_iff.2 (by
      ext n; simp only [mem_inter_iff, mem_ofPred_eq, bot_eq_empty, mem_empty_iff_false, iff_false,
        not_and]
      rintro rfl; exact not_lt_of_ge le_rfl)
    rw [← h_split]; exact (Set.ncard_union_eq h_disj
      ((finite_pos_le_of_tendsto_zero hh hv).subset fun _ (hn : h _ = v) => hn ▸ le_rfl)
      (h_gt_fin h hh v hv)).symm
  have h_sum_f := h_sum f hf; have h_sum_g := h_sum g hg; have h_gt_v := h_gt_ncard v hv; omega

private lemma fiber_equiv_val {f g : ℕ → ℝ≥0}
    (φ : ∀ v : {v : ℝ≥0 // 0 < v}, ↥{n : ℕ | f n = v.1} ≃ ↥{n : ℕ | g n = v.1})
    {v₁ v₂ : {v : ℝ≥0 // 0 < v}} (hv : v₁ = v₂)
    (x₁ : ↥{n : ℕ | f n = v₁.1}) (x₂ : ↥{n : ℕ | f n = v₂.1}) (hx : x₁.1 = x₂.1) :
    (φ v₁ x₁).1 = (φ v₂ x₂).1 := by
  cases hv; exact congrArg Subtype.val (congrArg (φ v₁) (Subtype.ext hx))

private lemma fiber_equiv_symm_val {f g : ℕ → ℝ≥0}
    (φ : ∀ v : {v : ℝ≥0 // 0 < v}, ↥{n : ℕ | f n = v.1} ≃ ↥{n : ℕ | g n = v.1})
    {v₁ v₂ : {v : ℝ≥0 // 0 < v}} (hv : v₁ = v₂)
    (x₁ : ↥{n : ℕ | g n = v₁.1}) (x₂ : ↥{n : ℕ | g n = v₂.1}) (hx : x₁.1 = x₂.1) :
    ((φ v₁).symm x₁).1 = ((φ v₂).symm x₂).1 := by
  cases hv; exact congrArg Subtype.val (congrArg (φ v₁).symm (Subtype.ext hx))

/-- If `f, g : ℕ → ℝ≥0` are equimeasurable with respect to `Measure.count` and tend to `0`, then
either both are identically zero or there is a measure-isomorphism between their supports
preserving values (`Proposition 5.5`). -/
theorem exists_measureIso_supp_of_equimeasurable_tendsto_zero {f g : ℕ → ℝ≥0}
    (h_eq : ∀ s : ℝ≥0, Measure.count {n : ℕ | s < f n} = Measure.count {n : ℕ | s < g n})
    (hf : Tendsto f atTop (𝓝 0)) (hg : Tendsto g atTop (𝓝 0)) :
    ((∀ n, f n = 0) ∧ (∀ n, g n = 0)) ∨
      ∃ m : MeasureIso (Measure.count : Measure (Function.support f))
        (Measure.count : Measure (Function.support g)),
        ∀ n : Function.support f, g (m n).1 = f n.1 := by
  by_cases hf0 : ∀ n, f n = 0
  · refine Or.inl ⟨hf0, fun n => ?_⟩; by_contra hgn
    have h_cnt := h_eq 0
    have h_emp : {k : ℕ | (0 : ℝ≥0) < f k} = ∅ := by ext k; simp [hf0 k]
    rw [h_emp, measure_empty, eq_comm, Measure.count_eq_zero_iff] at h_cnt
    have hgn' : (0 : ℝ≥0) < g n := pos_iff_ne_zero.2 hgn
    have hn_mem : n ∈ ({k : ℕ | (0 : ℝ≥0) < g k} : Set ℕ) := hgn'
    rw [h_cnt] at hn_mem; exact hn_mem
  refine Or.inr ?_
  have h_fiber_equiv : ∀ v : ℝ≥0, 0 < v →
      Nonempty (↥{n : ℕ | f n = v} ≃ ↥{n : ℕ | g n = v}) := by
    intro v hv
    have hf_fin : {n : ℕ | f n = v}.Finite :=
      (finite_pos_le_of_tendsto_zero hf hv).subset fun _ hn => hn ▸ le_rfl
    have hg_fin : {n : ℕ | g n = v}.Finite :=
      (finite_pos_le_of_tendsto_zero hg hv).subset fun _ hn => hn ▸ le_rfl
    have h_ncard := ncard_eq_of_equimeasurable_tendsto_zero h_eq hf hg hv
    rw [Set.ncard_eq_toFinset_card _ hf_fin, Set.ncard_eq_toFinset_card _ hg_fin] at h_ncard
    let e₁ : ↥{n : ℕ | f n = v} ≃ hf_fin.toFinset :=
      ⟨fun x => ⟨x.1, hf_fin.mem_toFinset.2 x.2⟩, fun x => ⟨x.1, hf_fin.mem_toFinset.1 x.2⟩,
        fun _ => rfl, fun _ => rfl⟩
    let e₂ : hg_fin.toFinset ≃ ↥{n : ℕ | g n = v} :=
      ⟨fun x => ⟨x.1, hg_fin.mem_toFinset.1 x.2⟩, fun x => ⟨x.1, hg_fin.mem_toFinset.2 x.2⟩,
        fun _ => rfl, fun _ => rfl⟩
    exact ⟨e₁.trans (hf_fin.toFinset.equivFin.trans (Equiv.cast (congrArg Fin h_ncard))) |>.trans
      hg_fin.toFinset.equivFin.symm |>.trans e₂⟩
  let φ : ∀ v : {v : ℝ≥0 // 0 < v}, ↥{n : ℕ | f n = v.1} ≃ ↥{n : ℕ | g n = v.1} :=
    fun v => Classical.choice (h_fiber_equiv v.1 v.2)
  let e : Function.support f ≃ Function.support g :=
    { toFun := fun n =>
        let v : {v : ℝ≥0 // 0 < v} := ⟨f n.1, pos_iff_ne_zero.2 n.2⟩
        let k := φ v ⟨n.1, rfl⟩
        ⟨k.1, ne_of_eq_of_ne k.2 (pos_iff_ne_zero.1 v.2)⟩
      invFun := fun k =>
        let v : {v : ℝ≥0 // 0 < v} := ⟨g k.1, pos_iff_ne_zero.2 k.2⟩
        let n := (φ v).symm ⟨k.1, rfl⟩
        ⟨n.1, ne_of_eq_of_ne n.2 (pos_iff_ne_zero.1 v.2)⟩
      left_inv := fun n => by
        let v : {v : ℝ≥0 // 0 < v} := ⟨f n.1, pos_iff_ne_zero.2 n.2⟩
        let k := φ v ⟨n.1, rfl⟩
        exact Subtype.ext <| (fiber_equiv_symm_val φ
          (v₁ := ⟨g k.1, pos_iff_ne_zero.2 (ne_of_eq_of_ne k.2 (pos_iff_ne_zero.1 v.2))⟩)
          (v₂ := v) (Subtype.ext k.2) ⟨k.1, rfl⟩ k rfl).trans
          (congrArg Subtype.val ((φ v).left_inv ⟨n.1, rfl⟩))
      right_inv := fun k => by
        let v : {v : ℝ≥0 // 0 < v} := ⟨g k.1, pos_iff_ne_zero.2 k.2⟩
        let n := (φ v).symm ⟨k.1, rfl⟩
        exact Subtype.ext <| (fiber_equiv_val φ
          (v₁ := ⟨f n.1, pos_iff_ne_zero.2 (ne_of_eq_of_ne n.2 (pos_iff_ne_zero.1 v.2))⟩)
          (v₂ := v) (Subtype.ext n.2) ⟨n.1, rfl⟩ n rfl).trans
          (congrArg Subtype.val ((φ v).right_inv ⟨k.1, rfl⟩)) }
  have h_mp_fwd : MeasurePreserving e
      (Measure.count : Measure (Function.support f))
      (Measure.count : Measure (Function.support g)) := by
    refine ⟨fun s _ => (e ⁻¹' s).to_countable.measurableSet, Measure.ext fun s _ => ?_⟩
    rw [Measure.map_apply (fun t _ => (e ⁻¹' t).to_countable.measurableSet)
        MeasurableSet.of_discrete,
      ← e.image_symm_eq_preimage, Measure.count_injective_image e.symm.injective s]
  have h_mp_bwd : MeasurePreserving e.symm
      (Measure.count : Measure (Function.support g))
      (Measure.count : Measure (Function.support f)) := by
    refine ⟨fun s _ => (e.symm ⁻¹' s).to_countable.measurableSet, Measure.ext fun s _ => ?_⟩
    rw [Measure.map_apply (fun t _ => (e.symm ⁻¹' t).to_countable.measurableSet)
      MeasurableSet.of_discrete, ← Equiv.image_symm_eq_preimage e.symm s,
      Equiv.symm_symm, Measure.count_injective_image e.injective s]
  exact ⟨⟨e, h_mp_fwd, h_mp_bwd⟩, fun n => (φ ⟨f n.1, pos_iff_ne_zero.2 n.2⟩ ⟨n.1, rfl⟩).2⟩

end Papers.arxiv_1903_04009
