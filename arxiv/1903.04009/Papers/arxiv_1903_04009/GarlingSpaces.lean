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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Papers.arxiv_1903_04009.FunctionSpaces
public import Papers.arxiv_1903_04009.MOClassification

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Garling Function Spaces and Subrearrangement-Invariance

Formalization of Garling weights, Garling function norms, completeness, subrearrangement-invariance,
layer-cake and measure-preserving change-of-variables formulas, and the unconditional
monotone-support supremum identity from Sections 3 and 4 of Ben Wallis,
*"Subrearrangement-invariant function spaces"* (`arXiv:1903.04009v2`), proved under standard Lean
axioms:

- **Garling weights (`Definition 3.2`, `Remark 3.3`)**: `IsGarlingPreWeight` (`(W1)` and `(W2)`)
  and `IsGarlingWeight` (`(W1)`–`(W3)`).
- **Garling function norm and space (`Definition 3.2`, `Proposition 4.1`)**:
  `garlingFunctionNorm` ($\rho_G$), `garlingFunctionNorm_tsum_le`, `GarlingSpace`, and
  `instCompleteSpaceGarlingSpace`.
- **Subrearrangement-invariance (`Proposition 3.4`)**:
  `garlingFunctionNorm_isSubrearrangementInvariant`.
- **Layer-cake and measure-preserving integral identities (`Proposition 3.6`, `Corollary 3.7`)**:
  `distribution_lintegral`, `integrable_iff_lintegral_distribution_lt_top`,
  `distribution_integral_eq`, `integrable_iff_integrableOn_distribution`,
  `lintegral_comp_measurePreserving`, and `setLIntegral_comp_measurePreserving`.
- **Monotone-support supremum formula (`Lemma 3.5`)**:
  `posRealExtend` and `garling_monotone_support_eq_iSup`. Attainment under boundedness hypotheses
  and the finite-norm counterexample to unamended attainment are formalized in `GarlingSeparation`,
  and the non-equivalence theorem for $G_{W,1}(0, \infty)$ with $W(t) = (t + 1)^{-1/2}$ is
  formalized in `GarlingNonRI`.
-/

public section

open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1903_04009

/-! ### Positive Real Extensions and Measure Bridges on `PosRealLeb` -/

/-- `posRealLebMeasure` on `(0, ∞)` is a `σ`-finite measure. -/
instance instSigmaFinitePosRealLebMeasure : SigmaFinite posRealLebMeasure :=
  sigmaFinite_posRealLebMeasure

/-- Extend a function `f : PosRealLeb → ℝ≥0∞` to `ℝ` by `0` outside `(0, ∞)`. -/
noncomputable def posRealExtend (f : PosRealLeb → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  if ht : 0 < t then f ⟨t, ht⟩ else 0

@[simp] theorem posRealExtend_of_pos (f : PosRealLeb → ℝ≥0∞) {t : ℝ} (ht : 0 < t) :
    posRealExtend f t = f ⟨t, ht⟩ := by simp [posRealExtend, ht]

@[simp] theorem posRealExtend_of_nonpos (f : PosRealLeb → ℝ≥0∞) {t : ℝ} (ht : t ≤ 0) :
    posRealExtend f t = 0 := by simp [posRealExtend, not_lt.2 ht]

@[simp] theorem posRealExtend_val (f : PosRealLeb → ℝ≥0∞) (t : PosRealLeb) :
    posRealExtend f t.val = f t := by
  rcases t with ⟨t, ht⟩
  unfold posRealExtend
  split_ifs with h
  · rfl
  · exact absurd ht h

/-- Coercion `LebesgueSub.val : PosRealLeb → ℝ` is measurable. -/
theorem measurable_posRealLeb_val : Measurable (LebesgueSub.val : PosRealLeb → ℝ) := by
  intro s hs
  rw [measurableSet_lebesgueSub_iff measurableSet_Ioi.nullMeasurableSet]
  have himg : (LebesgueSub.val '' (LebesgueSub.val ⁻¹' s : Set PosRealLeb) : Set ℝ) =
      s ∩ Ioi 0 := by
    ext x; exact ⟨by rintro ⟨y, hy, rfl⟩; exact ⟨hy, y.mem⟩, fun ⟨hx, h⟩ ↦ ⟨⟨x, h⟩, hx, rfl⟩⟩
  rw [himg]; exact (hs.inter measurableSet_Ioi).nullMeasurableSet

/-- Extending a measurable function on `PosRealLeb` by `0` on `(-∞, 0]` gives an `AEMeasurable`
function with respect to Lebesgue measure on `ℝ`. -/
theorem aemeasurable_posRealExtend {f : PosRealLeb → ℝ≥0∞} (hf : Measurable f) :
    AEMeasurable (posRealExtend f) volume := by
  classical
  refine NullMeasurable.aemeasurable fun s hs ↦ ?_
  have hpre : NullMeasurableSet (LebesgueSub.val '' (f ⁻¹' s)) volume :=
    (measurableSet_lebesgueSub_iff measurableSet_Ioi.nullMeasurableSet).1 (hf hs)
  have heq : posRealExtend f ⁻¹' s =
      (LebesgueSub.val '' (f ⁻¹' s)) ∪ if (0 : ℝ≥0∞) ∈ s then Iic (0 : ℝ) else ∅ := by
    ext t; by_cases ht : 0 < t
    · simp only [mem_preimage, posRealExtend_of_pos f ht, mem_union, mem_image]
      constructor
      · intro h; exact Or.inl ⟨⟨t, ht⟩, h, rfl⟩
      · rintro (⟨y, hy, hyt⟩ | h)
        · have hy_eq : y = ⟨t, ht⟩ := LebesgueSub.ext hyt
          exact hy_eq ▸ hy
        · split_ifs at h with h0
          · exact absurd h (not_le.2 ht)
          · exact False.elim h
    · have hle : t ≤ 0 := not_lt.1 ht
      have hnot : t ∉ (LebesgueSub.val '' (f ⁻¹' s) : Set ℝ) := by
        rintro ⟨y, _, rfl⟩; exact ht y.mem
      simp only [mem_preimage, posRealExtend_of_nonpos f hle, mem_union, hnot, false_or]
      split_ifs with h0 <;> simp [h0, hle]
  rw [heq]; split_ifs with h0
  · exact hpre.union measurableSet_Iic.nullMeasurableSet
  · simpa using hpre

/-- The inclusion `LebesgueSub.val : LebesgueSub E → ℝ` is measure-preserving onto `volume`
restricted to `E`. -/
theorem measurePreserving_lebesgueSub_val {E : Set ℝ} (hE : NullMeasurableSet E volume) :
    MeasurePreserving (LebesgueSub.val : LebesgueSub E → ℝ) (lebesgueSubMeasure E)
      (volume.restrict E) := by
  have himg : ∀ s : Set ℝ,
      (LebesgueSub.val '' (LebesgueSub.val ⁻¹' s : Set (LebesgueSub E)) : Set ℝ) = s ∩ E :=
    fun s ↦ by ext x; exact ⟨by rintro ⟨y, h, rfl⟩; exact ⟨h, y.mem⟩,
      fun ⟨hx, h⟩ ↦ ⟨⟨x, h⟩, hx, rfl⟩⟩
  have hm : Measurable (LebesgueSub.val : LebesgueSub E → ℝ) := fun s hs ↦ by
    rw [measurableSet_lebesgueSub_iff hE, himg]; exact hs.nullMeasurableSet.inter hE
  refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hm hs, lebesgueSubMeasure_apply hE, Measure.restrict_apply hs, himg]

/-- Integrating over a measurable subtype `E : Set PosRealLeb` against the comap measure equals
the set Lebesgue integral over `LebesgueSub.val '' E`. -/
theorem lintegral_posReal_subtype_eq_setLIntegral {E : Set PosRealLeb}
    (hE : MeasurableSet E) {g : ℝ → ℝ≥0∞} (hg : AEMeasurable g volume) :
    ∫⁻ t : E, g t.1.val ∂(posRealLebMeasure.comap Subtype.val) =
      ∫⁻ t in LebesgueSub.val '' E, g t := by
  have hIoi : NullMeasurableSet (Ioi (0 : ℝ)) volume := measurableSet_Ioi.nullMeasurableSet
  let iso := lebesgueSubSubtypeMOIso hIoi E hE
  have hS : NullMeasurableSet (LebesgueSub.val '' E) volume :=
    (measurableSet_lebesgueSub_iff hIoi).1 hE
  have h_eq : (LebesgueSub.val ∘ iso) = fun t : E ↦ t.1.val := by
    ext t; exact lebesgueSubSubtypeMOIso_apply hIoi E hE t
  have hmp : MeasurePreserving (fun t : E ↦ t.1.val)
      (posRealLebMeasure.comap Subtype.val) (volume.restrict (LebesgueSub.val '' E)) := by
    rw [← h_eq]; exact (measurePreserving_lebesgueSub_val hS).comp iso.measurePreserving_toFun
  exact hmp.lintegral_comp' hg.restrict

/-- `posRealLebMeasure E` agrees with Lebesgue measure of `LebesgueSub.val '' E`. -/
theorem posRealLebMeasure_image_eq_volume {E : Set PosRealLeb} :
    posRealLebMeasure E = volume (LebesgueSub.val '' E) :=
  lebesgueSubMeasure_apply measurableSet_Ioi.nullMeasurableSet E

/-- Evaluation of the comap measure on a measurable subset `S : Set A` of `A : Set PosRealLeb`. -/
theorem posReal_comap_measure_eq {A : Set PosRealLeb} (hA : MeasurableSet A)
    {S : Set A} (hS : MeasurableSet S) :
    (posRealLebMeasure.comap Subtype.val : Measure A) S =
      volume (LebesgueSub.val '' (Subtype.val '' S)) := by
  rw [Measure.comap_apply₀ Subtype.val posRealLebMeasure Subtype.val_injective
    (fun s hs ↦ ((MeasurableEmbedding.subtype_coe hA).measurableSet_image.2 hs).nullMeasurableSet)
    hS.nullMeasurableSet, posRealLebMeasure_image_eq_volume]

private lemma mp_comap_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {A : Set α} {B : Set β}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (e : A ≃ B)
    (h_pre : ∀ U : Set B, MeasurableSet U →
      MeasurableSet (e ⁻¹' U) ∧ μ (Subtype.val '' (e ⁻¹' U)) = ν (Subtype.val '' U)) :
    MeasurePreserving e (μ.comap Subtype.val) (ν.comap Subtype.val) := by
  have h_imgA : ∀ s : Set A, MeasurableSet s → NullMeasurableSet (Subtype.val '' s) μ :=
    fun s hs ↦ ((MeasurableEmbedding.subtype_coe hA).measurableSet_image.2 hs).nullMeasurableSet
  have h_imgB : ∀ s : Set B, MeasurableSet s → NullMeasurableSet (Subtype.val '' s) ν :=
    fun s hs ↦ ((MeasurableEmbedding.subtype_coe hB).measurableSet_image.2 hs).nullMeasurableSet
  refine ⟨fun U hU ↦ (h_pre U hU).1, Measure.ext fun U hU ↦ ?_⟩
  rw [Measure.map_apply (fun V hV ↦ (h_pre V hV).1) hU,
    Measure.comap_apply₀ Subtype.val μ Subtype.val_injective h_imgA
      (h_pre U hU).1.nullMeasurableSet,
    Measure.comap_apply₀ Subtype.val ν Subtype.val_injective h_imgB hU.nullMeasurableSet,
    (h_pre U hU).2]

private lemma measureIso_lintegral_comp_all {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {μ : Measure E} {ν : Measure F} (m : MeasureIso μ ν) (g : F → ℝ≥0∞) :
    ∫⁻ x, g (m x) ∂μ = ∫⁻ y, g y ∂ν :=
  m.measurePreserving_toFun.lintegral_comp_emb
    (MeasurableEquiv.mk m.toEquiv m.measurable m.measurable_symm).measurableEmbedding g

/-- Cast an $\mathbb{MO}$-isomorphism along propositional equality of underlying subsets. -/
noncomputable def moIsoSubtypeCast {Ω : Type*} [MeasurableSpace Ω] [LinearOrder Ω]
    (μ : Measure Ω) {A B : Set Ω} (hAB : A = B) :
    MOIso (μ.comap Subtype.val : Measure A) (μ.comap Subtype.val : Measure B) := by
  subst hAB; exact MOIso.refl _

@[simp] theorem moIsoSubtypeCast_apply {Ω : Type*} [MeasurableSpace Ω] [LinearOrder Ω]
    (μ : Measure Ω) {A B : Set Ω} (hAB : A = B) (x : A) :
    (moIsoSubtypeCast μ hAB x : B).1 = x.1 := by
  subst hAB; rfl

/-- Canonical $\mathbb{MO}$-isomorphism identifying a nested subtype `S : Set A` with
`Subtype.val '' S : Set Ω`. -/
noncomputable def moIsoComapSubtype {Ω : Type*} [MeasurableSpace Ω] [LinearOrder Ω]
    (μ : Measure Ω) {A : Set Ω} (hA : MeasurableSet A) {S : Set A} (hS : MeasurableSet S) :
    MOIso (μ.comap Subtype.val : Measure ↥(Subtype.val '' S))
      ((μ.comap Subtype.val : Measure A).comap Subtype.val : Measure S) :=
  let hA' : MeasurableSet (Subtype.val '' S : Set Ω) :=
    (MeasurableEmbedding.subtype_coe hA).measurableSet_image.2 hS
  let hSub : (Subtype.val '' S : Set Ω) ⊆ A := by rintro _ ⟨a, _, rfl⟩; exact a.2
  let fwd : ↥(Subtype.val '' S : Set Ω) → S := fun x ↦
    ⟨⟨x.1, hSub x.2⟩, by
      rcases x.2 with ⟨a, ha, hax⟩
      have ha_eq : a = ⟨x.1, hSub x.2⟩ := Subtype.ext hax
      exact ha_eq ▸ ha⟩
  let bwd : S → ↥(Subtype.val '' S : Set Ω) := fun y ↦ ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩
  let e : ↥(Subtype.val '' S : Set Ω) ≃ S := ⟨fwd, bwd, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have h_imgA : ∀ s : Set A, MeasurableSet s → NullMeasurableSet (Subtype.val '' s) μ :=
    fun s hs ↦ ((MeasurableEmbedding.subtype_coe hA).measurableSet_image.2 hs).nullMeasurableSet
  { toEquiv := e
    measurePreserving_toFun := mp_comap_equiv hA' hS e fun U hU ↦ by
      have hU_img : MeasurableSet (Subtype.val '' U : Set A) :=
        (MeasurableEmbedding.subtype_coe hS).measurableSet_image.2 hU
      have hU_img2 : MeasurableSet (Subtype.val '' (Subtype.val '' U : Set A) : Set Ω) :=
        (MeasurableEmbedding.subtype_coe hA).measurableSet_image.2 hU_img
      have he_pre : e ⁻¹' U = Subtype.val ⁻¹' (Subtype.val '' (Subtype.val '' U : Set A)) := by
        ext x
        constructor
        · intro hx; exact ⟨(e x).1, ⟨e x, hx, rfl⟩, rfl⟩
        · rintro ⟨a, ⟨y, hyU, hya⟩, hax⟩
          have hex : e x = y :=
            Subtype.ext (Subtype.ext (hax.symm.trans (congrArg Subtype.val hya.symm)))
          change e x ∈ U
          exact hex ▸ hyU
      have himg_eq : (Subtype.val '' (e ⁻¹' U) : Set Ω) = Subtype.val '' (Subtype.val '' U) := by
        ext z
        refine ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨⟨x.1, hSub x.2⟩, ⟨_, hx, rfl⟩, rfl⟩, ?_⟩
        rintro ⟨_, ⟨y, hyU, rfl⟩, rfl⟩; exact ⟨bwd y, hyU, rfl⟩
      refine ⟨he_pre ▸ measurable_subtype_coe hU_img2, ?_⟩
      rw [himg_eq, Measure.comap_apply₀ Subtype.val μ Subtype.val_injective h_imgA
        hU_img.nullMeasurableSet]
    measurePreserving_symm := mp_comap_equiv hS hA' e.symm fun V hV ↦ by
      have hV_img : MeasurableSet (Subtype.val '' V : Set Ω) :=
        (MeasurableEmbedding.subtype_coe hA').measurableSet_image.2 hV
      have he_pre : e.symm ⁻¹' V = Subtype.val ⁻¹' (Subtype.val ⁻¹' (Subtype.val '' V)) := by
        ext y
        constructor
        · intro hy; exact ⟨e.symm y, hy, rfl⟩
        · rintro ⟨x, hxV, hxy⟩
          have hx_eq : x = e.symm y := Subtype.ext hxy
          change e.symm y ∈ V
          exact hx_eq ▸ hxV
      refine ⟨he_pre ▸ measurable_subtype_coe (measurable_subtype_coe hV_img), ?_⟩
      rw [he_pre]
      have h_sub_img : (Subtype.val '' (Subtype.val ⁻¹' (Subtype.val ⁻¹' (Subtype.val '' V)) :
          Set S) : Set A) = Subtype.val ⁻¹' (Subtype.val '' V) ∩ S := by
        ext a; exact ⟨by rintro ⟨y, hy, rfl⟩; exact ⟨hy, y.2⟩,
          fun ⟨haV, haS⟩ ↦ ⟨⟨a, haS⟩, haV, rfl⟩⟩
      rw [h_sub_img, Measure.comap_apply₀ Subtype.val μ Subtype.val_injective h_imgA
        ((measurable_subtype_coe hV_img).inter hS).nullMeasurableSet]
      congr 1; ext z
      refine ⟨by rintro ⟨a, ⟨⟨x, hxV, hxa⟩, _⟩, rfl⟩; exact ⟨x, hxV, hxa⟩, ?_⟩
      rintro ⟨x, hxV, rfl⟩
      rcases x.2 with ⟨a, haS, hax⟩
      exact ⟨a, ⟨⟨x, hxV, hax.symm⟩, haS⟩, hax⟩
    strictMono_toFun := fun _ _ h ↦ h }

@[simp] theorem moIsoComapSubtype_apply {Ω : Type*} [MeasurableSpace Ω] [LinearOrder Ω]
    (μ : Measure Ω) {A : Set Ω} (hA : MeasurableSet A) {S : Set A} (hS : MeasurableSet S)
    (x : ↥(Subtype.val '' S : Set Ω)) :
    ((moIsoComapSubtype μ hA hS x : S) : A).1 = x.1 := by unfold moIsoComapSubtype; rfl

@[simp] theorem moIsoComapSubtype_symm_apply {Ω : Type*} [MeasurableSpace Ω] [LinearOrder Ω]
    (μ : Measure Ω) {A : Set Ω} (hA : MeasurableSet A) {S : Set A} (hS : MeasurableSet S)
    (y : S) :
    ((moIsoComapSubtype μ hA hS).symm y : ↥(Subtype.val '' S : Set Ω)).1 = y.1.1 := by
  unfold moIsoComapSubtype; rfl

/-- Removing a `posRealLebMeasure`-null subset `A₀` does not change the comap integral over `A`. -/
theorem lintegral_comap_diff_null {A A₀ : Set PosRealLeb} (hA : MeasurableSet A)
    (hA₀ : MeasurableSet A₀) (hA₀_null : posRealLebMeasure A₀ = 0)
    (g : A → ℝ≥0∞) :
    ∫⁻ t : A, g t ∂(posRealLebMeasure.comap Subtype.val) =
      ∫⁻ t : ↥(A \ A₀), g ⟨t.1, t.2.1⟩ ∂(posRealLebMeasure.comap Subtype.val) := by
  let S : Set A := Subtype.val ⁻¹' (A \ A₀)
  have hS : MeasurableSet S := measurable_subtype_coe (hA.diff hA₀)
  have hS_compl : (posRealLebMeasure.comap Subtype.val : Measure A) Sᶜ = 0 := by
    rw [Measure.comap_apply₀ Subtype.val posRealLebMeasure Subtype.val_injective
      (fun s hs ↦ ((MeasurableEmbedding.subtype_coe hA).measurableSet_image.2
        hs).nullMeasurableSet) hS.compl.nullMeasurableSet]
    refine measure_mono_null (fun x ⟨y, hy, hyx⟩ ↦ ?_) hA₀_null
    by_contra hy0; exact hy ⟨hyx ▸ y.2, hyx ▸ hy0⟩
  have h_eq1 : ∫⁻ t : A, g t ∂(posRealLebMeasure.comap Subtype.val) =
      ∫⁻ t in S, g t ∂(posRealLebMeasure.comap Subtype.val) := by
    rw [← lintegral_add_compl g hS, Measure.restrict_eq_zero.2 hS_compl, lintegral_zero_measure,
      add_zero]
  rw [h_eq1, ← lintegral_subtype_comap hS]
  have himg : Subtype.val '' S = A \ A₀ := by
    ext x; exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hx ↦ ⟨⟨x, hx.1⟩, hx, rfl⟩⟩
  let iso := (moIsoSubtypeCast posRealLebMeasure himg.symm).trans
    (moIsoComapSubtype posRealLebMeasure hA hS)
  exact (measureIso_lintegral_comp_all iso.toMeasureIso (fun s : S ↦ g s.1)).symm.trans
    (lintegral_congr fun t ↦ by congr 1; exact Subtype.ext (by simp [iso]))

/-- Translation by `r - b` as an $\mathbb{MO}$-isomorphism from `{x : PosRealLeb | x.val < b}`
onto `{x : PosRealLeb | r - b < x.val ∧ x.val < r}`. -/
noncomputable def shiftIooMOIso {b r : ℝ} (hbr : b ≤ r) :
    MOIso (posRealLebMeasure.comap Subtype.val : Measure ↥{x : PosRealLeb | x.val < b})
      (posRealLebMeasure.comap Subtype.val :
        Measure ↥{x : PosRealLeb | r - b < x.val ∧ x.val < r}) :=
  let A : Set PosRealLeb := {x : PosRealLeb | x.val < b}
  let B : Set PosRealLeb := {x : PosRealLeb | r - b < x.val ∧ x.val < r}
  have hA : MeasurableSet A := measurableSet_lt measurable_posRealLeb_val measurable_const
  have hB : MeasurableSet B := (measurableSet_lt measurable_const measurable_posRealLeb_val).inter
    (measurableSet_lt measurable_posRealLeb_val measurable_const)
  have hIoi : NullMeasurableSet (Ioi (0 : ℝ)) volume := measurableSet_Ioi.nullMeasurableSet
  let fwd : A → B := fun x ↦
    ⟨⟨x.1.val + r - b, show 0 < x.1.val + r - b by
        have : 0 < x.1.val := x.1.mem; have : x.1.val < b := x.2; linarith⟩,
      ⟨by have : 0 < x.1.val := x.1.mem; linarith,
        by have : x.1.val < b := x.2; linarith⟩⟩
  let bwd : B → A := fun y ↦
    ⟨⟨y.1.val - (r - b), show 0 < y.1.val - (r - b) by
        have : r - b < y.1.val := y.2.1; linarith⟩,
      show y.1.val - (r - b) < b by have : y.1.val < r := y.2.2; linarith⟩
  let e : A ≃ B :=
    ⟨fwd, bwd, fun x ↦ Subtype.ext (LebesgueSub.ext (by dsimp [fwd, bwd]; ring)),
      fun y ↦ Subtype.ext (LebesgueSub.ext (by dsimp [fwd, bwd]; ring))⟩
  { toEquiv := e
    measurePreserving_toFun := mp_comap_equiv hA hB e fun U hU ↦ by
      have hU_sub : NullMeasurableSet (LebesgueSub.val '' (Subtype.val '' U)) volume :=
        (measurableSet_lebesgueSub_iff hIoi).1
          ((MeasurableEmbedding.subtype_coe hB).measurableSet_image.2 hU)
      have h_pre : LebesgueSub.val '' (Subtype.val '' (e ⁻¹' U)) =
          (· + (r - b)) ⁻¹' (LebesgueSub.val '' (Subtype.val '' U)) := by
        ext t; constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨(e x).1, ⟨e x, hx, rfl⟩, by dsimp [e, fwd]; ring⟩
        · rintro ⟨_, ⟨y, hy, rfl⟩, hty⟩
          dsimp only at hty
          have hy1 : r - b < y.1.val := y.2.1
          have hy2 : y.1.val < r := y.2.2
          have ht0 : 0 < t := by linarith
          have htb : t < b := by linarith
          let x : A := ⟨⟨t, ht0⟩, htb⟩
          have hex : e x = y := Subtype.ext (LebesgueSub.ext (by dsimp [e, fwd, x]; linarith))
          exact ⟨x.1, ⟨x, show e x ∈ U by rw [hex]; exact hy, rfl⟩, rfl⟩
      refine ⟨(MeasurableEmbedding.subtype_coe hA).measurableSet_image.1
        ((measurableSet_lebesgueSub_iff hIoi).2 (h_pre ▸ hU_sub.preimage
          (measurePreserving_add_right volume (r - b)).quasiMeasurePreserving)), ?_⟩
      rw [posRealLebMeasure_image_eq_volume, posRealLebMeasure_image_eq_volume, h_pre,
        measure_preimage_add_right]
    measurePreserving_symm := mp_comap_equiv hB hA e.symm fun V hV ↦ by
      have hV_sub : NullMeasurableSet (LebesgueSub.val '' (Subtype.val '' V)) volume :=
        (measurableSet_lebesgueSub_iff hIoi).1
          ((MeasurableEmbedding.subtype_coe hA).measurableSet_image.2 hV)
      have h_pre : LebesgueSub.val '' (Subtype.val '' (e.symm ⁻¹' V)) =
          (· + -(r - b)) ⁻¹' (LebesgueSub.val '' (Subtype.val '' V)) := by
        ext t; constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          exact ⟨(e.symm y).1, ⟨e.symm y, hy, rfl⟩, by dsimp [e, bwd]; ring⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, hty⟩
          dsimp only at hty
          have hx0 : 0 < x.1.val := x.1.mem
          have hxb : x.1.val < b := x.2
          have ht_lo : r - b < t := by linarith
          have ht_hi : t < r := by linarith
          have ht0 : 0 < t := by linarith
          let y : B := ⟨⟨t, ht0⟩, ⟨ht_lo, ht_hi⟩⟩
          have hey : e.symm y = x :=
            Subtype.ext (LebesgueSub.ext (by dsimp [e, bwd, y]; linarith))
          exact ⟨y.1, ⟨y, show e.symm y ∈ V by rw [hey]; exact hx, rfl⟩, rfl⟩
      refine ⟨(MeasurableEmbedding.subtype_coe hB).measurableSet_image.1
        ((measurableSet_lebesgueSub_iff hIoi).2 (h_pre ▸ hV_sub.preimage
          (measurePreserving_add_right volume (-(r - b))).quasiMeasurePreserving)), ?_⟩
      rw [posRealLebMeasure_image_eq_volume, posRealLebMeasure_image_eq_volume, h_pre,
        measure_preimage_add_right]
    strictMono_toFun := fun x₁ x₂ h ↦ by
      change x₁.1.val + r - b < x₂.1.val + r - b
      have hx : x₁.1.val < x₂.1.val := h
      linarith }

@[simp] theorem shiftIooMOIso_apply {b r : ℝ} (hbr : b ≤ r)
    (x : ↥{x : PosRealLeb | x.val < b}) :
    ((shiftIooMOIso hbr x : ↥{x : PosRealLeb | r - b < x.val ∧ x.val < r}) : PosRealLeb).val =
      x.1.val + r - b := by
  unfold shiftIooMOIso; rfl

/-! ### Garling Weights (`Definition 3.2`, `Remark 3.3`) -/

/-- A Garling pre-weight is a measurable positive nonincreasing function `W : ℝ → ℝ` on `(0, ∞)`
satisfying `W(t) → 0` as `t → ∞` and `∫₀^∞ W(t) dt = ∞`. -/
def IsGarlingPreWeight (W : ℝ → ℝ) : Prop :=
  Measurable (fun t : PosRealLeb ↦ W t.val) ∧
    (∀ t : ℝ, 0 < t → 0 < W t) ∧
    AntitoneOn W (Ioi 0) ∧
    Tendsto W atTop (𝓝 0) ∧
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (W t) = ⊤)

theorem isGarlingPreWeight_iff (W : ℝ → ℝ) :
    IsGarlingPreWeight W ↔
      Measurable (fun t : PosRealLeb ↦ W t.val) ∧
        (∀ t : ℝ, 0 < t → 0 < W t) ∧
        AntitoneOn W (Ioi 0) ∧
        Tendsto W atTop (𝓝 0) ∧
        (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (W t) = ⊤) := Iff.rfl

theorem IsGarlingPreWeight.measurable {W : ℝ → ℝ} (hW : IsGarlingPreWeight W) :
    Measurable (fun t : PosRealLeb ↦ W t.val) := hW.1

theorem IsGarlingPreWeight.pos {W : ℝ → ℝ} (hW : IsGarlingPreWeight W) {t : ℝ} (ht : 0 < t) :
    0 < W t := hW.2.1 t ht

theorem IsGarlingPreWeight.antitoneOn {W : ℝ → ℝ} (hW : IsGarlingPreWeight W) :
    AntitoneOn W (Ioi 0) := hW.2.2.1

theorem IsGarlingPreWeight.tendsto_zero {W : ℝ → ℝ} (hW : IsGarlingPreWeight W) :
    Tendsto W atTop (𝓝 0) := hW.2.2.2.1

theorem IsGarlingPreWeight.lintegral_Ioi_eq_top {W : ℝ → ℝ} (hW : IsGarlingPreWeight W) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (W t) = ⊤ := hW.2.2.2.2

/-- A Garling weight is a Garling pre-weight additionally integrable over `(0, 1]`. -/
def IsGarlingWeight (W : ℝ → ℝ) : Prop :=
  IsGarlingPreWeight W ∧ (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (W t) < ⊤)

theorem isGarlingWeight_iff (W : ℝ → ℝ) :
    IsGarlingWeight W ↔
      IsGarlingPreWeight W ∧ (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (W t) < ⊤) := Iff.rfl

theorem IsGarlingWeight.isGarlingPreWeight {W : ℝ → ℝ} (hW : IsGarlingWeight W) :
    IsGarlingPreWeight W := hW.1

theorem IsGarlingWeight.lintegral_Ioc_lt_top {W : ℝ → ℝ} (hW : IsGarlingWeight W) :
    ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (W t) < ⊤ := hW.2

/-- A Garling weight is integrable over `(0, r)` for every `r : ℝ`. -/
theorem IsGarlingWeight.lintegral_Ioo_lt_top {W : ℝ → ℝ} (hW : IsGarlingWeight W) (r : ℝ) :
    ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (W t) < ⊤ := by
  rcases le_or_gt r 1 with hr | hr
  · exact (lintegral_mono_set (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hr))).trans_lt hW.2
  · have h_sub : Ioo (0 : ℝ) r ⊆ Ioc (0 : ℝ) 1 ∪ Ico (1 : ℝ) r := fun t ⟨ht0, htr⟩ ↦ by
      rcases le_or_gt t 1 with h | h <;> [exact Or.inl ⟨ht0, h⟩; exact Or.inr ⟨h.le, htr⟩]
    have h_tail : ∫⁻ t in Ico (1 : ℝ) r, ENNReal.ofReal (W t) < ⊤ := by
      have h_le : ∀ t ∈ Ico (1 : ℝ) r, ENNReal.ofReal (W t) ≤ ENNReal.ofReal (W 1) := fun t ht ↦
        ENNReal.ofReal_le_ofReal (hW.1.antitoneOn (mem_Ioi.2 zero_lt_one)
          (mem_Ioi.2 (zero_lt_one.trans_le ht.1)) ht.1)
      calc ∫⁻ t in Ico (1 : ℝ) r, ENNReal.ofReal (W t)
        _ ≤ ∫⁻ _ in Ico (1 : ℝ) r, ENNReal.ofReal (W 1) :=
            setLIntegral_mono_ae measurable_const.aemeasurable (ae_of_all _ h_le)
        _ = ENNReal.ofReal (W 1) * volume (Ico (1 : ℝ) r) := setLIntegral_const _ _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)
    exact ((lintegral_mono_set h_sub).trans (lintegral_union_le _ _ _)).trans_lt
      (ENNReal.add_lt_top.2 ⟨hW.2, h_tail⟩)

/-! ### Garling Function Norm and Completeness (`Definition 3.2`, `Proposition 4.1`) -/

private noncomputable def garlingTerm (W : ℝ → ℝ) (p : ℝ) (f : PosRealLeb → ℝ≥0∞)
    (E F : {S : Set PosRealLeb // MeasurableSet S})
    (m : MOIso (posRealLebMeasure.comap Subtype.val : Measure E.1)
      (posRealLebMeasure.comap Subtype.val : Measure F.1)) : ℝ≥0∞ :=
  (∫⁻ t : E.1, (f (m t).1) ^ p * ENNReal.ofReal (W t.1.val)
    ∂(posRealLebMeasure.comap Subtype.val)) ^ (1 / p)

private lemma garlingTerm_eq_withDensity {W : ℝ → ℝ} (hW : IsGarlingPreWeight W) {p : ℝ}
    {f : PosRealLeb → ℝ≥0∞} (hf : Measurable f)
    (E F : {S : Set PosRealLeb // MeasurableSet S})
    (m : MOIso (posRealLebMeasure.comap Subtype.val : Measure E.1)
      (posRealLebMeasure.comap Subtype.val : Measure F.1)) :
    garlingTerm W p f E F m =
      (∫⁻ t : E.1, (f (m t).1) ^ p
        ∂((posRealLebMeasure.comap Subtype.val : Measure E.1).withDensity
          (fun t : E.1 ↦ ENNReal.ofReal (W t.1.val)))) ^ (1 / p) := by
  let μE : Measure E.1 := posRealLebMeasure.comap Subtype.val
  let wE : E.1 → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (W t.1.val)
  have hwE : Measurable wE :=
    ENNReal.measurable_ofReal.comp (hW.measurable.comp measurable_subtype_coe)
  have hfm : Measurable fun t : E.1 ↦ (f (m t).1) ^ p :=
    (hf.comp (measurable_subtype_coe.comp m.toMeasureIso.measurable)).pow_const p
  rw [garlingTerm, lintegral_withDensity_eq_lintegral_mul μE hwE hfm]
  congr 1; exact lintegral_congr fun t ↦ mul_comm _ _

private lemma quasiMeasurePreserving_coe_moIso {E F : Set PosRealLeb} (hF : MeasurableSet F)
    (m : MOIso (posRealLebMeasure.comap Subtype.val : Measure E)
      (posRealLebMeasure.comap Subtype.val : Measure F)) :
    QuasiMeasurePreserving (fun t : E ↦ (m t).1)
      (posRealLebMeasure.comap Subtype.val : Measure E) posRealLebMeasure := by
  have h_val : QuasiMeasurePreserving (Subtype.val : F → PosRealLeb)
      (posRealLebMeasure.comap Subtype.val : Measure F) posRealLebMeasure := by
    refine ⟨measurable_subtype_coe.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
    rw [Measure.map_apply measurable_subtype_coe hs,
      Measure.comap_apply₀ Subtype.val posRealLebMeasure Subtype.val_injective
        (fun t ht ↦ ((MeasurableEmbedding.subtype_coe hF).measurableSet_image.2
          ht).nullMeasurableSet) ((measurable_subtype_coe hs).nullMeasurableSet)]
    exact measure_mono_null (image_preimage_subset _ _) hs0
  exact h_val.comp m.toMeasureIso.quasiMeasurePreserving

/-- The Garling function norm `ρ_G` on `(0, ∞)` associated to a Garling pre-weight `W` and
exponent `1 ≤ p`. -/
noncomputable def garlingFunctionNorm (W : ℝ → ℝ) (hW : IsGarlingPreWeight W) (p : ℝ)
    (hp : 1 ≤ p) : FunctionNorm posRealLebMeasure where
  toFun f := ⨆ (E : {E : Set PosRealLeb // MeasurableSet E})
    (F : {F : Set PosRealLeb // MeasurableSet F})
    (m : MOIso (posRealLebMeasure.comap Subtype.val : Measure E.1)
      (posRealLebMeasure.comap Subtype.val : Measure F.1)),
    garlingTerm W p f E F m
  add_le' {f g} hf hg := by
    refine iSup_le fun E ↦ iSup_le fun F ↦ iSup_le fun m ↦ ?_
    rw [garlingTerm_eq_withDensity hW (hf.add hg) E F m]
    let ν := (posRealLebMeasure.comap Subtype.val : Measure E.1).withDensity
      (fun t : E.1 ↦ ENNReal.ofReal (W t.1.val))
    have hfm : Measurable fun t : E.1 ↦ f (m t).1 :=
      hf.comp (measurable_subtype_coe.comp m.toMeasureIso.measurable)
    have hgm : Measurable fun t : E.1 ↦ g (m t).1 :=
      hg.comp (measurable_subtype_coe.comp m.toMeasureIso.measurable)
    refine (ENNReal.lintegral_Lp_add_le (μ := ν) hfm.aemeasurable hgm.aemeasurable hp).trans
      (add_le_add ?_ ?_)
    · rw [← garlingTerm_eq_withDensity hW hf E F m]
      exact le_iSup_of_le E (le_iSup_of_le F (le_iSup_of_le m le_rfl))
    · rw [← garlingTerm_eq_withDensity hW hg E F m]
      exact le_iSup_of_le E (le_iSup_of_le F (le_iSup_of_le m le_rfl))
  smul' {a} _ {f} _ := by
    have hp_pos : 0 < p := zero_lt_one.trans_le hp
    have hap : ENNReal.ofReal a ^ p ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top
    simp_rw [garlingTerm]
    have h_term : ∀ (E F : {S : Set PosRealLeb // MeasurableSet S})
        (m : MOIso (posRealLebMeasure.comap Subtype.val : Measure E.1)
          (posRealLebMeasure.comap Subtype.val : Measure F.1)),
        (∫⁻ t : E.1, (ENNReal.ofReal a * f (m t).1) ^ p * ENNReal.ofReal (W t.1.val)
          ∂(posRealLebMeasure.comap Subtype.val)) ^ (1 / p) =
          ENNReal.ofReal a *
            (∫⁻ t : E.1, (f (m t).1) ^ p * ENNReal.ofReal (W t.1.val)
              ∂(posRealLebMeasure.comap Subtype.val)) ^ (1 / p) := fun E F m ↦ by
      have h_eq :
          (fun t : E.1 ↦ (ENNReal.ofReal a * f (m t).1) ^ p * ENNReal.ofReal (W t.1.val)) =
          fun t : E.1 ↦ ENNReal.ofReal a ^ p * ((f (m t).1) ^ p * ENNReal.ofReal (W t.1.val)) := by
        ext t; rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, mul_assoc]
      rw [h_eq, lintegral_const_mul' _ _ hap, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
    simp_rw [h_term, ← ENNReal.mul_iSup]
  eq_zero_iff' {f} hf := by
    have hp_pos : 0 < p := zero_lt_one.trans_le hp
    constructor
    · intro h0
      let U : {S : Set PosRealLeb // MeasurableSet S} := ⟨univ, MeasurableSet.univ⟩
      have hU := le_antisymm
        (le_trans (le_iSup_of_le U (le_iSup_of_le U (le_iSup_of_le (MOIso.refl _) le_rfl))) h0.le)
        zero_le
      have hU0 : ∫⁻ t : U.1, (f t.1) ^ p * ENNReal.ofReal (W t.1.val)
          ∂(posRealLebMeasure.comap Subtype.val) = 0 :=
        (ENNReal.rpow_eq_zero_iff.1 hU).elim And.left fun h ↦
          absurd h.2 (one_div_pos.2 hp_pos).not_gt
      have h_meas : Measurable fun t : U.1 ↦ (f t.1) ^ p * ENNReal.ofReal (W t.1.val) :=
        ((hf.comp measurable_subtype_coe).pow_const p).mul
          (ENNReal.measurable_ofReal.comp (hW.measurable.comp measurable_subtype_coe))
      rw [lintegral_eq_zero_iff h_meas] at hU0
      have h_univ : ∀ᵐ t : U.1 ∂(posRealLebMeasure.comap Subtype.val), f t.1 = 0 := by
        filter_upwards [hU0] with t ht
        rcases mul_eq_zero.1 ht with hfp | hW0
        · exact (ENNReal.rpow_eq_zero_iff.1 hfp).elim And.left fun h ↦ absurd h.2 hp_pos.not_gt
        · exact absurd hW0 (ENNReal.ofReal_pos.2 (hW.pos t.1.mem)).ne'
      let ιU : PosRealLeb → U.1 := fun x ↦ ⟨x, trivial⟩
      have hιU_m : Measurable ιU := Measurable.subtype_mk measurable_id
      have h_qmp : QuasiMeasurePreserving ιU
          posRealLebMeasure (posRealLebMeasure.comap Subtype.val : Measure U.1) := by
        refine ⟨hιU_m.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
        rw [Measure.comap_apply₀ Subtype.val posRealLebMeasure Subtype.val_injective
          (fun t ht ↦ ((MeasurableEmbedding.subtype_coe U.2).measurableSet_image.2
            ht).nullMeasurableSet) hs.nullMeasurableSet] at hs0
        rw [Measure.map_apply hιU_m hs]
        have h_eq : ιU ⁻¹' s = Subtype.val '' s := by
          ext x; exact ⟨fun hx ↦ ⟨⟨x, trivial⟩, hx, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩
        rwa [h_eq]
      exact h_qmp.ae h_univ
    · intro hae
      refine le_antisymm (iSup_le fun E ↦ iSup_le fun F ↦ iSup_le fun m ↦ ?_) zero_le
      have hae_m : (fun t : E.1 ↦ f (m t).1) =ᵐ[posRealLebMeasure.comap Subtype.val] 0 :=
        (quasiMeasurePreserving_coe_moIso F.2 m).ae hae
      have h_int0 : ∫⁻ t : E.1, (f (m t).1) ^ p * ENNReal.ofReal (W t.1.val)
          ∂(posRealLebMeasure.comap Subtype.val) = 0 := by
        refine (lintegral_eq_zero_iff' ?_).2 ?_
        · exact (((hf.comp (measurable_subtype_coe.comp m.toMeasureIso.measurable)).pow_const
            p).mul (ENNReal.measurable_ofReal.comp
              (hW.measurable.comp measurable_subtype_coe))).aemeasurable
        · filter_upwards [hae_m] with t ht; simp [ht, ENNReal.zero_rpow_of_pos hp_pos]
      rw [garlingTerm, h_int0, ENNReal.zero_rpow_of_pos (one_div_pos.2 hp_pos)]
  mono' _ _ hfg := by
    refine iSup_mono fun E ↦ iSup_mono fun F ↦ iSup_mono fun m ↦ ?_
    unfold garlingTerm; gcongr; exact hfg (m _)

theorem garlingFunctionNorm_apply (W : ℝ → ℝ) (hW : IsGarlingPreWeight W) (p : ℝ) (hp : 1 ≤ p)
    (f : PosRealLeb → ℝ≥0∞) :
    garlingFunctionNorm W hW p hp f =
      ⨆ (E : {E : Set PosRealLeb // MeasurableSet E})
        (F : {F : Set PosRealLeb // MeasurableSet F})
        (m : MOIso (posRealLebMeasure.comap Subtype.val : Measure E.1)
          (posRealLebMeasure.comap Subtype.val : Measure F.1)),
        (∫⁻ t : E.1, (f (m t).1) ^ p * ENNReal.ofReal (W t.1.val)
          ∂(posRealLebMeasure.comap Subtype.val)) ^ (1 / p) := by
  unfold garlingFunctionNorm garlingTerm; rfl

/-- Countable subadditivity of `garlingFunctionNorm`. -/
theorem garlingFunctionNorm_tsum_le (W : ℝ → ℝ) (hW : IsGarlingPreWeight W) (p : ℝ) (hp : 1 ≤ p)
    (g : ℕ → PosRealLeb → ℝ≥0∞) (hg : ∀ k, Measurable (g k)) :
    garlingFunctionNorm W hW p hp (fun x ↦ ∑' k, g k x) ≤
      ∑' k, garlingFunctionNorm W hW p hp (g k) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  let ρ := garlingFunctionNorm W hW p hp
  have h_fin : ∀ n : ℕ, ρ (fun x ↦ ∑ k ∈ Finset.range n, g k x) ≤
      ∑ k ∈ Finset.range n, ρ (g k) := fun n ↦ by
    induction n with
    | zero => exact ρ.zero_apply.le
    | succ n ih =>
      simp_rw [Finset.sum_range_succ]
      exact (ρ.add_le (Finset.measurable_sum _ fun k _ ↦ hg k) (hg n)).trans
        (add_le_add ih le_rfl)
  refine iSup_le fun E ↦ iSup_le fun F ↦ iSup_le fun m ↦ ?_
  have h_tsum_m : Measurable fun x ↦ ∑' k, g k x := by
    rw [show (fun x ↦ ∑' k, g k x) = fun x ↦ ⨆ n : ℕ, ∑ k ∈ Finset.range n, g k x from by
      ext x; exact ENNReal.tsum_eq_iSup_nat]
    exact Measurable.iSup fun n ↦ Finset.measurable_sum _ fun k _ ↦ hg k
  change garlingTerm W p (fun x ↦ ∑' k, g k x) E F m ≤ ∑' k, ρ (g k)
  rw [garlingTerm_eq_withDensity hW h_tsum_m E F m]
  let ν := (posRealLebMeasure.comap Subtype.val : Measure E.1).withDensity
    (fun t : E.1 ↦ ENNReal.ofReal (W t.1.val))
  let S : ℕ → E.1 → ℝ≥0∞ := fun n t ↦ (∑ k ∈ Finset.range n, g k (m t).1) ^ p
  have hS_m : ∀ n, Measurable (S n) := fun n ↦
    (Finset.measurable_sum _ fun k _ ↦
      (hg k).comp (measurable_subtype_coe.comp m.toMeasureIso.measurable)).pow_const p
  have hS_mono : Monotone S := fun _ _ h t ↦
    ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.range_mono h)) hp_pos.le
  have h_eq_sup : (fun t : E.1 ↦ (∑' k, g k (m t).1) ^ p) = fun t ↦ ⨆ n, S n t := by
    ext t; simp only [S, ENNReal.tsum_eq_iSup_nat, ENNReal.iSup_rpow_of_pos hp_pos]
  rw [h_eq_sup, lintegral_iSup hS_m hS_mono, ENNReal.iSup_rpow_of_pos (one_div_pos.2 hp_pos)]
  refine iSup_le fun n ↦ ?_
  have h_eq_n : (∫⁻ t : E.1, S n t ∂ν) ^ (1 / p) =
      garlingTerm W p (fun x ↦ ∑ k ∈ Finset.range n, g k x) E F m :=
    (garlingTerm_eq_withDensity hW (Finset.measurable_sum _ fun k _ ↦ hg k) E F m).symm
  rw [h_eq_n]
  refine le_trans ?_ ((h_fin n).trans (sum_le_tsum (Finset.range n)))
  dsimp only [ρ]
  exact le_iSup_of_le E (le_iSup_of_le F (le_iSup_of_le m le_rfl))

/-- The Garling function space `G_{W,p}(0, ∞)` associated to a Garling pre-weight `W` and exponent
`1 ≤ p`. -/
abbrev GarlingSpace (W : ℝ → ℝ) (hW : IsGarlingPreWeight W) (p : ℝ) (hp : 1 ≤ p) : Type :=
  FunctionSpace (garlingFunctionNorm W hW p hp)

/-- Every Garling function space `G_{W,p}(0, ∞)` is a Banach space. -/
instance instCompleteSpaceGarlingSpace (W : ℝ → ℝ) (hW : IsGarlingPreWeight W) (p : ℝ)
    (hp : 1 ≤ p) : CompleteSpace (GarlingSpace W hW p hp) :=
  FunctionSpace.completeSpace_of_tsum_le (garlingFunctionNorm_tsum_le W hW p hp)

/-! ### Subrearrangement-Invariance of Garling Function Spaces (`Proposition 3.4`) -/

private noncomputable def moIsoRestrictPreimageSub {E F D : Set PosRealLeb}
    (hE : MeasurableSet E) (hF : MeasurableSet F) (hD : MeasurableSet D)
    (m : MOIso (posRealLebMeasure.comap Subtype.val : Measure E)
      (posRealLebMeasure.comap Subtype.val : Measure F)) :
    MOIso (posRealLebMeasure.comap Subtype.val :
        Measure ↥(Subtype.val '' (m ⁻¹' (Subtype.val ⁻¹' D : Set F) : Set E)))
      (posRealLebMeasure.comap Subtype.val : Measure ↥(F ∩ D)) :=
  let FD : Set F := Subtype.val ⁻¹' D
  let hFD : MeasurableSet FD := measurable_subtype_coe hD
  let h_img : Subtype.val '' FD = F ∩ D := by
    ext x; exact ⟨by rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩, fun ⟨hxF, hxD⟩ ↦ ⟨⟨x, hxF⟩, hxD, rfl⟩⟩
  (moIsoComapSubtype posRealLebMeasure hE (m.toMeasureIso.measurable hFD)).trans
    ((m.restrictPreimage hFD).trans
      ((moIsoComapSubtype posRealLebMeasure hF hFD).symm.trans
        (moIsoSubtypeCast posRealLebMeasure h_img)))

private noncomputable def moIsoSymmRestrictSub {D F : Set PosRealLeb}
    (hD : MeasurableSet D) (hF : MeasurableSet F)
    (n : MOIso posRealLebMeasure (posRealLebMeasure.comap Subtype.val : Measure D)) :
    MOIso (posRealLebMeasure.comap Subtype.val : Measure ↥(F ∩ D))
      (posRealLebMeasure.comap Subtype.val :
        Measure ↥(n.symm '' (Subtype.val ⁻¹' F : Set D))) :=
  let DF : Set D := Subtype.val ⁻¹' F
  let hDF : MeasurableSet DF := measurable_subtype_coe hF
  let h_img : Subtype.val '' DF = F ∩ D := by
    ext x; exact ⟨by rintro ⟨y, hy, rfl⟩; exact ⟨hy, y.2⟩, fun ⟨hxF, hxD⟩ ↦ ⟨⟨x, hxD⟩, hxF, rfl⟩⟩
  (moIsoSubtypeCast posRealLebMeasure h_img.symm).trans
    ((moIsoComapSubtype posRealLebMeasure hD hDF).trans (n.symm.restrictImage hDF))

private noncomputable def moIsoCompRightSub {A B D : Set PosRealLeb}
    (hB : MeasurableSet B) (hD : MeasurableSet D)
    (ℓ : MOIso (posRealLebMeasure.comap Subtype.val : Measure A)
      (posRealLebMeasure.comap Subtype.val : Measure B))
    (n : MOIso posRealLebMeasure (posRealLebMeasure.comap Subtype.val : Measure D)) :
    MOIso (posRealLebMeasure.comap Subtype.val : Measure A)
      (posRealLebMeasure.comap Subtype.val : Measure ↥(Subtype.val '' (n '' B))) :=
  have hnB : MeasurableSet (n '' B) := by
    change MeasurableSet (n.toEquiv '' B)
    rw [n.toEquiv.image_eq_preimage_symm]; exact n.toMeasureIso.measurable_symm hB
  ℓ.trans ((n.restrictImage hB).trans (moIsoComapSubtype posRealLebMeasure hD hnB).symm)

/-- Every Garling function norm is subrearrangement-invariant. -/
theorem garlingFunctionNorm_isSubrearrangementInvariant (W : ℝ → ℝ) (hW : IsGarlingPreWeight W)
    (p : ℝ) (hp : 1 ≤ p) :
    (garlingFunctionNorm W hW p hp).IsSubrearrangementInvariant := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rw [FunctionNorm.isSubrearrangementInvariant_iff]
  intro f D hD n
  let ρ := garlingFunctionNorm W hW p hp
  let g_rep : PosRealLeb → ℝ := f.val.aestronglyMeasurable.mk f.val
  have hg_mble : Measurable g_rep := f.val.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let g_norm : PosRealLeb → ℝ≥0∞ := fun ω ↦ ‖g_rep ω‖ₑ
  let g_comp : PosRealLeb → ℝ≥0∞ := fun ω ↦ g_norm (n ω).1
  let g_ind : PosRealLeb → ℝ≥0∞ := fun ω ↦ ‖D.indicator g_rep ω‖ₑ
  have hg_norm_mble : Measurable g_norm := hg_mble.eNorm
  have hg_comp_mble : Measurable g_comp :=
    hg_norm_mble.comp (measurable_subtype_coe.comp n.toMeasureIso.measurable)
  have hg_ind_mble : Measurable g_ind := (hg_mble.indicator hD).eNorm
  have h_comp_ae : g_comp =ᵐ[posRealLebMeasure] fun ω ↦ ‖moPrecomp hD n f.val ω‖ₑ := by
    have hae_m :=
      (moIso_coe_quasiMeasurePreserving hD n).ae f.val.aestronglyMeasurable.ae_eq_mk.symm
    filter_upwards [hae_m, moPrecomp_eq_mk hD n f.val] with ω h1 h2
    change ‖(f.val.aestronglyMeasurable.mk f.val) ((Subtype.val ∘ ⇑n) ω)‖ₑ = _
    rw [h1]
    exact congrArg (‖·‖ₑ) h2.symm
  have h_ind_ae : g_ind =ᵐ[posRealLebMeasure] fun ω ↦ ‖(f.indicator hD).val ω‖ₑ := by
    filter_upwards [f.val.aestronglyMeasurable.ae_eq_mk,
      AEEqFun.coeFn_mk (D.indicator f.val) (f.val.aestronglyMeasurable.indicator hD)]
      with ω h1 h2
    rw [FunctionSpace.val_indicator, h2]
    dsimp only [g_ind, g_rep]
    by_cases hω : ω ∈ D
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, h1]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
  rw [ρ.evalAEEqFun_eq_of_ae_eq hg_comp_mble h_comp_ae,
    ρ.evalAEEqFun_eq_of_ae_eq hg_ind_mble h_ind_ae]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun A ↦ iSup_le fun B ↦ iSup_le fun ℓ ↦ ?_
    have hB' : MeasurableSet (Subtype.val '' (n '' B.1)) := by
      have hnB : MeasurableSet (n '' B.1) := by
        change MeasurableSet (n.toEquiv '' B.1)
        rw [n.toEquiv.image_eq_preimage_symm]; exact n.toMeasureIso.measurable_symm B.2
      exact (MeasurableEmbedding.subtype_coe hD).measurableSet_image.2 hnB
    let ℓ' := moIsoCompRightSub B.2 hD ℓ n
    have h_val_eq : ∀ t : A.1, (ℓ' t).1 = (n (ℓ t).1).1 := fun t ↦ by
      dsimp only [ℓ', moIsoCompRightSub]
      rw [MOIso.trans_apply, MOIso.trans_apply, moIsoComapSubtype_symm_apply,
        MOIso.restrictImage_apply]
    have h_int_eq :
        ∫⁻ t : A.1, (g_comp (ℓ t).1) ^ p * ENNReal.ofReal (W t.1.val)
          ∂(posRealLebMeasure.comap Subtype.val) =
        ∫⁻ t : A.1, (g_ind (ℓ' t).1) ^ p * ENNReal.ofReal (W t.1.val)
          ∂(posRealLebMeasure.comap Subtype.val) :=
      lintegral_congr fun t ↦ by
        have hmem : (ℓ' t).1 ∈ D := by rw [h_val_eq]; exact (n (ℓ t).1).2
        dsimp only [g_ind, g_comp, g_norm]
        rw [Set.indicator_of_mem hmem, h_val_eq t]
    change garlingTerm W p g_comp A B ℓ ≤ ρ g_ind
    rw [garlingTerm, h_int_eq]
    exact le_iSup_of_le A (le_iSup_of_le ⟨_, hB'⟩ (le_iSup_of_le ℓ' le_rfl))
  · refine iSup_le fun E ↦ iSup_le fun F ↦ iSup_le fun m ↦ ?_
    let S : Set E.1 := m ⁻¹' (Subtype.val ⁻¹' D : Set F.1)
    have hS : MeasurableSet S := m.toMeasureIso.measurable (measurable_subtype_coe hD)
    let E' : Set PosRealLeb := Subtype.val '' S
    have hE' : MeasurableSet E' := (MeasurableEmbedding.subtype_coe E.2).measurableSet_image.2 hS
    let F' : Set PosRealLeb := n.symm '' (Subtype.val ⁻¹' F.1 : Set D)
    have hF' : MeasurableSet F' := by
      change MeasurableSet (n.symm.toMeasureIso.toEquiv '' (Subtype.val ⁻¹' F.1 : Set D))
      rw [Equiv.image_eq_preimage_symm]
      exact n.toMeasureIso.measurable (measurable_subtype_coe F.2)
    let m' := (moIsoRestrictPreimageSub E.2 F.2 hD m).trans (moIsoSymmRestrictSub hD F.2 n)
    have h_sub_E : E' ⊆ E.1 := by rintro _ ⟨a, _, rfl⟩; exact a.2
    have h_m'_val : ∀ t : E', (n (m' t).1).1 = (m ⟨t.1, h_sub_E t.2⟩).1 := fun t ↦ by
      dsimp only [m', moIsoRestrictPreimageSub, moIsoSymmRestrictSub]
      simp only [MOIso.trans_apply, MOIso.restrictImage_apply, n.apply_symm_apply,
        moIsoComapSubtype_apply, moIsoSubtypeCast_apply, moIsoComapSubtype_symm_apply]
      rw [MOIso.restrictPreimage_apply]
      congr 1
    have h_ind : (fun t : E.1 ↦ (g_ind (m t).1) ^ p * ENNReal.ofReal (W t.1.val)) =
        S.indicator (fun t : E.1 ↦ (g_norm (m t).1) ^ p * ENNReal.ofReal (W t.1.val)) := by
      ext t; by_cases ht : t ∈ S
      · have hmD : (m t).1 ∈ D := ht
        simp [ht, g_ind, g_norm, Set.indicator_of_mem hmD]
      · have hmD : (m t).1 ∉ D := ht
        simp [ht, g_ind, Set.indicator_of_notMem hmD, ENNReal.zero_rpow_of_pos hp_pos]
    let isoE := moIsoComapSubtype posRealLebMeasure E.2 hS
    have h_lhs :
        ∫⁻ t : E.1, (g_ind (m t).1) ^ p * ENNReal.ofReal (W t.1.val)
          ∂(posRealLebMeasure.comap Subtype.val) =
        ∫⁻ t : E', (g_comp (m' t).1) ^ p * ENNReal.ofReal (W t.1.val)
          ∂(posRealLebMeasure.comap Subtype.val) := by
      rw [h_ind, lintegral_indicator hS, ← lintegral_subtype_comap hS]
      have h_eq_fn : (fun t : E' ↦ (g_norm (m (isoE t).1).1) ^ p * ENNReal.ofReal (W t.1.val)) =
          fun t : E' ↦ (g_comp (m' t).1) ^ p * ENNReal.ofReal (W t.1.val) := by
        ext t; have h1 : (isoE t).1 = ⟨t.1, h_sub_E t.2⟩ :=
          Subtype.ext (moIsoComapSubtype_apply posRealLebMeasure E.2 hS t)
        rw [h1, ← h_m'_val t]
      rw [← h_eq_fn]
      exact (measureIso_lintegral_comp_all isoE.toMeasureIso
        (fun s : S ↦ (g_norm (m s.1).1) ^ p * ENNReal.ofReal (W s.1.1.val))).symm.trans
        (lintegral_congr fun t ↦ by simp [isoE])
    change garlingTerm W p g_ind E F m ≤ ρ g_comp
    rw [garlingTerm, h_lhs]
    exact le_iSup_of_le ⟨E', hE'⟩ (le_iSup_of_le ⟨F', hF'⟩ (le_iSup_of_le m' le_rfl))

/-! ### Layer-Cake Formula and Measure-Preserving Change of Variables (`Prop 3.6`, `Cor 3.7`) -/

/-- Layer-cake distribution integral formula for a nonnegative measurable function. -/
theorem distribution_lintegral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) :
    ∫⁻ ω, f ω ∂μ = ∫⁻ s in Ioi (0 : ℝ), μ {ω | ENNReal.ofReal s < f ω} := by
  simpa using TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μ hf one_pos

/-- Integrability of a real measurable function via finiteness of its distribution-function
integral. -/
theorem integrable_iff_lintegral_distribution_lt_top {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) :
    Integrable f μ ↔ ∫⁻ s in Ioi (0 : ℝ), μ {ω | ENNReal.ofReal s < ‖f ω‖ₑ} < ⊤ := by
  rw [← integrable_norm_iff hf, Integrable]
  simp only [hf.norm, true_and, hasFiniteIntegral_iff_eNorm, eNorm_norm]
  rw [distribution_lintegral μ hf.eNorm]

/-- Bochner integral layer-cake formula for an integrable real-valued function. -/
theorem distribution_integral_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {f : Ω → ℝ}
    (hf : Integrable f μ) :
    ∫ ω, |f ω| ∂μ = ∫ s in Ioi (0 : ℝ), μ.real {ω | s < |f ω|} :=
  hf.abs.integral_eq_integral_meas_lt (ae_of_all _ fun _ ↦ abs_nonneg _)

/-- When every positive superlevel set has finite measure, `Integrable f μ` is equivalent to
Lebesgue integrability of the real-valued distribution function. -/
theorem integrable_iff_integrableOn_distribution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (h_fin : ∀ s : ℝ, 0 < s → μ {ω | s < |f ω|} < ⊤) :
    Integrable f μ ↔ IntegrableOn (fun s ↦ μ.real {ω | s < |f ω|}) (Ioi 0) := by
  have h_dist_meas : Measurable fun s : ℝ ↦ μ.real {ω | s < |f ω|} :=
    Measurable.ennreal_toReal (Antitone.measurable fun _ _ h ↦
      measure_mono fun _ hx ↦ lt_of_le_of_lt h hx)
  have h_nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun s : ℝ ↦ μ.real {ω | s < |f ω|} :=
    ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg
  have h_eq : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (μ.real {ω | s < |f ω|}) =
      ∫⁻ s in Ioi (0 : ℝ), μ {ω | ENNReal.ofReal s < ‖f ω‖ₑ} := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs0 : 0 ≤ s := (mem_Ioi.1 hs).le
    rw [measureReal_def, ENNReal.ofReal_toReal (h_fin s hs).ne]
    congr 1; ext ω
    simp [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs0]
  rw [integrable_iff_lintegral_distribution_lt_top μ hf, IntegrableOn, Integrable,
    hasFiniteIntegral_iff_ofReal h_nn, h_eq]
  exact ⟨fun h ↦ ⟨h_dist_meas.aestronglyMeasurable, h⟩, fun h ↦ h.2⟩

/-- Change of variables along a measure-preserving map between measurable subsets of `(0, ∞)`. -/
theorem lintegral_comp_measurePreserving {E F : Set PosRealLeb} (m : E → F)
    (hm : MeasurePreserving m (posRealLebMeasure.comap Subtype.val)
      (posRealLebMeasure.comap Subtype.val))
    {f : PosRealLeb → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : E, f (m x).1 ∂(posRealLebMeasure.comap Subtype.val) =
      ∫⁻ y : F, f y.1 ∂(posRealLebMeasure.comap Subtype.val) := by
  have hmf : Measurable (fun y : F ↦ f y.1) := hf.comp measurable_subtype_coe
  exact (mpt_equimeasurable hm hmf).2.lintegral_eq (hmf.comp hm.measurable).aemeasurable
    hmf.aemeasurable

/-- Set-integral change of variables along a measure-preserving map between measurable subsets of
`(0, ∞)`. -/
theorem setLIntegral_comp_measurePreserving {E F : Set PosRealLeb} (hF : MeasurableSet F)
    (m : E → F)
    (hm : MeasurePreserving m (posRealLebMeasure.comap Subtype.val)
      (posRealLebMeasure.comap Subtype.val))
    {f : PosRealLeb → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : E, f (m x).1 ∂(posRealLebMeasure.comap Subtype.val) =
      ∫⁻ y in F, f y ∂posRealLebMeasure := by
  rw [lintegral_comp_measurePreserving m hm hf, lintegral_subtype_comap hF]

/-! ### Monotone-Support Supremum Formula (`Lemma 3.5`) -/

private lemma moIso_order_lower {b : ℝ} {E₀ D₀ E' : Set PosRealLeb}
    (hBD_m : MeasurableSet ({x : PosRealLeb | x.val < b} \ D₀))
    (hEE_m : MeasurableSet (E' \ E₀)) (hD₀_null : posRealLebMeasure D₀ = 0)
    (n : MOIso (posRealLebMeasure.comap Subtype.val :
        Measure ↥({x : PosRealLeb | x.val < b} \ D₀))
      (posRealLebMeasure.comap Subtype.val : Measure ↥(E' \ E₀)))
    (t : ↥({x : PosRealLeb | x.val < b} \ D₀)) :
    t.1.val ≤ (n t).1.val := by
  let BD : Set PosRealLeb := {x : PosRealLeb | x.val < b} \ D₀
  let EE : Set PosRealLeb := E' \ E₀
  let Lt : Set BD := {y : BD | y.1.val < t.1.val}
  have hLt_m : MeasurableSet Lt :=
    measurableSet_lt (measurable_posRealLeb_val.comp measurable_subtype_coe) measurable_const
  have hLt_img : LebesgueSub.val '' (Subtype.val '' Lt : Set PosRealLeb) =
      Ioo 0 t.1.val \ LebesgueSub.val '' D₀ := by
    ext z; constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨⟨y.1.mem, hy⟩, fun ⟨d, hd, hdz⟩ ↦ ?_⟩
      have hd_eq : d = y.1 := LebesgueSub.ext hdz
      exact y.2.2 (hd_eq ▸ hd)
    · rintro ⟨⟨hz0, hzb⟩, hzD₀⟩
      have hz_not : (⟨z, hz0⟩ : PosRealLeb) ∉ D₀ := fun h ↦ hzD₀ ⟨⟨z, hz0⟩, h, rfl⟩
      let xBD : BD := ⟨⟨z, hz0⟩, ⟨hzb.trans t.2.1, hz_not⟩⟩
      exact ⟨xBD.1, ⟨xBD, hzb, rfl⟩, rfl⟩
  have hD₀_vol : volume (LebesgueSub.val '' D₀) = 0 := by
    rwa [← posRealLebMeasure_image_eq_volume]
  have hnLt_m : MeasurableSet (n '' Lt) := by
    change MeasurableSet (n.toEquiv '' Lt)
    rw [n.toEquiv.image_eq_preimage_symm]; exact n.toMeasureIso.measurable_symm hLt_m
  have hnLt_sub : LebesgueSub.val '' (Subtype.val '' (n '' Lt : Set EE) : Set PosRealLeb) ⊆
      Ioo 0 (n t).1.val := by
    rintro _ ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    exact ⟨(n y).1.mem, n.strictMono_toFun hy⟩
  have h_le : ENNReal.ofReal t.1.val ≤ ENNReal.ofReal (n t).1.val := by
    calc ENNReal.ofReal t.1.val
      _ = (posRealLebMeasure.comap Subtype.val : Measure BD) Lt := by
          rw [posReal_comap_measure_eq hBD_m hLt_m, hLt_img, measure_sdiff_null hD₀_vol,
            Real.volume_Ioo, sub_zero]
      _ = (posRealLebMeasure.comap Subtype.val : Measure EE) (n '' Lt) := by
          simpa only [MOIso.coe_toMeasureIso] using
            (n.toMeasureIso.measure_image hLt_m.nullMeasurableSet).symm
      _ ≤ ENNReal.ofReal (n t).1.val := by
          rw [posReal_comap_measure_eq hEE_m hnLt_m]
          exact (measure_mono hnLt_sub).trans (by simp [Real.volume_Ioo])
  exact (ENNReal.ofReal_le_ofReal_iff (n t).1.mem.le).1 h_le

private lemma moIso_order_upper {b r : ℝ} {E₀ D₀ E' F' : Set PosRealLeb}
    (hBD_m : MeasurableSet ({x : PosRealLeb | x.val < b} \ D₀))
    (hE' : MeasurableSet E') (hF' : MeasurableSet F') (hEE_m : MeasurableSet (E' \ E₀))
    (hF'_sub : ∀ z : F', z.1.val < r) (hD₀_null : posRealLebMeasure D₀ = 0)
    (m' : MOIso (posRealLebMeasure.comap Subtype.val : Measure E')
      (posRealLebMeasure.comap Subtype.val : Measure F'))
    (n : MOIso (posRealLebMeasure.comap Subtype.val :
        Measure ↥({x : PosRealLeb | x.val < b} \ D₀))
      (posRealLebMeasure.comap Subtype.val : Measure ↥(E' \ E₀)))
    (t : ↥({x : PosRealLeb | x.val < b} \ D₀)) :
    (m' ⟨(n t).1, (n t).2.1⟩).1.val ≤ t.1.val + r - b := by
  let BD : Set PosRealLeb := {x : PosRealLeb | x.val < b} \ D₀
  let EE : Set PosRealLeb := E' \ E₀
  let nt : E' := ⟨(n t).1, (n t).2.1⟩
  let mnt := m' nt
  let Rt : Set BD := {y : BD | t.1.val < y.1.val}
  have hRt_m : MeasurableSet Rt :=
    measurableSet_lt measurable_const (measurable_posRealLeb_val.comp measurable_subtype_coe)
  have hRt_img : LebesgueSub.val '' (Subtype.val '' Rt : Set PosRealLeb) =
      Ioo t.1.val b \ LebesgueSub.val '' D₀ := by
    ext z; constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨⟨hy, y.2.1⟩, fun ⟨d, hd, hdz⟩ ↦ ?_⟩
      have hd_eq : d = y.1 := LebesgueSub.ext hdz
      exact y.2.2 (hd_eq ▸ hd)
    · rintro ⟨⟨htz, hzb⟩, hzD₀⟩
      have hz0 : 0 < z := t.1.mem.trans htz
      have hz_not : (⟨z, hz0⟩ : PosRealLeb) ∉ D₀ := fun h ↦ hzD₀ ⟨⟨z, hz0⟩, h, rfl⟩
      let xBD : BD := ⟨⟨z, hz0⟩, ⟨hzb, hz_not⟩⟩
      exact ⟨xBD.1, ⟨xBD, htz, rfl⟩, rfl⟩
  have hD₀_vol : volume (LebesgueSub.val '' D₀) = 0 := by
    rwa [← posRealLebMeasure_image_eq_volume]
  have hnRt_m : MeasurableSet (n '' Rt) := by
    change MeasurableSet (n.toEquiv '' Rt)
    rw [n.toEquiv.image_eq_preimage_symm]; exact n.toMeasureIso.measurable_symm hRt_m
  let nRt_E' : Set E' := Subtype.val ⁻¹' (Subtype.val '' (n '' Rt : Set EE))
  have hnRt_E'_m : MeasurableSet nRt_E' :=
    measurable_subtype_coe ((MeasurableEmbedding.subtype_coe hEE_m).measurableSet_image.2 hnRt_m)
  have hm'nRt_m : MeasurableSet (m' '' nRt_E') := by
    change MeasurableSet (m'.toEquiv '' nRt_E')
    rw [m'.toEquiv.image_eq_preimage_symm]; exact m'.toMeasureIso.measurable_symm hnRt_E'_m
  have hm'nRt_sub : LebesgueSub.val '' (Subtype.val '' (m' '' nRt_E' : Set F') : Set PosRealLeb) ⊆
      Ioo mnt.1.val r := by
    rintro _ ⟨_, ⟨_, ⟨y, ⟨z, ⟨w, hw, rfl⟩, hyz⟩, rfl⟩, rfl⟩, rfl⟩
    have hy_lt : nt < y := by
      change (n t).1 < y.1
      have hw_lt : (n t).1 < (n w).1 := n.strictMono_toFun hw
      rwa [hyz] at hw_lt
    exact ⟨m'.strictMono_toFun hy_lt, hF'_sub (m' y)⟩
  have himg_eq : (Subtype.val '' nRt_E' : Set PosRealLeb) = Subtype.val '' (n '' Rt) := by
    ext x; exact ⟨by rintro ⟨y, ⟨z, hz, hyz⟩, rfl⟩; exact ⟨z, hz, hyz⟩,
      by rintro ⟨z, hz, rfl⟩; exact ⟨⟨z.1, z.2.1⟩, ⟨z, hz, rfl⟩, rfl⟩⟩
  have h_le : ENNReal.ofReal (b - t.1.val) ≤ ENNReal.ofReal (r - mnt.1.val) := by
    calc ENNReal.ofReal (b - t.1.val)
      _ = (posRealLebMeasure.comap Subtype.val : Measure BD) Rt := by
          rw [posReal_comap_measure_eq hBD_m hRt_m, hRt_img, measure_sdiff_null hD₀_vol,
            Real.volume_Ioo]
      _ = (posRealLebMeasure.comap Subtype.val : Measure EE) (n '' Rt) := by
          simpa only [MOIso.coe_toMeasureIso] using
            (n.toMeasureIso.measure_image hRt_m.nullMeasurableSet).symm
      _ = (posRealLebMeasure.comap Subtype.val : Measure E') nRt_E' := by
          rw [posReal_comap_measure_eq hE' hnRt_E'_m, himg_eq,
            ← posReal_comap_measure_eq hEE_m hnRt_m]
      _ = (posRealLebMeasure.comap Subtype.val : Measure F') (m' '' nRt_E') := by
          simpa only [MOIso.coe_toMeasureIso] using
            (m'.toMeasureIso.measure_image hnRt_E'_m.nullMeasurableSet).symm
      _ ≤ ENNReal.ofReal (r - mnt.1.val) := by
          rw [posReal_comap_measure_eq hF' hm'nRt_m]
          exact (measure_mono hm'nRt_sub).trans (by simp [Real.volume_Ioo])
  linarith [(ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (hF'_sub mnt).le)).1 h_le]

/-- Unconditional supremum characterization of `garlingFunctionNorm` for a measurable function
nondecreasing on `(0, r)` and vanishing on `[r, ∞)`. -/
theorem garling_monotone_support_eq_iSup {W : ℝ → ℝ} (hW : IsGarlingPreWeight W)
    {p : ℝ} (hp : 1 ≤ p) {r : ℝ} (hr : 0 < r) {f : PosRealLeb → ℝ≥0∞} (hf : Measurable f)
    (hf_mono : MonotoneOn f {t : PosRealLeb | t.val < r})
    (hf_zero : ∀ t : PosRealLeb, r ≤ t.val → f t = 0) :
    garlingFunctionNorm W hW p hp f =
      ⨆ b ∈ Icc (0 : ℝ) r,
        (∫⁻ t in Ioo (0 : ℝ) b,
          (posRealExtend f (t + r - b)) ^ p * ENNReal.ofReal (W t)) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  let wExt : ℝ → ℝ≥0∞ := posRealExtend (fun t : PosRealLeb ↦ ENNReal.ofReal (W t.val))
  have hw_ae : AEMeasurable wExt volume :=
    aemeasurable_posRealExtend (ENNReal.measurable_ofReal.comp hW.measurable)
  have hf_ae : AEMeasurable (posRealExtend f) volume := aemeasurable_posRealExtend hf
  have h_shift_ae : ∀ b : ℝ,
      AEMeasurable (fun t : ℝ ↦ (posRealExtend f (t + r - b)) ^ p * wExt t) volume := fun b ↦ by
    have h_tr : AEMeasurable (fun t : ℝ ↦ posRealExtend f (t + (r - b))) volume :=
      hf_ae.comp_quasiMeasurePreserving
        (measurePreserving_add_right volume (r - b)).quasiMeasurePreserving
    exact ((h_tr.pow_const p).mul hw_ae).congr (ae_of_all _ fun t ↦ by
      change posRealExtend f (t + (r - b)) ^ p * wExt t =
        posRealExtend f (t + r - b) ^ p * wExt t
      rw [add_sub_assoc])
  refine le_antisymm ?_ ?_
  · refine iSup_le fun E ↦ iSup_le fun F ↦ iSup_le fun m ↦ ?_
    let B_r : Set PosRealLeb := {x : PosRealLeb | x.val < r}
    have hBr_m : MeasurableSet B_r := measurableSet_lt measurable_posRealLeb_val measurable_const
    let F' : Set PosRealLeb := F.1 ∩ B_r
    have hF' : MeasurableSet F' := F.2.inter hBr_m
    let S_E : Set E.1 := m ⁻¹' (Subtype.val ⁻¹' F' : Set F.1)
    have hSE : MeasurableSet S_E := m.toMeasureIso.measurable (measurable_subtype_coe hF')
    let E' : Set PosRealLeb := Subtype.val '' S_E
    have hE' : MeasurableSet E' := (MeasurableEmbedding.subtype_coe E.2).measurableSet_image.2 hSE
    let m' : MOIso (posRealLebMeasure.comap Subtype.val : Measure E')
        (posRealLebMeasure.comap Subtype.val : Measure F') :=
      (moIsoComapSubtype posRealLebMeasure E.2 hSE).trans
        (((m.restrictPreimage (measurable_subtype_coe hF')).trans
          (moIsoComapSubtype posRealLebMeasure F.2 (measurable_subtype_coe hF')).symm).trans
            (moIsoSubtypeCast posRealLebMeasure (by
              ext x; exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy,
                fun hx ↦ ⟨⟨x, hx.1⟩, hx, rfl⟩⟩)))
    have h_sub_E : E' ⊆ E.1 := by rintro _ ⟨a, _, rfl⟩; exact a.2
    have h_m'_val : ∀ t : E', (m' t).1 = (m ⟨t.1, h_sub_E t.2⟩).1 := fun t ↦ by
      dsimp only [m']
      rw [MOIso.trans_apply, MOIso.trans_apply, MOIso.trans_apply, moIsoSubtypeCast_apply,
        moIsoComapSubtype_symm_apply, MOIso.restrictPreimage_apply]
      have ht_eq : (moIsoComapSubtype posRealLebMeasure E.2 hSE t).1 = ⟨t.1, h_sub_E t.2⟩ :=
        Subtype.ext (moIsoComapSubtype_apply posRealLebMeasure E.2 hSE t)
      rw [ht_eq]
    have h_int_E' :
        ∫⁻ t : E.1, (f (m t).1) ^ p * ENNReal.ofReal (W t.1.val)
          ∂(posRealLebMeasure.comap Subtype.val) =
        ∫⁻ t : E', (f (m' t).1) ^ p * ENNReal.ofReal (W t.1.val)
          ∂(posRealLebMeasure.comap Subtype.val) := by
      have h_ind : (fun t : E.1 ↦ (f (m t).1) ^ p * ENNReal.ofReal (W t.1.val)) =
          S_E.indicator (fun t : E.1 ↦ (f (m t).1) ^ p * ENNReal.ofReal (W t.1.val)) := by
        ext t; by_cases ht : t ∈ S_E
        · simp [ht]
        · have hge : r ≤ (m t).1.val := not_lt.1 fun hlt ↦ ht ⟨(m t).2, hlt⟩
          simp [ht, hf_zero _ hge, ENNReal.zero_rpow_of_pos hp_pos]
      rw [h_ind, lintegral_indicator hSE, ← lintegral_subtype_comap hSE]
      let isoE := moIsoComapSubtype posRealLebMeasure E.2 hSE
      have h_fn : (fun t : E' ↦ (f (m (isoE t).1).1) ^ p * ENNReal.ofReal (W t.1.val)) =
          fun t : E' ↦ (f (m' t).1) ^ p * ENNReal.ofReal (W t.1.val) := by
        ext t
        have ht_eq : (isoE t).1 = ⟨t.1, h_sub_E t.2⟩ :=
          Subtype.ext (moIsoComapSubtype_apply posRealLebMeasure E.2 hSE t)
        rw [ht_eq, h_m'_val t]
      rw [← h_fn]
      exact (measureIso_lintegral_comp_all isoE.toMeasureIso
        (fun s : S_E ↦ (f (m s.1).1) ^ p * ENNReal.ofReal (W s.1.1.val))).symm.trans
        (lintegral_congr fun t ↦ by simp [isoE])
    have hF'_le : posRealLebMeasure F' ≤ ENNReal.ofReal r := by
      rw [posRealLebMeasure_image_eq_volume]
      have h_sub_Ioo : LebesgueSub.val '' F' ⊆ Ioo (0 : ℝ) r := by
        rintro _ ⟨x, hx, rfl⟩; exact ⟨x.mem, hx.2⟩
      exact (measure_mono h_sub_Ioo).trans (by rw [Real.volume_Ioo, sub_zero])
    have h_univ_eq : ∀ {A : Set PosRealLeb} (hA : MeasurableSet A),
        (posRealLebMeasure.comap Subtype.val : Measure A) univ = posRealLebMeasure A :=
      fun {A} hA ↦ by
        rw [posReal_comap_measure_eq hA MeasurableSet.univ, image_univ, Subtype.range_coe,
          ← posRealLebMeasure_image_eq_volume]
    have hE'_eq_F' : posRealLebMeasure E' = posRealLebMeasure F' := by
      rw [← h_univ_eq hE', ← h_univ_eq hF']
      have hpre := m'.toMeasureIso.measure_preimage (s := univ) MeasurableSet.univ.nullMeasurableSet
      simpa only [MOIso.coe_toMeasureIso, preimage_univ] using hpre
    have hE'_le : posRealLebMeasure E' ≤ ENNReal.ofReal r := hE'_eq_F'.trans_le hF'_le
    have hE'_fin : posRealLebMeasure E' < ⊤ := hE'_le.trans_lt ENNReal.ofReal_lt_top
    let b : ℝ := (posRealLebMeasure E').toReal
    have hb_mem : b ∈ Icc (0 : ℝ) r :=
      ⟨ENNReal.toReal_nonneg,
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top hE'_le).trans_eq (ENNReal.toReal_ofReal hr.le)⟩
    change garlingTerm W p f E F m ≤ _
    rw [garlingTerm, h_int_E']
    rcases eq_or_lt_of_le hb_mem.1 with hb0 | hb0
    · have hE'_zero : posRealLebMeasure E' = 0 :=
        ((ENNReal.toReal_eq_zero_iff _).1 hb0.symm).resolve_right hE'_fin.ne
      rw [← setLIntegral_univ, Measure.restrict_eq_zero.2 ((h_univ_eq hE').trans hE'_zero),
        lintegral_zero_measure, ENNReal.zero_rpow_of_pos (one_div_pos.2 hp_pos)]
      exact zero_le
    · obtain ⟨E₀, _, hE₀_m, hE₀_null, D₀, _, hD₀_m, hD₀_null, ⟨n⟩⟩ :=
        exists_null_moIso_posReal hE' hE'_fin
      let B_b : Set PosRealLeb := {x : PosRealLeb | x.val < b}
      have hBb_m : MeasurableSet B_b := measurableSet_lt measurable_posRealLeb_val measurable_const
      have hBD_m : MeasurableSet (B_b \ D₀) := hBb_m.diff hD₀_m
      have hEE_m : MeasurableSet (E' \ E₀) := hE'.diff hE₀_m
      let gEE : ↥(E' \ E₀) → ℝ≥0∞ :=
        fun u ↦ (f (m' ⟨u.1, u.2.1⟩).1) ^ p * ENNReal.ofReal (W u.1.val)
      rw [lintegral_comap_diff_null hE' hE₀_m hE₀_null,
        ← measureIso_lintegral_comp_all n.toMeasureIso gEE]
      have h_pt : ∀ t : ↥(B_b \ D₀),
          gEE (n t) ≤ (posRealExtend f (t.1.val + r - b)) ^ p * wExt t.1.val := fun t ↦ by
        have h_low : t.1.val ≤ (n t).1.val := moIso_order_lower hBD_m hEE_m hD₀_null n t
        have hW_le : ENNReal.ofReal (W (n t).1.val) ≤ wExt t.1.val := by
          dsimp only [wExt]
          rw [posRealExtend_of_pos _ t.1.mem]
          exact ENNReal.ofReal_le_ofReal (hW.antitoneOn t.1.mem (n t).1.mem h_low)
        have hF'_sub : ∀ z : F', z.1.val < r := fun z ↦ z.2.2
        have h_up : (m' ⟨(n t).1, (n t).2.1⟩).1.val ≤ t.1.val + r - b :=
          moIso_order_upper hBD_m hE' hF' hEE_m hF'_sub hD₀_null m' n t
        have htrb_pos : 0 < t.1.val + r - b :=
          lt_of_lt_of_le (m' ⟨(n t).1, (n t).2.1⟩).1.mem h_up
        have htb : t.1.val < b := t.2.1
        have htrb_lt : t.1.val + r - b < r := by linarith
        have hf_le : f (m' ⟨(n t).1, (n t).2.1⟩).1 ≤ posRealExtend f (t.1.val + r - b) := by
          rw [posRealExtend_of_pos f htrb_pos]
          exact hf_mono (hF'_sub (m' ⟨(n t).1, (n t).2.1⟩)) htrb_lt
            (LebesgueSub.coe_le_coe.1 h_up)
        dsimp only [gEE]
        gcongr
      have h_int_le :
          ∫⁻ t : ↥(B_b \ D₀), gEE (n t) ∂(posRealLebMeasure.comap Subtype.val) ≤
            ∫⁻ t in Ioo (0 : ℝ) b,
              (posRealExtend f (t + r - b)) ^ p * ENNReal.ofReal (W t) := by
        have h1 : ∫⁻ t : ↥(B_b \ D₀), gEE (n t) ∂(posRealLebMeasure.comap Subtype.val) ≤
            ∫⁻ t : ↥(B_b \ D₀), (posRealExtend f (t.1.val + r - b)) ^ p * wExt t.1.val
              ∂(posRealLebMeasure.comap Subtype.val) :=
          lintegral_mono h_pt
        have h2 := (lintegral_comap_diff_null hBb_m hD₀_m hD₀_null
          (fun t : B_b ↦ (posRealExtend f (t.1.val + r - b)) ^ p * wExt t.1.val)).symm
        have himgBb : LebesgueSub.val '' B_b = Ioo (0 : ℝ) b := by
          ext u
          exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨x.mem, hx⟩,
            fun ⟨hu0, hub⟩ ↦ ⟨⟨u, hu0⟩, hub, rfl⟩⟩
        have h3 := lintegral_posReal_subtype_eq_setLIntegral hBb_m (h_shift_ae b)
        rw [himgBb] at h3
        have h4 : ∫⁻ t in Ioo (0 : ℝ) b, (posRealExtend f (t + r - b)) ^ p * wExt t =
            ∫⁻ t in Ioo (0 : ℝ) b, (posRealExtend f (t + r - b)) ^ p * ENNReal.ofReal (W t) :=
          setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
            dsimp only [wExt]; rw [posRealExtend_of_pos _ hu.1]
        exact h1.trans_eq (h2.trans (h3.trans h4))
      exact (ENNReal.rpow_le_rpow h_int_le (by positivity)).trans
        (le_iSup₂ (f := fun c (_ : c ∈ Icc (0 : ℝ) r) ↦
          (∫⁻ t in Ioo (0 : ℝ) c,
            (posRealExtend f (t + r - c)) ^ p * ENNReal.ofReal (W t)) ^ (1 / p)) b hb_mem)
  · refine iSup₂_le fun b hb ↦ ?_
    let E_b : Set PosRealLeb := {x : PosRealLeb | x.val < b}
    let F_b : Set PosRealLeb := {x : PosRealLeb | r - b < x.val ∧ x.val < r}
    have hEb : MeasurableSet E_b := measurableSet_lt measurable_posRealLeb_val measurable_const
    have hFb : MeasurableSet F_b :=
      (measurableSet_lt measurable_const measurable_posRealLeb_val).inter
        (measurableSet_lt measurable_posRealLeb_val measurable_const)
    let m_b := shiftIooMOIso hb.2
    have himgEb : LebesgueSub.val '' E_b = Ioo (0 : ℝ) b := by
      ext u
      exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨x.mem, hx⟩,
        fun ⟨hu0, hub⟩ ↦ ⟨⟨u, hu0⟩, hub, rfl⟩⟩
    have h_eq_int :
        ∫⁻ t in Ioo (0 : ℝ) b, (posRealExtend f (t + r - b)) ^ p * ENNReal.ofReal (W t) =
          ∫⁻ t : E_b, (f (m_b t).1) ^ p * ENNReal.ofReal (W t.1.val)
            ∂(posRealLebMeasure.comap Subtype.val) := by
      have h1 : ∫⁻ t in Ioo (0 : ℝ) b, (posRealExtend f (t + r - b)) ^ p * ENNReal.ofReal (W t) =
          ∫⁻ t in LebesgueSub.val '' E_b, (posRealExtend f (t + r - b)) ^ p * wExt t := by
        rw [himgEb]
        exact setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
          dsimp only [wExt]; rw [posRealExtend_of_pos _ hu.1]
      rw [h1, ← lintegral_posReal_subtype_eq_setLIntegral hEb (h_shift_ae b)]
      refine lintegral_congr fun t ↦ ?_
      have h_val : t.1.val + r - b = (m_b t).1.val := (shiftIooMOIso_apply hb.2 t).symm
      dsimp only [wExt]
      rw [h_val, posRealExtend_val, posRealExtend_val]
    rw [h_eq_int]
    exact le_iSup_of_le ⟨E_b, hEb⟩ (le_iSup_of_le ⟨F_b, hFb⟩ (le_iSup_of_le m_b le_rfl))

end Papers.arxiv_1903_04009
