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

public import Mathlib.Data.EReal.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.NullMeasurable

import Mathlib.Data.Rat.Cast.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Measure Isomorphisms, $\mathbb{MO}$-Isomorphisms, and Lebesgue Subspaces

Measure-isomorphisms and $\mathbb{MO}$-isomorphisms (`MeasureIso`, `MOIso`), Lebesgue measurable
subspace carriers on $\mathbb{R}$ and $[-\infty, \infty]$ (`LebesgueSub`, `ERealLebesgueSub`),
restriction and composition operations on $\mathbb{MO}$-isomorphisms, and the first two appendix
propositions of Ben Wallis, *"Subrearrangement-invariant function spaces"* (`arXiv:1903.04009v2`),
proved under standard Lean axioms.

## Main declarations

- `MeasureIso`, `MOIso` (`Definition 2.5`), `MeasureIso.ae_comp_iff`, `MeasureIso.lintegral_comp`,
  `MOIso.restrictPreimage`, `MOIso.restrictImage`.
- `LebesgueSub`, `lebesgueSubMeasure`, `lebesgueSubSubtypeMOIso`, `shiftMOIso`, `PosRealLeb`,
  `posRealLebMeasure`.
- `erealMeasurableSpace`, `erealMeasure`, `ERealLebesgueSub`, `erealSubMeasure`,
  `erealDiffBotTopMOIso`.
- `moIsoOfBijectiveMonotoneMeasurePreserving` (`Proposition 5.1`).
- `exists_null_bijective_of_surjective_monotone_measurePreserving`,
  `exists_null_bijective_of_surjective_monotone_measurePreserving_ereal` (`Proposition 5.2`).
-/

public section

open Set Function Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1903_04009

/-! ### Measure Isomorphisms and Monotone-Order Isomorphisms (`Definition 2.5`) -/

/-- A measure-isomorphism between two measure spaces `(E, μ)` and `(F, ν)`: a bijection whose
forward and inverse maps are both measure-preserving. -/
@[ext] structure MeasureIso {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) (ν : Measure F) where
  /-- The underlying bijection between `E` and `F`. -/
  toEquiv : E ≃ F
  /-- The forward map preserves the measure. -/
  measurePreserving_toFun : MeasurePreserving toEquiv μ ν
  /-- The inverse map preserves the measure. -/
  measurePreserving_symm : MeasurePreserving toEquiv.symm ν μ

namespace MeasureIso
section Basic
variable {E F G : Type*} [MeasurableSpace E] [MeasurableSpace F] [MeasurableSpace G]
  {μ : Measure E} {ν : Measure F} {ρ : Measure G}

instance instEquivLike : EquivLike (MeasureIso μ ν) E F where
  coe m := m.toEquiv
  inv m := m.toEquiv.symm
  left_inv m := m.toEquiv.left_inv
  right_inv m := m.toEquiv.right_inv
  coe_injective' _ _ h _ := MeasureIso.ext (DFunLike.ext' h)

@[simp] theorem coe_toEquiv (m : MeasureIso μ ν) : (m.toEquiv : E → F) = m := rfl

@[simp] theorem coe_mk (e : E ≃ F) (h₁ : MeasurePreserving e μ ν)
    (h₂ : MeasurePreserving e.symm ν μ) :
    (({ toEquiv := e, measurePreserving_toFun := h₁,
        measurePreserving_symm := h₂ } : MeasureIso μ ν) : E → F) = e := rfl

/-- The identity measure-isomorphism on `(E, μ)`. -/
@[expose] def refl (μ : Measure E) : MeasureIso μ μ :=
  ⟨Equiv.refl E, MeasurePreserving.id μ, MeasurePreserving.id μ⟩

instance instInhabited : Inhabited (MeasureIso μ μ) := ⟨refl μ⟩

/-- The inverse of a measure-isomorphism. -/
@[expose] def symm (m : MeasureIso μ ν) : MeasureIso ν μ :=
  ⟨m.toEquiv.symm, m.measurePreserving_symm, m.measurePreserving_toFun⟩

@[simp] theorem coe_toEquiv_symm (m : MeasureIso μ ν) : (m.toEquiv.symm : F → E) = m.symm := rfl

/-- Composition of measure-isomorphisms. -/
@[expose] def trans (m₁ : MeasureIso μ ν) (m₂ : MeasureIso ν ρ) : MeasureIso μ ρ :=
  ⟨m₁.toEquiv.trans m₂.toEquiv, m₂.measurePreserving_toFun.comp m₁.measurePreserving_toFun,
    m₁.measurePreserving_symm.comp m₂.measurePreserving_symm⟩

@[simp] theorem refl_apply (μ : Measure E) (x : E) : refl μ x = x := rfl
@[simp] theorem symm_symm (m : MeasureIso μ ν) : m.symm.symm = m := rfl
@[simp] theorem symm_refl (μ : Measure E) : (refl μ).symm = refl μ := rfl
@[simp] theorem symm_apply_apply (m : MeasureIso μ ν) (x : E) : m.symm (m x) = x :=
  m.toEquiv.left_inv x
@[simp] theorem apply_symm_apply (m : MeasureIso μ ν) (y : F) : m (m.symm y) = y :=
  m.toEquiv.right_inv y
@[simp] theorem trans_apply (m₁ : MeasureIso μ ν) (m₂ : MeasureIso ν ρ) (x : E) :
    (m₁.trans m₂) x = m₂ (m₁ x) := rfl
@[simp] theorem trans_refl (m : MeasureIso μ ν) : m.trans (refl ν) = m := rfl
@[simp] theorem refl_trans (m : MeasureIso μ ν) : (refl μ).trans m = m := rfl
@[simp] theorem trans_symm (m : MeasureIso μ ν) : m.trans m.symm = refl μ :=
  MeasureIso.ext m.toEquiv.self_trans_symm
@[simp] theorem symm_trans (m : MeasureIso μ ν) : m.symm.trans m = refl ν :=
  MeasureIso.ext m.toEquiv.symm_trans_self

/-- View a measure-isomorphism as a measurable equivalence `E ≃ᵐ F`. -/
def toMeasurableEquiv (m : MeasureIso μ ν) : E ≃ᵐ F :=
  ⟨m.toEquiv, m.measurePreserving_toFun.measurable, m.measurePreserving_symm.measurable⟩

/-- Construct a `MeasureIso` from a measurable equivalence that preserves the measure. -/
def ofMeasurableEquiv (e : E ≃ᵐ F) (h : MeasurePreserving e μ ν) : MeasureIso μ ν :=
  ⟨e.toEquiv, h, MeasurePreserving.symm e h⟩

theorem bijective (m : MeasureIso μ ν) : Function.Bijective m := m.toEquiv.bijective
theorem injective (m : MeasureIso μ ν) : Function.Injective m := m.toEquiv.injective
theorem surjective (m : MeasureIso μ ν) : Function.Surjective m := m.toEquiv.surjective

@[fun_prop] theorem measurable (m : MeasureIso μ ν) : Measurable m :=
  m.measurePreserving_toFun.measurable

@[fun_prop] theorem measurable_symm (m : MeasureIso μ ν) : Measurable m.symm :=
  m.measurePreserving_symm.measurable

theorem quasiMeasurePreserving (m : MeasureIso μ ν) : QuasiMeasurePreserving m μ ν :=
  m.measurePreserving_toFun.quasiMeasurePreserving

theorem quasiMeasurePreserving_symm (m : MeasureIso μ ν) : QuasiMeasurePreserving m.symm ν μ :=
  m.measurePreserving_symm.quasiMeasurePreserving

theorem ae_comp_iff (m : MeasureIso μ ν) {p : F → Prop} :
    (∀ᵐ x ∂μ, p (m x)) ↔ ∀ᵐ y ∂ν, p y :=
  ⟨fun h => by
    have h' := m.quasiMeasurePreserving_symm.ae h
    simpa [Function.comp_def] using h',
   fun h => m.quasiMeasurePreserving.ae h⟩

theorem lintegral_comp (m : MeasureIso μ ν) {f : F → ℝ≥0∞} (hf : AEMeasurable f ν) :
    ∫⁻ x, f (m x) ∂μ = ∫⁻ y, f y ∂ν :=
  m.measurePreserving_toFun.lintegral_comp' hf

theorem measure_preimage (m : MeasureIso μ ν) {s : Set F} (hs : NullMeasurableSet s ν) :
    μ (m ⁻¹' s) = ν s := m.measurePreserving_toFun.measure_preimage hs

theorem measure_image (m : MeasureIso μ ν) {s : Set E} (hs : NullMeasurableSet s μ) :
    ν (m '' s) = μ s := by
  rw [← coe_toEquiv m, m.toEquiv.image_eq_preimage_symm, coe_toEquiv_symm]
  exact m.measurePreserving_symm.measure_preimage hs

theorem preimage_null_iff (m : MeasureIso μ ν) {s : Set F} : μ (m ⁻¹' s) = 0 ↔ ν s = 0 :=
  ⟨fun h => by
    rw [show s = m.symm ⁻¹' (m ⁻¹' s) from by ext y; simp]
    exact m.measurePreserving_symm.preimage_null h,
   m.measurePreserving_toFun.preimage_null⟩

theorem image_null_iff (m : MeasureIso μ ν) {s : Set E} : ν (m '' s) = 0 ↔ μ s = 0 := by
  rw [← coe_toEquiv m, m.toEquiv.image_eq_preimage_symm, coe_toEquiv_symm]
  exact m.symm.preimage_null_iff

end Basic
end MeasureIso

/-- An $\mathbb{MO}$-isomorphism between two totally-ordered measure spaces `(E, μ)` and
`(F, ν)`: a strictly increasing measure-isomorphism. -/
@[ext] structure MOIso {E F : Type*} [LinearOrder E] [LinearOrder F]
    [MeasurableSpace E] [MeasurableSpace F] (μ : Measure E) (ν : Measure F)
    extends MeasureIso μ ν where
  /-- The underlying bijection is strictly increasing. -/
  strictMono_toFun : StrictMono toEquiv

namespace MOIso
section Basic
variable {E F G : Type*} [LinearOrder E] [LinearOrder F] [LinearOrder G]
  [MeasurableSpace E] [MeasurableSpace F] [MeasurableSpace G]
  {μ : Measure E} {ν : Measure F} {ρ : Measure G}

instance instEquivLike : EquivLike (MOIso μ ν) E F where
  coe m := m.toEquiv
  inv m := m.toEquiv.symm
  left_inv m := m.toEquiv.left_inv
  right_inv m := m.toEquiv.right_inv
  coe_injective' _ _ h _ := MOIso.ext (DFunLike.ext' h)

@[simp] theorem coe_toMeasureIso (m : MOIso μ ν) : (m.toMeasureIso : E → F) = m := rfl

@[simp] theorem coe_mk (m : MeasureIso μ ν) (hm : StrictMono m.toEquiv) :
    (({ toMeasureIso := m, strictMono_toFun := hm } : MOIso μ ν) : E → F) = m := rfl

/-- View an $\mathbb{MO}$-isomorphism as an order-isomorphism `E ≃o F`. -/
@[expose] def toOrderIso (m : MOIso μ ν) : E ≃o F := ⟨m.toEquiv, m.strictMono_toFun.le_iff_le⟩

/-- The identity $\mathbb{MO}$-isomorphism on `(E, μ)`. -/
@[expose] def refl (μ : Measure E) : MOIso μ μ := ⟨MeasureIso.refl μ, strictMono_id⟩

instance instInhabited : Inhabited (MOIso μ μ) := ⟨refl μ⟩

/-- The inverse of an $\mathbb{MO}$-isomorphism. -/
@[expose] def symm (m : MOIso μ ν) : MOIso ν μ :=
  ⟨m.toMeasureIso.symm, m.toOrderIso.symm.strictMono⟩

/-- Composition of $\mathbb{MO}$-isomorphisms. -/
@[expose] def trans (m₁ : MOIso μ ν) (m₂ : MOIso ν ρ) : MOIso μ ρ :=
  ⟨m₁.toMeasureIso.trans m₂.toMeasureIso, m₂.strictMono_toFun.comp m₁.strictMono_toFun⟩

@[simp] theorem toMeasureIso_refl (μ : Measure E) :
    (refl μ).toMeasureIso = MeasureIso.refl μ := rfl
@[simp] theorem toMeasureIso_symm (m : MOIso μ ν) : m.symm.toMeasureIso = m.toMeasureIso.symm := rfl
@[simp] theorem toMeasureIso_trans (m₁ : MOIso μ ν) (m₂ : MOIso ν ρ) :
    (m₁.trans m₂).toMeasureIso = m₁.toMeasureIso.trans m₂.toMeasureIso := rfl
@[simp] theorem refl_apply (μ : Measure E) (x : E) : refl μ x = x := rfl
@[simp] theorem symm_symm (m : MOIso μ ν) : m.symm.symm = m := rfl
@[simp] theorem symm_refl (μ : Measure E) : (refl μ).symm = refl μ := rfl
@[simp] theorem symm_apply_apply (m : MOIso μ ν) (x : E) : m.symm (m x) = x :=
  m.toEquiv.left_inv x
@[simp] theorem apply_symm_apply (m : MOIso μ ν) (y : F) : m (m.symm y) = y :=
  m.toEquiv.right_inv y
@[simp] theorem trans_apply (m₁ : MOIso μ ν) (m₂ : MOIso ν ρ) (x : E) :
    (m₁.trans m₂) x = m₂ (m₁ x) := rfl
@[simp] theorem trans_refl (m : MOIso μ ν) : m.trans (refl ν) = m := rfl
@[simp] theorem refl_trans (m : MOIso μ ν) : (refl μ).trans m = m := rfl
@[simp] theorem trans_symm (m : MOIso μ ν) : m.trans m.symm = refl μ :=
  MOIso.ext m.toEquiv.self_trans_symm
@[simp] theorem symm_trans (m : MOIso μ ν) : m.symm.trans m = refl ν :=
  MOIso.ext m.toEquiv.symm_trans_self

theorem monotone_toFun (m : MOIso μ ν) : Monotone m := m.strictMono_toFun.monotone
theorem strictMono_symm (m : MOIso μ ν) : StrictMono m.symm := m.symm.strictMono_toFun
theorem monotone_symm (m : MOIso μ ν) : Monotone m.symm := m.strictMono_symm.monotone

/-- Construct an $\mathbb{MO}$-isomorphism from a bijective monotone map whose forward and
inverse maps are both measure-preserving. -/
@[expose] noncomputable def ofBijectiveMonotone (m : E → F) (hm_bij : Function.Bijective m)
    (hm_mono : Monotone m) (hm_mp : MeasurePreserving m μ ν)
    (hm_symm : MeasurePreserving (Equiv.ofBijective m hm_bij).symm ν μ) : MOIso μ ν :=
  ⟨⟨Equiv.ofBijective m hm_bij, hm_mp, hm_symm⟩, hm_mono.strictMono_of_injective hm_bij.injective⟩

@[simp] theorem coe_ofBijectiveMonotone (m : E → F) (hm_bij : Function.Bijective m)
    (hm_mono : Monotone m) (hm_mp : MeasurePreserving m μ ν)
    (hm_symm : MeasurePreserving (Equiv.ofBijective m hm_bij).symm ν μ) :
    (ofBijectiveMonotone m hm_bij hm_mono hm_mp hm_symm : E → F) = m := rfl

private lemma measurePreserving_comap_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {A : Set α} {B : Set β}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (e : A ≃ B)
    (h_pre : ∀ U : Set B, MeasurableSet U →
      MeasurableSet (e ⁻¹' U) ∧ μ (Subtype.val '' (e ⁻¹' U)) = ν (Subtype.val '' U)) :
    MeasurePreserving e (μ.comap Subtype.val) (ν.comap Subtype.val) := by
  have h_imgA : ∀ s : Set A, MeasurableSet s → NullMeasurableSet (Subtype.val '' s) μ :=
    fun s hs => ((MeasurableEmbedding.subtype_coe hA).measurableSet_image.2 hs).nullMeasurableSet
  have h_imgB : ∀ s : Set B, MeasurableSet s → NullMeasurableSet (Subtype.val '' s) ν :=
    fun s hs => ((MeasurableEmbedding.subtype_coe hB).measurableSet_image.2 hs).nullMeasurableSet
  refine ⟨fun U hU => (h_pre U hU).1, Measure.ext fun U hU => ?_⟩
  rw [Measure.map_apply (fun V hV => (h_pre V hV).1) hU,
    Measure.comap_apply₀ Subtype.val μ Subtype.val_injective h_imgA
      (h_pre U hU).1.nullMeasurableSet,
    Measure.comap_apply₀ Subtype.val ν Subtype.val_injective h_imgB hU.nullMeasurableSet,
    (h_pre U hU).2]

/-- Restrict an $\mathbb{MO}$-isomorphism `m : MOIso μ ν` to the preimage `m ⁻¹' B` of a
measurable subset `B : Set F`. -/
noncomputable def restrictPreimage (m : MOIso μ ν) {B : Set F} (hB : MeasurableSet B) :
    MOIso (μ.comap Subtype.val : Measure (m ⁻¹' B)) (ν.comap Subtype.val : Measure B) :=
  let fwd : ↥(m ⁻¹' B) → B := fun x => ⟨m x.1, x.2⟩
  let bwd : B → ↥(m ⁻¹' B) := fun y => ⟨m.symm y.1, by simp⟩
  let e : ↥(m ⁻¹' B) ≃ B :=
    ⟨fwd, bwd, fun x => Subtype.ext (m.symm_apply_apply x.1),
      fun y => Subtype.ext (m.apply_symm_apply y.1)⟩
  have hA : MeasurableSet (m ⁻¹' B) := m.toMeasureIso.measurable hB
  { toEquiv := e
    measurePreserving_toFun := measurePreserving_comap_equiv hA hB e fun U hU => by
      have himg : (Subtype.val '' (e ⁻¹' U) : Set E) = m ⁻¹' (Subtype.val '' U) := by
        ext x; constructor
        · rintro ⟨⟨x, hx⟩, hxU, rfl⟩; exact ⟨⟨m x, hx⟩, hxU, rfl⟩
        · rintro ⟨y, hyU, hxy⟩
          have hxB : m x ∈ B := hxy ▸ y.2
          have hey : e ⟨x, hxB⟩ = y := Subtype.ext hxy.symm
          exact ⟨⟨x, hxB⟩, show e ⟨x, hxB⟩ ∈ U by rw [hey]; exact hyU, rfl⟩
      refine ⟨(MeasurableEmbedding.subtype_coe hA).measurableSet_image.1 ?_, ?_⟩
      · rw [himg]; exact m.toMeasureIso.measurable
          ((MeasurableEmbedding.subtype_coe hB).measurableSet_image.2 hU)
      · rw [himg]
        exact m.measurePreserving_toFun.measure_preimage
          ((MeasurableEmbedding.subtype_coe hB).measurableSet_image.2 hU).nullMeasurableSet
    measurePreserving_symm := measurePreserving_comap_equiv hB hA e.symm fun V hV => by
      have himg : (Subtype.val '' (e.symm ⁻¹' V) : Set F) = m.symm ⁻¹' (Subtype.val '' V) := by
        ext y; constructor
        · rintro ⟨y, hyV, rfl⟩; exact ⟨⟨m.symm y.1, by simp⟩, hyV, rfl⟩
        · rintro ⟨x, hxV, hyx⟩
          have hyB : y ∈ B := by rw [← m.apply_symm_apply y, ← hyx]; exact x.2
          have hex : e.symm ⟨y, hyB⟩ = x := Subtype.ext hyx.symm
          exact ⟨⟨y, hyB⟩, show e.symm ⟨y, hyB⟩ ∈ V by rw [hex]; exact hxV, rfl⟩
      refine ⟨(MeasurableEmbedding.subtype_coe hB).measurableSet_image.1 ?_, ?_⟩
      · rw [himg]; exact m.toMeasureIso.measurable_symm
          ((MeasurableEmbedding.subtype_coe hA).measurableSet_image.2 hV)
      · rw [himg]
        exact m.measurePreserving_symm.measure_preimage
          ((MeasurableEmbedding.subtype_coe hA).measurableSet_image.2 hV).nullMeasurableSet
    strictMono_toFun := fun _ _ hx => m.strictMono_toFun hx }

@[simp] theorem restrictPreimage_apply (m : MOIso μ ν) {B : Set F} (hB : MeasurableSet B)
    (x : ↥(m ⁻¹' B)) : ((m.restrictPreimage hB x : B) : F) = m x.1 := by
  unfold restrictPreimage; rfl

/-- Restrict an $\mathbb{MO}$-isomorphism `m : MOIso μ ν` to a measurable subset `A : Set E`,
mapping onto `m '' A`. -/
noncomputable def restrictImage (m : MOIso μ ν) {A : Set E} (hA : MeasurableSet A) :
    MOIso (μ.comap Subtype.val : Measure A) (ν.comap Subtype.val : Measure (m '' A)) :=
  have hB : MeasurableSet (m '' A) := by
    change MeasurableSet (m.toEquiv '' A)
    rw [m.toEquiv.image_eq_preimage_symm]
    exact m.toMeasureIso.measurable_symm hA
  let e : A ≃ ↥(m '' A) :=
    ⟨fun x => ⟨m x.1, ⟨x.1, x.2, rfl⟩⟩,
      fun y => ⟨m.symm y.1, by
        rcases y.2 with ⟨x, hx, hxy⟩; rw [← hxy, m.symm_apply_apply]; exact hx⟩,
      fun x => Subtype.ext (m.symm_apply_apply x.1),
      fun y => Subtype.ext (m.apply_symm_apply y.1)⟩
  { toEquiv := e
    measurePreserving_toFun := measurePreserving_comap_equiv hA hB e fun U hU => by
      have himg : (Subtype.val '' (e ⁻¹' U) : Set E) = m ⁻¹' (Subtype.val '' U) := by
        ext x; constructor
        · rintro ⟨⟨x, hx⟩, hxU, rfl⟩; exact ⟨⟨m x, ⟨x, hx, rfl⟩⟩, hxU, rfl⟩
        · rintro ⟨y, hyU, hxy⟩
          have hxA : x ∈ A := by
            rcases y.2 with ⟨x', hx', hx'y⟩
            rw [hxy] at hx'y
            exact m.toMeasureIso.injective hx'y ▸ hx'
          have hey : e ⟨x, hxA⟩ = y := Subtype.ext hxy.symm
          exact ⟨⟨x, hxA⟩, show e ⟨x, hxA⟩ ∈ U by rw [hey]; exact hyU, rfl⟩
      refine ⟨(MeasurableEmbedding.subtype_coe hA).measurableSet_image.1 ?_, ?_⟩
      · rw [himg]; exact m.toMeasureIso.measurable
          ((MeasurableEmbedding.subtype_coe hB).measurableSet_image.2 hU)
      · rw [himg]
        exact m.measurePreserving_toFun.measure_preimage
          ((MeasurableEmbedding.subtype_coe hB).measurableSet_image.2 hU).nullMeasurableSet
    measurePreserving_symm := measurePreserving_comap_equiv hB hA e.symm fun V hV => by
      have himg : (Subtype.val '' (e.symm ⁻¹' V) : Set F) = m.symm ⁻¹' (Subtype.val '' V) := by
        ext y; constructor
        · rintro ⟨y, hyV, rfl⟩
          exact ⟨⟨m.symm y.1, by
            rcases y.2 with ⟨x, hx, hxy⟩; rw [← hxy, m.symm_apply_apply]; exact hx⟩, hyV, rfl⟩
        · rintro ⟨x, hxV, hyx⟩
          have hyB : y ∈ m '' A := ⟨x.1, x.2, by rw [hyx, m.apply_symm_apply]⟩
          have hex : e.symm ⟨y, hyB⟩ = x := Subtype.ext hyx.symm
          exact ⟨⟨y, hyB⟩, show e.symm ⟨y, hyB⟩ ∈ V by rw [hex]; exact hxV, rfl⟩
      refine ⟨(MeasurableEmbedding.subtype_coe hB).measurableSet_image.1 ?_, ?_⟩
      · rw [himg]; exact m.toMeasureIso.measurable_symm
          ((MeasurableEmbedding.subtype_coe hA).measurableSet_image.2 hV)
      · rw [himg]
        exact m.measurePreserving_symm.measure_preimage
          ((MeasurableEmbedding.subtype_coe hA).measurableSet_image.2 hV).nullMeasurableSet
    strictMono_toFun := fun _ _ hx => m.strictMono_toFun hx }

@[simp] theorem restrictImage_apply (m : MOIso μ ν) {A : Set E} (hA : MeasurableSet A) (x : A) :
    ((m.restrictImage hA x : ↥(m '' A)) : F) = m x.1 := by
  unfold restrictImage; rfl

end Basic
end MOIso

/-! ### Lebesgue Measurable Subspaces on `ℝ` and `EReal` -/

private lemma measurableSet_comap_iff {α γ : Type*} [m : MeasurableSpace α]
    {f : γ → α} (hf_inj : Function.Injective f) (hf_range : MeasurableSet (range f))
    {A : Set γ} :
    @MeasurableSet γ (MeasurableSpace.comap f m) A ↔ MeasurableSet (f '' A) :=
  ⟨by rintro ⟨s, hs, rfl⟩; rw [image_preimage_eq_inter_range, inter_comm]; exact hf_range.inter hs,
    fun hA => ⟨f '' A, hA, preimage_image_eq A hf_inj⟩⟩

private lemma measure_comap_apply {α γ : Type*} [m : MeasurableSpace α]
    {μ : Measure α} {f : γ → α} (hf_inj : Function.Injective f)
    (hf_range : MeasurableSet (range f)) (A : Set γ) :
    @Measure.comap γ α (MeasurableSpace.comap f m) m f μ A = μ (f '' A) := by
  let mγ := MeasurableSpace.comap f m
  have h_img : ∀ s : Set γ, @MeasurableSet γ mγ s → NullMeasurableSet (f '' s) μ :=
    fun s hs => MeasurableSet.nullMeasurableSet (m0 := m)
      ((measurableSet_comap_iff hf_inj hf_range).1 hs)
  refine le_antisymm ?_ (Measure.le_comap_apply (mα := mγ) (mβ := m) f μ hf_inj h_img A)
  set B := toMeasurable μ (f '' A)
  calc @Measure.comap γ α mγ m f μ A
    _ ≤ @Measure.comap γ α mγ m f μ (f ⁻¹' B) :=
        measure_mono fun x hx => subset_toMeasurable μ _ ⟨x, hx, rfl⟩
    _ = μ (f '' (f ⁻¹' B)) :=
        Measure.comap_apply₀ (mα := mγ) (mβ := m) f μ hf_inj h_img
          (MeasurableSet.nullMeasurableSet (m0 := mγ) ⟨B, measurableSet_toMeasurable μ _, rfl⟩)
    _ ≤ μ B := measure_mono (image_preimage_subset f B)
    _ = μ (f '' A) := measure_toMeasurable _

private lemma sigmaFinite_comap {α γ : Type*} [m : MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] {f : γ → α} (hf_inj : Function.Injective f)
    (hf_range : MeasurableSet (range f)) :
    @SigmaFinite γ (MeasurableSpace.comap f m)
      (@Measure.comap γ α (MeasurableSpace.comap f m) m f μ) := by
  let mγ := MeasurableSpace.comap f m
  exact (@sigmaFinite_iff γ mγ (@Measure.comap γ α mγ m f μ)).2 ⟨{
    set := fun n => f ⁻¹' spanningSets μ n
    set_mem := fun _ => mem_univ _
    finite := fun n => by
      rw [measure_comap_apply hf_inj hf_range]
      exact (measure_mono (image_preimage_subset _ _)).trans_lt (measure_spanningSets_lt_top μ n)
    spanning := by rw [← preimage_iUnion, iUnion_spanningSets μ, preimage_univ] }⟩

private lemma measurePreserving_of_fun {α β : Type*}
    {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μα : @Measure α mα} {μβ : @Measure β mβ}
    (f : α → β) (h_meas : ∀ A : Set β, @MeasurableSet β mβ A → @MeasurableSet α mα (f ⁻¹' A))
    (h_vol : ∀ A : Set β, @MeasurableSet β mβ A → μα (f ⁻¹' A) = μβ A) :
    @MeasurePreserving α β mα mβ f μα μβ :=
  @MeasurePreserving.mk α β mα mβ f μα μβ h_meas <| @Measure.ext β mβ _ _ fun A hA => by
    rw [@Measure.map_apply α β mα mβ μα f h_meas A hA, h_vol A hA]

/-- A subset `E : Set ℝ` equipped with the subspace linear order and Lebesgue $\sigma$-algebra. -/
@[ext] structure LebesgueSub (E : Set ℝ) where
  /-- The underlying real number. -/
  val : ℝ
  /-- Membership of `val` in `E`. -/
  mem : val ∈ E

namespace LebesgueSub

instance instCoeOut (E : Set ℝ) : CoeOut (LebesgueSub E) ℝ := ⟨LebesgueSub.val⟩

theorem val_injective (E : Set ℝ) : Function.Injective (LebesgueSub.val : LebesgueSub E → ℝ) :=
  fun _ _ h => LebesgueSub.ext h

noncomputable instance instLinearOrder (E : Set ℝ) : LinearOrder (LebesgueSub E) :=
  LinearOrder.lift' LebesgueSub.val (val_injective E)

@[simp] theorem coe_mk {E : Set ℝ} (x : ℝ) (hx : x ∈ E) :
    ((⟨x, hx⟩ : LebesgueSub E) : ℝ) = x := rfl

@[simp] theorem coe_le_coe {E : Set ℝ} {x y : LebesgueSub E} : (x : ℝ) ≤ y ↔ x ≤ y := Iff.rfl
@[simp] theorem coe_lt_coe {E : Set ℝ} {x y : LebesgueSub E} : (x : ℝ) < y ↔ x < y := Iff.rfl

theorem range_val (E : Set ℝ) : range (LebesgueSub.val : LebesgueSub E → ℝ) = E := by
  ext x; exact ⟨by rintro ⟨y, rfl⟩; exact y.mem, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

noncomputable instance instMeasurableSpace (E : Set ℝ) : MeasurableSpace (LebesgueSub E) :=
  @MeasurableSpace.comap (LebesgueSub E) (NullMeasurableSpace ℝ volume)
    (fun x : LebesgueSub E => (x.val : NullMeasurableSpace ℝ volume))
    NullMeasurableSpace.instMeasurableSpace

end LebesgueSub

/-- The Lebesgue subspace measure on `LebesgueSub E`. -/
noncomputable def lebesgueSubMeasure (E : Set ℝ) : Measure (LebesgueSub E) :=
  @Measure.comap (LebesgueSub E) (NullMeasurableSpace ℝ volume)
    (LebesgueSub.instMeasurableSpace E) NullMeasurableSpace.instMeasurableSpace
    (fun x : LebesgueSub E => (x.val : NullMeasurableSpace ℝ volume))
    (volume : Measure ℝ).completion

theorem measurableSet_lebesgueSub_iff {E : Set ℝ} (hE : NullMeasurableSet E volume)
    {A : Set (LebesgueSub E)} :
    MeasurableSet A ↔ NullMeasurableSet (LebesgueSub.val '' A) volume :=
  @measurableSet_comap_iff (NullMeasurableSpace ℝ volume) (LebesgueSub E)
    NullMeasurableSpace.instMeasurableSpace (fun x => x.val) (LebesgueSub.val_injective E)
    ((LebesgueSub.range_val E).symm ▸ hE) A

theorem lebesgueSubMeasure_apply {E : Set ℝ} (hE : NullMeasurableSet E volume)
    (A : Set (LebesgueSub E)) :
    lebesgueSubMeasure E A = volume (LebesgueSub.val '' A) :=
  (@measure_comap_apply (NullMeasurableSpace ℝ volume) (LebesgueSub E)
    NullMeasurableSpace.instMeasurableSpace (volume : Measure ℝ).completion
    (fun x => x.val) (LebesgueSub.val_injective E) ((LebesgueSub.range_val E).symm ▸ hE) A).trans
    ((volume : Measure ℝ).completion_apply _)

private lemma sigmaFinite_volume_completion :
    @SigmaFinite (NullMeasurableSpace ℝ volume)
      NullMeasurableSpace.instMeasurableSpace (volume : Measure ℝ).completion :=
  (@sigmaFinite_iff (NullMeasurableSpace ℝ volume)
    NullMeasurableSpace.instMeasurableSpace (volume : Measure ℝ).completion).2 ⟨{
      set := @spanningSets ℝ Real.measurableSpace volume inferInstance
      set_mem := fun _ => mem_univ _
      finite := fun n => @measure_spanningSets_lt_top ℝ Real.measurableSpace volume inferInstance n
      spanning := @iUnion_spanningSets ℝ Real.measurableSpace volume inferInstance }⟩

theorem sigmaFinite_lebesgueSubMeasure {E : Set ℝ} (hE : NullMeasurableSet E volume) :
    SigmaFinite (lebesgueSubMeasure E) :=
  @sigmaFinite_comap (NullMeasurableSpace ℝ volume) (LebesgueSub E)
    NullMeasurableSpace.instMeasurableSpace (volume : Measure ℝ).completion
    sigmaFinite_volume_completion (fun x => x.val) (LebesgueSub.val_injective E)
    ((LebesgueSub.range_val E).symm ▸ hE)

theorem sFinite_lebesgueSubMeasure {E : Set ℝ} (hE : NullMeasurableSet E volume) :
    SFinite (lebesgueSubMeasure E) :=
  @instSFiniteOfSigmaFinite (LebesgueSub E) _ (lebesgueSubMeasure E)
    (sigmaFinite_lebesgueSubMeasure hE)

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

/-- Canonical $\mathbb{MO}$-isomorphism between a measurable subtype `S : Set (LebesgueSub E)`
and `LebesgueSub (LebesgueSub.val '' S)`. -/
noncomputable def lebesgueSubSubtypeMOIso {E : Set ℝ} (hE : NullMeasurableSet E volume)
    (S : Set (LebesgueSub E)) (hS : MeasurableSet S) :
    MOIso ((lebesgueSubMeasure E).comap Subtype.val : Measure S)
      (lebesgueSubMeasure (LebesgueSub.val '' S)) :=
  have hS' : NullMeasurableSet (LebesgueSub.val '' S) volume :=
    (measurableSet_lebesgueSub_iff hE).1 hS
  let fwd : S → LebesgueSub (LebesgueSub.val '' S) := fun x => ⟨x.1.val, ⟨x.1, x.2, rfl⟩⟩
  let bwd : LebesgueSub (LebesgueSub.val '' S) → S := fun y =>
    let x := Classical.choose y.mem
    have hx : x ∈ S ∧ x.val = y.val := Classical.choose_spec y.mem
    have hsub : (⟨y.val, hx.2 ▸ x.mem⟩ : LebesgueSub E) = x := LebesgueSub.ext hx.2.symm
    ⟨⟨y.val, hx.2 ▸ x.mem⟩,
      show (⟨y.val, hx.2 ▸ x.mem⟩ : LebesgueSub E) ∈ S by rw [hsub]; exact hx.1⟩
  let e : S ≃ LebesgueSub (LebesgueSub.val '' S) :=
    ⟨fwd, bwd, fun x => Subtype.ext (LebesgueSub.ext rfl), fun y => LebesgueSub.ext rfl⟩
  have h_imgS : ∀ U : Set S, MeasurableSet U →
      NullMeasurableSet (LebesgueSub.val '' (Subtype.val '' U)) volume :=
    fun U hU => (measurableSet_lebesgueSub_iff hE).1
      ((MeasurableEmbedding.subtype_coe hS).measurableSet_image.2 hU)
  have h_eq_pre : ∀ U : Set (LebesgueSub (LebesgueSub.val '' S)),
      (LebesgueSub.val '' (Subtype.val '' (e ⁻¹' U)) : Set ℝ) = LebesgueSub.val '' U := by
    intro U; ext r; constructor
    · rintro ⟨_, ⟨x, hxU, rfl⟩, rfl⟩; exact ⟨fwd x, hxU, rfl⟩
    · rintro ⟨y, hyU, rfl⟩
      have hfb : fwd (bwd y) = y := LebesgueSub.ext rfl
      rw [← hfb] at hyU
      exact ⟨(bwd y).1, ⟨bwd y, hyU, rfl⟩, rfl⟩
  have h_meas_fwd : Measurable e := by
    intro U hU
    rw [measurableSet_lebesgueSub_iff hS'] at hU
    refine (MeasurableEmbedding.subtype_coe hS).measurableSet_image.1 ?_
    rw [measurableSet_lebesgueSub_iff hE, h_eq_pre U]
    exact hU
  have h_meas_bwd : Measurable e.symm := by
    intro V hV
    rw [measurableSet_lebesgueSub_iff hS']
    have hV' := h_imgS V hV
    have himg_V : (LebesgueSub.val '' (e.symm ⁻¹' V) : Set ℝ) =
        LebesgueSub.val '' (Subtype.val '' V) := by
      ext r; constructor
      · rintro ⟨y, hyV, rfl⟩; exact ⟨(bwd y).1, ⟨bwd y, hyV, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hxV, rfl⟩, rfl⟩
        have hbf : e.symm (fwd x) = x := Subtype.ext (LebesgueSub.ext rfl)
        rw [← hbf] at hxV
        exact ⟨fwd x, hxV, rfl⟩
    rw [himg_V]; exact hV'
  { toEquiv := e
    measurePreserving_toFun := ⟨h_meas_fwd, Measure.ext fun U hU => by
      have h_img_sub : ∀ U' : Set S, MeasurableSet U' →
          NullMeasurableSet (Subtype.val '' U') (lebesgueSubMeasure E) :=
        fun U' hU' =>
          ((MeasurableEmbedding.subtype_coe hS).measurableSet_image.2 hU').nullMeasurableSet
      rw [Measure.map_apply h_meas_fwd hU,
        Measure.comap_apply₀ Subtype.val (lebesgueSubMeasure E) Subtype.val_injective h_img_sub
          (h_meas_fwd hU).nullMeasurableSet,
        lebesgueSubMeasure_apply hE, lebesgueSubMeasure_apply hS', h_eq_pre U]⟩
    measurePreserving_symm := ⟨h_meas_bwd, Measure.ext fun V hV => by
      have h_img_sub : ∀ U' : Set S, MeasurableSet U' →
          NullMeasurableSet (Subtype.val '' U') (lebesgueSubMeasure E) :=
        fun U' hU' =>
          ((MeasurableEmbedding.subtype_coe hS).measurableSet_image.2 hU').nullMeasurableSet
      have himg_V : (LebesgueSub.val '' (e.symm ⁻¹' V) : Set ℝ) =
          LebesgueSub.val '' (Subtype.val '' V) := by
        ext r; constructor
        · rintro ⟨y, hyV, rfl⟩; exact ⟨(bwd y).1, ⟨bwd y, hyV, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨x, hxV, rfl⟩, rfl⟩
          have hbf : e.symm (fwd x) = x := Subtype.ext (LebesgueSub.ext rfl)
          rw [← hbf] at hxV
          exact ⟨fwd x, hxV, rfl⟩
      rw [Measure.map_apply h_meas_bwd hV, lebesgueSubMeasure_apply hS',
        Measure.comap_apply₀ Subtype.val (lebesgueSubMeasure E) Subtype.val_injective h_img_sub
          hV.nullMeasurableSet,
        lebesgueSubMeasure_apply hE, himg_V]⟩
    strictMono_toFun := fun _ _ hx => hx }

@[simp] theorem lebesgueSubSubtypeMOIso_apply {E : Set ℝ} (hE : NullMeasurableSet E volume)
    (S : Set (LebesgueSub E)) (hS : MeasurableSet S) (x : S) :
    (lebesgueSubSubtypeMOIso hE S hS x : ℝ) = x.1.val := by
  unfold lebesgueSubSubtypeMOIso; rfl

@[simp] theorem lebesgueSubSubtypeMOIso_symm_apply {E : Set ℝ} (hE : NullMeasurableSet E volume)
    (S : Set (LebesgueSub E)) (hS : MeasurableSet S) (y : LebesgueSub (LebesgueSub.val '' S)) :
    ((lebesgueSubSubtypeMOIso hE S hS).symm y : ℝ) = y.val := by
  unfold lebesgueSubSubtypeMOIso; rfl

/-- The Lebesgue-measurable positive real half-line `(0, ∞)` as a totally ordered measure space. -/
abbrev PosRealLeb : Type := LebesgueSub (Ioi (0 : ℝ))

/-- The Lebesgue measure on `PosRealLeb` (`(0, ∞)`). -/
noncomputable abbrev posRealLebMeasure : Measure PosRealLeb := lebesgueSubMeasure (Ioi (0 : ℝ))

theorem sigmaFinite_posRealLebMeasure : SigmaFinite posRealLebMeasure :=
  sigmaFinite_lebesgueSubMeasure measurableSet_Ioi.nullMeasurableSet

theorem posRealLebMeasure_univ : posRealLebMeasure univ = ⊤ := by
  rw [lebesgueSubMeasure_apply measurableSet_Ioi.nullMeasurableSet, image_univ,
    LebesgueSub.range_val, Real.volume_Ioi]

private lemma lebesgueSubMeasure_mp_shift {a b d : ℝ} (h_add : ∀ x ∈ Ioi a, x + d ∈ Ioi b)
    (h_sub : ∀ y ∈ Ioi b, y - d ∈ Ioi a) :
    MeasurePreserving (fun x : LebesgueSub (Ioi a) =>
        (⟨x.val + d, h_add x.val x.mem⟩ : LebesgueSub (Ioi b)))
      (lebesgueSubMeasure (Ioi a)) (lebesgueSubMeasure (Ioi b)) := by
  have ha := (measurableSet_Ioi (a := a)).nullMeasurableSet (μ := volume)
  have hb := (measurableSet_Ioi (a := b)).nullMeasurableSet (μ := volume)
  let m : LebesgueSub (Ioi a) → LebesgueSub (Ioi b) := fun x => ⟨x.val + d, h_add x.val x.mem⟩
  have h_pre : ∀ U : Set (LebesgueSub (Ioi b)),
      LebesgueSub.val '' (m ⁻¹' U) = (· + d) ⁻¹' (LebesgueSub.val '' U) := by
    intro U; ext t; constructor
    · rintro ⟨x, hxU, rfl⟩; exact ⟨m x, hxU, rfl⟩
    · rintro ⟨y, hyU, hty⟩; dsimp only at hty
      have hta : t ∈ Ioi a := (eq_sub_of_add_eq hty.symm : t = y.val - d) ▸ h_sub y.val y.mem
      have hmy : m ⟨t, hta⟩ = y := LebesgueSub.ext hty.symm
      rw [← hmy] at hyU
      exact ⟨⟨t, hta⟩, hyU, rfl⟩
  refine lebesgueSubMeasure_mp ha hb m (fun U hU => ?_) (fun U => ?_)
  · rw [h_pre]; exact hU.preimage (measurePreserving_add_right volume d).quasiMeasurePreserving
  · rw [h_pre, measure_preimage_add_right]

/-- Translation by `c : ℝ` as an $\mathbb{MO}$-isomorphism from `(0, ∞)` to `(c, ∞)`. -/
noncomputable def shiftMOIso (c : ℝ) :
    MOIso (lebesgueSubMeasure (Ioi (0 : ℝ))) (lebesgueSubMeasure (Ioi c)) :=
  let fwd : LebesgueSub (Ioi (0 : ℝ)) → LebesgueSub (Ioi c) :=
    fun x => ⟨x.val + c, by simpa using add_lt_add_right x.mem c⟩
  let bwd : LebesgueSub (Ioi c) → LebesgueSub (Ioi (0 : ℝ)) :=
    fun y => ⟨y.val - c, sub_pos.mpr y.mem⟩
  { toEquiv := ⟨fwd, bwd, fun x => LebesgueSub.ext (add_sub_cancel_right x.val c),
      fun y => LebesgueSub.ext (sub_add_cancel y.val c)⟩
    measurePreserving_toFun := lebesgueSubMeasure_mp_shift
      (fun x hx => by simpa using add_lt_add_right hx c) (fun y hy => sub_pos.mpr hy)
    measurePreserving_symm := by
      change MeasurePreserving bwd _ _
      have h_mp := lebesgueSubMeasure_mp_shift (a := c) (b := (0 : ℝ)) (d := -c)
        (fun y hy => by simpa [sub_eq_add_neg] using sub_pos.mpr hy)
        (fun x hx => by simpa [sub_neg_eq_add] using add_lt_add_right hx c)
      convert h_mp using 2
    strictMono_toFun := fun _ _ hx => add_lt_add_left (LebesgueSub.coe_lt_coe.2 hx) c }

@[simp] theorem shiftMOIso_apply (c : ℝ) (x : LebesgueSub (Ioi (0 : ℝ))) :
    (shiftMOIso c x : ℝ) = x.val + c := by
  unfold shiftMOIso; rfl

@[simp] theorem shiftMOIso_symm_apply (c : ℝ) (y : LebesgueSub (Ioi c)) :
    ((shiftMOIso c).symm y : ℝ) = y.val - c := by
  unfold shiftMOIso; rfl

/-- The Lebesgue $\sigma$-algebra on `EReal` (`[-∞, ∞]`). -/
noncomputable abbrev erealMeasurableSpace : MeasurableSpace EReal :=
  @MeasurableSpace.map (NullMeasurableSpace ℝ volume) EReal
    (Real.toEReal : ℝ → EReal) NullMeasurableSpace.instMeasurableSpace

/-- The Lebesgue measure on `EReal` (`[-∞, ∞]`). -/
noncomputable def erealMeasure : @Measure EReal erealMeasurableSpace :=
  @Measure.map (NullMeasurableSpace ℝ volume) EReal NullMeasurableSpace.instMeasurableSpace
    erealMeasurableSpace (Real.toEReal : ℝ → EReal) (volume : Measure ℝ).completion

/-- A subset `E : Set EReal` equipped with the subspace linear order and Lebesgue
$\sigma$-algebra. -/
@[ext] structure ERealLebesgueSub (E : Set EReal) where
  /-- The underlying extended real number. -/
  val : EReal
  /-- Membership of `val` in `E`. -/
  mem : val ∈ E

namespace ERealLebesgueSub

instance instCoeOut (E : Set EReal) : CoeOut (ERealLebesgueSub E) EReal :=
  ⟨ERealLebesgueSub.val⟩

theorem val_injective (E : Set EReal) :
    Function.Injective (ERealLebesgueSub.val : ERealLebesgueSub E → EReal) :=
  fun _ _ h => ERealLebesgueSub.ext h

noncomputable instance instLinearOrder (E : Set EReal) : LinearOrder (ERealLebesgueSub E) :=
  LinearOrder.lift' ERealLebesgueSub.val (val_injective E)

@[simp] theorem coe_mk {E : Set EReal} (x : EReal) (hx : x ∈ E) :
    ((⟨x, hx⟩ : ERealLebesgueSub E) : EReal) = x := rfl

@[simp] theorem coe_le_coe {E : Set EReal} {x y : ERealLebesgueSub E} :
    (x : EReal) ≤ y ↔ x ≤ y := Iff.rfl

@[simp] theorem coe_lt_coe {E : Set EReal} {x y : ERealLebesgueSub E} :
    (x : EReal) < y ↔ x < y := Iff.rfl

theorem range_val (E : Set EReal) :
    range (ERealLebesgueSub.val : ERealLebesgueSub E → EReal) = E := by
  ext x; exact ⟨by rintro ⟨y, rfl⟩; exact y.mem, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

noncomputable instance instMeasurableSpace (E : Set EReal) :
    MeasurableSpace (ERealLebesgueSub E) :=
  @MeasurableSpace.comap (ERealLebesgueSub E) EReal
    (fun x : ERealLebesgueSub E => x.val) erealMeasurableSpace

end ERealLebesgueSub

/-- The Lebesgue subspace measure on `ERealLebesgueSub E`. -/
noncomputable def erealSubMeasure (E : Set EReal) : Measure (ERealLebesgueSub E) :=
  @Measure.comap (ERealLebesgueSub E) EReal (ERealLebesgueSub.instMeasurableSpace E)
    erealMeasurableSpace (fun x : ERealLebesgueSub E => x.val) erealMeasure

theorem measurableSet_erealMeasurableSpace_iff {s : Set EReal} :
    @MeasurableSet EReal erealMeasurableSpace s ↔
      NullMeasurableSet (((↑) : ℝ → EReal) ⁻¹' s) volume := Iff.rfl

private lemma measurable_coe_ereal : @Measurable (NullMeasurableSpace ℝ volume) EReal
    NullMeasurableSpace.instMeasurableSpace erealMeasurableSpace (Real.toEReal : ℝ → EReal) :=
  fun _ hs => hs

theorem erealMeasure_apply {s : Set EReal} (hs : @MeasurableSet EReal erealMeasurableSpace s) :
    erealMeasure s = volume (((↑) : ℝ → EReal) ⁻¹' s) :=
  (@Measure.map_apply (NullMeasurableSpace ℝ volume) EReal
    NullMeasurableSpace.instMeasurableSpace erealMeasurableSpace
    (volume : Measure ℝ).completion (Real.toEReal : ℝ → EReal)
    measurable_coe_ereal s hs).trans ((volume : Measure ℝ).completion_apply _)

theorem ereal_singleton_null_measurable (z : EReal) :
    @MeasurableSet EReal erealMeasurableSpace {z} ∧ erealMeasure {z} = 0 := by
  have h_pre : NullMeasurableSet (((↑) : ℝ → EReal) ⁻¹' {z}) ∧
      volume (((↑) : ℝ → EReal) ⁻¹' {z}) = 0 := by
    by_cases hbot : z = ⊥
    · rw [hbot, show ((↑) : ℝ → EReal) ⁻¹' {⊥} = ∅ from by ext r; simp [EReal.coe_ne_bot]]
      exact ⟨nullMeasurableSet_empty, measure_empty⟩
    · by_cases htop : z = ⊤
      · rw [htop, show ((↑) : ℝ → EReal) ⁻¹' {⊤} = ∅ from by ext r; simp [EReal.coe_ne_top]]
        exact ⟨nullMeasurableSet_empty, measure_empty⟩
      · have h_eq : ((↑) : ℝ → EReal) ⁻¹' {z} = {z.toReal} := by
          ext r; rw [mem_preimage, mem_singleton_iff, mem_singleton_iff]
          conv_lhs => rw [← EReal.coe_toReal htop hbot, EReal.coe_eq_coe_iff]
        rw [h_eq]; exact ⟨(measurableSet_singleton _).nullMeasurableSet, measure_singleton _⟩
  have hm : @MeasurableSet EReal erealMeasurableSpace {z} :=
    measurableSet_erealMeasurableSpace_iff.2 h_pre.1
  exact ⟨hm, (erealMeasure_apply hm).trans h_pre.2⟩

theorem measurableSet_ereal_bot : @MeasurableSet EReal erealMeasurableSpace {⊥} :=
  (ereal_singleton_null_measurable ⊥).1

theorem measurableSet_ereal_top : @MeasurableSet EReal erealMeasurableSpace {⊤} :=
  (ereal_singleton_null_measurable ⊤).1

theorem erealMeasure_bot : erealMeasure {⊥} = 0 := (ereal_singleton_null_measurable ⊥).2
theorem erealMeasure_top : erealMeasure {⊤} = 0 := (ereal_singleton_null_measurable ⊤).2

theorem measurableSet_erealSub_iff {E : Set EReal}
    (hE : @MeasurableSet EReal erealMeasurableSpace E) {A : Set (ERealLebesgueSub E)} :
    MeasurableSet A ↔ @MeasurableSet EReal erealMeasurableSpace (ERealLebesgueSub.val '' A) :=
  @measurableSet_comap_iff EReal (ERealLebesgueSub E) erealMeasurableSpace
    (fun x => x.val) (ERealLebesgueSub.val_injective E)
    ((ERealLebesgueSub.range_val E).symm ▸ hE) A

theorem erealSubMeasure_apply {E : Set EReal}
    (hE : @MeasurableSet EReal erealMeasurableSpace E) (A : Set (ERealLebesgueSub E)) :
    erealSubMeasure E A = erealMeasure (ERealLebesgueSub.val '' A) :=
  @measure_comap_apply EReal (ERealLebesgueSub E) erealMeasurableSpace erealMeasure
    (fun x => x.val) (ERealLebesgueSub.val_injective E)
    ((ERealLebesgueSub.range_val E).symm ▸ hE) A

private lemma sigmaFinite_erealMeasure : @SigmaFinite EReal erealMeasurableSpace erealMeasure :=
  (@sigmaFinite_iff EReal erealMeasurableSpace erealMeasure).2 ⟨{
    set := fun n => ({⊥, ⊤} : Set EReal) ∪ ((↑) : ℝ → EReal) '' spanningSets volume n
    set_mem := fun _ => mem_univ _
    finite := fun n => by
      have hm : @MeasurableSet EReal erealMeasurableSpace
          (((↑) : ℝ → EReal) '' spanningSets volume n) := by
        rw [measurableSet_erealMeasurableSpace_iff, preimage_image_eq _ EReal.coe_injective]
        exact (measurableSet_spanningSets volume n).nullMeasurableSet
      rw [← singleton_union]
      calc erealMeasure (({⊥} ∪ {⊤} : Set EReal) ∪ ((↑) : ℝ → EReal) '' spanningSets volume n)
        _ ≤ erealMeasure {⊥} + erealMeasure {⊤} +
              erealMeasure (((↑) : ℝ → EReal) '' spanningSets volume n) :=
            (measure_union_le (μ := erealMeasure) _ _).trans
              (add_le_add_left (measure_union_le (μ := erealMeasure) {⊥} {⊤}) _)
        _ = volume (spanningSets volume n) := by
            rw [erealMeasure_bot, erealMeasure_top, erealMeasure_apply hm,
              preimage_image_eq _ EReal.coe_injective, zero_add, zero_add]
        _ < ⊤ := measure_spanningSets_lt_top volume n
    spanning := by
      ext z; simp only [mem_iUnion, mem_union, mem_insert_iff, mem_singleton_iff, mem_image,
        mem_univ, iff_true]
      by_cases hbot : z = ⊥
      · exact ⟨0, Or.inl (Or.inl hbot)⟩
      · by_cases htop : z = ⊤
        · exact ⟨0, Or.inl (Or.inr htop)⟩
        · obtain ⟨n, hn⟩ :=
            mem_iUnion.1 (iUnion_spanningSets (volume : Measure ℝ) ▸ mem_univ z.toReal)
          exact ⟨n, Or.inr ⟨z.toReal, hn, EReal.coe_toReal htop hbot⟩⟩ }⟩

theorem sigmaFinite_erealSubMeasure {E : Set EReal}
    (hE : @MeasurableSet EReal erealMeasurableSpace E) :
    SigmaFinite (erealSubMeasure E) :=
  @sigmaFinite_comap EReal (ERealLebesgueSub E) erealMeasurableSpace erealMeasure
    sigmaFinite_erealMeasure (fun x => x.val) (ERealLebesgueSub.val_injective E)
    ((ERealLebesgueSub.range_val E).symm ▸ hE)

theorem sFinite_erealSubMeasure {E : Set EReal}
    (hE : @MeasurableSet EReal erealMeasurableSpace E) :
    SFinite (erealSubMeasure E) :=
  @instSFiniteOfSigmaFinite (ERealLebesgueSub E) _ (erealSubMeasure E)
    (sigmaFinite_erealSubMeasure hE)

/-- Canonical $\mathbb{MO}$-isomorphism between `E \ {⊥, ⊤}` and `((↑) : ℝ → EReal) ⁻¹' E`. -/
noncomputable def erealDiffBotTopMOIso {E : Set EReal}
    (hE : @MeasurableSet EReal erealMeasurableSpace E) :
    MOIso (erealSubMeasure (E \ ({⊥, ⊤} : Set EReal)))
      (lebesgueSubMeasure (((↑) : ℝ → EReal) ⁻¹' E)) :=
  let fwd : ERealLebesgueSub (E \ ({⊥, ⊤} : Set EReal)) →
      LebesgueSub (((↑) : ℝ → EReal) ⁻¹' E) := fun x =>
    ⟨x.val.toReal, by
      simpa [mem_preimage, EReal.coe_toReal (fun h => x.mem.2 (Or.inr h))
        (fun h => x.mem.2 (Or.inl h))] using x.mem.1⟩
  let bwd : LebesgueSub (((↑) : ℝ → EReal) ⁻¹' E) →
      ERealLebesgueSub (E \ ({⊥, ⊤} : Set EReal)) := fun r =>
    ⟨(r.val : EReal), r.mem, by
      rintro (h | h) <;> [exact EReal.coe_ne_bot r.val h; exact EReal.coe_ne_top r.val h]⟩
  have hE' : @MeasurableSet EReal erealMeasurableSpace (E \ ({⊥, ⊤} : Set EReal)) :=
    MeasurableSet.diff (m := erealMeasurableSpace) hE
      (measurableSet_ereal_bot.union measurableSet_ereal_top)
  have hE_real : NullMeasurableSet (((↑) : ℝ → EReal) ⁻¹' E) :=
    measurableSet_erealMeasurableSpace_iff.1 hE
  { toEquiv := ⟨fwd, bwd, fun x => ERealLebesgueSub.ext <|
      EReal.coe_toReal (fun h => x.mem.2 (Or.inr h)) (fun h => x.mem.2 (Or.inl h)),
      fun r => LebesgueSub.ext (EReal.toReal_coe r.val)⟩
    measurePreserving_toFun := by
      have h_fwd : ∀ A : Set (LebesgueSub (((↑) : ℝ → EReal) ⁻¹' E)),
          ((↑) : ℝ → EReal) ⁻¹' (ERealLebesgueSub.val '' (fwd ⁻¹' A)) =
            LebesgueSub.val '' A := by
        intro A; ext r; constructor
        · rintro ⟨x, hxA, hrx⟩; change x.val = (r : EReal) at hrx
          have h_toReal : x.val.toReal = r := by rw [hrx, EReal.toReal_coe]
          have hrE : r ∈ ((↑) : ℝ → EReal) ⁻¹' E := by rw [mem_preimage, ← hrx]; exact x.mem.1
          have hfx : fwd x = ⟨r, hrE⟩ := LebesgueSub.ext h_toReal
          have hxA' : fwd x ∈ A := hxA
          rw [hfx] at hxA'
          exact ⟨⟨r, hrE⟩, hxA', rfl⟩
        · rintro ⟨y, hyA, rfl⟩
          have hfby : fwd (bwd y) = y := LebesgueSub.ext (EReal.toReal_coe y.val)
          rw [← hfby] at hyA
          exact ⟨bwd y, hyA, rfl⟩
      refine measurePreserving_of_fun fwd (fun A hA => ?_) (fun A hA => ?_)
      · rw [measurableSet_erealSub_iff hE', measurableSet_erealMeasurableSpace_iff, h_fwd]
        exact (measurableSet_lebesgueSub_iff hE_real).1 hA
      · have heA : MeasurableSet (fwd ⁻¹' A) := by
          rw [measurableSet_erealSub_iff hE', measurableSet_erealMeasurableSpace_iff, h_fwd]
          exact (measurableSet_lebesgueSub_iff hE_real).1 hA
        rw [erealSubMeasure_apply hE',
          erealMeasure_apply ((measurableSet_erealSub_iff hE').1 heA), h_fwd,
          lebesgueSubMeasure_apply hE_real]
    measurePreserving_symm := by
      have h_bwd : ∀ B : Set (ERealLebesgueSub (E \ ({⊥, ⊤} : Set EReal))),
          LebesgueSub.val '' (bwd ⁻¹' B) =
            ((↑) : ℝ → EReal) ⁻¹' (ERealLebesgueSub.val '' B) := by
        intro B; ext r; constructor
        · rintro ⟨y, hyB, rfl⟩; exact ⟨bwd y, hyB, rfl⟩
        · rintro ⟨x, hxB, hrx⟩; change (x.val : EReal) = (r : EReal) at hrx
          have hrE : r ∈ ((↑) : ℝ → EReal) ⁻¹' E := by rw [mem_preimage, ← hrx]; exact x.mem.1
          have hbx : bwd ⟨r, hrE⟩ = x := ERealLebesgueSub.ext hrx.symm
          have hxB' : bwd ⟨r, hrE⟩ ∈ B := hbx.symm ▸ hxB
          exact ⟨⟨r, hrE⟩, hxB', rfl⟩
      refine measurePreserving_of_fun bwd (fun B hB => ?_) (fun B hB => ?_)
      · rw [measurableSet_lebesgueSub_iff hE_real, h_bwd]
        exact (measurableSet_erealSub_iff hE').1 hB
      · rw [lebesgueSubMeasure_apply hE_real, h_bwd, erealSubMeasure_apply hE',
          erealMeasure_apply ((measurableSet_erealSub_iff hE').1 hB)]
    strictMono_toFun := fun x₁ x₂ hx => by
      have h1 := EReal.coe_toReal (fun h => x₁.mem.2 (Or.inr h)) (fun h => x₁.mem.2 (Or.inl h))
      have h2 := EReal.coe_toReal (fun h => x₂.mem.2 (Or.inr h)) (fun h => x₂.mem.2 (Or.inl h))
      change x₁.val.toReal < x₂.val.toReal; rw [← EReal.coe_lt_coe_iff, h1, h2]; exact hx }

@[simp] theorem erealDiffBotTopMOIso_apply {E : Set EReal}
    (hE : @MeasurableSet EReal erealMeasurableSpace E)
    (x : ERealLebesgueSub (E \ ({⊥, ⊤} : Set EReal))) :
    (erealDiffBotTopMOIso hE x : ℝ) = x.val.toReal := by
  unfold erealDiffBotTopMOIso; rfl

@[simp] theorem erealDiffBotTopMOIso_symm_apply {E : Set EReal}
    (hE : @MeasurableSet EReal erealMeasurableSpace E)
    (r : LebesgueSub (((↑) : ℝ → EReal) ⁻¹' E)) :
    ((erealDiffBotTopMOIso hE).symm r : EReal) = (r.val : EReal) := by
  unfold erealDiffBotTopMOIso; rfl

/-! ### Automatic Measurability of Monotone Measure-Preserving Bijections (`Proposition 5.1`) -/

private lemma measurableSet_image_borel_of_bijective_monotone {E F : Set ℝ}
    (hF : NullMeasurableSet F volume) (e : LebesgueSub E ≃ LebesgueSub F) (he_mono : Monotone e)
    {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet (e '' (LebesgueSub.val ⁻¹' B)) := by
  have h_Ioo : ∀ a b : ℝ, MeasurableSet (e '' (LebesgueSub.val ⁻¹' Ioo a b)) := by
    intro a b; let U : Set (LebesgueSub E) := LebesgueSub.val ⁻¹' Ioo a b
    let J : Set ℝ := {y : ℝ | ∃ x₁ ∈ U, ∃ x₂ ∈ U, (e x₁ : ℝ) ≤ y ∧ y ≤ (e x₂ : ℝ)}
    have hJ_ord : J.OrdConnected := ⟨fun _ ⟨x₁, hx₁, _, _, hy₁, _⟩ _ ⟨_, _, x₂', hx₂', _, hy₂⟩
      _ ⟨hl, hh⟩ => ⟨x₁, hx₁, x₂', hx₂', hy₁.trans hl, hh.trans hy₂⟩⟩
    have hJ_pre : LebesgueSub.val ⁻¹' J = e '' U := by
      ext z; constructor
      · rintro ⟨x₁, hx₁, x₂, hx₂, h1, h2⟩
        have hs : StrictMono e := he_mono.strictMono_of_injective e.injective
        have hx1 : x₁ ≤ e.symm z := by
          by_contra hlt; exact absurd (hs (lt_of_not_ge hlt)) (not_lt.mpr (by simpa using h1))
        have hx2 : e.symm z ≤ x₂ := by
          by_contra hlt; exact absurd (hs (lt_of_not_ge hlt)) (not_lt.mpr (by simpa using h2))
        exact ⟨e.symm z, ⟨lt_of_lt_of_le hx₁.1 hx1, lt_of_le_of_lt hx2 hx₂.2⟩, e.apply_symm_apply z⟩
      · rintro ⟨x, hx, hxz⟩; subst hxz; exact ⟨x, hx, x, hx, le_rfl, le_rfl⟩
    rw [measurableSet_lebesgueSub_iff hF, ← hJ_pre]
    have himg : (LebesgueSub.val '' (LebesgueSub.val ⁻¹' J : Set (LebesgueSub F)) : Set ℝ) =
        F ∩ J := by
      ext r; constructor
      · rintro ⟨y, hyJ, rfl⟩; exact ⟨y.mem, hyJ⟩
      · rintro ⟨hrF, hrJ⟩; exact ⟨⟨r, hrF⟩, hrJ, rfl⟩
    rw [himg]
    exact hF.inter hJ_ord.measurableSet.nullMeasurableSet
  rw [show e '' (LebesgueSub.val ⁻¹' B) = (LebesgueSub.val ∘ e.symm) ⁻¹' B from by ext z; simp]
  refine (show Measurable (LebesgueSub.val ∘ e.symm) from ?_) hB
  rw [show (Real.measurableSpace : MeasurableSpace ℝ) = borel ℝ from rfl,
    Real.borel_eq_generateFrom_Ioo_rat]
  refine measurable_generateFrom fun s hs => ?_
  rcases mem_iUnion₂.1 hs with ⟨a, b, hs'⟩; rcases mem_iUnion.1 hs' with ⟨_, rfl⟩
  rw [show (LebesgueSub.val ∘ e.symm) ⁻¹' Ioo (a : ℝ) (b : ℝ) =
    e '' (LebesgueSub.val ⁻¹' Ioo (a : ℝ) (b : ℝ)) from by ext z; simp]
  exact h_Ioo a b

/-- A bijective, monotone, measure-preserving map between Lebesgue-measurable subsets of `ℝ` has
a measurable, measure-preserving inverse and thus defines an $\mathbb{MO}$-isomorphism
(`Proposition 5.1`). -/
noncomputable def moIsoOfBijectiveMonotoneMeasurePreserving {E F : Set ℝ}
    (hE : NullMeasurableSet E volume) (hF : NullMeasurableSet F volume)
    (m : LebesgueSub E → LebesgueSub F) (hm_bij : Function.Bijective m) (hm_mono : Monotone m)
    (hm_mp : MeasurePreserving m (lebesgueSubMeasure E) (lebesgueSubMeasure F)) :
    MOIso (lebesgueSubMeasure E) (lebesgueSubMeasure F) :=
  MOIso.ofBijectiveMonotone m hm_bij hm_mono hm_mp <| by
    let e : LebesgueSub E ≃ LebesgueSub F := Equiv.ofBijective m hm_bij
    have he_mp : MeasurePreserving e (lebesgueSubMeasure E) (lebesgueSubMeasure F) := hm_mp
    have h_img_mble : ∀ A : Set (LebesgueSub E), MeasurableSet A → MeasurableSet (e '' A) := by
      intro A hA; have hA_null := (measurableSet_lebesgueSub_iff hE).1 hA
      let C := toMeasurable volume (LebesgueSub.val '' A)
      let N := toMeasurable volume (C \ LebesgueSub.val '' A)
      have hN_zero : volume N = 0 :=
        (measure_toMeasurable _).trans (ae_eq_set.1 hA_null.toMeasurable_ae_eq).1
      let A_C : Set (LebesgueSub E) := LebesgueSub.val ⁻¹' C
      let A_N : Set (LebesgueSub E) := LebesgueSub.val ⁻¹' N
      have hA_sub_C : A ⊆ A_C := fun x hx => subset_toMeasurable volume _ ⟨x, hx, rfl⟩
      have hdiff_sub_N : A_C \ A ⊆ A_N := fun x ⟨hxC, hxA⟩ =>
        subset_toMeasurable volume _ ⟨hxC, fun ⟨y, hyA, hyx⟩ => hxA (LebesgueSub.ext hyx ▸ hyA)⟩
      have heC := measurableSet_image_borel_of_bijective_monotone hF e hm_mono
        (measurableSet_toMeasurable volume (LebesgueSub.val '' A))
      have heN := measurableSet_image_borel_of_bijective_monotone hF e hm_mono
        (measurableSet_toMeasurable volume (C \ LebesgueSub.val '' A))
      have heN_zero : volume (LebesgueSub.val '' (e '' A_N)) = 0 := by
        rw [← lebesgueSubMeasure_apply hF, ← he_mp.measure_preimage heN.nullMeasurableSet,
          preimage_image_eq A_N e.injective, lebesgueSubMeasure_apply hE]
        exact measure_mono_null (image_preimage_subset _ _) hN_zero
      have hediff_mble : MeasurableSet (e '' A_C \ e '' A) := by
        rw [measurableSet_lebesgueSub_iff hF]
        refine NullMeasurableSet.of_null (measure_mono_null ?_ heN_zero)
        rw [← image_sdiff e.injective]; exact image_mono (image_mono hdiff_sub_N)
      rw [← sdiff_sdiff_eq_self (image_mono hA_sub_C)]; exact heC.diff hediff_mble
    refine measurePreserving_of_fun e.symm (fun A hA => ?_) (fun A hA => ?_)
    · rw [← e.image_eq_preimage_symm]; exact h_img_mble A hA
    · have heA := h_img_mble A hA
      rw [← e.image_eq_preimage_symm, ← he_mp.measure_preimage heA.nullMeasurableSet,
        preimage_image_eq A e.injective]

@[simp] theorem coe_moIsoOfBijectiveMonotoneMeasurePreserving {E F : Set ℝ}
    (hE : NullMeasurableSet E volume) (hF : NullMeasurableSet F volume)
    (m : LebesgueSub E → LebesgueSub F) (hm_bij : Function.Bijective m) (hm_mono : Monotone m)
    (hm_mp : MeasurePreserving m (lebesgueSubMeasure E) (lebesgueSubMeasure F)) :
    (moIsoOfBijectiveMonotoneMeasurePreserving hE hF m hm_bij hm_mono hm_mp :
      LebesgueSub E → LebesgueSub F) = m := by
  unfold moIsoOfBijectiveMonotoneMeasurePreserving; rfl

/-! ### Bijective Restriction Outside a Null Set (`Proposition 5.2`) -/

private lemma exists_null_bijective_aux {E F : Type*} [LinearOrder E] [LinearOrder F]
    {mE : MeasurableSpace E} {mF : MeasurableSpace F} {μE : @Measure E mE} {μF : @Measure F mF}
    (m : F → E) (hm_surj : Function.Surjective m) (hm_mono : Monotone m)
    (hm_mp : @MeasurePreserving F E mF mE m μF μE)
    (h_singleton : ∀ x : E, @MeasurableSet E mE {x} ∧ μE {x} = 0)
    (ι : F → EReal) (hι : StrictMono ι) :
    ∃ F₀ : Set F, μF F₀ = 0 ∧ Function.Bijective (fun y : ↥(F₀ᶜ) => m y.1) := by
  let E₀ : Set E := {x : E | ¬ (m ⁻¹' {x}).Subsingleton}
  have h_ex : ∀ x : E₀, ∃ q : ℚ, ∃ y₁ y₂ : F,
      m y₁ = x.1 ∧ m y₂ = x.1 ∧ ι y₁ < ((q : ℝ) : EReal) ∧ ((q : ℝ) : EReal) < ι y₂ := by
    rintro ⟨x, hx⟩; simp only [E₀, mem_ofPred_eq, Set.not_subsingleton_iff] at hx
    rcases hx with ⟨y₁, hy₁, y₂, hy₂, hne⟩; rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨q, hq₁, hq₂⟩ := EReal.exists_rat_btwn_of_lt (hι hlt)
      exact ⟨q, y₁, y₂, hy₁, hy₂, hq₁, hq₂⟩
    · obtain ⟨q, hq₁, hq₂⟩ := EReal.exists_rat_btwn_of_lt (hι hlt)
      exact ⟨q, y₂, y₁, hy₂, hy₁, hq₁, hq₂⟩
  choose q y₁ y₂ hy₁ hy₂ hq₁ hq₂ using h_ex
  have hq_inj : Function.Injective q := by
    intro x x' hqq; by_contra hne
    have h_step : ∀ a b : E₀, a.1 < b.1 → ((q a : ℝ) : EReal) < ((q b : ℝ) : EReal) := by
      intro a b hab
      have hy_lt : y₂ a < y₁ b := by
        by_contra hle
        exact absurd (hm_mono (le_of_not_gt hle)) (not_le.mpr ((hy₁ b).symm ▸ (hy₂ a).symm ▸ hab))
      exact (hq₂ a).trans ((hι hy_lt).trans (hq₁ b))
    rcases lt_or_gt_of_ne (fun h => hne (Subtype.ext h)) with hlt | hlt
    · exact lt_irrefl _ (hqq ▸ h_step x x' hlt)
    · exact lt_irrefl _ (hqq ▸ h_step x' x hlt)
  have : Countable E₀ := hq_inj.countable
  let f : E₀ → F := fun x => Classical.choose (hm_surj x.1)
  have hf_spec : ∀ x : E₀, m (f x) = x.1 := fun x => Classical.choose_spec (hm_surj x.1)
  let F₀ : Set F := ⋃ x : E₀, (m ⁻¹' {x.1} \ {f x})
  refine ⟨F₀, measure_iUnion_null fun x =>
    measure_mono_null sdiff_subset (hm_mp.preimage_null (h_singleton x.1).2), ?_, ?_⟩
  · rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ heq; change m y₁ = m y₂ at heq
    by_cases hx : m y₁ ∈ E₀
    · let x : E₀ := ⟨m y₁, hx⟩
      have h1 : y₁ = f x := by by_contra hne; exact hy₁ (mem_iUnion.2 ⟨x, rfl, hne⟩)
      have h2 : y₂ = f x := by by_contra hne; exact hy₂ (mem_iUnion.2 ⟨x, heq.symm, hne⟩)
      exact Subtype.ext (h1.trans h2.symm)
    · exact Subtype.ext ((by simpa [E₀] using hx : (m ⁻¹' {m y₁}).Subsingleton) rfl heq.symm)
  · intro x; by_cases hx : x ∈ E₀
    · let x₀ : E₀ := ⟨x, hx⟩; refine ⟨⟨f x₀, fun hmem => ?_⟩, hf_spec x₀⟩
      rcases mem_iUnion.1 hmem with ⟨x', hmx', hne⟩
      exact hne (congrArg f (Subtype.ext ((hf_spec x₀).symm.trans hmx')))
    · obtain ⟨y, hy⟩ := hm_surj x; refine ⟨⟨y, fun hmem => ?_⟩, hy⟩
      rcases mem_iUnion.1 hmem with ⟨x', hmx', _⟩; exact hx ((hy.symm.trans hmx') ▸ x'.2)

/-- Any surjective, monotone, measure-preserving map between Lebesgue-measurable subsets of `ℝ`
restricts to a bijection outside a measure-zero subset (`Proposition 5.2`). -/
theorem exists_null_bijective_of_surjective_monotone_measurePreserving
    {E F : Set ℝ} (hE : NullMeasurableSet E volume) (_hF : NullMeasurableSet F volume)
    (m : LebesgueSub F → LebesgueSub E) (hm_surj : Function.Surjective m) (hm_mono : Monotone m)
    (hm_mp : MeasurePreserving m (lebesgueSubMeasure F) (lebesgueSubMeasure E)) :
    ∃ F₀ : Set (LebesgueSub F),
      lebesgueSubMeasure F F₀ = 0 ∧ Function.Bijective (fun y : ↥(F₀ᶜ) => m y.1) := by
  refine exists_null_bijective_aux m hm_surj hm_mono hm_mp (fun x => ⟨?_, ?_⟩)
    (fun y : LebesgueSub F => (y.val : EReal)) (fun _ _ hy => EReal.coe_lt_coe_iff.2 hy)
  · rw [measurableSet_lebesgueSub_iff hE, image_singleton]
    exact (measurableSet_singleton x.val).nullMeasurableSet
  · rw [lebesgueSubMeasure_apply hE, image_singleton, measure_singleton]

/-- Any surjective, monotone, measure-preserving map between Lebesgue-measurable subsets of `EReal`
restricts to a bijection outside a measure-zero subset
(`Proposition 5.2`). -/
theorem exists_null_bijective_of_surjective_monotone_measurePreserving_ereal {E F : Set EReal}
    (hE : @MeasurableSet EReal erealMeasurableSpace E)
    (_hF : @MeasurableSet EReal erealMeasurableSpace F)
    (m : ERealLebesgueSub F → ERealLebesgueSub E)
    (hm_surj : Function.Surjective m) (hm_mono : Monotone m)
    (hm_mp : MeasurePreserving m (erealSubMeasure F) (erealSubMeasure E)) :
    ∃ F₀ : Set (ERealLebesgueSub F),
      erealSubMeasure F F₀ = 0 ∧ Function.Bijective (fun y : ↥(F₀ᶜ) => m y.1) := by
  refine exists_null_bijective_aux m hm_surj hm_mono hm_mp (fun x => ⟨?_, ?_⟩)
    (fun y => y.val) (fun _ _ hy => hy)
  · rw [measurableSet_erealSub_iff hE, image_singleton]
    exact (ereal_singleton_null_measurable x.val).1
  · rw [erealSubMeasure_apply hE, image_singleton]
    exact (ereal_singleton_null_measurable x.val).2

end Papers.arxiv_1903_04009
