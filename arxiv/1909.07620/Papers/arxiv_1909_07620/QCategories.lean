module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soichiro Fujii, "Enriched categories and
   tropical mathematics", arXiv:1909.07620 (v2), https://arxiv.org/abs/1909.07620v2. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Quantale
public import Mathlib.Order.CompleteLattice.Defs
public import Mathlib.Topology.EMetricSpace.Defs
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Papers.arxiv_1909_07620.LocaleAndRelationQuantales
public import Papers.arxiv_1909_07620.Matrices
public import Papers.arxiv_1909_07620.QuantaleExamples
public import Papers.arxiv_1909_07620.Semimodules

import PaperLib.Algebra.Order.InvolutiveQuantale
import Mathlib.Order.Basic
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.Lattice
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# `Q`-Categories and Stubbe's Equivalence with Complete Semimodules

This module develops `Q`-enriched categories (`QCategory`), their identification with reflexive
and transitive square `Q`-matrices, concrete examples over `TruthVal`, `NNRMin`, and
`NNRMinMax` (including all three strict-generality witnesses separating Lawvere metric spaces from
ordinary metric spaces), the induced preorder and skeletality, copowers and powers, completeness,
and Stubbe's bijection between left complete `Q`-semimodules and skeletal and complete
`Q`-categories, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1909_07620.QCategory`, `QCategory.toQMat`, `QCategory.equivQMat`: `Q`-categories
  and their equivalence with square `Q`-matrices `X` satisfying `I ≤ X` and `X ∘ X ≤ X`.
- `Papers.arxiv_1909_07620.QCategory.truthValEquivPreorder`: identification of
  `TruthVal`-categories with preorders.
- `Papers.arxiv_1909_07620.QCategory.nnrMinEquivLawvereMetric`, `ofPseudoEMetricSpace`,
  `ofMetricSpace`, `nnrMinCatInfiniteDist`, `nnrMinCatAsymmetric`, `nnrMinCatIndistinguishable`:
  generalized metric spaces as `NNRMin`-categories and strict-generality witnesses.
- `Papers.arxiv_1909_07620.QCategory.nnrMinMaxEquivUltrametric`, `ofUltrametricSpace`:
  generalized ultrametric spaces as `NNRMinMax`-categories.
- `Papers.arxiv_1909_07620.QCategory.ofSemimodule`, `toPreorder`, `IsIsoObj`, `IsSkeletal`,
  `IsCopower`, `IsPower`, `IsCopowered`, `IsPowered`, `IsOrderComplete`, `IsComplete`:
  order-theoretic and enriched-categorical structure on `Q`-categories.
- `Papers.arxiv_1909_07620.LeftCompleteSemimoduleStruct`,
  `stubbeSemimoduleEquivSkeletalCompleteQCategory`: Stubbe's bijection between left complete
  `Q`-semimodules and skeletal complete `Q`-categories.

## Source correspondence

Formalizes Section 6 (`sec:Q-cat`, lines 1170–1271 of `0paper.tex`) of Soichiro Fujii, *Enriched
categories and tropical mathematics*, `arXiv:1909.07620v2`: the definition and matrix equivalence
for `Q`-categories, the examples for `TV`, `nonnegRmin` (`ex:nonnegRmin_cat_gms`), and
`nonnegRminmax`, the passage from left complete semimodules to `Q`-categories
(`def:comp_semimod_to_Qcat`), the induced preorder (`eqn:preorder_on_Qcat`), skeletality,
copowers and powers, completeness, and Stubbe's correspondence.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_1909_07620

open scoped Quantale

section QCategoryCore

/-- A `Q`-category on object type `Obj` over a quantale `Q`, consisting of hom-objects
`hom c c' : Q` satisfying `1 ≤ hom c c` and `hom c' c'' * hom c c' ≤ hom c c''`. -/
@[ext]
structure QCategory (Q : Type*) (Obj : Type*) [Monoid Q] [CompleteLattice Q]
    [IsQuantale Q] where
  /-- Hom-object `C(c, c') ∈ Q` from `c` to `c'`. -/
  hom : Obj → Obj → Q
  /-- Identity axiom `1 ≤ C(c, c)`. -/
  one_le_hom : ∀ c : Obj, 1 ≤ hom c c
  /-- Composition axiom `C(c', c'') * C(c, c') ≤ C(c, c'')`. -/
  hom_mul_hom_le : ∀ c c' c'' : Obj, hom c' c'' * hom c c' ≤ hom c c''

namespace QCategory

variable {Q Obj : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]

/-- Interpret a `Q`-category `C` as a square `Q`-matrix `Obj ⇸ Obj` with `C_{c', c} = C(c, c')`. -/
def toQMat (C : QCategory Q Obj) : QMat Q Obj Obj :=
  ⟨fun c' c ↦ C.hom c c'⟩

/-- Definitional formula for `QCategory.toQMat`. -/
theorem toQMat_def (C : QCategory Q Obj) :
    C.toQMat = ⟨fun c' c ↦ C.hom c c'⟩ := by rfl

/-- Entrywise formula for `C.toQMat`. -/
@[simp, grind =]
theorem entry_toQMat (C : QCategory Q Obj) (c' c : Obj) :
    C.toQMat.entry c' c = C.hom c c' := by rfl

/-- The identity matrix lies below `C.toQMat`: `I ≤ C.toQMat`. -/
theorem id_le_toQMat (C : QCategory Q Obj) : QMat.id Obj ≤ C.toQMat := by
  classical
  rw [QMat.le_iff]
  intro c' c
  rw [QMat.entry_id, entry_toQMat]
  split_ifs with h
  · subst h; exact C.one_le_hom c'
  · exact bot_le

/-- `C.toQMat` is closed under matrix composition: `C.toQMat ∘ C.toQMat ≤ C.toQMat`. -/
theorem toQMat_comp_le (C : QCategory Q Obj) : C.toQMat.comp C.toQMat ≤ C.toQMat := by
  rw [QMat.le_iff]
  intro c'' c
  rw [QMat.entry_comp, entry_toQMat]
  exact iSup_le fun c' ↦ C.hom_mul_hom_le c c' c''

variable (Q Obj) in
/-- Equivalence between `Q`-categories on `Obj` and square `Q`-matrices `X : Obj ⇸ Obj`
satisfying `QMat.id Obj ≤ X` and `X.comp X ≤ X`. -/
def equivQMat :
    QCategory Q Obj ≃ {X : QMat Q Obj Obj // QMat.id Obj ≤ X ∧ X.comp X ≤ X} where
  toFun C := ⟨C.toQMat, C.id_le_toQMat, C.toQMat_comp_le⟩
  invFun X :=
    { hom := fun c c' ↦ X.1.entry c' c
      one_le_hom := fun c ↦ by
        have h0 := QMat.le_iff.mp X.2.1 c c
        rw [QMat.entry_id] at h0
        simpa using h0
      hom_mul_hom_le := fun c c' c'' ↦ by
        have h0 := QMat.le_iff.mp X.2.2 c'' c
        rw [QMat.entry_comp] at h0
        exact (le_iSup (fun b ↦ X.1.entry c'' b * X.1.entry b c) c').trans h0 }
  left_inv C := by ext; rfl
  right_inv X := by ext; rfl

/-- Evaluation of `QCategory.equivQMat`. -/
@[simp, grind =]
theorem equivQMat_apply (C : QCategory Q Obj) :
    (equivQMat Q Obj C).1 = C.toQMat := by rfl

/-- Hom-objects of `(QCategory.equivQMat Q Obj).symm X`. -/
@[simp, grind =]
theorem equivQMat_symm_hom (X : {X : QMat Q Obj Obj // QMat.id Obj ≤ X ∧ X.comp X ≤ X})
    (c c' : Obj) :
    ((equivQMat Q Obj).symm X).hom c c' = X.1.entry c' c := by rfl

end QCategory

end QCategoryCore

section ConcreteExamples

namespace QCategory

/-- Equivalence between `TruthVal`-categories on `Obj` and preorders on `Obj`, identifying
`c ≤ c'` with `(C.hom c c').toProp` (`1 ≤ C.hom c c'`). -/
def truthValEquivPreorder (Obj : Type*) : QCategory TruthVal Obj ≃ Preorder Obj where
  toFun C :=
    { le := fun c c' ↦ (C.hom c c').toProp
      le_refl := fun c ↦ TruthVal.one_le_iff_toProp.mp (C.one_le_hom c)
      le_trans := fun c c' c'' h1 h2 ↦ by
        rw [← TruthVal.one_le_iff_toProp] at h1 h2 ⊢
        have hmul : (1 : TruthVal) ≤ C.hom c' c'' * C.hom c c' :=
          (one_mul (1 : TruthVal)).symm.trans_le (mul_le_mul' h2 h1)
        exact hmul.trans (C.hom_mul_hom_le c c' c'') }
  invFun P :=
    { hom := fun c c' ↦ TruthVal.ofProp (@LE.le Obj P.toLE c c')
      one_le_hom := fun c ↦ (TruthVal.one_le_ofProp_iff _).mpr (P.le_refl c)
      hom_mul_hom_le := fun c c' c'' ↦ by
        by_cases h1 : @LE.le Obj P.toLE c c'
        · by_cases h2 : @LE.le Obj P.toLE c' c''
          · have h12 : @LE.le Obj P.toLE c c'' := P.le_trans c c' c'' h1 h2
            rw [(TruthVal.ofProp_eq_one_iff _).mpr h12]
            exact le_top
          · have hf : TruthVal.ofProp (@LE.le Obj P.toLE c' c'') = ⊥ := by
              cases hval : TruthVal.ofProp (@LE.le Obj P.toLE c' c'') with
              | mk b =>
                cases b
                · rfl
                · exact absurd ((TruthVal.ofProp_eq_one_iff _).mp hval) h2
            rw [hf, Quantale.bot_mul]
            exact bot_le
        · have hf : TruthVal.ofProp (@LE.le Obj P.toLE c c') = ⊥ := by
            cases hval : TruthVal.ofProp (@LE.le Obj P.toLE c c') with
            | mk b =>
              cases b
              · rfl
              · exact absurd ((TruthVal.ofProp_eq_one_iff _).mp hval) h1
          rw [hf, Quantale.mul_bot]
          exact bot_le }
  left_inv C := by
    ext c c'
    change (TruthVal.ofProp (C.hom c c').toProp).val = (C.hom c c').val
    by_cases h : (C.hom c c').toProp
    · have h1 : TruthVal.ofProp (C.hom c c').toProp = 1 :=
        (TruthVal.ofProp_eq_one_iff _).mpr h
      have h2 : 1 ≤ C.hom c c' := TruthVal.one_le_iff_toProp.mpr h
      rw [h1]
      cases hc : C.hom c c' with
      | mk b =>
        cases b
        · exact absurd (hc ▸ h2) (by decide)
        · rfl
    · have h0 : TruthVal.ofProp (C.hom c c').toProp = ⊥ := by
        cases hval : TruthVal.ofProp (C.hom c c').toProp with
        | mk b =>
          cases b
          · rfl
          · exact absurd ((TruthVal.ofProp_eq_one_iff _).mp hval) h
      rw [h0]
      cases hc : C.hom c c' with
      | mk b =>
        cases b
        · rfl
        · exact absurd (TruthVal.one_le_iff_toProp.mp (by rw [hc]; exact le_rfl)) h
  right_inv P := Preorder.ext fun c c' ↦ TruthVal.toProp_ofProp_iff _

/-- Order relation in `truthValEquivPreorder Obj C`. -/
theorem truthValEquivPreorder_le_iff (Obj : Type*) (C : QCategory TruthVal Obj) (c c' : Obj) :
    (@LE.le Obj (truthValEquivPreorder Obj C).toLE c c') ↔ (C.hom c c').toProp := by
  rfl

/-- Hom-objects of `(truthValEquivPreorder Obj).symm P`. -/
@[simp]
theorem truthValEquivPreorder_symm_hom (Obj : Type*) (P : Preorder Obj) (c c' : Obj) :
    ((truthValEquivPreorder Obj).symm P).hom c c' =
      TruthVal.ofProp (@LE.le Obj P.toLE c c') := by
  rfl

/-- Equivalence between `NNRMin`-categories on `Obj` and generalized (Lawvere) metric spaces
on `Obj` taking values in `[0, ∞]`. -/
def nnrMinEquivLawvereMetric (Obj : Type*) :
    QCategory NNRMin Obj ≃
      {d : Obj → Obj → ENNReal // (∀ c, d c c = 0) ∧ ∀ a b c, d a c ≤ d a b + d b c} where
  toFun C :=
    ⟨fun c c' ↦ (C.hom c c').toENNReal,
     fun c ↦ le_zero_iff.mp ((NNRMin.le_iff.mp (C.one_le_hom c)).trans_eq NNRMin.toENNReal_one),
     fun a b c ↦ by
       have hle := NNRMin.le_iff.mp (C.hom_mul_hom_le a b c)
       rw [NNRMin.toENNReal_mul, add_comm] at hle
       exact hle⟩
  invFun d :=
    { hom := fun c c' ↦ ⟨d.1 c c'⟩
      one_le_hom := fun c ↦ NNRMin.le_iff.mpr (by rw [d.2.1 c, NNRMin.toENNReal_one])
      hom_mul_hom_le := fun a b c ↦
        NNRMin.le_iff.mpr ((d.2.2 a b c).trans_eq (add_comm _ _)) }
  left_inv C := by ext; rfl
  right_inv d := by ext; rfl

/-- Evaluation of `nnrMinEquivLawvereMetric`. -/
@[simp, grind =]
theorem nnrMinEquivLawvereMetric_apply (Obj : Type*) (C : QCategory NNRMin Obj)
    (c c' : Obj) :
    (nnrMinEquivLawvereMetric Obj C).1 c c' = (C.hom c c').toENNReal := by rfl

/-- Hom-objects of `(nnrMinEquivLawvereMetric Obj).symm d`. -/
@[simp, grind =]
theorem nnrMinEquivLawvereMetric_symm_hom (Obj : Type*)
    (d : {d : Obj → Obj → ENNReal // (∀ c, d c c = 0) ∧ ∀ a b c, d a c ≤ d a b + d b c})
    (c c' : Obj) :
    ((nnrMinEquivLawvereMetric Obj).symm d).hom c c' = ⟨d.1 c c'⟩ := by rfl

/-- Canonical `NNRMin`-category induced by a `PseudoEMetricSpace`. -/
def ofPseudoEMetricSpace (Obj : Type*) [PseudoEMetricSpace Obj] : QCategory NNRMin Obj :=
  (nnrMinEquivLawvereMetric Obj).symm ⟨edist, edist_self, fun a b c ↦ edist_triangle a b c⟩

/-- Hom-objects of `ofPseudoEMetricSpace Obj` are `⟨edist c c'⟩`. -/
@[simp, grind =]
theorem ofPseudoEMetricSpace_hom (Obj : Type*) [PseudoEMetricSpace Obj] (c c' : Obj) :
    (ofPseudoEMetricSpace Obj).hom c c' = ⟨edist c c'⟩ := by rfl

/-- Canonical `NNRMin`-category induced by a `MetricSpace`. -/
def ofMetricSpace (Obj : Type*) [MetricSpace Obj] : QCategory NNRMin Obj :=
  ofPseudoEMetricSpace Obj

/-- Distance in `ofMetricSpace Obj` agrees with `ENNReal.ofReal (dist c c')`. -/
@[simp, grind =]
theorem ofMetricSpace_hom_toENNReal (Obj : Type*) [MetricSpace Obj] (c c' : Obj) :
    ((ofMetricSpace Obj).hom c c').toENNReal = ENNReal.ofReal (dist c c') := by
  change (⟨edist c c'⟩ : NNRMin).toENNReal = ENNReal.ofReal (dist c c')
  exact edist_dist c c'

/-- Strict-generality witness (a): an `NNRMin`-category on `Bool` whose distance attains `∞`. -/
def nnrMinCatInfiniteDist : QCategory NNRMin Bool :=
  (nnrMinEquivLawvereMetric Bool).symm
    ⟨fun a b ↦ if a = b then 0 else ⊤,
     fun c ↦ by simp,
     fun a b c ↦ by
       cases a <;> cases b <;> cases c <;> simp⟩

/-- In `nnrMinCatInfiniteDist`, the distance from `false` to `true` is `⊤`. -/
theorem nnrMinCatInfiniteDist_hom_false_true :
    (nnrMinCatInfiniteDist.hom false true).toENNReal = ⊤ := by
  change ((if false = true then (0 : ENNReal) else ⊤) : ENNReal) = ⊤
  simp

/-- Strict-generality witness (b): an `NNRMin`-category on `Bool` with non-symmetric directed
distances (`d(false, true) = 1 ≠ 2 = d(true, false)`). -/
def nnrMinCatAsymmetric : QCategory NNRMin Bool :=
  (nnrMinEquivLawvereMetric Bool).symm
    ⟨fun a b ↦ if a = b then 0 else if a = false then 1 else 2,
     fun c ↦ by simp,
     fun a b c ↦ by
       cases a <;> cases b <;> cases c <;> simp⟩

/-- In `nnrMinCatAsymmetric`, `hom false true ≠ hom true false`. -/
theorem nnrMinCatAsymmetric_ne :
    nnrMinCatAsymmetric.hom false true ≠ nnrMinCatAsymmetric.hom true false := by
  intro h
  have h0 := congrArg NNRMin.toENNReal h
  change (1 : ENNReal) = 2 at h0
  norm_num at h0

/-- Strict-generality witness (c): an `NNRMin`-category on `Bool` with zero distance between
distinct points (`false ≠ true`). -/
def nnrMinCatIndistinguishable : QCategory NNRMin Bool :=
  (nnrMinEquivLawvereMetric Bool).symm
    ⟨fun _ _ ↦ 0, fun _ ↦ rfl, fun _ _ _ ↦ by simp⟩

/-- In `nnrMinCatIndistinguishable`, distinct points `false` and `true` have mutual distance `0`. -/
theorem nnrMinCatIndistinguishable_witness :
    (nnrMinCatIndistinguishable.hom false true).toENNReal = 0 ∧
      (nnrMinCatIndistinguishable.hom true false).toENNReal = 0 ∧ false ≠ true := by
  refine ⟨rfl, rfl, Bool.false_ne_true⟩

/-- Equivalence between `NNRMinMax`-categories on `Obj` and generalized ultrametric spaces on
`Obj` taking values in `[0, ∞]`. -/
def nnrMinMaxEquivUltrametric (Obj : Type*) :
    QCategory NNRMinMax Obj ≃
      {d : Obj → Obj → ENNReal // (∀ c, d c c = 0) ∧ ∀ c c' c'', d c c'' ≤ max (d c' c'') (d c c')}
    where
  toFun C :=
    ⟨fun c c' ↦ (C.hom c c').toENNReal,
     fun c ↦ le_zero_iff.mp ((NNRMinMax.le_iff.mp (C.one_le_hom c)).trans_eq
       NNRMinMax.toENNReal_one),
     fun c c' c'' ↦ by
       have hle := NNRMinMax.le_iff.mp (C.hom_mul_hom_le c c' c'')
       rw [NNRMinMax.toENNReal_mul] at hle
       exact hle⟩
  invFun d :=
    { hom := fun c c' ↦ ⟨d.1 c c'⟩
      one_le_hom := fun c ↦ NNRMinMax.le_iff.mpr (by rw [d.2.1 c, NNRMinMax.toENNReal_one])
      hom_mul_hom_le := fun c c' c'' ↦ NNRMinMax.le_iff.mpr (d.2.2 c c' c'') }
  left_inv C := by ext; rfl
  right_inv d := by ext; rfl

/-- Evaluation of `nnrMinMaxEquivUltrametric`. -/
@[simp, grind =]
theorem nnrMinMaxEquivUltrametric_apply (Obj : Type*) (C : QCategory NNRMinMax Obj)
    (c c' : Obj) :
    (nnrMinMaxEquivUltrametric Obj C).1 c c' = (C.hom c c').toENNReal := by rfl

/-- Hom-objects of `(nnrMinMaxEquivUltrametric Obj).symm d`. -/
@[simp, grind =]
theorem nnrMinMaxEquivUltrametric_symm_hom (Obj : Type*)
    (d : {d : Obj → Obj → ENNReal //
      (∀ c, d c c = 0) ∧ ∀ c c' c'', d c c'' ≤ max (d c' c'') (d c c')})
    (c c' : Obj) :
    ((nnrMinMaxEquivUltrametric Obj).symm d).hom c c' = ⟨d.1 c c'⟩ := by rfl

/-- Canonical `NNRMinMax`-category induced by an ultrametric space (`[MetricSpace Obj]` with
`[IsUltrametricDist Obj]`). -/
def ofUltrametricSpace (Obj : Type*) [MetricSpace Obj] [IsUltrametricDist Obj] :
    QCategory NNRMinMax Obj :=
  (nnrMinMaxEquivUltrametric Obj).symm
    ⟨edist, edist_self, fun c c' c'' ↦ by
      rw [edist_dist, edist_dist, edist_dist, max_comm]
      have hmax : ENNReal.ofReal (dist c c'') ≤ ENNReal.ofReal (max (dist c c') (dist c' c'')) :=
        ENNReal.ofReal_le_ofReal (IsUltrametricDist.dist_triangle_max c c' c'')
      exact hmax.trans (le_max_iff.mpr <| by
        rcases le_total (dist c c') (dist c' c'') with h | h
        · right; rw [max_eq_right h]
        · left; rw [max_eq_left h])⟩

/-- Distance in `ofUltrametricSpace Obj` agrees with `ENNReal.ofReal (dist c c')`. -/
@[simp, grind =]
theorem ofUltrametricSpace_hom_toENNReal (Obj : Type*) [MetricSpace Obj] [IsUltrametricDist Obj]
    (c c' : Obj) :
    ((ofUltrametricSpace Obj).hom c c').toENNReal = ENNReal.ofReal (dist c c') := by
  change (⟨edist c c'⟩ : NNRMinMax).toENNReal = ENNReal.ofReal (dist c c')
  exact edist_dist c c'

end QCategory

end ConcreteExamples

section SemimodulesAndStubbe

namespace QCategory

section OfSemimodule

/-- Construct a `Q`-category from any left complete `Q`-semimodule `M`, with hom-objects
`C(m, m') = CompleteSemimodule.smHom m' m`. -/
def ofSemimodule (Q M : Type*) [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [CompleteLattice M] [MulAction Q M] [IsLeftCompleteSemimodule Q M] :
    QCategory Q M where
  hom m m' := CompleteSemimodule.smHom m' m
  one_le_hom m := CompleteSemimodule.one_le_smHom m
  hom_mul_hom_le m m' m'' := CompleteSemimodule.smHom_mul_le m m' m''

/-- Hom-objects in `QCategory.ofSemimodule Q M` are `CompleteSemimodule.smHom m' m`. -/
@[simp, grind =]
theorem ofSemimodule_hom {Q M : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [CompleteLattice M] [MulAction Q M] [IsLeftCompleteSemimodule Q M] (m m' : M) :
    (ofSemimodule Q M).hom m m' = CompleteSemimodule.smHom m' m := by rfl

end OfSemimodule

section PreorderSkeletalityCompleteness

variable {Q Obj : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]

/-- The induced preorder relation on objects of `C`: `c ≤ c'` iff `1 ≤ C.hom c c'`. -/
def le (C : QCategory Q Obj) (c c' : Obj) : Prop :=
  1 ≤ C.hom c c'

/-- Definitional characterization of `QCategory.le`. -/
@[simp, grind =]
theorem le_iff (C : QCategory Q Obj) (c c' : Obj) :
    C.le c c' ↔ 1 ≤ C.hom c c' := Iff.rfl

/-- The induced `Preorder Obj` on a `Q`-category `C`. -/
@[instance_reducible]
def toPreorder (C : QCategory Q Obj) : Preorder Obj where
  le := C.le
  le_refl c := C.one_le_hom c
  le_trans c c' c'' h1 h2 := by
    have hmul : (1 : Q) ≤ C.hom c' c'' * C.hom c c' :=
      (one_mul (1 : Q)).symm.trans_le (mul_le_mul' h2 h1)
    exact hmul.trans (C.hom_mul_hom_le c c' c'')

/-- Order relation in `C.toPreorder`. -/
theorem toPreorder_le_iff (C : QCategory Q Obj) (c c' : Obj) :
    (@LE.le Obj C.toPreorder.toLE c c') ↔ C.le c c' := by rfl

/-- Two objects `c, c'` in `C` are isomorphic iff `C.le c c'` and `C.le c' c`. -/
def IsIsoObj (C : QCategory Q Obj) (c c' : Obj) : Prop :=
  C.le c c' ∧ C.le c' c

/-- Characterization of `QCategory.IsIsoObj`. -/
@[simp, grind =]
theorem isIsoObj_iff (C : QCategory Q Obj) (c c' : Obj) :
    C.IsIsoObj c c' ↔ C.le c c' ∧ C.le c' c := Iff.rfl

/-- Reflexivity of object isomorphism in `C`. -/
theorem isIsoObj_refl (C : QCategory Q Obj) (c : Obj) : C.IsIsoObj c c :=
  ⟨C.one_le_hom c, C.one_le_hom c⟩

/-- Symmetry of object isomorphism in `C`. -/
theorem isIsoObj_symm (C : QCategory Q Obj) {c c' : Obj} (h : C.IsIsoObj c c') :
    C.IsIsoObj c' c :=
  ⟨h.2, h.1⟩

/-- Transitivity of object isomorphism in `C`. -/
theorem isIsoObj_trans (C : QCategory Q Obj) {c c' c'' : Obj} (h1 : C.IsIsoObj c c')
    (h2 : C.IsIsoObj c' c'') : C.IsIsoObj c c'' :=
  ⟨C.toPreorder.le_trans c c' c'' h1.1 h2.1, C.toPreorder.le_trans c'' c' c h2.2 h1.2⟩

/-- Isomorphic objects have equal hom-objects on the left: `C(c, d) = C(c', d)`. -/
theorem hom_eq_of_isIsoObj_left (C : QCategory Q Obj) {c c' : Obj} (h : C.IsIsoObj c c')
    (d : Obj) :
    C.hom c d = C.hom c' d := by
  apply le_antisymm
  · calc
      C.hom c d = C.hom c d * 1 := (mul_one _).symm
      _ ≤ C.hom c d * C.hom c' c := mul_le_mul_right h.2 (C.hom c d)
      _ ≤ C.hom c' d := C.hom_mul_hom_le c' c d
  · calc
      C.hom c' d = C.hom c' d * 1 := (mul_one _).symm
      _ ≤ C.hom c' d * C.hom c c' := mul_le_mul_right h.1 (C.hom c' d)
      _ ≤ C.hom c d := C.hom_mul_hom_le c c' d

/-- Isomorphic objects have equal hom-objects on the right: `C(d, c) = C(d, c')`. -/
theorem hom_eq_of_isIsoObj_right (C : QCategory Q Obj) {c c' : Obj} (h : C.IsIsoObj c c')
    (d : Obj) :
    C.hom d c = C.hom d c' := by
  apply le_antisymm
  · calc
      C.hom d c = 1 * C.hom d c := (one_mul _).symm
      _ ≤ C.hom c c' * C.hom d c := mul_le_mul_left h.1 (C.hom d c)
      _ ≤ C.hom d c' := C.hom_mul_hom_le d c c'
  · calc
      C.hom d c' = 1 * C.hom d c' := (one_mul _).symm
      _ ≤ C.hom c' c * C.hom d c' := mul_le_mul_left h.2 (C.hom d c')
      _ ≤ C.hom d c := C.hom_mul_hom_le d c' c

/-- A `Q`-category `C` is skeletal if isomorphic objects are equal. -/
def IsSkeletal (C : QCategory Q Obj) : Prop :=
  ∀ c c' : Obj, C.IsIsoObj c c' → c = c'

/-- Characterization of `QCategory.IsSkeletal`. -/
@[simp, grind =]
theorem isSkeletal_iff (C : QCategory Q Obj) :
    C.IsSkeletal ↔ ∀ c c' : Obj, C.IsIsoObj c c' → c = c' := Iff.rfl

/-- Induced `PartialOrder Obj` on a skeletal `Q`-category `C`. -/
@[instance_reducible]
def toPartialOrder (C : QCategory Q Obj) (h : C.IsSkeletal) : PartialOrder Obj where
  __ := C.toPreorder
  le_antisymm c c' h1 h2 := h c c' ⟨h1, h2⟩

/-- Order relation in `C.toPartialOrder h`. -/
theorem toPartialOrder_le_iff (C : QCategory Q Obj) (h : C.IsSkeletal) (c c' : Obj) :
    (@LE.le Obj (C.toPartialOrder h).toLE c c') ↔ C.le c c' := by rfl

/-- `QCategory.ofSemimodule Q M` recovers the original order of `M`. -/
@[grind =]
theorem ofSemimodule_le_iff {M : Type*} [CompleteLattice M] [MulAction Q M]
    [IsLeftCompleteSemimodule Q M] (m m' : M) :
    (ofSemimodule Q M).le m m' ↔ m ≤ m' := by
  rw [le_iff, ofSemimodule_hom, CompleteSemimodule.le_smHom_iff, one_smul]

/-- `QCategory.ofSemimodule Q M` is skeletal. -/
theorem ofSemimodule_isSkeletal {M : Type*} [CompleteLattice M] [MulAction Q M]
    [IsLeftCompleteSemimodule Q M] :
    (ofSemimodule Q M).IsSkeletal := fun m m' ⟨h1, h2⟩ ↦
  le_antisymm ((ofSemimodule_le_iff m m').mp h1) ((ofSemimodule_le_iff m' m).mp h2)

/-- Action adjunction recovery for `QCategory.ofSemimodule Q M`. -/
theorem ofSemimodule_smul_le_iff {M : Type*} [CompleteLattice M] [MulAction Q M]
    [IsLeftCompleteSemimodule Q M] (x : Q) (m n : M) :
    x • m ≤ n ↔ x ≤ (ofSemimodule Q M).hom m n :=
  CompleteSemimodule.le_smHom_iff.symm

/-- Recovery of the left action `x • m` from hom-objects of `QCategory.ofSemimodule Q M`. -/
theorem ofSemimodule_smul_eq_sInf {M : Type*} [CompleteLattice M] [MulAction Q M]
    [IsLeftCompleteSemimodule Q M] (x : Q) (m : M) :
    x • m = sInf {n : M | x ≤ (ofSemimodule Q M).hom m n} :=
  CompleteSemimodule.smul_eq_sInf_smHom x m

/-- `c'` is a copower of `c` by `x` in `C` iff `∀ d, C.hom c' d = x ⇨ₗ C.hom c d`. -/
def IsCopower (C : QCategory Q Obj) (x : Q) (c c' : Obj) : Prop :=
  ∀ d : Obj, C.hom c' d = x ⇨ₗ C.hom c d

/-- Characterization of `QCategory.IsCopower`. -/
@[simp, grind =]
theorem isCopower_iff (C : QCategory Q Obj) (x : Q) (c c' : Obj) :
    C.IsCopower x c c' ↔ ∀ d : Obj, C.hom c' d = x ⇨ₗ C.hom c d := Iff.rfl

/-- `c'` is a power of `c` by `x` in `C` iff `∀ d, C.hom d c' = x ⇨ᵣ C.hom d c`. -/
def IsPower (C : QCategory Q Obj) (x : Q) (c c' : Obj) : Prop :=
  ∀ d : Obj, C.hom d c' = x ⇨ᵣ C.hom d c

/-- Characterization of `QCategory.IsPower`. -/
@[simp, grind =]
theorem isPower_iff (C : QCategory Q Obj) (x : Q) (c c' : Obj) :
    C.IsPower x c c' ↔ ∀ d : Obj, C.hom d c' = x ⇨ᵣ C.hom d c := Iff.rfl

/-- Copowers are unique up to isomorphism in `C`. -/
theorem isCopower_iff_isIsoObj (C : QCategory Q Obj) {x : Q} {c c' c'' : Obj}
    (hc' : C.IsCopower x c c') :
    C.IsCopower x c c'' ↔ C.IsIsoObj c' c'' := by
  constructor
  · intro hc''
    refine ⟨?_, ?_⟩
    · rw [le_iff, hc' c'', ← hc'' c'']
      exact C.one_le_hom c''
    · rw [le_iff, hc'' c', ← hc' c']
      exact C.one_le_hom c'
  · intro hiso d
    rw [C.hom_eq_of_isIsoObj_left hiso.symm d]
    exact hc' d

/-- Powers are unique up to isomorphism in `C`. -/
theorem isPower_iff_isIsoObj (C : QCategory Q Obj) {x : Q} {c c' c'' : Obj}
    (hc' : C.IsPower x c c') :
    C.IsPower x c c'' ↔ C.IsIsoObj c' c'' := by
  constructor
  · intro hc''
    refine ⟨?_, ?_⟩
    · rw [le_iff, hc'' c', ← hc' c']
      exact C.one_le_hom c'
    · rw [le_iff, hc' c'', ← hc'' c'']
      exact C.one_le_hom c''
  · intro hiso d
    rw [C.hom_eq_of_isIsoObj_right hiso.symm d]
    exact hc' d

/-- In a skeletal `Q`-category, copowers are strictly unique. -/
theorem IsSkeletal.isCopower_unique {C : QCategory Q Obj} (hSkel : C.IsSkeletal)
    {x : Q} {c c' c'' : Obj} (h1 : C.IsCopower x c c') (h2 : C.IsCopower x c c'') :
    c' = c'' :=
  hSkel c' c'' ((C.isCopower_iff_isIsoObj h1).mp h2)

/-- In a skeletal `Q`-category, powers are strictly unique. -/
theorem IsSkeletal.isPower_unique {C : QCategory Q Obj} (hSkel : C.IsSkeletal)
    {x : Q} {c c' c'' : Obj} (h1 : C.IsPower x c c') (h2 : C.IsPower x c c'') :
    c' = c'' :=
  hSkel c' c'' ((C.isPower_iff_isIsoObj h1).mp h2)

/-- `C` is copowered if every `(x, c)` admits a copower in `C`. -/
def IsCopowered (C : QCategory Q Obj) : Prop :=
  ∀ (x : Q) (c : Obj), ∃ c' : Obj, C.IsCopower x c c'

/-- Characterization of `QCategory.IsCopowered`. -/
@[simp, grind =]
theorem isCopowered_iff (C : QCategory Q Obj) :
    C.IsCopowered ↔ ∀ (x : Q) (c : Obj), ∃ c' : Obj, C.IsCopower x c c' := Iff.rfl

/-- `C` is powered if every `(x, c)` admits a power in `C`. -/
def IsPowered (C : QCategory Q Obj) : Prop :=
  ∀ (x : Q) (c : Obj), ∃ c' : Obj, C.IsPower x c c'

/-- Characterization of `QCategory.IsPowered`. -/
@[simp, grind =]
theorem isPowered_iff (C : QCategory Q Obj) :
    C.IsPowered ↔ ∀ (x : Q) (c : Obj), ∃ c' : Obj, C.IsPower x c c' := Iff.rfl

/-- `C` is order-complete if the preordered set `(Obj, C.toPreorder)` admits suprema of
arbitrary subsets. -/
def IsOrderComplete (C : QCategory Q Obj) : Prop :=
  ∀ S : Set Obj, ∃ s : Obj, @IsLUB Obj C.toPreorder.toLE S s

/-- Characterization of `QCategory.IsOrderComplete`. -/
@[simp, grind =]
theorem isOrderComplete_iff (C : QCategory Q Obj) :
    C.IsOrderComplete ↔ ∀ S : Set Obj, ∃ s : Obj, @IsLUB Obj C.toPreorder.toLE S s := Iff.rfl

/-- `C` is complete if it is powered, copowered, and order-complete. -/
def IsComplete (C : QCategory Q Obj) : Prop :=
  C.IsPowered ∧ C.IsCopowered ∧ C.IsOrderComplete

/-- Characterization of `QCategory.IsComplete`. -/
@[simp, grind =]
theorem isComplete_iff (C : QCategory Q Obj) :
    C.IsComplete ↔ C.IsPowered ∧ C.IsCopowered ∧ C.IsOrderComplete := Iff.rfl

/-- `QCategory.ofSemimodule Q M` is complete (powered, copowered, and order-complete). -/
theorem ofSemimodule_isComplete {M : Type*} [CompleteLattice M] [MulAction Q M]
    [IsLeftCompleteSemimodule Q M] :
    (ofSemimodule Q M).IsComplete := by
  refine ⟨fun x m ↦ ⟨CompleteSemimodule.smPower x m, fun d ↦ ?_⟩,
      fun x m ↦ ⟨x • m, fun d ↦ ?_⟩, fun S ↦ ⟨sSup S, ?_⟩⟩
  · apply eq_of_forall_le_iff
    intro y
    simp only [ofSemimodule_hom]
    rw [CompleteSemimodule.le_smHom_iff, CompleteSemimodule.le_smPower_iff, ← mul_smul,
      ← CompleteSemimodule.le_smHom_iff, Quantale.le_rightMulResiduation_iff]
  · apply eq_of_forall_le_iff
    intro y
    simp only [ofSemimodule_hom]
    rw [CompleteSemimodule.le_smHom_iff, ← mul_smul, ← CompleteSemimodule.le_smHom_iff,
      Quantale.le_leftMulResiduation_iff]
  · refine ⟨fun m hm ↦ ?_, fun u hu ↦ ?_⟩
    · rw [toPreorder_le_iff, ofSemimodule_le_iff]
      exact le_sSup hm
    · rw [toPreorder_le_iff, ofSemimodule_le_iff]
      exact sSup_le fun m hm ↦ (ofSemimodule_le_iff m u).mp (hu hm)

end PreorderSkeletalityCompleteness

end QCategory

section StubbeCorrespondence

private theorem completeLattice_ext {M : Type*} {A B : CompleteLattice M}
    (H : ∀ x y : M, (@LE.le M A.toLE x y) ↔ (@LE.le M B.toLE x y)) : A = B := by
  have hL : A.toLattice = B.toLattice := Lattice.ext H
  have hSup_eq : ∀ S : Set M, @sSup M A.toSupSet S = @sSup M B.toSupSet S := fun S ↦ by
    have hA := A.isLUB_sSup S
    have hB := B.isLUB_sSup S
    have hBA : @IsLUB M A.toLE S (@sSup M B.toSupSet S) := by
      refine ⟨fun x hx ↦ (H _ _).mpr (hB.1 hx), fun u hu ↦ ?_⟩
      exact (H _ _).mpr (hB.2 fun x hx ↦ (H _ _).mp (hu hx))
    exact @IsLUB.unique M A.toPartialOrder S _ _ hA hBA
  have hInf_eq : ∀ S : Set M, @sInf M A.toInfSet S = @sInf M B.toInfSet S := fun S ↦ by
    have hA := A.isGLB_sInf S
    have hB := B.isGLB_sInf S
    have hBA : @IsGLB M A.toLE S (@sInf M B.toInfSet S) := by
      refine ⟨fun x hx ↦ (H _ _).mpr (hB.1 hx), fun u hu ↦ ?_⟩
      exact (H _ _).mpr (hB.2 fun x hx ↦ (H _ _).mp (hu hx))
    exact @IsGLB.unique M A.toPartialOrder S _ _ hA hBA
  have hTop_eq : @Top.top M A.toTop = @Top.top M B.toTop :=
    @le_antisymm M A.toPartialOrder _ _
      ((H _ _).mpr (@le_top M B.toLE B.toOrderTop _))
      (@le_top M A.toLE A.toOrderTop _)
  have hBot_eq : @Bot.bot M A.toBot = @Bot.bot M B.toBot :=
    @le_antisymm M A.toPartialOrder _ _
      (@bot_le M A.toLE A.toOrderBot _)
      ((H _ _).mpr (@bot_le M B.toLE B.toOrderBot _))
  have sup_ext : ∀ {s₁ s₂ : SupSet M},
      (∀ S, @sSup M s₁ S = @sSup M s₂ S) → s₁ = s₂ := by
    rintro ⟨_⟩ ⟨_⟩ h; congr 1; exact funext h
  have inf_ext : ∀ {i₁ i₂ : InfSet M},
      (∀ S, @sInf M i₁ S = @sInf M i₂ S) → i₁ = i₂ := by
    rintro ⟨_⟩ ⟨_⟩ h; congr 1; exact funext h
  have bdd_ext : ∀ {L : LE M} {b₁ b₂ : @BoundedOrder M L},
      (@Top.top M b₁.toTop = @Top.top M b₂.toTop) →
      (@Bot.bot M b₁.toBot = @Bot.bot M b₂.toBot) → b₁ = b₂ := by
    intro L b₁ b₂ hT hB
    have top_ext : ∀ {t₁ t₂ : @OrderTop M L},
        (@Top.top M t₁.toTop = @Top.top M t₂.toTop) → t₁ = t₂ := by
      intro t₁ t₂ ht
      cases t₁; cases t₂
      rename_i t₁' _ t₂' _
      cases t₁'; cases t₂'
      change _ = _ at ht
      cases ht; rfl
    have bot_ext : ∀ {t₁ t₂ : @OrderBot M L},
        (@Bot.bot M t₁.toBot = @Bot.bot M t₂.toBot) → t₁ = t₂ := by
      intro t₁ t₂ hb
      cases t₁; cases t₂
      rename_i t₁' _ t₂' _
      cases t₁'; cases t₂'
      change _ = _ at hb
      cases hb; rfl
    have hT' := top_ext hT
    have hB' := bot_ext hB
    cases b₁; cases b₂
    dsimp only at hT' hB'
    cases hT'; cases hB'; rfl
  cases A; cases B
  dsimp only at hL hSup_eq hInf_eq hTop_eq hBot_eq
  cases hL
  congr 1
  · exact sup_ext hSup_eq
  · exact inf_ext hInf_eq
  · exact bdd_ext hTop_eq hBot_eq

/-- Bundled left complete `Q`-semimodule structure on a fixed carrier `M`. -/
structure LeftCompleteSemimoduleStruct (Q M : Type*) [Monoid Q] [CompleteLattice Q]
    [IsQuantale Q] where
  /-- Complete lattice structure on `M`. -/
  toCompleteLattice : CompleteLattice M
  /-- Left monoid action of `Q` on `M`. -/
  toMulAction : MulAction Q M
  /-- Left complete semimodule axiom (preserving arbitrary suprema in both arguments). -/
  toIsLeftCompleteSemimodule :
    @IsLeftCompleteSemimodule Q M _ _ _ toCompleteLattice toMulAction

/-- Extensionality for `LeftCompleteSemimoduleStruct Q M` via `≤` and scalar multiplication `•`. -/
@[ext]
theorem LeftCompleteSemimoduleStruct.ext {Q M : Type*} [Monoid Q] [CompleteLattice Q]
    [IsQuantale Q] {S₁ S₂ : LeftCompleteSemimoduleStruct Q M}
    (hle : ∀ x y : M, (@LE.le M S₁.toCompleteLattice.toLE x y) ↔
      (@LE.le M S₂.toCompleteLattice.toLE x y))
    (hsmul : ∀ (q : Q) (m : M),
      (@HSMul.hSMul Q M M (@instHSMul Q M S₁.toMulAction.toSMul) q m) =
      (@HSMul.hSMul Q M M (@instHSMul Q M S₂.toMulAction.toSMul) q m)) :
    S₁ = S₂ := by
  have smul_ext : ∀ {s₁ s₂ : SMul Q M},
      (∀ q m, (@HSMul.hSMul Q M M (@instHSMul Q M s₁) q m) =
        (@HSMul.hSMul Q M M (@instHSMul Q M s₂) q m)) → s₁ = s₂ := by
    rintro ⟨f₁⟩ ⟨f₂⟩ h
    have hf : f₁ = f₂ := funext fun q ↦ funext fun m ↦ h q m
    cases hf; rfl
  have sga_ext : ∀ {s₁ s₂ : SemigroupAction Q M},
      (∀ q m, (@HSMul.hSMul Q M M (@instHSMul Q M s₁.toSMul) q m) =
        (@HSMul.hSMul Q M M (@instHSMul Q M s₂.toSMul) q m)) → s₁ = s₂ := by
    intro s₁ s₂ h
    have hs := smul_ext h
    cases s₁; cases s₂
    dsimp only at hs
    cases hs; rfl
  have ma_ext : ∀ {A B : MulAction Q M},
      (∀ (q : Q) (m : M),
        (@HSMul.hSMul Q M M (@instHSMul Q M A.toSMul) q m) =
        (@HSMul.hSMul Q M M (@instHSMul Q M B.toSMul) q m)) → A = B := by
    intro A B h
    have hs := sga_ext h
    cases A; cases B
    dsimp only at hs
    cases hs; rfl
  obtain ⟨CL₁, MA₁, LCS₁⟩ := S₁
  obtain ⟨CL₂, MA₂, LCS₂⟩ := S₂
  have hCL : CL₁ = CL₂ := completeLattice_ext hle
  have hMA : MA₁ = MA₂ := ma_ext hsmul
  cases hCL; cases hMA; rfl

private def semimoduleStructOfSkeletalCompleteQCategory {Q M : Type*} [Monoid Q]
    [CompleteLattice Q] [IsQuantale Q]
    (C : QCategory Q M) (hSkel : C.IsSkeletal) (hComp : C.IsComplete) :
    LeftCompleteSemimoduleStruct Q M :=
  let instPO : PartialOrder M := C.toPartialOrder hSkel
  let instSup : SupSet M := ⟨fun S ↦ (hComp.2.2 S).choose⟩
  let instCL : CompleteLattice M :=
    @completeLatticeOfSup M instPO instSup fun S ↦ (hComp.2.2 S).choose_spec
  let smul : Q → M → M := fun x c ↦ (hComp.2.1 x c).choose
  let hcop : ∀ (x : Q) (c : M), C.IsCopower x c (smul x c) :=
    fun x c ↦ (hComp.2.1 x c).choose_spec
  let instMA : MulAction Q M :=
    { smul := smul
      one_smul := fun c ↦ by
        refine hSkel.isCopower_unique (hcop 1 c) fun d ↦ ?_
        rw [Quantale.one_leftMulResiduation]
      mul_smul := fun x y c ↦ by
        refine hSkel.isCopower_unique (hcop (x * y) c) fun d ↦ ?_
        change C.hom (smul x (smul y c)) d = (x * y) ⇨ₗ C.hom c d
        rw [(hcop x (smul y c) d), (hcop y c d), Quantale.leftMulResiduation_leftMulResiduation] }
  let gcLeft : ∀ c : M,
      @GaloisConnection Q M _ instCL.toPreorder (fun x ↦ @SMul.smul Q M instMA.toSMul x c)
        (fun d ↦ C.hom c d) := fun c x d ↦ by
    change C.le (smul x c) d ↔ x ≤ C.hom c d
    rw [QCategory.le_iff, hcop x c d, Quantale.le_leftMulResiduation_iff, one_mul]
  let pow : Q → M → M := fun x d ↦ (hComp.1 x d).choose
  let hpow : ∀ (x : Q) (d : M), C.IsPower x d (pow x d) :=
    fun x d ↦ (hComp.1 x d).choose_spec
  let gcRight : ∀ x : Q,
      @GaloisConnection M M instCL.toPreorder instCL.toPreorder
        (fun c ↦ @SMul.smul Q M instMA.toSMul x c) (fun d ↦ pow x d) := fun x c d ↦ by
    change C.le (smul x c) d ↔ C.le c (pow x d)
    rw [QCategory.le_iff, hcop x c d, Quantale.le_leftMulResiduation_iff, one_mul,
      QCategory.le_iff, hpow x d c, Quantale.le_rightMulResiduation_iff, mul_one]
  let instLCS : @IsLeftCompleteSemimodule Q M _ _ _ instCL instMA :=
    @IsLeftCompleteSemimodule.mk Q M _ _ _ instCL instMA
      (fun S c ↦ @GaloisConnection.l_sSup Q M _ instCL _ _ (gcLeft c) S)
      (fun x T ↦ @GaloisConnection.l_sSup M M instCL instCL _ _ (gcRight x) T)
  ⟨instCL, instMA, instLCS⟩

/-- Stubbe's one-to-one correspondence between left complete `Q`-semimodule structures on `M`
and skeletal and complete `Q`-categories on `M`. -/
def stubbeSemimoduleEquivSkeletalCompleteQCategory (Q M : Type*) [Monoid Q] [CompleteLattice Q]
    [IsQuantale Q] :
    LeftCompleteSemimoduleStruct Q M ≃ {C : QCategory Q M // C.IsSkeletal ∧ C.IsComplete} where
  toFun S :=
    ⟨@QCategory.ofSemimodule Q M _ _ _ S.toCompleteLattice S.toMulAction
      S.toIsLeftCompleteSemimodule,
     @QCategory.ofSemimodule_isSkeletal Q _ _ _ M S.toCompleteLattice S.toMulAction
      S.toIsLeftCompleteSemimodule,
     @QCategory.ofSemimodule_isComplete Q _ _ _ M S.toCompleteLattice S.toMulAction
      S.toIsLeftCompleteSemimodule⟩
  invFun C := semimoduleStructOfSkeletalCompleteQCategory C.1 C.2.1 C.2.2
  left_inv S := by
    let _ := S.toCompleteLattice
    let _ := S.toMulAction
    let _ := S.toIsLeftCompleteSemimodule
    let C := QCategory.ofSemimodule Q M
    let hSkel : C.IsSkeletal := QCategory.ofSemimodule_isSkeletal
    let hComp : C.IsComplete := QCategory.ofSemimodule_isComplete
    let S' := semimoduleStructOfSkeletalCompleteQCategory C hSkel hComp
    refine LeftCompleteSemimoduleStruct.ext ?_ ?_
    · intro x y
      change C.le x y ↔ x ≤ y
      exact QCategory.ofSemimodule_le_iff x y
    · intro q m
      have hcop1 : C.IsCopower q m
          (@HSMul.hSMul Q M M (@instHSMul Q M S'.toMulAction.toSMul) q m) :=
        (hComp.2.1 q m).choose_spec
      have hcop2 : C.IsCopower q m (q • m) := fun d ↦ by
        apply eq_of_forall_le_iff
        intro y
        change y ≤ (QCategory.ofSemimodule Q M).hom (q • m) d ↔
          y ≤ q ⇨ₗ (QCategory.ofSemimodule Q M).hom m d
        simp only [QCategory.ofSemimodule_hom]
        rw [CompleteSemimodule.le_smHom_iff, ← mul_smul, ← CompleteSemimodule.le_smHom_iff,
          Quantale.le_leftMulResiduation_iff]
      exact hSkel.isCopower_unique hcop1 hcop2
  right_inv C := by
    rcases C with ⟨C, hSkel, hComp⟩
    let S := semimoduleStructOfSkeletalCompleteQCategory C hSkel hComp
    apply Subtype.ext
    ext c d
    apply eq_of_forall_le_iff
    intro x
    change x ≤ @CompleteSemimodule.smHom Q M _ S.toCompleteLattice.toLE S.toMulAction.toSMul d c ↔
      x ≤ C.hom c d
    rw [@CompleteSemimodule.le_smHom_iff Q M _ _ _ S.toCompleteLattice S.toMulAction
      S.toIsLeftCompleteSemimodule]
    change C.le (hComp.2.1 x c).choose d ↔ x ≤ C.hom c d
    rw [QCategory.le_iff, (hComp.2.1 x c).choose_spec d, Quantale.le_leftMulResiduation_iff,
      one_mul]

/-- Evaluation of `stubbeSemimoduleEquivSkeletalCompleteQCategory`. -/
@[simp]
theorem stubbeSemimoduleEquivSkeletalCompleteQCategory_apply (Q M : Type*) [Monoid Q]
    [CompleteLattice Q] [IsQuantale Q] (S : LeftCompleteSemimoduleStruct Q M) :
    (stubbeSemimoduleEquivSkeletalCompleteQCategory Q M S).1 =
      @QCategory.ofSemimodule Q M _ _ _ S.toCompleteLattice S.toMulAction
        S.toIsLeftCompleteSemimodule := by rfl

/-- The order of `(stubbeSemimoduleEquivSkeletalCompleteQCategory Q M).symm ⟨C, h⟩` coincides with
`C.le`. -/
theorem stubbeSemimoduleEquivSkeletalCompleteQCategory_symm_le_iff (Q M : Type*) [Monoid Q]
    [CompleteLattice Q] [IsQuantale Q] (C : QCategory Q M) (h : C.IsSkeletal ∧ C.IsComplete)
    (c c' : M) :
    (@LE.le M
      ((stubbeSemimoduleEquivSkeletalCompleteQCategory Q M).symm ⟨C, h⟩).toCompleteLattice.toLE
      c c') ↔ C.le c c' := by rfl

/-- Hom-objects of `C` agree with `smHom` in the transferred semimodule structure
`(stubbeSemimoduleEquivSkeletalCompleteQCategory Q M).symm ⟨C, h⟩`. -/
theorem stubbeSemimoduleEquivSkeletalCompleteQCategory_symm_smHom (Q M : Type*) [Monoid Q]
    [CompleteLattice Q] [IsQuantale Q] (C : QCategory Q M) (h : C.IsSkeletal ∧ C.IsComplete)
    (c d : M) :
    let S := (stubbeSemimoduleEquivSkeletalCompleteQCategory Q M).symm ⟨C, h⟩
    @CompleteSemimodule.smHom Q M _ S.toCompleteLattice.toLE S.toMulAction.toSMul d c =
      C.hom c d := by
  intro S
  let _ := S.toCompleteLattice
  let _ := S.toMulAction
  let _ := S.toIsLeftCompleteSemimodule
  have hinv :
      ((stubbeSemimoduleEquivSkeletalCompleteQCategory Q M)
        ((stubbeSemimoduleEquivSkeletalCompleteQCategory Q M).symm ⟨C, h⟩)).1.hom c d =
        C.hom c d :=
    congrArg (fun x ↦ x.1.hom c d)
      ((stubbeSemimoduleEquivSkeletalCompleteQCategory Q M).apply_symm_apply ⟨C, h⟩)
  rw [stubbeSemimoduleEquivSkeletalCompleteQCategory_apply, QCategory.ofSemimodule_hom] at hinv
  exact hinv

end StubbeCorrespondence

end SemimodulesAndStubbe

end Papers.arxiv_1909_07620
