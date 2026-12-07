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
public import Papers.arxiv_1909_07620.IsbellHull
public import Papers.arxiv_1909_07620.LocaleAndRelationQuantales
public import Papers.arxiv_1909_07620.Matrices
public import Papers.arxiv_1909_07620.QCategories
public import Papers.arxiv_1909_07620.QuantaleExamples
public import Papers.arxiv_1909_07620.Semimodules

import PaperLib.Algebra.Order.InvolutiveQuantale
import Mathlib.Order.CompleteLattice.Basic

/-!
# MacNeille Completion of a `Q`-Category and Enriched Yoneda Realization

This module develops the MacNeille completion `C.isbellCompletion` (`\mathrm{Isb}(C)`) of a
`Q`-category `C`, its skeletality and completeness, the repaired row and column hom formulas,
counterexamples showing why the swapped residuation formulas in the source text are inequivalent in
general and order-reversing even over `TruthVal`, the `ℓ_∞` metric on the directed tight span of a
generalized metric space, the enriched Yoneda embedding `C.yonedaObj`, Shen–Garner's canonical
isomorphism `Isb(C) ≅ C` for skeletal complete `Q`-categories, and the realization of every
skeletal complete `Q`-category and left complete `Q`-semimodule as an Isbell hull, proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_1909_07620.QCategory.isbellCompletion`, `isbellCompletion_isSkeletal`,
  `isbellCompletion_isComplete`, `isbellCompletion_hom_eq_row`, `isbellCompletion_hom_eq_col`:
  MacNeille completion of a `Q`-category and its repaired row/column hom formulas.
- `Papers.arxiv_1909_07620.macNeillePrintedRowFormula`, `macNeillePrintedColFormula`,
  `macNeillePrintedRowFormula_ne_hom_truthVal`,
  `macNeillePrintedRowFormula_ne_printedColFormula_binRel`: counterexamples to the swapped
  residuation displays in the source definition of `\mathrm{Isb}(C)`.
- `Papers.arxiv_1909_07620.QCategory.isbellCompletion_nnrMin_hom_toENNReal_eq_row`,
  `isbellCompletion_nnrMin_hom_toENNReal_eq_col`: recovery of the `ℓ_∞`-type generalized metric
  on the directed tight span.
- `Papers.arxiv_1909_07620.QCategory.yonedaObj`, `isbellCompletion_hom_yonedaObj`,
  `QCategoryIso`, `QCategory.yonedaIso`, `QCategory.realizationIsoIsbellHull`,
  `semimoduleEquivIsbellHull`: enriched Yoneda embedding, canonical isomorphism `Isb(C) ≅ C`, and
  the Isbell-hull realization theorems.

## Source correspondence

Formalizes the directed tight-span metric discussion in Section 4 (`ex:d_tight_span`, lines
1019–1022 of `0paper.tex`) and the MacNeille completion and realization results in Section 6
(`sec:Q-cat`, lines 1274–1297 of `0paper.tex`, citing Garner Definition 7.2 / Proposition 7.6 and
Shen Definition 5.5.2 / Proposition 5.5.5) of Soichiro Fujii, *Enriched categories and tropical
mathematics*, `arXiv:1909.07620v2`.

## Formalization Notes

In the explicit definition of `\mathrm{Isb}(C)` (lines 1284 and 1288 of `0paper.tex`), the row
formula prints `X'_{*, c} ↘ X_{*, c}` and the column formula prints `Y'_{c, *} ↙ Y_{c, *}` with
`\mto` and `\mot` swapped relative to `IsbellHull.smHom_eq_row` and `IsbellHull.smHom_eq_col`.
Even over the commutative quantale `TruthVal`, the literal row formula yields the reversed order
(see `macNeillePrintedRowFormula_ne_hom_truthVal`), and over the noncommutative quantale
`BinRel Bool`, the two literal formulas disagree (see
`macNeillePrintedRowFormula_ne_printedColFormula_binRel`); see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_1909_07620

open scoped Quantale

section MacNeilleCompletion

namespace QCategory

variable {Q Obj : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]

/-- The MacNeille completion `Isb(C)` of a `Q`-category `C`, obtained from the left complete
`Q`-semimodule structure on `IsbellHull C.toQMat`. -/
def isbellCompletion (C : QCategory Q Obj) : QCategory Q (IsbellHull C.toQMat) :=
  QCategory.ofSemimodule Q (IsbellHull C.toQMat)

/-- The MacNeille completion `C.isbellCompletion` is skeletal. -/
theorem isbellCompletion_isSkeletal (C : QCategory Q Obj) :
    C.isbellCompletion.IsSkeletal :=
  QCategory.ofSemimodule_isSkeletal

/-- The MacNeille completion `C.isbellCompletion` is complete. -/
theorem isbellCompletion_isComplete (C : QCategory Q Obj) :
    C.isbellCompletion.IsComplete :=
  QCategory.ofSemimodule_isComplete

/-- Explicit row formula for hom-objects in `C.isbellCompletion`:
`Isb(C)(p, p') = ⨅ c, p.row_{*, c} ⇨ₗ p'.row_{*, c}`. -/
theorem isbellCompletion_hom_eq_row (C : QCategory Q Obj) (p p' : IsbellHull C.toQMat) :
    C.isbellCompletion.hom p p' = ⨅ c : Obj, p.row.entry () c ⇨ₗ p'.row.entry () c := by
  change (QCategory.ofSemimodule Q (IsbellHull C.toQMat)).hom p p' = _
  rw [QCategory.ofSemimodule_hom, IsbellHull.smHom_eq_row]

/-- Explicit column formula for hom-objects in `C.isbellCompletion`:
`Isb(C)(p, p') = ⨅ c, p'.col_{c, *} ⇨ᵣ p.col_{c, *}`. -/
theorem isbellCompletion_hom_eq_col (C : QCategory Q Obj) (p p' : IsbellHull C.toQMat) :
    C.isbellCompletion.hom p p' = ⨅ c : Obj, p'.col.entry c () ⇨ᵣ p.col.entry c () := by
  change (QCategory.ofSemimodule Q (IsbellHull C.toQMat)).hom p p' = _
  rw [QCategory.ofSemimodule_hom, IsbellHull.smHom_eq_col]

end QCategory

end MacNeilleCompletion

section SourceFormulaCounterexamples

/-- The literal printed row-vector residuation formula `⨅ c, p'.row_{*, c} ⇨ᵣ p.row_{*, c}`. -/
def macNeillePrintedRowFormula {Q Obj : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    (C : QCategory Q Obj) (p p' : IsbellHull C.toQMat) : Q :=
  ⨅ c : Obj, p'.row.entry () c ⇨ᵣ p.row.entry () c

/-- The literal printed column-vector residuation formula
`⨅ c, p.col_{c, *} ⇨ₗ p'.col_{c, *}`. -/
def macNeillePrintedColFormula {Q Obj : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    (C : QCategory Q Obj) (p p' : IsbellHull C.toQMat) : Q :=
  ⨅ c : Obj, p.col.entry c () ⇨ₗ p'.col.entry c ()

/-- Over the standard two-element order `TruthVal`-category on `Bool`, there exist `p₀ < p₁` in
`IsbellHull C.toQMat` with `C.isbellCompletion.hom p₀ p₁ = 1` whereas the literal printed row
formula evaluates to `⊥ ≠ 1`. -/
theorem macNeillePrintedRowFormula_ne_hom_truthVal :
    let P : Preorder Bool := inferInstance
    let C : QCategory TruthVal Bool := (QCategory.truthValEquivPreorder Bool).symm P
    ∃ p₀ p₁ : IsbellHull C.toQMat,
      p₀ < p₁ ∧
      C.isbellCompletion.hom p₀ p₁ = 1 ∧
      macNeillePrintedRowFormula C p₀ p₁ ≠ C.isbellCompletion.hom p₀ p₁ := by
  let P : Preorder Bool := inferInstance
  let C : QCategory TruthVal Bool := (QCategory.truthValEquivPreorder Bool).symm P
  let X₀ : QMat TruthVal Bool Unit := ⟨fun _ b ↦ if b = false then 1 else ⊥⟩
  let Y₀ : QMat TruthVal Unit Bool := ⟨fun _ _ ↦ 1⟩
  have hY₀ : C.toQMat.rightExt X₀ = Y₀ := by
    refine QMat.ext <| funext fun b ↦ funext fun ⟨⟩ ↦ ?_
    rw [QMat.entry_rightExt]
    exact le_antisymm le_top (le_iInf fun a ↦ by
      change (1 : TruthVal) ≤ X₀.entry () a ⇨ₗ C.toQMat.entry b a
      cases b <;> cases a
      · rw [QCategory.entry_toQMat, QCategory.truthValEquivPreorder_symm_hom,
          (TruthVal.ofProp_eq_one_iff _).mpr (Bool.le_refl false)]
        simp [X₀]
      · simp [X₀]
      · rw [QCategory.entry_toQMat, QCategory.truthValEquivPreorder_symm_hom,
          (TruthVal.ofProp_eq_one_iff _).mpr (Bool.false_le true)]
        simp [X₀]
      · simp [X₀])
  have hX₀ : Y₀.rightLift C.toQMat = X₀ := by
    refine QMat.ext <| funext fun ⟨⟩ ↦ funext fun b ↦ ?_
    rw [QMat.entry_rightLift]
    cases b
    · apply le_antisymm le_top (le_iInf fun a ↦ ?_)
      have hle : TruthVal.ofProp (false ≤ a) = 1 :=
        (TruthVal.ofProp_eq_one_iff _).mpr (Bool.false_le a)
      change (1 : TruthVal) ≤ (1 : TruthVal) ⇨ᵣ C.toQMat.entry a false
      rw [QCategory.entry_toQMat, QCategory.truthValEquivPreorder_symm_hom]
      change (1 : TruthVal) ≤ (1 : TruthVal) ⇨ᵣ TruthVal.ofProp (false ≤ a)
      rw [hle, Quantale.one_rightMulResiduation]
    · apply le_antisymm _ bot_le
      refine (iInf_le _ false).trans ?_
      change (1 : TruthVal) ⇨ᵣ C.toQMat.entry false true ≤ ⊥
      rw [QCategory.entry_toQMat, QCategory.truthValEquivPreorder_symm_hom]
      have hfalse : TruthVal.ofProp (@LE.le Bool P.toLE true false) = ⊥ := by
        cases hc : TruthVal.ofProp (@LE.le Bool P.toLE true false) with
        | mk b =>
          cases b
          · rfl
          · exact absurd ((TruthVal.ofProp_eq_one_iff _).mp hc) (by decide)
      rw [hfalse, Quantale.one_rightMulResiduation]
  let p₀ : IsbellHull C.toQMat := ⟨X₀, Y₀, hY₀, hX₀⟩
  let X₁ : QMat TruthVal Bool Unit := ⟨fun _ _ ↦ 1⟩
  let Y₁ : QMat TruthVal Unit Bool := ⟨fun b _ ↦ if b = true then 1 else ⊥⟩
  have hY₁ : C.toQMat.rightExt X₁ = Y₁ := by
    refine QMat.ext <| funext fun b ↦ funext fun ⟨⟩ ↦ ?_
    rw [QMat.entry_rightExt]
    cases b
    · apply le_antisymm _ bot_le
      refine (iInf_le _ true).trans ?_
      change (1 : TruthVal) ⇨ₗ C.toQMat.entry false true ≤ ⊥
      rw [QCategory.entry_toQMat, QCategory.truthValEquivPreorder_symm_hom]
      have hfalse : TruthVal.ofProp (@LE.le Bool P.toLE true false) = ⊥ := by
        cases hc : TruthVal.ofProp (@LE.le Bool P.toLE true false) with
        | mk b =>
          cases b
          · rfl
          · exact absurd ((TruthVal.ofProp_eq_one_iff _).mp hc) (by decide)
      rw [hfalse, Quantale.one_leftMulResiduation]
    · apply le_antisymm le_top (le_iInf fun a ↦ ?_)
      have htrue : TruthVal.ofProp (@LE.le Bool P.toLE a true) = 1 :=
        (TruthVal.ofProp_eq_one_iff _).mpr (Bool.le_true a)
      change (1 : TruthVal) ≤ (1 : TruthVal) ⇨ₗ C.toQMat.entry true a
      rw [QCategory.entry_toQMat, QCategory.truthValEquivPreorder_symm_hom, htrue,
        Quantale.one_leftMulResiduation]
  have hX₁ : Y₁.rightLift C.toQMat = X₁ := by
    refine QMat.ext <| funext fun ⟨⟩ ↦ funext fun b ↦ ?_
    rw [QMat.entry_rightLift]
    apply le_antisymm le_top (le_iInf fun a ↦ ?_)
    cases a
    · change (1 : TruthVal) ≤ (⊥ : TruthVal) ⇨ᵣ C.toQMat.entry false b
      simp
    · have htrue : TruthVal.ofProp (@LE.le Bool P.toLE b true) = 1 :=
        (TruthVal.ofProp_eq_one_iff _).mpr (Bool.le_true b)
      change (1 : TruthVal) ≤ (1 : TruthVal) ⇨ᵣ C.toQMat.entry true b
      rw [QCategory.entry_toQMat, QCategory.truthValEquivPreorder_symm_hom, htrue,
        Quantale.one_rightMulResiduation]
  let p₁ : IsbellHull C.toQMat := ⟨X₁, Y₁, hY₁, hX₁⟩
  refine ⟨p₀, p₁, ?_, ?_, ?_⟩
  · rw [lt_iff_le_not_ge, IsbellHull.le_iff_row, IsbellHull.le_iff_row]
    refine ⟨?_, ?_⟩
    · intro ⟨⟩ b
      change (if b = false then (1 : TruthVal) else ⊥) ≤ 1
      split_ifs <;> exact le_top
    · intro h
      have h1 := QMat.le_iff.mp h () true
      change (1 : TruthVal) ≤ (⊥ : TruthVal) at h1
      exact absurd h1 (by decide)
  · rw [QCategory.isbellCompletion_hom_eq_row]
    apply le_antisymm le_top (le_iInf fun c ↦ ?_)
    cases c
    · change (1 : TruthVal) ≤ (1 : TruthVal) ⇨ₗ 1
      simp
    · change (1 : TruthVal) ≤ (⊥ : TruthVal) ⇨ₗ 1
      simp
  · have hrow : macNeillePrintedRowFormula C p₀ p₁ = ⊥ := by
      rw [macNeillePrintedRowFormula]
      apply le_antisymm _ bot_le
      refine (iInf_le _ true).trans ?_
      change (1 : TruthVal) ⇨ᵣ (⊥ : TruthVal) ≤ ⊥
      rw [Quantale.one_rightMulResiduation]
    have hhom : C.isbellCompletion.hom p₀ p₁ = 1 := by
      rw [QCategory.isbellCompletion_hom_eq_row]
      apply le_antisymm le_top (le_iInf fun c ↦ ?_)
      cases c
      · change (1 : TruthVal) ≤ (1 : TruthVal) ⇨ₗ 1
        simp
      · change (1 : TruthVal) ≤ (⊥ : TruthVal) ⇨ₗ 1
        simp
    rw [hrow, hhom]
    decide

/-- A one-object `BinRel Bool`-category with identity relation `1` as its single hom-object. -/
def binRelIdCat : QCategory (BinRel Bool) Unit where
  hom _ _ := 1
  one_le_hom _ := le_rfl
  hom_mul_hom_le _ _ _ := by rw [one_mul]

/-- Over the noncommutative quantale `BinRel Bool`, there exist genuine elements `p, p'` in
`IsbellHull binRelIdCat.toQMat` for which the literal printed row and column formulas in the
source definition of `Isb(C)` evaluate to distinct relations. -/
theorem macNeillePrintedRowFormula_ne_printedColFormula_binRel :
    ∃ p p' : IsbellHull binRelIdCat.toQMat,
      macNeillePrintedRowFormula binRelIdCat p p' ≠
        macNeillePrintedColFormula binRelIdCat p p' := by
  let Rrow : BinRel Bool := ⟨{(false, false), (true, false)}⟩
  let Rcol : BinRel Bool := ⟨{(true, false), (true, true)}⟩
  let X : QMat (BinRel Bool) Unit Unit := ⟨fun _ _ ↦ Rrow⟩
  let Y : QMat (BinRel Bool) Unit Unit := ⟨fun _ _ ↦ Rcol⟩
  have hY : binRelIdCat.toQMat.rightExt X = Y := by
    refine QMat.ext <| funext fun ⟨⟩ ↦ funext fun ⟨⟩ ↦ ?_
    rw [QMat.entry_rightExt, iInf_unique]
    apply le_antisymm
    · rw [BinRel.le_iff]
      rintro ⟨b, c⟩ hbc
      have hmul : (Rrow ⇨ₗ (1 : BinRel Bool)) * Rrow ≤ 1 :=
        Quantale.le_leftMulResiduation_iff.mp le_rfl
      have hmem : ∀ a : Bool, (a, b) ∈ Rrow.toSetRel → a = c := fun a ha ↦ by
        have hbc' : (b, c) ∈ (Rrow ⇨ₗ (1 : BinRel Bool)).toSetRel := by
          simpa [X, binRelIdCat, QCategory.entry_toQMat] using hbc
        have hcomp : (a, c) ∈ ((Rrow ⇨ₗ (1 : BinRel Bool)) * Rrow).toSetRel :=
          BinRel.mem_mul.mpr ⟨b, ha, hbc'⟩
        exact SetRel.mem_id.mp (hmul hcomp)
      cases b
      · have hf : false = true :=
          (hmem false (by simp [Rrow])).trans (hmem true (by simp [Rrow])).symm
        exact absurd hf Bool.false_ne_true
      · cases c
        · exact Or.inl rfl
        · exact Or.inr rfl
    · change Rcol ≤ X.entry () () ⇨ₗ binRelIdCat.toQMat.entry () ()
      rw [QCategory.entry_toQMat]
      change Rcol ≤ Rrow ⇨ₗ (1 : BinRel Bool)
      rw [Quantale.le_leftMulResiduation_iff, BinRel.le_iff]
      rintro ⟨a, c⟩ hmem
      rcases BinRel.mem_mul.mp hmem with ⟨b, hab, hbc⟩
      have hb1 : b = false := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      have hb2 : b = true := by
        rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      exact absurd (hb1.symm.trans hb2) Bool.false_ne_true
  have hX : Y.rightLift binRelIdCat.toQMat = X := by
    refine QMat.ext <| funext fun ⟨⟩ ↦ funext fun ⟨⟩ ↦ ?_
    rw [QMat.entry_rightLift, iInf_unique]
    apply le_antisymm
    · rw [BinRel.le_iff]
      rintro ⟨a, b⟩ hab
      have hmul : Rcol * (Rcol ⇨ᵣ (1 : BinRel Bool)) ≤ 1 :=
        Quantale.le_rightMulResiduation_iff.mp le_rfl
      have hmem : ∀ c : Bool, (b, c) ∈ Rcol.toSetRel → a = c := fun c hc ↦ by
        have hab' : (a, b) ∈ (Rcol ⇨ᵣ (1 : BinRel Bool)).toSetRel := by
          simpa [Y, binRelIdCat, QCategory.entry_toQMat] using hab
        have hcomp : (a, c) ∈ (Rcol * (Rcol ⇨ᵣ (1 : BinRel Bool))).toSetRel :=
          BinRel.mem_mul.mpr ⟨b, hab', hc⟩
        exact SetRel.mem_id.mp (hmul hcomp)
      cases b
      · cases a
        · exact Or.inl rfl
        · exact Or.inr rfl
      · have hf : false = true :=
          (hmem false (by simp [Rcol])).symm.trans (hmem true (by simp [Rcol]))
        exact absurd hf Bool.false_ne_true
    · change Rrow ≤ Y.entry () () ⇨ᵣ binRelIdCat.toQMat.entry () ()
      rw [QCategory.entry_toQMat]
      change Rrow ≤ Rcol ⇨ᵣ (1 : BinRel Bool)
      rw [Quantale.le_rightMulResiduation_iff, BinRel.le_iff]
      rintro ⟨a, c⟩ hmem
      rcases BinRel.mem_mul.mp hmem with ⟨b, hab, hbc⟩
      have hb1 : b = false := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      have hb2 : b = true := by
        rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      exact absurd (hb1.symm.trans hb2) Bool.false_ne_true
  let p : IsbellHull binRelIdCat.toQMat := ⟨X, Y, hY, hX⟩
  let I : QMat (BinRel Bool) Unit Unit := ⟨fun _ _ ↦ 1⟩
  have hI₁ : binRelIdCat.toQMat.rightExt I = I := by
    refine QMat.ext <| funext fun ⟨⟩ ↦ funext fun ⟨⟩ ↦ ?_
    rw [QMat.entry_rightExt, iInf_unique, QCategory.entry_toQMat]
    change (1 : BinRel Bool) ⇨ₗ binRelIdCat.hom () () = 1
    rw [Quantale.one_leftMulResiduation]
    rfl
  have hI₂ : I.rightLift binRelIdCat.toQMat = I := by
    refine QMat.ext <| funext fun ⟨⟩ ↦ funext fun ⟨⟩ ↦ ?_
    rw [QMat.entry_rightLift, iInf_unique, QCategory.entry_toQMat]
    change (1 : BinRel Bool) ⇨ᵣ binRelIdCat.hom () () = 1
    rw [Quantale.one_rightMulResiduation]
    rfl
  let p' : IsbellHull binRelIdCat.toQMat := ⟨I, I, hI₁, hI₂⟩
  refine ⟨p, p', fun heq ↦ ?_⟩
  have hrow : macNeillePrintedRowFormula binRelIdCat p p' = Rrow := by
    rw [macNeillePrintedRowFormula, iInf_unique]
    exact Quantale.one_rightMulResiduation Rrow
  have hcol_ub : (⟨{(false, true), (true, true)}⟩ : BinRel Bool) ≤
      macNeillePrintedColFormula binRelIdCat p p' := by
    rw [macNeillePrintedColFormula, iInf_unique, Quantale.le_leftMulResiduation_iff, BinRel.le_iff]
    rintro ⟨a, c⟩ hmem
    rcases BinRel.mem_mul.mp hmem with ⟨b, hab, hbc⟩
    have ha : a = true := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    have hc : c = true := by
      rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    subst ha hc
    exact SetRel.mem_id.mpr rfl
  rw [← heq, hrow] at hcol_ub
  have hft : (false, true) ∈ Rrow.toSetRel := hcol_ub (Or.inl rfl)
  rcases hft with h1 | h2
  · exact Bool.false_ne_true (Prod.ext_iff.mp h1).2.symm
  · exact Bool.false_ne_true (Prod.ext_iff.mp h2).2.symm

end SourceFormulaCounterexamples

section DirectedTightSpanMetric

namespace QCategory

/-- For any `NNRMin`-category (generalized metric space) `C`, the distance in `C.isbellCompletion`
equals `⨆ c, (p'.row_{*, c}).toENNReal - (p.row_{*, c}).toENNReal`. -/
theorem isbellCompletion_nnrMin_hom_toENNReal_eq_row {Obj : Type*} (C : QCategory NNRMin Obj)
    (p p' : IsbellHull C.toQMat) :
    (C.isbellCompletion.hom p p').toENNReal =
      ⨆ c : Obj, (p'.row.entry () c).toENNReal - (p.row.entry () c).toENNReal := by
  rw [isbellCompletion_hom_eq_row]
  have hinf : (⨅ c : Obj, p.row.entry () c ⇨ₗ p'.row.entry () c).toENNReal =
      ⨆ c : Obj, (p.row.entry () c ⇨ₗ p'.row.entry () c).toENNReal := by
    rw [iInf, NNRMin.toENNReal_sInf]
    apply le_antisymm
    · refine sSup_le ?_
      rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
      exact le_iSup (fun c' ↦ (p.row.entry () c' ⇨ₗ p'.row.entry () c').toENNReal) c
    · refine iSup_le fun c ↦ le_sSup ?_
      exact ⟨p.row.entry () c ⇨ₗ p'.row.entry () c, ⟨c, rfl⟩, rfl⟩
  rw [hinf]
  refine iSup_congr fun c ↦ ?_
  rw [leftMulResiduation_eq_rightMulResiduation, NNRMin.toENNReal_rightMulResiduation]

/-- For any `NNRMin`-category (generalized metric space) `C`, the distance in `C.isbellCompletion`
equals `⨆ c, (p.col_{c, *}).toENNReal - (p'.col_{c, *}).toENNReal`. -/
theorem isbellCompletion_nnrMin_hom_toENNReal_eq_col {Obj : Type*} (C : QCategory NNRMin Obj)
    (p p' : IsbellHull C.toQMat) :
    (C.isbellCompletion.hom p p').toENNReal =
      ⨆ c : Obj, (p.col.entry c ()).toENNReal - (p'.col.entry c ()).toENNReal := by
  rw [isbellCompletion_hom_eq_col]
  have hinf : (⨅ c : Obj, p'.col.entry c () ⇨ᵣ p.col.entry c ()).toENNReal =
      ⨆ c : Obj, (p'.col.entry c () ⇨ᵣ p.col.entry c ()).toENNReal := by
    rw [iInf, NNRMin.toENNReal_sInf]
    apply le_antisymm
    · refine sSup_le ?_
      rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
      exact le_iSup (fun c' ↦ (p'.col.entry c' () ⇨ᵣ p.col.entry c' ()).toENNReal) c
    · refine iSup_le fun c ↦ le_sSup ?_
      exact ⟨p'.col.entry c () ⇨ᵣ p.col.entry c (), ⟨c, rfl⟩, rfl⟩
  rw [hinf]
  refine iSup_congr fun c ↦ NNRMin.toENNReal_rightMulResiduation _ _

end QCategory

end DirectedTightSpanMetric

section YonedaAndRealization

/-- Isomorphism of `Q`-categories: an equivalence of object types preserving all hom-objects. -/
@[ext]
structure QCategoryIso {Q Obj₁ Obj₂ : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    (C : QCategory Q Obj₁) (D : QCategory Q Obj₂) where
  /-- Underlying equivalence of object types. -/
  toEquiv : Obj₁ ≃ Obj₂
  /-- Hom-object preservation `D(f x, f y) = C(x, y)`. -/
  map_hom : ∀ x y : Obj₁, D.hom (toEquiv x) (toEquiv y) = C.hom x y

namespace QCategory

variable {Q Obj : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]

/-- The enriched Yoneda embedding `c ↦ (C(-, c), C(c, -))` into `IsbellHull C.toQMat`. -/
def yonedaObj (C : QCategory Q Obj) (c : Obj) : IsbellHull C.toQMat where
  row := ⟨fun _ a ↦ C.hom a c⟩
  col := ⟨fun a' _ ↦ C.hom c a'⟩
  col_eq := by
    ext a' ⟨⟩
    rw [QMat.entry_rightExt]
    simp only [QCategory.entry_toQMat]
    apply le_antisymm
    · refine (iInf_le _ c).trans ?_
      have h1 : (C.hom c c ⇨ₗ C.hom c a') * 1 ≤ C.hom c a' :=
        (mul_le_mul_right (C.one_le_hom c) _).trans
          (Quantale.le_leftMulResiduation_iff.mp le_rfl)
      rwa [mul_one] at h1
    · refine le_iInf fun a ↦ Quantale.le_leftMulResiduation_iff.mpr ?_
      exact C.hom_mul_hom_le a c a'
  row_eq := by
    ext ⟨⟩ a
    rw [QMat.entry_rightLift]
    simp only [QCategory.entry_toQMat]
    apply le_antisymm
    · refine (iInf_le _ c).trans ?_
      have h1 : 1 * (C.hom c c ⇨ᵣ C.hom a c) ≤ C.hom a c :=
        (mul_le_mul_left (C.one_le_hom c) _).trans
          (Quantale.le_rightMulResiduation_iff.mp le_rfl)
      rwa [one_mul] at h1
    · refine le_iInf fun a' ↦ Quantale.le_rightMulResiduation_iff.mpr ?_
      exact C.hom_mul_hom_le a c a'

/-- Row component of `C.yonedaObj c`. -/
@[simp, grind =]
theorem yonedaObj_row_entry (C : QCategory Q Obj) (c a : Obj) :
    (C.yonedaObj c).row.entry () a = C.hom a c := by rfl

/-- Column component of `C.yonedaObj c`. -/
@[simp, grind =]
theorem yonedaObj_col_entry (C : QCategory Q Obj) (c a' : Obj) :
    (C.yonedaObj c).col.entry a' () = C.hom c a' := by rfl

/-- The enriched Yoneda embedding is fully faithful:
`Isb(C)(yonedaObj c, yonedaObj c') = C(c, c')`. -/
@[simp]
theorem isbellCompletion_hom_yonedaObj (C : QCategory Q Obj) (c c' : Obj) :
    C.isbellCompletion.hom (C.yonedaObj c) (C.yonedaObj c') = C.hom c c' := by
  rw [isbellCompletion_hom_eq_row]
  apply le_antisymm
  · refine (iInf_le _ c).trans ?_
    rw [yonedaObj_row_entry, yonedaObj_row_entry]
    have h1 : (C.hom c c ⇨ₗ C.hom c c') * 1 ≤ C.hom c c' :=
      (mul_le_mul_right (C.one_le_hom c) _).trans
        (Quantale.le_leftMulResiduation_iff.mp le_rfl)
    rwa [mul_one] at h1
  · refine le_iInf fun a ↦ ?_
    rw [yonedaObj_row_entry, yonedaObj_row_entry, Quantale.le_leftMulResiduation_iff]
    exact C.hom_mul_hom_le a c c'

/-- For a skeletal `Q`-category `C`, the enriched Yoneda embedding `C.yonedaObj` is injective. -/
theorem yonedaObj_injective {C : QCategory Q Obj} (hSkel : C.IsSkeletal) :
    Function.Injective C.yonedaObj := by
  intro c c' heq
  refine (QCategory.isSkeletal_iff C).mp hSkel c c' ((QCategory.isIsoObj_iff C c c').mpr ⟨?_, ?_⟩)
  · rw [C.le_iff, ← C.yonedaObj_row_entry c' c, ← heq, C.yonedaObj_row_entry]
    exact C.one_le_hom c
  · rw [C.le_iff, ← C.yonedaObj_row_entry c c', heq, C.yonedaObj_row_entry]
    exact C.one_le_hom c'

/-- Canonical `Q`-category isomorphism `C ≃ Isb(C)` via the enriched Yoneda embedding for any
skeletal and complete `Q`-category `C`. -/
def yonedaIso (C : QCategory Q Obj) (hSkel : C.IsSkeletal) (hComp : C.IsComplete) :
    QCategoryIso C C.isbellCompletion where
  toEquiv := Equiv.ofBijective C.yonedaObj ⟨yonedaObj_injective hSkel, by
    intro p
    let S := (stubbeSemimoduleEquivSkeletalCompleteQCategory Q Obj).symm ⟨C, hSkel, hComp⟩
    let _ := S.toCompleteLattice
    let _ := S.toMulAction
    let _ := S.toIsLeftCompleteSemimodule
    let c : Obj := ⨆ a : Obj, p.row.entry () a • a
    refine ⟨c, IsbellHull.col_injective (QMat.ext <| funext fun b ↦ funext fun ⟨⟩ ↦ ?_)⟩
    change C.hom c b = p.col.entry b ()
    rw [← stubbeSemimoduleEquivSkeletalCompleteQCategory_symm_smHom Q Obj C ⟨hSkel, hComp⟩ c b]
    apply eq_of_forall_le_iff
    intro y
    rw [CompleteSemimodule.le_smHom_iff, CompleteSemimodule.smul_iSup_distrib, iSup_le_iff]
    have heq : (⨅ a : Obj, p.row.entry () a ⇨ₗ C.hom a b) = p.col.entry b () := by
      have hcol := congrArg (fun M : QMat Q Unit Obj ↦ M.entry b ()) p.col_eq
      rw [QMat.entry_rightExt] at hcol
      simpa only [QCategory.entry_toQMat] using hcol
    rw [← heq, le_iInf_iff]
    refine forall_congr' fun a ↦ ?_
    rw [← mul_smul, ← CompleteSemimodule.le_smHom_iff,
      stubbeSemimoduleEquivSkeletalCompleteQCategory_symm_smHom Q Obj C ⟨hSkel, hComp⟩ a b,
      Quantale.le_leftMulResiduation_iff]⟩
  map_hom x y := C.isbellCompletion_hom_yonedaObj x y

/-- The forward map of `C.yonedaIso hSkel hComp` is `C.yonedaObj`. -/
@[simp]
theorem yonedaIso_apply (C : QCategory Q Obj) (hSkel : C.IsSkeletal) (hComp : C.IsComplete)
    (c : Obj) :
    (C.yonedaIso hSkel hComp).toEquiv c = C.yonedaObj c := by rfl

/-- Realization theorem for skeletal complete `Q`-categories: every skeletal and complete
`Q`-category `C` is canonically isomorphic to `QCategory.ofSemimodule Q (IsbellHull C.toQMat)`. -/
def realizationIsoIsbellHull (C : QCategory Q Obj) (hSkel : C.IsSkeletal)
    (hComp : C.IsComplete) :
    QCategoryIso C (QCategory.ofSemimodule Q (IsbellHull C.toQMat)) :=
  C.yonedaIso hSkel hComp

end QCategory

/-- Realization theorem for left complete `Q`-semimodules: every left complete `Q`-semimodule `M`
is canonically order-isomorphic to `IsbellHull (QCategory.ofSemimodule Q M).toQMat`. -/
def semimoduleEquivIsbellHull (Q M : Type*) [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [CompleteLattice M] [MulAction Q M] [IsLeftCompleteSemimodule Q M] :
    M ≃o IsbellHull (QCategory.ofSemimodule Q M).toQMat where
  toEquiv :=
    ((QCategory.ofSemimodule Q M).yonedaIso
      QCategory.ofSemimodule_isSkeletal QCategory.ofSemimodule_isComplete).toEquiv
  map_rel_iff' {m m'} := by
    rw [QCategory.yonedaIso_apply, QCategory.yonedaIso_apply,
      ← @QCategory.ofSemimodule_le_iff Q _ _ _ (IsbellHull (QCategory.ofSemimodule Q M).toQMat)
        _ _ _ ((QCategory.ofSemimodule Q M).yonedaObj m)
        ((QCategory.ofSemimodule Q M).yonedaObj m'),
      QCategory.le_iff]
    change 1 ≤ (QCategory.ofSemimodule Q M).isbellCompletion.hom
      ((QCategory.ofSemimodule Q M).yonedaObj m)
      ((QCategory.ofSemimodule Q M).yonedaObj m') ↔ m ≤ m'
    rw [QCategory.isbellCompletion_hom_yonedaObj, ← QCategory.le_iff,
      QCategory.ofSemimodule_le_iff]

/-- Evaluation of `semimoduleEquivIsbellHull` via `yonedaObj`. -/
@[simp]
theorem semimoduleEquivIsbellHull_apply {Q M : Type*} [Monoid Q] [CompleteLattice Q]
    [IsQuantale Q] [CompleteLattice M] [MulAction Q M] [IsLeftCompleteSemimodule Q M] (m : M) :
    semimoduleEquivIsbellHull Q M m = (QCategory.ofSemimodule Q M).yonedaObj m := by rfl

/-- `semimoduleEquivIsbellHull` preserves the left `Q`-semimodule scalar action:
`f (x • m) = x • f m`. -/
theorem semimoduleEquivIsbellHull_smul {Q M : Type*} [Monoid Q] [CompleteLattice Q]
    [IsQuantale Q] [CompleteLattice M] [MulAction Q M] [IsLeftCompleteSemimodule Q M]
    (x : Q) (m : M) :
    semimoduleEquivIsbellHull Q M (x • m) = x • semimoduleEquivIsbellHull Q M m := by
  rw [semimoduleEquivIsbellHull_apply, semimoduleEquivIsbellHull_apply]
  apply IsbellHull.col_injective
  ext d ⟨⟩
  rw [QCategory.yonedaObj_col_entry, QCategory.ofSemimodule_hom, IsbellHull.col_smul_entry,
    QCategory.yonedaObj_col_entry, QCategory.ofSemimodule_hom]
  apply eq_of_forall_le_iff
  intro y
  rw [CompleteSemimodule.le_smHom_iff, ← mul_smul, ← CompleteSemimodule.le_smHom_iff,
    Quantale.le_leftMulResiduation_iff]

end YonedaAndRealization

end Papers.arxiv_1909_07620
