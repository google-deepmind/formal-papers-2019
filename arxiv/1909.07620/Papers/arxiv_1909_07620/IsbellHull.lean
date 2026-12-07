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

public import Mathlib.Order.CompleteLattice.Basic
public import Papers.arxiv_1909_07620.AdjFixedPoint
public import Papers.arxiv_1909_07620.Matrices
public import Papers.arxiv_1909_07620.Semimodules
public import Papers.arxiv_1909_07620.Subsemimodules

import Mathlib.Order.GaloisConnection.Basic

/-!
# The Isbell Hull of a Matrix and Its Complete Semimodule Structure

This module develops the Isbell hull `\mathrm{Isb}(Z)` of a `Q`-matrix `Z : A ⇸ C`, its maximal
under-approximation characterization, its complete-lattice structure via adjunction fixed points,
and its realization as a generated complete subsemimodule endowing `IsbellHull Z` with a canonical
left complete `Q`-semimodule structure, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1909_07620.IsbellHull`: the Isbell hull `\mathrm{Isb}(Z)` of `Z : QMat Q A C`,
  identified with `AdjFixedPoint` via `IsbellHull.toAdjFixedPointOrderIso` and carrying a
  canonical `CompleteLattice`.
- `Papers.arxiv_1909_07620.IsbellHull.mem_iff_maximal_under`: characterization of Isbell-hull
  pairs as maximal pairs `(X, Y)` satisfying `Y ∘ X ≤ Z`.
- `Papers.arxiv_1909_07620.IsbellHull.mem_range_row_iff`, `mem_range_col_iff`,
  `exists_mem_ge_of_comp_le`: projection characterizations and domination of under-approximations.
- `Papers.arxiv_1909_07620.IsbellHull.range_row_eq_generatedRightSubsemimodule`,
  `range_col_eq_generatedLeftSubsemimodule`: realization of `IsbellHull Z` as the generated right
  complete subsemimodule of `Q^A` and left complete subsemimodule of `(Q^{\mathrm{revop}})^C`.
- `Papers.arxiv_1909_07620.IsbellHull.instIsLeftCompleteSemimodule`, `smHom_eq_col`,
  `smHom_eq_row`: canonical left complete `Q`-semimodule structure and explicit row/column formulas
  for its hom-functor.

## Source correspondence

Formalizes Section 4 (`def:Isbell_hull`, `prop:Isbell_hull_alternatively`, `cor:Isbell_hull_cor`,
lines 858–974 of `0paper.tex`) and the Isbell-hull complete-semimodule theorem of Section 5
(`prop:Isbell_hull_as_hull`, lines 1113–1144 of `0paper.tex`) of Soichiro Fujii, *Enriched
categories and tropical mathematics*, `arXiv:1909.07620v2`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1909_07620

open scoped Quantale

/-- The Isbell hull `\mathrm{Isb}(Z)` of a `Q`-matrix `Z : A ⇸ C`, consisting of pairs `(row, col)`
of a row vector `row : A ⇸ 1` and a column vector `col : 1 ⇸ C` satisfying `Z ↙ row = col` and
`col ↘ Z = row`. -/
@[ext]
structure IsbellHull {Q A C : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    (Z : QMat Q A C) where
  /-- Row vector component `X : A ⇸ 1`. -/
  row : QMat Q A Unit
  /-- Column vector component `Y : 1 ⇸ C`. -/
  col : QMat Q Unit C
  /-- Right extension fixed-point equation `Z ↙ X = Y`. -/
  col_eq : Z.rightExt row = col
  /-- Right lifting fixed-point equation `Y ↘ Z = X`. -/
  row_eq : col.rightLift Z = row

namespace IsbellHull

section Core

variable {Q A C : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q] {Z : QMat Q A C}

/-- Injectivity of the first projection `(X, Y) ↦ X` on `IsbellHull Z`. -/
theorem row_injective : Function.Injective (row (Z := Z)) := by
  intro p q h
  ext b a
  · exact congrArg (fun M : QMat Q A Unit ↦ M.entry b a) h
  · rw [← p.col_eq, ← q.col_eq, h]

/-- Injectivity of the second projection `(X, Y) ↦ Y` on `IsbellHull Z`. -/
theorem col_injective : Function.Injective (col (Z := Z)) := by
  intro p q h
  ext b a
  · rw [← p.row_eq, ← q.row_eq, h]
  · exact congrArg (fun M : QMat Q Unit C ↦ M.entry b a) h

/-- Complete-lattice structure on `IsbellHull Z`: the partial order is induced by
`p ≤ q ↔ p.row ≤ q.row` (`↔ q.col ≤ p.col`), with infima computed in the row component and suprema
in the dual column component. -/
instance instCompleteLattice : CompleteLattice (IsbellHull Z) :=
  let instPO : PartialOrder (IsbellHull Z) :=
    { le := fun p q ↦ p.row ≤ q.row
      lt := fun p q ↦ p.row ≤ q.row ∧ ¬ q.row ≤ p.row
      le_refl := fun _ ↦ le_rfl
      le_trans := fun _ _ _ h1 h2 ↦ h1.trans h2
      lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl
      le_antisymm := fun _ _ h1 h2 ↦ row_injective (le_antisymm h1 h2) }
  let instInf : InfSet (IsbellHull Z) :=
    ⟨fun S ↦ ⟨sInf (row '' S), Z.rightExt (sInf (row '' S)), rfl, by
      refine le_antisymm (le_sInf ?_) ((QMat.galoisConnection_rightExt_rightLift Z).le_u_l _)
      rintro _ ⟨p, hp, rfl⟩
      have hle : sInf (row '' S) ≤ p.col.rightLift Z :=
        (sInf_le (s := row '' S) ⟨p, hp, rfl⟩).trans_eq p.row_eq.symm
      have h1 : Z.rightExt (p.col.rightLift Z) ≤ Z.rightExt (sInf (row '' S)) :=
        QMat.rightExt_anti_right Z hle
      have h2 : p.col ≤ Z.rightExt (p.col.rightLift Z) := by
        rw [p.row_eq, p.col_eq]
      exact (QMat.rightLift_anti_left Z (h2.trans h1)).trans_eq p.row_eq⟩⟩
  @completeLatticeOfInf (IsbellHull Z) instPO instInf fun S ↦
    ⟨fun p hp ↦ (sInf_le (s := row '' S) ⟨p, hp, rfl⟩),
     fun q hq ↦ (le_sInf fun _ ⟨p, hp, h⟩ ↦ h ▸ (hq hp : q.row ≤ p.row) :
       q.row ≤ sInf (row '' S))⟩

/-- Order characterization via the first projection: `p ≤ q ↔ p.row ≤ q.row`. -/
@[simp, grind =]
theorem le_iff_row {p q : IsbellHull Z} : p ≤ q ↔ p.row ≤ q.row :=
  Iff.rfl

/-- Order characterization via the second projection: `p ≤ q ↔ q.col ≤ p.col`. -/
theorem le_iff_col {p q : IsbellHull Z} : p ≤ q ↔ q.col ≤ p.col := by
  rw [le_iff_row]
  calc
    p.row ≤ q.row ↔ p.row ≤ q.col.rightLift Z := by rw [q.row_eq]
    _ ↔ q.col.comp p.row ≤ Z := QMat.le_rightLift_iff_comp_le
    _ ↔ q.col ≤ Z.rightExt p.row := QMat.le_rightExt_iff_comp_le.symm
    _ ↔ q.col ≤ p.col := by rw [p.col_eq]

/-- Equivalence between `IsbellHull Z` and `AdjFixedPoint` of the Isbell adjunction
`(Z ↙ ·) ⊣ (· ↘ Z)`. -/
def toAdjFixedPointEquiv (Z : QMat Q A C) :
    IsbellHull Z ≃
      AdjFixedPoint (fun X : QMat Q A Unit ↦ OrderDual.toDual (Z.rightExt X))
        (fun Y : (QMat Q Unit C)ᵒᵈ ↦ (OrderDual.ofDual Y).rightLift Z) where
  toFun p := ⟨p.row, OrderDual.toDual p.col, congrArg OrderDual.toDual p.col_eq, p.row_eq⟩
  invFun p := ⟨p.fst, OrderDual.ofDual p.snd, congrArg OrderDual.ofDual p.eq_left, p.eq_right⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Order isomorphism `IsbellHull Z ≃o AdjFixedPoint (Z ↙ ·) (· ↘ Z)`. -/
def toAdjFixedPointOrderIso (Z : QMat Q A C) :
    IsbellHull Z ≃o
      AdjFixedPoint (fun X : QMat Q A Unit ↦ OrderDual.toDual (Z.rightExt X))
        (fun Y : (QMat Q Unit C)ᵒᵈ ↦ (OrderDual.ofDual Y).rightLift Z) where
  toEquiv := toAdjFixedPointEquiv Z
  map_rel_iff' := Iff.rfl

/-- First projection of `sInf S` in `IsbellHull Z` is `sInf (row '' S)`. -/
@[simp, grind =]
theorem row_sInf (S : Set (IsbellHull Z)) : (sInf S).row = sInf (row '' S) := rfl

/-- Second projection of `sInf S` in `IsbellHull Z` is `Z ↙ sInf (row '' S)`. -/
@[simp, grind =]
theorem col_sInf (S : Set (IsbellHull Z)) : (sInf S).col = Z.rightExt (sInf (row '' S)) := rfl

/-- Second projection of `sSup S` in `IsbellHull Z` is `sInf (col '' S)`. -/
@[simp, grind =]
theorem col_sSup (S : Set (IsbellHull Z)) : (sSup S).col = sInf (col '' S) := by
  apply le_antisymm
  · refine le_sInf fun _ ⟨p, hp, h⟩ ↦ h ▸ ?_
    exact le_iff_col.mp (le_sSup hp)
  · have hfix : Z.rightExt ((sInf (col '' S)).rightLift Z) = sInf (col '' S) := by
      refine le_antisymm (le_sInf fun _ ⟨p, hp, h⟩ ↦ h ▸ ?_) ?_
      · have h1 : p.row ≤ (sInf (col '' S)).rightLift Z :=
          p.row_eq ▸ QMat.rightLift_anti_left Z (sInf_le (s := col '' S) ⟨p, hp, rfl⟩)
        exact (QMat.rightExt_anti_right Z h1).trans_eq p.col_eq
      · exact OrderDual.toDual_le_toDual.mp
          ((QMat.galoisConnection_rightExt_rightLift Z).l_u_le (OrderDual.toDual (sInf (col '' S))))
    let lub : IsbellHull Z := ⟨(sInf (col '' S)).rightLift Z, sInf (col '' S), hfix, rfl⟩
    have hlub : sSup S ≤ lub :=
      sSup_le fun p hp ↦ (le_iff_col.mpr (sInf_le (s := col '' S) ⟨p, hp, rfl⟩) : p ≤ lub)
    exact le_iff_col.mp hlub

/-- First projection of `sSup S` in `IsbellHull Z` is `(sInf (col '' S)) ↘ Z`. -/
@[simp, grind =]
theorem row_sSup (S : Set (IsbellHull Z)) :
    (sSup S).row = (sInf (col '' S)).rightLift Z := by
  rw [← (sSup S).row_eq, col_sSup]

/-- A pair `(X, Y)` belongs to `IsbellHull Z` (satisfies `Y = Z ↙ X` and `X = Y ↘ Z`) if and only
if it is a maximal under-approximating pair for `Z`. -/
theorem mem_iff_maximal_under (X : QMat Q A Unit) (Y : QMat Q Unit C) :
    (Y = Z.rightExt X ∧ X = Y.rightLift Z) ↔
      (Y.comp X ≤ Z ∧
        ∀ (X' : QMat Q A Unit) (Y' : QMat Q Unit C),
          Y'.comp X' ≤ Z → X ≤ X' → Y ≤ Y' → X = X' ∧ Y = Y') := by
  constructor
  · rintro ⟨rfl, hX⟩
    refine ⟨QMat.rightExt_comp_le Z X, fun X' Y' hcomp hXX' hYY' ↦ ?_⟩
    have hY' : Y' ≤ Z.rightExt X := (QMat.le_rightExt_iff_comp_le.mpr hcomp).trans
      (QMat.rightExt_anti_right Z hXX')
    have hX' : X' ≤ X := hX ▸ (QMat.le_rightLift_iff_comp_le.mpr hcomp).trans
      (QMat.rightLift_anti_left Z hYY')
    exact ⟨le_antisymm hXX' hX', le_antisymm hYY' hY'⟩
  · rintro ⟨hcomp, hmax⟩
    have hY : Y = Z.rightExt X :=
      (hmax X (Z.rightExt X) (QMat.rightExt_comp_le Z X) le_rfl
        (QMat.le_rightExt_iff_comp_le.mpr hcomp)).2
    have hX : X = Y.rightLift Z :=
      (hmax (Y.rightLift Z) Y (QMat.comp_rightLift_le Y Z)
        (QMat.le_rightLift_iff_comp_le.mpr hcomp) le_rfl).1
    exact ⟨hY, hX⟩

/-- A row vector `X : A ⇸ 1` is the first component of some element of `IsbellHull Z` if and only
if `X = Y ↘ Z` for some column vector `Y : 1 ⇸ C`. -/
theorem mem_range_row_iff (X : QMat Q A Unit) :
    (∃ p : IsbellHull Z, p.row = X) ↔ ∃ Y : QMat Q Unit C, X = Y.rightLift Z := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.col, p.row_eq.symm⟩
  · rintro ⟨Y, rfl⟩
    have heq : (Z.rightExt (Y.rightLift Z)).rightLift Z = Y.rightLift Z :=
      (QMat.galoisConnection_rightExt_rightLift Z).u_l_u_eq_u (OrderDual.toDual Y)
    exact ⟨⟨Y.rightLift Z, Z.rightExt (Y.rightLift Z), rfl, heq⟩, rfl⟩

/-- A column vector `Y : 1 ⇸ C` is the second component of some element of `IsbellHull Z` if and
only if `Y = Z ↙ X` for some row vector `X : A ⇸ 1`. -/
theorem mem_range_col_iff (Y : QMat Q Unit C) :
    (∃ p : IsbellHull Z, p.col = Y) ↔ ∃ X : QMat Q A Unit, Y = Z.rightExt X := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.row, p.col_eq.symm⟩
  · rintro ⟨X, rfl⟩
    have heq : Z.rightExt ((Z.rightExt X).rightLift Z) = Z.rightExt X :=
      (QMat.galoisConnection_rightExt_rightLift Z).l_u_l_eq_l X
    exact ⟨⟨(Z.rightExt X).rightLift Z, Z.rightExt X, heq, rfl⟩, rfl⟩

/-- Every pair `(X', Y')` satisfying `Y' ∘ X' ≤ Z` is dominated entrywise by some
`(X, Y) ∈ IsbellHull Z`. -/
theorem exists_mem_ge_of_comp_le {X' : QMat Q A Unit} {Y' : QMat Q Unit C}
    (h : Y'.comp X' ≤ Z) :
    ∃ p : IsbellHull Z, X' ≤ p.row ∧ Y' ≤ p.col := by
  have heq : Z.rightExt ((Z.rightExt X').rightLift Z) = Z.rightExt X' :=
    (QMat.galoisConnection_rightExt_rightLift Z).l_u_l_eq_l X'
  refine ⟨⟨(Z.rightExt X').rightLift Z, Z.rightExt X', heq, rfl⟩, ?_, ?_⟩
  · exact (QMat.galoisConnection_rightExt_rightLift Z).le_u_l X'
  · exact QMat.le_rightExt_iff_comp_le.mpr h

end Core

section SemimoduleStructure

variable {Q A C : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]

/-- Convert a row vector `A ⇸ 1` into a function `A → Q`. -/
def rowVecEquivFun (A : Type*) : QMat Q A Unit ≃o (A → Q) where
  toFun X a := X.entry () a
  invFun f := ⟨fun _ a ↦ f a⟩
  left_inv _ := QMat.ext <| funext fun ⟨⟩ ↦ funext fun _ ↦ rfl
  right_inv _ := rfl
  map_rel_iff' := ⟨fun h ⟨⟩ a ↦ h a, fun h a ↦ h () a⟩

/-- Convert a dual column vector in `(QMat Q Unit C)ᵒᵈ` into a function `C → RevOpQuantale Q`. -/
def colVecEquivFunRevOp (C : Type*) :
    (QMat Q Unit C)ᵒᵈ ≃o (C → RevOpQuantale Q) where
  toFun Y c := ⟨(OrderDual.ofDual Y).entry c ()⟩
  invFun g := OrderDual.toDual ⟨fun c _ ↦ (g c).of⟩
  left_inv Y := by
    apply OrderDual.ofDual.injective
    ext c ⟨⟩
    rfl
  right_inv _ := rfl
  map_rel_iff' := ⟨fun h c ⟨⟩ ↦ h c, fun h c ↦ h c ()⟩

/-- The image of `IsbellHull Z` inside `A → Q` (via `row`) is the right complete subsemimodule of
`A → Q` generated by the row vectors `Z_{c, -}` (`c : C`). -/
theorem range_row_eq_generatedRightSubsemimodule (Z : QMat Q A C) :
    {f : A → Q | ∃ p : IsbellHull Z, (fun a ↦ p.row.entry () a) = f} =
      generatedRightSubsemimodule Q (Set.range fun c a ↦ Z.entry c a) := by
  have hsub : IsRightCompleteSubsemimodule Q
      {f : A → Q | ∃ p : IsbellHull Z, (fun a ↦ p.row.entry () a) = f} := by
    refine ⟨fun T hT ↦ ?_, fun x f ⟨p, hp⟩ ↦ ?_⟩
    · let P : Set (IsbellHull Z) := {p : IsbellHull Z | (fun a ↦ p.row.entry () a) ∈ T}
      refine ⟨sInf P, funext fun a ↦ ?_⟩
      rw [row_sInf, QMat.entry_sInf, sInf_apply]
      apply le_antisymm
      · refine le_iInf fun ⟨g, hg⟩ ↦ ?_
        obtain ⟨p, rfl⟩ := hT hg
        exact iInf₂_le (f := fun (X : QMat Q A Unit) (_ : X ∈ row '' P) ↦ X.entry () a)
          p.row ⟨p, hg, rfl⟩
      · refine le_iInf₂ fun _ ⟨p, hp, h⟩ ↦ h ▸ ?_
        exact iInf_le (fun (g : ↑T) ↦ g.1 a) ⟨fun a' ↦ p.row.entry () a', hp⟩
    · let Y' : QMat Q Unit C := p.col.comp ⟨fun _ _ ↦ x⟩
      have hfix : (Z.rightExt (Y'.rightLift Z)).rightLift Z = Y'.rightLift Z :=
        (QMat.galoisConnection_rightExt_rightLift Z).u_l_u_eq_u (OrderDual.toDual Y')
      refine ⟨⟨Y'.rightLift Z, Z.rightExt (Y'.rightLift Z), rfl, hfix⟩, funext fun a ↦ ?_⟩
      subst hp
      change (Y'.rightLift Z).entry () a =
        CompleteSemimodule.smPower (Q := Q) x (fun a' ↦ p.row.entry () a') a
      rw [smPower_pi_apply, smPower_self_eq, QMat.entry_rightLift]
      apply le_antisymm
      · rw [Quantale.le_rightMulResiduation_iff]
        have hcomp := QMat.comp_rightLift_le Y' Z
        have hle_row : (⟨fun _ _ ↦ x⟩ : QMat Q Unit Unit).comp (Y'.rightLift Z) ≤ p.row := by
          rw [← p.row_eq, QMat.le_rightLift_iff_comp_le, QMat.comp_assoc]
          exact hcomp
        have h0 := (QMat.le_iff.mp hle_row) () a
        rw [QMat.entry_comp, iSup_unique] at h0
        exact h0
      · refine le_iInf fun c ↦ ?_
        change x ⇨ᵣ p.row.entry () a ≤
          (p.col.comp (⟨fun _ _ ↦ x⟩ : QMat Q Unit Unit)).entry c () ⇨ᵣ Z.entry c a
        rw [QMat.entry_comp, iSup_unique, Quantale.le_rightMulResiduation_iff, mul_assoc]
        have hpow : x * (x ⇨ᵣ p.row.entry () a) ≤ p.row.entry () a :=
          Quantale.le_rightMulResiduation_iff.mp le_rfl
        have hrow : p.col.entry c () * p.row.entry () a ≤ Z.entry c a := by
          have h1 := QMat.le_iff.mp (QMat.comp_rightLift_le p.col Z) c a
          rw [p.row_eq, QMat.entry_comp] at h1
          exact (le_iSup (fun ⟨⟩ ↦ p.col.entry c () * p.row.entry () a) ()).trans h1
        exact (mul_le_mul_right hpow (p.col.entry c ())).trans hrow
  apply le_antisymm
  · rintro f ⟨p, rfl⟩
    intro S ⟨hAS, hS⟩
    have hcol_mem : ∀ c : C,
        CompleteSemimodule.smPower (Q := Q) (p.col.entry c ()) (fun a ↦ Z.entry c a) ∈ S :=
      fun c ↦ hS.2 (p.col.entry c ()) (hAS ⟨c, rfl⟩)
    have heq : (fun a ↦ p.row.entry () a) =
        sInf (Set.range fun c : C ↦
          CompleteSemimodule.smPower (Q := Q) (p.col.entry c ()) (fun a ↦ Z.entry c a)) := by
      ext a
      rw [sInf_apply]
      have hrow : p.row.entry () a = ⨅ c : C, p.col.entry c () ⇨ᵣ Z.entry c a := by
        rw [← p.row_eq, QMat.entry_rightLift]
      rw [hrow]
      apply le_antisymm
      · refine le_iInf fun g ↦ ?_
        rcases g with ⟨g, ⟨c, rfl⟩⟩
        change (⨅ c', p.col.entry c' () ⇨ᵣ Z.entry c' a) ≤
          CompleteSemimodule.smPower (Q := Q) (p.col.entry c ()) (fun a' ↦ Z.entry c a') a
        rw [smPower_pi_apply, smPower_self_eq]
        exact iInf_le _ c
      · refine le_iInf fun c ↦ ?_
        have hle := iInf_le
          (fun g : ↑(Set.range fun c : C ↦
            CompleteSemimodule.smPower (Q := Q) (p.col.entry c ()) (fun a' ↦ Z.entry c a')) ↦ g.1 a)
          ⟨CompleteSemimodule.smPower (Q := Q) (p.col.entry c ()) (fun a' ↦ Z.entry c a'),
            ⟨c, rfl⟩⟩
        dsimp only at hle
        rw [smPower_pi_apply, smPower_self_eq] at hle
        exact hle
    rw [heq]
    refine hS.1 _ ?_
    rintro _ ⟨c, rfl⟩
    exact hcol_mem c
  · refine generatedRightSubsemimodule_minimal ?_ hsub
    rintro _ ⟨c, rfl⟩
    let X : QMat Q A Unit := ⟨fun _ a ↦ Z.entry c a⟩
    let Y₀ : QMat Q Unit C := ⟨fun c' _ ↦ @ite _ (c' = c) (Classical.propDecidable _) 1 ⊥⟩
    have hX : X = Y₀.rightLift Z := by
      ext ⟨⟩ a
      rw [QMat.entry_rightLift]
      apply le_antisymm
      · refine le_iInf fun c' ↦ ?_
        by_cases hc : c' = c
        · subst hc; simp [Y₀, X]
        · simp [Y₀, hc]
      · refine (iInf_le _ c).trans ?_
        simp [Y₀, X]
    obtain ⟨p, hp⟩ := (mem_range_row_iff (Z := Z) X).mpr ⟨Y₀, hX⟩
    exact ⟨p, congrArg (fun M : QMat Q A Unit ↦ fun a ↦ M.entry () a) hp⟩

/-- The dual image of `IsbellHull Z` inside `C → RevOpQuantale Q` (via `col`) is the left complete
subsemimodule generated by the column vectors `Z_{-, a}` (`a : A`). -/
theorem range_col_eq_generatedLeftSubsemimodule (Z : QMat Q A C) :
    {g : C → RevOpQuantale Q | ∃ p : IsbellHull Z, (fun c ↦ ⟨p.col.entry c ()⟩) = g} =
      generatedLeftSubsemimodule Q (Set.range fun a c ↦ ⟨Z.entry c a⟩) := by
  have hsub : IsLeftCompleteSubsemimodule Q
      {g : C → RevOpQuantale Q | ∃ p : IsbellHull Z, (fun c ↦ ⟨p.col.entry c ()⟩) = g} := by
    refine ⟨fun T hT ↦ ?_, fun x g ⟨p, hp⟩ ↦ ?_⟩
    · let P : Set (IsbellHull Z) := {p : IsbellHull Z | (fun c ↦ ⟨p.col.entry c ()⟩) ∈ T}
      refine ⟨sSup P, funext fun c ↦ ?_⟩
      apply RevOpQuantale.ext
      change (sSup P).col.entry c () = (sSup T c).of
      rw [col_sSup, QMat.entry_sInf, sSup_apply]
      have hsup : (⨆ f : ↑T, f.1 c) = sSup {u | ∃ f ∈ T, f c = u} := by
        apply le_antisymm
        · exact iSup_le fun f ↦ le_sSup ⟨f.1, f.2, rfl⟩
        · exact sSup_le fun _ ⟨f, hf, h⟩ ↦ h ▸ le_iSup (fun g : ↑T ↦ g.1 c) ⟨f, hf⟩
      change ⨅ X ∈ col '' P, X.entry c () = (⨆ f : ↑T, f.1 c).of
      rw [hsup, RevOpQuantale.of_sSup]
      apply le_antisymm
      · refine le_sInf ?_
        rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
        obtain ⟨p, rfl⟩ := hT hf
        exact iInf₂_le (f := fun (X : QMat Q Unit C) (_ : X ∈ col '' P) ↦ X.entry c ())
          p.col ⟨p, hf, rfl⟩
      · refine le_iInf₂ fun _ ⟨p, hp, h⟩ ↦ h ▸ sInf_le ?_
        exact ⟨(⟨p.col.entry c ()⟩ : RevOpQuantale Q),
          ⟨fun c' ↦ ⟨p.col.entry c' ()⟩, hp, rfl⟩, rfl⟩
    · let X' : QMat Q A Unit := (⟨fun _ _ ↦ x⟩ : QMat Q Unit Unit).comp p.row
      have hfix : Z.rightExt ((Z.rightExt X').rightLift Z) = Z.rightExt X' :=
        (QMat.galoisConnection_rightExt_rightLift Z).l_u_l_eq_l X'
      refine ⟨⟨(Z.rightExt X').rightLift Z, Z.rightExt X', hfix, rfl⟩, funext fun c ↦ ?_⟩
      subst hp
      apply RevOpQuantale.ext
      change (Z.rightExt X').entry c () = x ⇨ₗ p.col.entry c ()
      rw [QMat.entry_rightExt]
      apply le_antisymm
      · rw [Quantale.le_leftMulResiduation_iff]
        have hle_col : (⨅ a : A, X'.entry () a ⇨ₗ Z.entry c a) * x ≤
            (Z.rightExt p.row).entry c () := by
          rw [QMat.entry_rightExt]
          refine le_iInf fun a ↦ ?_
          rw [Quantale.le_leftMulResiduation_iff, mul_assoc]
          have h0 := iInf_le (fun a' : A ↦ X'.entry () a' ⇨ₗ Z.entry c a') a
          rw [QMat.entry_comp, iSup_unique] at h0
          exact Quantale.le_leftMulResiduation_iff.mp h0
        exact hle_col.trans_eq (congrArg (fun M : QMat Q Unit C ↦ M.entry c ()) p.col_eq)
      · refine le_iInf fun a ↦ ?_
        rw [QMat.entry_comp, iSup_unique, Quantale.le_leftMulResiduation_iff, ← mul_assoc]
        have hres : (x ⇨ₗ p.col.entry c ()) * x ≤ p.col.entry c () :=
          Quantale.le_leftMulResiduation_iff.mp le_rfl
        have hcol : p.col.entry c () * p.row.entry () a ≤ Z.entry c a := by
          have h1 := QMat.le_iff.mp (QMat.rightExt_comp_le Z p.row) c a
          rw [p.col_eq, QMat.entry_comp] at h1
          exact (le_iSup (fun ⟨⟩ ↦ p.col.entry c () * p.row.entry () a) ()).trans h1
        exact (mul_le_mul_left hres _).trans hcol
  apply le_antisymm
  · rintro g ⟨p, rfl⟩
    intro S ⟨hAS, hS⟩
    have hrow_mem : ∀ a : A, p.row.entry () a • (fun c ↦ (⟨Z.entry c a⟩ : RevOpQuantale Q)) ∈ S :=
      fun a ↦ hS.2 (p.row.entry () a) (hAS ⟨a, rfl⟩)
    have heq : (fun c ↦ (⟨p.col.entry c ()⟩ : RevOpQuantale Q)) =
        sSup (Set.range fun a : A ↦
          p.row.entry () a • (fun c ↦ (⟨Z.entry c a⟩ : RevOpQuantale Q))) := by
      ext c
      change p.col.entry c () =
        (sSup (Set.range fun a : A ↦
          p.row.entry () a • (fun c' ↦ (⟨Z.entry c' a⟩ : RevOpQuantale Q))) c).of
      have hval : (sSup (Set.range fun a : A ↦
          p.row.entry () a • (fun c' ↦ (⟨Z.entry c' a⟩ : RevOpQuantale Q))) c).of =
          sInf (RevOpQuantale.of '' {u | ∃ a : A,
            p.row.entry () a • (⟨Z.entry c a⟩ : RevOpQuantale Q) = u}) := by
        rw [sSup_apply]
        have hsup : (⨆ f : ↑(Set.range fun a : A ↦
            p.row.entry () a • (fun c' ↦ (⟨Z.entry c' a⟩ : RevOpQuantale Q))), f.1 c) =
            sSup {u | ∃ a : A, p.row.entry () a • (⟨Z.entry c a⟩ : RevOpQuantale Q) = u} := by
          apply le_antisymm
          · refine iSup_le fun f ↦ ?_
            rcases f with ⟨f, a, rfl⟩
            exact le_sSup ⟨a, rfl⟩
          · refine sSup_le ?_
            rintro _ ⟨a, rfl⟩
            exact le_iSup (fun f : ↑(Set.range fun a : A ↦
              p.row.entry () a • (fun c' ↦ (⟨Z.entry c' a⟩ : RevOpQuantale Q))) ↦ f.1 c)
              ⟨_, a, rfl⟩
        change (⨆ f : ↑(Set.range fun a : A ↦
            p.row.entry () a • (fun c' ↦ (⟨Z.entry c' a⟩ : RevOpQuantale Q))), f.1 c).of = _
        rw [hsup, RevOpQuantale.of_sSup]
      rw [hval]
      have hcol : p.col.entry c () = ⨅ a : A, p.row.entry () a ⇨ₗ Z.entry c a := by
        rw [← p.col_eq, QMat.entry_rightExt]
      rw [hcol]
      apply le_antisymm
      · refine le_sInf ?_
        rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
        exact iInf_le _ a
      · refine le_iInf fun a ↦ sInf_le ?_
        exact ⟨(⟨p.row.entry () a ⇨ₗ Z.entry c a⟩ : RevOpQuantale Q), ⟨a, rfl⟩, rfl⟩
    rw [heq]
    refine hS.1 _ ?_
    rintro _ ⟨a, rfl⟩
    exact hrow_mem a
  · refine generatedLeftSubsemimodule_minimal ?_ hsub
    rintro _ ⟨a, rfl⟩
    let Y : QMat Q Unit C := ⟨fun c _ ↦ Z.entry c a⟩
    let X₀ : QMat Q A Unit := ⟨fun _ a' ↦ @ite _ (a' = a) (Classical.propDecidable _) 1 ⊥⟩
    have hY : Y = Z.rightExt X₀ := by
      ext c ⟨⟩
      rw [QMat.entry_rightExt]
      apply le_antisymm
      · refine le_iInf fun a' ↦ ?_
        by_cases ha : a' = a
        · subst ha; simp [X₀, Y]
        · simp [X₀, ha]
      · refine (iInf_le _ a).trans ?_
        simp [X₀, Y]
    obtain ⟨p, hp⟩ := (mem_range_col_iff (Z := Z) Y).mpr ⟨X₀, hY⟩
    exact ⟨p, funext fun c ↦ RevOpQuantale.ext (congrArg (fun M : QMat Q Unit C ↦ M.entry c ()) hp)⟩

/-- Scalar action `•` on `IsbellHull Z` inherited from the left complete semimodule
`(Q^{\mathrm{revop}})^C`. -/
instance instSMul (Z : QMat Q A C) : SMul Q (IsbellHull Z) where
  smul x p :=
    let X' : QMat Q A Unit := (⟨fun _ _ ↦ x⟩ : QMat Q Unit Unit).comp p.row
    ⟨(Z.rightExt X').rightLift Z, Z.rightExt X',
      (QMat.galoisConnection_rightExt_rightLift Z).l_u_l_eq_l X', rfl⟩

/-- Column component of `x • p` in `IsbellHull Z`. -/
theorem col_smul (Z : QMat Q A C) (x : Q) (p : IsbellHull Z) :
    (x • p).col = Z.rightExt ((⟨fun _ _ ↦ x⟩ : QMat Q Unit Unit).comp p.row) := rfl

/-- Entrywise formula for `(x • p).col` in `IsbellHull Z`:
`(x • p).col_{c, ∗} = x ⇨ₗ p.col_{c, ∗}`. -/
@[simp, grind =]
theorem col_smul_entry (Z : QMat Q A C) (x : Q) (p : IsbellHull Z) (c : C) :
    (x • p).col.entry c () = x ⇨ₗ p.col.entry c () := by
  rw [col_smul, QMat.entry_rightExt]
  apply le_antisymm
  · rw [Quantale.le_leftMulResiduation_iff]
    have hle_col : (⨅ a : A, ((⟨fun _ _ ↦ x⟩ : QMat Q Unit Unit).comp p.row).entry () a ⇨ₗ
        Z.entry c a) * x ≤ (Z.rightExt p.row).entry c () := by
      rw [QMat.entry_rightExt]
      refine le_iInf fun a ↦ ?_
      rw [Quantale.le_leftMulResiduation_iff, mul_assoc]
      have h0 := iInf_le (fun a' : A ↦
        ((⟨fun _ _ ↦ x⟩ : QMat Q Unit Unit).comp p.row).entry () a' ⇨ₗ Z.entry c a') a
      rw [QMat.entry_comp, iSup_unique] at h0
      exact Quantale.le_leftMulResiduation_iff.mp h0
    exact hle_col.trans_eq (congrArg (fun M : QMat Q Unit C ↦ M.entry c ()) p.col_eq)
  · refine le_iInf fun a ↦ ?_
    rw [QMat.entry_comp, iSup_unique, Quantale.le_leftMulResiduation_iff, ← mul_assoc]
    have hres : (x ⇨ₗ p.col.entry c ()) * x ≤ p.col.entry c () :=
      Quantale.le_leftMulResiduation_iff.mp le_rfl
    have hcol : p.col.entry c () * p.row.entry () a ≤ Z.entry c a := by
      have h1 := QMat.le_iff.mp (QMat.rightExt_comp_le Z p.row) c a
      rw [p.col_eq, QMat.entry_comp] at h1
      exact (le_iSup (fun ⟨⟩ ↦ p.col.entry c () * p.row.entry () a) ()).trans h1
    exact (mul_le_mul_left hres _).trans hcol

/-- Monoid action `MulAction Q (IsbellHull Z)` on `IsbellHull Z`. -/
instance instMulAction (Z : QMat Q A C) : MulAction Q (IsbellHull Z) where
  one_smul p := by
    apply col_injective
    ext c ⟨⟩
    rw [col_smul_entry, Quantale.one_leftMulResiduation]
  mul_smul x y p := by
    apply col_injective
    ext c ⟨⟩
    simp only [col_smul_entry]
    exact (Quantale.leftMulResiduation_leftMulResiduation x y (p.col.entry c ())).symm

private theorem galoisConnection_smul_left (Z : QMat Q A C) (p : IsbellHull Z) :
    GaloisConnection (· • p : Q → IsbellHull Z)
      (fun q ↦ ⨅ c : C, q.col.entry c () ⇨ᵣ p.col.entry c ()) := fun x q ↦ by
  rw [le_iff_col]
  simp only [QMat.le_iff, le_iInf_iff, Quantale.le_rightMulResiduation_iff]
  constructor
  · intro h c
    have hc := h c ()
    rw [col_smul_entry, Quantale.le_leftMulResiduation_iff] at hc
    exact hc
  · intro h c ⟨⟩
    rw [col_smul_entry, Quantale.le_leftMulResiduation_iff]
    exact h c

private def smulRightAdj (Z : QMat Q A C) (x : Q) (q : IsbellHull Z) : IsbellHull Z :=
  sSup {r : IsbellHull Z | (⟨fun _ _ ↦ x⟩ : QMat Q Unit Unit).comp r.row ≤ q.row}

private theorem mul_row_le_row_iff (Z : QMat Q A C) (x : Q) (r q : IsbellHull Z) :
    x • r ≤ q ↔ (⟨fun _ _ ↦ x⟩ : QMat Q Unit Unit).comp r.row ≤ q.row := by
  rw [le_iff_col]
  have hx1 : q.col ≤ (x • r).col ↔ ∀ c : C, q.col.entry c () ≤ x ⇨ₗ r.col.entry c () := by
    rw [QMat.le_iff]
    constructor
    · intro h c
      have h0 := h c ()
      rwa [col_smul_entry] at h0
    · intro h c ⟨⟩
      rw [col_smul_entry]
      exact h c
  have hx2 : (∀ c : C, q.col.entry c () ≤ x ⇨ₗ r.col.entry c ()) ↔
      (∀ c : C, q.col.entry c () * x ≤ r.col.entry c ()) := by
    simp only [Quantale.le_leftMulResiduation_iff]
  have hx3 : (∀ c : C, q.col.entry c () * x ≤ r.col.entry c ()) ↔
      q.col.comp (⟨fun _ _ ↦ x⟩ : QMat Q Unit Unit) ≤ r.col := by
    simp only [QMat.le_iff, QMat.entry_comp, iSup_unique]
    exact ⟨fun h c ⟨⟩ ↦ h c, fun h c ↦ h c ()⟩
  have hx4 : q.col.comp (⟨fun _ _ ↦ x⟩ : QMat Q Unit Unit) ≤ r.col ↔
      (⟨fun _ _ ↦ x⟩ : QMat Q Unit Unit).comp r.row ≤ q.row := by
    calc
      q.col.comp (⟨fun _ _ ↦ x⟩ : QMat Q Unit Unit) ≤ r.col ↔
          q.col.comp (⟨fun _ _ ↦ x⟩ : QMat Q Unit Unit) ≤ Z.rightExt r.row := by rw [r.col_eq]
      _ ↔ (q.col.comp (⟨fun _ _ ↦ x⟩ : QMat Q Unit Unit)).comp r.row ≤ Z :=
          QMat.le_rightExt_iff_comp_le
      _ ↔ q.col.comp ((⟨fun _ _ ↦ x⟩ : QMat Q Unit Unit).comp r.row) ≤ Z := by rw [QMat.comp_assoc]
      _ ↔ (⟨fun _ _ ↦ x⟩ : QMat Q Unit Unit).comp r.row ≤ q.col.rightLift Z :=
          QMat.le_rightLift_iff_comp_le.symm
      _ ↔ (⟨fun _ _ ↦ x⟩ : QMat Q Unit Unit).comp r.row ≤ q.row := by rw [q.row_eq]
  exact hx1.trans (hx2.trans (hx3.trans hx4))

private theorem galoisConnection_smul_right (Z : QMat Q A C) (x : Q) :
    GaloisConnection (x • · : IsbellHull Z → IsbellHull Z) (smulRightAdj Z x) := fun p q ↦ by
  constructor
  · intro hpq
    exact le_sSup (a := p) ((mul_row_le_row_iff Z x p q).mp hpq)
  · intro hp
    have hsup : (⟨fun _ _ ↦ x⟩ : QMat Q Unit Unit).comp (smulRightAdj Z x q).row ≤ q.row := by
      have hcol : ∀ r ∈ {r : IsbellHull Z |
          (⟨fun _ _ ↦ x⟩ : QMat Q Unit Unit).comp r.row ≤ q.row},
          q.col ≤ (x • r).col := fun r hr ↦ le_iff_col.mp ((mul_row_le_row_iff Z x r q).mpr hr)
      have hcomp_col : q.col.comp (⟨fun _ _ ↦ x⟩ : QMat Q Unit Unit) ≤
          Z.rightExt (smulRightAdj Z x q).row := by
        rw [(smulRightAdj Z x q).col_eq, smulRightAdj, col_sSup]
        refine le_sInf fun _ ⟨r, hr, h⟩ ↦ h ▸ ?_
        have h1 := hcol r hr
        rw [QMat.le_iff] at h1 ⊢
        intro c ⟨⟩
        rw [QMat.entry_comp, iSup_unique]
        have h2 := h1 c ()
        rw [col_smul_entry, Quantale.le_leftMulResiduation_iff] at h2
        exact h2
      rw [QMat.le_rightExt_iff_comp_le,
        ← QMat.comp_assoc q.col (⟨fun _ _ ↦ x⟩ : QMat Q Unit Unit) (smulRightAdj Z x q).row]
        at hcomp_col
      have hlift : (⟨fun _ _ ↦ x⟩ : QMat Q Unit Unit).comp (smulRightAdj Z x q).row ≤
          q.col.rightLift Z := QMat.le_rightLift_iff_comp_le.mpr hcomp_col
      exact hlift.trans_eq q.row_eq
    have hmono : (⟨fun _ _ ↦ x⟩ : QMat Q Unit Unit).comp p.row ≤
        (⟨fun _ _ ↦ x⟩ : QMat Q Unit Unit).comp (smulRightAdj Z x q).row :=
      (QMat.galoisConnection_comp_left_rightLift _).monotone_l (le_iff_row.mp hp)
    exact (mul_row_le_row_iff Z x p q).mpr (hmono.trans hsup)

/-- The Isbell hull `IsbellHull Z` of any `Q`-matrix `Z` is a left complete `Q`-semimodule. -/
instance instIsLeftCompleteSemimodule (Z : QMat Q A C) :
    IsLeftCompleteSemimodule Q (IsbellHull Z) where
  sSup_smul_distrib _ p := (galoisConnection_smul_left Z p).l_sSup
  smul_sSup_distrib x _ := (galoisConnection_smul_right Z x).l_sSup

/-- Explicit formula for `smHom` in `IsbellHull Z` via column vectors:
`q ↙ p = ⨅ c, q.col_{c, ∗} ⇨ᵣ p.col_{c, ∗}`. -/
@[simp]
theorem smHom_eq_col (Z : QMat Q A C) (q p : IsbellHull Z) :
    CompleteSemimodule.smHom (Q := Q) q p = ⨅ c : C, q.col.entry c () ⇨ᵣ p.col.entry c () := by
  apply eq_of_forall_le_iff
  intro x
  rw [@CompleteSemimodule.le_smHom_iff Q (IsbellHull Z) _ _ _ instCompleteLattice
    (instMulAction Z) (instIsLeftCompleteSemimodule Z)]
  exact galoisConnection_smul_left Z p x q

/-- Explicit formula for `smHom` in `IsbellHull Z` via row vectors:
`q ↙ p = ⨅ a, p.row_{∗, a} ⇨ₗ q.row_{∗, a}`. -/
theorem smHom_eq_row (Z : QMat Q A C) (q p : IsbellHull Z) :
    CompleteSemimodule.smHom (Q := Q) q p = ⨅ a : A, p.row.entry () a ⇨ₗ q.row.entry () a := by
  apply eq_of_forall_le_iff
  intro x
  rw [@CompleteSemimodule.le_smHom_iff Q (IsbellHull Z) _ _ _ instCompleteLattice
    (instMulAction Z) (instIsLeftCompleteSemimodule Z), mul_row_le_row_iff, le_iInf_iff]
  simp only [QMat.le_iff, QMat.entry_comp, iSup_unique, Quantale.le_leftMulResiduation_iff]
  exact ⟨fun h a ↦ h () a, fun h ⟨⟩ a ↦ h a⟩

end SemimoduleStructure

end IsbellHull

end Papers.arxiv_1909_07620
