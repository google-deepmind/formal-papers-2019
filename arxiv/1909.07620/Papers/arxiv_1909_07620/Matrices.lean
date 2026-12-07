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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.CompleteLattice.Basic
public import Papers.arxiv_1909_07620.LocaleAndRelationQuantales
public import Papers.arxiv_1909_07620.Quantales
public import TauCeti.Analysis.Convex.FenchelMoreau

import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Order.GaloisConnection.Basic

/-!
# Matrices Over a Quantale and the Legendre–Fenchel Transform

This module develops matrices over a quantale `Q`, matrix residuation (right extension and right
lifting), the isomorphism between `TruthVal`-matrices and binary relations, and Willerton's
matrix formulation of the Legendre–Fenchel transform, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1909_07620.QMat`: `(B × A)`-indexed matrices `A ⇸ B` over a quantale `Q`, with
  entrywise complete lattice structure, identity `QMat.id`, composition `QMat.comp`, unit and
  associativity laws, supremum preservation, and the square matrix quantale `QMat Q A A`.
- `Papers.arxiv_1909_07620.QMat.rightExt`, `QMat.rightLift`: matrix right extension and right
  lifting, their three residuation adjunctions, counit bounds, and greatest-element universal
  characterizations `isGreatest_rightExt` and `isGreatest_rightLift`.
- `Papers.arxiv_1909_07620.QMat.transpose`, `QMat.colVec`, `QMat.rowVec`, `QMat.scalarMulEquiv`,
  `QMat.scalarOrderIso`: transpose, column/row vectors, and scalar identification.
- `Papers.arxiv_1909_07620.QMat.truthMatMulEquivBinRel`, `QMat.truthMatOrderIsoBinRel`:
  isomorphism `QMat TruthVal A A ≃* BinRel A` and `QMat TruthVal A A ≃o BinRel A`.
- `Papers.arxiv_1909_07620.QMat.fenchelConjugate_eq_rightExt`, `fenchelConjugate_eq_rightLift`,
  `fenchelBiconjugate_isGreatest_lsc_convex_below`, `not_lfCounterSpike_le_biconjugate`,
  `lfCounterBotPoint_biconjugate_ne`: Legendre–Fenchel transform via `RMin`-matrices, sharp
  repaired convex-envelope characterization, and counterexamples to the informal biconjugate prose.

## Source correspondence

Formalizes Section 3 (`sec:matrices`, lines 495–792 of `0paper.tex`) of Soichiro Fujii,
*Enriched categories and tropical mathematics*, `arXiv:1909.07620v2`: matrix composition
(`eqn:comp_matrix`, `eqn:comp_matr_unit_assoc`, `eqn:comp_matr_pres_sup`), residuation
(`eqn:matr_resid_adjointness`, `eqn:matr_resid_adjoint_diagram`, `eqn:counit_X_Z`,
`eqn:matr_ext_fml`, `eqn:right_lifting_formula`), binary relation bridge (`ex:quantale_binary_rel`),
and the Legendre–Fenchel transform (`ex:Legendre_Fenchel`, `eqn:Legendre_Fenchel`).

## Formalization Notes

In `ex:Legendre_Fenchel` (line 790 of `0paper.tex`), the biconjugate `(f⋆)⋆` is described as the
least lower-semicontinuous convex function *above* `f`; in fact `(f⋆)⋆ ≤ f` (see
`not_lfCounterSpike_le_biconjugate`), and on the extended codomain `[-∞, ∞]` functions taking
`-∞` at some point satisfy `(f⋆)⋆ = ⊥` even when lower-semicontinuous and convex (see
`lfCounterBotPoint_biconjugate_ne`). The sharp repaired statement is
`fenchelBiconjugate_isGreatest_lsc_convex_below`; see `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1909_07620

open scoped Quantale

/-- A `Q`-matrix `X : A ⇸ B` from `A` to `B` is a `(B × A)`-indexed family of elements of `Q`. -/
@[ext]
structure QMat (Q A B : Type*) where
  /-- Matrix entry `X_{b, a}` at row `b : B` and column `a : A`. -/
  entry : B → A → Q

namespace QMat

section CompleteLattice

variable {Q A B : Type*} [CompleteLattice Q]

instance instLE : LE (QMat Q A B) := ⟨fun X Y ↦ ∀ b a, X.entry b a ≤ Y.entry b a⟩
instance instLT : LT (QMat Q A B) := ⟨fun X Y ↦ X ≤ Y ∧ ¬ Y ≤ X⟩
instance instMax : Max (QMat Q A B) := ⟨fun X Y ↦ ⟨fun b a ↦ X.entry b a ⊔ Y.entry b a⟩⟩
instance instMin : Min (QMat Q A B) := ⟨fun X Y ↦ ⟨fun b a ↦ X.entry b a ⊓ Y.entry b a⟩⟩
instance instSupSet : SupSet (QMat Q A B) :=
  ⟨fun S ↦ ⟨fun b a ↦ ⨆ X ∈ S, X.entry b a⟩⟩
instance instInfSet : InfSet (QMat Q A B) :=
  ⟨fun S ↦ ⟨fun b a ↦ ⨅ X ∈ S, X.entry b a⟩⟩
instance instTop : Top (QMat Q A B) := ⟨⟨fun _ _ ↦ ⊤⟩⟩
instance instBot : Bot (QMat Q A B) := ⟨⟨fun _ _ ↦ ⊥⟩⟩

instance instCompleteLattice : CompleteLattice (QMat Q A B) :=
  Function.Injective.completeLattice QMat.entry (fun _ _ ↦ QMat.ext)
    (fun {_ _} ↦ Iff.rfl) (fun {_ _} ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun S ↦ by
      funext b a
      change (⨆ X ∈ S, X.entry b a) = (⨆ X ∈ S, QMat.entry X) b a
      simp [iSup_apply])
    (fun S ↦ by
      funext b a
      change (⨅ X ∈ S, X.entry b a) = (⨅ X ∈ S, QMat.entry X) b a
      simp [iInf_apply])
    rfl rfl

/-- Entrywise characterization of `≤` on `QMat Q A B`. -/
@[simp, grind =]
theorem le_iff {X Y : QMat Q A B} : X ≤ Y ↔ ∀ b a, X.entry b a ≤ Y.entry b a :=
  Iff.rfl

/-- Entrywise formula for `sSup` of matrices. -/
@[simp, grind =]
theorem entry_sSup (S : Set (QMat Q A B)) (b : B) (a : A) :
    (sSup S).entry b a = ⨆ X ∈ S, X.entry b a := rfl

/-- Entrywise formula for `sInf` of matrices. -/
@[simp, grind =]
theorem entry_sInf (S : Set (QMat Q A B)) (b : B) (a : A) :
    (sInf S).entry b a = ⨅ X ∈ S, X.entry b a := rfl

/-- Entrywise formula for `iSup` of matrices. -/
@[simp, grind =]
theorem entry_iSup {ι : Sort*} (f : ι → QMat Q A B) (b : B) (a : A) :
    (⨆ i, f i).entry b a = ⨆ i, (f i).entry b a := by
  rw [iSup, entry_sSup]
  apply le_antisymm
  · refine iSup₂_le ?_
    rintro _ ⟨i, rfl⟩
    exact le_iSup (fun j ↦ (f j).entry b a) i
  · exact iSup_le fun i ↦ le_iSup_of_le (f i) (le_iSup_of_le ⟨i, rfl⟩ le_rfl)

/-- Entrywise formula for `iInf` of matrices. -/
@[simp, grind =]
theorem entry_iInf {ι : Sort*} (f : ι → QMat Q A B) (b : B) (a : A) :
    (⨅ i, f i).entry b a = ⨅ i, (f i).entry b a := by
  rw [iInf, entry_sInf]
  apply le_antisymm
  · exact le_iInf fun i ↦ iInf₂_le (f i) ⟨i, rfl⟩
  · refine le_iInf₂ ?_
    rintro _ ⟨i, rfl⟩
    exact iInf_le (fun j ↦ (f j).entry b a) i

/-- Entrywise formula for `⊥` matrix. -/
@[simp, grind =]
theorem entry_bot (b : B) (a : A) : (⊥ : QMat Q A B).entry b a = ⊥ := rfl

/-- Entrywise formula for `⊤` matrix. -/
@[simp, grind =]
theorem entry_top (b : B) (a : A) : (⊤ : QMat Q A B).entry b a = ⊤ := rfl

end CompleteLattice

section Composition

variable {Q : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]

/-- Identity `Q`-matrix `I_A : A ⇸ A` with `1` on the diagonal and `⊥` off the diagonal. -/
def id (A : Type*) : QMat Q A A :=
  ⟨fun a a' ↦ @ite _ (a = a') (Classical.propDecidable _) 1 ⊥⟩

omit [IsQuantale Q] in
/-- Entrywise formula for `QMat.id`. -/
@[simp, grind =]
theorem entry_id {A : Type*} (a a' : A) :
    (QMat.id (Q := Q) A).entry a a' = @ite _ (a = a') (Classical.propDecidable _) 1 ⊥ := rfl

/-- Composition `Y ∘ X : A ⇸ C` of `Q`-matrices `X : A ⇸ B` and `Y : B ⇸ C`. -/
def comp {A B C : Type*} (Y : QMat Q B C) (X : QMat Q A B) : QMat Q A C :=
  ⟨fun c a ↦ ⨆ b : B, Y.entry c b * X.entry b a⟩

omit [IsQuantale Q] in
/-- Entrywise formula for `QMat.comp`. -/
@[simp, grind =]
theorem entry_comp {A B C : Type*} (Y : QMat Q B C) (X : QMat Q A B) (c : C) (a : A) :
    (Y.comp X).entry c a = ⨆ b : B, Y.entry c b * X.entry b a := rfl

/-- Right unit law `X ∘ I_A = X` for matrix composition. -/
@[simp]
theorem comp_id {A B : Type*} (X : QMat Q A B) : X.comp (QMat.id A) = X := by
  classical
  ext b a
  rw [entry_comp]
  apply le_antisymm
  · refine iSup_le fun a' ↦ ?_
    by_cases h : a' = a
    · subst h; simp
    · simp [h]
  · refine le_iSup_of_le a ?_
    simp

/-- Left unit law `I_B ∘ X = X` for matrix composition. -/
@[simp]
theorem id_comp {A B : Type*} (X : QMat Q A B) : (QMat.id B).comp X = X := by
  classical
  ext b a
  rw [entry_comp]
  apply le_antisymm
  · refine iSup_le fun b' ↦ ?_
    by_cases h : b = b'
    · subst h; simp
    · simp [h]
  · refine le_iSup_of_le b ?_
    simp

/-- Associativity of matrix composition `Z ∘ (Y ∘ X) = (Z ∘ Y) ∘ X`. -/
theorem comp_assoc {A B C D : Type*} (Z : QMat Q C D) (Y : QMat Q B C) (X : QMat Q A B) :
    Z.comp (Y.comp X) = (Z.comp Y).comp X := by
  ext d a
  simp only [entry_comp, Quantale.mul_iSup_distrib, Quantale.iSup_mul_distrib, mul_assoc]
  exact iSup_comm

/-- Matrix composition preserves arbitrary suprema in its left argument. -/
theorem sSup_comp {A B C : Type*} (S : Set (QMat Q B C)) (X : QMat Q A B) :
    (sSup S).comp X = ⨆ Y ∈ S, Y.comp X := by
  ext c a
  simp only [entry_comp, entry_sSup, entry_iSup, Quantale.iSup_mul_distrib]
  rw [iSup_comm]
  refine iSup_congr fun Y ↦ ?_
  rw [iSup_comm]
  refine iSup_congr fun b ↦ ?_
  by_cases hY : Y ∈ S <;> simp [hY]

/-- Matrix composition preserves arbitrary suprema in its right argument. -/
theorem comp_sSup {A B C : Type*} (Y : QMat Q B C) (S : Set (QMat Q A B)) :
    Y.comp (sSup S) = ⨆ X ∈ S, Y.comp X := by
  ext c a
  simp only [entry_comp, entry_sSup, entry_iSup, Quantale.mul_iSup_distrib]
  rw [iSup_comm]
  refine iSup_congr fun X ↦ ?_
  rw [iSup_comm]
  refine iSup_congr fun b ↦ ?_
  by_cases hX : X ∈ S <;> simp [hX]

/-- Monoid structure on square matrices `QMat Q A A`. -/
instance instMonoid (A : Type*) : Monoid (QMat Q A A) where
  one := QMat.id A
  mul := QMat.comp
  one_mul := id_comp
  mul_one := comp_id
  mul_assoc a b c := (comp_assoc a b c).symm

/-- Definitional formula for `1` in `QMat Q A A`. -/
@[simp, grind =]
theorem one_eq_id {A : Type*} : (1 : QMat Q A A) = QMat.id A := rfl

/-- Definitional formula for `*` in `QMat Q A A`. -/
@[simp, grind =]
theorem mul_eq_comp {A : Type*} (Y X : QMat Q A A) : Y * X = Y.comp X := rfl

/-- Square `Q`-matrices `QMat Q A A` form a unital matrix quantale. -/
instance instIsQuantale (A : Type*) : IsQuantale (QMat Q A A) where
  mul_sSup_distrib := comp_sSup
  sSup_mul_distrib := sSup_comp

end Composition

section MatrixResiduation

variable {Q : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]

/-- Right extension `Z ↙ X : B ⇸ C` of `Z : A ⇸ C` along `X : A ⇸ B`. -/
def rightExt {A B C : Type*} (Z : QMat Q A C) (X : QMat Q A B) : QMat Q B C :=
  ⟨fun c b ↦ ⨅ a : A, X.entry b a ⇨ₗ Z.entry c a⟩

omit [IsQuantale Q] in
/-- Entrywise formula for `QMat.rightExt`. -/
@[simp, grind =]
theorem entry_rightExt {A B C : Type*} (Z : QMat Q A C) (X : QMat Q A B) (c : C) (b : B) :
    (Z.rightExt X).entry c b = ⨅ a : A, X.entry b a ⇨ₗ Z.entry c a := rfl

/-- Right lifting `Y ↘ Z : A ⇸ B` of `Z : A ⇸ C` along `Y : B ⇸ C`. -/
def rightLift {A B C : Type*} (Y : QMat Q B C) (Z : QMat Q A C) : QMat Q A B :=
  ⟨fun b a ↦ ⨅ c : C, Y.entry c b ⇨ᵣ Z.entry c a⟩

omit [IsQuantale Q] in
/-- Entrywise formula for `QMat.rightLift`. -/
@[simp, grind =]
theorem entry_rightLift {A B C : Type*} (Y : QMat Q B C) (Z : QMat Q A C) (b : B) (a : A) :
    (Y.rightLift Z).entry b a = ⨅ c : C, Y.entry c b ⇨ᵣ Z.entry c a := rfl

/-- First matrix residuation equivalence: `Y ≤ Z ↙ X ↔ Y ∘ X ≤ Z`. -/
theorem le_rightExt_iff_comp_le {A B C : Type*} {X : QMat Q A B} {Y : QMat Q B C}
    {Z : QMat Q A C} :
    Y ≤ Z.rightExt X ↔ Y.comp X ≤ Z := by
  simp only [le_iff, entry_rightExt, entry_comp, le_iInf_iff, iSup_le_iff,
    Quantale.le_leftMulResiduation_iff]
  exact ⟨fun h c a b ↦ h c b a, fun h c b a ↦ h c a b⟩

/-- Second matrix residuation equivalence: `X ≤ Y ↘ Z ↔ Y ∘ X ≤ Z`. -/
theorem le_rightLift_iff_comp_le {A B C : Type*} {X : QMat Q A B} {Y : QMat Q B C}
    {Z : QMat Q A C} :
    X ≤ Y.rightLift Z ↔ Y.comp X ≤ Z := by
  simp only [le_iff, entry_rightLift, entry_comp, le_iInf_iff, iSup_le_iff,
    Quantale.le_rightMulResiduation_iff]
  exact ⟨fun h c a b ↦ h b a c, fun h b a c ↦ h c a b⟩

/-- Galois connection `(· ∘ X) ⊣ (· ↙ X)` for matrices. -/
theorem galoisConnection_comp_right_rightExt {A B C : Type*} (X : QMat Q A B) :
    GaloisConnection (fun Y : QMat Q B C ↦ Y.comp X) (fun Z : QMat Q A C ↦ Z.rightExt X) :=
  fun _ _ ↦ le_rightExt_iff_comp_le.symm

/-- Galois connection `(Y ∘ ·) ⊣ (Y ↘ ·)` for matrices. -/
theorem galoisConnection_comp_left_rightLift {A B C : Type*} (Y : QMat Q B C) :
    GaloisConnection (fun X : QMat Q A B ↦ Y.comp X) (fun Z : QMat Q A C ↦ Y.rightLift Z) :=
  fun _ _ ↦ le_rightLift_iff_comp_le.symm

/-- Isbell adjunction `(Z ↙ ·) ⊣ (· ↘ Z)` between `QMat Q A B` and `(QMat Q B C)ᵒᵈ`. -/
theorem galoisConnection_rightExt_rightLift {A B C : Type*} (Z : QMat Q A C) :
    GaloisConnection (fun X : QMat Q A B ↦ OrderDual.toDual (Z.rightExt X))
      (fun Y : (QMat Q B C)ᵒᵈ ↦ (OrderDual.ofDual Y).rightLift Z) := fun X Y ↦ by
  change OrderDual.ofDual Y ≤ Z.rightExt X ↔ X ≤ (OrderDual.ofDual Y).rightLift Z
  rw [le_rightExt_iff_comp_le, le_rightLift_iff_comp_le]

/-- Counit inequality `(Z ↙ X) ∘ X ≤ Z`. -/
theorem rightExt_comp_le {A B C : Type*} (Z : QMat Q A C) (X : QMat Q A B) :
    (Z.rightExt X).comp X ≤ Z :=
  le_rightExt_iff_comp_le.mp le_rfl

/-- Abstract universal characterization of right extension: `Z ↙ X` is the greatest matrix
`Y : B ⇸ C` satisfying `Y ∘ X ≤ Z`. -/
theorem isGreatest_rightExt {A B C : Type*} (Z : QMat Q A C) (X : QMat Q A B) :
    IsGreatest {Y : QMat Q B C | Y.comp X ≤ Z} (Z.rightExt X) :=
  ⟨rightExt_comp_le Z X, fun _ h ↦ le_rightExt_iff_comp_le.mpr h⟩

/-- Counit inequality `Y ∘ (Y ↘ Z) ≤ Z`. -/
theorem comp_rightLift_le {A B C : Type*} (Y : QMat Q B C) (Z : QMat Q A C) :
    Y.comp (Y.rightLift Z) ≤ Z :=
  le_rightLift_iff_comp_le.mp le_rfl

/-- Abstract universal characterization of right lifting: `Y ↘ Z` is the greatest matrix
`X : A ⇸ B` satisfying `Y ∘ X ≤ Z`. -/
theorem isGreatest_rightLift {A B C : Type*} (Y : QMat Q B C) (Z : QMat Q A C) :
    IsGreatest {X : QMat Q A B | Y.comp X ≤ Z} (Y.rightLift Z) :=
  ⟨comp_rightLift_le Y Z, fun _ h ↦ le_rightLift_iff_comp_le.mpr h⟩

/-- Antitonicity of `Z.rightExt ·`. -/
theorem rightExt_anti_right {A B C : Type*} (Z : QMat Q A C) {X X' : QMat Q A B} (h : X ≤ X') :
    Z.rightExt X' ≤ Z.rightExt X :=
  (galoisConnection_rightExt_rightLift Z).monotone_l h

/-- Antitonicity of `·.rightLift Z`. -/
theorem rightLift_anti_left {A B C : Type*} {Y Y' : QMat Q B C} (Z : QMat Q A C) (h : Y ≤ Y') :
    Y'.rightLift Z ≤ Y.rightLift Z :=
  (galoisConnection_rightExt_rightLift Z).monotone_u h

end MatrixResiduation

section TransposeVectorsScalars

variable {Q : Type*}

/-- Matrix transpose `Xᵀ : B ⇸ A` of `X : A ⇸ B`, defined by `Xᵀ_{a, b} = X_{b, a}`. -/
def transpose {A B : Type*} (X : QMat Q A B) : QMat Q B A :=
  ⟨fun a b ↦ X.entry b a⟩

/-- Entrywise formula for `QMat.transpose`. -/
@[simp, grind =]
theorem entry_transpose {A B : Type*} (X : QMat Q A B) (a : A) (b : B) :
    X.transpose.entry a b = X.entry b a := rfl

/-- Involution of transpose: `(Xᵀ)ᵀ = X`. -/
@[simp]
theorem transpose_transpose {A B : Type*} (X : QMat Q A B) : X.transpose.transpose = X := rfl

/-- Order equivalence of transpose when `[CompleteLattice Q]`. -/
theorem transpose_le_iff [CompleteLattice Q] {A B : Type*} {X Y : QMat Q A B} :
    X.transpose ≤ Y.transpose ↔ X ≤ Y :=
  ⟨fun h b a ↦ h a b, fun h a b ↦ h b a⟩

/-- Transpose reverses matrix composition when `Q` is a commutative monoid complete lattice. -/
theorem transpose_comp [CommMonoid Q] [CompleteLattice Q] {A B C : Type*}
    (Y : QMat Q B C) (X : QMat Q A B) :
    (Y.comp X).transpose = X.transpose.comp Y.transpose := by
  ext a c
  simp only [entry_transpose, entry_comp]
  exact iSup_congr fun b ↦ mul_comm _ _

/-- The `a`-th column vector `X_{-, a} : 1 ⇸ B` of `X : A ⇸ B`. -/
def colVec {A B : Type*} (X : QMat Q A B) (a : A) : QMat Q Unit B :=
  ⟨fun b _ ↦ X.entry b a⟩

/-- Entrywise formula for `QMat.colVec`. -/
@[simp, grind =]
theorem entry_colVec {A B : Type*} (X : QMat Q A B) (a : A) (b : B) (u : Unit) :
    (X.colVec a).entry b u = X.entry b a := rfl

/-- The `b`-th row vector `X_{b, -} : A ⇸ 1` of `X : A ⇸ B`. -/
def rowVec {A B : Type*} (X : QMat Q A B) (b : B) : QMat Q A Unit :=
  ⟨fun _ a ↦ X.entry b a⟩

/-- Entrywise formula for `QMat.rowVec`. -/
@[simp, grind =]
theorem entry_rowVec {A B : Type*} (X : QMat Q A B) (b : B) (u : Unit) (a : A) :
    (X.rowVec b).entry u a = X.entry b a := rfl

/-- Identification `rowVec X b = ((Xᵀ).colVec b)ᵀ`. -/
theorem rowVec_eq_transpose_colVec_transpose {A B : Type*} (X : QMat Q A B) (b : B) :
    X.rowVec b = (X.transpose.colVec b).transpose := rfl

/-- Scalar identification `QMat Q Unit Unit ≃* Q` for any quantale `Q`. -/
def scalarMulEquiv [Monoid Q] [CompleteLattice Q] [IsQuantale Q] : QMat Q Unit Unit ≃* Q where
  toFun X := X.entry () ()
  invFun x := ⟨fun _ _ ↦ x⟩
  left_inv _ := QMat.ext <| funext fun () ↦ funext fun () ↦ rfl
  right_inv _ := rfl
  map_mul' Y X := by
    rw [mul_eq_comp, entry_comp]
    simp

/-- Order isomorphism `QMat Q Unit Unit ≃o Q`. -/
def scalarOrderIso [CompleteLattice Q] : QMat Q Unit Unit ≃o Q where
  toFun X := X.entry () ()
  invFun x := ⟨fun _ _ ↦ x⟩
  left_inv _ := QMat.ext <| funext fun () ↦ funext fun () ↦ rfl
  right_inv _ := rfl
  map_rel_iff' := ⟨fun h () () ↦ h, fun h ↦ h () ()⟩

/-- Scalar product of a column vector `X : 1 ⇸ A` and a row vector `Y : A ⇸ 1`. -/
theorem scalar_prod_eq [Monoid Q] [CompleteLattice Q] {A : Type*}
    (Y : QMat Q A Unit) (X : QMat Q Unit A) :
    (Y.comp X).entry () () = ⨆ a : A, Y.entry () a * X.entry a () := rfl

end TransposeVectorsScalars

section TruthValBinRelBridge

/-- Multiplicative equivalence `QMat TruthVal A A ≃* BinRel A`. -/
def truthMatMulEquivBinRel (A : Type*) : QMat TruthVal A A ≃* BinRel A where
  toFun X := ⟨{(a, a') | (X.entry a' a).toProp}⟩
  invFun R := ⟨fun a' a ↦ TruthVal.ofProp ((a, a') ∈ R.toSetRel)⟩
  left_inv X := QMat.ext <| funext fun a' ↦ funext fun a ↦ by
    cases h : X.entry a' a with
    | mk b =>
      cases b
      · have hne : ¬ (X.entry a' a).toProp := by
          rw [← TruthVal.one_le_iff_toProp, h]
          decide
        have hfalse : TruthVal.ofProp ((X.entry a' a).toProp) = ⟨false⟩ := by
          cases hc : TruthVal.ofProp ((X.entry a' a).toProp) with
          | mk c =>
            cases c
            · rfl
            · exact absurd ((TruthVal.ofProp_eq_one_iff _).mp hc) hne
        exact hfalse
      · have htrue : (X.entry a' a).toProp := by
          rw [← TruthVal.one_le_iff_toProp, h]
          decide
        exact (TruthVal.ofProp_eq_one_iff _).mpr htrue
  right_inv R := BinRel.ext <| Set.ext fun ⟨a, a'⟩ ↦ by
    rw [Set.mem_ofPred_eq]
    change (TruthVal.ofProp ((a, a') ∈ R.toSetRel)).toProp ↔ (a, a') ∈ R.toSetRel
    exact TruthVal.toProp_ofProp_iff _
  map_mul' Y X := BinRel.ext <| Set.ext fun ⟨a, c⟩ ↦ by
    classical
    simp only [BinRel.mem_mul, Set.mem_ofPred_eq, mul_eq_comp, entry_comp,
      ← TruthVal.one_le_iff_toProp]
    constructor
    · intro h
      by_contra hne
      push Not at hne
      have hle : ∀ b : A, Y.entry c b * X.entry b a = ⊥ := fun b ↦ by
        cases hb : X.entry b a with | mk bx => cases hc : Y.entry c b with | mk by_ =>
        cases bx <;> cases by_
        · rfl
        · rfl
        · rfl
        · exact absurd (by simp [hc] : (1 : TruthVal) ≤ Y.entry c b)
            (hne b (by simp [hb]))
      have hsup : (⨆ b : A, Y.entry c b * X.entry b a) = ⊥ := by
        simp [hle]
      rw [hsup] at h
      exact absurd h (by decide)
    · rintro ⟨b, hx, hy⟩
      have h1 : 1 ≤ Y.entry c b * X.entry b a := by
        cases hb : X.entry b a with | mk bx => cases hc : Y.entry c b with | mk by_ =>
        rw [hb] at hx
        rw [hc] at hy
        cases bx <;> cases by_ <;> simp_all
      exact h1.trans (le_iSup (fun b ↦ Y.entry c b * X.entry b a) b)

/-- Order isomorphism `QMat TruthVal A A ≃o BinRel A`. -/
def truthMatOrderIsoBinRel (A : Type*) : QMat TruthVal A A ≃o BinRel A where
  toEquiv := (truthMatMulEquivBinRel A).toEquiv
  map_rel_iff' {X Y} := by
    simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, BinRel.le_iff, le_iff]
    change (∀ p : A × A, p ∈ {(a, a') | (X.entry a' a).toProp} →
      p ∈ {(a, a') | (Y.entry a' a).toProp}) ↔ ∀ a' a, X.entry a' a ≤ Y.entry a' a
    simp only [Prod.forall, Set.mem_ofPred_eq, ← TruthVal.one_le_iff_toProp]
    constructor
    · intro h a' a
      cases hx : X.entry a' a with | mk bx => cases hy : Y.entry a' a with | mk by_ =>
      cases bx <;> cases by_
      · rfl
      · exact Bool.false_le true
      · have hle := h a a' (by simp [hx])
        rw [hy] at hle
        exact absurd hle (by decide)
      · rfl
    · intro h a a' hx
      exact hx.trans (h a' a)

end TruthValBinRelBridge

section LegendreFenchelExample

/-- The Euclidean inner-product pairing `⟨p, v⟩` on `EuclideanSpace ℝ (Fin n)` viewed as an
`RMin`-matrix `EuclideanSpace ℝ (Fin n) ⇸ EuclideanSpace ℝ (Fin n)`. -/
def euclideanPairingMat (n : ℕ) :
    QMat RMin (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  ⟨fun p v ↦ ⟨((inner ℝ v p : ℝ) : EReal)⟩⟩

/-- Convert `f : E → EReal` to a row vector `E ⇸ 1` over `RMin`. -/
def rowOfEReal {E : Type*} (f : E → EReal) : QMat RMin E Unit :=
  ⟨fun _ v ↦ ⟨f v⟩⟩

/-- Convert `g : F → EReal` to a column vector `1 ⇸ F` over `RMin`. -/
def colOfEReal {F : Type*} (g : F → EReal) : QMat RMin Unit F :=
  ⟨fun p _ ↦ ⟨g p⟩⟩

/-- For any `f : EuclideanSpace ℝ (Fin n) → EReal`, its Legendre–Fenchel conjugate `f⋆` equals
the `RMin`-matrix right extension `⟨-, -⟩ ↙ f`. -/
theorem fenchelConjugate_eq_rightExt (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → EReal)
    (p : EuclideanSpace ℝ (Fin n)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f p =
      (((euclideanPairingMat n).rightExt (rowOfEReal f)).entry p ()).toEReal := by
  rw [TauCeti.fenchelConjugate_apply, entry_rightExt]
  simp only [innerₗ_apply_apply]
  have hinf : (⨅ v : EuclideanSpace ℝ (Fin n),
      (rowOfEReal f).entry () v ⇨ₗ (euclideanPairingMat n).entry p v).toEReal =
      ⨆ v : EuclideanSpace ℝ (Fin n),
        ((rowOfEReal f).entry () v ⇨ₗ (euclideanPairingMat n).entry p v).toEReal := by
    rw [iInf, RMin.toEReal_sInf]
    apply le_antisymm
    · refine sSup_le ?_
      rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      exact le_iSup
        (fun v ↦ ((rowOfEReal f).entry () v ⇨ₗ (euclideanPairingMat n).entry p v).toEReal) v
    · refine iSup_le fun v ↦ le_sSup ?_
      exact ⟨(rowOfEReal f).entry () v ⇨ₗ (euclideanPairingMat n).entry p v, ⟨v, rfl⟩, rfl⟩
  rw [hinf]
  refine iSup_congr fun v ↦ ?_
  rw [leftMulResiduation_eq_rightMulResiduation]
  change ((inner ℝ v p : ℝ) : EReal) - f v =
    (⟨f v⟩ ⇨ᵣ (⟨((inner ℝ v p : ℝ) : EReal)⟩ : RMin)).toEReal
  rw [RMin.rightMulResiduation_coe_right]

/-- For any `g : EuclideanSpace ℝ (Fin n) → EReal`, its Legendre–Fenchel conjugate `g⋆` equals
the `RMin`-matrix right lifting `g ↘ ⟨-, -⟩`. -/
theorem fenchelConjugate_eq_rightLift (n : ℕ) (g : EuclideanSpace ℝ (Fin n) → EReal)
    (v : EuclideanSpace ℝ (Fin n)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) g v =
      (((colOfEReal g).rightLift (euclideanPairingMat n)).entry () v).toEReal := by
  rw [TauCeti.fenchelConjugate_apply, entry_rightLift]
  simp only [innerₗ_apply_apply]
  have hinf : (⨅ p : EuclideanSpace ℝ (Fin n),
      (colOfEReal g).entry p () ⇨ᵣ (euclideanPairingMat n).entry p v).toEReal =
      ⨆ p : EuclideanSpace ℝ (Fin n),
        ((colOfEReal g).entry p () ⇨ᵣ (euclideanPairingMat n).entry p v).toEReal := by
    rw [iInf, RMin.toEReal_sInf]
    apply le_antisymm
    · refine sSup_le ?_
      rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
      exact le_iSup
        (fun p ↦ ((colOfEReal g).entry p () ⇨ᵣ (euclideanPairingMat n).entry p v).toEReal) p
    · refine iSup_le fun p ↦ le_sSup ?_
      exact ⟨(colOfEReal g).entry p () ⇨ᵣ (euclideanPairingMat n).entry p v, ⟨p, rfl⟩, rfl⟩
  rw [hinf]
  refine iSup_congr fun p ↦ ?_
  change ((inner ℝ p v : ℝ) : EReal) - g p =
    (⟨g p⟩ ⇨ᵣ (⟨((inner ℝ v p : ℝ) : EReal)⟩ : RMin)).toEReal
  rw [RMin.rightMulResiduation_coe_right, real_inner_comm]

/-- For any `f : EuclideanSpace ℝ (Fin n) → EReal`, the Legendre–Fenchel biconjugate `(f⋆)⋆` is
the greatest lower-semicontinuous convex function below `f` that either never attains `⊥` or is
identically `⊥`. -/
theorem fenchelBiconjugate_isGreatest_lsc_convex_below (n : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → EReal) :
    IsGreatest
      {h : EuclideanSpace ℝ (Fin n) → EReal |
        h ≤ f ∧ Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | h p.1 ≤ p.2} ∧
        LowerSemicontinuous h ∧ ((∀ x, h x ≠ ⊥) ∨ h = ⊥)}
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f)) := by
  have hB : ∀ ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ, ∃ y, ∀ x,
      innerₗ (EuclideanSpace ℝ (Fin n)) x y = ℓ x := fun ℓ ↦
    ⟨(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ, fun x ↦ by
      rw [innerₗ_apply_apply, real_inner_comm, InnerProductSpace.toDual_symm_apply]⟩
  have hBc : ∀ y : EuclideanSpace ℝ (Fin n),
      Continuous fun x ↦ innerₗ (EuclideanSpace ℝ (Fin n)) x y := fun y ↦
    (continuous_id.inner continuous_const).congr fun x ↦ (innerₗ_apply_apply x y).symm
  have hflip : (innerₗ (EuclideanSpace ℝ (Fin n))).flip = innerₗ (EuclideanSpace ℝ (Fin n)) := by
    ext x y
    exact real_inner_comm x y
  have hle : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f) ≤ f := by
    have h0 := TauCeti.fenchelConjugate_flip_fenchelConjugate_le
      (B := innerₗ (EuclideanSpace ℝ (Fin n))) f
    rwa [hflip] at h0
  have hfix : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
          (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f))) =
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f) := by
    have h0 := TauCeti.fenchelConjugate_fenchelConjugate_flip_fenchelConjugate
      (B := innerₗ (EuclideanSpace ℝ (Fin n)))
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f)
    rw [hflip] at h0
    exact h0
  have hiff_bi := TauCeti.fenchelConjugate_flip_fenchelConjugate_eq_iff hB hBc
    (f := TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f))
  rw [hflip] at hiff_bi
  obtain ⟨hcvx, hlsc, hbot⟩ := hiff_bi.mp hfix
  refine ⟨⟨hle, hcvx, hlsc, hbot⟩, ?_⟩
  rintro h ⟨hhf, hhcvx, hhlsc, hhbot⟩
  have hiff_h := TauCeti.fenchelConjugate_flip_fenchelConjugate_eq_iff hB hBc (f := h)
  rw [hflip] at hiff_h
  have hhfix := hiff_h.mpr ⟨hhcvx, hhlsc, hhbot⟩
  rw [← hhfix]
  exact TauCeti.fenchelConjugate_antitone (innerₗ (EuclideanSpace ℝ (Fin n)))
    (TauCeti.fenchelConjugate_antitone (innerₗ (EuclideanSpace ℝ (Fin n))) hhf)

/-- Spike function `f(0) = 1`, `f(x) = 0` (`x ≠ 0`) on `ℝ¹`, witnessing that `(f⋆)⋆` does not in
general lie above `f` in the pointwise order `≤`. -/
def lfCounterSpike (x : EuclideanSpace ℝ (Fin 1)) : EReal :=
  if x = 0 then 1 else 0

/-- `lfCounterSpike` is not pointwise below its Legendre–Fenchel biconjugate. -/
theorem not_lfCounterSpike_le_biconjugate :
    ¬ (lfCounterSpike ≤ TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1))) lfCounterSpike)) := by
  intro h
  have h0 := h 0
  have hnz : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) ≠ 0 := by
    intro heq
    have := congrArg (fun v ↦ v 0) heq
    simp at this
  have hconj_nonneg : ∀ p : EuclideanSpace ℝ (Fin 1), (0 : EReal) ≤
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1))) lfCounterSpike p := by
    intro p
    by_cases hp : 0 ≤ p 0
    · have hle : ((inner ℝ (EuclideanSpace.single 0 (1 : ℝ)) p : ℝ) : EReal) -
          lfCounterSpike (EuclideanSpace.single 0 (1 : ℝ)) ≤
          TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1))) lfCounterSpike p :=
        TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1))) lfCounterSpike
          (EuclideanSpace.single 0 (1 : ℝ)) p
      have hval : (0 : EReal) ≤ ((inner ℝ (EuclideanSpace.single 0 (1 : ℝ)) p : ℝ) : EReal) -
          lfCounterSpike (EuclideanSpace.single 0 (1 : ℝ)) := by
        simp [lfCounterSpike, hnz, EuclideanSpace.inner_single_left, hp]
      exact hval.trans hle
    · have hnz' : (EuclideanSpace.single 0 (-1 : ℝ) : EuclideanSpace ℝ (Fin 1)) ≠ 0 := by
        intro heq
        have := congrArg (fun v ↦ v 0) heq
        simp at this
      have hle : ((inner ℝ (EuclideanSpace.single 0 (-1 : ℝ)) p : ℝ) : EReal) -
          lfCounterSpike (EuclideanSpace.single 0 (-1 : ℝ)) ≤
          TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1))) lfCounterSpike p :=
        TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1))) lfCounterSpike
          (EuclideanSpace.single 0 (-1 : ℝ)) p
      have hval : (0 : EReal) ≤ ((inner ℝ (EuclideanSpace.single 0 (-1 : ℝ)) p : ℝ) : EReal) -
          lfCounterSpike (EuclideanSpace.single 0 (-1 : ℝ)) := by
        simp only [lfCounterSpike, hnz', ↓reduceIte, sub_zero, EReal.coe_nonneg,
          EuclideanSpace.inner_single_left, starRingEnd_apply, star_neg, star_one, neg_mul,
          one_mul]
        linarith
      exact hval.trans hle
  have hbi : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1))) lfCounterSpike) 0 ≤
      (0 : EReal) := by
    refine TauCeti.fenchelConjugate_le _ fun p ↦ ?_
    simp only [innerₗ_apply_apply, inner_zero_right, EReal.coe_zero, zero_sub]
    simpa using EReal.neg_le_neg_iff.mpr (hconj_nonneg p)
  have hlt : (0 : EReal) < lfCounterSpike 0 := by simp [lfCounterSpike]
  exact absurd (hlt.trans_le (h0.trans hbi)) (lt_irrefl 0)

/-- Function `f(0) = ⊥`, `f(x) = ⊤` (`x ≠ 0`) on `ℝ¹`, which is lower semicontinuous and convex
yet satisfies `(f⋆)⋆ = ⊥ ≠ f`. -/
def lfCounterBotPoint (x : EuclideanSpace ℝ (Fin 1)) : EReal :=
  if x = 0 then ⊥ else ⊤

/-- `lfCounterBotPoint` has convex real epigraph. -/
theorem lfCounterBotPoint_convex :
    Convex ℝ {p : EuclideanSpace ℝ (Fin 1) × ℝ | lfCounterBotPoint p.1 ≤ p.2} := by
  have heq : {p : EuclideanSpace ℝ (Fin 1) × ℝ | lfCounterBotPoint p.1 ≤ p.2} =
      {p : EuclideanSpace ℝ (Fin 1) × ℝ | p.1 = 0} := by
    ext ⟨x, r⟩
    simp only [Set.mem_ofPred_eq, lfCounterBotPoint]
    by_cases hx : x = 0 <;> simp [hx]
  rw [heq]
  exact (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) ℝ).ker.convex

/-- `lfCounterBotPoint` is lower semicontinuous. -/
theorem lfCounterBotPoint_lowerSemicontinuous : LowerSemicontinuous lfCounterBotPoint := by
  intro x a ha
  have hne : a ≠ ⊤ := ne_top_of_lt ha
  have hx : x ≠ 0 := by
    intro h0
    simp [lfCounterBotPoint, h0] at ha
  have hopen : IsOpen ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 1))) := isClosed_singleton.isOpen_compl
  filter_upwards [hopen.mem_nhds hx] with y hy
  simp [lfCounterBotPoint, show y ≠ 0 from hy, lt_top_iff_ne_top.mpr hne]

/-- `(lfCounterBotPoint⋆)⋆` is identically `⊥`, hence strictly below `lfCounterBotPoint` at
nonzero points. -/
theorem lfCounterBotPoint_biconjugate_ne :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1))) lfCounterBotPoint) ≠
      lfCounterBotPoint := by
  intro h
  have hbot : lfCounterBotPoint 0 = ⊥ := by simp [lfCounterBotPoint]
  have hconj : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1))) lfCounterBotPoint = ⊤ :=
    funext (TauCeti.fenchelConjugate_eq_top_of_eq_bot (innerₗ _) hbot)
  have hbi : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1))) lfCounterBotPoint)
      (EuclideanSpace.single 0 1) = ⊥ := by
    rw [hconj, TauCeti.fenchelConjugate_top]
  have htop : lfCounterBotPoint (EuclideanSpace.single 0 1) = ⊤ := by
    simp only [lfCounterBotPoint, ite_eq_right_iff]
    intro h0
    have := congrArg (fun v ↦ v 0) h0
    simp at this
  rw [h, htop] at hbi
  exact absurd hbi (by simp)

end LegendreFenchelExample

end QMat

end Papers.arxiv_1909_07620
