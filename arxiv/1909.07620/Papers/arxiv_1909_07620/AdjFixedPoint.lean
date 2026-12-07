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

public import Mathlib.Order.CompleteLattice.Defs
public import Mathlib.Order.GaloisConnection.Defs

import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.GaloisConnection.Basic

/-!
# Fixed Points of Poset Adjunctions

This module develops the poset `AdjFixedPoint f u` (`\mathcal{F}ix(f \dashv u)`) of fixed points
of a Galois connection `f ⊣ u` between partially ordered sets `L` and `L'`, proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_1909_07620.AdjFixedPoint`: fixed-point pairs `(l, l')` with `f l = l'` and
  `u l' = l`.
- `Papers.arxiv_1909_07620.AdjFixedPoint.instPartialOrder`: canonical partial order induced
  equivalently by either projection.
- `Papers.arxiv_1909_07620.AdjFixedPoint.leftMk`, `rightMk`,
  `galoisConnection_leftMk_fst`, `galoisConnection_snd_rightMk`: the adjoints `g ⊣ π₁` and
  `π₂ ⊣ v`.
- `Papers.arxiv_1909_07620.AdjFixedPoint.range_fst`, `range_snd`: images of the projections.
- `Papers.arxiv_1909_07620.AdjFixedPoint.isGLB_iff_isGLB_fst`, `isLUB_iff_isLUB_snd`:
  characterization and explicit formulas for arbitrary infima and suprema.
- `Papers.arxiv_1909_07620.AdjFixedPoint.completeLatticeOfLeft`, `completeLatticeOfRight`:
  complete-lattice structures whenever either `L` or `L'` is a complete lattice.

## Source correspondence

Formalizes the abstract adjunction fixed-point construction in Section 4 (`sec:Isbell_hull`,
lines 909–960 of `0paper.tex`) of Soichiro Fujii, *Enriched categories and tropical mathematics*,
`arXiv:1909.07620v2`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1909_07620

/-- The type of fixed points of an adjunction `f ⊣ u` between posets `L` and `L'`, consisting of
pairs `(fst, snd)` with `f fst = snd` and `u snd = fst`. -/
@[ext]
structure AdjFixedPoint {L L' : Type*} (f : L → L') (u : L' → L) where
  /-- First component in `L`. -/
  fst : L
  /-- Second component in `L'`. -/
  snd : L'
  /-- Compatibility condition `f fst = snd`. -/
  eq_left : f fst = snd
  /-- Compatibility condition `u snd = fst`. -/
  eq_right : u snd = fst

namespace AdjFixedPoint

section Injectivity

variable {L L' : Type*} {f : L → L'} {u : L' → L}

/-- The first projection `π₁ : Fix(f ⊣ u) → L` is injective. -/
theorem fst_injective : Function.Injective (fst (f := f) (u := u)) := by
  intro x y h
  ext
  · exact h
  · rw [← x.eq_left, ← y.eq_left, h]

/-- The second projection `π₂ : Fix(f ⊣ u) → L'` is injective. -/
theorem snd_injective : Function.Injective (snd (f := f) (u := u)) := by
  intro x y h
  ext
  · rw [← x.eq_right, ← y.eq_right, h]
  · exact h

end Injectivity

section PartialOrderLeft

variable {L L' : Type*} [PartialOrder L] {f : L → L'} {u : L' → L}

/-- Partial order on `AdjFixedPoint f u` induced by the first projection. -/
instance instPartialOrder : PartialOrder (AdjFixedPoint f u) :=
  PartialOrder.lift fst fst_injective

/-- Characterization of `≤` on `AdjFixedPoint f u` via the first projection. -/
@[simp, grind =]
theorem le_iff_fst {x y : AdjFixedPoint f u} : x ≤ y ↔ x.fst ≤ y.fst :=
  Iff.rfl

/-- First projection `π₁ : Fix(f ⊣ u) →o L` bundled as an order homomorphism. -/
def fstOrderHom : AdjFixedPoint f u →o L where
  toFun := fst
  monotone' _ _ h := h

/-- Definitional formula for `AdjFixedPoint.fstOrderHom`. -/
theorem fstOrderHom_def :
    (fstOrderHom (f := f) (u := u) : AdjFixedPoint f u →o L) = ⟨fst, fun _ _ h ↦ h⟩ := rfl

/-- Evaluation of `AdjFixedPoint.fstOrderHom`. -/
@[simp, grind =]
theorem fstOrderHom_apply (x : AdjFixedPoint f u) : fstOrderHom x = x.fst := rfl

end PartialOrderLeft

section PartialOrder

variable {L L' : Type*} [PartialOrder L] [PartialOrder L'] {f : L → L'} {u : L' → L}

/-- Characterization of `≤` on `AdjFixedPoint f u` via the second projection. -/
theorem le_iff_snd (gc : GaloisConnection f u) {x y : AdjFixedPoint f u} :
    x ≤ y ↔ x.snd ≤ y.snd := by
  rw [le_iff_fst]
  calc
    x.fst ≤ y.fst ↔ x.fst ≤ u y.snd := by rw [y.eq_right]
    _ ↔ f x.fst ≤ y.snd := (gc x.fst y.snd).symm
    _ ↔ x.snd ≤ y.snd := by rw [x.eq_left]

/-- Second projection `π₂ : Fix(f ⊣ u) →o L'` bundled as an order homomorphism. -/
def sndOrderHom (gc : GaloisConnection f u) : AdjFixedPoint f u →o L' where
  toFun := snd
  monotone' _ _ h := (le_iff_snd gc).mp h

/-- Evaluation of `AdjFixedPoint.sndOrderHom`. -/
@[simp, grind =]
theorem sndOrderHom_apply (gc : GaloisConnection f u) (x : AdjFixedPoint f u) :
    sndOrderHom gc x = x.snd := rfl

/-- Left adjoint `g : L →o Fix(f ⊣ u)` to `π₁`, mapping `l` to `(u (f l), f l)`. -/
def leftMk (gc : GaloisConnection f u) : L →o AdjFixedPoint f u where
  toFun l := ⟨u (f l), f l, gc.l_u_l_eq_l l, rfl⟩
  monotone' _ _ h := gc.monotone_u (gc.monotone_l h)

/-- First component of `AdjFixedPoint.leftMk`. -/
@[simp, grind =]
theorem leftMk_fst (gc : GaloisConnection f u) (l : L) : (leftMk gc l).fst = u (f l) := rfl

/-- Second component of `AdjFixedPoint.leftMk`. -/
@[simp, grind =]
theorem leftMk_snd (gc : GaloisConnection f u) (l : L) : (leftMk gc l).snd = f l := rfl

/-- Right adjoint `v : L' →o Fix(f ⊣ u)` to `π₂`, mapping `l'` to `(u l', f (u l'))`. -/
def rightMk (gc : GaloisConnection f u) : L' →o AdjFixedPoint f u where
  toFun l' := ⟨u l', f (u l'), rfl, gc.u_l_u_eq_u l'⟩
  monotone' _ _ h := gc.monotone_u h

/-- First component of `AdjFixedPoint.rightMk`. -/
@[simp, grind =]
theorem rightMk_fst (gc : GaloisConnection f u) (l' : L') : (rightMk gc l').fst = u l' := rfl

/-- Second component of `AdjFixedPoint.rightMk`. -/
@[simp, grind =]
theorem rightMk_snd (gc : GaloisConnection f u) (l' : L') :
    (rightMk gc l').snd = f (u l') := rfl

/-- Adjunction `leftMk ⊣ fst` (`g ⊣ π₁`). -/
theorem galoisConnection_leftMk_fst (gc : GaloisConnection f u) :
    GaloisConnection (leftMk gc) (fst (f := f) (u := u)) := fun l x ↦ by
  rw [le_iff_fst, leftMk_fst]
  exact ⟨fun h ↦ (gc.le_u_l l).trans h, fun h ↦
    calc
      u (f l) ≤ u x.snd := gc.monotone_u (gc.l_le (h.trans_eq x.eq_right.symm))
      _ = x.fst := x.eq_right⟩

/-- Adjunction `snd ⊣ rightMk` (`π₂ ⊣ v`). -/
theorem galoisConnection_snd_rightMk (gc : GaloisConnection f u) :
    GaloisConnection (snd (f := f) (u := u)) (rightMk gc) := fun x l' ↦ by
  rw [le_iff_snd gc, rightMk_snd]
  refine ⟨fun h ↦ x.eq_left.symm.trans_le (gc.monotone_l (gc.le_u (x.eq_left.trans_le h))),
    fun h ↦ h.trans (gc.l_u_le l')⟩

/-- The image of the first projection `π₁` coincides with the image of `u`. -/
theorem range_fst (gc : GaloisConnection f u) :
    Set.range (fst (f := f) (u := u)) = Set.range u := by
  ext l
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x.snd, hx ▸ x.eq_right⟩, fun ⟨l', hl'⟩ ↦ ?_⟩
  refine ⟨rightMk gc l', ?_⟩
  simpa using hl'

/-- The image of the second projection `π₂` coincides with the image of `f`. -/
theorem range_snd (gc : GaloisConnection f u) :
    Set.range (snd (f := f) (u := u)) = Set.range f := by
  ext l'
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x.fst, hx ▸ x.eq_left⟩, fun ⟨l, hl⟩ ↦ ?_⟩
  refine ⟨leftMk gc l, ?_⟩
  simpa using hl

/-- Explicit formula for the infimum in `Fix(f ⊣ u)` from an infimum in `L`. -/
theorem isGLB_of_isGLB_fst (gc : GaloisConnection f u) {S : Set (AdjFixedPoint f u)} {a : L}
    (ha : IsGLB (fst '' S) a) :
    ∃ (hfa : u (f a) = a), IsGLB S ⟨a, f a, rfl, hfa⟩ := by
  have hfa : u (f a) = a := by
    refine le_antisymm (ha.2 ?_) (gc.le_u_l a)
    rintro _ ⟨x, hx, rfl⟩
    have hax : a ≤ u x.snd := (ha.1 ⟨x, hx, rfl⟩).trans_eq x.eq_right.symm
    exact (gc.monotone_u (gc.l_le hax)).trans_eq x.eq_right
  exact ⟨hfa, fun x hx ↦ ha.1 ⟨x, hx, rfl⟩, fun y hy ↦ ha.2 fun _ ⟨x, hx, h⟩ ↦ h ▸ hy hx⟩

/-- A family in `Fix(f ⊣ u)` has an infimum iff its first projections have an infimum in `L`,
given explicitly by `(⋀ lᵢ, f (⋀ lᵢ))`. -/
theorem isGLB_iff_isGLB_fst (gc : GaloisConnection f u) (S : Set (AdjFixedPoint f u)) :
    (∃ p : AdjFixedPoint f u, IsGLB S p) ↔ ∃ a : L, IsGLB (fst '' S) a := by
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨p.fst, ?_⟩, fun ⟨a, ha⟩ ↦ ?_⟩
  · refine ⟨fun l hl ↦ ?_, fun a ha ↦ ?_⟩
    · rcases hl with ⟨x, hx, rfl⟩
      exact hp.1 hx
    · have hle : leftMk gc a ≤ p :=
        hp.2 fun x hx ↦ (galoisConnection_leftMk_fst gc a x).mpr (ha ⟨x, hx, rfl⟩)
      exact (gc.le_u_l a).trans hle
  · obtain ⟨hfa, hg⟩ := isGLB_of_isGLB_fst gc ha
    exact ⟨⟨a, f a, rfl, hfa⟩, hg⟩

/-- When `p` is the infimum of `S` in `Fix(f ⊣ u)`, `p.fst` is the infimum of `fst '' S` in `L`. -/
theorem isGLB_fst_of_isGLB (gc : GaloisConnection f u) {S : Set (AdjFixedPoint f u)}
    {p : AdjFixedPoint f u} (hp : IsGLB S p) : IsGLB (fst '' S) p.fst := by
  refine ⟨fun _ ⟨x, hx, h⟩ ↦ h ▸ hp.1 hx, fun a ha ↦ ?_⟩
  exact (gc.le_u_l a).trans
    (hp.2 fun x hx ↦ (galoisConnection_leftMk_fst gc a x).mpr (ha ⟨x, hx, rfl⟩))

/-- Explicit formula for the supremum in `Fix(f ⊣ u)` from a supremum in `L'`. -/
theorem isLUB_of_isLUB_snd (gc : GaloisConnection f u) {S : Set (AdjFixedPoint f u)} {b : L'}
    (hb : IsLUB (snd '' S) b) :
    ∃ (hfb : f (u b) = b), IsLUB S ⟨u b, b, hfb, rfl⟩ := by
  have hfb : f (u b) = b := by
    refine le_antisymm (gc.l_u_le b) (hb.2 ?_)
    rintro _ ⟨x, hx, rfl⟩
    have hxb : f x.fst ≤ b := x.eq_left.trans_le (hb.1 ⟨x, hx, rfl⟩)
    exact x.eq_left.symm.trans_le (gc.monotone_l (gc.le_u hxb))
  exact ⟨hfb, fun x hx ↦ (le_iff_snd gc).mpr (hb.1 ⟨x, hx, rfl⟩),
    fun y hy ↦ (le_iff_snd gc).mpr (hb.2 fun _ ⟨x, hx, h⟩ ↦ h ▸ (le_iff_snd gc).mp (hy hx))⟩

/-- A family in `Fix(f ⊣ u)` has a supremum iff its second projections have a supremum in `L'`,
given explicitly by `(u (⋁ l'ᵢ), ⋁ l'ᵢ)`. -/
theorem isLUB_iff_isLUB_snd (gc : GaloisConnection f u) (S : Set (AdjFixedPoint f u)) :
    (∃ p : AdjFixedPoint f u, IsLUB S p) ↔ ∃ b : L', IsLUB (snd '' S) b := by
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨p.snd, ?_⟩, fun ⟨b, hb⟩ ↦ ?_⟩
  · refine ⟨fun _ ⟨x, hx, h⟩ ↦ h ▸ (le_iff_snd gc).mp (hp.1 hx), fun b hb ↦ ?_⟩
    have hle : p ≤ rightMk gc b :=
      hp.2 fun x hx ↦ (galoisConnection_snd_rightMk gc x b).mp (hb ⟨x, hx, rfl⟩)
    exact ((le_iff_snd gc).mp hle).trans (gc.l_u_le b)
  · obtain ⟨hfb, hl⟩ := isLUB_of_isLUB_snd gc hb
    exact ⟨⟨u b, b, hfb, rfl⟩, hl⟩

/-- When `p` is the supremum of `S` in `Fix(f ⊣ u)`, `p.snd` is the supremum of `snd '' S` in
`L'`. -/
theorem isLUB_snd_of_isLUB (gc : GaloisConnection f u) {S : Set (AdjFixedPoint f u)}
    {p : AdjFixedPoint f u} (hp : IsLUB S p) : IsLUB (snd '' S) p.snd := by
  refine ⟨fun _ ⟨x, hx, h⟩ ↦ h ▸ (le_iff_snd gc).mp (hp.1 hx), fun b hb ↦ ?_⟩
  exact ((le_iff_snd gc).mp (hp.2 fun x hx ↦
    (galoisConnection_snd_rightMk gc x b).mp (hb ⟨x, hx, rfl⟩))).trans (gc.l_u_le b)

end PartialOrder

section CompleteLeft

variable {L L' : Type*} [CompleteLattice L] [PartialOrder L'] {f : L → L'} {u : L' → L}

/-- Complete-lattice structure on `AdjFixedPoint f u` induced when `L` is a complete lattice. -/
@[instance_reducible]
noncomputable def completeLatticeOfLeft (gc : GaloisConnection f u) :
    CompleteLattice (AdjFixedPoint f u) :=
  let instInf : InfSet (AdjFixedPoint f u) :=
    ⟨fun S ↦
      ⟨sInf (fst '' S), f (sInf (fst '' S)), rfl,
        (isGLB_of_isGLB_fst gc (isGLB_sInf (fst '' S))).choose⟩⟩
  @completeLatticeOfInf (AdjFixedPoint f u) instPartialOrder instInf fun S ↦
    (isGLB_of_isGLB_fst gc (isGLB_sInf (fst '' S))).choose_spec

/-- In `completeLatticeOfLeft gc`, `sInf S` has first component `sInf (fst '' S)`. -/
theorem completeLatticeOfLeft_sInf_fst (gc : GaloisConnection f u)
    (S : Set (AdjFixedPoint f u)) :
    (@sInf _ (completeLatticeOfLeft gc).toInfSet S).fst = sInf (fst '' S) := rfl

/-- In `completeLatticeOfLeft gc`, `sInf S` has second component `f (sInf (fst '' S))`. -/
theorem completeLatticeOfLeft_sInf_snd (gc : GaloisConnection f u)
    (S : Set (AdjFixedPoint f u)) :
    (@sInf _ (completeLatticeOfLeft gc).toInfSet S).snd = f (sInf (fst '' S)) := rfl

end CompleteLeft

section CompleteRight

variable {L L' : Type*} [PartialOrder L] [CompleteLattice L'] {f : L → L'} {u : L' → L}

/-- Complete-lattice structure on `AdjFixedPoint f u` induced when `L'` is a complete lattice. -/
@[instance_reducible]
noncomputable def completeLatticeOfRight (gc : GaloisConnection f u) :
    CompleteLattice (AdjFixedPoint f u) :=
  let instSup : SupSet (AdjFixedPoint f u) :=
    ⟨fun S ↦
      ⟨u (sSup (snd '' S)), sSup (snd '' S),
        (isLUB_of_isLUB_snd gc (isLUB_sSup (snd '' S))).choose, rfl⟩⟩
  @completeLatticeOfSup (AdjFixedPoint f u) instPartialOrder instSup fun S ↦
    (isLUB_of_isLUB_snd gc (isLUB_sSup (snd '' S))).choose_spec

/-- In `completeLatticeOfRight gc`, `sSup S` has first component `u (sSup (snd '' S))`. -/
theorem completeLatticeOfRight_sSup_fst (gc : GaloisConnection f u)
    (S : Set (AdjFixedPoint f u)) :
    (@sSup _ (completeLatticeOfRight gc).toSupSet S).fst = u (sSup (snd '' S)) := rfl

/-- In `completeLatticeOfRight gc`, `sSup S` has second component `sSup (snd '' S)`. -/
theorem completeLatticeOfRight_sSup_snd (gc : GaloisConnection f u)
    (S : Set (AdjFixedPoint f u)) :
    (@sSup _ (completeLatticeOfRight gc).toSupSet S).snd = sSup (snd '' S) := rfl

end CompleteRight

end AdjFixedPoint

end Papers.arxiv_1909_07620
