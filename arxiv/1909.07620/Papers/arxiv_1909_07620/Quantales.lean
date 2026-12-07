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

public import PaperLib.Algebra.Order.InvolutiveQuantale
public import Mathlib.Algebra.Order.Quantale
public import Mathlib.Data.EReal.Operations
public import Mathlib.Order.CompleteLattice.Basic
public import TauCeti.Data.EReal.Quantale

import Mathlib.Order.GaloisConnection.Basic

/-!
# Quantales, Adjoint Functor Theorem, and Extended Real Tropical Quantales

This module develops the core quantale theory and the extended-real max-plus and min-plus
quantales from Section 2 of Soichiro Fujii, *Enriched categories and tropical mathematics*,
`arXiv:1909.07620v2`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1909_07620.semilatticeSupOfIdempotentAddCommMonoid`: natural join-semilattice
  order `x ≤ y ↔ x + y = y` with bottom `0` on an additively idempotent commutative monoid.
- `Papers.arxiv_1909_07620.map_sSup_iff_exists_galoisConnection_poset`,
  `existsUnique_galoisConnection_right_poset`, `galoisConnection_left_unique`: the poset adjoint
  functor theorem and uniqueness of adjoints.
- `Papers.arxiv_1909_07620.residual_adjointness`, `galoisConnection_mul_right_leftResid`,
  `galoisConnection_mul_left_rightResid`, `galoisConnection_leftResid_rightResid`,
  `leftMulResiduation_eq_rightMulResiduation`: the three fundamental quantale residuation
  adjunctions.
- `Papers.arxiv_1909_07620.idempotentSemifield_eq_zero_or_one`: triviality of idempotent
  semifields admitting a top element.
- `Papers.arxiv_1909_07620.RMax`: the max-plus quantale `([-∞, ∞], ≤, 0, +)`, its operation
  tables, and its uniqueness among supremum-preserving extensions of real addition.
- `Papers.arxiv_1909_07620.RMin`: the min-plus quantale `([-∞, ∞], ≥, 0, +)` and its order and
  multiplicative isomorphism `x ↦ -x` with `RMax`.

## Source correspondence

Formalizes Section 2 (`sec:quantale`, lines 230–427 of `0paper.tex`) of `arXiv:1909.07620v2`:
`def:quantale`, the idempotent-semiring order remark, `prop:adj_funct_thm`,
`eqn:residual_adjointness`, the three residuation adjunction diagrams, the max-plus quantale
(`table:max_plus`) and idempotent semifield remark, and the min-plus quantale.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1909_07620

/-- Identify `OrderDual.toDual (sInf (f '' S))` with `⨆ a ∈ S, OrderDual.toDual (f a)`. -/
theorem dual_sInf_image_eq {α β : Type*} [CompleteLattice β] (f : α → β) (S : Set α) :
    OrderDual.toDual (sInf (f '' S)) = ⨆ a ∈ S, OrderDual.toDual (f a) :=
  le_antisymm
    (le_sInf fun _ ⟨a, ha, h⟩ ↦ h ▸ by
      change OrderDual.toDual (f a) ≤ ⨆ b ∈ S, OrderDual.toDual (f b)
      exact le_iSup₂ (f := fun b (_ : b ∈ S) ↦ OrderDual.toDual (f b)) a ha)
    (iSup₂_le fun a ha ↦ (sInf_le ⟨a, ha, rfl⟩ : sInf (f '' S) ≤ f a))

/-- Identify `OrderDual.toDual (sSup (f '' S))` with `⨅ a ∈ S, OrderDual.toDual (f a)`. -/
theorem dual_sSup_image_eq {α β : Type*} [CompleteLattice β] (f : α → β) (S : Set α) :
    OrderDual.toDual (sSup (f '' S)) = ⨅ a ∈ S, OrderDual.toDual (f a) :=
  le_antisymm
    (le_iInf₂ fun a ha ↦ (le_sSup ⟨a, ha, rfl⟩ : f a ≤ sSup (f '' S)))
    (sSup_le fun _ ⟨a, ha, h⟩ ↦ h ▸ by
      change ⨅ b ∈ S, OrderDual.toDual (f b) ≤ OrderDual.toDual (f a)
      exact iInf₂_le (f := fun b (_ : b ∈ S) ↦ OrderDual.toDual (f b)) a ha)

section IdempotentSemiringOrder

/-- An additively idempotent commutative monoid `(Q, 0, +)` induces a join-semilattice order
`x ≤ y ↔ x + y = y` with binary supremum `+` and least element `0`. -/
@[instance_reducible]
def semilatticeSupOfIdempotentAddCommMonoid {Q : Type*} [AddCommMonoid Q]
    (hidem : ∀ x : Q, x + x = x) : SemilatticeSup Q where
  le x y := x + y = y
  lt x y := x + y = y ∧ ¬ (y + x = x)
  le_refl := hidem
  le_trans a b c hab hbc := by
    calc
      a + c = a + (b + c) := by rw [hbc]
      _ = (a + b) + c := (add_assoc a b c).symm
      _ = b + c := by rw [hab]
      _ = c := hbc
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm a b hab hba := by
    calc
      a = b + a := hba.symm
      _ = a + b := add_comm b a
      _ = b := hab
  sup := (· + ·)
  le_sup_left a b := by rw [← add_assoc, hidem]
  le_sup_right a b := by rw [add_comm a b, ← add_assoc, hidem, add_comm]
  sup_le a b c hac hbc := by rw [add_assoc, hbc, hac]

/-- In the join-semilattice induced by an idempotent commutative monoid, `0` is the least
element. -/
theorem zero_le_of_idempotentAddCommMonoid {Q : Type*} [AddCommMonoid Q]
    (hidem : ∀ x : Q, x + x = x) (x : Q) :
    @LE.le Q (semilatticeSupOfIdempotentAddCommMonoid hidem).toLE 0 x :=
  zero_add x

end IdempotentSemiringOrder

section AdjointFunctorTheorem

variable {L P : Type*} [CompleteLattice L] [PartialOrder P]

/-- A function `f : L → P` from a complete lattice `L` to a poset `P` preserves arbitrary suprema
(every `f (sSup S)` is a least upper bound of `f '' S`) if and only if `f` admits a right adjoint
`u : P → L`. -/
theorem map_sSup_iff_exists_galoisConnection_poset {f : L → P} :
    (∀ S : Set L, IsLUB (f '' S) (f (sSup S))) ↔ ∃ u : P → L, GaloisConnection f u := by
  refine ⟨fun hf ↦ ⟨fun p ↦ sSup {l : L | f l ≤ p}, fun l p ↦ ?_⟩, fun ⟨u, gc⟩ S ↦ ?_⟩
  · refine ⟨fun h ↦ le_sSup h, fun h ↦ ?_⟩
    have hmono : Monotone f := fun a b hab ↦ by
      have hlub := hf {a, b}
      have hsup : sSup ({a, b} : Set L) = b := sSup_pair.trans (sup_eq_right.mpr hab)
      rw [hsup] at hlub
      exact hlub.1 (Set.mem_image_of_mem f (Set.mem_insert a {b}))
    have hlub := hf {x : L | f x ≤ p}
    have hub : p ∈ upperBounds (f '' {x : L | f x ≤ p}) := by
      rintro _ ⟨x, hx, rfl⟩
      exact hx
    exact (hmono h).trans (hlub.2 hub)
  · refine ⟨?_, fun p hp ↦ ?_⟩
    · rintro _ ⟨l, hl, rfl⟩
      exact gc.monotone_l (le_sSup hl)
    · rw [gc.le_iff_le]
      exact sSup_le fun l hl ↦ (gc l p).mp (hp (Set.mem_image_of_mem f hl))

/-- Every `sSup`-preserving map from a complete lattice `L` to a poset `P` has a unique right
adjoint. -/
theorem existsUnique_galoisConnection_right_poset {f : L → P}
    (hf : ∀ S : Set L, IsLUB (f '' S) (f (sSup S))) :
    ∃! u : P → L, GaloisConnection f u := by
  obtain ⟨u, gc⟩ := map_sSup_iff_exists_galoisConnection_poset.mp hf
  refine ⟨u, gc, fun u' gc' ↦ funext fun p ↦ le_antisymm ?_ ?_⟩
  · exact (gc _ _).mp ((gc' _ _).mpr le_rfl)
  · exact (gc' _ _).mp ((gc _ _).mpr le_rfl)

/-- The left adjoint in a Galois connection between posets is uniquely determined by its right
adjoint. -/
theorem galoisConnection_left_unique {A B : Type*} [PartialOrder A] [PartialOrder B]
    {f f' : A → B} {u : B → A} (gc : GaloisConnection f u) (gc' : GaloisConnection f' u) :
    f = f' :=
  funext fun a ↦ le_antisymm ((gc _ _).mpr (gc'.le_u_l a)) ((gc' _ _).mpr (gc.le_u_l a))

end AdjointFunctorTheorem

section QuantaleResiduation

open scoped Quantale

/-- Combined residuation equivalence `y ≤ x ⇨ₗ z ↔ y * x ≤ z ↔ x ≤ y ⇨ᵣ z` in any quantale `Q`. -/
theorem residual_adjointness {Q : Type*} [Semigroup Q] [CompleteLattice Q] [IsQuantale Q]
    (x y z : Q) :
    (y ≤ x ⇨ₗ z ↔ y * x ≤ z) ∧ (y * x ≤ z ↔ x ≤ y ⇨ᵣ z) :=
  ⟨Quantale.le_leftMulResiduation_iff, Quantale.le_rightMulResiduation_iff.symm⟩

/-- First residuation adjunction `(· * x) ⊣ (x ⇨ₗ ·)` on any quantale `Q`. -/
theorem galoisConnection_mul_right_leftResid {Q : Type*} [Semigroup Q] [CompleteLattice Q]
    [IsQuantale Q] (x : Q) :
    GaloisConnection (· * x : Q → Q) (fun z ↦ x ⇨ₗ z) :=
  fun _ _ ↦ Quantale.le_leftMulResiduation_iff.symm

/-- Second residuation adjunction `(y * ·) ⊣ (y ⇨ᵣ ·)` on any quantale `Q`. -/
theorem galoisConnection_mul_left_rightResid {Q : Type*} [Semigroup Q] [CompleteLattice Q]
    [IsQuantale Q] (y : Q) :
    GaloisConnection (y * · : Q → Q) (fun z ↦ y ⇨ᵣ z) :=
  fun _ _ ↦ Quantale.le_rightMulResiduation_iff.symm

/-- Third residuation adjunction `(· ⇨ₗ z) ⊣ (· ⇨ᵣ z)` between `Q` and `Qᵒᵈ`. -/
theorem galoisConnection_leftResid_rightResid {Q : Type*} [Semigroup Q] [CompleteLattice Q]
    [IsQuantale Q] (z : Q) :
    GaloisConnection (fun x : Q ↦ OrderDual.toDual (x ⇨ₗ z))
      (fun y : Qᵒᵈ ↦ (OrderDual.ofDual y) ⇨ᵣ z) := fun x y ↦ by
  change OrderDual.ofDual y ≤ x ⇨ₗ z ↔ x ≤ (OrderDual.ofDual y) ⇨ᵣ z
  rw [Quantale.le_leftMulResiduation_iff, Quantale.le_rightMulResiduation_iff]

/-- In a commutative quantale, right extension and right lifting coincide. -/
theorem leftMulResiduation_eq_rightMulResiduation {Q : Type*} [CommSemigroup Q] [CompleteLattice Q]
    [IsQuantale Q] (x z : Q) :
    x ⇨ₗ z = x ⇨ᵣ z :=
  le_antisymm
    (Quantale.le_rightMulResiduation_iff.mpr
      ((mul_comm x (x ⇨ₗ z)).trans_le (Quantale.le_leftMulResiduation_iff.mp le_rfl)))
    (Quantale.le_leftMulResiduation_iff.mpr
      ((mul_comm (x ⇨ᵣ z) x).trans_le (Quantale.le_rightMulResiduation_iff.mp le_rfl)))

end QuantaleResiduation

section IdempotentSemifieldRemark

/-- Any semifield whose natural order `a ≤ b ↔ a + b = b` admits a top element has every element
equal to `0` or `1` (hence is trivial or two-element). -/
theorem idempotentSemifield_eq_zero_or_one {S : Type*} [Semifield S] [PartialOrder S] [OrderTop S]
    (hle : ∀ a b : S, a ≤ b ↔ a + b = b) (a : S) :
    a = 0 ∨ a = 1 := by
  have hmul : ∀ x y z : S, x ≤ y → x * z ≤ y * z := fun x y z hxy ↦ by
    rw [hle] at hxy ⊢
    rw [← add_mul, hxy]
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have htop0 : (⊤ : S) ≠ 0 := by
      intro h0
      have hatop : a ≤ (⊤ : S) := le_top
      rw [h0, hle, add_zero] at hatop
      exact ha hatop
    have hle1 : ∀ x : S, x ≤ 1 := fun x ↦ by
      have h1 : x * (⊤ : S) ≤ ⊤ := le_top
      have h2 := hmul _ _ (⊤ : S)⁻¹ h1
      rwa [mul_assoc, mul_inv_cancel₀ htop0, mul_one] at h2
    have h1a : 1 ≤ a := by
      have h3 := hmul _ _ a (hle1 a⁻¹)
      rwa [inv_mul_cancel₀ ha, one_mul] at h3
    exact le_antisymm (hle1 a) h1a

end IdempotentSemifieldRemark

section RMax

/-- The max-plus quantale `([-∞, ∞], ≤, 0, +)` with `-∞ + ∞ = -∞`. -/
@[ext]
structure RMax where
  /-- Underlying extended real number in `[-∞, ∞]`. -/
  toEReal : EReal

namespace RMax

instance instLE : LE RMax := ⟨fun x y ↦ x.toEReal ≤ y.toEReal⟩
instance instLT : LT RMax := ⟨fun x y ↦ x.toEReal < y.toEReal⟩
instance instMax : Max RMax := ⟨fun x y ↦ ⟨x.toEReal ⊔ y.toEReal⟩⟩
instance instMin : Min RMax := ⟨fun x y ↦ ⟨x.toEReal ⊓ y.toEReal⟩⟩
instance instSupSet : SupSet RMax := ⟨fun S ↦ ⟨sSup (toEReal '' S)⟩⟩
instance instInfSet : InfSet RMax := ⟨fun S ↦ ⟨sInf (toEReal '' S)⟩⟩
instance instTop : Top RMax := ⟨⟨⊤⟩⟩
instance instBot : Bot RMax := ⟨⟨⊥⟩⟩

instance instCompleteLattice : CompleteLattice RMax :=
  Function.Injective.completeLattice RMax.toEReal (fun _ _ ↦ RMax.ext)
    (fun {_ _} ↦ Iff.rfl) (fun {_ _} ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ sSup_image) (fun _ ↦ sInf_image) rfl rfl

/-- Order characterization in `RMax`. -/
@[simp, grind =]
theorem le_iff {x y : RMax} : x ≤ y ↔ x.toEReal ≤ y.toEReal :=
  Iff.rfl

/-- Strict order characterization in `RMax`. -/
@[simp, grind =]
theorem lt_iff {x y : RMax} : x < y ↔ x.toEReal < y.toEReal :=
  Iff.rfl

/-- `sSup` in `RMax` agrees with `sSup (toEReal '' S)`. -/
@[simp, grind =]
theorem toEReal_sSup (S : Set RMax) : (sSup S).toEReal = sSup (toEReal '' S) :=
  rfl

/-- `sInf` in `RMax` agrees with `sInf (toEReal '' S)`. -/
@[simp, grind =]
theorem toEReal_sInf (S : Set RMax) : (sInf S).toEReal = sInf (toEReal '' S) :=
  rfl

/-- `⊥` in `RMax` is `⊥` (`-∞`). -/
@[simp, grind =]
theorem toEReal_bot : (⊥ : RMax).toEReal = ⊥ := rfl

/-- `⊤` in `RMax` is `⊤` (`+∞`). -/
@[simp, grind =]
theorem toEReal_top : (⊤ : RMax).toEReal = ⊤ := rfl

/-- Commutative monoid structure on `RMax` with unit `0` and multiplication `+`. -/
instance instCommMonoid : CommMonoid RMax where
  one := ⟨0⟩
  mul x y := ⟨x.toEReal + y.toEReal⟩
  one_mul x := RMax.ext (zero_add x.toEReal)
  mul_one x := RMax.ext (add_zero x.toEReal)
  mul_assoc x y z := RMax.ext (add_assoc x.toEReal y.toEReal z.toEReal)
  mul_comm x y := RMax.ext (add_comm x.toEReal y.toEReal)

/-- Underlying extended real of `1 : RMax` is `0`. -/
@[simp, grind =]
theorem toEReal_one : (1 : RMax).toEReal = 0 := rfl

/-- Underlying extended real of `x * y` in `RMax` is `x.toEReal + y.toEReal`. -/
@[simp, grind =]
theorem toEReal_mul (x y : RMax) : (x * y).toEReal = x.toEReal + y.toEReal := rfl

private theorem galoisConnection_mul (x : RMax) :
    GaloisConnection (x * ·)
      (fun z : RMax ↦ ⟨AddQuantale.rightAddResiduation x.toEReal z.toEReal⟩) :=
  fun y z ↦ (AddQuantale.rightAddResiduation_le_iff_add_le
    (x := y.toEReal) (y := x.toEReal) (z := z.toEReal)).symm

/-- `RMax` is a quantale. -/
instance instIsQuantale : IsQuantale RMax where
  mul_sSup_distrib x _ := (galoisConnection_mul x).l_sSup
  sSup_mul_distrib S y := by
    rw [mul_comm, (galoisConnection_mul y).l_sSup]
    exact iSup_congr fun x ↦ iSup_congr fun _ ↦ mul_comm y x

open scoped Quantale

/-- Residuation in `RMax` agrees with `AddQuantale.rightAddResiduation` on `EReal`. -/
theorem toEReal_rightMulResiduation (y z : RMax) :
    (y ⇨ᵣ z).toEReal = AddQuantale.rightAddResiduation y.toEReal z.toEReal := by
  have h : y ⇨ᵣ z = ⟨AddQuantale.rightAddResiduation y.toEReal z.toEReal⟩ := by
    apply eq_of_forall_le_iff
    intro x
    rw [Quantale.le_rightMulResiduation_iff]
    exact galoisConnection_mul y x z
  exact congrArg toEReal h

/-- Explicit residuation formula in `RMax`: `y ⇨ᵣ z = if z = ⊤ ∨ y = ⊥ then ⊤ else z - y`. -/
theorem rightMulResiduation_eq (y z : RMax) :
    (y ⇨ᵣ z).toEReal =
      if z.toEReal = ⊤ ∨ y.toEReal = ⊥ then ⊤ else z.toEReal - y.toEReal := by
  rw [toEReal_rightMulResiduation, EReal.rightAddResiduation_eq]

/-- In `RMax`, `⊥ * ⊤ = ⊥` (`-∞ + ∞ = -∞`). -/
theorem bot_mul_top : (⊥ : RMax) * ⊤ = ⊥ :=
  RMax.ext (EReal.bot_add ⊤)

/-- Multiplication of finite real elements in `RMax` is ordinary addition. -/
@[simp]
theorem mk_coe_mul_coe (t s : ℝ) :
    (⟨(t : EReal)⟩ : RMax) * ⟨(s : EReal)⟩ = ⟨((t + s : ℝ) : EReal)⟩ :=
  RMax.ext (EReal.coe_add t s).symm

/-- Residuation of finite real elements in `RMax` is ordinary subtraction. -/
@[simp]
theorem mk_coe_rightMulResiduation_coe (t u : ℝ) :
    ((⟨(t : EReal)⟩ : RMax) ⇨ᵣ ⟨(u : EReal)⟩).toEReal = ((u - t : ℝ) : EReal) := by
  rw [rightMulResiduation_eq]
  simp [EReal.coe_ne_top, EReal.coe_ne_bot, EReal.coe_sub]

/-- Complete `3 × 3` operation table for multiplication `y * x` (`y + x`) in `RMax` across `+∞`,
finite reals, and `-∞`. -/
theorem mul_table (s t : ℝ) :
    (⊤ : RMax) * ⊤ = ⊤ ∧
    (⊤ : RMax) * ⟨(s : EReal)⟩ = ⊤ ∧
    (⊤ : RMax) * ⊥ = ⊥ ∧
    (⟨(t : EReal)⟩ : RMax) * ⊤ = ⊤ ∧
    (⟨(t : EReal)⟩ : RMax) * ⟨(s : EReal)⟩ = ⟨((t + s : ℝ) : EReal)⟩ ∧
    (⟨(t : EReal)⟩ : RMax) * ⊥ = ⊥ ∧
    (⊥ : RMax) * ⊤ = ⊥ ∧
    (⊥ : RMax) * ⟨(s : EReal)⟩ = ⊥ ∧
    (⊥ : RMax) * ⊥ = ⊥ := by
  refine ⟨RMax.ext (by simp), RMax.ext (EReal.top_add_coe s), Quantale.mul_bot,
    RMax.ext (EReal.coe_add_top t), mk_coe_mul_coe t s, Quantale.mul_bot,
    Quantale.bot_mul, Quantale.bot_mul, Quantale.bot_mul⟩

/-- Complete `3 × 3` operation table for residuation `y ⇨ᵣ z` (`z - y`) in `RMax` across `+∞`,
finite reals, and `-∞`. -/
theorem residuation_table (t u : ℝ) :
    ((⊤ : RMax) ⇨ᵣ ⊤) = ⊤ ∧
    ((⟨(t : EReal)⟩ : RMax) ⇨ᵣ ⊤) = ⊤ ∧
    ((⊥ : RMax) ⇨ᵣ ⊤) = ⊤ ∧
    ((⊤ : RMax) ⇨ᵣ ⟨(u : EReal)⟩) = ⊥ ∧
    ((⟨(t : EReal)⟩ : RMax) ⇨ᵣ ⟨(u : EReal)⟩) = ⟨((u - t : ℝ) : EReal)⟩ ∧
    ((⊥ : RMax) ⇨ᵣ ⟨(u : EReal)⟩) = ⊤ ∧
    ((⊤ : RMax) ⇨ᵣ ⊥) = ⊥ ∧
    ((⟨(t : EReal)⟩ : RMax) ⇨ᵣ ⊥) = ⊥ ∧
    ((⊥ : RMax) ⇨ᵣ ⊥) = ⊤ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply RMax.ext <;> rw [rightMulResiduation_eq]
  · simp
  · simp
  · simp
  · simp [EReal.coe_ne_top]
  · simp [EReal.coe_ne_top, EReal.coe_ne_bot, EReal.coe_sub]
  · simp
  · simp
  · simp [EReal.coe_ne_bot]
  · simp

/-- Uniqueness of the quantale multiplication on `RMax` extending real addition: any binary
operation on `RMax` preserving arbitrary suprema in each variable and agreeing with `+` on finite
reals coincides with `*` on all of `RMax`. -/
theorem unique_sSup_preserving_ext_add (op : RMax → RMax → RMax)
    (hleft : ∀ (S : Set RMax) (x : RMax), op (sSup S) x = ⨆ y ∈ S, op y x)
    (hright : ∀ (y : RMax) (S : Set RMax), op y (sSup S) = ⨆ x ∈ S, op y x)
    (hreal : ∀ t s : ℝ, op ⟨(t : EReal)⟩ ⟨(s : EReal)⟩ = ⟨((t + s : ℝ) : EReal)⟩)
    (y x : RMax) :
    op y x = y * x := by
  have htop_eq : (⊤ : RMax) = sSup (Set.range fun r : ℝ ↦ (⟨(r : EReal)⟩ : RMax)) := by
    apply le_antisymm _ le_top
    change (⊤ : EReal) ≤ sSup (toEReal '' Set.range fun r : ℝ ↦ (⟨(r : EReal)⟩ : RMax))
    refine top_le_iff.mpr (eq_top_iff.mpr (le_of_forall_lt fun c hc ↦ ?_))
    induction c with
    | bot =>
      exact lt_of_lt_of_le (EReal.bot_lt_coe 0)
        (le_sSup ⟨⟨(0 : EReal)⟩, ⟨0, rfl⟩, rfl⟩)
    | coe r =>
      exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (lt_add_one r))
        (le_sSup ⟨⟨((r + 1 : ℝ) : EReal)⟩, ⟨r + 1, rfl⟩, rfl⟩)
    | top => exact absurd hc (lt_irrefl _)
  have hbot_l : ∀ z : RMax, op ⊥ z = ⊥ := fun z ↦ by
    rw [← sSup_empty, hleft]; simp
  have hbot_r : ∀ z : RMax, op z ⊥ = ⊥ := fun z ↦ by
    rw [← sSup_empty, hright]; simp
  rcases y with ⟨ye⟩
  rcases x with ⟨xe⟩
  induction ye with
  | bot => exact (hbot_l _).trans Quantale.bot_mul.symm
  | coe t =>
    induction xe with
    | bot => exact (hbot_r _).trans Quantale.mul_bot.symm
    | coe s => exact (hreal t s).trans (mk_coe_mul_coe t s).symm
    | top =>
      change op ⟨(t : EReal)⟩ ⊤ = ⟨(t : EReal)⟩ * ⊤
      rw [htop_eq, hright, mul_sSup_distrib]
      refine iSup_congr fun z ↦ iSup_congr fun hz ↦ ?_
      rcases hz with ⟨s, rfl⟩
      exact (hreal t s).trans (mk_coe_mul_coe t s).symm
  | top =>
    induction xe with
    | bot => exact (hbot_r _).trans Quantale.mul_bot.symm
    | coe s =>
      change op ⊤ ⟨(s : EReal)⟩ = ⊤ * ⟨(s : EReal)⟩
      rw [htop_eq, hleft, sSup_mul_distrib]
      refine iSup_congr fun z ↦ iSup_congr fun hz ↦ ?_
      rcases hz with ⟨t, rfl⟩
      exact (hreal t s).trans (mk_coe_mul_coe t s).symm
    | top =>
      change op ⊤ ⊤ = ⊤ * ⊤
      rw [htop_eq, hleft, sSup_mul_distrib]
      refine iSup_congr fun z ↦ iSup_congr fun hz ↦ ?_
      rcases hz with ⟨t, rfl⟩
      rw [hright, mul_sSup_distrib]
      refine iSup_congr fun w ↦ iSup_congr fun hw ↦ ?_
      rcases hw with ⟨s, rfl⟩
      exact (hreal t s).trans (mk_coe_mul_coe t s).symm

end RMax

end RMax

section RMin

/-- The min-plus quantale `([-∞, ∞], ≥, 0, +)` with `-∞ + ∞ = ∞`, isomorphic to `RMax` via
`x ↦ -x`. -/
@[ext]
structure RMin where
  /-- Underlying extended real number in `[-∞, ∞]`. -/
  toEReal : EReal

namespace RMin

/-- Order-embedding coordinate `x ↦ OrderDual.toDual x.toEReal` into `ERealᵒᵈ`. -/
def toERealDual (x : RMin) : ERealᵒᵈ := OrderDual.toDual x.toEReal

instance instLE : LE RMin := ⟨fun x y ↦ y.toEReal ≤ x.toEReal⟩
instance instLT : LT RMin := ⟨fun x y ↦ y.toEReal < x.toEReal⟩
instance instMax : Max RMin := ⟨fun x y ↦ ⟨x.toEReal ⊓ y.toEReal⟩⟩
instance instMin : Min RMin := ⟨fun x y ↦ ⟨x.toEReal ⊔ y.toEReal⟩⟩
instance instSupSet : SupSet RMin := ⟨fun S ↦ ⟨sInf (toEReal '' S)⟩⟩
instance instInfSet : InfSet RMin := ⟨fun S ↦ ⟨sSup (toEReal '' S)⟩⟩
instance instTop : Top RMin := ⟨⟨⊥⟩⟩
instance instBot : Bot RMin := ⟨⟨⊤⟩⟩

instance instCompleteLattice : CompleteLattice RMin :=
  Function.Injective.completeLattice toERealDual
    (fun _ _ h ↦ RMin.ext (OrderDual.toDual.injective h))
    (fun {_ _} ↦ Iff.rfl) (fun {_ _} ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun S ↦ dual_sInf_image_eq toEReal S) (fun S ↦ dual_sSup_image_eq toEReal S) rfl rfl

/-- Order characterization in `RMin`: `x ≤ y` in `RMin` iff `y.toEReal ≤ x.toEReal`. -/
@[simp, grind =]
theorem le_iff {x y : RMin} : x ≤ y ↔ y.toEReal ≤ x.toEReal :=
  Iff.rfl

/-- Strict order characterization in `RMin`: `x < y` in `RMin` iff `y.toEReal < x.toEReal`. -/
@[simp, grind =]
theorem lt_iff {x y : RMin} : x < y ↔ y.toEReal < x.toEReal :=
  Iff.rfl

/-- `⊥` in `RMin` is `⊤` (`+∞`). -/
@[simp, grind =]
theorem toEReal_bot : (⊥ : RMin).toEReal = ⊤ := rfl

/-- `⊤` in `RMin` is `⊥` (`-∞`). -/
@[simp, grind =]
theorem toEReal_top : (⊤ : RMin).toEReal = ⊥ := rfl

/-- `sSup` in `RMin` is `sInf (toEReal '' S)`. -/
@[simp, grind =]
theorem toEReal_sSup (S : Set RMin) : (sSup S).toEReal = sInf (toEReal '' S) := rfl

/-- `sInf` in `RMin` is `sSup (toEReal '' S)`. -/
@[simp, grind =]
theorem toEReal_sInf (S : Set RMin) : (sInf S).toEReal = sSup (toEReal '' S) := rfl

/-- Commutative monoid structure on `RMin` transported from `RMax` along `x ↦ -x`, so `+∞`
(`⊥_RMin`) absorbs `-∞` (`⊤_RMin`). -/
instance instCommMonoid : CommMonoid RMin where
  one := ⟨0⟩
  mul x y := ⟨-((-x.toEReal) + (-y.toEReal))⟩
  one_mul x := RMin.ext (by change -(-0 + -x.toEReal) = x.toEReal; simp)
  mul_one x := RMin.ext (by change -(-x.toEReal + -0) = x.toEReal; simp)
  mul_assoc x y z := RMin.ext (by
    change -(-(-(-x.toEReal + -y.toEReal)) + -z.toEReal) =
      -(-x.toEReal + -(-(-y.toEReal + -z.toEReal)))
    simp [add_assoc])
  mul_comm x y := RMin.ext (by
    change -(-x.toEReal + -y.toEReal) = -(-y.toEReal + -x.toEReal)
    rw [add_comm])

/-- Underlying extended real of `1 : RMin` is `0`. -/
@[simp, grind =]
theorem toEReal_one : (1 : RMin).toEReal = 0 := rfl

/-- Underlying extended real of `x * y` in `RMin`. -/
@[simp, grind =]
theorem toEReal_mul (x y : RMin) : (x * y).toEReal = -((-x.toEReal) + (-y.toEReal)) := rfl

/-- Multiplication of finite real elements in `RMin` is ordinary addition. -/
@[simp]
theorem mk_coe_mul_coe (t s : ℝ) :
    (⟨(t : EReal)⟩ : RMin) * ⟨(s : EReal)⟩ = ⟨((t + s : ℝ) : EReal)⟩ := by
  ext
  simp [← EReal.coe_neg, ← EReal.coe_add, add_comm]

/-- In `RMin`, `⊤ * ⊥ = ⊥` (`-∞ + ∞ = ∞`, opposite to `RMax`). -/
theorem top_mul_bot : (⊤ : RMin) * ⊥ = ⊥ := by
  ext
  simp

/-- Negation `x ↦ -x` as an order isomorphism `RMax ≃o RMin`. -/
def negOrderIso : RMax ≃o RMin where
  toFun x := ⟨-x.toEReal⟩
  invFun y := ⟨-y.toEReal⟩
  left_inv x := RMax.ext (neg_neg x.toEReal)
  right_inv y := RMin.ext (neg_neg y.toEReal)
  map_rel_iff' {x y} := by
    change -y.toEReal ≤ -x.toEReal ↔ x.toEReal ≤ y.toEReal
    exact EReal.neg_le_neg_iff

/-- Negation `x ↦ -x` as a multiplicative isomorphism `RMax ≃* RMin`. -/
def negMulEquiv : RMax ≃* RMin where
  toEquiv := negOrderIso.toEquiv
  map_mul' x y := RMin.ext <| by
    change -(x.toEReal + y.toEReal) = -(-(-x.toEReal) + -(-y.toEReal))
    simp

private theorem galoisConnection_mul (y : RMin) :
    GaloisConnection (y * ·)
      (fun z : RMin ↦ ⟨-AddQuantale.rightAddResiduation (-y.toEReal) (-z.toEReal)⟩) := by
  intro x z
  change z.toEReal ≤ -((-y.toEReal) + (-x.toEReal)) ↔
    -AddQuantale.rightAddResiduation (-y.toEReal) (-z.toEReal) ≤ x.toEReal
  calc z.toEReal ≤ -((-y.toEReal) + (-x.toEReal))
    _ ↔ (-y.toEReal) + (-x.toEReal) ≤ -z.toEReal := by
        rw [← EReal.neg_le_neg_iff, neg_neg]
    _ ↔ -x.toEReal ≤ AddQuantale.rightAddResiduation (-y.toEReal) (-z.toEReal) :=
        AddQuantale.rightAddResiduation_le_iff_add_le.symm
    _ ↔ -AddQuantale.rightAddResiduation (-y.toEReal) (-z.toEReal) ≤ x.toEReal := by
        rw [← EReal.neg_le_neg_iff, neg_neg]

/-- `RMin` is a quantale. -/
instance instIsQuantale : IsQuantale RMin where
  mul_sSup_distrib x _ := (galoisConnection_mul x).l_sSup
  sSup_mul_distrib S y := by
    rw [mul_comm, (galoisConnection_mul y).l_sSup]
    exact iSup_congr fun x ↦ iSup_congr fun _ ↦ mul_comm y x

open scoped Quantale

/-- Residuation in `RMin` via `AddQuantale.rightAddResiduation`. -/
theorem rightMulResiduation_eq_addResid (y z : RMin) :
    y ⇨ᵣ z = ⟨-AddQuantale.rightAddResiduation (-y.toEReal) (-z.toEReal)⟩ := by
  apply eq_of_forall_le_iff
  intro x
  rw [Quantale.le_rightMulResiduation_iff]
  exact galoisConnection_mul y x z

/-- Explicit residuation formula in `RMin`:
`(y ⇨ᵣ z).toEReal = if z.toEReal = ⊥ ∨ y.toEReal = ⊤ then ⊥ else z.toEReal - y.toEReal`. -/
theorem rightMulResiduation_eq (y z : RMin) :
    (y ⇨ᵣ z).toEReal =
      if z.toEReal = ⊥ ∨ y.toEReal = ⊤ then ⊥ else z.toEReal - y.toEReal := by
  rw [rightMulResiduation_eq_addResid]
  change -AddQuantale.rightAddResiduation (-y.toEReal) (-z.toEReal) = _
  rw [EReal.rightAddResiduation_eq]
  rcases y with ⟨ye⟩
  rcases z with ⟨ze⟩
  induction ye with
  | bot =>
    induction ze with
    | bot => simp
    | coe zr => simp
    | top => simp
  | coe yr =>
    induction ze with
    | bot => simp
    | coe zr =>
      simp only [EReal.coe_ne_bot, EReal.coe_ne_top, or_self, ↓reduceIte,
        ← EReal.coe_neg, ← EReal.coe_sub]
      congr 1
      ring
    | top => simp
  | top =>
    induction ze with
    | bot => simp
    | coe zr => simp
    | top => simp

/-- Special case of `RMin` residuation for finite `p : ℝ`:
`(f ⇨ᵣ ⟨(p : EReal)⟩).toEReal = (p : EReal) - f.toEReal`. -/
@[simp]
theorem rightMulResiduation_coe_right (f : RMin) (p : ℝ) :
    (f ⇨ᵣ ⟨(p : EReal)⟩).toEReal = (p : EReal) - f.toEReal := by
  rw [rightMulResiduation_eq]
  by_cases hf : f.toEReal = ⊤
  · simp [hf]
  · simp [hf, EReal.coe_ne_bot]

end RMin

end RMin

end Papers.arxiv_1909_07620
