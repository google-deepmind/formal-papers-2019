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
public import Mathlib.Order.CompleteLattice.Basic
public import Papers.arxiv_1909_07620.LocaleAndRelationQuantales
public import Papers.arxiv_1909_07620.Quantales

import Mathlib.Order.GaloisConnection.Basic

/-!
# Complete Semimodules Over a Quantale

This module develops left and right complete semimodules over a quantale `Q`, their residuation
operations (copower, hom-functor, power), duality `M ↦ M^{\mathrm{op}}`, and standard examples
including products, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1909_07620.RevQuantale`: reversed quantale `Q^{\mathrm{rev}}`.
- `Papers.arxiv_1909_07620.IsLeftCompleteSemimodule`, `IsRightCompleteSemimodule`: left and
  right complete semimodules over a quantale `Q`.
- `Papers.arxiv_1909_07620.semimodule_add_idem_of_idempotentSemiring`: additive idempotency of
  any module over an additively idempotent semiring.
- `Papers.arxiv_1909_07620.CompleteSemimodule.smHom`, `CompleteSemimodule.smPower`: hom-functor
  and power with their three residuation adjunctions.
- `Papers.arxiv_1909_07620.DualSemimodule`: dual right complete semimodule `M^{\mathrm{op}}`
  with double-dual involution.
- `Papers.arxiv_1909_07620.RevOpQuantale`: the left complete `Q`-semimodule `Q^{\mathrm{revop}}`,
  arbitrary and binary products, and product duality `dualProdFamilyOrderIso`.

## Source correspondence

Formalizes Section 5 (`sec:semimodule`, lines 1025–1099 of `0paper.tex`) of Soichiro Fujii,
*Enriched categories and tropical mathematics*, `arXiv:1909.07620v2`: `def:comp_semimodule`, the
idempotent-semimodule remark, `eqn:residual_adj_semimod`, `prop:comp_semimod_duality`, and the
standard examples including `Q^A × (Q^{\mathrm{revop}})^B`.

## Formalization Notes

In the proof of `prop:comp_semimod_duality` (line 1081 of `0paper.tex`), the supremum/infimum
identities for the dual action print the copower `\act_\cat{M}` in place of the power
`\mto_\cat{M}`; see `not_sSup_smul_eq_iInf_truthVal` and `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1909_07620

open scoped Quantale

section RevQuantale

/-- The reversed quantale `Q^{\mathrm{rev}}` with the same order as `Q` and reversed
multiplication `x *_{rev} y = y * x`. -/
@[ext]
structure RevQuantale (Q : Type*) where
  /-- Underlying element of `Q`. -/
  of : Q

namespace RevQuantale

section Order

variable {Q : Type*} [CompleteLattice Q]

instance instLE : LE (RevQuantale Q) := ⟨fun x y ↦ x.of ≤ y.of⟩
instance instLT : LT (RevQuantale Q) := ⟨fun x y ↦ x.of < y.of⟩
instance instMax : Max (RevQuantale Q) := ⟨fun x y ↦ ⟨x.of ⊔ y.of⟩⟩
instance instMin : Min (RevQuantale Q) := ⟨fun x y ↦ ⟨x.of ⊓ y.of⟩⟩
instance instSupSet : SupSet (RevQuantale Q) := ⟨fun S ↦ ⟨sSup (of '' S)⟩⟩
instance instInfSet : InfSet (RevQuantale Q) := ⟨fun S ↦ ⟨sInf (of '' S)⟩⟩
instance instTop : Top (RevQuantale Q) := ⟨⟨⊤⟩⟩
instance instBot : Bot (RevQuantale Q) := ⟨⟨⊥⟩⟩

instance instCompleteLattice : CompleteLattice (RevQuantale Q) :=
  Function.Injective.completeLattice RevQuantale.of (fun _ _ ↦ RevQuantale.ext)
    (fun {_ _} ↦ Iff.rfl) (fun {_ _} ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ sSup_image) (fun _ ↦ sInf_image) rfl rfl

/-- Order characterization in `RevQuantale Q`. -/
@[simp, grind =]
theorem le_iff {x y : RevQuantale Q} : x ≤ y ↔ x.of ≤ y.of :=
  Iff.rfl

/-- `sSup` in `RevQuantale Q`. -/
@[simp, grind =]
theorem of_sSup (S : Set (RevQuantale Q)) : (sSup S).of = sSup (of '' S) := rfl

/-- `sInf` in `RevQuantale Q`. -/
@[simp, grind =]
theorem of_sInf (S : Set (RevQuantale Q)) : (sInf S).of = sInf (of '' S) := rfl

end Order

section MonoidQuantale

variable {Q : Type*} [Monoid Q]

instance instMonoid : Monoid (RevQuantale Q) where
  one := ⟨1⟩
  mul x y := ⟨y.of * x.of⟩
  one_mul x := RevQuantale.ext (mul_one x.of)
  mul_one x := RevQuantale.ext (one_mul x.of)
  mul_assoc x y z := RevQuantale.ext (mul_assoc z.of y.of x.of).symm

/-- Underlying element of `1 : RevQuantale Q`. -/
@[simp, grind =]
theorem of_one : (1 : RevQuantale Q).of = 1 := rfl

/-- Underlying element of `x * y` in `RevQuantale Q`. -/
@[simp, grind =]
theorem of_mul (x y : RevQuantale Q) : (x * y).of = y.of * x.of := rfl

private theorem galoisConnection_mul [CompleteLattice Q] [IsQuantale Q] (x : RevQuantale Q) :
    GaloisConnection (x * ·) (fun z : RevQuantale Q ↦ ⟨x.of ⇨ₗ z.of⟩) :=
  fun y z ↦ by
    change y.of * x.of ≤ z.of ↔ y.of ≤ x.of ⇨ₗ z.of
    exact Quantale.le_leftMulResiduation_iff.symm

private theorem galoisConnection_mul_right [CompleteLattice Q] [IsQuantale Q]
    (y : RevQuantale Q) :
    GaloisConnection (· * y) (fun z : RevQuantale Q ↦ ⟨y.of ⇨ᵣ z.of⟩) :=
  fun x z ↦ by
    change y.of * x.of ≤ z.of ↔ x.of ≤ y.of ⇨ᵣ z.of
    exact Quantale.le_rightMulResiduation_iff.symm

instance instIsQuantale [CompleteLattice Q] [IsQuantale Q] : IsQuantale (RevQuantale Q) where
  mul_sSup_distrib x _ := (galoisConnection_mul x).l_sSup
  sSup_mul_distrib _ y := (galoisConnection_mul_right y).l_sSup

/-- Right residuation in `RevQuantale Q` coincides with left residuation in `Q`. -/
@[simp]
theorem of_rightMulResiduation [CompleteLattice Q] [IsQuantale Q] (x y : RevQuantale Q) :
    (x ⇨ᵣ y).of = x.of ⇨ₗ y.of := by
  apply eq_of_forall_le_iff
  intro z
  have h1 : z ≤ (x ⇨ᵣ y).of ↔ (⟨z⟩ : RevQuantale Q) ≤ x ⇨ᵣ y := Iff.rfl
  rw [h1, Quantale.le_rightMulResiduation_iff]
  change z * x.of ≤ y.of ↔ z ≤ x.of ⇨ₗ y.of
  rw [Quantale.le_leftMulResiduation_iff]

/-- Left residuation in `RevQuantale Q` coincides with right residuation in `Q`. -/
@[simp]
theorem of_leftMulResiduation [CompleteLattice Q] [IsQuantale Q] (x y : RevQuantale Q) :
    (x ⇨ₗ y).of = x.of ⇨ᵣ y.of := by
  apply eq_of_forall_le_iff
  intro z
  have h1 : z ≤ (x ⇨ₗ y).of ↔ (⟨z⟩ : RevQuantale Q) ≤ x ⇨ₗ y := Iff.rfl
  rw [h1, Quantale.le_leftMulResiduation_iff]
  change x.of * z ≤ y.of ↔ z ≤ x.of ⇨ᵣ y.of
  rw [Quantale.le_rightMulResiduation_iff]

end MonoidQuantale

end RevQuantale

end RevQuantale

section CompleteSemimodule

/-- Any module (semimodule) over an additively idempotent semiring has idempotent addition:
`m + m = m` for all `m`. -/
theorem semimodule_add_idem_of_idempotentSemiring {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (hidem : ∀ r : R, r + r = r) (m : M) :
    m + m = m := by
  calc
    m + m = (1 : R) • m + (1 : R) • m := by rw [one_smul]
    _ = ((1 : R) + 1) • m := (add_smul 1 1 m).symm
    _ = (1 : R) • m := by rw [hidem 1]
    _ = m := one_smul R m

/-- A left complete semimodule over a quantale `Q` is a complete lattice `M` equipped with a left
monoid action `• : Q → M → M` preserving arbitrary suprema in each variable. -/
class IsLeftCompleteSemimodule (Q M : Type*) [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [CompleteLattice M] [MulAction Q M] : Prop where
  /-- Left action preserves arbitrary suprema in the scalar argument. -/
  sSup_smul_distrib : ∀ (S : Set Q) (m : M), (sSup S) • m = ⨆ x ∈ S, x • m
  /-- Left action preserves arbitrary suprema in the module argument. -/
  smul_sSup_distrib : ∀ (x : Q) (T : Set M), x • (sSup T) = ⨆ m ∈ T, x • m

/-- A right complete semimodule over `Q` is a left complete semimodule over `RevQuantale Q`. -/
abbrev IsRightCompleteSemimodule (Q M : Type*) [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [CompleteLattice M] [MulAction (RevQuantale Q) M] : Prop :=
  IsLeftCompleteSemimodule (RevQuantale Q) M

end CompleteSemimodule

namespace CompleteSemimodule

section Basic

variable {Q M : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
  [CompleteLattice M] [MulAction Q M] [IsLeftCompleteSemimodule Q M]

/-- Left action preserves `iSup` in the scalar argument. -/
theorem iSup_smul_distrib {ι : Sort*} (f : ι → Q) (m : M) :
    (⨆ i, f i) • m = ⨆ i, f i • m := by
  rw [iSup, IsLeftCompleteSemimodule.sSup_smul_distrib, iSup_range]

/-- Left action preserves `iSup` in the module argument. -/
theorem smul_iSup_distrib {ι : Sort*} (x : Q) (g : ι → M) :
    x • (⨆ i, g i) = ⨆ i, x • g i := by
  rw [iSup, IsLeftCompleteSemimodule.smul_sSup_distrib, iSup_range]

/-- Left action preserves `⊥` in the scalar argument. -/
@[simp]
theorem bot_smul (m : M) : (⊥ : Q) • m = ⊥ := by
  rw [← sSup_empty, IsLeftCompleteSemimodule.sSup_smul_distrib]
  simp

/-- Left action preserves `⊥` in the module argument. -/
@[simp]
theorem smul_bot (x : Q) : x • (⊥ : M) = ⊥ := by
  rw [← sSup_empty, IsLeftCompleteSemimodule.smul_sSup_distrib]
  simp

/-- Left action is monotone in the scalar argument. -/
theorem smul_mono_left {x y : Q} (h : x ≤ y) (m : M) : x • m ≤ y • m := by
  rw [← sup_eq_right.mpr h, ← sSup_pair, IsLeftCompleteSemimodule.sSup_smul_distrib]
  exact le_iSup_of_le x (le_iSup_of_le (Set.mem_insert x {y}) le_rfl)

/-- Left action is monotone in the module argument. -/
theorem smul_mono_right (x : Q) {m n : M} (h : m ≤ n) : x • m ≤ x • n := by
  rw [← sup_eq_right.mpr h, ← sSup_pair, IsLeftCompleteSemimodule.smul_sSup_distrib]
  exact le_iSup_of_le m (le_iSup_of_le (Set.mem_insert m {n}) le_rfl)

end Basic

section HomPowerDefs

/-- Hom-functor `n ↙_M m : Q` on a left complete `Q`-semimodule `M`, right adjoint to `(· • m)`. -/
def smHom {Q M : Type*} [CompleteLattice Q] [LE M] [SMul Q M] (n m : M) : Q :=
  sSup {x : Q | x • m ≤ n}

/-- Definitional formula for `CompleteSemimodule.smHom`. -/
theorem smHom_def {Q M : Type*} [CompleteLattice Q] [LE M] [SMul Q M] (n m : M) :
    smHom (Q := Q) n m = sSup {x : Q | x • m ≤ n} := rfl

/-- Power `x ↘_M n : M` on a left complete `Q`-semimodule `M`, right adjoint to `(x • ·)`. -/
def smPower {Q M : Type*} [CompleteLattice M] [SMul Q M] (x : Q) (n : M) : M :=
  sSup {m : M | x • m ≤ n}

/-- Definitional formula for `CompleteSemimodule.smPower`. -/
theorem smPower_def {Q M : Type*} [CompleteLattice M] [SMul Q M] (x : Q) (n : M) :
    smPower (Q := Q) x n = sSup {m : M | x • m ≤ n} := rfl

end HomPowerDefs

section Adjunctions

variable {Q M : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
  [CompleteLattice M] [MulAction Q M] [IsLeftCompleteSemimodule Q M]

/-- Residuation equivalence `x ≤ n ↙_M m ↔ x • m ≤ n`. -/
@[simp, grind =]
theorem le_smHom_iff {x : Q} {n m : M} : x ≤ smHom n m ↔ x • m ≤ n := by
  refine ⟨fun h ↦ ?_, fun h ↦ le_sSup h⟩
  calc
    x • m ≤ smHom n m • m := smul_mono_left h m
    _ = ⨆ y ∈ {y : Q | y • m ≤ n}, y • m := IsLeftCompleteSemimodule.sSup_smul_distrib _ m
    _ ≤ n := iSup₂_le fun _ hy ↦ hy

/-- Residuation equivalence `m ≤ x ↘_M n ↔ x • m ≤ n`. -/
@[simp, grind =]
theorem le_smPower_iff {x : Q} {m n : M} : m ≤ smPower x n ↔ x • m ≤ n := by
  refine ⟨fun h ↦ ?_, fun h ↦ le_sSup h⟩
  calc
    x • m ≤ x • smPower x n := smul_mono_right x h
    _ = ⨆ k ∈ {k : M | x • k ≤ n}, x • k := IsLeftCompleteSemimodule.smul_sSup_distrib x _
    _ ≤ n := iSup₂_le fun _ hk ↦ hk

/-- Galois connection `(· • m) ⊣ (· ↙_M m)`. -/
theorem galoisConnection_smul_smHom (m : M) :
    GaloisConnection (· • m : Q → M) (fun n ↦ smHom n m) :=
  fun _ _ ↦ le_smHom_iff.symm

/-- Galois connection `(x • ·) ⊣ (x ↘_M ·)`. -/
theorem galoisConnection_smul_smPower (x : Q) :
    GaloisConnection (x • · : M → M) (smPower x) :=
  fun _ _ ↦ le_smPower_iff.symm

/-- Third adjunction `(n ↙_M ·) ⊣ (· ↘_M n)` between `M` and `Qᵒᵈ`. -/
theorem galoisConnection_smHom_smPower (n : M) :
    GaloisConnection (fun m : M ↦ OrderDual.toDual (smHom (Q := Q) n m))
      (fun x : Qᵒᵈ ↦ smPower (OrderDual.ofDual x) n) := fun m x ↦ by
  change OrderDual.ofDual x ≤ smHom n m ↔ m ≤ smPower (OrderDual.ofDual x) n
  rw [le_smHom_iff, le_smPower_iff]

/-- Unit law `1 ↘_M m = m`. -/
@[simp]
theorem one_smPower (m : M) : smPower (1 : Q) m = m :=
  eq_of_forall_le_iff fun k ↦ by rw [le_smPower_iff, one_smul]

/-- Associativity / currying law `x ↘_M (y ↘_M m) = (y * x) ↘_M m`. -/
theorem smPower_smPower (x y : Q) (m : M) :
    smPower x (smPower y m) = smPower (y * x) m :=
  eq_of_forall_le_iff fun k ↦ by
    simp only [le_smPower_iff, mul_smul]

/-- `smPower` maps scalar suprema to infima: `(sSup S) ↘_M m = ⨅ x ∈ S, x ↘_M m`. -/
theorem sSup_smPower (S : Set Q) (m : M) :
    smPower (sSup S) m = ⨅ x ∈ S, smPower x m :=
  eq_of_forall_le_iff fun k ↦ by
    simp only [le_smPower_iff, le_iInf_iff, IsLeftCompleteSemimodule.sSup_smul_distrib,
      iSup₂_le_iff]

/-- `smPower` preserves arbitrary infima in the module argument. -/
theorem smPower_sInf (x : Q) (T : Set M) :
    smPower x (sInf T) = ⨅ m ∈ T, smPower x m :=
  (galoisConnection_smul_smPower x).u_sInf

/-- Composition law `(n ↙_M p) * (p ↙_M m) ≤ n ↙_M m`. -/
theorem smHom_mul_le (m p n : M) : smHom (Q := Q) n p * smHom p m ≤ smHom n m := by
  rw [le_smHom_iff, mul_smul]
  exact (smul_mono_right (smHom n p) (le_smHom_iff.mp le_rfl)).trans (le_smHom_iff.mp le_rfl)

/-- Identity bound `1 ≤ m ↙_M m`. -/
theorem one_le_smHom (m : M) : (1 : Q) ≤ smHom m m :=
  le_smHom_iff.mpr (one_smul Q m).le

/-- Monotonicity of `smHom` in the first argument and antitonicity in the second. -/
theorem smHom_mono_anti {n n' m m' : M} (hn : n ≤ n') (hm : m' ≤ m) :
    smHom (Q := Q) n m ≤ smHom n' m' := by
  rw [le_smHom_iff]
  exact (smul_mono_right _ hm).trans ((le_smHom_iff.mp le_rfl).trans hn)

/-- Left action is uniquely recovered from `smHom` by `x • m ≤ n ↔ x ≤ n ↙_M m`. -/
theorem smul_eq_sInf_smHom (x : Q) (m : M) :
    x • m = sInf {n : M | x ≤ smHom n m} := by
  apply le_antisymm
  · exact le_sInf fun n hn ↦ le_smHom_iff.mp hn
  · exact sInf_le (le_smHom_iff.mpr le_rfl)

end Adjunctions

end CompleteSemimodule

section Duality

/-- The dual complete semimodule `M^{\mathrm{op}}` of a left complete `Q`-semimodule `M`, having
the opposite order and action `x • m = x ↘_M m`. -/
@[ext]
structure DualSemimodule (M : Type*) where
  /-- Underlying element of `M`. -/
  of : M

namespace DualSemimodule

section Order

variable {M : Type*} [CompleteLattice M]

/-- Order-embedding coordinate `x ↦ OrderDual.toDual x.of` into `Mᵒᵈ`. -/
def toOrderDual (x : DualSemimodule M) : Mᵒᵈ := OrderDual.toDual x.of

instance instLE : LE (DualSemimodule M) := ⟨fun x y ↦ y.of ≤ x.of⟩
instance instLT : LT (DualSemimodule M) := ⟨fun x y ↦ y.of < x.of⟩
instance instMax : Max (DualSemimodule M) := ⟨fun x y ↦ ⟨x.of ⊓ y.of⟩⟩
instance instMin : Min (DualSemimodule M) := ⟨fun x y ↦ ⟨x.of ⊔ y.of⟩⟩
instance instSupSet : SupSet (DualSemimodule M) := ⟨fun S ↦ ⟨sInf (of '' S)⟩⟩
instance instInfSet : InfSet (DualSemimodule M) := ⟨fun S ↦ ⟨sSup (of '' S)⟩⟩
instance instTop : Top (DualSemimodule M) := ⟨⟨⊥⟩⟩
instance instBot : Bot (DualSemimodule M) := ⟨⟨⊤⟩⟩

instance instCompleteLattice : CompleteLattice (DualSemimodule M) :=
  Function.Injective.completeLattice toOrderDual
    (fun _ _ h ↦ DualSemimodule.ext (OrderDual.toDual.injective h))
    (fun {_ _} ↦ Iff.rfl) (fun {_ _} ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun S ↦ dual_sInf_image_eq of S) (fun S ↦ dual_sSup_image_eq of S) rfl rfl

/-- Order characterization in `DualSemimodule M`. -/
@[simp, grind =]
theorem le_iff {x y : DualSemimodule M} : x ≤ y ↔ y.of ≤ x.of :=
  Iff.rfl

/-- `sSup` in `DualSemimodule M` is `sInf (of '' S)`. -/
@[simp, grind =]
theorem of_sSup (S : Set (DualSemimodule M)) : (sSup S).of = sInf (of '' S) := rfl

/-- `sInf` in `DualSemimodule M` is `sSup (of '' S)`. -/
@[simp, grind =]
theorem of_sInf (S : Set (DualSemimodule M)) : (sInf S).of = sSup (of '' S) := rfl

end Order

section Action

variable {Q M : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
  [CompleteLattice M] [MulAction Q M] [IsLeftCompleteSemimodule Q M]

instance instSMulRev : SMul (RevQuantale Q) (DualSemimodule M) :=
  ⟨fun x m ↦ ⟨CompleteSemimodule.smPower x.of m.of⟩⟩

omit [CompleteLattice Q] [IsQuantale Q] [IsLeftCompleteSemimodule Q M] in
/-- Evaluation of the dual action in `DualSemimodule M`. -/
@[simp, grind =]
theorem smul_of (x : RevQuantale Q) (m : DualSemimodule M) :
    (x • m).of = CompleteSemimodule.smPower x.of m.of := rfl

instance instMulActionRev : MulAction (RevQuantale Q) (DualSemimodule M) where
  one_smul m := DualSemimodule.ext (CompleteSemimodule.one_smPower m.of)
  mul_smul x y m := DualSemimodule.ext <| by
    change CompleteSemimodule.smPower (y.of * x.of) m.of =
      CompleteSemimodule.smPower x.of (CompleteSemimodule.smPower y.of m.of)
    exact (CompleteSemimodule.smPower_smPower x.of y.of m.of).symm

private theorem galoisConnection_smul_left (m : DualSemimodule M) :
    GaloisConnection (· • m : RevQuantale Q → DualSemimodule M)
      (fun n ↦ ⟨CompleteSemimodule.smHom m.of n.of⟩) := fun x n ↦ by
  change n.of ≤ CompleteSemimodule.smPower x.of m.of ↔
    x.of ≤ CompleteSemimodule.smHom m.of n.of
  rw [CompleteSemimodule.le_smPower_iff, CompleteSemimodule.le_smHom_iff]

private theorem galoisConnection_smul_right (x : RevQuantale Q) :
    GaloisConnection (x • · : DualSemimodule M → DualSemimodule M)
      (fun n ↦ ⟨x.of • n.of⟩) := fun m n ↦ by
  change n.of ≤ CompleteSemimodule.smPower x.of m.of ↔ x.of • n.of ≤ m.of
  exact CompleteSemimodule.le_smPower_iff

/-- The dual `M^{\mathrm{op}}` of a left complete `Q`-semimodule `M` is a right complete
`Q`-semimodule (i.e., left complete over `RevQuantale Q`). -/
instance instIsRightCompleteSemimodule :
    IsLeftCompleteSemimodule (RevQuantale Q) (DualSemimodule M) where
  sSup_smul_distrib _ m := (galoisConnection_smul_left m).l_sSup
  smul_sSup_distrib x _ := (galoisConnection_smul_right x).l_sSup

/-- In `DualSemimodule M`, the right-semimodule power recovers the original left action `x • n`. -/
@[simp]
theorem smPower_eq (x : RevQuantale Q) (n : DualSemimodule M) :
    CompleteSemimodule.smPower x n = ⟨x.of • n.of⟩ :=
  eq_of_forall_le_iff fun m ↦ by
    rw [CompleteSemimodule.le_smPower_iff]
    exact galoisConnection_smul_right x m n

/-- In `DualSemimodule M`, the right-semimodule hom recovers `smHom m.of n.of`. -/
@[simp]
theorem smHom_eq (n m : DualSemimodule M) :
    CompleteSemimodule.smHom (Q := RevQuantale Q) n m =
      ⟨CompleteSemimodule.smHom (Q := Q) m.of n.of⟩ :=
  eq_of_forall_le_iff fun x ↦ by
    rw [CompleteSemimodule.le_smHom_iff]
    exact galoisConnection_smul_left m x n

/-- Double duality `(M^{\mathrm{op}})^{\mathrm{op}} ≃o M`. -/
def doubleDualOrderIso : DualSemimodule (DualSemimodule M) ≃o M where
  toFun x := x.of.of
  invFun m := ⟨⟨m⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {_ _} := Iff.rfl

/-- Double duality preserves the `Q`-semimodule action:
`⟨⟨x⟩⟩ • ⟨⟨m⟩⟩ = ⟨⟨x • m⟩⟩`. -/
theorem doubleDual_smul (x : Q) (m : M) :
    doubleDualOrderIso ((⟨⟨x⟩⟩ : RevQuantale (RevQuantale Q)) • (⟨⟨m⟩⟩ :
      DualSemimodule (DualSemimodule M))) = x • m := by
  change (CompleteSemimodule.smPower (Q := RevQuantale Q) ⟨x⟩ (⟨m⟩ : DualSemimodule M)).of = x • m
  rw [smPower_eq]

end Action

end DualSemimodule

end Duality

section StandardExamples

/-- Every quantale `Q` is a left complete semimodule over itself via multiplication `*`. -/
instance instIsLeftCompleteSemimoduleSelf (Q : Type*) [Monoid Q] [CompleteLattice Q]
    [IsQuantale Q] : IsLeftCompleteSemimodule Q Q where
  sSup_smul_distrib _ _ := sSup_mul_distrib
  smul_sSup_distrib _ _ := mul_sSup_distrib

/-- In `Q` viewed as a left complete semimodule over itself, `smHom` is `⇨ₗ`. -/
@[simp]
theorem smHom_self_eq {Q : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q] (n m : Q) :
    CompleteSemimodule.smHom (Q := Q) n m = m ⇨ₗ n :=
  eq_of_forall_le_iff fun x ↦ by
    rw [CompleteSemimodule.le_smHom_iff, Quantale.le_leftMulResiduation_iff]; rfl

/-- In `Q` viewed as a left complete semimodule over itself, `smPower` is `⇨ᵣ`. -/
@[simp]
theorem smPower_self_eq {Q : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q] (x n : Q) :
    CompleteSemimodule.smPower (Q := Q) x n = x ⇨ᵣ n :=
  eq_of_forall_le_iff fun m ↦ by
    rw [CompleteSemimodule.le_smPower_iff, Quantale.le_rightMulResiduation_iff]; rfl

/-- The left complete `Q`-semimodule `Q^{\mathrm{revop}} = (Q^{\mathrm{rev}})^{\mathrm{op}}`
with order `≥` and action `x • m = m ↙ x`. -/
@[ext]
structure RevOpQuantale (Q : Type*) where
  /-- Underlying element of `Q`. -/
  of : Q

namespace RevOpQuantale

section Order

variable {Q : Type*} [CompleteLattice Q]

/-- Order-embedding coordinate into `Qᵒᵈ`. -/
def toOrderDual (x : RevOpQuantale Q) : Qᵒᵈ := OrderDual.toDual x.of

instance instLE : LE (RevOpQuantale Q) := ⟨fun x y ↦ y.of ≤ x.of⟩
instance instLT : LT (RevOpQuantale Q) := ⟨fun x y ↦ y.of < x.of⟩
instance instMax : Max (RevOpQuantale Q) := ⟨fun x y ↦ ⟨x.of ⊓ y.of⟩⟩
instance instMin : Min (RevOpQuantale Q) := ⟨fun x y ↦ ⟨x.of ⊔ y.of⟩⟩
instance instSupSet : SupSet (RevOpQuantale Q) := ⟨fun S ↦ ⟨sInf (of '' S)⟩⟩
instance instInfSet : InfSet (RevOpQuantale Q) := ⟨fun S ↦ ⟨sSup (of '' S)⟩⟩
instance instTop : Top (RevOpQuantale Q) := ⟨⟨⊥⟩⟩
instance instBot : Bot (RevOpQuantale Q) := ⟨⟨⊤⟩⟩

instance instCompleteLattice : CompleteLattice (RevOpQuantale Q) :=
  Function.Injective.completeLattice toOrderDual
    (fun _ _ h ↦ RevOpQuantale.ext (OrderDual.toDual.injective h))
    (fun {_ _} ↦ Iff.rfl) (fun {_ _} ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun S ↦ dual_sInf_image_eq of S) (fun S ↦ dual_sSup_image_eq of S) rfl rfl

/-- Order characterization in `RevOpQuantale Q`. -/
@[simp, grind =]
theorem le_iff {x y : RevOpQuantale Q} : x ≤ y ↔ y.of ≤ x.of := Iff.rfl

/-- `sSup` in `RevOpQuantale Q` is `sInf` in `Q`. -/
@[simp, grind =]
theorem of_sSup (S : Set (RevOpQuantale Q)) : (sSup S).of = sInf (of '' S) := rfl

/-- `sInf` in `RevOpQuantale Q` is `sSup` in `Q`. -/
@[simp, grind =]
theorem of_sInf (S : Set (RevOpQuantale Q)) : (sInf S).of = sSup (of '' S) := rfl

end Order

section Action

variable {Q : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]

instance instSMul : SMul Q (RevOpQuantale Q) :=
  ⟨fun x m ↦ ⟨x ⇨ₗ m.of⟩⟩

omit [IsQuantale Q] in
/-- Evaluation of left action in `Q^{\mathrm{revop}}`: `(x • m).of = x ⇨ₗ m.of`. -/
@[simp, grind =]
theorem smul_of (x : Q) (m : RevOpQuantale Q) : (x • m).of = x ⇨ₗ m.of := rfl

instance instMulAction : MulAction Q (RevOpQuantale Q) where
  one_smul m := RevOpQuantale.ext (Quantale.one_leftMulResiduation m.of)
  mul_smul x y m :=
    RevOpQuantale.ext (Quantale.leftMulResiduation_leftMulResiduation x y m.of).symm

private theorem galoisConnection_left (m : RevOpQuantale Q) :
    GaloisConnection (· • m : Q → RevOpQuantale Q) (fun n ↦ n.of ⇨ᵣ m.of) := fun x n ↦ by
  change n.of ≤ x ⇨ₗ m.of ↔ x ≤ n.of ⇨ᵣ m.of
  rw [Quantale.le_leftMulResiduation_iff, Quantale.le_rightMulResiduation_iff]

private theorem galoisConnection_right (x : Q) :
    GaloisConnection (x • · : RevOpQuantale Q → RevOpQuantale Q) (fun n ↦ ⟨n.of * x⟩) :=
  fun m n ↦ by
    change n.of ≤ x ⇨ₗ m.of ↔ n.of * x ≤ m.of
    exact Quantale.le_leftMulResiduation_iff

/-- `Q^{\mathrm{revop}}` is a left complete `Q`-semimodule with action `x • m = m ↙ x`. -/
instance instIsLeftCompleteSemimodule : IsLeftCompleteSemimodule Q (RevOpQuantale Q) where
  sSup_smul_distrib _ m := (galoisConnection_left m).l_sSup
  smul_sSup_distrib x _ := (galoisConnection_right x).l_sSup

/-- Power in `Q^{\mathrm{revop}}` is right multiplication `n.of * x`. -/
@[simp]
theorem smPower_eq (x : Q) (n : RevOpQuantale Q) :
    CompleteSemimodule.smPower (Q := Q) x n = ⟨n.of * x⟩ :=
  eq_of_forall_le_iff fun m ↦ by
    rw [CompleteSemimodule.le_smPower_iff]
    exact galoisConnection_right x m n

/-- Hom-functor in `Q^{\mathrm{revop}}` is `n.of ⇨ᵣ m.of`. -/
@[simp]
theorem smHom_eq (n m : RevOpQuantale Q) :
    CompleteSemimodule.smHom (Q := Q) n m = n.of ⇨ᵣ m.of :=
  eq_of_forall_le_iff fun x ↦ by
    rw [CompleteSemimodule.le_smHom_iff]
    exact galoisConnection_left m x n

end Action

end RevOpQuantale

section Products

variable {Q : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]

private theorem galoisConnection_pi_left {A M : Type*} [CompleteLattice M]
    [MulAction Q M] [IsLeftCompleteSemimodule Q M] (f : A → M) :
    GaloisConnection (· • f : Q → A → M) (fun g ↦ ⨅ a : A, CompleteSemimodule.smHom (g a) (f a)) :=
  fun x g ↦ by
    simp only [Pi.le_def, Pi.smul_apply, le_iInf_iff, CompleteSemimodule.le_smHom_iff]

private theorem galoisConnection_pi_right {A M : Type*} [CompleteLattice M]
    [MulAction Q M] [IsLeftCompleteSemimodule Q M] (x : Q) :
    GaloisConnection (x • · : (A → M) → A → M) (fun g a ↦ CompleteSemimodule.smPower x (g a)) :=
  fun f g ↦ by
    simp only [Pi.le_def, Pi.smul_apply, CompleteSemimodule.le_smPower_iff]

/-- Arbitrary product `A → M` of a left complete `Q`-semimodule `M` is a left complete
`Q`-semimodule. -/
instance instIsLeftCompleteSemimodulePi {A M : Type*} [CompleteLattice M] [MulAction Q M]
    [IsLeftCompleteSemimodule Q M] : IsLeftCompleteSemimodule Q (A → M) where
  sSup_smul_distrib _ f := (galoisConnection_pi_left f).l_sSup
  smul_sSup_distrib x _ := (galoisConnection_pi_right x).l_sSup

/-- Power in the product semimodule `A → M` is computed pointwise. -/
@[simp]
theorem smPower_pi_apply {A M : Type*} [CompleteLattice M] [MulAction Q M]
    [IsLeftCompleteSemimodule Q M] (x : Q) (f : A → M) (a : A) :
    CompleteSemimodule.smPower (Q := Q) x f a = CompleteSemimodule.smPower x (f a) := by
  apply le_antisymm
  · exact CompleteSemimodule.le_smPower_iff.mpr
      ((CompleteSemimodule.le_smPower_iff.mp (le_rfl : _ ≤ CompleteSemimodule.smPower x f)) a)
  · have hle : (fun b ↦ CompleteSemimodule.smPower x (f b)) ≤ CompleteSemimodule.smPower x f :=
      CompleteSemimodule.le_smPower_iff.mpr fun b ↦ CompleteSemimodule.le_smPower_iff.mp le_rfl
    exact hle a

/-- Hom-functor in the product semimodule `A → M` is `⨅ a, smHom (g a) (f a)`. -/
theorem smHom_pi_eq {A M : Type*} [CompleteLattice M] [MulAction Q M]
    [IsLeftCompleteSemimodule Q M] (g f : A → M) :
    CompleteSemimodule.smHom (Q := Q) g f = ⨅ a : A, CompleteSemimodule.smHom (g a) (f a) := by
  apply eq_of_forall_le_iff
  intro x
  simp only [CompleteSemimodule.le_smHom_iff, le_iInf_iff, Pi.le_def, Pi.smul_apply]

private theorem galoisConnection_prod_left {M₁ M₂ : Type*} [CompleteLattice M₁] [CompleteLattice M₂]
    [MulAction Q M₁] [MulAction Q M₂] [IsLeftCompleteSemimodule Q M₁]
    [IsLeftCompleteSemimodule Q M₂] (p : M₁ × M₂) :
    GaloisConnection (· • p : Q → M₁ × M₂)
      (fun q ↦ CompleteSemimodule.smHom q.1 p.1 ⊓ CompleteSemimodule.smHom q.2 p.2) :=
  fun x q ↦ by
    change x • p.1 ≤ q.1 ∧ x • p.2 ≤ q.2 ↔ x ≤ _ ⊓ _
    simp only [le_inf_iff, CompleteSemimodule.le_smHom_iff]

private theorem galoisConnection_prod_right {M₁ M₂ : Type*} [CompleteLattice M₁]
    [CompleteLattice M₂] [MulAction Q M₁] [MulAction Q M₂] [IsLeftCompleteSemimodule Q M₁]
    [IsLeftCompleteSemimodule Q M₂] (x : Q) :
    GaloisConnection (x • · : M₁ × M₂ → M₁ × M₂)
      (fun q ↦ (CompleteSemimodule.smPower x q.1, CompleteSemimodule.smPower x q.2)) :=
  fun p q ↦ by
    change x • p.1 ≤ q.1 ∧ x • p.2 ≤ q.2 ↔ p.1 ≤ _ ∧ p.2 ≤ _
    simp only [CompleteSemimodule.le_smPower_iff]

/-- Binary product `M₁ × M₂` of left complete `Q`-semimodules is a left complete `Q`-semimodule. -/
instance instIsLeftCompleteSemimoduleProd {M₁ M₂ : Type*} [CompleteLattice M₁] [CompleteLattice M₂]
    [MulAction Q M₁] [MulAction Q M₂] [IsLeftCompleteSemimodule Q M₁]
    [IsLeftCompleteSemimodule Q M₂] :
    IsLeftCompleteSemimodule Q (M₁ × M₂) where
  sSup_smul_distrib _ p := (galoisConnection_prod_left p).l_sSup
  smul_sSup_distrib x _ := (galoisConnection_prod_right x).l_sSup

/-- Power in a binary product `M₁ × M₂` is computed componentwise. -/
@[simp]
theorem smPower_prod_eq {M₁ M₂ : Type*} [CompleteLattice M₁] [CompleteLattice M₂]
    [MulAction Q M₁] [MulAction Q M₂] [IsLeftCompleteSemimodule Q M₁]
    [IsLeftCompleteSemimodule Q M₂] (x : Q) (q : M₁ × M₂) :
    CompleteSemimodule.smPower (Q := Q) x q =
      (CompleteSemimodule.smPower x q.1, CompleteSemimodule.smPower x q.2) :=
  eq_of_forall_le_iff fun p ↦ by
    rw [CompleteSemimodule.le_smPower_iff]
    exact galoisConnection_prod_right x p q

/-- Order isomorphism identifying the dual of `Q^A × (Q^{\mathrm{revop}})^B` with
`(Q^{\mathrm{op}})^A × (Q^{\mathrm{rev}})^B`. -/
def dualProdFamilyOrderIso (A B : Type*) :
    DualSemimodule ((A → Q) × (B → RevOpQuantale Q)) ≃o
      ((A → DualSemimodule Q) × (B → RevQuantale Q)) where
  toFun p := (fun a ↦ ⟨p.of.1 a⟩, fun b ↦ ⟨(p.of.2 b).of⟩)
  invFun q := ⟨(fun a ↦ (q.1 a).of, fun b ↦ ⟨(q.2 b).of⟩)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {_ _} := by
    change ((∀ a, _ ≤ _) ∧ (∀ b, _ ≤ _)) ↔ ((∀ a, _ ≤ _) ∧ (∀ b, _ ≤ _))
    rfl

/-- `dualProdFamilyOrderIso` is equivariant for the right `Q`-semimodule action. -/
theorem dualProdFamilyOrderIso_smul (A B : Type*) (x : RevQuantale Q)
    (p : DualSemimodule ((A → Q) × (B → RevOpQuantale Q))) :
    dualProdFamilyOrderIso A B (x • p) = x • dualProdFamilyOrderIso A B p := by
  refine Prod.ext (funext fun a ↦ DualSemimodule.ext ?_) (funext fun b ↦ RevQuantale.ext ?_)
  · simp [dualProdFamilyOrderIso]
  · simp [dualProdFamilyOrderIso, RevQuantale.of_mul]

end Products

end StandardExamples

section ProofTypoCounterexample

/-- Witness that the copower `•` (unlike the power `smPower`) does not send scalar suprema to
infima: in `TruthVal` acting on itself, `(sSup {⊥, ⊤}) • ⊤ = ⊤ ≠ ⊥ = ⨅ x ∈ {⊥, ⊤}, x • ⊤`. -/
theorem not_sSup_smul_eq_iInf_truthVal :
    (sSup ({⊥, ⊤} : Set TruthVal)) • (⊤ : TruthVal) ≠
      ⨅ x ∈ ({⊥, ⊤} : Set TruthVal), x • (⊤ : TruthVal) := by
  have hL : (sSup ({⊥, ⊤} : Set TruthVal)) • (⊤ : TruthVal) = ⊤ := by
    rw [sSup_pair, bot_sup_eq]
    rfl
  have hR : (⨅ x ∈ ({⊥, ⊤} : Set TruthVal), x • (⊤ : TruthVal)) = ⊥ := by
    apply le_antisymm _ bot_le
    exact iInf₂_le (⊥ : TruthVal) (Set.mem_insert ⊥ {⊤})
  rw [hL, hR]
  decide

end ProofTypoCounterexample

end Papers.arxiv_1909_07620
