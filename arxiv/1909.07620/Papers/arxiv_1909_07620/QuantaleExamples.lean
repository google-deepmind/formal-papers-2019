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
public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Order.CompleteLattice.Basic
public import Papers.arxiv_1909_07620.Quantales

import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Data.Int.Order.Basic
import Mathlib.Order.GaloisConnection.Basic

/-!
# Nonnegative and Discrete Tropical Quantales

This module develops the Lawvere (nonnegative min-plus) quantale, its nonpositive max-plus
counterpart, and discrete integer and natural tropical quantales from Section 2 of Soichiro Fujii,
*Enriched categories and tropical mathematics*, `arXiv:1909.07620v2`, proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_1909_07620.NNRMin`: the Lawvere (nonnegative min-plus) quantale
  `([0, ∞], ≥, 0, +)` with truncated-subtraction residuation, its isomorphism with the nonpositive
  max-plus quantale `NPRMax`, and the nonexistence of a quantale on `([0, ∞], ≤)` extending `+`.
- `Papers.arxiv_1909_07620.ZMax`, `ZMin`, `NNZMin`: discrete integer max-plus and min-plus
  quantales (with `ZMax ≃o ZMin` and `ZMax ≃* ZMin`) and the discrete nonnegative min-plus quantale
  over `ℕ∞`.

## Source correspondence

Formalizes Section 2 (`sec:quantale`, lines 429–445 of `0paper.tex`) of `arXiv:1909.07620v2`:
the nonnegative min-plus (Lawvere) quantale, the nonpositive max-plus quantale and impossibility
of a nonnegative max-plus quantale, and the discrete variants of `RMax` (`≅ RMin`) and `NNRMin`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1909_07620

section NNRMin

/-- The nonnegative min-plus (Lawvere) quantale `([0, ∞], ≥, 0, +)`. -/
@[ext]
structure NNRMin where
  /-- Underlying extended nonnegative real in `[0, ∞]`. -/
  toENNReal : ENNReal

namespace NNRMin

/-- Order-embedding coordinate `x ↦ OrderDual.toDual x.toENNReal` into `ENNRealᵒᵈ`. -/
def toENNRealDual (x : NNRMin) : ENNRealᵒᵈ := OrderDual.toDual x.toENNReal

instance instLE : LE NNRMin := ⟨fun x y ↦ y.toENNReal ≤ x.toENNReal⟩
instance instLT : LT NNRMin := ⟨fun x y ↦ y.toENNReal < x.toENNReal⟩
instance instMax : Max NNRMin := ⟨fun x y ↦ ⟨x.toENNReal ⊓ y.toENNReal⟩⟩
instance instMin : Min NNRMin := ⟨fun x y ↦ ⟨x.toENNReal ⊔ y.toENNReal⟩⟩
instance instSupSet : SupSet NNRMin := ⟨fun S ↦ ⟨sInf (toENNReal '' S)⟩⟩
instance instInfSet : InfSet NNRMin := ⟨fun S ↦ ⟨sSup (toENNReal '' S)⟩⟩
instance instTop : Top NNRMin := ⟨⟨0⟩⟩
instance instBot : Bot NNRMin := ⟨⟨⊤⟩⟩

instance instCompleteLattice : CompleteLattice NNRMin :=
  Function.Injective.completeLattice toENNRealDual
    (fun _ _ h ↦ NNRMin.ext (OrderDual.toDual.injective h))
    (fun {_ _} ↦ Iff.rfl) (fun {_ _} ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun S ↦ dual_sInf_image_eq toENNReal S) (fun S ↦ dual_sSup_image_eq toENNReal S) rfl rfl

/-- Order characterization in `NNRMin`: `x ≤ y` iff `y.toENNReal ≤ x.toENNReal`. -/
@[simp, grind =]
theorem le_iff {x y : NNRMin} : x ≤ y ↔ y.toENNReal ≤ x.toENNReal :=
  Iff.rfl

/-- Strict order characterization in `NNRMin`. -/
@[simp, grind =]
theorem lt_iff {x y : NNRMin} : x < y ↔ y.toENNReal < x.toENNReal :=
  Iff.rfl

/-- `⊥` in `NNRMin` is `⊤` (`∞`). -/
@[simp, grind =]
theorem toENNReal_bot : (⊥ : NNRMin).toENNReal = ⊤ := rfl

/-- `⊤` in `NNRMin` is `0`. -/
@[simp, grind =]
theorem toENNReal_top : (⊤ : NNRMin).toENNReal = 0 := rfl

/-- `sSup` in `NNRMin` is `sInf (toENNReal '' S)`. -/
@[simp, grind =]
theorem toENNReal_sSup (S : Set NNRMin) : (sSup S).toENNReal = sInf (toENNReal '' S) := rfl

/-- `sInf` in `NNRMin` is `sSup (toENNReal '' S)`. -/
@[simp, grind =]
theorem toENNReal_sInf (S : Set NNRMin) : (sInf S).toENNReal = sSup (toENNReal '' S) := rfl

/-- Commutative monoid structure on `NNRMin` with unit `0` and multiplication `+`. -/
instance instCommMonoid : CommMonoid NNRMin where
  one := ⟨0⟩
  mul x y := ⟨x.toENNReal + y.toENNReal⟩
  one_mul x := NNRMin.ext (zero_add x.toENNReal)
  mul_one x := NNRMin.ext (add_zero x.toENNReal)
  mul_assoc x y z := NNRMin.ext (add_assoc x.toENNReal y.toENNReal z.toENNReal)
  mul_comm x y := NNRMin.ext (add_comm x.toENNReal y.toENNReal)

/-- Underlying extended nonnegative real of `1 : NNRMin` is `0`. -/
@[simp, grind =]
theorem toENNReal_one : (1 : NNRMin).toENNReal = 0 := rfl

/-- Underlying extended nonnegative real of `x * y` in `NNRMin`. -/
@[simp, grind =]
theorem toENNReal_mul (x y : NNRMin) : (x * y).toENNReal = x.toENNReal + y.toENNReal := rfl

private theorem galoisConnection_mul (x : NNRMin) :
    GaloisConnection (x * ·) (fun z : NNRMin ↦ ⟨z.toENNReal - x.toENNReal⟩) :=
  fun y z ↦ by
    change z.toENNReal ≤ x.toENNReal + y.toENNReal ↔ z.toENNReal - x.toENNReal ≤ y.toENNReal
    exact tsub_le_iff_left.symm

/-- `NNRMin` is a quantale (the Lawvere quantale). -/
instance instIsQuantale : IsQuantale NNRMin where
  mul_sSup_distrib x _ := (galoisConnection_mul x).l_sSup
  sSup_mul_distrib S y := by
    rw [mul_comm, (galoisConnection_mul y).l_sSup]
    exact iSup_congr fun x ↦ iSup_congr fun _ ↦ mul_comm y x

open scoped Quantale

/-- Residuation in `NNRMin` is extended truncated subtraction:
`y ⇨ᵣ z = ⟨z.toENNReal - y.toENNReal⟩`. -/
theorem rightMulResiduation_eq (y z : NNRMin) :
    y ⇨ᵣ z = ⟨z.toENNReal - y.toENNReal⟩ := by
  apply eq_of_forall_le_iff
  intro x
  rw [Quantale.le_rightMulResiduation_iff]
  exact galoisConnection_mul y x z

/-- Underlying `ENNReal` of residuation in `NNRMin`:
`(y ⇨ᵣ z).toENNReal = z.toENNReal - y.toENNReal`. -/
@[simp]
theorem toENNReal_rightMulResiduation (y z : NNRMin) :
    (y ⇨ᵣ z).toENNReal = z.toENNReal - y.toENNReal :=
  congrArg toENNReal (rightMulResiduation_eq y z)

/-- Nonexistence of a quantale structure on `([0, ∞], ≤)` whose multiplication extends ordinary
addition (`0 * x = x` for all `x`). -/
theorem not_exists_quantale_ennreal_with_zero_mul (instSemigroup : Semigroup ENNReal)
    (instQuantale : @IsQuantale ENNReal instSemigroup _)
    (hzero : ∀ x : ENNReal, instSemigroup.mul 0 x = x) :
    False := by
  have h1 : instSemigroup.mul (⊥ : ENNReal) 1 = ⊥ :=
    @Quantale.bot_mul ENNReal instSemigroup _ instQuantale 1
  change instSemigroup.mul 0 1 = 0 at h1
  rw [hzero 1] at h1
  exact one_ne_zero h1

end NNRMin

/-- The nonpositive max-plus quantale `([-∞, 0], ≤, 0, +)` as the subtype `{x : RMax // x ≤ 1}`. -/
@[ext]
structure NPRMax where
  /-- Underlying nonpositive element of `RMax`. -/
  val : RMax
  /-- Nonpositivity bound `val ≤ 1` (`val.toEReal ≤ 0`). -/
  le_one : val ≤ 1

namespace NPRMax

instance instCompleteLattice : CompleteLattice NPRMax :=
  let instPO : PartialOrder NPRMax := PartialOrder.lift val (fun _ _ h ↦ NPRMax.ext h)
  let instSup : SupSet NPRMax :=
    ⟨fun S ↦ ⟨sSup (val '' S), sSup_le fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.le_one⟩⟩
  @completeLatticeOfSup NPRMax instPO instSup fun S ↦
    ⟨fun x hx ↦ (le_sSup (s := val '' S) ⟨x, hx, rfl⟩ : x.val ≤ sSup (val '' S)),
     fun y hy ↦ (sSup_le fun _ ⟨x, hx, h⟩ ↦ h ▸ (hy hx : x.val ≤ y.val) :
       sSup (val '' S) ≤ y.val)⟩

/-- Order characterization in `NPRMax`: `x ≤ y ↔ x.val ≤ y.val`. -/
@[simp, grind =]
theorem le_iff {x y : NPRMax} : x ≤ y ↔ x.val ≤ y.val :=
  Iff.rfl

/-- `sSup` in `NPRMax` is computed in `RMax`. -/
@[simp, grind =]
theorem val_sSup (S : Set NPRMax) : (sSup S).val = sSup (val '' S) := rfl

/-- Commutative monoid structure on `NPRMax` inherited from `RMax`. -/
instance instCommMonoid : CommMonoid NPRMax where
  one := ⟨1, le_rfl⟩
  mul x y := ⟨x.val * y.val, by
    calc
      x.val * y.val ≤ 1 * 1 := mul_le_mul' x.le_one y.le_one
      _ = 1 := one_mul 1⟩
  one_mul x := NPRMax.ext (one_mul x.val)
  mul_one x := NPRMax.ext (mul_one x.val)
  mul_assoc x y z := NPRMax.ext (mul_assoc x.val y.val z.val)
  mul_comm x y := NPRMax.ext (mul_comm x.val y.val)

/-- Underlying `RMax` of `x * y` in `NPRMax`. -/
@[simp, grind =]
theorem val_mul (x y : NPRMax) : (x * y).val = x.val * y.val := rfl

/-- Order isomorphism `NNRMin ≃o NPRMax` induced by `x ↦ -x`. -/
def ofNNRMinOrderIso : NNRMin ≃o NPRMax where
  toFun x := ⟨⟨-(x.toENNReal : EReal)⟩, by
    change -(x.toENNReal : EReal) ≤ 0
    have h0 : (0 : EReal) ≤ (x.toENNReal : EReal) := EReal.coe_ennreal_nonneg x.toENNReal
    simpa using EReal.neg_le_neg_iff.mpr h0⟩
  invFun y := ⟨(-y.val.toEReal).toENNReal⟩
  left_inv x := NNRMin.ext (by simp)
  right_inv y := by
    apply NPRMax.ext (RMax.ext _)
    change -((-y.val.toEReal).toENNReal : EReal) = y.val.toEReal
    have h0 : y.val.toEReal ≤ 0 := y.le_one
    have hnn : (0 : EReal) ≤ -y.val.toEReal := by
      simpa using EReal.neg_le_neg_iff.mpr h0
    rw [EReal.coe_toENNReal hnn, neg_neg]
  map_rel_iff' {x y} := by
    change -(x.toENNReal : EReal) ≤ -(y.toENNReal : EReal) ↔ y.toENNReal ≤ x.toENNReal
    rw [EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]

/-- Multiplicative isomorphism `NNRMin ≃* NPRMax` induced by `x ↦ -x`. -/
def ofNNRMinMulEquiv : NNRMin ≃* NPRMax where
  toEquiv := ofNNRMinOrderIso.toEquiv
  map_mul' x y := by
    apply NPRMax.ext (RMax.ext _)
    change -((x.toENNReal + y.toENNReal : ENNReal) : EReal) =
      -(x.toENNReal : EReal) + -(y.toENNReal : EReal)
    rw [EReal.coe_ennreal_add]
    rcases x with ⟨xe⟩
    rcases y with ⟨ye⟩
    cases xe with
    | top =>
      cases ye with
      | top => simp
      | coe yr => simp
    | coe xr =>
      cases ye with
      | top => simp
      | coe yr =>
        change -(((xr : ℝ) : EReal) + ((yr : ℝ) : EReal)) =
          -((xr : ℝ) : EReal) + -((yr : ℝ) : EReal)
        rw [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add]
        congr 1
        ring

private theorem galoisConnection_mul (x : NPRMax) :
    GaloisConnection (x * ·)
      (fun z : NPRMax ↦ ofNNRMinOrderIso
        ⟨(ofNNRMinOrderIso.symm z).toENNReal - (ofNNRMinOrderIso.symm x).toENNReal⟩) := by
  intro y z
  dsimp only
  have hmul : x * y = ofNNRMinOrderIso (ofNNRMinOrderIso.symm x * ofNNRMinOrderIso.symm y) := by
    calc
      x * y = ofNNRMinMulEquiv (ofNNRMinOrderIso.symm x) *
          ofNNRMinMulEquiv (ofNNRMinOrderIso.symm y) := by
        change x * y = ofNNRMinOrderIso (ofNNRMinOrderIso.symm x) *
          ofNNRMinOrderIso (ofNNRMinOrderIso.symm y)
        simp
      _ = ofNNRMinMulEquiv (ofNNRMinOrderIso.symm x * ofNNRMinOrderIso.symm y) :=
        (map_mul ofNNRMinMulEquiv _ _).symm
      _ = ofNNRMinOrderIso (ofNNRMinOrderIso.symm x * ofNNRMinOrderIso.symm y) := rfl
  rw [hmul, ← ofNNRMinOrderIso.apply_symm_apply z, ofNNRMinOrderIso.le_iff_le,
    ← ofNNRMinOrderIso.apply_symm_apply y, ofNNRMinOrderIso.le_iff_le]
  simp only [OrderIso.symm_apply_apply]
  change (ofNNRMinOrderIso.symm z).toENNReal ≤
      (ofNNRMinOrderIso.symm x).toENNReal + (ofNNRMinOrderIso.symm y).toENNReal ↔
    (ofNNRMinOrderIso.symm z).toENNReal - (ofNNRMinOrderIso.symm x).toENNReal ≤
      (ofNNRMinOrderIso.symm y).toENNReal
  exact tsub_le_iff_left.symm

/-- `NPRMax` is a quantale. -/
instance instIsQuantale : IsQuantale NPRMax where
  mul_sSup_distrib x _ := (galoisConnection_mul x).l_sSup
  sSup_mul_distrib S y := by
    rw [mul_comm, (galoisConnection_mul y).l_sSup]
    exact iSup_congr fun x ↦ iSup_congr fun _ ↦ mul_comm y x

end NPRMax

end NNRMin

section DiscreteVariants

/-- The discrete max-plus quantale `ℤ ∪ {-∞, +∞}` (`WithTop (WithBot ℤ)`). -/
@[ext]
structure ZMax where
  /-- Underlying element of `WithTop (WithBot ℤ)`. -/
  toWithTopBot : WithTop (WithBot ℤ)

namespace ZMax

instance instLE : LE ZMax := ⟨fun x y ↦ x.toWithTopBot ≤ y.toWithTopBot⟩
instance instLT : LT ZMax := ⟨fun x y ↦ x.toWithTopBot < y.toWithTopBot⟩
instance instMax : Max ZMax := ⟨fun x y ↦ ⟨x.toWithTopBot ⊔ y.toWithTopBot⟩⟩
instance instMin : Min ZMax := ⟨fun x y ↦ ⟨x.toWithTopBot ⊓ y.toWithTopBot⟩⟩
instance instSupSet : SupSet ZMax := ⟨fun S ↦ ⟨sSup (toWithTopBot '' S)⟩⟩
instance instInfSet : InfSet ZMax := ⟨fun S ↦ ⟨sInf (toWithTopBot '' S)⟩⟩
instance instTop : Top ZMax := ⟨⟨⊤⟩⟩
instance instBot : Bot ZMax := ⟨⟨⊥⟩⟩

instance instCompleteLattice : CompleteLattice ZMax :=
  Function.Injective.completeLattice ZMax.toWithTopBot (fun _ _ ↦ ZMax.ext)
    (fun {_ _} ↦ Iff.rfl) (fun {_ _} ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ sSup_image) (fun _ ↦ sInf_image) rfl rfl

/-- Embed an integer into `WithTop (WithBot ℤ)`. -/
def coeInt (n : ℤ) : WithTop (WithBot ℤ) := (((n : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ))

/-- Addition on `WithTop (WithBot ℤ)` extending `ℤ`-addition with `-∞` absorbing `+∞`. -/
def addExt : WithTop (WithBot ℤ) → WithTop (WithBot ℤ) → WithTop (WithBot ℤ)
  | (⊥ : WithTop (WithBot ℤ)), _ => ⊥
  | _, (⊥ : WithTop (WithBot ℤ)) => ⊥
  | (⊤ : WithTop (WithBot ℤ)), _ => ⊤
  | _, (⊤ : WithTop (WithBot ℤ)) => ⊤
  | ((a : ℤ) : WithBot ℤ), ((b : ℤ) : WithBot ℤ) => coeInt (a + b)

private theorem addExt_bot_left (y : WithTop (WithBot ℤ)) : addExt ⊥ y = ⊥ := by
  cases y with
  | top => rfl
  | coe y => cases y <;> rfl

private theorem addExt_bot_right (x : WithTop (WithBot ℤ)) : addExt x ⊥ = ⊥ := by
  cases x with
  | top => rfl
  | coe x => cases x <;> rfl

private theorem addExt_zero_left (x : WithTop (WithBot ℤ)) : addExt (coeInt 0) x = x := by
  cases x with
  | top => rfl
  | coe x =>
    cases x with
    | bot => rfl
    | coe b => change coeInt (0 + b) = coeInt b; simp [coeInt]

private theorem addExt_comm (x y : WithTop (WithBot ℤ)) : addExt x y = addExt y x := by
  cases x with
  | top => cases y with | top => rfl | coe y => cases y <;> rfl
  | coe x =>
    cases x with
    | bot => cases y with | top => rfl | coe y => cases y <;> rfl
    | coe a =>
      cases y with
      | top => rfl
      | coe y =>
        cases y with
        | bot => rfl
        | coe b => change coeInt (a + b) = coeInt (b + a); rw [add_comm a b]

private theorem addExt_assoc (x y z : WithTop (WithBot ℤ)) :
    addExt (addExt x y) z = addExt x (addExt y z) := by
  cases x with
  | top =>
    cases y with
    | top => cases z with | top => rfl | coe z => cases z <;> rfl
    | coe y =>
      cases y with
      | bot => rfl
      | coe b => cases z with | top => rfl | coe z => cases z <;> rfl
  | coe x =>
    cases x with
    | bot => rfl
    | coe a =>
      cases y with
      | top => cases z with | top => rfl | coe z => cases z <;> rfl
      | coe y =>
        cases y with
        | bot => rfl
        | coe b =>
          cases z with
          | top => rfl
          | coe z =>
            cases z with
            | bot => rfl
            | coe c => change coeInt (a + b + c) = coeInt (a + (b + c)); rw [add_assoc]

/-- Commutative monoid structure on `ZMax`. -/
instance instCommMonoid : CommMonoid ZMax where
  one := ⟨coeInt 0⟩
  mul x y := ⟨addExt x.toWithTopBot y.toWithTopBot⟩
  one_mul x := ZMax.ext (by exact addExt_zero_left x.toWithTopBot)
  mul_one x := ZMax.ext (by exact (addExt_comm _ _).trans (addExt_zero_left x.toWithTopBot))
  mul_assoc x y z := ZMax.ext (by exact addExt_assoc x.toWithTopBot y.toWithTopBot z.toWithTopBot)
  mul_comm x y := ZMax.ext (by exact addExt_comm x.toWithTopBot y.toWithTopBot)

/-- Subtraction residual on `WithTop (WithBot ℤ)` right-adjoint to `addExt a`. -/
def subExt (a c : WithTop (WithBot ℤ)) : WithTop (WithBot ℤ) :=
  match a, c with
  | (⊥ : WithTop (WithBot ℤ)), _ => ⊤
  | _, (⊤ : WithTop (WithBot ℤ)) => ⊤
  | (⊤ : WithTop (WithBot ℤ)), _ => ⊥
  | _, (⊥ : WithTop (WithBot ℤ)) => ⊥
  | ((x : ℤ) : WithBot ℤ), ((z : ℤ) : WithBot ℤ) => coeInt (z - x)

private theorem coeInt_ne_bot (n : ℤ) : coeInt n ≠ ⊥ := by
  simp [coeInt]

private theorem coeInt_ne_top (n : ℤ) : coeInt n ≠ ⊤ := by
  simp [coeInt]

private theorem addExt_le_iff_le_subExt (a b c : WithTop (WithBot ℤ)) :
    addExt a b ≤ c ↔ b ≤ subExt a c := by
  cases a with
  | top =>
    cases b with
    | top =>
      cases c with
      | top => simp [addExt, subExt]
      | coe c => cases c <;> simp [addExt, subExt]
    | coe b =>
      cases b with
      | bot => simp [addExt_bot_right, subExt]
      | coe b =>
        cases c with
        | top => simp [addExt, subExt]
        | coe c => cases c <;> simp [addExt, subExt]
  | coe a =>
    cases a with
    | bot => simp [addExt_bot_left, subExt]
    | coe a =>
      cases b with
      | top =>
        cases c with
        | top => simp [addExt, subExt]
        | coe c => cases c <;> simp [addExt, subExt, coeInt_ne_top]
      | coe b =>
        cases b with
        | bot => simp [addExt_bot_right, subExt]
        | coe b =>
          cases c with
          | top => simp [addExt, subExt]
          | coe c =>
            cases c with
            | bot => simp [addExt, subExt, coeInt_ne_bot]
            | coe c =>
              change coeInt (a + b) ≤ coeInt c ↔ coeInt b ≤ coeInt (c - a)
              change (((a + b : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) ≤
                (((c : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) ↔
                (((b : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) ≤
                (((c - a : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ))
              simp only [WithTop.coe_le_coe, WithBot.coe_le_coe, le_sub_iff_add_le']

private theorem galoisConnection_mul (x : ZMax) :
    GaloisConnection (x * ·) (fun z : ZMax ↦ ⟨subExt x.toWithTopBot z.toWithTopBot⟩) :=
  fun y z ↦ addExt_le_iff_le_subExt x.toWithTopBot y.toWithTopBot z.toWithTopBot

/-- `ZMax` is a quantale (discrete max-plus quantale over `ℤ`). -/
instance instIsQuantale : IsQuantale ZMax where
  mul_sSup_distrib x _ := (galoisConnection_mul x).l_sSup
  sSup_mul_distrib S y := by
    rw [mul_comm, (galoisConnection_mul y).l_sSup]
    exact iSup_congr fun x ↦ iSup_congr fun _ ↦ mul_comm y x

end ZMax

/-- The discrete min-plus quantale `(ℤ ∪ {-∞, +∞}, ≥, 0, +)` isomorphic to `ZMax` via negation. -/
@[ext]
structure ZMin where
  /-- Underlying element of `WithTop (WithBot ℤ)`. -/
  toWithTopBot : WithTop (WithBot ℤ)

namespace ZMin

/-- Order-reversing involution `x ↦ -x` on `WithTop (WithBot ℤ)`. -/
def negExt : WithTop (WithBot ℤ) → WithTop (WithBot ℤ)
  | (⊤ : WithTop (WithBot ℤ)) => ⊥
  | ((⊥ : WithBot ℤ) : WithTop (WithBot ℤ)) => ⊤
  | (((n : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) => ZMax.coeInt (-n)

/-- `negExt` is an involution on `WithTop (WithBot ℤ)`. -/
@[simp]
theorem negExt_negExt (x : WithTop (WithBot ℤ)) : negExt (negExt x) = x := by
  cases x with
  | top => rfl
  | coe x =>
    cases x with
    | bot => rfl
    | coe n => change ZMax.coeInt (- -n) = ZMax.coeInt n; simp

/-- `negExt` reverses the order on `WithTop (WithBot ℤ)`. -/
theorem negExt_le_negExt_iff {x y : WithTop (WithBot ℤ)} :
    negExt x ≤ negExt y ↔ y ≤ x := by
  cases x with
  | top =>
    cases y with
    | top => simp [negExt]
    | coe y => cases y <;> simp [negExt]
  | coe x =>
    cases x with
    | bot =>
      cases y with
      | top => simp [negExt]
      | coe y => cases y <;> simp [negExt, ZMax.coeInt]
    | coe a =>
      cases y with
      | top => simp [negExt, ZMax.coeInt]
      | coe y =>
        cases y with
        | bot => simp [negExt, ZMax.coeInt]
        | coe b =>
          change ZMax.coeInt (-a) ≤ ZMax.coeInt (-b) ↔ _
          change (((-a : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) ≤
            (((-b : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) ↔ _
          simp only [WithTop.coe_le_coe, WithBot.coe_le_coe, neg_le_neg_iff]

/-- Order-embedding coordinate into `(WithTop (WithBot ℤ))ᵒᵈ`. -/
def toDualCoord (x : ZMin) : (WithTop (WithBot ℤ))ᵒᵈ := OrderDual.toDual x.toWithTopBot

instance instLE : LE ZMin := ⟨fun x y ↦ y.toWithTopBot ≤ x.toWithTopBot⟩
instance instLT : LT ZMin := ⟨fun x y ↦ y.toWithTopBot < x.toWithTopBot⟩
instance instMax : Max ZMin := ⟨fun x y ↦ ⟨x.toWithTopBot ⊓ y.toWithTopBot⟩⟩
instance instMin : Min ZMin := ⟨fun x y ↦ ⟨x.toWithTopBot ⊔ y.toWithTopBot⟩⟩
instance instSupSet : SupSet ZMin := ⟨fun S ↦ ⟨sInf (toWithTopBot '' S)⟩⟩
instance instInfSet : InfSet ZMin := ⟨fun S ↦ ⟨sSup (toWithTopBot '' S)⟩⟩
instance instTop : Top ZMin := ⟨⟨⊥⟩⟩
instance instBot : Bot ZMin := ⟨⟨⊤⟩⟩

instance instCompleteLattice : CompleteLattice ZMin :=
  Function.Injective.completeLattice toDualCoord
    (fun _ _ h ↦ ZMin.ext (OrderDual.toDual.injective h))
    (fun {_ _} ↦ Iff.rfl) (fun {_ _} ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun S ↦ dual_sInf_image_eq toWithTopBot S) (fun S ↦ dual_sSup_image_eq toWithTopBot S)
    rfl rfl

/-- Commutative monoid structure on `ZMin` transported from `ZMax` via `negExt`. -/
instance instCommMonoid : CommMonoid ZMin where
  one := ⟨ZMax.coeInt 0⟩
  mul x y := ⟨negExt (ZMax.addExt (negExt x.toWithTopBot) (negExt y.toWithTopBot))⟩
  one_mul x := ZMin.ext <| by
    have h1 := congrArg ZMax.toWithTopBot (one_mul (⟨negExt x.toWithTopBot⟩ : ZMax))
    change ZMax.addExt (ZMax.coeInt 0) (negExt x.toWithTopBot) = negExt x.toWithTopBot at h1
    change negExt (ZMax.addExt (ZMax.coeInt 0) (negExt x.toWithTopBot)) = x.toWithTopBot
    rw [h1, negExt_negExt]
  mul_one x := ZMin.ext <| by
    have h1 := congrArg ZMax.toWithTopBot (mul_one (⟨negExt x.toWithTopBot⟩ : ZMax))
    change ZMax.addExt (negExt x.toWithTopBot) (ZMax.coeInt 0) = negExt x.toWithTopBot at h1
    change negExt (ZMax.addExt (negExt x.toWithTopBot) (ZMax.coeInt 0)) = x.toWithTopBot
    rw [h1, negExt_negExt]
  mul_assoc x y z := ZMin.ext <| by
    change negExt (ZMax.addExt (negExt (negExt (ZMax.addExt (negExt x.toWithTopBot)
      (negExt y.toWithTopBot)))) (negExt z.toWithTopBot)) =
      negExt (ZMax.addExt (negExt x.toWithTopBot)
        (negExt (negExt (ZMax.addExt (negExt y.toWithTopBot) (negExt z.toWithTopBot)))))
    rw [negExt_negExt, negExt_negExt]
    have h1 := congrArg ZMax.toWithTopBot
      (mul_assoc (⟨negExt x.toWithTopBot⟩ : ZMax) ⟨negExt y.toWithTopBot⟩ ⟨negExt z.toWithTopBot⟩)
    exact congrArg negExt h1
  mul_comm x y := ZMin.ext <| by
    have h1 := congrArg ZMax.toWithTopBot
      (mul_comm (⟨negExt x.toWithTopBot⟩ : ZMax) ⟨negExt y.toWithTopBot⟩)
    exact congrArg negExt h1

/-- Order isomorphism `ZMax ≃o ZMin` via `x ↦ -x`. -/
def negOrderIso : ZMax ≃o ZMin where
  toFun x := ⟨negExt x.toWithTopBot⟩
  invFun y := ⟨negExt y.toWithTopBot⟩
  left_inv x := ZMax.ext (negExt_negExt x.toWithTopBot)
  right_inv y := ZMin.ext (negExt_negExt y.toWithTopBot)
  map_rel_iff' {x y} := by
    change negExt y.toWithTopBot ≤ negExt x.toWithTopBot ↔ x.toWithTopBot ≤ y.toWithTopBot
    exact negExt_le_negExt_iff

/-- Multiplicative isomorphism `ZMax ≃* ZMin` via `x ↦ -x`. -/
def negMulEquiv : ZMax ≃* ZMin where
  toEquiv := negOrderIso.toEquiv
  map_mul' x y := ZMin.ext <| by
    change negExt (ZMax.addExt x.toWithTopBot y.toWithTopBot) =
      negExt (ZMax.addExt (negExt (negExt x.toWithTopBot)) (negExt (negExt y.toWithTopBot)))
    rw [negExt_negExt, negExt_negExt]

private theorem galoisConnection_mul (x : ZMin) :
    GaloisConnection (x * ·)
      (fun z : ZMin ↦ ⟨negExt (ZMax.subExt (negExt x.toWithTopBot) (negExt z.toWithTopBot))⟩) := by
  intro y z
  change z.toWithTopBot ≤ negExt (ZMax.addExt (negExt x.toWithTopBot) (negExt y.toWithTopBot)) ↔
    negExt (ZMax.subExt (negExt x.toWithTopBot) (negExt z.toWithTopBot)) ≤ y.toWithTopBot
  have hL : z.toWithTopBot ≤ negExt (ZMax.addExt (negExt x.toWithTopBot) (negExt y.toWithTopBot)) ↔
      ZMax.addExt (negExt x.toWithTopBot) (negExt y.toWithTopBot) ≤ negExt z.toWithTopBot := by
    calc z.toWithTopBot ≤ negExt (ZMax.addExt (negExt x.toWithTopBot) (negExt y.toWithTopBot))
      _ ↔ negExt (negExt z.toWithTopBot) ≤
          negExt (ZMax.addExt (negExt x.toWithTopBot) (negExt y.toWithTopBot)) := by
          rw [negExt_negExt]
      _ ↔ ZMax.addExt (negExt x.toWithTopBot) (negExt y.toWithTopBot) ≤ negExt z.toWithTopBot :=
          negExt_le_negExt_iff
  have hR : negExt (ZMax.subExt (negExt x.toWithTopBot) (negExt z.toWithTopBot)) ≤ y.toWithTopBot ↔
      negExt y.toWithTopBot ≤ ZMax.subExt (negExt x.toWithTopBot) (negExt z.toWithTopBot) := by
    calc negExt (ZMax.subExt (negExt x.toWithTopBot) (negExt z.toWithTopBot)) ≤ y.toWithTopBot
      _ ↔ negExt (ZMax.subExt (negExt x.toWithTopBot) (negExt z.toWithTopBot)) ≤
          negExt (negExt y.toWithTopBot) := by rw [negExt_negExt]
      _ ↔ negExt y.toWithTopBot ≤ ZMax.subExt (negExt x.toWithTopBot) (negExt z.toWithTopBot) :=
          negExt_le_negExt_iff
  have hgc : (⟨ZMax.addExt (negExt x.toWithTopBot) (negExt y.toWithTopBot)⟩ : ZMax) ≤
      ⟨negExt z.toWithTopBot⟩ ↔
      (⟨negExt y.toWithTopBot⟩ : ZMax) ≤
        ⟨ZMax.subExt (negExt x.toWithTopBot) (negExt z.toWithTopBot)⟩ := by
    change (⟨negExt x.toWithTopBot⟩ : ZMax) * ⟨negExt y.toWithTopBot⟩ ≤ ⟨negExt z.toWithTopBot⟩ ↔ _
    exact (ZMax.galoisConnection_mul ⟨negExt x.toWithTopBot⟩)
      ⟨negExt y.toWithTopBot⟩ ⟨negExt z.toWithTopBot⟩
  exact hL.trans (hgc.trans hR.symm)

/-- `ZMin` is a quantale (discrete min-plus quantale over `ℤ`). -/
instance instIsQuantale : IsQuantale ZMin where
  mul_sSup_distrib x _ := (galoisConnection_mul x).l_sSup
  sSup_mul_distrib S y := by
    rw [mul_comm, (galoisConnection_mul y).l_sSup]
    exact iSup_congr fun x ↦ iSup_congr fun _ ↦ mul_comm y x

end ZMin

/-- The discrete nonnegative min-plus quantale `(ℕ∞, ≥, 0, +)`. -/
@[ext]
structure NNZMin where
  /-- Underlying element of `ℕ∞`. -/
  toENat : ℕ∞

namespace NNZMin

/-- Order-embedding coordinate `x ↦ OrderDual.toDual x.toENat` into `ℕ∞ᵒᵈ`. -/
def toENatDual (x : NNZMin) : ℕ∞ᵒᵈ := OrderDual.toDual x.toENat

instance instLE : LE NNZMin := ⟨fun x y ↦ y.toENat ≤ x.toENat⟩
instance instLT : LT NNZMin := ⟨fun x y ↦ y.toENat < x.toENat⟩
instance instMax : Max NNZMin := ⟨fun x y ↦ ⟨x.toENat ⊓ y.toENat⟩⟩
instance instMin : Min NNZMin := ⟨fun x y ↦ ⟨x.toENat ⊔ y.toENat⟩⟩
instance instSupSet : SupSet NNZMin := ⟨fun S ↦ ⟨sInf (toENat '' S)⟩⟩
instance instInfSet : InfSet NNZMin := ⟨fun S ↦ ⟨sSup (toENat '' S)⟩⟩
instance instTop : Top NNZMin := ⟨⟨0⟩⟩
instance instBot : Bot NNZMin := ⟨⟨⊤⟩⟩

instance instCompleteLattice : CompleteLattice NNZMin :=
  Function.Injective.completeLattice toENatDual
    (fun _ _ h ↦ NNZMin.ext (OrderDual.toDual.injective h))
    (fun {_ _} ↦ Iff.rfl) (fun {_ _} ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun S ↦ dual_sInf_image_eq toENat S) (fun S ↦ dual_sSup_image_eq toENat S) rfl rfl

/-- Order characterization in `NNZMin`: `x ≤ y ↔ y.toENat ≤ x.toENat`. -/
@[simp, grind =]
theorem le_iff {x y : NNZMin} : x ≤ y ↔ y.toENat ≤ x.toENat :=
  Iff.rfl

/-- Commutative monoid structure on `NNZMin` with unit `0` and multiplication `+`. -/
instance instCommMonoid : CommMonoid NNZMin where
  one := ⟨0⟩
  mul x y := ⟨x.toENat + y.toENat⟩
  one_mul x := NNZMin.ext (zero_add x.toENat)
  mul_one x := NNZMin.ext (add_zero x.toENat)
  mul_assoc x y z := NNZMin.ext (add_assoc x.toENat y.toENat z.toENat)
  mul_comm x y := NNZMin.ext (add_comm x.toENat y.toENat)

private theorem galoisConnection_mul (x : NNZMin) :
    GaloisConnection (x * ·) (fun z : NNZMin ↦ ⟨z.toENat - x.toENat⟩) :=
  fun y z ↦ by
    change z.toENat ≤ x.toENat + y.toENat ↔ z.toENat - x.toENat ≤ y.toENat
    exact tsub_le_iff_left.symm

/-- `NNZMin` is a quantale (discrete Lawvere quantale over `ℕ∞`). -/
instance instIsQuantale : IsQuantale NNZMin where
  mul_sSup_distrib x _ := (galoisConnection_mul x).l_sSup
  sSup_mul_distrib S y := by
    rw [mul_comm, (galoisConnection_mul y).l_sSup]
    exact iSup_congr fun x ↦ iSup_congr fun _ ↦ mul_comm y x

end NNZMin

end DiscreteVariants

end Papers.arxiv_1909_07620
