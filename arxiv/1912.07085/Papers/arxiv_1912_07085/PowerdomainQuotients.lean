module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomáš Gonda, Robert W. Spekkens, "Monotones
   in General Resource Theories", arXiv:1912.07085 (v3), https://arxiv.org/abs/1912.07085, DOI:
   https://doi.org/10.32408/compositionality-5-7. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1912_07085.Informativeness
import Mathlib.Logic.Function.Basic
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Ordering Sets of Resources, Quotient Poset Isomorphisms, and Formalization Notes Counterexamples

Formalization of Appendix A (`sections/Proofs.tex`, lines 167–271) of Gonda and Spekkens,
*Monotones in General Resource Theories* (`arXiv:1912.07085v3`), together with compiling
counterexamples for all source discrepancies documented in `README.md` (`## Formalization Notes`),
under standard Lean axioms:

1. **First isomorphism theorem for preordered sets (Appendix A)**:
   - Repaired Theorem 69 (`sections/Proofs.tex`, lines 214–243, Eqs. (142)–(145)) in both
     domain-induced kernel-quotient form (`preorderFirstIsomorphism`, matching Eq. (144)
     `[a₁] ≤ [a₂] ↔ a₁ ≤ a₂`) and antisymmetrization form
     (`preorderFirstIsomorphismAntisymmetrization`) for order-preserving and order-reflecting maps
     `(φ : α →o β) (hφ : ∀ ⦃a a' : α⦄, φ a ≤ φ a' → a ≤ a')`.
2. **Powerdomain quotient poset isomorphisms and singleton restrictions (`sections/Proofs.tex`,
   lines 167–176, 245–271)**:
   - Kernels of `freeImageHom` (`↓`) and `freePreimageHom` (`↑`) on resources and on
     `EnhSet` / `DegSet` (Lemmas 70 and 72).
   - Order-reflection of `freeImageHom`, `freePreimageHom`, `EnhSet.lowerClosureHom`, and
     `DegSet.upperClosureHom`, and derivation of the quotient poset isomorphisms
     `(𝒫(R), ⪰)/~ ≃o (𝒫(R), ⪰_enh)/~_enh ≃o LowerSet RT.Res` and
     `(𝒫(R), ⪰_deg)/~_deg ≃o UpperSet RT.Res` (`setConvQuotientIsoEnhSetQuotient`,
     `setConvQuotientIsoLowerSet`, `enhSetQuotientIsoLowerSet`, `degSetQuotientIsoUpperSet`).
   - Restriction order isomorphisms (`Proofs.tex`, line 174) identifying `(R, ⪰)/~`
     (`Antisymmetrization RT.Res (· ≤ ·)`) with the subposets of principal free images
     (`resQuotientIsoRangeFreeImage`), principal free preimages
     (`resQuotientIsoRangeFreePreimage`), and singleton equivalence classes in all three set
     quotients (`resQuotientIsoSingletonSetConv`, `resQuotientIsoSingletonEnhSet`,
     `resQuotientIsoSingletonDegSet`), plus `singleton_orders_agree` (lines 175–176).
3. **Compiling counterexamples for `README.md` (`## Formalization Notes`)**:
   - Example 35 (`counterexample_enh_reals_sup_inf`).
   - Proposition 64 and Corollary 66 (`counterexample_moreInformative_yield_empty_domain`,
     `counterexample_moreInformative_yield_bot`,
     `counterexample_moreInformative_yield_infinite`,
     `counterexample_moreInformative_yield_strict_subset`,
     `counterexample_moreInformative_yieldOn_union_infinite`).
   - Example 68 ("chains admit a most informative function") on uncountable chains
     (`counterexample_uncountable_chain_no_most_informative_monotone`).
   - Theorem 69 without order-reflection (`counterexample_preorderFirstIsomorphism_not_reflecting`).

## Main declarations

- `preorderFirstIsomorphism`, `preorderFirstIsomorphismAntisymmetrization`
- `UniversallyCombinableResourceTheory.freeImageHom`,
  `UniversallyCombinableResourceTheory.freePreimageHom`,
  `UniversallyCombinableResourceTheory.freeImageHom_kernelRel_iff`,
  `UniversallyCombinableResourceTheory.freePreimageHom_kernelRel_iff`,
  `UniversallyCombinableResourceTheory.enhSetQuotientIsoLowerSet`,
  `UniversallyCombinableResourceTheory.degSetQuotientIsoUpperSet`,
  `UniversallyCombinableResourceTheory.setConvQuotientIsoLowerSet`,
  `UniversallyCombinableResourceTheory.setConvQuotientIsoEnhSetQuotient`
- `UniversallyCombinableResourceTheory.resQuotientIsoRangeFreeImage`,
  `UniversallyCombinableResourceTheory.resQuotientIsoRangeFreePreimage`,
  `UniversallyCombinableResourceTheory.resQuotientIsoSingletonSetConv`,
  `UniversallyCombinableResourceTheory.resQuotientIsoSingletonEnhSet`,
  `UniversallyCombinableResourceTheory.resQuotientIsoSingletonDegSet`,
  `UniversallyCombinableResourceTheory.singleton_orders_agree`
- `counterexample_enh_reals_sup_inf`,
  `counterexample_moreInformative_yield_empty_domain`,
  `counterexample_moreInformative_yield_bot`,
  `counterexample_moreInformative_yield_infinite`,
  `counterexample_moreInformative_yield_strict_subset`,
  `counterexample_moreInformative_yieldOn_union_infinite`,
  `counterexample_uncountable_chain_no_most_informative_monotone`,
  `counterexample_preorderFirstIsomorphism_not_reflecting`

## Source correspondence

- `sections/Proofs.tex`:
  - Eqs. (140)–(141) and lines 174–176:
    `setConvQuotientIsoEnhSetQuotient`, `setConvQuotientIsoLowerSet`, `enhSetQuotientIsoLowerSet`,
    `degSetQuotientIsoUpperSet`, `resQuotientIsoRangeFreeImage`, `resQuotientIsoRangeFreePreimage`,
    `resQuotientIsoSingletonSetConv`, `resQuotientIsoSingletonEnhSet`,
    `resQuotientIsoSingletonDegSet`, `singleton_orders_agree`
  - Theorem 69 (Eqs. (142)–(145)):
    `preorderFirstIsomorphism`, `preorderFirstIsomorphismAntisymmetrization`
  - Lemma 70 and Corollary 71:
    `freeImageHom`, `freeImageHom_reflecting`, `freeImageHom_kernelRel_iff`,
    `enhSet_lowerClosureHom_reflecting`, `enhSet_lowerClosureHom_kernelRel_iff`,
    `enhSetQuotientIsoLowerSet`
  - Lemma 72 and Corollary 73:
    `freePreimageHom`, `freePreimageHom_reflecting`, `freePreimageHom_kernelRel_iff`,
    `degSet_upperClosureHom_reflecting`, `degSet_upperClosureHom_kernelRel_iff`,
    `degSetQuotientIsoUpperSet`
-/

public section

open Order Set

namespace Papers.arxiv_1912_07085

/-! ### Appendix A: First Isomorphism Theorem for Preordered Sets and Powerdomain Quotients -/

section AppendixA

/-- **Repaired first isomorphism theorem for preordered sets (kernel-quotient form)**
(Theorem 69, Eqs. (143)–(144)):
for any order-preserving and order-reflecting map `φ : α →o β`, the quotient `φ.KernelQuotient`
equipped with the domain-induced partial order `[a₁] ≤ [a₂] ↔ a₁ ≤ a₂`
(`φ.kernelQuotientPartialOrder hφ`) is canonically order-isomorphic to
`Antisymmetrization (Set.range φ) (· ≤ ·)`. -/
noncomputable def preorderFirstIsomorphism {α β : Type*} [Preorder α] [Preorder β] (φ : α →o β)
    (hφ : ∀ ⦃a a' : α⦄, φ a ≤ φ a' → a ≤ a') :
    let _ := φ.kernelQuotientPartialOrder hφ
    φ.KernelQuotient ≃o Antisymmetrization (Set.range φ) (· ≤ ·) :=
  φ.kernelAntisymmetrizationIsoRange hφ

/-- **Repaired first isomorphism theorem for preordered sets (antisymmetrization form)**
(Theorem 69): when `φ : α →o β` is
both order-preserving and order-reflecting, `φ.kernelRel` coincides with `AntisymmRel (· ≤ ·)` on
`α`, and `Antisymmetrization α (· ≤ ·)` is canonically order-isomorphic to
`Antisymmetrization (Set.range φ) (· ≤ ·)`. -/
noncomputable def preorderFirstIsomorphismAntisymmetrization {α β : Type*} [Preorder α] [Preorder β]
    (φ : α →o β) (hφ : ∀ ⦃a a' : α⦄, φ a ≤ φ a' → a ≤ a') :
    Antisymmetrization α (· ≤ ·) ≃o Antisymmetrization (Set.range φ) (· ≤ ·) :=
  φ.antisymmetrizationIsoRange hφ

namespace UniversallyCombinableResourceTheory

variable {R : Type*} (RT : UniversallyCombinableResourceTheory R)

/-- Free image map `↓ : RT.Res →o LowerSet RT.Res` as an order homomorphism. -/
def freeImageHom : RT.Res →o LowerSet RT.Res where
  toFun x := RT.freeImage x.val
  monotone' := RT.freeImage_monotone

/-- Free preimage map `↑ : RT.Res →o UpperSet RT.Res` as an order homomorphism. -/
def freePreimageHom : RT.Res →o UpperSet RT.Res where
  toFun x := RT.freePreimage x.val
  monotone' := RT.freePreimage_monotone

/-- `RT.freeImageHom` is order-reflecting: `↓(x) ⊆ ↓(y)` implies `x ≤ y` (`y ⪰ x`). -/
theorem freeImageHom_reflecting ⦃x y : RT.Res⦄
    (h : RT.freeImageHom x ≤ RT.freeImageHom y) : x ≤ y :=
  (RT.mem_freeImage_iff y.val x).mp (h ((RT.mem_freeImage_iff x.val x).mpr (RT.convGe_refl x.val)))

/-- `RT.freePreimageHom` is order-reflecting: `↑(y) ⊆ ↑(x)` (`freePreimage x ≤ freePreimage y` in
`UpperSet RT.Res`) implies `x ≤ y` (`y ⪰ x`). -/
theorem freePreimageHom_reflecting ⦃x y : RT.Res⦄
    (h : RT.freePreimageHom x ≤ RT.freePreimageHom y) : x ≤ y :=
  (RT.mem_freePreimage_iff x.val y).mp
    (h ((RT.mem_freePreimage_iff y.val y).mpr (RT.convGe_refl y.val)))

/-- **Lemma 70**: the kernel of `↓ : RT.Res →o LowerSet RT.Res` coincides with resource
equivalence `AntisymmRel (· ≤ ·)` (`RT.convEquiv`). -/
theorem freeImageHom_kernelRel_iff (x y : RT.Res) :
    RT.freeImageHom.kernelRel x y ↔ AntisymmRel (· ≤ ·) x y :=
  RT.freeImageHom.kernelRel_iff_antisymmRel RT.freeImageHom_reflecting x y

/-- Kernel of `↓` on `R` coincides with mutual free convertibility `RT.convEquiv`. -/
theorem freeImageHom_kernelRel_toRes_iff (r s : R) :
    RT.freeImageHom.kernelRel (RT.toRes r) (RT.toRes s) ↔ RT.convEquiv r s :=
  (RT.freeImageHom_kernelRel_iff (RT.toRes r) (RT.toRes s)).trans
    (RT.convEquiv_iff_antisymmRel r s).symm

/-- **Lemma 72**: the kernel of `↑ : RT.Res →o UpperSet RT.Res` coincides with resource
equivalence `AntisymmRel (· ≤ ·)`. -/
theorem freePreimageHom_kernelRel_iff (x y : RT.Res) :
    RT.freePreimageHom.kernelRel x y ↔ AntisymmRel (· ≤ ·) x y :=
  RT.freePreimageHom.kernelRel_iff_antisymmRel RT.freePreimageHom_reflecting x y

/-- Kernel of `↑` on `R` coincides with mutual free convertibility `RT.convEquiv`. -/
theorem freePreimageHom_kernelRel_toRes_iff (r s : R) :
    RT.freePreimageHom.kernelRel (RT.toRes r) (RT.toRes s) ↔ RT.convEquiv r s :=
  (RT.freePreimageHom_kernelRel_iff (RT.toRes r) (RT.toRes s)).trans
    (RT.convEquiv_iff_antisymmRel r s).symm

/-- `EnhSet.lowerClosureHom` on `EnhSet RT.Res` is order-reflecting (Lemma 29). -/
theorem enhSet_lowerClosureHom_reflecting ⦃S T : EnhSet RT.Res⦄
    (h : EnhSet.lowerClosureHom S ≤ EnhSet.lowerClosureHom T) : S ≤ T :=
  (enhGe_iff_lowerClosure_le (toEnhSet.symm T) (toEnhSet.symm S)).mpr h

/-- Kernel of `EnhSet.lowerClosureHom` on `EnhSet RT.Res` coincides with `AntisymmRel (· ≤ ·)`
(Lemma 70). -/
theorem enhSet_lowerClosureHom_kernelRel_iff (S T : EnhSet RT.Res) :
    EnhSet.lowerClosureHom.kernelRel S T ↔ AntisymmRel (· ≤ ·) S T :=
  EnhSet.kernelRel_lowerClosureHom_iff S T

/-- **Corollary 71** (Eq. (140)): the quotient poset
`Antisymmetrization (EnhSet RT.Res) (· ≤ ·)` is order-isomorphic to `LowerSet RT.Res` (obtained via
the surjective order-reflecting homomorphism `EnhSet.lowerClosureHom`). -/
noncomputable def enhSetQuotientIsoLowerSet :
    Antisymmetrization (EnhSet RT.Res) (· ≤ ·) ≃o LowerSet RT.Res :=
  have hSurj : Set.range (EnhSet.lowerClosureHom (α := RT.Res)) = Set.univ :=
    Set.eq_univ_of_forall fun D ↦ ⟨toEnhSet (D : Set RT.Res), by
      rw [EnhSet.lowerClosureHom_apply, toEnhSet_symm_toEnhSet]
      exact D.lowerClosure⟩
  ((EnhSet.lowerClosureHom.antisymmetrizationIsoRangeOfPartialOrder
    RT.enhSet_lowerClosureHom_reflecting).trans (Set.orderIsoOfEq _ _ hSurj)).trans
    OrderIso.Set.univ

/-- `RT.enhSetQuotientIsoLowerSet` agrees pointwise with `EnhSet.antisymmetrizationIsoLowerSet`. -/
@[simp]
lemma enhSetQuotientIsoLowerSet_eq :
    RT.enhSetQuotientIsoLowerSet = EnhSet.antisymmetrizationIsoLowerSet := by
  apply RelIso.ext
  intro q
  refine Quotient.inductionOn' q fun _ ↦ rfl

/-- `DegSet.upperClosureHom` on `DegSet RT.Res` is order-reflecting (Lemma 33). -/
theorem degSet_upperClosureHom_reflecting ⦃S T : DegSet RT.Res⦄
    (h : DegSet.upperClosureHom S ≤ DegSet.upperClosureHom T) : S ≤ T :=
  (degGe_iff_upperClosure_le (toDegSet.symm T) (toDegSet.symm S)).mpr h

/-- Kernel of `DegSet.upperClosureHom` on `DegSet RT.Res` coincides with `AntisymmRel (· ≤ ·)`
(Lemma 72). -/
theorem degSet_upperClosureHom_kernelRel_iff (S T : DegSet RT.Res) :
    DegSet.upperClosureHom.kernelRel S T ↔ AntisymmRel (· ≤ ·) S T :=
  DegSet.kernelRel_upperClosureHom_iff S T

/-- **Corollary 73** (Eq. (141)): the quotient poset
`Antisymmetrization (DegSet RT.Res) (· ≤ ·)` is order-isomorphic to `UpperSet RT.Res`
(obtained via the surjective order-reflecting homomorphism `DegSet.upperClosureHom`). -/
noncomputable def degSetQuotientIsoUpperSet :
    Antisymmetrization (DegSet RT.Res) (· ≤ ·) ≃o UpperSet RT.Res :=
  have hSurj : Set.range (DegSet.upperClosureHom (α := RT.Res)) = Set.univ :=
    Set.eq_univ_of_forall fun U ↦ ⟨toDegSet (U : Set RT.Res), by
      rw [DegSet.upperClosureHom_apply, toDegSet_symm_toDegSet]
      exact U.upperClosure⟩
  ((DegSet.upperClosureHom.antisymmetrizationIsoRangeOfPartialOrder
    RT.degSet_upperClosureHom_reflecting).trans (Set.orderIsoOfEq _ _ hSurj)).trans
    OrderIso.Set.univ

/-- `RT.degSetQuotientIsoUpperSet` agrees pointwise with `DegSet.antisymmetrizationIsoUpperSet`. -/
@[simp]
lemma degSetQuotientIsoUpperSet_eq :
    RT.degSetQuotientIsoUpperSet = DegSet.antisymmetrizationIsoUpperSet := by
  apply RelIso.ext
  intro q
  refine Quotient.inductionOn' q fun _ ↦ rfl

/-- Mutual set convertibility `S ⪰ T ∧ T ⪰ S` (Eq. (140)). -/
@[expose]
def setConvEquiv (S T : Set R) : Prop :=
  RT.setConvGe S T ∧ RT.setConvGe T S

/-- Setoid on `Set R` induced by mutual set convertibility `RT.setConvEquiv`. -/
@[instance_reducible]
def setConvSetoid : Setoid (Set R) where
  r := RT.setConvEquiv
  iseqv :=
    { refl := fun S ↦ ⟨RT.setConvGe_refl S, RT.setConvGe_refl S⟩
      symm := fun h ↦ ⟨h.2, h.1⟩
      trans := fun h₁ h₂ ↦ ⟨RT.setConvGe_trans h₁.1 h₂.1, RT.setConvGe_trans h₂.2 h₁.2⟩ }

@[simp]
lemma setConvSetoid_rel_iff (S T : Set R) : RT.setConvSetoid.r S T ↔ RT.setConvEquiv S T :=
  Iff.rfl

/-- Partial order on `Quotient RT.setConvSetoid` induced by `RT.setConvGe`. -/
instance setConvQuotientPartialOrder : PartialOrder (Quotient RT.setConvSetoid) where
  le := Quotient.lift₂ (fun S T ↦ RT.setConvGe T S)
    (fun _ _ _ _ h₁ h₂ ↦ by
      change RT.setConvEquiv _ _ at h₁ h₂
      exact propext
        ⟨fun h ↦ RT.setConvGe_trans h₂.2 (RT.setConvGe_trans h h₁.1),
         fun h ↦ RT.setConvGe_trans h₂.1 (RT.setConvGe_trans h h₁.2)⟩)
  le_refl q := Quotient.inductionOn q fun S ↦ RT.setConvGe_refl S
  le_trans q₁ q₂ q₃ := Quotient.inductionOn₃ q₁ q₂ q₃ fun _ _ _ h₁₂ h₂₃ ↦
    RT.setConvGe_trans h₂₃ h₁₂
  le_antisymm q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun _ _ h₁₂ h₂₁ ↦
    Quotient.sound ((RT.setConvSetoid_rel_iff _ _).mpr ⟨h₂₁, h₁₂⟩)

/-- **Order isomorphism Eq. (140) (second isomorphism)**: `(𝒫(R), ⪰) / ~` is canonically
order-isomorphic to `LowerSet RT.Res` via `S ↦ lowerClosure (RT.toRes '' S)`. -/
def setConvQuotientIsoLowerSet :
    Quotient RT.setConvSetoid ≃o LowerSet RT.Res where
  toFun := Quotient.lift (fun S ↦ lowerClosure (RT.toRes '' S))
    (fun S T h ↦ by
      change RT.setConvEquiv S T at h
      exact le_antisymm
        ((enhGe_iff_lowerClosure_le _ _).mp ((RT.setConvGe_iff_enhGe T S).mp h.2))
        ((enhGe_iff_lowerClosure_le _ _).mp ((RT.setConvGe_iff_enhGe S T).mp h.1)))
  invFun D := Quotient.mk RT.setConvSetoid (Res.val '' (D : Set RT.Res))
  left_inv := Quotient.ind fun S ↦ by
    dsimp only
    rw [Quotient.lift_mk]
    refine Quotient.sound ((RT.setConvSetoid_rel_iff _ _).mpr ?_)
    have hImg : RT.toRes '' (Res.val '' (lowerClosure (RT.toRes '' S) : Set RT.Res)) =
        (lowerClosure (RT.toRes '' S) : Set RT.Res) := by
      ext ⟨x⟩
      simp only [mem_image, SetLike.mem_coe, toRes_apply, Res.mk.injEq, exists_eq_right]
      exact ⟨fun ⟨⟨y⟩, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨⟨x⟩, hx, rfl⟩⟩
    constructor
    · rw [RT.setConvGe_iff_enhGe, enhGe_iff_lowerClosure_le, hImg, LowerSet.lowerClosure]
    · rw [RT.setConvGe_iff_enhGe, enhGe_iff_lowerClosure_le, hImg, LowerSet.lowerClosure]
  right_inv D := by
    dsimp only [Function.comp_apply]
    rw [Quotient.lift_mk]
    have hImg : RT.toRes '' (Res.val '' (D : Set RT.Res)) = (D : Set RT.Res) := by
      ext ⟨x⟩
      simp only [mem_image, SetLike.mem_coe, toRes_apply, Res.mk.injEq, exists_eq_right]
      exact ⟨fun ⟨⟨y⟩, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨⟨x⟩, hx, rfl⟩⟩
    rw [hImg]
    exact D.lowerClosure
  map_rel_iff' := by
    intro q₁ q₂
    refine Quotient.inductionOn₂ q₁ q₂ fun S T ↦ ?_
    simp only [Equiv.coe_fn_mk, Quotient.lift_mk]
    exact (enhGe_iff_lowerClosure_le _ _).symm.trans (RT.setConvGe_iff_enhGe T S).symm

/-- **Order isomorphism Eq. (140) (first isomorphism)**: `(𝒫(R), ⪰) / ~` is canonically
order-isomorphic to `(𝒫(R), ⪰_enh) / ~_enh`. -/
def setConvQuotientIsoEnhSetQuotient :
    Quotient RT.setConvSetoid ≃o Antisymmetrization (EnhSet RT.Res) (· ≤ ·) :=
  RT.setConvQuotientIsoLowerSet.trans EnhSet.antisymmetrizationIsoLowerSet.symm

/-- Agreement of `⪰`, `⪰_enh`, and `⪰_deg` on singletons (`Proofs.tex`, lines 175–176). -/
theorem singleton_orders_agree (r s : R) :
    RT.setConvGe {r} {s} ↔ EnhGe (RT.toRes '' {r}) (RT.toRes '' {s}) ∧
      DegGe (RT.toRes '' {r}) (RT.toRes '' {s}) := by
  rw [RT.setConvGe_iff_enhGe]
  refine ⟨fun h ↦ ⟨h, ?_⟩, fun h ↦ h.1⟩
  rintro _ ⟨_, rfl, rfl⟩
  obtain ⟨_, ⟨_, rfl, rfl⟩, hsr⟩ := h ⟨s, rfl, rfl⟩
  exact ⟨RT.toRes s, ⟨s, rfl, rfl⟩, hsr⟩

/-- **Restriction order isomorphism onto principal free images (`Proofs.tex`, line 174)**:
`(R, ⪰) / ~` (`Antisymmetrization RT.Res (· ≤ ·)`) is canonically order-isomorphic to the subposet
`Set.range RT.freeImageHom` of `LowerSet RT.Res`, derived directly from the repaired First
Isomorphism Theorem applied to `RT.freeImageHom`. -/
noncomputable def resQuotientIsoRangeFreeImage :
    Antisymmetrization RT.Res (· ≤ ·) ≃o Set.range RT.freeImageHom :=
  RT.freeImageHom.antisymmetrizationIsoRangeOfPartialOrder RT.freeImageHom_reflecting

/-- **Restriction order isomorphism onto principal free preimages (`Proofs.tex`, line 174)**:
`(R, ⪰) / ~` (`Antisymmetrization RT.Res (· ≤ ·)`) is canonically order-isomorphic to the subposet
`Set.range RT.freePreimageHom` of `UpperSet RT.Res`, derived directly from the repaired First
Isomorphism Theorem applied to `RT.freePreimageHom`. -/
noncomputable def resQuotientIsoRangeFreePreimage :
    Antisymmetrization RT.Res (· ≤ ·) ≃o Set.range RT.freePreimageHom :=
  RT.freePreimageHom.antisymmetrizationIsoRangeOfPartialOrder RT.freePreimageHom_reflecting

/-- Singleton-class order homomorphism from `RT.Res` into `Quotient RT.setConvSetoid`. -/
def singletonSetConvHom : RT.Res →o Quotient RT.setConvSetoid where
  toFun x := Quotient.mk RT.setConvSetoid {x.val}
  monotone' _ _ hxy := (RT.setConvGe_singleton_iff _ _).mpr hxy

/-- `RT.singletonSetConvHom` is order-reflecting. -/
theorem singletonSetConvHom_reflecting ⦃x y : RT.Res⦄
    (h : RT.singletonSetConvHom x ≤ RT.singletonSetConvHom y) : x ≤ y :=
  (RT.setConvGe_singleton_iff y.val x.val).mp h

/-- **Restriction order isomorphism onto singleton classes in `(𝒫(R), ⪰) / ~` (`Proofs.tex`,
line 174)**. -/
noncomputable def resQuotientIsoSingletonSetConv :
    Antisymmetrization RT.Res (· ≤ ·) ≃o Set.range RT.singletonSetConvHom :=
  RT.singletonSetConvHom.antisymmetrizationIsoRangeOfPartialOrder RT.singletonSetConvHom_reflecting

/-- Singleton-class order homomorphism from `RT.Res` into
`Antisymmetrization (EnhSet RT.Res) (· ≤ ·)`. -/
def singletonEnhSetHom : RT.Res →o Antisymmetrization (EnhSet RT.Res) (· ≤ ·) where
  toFun x := toAntisymmetrization (· ≤ ·) (toEnhSet {x})
  monotone' x y hxy := by
    change toEnhSet ({x} : Set RT.Res) ≤ toEnhSet ({y} : Set RT.Res)
    rw [toEnhSet_le_iff]
    rintro _ rfl
    exact ⟨y, rfl, hxy⟩

/-- `RT.singletonEnhSetHom` is order-reflecting. -/
theorem singletonEnhSetHom_reflecting ⦃x y : RT.Res⦄
    (h : RT.singletonEnhSetHom x ≤ RT.singletonEnhSetHom y) : x ≤ y := by
  change toEnhSet ({x} : Set RT.Res) ≤ toEnhSet ({y} : Set RT.Res) at h
  rw [toEnhSet_le_iff] at h
  obtain ⟨z, rfl, hxz⟩ := h (mem_singleton x)
  exact hxz

/-- **Restriction order isomorphism onto singleton classes in `(𝒫(R), ⪰_enh) / ~_enh` (`Proofs.tex`,
line 174)**. -/
noncomputable def resQuotientIsoSingletonEnhSet :
    Antisymmetrization RT.Res (· ≤ ·) ≃o Set.range RT.singletonEnhSetHom :=
  RT.singletonEnhSetHom.antisymmetrizationIsoRangeOfPartialOrder RT.singletonEnhSetHom_reflecting

/-- Singleton-class order homomorphism from `RT.Res` into
`Antisymmetrization (DegSet RT.Res) (· ≤ ·)`. -/
def singletonDegSetHom : RT.Res →o Antisymmetrization (DegSet RT.Res) (· ≤ ·) where
  toFun x := toAntisymmetrization (· ≤ ·) (toDegSet {x})
  monotone' x y hxy := by
    change toDegSet ({x} : Set RT.Res) ≤ toDegSet ({y} : Set RT.Res)
    rw [toDegSet_le_iff]
    rintro _ rfl
    exact ⟨x, rfl, hxy⟩

/-- `RT.singletonDegSetHom` is order-reflecting. -/
theorem singletonDegSetHom_reflecting ⦃x y : RT.Res⦄
    (h : RT.singletonDegSetHom x ≤ RT.singletonDegSetHom y) : x ≤ y := by
  change toDegSet ({x} : Set RT.Res) ≤ toDegSet ({y} : Set RT.Res) at h
  rw [toDegSet_le_iff] at h
  obtain ⟨z, rfl, hzy⟩ := h (mem_singleton y)
  exact hzy

/-- **Restriction order isomorphism onto singleton classes in `(𝒫(R), ⪰_deg) / ~_deg` (`Proofs.tex`,
line 174)**; hence all five posets in Eqs. (140)–(141) are mutually order-isomorphic when restricted
to singletons and principal free images/preimages of individual resources. -/
noncomputable def resQuotientIsoSingletonDegSet :
    Antisymmetrization RT.Res (· ≤ ·) ≃o Set.range RT.singletonDegSetHom :=
  RT.singletonDegSetHom.antisymmetrizationIsoRangeOfPartialOrder RT.singletonDegSetHom_reflecting

end UniversallyCombinableResourceTheory

end AppendixA

/-! ### Compiling Counterexamples for Formalization Notes -/

section FormalizationNotesCounterexamples

private lemma ereal_coe_lt_one_iff (x : ℝ) : (x : EReal) < 1 ↔ x < 1 :=
  EReal.coe_lt_coe_iff

private lemma ereal_coe_le_one_iff (x : ℝ) : (x : EReal) ≤ 1 ↔ x ≤ 1 :=
  EReal.coe_le_coe_iff

/-- **Counterexample to reverse implication in Example 35**:
`S = (0, 1)` and `T = {1}` in `EReal` satisfy `sSup T ≤ sSup S` (`1 ≤ 1`) yet `¬ EnhGe S T`;
dually `S' = {0}` and `T' = (0, 1)` satisfy `sInf T' ≤ sInf S'` (`0 ≤ 0`) yet `¬ DegGe S' T'`. -/
theorem counterexample_enh_reals_sup_inf :
    (sSup ({(1 : EReal)} : Set EReal) ≤ sSup (Set.Ioo (0 : EReal) 1) ∧
      ¬ EnhGe (Set.Ioo (0 : EReal) 1) ({(1 : EReal)} : Set EReal)) ∧
    (sInf (Set.Ioo (0 : EReal) 1) ≤ sInf ({(0 : EReal)} : Set EReal) ∧
      ¬ DegGe ({(0 : EReal)} : Set EReal) (Set.Ioo (0 : EReal) 1)) := by
  have hHalfMem : ((1 / 2 : ℝ) : EReal) ∈ Set.Ioo (0 : EReal) 1 :=
    mem_Ioo.mpr ⟨EReal.coe_pos.mpr (by norm_num),
      (ereal_coe_lt_one_iff _).mpr (by norm_num)⟩
  have hSup : sSup (Set.Ioo (0 : EReal) 1) = 1 := by
    apply le_antisymm (sSup_le fun _ hx ↦ le_of_lt (mem_Ioo.mp hx).2)
    by_contra hlt
    push Not at hlt
    set m := sSup (Set.Ioo (0 : EReal) 1)
    have hmPos : (0 : EReal) < m := lt_of_lt_of_le (mem_Ioo.mp hHalfMem).1 (le_sSup hHalfMem)
    have hmBot : m ≠ ⊥ := ne_of_gt (bot_lt_of_lt hmPos)
    have hmTop : m ≠ ⊤ := ne_of_lt (lt_of_lt_of_le hlt le_top)
    have hmEq : m = (m.toReal : EReal) := (EReal.coe_toReal hmTop hmBot).symm
    have hmReal0 : 0 < m.toReal := by
      rw [hmEq] at hmPos; exact EReal.coe_pos.mp hmPos
    have hmReal1 : m.toReal < 1 := by
      rw [hmEq] at hlt; exact (ereal_coe_lt_one_iff m.toReal).mp hlt
    have hyMem : (((m.toReal + 1) / 2 : ℝ) : EReal) ∈ Set.Ioo (0 : EReal) 1 :=
      mem_Ioo.mpr ⟨EReal.coe_pos.mpr (by linarith),
        (ereal_coe_lt_one_iff _).mpr (by linarith)⟩
    have hmy : m < (((m.toReal + 1) / 2 : ℝ) : EReal) := by
      calc
        m = (m.toReal : EReal) := hmEq
        _ < (((m.toReal + 1) / 2 : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
    exact not_lt_of_ge (le_sSup hyMem) hmy
  have hInf : sInf (Set.Ioo (0 : EReal) 1) = 0 := by
    apply le_antisymm _ (le_sInf fun y hy ↦ le_of_lt (mem_Ioo.mp hy).1)
    by_contra hgt
    push Not at hgt
    set m := sInf (Set.Ioo (0 : EReal) 1)
    have hmLt1 : m < 1 := lt_of_le_of_lt (sInf_le hHalfMem) (mem_Ioo.mp hHalfMem).2
    have hmBot : m ≠ ⊥ := ne_of_gt (bot_lt_of_lt hgt)
    have hmTop : m ≠ ⊤ := ne_of_lt (lt_trans hmLt1 (EReal.coe_lt_top 1))
    have hmEq : m = (m.toReal : EReal) := (EReal.coe_toReal hmTop hmBot).symm
    have hmReal0 : 0 < m.toReal := by
      rw [hmEq] at hgt; exact EReal.coe_pos.mp hgt
    have hmReal1 : m.toReal < 1 := by
      rw [hmEq] at hmLt1; exact (ereal_coe_lt_one_iff m.toReal).mp hmLt1
    have hyMem : ((m.toReal / 2 : ℝ) : EReal) ∈ Set.Ioo (0 : EReal) 1 :=
      mem_Ioo.mpr ⟨EReal.coe_pos.mpr (by linarith),
        (ereal_coe_lt_one_iff _).mpr (by linarith)⟩
    have hym : ((m.toReal / 2 : ℝ) : EReal) < m := by
      calc
        ((m.toReal / 2 : ℝ) : EReal) < (m.toReal : EReal) :=
          EReal.coe_lt_coe_iff.mpr (by linarith)
        _ = m := hmEq.symm
    exact not_lt_of_ge (sInf_le hyMem) hym
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [sSup_singleton, hSup]
  · intro hEnh
    obtain ⟨s, hs, h1s⟩ := hEnh (mem_singleton (1 : EReal))
    exact not_lt_of_ge h1s (mem_Ioo.mp hs).2
  · rw [sInf_singleton, hInf]
  · intro hDeg
    obtain ⟨t, ht, ht0⟩ := hDeg (mem_singleton (0 : EReal))
    exact not_lt_of_ge ht0 (mem_Ioo.mp ht).1

/-- Resource theory on `(Bool, ||)` with free submonoid `{false}`. -/
def boolOrRT : UniversallyCombinableResourceTheory Bool where
  free := {false}
  comb S T := {b : Bool | ∃ s ∈ S, ∃ t ∈ T, (s || t) = b}
  neutral := {false}
  neutral_subset_free := Subset.rfl
  comb_comm S T := by
    ext b; simp only [mem_ofPred_eq]
    exact ⟨fun ⟨s, hs, t, ht, h⟩ ↦ ⟨t, ht, s, hs, Bool.or_comm t s ▸ h⟩,
      fun ⟨t, ht, s, hs, h⟩ ↦ ⟨s, hs, t, ht, Bool.or_comm s t ▸ h⟩⟩
  comb_assoc S T U := by
    ext b; simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨s, hs, t, ht, rfl⟩, u, hu, rfl⟩
      exact ⟨s, hs, t || u, ⟨t, ht, u, hu, rfl⟩, (Bool.or_assoc s t u).symm⟩
    · rintro ⟨s, hs, _, ⟨t, ht, u, hu, rfl⟩, rfl⟩
      exact ⟨s || t, ⟨s, hs, t, ht, rfl⟩, u, hu, Bool.or_assoc s t u⟩
  neutral_comb S := by
    ext b; simp only [mem_ofPred_eq, mem_singleton_iff, exists_eq_left]
    exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ ht, fun hb ↦ ⟨b, hb, Bool.false_or b⟩⟩
  free_comb_free_subset := by rintro b ⟨s, rfl, t, rfl, rfl⟩; rfl
  comb_eq_biUnion S T := by ext b; simp [eq_comm]

/-- **Counterexample A to Proposition 64
(empty/disjoint domain)**: with `W' = {true}` and `W = ∅` on `boolOrRT` and `f = g = 0`,
`f_W ⊒ g_{W'}` holds vacuously while `yieldOn f W ⋡ yieldOn g W'`. -/
theorem counterexample_moreInformative_yield_empty_domain :
    let f : Bool → EReal := fun _ ↦ 0
    let g : Bool → EReal := fun _ ↦ 0
    let W : Set Bool := ∅
    let W' : Set Bool := {true}
    MoreInformativePartial (fun x : boolOrRT.Res ↦ f x.val) (boolOrRT.toRes '' W)
      (fun x : boolOrRT.Res ↦ g x.val) (boolOrRT.toRes '' W') ∧
    ¬ MoreInformativeMonotone (boolOrRT.yieldOn f W) (boolOrRT.yieldOn g W') := by
  intro f g W W'
  refine ⟨?_, ?_⟩
  · rintro ⟨_, _⟩ ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, hlt, _⟩
    exact absurd hlt (lt_irrefl _)
  · intro hInf
    have hgFalse : boolOrRT.yieldOn g W' false = ⊥ := by
      rw [boolOrRT.yieldOn_eq_sSup_comb_inter]
      have hEmpty : boolOrRT.comb boolOrRT.free {false} ∩ W' = ∅ := by
        ext b; simp [boolOrRT, W']
      rw [hEmpty, image_empty, sSup_empty]
    have hgTrue : boolOrRT.yieldOn g W' true = 0 := by
      apply le_antisymm
      · rw [boolOrRT.yieldOn_eq_sSup_comb_inter]
        refine sSup_le ?_
        rintro _ ⟨_, _, rfl⟩
        exact le_rfl
      · exact boolOrRT.le_yieldOn_self g rfl
    have hfFalse : boolOrRT.yieldOn f W false = ⊥ := by
      rw [boolOrRT.yieldOn_eq_sSup_comb_inter, inter_empty, image_empty, sSup_empty]
    have hfTrue : boolOrRT.yieldOn f W true = ⊥ := by
      rw [boolOrRT.yieldOn_eq_sSup_comb_inter, inter_empty, image_empty, sSup_empty]
    have hMemG : (false, true) ∈ interestingPairs (boolOrRT.yieldOn g W') := by
      rw [mem_interestingPairs_iff, hgFalse, hgTrue]
      exact bot_lt_iff_ne_bot.mpr (by norm_num)
    have hMemF := hInf hMemG
    rw [mem_interestingPairs_iff, hfFalse, hfTrue] at hMemF
    exact lt_irrefl _ hMemF

/-- **Counterexample B to Proposition 64
(`f w = ⊥` on a finite equal domain `W = W'`)**: on `boolOrRT` with singleton `W = {true}`,
`f = ⊥`, and `g = 0`, `f_W ⊒ g_W` holds vacuously while `yieldOn f W ⋡ yieldOn g W` (`⊥ = ⊥` vs.
`⊥ < 0`), witnessing necessity of `f w ≠ ⊥` even when `W = W'` is finite. -/
theorem counterexample_moreInformative_yield_bot :
    let f : Bool → EReal := fun _ ↦ ⊥
    let g : Bool → EReal := fun _ ↦ 0
    let W : Set Bool := {true}
    W.Finite ∧
    MoreInformativePartial (fun x : boolOrRT.Res ↦ f x.val) (boolOrRT.toRes '' W)
      (fun x : boolOrRT.Res ↦ g x.val) (boolOrRT.toRes '' W) ∧
    ¬ MoreInformativeMonotone (boolOrRT.yieldOn f W) (boolOrRT.yieldOn g W) := by
  intro f g W
  refine ⟨finite_singleton true, ?_, ?_⟩
  · rintro ⟨_, _⟩ ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, hlt, _⟩
    exact absurd hlt (lt_irrefl _)
  · intro hInf
    have hgFalse : boolOrRT.yieldOn g W false = ⊥ := by
      rw [boolOrRT.yieldOn_eq_sSup_comb_inter]
      have hEmpty : boolOrRT.comb boolOrRT.free {false} ∩ W = ∅ := by
        ext b; simp [boolOrRT, W]
      rw [hEmpty, image_empty, sSup_empty]
    have hgTrue : boolOrRT.yieldOn g W true = 0 := by
      apply le_antisymm
      · rw [boolOrRT.yieldOn_eq_sSup_comb_inter]
        refine sSup_le ?_
        rintro _ ⟨_, _, rfl⟩
        exact le_rfl
      · exact boolOrRT.le_yieldOn_self g rfl
    have hfLeBot : ∀ b : Bool, boolOrRT.yieldOn f W b = ⊥ := fun b ↦ by
      rw [boolOrRT.yieldOn_eq_sSup_comb_inter, eq_bot_iff]
      refine sSup_le ?_
      rintro _ ⟨_, _, rfl⟩
      exact le_rfl
    have hMemG : (false, true) ∈ interestingPairs (boolOrRT.yieldOn g W) := by
      rw [mem_interestingPairs_iff, hgFalse, hgTrue]
      exact bot_lt_iff_ne_bot.mpr (by norm_num)
    have hMemF := hInf hMemG
    rw [mem_interestingPairs_iff, hfLeBot false, hfLeBot true] at hMemF
    exact lt_irrefl _ hMemF

private def sumBoolNatMul : Sum Bool ℕ → Sum Bool ℕ → Sum Bool ℕ
  | .inl false, y => y
  | x, .inl false => x
  | .inl true, .inl true => .inl true
  | .inl true, .inr n => .inr n
  | .inr n, .inl true => .inr n
  | .inr n, .inr m => .inr (n + m)

private lemma sumBoolNatMul_comm (a b : Sum Bool ℕ) : sumBoolNatMul a b = sumBoolNatMul b a := by
  cases a with
  | inl b1 => cases b1 <;> cases b with
    | inl b2 => cases b2 <;> rfl
    | inr n2 => rfl
  | inr n1 => cases b with
    | inl b2 => cases b2 <;> rfl
    | inr n2 => exact congrArg Sum.inr (Nat.add_comm n1 n2)

private lemma sumBoolNatMul_assoc (a b c : Sum Bool ℕ) :
    sumBoolNatMul (sumBoolNatMul a b) c = sumBoolNatMul a (sumBoolNatMul b c) := by
  cases a with
  | inl b1 => cases b1 <;> cases b with
    | inl b2 => cases b2 <;> cases c with
      | inl b3 => cases b3 <;> rfl
      | inr n3 => rfl
    | inr n2 => cases c with
      | inl b3 => cases b3 <;> rfl
      | inr n3 => rfl
  | inr n1 => cases b with
    | inl b2 => cases b2 <;> cases c with
      | inl b3 => cases b3 <;> rfl
      | inr n3 => rfl
    | inr n2 => cases c with
      | inl b3 => cases b3 <;> rfl
      | inr n3 => exact congrArg Sum.inr (Nat.add_assoc n1 n2 n3)

/-- Resource theory on `Bool ⊕ ℕ` with free submonoid `{inl false} ∪ range inr`. -/
def sumBoolNatRT : UniversallyCombinableResourceTheory (Sum Bool ℕ) where
  free := {.inl false} ∪ Set.range Sum.inr
  comb S T := {x : Sum Bool ℕ | ∃ s ∈ S, ∃ t ∈ T, sumBoolNatMul s t = x}
  neutral := {.inl false}
  neutral_subset_free := singleton_subset_iff.mpr (Or.inl rfl)
  comb_comm S T := by
    ext x; simp only [mem_ofPred_eq]
    exact ⟨fun ⟨s, hs, t, ht, h⟩ ↦ ⟨t, ht, s, hs, sumBoolNatMul_comm t s ▸ h⟩,
      fun ⟨t, ht, s, hs, h⟩ ↦ ⟨s, hs, t, ht, sumBoolNatMul_comm s t ▸ h⟩⟩
  comb_assoc S T U := by
    ext x; simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨s, hs, t, ht, rfl⟩, u, hu, rfl⟩
      exact ⟨s, hs, sumBoolNatMul t u, ⟨t, ht, u, hu, rfl⟩, (sumBoolNatMul_assoc s t u).symm⟩
    · rintro ⟨s, hs, _, ⟨t, ht, u, hu, rfl⟩, rfl⟩
      exact ⟨sumBoolNatMul s t, ⟨s, hs, t, ht, rfl⟩, u, hu, sumBoolNatMul_assoc s t u⟩
  neutral_comb S := by
    ext x; simp only [mem_ofPred_eq, mem_singleton_iff, exists_eq_left]
    exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ ht, fun hx ↦ ⟨x, hx, rfl⟩⟩
  free_comb_free_subset := by
    rintro x ⟨a, rfl | ⟨n, rfl⟩, b, rfl | ⟨m, rfl⟩, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨m, rfl⟩
    · exact Or.inr ⟨n, rfl⟩
    · exact Or.inr ⟨n + m, rfl⟩
  comb_eq_biUnion S T := by ext x; simp [eq_comm]

/-- **Counterexample C to Proposition 64
(infinite `W ∩ ↓(r)`)**: on `sumBoolNatRT` with `W = W' = {inl true} ∪ range inr`,
`g (inr n) = 0, g (inl true) = 1`, and `f (inr n) = 1 - 1/(n+1), f (inl true) = 1`, we have
`f_W ⊒ g_W` yet `yieldOn f W ⋡ yieldOn g W`. -/
theorem counterexample_moreInformative_yield_infinite :
    let W : Set (Sum Bool ℕ) := {.inl true} ∪ Set.range Sum.inr
    let g : Sum Bool ℕ → EReal
      | .inl _ => 1
      | .inr _ => 0
    let f : Sum Bool ℕ → EReal
      | .inl _ => 1
      | .inr n => ((1 - 1 / ((n : ℝ) + 1) : ℝ) : EReal)
    MoreInformativePartial (fun x : sumBoolNatRT.Res ↦ f x.val) (sumBoolNatRT.toRes '' W)
      (fun x : sumBoolNatRT.Res ↦ g x.val) (sumBoolNatRT.toRes '' W) ∧
    ¬ MoreInformativeMonotone (sumBoolNatRT.yieldOn f W) (sumBoolNatRT.yieldOn g W) := by
  intro W g f
  have hFreeFalse : sumBoolNatRT.comb sumBoolNatRT.free {.inl false} ∩ W = Set.range Sum.inr := by
    ext x
    simp only [sumBoolNatRT, mem_inter_iff, mem_ofPred_eq, mem_singleton_iff, mem_union,
      mem_range, W]
    cases x with
    | inl b =>
      cases b <;> constructor
      · rintro ⟨_, h | ⟨n, hn⟩⟩
        · cases h
        · cases hn
      · rintro ⟨n, hn⟩; cases hn
      · rintro ⟨⟨a, ha | ⟨n, rfl⟩, t, rfl, hmul⟩, _⟩
        · subst ha; cases hmul
        · cases hmul
      · rintro ⟨n, hn⟩; cases hn
    | inr n =>
      exact ⟨fun _ ↦ ⟨n, rfl⟩,
        fun _ ↦ ⟨⟨.inr n, Or.inr ⟨n, rfl⟩, .inl false, rfl, rfl⟩, Or.inr ⟨n, rfl⟩⟩⟩
  have hFreeTrue : sumBoolNatRT.comb sumBoolNatRT.free {.inl true} ∩ W = W := by
    ext x
    simp only [sumBoolNatRT, mem_inter_iff, mem_ofPred_eq, mem_singleton_iff, mem_union,
      mem_range, W]
    cases x with
    | inl b =>
      cases b <;> constructor
      · rintro ⟨_, h | ⟨n, hn⟩⟩
        · cases h
        · cases hn
      · rintro (h | ⟨n, hn⟩)
        · cases h
        · cases hn
      · rintro ⟨_, hx⟩; exact hx
      · intro hx; exact ⟨⟨.inl false, Or.inl rfl, .inl true, rfl, rfl⟩, hx⟩
    | inr n =>
      exact ⟨fun _ ↦ Or.inr ⟨n, rfl⟩,
        fun _ ↦ ⟨⟨.inr n, Or.inr ⟨n, rfl⟩, .inl true, rfl, rfl⟩, Or.inr ⟨n, rfl⟩⟩⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨_, _⟩ ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hgab, hNotLe⟩
    refine ⟨mem_image_of_mem _ ha, mem_image_of_mem _ hb, ?_, hNotLe⟩
    rcases ha with rfl | ⟨n, rfl⟩ <;> rcases hb with rfl | ⟨m, rfl⟩
    · exact absurd hgab (lt_irrefl _)
    · change (1 : EReal) < 0 at hgab; exact absurd hgab (not_lt_of_ge zero_le_one)
    · change ((1 - 1 / ((n : ℝ) + 1) : ℝ) : EReal) < 1
      exact (ereal_coe_lt_one_iff _).mpr (sub_lt_self 1 (by positivity))
    · change (0 : EReal) < 0 at hgab; exact absurd hgab (lt_irrefl _)
  · intro hInf
    have hgFalse : sumBoolNatRT.yieldOn g W (.inl false) = 0 := by
      rw [sumBoolNatRT.yieldOn_eq_sSup_comb_inter, hFreeFalse]
      apply le_antisymm
      · refine sSup_le ?_
        rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
        exact le_rfl
      · exact le_sSup (mem_image_of_mem g (mem_range_self 0))
    have hgTrue : sumBoolNatRT.yieldOn g W (.inl true) = 1 := by
      rw [sumBoolNatRT.yieldOn_eq_sSup_comb_inter, hFreeTrue]
      apply le_antisymm
      · refine sSup_le ?_
        rintro _ ⟨x, hx, rfl⟩
        rcases hx with rfl | ⟨n, rfl⟩ <;> simp [g]
      · have hInW : (Sum.inl true : Sum Bool ℕ) ∈ W := Or.inl rfl
        exact le_sSup (mem_image_of_mem g hInW)
    have hfBound : ∀ x ∈ W, f x ≤ 1 := by
      intro x hx
      rcases hx with rfl | ⟨n, rfl⟩
      · exact le_rfl
      · exact (ereal_coe_le_one_iff _).mpr (sub_le_self 1 (by positivity))
    have hfSupRange : sSup (f '' Set.range Sum.inr) = 1 := by
      apply le_antisymm
      · refine sSup_le ?_
        rintro _ ⟨x, hx, rfl⟩
        exact hfBound x (Or.inr hx)
      · by_contra hlt
        push Not at hlt
        set m := sSup (f '' Set.range Sum.inr)
        have hm0 : (0 : EReal) ≤ m := by
          have h0 : (1 - 1 / (((0 : ℕ) : ℝ) + 1) : ℝ) = 0 := by norm_num
          have hf0 : f (.inr 0) = 0 := by
            change ((1 - 1 / (((0 : ℕ) : ℝ) + 1) : ℝ) : EReal) = 0
            rw [h0]; rfl
          exact hf0 ▸ le_sSup (mem_image_of_mem f (mem_range_self 0))
        have hmBot : m ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr (by norm_num)) hm0)
        have hmTop : m ≠ ⊤ := ne_of_lt (lt_of_lt_of_le hlt le_top)
        have hmEq : m = (m.toReal : EReal) := (EReal.coe_toReal hmTop hmBot).symm
        have hmReal1 : m.toReal < 1 := by
          rw [hmEq] at hlt; exact (ereal_coe_lt_one_iff m.toReal).mp hlt
        rcases exists_nat_gt (1 / (1 - m.toReal)) with ⟨N, hN⟩
        have h1mPos : 0 < 1 - m.toReal := sub_pos.mpr hmReal1
        have hN1Pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have hDiv : 1 / ((N : ℝ) + 1) < 1 - m.toReal := by
          rw [div_lt_iff₀ hN1Pos]
          have hMul : 1 < (N : ℝ) * (1 - m.toReal) := (div_lt_iff₀ h1mPos).mp hN
          nlinarith
        have hLess : m < f (.inr N) := by
          calc
            m = (m.toReal : EReal) := hmEq
            _ < f (.inr N) := EReal.coe_lt_coe_iff.mpr (by linarith)
        exact not_lt_of_ge (le_sSup (mem_image_of_mem f (mem_range_self N))) hLess
    have hfFalse : sumBoolNatRT.yieldOn f W (.inl false) = 1 := by
      rw [sumBoolNatRT.yieldOn_eq_sSup_comb_inter, hFreeFalse, hfSupRange]
    have hfTrue : sumBoolNatRT.yieldOn f W (.inl true) = 1 := by
      rw [sumBoolNatRT.yieldOn_eq_sSup_comb_inter, hFreeTrue]
      apply le_antisymm
      · refine sSup_le ?_
        rintro _ ⟨x, hx, rfl⟩
        exact hfBound x hx
      · rw [← hfSupRange]
        exact sSup_le_sSup (image_mono subset_union_right)
    have hMemG : (Sum.inl false, Sum.inl true) ∈ interestingPairs (sumBoolNatRT.yieldOn g W) := by
      rw [mem_interestingPairs_iff, hgFalse, hgTrue]
      exact zero_lt_one
    have hMemF := hInf hMemG
    rw [mem_interestingPairs_iff, hfFalse, hfTrue] at hMemF
    exact lt_irrefl _ hMemF

/-- **Counterexample D to Proposition 64
(strict subset `W' ⊊ W`)**: on `fourElemRT` with `W' = {0, 3}`, `W = {0, 1, 3}`,
`g = [0, 0, 0, 1]`, and `f = [0, 2, 0, 1]`, `f_W ⊒ g_{W'}` holds yet `yieldOn f W ⋡ yieldOn g W'`
because `1 ∈ (W \ W') ∩ ↓(0)` raises `yieldOn f W 0` above `yieldOn f W 3`. -/
theorem counterexample_moreInformative_yield_strict_subset :
    let W : Set (Fin 4) := {0, 1, 3}
    let W' : Set (Fin 4) := {0, 3}
    let g : Fin 4 → EReal
      | 3 => 1
      | _ => 0
    let f : Fin 4 → EReal
      | 1 => 2
      | 3 => 1
      | _ => 0
    MoreInformativePartial (fun x : fourElemRT.Res ↦ f x.val) (fourElemRT.toRes '' W)
      (fun x : fourElemRT.Res ↦ g x.val) (fourElemRT.toRes '' W') ∧
    ¬ MoreInformativeMonotone (fourElemRT.yieldOn f W) (fourElemRT.yieldOn g W') := by
  intro W W' g f
  refine ⟨?_, ?_⟩
  · rintro ⟨_, _⟩ ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hgab, hNotLe⟩
    have ha' : a = 0 ∨ a = 3 := by
      rcases ha with rfl | h
      · exact Or.inl rfl
      · rw [mem_singleton_iff] at h; exact Or.inr h
    have hb' : b = 0 ∨ b = 3 := by
      rcases hb with rfl | h
      · exact Or.inl rfl
      · rw [mem_singleton_iff] at h; exact Or.inr h
    have haW : a ∈ W := by rcases ha' with rfl | rfl <;> simp [W]
    have hbW : b ∈ W := by rcases hb' with rfl | rfl <;> simp [W]
    refine ⟨mem_image_of_mem _ haW, mem_image_of_mem _ hbW, ?_, hNotLe⟩
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact absurd hgab (lt_irrefl _)
    · change (0 : EReal) < 1; exact zero_lt_one
    · change (1 : EReal) < 0 at hgab; exact absurd hgab (not_lt_of_ge zero_le_one)
    · exact absurd hgab (lt_irrefl _)
  · intro hInf
    have hg0 : fourElemRT.yieldOn g W' 0 = 0 := by
      apply le_antisymm
      · rw [fourElemRT.yieldOn_eq_sSup_comb_inter]
        refine sSup_le ?_
        rintro _ ⟨s, ⟨hs0, hsW'⟩, rfl⟩
        rcases hsW' with rfl | h
        · exact le_rfl
        · rw [mem_singleton_iff] at h; subst h
          have h := (fourElemRT_convGe_iff 0 3).mp ((fourElemRT.convGe_def 0 3).mpr hs0)
          omega
      · have h0W' : (0 : Fin 4) ∈ W' := Or.inl rfl
        exact fourElemRT.le_yieldOn_self g h0W'
    have hg3 : fourElemRT.yieldOn g W' 3 = 1 := by
      apply le_antisymm
      · rw [fourElemRT.yieldOn_eq_sSup_comb_inter]
        refine sSup_le ?_
        rintro _ ⟨s, ⟨_, hsW'⟩, rfl⟩
        rcases hsW' with rfl | h
        · simp [g]
        · rw [mem_singleton_iff] at h; subst h; simp [g]
      · have h3W' : (3 : Fin 4) ∈ W' := Or.inr (mem_singleton 3)
        exact fourElemRT.le_yieldOn_self g h3W'
    have hf0 : fourElemRT.yieldOn f W 0 = 2 := by
      rw [fourElemRT.yieldOn_eq_sSup_comb_inter]
      apply le_antisymm
      · refine sSup_le ?_
        rintro _ ⟨s, ⟨_, hsW⟩, rfl⟩
        rcases hsW with rfl | rfl | h
        · simp [f]
        · simp [f]
        · rw [mem_singleton_iff] at h; subst h; simp [f]
      · have h01 : (1 : Fin 4) ∈ fourElemRT.comb fourElemRT.free {0} ∩ W :=
          ⟨(fourElemRT.convGe_def 0 1).mp
            ((fourElemRT_convGe_iff 0 1).mpr (Or.inl ⟨rfl, Or.inr rfl⟩)), Or.inr (Or.inl rfl)⟩
        exact le_sSup (mem_image_of_mem f h01)
    have hf3 : fourElemRT.yieldOn f W 3 = 1 := by
      apply le_antisymm
      · rw [fourElemRT.yieldOn_eq_sSup_comb_inter]
        refine sSup_le ?_
        rintro _ ⟨s, ⟨hs3, _⟩, rfl⟩
        have h := (fourElemRT_convGe_iff 3 s).mp ((fourElemRT.convGe_def 3 s).mpr hs3)
        fin_cases s <;> simp [f] at h ⊢
      · have h3W : (3 : Fin 4) ∈ W := Or.inr (Or.inr (mem_singleton 3))
        exact fourElemRT.le_yieldOn_self f h3W
    have hMemG : (0, 3) ∈ interestingPairs (fourElemRT.yieldOn g W') := by
      rw [mem_interestingPairs_iff, hg0, hg3]; exact zero_lt_one
    have hMemF := hInf hMemG
    rw [mem_interestingPairs_iff, hf0, hf3] at hMemF
    exact not_lt_of_ge (EReal.coe_le_coe_iff.mpr (by norm_num)) hMemF

/-- Carrier for the Corollary 66 finiteness counterexample: neutral `e0`, free generators `a n`
(`n : ℕ`), a resource `x0` above all `w n` (`a n * x0 = w n`), and an incomparable resource `y0`. -/
inductive UnionInfCarrier : Type
  | e0 : UnionInfCarrier
  | a : ℕ → UnionInfCarrier
  | x0 : UnionInfCarrier
  | y0 : UnionInfCarrier
  | w : ℕ → UnionInfCarrier
  deriving DecidableEq

private def unionInfSharpMul : UnionInfCarrier → UnionInfCarrier → Set UnionInfCarrier
  | .e0, u => {u}
  | u, .e0 => {u}
  | .a n, .x0 => {.w n}
  | .x0, .a n => {.w n}
  | _, _ => ∅

private lemma unionInfSharpMul_comm (u v : UnionInfCarrier) :
    unionInfSharpMul u v = unionInfSharpMul v u := by
  cases u <;> cases v <;> rfl

private lemma unionInfSharpMul_assoc (u v z : UnionInfCarrier) :
    (⋃ p ∈ unionInfSharpMul u v, unionInfSharpMul p z) =
      ⋃ q ∈ unionInfSharpMul v z, unionInfSharpMul u q := by
  cases u <;> cases v <;> cases z <;>
    ext t <;> simp [unionInfSharpMul]

/-- Resource theory on `UnionInfCarrier` where `free = {e0} ∪ range a`, `a n * x0 = {w n}`, and all
other non-neutral products are `∅` (associative since every triple non-neutral product is `∅` on
both sides!). Thus `↓(x0) = {x0} ∪ range w`, `↓(y0) = {y0}`, and `↓(w n) = {w n}`. -/
def unionInfRT : UniversallyCombinableResourceTheory UnionInfCarrier where
  free := {.e0} ∪ Set.range UnionInfCarrier.a
  comb S T := ⋃ u ∈ S, ⋃ v ∈ T, unionInfSharpMul u v
  neutral := {.e0}
  neutral_subset_free := singleton_subset_iff.mpr (Or.inl rfl)
  comb_comm S T := by
    ext t; simp only [mem_iUnion, exists_prop]
    exact ⟨fun ⟨u, hu, v, hv, h⟩ ↦ ⟨v, hv, u, hu, unionInfSharpMul_comm u v ▸ h⟩,
      fun ⟨v, hv, u, hu, h⟩ ↦ ⟨u, hu, v, hv, unionInfSharpMul_comm v u ▸ h⟩⟩
  comb_assoc S T U := by
    ext t; simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨p, ⟨u, hu, v, hv, hp⟩, z, hz, ht⟩
      have h1 : t ∈ ⋃ q ∈ unionInfSharpMul v z, unionInfSharpMul u q := by
        rw [← unionInfSharpMul_assoc u v z]
        exact mem_iUnion₂.mpr ⟨p, hp, ht⟩
      rcases mem_iUnion₂.mp h1 with ⟨q, hq, htq⟩
      exact ⟨u, hu, q, ⟨v, hv, z, hz, hq⟩, htq⟩
    · rintro ⟨u, hu, q, ⟨v, hv, z, hz, hq⟩, ht⟩
      have h1 : t ∈ ⋃ p ∈ unionInfSharpMul u v, unionInfSharpMul p z := by
        rw [unionInfSharpMul_assoc u v z]
        exact mem_iUnion₂.mpr ⟨q, hq, ht⟩
      rcases mem_iUnion₂.mp h1 with ⟨p, hp, htp⟩
      exact ⟨p, ⟨u, hu, v, hv, hp⟩, z, hz, htp⟩
  neutral_comb S := by
    ext t
    simp only [mem_singleton_iff, mem_iUnion, exists_prop, exists_eq_left]
    constructor
    · rintro ⟨v, hv, htv⟩
      have hEq : t = v := mem_singleton_iff.mp (by cases v <;> exact htv)
      exact hEq ▸ hv
    · intro ht
      exact ⟨t, ht, by cases t <;> simp [unionInfSharpMul]⟩
  free_comb_free_subset := by
    rintro t hmem
    simp only [mem_iUnion, exists_prop] at hmem
    rcases hmem with ⟨u, rfl | ⟨n, rfl⟩, v, rfl | ⟨m, rfl⟩, ht⟩
    · exact mem_singleton_iff.mp ht ▸ Or.inl rfl
    · exact mem_singleton_iff.mp ht ▸ Or.inr ⟨m, rfl⟩
    · exact mem_singleton_iff.mp ht ▸ Or.inr ⟨n, rfl⟩
    · exact False.elim ht
  comb_eq_biUnion S T := by
    ext t; simp only [mem_iUnion, mem_singleton_iff, exists_prop, exists_eq_left]

/-- **Counterexample E to Corollary 66 (finiteness `hFin` needed even when `yieldOn f W u ≠ ⊥` on
`W ∪ W'`)**:
on `unionInfRT` with `W = W' = {y0} ∪ range w`, `g (w n) = 0, g y0 = 1`, and
`f (w n) = 1 - 1/(n+1), f y0 = 1`:
1. `∀ u ∈ W ∪ W', yieldOn f W u ≠ ⊥` (`yieldOn f W (w n) = 1 - 1/(n+1)` and `yieldOn f W y0 = 1`),
2. `yieldOn f W` is at least as informative as `yieldOn g W'` on `W ∪ W'`,
3. yet `MoreInformativeMonotone (yieldOn f W) (yieldOn g W')` FAILS on `UnionInfCarrier` at
   `(x0, y0)` (`yieldOn g W' x0 = 0 < 1 = yieldOn g W' y0`, while
   `yieldOn f W x0 = 1 = yieldOn f W y0` because `(W ∪ W') ∩ ↓(x0) = range w` is infinite). -/
theorem counterexample_moreInformative_yieldOn_union_infinite :
    let W : Set UnionInfCarrier := {.y0} ∪ Set.range UnionInfCarrier.w
    let g : UnionInfCarrier → EReal
      | .y0 => 1
      | _ => 0
    let f : UnionInfCarrier → EReal
      | .y0 => 1
      | .w n => ((1 - 1 / ((n : ℝ) + 1) : ℝ) : EReal)
      | _ => 0
    (∀ u ∈ W ∪ W, unionInfRT.yieldOn f W u ≠ ⊥) ∧
    (∀ r ∈ W ∪ W, ∀ s ∈ W ∪ W,
      unionInfRT.yieldOn g W r < unionInfRT.yieldOn g W s →
        unionInfRT.yieldOn f W r < unionInfRT.yieldOn f W s) ∧
    ¬ MoreInformativeMonotone (unionInfRT.yieldOn f W) (unionInfRT.yieldOn g W) := by
  intro W g f
  have hDownY0 : unionInfRT.comb unionInfRT.free {.y0} ∩ W = {.y0} := by
    ext t
    simp only [unionInfRT, mem_inter_iff, mem_iUnion, mem_union, mem_singleton_iff, mem_range,
      exists_prop, exists_eq_left, W]
    constructor
    · rintro ⟨⟨u, rfl | ⟨n, rfl⟩, ht⟩, _⟩
      · exact mem_singleton_iff.mp ht
      · exact False.elim ht
    · rintro rfl
      exact ⟨⟨.e0, Or.inl rfl, rfl⟩, Or.inl rfl⟩
  have hDownWn : ∀ n : ℕ, unionInfRT.comb unionInfRT.free {.w n} ∩ W = {.w n} := fun n ↦ by
    ext t
    simp only [unionInfRT, mem_inter_iff, mem_iUnion, mem_union, mem_singleton_iff, mem_range,
      exists_prop, exists_eq_left, W]
    constructor
    · rintro ⟨⟨u, rfl | ⟨m, rfl⟩, ht⟩, _⟩
      · exact mem_singleton_iff.mp ht
      · exact False.elim ht
    · rintro rfl
      exact ⟨⟨.e0, Or.inl rfl, rfl⟩, Or.inr ⟨n, rfl⟩⟩
  have hDownX0 : unionInfRT.comb unionInfRT.free {.x0} ∩ W = Set.range UnionInfCarrier.w := by
    ext t
    simp only [unionInfRT, mem_inter_iff, mem_iUnion, mem_union, mem_singleton_iff, mem_range,
      exists_prop, exists_eq_left, W]
    constructor
    · rintro ⟨⟨u, rfl | ⟨n, rfl⟩, ht⟩, htW⟩
      · have htEq : t = .x0 := mem_singleton_iff.mp ht
        subst htEq
        rcases htW with h | ⟨m, hm⟩
        · cases h
        · cases hm
      · have htEq : t = .w n := mem_singleton_iff.mp ht
        exact ⟨n, htEq.symm⟩
    · rintro ⟨n, rfl⟩
      exact ⟨⟨.a n, Or.inr ⟨n, rfl⟩, rfl⟩, Or.inr ⟨n, rfl⟩⟩
  have hgY0 : unionInfRT.yieldOn g W .y0 = 1 := by
    rw [unionInfRT.yieldOn_eq_sSup_comb_inter, hDownY0, image_singleton, sSup_singleton]
  have hfY0 : unionInfRT.yieldOn f W .y0 = 1 := by
    rw [unionInfRT.yieldOn_eq_sSup_comb_inter, hDownY0, image_singleton, sSup_singleton]
  have hgWn : ∀ n : ℕ, unionInfRT.yieldOn g W (.w n) = 0 := fun n ↦ by
    rw [unionInfRT.yieldOn_eq_sSup_comb_inter, hDownWn n, image_singleton, sSup_singleton]
  have hfWn : ∀ n : ℕ, unionInfRT.yieldOn f W (.w n) =
      ((1 - 1 / ((n : ℝ) + 1) : ℝ) : EReal) := fun n ↦ by
    rw [unionInfRT.yieldOn_eq_sSup_comb_inter, hDownWn n, image_singleton, sSup_singleton]
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    rw [union_self] at hu
    rcases hu with rfl | ⟨n, rfl⟩
    · rw [hfY0]; exact EReal.coe_ne_bot 1
    · rw [hfWn n]; exact EReal.coe_ne_bot _
  · intro r hr s hs hlt
    rw [union_self] at hr hs
    rcases hr with rfl | ⟨n, rfl⟩ <;> rcases hs with rfl | ⟨m, rfl⟩
    · rw [hgY0] at hlt; exact absurd hlt (lt_irrefl _)
    · rw [hgY0, hgWn m] at hlt; exact absurd hlt (not_lt_of_ge zero_le_one)
    · rw [hfWn n, hfY0]
      exact (ereal_coe_lt_one_iff _).mpr (sub_lt_self 1 (by positivity))
    · rw [hgWn n, hgWn m] at hlt; exact absurd hlt (lt_irrefl _)
  · intro hInf
    have hgX0 : unionInfRT.yieldOn g W .x0 = 0 := by
      rw [unionInfRT.yieldOn_eq_sSup_comb_inter, hDownX0]
      apply le_antisymm
      · refine sSup_le ?_
        rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
        exact le_rfl
      · exact le_sSup (mem_image_of_mem g (mem_range_self 0))
    have hfX0 : unionInfRT.yieldOn f W .x0 = 1 := by
      rw [unionInfRT.yieldOn_eq_sSup_comb_inter, hDownX0]
      apply le_antisymm
      · refine sSup_le ?_
        rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
        exact (ereal_coe_le_one_iff _).mpr (sub_le_self 1 (by positivity))
      · by_contra hlt
        push Not at hlt
        set m := sSup (f '' Set.range UnionInfCarrier.w)
        have hm0 : (0 : EReal) ≤ m := by
          have h0 : (1 - 1 / (((0 : ℕ) : ℝ) + 1) : ℝ) = 0 := by norm_num
          have hf0 : f (.w 0) = 0 := by
            change ((1 - 1 / (((0 : ℕ) : ℝ) + 1) : ℝ) : EReal) = 0
            rw [h0]; rfl
          exact hf0 ▸ le_sSup (mem_image_of_mem f (mem_range_self 0))
        have hmBot : m ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr (by norm_num)) hm0)
        have hmTop : m ≠ ⊤ := ne_of_lt (lt_of_lt_of_le hlt le_top)
        have hmEq : m = (m.toReal : EReal) := (EReal.coe_toReal hmTop hmBot).symm
        have hmReal1 : m.toReal < 1 := by
          rw [hmEq] at hlt; exact (ereal_coe_lt_one_iff m.toReal).mp hlt
        rcases exists_nat_gt (1 / (1 - m.toReal)) with ⟨N, hN⟩
        have h1mPos : 0 < 1 - m.toReal := sub_pos.mpr hmReal1
        have hN1Pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have hDiv : 1 / ((N : ℝ) + 1) < 1 - m.toReal := by
          rw [div_lt_iff₀ hN1Pos]
          have hMul : 1 < (N : ℝ) * (1 - m.toReal) := (div_lt_iff₀ h1mPos).mp hN
          nlinarith
        have hLess : m < f (.w N) := by
          calc
            m = (m.toReal : EReal) := hmEq
            _ < f (.w N) := EReal.coe_lt_coe_iff.mpr (by linarith)
        exact not_lt_of_ge (le_sSup (mem_image_of_mem f (mem_range_self N))) hLess
    have hMemG : (.x0, .y0) ∈ interestingPairs (unionInfRT.yieldOn g W) := by
      rw [mem_interestingPairs_iff, hgX0, hgY0]; exact zero_lt_one
    have hMemF := hInf hMemG
    rw [mem_interestingPairs_iff, hfX0, hfY0] at hMemF
    exact lt_irrefl _ hMemF

/-- Resource theory constructed from any linear order `(L, ≤)` by adjoining a neutral top element
`none : Option L` (`some a * some b = {some c | c ≤ min a b}`), inducing the linear order
`some a ⪰ some b ↔ b ≤ a` on the chain `Set.range Option.some`. -/
private def linearChainRT (L : Type*) [LinearOrder L] :
    UniversallyCombinableResourceTheory (Option L) where
  free := univ
  comb S T := {z | ∃ u ∈ S, ∃ v ∈ T,
    match u, v with
    | none, w => z = w
    | w, none => z = w
    | some a, some b => ∃ c : L, c ≤ min a b ∧ z = some c}
  neutral := {none}
  neutral_subset_free _ _ := trivial
  comb_comm S T := by
    ext z; simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu, v, hv, h⟩
      refine ⟨v, hv, u, hu, ?_⟩
      cases u <;> cases v <;> simpa [min_comm] using h
    · rintro ⟨v, hv, u, hu, h⟩
      refine ⟨u, hu, v, hv, ?_⟩
      cases u <;> cases v <;> simpa [min_comm] using h
  comb_assoc S T U := by
    ext z; simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨p, ⟨u, hu, v, hv, hp⟩, w, hw, hz⟩
      cases u with
      | none =>
        exact ⟨none, hu, z, ⟨v, hv, w, hw, hp ▸ hz⟩, rfl⟩
      | some a =>
        cases v with
        | none =>
          have hpa : p = some a := hp
          subst hpa
          cases w with
          | none =>
            exact ⟨some a, hu, none, ⟨none, hv, none, hw, rfl⟩, hz⟩
          | some d =>
            rcases hz with ⟨c, hc, rfl⟩
            exact ⟨some a, hu, some d, ⟨none, hv, some d, hw, rfl⟩, c, hc, rfl⟩
        | some b =>
          rcases hp with ⟨m, hm, rfl⟩
          cases w with
          | none =>
            subst hz
            exact ⟨some a, hu, some b, ⟨some b, hv, none, hw, rfl⟩, m, hm, rfl⟩
          | some d =>
            rcases hz with ⟨c, hc, rfl⟩
            have hm' : m ≤ a ∧ m ≤ b := le_min_iff.mp hm
            have hc' : c ≤ m ∧ c ≤ d := le_min_iff.mp hc
            have hcMin : c ≤ min a (min b d) :=
              le_min (hc'.1.trans hm'.1) (le_min (hc'.1.trans hm'.2) hc'.2)
            exact ⟨some a, hu, some (min b d),
              ⟨some b, hv, some d, hw, min b d, le_rfl, rfl⟩, c, hcMin, rfl⟩
    · rintro ⟨u, hu, q, ⟨v, hv, w, hw, hq⟩, hz⟩
      cases u with
      | none =>
        exact ⟨v, ⟨none, hu, v, hv, rfl⟩, w, hw, hz.symm ▸ hq⟩
      | some a =>
        cases v with
        | none =>
          exact ⟨some a, ⟨some a, hu, none, hv, rfl⟩, w, hw, hq ▸ hz⟩
        | some b =>
          cases w with
          | none =>
            have hqb : q = some b := hq
            subst hqb
            rcases hz with ⟨c, hc, rfl⟩
            exact ⟨some c, ⟨some a, hu, some b, hv, c, hc, rfl⟩, none, hw, rfl⟩
          | some d =>
            rcases hq with ⟨m, hm, rfl⟩
            rcases hz with ⟨c, hc, rfl⟩
            have hm' : m ≤ b ∧ m ≤ d := le_min_iff.mp hm
            have hc' : c ≤ a ∧ c ≤ m := le_min_iff.mp hc
            have hcMin : c ≤ min (min a b) d :=
              le_min (le_min hc'.1 (hc'.2.trans hm'.1)) (hc'.2.trans hm'.2)
            exact ⟨some (min a b),
              ⟨some a, hu, some b, hv, min a b, le_rfl, rfl⟩, some d, hw, c, hcMin, rfl⟩
  neutral_comb S := by
    ext z; simp only [mem_ofPred_eq, mem_singleton_iff, exists_eq_left]
    exact ⟨fun ⟨v, hv, hz⟩ ↦ hz ▸ hv, fun hz ↦ ⟨z, hz, rfl⟩⟩
  free_comb_free_subset _ _ := trivial
  comb_eq_biUnion S T := by
    ext z; simp only [mem_ofPred_eq, mem_iUnion, mem_singleton_iff, exists_prop, exists_eq_left]

private lemma linearChainRT_convGe_some_iff {L : Type*} [LinearOrder L] (a b : L) :
    (linearChainRT L).convGe (some a) (some b) ↔ b ≤ a := by
  rw [(linearChainRT L).convGe_def]
  simp only [linearChainRT, mem_ofPred_eq, mem_univ, mem_singleton_iff, true_and, exists_eq_left]
  constructor
  · rintro ⟨u, h⟩
    cases u with
    | none => cases h; exact le_rfl
    | some x =>
      rcases h with ⟨c, hc, hEq⟩
      cases hEq
      exact (le_min_iff.mp hc).2
  · intro hba
    exact ⟨some b, b, le_min le_rfl hba, rfl⟩

private lemma linearChain_no_dominating_of_cantor (L : Type*) [LinearOrder L]
    (hNoInj : ∀ h : L → EReal, ¬ Function.Injective h) :
    ∃ (RT : UniversallyCombinableResourceTheory (Option L)) (W : Set (Option L)),
      (∀ x ∈ W, ∀ y ∈ W, RT.convGe x y ∨ RT.convGe y x) ∧
      (¬ ∃ f : Option L → EReal, ∀ g : Option L → EReal,
        MoreInformativePartial (fun z : RT.Res ↦ f z.val) (RT.toRes '' W)
          (fun z : RT.Res ↦ g z.val) (RT.toRes '' W)) ∧
      (¬ ∃ f : Option L → EReal, ∀ g : Option L → EReal,
        MoreInformativeMonotone (RT.yieldOn f W) (RT.yieldOn g W)) ∧
      (¬ ∃ f : Option L → EReal, ∀ g : Option L → EReal,
        MoreInformativeMonotone (RT.costOn f W) (RT.costOn g W)) := by
  classical
  let RT := linearChainRT L
  let W : Set (Option L) := Set.range Option.some
  have hChain : ∀ x ∈ W, ∀ y ∈ W, RT.convGe x y ∨ RT.convGe y x := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [linearChainRT_convGe_some_iff, linearChainRT_convGe_some_iff]
    exact le_total b a
  -- `stepFn v` is monotone on `W` (`RT.toRes (some x) ≤ RT.toRes (some y)` iff `x ≤ y`).
  let stepFn : L → Option L → EReal := fun v z ↦
    match z with
    | none => 0
    | some x => if v ≤ x then 1 else 0
  have hStepMonoOn : ∀ v : L,
      MonotoneOn (fun z : RT.Res ↦ stepFn v z.val) (RT.toRes '' W) := by
    intro v
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩ _ ⟨_, ⟨y, rfl⟩, rfl⟩ hxy
    have hxy' : x ≤ y := (linearChainRT_convGe_some_iff y x).mp ((RT.res_le_iff _ _).mp hxy)
    change (if v ≤ x then (1 : EReal) else 0) ≤ if v ≤ y then 1 else 0
    by_cases hvx : v ≤ x
    · rw [ite_eq_left hvx, ite_eq_left (hvx.trans hxy')]
    · rw [ite_eq_right hvx]
      split_ifs
      · exact zero_le_one
      · exact le_rfl
  refine ⟨RT, W, hChain, ?_, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    have hStrict : ∀ u v : L, u < v → f (some u) < f (some v) := by
      intro u v huv
      have hNotVu : ¬ (v ≤ u) := not_le_of_gt huv
      have hgu : stepFn v (some u) = 0 := ite_eq_right hNotVu
      have hgv : stepFn v (some v) = 1 := ite_eq_left le_rfl
      have hNotLe : ¬ RT.toRes (some v) ≤ RT.toRes (some u) := by
        rw [RT.res_le_iff]
        exact fun hc ↦ hNotVu ((linearChainRT_convGe_some_iff u v).mp hc)
      have hMemG : (RT.toRes (some u), RT.toRes (some v)) ∈
          partialInterestingPairs (fun z : RT.Res ↦ stepFn v z.val) (RT.toRes '' W) :=
        ⟨mem_image_of_mem _ (mem_range_self u), mem_image_of_mem _ (mem_range_self v),
          by change stepFn v (some u) < stepFn v (some v); rw [hgu, hgv]; exact zero_lt_one,
          hNotLe⟩
      exact (hf (stepFn v) hMemG).2.2.1
    have hinj : Function.Injective (fun a : L ↦ f (some a)) := by
      intro a b hab
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact absurd hab (ne_of_lt (hStrict a b hlt))
      · rfl
      · exact absurd hab (ne_of_gt (hStrict b a hgt))
    exact hNoInj (fun a : L ↦ f (some a)) hinj
  · rintro ⟨f, hf⟩
    have hStrict : ∀ u v : L, u < v → RT.yieldOn f W (some u) < RT.yieldOn f W (some v) := by
      intro u v huv
      have hNotVu : ¬ (v ≤ u) := not_le_of_gt huv
      have hYu : RT.yieldOn (stepFn v) W (some u) = 0 := by
        rw [RT.yieldOn_eq_of_monotoneOn (hStepMonoOn v) (mem_range_self u)]
        exact ite_eq_right hNotVu
      have hYv : RT.yieldOn (stepFn v) W (some v) = 1 := by
        rw [RT.yieldOn_eq_of_monotoneOn (hStepMonoOn v) (mem_range_self v)]
        exact ite_eq_left le_rfl
      have hMemG : (some u, some v) ∈ interestingPairs (RT.yieldOn (stepFn v) W) := by
        rw [mem_interestingPairs_iff, hYu, hYv]
        exact zero_lt_one
      exact (mem_interestingPairs_iff _ _).mp (hf (stepFn v) hMemG)
    have hinj : Function.Injective (fun a : L ↦ RT.yieldOn f W (some a)) := by
      intro a b hab
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact absurd hab (ne_of_lt (hStrict a b hlt))
      · rfl
      · exact absurd hab (ne_of_gt (hStrict b a hgt))
    exact hNoInj (fun a : L ↦ RT.yieldOn f W (some a)) hinj
  · rintro ⟨f, hf⟩
    have hStrict : ∀ u v : L, u < v → RT.costOn f W (some u) < RT.costOn f W (some v) := by
      intro u v huv
      have hNotVu : ¬ (v ≤ u) := not_le_of_gt huv
      have hCu : RT.costOn (stepFn v) W (some u) = 0 := by
        rw [RT.costOn_eq_of_monotoneOn (hStepMonoOn v) (mem_range_self u)]
        exact ite_eq_right hNotVu
      have hCv : RT.costOn (stepFn v) W (some v) = 1 := by
        rw [RT.costOn_eq_of_monotoneOn (hStepMonoOn v) (mem_range_self v)]
        exact ite_eq_left le_rfl
      have hMemG : (some u, some v) ∈ interestingPairs (RT.costOn (stepFn v) W) := by
        rw [mem_interestingPairs_iff, hCu, hCv]
        exact zero_lt_one
      exact (mem_interestingPairs_iff _ _).mp (hf (stepFn v) hMemG)
    have hinj : Function.Injective (fun a : L ↦ RT.costOn f W (some a)) := by
      intro a b hab
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact absurd hab (ne_of_lt (hStrict a b hlt))
      · rfl
      · exact absurd hab (ne_of_gt (hStrict b a hgt))
    exact hNoInj (fun a : L ↦ RT.costOn f W (some a)) hinj

/-- **Counterexample to unguarded Example 68 ("chains admit a most informative function")
(`sections/Ordering_monotones.tex`, lines 259–264)**: equipping `Set EReal` with a well-order
`LinearOrder` gives a universally combinable resource theory `RT` on `Option (Set EReal)` in which
`W = Set.range Option.some` is a chain (`∀ a ∈ W, ∀ b ∈ W, a ⪰ b ∨ b ⪰ a`), yet NO function
`f : Option (Set EReal) → EReal` can be maximally informative on `W` (`MoreInformativePartial`),
nor make `RT.yieldOn f W` or `RT.costOn f W` maximally informative (`MoreInformativeMonotone`), by
Cantor's theorem (`Function.cantor_injective`). -/
theorem counterexample_uncountable_chain_no_most_informative_monotone :
    ∃ (RT : UniversallyCombinableResourceTheory (Option (Set EReal)))
      (W : Set (Option (Set EReal))),
      (∀ x ∈ W, ∀ y ∈ W, RT.convGe x y ∨ RT.convGe y x) ∧
      (¬ ∃ f : Option (Set EReal) → EReal, ∀ g : Option (Set EReal) → EReal,
        MoreInformativePartial (fun z : RT.Res ↦ f z.val) (RT.toRes '' W)
          (fun z : RT.Res ↦ g z.val) (RT.toRes '' W)) ∧
      (¬ ∃ f : Option (Set EReal) → EReal, ∀ g : Option (Set EReal) → EReal,
        MoreInformativeMonotone (RT.yieldOn f W) (RT.yieldOn g W)) ∧
      (¬ ∃ f : Option (Set EReal) → EReal, ∀ g : Option (Set EReal) → EReal,
        MoreInformativeMonotone (RT.costOn f W) (RT.costOn g W)) := by
  obtain ⟨RT, W, hChain, hPart, hYield, hCost⟩ :=
    @linearChain_no_dominating_of_cantor (Set EReal)
      (@linearOrderOfSTO (Set EReal) WellOrderingRel inferInstance (Classical.decRel _))
      Function.cantor_injective
  exact ⟨RT, W, hChain, hPart, hYield, hCost⟩

/-- Discrete two-element partial order (`x ≤ y ↔ x = y`) for the First Isomorphism Theorem
counterexample. -/
inductive DiscBool : Type
  | f0 : DiscBool
  | f1 : DiscBool
  deriving DecidableEq

instance instPartialOrderDiscBool : PartialOrder DiscBool where
  le a b := a = b
  le_refl _ := rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h _ := h

/-- **Counterexamples to un-repaired Theorem 69 (`sections/Proofs.tex`, lines 214–243,
Eqs. (142)–(145))**:
1. For the order-preserving bijection `φ : DiscBool →o Bool` (`f0 ↦ false, f1 ↦ true`),
   `φ.kernelRel` is equality (`x = y`), so Eq. (144) `[a₁] ≤ [a₂] ↔ a₁ ≤ a₂` defines a valid
   partial order isomorphic to `DiscBool`, yet `DiscBool` is NOT order-isomorphic to
   `Antisymmetrization (Set.range φ) (· ≤ ·)` (`≃o Bool`), because `DiscBool` has incomparable
   elements while `Bool` is linearly ordered.
2. For the constant order-preserving map `ψ : Bool →o Unit`, `false ~_ψ true` (`ψ.kernelRel false
   true`), yet `false ≤ true` and `¬(true ≤ false)`, so Eq. (144) (`[a₁] ≤ [a₂] ↔ a₁ ≤ a₂`) is not
   even well-defined on `~_ψ`-equivalence classes. -/
theorem counterexample_preorderFirstIsomorphism_not_reflecting :
    (∃ φ : DiscBool →o Bool,
      (∀ x y : DiscBool, φ.kernelRel x y ↔ x = y) ∧
      IsEmpty (DiscBool ≃o Antisymmetrization (Set.range φ) (· ≤ ·))) ∧
    (∃ ψ : Bool →o Unit,
      ψ.kernelRel false true ∧ (false ≤ true ∧ ¬ (true ≤ false))) := by
  refine ⟨?_, ?_⟩
  · let φ : DiscBool →o Bool :=
      { toFun := fun x ↦ match x with | .f0 => false | .f1 => true
        monotone' := fun a b hab ↦ by subst hab; exact le_rfl }
    refine ⟨φ, ?_, ⟨fun e ↦ ?_⟩⟩
    · intro x y
      rw [OrderHom.kernelRel_iff]
      cases x <;> cases y <;> dsimp only [φ, OrderHom.coe_mk] <;> decide
    · have hRangeTotal : ∀ u v : Antisymmetrization (Set.range φ) (· ≤ ·), u ≤ v ∨ v ≤ u :=
        fun u v ↦ Quotient.inductionOn₂' u v fun a b ↦ le_total a.1 b.1
      rcases hRangeTotal (e .f0) (e .f1) with h01 | h10
      · have hEq : DiscBool.f0 = DiscBool.f1 := e.map_rel_iff.mp h01
        cases hEq
      · have hEq : DiscBool.f1 = DiscBool.f0 := e.map_rel_iff.mp h10
        cases hEq
  · refine ⟨⟨fun _ ↦ (), fun _ _ _ ↦ le_rfl⟩, ⟨le_rfl, le_rfl⟩, Bool.false_le true, by decide⟩

end FormalizationNotesCounterexamples

end Papers.arxiv_1912_07085
