module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Skutin, "Proof of a Conjecture of
   Wiegold for nilpotent Lie algebras", arXiv:1901.09540, https://arxiv.org/abs/1901.09540v2.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1901_09540.Defs
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Counterexamples for Source Discrepancies in Lemma 2.3 and Theorem 5.1

Explicit finite-dimensional nilpotent Lie algebra counterexamples on `𝔟₃(F) × 𝔟₃(F)` (the
direct product of two 3-dimensional Heisenberg Lie algebras) demonstrating why the omitted
hypotheses in `main.tex` are mathematically necessary:

1. **Lemma 2.3** (`main.tex`, lines 101–110) omits `dim (g / h) = 1`: taking `g = 𝔟₃(F) × 𝔟₃(F)`
   and `h = Z(g)` (a 2-dimensional central ideal of codimension `4`), every `u ∈ h` satisfies
   `b_h(u) = 0 = b(u)`, so `f = h`, yet `dim [h, h] = 0` while `dim [g, g] = 2`.
2. **Theorem 5.1** (`main.tex`, lines 149–163) omits "proper" before "subalgebras" in condition
   (1): over `F = 𝔽₂`, `g = 𝔟₃(𝔽₂) × 𝔟₃(𝔽₂)`, `n = 1`, `k = 1`, taking the `|𝔽₂| = 2` non-proper
   subalgebras `⊤, ⊤` satisfies both (1) and (2) while `dim [g, g] = 2 > (n-1)(n-2)/2 + k = 1`.

## Main declarations

- `Papers.arxiv_1901_09540.Heisenberg3Prod`: the 6-dimensional direct product `𝔟₃(F) × 𝔟₃(F)` of
  two 3-dimensional Heisenberg Lie algebras over a field `F`.
- `Papers.arxiv_1901_09540.counterexample_lemma_two_three`: refutation of Lemma 2.3 (parts 1 and
  2) without the codimension-`1` hypothesis on `h`.
- `Papers.arxiv_1901_09540.counterexample_theorem_five_one`: refutation of Theorem 5.1 without
  properness of the covering subalgebras.

## Source correspondence

- `main.tex`, Lemma 2.3 (lines 101–110) and Theorem 5.1
  (lines 149–163).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_1901_09540

section HeisenbergProd

/-- The 6-dimensional direct product `𝔟₃(F) × 𝔟₃(F)` of two 3-dimensional Heisenberg Lie algebras
over a field `F`, with basis `x₁, y₁, z₁, x₂, y₂, z₂` and `[x₁, y₁] = z₁`, `[x₂, y₂] = z₂`. -/
@[ext]
structure Heisenberg3Prod (F : Type*) where
  /-- First generator of the first Heisenberg factor. -/
  x₁ : F
  /-- Second generator of the first Heisenberg factor. -/
  y₁ : F
  /-- Central commutator `[x₁, y₁]` of the first Heisenberg factor. -/
  z₁ : F
  /-- First generator of the second Heisenberg factor. -/
  x₂ : F
  /-- Second generator of the second Heisenberg factor. -/
  y₂ : F
  /-- Central commutator `[x₂, y₂]` of the second Heisenberg factor. -/
  z₂ : F

variable {F : Type*} [Field F]

instance : Zero (Heisenberg3Prod F) := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
instance : Add (Heisenberg3Prod F) :=
  ⟨fun a b => ⟨a.x₁ + b.x₁, a.y₁ + b.y₁, a.z₁ + b.z₁, a.x₂ + b.x₂, a.y₂ + b.y₂, a.z₂ + b.z₂⟩⟩
instance : Neg (Heisenberg3Prod F) :=
  ⟨fun a => ⟨-a.x₁, -a.y₁, -a.z₁, -a.x₂, -a.y₂, -a.z₂⟩⟩
instance : Sub (Heisenberg3Prod F) :=
  ⟨fun a b => ⟨a.x₁ - b.x₁, a.y₁ - b.y₁, a.z₁ - b.z₁, a.x₂ - b.x₂, a.y₂ - b.y₂, a.z₂ - b.z₂⟩⟩
instance : SMul F (Heisenberg3Prod F) :=
  ⟨fun r a => ⟨r * a.x₁, r * a.y₁, r * a.z₁, r * a.x₂, r * a.y₂, r * a.z₂⟩⟩
instance : Bracket (Heisenberg3Prod F) (Heisenberg3Prod F) :=
  ⟨fun a b => ⟨0, 0, a.x₁ * b.y₁ - a.y₁ * b.x₁, 0, 0, a.x₂ * b.y₂ - a.y₂ * b.x₂⟩⟩

@[simp] theorem Heisenberg3Prod.zero_x₁ : (0 : Heisenberg3Prod F).x₁ = 0 := rfl
@[simp] theorem Heisenberg3Prod.zero_y₁ : (0 : Heisenberg3Prod F).y₁ = 0 := rfl
@[simp] theorem Heisenberg3Prod.zero_z₁ : (0 : Heisenberg3Prod F).z₁ = 0 := rfl
@[simp] theorem Heisenberg3Prod.zero_x₂ : (0 : Heisenberg3Prod F).x₂ = 0 := rfl
@[simp] theorem Heisenberg3Prod.zero_y₂ : (0 : Heisenberg3Prod F).y₂ = 0 := rfl
@[simp] theorem Heisenberg3Prod.zero_z₂ : (0 : Heisenberg3Prod F).z₂ = 0 := rfl
@[simp] theorem Heisenberg3Prod.add_x₁ (a b : Heisenberg3Prod F) : (a + b).x₁ = a.x₁ + b.x₁ := rfl
@[simp] theorem Heisenberg3Prod.add_y₁ (a b : Heisenberg3Prod F) : (a + b).y₁ = a.y₁ + b.y₁ := rfl
@[simp] theorem Heisenberg3Prod.add_z₁ (a b : Heisenberg3Prod F) : (a + b).z₁ = a.z₁ + b.z₁ := rfl
@[simp] theorem Heisenberg3Prod.add_x₂ (a b : Heisenberg3Prod F) : (a + b).x₂ = a.x₂ + b.x₂ := rfl
@[simp] theorem Heisenberg3Prod.add_y₂ (a b : Heisenberg3Prod F) : (a + b).y₂ = a.y₂ + b.y₂ := rfl
@[simp] theorem Heisenberg3Prod.add_z₂ (a b : Heisenberg3Prod F) : (a + b).z₂ = a.z₂ + b.z₂ := rfl
@[simp] theorem Heisenberg3Prod.neg_x₁ (a : Heisenberg3Prod F) : (-a).x₁ = -a.x₁ := rfl
@[simp] theorem Heisenberg3Prod.neg_y₁ (a : Heisenberg3Prod F) : (-a).y₁ = -a.y₁ := rfl
@[simp] theorem Heisenberg3Prod.neg_z₁ (a : Heisenberg3Prod F) : (-a).z₁ = -a.z₁ := rfl
@[simp] theorem Heisenberg3Prod.neg_x₂ (a : Heisenberg3Prod F) : (-a).x₂ = -a.x₂ := rfl
@[simp] theorem Heisenberg3Prod.neg_y₂ (a : Heisenberg3Prod F) : (-a).y₂ = -a.y₂ := rfl
@[simp] theorem Heisenberg3Prod.neg_z₂ (a : Heisenberg3Prod F) : (-a).z₂ = -a.z₂ := rfl
@[simp] theorem Heisenberg3Prod.sub_x₁ (a b : Heisenberg3Prod F) : (a - b).x₁ = a.x₁ - b.x₁ := rfl
@[simp] theorem Heisenberg3Prod.sub_y₁ (a b : Heisenberg3Prod F) : (a - b).y₁ = a.y₁ - b.y₁ := rfl
@[simp] theorem Heisenberg3Prod.sub_z₁ (a b : Heisenberg3Prod F) : (a - b).z₁ = a.z₁ - b.z₁ := rfl
@[simp] theorem Heisenberg3Prod.sub_x₂ (a b : Heisenberg3Prod F) : (a - b).x₂ = a.x₂ - b.x₂ := rfl
@[simp] theorem Heisenberg3Prod.sub_y₂ (a b : Heisenberg3Prod F) : (a - b).y₂ = a.y₂ - b.y₂ := rfl
@[simp] theorem Heisenberg3Prod.sub_z₂ (a b : Heisenberg3Prod F) : (a - b).z₂ = a.z₂ - b.z₂ := rfl
@[simp] theorem Heisenberg3Prod.smul_x₁ (r : F) (a : Heisenberg3Prod F) :
    (r • a).x₁ = r * a.x₁ := rfl
@[simp] theorem Heisenberg3Prod.smul_y₁ (r : F) (a : Heisenberg3Prod F) :
    (r • a).y₁ = r * a.y₁ := rfl
@[simp] theorem Heisenberg3Prod.smul_z₁ (r : F) (a : Heisenberg3Prod F) :
    (r • a).z₁ = r * a.z₁ := rfl
@[simp] theorem Heisenberg3Prod.smul_x₂ (r : F) (a : Heisenberg3Prod F) :
    (r • a).x₂ = r * a.x₂ := rfl
@[simp] theorem Heisenberg3Prod.smul_y₂ (r : F) (a : Heisenberg3Prod F) :
    (r • a).y₂ = r * a.y₂ := rfl
@[simp] theorem Heisenberg3Prod.smul_z₂ (r : F) (a : Heisenberg3Prod F) :
    (r • a).z₂ = r * a.z₂ := rfl
@[simp] theorem Heisenberg3Prod.bracket_x₁ (a b : Heisenberg3Prod F) : ⁅a, b⁆.x₁ = 0 := rfl
@[simp] theorem Heisenberg3Prod.bracket_y₁ (a b : Heisenberg3Prod F) : ⁅a, b⁆.y₁ = 0 := rfl
@[simp] theorem Heisenberg3Prod.bracket_z₁ (a b : Heisenberg3Prod F) :
    ⁅a, b⁆.z₁ = a.x₁ * b.y₁ - a.y₁ * b.x₁ := rfl
@[simp] theorem Heisenberg3Prod.bracket_x₂ (a b : Heisenberg3Prod F) : ⁅a, b⁆.x₂ = 0 := rfl
@[simp] theorem Heisenberg3Prod.bracket_y₂ (a b : Heisenberg3Prod F) : ⁅a, b⁆.y₂ = 0 := rfl
@[simp] theorem Heisenberg3Prod.bracket_z₂ (a b : Heisenberg3Prod F) :
    ⁅a, b⁆.z₂ = a.x₂ * b.y₂ - a.y₂ * b.x₂ := rfl

instance : AddCommGroup (Heisenberg3Prod F) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]

instance : Module F (Heisenberg3Prod F) where
  one_smul a := by ext <;> simp
  mul_smul r s a := by ext <;> simp [mul_assoc]
  smul_zero r := by ext <;> simp
  smul_add r a b := by ext <;> simp [mul_add]
  add_smul r s a := by ext <;> simp [add_mul]
  zero_smul a := by ext <;> simp

instance : LieRing (Heisenberg3Prod F) where
  add_lie a b c := by ext <;> simp <;> ring
  lie_add a b c := by ext <;> simp <;> ring
  lie_self a := by ext <;> simp <;> ring
  leibniz_lie a b c := by ext <;> simp

instance : LieAlgebra F (Heisenberg3Prod F) where
  lie_smul r a b := by ext <;> simp <;> ring

instance : LieRing.IsNilpotent (Heisenberg3Prod F) := by
  constructor
  refine ⟨2, ?_⟩
  have hle : LieModule.lowerCentralSeries ℤ (Heisenberg3Prod F) (Heisenberg3Prod F) 1 ≤
      LieModule.maxTrivSubmodule ℤ (Heisenberg3Prod F) (Heisenberg3Prod F) := by
    rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
      LieSubmodule.lie_le_iff]
    intro b _ c _
    rw [LieModule.mem_maxTrivSubmodule]
    intro a
    ext <;> simp
  rw [eq_bot_iff, LieModule.lowerCentralSeries_succ, LieSubmodule.lie_le_iff]
  intro a _ y hy
  rw [LieSubmodule.mem_bot]
  exact (LieModule.mem_maxTrivSubmodule ℤ (Heisenberg3Prod F) (Heisenberg3Prod F) y).mp (hle hy) a

end HeisenbergProd

section HeisenbergProdHelpers

private def heisenberg3ProdEquiv (F : Type*) [Field F] : Heisenberg3Prod F ≃ₗ[F] (Fin 6 → F) where
  toFun a := ![a.x₁, a.y₁, a.z₁, a.x₂, a.y₂, a.z₂]
  map_add' a b := by ext i; fin_cases i <;> rfl
  map_smul' r a := by ext i; fin_cases i <;> rfl
  invFun v := ⟨v 0, v 1, v 2, v 3, v 4, v 5⟩
  left_inv a := by ext <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl

instance (F : Type*) [Field F] : FiniteDimensional F (Heisenberg3Prod F) :=
  LinearEquiv.finiteDimensional (heisenberg3ProdEquiv F).symm

private def centerIdealProd (F : Type*) [Field F] : LieIdeal F (Heisenberg3Prod F) where
  toSubmodule :=
    { carrier := {p | p.x₁ = 0 ∧ p.y₁ = 0 ∧ p.x₂ = 0 ∧ p.y₂ = 0}
      zero_mem' := by simp
      add_mem' := fun ha hb => ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1],
        by simp [ha.2.2.1, hb.2.2.1], by simp [ha.2.2.2, hb.2.2.2]⟩
      smul_mem' := fun r a ha => ⟨by simp [ha.1], by simp [ha.2.1],
        by simp [ha.2.2.1], by simp [ha.2.2.2]⟩ }
  lie_mem {a b} _ := ⟨by simp, by simp, by simp, by simp⟩

private theorem derivedSeries_prod_eq_center (F : Type*) [Field F] :
    LieAlgebra.derivedSeries F (Heisenberg3Prod F) 1 = centerIdealProd F := by
  refine le_antisymm ?_ ?_
  · rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lie_le_iff]
    intro a _ b _
    exact ⟨by simp, by simp, by simp, by simp⟩
  · intro p hp
    rcases p with ⟨x₁, y₁, z₁, x₂, y₂, z₂⟩
    obtain ⟨hx₁, hy₁, hx₂, hy₂⟩ := hp
    simp only at hx₁ hy₁ hx₂ hy₂
    subst hx₁; subst hy₁; subst hx₂; subst hy₂
    have heq : (⟨0, 0, z₁, 0, 0, z₂⟩ : Heisenberg3Prod F) =
        ⁅(⟨1, 0, 0, 0, 0, 0⟩ : Heisenberg3Prod F),
          (⟨0, z₁, 0, 0, 0, 0⟩ : Heisenberg3Prod F)⁆ +
        ⁅(⟨0, 0, 0, 1, 0, 0⟩ : Heisenberg3Prod F),
          (⟨0, 0, 0, 0, z₂, 0⟩ : Heisenberg3Prod F)⁆ := by
      ext <;> simp
    rw [heq]
    change _ ∈ (LieAlgebra.derivedSeries F (Heisenberg3Prod F) 1 :
      Submodule F (Heisenberg3Prod F))
    rw [LieAlgebra.coe_derivedSeries_one_eq]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨_, _, rfl⟩)
      (Submodule.subset_span ⟨_, _, rfl⟩)

private theorem finrank_centerIdealProd (F : Type*) [Field F] :
    Module.finrank F (centerIdealProd F).toSubmodule = 2 := by
  let e : (centerIdealProd F).toSubmodule ≃ₗ[F] (Fin 2 → F) :=
    { toFun := fun p => ![p.1.z₁, p.1.z₂]
      map_add' := fun a b => by ext i; fin_cases i <;> rfl
      map_smul' := fun r a => by ext i; fin_cases i <;> rfl
      invFun := fun v => ⟨⟨0, 0, v 0, 0, 0, v 1⟩, by simp [centerIdealProd]⟩
      left_inv := fun ⟨⟨x₁, y₁, z₁, x₂, y₂, z₂⟩, hp⟩ => by
        obtain ⟨hx₁, hy₁, hx₂, hy₂⟩ := hp
        simp only at hx₁ hy₁ hx₂ hy₂
        ext <;> simp [hx₁, hy₁, hx₂, hy₂]
      right_inv := fun v => by ext i; fin_cases i <;> rfl }
  rw [LinearEquiv.finrank_eq e, Module.finrank_fin_fun]

end HeisenbergProdHelpers

section Counterexamples

/-- **Counterexample to unmodified Lemma 2.3**: For `g = 𝔟₃(F) × 𝔟₃(F)` and its 2-dimensional
central ideal `h = Z(g)` (which has codimension `4 ≠ 1` in `g`), the ideal `f` generated by
`{u ∈ h | b_h(u) = b(u)}` satisfies `f = h`, yet `[h, h] = 0` (`dim [h, h] = 0`) while
`dim [g, g] = 2`, refuting both parts (1) and (2) of Lemma 2.3 when `dim (g / h) = 1` is omitted. -/
theorem counterexample_lemma_two_three.{u} (F : Type u) [Field F] :
    ∃ (g : Type u) (_ : LieRing g) (_ : LieAlgebra F g) (_ : FiniteDimensional F g)
      (_ : LieRing.IsNilpotent g) (h : LieIdeal F g),
      LieSubmodule.lieSpan F g
        {x : g | ∃ _ : x ∈ h, finBreadthIn h.toLieSubalgebra x = finBreadth F x} = h ∧
      LieAlgebra.derivedSeries F g 1 ≠ LieAlgebra.derivedSeriesOfIdeal F g 1 h ∧
      ¬ (Module.finrank F (LieAlgebra.derivedSeries F g 1) ≤
          Module.finrank F (LieAlgebra.derivedSeries F h 1) + 1) := by
  have hf_eq : LieSubmodule.lieSpan F (Heisenberg3Prod F)
      {x : Heisenberg3Prod F | ∃ _ : x ∈ centerIdealProd F,
        finBreadthIn (centerIdealProd F).toLieSubalgebra x = finBreadth F x} =
      centerIdealProd F := by
    refine le_antisymm ?_ ?_
    · rw [LieSubmodule.lieSpan_le]
      rintro x ⟨hx, _⟩
      exact hx
    · intro x hx
      have hbr : finBreadthIn (centerIdealProd F).toLieSubalgebra x = finBreadth F x := by
        have h0_h : finBreadthIn (centerIdealProd F).toLieSubalgebra x = 0 := by
          rw [finBreadthIn_eq_finrank_range, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
          refine LinearMap.ext fun y => ?_
          simp only [adIn_apply, LinearMap.zero_apply]
          obtain ⟨hx₁, hy₁, hx₂, hy₂⟩ := hx
          ext <;> simp [hx₁, hy₁, hx₂, hy₂]
        have h0_g : finBreadth F x = 0 := by
          rw [finBreadth_eq_finrank_range, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
          refine LinearMap.ext fun y => ?_
          simp only [LieAlgebra.ad_apply, LinearMap.zero_apply]
          obtain ⟨hx₁, hy₁, hx₂, hy₂⟩ := hx
          ext <;> simp [hx₁, hy₁, hx₂, hy₂]
        rw [h0_h, h0_g]
      exact LieSubmodule.subset_lieSpan ⟨hx, hbr⟩
  have hDh_bot :
      LieAlgebra.derivedSeriesOfIdeal F (Heisenberg3Prod F) 1 (centerIdealProd F) = ⊥ := by
    rw [eq_bot_iff, LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero,
      LieSubmodule.lie_le_iff]
    intro a ha b _
    obtain ⟨hx₁, hy₁, hx₂, hy₂⟩ := ha
    rw [LieSubmodule.mem_bot]
    ext <;> simp [hx₁, hy₁, hx₂, hy₂]
  have hDh_h_bot : LieAlgebra.derivedSeries F (centerIdealProd F) 1 = ⊥ := by
    rw [eq_bot_iff, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lie_le_iff]
    intro a _ b _
    obtain ⟨hx₁, hy₁, hx₂, hy₂⟩ := a.2
    rw [LieSubmodule.mem_bot]
    ext <;> simp [hx₁, hy₁, hx₂, hy₂]
  have hfin_g : Module.finrank F (LieAlgebra.derivedSeries F (Heisenberg3Prod F) 1) = 2 := by
    change Module.finrank F (LieAlgebra.derivedSeries F (Heisenberg3Prod F) 1).toSubmodule = 2
    rw [derivedSeries_prod_eq_center F, finrank_centerIdealProd F]
  have hfin_h : Module.finrank F (LieAlgebra.derivedSeries F (centerIdealProd F) 1) = 0 := by
    change Module.finrank F (LieAlgebra.derivedSeries F (centerIdealProd F) 1).toSubmodule = 0
    rw [hDh_h_bot]
    change Module.finrank F (⊥ : Submodule F (centerIdealProd F)) = 0
    rw [finrank_bot]
  refine ⟨Heisenberg3Prod F, inferInstance, inferInstance, inferInstance, inferInstance,
    centerIdealProd F, hf_eq, ?_, ?_⟩
  · intro heq
    rw [hDh_bot] at heq
    have h0 : Module.finrank F (LieAlgebra.derivedSeries F (Heisenberg3Prod F) 1) = 0 := by
      change Module.finrank F (LieAlgebra.derivedSeries F (Heisenberg3Prod F) 1).toSubmodule = 0
      rw [heq]
      change Module.finrank F (⊥ : Submodule F (Heisenberg3Prod F)) = 0
      rw [finrank_bot]
    omega
  · rw [hfin_g, hfin_h]
    omega

/-- **Counterexample to unmodified Theorem 5.1**: Over `𝔽₂` (`ZMod 2`), for `g = 𝔟₃(𝔽₂) × 𝔟₃(𝔽₂)`
and `n = 1`, `k = 1` (`n ≤ k + 1`), covering `{x | 1 ≤ b(x)}` by `|𝔽₂| = 2` non-proper subalgebras
`⊤, ⊤` satisfies both hypotheses of Theorem 5.1 while `dim [g, g] = 2 > (1-1)(1-2)/2 + 1 = 1`. -/
theorem counterexample_theorem_five_one :
    ∃ (g : Type) (_ : LieRing g) (_ : LieAlgebra (ZMod 2) g) (_ : FiniteDimensional (ZMod 2) g)
      (_ : LieRing.IsNilpotent g) (H : ZMod 2 → LieSubalgebra (ZMod 2) g),
      (∀ x : g, (1 : ℕ∞) ≤ breadth (ZMod 2) x → ∃ i, x ∈ H i) ∧
      LieSubalgebra.lieSpan (ZMod 2) g {x : g | breadth (ZMod 2) x ≤ (1 : ℕ∞)} = ⊤ ∧
      ¬ (derivedDim (ZMod 2) g ≤ (((1 - 1) * (1 - 2) / 2 + 1 : ℕ) : ℕ∞)) := by
  let H : ZMod 2 → LieSubalgebra (ZMod 2) (Heisenberg3Prod (ZMod 2)) := fun _ => ⊤
  have hbr_le_one : ∀ u : Heisenberg3Prod (ZMod 2),
      (u.x₁ = 0 ∧ u.y₁ = 0) ∨ (u.x₂ = 0 ∧ u.y₂ = 0) →
      finBreadth (ZMod 2) u ≤ 1 := by
    intro u hu
    rw [finBreadth_eq_finrank_range]
    rcases hu with ⟨hx1, hy1⟩ | ⟨hx2, hy2⟩
    · let v0 : Heisenberg3Prod (ZMod 2) := ⟨0, 0, 0, 0, 0, 1⟩
      have hle : LinearMap.range
          (LieAlgebra.ad (ZMod 2) (Heisenberg3Prod (ZMod 2)) u :
            Heisenberg3Prod (ZMod 2) →ₗ[ZMod 2] Heisenberg3Prod (ZMod 2)) ≤
          (ZMod 2) ∙ v0 := by
        rintro _ ⟨w, rfl⟩
        rw [Submodule.mem_span_singleton]
        refine ⟨u.x₂ * w.y₂ - u.y₂ * w.x₂, ?_⟩
        ext <;> simp [v0, hx1, hy1]
      have hv : v0 ≠ 0 := by intro h0; have := congrArg Heisenberg3Prod.z₂ h0; simp [v0] at this
      exact (Submodule.finrank_mono hle).trans (le_of_eq (finrank_span_singleton hv))
    · let v0 : Heisenberg3Prod (ZMod 2) := ⟨0, 0, 1, 0, 0, 0⟩
      have hle : LinearMap.range
          (LieAlgebra.ad (ZMod 2) (Heisenberg3Prod (ZMod 2)) u :
            Heisenberg3Prod (ZMod 2) →ₗ[ZMod 2] Heisenberg3Prod (ZMod 2)) ≤
          (ZMod 2) ∙ v0 := by
        rintro _ ⟨w, rfl⟩
        rw [Submodule.mem_span_singleton]
        refine ⟨u.x₁ * w.y₁ - u.y₁ * w.x₁, ?_⟩
        ext <;> simp [v0, hx2, hy2]
      have hv : v0 ≠ 0 := by intro h0; have := congrArg Heisenberg3Prod.z₁ h0; simp [v0] at this
      exact (Submodule.finrank_mono hle).trans (le_of_eq (finrank_span_singleton hv))
  have hgen : LieSubalgebra.lieSpan (ZMod 2) (Heisenberg3Prod (ZMod 2))
      {x : Heisenberg3Prod (ZMod 2) | breadth (ZMod 2) x ≤ (1 : ℕ∞)} = ⊤ := by
    let M := LieSubalgebra.lieSpan (ZMod 2) (Heisenberg3Prod (ZMod 2))
      {x : Heisenberg3Prod (ZMod 2) | breadth (ZMod 2) x ≤ (1 : ℕ∞)}
    have hm_of : ∀ u : Heisenberg3Prod (ZMod 2),
        (u.x₁ = 0 ∧ u.y₁ = 0) ∨ (u.x₂ = 0 ∧ u.y₂ = 0) → u ∈ M := by
      intro u hu
      apply LieSubalgebra.subset_lieSpan
      rw [Set.mem_ofPred_eq, breadth_eq_finBreadth]
      exact Nat.cast_le.mpr (hbr_le_one u hu)
    let e₁ : Heisenberg3Prod (ZMod 2) := ⟨1, 0, 0, 0, 0, 0⟩
    let e₂ : Heisenberg3Prod (ZMod 2) := ⟨0, 1, 0, 0, 0, 0⟩
    let e₃ : Heisenberg3Prod (ZMod 2) := ⟨0, 0, 0, 1, 0, 0⟩
    let e₄ : Heisenberg3Prod (ZMod 2) := ⟨0, 0, 0, 0, 1, 0⟩
    have he₁ : e₁ ∈ M := hm_of e₁ (Or.inr ⟨rfl, rfl⟩)
    have he₂ : e₂ ∈ M := hm_of e₂ (Or.inr ⟨rfl, rfl⟩)
    have he₃ : e₃ ∈ M := hm_of e₃ (Or.inl ⟨rfl, rfl⟩)
    have he₄ : e₄ ∈ M := hm_of e₄ (Or.inl ⟨rfl, rfl⟩)
    have hz₁ : (⟨0, 0, 1, 0, 0, 0⟩ : Heisenberg3Prod (ZMod 2)) ∈ M := by
      have : (⟨0, 0, 1, 0, 0, 0⟩ : Heisenberg3Prod (ZMod 2)) = ⁅e₁, e₂⁆ := by
        ext <;> simp [e₁, e₂]
      rw [this]; exact M.lie_mem he₁ he₂
    have hz₂ : (⟨0, 0, 0, 0, 0, 1⟩ : Heisenberg3Prod (ZMod 2)) ∈ M := by
      have : (⟨0, 0, 0, 0, 0, 1⟩ : Heisenberg3Prod (ZMod 2)) = ⁅e₃, e₄⁆ := by
        ext <;> simp [e₃, e₄]
      rw [this]; exact M.lie_mem he₃ he₄
    refine le_top.antisymm fun u _ => ?_
    rcases u with ⟨x₁, y₁, z₁, x₂, y₂, z₂⟩
    have hdecomp : (⟨x₁, y₁, z₁, x₂, y₂, z₂⟩ : Heisenberg3Prod (ZMod 2)) =
        x₁ • e₁ + y₁ • e₂ + z₁ • (⟨0, 0, 1, 0, 0, 0⟩ : Heisenberg3Prod (ZMod 2)) +
        x₂ • e₃ + y₂ • e₄ + z₂ • (⟨0, 0, 0, 0, 0, 1⟩ : Heisenberg3Prod (ZMod 2)) := by
      ext <;> simp [e₁, e₂, e₃, e₄]
    rw [hdecomp]
    exact M.add_mem (M.add_mem (M.add_mem (M.add_mem (M.add_mem
      (M.smul_mem x₁ he₁) (M.smul_mem y₁ he₂)) (M.smul_mem z₁ hz₁))
      (M.smul_mem x₂ he₃)) (M.smul_mem y₂ he₄)) (M.smul_mem z₂ hz₂)
  have hdim_g : derivedDim (ZMod 2) (Heisenberg3Prod (ZMod 2)) = 2 := by
    rw [derivedDim_eq_finrank]
    have hfin2 : Module.finrank (ZMod 2)
        (LieAlgebra.derivedSeries (ZMod 2) (Heisenberg3Prod (ZMod 2)) 1) = 2 := by
      change Module.finrank (ZMod 2)
        (LieAlgebra.derivedSeries (ZMod 2) (Heisenberg3Prod (ZMod 2)) 1).toSubmodule = 2
      rw [derivedSeries_prod_eq_center (ZMod 2), finrank_centerIdealProd (ZMod 2)]
    rw [hfin2]; rfl
  refine ⟨Heisenberg3Prod (ZMod 2), inferInstance, inferInstance, inferInstance, inferInstance, H,
    fun x _ => ⟨0, trivial⟩, hgen, ?_⟩
  rw [hdim_g]
  decide

end Counterexamples

end Papers.arxiv_1901_09540
