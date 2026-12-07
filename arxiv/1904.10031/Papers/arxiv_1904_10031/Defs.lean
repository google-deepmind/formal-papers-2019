module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Boretsky, Jenna Zomback, "A tiling
   property for actions of amenable groups along Tempelman Følner sequences",
   arXiv:1904.10031 (v4), https://arxiv.org/abs/1904.10031. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Setoid.Basic
public import TauCeti.GroupTheory.Amenable.DiscreteFoelner

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Card.Arithmetic
import TauCeti.GroupTheory.Amenable.Sequence

/-!
# Averages, Boundaries, Tempelman Følner Sequences, and the Tiling Property

Foundational definitions, structural properties, and canonical amenability bridges for Boretsky and
Zomback, *A tiling property for actions of amenable groups along Tempelman Følner sequences*
(`arXiv:1904.10031v4`), formalized under standard Lean axioms.

## Main declarations

- **Finite-set, equivalence-relation, multiset, and orbit averages**:
  `Papers.arxiv_1904_10031.finsetAvg`, `Papers.arxiv_1904_10031.relAvg`,
  `Papers.arxiv_1904_10031.multisetAvg`, `Papers.arxiv_1904_10031.orbitMultiset`,
  `Papers.arxiv_1904_10031.orbitAvg`, together with linearity, monotonicity, measurability, and
  measure-preserving integral invariance (`integral_orbitAvg`).
- **$R$-boundaries and discrete Følner sequences**:
  `Papers.arxiv_1904_10031.setBoundary` ($\partial_R S$), right-translation equivariance,
  subadditivity over arbitrary and finite unions, symmetric-difference bridges,
  `Papers.arxiv_1904_10031.IsFolnerSeq`, `Papers.arxiv_1904_10031.IsIncreasingFolnerSeq`, and
  `Papers.arxiv_1904_10031.IsDiscreteAmenable` with exact equivalences to
  `TauCeti.HasFoelnerSets` and `TauCeti.Amenable` on countable discrete groups.
- **Tempered and Tempelman Følner sequences**:
  `Papers.arxiv_1904_10031.IsTemperedBound`, `Papers.arxiv_1904_10031.IsTemperedFolnerSeq`,
  `Papers.arxiv_1904_10031.IsTempelmanBound`, `Papers.arxiv_1904_10031.IsTempelmanFolnerSeq`,
  `Papers.arxiv_1904_10031.IsIncreasingTempelmanFolnerSeq`, and
  `Papers.arxiv_1904_10031.tempelmanConstant`, along with temperedness of Tempelman sequences and
  existence of tempered subsequences of increasing Følner sequences.
- **Multiset and free-action tiling property**:
  `Papers.arxiv_1904_10031.IsTiledUpTo`, `Papers.arxiv_1904_10031.isTiledUpTo_of_group_tiles`,
  `Papers.arxiv_1904_10031.isTiledUpTo_iff_disjoint_sets_of_free`, and
  `Papers.arxiv_1904_10031.HasTilingProperty`.

## Source correspondence

- `main.tex`, Section 1 (Definition 1, lines 206–220) and Section 2 (lines 238–251).

## Formalization notes

None in the definitions of Sections 1–2. Notice that `tempelmanConstant_pos` uses the Følner
exhaustion property $\bigcup_n F_n = \Gamma$ to guarantee $1 \in F_n$ for some $n$, ensuring that
the Tempelman constant $C$ is strictly positive.
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory Set
open scoped Pointwise symmDiff Topology

namespace Papers.arxiv_1904_10031

/-! ### 1. Finite-set, equivalence-relation, multiset, and orbit averages -/

section Averages

/-- The average $A_f[A] := |A|^{-1} \sum_{x \in A} f(x)$ of a real-valued function $f$ over a
finite subset $A \subseteq X$. -/
def finsetAvg {X : Type*} (f : X → ℝ) (A : Finset X) : ℝ :=
  (A.card : ℝ)⁻¹ * ∑ x ∈ A, f x

/-- Definitional equation for `finsetAvg`. -/
theorem finsetAvg_def {X : Type*} (f : X → ℝ) (A : Finset X) :
    finsetAvg f A = (A.card : ℝ)⁻¹ * ∑ x ∈ A, f x := rfl

/-- The average over the empty finite set is `0`. -/
@[simp, grind =]
theorem finsetAvg_empty {X : Type*} (f : X → ℝ) : finsetAvg f ∅ = 0 := by simp [finsetAvg]

/-- The average over a singleton `{x}` evaluates to `f x`. -/
@[simp, grind =]
theorem finsetAvg_singleton {X : Type*} (f : X → ℝ) (x : X) : finsetAvg f {x} = f x := by
  simp [finsetAvg]

/-- The average of a constant function over a nonempty finite set equals that constant. -/
theorem finsetAvg_const {X : Type*} {A : Finset X} (hA : A.Nonempty) (c : ℝ) :
    finsetAvg (fun _ ↦ c) A = c := by
  have hpos : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  simp [finsetAvg, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hpos]

/-- Additivity of `finsetAvg` in the function argument. -/
theorem finsetAvg_add {X : Type*} (f g : X → ℝ) (A : Finset X) :
    finsetAvg (fun x ↦ f x + g x) A = finsetAvg f A + finsetAvg g A := by
  simp [finsetAvg, Finset.sum_add_distrib, mul_add]

/-- Subtraction linearity of `finsetAvg` in the function argument. -/
theorem finsetAvg_sub {X : Type*} (f g : X → ℝ) (A : Finset X) :
    finsetAvg (fun x ↦ f x - g x) A = finsetAvg f A - finsetAvg g A := by
  simp [finsetAvg, Finset.sum_sub_distrib, mul_sub]

/-- Scalar multiplication linearity of `finsetAvg`. -/
theorem finsetAvg_const_mul {X : Type*} (c : ℝ) (f : X → ℝ) (A : Finset X) :
    finsetAvg (fun x ↦ c * f x) A = c * finsetAvg f A := by
  simp only [finsetAvg, ← Finset.mul_sum]; ring

/-- Pointwise monotonicity of `finsetAvg` over any finite set. -/
theorem finsetAvg_mono {X : Type*} {f g : X → ℝ} {A : Finset X}
    (h : ∀ x ∈ A, f x ≤ g x) : finsetAvg f A ≤ finsetAvg g A :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Lower bound for `finsetAvg` on a nonempty finite set. -/
theorem le_finsetAvg {X : Type*} {f : X → ℝ} {A : Finset X} {c : ℝ}
    (hA : A.Nonempty) (hc : ∀ x ∈ A, c ≤ f x) : c ≤ finsetAvg f A := by
  rw [← finsetAvg_const hA c]
  exact finsetAvg_mono hc

/-- Upper bound for `finsetAvg` on a nonempty finite set. -/
theorem finsetAvg_le {X : Type*} {f : X → ℝ} {A : Finset X} {c : ℝ}
    (hA : A.Nonempty) (hc : ∀ x ∈ A, f x ≤ c) : finsetAvg f A ≤ c := by
  rw [← finsetAvg_const hA c]
  exact finsetAvg_mono hc

/-- The equivalence class $[x]_E$ of $x \in X$ under a finite equivalence relation $E$ on $X$,
packaged as a `Finset X`. -/
def equivClassFinset {X : Type*} (E : Setoid X) [∀ x, Fintype {y // E x y}] (x : X) :
    Finset X :=
  (Finset.univ : Finset {y // E x y}).map ⟨Subtype.val, Subtype.coe_injective⟩

/-- Membership in `equivClassFinset E x` is equivalent to `E x y`. -/
@[simp, grind =]
theorem mem_equivClassFinset {X : Type*} (E : Setoid X) [∀ z, Fintype {y // E z y}]
    {x y : X} : y ∈ equivClassFinset E x ↔ E x y := by
  simp [equivClassFinset]

/-- Every equivalence class of `E` is nonempty since `x ∈ [x]_E`. -/
theorem equivClassFinset_nonempty {X : Type*} (E : Setoid X) [∀ z, Fintype {y // E z y}]
    (x : X) : (equivClassFinset E x).Nonempty :=
  ⟨x, (mem_equivClassFinset E).mpr (E.refl x)⟩

/-- If `E x y`, then `[x]_E = [y]_E` as finite sets. -/
theorem equivClassFinset_eq_of_rel {X : Type*} (E : Setoid X) [∀ z, Fintype {w // E z w}]
    {x y : X} (hxy : E x y) : equivClassFinset E x = equivClassFinset E y := by
  ext z
  simp only [mem_equivClassFinset]
  exact ⟨fun hxz ↦ E.trans (E.symm hxy) hxz, fun hyz ↦ E.trans hxy hyz⟩

/-- For a finite equivalence relation $E$ on $X$, the average $A_f[E](x) := A_f[[x]_E]$ of $f$ over
the $E$-equivalence class of $x$. -/
def relAvg {X : Type*} (f : X → ℝ) (E : Setoid X) [∀ x, Fintype {y // E x y}] (x : X) : ℝ :=
  finsetAvg f ((Finset.univ : Finset {y // E x y}).map ⟨Subtype.val, Subtype.coe_injective⟩)

/-- Definitional equation for `relAvg`. -/
theorem relAvg_def {X : Type*} (f : X → ℝ) (E : Setoid X) [∀ x, Fintype {y // E x y}]
    (x : X) :
    relAvg f E x =
      finsetAvg f ((Finset.univ : Finset {y // E x y}).map
        ⟨Subtype.val, Subtype.coe_injective⟩) := rfl

/-- `relAvg` is `finsetAvg` over `equivClassFinset E x`. -/
theorem relAvg_eq_finsetAvg {X : Type*} (f : X → ℝ) (E : Setoid X)
    [∀ x, Fintype {y // E x y}] (x : X) :
    relAvg f E x = finsetAvg f (equivClassFinset E x) := rfl

/-- Explicit subtype-sum evaluation formula for `relAvg`. -/
theorem relAvg_apply {X : Type*} (f : X → ℝ) (E : Setoid X) [∀ x, Fintype {y // E x y}]
    (x : X) :
    relAvg f E x = (Fintype.card {y // E x y} : ℝ)⁻¹ * ∑ y : {y // E x y}, f y.1 := by
  simp [relAvg, finsetAvg]

/-- `relAvg f E` is constant on `E`-equivalence classes. -/
theorem relAvg_eq_of_rel {X : Type*} (f : X → ℝ) (E : Setoid X) [∀ z, Fintype {w // E z w}]
    {x y : X} (hxy : E x y) : relAvg f E x = relAvg f E y := by
  rw [relAvg_eq_finsetAvg, relAvg_eq_finsetAvg, equivClassFinset_eq_of_rel E hxy]

/-- `relAvg` of a constant function equals that constant everywhere. -/
@[simp]
theorem relAvg_const {X : Type*} (c : ℝ) (E : Setoid X) [∀ z, Fintype {w // E z w}]
    (x : X) : relAvg (fun _ ↦ c) E x = c :=
  finsetAvg_const (equivClassFinset_nonempty E x) c

/-- The average of $f : X \to \mathbb{R}$ over a finite multiset $M$ in $X$. -/
def multisetAvg {X : Type*} (f : X → ℝ) (M : Multiset X) : ℝ :=
  (M.card : ℝ)⁻¹ * (M.map f).sum

/-- Definitional equation for `multisetAvg`. -/
theorem multisetAvg_def {X : Type*} (f : X → ℝ) (M : Multiset X) :
    multisetAvg f M = (M.card : ℝ)⁻¹ * (M.map f).sum := rfl

/-- The multiset average over `0` is `0`. -/
@[simp, grind =]
theorem multisetAvg_zero {X : Type*} (f : X → ℝ) : multisetAvg f 0 = 0 := by simp [multisetAvg]

/-- On the underlying multiset of a `Finset`, `multisetAvg` agrees with `finsetAvg`. -/
@[simp, grind =]
theorem multisetAvg_val {X : Type*} (f : X → ℝ) (A : Finset X) :
    multisetAvg f A.val = finsetAvg f A := rfl

/-- The orbit multiset $S \cdot x$ of a point $x \in X$ along a finite subset $S \subseteq \Gamma$,
retaining multiplicity when the action is not free. -/
def orbitMultiset {Γ X : Type*} [SMul Γ X] (S : Finset Γ) (x : X) : Multiset X :=
  S.val.map (· • x)

/-- Definitional equation for `orbitMultiset`. -/
theorem orbitMultiset_def {Γ X : Type*} [SMul Γ X] (S : Finset Γ) (x : X) :
    orbitMultiset S x = S.val.map (· • x) := rfl

/-- The cardinality of the orbit multiset `orbitMultiset S x` equals `S.card`. -/
@[simp, grind =]
theorem card_orbitMultiset {Γ X : Type*} [SMul Γ X] (S : Finset Γ) (x : X) :
    (orbitMultiset S x).card = S.card := by simp [orbitMultiset]

/-- The orbit multiset over `∅` is `0`. -/
@[simp, grind =]
theorem orbitMultiset_empty {Γ X : Type*} [SMul Γ X] (x : X) :
    orbitMultiset (∅ : Finset Γ) x = 0 := rfl

/-- Membership in `orbitMultiset S x`. -/
@[simp, grind =]
theorem mem_orbitMultiset {Γ X : Type*} [SMul Γ X] {S : Finset Γ} {x y : X} :
    y ∈ orbitMultiset S x ↔ ∃ γ ∈ S, γ • x = y := by simp [orbitMultiset]

/-- The pointwise orbit average $A_f[S \cdot x] := |S|^{-1} \sum_{\gamma \in S} f(\gamma \cdot x)$
of $f : X \to \mathbb{R}$ along $S \subseteq \Gamma$. -/
def orbitAvg {Γ X : Type*} [SMul Γ X] (f : X → ℝ) (S : Finset Γ) (x : X) : ℝ :=
  (S.card : ℝ)⁻¹ * ∑ γ ∈ S, f (γ • x)

/-- Definitional equation for `orbitAvg`. -/
theorem orbitAvg_def {Γ X : Type*} [SMul Γ X] (f : X → ℝ) (S : Finset Γ) (x : X) :
    orbitAvg f S x = (S.card : ℝ)⁻¹ * ∑ γ ∈ S, f (γ • x) := rfl

/-- The orbit average along the empty finite set is `0`. -/
@[simp, grind =]
theorem orbitAvg_empty {Γ X : Type*} [SMul Γ X] (f : X → ℝ) (x : X) :
    orbitAvg f (∅ : Finset Γ) x = 0 := by simp [orbitAvg]

/-- The orbit average along a singleton `{γ}` evaluates to `f (γ • x)`. -/
@[simp, grind =]
theorem orbitAvg_singleton {Γ X : Type*} [SMul Γ X] (f : X → ℝ) (γ : Γ) (x : X) :
    orbitAvg f {γ} x = f (γ • x) := by simp [orbitAvg]

/-- `orbitAvg f S x` equals the multiset average of `f` over `orbitMultiset S x`. -/
theorem orbitAvg_eq_multisetAvg {Γ X : Type*} [SMul Γ X] (f : X → ℝ) (S : Finset Γ) (x : X) :
    orbitAvg f S x = multisetAvg f (orbitMultiset S x) := by
  simp [orbitAvg, multisetAvg, orbitMultiset]

/-- When `(· • x)` is injective on `S`, `orbitAvg f S x` agrees with the finite-set average over the
image `S.image (· • x)`. -/
theorem orbitAvg_eq_finsetAvg_image {Γ X : Type*} [SMul Γ X] [DecidableEq X]
    (f : X → ℝ) {S : Finset Γ} {x : X} (hinj : Set.InjOn (· • x) (S : Set Γ)) :
    orbitAvg f S x = finsetAvg f (S.image (· • x)) := by
  rw [orbitAvg_def, finsetAvg_def, Finset.card_image_of_injOn hinj,
    Finset.sum_image (fun a ha b hb h ↦ hinj ha hb h)]

/-- Under a right-cancellative (free) group action (`IsCancelSMul Γ X`), `orbitAvg f S x` equals the
finite-set average over `S.image (· • x)`. -/
theorem orbitAvg_eq_finsetAvg_image_of_isCancelSMul {Γ X : Type*} [SMul Γ X] [IsCancelSMul Γ X]
    [DecidableEq X] (f : X → ℝ) (S : Finset Γ) (x : X) :
    orbitAvg f S x = finsetAvg f (S.image (· • x)) :=
  orbitAvg_eq_finsetAvg_image f fun _ _ _ _ h ↦ IsCancelSMul.right_cancel _ _ x h

/-- Under an explicit free group action hypothesis, `orbitAvg f S x` equals `finsetAvg` over
`S.image (· • x)`. -/
theorem orbitAvg_eq_finsetAvg_image_of_free {Γ X : Type*} [Group Γ] [MulAction Γ X]
    [DecidableEq X] (hfree : ∀ (g : Γ) (y : X), g • y = y → g = 1)
    (f : X → ℝ) (S : Finset Γ) (x : X) :
    orbitAvg f S x = finsetAvg f (S.image (· • x)) := by
  have : IsCancelSMul Γ X := isCancelSMul_iff_eq_one_of_smul_eq.mpr hfree
  exact orbitAvg_eq_finsetAvg_image_of_isCancelSMul f S x

/-- `orbitAvg` of a constant function along a nonempty `S` equals that constant. -/
theorem orbitAvg_const {Γ X : Type*} [SMul Γ X] {S : Finset Γ} (hS : S.Nonempty)
    (c : ℝ) (x : X) : orbitAvg (fun _ ↦ c) S x = c := by
  have hpos : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  simp [orbitAvg, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hpos]

/-- Additivity of `orbitAvg` in the function argument. -/
theorem orbitAvg_add {Γ X : Type*} [SMul Γ X] (f g : X → ℝ) (S : Finset Γ) (x : X) :
    orbitAvg (fun y ↦ f y + g y) S x = orbitAvg f S x + orbitAvg g S x := by
  simp [orbitAvg, Finset.sum_add_distrib, mul_add]

/-- Subtraction linearity of `orbitAvg` in the function argument. -/
theorem orbitAvg_sub {Γ X : Type*} [SMul Γ X] (f g : X → ℝ) (S : Finset Γ) (x : X) :
    orbitAvg (fun y ↦ f y - g y) S x = orbitAvg f S x - orbitAvg g S x := by
  simp [orbitAvg, Finset.sum_sub_distrib, mul_sub]

/-- Scalar multiplication linearity of `orbitAvg`. -/
theorem orbitAvg_const_mul {Γ X : Type*} [SMul Γ X] (c : ℝ) (f : X → ℝ) (S : Finset Γ)
    (x : X) : orbitAvg (fun y ↦ c * f y) S x = c * orbitAvg f S x := by
  simp only [orbitAvg, ← Finset.mul_sum]
  ring

/-- Pointwise monotonicity of `orbitAvg` along `S`. -/
theorem orbitAvg_mono {Γ X : Type*} [SMul Γ X] {f g : X → ℝ} {S : Finset Γ} {x : X}
    (h : ∀ γ ∈ S, f (γ • x) ≤ g (γ • x)) : orbitAvg f S x ≤ orbitAvg g S x :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Nonnegativity of `orbitAvg` for a nonnegative function. -/
theorem orbitAvg_nonneg {Γ X : Type*} [SMul Γ X] {f : X → ℝ} (hf : ∀ y, 0 ≤ f y)
    (S : Finset Γ) (x : X) : 0 ≤ orbitAvg f S x :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun γ _ ↦ hf (γ • x))

/-- Pointwise lower bound for `orbitAvg` along a nonempty finite set `S`. -/
theorem le_orbitAvg {Γ X : Type*} [SMul Γ X] {f : X → ℝ} {S : Finset Γ} {x : X} {c : ℝ}
    (hS : S.Nonempty) (hc : ∀ γ ∈ S, c ≤ f (γ • x)) : c ≤ orbitAvg f S x := by
  rw [← orbitAvg_const hS c x]
  exact orbitAvg_mono hc

/-- Pointwise upper bound for `orbitAvg` along a nonempty finite set `S`. -/
theorem orbitAvg_le {Γ X : Type*} [SMul Γ X] {f : X → ℝ} {S : Finset Γ} {x : X} {c : ℝ}
    (hS : S.Nonempty) (hc : ∀ γ ∈ S, f (γ • x) ≤ c) : orbitAvg f S x ≤ c := by
  rw [← orbitAvg_const hS c x]
  exact orbitAvg_mono hc

/-- Measurability of `orbitAvg f S` when `f` is measurable and `(γ • ·)` is measurable. -/
theorem measurable_orbitAvg {Γ X : Type*} [MeasurableSpace X] [SMul Γ X]
    [MeasurableConstSMul Γ X] {f : X → ℝ} (hf : Measurable f) (S : Finset Γ) :
    Measurable (orbitAvg f S) :=
  measurable_const.mul (Finset.measurable_sum S fun γ _ ↦ hf.comp (measurable_const_smul γ))

/-- Strong measurability of `orbitAvg f S` under a measure-preserving action. -/
theorem aestronglyMeasurable_orbitAvg {Γ X : Type*} [MeasurableSpace X] [SMul Γ X]
    [MeasurableConstSMul Γ X] {μ : Measure X} [SMulInvariantMeasure Γ X μ]
    {f : X → ℝ} (hf : AEStronglyMeasurable f μ) (S : Finset Γ) :
    AEStronglyMeasurable (orbitAvg f S) μ := by
  change AEStronglyMeasurable (fun x ↦ (S.card : ℝ)⁻¹ * ∑ γ ∈ S, f (γ • x)) μ
  exact (Finset.aestronglyMeasurable_fun_sum S fun γ _ ↦
    hf.comp_measurePreserving (measurePreserving_smul γ μ)).const_mul (S.card : ℝ)⁻¹

/-- Integrability of `orbitAvg f S` for an integrable function `f` under an invariant measure. -/
theorem integrable_orbitAvg {Γ X : Type*} [MeasurableSpace X] [SMul Γ X]
    [MeasurableConstSMul Γ X] {μ : Measure X} [SMulInvariantMeasure Γ X μ]
    {f : X → ℝ} (hf : Integrable f μ) (S : Finset Γ) :
    Integrable (orbitAvg f S) μ := by
  change Integrable (fun x ↦ (S.card : ℝ)⁻¹ * ∑ γ ∈ S, f (γ • x)) μ
  exact (integrable_finsetSum S fun γ _ ↦
    (measurePreserving_smul γ μ).integrable_comp_of_integrable hf).const_mul (S.card : ℝ)⁻¹

/-- Spatial invariance of orbit averages: for a measure-preserving action of `Γ` on `(X, μ)`, a
nonempty finite set `S : Finset Γ`, and an integrable function `f : X → ℝ`,
$\int_X A_f[S \cdot x]\,d\mu(x) = \int_X f(x)\,d\mu(x)$. -/
theorem integral_orbitAvg {Γ X : Type*} [MeasurableSpace X] [SMul Γ X]
    [MeasurableConstSMul Γ X] {μ : Measure X} [SMulInvariantMeasure Γ X μ]
    {S : Finset Γ} (hS : S.Nonempty) {f : X → ℝ} (hf : Integrable f μ) :
    ∫ x, orbitAvg f S x ∂μ = ∫ x, f x ∂μ := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  have hint : ∀ γ ∈ S, Integrable (fun x ↦ f (γ • x)) μ := fun γ _ ↦
    (measurePreserving_smul γ μ).integrable_comp_of_integrable hf
  calc
    ∫ x, orbitAvg f S x ∂μ
        = (S.card : ℝ)⁻¹ * ∫ x, ∑ γ ∈ S, f (γ • x) ∂μ := integral_const_mul _ _
    _ = (S.card : ℝ)⁻¹ * ∑ γ ∈ S, ∫ x, f (γ • x) ∂μ := by rw [integral_finsetSum S hint]
    _ = (S.card : ℝ)⁻¹ * ∑ _γ ∈ S, ∫ x, f x ∂μ := by
      congr 1
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      have hmp := measurePreserving_smul γ μ
      have hmeas : AEStronglyMeasurable f (Measure.map (γ • ·) μ) := by
        rw [hmp.map_eq]
        exact hf.aestronglyMeasurable
      rw [← integral_map hmp.measurable.aemeasurable hmeas, hmp.map_eq]
    _ = ∫ x, f x ∂μ := by
      rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hcard]

end Averages

/-! ### 2. $R$-boundaries, Følner sequences, and discrete amenability -/

section BoundariesAndFolner

/-- The $R$-boundary $\partial_R S := \{s \in \Gamma \mid Rs \cap S \ne \emptyset \text{ and }
Rs \cap S^c \ne \emptyset\}$ of a subset $S \subseteq \Gamma$ with respect to a finite set
$R \subseteq \Gamma$. -/
def setBoundary {Γ : Type*} [Group Γ] (R : Finset Γ) (S : Set Γ) : Set Γ :=
  {s : Γ | (((R : Set Γ) * {s}) ∩ S).Nonempty ∧ (((R : Set Γ) * {s}) ∩ Sᶜ).Nonempty}

/-- Definitional equation for `setBoundary`. -/
theorem setBoundary_def {Γ : Type*} [Group Γ] (R : Finset Γ) (S : Set Γ) :
    setBoundary R S =
      {s : Γ | (((R : Set Γ) * {s}) ∩ S).Nonempty ∧ (((R : Set Γ) * {s}) ∩ Sᶜ).Nonempty} := rfl

/-- Membership characterization for `setBoundary R S`. -/
@[simp, grind =]
theorem mem_setBoundary {Γ : Type*} [Group Γ] {R : Finset Γ} {S : Set Γ} {s : Γ} :
    s ∈ setBoundary R S ↔ (∃ r ∈ R, r * s ∈ S) ∧ (∃ r ∈ R, r * s ∉ S) := by
  constructor
  · rintro ⟨⟨_, ⟨r₁, hr₁, _, h₁eq, rfl⟩, hS₁⟩, ⟨_, ⟨r₂, hr₂, _, h₂eq, rfl⟩, hS₂⟩⟩
    rw [Set.mem_singleton_iff] at h₁eq h₂eq
    subst h₁eq h₂eq
    exact ⟨⟨r₁, hr₁, hS₁⟩, ⟨r₂, hr₂, hS₂⟩⟩
  · rintro ⟨⟨r₁, hr₁, hS₁⟩, ⟨r₂, hr₂, hS₂⟩⟩
    exact ⟨⟨r₁ * s, Set.mem_mul.mpr ⟨r₁, hr₁, s, rfl, rfl⟩, hS₁⟩,
      ⟨r₂ * s, Set.mem_mul.mpr ⟨r₂, hr₂, s, rfl, rfl⟩, hS₂⟩⟩

/-- The boundary with respect to the empty finite set is empty: $\partial_\emptyset S = \emptyset$.
-/
@[simp, grind =]
theorem setBoundary_empty_left {Γ : Type*} [Group Γ] (S : Set Γ) :
    setBoundary (∅ : Finset Γ) S = ∅ := by
  ext s; simp

/-- The $R$-boundary of $\Gamma$ is empty: $\partial_R \mathrm{univ} = \emptyset$. -/
@[simp, grind =]
theorem setBoundary_univ_right {Γ : Type*} [Group Γ] (R : Finset Γ) :
    setBoundary R (Set.univ : Set Γ) = ∅ := by
  ext s; simp

/-- The $R$-boundary of $\emptyset$ is empty: $\partial_R \emptyset = \emptyset$. -/
@[simp, grind =]
theorem setBoundary_empty_right {Γ : Type*} [Group Γ] (R : Finset Γ) :
    setBoundary R (∅ : Set Γ) = ∅ := by
  ext s; simp

/-- Symmetry under complementation: $\partial_R (S^c) = \partial_R S$. -/
@[simp, grind =]
theorem setBoundary_compl {Γ : Type*} [Group Γ] (R : Finset Γ) (S : Set Γ) :
    setBoundary R Sᶜ = setBoundary R S := by
  ext s; simp [and_comm]

/-- Containment $\partial_R S \subseteq R^{-1} \cdot S$. -/
theorem setBoundary_subset_inv_mul {Γ : Type*} [Group Γ] (R : Finset Γ) (S : Set Γ) :
    setBoundary R S ⊆ (R : Set Γ)⁻¹ * S := by
  intro s hs
  obtain ⟨⟨r, hr, hrs⟩, -⟩ := mem_setBoundary.mp hs
  exact Set.mem_mul.mpr
    ⟨r⁻¹, Set.mem_inv.mpr (by simpa using hr), r * s, hrs, inv_mul_cancel_left r s⟩

/-- For finite $R$ and $S$, the $R$-boundary $\partial_R S$ is finite. -/
theorem finite_setBoundary {Γ : Type*} [Group Γ] (R S : Finset Γ) :
    (setBoundary R (S : Set Γ)).Finite :=
  ((R.finite_toSet.inv.mul S.finite_toSet)).subset (setBoundary_subset_inv_mul R (S : Set Γ))

/-- Monotonicity of $\partial_R S$ in the test set $R$. -/
theorem setBoundary_mono_left {Γ : Type*} [Group Γ] {R₁ R₂ : Finset Γ}
    (hR : R₁ ⊆ R₂) (S : Set Γ) : setBoundary R₁ S ⊆ setBoundary R₂ S := by
  intro s hs
  obtain ⟨⟨r₁, hr₁, h₁⟩, ⟨r₂, hr₂, h₂⟩⟩ := mem_setBoundary.mp hs
  exact mem_setBoundary.mpr ⟨⟨r₁, hR hr₁, h₁⟩, ⟨r₂, hR hr₂, h₂⟩⟩

/-- Right-translation equivariance: $\partial_R (S \cdot \{g\}) = (\partial_R S) \cdot \{g\}$. -/
theorem setBoundary_mul_singleton {Γ : Type*} [Group Γ] (R : Finset Γ) (S : Set Γ) (g : Γ) :
    setBoundary R (S * {g}) = setBoundary R S * {g} := by
  have hmem : ∀ {A : Set Γ} {x : Γ}, x ∈ A * ({g} : Set Γ) ↔ x * g⁻¹ ∈ A := by
    intro A x
    constructor
    · rintro ⟨a, ha, y, hy, rfl⟩
      rw [Set.mem_singleton_iff] at hy
      subst hy
      simpa using ha
    · intro hx
      exact ⟨x * g⁻¹, hx, g, rfl, inv_mul_cancel_right x g⟩
  ext s
  rw [hmem, mem_setBoundary, mem_setBoundary]
  simp only [hmem, mul_assoc]

/-- Right-translation invariance of boundary cardinality:
$|\partial_R (S \cdot \{g\})| = |\partial_R S|$. -/
theorem ncard_setBoundary_mul_singleton {Γ : Type*} [Group Γ] (R : Finset Γ) (S : Set Γ)
    (g : Γ) : (setBoundary R (S * {g})).ncard = (setBoundary R S).ncard := by
  rw [setBoundary_mul_singleton]
  have himg : setBoundary R S * ({g} : Set Γ) = (· * g) '' setBoundary R S := by
    ext x
    constructor
    · rintro ⟨a, ha, y, hy, rfl⟩
      rw [Set.mem_singleton_iff] at hy
      exact ⟨a, ha, hy ▸ rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha, g, rfl, rfl⟩
  rw [himg, Set.ncard_image_of_injective _ (mul_left_injective g)]

/-- Union boundary containment: $\partial_R \bigl(\bigcup_i A_i\bigr) \subseteq
\bigcup_i \partial_R A_i$. -/
theorem setBoundary_iUnion_subset {Γ ι : Type*} [Group Γ] (R : Finset Γ) (A : ι → Set Γ) :
    setBoundary R (⋃ i, A i) ⊆ ⋃ i, setBoundary R (A i) := by
  intro s hs
  obtain ⟨⟨r₁, hr₁, h₁⟩, ⟨r₂, hr₂, h₂⟩⟩ := mem_setBoundary.mp hs
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h₁
  refine Set.mem_iUnion.mpr ⟨i, mem_setBoundary.mpr ⟨⟨r₁, hr₁, hi⟩, ⟨r₂, hr₂, ?_⟩⟩⟩
  exact fun h₂i ↦ h₂ (Set.mem_iUnion.mpr ⟨i, h₂i⟩)

/-- Bounded-union boundary containment over a finite index set $I$:
$\partial_R \bigl(\bigcup_{i \in I} A_i\bigr) \subseteq \bigcup_{i \in I} \partial_R A_i$. -/
theorem setBoundary_biUnion_subset {Γ ι : Type*} [Group Γ] (R : Finset Γ) (I : Finset ι)
    (A : ι → Set Γ) :
    setBoundary R (⋃ i ∈ I, A i) ⊆ ⋃ i ∈ I, setBoundary R (A i) := by
  intro s hs
  obtain ⟨⟨r₁, hr₁, h₁⟩, ⟨r₂, hr₂, h₂⟩⟩ := mem_setBoundary.mp hs
  obtain ⟨i, hiI, hi⟩ := Set.mem_iUnion₂.mp h₁
  refine Set.mem_iUnion₂.mpr ⟨i, hiI, mem_setBoundary.mpr ⟨⟨r₁, hr₁, hi⟩, ⟨r₂, hr₂, ?_⟩⟩⟩
  exact fun h₂i ↦ h₂ (Set.mem_iUnion₂.mpr ⟨i, hiI, h₂i⟩)

/-- Subadditivity of `ncard` of the $R$-boundary over a finite union of sets with finite
boundaries: $|\partial_R(\bigcup_{i \in I} A_i)| \le \sum_{i \in I} |\partial_R A_i|$. -/
theorem ncard_setBoundary_biUnion_le {Γ ι : Type*} [Group Γ] (R : Finset Γ) (I : Finset ι)
    (A : ι → Set Γ) (hfin : ∀ i ∈ I, (setBoundary R (A i)).Finite) :
    (setBoundary R (⋃ i ∈ I, A i)).ncard ≤ ∑ i ∈ I, (setBoundary R (A i)).ncard :=
  (Set.ncard_le_ncard (setBoundary_biUnion_subset R I A) (I.finite_toSet.biUnion hfin)).trans
    (I.set_ncard_biUnion_le fun i ↦ setBoundary R (A i))

/-- Left-translate symmetric difference containment in `setBoundary`: for any $g \in \Gamma$ and
$S \subseteq \Gamma$, $((g^{-1} \cdot S) \triangle S) \subseteq \partial_{\{1, g\}} S$. -/
theorem inv_smul_symmDiff_subset_setBoundary {Γ : Type*} [Group Γ] [DecidableEq Γ]
    (g : Γ) (S : Set Γ) :
    (g⁻¹ • S) ∆ S ⊆ setBoundary ({1, g} : Finset Γ) S := by
  rintro s (⟨hgs, hs⟩ | ⟨hs, hgs⟩)
  · rw [Set.mem_inv_smul_set_iff] at hgs
    exact mem_setBoundary.mpr ⟨⟨g, by simp, hgs⟩, ⟨1, by simp, by simpa using hs⟩⟩
  · rw [Set.mem_inv_smul_set_iff] at hgs
    exact mem_setBoundary.mpr ⟨⟨1, by simp, by simpa using hs⟩, ⟨g, by simp, hgs⟩⟩

/-- Cardinality bound `((g • F) ∆ F).card ≤ (setBoundary {1, g⁻¹} F).ncard`. -/
theorem card_smul_symmDiff_le_ncard_setBoundary {Γ : Type*} [Group Γ] [DecidableEq Γ]
    (g : Γ) (F : Finset Γ) :
    ((g • F) ∆ F).card ≤ (setBoundary ({1, g⁻¹} : Finset Γ) (F : Set Γ)).ncard := by
  rw [← Set.ncard_coe_finset, Finset.coe_symmDiff, Finset.coe_smul_finset]
  refine Set.ncard_le_ncard ?_ (finite_setBoundary _ F)
  simpa using inv_smul_symmDiff_subset_setBoundary g⁻¹ (F : Set Γ)

/-- Reverse symmetric-difference containment: for every finite $R \subseteq \Gamma$ and
$S \subseteq \Gamma$, $\partial_R S \subseteq \bigcup_{r \in R} \bigcup_{q \in R}
r^{-1} \cdot (((r q^{-1}) \cdot S) \triangle S)$. -/
theorem setBoundary_subset_biUnion_smul_symmDiff {Γ : Type*} [Group Γ]
    (R : Finset Γ) (S : Set Γ) :
    setBoundary R S ⊆ ⋃ r ∈ R, ⋃ q ∈ R, r⁻¹ • (((r * q⁻¹) • S) ∆ S) := by
  intro s hs
  obtain ⟨⟨r, hr, hrs⟩, ⟨q, hq, hqs⟩⟩ := mem_setBoundary.mp hs
  refine Set.mem_iUnion₂.mpr ⟨r, hr, Set.mem_iUnion₂.mpr ⟨q, hq, ?_⟩⟩
  rw [Set.mem_inv_smul_set_iff]
  refine Or.inr ⟨hrs, fun hmem ↦ hqs ?_⟩
  rcases hmem with ⟨x, hxS, hxeq⟩
  have hqx : x = q * s := by
    have h1 : (r * q⁻¹) * x = r * s := hxeq
    calc
      x = (r * q⁻¹)⁻¹ * (r * s) := eq_inv_mul_of_mul_eq h1
      _ = q * s := by group
  exact hqx ▸ hxS

/-- Reverse cardinality bound: $|\partial_R F| \le \sum_{r \in R} \sum_{q \in R}
|((r q^{-1}) \cdot F) \triangle F|$. -/
theorem ncard_setBoundary_le_sum_card_smul_symmDiff {Γ : Type*} [Group Γ] [DecidableEq Γ]
    (R F : Finset Γ) :
    (setBoundary R (F : Set Γ)).ncard ≤
      ∑ r ∈ R, ∑ q ∈ R, (((r * q⁻¹) • F) ∆ F).card := by
  let B : Γ → Γ → Finset Γ := fun r q ↦ r⁻¹ • (((r * q⁻¹) • F) ∆ F)
  have hsub : setBoundary R (F : Set Γ) ⊆ ⋃ r ∈ R, ⋃ q ∈ R, (B r q : Set Γ) := by
    refine (setBoundary_subset_biUnion_smul_symmDiff R (F : Set Γ)).trans fun x hx ↦ ?_
    obtain ⟨r, hr, y⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨q, hq, hxy⟩ := Set.mem_iUnion₂.mp y
    refine Set.mem_iUnion₂.mpr ⟨r, hr, Set.mem_iUnion₂.mpr ⟨q, hq, ?_⟩⟩
    simpa [B, Finset.coe_smul_finset, Finset.coe_symmDiff] using hxy
  have hfin : (⋃ r ∈ R, ⋃ q ∈ R, (B r q : Set Γ)).Finite :=
    R.finite_toSet.biUnion fun r _ ↦ R.finite_toSet.biUnion fun q _ ↦ (B r q).finite_toSet
  calc
    (setBoundary R (F : Set Γ)).ncard
        ≤ (⋃ r ∈ R, ⋃ q ∈ R, (B r q : Set Γ)).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ ∑ r ∈ R, (⋃ q ∈ R, (B r q : Set Γ)).ncard := R.set_ncard_biUnion_le _
    _ ≤ ∑ r ∈ R, ∑ q ∈ R, ((B r q : Set Γ)).ncard :=
      Finset.sum_le_sum fun _ _ ↦ R.set_ncard_biUnion_le _
    _ = ∑ r ∈ R, ∑ q ∈ R, (((r * q⁻¹) • F) ∆ F).card :=
      Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        rw [Set.ncard_coe_finset, Finset.card_smul_finset]

/-- A sequence $(F_n)_{n \in \mathbb{N}}$ of nonempty finite subsets of $\Gamma$ is a
**Følner sequence** if $\Gamma = \bigcup_{n \in \mathbb{N}} F_n$ and
$\lim_{n \to \infty} |\partial_R F_n| / |F_n| = 0$ for every finite subset
$R \subseteq \Gamma$. -/
def IsFolnerSeq {Γ : Type*} [Group Γ] (F : ℕ → Finset Γ) : Prop :=
  (∀ n, (F n).Nonempty) ∧
    (⋃ n, (F n : Set Γ)) = Set.univ ∧
    ∀ R : Finset Γ,
      Tendsto (fun n ↦ ((setBoundary R (F n : Set Γ)).ncard : ℝ) / ((F n).card : ℝ))
        atTop (𝓝 0)

/-- Definitional characterization of `IsFolnerSeq`. -/
theorem isFolnerSeq_def {Γ : Type*} [Group Γ] (F : ℕ → Finset Γ) :
    IsFolnerSeq F ↔
      (∀ n, (F n).Nonempty) ∧
        (⋃ n, (F n : Set Γ)) = Set.univ ∧
        ∀ R : Finset Γ,
          Tendsto (fun n ↦ ((setBoundary R (F n : Set Γ)).ncard : ℝ) / ((F n).card : ℝ))
            atTop (𝓝 0) := Iff.rfl

/-- Logical characterization of `IsFolnerSeq`. -/
@[simp, grind =]
theorem isFolnerSeq_iff {Γ : Type*} [Group Γ] (F : ℕ → Finset Γ) :
    IsFolnerSeq F ↔
      (∀ n, (F n).Nonempty) ∧
        (⋃ n, (F n : Set Γ)) = Set.univ ∧
        ∀ R : Finset Γ,
          Tendsto (fun n ↦ ((setBoundary R (F n : Set Γ)).ncard : ℝ) / ((F n).card : ℝ))
            atTop (𝓝 0) := Iff.rfl

/-- Nonemptiness projection of `IsFolnerSeq`. -/
theorem IsFolnerSeq.nonempty {Γ : Type*} [Group Γ] {F : ℕ → Finset Γ}
    (hF : IsFolnerSeq F) (n : ℕ) : (F n).Nonempty := hF.1 n

/-- Exhaustion projection of `IsFolnerSeq`. -/
theorem IsFolnerSeq.iUnion_eq_univ {Γ : Type*} [Group Γ] {F : ℕ → Finset Γ}
    (hF : IsFolnerSeq F) : (⋃ n, (F n : Set Γ)) = Set.univ := hF.2.1

/-- Relative boundary limit projection of `IsFolnerSeq`. -/
theorem IsFolnerSeq.tendsto_ncard_setBoundary_div {Γ : Type*} [Group Γ] {F : ℕ → Finset Γ}
    (hF : IsFolnerSeq F) (R : Finset Γ) :
    Tendsto (fun n ↦ ((setBoundary R (F n : Set Γ)).ncard : ℝ) / ((F n).card : ℝ))
      atTop (𝓝 0) := hF.2.2 R

/-- Every element of $\Gamma$ belongs to at least one term $F_n$ of a Følner sequence. -/
theorem IsFolnerSeq.exists_mem {Γ : Type*} [Group Γ] {F : ℕ → Finset Γ}
    (hF : IsFolnerSeq F) (g : Γ) : ∃ n, g ∈ F n := by
  have hg : g ∈ ⋃ n, (F n : Set Γ) := hF.iUnion_eq_univ.symm ▸ Set.mem_univ g
  simpa using Set.mem_iUnion.mp hg

/-- Pointwise left-translate symmetric differences vanish along any `IsFolnerSeq`. -/
theorem IsFolnerSeq.tendsto_card_smul_symmDiff_div {Γ : Type*} [Group Γ] [DecidableEq Γ]
    {F : ℕ → Finset Γ} (hF : IsFolnerSeq F) (g : Γ) :
    Tendsto (fun n ↦ (((g • F n) ∆ F n).card : ℝ) / ((F n).card : ℝ)) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ by positivity)
    (fun n ↦ div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (card_smul_symmDiff_le_ncard_setBoundary g (F n))) (Nat.cast_nonneg _))
    (hF.tendsto_ncard_setBoundary_div ({1, g⁻¹} : Finset Γ))

private theorem tendsto_finset_sum_zero {α : Type*} (A : Finset α) (f : α → ℕ → ℝ)
    (hf : ∀ a ∈ A, Tendsto (f a) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ a ∈ A, f a n) atTop (𝓝 0) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a B ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a B)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private theorem isFolnerSeq_of_tendsto_smul_symmDiff {Γ : Type*} [Group Γ] [DecidableEq Γ]
    {F : ℕ → Finset Γ} (hne : ∀ n, (F n).Nonempty) (hU : (⋃ n, (F n : Set Γ)) = Set.univ)
    (hlim : ∀ g : Γ,
      Tendsto (fun n ↦ (((g • F n) ∆ F n).card : ℝ) / ((F n).card : ℝ)) atTop (𝓝 0)) :
    IsFolnerSeq F := by
  refine ⟨hne, hU, fun R ↦ squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_)
    (tendsto_finset_sum_zero R _ fun r _ ↦ tendsto_finset_sum_zero R _ fun q _ ↦ hlim (r * q⁻¹))⟩
  calc
    ((setBoundary R (F n : Set Γ)).ncard : ℝ) / ((F n).card : ℝ)
        ≤ ((∑ r ∈ R, ∑ q ∈ R, (((r * q⁻¹) • F n) ∆ F n).card : ℕ) : ℝ) / ((F n).card : ℝ) :=
      div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (ncard_setBoundary_le_sum_card_smul_symmDiff R (F n))) (Nat.cast_nonneg _)
    _ = ∑ r ∈ R, ∑ q ∈ R, ((((r * q⁻¹) • F n) ∆ F n).card : ℝ) / ((F n).card : ℝ) := by
      simp [Nat.cast_sum, Finset.sum_div]

/-- An **increasing Følner sequence** is a Følner sequence $(F_n)_{n \in \mathbb{N}}$ satisfying
$F_m \subseteq F_n$ whenever $m \le n$. -/
def IsIncreasingFolnerSeq {Γ : Type*} [Group Γ] (F : ℕ → Finset Γ) : Prop :=
  IsFolnerSeq F ∧ Monotone F

/-- Definitional characterization of `IsIncreasingFolnerSeq`. -/
theorem isIncreasingFolnerSeq_def {Γ : Type*} [Group Γ] (F : ℕ → Finset Γ) :
    IsIncreasingFolnerSeq F ↔ IsFolnerSeq F ∧ Monotone F := Iff.rfl

/-- Logical characterization of `IsIncreasingFolnerSeq`. -/
@[simp, grind =]
theorem isIncreasingFolnerSeq_iff {Γ : Type*} [Group Γ] (F : ℕ → Finset Γ) :
    IsIncreasingFolnerSeq F ↔ IsFolnerSeq F ∧ Monotone F := Iff.rfl

/-- `IsFolnerSeq` projection of `IsIncreasingFolnerSeq`. -/
theorem IsIncreasingFolnerSeq.isFolnerSeq {Γ : Type*} [Group Γ] {F : ℕ → Finset Γ}
    (hF : IsIncreasingFolnerSeq F) : IsFolnerSeq F := hF.1

/-- `Monotone` projection of `IsIncreasingFolnerSeq`. -/
theorem IsIncreasingFolnerSeq.monotone {Γ : Type*} [Group Γ] {F : ℕ → Finset Γ}
    (hF : IsIncreasingFolnerSeq F) : Monotone F := hF.2

/-- Every finite subset $K \subseteq \Gamma$ is eventually contained in $F_n$ along an increasing
Følner sequence. -/
theorem IsIncreasingFolnerSeq.exists_forall_subset {Γ : Type*} [Group Γ] {F : ℕ → Finset Γ}
    (hF : IsIncreasingFolnerSeq F) (K : Finset Γ) :
    ∃ N : ℕ, ∀ n ≥ N, K ⊆ F n := by
  classical
  induction K using Finset.induction_on with
  | empty => exact ⟨0, fun _ _ ↦ Finset.empty_subset _⟩
  | insert g K' _ ih =>
    obtain ⟨N₁, hN₁⟩ := hF.1.exists_mem g
    obtain ⟨N₂, hN₂⟩ := ih
    exact ⟨max N₁ N₂, fun n hn ↦ Finset.insert_subset_iff.mpr
      ⟨hF.2 (le_of_max_le_left hn) hN₁, hN₂ n (le_of_max_le_right hn)⟩⟩

/-- Along an increasing Følner sequence, $1 \in F_n$ eventually. -/
theorem IsIncreasingFolnerSeq.exists_forall_one_mem {Γ : Type*} [Group Γ] {F : ℕ → Finset Γ}
    (hF : IsIncreasingFolnerSeq F) :
    ∃ N : ℕ, ∀ n ≥ N, (1 : Γ) ∈ F n := by
  obtain ⟨N, hN⟩ := hF.exists_forall_subset {1}
  exact ⟨N, fun n hn ↦ hN n hn (Finset.mem_singleton_self 1)⟩

/-- Along an increasing Følner sequence, $F_n$ is eventually nonempty. -/
theorem IsIncreasingFolnerSeq.eventually_nonempty {Γ : Type*} [Group Γ] {F : ℕ → Finset Γ}
    (hF : IsIncreasingFolnerSeq F) :
    ∃ N : ℕ, ∀ n ≥ N, (F n).Nonempty :=
  ⟨0, fun n _ ↦ hF.1.nonempty n⟩

/-- Along an increasing Følner sequence on an infinite group, $|F_n| \to \infty$. -/
theorem IsIncreasingFolnerSeq.tendsto_card_atTop {Γ : Type*} [Group Γ] [Infinite Γ]
    {F : ℕ → Finset Γ} (hF : IsIncreasingFolnerSeq F) :
    Tendsto (fun n ↦ (F n).card) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro m
  obtain ⟨K, hK⟩ := Infinite.exists_subset_card_eq Γ m
  obtain ⟨N, hN⟩ := hF.exists_forall_subset K
  exact ⟨N, fun n hn ↦ hK ▸ Finset.card_le_card (hN n hn)⟩

/-- Passing to a strictly increasing subsequence preserves `IsIncreasingFolnerSeq`. -/
theorem IsIncreasingFolnerSeq.comp_strictMono {Γ : Type*} [Group Γ] {F : ℕ → Finset Γ}
    (hF : IsIncreasingFolnerSeq F) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsIncreasingFolnerSeq (F ∘ φ) := by
  refine ⟨⟨fun n ↦ hF.1.nonempty (φ n), Set.eq_univ_of_forall fun g ↦ ?_,
    fun R ↦ (hF.1.tendsto_ncard_setBoundary_div R).comp hφ.tendsto_atTop⟩,
    hF.2.comp hφ.monotone⟩
  obtain ⟨n, hn⟩ := hF.1.exists_mem g
  exact Set.mem_iUnion.mpr ⟨n, hF.2 (hφ.id_le n) hn⟩

/-- Discrete amenability as defined in the paper: a group $\Gamma$ is amenable if it admits a
Følner sequence $(F_n)_{n \in \mathbb{N}}$ with $\Gamma = \bigcup_n F_n$ and vanishing relative
$R$-boundaries. -/
def IsDiscreteAmenable (Γ : Type*) [Group Γ] : Prop :=
  ∃ F : ℕ → Finset Γ, IsFolnerSeq F

/-- Definitional characterization of `IsDiscreteAmenable`. -/
theorem isDiscreteAmenable_def (Γ : Type*) [Group Γ] :
    IsDiscreteAmenable Γ ↔ ∃ F : ℕ → Finset Γ, IsFolnerSeq F := Iff.rfl

/-- Logical characterization of `IsDiscreteAmenable`. -/
@[simp, grind =]
theorem isDiscreteAmenable_iff (Γ : Type*) [Group Γ] :
    IsDiscreteAmenable Γ ↔ ∃ F : ℕ → Finset Γ, IsFolnerSeq F := Iff.rfl

private theorem card_ge_of_smul_symmDiff_lt {Γ : Type*} [Group Γ] [DecidableEq Γ]
    {D E : Finset Γ} (hE : E.Nonempty)
    (h : ∀ g ∈ D, (((g • E) ∆ E).card : ℝ) < (1 / 2 : ℝ) * (E.card : ℝ)) :
    (D.card : ℝ) ≤ 2 * (E.card : ℝ) := by
  have hinter : ∀ g ∈ D, (E.card : ℝ) < 2 * ((g • E ∩ E).card : ℝ) := fun g hg ↦ by
    have hsdiff_eq : ((g • E) \ E).card + (g • E ∩ E).card = E.card := by
      rw [Finset.card_sdiff_add_card_inter, Finset.card_smul_finset]
    have hle : (((g • E) \ E).card : ℝ) ≤ (((g • E) ∆ E).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card fun _ hx ↦
        Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hx)))
    have hcast : (((g • E) \ E).card : ℝ) + ((g • E ∩ E).card : ℝ) = (E.card : ℝ) := by
      exact_mod_cast hsdiff_eq
    linarith [h g hg]
  have hsum_gt : (D.card : ℝ) * (E.card : ℝ) ≤ 2 * ∑ g ∈ D, ((g • E ∩ E).card : ℝ) := by
    have h1 : ∑ _g ∈ D, (E.card : ℝ) ≤ ∑ g ∈ D, 2 * ((g • E ∩ E).card : ℝ) :=
      Finset.sum_le_sum fun g hg ↦ (hinter g hg).le
    simpa [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] using h1
  have hdouble : ∑ g ∈ D, (g • E ∩ E).card ≤ E.card * E.card := by
    have hcount : ∀ g : Γ, (g • E ∩ E).card =
        (E.product E |>.filter fun p ↦ g * p.1 = p.2).card := fun g ↦ by
      apply Finset.card_bij (fun y _ ↦ (g⁻¹ * y, y))
      · intro y hy
        obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_smul_finset.mp hy1
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨by simpa using hx, by simpa using hy2⟩, by simp⟩
      · exact fun _ _ _ _ heq ↦ (Prod.mk.inj heq).2
      · intro ⟨x, y⟩ hxy
        obtain ⟨hprod, hgy⟩ := Finset.mem_filter.mp hxy
        obtain ⟨hxE, hyE⟩ := Finset.mem_product.mp hprod
        refine ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_smul_finset.mpr ⟨x, hxE, hgy⟩, hyE⟩, ?_⟩
        exact Prod.ext (inv_mul_eq_of_eq_mul hgy.symm) rfl
    calc
      ∑ g ∈ D, (g • E ∩ E).card
          = ∑ p ∈ E.product E, (D.filter fun g ↦ g * p.1 = p.2).card := by
        rw [Finset.sum_congr rfl fun g _ ↦ hcount g]
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      _ ≤ ∑ _p ∈ E.product E, 1 := Finset.sum_le_sum fun p _ ↦ Finset.card_le_one.mpr
        fun g₁ hg₁ g₂ hg₂ ↦ mul_right_cancel
          ((Finset.mem_filter.mp hg₁).2.trans (Finset.mem_filter.mp hg₂).2.symm)
      _ = E.card * E.card := by simp [Finset.card_product]
  have hcast : (∑ g ∈ D, ((g • E ∩ E).card : ℝ)) ≤ (E.card : ℝ) * (E.card : ℝ) := by
    exact_mod_cast hdouble
  have hEpos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr hE.card_pos
  nlinarith

/-- Any group admitting a Følner sequence satisfies `TauCeti.HasFoelnerSets`. -/
theorem IsFolnerSeq.hasFoelnerSets {Γ : Type*} [Group Γ] {F : ℕ → Finset Γ}
    (hF : IsFolnerSeq F) : TauCeti.HasFoelnerSets Γ := by
  classical
  rw [TauCeti.hasFoelnerSets_iff]
  intro K ε hε
  have hev : ∀ᶠ n in atTop, ∀ g ∈ K, (((g • F n) ∆ F n).card : ℝ) / ((F n).card : ℝ) < ε :=
    (Filter.eventually_all_finset K).mpr fun g _ ↦
      (hF.tendsto_card_smul_symmDiff_div g).eventually (gt_mem_nhds hε)
  obtain ⟨n, hn⟩ := hev.exists
  exact ⟨F n, hF.nonempty n,
    fun g hg ↦ (div_lt_iff₀ (Nat.cast_pos.mpr (hF.nonempty n).card_pos)).mp (hn g hg)⟩

/-- Every countable group with `TauCeti.HasFoelnerSets` admits an increasing Følner sequence. -/
theorem exists_isIncreasingFolnerSeq_of_hasFoelnerSets {Γ : Type*} [Group Γ] [Countable Γ]
    (h : TauCeti.HasFoelnerSets Γ) :
    ∃ F : ℕ → Finset Γ, IsIncreasingFolnerSeq F := by
  classical
  by_cases hfin : Finite Γ
  · let _ : Fintype Γ := Fintype.ofFinite Γ
    exact ⟨fun _ ↦ Finset.univ,
      ⟨⟨fun _ ↦ Finset.univ_nonempty, by ext x; simp, fun _ ↦ by simp⟩, monotone_const⟩⟩
  · have _ : Infinite Γ := not_finite_iff_infinite.mp hfin
    obtain ⟨e, he⟩ := exists_surjective_nat Γ
    rw [TauCeti.hasFoelnerSets_iff] at h
    have hstep : ∀ (n : ℕ) (prev : Finset Γ),
        ∃ Fnext : Finset Γ,
          insert (e n) prev ⊆ Fnext ∧ Fnext.Nonempty ∧
          ∀ k ≤ n,
            ((((e k) • Fnext) ∆ Fnext).card : ℝ) ≤ (3 / ((n : ℝ) + 1)) * (Fnext.card : ℝ) := by
      intro n prev
      let A : Finset Γ := insert (e n) prev
      obtain ⟨D, hDcard⟩ := Infinite.exists_subset_card_eq Γ (2 * (n + 1) * A.card + 2)
      let K : Finset Γ := D ∪ (Finset.range (n + 1)).image e
      let tol : ℝ := min (1 / 2) (1 / ((n : ℝ) + 1))
      obtain ⟨E, hEne, hEK⟩ := h K tol (lt_min (by positivity) (by positivity))
      have hED : ∀ g ∈ D, (((g • E) ∆ E).card : ℝ) < (1 / 2 : ℝ) * (E.card : ℝ) := fun g hg ↦
        (hEK g (Finset.mem_union_left _ hg)).trans_le
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
      have hEcard_ge : (D.card : ℝ) ≤ 2 * (E.card : ℝ) := card_ge_of_smul_symmDiff_lt hEne hED
      have hEA_bound : (((n : ℝ) + 1) * (A.card : ℝ)) ≤ (E.card : ℝ) := by
        have hDcast : (D.card : ℝ) = 2 * ((n : ℝ) + 1) * (A.card : ℝ) + 2 := by
          rw [hDcard]; push_cast; ring
        linarith
      refine ⟨A ∪ E, Finset.subset_union_left,
        ⟨e n, Finset.mem_union_left _ (Finset.mem_insert_self _ _)⟩, fun k hk ↦ ?_⟩
      let g := e k
      have hgK : g ∈ K := Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩)
      have hsymm_sub : (g • (A ∪ E)) ∆ (A ∪ E) ⊆ ((g • A) ∪ A) ∪ ((g • E) ∆ E) := fun x hx ↦ by
        rw [Finset.smul_finset_union] at hx
        rcases Finset.mem_symmDiff.mp hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
          rcases Finset.mem_union.mp hx1 with hxA | hxE
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxA)
        · exact Finset.mem_union_right _ (Finset.mem_symmDiff.mpr
            (Or.inl ⟨hxE, fun hE ↦ hx2 (Finset.mem_union_right _ hE)⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hxA)
        · exact Finset.mem_union_right _ (Finset.mem_symmDiff.mpr
            (Or.inr ⟨hxE, fun hE ↦ hx2 (Finset.mem_union_right _ hE)⟩))
      have hcard_symm : (((g • (A ∪ E)) ∆ (A ∪ E)).card : ℝ) ≤
          2 * (A.card : ℝ) + (((g • E) ∆ E).card : ℝ) := by
        have h1 : ((g • (A ∪ E)) ∆ (A ∪ E)).card ≤ 2 * A.card + ((g • E) ∆ E).card :=
          ((Finset.card_le_card hsymm_sub).trans (Finset.card_union_le _ _)).trans
            (Nat.add_le_add_right ((Finset.card_union_le _ _).trans_eq
              (by rw [Finset.card_smul_finset, two_mul])) _)
        exact_mod_cast h1
      have hE_tol : (((g • E) ∆ E).card : ℝ) ≤ (1 / ((n : ℝ) + 1)) * (E.card : ℝ) :=
        (hEK g hgK).le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
      have hAE_ge : (E.card : ℝ) ≤ ((A ∪ E).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_right)
      have h2A_le : 2 * (A.card : ℝ) ≤ (2 / ((n : ℝ) + 1)) * (E.card : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        linarith
      have h3eq : (2 / ((n : ℝ) + 1)) * (E.card : ℝ) + (1 / ((n : ℝ) + 1)) * (E.card : ℝ) =
          (3 / ((n : ℝ) + 1)) * (E.card : ℝ) := by ring
      exact (hcard_symm.trans ((add_le_add h2A_le hE_tol).trans_eq h3eq)).trans
        (mul_le_mul_of_nonneg_left hAE_ge (by positivity))
    let F : ℕ → Finset Γ := Nat.rec (Classical.choose (hstep 0 ∅))
      (fun n Fn ↦ Classical.choose (hstep (n + 1) Fn))
    have hF_zero := Classical.choose_spec (hstep 0 ∅)
    have hF_succ := fun n ↦ Classical.choose_spec (hstep (n + 1) (F n))
    have hmono : Monotone F := monotone_nat_of_le_succ fun n ↦
      (Finset.subset_insert _ _).trans (hF_succ n).1
    have he_mem : ∀ n, e n ∈ F n := fun n ↦ by
      cases n <;> [exact hF_zero.1 (Finset.mem_insert_self _ _);
        exact (hF_succ _).1 (Finset.mem_insert_self _ _)]
    have hF_ne : ∀ n, (F n).Nonempty := fun n ↦ by
      cases n <;> [exact hF_zero.2.1; exact (hF_succ _).2.1]
    have hF_bound : ∀ n k, k ≤ n →
        ((((e k) • F n) ∆ F n).card : ℝ) ≤ (3 / ((n : ℝ) + 1)) * ((F n).card : ℝ) := fun n ↦ by
      cases n <;> [exact hF_zero.2.2; exact (hF_succ _).2.2]
    refine ⟨F, ⟨isFolnerSeq_of_tendsto_smul_symmDiff hF_ne
      (Set.eq_univ_of_forall fun g ↦ let ⟨n, hn⟩ := he g; Set.mem_iUnion.mpr ⟨n, hn ▸ he_mem n⟩)
      fun g ↦ ?_, hmono⟩⟩
    obtain ⟨k, rfl⟩ := he g
    have hbound_lim : Tendsto (fun n : ℕ ↦ 3 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (3 : ℝ)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hbound_lim
    filter_upwards [eventually_ge_atTop k] with n hkn
    rw [show (3 : ℝ) * (1 / ((n : ℝ) + 1)) = 3 / ((n : ℝ) + 1) by ring]
    exact (div_le_iff₀ (Nat.cast_pos.mpr (hF_ne n).card_pos)).mpr (hF_bound n k hkn)

/-- Equivalence between `IsDiscreteAmenable Γ` and `TauCeti.HasFoelnerSets Γ` on any countable
group `Γ`. -/
theorem isDiscreteAmenable_iff_hasFoelnerSets {Γ : Type*} [Group Γ] [Countable Γ] :
    IsDiscreteAmenable Γ ↔ TauCeti.HasFoelnerSets Γ :=
  ⟨fun ⟨_, hF⟩ ↦ hF.hasFoelnerSets,
    fun h ↦ let ⟨F, hF⟩ := exists_isIncreasingFolnerSeq_of_hasFoelnerSets h; ⟨F, hF.1⟩⟩

/-- Equivalence between `IsDiscreteAmenable Γ` and `TauCeti.Amenable Γ` on any countable discrete
topological group `Γ`. -/
theorem isDiscreteAmenable_iff_amenable {Γ : Type*} [Group Γ] [Countable Γ]
    [TopologicalSpace Γ] [DiscreteTopology Γ] [IsTopologicalGroup Γ] :
    IsDiscreteAmenable Γ ↔ TauCeti.Amenable Γ :=
  isDiscreteAmenable_iff_hasFoelnerSets.trans TauCeti.amenable_iff_hasFoelnerSets.symm

end BoundariesAndFolner

/-! ### 3. Tempered and Tempelman Følner sequences -/

section TemperedAndTempelman

/-- Temperedness bound with constant $C \in \mathbb{N}$: for all $n \in \mathbb{N}$,
$\bigl|\bigcup_{k < n} F_k^{-1} F_n\bigr| \le C |F_n|$. -/
def IsTemperedBound {Γ : Type*} [Group Γ] (F : ℕ → Finset Γ) (C : ℕ) : Prop :=
  ∀ n : ℕ, (⋃ k < n, (F k : Set Γ)⁻¹ * (F n : Set Γ)).ncard ≤ C * (F n).card

/-- Definitional characterization of `IsTemperedBound`. -/
theorem isTemperedBound_def {Γ : Type*} [Group Γ] (F : ℕ → Finset Γ) (C : ℕ) :
    IsTemperedBound F C ↔
      ∀ n : ℕ, (⋃ k < n, (F k : Set Γ)⁻¹ * (F n : Set Γ)).ncard ≤ C * (F n).card := Iff.rfl

/-- Logical characterization of `IsTemperedBound`. -/
@[simp, grind =]
theorem isTemperedBound_iff {Γ : Type*} [Group Γ] (F : ℕ → Finset Γ) (C : ℕ) :
    IsTemperedBound F C ↔
      ∀ n : ℕ, (⋃ k < n, (F k : Set Γ)⁻¹ * (F n : Set Γ)).ncard ≤ C * (F n).card := Iff.rfl

/-- A **tempered Følner sequence** is a Følner sequence admitting a temperedness constant $C$. -/
def IsTemperedFolnerSeq {Γ : Type*} [Group Γ] (F : ℕ → Finset Γ) : Prop :=
  IsFolnerSeq F ∧ ∃ C : ℕ, IsTemperedBound F C

/-- Definitional characterization of `IsTemperedFolnerSeq`. -/
theorem isTemperedFolnerSeq_def {Γ : Type*} [Group Γ] (F : ℕ → Finset Γ) :
    IsTemperedFolnerSeq F ↔ IsFolnerSeq F ∧ ∃ C : ℕ, IsTemperedBound F C := Iff.rfl

/-- Logical characterization of `IsTemperedFolnerSeq`. -/
@[simp, grind =]
theorem isTemperedFolnerSeq_iff {Γ : Type*} [Group Γ] (F : ℕ → Finset Γ) :
    IsTemperedFolnerSeq F ↔ IsFolnerSeq F ∧ ∃ C : ℕ, IsTemperedBound F C := Iff.rfl

/-- Tempelman bound with constant $C \in \mathbb{N}$: for all $n \in \mathbb{N}$,
$\bigl|\bigcup_{k \le n} F_k^{-1} F_n\bigr| \le C |F_n|$. -/
def IsTempelmanBound {Γ : Type*} [Group Γ] (F : ℕ → Finset Γ) (C : ℕ) : Prop :=
  ∀ n : ℕ, (⋃ k ≤ n, (F k : Set Γ)⁻¹ * (F n : Set Γ)).ncard ≤ C * (F n).card

/-- Definitional characterization of `IsTempelmanBound`. -/
theorem isTempelmanBound_def {Γ : Type*} [Group Γ] (F : ℕ → Finset Γ) (C : ℕ) :
    IsTempelmanBound F C ↔
      ∀ n : ℕ, (⋃ k ≤ n, (F k : Set Γ)⁻¹ * (F n : Set Γ)).ncard ≤ C * (F n).card := Iff.rfl

/-- Logical characterization of `IsTempelmanBound`. -/
@[simp, grind =]
theorem isTempelmanBound_iff {Γ : Type*} [Group Γ] (F : ℕ → Finset Γ) (C : ℕ) :
    IsTempelmanBound F C ↔
      ∀ n : ℕ, (⋃ k ≤ n, (F k : Set Γ)⁻¹ * (F n : Set Γ)).ncard ≤ C * (F n).card := Iff.rfl

private theorem finite_biUnion_le_inv_mul {Γ : Type*} [Group Γ] (F : ℕ → Finset Γ) (n : ℕ) :
    (⋃ k ≤ n, (F k : Set Γ)⁻¹ * (F n : Set Γ)).Finite := by
  have hsub : (⋃ k ≤ n, (F k : Set Γ)⁻¹ * (F n : Set Γ)) =
      ⋃ k ∈ Finset.range (n + 1), (F k : Set Γ)⁻¹ * (F n : Set Γ) := by ext x; simp
  rw [hsub]
  exact (Finset.range (n + 1)).finite_toSet.biUnion fun k _ ↦
    (F k).finite_toSet.inv.mul (F n).finite_toSet

/-- Monotonicity of `IsTempelmanBound` in $C$. -/
theorem IsTempelmanBound.mono {Γ : Type*} [Group Γ] {F : ℕ → Finset Γ} {C₁ C₂ : ℕ}
    (h : IsTempelmanBound F C₁) (hle : C₁ ≤ C₂) : IsTempelmanBound F C₂ :=
  fun n ↦ (h n).trans (Nat.mul_le_mul_right _ hle)

/-- Every Tempelman bound is a tempered bound with the same constant. -/
theorem IsTempelmanBound.isTemperedBound {Γ : Type*} [Group Γ] {F : ℕ → Finset Γ} {C : ℕ}
    (h : IsTempelmanBound F C) : IsTemperedBound F C := fun n ↦
  (Set.ncard_le_ncard
    (fun _ hx ↦ let ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.mp hx
      Set.mem_iUnion₂.mpr ⟨k, hk.le, hxk⟩)
    (finite_biUnion_le_inv_mul F n)).trans (h n)

/-- For an increasing sequence $F$, $\bigcup_{k \le n} F_k^{-1} F_n = F_n^{-1} F_n$, so
`IsTempelmanBound F C` reduces to $|F_n^{-1} F_n| \le C |F_n|$ for all $n$. -/
theorem isTempelmanBound_iff_of_monotone {Γ : Type*} [Group Γ] {F : ℕ → Finset Γ}
    (hmono : Monotone F) (C : ℕ) :
    IsTempelmanBound F C ↔
      ∀ n : ℕ, ((F n : Set Γ)⁻¹ * (F n : Set Γ)).ncard ≤ C * (F n).card := by
  have heq : ∀ n : ℕ, (⋃ k ≤ n, (F k : Set Γ)⁻¹ * (F n : Set Γ)) =
      (F n : Set Γ)⁻¹ * (F n : Set Γ) := fun n ↦
    Set.Subset.antisymm
      (fun x hx ↦ by
        obtain ⟨k, hkn, hxk⟩ := Set.mem_iUnion₂.mp hx
        exact Set.mul_subset_mul_right (Set.inv_subset_inv.mpr (hmono hkn)) hxk)
      (fun _ hx ↦ Set.mem_iUnion₂.mpr ⟨n, le_rfl, hx⟩)
  simp [IsTempelmanBound, heq]

/-- A **Tempelman Følner sequence** is a Følner sequence admitting a Tempelman constant $C$. -/
def IsTempelmanFolnerSeq {Γ : Type*} [Group Γ] (F : ℕ → Finset Γ) : Prop :=
  IsFolnerSeq F ∧ ∃ C : ℕ, IsTempelmanBound F C

/-- Definitional characterization of `IsTempelmanFolnerSeq`. -/
theorem isTempelmanFolnerSeq_def {Γ : Type*} [Group Γ] (F : ℕ → Finset Γ) :
    IsTempelmanFolnerSeq F ↔ IsFolnerSeq F ∧ ∃ C : ℕ, IsTempelmanBound F C := Iff.rfl

/-- Logical characterization of `IsTempelmanFolnerSeq`. -/
@[simp, grind =]
theorem isTempelmanFolnerSeq_iff {Γ : Type*} [Group Γ] (F : ℕ → Finset Γ) :
    IsTempelmanFolnerSeq F ↔ IsFolnerSeq F ∧ ∃ C : ℕ, IsTempelmanBound F C := Iff.rfl

/-- An **increasing Tempelman Følner sequence** is a Tempelman Følner sequence that is monotone. -/
def IsIncreasingTempelmanFolnerSeq {Γ : Type*} [Group Γ] (F : ℕ → Finset Γ) : Prop :=
  IsTempelmanFolnerSeq F ∧ Monotone F

/-- Definitional characterization of `IsIncreasingTempelmanFolnerSeq`. -/
theorem isIncreasingTempelmanFolnerSeq_def {Γ : Type*} [Group Γ] (F : ℕ → Finset Γ) :
    IsIncreasingTempelmanFolnerSeq F ↔ IsTempelmanFolnerSeq F ∧ Monotone F := Iff.rfl

/-- Logical characterization of `IsIncreasingTempelmanFolnerSeq`. -/
@[simp, grind =]
theorem isIncreasingTempelmanFolnerSeq_iff {Γ : Type*} [Group Γ] (F : ℕ → Finset Γ) :
    IsIncreasingTempelmanFolnerSeq F ↔ IsTempelmanFolnerSeq F ∧ Monotone F := Iff.rfl

/-- `IsIncreasingFolnerSeq` projection of `IsIncreasingTempelmanFolnerSeq`. -/
theorem IsIncreasingTempelmanFolnerSeq.isIncreasingFolnerSeq {Γ : Type*} [Group Γ]
    {F : ℕ → Finset Γ} (hF : IsIncreasingTempelmanFolnerSeq F) :
    IsIncreasingFolnerSeq F := ⟨hF.1.1, hF.2⟩

/-- `IsTempelmanFolnerSeq` projection of `IsIncreasingTempelmanFolnerSeq`. -/
theorem IsIncreasingTempelmanFolnerSeq.isTempelmanFolnerSeq {Γ : Type*} [Group Γ]
    {F : ℕ → Finset Γ} (hF : IsIncreasingTempelmanFolnerSeq F) :
    IsTempelmanFolnerSeq F := hF.1

/-- The **Tempelman constant** of $(F_n)_{n \in \mathbb{N}}$, defined as the smallest natural
number $C$ satisfying `IsTempelmanBound F C`. -/
def tempelmanConstant {Γ : Type*} [Group Γ] (F : ℕ → Finset Γ) : ℕ :=
  sInf {C : ℕ | IsTempelmanBound F C}

/-- Definitional equation for `tempelmanConstant`. -/
theorem tempelmanConstant_def {Γ : Type*} [Group Γ] (F : ℕ → Finset Γ) :
    tempelmanConstant F = sInf {C : ℕ | IsTempelmanBound F C} := rfl

/-- When `F` admits a Tempelman bound, `tempelmanConstant F` itself satisfies `IsTempelmanBound`. -/
theorem isTempelmanBound_tempelmanConstant {Γ : Type*} [Group Γ] {F : ℕ → Finset Γ}
    (h : ∃ C : ℕ, IsTempelmanBound F C) :
    IsTempelmanBound F (tempelmanConstant F) :=
  Nat.sInf_mem (s := {C : ℕ | IsTempelmanBound F C}) h

/-- Minimality of `tempelmanConstant F`: `tempelmanConstant F ≤ C` for any Tempelman bound `C`. -/
theorem tempelmanConstant_le {Γ : Type*} [Group Γ] {F : ℕ → Finset Γ} {C : ℕ}
    (h : IsTempelmanBound F C) : tempelmanConstant F ≤ C :=
  Nat.sInf_le h

/-- Strict positivity of `tempelmanConstant F` for every Tempelman Følner sequence `F` (guarding
divisions by `tempelmanConstant F`). -/
theorem tempelmanConstant_pos {Γ : Type*} [Group Γ] {F : ℕ → Finset Γ}
    (hF : IsTempelmanFolnerSeq F) : 0 < tempelmanConstant F := by
  have hbound := isTempelmanBound_tempelmanConstant hF.2
  obtain ⟨n, hn1⟩ := hF.1.exists_mem (1 : Γ)
  have h1mem : (1 : Γ) ∈ ⋃ k ≤ n, (F k : Set Γ)⁻¹ * (F n : Set Γ) :=
    Set.mem_iUnion₂.mpr ⟨n, le_rfl, Set.mem_mul.mpr
      ⟨1⁻¹, Set.mem_inv.mpr (by simpa using hn1), 1, hn1, by simp⟩⟩
  have hpos : 0 < (⋃ k ≤ n, (F k : Set Γ)⁻¹ * (F n : Set Γ)).ncard :=
    (Set.ncard_pos (finite_biUnion_le_inv_mul F n)).mpr ⟨1, h1mem⟩
  have hle := hbound n
  by_contra h0
  rw [Nat.eq_zero_of_not_pos h0, zero_mul] at hle
  exact absurd hle (not_le_of_gt hpos)

/-- For an increasing Tempelman Følner sequence, $|F_n^{-1} F_n| \le C |F_n|$ where
$C = \mathrm{tempelmanConstant}(F)$. -/
theorem IsIncreasingTempelmanFolnerSeq.ncard_inv_mul_le {Γ : Type*} [Group Γ]
    {F : ℕ → Finset Γ} (hF : IsIncreasingTempelmanFolnerSeq F) (n : ℕ) :
    ((F n : Set Γ)⁻¹ * (F n : Set Γ)).ncard ≤ tempelmanConstant F * (F n).card :=
  (isTempelmanBound_iff_of_monotone hF.2 (tempelmanConstant F)).mp
    (isTempelmanBound_tempelmanConstant hF.1.2) n

/-- Every Tempelman Følner sequence is a tempered Følner sequence. -/
theorem IsTempelmanFolnerSeq.isTemperedFolnerSeq {Γ : Type*} [Group Γ] {F : ℕ → Finset Γ}
    (hF : IsTempelmanFolnerSeq F) : IsTemperedFolnerSeq F :=
  ⟨hF.1, let ⟨C, hC⟩ := hF.2; ⟨C, hC.isTemperedBound⟩⟩

/-- Lindenstrauss's tempered subsequence extraction for increasing Følner sequences: every
increasing Følner sequence admits a strictly increasing subsequence that is both an increasing
Følner sequence and a tempered Følner sequence (with constant `2`). -/
theorem IsIncreasingFolnerSeq.exists_strictMono_tempered {Γ : Type*} [Group Γ]
    {F : ℕ → Finset Γ} (hF : IsIncreasingFolnerSeq F) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsIncreasingFolnerSeq (F ∘ φ) ∧ IsTemperedFolnerSeq (F ∘ φ) := by
  classical
  obtain ⟨N₀, hN₀⟩ := hF.exists_forall_one_mem
  have hstep : ∀ L : List ℕ, ∃ m > max N₀ (L.foldr max 0),
      (⋃ k ∈ L, (F k : Set Γ)⁻¹ * (F m : Set Γ)).ncard ≤ 2 * (F m).card := fun L ↦ by
    let K : Finset Γ := L.foldr (fun k acc ↦ (F k).image (·⁻¹) ∪ acc) ∅
    have hK_mem : ∀ k ∈ L, ∀ x ∈ F k, x⁻¹ ∈ K := by
      intro k hk x hx
      induction L with
      | nil => cases hk
      | cons a tl ih =>
        rcases List.mem_cons.mp hk with rfl | htl
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)
        · exact Finset.mem_union_right _ (ih htl)
    have hlim := tendsto_finset_sum_zero K _ fun k _ ↦ hF.1.tendsto_card_smul_symmDiff_div k
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds zero_lt_one))
    let m := max M (max N₀ (L.foldr max 0) + 1)
    refine ⟨m, lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _), ?_⟩
    have hm_N₀ : N₀ ≤ m := (le_max_left _ _).trans ((Nat.le_succ _).trans (le_max_right _ _))
    have hFm_pos : 0 < (F m).card := Finset.card_pos.mpr ⟨1, hN₀ m hm_N₀⟩
    have hsum_lt := hM m (le_max_left _ _)
    rw [← Finset.sum_div, div_lt_one (Nat.cast_pos.mpr hFm_pos)] at hsum_lt
    have hsum_le : ∑ k ∈ K, ((k • F m) ∆ F m).card ≤ (F m).card := by
      rw [← Nat.cast_sum] at hsum_lt
      exact (Nat.cast_lt.mp hsum_lt).le
    have hU_sub : (⋃ k ∈ L, (F k : Set Γ)⁻¹ * (F m : Set Γ)) ⊆
        ↑(F m ∪ K.biUnion fun k ↦ (k • F m) ∆ F m) := fun y hy ↦ by
      obtain ⟨k, hkL, hyk⟩ := Set.mem_iUnion₂.mp hy
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hyk
      rw [Set.mem_inv, Finset.mem_coe] at ha
      rw [Finset.mem_coe] at hb ⊢
      by_cases hyF : a * b ∈ F m
      · exact Finset.mem_union_left _ hyF
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨a, by simpa using hK_mem k hkL a⁻¹ ha,
            Finset.mem_symmDiff.mpr (Or.inl ⟨Finset.mem_smul_finset.mpr ⟨b, hb, rfl⟩, hyF⟩)⟩)
    calc
      (⋃ k ∈ L, (F k : Set Γ)⁻¹ * (F m : Set Γ)).ncard
          ≤ (F m ∪ K.biUnion fun k ↦ (k • F m) ∆ F m).card := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hU_sub (Finset.finite_toSet _)
      _ ≤ (F m).card + ∑ k ∈ K, ((k • F m) ∆ F m).card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
      _ ≤ 2 * (F m).card := (Nat.add_le_add_left hsum_le _).trans_eq (two_mul _).symm
  let next (L : List ℕ) : ℕ := Classical.choose (hstep L)
  let hist : ℕ → List ℕ := Nat.rec [] fun _ L ↦ next L :: L
  let φ : ℕ → ℕ := fun n ↦ next (hist n)
  have hnext_gt : ∀ L, max N₀ (L.foldr max 0) < next L :=
    fun L ↦ (Classical.choose_spec (hstep L)).1
  have hnext_bound : ∀ L,
      (⋃ k ∈ L, (F k : Set Γ)⁻¹ * (F (next L) : Set Γ)).ncard ≤ 2 * (F (next L)).card :=
    fun L ↦ (Classical.choose_spec (hstep L)).2
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right N₀ _)) (hnext_gt (hist (n + 1)))
  have hmem_hist : ∀ {k n : ℕ}, k < n → φ k ∈ hist n := by
    intro k n hkn
    induction n with
    | zero => exact (Nat.not_lt_zero k hkn).elim
    | succ n ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hkn with hk | rfl
      · exact List.mem_cons_of_mem _ (ih hk)
      · exact List.mem_cons_self
  have hinc : IsIncreasingFolnerSeq (F ∘ φ) := hF.comp_strictMono hφ_strict
  refine ⟨φ, hφ_strict, hinc, ⟨hinc.1, 2, fun n ↦ ?_⟩⟩
  have hsub : (⋃ k < n, (F (φ k) : Set Γ)⁻¹ * (F (φ n) : Set Γ)) ⊆
      ⋃ m ∈ hist n, (F m : Set Γ)⁻¹ * (F (φ n) : Set Γ) := fun _ hx ↦
    let ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.mp hx
    Set.mem_iUnion₂.mpr ⟨φ k, hmem_hist hk, hxk⟩
  have hfin : (⋃ m ∈ hist n, (F m : Set Γ)⁻¹ * (F (φ n) : Set Γ)).Finite :=
    (hist n).finite_toSet.biUnion fun m _ ↦ (F m).finite_toSet.inv.mul (F (φ n)).finite_toSet
  exact (Set.ncard_le_ncard hsub hfin).trans (hnext_bound (hist n))

/-- Every countable amenable group admits an increasing tempered Følner sequence. -/
theorem exists_isTemperedFolnerSeq_of_isDiscreteAmenable {Γ : Type*} [Group Γ] [Countable Γ]
    (h : IsDiscreteAmenable Γ) :
    ∃ F : ℕ → Finset Γ, IsIncreasingFolnerSeq F ∧ IsTemperedFolnerSeq F := by
  obtain ⟨F₀, hF₀⟩ :=
    exists_isIncreasingFolnerSeq_of_hasFoelnerSets (isDiscreteAmenable_iff_hasFoelnerSets.mp h)
  obtain ⟨φ, -, hinc, htemp⟩ := hF₀.exists_strictMono_tempered
  exact ⟨F₀ ∘ φ, hinc, htemp⟩

end TemperedAndTempelman

/-! ### 4. The Tiling Property and Group / Free-Action Bridges -/

section TilingProperty

/-- Pointwise tiling up to fraction $\varepsilon$: for a sequence $F : \mathbb{N} \to
\mathrm{Finset}\,\Gamma$, scale functions $\ell : \mathbb{N} \to X \to \mathbb{N}$, tolerance
$\varepsilon \in \mathbb{R}$, finite set $T \subseteq \Gamma$, and point $x \in X$, the orbit
multiset $T \cdot x$ can be covered up to $\varepsilon$ fraction by disjoint multiset tiles of the
form $F_{\ell_i(y)} \cdot y$. -/
def IsTiledUpTo {Γ X : Type*} [SMul Γ X] (F : ℕ → Finset Γ) (ℓ : ℕ → X → ℕ) (ε : ℝ)
    (T : Finset Γ) (x : X) : Prop :=
  ∃ tiles : List (X × ℕ),
    (tiles.map fun p ↦ orbitMultiset (F (ℓ p.2 p.1)) p.1).sum ≤ orbitMultiset T x ∧
    (1 - ε) * (T.card : ℝ) ≤
      (((tiles.map fun p ↦ orbitMultiset (F (ℓ p.2 p.1)) p.1).sum).card : ℝ)

/-- Definitional characterization of `IsTiledUpTo`. -/
theorem isTiledUpTo_def {Γ X : Type*} [SMul Γ X] (F : ℕ → Finset Γ) (ℓ : ℕ → X → ℕ) (ε : ℝ)
    (T : Finset Γ) (x : X) :
    IsTiledUpTo F ℓ ε T x ↔
      ∃ tiles : List (X × ℕ),
        (tiles.map fun p ↦ orbitMultiset (F (ℓ p.2 p.1)) p.1).sum ≤ orbitMultiset T x ∧
        (1 - ε) * (T.card : ℝ) ≤
          (((tiles.map fun p ↦ orbitMultiset (F (ℓ p.2 p.1)) p.1).sum).card : ℝ) := Iff.rfl

/-- Logical characterization of `IsTiledUpTo`. -/
@[simp, grind =]
theorem isTiledUpTo_iff {Γ X : Type*} [SMul Γ X] (F : ℕ → Finset Γ) (ℓ : ℕ → X → ℕ) (ε : ℝ)
    (T : Finset Γ) (x : X) :
    IsTiledUpTo F ℓ ε T x ↔
      ∃ tiles : List (X × ℕ),
        (tiles.map fun p ↦ orbitMultiset (F (ℓ p.2 p.1)) p.1).sum ≤ orbitMultiset T x ∧
        (1 - ε) * (T.card : ℝ) ≤
          (((tiles.map fun p ↦ orbitMultiset (F (ℓ p.2 p.1)) p.1).sum).card : ℝ) := Iff.rfl

/-- Monotonicity of `IsTiledUpTo` in the error tolerance $\varepsilon$. -/
theorem IsTiledUpTo.mono {Γ X : Type*} [SMul Γ X] {F : ℕ → Finset Γ} {ℓ : ℕ → X → ℕ}
    {ε₁ ε₂ : ℝ} {T : Finset Γ} {x : X} (h : IsTiledUpTo F ℓ ε₁ T x) (hle : ε₁ ≤ ε₂) :
    IsTiledUpTo F ℓ ε₂ T x := by
  obtain ⟨tiles, hsub, hcard⟩ := h
  exact ⟨tiles, hsub, (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)).trans hcard⟩

/-- Trivial tiling when $1 \le \varepsilon$ (using the empty list of tiles). -/
theorem isTiledUpTo_of_one_le {Γ X : Type*} [SMul Γ X] (F : ℕ → Finset Γ) (ℓ : ℕ → X → ℕ)
    {ε : ℝ} (hε : 1 ≤ ε) (T : Finset Γ) (x : X) :
    IsTiledUpTo F ℓ ε T x :=
  ⟨[], by simp, by
    simpa using mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg T.card)⟩

private lemma multiset_map_list_sum {α β : Type*} (f : α → β) (L : List (Multiset α)) :
    L.sum.map f = (L.map (Multiset.map f)).sum := by
  induction L <;> simp [*]

private lemma multiset_card_list_sum {α : Type*} (L : List (Multiset α)) :
    L.sum.card = (L.map Multiset.card).sum := by
  induction L <;> simp [*]

private lemma mem_multiset_list_sum {α : Type*} {a : α} {L : List (Multiset α)} :
    a ∈ L.sum ↔ ∃ M ∈ L, a ∈ M := by
  induction L <;> simp [*]

private lemma list_le_sum_of_mem {α : Type*} {M : Multiset α} {L : List (Multiset α)}
    (h : M ∈ L) : M ≤ L.sum := by
  induction L with
  | nil => cases h
  | cons N tl ih =>
    exact (List.mem_cons.mp h).elim (fun hMN ↦ hMN ▸ le_self_add)
      fun htl ↦ (ih htl).trans le_add_self

private lemma multiset_sum_val_le_of_pairwise_disjoint {α : Type*}
    {L : List (Finset α)} {T : Finset α}
    (hdisj : L.Pairwise Disjoint) (hsub : ∀ S ∈ L, S ⊆ T) :
    (L.map Finset.val).sum ≤ T.val := by
  classical
  have hcount_sum : ∀ (a : α) (K : List (Finset α)),
      Multiset.count a (K.map Finset.val).sum =
        (K.map fun U : Finset α ↦ Multiset.count a U.val).sum := fun a K ↦ by
    induction K <;> simp [*]
  rw [Multiset.le_iff_count]
  intro a
  rw [hcount_sum]
  by_cases haT : a ∈ T
  · rw [Multiset.count_eq_one_of_mem T.nodup haT]
    induction L with
    | nil => simp
    | cons S tl ih =>
      obtain ⟨hStl, htl_disj⟩ := List.pairwise_cons.mp hdisj
      have hsub_tl : ∀ U ∈ tl, U ⊆ T := fun U hU ↦ hsub U (List.mem_cons_of_mem _ hU)
      simp only [List.map_cons, List.sum_cons]
      by_cases haS : a ∈ S
      · have h0 : (tl.map fun U : Finset α ↦ Multiset.count a U.val).sum = 0 :=
          List.sum_eq_zero fun n hn ↦ let ⟨U, hU, hUn⟩ := List.mem_map.mp hn
            hUn ▸ Multiset.count_eq_zero_of_notMem (Finset.disjoint_left.mp (hStl U hU) haS)
        rw [Multiset.count_eq_one_of_mem S.nodup haS, h0]
      · rw [Multiset.count_eq_zero_of_notMem haS, zero_add]
        exact ih htl_disj hsub_tl
  · have h0 : (L.map fun S : Finset α ↦ Multiset.count a S.val).sum = 0 :=
      List.sum_eq_zero fun n hn ↦ let ⟨S, hS, hSn⟩ := List.mem_map.mp hn
        hSn ▸ Multiset.count_eq_zero_of_notMem fun haS ↦ haT (hsub S hS haS)
    rw [h0, Multiset.count_eq_zero_of_notMem haT]

/-- **Group-pullback packing bridge**: if `centers : List (Γ × ℕ)` gives pairwise disjoint right
translates $F_{\ell_i(\gamma \cdot x)} \cdot \{\gamma\}$ inside $T \subseteq \Gamma$ whose total
cardinality is at least $(1 - \varepsilon)|T|$, then `IsTiledUpTo F ℓ ε T x` holds for *any*
group action (free or non-free). -/
theorem isTiledUpTo_of_group_tiles {Γ X : Type*} [Group Γ] [MulAction Γ X]
    (F : ℕ → Finset Γ) (ℓ : ℕ → X → ℕ) (ε : ℝ) (T : Finset Γ) (x : X)
    (centers : List (Γ × ℕ))
    (hdisj : (centers.map fun q ↦
      ((F (ℓ q.2 (q.1 • x)) : Set Γ) * ({q.1} : Set Γ))).Pairwise Disjoint)
    (hsub : ∀ q ∈ centers, ((F (ℓ q.2 (q.1 • x)) : Set Γ) * ({q.1} : Set Γ)) ⊆ (T : Set Γ))
    (hcard : (1 - ε) * (T.card : ℝ) ≤
      ((centers.map fun q ↦ (F (ℓ q.2 (q.1 • x))).card).sum : ℝ)) :
    IsTiledUpTo F ℓ ε T x := by
  let tileFinset : Γ × ℕ → Finset Γ := fun q ↦
    (F (ℓ q.2 (q.1 • x))).map ⟨(· * q.1), mul_left_injective q.1⟩
  have hcoe : ∀ q : Γ × ℕ,
      (tileFinset q : Set Γ) = (F (ℓ q.2 (q.1 • x)) : Set Γ) * ({q.1} : Set Γ) := fun q ↦ by
    ext g
    simp only [tileFinset, Finset.mem_coe, Finset.mem_map, Embedding.coeFn_mk]
    exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, q.1, rfl, h⟩,
      fun ⟨a, ha, _, hy, h⟩ ↦ ⟨a, ha, (Set.mem_singleton_iff.mp hy) ▸ h⟩⟩
  have hdisj_fin : (centers.map tileFinset).Pairwise Disjoint :=
    (List.pairwise_map.mp hdisj).imp (fun {q₁ q₂} h ↦ by rwa [← Finset.disjoint_coe, hcoe, hcoe])
      |> List.pairwise_map.mpr
  have hsub_fin : ∀ S ∈ centers.map tileFinset, S ⊆ T := fun S hS ↦ by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hS
    rw [← Finset.coe_subset, hcoe]
    exact hsub q hq
  have hmap_le : (((centers.map tileFinset).map Finset.val).sum).map (· • x) ≤
      orbitMultiset T x :=
    Multiset.map_le_map (multiset_sum_val_le_of_pairwise_disjoint hdisj_fin hsub_fin)
  have horbit_eq : ∀ q : Γ × ℕ,
      (tileFinset q).val.map (· • x) =
        orbitMultiset (F (ℓ q.2 (q.1 • x))) (q.1 • x) := fun q ↦ by
    simp [tileFinset, orbitMultiset, Multiset.map_map, mul_smul]
  refine ⟨centers.map fun q ↦ (q.1 • x, q.2), ?_, ?_⟩
  · have hsum_eq :
        ((centers.map fun q ↦ (q.1 • x, q.2)).map fun p ↦
          orbitMultiset (F (ℓ p.2 p.1)) p.1).sum =
        (((centers.map tileFinset).map Finset.val).sum).map (· • x) := by
      rw [multiset_map_list_sum, List.map_map, List.map_map, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun q _ ↦ (horbit_eq q).symm)
    exact hsum_eq ▸ hmap_le
  · have hcard_eq :
        (((centers.map fun q ↦ (q.1 • x, q.2)).map fun p ↦
          orbitMultiset (F (ℓ p.2 p.1)) p.1).sum).card =
        (centers.map fun q ↦ (F (ℓ q.2 (q.1 • x))).card).sum := by
      rw [multiset_card_list_sum, List.map_map, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun q _ ↦ by simp [card_orbitMultiset])
    rwa [hcard_eq]

/-- Under a free action (`∀ g y, g • y = y → g = 1`), every `orbitMultiset S y` is duplicate-free
(`Nodup`). -/
theorem nodup_orbitMultiset_of_free {Γ X : Type*} [Group Γ] [MulAction Γ X]
    (hfree : ∀ (g : Γ) (y : X), g • y = y → g = 1) (S : Finset Γ) (y : X) :
    (orbitMultiset S y).Nodup := by
  have : IsCancelSMul Γ X := isCancelSMul_iff_eq_one_of_smul_eq.mpr hfree
  exact S.nodup.map fun _ _ h ↦ IsCancelSMul.right_cancel _ _ y h

/-- **Free-action set-level equivalence**: when the action of `Γ` on `X` is free, `IsTiledUpTo`
is equivalent to the existence of `tiles : List (X × ℕ)` such that the orbit subsets
$(F_{\ell_i(y)} \cdot y)$ are pairwise disjoint subsets of $T \cdot x$ whose union has cardinality
at least $(1 - \varepsilon)|T|$. -/
theorem isTiledUpTo_iff_disjoint_sets_of_free {Γ X : Type*} [Group Γ] [MulAction Γ X]
    (hfree : ∀ (g : Γ) (y : X), g • y = y → g = 1)
    (F : ℕ → Finset Γ) (ℓ : ℕ → X → ℕ) (ε : ℝ) (T : Finset Γ) (x : X) :
    IsTiledUpTo F ℓ ε T x ↔
      ∃ tiles : List (X × ℕ),
        (tiles.map fun p ↦ (F (ℓ p.2 p.1) : Set Γ) • ({p.1} : Set X)).Pairwise Disjoint ∧
        (∀ p ∈ tiles, (F (ℓ p.2 p.1) : Set Γ) • ({p.1} : Set X) ⊆
          (T : Set Γ) • ({x} : Set X)) ∧
        (1 - ε) * (T.card : ℝ) ≤
          ((⋃ p ∈ tiles, (F (ℓ p.2 p.1) : Set Γ) • ({p.1} : Set X)).ncard : ℝ) := by
  classical
  have _ : IsCancelSMul Γ X := isCancelSMul_iff_eq_one_of_smul_eq.mpr hfree
  let orbFinset (S : Finset Γ) (y : X) : Finset X :=
    ⟨orbitMultiset S y, nodup_orbitMultiset_of_free hfree S y⟩
  have hcoe_orb : ∀ (S : Finset Γ) (y : X),
      (orbFinset S y : Set X) = (S : Set Γ) • ({y} : Set X) := fun S y ↦ by
    ext z
    simp only [orbFinset, Finset.mem_coe, Finset.mem_mk, mem_orbitMultiset]
    exact ⟨fun ⟨g, hg, h⟩ ↦ ⟨g, hg, y, rfl, h⟩,
      fun ⟨g, hg, _, hy, h⟩ ↦ ⟨g, hg, (Set.mem_singleton_iff.mp hy) ▸ h⟩⟩
  have hmem_union : ∀ (tiles : List (X × ℕ)) (z : X),
      z ∈ (tiles.map fun p ↦ orbitMultiset (F (ℓ p.2 p.1)) p.1).sum ↔
        z ∈ ⋃ p ∈ tiles, (F (ℓ p.2 p.1) : Set Γ) • ({p.1} : Set X) := fun tiles z ↦ by
    rw [mem_multiset_list_sum, Set.mem_iUnion₂]
    refine ⟨?_, ?_⟩
    · rintro ⟨M, hM, hzM⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hM
      refine ⟨p, hp, ?_⟩
      rw [← hcoe_orb]
      exact hzM
    · rintro ⟨p, hp, hzp⟩
      rw [← hcoe_orb] at hzp
      exact ⟨orbitMultiset (F (ℓ p.2 p.1)) p.1, List.mem_map_of_mem hp, hzp⟩
  constructor
  · rintro ⟨tiles, hle, hcard⟩
    have hnodup_sum : ((tiles.map fun p ↦ orbitMultiset (F (ℓ p.2 p.1)) p.1).sum).Nodup :=
      Multiset.nodup_of_le hle (nodup_orbitMultiset_of_free hfree T x)
    have hdisj : (tiles.map fun p ↦
        (F (ℓ p.2 p.1) : Set Γ) • ({p.1} : Set X)).Pairwise Disjoint := by
      have hpw_multiset : (tiles.map fun p ↦
          orbitMultiset (F (ℓ p.2 p.1)) p.1).Pairwise Disjoint := by
        generalize tiles.map (fun p ↦ orbitMultiset (F (ℓ p.2 p.1)) p.1) = L at hnodup_sum
        induction L with
        | nil => exact List.Pairwise.nil
        | cons M tl ih =>
          rw [List.sum_cons, Multiset.nodup_add] at hnodup_sum
          refine List.pairwise_cons.mpr
            ⟨fun N hN ↦ Multiset.disjoint_left.mpr ?_, ih hnodup_sum.2.1⟩
          intro a haM haN
          exact Multiset.disjoint_left.mp hnodup_sum.2.2 haM
            (Multiset.mem_of_le (list_le_sum_of_mem hN) haN)
      rw [List.pairwise_map] at hpw_multiset ⊢
      refine hpw_multiset.imp fun {p₁ p₂} h ↦ Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
      rw [← hcoe_orb] at hz₁ hz₂
      exact Multiset.disjoint_left.mp h hz₁ hz₂
    have hsub : ∀ p ∈ tiles, (F (ℓ p.2 p.1) : Set Γ) • ({p.1} : Set X) ⊆
        (T : Set Γ) • ({x} : Set X) := fun p hp z hz ↦ by
      rw [← hcoe_orb] at hz ⊢
      exact Multiset.mem_of_le ((list_le_sum_of_mem (List.mem_map_of_mem hp)).trans hle) hz
    refine ⟨tiles, hdisj, hsub, hcard.trans ?_⟩
    let Ufin : Finset X := ⟨(tiles.map fun p ↦ orbitMultiset (F (ℓ p.2 p.1)) p.1).sum, hnodup_sum⟩
    have hUcoe : (Ufin : Set X) = ⋃ p ∈ tiles, (F (ℓ p.2 p.1) : Set Γ) • ({p.1} : Set X) :=
      Set.ext fun z ↦ hmem_union tiles z
    rw [← hUcoe, Set.ncard_coe_finset]
    rfl
  · rintro ⟨tiles, hdisj, hsub, hcard⟩
    have hdisj_fin : (tiles.map fun p ↦ orbFinset (F (ℓ p.2 p.1)) p.1).Pairwise Disjoint :=
      (List.pairwise_map.mp hdisj).imp (fun {p₁ p₂} h ↦ by
        rwa [← Finset.disjoint_coe, hcoe_orb, hcoe_orb]) |> List.pairwise_map.mpr
    have hsub_fin : ∀ S ∈ tiles.map (fun p ↦ orbFinset (F (ℓ p.2 p.1)) p.1),
        S ⊆ orbFinset T x := fun S hS ↦ by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hS
      rw [← Finset.coe_subset, hcoe_orb, hcoe_orb]
      exact hsub p hp
    have hval_le : ((tiles.map fun p ↦ orbitMultiset (F (ℓ p.2 p.1)) p.1)).sum ≤
        orbitMultiset T x := by
      have h := multiset_sum_val_le_of_pairwise_disjoint hdisj_fin hsub_fin
      rwa [List.map_map] at h
    refine ⟨tiles, hval_le, hcard.trans ?_⟩
    have hnodup_sum : ((tiles.map fun p ↦ orbitMultiset (F (ℓ p.2 p.1)) p.1).sum).Nodup :=
      Multiset.nodup_of_le hval_le (nodup_orbitMultiset_of_free hfree T x)
    let Ufin : Finset X := ⟨(tiles.map fun p ↦ orbitMultiset (F (ℓ p.2 p.1)) p.1).sum, hnodup_sum⟩
    have hUcoe : (Ufin : Set X) = ⋃ p ∈ tiles, (F (ℓ p.2 p.1) : Set Γ) • ({p.1} : Set X) :=
      Set.ext fun z ↦ hmem_union tiles z
    rw [← hUcoe, Set.ncard_coe_finset]
    rfl

/-- **The Tiling Property**: an action of a group $\Gamma$ on a measure space $(X, \mu)$ has the
tiling property along a sequence $F : \mathbb{N} \to \mathrm{Finset}\,\Gamma$ if for every
pointwise strictly increasing sequence of measurable functions $\ell_n : X \to \mathbb{N}$, every
$\varepsilon > 0$, and every finite subset $K \subseteq \Gamma$, there exist a nonempty finite
subset $T \subseteq \Gamma$ with $|K| \le |T|$ and a measurable set $Z \subseteq X$ with
$\mu(Z) \ge 1 - \varepsilon$ such that every $x \in Z$ satisfies `IsTiledUpTo F ℓ ε T x`. -/
def HasTilingProperty {Γ X : Type*} [Group Γ] [MeasurableSpace X] [MulAction Γ X]
    (μ : Measure X) (F : ℕ → Finset Γ) : Prop :=
  ∀ (ℓ : ℕ → X → ℕ), (∀ n, Measurable (ℓ n)) → (∀ x, StrictMono (fun n ↦ ℓ n x)) →
    ∀ ε : ℝ, 0 < ε → ∀ K : Finset Γ,
      ∃ (T : Finset Γ) (Z : Set X),
        T.Nonempty ∧ K.card ≤ T.card ∧ MeasurableSet Z ∧ 1 - ε ≤ μ.real Z ∧
        ∀ x ∈ Z, IsTiledUpTo F ℓ ε T x

/-- Definitional characterization of `HasTilingProperty`. -/
theorem hasTilingProperty_def {Γ X : Type*} [Group Γ] [MeasurableSpace X] [MulAction Γ X]
    (μ : Measure X) (F : ℕ → Finset Γ) :
    HasTilingProperty μ F ↔
      ∀ (ℓ : ℕ → X → ℕ), (∀ n, Measurable (ℓ n)) → (∀ x, StrictMono (fun n ↦ ℓ n x)) →
        ∀ ε : ℝ, 0 < ε → ∀ K : Finset Γ,
          ∃ (T : Finset Γ) (Z : Set X),
            T.Nonempty ∧ K.card ≤ T.card ∧ MeasurableSet Z ∧ 1 - ε ≤ μ.real Z ∧
            ∀ x ∈ Z, IsTiledUpTo F ℓ ε T x := Iff.rfl

/-- Logical characterization of `HasTilingProperty`. -/
@[simp, grind =]
theorem hasTilingProperty_iff {Γ X : Type*} [Group Γ] [MeasurableSpace X] [MulAction Γ X]
    (μ : Measure X) (F : ℕ → Finset Γ) :
    HasTilingProperty μ F ↔
      ∀ (ℓ : ℕ → X → ℕ), (∀ n, Measurable (ℓ n)) → (∀ x, StrictMono (fun n ↦ ℓ n x)) →
        ∀ ε : ℝ, 0 < ε → ∀ K : Finset Γ,
          ∃ (T : Finset Γ) (Z : Set X),
            T.Nonempty ∧ K.card ≤ T.card ∧ MeasurableSet Z ∧ 1 - ε ≤ μ.real Z ∧
            ∀ x ∈ Z, IsTiledUpTo F ℓ ε T x := Iff.rfl

/-- On an infinite group $\Gamma$, `HasTilingProperty μ F` is equivalent to finding arbitrarily
large `T : Finset Γ` in the sense `∀ N : ℕ, ∃ T, T.Nonempty ∧ N ≤ T.card ∧ ...`. -/
theorem hasTilingProperty_iff_forall_nat_of_infinite {Γ X : Type*} [Group Γ] [Infinite Γ]
    [MeasurableSpace X] [MulAction Γ X] (μ : Measure X) (F : ℕ → Finset Γ) :
    HasTilingProperty μ F ↔
      ∀ (ℓ : ℕ → X → ℕ), (∀ n, Measurable (ℓ n)) → (∀ x, StrictMono (fun n ↦ ℓ n x)) →
        ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
          ∃ (T : Finset Γ) (Z : Set X),
            T.Nonempty ∧ N ≤ T.card ∧ MeasurableSet Z ∧ 1 - ε ≤ μ.real Z ∧
            ∀ x ∈ Z, IsTiledUpTo F ℓ ε T x :=
  ⟨fun h ℓ hmeas hmono ε hε N ↦
    let ⟨K, hK⟩ := Infinite.exists_subset_card_eq Γ N
    let ⟨T, Z, hTne, hKT, hZmeas, hZμ, hZtiled⟩ := h ℓ hmeas hmono ε hε K
    ⟨T, Z, hTne, hK ▸ hKT, hZmeas, hZμ, hZtiled⟩,
   fun h ℓ hmeas hmono ε hε K ↦ h ℓ hmeas hmono ε hε K.card⟩

end TilingProperty

end Papers.arxiv_1904_10031
