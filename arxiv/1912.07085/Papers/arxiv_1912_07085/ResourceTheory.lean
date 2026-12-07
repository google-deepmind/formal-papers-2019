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

public import PaperLib.Order.UpperLower.PowerdomainPreorder
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Algebra.Order.Quantale
public import Mathlib.Data.EReal.Basic

/-!
# Universally Combinable Resource Theories and Order-Theoretic Preliminaries

Formalization of Section 2 (`sections/General_Resource_Theories.tex`) of Gonda and Spekkens,
*Monotones in General Resource Theories* (`arXiv:1912.07085v3`):

1. **Universally combinable resource theories (`UniversallyCombinableResourceTheory`)**:
   a carrier type `R`, a subset of free resources `free : Set R`, a binary combination operation
   `comb : Set R → Set R → Set R` (`⊠`), and a neutral set `neutral : Set R` (`0 ⊆ free`)
   making `(Set R, comb, neutral)` a commutative unital quantale with submonoid on subsets of
   `free` (Definition 4).
2. **Resource conversion preorder (`convGe`, `setConvGe`, `Res`)**: `r ⪰ s` (`RT.convGe r s`)
   defined by `s ∈ RT.comb RT.free {r}` induces a `Preorder` on `R` (`RT.preorder`, carried by
   `RT.Res`), and `S ⪰ T` (`RT.setConvGe S T`, `T ⊆ RT.comb RT.free S`) is compatible with `comb`
   (`comb_setConvGe_right`, Lemma 5).
3. **Resource monotones and the Broad Scheme (`ResourceMonotone`, `broadScheme_pullback`)**:
   order-preserving maps `(R, ⪰) → (EReal, ≥)` (`Monotone` on `RT.Res`) and pullback composition
   `σ₂ ∘ σ₁` (Broad Scheme, Eq. (18)).
4. **Downward and upward closed sets, free image, and free preimage**: `freeImage` (`↓`) and
   `freePreimage` (`↑`) valued in `LowerSet RT.Res` and `UpperSet RT.Res`, closure
   characterizations `isDownwardClosed_iff_comb_free_eq`,
   `exists_comb_free_iff_isDownwardClosed`, and preimages of downward closed sets
   (Example 14).
5. **Concrete commutative-monoid instantiation (`monoidResourceTheory`)**: non-vacuity witness
   realizing any commutative monoid `M` with submonoid `F` as a universally combinable resource
   theory.

## Main declarations

- `UniversallyCombinableResourceTheory`: abstract resource theory structure (Definition 4).
- `UniversallyCombinableResourceTheory.Res`, `UniversallyCombinableResourceTheory.convGe`,
  `UniversallyCombinableResourceTheory.setConvGe`, `UniversallyCombinableResourceTheory.preorder`,
  `UniversallyCombinableResourceTheory.comb_setConvGe_right`: resource conversion preorders and
  compatibility of `⊠` with `⪰` (Lemma 5).
- `UniversallyCombinableResourceTheory.ResourceMonotone`,
  `UniversallyCombinableResourceTheory.broadScheme_pullback`: resource monotones and the Broad
  Scheme (Eq. (18)).
- `UniversallyCombinableResourceTheory.freeImage`,
  `UniversallyCombinableResourceTheory.freePreimage`,
  `UniversallyCombinableResourceTheory.freeImageSet`,
  `UniversallyCombinableResourceTheory.freePreimageSet`,
  `UniversallyCombinableResourceTheory.isDownwardClosed_iff_comb_free_eq`: downward/upward closed
  sets and free image/preimage maps (Definition 15, Eq. (24)).
- `monoidResourceTheory`: commutative-monoid instantiation witnessing non-vacuity.

## Source correspondence

- `sections/General_Resource_Theories.tex`:
  - Definition 4: `UniversallyCombinableResourceTheory`
  - Eq. (2): `comb_eq_biUnion`
  - Eq. (5) and Section 2 (`R_free ⊠ R_free = R_free`): `comb_free_eq_self`
  - Eqs. (6)–(7): `convGe`, `setConvGe`, `preorder`, `Res`
  - Lemma 5: `comb_setConvGe_right`
  - Definition 10, Definition 11 (Eq. (15)), Broad Scheme (Eq. (18)):
    `ResourceMonotone`, `resourceMonotone_iff_monotone`, `broadScheme_pullback`
  - Example 14, Definition 15 (Eqs. (22)–(24)): `isDownwardClosed_iff_comb_free_eq`,
    `exists_comb_free_iff_isDownwardClosed`, `freeImage`, `freePreimage`, `freeImageSet`,
    `freePreimageSet`, `isDownwardClosed_preimage_of_monotone`
-/

public section

open Order Set

namespace Papers.arxiv_1912_07085

/-- A universally combinable resource theory `(R_free, R, ⊠)` (Definition 4):
a set of resources `R` (represented as a type), a subset `free ⊆ R` of free resources, a binary
combination operation `comb : Set R → Set R → Set R` (`⊠`), and a neutral set `neutral : Set R`
(`0 ⊆ free`) such that `(Set R, comb, neutral)` is a commutative monoid with submonoid on subsets of
`free` and `comb` distributes over arbitrary unions. -/
structure UniversallyCombinableResourceTheory (R : Type*) where
  /-- Subset of free resources `R_free ⊆ R`. -/
  free : Set R
  /-- Universal combination `S ⊠ T` of sets of resources. -/
  comb : Set R → Set R → Set R
  /-- Neutral set of resources `0 ∈ 𝒫(R)`. -/
  neutral : Set R
  /-- Neutral resources are free (`0 ⊆ R_free`). -/
  neutral_subset_free : neutral ⊆ free
  /-- Universal combination is commutative (`S ⊠ T = T ⊠ S`). -/
  comb_comm : ∀ S T : Set R, comb S T = comb T S
  /-- Universal combination is associative (`(S ⊠ T) ⊠ U = S ⊠ (T ⊠ U)`). -/
  comb_assoc : ∀ S T U : Set R, comb (comb S T) U = comb S (comb T U)
  /-- Left unit law (`0 ⊠ S = S`). -/
  neutral_comb : ∀ S : Set R, comb neutral S = S
  /-- Free resources are closed under universal combination (`R_free ⊠ R_free ⊆ R_free`). -/
  free_comb_free_subset : comb free free ⊆ free
  /-- Distributivity over unions (`S ⊠ T = ⋃ s ∈ S, ⋃ t ∈ T, {s} ⊠ {t}`). -/
  comb_eq_biUnion : ∀ S T : Set R, comb S T = ⋃ s ∈ S, ⋃ t ∈ T, comb {s} {t}

namespace UniversallyCombinableResourceTheory

section BasicAlgebra

variable {R : Type*} (RT : UniversallyCombinableResourceTheory R)

lemma mem_comb_iff {S T : Set R} {x : R} :
    x ∈ RT.comb S T ↔ ∃ s ∈ S, ∃ t ∈ T, x ∈ RT.comb {s} {t} := by
  rw [RT.comb_eq_biUnion]
  simp only [mem_iUnion, exists_prop]

@[simp]
lemma comb_neutral (S : Set R) : RT.comb S RT.neutral = S := by
  rw [RT.comb_comm, RT.neutral_comb]

@[simp]
lemma empty_comb (S : Set R) : RT.comb ∅ S = ∅ := by
  ext x
  rw [RT.mem_comb_iff]
  simp

@[simp]
lemma comb_empty (S : Set R) : RT.comb S ∅ = ∅ := by
  rw [RT.comb_comm, RT.empty_comb]

/-- Universal combination is monotone with respect to subset inclusion in both arguments. -/
lemma comb_mono {S₁ S₂ T₁ T₂ : Set R} (hS : S₁ ⊆ S₂) (hT : T₁ ⊆ T₂) :
    RT.comb S₁ T₁ ⊆ RT.comb S₂ T₂ := by
  intro x hx
  rw [RT.mem_comb_iff] at hx ⊢
  rcases hx with ⟨s, hs, t, ht, hxt⟩
  exact ⟨s, hS hs, t, hT ht, hxt⟩

/-- Combining any two subsets of `free` remains inside `free`. -/
lemma comb_subset_free {S T : Set R} (hS : S ⊆ RT.free) (hT : T ⊆ RT.free) :
    RT.comb S T ⊆ RT.free :=
  (RT.comb_mono hS hT).trans RT.free_comb_free_subset

/-- Idempotence of the free set under universal combination (`R_free ⊠ R_free = R_free`). -/
@[simp]
lemma comb_free_eq_self : RT.comb RT.free RT.free = RT.free := by
  apply Subset.antisymm RT.free_comb_free_subset
  calc
    RT.free = RT.comb RT.neutral RT.free := (RT.neutral_comb RT.free).symm
    _ ⊆ RT.comb RT.free RT.free := RT.comb_mono RT.neutral_subset_free Subset.rfl

lemma comb_iUnion_left {ι : Sort*} (S : ι → Set R) (T : Set R) :
    RT.comb (⋃ i, S i) T = ⋃ i, RT.comb (S i) T := by
  ext x
  rw [RT.mem_comb_iff]
  simp only [mem_iUnion]
  constructor
  · rintro ⟨s, ⟨i, hs⟩, t, ht, hxt⟩
    refine ⟨i, ?_⟩
    rw [RT.mem_comb_iff]
    exact ⟨s, hs, t, ht, hxt⟩
  · rintro ⟨i, hxi⟩
    rw [RT.mem_comb_iff] at hxi
    rcases hxi with ⟨s, hs, t, ht, hxt⟩
    exact ⟨s, ⟨i, hs⟩, t, ht, hxt⟩

lemma comb_iUnion_right {ι : Sort*} (S : Set R) (T : ι → Set R) :
    RT.comb S (⋃ i, T i) = ⋃ i, RT.comb S (T i) := by
  rw [RT.comb_comm, RT.comb_iUnion_left]
  simp_rw [RT.comb_comm]

lemma comb_sUnion_left (𝒜 : Set (Set R)) (T : Set R) :
    RT.comb (⋃₀ 𝒜) T = ⋃ S ∈ 𝒜, RT.comb S T := by
  ext x
  simp only [sUnion_eq_iUnion, RT.comb_iUnion_left, mem_iUnion, exists_prop, Subtype.exists]

lemma comb_sUnion_right (S : Set R) (ℬ : Set (Set R)) :
    RT.comb S (⋃₀ ℬ) = ⋃ T ∈ ℬ, RT.comb S T := by
  rw [RT.comb_comm, RT.comb_sUnion_left]
  simp_rw [RT.comb_comm]

lemma comb_union_left (S₁ S₂ T : Set R) :
    RT.comb (S₁ ∪ S₂) T = RT.comb S₁ T ∪ RT.comb S₂ T := by
  ext x
  rw [mem_union, RT.mem_comb_iff, RT.mem_comb_iff, RT.mem_comb_iff]
  simp only [mem_union]
  constructor
  · rintro ⟨s, hs | hs, t, ht, hxt⟩
    · exact Or.inl ⟨s, hs, t, ht, hxt⟩
    · exact Or.inr ⟨s, hs, t, ht, hxt⟩
  · rintro (⟨s, hs, t, ht, hxt⟩ | ⟨s, hs, t, ht, hxt⟩)
    · exact ⟨s, Or.inl hs, t, ht, hxt⟩
    · exact ⟨s, Or.inr hs, t, ht, hxt⟩

lemma comb_union_right (S T₁ T₂ : Set R) :
    RT.comb S (T₁ ∪ T₂) = RT.comb S T₁ ∪ RT.comb S T₂ := by
  rw [RT.comb_comm, RT.comb_union_left, RT.comb_comm S T₁, RT.comb_comm S T₂]

/-- `Set R` equipped with `RT.comb` and `RT.neutral` forms a `CommMonoid`. -/
@[instance_reducible]
def setCommMonoid : CommMonoid (Set R) where
  mul := RT.comb
  mul_assoc := RT.comb_assoc
  one := RT.neutral
  one_mul := RT.neutral_comb
  mul_one := RT.comb_neutral
  mul_comm := RT.comb_comm

/-- Subsets of `RT.free` form a `Submonoid` of `(Set R, RT.comb, RT.neutral)`. -/
def freeSubmonoid : let _ := RT.setCommMonoid; Submonoid (Set R) :=
  let _ := RT.setCommMonoid
  { carrier := {S : Set R | S ⊆ RT.free}
    mul_mem' := fun hS hT ↦ RT.comb_subset_free hS hT
    one_mem' := RT.neutral_subset_free }

/-- `(Set R, RT.comb)` forms a unital commutative quantale (`IsQuantale`). -/
lemma setIsQuantale : let _ := RT.setCommMonoid; IsQuantale (Set R) :=
  let _ := RT.setCommMonoid
  { mul_sSup_distrib := fun S ℬ ↦ by
      change RT.comb S (⋃₀ ℬ) = ⨆ T ∈ ℬ, RT.comb S T
      rw [RT.comb_sUnion_right]
      simp only [iSup_eq_iUnion]
    sSup_mul_distrib := fun 𝒜 T ↦ by
      change RT.comb (⋃₀ 𝒜) T = ⨆ S ∈ 𝒜, RT.comb S T
      rw [RT.comb_sUnion_left]
      simp only [iSup_eq_iUnion] }

end BasicAlgebra

/-! ### Resource Conversion Preorders -/

section ResourceOrder

variable {R : Type*} (RT : UniversallyCombinableResourceTheory R)

/-- Resource conversion relation `r ⪰ s`: resource `r` can be converted to `s` via combination
with free resources (`s ∈ R_free ⊠ {r}`, Eq. (6)). -/
def convGe (r s : R) : Prop :=
  s ∈ RT.comb RT.free {r}

/-- Definitional unfolding of `convGe`. -/
lemma convGe_def (r s : R) : RT.convGe r s ↔ s ∈ RT.comb RT.free {r} :=
  Iff.rfl

/-- Set conversion relation `S ⪰ T`: every element of `T` can be obtained by combining free
resources with elements of `S` (`T ⊆ R_free ⊠ S`, Eq. (7)). -/
def setConvGe (S T : Set R) : Prop :=
  T ⊆ RT.comb RT.free S

/-- Definitional unfolding of `setConvGe`. -/
lemma setConvGe_def (S T : Set R) : RT.setConvGe S T ↔ T ⊆ RT.comb RT.free S :=
  Iff.rfl

lemma convGe_refl (r : R) : RT.convGe r r := by
  rw [convGe_def]
  have hr : r ∈ RT.comb RT.neutral {r} := by
    rw [RT.neutral_comb]
    exact mem_singleton r
  exact RT.comb_mono RT.neutral_subset_free Subset.rfl hr

lemma convGe_trans {r s t : R} (hrs : RT.convGe r s) (hst : RT.convGe s t) :
    RT.convGe r t := by
  rw [convGe_def] at hrs hst ⊢
  have hsub : RT.comb RT.free {s} ⊆ RT.comb RT.free (RT.comb RT.free {r}) :=
    RT.comb_mono Subset.rfl (singleton_subset_iff.mpr hrs)
  have hmem := hsub hst
  rwa [← RT.comb_assoc, RT.comb_free_eq_self] at hmem

/-- Preorder on `R` induced by free resource convertibility, where `s ≤ r` means `RT.convGe r s`
(`r` is at least as valuable a resource as `s`). -/
@[instance_reducible]
def preorder : Preorder R where
  le s r := RT.convGe r s
  le_refl := RT.convGe_refl
  le_trans _ _ _ hst hrs := RT.convGe_trans hrs hst

/-- Wrapper carrying the resource conversion preorder induced by `RT`. -/
@[ext]
structure Res {R : Type*} (RT : UniversallyCombinableResourceTheory R) where
  /-- Underlying resource element in `R`. -/
  val : R

/-- Equivalence between `R` and `RT.Res`. -/
@[expose]
def toRes {R : Type*} (RT : UniversallyCombinableResourceTheory R) : R ≃ RT.Res where
  toFun := Res.mk
  invFun := Res.val
  left_inv _ := rfl
  right_inv _ := rfl

instance instPreorderRes : Preorder RT.Res where
  le s r := RT.convGe r.val s.val
  le_refl s := RT.convGe_refl s.val
  le_trans _ _ _ hst hrs := RT.convGe_trans hrs hst

@[simp]
lemma toRes_apply (r : R) : RT.toRes r = ⟨r⟩ :=
  rfl

@[simp]
lemma toRes_symm_apply (x : RT.Res) : RT.toRes.symm x = x.val :=
  rfl

@[simp]
lemma res_le_iff (x y : RT.Res) : x ≤ y ↔ RT.convGe y.val x.val :=
  Iff.rfl

lemma setConvGe_refl (S : Set R) : RT.setConvGe S S := by
  rw [setConvGe_def]
  calc
    S = RT.comb RT.neutral S := (RT.neutral_comb S).symm
    _ ⊆ RT.comb RT.free S := RT.comb_mono RT.neutral_subset_free Subset.rfl

lemma setConvGe_trans {S T U : Set R} (hST : RT.setConvGe S T) (hTU : RT.setConvGe T U) :
    RT.setConvGe S U := by
  rw [setConvGe_def] at hST hTU ⊢
  calc
    U ⊆ RT.comb RT.free T := hTU
    _ ⊆ RT.comb RT.free (RT.comb RT.free S) := RT.comb_mono Subset.rfl hST
    _ = RT.comb (RT.comb RT.free RT.free) S := (RT.comb_assoc _ _ _).symm
    _ = RT.comb RT.free S := by rw [RT.comb_free_eq_self]

@[simp]
lemma setConvGe_singleton_iff (r s : R) :
    RT.setConvGe {r} {s} ↔ RT.convGe r s :=
  singleton_subset_iff

/-- Set conversion `S ⪰ T` coincides with enhancement domination `EnhGe S T` on `RT.Res`
(Lemma 29). -/
theorem setConvGe_iff_enhGe (S T : Set R) :
    RT.setConvGe S T ↔ EnhGe (RT.toRes '' S) (RT.toRes '' T) := by
  rw [setConvGe_def, enhGe_def]
  constructor
  · intro h _ ht
    rcases ht with ⟨t, ht, rfl⟩
    have hmem : t ∈ RT.comb RT.free S := h ht
    rw [RT.mem_comb_iff] at hmem
    rcases hmem with ⟨x, hx, s, hs, htx⟩
    refine ⟨RT.toRes s, mem_image_of_mem _ hs, ?_⟩
    rw [toRes_apply, toRes_apply, res_le_iff, convGe_def, RT.mem_comb_iff]
    exact ⟨x, hx, s, mem_singleton s, htx⟩
  · intro h t ht
    obtain ⟨_, ⟨s, hs, rfl⟩, hts⟩ := h (mem_image_of_mem _ ht)
    rw [toRes_apply, toRes_apply, res_le_iff, convGe_def] at hts
    exact RT.comb_mono Subset.rfl (singleton_subset_iff.mpr hs) hts

/-- **Compatibility of `⊠` and `⪰`** (Lemma 5): if `S ⪰ T`, then `S ⊠ U ⪰ T ⊠ U` for any
subset `U ⊆ R`. -/
theorem comb_setConvGe_right {S T : Set R} (hST : RT.setConvGe S T) (U : Set R) :
    RT.setConvGe (RT.comb S U) (RT.comb T U) := by
  rw [setConvGe_def] at hST ⊢
  calc
    RT.comb T U ⊆ RT.comb (RT.comb RT.free S) U := RT.comb_mono hST Subset.rfl
    _ = RT.comb RT.free (RT.comb S U) := RT.comb_assoc RT.free S U

/-- Left compatibility of `⊠` and `⪰`: if `S ⪰ T`, then `U ⊠ S ⪰ U ⊠ T`. -/
theorem comb_setConvGe_left (U : Set R) {S T : Set R} (hST : RT.setConvGe S T) :
    RT.setConvGe (RT.comb U S) (RT.comb U T) := by
  rw [RT.comb_comm U S, RT.comb_comm U T]
  exact RT.comb_setConvGe_right hST U

/-- Resource equivalence `r ~ s`: mutual free convertibility `r ⪰ s` and `s ⪰ r`. -/
def convEquiv (r s : R) : Prop :=
  RT.convGe r s ∧ RT.convGe s r

lemma convEquiv_iff_antisymmRel (r s : R) :
    RT.convEquiv r s ↔ AntisymmRel (· ≤ ·) (RT.toRes r) (RT.toRes s) :=
  and_comm

/-! ### Resource Monotones and the Broad Scheme -/

/-- An order-preserving map between preordered sets (Definition 10): `a₁ ≤ a₂ → M a₁ ≤ M a₂`. -/
abbrev OrderPreserving {A B : Type*} [Preorder A] [Preorder B] (M : A → B) : Prop :=
  Monotone M

/-- A resource monotone (Definition 11, Eq. (15)) is an extended-real-valued function
`M : R → EReal` satisfying `r ⪰ s → M s ≤ M r`. -/
def ResourceMonotone (M : R → EReal) : Prop :=
  ∀ ⦃r s : R⦄, RT.convGe r s → M s ≤ M r

/-- `RT.ResourceMonotone M` coincides with `Monotone (fun x : RT.Res ↦ M x.val)`. -/
theorem resourceMonotone_iff_monotone (M : R → EReal) :
    RT.ResourceMonotone M ↔ Monotone (fun x : RT.Res ↦ M x.val) :=
  ⟨fun h _ _ hle ↦ h hle, fun h _ _ hrs ↦ h hrs⟩

/-- **Broad Scheme** (Eq. (18)): pulling back a root monotone `σ₂ : A → EReal`
along a mediating order-preserving map `σ₁ : (R, ⪰) → (A, ≤)` produces a resource monotone
`σ₂ ∘ σ₁`. -/
theorem broadScheme_pullback {A : Type*} [Preorder A] {σ₁ : R → A}
    (hσ₁ : ∀ ⦃r s : R⦄, RT.convGe r s → σ₁ s ≤ σ₁ r) {σ₂ : A → EReal} (hσ₂ : Monotone σ₂) :
    RT.ResourceMonotone (σ₂ ∘ σ₁) :=
  fun _ _ hrs ↦ hσ₂ (hσ₁ hrs)

/-! ### Downward and Upward Closed Sets, Free Image, and Free Preimage -/

/-- A subset `D ⊆ R` is downward closed with respect to `RT.preorder` (Definition 13). -/
def IsDownwardClosed (D : Set R) : Prop :=
  IsLowerSet (RT.toRes '' D)

/-- A subset `U ⊆ R` is upward closed with respect to `RT.preorder` (Definition 13). -/
def IsUpwardClosed (U : Set R) : Prop :=
  IsUpperSet (RT.toRes '' U)

/-- A subset `D ⊆ R` is downward closed if and only if `R_free ⊠ D = D`. -/
theorem isDownwardClosed_iff_comb_free_eq (D : Set R) :
    RT.IsDownwardClosed D ↔ RT.comb RT.free D = D where
  mp hD := by
    apply Subset.antisymm
    · intro x hx
      rw [RT.mem_comb_iff] at hx
      rcases hx with ⟨f, hf, d, hd, hxd⟩
      have hle : RT.toRes x ≤ RT.toRes d := by
        rw [toRes_apply, toRes_apply, res_le_iff, convGe_def, RT.mem_comb_iff]
        exact ⟨f, hf, d, mem_singleton d, hxd⟩
      rcases hD hle (mem_image_of_mem _ hd) with ⟨x', hx', hxx'⟩
      have hval : x' = x := congrArg Res.val hxx'
      exact hval ▸ hx'
    · exact RT.setConvGe_refl D
  mpr hEq := by
    rintro _ _ hle ⟨y, hy, rfl⟩
    rw [toRes_apply, res_le_iff, convGe_def] at hle
    refine ⟨_, ?_, rfl⟩
    rw [← hEq]
    exact RT.comb_mono Subset.rfl (singleton_subset_iff.mpr hy) hle

/-- Every downward closed set has the form `R_free ⊠ S` for some `S ⊆ R`. -/
theorem exists_comb_free_iff_isDownwardClosed (D : Set R) :
    RT.IsDownwardClosed D ↔ ∃ S : Set R, D = RT.comb RT.free S where
  mp hD := ⟨D, ((RT.isDownwardClosed_iff_comb_free_eq D).mp hD).symm⟩
  mpr := by
    rintro ⟨S, rfl⟩
    rw [RT.isDownwardClosed_iff_comb_free_eq, ← RT.comb_assoc, RT.comb_free_eq_self]

/-- The free image map `↓ : R → LowerSet RT.Res`, sending `r` to `{s | s ∈ R_free ⊠ {r}}`
(Definition 15, Eq. (22)). -/
def freeImage (r : R) : LowerSet RT.Res where
  carrier := {x : RT.Res | RT.convGe r x.val}
  lower' _ _ hst hs := RT.convGe_trans hs hst

/-- The free preimage map `↑ : R → UpperSet RT.Res`, sending `r` to `{s | r ∈ R_free ⊠ {s}}`
(Definition 15). -/
def freePreimage (r : R) : UpperSet RT.Res where
  carrier := {x : RT.Res | RT.convGe x.val r}
  upper' _ _ hst hs := RT.convGe_trans hst hs

@[simp]
lemma mem_freeImage_iff (r : R) (x : RT.Res) :
    x ∈ RT.freeImage r ↔ RT.convGe r x.val :=
  Iff.rfl

@[simp]
lemma mem_freePreimage_iff (r : R) (x : RT.Res) :
    x ∈ RT.freePreimage r ↔ RT.convGe x.val r :=
  Iff.rfl

lemma image_val_freeImage (r : R) :
    Res.val '' (RT.freeImage r : Set RT.Res) = RT.comb RT.free {r} := by
  ext s
  simp only [mem_image]
  constructor
  · rintro ⟨⟨x⟩, hx, rfl⟩
    exact hx
  · intro hs
    exact ⟨⟨s⟩, hs, rfl⟩

/-- Extension of `↓` to subsets: `↓(S) = ⋃ s ∈ S, ↓(s)` (Eq. (24)). -/
def freeImageSet (S : Set R) : Set R :=
  ⋃ s ∈ S, Res.val '' (RT.freeImage s : Set RT.Res)

/-- Extension of `↑` to subsets: `↑(S) = ⋃ s ∈ S, ↑(s)` (Eq. (24)). -/
def freePreimageSet (S : Set R) : Set R :=
  ⋃ s ∈ S, Res.val '' (RT.freePreimage s : Set RT.Res)

/-- `freeImageSet S` equals `R_free ⊠ S`. -/
theorem freeImageSet_eq_comb_free (S : Set R) :
    RT.freeImageSet S = RT.comb RT.free S := by
  ext x
  simp only [freeImageSet, image_val_freeImage, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨s, hs, hxs⟩
    exact RT.comb_mono Subset.rfl (singleton_subset_iff.mpr hs) hxs
  · intro hx
    rw [RT.mem_comb_iff] at hx
    rcases hx with ⟨f, hf, s, hs, hxs⟩
    refine ⟨s, hs, ?_⟩
    rw [RT.mem_comb_iff]
    exact ⟨f, hf, s, mem_singleton s, hxs⟩

/-- `toRes '' freeImageSet S` coincides with `lowerClosure (toRes '' S)`. -/
theorem image_freeImageSet_eq_lowerClosure (S : Set R) :
    RT.toRes '' RT.freeImageSet S = (lowerClosure (RT.toRes '' S) : Set RT.Res) := by
  ext ⟨x⟩
  simp only [freeImageSet, mem_image, mem_iUnion, exists_prop, toRes_apply, Res.mk.injEq,
    exists_eq_right]
  constructor
  · rintro ⟨s, hs, ⟨y, hy, rfl⟩⟩
    exact mem_lowerClosure.mpr ⟨⟨s⟩, ⟨s, hs, rfl⟩, hy⟩
  · intro hx
    obtain ⟨⟨s⟩, ⟨s', hs', hss'⟩, hy⟩ := mem_lowerClosure.mp hx
    cases hss'
    exact ⟨s, hs', ⟨⟨x⟩, hy, rfl⟩⟩

/-- `toRes '' freePreimageSet S` coincides with `upperClosure (toRes '' S)`. -/
theorem image_freePreimageSet_eq_upperClosure (S : Set R) :
    RT.toRes '' RT.freePreimageSet S = (upperClosure (RT.toRes '' S) : Set RT.Res) := by
  ext ⟨x⟩
  simp only [freePreimageSet, mem_image, mem_iUnion, exists_prop, toRes_apply, Res.mk.injEq,
    exists_eq_right]
  constructor
  · rintro ⟨s, hs, ⟨y, hy, rfl⟩⟩
    exact mem_upperClosure.mpr ⟨⟨s⟩, ⟨s, hs, rfl⟩, hy⟩
  · intro hx
    obtain ⟨⟨s⟩, ⟨s', hs', hss'⟩, hy⟩ := mem_upperClosure.mp hx
    cases hss'
    exact ⟨s, hs', ⟨⟨x⟩, hy, rfl⟩⟩

theorem isDownwardClosed_iff_freeImageSet_eq (D : Set R) :
    RT.IsDownwardClosed D ↔ RT.freeImageSet D = D := by
  rw [RT.isDownwardClosed_iff_comb_free_eq, RT.freeImageSet_eq_comb_free]

theorem isUpwardClosed_iff_freePreimageSet_eq (U : Set R) :
    RT.IsUpwardClosed U ↔ RT.freePreimageSet U = U := by
  constructor
  · intro hU
    have hEq := hU.upperClosure
    ext x
    constructor
    · intro hx
      have hx' : RT.toRes x ∈ (upperClosure (RT.toRes '' U) : Set RT.Res) := by
        rw [← RT.image_freePreimageSet_eq_upperClosure]
        exact mem_image_of_mem _ hx
      rw [hEq] at hx'
      rcases hx' with ⟨y, hy, hyx⟩
      have hval : y = x := congrArg Res.val hyx
      exact hval ▸ hy
    · intro hx
      exact mem_iUnion₂.mpr ⟨x, hx, ⟨⟨x⟩, RT.convGe_refl x, rfl⟩⟩
  · intro hEq
    have hCl : (upperClosure (RT.toRes '' U) : Set RT.Res) = RT.toRes '' U := by
      rw [← RT.image_freePreimageSet_eq_upperClosure, hEq]
    exact upperClosure_eq.mp hCl

/-- `freeImage : (R, ⪰) → (LowerSet RT.Res, ⊇)` is order-preserving (`Monotone` on `RT.Res`). -/
theorem freeImage_monotone :
    Monotone (fun x : RT.Res ↦ RT.freeImage x.val) := by
  intro _ _ hsr _ hxs
  exact RT.convGe_trans hsr hxs

/-- `freePreimage : (R, ⪰) → (UpperSet RT.Res, ⊆)` is order-preserving (`Monotone` on `RT.Res`,
since `UpperSet` is ordered by reverse inclusion). -/
theorem freePreimage_monotone :
    Monotone (fun x : RT.Res ↦ RT.freePreimage x.val) := by
  intro _ _ hsr _ hxr
  exact RT.convGe_trans hxr hsr

/-- Preimage of any downward closed set under an order-preserving map is downward closed
(Example 14, item 4). -/
theorem isDownwardClosed_preimage_of_monotone {A : Type*} [Preorder A] {φ : R → A}
    (hφ : ∀ ⦃r s : R⦄, RT.convGe r s → φ s ≤ φ r) {D : Set A} (hD : IsLowerSet D) :
    RT.IsDownwardClosed (φ ⁻¹' D) := by
  rintro _ _ hle ⟨r, hr, rfl⟩
  exact ⟨_, hD (hφ hle) hr, rfl⟩

/-- Sublevel sets `{r | M r ≤ c}` of any resource monotone `M` are downward closed
(Example 14, item 4). -/
theorem isDownwardClosed_sublevel {M : R → EReal} (hM : RT.ResourceMonotone M) (c : EReal) :
    RT.IsDownwardClosed {r : R | M r ≤ c} := by
  have hEq : {r : R | M r ≤ c} = M ⁻¹' Iic c := rfl
  rw [hEq]
  exact RT.isDownwardClosed_preimage_of_monotone hM (fun _ _ hle hr ↦ hle.trans hr)

end ResourceOrder

end UniversallyCombinableResourceTheory

/-! ### Concrete Non-Vacuity Instantiation -/

/-- Any commutative monoid `M` equipped with a submonoid `F` of free elements forms a universally
combinable resource theory with `S ⊠ T = {s * t | s ∈ S, t ∈ T}` and `neutral = {1}`. -/
def monoidResourceTheory {M : Type*} [CommMonoid M] (F : Submonoid M) :
    UniversallyCombinableResourceTheory M where
  free := (F : Set M)
  comb S T := {x : M | ∃ s ∈ S, ∃ t ∈ T, s * t = x}
  neutral := {1}
  neutral_subset_free := singleton_subset_iff.mpr F.one_mem
  comb_comm S T := by
    ext x
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨s, hs, t, ht, rfl⟩
      exact ⟨t, ht, s, hs, mul_comm t s⟩
    · rintro ⟨t, ht, s, hs, rfl⟩
      exact ⟨s, hs, t, ht, mul_comm s t⟩
  comb_assoc S T U := by
    ext x
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨s, hs, t, ht, rfl⟩, u, hu, rfl⟩
      exact ⟨s, hs, t * u, ⟨t, ht, u, hu, rfl⟩, (mul_assoc s t u).symm⟩
    · rintro ⟨s, hs, _, ⟨t, ht, u, hu, rfl⟩, rfl⟩
      exact ⟨s * t, ⟨s, hs, t, ht, rfl⟩, u, hu, mul_assoc s t u⟩
  neutral_comb S := by
    ext x
    simp
  free_comb_free_subset := by
    rintro x ⟨s, hs, t, ht, rfl⟩
    exact F.mul_mem hs ht
  comb_eq_biUnion S T := by
    ext x
    simp [eq_comm]

/-- Submonoid of `(ℕ, *)` generated by `2` (`{1} ∪ 2ℕ`). -/
private def natEvenMulSubmonoid : Submonoid ℕ where
  carrier := {n : ℕ | n = 1 ∨ 2 ∣ n}
  mul_mem' {a b} ha hb := by
    rcases ha with rfl | ⟨k, rfl⟩
    · simpa using hb
    · exact Or.inr ⟨k * b, Nat.mul_assoc 2 k b⟩
  one_mem' := Or.inl rfl

/-- Non-vacuity witness on `(ℕ, *)` with free submonoid `{1} ∪ 2ℕ`: `2` converts freely to `4`
(`4 = 2 * 2`), while `2` does not convert freely to `3`. -/
example : (monoidResourceTheory natEvenMulSubmonoid).convGe 2 4 ∧
    ¬ (monoidResourceTheory natEvenMulSubmonoid).convGe 2 3 := by
  constructor
  · exact ⟨2, Or.inr ⟨1, rfl⟩, 2, rfl, rfl⟩
  · rintro ⟨f, hf, _, rfl, h⟩
    rcases hf with rfl | ⟨k, rfl⟩
    · omega
    · omega

end Papers.arxiv_1912_07085
