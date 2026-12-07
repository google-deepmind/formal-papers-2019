module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, "Direct spectra of Bishop
   spaces and their limits", Logical Methods in Computer Science 17(2:4), 2021, arXiv:1907.03273
   (v2), https://arxiv.org/abs/1907.03273 (DOI: https://doi.org/10.23638/LMCS-17(2:4)2021).
   Original paper copyright (c) 2019-2021 Iosif Petrakis, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/
public import PaperLib.Topology.TopologicalSpace.BishopSpace.Setoid

/-!
# Families of Subsets, Equivalence Structures, and Families of Equivalence Classes

This module formalizes Section 8 and the introductory quotient construction of Section 9
(`submission.tex`, lines 2909–2939) of Petrakis, *Direct spectra of Bishop spaces and their
limits* (`arXiv:1907.03273v4`, LMCS 17(2:4), 2021).

It develops set-indexed families of Bishop subsets (`BishopSubsetFamily`), family-of-subsets maps
(`BishopSubsetFamilyMap`) and equivalence (`BishopSubsetFamilyEquiv`, `BishopSubsetFamily.Equiv`),
sets of subsets (`BishopSubsetFamily.IsSetOfSubsets`, `BishopSubsetSet`) and their invariance under
family equivalence, the induced subset index set (`inducedSubsetIndex`) with its universal mapping
property, equivalence structures (`EquivStructure`), equivalence-preserving functions and embeddings
(`EquivPreservingFun`, `EquivPreservingFun.IsEmbedding`, `equivPreservingFunSet`), the canonical
family of equivalence classes (`EquivStructure.classFamily`), and the canonical equality-class
quotient `eqlQuot` used to construct direct limits.

## Main declarations

- `BishopSubsetFamily`, `BishopSubsetFamily.subset`, `BishopSubsetFamily.transport_comp`,
  `BishopSubsetFamily.subsetEquiv_of_rel`, `BishopSubsetFamily.obj_equiv_of_rel`,
  `constSubsetFamily`: set-indexed families of subsets of a Bishop set and constant families.
- `BishopSubsetFamilyMap`, `BishopSubsetFamilyMap.id`, `BishopSubsetFamilyMap.comp`,
  `BishopSubsetFamilyMap.isEmbedding_app`, `BishopSubsetFamilyMap.transport_comp_app`,
  `subsetFamilyMapSet`, `BishopSubsetFamilyEquiv`, `BishopSubsetFamily.Equiv`: morphisms and
  equivalence of families of subsets.
- `BishopSubsetFamily.IsSetOfSubsets`, `BishopSubsetSet`,
  `BishopSubsetFamily.isSetOfSubsets_of_equiv`: $I$-sets of subsets and invariance under
  equivalence of families of subsets.
- `InducedSubsetPoint`, `inducedSubsetIndex`, `inducedSubsetIndexMap`, `inducedSubsetFun`,
  `inducedSubsetFun_unique`, `inducedSubsetFun_converse`: the induced set of subsets
  $\lambda_0 I(X)$ and its two-way universal property.
- `EquivStructure`, `EquivStructure.setoid`, `IsEquivPreserving`,
  `isExtensional_isEquivPreserving`, `EquivPreservingFun`, `EquivPreservingFun.IsEmbedding`,
  `equivPreservingFunSet`: equivalence structures and $(R_X, S_Y)$-functions/embeddings.
- `EquivStructure.classFamily`, `EquivStructure.classFamily_rel_of_subsetEquiv`,
  `EquivStructure.classFamily_subsetEquiv_iff`, `eqlFamily`, `eqlFamily_isSetOfSubsets`,
  `eqlSubsetSet`: families of equivalence classes and the canonical $X$-set of equivalence classes
  $\mathrm{Eql}(X)$.
- `eqlQuot`, `eqlStar`, `eqlQuot_equiv_iff`, `eqlQuotEquiv`, `eqlFun`, `eqlFun_unique`,
  `eqlFun_converse`: the canonical quotient $\mathrm{eql}_0 X(X)$ and its universal property.

## Source correspondence

- `arXiv:1907.03273v4` (`submission.tex`, LMCS 17(2:4), 2021):
  - Definition 8.1: `BishopSubsetFamily`, `BishopSubsetFamily.subset`,
    `BishopSubsetFamily.transport_comp`, `BishopSubsetFamily.subsetEquiv_of_rel`,
    `BishopSubsetFamily.obj_equiv_of_rel`, `constSubsetFamily`. (The transport laws
    `transport_id` and `transport_comp` establish the corresponding $I$-family-of-sets axioms.)
  - Definition 8.2: `BishopSubsetFamilyMap`, `BishopSubsetFamilyMap.isEmbedding_app`,
    `BishopSubsetFamilyMap.transport_comp_app`, `subsetFamilyMapSet`, `BishopSubsetFamilyMap.comp`,
    `BishopSubsetFamilyMap.id`, `BishopSubsetFamilyEquiv`, `BishopSubsetFamily.Equiv`.
  - Definition 8.3: `BishopSubsetFamily.IsSetOfSubsets`, `BishopSubsetSet`.
  - Remark 8.4: `BishopSubsetFamily.isSetOfSubsets_of_equiv`.
  - Definition 8.5: `InducedSubsetPoint`, `inducedSubsetIndex`, `inducedSubsetIndexMap`.
  - Proposition 8.6: `inducedSubsetFun`, `inducedSubsetFun_comp`, `inducedSubsetFun_unique`,
    `inducedSubsetFun_spec`, `map_rel_of_inducedSubsetIndexMap_comm`,
    `bishopFunOfInducedSubsetFun`, `inducedSubsetFun_converse`.
  - Definition 8.7: `EquivStructure`, `IsEquivPreserving`, `isExtensional_isEquivPreserving`,
    `EquivPreservingFun`, `EquivPreservingFun.IsEmbedding`, `equivPreservingFunSet`,
    `equivPreservingFunSubset`.
  - Proposition 8.8: `EquivStructure.classFamily`,
    `EquivStructure.classFamily_rel_of_subsetEquiv`,
    `EquivStructure.classFamily_subsetEquiv_iff`.
  - Corollary 8.9: `EquivStructure.setoid`, `eqlFamily`, `eqlFamily_isSetOfSubsets`,
    `eqlSubsetSet`.
  - Section 9 (lines 2909–2939): `eqlQuot`, `eqlStar`, `eqlQuot_equiv_iff`, `eqlQuotEquiv`,
    `eqlFun`, `eqlFun_comp_eqlStar`, `eqlFun_unique`, `eqlFun_converse`.
-/

@[expose] public section

namespace Papers.arxiv_1907_03273

open PaperLib.Topology

/-! ### Families of Bishop Subsets (Definition 8.1) -/

/-- A *family of subsets* of a Bishop set `X` indexed by a Bishop set `I`: an assignment
`obj : I → BishopSet` together with embeddings `emb i : obj i ↪ X` and transport maps
`transport h : obj i → obj j` for `h : i ≈ j` that reduce to the identity on `Setoid.refl` and
commute with the embeddings into `X`. -/
structure BishopSubsetFamily.{v', u', w'} (I : BishopSet.{u'}) (X : BishopSet.{w'}) where
  /-- The underlying Bishop set assigned to each index `i : I`. -/
  obj : I → BishopSet.{v'}
  /-- The embedding Bishop function from `obj i` into the ambient Bishop set `X`. -/
  emb : ∀ i : I, BishopFun (obj i) X
  /-- Witness that each `emb i` reflects Bishop equality. -/
  isEmbedding_emb : ∀ i : I, (emb i).IsEmbedding
  /-- Transport Bishop function from `obj i` to `obj j` for `i ≈ j`. -/
  transport : ∀ ⦃i j : I⦄, i ≈ j → BishopFun (obj i) (obj j)
  /-- Transport along reflexivity is the identity Bishop function on `obj i`. -/
  transport_id : ∀ i : I, transport (Setoid.refl i) = BishopFun.id (obj i)
  /-- Left commutativity of transport with the ambient embeddings into `X`. -/
  comm_left : ∀ ⦃i j : I⦄ (h : i ≈ j), (emb j).comp (transport h) ≈ emb i
  /-- Right commutativity of transport with the ambient embeddings into `X`. -/
  comm_right : ∀ ⦃i j : I⦄ (h : i ≈ j), (emb i).comp (transport (Setoid.symm h)) ≈ emb j

/-- The totality $\mathrm{Set}(I, X)$ of `I`-sets of subsets of `X`. -/
@[ext]
structure BishopSubsetSet.{v', u', w'} (I : BishopSet.{u'}) (X : BishopSet.{w'}) where
  /-- The underlying `I`-family of subsets of `X`. -/
  toFamily : BishopSubsetFamily.{v', u', w'} I X
  /-- Witness that `toFamily` separates distinct indices up to subset equivalence. -/
  isSetOfSubsets : ∀ ⦃i j : I⦄,
    (⟨toFamily.obj i, toFamily.emb i, toFamily.isEmbedding_emb i⟩ : BishopSubset X).SubsetEquiv
      ⟨toFamily.obj j, toFamily.emb j, toFamily.isEmbedding_emb j⟩ → i ≈ j

section UniverseDecls

universe u v v₁ v₂ v₃ w t

namespace BishopSubsetFamily

section Basic

variable {I : BishopSet.{u}} {X : BishopSet.{w}}

/-- View the `i`-th member of `Λ` as a `BishopSubset` of `X`. -/
def subset (Λ : BishopSubsetFamily.{v, u, w} I X) (i : I) : BishopSubset.{v, w} X :=
  ⟨Λ.obj i, Λ.emb i, Λ.isEmbedding_emb i⟩

@[simp] lemma subset_carrier (Λ : BishopSubsetFamily.{v, u, w} I X) (i : I) :
    (Λ.subset i).carrier = Λ.obj i := rfl

@[simp] lemma subset_emb (Λ : BishopSubsetFamily.{v, u, w} I X) (i : I) :
    (Λ.subset i).emb = Λ.emb i := rfl

@[simp] lemma transport_refl (Λ : BishopSubsetFamily.{v, u, w} I X) (i : I) :
    Λ.transport (Setoid.refl i) = BishopFun.id (Λ.obj i) :=
  Λ.transport_id i

/-- Transport along any self-equivalence proof `h : i ≈ i` equals `BishopFun.id (Λ.obj i)`. -/
lemma transport_self (Λ : BishopSubsetFamily.{v, u, w} I X) {i : I} (h : i ≈ i) :
    Λ.transport h = BishopFun.id (Λ.obj i) :=
  Λ.transport_id i

/-- Evaluation of `Λ.transport (Setoid.refl i)` at `a : Λ.obj i`. -/
lemma transport_refl_apply (Λ : BishopSubsetFamily.{v, u, w} I X) (i : I)
    (a : Λ.obj i) : Λ.transport (Setoid.refl i) a = a := by
  simp

/-- Every transport map of a family of subsets is a Bishop embedding. -/
theorem transport_isEmbedding (Λ : BishopSubsetFamily.{v, u, w} I X)
    {i j : I} (h : i ≈ j) : (Λ.transport h).IsEmbedding := by
  intro a b hab
  exact Λ.isEmbedding_emb i <| Setoid.trans (Setoid.symm (Λ.comm_left h a))
    (Setoid.trans ((Λ.emb j).map_rel hab) (Λ.comm_left h b))

/-- Transport maps compose coherently up to pointwise Bishop equivalence, automatically from
the ambient embeddings into `X`. -/
theorem transport_comp (Λ : BishopSubsetFamily.{v, u, w} I X)
    {i j k : I} (h₁ : i ≈ j) (h₂ : j ≈ k) :
    (Λ.transport h₂).comp (Λ.transport h₁) ≈ Λ.transport (Setoid.trans h₁ h₂) := by
  intro a
  apply Λ.isEmbedding_emb k
  have hL : Λ.emb k ((Λ.transport h₂) ((Λ.transport h₁) a)) ≈ Λ.emb i a :=
    Setoid.trans (Λ.comm_left h₂ (Λ.transport h₁ a)) (Λ.comm_left h₁ a)
  have hR : Λ.emb k (Λ.transport (Setoid.trans h₁ h₂) a) ≈ Λ.emb i a :=
    Λ.comm_left (Setoid.trans h₁ h₂) a
  exact Setoid.trans hL (Setoid.symm hR)

/-- Transporting forward and then backward yields the identity up to Bishop equivalence. -/
theorem transport_left_inv (Λ : BishopSubsetFamily.{v, u, w} I X)
    {i j : I} (h : i ≈ j) :
    (Λ.transport (Setoid.symm h)).comp (Λ.transport h) ≈ BishopFun.id (Λ.obj i) := by
  intro a
  exact Setoid.trans (Λ.transport_comp h (Setoid.symm h) a)
    (by rw [Λ.transport_self])

/-- Transporting backward and then forward yields the identity up to Bishop equivalence. -/
theorem transport_right_inv (Λ : BishopSubsetFamily.{v, u, w} I X)
    {i j : I} (h : i ≈ j) :
    (Λ.transport h).comp (Λ.transport (Setoid.symm h)) ≈ BishopFun.id (Λ.obj j) :=
  Λ.transport_left_inv (Setoid.symm h)

/-- Transport maps for `h : i ≈ j` induce a `BishopEquiv` between `Λ.obj i` and `Λ.obj j`. -/
def transportEquiv (Λ : BishopSubsetFamily.{v, u, w} I X)
    {i j : I} (h : i ≈ j) : BishopEquiv (Λ.obj i) (Λ.obj j) where
  toFun := Λ.transport h
  invFun := Λ.transport (Setoid.symm h)
  left_inv := Λ.transport_left_inv h
  right_inv := Λ.transport_right_inv h

@[simp] lemma transportEquiv_toFun (Λ : BishopSubsetFamily.{v, u, w} I X)
    {i j : I} (h : i ≈ j) : (Λ.transportEquiv h).toFun = Λ.transport h := rfl

@[simp] lemma transportEquiv_invFun (Λ : BishopSubsetFamily.{v, u, w} I X)
    {i j : I} (h : i ≈ j) : (Λ.transportEquiv h).invFun = Λ.transport (Setoid.symm h) := rfl

/-- Equivalent indices in `I` yield equivalent Bishop subsets in $\mathcal{P}(X)$. -/
theorem subsetEquiv_of_rel (Λ : BishopSubsetFamily.{v, u, w} I X)
    {i j : I} (h : i ≈ j) : (Λ.subset i).SubsetEquiv (Λ.subset j) :=
  ⟨⟨Λ.transport h, Λ.comm_left h⟩, ⟨Λ.transport (Setoid.symm h), Λ.comm_right h⟩⟩

/-- Equivalent indices in `I` yield Bishop-isomorphic member sets. -/
theorem obj_equiv_of_rel (Λ : BishopSubsetFamily.{v, u, w} I X)
    {i j : I} (h : i ≈ j) : (Λ.obj i).Equiv (Λ.obj j) :=
  BishopSubset.equiv_of_subsetEquiv (Λ.subsetEquiv_of_rel h)

end Basic

end BishopSubsetFamily

/-- The *constant* `I`-family of subsets of `X` associated to a fixed Bishop subset `A`. -/
def constSubsetFamily (I : BishopSet.{u}) {X : BishopSet.{w}}
    (A : BishopSubset.{v, w} X) : BishopSubsetFamily.{v, u, w} I X where
  obj := fun _ ↦ A.carrier
  emb := fun _ ↦ A.emb
  isEmbedding_emb := fun _ ↦ A.isEmbedding_emb
  transport := fun _ _ _ ↦ BishopFun.id A.carrier
  transport_id := fun _ ↦ rfl
  comm_left := fun _ _ _ a ↦ Setoid.refl (A.emb a)
  comm_right := fun _ _ _ a ↦ Setoid.refl (A.emb a)

@[simp] lemma constSubsetFamily_obj (I : BishopSet.{u}) {X : BishopSet.{w}}
    (A : BishopSubset.{v, w} X) (i : I) :
    (constSubsetFamily I A).obj i = A.carrier := rfl

@[simp] lemma constSubsetFamily_emb (I : BishopSet.{u}) {X : BishopSet.{w}}
    (A : BishopSubset.{v, w} X) (i : I) :
    (constSubsetFamily I A).emb i = A.emb := rfl

@[simp] lemma constSubsetFamily_transport (I : BishopSet.{u}) {X : BishopSet.{w}}
    (A : BishopSubset.{v, w} X) {i j : I} (h : i ≈ j) :
    (constSubsetFamily I A).transport h = BishopFun.id A.carrier := rfl

/-! ### Morphisms and Equivalence of Families of Subsets (Definition 8.2) -/

/-- A *family of subsets-map* `Ψ : Λ ⇒ M` between two `I`-families of subsets of `X`: a family
of Bishop functions `app i : Λ.obj i → M.obj i` commuting with the ambient embeddings into `X`. -/
structure BishopSubsetFamilyMap {I : BishopSet.{u}} {X : BishopSet.{w}}
    (Λ : BishopSubsetFamily.{v₁, u, w} I X)
    (M : BishopSubsetFamily.{v₂, u, w} I X) where
  /-- Component Bishop function at each index `i : I`. -/
  app : ∀ i : I, BishopFun (Λ.obj i) (M.obj i)
  /-- Commutativity of each component with the ambient embeddings into `X`. -/
  comm : ∀ i : I, (M.emb i).comp (app i) ≈ Λ.emb i

namespace BishopSubsetFamilyMap

section Basic

variable {I : BishopSet.{u}} {X : BishopSet.{w}}
variable {Λ : BishopSubsetFamily.{v₁, u, w} I X}
variable {M : BishopSubsetFamily.{v₂, u, w} I X}
variable {N : BishopSubsetFamily.{v₃, u, w} I X}

/-- Coercion of a `BishopSubsetFamilyMap Λ M` to the dependent family of component Bishop
functions `∀ i : I, BishopFun (Λ.obj i) (M.obj i)`. -/
instance instDFunLike :
    DFunLike (BishopSubsetFamilyMap Λ M) I (fun i ↦ BishopFun (Λ.obj i) (M.obj i)) :=
  ⟨BishopSubsetFamilyMap.app, fun Φ Ψ h ↦ by cases Φ; cases Ψ; congr⟩

@[simp] lemma app_eq_coe (Ψ : BishopSubsetFamilyMap Λ M) : Ψ.app = ⇑Ψ := rfl

@[simp] lemma coe_mk (app : ∀ i : I, BishopFun (Λ.obj i) (M.obj i))
    (comm : ∀ i : I, (M.emb i).comp (app i) ≈ Λ.emb i) :
    ⇑(mk app comm) = app := rfl

/-- Extensionality for `BishopSubsetFamilyMap`: maps agreeing pointwise on every component are
equal. -/
@[ext] lemma ext {Φ Ψ : BishopSubsetFamilyMap Λ M} (h : ∀ i : I, Φ i = Ψ i) : Φ = Ψ :=
  DFunLike.ext Φ Ψ h

/-- Pointwise Bishop equivalence on `BishopSubsetFamilyMap Λ M`. -/
instance instSetoid : Setoid (BishopSubsetFamilyMap Λ M) :=
  ⟨fun Φ Ψ ↦ ∀ i : I, Φ i ≈ Ψ i,
    ⟨fun Φ i ↦ Setoid.refl (Φ i), fun h i ↦ Setoid.symm (h i),
      fun h₁ h₂ i ↦ Setoid.trans (h₁ i) (h₂ i)⟩⟩

@[simp] lemma equiv_iff {Φ Ψ : BishopSubsetFamilyMap Λ M} :
    Φ ≈ Ψ ↔ ∀ i : I, Φ i ≈ Ψ i := Iff.rfl

end Basic

end BishopSubsetFamilyMap

/-- The Bishop set $\mathrm{Map}_I(\Lambda(X), M(X))$ of family of subsets-maps from `Λ` to
`M` equipped with pointwise equivalence. -/
def subsetFamilyMapSet {I : BishopSet.{u}} {X : BishopSet.{w}}
    (Λ : BishopSubsetFamily.{v₁, u, w} I X)
    (M : BishopSubsetFamily.{v₂, u, w} I X) : BishopSet.{max u v₁ v₂} :=
  ⟨BishopSubsetFamilyMap Λ M, inferInstance⟩

/-- Elements of `subsetFamilyMapSet Λ M` coerce to dependent component functions. -/
instance instDFunLikeSubsetFamilyMapSet {I : BishopSet.{u}} {X : BishopSet.{w}}
    (Λ : BishopSubsetFamily.{v₁, u, w} I X)
    (M : BishopSubsetFamily.{v₂, u, w} I X) :
    DFunLike (subsetFamilyMapSet Λ M) I (fun i ↦ BishopFun (Λ.obj i) (M.obj i)) :=
  inferInstanceAs (DFunLike (BishopSubsetFamilyMap Λ M) I _)

@[simp] lemma subsetFamilyMapSet_equiv_iff {I : BishopSet.{u}} {X : BishopSet.{w}}
    {Λ : BishopSubsetFamily.{v₁, u, w} I X} {M : BishopSubsetFamily.{v₂, u, w} I X}
    {Φ Ψ : subsetFamilyMapSet Λ M} : Φ ≈ Ψ ↔ ∀ i : I, Φ i ≈ Ψ i := Iff.rfl

namespace BishopSubsetFamilyMap

section Basic

variable {I : BishopSet.{u}} {X : BishopSet.{w}}
variable {Λ : BishopSubsetFamily.{v₁, u, w} I X}
variable {M : BishopSubsetFamily.{v₂, u, w} I X}
variable {N : BishopSubsetFamily.{v₃, u, w} I X}

/-- Identity family of subsets-map on `Λ`. -/
def id (Λ : BishopSubsetFamily.{v₁, u, w} I X) : BishopSubsetFamilyMap Λ Λ where
  app i := BishopFun.id (Λ.obj i)
  comm i a := Setoid.refl (Λ.emb i a)

@[simp] lemma id_apply (Λ : BishopSubsetFamily.{v₁, u, w} I X) (i : I) :
    BishopSubsetFamilyMap.id Λ i = BishopFun.id (Λ.obj i) := rfl

/-- Composition of family of subsets-maps `Ξ : M ⇒ N` and `Ψ : Λ ⇒ M`. -/
def comp (Ξ : BishopSubsetFamilyMap M N) (Ψ : BishopSubsetFamilyMap Λ M) :
    BishopSubsetFamilyMap Λ N where
  app i := (Ξ i).comp (Ψ i)
  comm i a := Setoid.trans (Ξ.comm i (Ψ i a)) (Ψ.comm i a)

@[simp] lemma comp_apply (Ξ : BishopSubsetFamilyMap M N) (Ψ : BishopSubsetFamilyMap Λ M)
    (i : I) : Ξ.comp Ψ i = (Ξ i).comp (Ψ i) := rfl

@[simp] lemma id_comp (Ψ : BishopSubsetFamilyMap Λ M) :
    (BishopSubsetFamilyMap.id M).comp Ψ = Ψ := by
  ext i a
  rfl

@[simp] lemma comp_id (Ψ : BishopSubsetFamilyMap Λ M) :
    Ψ.comp (BishopSubsetFamilyMap.id Λ) = Ψ := by
  ext i a
  rfl

@[simp] lemma comp_assoc {K : BishopSubsetFamily.{v, u, w} I X}
    (Θ : BishopSubsetFamilyMap N K) (Ξ : BishopSubsetFamilyMap M N)
    (Ψ : BishopSubsetFamilyMap Λ M) :
    (Θ.comp Ξ).comp Ψ = Θ.comp (Ξ.comp Ψ) := by
  ext i a
  rfl

/-- Composition of family of subsets-maps respects pointwise Bishop equivalence. -/
lemma comp_congr {Ξ₁ Ξ₂ : BishopSubsetFamilyMap M N} {Ψ₁ Ψ₂ : BishopSubsetFamilyMap Λ M}
    (hΞ : Ξ₁ ≈ Ξ₂) (hΨ : Ψ₁ ≈ Ψ₂) : Ξ₁.comp Ψ₁ ≈ Ξ₂.comp Ψ₂ :=
  fun i ↦ BishopFun.comp_congr (hΞ i) (hΨ i)

/-- Every component `Ψ i : Λ.obj i → M.obj i` of a family of subsets-map is an embedding. -/
theorem isEmbedding_app (Ψ : BishopSubsetFamilyMap Λ M) (i : I) : (Ψ i).IsEmbedding := by
  intro a b hab
  exact Λ.isEmbedding_emb i <| Setoid.trans (Setoid.symm (Ψ.comm i a))
    (Setoid.trans ((M.emb i).map_rel hab) (Ψ.comm i b))

/-- Any family of subsets-map is automatically natural with respect to the transport maps of `Λ`
and `M`. -/
theorem transport_comp_app (Ψ : BishopSubsetFamilyMap Λ M) {i j : I} (h : i ≈ j) :
    (M.transport h).comp (Ψ i) ≈ (Ψ j).comp (Λ.transport h) := by
  intro a
  apply M.isEmbedding_emb j
  have hL : M.emb j (M.transport h (Ψ i a)) ≈ Λ.emb i a :=
    Setoid.trans (M.comm_left h (Ψ i a)) (Ψ.comm i a)
  have hR : M.emb j (Ψ j (Λ.transport h a)) ≈ Λ.emb i a :=
    Setoid.trans (Ψ.comm j (Λ.transport h a)) (Λ.comm_left h a)
  exact Setoid.trans hL (Setoid.symm hR)

end Basic

end BishopSubsetFamilyMap

/-- A *family of subsets isomorphism* between `Λ` and `M` consists of mutually inverse
family of subsets-maps up to pointwise Bishop equivalence. -/
structure BishopSubsetFamilyEquiv {I : BishopSet.{u}} {X : BishopSet.{w}}
    (Λ : BishopSubsetFamily.{v₁, u, w} I X)
    (M : BishopSubsetFamily.{v₂, u, w} I X) where
  /-- The forward family of subsets-map from `Λ` to `M`. -/
  toFun : BishopSubsetFamilyMap Λ M
  /-- The inverse family of subsets-map from `M` to `Λ`. -/
  invFun : BishopSubsetFamilyMap M Λ
  /-- Left-inverse witness up to pointwise Bishop equivalence. -/
  left_inv : invFun.comp toFun ≈ BishopSubsetFamilyMap.id Λ
  /-- Right-inverse witness up to pointwise Bishop equivalence. -/
  right_inv : toFun.comp invFun ≈ BishopSubsetFamilyMap.id M

namespace BishopSubsetFamilyEquiv

variable {I : BishopSet.{u}} {X : BishopSet.{w}}
variable {Λ : BishopSubsetFamily.{v₁, u, w} I X}
variable {M : BishopSubsetFamily.{v₂, u, w} I X}
variable {N : BishopSubsetFamily.{v₃, u, w} I X}

/-- Any pair of oppositely oriented family of subsets-maps `Φ : Λ ⇒ M` and `Ψ : M ⇒ Λ` are
automatically mutually inverse by the ambient embeddings into `X`, yielding a
`BishopSubsetFamilyEquiv`. -/
def ofMaps (Φ : BishopSubsetFamilyMap Λ M) (Ψ : BishopSubsetFamilyMap M Λ) :
    BishopSubsetFamilyEquiv Λ M where
  toFun := Φ
  invFun := Ψ
  left_inv i a := Λ.isEmbedding_emb i (Setoid.trans (Ψ.comm i (Φ i a)) (Φ.comm i a))
  right_inv i b := M.isEmbedding_emb i (Setoid.trans (Φ.comm i (Ψ i b)) (Ψ.comm i b))

/-- Identity isomorphism on an `I`-family of subsets of `X`. -/
def refl (Λ : BishopSubsetFamily.{v₁, u, w} I X) : BishopSubsetFamilyEquiv Λ Λ :=
  ⟨BishopSubsetFamilyMap.id Λ, BishopSubsetFamilyMap.id Λ, Setoid.refl _, Setoid.refl _⟩

@[simp] lemma refl_toFun (Λ : BishopSubsetFamily.{v₁, u, w} I X) :
    (refl Λ).toFun = BishopSubsetFamilyMap.id Λ := rfl

@[simp] lemma refl_invFun (Λ : BishopSubsetFamily.{v₁, u, w} I X) :
    (refl Λ).invFun = BishopSubsetFamilyMap.id Λ := rfl

/-- Inversion of a `BishopSubsetFamilyEquiv`. -/
def symm (e : BishopSubsetFamilyEquiv Λ M) : BishopSubsetFamilyEquiv M Λ :=
  ⟨e.invFun, e.toFun, e.right_inv, e.left_inv⟩

@[simp] lemma symm_toFun (e : BishopSubsetFamilyEquiv Λ M) : e.symm.toFun = e.invFun := rfl

@[simp] lemma symm_invFun (e : BishopSubsetFamilyEquiv Λ M) : e.symm.invFun = e.toFun := rfl

@[simp] lemma symm_symm (e : BishopSubsetFamilyEquiv Λ M) : e.symm.symm = e := rfl

/-- Composition of two `BishopSubsetFamilyEquiv`s. -/
def trans (e₁ : BishopSubsetFamilyEquiv Λ M) (e₂ : BishopSubsetFamilyEquiv M N) :
    BishopSubsetFamilyEquiv Λ N where
  toFun := e₂.toFun.comp e₁.toFun
  invFun := e₁.invFun.comp e₂.invFun
  left_inv i a :=
    Setoid.trans (e₁.invFun.app i |>.map_rel (e₂.left_inv i (e₁.toFun i a))) (e₁.left_inv i a)
  right_inv i c :=
    Setoid.trans (e₂.toFun.app i |>.map_rel (e₁.right_inv i (e₂.invFun i c))) (e₂.right_inv i c)

@[simp] lemma trans_toFun (e₁ : BishopSubsetFamilyEquiv Λ M)
    (e₂ : BishopSubsetFamilyEquiv M N) :
    (e₁.trans e₂).toFun = e₂.toFun.comp e₁.toFun := rfl

@[simp] lemma trans_invFun (e₁ : BishopSubsetFamilyEquiv Λ M)
    (e₂ : BishopSubsetFamilyEquiv M N) :
    (e₁.trans e₂).invFun = e₁.invFun.comp e₂.invFun := rfl

end BishopSubsetFamilyEquiv

namespace BishopSubsetFamily

variable {I : BishopSet.{u}} {X : BishopSet.{w}}

/-- Propositional equivalence `Λ =_{Fam(I, X)} M` of `I`-families of subsets of `X`. -/
def Equiv (Λ : BishopSubsetFamily.{v₁, u, w} I X)
    (M : BishopSubsetFamily.{v₂, u, w} I X) : Prop :=
  Nonempty (BishopSubsetFamilyEquiv Λ M)

lemma equiv_def (Λ : BishopSubsetFamily.{v₁, u, w} I X)
    (M : BishopSubsetFamily.{v₂, u, w} I X) :
    Λ.Equiv M = Nonempty (BishopSubsetFamilyEquiv Λ M) := rfl

lemma equiv_iff (Λ : BishopSubsetFamily.{v₁, u, w} I X)
    (M : BishopSubsetFamily.{v₂, u, w} I X) :
    Λ.Equiv M ↔ Nonempty (BishopSubsetFamilyEquiv Λ M) := Iff.rfl

/-- Characterization of `BishopSubsetFamily.Equiv` in terms of mutually inverse maps. -/
theorem equiv_iff_exists {Λ : BishopSubsetFamily.{v₁, u, w} I X}
    {M : BishopSubsetFamily.{v₂, u, w} I X} :
    Λ.Equiv M ↔
      ∃ (Φ : BishopSubsetFamilyMap Λ M) (Ψ : BishopSubsetFamilyMap M Λ),
        Ψ.comp Φ ≈ BishopSubsetFamilyMap.id Λ ∧ Φ.comp Ψ ≈ BishopSubsetFamilyMap.id M :=
  ⟨fun ⟨e⟩ ↦ ⟨e.toFun, e.invFun, e.left_inv, e.right_inv⟩,
    fun ⟨Φ, Ψ, hL, hR⟩ ↦ ⟨⟨Φ, Ψ, hL, hR⟩⟩⟩

/-- Reflexivity of `BishopSubsetFamily.Equiv`. -/
theorem equiv_refl (Λ : BishopSubsetFamily.{v, u, w} I X) : Λ.Equiv Λ :=
  ⟨BishopSubsetFamilyEquiv.refl Λ⟩

/-- Symmetry of `BishopSubsetFamily.Equiv`. -/
theorem equiv_symm {Λ : BishopSubsetFamily.{v₁, u, w} I X}
    {M : BishopSubsetFamily.{v₂, u, w} I X} (h : Λ.Equiv M) : M.Equiv Λ :=
  let ⟨e⟩ := h; ⟨e.symm⟩

/-- Transitivity of `BishopSubsetFamily.Equiv`. -/
theorem equiv_trans {Λ : BishopSubsetFamily.{v₁, u, w} I X}
    {M : BishopSubsetFamily.{v₂, u, w} I X} {N : BishopSubsetFamily.{v₃, u, w} I X}
    (h₁ : Λ.Equiv M) (h₂ : M.Equiv N) : Λ.Equiv N :=
  let ⟨e₁⟩ := h₁; let ⟨e₂⟩ := h₂; ⟨e₁.trans e₂⟩

end BishopSubsetFamily

/-! ### Sets of Subsets and Equivalence Invariance
    (Definition 8.3, Remark 8.4) -/

namespace BishopSubsetFamily

variable {I : BishopSet.{u}} {X : BishopSet.{w}}

/-- An `I`-family of subsets `Λ` of `X` is a *set of subsets* of `X` indexed by `I` if subset
equivalence `(Λ.subset i).SubsetEquiv (Λ.subset j)` implies `i ≈ j`. -/
def IsSetOfSubsets (Λ : BishopSubsetFamily.{v, u, w} I X) : Prop :=
  ∀ ⦃i j : I⦄, (Λ.subset i).SubsetEquiv (Λ.subset j) → i ≈ j

lemma isSetOfSubsets_def (Λ : BishopSubsetFamily.{v, u, w} I X) :
    Λ.IsSetOfSubsets = ∀ ⦃i j : I⦄, (Λ.subset i).SubsetEquiv (Λ.subset j) → i ≈ j := rfl

lemma isSetOfSubsets_iff (Λ : BishopSubsetFamily.{v, u, w} I X) :
    Λ.IsSetOfSubsets ↔ ∀ ⦃i j : I⦄, (Λ.subset i).SubsetEquiv (Λ.subset j) → i ≈ j := Iff.rfl

/-- An `I`-family of subsets `Λ` is a set of subsets if and only if subset equivalence of its
components coincides with equivalence of indices in `I`. -/
theorem isSetOfSubsets_iff_subsetEquiv_iff (Λ : BishopSubsetFamily.{v, u, w} I X) :
    Λ.IsSetOfSubsets ↔ ∀ ⦃i j : I⦄, (Λ.subset i).SubsetEquiv (Λ.subset j) ↔ i ≈ j :=
  ⟨fun h _ _ ↦ ⟨@h _ _, Λ.subsetEquiv_of_rel⟩, fun h _ _ hij ↦ (@h _ _).mp hij⟩

/-- Being a set of subsets is invariant under equivalence of `I`-families of subsets. -/
theorem isSetOfSubsets_of_equiv {Λ : BishopSubsetFamily.{v₁, u, w} I X}
    {M : BishopSubsetFamily.{v₂, u, w} I X}
    (hΛ : Λ.IsSetOfSubsets) (he : Λ.Equiv M) : M.IsSetOfSubsets := by
  obtain ⟨e⟩ := he
  intro i j hij
  obtain ⟨f, hf⟩ := hij.1
  obtain ⟨g, hg⟩ := hij.2
  have h1 : (Λ.subset i).SubsetInclusion (Λ.subset j) := by
    refine ⟨(e.invFun j).comp (f.comp (e.toFun i)), fun a ↦ ?_⟩
    exact Setoid.trans (e.invFun.comm j (f (e.toFun i a)))
      (Setoid.trans (hf (e.toFun i a)) (e.toFun.comm i a))
  have h2 : (Λ.subset j).SubsetInclusion (Λ.subset i) := by
    refine ⟨(e.invFun i).comp (g.comp (e.toFun j)), fun b ↦ ?_⟩
    exact Setoid.trans (e.invFun.comm i (g (e.toFun j b)))
      (Setoid.trans (hg (e.toFun j b)) (e.toFun.comm j b))
  exact hΛ ⟨h1, h2⟩

/-- Two equivalent `I`-families of subsets of `X` satisfy `IsSetOfSubsets` simultaneously. -/
theorem isSetOfSubsets_iff_of_equiv {Λ : BishopSubsetFamily.{v₁, u, w} I X}
    {M : BishopSubsetFamily.{v₂, u, w} I X} (he : Λ.Equiv M) :
    Λ.IsSetOfSubsets ↔ M.IsSetOfSubsets :=
  ⟨fun hΛ ↦ isSetOfSubsets_of_equiv hΛ he, fun hM ↦ isSetOfSubsets_of_equiv hM (equiv_symm he)⟩

end BishopSubsetFamily

namespace BishopSubsetSet

variable {I : BishopSet.{u}} {X : BishopSet.{w}}

/-- Equivalence on `BishopSubsetSet I X` inherited from `BishopSubsetFamily.Equiv`. -/
def Equiv (Λ : BishopSubsetSet.{v₁, u, w} I X) (M : BishopSubsetSet.{v₂, u, w} I X) : Prop :=
  Λ.toFamily.Equiv M.toFamily

lemma equiv_def (Λ : BishopSubsetSet.{v₁, u, w} I X)
    (M : BishopSubsetSet.{v₂, u, w} I X) :
    Λ.Equiv M = Λ.toFamily.Equiv M.toFamily := rfl

lemma equiv_iff (Λ : BishopSubsetSet.{v₁, u, w} I X)
    (M : BishopSubsetSet.{v₂, u, w} I X) :
    Λ.Equiv M ↔ Λ.toFamily.Equiv M.toFamily := Iff.rfl

/-- Reflexivity of `BishopSubsetSet.Equiv`. -/
theorem equiv_refl (Λ : BishopSubsetSet.{v, u, w} I X) : Λ.Equiv Λ :=
  BishopSubsetFamily.equiv_refl Λ.toFamily

/-- Symmetry of `BishopSubsetSet.Equiv`. -/
theorem equiv_symm {Λ : BishopSubsetSet.{v₁, u, w} I X}
    {M : BishopSubsetSet.{v₂, u, w} I X} (h : Λ.Equiv M) : M.Equiv Λ :=
  BishopSubsetFamily.equiv_symm h

/-- Transitivity of `BishopSubsetSet.Equiv`. -/
theorem equiv_trans {Λ : BishopSubsetSet.{v₁, u, w} I X}
    {M : BishopSubsetSet.{v₂, u, w} I X} {N : BishopSubsetSet.{v₃, u, w} I X}
    (h₁ : Λ.Equiv M) (h₂ : M.Equiv N) : Λ.Equiv N :=
  BishopSubsetFamily.equiv_trans h₁ h₂

end BishopSubsetSet

/-! ### Induced Subset Index Set and Universal Property
    (Definition 8.5, Proposition 8.6) -/

/-- Element of the set $\lambda_0 I(X)$ of subsets of `X` generated by `Λ`: a wrapper around an
index `val : I` so that its Bishop equality is induced by subset equivalence in `𝒫(X)` without
colliding with the setoid on `I`. -/
@[ext]
structure InducedSubsetPoint {I : BishopSet.{u}} {X : BishopSet.{w}}
    (Λ : BishopSubsetFamily.{v, u, w} I X) where
  /-- The underlying index in `I`. -/
  val : I

/-- The Bishop set $\lambda_0 I(X)$ generated by an `I`-family of subsets `Λ`, carrying the
equivalence relation $i =_I^{\Lambda(X)} j :\Leftrightarrow \lambda_0(i) =_{\mathcal{P}(X)}
\lambda_0(j)$. -/
def inducedSubsetIndex {I : BishopSet.{u}} {X : BishopSet.{w}}
    (Λ : BishopSubsetFamily.{v, u, w} I X) : BishopSet.{u} where
  carrier := InducedSubsetPoint Λ
  setoid :=
    { r := fun p q ↦ (Λ.subset p.val).SubsetEquiv (Λ.subset q.val)
      iseqv :=
        { refl := fun p ↦ BishopSubset.subsetEquiv_refl (Λ.subset p.val)
          symm := fun h ↦ BishopSubset.subsetEquiv_symm h
          trans := fun h₁ h₂ ↦ BishopSubset.subsetEquiv_trans h₁ h₂ } }

@[simp] lemma inducedSubsetIndex_equiv_iff {I : BishopSet.{u}} {X : BishopSet.{w}}
    {Λ : BishopSubsetFamily.{v, u, w} I X} {p q : inducedSubsetIndex Λ} :
    p ≈ q ↔ (Λ.subset p.val).SubsetEquiv (Λ.subset q.val) := Iff.rfl

/-- The canonical Bishop function $\lambda_0^* : I \to \lambda_0 I(X)$ sending `i` to the
generated subset element `⟨i⟩`. -/
def inducedSubsetIndexMap {I : BishopSet.{u}} {X : BishopSet.{w}}
    (Λ : BishopSubsetFamily.{v, u, w} I X) : BishopFun I (inducedSubsetIndex Λ) where
  toFun i := ⟨i⟩
  map_rel' _ _ h := Λ.subsetEquiv_of_rel h

@[simp] lemma inducedSubsetIndexMap_val {I : BishopSet.{u}} {X : BishopSet.{w}}
    (Λ : BishopSubsetFamily.{v, u, w} I X) (i : I) :
    (inducedSubsetIndexMap Λ i).val = i := rfl

lemma inducedSubsetIndexMap_apply {I : BishopSet.{u}} {X : BishopSet.{w}}
    (Λ : BishopSubsetFamily.{v, u, w} I X) (i : I) :
    inducedSubsetIndexMap Λ i = ⟨i⟩ := rfl

lemma inducedSubsetIndexMap_equiv_iff {I : BishopSet.{u}} {X : BishopSet.{w}}
    {Λ : BishopSubsetFamily.{v, u, w} I X} {i j : I} :
    inducedSubsetIndexMap Λ i ≈ inducedSubsetIndexMap Λ j ↔
      (Λ.subset i).SubsetEquiv (Λ.subset j) := Iff.rfl

/-- Every point of `inducedSubsetIndex Λ` lies in the image of `inducedSubsetIndexMap Λ`. -/
theorem isSurjective_inducedSubsetIndexMap {I : BishopSet.{u}} {X : BishopSet.{w}}
    (Λ : BishopSubsetFamily.{v, u, w} I X) :
    (inducedSubsetIndexMap Λ).IsSurjective :=
  fun p ↦ ⟨p.val, Setoid.refl p⟩

/-- `inducedSubsetIndexMap Λ` is an embedding if and only if `Λ` is a set of subsets of `X`. -/
theorem isEmbedding_inducedSubsetIndexMap_iff {I : BishopSet.{u}} {X : BishopSet.{w}}
    (Λ : BishopSubsetFamily.{v, u, w} I X) :
    (inducedSubsetIndexMap Λ).IsEmbedding ↔ Λ.IsSetOfSubsets := Iff.rfl

/-- When `Λ` is a set of subsets, `inducedSubsetIndexMap Λ` upgrades to a `BishopEquiv` between
`I` and `inducedSubsetIndex Λ`. -/
def inducedSubsetIndexEquiv {I : BishopSet.{u}} {X : BishopSet.{w}}
    (Λ : BishopSubsetFamily.{v, u, w} I X) (hΛ : Λ.IsSetOfSubsets) :
    BishopEquiv I (inducedSubsetIndex Λ) where
  toFun := inducedSubsetIndexMap Λ
  invFun := ⟨InducedSubsetPoint.val, fun _ _ hpq ↦ hΛ hpq⟩
  left_inv i := Setoid.refl i
  right_inv p := Setoid.refl p

section UniversalInduced

variable {I : BishopSet.{u}} {X : BishopSet.{w}} {Y : BishopSet.{t}}

/-- When `Λ` is an `I`-set of subsets of `X`, any Bishop function `f : BishopFun I Y` descends
canonically to a Bishop function $\lambda_0 f : \lambda_0 I(X) \to Y$. -/
def inducedSubsetFun (Λ : BishopSubsetFamily.{v, u, w} I X) (hΛ : Λ.IsSetOfSubsets)
    (f : BishopFun I Y) : BishopFun (inducedSubsetIndex Λ) Y where
  toFun p := f p.val
  map_rel' _ _ hpq := f.map_rel (hΛ hpq)

@[simp] lemma inducedSubsetFun_apply (Λ : BishopSubsetFamily.{v, u, w} I X)
    (hΛ : Λ.IsSetOfSubsets) (f : BishopFun I Y) (p : inducedSubsetIndex Λ) :
    inducedSubsetFun Λ hΛ f p = f p.val := rfl

lemma inducedSubsetFun_map (Λ : BishopSubsetFamily.{v, u, w} I X)
    (hΛ : Λ.IsSetOfSubsets) (f : BishopFun I Y) (i : I) :
    inducedSubsetFun Λ hΛ f (inducedSubsetIndexMap Λ i) = f i := rfl

@[simp] lemma inducedSubsetFun_comp (Λ : BishopSubsetFamily.{v, u, w} I X)
    (hΛ : Λ.IsSetOfSubsets) (f : BishopFun I Y) :
    (inducedSubsetFun Λ hΛ f).comp (inducedSubsetIndexMap Λ) = f := rfl

/-- Descent along `inducedSubsetFun` preserves pointwise Bishop equivalence. -/
lemma inducedSubsetFun_congr (Λ : BishopSubsetFamily.{v, u, w} I X)
    (hΛ : Λ.IsSetOfSubsets) {f g : BishopFun I Y} (hfg : f ≈ g) :
    inducedSubsetFun Λ hΛ f ≈ inducedSubsetFun Λ hΛ g :=
  fun p ↦ hfg p.val

/-- Uniqueness up to pointwise Bishop equivalence of the descended function `inducedSubsetFun`. -/
theorem inducedSubsetFun_unique (Λ : BishopSubsetFamily.{v, u, w} I X)
    (hΛ : Λ.IsSetOfSubsets) (f : BishopFun I Y)
    (g : BishopFun (inducedSubsetIndex Λ) Y)
    (hg : g.comp (inducedSubsetIndexMap Λ) ≈ f) :
    g ≈ inducedSubsetFun Λ hΛ f :=
  fun p ↦ hg p.val

/-- Existence and uniqueness (up to pointwise equivalence) of the factorization of
`f : BishopFun I Y` through `inducedSubsetIndexMap Λ`. -/
theorem inducedSubsetFun_spec (Λ : BishopSubsetFamily.{v, u, w} I X)
    (hΛ : Λ.IsSetOfSubsets) (f : BishopFun I Y) :
    (inducedSubsetFun Λ hΛ f).comp (inducedSubsetIndexMap Λ) ≈ f ∧
      ∀ g : BishopFun (inducedSubsetIndex Λ) Y,
        g.comp (inducedSubsetIndexMap Λ) ≈ f → g ≈ inducedSubsetFun Λ hΛ f :=
  ⟨Setoid.refl f, fun g hg ↦ inducedSubsetFun_unique Λ hΛ f g hg⟩

/-- If an unbundled operation `f : I → Y` factors up to pointwise equivalence through
`inducedSubsetIndexMap Λ` via a `BishopFun`, then `f` preserves Bishop equality on `I`. -/
theorem map_rel_of_inducedSubsetIndexMap_comm (Λ : BishopSubsetFamily.{v, u, w} I X)
    (f : I → Y) (fStar : BishopFun (inducedSubsetIndex Λ) Y)
    (hf : ∀ i : I, fStar (inducedSubsetIndexMap Λ i) ≈ f i) :
    ∀ ⦃i j : I⦄, i ≈ j → f i ≈ f j := fun i j hij ↦
  Setoid.trans (Setoid.symm (hf i))
    (Setoid.trans (fStar.map_rel ((inducedSubsetIndexMap Λ).map_rel hij)) (hf j))

/-- Package an operation `f : I → Y` factoring through `inducedSubsetIndexMap Λ` as a
`BishopFun I Y`. -/
def bishopFunOfInducedSubsetFun (Λ : BishopSubsetFamily.{v, u, w} I X)
    (f : I → Y) (fStar : BishopFun (inducedSubsetIndex Λ) Y)
    (hf : ∀ i : I, fStar (inducedSubsetIndexMap Λ i) ≈ f i) : BishopFun I Y :=
  ⟨f, map_rel_of_inducedSubsetIndexMap_comm Λ f fStar hf⟩

@[simp] lemma bishopFunOfInducedSubsetFun_apply (Λ : BishopSubsetFamily.{v, u, w} I X)
    (f : I → Y) (fStar : BishopFun (inducedSubsetIndex Λ) Y)
    (hf : ∀ i : I, fStar (inducedSubsetIndexMap Λ i) ≈ f i) (i : I) :
    bishopFunOfInducedSubsetFun Λ f fStar hf i = f i := rfl

/-- Converse universal property of $\lambda_0 I(X)$: if an operation `f : I → Y` commutes up
to Bishop equivalence with `fStar : BishopFun (inducedSubsetIndex Λ) Y` along
`inducedSubsetIndexMap Λ`, then `f` is a `BishopFun I Y` and `fStar` is equivalent to
`inducedSubsetFun Λ hΛ fFun`. -/
theorem inducedSubsetFun_converse (Λ : BishopSubsetFamily.{v, u, w} I X)
    (hΛ : Λ.IsSetOfSubsets) (f : I → Y) (fStar : BishopFun (inducedSubsetIndex Λ) Y)
    (hf : ∀ i : I, fStar (inducedSubsetIndexMap Λ i) ≈ f i) :
    ∃ fFun : BishopFun I Y, (fFun : I → Y) = f ∧ fStar ≈ inducedSubsetFun Λ hΛ fFun :=
  ⟨bishopFunOfInducedSubsetFun Λ f fStar hf, rfl,
    inducedSubsetFun_unique Λ hΛ (bishopFunOfInducedSubsetFun Λ f fStar hf) fStar hf⟩

end UniversalInduced

/-! ### Equivalence Structures and $(R_X, S_Y)$-Functions (Definition 8.7) -/

/-- An *equivalence structure* on a Bishop set `X`: an equivalence relation `rel` on `X` that is
extensional on `X.prod X`. -/
structure EquivStructure (X : BishopSet.{u}) where
  /-- The underlying binary relation on `X`. -/
  rel : X → X → Prop
  /-- Extensionality of `rel` with respect to Bishop equality on `X.prod X`. -/
  extensional : (X.prod X).IsExtensional (fun p ↦ rel p.1 p.2)
  /-- Proof that `rel` is reflexive, symmetric, and transitive. -/
  equiv : Equivalence rel

namespace EquivStructure

section Basic

variable {X : BishopSet.{u}} (R : EquivStructure X)

/-- Reflexivity of an equivalence structure `R`. -/
lemma refl (x : X) : R.rel x x := R.equiv.refl x

/-- Symmetry of an equivalence structure `R`. -/
lemma symm {x y : X} (h : R.rel x y) : R.rel y x := R.equiv.symm h

/-- Transitivity of an equivalence structure `R`. -/
lemma trans {x y z : X} (h₁ : R.rel x y) (h₂ : R.rel y z) : R.rel x z := R.equiv.trans h₁ h₂

/-- Bishop equality on `X` implies `R.rel`. -/
lemma rel_of_equiv {x y : X} (h : x ≈ y) : R.rel x y :=
  R.extensional (x := (x, x)) (y := (x, y)) ⟨Setoid.refl x, h⟩ (R.refl x)

/-- Extensionality invariance of `R.rel` under Bishop equivalence in both arguments. -/
lemma rel_iff_of_equiv {x₁ x₂ y₁ y₂ : X} (hx : x₁ ≈ x₂) (hy : y₁ ≈ y₂) :
    R.rel x₁ y₁ ↔ R.rel x₂ y₂ :=
  ⟨fun h ↦ R.extensional (x := (x₁, y₁)) (y := (x₂, y₂)) ⟨hx, hy⟩ h,
    fun h ↦ R.extensional (x := (x₂, y₂)) (y := (x₁, y₁))
      ⟨Setoid.symm hx, Setoid.symm hy⟩ h⟩

/-- Left extensionality of `R.rel`. -/
lemma rel_congr_left {x₁ x₂ : X} (hx : x₁ ≈ x₂) (y : X) : R.rel x₁ y ↔ R.rel x₂ y :=
  R.rel_iff_of_equiv hx (Setoid.refl y)

/-- Right extensionality of `R.rel`. -/
lemma rel_congr_right (x : X) {y₁ y₂ : X} (hy : y₁ ≈ y₂) : R.rel x y₁ ↔ R.rel x y₂ :=
  R.rel_iff_of_equiv (Setoid.refl x) hy

/-- Fixing the right argument of `R.rel` yields an extensional predicate on `X`. -/
theorem isExtensional_right (x : X) : X.IsExtensional (fun y ↦ R.rel y x) :=
  fun _ _ hy h ↦ R.extensional (x := (_, x)) (y := (_, x)) ⟨hy, Setoid.refl x⟩ h

/-- Fixing the left argument of `R.rel` yields an extensional predicate on `X`. -/
theorem isExtensional_left (x : X) : X.IsExtensional (fun y ↦ R.rel x y) :=
  fun _ _ hy h ↦ R.extensional (x := (x, _)) (y := (x, _)) ⟨Setoid.refl x, hy⟩ h

/-- The canonical equivalence structure on `X` given by its own Bishop equality relation `≈`. -/
def setoid (X : BishopSet.{u}) : EquivStructure X where
  rel := fun x y ↦ x ≈ y
  extensional := BishopSet.isExtensional_equiv X
  equiv := X.setoid.iseqv

@[simp] lemma setoid_rel {X : BishopSet.{u}} {x y : X} :
    (EquivStructure.setoid X).rel x y ↔ x ≈ y := Iff.rfl

end Basic

end EquivStructure

/-- Predicate asserting that a Bishop function `f : BishopFun X Y` is $(R_X, S_Y)$-equivalence
preserving. -/
def IsEquivPreserving {X : BishopSet.{u}} {Y : BishopSet.{v}}
    (R : EquivStructure X) (S : EquivStructure Y) (f : BishopFun X Y) : Prop :=
  ∀ ⦃x x' : X⦄, R.rel x x' → S.rel (f x) (f x')

lemma isEquivPreserving_def {X : BishopSet.{u}} {Y : BishopSet.{v}}
    (R : EquivStructure X) (S : EquivStructure Y) (f : BishopFun X Y) :
    IsEquivPreserving R S f = ∀ ⦃x x' : X⦄, R.rel x x' → S.rel (f x) (f x') := rfl

lemma isEquivPreserving_iff {X : BishopSet.{u}} {Y : BishopSet.{v}}
    (R : EquivStructure X) (S : EquivStructure Y) (f : BishopFun X Y) :
    IsEquivPreserving R S f ↔ ∀ ⦃x x' : X⦄, R.rel x x' → S.rel (f x) (f x') := Iff.rfl

/-- By extensionality of `S`, being an $(R_X, S_Y)$-function is an extensional property on
`X.funSet Y`. -/
theorem isExtensional_isEquivPreserving {X : BishopSet.{u}} {Y : BishopSet.{v}}
    (R : EquivStructure X) (S : EquivStructure Y) :
    (X.funSet Y).IsExtensional (IsEquivPreserving R S) := by
  intro f g hfg hf x x' hxx'
  exact (S.rel_iff_of_equiv (hfg x) (hfg x')).mp (hf hxx')

/-- An *equivalence preserving function*, or $(R_X, S_Y)$-*function*, between equivalence
structures `(X, R)` and `(Y, S)`: a Bishop function `X → Y` mapping `R`-related elements to
`S`-related elements. -/
structure EquivPreservingFun {X : BishopSet.{u}} {Y : BishopSet.{v}}
    (R : EquivStructure X) (S : EquivStructure Y) where
  /-- The underlying Bishop function from `X` to `Y`. -/
  toBishopFun : BishopFun X Y
  /-- Preservation of `R`-equivalence into `S`-equivalence. -/
  map_equiv' : IsEquivPreserving R S toBishopFun

namespace EquivPreservingFun

section Basic

variable {X : BishopSet.{u}} {Y : BishopSet.{v}} {Z : BishopSet.{w}} {W : BishopSet.{t}}
variable {R : EquivStructure X} {S : EquivStructure Y}
variable {T : EquivStructure Z} {U : EquivStructure W}

/-- Coercion of an `EquivPreservingFun R S` to its underlying operation `X → Y`. -/
instance instFunLike : FunLike (EquivPreservingFun R S) X Y :=
  ⟨fun f ↦ f.toBishopFun, fun f g h ↦ by
    cases f; cases g
    congr 1
    exact BishopFun.coe_injective h⟩

@[simp] lemma toBishopFun_apply (f : EquivPreservingFun R S) (x : X) :
    f.toBishopFun x = f x := rfl

@[simp] lemma coe_mk (f : BishopFun X Y) (hf : IsEquivPreserving R S f) :
    ⇑(mk f hf) = f := rfl

/-- Extensionality for `EquivPreservingFun`: maps agreeing at every point are equal. -/
@[ext] lemma ext {f g : EquivPreservingFun R S} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Underlying `BishopFun` equality-preservation for `EquivPreservingFun`. -/
lemma map_rel (f : EquivPreservingFun R S) {x x' : X} (h : x ≈ x') : f x ≈ f x' :=
  f.toBishopFun.map_rel h

/-- An `EquivPreservingFun R S` maps `R`-related inputs to `S`-related outputs. -/
lemma map_equiv (f : EquivPreservingFun R S) {x x' : X} (h : R.rel x x') :
    S.rel (f x) (f x') :=
  f.map_equiv' h

/-- Pointwise Bishop equivalence on `EquivPreservingFun R S`, inherited from `BishopFun X Y`. -/
instance instSetoid : Setoid (EquivPreservingFun R S) :=
  ⟨fun f g ↦ f.toBishopFun ≈ g.toBishopFun,
    ⟨fun f ↦ Setoid.refl f.toBishopFun, fun h ↦ Setoid.symm h,
      fun h₁ h₂ ↦ Setoid.trans h₁ h₂⟩⟩

@[simp] lemma equiv_iff {f g : EquivPreservingFun R S} :
    f ≈ g ↔ ∀ x : X, f x ≈ g x := Iff.rfl

end Basic

end EquivPreservingFun

/-- The Bishop set $\mathbb{F}(R_X, S_Y)$ of $(R_X, S_Y)$-functions equipped with pointwise
equivalence. -/
def equivPreservingFunSet {X : BishopSet.{u}} {Y : BishopSet.{v}}
    (R : EquivStructure X) (S : EquivStructure Y) : BishopSet.{max u v} :=
  ⟨EquivPreservingFun R S, inferInstance⟩

/-- Elements of `equivPreservingFunSet R S` coerce to operations `X → Y`. -/
instance instFunLikeEquivPreservingFunSet {X : BishopSet.{u}} {Y : BishopSet.{v}}
    (R : EquivStructure X) (S : EquivStructure Y) :
    FunLike (equivPreservingFunSet R S) X Y :=
  inferInstanceAs (FunLike (EquivPreservingFun R S) X Y)

@[simp] lemma equivPreservingFunSet_equiv_iff {X : BishopSet.{u}} {Y : BishopSet.{v}}
    {R : EquivStructure X} {S : EquivStructure Y}
    {f g : equivPreservingFunSet R S} : f ≈ g ↔ ∀ x : X, f x ≈ g x := Iff.rfl

/-- View `equivPreservingFunSet R S` as a `BishopSubset` of `X.funSet Y`. -/
def equivPreservingFunSubset {X : BishopSet.{u}} {Y : BishopSet.{v}}
    (R : EquivStructure X) (S : EquivStructure Y) : BishopSubset (X.funSet Y) where
  carrier := equivPreservingFunSet R S
  emb := ⟨EquivPreservingFun.toBishopFun, fun _ _ h ↦ h⟩
  isEmbedding_emb _ _ h := h

/-- `equivPreservingFunSubset R S` is subset-equivalent to the extensional separation of
`X.funSet Y` by `IsEquivPreserving R S`. -/
theorem equivPreservingFunSubset_equiv {X : BishopSet.{u}} {Y : BishopSet.{v}}
    (R : EquivStructure X) (S : EquivStructure Y) :
    (equivPreservingFunSubset R S).SubsetEquiv
      (BishopSubset.ofExtSubset (X.funSet Y) (IsEquivPreserving R S)) :=
  ⟨⟨⟨fun f ↦ ⟨f.toBishopFun, f.map_equiv'⟩, fun _ _ h ↦ h⟩, fun f ↦ Setoid.refl f.toBishopFun⟩,
    ⟨⟨fun p ↦ ⟨p.1, p.2⟩, fun _ _ h ↦ h⟩, fun p ↦ Setoid.refl p.1⟩⟩

namespace EquivPreservingFun

section Basic

variable {X : BishopSet.{u}} {Y : BishopSet.{v}} {Z : BishopSet.{w}} {W : BishopSet.{t}}
variable {R : EquivStructure X} {S : EquivStructure Y}
variable {T : EquivStructure Z} {U : EquivStructure W}

/-- Identity $(R_X, R_X)$-function on an equivalence structure `(X, R)`. -/
def id (R : EquivStructure X) : EquivPreservingFun R R where
  toBishopFun := BishopFun.id X
  map_equiv' _ _ h := h

@[simp] lemma id_apply (R : EquivStructure X) (x : X) : EquivPreservingFun.id R x = x := rfl

/-- Composition of equivalence-preserving functions `g : (S, T)` and `f : (R, S)`. -/
def comp (g : EquivPreservingFun S T) (f : EquivPreservingFun R S) : EquivPreservingFun R T where
  toBishopFun := g.toBishopFun.comp f.toBishopFun
  map_equiv' _ _ h := g.map_equiv (f.map_equiv h)

@[simp] lemma comp_apply (g : EquivPreservingFun S T) (f : EquivPreservingFun R S) (x : X) :
    g.comp f x = g (f x) := rfl

@[simp] lemma id_comp (f : EquivPreservingFun R S) :
    (EquivPreservingFun.id S).comp f = f := by
  ext x
  rfl

@[simp] lemma comp_id (f : EquivPreservingFun R S) :
    f.comp (EquivPreservingFun.id R) = f := by
  ext x
  rfl

@[simp] lemma comp_assoc (h : EquivPreservingFun T U) (g : EquivPreservingFun S T)
    (f : EquivPreservingFun R S) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext x
  rfl

/-- Composition of equivalence-preserving functions respects pointwise Bishop equivalence. -/
lemma comp_congr {g₁ g₂ : EquivPreservingFun S T} {f₁ f₂ : EquivPreservingFun R S}
    (hg : g₁ ≈ g₂) (hf : f₁ ≈ f₂) : g₁.comp f₁ ≈ g₂.comp f₂ :=
  BishopFun.comp_congr hg hf

/-- An $(R_X, S_Y)$-function `f` is an $(R_X, S_Y)$-*embedding* if it also reflects `S`-equivalence
back into `R`-equivalence. -/
def IsEmbedding (f : EquivPreservingFun R S) : Prop :=
  ∀ ⦃x x' : X⦄, S.rel (f x) (f x') → R.rel x x'

lemma isEmbedding_def (f : EquivPreservingFun R S) :
    f.IsEmbedding = ∀ ⦃x x' : X⦄, S.rel (f x) (f x') → R.rel x x' := rfl

lemma isEmbedding_iff (f : EquivPreservingFun R S) :
    f.IsEmbedding ↔ ∀ ⦃x x' : X⦄, S.rel (f x) (f x') → R.rel x x' := Iff.rfl

/-- The identity map on `(X, R)` is an `(R, R)`-embedding. -/
lemma isEmbedding_id (R : EquivStructure X) : (EquivPreservingFun.id R).IsEmbedding :=
  fun _ _ h ↦ h

/-- The composition of two equivalence-preserving embeddings is an equivalence-preserving
embedding. -/
lemma IsEmbedding.comp {g : EquivPreservingFun S T} {f : EquivPreservingFun R S}
    (hg : g.IsEmbedding) (hf : f.IsEmbedding) : (g.comp f).IsEmbedding :=
  fun _ _ h ↦ hf (hg h)

/-- If a composite `g.comp f` is an `(R, T)`-embedding, then `f` is an `(R, S)`-embedding. -/
lemma IsEmbedding.of_comp {g : EquivPreservingFun S T} {f : EquivPreservingFun R S}
    (hgf : (g.comp f).IsEmbedding) : f.IsEmbedding :=
  fun _ _ h ↦ hgf (g.map_equiv h)

/-- Being an `(R, S)`-embedding is invariant under pointwise Bishop equivalence. -/
theorem isEmbedding_congr {f g : EquivPreservingFun R S} (hfg : f ≈ g) :
    f.IsEmbedding ↔ g.IsEmbedding := by
  constructor
  · intro hf x x' hgx
    exact hf ((S.rel_iff_of_equiv (hfg x) (hfg x')).mpr hgx)
  · intro hg x x' hfx
    exact hg ((S.rel_iff_of_equiv (hfg x) (hfg x')).mp hfx)

/-- When `R` and `S` are the canonical setoid equivalence structures on `X` and `Y`, an
`(R, S)`-embedding is precisely a Bishop embedding `toBishopFun.IsEmbedding`. -/
theorem isEmbedding_setoid_iff
    (f : EquivPreservingFun (EquivStructure.setoid X) (EquivStructure.setoid Y)) :
    f.IsEmbedding ↔ f.toBishopFun.IsEmbedding := Iff.rfl

end Basic

end EquivPreservingFun

/-! ### Families of Equivalence Classes (Proposition 8.8, Corollary 8.9) -/

namespace EquivStructure

section ClassFamily

variable {X : BishopSet.{u}} (R : EquivStructure X)

/-- The equivalence class $\{y \in X \mid R_X(y, x)\}$ as an extensional subset of `X`. -/
def classSubset (x : X) : BishopSet.{u} :=
  X.extSubset (fun y ↦ R.rel y x)

@[simp] lemma classSubset_equiv_iff {x : X} {a b : R.classSubset x} :
    a ≈ b ↔ a.1 ≈ b.1 := Iff.rfl

/-- Canonical embedding of the equivalence class `R.classSubset x` into `X`. -/
def classEmb (x : X) : BishopFun (R.classSubset x) X :=
  BishopFun.extSubtypeVal X (fun y ↦ R.rel y x)

@[simp] lemma classEmb_apply (x : X) (a : R.classSubset x) : R.classEmb x a = a.1 := rfl

/-- The canonical inclusion `R.classEmb x` is a Bishop embedding. -/
lemma isEmbedding_classEmb (x : X) : (R.classEmb x).IsEmbedding :=
  BishopFun.isEmbedding_extSubtypeVal X (fun y ↦ R.rel y x)

/-- Transport map between equivalence classes `R.classSubset x` and `R.classSubset x'` for
`x ≈ x'`, given on elements by the identity rule `y ↦ y`. -/
def classTransport {x x' : X} (h : x ≈ x') :
    BishopFun (R.classSubset x) (R.classSubset x') where
  toFun y := ⟨y.1, (R.rel_congr_right y.1 h).mp y.2⟩
  map_rel' _ _ hy := hy

@[simp] lemma classTransport_apply {x x' : X} (h : x ≈ x') (y : R.classSubset x) :
    (R.classTransport h y).1 = y.1 := rfl

/-- The canonical `X`-family of equivalence classes $R(X) := (\rho_0, \mathcal{R}^X, \rho_1)$ of
an equivalence structure `(X, R)`. -/
def classFamily : BishopSubsetFamily.{u, u, u} X X where
  obj := R.classSubset
  emb := R.classEmb
  isEmbedding_emb := R.isEmbedding_classEmb
  transport := fun _ _ h ↦ R.classTransport h
  transport_id _ := rfl
  comm_left _ _ _ y := Setoid.refl y.1
  comm_right _ _ _ y := Setoid.refl y.1

@[simp] lemma classFamily_obj (x : X) : R.classFamily.obj x = R.classSubset x := rfl

@[simp] lemma classFamily_emb (x : X) : R.classFamily.emb x = R.classEmb x := rfl

@[simp] lemma classFamily_transport {x x' : X} (h : x ≈ x') :
    R.classFamily.transport h = R.classTransport h := rfl

/-- Subset inclusion between equivalence classes of `R` implies `R.rel`. -/
theorem classFamily_rel_of_subsetInclusion {x x' : X}
    (h : (R.classFamily.subset x).SubsetInclusion (R.classFamily.subset x')) :
    R.rel x x' := by
  obtain ⟨f, hf⟩ := h
  let a : R.classSubset x := ⟨x, R.refl x⟩
  have hfx : (f a).1 ≈ x := hf a
  exact (R.rel_congr_left hfx x').mp (f a).2

/-- Subset equivalence of equivalence classes of `R` implies `R.rel`. -/
theorem classFamily_rel_of_subsetEquiv {x x' : X}
    (h : (R.classFamily.subset x).SubsetEquiv (R.classFamily.subset x')) :
    R.rel x x' :=
  R.classFamily_rel_of_subsetInclusion h.1

/-- Conversely, `R.rel x x'` implies subset equivalence of the classes `R.classSubset x` and
`R.classSubset x'`. -/
theorem classFamily_subsetEquiv_of_rel {x x' : X} (h : R.rel x x') :
    (R.classFamily.subset x).SubsetEquiv (R.classFamily.subset x') := by
  refine ⟨⟨⟨fun y ↦ ⟨y.1, R.trans y.2 h⟩, fun _ _ hy ↦ hy⟩, fun y ↦ Setoid.refl y.1⟩, ?_⟩
  exact ⟨⟨fun y ↦ ⟨y.1, R.trans y.2 (R.symm h)⟩, fun _ _ hy ↦ hy⟩, fun y ↦ Setoid.refl y.1⟩

/-- Equivalence classes in `R.classFamily` are subset-equivalent in $\mathcal{P}(X)$ if and only
if their base points are `R`-related. -/
theorem classFamily_subsetEquiv_iff {x x' : X} :
    (R.classFamily.subset x).SubsetEquiv (R.classFamily.subset x') ↔ R.rel x x' :=
  ⟨R.classFamily_rel_of_subsetEquiv, R.classFamily_subsetEquiv_of_rel⟩

/-- `R.classFamily` is an `X`-set of subsets if and only if `R.rel` implies Bishop equality
on `X`. -/
theorem classFamily_isSetOfSubsets_iff :
    R.classFamily.IsSetOfSubsets ↔ ∀ ⦃x x' : X⦄, R.rel x x' → x ≈ x' := by
  constructor
  · intro h x x' hrx
    exact h (R.classFamily_subsetEquiv_of_rel hrx)
  · intro h x x' hx
    exact h (R.classFamily_rel_of_subsetEquiv hx)

end ClassFamily

end EquivStructure

/-- The canonical $X$-family of equivalence classes $\mathrm{Eql}(X)$ induced by Bishop equality
$=_X$ on `X`. -/
def eqlFamily (X : BishopSet.{u}) : BishopSubsetFamily.{u, u, u} X X :=
  (EquivStructure.setoid X).classFamily

@[simp] lemma eqlFamily_obj (X : BishopSet.{u}) (x : X) :
    (eqlFamily X).obj x = (EquivStructure.setoid X).classSubset x := rfl

@[simp] lemma eqlFamily_emb (X : BishopSet.{u}) (x : X) :
    (eqlFamily X).emb x = (EquivStructure.setoid X).classEmb x := rfl

@[simp] lemma eqlFamily_transport (X : BishopSet.{u}) {x x' : X} (h : x ≈ x') :
    (eqlFamily X).transport h = (EquivStructure.setoid X).classTransport h := rfl

/-- $\mathrm{Eql}(X) \in \mathrm{Set}(X, X)$: the canonical family of equality classes is an
$X$-set of subsets of `X`. -/
theorem eqlFamily_isSetOfSubsets (X : BishopSet.{u}) : (eqlFamily X).IsSetOfSubsets :=
  (EquivStructure.setoid X).classFamily_isSetOfSubsets_iff.mpr fun _ _ h ↦ h

/-- The bundled `BishopSubsetSet` witness $\mathrm{Eql}(X) \in \mathrm{Set}(X, X)$. -/
def eqlSubsetSet (X : BishopSet.{u}) : BishopSubsetSet.{u, u, u} X X :=
  ⟨eqlFamily X, eqlFamily_isSetOfSubsets X⟩

/-! ### Canonical Equality-Class Quotient `eqlQuot` (Section 9, lines 2909–2939) -/

/-- The Bishop set $\mathrm{eql}_0 X(X)$ of equality classes of `X`, obtained as the induced
subset index set of `eqlFamily X`. -/
def eqlQuot (X : BishopSet.{u}) : BishopSet.{u} :=
  inducedSubsetIndex (eqlFamily X)

@[simp] lemma eqlQuot_point_equiv_iff {X : BishopSet.{u}} {p q : eqlQuot X} :
    p ≈ q ↔ p.val ≈ q.val :=
  (EquivStructure.setoid X).classFamily_subsetEquiv_iff

/-- The canonical Bishop function $\mathrm{eql}_0^* : X \to \mathrm{eql}_0 X(X)$ sending each
element `x : X` to its equality class `⟨x⟩`. -/
def eqlStar (X : BishopSet.{u}) : BishopFun X (eqlQuot X) :=
  inducedSubsetIndexMap (eqlFamily X)

@[simp] lemma eqlStar_val {X : BishopSet.{u}} (x : X) : (eqlStar X x).val = x := rfl

lemma eqlStar_apply {X : BishopSet.{u}} (x : X) : eqlStar X x = ⟨x⟩ := rfl

/-- Two elements of `eqlQuot X` coming from `x, y : X` are equivalent if and only if
`x ≈ y` in `X`. -/
theorem eqlQuot_equiv_iff {X : BishopSet.{u}} {x y : X} :
    eqlStar X x ≈ eqlStar X y ↔ x ≈ y := by
  simp

/-- `eqlStar X` is a Bishop embedding. -/
theorem isEmbedding_eqlStar (X : BishopSet.{u}) : (eqlStar X).IsEmbedding :=
  fun _ _ h ↦ (eqlQuot_equiv_iff).mp h

/-- `eqlStar X` is surjective. -/
theorem isSurjective_eqlStar (X : BishopSet.{u}) : (eqlStar X).IsSurjective :=
  isSurjective_inducedSubsetIndexMap (eqlFamily X)

/-- `X` and `eqlQuot X` are canonically Bishop-isomorphic via `eqlStar X`. -/
def eqlQuotEquiv (X : BishopSet.{u}) : BishopEquiv X (eqlQuot X) :=
  inducedSubsetIndexEquiv (eqlFamily X) (eqlFamily_isSetOfSubsets X)

/-- Propositional equivalence `X.Equiv (eqlQuot X)`. -/
theorem eqlQuot_equiv_self (X : BishopSet.{u}) : X.Equiv (eqlQuot X) :=
  ⟨eqlQuotEquiv X⟩

section EqlUniversal

variable {X : BishopSet.{u}} {Y : BishopSet.{v}}

/-- The unique descended Bishop function $\mathrm{eql}_0 f : \mathrm{eql}_0 X(X) \to Y$
generated by `f : BishopFun X Y`. -/
def eqlFun (f : BishopFun X Y) : BishopFun (eqlQuot X) Y :=
  inducedSubsetFun (eqlFamily X) (eqlFamily_isSetOfSubsets X) f

@[simp] lemma eqlFun_apply (f : BishopFun X Y) (p : eqlQuot X) : eqlFun f p = f p.val := rfl

lemma eqlFun_eqlStar (f : BishopFun X Y) (x : X) : eqlFun f (eqlStar X x) = f x := rfl

@[simp] lemma eqlFun_comp_eqlStar (f : BishopFun X Y) : (eqlFun f).comp (eqlStar X) = f := rfl

/-- `eqlFun` preserves pointwise Bishop equivalence. -/
lemma eqlFun_congr {f g : BishopFun X Y} (hfg : f ≈ g) : eqlFun f ≈ eqlFun g :=
  inducedSubsetFun_congr (eqlFamily X) (eqlFamily_isSetOfSubsets X) hfg

/-- Uniqueness up to pointwise Bishop equivalence of `eqlFun f`. -/
theorem eqlFun_unique (f : BishopFun X Y) (g : BishopFun (eqlQuot X) Y)
    (hg : g.comp (eqlStar X) ≈ f) : g ≈ eqlFun f :=
  inducedSubsetFun_unique (eqlFamily X) (eqlFamily_isSetOfSubsets X) f g hg

/-- Existence and uniqueness specification for `eqlFun f`. -/
theorem eqlFun_spec (f : BishopFun X Y) :
    (eqlFun f).comp (eqlStar X) ≈ f ∧
      ∀ g : BishopFun (eqlQuot X) Y, g.comp (eqlStar X) ≈ f → g ≈ eqlFun f :=
  inducedSubsetFun_spec (eqlFamily X) (eqlFamily_isSetOfSubsets X) f

/-- Construct a `BishopFun X Y` from an operation `f : X → Y` that factors through
`eqlStar X` via a Bishop function `fStar : BishopFun (eqlQuot X) Y`. -/
def bishopFunOfEqlFun (f : X → Y) (fStar : BishopFun (eqlQuot X) Y)
    (hf : ∀ x : X, fStar (eqlStar X x) ≈ f x) : BishopFun X Y :=
  bishopFunOfInducedSubsetFun (eqlFamily X) f fStar hf

@[simp] lemma bishopFunOfEqlFun_apply (f : X → Y) (fStar : BishopFun (eqlQuot X) Y)
    (hf : ∀ x : X, fStar (eqlStar X x) ≈ f x) (x : X) :
    bishopFunOfEqlFun f fStar hf x = f x := rfl

/-- Converse universal property for `eqlQuot X`: if an operation `f : X → Y` commutes up to
Bishop equivalence with `fStar : BishopFun (eqlQuot X) Y` along `eqlStar X`, then `f` is a
Bishop function and `fStar ≈ eqlFun fFun`. -/
theorem eqlFun_converse (f : X → Y) (fStar : BishopFun (eqlQuot X) Y)
    (hf : ∀ x : X, fStar (eqlStar X x) ≈ f x) :
    ∃ fFun : BishopFun X Y, (fFun : X → Y) = f ∧ fStar ≈ eqlFun fFun :=
  inducedSubsetFun_converse (eqlFamily X) (eqlFamily_isSetOfSubsets X) f fStar hf

end EqlUniversal

/-! ### Concrete Non-Degenerate Witnesses -/

section ConcreteWitnesses

/-- Concrete non-discrete equivalence structure on `BishopSet.ofType ℤ` given by congruence
modulo `2`. -/
def equivModTwo : EquivStructure (BishopSet.ofType ℤ) where
  rel a b := Int.emod a 2 = Int.emod b 2
  extensional := by
    intro p q hpq hp
    have h1 : p.1 = q.1 := BishopSet.ofType_equiv_iff.mp hpq.1
    have h2 : p.2 = q.2 := BishopSet.ofType_equiv_iff.mp hpq.2
    simpa [h1, h2] using hp
  equiv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

@[simp] lemma equivModTwo_rel {a b : ℤ} :
    equivModTwo.rel a b ↔ Int.emod a 2 = Int.emod b 2 := Iff.rfl

/-- Concrete non-discrete equivalence structure on `BishopSet.ofType ℤ` given by congruence
modulo `4`. -/
def equivModFour : EquivStructure (BishopSet.ofType ℤ) where
  rel a b := Int.emod a 4 = Int.emod b 4
  extensional := by
    intro p q hpq hp
    have h1 : p.1 = q.1 := BishopSet.ofType_equiv_iff.mp hpq.1
    have h2 : p.2 = q.2 := BishopSet.ofType_equiv_iff.mp hpq.2
    simpa [h1, h2] using hp
  equiv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

@[simp] lemma equivModFour_rel {a b : ℤ} :
    equivModFour.rel a b ↔ Int.emod a 4 = Int.emod b 4 := Iff.rfl

/-- Positive witness: in `equivModTwo.classFamily`, the classes of `0` and `2` are
subset-equivalent even though `0 ≠ 2`. -/
theorem equivModTwo_classSubset_zero_equiv_two :
    (equivModTwo.classFamily.subset (0 : ℤ)).SubsetEquiv
      (equivModTwo.classFamily.subset (2 : ℤ)) :=
  equivModTwo.classFamily_subsetEquiv_of_rel (equivModTwo_rel.mpr (by decide))

/-- Negative witness: `equivModTwo.classFamily` is not an `IsSetOfSubsets`, showing that
general families of equivalence classes do not satisfy the separation condition of
`Set(X, X)`. -/
theorem not_isSetOfSubsets_equivModTwo : ¬ equivModTwo.classFamily.IsSetOfSubsets := by
  intro h
  have h02 : (0 : ℤ) = (2 : ℤ) :=
    BishopSet.ofType_equiv_iff.mp (h equivModTwo_classSubset_zero_equiv_two)
  norm_num at h02

/-- Positive `(equivModFour, equivModTwo)`-function witness given by the identity on `ℤ`. -/
def modFourToModTwoId : EquivPreservingFun equivModFour equivModTwo where
  toBishopFun := BishopFun.id (BishopSet.ofType ℤ)
  map_equiv' a b hab := by
    let x : ℤ := a
    let y : ℤ := b
    have hx : x % 4 = y % 4 := hab
    change x % 2 = y % 2
    omega

/-- Negative embedding witness: `modFourToModTwoId` is not an `(equivModFour, equivModTwo)`-
embedding, since `0 ≡ 2 (mod 2)` while `0 ≢ 2 (mod 4)`. -/
theorem not_isEmbedding_modFourToModTwoId : ¬ modFourToModTwoId.IsEmbedding := by
  intro h
  have h02 : Int.emod 0 4 = Int.emod 2 4 :=
    equivModFour_rel.mp (h (x := (0 : ℤ)) (x' := (2 : ℤ)) (equivModTwo_rel.mpr (by decide)))
  exact (by decide : Int.emod 0 4 ≠ Int.emod 2 4) h02

/-- Positive `(equivModTwo, equivModFour)`-embedding witness given by `x ↦ 2 * x`. -/
def doubleModTwoToModFour : EquivPreservingFun equivModTwo equivModFour where
  toBishopFun :=
    ⟨fun z ↦ Int.mul 2 z,
      fun _ _ h ↦ congrArg (Int.mul 2) (BishopSet.ofType_equiv_iff.mp h)⟩
  map_equiv' a b hab := by
    let x : ℤ := a
    let y : ℤ := b
    have hx : x % 2 = y % 2 := hab
    change (2 * x) % 4 = (2 * y) % 4
    omega

/-- `doubleModTwoToModFour` is an `(equivModTwo, equivModFour)`-embedding. -/
theorem isEmbedding_doubleModTwoToModFour : doubleModTwoToModFour.IsEmbedding := by
  intro a b hab
  let x : ℤ := a
  let y : ℤ := b
  have hx : (2 * x) % 4 = (2 * y) % 4 := hab
  change x % 2 = y % 2
  omega

/-- Concrete quotient witness on `BishopSet.intModTwo`: `eqlStar` identifies `0` and `2`
while `eqlFun BishopFun.intModTwoParity` separates `0` and `1`. -/
theorem eqlQuot_intModTwo_witness :
    eqlStar BishopSet.intModTwo (0 : ℤ) ≈ eqlStar BishopSet.intModTwo (2 : ℤ) ∧
      eqlFun BishopFun.intModTwoParity (eqlStar BishopSet.intModTwo (0 : ℤ)) ≠
        eqlFun BishopFun.intModTwoParity (eqlStar BishopSet.intModTwo (1 : ℤ)) :=
  ⟨eqlQuot_equiv_iff.mpr BishopSet.intModTwo_zero_equiv_two, by
    change BishopFun.intModTwoParity (0 : ℤ) ≠ BishopFun.intModTwoParity (1 : ℤ)
    exact BishopFun.intModTwoParity_not_const⟩

end ConcreteWitnesses

end UniverseDecls

end Papers.arxiv_1907_03273
