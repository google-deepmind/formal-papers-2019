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
# Set-Indexed Families of Sets, Directed Sets, and Direct Families

This module formalizes the Bishop set theory ($\mathrm{BST}$) foundations from Sections 2–5 of
Iosif Petrakis, "Direct spectra of Bishop spaces and their limits" (`arXiv:1907.03273v4`):
canonical finite subsets `oneSet` and `twoSet`, set-indexed families of Bishop sets
(`BishopFamily`), family maps (`BishopFamilyMap`) and equivalence of families, pullback reindexing
(`BishopFamily.reIndex`), exterior sums (`exteriorSum`) and dependent sections
(`dependentSection`) together with their mapping properties, directed Bishop preorders
(`BishopPreorder`, `BishopDirectedSet`), moduli of directedness (`ModulusOfDirectedness`),
proof-relevant cofinal subsets (`BishopCofinalSubset`) including the even natural numbers
example, and covariant and contravariant direct families of Bishop sets (`DirectBishopFamily`,
`ContraBishopFamily`), their direct sums and dependent products, and their induced maps.

## Main declarations

- `oneSet`, `twoSet`: the canonical singleton and two-element extensional subsets of
  `PaperLib.Topology.BishopSet.nat`.
- `BishopFamily`, `BishopFamilyMap`, `BishopFamily.Equiv`, `BishopFamily.reIndex`:
  set-indexed families of Bishop sets, natural family maps, equivalence of families, and
  pullback reindexing.
- `exteriorSum`, `dependentSection`, `twoFamily`, `twoFamilyProdEquiv`, `fstProj`, `sigmaFamily`,
  `sndProj`, `incl`, `isEmbedding_incl`, `sigmaMap`, `sigmaMap_comp_incl`, `isEmbedding_sigmaMap`,
  `proj`, `piMap`, `proj_comp_piMap`, `isEmbedding_piMap`: exterior unions, dependent sections,
  projections, and induced embeddings.
- `BishopPreorder`, `BishopDirectedSet`, `ModulusOfDirectedness`, `BishopCofinalSubset`,
  `evenNatCofinal`: extensional preorders, directed Bishop sets, moduli of directedness, cofinal
  subsets with moduli of cofinality, and their induced directed structure.
- `DirectBishopFamily`, `DirectBishopFamilyMap`, `directSum`, `directSumRel_equivalence`,
  `directProd`, `directIncl`, `directSigmaMap`, `isEmbedding_directSigmaMap`, `directProj`,
  `directPiMap`, `isEmbedding_directPiMap`: covariant direct families and their sums and
  dependent functions.
- `ContraBishopFamily`, `ContraBishopFamilyMap`, `contraProd`, `contraProj`, `contraPiMap`,
  `isEmbedding_contraPiMap`: contravariant direct families and their dependent products.

## Source correspondence

- `arXiv:1907.03273v4` (`submission.tex`):
  - Section 2 (`oneSet`, `twoSet`, extending
    `PaperLib.Topology.TopologicalSpace.BishopSpace.Setoid`).
  - Definition 3.1 (`BishopFamily`, `BishopFamily.IsSetOfSets`, `BishopFamily.constFamily`).
  - Definition 3.2 (`BishopFamilyMap`, `BishopFamilyMap.mapSet`, `BishopFamilyMap.comp`,
    `BishopFamilyMap.id`, `BishopFamily.Equiv`).
  - Definition 3.3 (`BishopFamily.reIndex`).
  - Definition 3.4 (`exteriorSum`, `dependentSection`, `twoFamily`, `twoFamilyProdEquiv`,
    `fstProj`, `sigmaFamily`, `sndProj`).
  - Proposition 3.5 (`incl`, `isEmbedding_incl`, `sigmaMap`, `sigmaMap_comp_incl`,
    `isEmbedding_sigmaMap`, `proj`, `piMap`, `proj_comp_piMap`, `isEmbedding_piMap`).
  - Definition 4.1 (`BishopPreorder`, `BishopDirectedSet`, `BishopPreorder.covariantDiag`,
    `BishopPreorder.contravariantDiag`, `BishopPreorder.upperSet`).
  - Definition 4.2 (`ModulusOfDirectedness`).
  - Definition 4.3 (`BishopCofinalSubset`, `evenNatCofinal`).
  - Remark 4.4 (`BishopCofinalSubset.toDirectedSet`).
  - Definition 5.1 (`DirectBishopFamily`, `DirectBishopFamily.constDirectFamily`).
  - Definition 5.2 (`DirectBishopFamilyMap`, `directSum`, `directProd`).
  - Proposition 5.3 (`directSumRel_equivalence`).
  - Proposition 5.4 (`directIncl`, `directSigmaMap`, `directSigmaMap_comp_incl`,
    `isEmbedding_directSigmaMap`, `directProj`, `directPiMap`, `directProj_comp_piMap`,
    `isEmbedding_directPiMap`), plus contravariant counterparts (`ContraBishopFamily`,
    `contraProd`, `contraProj`, `contraPiMap`).
-/

@[expose] public section

namespace Papers.arxiv_1907_03273

open PaperLib.Topology

/-! ### Canonical Finite Bishop Subsets of ℕ -/

/-- The canonical singleton subset `{0}` of `BishopSet.nat`. -/
def oneSet : BishopSet.{0} := BishopSet.nat.extSubset (fun n : ℕ ↦ n = 0)

/-- Equivalence in `oneSet` coincides with equality of underlying natural numbers. -/
@[simp] lemma oneSet_equiv_iff {x y : oneSet} : x ≈ y ↔ x.1 = y.1 := Iff.rfl

/-- The predicate `n = 0` is extensional on `BishopSet.nat`. -/
theorem isExtensional_oneSet : BishopSet.nat.IsExtensional (fun n : ℕ ↦ n = 0) :=
  fun _ _ hxy hx ↦ (BishopSet.nat_equiv_iff.mp hxy) ▸ hx

/-- The canonical two-element subset `{0, 1}` of `BishopSet.nat`. -/
def twoSet : BishopSet.{0} := BishopSet.nat.extSubset (fun n : ℕ ↦ n = 0 ∨ n = 1)

/-- Equivalence in `twoSet` coincides with equality of underlying natural numbers. -/
@[simp] lemma twoSet_equiv_iff {x y : twoSet} : x ≈ y ↔ x.1 = y.1 := Iff.rfl

/-- The predicate `n = 0 ∨ n = 1` is extensional on `BishopSet.nat`. -/
theorem isExtensional_twoSet : BishopSet.nat.IsExtensional (fun n : ℕ ↦ n = 0 ∨ n = 1) :=
  fun _ _ hxy hx ↦ (BishopSet.nat_equiv_iff.mp hxy) ▸ hx

/-! ### Set-Indexed Families of Bishop Sets -/

/-- A *set-indexed family of Bishop sets* over `I` assigns a Bishop set `obj i` to each `i : I`
together with functorial transport Bishop functions `transport i j h : BishopFun (obj i) (obj j)`
for `h : i ≈ j`. -/
structure BishopFamily.{v, u} (I : BishopSet.{u}) where
  /-- The fiber Bishop set at index `i : I`. -/
  obj : I → BishopSet.{v}
  /-- Transport Bishop function along a Bishop equality witness `i ≈ j`. -/
  transport : ∀ (i j : I), i ≈ j → BishopFun (obj i) (obj j)
  /-- Self-transport acts as the identity up to Bishop equality on `obj i`. -/
  transport_id : ∀ (i : I) (h : i ≈ i) (x : obj i), transport i i h x ≈ x
  /-- Transport composes coherently along transitivity of Bishop equality. -/
  transport_comp : ∀ {i j k : I} (hij : i ≈ j) (hjk : j ≈ k) (hik : i ≈ k) (x : obj i),
    transport j k hjk (transport i j hij x) ≈ transport i k hik x

section Families

universe u v w t r

namespace BishopFamily

section Basic

variable {I : BishopSet.{u}} (Λ : BishopFamily.{v, u} I)

/-- Transport along two proofs of the same equality `i ≈ j` yields equal maps. -/
@[simp] lemma transport_congr_proof {i j : I} (h₁ h₂ : i ≈ j) :
    Λ.transport i j h₁ = Λ.transport i j h₂ := rfl

/-- Left inverse law for transport along `i ≈ j` and its symmetry witness `j ≈ i`. -/
theorem transport_symm_comp {i j : I} (h : i ≈ j) (h' : j ≈ i) (x : Λ.obj i) :
    Λ.transport j i h' (Λ.transport i j h x) ≈ x :=
  Setoid.trans (Λ.transport_comp h h' (Setoid.refl i) x) (Λ.transport_id i (Setoid.refl i) x)

/-- Right inverse law for transport along `i ≈ j` and its symmetry witness `j ≈ i`. -/
theorem transport_comp_symm {i j : I} (h : i ≈ j) (h' : j ≈ i) (y : Λ.obj j) :
    Λ.transport i j h (Λ.transport j i h' y) ≈ y :=
  Λ.transport_symm_comp h' h y

/-- Transport along `i ≈ j` induces a Bishop isomorphism between `Λ.obj i` and `Λ.obj j`. -/
def objEquiv {i j : I} (h : i ≈ j) : BishopEquiv (Λ.obj i) (Λ.obj j) where
  toFun := Λ.transport i j h
  invFun := Λ.transport j i (Setoid.symm h)
  left_inv x := Λ.transport_symm_comp h (Setoid.symm h) x
  right_inv y := Λ.transport_comp_symm h (Setoid.symm h) y
@[simp] lemma objEquiv_toFun {i j : I} (h : i ≈ j) :
    (Λ.objEquiv h).toFun = Λ.transport i j h := rfl
@[simp] lemma objEquiv_invFun {i j : I} (h : i ≈ j) :
    (Λ.objEquiv h).invFun = Λ.transport j i (Setoid.symm h) := rfl

/-- An `I`-family `Λ` is an *`I`-set of sets* if equivalent fibers imply equivalent indices. -/
def IsSetOfSets : Prop := ∀ ⦃i j : I⦄, (Λ.obj i).Equiv (Λ.obj j) → i ≈ j
/-- Definitional unfolding of `BishopFamily.IsSetOfSets`. -/
lemma isSetOfSets_def :
    Λ.IsSetOfSets = ∀ ⦃i j : I⦄, (Λ.obj i).Equiv (Λ.obj j) → i ≈ j := rfl
/-- Characterization of `BishopFamily.IsSetOfSets`. -/
lemma isSetOfSets_iff :
    Λ.IsSetOfSets ↔ ∀ ⦃i j : I⦄, (Λ.obj i).Equiv (Λ.obj j) → i ≈ j := Iff.rfl

/-- The constant `I`-family taking every index to a fixed Bishop set `A`. -/
def constFamily (I : BishopSet.{u}) (A : BishopSet.{v}) : BishopFamily.{v, u} I where
  obj _ := A
  transport _ _ _ := BishopFun.id A
  transport_id _ _ x := Setoid.refl x
  transport_comp _ _ _ x := Setoid.refl x
@[simp] lemma constFamily_obj (I : BishopSet.{u}) (A : BishopSet.{v}) (i : I) :
    (constFamily I A).obj i = A := rfl
@[simp] lemma constFamily_transport (I : BishopSet.{u}) (A : BishopSet.{v})
    {i j : I} (h : i ≈ j) : (constFamily I A).transport i j h = BishopFun.id A := rfl

end Basic

end BishopFamily

/-! ### Family Maps and Equivalence of Families -/

/-- A *family-map* between `I`-families `Λ` and `M` is a family of component Bishop functions
`app i : BishopFun (Λ.obj i) (M.obj i)` commuting with the transport maps. -/
structure BishopFamilyMap {I : BishopSet.{u}}
    (Λ : BishopFamily.{v, u} I) (M : BishopFamily.{w, u} I) where
  /-- The component Bishop function at index `i : I`. -/
  app : ∀ (i : I), BishopFun (Λ.obj i) (M.obj i)
  /-- Naturality of components with respect to transport along `i ≈ j`. -/
  naturality : ∀ ⦃i j : I⦄ (h : i ≈ j) (x : Λ.obj i),
    M.transport i j h (app i x) ≈ app j (Λ.transport i j h x)

namespace BishopFamilyMap

section

variable {I : BishopSet.{u}}
  {Λ : BishopFamily.{v, u} I} {M : BishopFamily.{w, u} I} {N : BishopFamily.{t, u} I}

/-- Extensionality for `BishopFamilyMap`: agreement on all component maps implies equality. -/
@[ext] lemma ext {Φ Ξ : BishopFamilyMap Λ M} (h : ∀ i : I, Φ.app i = Ξ.app i) : Φ = Ξ := by
  cases Φ
  cases Ξ
  congr
  funext i
  exact h i

/-- Pointwise Bishop equivalence on `BishopFamilyMap Λ M`. -/
instance instSetoid : Setoid (BishopFamilyMap Λ M) where
  r Φ Ξ := ∀ (i : I) (x : Λ.obj i), Φ.app i x ≈ Ξ.app i x
  iseqv :=
    ⟨fun Φ i x ↦ Setoid.refl (Φ.app i x),
      fun h i x ↦ Setoid.symm (h i x),
      fun h₁ h₂ i x ↦ Setoid.trans (h₁ i x) (h₂ i x)⟩
/-- Equivalence of `BishopFamilyMap`s holds pointwise on each fiber. -/
@[simp] lemma equiv_iff {Φ Ξ : BishopFamilyMap Λ M} :
    Φ ≈ Ξ ↔ ∀ (i : I) (x : Λ.obj i), Φ.app i x ≈ Ξ.app i x := Iff.rfl

/-- The Bishop set `Map_I(Λ, M)` of family-maps from `Λ` to `M`. -/
def mapSet (Λ : BishopFamily.{v, u} I) (M : BishopFamily.{w, u} I) :
    BishopSet.{max u v w} :=
  ⟨BishopFamilyMap Λ M, inferInstance⟩
/-- Equivalence in `BishopFamilyMap.mapSet Λ M` holds pointwise on each fiber. -/
@[simp] lemma mapSet_equiv_iff {Φ Ξ : mapSet Λ M} :
    Φ ≈ Ξ ↔ ∀ (i : I) (x : Λ.obj i), Φ.app i x ≈ Ξ.app i x := Iff.rfl

/-- The identity family-map on an `I`-family `Λ`. -/
def id (Λ : BishopFamily.{v, u} I) : BishopFamilyMap Λ Λ where
  app i := BishopFun.id (Λ.obj i)
  naturality _ _ h x := Setoid.refl (Λ.transport _ _ h x)
@[simp] lemma id_app (Λ : BishopFamily.{v, u} I) (i : I) :
    (BishopFamilyMap.id Λ).app i = BishopFun.id (Λ.obj i) := rfl

/-- Composition of family-maps `Ξ : BishopFamilyMap M N` and `Φ : BishopFamilyMap Λ M`. -/
def comp (Ξ : BishopFamilyMap M N) (Φ : BishopFamilyMap Λ M) : BishopFamilyMap Λ N where
  app i := (Ξ.app i).comp (Φ.app i)
  naturality i j h x := Setoid.trans (Ξ.naturality h (Φ.app i x))
    ((Ξ.app j).map_rel (Φ.naturality h x))
@[simp] lemma comp_app (Ξ : BishopFamilyMap M N) (Φ : BishopFamilyMap Λ M) (i : I) :
    (Ξ.comp Φ).app i = (Ξ.app i).comp (Φ.app i) := rfl
@[simp] lemma id_comp (Φ : BishopFamilyMap Λ M) : (BishopFamilyMap.id M).comp Φ = Φ := by
  ext i x; simp
@[simp] lemma comp_id (Φ : BishopFamilyMap Λ M) : Φ.comp (BishopFamilyMap.id Λ) = Φ := by
  ext i x; simp
@[simp] lemma comp_assoc {K : BishopFamily.{r, u} I}
    (Ψ : BishopFamilyMap N K) (Ξ : BishopFamilyMap M N) (Φ : BishopFamilyMap Λ M) :
    (Ψ.comp Ξ).comp Φ = Ψ.comp (Ξ.comp Φ) := rfl
/-- Composition of family-maps respects Bishop equivalence. -/
lemma comp_congr {Ξ₁ Ξ₂ : BishopFamilyMap M N} {Φ₁ Φ₂ : BishopFamilyMap Λ M}
    (hΞ : Ξ₁ ≈ Ξ₂) (hΦ : Φ₁ ≈ Φ₂) : Ξ₁.comp Φ₁ ≈ Ξ₂.comp Φ₂ :=
  fun i x ↦ Setoid.trans ((Ξ₁.app i).map_rel (hΦ i x)) (hΞ i (Φ₂.app i x))

end

end BishopFamilyMap

namespace BishopFamily

/-- Equality of `I`-families `Λ` and `M` witnessed by mutually inverse family-maps. -/
def Equiv {I : BishopSet.{u}} (Λ : BishopFamily.{v, u} I) (M : BishopFamily.{w, u} I) : Prop :=
  ∃ (Φ : BishopFamilyMap Λ M) (Ξ : BishopFamilyMap M Λ),
    Φ.comp Ξ ≈ BishopFamilyMap.id M ∧ Ξ.comp Φ ≈ BishopFamilyMap.id Λ
/-- Definitional unfolding of `BishopFamily.Equiv`. -/
lemma equiv_def {I : BishopSet.{u}} (Λ : BishopFamily.{v, u} I) (M : BishopFamily.{w, u} I) :
    Λ.Equiv M = (∃ (Φ : BishopFamilyMap Λ M) (Ξ : BishopFamilyMap M Λ),
      Φ.comp Ξ ≈ BishopFamilyMap.id M ∧ Ξ.comp Φ ≈ BishopFamilyMap.id Λ) := rfl
/-- Characterization of `BishopFamily.Equiv`. -/
lemma equiv_iff {I : BishopSet.{u}} (Λ : BishopFamily.{v, u} I) (M : BishopFamily.{w, u} I) :
    Λ.Equiv M ↔ ∃ (Φ : BishopFamilyMap Λ M) (Ξ : BishopFamilyMap M Λ),
      Φ.comp Ξ ≈ BishopFamilyMap.id M ∧ Ξ.comp Φ ≈ BishopFamilyMap.id Λ := Iff.rfl

/-- Reflexivity of `BishopFamily.Equiv`. -/
theorem equiv_refl {I : BishopSet.{u}} (Λ : BishopFamily.{v, u} I) : Λ.Equiv Λ :=
  ⟨BishopFamilyMap.id Λ, BishopFamilyMap.id Λ,
    fun _ x ↦ Setoid.refl x, fun _ x ↦ Setoid.refl x⟩

/-- Symmetry of `BishopFamily.Equiv`. -/
theorem equiv_symm {I : BishopSet.{u}} {Λ : BishopFamily.{v, u} I} {M : BishopFamily.{w, u} I}
    (h : Λ.Equiv M) : M.Equiv Λ := by
  obtain ⟨Φ, Ξ, hΦΞ, hΞΦ⟩ := h
  exact ⟨Ξ, Φ, hΞΦ, hΦΞ⟩

/-- Transitivity of `BishopFamily.Equiv`. -/
theorem equiv_trans {I : BishopSet.{u}}
    {Λ : BishopFamily.{v, u} I} {M : BishopFamily.{w, u} I} {N : BishopFamily.{t, u} I}
    (h₁ : Λ.Equiv M) (h₂ : M.Equiv N) : Λ.Equiv N :=
  let ⟨Φ₁, Ξ₁, h₁₁, h₁₂⟩ := h₁; let ⟨Φ₂, Ξ₂, h₂₁, h₂₂⟩ := h₂
  ⟨Φ₂.comp Φ₁, Ξ₁.comp Ξ₂,
    fun i z ↦ Setoid.trans ((Φ₂.app i).map_rel (h₁₁ i (Ξ₂.app i z))) (h₂₁ i z),
    fun i x ↦ Setoid.trans ((Ξ₁.app i).map_rel (h₂₂ i (Φ₁.app i x))) (h₁₂ i x)⟩

/-- Pullback (reindexing) of a `K`-family `F` along a Bishop function `h : BishopFun I K`. -/
def reIndex {I : BishopSet.{u}} {K : BishopSet.{w}}
    (F : BishopFamily.{v, w} K) (h : BishopFun I K) : BishopFamily.{v, u} I where
  obj i := F.obj (h i)
  transport _ _ hij := F.transport (h _) (h _) (h.map_rel hij)
  transport_id i hii x := F.transport_id (h i) (h.map_rel hii) x
  transport_comp hij hjk hik x :=
    F.transport_comp (h.map_rel hij) (h.map_rel hjk) (h.map_rel hik) x
@[simp] lemma reIndex_obj {I : BishopSet.{u}} {K : BishopSet.{w}}
    (F : BishopFamily.{v, w} K) (h : BishopFun I K) (i : I) :
    (F.reIndex h).obj i = F.obj (h i) := rfl
@[simp] lemma reIndex_transport {I : BishopSet.{u}} {K : BishopSet.{w}}
    (F : BishopFamily.{v, w} K) (h : BishopFun I K) {i j : I} (hij : i ≈ j) :
    (F.reIndex h).transport i j hij = F.transport (h i) (h j) (h.map_rel hij) := rfl

end BishopFamily

/-! ### Exterior Sum and Dependent Sections over a Set-Indexed Family -/

/-- The equivalence relation on the exterior sum `∑_{i ∈ I} Λ.obj i`. -/
def exteriorSumRel {I : BishopSet.{u}} (Λ : BishopFamily.{v, u} I)
    (p q : Σ i : I, Λ.obj i) : Prop :=
  ∃ h : p.1 ≈ q.1, Λ.transport p.1 q.1 h p.2 ≈ q.2

/-- The exterior sum relation `exteriorSumRel Λ` is an equivalence relation. -/
theorem exteriorSumRel_equivalence {I : BishopSet.{u}} (Λ : BishopFamily.{v, u} I) :
    Equivalence (exteriorSumRel Λ) where
  refl p := ⟨Setoid.refl p.1, Λ.transport_id p.1 (Setoid.refl p.1) p.2⟩
  symm {p q} hpq := by
    obtain ⟨h, hx⟩ := hpq
    refine ⟨Setoid.symm h, ?_⟩
    exact Setoid.trans ((Λ.transport q.1 p.1 (Setoid.symm h)).map_rel (Setoid.symm hx))
      (Λ.transport_symm_comp h (Setoid.symm h) p.2)
  trans {p q r} hpq hqr := by
    obtain ⟨hpq₁, hpq₂⟩ := hpq
    obtain ⟨hqr₁, hqr₂⟩ := hqr
    refine ⟨Setoid.trans hpq₁ hqr₁, ?_⟩
    have hstep := Setoid.trans
      (Setoid.symm (Λ.transport_comp hpq₁ hqr₁ (Setoid.trans hpq₁ hqr₁) p.2))
      ((Λ.transport q.1 r.1 hqr₁).map_rel hpq₂)
    exact Setoid.trans hstep hqr₂

/-- The *exterior union* (or disjoint union) `∑_{i ∈ I} Λ.obj i` of an `I`-family `Λ`. -/
def exteriorSum {I : BishopSet.{u}} (Λ : BishopFamily.{v, u} I) : BishopSet.{max u v} :=
  ⟨Σ i : I, Λ.obj i, ⟨exteriorSumRel Λ, exteriorSumRel_equivalence Λ⟩⟩

/-- Equivalence in `exteriorSum Λ` holds via a transport witness between fibers. -/
@[simp] lemma exteriorSum_equiv_iff {I : BishopSet.{u}} {Λ : BishopFamily.{v, u} I}
    {p q : exteriorSum Λ} : p ≈ q ↔ ∃ h : p.1 ≈ q.1, Λ.transport p.1 q.1 h p.2 ≈ q.2 :=
  Iff.rfl

/-- The coherence predicate defining dependent functions over an `I`-family `Λ`. -/
def IsDependentSection {I : BishopSet.{u}} (Λ : BishopFamily.{v, u} I)
    (Φ : BishopSet.depOpSet Λ.obj) : Prop :=
  ∀ ⦃i j : I⦄ (h : i ≈ j), Φ j ≈ Λ.transport i j h (Φ i)

/-- The coherence predicate `IsDependentSection Λ` is extensional on `BishopSet.depOpSet Λ.obj`. -/
theorem isExtensional_dependentSection {I : BishopSet.{u}} (Λ : BishopFamily.{v, u} I) :
    (BishopSet.depOpSet Λ.obj).IsExtensional (IsDependentSection Λ) := by
  intro Φ Ψ hΦΨ hΦ i j hij
  have h1 : Ψ j ≈ Φ j := Setoid.symm (hΦΨ j)
  have h2 : Φ j ≈ Λ.transport i j hij (Φ i) := hΦ hij
  have h3 : Λ.transport i j hij (Φ i) ≈ Λ.transport i j hij (Ψ i) :=
    (Λ.transport i j hij).map_rel (hΦΨ i)
  exact Setoid.trans h1 (Setoid.trans h2 h3)

/-- The Bishop set `∏_{i ∈ I} Λ.obj i` of dependent functions over an `I`-family `Λ`. -/
def dependentSection {I : BishopSet.{u}} (Λ : BishopFamily.{v, u} I) : BishopSet.{max u v} :=
  (BishopSet.depOpSet Λ.obj).extSubset (IsDependentSection Λ)

/-- Equivalence in `dependentSection Λ` holds pointwise at every index `i : I`. -/
@[simp] lemma dependentSection_equiv_iff {I : BishopSet.{u}} {Λ : BishopFamily.{v, u} I}
    {Φ Ψ : dependentSection Λ} : Φ ≈ Ψ ↔ ∀ i : I, Φ.1 i ≈ Ψ.1 i := Iff.rfl

/-- Auxiliary fiber selector on `ℕ` mapping `0` to `X` and `n + 1` to `Y`. -/
def twoFiber (X Y : BishopSet.{v}) : ℕ → BishopSet.{v}
  | 0 => X
  | _ + 1 => Y

/-- Auxiliary constructor for elements of `twoFiber X Y n` when `n = 0 ∨ n = 1`. -/
def twoFiberMk {X Y : BishopSet.{v}} (x : X) (y : Y) :
    ∀ (n : ℕ), n = 0 ∨ n = 1 → twoFiber X Y n
  | 0, _ => x
  | 1, _ => y
  | _ + 2, h => False.elim (by omega)

/-- The `twoSet`-indexed family pairing two Bishop sets `X` and `Y`. -/
def twoFamily (X Y : BishopSet.{v}) : BishopFamily.{v, 0} twoSet where
  obj i := twoFiber X Y i.1
  transport i j hij :=
    { toFun := fun x ↦
        (congrArg (fun n : ℕ ↦ (twoFiber X Y n).carrier) (twoSet_equiv_iff.mp hij)).mp x
      map_rel' := fun {_ _} hab ↦ by
        have h : i.1 = j.1 := twoSet_equiv_iff.mp hij
        cases i with | mk iv hi =>
        cases j with | mk jv hj =>
        dsimp only at h
        subst h
        exact hab }
  transport_id i hii x := by
    simp only [BishopFun.coe_mk]
    have heq : (twoSet_equiv_iff.mp hii) = rfl := Subsingleton.elim _ _
    rw [heq]
    exact Setoid.refl x
  transport_comp {i j k} hij hjk hik x := by
    have hij' : i.1 = j.1 := twoSet_equiv_iff.mp hij
    have hjk' : j.1 = k.1 := twoSet_equiv_iff.mp hjk
    cases i with | mk iv hi =>
    cases j with | mk jv hj =>
    cases k with | mk kv hk =>
    dsimp only at hij' hjk'
    subst hij' hjk'
    exact Setoid.refl _

/-- Dependent functions over `twoFamily X Y` are Bishop-isomorphic to `X.prod Y`. -/
def twoFamilyProdEquiv (X Y : BishopSet.{v}) :
    BishopEquiv (dependentSection (twoFamily X Y)) (X.prod Y) where
  toFun :=
    { toFun := fun Φ ↦ (Φ.1 ⟨(0 : ℕ), Or.inl rfl⟩, Φ.1 ⟨(1 : ℕ), Or.inr rfl⟩)
      map_rel' := fun _ _ h ↦ ⟨h ⟨(0 : ℕ), Or.inl rfl⟩, h ⟨(1 : ℕ), Or.inr rfl⟩⟩ }
  invFun :=
    { toFun := fun p ↦
        ⟨fun i ↦ twoFiberMk p.1 p.2 i.1 i.2,
         fun i j hij ↦ by
           have hij' : i.1 = j.1 := twoSet_equiv_iff.mp hij
           cases i with | mk iv hi =>
           cases j with | mk jv hj =>
           dsimp only at hij'
           subst hij'
           rcases hi with rfl | rfl
           · exact Setoid.refl p.1
           · exact Setoid.refl p.2⟩
      map_rel' := fun p q hpq i ↦ by
        cases i with | mk iv hi =>
        rcases hi with rfl | rfl
        · exact hpq.1
        · exact hpq.2 }
  left_inv Φ i := by
    cases i with | mk iv hi =>
    rcases hi with rfl | rfl
    · exact Setoid.refl _
    · exact Setoid.refl _
  right_inv p := ⟨Setoid.refl p.1, Setoid.refl p.2⟩

/-- The first projection `pr₁^Λ : ∑_{i ∈ I} Λ.obj i → I` as a Bishop function. -/
def fstProj {I : BishopSet.{u}} (Λ : BishopFamily.{v, u} I) :
    BishopFun (exteriorSum Λ) I where
  toFun p := p.1
  map_rel' _ _ h := h.1

@[simp] lemma fstProj_apply {I : BishopSet.{u}} (Λ : BishopFamily.{v, u} I) (p : exteriorSum Λ) :
    fstProj Λ p = p.1 := rfl

/-- The canonical family `Σ^Λ` indexed by `exteriorSum Λ` sending `(i, x)` to `Λ.obj i`. -/
def sigmaFamily {I : BishopSet.{u}} (Λ : BishopFamily.{v, u} I) :
    BishopFamily.{v, max u v} (exteriorSum Λ) where
  obj p := Λ.obj p.1
  transport _ _ h := Λ.transport _ _ h.1
  transport_id p hpp x := Λ.transport_id p.1 hpp.1 x
  transport_comp hpq hqr hpr x := Λ.transport_comp hpq.1 hqr.1 hpr.1 x

@[simp] lemma sigmaFamily_obj {I : BishopSet.{u}} (Λ : BishopFamily.{v, u} I)
    (p : exteriorSum Λ) : (sigmaFamily Λ).obj p = Λ.obj p.1 := rfl

/-- The second projection `pr₂^Λ` as a dependent section over `sigmaFamily Λ` (`Σ^Λ`). -/
def sndProj {I : BishopSet.{u}} (Λ : BishopFamily.{v, u} I) :
    dependentSection (sigmaFamily Λ) where
  val p := p.2
  property _ _ h := Setoid.symm h.2

/-! ### Mapping Properties of Exterior Sums and Dependent Sections -/

section MapProps

variable {I : BishopSet.{u}} {Λ : BishopFamily.{v, u} I} {M : BishopFamily.{w, u} I}

/-- Canonical insertion `e_i^Λ : Λ.obj i → ∑_{j ∈ I} Λ.obj j` at index `i : I`. -/
def incl (Λ : BishopFamily.{v, u} I) (i : I) : BishopFun (Λ.obj i) (exteriorSum Λ) where
  toFun x := ⟨i, x⟩
  map_rel' _ _ hx := ⟨Setoid.refl i, Setoid.trans (Λ.transport_id i (Setoid.refl i) _) hx⟩

@[simp] lemma incl_apply (Λ : BishopFamily.{v, u} I) (i : I) (x : Λ.obj i) :
    incl Λ i x = ⟨i, x⟩ := rfl

/-- Every canonical insertion `incl Λ i` into the exterior sum is a Bishop embedding. -/
theorem isEmbedding_incl (Λ : BishopFamily.{v, u} I) (i : I) : (incl Λ i).IsEmbedding := by
  intro x y hxy
  obtain ⟨hii, hx⟩ := hxy
  exact Setoid.trans (Setoid.symm (Λ.transport_id i hii x)) hx

/-- The induced map `ΣΨ : ∑_{i ∈ I} Λ.obj i → ∑_{i ∈ I} M.obj i` of a family-map `Ψ`. -/
def sigmaMap (Ψ : BishopFamilyMap Λ M) : BishopFun (exteriorSum Λ) (exteriorSum M) where
  toFun p := ⟨p.1, Ψ.app p.1 p.2⟩
  map_rel' p q hpq := by
    obtain ⟨h, hx⟩ := hpq
    refine ⟨h, Setoid.trans (Ψ.naturality h p.2) ?_⟩
    exact (Ψ.app q.1).map_rel hx

@[simp] lemma sigmaMap_apply (Ψ : BishopFamilyMap Λ M) (p : exteriorSum Λ) :
    sigmaMap Ψ p = ⟨p.1, Ψ.app p.1 p.2⟩ := rfl

/-- Naturality of the canonical insertion `incl` with respect to `sigmaMap Ψ`. -/
theorem sigmaMap_comp_incl (Ψ : BishopFamilyMap Λ M) (i : I) :
    (sigmaMap Ψ).comp (incl Λ i) ≈ (incl M i).comp (Ψ.app i) :=
  fun x ↦ Setoid.refl ((incl M i).comp (Ψ.app i) x)

/-- If every component `Ψ.app i` is an embedding, then `sigmaMap Ψ` is an embedding. -/
theorem isEmbedding_sigmaMap (Ψ : BishopFamilyMap Λ M)
    (hΨ : ∀ i : I, (Ψ.app i).IsEmbedding) : (sigmaMap Ψ).IsEmbedding := by
  intro p q hpq
  obtain ⟨h, hfx⟩ := hpq
  refine ⟨h, hΨ q.1 ?_⟩
  exact Setoid.trans (Setoid.symm (Ψ.naturality h p.2)) hfx

/-- Canonical projection `π_i^Λ : ∏_{j ∈ I} Λ.obj j → Λ.obj i` at index `i : I`. -/
def proj (Λ : BishopFamily.{v, u} I) (i : I) :
    BishopFun (dependentSection Λ) (Λ.obj i) where
  toFun Φ := Φ.1 i
  map_rel' _ _ h := h i

@[simp] lemma proj_apply (Λ : BishopFamily.{v, u} I) (i : I) (Φ : dependentSection Λ) :
    proj Λ i Φ = Φ.1 i := rfl

/-- The induced map `ΠΨ : ∏_{i ∈ I} Λ.obj i → ∏_{i ∈ I} M.obj i` of a family-map `Ψ`. -/
def piMap (Ψ : BishopFamilyMap Λ M) :
    BishopFun (dependentSection Λ) (dependentSection M) where
  toFun Φ :=
    ⟨fun i ↦ Ψ.app i (Φ.1 i), fun i j h ↦
      Setoid.trans ((Ψ.app j).map_rel (Φ.2 h)) (Setoid.symm (Ψ.naturality h (Φ.1 i)))⟩
  map_rel' _ _ hΦΞ i := (Ψ.app i).map_rel (hΦΞ i)

@[simp] lemma piMap_apply_val (Ψ : BishopFamilyMap Λ M) (Φ : dependentSection Λ) (i : I) :
    (piMap Ψ Φ).1 i = Ψ.app i (Φ.1 i) := rfl

/-- Naturality of the canonical projection `proj` with respect to `piMap Ψ`. -/
theorem proj_comp_piMap (Ψ : BishopFamilyMap Λ M) (i : I) :
    (proj M i).comp (piMap Ψ) ≈ (Ψ.app i).comp (proj Λ i) :=
  fun Φ ↦ Setoid.refl (Ψ.app i (Φ.1 i))

/-- If every component `Ψ.app i` is an embedding, then `piMap Ψ` is an embedding. -/
theorem isEmbedding_piMap (Ψ : BishopFamilyMap Λ M)
    (hΨ : ∀ i : I, (Ψ.app i).IsEmbedding) : (piMap Ψ).IsEmbedding :=
  fun _ _ h i ↦ hΨ i (h i)

end MapProps

/-! ### Directed Bishop Sets, Moduli of Directedness, and Cofinal Subsets -/

/-- A *Bishop preorder* is a Bishop set `set` equipped with a reflexive, transitive,
extensional binary relation `le`. -/
structure BishopPreorder where
  /-- The underlying Bishop set. -/
  set : BishopSet.{u}
  /-- The `LE` instance carrying the preorder relation on `set`. -/
  leRel : LE set
  /-- Compatibility of `leRel` with Bishop equality in both arguments. -/
  le_ext : ∀ ⦃i j i' j' : set⦄, i ≈ i' → j ≈ j' → leRel.le i j → leRel.le i' j'
  /-- Reflexivity of `leRel`. -/
  le_refl : ∀ i : set, leRel.le i i
  /-- Transitivity of `leRel`. -/
  le_trans : ∀ ⦃i j k : set⦄, leRel.le i j → leRel.le j k → leRel.le i k

namespace BishopPreorder

/-- The preorder relation `i ≼ j` on a `BishopPreorder`. -/
def le (I : BishopPreorder.{u}) (i j : I.set) : Prop := I.leRel.le i j

/-- Definitional unfolding of `BishopPreorder.le`. -/
lemma le_def (I : BishopPreorder.{u}) (i j : I.set) : I.le i j = I.leRel.le i j := rfl

/-- A Bishop preorder is a *poset* if `le` is antisymmetric up to Bishop equality. -/
def IsPoset (I : BishopPreorder.{u}) : Prop :=
  ∀ ⦃i j : I.set⦄, I.le i j → I.le j i → i ≈ j
lemma isPoset_def (I : BishopPreorder.{u}) :
    I.IsPoset = ∀ ⦃i j : I.set⦄, I.le i j → I.le j i → i ≈ j := rfl
lemma isPoset_iff (I : BishopPreorder.{u}) :
    I.IsPoset ↔ ∀ ⦃i j : I.set⦄, I.le i j → I.le j i → i ≈ j := Iff.rfl

/-- A Bishop preorder is *directed* if every two elements admit a common upper bound. -/
def IsDirected (I : BishopPreorder.{u}) : Prop :=
  ∀ i j : I.set, ∃ k : I.set, I.le i k ∧ I.le j k
lemma isDirected_def (I : BishopPreorder.{u}) :
    I.IsDirected = ∀ i j : I.set, ∃ k : I.set, I.le i k ∧ I.le j k := rfl
lemma isDirected_iff (I : BishopPreorder.{u}) :
    I.IsDirected ↔ ∀ i j : I.set, ∃ k : I.set, I.le i k ∧ I.le j k := Iff.rfl

/-- A Bishop preorder is *inverse-directed* if every two elements admit a common lower bound. -/
def IsInverseDirected (I : BishopPreorder.{u}) : Prop :=
  ∀ i j : I.set, ∃ k : I.set, I.le k i ∧ I.le k j
lemma isInverseDirected_def (I : BishopPreorder.{u}) :
    I.IsInverseDirected = ∀ i j : I.set, ∃ k : I.set, I.le k i ∧ I.le k j := rfl
lemma isInverseDirected_iff (I : BishopPreorder.{u}) :
    I.IsInverseDirected ↔ ∀ i j : I.set, ∃ k : I.set, I.le k i ∧ I.le k j := Iff.rfl

/-- The covariant diagonal `D^≼(I) = {(i, j) ∈ I × I | i ≼ j}`. -/
def covariantDiag (I : BishopPreorder.{u}) : BishopSet.{u} :=
  (I.set.prod I.set).extSubset (fun p ↦ I.le p.1 p.2)
@[simp] lemma covariantDiag_equiv_iff (I : BishopPreorder.{u}) {a b : I.covariantDiag} :
    a ≈ b ↔ a.1.1 ≈ b.1.1 ∧ a.1.2 ≈ b.1.2 := Iff.rfl
/-- Extensionality of the covariant diagonal relation on `I × I`. -/
theorem isExtensional_covariantDiag (I : BishopPreorder.{u}) :
    (I.set.prod I.set).IsExtensional (fun p ↦ I.le p.1 p.2) :=
  fun _ _ hpq hp ↦ I.le_ext hpq.1 hpq.2 hp

/-- The contravariant diagonal `D^≽(I) = {(j, i) ∈ I × I | i ≼ j}`. -/
def contravariantDiag (I : BishopPreorder.{u}) : BishopSet.{u} :=
  (I.set.prod I.set).extSubset (fun p ↦ I.le p.2 p.1)
@[simp] lemma contravariantDiag_equiv_iff (I : BishopPreorder.{u}) {a b : I.contravariantDiag} :
    a ≈ b ↔ a.1.1 ≈ b.1.1 ∧ a.1.2 ≈ b.1.2 := Iff.rfl
/-- Extensionality of the contravariant diagonal relation on `I × I`. -/
theorem isExtensional_contravariantDiag (I : BishopPreorder.{u}) :
    (I.set.prod I.set).IsExtensional (fun p ↦ I.le p.2 p.1) :=
  fun _ _ hpq hp ↦ I.le_ext hpq.2 hpq.1 hp

/-- The `≼`-upper set `I_{ij}^≼ = {k ∈ I | i ≼ k ∧ j ≼ k}`. -/
def upperSet (I : BishopPreorder.{u}) (i j : I.set) : BishopSet.{u} :=
  I.set.extSubset (fun k ↦ I.le i k ∧ I.le j k)
@[simp] lemma upperSet_equiv_iff (I : BishopPreorder.{u}) (i j : I.set)
    {a b : I.upperSet i j} : a ≈ b ↔ a.1 ≈ b.1 := Iff.rfl
/-- Extensionality of the upper-bound predicate defining `upperSet I i j`. -/
theorem isExtensional_upperSet (I : BishopPreorder.{u}) (i j : I.set) :
    I.set.IsExtensional (fun k ↦ I.le i k ∧ I.le j k) :=
  fun _ _ hkk' hk ↦ ⟨I.le_ext (Setoid.refl i) hkk' hk.1, I.le_ext (Setoid.refl j) hkk' hk.2⟩

/-- The canonical Bishop preorder on `BishopSet.nat` under `≤`. -/
def nat : BishopPreorder where
  set := BishopSet.nat
  leRel := ⟨fun (i j : ℕ) ↦ i ≤ j⟩
  le_ext (i j i' j' : ℕ) hii' hjj' hij := by
    have h1 : i = i' := BishopSet.nat_equiv_iff.mp hii'
    have h2 : j = j' := BishopSet.nat_equiv_iff.mp hjj'
    subst h1 h2
    exact hij
  le_refl (i : ℕ) := Nat.le_refl i
  le_trans _ _ _ hij hjk := Nat.le_trans hij hjk
@[simp] lemma nat_le_iff {i j : BishopPreorder.nat.set} :
    BishopPreorder.nat.le i j ↔ Nat.le i j := Iff.rfl
/-- `BishopPreorder.nat` is a poset. -/
theorem nat_isPoset : BishopPreorder.nat.IsPoset :=
  fun _ _ hij hji ↦ BishopSet.nat_equiv_iff.mpr (Nat.le_antisymm hij hji)

end BishopPreorder

/-- A *directed Bishop set* is a Bishop preorder where every pair admits an upper bound. -/
structure BishopDirectedSet where
  /-- The underlying Bishop set. -/
  set : BishopSet.{u}
  /-- The `LE` instance carrying the preorder relation on `set`. -/
  leRel : LE set
  /-- Compatibility of `leRel` with Bishop equality in both arguments. -/
  le_ext : ∀ ⦃i j i' j' : set⦄, i ≈ i' → j ≈ j' → leRel.le i j → leRel.le i' j'
  /-- Reflexivity of `leRel`. -/
  le_refl : ∀ i : set, leRel.le i i
  /-- Transitivity of `leRel`. -/
  le_trans : ∀ ⦃i j k : set⦄, leRel.le i j → leRel.le j k → leRel.le i k
  /-- Directedness: any two indices share an upper bound. -/
  directed : ∀ i j : set, ∃ k : set, leRel.le i k ∧ leRel.le j k

namespace BishopDirectedSet

/-- The preorder relation `i ≼ j` on a `BishopDirectedSet`. -/
def le (I : BishopDirectedSet.{u}) (i j : I.set) : Prop := I.leRel.le i j
/-- Definitional unfolding of `BishopDirectedSet.le`. -/
lemma le_def (I : BishopDirectedSet.{u}) (i j : I.set) : I.le i j = I.leRel.le i j := rfl

/-- Forget directedness to view a `BishopDirectedSet` as a `BishopPreorder`. -/
def toBishopPreorder (I : BishopDirectedSet.{u}) : BishopPreorder.{u} where
  set := I.set
  leRel := I.leRel
  le_ext := I.le_ext
  le_refl := I.le_refl
  le_trans := I.le_trans
@[simp] lemma toBishopPreorder_set (I : BishopDirectedSet.{u}) :
    I.toBishopPreorder.set = I.set := rfl
@[simp] lemma toBishopPreorder_le (I : BishopDirectedSet.{u}) {i j : I.set} :
    I.toBishopPreorder.le i j = I.le i j := rfl

/-- The canonical directed Bishop set on `BishopSet.nat` under `≤`. -/
def nat : BishopDirectedSet.{0} where
  set := BishopSet.nat
  leRel := ⟨fun (i j : ℕ) ↦ i ≤ j⟩
  le_ext := BishopPreorder.nat.le_ext
  le_refl := BishopPreorder.nat.le_refl
  le_trans := BishopPreorder.nat.le_trans
  directed (i j : ℕ) := ⟨(Nat.max i j : ℕ), Nat.le_max_left i j, Nat.le_max_right i j⟩
@[simp] lemma nat_set : BishopDirectedSet.nat.set = BishopSet.nat := rfl
@[simp] lemma nat_le_iff {i j : BishopDirectedSet.nat.set} :
    BishopDirectedSet.nat.le i j ↔ Nat.le i j := Iff.rfl

end BishopDirectedSet

/-- A *modulus of directedness* on a poset `I` is a Bishop function `δ : I × I → I` giving
a canonical associative join-like upper bound. -/
structure ModulusOfDirectedness (I : BishopPreorder.{u}) where
  /-- Witness that `I` is a poset. -/
  isPoset : I.IsPoset
  /-- The binary modulus operation `I × I → I`. -/
  δ : BishopFun (I.set.prod I.set) I.set
  /-- `δ (i, j)` bounds `i` and `j` from above. -/
  δ₁ : ∀ i j : I.set, I.le i (δ (i, j)) ∧ I.le j (δ (i, j))
  /-- When `i ≼ j`, `δ (i, j) ≈ δ (j, i) ≈ j`. -/
  δ₂ : ∀ ⦃i j : I.set⦄, I.le i j → δ (i, j) ≈ j ∧ δ (j, i) ≈ j
  /-- Associativity of `δ` up to Bishop equality. -/
  δ₃ : ∀ i j k : I.set, δ (δ (i, j), k) ≈ δ (i, δ (j, k))

namespace ModulusOfDirectedness

/-- Any poset carrying a modulus of directedness is a `BishopDirectedSet`. -/
def toDirectedSet {I : BishopPreorder.{u}} (M : ModulusOfDirectedness I) :
    BishopDirectedSet.{u} where
  set := I.set
  leRel := I.leRel
  le_ext := I.le_ext
  le_refl := I.le_refl
  le_trans := I.le_trans
  directed i j := ⟨M.δ (i, j), M.δ₁ i j⟩

/-- The canonical modulus of directedness `max` on `BishopPreorder.nat`. -/
def natModulus : ModulusOfDirectedness BishopPreorder.nat where
  isPoset := BishopPreorder.nat_isPoset
  δ :=
    { toFun := fun (p : ℕ × ℕ) ↦ (Nat.max p.1 p.2 : ℕ)
      map_rel' := fun (p q : ℕ × ℕ) hpq ↦ by
        have h1 : p.1 = q.1 := BishopSet.nat_equiv_iff.mp hpq.1
        have h2 : p.2 = q.2 := BishopSet.nat_equiv_iff.mp hpq.2
        change Nat.max p.1 p.2 = Nat.max q.1 q.2
        rw [h1, h2] }
  δ₁ (i j : ℕ) := ⟨Nat.le_max_left i j, Nat.le_max_right i j⟩
  δ₂ (i j : ℕ) hij :=
    ⟨BishopSet.nat_equiv_iff.mpr (Nat.max_eq_right hij),
     BishopSet.nat_equiv_iff.mpr (Nat.max_eq_left hij)⟩
  δ₃ (i j k : ℕ) := BishopSet.nat_equiv_iff.mpr (Nat.max_assoc i j k)

end ModulusOfDirectedness

end Families

/-- A *cofinal subset* of a directed Bishop set `I` consists of a `BishopSubset` `sub` of
`I.set` equipped with a modulus of cofinality `cof : I.set → sub.carrier` avoiding dependent
choice. -/
structure BishopCofinalSubset.{v, u} (I : BishopDirectedSet.{u}) where
  /-- The underlying Bishop subset `(J, e) ⊆ I.set`. -/
  sub : BishopSubset.{v, u} I.set
  /-- The modulus of cofinality `cof_J : I → J`. -/
  cof : BishopFun I.set sub.carrier
  /-- `(Cof₁)`: `cof_J (e j) ≈ j` for every `j ∈ J`. -/
  cof₁ : ∀ j : sub.carrier, cof (sub.emb j) ≈ j
  /-- `(Cof₂)`: `cof_J` is monotone with respect to the induced preorder on `J`. -/
  cof₂ : ∀ ⦃i i' : I.set⦄, I.le i i' → I.le (sub.emb (cof i)) (sub.emb (cof i'))
  /-- `(Cof₃)`: `i ≼ e (cof_J i)` for every `i ∈ I`. -/
  cof₃ : ∀ i : I.set, I.le i (sub.emb (cof i))

section Cofinal

universe u v w t

namespace BishopCofinalSubset

/-- The induced preorder relation on a cofinal subset `J` of `I`. -/
def inducedLe {I : BishopDirectedSet.{u}} (J : BishopCofinalSubset.{v, u} I)
    (j j' : J.sub.carrier) : Prop :=
  I.le (J.sub.emb j) (J.sub.emb j')

/-- Characterization of the induced preorder on a cofinal subset. -/
@[simp] lemma inducedLe_iff {I : BishopDirectedSet.{u}} (J : BishopCofinalSubset.{v, u} I)
    {j j' : J.sub.carrier} : J.inducedLe j j' ↔ I.le (J.sub.emb j) (J.sub.emb j') := Iff.rfl

/-- A cofinal subset `J` of a directed set `I` is itself directed under `inducedLe`. -/
def toDirectedSet {I : BishopDirectedSet.{u}} (J : BishopCofinalSubset.{v, u} I) :
    BishopDirectedSet.{v} where
  set := J.sub.carrier
  leRel := ⟨J.inducedLe⟩
  le_ext _ _ _ _ h₁ h₂ hij := I.le_ext (J.sub.emb.map_rel h₁) (J.sub.emb.map_rel h₂) hij
  le_refl j := I.le_refl (J.sub.emb j)
  le_trans _ _ _ h₁ h₂ := I.le_trans h₁ h₂
  directed j j' := by
    obtain ⟨i, hi₁, hi₂⟩ := I.directed (J.sub.emb j) (J.sub.emb j')
    exact ⟨J.cof i, I.le_trans hi₁ (J.cof₃ i), I.le_trans hi₂ (J.cof₃ i)⟩

@[simp] lemma toDirectedSet_set {I : BishopDirectedSet.{u}}
    (J : BishopCofinalSubset.{v, u} I) : J.toDirectedSet.set = J.sub.carrier := rfl

@[simp] lemma toDirectedSet_le_iff {I : BishopDirectedSet.{u}}
    (J : BishopCofinalSubset.{v, u} I) {j j' : J.sub.carrier} :
    J.toDirectedSet.le j j' ↔ I.le (J.sub.emb j) (J.sub.emb j') := Iff.rfl

end BishopCofinalSubset

/-- Cofinality assignment on `ℕ` mapping `n` to `n` if even and `n + 1` if odd. -/
def evenCofFun (n : ℕ) : ℕ := if n % 2 = 0 then n else n + 1

/-- Every output of `evenCofFun` is even. -/
theorem evenCofFun_mod (n : ℕ) : evenCofFun n % 2 = 0 := by
  unfold evenCofFun
  split_ifs with h <;> omega

/-- `evenCofFun` fixes even natural numbers. -/
lemma evenCofFun_of_mod {n : ℕ} (h : n % 2 = 0) : evenCofFun n = n := by
  unfold evenCofFun
  split_ifs
  rfl

/-- The subset of even natural numbers inside `BishopSet.nat`. -/
def evenNatSubset : BishopSubset.{0, 0} BishopSet.nat :=
  BishopSubset.ofExtSubset BishopSet.nat (fun n : ℕ ↦ n % 2 = 0)

/-- The even natural numbers form a cofinal subset of `(ℕ, ≤)` via `n ↦ n` (even) / `n + 1`
(odd). -/
def evenNatCofinal : BishopCofinalSubset.{0, 0} BishopDirectedSet.nat where
  sub := evenNatSubset
  cof :=
    { toFun := fun (n : ℕ) ↦ ⟨evenCofFun n, evenCofFun_mod n⟩
      map_rel' := fun (n m : ℕ) hnm ↦ by
        have h : n = m := BishopSet.nat_equiv_iff.mp hnm
        change evenCofFun n = evenCofFun m
        rw [h] }
  cof₁ j := by
    change evenCofFun j.1 = (j.1 : ℕ)
    exact evenCofFun_of_mod j.2
  cof₂ (i i' : ℕ) hii' := by
    have h : i ≤ i' := hii'
    change evenCofFun i ≤ evenCofFun i'
    unfold evenCofFun
    split_ifs <;> omega
  cof₃ (i : ℕ) := by
    change i ≤ evenCofFun i
    unfold evenCofFun
    split_ifs <;> omega

end Cofinal

/-! ### Covariant Direct Families of Bishop Sets -/

/-- A *direct family of Bishop sets* indexed by a directed set `I` assigns a Bishop set
`obj i` to each `i : I.set` and a transport Bishop function `transport h : obj i → obj j` for
each `h : I.le i j`, satisfying identity and composition laws. -/
structure DirectBishopFamily.{v, u} (I : BishopDirectedSet.{u}) where
  /-- The fiber Bishop set at index `i : I.set`. -/
  obj : I.set → BishopSet.{v}
  /-- Transport Bishop function along `h : I.le i j`. -/
  transport : ∀ ⦃i j : I.set⦄, I.le i j → BishopFun (obj i) (obj j)
  /-- Transport along reflexivity `I.le i i` acts as the identity up to Bishop equality. -/
  transport_id : ∀ (i : I.set) (h : I.le i i) (x : obj i), transport h x ≈ x
  /-- Transport composes coherently along transitivity of `I.le`. -/
  transport_comp : ∀ {i j k : I.set} (hij : I.le i j) (hjk : I.le j k) (hik : I.le i k)
    (x : obj i), transport hjk (transport hij x) ≈ transport hik x

section DirectFamilies

universe u v w t r

namespace DirectBishopFamily

section Basic

variable {I : BishopDirectedSet.{u}} (Λ : DirectBishopFamily.{v, u} I)

/-- Transport along two proofs of `I.le i j` gives equal Bishop functions. -/
@[simp] lemma transport_congr_proof {i j : I.set} (h₁ h₂ : I.le i j) :
    Λ.transport h₁ = Λ.transport h₂ := rfl

/-- If `i ≈ j`, then `I.le i j`, and the transport maps along `i ≈ j` form a `BishopEquiv`. -/
def objEquivOfRel {i j : I.set} (h : i ≈ j) : BishopEquiv (Λ.obj i) (Λ.obj j) where
  toFun := Λ.transport (I.le_ext (Setoid.refl i) h (I.le_refl i))
  invFun := Λ.transport (I.le_ext h (Setoid.refl i) (I.le_refl i))
  left_inv x := Setoid.trans
    (Λ.transport_comp (I.le_ext (Setoid.refl i) h (I.le_refl i))
      (I.le_ext h (Setoid.refl i) (I.le_refl i)) (I.le_refl i) x)
    (Λ.transport_id i (I.le_refl i) x)
  right_inv y := Setoid.trans
    (Λ.transport_comp (I.le_ext h (Setoid.refl i) (I.le_refl i))
      (I.le_ext (Setoid.refl i) h (I.le_refl i)) (I.le_refl j) y)
    (Λ.transport_id j (I.le_refl j) y)

/-- The constant direct family over `I` with constant fiber `X`. -/
def constDirectFamily (I : BishopDirectedSet.{u}) (X : BishopSet.{v}) :
    DirectBishopFamily.{v, u} I where
  obj _ := X
  transport _ _ _ := BishopFun.id X
  transport_id _ _ x := Setoid.refl x
  transport_comp _ _ _ x := Setoid.refl x
@[simp] lemma constDirectFamily_obj (I : BishopDirectedSet.{u}) (X : BishopSet.{v})
    (i : I.set) : (constDirectFamily I X).obj i = X := rfl
@[simp] lemma constDirectFamily_transport (I : BishopDirectedSet.{u}) (X : BishopSet.{v})
    {i j : I.set} (h : I.le i j) :
    (constDirectFamily I X).transport h = BishopFun.id X := rfl

/-- Restrict a direct family over `I` to a cofinal subset `J`. -/
def reIndexCofinal (J : BishopCofinalSubset.{w, u} I) :
    DirectBishopFamily.{v, w} J.toDirectedSet where
  obj j := Λ.obj (J.sub.emb j)
  transport _ _ hij := Λ.transport hij
  transport_id j hjj x := Λ.transport_id (J.sub.emb j) hjj x
  transport_comp hij hjk hik x := Λ.transport_comp hij hjk hik x
@[simp] lemma reIndexCofinal_obj (J : BishopCofinalSubset.{w, u} I) (j : J.sub.carrier) :
    (Λ.reIndexCofinal J).obj j = Λ.obj (J.sub.emb j) := rfl
@[simp] lemma reIndexCofinal_transport (J : BishopCofinalSubset.{w, u} I)
    {j j' : J.sub.carrier} (h : J.toDirectedSet.le j j') :
    (Λ.reIndexCofinal J).transport h = Λ.transport h := rfl

end Basic

end DirectBishopFamily

/-- A *direct family-map* `Ψ : Λ ⇒ M` between direct families over `I` consists of component
Bishop functions `app i : BishopFun (Λ.obj i) (M.obj i)` commuting with all transport maps. -/
structure DirectBishopFamilyMap {I : BishopDirectedSet.{u}}
    (Λ : DirectBishopFamily.{v, u} I) (M : DirectBishopFamily.{w, u} I) where
  /-- The component Bishop function at index `i : I.set`. -/
  app : ∀ (i : I.set), BishopFun (Λ.obj i) (M.obj i)
  /-- Naturality with respect to transport along `h : I.le i j`. -/
  naturality : ∀ ⦃i j : I.set⦄ (h : I.le i j) (x : Λ.obj i),
    M.transport h (app i x) ≈ app j (Λ.transport h x)

namespace DirectBishopFamilyMap

section

variable {I : BishopDirectedSet.{u}}
  {Λ : DirectBishopFamily.{v, u} I} {M : DirectBishopFamily.{w, u} I}
  {N : DirectBishopFamily.{t, u} I}

/-- Extensionality for `DirectBishopFamilyMap`. -/
@[ext] lemma ext {Φ Ξ : DirectBishopFamilyMap Λ M} (h : ∀ i : I.set, Φ.app i = Ξ.app i) :
    Φ = Ξ := by
  cases Φ
  cases Ξ
  congr
  funext i
  exact h i

/-- Pointwise Bishop equivalence on `DirectBishopFamilyMap Λ M`. -/
instance instSetoid : Setoid (DirectBishopFamilyMap Λ M) where
  r Φ Ξ := ∀ (i : I.set) (x : Λ.obj i), Φ.app i x ≈ Ξ.app i x
  iseqv :=
    ⟨fun Φ i x ↦ Setoid.refl (Φ.app i x),
      fun h i x ↦ Setoid.symm (h i x),
      fun h₁ h₂ i x ↦ Setoid.trans (h₁ i x) (h₂ i x)⟩
/-- Equivalence of `DirectBishopFamilyMap`s holds pointwise on each fiber. -/
@[simp] lemma equiv_iff {Φ Ξ : DirectBishopFamilyMap Λ M} :
    Φ ≈ Ξ ↔ ∀ (i : I.set) (x : Λ.obj i), Φ.app i x ≈ Ξ.app i x := Iff.rfl

/-- The Bishop set `Map_{(I, ≼)}(Λ, M)` of direct family-maps from `Λ` to `M`. -/
def mapSet (Λ : DirectBishopFamily.{v, u} I) (M : DirectBishopFamily.{w, u} I) :
    BishopSet.{max u v w} :=
  ⟨DirectBishopFamilyMap Λ M, inferInstance⟩
/-- Equivalence in `DirectBishopFamilyMap.mapSet Λ M` holds pointwise on each fiber. -/
@[simp] lemma mapSet_equiv_iff {Φ Ξ : mapSet Λ M} :
    Φ ≈ Ξ ↔ ∀ (i : I.set) (x : Λ.obj i), Φ.app i x ≈ Ξ.app i x := Iff.rfl

/-- The identity direct family-map on `Λ`. -/
def id (Λ : DirectBishopFamily.{v, u} I) : DirectBishopFamilyMap Λ Λ where
  app i := BishopFun.id (Λ.obj i)
  naturality _ _ h x := Setoid.refl (Λ.transport h x)
@[simp] lemma id_app (Λ : DirectBishopFamily.{v, u} I) (i : I.set) :
    (DirectBishopFamilyMap.id Λ).app i = BishopFun.id (Λ.obj i) := rfl

/-- Composition of direct family-maps `Ξ` and `Φ`. -/
def comp (Ξ : DirectBishopFamilyMap M N) (Φ : DirectBishopFamilyMap Λ M) :
    DirectBishopFamilyMap Λ N where
  app i := (Ξ.app i).comp (Φ.app i)
  naturality _ _ h x := Setoid.trans (Ξ.naturality h (Φ.app _ x))
    ((Ξ.app _).map_rel (Φ.naturality h x))
@[simp] lemma comp_app (Ξ : DirectBishopFamilyMap M N) (Φ : DirectBishopFamilyMap Λ M)
    (i : I.set) : (Ξ.comp Φ).app i = (Ξ.app i).comp (Φ.app i) := rfl
@[simp] lemma id_comp (Φ : DirectBishopFamilyMap Λ M) :
    (DirectBishopFamilyMap.id M).comp Φ = Φ := by ext i x; simp
@[simp] lemma comp_id (Φ : DirectBishopFamilyMap Λ M) :
    Φ.comp (DirectBishopFamilyMap.id Λ) = Φ := by ext i x; simp
@[simp] lemma comp_assoc {K : DirectBishopFamily.{r, u} I}
    (Ψ : DirectBishopFamilyMap N K) (Ξ : DirectBishopFamilyMap M N)
    (Φ : DirectBishopFamilyMap Λ M) :
    (Ψ.comp Ξ).comp Φ = Ψ.comp (Ξ.comp Φ) := rfl
/-- Composition of direct family-maps respects Bishop equivalence. -/
lemma comp_congr {Ξ₁ Ξ₂ : DirectBishopFamilyMap M N} {Φ₁ Φ₂ : DirectBishopFamilyMap Λ M}
    (hΞ : Ξ₁ ≈ Ξ₂) (hΦ : Φ₁ ≈ Φ₂) : Ξ₁.comp Φ₁ ≈ Ξ₂.comp Φ₂ :=
  fun i x ↦ Setoid.trans ((Ξ₁.app i).map_rel (hΦ i x)) (hΞ i (Φ₂.app i x))

end

end DirectBishopFamilyMap

namespace DirectBishopFamily

/-- Equivalence of direct families `Λ` and `M` via mutually inverse direct family-maps. -/
def Equiv {I : BishopDirectedSet.{u}}
    (Λ : DirectBishopFamily.{v, u} I) (M : DirectBishopFamily.{w, u} I) : Prop :=
  ∃ (Φ : DirectBishopFamilyMap Λ M) (Ξ : DirectBishopFamilyMap M Λ),
    Φ.comp Ξ ≈ DirectBishopFamilyMap.id M ∧ Ξ.comp Φ ≈ DirectBishopFamilyMap.id Λ
/-- Definitional unfolding of `DirectBishopFamily.Equiv`. -/
lemma equiv_def {I : BishopDirectedSet.{u}}
    (Λ : DirectBishopFamily.{v, u} I) (M : DirectBishopFamily.{w, u} I) :
    Λ.Equiv M = (∃ (Φ : DirectBishopFamilyMap Λ M) (Ξ : DirectBishopFamilyMap M Λ),
      Φ.comp Ξ ≈ DirectBishopFamilyMap.id M ∧ Ξ.comp Φ ≈ DirectBishopFamilyMap.id Λ) := rfl
/-- Characterization of `DirectBishopFamily.Equiv`. -/
lemma equiv_iff {I : BishopDirectedSet.{u}}
    (Λ : DirectBishopFamily.{v, u} I) (M : DirectBishopFamily.{w, u} I) :
    Λ.Equiv M ↔ ∃ (Φ : DirectBishopFamilyMap Λ M) (Ξ : DirectBishopFamilyMap M Λ),
      Φ.comp Ξ ≈ DirectBishopFamilyMap.id M ∧ Ξ.comp Φ ≈ DirectBishopFamilyMap.id Λ := Iff.rfl

/-- Reflexivity of `DirectBishopFamily.Equiv`. -/
theorem equiv_refl {I : BishopDirectedSet.{u}} (Λ : DirectBishopFamily.{v, u} I) :
    Λ.Equiv Λ :=
  ⟨DirectBishopFamilyMap.id Λ, DirectBishopFamilyMap.id Λ,
    fun _ x ↦ Setoid.refl x, fun _ x ↦ Setoid.refl x⟩

/-- Symmetry of `DirectBishopFamily.Equiv`. -/
theorem equiv_symm {I : BishopDirectedSet.{u}}
    {Λ : DirectBishopFamily.{v, u} I} {M : DirectBishopFamily.{w, u} I}
    (h : Λ.Equiv M) : M.Equiv Λ := by
  obtain ⟨Φ, Ξ, hΦΞ, hΞΦ⟩ := h
  exact ⟨Ξ, Φ, hΞΦ, hΦΞ⟩

/-- Transitivity of `DirectBishopFamily.Equiv`. -/
theorem equiv_trans {I : BishopDirectedSet.{u}}
    {Λ : DirectBishopFamily.{v, u} I} {M : DirectBishopFamily.{w, u} I}
    {N : DirectBishopFamily.{t, u} I} (h₁ : Λ.Equiv M) (h₂ : M.Equiv N) : Λ.Equiv N :=
  let ⟨Φ₁, Ξ₁, h₁₁, h₁₂⟩ := h₁; let ⟨Φ₂, Ξ₂, h₂₁, h₂₂⟩ := h₂
  ⟨Φ₂.comp Φ₁, Ξ₁.comp Ξ₂,
    fun i z ↦ Setoid.trans ((Φ₂.app i).map_rel (h₁₁ i (Ξ₂.app i z))) (h₂₁ i z),
    fun i x ↦ Setoid.trans ((Ξ₁.app i).map_rel (h₂₂ i (Φ₁.app i x))) (h₁₂ i x)⟩

end DirectBishopFamily

/-! ### Direct Sum and Dependent Product of a Direct Family -/

/-- The equivalence relation on the direct sum `∑^≼_{i ∈ I} Λ.obj i`. -/
def directSumRel {I : BishopDirectedSet.{u}} (Λ : DirectBishopFamily.{v, u} I)
    (p q : Σ i : I.set, Λ.obj i) : Prop :=
  ∃ (k : I.set) (hp : I.le p.1 k) (hq : I.le q.1 k), Λ.transport hp p.2 ≈ Λ.transport hq q.2

/-- The direct sum relation `directSumRel Λ` is an equivalence relation. -/
theorem directSumRel_equivalence {I : BishopDirectedSet.{u}} (Λ : DirectBishopFamily.{v, u} I) :
    Equivalence (directSumRel Λ) where
  refl p := ⟨p.1, I.le_refl p.1, I.le_refl p.1, Setoid.refl _⟩
  symm {p q} hpq := by
    obtain ⟨k, hp, hq, h⟩ := hpq
    exact ⟨k, hq, hp, Setoid.symm h⟩
  trans {p q r} hpq hqr := by
    obtain ⟨k, hpk, hqk, h₁⟩ := hpq
    obtain ⟨k', hqk', hrk', h₂⟩ := hqr
    obtain ⟨k'', hkk'', hk'k''⟩ := I.directed k k'
    have hpk'' := I.le_trans hpk hkk''
    have hqk'' := I.le_trans hqk hkk''
    have hrk'' := I.le_trans hrk' hk'k''
    refine ⟨k'', hpk'', hrk'', ?_⟩
    have step1 := Setoid.symm (Λ.transport_comp hpk hkk'' hpk'' p.2)
    have step2 := (Λ.transport hkk'').map_rel h₁
    have step3 := Λ.transport_comp hqk hkk'' hqk'' q.2
    have step4 := Setoid.symm (Λ.transport_comp hqk' hk'k'' hqk'' q.2)
    have step5 := (Λ.transport hk'k'').map_rel h₂
    have step6 := Λ.transport_comp hrk' hk'k'' hrk'' r.2
    exact Setoid.trans step1 (Setoid.trans step2 (Setoid.trans step3
      (Setoid.trans step4 (Setoid.trans step5 step6))))

/-- The *direct sum* `∑^≼_{i ∈ I} Λ.obj i` of a covariant direct family `Λ`. -/
def directSum {I : BishopDirectedSet.{u}} (Λ : DirectBishopFamily.{v, u} I) :
    BishopSet.{max u v} :=
  ⟨Σ i : I.set, Λ.obj i, ⟨directSumRel Λ, directSumRel_equivalence Λ⟩⟩

/-- Equivalence in `directSum Λ` holds when images agree at some common upper bound `k`. -/
@[simp] lemma directSum_equiv_iff {I : BishopDirectedSet.{u}} {Λ : DirectBishopFamily.{v, u} I}
    {p q : directSum Λ} :
    p ≈ q ↔ ∃ (k : I.set) (hp : I.le p.1 k) (hq : I.le q.1 k),
      Λ.transport hp p.2 ≈ Λ.transport hq q.2 := Iff.rfl

/-- Coherence predicate for dependent sections over a covariant direct family `Λ`. -/
def IsDirectSection {I : BishopDirectedSet.{u}} (Λ : DirectBishopFamily.{v, u} I)
    (Φ : BishopSet.depOpSet Λ.obj) : Prop :=
  ∀ ⦃i j : I.set⦄ (hij : I.le i j), Φ j ≈ Λ.transport hij (Φ i)

/-- The coherence predicate `IsDirectSection Λ` is extensional on `BishopSet.depOpSet Λ.obj`. -/
theorem isExtensional_directProd {I : BishopDirectedSet.{u}} (Λ : DirectBishopFamily.{v, u} I) :
    (BishopSet.depOpSet Λ.obj).IsExtensional (IsDirectSection Λ) := by
  intro Φ Ψ hΦΨ hΦ i j hij
  exact Setoid.trans (Setoid.symm (hΦΨ j))
    (Setoid.trans (hΦ hij) ((Λ.transport hij).map_rel (hΦΨ i)))

/-- The Bishop set `∏^≼_{i ∈ I} Λ.obj i` of dependent functions over a direct family `Λ`. -/
def directProd {I : BishopDirectedSet.{u}} (Λ : DirectBishopFamily.{v, u} I) :
    BishopSet.{max u v} :=
  (BishopSet.depOpSet Λ.obj).extSubset (IsDirectSection Λ)

/-- Equivalence in `directProd Λ` holds pointwise at every index `i : I.set`. -/
@[simp] lemma directProd_equiv_iff {I : BishopDirectedSet.{u}} {Λ : DirectBishopFamily.{v, u} I}
    {Φ Ψ : directProd Λ} : Φ ≈ Ψ ↔ ∀ i : I.set, Φ.1 i ≈ Ψ.1 i := Iff.rfl

section DirectMapProps

variable {I : BishopDirectedSet.{u}}
  {Λ : DirectBishopFamily.{v, u} I} {M : DirectBishopFamily.{w, u} I}

/-- Canonical map `e_i^{Λ^≼} : Λ.obj i → ∑^≼_{j ∈ I} Λ.obj j` at index `i : I.set`. -/
def directIncl (Λ : DirectBishopFamily.{v, u} I) (i : I.set) :
    BishopFun (Λ.obj i) (directSum Λ) where
  toFun x := ⟨i, x⟩
  map_rel' _ _ hxy :=
    ⟨i, I.le_refl i, I.le_refl i, (Λ.transport (I.le_refl i)).map_rel hxy⟩

@[simp] lemma directIncl_apply (Λ : DirectBishopFamily.{v, u} I) (i : I.set) (x : Λ.obj i) :
    directIncl Λ i x = ⟨i, x⟩ := rfl

/-- The induced map `Σ^≼ Ψ : ∑^≼_{i ∈ I} Λ.obj i → ∑^≼_{i ∈ I} M.obj i`. -/
def directSigmaMap (Ψ : DirectBishopFamilyMap Λ M) :
    BishopFun (directSum Λ) (directSum M) where
  toFun p := ⟨p.1, Ψ.app p.1 p.2⟩
  map_rel' p q hpq := by
    obtain ⟨k, hp, hq, h⟩ := hpq
    refine ⟨k, hp, hq, ?_⟩
    have step1 := Ψ.naturality hp p.2
    have step2 := (Ψ.app k).map_rel h
    have step3 := Setoid.symm (Ψ.naturality hq q.2)
    exact Setoid.trans step1 (Setoid.trans step2 step3)

@[simp] lemma directSigmaMap_apply (Ψ : DirectBishopFamilyMap Λ M) (p : directSum Λ) :
    directSigmaMap Ψ p = ⟨p.1, Ψ.app p.1 p.2⟩ := rfl

/-- Naturality of `directIncl` with respect to `directSigmaMap Ψ`. -/
theorem directSigmaMap_comp_incl (Ψ : DirectBishopFamilyMap Λ M) (i : I.set) :
    (directSigmaMap Ψ).comp (directIncl Λ i) ≈ (directIncl M i).comp (Ψ.app i) :=
  fun x ↦ Setoid.refl ((directIncl M i).comp (Ψ.app i) x)

/-- If every component `Ψ.app i` is an embedding, then `directSigmaMap Ψ` is an embedding. -/
theorem isEmbedding_directSigmaMap (Ψ : DirectBishopFamilyMap Λ M)
    (hΨ : ∀ i : I.set, (Ψ.app i).IsEmbedding) : (directSigmaMap Ψ).IsEmbedding := by
  intro p q hpq
  obtain ⟨k, hp, hq, h⟩ := hpq
  refine ⟨k, hp, hq, hΨ k ?_⟩
  have step1 := Setoid.symm (Ψ.naturality hp p.2)
  have step2 := Ψ.naturality hq q.2
  exact Setoid.trans step1 (Setoid.trans h step2)

/-- Canonical projection `π_i^{Λ^≼} : ∏^≼_{j ∈ I} Λ.obj j → Λ.obj i` at index `i : I.set`. -/
def directProj (Λ : DirectBishopFamily.{v, u} I) (i : I.set) :
    BishopFun (directProd Λ) (Λ.obj i) where
  toFun Φ := Φ.1 i
  map_rel' _ _ h := h i

@[simp] lemma directProj_apply (Λ : DirectBishopFamily.{v, u} I) (i : I.set)
    (Φ : directProd Λ) : directProj Λ i Φ = Φ.1 i := rfl

/-- The induced map `Π^≼ Ψ : ∏^≼_{i ∈ I} Λ.obj i → ∏^≼_{i ∈ I} M.obj i`. -/
def directPiMap (Ψ : DirectBishopFamilyMap Λ M) :
    BishopFun (directProd Λ) (directProd M) where
  toFun Φ :=
    ⟨fun i ↦ Ψ.app i (Φ.1 i), fun i j hij ↦
      Setoid.trans ((Ψ.app j).map_rel (Φ.2 hij)) (Setoid.symm (Ψ.naturality hij (Φ.1 i)))⟩
  map_rel' _ _ hΦΞ i := (Ψ.app i).map_rel (hΦΞ i)

@[simp] lemma directPiMap_apply_val (Ψ : DirectBishopFamilyMap Λ M)
    (Φ : directProd Λ) (i : I.set) : (directPiMap Ψ Φ).1 i = Ψ.app i (Φ.1 i) := rfl

/-- Naturality of `directProj` with respect to `directPiMap Ψ`. -/
theorem directProj_comp_piMap (Ψ : DirectBishopFamilyMap Λ M) (i : I.set) :
    (directProj M i).comp (directPiMap Ψ) ≈ (Ψ.app i).comp (directProj Λ i) :=
  fun Φ ↦ Setoid.refl (Ψ.app i (Φ.1 i))

/-- If every component `Ψ.app i` is an embedding, then `directPiMap Ψ` is an embedding. -/
theorem isEmbedding_directPiMap (Ψ : DirectBishopFamilyMap Λ M)
    (hΨ : ∀ i : I.set, (Ψ.app i).IsEmbedding) : (directPiMap Ψ).IsEmbedding :=
  fun _ _ h i ↦ hΨ i (h i)

end DirectMapProps

end DirectFamilies

/-! ### Contravariant Direct Families of Bishop Sets -/

/-- A *contravariant direct family of Bishop sets* indexed by a directed set `I` assigns a
Bishop set `obj i` to each `i : I.set` together with contravariant transport maps
`transport hij : BishopFun (obj j) (obj i)` for `hij : I.le i j`. -/
structure ContraBishopFamily.{v, u} (I : BishopDirectedSet.{u}) where
  /-- The fiber Bishop set at index `i : I.set`. -/
  obj : I.set → BishopSet.{v}
  /-- Contravariant transport Bishop function along `h : I.le i j`. -/
  transport : ∀ ⦃i j : I.set⦄, I.le i j → BishopFun (obj j) (obj i)
  /-- Transport along reflexivity `I.le i i` acts as the identity up to Bishop equality. -/
  transport_id : ∀ (i : I.set) (h : I.le i i) (x : obj i), transport h x ≈ x
  /-- Contravariant transport composes coherently along transitivity of `I.le`. -/
  transport_comp : ∀ {i j k : I.set} (hij : I.le i j) (hjk : I.le j k) (hik : I.le i k)
    (x : obj k), transport hij (transport hjk x) ≈ transport hik x

section ContraFamilies

universe u v w t r

namespace ContraBishopFamily

section Basic

variable {I : BishopDirectedSet.{u}} (Λ : ContraBishopFamily.{v, u} I)

/-- Contravariant transport along two proofs of `I.le i j` gives equal Bishop functions. -/
@[simp] lemma transport_congr_proof {i j : I.set} (h₁ h₂ : I.le i j) :
    Λ.transport h₁ = Λ.transport h₂ := rfl

/-- The constant contravariant direct family over `I` with constant fiber `X`. -/
def constContraFamily (I : BishopDirectedSet.{u}) (X : BishopSet.{v}) :
    ContraBishopFamily.{v, u} I where
  obj _ := X
  transport _ _ _ := BishopFun.id X
  transport_id _ _ x := Setoid.refl x
  transport_comp _ _ _ x := Setoid.refl x
@[simp] lemma constContraFamily_obj (I : BishopDirectedSet.{u}) (X : BishopSet.{v})
    (i : I.set) : (constContraFamily I X).obj i = X := rfl
@[simp] lemma constContraFamily_transport (I : BishopDirectedSet.{u}) (X : BishopSet.{v})
    {i j : I.set} (h : I.le i j) :
    (constContraFamily I X).transport h = BishopFun.id X := rfl

/-- Restrict a contravariant direct family over `I` to a cofinal subset `J`. -/
def reIndexCofinal (J : BishopCofinalSubset.{w, u} I) :
    ContraBishopFamily.{v, w} J.toDirectedSet where
  obj j := Λ.obj (J.sub.emb j)
  transport _ _ hij := Λ.transport hij
  transport_id j hjj x := Λ.transport_id (J.sub.emb j) hjj x
  transport_comp hij hjk hik x := Λ.transport_comp hij hjk hik x
@[simp] lemma reIndexCofinal_obj (J : BishopCofinalSubset.{w, u} I) (j : J.sub.carrier) :
    (Λ.reIndexCofinal J).obj j = Λ.obj (J.sub.emb j) := rfl
@[simp] lemma reIndexCofinal_transport (J : BishopCofinalSubset.{w, u} I)
    {j j' : J.sub.carrier} (h : J.toDirectedSet.le j j') :
    (Λ.reIndexCofinal J).transport h = Λ.transport h := rfl

end Basic

end ContraBishopFamily

/-- A *contravariant direct family-map* `Ψ : Λ ⇒ M` consists of component Bishop functions
`app i : BishopFun (Λ.obj i) (M.obj i)` commuting with the contravariant transport maps. -/
structure ContraBishopFamilyMap {I : BishopDirectedSet.{u}}
    (Λ : ContraBishopFamily.{v, u} I) (M : ContraBishopFamily.{w, u} I) where
  /-- The component Bishop function at index `i : I.set`. -/
  app : ∀ (i : I.set), BishopFun (Λ.obj i) (M.obj i)
  /-- Naturality with respect to contravariant transport along `h : I.le i j`. -/
  naturality : ∀ ⦃i j : I.set⦄ (h : I.le i j) (x : Λ.obj j),
    M.transport h (app j x) ≈ app i (Λ.transport h x)

namespace ContraBishopFamilyMap

section

variable {I : BishopDirectedSet.{u}}
  {Λ : ContraBishopFamily.{v, u} I} {M : ContraBishopFamily.{w, u} I}
  {N : ContraBishopFamily.{t, u} I}

/-- Extensionality for `ContraBishopFamilyMap`. -/
@[ext] lemma ext {Φ Ξ : ContraBishopFamilyMap Λ M} (h : ∀ i : I.set, Φ.app i = Ξ.app i) :
    Φ = Ξ := by
  cases Φ
  cases Ξ
  congr
  funext i
  exact h i

/-- Pointwise Bishop equivalence on `ContraBishopFamilyMap Λ M`. -/
instance instSetoid : Setoid (ContraBishopFamilyMap Λ M) where
  r Φ Ξ := ∀ (i : I.set) (x : Λ.obj i), Φ.app i x ≈ Ξ.app i x
  iseqv :=
    ⟨fun Φ i x ↦ Setoid.refl (Φ.app i x),
      fun h i x ↦ Setoid.symm (h i x),
      fun h₁ h₂ i x ↦ Setoid.trans (h₁ i x) (h₂ i x)⟩
/-- Equivalence of `ContraBishopFamilyMap`s holds pointwise on each fiber. -/
@[simp] lemma equiv_iff {Φ Ξ : ContraBishopFamilyMap Λ M} :
    Φ ≈ Ξ ↔ ∀ (i : I.set) (x : Λ.obj i), Φ.app i x ≈ Ξ.app i x := Iff.rfl

/-- The Bishop set of contravariant direct family-maps from `Λ` to `M`. -/
def mapSet (Λ : ContraBishopFamily.{v, u} I) (M : ContraBishopFamily.{w, u} I) :
    BishopSet.{max u v w} :=
  ⟨ContraBishopFamilyMap Λ M, inferInstance⟩
/-- Equivalence in `ContraBishopFamilyMap.mapSet Λ M` holds pointwise on each fiber. -/
@[simp] lemma mapSet_equiv_iff {Φ Ξ : mapSet Λ M} :
    Φ ≈ Ξ ↔ ∀ (i : I.set) (x : Λ.obj i), Φ.app i x ≈ Ξ.app i x := Iff.rfl

/-- The identity contravariant direct family-map on `Λ`. -/
def id (Λ : ContraBishopFamily.{v, u} I) : ContraBishopFamilyMap Λ Λ where
  app i := BishopFun.id (Λ.obj i)
  naturality _ _ h x := Setoid.refl (Λ.transport h x)
@[simp] lemma id_app (Λ : ContraBishopFamily.{v, u} I) (i : I.set) :
    (ContraBishopFamilyMap.id Λ).app i = BishopFun.id (Λ.obj i) := rfl

/-- Composition of contravariant direct family-maps `Ξ` and `Φ`. -/
def comp (Ξ : ContraBishopFamilyMap M N) (Φ : ContraBishopFamilyMap Λ M) :
    ContraBishopFamilyMap Λ N where
  app i := (Ξ.app i).comp (Φ.app i)
  naturality _ _ h x := Setoid.trans (Ξ.naturality h (Φ.app _ x))
    ((Ξ.app _).map_rel (Φ.naturality h x))
@[simp] lemma comp_app (Ξ : ContraBishopFamilyMap M N) (Φ : ContraBishopFamilyMap Λ M)
    (i : I.set) : (Ξ.comp Φ).app i = (Ξ.app i).comp (Φ.app i) := rfl
@[simp] lemma id_comp (Φ : ContraBishopFamilyMap Λ M) :
    (ContraBishopFamilyMap.id M).comp Φ = Φ := by ext i x; simp
@[simp] lemma comp_id (Φ : ContraBishopFamilyMap Λ M) :
    Φ.comp (ContraBishopFamilyMap.id Λ) = Φ := by ext i x; simp
@[simp] lemma comp_assoc {K : ContraBishopFamily.{r, u} I}
    (Ψ : ContraBishopFamilyMap N K) (Ξ : ContraBishopFamilyMap M N)
    (Φ : ContraBishopFamilyMap Λ M) :
    (Ψ.comp Ξ).comp Φ = Ψ.comp (Ξ.comp Φ) := rfl
/-- Composition of contravariant direct family-maps respects Bishop equivalence. -/
lemma comp_congr {Ξ₁ Ξ₂ : ContraBishopFamilyMap M N} {Φ₁ Φ₂ : ContraBishopFamilyMap Λ M}
    (hΞ : Ξ₁ ≈ Ξ₂) (hΦ : Φ₁ ≈ Φ₂) : Ξ₁.comp Φ₁ ≈ Ξ₂.comp Φ₂ :=
  fun i x ↦ Setoid.trans ((Ξ₁.app i).map_rel (hΦ i x)) (hΞ i (Φ₂.app i x))

end

end ContraBishopFamilyMap

namespace ContraBishopFamily

/-- Equivalence of contravariant direct families `Λ` and `M`. -/
def Equiv {I : BishopDirectedSet.{u}}
    (Λ : ContraBishopFamily.{v, u} I) (M : ContraBishopFamily.{w, u} I) : Prop :=
  ∃ (Φ : ContraBishopFamilyMap Λ M) (Ξ : ContraBishopFamilyMap M Λ),
    Φ.comp Ξ ≈ ContraBishopFamilyMap.id M ∧ Ξ.comp Φ ≈ ContraBishopFamilyMap.id Λ
/-- Definitional unfolding of `ContraBishopFamily.Equiv`. -/
lemma equiv_def {I : BishopDirectedSet.{u}}
    (Λ : ContraBishopFamily.{v, u} I) (M : ContraBishopFamily.{w, u} I) :
    Λ.Equiv M = (∃ (Φ : ContraBishopFamilyMap Λ M) (Ξ : ContraBishopFamilyMap M Λ),
      Φ.comp Ξ ≈ ContraBishopFamilyMap.id M ∧ Ξ.comp Φ ≈ ContraBishopFamilyMap.id Λ) := rfl
/-- Characterization of `ContraBishopFamily.Equiv`. -/
lemma equiv_iff {I : BishopDirectedSet.{u}}
    (Λ : ContraBishopFamily.{v, u} I) (M : ContraBishopFamily.{w, u} I) :
    Λ.Equiv M ↔ ∃ (Φ : ContraBishopFamilyMap Λ M) (Ξ : ContraBishopFamilyMap M Λ),
      Φ.comp Ξ ≈ ContraBishopFamilyMap.id M ∧ Ξ.comp Φ ≈ ContraBishopFamilyMap.id Λ := Iff.rfl

/-- Reflexivity of `ContraBishopFamily.Equiv`. -/
theorem equiv_refl {I : BishopDirectedSet.{u}} (Λ : ContraBishopFamily.{v, u} I) :
    Λ.Equiv Λ :=
  ⟨ContraBishopFamilyMap.id Λ, ContraBishopFamilyMap.id Λ,
    fun _ x ↦ Setoid.refl x, fun _ x ↦ Setoid.refl x⟩

/-- Symmetry of `ContraBishopFamily.Equiv`. -/
theorem equiv_symm {I : BishopDirectedSet.{u}}
    {Λ : ContraBishopFamily.{v, u} I} {M : ContraBishopFamily.{w, u} I}
    (h : Λ.Equiv M) : M.Equiv Λ := by
  obtain ⟨Φ, Ξ, hΦΞ, hΞΦ⟩ := h
  exact ⟨Ξ, Φ, hΞΦ, hΦΞ⟩

/-- Transitivity of `ContraBishopFamily.Equiv`. -/
theorem equiv_trans {I : BishopDirectedSet.{u}}
    {Λ : ContraBishopFamily.{v, u} I} {M : ContraBishopFamily.{w, u} I}
    {N : ContraBishopFamily.{t, u} I} (h₁ : Λ.Equiv M) (h₂ : M.Equiv N) : Λ.Equiv N :=
  let ⟨Φ₁, Ξ₁, h₁₁, h₁₂⟩ := h₁; let ⟨Φ₂, Ξ₂, h₂₁, h₂₂⟩ := h₂
  ⟨Φ₂.comp Φ₁, Ξ₁.comp Ξ₂,
    fun i z ↦ Setoid.trans ((Φ₂.app i).map_rel (h₁₁ i (Ξ₂.app i z))) (h₂₁ i z),
    fun i x ↦ Setoid.trans ((Ξ₁.app i).map_rel (h₂₂ i (Φ₁.app i x))) (h₁₂ i x)⟩

end ContraBishopFamily

/-- Coherence predicate for dependent sections over a contravariant direct family `Λ`. -/
def IsContraSection {I : BishopDirectedSet.{u}} (Λ : ContraBishopFamily.{v, u} I)
    (Φ : BishopSet.depOpSet Λ.obj) : Prop :=
  ∀ ⦃i j : I.set⦄ (hij : I.le i j), Φ i ≈ Λ.transport hij (Φ j)

/-- The coherence predicate `IsContraSection Λ` is extensional on `BishopSet.depOpSet Λ.obj`. -/
theorem isExtensional_contraProd {I : BishopDirectedSet.{u}} (Λ : ContraBishopFamily.{v, u} I) :
    (BishopSet.depOpSet Λ.obj).IsExtensional (IsContraSection Λ) := by
  intro Φ Ψ hΦΨ hΦ i j hij
  exact Setoid.trans (Setoid.symm (hΦΨ i))
    (Setoid.trans (hΦ hij) ((Λ.transport hij).map_rel (hΦΨ j)))

/-- The Bishop set `∏^≽_{i ∈ I} Λ.obj i` of dependent sections over a contravariant direct
family `Λ`. -/
def contraProd {I : BishopDirectedSet.{u}} (Λ : ContraBishopFamily.{v, u} I) :
    BishopSet.{max u v} :=
  (BishopSet.depOpSet Λ.obj).extSubset (IsContraSection Λ)

/-- Equivalence in `contraProd Λ` holds pointwise at every index `i : I.set`. -/
@[simp] lemma contraProd_equiv_iff {I : BishopDirectedSet.{u}} {Λ : ContraBishopFamily.{v, u} I}
    {Φ Ψ : contraProd Λ} : Φ ≈ Ψ ↔ ∀ i : I.set, Φ.1 i ≈ Ψ.1 i := Iff.rfl

section ContraMapProps

variable {I : BishopDirectedSet.{u}}
  {Λ : ContraBishopFamily.{v, u} I} {M : ContraBishopFamily.{w, u} I}

/-- Canonical projection `π_i^{Λ^≽} : ∏^≽_{j ∈ I} Λ.obj j → Λ.obj i` at index `i : I.set`. -/
def contraProj (Λ : ContraBishopFamily.{v, u} I) (i : I.set) :
    BishopFun (contraProd Λ) (Λ.obj i) where
  toFun Φ := Φ.1 i
  map_rel' _ _ h := h i

@[simp] lemma contraProj_apply (Λ : ContraBishopFamily.{v, u} I) (i : I.set)
    (Φ : contraProd Λ) : contraProj Λ i Φ = Φ.1 i := rfl

/-- The induced map `Π^≽ Ψ : ∏^≽_{i ∈ I} Λ.obj i → ∏^≽_{i ∈ I} M.obj i`. -/
def contraPiMap (Ψ : ContraBishopFamilyMap Λ M) :
    BishopFun (contraProd Λ) (contraProd M) where
  toFun Φ :=
    ⟨fun i ↦ Ψ.app i (Φ.1 i), fun i j hij ↦
      Setoid.trans ((Ψ.app i).map_rel (Φ.2 hij)) (Setoid.symm (Ψ.naturality hij (Φ.1 j)))⟩
  map_rel' _ _ hΦΞ i := (Ψ.app i).map_rel (hΦΞ i)

@[simp] lemma contraPiMap_apply_val (Ψ : ContraBishopFamilyMap Λ M)
    (Φ : contraProd Λ) (i : I.set) : (contraPiMap Ψ Φ).1 i = Ψ.app i (Φ.1 i) := rfl

/-- Naturality of `contraProj` with respect to `contraPiMap Ψ`. -/
theorem contraProj_comp_piMap (Ψ : ContraBishopFamilyMap Λ M) (i : I.set) :
    (contraProj M i).comp (contraPiMap Ψ) ≈ (Ψ.app i).comp (contraProj Λ i) :=
  fun Φ ↦ Setoid.refl (Ψ.app i (Φ.1 i))

/-- If every component `Ψ.app i` is an embedding, then `contraPiMap Ψ` is an embedding. -/
theorem isEmbedding_contraPiMap (Ψ : ContraBishopFamilyMap Λ M)
    (hΨ : ∀ i : I.set, (Ψ.app i).IsEmbedding) : (contraPiMap Ψ).IsEmbedding :=
  fun _ _ h i ↦ hΨ i (h i)

end ContraMapProps

end ContraFamilies

end Papers.arxiv_1907_03273
