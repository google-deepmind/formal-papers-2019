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
public import PaperLib.Topology.TopologicalSpace.BishopSpace.SetoidTopology
public import Papers.arxiv_1907_03273.Families

/-!
# Direct Spectra of Bishop Spaces

Formalization of Section 7 of Iosif Petrakis, "Direct spectra of Bishop spaces and their limits"
(`arXiv:1907.03273v4`, LMCS 17(2:4), 2021): set-indexed spectra (`BishopSpectrum`), covariant and
contravariant direct spectra (`BishopDirectSpectrum`, `BishopContraSpectrum`), continuous
spectrum-maps and equivalence, contravariant topology families, sum Bishop spaces
(`BishopDirectSpectrum.sumBishopSpace`), section pullbacks
(`BishopDirectSpectrum.pullbackContraSection`), and induced morphisms
(`BishopDirectSpectrum.directInclHom`, `BishopDirectSpectrum.directSigmaHom`).

## Main declarations

- `BishopSpectrum`, `ContSpectrumMap`, `BishopSpectrum.Equiv`.
- `BishopDirectSpectrum`, `ContDirectSpectrumMap`, `BishopDirectSpectrum.Equiv`,
  `BishopContraSpectrum`, `ContContraSpectrumMap`, `BishopContraSpectrum.Equiv`.
- `BishopDirectSpectrum.topologyFamily`, `BishopDirectSpectrum.pullback_comm_of_continuous`,
  `BishopDirectSpectrum.topologyFamilyMap`, `BishopDirectSpectrum.sumSectionFun`,
  `BishopDirectSpectrum.sumBishopTopology`, `BishopDirectSpectrum.sumBishopSpace`,
  `BishopDirectSpectrum.pullbackContraSection`, `BishopDirectSpectrum.directInclHom`,
  `BishopDirectSpectrum.directSigmaHom`, `natShiftDirectSpectrum`.

## Source correspondence

`arXiv:1907.03273v4` (`submission.tex`), Section 7: Definitions 7.1–7.2, Remarks 7.3–7.4,
Definition 7.5, Lemma 7.6, and Proposition 7.7.
-/
@[expose] public section
namespace Papers.arxiv_1907_03273

open PaperLib.Topology
/-! ### Spectra of Bishop Spaces over a Bishop Set -/

/-- A *spectrum of Bishop spaces* over a Bishop set `I` equips each fiber `family.obj i` of an
`I`-family of Bishop sets with a Bishop topology `topology i` compatible with transport. -/
structure BishopSpectrum.{v, u} (I : BishopSet.{u}) where
  /-- The underlying `I`-family of Bishop sets. -/
  family : BishopFamily.{v, u} I
  /-- The Bishop topology assigned to the fiber `family.obj i` at each index `i : I`. -/
  topology : ∀ i : I, BishopTopology (family.obj i)
  /-- Compatibility of fiber topologies with transport: `f ∘ λ_{ij} ∈ F_i` for `f ∈ F_j`. -/
  transport_pullback_mem : ∀ ⦃i j : I⦄ (h : i ≈ j)
    ⦃f : BishopFun (family.obj j) BishopSet.real⦄,
    f ∈ topology j → f.comp (family.transport i j h) ∈ topology i

section SetIndexedSpectra
universe u v w t r
namespace BishopSpectrum
section Basic
variable {I : BishopSet.{u}} (S : BishopSpectrum.{v, u} I)
/-- The Bishop space `(S.family.obj i, S.topology i)` at index `i : I`. -/
@[reducible] def space (i : I) : BishopSpace.{v} := ⟨S.family.obj i, S.topology i⟩
@[simp] lemma space_set (i : I) : (S.space i).set = S.family.obj i := rfl
@[simp] lemma space_topology (i : I) : (S.space i).topology = S.topology i := rfl
/-- Transport Bishop morphism `λ_{ij} : BishopHom (S.space i) (S.space j)` along `h : i ≈ j`. -/
def transportHom {i j : I} (h : i ≈ j) : BishopHom (S.space i) (S.space j) :=
  ⟨S.family.transport i j h, fun _ hf ↦ S.transport_pullback_mem h hf⟩
@[simp] lemma transportHom_toFun {i j : I} (h : i ≈ j) :
    (S.transportHom h).toFun = S.family.transport i j h := rfl
@[simp] lemma transportHom_apply {i j : I} (h : i ≈ j) (x : S.family.obj i) :
    S.transportHom h x = S.family.transport i j h x := rfl
/-- Transport along `h : i ≈ j` induces a Bishop isomorphism between `S.space i` and `S.space j`. -/
def transportIso {i j : I} (h : i ≈ j) : BishopIso (S.space i) (S.space j) :=
  ⟨S.transportHom h, S.transportHom (Setoid.symm h),
    fun x ↦ S.family.transport_symm_comp h (Setoid.symm h) x,
    fun y ↦ S.family.transport_comp_symm h (Setoid.symm h) y⟩
@[simp] lemma transportIso_toHom {i j : I} (h : i ≈ j) :
    (S.transportIso h).toHom = S.transportHom h := rfl
@[simp] lemma transportIso_invHom {i j : I} (h : i ≈ j) :
    (S.transportIso h).invHom = S.transportHom (Setoid.symm h) := rfl
/-- The `I`-family of fiber topologies `F_i`, with transport `(S.transportHom (symm h)).pullbackMap`
(`f ↦ f ∘ λ_{ji}`) along `h : i ≈ j`. -/
def topologyFamily : BishopFamily.{v, u} I where
  obj i := (S.space i).topologySet
  transport _ _ h := (S.transportHom (Setoid.symm h)).pullbackMap
  transport_id i h f := BishopSpace.topologySet_equiv_iff.mpr <| BishopFun.ext fun x ↦
    BishopSet.real_equiv_iff.mp (f.1.map_rel (S.family.transport_id i (Setoid.symm h) x))
  transport_comp hij hjk hik f := BishopSpace.topologySet_equiv_iff.mpr <| BishopFun.ext fun z ↦
    BishopSet.real_equiv_iff.mp (f.1.map_rel
      (S.family.transport_comp (Setoid.symm hjk) (Setoid.symm hij) (Setoid.symm hik) z))
@[simp] lemma topologyFamily_obj (i : I) : S.topologyFamily.obj i = (S.space i).topologySet := rfl
@[simp] lemma topologyFamily_transport {i j : I} (h : i ≈ j) :
    S.topologyFamily.transport i j h = (S.transportHom (Setoid.symm h)).pullbackMap := rfl
end Basic

section Const
variable (I : BishopSet.{u}) (F : BishopSpace.{v})
/-- The constant `I`-spectrum assigning a fixed Bishop space `F` to every index `i : I`. -/
def constSpectrum : BishopSpectrum.{v, u} I :=
  ⟨BishopFamily.constFamily I F.set, fun _ ↦ F.topology, fun {_ _} _ {_} hf ↦ hf⟩
@[simp] lemma constSpectrum_family :
    (constSpectrum I F).family = BishopFamily.constFamily I F.set := rfl
@[simp] lemma constSpectrum_topology (i : I) : (constSpectrum I F).topology i = F.topology := rfl
@[simp] lemma constSpectrum_space (i : I) : (constSpectrum I F).space i = F := rfl
end Const

section Maps
variable {I : BishopSet.{u}}
/-- A spectrum-map `Ψ : S₁.family ⇒ S₂.family` is *continuous* if every component `Ψ.app i` is a
Bishop morphism from `S₁.space i` to `S₂.space i`. -/
def IsContinuousMap (S₁ : BishopSpectrum.{v, u} I) (S₂ : BishopSpectrum.{w, u} I)
    (Ψ : BishopFamilyMap S₁.family S₂.family) : Prop :=
  ∀ i : I, ∀ g ∈ S₂.topology i, g.comp (Ψ.app i) ∈ S₁.topology i
/-- Definitional unfolding of `BishopSpectrum.IsContinuousMap`. -/
lemma isContinuousMap_def (S₁ : BishopSpectrum.{v, u} I) (S₂ : BishopSpectrum.{w, u} I)
    (Ψ : BishopFamilyMap S₁.family S₂.family) : S₁.IsContinuousMap S₂ Ψ =
      (∀ i : I, ∀ g ∈ S₂.topology i, g.comp (Ψ.app i) ∈ S₁.topology i) := rfl
/-- Characterization of `BishopSpectrum.IsContinuousMap`. -/
lemma isContinuousMap_iff {S₁ : BishopSpectrum.{v, u} I} {S₂ : BishopSpectrum.{w, u} I}
    {Ψ : BishopFamilyMap S₁.family S₂.family} : S₁.IsContinuousMap S₂ Ψ ↔
      ∀ i : I, ∀ g ∈ S₂.topology i, g.comp (Ψ.app i) ∈ S₁.topology i := Iff.rfl
/-- The identity family-map on `S.family` is a continuous spectrum-map. -/
theorem isContinuousMap_id (S : BishopSpectrum.{v, u} I) :
    S.IsContinuousMap S (BishopFamilyMap.id S.family) := fun _ _ hg ↦ hg
/-- Composition of continuous spectrum-maps is continuous. -/
theorem IsContinuousMap.comp {S₁ : BishopSpectrum.{v, u} I} {S₂ : BishopSpectrum.{w, u} I}
    {S₃ : BishopSpectrum.{t, u} I} {Ξ : BishopFamilyMap S₂.family S₃.family}
    {Ψ : BishopFamilyMap S₁.family S₂.family} (hΞ : S₂.IsContinuousMap S₃ Ξ)
    (hΨ : S₁.IsContinuousMap S₂ Ψ) : S₁.IsContinuousMap S₃ (Ξ.comp Ψ) :=
  fun i g hg ↦ hΨ i (g.comp (Ξ.app i)) (hΞ i g hg)

section AppHom
variable {S₁ : BishopSpectrum.{v, u} I} {S₂ : BishopSpectrum.{w, u} I}
  {Ψ : BishopFamilyMap S₁.family S₂.family} (hΨ : S₁.IsContinuousMap S₂ Ψ)
/-- Component Bishop morphism `Ψ_i` of a continuous spectrum-map `Ψ`. -/
def IsContinuousMap.appHom (i : I) : BishopHom (S₁.space i) (S₂.space i) :=
  ⟨Ψ.app i, fun g hg ↦ hΨ i g hg⟩
@[simp] lemma IsContinuousMap.appHom_toFun (i : I) : (hΨ.appHom i).toFun = Ψ.app i := rfl
@[simp] lemma IsContinuousMap.appHom_apply (i : I) (x : S₁.family.obj i) :
    hΨ.appHom i x = Ψ.app i x := rfl
end AppHom
end Maps
end BishopSpectrum

/-- A bundled *continuous spectrum-map* between `I`-spectra `S₁` and `S₂`. -/
structure ContSpectrumMap {I : BishopSet.{u}}
    (S₁ : BishopSpectrum.{v, u} I) (S₂ : BishopSpectrum.{w, u} I) where
  /-- The underlying family-map between fiber families. -/
  toFamilyMap : BishopFamilyMap S₁.family S₂.family
  /-- Proof that every component is a Bishop morphism. -/
  continuous : S₁.IsContinuousMap S₂ toFamilyMap

namespace ContSpectrumMap
variable {I : BishopSet.{u}}
  {S₁ : BishopSpectrum.{v, u} I} {S₂ : BishopSpectrum.{w, u} I} {S₃ : BishopSpectrum.{t, u} I}
/-- Extensionality for `ContSpectrumMap`. -/
@[ext] lemma ext {Φ Ξ : ContSpectrumMap S₁ S₂}
    (h : ∀ i : I, Φ.toFamilyMap.app i = Ξ.toFamilyMap.app i) : Φ = Ξ := by
  cases Φ; cases Ξ; congr; exact BishopFamilyMap.ext h
/-- Component Bishop morphism at index `i : I`. -/
def appHom (Φ : ContSpectrumMap S₁ S₂) (i : I) : BishopHom (S₁.space i) (S₂.space i) :=
  Φ.continuous.appHom i
@[simp] lemma appHom_toFun (Φ : ContSpectrumMap S₁ S₂) (i : I) :
    (Φ.appHom i).toFun = Φ.toFamilyMap.app i := rfl
@[simp] lemma appHom_apply (Φ : ContSpectrumMap S₁ S₂) (i : I) (x : S₁.family.obj i) :
    Φ.appHom i x = Φ.toFamilyMap.app i x := rfl
/-- Pointwise Bishop equivalence on `ContSpectrumMap S₁ S₂`. -/
instance instSetoid : Setoid (ContSpectrumMap S₁ S₂) :=
  ⟨fun Φ Ξ ↦ Φ.toFamilyMap ≈ Ξ.toFamilyMap,
    ⟨fun Φ ↦ Setoid.refl Φ.toFamilyMap, Setoid.symm, Setoid.trans⟩⟩
@[simp] lemma equiv_iff {Φ Ξ : ContSpectrumMap S₁ S₂} :
    Φ ≈ Ξ ↔ ∀ (i : I) (x : S₁.family.obj i), Φ.toFamilyMap.app i x ≈ Ξ.toFamilyMap.app i x :=
  Iff.rfl
/-- The Bishop set `Cnt_I(S₁, S₂)` of continuous spectrum-maps from `S₁` to `S₂`. -/
def contMapSet (S₁ : BishopSpectrum.{v, u} I) (S₂ : BishopSpectrum.{w, u} I) :
    BishopSet.{max u v w} := ⟨ContSpectrumMap S₁ S₂, inferInstance⟩
@[simp] lemma contMapSet_equiv_iff {Φ Ξ : contMapSet S₁ S₂} :
    Φ ≈ Ξ ↔ ∀ (i : I) (x : S₁.family.obj i), Φ.toFamilyMap.app i x ≈ Ξ.toFamilyMap.app i x :=
  Iff.rfl
/-- Identity continuous spectrum-map on `S`. -/
def id (S : BishopSpectrum.{v, u} I) : ContSpectrumMap S S :=
  ⟨BishopFamilyMap.id S.family, S.isContinuousMap_id⟩
@[simp] lemma id_toFamilyMap (S : BishopSpectrum.{v, u} I) :
    (id S).toFamilyMap = BishopFamilyMap.id S.family := rfl
/-- Composition of continuous spectrum-maps `Ξ` and `Φ`. -/
def comp (Ξ : ContSpectrumMap S₂ S₃) (Φ : ContSpectrumMap S₁ S₂) : ContSpectrumMap S₁ S₃ :=
  ⟨Ξ.toFamilyMap.comp Φ.toFamilyMap, Ξ.continuous.comp Φ.continuous⟩
@[simp] lemma comp_toFamilyMap (Ξ : ContSpectrumMap S₂ S₃) (Φ : ContSpectrumMap S₁ S₂) :
    (Ξ.comp Φ).toFamilyMap = Ξ.toFamilyMap.comp Φ.toFamilyMap := rfl
@[simp] lemma id_comp (Φ : ContSpectrumMap S₁ S₂) : (id S₂).comp Φ = Φ := by ext i; simp
@[simp] lemma comp_id (Φ : ContSpectrumMap S₁ S₂) : Φ.comp (id S₁) = Φ := by ext i; simp
@[simp] lemma comp_assoc {S₄ : BishopSpectrum.{r, u} I}
    (Ψ : ContSpectrumMap S₃ S₄) (Ξ : ContSpectrumMap S₂ S₃) (Φ : ContSpectrumMap S₁ S₂) :
    (Ψ.comp Ξ).comp Φ = Ψ.comp (Ξ.comp Φ) := rfl
/-- Composition of continuous spectrum-maps respects Bishop equivalence. -/
lemma comp_congr {Ξ₁ Ξ₂ : ContSpectrumMap S₂ S₃} {Φ₁ Φ₂ : ContSpectrumMap S₁ S₂}
    (hΞ : Ξ₁ ≈ Ξ₂) (hΦ : Φ₁ ≈ Φ₂) : Ξ₁.comp Φ₁ ≈ Ξ₂.comp Φ₂ :=
  BishopFamilyMap.comp_congr hΞ hΦ
end ContSpectrumMap

namespace BishopSpectrum
variable {I : BishopSet.{u}}
/-- Equivalence of `I`-spectra `S₁` and `S₂` via mutually inverse continuous spectrum-maps. -/
def Equiv (S₁ : BishopSpectrum.{v, u} I) (S₂ : BishopSpectrum.{w, u} I) : Prop :=
  ∃ (Φ : ContSpectrumMap S₁ S₂) (Ξ : ContSpectrumMap S₂ S₁),
    Φ.comp Ξ ≈ ContSpectrumMap.id S₂ ∧ Ξ.comp Φ ≈ ContSpectrumMap.id S₁
/-- Definitional unfolding of `BishopSpectrum.Equiv`. -/
lemma equiv_def (S₁ : BishopSpectrum.{v, u} I) (S₂ : BishopSpectrum.{w, u} I) : S₁.Equiv S₂ =
    (∃ (Φ : ContSpectrumMap S₁ S₂) (Ξ : ContSpectrumMap S₂ S₁),
      Φ.comp Ξ ≈ ContSpectrumMap.id S₂ ∧ Ξ.comp Φ ≈ ContSpectrumMap.id S₁) := rfl
/-- Characterization of `BishopSpectrum.Equiv`. -/
lemma equiv_iff {S₁ : BishopSpectrum.{v, u} I} {S₂ : BishopSpectrum.{w, u} I} : S₁.Equiv S₂ ↔
    ∃ (Φ : ContSpectrumMap S₁ S₂) (Ξ : ContSpectrumMap S₂ S₁),
      Φ.comp Ξ ≈ ContSpectrumMap.id S₂ ∧ Ξ.comp Φ ≈ ContSpectrumMap.id S₁ := Iff.rfl
/-- Reflexivity of `BishopSpectrum.Equiv`. -/
theorem equiv_refl (S : BishopSpectrum.{v, u} I) : S.Equiv S :=
  ⟨ContSpectrumMap.id S, ContSpectrumMap.id S, fun _ x ↦ Setoid.refl x, fun _ x ↦ Setoid.refl x⟩
/-- Symmetry of `BishopSpectrum.Equiv`. -/
theorem equiv_symm {S₁ : BishopSpectrum.{v, u} I} {S₂ : BishopSpectrum.{w, u} I}
    (h : S₁.Equiv S₂) : S₂.Equiv S₁ := let ⟨Φ, Ξ, hΦΞ, hΞΦ⟩ := h; ⟨Ξ, Φ, hΞΦ, hΦΞ⟩
/-- Transitivity of `BishopSpectrum.Equiv`. -/
theorem equiv_trans {S₁ : BishopSpectrum.{v, u} I} {S₂ : BishopSpectrum.{w, u} I}
    {S₃ : BishopSpectrum.{t, u} I} (h₁ : S₁.Equiv S₂) (h₂ : S₂.Equiv S₃) : S₁.Equiv S₃ :=
  let ⟨Φ₁, Ξ₁, h₁₁, h₁₂⟩ := h₁; let ⟨Φ₂, Ξ₂, h₂₁, h₂₂⟩ := h₂
  ⟨Φ₂.comp Φ₁, Ξ₁.comp Ξ₂,
    fun i z ↦ Setoid.trans ((Φ₂.toFamilyMap.app i).map_rel (h₁₁ i (Ξ₂.toFamilyMap.app i z)))
      (h₂₁ i z),
    fun i x ↦ Setoid.trans ((Ξ₁.toFamilyMap.app i).map_rel (h₂₂ i (Φ₁.toFamilyMap.app i x)))
      (h₁₂ i x)⟩
end BishopSpectrum
end SetIndexedSpectra

/-! ### Covariant Direct Spectra of Bishop Spaces over a Directed Set -/

/-- A *direct spectrum of Bishop spaces* over a directed Bishop set `I` equips each fiber
`family.obj i` of a covariant direct family with a Bishop topology `topology i` such that every
transport map along `I.le i j` is a Bishop morphism. -/
structure BishopDirectSpectrum.{v, u} (I : BishopDirectedSet.{u}) where
  /-- The underlying covariant direct family of Bishop sets. -/
  family : DirectBishopFamily.{v, u} I
  /-- The Bishop topology assigned to the fiber `family.obj i` at each `i : I.set`. -/
  topology : ∀ i : I.set, BishopTopology (family.obj i)
  /-- Compatibility of fiber topologies with transport along `I.le i j`. -/
  transport_pullback_mem : ∀ ⦃i j : I.set⦄ (h : I.le i j)
    ⦃f : BishopFun (family.obj j) BishopSet.real⦄,
    f ∈ topology j → f.comp (family.transport h) ∈ topology i

section DirectSpectraAPI
universe u v w t r

namespace BishopDirectSpectrum
section Basic
variable {I : BishopDirectedSet.{u}} (S : BishopDirectSpectrum.{v, u} I)
/-- The Bishop space `(S.family.obj i, S.topology i)` at index `i : I.set`. -/
@[reducible] def space (i : I.set) : BishopSpace.{v} := ⟨S.family.obj i, S.topology i⟩
@[simp] lemma space_set (i : I.set) : (S.space i).set = S.family.obj i := rfl
@[simp] lemma space_topology (i : I.set) : (S.space i).topology = S.topology i := rfl
/-- Covariant transport Bishop morphism `λ_{ij}^≼ : BishopHom (S.space i) (S.space j)`. -/
def transportHom {i j : I.set} (h : I.le i j) : BishopHom (S.space i) (S.space j) :=
  ⟨S.family.transport h, fun _ hf ↦ S.transport_pullback_mem h hf⟩
@[simp] lemma transportHom_toFun {i j : I.set} (h : I.le i j) :
    (S.transportHom h).toFun = S.family.transport h := rfl
@[simp] lemma transportHom_apply {i j : I.set} (h : I.le i j) (x : S.family.obj i) :
    S.transportHom h x = S.family.transport h x := rfl
@[simp] lemma transportHom_congr_proof {i j : I.set} (h₁ h₂ : I.le i j) :
    S.transportHom h₁ = S.transportHom h₂ := rfl
/-- Self-transport `S.transportHom h` along `h : I.le i i` is equivalent to `BishopHom.id`. -/
theorem transportHom_id_equiv (i : I.set) (h : I.le i i) :
    S.transportHom h ≈ BishopHom.id (S.space i) := fun x ↦ S.family.transport_id i h x
/-- Transport morphisms compose coherently up to Bishop equivalence along `i ≼ j ≼ k`. -/
theorem transportHom_comp_equiv {i j k : I.set}
    (hij : I.le i j) (hjk : I.le j k) (hik : I.le i k) :
    (S.transportHom hjk).comp (S.transportHom hij) ≈ S.transportHom hik :=
  fun x ↦ S.family.transport_comp hij hjk hik x
/-- Contravariant pullback `(λ_{ij}^≼)* : F_j → F_i` on fiber topologies along `h : I.le i j`. -/
def topologyPullback {i j : I.set} (h : I.le i j) :
    BishopFun (S.space j).topologySet (S.space i).topologySet := (S.transportHom h).pullbackMap
@[simp] lemma topologyPullback_apply {i j : I.set} (h : I.le i j) (f : (S.space j).topologySet) :
    (S.topologyPullback h f).1 = f.1.comp (S.family.transport h) := rfl
/-- Restrict a direct spectrum `S` over `I` to a cofinal subset `J` (`S ∘ e`). -/
def reIndexCofinal (J : BishopCofinalSubset.{w, u} I) :
    BishopDirectSpectrum.{v, w} J.toDirectedSet :=
  ⟨S.family.reIndexCofinal J, fun j ↦ S.topology (J.sub.emb j),
    fun {_ _} hij {_} hf ↦ S.transport_pullback_mem hij hf⟩
@[simp] lemma reIndexCofinal_family (J : BishopCofinalSubset.{w, u} I) :
    (S.reIndexCofinal J).family = S.family.reIndexCofinal J := rfl
@[simp] lemma reIndexCofinal_topology (J : BishopCofinalSubset.{w, u} I) (j : J.sub.carrier) :
    (S.reIndexCofinal J).topology j = S.topology (J.sub.emb j) := rfl
@[simp] lemma reIndexCofinal_space (J : BishopCofinalSubset.{w, u} I) (j : J.sub.carrier) :
    (S.reIndexCofinal J).space j = S.space (J.sub.emb j) := rfl
@[simp] lemma reIndexCofinal_transportHom (J : BishopCofinalSubset.{w, u} I)
    {j j' : J.sub.carrier} (h : J.toDirectedSet.le j j') :
    (S.reIndexCofinal J).transportHom h = S.transportHom h := rfl
end Basic

section Const
variable (I : BishopDirectedSet.{u}) (F : BishopSpace.{v})
/-- The constant direct spectrum over `I` with constant fiber Bishop space `F`. -/
def constDirectSpectrum : BishopDirectSpectrum.{v, u} I :=
  ⟨DirectBishopFamily.constDirectFamily I F.set, fun _ ↦ F.topology, fun {_ _} _ {_} hf ↦ hf⟩
@[simp] lemma constDirectSpectrum_family :
    (constDirectSpectrum I F).family = DirectBishopFamily.constDirectFamily I F.set := rfl
@[simp] lemma constDirectSpectrum_topology (i : I.set) :
    (constDirectSpectrum I F).topology i = F.topology := rfl
@[simp] lemma constDirectSpectrum_space (i : I.set) : (constDirectSpectrum I F).space i = F := rfl
@[simp] lemma constDirectSpectrum_transportHom {i j : I.set} (h : I.le i j) :
    (constDirectSpectrum I F).transportHom h = BishopHom.id F := rfl
end Const

section Maps
variable {I : BishopDirectedSet.{u}}
/-- A direct spectrum-map `Ψ : S₁.family ⇒ S₂.family` is *continuous* if every component `Ψ.app i`
is a Bishop morphism from `S₁.space i` to `S₂.space i`. -/
def IsContinuousMap (S₁ : BishopDirectSpectrum.{v, u} I) (S₂ : BishopDirectSpectrum.{w, u} I)
    (Ψ : DirectBishopFamilyMap S₁.family S₂.family) : Prop :=
  ∀ i : I.set, ∀ g ∈ S₂.topology i, g.comp (Ψ.app i) ∈ S₁.topology i
/-- Definitional unfolding of `BishopDirectSpectrum.IsContinuousMap`. -/
lemma isContinuousMap_def (S₁ : BishopDirectSpectrum.{v, u} I)
    (S₂ : BishopDirectSpectrum.{w, u} I) (Ψ : DirectBishopFamilyMap S₁.family S₂.family) :
    S₁.IsContinuousMap S₂ Ψ =
      (∀ i : I.set, ∀ g ∈ S₂.topology i, g.comp (Ψ.app i) ∈ S₁.topology i) := rfl
/-- Characterization of `BishopDirectSpectrum.IsContinuousMap`. -/
lemma isContinuousMap_iff {S₁ : BishopDirectSpectrum.{v, u} I}
    {S₂ : BishopDirectSpectrum.{w, u} I} {Ψ : DirectBishopFamilyMap S₁.family S₂.family} :
    S₁.IsContinuousMap S₂ Ψ ↔
      ∀ i : I.set, ∀ g ∈ S₂.topology i, g.comp (Ψ.app i) ∈ S₁.topology i := Iff.rfl
/-- The identity direct family-map on `S.family` is continuous. -/
theorem isContinuousMap_id (S : BishopDirectSpectrum.{v, u} I) :
    S.IsContinuousMap S (DirectBishopFamilyMap.id S.family) := fun _ _ hg ↦ hg
/-- Composition of continuous direct spectrum-maps is continuous. -/
theorem IsContinuousMap.comp {S₁ : BishopDirectSpectrum.{v, u} I}
    {S₂ : BishopDirectSpectrum.{w, u} I} {S₃ : BishopDirectSpectrum.{t, u} I}
    {Ξ : DirectBishopFamilyMap S₂.family S₃.family}
    {Ψ : DirectBishopFamilyMap S₁.family S₂.family}
    (hΞ : S₂.IsContinuousMap S₃ Ξ) (hΨ : S₁.IsContinuousMap S₂ Ψ) :
    S₁.IsContinuousMap S₃ (Ξ.comp Ψ) := fun i g hg ↦ hΨ i (g.comp (Ξ.app i)) (hΞ i g hg)

section AppHom
variable {S₁ : BishopDirectSpectrum.{v, u} I} {S₂ : BishopDirectSpectrum.{w, u} I}
  {Ψ : DirectBishopFamilyMap S₁.family S₂.family} (hΨ : S₁.IsContinuousMap S₂ Ψ)
/-- Component Bishop morphism `Ψ_i` of a continuous direct spectrum-map `Ψ`. -/
def IsContinuousMap.appHom (i : I.set) : BishopHom (S₁.space i) (S₂.space i) :=
  ⟨Ψ.app i, fun g hg ↦ hΨ i g hg⟩
@[simp] lemma IsContinuousMap.appHom_toFun (i : I.set) : (hΨ.appHom i).toFun = Ψ.app i := rfl
@[simp] lemma IsContinuousMap.appHom_apply (i : I.set) (x : S₁.family.obj i) :
    hΨ.appHom i x = Ψ.app i x := rfl
/-- Component Bishop morphisms commute with transport up to Bishop equivalence. -/
theorem IsContinuousMap.appHom_naturality {i j : I.set} (h : I.le i j) :
    (S₂.transportHom h).comp (hΨ.appHom i) ≈ (hΨ.appHom j).comp (S₁.transportHom h) :=
  fun x ↦ Ψ.naturality h x
end AppHom
end Maps
end BishopDirectSpectrum

/-- A bundled *continuous direct spectrum-map* between direct spectra `S₁` and `S₂`. -/
structure ContDirectSpectrumMap {I : BishopDirectedSet.{u}}
    (S₁ : BishopDirectSpectrum.{v, u} I) (S₂ : BishopDirectSpectrum.{w, u} I) where
  /-- The underlying direct family-map between fiber families. -/
  toFamilyMap : DirectBishopFamilyMap S₁.family S₂.family
  /-- Proof that every component is a Bishop morphism. -/
  continuous : S₁.IsContinuousMap S₂ toFamilyMap

namespace ContDirectSpectrumMap
variable {I : BishopDirectedSet.{u}}
  {S₁ : BishopDirectSpectrum.{v, u} I} {S₂ : BishopDirectSpectrum.{w, u} I}
  {S₃ : BishopDirectSpectrum.{t, u} I}
/-- Extensionality for `ContDirectSpectrumMap`. -/
@[ext] lemma ext {Φ Ξ : ContDirectSpectrumMap S₁ S₂}
    (h : ∀ i : I.set, Φ.toFamilyMap.app i = Ξ.toFamilyMap.app i) : Φ = Ξ := by
  cases Φ; cases Ξ; congr; exact DirectBishopFamilyMap.ext h
/-- Component Bishop morphism at index `i : I.set`. -/
def appHom (Φ : ContDirectSpectrumMap S₁ S₂) (i : I.set) :
    BishopHom (S₁.space i) (S₂.space i) := Φ.continuous.appHom i
@[simp] lemma appHom_toFun (Φ : ContDirectSpectrumMap S₁ S₂) (i : I.set) :
    (Φ.appHom i).toFun = Φ.toFamilyMap.app i := rfl
@[simp] lemma appHom_apply (Φ : ContDirectSpectrumMap S₁ S₂) (i : I.set) (x : S₁.family.obj i) :
    Φ.appHom i x = Φ.toFamilyMap.app i x := rfl
/-- Pointwise Bishop equivalence on `ContDirectSpectrumMap S₁ S₂`. -/
instance instSetoid : Setoid (ContDirectSpectrumMap S₁ S₂) :=
  ⟨fun Φ Ξ ↦ Φ.toFamilyMap ≈ Ξ.toFamilyMap,
    ⟨fun Φ ↦ Setoid.refl Φ.toFamilyMap, Setoid.symm, Setoid.trans⟩⟩
@[simp] lemma equiv_iff {Φ Ξ : ContDirectSpectrumMap S₁ S₂} :
    Φ ≈ Ξ ↔ ∀ (i : I.set) (x : S₁.family.obj i),
      Φ.toFamilyMap.app i x ≈ Ξ.toFamilyMap.app i x := Iff.rfl
/-- The Bishop set `Cnt_{(I, ≼_I)}(S₁, S₂)` of continuous direct spectrum-maps. -/
def contMapSet (S₁ : BishopDirectSpectrum.{v, u} I) (S₂ : BishopDirectSpectrum.{w, u} I) :
    BishopSet.{max u v w} := ⟨ContDirectSpectrumMap S₁ S₂, inferInstance⟩
@[simp] lemma contMapSet_equiv_iff {Φ Ξ : contMapSet S₁ S₂} :
    Φ ≈ Ξ ↔ ∀ (i : I.set) (x : S₁.family.obj i),
      Φ.toFamilyMap.app i x ≈ Ξ.toFamilyMap.app i x := Iff.rfl
/-- Identity continuous direct spectrum-map on `S`. -/
def id (S : BishopDirectSpectrum.{v, u} I) : ContDirectSpectrumMap S S :=
  ⟨DirectBishopFamilyMap.id S.family, S.isContinuousMap_id⟩
@[simp] lemma id_toFamilyMap (S : BishopDirectSpectrum.{v, u} I) :
    (id S).toFamilyMap = DirectBishopFamilyMap.id S.family := rfl
/-- Composition of continuous direct spectrum-maps `Ξ` and `Φ`. -/
def comp (Ξ : ContDirectSpectrumMap S₂ S₃) (Φ : ContDirectSpectrumMap S₁ S₂) :
    ContDirectSpectrumMap S₁ S₃ :=
  ⟨Ξ.toFamilyMap.comp Φ.toFamilyMap, Ξ.continuous.comp Φ.continuous⟩
@[simp] lemma comp_toFamilyMap (Ξ : ContDirectSpectrumMap S₂ S₃)
    (Φ : ContDirectSpectrumMap S₁ S₂) :
    (Ξ.comp Φ).toFamilyMap = Ξ.toFamilyMap.comp Φ.toFamilyMap := rfl
@[simp] lemma id_comp (Φ : ContDirectSpectrumMap S₁ S₂) : (id S₂).comp Φ = Φ := by ext i; simp
@[simp] lemma comp_id (Φ : ContDirectSpectrumMap S₁ S₂) : Φ.comp (id S₁) = Φ := by ext i; simp
@[simp] lemma comp_assoc {S₄ : BishopDirectSpectrum.{r, u} I}
    (Ψ : ContDirectSpectrumMap S₃ S₄) (Ξ : ContDirectSpectrumMap S₂ S₃)
    (Φ : ContDirectSpectrumMap S₁ S₂) : (Ψ.comp Ξ).comp Φ = Ψ.comp (Ξ.comp Φ) := rfl
/-- Composition of continuous direct spectrum-maps respects Bishop equivalence. -/
lemma comp_congr {Ξ₁ Ξ₂ : ContDirectSpectrumMap S₂ S₃} {Φ₁ Φ₂ : ContDirectSpectrumMap S₁ S₂}
    (hΞ : Ξ₁ ≈ Ξ₂) (hΦ : Φ₁ ≈ Φ₂) : Ξ₁.comp Φ₁ ≈ Ξ₂.comp Φ₂ :=
  DirectBishopFamilyMap.comp_congr hΞ hΦ
end ContDirectSpectrumMap

namespace BishopDirectSpectrum
variable {I : BishopDirectedSet.{u}}
/-- Equivalence of direct spectra `S₁` and `S₂` via mutually inverse continuous maps. -/
def Equiv (S₁ : BishopDirectSpectrum.{v, u} I) (S₂ : BishopDirectSpectrum.{w, u} I) : Prop :=
  ∃ (Φ : ContDirectSpectrumMap S₁ S₂) (Ξ : ContDirectSpectrumMap S₂ S₁),
    Φ.comp Ξ ≈ ContDirectSpectrumMap.id S₂ ∧ Ξ.comp Φ ≈ ContDirectSpectrumMap.id S₁
/-- Definitional unfolding of `BishopDirectSpectrum.Equiv`. -/
lemma equiv_def (S₁ : BishopDirectSpectrum.{v, u} I) (S₂ : BishopDirectSpectrum.{w, u} I) :
    S₁.Equiv S₂ = (∃ (Φ : ContDirectSpectrumMap S₁ S₂) (Ξ : ContDirectSpectrumMap S₂ S₁),
      Φ.comp Ξ ≈ ContDirectSpectrumMap.id S₂ ∧ Ξ.comp Φ ≈ ContDirectSpectrumMap.id S₁) := rfl
/-- Characterization of `BishopDirectSpectrum.Equiv`. -/
lemma equiv_iff {S₁ : BishopDirectSpectrum.{v, u} I} {S₂ : BishopDirectSpectrum.{w, u} I} :
    S₁.Equiv S₂ ↔ ∃ (Φ : ContDirectSpectrumMap S₁ S₂) (Ξ : ContDirectSpectrumMap S₂ S₁),
      Φ.comp Ξ ≈ ContDirectSpectrumMap.id S₂ ∧ Ξ.comp Φ ≈ ContDirectSpectrumMap.id S₁ := Iff.rfl
/-- Reflexivity of `BishopDirectSpectrum.Equiv`. -/
theorem equiv_refl (S : BishopDirectSpectrum.{v, u} I) : S.Equiv S :=
  ⟨ContDirectSpectrumMap.id S, ContDirectSpectrumMap.id S,
    fun _ x ↦ Setoid.refl x, fun _ x ↦ Setoid.refl x⟩
/-- Symmetry of `BishopDirectSpectrum.Equiv`. -/
theorem equiv_symm {S₁ : BishopDirectSpectrum.{v, u} I} {S₂ : BishopDirectSpectrum.{w, u} I}
    (h : S₁.Equiv S₂) : S₂.Equiv S₁ := let ⟨Φ, Ξ, hΦΞ, hΞΦ⟩ := h; ⟨Ξ, Φ, hΞΦ, hΦΞ⟩
/-- Transitivity of `BishopDirectSpectrum.Equiv`. -/
theorem equiv_trans {S₁ : BishopDirectSpectrum.{v, u} I} {S₂ : BishopDirectSpectrum.{w, u} I}
    {S₃ : BishopDirectSpectrum.{t, u} I} (h₁ : S₁.Equiv S₂) (h₂ : S₂.Equiv S₃) : S₁.Equiv S₃ :=
  let ⟨Φ₁, Ξ₁, h₁₁, h₁₂⟩ := h₁; let ⟨Φ₂, Ξ₂, h₂₁, h₂₂⟩ := h₂
  ⟨Φ₂.comp Φ₁, Ξ₁.comp Ξ₂,
    fun i z ↦ Setoid.trans ((Φ₂.toFamilyMap.app i).map_rel (h₁₁ i (Ξ₂.toFamilyMap.app i z)))
      (h₂₁ i z),
    fun i x ↦ Setoid.trans ((Ξ₁.toFamilyMap.app i).map_rel (h₂₂ i (Φ₁.toFamilyMap.app i x)))
      (h₁₂ i x)⟩
end BishopDirectSpectrum
end DirectSpectraAPI

/-! ### Contravariant Direct Spectra of Bishop Spaces -/

/-- A *contravariant direct spectrum of Bishop spaces* over a directed Bishop set `I` equips each
fiber `family.obj i` of a contravariant direct family with a Bishop topology `topology i` such that
every contravariant transport map along `I.le i j` is a Bishop morphism `F_j → F_i`. -/
structure BishopContraSpectrum.{v, u} (I : BishopDirectedSet.{u}) where
  /-- The underlying contravariant direct family of Bishop sets. -/
  family : ContraBishopFamily.{v, u} I
  /-- The Bishop topology assigned to the fiber `family.obj i` at each `i : I.set`. -/
  topology : ∀ i : I.set, BishopTopology (family.obj i)
  /-- Compatibility of fiber topologies with contravariant transport along `I.le i j`. -/
  transport_pullback_mem : ∀ ⦃i j : I.set⦄ (h : I.le i j)
    ⦃f : BishopFun (family.obj i) BishopSet.real⦄,
    f ∈ topology i → f.comp (family.transport h) ∈ topology j

section ContraSpectraAPI
universe u v w t r

namespace BishopContraSpectrum
section Basic
variable {I : BishopDirectedSet.{u}} (S : BishopContraSpectrum.{v, u} I)
/-- The Bishop space `(S.family.obj i, S.topology i)` at index `i : I.set`. -/
@[reducible] def space (i : I.set) : BishopSpace.{v} := ⟨S.family.obj i, S.topology i⟩
@[simp] lemma space_set (i : I.set) : (S.space i).set = S.family.obj i := rfl
@[simp] lemma space_topology (i : I.set) : (S.space i).topology = S.topology i := rfl
/-- Contravariant transport Bishop morphism `λ_{ji}^≽ : BishopHom (S.space j) (S.space i)`. -/
def transportHom {i j : I.set} (h : I.le i j) : BishopHom (S.space j) (S.space i) :=
  ⟨S.family.transport h, fun _ hf ↦ S.transport_pullback_mem h hf⟩
@[simp] lemma transportHom_toFun {i j : I.set} (h : I.le i j) :
    (S.transportHom h).toFun = S.family.transport h := rfl
@[simp] lemma transportHom_apply {i j : I.set} (h : I.le i j) (x : S.family.obj j) :
    S.transportHom h x = S.family.transport h x := rfl
/-- Covariant pullback `(λ_{ji}^≽)* : F_i → F_j` on fiber topologies along `h : I.le i j`. -/
def topologyPullback {i j : I.set} (h : I.le i j) :
    BishopFun (S.space i).topologySet (S.space j).topologySet := (S.transportHom h).pullbackMap
@[simp] lemma topologyPullback_apply {i j : I.set} (h : I.le i j) (f : (S.space i).topologySet) :
    (S.topologyPullback h f).1 = f.1.comp (S.family.transport h) := rfl
/-- The covariant direct family of fiber topologies `(F_i)_{i ∈ I}` associated to `S`. -/
def topologyFamily : DirectBishopFamily.{v, u} I where
  obj i := (S.space i).topologySet
  transport _ _ h := (S.transportHom h).pullbackMap
  transport_id i h f := BishopSpace.topologySet_equiv_iff.mpr <| BishopFun.ext fun x ↦
    BishopSet.real_equiv_iff.mp (f.1.map_rel (S.family.transport_id i h x))
  transport_comp hij hjk hik f := BishopSpace.topologySet_equiv_iff.mpr <| BishopFun.ext fun x ↦
    BishopSet.real_equiv_iff.mp (f.1.map_rel (S.family.transport_comp hij hjk hik x))
@[simp] lemma topologyFamily_obj (i : I.set) :
    S.topologyFamily.obj i = (S.space i).topologySet := rfl
@[simp] lemma topologyFamily_transport {i j : I.set} (h : I.le i j) :
    S.topologyFamily.transport h = (S.transportHom h).pullbackMap := rfl
/-- Restrict a contravariant direct spectrum `S` over `I` to a cofinal subset `J` (`S ∘ e`). -/
def reIndexCofinal (J : BishopCofinalSubset.{w, u} I) :
    BishopContraSpectrum.{v, w} J.toDirectedSet :=
  ⟨S.family.reIndexCofinal J, fun j ↦ S.topology (J.sub.emb j),
    fun {_ _} hij {_} hf ↦ S.transport_pullback_mem hij hf⟩
@[simp] lemma reIndexCofinal_family (J : BishopCofinalSubset.{w, u} I) :
    (S.reIndexCofinal J).family = S.family.reIndexCofinal J := rfl
@[simp] lemma reIndexCofinal_topology (J : BishopCofinalSubset.{w, u} I) (j : J.sub.carrier) :
    (S.reIndexCofinal J).topology j = S.topology (J.sub.emb j) := rfl
@[simp] lemma reIndexCofinal_space (J : BishopCofinalSubset.{w, u} I) (j : J.sub.carrier) :
    (S.reIndexCofinal J).space j = S.space (J.sub.emb j) := rfl
@[simp] lemma reIndexCofinal_transportHom (J : BishopCofinalSubset.{w, u} I)
    {j j' : J.sub.carrier} (h : J.toDirectedSet.le j j') :
    (S.reIndexCofinal J).transportHom h = S.transportHom h := rfl
end Basic

section Const
variable (I : BishopDirectedSet.{u}) (F : BishopSpace.{v})
/-- The constant contravariant direct spectrum over `I` with constant fiber Bishop space `F`. -/
def constContraSpectrum : BishopContraSpectrum.{v, u} I :=
  ⟨ContraBishopFamily.constContraFamily I F.set, fun _ ↦ F.topology, fun {_ _} _ {_} hf ↦ hf⟩
@[simp] lemma constContraSpectrum_family :
    (constContraSpectrum I F).family = ContraBishopFamily.constContraFamily I F.set := rfl
@[simp] lemma constContraSpectrum_topology (i : I.set) :
    (constContraSpectrum I F).topology i = F.topology := rfl
@[simp] lemma constContraSpectrum_space (i : I.set) : (constContraSpectrum I F).space i = F := rfl
end Const

section Maps
variable {I : BishopDirectedSet.{u}}
/-- A contravariant direct spectrum-map `Ψ : S₁.family ⇒ S₂.family` is *continuous* if every
component `Ψ.app i` is a Bishop morphism from `S₁.space i` to `S₂.space i`. -/
def IsContinuousMap (S₁ : BishopContraSpectrum.{v, u} I) (S₂ : BishopContraSpectrum.{w, u} I)
    (Ψ : ContraBishopFamilyMap S₁.family S₂.family) : Prop :=
  ∀ i : I.set, ∀ g ∈ S₂.topology i, g.comp (Ψ.app i) ∈ S₁.topology i
/-- Definitional unfolding of `BishopContraSpectrum.IsContinuousMap`. -/
lemma isContinuousMap_def (S₁ : BishopContraSpectrum.{v, u} I)
    (S₂ : BishopContraSpectrum.{w, u} I) (Ψ : ContraBishopFamilyMap S₁.family S₂.family) :
    S₁.IsContinuousMap S₂ Ψ =
      (∀ i : I.set, ∀ g ∈ S₂.topology i, g.comp (Ψ.app i) ∈ S₁.topology i) := rfl
/-- Characterization of `BishopContraSpectrum.IsContinuousMap`. -/
lemma isContinuousMap_iff {S₁ : BishopContraSpectrum.{v, u} I}
    {S₂ : BishopContraSpectrum.{w, u} I} {Ψ : ContraBishopFamilyMap S₁.family S₂.family} :
    S₁.IsContinuousMap S₂ Ψ ↔
      ∀ i : I.set, ∀ g ∈ S₂.topology i, g.comp (Ψ.app i) ∈ S₁.topology i := Iff.rfl
/-- The identity contravariant direct family-map on `S.family` is continuous. -/
theorem isContinuousMap_id (S : BishopContraSpectrum.{v, u} I) :
    S.IsContinuousMap S (ContraBishopFamilyMap.id S.family) := fun _ _ hg ↦ hg
/-- Composition of continuous contravariant direct spectrum-maps is continuous. -/
theorem IsContinuousMap.comp {S₁ : BishopContraSpectrum.{v, u} I}
    {S₂ : BishopContraSpectrum.{w, u} I} {S₃ : BishopContraSpectrum.{t, u} I}
    {Ξ : ContraBishopFamilyMap S₂.family S₃.family}
    {Ψ : ContraBishopFamilyMap S₁.family S₂.family}
    (hΞ : S₂.IsContinuousMap S₃ Ξ) (hΨ : S₁.IsContinuousMap S₂ Ψ) :
    S₁.IsContinuousMap S₃ (Ξ.comp Ψ) := fun i g hg ↦ hΨ i (g.comp (Ξ.app i)) (hΞ i g hg)

section AppHom
variable {S₁ : BishopContraSpectrum.{v, u} I} {S₂ : BishopContraSpectrum.{w, u} I}
  {Ψ : ContraBishopFamilyMap S₁.family S₂.family} (hΨ : S₁.IsContinuousMap S₂ Ψ)
/-- Component Bishop morphism `Ψ_i` of a continuous contravariant direct spectrum-map `Ψ`. -/
def IsContinuousMap.appHom (i : I.set) : BishopHom (S₁.space i) (S₂.space i) :=
  ⟨Ψ.app i, fun g hg ↦ hΨ i g hg⟩
@[simp] lemma IsContinuousMap.appHom_toFun (i : I.set) : (hΨ.appHom i).toFun = Ψ.app i := rfl
@[simp] lemma IsContinuousMap.appHom_apply (i : I.set) (x : S₁.family.obj i) :
    hΨ.appHom i x = Ψ.app i x := rfl
end AppHom
end Maps
end BishopContraSpectrum

/-- A bundled *continuous contravariant direct spectrum-map* between `S₁` and `S₂`. -/
structure ContContraSpectrumMap {I : BishopDirectedSet.{u}}
    (S₁ : BishopContraSpectrum.{v, u} I) (S₂ : BishopContraSpectrum.{w, u} I) where
  /-- The underlying contravariant direct family-map between fiber families. -/
  toFamilyMap : ContraBishopFamilyMap S₁.family S₂.family
  /-- Proof that every component is a Bishop morphism. -/
  continuous : S₁.IsContinuousMap S₂ toFamilyMap

namespace ContContraSpectrumMap
variable {I : BishopDirectedSet.{u}}
  {S₁ : BishopContraSpectrum.{v, u} I} {S₂ : BishopContraSpectrum.{w, u} I}
  {S₃ : BishopContraSpectrum.{t, u} I}
/-- Extensionality for `ContContraSpectrumMap`. -/
@[ext] lemma ext {Φ Ξ : ContContraSpectrumMap S₁ S₂}
    (h : ∀ i : I.set, Φ.toFamilyMap.app i = Ξ.toFamilyMap.app i) : Φ = Ξ := by
  cases Φ; cases Ξ; congr; exact ContraBishopFamilyMap.ext h
/-- Component Bishop morphism at index `i : I.set`. -/
def appHom (Φ : ContContraSpectrumMap S₁ S₂) (i : I.set) :
    BishopHom (S₁.space i) (S₂.space i) := Φ.continuous.appHom i
@[simp] lemma appHom_toFun (Φ : ContContraSpectrumMap S₁ S₂) (i : I.set) :
    (Φ.appHom i).toFun = Φ.toFamilyMap.app i := rfl
@[simp] lemma appHom_apply (Φ : ContContraSpectrumMap S₁ S₂) (i : I.set) (x : S₁.family.obj i) :
    Φ.appHom i x = Φ.toFamilyMap.app i x := rfl
/-- Pointwise Bishop equivalence on `ContContraSpectrumMap S₁ S₂`. -/
instance instSetoid : Setoid (ContContraSpectrumMap S₁ S₂) :=
  ⟨fun Φ Ξ ↦ Φ.toFamilyMap ≈ Ξ.toFamilyMap,
    ⟨fun Φ ↦ Setoid.refl Φ.toFamilyMap, Setoid.symm, Setoid.trans⟩⟩
@[simp] lemma equiv_iff {Φ Ξ : ContContraSpectrumMap S₁ S₂} :
    Φ ≈ Ξ ↔ ∀ (i : I.set) (x : S₁.family.obj i),
      Φ.toFamilyMap.app i x ≈ Ξ.toFamilyMap.app i x := Iff.rfl
/-- The Bishop set `Cnt_{(I, ≽_I)}(S₁, S₂)` of continuous contravariant direct spectrum-maps. -/
def contMapSet (S₁ : BishopContraSpectrum.{v, u} I) (S₂ : BishopContraSpectrum.{w, u} I) :
    BishopSet.{max u v w} := ⟨ContContraSpectrumMap S₁ S₂, inferInstance⟩
@[simp] lemma contMapSet_equiv_iff {Φ Ξ : contMapSet S₁ S₂} :
    Φ ≈ Ξ ↔ ∀ (i : I.set) (x : S₁.family.obj i),
      Φ.toFamilyMap.app i x ≈ Ξ.toFamilyMap.app i x := Iff.rfl
/-- Identity continuous contravariant direct spectrum-map on `S`. -/
def id (S : BishopContraSpectrum.{v, u} I) : ContContraSpectrumMap S S :=
  ⟨ContraBishopFamilyMap.id S.family, S.isContinuousMap_id⟩
@[simp] lemma id_toFamilyMap (S : BishopContraSpectrum.{v, u} I) :
    (id S).toFamilyMap = ContraBishopFamilyMap.id S.family := rfl
/-- Composition of continuous contravariant direct spectrum-maps `Ξ` and `Φ`. -/
def comp (Ξ : ContContraSpectrumMap S₂ S₃) (Φ : ContContraSpectrumMap S₁ S₂) :
    ContContraSpectrumMap S₁ S₃ :=
  ⟨Ξ.toFamilyMap.comp Φ.toFamilyMap, Ξ.continuous.comp Φ.continuous⟩
@[simp] lemma comp_toFamilyMap (Ξ : ContContraSpectrumMap S₂ S₃)
    (Φ : ContContraSpectrumMap S₁ S₂) :
    (Ξ.comp Φ).toFamilyMap = Ξ.toFamilyMap.comp Φ.toFamilyMap := rfl
@[simp] lemma id_comp (Φ : ContContraSpectrumMap S₁ S₂) : (id S₂).comp Φ = Φ := by ext i; simp
@[simp] lemma comp_id (Φ : ContContraSpectrumMap S₁ S₂) : Φ.comp (id S₁) = Φ := by ext i; simp
@[simp] lemma comp_assoc {S₄ : BishopContraSpectrum.{r, u} I}
    (Ψ : ContContraSpectrumMap S₃ S₄) (Ξ : ContContraSpectrumMap S₂ S₃)
    (Φ : ContContraSpectrumMap S₁ S₂) : (Ψ.comp Ξ).comp Φ = Ψ.comp (Ξ.comp Φ) := rfl
/-- Composition of continuous contravariant direct spectrum-maps respects Bishop equivalence. -/
lemma comp_congr {Ξ₁ Ξ₂ : ContContraSpectrumMap S₂ S₃} {Φ₁ Φ₂ : ContContraSpectrumMap S₁ S₂}
    (hΞ : Ξ₁ ≈ Ξ₂) (hΦ : Φ₁ ≈ Φ₂) : Ξ₁.comp Φ₁ ≈ Ξ₂.comp Φ₂ :=
  ContraBishopFamilyMap.comp_congr hΞ hΦ
end ContContraSpectrumMap

namespace BishopContraSpectrum
variable {I : BishopDirectedSet.{u}}
/-- Equivalence of contravariant direct spectra `S₁` and `S₂` via mutually inverse maps. -/
def Equiv (S₁ : BishopContraSpectrum.{v, u} I) (S₂ : BishopContraSpectrum.{w, u} I) : Prop :=
  ∃ (Φ : ContContraSpectrumMap S₁ S₂) (Ξ : ContContraSpectrumMap S₂ S₁),
    Φ.comp Ξ ≈ ContContraSpectrumMap.id S₂ ∧ Ξ.comp Φ ≈ ContContraSpectrumMap.id S₁
/-- Definitional unfolding of `BishopContraSpectrum.Equiv`. -/
lemma equiv_def (S₁ : BishopContraSpectrum.{v, u} I) (S₂ : BishopContraSpectrum.{w, u} I) :
    S₁.Equiv S₂ = (∃ (Φ : ContContraSpectrumMap S₁ S₂) (Ξ : ContContraSpectrumMap S₂ S₁),
      Φ.comp Ξ ≈ ContContraSpectrumMap.id S₂ ∧ Ξ.comp Φ ≈ ContContraSpectrumMap.id S₁) := rfl
/-- Characterization of `BishopContraSpectrum.Equiv`. -/
lemma equiv_iff {S₁ : BishopContraSpectrum.{v, u} I} {S₂ : BishopContraSpectrum.{w, u} I} :
    S₁.Equiv S₂ ↔ ∃ (Φ : ContContraSpectrumMap S₁ S₂) (Ξ : ContContraSpectrumMap S₂ S₁),
      Φ.comp Ξ ≈ ContContraSpectrumMap.id S₂ ∧ Ξ.comp Φ ≈ ContContraSpectrumMap.id S₁ := Iff.rfl
/-- Reflexivity of `BishopContraSpectrum.Equiv`. -/
theorem equiv_refl (S : BishopContraSpectrum.{v, u} I) : S.Equiv S :=
  ⟨ContContraSpectrumMap.id S, ContContraSpectrumMap.id S,
    fun _ x ↦ Setoid.refl x, fun _ x ↦ Setoid.refl x⟩
/-- Symmetry of `BishopContraSpectrum.Equiv`. -/
theorem equiv_symm {S₁ : BishopContraSpectrum.{v, u} I} {S₂ : BishopContraSpectrum.{w, u} I}
    (h : S₁.Equiv S₂) : S₂.Equiv S₁ := let ⟨Φ, Ξ, hΦΞ, hΞΦ⟩ := h; ⟨Ξ, Φ, hΞΦ, hΦΞ⟩
/-- Transitivity of `BishopContraSpectrum.Equiv`. -/
theorem equiv_trans {S₁ : BishopContraSpectrum.{v, u} I} {S₂ : BishopContraSpectrum.{w, u} I}
    {S₃ : BishopContraSpectrum.{t, u} I} (h₁ : S₁.Equiv S₂) (h₂ : S₂.Equiv S₃) : S₁.Equiv S₃ :=
  let ⟨Φ₁, Ξ₁, h₁₁, h₁₂⟩ := h₁; let ⟨Φ₂, Ξ₂, h₂₁, h₂₂⟩ := h₂
  ⟨Φ₂.comp Φ₁, Ξ₁.comp Ξ₂,
    fun i z ↦ Setoid.trans ((Φ₂.toFamilyMap.app i).map_rel (h₁₁ i (Ξ₂.toFamilyMap.app i z)))
      (h₂₁ i z),
    fun i x ↦ Setoid.trans ((Ξ₁.toFamilyMap.app i).map_rel (h₂₂ i (Φ₁.toFamilyMap.app i x)))
      (h₁₂ i x)⟩
end BishopContraSpectrum
end ContraSpectraAPI

/-! ### Contravariant Topology Family, Sum Bishop Space, and Induced Morphisms -/

section SumBishopSpace
universe u v w t

namespace BishopDirectSpectrum
section SingleSpectrum
variable {I : BishopDirectedSet.{u}} (S : BishopDirectSpectrum.{v, u} I)

/-- The contravariant direct family `Φ^{Λ^≼}` of fiber topologies `(F_i)_{i ∈ I}` associated to a
covariant direct spectrum `S`, with transport `(S.transportHom h).pullbackMap : F_j → F_i`. -/
def topologyFamily : ContraBishopFamily.{v, u} I where
  obj i := (S.space i).topologySet
  transport _ _ h := (S.transportHom h).pullbackMap
  transport_id i h f := BishopSpace.topologySet_equiv_iff.mpr <| BishopFun.ext fun x ↦
    BishopSet.real_equiv_iff.mp (f.1.map_rel (S.family.transport_id i h x))
  transport_comp hij hjk hik f := BishopSpace.topologySet_equiv_iff.mpr <| BishopFun.ext fun x ↦
    BishopSet.real_equiv_iff.mp (f.1.map_rel (S.family.transport_comp hij hjk hik x))
@[simp] lemma topologyFamily_obj (i : I.set) :
    S.topologyFamily.obj i = (S.space i).topologySet := rfl
@[simp] lemma topologyFamily_transport {i j : I.set} (h : I.le i j) :
    S.topologyFamily.transport h = (S.transportHom h).pullbackMap := rfl
/-- Explicit underlying Bishop function of `S.topologyFamily.transport h f`. -/
lemma topologyFamily_transport_apply {i j : I.set} (h : I.le i j) (f : (S.space j).topologySet) :
    (S.topologyFamily.transport h f).1 = f.1.comp (S.family.transport h) := rfl
/-- Real-valued Bishop function `f_Θ : directSum S.family → ℝ` induced by a contravariant
dependent topology section `Θ : contraProd S.topologyFamily` via `f_Θ ⟨i, x⟩ := (Θ.1 i).1 x`. -/
def sumSectionFun (Θ : contraProd S.topologyFamily) :
    BishopFun (directSum S.family) BishopSet.real where
  toFun p := (Θ.1 p.1).1 p.2
  map_rel' p q hpq := by
    obtain ⟨k, hp, hq, hxy⟩ := hpq
    have hpΘ := BishopSpace.topologySet_equiv_iff.mp (Θ.2 hp)
    have hqΘ := BishopSpace.topologySet_equiv_iff.mp (Θ.2 hq)
    calc (Θ.1 p.1).1 p.2
      _ = (Θ.1 k).1 (S.family.transport hp p.2) := DFunLike.congr_fun hpΘ p.2
      _ = (Θ.1 k).1 (S.family.transport hq q.2) :=
        BishopSet.real_equiv_iff.mp ((Θ.1 k).1.map_rel hxy)
      _ = (Θ.1 q.1).1 q.2 := (DFunLike.congr_fun hqΘ q.2).symm
@[simp] lemma sumSectionFun_apply (Θ : contraProd S.topologyFamily) (p : directSum S.family) :
    S.sumSectionFun Θ p = (Θ.1 p.1).1 p.2 := rfl
@[simp] lemma sumSectionFun_comp_directIncl (Θ : contraProd S.topologyFamily) (i : I.set) :
    (S.sumSectionFun Θ).comp (directIncl S.family i) = (Θ.1 i).1 := rfl
/-- Equivalent contravariant topology sections induce equal functions on `directSum S.family`. -/
theorem sumSectionFun_congr {Θ₁ Θ₂ : contraProd S.topologyFamily} (h : Θ₁ ≈ Θ₂) :
    S.sumSectionFun Θ₁ = S.sumSectionFun Θ₂ :=
  BishopFun.ext fun p ↦ DFunLike.congr_fun (BishopSpace.topologySet_equiv_iff.mp (h p.1)) p.2
/-- The *sum Bishop topology* `∫^≼_{i ∈ I} F_i` on `directSum S.family`, generated inductively by
all section functions `S.sumSectionFun Θ` for `Θ : contraProd S.topologyFamily`. -/
def sumBishopTopology : BishopTopology (directSum S.family) :=
  BishopTopology.bishopClosure {f | ∃ Θ : contraProd S.topologyFamily, f = S.sumSectionFun Θ}
/-- Definitional unfolding of `BishopDirectSpectrum.sumBishopTopology`. -/
lemma sumBishopTopology_def : S.sumBishopTopology =
    BishopTopology.bishopClosure {f | ∃ Θ : contraProd S.topologyFamily, f = S.sumSectionFun Θ} :=
  rfl
/-- Every section function `S.sumSectionFun Θ` belongs to `S.sumBishopTopology`. -/
theorem sumSectionFun_mem_sumBishopTopology (Θ : contraProd S.topologyFamily) :
    S.sumSectionFun Θ ∈ S.sumBishopTopology := BishopTopology.mem_bishopClosure_of_mem ⟨Θ, rfl⟩
/-- `S.sumBishopTopology ≤ G` iff `G` contains `S.sumSectionFun Θ` for every `Θ`. -/
theorem sumBishopTopology_le_iff {G : BishopTopology (directSum S.family)} :
    S.sumBishopTopology ≤ G ↔ ∀ Θ : contraProd S.topologyFamily, S.sumSectionFun Θ ∈ G := by
  rw [sumBishopTopology_def, BishopTopology.bishopClosure_le_iff]
  exact ⟨fun h Θ ↦ h ⟨Θ, rfl⟩, by rintro h _ ⟨Θ, rfl⟩; exact h Θ⟩
/-- Pullback characterization for `S.sumBishopTopology` via `∨`-lifting. -/
theorem pullback_sumBishopTopology_iff (F : BishopSpace.{w})
    (h : BishopFun F.set (directSum S.family)) :
    (∀ g ∈ S.sumBishopTopology, g.comp h ∈ F.topology) ↔
      ∀ Θ : contraProd S.topologyFamily, (S.sumSectionFun Θ).comp h ∈ F.topology := by
  rw [sumBishopTopology_def, bishopHom_vee_lifting]
  exact ⟨fun hg Θ ↦ hg (S.sumSectionFun Θ) ⟨Θ, rfl⟩, by rintro hg _ ⟨Θ, rfl⟩; exact hg Θ⟩
/-- The *sum Bishop space* `∑^≼_{i ∈ I} F_i := (directSum S.family, S.sumBishopTopology)`. -/
@[reducible] def sumBishopSpace : BishopSpace.{max u v} := ⟨directSum S.family, S.sumBishopTopology⟩
@[simp] lemma sumBishopSpace_set : S.sumBishopSpace.set = directSum S.family := rfl
@[simp] lemma sumBishopSpace_topology : S.sumBishopSpace.topology = S.sumBishopTopology := rfl
/-- Canonical insertion `e_i^{Λ^≼}` as a Bishop morphism `S.space i → S.sumBishopSpace`. -/
def directInclHom (i : I.set) : BishopHom (S.space i) S.sumBishopSpace :=
  BishopHom.ofVeeLifting (S.space i)
    {f | ∃ Θ : contraProd S.topologyFamily, f = S.sumSectionFun Θ}
    (directIncl S.family i) (by rintro _ ⟨Θ, rfl⟩; exact (Θ.1 i).2)
@[simp] lemma directInclHom_toFun (i : I.set) :
    (S.directInclHom i).toFun = directIncl S.family i := rfl
@[simp] lemma directInclHom_apply (i : I.set) (x : S.family.obj i) :
    S.directInclHom i x = ⟨i, x⟩ := rfl
/-- Canonical insertions `S.directInclHom` commute with transport up to Bishop equivalence. -/
theorem directInclHom_comp_transportHom {i j : I.set} (h : I.le i j) :
    (S.directInclHom j).comp (S.transportHom h) ≈ S.directInclHom i :=
  fun x ↦ ⟨j, I.le_refl j, h, S.family.transport_id j (I.le_refl j) (S.family.transport h x)⟩
end SingleSpectrum

section Morphisms
variable {I : BishopDirectedSet.{u}}
  (S₁ : BishopDirectSpectrum.{v, u} I) (S₂ : BishopDirectSpectrum.{w, u} I)
  (Ψ : DirectBishopFamilyMap S₁.family S₂.family) (hΨ : S₁.IsContinuousMap S₂ Ψ)
/-- If `Ψ : S₁.family ⇒ S₂.family` is continuous, then for every `h : I.le i j` the pullback
square `(λ_{ij}^≼)* ∘ (Ψ_j)* = (Ψ_i)* ∘ (μ_{ij}^≼)*` from `G_j` to `F_i` commutes. -/
theorem pullback_comm_of_continuous {i j : I.set} (h : I.le i j) (g : (S₂.space j).topologySet) :
    (S₁.transportHom h).pullbackMap ((hΨ.appHom j).pullbackMap g) =
      (hΨ.appHom i).pullbackMap ((S₂.transportHom h).pullbackMap g) :=
  Subtype.ext <| BishopFun.ext fun x ↦
    BishopSet.real_equiv_iff.mp (g.1.map_rel (Setoid.symm (Ψ.naturality h x)))
/-- Induced contravariant direct family-map `S₂.topologyFamily ⇒ S₁.topologyFamily` associated to
a continuous direct spectrum-map `Ψ`. -/
def topologyFamilyMap : ContraBishopFamilyMap S₂.topologyFamily S₁.topologyFamily where
  app i := (hΨ.appHom i).pullbackMap
  naturality _ _ h g := BishopSpace.topologySet_equiv_iff.mpr
    (congrArg Subtype.val (S₁.pullback_comm_of_continuous S₂ Ψ hΨ h g))
@[simp] lemma topologyFamilyMap_app (i : I.set) :
    (S₁.topologyFamilyMap S₂ Ψ hΨ).app i = (hΨ.appHom i).pullbackMap := rfl
/-- Pullback of a contravariant topology section `H ∈ ∏^≽_{i ∈ I} G_i` along a continuous direct
spectrum-map `Ψ : S₁ ⇒ S₂`, yielding `H* ∈ ∏^≽_{i ∈ I} F_i` defined by `H*_i := H_i ∘ Ψ_i`. -/
def pullbackContraSection (H : contraProd S₂.topologyFamily) : contraProd S₁.topologyFamily :=
  contraPiMap (S₁.topologyFamilyMap S₂ Ψ hΨ) H
@[simp] lemma pullbackContraSection_apply (H : contraProd S₂.topologyFamily) (i : I.set) :
    ((S₁.pullbackContraSection S₂ Ψ hΨ H).1 i).1 = (H.1 i).1.comp (Ψ.app i) := rfl
@[simp] lemma sumSectionFun_pullbackContraSection (H : contraProd S₂.topologyFamily) :
    S₁.sumSectionFun (S₁.pullbackContraSection S₂ Ψ hΨ H) =
      (S₂.sumSectionFun H).comp (directSigmaMap Ψ) := rfl
/-- Induced Bishop morphism `Σ^≼ Ψ : S₁.sumBishopSpace → S₂.sumBishopSpace` of a continuous direct
spectrum-map `Ψ`. -/
def directSigmaHom : BishopHom S₁.sumBishopSpace S₂.sumBishopSpace :=
  BishopHom.ofVeeLifting S₁.sumBishopSpace
    {g | ∃ H : contraProd S₂.topologyFamily, g = S₂.sumSectionFun H}
    (directSigmaMap Ψ) (by
      rintro _ ⟨H, rfl⟩
      exact S₁.sumSectionFun_mem_sumBishopTopology (S₁.pullbackContraSection S₂ Ψ hΨ H))
@[simp] lemma directSigmaHom_toFun : (S₁.directSigmaHom S₂ Ψ hΨ).toFun = directSigmaMap Ψ := rfl
@[simp] lemma directSigmaHom_apply (p : directSum S₁.family) :
    S₁.directSigmaHom S₂ Ψ hΨ p = ⟨p.1, Ψ.app p.1 p.2⟩ := rfl
/-- Naturality of `directInclHom` with respect to `directSigmaHom`. -/
theorem directSigmaHom_comp_directInclHom (i : I.set) :
    (S₁.directSigmaHom S₂ Ψ hΨ).comp (S₁.directInclHom i) ≈
      (S₂.directInclHom i).comp (hΨ.appHom i) := directSigmaMap_comp_incl Ψ i
end Morphisms

section Functorial
variable {I : BishopDirectedSet.{u}}
/-- Equivalent continuous direct spectrum-maps induce equivalent morphisms on sum Bishop spaces. -/
theorem directSigmaHom_congr (S₁ : BishopDirectSpectrum.{v, u} I)
    (S₂ : BishopDirectSpectrum.{w, u} I) {Ψ₁ Ψ₂ : DirectBishopFamilyMap S₁.family S₂.family}
    (hΨ₁ : S₁.IsContinuousMap S₂ Ψ₁) (hΨ₂ : S₁.IsContinuousMap S₂ Ψ₂) (h : Ψ₁ ≈ Ψ₂) :
    S₁.directSigmaHom S₂ Ψ₁ hΨ₁ ≈ S₁.directSigmaHom S₂ Ψ₂ hΨ₂ :=
  fun p ↦ ⟨p.1, I.le_refl p.1, I.le_refl p.1,
    (S₂.family.transport (I.le_refl p.1)).map_rel (h p.1 p.2)⟩
/-- `directSigmaHom` sends the identity direct family-map to `BishopHom.id`. -/
@[simp] theorem directSigmaHom_id (S : BishopDirectSpectrum.{v, u} I) :
    S.directSigmaHom S (DirectBishopFamilyMap.id S.family) S.isContinuousMap_id =
      BishopHom.id S.sumBishopSpace := by ext ⟨_, _⟩; rfl
/-- `directSigmaHom` preserves composition of continuous direct spectrum-maps. -/
@[simp] theorem directSigmaHom_comp (S₁ : BishopDirectSpectrum.{v, u} I)
    (S₂ : BishopDirectSpectrum.{w, u} I) (S₃ : BishopDirectSpectrum.{t, u} I)
    (Ξ : DirectBishopFamilyMap S₂.family S₃.family) (hΞ : S₂.IsContinuousMap S₃ Ξ)
    (Ψ : DirectBishopFamilyMap S₁.family S₂.family) (hΨ : S₁.IsContinuousMap S₂ Ψ) :
    S₁.directSigmaHom S₃ (Ξ.comp Ψ) (hΞ.comp hΨ) =
      (S₂.directSigmaHom S₃ Ξ hΞ).comp (S₁.directSigmaHom S₂ Ψ hΨ) := by ext ⟨_, _⟩; rfl
end Functorial
end BishopDirectSpectrum

namespace ContDirectSpectrumMap
variable {I : BishopDirectedSet.{u}}
  {S₁ : BishopDirectSpectrum.{v, u} I} {S₂ : BishopDirectSpectrum.{w, u} I}
/-- Induced Bishop morphism between sum Bishop spaces from a bundled `ContDirectSpectrumMap`. -/
def sumHom (Φ : ContDirectSpectrumMap S₁ S₂) : BishopHom S₁.sumBishopSpace S₂.sumBishopSpace :=
  S₁.directSigmaHom S₂ Φ.toFamilyMap Φ.continuous
@[simp] lemma sumHom_apply (Φ : ContDirectSpectrumMap S₁ S₂) (p : directSum S₁.family) :
    Φ.sumHom p = ⟨p.1, Φ.toFamilyMap.app p.1 p.2⟩ := rfl
end ContDirectSpectrumMap

namespace BishopDirectSpectrum
/-- Equivalent direct spectra induce Bishop-isomorphic sum Bishop spaces. -/
theorem sumBishopSpace_iso_of_equiv {I : BishopDirectedSet.{u}}
    {S₁ : BishopDirectSpectrum.{v, u} I} {S₂ : BishopDirectSpectrum.{w, u} I}
    (h : S₁.Equiv S₂) : S₁.sumBishopSpace.Iso S₂.sumBishopSpace :=
  let ⟨Φ, Ξ, hΦΞ, hΞΦ⟩ := h
  ⟨⟨Φ.sumHom, Ξ.sumHom,
    fun p ↦ S₁.directSigmaHom_congr S₁ (Ξ.comp Φ).continuous S₁.isContinuousMap_id hΞΦ p,
    fun q ↦ S₂.directSigmaHom_congr S₂ (Φ.comp Ξ).continuous S₂.isContinuousMap_id hΦΞ q⟩⟩
end BishopDirectSpectrum
end SumBishopSpace

/-! ### Concrete Non-Constant Direct Spectrum over `(ℕ, ≤)` on `ℝ` -/

section ConcreteWitness
/-- Translation Bishop function `x ↦ x + c` on `BishopSet.real`. -/
def realTranslateFun (c : ℝ) : BishopFun BishopSet.real BishopSet.real where
  toFun (x : ℝ) := (x + c : ℝ)
  map_rel' (x y : ℝ) hxy := by
    have h : x = y := BishopSet.real_equiv_iff.mp hxy; change (x + c : ℝ) = y + c; rw [h]
@[simp] lemma realTranslateFun_apply (c x : ℝ) : realTranslateFun c x = x + c := rfl
/-- Every translation `realTranslateFun c` belongs to `BishopTopology.bicReal`. -/
theorem realTranslateFun_mem_bicReal (c : ℝ) : realTranslateFun c ∈ BishopTopology.bicReal :=
  bishopContinuous_id.add (bishopContinuous_const c)
/-- Non-constant covariant direct family over `(ℕ, ≤)` with fibers `ℝ` and shift transport maps. -/
def natShiftFamily : DirectBishopFamily.{0, 0} BishopDirectedSet.nat where
  obj _ := BishopSet.real
  transport {i j : ℕ} _ := realTranslateFun ((j : ℝ) - (i : ℝ))
  transport_id (i : ℕ) _ (x : ℝ) :=
    BishopSet.real_equiv_iff.mpr (by change x + ((i : ℝ) - (i : ℝ)) = x; ring)
  transport_comp {i j k : ℕ} _ _ _ (x : ℝ) := BishopSet.real_equiv_iff.mpr (by
    change (x + ((j : ℝ) - (i : ℝ))) + ((k : ℝ) - (j : ℝ)) = x + ((k : ℝ) - (i : ℝ)); ring)
/-- Non-constant direct spectrum over `(ℕ, ≤)` with fibers `BishopSpace.real` and shift maps. -/
def natShiftDirectSpectrum : BishopDirectSpectrum.{0, 0} BishopDirectedSet.nat where
  family := natShiftFamily
  topology _ := BishopTopology.bicReal
  transport_pullback_mem {i j : ℕ} _ {_} hf := (BishopTopology.mem_bicReal_iff.mp hf).comp
    (bishopContinuous_id.add (bishopContinuous_const ((j : ℝ) - (i : ℝ))))
@[simp] lemma natShiftDirectSpectrum_space (i : ℕ) :
    natShiftDirectSpectrum.space i = BishopSpace.real := rfl
/-- Explicit non-identity action of `natShiftDirectSpectrum.transportHom` along `0 ≤ 1`. -/
theorem natShiftDirectSpectrum_transport_nonconstant :
    natShiftDirectSpectrum.transportHom (i := (0 : ℕ)) (j := (1 : ℕ)) (Nat.zero_le 1) (0 : ℝ) =
      (1 : ℝ) := by change (0 : ℝ) + (((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) = 1; norm_num
/-- Non-constant contravariant topology section `Θ_i(x) = x - (i : ℝ)` over
`natShiftDirectSpectrum.topologyFamily`. -/
def natShiftContraSection : contraProd natShiftDirectSpectrum.topologyFamily where
  val (i : ℕ) := ⟨realTranslateFun (-(i : ℝ)), realTranslateFun_mem_bicReal (-(i : ℝ))⟩
  property (i j : ℕ) _ := BishopSpace.topologySet_equiv_iff.mpr <| BishopFun.ext fun (x : ℝ) ↦ by
    change x + -(i : ℝ) = (x + ((j : ℝ) - (i : ℝ))) + -(j : ℝ); ring
/-- `sumSectionFun natShiftContraSection` belongs to `sumBishopTopology`, separates inequivalent
fiber points, and identifies transport-equivalent pairs across distinct fibers. -/
theorem natShiftSumSection_witness :
    natShiftDirectSpectrum.sumSectionFun natShiftContraSection ∈
        natShiftDirectSpectrum.sumBishopTopology ∧
      natShiftDirectSpectrum.sumSectionFun natShiftContraSection
          (natShiftDirectSpectrum.directInclHom (0 : ℕ) (0 : ℝ)) ≠
        natShiftDirectSpectrum.sumSectionFun natShiftContraSection
          (natShiftDirectSpectrum.directInclHom (0 : ℕ) (1 : ℝ)) ∧
      natShiftDirectSpectrum.directInclHom (0 : ℕ) (0 : ℝ) ≈
        natShiftDirectSpectrum.directInclHom (1 : ℕ) (1 : ℝ) := by
  refine ⟨natShiftDirectSpectrum.sumSectionFun_mem_sumBishopTopology natShiftContraSection, ?_, ?_⟩
  · change (0 : ℝ) + -((0 : ℕ) : ℝ) ≠ (1 : ℝ) + -((0 : ℕ) : ℝ); norm_num
  · refine ⟨(1 : ℕ), Nat.zero_le 1, Nat.le_refl 1, BishopSet.real_equiv_iff.mpr ?_⟩
    change (0 : ℝ) + (((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) =
      (1 : ℝ) + (((1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)); norm_num
/-- Continuous direct spectrum-map from `natShiftDirectSpectrum` to the constant real spectrum. -/
def natShiftToConstMap :
    ContDirectSpectrumMap natShiftDirectSpectrum
      (BishopDirectSpectrum.constDirectSpectrum BishopDirectedSet.nat BishopSpace.real) where
  toFamilyMap :=
    { app := fun (i : ℕ) ↦ realTranslateFun (-(i : ℝ))
      naturality := fun (i j : ℕ) _ (x : ℝ) ↦ BishopSet.real_equiv_iff.mpr (by
        change x + -(i : ℝ) = (x + ((j : ℝ) - (i : ℝ))) + -(j : ℝ); ring) }
  continuous _ _ hg := (BishopTopology.mem_bicReal_iff.mp hg).comp
    (bishopContinuous_id.add (bishopContinuous_const _))
/-- Inverse continuous direct spectrum-map from the constant real spectrum to
`natShiftDirectSpectrum`. -/
def constToNatShiftMap :
    ContDirectSpectrumMap
      (BishopDirectSpectrum.constDirectSpectrum BishopDirectedSet.nat BishopSpace.real)
      natShiftDirectSpectrum where
  toFamilyMap :=
    { app := fun (i : ℕ) ↦ realTranslateFun (i : ℝ)
      naturality := fun (i j : ℕ) _ (y : ℝ) ↦ BishopSet.real_equiv_iff.mpr (by
        change (y + (i : ℝ)) + ((j : ℝ) - (i : ℝ)) = y + (j : ℝ); ring) }
  continuous _ _ hg := (BishopTopology.mem_bicReal_iff.mp hg).comp
    (bishopContinuous_id.add (bishopContinuous_const _))
/-- `natShiftDirectSpectrum` is equivalent to the constant real direct spectrum over `(ℕ, ≤)`. -/
theorem natShiftDirectSpectrum_equiv_const :
    natShiftDirectSpectrum.Equiv
      (BishopDirectSpectrum.constDirectSpectrum BishopDirectedSet.nat BishopSpace.real) :=
  ⟨natShiftToConstMap, constToNatShiftMap,
    fun (i : ℕ) (y : ℝ) ↦ BishopSet.real_equiv_iff.mpr (by
      change (y + (i : ℝ)) + -(i : ℝ) = y; ring),
    fun (i : ℕ) (x : ℝ) ↦ BishopSet.real_equiv_iff.mpr (by
      change (x + -(i : ℝ)) + (i : ℝ) = x; ring)⟩
/-- Explicit evaluation of the induced sum-space morphism `natShiftToConstMap.sumHom`. -/
theorem natShiftToConstMap_sumHom_eval :
    natShiftToConstMap.sumHom (natShiftDirectSpectrum.directInclHom (2 : ℕ) (5 : ℝ)) =
      (⟨(2 : ℕ), (3 : ℝ)⟩ :
        directSum (BishopDirectSpectrum.constDirectSpectrum
          BishopDirectedSet.nat BishopSpace.real).family) := by
  refine Sigma.ext rfl (heq_of_eq ?_); change (5 : ℝ) + -((2 : ℕ) : ℝ) = 3; norm_num
end ConcreteWitness

end Papers.arxiv_1907_03273
