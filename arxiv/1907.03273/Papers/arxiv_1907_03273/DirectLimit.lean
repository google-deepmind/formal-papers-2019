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
public import Papers.arxiv_1907_03273.Spectra
public import Papers.arxiv_1907_03273.EquivalenceClasses

/-!
# Direct Limits of Direct Spectra of Bishop Spaces

Formalization of the first part of Section 9 (`submission.tex`, lines 2944–3406) of Iosif Petrakis,
"Direct spectra of Bishop spaces and their limits" (`arXiv:1907.03273v4`, LMCS 17(2:4), 2021),
under standard Lean axioms: the direct limit Bishop set (`directLimitSet`) and canonical insertions
(`directLimitIncl`), the direct limit Bishop topology (`directLimitTopology`) and direct limit
Bishop space (`directLimitSpace`), the direct limit of a constant direct spectrum, the universal
property of the direct limit (`directLimitDesc`, `directLimitSpace_universal`,
`directLimitSpace_iso_of_universal`), common fiber representatives (`IsRepresentative`,
`exists_common_representatives`), and functoriality of induced direct-limit maps and morphisms
(`directLimitMapFun`, `directLimitMapHom`, `ContDirectSpectrumMap.directLimitHom`,
`directLimitSpace_iso_of_equiv`).

## Main declarations

- `BishopDirectSpectrum.directLimitSet`, `BishopDirectSpectrum.directLimitQuot`,
  `BishopDirectSpectrum.directSumEquivDirectLimitSet`, `BishopDirectSpectrum.directLimitIncl`.
- `BishopDirectSpectrum.directLimitSectionFun`, `BishopDirectSpectrum.directLimitTopology`,
  `BishopDirectSpectrum.directLimitSpace`, `BishopDirectSpectrum.sumToDirectLimitIso`.
- `BishopDirectSpectrum.directLimitInclHom`, `BishopDirectSpectrum.directLimitDesc`,
  `BishopDirectSpectrum.directLimitDesc_unique`, `BishopDirectSpectrum.directLimitSpace_universal`,
  `BishopDirectSpectrum.directLimitSpace_iso_of_universal`.
- `BishopDirectSpectrum.constDirectSpectrum_directLimitIsoOfIndex`,
  `BishopDirectSpectrum.constDirectSpectrum_directLimitIso`,
  `BishopDirectSpectrum.constDirectSpectrum_directLimit_iso`,
  `exists_directLimit_iso_of_nonempty`, `emptyDirectedSet`,
  `not_constDirectSpectrum_directLimit_iso_empty`, `not_exists_directLimit_iso_real_empty`.
- `BishopDirectSpectrum.IsRepresentative`, `BishopDirectSpectrum.exists_common_representatives`.
- `BishopDirectSpectrum.directLimitMapFun`, `BishopDirectSpectrum.directLimitMapHom`,
  `BishopDirectSpectrum.isEmbedding_directLimitMapFun`, `ContDirectSpectrumMap.directLimitHom`,
  `BishopDirectSpectrum.directLimitSpace_iso_of_equiv`,
  `natShiftDirectSpectrum_directLimit_iso_real`.

## Source correspondence

`arXiv:1907.03273v4` (`submission.tex`), Section 9: Definition 9.1, Remark 9.2, Definition 9.3,
Remark 9.4, Proposition 9.5, Definition 9.6, Proposition 9.7, Theorem 9.8, and Proposition 9.9.

## Implementation notes

See `README.md` (`## Formalization Notes`) regarding the inhabitedness hypothesis `[Nonempty I.set]`
(or an explicit index `(i₀ : I.set)`) in Remark 9.4 (`submission.tex`, lines 3033–3040), since
Definition 4.1 admits the empty directed set `emptyDirectedSet`.
-/
@[expose] public section
namespace Papers.arxiv_1907_03273

open PaperLib.Topology

section DirectLimitTheory
universe u v w t

namespace BishopDirectSpectrum

/-! ### Direct Limit Set and Canonical Fiber Insertions -/

section DirectLimitSet
variable {I : BishopDirectedSet.{u}} (S : BishopDirectSpectrum.{v, u} I)

/-- The *direct limit* Bishop set `lim_{→} λ₀(i)` of a direct spectrum `S`, defined as the
canonical equality-class quotient `eqlQuot (directSum S.family)`. -/
def directLimitSet : BishopSet.{max u v} := eqlQuot (directSum S.family)
/-- Definitional unfolding of `BishopDirectSpectrum.directLimitSet`. -/
lemma directLimitSet_def : S.directLimitSet = eqlQuot (directSum S.family) := rfl

/-- Canonical quotient map `eql₀* : directSum S.family → S.directLimitSet` sending `(i, x)` to
its equality class in `S.directLimitSet`. -/
def directLimitQuot : BishopFun (directSum S.family) S.directLimitSet :=
  eqlStar (directSum S.family)
/-- Definitional unfolding of `BishopDirectSpectrum.directLimitQuot`. -/
lemma directLimitQuot_def : S.directLimitQuot = eqlStar (directSum S.family) := rfl
@[simp] lemma directLimitQuot_val (p : directSum S.family) : (S.directLimitQuot p).val = p := rfl
@[simp] lemma directLimitPoint_equiv_iff {p q : S.directLimitSet} :
    p ≈ q ↔ p.val ≈ q.val := eqlQuot_point_equiv_iff

/-- Two quotient images in `S.directLimitSet` are equivalent iff their preimages are equivalent
in `directSum S.family`. -/
theorem directLimitQuot_sum_equiv_iff {p q : directSum S.family} :
    S.directLimitQuot p ≈ S.directLimitQuot q ↔ p ≈ q := eqlQuot_equiv_iff
/-- Explicit cofinal-transport characterization of Bishop equality on `S.directLimitSet` between
`S.directLimitQuot ⟨i, x⟩` and `S.directLimitQuot ⟨j, y⟩`. -/
theorem directLimitQuot_equiv_iff {i j : I.set} {x : S.family.obj i} {y : S.family.obj j} :
    S.directLimitQuot ⟨i, x⟩ ≈ S.directLimitQuot ⟨j, y⟩ ↔
      ∃ (k : I.set) (hi : I.le i k) (hj : I.le j k),
        S.family.transport hi x ≈ S.family.transport hj y := eqlQuot_equiv_iff
/-- Subset-equivalence characterization of Bishop equality on `S.directLimitSet` via equality
classes in `(eqlFamily (directSum S.family)).subset`. -/
theorem directLimitQuot_subsetEquiv_iff {p q : directSum S.family} :
    S.directLimitQuot p ≈ S.directLimitQuot q ↔
      ((eqlFamily (directSum S.family)).subset p).SubsetEquiv
        ((eqlFamily (directSum S.family)).subset q) := Iff.rfl
/-- `S.directLimitQuot` is surjective onto `S.directLimitSet`. -/
theorem isSurjective_directLimitQuot : S.directLimitQuot.IsSurjective :=
  isSurjective_eqlStar (directSum S.family)
/-- `S.directLimitQuot` is a Bishop embedding from `directSum S.family` into `S.directLimitSet`. -/
theorem isEmbedding_directLimitQuot : S.directLimitQuot.IsEmbedding :=
  isEmbedding_eqlStar (directSum S.family)
/-- Canonical set-level `BishopEquiv` between `directSum S.family` and `S.directLimitSet`. -/
def directSumEquivDirectLimitSet : BishopEquiv (directSum S.family) S.directLimitSet :=
  eqlQuotEquiv (directSum S.family)
@[simp] lemma directSumEquivDirectLimitSet_toFun :
    S.directSumEquivDirectLimitSet.toFun = S.directLimitQuot := rfl
/-- Canonical fiber insertion `eql_i : S.family.obj i → S.directLimitSet` sending `x` to
`S.directLimitQuot ⟨i, x⟩`. -/
def directLimitIncl (i : I.set) : BishopFun (S.family.obj i) S.directLimitSet :=
  S.directLimitQuot.comp (directIncl S.family i)
/-- Definitional unfolding of `BishopDirectSpectrum.directLimitIncl`. -/
lemma directLimitIncl_def (i : I.set) :
    S.directLimitIncl i = S.directLimitQuot.comp (directIncl S.family i) := rfl
@[simp] lemma directLimitIncl_apply (i : I.set) (x : S.family.obj i) :
    S.directLimitIncl i x = S.directLimitQuot ⟨i, x⟩ := rfl
/-- Characterization of equality between fiber insertions `S.directLimitIncl i x` and
`S.directLimitIncl j y` via transport to a common upper bound `k : I.set`. -/
theorem directLimitIncl_equiv_iff {i j : I.set} {x : S.family.obj i} {y : S.family.obj j} :
    S.directLimitIncl i x ≈ S.directLimitIncl j y ↔
      ∃ (k : I.set) (hi : I.le i k) (hj : I.le j k),
        S.family.transport hi x ≈ S.family.transport hj y := S.directLimitQuot_equiv_iff
/-- Canonical fiber insertions commute with the direct-family transport maps up to pointwise
Bishop equivalence. -/
theorem directLimitIncl_comp_transport {i j : I.set} (h : I.le i j) :
    (S.directLimitIncl j).comp (S.family.transport h) ≈ S.directLimitIncl i :=
  fun x ↦ S.directLimitQuot.map_rel (S.directInclHom_comp_transportHom h x)
end DirectLimitSet

/-! ### Direct Limit Topology and Direct Limit Bishop Space -/

section DirectLimitTopology
variable {I : BishopDirectedSet.{u}} (S : BishopDirectSpectrum.{v, u} I)

/-- Descended real-valued Bishop function `eql₀ f_Θ : S.directLimitSet → ℝ` associated to a
contravariant topology section `Θ : contraProd S.topologyFamily`. -/
def directLimitSectionFun (Θ : contraProd S.topologyFamily) :
    BishopFun S.directLimitSet BishopSet.real := eqlFun (S.sumSectionFun Θ)
/-- Definitional unfolding of `BishopDirectSpectrum.directLimitSectionFun`. -/
lemma directLimitSectionFun_def (Θ : contraProd S.topologyFamily) :
    S.directLimitSectionFun Θ = eqlFun (S.sumSectionFun Θ) := rfl
@[simp] lemma directLimitSectionFun_comp_quot (Θ : contraProd S.topologyFamily) :
    (S.directLimitSectionFun Θ).comp S.directLimitQuot = S.sumSectionFun Θ := rfl
@[simp] lemma directLimitSectionFun_quot_apply (Θ : contraProd S.topologyFamily)
    (p : directSum S.family) :
    S.directLimitSectionFun Θ (S.directLimitQuot p) = (Θ.1 p.1).1 p.2 := rfl
@[simp] lemma directLimitSectionFun_comp_incl (Θ : contraProd S.topologyFamily) (i : I.set) :
    (S.directLimitSectionFun Θ).comp (S.directLimitIncl i) = (Θ.1 i).1 := rfl
/-- Pointwise evaluation of `S.directLimitSectionFun Θ` on `S.directLimitIncl i x`. -/
lemma directLimitSectionFun_incl_apply (Θ : contraProd S.topologyFamily) (i : I.set)
    (x : S.family.obj i) : S.directLimitSectionFun Θ (S.directLimitIncl i x) = (Θ.1 i).1 x := rfl

/-- Equivalent contravariant topology sections induce equal functions on `S.directLimitSet`. -/
theorem directLimitSectionFun_congr {Θ₁ Θ₂ : contraProd S.topologyFamily} (h : Θ₁ ≈ Θ₂) :
    S.directLimitSectionFun Θ₁ = S.directLimitSectionFun Θ₂ :=
  congrArg eqlFun (S.sumSectionFun_congr h)
/-- The *direct limit Bishop topology* `lim_{→} F_i` on `S.directLimitSet`, generated as the
Bishop closure of all descended section functions `S.directLimitSectionFun Θ`. -/
def directLimitTopology : BishopTopology S.directLimitSet :=
  BishopTopology.bishopClosure
    {g | ∃ Θ : contraProd S.topologyFamily, g = S.directLimitSectionFun Θ}
/-- Definitional unfolding of `BishopDirectSpectrum.directLimitTopology`. -/
lemma directLimitTopology_def : S.directLimitTopology =
    BishopTopology.bishopClosure
      {g | ∃ Θ : contraProd S.topologyFamily, g = S.directLimitSectionFun Θ} := rfl
/-- Every descended section function `S.directLimitSectionFun Θ` belongs to
`S.directLimitTopology`. -/
theorem directLimitSectionFun_mem_directLimitTopology (Θ : contraProd S.topologyFamily) :
    S.directLimitSectionFun Θ ∈ S.directLimitTopology :=
  BishopTopology.mem_bishopClosure_of_mem ⟨Θ, rfl⟩
/-- `S.directLimitTopology ≤ G` iff `G` contains `S.directLimitSectionFun Θ` for every `Θ`. -/
theorem directLimitTopology_le_iff {G : BishopTopology S.directLimitSet} :
    S.directLimitTopology ≤ G ↔
      ∀ Θ : contraProd S.topologyFamily, S.directLimitSectionFun Θ ∈ G := by
  rw [directLimitTopology_def, BishopTopology.bishopClosure_le_iff]
  exact ⟨fun h Θ ↦ h ⟨Θ, rfl⟩, by rintro h _ ⟨Θ, rfl⟩; exact h Θ⟩
/-- Pullback characterization of morphisms into `S.directLimitTopology` via `∨`-lifting. -/
theorem pullback_directLimitTopology_iff (F : BishopSpace.{w})
    (h : BishopFun F.set S.directLimitSet) :
    (∀ g ∈ S.directLimitTopology, g.comp h ∈ F.topology) ↔
      ∀ Θ : contraProd S.topologyFamily, (S.directLimitSectionFun Θ).comp h ∈ F.topology := by
  rw [directLimitTopology_def, bishopHom_vee_lifting]
  exact ⟨fun hg Θ ↦ hg (S.directLimitSectionFun Θ) ⟨Θ, rfl⟩,
    by rintro hg _ ⟨Θ, rfl⟩; exact hg Θ⟩
/-- The *direct limit Bishop space* `lim_{→} ℱ_i := (S.directLimitSet, S.directLimitTopology)`. -/
@[reducible] def directLimitSpace : BishopSpace.{max u v} :=
  ⟨S.directLimitSet, S.directLimitTopology⟩
@[simp] lemma directLimitSpace_set : S.directLimitSpace.set = S.directLimitSet := rfl
@[simp] lemma directLimitSpace_topology : S.directLimitSpace.topology = S.directLimitTopology := rfl
/-- Canonical quotient Bishop morphism from `S.sumBishopSpace` to `S.directLimitSpace`. -/
def sumToDirectLimitHom : BishopHom S.sumBishopSpace S.directLimitSpace :=
  BishopHom.ofVeeLifting S.sumBishopSpace
    {g | ∃ Θ : contraProd S.topologyFamily, g = S.directLimitSectionFun Θ}
    S.directLimitQuot (by rintro _ ⟨Θ, rfl⟩; exact S.sumSectionFun_mem_sumBishopTopology Θ)
@[simp] lemma sumToDirectLimitHom_toFun : S.sumToDirectLimitHom.toFun = S.directLimitQuot := rfl
@[simp] lemma sumToDirectLimitHom_apply (p : directSum S.family) :
    S.sumToDirectLimitHom p = S.directLimitQuot p := rfl
/-- Canonical inverse Bishop morphism from `S.directLimitSpace` to `S.sumBishopSpace`. -/
def directLimitToSumHom : BishopHom S.directLimitSpace S.sumBishopSpace :=
  BishopHom.ofVeeLifting S.directLimitSpace
    {f | ∃ Θ : contraProd S.topologyFamily, f = S.sumSectionFun Θ}
    S.directSumEquivDirectLimitSet.invFun
    (by rintro _ ⟨Θ, rfl⟩; exact S.directLimitSectionFun_mem_directLimitTopology Θ)
/-- Structural Bishop isomorphism between `S.sumBishopSpace` and `S.directLimitSpace`. -/
def sumToDirectLimitIso : BishopIso S.sumBishopSpace S.directLimitSpace :=
  ⟨S.sumToDirectLimitHom, S.directLimitToSumHom,
    S.directSumEquivDirectLimitSet.left_inv, S.directSumEquivDirectLimitSet.right_inv⟩
@[simp] lemma sumToDirectLimitIso_toHom :
    S.sumToDirectLimitIso.toHom = S.sumToDirectLimitHom := rfl
@[simp] lemma sumToDirectLimitIso_invHom :
    S.sumToDirectLimitIso.invHom = S.directLimitToSumHom := rfl
end DirectLimitTopology

/-! ### Universal Property of the Direct Limit -/

section UniversalProperty
variable {I : BishopDirectedSet.{u}} (S : BishopDirectSpectrum.{v, u} I)

/-- Canonical insertion `eql_i` as a Bishop morphism `S.space i → S.directLimitSpace`. -/
def directLimitInclHom (i : I.set) : BishopHom (S.space i) S.directLimitSpace :=
  BishopHom.ofVeeLifting (S.space i)
    {g | ∃ Θ : contraProd S.topologyFamily, g = S.directLimitSectionFun Θ}
    (S.directLimitIncl i) (by rintro _ ⟨Θ, rfl⟩; exact (Θ.1 i).2)
@[simp] lemma directLimitInclHom_toFun (i : I.set) :
    (S.directLimitInclHom i).toFun = S.directLimitIncl i := rfl
@[simp] lemma directLimitInclHom_apply (i : I.set) (x : S.family.obj i) :
    S.directLimitInclHom i x = S.directLimitQuot ⟨i, x⟩ := rfl

/-- Canonical insertion morphisms `S.directLimitInclHom` commute with transport morphisms up to
pointwise Bishop equivalence. -/
theorem directLimitInclHom_comp_transportHom {i j : I.set} (h : I.le i j) :
    (S.directLimitInclHom j).comp (S.transportHom h) ≈ S.directLimitInclHom i :=
  S.directLimitIncl_comp_transport h

section Cocone
variable {G : BishopSpace.{w}} (ε : ∀ i : I.set, BishopHom (S.space i) G)
  (hε : ∀ ⦃i j : I.set⦄ (hij : I.le i j), (ε j).comp (S.transportHom hij) ≈ ε i)
include hε
/-- Underlying Bishop function on `directSum S.family` induced by a compatible cocone `ε`. -/
def sumDescFun : BishopFun (directSum S.family) G.set where
  toFun p := ε p.1 p.2
  map_rel' p q hpq := by
    obtain ⟨k, hp, hq, hxy⟩ := hpq
    exact Setoid.trans (Setoid.symm (hε hp p.2))
      (Setoid.trans ((ε k).map_rel hxy) (hε hq q.2))

/-- Contravariant topology section `Θ_g(i) := g ∘ ε_i` constructed from a compatible cocone `ε`
and `g ∈ G.topology`. -/
def descContraSection {g : BishopFun G.set BishopSet.real} (hg : g ∈ G.topology) :
    contraProd S.topologyFamily where
  val i := ⟨g.comp (ε i).toFun, (ε i).pullback_mem hg⟩
  property _ _ hij := BishopSpace.topologySet_equiv_iff.mpr <| BishopFun.ext fun x ↦
    BishopSet.real_equiv_iff.mp (g.map_rel (Setoid.symm (hε hij x)))

/-- Universal cocone descent `h : S.directLimitSpace → G` induced by a family of morphisms
`ε_i : S.space i → G` commuting with transport along `I.le`, sending `eql₀(i, x)` to `ε_i(x)`. -/
def directLimitDesc : BishopHom S.directLimitSpace G where
  toFun := eqlFun (S.sumDescFun ε hε)
  pullback_mem' _ hg :=
    S.directLimitSectionFun_mem_directLimitTopology (S.descContraSection ε hε hg)

@[simp] lemma directLimitDesc_quot_apply (p : directSum S.family) :
    S.directLimitDesc ε hε (S.directLimitQuot p) = ε p.1 p.2 := rfl
/-- Pointwise evaluation of `S.directLimitDesc ε hε` on `S.directLimitIncl i x`. -/
lemma directLimitDesc_incl_apply (i : I.set) (x : S.family.obj i) :
    S.directLimitDesc ε hε (S.directLimitIncl i x) = ε i x := rfl
@[simp] lemma directLimitDesc_comp_inclHom (i : I.set) :
    (S.directLimitDesc ε hε).comp (S.directLimitInclHom i) = ε i := by ext x; rfl

/-- Uniqueness up to Bishop equivalence of the universal cocone morphism out of
`S.directLimitSpace`. -/
theorem directLimitDesc_unique (h' : BishopHom S.directLimitSpace G)
    (hh' : ∀ i : I.set, h'.comp (S.directLimitInclHom i) ≈ ε i) :
    h' ≈ S.directLimitDesc ε hε := fun z ↦ hh' z.val.1 z.val.2

/-- Universal property of `S.directLimitSpace`: every transport-compatible family of morphisms
`ε_i : S.space i → G` factors uniquely (up to Bishop equivalence) through
`S.directLimitInclHom`. -/
theorem directLimitSpace_universal :
    ∃ h : BishopHom S.directLimitSpace G,
      (∀ i : I.set, h.comp (S.directLimitInclHom i) ≈ ε i) ∧
        ∀ h' : BishopHom S.directLimitSpace G,
          (∀ i : I.set, h'.comp (S.directLimitInclHom i) ≈ ε i) → h' ≈ h :=
  ⟨S.directLimitDesc ε hε, fun i x ↦ Setoid.refl (ε i x), S.directLimitDesc_unique ε hε⟩
end Cocone

/-- Uniqueness of the direct limit up to Bishop isomorphism: any Bishop space `L` equipped with a
transport-compatible cocone `ι` satisfying the universal property of direct limits is
Bishop-isomorphic to `S.directLimitSpace`. -/
theorem directLimitSpace_iso_of_universal (L : BishopSpace.{w})
    (ι : ∀ i : I.set, BishopHom (S.space i) L)
    (hι : ∀ ⦃i j : I.set⦄ (hij : I.le i j), (ι j).comp (S.transportHom hij) ≈ ι i)
    (hUnivMax : ∀ (G : BishopSpace.{max u v}) (ε : ∀ i : I.set, BishopHom (S.space i) G),
      (∀ ⦃i j : I.set⦄ (hij : I.le i j), (ε j).comp (S.transportHom hij) ≈ ε i) →
        ∃ h : BishopHom L G, (∀ i : I.set, h.comp (ι i) ≈ ε i) ∧
          ∀ h' : BishopHom L G, (∀ i : I.set, h'.comp (ι i) ≈ ε i) → h' ≈ h)
    (hUnivW : ∀ (G : BishopSpace.{w}) (ε : ∀ i : I.set, BishopHom (S.space i) G),
      (∀ ⦃i j : I.set⦄ (hij : I.le i j), (ε j).comp (S.transportHom hij) ≈ ε i) →
        ∃ h : BishopHom L G, (∀ i : I.set, h.comp (ι i) ≈ ε i) ∧
          ∀ h' : BishopHom L G, (∀ i : I.set, h'.comp (ι i) ≈ ε i) → h' ≈ h) :
    S.directLimitSpace.Iso L := by
  let toHom : BishopHom S.directLimitSpace L := S.directLimitDesc ι hι
  obtain ⟨invHom, hinv, _⟩ := hUnivMax S.directLimitSpace S.directLimitInclHom
    (fun _ _ hij ↦ S.directLimitInclHom_comp_transportHom hij)
  obtain ⟨hL, _, hLuniq⟩ := hUnivW L ι hι
  have hId : BishopHom.id L ≈ hL := hLuniq (BishopHom.id L) (fun i y ↦ Setoid.refl (ι i y))
  have hComp : toHom.comp invHom ≈ hL :=
    hLuniq (toHom.comp invHom) (fun i y ↦ toHom.map_rel (hinv i y))
  have hLeft : invHom.comp toHom ≈ BishopHom.id S.directLimitSpace := by
    have h1 := S.directLimitDesc_unique S.directLimitInclHom
      (fun _ _ hij ↦ S.directLimitInclHom_comp_transportHom hij) (invHom.comp toHom)
      (fun i x ↦ hinv i x)
    have h2 := S.directLimitDesc_unique S.directLimitInclHom
      (fun _ _ hij ↦ S.directLimitInclHom_comp_transportHom hij)
      (BishopHom.id S.directLimitSpace) (fun i x ↦ Setoid.refl _)
    exact Setoid.trans h1 (Setoid.symm h2)
  exact ⟨⟨toHom, invHom, hLeft, Setoid.trans hComp (Setoid.symm hId)⟩⟩
end UniversalProperty

/-! ### Direct Limit of a Constant Direct Spectrum -/

section ConstantSpectrum
/-- Given a chosen index `i₀ : I.set`, the direct limit of `constDirectSpectrum I G` is
canonically Bishop-isomorphic to `G`. -/
def constDirectSpectrum_directLimitIsoOfIndex (I : BishopDirectedSet.{u}) (G : BishopSpace.{v})
    (i₀ : I.set) : BishopIso (constDirectSpectrum I G).directLimitSpace G where
  toHom := (constDirectSpectrum I G).directLimitDesc (fun _ ↦ BishopHom.id G)
    (fun _ _ _ y ↦ Setoid.refl y)
  invHom := (constDirectSpectrum I G).directLimitInclHom i₀
  left_inv z := by
    obtain ⟨k, h₀, h₁⟩ := I.directed i₀ z.val.1
    exact (constDirectSpectrum I G).directLimitQuot_equiv_iff.mpr ⟨k, h₀, h₁, Setoid.refl z.val.2⟩
  right_inv y := Setoid.refl y

/-- Over a nonempty directed set `I`, the direct limit of `constDirectSpectrum I G` is
Bishop-isomorphic to `G`. -/
noncomputable def constDirectSpectrum_directLimitIso (I : BishopDirectedSet.{u}) [Nonempty I.set]
    (G : BishopSpace.{v}) : BishopIso (constDirectSpectrum I G).directLimitSpace G :=
  constDirectSpectrum_directLimitIsoOfIndex I G (Classical.arbitrary I.set)

/-- Propositional Bishop isomorphism between `(constDirectSpectrum I G).directLimitSpace` and `G`
when `I.set` is nonempty. -/
theorem constDirectSpectrum_directLimit_iso (I : BishopDirectedSet.{u}) [Nonempty I.set]
    (G : BishopSpace.{v}) : (constDirectSpectrum I G).directLimitSpace.Iso G :=
  ⟨constDirectSpectrum_directLimitIso I G⟩
end ConstantSpectrum

/-! ### Fiber Representatives in Direct Limits -/

section Representatives
variable {I : BishopDirectedSet.{u}} (S : BishopDirectSpectrum.{v, u} I)

/-- An element `x : S.family.obj i` is a *representative* of `z : S.directLimitSet` at index
`i : I.set` if `S.directLimitIncl i x ≈ z`. -/
def IsRepresentative (i : I.set) (x : S.family.obj i) (z : S.directLimitSet) : Prop :=
  S.directLimitIncl i x ≈ z
/-- Definitional unfolding of `BishopDirectSpectrum.IsRepresentative`. -/
lemma isRepresentative_def (i : I.set) (x : S.family.obj i) (z : S.directLimitSet) :
    S.IsRepresentative i x z = (S.directLimitIncl i x ≈ z) := rfl
@[simp] lemma isRepresentative_iff {i : I.set} {x : S.family.obj i} {z : S.directLimitSet} :
    S.IsRepresentative i x z ↔ S.directLimitIncl i x ≈ z := Iff.rfl

/-- Transporting a representative of `z` along `hij : I.le i j` yields a representative of `z` at
index `j`. -/
theorem IsRepresentative.transport {i j : I.set} {x : S.family.obj i} {z : S.directLimitSet}
    (hx : S.IsRepresentative i x z) (hij : I.le i j) :
    S.IsRepresentative j (S.family.transport hij x) z :=
  Setoid.trans (S.directLimitIncl_comp_transport hij x) hx

/-- Every finite nonempty tuple `z : Fin n → S.directLimitSet` (`1 ≤ n`) admits representatives in
a single common fiber `S.family.obj i`. -/
theorem exists_common_representatives {n : ℕ} (hn : 1 ≤ n) (z : Fin n → S.directLimitSet) :
    ∃ (i : I.set) (x : Fin n → S.family.obj i),
      ∀ l : Fin n, S.IsRepresentative i (x l) (z l) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · refine ⟨(z ⟨0, Nat.zero_lt_one⟩).val.1, fun _ ↦ (z ⟨0, Nat.zero_lt_one⟩).val.2, fun l ↦ ?_⟩
      obtain rfl : l = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp l.2)
      exact Setoid.refl _
    · obtain ⟨i₁, x₁, hx₁⟩ := ih (Nat.succ_le_succ (Nat.zero_le m)) (fun l ↦ z l.castSucc)
      let zLast : S.directLimitSet := z (Fin.last (m + 1))
      obtain ⟨k, hi₁, hi₂⟩ := I.directed i₁ zLast.val.1
      refine ⟨k, Fin.lastCases (S.family.transport hi₂ zLast.val.2)
        (fun l ↦ S.family.transport hi₁ (x₁ l)), fun l ↦ Fin.lastCases ?_ ?_ l⟩
      · simpa using (IsRepresentative.transport S (Setoid.refl zLast) hi₂)
      · intro l'; simpa using (hx₁ l').transport S hi₁
end Representatives

/-! ### Induced Maps, Morphisms, Embeddings, and Functoriality -/

section InducedMaps
variable {I : BishopDirectedSet.{u}}

section MapAPI
variable (S₁ : BishopDirectSpectrum.{v, u} I) (S₂ : BishopDirectSpectrum.{w, u} I)

section FixedMap
variable (Ψ : DirectBishopFamilyMap S₁.family S₂.family)

/-- Induced Bishop function `Ψ_→ : S₁.directLimitSet → S₂.directLimitSet` of a direct family-map
`Ψ : S₁.family ⇒ S₂.family`, sending `eql₀(i, x)` to `eql₀(i, Ψ_i(x))`. -/
def directLimitMapFun : BishopFun S₁.directLimitSet S₂.directLimitSet :=
  eqlFun (S₂.directLimitQuot.comp (directSigmaMap Ψ))
/-- Definitional unfolding of `BishopDirectSpectrum.directLimitMapFun`. -/
lemma directLimitMapFun_def :
    S₁.directLimitMapFun S₂ Ψ = eqlFun (S₂.directLimitQuot.comp (directSigmaMap Ψ)) := rfl
@[simp] lemma directLimitMapFun_quot_apply (p : directSum S₁.family) :
    S₁.directLimitMapFun S₂ Ψ (S₁.directLimitQuot p) =
      S₂.directLimitQuot ⟨p.1, Ψ.app p.1 p.2⟩ := rfl
/-- Pointwise evaluation of `S₁.directLimitMapFun S₂ Ψ` on `S₁.directLimitIncl i x`. -/
lemma directLimitMapFun_incl_apply (i : I.set) (x : S₁.family.obj i) :
    S₁.directLimitMapFun S₂ Ψ (S₁.directLimitIncl i x) = S₂.directLimitIncl i (Ψ.app i x) := rfl
@[simp] lemma directLimitMapFun_comp_incl (i : I.set) :
    (S₁.directLimitMapFun S₂ Ψ).comp (S₁.directLimitIncl i) =
      (S₂.directLimitIncl i).comp (Ψ.app i) := rfl

/-- Uniqueness up to pointwise Bishop equivalence of `S₁.directLimitMapFun S₂ Ψ` among maps
commuting with every fiber insertion `directLimitIncl i`. -/
theorem directLimitMapFun_unique (g : BishopFun S₁.directLimitSet S₂.directLimitSet)
    (hg : ∀ i : I.set, g.comp (S₁.directLimitIncl i) ≈ (S₂.directLimitIncl i).comp (Ψ.app i)) :
    g ≈ S₁.directLimitMapFun S₂ Ψ := fun z ↦ hg z.val.1 z.val.2

/-- Existence and uniqueness up to Bishop equivalence of the induced map `Ψ_→` commuting with all
fiber insertions `directLimitIncl i`. -/
theorem directLimitMapFun_exists_unique :
    ∃ f : BishopFun S₁.directLimitSet S₂.directLimitSet,
      (∀ i : I.set, f.comp (S₁.directLimitIncl i) ≈ (S₂.directLimitIncl i).comp (Ψ.app i)) ∧
        ∀ g : BishopFun S₁.directLimitSet S₂.directLimitSet,
          (∀ i : I.set, g.comp (S₁.directLimitIncl i) ≈
            (S₂.directLimitIncl i).comp (Ψ.app i)) → g ≈ f :=
  ⟨S₁.directLimitMapFun S₂ Ψ, fun i x ↦ Setoid.refl (S₂.directLimitIncl i (Ψ.app i x)),
    S₁.directLimitMapFun_unique S₂ Ψ⟩

/-- If every component `Ψ.app i` is a Bishop embedding, then `S₁.directLimitMapFun S₂ Ψ` is a
Bishop embedding. -/
theorem isEmbedding_directLimitMapFun (hΨ : ∀ i : I.set, (Ψ.app i).IsEmbedding) :
    (S₁.directLimitMapFun S₂ Ψ).IsEmbedding := by
  intro z₁ z₂ hz
  obtain ⟨k, h₁, h₂, hk⟩ := S₂.directLimitPoint_equiv_iff.mp hz
  refine S₁.directLimitPoint_equiv_iff.mpr ⟨k, h₁, h₂, hΨ k ?_⟩
  exact Setoid.trans (Setoid.symm (Ψ.naturality h₁ z₁.val.2))
    (Setoid.trans hk (Ψ.naturality h₂ z₂.val.2))

section ContinuousMap
variable (hΨ : S₁.IsContinuousMap S₂ Ψ)

@[simp] lemma directLimitSectionFun_pullbackContraSection (H : contraProd S₂.topologyFamily) :
    S₁.directLimitSectionFun (S₁.pullbackContraSection S₂ Ψ hΨ H) =
      (S₂.directLimitSectionFun H).comp (S₁.directLimitMapFun S₂ Ψ) := rfl

/-- If `Ψ : S₁.family ⇒ S₂.family` is a continuous direct spectrum-map, then `directLimitMapFun`
is a Bishop morphism `S₁.directLimitSpace → S₂.directLimitSpace`. -/
def directLimitMapHom : BishopHom S₁.directLimitSpace S₂.directLimitSpace :=
  BishopHom.ofVeeLifting S₁.directLimitSpace
    {g | ∃ H : contraProd S₂.topologyFamily, g = S₂.directLimitSectionFun H}
    (S₁.directLimitMapFun S₂ Ψ) (by
      rintro _ ⟨H, rfl⟩
      exact S₁.directLimitSectionFun_mem_directLimitTopology
        (S₁.pullbackContraSection S₂ Ψ hΨ H))
@[simp] lemma directLimitMapHom_toFun :
    (S₁.directLimitMapHom S₂ Ψ hΨ).toFun = S₁.directLimitMapFun S₂ Ψ := rfl
@[simp] lemma directLimitMapHom_quot_apply (p : directSum S₁.family) :
    S₁.directLimitMapHom S₂ Ψ hΨ (S₁.directLimitQuot p) =
      S₂.directLimitQuot ⟨p.1, Ψ.app p.1 p.2⟩ := rfl
@[simp] lemma directLimitMapHom_comp_inclHom (i : I.set) :
    (S₁.directLimitMapHom S₂ Ψ hΨ).comp (S₁.directLimitInclHom i) =
      (S₂.directLimitInclHom i).comp (hΨ.appHom i) := rfl
end ContinuousMap
end FixedMap

/-- Equivalent direct family-maps induce pointwise equivalent maps on direct limit sets. -/
theorem directLimitMapFun_congr {Ψ₁ Ψ₂ : DirectBishopFamilyMap S₁.family S₂.family}
    (h : Ψ₁ ≈ Ψ₂) : S₁.directLimitMapFun S₂ Ψ₁ ≈ S₁.directLimitMapFun S₂ Ψ₂ :=
  fun z ↦ (S₂.directLimitIncl z.val.1).map_rel (h z.val.1 z.val.2)

/-- Equivalent continuous direct spectrum-maps induce equivalent morphisms on direct limits. -/
theorem directLimitMapHom_congr {Ψ₁ Ψ₂ : DirectBishopFamilyMap S₁.family S₂.family}
    (hΨ₁ : S₁.IsContinuousMap S₂ Ψ₁) (hΨ₂ : S₁.IsContinuousMap S₂ Ψ₂) (h : Ψ₁ ≈ Ψ₂) :
    S₁.directLimitMapHom S₂ Ψ₁ hΨ₁ ≈ S₁.directLimitMapHom S₂ Ψ₂ hΨ₂ :=
  S₁.directLimitMapFun_congr S₂ h
end MapAPI

@[simp] theorem directLimitMapFun_id (S : BishopDirectSpectrum.{v, u} I) :
    S.directLimitMapFun S (DirectBishopFamilyMap.id S.family) = BishopFun.id S.directLimitSet := by
  ext ⟨⟨_, _⟩⟩; rfl
@[simp] theorem directLimitMapFun_comp (S₁ : BishopDirectSpectrum.{v, u} I)
    (S₂ : BishopDirectSpectrum.{w, u} I) (S₃ : BishopDirectSpectrum.{t, u} I)
    (Ξ : DirectBishopFamilyMap S₂.family S₃.family)
    (Ψ : DirectBishopFamilyMap S₁.family S₂.family) :
    S₁.directLimitMapFun S₃ (Ξ.comp Ψ) =
      (S₂.directLimitMapFun S₃ Ξ).comp (S₁.directLimitMapFun S₂ Ψ) := by ext ⟨⟨_, _⟩⟩; rfl
@[simp] theorem directLimitMapHom_id (S : BishopDirectSpectrum.{v, u} I) :
    S.directLimitMapHom S (DirectBishopFamilyMap.id S.family) S.isContinuousMap_id =
      BishopHom.id S.directLimitSpace := by ext ⟨⟨_, _⟩⟩; rfl
@[simp] theorem directLimitMapHom_comp (S₁ : BishopDirectSpectrum.{v, u} I)
    (S₂ : BishopDirectSpectrum.{w, u} I) (S₃ : BishopDirectSpectrum.{t, u} I)
    (Ξ : DirectBishopFamilyMap S₂.family S₃.family) (hΞ : S₂.IsContinuousMap S₃ Ξ)
    (Ψ : DirectBishopFamilyMap S₁.family S₂.family) (hΨ : S₁.IsContinuousMap S₂ Ψ) :
    S₁.directLimitMapHom S₃ (Ξ.comp Ψ) (hΞ.comp hΨ) =
      (S₂.directLimitMapHom S₃ Ξ hΞ).comp (S₁.directLimitMapHom S₂ Ψ hΨ) := by ext ⟨⟨_, _⟩⟩; rfl
end InducedMaps
end BishopDirectSpectrum

namespace ContDirectSpectrumMap
variable {I : BishopDirectedSet.{u}}
  {S₁ : BishopDirectSpectrum.{v, u} I} {S₂ : BishopDirectSpectrum.{w, u} I}
  {S₃ : BishopDirectSpectrum.{t, u} I}

/-- Induced Bishop morphism between direct limit spaces from a bundled `ContDirectSpectrumMap`. -/
def directLimitHom (Φ : ContDirectSpectrumMap S₁ S₂) :
    BishopHom S₁.directLimitSpace S₂.directLimitSpace :=
  S₁.directLimitMapHom S₂ Φ.toFamilyMap Φ.continuous
@[simp] lemma directLimitHom_toFun (Φ : ContDirectSpectrumMap S₁ S₂) :
    Φ.directLimitHom.toFun = S₁.directLimitMapFun S₂ Φ.toFamilyMap := rfl
@[simp] lemma directLimitHom_quot_apply (Φ : ContDirectSpectrumMap S₁ S₂)
    (p : directSum S₁.family) :
    Φ.directLimitHom (S₁.directLimitQuot p) =
      S₂.directLimitQuot ⟨p.1, Φ.toFamilyMap.app p.1 p.2⟩ := rfl
@[simp] lemma directLimitHom_comp_inclHom (Φ : ContDirectSpectrumMap S₁ S₂) (i : I.set) :
    Φ.directLimitHom.comp (S₁.directLimitInclHom i) =
      (S₂.directLimitInclHom i).comp (Φ.appHom i) := rfl

/-- Equivalent continuous direct spectrum-maps induce equivalent morphisms on direct limits. -/
theorem directLimitHom_congr {Φ₁ Φ₂ : ContDirectSpectrumMap S₁ S₂} (h : Φ₁ ≈ Φ₂) :
    Φ₁.directLimitHom ≈ Φ₂.directLimitHom :=
  S₁.directLimitMapHom_congr S₂ Φ₁.continuous Φ₂.continuous h

@[simp] theorem directLimitHom_id (S : BishopDirectSpectrum.{v, u} I) :
    (ContDirectSpectrumMap.id S).directLimitHom = BishopHom.id S.directLimitSpace :=
  S.directLimitMapHom_id
@[simp] theorem directLimitHom_comp (Ξ : ContDirectSpectrumMap S₂ S₃)
    (Φ : ContDirectSpectrumMap S₁ S₂) :
    (Ξ.comp Φ).directLimitHom = Ξ.directLimitHom.comp Φ.directLimitHom :=
  S₁.directLimitMapHom_comp S₂ S₃ Ξ.toFamilyMap Ξ.continuous Φ.toFamilyMap Φ.continuous
end ContDirectSpectrumMap

namespace BishopDirectSpectrum
/-- Equivalent direct spectra have Bishop-isomorphic direct limit spaces. -/
theorem directLimitSpace_iso_of_equiv {I : BishopDirectedSet.{u}}
    {S₁ : BishopDirectSpectrum.{v, u} I} {S₂ : BishopDirectSpectrum.{w, u} I}
    (h : S₁.Equiv S₂) : S₁.directLimitSpace.Iso S₂.directLimitSpace := by
  obtain ⟨Φ, Ξ, hΦΞ, hΞΦ⟩ := h
  refine ⟨⟨Φ.directLimitHom, Ξ.directLimitHom, ?_, ?_⟩⟩
  · intro z
    have hcomp := ContDirectSpectrumMap.directLimitHom_congr hΞΦ z
    rw [ContDirectSpectrumMap.directLimitHom_comp, ContDirectSpectrumMap.directLimitHom_id] at hcomp
    exact hcomp
  · intro w'
    have hcomp := ContDirectSpectrumMap.directLimitHom_congr hΦΞ w'
    rw [ContDirectSpectrumMap.directLimitHom_comp, ContDirectSpectrumMap.directLimitHom_id] at hcomp
    exact hcomp
end BishopDirectSpectrum

/-! ### Existence of Direct Limits over Nonempty Directed Sets and Empty-Index Counterexamples -/

/-- Every Bishop space `G` is Bishop-isomorphic to the direct limit of a direct spectrum over any
nonempty directed Bishop set `I`. -/
theorem exists_directLimit_iso_of_nonempty (I : BishopDirectedSet.{u}) [Nonempty I.set]
    (G : BishopSpace.{v}) :
    ∃ S : BishopDirectSpectrum.{v, u} I, S.directLimitSpace.Iso G :=
  ⟨BishopDirectSpectrum.constDirectSpectrum I G,
    BishopDirectSpectrum.constDirectSpectrum_directLimit_iso I G⟩
end DirectLimitTheory

/-! ### Empty Directed Set Counterexamples and Concrete Shift-Spectrum Witnesses -/

section CounterexamplesAndWitnesses
/-- The empty `BishopDirectedSet` on `BishopSet.ofType Empty`, satisfying all universally
quantified directed-set axioms vacuously. -/
def emptyDirectedSet : BishopDirectedSet.{0} where
  set := BishopSet.ofType Empty
  leRel := ⟨fun x _ ↦ Empty.elim x⟩
  le_ext x := Empty.elim x
  le_refl x := Empty.elim x
  le_trans x := Empty.elim x
  directed x := Empty.elim x

/-- Over `emptyDirectedSet`, no direct spectrum can have a direct limit Bishop-isomorphic to
`BishopSpace.real`, because every direct limit carrier over `emptyDirectedSet` is empty. -/
theorem not_exists_directLimit_iso_real_empty :
    ¬ ∃ S : BishopDirectSpectrum.{0, 0} emptyDirectedSet,
      S.directLimitSpace.Iso BishopSpace.real := by
  rintro ⟨S, ⟨e⟩⟩
  exact Empty.elim (e.invHom (0 : ℝ)).val.1

/-- Counterexample to the unguarded statement on constant direct spectra when the index set is
empty: `(constDirectSpectrum emptyDirectedSet BishopSpace.real).directLimitSpace` is not
Bishop-isomorphic to `BishopSpace.real`. -/
theorem not_constDirectSpectrum_directLimit_iso_empty :
    ¬ (BishopDirectSpectrum.constDirectSpectrum emptyDirectedSet
        BishopSpace.real).directLimitSpace.Iso BishopSpace.real :=
  fun h ↦ not_exists_directLimit_iso_real_empty ⟨_, h⟩

/-- The direct limit of the non-constant shift spectrum `natShiftDirectSpectrum` over `(ℕ, ≤)` is
Bishop-isomorphic to `BishopSpace.real`. -/
theorem natShiftDirectSpectrum_directLimit_iso_real :
    natShiftDirectSpectrum.directLimitSpace.Iso BishopSpace.real :=
  BishopSpace.iso_trans
    (BishopDirectSpectrum.directLimitSpace_iso_of_equiv natShiftDirectSpectrum_equiv_const)
    ⟨BishopDirectSpectrum.constDirectSpectrum_directLimitIsoOfIndex
      BishopDirectedSet.nat BishopSpace.real (0 : ℕ)⟩

/-- Concrete witness on `natShiftDirectSpectrum`: two inequivalent direct-limit elements arising
from distinct fibers `0` and `1` admit explicit representatives `(1 : ℝ)` and `(2 : ℝ)` in the
common fiber `1`. -/
theorem natShiftDirectSpectrum_representative_witness :
    let z₀ := natShiftDirectSpectrum.directLimitIncl (0 : ℕ) (0 : ℝ)
    let z₁ := natShiftDirectSpectrum.directLimitIncl (1 : ℕ) (2 : ℝ)
    ¬ (z₀ ≈ z₁) ∧
      natShiftDirectSpectrum.IsRepresentative (1 : ℕ) (1 : ℝ) z₀ ∧
      natShiftDirectSpectrum.IsRepresentative (1 : ℕ) (2 : ℝ) z₁ := by
  refine ⟨?_, ?_, Setoid.refl _⟩
  · intro h01
    have heval := BishopSet.real_equiv_iff.mp
      ((natShiftDirectSpectrum.directLimitSectionFun natShiftContraSection).map_rel h01)
    change (0 : ℝ) + -((0 : ℕ) : ℝ) = (2 : ℝ) + -((1 : ℕ) : ℝ) at heval
    norm_num at heval
  · refine natShiftDirectSpectrum.directLimitIncl_equiv_iff.mpr
      ⟨(1 : ℕ), Nat.le_refl 1, Nat.zero_le 1, BishopSet.real_equiv_iff.mpr ?_⟩
    change (1 : ℝ) + (((1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) =
      (0 : ℝ) + (((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ))
    norm_num

/-- Standing-hypothesis non-vacuity witness for the constant direct spectrum over `(ℕ, ≤)`
with fiber `BishopSpace.real`. -/
theorem constDirectSpectrum_nat_real_directLimit_iso :
    (BishopDirectSpectrum.constDirectSpectrum BishopDirectedSet.nat
      BishopSpace.real).directLimitSpace.Iso BishopSpace.real :=
  ⟨BishopDirectSpectrum.constDirectSpectrum_directLimitIsoOfIndex
    BishopDirectedSet.nat BishopSpace.real (0 : ℕ)⟩

/-- Standing-hypothesis non-vacuity witness showing that `BishopSpace.real` is
Bishop-isomorphic to the direct limit of a direct spectrum over `(ℕ, ≤)`. -/
theorem exists_directLimit_iso_nat_real :
    ∃ S : BishopDirectSpectrum.{0, 0} BishopDirectedSet.nat,
      S.directLimitSpace.Iso BishopSpace.real :=
  ⟨BishopDirectSpectrum.constDirectSpectrum BishopDirectedSet.nat BishopSpace.real,
    constDirectSpectrum_nat_real_directLimit_iso⟩
end CounterexamplesAndWitnesses

/-! ### Additional Canonical Conversions and Direct-Limit Properties -/

section DirectLimitAddenda
universe u v w

/-- Forget the ambient embeddings into `X` to view an `I`-family of Bishop subsets
`Λ : BishopSubsetFamily I X` as an `I`-family of Bishop sets `BishopFamily I`. -/
def BishopSubsetFamily.toBishopFamily {I : BishopSet.{u}} {X : BishopSet.{w}}
    (Λ : BishopSubsetFamily.{v, u, w} I X) : BishopFamily.{v, u} I where
  obj := Λ.obj
  transport _ _ h := Λ.transport h
  transport_id i h a := by rw [Λ.transport_self h]; rfl
  transport_comp hij hjk hik a := Λ.transport_comp hij hjk a

@[simp] lemma BishopSubsetFamily.toBishopFamily_obj {I : BishopSet.{u}} {X : BishopSet.{w}}
    (Λ : BishopSubsetFamily.{v, u, w} I X) (i : I) :
    Λ.toBishopFamily.obj i = Λ.obj i := rfl

@[simp] lemma BishopSubsetFamily.toBishopFamily_transport {I : BishopSet.{u}} {X : BishopSet.{w}}
    (Λ : BishopSubsetFamily.{v, u, w} I X) {i j : I} (h : i ≈ j) :
    Λ.toBishopFamily.transport i j h = Λ.transport h := rfl

namespace BishopDirectSpectrum

/-- Uniqueness at the level of underlying Bishop functions of the universal cocone map out of
`S.directLimitSet`: any Bishop function commuting with all fiber insertions `directLimitIncl i`
is pointwise Bishop-equivalent to `(S.directLimitDesc ε hε).toFun`. -/
theorem directLimitDesc_fun_unique {I : BishopDirectedSet.{u}} (S : BishopDirectSpectrum.{v, u} I)
    {G : BishopSpace.{w}} (ε : ∀ i : I.set, BishopHom (S.space i) G)
    (hε : ∀ ⦃i j : I.set⦄ (hij : I.le i j), (ε j).comp (S.transportHom hij) ≈ ε i)
    (h' : BishopFun S.directLimitSet G.set)
    (hh' : ∀ i : I.set, h'.comp (S.directLimitIncl i) ≈ (ε i).toFun) :
    h' ≈ (S.directLimitDesc ε hε).toFun :=
  fun z ↦ hh' z.val.1 z.val.2

/-- If `Ψ` is a continuous direct spectrum-map whose components `Ψ.app i` are all Bishop
embeddings, then the underlying Bishop function of `S₁.directLimitMapHom S₂ Ψ hΨ` is a Bishop
embedding. -/
theorem isEmbedding_directLimitMapHom {I : BishopDirectedSet.{u}}
    (S₁ : BishopDirectSpectrum.{v, u} I) (S₂ : BishopDirectSpectrum.{w, u} I)
    (Ψ : DirectBishopFamilyMap S₁.family S₂.family) (hΨ : S₁.IsContinuousMap S₂ Ψ)
    (hEmb : ∀ i : I.set, (Ψ.app i).IsEmbedding) :
    (S₁.directLimitMapHom S₂ Ψ hΨ).toFun.IsEmbedding :=
  isEmbedding_directLimitMapFun S₁ S₂ Ψ hEmb

end BishopDirectSpectrum

end DirectLimitAddenda

end Papers.arxiv_1907_03273
