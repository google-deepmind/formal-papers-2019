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
public import PaperLib.Topology.TopologicalSpace.BishopSpace.Constructions
public import Papers.arxiv_1907_03273.Spectra

/-!
# Inverse Limits of Contravariant Direct Spectra of Bishop Spaces

Formalization of products of directed sets and cofinal subsets (Proposition 9.13(i)) and Section 10
of Iosif Petrakis, "Direct spectra of Bishop spaces and their limits" (`arXiv:1907.03273v4`, LMCS
17(2:4), 2021), together with subbase lifting for the inverse limit topology (`submission.tex`,
lines 4562–4566), under standard Lean axioms.

## Main declarations

- `BishopDirectedSet.prod`, `BishopCofinalSubset.prod`: componentwise products of directed Bishop
  sets and of cofinal subsets with moduli of cofinality.
- `BishopContraSpectrum.inverseLimitSet`, `BishopContraSpectrum.inverseLimitProj`,
  `BishopContraSpectrum.inverseLimitTopology`,
  `BishopContraSpectrum.inverseLimitTopology_bishopClosure`,
  `BishopContraSpectrum.inverseLimitSpace`: inverse limit Bishop space and subbase lifting.
- `BishopContraSpectrum.inverseLimitProjHom`,
  `BishopContraSpectrum.transportHom_comp_inverseLimitProjHom`,
  `BishopContraSpectrum.inverseLimitLift`, `BishopContraSpectrum.inverseLimitLift_unique`,
  `BishopContraSpectrum.inverseLimitSpace_universal`,
  `BishopContraSpectrum.inverseLimitSpace_iso_of_universal`: universal property and uniqueness.
- `BishopContraSpectrum.inverseLimitMapFun`, `BishopContraSpectrum.inverseLimitMapHom`,
  `BishopContraSpectrum.isEmbedding_inverseLimitMapFun`, `ContContraSpectrumMap.inverseLimitHom`,
  `BishopContraSpectrum.inverseLimitSpace_iso_of_equiv`: induced maps and functoriality.
- `BishopContraSpectrum.cofinalInverseExtendHom`, `BishopContraSpectrum.cofinalInverseRestrictHom`,
  `BishopContraSpectrum.cofinalInverseLimitIso`, `BishopContraSpectrum.cofinal_inverseLimit_iso`:
  Bishop isomorphism between the cofinally restricted inverse limit and the full inverse limit.
- `ContraBishopFamily.prod`, `BishopContraSpectrum.prod`,
  `BishopContraSpectrum.prodInverseLimitHom`,
  `BishopContraSpectrum.isEmbedding_prodInverseLimitHom`,
  `BishopContraSpectrum.exists_prodInverseLimitHom`, `natShiftContraSpectrum`: product
  contravariant spectra and concrete shift witness on `ℝ`.

## Source correspondence

`arXiv:1907.03273v4` (`submission.tex`): Proposition 9.13(i), Definition 10.1, lines 4562–4566,
Proposition 10.2 and line 4056, Theorem 10.3, Proposition 10.4, Theorem 10.5, and Proposition 10.6.
-/
@[expose] public section
namespace Papers.arxiv_1907_03273

open PaperLib.Topology

/-! ### Products of Directed Sets and Cofinal Subsets -/

section DirectedProducts
universe u v u' v'

namespace BishopDirectedSet
/-- The componentwise product `(I × J, ≼)` of two directed Bishop sets `I` and `J`. -/
def prod (I : BishopDirectedSet.{u}) (J : BishopDirectedSet.{v}) :
    BishopDirectedSet.{max u v} where
  set := I.set.prod J.set
  leRel := ⟨fun p q ↦ I.le p.1 q.1 ∧ J.le p.2 q.2⟩
  le_ext _ _ _ _ hp hq hpq := ⟨I.le_ext hp.1 hq.1 hpq.1, J.le_ext hp.2 hq.2 hpq.2⟩
  le_refl p := ⟨I.le_refl p.1, J.le_refl p.2⟩
  le_trans _ _ _ hpq hqr := ⟨I.le_trans hpq.1 hqr.1, J.le_trans hpq.2 hqr.2⟩
  directed p q :=
    let ⟨k, hk₁, hk₂⟩ := I.directed p.1 q.1
    let ⟨l, hl₁, hl₂⟩ := J.directed p.2 q.2
    ⟨(k, l), ⟨hk₁, hl₁⟩, ⟨hk₂, hl₂⟩⟩
@[simp] lemma prod_set (I : BishopDirectedSet.{u}) (J : BishopDirectedSet.{v}) :
    (I.prod J).set = I.set.prod J.set := rfl
@[simp] lemma prod_le_iff (I : BishopDirectedSet.{u}) (J : BishopDirectedSet.{v})
    {p q : I.set.prod J.set} : (I.prod J).le p q ↔ I.le p.1 q.1 ∧ J.le p.2 q.2 := Iff.rfl
end BishopDirectedSet

namespace BishopCofinalSubset
variable {I : BishopDirectedSet.{u}} {J : BishopDirectedSet.{v}}
  (K : BishopCofinalSubset.{u', u} I) (L : BishopCofinalSubset.{v', v} J)

/-- The product `(K × L, i_K × i_L, cof_K × cof_L)` of cofinal subsets `K ⊆^cof I` and
`L ⊆^cof J` as a cofinal subset of `I.prod J`. -/
def prod : BishopCofinalSubset.{max u' v', max u v} (I.prod J) where
  sub := ⟨K.sub.carrier.prod L.sub.carrier, K.sub.emb.prodMap L.sub.emb,
    K.sub.isEmbedding_emb.prodMap L.sub.isEmbedding_emb⟩
  cof := K.cof.prodMap L.cof
  cof₁ p := ⟨K.cof₁ p.1, L.cof₁ p.2⟩
  cof₂ _ _ hp := ⟨K.cof₂ hp.1, L.cof₂ hp.2⟩
  cof₃ p := ⟨K.cof₃ p.1, L.cof₃ p.2⟩
@[simp] lemma prod_sub_carrier : (K.prod L).sub.carrier = K.sub.carrier.prod L.sub.carrier := rfl
@[simp] lemma prod_sub_emb : (K.prod L).sub.emb = K.sub.emb.prodMap L.sub.emb := rfl
@[simp] lemma prod_cof : (K.prod L).cof = K.cof.prodMap L.cof := rfl
end BishopCofinalSubset
end DirectedProducts

/-! ### Inverse Limit Bishop Space and Subbase Lifting -/

section InverseLimitSpace
universe u v w

namespace BishopContraSpectrum
variable {I : BishopDirectedSet.{u}} (S : BishopContraSpectrum.{v, u} I)

/-- The underlying Bishop set `∏^≽_{i ∈ I} λ_0(i)` of the inverse limit of a contravariant direct
spectrum `S`. -/
def inverseLimitSet : BishopSet.{max u v} := contraProd S.family
lemma inverseLimitSet_def : S.inverseLimitSet = contraProd S.family := rfl
@[simp] lemma inverseLimitSet_equiv_iff {Θ Φ : S.inverseLimitSet} :
    Θ ≈ Φ ↔ ∀ i : I.set, Θ.1 i ≈ Φ.1 i := Iff.rfl

/-- Canonical `i`-th coordinate projection `π_i : S.inverseLimitSet → S.family.obj i`. -/
def inverseLimitProj (i : I.set) : BishopFun S.inverseLimitSet (S.family.obj i) :=
  contraProj S.family i
lemma inverseLimitProj_def (i : I.set) : S.inverseLimitProj i = contraProj S.family i := rfl
@[simp] lemma inverseLimitProj_apply (i : I.set) (Φ : S.inverseLimitSet) :
    S.inverseLimitProj i Φ = Φ.1 i := rfl

/-- The *inverse limit Bishop topology* `⋁_{i ∈ I, f ∈ F_i} (f ∘ π_i)` on `S.inverseLimitSet`. -/
def inverseLimitTopology : BishopTopology S.inverseLimitSet :=
  BishopTopology.bishopClosure
    {g | ∃ (i : I.set), ∃ f ∈ S.topology i, g = f.comp (S.inverseLimitProj i)}
lemma inverseLimitTopology_def :
    S.inverseLimitTopology = BishopTopology.bishopClosure
      {g | ∃ (i : I.set), ∃ f ∈ S.topology i, g = f.comp (S.inverseLimitProj i)} := rfl
/-- Every pullback `f.comp (S.inverseLimitProj i)` for `f ∈ S.topology i` belongs to
`S.inverseLimitTopology`. -/
theorem comp_proj_mem_inverseLimitTopology (i : I.set)
    {f : BishopFun (S.family.obj i) BishopSet.real} (hf : f ∈ S.topology i) :
    f.comp (S.inverseLimitProj i) ∈ S.inverseLimitTopology :=
  BishopTopology.mem_bishopClosure_of_mem ⟨i, f, hf, rfl⟩
/-- `S.inverseLimitTopology` is the coarsest Bishop topology on `S.inverseLimitSet` containing
all pullbacks `f.comp (S.inverseLimitProj i)` for `i : I.set` and `f ∈ S.topology i`. -/
theorem inverseLimitTopology_le_iff {H : BishopTopology S.inverseLimitSet} :
    S.inverseLimitTopology ≤ H ↔
      ∀ (i : I.set), ∀ f ∈ S.topology i, f.comp (S.inverseLimitProj i) ∈ H := by
  rw [inverseLimitTopology_def, BishopTopology.bishopClosure_le_iff]
  exact ⟨fun h i f hf ↦ h ⟨i, f, hf, rfl⟩, by rintro h _ ⟨i, f, hf, rfl⟩; exact h i f hf⟩
/-- Pullback characterization for `S.inverseLimitTopology` via `∨`-lifting of Bishop morphisms. -/
theorem pullback_inverseLimitTopology_iff (G : BishopSpace.{w})
    (h : BishopFun G.set S.inverseLimitSet) :
    (∀ g ∈ S.inverseLimitTopology, g.comp h ∈ G.topology) ↔
      ∀ (i : I.set), ∀ f ∈ S.topology i, (f.comp (S.inverseLimitProj i)).comp h ∈ G.topology := by
  rw [inverseLimitTopology_def, bishopHom_vee_lifting]
  exact ⟨fun hg i f hf ↦ hg _ ⟨i, f, hf, rfl⟩, by rintro hg _ ⟨i, f, hf, rfl⟩; exact hg i f hf⟩

/-- Subbase lifting for `S.inverseLimitTopology`: when each fiber topology `S.topology i` is
generated by a subbase `F₀ i`, the inverse limit topology is generated directly by the pullbacks
`f₀.comp (S.inverseLimitProj i)` for `f₀ ∈ F₀ i`. -/
theorem inverseLimitTopology_bishopClosure
    (F₀ : ∀ i : I.set, Set (BishopFun (S.family.obj i) BishopSet.real))
    (hF₀ : ∀ i : I.set, S.topology i = BishopTopology.bishopClosure (F₀ i)) :
    S.inverseLimitTopology = BishopTopology.bishopClosure
      {g | ∃ (i : I.set), ∃ f₀ ∈ F₀ i, g = f₀.comp (S.inverseLimitProj i)} := by
  rw [inverseLimitTopology_def]; simp_rw [hF₀]
  exact BishopTopology.bishopClosure_iUnion_pullback_eq S.inverseLimitProj F₀

/-- The *inverse limit Bishop space* `(S.inverseLimitSet, S.inverseLimitTopology)` of a
contravariant direct spectrum `S`. -/
@[reducible] def inverseLimitSpace : BishopSpace.{max u v} :=
  ⟨S.inverseLimitSet, S.inverseLimitTopology⟩
@[simp] lemma inverseLimitSpace_set : S.inverseLimitSpace.set = S.inverseLimitSet := rfl
@[simp] lemma inverseLimitSpace_topology :
    S.inverseLimitSpace.topology = S.inverseLimitTopology := rfl

/-! ### Universal Property of the Inverse Limit -/

/-- The `i`-th canonical projection `π_i` as a Bishop morphism from `S.inverseLimitSpace` to
`S.space i`. -/
def inverseLimitProjHom (i : I.set) : BishopHom S.inverseLimitSpace (S.space i) :=
  ⟨S.inverseLimitProj i, fun _ hf ↦ S.comp_proj_mem_inverseLimitTopology i hf⟩
@[simp] lemma inverseLimitProjHom_toFun (i : I.set) :
    (S.inverseLimitProjHom i).toFun = S.inverseLimitProj i := rfl
@[simp] lemma inverseLimitProjHom_apply (i : I.set) (Φ : S.inverseLimitSet) :
    S.inverseLimitProjHom i Φ = Φ.1 i := rfl
/-- Compatibility of the canonical projections with contravariant transport:
`λ_{ji}^≽ ∘ π_j ≈ π_i` whenever `I.le i j`. -/
theorem transportHom_comp_inverseLimitProjHom {i j : I.set} (h : I.le i j) :
    (S.transportHom h).comp (S.inverseLimitProjHom j) ≈ S.inverseLimitProjHom i :=
  fun Φ ↦ Setoid.symm (Φ.2 h)

section UniversalCone
variable {G : BishopSpace.{w}} (ϖ : ∀ i : I.set, BishopHom G (S.space i))
  (hϖ : ∀ ⦃i j : I.set⦄ (hij : I.le i j), (S.transportHom hij).comp (ϖ j) ≈ ϖ i)

/-- Underlying Bishop function of the universal lift `Y → S.inverseLimitSet` induced by a
compatible cone of Bishop morphisms `ϖ : ∀ i : I.set, BishopHom G (S.space i)`. -/
def inverseLimitLiftFun : BishopFun G.set S.inverseLimitSet where
  toFun y := ⟨fun i ↦ ϖ i y, fun _ _ hij ↦ Setoid.symm (hϖ hij y)⟩
  map_rel' _ _ hy i := (ϖ i).map_rel hy
@[simp] lemma inverseLimitLiftFun_apply_val (y : G.set) (i : I.set) :
    (S.inverseLimitLiftFun ϖ hϖ y).1 i = ϖ i y := rfl

/-- Universal lift `G → S.inverseLimitSpace` induced by a compatible cone of Bishop morphisms
`ϖ : ∀ i : I.set, BishopHom G (S.space i)` satisfying `λ_{ji}^≽ ∘ ϖ_j ≈ ϖ_i` for `I.le i j`. -/
def inverseLimitLift : BishopHom G S.inverseLimitSpace :=
  ⟨S.inverseLimitLiftFun ϖ hϖ, (S.pullback_inverseLimitTopology_iff G _).mpr fun i _ hf ↦
    (ϖ i).pullback_mem hf⟩
@[simp] lemma inverseLimitLift_toFun :
    (S.inverseLimitLift ϖ hϖ).toFun = S.inverseLimitLiftFun ϖ hϖ := rfl
@[simp] lemma inverseLimitLift_apply_val (y : G.set) (i : I.set) :
    (S.inverseLimitLift ϖ hϖ y).1 i = ϖ i y := rfl
/-- Composing `S.inverseLimitProjHom i` with `S.inverseLimitLift ϖ hϖ` recovers `ϖ i`. -/
@[simp] theorem inverseLimitProjHom_comp_inverseLimitLift (i : I.set) :
    (S.inverseLimitProjHom i).comp (S.inverseLimitLift ϖ hϖ) = ϖ i := BishopHom.ext fun _ ↦ rfl
/-- Uniqueness of the universal lift into `S.inverseLimitSpace` up to Bishop equivalence. -/
theorem inverseLimitLift_unique {h' : BishopHom G S.inverseLimitSpace}
    (hh' : ∀ i : I.set, (S.inverseLimitProjHom i).comp h' ≈ ϖ i) :
    h' ≈ S.inverseLimitLift ϖ hϖ := fun y i ↦ hh' i y
end UniversalCone

/-- Universal property of `S.inverseLimitSpace`: every compatible cone of Bishop morphisms
`ϖ : ∀ i : I.set, BishopHom G (S.space i)` factors uniquely (up to Bishop equivalence) through
`S.inverseLimitProjHom`. -/
theorem inverseLimitSpace_universal {G : BishopSpace.{w}}
    (ϖ : ∀ i : I.set, BishopHom G (S.space i))
    (hϖ : ∀ ⦃i j : I.set⦄ (hij : I.le i j), (S.transportHom hij).comp (ϖ j) ≈ ϖ i) :
    ∃ h : BishopHom G S.inverseLimitSpace,
      (∀ i : I.set, (S.inverseLimitProjHom i).comp h ≈ ϖ i) ∧
        ∀ h' : BishopHom G S.inverseLimitSpace,
          (∀ i : I.set, (S.inverseLimitProjHom i).comp h' ≈ ϖ i) → h' ≈ h :=
  ⟨S.inverseLimitLift ϖ hϖ, fun i ↦ by rw [S.inverseLimitProjHom_comp_inverseLimitLift],
    fun _ hh' ↦ S.inverseLimitLift_unique ϖ hϖ hh'⟩

/-- Uniqueness of the inverse limit up to Bishop isomorphism: any Bishop space `L` equipped with
a compatible cone `π` satisfying the universal property of an inverse limit of `S` is
Bishop-isomorphic to `S.inverseLimitSpace`. -/
theorem inverseLimitSpace_iso_of_universal (L : BishopSpace.{w})
    (π : ∀ i : I.set, BishopHom L (S.space i))
    (hπ : ∀ ⦃i j : I.set⦄ (hij : I.le i j), (S.transportHom hij).comp (π j) ≈ π i)
    (hUnivMax : ∀ (G : BishopSpace.{max u v}) (ϖ : ∀ i : I.set, BishopHom G (S.space i)),
      (∀ ⦃i j : I.set⦄ (hij : I.le i j), (S.transportHom hij).comp (ϖ j) ≈ ϖ i) →
      ∃ h : BishopHom G L, (∀ i : I.set, (π i).comp h ≈ ϖ i) ∧
        ∀ h' : BishopHom G L, (∀ i : I.set, (π i).comp h' ≈ ϖ i) → h' ≈ h)
    (hUnivW : ∀ (G : BishopSpace.{w}) (ϖ : ∀ i : I.set, BishopHom G (S.space i)),
      (∀ ⦃i j : I.set⦄ (hij : I.le i j), (S.transportHom hij).comp (ϖ j) ≈ ϖ i) →
      ∃ h : BishopHom G L, (∀ i : I.set, (π i).comp h ≈ ϖ i) ∧
        ∀ h' : BishopHom G L, (∀ i : I.set, (π i).comp h' ≈ ϖ i) → h' ≈ h) :
    L.Iso S.inverseLimitSpace := by
  let f : BishopHom L S.inverseLimitSpace := S.inverseLimitLift π hπ
  obtain ⟨g, hg, _⟩ := hUnivMax S.inverseLimitSpace S.inverseLimitProjHom
    fun _ _ h ↦ S.transportHom_comp_inverseLimitProjHom h
  obtain ⟨_, _, huniq⟩ := hUnivW L π hπ
  have hgf_cone : ∀ i : I.set, (π i).comp (g.comp f) ≈ π i := fun i x ↦ hg i (f x)
  have hid_cone : ∀ i : I.set, (π i).comp (BishopHom.id L) ≈ π i := fun i x ↦ Setoid.refl (π i x)
  have hleft : g.comp f ≈ BishopHom.id L :=
    Setoid.trans (huniq (g.comp f) hgf_cone) (Setoid.symm (huniq (BishopHom.id L) hid_cone))
  exact ⟨⟨f, g, fun x ↦ hleft x, fun Φ i ↦ hg i Φ⟩⟩
end BishopContraSpectrum
end InverseLimitSpace

/-! ### Induced Maps Between Inverse Limits and Functoriality -/

section InverseLimitMaps
universe u v w t

namespace BishopContraSpectrum
variable {I : BishopDirectedSet.{u}}

section MapProps
variable (S₁ : BishopContraSpectrum.{v, u} I) (S₂ : BishopContraSpectrum.{w, u} I)
  (Ψ : ContraBishopFamilyMap S₁.family S₂.family)

/-- The induced Bishop function `Ψ_← : S₁.inverseLimitSet → S₂.inverseLimitSet` associated to a
contravariant direct family-map `Ψ : S₁.family ⇒ S₂.family`. -/
def inverseLimitMapFun : BishopFun S₁.inverseLimitSet S₂.inverseLimitSet := contraPiMap Ψ
lemma inverseLimitMapFun_def : S₁.inverseLimitMapFun S₂ Ψ = contraPiMap Ψ := rfl
@[simp] lemma inverseLimitMapFun_apply_val (Θ : S₁.inverseLimitSet) (i : I.set) :
    (S₁.inverseLimitMapFun S₂ Ψ Θ).1 i = Ψ.app i (Θ.1 i) := rfl
/-- Commutativity of `inverseLimitMapFun` with the coordinate projections:
`π_i^{S₂} ∘ Ψ_← = Ψ_i ∘ π_i^{S₁}`. -/
@[simp] theorem inverseLimitProj_comp_inverseLimitMapFun (i : I.set) :
    (S₂.inverseLimitProj i).comp (S₁.inverseLimitMapFun S₂ Ψ) =
      (Ψ.app i).comp (S₁.inverseLimitProj i) := rfl
/-- Uniqueness of `inverseLimitMapFun`: any Bishop function commuting with all projections up to
Bishop equivalence is equivalent to `S₁.inverseLimitMapFun S₂ Ψ`. -/
theorem inverseLimitMapFun_unique {f : BishopFun S₁.inverseLimitSet S₂.inverseLimitSet}
    (hf : ∀ i : I.set, (S₂.inverseLimitProj i).comp f ≈ (Ψ.app i).comp (S₁.inverseLimitProj i)) :
    f ≈ S₁.inverseLimitMapFun S₂ Ψ := fun Θ i ↦ hf i Θ
/-- Existence and uniqueness of the induced function `Ψ_←` between inverse limit sets commuting
with all coordinate projections. -/
theorem inverseLimitMapFun_exists_unique :
    ∃ f : BishopFun S₁.inverseLimitSet S₂.inverseLimitSet,
      (∀ i : I.set, (S₂.inverseLimitProj i).comp f ≈ (Ψ.app i).comp (S₁.inverseLimitProj i)) ∧
        ∀ f' : BishopFun S₁.inverseLimitSet S₂.inverseLimitSet,
          (∀ i : I.set,
            (S₂.inverseLimitProj i).comp f' ≈ (Ψ.app i).comp (S₁.inverseLimitProj i)) →
          f' ≈ f :=
  ⟨S₁.inverseLimitMapFun S₂ Ψ, fun i ↦ by rw [S₁.inverseLimitProj_comp_inverseLimitMapFun],
    fun _ hf' ↦ S₁.inverseLimitMapFun_unique S₂ Ψ hf'⟩
/-- Pointwise equivalent contravariant family-maps induce equivalent functions on inverse limit
sets. -/
theorem inverseLimitMapFun_congr {Ψ₁ Ψ₂ : ContraBishopFamilyMap S₁.family S₂.family}
    (h : Ψ₁ ≈ Ψ₂) : S₁.inverseLimitMapFun S₂ Ψ₁ ≈ S₁.inverseLimitMapFun S₂ Ψ₂ :=
  fun Θ i ↦ h i (Θ.1 i)

/-- Continuity of `Ψ_←`: a continuous contravariant spectrum-map `Ψ : S₁ ⇒ S₂` induces a Bishop
morphism `S₁.inverseLimitSpace → S₂.inverseLimitSpace`. -/
def inverseLimitMapHom (hΨ : S₁.IsContinuousMap S₂ Ψ) :
    BishopHom S₁.inverseLimitSpace S₂.inverseLimitSpace :=
  ⟨S₁.inverseLimitMapFun S₂ Ψ, (S₂.pullback_inverseLimitTopology_iff S₁.inverseLimitSpace _).mpr
    fun i g hg ↦ S₁.comp_proj_mem_inverseLimitTopology i (hΨ i g hg)⟩
@[simp] lemma inverseLimitMapHom_toFun (hΨ : S₁.IsContinuousMap S₂ Ψ) :
    (S₁.inverseLimitMapHom S₂ Ψ hΨ).toFun = S₁.inverseLimitMapFun S₂ Ψ := rfl
@[simp] lemma inverseLimitMapHom_apply (hΨ : S₁.IsContinuousMap S₂ Ψ) (Θ : S₁.inverseLimitSet) :
    S₁.inverseLimitMapHom S₂ Ψ hΨ Θ = S₁.inverseLimitMapFun S₂ Ψ Θ := rfl
/-- Commutativity of `inverseLimitMapHom` with `inverseLimitProjHom`. -/
@[simp] theorem inverseLimitProjHom_comp_inverseLimitMapHom (hΨ : S₁.IsContinuousMap S₂ Ψ)
    (i : I.set) : (S₂.inverseLimitProjHom i).comp (S₁.inverseLimitMapHom S₂ Ψ hΨ) =
      (hΨ.appHom i).comp (S₁.inverseLimitProjHom i) := BishopHom.ext fun _ ↦ rfl
/-- Equivalent continuous contravariant spectrum-maps induce equivalent Bishop morphisms between
inverse limit spaces. -/
theorem inverseLimitMapHom_congr {Ψ₁ Ψ₂ : ContraBishopFamilyMap S₁.family S₂.family}
    (hΨ₁ : S₁.IsContinuousMap S₂ Ψ₁) (hΨ₂ : S₁.IsContinuousMap S₂ Ψ₂) (h : Ψ₁ ≈ Ψ₂) :
    S₁.inverseLimitMapHom S₂ Ψ₁ hΨ₁ ≈ S₁.inverseLimitMapHom S₂ Ψ₂ hΨ₂ :=
  S₁.inverseLimitMapFun_congr S₂ h
/-- If every component `Ψ.app i` is an embedding, then `S₁.inverseLimitMapFun S₂ Ψ` is an
embedding. -/
theorem isEmbedding_inverseLimitMapFun (hΨ : ∀ i : I.set, (Ψ.app i).IsEmbedding) :
    (S₁.inverseLimitMapFun S₂ Ψ).IsEmbedding := isEmbedding_contraPiMap Ψ hΨ
/-- If every component `Ψ.app i` is an embedding, then `S₁.inverseLimitMapHom S₂ Ψ hΨ` is an
embedding. -/
theorem isEmbedding_inverseLimitMapHom (hΨ : S₁.IsContinuousMap S₂ Ψ)
    (hEmb : ∀ i : I.set, (Ψ.app i).IsEmbedding) :
    (S₁.inverseLimitMapHom S₂ Ψ hΨ).toFun.IsEmbedding :=
  S₁.isEmbedding_inverseLimitMapFun S₂ Ψ hEmb
end MapProps

/-- `inverseLimitMapFun` sends the identity family-map to the identity Bishop function. -/
@[simp] theorem inverseLimitMapFun_id (S : BishopContraSpectrum.{v, u} I) :
    S.inverseLimitMapFun S (ContraBishopFamilyMap.id S.family) =
      BishopFun.id S.inverseLimitSet := by ext _; exact Subtype.ext rfl
/-- Functoriality (transitivity) of `inverseLimitMapFun`: `(Ξ ∘ Ψ)_← = Ξ_← ∘ Ψ_←`. -/
@[simp] theorem inverseLimitMapFun_comp (S₁ : BishopContraSpectrum.{v, u} I)
    (S₂ : BishopContraSpectrum.{w, u} I) (S₃ : BishopContraSpectrum.{t, u} I)
    (Ξ : ContraBishopFamilyMap S₂.family S₃.family)
    (Ψ : ContraBishopFamilyMap S₁.family S₂.family) :
    S₁.inverseLimitMapFun S₃ (Ξ.comp Ψ) =
      (S₂.inverseLimitMapFun S₃ Ξ).comp (S₁.inverseLimitMapFun S₂ Ψ) := by
  ext _; exact Subtype.ext rfl
/-- `inverseLimitMapHom` sends the identity continuous spectrum-map to `BishopHom.id`. -/
@[simp] theorem inverseLimitMapHom_id (S : BishopContraSpectrum.{v, u} I) :
    S.inverseLimitMapHom S (ContraBishopFamilyMap.id S.family) S.isContinuousMap_id =
      BishopHom.id S.inverseLimitSpace := by ext _; exact Subtype.ext rfl
/-- Functoriality of `inverseLimitMapHom` under composition of continuous contravariant
spectrum-maps. -/
@[simp] theorem inverseLimitMapHom_comp (S₁ : BishopContraSpectrum.{v, u} I)
    (S₂ : BishopContraSpectrum.{w, u} I) (S₃ : BishopContraSpectrum.{t, u} I)
    (Ξ : ContraBishopFamilyMap S₂.family S₃.family) (hΞ : S₂.IsContinuousMap S₃ Ξ)
    (Ψ : ContraBishopFamilyMap S₁.family S₂.family) (hΨ : S₁.IsContinuousMap S₂ Ψ) :
    S₁.inverseLimitMapHom S₃ (Ξ.comp Ψ) (hΞ.comp hΨ) =
      (S₂.inverseLimitMapHom S₃ Ξ hΞ).comp (S₁.inverseLimitMapHom S₂ Ψ hΨ) := by
  ext _; exact Subtype.ext rfl
end BishopContraSpectrum

namespace ContContraSpectrumMap
variable {I : BishopDirectedSet.{u}}
  {S₁ : BishopContraSpectrum.{v, u} I} {S₂ : BishopContraSpectrum.{w, u} I}
  {S₃ : BishopContraSpectrum.{t, u} I}

/-- Induced Bishop morphism `Φ_← : S₁.inverseLimitSpace → S₂.inverseLimitSpace` of a bundled
continuous contravariant spectrum-map `Φ`. -/
def inverseLimitHom (Φ : ContContraSpectrumMap S₁ S₂) :
    BishopHom S₁.inverseLimitSpace S₂.inverseLimitSpace :=
  S₁.inverseLimitMapHom S₂ Φ.toFamilyMap Φ.continuous
@[simp] lemma inverseLimitHom_toFun (Φ : ContContraSpectrumMap S₁ S₂) :
    Φ.inverseLimitHom.toFun = S₁.inverseLimitMapFun S₂ Φ.toFamilyMap := rfl
@[simp] lemma inverseLimitHom_apply (Φ : ContContraSpectrumMap S₁ S₂) (Θ : S₁.inverseLimitSet) :
    Φ.inverseLimitHom Θ = S₁.inverseLimitMapFun S₂ Φ.toFamilyMap Θ := rfl
/-- Equivalent bundled continuous contravariant spectrum-maps induce equivalent morphisms on
inverse limits. -/
theorem inverseLimitHom_congr {Φ₁ Φ₂ : ContContraSpectrumMap S₁ S₂} (h : Φ₁ ≈ Φ₂) :
    Φ₁.inverseLimitHom ≈ Φ₂.inverseLimitHom :=
  S₁.inverseLimitMapHom_congr S₂ Φ₁.continuous Φ₂.continuous h
/-- `ContContraSpectrumMap.inverseLimitHom` preserves identity morphisms. -/
@[simp] theorem inverseLimitHom_id (S : BishopContraSpectrum.{v, u} I) :
    (ContContraSpectrumMap.id S).inverseLimitHom = BishopHom.id S.inverseLimitSpace :=
  S.inverseLimitMapHom_id
/-- `ContContraSpectrumMap.inverseLimitHom` preserves composition: `(Ξ.comp Ψ)_← = Ξ_← ∘ Ψ_←`. -/
@[simp] theorem inverseLimitHom_comp (Ξ : ContContraSpectrumMap S₂ S₃)
    (Ψ : ContContraSpectrumMap S₁ S₂) :
    (Ξ.comp Ψ).inverseLimitHom = Ξ.inverseLimitHom.comp Ψ.inverseLimitHom :=
  S₁.inverseLimitMapHom_comp S₂ S₃ Ξ.toFamilyMap Ξ.continuous Ψ.toFamilyMap Ψ.continuous
end ContContraSpectrumMap

namespace BishopContraSpectrum
/-- Equivalent contravariant direct spectra over `I` have Bishop-isomorphic inverse limit
spaces. -/
theorem inverseLimitSpace_iso_of_equiv {I : BishopDirectedSet.{u}}
    {S₁ : BishopContraSpectrum.{v, u} I} {S₂ : BishopContraSpectrum.{w, u} I}
    (h : S₁.Equiv S₂) : S₁.inverseLimitSpace.Iso S₂.inverseLimitSpace :=
  let ⟨Φ, Ξ, hΦΞ, hΞΦ⟩ := h
  ⟨⟨Φ.inverseLimitHom, Ξ.inverseLimitHom,
    fun Θ ↦ by
      rw [← BishopHom.comp_apply, ← ContContraSpectrumMap.inverseLimitHom_comp]
      exact S₁.inverseLimitMapHom_congr S₁ (Ξ.comp Φ).continuous S₁.isContinuousMap_id hΞΦ Θ,
    fun Ω ↦ by
      rw [← BishopHom.comp_apply, ← ContContraSpectrumMap.inverseLimitHom_comp]
      exact S₂.inverseLimitMapHom_congr S₂ (Φ.comp Ξ).continuous S₂.isContinuousMap_id hΦΞ Ω⟩⟩
end BishopContraSpectrum
end InverseLimitMaps

/-! ### Cofinality Theorem for Inverse Limits -/

section CofinalInverseLimit
universe u v w

namespace BishopContraSpectrum
variable {I : BishopDirectedSet.{u}} (S : BishopContraSpectrum.{v, u} I)
  (J : BishopCofinalSubset.{w, u} I)

/-- Extension Bishop function `φ : (S.reIndexCofinal J).inverseLimitSet → S.inverseLimitSet`
sending a `J`-indexed section `Θ` to `i ↦ λ_{e(cof_J(i)), i}^≽ (Θ_{cof_J(i)})`. -/
def cofinalInverseExtendFun :
    BishopFun (S.reIndexCofinal J).inverseLimitSet S.inverseLimitSet where
  toFun Θ :=
    ⟨fun i ↦ S.family.transport (J.cof₃ i) (Θ.1 (J.cof i)), fun i i' hii' ↦ by
      have heq1 : I.le i (J.sub.emb (J.cof i')) := I.le_trans hii' (J.cof₃ i')
      have hcof : J.toDirectedSet.le (J.cof i) (J.cof i') := J.cof₂ hii'
      have step1 := S.family.transport_comp hii' (J.cof₃ i') heq1 (Θ.1 (J.cof i'))
      have step2 := Setoid.symm (S.family.transport_comp (J.cof₃ i) hcof heq1 (Θ.1 (J.cof i')))
      have step3 := (S.family.transport (J.cof₃ i)).map_rel (Setoid.symm (Θ.2 hcof))
      exact Setoid.symm (Setoid.trans step1 (Setoid.trans step2 step3))⟩
  map_rel' _ _ hΘ i := (S.family.transport (J.cof₃ i)).map_rel (hΘ (J.cof i))
@[simp] lemma cofinalInverseExtendFun_apply_val
    (Θ : (S.reIndexCofinal J).inverseLimitSet) (i : I.set) :
    (S.cofinalInverseExtendFun J Θ).1 i = S.family.transport (J.cof₃ i) (Θ.1 (J.cof i)) := rfl

/-- Forward extension Bishop morphism
`φ : (S.reIndexCofinal J).inverseLimitSpace → S.inverseLimitSpace` induced by the modulus of
cofinality `J.cof`. -/
def cofinalInverseExtendHom :
    BishopHom (S.reIndexCofinal J).inverseLimitSpace S.inverseLimitSpace :=
  ⟨S.cofinalInverseExtendFun J,
    (S.pullback_inverseLimitTopology_iff (S.reIndexCofinal J).inverseLimitSpace _).mpr
      fun i _ hf ↦ (S.reIndexCofinal J).comp_proj_mem_inverseLimitTopology (J.cof i)
        (S.transport_pullback_mem (J.cof₃ i) hf)⟩
@[simp] lemma cofinalInverseExtendHom_toFun :
    (S.cofinalInverseExtendHom J).toFun = S.cofinalInverseExtendFun J := rfl
@[simp] lemma cofinalInverseExtendHom_apply (Θ : (S.reIndexCofinal J).inverseLimitSet) :
    S.cofinalInverseExtendHom J Θ = S.cofinalInverseExtendFun J Θ := rfl

/-- Restriction Bishop function `θ : S.inverseLimitSet → (S.reIndexCofinal J).inverseLimitSet`
sending an `I`-indexed section `H` to `j ↦ H_{e(j)}`. -/
def cofinalInverseRestrictFun :
    BishopFun S.inverseLimitSet (S.reIndexCofinal J).inverseLimitSet where
  toFun H := ⟨fun j ↦ H.1 (J.sub.emb j), fun _ _ hjj' ↦ H.2 hjj'⟩
  map_rel' _ _ hH j := hH (J.sub.emb j)
@[simp] lemma cofinalInverseRestrictFun_apply_val
    (H : S.inverseLimitSet) (j : J.sub.carrier) :
    (S.cofinalInverseRestrictFun J H).1 j = H.1 (J.sub.emb j) := rfl

/-- Inverse restriction Bishop morphism
`θ : S.inverseLimitSpace → (S.reIndexCofinal J).inverseLimitSpace` restricting sections along
`J.sub.emb`. -/
def cofinalInverseRestrictHom :
    BishopHom S.inverseLimitSpace (S.reIndexCofinal J).inverseLimitSpace :=
  ⟨S.cofinalInverseRestrictFun J,
    ((S.reIndexCofinal J).pullback_inverseLimitTopology_iff S.inverseLimitSpace _).mpr
      fun j _ hf ↦ S.comp_proj_mem_inverseLimitTopology (J.sub.emb j) hf⟩
@[simp] lemma cofinalInverseRestrictHom_toFun :
    (S.cofinalInverseRestrictHom J).toFun = S.cofinalInverseRestrictFun J := rfl
@[simp] lemma cofinalInverseRestrictHom_apply (H : S.inverseLimitSet) :
    S.cofinalInverseRestrictHom J H = S.cofinalInverseRestrictFun J H := rfl

/-- Left-inverse law `θ (φ Θ) ≈ Θ` for cofinal extension and restriction of sections. -/
theorem cofinalInverseRestrict_extend (Θ : (S.reIndexCofinal J).inverseLimitSet) :
    S.cofinalInverseRestrictHom J (S.cofinalInverseExtendHom J Θ) ≈ Θ := fun j ↦ by
  have hj : J.toDirectedSet.le j (J.cof (J.sub.emb j)) :=
    J.toDirectedSet.le_ext (Setoid.refl j) (Setoid.symm (J.cof₁ j)) (J.toDirectedSet.le_refl j)
  exact Setoid.symm (Θ.2 hj)
/-- Right-inverse law `φ (θ H) ≈ H` for cofinal extension and restriction of sections. -/
theorem cofinalInverseExtend_restrict (H : S.inverseLimitSet) :
    S.cofinalInverseExtendHom J (S.cofinalInverseRestrictHom J H) ≈ H :=
  fun i ↦ Setoid.symm (H.2 (J.cof₃ i))

/-- Explicit Bishop isomorphism between the inverse limit of the relative spectrum
`S.reIndexCofinal J` over a cofinal subset `J ⊆^cof I` and `S.inverseLimitSpace`. -/
def cofinalInverseLimitIso :
    BishopIso (S.reIndexCofinal J).inverseLimitSpace S.inverseLimitSpace where
  toHom := S.cofinalInverseExtendHom J
  invHom := S.cofinalInverseRestrictHom J
  left_inv := S.cofinalInverseRestrict_extend J
  right_inv := S.cofinalInverseExtend_restrict J
@[simp] lemma cofinalInverseLimitIso_toHom :
    (S.cofinalInverseLimitIso J).toHom = S.cofinalInverseExtendHom J := rfl
@[simp] lemma cofinalInverseLimitIso_invHom :
    (S.cofinalInverseLimitIso J).invHom = S.cofinalInverseRestrictHom J := rfl
/-- Restricting a contravariant direct spectrum `S` to a cofinal subset `J` preserves its inverse
limit up to Bishop isomorphism. -/
theorem cofinal_inverseLimit_iso :
    (S.reIndexCofinal J).inverseLimitSpace.Iso S.inverseLimitSpace := ⟨S.cofinalInverseLimitIso J⟩
end BishopContraSpectrum
end CofinalInverseLimit

/-! ### Inverse Limit of a Constant Contravariant Spectrum -/

section ConstantContraInverseLimit
universe u v

namespace BishopContraSpectrum
/-- Explicit Bishop isomorphism `(constContraSpectrum I G).inverseLimitSpace ≃ G` given an index
`i₀ : I.set`, constructed from the canonical projection `inverseLimitProjHom i₀` and the constant
cone lift `inverseLimitLift (fun _ ↦ BishopHom.id G)`. -/
def constContraSpectrum_inverseLimitIsoOfIndex (I : BishopDirectedSet.{u}) (G : BishopSpace.{v})
    (i₀ : I.set) : BishopIso (constContraSpectrum I G).inverseLimitSpace G where
  toHom := (constContraSpectrum I G).inverseLimitProjHom i₀
  invHom := (constContraSpectrum I G).inverseLimitLift (fun _ ↦ BishopHom.id G)
    (fun _ _ _ x ↦ Setoid.refl x)
  left_inv Φ i := by
    obtain ⟨k, hk₀, hki⟩ := I.directed i₀ i
    exact Setoid.trans (Φ.2 hk₀) (Setoid.symm (Φ.2 hki))
  right_inv x := Setoid.refl x
@[simp] lemma constContraSpectrum_inverseLimitIsoOfIndex_toHom
    (I : BishopDirectedSet.{u}) (G : BishopSpace.{v}) (i₀ : I.set) :
    (constContraSpectrum_inverseLimitIsoOfIndex I G i₀).toHom =
      (constContraSpectrum I G).inverseLimitProjHom i₀ := rfl
@[simp] lemma constContraSpectrum_inverseLimitIsoOfIndex_invHom
    (I : BishopDirectedSet.{u}) (G : BishopSpace.{v}) (i₀ : I.set) :
    (constContraSpectrum_inverseLimitIsoOfIndex I G i₀).invHom =
      (constContraSpectrum I G).inverseLimitLift (fun _ ↦ BishopHom.id G)
        (fun _ _ _ x ↦ Setoid.refl x) := rfl
/-- Chosen Bishop isomorphism `(constContraSpectrum I G).inverseLimitSpace ≃ G` when `I.set` is
inhabited. -/
noncomputable def constContraSpectrum_inverseLimitIso
    (I : BishopDirectedSet.{u}) [Nonempty I.set] (G : BishopSpace.{v}) :
    BishopIso (constContraSpectrum I G).inverseLimitSpace G :=
  constContraSpectrum_inverseLimitIsoOfIndex I G (Classical.arbitrary I.set)
/-- The inverse limit Bishop space of the constant contravariant spectrum `constContraSpectrum I G`
over an inhabited directed set `I` is Bishop-isomorphic to `G`. -/
theorem constContraSpectrum_inverseLimit_iso
    (I : BishopDirectedSet.{u}) [Nonempty I.set] (G : BishopSpace.{v}) :
    (constContraSpectrum I G).inverseLimitSpace.Iso G :=
  ⟨constContraSpectrum_inverseLimitIso I G⟩
end BishopContraSpectrum
end ConstantContraInverseLimit

/-! ### Product of Contravariant Spectra and Inverse Limits of Products -/

section ProductContraSpectra
universe u₁ v₁ u₂ v₂

namespace ContraBishopFamily
variable {I : BishopDirectedSet.{u₁}} {J : BishopDirectedSet.{u₂}}
  (Λ : ContraBishopFamily.{v₁, u₁} I) (M : ContraBishopFamily.{v₂, u₂} J)

/-- Componentwise binary product `Λ × M` of contravariant direct families over `I.prod J`. -/
def prod : ContraBishopFamily.{max v₁ v₂, max u₁ u₂} (I.prod J) where
  obj p := (Λ.obj p.1).prod (M.obj p.2)
  transport _ _ hpq := (Λ.transport hpq.1).prodMap (M.transport hpq.2)
  transport_id p hp x := ⟨Λ.transport_id p.1 hp.1 x.1, M.transport_id p.2 hp.2 x.2⟩
  transport_comp hpq hqr hpr x :=
    ⟨Λ.transport_comp hpq.1 hqr.1 hpr.1 x.1, M.transport_comp hpq.2 hqr.2 hpr.2 x.2⟩
@[simp] lemma prod_obj (p : I.set.prod J.set) : (Λ.prod M).obj p = (Λ.obj p.1).prod (M.obj p.2) :=
  rfl
@[simp] lemma prod_transport {p q : I.set.prod J.set} (hpq : (I.prod J).le p q) :
    (Λ.prod M).transport hpq = (Λ.transport hpq.1).prodMap (M.transport hpq.2) := rfl
end ContraBishopFamily

namespace BishopContraSpectrum
variable {I : BishopDirectedSet.{u₁}} {J : BishopDirectedSet.{u₂}}
  (S₁ : BishopContraSpectrum.{v₁, u₁} I) (S₂ : BishopContraSpectrum.{v₂, u₂} J)

/-- Binary product `S₁.prod S₂` of contravariant direct spectra over `I.prod J` with fiber
Bishop spaces `(S₁.space p.1).prod (S₂.space p.2)`. -/
def prod : BishopContraSpectrum.{max v₁ v₂, max u₁ u₂} (I.prod J) where
  family := S₁.family.prod S₂.family
  topology p := (S₁.topology p.1).prod (S₂.topology p.2)
  transport_pullback_mem _ _ hpq _ hf :=
    (BishopSpace.prodMapHom (S₁.transportHom hpq.1) (S₂.transportHom hpq.2)).pullback_mem hf
@[simp] lemma prod_family : (S₁.prod S₂).family = S₁.family.prod S₂.family := rfl
@[simp] lemma prod_topology (p : I.set.prod J.set) :
    (S₁.prod S₂).topology p = (S₁.topology p.1).prod (S₂.topology p.2) := rfl
@[simp] lemma prod_space (p : I.set.prod J.set) :
    (S₁.prod S₂).space p = (S₁.space p.1).prod (S₂.space p.2) := rfl
@[simp] lemma prod_transportHom {p q : I.set.prod J.set} (hpq : (I.prod J).le p q) :
    (S₁.prod S₂).transportHom hpq =
      BishopSpace.prodMapHom (S₁.transportHom hpq.1) (S₂.transportHom hpq.2) := rfl

/-- Canonical pairing Bishop function
`× : S₁.inverseLimitSet.prod S₂.inverseLimitSet → (S₁.prod S₂).inverseLimitSet` sending `(Θ, Φ)`
to `(i, j) ↦ (Θ_i, Φ_j)`. -/
def prodInverseLimitFun :
    BishopFun (S₁.inverseLimitSet.prod S₂.inverseLimitSet) (S₁.prod S₂).inverseLimitSet where
  toFun ω := ⟨fun p ↦ (ω.1.1 p.1, ω.2.1 p.2), fun _ _ hpq ↦ ⟨ω.1.2 hpq.1, ω.2.2 hpq.2⟩⟩
  map_rel' _ _ hω p := ⟨hω.1 p.1, hω.2 p.2⟩
@[simp] lemma prodInverseLimitFun_apply_val
    (ω : S₁.inverseLimitSet.prod S₂.inverseLimitSet) (p : I.set.prod J.set) :
    (S₁.prodInverseLimitFun S₂ ω).1 p = (ω.1.1 p.1, ω.2.1 p.2) := rfl

/-- Canonical Bishop morphism
`× : S₁.inverseLimitSpace.prod S₂.inverseLimitSpace → (S₁.prod S₂).inverseLimitSpace` sending
`(Θ, Φ)` to `(i, j) ↦ (Θ_i, Φ_j)`, proved continuous via `inverseLimitTopology_bishopClosure`
applied to `BishopTopology.prod_def`. -/
def prodInverseLimitHom :
    BishopHom (S₁.inverseLimitSpace.prod S₂.inverseLimitSpace) (S₁.prod S₂).inverseLimitSpace where
  toFun := S₁.prodInverseLimitFun S₂
  pullback_mem' {h} hh := by
    let F₀ : ∀ p : (I.prod J).set, Set (BishopFun ((S₁.prod S₂).family.obj p) BishopSet.real) :=
      fun p ↦ {f | ∃ u ∈ S₁.topology p.1,
          f = u.comp (BishopFun.fst (S₁.family.obj p.1) (S₂.family.obj p.2))} ∪
        {f | ∃ v ∈ S₂.topology p.2,
          f = v.comp (BishopFun.snd (S₁.family.obj p.1) (S₂.family.obj p.2))}
    have htop := (S₁.prod S₂).inverseLimitTopology_bishopClosure F₀
      fun p ↦ BishopTopology.prod_def (S₁.topology p.1) (S₂.topology p.2)
    rw [inverseLimitSpace_topology, htop] at hh
    refine (bishopHom_vee_lifting (S₁.inverseLimitSpace.prod S₂.inverseLimitSpace) _
      (S₁.prodInverseLimitFun S₂)).mpr ?_ h hh
    rintro _ ⟨p, f₀, (⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩), rfl⟩
    · exact BishopTopology.comp_fst_mem_prod S₂.inverseLimitTopology
        (S₁.comp_proj_mem_inverseLimitTopology p.1 hu)
    · exact BishopTopology.comp_snd_mem_prod S₁.inverseLimitTopology
        (S₂.comp_proj_mem_inverseLimitTopology p.2 hv)
@[simp] lemma prodInverseLimitHom_toFun :
    (S₁.prodInverseLimitHom S₂).toFun = S₁.prodInverseLimitFun S₂ := rfl
@[simp] lemma prodInverseLimitHom_apply (ω : S₁.inverseLimitSet.prod S₂.inverseLimitSet) :
    S₁.prodInverseLimitHom S₂ ω = S₁.prodInverseLimitFun S₂ ω := rfl
/-- When both index sets `I.set` and `J.set` are inhabited, `prodInverseLimitHom` is an
embedding. -/
theorem isEmbedding_prodInverseLimitHom (hI : Nonempty I.set) (hJ : Nonempty J.set) :
    (S₁.prodInverseLimitHom S₂).toFun.IsEmbedding := by
  obtain ⟨i₀⟩ := hI; obtain ⟨j₀⟩ := hJ
  exact fun _ _ h ↦ ⟨fun i ↦ (h (i, j₀)).1, fun j ↦ (h (i₀, j)).2⟩
/-- Existence of the canonical product Bishop morphism from `S₁.inverseLimitSpace.prod
S₂.inverseLimitSpace` to `(S₁.prod S₂).inverseLimitSpace` acting as `(Θ, Φ) ↦ ((i, j) ↦ (Θ_i,
Φ_j))`. -/
theorem exists_prodInverseLimitHom :
    ∃ h : BishopHom (S₁.inverseLimitSpace.prod S₂.inverseLimitSpace)
        (S₁.prod S₂).inverseLimitSpace,
      ∀ (Θ : S₁.inverseLimitSet) (Φ : S₂.inverseLimitSet) (p : I.set.prod J.set),
        (h (Θ, Φ)).1 p = (Θ.1 p.1, Φ.1 p.2) :=
  ⟨S₁.prodInverseLimitHom S₂, fun _ _ _ ↦ rfl⟩
end BishopContraSpectrum
end ProductContraSpectra

/-! ### Concrete Non-Constant Contravariant Shift Spectrum over `(ℕ, ≤)` -/

section ConcreteWitness
/-- Subtraction Bishop function `x ↦ x - c` on `BishopSet.real`. -/
def realSubFun (c : ℝ) : BishopFun BishopSet.real BishopSet.real where
  toFun (x : ℝ) := (x - c : ℝ)
  map_rel' (x y : ℝ) hxy := by
    have h : x = y := BishopSet.real_equiv_iff.mp hxy; change (x - c : ℝ) = y - c; rw [h]
@[simp] lemma realSubFun_apply (c x : ℝ) : realSubFun c x = x - c := rfl

/-- Non-constant contravariant direct family over `(ℕ, ≤)` with fibers `ℝ` and contravariant
shift transport `x ↦ x - ((j : ℝ) - (i : ℝ))` for `i ≤ j`. -/
def natShiftContraFamily : ContraBishopFamily.{0, 0} BishopDirectedSet.nat where
  obj _ := BishopSet.real
  transport {i j : ℕ} _ := realSubFun ((j : ℝ) - (i : ℝ))
  transport_id (i : ℕ) _ (x : ℝ) :=
    BishopSet.real_equiv_iff.mpr (by change x - ((i : ℝ) - (i : ℝ)) = x; ring)
  transport_comp {i j k : ℕ} _ _ _ (x : ℝ) := BishopSet.real_equiv_iff.mpr (by
    change (x - ((k : ℝ) - (j : ℝ))) - ((j : ℝ) - (i : ℝ)) = x - ((k : ℝ) - (i : ℝ)); ring)

/-- Non-constant contravariant direct spectrum over `(ℕ, ≤)` with fibers `BishopSpace.real` and
contravariant transport `x ↦ x - ((j : ℝ) - (i : ℝ))` for `i ≤ j`. -/
def natShiftContraSpectrum : BishopContraSpectrum.{0, 0} BishopDirectedSet.nat where
  family := natShiftContraFamily
  topology _ := BishopTopology.bicReal
  transport_pullback_mem {i j : ℕ} _ {_} hf := (BishopTopology.mem_bicReal_iff.mp hf).comp
    (bishopContinuous_id.sub (bishopContinuous_const ((j : ℝ) - (i : ℝ))))
@[simp] lemma natShiftContraSpectrum_space (i : ℕ) :
    natShiftContraSpectrum.space i = BishopSpace.real := rfl

/-- Non-constant dependent section `i ↦ x₀ + (i : ℝ)` in `natShiftContraSpectrum.inverseLimitSet`
for `x₀ : ℝ`. -/
def natShiftInverseSection (x₀ : ℝ) : natShiftContraSpectrum.inverseLimitSet where
  val (i : ℕ) := (x₀ + (i : ℝ) : ℝ)
  property (i j : ℕ) _ := BishopSet.real_equiv_iff.mpr (by
    change x₀ + (i : ℝ) = (x₀ + (j : ℝ)) - ((j : ℝ) - (i : ℝ)); ring)
@[simp] lemma natShiftInverseSection_apply (x₀ : ℝ) (i : ℕ) :
    (natShiftInverseSection x₀).1 i = x₀ + (i : ℝ) := rfl
/-- The section `natShiftInverseSection 0` (`Θ_i = (i : ℝ)`) is non-constant across fibers, and
`natShiftContraSpectrum.prodInverseLimitHom natShiftContraSpectrum` is an embedding. -/
theorem natShiftInverseSection_nonconstant :
    (natShiftInverseSection 0).1 (0 : ℕ) ≠ (natShiftInverseSection 0).1 (1 : ℕ) ∧
      (natShiftContraSpectrum.prodInverseLimitHom natShiftContraSpectrum).toFun.IsEmbedding := by
  refine ⟨?_, natShiftContraSpectrum.isEmbedding_prodInverseLimitHom natShiftContraSpectrum
    ⟨(0 : ℕ)⟩ ⟨(0 : ℕ)⟩⟩
  change (0 : ℝ) + ((0 : ℕ) : ℝ) ≠ (0 : ℝ) + ((1 : ℕ) : ℝ); norm_num
/-- Restricting `natShiftContraSpectrum` to the cofinal subset `evenNatCofinal` of even natural
numbers yields a Bishop-isomorphic inverse limit space. -/
theorem natShiftContraSpectrum_even_cofinal_iso :
    (natShiftContraSpectrum.reIndexCofinal evenNatCofinal).inverseLimitSpace.Iso
      natShiftContraSpectrum.inverseLimitSpace :=
  natShiftContraSpectrum.cofinal_inverseLimit_iso evenNatCofinal

/-- Explicit Bishop isomorphism `natShiftContraSpectrum.inverseLimitSpace ≃ BishopSpace.real`
sending `Θ` to `Θ_0` with inverse `x₀ ↦ (i ↦ x₀ + (i : ℝ))` constructed via `inverseLimitLift`. -/
def natShiftInverseLimitIsoReal :
    BishopIso natShiftContraSpectrum.inverseLimitSpace BishopSpace.real where
  toHom := natShiftContraSpectrum.inverseLimitProjHom (0 : ℕ)
  invHom := natShiftContraSpectrum.inverseLimitLift
    (fun (i : ℕ) ↦ ⟨realTranslateFun (i : ℝ), fun _ hg ↦
      (BishopTopology.mem_bicReal_iff.mp hg).comp
        (bishopContinuous_id.add (bishopContinuous_const (i : ℝ)))⟩)
    (fun (i j : ℕ) _ (x₀ : ℝ) ↦ BishopSet.real_equiv_iff.mpr (by
      change (x₀ + (j : ℝ)) - ((j : ℝ) - (i : ℝ)) = x₀ + (i : ℝ); ring))
  left_inv Θ (i : ℕ) := BishopSet.real_equiv_iff.mpr (by
    let x0 : ℝ := Θ.1 (0 : ℕ)
    let xi : ℝ := Θ.1 i
    have h0i : x0 = xi - ((i : ℝ) - ((0 : ℕ) : ℝ)) :=
      BishopSet.real_equiv_iff.mp (Θ.2 (Nat.zero_le i))
    change x0 + (i : ℝ) = xi
    push_cast at h0i; linarith)
  right_inv (x₀ : ℝ) := BishopSet.real_equiv_iff.mpr (by
    change x₀ + ((0 : ℕ) : ℝ) = x₀; simp)
/-- The inverse limit Bishop space of `natShiftContraSpectrum` is Bishop-isomorphic to
`BishopSpace.real`. -/
theorem natShiftContraSpectrum_inverseLimit_iso_real :
    natShiftContraSpectrum.inverseLimitSpace.Iso BishopSpace.real :=
  ⟨natShiftInverseLimitIsoReal⟩
/-- The inverse limit Bishop space of the constant contravariant spectrum over `(ℕ, ≤)` with
fiber `BishopSpace.real` is Bishop-isomorphic to `BishopSpace.real`. -/
theorem natShiftContraSpectrum_const_inverseLimit_iso :
    (BishopContraSpectrum.constContraSpectrum
      BishopDirectedSet.nat BishopSpace.real).inverseLimitSpace.Iso BishopSpace.real :=
  let _ : Nonempty BishopDirectedSet.nat.set := ⟨(0 : ℕ)⟩
  BishopContraSpectrum.constContraSpectrum_inverseLimit_iso BishopDirectedSet.nat BishopSpace.real
end ConcreteWitness

end Papers.arxiv_1907_03273
