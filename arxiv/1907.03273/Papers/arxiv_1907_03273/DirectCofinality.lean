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
public import Papers.arxiv_1907_03273.DirectLimit
public import Papers.arxiv_1907_03273.InverseLimit

/-!
# Cofinality and Binary Products for Direct Limits of Bishop Spaces

Formalization of the second part of Section 9 (`submission.tex`, lines 3415–3906) of Iosif
Petrakis, "Direct spectra of Bishop spaces and their limits" (`arXiv:1907.03273v4`, LMCS 17(2:4),
2021) — cofinality and binary products of direct spectra and their direct limits — under standard
Lean axioms.

## Main declarations

- `BishopDirectSpectrum.reIndexCofinal_topologyFamily`,
  `BishopDirectSpectrum.restrictContraSection`, `BishopDirectSpectrum.extendContraSection`:
  contravariant topology family of a cofinally restricted direct spectrum and restriction/extension
  of contravariant topology sections along a modulus of cofinality.
- `BishopDirectSpectrum.cofinalDirectIncludeHom`, `BishopDirectSpectrum.cofinalDirectRetractHom`,
  `BishopDirectSpectrum.isEmbedding_cofinalDirectInclude`,
  `BishopDirectSpectrum.isSurjective_cofinalDirectInclude`,
  `BishopDirectSpectrum.cofinalDirectLimitIso`, `BishopDirectSpectrum.cofinal_directLimit_iso`:
  explicit mutually inverse Bishop morphisms and Bishop isomorphism between the direct limit over a
  cofinal subset and the full direct limit.
- `DirectBishopFamily.prod`, `BishopDirectSpectrum.prod`: binary products of covariant direct
  families and of direct spectra over `BishopDirectedSet.prod`.
- `BishopDirectSpectrum.fstProdContraSection`, `BishopDirectSpectrum.sndProdContraSection`:
  lifting contravariant topology sections from factors to the product direct spectrum.
- `BishopDirectSpectrum.prodDirectLimitHom`, `BishopDirectSpectrum.isEmbedding_prodDirectLimitHom`,
  `BishopDirectSpectrum.isSurjective_prodDirectLimitHom`,
  `BishopDirectSpectrum.prodDirectLimitSetEquiv`,
  `BishopDirectSpectrum.exists_bijective_prodDirectLimitHom`,
  `natShiftDirectSpectrum_even_cofinal_iso`: canonical bijective Bishop morphism from the direct
  limit of a product spectrum to the product of direct limits, and concrete shift-spectrum
  witnesses.

## Source correspondence

`arXiv:1907.03273v4` (`submission.tex`), Section 9: Definition 9.10, Lemma 9.11, Theorem 9.12,
Proposition 9.13(ii)–(iii), Lemma 9.14, and Proposition 9.15.
-/
@[expose] public section
namespace Papers.arxiv_1907_03273

open PaperLib.Topology

/-! ### Relative Direct Spectra and Cofinal Section Operations -/

section CofinalDirectLimit
universe u v w

namespace BishopDirectSpectrum
variable {I : BishopDirectedSet.{u}} (S : BishopDirectSpectrum.{v, u} I)
  (J : BishopCofinalSubset.{w, u} I)

/-- The contravariant topology family of the relative spectrum `S.reIndexCofinal J` coincides with
the cofinal restriction of `S.topologyFamily`. -/
@[simp] theorem reIndexCofinal_topologyFamily :
    (S.reIndexCofinal J).topologyFamily = S.topologyFamily.reIndexCofinal J := rfl

/-- Restrict an `I`-indexed contravariant topology section `Θ` to a `J`-indexed contravariant
topology section `Θ^J` via `Θ^J_j := Θ_{e(j)}`. -/
def restrictContraSection (Θ : contraProd S.topologyFamily) :
    contraProd (S.reIndexCofinal J).topologyFamily where
  val j := Θ.1 (J.sub.emb j)
  property _ _ hjj' := Θ.2 hjj'

@[simp] lemma restrictContraSection_apply (Θ : contraProd S.topologyFamily) (j : J.sub.carrier) :
    (S.restrictContraSection J Θ).1 j = Θ.1 (J.sub.emb j) := rfl

/-- Extend a `J`-indexed contravariant topology section `H` along the modulus of cofinality `J.cof`
to an `I`-indexed contravariant topology section `i ↦ H_{cof_J(i)} ∘ λ_{i, e(cof_J(i))}^≼`. -/
def extendContraSection (H : contraProd (S.reIndexCofinal J).topologyFamily) :
    contraProd S.topologyFamily where
  val i := (S.transportHom (J.cof₃ i)).pullbackMap (H.1 (J.cof i))
  property i i' hii' := BishopSpace.topologySet_equiv_iff.mpr <| BishopFun.ext fun x ↦ by
    have hik : I.le i (J.sub.emb (J.cof i')) := I.le_trans hii' (J.cof₃ i')
    have hcof : J.toDirectedSet.le (J.cof i) (J.cof i') := J.cof₂ hii'
    have hH := DFunLike.congr_fun (BishopSpace.topologySet_equiv_iff.mp (H.2 hcof))
      (S.family.transport (J.cof₃ i) x)
    have h1 := BishopSet.real_equiv_iff.mp
      ((H.1 (J.cof i')).1.map_rel (S.family.transport_comp (J.cof₃ i) hcof hik x))
    have h2 := BishopSet.real_equiv_iff.mp
      ((H.1 (J.cof i')).1.map_rel (Setoid.symm (S.family.transport_comp hii' (J.cof₃ i') hik x)))
    exact (hH.trans h1).trans h2

@[simp] lemma extendContraSection_apply (H : contraProd (S.reIndexCofinal J).topologyFamily)
    (i : I.set) :
    ((S.extendContraSection J H).1 i).1 =
      (H.1 (J.cof i)).1.comp (S.family.transport (J.cof₃ i)) := rfl

/-! ### Cofinality Theorem for Direct Limits -/

/-- Underlying Bishop function from `directSum (S.reIndexCofinal J).family` to `S.directLimitSet`
sending `(j, y)` to `eql₀(e(j), y)`. -/
def cofinalDirectSumIncludeFun :
    BishopFun (directSum (S.reIndexCofinal J).family) S.directLimitSet where
  toFun p := S.directLimitQuot ⟨J.sub.emb p.1, p.2⟩
  map_rel' _ _ hpq := by
    obtain ⟨j'', hp, hq, hxy⟩ := hpq
    exact S.directLimitQuot_equiv_iff.mpr ⟨J.sub.emb j'', hp, hq, hxy⟩

/-- Forward Bishop function `φ : (S.reIndexCofinal J).directLimitSet → S.directLimitSet` sending
`eql₀(j, y)` to `eql₀(e(j), y)`. -/
def cofinalDirectIncludeFun :
    BishopFun (S.reIndexCofinal J).directLimitSet S.directLimitSet :=
  eqlFun (S.cofinalDirectSumIncludeFun J)

/-- Evaluation of `cofinalDirectIncludeFun` on quotient elements of `(S.reIndexCofinal J)`. -/
lemma cofinalDirectIncludeFun_quot_apply (p : directSum (S.reIndexCofinal J).family) :
    S.cofinalDirectIncludeFun J ((S.reIndexCofinal J).directLimitQuot p) =
      S.directLimitQuot ⟨J.sub.emb p.1, p.2⟩ := rfl
@[simp] lemma cofinalDirectIncludeFun_comp_incl (j : J.sub.carrier) :
    (S.cofinalDirectIncludeFun J).comp ((S.reIndexCofinal J).directLimitIncl j) =
      S.directLimitIncl (J.sub.emb j) := rfl

/-- The cofinal inclusion `S.cofinalDirectIncludeFun J` is a Bishop embedding. -/
theorem isEmbedding_cofinalDirectInclude : (S.cofinalDirectIncludeFun J).IsEmbedding := by
  intro z₁ z₂ hz
  obtain ⟨k, h₁, h₂, hk⟩ := S.directLimitPoint_equiv_iff.mp hz
  let j'' : J.sub.carrier := J.cof k
  have hj₁ : J.toDirectedSet.le z₁.val.1 j'' := I.le_trans h₁ (J.cof₃ k)
  have hj₂ : J.toDirectedSet.le z₂.val.1 j'' := I.le_trans h₂ (J.cof₃ k)
  refine (S.reIndexCofinal J).directLimitPoint_equiv_iff.mpr ⟨j'', hj₁, hj₂, ?_⟩
  have step1 := Setoid.symm (S.family.transport_comp h₁ (J.cof₃ k) hj₁ z₁.val.2)
  have step2 := (S.family.transport (J.cof₃ k)).map_rel hk
  have step3 := S.family.transport_comp h₂ (J.cof₃ k) hj₂ z₂.val.2
  exact Setoid.trans step1 (Setoid.trans step2 step3)

/-- The cofinal inclusion `S.cofinalDirectIncludeFun J` is surjective onto `S.directLimitSet`. -/
theorem isSurjective_cofinalDirectInclude : (S.cofinalDirectIncludeFun J).IsSurjective := by
  intro z
  refine ⟨(S.reIndexCofinal J).directLimitIncl (J.cof z.val.1)
    (S.family.transport (J.cof₃ z.val.1) z.val.2), ?_⟩
  exact S.directLimitIncl_comp_transport (J.cof₃ z.val.1) z.val.2

/-- Pulling back `S.directLimitSectionFun Θ` along `cofinalDirectIncludeFun` yields the
descended section function of `S.restrictContraSection J Θ`. -/
@[simp] theorem directLimitSectionFun_restrictContraSection
    (Θ : contraProd S.topologyFamily) :
    (S.reIndexCofinal J).directLimitSectionFun (S.restrictContraSection J Θ) =
      (S.directLimitSectionFun Θ).comp (S.cofinalDirectIncludeFun J) := rfl

/-- Forward Bishop morphism `φ : (S.reIndexCofinal J).directLimitSpace → S.directLimitSpace`
sending `eql₀(j, y)` to `eql₀(e(j), y)`, proved continuous via `restrictContraSection`. -/
def cofinalDirectIncludeHom :
    BishopHom (S.reIndexCofinal J).directLimitSpace S.directLimitSpace :=
  BishopHom.ofVeeLifting (S.reIndexCofinal J).directLimitSpace
    {g | ∃ Θ : contraProd S.topologyFamily, g = S.directLimitSectionFun Θ}
    (S.cofinalDirectIncludeFun J) (by
      rintro _ ⟨Θ, rfl⟩
      exact (S.reIndexCofinal J).directLimitSectionFun_mem_directLimitTopology
        (S.restrictContraSection J Θ))

@[simp] lemma cofinalDirectIncludeHom_toFun :
    (S.cofinalDirectIncludeHom J).toFun = S.cofinalDirectIncludeFun J := rfl
/-- Evaluation of `cofinalDirectIncludeHom` on quotient elements of `(S.reIndexCofinal J)`. -/
lemma cofinalDirectIncludeHom_quot_apply (p : directSum (S.reIndexCofinal J).family) :
    S.cofinalDirectIncludeHom J ((S.reIndexCofinal J).directLimitQuot p) =
      S.directLimitQuot ⟨J.sub.emb p.1, p.2⟩ := rfl
@[simp] lemma cofinalDirectIncludeHom_comp_inclHom (j : J.sub.carrier) :
    (S.cofinalDirectIncludeHom J).comp ((S.reIndexCofinal J).directLimitInclHom j) =
      S.directLimitInclHom (J.sub.emb j) := rfl

/-- Underlying Bishop function from `directSum S.family` to `(S.reIndexCofinal J).directLimitSet`
sending `(i, x)` to `eql₀(cof_J(i), λ_{i, e(cof_J(i))}^≼(x))`. -/
def cofinalDirectSumRetractFun :
    BishopFun (directSum S.family) (S.reIndexCofinal J).directLimitSet where
  toFun p := (S.reIndexCofinal J).directLimitQuot ⟨J.cof p.1, S.family.transport (J.cof₃ p.1) p.2⟩
  map_rel' p q hpq := by
    obtain ⟨k, hp, hq, hxy⟩ := hpq
    let j' : J.sub.carrier := J.cof k
    have hjp : J.toDirectedSet.le (J.cof p.1) j' := J.cof₂ hp
    have hjq : J.toDirectedSet.le (J.cof q.1) j' := J.cof₂ hq
    have hpk : I.le p.1 (J.sub.emb j') := I.le_trans hp (J.cof₃ k)
    have hqk : I.le q.1 (J.sub.emb j') := I.le_trans hq (J.cof₃ k)
    refine (S.reIndexCofinal J).directLimitQuot_equiv_iff.mpr ⟨j', hjp, hjq, ?_⟩
    have s1 := S.family.transport_comp (J.cof₃ p.1) hjp hpk p.2
    have s2 := Setoid.symm (S.family.transport_comp hp (J.cof₃ k) hpk p.2)
    have s3 := (S.family.transport (J.cof₃ k)).map_rel hxy
    have s4 := S.family.transport_comp hq (J.cof₃ k) hqk q.2
    have s5 := Setoid.symm (S.family.transport_comp (J.cof₃ q.1) hjq hqk q.2)
    exact Setoid.trans s1 (Setoid.trans s2 (Setoid.trans s3 (Setoid.trans s4 s5)))

/-- Inverse retraction Bishop function
`θ : S.directLimitSet → (S.reIndexCofinal J).directLimitSet` sending `eql₀(i, x)` to
`eql₀(cof_J(i), λ_{i, e(cof_J(i))}^≼(x))`. -/
def cofinalDirectRetractFun :
    BishopFun S.directLimitSet (S.reIndexCofinal J).directLimitSet :=
  eqlFun (S.cofinalDirectSumRetractFun J)

@[simp] lemma cofinalDirectRetractFun_quot_apply (p : directSum S.family) :
    S.cofinalDirectRetractFun J (S.directLimitQuot p) =
      (S.reIndexCofinal J).directLimitQuot ⟨J.cof p.1, S.family.transport (J.cof₃ p.1) p.2⟩ := rfl

/-- Pulling back `(S.reIndexCofinal J).directLimitSectionFun H` along `cofinalDirectRetractFun`
yields the descended section function of `S.extendContraSection J H`. -/
@[simp] theorem directLimitSectionFun_extendContraSection
    (H : contraProd (S.reIndexCofinal J).topologyFamily) :
    S.directLimitSectionFun (S.extendContraSection J H) =
      ((S.reIndexCofinal J).directLimitSectionFun H).comp (S.cofinalDirectRetractFun J) := rfl

/-- Inverse retraction Bishop morphism
`θ : S.directLimitSpace → (S.reIndexCofinal J).directLimitSpace` sending `eql₀(i, x)` to
`eql₀(cof_J(i), λ_{i, e(cof_J(i))}^≼(x))`, proved continuous via `extendContraSection`. -/
def cofinalDirectRetractHom :
    BishopHom S.directLimitSpace (S.reIndexCofinal J).directLimitSpace :=
  BishopHom.ofVeeLifting S.directLimitSpace
    {g | ∃ H : contraProd (S.reIndexCofinal J).topologyFamily,
      g = (S.reIndexCofinal J).directLimitSectionFun H}
    (S.cofinalDirectRetractFun J) (by
      rintro _ ⟨H, rfl⟩
      exact S.directLimitSectionFun_mem_directLimitTopology (S.extendContraSection J H))

@[simp] lemma cofinalDirectRetractHom_toFun :
    (S.cofinalDirectRetractHom J).toFun = S.cofinalDirectRetractFun J := rfl
@[simp] lemma cofinalDirectRetractHom_quot_apply (p : directSum S.family) :
    S.cofinalDirectRetractHom J (S.directLimitQuot p) =
      (S.reIndexCofinal J).directLimitQuot ⟨J.cof p.1, S.family.transport (J.cof₃ p.1) p.2⟩ := rfl

/-- Left-inverse law `θ (φ w) ≈ w` for cofinal direct-limit inclusion and retraction. -/
theorem cofinalDirectRetract_include (w : (S.reIndexCofinal J).directLimitSet) :
    S.cofinalDirectRetractHom J (S.cofinalDirectIncludeHom J w) ≈ w := by
  let j : J.sub.carrier := w.val.1
  have hjc : J.toDirectedSet.le (J.cof (J.sub.emb j)) j :=
    J.toDirectedSet.le_ext (Setoid.refl _) (J.cof₁ j) (J.toDirectedSet.le_refl _)
  refine (S.reIndexCofinal J).directLimitPoint_equiv_iff.mpr
    ⟨j, hjc, J.toDirectedSet.le_refl j, ?_⟩
  exact S.family.transport_comp (J.cof₃ (J.sub.emb j)) hjc (J.toDirectedSet.le_refl j) w.val.2

/-- Right-inverse law `φ (θ z) ≈ z` for cofinal direct-limit inclusion and retraction. -/
theorem cofinalDirectInclude_retract (z : S.directLimitSet) :
    S.cofinalDirectIncludeHom J (S.cofinalDirectRetractHom J z) ≈ z :=
  S.directLimitIncl_comp_transport (J.cof₃ z.val.1) z.val.2

/-- Explicit Bishop isomorphism between `(S.reIndexCofinal J).directLimitSpace` and
`S.directLimitSpace` for any cofinal subset `J` of `I`. -/
def cofinalDirectLimitIso :
    BishopIso (S.reIndexCofinal J).directLimitSpace S.directLimitSpace where
  toHom := S.cofinalDirectIncludeHom J
  invHom := S.cofinalDirectRetractHom J
  left_inv := S.cofinalDirectRetract_include J
  right_inv := S.cofinalDirectInclude_retract J

@[simp] lemma cofinalDirectLimitIso_toHom :
    (S.cofinalDirectLimitIso J).toHom = S.cofinalDirectIncludeHom J := rfl
@[simp] lemma cofinalDirectLimitIso_invHom :
    (S.cofinalDirectLimitIso J).invHom = S.cofinalDirectRetractHom J := rfl

/-- Restricting a direct spectrum `S` to a cofinal subset `J` preserves its direct limit up to
Bishop isomorphism. -/
theorem cofinal_directLimit_iso :
    (S.reIndexCofinal J).directLimitSpace.Iso S.directLimitSpace :=
  ⟨S.cofinalDirectLimitIso J⟩
end BishopDirectSpectrum
end CofinalDirectLimit

/-! ### Binary Products of Direct Families, Direct Spectra, and Direct Limits -/

section ProductDirectSpectra
universe u₁ v₁ u₂ v₂

namespace DirectBishopFamily
variable {I : BishopDirectedSet.{u₁}} {J : BishopDirectedSet.{u₂}}
  (Λ : DirectBishopFamily.{v₁, u₁} I) (M : DirectBishopFamily.{v₂, u₂} J)

/-- Componentwise binary product `Λ × M` of covariant direct families over `I.prod J`. -/
def prod : DirectBishopFamily.{max v₁ v₂, max u₁ u₂} (I.prod J) where
  obj p := (Λ.obj p.1).prod (M.obj p.2)
  transport _ _ hp := (Λ.transport hp.1).prodMap (M.transport hp.2)
  transport_id p hp x := ⟨Λ.transport_id p.1 hp.1 x.1, M.transport_id p.2 hp.2 x.2⟩
  transport_comp hpq hqr hpr x :=
    ⟨Λ.transport_comp hpq.1 hqr.1 hpr.1 x.1, M.transport_comp hpq.2 hqr.2 hpr.2 x.2⟩

@[simp] lemma prod_obj (p : I.set.prod J.set) :
    (Λ.prod M).obj p = (Λ.obj p.1).prod (M.obj p.2) := rfl
@[simp] lemma prod_transport {p q : I.set.prod J.set} (hp : (I.prod J).le p q) :
    (Λ.prod M).transport hp = (Λ.transport hp.1).prodMap (M.transport hp.2) := rfl
end DirectBishopFamily

namespace BishopDirectSpectrum
variable {I : BishopDirectedSet.{u₁}} {J : BishopDirectedSet.{u₂}}
  (S₁ : BishopDirectSpectrum.{v₁, u₁} I) (S₂ : BishopDirectSpectrum.{v₂, u₂} J)

/-- Binary product `S₁.prod S₂` of direct spectra over `I.prod J` with fiber Bishop spaces
`(S₁.space p.1).prod (S₂.space p.2)`. -/
def prod : BishopDirectSpectrum.{max v₁ v₂, max u₁ u₂} (I.prod J) where
  family := S₁.family.prod S₂.family
  topology p := (S₁.topology p.1).prod (S₂.topology p.2)
  transport_pullback_mem _ _ hp _ hf :=
    (BishopSpace.prodMapHom (S₁.transportHom hp.1) (S₂.transportHom hp.2)).pullback_mem hf

@[simp] lemma prod_family : (S₁.prod S₂).family = S₁.family.prod S₂.family := rfl
@[simp] lemma prod_topology (p : I.set.prod J.set) :
    (S₁.prod S₂).topology p = (S₁.topology p.1).prod (S₂.topology p.2) := rfl
@[simp] lemma prod_space (p : I.set.prod J.set) :
    (S₁.prod S₂).space p = (S₁.space p.1).prod (S₂.space p.2) := rfl
@[simp] lemma prod_transportHom {p q : I.set.prod J.set} (hp : (I.prod J).le p q) :
    (S₁.prod S₂).transportHom hp =
      BishopSpace.prodMapHom (S₁.transportHom hp.1) (S₂.transportHom hp.2) := rfl

/-- Lift a contravariant topology section `Θ` on `S₁` to `(S₁.prod S₂).topologyFamily` via first
coordinate projection `Θ₁(i, j) := Θ_i ∘ π₁`. -/
def fstProdContraSection (Θ : contraProd S₁.topologyFamily) :
    contraProd (S₁.prod S₂).topologyFamily where
  val p :=
    ⟨(Θ.1 p.1).1.comp (BishopFun.fst (S₁.family.obj p.1) (S₂.family.obj p.2)),
      BishopTopology.comp_fst_mem_prod (S₂.topology p.2) (Θ.1 p.1).2⟩
  property _ _ hpq := BishopSpace.topologySet_equiv_iff.mpr <| BishopFun.ext fun x ↦
    DFunLike.congr_fun (BishopSpace.topologySet_equiv_iff.mp (Θ.2 hpq.1)) x.1

@[simp] lemma fstProdContraSection_apply (Θ : contraProd S₁.topologyFamily)
    (p : I.set.prod J.set) :
    ((S₁.fstProdContraSection S₂ Θ).1 p).1 =
      (Θ.1 p.1).1.comp (BishopFun.fst (S₁.family.obj p.1) (S₂.family.obj p.2)) := rfl

/-- Lift a contravariant topology section `Φ` on `S₂` to `(S₁.prod S₂).topologyFamily` via second
coordinate projection `Φ₂(i, j) := Φ_j ∘ π₂`. -/
def sndProdContraSection (Φ : contraProd S₂.topologyFamily) :
    contraProd (S₁.prod S₂).topologyFamily where
  val p :=
    ⟨(Φ.1 p.2).1.comp (BishopFun.snd (S₁.family.obj p.1) (S₂.family.obj p.2)),
      BishopTopology.comp_snd_mem_prod (S₁.topology p.1) (Φ.1 p.2).2⟩
  property _ _ hpq := BishopSpace.topologySet_equiv_iff.mpr <| BishopFun.ext fun x ↦
    DFunLike.congr_fun (BishopSpace.topologySet_equiv_iff.mp (Φ.2 hpq.2)) x.2

@[simp] lemma sndProdContraSection_apply (Φ : contraProd S₂.topologyFamily)
    (p : I.set.prod J.set) :
    ((S₁.sndProdContraSection S₂ Φ).1 p).1 =
      (Φ.1 p.2).1.comp (BishopFun.snd (S₁.family.obj p.1) (S₂.family.obj p.2)) := rfl

/-- Underlying Bishop function from `directSum (S₁.prod S₂).family` into
`S₁.directLimitSet.prod S₂.directLimitSet` sending `((i, j), (x, y))` to
`(eql₀(i, x), eql₀(j, y))`. -/
def prodDirectSumFun :
    BishopFun (directSum (S₁.prod S₂).family) (S₁.directLimitSet.prod S₂.directLimitSet) where
  toFun r := (S₁.directLimitQuot ⟨r.1.1, r.2.1⟩, S₂.directLimitQuot ⟨r.1.2, r.2.2⟩)
  map_rel' _ _ hrs := by
    obtain ⟨⟨k, l⟩, hr, hs, hxy⟩ := hrs
    exact ⟨S₁.directLimitQuot_equiv_iff.mpr ⟨k, hr.1, hs.1, hxy.1⟩,
      S₂.directLimitQuot_equiv_iff.mpr ⟨l, hr.2, hs.2, hxy.2⟩⟩

/-- Canonical Bishop function `θ : (S₁.prod S₂).directLimitSet →
S₁.directLimitSet.prod S₂.directLimitSet` sending `eql₀((i, j), (x, y))` to
`(eql₀(i, x), eql₀(j, y))`. -/
def prodDirectLimitFun :
    BishopFun (S₁.prod S₂).directLimitSet (S₁.directLimitSet.prod S₂.directLimitSet) :=
  eqlFun (S₁.prodDirectSumFun S₂)

/-- Evaluation of `prodDirectLimitFun` on quotient elements of `S₁.prod S₂`. -/
lemma prodDirectLimitFun_quot_apply (r : directSum (S₁.prod S₂).family) :
    S₁.prodDirectLimitFun S₂ ((S₁.prod S₂).directLimitQuot r) =
      (S₁.directLimitQuot ⟨r.1.1, r.2.1⟩, S₂.directLimitQuot ⟨r.1.2, r.2.2⟩) := rfl

/-- Pulling back `(S₁.directLimitSectionFun Θ) ∘ π₁` along `prodDirectLimitFun` yields the
descended section function of `S₁.fstProdContraSection S₂ Θ`. -/
@[simp] theorem directLimitSectionFun_fstProdContraSection
    (Θ : contraProd S₁.topologyFamily) :
    (S₁.prod S₂).directLimitSectionFun (S₁.fstProdContraSection S₂ Θ) =
      ((S₁.directLimitSectionFun Θ).comp
        (BishopFun.fst S₁.directLimitSet S₂.directLimitSet)).comp
          (S₁.prodDirectLimitFun S₂) := rfl

/-- Pulling back `(S₂.directLimitSectionFun Φ) ∘ π₂` along `prodDirectLimitFun` yields the
descended section function of `S₁.sndProdContraSection S₂ Φ`. -/
@[simp] theorem directLimitSectionFun_sndProdContraSection
    (Φ : contraProd S₂.topologyFamily) :
    (S₁.prod S₂).directLimitSectionFun (S₁.sndProdContraSection S₂ Φ) =
      ((S₂.directLimitSectionFun Φ).comp
        (BishopFun.snd S₁.directLimitSet S₂.directLimitSet)).comp
          (S₁.prodDirectLimitFun S₂) := rfl

/-- Canonical Bishop morphism
`θ : (S₁.prod S₂).directLimitSpace → S₁.directLimitSpace.prod S₂.directLimitSpace` sending
`eql₀((i, j), (x, y))` to `(eql₀(i, x), eql₀(j, y))`, proved continuous via subbase `∨`-lifting
with `fstProdContraSection` and `sndProdContraSection`. -/
def prodDirectLimitHom :
    BishopHom (S₁.prod S₂).directLimitSpace (S₁.directLimitSpace.prod S₂.directLimitSpace) where
  toFun := S₁.prodDirectLimitFun S₂
  pullback_mem' {h} hh := by
    let F₀ : Set (BishopFun S₁.directLimitSet BishopSet.real) :=
      {g | ∃ Θ : contraProd S₁.topologyFamily, g = S₁.directLimitSectionFun Θ}
    let G₀ : Set (BishopFun S₂.directLimitSet BishopSet.real) :=
      {g | ∃ Φ : contraProd S₂.topologyFamily, g = S₂.directLimitSectionFun Φ}
    have hprod : (S₁.directLimitSpace.prod S₂.directLimitSpace).topology =
        BishopTopology.bishopClosure
          ({f | ∃ u ∈ F₀, f = u.comp (BishopFun.fst S₁.directLimitSet S₂.directLimitSet)} ∪
            {f | ∃ v ∈ G₀, f = v.comp (BishopFun.snd S₁.directLimitSet S₂.directLimitSet)}) := by
      rw [BishopSpace.prod_topology, directLimitSpace_topology, directLimitSpace_topology,
        S₁.directLimitTopology_def, S₂.directLimitTopology_def,
        BishopTopology.prod_bishopClosure]
    rw [hprod] at hh
    refine (bishopHom_vee_lifting (S₁.prod S₂).directLimitSpace _
      (S₁.prodDirectLimitFun S₂)).mpr ?_ h hh
    rintro _ (⟨_, ⟨Θ, rfl⟩, rfl⟩ | ⟨_, ⟨Φ, rfl⟩, rfl⟩)
    · exact (S₁.prod S₂).directLimitSectionFun_mem_directLimitTopology
        (S₁.fstProdContraSection S₂ Θ)
    · exact (S₁.prod S₂).directLimitSectionFun_mem_directLimitTopology
        (S₁.sndProdContraSection S₂ Φ)

@[simp] lemma prodDirectLimitHom_toFun :
    (S₁.prodDirectLimitHom S₂).toFun = S₁.prodDirectLimitFun S₂ := rfl
/-- Evaluation of `prodDirectLimitHom` on quotient elements of `S₁.prod S₂`. -/
lemma prodDirectLimitHom_quot_apply (r : directSum (S₁.prod S₂).family) :
    S₁.prodDirectLimitHom S₂ ((S₁.prod S₂).directLimitQuot r) =
      (S₁.directLimitQuot ⟨r.1.1, r.2.1⟩, S₂.directLimitQuot ⟨r.1.2, r.2.2⟩) := rfl
@[simp] lemma prodDirectLimitHom_comp_inclHom (p : I.set.prod J.set) :
    (S₁.prodDirectLimitHom S₂).comp ((S₁.prod S₂).directLimitInclHom p) =
      BishopSpace.prodMapHom (S₁.directLimitInclHom p.1) (S₂.directLimitInclHom p.2) := rfl

/-- `S₁.prodDirectLimitHom S₂` is a Bishop embedding. -/
theorem isEmbedding_prodDirectLimitHom : (S₁.prodDirectLimitHom S₂).toFun.IsEmbedding := by
  intro z₁ z₂ hz
  obtain ⟨k, hk₁, hk₂, hkx⟩ := S₁.directLimitPoint_equiv_iff.mp hz.1
  obtain ⟨l, hl₁, hl₂, hly⟩ := S₂.directLimitPoint_equiv_iff.mp hz.2
  exact (S₁.prod S₂).directLimitPoint_equiv_iff.mpr ⟨(k, l), ⟨hk₁, hl₁⟩, ⟨hk₂, hl₂⟩, ⟨hkx, hly⟩⟩

/-- `S₁.prodDirectLimitHom S₂` is surjective onto `S₁.directLimitSet.prod S₂.directLimitSet`. -/
theorem isSurjective_prodDirectLimitHom : (S₁.prodDirectLimitHom S₂).toFun.IsSurjective :=
  fun p ↦ ⟨(S₁.prod S₂).directLimitQuot ⟨(p.1.val.1, p.2.val.1), (p.1.val.2, p.2.val.2)⟩,
    ⟨Setoid.refl p.1, Setoid.refl p.2⟩⟩

/-- Set-level inverse Bishop function from `S₁.directLimitSet.prod S₂.directLimitSet` to
`(S₁.prod S₂).directLimitSet`. -/
def prodDirectLimitInvFun :
    BishopFun (S₁.directLimitSet.prod S₂.directLimitSet) (S₁.prod S₂).directLimitSet where
  toFun p := (S₁.prod S₂).directLimitQuot ⟨(p.1.val.1, p.2.val.1), (p.1.val.2, p.2.val.2)⟩
  map_rel' _ _ hpq := by
    obtain ⟨k, hk₁, hk₂, hkx⟩ := S₁.directLimitPoint_equiv_iff.mp hpq.1
    obtain ⟨l, hl₁, hl₂, hly⟩ := S₂.directLimitPoint_equiv_iff.mp hpq.2
    exact (S₁.prod S₂).directLimitQuot_equiv_iff.mpr ⟨(k, l), ⟨hk₁, hl₁⟩, ⟨hk₂, hl₂⟩, ⟨hkx, hly⟩⟩

/-- Bundled set-level `BishopEquiv` between `(S₁.prod S₂).directLimitSet` and
`S₁.directLimitSet.prod S₂.directLimitSet` whose forward map is
`(S₁.prodDirectLimitHom S₂).toFun`. -/
def prodDirectLimitSetEquiv :
    BishopEquiv (S₁.prod S₂).directLimitSet (S₁.directLimitSet.prod S₂.directLimitSet) where
  toFun := (S₁.prodDirectLimitHom S₂).toFun
  invFun := S₁.prodDirectLimitInvFun S₂
  left_inv z := Setoid.refl z
  right_inv p := ⟨Setoid.refl p.1, Setoid.refl p.2⟩

@[simp] lemma prodDirectLimitSetEquiv_toFun :
    (S₁.prodDirectLimitSetEquiv S₂).toFun = (S₁.prodDirectLimitHom S₂).toFun := rfl

/-- Existence of a bijective (embedding and surjective) Bishop morphism from
`(S₁.prod S₂).directLimitSpace` onto `S₁.directLimitSpace.prod S₂.directLimitSpace`. -/
theorem exists_bijective_prodDirectLimitHom :
    ∃ θ : BishopHom (S₁.prod S₂).directLimitSpace (S₁.directLimitSpace.prod S₂.directLimitSpace),
      θ.toFun.IsEmbedding ∧ θ.toFun.IsSurjective :=
  ⟨S₁.prodDirectLimitHom S₂,
    S₁.isEmbedding_prodDirectLimitHom S₂,
    S₁.isSurjective_prodDirectLimitHom S₂⟩

/-- Existence of a bijective Bishop morphism from `(S₁.prod S₂).directLimitSpace` onto
`S₁.directLimitSpace.prod S₂.directLimitSpace`, witnessed both by a set-level `BishopEquiv` and by
embedding plus surjectivity of the underlying Bishop function. -/
theorem exists_bijective_prodDirectLimitHom_equiv :
    ∃ (θ : BishopHom (S₁.prod S₂).directLimitSpace
        (S₁.directLimitSpace.prod S₂.directLimitSpace))
      (e : BishopEquiv (S₁.prod S₂).directLimitSet
        (S₁.directLimitSet.prod S₂.directLimitSet)),
      e.toFun = θ.toFun ∧ θ.toFun.IsEmbedding ∧ θ.toFun.IsSurjective :=
  ⟨S₁.prodDirectLimitHom S₂, S₁.prodDirectLimitSetEquiv S₂, rfl,
    S₁.isEmbedding_prodDirectLimitHom S₂, S₁.isSurjective_prodDirectLimitHom S₂⟩
end BishopDirectSpectrum
end ProductDirectSpectra

/-! ### Concrete Non-Degenerate Cofinality and Product Witnesses -/

section ConcreteWitnesses
/-- Restricting `natShiftDirectSpectrum` to the cofinal subset `evenNatCofinal` of even natural
numbers yields a Bishop-isomorphic direct limit space. -/
theorem natShiftDirectSpectrum_even_cofinal_iso :
    (natShiftDirectSpectrum.reIndexCofinal evenNatCofinal).directLimitSpace.Iso
      natShiftDirectSpectrum.directLimitSpace :=
  natShiftDirectSpectrum.cofinal_directLimit_iso evenNatCofinal

/-- Restricting the product shift spectrum `natShiftDirectSpectrum.prod natShiftDirectSpectrum` to
the product cofinal subset `evenNatCofinal.prod evenNatCofinal` preserves its direct limit up to
Bishop isomorphism. -/
theorem natShiftProd_evenCofinalProd_iso :
    ((natShiftDirectSpectrum.prod natShiftDirectSpectrum).reIndexCofinal
      (evenNatCofinal.prod evenNatCofinal)).directLimitSpace.Iso
      (natShiftDirectSpectrum.prod natShiftDirectSpectrum).directLimitSpace :=
  (natShiftDirectSpectrum.prod natShiftDirectSpectrum).cofinal_directLimit_iso
    (evenNatCofinal.prod evenNatCofinal)

/-- Concrete evaluation witness for `natShiftDirectSpectrum.prodDirectLimitHom`: it separates
inequivalent elements from distinct index pairs `(0, 1)` and `(1, 0)` while identifying
transport-related elements across `(0, 1)` and `(1, 2)`. -/
theorem natShiftDirectSpectrum_prodDirectLimitHom_witness :
    let P := natShiftDirectSpectrum.prod natShiftDirectSpectrum
    let θ := natShiftDirectSpectrum.prodDirectLimitHom natShiftDirectSpectrum
    let r₀ := P.directLimitIncl ((0 : ℕ), (1 : ℕ)) ((0 : ℝ), (0 : ℝ))
    let r₁ := P.directLimitIncl ((1 : ℕ), (0 : ℕ)) ((2 : ℝ), (0 : ℝ))
    let r₂ := P.directLimitIncl ((1 : ℕ), (2 : ℕ)) ((1 : ℝ), (1 : ℝ))
    ¬ (θ r₀ ≈ θ r₁) ∧ θ r₀ ≈ θ r₂ := by
  refine ⟨?_, ?_⟩
  · intro h01
    have heval := BishopSet.real_equiv_iff.mp
      ((natShiftDirectSpectrum.directLimitSectionFun natShiftContraSection).map_rel h01.1)
    change (0 : ℝ) + -((0 : ℕ) : ℝ) = (2 : ℝ) + -((1 : ℕ) : ℝ) at heval
    norm_num at heval
  · refine ⟨natShiftDirectSpectrum.directLimitQuot_equiv_iff.mpr
      ⟨(1 : ℕ), Nat.zero_le 1, Nat.le_refl 1, BishopSet.real_equiv_iff.mpr ?_⟩,
      natShiftDirectSpectrum.directLimitQuot_equiv_iff.mpr
      ⟨(2 : ℕ), Nat.le_succ 1, Nat.le_refl 2, BishopSet.real_equiv_iff.mpr ?_⟩⟩
    · change (0 : ℝ) + (((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) =
        (1 : ℝ) + (((1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ))
      norm_num
    · change (0 : ℝ) + (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) =
        (1 : ℝ) + (((2 : ℕ) : ℝ) - ((2 : ℕ) : ℝ))
      norm_num
end ConcreteWitnesses

end Papers.arxiv_1907_03273
