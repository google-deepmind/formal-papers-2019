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
# Duality Between Direct and Inverse Limits of Bishop Spaces

Formalization of Section 11 of Iosif Petrakis, "Direct spectra of Bishop spaces and their limits"
(`arXiv:1907.03273v4`, LMCS 17(2:4), 2021) — duality between direct and inverse limits of Bishop
spaces via pointwise exponential Bishop spaces — under standard Lean axioms.

## Main declarations

- `precompExpHomAt`, `postcompExpHomAt`, `precompExpHom`, `postcompExpHom`: precomposition (`λ^+`)
  and postcomposition (`μ^-`) morphisms on pointwise exponential Bishop spaces, together with
  their curried higher-order exponential morphisms.
- `BishopDirectSpectrum.expInto`, `BishopDirectSpectrum.expFrom`, `BishopContraSpectrum.expInto`,
  `BishopContraSpectrum.expFrom`: exponential spectra turning covariant spectra into contravariant
  ones (`S(Λ^≼) → F`) and covariant ones (`F → S(Λ^≼)`), and contravariant spectra into covariant
  ones (`S(Λ^≽) → F`) and contravariant ones (`F → S(Λ^≽)`).
- `BishopDirectSpectrum.dualityExpIntoForward`, `BishopDirectSpectrum.dualityExpIntoBackward`,
  `BishopDirectSpectrum.dualityExpIntoIso`, `BishopDirectSpectrum.duality_expInto_iso`: the first
  duality isomorphism `lim_← (F_i → F) ≃ ((lim_→ F_i) → F)`.
- `BishopContraSpectrum.converseDualHom`, `BishopContraSpectrum.isEmbedding_converseDualHom`,
  `BishopContraSpectrum.exists_converseDualHom`: canonical morphism `lim_→ (F_i → F) →
  ((lim_← F_i) → F)` and its embedding property under fiberwise projection surjectivity.
- `BishopContraSpectrum.dualityExpFromForward`, `BishopContraSpectrum.dualityExpFromBackward`,
  `BishopContraSpectrum.dualityExpFromIso`, `BishopContraSpectrum.duality_expFrom_iso`: the second
  duality isomorphism `lim_← (F → F_i) ≃ (F → lim_← F_i)`.
- `BishopDirectSpectrum.converseDualFromHom`, `BishopDirectSpectrum.exists_converseDualFromHom`:
  canonical morphism `lim_→ (F → F_i) → (F → lim_→ F_i)`.
- `natShiftDirectSpectrum_duality_expInto_iso`, `natShiftContraSpectrum_fiber_surjective`,
  `natShiftContraSpectrum_duality_expFrom_iso`,
  `natShiftContraSpectrum_isEmbedding_converseDualHom`: intended-domain instantiations on
  `natShiftDirectSpectrum` and `natShiftContraSpectrum`.

## Source correspondence

`arXiv:1907.03273v4` (`submission.tex`), Section 11: Propositions 11.1–11.2, Theorem 11.3,
Proposition 11.4, Theorem 11.5, and Proposition 11.6.
-/
@[expose] public section
namespace Papers.arxiv_1907_03273

open PaperLib.Topology

/-! ### Precomposition and Postcomposition Morphisms on Exponential Bishop Spaces -/

section ExponentialComposition
universe u v w

/-- Underlying Bishop function of `λ^+ : Mor(H, F) → Mor(G, F)` sending `φ` to `φ.comp lam`. -/
def precompExpFunAt (F : BishopSpace.{u}) {G : BishopSpace.{v}} {H : BishopSpace.{w}}
    (lam : BishopHom G H) :
    BishopFun (BishopHom.spaceSet H F) (BishopHom.spaceSet G F) where
  toFun φ := φ.comp lam
  map_rel' _ _ hφ y := hφ (lam y)
@[simp] lemma precompExpFunAt_apply (F : BishopSpace.{u}) {G : BishopSpace.{v}}
    {H : BishopSpace.{w}} (lam : BishopHom G H) (φ : BishopHom H F) :
    precompExpFunAt F lam φ = φ.comp lam := rfl

/-- Precomposition Bishop morphism `λ^+ : H.exp F → G.exp F` sending `φ` to `φ.comp lam`. -/
def precompExpHomAt (F : BishopSpace.{u}) {G : BishopSpace.{v}} {H : BishopSpace.{w}}
    (lam : BishopHom G H) : BishopHom (H.exp F) (G.exp F) :=
  ⟨precompExpFunAt F lam, fun _ hg ↦
    (bishopHom_vee_lifting (H.exp F) _ (precompExpFunAt F lam)).mpr
      (by rintro _ ⟨y, f, hf, rfl⟩; exact BishopTopology.evalReal_mem_exp H (lam y) hf) _ hg⟩
@[simp] lemma precompExpHomAt_toFun (F : BishopSpace.{u}) {G : BishopSpace.{v}}
    {H : BishopSpace.{w}} (lam : BishopHom G H) :
    (precompExpHomAt F lam).toFun = precompExpFunAt F lam := rfl
@[simp] lemma precompExpHomAt_apply (F : BishopSpace.{u}) {G : BishopSpace.{v}}
    {H : BishopSpace.{w}} (lam : BishopHom G H) (φ : BishopHom H F) :
    precompExpHomAt F lam φ = φ.comp lam := rfl

/-- Underlying Bishop function of `μ^- : Mor(F, H) → Mor(F, G)` sending `θ` to `mu.comp θ`. -/
def postcompExpFunAt (F : BishopSpace.{u}) {G : BishopSpace.{v}} {H : BishopSpace.{w}}
    (mu : BishopHom H G) :
    BishopFun (BishopHom.spaceSet F H) (BishopHom.spaceSet F G) where
  toFun θ := mu.comp θ
  map_rel' _ _ hθ x := mu.map_rel (hθ x)
@[simp] lemma postcompExpFunAt_apply (F : BishopSpace.{u}) {G : BishopSpace.{v}}
    {H : BishopSpace.{w}} (mu : BishopHom H G) (θ : BishopHom F H) :
    postcompExpFunAt F mu θ = mu.comp θ := rfl

/-- Postcomposition Bishop morphism `μ^- : F.exp H → F.exp G` sending `θ` to `mu.comp θ`. -/
def postcompExpHomAt (F : BishopSpace.{u}) {G : BishopSpace.{v}} {H : BishopSpace.{w}}
    (mu : BishopHom H G) : BishopHom (F.exp H) (F.exp G) :=
  ⟨postcompExpFunAt F mu, fun _ hg ↦
    (bishopHom_vee_lifting (F.exp H) _ (postcompExpFunAt F mu)).mpr
      (by
        rintro _ ⟨x, g, hgF, rfl⟩
        exact BishopTopology.evalReal_mem_exp F x (mu.pullback_mem hgF)) _ hg⟩
@[simp] lemma postcompExpHomAt_toFun (F : BishopSpace.{u}) {G : BishopSpace.{v}}
    {H : BishopSpace.{w}} (mu : BishopHom H G) :
    (postcompExpHomAt F mu).toFun = postcompExpFunAt F mu := rfl
@[simp] lemma postcompExpHomAt_apply (F : BishopSpace.{u}) {G : BishopSpace.{v}}
    {H : BishopSpace.{w}} (mu : BishopHom H G) (θ : BishopHom F H) :
    postcompExpHomAt F mu θ = mu.comp θ := rfl

/-- Underlying Bishop function of the curried precomposition map `λ ↦ λ^+`. -/
def precompExpFun (F : BishopSpace.{u}) (G : BishopSpace.{v}) (H : BishopSpace.{w}) :
    BishopFun (BishopHom.spaceSet G H) (BishopHom.spaceSet (H.exp F) (G.exp F)) where
  toFun lam := precompExpHomAt F lam
  map_rel' _ _ hlam φ y := φ.map_rel (hlam y)
@[simp] lemma precompExpFun_apply (F : BishopSpace.{u}) (G : BishopSpace.{v})
    (H : BishopSpace.{w}) (lam : BishopHom G H) :
    precompExpFun F G H lam = precompExpHomAt F lam := rfl

/-- Curried higher-order precomposition Bishop morphism
`^+ : G.exp H → (H.exp F).exp (G.exp F)` sending `lam` to `precompExpHomAt F lam`. -/
def precompExpHom (F : BishopSpace.{u}) (G : BishopSpace.{v}) (H : BishopSpace.{w}) :
    BishopHom (G.exp H) ((H.exp F).exp (G.exp F)) where
  toFun := precompExpFun F G H
  pullback_mem' {k} hk := by
    have hk' : k ∈ BishopTopology.bishopClosure
        {Φ | ∃ φ : (H.exp F).set, ∃ g₀ ∈
          {ψ | ∃ y : G.set, ∃ f ∈ F.topology, ψ = BishopHom.evalReal G F y f},
          Φ = BishopHom.evalReal (H.exp F) (G.exp F) φ g₀} :=
      (BishopTopology.exp_bishopClosure (H.exp F)
        {ψ | ∃ y : G.set, ∃ f ∈ F.topology, ψ = BishopHom.evalReal G F y f}) ▸ hk
    refine (bishopHom_vee_lifting (G.exp H) _ (precompExpFun F G H)).mpr ?_ k hk'
    rintro _ ⟨φ, _, ⟨y, f, hf, rfl⟩, rfl⟩
    exact BishopTopology.evalReal_mem_exp G y (φ.pullback_mem hf)
@[simp] lemma precompExpHom_toFun (F : BishopSpace.{u}) (G : BishopSpace.{v})
    (H : BishopSpace.{w}) : (precompExpHom F G H).toFun = precompExpFun F G H := rfl
@[simp] lemma precompExpHom_apply (F : BishopSpace.{u}) (G : BishopSpace.{v})
    (H : BishopSpace.{w}) (lam : BishopHom G H) :
    precompExpHom F G H lam = precompExpHomAt F lam := rfl

/-- Underlying Bishop function of the curried postcomposition map `μ ↦ μ^-`. -/
def postcompExpFun (F : BishopSpace.{u}) (G : BishopSpace.{v}) (H : BishopSpace.{w}) :
    BishopFun (BishopHom.spaceSet H G) (BishopHom.spaceSet (F.exp H) (F.exp G)) where
  toFun mu := postcompExpHomAt F mu
  map_rel' _ _ hmu θ x := hmu (θ x)
@[simp] lemma postcompExpFun_apply (F : BishopSpace.{u}) (G : BishopSpace.{v})
    (H : BishopSpace.{w}) (mu : BishopHom H G) :
    postcompExpFun F G H mu = postcompExpHomAt F mu := rfl

/-- Curried higher-order postcomposition Bishop morphism
`^- : H.exp G → (F.exp H).exp (F.exp G)` sending `mu` to `postcompExpHomAt F mu`. -/
def postcompExpHom (F : BishopSpace.{u}) (G : BishopSpace.{v}) (H : BishopSpace.{w}) :
    BishopHom (H.exp G) ((F.exp H).exp (F.exp G)) where
  toFun := postcompExpFun F G H
  pullback_mem' {k} hk := by
    have hk' : k ∈ BishopTopology.bishopClosure
        {Φ | ∃ θ : (F.exp H).set, ∃ g₀ ∈
          {ψ | ∃ x : F.set, ∃ g ∈ G.topology, ψ = BishopHom.evalReal F G x g},
          Φ = BishopHom.evalReal (F.exp H) (F.exp G) θ g₀} :=
      (BishopTopology.exp_bishopClosure (F.exp H)
        {ψ | ∃ x : F.set, ∃ g ∈ G.topology, ψ = BishopHom.evalReal F G x g}) ▸ hk
    refine (bishopHom_vee_lifting (H.exp G) _ (postcompExpFun F G H)).mpr ?_ k hk'
    rintro _ ⟨θ, _, ⟨x, g, hg, rfl⟩, rfl⟩
    exact BishopTopology.evalReal_mem_exp H (θ x) hg
@[simp] lemma postcompExpHom_toFun (F : BishopSpace.{u}) (G : BishopSpace.{v})
    (H : BishopSpace.{w}) : (postcompExpHom F G H).toFun = postcompExpFun F G H := rfl
@[simp] lemma postcompExpHom_apply (F : BishopSpace.{u}) (G : BishopSpace.{v})
    (H : BishopSpace.{w}) (mu : BishopHom H G) :
    postcompExpHom F G H mu = postcompExpHomAt F mu := rfl
end ExponentialComposition

/-! ### Exponential Covariant and Contravariant Direct Spectra -/

section ExponentialSpectra
universe u v w

namespace BishopDirectSpectrum
variable {I : BishopDirectedSet.{u}} (S : BishopDirectSpectrum.{v, u} I) (F : BishopSpace.{w})

/-- Contravariant direct family `(Mor(S.space i, F))_{i ∈ I}` with precomposition transport. -/
def expIntoFamily : ContraBishopFamily.{max v w, u} I where
  obj i := BishopHom.spaceSet (S.space i) F
  transport _ _ hij := precompExpFunAt F (S.transportHom hij)
  transport_id i hii φ x := φ.map_rel (S.family.transport_id i hii x)
  transport_comp hij hjk hik φ x := φ.map_rel (S.family.transport_comp hij hjk hik x)
@[simp] lemma expIntoFamily_obj (i : I.set) :
    (S.expIntoFamily F).obj i = BishopHom.spaceSet (S.space i) F := rfl

/-- Contravariant exponential spectrum `S(Λ^≼) → F` with fibers `(S.space i).exp F` and
transport `precompExpHomAt F (S.transportHom h)`. -/
def expInto : BishopContraSpectrum.{max v w, u} I where
  family := S.expIntoFamily F
  topology i := BishopTopology.exp (S.space i) F
  transport_pullback_mem _ _ hij _ hf := (precompExpHomAt F (S.transportHom hij)).pullback_mem hf
lemma expInto_family : (S.expInto F).family = S.expIntoFamily F := rfl
@[simp] lemma expInto_space (i : I.set) : (S.expInto F).space i = (S.space i).exp F := rfl
@[simp] lemma expInto_transportHom {i j : I.set} (h : I.le i j) :
    (S.expInto F).transportHom h = precompExpHomAt F (S.transportHom h) := rfl

/-- Covariant direct family `(Mor(F, S.space i))_{i ∈ I}` with postcomposition transport. -/
def expFromFamily : DirectBishopFamily.{max v w, u} I where
  obj i := BishopHom.spaceSet F (S.space i)
  transport _ _ hij := postcompExpFunAt F (S.transportHom hij)
  transport_id i hii θ x := S.family.transport_id i hii (θ x)
  transport_comp hij hjk hik θ x := S.family.transport_comp hij hjk hik (θ x)
@[simp] lemma expFromFamily_obj (i : I.set) :
    (S.expFromFamily F).obj i = BishopHom.spaceSet F (S.space i) := rfl

/-- Covariant exponential spectrum `F → S(Λ^≼)` with fibers `F.exp (S.space i)` and
transport `postcompExpHomAt F (S.transportHom h)`. -/
def expFrom : BishopDirectSpectrum.{max v w, u} I where
  family := S.expFromFamily F
  topology i := BishopTopology.exp F (S.space i)
  transport_pullback_mem _ _ hij _ hf := (postcompExpHomAt F (S.transportHom hij)).pullback_mem hf
lemma expFrom_family : (S.expFrom F).family = S.expFromFamily F := rfl
@[simp] lemma expFrom_space (i : I.set) : (S.expFrom F).space i = F.exp (S.space i) := rfl
@[simp] lemma expFrom_transportHom {i j : I.set} (h : I.le i j) :
    (S.expFrom F).transportHom h = postcompExpHomAt F (S.transportHom h) := rfl
end BishopDirectSpectrum

namespace BishopContraSpectrum
variable {I : BishopDirectedSet.{u}} (S : BishopContraSpectrum.{v, u} I) (F : BishopSpace.{w})

/-- Covariant direct family `(Mor(S.space i, F))_{i ∈ I}` associated to a contravariant spectrum
`S`, with precomposition transport along `S.transportHom h`. -/
def expIntoFamily : DirectBishopFamily.{max v w, u} I where
  obj i := BishopHom.spaceSet (S.space i) F
  transport _ _ hij := precompExpFunAt F (S.transportHom hij)
  transport_id i hii φ x := φ.map_rel (S.family.transport_id i hii x)
  transport_comp hij hjk hik φ x := φ.map_rel (S.family.transport_comp hij hjk hik x)
@[simp] lemma expIntoFamily_obj (i : I.set) :
    (S.expIntoFamily F).obj i = BishopHom.spaceSet (S.space i) F := rfl

/-- Covariant exponential spectrum `S(Λ^≽) → F` with fibers `(S.space i).exp F` and
transport `precompExpHomAt F (S.transportHom h)`. -/
def expInto : BishopDirectSpectrum.{max v w, u} I where
  family := S.expIntoFamily F
  topology i := BishopTopology.exp (S.space i) F
  transport_pullback_mem _ _ hij _ hf := (precompExpHomAt F (S.transportHom hij)).pullback_mem hf
lemma expInto_family : (S.expInto F).family = S.expIntoFamily F := rfl
@[simp] lemma expInto_space (i : I.set) : (S.expInto F).space i = (S.space i).exp F := rfl
@[simp] lemma expInto_transportHom {i j : I.set} (h : I.le i j) :
    (S.expInto F).transportHom h = precompExpHomAt F (S.transportHom h) := rfl

/-- Contravariant direct family `(Mor(F, S.space i))_{i ∈ I}` associated to a contravariant
spectrum `S`, with postcomposition transport along `S.transportHom h`. -/
def expFromFamily : ContraBishopFamily.{max v w, u} I where
  obj i := BishopHom.spaceSet F (S.space i)
  transport _ _ hij := postcompExpFunAt F (S.transportHom hij)
  transport_id i hii θ x := S.family.transport_id i hii (θ x)
  transport_comp hij hjk hik θ x := S.family.transport_comp hij hjk hik (θ x)
@[simp] lemma expFromFamily_obj (i : I.set) :
    (S.expFromFamily F).obj i = BishopHom.spaceSet F (S.space i) := rfl

/-- Contravariant exponential spectrum `F → S(Λ^≽)` with fibers `F.exp (S.space i)` and
transport `postcompExpHomAt F (S.transportHom h)`. -/
def expFrom : BishopContraSpectrum.{max v w, u} I where
  family := S.expFromFamily F
  topology i := BishopTopology.exp F (S.space i)
  transport_pullback_mem _ _ hij _ hf := (postcompExpHomAt F (S.transportHom hij)).pullback_mem hf
lemma expFrom_family : (S.expFrom F).family = S.expFromFamily F := rfl
@[simp] lemma expFrom_space (i : I.set) : (S.expFrom F).space i = F.exp (S.space i) := rfl
@[simp] lemma expFrom_transportHom {i j : I.set} (h : I.le i j) :
    (S.expFrom F).transportHom h = postcompExpHomAt F (S.transportHom h) := rfl
end BishopContraSpectrum
end ExponentialSpectra

/-! ### First Duality Principle: `lim_← (F_i → F) ≃ ((lim_→ F_i) → F)` -/

section FirstDuality
universe u v w

namespace BishopDirectSpectrum
variable {I : BishopDirectedSet.{u}} (S : BishopDirectSpectrum.{v, u} I) (F : BishopSpace.{w})

/-- Underlying Bishop function `θ : (S.expInto F).inverseLimitSet → Mor(S.directLimitSpace, F)`
sending a compatible family `H` to `S.directLimitDesc (fun i ↦ H.1 i) ...`. -/
def dualityExpIntoForwardFun :
    BishopFun (S.expInto F).inverseLimitSet (BishopHom.spaceSet S.directLimitSpace F) where
  toFun H := S.directLimitDesc (fun i ↦ H.1 i) (fun _ _ hij x ↦ Setoid.symm (H.2 hij x))
  map_rel' _ _ hHK p := hHK p.val.1 p.val.2
@[simp] lemma dualityExpIntoForwardFun_quot_apply (H : (S.expInto F).inverseLimitSet)
    (p : directSum S.family) :
    dualityExpIntoForwardFun S F H (S.directLimitQuot p) =
      BishopHom.toFun (H.1 p.1) p.2 := rfl

/-- The forward duality map `dualityExpIntoForwardFun S F` is a Bishop embedding. -/
theorem isEmbedding_dualityExpIntoForwardFun :
    (S.dualityExpIntoForwardFun F).IsEmbedding :=
  fun _ _ h i x ↦ h (S.directLimitIncl i x)

/-- Forward Bishop morphism `θ : (S.expInto F).inverseLimitSpace → S.directLimitSpace.exp F`
sending `H` to `eql₀(i, x) ↦ H_i(x)`. -/
def dualityExpIntoForward :
    BishopHom (S.expInto F).inverseLimitSpace (S.directLimitSpace.exp F) :=
  ⟨S.dualityExpIntoForwardFun F, fun _ hg ↦
    (bishopHom_vee_lifting (S.expInto F).inverseLimitSpace _
      (S.dualityExpIntoForwardFun F)).mpr
      (by
        rintro _ ⟨p, f, hf, rfl⟩
        exact (S.expInto F).comp_proj_mem_inverseLimitTopology p.val.1
          (BishopTopology.evalReal_mem_exp (S.space p.val.1) p.val.2 hf)) _ hg⟩
@[simp] lemma dualityExpIntoForward_toFun :
    (S.dualityExpIntoForward F).toFun = S.dualityExpIntoForwardFun F := rfl
@[simp] lemma dualityExpIntoForward_quot_apply (H : (S.expInto F).inverseLimitSet)
    (p : directSum S.family) :
    S.dualityExpIntoForward F H (S.directLimitQuot p) =
      BishopHom.toFun (H.1 p.1) p.2 := rfl

/-- Underlying Bishop function `φ : Mor(S.directLimitSpace, F) → (S.expInto F).inverseLimitSet`
sending `h` to `i ↦ h.comp (S.directLimitInclHom i)`. -/
def dualityExpIntoBackwardFun :
    BishopFun (BishopHom.spaceSet S.directLimitSpace F) (S.expInto F).inverseLimitSet where
  toFun h := ⟨fun i ↦ h.comp (S.directLimitInclHom i),
    fun _ _ hij x ↦ h.map_rel (Setoid.symm (S.directLimitInclHom_comp_transportHom hij x))⟩
  map_rel' _ _ hh i x := hh (S.directLimitIncl i x)
@[simp] lemma dualityExpIntoBackwardFun_apply_val (h : BishopHom S.directLimitSpace F)
    (i : I.set) : (S.dualityExpIntoBackwardFun F h).1 i = h.comp (S.directLimitInclHom i) := rfl

/-- Inverse Bishop morphism `φ : S.directLimitSpace.exp F → (S.expInto F).inverseLimitSpace`
sending `h` to `i ↦ h ∘ eql_i`. -/
def dualityExpIntoBackward :
    BishopHom (S.directLimitSpace.exp F) (S.expInto F).inverseLimitSpace where
  toFun := S.dualityExpIntoBackwardFun F
  pullback_mem' {k} hk := by
    let F₀ : ∀ i : I.set, Set (BishopFun ((S.expInto F).family.obj i) BishopSet.real) :=
      fun i ↦ {ψ | ∃ x : S.family.obj i, ∃ f ∈ F.topology,
        ψ = BishopHom.evalReal (S.space i) F x f}
    have htop := (S.expInto F).inverseLimitTopology_bishopClosure F₀
      fun i ↦ BishopTopology.exp_def (S.space i) F
    rw [BishopContraSpectrum.inverseLimitSpace_topology, htop] at hk
    refine (bishopHom_vee_lifting (S.directLimitSpace.exp F) _
      (S.dualityExpIntoBackwardFun F)).mpr ?_ k hk
    rintro _ ⟨i, _, ⟨x, f, hf, rfl⟩, rfl⟩
    exact BishopTopology.evalReal_mem_exp S.directLimitSpace (S.directLimitIncl i x) hf
@[simp] lemma dualityExpIntoBackward_toFun :
    (S.dualityExpIntoBackward F).toFun = S.dualityExpIntoBackwardFun F := rfl
@[simp] lemma dualityExpIntoBackward_apply_val (h : BishopHom S.directLimitSpace F) (i : I.set) :
    (S.dualityExpIntoBackward F h).1 i = h.comp (S.directLimitInclHom i) := rfl

/-- Explicit Bishop isomorphism `lim_← (S.space i → F) ≃ (S.directLimitSpace → F)` witnessing
the first duality principle. -/
def dualityExpIntoIso :
    BishopIso (S.expInto F).inverseLimitSpace (S.directLimitSpace.exp F) where
  toHom := S.dualityExpIntoForward F
  invHom := S.dualityExpIntoBackward F
  left_inv H i x := Setoid.refl (BishopHom.toFun (H.1 i) x)
  right_inv h p := Setoid.refl (h p)
@[simp] lemma dualityExpIntoIso_toHom :
    (S.dualityExpIntoIso F).toHom = S.dualityExpIntoForward F := rfl
@[simp] lemma dualityExpIntoIso_invHom :
    (S.dualityExpIntoIso F).invHom = S.dualityExpIntoBackward F := rfl

/-- First duality principle: the inverse limit of `(S.space i).exp F` is Bishop-isomorphic to
`S.directLimitSpace.exp F`. -/
theorem duality_expInto_iso :
    (S.expInto F).inverseLimitSpace.Iso (S.directLimitSpace.exp F) := ⟨S.dualityExpIntoIso F⟩
end BishopDirectSpectrum
end FirstDuality

/-! ### Converse Dual Morphism `lim_→ (F_i → F) → ((lim_← F_i) → F)` -/

section ConverseFirstDuality
universe u v w

namespace BishopContraSpectrum
variable {I : BishopDirectedSet.{u}} (S : BishopContraSpectrum.{v, u} I) (F : BishopSpace.{w})

/-- Pre-quotient Bishop function on `directSum (S.expInto F).family` sending `⟨i, φ⟩` to
`φ.comp (S.inverseLimitProjHom i)`. -/
def converseDualSumFun :
    BishopFun (directSum (S.expInto F).family) (BishopHom.spaceSet S.inverseLimitSpace F) where
  toFun p := BishopHom.comp p.2 (S.inverseLimitProjHom p.1)
  map_rel' p q hpq Θ := by
    obtain ⟨k, hp, hq, hφ⟩ := hpq
    let φ₁ : BishopHom (S.space p.1) F := p.2
    let φ₂ : BishopHom (S.space q.1) F := q.2
    have step1 : φ₁ (Θ.1 p.1) ≈ φ₁ (S.family.transport hp (Θ.1 k)) := φ₁.map_rel (Θ.2 hp)
    have step2 : φ₁ (S.family.transport hp (Θ.1 k)) ≈ φ₂ (S.family.transport hq (Θ.1 k)) :=
      hφ (Θ.1 k)
    have step3 : φ₂ (S.family.transport hq (Θ.1 k)) ≈ φ₂ (Θ.1 q.1) :=
      φ₂.map_rel (Setoid.symm (Θ.2 hq))
    exact Setoid.trans step1 (Setoid.trans step2 step3)

/-- Underlying Bishop function of `converseDualHom` sending `eql₀(i, φ)` to
`φ.comp (S.inverseLimitProjHom i)`. -/
def converseDualFun :
    BishopFun (S.expInto F).directLimitSet (BishopHom.spaceSet S.inverseLimitSpace F) :=
  eqlFun (S.converseDualSumFun F)
@[simp] lemma converseDualFun_quot_apply (p : directSum (S.expInto F).family) :
    S.converseDualFun F ((S.expInto F).directLimitQuot p) =
      BishopHom.comp p.2 (S.inverseLimitProjHom p.1) := rfl

/-- Contravariant topology section `Ξ_i := evalReal (S.space i) F (Θ.1 i) f` over
`(S.expInto F).topologyFamily` associated to `Θ : S.inverseLimitSet` and `f ∈ F.topology`. -/
def converseDualSection (Θ : S.inverseLimitSet) {f : BishopFun F.set BishopSet.real}
    (hf : f ∈ F.topology) : contraProd (S.expInto F).topologyFamily where
  val i := ⟨BishopHom.evalReal (S.space i) F (Θ.1 i) f,
    BishopTopology.evalReal_mem_exp (S.space i) (Θ.1 i) hf⟩
  property _ _ hij := BishopSpace.topologySet_equiv_iff.mpr <| BishopFun.ext fun φ ↦
    BishopSet.real_equiv_iff.mp (f.map_rel (φ.map_rel (Θ.2 hij)))

/-- Canonical Bishop morphism `^ : (S.expInto F).directLimitSpace → S.inverseLimitSpace.exp F`
sending `eql₀(i, φ)` to `φ ∘ π_i`. -/
def converseDualHom :
    BishopHom (S.expInto F).directLimitSpace (S.inverseLimitSpace.exp F) :=
  ⟨S.converseDualFun F, fun _ hk ↦
    (bishopHom_vee_lifting (S.expInto F).directLimitSpace _ (S.converseDualFun F)).mpr
      (by
        rintro _ ⟨Θ, f, hf, rfl⟩
        exact (S.expInto F).directLimitSectionFun_mem_directLimitTopology
          (S.converseDualSection F Θ hf)) _ hk⟩
@[simp] lemma converseDualHom_toFun :
    (S.converseDualHom F).toFun = S.converseDualFun F := rfl
@[simp] lemma converseDualHom_quot_apply (p : directSum (S.expInto F).family) :
    S.converseDualHom F ((S.expInto F).directLimitQuot p) =
      BishopHom.comp p.2 (S.inverseLimitProjHom p.1) := rfl

/-- If every fiber element `y : S.family.obj j` extends to a section `Θ : S.inverseLimitSet`
with `Θ.1 j ≈ y`, then `S.converseDualHom F` is a Bishop embedding. -/
theorem isEmbedding_converseDualHom
    (hSurj : ∀ (j : I.set) (y : S.family.obj j), ∃ Θ : S.inverseLimitSet, Θ.1 j ≈ y) :
    (S.converseDualHom F).toFun.IsEmbedding := by
  intro z₁ z₂ hz
  obtain ⟨k, hi₁, hi₂⟩ := I.directed z₁.val.1 z₂.val.1
  refine (S.expInto F).directLimitPoint_equiv_iff.mpr ⟨k, hi₁, hi₂, fun y ↦ ?_⟩
  obtain ⟨Θ, hΘ⟩ := hSurj k y
  let φ₁ : BishopHom (S.space z₁.val.1) F := z₁.val.2
  let φ₂ : BishopHom (S.space z₂.val.1) F := z₂.val.2
  have h1 : φ₁ (S.family.transport hi₁ y) ≈ φ₁ (Θ.1 z₁.val.1) :=
    φ₁.map_rel (Setoid.trans ((S.family.transport hi₁).map_rel (Setoid.symm hΘ))
      (Setoid.symm (Θ.2 hi₁)))
  have h2 : φ₁ (Θ.1 z₁.val.1) ≈ φ₂ (Θ.1 z₂.val.1) := hz Θ
  have h3 : φ₂ (Θ.1 z₂.val.1) ≈ φ₂ (S.family.transport hi₂ y) :=
    φ₂.map_rel (Setoid.trans (Θ.2 hi₂) ((S.family.transport hi₂).map_rel hΘ))
  exact Setoid.trans h1 (Setoid.trans h2 h3)

/-- Combined existence statement for the converse first duality morphism and its conditional
embedding property. -/
theorem exists_converseDualHom :
    ∃ h : BishopHom (S.expInto F).directLimitSpace (S.inverseLimitSpace.exp F),
      (∀ (i : I.set) (φ : BishopHom (S.space i) F),
        h ((S.expInto F).directLimitIncl i φ) = φ.comp (S.inverseLimitProjHom i)) ∧
        ((∀ (j : I.set) (y : S.family.obj j), ∃ Θ : S.inverseLimitSet, Θ.1 j ≈ y) →
          h.toFun.IsEmbedding) :=
  ⟨S.converseDualHom F, fun _ _ ↦ rfl, S.isEmbedding_converseDualHom F⟩
end BishopContraSpectrum
end ConverseFirstDuality

/-! ### Second Duality Principle: `lim_← (F → F_i) ≃ (F → lim_← F_i)` -/

section SecondDuality
universe u v w

namespace BishopContraSpectrum
variable {I : BishopDirectedSet.{u}} (S : BishopContraSpectrum.{v, u} I) (F : BishopSpace.{w})

/-- Underlying Bishop function `e : (S.expFrom F).inverseLimitSet → Mor(F, S.inverseLimitSpace)`
sending `H` to `S.inverseLimitLift (fun i ↦ H.1 i) ...`. -/
def dualityExpFromForwardFun :
    BishopFun (S.expFrom F).inverseLimitSet (BishopHom.spaceSet F S.inverseLimitSpace) where
  toFun H := S.inverseLimitLift (fun i ↦ H.1 i) (fun _ _ hij x ↦ Setoid.symm (H.2 hij x))
  map_rel' _ _ hHK x i := hHK i x
@[simp] lemma dualityExpFromForwardFun_apply_val (H : (S.expFrom F).inverseLimitSet)
    (x : F.set) (i : I.set) :
    (S.dualityExpFromForwardFun F H x).1 i = BishopHom.toFun (H.1 i) x := rfl

/-- The forward duality map `dualityExpFromForwardFun S F` is a Bishop embedding. -/
theorem isEmbedding_dualityExpFromForwardFun :
    (S.dualityExpFromForwardFun F).IsEmbedding := fun _ _ h i x ↦ h x i

/-- Forward Bishop morphism `e : (S.expFrom F).inverseLimitSpace → F.exp S.inverseLimitSpace`
sending `H` to `x ↦ (i ↦ H_i(x))`. -/
def dualityExpFromForward :
    BishopHom (S.expFrom F).inverseLimitSpace (F.exp S.inverseLimitSpace) where
  toFun := S.dualityExpFromForwardFun F
  pullback_mem' {k} hk := by
    have hk' : k ∈ BishopTopology.bishopClosure
        {φ | ∃ x : F.set, ∃ g₀ ∈
          {g | ∃ (i : I.set), ∃ f ∈ S.topology i, g = f.comp (S.inverseLimitProj i)},
          φ = BishopHom.evalReal F S.inverseLimitSpace x g₀} :=
      (BishopTopology.exp_bishopClosure F
        {g | ∃ (i : I.set), ∃ f ∈ S.topology i, g = f.comp (S.inverseLimitProj i)}) ▸ hk
    refine (bishopHom_vee_lifting (S.expFrom F).inverseLimitSpace _
      (S.dualityExpFromForwardFun F)).mpr ?_ k hk'
    rintro _ ⟨x, _, ⟨i, f, hf, rfl⟩, rfl⟩
    exact (S.expFrom F).comp_proj_mem_inverseLimitTopology i
      (BishopTopology.evalReal_mem_exp F x hf)
@[simp] lemma dualityExpFromForward_toFun :
    (S.dualityExpFromForward F).toFun = S.dualityExpFromForwardFun F := rfl
@[simp] lemma dualityExpFromForward_apply_val (H : (S.expFrom F).inverseLimitSet)
    (x : F.set) (i : I.set) :
    (S.dualityExpFromForward F H x).1 i = BishopHom.toFun (H.1 i) x := rfl

/-- Underlying Bishop function `φ : Mor(F, S.inverseLimitSpace) → (S.expFrom F).inverseLimitSet`
sending `μ` to `i ↦ (S.inverseLimitProjHom i).comp μ`. -/
def dualityExpFromBackwardFun :
    BishopFun (BishopHom.spaceSet F S.inverseLimitSpace) (S.expFrom F).inverseLimitSet where
  toFun μ := ⟨fun i ↦ (S.inverseLimitProjHom i).comp μ, fun _ _ hij x ↦ (μ x).2 hij⟩
  map_rel' _ _ hμ i x := hμ x i
@[simp] lemma dualityExpFromBackwardFun_apply_val (μ : BishopHom F S.inverseLimitSpace)
    (i : I.set) : (S.dualityExpFromBackwardFun F μ).1 i = (S.inverseLimitProjHom i).comp μ := rfl

/-- Inverse Bishop morphism `φ : F.exp S.inverseLimitSpace → (S.expFrom F).inverseLimitSpace`
sending `μ` to `i ↦ π_i ∘ μ`. -/
def dualityExpFromBackward :
    BishopHom (F.exp S.inverseLimitSpace) (S.expFrom F).inverseLimitSpace where
  toFun := S.dualityExpFromBackwardFun F
  pullback_mem' {k} hk := by
    let F₀ : ∀ i : I.set, Set (BishopFun ((S.expFrom F).family.obj i) BishopSet.real) :=
      fun i ↦ {ψ | ∃ x : F.set, ∃ f ∈ S.topology i, ψ = BishopHom.evalReal F (S.space i) x f}
    have htop := (S.expFrom F).inverseLimitTopology_bishopClosure F₀
      fun i ↦ BishopTopology.exp_def F (S.space i)
    rw [BishopContraSpectrum.inverseLimitSpace_topology, htop] at hk
    refine (bishopHom_vee_lifting (F.exp S.inverseLimitSpace) _
      (S.dualityExpFromBackwardFun F)).mpr ?_ k hk
    rintro _ ⟨i, _, ⟨x, f, hf, rfl⟩, rfl⟩
    exact BishopTopology.evalReal_mem_exp (G := S.inverseLimitSpace) F x
      (S.comp_proj_mem_inverseLimitTopology i hf)
@[simp] lemma dualityExpFromBackward_toFun :
    (S.dualityExpFromBackward F).toFun = S.dualityExpFromBackwardFun F := rfl
@[simp] lemma dualityExpFromBackward_apply_val (μ : BishopHom F S.inverseLimitSpace)
    (i : I.set) : (S.dualityExpFromBackward F μ).1 i = (S.inverseLimitProjHom i).comp μ := rfl

/-- Explicit Bishop isomorphism `lim_← (F → S.space i) ≃ (F → S.inverseLimitSpace)` witnessing
the second duality principle. -/
def dualityExpFromIso :
    BishopIso (S.expFrom F).inverseLimitSpace (F.exp S.inverseLimitSpace) where
  toHom := S.dualityExpFromForward F
  invHom := S.dualityExpFromBackward F
  left_inv H i x := Setoid.refl (BishopHom.toFun (H.1 i) x)
  right_inv μ x i := Setoid.refl ((μ x).1 i)
@[simp] lemma dualityExpFromIso_toHom :
    (S.dualityExpFromIso F).toHom = S.dualityExpFromForward F := rfl
@[simp] lemma dualityExpFromIso_invHom :
    (S.dualityExpFromIso F).invHom = S.dualityExpFromBackward F := rfl

/-- Second duality principle: the inverse limit of `F.exp (S.space i)` is Bishop-isomorphic to
`F.exp S.inverseLimitSpace`. -/
theorem duality_expFrom_iso :
    (S.expFrom F).inverseLimitSpace.Iso (F.exp S.inverseLimitSpace) := ⟨S.dualityExpFromIso F⟩
end BishopContraSpectrum
end SecondDuality

/-! ### Converse Dual Morphism `lim_→ (F → F_i) → (F → lim_→ F_i)` -/

section ConverseSecondDuality
universe u v w

namespace BishopDirectSpectrum
variable {I : BishopDirectedSet.{u}} (S : BishopDirectSpectrum.{v, u} I) (F : BishopSpace.{w})

/-- Pre-quotient Bishop function on `directSum (S.expFrom F).family` sending `⟨i, θ⟩` to
`(S.directLimitInclHom i).comp θ`. -/
def converseDualFromSumFun :
    BishopFun (directSum (S.expFrom F).family) (BishopHom.spaceSet F S.directLimitSpace) where
  toFun p := (S.directLimitInclHom p.1).comp p.2
  map_rel' p q hpq x := by
    obtain ⟨k, hp, hq, hθ⟩ := hpq
    exact S.directLimitIncl_equiv_iff.mpr ⟨k, hp, hq, hθ x⟩

/-- Underlying Bishop function of `converseDualFromHom` sending `eql₀(i, θ)` to
`(S.directLimitInclHom i).comp θ`. -/
def converseDualFromFun :
    BishopFun (S.expFrom F).directLimitSet (BishopHom.spaceSet F S.directLimitSpace) :=
  eqlFun (S.converseDualFromSumFun F)
@[simp] lemma converseDualFromFun_quot_apply (p : directSum (S.expFrom F).family) :
    S.converseDualFromFun F ((S.expFrom F).directLimitQuot p) =
      (S.directLimitInclHom p.1).comp p.2 := rfl

/-- Contravariant topology section `Ξ_i := evalReal F (S.space i) x (Θ.1 i).1` over
`(S.expFrom F).topologyFamily` associated to `x : F.set` and `Θ : contraProd S.topologyFamily`. -/
def converseDualFromSection (x : F.set) (Θ : contraProd S.topologyFamily) :
    contraProd (S.expFrom F).topologyFamily where
  val i := ⟨BishopHom.evalReal F (S.space i) x (Θ.1 i).1,
    BishopTopology.evalReal_mem_exp F x (Θ.1 i).2⟩
  property _ _ hij := BishopSpace.topologySet_equiv_iff.mpr <| BishopFun.ext
    fun (θ : BishopHom F (S.space _)) ↦
      DFunLike.congr_fun (BishopSpace.topologySet_equiv_iff.mp (Θ.2 hij)) (θ x)

/-- Canonical Bishop morphism `^ : (S.expFrom F).directLimitSpace → F.exp S.directLimitSpace`
sending `eql₀(i, θ)` to `eql_i ∘ θ`. -/
def converseDualFromHom :
    BishopHom (S.expFrom F).directLimitSpace (F.exp S.directLimitSpace) where
  toFun := S.converseDualFromFun F
  pullback_mem' {k} hk := by
    have hk' : k ∈ BishopTopology.bishopClosure
        {φ | ∃ x : F.set, ∃ g₀ ∈
          {g | ∃ Θ : contraProd S.topologyFamily, g = S.directLimitSectionFun Θ},
          φ = BishopHom.evalReal F S.directLimitSpace x g₀} :=
      (BishopTopology.exp_bishopClosure F
        {g | ∃ Θ : contraProd S.topologyFamily, g = S.directLimitSectionFun Θ}) ▸ hk
    refine (bishopHom_vee_lifting (S.expFrom F).directLimitSpace _
      (S.converseDualFromFun F)).mpr ?_ k hk'
    rintro _ ⟨x, _, ⟨Θ, rfl⟩, rfl⟩
    exact (S.expFrom F).directLimitSectionFun_mem_directLimitTopology
      (S.converseDualFromSection F x Θ)
@[simp] lemma converseDualFromHom_toFun :
    (S.converseDualFromHom F).toFun = S.converseDualFromFun F := rfl
@[simp] lemma converseDualFromHom_quot_apply (p : directSum (S.expFrom F).family) :
    S.converseDualFromHom F ((S.expFrom F).directLimitQuot p) =
      (S.directLimitInclHom p.1).comp p.2 := rfl

/-- Existence of the canonical converse second duality Bishop morphism
`lim_→ (F → S.space i) → (F → S.directLimitSpace)` sending `eql₀(i, θ)` to `eql_i ∘ θ`. -/
theorem exists_converseDualFromHom :
    ∃ h : BishopHom (S.expFrom F).directLimitSpace (F.exp S.directLimitSpace),
      ∀ (i : I.set) (θ : BishopHom F (S.space i)),
        h ((S.expFrom F).directLimitIncl i θ) = (S.directLimitInclHom i).comp θ :=
  ⟨S.converseDualFromHom F, fun _ _ ↦ rfl⟩
end BishopDirectSpectrum
end ConverseSecondDuality

/-! ### Concrete Non-Degenerate Duality Witnesses on Shift Spectra over `(ℕ, ≤)` -/

section ConcreteWitnesses

/-- Instantiation of the first duality isomorphism on `natShiftDirectSpectrum` and
`BishopSpace.real`. -/
theorem natShiftDirectSpectrum_duality_expInto_iso :
    (natShiftDirectSpectrum.expInto BishopSpace.real).inverseLimitSpace.Iso
      (natShiftDirectSpectrum.directLimitSpace.exp BishopSpace.real) :=
  natShiftDirectSpectrum.duality_expInto_iso BishopSpace.real

/-- Instantiation of the second duality isomorphism on `natShiftContraSpectrum` and
`BishopSpace.real`. -/
theorem natShiftContraSpectrum_duality_expFrom_iso :
    (natShiftContraSpectrum.expFrom BishopSpace.real).inverseLimitSpace.Iso
      (BishopSpace.real.exp natShiftContraSpectrum.inverseLimitSpace) :=
  natShiftContraSpectrum.duality_expFrom_iso BishopSpace.real

/-- Every fiber point `y : ℝ` at index `j : ℕ` of `natShiftContraSpectrum` extends to the global
section `natShiftInverseSection (y - (j : ℝ))`, witnessing fiberwise surjectivity of the
projections `π_j`. -/
theorem natShiftContraSpectrum_fiber_surjective (j : ℕ) (y : ℝ) :
    ∃ Θ : natShiftContraSpectrum.inverseLimitSet, Θ.1 j ≈ y :=
  ⟨natShiftInverseSection (y - (j : ℝ)), BishopSet.real_equiv_iff.mpr (by
    change (y - (j : ℝ)) + (j : ℝ) = y; ring)⟩

/-- On the non-constant shift spectrum `natShiftContraSpectrum` over `(ℕ, ≤)`, the converse dual
morphism `natShiftContraSpectrum.converseDualHom BishopSpace.real` is a Bishop embedding. -/
theorem natShiftContraSpectrum_isEmbedding_converseDualHom :
    (natShiftContraSpectrum.converseDualHom BishopSpace.real).toFun.IsEmbedding :=
  natShiftContraSpectrum.isEmbedding_converseDualHom BishopSpace.real
    natShiftContraSpectrum_fiber_surjective

end ConcreteWitnesses

end Papers.arxiv_1907_03273
