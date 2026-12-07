module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelmalek Azizi, Mohamed Mahmoud
   Chems-Eddin, Abdelkader Zekhnini, "On the rank of the $2$-class group of some imaginary
   triquadratic number fields", arXiv:1905.01225v4, https://arxiv.org/abs/1905.01225v4, DOI:
   https://doi.org/10.1007/s12215-020-00589-0. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import Papers.arxiv_1905_01225.Defs
public import TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Basic

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Papers.arxiv_1905_01225.Discriminant
import Papers.arxiv_1905_01225.UnitGroup
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Global.Units
import TauCeti.NumberTheory.ClassGroup.Equiv
import TauCeti.NumberTheory.DedekindDomain.RelNorm
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.RepresentationTheory.Homological.TateCohomology.HerbrandQuotient
import TauCeti.RepresentationTheory.Homological.TateCohomology.LowDegree
import TauCeti.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import TauCeti.RingTheory.FractionalIdeal.Extended
import TauCeti.RingTheory.FractionalIdeal.Operations
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Ambiguous Class Number Formula and $2$-Rank of $L_d = \mathbb{Q}(\zeta_8, \sqrt{d})$

Formalizes Chevalley's ambiguous class number and $2$-rank formulas for quadratic Galois extensions
of principal-ideal-domain number fields, their Section 2 specialization to the imaginary
triquadratic extensions $L_d / K$ ($K = \mathbb{Q}(\zeta_8)$), and the resulting parity criteria
for $h(L_d)$ in `arXiv:1905.01225v4`.

## Main declarations

- `Papers.arxiv_1905_01225.ambiguousClasses`,
  `Papers.arxiv_1905_01225.relUnitNormSubgroup`,
  `Papers.arxiv_1905_01225.mem_ambiguousClasses_iff_sq_eq_one`,
  `Papers.arxiv_1905_01225.card_ambiguousClasses_mul_index_eq_two_pow`,
  `Papers.arxiv_1905_01225.two_pow_twoRank_mul_index_eq_two_pow`.
- `Papers.arxiv_1905_01225.ambiguousClassesTriquadratic`,
  `Papers.arxiv_1905_01225.ambiguousTwoClassesTriquadratic`,
  `Papers.arxiv_1905_01225.card_ambiguousTwoClasses_triquadraticField`,
  `Papers.arxiv_1905_01225.twoRankTriquadratic_eq`.
- `Papers.arxiv_1905_01225.even_classNumber_triquadraticField_of_composite`,
  `Papers.arxiv_1905_01225.even_classNumber_triquadraticField_of_prime_mod_eight_eq_one`.

## Source correspondence

- `main.tex` (Section 2, lines 146–165 and 211–219,
  `arXiv:1905.01225v4`):
  - Ambiguous class group $Am(L_d/K)$, $Am_2(L_d/K)$, and Equation (1) (lines 148–161):
    `ambiguousClasses`, `ambiguousClassesTriquadratic`, `ambiguousTwoClassesTriquadratic`,
    `mem_ambiguousTwoClassesTriquadratic_iff_sq_eq_one`,
    `card_ambiguousClasses_mul_index_eq_two_pow`, `card_ambiguousTwoClasses_triquadraticField`.
  -  (Equation (2), line 163):
    `two_pow_twoRank_mul_index_eq_two_pow`, `twoRankTriquadratic_eq`.
  - Parity of $h(L_d)$ for composite $\lvert d \rvert$ and primes $p \equiv 1 \pmod 8$
    (lines 212–219): `even_classNumber_triquadraticField_of_composite`,
    `even_classNumber_triquadraticField_of_prime_mod_eight_eq_one`.
-/

public section

namespace Papers.arxiv_1905_01225

open IsDedekindDomain Module NumberField NumberField.InfinitePlace
open scoped NumberField nonZeroDivisors

/-- The subgroup $\mathrm{Am}(L/k) \le \mathrm{Cl}(\mathcal{O}_L)$ of ambiguous ideal classes of an
extension of number fields $L/k$, consisting of ideal classes fixed by every automorphism in
$\mathrm{Gal}(L/k)$. -/
def ambiguousClasses (k L : Type*) [Field k] [Field L] [Algebra k L] :
    Subgroup (ClassGroup (𝓞 L)) where
  carrier := {c : ClassGroup (𝓞 L) | ∀ σ : L ≃ₐ[k] L,
    ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv σ.toRingEquiv) c = c}
  one_mem' σ := map_one _
  mul_mem' {a b} ha hb σ := by rw [map_mul, ha σ, hb σ]
  inv_mem' {a} ha σ := by rw [map_inv, ha σ]

/-- Definitional expansion of `ambiguousClasses`. -/
theorem ambiguousClasses_def (k L : Type*) [Field k] [Field L] [Algebra k L] :
    (ambiguousClasses k L : Set (ClassGroup (𝓞 L))) =
      {c : ClassGroup (𝓞 L) | ∀ σ : L ≃ₐ[k] L,
        ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv σ.toRingEquiv) c = c} := by
  rw [ambiguousClasses]; rfl

@[simp] theorem mem_ambiguousClasses_iff {k L : Type*} [Field k] [Field L] [Algebra k L]
    (c : ClassGroup (𝓞 L)) :
    c ∈ ambiguousClasses k L ↔ ∀ σ : L ≃ₐ[k] L,
      ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv σ.toRingEquiv) c = c := by
  rw [ambiguousClasses]; rfl

/-- The subgroup $E_k \cap N_{L/k}(L^\times) \le \mathcal{O}_k^\times$ of base-field units that are
relative field norms from $L^\times$. -/
noncomputable def relUnitNormSubgroup (k L : Type*) [Field k] [Field L] [Algebra k L] :
    Subgroup (𝓞 k)ˣ :=
  (Units.map (Algebra.norm k : L →* k)).range.comap
    (Units.map (algebraMap (𝓞 k) k).toMonoidHom)

/-- Definitional expansion of `relUnitNormSubgroup`. -/
theorem relUnitNormSubgroup_def (k L : Type*) [Field k] [Field L] [Algebra k L] :
    relUnitNormSubgroup k L =
      (Units.map (Algebra.norm k : L →* k)).range.comap
        (Units.map (algebraMap (𝓞 k) k).toMonoidHom) := by
  rw [relUnitNormSubgroup]

@[simp] theorem mem_relUnitNormSubgroup_iff {k L : Type*} [Field k] [Field L] [Algebra k L]
    [FiniteDimensional k L] (u : (𝓞 k)ˣ) :
    u ∈ relUnitNormSubgroup k L ↔ ∃ x : L, Algebra.norm k x = (u : k) := by
  rw [relUnitNormSubgroup_def, Subgroup.mem_comap, MonoidHom.mem_range]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨(x : L), congrArg Units.val hx⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  have hne : Algebra.norm k x ≠ 0 :=
    hx.symm ▸ (Units.map (algebraMap (𝓞 k) k).toMonoidHom u).ne_zero
  exact ⟨Units.mk0 x (by rintro rfl; simp at hne), Units.ext hx⟩

/-- For $L_d / K$, `relUnitNormSubgroup` specializes to `unitNormSubgroup d`. -/
@[simp] theorem relUnitNormSubgroup_cyclotomicEightField_triquadraticField (d : ℤ) :
    relUnitNormSubgroup cyclotomicEightField (triquadraticField d) = unitNormSubgroup d := by
  rw [relUnitNormSubgroup_def, unitNormSubgroup_def]

/-! ### 1. Ambiguous ideal classes as $2$-torsion over a PID base field -/

private lemma finrank_ringOfIntegers_eq {k L : Type*} [Field k] [NumberField k]
    [Field L] [NumberField L] [Algebra k L] [IsPrincipalIdealRing (𝓞 k)] :
    Module.finrank (𝓞 k) (𝓞 L) = Module.finrank k L := by
  have hZ := Module.finrank_mul_finrank ℤ (𝓞 k) (𝓞 L)
  rw [RingOfIntegers.rank k, RingOfIntegers.rank L] at hZ
  exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos
    (hZ.trans (Module.finrank_mul_finrank ℚ k L).symm)

private noncomputable def mapAlgEquivOfAut {k L : Type*} [Field k] [Field L] [Algebra k L]
    (σ : L ≃ₐ[k] L) : 𝓞 L ≃ₐ[𝓞 k] 𝓞 L :=
  AlgEquiv.ofRingEquiv (f := RingOfIntegers.mapRingEquiv σ.toRingEquiv) fun r ↦
    RingOfIntegers.coe_injective <| by
      change σ (algebraMap (𝓞 L) L (algebraMap (𝓞 k) (𝓞 L) r)) =
        algebraMap (𝓞 L) L (algebraMap (𝓞 k) (𝓞 L) r)
      rw [← IsScalarTower.algebraMap_apply (𝓞 k) (𝓞 L) L,
        IsScalarTower.algebraMap_apply (𝓞 k) k L, σ.commutes]

private lemma algebraMap_intNorm_eq_mul_aut {k L : Type*} [Field k] [NumberField k]
    [Field L] [NumberField L] [Algebra k L] (hdeg : Module.finrank k L = 2)
    {σ : L ≃ₐ[k] L} (hσ : σ ≠ 1) (x : 𝓞 L) :
    algebraMap (𝓞 k) (𝓞 L) (Algebra.intNorm (𝓞 k) (𝓞 L) x) =
      x * RingOfIntegers.mapRingEquiv σ.toRingEquiv x := by
  have : Algebra.IsQuadraticExtension k L := ⟨hdeg⟩
  apply RingOfIntegers.coe_injective
  rw [← IsScalarTower.algebraMap_apply (𝓞 k) (𝓞 L) L,
    IsScalarTower.algebraMap_apply (𝓞 k) k L, Algebra.algebraMap_intNorm (L := L),
    Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul k L hσ (algebraMap (𝓞 L) L x), map_mul]
  rfl

private lemma mul_map_aut_eq_map_relNorm {k L : Type*} [Field k] [NumberField k]
    [Field L] [NumberField L] [Algebra k L] [IsPrincipalIdealRing (𝓞 k)]
    (hdeg : Module.finrank k L = 2) {σ : L ≃ₐ[k] L} (hσ : σ ≠ 1) (I : Ideal (𝓞 L)) :
    I * Ideal.map (RingOfIntegers.mapRingEquiv σ.toRingEquiv : 𝓞 L →+* 𝓞 L) I =
      Ideal.map (algebraMap (𝓞 k) (𝓞 L)) (Ideal.relNorm (𝓞 k) I) := by
  have hle : Ideal.map (algebraMap (𝓞 k) (𝓞 L)) (Ideal.relNorm (𝓞 k) I) ≤
      I * Ideal.map (RingOfIntegers.mapRingEquiv σ.toRingEquiv : 𝓞 L →+* 𝓞 L) I := by
    rw [Ideal.map_relNorm, Ideal.span_le]; rintro _ ⟨x, hx, rfl⟩
    rw [Function.comp_apply, algebraMap_intNorm_eq_mul_aut hdeg hσ x]
    exact Ideal.mul_mem_mul hx (Ideal.mem_map_of_mem _ hx)
  have hmap : Ideal.map (RingOfIntegers.mapRingEquiv σ.toRingEquiv : 𝓞 L →+* 𝓞 L) I =
      Ideal.map (mapAlgEquivOfAut σ) I := by
    apply le_antisymm <;> rw [Ideal.map_le_iff_le_comap] <;> intro x hx <;>
      exact Ideal.mem_map_of_mem _ hx
  refine (Ideal.eq_of_le_of_relNorm_eq (A := 𝓞 k) hle ?_).symm
  rw [Ideal.relNorm_algebraMap, finrank_ringOfIntegers_eq, hdeg, map_mul (Ideal.relNorm (𝓞 k)),
    hmap, Ideal.relNorm_map_algEquiv, ← sq]

/-- In a quadratic Galois extension $L/k$ whose base ring of integers $\mathcal{O}_k$ is a principal
ideal domain, an ideal class $c \in \mathrm{Cl}(\mathcal{O}_L)$ is ambiguous if and only if
$c^2 = 1$. -/
theorem mem_ambiguousClasses_iff_sq_eq_one {k L : Type*} [Field k] [NumberField k]
    [Field L] [NumberField L] [Algebra k L] [IsGalois k L] [IsPrincipalIdealRing (𝓞 k)]
    (hdeg : Module.finrank k L = 2) (c : ClassGroup (𝓞 L)) :
    c ∈ ambiguousClasses k L ↔ c ^ 2 = 1 := by
  have : Algebra.IsQuadraticExtension k L := ⟨hdeg⟩
  obtain ⟨σ, hσ⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one k L
  have hinv : ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv σ.toRingEquiv) c = c⁻¹ := by
    refine ClassGroup.mulEquiv_apply_eq_inv_of_isPrincipal_mul_map (fun I ↦ ?_) c
    rw [mul_map_aut_eq_map_relNorm hdeg hσ (I : Ideal (𝓞 L))]
    have : (Ideal.relNorm (𝓞 k) (I : Ideal (𝓞 L))).IsPrincipal := IsPrincipalIdealRing.principal _
    infer_instance
  rw [mem_ambiguousClasses_iff, sq]
  refine ⟨fun hc ↦ mul_eq_one_iff_eq_inv.mpr ((hc σ).symm.trans hinv), fun hsq φ ↦ ?_⟩
  rcases Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq k L hσ φ with rfl | rfl
  · rw [show RingOfIntegers.mapRingEquiv (1 : L ≃ₐ[k] L).toRingEquiv = RingEquiv.refl (𝓞 L) from
      RingOfIntegers.mapRingEquiv_refl, ClassGroup.mulEquiv_refl_apply]
  · exact hinv.trans (mul_eq_one_iff_eq_inv.mp hsq).symm

/-- Over a PID base number field $k$, the number of ambiguous ideal classes in a quadratic Galois
extension $L/k$ equals $2^{\mathrm{rank}_2 \mathrm{Cl}(\mathcal{O}_L)}$. -/
theorem card_ambiguousClasses_eq_two_pow_twoRank {k L : Type*} [Field k] [NumberField k]
    [Field L] [NumberField L] [Algebra k L] [IsGalois k L] [IsPrincipalIdealRing (𝓞 k)]
    (hdeg : Module.finrank k L = 2) :
    Nat.card (ambiguousClasses k L) = 2 ^ ClassGroup.twoRank (𝓞 L) := by
  rw [← ClassGroup.card_elementaryTwoQuotient_eq_two_pow_twoRank,
    ClassGroup.card_elementaryTwoQuotient_eq_card_twoTorsion]
  exact Nat.card_congr (Equiv.subtypeEquivRight (mem_ambiguousClasses_iff_sq_eq_one hdeg))

/-! ### 2. Galois action on fractional ideals and invariant fractional ideals -/

section ChevalleyPreliminaries

private noncomputable abbrev countUnitHom (F : Type*) [Field F] [NumberField F]
    (w : HeightOneSpectrum (𝓞 F)) : (FractionalIdeal (𝓞 F)⁰ F)ˣ →* Multiplicative ℤ where
  toFun I := Multiplicative.ofAdd (FractionalIdeal.count F w (I : FractionalIdeal (𝓞 F)⁰ F))
  map_one' := by simp [FractionalIdeal.count_one]
  map_mul' I J := by
    simp [FractionalIdeal.count_mul F w (Units.ne_zero I) (Units.ne_zero J), ofAdd_add]

private lemma count_finprod_unitOfPrime {F : Type*} [Field F] [NumberField F]
    (w : HeightOneSpectrum (𝓞 F)) (e : HeightOneSpectrum (𝓞 F) → ℤ)
    (he : (Function.mulSupport fun u : HeightOneSpectrum (𝓞 F) ↦ u.unitOfPrime F ^ e u).Finite) :
    FractionalIdeal.count F w
        ((∏ᶠ u : HeightOneSpectrum (𝓞 F), u.unitOfPrime F ^ e u :
          (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) = e w := by
  classical
  have h := (map_finprod (countUnitHom F w) he).trans
    (finprod_eq_single _ w fun u hu ↦ by
      change Multiplicative.ofAdd (FractionalIdeal.count F w
        ((u.unitOfPrime F ^ e u : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)) = 1
      rw [Units.val_zpow_eq_zpow_val, HeightOneSpectrum.coe_unitOfPrime,
        FractionalIdeal.count_zpow, FractionalIdeal.count_maximal, ite_eq_right hu, mul_zero,
        ofAdd_zero])
  simpa only [countUnitHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
    Units.val_zpow_eq_zpow_val, HeightOneSpectrum.coe_unitOfPrime, FractionalIdeal.count_zpow,
    FractionalIdeal.count_maximal, eq_self, ↓reduceIte, mul_one] using
    congrArg Multiplicative.toAdd h

private noncomputable abbrev extPrinIdeals (k L : Type*) [Field k]
    [Field L] [NumberField L] [Algebra k L] : Subgroup (FractionalIdeal (𝓞 L)⁰ L)ˣ :=
  ((toPrincipalIdeal (𝓞 L) L).comp (Units.map (algebraMap k L : k →* L))).range

private noncomputable abbrev unitNormHom (k L : Type*) [Field k] [NumberField k]
    [Field L] [NumberField L] [Algebra k L] : (𝓞 L)ˣ →* (𝓞 k)ˣ :=
  Units.map (Algebra.intNorm (𝓞 k) (𝓞 L))

private noncomputable abbrev unitNormRange (k L : Type*) [Field k] [NumberField k]
    [Field L] [NumberField L] [Algebra k L] : Subgroup (𝓞 k)ˣ :=
  (unitNormHom k L).range

private noncomputable abbrev unitNormOneSubgroup (k L : Type*) [Field k] [NumberField k]
    [Field L] [NumberField L] [Algebra k L] : Subgroup (𝓞 L)ˣ :=
  (unitNormHom k L).ker

private noncomputable abbrev ambIdeals (k L : Type*) [Field k]
    [Field L] [NumberField L] [Algebra k L] : Subgroup (FractionalIdeal (𝓞 L)⁰ L)ˣ :=
  (ambiguousClasses k L).comap (ClassGroup.mk L : (FractionalIdeal (𝓞 L)⁰ L)ˣ →* ClassGroup (𝓞 L))

variable {k L : Type*} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]

private noncomputable def conjIdeal (σ : L ≃ₐ[k] L) :
    (FractionalIdeal (𝓞 L)⁰ L)ˣ ≃* (FractionalIdeal (𝓞 L)⁰ L)ˣ :=
  Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv L L
    (RingOfIntegers.mapRingEquiv σ.toRingEquiv)).toMulEquiv

omit [NumberField k] in
private lemma conjIdeal_involutive (hdeg : Module.finrank k L = 2) (σ : L ≃ₐ[k] L) :
    Function.Involutive (conjIdeal σ) := by
  have : Algebra.IsQuadraticExtension k L := ⟨hdeg⟩
  have hσσ : σ.toRingEquiv.trans σ.toRingEquiv = RingEquiv.refl L :=
    RingEquiv.ext (AlgEquiv.congr_fun (Algebra.IsQuadraticExtension.algEquiv_mul_self k L σ))
  intro I; apply Units.ext
  change FractionalIdeal.ringEquivOfRingEquiv L L (RingOfIntegers.mapRingEquiv σ.toRingEquiv)
    (FractionalIdeal.ringEquivOfRingEquiv L L (RingOfIntegers.mapRingEquiv σ.toRingEquiv) I) = I
  rw [← FractionalIdeal.ringEquivOfRingEquiv_trans_apply L L L,
    ← RingOfIntegers.mapRingEquiv_trans, hσσ, RingOfIntegers.mapRingEquiv_refl,
    FractionalIdeal.ringEquivOfRingEquiv_refl]; rfl

omit [NumberField k] in
private lemma conjIdeal_toPrincipalIdeal (σ : L ≃ₐ[k] L) (x : Lˣ) :
    conjIdeal σ (toPrincipalIdeal (𝓞 L) L x) =
      toPrincipalIdeal (𝓞 L) L (Units.map σ.toRingHom.toMonoidHom x) := by
  apply Units.ext
  change FractionalIdeal.ringEquivOfRingEquiv L L (RingOfIntegers.mapRingEquiv σ.toRingEquiv)
    (toPrincipalIdeal (𝓞 L) L x : FractionalIdeal (𝓞 L)⁰ L) =
    (toPrincipalIdeal (𝓞 L) L (Units.map σ.toRingHom.toMonoidHom x) : FractionalIdeal (𝓞 L)⁰ L)
  rw [coe_toPrincipalIdeal, coe_toPrincipalIdeal,
    FractionalIdeal.ringEquivOfRingEquiv_spanSingleton,
    RingOfIntegers.ringEquivOfRingEquiv_mapRingEquiv]; rfl

private noncomputable def conjPrime (σ : L ≃ₐ[k] L)
    (w : HeightOneSpectrum (𝓞 L)) : HeightOneSpectrum (𝓞 L) :=
  w.comap (RingOfIntegers.mapRingEquiv σ.symm.toRingEquiv).toRingHom
    (RingOfIntegers.mapRingEquiv σ.symm.toRingEquiv).surjective

omit [NumberField k] [NumberField L] in
private lemma conjPrime_asIdeal (σ : L ≃ₐ[k] L) (w : HeightOneSpectrum (𝓞 L)) :
    (conjPrime σ w).asIdeal =
      Ideal.map (RingOfIntegers.mapRingEquiv σ.toRingEquiv : 𝓞 L →+* 𝓞 L) w.asIdeal := by
  let e := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  ext x
  change RingOfIntegers.mapRingEquiv σ.toRingEquiv.symm x ∈ w.asIdeal ↔
    x ∈ Ideal.map (e : 𝓞 L →+* 𝓞 L) w.asIdeal
  rw [← RingOfIntegers.mapRingEquiv_symm,
    Ideal.mem_map_iff_of_surjective (e : 𝓞 L →+* 𝓞 L) e.surjective]
  exact ⟨fun hx ↦ ⟨e.symm x, hx, e.apply_symm_apply x⟩,
    fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (e.symm_apply_apply y).symm ▸ hy⟩

open scoped Pointwise in
omit [NumberField k] [NumberField L] in
private lemma conjPrime_asIdeal_eq_smul (σ : L ≃ₐ[k] L) (w : HeightOneSpectrum (𝓞 L)) :
    (conjPrime σ w).asIdeal = σ • w.asIdeal := by
  ext x
  change (RingOfIntegers.mapRingEquiv σ.symm.toRingEquiv) x ∈ w.asIdeal ↔ x ∈ σ • w.asIdeal
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, show RingOfIntegers.mapRingEquiv σ.symm.toRingEquiv
    x = σ⁻¹ • x from Subtype.ext (NumberField.algebraMap_smul_eq_apply σ⁻¹ x).symm]

open scoped Pointwise in
omit [NumberField k] [NumberField L] in
private lemma conjPrime_involutive (hdeg : Module.finrank k L = 2) (σ : L ≃ₐ[k] L) :
    Function.Involutive (conjPrime σ) := by
  have : Algebra.IsQuadraticExtension k L := ⟨hdeg⟩
  intro w; apply HeightOneSpectrum.ext
  rw [conjPrime_asIdeal_eq_smul, conjPrime_asIdeal_eq_smul, ← mul_smul,
    Algebra.IsQuadraticExtension.algEquiv_mul_self k L σ, one_smul]

omit [NumberField k] [NumberField L] in
private lemma conjPrime_under (σ : L ≃ₐ[k] L) (w : HeightOneSpectrum (𝓞 L)) :
    (conjPrime σ w).under (𝓞 k) = w.under (𝓞 k) := by
  refine HeightOneSpectrum.ext (Ideal.ext fun r ↦ ?_)
  change RingOfIntegers.mapRingEquiv σ.symm.toRingEquiv (algebraMap (𝓞 k) (𝓞 L) r) ∈ w.asIdeal ↔
    algebraMap (𝓞 k) (𝓞 L) r ∈ w.asIdeal
  suffices RingOfIntegers.mapRingEquiv σ.symm.toRingEquiv (algebraMap (𝓞 k) (𝓞 L) r) =
      algebraMap (𝓞 k) (𝓞 L) r by rw [this]
  apply RingOfIntegers.coe_injective
  change σ.symm (algebraMap (𝓞 L) L (algebraMap (𝓞 k) (𝓞 L) r)) = _
  rw [← IsScalarTower.algebraMap_apply (𝓞 k) (𝓞 L) L,
    IsScalarTower.algebraMap_apply (𝓞 k) k L, σ.symm.commutes]

omit [NumberField k] in
private lemma conjIdeal_unitOfPrime (σ : L ≃ₐ[k] L) (w : HeightOneSpectrum (𝓞 L)) :
    conjIdeal σ (w.unitOfPrime L) = (conjPrime σ w).unitOfPrime L := by
  apply Units.ext
  change FractionalIdeal.ringEquivOfRingEquiv L L (RingOfIntegers.mapRingEquiv σ.toRingEquiv)
    (w.unitOfPrime L : FractionalIdeal (𝓞 L)⁰ L) =
    ((conjPrime σ w).unitOfPrime L : FractionalIdeal (𝓞 L)⁰ L)
  rw [HeightOneSpectrum.coe_unitOfPrime, HeightOneSpectrum.coe_unitOfPrime,
    FractionalIdeal.ringEquivOfRingEquiv_coeIdeal, conjPrime_asIdeal]

omit [NumberField k] in
private lemma count_conjIdeal (hdeg : Module.finrank k L = 2) (σ : L ≃ₐ[k] L)
    (w : HeightOneSpectrum (𝓞 L)) (I : (FractionalIdeal (𝓞 L)⁰ L)ˣ) :
    FractionalIdeal.count L w (conjIdeal σ I : FractionalIdeal (𝓞 L)⁰ L) =
      FractionalIdeal.count L (conjPrime σ w) (I : FractionalIdeal (𝓞 L)⁰ L) := by
  classical
  have hinv := conjPrime_involutive hdeg σ
  have hprod : conjIdeal σ I = ∏ᶠ u : HeightOneSpectrum (𝓞 L),
      (conjPrime σ u).unitOfPrime L ^ FractionalIdeal.count L u (I : FractionalIdeal (𝓞 L)⁰ L) := by
    conv_lhs => rw [FractionalIdeal.finprod_unitOfPrime_zpow_count I]
    rw [map_finprod (conjIdeal σ)
      (FractionalIdeal.hasFiniteMulSupport_zpow_count (I : FractionalIdeal (𝓞 L)⁰ L)
        (fun u ↦ u.unitOfPrime L))]
    simp_rw [map_zpow, conjIdeal_unitOfPrime]
  have hfin2 : (Function.mulSupport fun u : HeightOneSpectrum (𝓞 L) ↦
      (conjPrime σ u).unitOfPrime L ^
        FractionalIdeal.count L u (I : FractionalIdeal (𝓞 L)⁰ L)).Finite :=
    (Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors
      (I : FractionalIdeal (𝓞 L)⁰ L))).subset fun u hu h0 ↦
        Function.mem_mulSupport.mp hu (by simp [h0])
  have hm := (map_finprod (countUnitHom L w) hfin2).trans
    (finprod_eq_single _ (conjPrime σ w) fun u hu ↦ by
      change Multiplicative.ofAdd (FractionalIdeal.count L w
        (((conjPrime σ u).unitOfPrime L ^
          FractionalIdeal.count L u (I : FractionalIdeal (𝓞 L)⁰ L) :
            (FractionalIdeal (𝓞 L)⁰ L)ˣ) : FractionalIdeal (𝓞 L)⁰ L)) = 1
      rw [Units.val_zpow_eq_zpow_val, HeightOneSpectrum.coe_unitOfPrime,
        FractionalIdeal.count_zpow, FractionalIdeal.count_maximal,
        ite_eq_right (fun he ↦ hu (by rw [← he, hinv u])), mul_zero, ofAdd_zero])
  rw [← hprod] at hm
  simpa only [countUnitHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, hinv w,
    Units.val_zpow_eq_zpow_val, HeightOneSpectrum.coe_unitOfPrime, FractionalIdeal.count_zpow,
    FractionalIdeal.count_maximal, eq_self, ↓reduceIte, mul_one] using
    congrArg Multiplicative.toAdd hm

private lemma ramifiedSupport_prime_props [IsPrincipalIdealRing (𝓞 k)]
    (hdeg : Module.finrank k L = 2) {v : HeightOneSpectrum (𝓞 k)}
    (hv : v ∈ TauCeti.NumberField.ramifiedSupport k L) :
    (∃ w : HeightOneSpectrum (𝓞 L), w.under (𝓞 k) = v) ∧
    (∀ w₁ w₂ : HeightOneSpectrum (𝓞 L), w₁.under (𝓞 k) = v → w₂.under (𝓞 k) = v → w₁ = w₂) ∧
    (∀ w : HeightOneSpectrum (𝓞 L), w.under (𝓞 k) = v →
      v.asIdeal.ramificationIdx' w.asIdeal = 2) := by
  classical
  have _ : v.asIdeal.IsPrime := v.isPrime
  let _ : Fintype (v.asIdeal.primesOver (𝓞 L)) :=
    Set.Finite.fintype (IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 L))
  have hsum := Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 L)
  rw [finrank_ringOfIntegers_eq, hdeg] at hsum
  obtain ⟨P₀, hP₀⟩ := TauCeti.NumberField.mem_ramifiedSupport_iff_exists.mp hv
  have hpos_f (Q : v.asIdeal.primesOver (𝓞 L)) : 0 < Q.1.inertiaDeg (𝓞 k) := by
    have _ : Q.1.IsPrime := Q.2.1; exact Ideal.inertiaDeg_pos Q.1 (𝓞 k)
  have hpos_e (Q : v.asIdeal.primesOver (𝓞 L)) : 0 < Q.1.ramificationIdx (𝓞 k) := by
    have _ : Q.1.IsPrime := Q.2.1; exact Ideal.ramificationIdx_pos (𝓞 k) Q.1
  have hP₀_ge : 2 ≤ P₀.1.ramificationIdx (𝓞 k) * P₀.1.inertiaDeg (𝓞 k) := by
    have := hpos_f P₀; nlinarith
  have huniq (Q : v.asIdeal.primesOver (𝓞 L)) : Q = P₀ := by
    by_contra hne
    have hle := Finset.sum_le_sum_of_subset (Finset.subset_univ ({P₀, Q} : Finset _))
      (f := fun R : v.asIdeal.primesOver (𝓞 L) ↦ R.1.ramificationIdx (𝓞 k) * R.1.inertiaDeg (𝓞 k))
    rw [Finset.sum_pair (Ne.symm hne)] at hle
    have := Nat.mul_pos (hpos_e Q) (hpos_f Q); omega
  have hP₀_e : P₀.1.ramificationIdx (𝓞 k) = 2 := by
    have huniv : (Finset.univ : Finset (v.asIdeal.primesOver (𝓞 L))) = {P₀} := by
      ext Q; simp [huniq Q]
    rw [huniv, Finset.sum_singleton] at hsum; have := hpos_f P₀; nlinarith
  refine ⟨HeightOneSpectrum.under_surjective (𝓞 k) (𝓞 L) v, fun w₁ w₂ hw₁ hw₂ ↦ ?_, fun w hw ↦ ?_⟩
  · exact HeightOneSpectrum.ext (congrArg Subtype.val
      ((huniq ⟨w₁.asIdeal, w₁.isPrime, HeightOneSpectrum.under_eq_iff_liesOver.mp hw₁⟩).trans
        (huniq ⟨w₂.asIdeal, w₂.isPrime, HeightOneSpectrum.under_eq_iff_liesOver.mp hw₂⟩).symm))
  · have _ : w.asIdeal.LiesOver v.asIdeal := HeightOneSpectrum.under_eq_iff_liesOver.mp hw
    have _ : w.asIdeal.IsPrime := w.isPrime
    have hwP₀ : w.asIdeal = P₀.1 := congrArg Subtype.val (huniq ⟨w.asIdeal, w.isPrime, ‹_›⟩)
    rw [Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot, hwP₀, hP₀_e]

open scoped Pointwise in
private lemma notMem_ramifiedSupport_prime_props [IsGalois k L]
    (hdeg : Module.finrank k L = 2) {σ : L ≃ₐ[k] L} (hσ : σ ≠ 1)
    {v : HeightOneSpectrum (𝓞 k)} (hv : v ∉ TauCeti.NumberField.ramifiedSupport k L) :
    (∀ w : HeightOneSpectrum (𝓞 L), w.under (𝓞 k) = v →
      v.asIdeal.ramificationIdx' w.asIdeal = 1) ∧
    (∀ w₁ w₂ : HeightOneSpectrum (𝓞 L), w₁.under (𝓞 k) = v → w₂.under (𝓞 k) = v →
      w₂ = w₁ ∨ w₂ = conjPrime σ w₁) := by
  have : Algebra.IsQuadraticExtension k L := ⟨hdeg⟩
  refine ⟨fun w hw ↦ ?_, fun w₁ w₂ hw₁ hw₂ ↦ ?_⟩
  · have _ : w.asIdeal.LiesOver v.asIdeal := HeightOneSpectrum.under_eq_iff_liesOver.mp hw
    have _ : w.asIdeal.IsPrime := w.isPrime
    have hnot : ¬ 1 < w.asIdeal.ramificationIdx (𝓞 k) := fun hgt ↦
      hv (TauCeti.NumberField.mem_ramifiedSupport_iff_exists.mpr ⟨⟨w.asIdeal, w.isPrime, ‹_›⟩, hgt⟩)
    have hpos := Ideal.ramificationIdx_pos (𝓞 k) w.asIdeal
    rw [Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot]; omega
  · obtain ⟨φ, hφ⟩ := MulAction.exists_smul_eq (L ≃ₐ[k] L)
      (⟨w₁.asIdeal, w₁.isPrime, HeightOneSpectrum.under_eq_iff_liesOver.mp hw₁⟩ :
        v.asIdeal.primesOver (𝓞 L))
      ⟨w₂.asIdeal, w₂.isPrime, HeightOneSpectrum.under_eq_iff_liesOver.mp hw₂⟩
    have hval : φ • w₁.asIdeal = w₂.asIdeal := by
      simpa [TauCeti.coe_smul_primesOver_ringOfIntegers] using congrArg Subtype.val hφ
    rcases Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq k L hσ φ with rfl | rfl
    · left; exact HeightOneSpectrum.ext (by simpa using hval.symm)
    · right; exact HeightOneSpectrum.ext (by rw [conjPrime_asIdeal_eq_smul, hval])

private noncomputable abbrev invIdeals (σ : L ≃ₐ[k] L) : Subgroup (FractionalIdeal (𝓞 L)⁰ L)ˣ where
  carrier := {I | conjIdeal σ I = I}
  one_mem' := map_one _
  mul_mem' {a b} ha hb := by change conjIdeal σ (a * b) = a * b; rw [map_mul, ha, hb]
  inv_mem' {a} ha := by change conjIdeal σ a⁻¹ = a⁻¹; rw [map_inv, ha]

omit [NumberField k] in
private lemma extPrinIdeals_le_invIdeals (σ : L ≃ₐ[k] L) : extPrinIdeals k L ≤ invIdeals σ := by
  rintro _ ⟨a, rfl⟩; rw [MonoidHom.comp_apply]
  change conjIdeal σ (toPrincipalIdeal (𝓞 L) L (Units.map (algebraMap k L : k →* L) a)) = _
  rw [conjIdeal_toPrincipalIdeal]; congr 1; exact Units.ext (σ.commutes (a : k))

private lemma extended_toPrincipalIdeal
    (hf : (𝓞 k)⁰ ≤ Submonoid.comap (algebraMap (𝓞 k) (𝓞 L)) (𝓞 L)⁰) (a : kˣ) :
    FractionalIdeal.extended L hf (toPrincipalIdeal (𝓞 k) k a : FractionalIdeal (𝓞 k)⁰ k) =
      (toPrincipalIdeal (𝓞 L) L (Units.map (algebraMap k L : k →* L) a) :
        FractionalIdeal (𝓞 L)⁰ L) := by
  rw [coe_toPrincipalIdeal, coe_toPrincipalIdeal, FractionalIdeal.extended_spanSingleton]
  congr 1
  have hhom : IsLocalization.map L (algebraMap (𝓞 k) (𝓞 L)) hf = algebraMap k L := by
    refine IsLocalization.ringHom_ext (𝓞 k)⁰ (RingHom.ext fun r ↦ ?_)
    simp only [RingHom.comp_apply, IsLocalization.map_eq,
      ← IsScalarTower.algebraMap_apply (𝓞 k) (𝓞 L) L, IsScalarTower.algebraMap_apply (𝓞 k) k L]
  exact RingHom.congr_fun hhom (a : k)

private lemma ker_classGroupMk (F : Type*) [Field F] [NumberField F] :
    (ClassGroup.mk F : (FractionalIdeal (𝓞 F)⁰ F)ˣ →* ClassGroup (𝓞 F)).ker =
      (toPrincipalIdeal (𝓞 F) F).range := by
  ext J
  rw [MonoidHom.mem_ker, MonoidHom.mem_range, ClassGroup.mk_eq_one_iff,
    FractionalIdeal.isPrincipal_iff]
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, ?_⟩
  · have ha0 : a ≠ 0 := by rintro rfl; exact Units.ne_zero J (ha.trans (map_zero _))
    exact ⟨Units.mk0 a ha0, Units.ext (by rw [coe_toPrincipalIdeal]; exact ha.symm)⟩
  · rintro ⟨a, rfl⟩; exact ⟨(a : F), coe_toPrincipalIdeal (R := 𝓞 F) a⟩

private lemma toPrincipalIdeal_surjective_of_pid [IsPrincipalIdealRing (𝓞 k)] :
    Function.Surjective (toPrincipalIdeal (𝓞 k) k) := fun J ↦ by
  obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective (ClassGroup.mk k J)
  have hmk1 : ClassGroup.mk k J = 1 :=
    hI ▸ (ClassGroup.mk0_eq_one_iff I.2).mpr (IsPrincipalIdealRing.principal I.1)
  exact (ker_classGroupMk k).le (MonoidHom.mem_ker.mpr hmk1)

private lemma mem_extPrinIdeals_iff_even_ramified_count [IsGalois k L] [IsPrincipalIdealRing (𝓞 k)]
    (hdeg : Module.finrank k L = 2) {σ : L ≃ₐ[k] L} (hσ : σ ≠ 1)
    (wRam : TauCeti.NumberField.ramifiedSupport k L → HeightOneSpectrum (𝓞 L))
    (hwRam : ∀ v : TauCeti.NumberField.ramifiedSupport k L, (wRam v).under (𝓞 k) = v.1)
    (I : invIdeals σ) :
    I.1 ∈ extPrinIdeals k L ↔
      ∀ v : TauCeti.NumberField.ramifiedSupport k L,
        2 ∣ FractionalIdeal.count L (wRam v) (I.1 : FractionalIdeal (𝓞 L)⁰ L) := by
  classical
  let R := TauCeti.NumberField.ramifiedSupport k L
  have hf_sub : (𝓞 k)⁰ ≤ Submonoid.comap (algebraMap (𝓞 k) (𝓞 L)) (𝓞 L)⁰ :=
    nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (FaithfulSMul.algebraMap_injective (𝓞 k) (𝓞 L))
  constructor
  · rintro ⟨a, ha⟩ v
    have hI_eq : (I.1 : FractionalIdeal (𝓞 L)⁰ L) =
        FractionalIdeal.extended L hf_sub (toPrincipalIdeal (𝓞 k) k a : FractionalIdeal (𝓞 k)⁰ k) :=
      by rw [← ha, MonoidHom.comp_apply, extended_toPrincipalIdeal hf_sub a]
    rw [hI_eq, FractionalIdeal.count_extended, hwRam v,
      (ramifiedSupport_prime_props hdeg v.2).2.2 (wRam v) (hwRam v), Nat.cast_ofNat]
    exact dvd_mul_right 2 _
  · intro heven
    choose wAny hwAny using HeightOneSpectrum.under_surjective (𝓞 k) (𝓞 L)
    let m : HeightOneSpectrum (𝓞 k) → ℤ := fun v ↦
      if hv : v ∈ R then FractionalIdeal.count L (wRam ⟨v, hv⟩) (I.1 : FractionalIdeal (𝓞 L)⁰ L) / 2
      else FractionalIdeal.count L (wAny v) (I.1 : FractionalIdeal (𝓞 L)⁰ L)
    have hm_fin : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 k) ↦
        v.unitOfPrime k ^ m v).Finite := by
      refine ((Filter.eventually_cofinite.mp
        (FractionalIdeal.finite_factors (I.1 : FractionalIdeal (𝓞 L)⁰ L))).image
          (HeightOneSpectrum.under (𝓞 k))).subset fun v hv ↦ ?_
      have hm_ne : m v ≠ 0 := fun h0 ↦ Function.mem_mulSupport.mp hv (by rw [h0, zpow_zero])
      by_cases hvR : v ∈ R
      · simp only [m, hvR, ↓reduceDIte] at hm_ne
        exact ⟨wRam ⟨v, hvR⟩, fun hc0 ↦ hm_ne (by rw [hc0]; norm_num), hwRam ⟨v, hvR⟩⟩
      · simp only [m, hvR, ↓reduceDIte] at hm_ne
        exact ⟨wAny v, hm_ne, hwAny v⟩
    let J : (FractionalIdeal (𝓞 k)⁰ k)ˣ := ∏ᶠ v : HeightOneSpectrum (𝓞 k), v.unitOfPrime k ^ m v
    obtain ⟨a, ha⟩ := toPrincipalIdeal_surjective_of_pid J
    refine ⟨a, Units.ext ?_⟩
    change (toPrincipalIdeal (𝓞 L) L (Units.map (algebraMap k L : k →* L) a) :
      FractionalIdeal (𝓞 L)⁰ L) = (I.1 : FractionalIdeal (𝓞 L)⁰ L)
    rw [← extended_toPrincipalIdeal hf_sub a, ha]
    let U : (FractionalIdeal (𝓞 L)⁰ L)ˣ :=
      Units.map (FractionalIdeal.extendedHom L (𝓞 L)).toMonoidHom J
    have hU : (U : FractionalIdeal (𝓞 L)⁰ L) =
        FractionalIdeal.extended L hf_sub (J : FractionalIdeal (𝓞 k)⁰ k) :=
      FractionalIdeal.extendedHom'_apply L hf_sub _
    rw [← hU]
    refine congrArg Units.val (FractionalIdeal.units_ext_count fun u ↦ ?_)
    rw [hU, FractionalIdeal.count_extended, count_finprod_unitOfPrime (u.under (𝓞 k)) m hm_fin]
    set v₀ := u.under (𝓞 k)
    by_cases huR : v₀ ∈ R
    · have props := ramifiedSupport_prime_props hdeg huR
      rw [props.2.2 u rfl]; simp only [m, huR, ↓reduceDIte, Nat.cast_ofNat]
      conv_rhs => rw [props.2.1 u (wRam ⟨v₀, huR⟩) rfl (hwRam ⟨v₀, huR⟩)]
      exact Int.mul_ediv_cancel' (heven ⟨v₀, huR⟩)
    · have props := notMem_ramifiedSupport_prime_props hdeg hσ huR
      rw [props.1 u rfl]; simp only [m, huR, ↓reduceDIte, Nat.cast_one, one_mul]
      rcases props.2 (wAny v₀) u (hwAny v₀) rfl with h1 | h2
      · conv_rhs => rw [h1]
      · conv_rhs => rw [h2, ← count_conjIdeal hdeg σ (wAny v₀) I.1, (I.2 : conjIdeal σ I.1 = I.1)]

private lemma relIndex_extPrinIdeals_invIdeals [IsGalois k L] [IsPrincipalIdealRing (𝓞 k)]
    (hdeg : Module.finrank k L = 2) {σ : L ≃ₐ[k] L} (hσ : σ ≠ 1) :
    (extPrinIdeals k L).relIndex (invIdeals σ) =
      2 ^ (TauCeti.NumberField.ramifiedSupport k L).card := by
  classical
  let R := TauCeti.NumberField.ramifiedSupport k L
  choose wRam hwRam using fun v : R ↦ (ramifiedSupport_prime_props hdeg v.2).1
  have hwRam_fixed : ∀ v : R, conjPrime σ (wRam v) = wRam v := fun v ↦
    (ramifiedSupport_prime_props hdeg v.2).2.1 _ _
      ((conjPrime_under σ (wRam v)).trans (hwRam v)) (hwRam v)
  have hwRam_inj : Function.Injective wRam := fun v₁ v₂ h ↦
    Subtype.ext ((hwRam v₁).symm.trans ((congrArg (HeightOneSpectrum.under (𝓞 k)) h).trans
      (hwRam v₂)))
  let φ : invIdeals σ →* (R → Multiplicative (ZMod 2)) :=
    { toFun := fun I v ↦ Multiplicative.ofAdd
        ((FractionalIdeal.count L (wRam v) (I.1 : FractionalIdeal (𝓞 L)⁰ L) : ZMod 2))
      map_one' := by ext v; simp [FractionalIdeal.count_one]
      map_mul' := fun I J ↦ by
        ext v; simp [FractionalIdeal.count_mul L (wRam v) (Units.ne_zero I.1) (Units.ne_zero J.1),
          ofAdd_add] }
  have hsurj : Function.Surjective φ := fun f ↦ by
    let g : R → ℤ := fun v ↦ (Multiplicative.toAdd (f v)).val
    let I : (FractionalIdeal (𝓞 L)⁰ L)ˣ := ∏ v : R, (wRam v).unitOfPrime L ^ g v
    have hI_inv : I ∈ invIdeals σ := by
      change conjIdeal σ I = I
      simp only [I, map_prod, map_zpow, conjIdeal_unitOfPrime, hwRam_fixed]
    refine ⟨⟨I, hI_inv⟩, funext fun v₀ ↦ ?_⟩
    have hm := congrArg Multiplicative.toAdd (map_prod (countUnitHom L (wRam v₀))
      (fun v : R ↦ (wRam v).unitOfPrime L ^ g v) Finset.univ)
    simp only [countUnitHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, toAdd_prod] at hm
    have hterm : ∀ v ∈ (Finset.univ : Finset R), FractionalIdeal.count L (wRam v₀)
        (((wRam v).unitOfPrime L ^ g v : (FractionalIdeal (𝓞 L)⁰ L)ˣ) : FractionalIdeal (𝓞 L)⁰ L) =
        if v = v₀ then g v₀ else 0 := fun v _ ↦ by
      rw [Units.val_zpow_eq_zpow_val, HeightOneSpectrum.coe_unitOfPrime,
        FractionalIdeal.count_zpow, FractionalIdeal.count_maximal]
      by_cases hvv : v = v₀
      · subst hvv; simp
      · rw [ite_eq_right (fun he ↦ hvv (hwRam_inj he)), ite_eq_right hvv, mul_zero]
    have hcnt : FractionalIdeal.count L (wRam v₀) (I : FractionalIdeal (𝓞 L)⁰ L) = g v₀ := by
      rw [hm, Finset.sum_congr rfl hterm, Finset.sum_ite_eq' Finset.univ v₀]; simp
    change Multiplicative.ofAdd
      ((FractionalIdeal.count L (wRam v₀) (I : FractionalIdeal (𝓞 L)⁰ L) : ZMod 2)) = f v₀
    rw [hcnt]; simp [g]
  have hker : φ.ker = (extPrinIdeals k L).subgroupOf (invIdeals σ) := by
    ext I
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf,
      mem_extPrinIdeals_iff_even_ramified_count hdeg hσ wRam hwRam I]
    refine ⟨fun hφ0 v ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
      (congrArg Multiplicative.toAdd (congrFun hφ0 v)), fun heven ↦ funext fun v ↦ ?_⟩
    obtain ⟨c, hc⟩ := heven v
    change Multiplicative.ofAdd
      ((FractionalIdeal.count L (wRam v) (I.1 : FractionalIdeal (𝓞 L)⁰ L) : ZMod 2)) = 1
    rw [hc, Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul, ofAdd_zero]
  rw [Subgroup.relIndex, Subgroup.index, ← hker,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_multiplicative, ZMod.card,
    Fintype.card_coe]

/-! ### 3. Principal invariant ideals and quadratic Hilbert's Theorem 90 -/

private noncomputable def unitAugHom (σ : L ≃ₐ[k] L) : (𝓞 L)ˣ →* (𝓞 L)ˣ where
  toFun u := (σ • u) * u⁻¹
  map_one' := by simp
  map_mul' u v := by rw [smul_mul', mul_inv, mul_mul_mul_comm]

private noncomputable abbrev unitAugSubgroup (σ : L ≃ₐ[k] L) : Subgroup (𝓞 L)ˣ :=
  (unitAugHom σ).range

private lemma unitNormRange_le_relUnitNormSubgroup :
    unitNormRange k L ≤ relUnitNormSubgroup k L := by
  rintro _ ⟨v, rfl⟩
  exact (mem_relUnitNormSubgroup_iff _).mpr
    ⟨(v : L), (Algebra.algebraMap_intNorm (A := 𝓞 k) (B := 𝓞 L) (K := k) (L := L) (v : 𝓞 L)).symm⟩

private lemma mem_unitNormOneSubgroup_iff (hdeg : Module.finrank k L = 2)
    {σ : L ≃ₐ[k] L} (hσ : σ ≠ 1) (u : (𝓞 L)ˣ) :
    u ∈ unitNormOneSubgroup k L ↔ u * (σ • u) = 1 := by
  rw [MonoidHom.mem_ker, Units.ext_iff, Units.ext_iff]
  change Algebra.intNorm (𝓞 k) (𝓞 L) (u : 𝓞 L) = 1 ↔ (u : 𝓞 L) * ((σ • u : (𝓞 L)ˣ) : 𝓞 L) = 1
  rw [← (FaithfulSMul.algebraMap_injective (𝓞 k) (𝓞 L)).eq_iff, map_one,
    algebraMap_intNorm_eq_mul_aut hdeg hσ (u : 𝓞 L)]; rfl

private lemma exists_base_unit_of_algebraMap_eq {F E : Type*} [Field F] [Field E] [Algebra F E]
    (b : Fˣ) (w : (𝓞 E)ˣ) (hbw : algebraMap F E (b : F) = (w : E)) :
    ∃ u₀ : (𝓞 F)ˣ, (u₀ : F) = (b : F) := by
  have hbw_u : Units.map (algebraMap F E : F →* E) b =
      Units.map (algebraMap (𝓞 E) E).toMonoidHom w := Units.ext hbw
  have hw_int : IsIntegral ℤ (w : E) := RingOfIntegers.isIntegral_coe w.1
  rw [← hbw] at hw_int
  have hb_int : IsIntegral ℤ (b : F) := isIntegral_algebraMap_iff.mp hw_int
  have hbinv_w : algebraMap F E ((b⁻¹ : Fˣ) : F) = ((w⁻¹ : (𝓞 E)ˣ) : E) := by
    simpa [← map_inv] using congrArg (fun z : Eˣ ↦ ((z⁻¹ : Eˣ) : E)) hbw_u
  have hwinv_int : IsIntegral ℤ ((w⁻¹ : (𝓞 E)ˣ) : E) := RingOfIntegers.isIntegral_coe (w⁻¹).1
  rw [← hbinv_w] at hwinv_int
  have hbinv_int : IsIntegral ℤ ((b⁻¹ : Fˣ) : F) := isIntegral_algebraMap_iff.mp hwinv_int
  exact ⟨Units.mkOfMulEqOne ⟨(b : F), hb_int⟩ ⟨((b⁻¹ : Fˣ) : F), hbinv_int⟩
    (RingOfIntegers.ext b.mul_inv), rfl⟩

omit [NumberField k] [NumberField L] in
private lemma hilbert90_quadratic (hdeg : Module.finrank k L = 2)
    {σ : L ≃ₐ[k] L} (hσ : σ ≠ 1) (γ : Lˣ) (hγ : (γ : L) * σ (γ : L) = 1) :
    ∃ β : Lˣ, Units.map σ.toRingHom.toMonoidHom β * β⁻¹ = γ := by
  have : Algebra.IsQuadraticExtension k L := ⟨hdeg⟩
  have hσσ : ∀ x : L, σ (σ x) = x :=
    fun x ↦ AlgEquiv.congr_fun (Algebra.IsQuadraticExtension.algEquiv_mul_self k L σ) x
  by_cases hneg1 : (γ : L) = -1
  · obtain ⟨θ, hθ⟩ : ∃ θ : L, σ θ ≠ θ := by by_contra! hall; exact hσ (AlgEquiv.ext hall)
    have hb0 : σ θ - θ ≠ 0 := sub_ne_zero.mpr hθ
    refine ⟨Units.mk0 (σ θ - θ) hb0, Units.ext ?_⟩
    change σ (σ θ - θ) * (σ θ - θ)⁻¹ = (γ : L)
    rw [map_sub, hσσ θ, show θ - σ θ = -(σ θ - θ) by ring, neg_mul, mul_inv_cancel₀ hb0, hneg1]
  · have hb0 : (1 : L) + (γ : L)⁻¹ ≠ 0 := fun h0 ↦ hneg1 <|
      inv_injective ((eq_neg_of_add_eq_zero_right h0).trans (by norm_num))
    refine ⟨Units.mk0 (1 + (γ : L)⁻¹) hb0, Units.ext ?_⟩
    change σ (1 + (γ : L)⁻¹) * (1 + (γ : L)⁻¹)⁻¹ = (γ : L)
    rw [map_add, map_one, map_inv₀, inv_eq_of_mul_eq_one_left hγ,
      show (1 : L) + (γ : L) = (γ : L) * (1 + (γ : L)⁻¹) by
        rw [mul_add, mul_one, mul_inv_cancel₀ γ.ne_zero, add_comm],
      mul_inv_cancel_right₀ hb0]

private lemma relIndex_extPrinIdeals_prinInvIdeals (hdeg : Module.finrank k L = 2)
    {σ : L ≃ₐ[k] L} (hσ : σ ≠ 1) :
    (extPrinIdeals k L).relIndex ((toPrincipalIdeal (𝓞 L) L).range ⊓ invIdeals σ) =
      (unitAugSubgroup σ).relIndex (unitNormOneSubgroup k L) := by
  have : Algebra.IsQuadraticExtension k L := ⟨hdeg⟩
  let prinInv : Subgroup Lˣ := (invIdeals σ).comap (toPrincipalIdeal (𝓞 L) L)
  have hex : ∀ β : prinInv, ∃ u : (𝓞 L)ˣ,
      Units.map (algebraMap (𝓞 L) L).toMonoidHom u =
        Units.map σ.toRingHom.toMonoidHom β.1 * β.1⁻¹ := fun β ↦ by
    apply (FractionalIdeal.toPrincipalIdeal_eq_one_iff (R := 𝓞 L) _).mp
    rw [map_mul, map_inv, ← conjIdeal_toPrincipalIdeal,
      (β.2 : conjIdeal σ (toPrincipalIdeal (𝓞 L) L β.1) = _), mul_inv_cancel]
  choose uOf huOf using hex
  have huOf_val : ∀ β : prinInv, (uOf β : L) = σ (β.1 : L) * (β.1 : L)⁻¹ :=
    fun β ↦ by simpa using congrArg Units.val (huOf β)
  let ψ : prinInv →* (𝓞 L)ˣ :=
    { toFun := uOf
      map_one' := Units.ext <| RingOfIntegers.coe_injective <| by
        change (uOf 1 : L) = 1; rw [huOf_val]; simp
      map_mul' := fun x y ↦ Units.ext <| RingOfIntegers.coe_injective <| by
        change (uOf (x * y) : L) = (uOf x : L) * (uOf y : L)
        rw [huOf_val, huOf_val, huOf_val]; simp; ring }
  have hmap_ψ : Subgroup.map ψ ⊤ = unitNormOneSubgroup k L := by
    ext u; rw [Subgroup.mem_map]
    constructor
    · rintro ⟨β, -, rfl⟩
      rw [mem_unitNormOneSubgroup_iff hdeg hσ]
      apply Units.ext; apply RingOfIntegers.coe_injective
      change (uOf β : L) * algebraMap (𝓞 L) L (σ • (uOf β : 𝓞 L)) = 1
      have hσσ : σ (σ (β.1 : L)) = (β.1 : L) :=
        AlgEquiv.congr_fun (Algebra.IsQuadraticExtension.algEquiv_mul_self k L σ) (β.1 : L)
      rw [NumberField.algebraMap_smul_eq_apply, huOf_val β, map_mul, map_inv₀, hσσ]
      have hne : (β.1 : L) ≠ 0 := β.1.ne_zero
      have hσne : σ (β.1 : L) ≠ 0 := (map_ne_zero σ).mpr hne
      field_simp
    · intro hu
      have hu1 : (u : L) * σ (u : L) = 1 := by
        have hc := congrArg (fun x : (𝓞 L)ˣ ↦ (x : L))
          ((mem_unitNormOneSubgroup_iff hdeg hσ u).mp hu)
        simpa only [Units.val_mul, Units.val_one, map_mul, map_one,
          show ((σ • u : (𝓞 L)ˣ) : L) = σ (u : L) from
            NumberField.algebraMap_smul_eq_apply σ (u : 𝓞 L)] using hc
      obtain ⟨β, hβ⟩ := hilbert90_quadratic hdeg hσ
        (Units.map (algebraMap (𝓞 L) L).toMonoidHom u) hu1
      have hβ_mem : β ∈ prinInv := by
        change conjIdeal σ (toPrincipalIdeal (𝓞 L) L β) = toPrincipalIdeal (𝓞 L) L β
        rw [conjIdeal_toPrincipalIdeal, ← mul_inv_eq_one, ← map_inv, ← map_mul, hβ]
        exact (FractionalIdeal.toPrincipalIdeal_eq_one_iff (R := 𝓞 L) _).mpr ⟨u, rfl⟩
      refine ⟨⟨β, hβ_mem⟩, Subgroup.mem_top _, Units.ext (RingOfIntegers.coe_injective ?_)⟩
      change (uOf ⟨β, hβ_mem⟩ : L) = (u : L)
      rw [huOf_val]; simpa using congrArg Units.val hβ
  have hcomap_ψ : (unitAugSubgroup σ).comap ψ =
      ((extPrinIdeals k L).comap (toPrincipalIdeal (𝓞 L) L)).subgroupOf prinInv := by
    ext β
    rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf, Subgroup.mem_comap]
    have u_inv : ∀ w : (𝓞 L)ˣ, (algebraMap (𝓞 L) L) ((w⁻¹ : (𝓞 L)ˣ) : 𝓞 L) = ((w : L))⁻¹ :=
      fun w ↦ eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
    constructor
    · rintro ⟨v, hv⟩
      have hval : σ (β.1 : L) * (β.1 : L)⁻¹ = σ (v : L) * (v : L)⁻¹ := by
        have hc := congrArg (fun x : (𝓞 L)ˣ ↦ (x : L)) hv.symm
        rw [show ψ β = uOf β from rfl, huOf_val β] at hc
        simpa only [unitAugHom, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul, map_mul, u_inv v,
          show ((σ • v : (𝓞 L)ˣ) : L) = σ (v : L) from
            NumberField.algebraMap_smul_eq_apply σ (v : 𝓞 L)] using hc
      let z : Lˣ := β.1 * (Units.map (algebraMap (𝓞 L) L).toMonoidHom v)⁻¹
      have hz_fix : σ (z : L) = (z : L) := by
        have hb0 : (β.1 : L) ≠ 0 := β.1.ne_zero
        have hv0 : (v : L) ≠ 0 := (Units.map (algebraMap (𝓞 L) L).toMonoidHom v).ne_zero
        have hσv0 : σ (v : L) ≠ 0 := (map_ne_zero σ).mpr hv0
        have hz_val : (z : L) = (β.1 : L) * (v : L)⁻¹ := by simp [z]
        rw [hz_val, map_mul, map_inv₀]
        calc
          σ (β.1 : L) * (σ (v : L))⁻¹ =
              (σ (β.1 : L) * (β.1 : L)⁻¹) * (β.1 : L) * (σ (v : L))⁻¹ := by field_simp
          _ = (σ (v : L) * (v : L)⁻¹) * (β.1 : L) * (σ (v : L))⁻¹ := by rw [hval]
          _ = (β.1 : L) * (v : L)⁻¹ := by field_simp
      obtain ⟨a, ha⟩ :=
        (Algebra.IsQuadraticExtension.mem_range_algebraMap_iff_apply_eq_self k L hσ).mpr hz_fix
      have ha0 : a ≠ 0 := by rintro rfl; exact z.ne_zero (ha.symm.trans (map_zero _))
      refine ⟨Units.mk0 a ha0, ?_⟩
      have hv1 : toPrincipalIdeal (𝓞 L) L (Units.map (algebraMap (𝓞 L) L).toMonoidHom v) = 1 :=
        (FractionalIdeal.toPrincipalIdeal_eq_one_iff (R := 𝓞 L) _).mpr ⟨v, rfl⟩
      rw [MonoidHom.comp_apply, show Units.map (algebraMap k L : k →* L) (Units.mk0 a ha0) = z from
        Units.ext ha, map_mul, map_inv, hv1, inv_one, mul_one]
    · rintro ⟨a, ha⟩
      rw [MonoidHom.comp_apply] at ha
      obtain ⟨v, hv⟩ := (FractionalIdeal.toPrincipalIdeal_eq_one_iff (R := 𝓞 L) _).mp
        (by rw [map_mul, map_inv, ha, mul_inv_cancel] :
          toPrincipalIdeal (𝓞 L) L (β.1 * (Units.map (algebraMap k L : k →* L) a)⁻¹) = 1)
      refine ⟨v, Units.ext (RingOfIntegers.coe_injective ?_)⟩
      have hvL : (v : L) = (β.1 : L) * (algebraMap k L (a : k))⁻¹ := by
        simpa using congrArg Units.val hv
      have ha0 : algebraMap k L (a : k) ≠ 0 := (Units.map (algebraMap k L : k →* L) a).ne_zero
      have haug : ((unitAugHom σ v : (𝓞 L)ˣ) : L) = σ (v : L) * (v : L)⁻¹ := by
        simp [unitAugHom, NumberField.algebraMap_smul_eq_apply, u_inv v]
      change ((unitAugHom σ v : (𝓞 L)ˣ) : L) = (ψ β : L)
      rw [haug, show ψ β = uOf β from rfl, huOf_val β, hvL, map_mul, map_inv₀, σ.commutes (a : k)]
      field_simp
  rw [← hmap_ψ, ← Subgroup.relIndex_comap, Subgroup.relIndex_top_right, hcomap_ψ]
  change _ = ((extPrinIdeals k L).comap (toPrincipalIdeal (𝓞 L) L)).relIndex prinInv
  rw [Subgroup.relIndex_comap, Subgroup.map_comap_eq]

/-! ### 4. Ambiguous ideal classes modulo invariant classes -/

omit [NumberField k] in
private lemma exists_ideal_conj_mul_inv_eq_toPrincipalIdeal (hdeg : Module.finrank k L = 2)
    (σ : L ≃ₐ[k] L) (α : Lˣ)
    (hα : toPrincipalIdeal (𝓞 L) L α * conjIdeal σ (toPrincipalIdeal (𝓞 L) L α) = 1) :
    ∃ I : (FractionalIdeal (𝓞 L)⁰ L)ˣ,
      conjIdeal σ I * I⁻¹ = toPrincipalIdeal (𝓞 L) L α := by
  classical
  have hinv := conjPrime_involutive hdeg σ
  have hsum : ∀ w : HeightOneSpectrum (𝓞 L),
      FractionalIdeal.count L w (toPrincipalIdeal (𝓞 L) L α : FractionalIdeal (𝓞 L)⁰ L) +
        FractionalIdeal.count L (conjPrime σ w)
          (toPrincipalIdeal (𝓞 L) L α : FractionalIdeal (𝓞 L)⁰ L) = 0 := fun w ↦ by
    have hc := congrArg (fun J : (FractionalIdeal (𝓞 L)⁰ L)ˣ ↦
      FractionalIdeal.count L w (J : FractionalIdeal (𝓞 L)⁰ L)) hα
    simpa only [Units.val_mul, Units.val_one, FractionalIdeal.count_one,
      FractionalIdeal.count_mul L w (Units.ne_zero _) (Units.ne_zero _),
      count_conjIdeal hdeg σ w] using hc
  let e : HeightOneSpectrum (𝓞 L) → ℤ := fun w ↦
    if WellOrderingRel w (conjPrime σ w) then
      -FractionalIdeal.count L w (toPrincipalIdeal (𝓞 L) L α : FractionalIdeal (𝓞 L)⁰ L)
    else 0
  have he_fin : (Function.mulSupport fun w : HeightOneSpectrum (𝓞 L) ↦
      w.unitOfPrime L ^ e w).Finite :=
    (Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors
      (toPrincipalIdeal (𝓞 L) L α : FractionalIdeal (𝓞 L)⁰ L))).subset fun w hw hw0 ↦
        Function.mem_mulSupport.mp hw (by simp only [e, hw0, neg_zero, ite_self, zpow_zero])
  let I : (FractionalIdeal (𝓞 L)⁰ L)ˣ := ∏ᶠ w : HeightOneSpectrum (𝓞 L), w.unitOfPrime L ^ e w
  refine ⟨I, FractionalIdeal.units_ext_count fun w ↦ ?_⟩
  rw [Units.val_mul, FractionalIdeal.count_mul L w (Units.ne_zero _) (Units.ne_zero _),
    Units.val_inv_eq_inv_val, FractionalIdeal.count_inv, count_conjIdeal hdeg σ w I,
    count_finprod_unitOfPrime (conjPrime σ w) e he_fin, count_finprod_unitOfPrime w e he_fin]
  rcases trichotomous_of WellOrderingRel w (conjPrime σ w) with hlt | heq | hgt
  · simp only [e, hinv w, hlt, asymm_of WellOrderingRel hlt, ↓reduceIte]; ring
  · have h0 := hsum w; rw [← heq] at h0
    simp only [e, ← heq, irrefl_of WellOrderingRel w, ↓reduceIte]; omega
  · have hgt' : WellOrderingRel (conjPrime σ w) (conjPrime σ (conjPrime σ w)) := by rwa [hinv w]
    have h0 := hsum w
    simp only [e, hgt', asymm_of WellOrderingRel hgt, ↓reduceIte]; omega

private lemma mem_ambIdeals_iff (hdeg : Module.finrank k L = 2)
    {σ : L ≃ₐ[k] L} (hσ : σ ≠ 1) (I : (FractionalIdeal (𝓞 L)⁰ L)ˣ) :
    I ∈ ambIdeals k L ↔ conjIdeal σ I * I⁻¹ ∈ (toPrincipalIdeal (𝓞 L) L).range := by
  have : Algebra.IsQuadraticExtension k L := ⟨hdeg⟩
  let mkL : (FractionalIdeal (𝓞 L)⁰ L)ˣ →* ClassGroup (𝓞 L) := ClassGroup.mk L
  have hmk_conj : ∀ φ : L ≃ₐ[k] L,
      ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv φ.toRingEquiv) (mkL I) =
        mkL (conjIdeal φ I) :=
    fun φ ↦ ClassGroup.mulEquiv_mk L (RingOfIntegers.mapRingEquiv φ.toRingEquiv) I
  rw [Subgroup.mem_comap, mem_ambiguousClasses_iff, ← ker_classGroupMk L, MonoidHom.mem_ker,
    map_mul, map_inv, mul_inv_eq_one]
  refine ⟨fun h ↦ (hmk_conj σ).symm.trans (h σ), fun h φ ↦ ?_⟩
  rcases Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq k L hσ φ with rfl | rfl
  · rw [show (1 : L ≃ₐ[k] L).toRingEquiv = RingEquiv.refl L from rfl,
      RingOfIntegers.mapRingEquiv_refl, ClassGroup.mulEquiv_refl_apply]
  · exact (hmk_conj φ).trans h

omit [NumberField k] in
private lemma card_ambiguousClasses_eq_relIndex_ambIdeals :
    Nat.card (ambiguousClasses k L) =
      (toPrincipalIdeal (𝓞 L) L).range.relIndex (ambIdeals k L) := by
  let mkL : (FractionalIdeal (𝓞 L)⁰ L)ˣ →* ClassGroup (𝓞 L) := ClassGroup.mk L
  have hmk_surj : Function.Surjective mkL := fun c ↦ by
    obtain ⟨J, rfl⟩ := ClassGroup.mk0_surjective c
    exact ⟨FractionalIdeal.mk0 L J, ClassGroup.mk_mk0 L J⟩
  have h1 := Subgroup.relIndex_comap (⊥ : Subgroup (ClassGroup (𝓞 L))) mkL (ambIdeals k L)
  rw [Subgroup.map_comap_eq_self_of_surjective hmk_surj] at h1
  have hbot : (⊥ : Subgroup (ClassGroup (𝓞 L))).relIndex (ambiguousClasses k L) =
      Nat.card (ambiguousClasses k L) := by
    rw [Subgroup.relIndex, Subgroup.bot_subgroupOf, Subgroup.index_bot]
  have hker' : (⊥ : Subgroup (ClassGroup (𝓞 L))).comap mkL = (toPrincipalIdeal (𝓞 L) L).range :=
    ker_classGroupMk L
  rw [← hbot, ← h1, hker']

private lemma relIndex_sup_invIdeals_ambIdeals (hdeg : Module.finrank k L = 2)
    {σ : L ≃ₐ[k] L} (hσ : σ ≠ 1) :
    ((toPrincipalIdeal (𝓞 L) L).range ⊔ invIdeals σ).relIndex (ambIdeals k L) =
      (unitNormRange k L).relIndex (relUnitNormSubgroup k L) := by
  have : Algebra.IsQuadraticExtension k L := ⟨hdeg⟩
  let P : Subgroup (FractionalIdeal (𝓞 L)⁰ L)ˣ := (toPrincipalIdeal (𝓞 L) L).range
  let roof : Subgroup ((FractionalIdeal (𝓞 L)⁰ L)ˣ × Lˣ) :=
    { carrier := {p | conjIdeal σ p.1 * p.1⁻¹ = toPrincipalIdeal (𝓞 L) L p.2}
      one_mem' := by simp
      mul_mem' := fun {p q} (hp : conjIdeal σ p.1 * p.1⁻¹ = _)
          (hq : conjIdeal σ q.1 * q.1⁻¹ = _) ↦ by
        change conjIdeal σ (p.1 * q.1) * (p.1 * q.1)⁻¹ = toPrincipalIdeal (𝓞 L) L (p.2 * q.2)
        rw [map_mul, map_mul, mul_inv, mul_mul_mul_comm, hp, hq]
      inv_mem' := fun {p} (hp : conjIdeal σ p.1 * p.1⁻¹ = _) ↦ by
        change conjIdeal σ p.1⁻¹ * (p.1⁻¹)⁻¹ = toPrincipalIdeal (𝓞 L) L p.2⁻¹
        rw [map_inv, map_inv, ← mul_inv, hp] }
  let π₁ : roof →* (FractionalIdeal (𝓞 L)⁰ L)ˣ := (MonoidHom.fst _ _).comp roof.subtype
  have hnorm_unit : ∀ p : roof, ∃ u : (𝓞 k)ˣ, (u : k) = Algebra.norm k (p.1.2 : L) := fun p ↦ by
    have hp : conjIdeal σ p.1.1 * p.1.1⁻¹ = toPrincipalIdeal (𝓞 L) L p.1.2 := p.2
    obtain ⟨w, hw⟩ := (FractionalIdeal.toPrincipalIdeal_eq_one_iff (R := 𝓞 L) _).mp
      (by rw [map_mul, ← conjIdeal_toPrincipalIdeal, ← hp, map_mul, map_inv,
            conjIdeal_involutive hdeg σ p.1.1]; group :
        toPrincipalIdeal (𝓞 L) L (p.1.2 * Units.map σ.toRingHom.toMonoidHom p.1.2) = 1)
    refine exists_base_unit_of_algebraMap_eq (Units.map (Algebra.norm k : L →* k) p.1.2) w ?_
    change algebraMap k L (Algebra.norm k (p.1.2 : L)) = (w : L)
    rw [Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul k L hσ (p.1.2 : L)]
    simpa using (congrArg Units.val hw).symm
  choose uNorm huNorm using hnorm_unit
  let π₂ : roof →* (𝓞 k)ˣ :=
    { toFun := uNorm
      map_one' := Units.ext <| RingOfIntegers.coe_injective <| by
        change (uNorm 1 : k) = 1; rw [huNorm]; exact map_one (Algebra.norm k)
      map_mul' := fun p q ↦ Units.ext <| RingOfIntegers.coe_injective <| by
        change (uNorm (p * q) : k) = (uNorm p : k) * (uNorm q : k)
        rw [huNorm, huNorm, huNorm]; exact map_mul (Algebra.norm k) _ _ }
  have hmap_π₁ : Subgroup.map π₁ ⊤ = ambIdeals k L := by
    ext I; rw [Subgroup.mem_map, mem_ambIdeals_iff hdeg hσ]
    exact ⟨fun ⟨p, _, hpI⟩ ↦ ⟨p.1.2, hpI ▸ p.2.symm⟩,
      fun ⟨α, hα⟩ ↦ ⟨⟨(I, α), hα.symm⟩, Subgroup.mem_top _, rfl⟩⟩
  have hmap_π₂ : Subgroup.map π₂ ⊤ = relUnitNormSubgroup k L := by
    ext u; rw [Subgroup.mem_map, mem_relUnitNormSubgroup_iff]
    refine ⟨fun ⟨p, _, hp⟩ ↦ hp ▸ ⟨(p.1.2 : L), (huNorm p).symm⟩, fun ⟨x, hx⟩ ↦ ?_⟩
    have hx0 : x ≠ 0 := by
      rintro rfl; rw [Algebra.norm_zero] at hx
      exact (Units.map (algebraMap (𝓞 k) k).toMonoidHom u).ne_zero hx.symm
    let α : Lˣ := Units.mk0 x hx0
    have hα_prod : toPrincipalIdeal (𝓞 L) L α * conjIdeal σ (toPrincipalIdeal (𝓞 L) L α) = 1 := by
      rw [conjIdeal_toPrincipalIdeal, ← map_mul]
      refine (FractionalIdeal.toPrincipalIdeal_eq_one_iff (R := 𝓞 L) _).mpr
        ⟨Units.map (algebraMap (𝓞 k) (𝓞 L)).toMonoidHom u, Units.ext ?_⟩
      change algebraMap (𝓞 L) L (algebraMap (𝓞 k) (𝓞 L) (u : 𝓞 k)) = x * σ x
      rw [← IsScalarTower.algebraMap_apply (𝓞 k) (𝓞 L) L,
        IsScalarTower.algebraMap_apply (𝓞 k) k L, ← hx,
        Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul k L hσ x]
    obtain ⟨I, hI⟩ := exists_ideal_conj_mul_inv_eq_toPrincipalIdeal hdeg σ α hα_prod
    refine ⟨⟨(I, α), hI⟩, Subgroup.mem_top _, Units.ext (RingOfIntegers.coe_injective ?_)⟩
    change (uNorm ⟨(I, α), hI⟩ : k) = (u : k); rw [huNorm]; exact hx
  have hcomap_eq : (P ⊔ invIdeals σ).comap π₁ = (unitNormRange k L).comap π₂ := by
    ext p; rw [Subgroup.mem_comap, Subgroup.mem_comap, Subgroup.mem_sup]
    constructor
    · rintro ⟨_, ⟨β, rfl⟩, J, hJ, hpJ⟩
      have hJ_fix : conjIdeal σ J = J := hJ
      have hp_eq : toPrincipalIdeal (𝓞 L) L p.1.2 =
          toPrincipalIdeal (𝓞 L) L (Units.map σ.toRingHom.toMonoidHom β * β⁻¹) := by
        rw [← p.2]; change conjIdeal σ (π₁ p) * (π₁ p)⁻¹ = _
        rw [← hpJ, map_mul, hJ_fix, conjIdeal_toPrincipalIdeal, map_mul, map_inv]; group
      obtain ⟨v, hv⟩ := (FractionalIdeal.toPrincipalIdeal_eq_one_iff (R := 𝓞 L) _).mp
        (by rw [map_mul, map_inv, hp_eq, mul_inv_cancel] :
          toPrincipalIdeal (𝓞 L) L (p.1.2 * (Units.map σ.toRingHom.toMonoidHom β * β⁻¹)⁻¹) = 1)
      refine ⟨v, Units.ext (RingOfIntegers.coe_injective ?_)⟩
      change algebraMap (𝓞 k) k (Algebra.intNorm (𝓞 k) (𝓞 L) (v : 𝓞 L)) = (uNorm p : k)
      rw [Algebra.algebraMap_intNorm (L := L), huNorm p]
      have hnorm_u := congrArg (Units.map (Algebra.norm k)) hv
      have hnorm_aut : Units.map (Algebra.norm k) (Units.map σ.toRingHom.toMonoidHom β) =
          Units.map (Algebra.norm k) β := Units.ext (Algebra.norm_eq_of_algEquiv σ (β : L))
      rw [map_mul, map_inv, map_mul, map_inv, hnorm_aut, mul_inv_cancel, inv_one,
        mul_one] at hnorm_u
      exact congrArg Units.val hnorm_u
    · rintro ⟨v, hv⟩
      let γ : Lˣ := p.1.2 * (Units.map (algebraMap (𝓞 L) L).toMonoidHom v)⁻¹
      have hγ_norm1 : Units.map (Algebra.norm k : L →* k) γ = 1 := by
        rw [show γ = p.1.2 * (Units.map (algebraMap (𝓞 L) L).toMonoidHom v)⁻¹ from rfl,
          map_mul, map_inv, mul_inv_eq_one]
        apply Units.ext
        change Algebra.norm k (p.1.2 : L) = Algebra.norm k (algebraMap (𝓞 L) L (v : 𝓞 L))
        rw [← huNorm p, ← Algebra.algebraMap_intNorm (A := 𝓞 k) (B := 𝓞 L) (K := k) (L := L)]
        exact (congrArg (fun x : (𝓞 k)ˣ ↦ (x : k)) hv).symm
      have hγ1 : (γ : L) * σ (γ : L) = 1 := by
        rw [← Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul k L hσ (γ : L),
          show Algebra.norm k (γ : L) = 1 from congrArg Units.val hγ_norm1, map_one]
      obtain ⟨β, hβ⟩ := hilbert90_quadratic hdeg hσ γ hγ1
      have hp_α : toPrincipalIdeal (𝓞 L) L p.1.2 =
          conjIdeal σ (toPrincipalIdeal (𝓞 L) L β) * (toPrincipalIdeal (𝓞 L) L β)⁻¹ := by
        have hα_eq : p.1.2 = Units.map (algebraMap (𝓞 L) L).toMonoidHom v *
            (Units.map σ.toRingHom.toMonoidHom β * β⁻¹) := by rw [hβ]; simp [γ]
        have hv1 : toPrincipalIdeal (𝓞 L) L (Units.map (algebraMap (𝓞 L) L).toMonoidHom v) = 1 :=
          (FractionalIdeal.toPrincipalIdeal_eq_one_iff (R := 𝓞 L) _).mpr ⟨v, rfl⟩
        rw [hα_eq, map_mul, hv1, one_mul, map_mul, map_inv, conjIdeal_toPrincipalIdeal]
      let J : (FractionalIdeal (𝓞 L)⁰ L)ˣ := (toPrincipalIdeal (𝓞 L) L β)⁻¹ * p.1.1
      have hJ_inv : J ∈ invIdeals σ := by
        change conjIdeal σ ((toPrincipalIdeal (𝓞 L) L β)⁻¹ * p.1.1) =
          (toPrincipalIdeal (𝓞 L) L β)⁻¹ * p.1.1
        rw [map_mul, map_inv, eq_mul_of_div_eq p.2, hp_α]; group
      exact ⟨toPrincipalIdeal (𝓞 L) L β, ⟨β, rfl⟩, J, hJ_inv, by simp [J]; rfl⟩
  rw [← hmap_π₁, ← Subgroup.relIndex_comap, hcomap_eq, Subgroup.relIndex_comap, hmap_π₂]

private lemma card_ambiguousClasses_eq_relIndex_mul_relIndex (hdeg : Module.finrank k L = 2)
    {σ : L ≃ₐ[k] L} (hσ : σ ≠ 1) :
    Nat.card (ambiguousClasses k L) =
      ((toPrincipalIdeal (𝓞 L) L).range ⊓ invIdeals σ).relIndex (invIdeals σ) *
        (unitNormRange k L).relIndex (relUnitNormSubgroup k L) := by
  let P : Subgroup (FractionalIdeal (𝓞 L)⁰ L)ˣ := (toPrincipalIdeal (𝓞 L) L).range
  have hsup_le : P ⊔ invIdeals σ ≤ ambIdeals k L := sup_le
    (fun _ ⟨a, ha⟩ ↦ ha ▸ (mem_ambIdeals_iff hdeg hσ _).mpr
      ⟨Units.map σ.toRingHom.toMonoidHom a * a⁻¹,
        by rw [map_mul, map_inv, conjIdeal_toPrincipalIdeal]⟩)
    (fun I (hI : conjIdeal σ I = I) ↦ (mem_ambIdeals_iff hdeg hσ I).mpr
      (by rw [hI, mul_inv_cancel]; exact one_mem P))
  rw [card_ambiguousClasses_eq_relIndex_ambIdeals,
    ← Subgroup.relIndex_mul_relIndex P (P ⊔ invIdeals σ) (ambIdeals k L) le_sup_left hsup_le,
    Subgroup.relIndex_sup_left, ← Subgroup.inf_relIndex_right P (invIdeals σ),
    relIndex_sup_invIdeals_ambIdeals hdeg hσ]

/-! ### 5. Herbrand quotient of global units and Chevalley's formula -/

private lemma card_ramified_infinitePlaces [IsGalois k L] (hdeg : Module.finrank k L = 2) :
    {v : InfinitePlace k | ¬ v.IsUnramifiedIn L}.ncard =
      2 * Fintype.card (InfinitePlace k) - Fintype.card (InfinitePlace L) := by
  classical
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  have hcardL : Fintype.card (InfinitePlace L) =
      (Finset.univ.filter fun w : InfinitePlace k ↦ w.IsUnramifiedIn L).card * Module.finrank k L +
        (Finset.univ.filter fun w : InfinitePlace k ↦ w.IsUnramifiedIn L)ᶜ.card *
          (Module.finrank k L / 2) := by
    convert InfinitePlace.card_eq_card_isUnramifiedIn k L
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (InfinitePlace k))) (fun v ↦ v.IsUnramifiedIn L)
  rw [Finset.card_univ] at hpart
  have hcompl : (Finset.univ.filter fun w : InfinitePlace k ↦ w.IsUnramifiedIn L)ᶜ =
      Finset.univ.filter (fun v : InfinitePlace k ↦ ¬ v.IsUnramifiedIn L) := by ext v; simp
  rw [hdeg, hcompl] at hcardL; omega

private lemma fintype_card_infinitePlace_of_ringEquiv {F₁ F₂ : Type*} [Field F₁] [NumberField F₁]
    [Field F₂] [NumberField F₂] (e : F₁ ≃+* F₂) :
    Fintype.card (InfinitePlace F₁) = Fintype.card (InfinitePlace F₂) :=
  Fintype.card_congr
    { toFun := fun w ↦ w.comap e.symm.toRingHom
      invFun := fun w ↦ w.comap e.toRingHom
      left_inv := fun w ↦ by
        dsimp only; rw [← comap_comp, e.symm_toRingHom_comp_toRingHom, comap_id]
      right_inv := fun w ↦ by
        dsimp only; rw [← comap_comp, e.toRingHom_comp_symm_toRingHom, comap_id] }

private lemma unitHerbrand_index_eq_type0 {k₀ L₀ : Type} [Field k₀] [NumberField k₀]
    [Field L₀] [NumberField L₀] [Algebra k₀ L₀] [IsGalois k₀ L₀]
    (hdeg : Module.finrank k₀ L₀ = 2) {σ : L₀ ≃ₐ[k₀] L₀} (hσ : σ ≠ 1) :
    0 < (unitAugSubgroup σ).relIndex (unitNormOneSubgroup k₀ L₀) ∧
      2 * (unitNormRange k₀ L₀).index =
        2 ^ {v : InfinitePlace k₀ | ¬ v.IsUnramifiedIn L₀}.ncard *
          (unitAugSubgroup σ).relIndex (unitNormOneSubgroup k₀ L₀) := by
  classical
  have : Algebra.IsQuadraticExtension k₀ L₀ := ⟨hdeg⟩
  have hcardG : Nat.card (L₀ ≃ₐ[k₀] L₀) = 2 := (IsGalois.card_aut_eq_finrank k₀ L₀).trans hdeg
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsCyclic (L₀ ≃ₐ[k₀] L₀) := isCyclic_of_prime_card hcardG
  let M : Rep ℤ (L₀ ≃ₐ[k₀] L₀) := Rep.ofMulDistribMulAction (L₀ ≃ₐ[k₀] L₀) (𝓞 L₀)ˣ
  let eM : M ≃+ Additive (𝓞 L₀)ˣ := AddEquiv.refl (Additive (𝓞 L₀)ˣ)
  have hρ (g : L₀ ≃ₐ[k₀] L₀) (x : M) :
      eM (M.ρ g x) = Additive.ofMul (g • Additive.toMul (eM x)) := rfl
  have hrel_comap (H₁ H₂ : Subgroup (𝓞 L₀)ˣ) :
      (H₁.toAddSubgroup.comap eM.toAddMonoidHom).relIndex
        (H₂.toAddSubgroup.comap eM.toAddMonoidHom) = H₁.relIndex H₂ := by
    rw [AddSubgroup.relIndex_comap,
      AddSubgroup.map_comap_eq_self_of_surjective eM.surjective, Subgroup.relIndex_toAddSubgroup]
  have hherb : TauCeti.TateCohomology.herbrandQuotient M =
      (2 : ℚ) ^ (Finset.univ.filter fun v : InfinitePlace k₀ ↦ ¬ v.IsUnramifiedIn L₀).card /
        Module.finrank k₀ L₀ := by
    convert TauCeti.ClassFieldTheory.herbrandQuotient_units (K := k₀) (L := L₀)
  rw [hdeg] at hherb
  have hne0 : TauCeti.TateCohomology.herbrandQuotient M ≠ 0 := by rw [hherb]; positivity
  obtain ⟨_, hfin1⟩ :=
    TauCeti.TateCohomology.finite_tateCohomology_of_herbrandQuotient_ne_zero hne0
  have hnorm_apply (x : M) :
      eM (M.ρ.norm x) = Additive.ofMul (Additive.toMul (eM x) * (σ • Additive.toMul (eM x))) := by
    rw [Representation.norm, LinearMap.sum_apply, map_sum,
      Algebra.IsQuadraticExtension.univ_eq_pair k₀ L₀ hσ, Finset.sum_pair hσ.symm,
      hρ, hρ, one_smul, ← ofMul_mul]
  let ι : (𝓞 k₀)ˣ →* (𝓞 L₀)ˣ := Units.map (algebraMap (𝓞 k₀) (𝓞 L₀)).toMonoidHom
  have hι_inj : Function.Injective ι :=
    Units.map_injective (FaithfulSMul.algebraMap_injective (𝓞 k₀) (𝓞 L₀))
  have hι_norm (u : (𝓞 L₀)ˣ) : ι (unitNormHom k₀ L₀ u) = u * (σ • u) :=
    Units.ext (algebraMap_intNorm_eq_mul_aut hdeg hσ (u : 𝓞 L₀))
  have hinv_eq : M.ρ.invariants.toAddSubgroup =
      (Subgroup.map ι ⊤).toAddSubgroup.comap eM.toAddMonoidHom := by
    ext x; rw [Submodule.mem_toAddSubgroup, Representation.mem_invariants, AddSubgroup.mem_comap]
    change (∀ g : L₀ ≃ₐ[k₀] L₀, M.ρ g x = x) ↔ Additive.toMul (eM x) ∈ Subgroup.map ι ⊤
    constructor
    · intro hfix
      have hσx : σ • Additive.toMul (eM x) = Additive.toMul (eM x) :=
        Additive.ofMul.injective ((hρ σ x).symm.trans (congrArg eM (hfix σ)))
      have hL_fix : σ ((Additive.toMul (eM x) : (𝓞 L₀)ˣ) : L₀) =
          ((Additive.toMul (eM x) : (𝓞 L₀)ˣ) : L₀) := by
        rw [← NumberField.algebraMap_smul_eq_apply]; exact congrArg _ (congrArg Units.val hσx)
      obtain ⟨a, ha⟩ :=
        (Algebra.IsQuadraticExtension.mem_range_algebraMap_iff_apply_eq_self k₀ L₀ hσ).mpr hL_fix
      have ha0 : a ≠ 0 := by
        rintro rfl
        exact (Units.map (algebraMap (𝓞 L₀) L₀).toMonoidHom (Additive.toMul (eM x))).ne_zero
          (ha.symm.trans (map_zero _))
      obtain ⟨u₀, hu₀⟩ :=
        exists_base_unit_of_algebraMap_eq (Units.mk0 a ha0) (Additive.toMul (eM x)) ha
      refine ⟨u₀, Subgroup.mem_top _, Units.ext (RingOfIntegers.coe_injective ?_)⟩
      change algebraMap (𝓞 L₀) L₀ (algebraMap (𝓞 k₀) (𝓞 L₀) (u₀ : 𝓞 k₀)) = _
      rw [← IsScalarTower.algebraMap_apply (𝓞 k₀) (𝓞 L₀) L₀,
        IsScalarTower.algebraMap_apply (𝓞 k₀) k₀ L₀, hu₀]; exact ha
    · rintro ⟨u₀, -, hu₀⟩ g
      apply eM.injective; rw [hρ, ← ofMul_toMul (eM x), ← hu₀]
      apply congrArg Additive.ofMul; apply Units.ext; apply RingOfIntegers.coe_injective
      change algebraMap (𝓞 L₀) L₀ (g • algebraMap (𝓞 k₀) (𝓞 L₀) (u₀ : 𝓞 k₀)) =
        algebraMap (𝓞 L₀) L₀ (algebraMap (𝓞 k₀) (𝓞 L₀) (u₀ : 𝓞 k₀))
      rw [NumberField.algebraMap_smul_eq_apply,
        ← IsScalarTower.algebraMap_apply (𝓞 k₀) (𝓞 L₀) L₀,
        IsScalarTower.algebraMap_apply (𝓞 k₀) k₀ L₀, g.commutes]
  have hrange_eq : (LinearMap.range M.ρ.norm).toAddSubgroup =
      (Subgroup.map ι (unitNormRange k₀ L₀)).toAddSubgroup.comap eM.toAddMonoidHom := by
    ext x; rw [Submodule.mem_toAddSubgroup, LinearMap.mem_range, AddSubgroup.mem_comap]
    change (∃ y, M.ρ.norm y = x) ↔ Additive.toMul (eM x) ∈ Subgroup.map ι (unitNormRange k₀ L₀)
    refine ⟨fun ⟨y, hy⟩ ↦ ⟨unitNormHom k₀ L₀ (Additive.toMul (eM y)),
        ⟨Additive.toMul (eM y), rfl⟩, ?_⟩,
      fun ⟨_, ⟨v, rfl⟩, hv⟩ ↦ ⟨eM.symm (Additive.ofMul v), eM.injective ?_⟩⟩
    · rw [← hy, hι_norm, hnorm_apply, toMul_ofMul]
    · rw [hnorm_apply, eM.apply_symm_apply, toMul_ofMul, ← hι_norm, hv, ofMul_toMul]
  have hcard0 : Nat.card (tateCohomology M 0) = (unitNormRange k₀ L₀).index := by
    have heq : Nat.card (tateCohomology M 0) =
        (LinearMap.range M.ρ.norm).toAddSubgroup.relIndex M.ρ.invariants.toAddSubgroup :=
      Nat.card_congr (TauCeti.TateCohomology.H0IsoNormQuotient M).toLinearEquiv.toEquiv
    rw [heq, hrange_eq, hinv_eq, hrel_comap, ← Subgroup.relIndex_comap,
      Subgroup.relIndex_top_right, Subgroup.comap_map_eq_self_of_injective hι_inj]
  have hker_eq : (LinearMap.ker M.ρ.norm).toAddSubgroup =
      (unitNormOneSubgroup k₀ L₀).toAddSubgroup.comap eM.toAddMonoidHom := by
    ext x
    rw [Submodule.mem_toAddSubgroup, LinearMap.mem_ker, AddSubgroup.mem_comap,
      ← eM.injective.eq_iff, map_zero, hnorm_apply]
    change Additive.ofMul (Additive.toMul (eM x) * (σ • Additive.toMul (eM x))) = 0 ↔
      Additive.toMul (eM x) ∈ unitNormOneSubgroup k₀ L₀
    rw [← ofMul_one, Additive.ofMul.injective.eq_iff, mem_unitNormOneSubgroup_iff hdeg hσ]
  have hzpow (g : L₀ ≃ₐ[k₀] L₀) : g ∈ Subgroup.zpowers σ := by
    rcases Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq k₀ L₀ hσ g with rfl | rfl
    · exact ⟨0, zpow_zero σ⟩
    · exact ⟨1, zpow_one g⟩
  have hcoinv_eq : (Representation.Coinvariants.ker M.ρ).toAddSubgroup =
      (unitAugSubgroup σ).toAddSubgroup.comap eM.toAddMonoidHom := by
    rw [Representation.FiniteCyclicGroup.coinvariantsKer_eq_range M.ρ σ hzpow]
    ext x; rw [Submodule.mem_toAddSubgroup, LinearMap.mem_range, AddSubgroup.mem_comap]
    change (∃ y, M.ρ σ y - y = x) ↔ Additive.toMul (eM x) ∈ unitAugSubgroup σ
    refine ⟨fun ⟨y, hy⟩ ↦ ⟨Additive.toMul (eM y), ?_⟩,
      fun ⟨v, hv⟩ ↦ ⟨eM.symm (Additive.ofMul v), eM.injective (Additive.toMul.injective ?_)⟩⟩
    · rw [← hy, map_sub, hρ, toMul_sub, toMul_ofMul, div_eq_mul_inv]; rfl
    · rw [map_sub, hρ, eM.apply_symm_apply, toMul_sub, toMul_ofMul, toMul_ofMul, div_eq_mul_inv]
      exact hv
  have hcard1 : Nat.card (tateCohomology M (-1)) =
      (unitAugSubgroup σ).relIndex (unitNormOneSubgroup k₀ L₀) := by
    have heq : Nat.card (tateCohomology M (-1)) =
        (Representation.Coinvariants.ker M.ρ).toAddSubgroup.relIndex
          (LinearMap.ker M.ρ.norm).toAddSubgroup :=
      Nat.card_congr
        (TauCeti.TateCohomology.HNegOneIsoNormKernelQuotient M).toLinearEquiv.toEquiv
    rw [heq, hcoinv_eq, hker_eq, hrel_comap]
  have hpos1 : 0 < (unitAugSubgroup σ).relIndex (unitNormOneSubgroup k₀ L₀) := by
    rw [← hcard1]; exact @Nat.card_pos _ _ hfin1
  refine ⟨hpos1, ?_⟩
  rw [TauCeti.TateCohomology.herbrandQuotient_def, hcard0, hcard1] at hherb
  have hpos1_q : ((unitAugSubgroup σ).relIndex (unitNormOneSubgroup k₀ L₀) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hpos1.ne'
  have hq : (2 : ℚ) * ((unitNormRange k₀ L₀).index : ℚ) =
      (2 : ℚ) ^ (Finset.univ.filter fun v : InfinitePlace k₀ ↦ ¬ v.IsUnramifiedIn L₀).card *
        ((unitAugSubgroup σ).relIndex (unitNormOneSubgroup k₀ L₀) : ℚ) := by
    have h := (div_eq_div_iff hpos1_q (by norm_num : (2 : ℚ) ≠ 0)).mp hherb; linarith
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]; exact_mod_cast hq

private noncomputable def ringEquivFieldRange {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (f : F₁ →+* F₂) : F₁ ≃+* f.fieldRange where
  toFun x := ⟨f x, x, rfl⟩
  invFun y := Classical.choose y.2
  left_inv x := f.injective (Classical.choose_spec (⟨x, rfl⟩ : f x ∈ f.fieldRange))
  right_inv y := Subtype.ext (Classical.choose_spec y.2)
  map_mul' x y := Subtype.ext (map_mul f x y)
  map_add' x y := Subtype.ext (map_add f x y)

private lemma unitHerbrand_index_eq [IsGalois k L] (hdeg : Module.finrank k L = 2)
    {σ : L ≃ₐ[k] L} (hσ : σ ≠ 1) :
    0 < (unitAugSubgroup σ).relIndex (unitNormOneSubgroup k L) ∧
      2 * (unitNormRange k L).index =
        2 ^ {v : InfinitePlace k | ¬ v.IsUnramifiedIn L}.ncard *
          (unitAugSubgroup σ).relIndex (unitNormOneSubgroup k L) := by
  let emb : L →+* ℂ := (Classical.arbitrary (InfinitePlace L)).embedding
  let L₀ : Subfield ℂ := emb.fieldRange
  let eL : L ≃+* L₀ := ringEquivFieldRange emb
  let fk : k →+* L₀ := eL.toRingHom.comp (algebraMap k L)
  let k₀ : Subfield L₀ := fk.fieldRange
  let ek : k ≃+* k₀ := ringEquivFieldRange fk
  let eLQ : L ≃ₐ[ℚ] L₀ := AlgEquiv.ofRingEquiv (f := eL) fun q ↦ map_ratCast eL q
  let ekQ : k ≃ₐ[ℚ] k₀ := AlgEquiv.ofRingEquiv (f := ek) fun q ↦ map_ratCast ek q
  let _ : NumberField L₀ := { to_finiteDimensional := Module.Finite.equiv eLQ.toLinearEquiv }
  let _ : NumberField k₀ := { to_finiteDimensional := Module.Finite.equiv ekQ.toLinearEquiv }
  have hcomm (a : k) : algebraMap k₀ L₀ (ek a) = eL (algebraMap k L a) := rfl
  have hdeg₀ : Module.finrank k₀ L₀ = 2 := by
    have h1 := Module.finrank_mul_finrank ℚ k₀ L₀
    have h2 := Module.finrank_mul_finrank ℚ k L
    rw [← ekQ.toLinearEquiv.finrank_eq, ← eLQ.toLinearEquiv.finrank_eq] at h1
    rw [hdeg] at h2
    exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos (h1.trans h2.symm)
  let σ₀ : L₀ ≃ₐ[k₀] L₀ := AlgEquiv.ofRingEquiv
    (f := eL.symm.trans (σ.toRingEquiv.trans eL)) fun r ↦ by
      rw [← ek.apply_symm_apply r, hcomm]
      change eL (σ (eL.symm (eL (algebraMap k L (ek.symm r))))) = _
      rw [eL.symm_apply_apply, σ.commutes]
  have hσ₀ : σ₀ ≠ 1 := fun h1 ↦ hσ <| AlgEquiv.ext fun x ↦
    eL.injective (by simpa [σ₀] using AlgEquiv.congr_fun h1 (eL x))
  have _ : Algebra.IsQuadraticExtension k₀ L₀ := ⟨hdeg₀⟩
  have _ : IsGalois k₀ L₀ := Algebra.IsQuadraticExtension.isGalois_of_algEquiv_ne_one k₀ L₀ hσ₀
  let ekO : (𝓞 k)ˣ ≃* (𝓞 k₀)ˣ := Units.mapEquiv (RingOfIntegers.mapRingEquiv ek).toMulEquiv
  let eLO : (𝓞 L)ˣ ≃* (𝓞 L₀)ˣ := Units.mapEquiv (RingOfIntegers.mapRingEquiv eL).toMulEquiv
  have hnorm_comm (u : (𝓞 L)ˣ) : ekO (unitNormHom k L u) = unitNormHom k₀ L₀ (eLO u) := by
    apply Units.ext; apply FaithfulSMul.algebraMap_injective (𝓞 k₀) (𝓞 L₀)
    apply RingOfIntegers.coe_injective
    have hL : algebraMap (𝓞 L₀) L₀ (algebraMap (𝓞 k₀) (𝓞 L₀)
        (RingOfIntegers.mapRingEquiv ek (Algebra.intNorm (𝓞 k) (𝓞 L) (u : 𝓞 L)))) =
        eL (algebraMap (𝓞 L) L (algebraMap (𝓞 k) (𝓞 L)
          (Algebra.intNorm (𝓞 k) (𝓞 L) (u : 𝓞 L)))) := by
      rw [← IsScalarTower.algebraMap_apply (𝓞 k₀) (𝓞 L₀) L₀,
        IsScalarTower.algebraMap_apply (𝓞 k₀) k₀ L₀,
        ← IsScalarTower.algebraMap_apply (𝓞 k) (𝓞 L) L,
        IsScalarTower.algebraMap_apply (𝓞 k) k L]; rfl
    have hR : algebraMap (𝓞 L₀) L₀ (algebraMap (𝓞 k₀) (𝓞 L₀)
        (Algebra.intNorm (𝓞 k₀) (𝓞 L₀) (eLO u : 𝓞 L₀))) = (eLO u : L₀) * σ₀ (eLO u : L₀) := by
      rw [algebraMap_intNorm_eq_mul_aut hdeg₀ hσ₀ (eLO u : 𝓞 L₀), map_mul]; rfl
    change algebraMap (𝓞 L₀) L₀ (algebraMap (𝓞 k₀) (𝓞 L₀)
        (RingOfIntegers.mapRingEquiv ek (Algebra.intNorm (𝓞 k) (𝓞 L) (u : 𝓞 L)))) =
      algebraMap (𝓞 L₀) L₀ (algebraMap (𝓞 k₀) (𝓞 L₀)
        (Algebra.intNorm (𝓞 k₀) (𝓞 L₀) (eLO u : 𝓞 L₀)))
    rw [hL, hR, algebraMap_intNorm_eq_mul_aut hdeg hσ (u : 𝓞 L), map_mul, map_mul]
    change eL (u : L) * eL (σ (u : L)) = eL (u : L) * eL (σ (eL.symm (eL (u : L))))
    rw [eL.symm_apply_apply]
  have hrange_map : Subgroup.map ekO.toMonoidHom (unitNormRange k L) = unitNormRange k₀ L₀ := by
    ext v; simp only [Subgroup.mem_map, MonoidHom.mem_range, MulEquiv.coe_toMonoidHom]
    refine ⟨?_, fun ⟨w, hw⟩ ↦ ⟨unitNormHom k L (eLO.symm w), ⟨eLO.symm w, rfl⟩,
      by rw [hnorm_comm, eLO.apply_symm_apply, hw]⟩⟩
    rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨eLO u, (hnorm_comm u).symm⟩
  have hidx_range : (unitNormRange k L).index = (unitNormRange k₀ L₀).index := by
    rw [← hrange_map]; exact (Subgroup.index_map_equiv (unitNormRange k L) ekO).symm
  have hker_comap : (unitNormOneSubgroup k₀ L₀).comap eLO.toMonoidHom =
      unitNormOneSubgroup k L := by
    ext u; simp only [Subgroup.mem_comap, MonoidHom.mem_ker, MulEquiv.coe_toMonoidHom,
      ← hnorm_comm u, map_eq_one_iff ekO ekO.injective]
  have haug_map : Subgroup.map eLO.toMonoidHom (unitAugSubgroup σ) = unitAugSubgroup σ₀ := by
    have haug_comm (u : (𝓞 L)ˣ) : eLO (unitAugHom σ u) = unitAugHom σ₀ (eLO u) := by
      apply Units.ext; apply RingOfIntegers.coe_injective
      have h1 : ((eLO (unitAugHom σ u) : (𝓞 L₀)ˣ) : L₀) = eL ((unitAugHom σ u : (𝓞 L)ˣ) : L) := rfl
      have hinvL : (algebraMap (𝓞 L) L) ((u⁻¹ : (𝓞 L)ˣ) : 𝓞 L) = ((u : L))⁻¹ :=
        eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
      have hinvL₀ : (algebraMap (𝓞 L₀) L₀) (((eLO u)⁻¹ : (𝓞 L₀)ˣ) : 𝓞 L₀) = ((eLO u : L₀))⁻¹ :=
        eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
      rw [h1]; simp only [unitAugHom, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul, map_mul,
        hinvL, hinvL₀, map_inv₀]
      change eL (σ (u : L)) * (eL (u : L))⁻¹ = eL (σ (eL.symm (eL (u : L)))) * (eL (u : L))⁻¹
      rw [eL.symm_apply_apply]
    ext v; simp only [Subgroup.mem_map, MonoidHom.mem_range, MulEquiv.coe_toMonoidHom]
    refine ⟨?_, fun ⟨w, hw⟩ ↦ ⟨unitAugHom σ (eLO.symm w), ⟨eLO.symm w, rfl⟩,
      by rw [haug_comm, eLO.apply_symm_apply, hw]⟩⟩
    rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨eLO u, (haug_comm u).symm⟩
  have hrel_aug : (unitAugSubgroup σ).relIndex (unitNormOneSubgroup k L) =
      (unitAugSubgroup σ₀).relIndex (unitNormOneSubgroup k₀ L₀) := by
    have hc : (unitAugSubgroup σ₀).comap eLO.toMonoidHom = unitAugSubgroup σ := by
      rw [← haug_map]; ext x; simp
    have hm : Subgroup.map eLO.toMonoidHom (unitNormOneSubgroup k L) =
        unitNormOneSubgroup k₀ L₀ := by
      rw [← hker_comap]; ext x
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy,
        fun hx ↦ ⟨eLO.symm x, by simpa using hx, eLO.apply_symm_apply x⟩⟩
    rw [← hc, Subgroup.relIndex_comap, hm]
  have hinf_eq : {v : InfinitePlace k | ¬ v.IsUnramifiedIn L}.ncard =
      {v : InfinitePlace k₀ | ¬ v.IsUnramifiedIn L₀}.ncard := by
    rw [card_ramified_infinitePlaces hdeg, card_ramified_infinitePlaces hdeg₀,
      fintype_card_infinitePlace_of_ringEquiv ek, fintype_card_infinitePlace_of_ringEquiv eL]
  rw [hidx_range, hrel_aug, hinf_eq]
  exact unitHerbrand_index_eq_type0 hdeg₀ hσ₀

private lemma two_mul_card_ambiguousClasses_mul_index [IsGalois k L] [IsPrincipalIdealRing (𝓞 k)]
    (hdeg : Module.finrank k L = 2) :
    2 * (Nat.card (ambiguousClasses k L) * (relUnitNormSubgroup k L).index) =
      2 ^ ((TauCeti.NumberField.ramifiedSupport k L).card +
        {v : InfinitePlace k | ¬ v.IsUnramifiedIn L}.ncard) := by
  have : Algebra.IsQuadraticExtension k L := ⟨hdeg⟩
  obtain ⟨σ, hσ⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one k L
  have hA := relIndex_extPrinIdeals_invIdeals hdeg hσ
  have hB := relIndex_extPrinIdeals_prinInvIdeals hdeg hσ
  have hC := card_ambiguousClasses_eq_relIndex_mul_relIndex hdeg hσ
  obtain ⟨hHpos, hD⟩ := unitHerbrand_index_eq hdeg hσ
  have htower : (extPrinIdeals k L).relIndex ((toPrincipalIdeal (𝓞 L) L).range ⊓ invIdeals σ) *
      ((toPrincipalIdeal (𝓞 L) L).range ⊓ invIdeals σ).relIndex (invIdeals σ) =
      (extPrinIdeals k L).relIndex (invIdeals σ) :=
    Subgroup.relIndex_mul_relIndex _ _ _ (le_inf (by
      rintro _ ⟨a, rfl⟩; exact ⟨Units.map (algebraMap k L : k →* L) a, rfl⟩)
      (extPrinIdeals_le_invIdeals σ)) inf_le_right
  rw [hA, hB] at htower
  have hunit_tower :=
    Subgroup.relIndex_mul_index (unitNormRange_le_relUnitNormSubgroup (k := k) (L := L))
  set H := (unitAugSubgroup σ).relIndex (unitNormOneSubgroup k L)
  refine Nat.eq_of_mul_eq_mul_right hHpos ?_
  calc
    2 * (Nat.card (ambiguousClasses k L) * (relUnitNormSubgroup k L).index) * H =
        (H * ((toPrincipalIdeal (𝓞 L) L).range ⊓ invIdeals σ).relIndex (invIdeals σ)) *
          (2 * ((unitNormRange k L).relIndex (relUnitNormSubgroup k L) *
            (relUnitNormSubgroup k L).index)) := by rw [hC]; ring
    _ = 2 ^ (TauCeti.NumberField.ramifiedSupport k L).card *
          (2 * (unitNormRange k L).index) := by rw [htower, hunit_tower]
    _ = 2 ^ ((TauCeti.NumberField.ramifiedSupport k L).card +
          {v : InfinitePlace k | ¬ v.IsUnramifiedIn L}.ncard) * H := by
      rw [hD, ← mul_assoc, ← pow_add]

end ChevalleyPreliminaries

/-- Every quadratic Galois extension $L/k$ of a PID number field $k$ ramifies at at least one
finite or infinite place of $k$. -/
theorem one_le_card_ramifiedSupport_add_infinitePlace {k L : Type*} [Field k] [NumberField k]
    [Field L] [NumberField L] [Algebra k L] [IsGalois k L] [IsPrincipalIdealRing (𝓞 k)]
    (hdeg : Module.finrank k L = 2) :
    1 ≤ (TauCeti.NumberField.ramifiedSupport k L).card +
      {v : InfinitePlace k | ¬ v.IsUnramifiedIn L}.ncard := by
  have h := two_mul_card_ambiguousClasses_mul_index hdeg
  by_contra hlt
  have hz : (TauCeti.NumberField.ramifiedSupport k L).card +
      {v : InfinitePlace k | ¬ v.IsUnramifiedIn L}.ncard = 0 := by omega
  rw [hz, pow_zero] at h; omega

/-- Chevalley's ambiguous class number formula for a quadratic Galois extension $L/k$ of a number
field $k$ whose ring of integers $\mathcal{O}_k$ is a principal ideal domain:
$\lvert \mathrm{Am}(L/k) \rvert \cdot [E_k : E_k \cap N_{L/k}(L^\times)] = 2^{t - 1}$, where $t$ is
the total number of finite and infinite places of $k$ ramified in $L$. -/
theorem card_ambiguousClasses_mul_index_eq_two_pow {k L : Type*} [Field k] [NumberField k]
    [Field L] [NumberField L] [Algebra k L] [IsGalois k L] [IsPrincipalIdealRing (𝓞 k)]
    (hdeg : Module.finrank k L = 2) :
    Nat.card (ambiguousClasses k L) * (relUnitNormSubgroup k L).index =
      2 ^ ((TauCeti.NumberField.ramifiedSupport k L).card +
        {v : InfinitePlace k | ¬ v.IsUnramifiedIn L}.ncard - 1) := by
  have h2 := two_mul_card_ambiguousClasses_mul_index hdeg
  have hge := one_le_card_ramifiedSupport_add_infinitePlace hdeg
  set t := (TauCeti.NumberField.ramifiedSupport k L).card +
    {v : InfinitePlace k | ¬ v.IsUnramifiedIn L}.ncard
  have ht : t = 1 + (t - 1) := by omega
  rw [ht, pow_add, pow_one] at h2; omega

/-- $2$-rank formula for a quadratic Galois extension $L/k$ of a PID number field $k$:
$2^{\mathrm{rank}_2 \mathrm{Cl}(\mathcal{O}_L)} \cdot [E_k : E_k \cap N_{L/k}(L^\times)] =
2^{t - 1}$. -/
theorem two_pow_twoRank_mul_index_eq_two_pow {k L : Type*} [Field k] [NumberField k]
    [Field L] [NumberField L] [Algebra k L] [IsGalois k L] [IsPrincipalIdealRing (𝓞 k)]
    (hdeg : Module.finrank k L = 2) :
    2 ^ ClassGroup.twoRank (𝓞 L) * (relUnitNormSubgroup k L).index =
      2 ^ ((TauCeti.NumberField.ramifiedSupport k L).card +
        {v : InfinitePlace k | ¬ v.IsUnramifiedIn L}.ncard - 1) := by
  rw [← card_ambiguousClasses_eq_two_pow_twoRank hdeg,
    card_ambiguousClasses_mul_index_eq_two_pow hdeg]

/-! ### 6. Specialization to $L_d / K$ ($K = \mathbb{Q}(\zeta_8)$) and parity of $h(L_d)$ -/

/-- The group $\mathrm{Am}(L_d/K)$ of ambiguous ideal classes of $L_d / K$. -/
noncomputable def ambiguousClassesTriquadratic (d : ℤ) :
    Subgroup (ClassGroup (𝓞 (triquadraticField d))) :=
  ambiguousClasses cyclotomicEightField (triquadraticField d)

/-- Definitional expansion of `ambiguousClassesTriquadratic`. -/
theorem ambiguousClassesTriquadratic_def (d : ℤ) :
    ambiguousClassesTriquadratic d = ambiguousClasses cyclotomicEightField (triquadraticField d) :=
  by rw [ambiguousClassesTriquadratic]

@[simp] theorem mem_ambiguousClassesTriquadratic_iff (d : ℤ)
    (c : ClassGroup (𝓞 (triquadraticField d))) :
    c ∈ ambiguousClassesTriquadratic d ↔
      c ∈ ambiguousClasses cyclotomicEightField (triquadraticField d) := by
  rw [ambiguousClassesTriquadratic_def]

/-- The $2$-primary subgroup $\mathrm{Am}_2(L_d/K) = \mathrm{Am}(L_d/K) \cap \mathrm{Cl}_2(L_d)$ of
ambiguous $2$-classes of $L_d / K$. -/
noncomputable def ambiguousTwoClassesTriquadratic (d : ℤ) :
    Subgroup (ClassGroup (𝓞 (triquadraticField d))) :=
  ambiguousClassesTriquadratic d ⊓ twoClassGroup (triquadraticField d)

/-- Definitional expansion of `ambiguousTwoClassesTriquadratic`. -/
theorem ambiguousTwoClassesTriquadratic_def (d : ℤ) :
    ambiguousTwoClassesTriquadratic d =
      ambiguousClassesTriquadratic d ⊓ twoClassGroup (triquadraticField d) := by
  rw [ambiguousTwoClassesTriquadratic]

@[simp] theorem mem_ambiguousTwoClassesTriquadratic_iff (d : ℤ)
    (c : ClassGroup (𝓞 (triquadraticField d))) :
    c ∈ ambiguousTwoClassesTriquadratic d ↔
      c ∈ ambiguousClassesTriquadratic d ∧ c ∈ twoClassGroup (triquadraticField d) := by
  rw [ambiguousTwoClassesTriquadratic_def]; rfl

/-- Because $\mathcal{O}_K$ is a principal ideal domain, every ambiguous ideal class of $L_d / K$
has order dividing $2$, so $\mathrm{Am}_2(L_d/K) = \mathrm{Am}(L_d/K)$. -/
theorem ambiguousTwoClassesTriquadratic_eq_ambiguousClasses {d : ℤ} (hodd : Odd d)
    (hsf : Squarefree d) (hgt : 1 < d.natAbs) :
    ambiguousTwoClassesTriquadratic d = ambiguousClassesTriquadratic d := by
  have hdeg := finrank_triquadraticField_over_cyclotomicEightField hodd hsf hgt
  rw [ambiguousTwoClassesTriquadratic_def, inf_eq_left]; intro c hc
  rw [mem_ambiguousClassesTriquadratic_iff, mem_ambiguousClasses_iff_sq_eq_one hdeg] at hc
  rw [mem_twoClassGroup_iff]; exact ⟨1, by simpa using hc⟩

/-- For odd squarefree $d$ with $\lvert d \rvert > 1$, $\mathrm{Am}_2(L_d/K)$ consists precisely of
the ideal classes $c \in \mathrm{Cl}(\mathcal{O}_{L_d})$ satisfying $c^2 = 1$. -/
theorem mem_ambiguousTwoClassesTriquadratic_iff_sq_eq_one {d : ℤ} (hodd : Odd d)
    (hsf : Squarefree d) (hgt : 1 < d.natAbs) (c : ClassGroup (𝓞 (triquadraticField d))) :
    c ∈ ambiguousTwoClassesTriquadratic d ↔ c ^ 2 = 1 := by
  rw [ambiguousTwoClassesTriquadratic_eq_ambiguousClasses hodd hsf hgt,
    mem_ambiguousClassesTriquadratic_iff,
    mem_ambiguousClasses_iff_sq_eq_one
      (finrank_triquadraticField_over_cyclotomicEightField hodd hsf hgt)]

private lemma card_ramified_infinitePlaces_triquadraticField {d : ℤ} (hodd : Odd d)
    (hsf : Squarefree d) (hgt : 1 < d.natAbs) :
    {v : InfinitePlace cyclotomicEightField | ¬ v.IsUnramifiedIn (triquadraticField d)}.ncard =
      0 := by
  have hdeg := finrank_triquadraticField_over_cyclotomicEightField hodd hsf hgt
  have hK := IsTotallyComplex.finrank cyclotomicEightField; rw [finrank_cyclotomicEightField] at hK
  have hL := IsTotallyComplex.finrank (triquadraticField d)
  rw [finrank_triquadraticField hodd hsf hgt] at hL
  rw [card_ramified_infinitePlaces hdeg, card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyComplex.nrRealPlaces_eq_zero, zero_add, card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyComplex.nrRealPlaces_eq_zero, zero_add]; omega

/-- For odd squarefree $d$ with $\lvert d \rvert > 1$, $1 + e_d \le t_d$. -/
theorem one_add_unitNormIndex_le_card_ramifiedSupport {d : ℤ} (hodd : Odd d)
    (hsf : Squarefree d) (hgt : 1 < d.natAbs) :
    1 + unitNormIndex d ≤
      (TauCeti.NumberField.ramifiedSupport cyclotomicEightField (triquadraticField d)).card := by
  have hdeg := finrank_triquadraticField_over_cyclotomicEightField hodd hsf hgt
  have hge := one_le_card_ramifiedSupport_add_infinitePlace hdeg
  have hmul := two_pow_twoRank_mul_index_eq_two_pow hdeg
  rw [card_ramified_infinitePlaces_triquadraticField hodd hsf hgt, add_zero] at hge hmul
  rw [relUnitNormSubgroup_cyclotomicEightField_triquadraticField,
    ← two_pow_unitNormIndex_eq_index hodd hsf hgt, ← pow_add] at hmul
  have heq := Nat.pow_right_injective (by norm_num : 2 ≤ 2) hmul; omega

/-- Order of $\mathrm{Am}(L_d/K)$: $\lvert \mathrm{Am}(L_d/K) \rvert = 2^{t_d - 1 - e_d}$. -/
theorem card_ambiguousClasses_triquadraticField {d : ℤ} (hodd : Odd d) (hsf : Squarefree d)
    (hgt : 1 < d.natAbs) :
    Nat.card (ambiguousClassesTriquadratic d) =
      2 ^ ((TauCeti.NumberField.ramifiedSupport cyclotomicEightField (triquadraticField d)).card -
        1 - unitNormIndex d) := by
  have hdeg := finrank_triquadraticField_over_cyclotomicEightField hodd hsf hgt
  have hle := one_add_unitNormIndex_le_card_ramifiedSupport hodd hsf hgt
  have hmul := card_ambiguousClasses_mul_index_eq_two_pow hdeg
  rw [card_ramified_infinitePlaces_triquadraticField hodd hsf hgt, add_zero,
    relUnitNormSubgroup_cyclotomicEightField_triquadraticField,
    ← two_pow_unitNormIndex_eq_index hodd hsf hgt, ← ambiguousClassesTriquadratic_def] at hmul
  set t := (TauCeti.NumberField.ramifiedSupport cyclotomicEightField (triquadraticField d)).card
  have hexp : t - 1 = (t - 1 - unitNormIndex d) + unitNormIndex d := by omega
  rw [hexp, pow_add] at hmul
  exact Nat.eq_of_mul_eq_mul_right (by positivity) hmul

/-- Order of $\mathrm{Am}_2(L_d/K)$: $\lvert \mathrm{Am}_2(L_d/K) \rvert = 2^{t_d - 1 - e_d}$. -/
theorem card_ambiguousTwoClasses_triquadraticField {d : ℤ} (hodd : Odd d) (hsf : Squarefree d)
    (hgt : 1 < d.natAbs) :
    Nat.card (ambiguousTwoClassesTriquadratic d) =
      2 ^ ((TauCeti.NumberField.ramifiedSupport cyclotomicEightField (triquadraticField d)).card -
        1 - unitNormIndex d) := by
  rw [ambiguousTwoClassesTriquadratic_eq_ambiguousClasses hodd hsf hgt,
    card_ambiguousClasses_triquadraticField hodd hsf hgt]

/-- $2$-rank formula for $\mathrm{Cl}(\mathcal{O}_{L_d})$: $r_2(d) = t_d - 1 - e_d$. -/
theorem twoRankTriquadratic_eq {d : ℤ} (hodd : Odd d) (hsf : Squarefree d)
    (hgt : 1 < d.natAbs) :
    twoRankTriquadratic d =
      (TauCeti.NumberField.ramifiedSupport cyclotomicEightField (triquadraticField d)).card -
        1 - unitNormIndex d := by
  have h1 := card_ambiguousClasses_triquadraticField hodd hsf hgt
  rw [ambiguousClassesTriquadratic_def,
    card_ambiguousClasses_eq_two_pow_twoRank
      (finrank_triquadraticField_over_cyclotomicEightField hodd hsf hgt),
    ← twoRankTriquadratic_def] at h1
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) h1

private lemma even_classNumber_of_one_le_twoRank {F : Type*} [Field F] [NumberField F]
    (h : 1 ≤ ClassGroup.twoRank (𝓞 F)) :
    Even (NumberField.classNumber F) := by
  refine even_iff_two_dvd.mpr
    (dvd_trans (dvd_pow_self 2 (n := ClassGroup.twoRank (𝓞 F)) (by omega)) ?_)
  rw [show NumberField.classNumber F = Nat.card (ClassGroup (𝓞 F)) from
    Nat.card_eq_fintype_card.symm]
  exact ClassGroup.two_pow_twoRank_dvd_card (𝓞 F)

/-- If $d$ is an odd squarefree integer such that $\lvert d \rvert > 1$ is composite, then the class
number $h(L_d)$ of $L_d = \mathbb{Q}(\zeta_8, \sqrt{d})$ is even. -/
theorem even_classNumber_triquadraticField_of_composite {d : ℤ} (hodd : Odd d)
    (hsf : Squarefree d) (hgt : 1 < d.natAbs) (hcomp : ¬ d.natAbs.Prime) :
    Even (NumberField.classNumber (triquadraticField d)) := by
  have hsf_nat : Squarefree d.natAbs := Int.squarefree_natAbs.mpr hsf
  have hr2 : 2 ≤ d.natAbs.primeFactors.card := by
    by_contra hlt
    rcases (by omega : d.natAbs.primeFactors.card = 0 ∨ d.natAbs.primeFactors.card = 1) with h0 | h1
    · rw [Finset.card_eq_zero, Nat.primeFactors_eq_empty] at h0; omega
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
      have hprod := Nat.prod_primeFactors_of_squarefree hsf_nat
      rw [hp, Finset.prod_singleton] at hprod
      exact hcomp (hprod ▸ Nat.prime_of_mem_primeFactors (by rw [hp]; simp))
  have ht := card_ramifiedSupport_triquadraticField hodd hsf hgt
  have he := unitNormIndex_le_two hodd hsf hgt
  have hrk := twoRankTriquadratic_eq hodd hsf hgt
  apply even_classNumber_of_one_le_twoRank; rw [← twoRankTriquadratic_def]; omega

/-- If $d$ is an odd squarefree integer such that $\lvert d \rvert$ is a prime congruent to
$1 \pmod 8$, then the class number $h(L_d)$ of $L_d = \mathbb{Q}(\zeta_8, \sqrt{d})$ is even. -/
theorem even_classNumber_triquadraticField_of_prime_mod_eight_eq_one {d : ℤ} (hodd : Odd d)
    (hsf : Squarefree d) (hp : d.natAbs.Prime) (hp8 : d.natAbs % 8 = 1) :
    Even (NumberField.classNumber (triquadraticField d)) := by
  have hgt : 1 < d.natAbs := hp.one_lt
  have hq : (d.natAbs.primeFactors.filter (· % 8 = 1)).card = 1 := by
    rw [hp.primeFactors, Finset.filter_singleton, ite_eq_left hp8, Finset.card_singleton]
  have hr : d.natAbs.primeFactors.card = 1 := by rw [hp.primeFactors, Finset.card_singleton]
  have ht := card_ramifiedSupport_triquadraticField hodd hsf hgt; rw [hq, hr] at ht
  have he := unitNormIndex_le_two hodd hsf hgt
  have hrk := twoRankTriquadratic_eq hodd hsf hgt
  apply even_classNumber_of_one_le_twoRank; rw [← twoRankTriquadratic_def]; omega

end Papers.arxiv_1905_01225
