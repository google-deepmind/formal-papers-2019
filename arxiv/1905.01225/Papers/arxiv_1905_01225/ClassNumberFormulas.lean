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

public import PaperLib.NumberTheory.Multiquadratic.UnitIndex.Defs
public import Mathlib.NumberTheory.NumberField.CMField
public import Papers.arxiv_1905_01225.Defs
public import Papers.arxiv_1905_01225.WadaFormula

import PaperLib.NumberTheory.ClassFieldHecke.ArtinFactorization
import PaperLib.NumberTheory.ClassFieldHecke.DedekindZeta
import PaperLib.NumberTheory.Multiquadratic.KurodaFormula.Basic
import PaperLib.NumberTheory.Multiquadratic.KurodaFormula.RealExamples
import PaperLib.NumberTheory.NumberField.RootDiscriminant
import Papers.arxiv_1905_01225.UnitGroup
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.ConductorDiscriminant
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant
import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
import TauCeti.NumberTheory.NumberField.ClassNumber.SmallDiscriminant
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import TauCeti.NumberTheory.NumberField.Units.Torsion
import TauCeti.RingTheory.RootsOfUnity.FourthAndSixth

/-!
# Section 5 CM Biquadratic Class Number Formulas (Lemma 5.1)

Formalizes Lemma 5.1 (Lemmermeyer's CM biquadratic class number formula and its concrete
specialization to $L_d / \mathbb{Q}(\sqrt{2})$), together with the shared quadratic and
biquadratic subfield infrastructure for $L_d$, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1905_01225.cm_biquadratic_classNumber`,
  `Papers.arxiv_1905_01225.cm_biquadratic_classNumber_maximalRealSubfield`,
  `Papers.arxiv_1905_01225.classNumber_triquadraticField_via_cm_kuroda`,
  `Papers.arxiv_1905_01225.twoClassNumber_triquadraticField_via_cm_kuroda`.
- Shared subfield infrastructure: `adjoin_pair_galois_exp`, `finrank_adjoin_pair_eq_four`,
  `liftRatIF`, `liftRatIFEquiv`, `quadraticSubfield_finrank_and_discr`,
  `quadraticSubfield_le_triquadratic`, `fundamentalDiscriminant_injective`, `triquadRad`,
  `quadraticSubfields_triquadratic_eq_image`, `classNumber_quadraticSubfield_small`.

## Source correspondence

- `main.tex` (`arXiv:1905.01225v4`, Section 5, Lemma 5.1,
  , Equation (3)  in Proposition 5.8, lines 550–554,
  688–706, 967–976).
-/

public section

namespace Papers.arxiv_1905_01225

open IntermediateField Module NumberField NumberField.InfinitePlace NumberField.Units
open scoped NumberField

/-! ### 1. Lemma 5.1: CM biquadratic class number formula and $L_d / \mathbb{Q}(\sqrt{2})$ -/

private lemma totallyReal_residue_mul_sqrt_discr {L : Type*} [Field L] [NumberField L]
    [IsTotallyReal L] :
    dedekindZeta_residue L * 2 * Real.sqrt |(NumberField.discr L : ℝ)| =
      (2 : ℝ) ^ Module.finrank ℚ L * regulator L * (NumberField.classNumber L : ℝ) := by
  have hden : (2 : ℝ) * Real.sqrt |(NumberField.discr L : ℝ)| ≠ 0 :=
    mul_ne_zero two_ne_zero (Real.sqrt_pos_of_pos
      (abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero L)))).ne'
  rw [mul_assoc, dedekindZeta_residue_def, ← IsTotallyReal.finrank L,
    IsTotallyReal.nrComplexPlaces_eq_zero,
    TauCeti.Multiquadratic.torsionOrder_eq_two_of_isTotallyReal L, pow_zero, mul_one,
    Nat.cast_ofNat, div_mul_cancel₀ _ hden]

private lemma regulator_eq_of_algEquiv_of_isTotallyReal {K₁ K₂ : Type*} [Field K₁]
    [NumberField K₁] [IsTotallyReal K₁] [Field K₂] [NumberField K₂] [IsTotallyReal K₂]
    (e : K₁ ≃ₐ[ℚ] K₂) : regulator K₁ = regulator K₂ := by
  have h1 := totallyReal_residue_mul_sqrt_discr (L := K₁)
  rw [NumberField.BrauerSiegel.dedekindZeta_residue_eq_of_algEquiv e,
    NumberField.discr_eq_discr_of_algEquiv K₁ e, e.toLinearEquiv.finrank_eq,
    e.toRingEquiv.classNumber_eq] at h1
  have hc : (NumberField.classNumber K₂ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (NumberField.classNumber_pos K₂).ne'
  exact mul_left_cancel₀ (by positivity)
    (mul_right_cancel₀ hc (h1.symm.trans (totallyReal_residue_mul_sqrt_discr (L := K₂))))

private lemma torsionOrder_eq_of_ringEquiv {K₁ K₂ : Type*} [Field K₁]
    [Field K₂] (f : K₁ ≃+* K₂) : torsionOrder K₁ = torsionOrder K₂ := by
  let eu : (𝓞 K₁)ˣ ≃* (𝓞 K₂)ˣ := Units.mapEquiv (RingOfIntegers.mapRingEquiv f)
  exact Nat.card_congr
    { toFun := fun u ↦ ⟨eu u.1, MonoidHom.isOfFinOrder eu.toMonoidHom u.2⟩
      invFun := fun v ↦ ⟨eu.symm v.1, MonoidHom.isOfFinOrder eu.symm.toMonoidHom v.2⟩
      left_inv := fun u ↦ Subtype.ext (eu.symm_apply_apply u.1)
      right_inv := fun v ↦ Subtype.ext (eu.apply_symm_apply v.1) }

private lemma isCMField_of_ringEquiv {K₁ K₂ : Type*} [Field K₁] [NumberField K₁] [IsCMField K₁]
    [Field K₂] [NumberField K₂] (f : K₁ ≃+* K₂) : IsCMField K₂ := by
  have : IsTotallyComplex K₂ := ⟨fun w ↦
    InfinitePlace.not_isReal_iff_isComplex.mp fun hr ↦
      IsTotallyComplex.complexEmbedding_not_isReal (w.embedding.comp f.toRingHom) <|
        ComplexEmbedding.isReal_iff.mpr <| RingHom.ext fun x ↦
          congrFun (congrArg DFunLike.coe
            (ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp hr))) (f x)⟩
  let E₂ : Subfield K₂ := (NumberField.maximalRealSubfield K₁).map f.toRingHom
  let fe : NumberField.maximalRealSubfield K₁ ≃+* E₂ :=
    { toFun := fun x ↦ ⟨f x.1, x.1, x.2, rfl⟩
      invFun := fun y ↦ ⟨f.symm y.1, by obtain ⟨x, hx, hfx⟩ := y.2; simpa [hfx.symm] using hx⟩
      left_inv := fun x ↦ Subtype.ext (f.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (f.apply_symm_apply y.1)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul f _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add f _ _) }
  have : IsTotallyReal E₂ := NumberField.IsTotallyReal.ofRingEquiv fe
  have : Algebra.IsQuadraticExtension E₂ K₂ :=
    ⟨(Algebra.IsQuadraticExtension.finrank_eq_two (NumberField.maximalRealSubfield K₁) K₁) ▸
      Algebra.finrank_eq_of_equiv_equiv fe.symm f.symm (by ext; rfl)⟩
  exact IsCMField.ofCMExtension E₂ K₂

private lemma indexRealUnits_eq_of_ringEquiv {K₁ K₂ : Type*} [Field K₁] [NumberField K₁]
    [IsCMField K₁] [Field K₂] [NumberField K₂] [IsCMField K₂] (f : K₁ ≃+* K₂) :
    IsCMField.indexRealUnits K₁ = IsCMField.indexRealUnits K₂ := by
  let φ₂ : K₂ →+* ℂ := Classical.choice inferInstance
  let φ₁ : K₁ →+* ℂ := φ₂.comp f.toRingHom
  have hconj : ∀ x : K₁, f (IsCMField.complexConj K₁ x) = IsCMField.complexConj K₂ (f x) :=
    fun x ↦ φ₂.injective <| (IsCMField.complexEmbedding_complexConj K₁ φ₁ x).trans
      (IsCMField.complexEmbedding_complexConj K₂ φ₂ (f x)).symm
  let eu : (𝓞 K₁)ˣ ≃* (𝓞 K₂)ˣ := Units.mapEquiv (RingOfIntegers.mapRingEquiv f)
  have heu_conj : ∀ u : (𝓞 K₁)ˣ,
      IsCMField.unitsComplexConj K₂ (eu u) = eu (IsCMField.unitsComplexConj K₁ u) :=
    fun u ↦ Units.ext <| RingOfIntegers.ext <| (hconj u).symm
  have hmap : Subgroup.map eu.toMonoidHom (IsCMField.realUnits K₁ ⊔ NumberField.Units.torsion K₁) =
      IsCMField.realUnits K₂ ⊔ NumberField.Units.torsion K₂ := by
    rw [Subgroup.map_sup]
    congr 1 <;> ext v <;> simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    · refine ⟨fun ⟨u, hu, heu⟩ ↦ ?_, fun hv ↦ ⟨eu.symm v, ?_, eu.apply_symm_apply v⟩⟩
      · subst heu; rw [← IsCMField.unitsComplexConj_eq_self_iff] at hu ⊢; rw [heu_conj, hu]
      · rw [← IsCMField.unitsComplexConj_eq_self_iff] at hv ⊢
        exact eu.injective (by rw [← heu_conj, eu.apply_symm_apply, hv])
    · exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ MonoidHom.isOfFinOrder eu.toMonoidHom hu,
        fun hv ↦ ⟨eu.symm v, MonoidHom.isOfFinOrder eu.symm.toMonoidHom hv, eu.apply_symm_apply v⟩⟩
  rw [IsCMField.indexRealUnits, IsCMField.indexRealUnits, ← hmap]
  exact (Subgroup.index_map_equiv _ eu).symm

private lemma relDiscr_eq_prod_erase_one {k L : Type} [Field k] [NumberField k] [Field L]
    [NumberField L] [Algebra k L] [IsAbelianGalois k L] [Fintype ((L ≃ₐ[k] L) →* ℂˣ)]
    [DecidableEq ((L ≃ₐ[k] L) →* ℂˣ)] :
    TauCeti.relDiscr (𝓞 k) (𝓞 L) = ∏ χ ∈ Finset.univ.erase (1 : (L ≃ₐ[k] L) →* ℂˣ),
      (TauCeti.ClassFieldTheory.abelianConductor k
        (IntermediateField.fixedField χ.ker)).finitePart := by
  have : NeZero (Monoid.exponent (L ≃ₐ[k] L)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent (L ≃ₐ[k] L)) :=
    ⟨⟨_, Complex.isPrimitiveRoot_exp _ NeZero.out⟩, rootsOfUnity.isCyclic ℂ _⟩
  have hrd := TauCeti.ClassFieldTheory.relDiscr_eq_finprod_finitePart_abelianConductor
    (K := k) (L := L) ℂ
  rw [finprod_eq_prod_of_fintype,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : (L ≃ₐ[k] L) →* ℂˣ))] at hrd
  have h1top : (TauCeti.ClassFieldTheory.abelianConductor k
      (IntermediateField.fixedField (1 : (L ≃ₐ[k] L) →* ℂˣ).ker)).finitePart = 1 := by
    rw [MonoidHom.ker_one, TauCeti.ClassFieldTheory.abelianConductor_fixedField_top,
      TauCeti.GlobalNumberFields.Modulus.one_finitePart, ← Ideal.one_eq_top]
  rwa [h1top, one_mul] at hrd

private lemma biquadratic_residue_and_discr_type0 {k k' : Type} [Field k] [NumberField k]
    [Field k'] [NumberField k'] [Algebra k k'] [IsGalois k k']
    (hexp : Monoid.exponent (k' ≃ₐ[k] k') ∣ 2) (hdeg : Module.finrank k k' = 4) :
    dedekindZeta_residue k ^ 2 * dedekindZeta_residue k' =
      (∏ F ∈ TauCeti.Multiquadratic.quadraticSubfields k k', dedekindZeta_residue F) ∧
    |(NumberField.discr k : ℝ)| ^ 2 * |(NumberField.discr k' : ℝ)| =
      ∏ F ∈ TauCeti.Multiquadratic.quadraticSubfields k k', |(NumberField.discr F : ℝ)| := by
  classical
  have : IsAbelianGalois k k' := TauCeti.Multiquadratic.isAbelianGalois_of_exponent_dvd_two hexp
  have hquad : ∀ (E : Type) [Field E] [NumberField E] [Algebra k E] [IsAbelianGalois k E]
      (hE : Module.finrank k E = 2) (ψ : (E ≃ₐ[k] E) →* ℂˣ) (hψ : ψ ≠ 1),
      (dedekindZeta_residue E : ℂ) = (dedekindZeta_residue k : ℂ) *
        TauCeti.continuedLFunctionOfWeight
          (TauCeti.ClassFieldTheory.primitiveArtinCharacter k E ψ).character.toUnitaryIdealWeight
          1 ∧
      TauCeti.relDiscr (𝓞 k) (𝓞 E) =
        (TauCeti.ClassFieldTheory.abelianConductor k E).finitePart := by
    intro E _ _ _ _ hE ψ hψ
    have hcardG : Nat.card (E ≃ₐ[k] E) = 2 := (IsGalois.card_aut_eq_finrank k E).trans hE
    have hexpE : Monoid.exponent (E ≃ₐ[k] E) ∣ 2 :=
      Monoid.exponent_dvd_of_forall_pow_eq_one fun σ ↦ hcardG ▸ pow_card_eq_one'
    let _ : Fintype ((E ≃ₐ[k] E) →* ℂˣ) := Fintype.ofFinite _
    have hcardC : Fintype.card ((E ≃ₐ[k] E) →* ℂˣ) = 2 := Fintype.card_eq_nat_card.trans
      ((TauCeti.Multiquadratic.card_aut_monoidHom_eq_finrank hexpE).trans hE)
    have hsub1 : Fintype.card {η : (E ≃ₐ[k] E) →* ℂˣ // η ≠ 1} = 1 := by
      rw [Fintype.card_subtype_compl, hcardC, Fintype.card_unique]
    have : Subsingleton {η : (E ≃ₐ[k] E) →* ℂˣ // η ≠ 1} :=
      Fintype.card_le_one_iff_subsingleton.mp hsub1.le
    have hunq : ∀ η : {η : (E ≃ₐ[k] E) →* ℂˣ // η ≠ 1}, η = ⟨ψ, hψ⟩ :=
      fun η ↦ Subsingleton.elim η ⟨ψ, hψ⟩
    refine ⟨?_, ?_⟩
    · rw [TauCeti.ClassFieldTheory.dedekindZeta_residue_eq_mul_finprod_continuedLFunctionOfWeight
        k E, finprod_eq_single _ ⟨ψ, hψ⟩ (fun η hη ↦ (hη (hunq η)).elim)]
    · have hrd := relDiscr_eq_prod_erase_one (k := k) (L := E)
      have herase : Finset.univ.erase (1 : (E ≃ₐ[k] E) →* ℂˣ) = {ψ} := by
        ext η; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
        exact ⟨fun hne ↦ congrArg Subtype.val (hunq ⟨η, hne⟩), fun h ↦ h ▸ hψ⟩
      have hker : ψ.ker = ⊥ := by
        have hidx := (TauCeti.Multiquadratic.ker_index_eq_two_iff_ne_one hexpE ψ).mpr hψ
        have hm := Subgroup.index_mul_card ψ.ker; rw [hidx, hcardG] at hm
        exact Subgroup.eq_bot_of_card_eq _ (by omega)
      rwa [herase, Finset.prod_singleton, hker,
        TauCeti.ClassFieldTheory.abelianConductor_fixedField_bot] at hrd
  let _ : Fintype ((k' ≃ₐ[k] k') →* ℂˣ) := Fintype.ofFinite _
  have hcardC' : Fintype.card ((k' ≃ₐ[k] k') →* ℂˣ) = 4 := Fintype.card_eq_nat_card.trans
    ((TauCeti.Multiquadratic.card_aut_monoidHom_eq_finrank hexp).trans hdeg)
  have hcardSub : Fintype.card {χ : (k' ≃ₐ[k] k') →* ℂˣ // χ ≠ 1} = 3 := by
    rw [Fintype.card_subtype_compl, hcardC', Fintype.card_unique]
  let eQ := TauCeti.Multiquadratic.nontrivialCharEquivQuadraticSubfieldsMem hexp
  have hterm : ∀ χ : {χ : (k' ≃ₐ[k] k') →* ℂˣ // χ ≠ 1},
      (dedekindZeta_residue (eQ χ).1 : ℂ) = (dedekindZeta_residue k : ℂ) *
        TauCeti.continuedLFunctionOfWeight
          (TauCeti.ClassFieldTheory.primitiveArtinCharacter k k' χ.1).character.toUnitaryIdealWeight
          1 ∧
      TauCeti.relDiscr (𝓞 k) (𝓞 (eQ χ).1) = (TauCeti.ClassFieldTheory.abelianConductor k
        (IntermediateField.fixedField χ.1.ker)).finitePart := fun χ ↦ by
    rw [TauCeti.Multiquadratic.nontrivialCharEquivQuadraticSubfieldsMem_apply hexp χ]
    let E := IntermediateField.fixedField χ.1.ker
    have : IsAbelianGalois k E := IsAbelianGalois.tower_bot k E k'
    have hE := (TauCeti.Multiquadratic.finrank_fixedField_ker_eq_two_iff_ne_one hexp χ.1).mpr χ.2
    let ψ := TauCeti.ClassFieldTheory.descendToFixedFieldKer χ.1
    have hψ : ψ ≠ 1 := fun h1 ↦ χ.2 <| by
      rw [← TauCeti.ClassFieldTheory.descendToFixedFieldKer_comp_restrictNormalHom χ.1]
      change ψ.comp _ = 1; rw [h1]; ext; simp
    obtain ⟨h1, h2⟩ := hquad E hE ψ hψ
    rw [TauCeti.ClassFieldTheory.primitiveArtinCharacter_descendToFixedFieldKer] at h1
    exact ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · apply Complex.ofReal_injective; push_cast
    rw [← Finset.prod_coe_sort (TauCeti.Multiquadratic.quadraticSubfields k k'),
      ← Fintype.prod_equiv eQ _ _ (fun _ ↦ rfl), Fintype.prod_congr _ _ (fun χ ↦ (hterm χ).1),
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcardSub,
      TauCeti.ClassFieldTheory.dedekindZeta_residue_eq_mul_finprod_continuedLFunctionOfWeight k k',
      finprod_eq_prod_of_fintype]; ring
  · let eErase : {χ : (k' ≃ₐ[k] k') →* ℂˣ // χ ∈ Finset.univ.erase 1} ≃
        {χ : (k' ≃ₐ[k] k') →* ℂˣ // χ ≠ 1} := Equiv.subtypeEquivRight fun _ ↦ by simp
    have hrel_eq : TauCeti.relDiscr (𝓞 k) (𝓞 k') =
        ∏ F ∈ TauCeti.Multiquadratic.quadraticSubfields k k', TauCeti.relDiscr (𝓞 k) (𝓞 F) := by
      rw [relDiscr_eq_prod_erase_one (k := k) (L := k'),
        ← Finset.prod_coe_sort (Finset.univ.erase _),
        ← Finset.prod_coe_sort (TauCeti.Multiquadratic.quadraticSubfields k k')]
      exact Fintype.prod_equiv (eErase.trans eQ) _ _ fun χ ↦ (hterm (eErase χ)).2.symm
    have hnorm : (Ideal.absNorm (TauCeti.relDiscr (𝓞 k) (𝓞 k')) : ℝ) =
        ∏ F ∈ TauCeti.Multiquadratic.quadraticSubfields k k',
          (Ideal.absNorm (TauCeti.relDiscr (𝓞 k) (𝓞 F)) : ℝ) := by
      exact_mod_cast (congrArg Ideal.absNorm hrel_eq).trans (map_prod Ideal.absNorm _ _)
    have htermD : ∀ F ∈ TauCeti.Multiquadratic.quadraticSubfields k k',
        |(NumberField.discr F : ℝ)| =
          |(NumberField.discr k : ℝ)| ^ 2 * (Ideal.absNorm (TauCeti.relDiscr (𝓞 k) (𝓞 F)) : ℝ) :=
      fun F hF ↦ by
        rw [NumberField.abs_discr_eq_pow_mul_absNorm_relDiscr (K := k) (L := F),
          (TauCeti.Multiquadratic.mem_quadraticSubfields_iff F).mp hF]
    have hcardQ : (TauCeti.Multiquadratic.quadraticSubfields k k').card = 3 := by
      rw [TauCeti.Multiquadratic.card_quadraticSubfields hexp, hdeg]
    rw [NumberField.abs_discr_eq_pow_mul_absNorm_relDiscr (K := k) (L := k'), hdeg, hnorm,
      Finset.prod_congr rfl htermD, Finset.prod_mul_distrib, Finset.prod_const, hcardQ]; ring

private lemma cm_biquadratic_classNumber_type0 {k k' : Type} [Field k] [NumberField k]
    [IsTotallyReal k] [Field k'] [NumberField k'] [IsCMField k'] [Algebra k k'] [IsGalois k k']
    (hexp : Monoid.exponent (k' ≃ₐ[k] k') ∣ 2) (hdeg : Module.finrank k k' = 4)
    {k₁ k₂ k₃ : IntermediateField k k'} [IsCMField k₁] [IsCMField k₂] [IsTotallyReal k₃]
    (hk₁ : Module.finrank k k₁ = 2) (hk₂ : Module.finrank k k₂ = 2)
    (hk₃ : Module.finrank k k₃ = 2) (h12 : k₁ ≠ k₂) :
    IsCMField.indexRealUnits k₁ * IsCMField.indexRealUnits k₂ * torsionOrder k₁ * torsionOrder k₂ *
        NumberField.classNumber k ^ 2 * NumberField.classNumber k' =
      IsCMField.indexRealUnits k' * torsionOrder k' * NumberField.classNumber k₁ *
        NumberField.classNumber k₂ * NumberField.classNumber k₃ := by
  classical
  have hnot_real : ∀ {F : IntermediateField k k'} [IsTotallyComplex F], F ≠ k₃ := fun {F} _ hF ↦ by
    subst hF; let w : InfinitePlace F := Classical.choice inferInstance
    exact (InfinitePlace.not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w))
      (IsTotallyReal.isReal w)
  have h13 : k₁ ≠ k₃ := hnot_real
  have h23 : k₂ ≠ k₃ := hnot_real
  have hQ_eq : TauCeti.Multiquadratic.quadraticSubfields k k' = {k₁, k₂, k₃} := by
    refine (Finset.eq_of_subset_of_card_le (fun F hF ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hF
      rcases hF with rfl | rfl | rfl <;>
        exact (TauCeti.Multiquadratic.mem_quadraticSubfields_iff _).mpr ‹_›
    · rw [TauCeti.Multiquadratic.card_quadraticSubfields hexp, hdeg,
        Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  obtain ⟨hres_eq, hdiscr_eq⟩ := biquadratic_residue_and_discr_type0 hexp hdeg
  rw [hQ_eq, Finset.prod_insert (by simp [h12, h13]), Finset.prod_insert (by simp [h23]),
    Finset.prod_singleton, ← mul_assoc] at hres_eq hdiscr_eq
  set g := Module.finrank ℚ k
  have hg : 1 ≤ g := Module.finrank_pos
  have hreal_zeta : ∀ (L : Type) [Field L] [NumberField L] [IsTotallyReal L] {m : ℕ}
      (hm : Module.finrank ℚ L = m) (hm1 : 1 ≤ m),
      dedekindZeta_residue L * Real.sqrt |(NumberField.discr L : ℝ)| =
        (2 : ℝ) ^ (m - 1) * regulator L * (NumberField.classNumber L : ℝ) :=
    fun L _ _ _ {m} hm hm1 ↦ by
      have hz := totallyReal_residue_mul_sqrt_discr (L := L)
      rw [hm, show (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 1) * 2 by rw [← pow_succ, Nat.sub_add_cancel hm1]]
        at hz
      linarith
  have hcm_zeta : ∀ (M : Type) [Field M] [NumberField M] [IsCMField M] (F : Type) [Field F]
      [NumberField F] [IsTotallyReal F] [Algebra F M] (hFM : Module.finrank F M = 2) {r : ℕ}
      (hr : Module.finrank ℚ F = r) (hr1 : 1 ≤ r),
      dedekindZeta_residue M * Real.sqrt |(NumberField.discr M : ℝ)| *
          (torsionOrder M : ℝ) * (IsCMField.indexRealUnits M : ℝ) =
        (2 : ℝ) ^ (r - 1) * (2 * Real.pi) ^ r * regulator F * (NumberField.classNumber M : ℝ) := by
    intro M _ _ _ F _ _ _ _ hFM r hr _
    have : Algebra.IsQuadraticExtension F M := ⟨hFM⟩
    have hdegM : Module.finrank ℚ M = 2 * r := by
      have h := Module.finrank_mul_finrank ℚ F M; rw [hr, hFM, mul_comm] at h; exact h.symm
    have hr2M : nrComplexPlaces M = r := by have := IsTotallyComplex.finrank M; omega
    have hrkM : NumberField.Units.rank M = r - 1 := by
      rw [NumberField.Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
        IsTotallyComplex.nrRealPlaces_eq_zero, zero_add, hr2M]
    have hregF : regulator (NumberField.maximalRealSubfield M) = regulator F :=
      (regulator_eq_of_algEquiv_of_isTotallyReal
        (NumberField.CMExtension.equivMaximalRealSubfield F M).toRatAlgEquiv).symm
    have hregM : regulator M * (IsCMField.indexRealUnits M : ℝ) =
        (2 : ℝ) ^ (r - 1) * regulator F := by
      have hdiv := IsCMField.regulator_div_regulator_eq_two_pow_mul_indexRealUnits_inv M
      have hRF : regulator F ≠ 0 := (regulator_pos F).ne'
      have hQI : (IsCMField.indexRealUnits M : ℝ) ≠ 0 := by
        rcases IsCMField.indexRealUnits_eq_one_or_two M with h | h <;> simp [h]
      rw [hrkM, hregF, div_eq_iff hRF] at hdiv; rw [hdiv]
      linear_combination (2 : ℝ) ^ (r - 1) * regulator F * inv_mul_cancel₀ hQI
    have hden : (torsionOrder M : ℝ) * Real.sqrt |(NumberField.discr M : ℝ)| ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (torsionOrder_pos M).ne')
        (Real.sqrt_pos_of_pos
          (abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero M)))).ne'
    have hz := dedekindZeta_residue_def M
    rw [IsTotallyComplex.nrRealPlaces_eq_zero, pow_zero, one_mul, hr2M, eq_div_iff hden] at hz
    linear_combination (IsCMField.indexRealUnits M : ℝ) * hz +
      (2 * Real.pi) ^ r * (NumberField.classNumber M : ℝ) * hregM
  have hk3_deg : Module.finrank ℚ k₃ = 2 * g := by
    have h := Module.finrank_mul_finrank ℚ k k₃; rw [hk₃] at h; omega
  have hk3_k' : Module.finrank k₃ k' = 2 := by
    have h := Module.finrank_mul_finrank k k₃ k'; rw [hk₃, hdeg] at h; omega
  have hsqrt_eq : Real.sqrt |(NumberField.discr k : ℝ)| ^ 2 *
      Real.sqrt |(NumberField.discr k' : ℝ)| =
      Real.sqrt |(NumberField.discr k₁ : ℝ)| * Real.sqrt |(NumberField.discr k₂ : ℝ)| *
        Real.sqrt |(NumberField.discr k₃ : ℝ)| := by
    rw [Real.sq_sqrt (abs_nonneg _), ← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_mul (sq_nonneg _),
      hdiscr_eq, Real.sqrt_mul (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
      Real.sqrt_mul (abs_nonneg _)]
  let ζd (L : Type) [Field L] [NumberField L] : ℝ :=
    dedekindZeta_residue L * Real.sqrt |(NumberField.discr L : ℝ)|
  have hA_eq : ζd k ^ 2 * ζd k' = ζd k₁ * ζd k₂ * ζd k₃ := by
    dsimp only [ζd]
    linear_combination Real.sqrt |(NumberField.discr k : ℝ)| ^ 2 *
      Real.sqrt |(NumberField.discr k' : ℝ)| * hres_eq +
      dedekindZeta_residue k₁ * dedekindZeta_residue k₂ * dedekindZeta_residue k₃ * hsqrt_eq
  have hpow2 : (2 : ℝ) ^ (g - 1) * (2 : ℝ) ^ (g - 1) * (2 : ℝ) ^ (2 * g - 1) =
      (2 : ℝ) ^ (4 * g - 3) := by rw [← pow_add, ← pow_add]; congr 1; omega
  have hpowpi : (2 * Real.pi) ^ g * (2 * Real.pi) ^ g = (2 * Real.pi) ^ (2 * g) := by
    rw [← pow_add, ← two_mul]
  let C : ℝ := (2 : ℝ) ^ (4 * g - 3) * (2 * Real.pi) ^ (2 * g) * regulator k ^ 2 * regulator k₃
  have hLHS : ζd k ^ 2 * (ζd k' * (torsionOrder k' : ℝ) * (IsCMField.indexRealUnits k' : ℝ)) =
      C * ((NumberField.classNumber k : ℝ) ^ 2 * (NumberField.classNumber k' : ℝ)) := by
    dsimp only [ζd, C]
    rw [hreal_zeta k rfl hg, hcm_zeta k' k₃ hk3_k' hk3_deg (by omega), ← hpow2]; ring
  have hRHS : (ζd k₁ * (torsionOrder k₁ : ℝ) * (IsCMField.indexRealUnits k₁ : ℝ)) *
      (ζd k₂ * (torsionOrder k₂ : ℝ) * (IsCMField.indexRealUnits k₂ : ℝ)) * ζd k₃ =
      C * ((NumberField.classNumber k₁ : ℝ) * (NumberField.classNumber k₂ : ℝ) *
        (NumberField.classNumber k₃ : ℝ)) := by
    dsimp only [ζd, C]
    rw [hcm_zeta k₁ k hk₁ rfl hg, hcm_zeta k₂ k hk₂ rfl hg, hreal_zeta k₃ hk3_deg (by omega),
      ← hpow2, ← hpowpi]; ring
  have hC_pos : 0 < C := mul_pos (mul_pos (mul_pos (by positivity) (by positivity))
    (pow_pos (regulator_pos k) 2)) (regulator_pos k₃)
  apply Nat.cast_injective (R := ℝ); push_cast
  refine mul_left_cancel₀ hC_pos.ne' ?_
  linear_combination
    (IsCMField.indexRealUnits k₁ : ℝ) * (IsCMField.indexRealUnits k₂ : ℝ) *
        (torsionOrder k₁ : ℝ) * (torsionOrder k₂ : ℝ) * (torsionOrder k' : ℝ) *
        (IsCMField.indexRealUnits k' : ℝ) * hA_eq -
      (IsCMField.indexRealUnits k₁ : ℝ) * (IsCMField.indexRealUnits k₂ : ℝ) *
        (torsionOrder k₁ : ℝ) * (torsionOrder k₂ : ℝ) * hLHS +
      (IsCMField.indexRealUnits k' : ℝ) * (torsionOrder k' : ℝ) * hRHS

/-- **Lemma 5.1 (, Lemmermeyer's CM biquadratic class number
formula):** for a Galois biquadratic CM extension $k' / k$ over a totally real base field $k$ with
distinct CM quadratic subextensions $k_1, k_2$ and totally real quadratic subextension $k_3$,
$Q_{k_1} Q_{k_2} \omega_{k_1} \omega_{k_2} h(k)^2 h(k') =
Q_{k'} \omega_{k'} h(k_1) h(k_2) h(k_3)$. -/
theorem cm_biquadratic_classNumber {k k' : Type*} [Field k] [NumberField k] [IsTotallyReal k]
    [Field k'] [NumberField k'] [IsCMField k'] [Algebra k k'] [IsGalois k k']
    (hexp : Monoid.exponent (k' ≃ₐ[k] k') ∣ 2) (hdeg : Module.finrank k k' = 4)
    {k₁ k₂ k₃ : IntermediateField k k'} [IsCMField k₁] [IsCMField k₂] [IsTotallyReal k₃]
    (hk₁ : Module.finrank k k₁ = 2) (hk₂ : Module.finrank k k₂ = 2)
    (hk₃ : Module.finrank k k₃ = 2) (h12 : k₁ ≠ k₂) :
    IsCMField.indexRealUnits k₁ * IsCMField.indexRealUnits k₂ *
        torsionOrder k₁ * torsionOrder k₂ *
        NumberField.classNumber k ^ 2 * NumberField.classNumber k' =
      IsCMField.indexRealUnits k' * torsionOrder k' *
        NumberField.classNumber k₁ * NumberField.classNumber k₂ *
        NumberField.classNumber k₃ := by
  let φ : k' →+* ℂ := Classical.choice inferInstance
  let k'₀ : IntermediateField ℚ ℂ := φ.toRatAlgHom.fieldRange
  let e' : k' ≃ₐ[ℚ] k'₀ := φ.toRatAlgHom.equivFieldRange
  have : NumberField k'₀ := { to_finiteDimensional := e'.toLinearEquiv.finiteDimensional }
  let ψ : k →ₐ[ℚ] k'₀ := e'.toAlgHom.comp (IsScalarTower.toAlgHom ℚ k k')
  let k₀ : IntermediateField ℚ k'₀ := ψ.fieldRange
  let ek : k ≃ₐ[ℚ] k₀ := ψ.equivFieldRange
  have : NumberField k₀ := { to_finiteDimensional := ek.toLinearEquiv.finiteDimensional }
  have : IsTotallyReal k₀ := NumberField.IsTotallyReal.ofRingEquiv ek.toRingEquiv
  have : IsCMField k'₀ := isCMField_of_ringEquiv e'.toRingEquiv
  have hdeg₀ : Module.finrank k₀ k'₀ = 4 :=
    (Algebra.finrank_eq_of_equiv_equiv ek.toRingEquiv e'.toRingEquiv (by ext; rfl)).symm.trans hdeg
  let autEquiv : (k' ≃ₐ[k] k') ≃* (k'₀ ≃ₐ[k₀] k'₀) :=
    { toFun := fun σ ↦
        { toRingEquiv := e'.toRingEquiv.symm.trans (σ.toRingEquiv.trans e'.toRingEquiv)
          commutes' := fun c ↦ by
            obtain ⟨a, rfl⟩ : ∃ a : k, ek a = c := ⟨ek.symm c, ek.apply_symm_apply c⟩
            change e' (σ (e'.symm (e' (algebraMap k k' a)))) = e' (algebraMap k k' a)
            rw [e'.symm_apply_apply, σ.commutes] }
      invFun := fun τ ↦
        { toRingEquiv := e'.toRingEquiv.trans (τ.toRingEquiv.trans e'.toRingEquiv.symm)
          commutes' := fun a ↦ by
            change e'.symm (τ (algebraMap k₀ k'₀ (ek a))) = algebraMap k k' a
            rw [τ.commutes]; exact e'.symm_apply_apply _ }
      left_inv := fun _ ↦ by ext; simp
      right_inv := fun _ ↦ by ext; simp, map_mul' := fun _ _ ↦ by ext; simp }
  have hexp₀ : Monoid.exponent (k'₀ ≃ₐ[k₀] k'₀) ∣ 2 := by
    rwa [← Monoid.exponent_eq_of_mulEquiv autEquiv]
  have : IsGalois k₀ k'₀ :=
    IsGalois.of_equiv_equiv (f := ek.toRingEquiv) (g := e'.toRingEquiv) (by ext; rfl)
  let mapIF : IntermediateField k k' → IntermediateField k₀ k'₀ := fun F ↦
    (F.toSubfield.map e'.toRingHom).toIntermediateField fun c ↦
      ⟨algebraMap k k' (ek.symm c), F.algebraMap_mem _, by
        change e' (algebraMap k k' (ek.symm c)) = algebraMap k₀ k'₀ c
        rw [show e' (algebraMap k k' (ek.symm c)) = algebraMap k₀ k'₀ (ek (ek.symm c)) from rfl,
          ek.apply_symm_apply]⟩
  let equivIF : ∀ F : IntermediateField k k', F ≃+* mapIF F := fun F ↦
    { toFun := fun x ↦ ⟨e' x.1, x.1, x.2, rfl⟩
      invFun := fun y ↦ ⟨e'.symm y.1, by obtain ⟨x, hx, h⟩ := y.2; simpa [← h] using hx⟩
      left_inv := fun x ↦ Subtype.ext (e'.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e'.apply_symm_apply y.1)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul e' _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add e' _ _) }
  have hfinIF : ∀ F : IntermediateField k k', Module.finrank k₀ (mapIF F) = Module.finrank k F :=
    fun F ↦ (Algebra.finrank_eq_of_equiv_equiv ek.toRingEquiv (equivIF F) (by ext; rfl)).symm
  have : IsCMField (mapIF k₁) := isCMField_of_ringEquiv (equivIF k₁)
  have : IsCMField (mapIF k₂) := isCMField_of_ringEquiv (equivIF k₂)
  have : IsTotallyReal (mapIF k₃) := NumberField.IsTotallyReal.ofRingEquiv (equivIF k₃)
  have h12₀ : mapIF k₁ ≠ mapIF k₂ := fun h ↦ h12 <| by
    ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨z, hz, hze⟩ : e' x ∈ mapIF k₂ := h ▸ ⟨x, hx, rfl⟩; rwa [e'.injective hze] at hz
    · obtain ⟨z, hz, hze⟩ : e' x ∈ mapIF k₁ := h.symm ▸ ⟨x, hx, rfl⟩; rwa [e'.injective hze] at hz
  have h0 := cm_biquadratic_classNumber_type0 hexp₀ hdeg₀
    (k₁ := mapIF k₁) (k₂ := mapIF k₂) (k₃ := mapIF k₃)
    ((hfinIF k₁).trans hk₁) ((hfinIF k₂).trans hk₂) ((hfinIF k₃).trans hk₃) h12₀
  rwa [← indexRealUnits_eq_of_ringEquiv (equivIF k₁), ← indexRealUnits_eq_of_ringEquiv (equivIF k₂),
    ← indexRealUnits_eq_of_ringEquiv e'.toRingEquiv, ← torsionOrder_eq_of_ringEquiv (equivIF k₁),
    ← torsionOrder_eq_of_ringEquiv (equivIF k₂), ← torsionOrder_eq_of_ringEquiv e'.toRingEquiv,
    ← ek.toRingEquiv.classNumber_eq, ← e'.toRingEquiv.classNumber_eq,
    ← (equivIF k₁).classNumber_eq, ← (equivIF k₂).classNumber_eq,
    ← (equivIF k₃).classNumber_eq] at h0

/-- **Lemma 5.1, maximal-real-subfield form:** states Lemmermeyer's
CM biquadratic class number formula directly with `NumberField.maximalRealSubfield k'`. -/
theorem cm_biquadratic_classNumber_maximalRealSubfield {k k' : Type*} [Field k] [NumberField k]
    [IsTotallyReal k] [Field k'] [NumberField k'] [IsCMField k'] [Algebra k k'] [IsGalois k k']
    (hexp : Monoid.exponent (k' ≃ₐ[k] k') ∣ 2) (hdeg : Module.finrank k k' = 4)
    {k₁ k₂ : IntermediateField k k'} [IsCMField k₁] [IsCMField k₂]
    (hk₁ : Module.finrank k k₁ = 2) (hk₂ : Module.finrank k k₂ = 2) (h12 : k₁ ≠ k₂) :
    IsCMField.indexRealUnits k₁ * IsCMField.indexRealUnits k₂ *
        torsionOrder k₁ * torsionOrder k₂ *
        NumberField.classNumber k ^ 2 * NumberField.classNumber k' =
      IsCMField.indexRealUnits k' * torsionOrder k' *
        NumberField.classNumber k₁ * NumberField.classNumber k₂ *
        NumberField.classNumber (NumberField.maximalRealSubfield k') := by
  have hk_le : (algebraMap k k').fieldRange ≤ NumberField.maximalRealSubfield k' := by
    have : IsTotallyReal (algebraMap k k').fieldRange :=
      NumberField.IsTotallyReal.ofRingEquiv (algebraMap k k').rangeRestrictFieldEquiv
    exact IsTotallyReal.le_maximalRealSubfield _
  let k₃ : IntermediateField k k' :=
    (NumberField.maximalRealSubfield k').toIntermediateField fun a ↦ hk_le ⟨a, rfl⟩
  let e3 : k₃ ≃+* NumberField.maximalRealSubfield k' := RingEquiv.refl _
  have : IsTotallyReal k₃ := NumberField.IsTotallyReal.ofRingEquiv e3.symm
  have hk₃ : Module.finrank k k₃ = 2 := by
    have h1 := Module.finrank_mul_finrank ℚ k k'
    have h2 := Module.finrank_mul_finrank ℚ k k₃
    have h3 := Module.finrank_mul_finrank ℚ (NumberField.maximalRealSubfield k') k'
    rw [e3.toRatAlgEquiv.toLinearEquiv.finrank_eq] at h2
    rw [Algebra.IsQuadraticExtension.finrank_eq_two (NumberField.maximalRealSubfield k') k'] at h3
    have := Module.finrank_pos (R := ℚ) (M := k); rw [hdeg] at h1; nlinarith
  rw [← e3.classNumber_eq]
  exact cm_biquadratic_classNumber hexp hdeg hk₁ hk₂ hk₃ h12

/-- $K = \mathbb{Q}(\zeta_8)$ is a CM field. -/
scoped instance instIsCMFieldCyclotomicEightField : IsCMField cyclotomicEightField := by
  have := IsCyclotomicExtension.isAbelianGalois {8} ℚ cyclotomicEightField
  exact IsCMField.of_isAbelianGalois cyclotomicEightField

/-- $L_d = \mathbb{Q}(i, \sqrt{2}, \sqrt{d})$ is a CM field for every $d \in \mathbb{Z}$. -/
scoped instance instIsCMFieldTriquadraticField (d : ℤ) : IsCMField (triquadraticField d) := by
  have := TauCeti.Multiquadratic.isAbelianGalois_of_exponent_dvd_two
    (aut_exponent_dvd_two_triquadraticField d)
  exact IsCMField.of_isAbelianGalois (triquadraticField d)

/-- Galois property and exponent divisibility by $2$ for $\mathbb{Q}(x, y)$ when
$x^2, y^2 \in \mathbb{Q}$. -/
theorem adjoin_pair_galois_exp {x y : ℂ} {a b : ℚ}
    (hx : x ^ 2 = algebraMap ℚ ℂ a) (hy : y ^ 2 = algebraMap ℚ ℂ b) :
    IsGalois ℚ ℚ⟮x, y⟯ ∧ Monoid.exponent (ℚ⟮x, y⟯ ≃ₐ[ℚ] ℚ⟮x, y⟯) ∣ 2 := by
  have hrange : Set.range (![x, y] : Fin 2 → ℂ) = {x, y} := by ext z; simp [or_comm]
  have hroot : ∀ i : Fin 2,
      (![x, y] : Fin 2 → ℂ) i ^ 2 = algebraMap ℚ ℂ ((![a, b] : Fin 2 → ℚ) i) :=
    fun i ↦ by fin_cases i <;> simp [hx, hy]
  refine ⟨by have h := TauCeti.Multiquadratic.isGalois hroot; rwa [hrange] at h, ?_⟩
  rw [Monoid.exponent_eq_of_mulEquiv
    (AlgEquiv.autCongr (IntermediateField.equivOfEq (congrArg _ hrange.symm)))]
  exact TauCeti.Multiquadratic.aut_exponent_dvd_two hroot

/-- Degree $4$ over $\mathbb{Q}$ for $\mathbb{Q}(x, y)$ when $a, b, ab$ are squarefree and
$\ne 1$. -/
theorem finrank_adjoin_pair_eq_four {x y : ℂ} {a b : ℤ}
    (hx : x ^ 2 = (a : ℂ)) (hy : y ^ 2 = (b : ℂ))
    (ha : Squarefree a) (ha1 : a ≠ 1) (hb : Squarefree b) (hb1 : b ≠ 1)
    (hab : Squarefree (a * b)) (hab1 : a * b ≠ 1) :
    Module.finrank ℚ ℚ⟮x, y⟯ = 4 := by
  have hrange : Set.range (![x, y] : Fin 2 → ℂ) = {x, y} := by ext z; simp [or_comm]
  have hroot : ∀ i : Fin 2,
      (![x, y] : Fin 2 → ℂ) i ^ 2 = algebraMap ℚ ℂ ((![(a : ℚ), (b : ℚ)] : Fin 2 → ℚ) i) :=
    fun i ↦ by fin_cases i <;> simp [hx, hy]
  have hf := TauCeti.Multiquadratic.finrank_adjoin_range (root := ![x, y]) hroot fun S hS ↦ by
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
    · rw [show S = {0, 1} by ext i; fin_cases i <;> simp [h0, h1], Finset.prod_pair (by decide)]
      simpa [Int.cast_mul] using not_isSquare_intCast_of_squarefree_of_ne_one hab hab1
    · rw [show S = {0} by ext i; fin_cases i <;> simp [h0, h1], Finset.prod_singleton]
      exact not_isSquare_intCast_of_squarefree_of_ne_one ha ha1
    · rw [show S = {1} by ext i; fin_cases i <;> simp [h0, h1], Finset.prod_singleton]
      exact not_isSquare_intCast_of_squarefree_of_ne_one hb hb1
    · obtain ⟨i, hi⟩ := hS; fin_cases i <;> contradiction
  rwa [hrange, Nat.card_eq_fintype_card, Fintype.card_fin] at hf

/-- $\mathbb{Q}(\sqrt{d}, i)$ is Galois over $\mathbb{Q}$ for every $d \in \mathbb{Z}$. -/
scoped instance instIsGaloisImagBiquadraticI (d : ℤ) : IsGalois ℚ (imagBiquadraticI d) :=
  (adjoin_pair_galois_exp (x := csqrtInt d) (y := Complex.I)
    (a := d) (b := -1) (by simp [csqrtInt_sq]) (by simp [Complex.I_sq])).1

/-- $\mathbb{Q}(\sqrt{d}, i)$ is a CM field for every $d \in \mathbb{Z}$. -/
scoped instance instIsCMFieldImagBiquadraticI (d : ℤ) : IsCMField (imagBiquadraticI d) := by
  obtain ⟨_, hexp⟩ := adjoin_pair_galois_exp (x := csqrtInt d) (y := Complex.I)
    (a := d) (b := -1) (by simp [csqrtInt_sq]) (by simp [Complex.I_sq])
  have := TauCeti.Multiquadratic.isAbelianGalois_of_exponent_dvd_two hexp
  have : IsTotallyComplex (imagBiquadraticI d) :=
    NumberField.isTotallyComplex_of_sq_ratCast_of_neg
      (x := (⟨Complex.I, subset_adjoin ℚ _ (by simp)⟩ : imagBiquadraticI d))
      (r := -1) (Subtype.ext (by simp [Complex.I_sq])) (by norm_num)
  exact IsCMField.of_isAbelianGalois (imagBiquadraticI d)

/-- For $m < 0$, $\mathbb{Q}(\sqrt{2}, \sqrt{m})$ is a CM field. -/
theorem isCMField_biquadraticSqrtTwo_of_neg {m : ℤ} (hm : m < 0) :
    IsCMField (biquadraticSqrtTwo m) := by
  obtain ⟨hg, hexp⟩ := adjoin_pair_galois_exp (x := ((Real.sqrt 2 : ℝ) : ℂ)) (y := csqrtInt m)
    (a := 2) (b := m) (by simp [← Complex.ofReal_pow]) (by simp [csqrtInt_sq])
  have := TauCeti.Multiquadratic.isAbelianGalois_of_exponent_dvd_two hexp
  have : IsTotallyComplex (biquadraticSqrtTwo m) :=
    NumberField.isTotallyComplex_of_sq_ratCast_of_neg
      (x := (⟨csqrtInt m, subset_adjoin ℚ _ (by simp)⟩ : biquadraticSqrtTwo m))
      (r := (m : ℚ)) (Subtype.ext (by simp [csqrtInt_sq])) (by exact_mod_cast hm)
  exact IsCMField.of_isAbelianGalois (biquadraticSqrtTwo m)

/-- The CM Hasse unit index $Q_K$ of $K = \mathbb{Q}(\zeta_8)$ equals $1$. -/
theorem indexRealUnits_cyclotomicEightField :
    IsCMField.indexRealUnits cyclotomicEightField = 1 := by
  rw [IsCMField.indexRealUnits, Subgroup.index_eq_one, eq_top_iff,
    ← units_cyclotomicEightField_eq_closure, Subgroup.closure_le]
  rintro u (rfl | rfl)
  · exact Subgroup.mem_sup_right <| isOfFinOrder_iff_pow_eq_one.mpr
      ⟨8, by norm_num, isPrimitiveRoot_zeta8.pow_eq_one⟩
  · refine Subgroup.mem_sup_left <| (IsCMField.unitsComplexConj_eq_self_iff _ _).mp ?_
    apply Units.ext; apply RingOfIntegers.ext; apply cyclotomicEightField.val.injective
    exact (IsCMField.complexEmbedding_complexConj cyclotomicEightField
      cyclotomicEightField.val.toRingHom (eps2 : cyclotomicEightField)).trans (by
      rw [show cyclotomicEightField.val.toRingHom (eps2 : cyclotomicEightField) =
        ((eps2 : cyclotomicEightField) : ℂ) from rfl, coe_eps2, map_add, map_one,
        Complex.conj_ofReal])

private lemma isTotallyReal_of_adjoin_subset_real {S : Set ℂ}
    [IsGalois ℚ (IntermediateField.adjoin ℚ S)]
    (hS : ∀ z ∈ S, starRingEnd ℂ z = z) :
    IsTotallyReal (IntermediateField.adjoin ℚ S) := by
  set F := IntermediateField.adjoin ℚ S
  let R : IntermediateField ℚ ℂ :=
    (RingHom.eqLocusField (starRingEnd ℂ) (RingHom.id ℂ)).toIntermediateField fun q ↦ by simp
  have hle : F ≤ R := IntermediateField.adjoin_le_iff.mpr fun z hz ↦ hS z hz
  refine ⟨fun w ↦ ?_⟩
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff]
  obtain ⟨ν, hν⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ)
    F.val.toRingHom w.embedding (by ext; simp)
  rw [← hν]; ext x; exact hle (ν.symm x).2

/-- Pulls an intermediate field $F \le M$ of $\mathbb{C}/\mathbb{Q}$ back to
`IntermediateField ℚ M`. -/
@[expose] noncomputable def liftRatIF {F M : IntermediateField ℚ ℂ} (_h : F ≤ M) :
    IntermediateField ℚ M :=
  (F.toSubfield.comap M.val.toRingHom).toIntermediateField fun q ↦ F.algebraMap_mem q

/-- $\mathbb{Q}$-algebra equivalence between `liftRatIF h` and $F$. -/
@[expose] noncomputable def liftRatIFEquiv {F M : IntermediateField ℚ ℂ} (h : F ≤ M) :
    liftRatIF h ≃ₐ[ℚ] F :=
  { toFun := fun x ↦ ⟨(x.1 : ℂ), x.2⟩, invFun := fun y ↦ ⟨⟨(y : ℂ), h y.2⟩, y.2⟩
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
    map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }

/-- Degree $2$ and discriminant formula for `quadraticSubfield m` when $m$ is squarefree and
$m \ne 1$. -/
theorem quadraticSubfield_finrank_and_discr {m : ℤ} (hsf : Squarefree m) (hm1 : m ≠ 1) :
    Module.finrank ℚ (quadraticSubfield m) = 2 ∧
      NumberField.discr (quadraticSubfield m) =
        TauCeti.Multiquadratic.fundamentalDiscriminant m := by
  have hsq : csqrtInt m ^ 2 = algebraMap ℚ ℂ (m : ℚ) := by simp [csqrtInt_sq]
  have hnsq := not_isSquare_intCast_of_squarefree_of_ne_one hsf hm1
  exact ⟨TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hsq hnsq,
    (@NumberField.discr_eq_discr_of_algEquiv _ _ _ _ _ _ AlgEquiv.refl).trans
      (TauCeti.Multiquadratic.discr_adjoin_sq_eq hsf hsq hnsq)⟩

/-- Each of the seven quadratic radicands $m \in \{-1, 2, -2, d, -d, 2d, -2d\}$ yields a subfield
`quadraticSubfield m ≤ triquadraticField d`. -/
theorem quadraticSubfield_le_triquadratic {d m : ℤ}
    (hm : m ∈ ([-1, 2, -2, d, -d, 2 * d, -2 * d] : List ℤ)) :
    quadraticSubfield m ≤ triquadraticField d := by
  rw [adjoin_le_iff]; rintro z rfl
  have hi : Complex.I ∈ triquadraticField d := subset_adjoin ℚ _ (by simp)
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ∈ triquadraticField d := subset_adjoin ℚ _ (by simp)
  have hd : csqrtInt d ∈ triquadraticField d := subset_adjoin ℚ _ (by simp)
  have hneg : ∀ k : ℤ, csqrtInt k ∈ triquadraticField d → csqrtInt (-k) ∈ triquadraticField d :=
    fun k hk ↦ by rw [csqrtInt_neg]; split_ifs; exacts [mul_mem hi hk, neg_mem (mul_mem hi hk)]
  have hc2 : csqrtInt 2 ∈ triquadraticField d := by
    rw [csqrtInt_of_nonneg (by omega)]; norm_num; exact h2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [csqrtInt_of_neg (by omega)]; simpa using hi
  · exact hc2
  · exact hneg 2 hc2
  · exact hd
  · exact hneg d hd
  · rw [csqrtInt_two_mul]; exact mul_mem h2 hd
  · rw [show -2 * d = -(2 * d) by ring]; exact hneg (2 * d) (by
      rw [csqrtInt_two_mul]; exact mul_mem h2 hd)

/-- Injectivity of `TauCeti.Multiquadratic.fundamentalDiscriminant` on $\mathbb{Z}$. -/
theorem fundamentalDiscriminant_injective {a b : ℤ}
    (h : TauCeti.Multiquadratic.fundamentalDiscriminant a =
      TauCeti.Multiquadratic.fundamentalDiscriminant b) : a = b := by
  by_cases ha : a % 4 = 1 <;> by_cases hb : b % 4 = 1
  · rwa [TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_eq_one ha,
      TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_eq_one hb] at h
  · rw [TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_eq_one ha,
      TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one hb] at h; omega
  · rw [TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one ha,
      TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_eq_one hb] at h; omega
  · rw [TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one ha,
      TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one hb] at h; omega

/-- Indexed family of the seven quadratic subfield radicands of $L_d$. -/
def triquadRad (d : ℤ) : Fin 7 → ℤ := ![-1, 2, -2, d, -d, 2 * d, -2 * d]

/-- Definitional equation for `triquadRad`. -/
lemma triquadRad_def (d : ℤ) : triquadRad d = ![-1, 2, -2, d, -d, 2 * d, -2 * d] := by rfl

/-- Evaluation of `triquadRad` at an index `i : Fin 7`. -/
@[simp] lemma triquadRad_apply (d : ℤ) (i : Fin 7) :
    triquadRad d i = ![-1, 2, -2, d, -d, 2 * d, -2 * d] i := by rfl

/-- Product of a function over the seven radicands `triquadRad d`. -/
theorem prod_triquadRad {M : Type*} [CommMonoid M] (f : ℤ → M) (d : ℤ) :
    ∏ i : Fin 7, f (triquadRad d i) =
      f (-1) * f 2 * f (-2) * f d * f (-d) * f (2 * d) * f (-2 * d) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
    Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_one]
  dsimp [triquadRad]
  ac_rfl

/-- Each `triquadRad d i` belongs to `[-1, 2, -2, d, -d, 2 * d, -2 * d]`. -/
theorem triquadRad_mem (d : ℤ) (i : Fin 7) :
    triquadRad d i ∈ ([-1, 2, -2, d, -d, 2 * d, -2 * d] : List ℤ) := by
  fin_cases i <;> simp [triquadRad]

/-- Each `triquadRad d i` is squarefree and distinct from $1$ for odd squarefree $|d| > 1$. -/
theorem triquadRad_sf_ne_one {d : ℤ} (hodd : Odd d) (hsf : Squarefree d)
    (hgt : 1 < d.natAbs) (i : Fin 7) : Squarefree (triquadRad d i) ∧ triquadRad d i ≠ 1 := by
  have hcop : IsCoprime (2 : ℤ) d := by obtain ⟨k, rfl⟩ := hodd; exact ⟨-k, 1, by ring⟩
  have hsf_2d := squarefree_mul_iff.mpr ⟨hcop.isRelPrime, Int.prime_two.squarefree, hsf⟩
  fin_cases i <;> dsimp [triquadRad]
  exacts [⟨squarefree_one.neg, by decide⟩, ⟨Int.prime_two.squarefree, by decide⟩,
    ⟨Int.prime_two.squarefree.neg, by decide⟩, ⟨hsf, by omega⟩, ⟨hsf.neg, by omega⟩,
    ⟨hsf_2d, by omega⟩, ⟨by simpa [neg_mul] using hsf_2d.neg, by omega⟩]

/-- Enumeration and injectivity of the seven quadratic subfields of $L_d$ for odd squarefree
$|d| > 1$. -/
theorem quadraticSubfields_triquadratic_eq_image {d : ℤ} (hodd : Odd d) (hsf : Squarefree d)
    (hgt : 1 < d.natAbs) :
    Function.Injective
      (fun i : Fin 7 ↦ liftRatIF (quadraticSubfield_le_triquadratic (triquadRad_mem d i))) ∧
    TauCeti.Multiquadratic.quadraticSubfields ℚ (triquadraticField d) =
      @Finset.image _ _ (Classical.decEq _)
        (fun i : Fin 7 ↦ liftRatIF (quadraticSubfield_le_triquadratic (triquadRad_mem d i)))
        Finset.univ := by
  classical
  set g : Fin 7 → IntermediateField ℚ (triquadraticField d) :=
    fun i ↦ liftRatIF (quadraticSubfield_le_triquadratic (triquadRad_mem d i))
  have hdiscr : ∀ i, NumberField.discr (g i) =
      TauCeti.Multiquadratic.fundamentalDiscriminant (triquadRad d i) := fun i ↦ by
    obtain ⟨hsfi, hnei⟩ := triquadRad_sf_ne_one hodd hsf hgt i
    exact (NumberField.discr_eq_discr_of_algEquiv _ (liftRatIFEquiv _)).trans
      (quadraticSubfield_finrank_and_discr hsfi hnei).2
  have hinj : Function.Injective g := fun i j hij ↦ by
    have hd := (NumberField.discr_eq_discr_of_algEquiv _ (IntermediateField.equivOfEq hij))
    rw [hdiscr, hdiscr] at hd
    have hm := fundamentalDiscriminant_injective hd
    obtain ⟨k, rfl⟩ := hodd
    fin_cases i <;> fin_cases j <;> simp [triquadRad] at hm <;> omega
  refine ⟨hinj, (Finset.eq_of_subset_of_card_le (fun F hF ↦ ?_) ?_).symm⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨hsfi, hnei⟩ := triquadRad_sf_ne_one hodd hsf hgt i
    exact (TauCeti.Multiquadratic.mem_quadraticSubfields_iff _).mpr
      ((liftRatIFEquiv _).toLinearEquiv.finrank_eq.trans
        (quadraticSubfield_finrank_and_discr hsfi hnei).1)
  · rw [Finset.card_image_of_injective _ hinj, TauCeti.Multiquadratic.card_quadraticSubfields
      (aut_exponent_dvd_two_triquadraticField d), finrank_triquadraticField hodd hsf hgt]; rfl

private lemma sq_ne_neg_three_triquadraticField {d : ℤ} (hd5 : 5 ≤ d) (hodd : Odd d)
    (hsf : Squarefree d) (x : triquadraticField d) : x ^ 2 ≠ -3 := fun hx ↦ by
  classical
  obtain ⟨hmemx, hdx, -⟩ := discr_eq_neg_three_char.1 x (hx.trans (by norm_num))
  rw [(quadraticSubfields_triquadratic_eq_image hodd hsf (by omega)).2] at hmemx
  obtain ⟨i, -, hF_eq⟩ := Finset.mem_image.mp hmemx
  obtain ⟨hsfi, hnei⟩ := triquadRad_sf_ne_one hodd hsf (by omega) i
  have hdx' := (NumberField.discr_eq_discr_of_algEquiv _ (IntermediateField.equivOfEq hF_eq)).trans
    hdx
  rw [NumberField.discr_eq_discr_of_algEquiv _ (liftRatIFEquiv _),
    (quadraticSubfield_finrank_and_discr hsfi hnei).2,
    ← TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_eq_one (d := -3) (by omega)]
    at hdx'
  have hm := fundamentalDiscriminant_injective hdx'
  fin_cases i <;> simp [triquadRad] at hm <;> omega

private lemma biquadraticSqrtTwo_neg_props {d : ℤ} (hodd : Odd d) (hsf : Squarefree d)
    (hgt : 1 < d.natAbs) :
    Squarefree (2 * d) ∧ biquadraticSqrtTwo (-d) ≤ triquadraticField d ∧
      Module.finrank ℚ (biquadraticSqrtTwo (-d)) = 4 ∧ Complex.I ∉ biquadraticSqrtTwo (-d) := by
  have hcop : IsCoprime (2 : ℤ) d := by obtain ⟨k, rfl⟩ := hodd; exact ⟨-k, 1, by ring⟩
  have hsf_2d := squarefree_mul_iff.mpr ⟨hcop.isRelPrime, Int.prime_two.squarefree, hsf⟩
  have hBm_le : biquadraticSqrtTwo (-d) ≤ triquadraticField d := by
    rw [← triquadraticField_neg d]
    exact adjoin_le_iff.mpr (by rintro z (rfl | rfl) <;> exact subset_adjoin ℚ _ (by simp))
  have hfinBm : Module.finrank ℚ (biquadraticSqrtTwo (-d)) = 4 :=
    finrank_adjoin_pair_eq_four (by rw [← Complex.ofReal_pow]; norm_num) (csqrtInt_sq (-d))
      Int.prime_two.squarefree (by decide) hsf.neg (by omega)
      (by simpa [mul_neg] using hsf_2d.neg) (by omega)
  refine ⟨hsf_2d, hBm_le, hfinBm, fun hiBm ↦ ?_⟩
  have htopL : triquadraticField d ≤ biquadraticSqrtTwo (-d) := by
    rw [← triquadraticField_neg d]; refine adjoin_le_iff.mpr ?_
    rintro z (rfl | rfl | rfl)
    exacts [hiBm, subset_adjoin ℚ _ (by simp), subset_adjoin ℚ _ (by simp)]
  have h8 := finrank_triquadraticField hodd hsf hgt
  rw [← le_antisymm hBm_le htopL, hfinBm] at h8; omega

private lemma torsionOrder_mul_biquadraticSqrtTwo_neg {d : ℤ} (hd : 1 < d) (hodd : Odd d)
    (hsf : Squarefree d) :
    torsionOrder cyclotomicEightField * torsionOrder (biquadraticSqrtTwo (-d)) =
      2 * torsionOrder (triquadraticField d) := by
  rw [torsionOrder_cyclotomicEightField]
  obtain ⟨_, hBm_le, _, hInot⟩ := biquadraticSqrtTwo_neg_props hodd hsf (by omega)
  obtain ⟨hgB, hexpB⟩ := adjoin_pair_galois_exp (x := ((Real.sqrt 2 : ℝ) : ℂ))
    (y := csqrtInt (-d)) (a := 2) (b := ((-d : ℤ) : ℚ))
    (by simp [← Complex.ofReal_pow]) (by simp [csqrtInt_sq])
  have : IsGalois ℚ (biquadraticSqrtTwo (-d)) := hgB
  change Monoid.exponent (biquadraticSqrtTwo (-d) ≃ₐ[ℚ] biquadraticSqrtTwo (-d)) ∣ 2 at hexpB
  have hno1B : ∀ x : biquadraticSqrtTwo (-d), x ^ 2 ≠ -1 := fun x hx ↦ hInot <| by
    have hxC : (x : ℂ) ^ 2 = Complex.I ^ 2 := by
      simpa [Complex.I_sq] using congrArg (biquadraticSqrtTwo (-d)).val hx
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxC with h | h
    exacts [h ▸ x.2, neg_eq_iff_eq_neg.mp h.symm ▸ neg_mem x.2]
  have h8dvd : 8 ∣ torsionOrder (triquadraticField d) := by
    have hdvd := TauCeti.Multiquadratic.torsionOrder_dvd_of_intermediateField
      (liftRatIF (cyclotomicEightField_le_triquadraticField d))
    rwa [torsionOrder_eq_of_ringEquiv (liftRatIFEquiv _).toRingEquiv,
      torsionOrder_cyclotomicEightField] at hdvd
  have hmemL := TauCeti.Multiquadratic.torsionOrder_mem_finset
    (aut_exponent_dvd_two_triquadraticField d)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmemL
  by_cases hd3 : d = 3
  · subst hd3
    let rd : biquadraticSqrtTwo (-3) := ⟨csqrtInt (-3), subset_adjoin ℚ _ (by simp)⟩
    have hwB : torsionOrder (biquadraticSqrtTwo (-3)) = 6 := by
      have hrd_sq : rd ^ 2 = ((-3 : ℤ) : biquadraticSqrtTwo (-3)) :=
        Subtype.ext (by push_cast [rd]; simp [csqrtInt_sq]; rfl)
      have h6dvd : 6 ∣ torsionOrder (biquadraticSqrtTwo (-3)) := by
        obtain ⟨_, _, hw6, -⟩ := discr_eq_neg_three_char.1 rd hrd_sq
        exact hw6 ▸ TauCeti.Multiquadratic.torsionOrder_dvd_of_intermediateField ℚ⟮rd⟯
      have hnot4 : ¬ 4 ∣ torsionOrder (biquadraticSqrtTwo (-3)) := fun ⟨k, hk⟩ ↦ by
        obtain ⟨ζ, hζ⟩ := TauCeti.NumberField.Units.exists_isPrimitiveRoot_torsionOrder
          (K := biquadraticSqrtTwo (-3))
        have hμ4 := hζ.pow (torsionOrder_pos _) (a := k) (b := 4) (by rw [hk, mul_comm])
        exact hno1B (ζ ^ k) (hμ4.pow (by norm_num) (a := 2) (b := 2) rfl).eq_neg_one_of_two_right
      have hmem := TauCeti.Multiquadratic.torsionOrder_mem_finset hexpB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h | h | h <;> omega
    have h6dvdL : 6 ∣ torsionOrder (triquadraticField 3) := by
      have hdvd := TauCeti.Multiquadratic.torsionOrder_dvd_of_intermediateField (liftRatIF hBm_le)
      rwa [torsionOrder_eq_of_ringEquiv (liftRatIFEquiv _).toRingEquiv, hwB] at hdvd
    have hwL : torsionOrder (triquadraticField 3) = 24 := by
      rcases hmemL with h | h | h | h | h | h <;> omega
    rw [hwB, hwL]
  · have hd5 : 5 ≤ d := by obtain ⟨k, rfl⟩ := hodd; omega
    have hwB : torsionOrder (biquadraticSqrtTwo (-d)) = 2 :=
      (TauCeti.Multiquadratic.torsionOrder_eq_two_iff_forall_sq_ne hexpB).mpr
        ⟨hno1B, fun x hx ↦ sq_ne_neg_three_triquadraticField hd5 hodd hsf ⟨(x : ℂ), hBm_le x.2⟩
          (Subtype.ext (congrArg (Subtype.val : biquadraticSqrtTwo (-d) → ℂ) hx))⟩
    have hwL : torsionOrder (triquadraticField d) = 8 := by
      have hnot6 : ¬ 6 ∣ torsionOrder (triquadraticField d) := fun ⟨k, hk⟩ ↦ by
        obtain ⟨ζ, hζ⟩ := TauCeti.NumberField.Units.exists_isPrimitiveRoot_torsionOrder
          (K := triquadraticField d)
        have hcyc := TauCeti.isPrimitiveRoot_six_iff.mp
          (hζ.pow (torsionOrder_pos _) (a := k) (b := 6) (by rw [hk, mul_comm]))
        exact sq_ne_neg_three_triquadraticField hd5 hodd hsf (2 * ζ ^ k - 1)
          (by linear_combination 4 * hcyc)
      rcases hmemL with h | h | h | h | h | h <;> omega
    rw [hwB, hwL]

private noncomputable def liftBetween {F₁ F₂ F₃ : IntermediateField ℚ ℂ} [Algebra F₁ F₃]
    (ha : ∀ a : F₁, ((algebraMap F₁ F₃ a : F₃) : ℂ) = (a : ℂ))
    (h12 : F₁ ≤ F₂) (_h23 : F₂ ≤ F₃) : IntermediateField F₁ F₃ :=
  (F₂.toSubfield.comap F₃.val.toRingHom).toIntermediateField fun a ↦ by
    change ((algebraMap F₁ F₃ a : F₃) : ℂ) ∈ F₂; rw [ha a]; exact h12 a.2

private noncomputable def liftBetweenEquiv {F₁ F₂ F₃ : IntermediateField ℚ ℂ} [Algebra F₁ F₃]
    (ha : ∀ a : F₁, ((algebraMap F₁ F₃ a : F₃) : ℂ) = (a : ℂ))
    (h12 : F₁ ≤ F₂) (h23 : F₂ ≤ F₃) : liftBetween ha h12 h23 ≃+* F₂ :=
  { toFun := fun x ↦ ⟨(x.1 : ℂ), x.2⟩, invFun := fun y ↦ ⟨⟨(y : ℂ), h23 y.2⟩, y.2⟩
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
    map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }

private lemma finrank_liftBetween {F₁ F₂ F₃ : IntermediateField ℚ ℂ} [NumberField F₁]
    [NumberField F₃] [Algebra F₁ F₃] [IsScalarTower ℚ F₁ F₃]
    (ha : ∀ a : F₁, ((algebraMap F₁ F₃ a : F₃) : ℂ) = (a : ℂ))
    (h12 : F₁ ≤ F₂) (h23 : F₂ ≤ F₃) :
    Module.finrank ℚ F₁ * Module.finrank F₁ (liftBetween ha h12 h23) = Module.finrank ℚ F₂ := by
  have hm := Module.finrank_mul_finrank ℚ F₁ (liftBetween ha h12 h23)
  have heq : Module.finrank ℚ (liftBetween ha h12 h23) = Module.finrank ℚ F₂ :=
    LinearEquiv.finrank_eq
      { toFun := fun x ↦ ⟨(x.1 : ℂ), x.2⟩, invFun := fun y ↦ ⟨⟨(y : ℂ), h23 y.2⟩, y.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
  rwa [heq] at hm

/-- Degree $2$ and class number $1$ for $\mathbb{Q}(\sqrt{m})$ with $m \in \{-1, 2, -2\}$. -/
theorem classNumber_quadraticSubfield_small {m : ℤ} (hm : m ∈ ([-1, 2, -2] : List ℤ)) :
    Module.finrank ℚ (quadraticSubfield m) = 2 ∧
      NumberField.classNumber (quadraticSubfield m) = 1 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  have hsf : Squarefree m := by
    rcases hm with rfl | rfl | rfl
    exacts [squarefree_one.neg, Int.prime_two.squarefree, Int.prime_two.squarefree.neg]
  have hm1 : m ≠ 1 := by rcases hm with rfl | rfl | rfl <;> decide
  obtain ⟨hfin, hdiscr⟩ := quadraticSubfield_finrank_and_discr hsf hm1
  refine ⟨hfin, NumberField.classNumber_eq_one_iff.mpr <|
    TauCeti.NumberField.isPrincipalIdealRing_of_finrank_eq_two_of_natAbs_discr_le_nine hfin ?_⟩
  rcases hm with rfl | rfl | rfl <;>
    (rw [hdiscr, TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one (by omega)];
      decide)

/-- **Concrete specialization of Lemma 5.1 to $L_d / \mathbb{Q}(\sqrt{2})$ (class number form):**
for odd squarefree $d > 1$, $2 Q_{\mathbb{Q}(\sqrt{2}, \sqrt{-d})} h(L_d) =
Q_{L_d} h(\mathbb{Q}(\sqrt{2}, \sqrt{d})) h(\mathbb{Q}(\sqrt{2}, \sqrt{-d}))$. -/
theorem classNumber_triquadraticField_via_cm_kuroda {d : ℤ} (hd : 1 < d) (hodd : Odd d)
    (hsf : Squarefree d) :
    2 * IsCMField.indexRealUnits (biquadraticSqrtTwo (-d)) *
        NumberField.classNumber (triquadraticField d) =
      IsCMField.indexRealUnits (triquadraticField d) *
        NumberField.classNumber (biquadraticSqrtTwo d) *
        NumberField.classNumber (biquadraticSqrtTwo (-d)) := by
  have : IsCMField (biquadraticSqrtTwo (-d)) := isCMField_biquadraticSqrtTwo_of_neg (by omega)
  have hgt : 1 < d.natAbs := by omega
  obtain ⟨hsf_2d, hBm_le_L, hfinBm, hInot⟩ := biquadraticSqrtTwo_neg_props hodd hsf hgt
  have hc2 : csqrtInt 2 = ((Real.sqrt 2 : ℝ) : ℂ) := by
    rw [csqrtInt_of_nonneg (by omega)]; norm_num
  have h2_le : ∀ {S : Set ℂ}, ((Real.sqrt 2 : ℝ) : ℂ) ∈ S →
      quadraticSubfield 2 ≤ IntermediateField.adjoin ℚ S := fun hS ↦
    adjoin_le_iff.mpr (by rintro _ rfl; rw [hc2]; exact subset_adjoin ℚ _ hS)
  have h2_le_K := h2_le (S := {Complex.I, ((Real.sqrt 2 : ℝ) : ℂ)}) (by simp)
  have h2_le_Bm := h2_le (S := {((Real.sqrt 2 : ℝ) : ℂ), csqrtInt (-d)}) (by simp)
  have h2_le_Bp := h2_le (S := {((Real.sqrt 2 : ℝ) : ℂ), csqrtInt d}) (by simp)
  have hBp_le_L : biquadraticSqrtTwo d ≤ triquadraticField d :=
    adjoin_le_iff.mpr (by rintro z (rfl | rfl) <;> exact subset_adjoin ℚ _ (by simp))
  have h2_le_L := h2_le_K.trans (cyclotomicEightField_le_triquadraticField d)
  let _ : Algebra (quadraticSubfield 2) (triquadraticField d) :=
    (IntermediateField.inclusion h2_le_L).toAlgebra
  have : IsScalarTower ℚ (quadraticSubfield 2) (triquadraticField d) :=
    IsScalarTower.of_algHom (IntermediateField.inclusion h2_le_L)
  have : IsGalois (quadraticSubfield 2) (triquadraticField d) :=
    IsGalois.tower_top_of_isGalois ℚ (quadraticSubfield 2) (triquadraticField d)
  obtain ⟨hfinQ2, hclassQ2⟩ := classNumber_quadraticSubfield_small (m := 2) (by simp)
  have hdegL : Module.finrank (quadraticSubfield 2) (triquadraticField d) = 4 := by
    have hm := Module.finrank_mul_finrank ℚ (quadraticSubfield 2) (triquadraticField d)
    rw [hfinQ2, finrank_triquadraticField hodd hsf hgt] at hm; omega
  have hexpL : Monoid.exponent (triquadraticField d ≃ₐ[quadraticSubfield 2] triquadraticField d) ∣
      2 := Monoid.exponent_dvd_of_forall_pow_eq_one fun σ ↦ by
    obtain ⟨m, hm⟩ := aut_exponent_dvd_two_triquadraticField d
    have h1 : (σ.restrictScalars ℚ) ^ 2 = 1 := by
      rw [hm, pow_mul, Monoid.pow_exponent_eq_one, one_pow]
    ext x; exact congrArg Subtype.val (DFunLike.congr_fun h1 x)
  have : IsGalois ℚ (quadraticSubfield 2) := by
    have hg := TauCeti.Multiquadratic.isGalois (root := ![csqrtInt 2]) (d := ![(2 : ℚ)])
      (fun i ↦ by fin_cases i; simp [csqrtInt_sq])
    rwa [show Set.range (![csqrtInt 2] : Fin 1 → ℂ) = {csqrtInt 2} by ext; simp] at hg
  have : IsTotallyReal (quadraticSubfield 2) :=
    isTotallyReal_of_adjoin_subset_real (by rintro z rfl; rw [hc2]; exact Complex.conj_ofReal _)
  have : IsGalois ℚ (biquadraticSqrtTwo d) :=
    (adjoin_pair_galois_exp (x := ((Real.sqrt 2 : ℝ) : ℂ)) (y := csqrtInt d) (a := 2) (b := d)
      (by simp [← Complex.ofReal_pow]) (by simp [csqrtInt_sq])).1
  have : IsTotallyReal (biquadraticSqrtTwo d) :=
    isTotallyReal_of_adjoin_subset_real (by
      rintro z (rfl | rfl); exacts [Complex.conj_ofReal _,
        (csqrtInt_of_nonneg (by omega : 0 ≤ d)).symm ▸ Complex.conj_ofReal _])
  have haL : ∀ a : quadraticSubfield 2, ((algebraMap (quadraticSubfield 2) (triquadraticField d) a :
      triquadraticField d) : ℂ) = (a : ℂ) := fun _ ↦ rfl
  let k₁ := liftBetween haL h2_le_K (cyclotomicEightField_le_triquadraticField d)
  let k₂ := liftBetween haL h2_le_Bm hBm_le_L
  let k₃ := liftBetween haL h2_le_Bp hBp_le_L
  let e1 := liftBetweenEquiv haL h2_le_K (cyclotomicEightField_le_triquadraticField d)
  let e2 := liftBetweenEquiv haL h2_le_Bm hBm_le_L
  let e3 := liftBetweenEquiv haL h2_le_Bp hBp_le_L
  have : IsCMField k₁ := isCMField_of_ringEquiv e1.symm
  have : IsCMField k₂ := isCMField_of_ringEquiv e2.symm
  have : IsTotallyReal k₃ := NumberField.IsTotallyReal.ofRingEquiv e3.symm
  have hfinBp : Module.finrank ℚ (biquadraticSqrtTwo d) = 4 :=
    finrank_adjoin_pair_eq_four (by rw [← Complex.ofReal_pow]; norm_num) (csqrtInt_sq d)
      Int.prime_two.squarefree (by decide) hsf (by omega) hsf_2d (by omega)
  have hk2_fin : ∀ {F : IntermediateField ℚ ℂ} [NumberField F]
      (h1 : quadraticSubfield 2 ≤ F) (h2 : F ≤ triquadraticField d),
      Module.finrank ℚ F = 4 → Module.finrank (quadraticSubfield 2) (liftBetween haL h1 h2) = 2 :=
    fun h1 h2 hF ↦ by have hm := finrank_liftBetween haL h1 h2; rw [hfinQ2, hF] at hm; omega
  have h12 : k₁ ≠ k₂ := fun h ↦ hInot <| by
    have hiK : (⟨Complex.I, subset_adjoin ℚ _ (by simp)⟩ : triquadraticField d) ∈ k₁ :=
      subset_adjoin ℚ _ (by simp)
    rwa [h] at hiK
  have hmain := cm_biquadratic_classNumber hexpL hdegL
    (hk2_fin h2_le_K _ finrank_cyclotomicEightField)
    (hk2_fin h2_le_Bm _ hfinBm) (hk2_fin h2_le_Bp _ hfinBp) h12
  rw [indexRealUnits_eq_of_ringEquiv e1, indexRealUnits_eq_of_ringEquiv e2,
    torsionOrder_eq_of_ringEquiv e1, torsionOrder_eq_of_ringEquiv e2,
    e1.classNumber_eq, e2.classNumber_eq, e3.classNumber_eq,
    indexRealUnits_cyclotomicEightField, classNumber_cyclotomicEightField, hclassQ2] at hmain
  have hw := torsionOrder_mul_biquadraticSqrtTwo_neg hd hodd hsf
  refine Nat.eq_of_mul_eq_mul_left (torsionOrder_pos (triquadraticField d)) ?_
  linear_combination hmain -
    IsCMField.indexRealUnits (biquadraticSqrtTwo (-d)) *
      NumberField.classNumber (triquadraticField d) * hw

private lemma indexRealUnits_pow_padicValNat {M : Type*} [Field M] [NumberField M] [IsCMField M] :
    IsCMField.indexRealUnits M ≠ 0 ∧
      2 ^ padicValNat 2 (IsCMField.indexRealUnits M) = IsCMField.indexRealUnits M := by
  rcases IsCMField.indexRealUnits_eq_one_or_two M with h | h <;> rw [h]
  · exact ⟨by decide, two_pow_padicValNat_two_pow 0⟩
  · exact ⟨by decide, two_pow_padicValNat_two_pow 1⟩

/-- **$2$-part specialization of Lemma 5.1 (cf. Equation (3), ) to
$L_d / \mathbb{Q}(\sqrt{2})$:** for odd squarefree $d > 1$,
$2 Q_{\mathbb{Q}(\sqrt{2}, \sqrt{-d})} h_2(L_d) =
Q_{L_d} h_2(\mathbb{Q}(\sqrt{2}, \sqrt{d})) h_2(\mathbb{Q}(\sqrt{2}, \sqrt{-d}))$. -/
theorem twoClassNumber_triquadraticField_via_cm_kuroda {d : ℤ} (hd : 1 < d) (hodd : Odd d)
    (hsf : Squarefree d) :
    2 * IsCMField.indexRealUnits (biquadraticSqrtTwo (-d)) *
        twoClassNumber (triquadraticField d) =
      IsCMField.indexRealUnits (triquadraticField d) *
        twoClassNumber (biquadraticSqrtTwo d) *
        twoClassNumber (biquadraticSqrtTwo (-d)) := by
  have : IsCMField (biquadraticSqrtTwo (-d)) := isCMField_biquadraticSqrtTwo_of_neg (by omega)
  obtain ⟨hQ1_ne, hQ1_eq⟩ := indexRealUnits_pow_padicValNat (M := biquadraticSqrtTwo (-d))
  obtain ⟨hQ2_ne, hQ2_eq⟩ := indexRealUnits_pow_padicValNat (M := triquadraticField d)
  have h1 := congrArg (fun x ↦ 2 ^ padicValNat 2 x)
    (classNumber_triquadraticField_via_cm_kuroda hd hodd hsf)
  rwa [two_pow_padicValNat_mul (mul_ne_zero two_ne_zero hQ1_ne) (classNumber_pos _).ne',
    two_pow_padicValNat_mul two_ne_zero hQ1_ne,
    show 2 ^ padicValNat 2 2 = 2 from two_pow_padicValNat_two_pow 1, hQ1_eq, ← twoClassNumber_def,
    two_pow_padicValNat_mul (mul_ne_zero hQ2_ne (classNumber_pos _).ne') (classNumber_pos _).ne',
    two_pow_padicValNat_mul hQ2_ne (classNumber_pos _).ne',
    hQ2_eq, ← twoClassNumber_def, ← twoClassNumber_def] at h1

end Papers.arxiv_1905_01225
