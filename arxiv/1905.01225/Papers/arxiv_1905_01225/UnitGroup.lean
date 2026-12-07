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

public import Papers.arxiv_1905_01225.Defs

import PaperLib.NumberTheory.Multiquadratic.KurodaFormula.Basic
import PaperLib.NumberTheory.Multiquadratic.KurodaFormula.RealExamples
import PaperLib.NumberTheory.Multiquadratic.UnitIndex.Defs
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.Algebra.Group.ElementaryTwoQuotient.Basic
import TauCeti.Algebra.Squarefree
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.NumberTheory.NumberField.IntegralSqrt
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.NumberTheory.NumberField.Units.Dirichlet
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt2.Units

/-!
# Section 2 Unit Group of $K = \mathbb{Q}(\zeta_8)$, Index $e_d$, and $2$-Class Group Structure

Formalizes Lemma 2.5 (`E_K = ⟨ζ_8, ε_2⟩`), $[E_K : E_K^2] = 4$, $2^{e_d} = [E_K : E_K \cap
N(L_d^\times)]$, the characterizations of $e_d \in \{0, 1, 2\}$, and structural characterizations of
trivial, cyclic nontrivial, $(2, 2)$, and $(2, 2, 2)$ $2$-class groups.

## Main declarations

- `Papers.arxiv_1905_01225.index_square_cyclotomicEightField_units`,
  `Papers.arxiv_1905_01225.two_pow_unitNormIndex_eq_index`,
  `Papers.arxiv_1905_01225.unitNormIndex_le_two`.
- `Papers.arxiv_1905_01225.units_cyclotomicEightField_eq_closure`,
  `Papers.arxiv_1905_01225.unitNormIndex_eq_zero_iff`,
  `Papers.arxiv_1905_01225.unitNormIndex_eq_one_iff`,
  `Papers.arxiv_1905_01225.unitNormIndex_eq_two_iff`.
- `Papers.arxiv_1905_01225.subsingleton_twoClassGroup_iff`,
  `Papers.arxiv_1905_01225.isCyclic_and_nontrivial_twoClassGroup_iff`,
  `Papers.arxiv_1905_01225.nonempty_twoClassGroup_mulEquiv_zmod2_prod_iff`,
  `Papers.arxiv_1905_01225.nonempty_twoClassGroup_mulEquiv_zmod2_prod3_iff`.

## Source correspondence

- `main.tex` (`arXiv:1905.01225v4`):
  - Lemma 2.5 (, lines 221–229): `units_cyclotomicEightField_eq_closure`.
  - Section 2 & Section 4 unit-norm index characterizations: `unitNormIndex_eq_zero_iff`,
    `unitNormIndex_eq_one_iff`, `unitNormIndex_eq_two_iff`.
  - Section 5 $\mathrm{Cl}_2(F)$ group-type equivalences: `subsingleton_twoClassGroup_iff`,
    `isCyclic_and_nontrivial_twoClassGroup_iff`,
    `nonempty_twoClassGroup_mulEquiv_zmod2_prod_iff`,
    `nonempty_twoClassGroup_mulEquiv_zmod2_prod3_iff`.
-/

public section

namespace Papers.arxiv_1905_01225

open IntermediateField Module NumberField NumberField.InfinitePlace NumberField.Units Polynomial
open scoped NumberField

/-! ### 1. Index of squares in $E_K$ and bounds on $e_d$ -/

/-- The subgroup of squares in $\mathcal{O}_K^\times$ has index $4$. -/
theorem index_square_cyclotomicEightField_units :
    (Subgroup.square (𝓞 cyclotomicEightField)ˣ).index = 4 := by
  have hrk : NumberField.Units.rank cyclotomicEightField = 1 := by
    have h2r2 := IsTotallyComplex.finrank cyclotomicEightField
    rw [finrank_cyclotomicEightField] at h2r2
    rw [NumberField.Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyComplex.nrRealPlaces_eq_zero]; omega
  let e := NumberField.unitsMulEquivTorsionProdMultiplicative cyclotomicEightField
  have hmap : Subgroup.map e.toMonoidHom (Subgroup.square (𝓞 cyclotomicEightField)ˣ) =
      (Subgroup.square (NumberField.Units.torsion cyclotomicEightField)).prod
        (Subgroup.square
          (Multiplicative (Fin (NumberField.Units.rank cyclotomicEightField) → ℤ))) := by
    ext ⟨a, b⟩
    simp only [Subgroup.mem_map, Subgroup.mem_square, MulEquiv.coe_toMonoidHom, Subgroup.mem_prod]
    constructor
    · rintro ⟨x, ⟨y, rfl⟩, hy⟩
      rw [map_mul] at hy
      exact ⟨⟨(e y).1, (congrArg Prod.fst hy).symm⟩, ⟨(e y).2, (congrArg Prod.snd hy).symm⟩⟩
    · rintro ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩
      refine ⟨e.symm (a₀ * a₀, b₀ * b₀), ⟨e.symm (a₀, b₀), by simp [← map_mul]⟩, ?_⟩
      simp [ha₀, hb₀]
  have hidx_map : (Subgroup.square (𝓞 cyclotomicEightField)ˣ).index =
      (Subgroup.map e.toMonoidHom (Subgroup.square (𝓞 cyclotomicEightField)ˣ)).index :=
    (Subgroup.index_map_equiv (Subgroup.square (𝓞 cyclotomicEightField)ˣ) e).symm
  rw [hidx_map, hmap, Subgroup.index_prod]
  have h1 : (Subgroup.square (NumberField.Units.torsion cyclotomicEightField)).index = 2 := by
    rw [← TauCeti.card_elementaryTwoQuotient_eq_index_square,
      TauCeti.card_elementaryTwoQuotient_eq_card_twoTorsion]
    classical
    have hneg1 : (-1 : (𝓞 cyclotomicEightField)ˣ) ∈
        NumberField.Units.torsion cyclotomicEightField :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, by simp⟩
    let e2 : {g : NumberField.Units.torsion cyclotomicEightField // g ^ 2 = 1} ≃ Bool :=
      { toFun := fun g ↦ decide (g.1 = 1)
        invFun := fun b ↦ if b then ⟨1, one_pow 2⟩ else ⟨⟨-1, hneg1⟩, by ext; simp⟩
        left_inv := fun ⟨g, hg⟩ ↦ by
          have hgO : ((g.1 : 𝓞 cyclotomicEightField)) ^ 2 = 1 := by
            have h := congrArg (fun x : NumberField.Units.torsion cyclotomicEightField ↦
              ((x.1 : 𝓞 cyclotomicEightField))) hg
            simpa [pow_two] using h
          rcases sq_eq_one_iff.mp hgO with h1' | h1'
          · simp [show g = 1 from Subtype.ext (Units.ext h1')]
          · simp [show g = ⟨-1, hneg1⟩ from Subtype.ext (Units.ext h1')]
        right_inv := fun b ↦ by
          cases b
          · have hne : (⟨-1, hneg1⟩ :
                NumberField.Units.torsion cyclotomicEightField) ≠ 1 := fun h ↦ by
              have h0 := congrArg (fun x : NumberField.Units.torsion cyclotomicEightField ↦
                ((x.1 : 𝓞 cyclotomicEightField))) h
              norm_num at h0
            simp [hne]
          · simp }
    exact (Nat.card_congr e2).trans (by simp)
  have h2 : (Subgroup.square
      (Multiplicative (Fin (NumberField.Units.rank cyclotomicEightField) → ℤ))).index = 2 := by
    let eAdd :
        Additive (Multiplicative (Fin (NumberField.Units.rank cyclotomicEightField) → ℤ)) ≃+
          (Fin (NumberField.Units.rank cyclotomicEightField) → ℤ) :=
      { toFun := fun x ↦ Multiplicative.toAdd (Additive.toMul x)
        invFun := fun x ↦ Additive.ofMul (Multiplicative.ofAdd x)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    have hmap2 : AddSubgroup.map
        (eAdd : Additive (Multiplicative
          (Fin (NumberField.Units.rank cyclotomicEightField) → ℤ)) →+ _)
        (Subgroup.square
          (Multiplicative (Fin (NumberField.Units.rank cyclotomicEightField) → ℤ))).toAddSubgroup =
        (nsmulAddMonoidHom
          (α := Fin (NumberField.Units.rank cyclotomicEightField) → ℤ) 2).range := by
      ext x
      rw [AddSubgroup.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        change Additive.toMul y ∈ Subgroup.square
          (Multiplicative (Fin (NumberField.Units.rank cyclotomicEightField) → ℤ)) at hy
        obtain ⟨z, hz⟩ := Subgroup.mem_square.mp hy
        refine ⟨Multiplicative.toAdd z, ?_⟩
        change 2 • Multiplicative.toAdd z = Multiplicative.toAdd (Additive.toMul y)
        rw [two_smul, ← toAdd_mul, ← hz]
      · rintro ⟨z, rfl⟩
        refine ⟨Additive.ofMul (Multiplicative.ofAdd (2 • z)), ?_, rfl⟩
        change Multiplicative.ofAdd (2 • z) ∈
          Subgroup.square (Multiplicative (Fin (NumberField.Units.rank cyclotomicEightField) → ℤ))
        rw [Subgroup.mem_square]
        exact ⟨Multiplicative.ofAdd z, Multiplicative.toAdd.injective (by simp [two_smul])⟩
    rw [← Subgroup.index_toAddSubgroup,
      ← AddSubgroup.index_map_equiv
        (Subgroup.square
          (Multiplicative (Fin (NumberField.Units.rank cyclotomicEightField) → ℤ))).toAddSubgroup
        eAdd,
      hmap2, AddSubgroup.index_range_nsmul, Module.finrank_pi, Fintype.card_fin, hrk, pow_one]
  rw [h1, h2]

/-- For odd squarefree $d$ with $\lvert d \rvert > 1$,
$2^{e_d} = [E_K : E_K \cap N_{L_d/K}(L_d^\times)]$. -/
theorem two_pow_unitNormIndex_eq_index {d : ℤ} (hodd : Odd d) (hsf : Squarefree d)
    (hgt : 1 < d.natAbs) : 2 ^ unitNormIndex d = (unitNormSubgroup d).index := by
  have hdvd : (unitNormSubgroup d).index ∣ 4 := by
    rw [← index_square_cyclotomicEightField_units]
    exact Subgroup.index_dvd_of_le (square_le_unitNormSubgroup
      (finrank_triquadraticField_over_cyclotomicEightField hodd hsf hgt))
  have hne0 : (unitNormSubgroup d).index ≠ 0 := fun h0 ↦ by
    rw [h0, zero_dvd_iff] at hdvd; norm_num at hdvd
  have hle4 : (unitNormSubgroup d).index ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
  rw [unitNormIndex_def]
  generalize hk : (unitNormSubgroup d).index = k at hdvd hne0 hle4 ⊢
  interval_cases k
  · contradiction
  · decide
  · decide
  · norm_num at hdvd
  · decide

/-- For odd squarefree $d$ with $\lvert d \rvert > 1$, $e_d \le 2$. -/
theorem unitNormIndex_le_two {d : ℤ} (hodd : Odd d) (hsf : Squarefree d)
    (hgt : 1 < d.natAbs) : unitNormIndex d ≤ 2 := by
  have hdvd : (unitNormSubgroup d).index ∣ 4 := by
    rw [← index_square_cyclotomicEightField_units]
    exact Subgroup.index_dvd_of_le (square_le_unitNormSubgroup
      (finrank_triquadraticField_over_cyclotomicEightField hodd hsf hgt))
  have hle : 2 ^ unitNormIndex d ≤ 2 ^ 2 := by
    calc
      2 ^ unitNormIndex d = (unitNormSubgroup d).index :=
        two_pow_unitNormIndex_eq_index hodd hsf hgt
      _ ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
      _ = 2 ^ 2 := by norm_num
  exact (Nat.pow_le_pow_iff_right one_lt_two).mp hle

/-! ### 2. Generators of $E_K = \langle \zeta_8, \varepsilon_2 \rangle$ and $e_d = 0, 1, 2$ -/

/-- **Lemma 2.5:** $E_K = \langle \zeta_8, \varepsilon_2 \rangle$. -/
theorem units_cyclotomicEightField_eq_closure :
    Subgroup.closure ({zeta8, eps2} : Set (𝓞 cyclotomicEightField)ˣ) = ⊤ := by
  have hQ := unitIndex_cyclotomicEightField
  rw [TauCeti.Multiquadratic.unitIndex_def, Subgroup.index_eq_one] at hQ
  let iK : cyclotomicEightField := ⟨Complex.I, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let r2K : cyclotomicEightField :=
    ⟨((Real.sqrt 2 : ℝ) : ℂ), IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  have hiK : iK ^ 2 = algebraMap ℚ cyclotomicEightField (-1) :=
    Subtype.ext (by simp [iK, Complex.I_sq])
  have hr2K : r2K ^ 2 = algebraMap ℚ cyclotomicEightField 2 :=
    Subtype.ext (by
      change (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = ((2 : ℚ) : ℂ)
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num)
  have htop_pair : IntermediateField.adjoin ℚ ({r2K, iK} : Set cyclotomicEightField) = ⊤ := by
    apply IntermediateField.map_injective cyclotomicEightField.val
    have hmap : (⊤ : IntermediateField ℚ cyclotomicEightField).map cyclotomicEightField.val =
        cyclotomicEightField := by
      ext z; simp [IntermediateField.mem_map]
    rw [IntermediateField.adjoin_map, Set.image_pair, hmap]
    congr 1; ext z; simp [iK, r2K, or_comm]
  have hnsq2 : ¬ IsSquare (2 : ℚ) :=
    Rat.isSquare_intCast_iff.not.mpr Int.prime_two.not_isSquare
  obtain ⟨_, _, hmem_iff, _⟩ :=
    TauCeti.Multiquadratic.mem_quadraticSubfields_iff_of_adjoin_pair_eq_top
      hr2K hiK hnsq2 (not_isSquare_of_neg (by norm_num))
      (not_isSquare_of_neg (by norm_num)) htop_pair
  have hsub_le : TauCeti.Multiquadratic.subfieldUnitSubgroup cyclotomicEightField ≤
      Subgroup.closure {eps2} ⊔ NumberField.Units.torsion cyclotomicEightField := by
    rw [TauCeti.Multiquadratic.subfieldUnitSubgroup_def]
    refine iSup₂_le fun F hF ↦ ?_
    rcases (hmem_iff F).mp hF with rfl | rfl | rfl
    · have hF_deg : Module.finrank ℚ ℚ⟮r2K⟯ = 2 :=
        TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hr2K hnsq2
      let r2F : ℚ⟮r2K⟯ := ⟨r2K, IntermediateField.mem_adjoin_simple_self ℚ r2K⟩
      have hr2F : r2F ^ 2 = algebraMap ℤ (ℚ⟮r2K⟯) 2 := Subtype.ext (by
        rw [IntermediateField.coe_pow, hr2K, IsScalarTower.algebraMap_apply ℤ ℚ (ℚ⟮r2K⟯)]
        rfl)
      let θ : 𝓞 ℚ⟮r2K⟯ := NumberField.integralSqrt hr2F
      have hmin : minpoly ℤ θ = X ^ 2 - 2 := by
        rw [NumberField.minpoly_integralSqrt hr2F (by simpa using hnsq2)]; simp
      have hgen : Algebra.adjoin ℚ {(θ : ℚ⟮r2K⟯)} = ⊤ :=
        TauCeti.Multiquadratic.adjoin_integralSqrt_eq_top hF_deg hr2F (by simpa using hnsq2)
      let u₁ : (𝓞 ℚ⟮r2K⟯)ˣ := Units.mkOfMulEqOne (1 + θ) (θ - 1)
        (TauCeti.NumberField.Sqrt2.one_add_mul_sub_one_eq_one hmin)
      have hu₁ : (u₁ : 𝓞 ℚ⟮r2K⟯) = 1 + θ := rfl
      have htop_u₁ := TauCeti.NumberField.Sqrt2.closure_sup_torsion_eq_top hmin hgen hu₁
      have hmap_u₁ : TauCeti.Multiquadratic.subfieldUnitHom ℚ⟮r2K⟯ u₁ = eps2 := by
        apply NumberField.Units.coe_injective; apply Subtype.ext
        change (((TauCeti.Multiquadratic.subfieldUnitHom ℚ⟮r2K⟯ u₁ :
          (𝓞 cyclotomicEightField)ˣ) : cyclotomicEightField) : ℂ) =
          ((eps2 : cyclotomicEightField) : ℂ)
        rw [TauCeti.Multiquadratic.coe_subfieldUnitHom, coe_eps2]
        change ((1 + (θ : ℚ⟮r2K⟯) : ℚ⟮r2K⟯) : ℂ) = 1 + ((Real.sqrt 2 : ℝ) : ℂ)
        simp [θ, r2F, r2K, NumberField.algebraMap_integralSqrt]
      rintro _ ⟨v, rfl⟩
      have hv : v ∈ Subgroup.closure {u₁} ⊔ NumberField.Units.torsion ℚ⟮r2K⟯ :=
        htop_u₁.symm ▸ Subgroup.mem_top v
      obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup.mp hv
      rw [map_mul]
      refine Subgroup.mul_mem _ (Subgroup.mem_sup_left ?_) (Subgroup.mem_sup_right ?_)
      · obtain ⟨k, rfl⟩ := Subgroup.mem_closure_singleton.mp ha
        rw [map_zpow, hmap_u₁]
        exact Subgroup.zpow_mem _ (Subgroup.subset_closure rfl) k
      · exact MonoidHom.isOfFinOrder (TauCeti.Multiquadratic.subfieldUnitHom ℚ⟮r2K⟯) hb
    · let _ : IsTotallyComplex ℚ⟮iK⟯ :=
        NumberField.isTotallyComplex_of_sq_ratCast_of_neg
          (x := (⟨iK, IntermediateField.mem_adjoin_simple_self ℚ iK⟩ : ℚ⟮iK⟯))
          (r := -1) (Subtype.ext (by simpa using hiK)) (by norm_num)
      have hF_deg : Module.finrank ℚ ℚ⟮iK⟯ = 2 :=
        TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hiK
          (not_isSquare_of_neg (by norm_num))
      rintro _ ⟨v, rfl⟩
      refine Subgroup.mem_sup_right (MonoidHom.isOfFinOrder _ ?_)
      change v ∈ NumberField.Units.torsion ℚ⟮iK⟯
      rw [TauCeti.NumberField.Units.torsion_eq_top_of_isTotallyComplex hF_deg]
      exact Subgroup.mem_top v
    · have hprod_sq : (r2K * iK) ^ 2 = algebraMap ℚ cyclotomicEightField (-2) := by
        rw [mul_pow, hr2K, hiK, ← map_mul]; norm_num
      let _ : IsTotallyComplex ℚ⟮r2K * iK⟯ :=
        NumberField.isTotallyComplex_of_sq_ratCast_of_neg
          (x := (⟨r2K * iK, IntermediateField.mem_adjoin_simple_self ℚ (r2K * iK)⟩ :
            ℚ⟮r2K * iK⟯))
          (r := -2) (Subtype.ext (by
            change (r2K * iK) ^ 2 = algebraMap ℚ cyclotomicEightField (-2)
            exact hprod_sq)) (by norm_num)
      have hF_deg : Module.finrank ℚ ℚ⟮r2K * iK⟯ = 2 :=
        TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hprod_sq
          (not_isSquare_of_neg (by norm_num))
      rintro _ ⟨v, rfl⟩
      refine Subgroup.mem_sup_right (MonoidHom.isOfFinOrder _ ?_)
      change v ∈ NumberField.Units.torsion ℚ⟮r2K * iK⟯
      rw [TauCeti.NumberField.Units.torsion_eq_top_of_isTotallyComplex hF_deg]
      exact Subgroup.mem_top v
  have htors_le : NumberField.Units.torsion cyclotomicEightField ≤ Subgroup.closure {zeta8} := by
    have hmem_z : zeta8 ∈ NumberField.Units.torsion cyclotomicEightField :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨8, by norm_num, isPrimitiveRoot_zeta8.pow_eq_one⟩
    have hz_le : Subgroup.zpowers zeta8 ≤ NumberField.Units.torsion cyclotomicEightField :=
      Subgroup.zpowers_le.mpr hmem_z
    have hcard_eq : Nat.card (Subgroup.zpowers zeta8) =
        Nat.card (NumberField.Units.torsion cyclotomicEightField) := by
      rw [Nat.card_zpowers, ← isPrimitiveRoot_zeta8.eq_orderOf]
      exact torsionOrder_cyclotomicEightField.symm
    have htop_sub : (Subgroup.zpowers zeta8).subgroupOf
        (NumberField.Units.torsion cyclotomicEightField) = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hz_le).toEquiv]
        exact hcard_eq)
    intro x hx
    have hmem : (⟨x, hx⟩ : NumberField.Units.torsion cyclotomicEightField) ∈
        (Subgroup.zpowers zeta8).subgroupOf (NumberField.Units.torsion cyclotomicEightField) :=
      htop_sub.symm ▸ Subgroup.mem_top _
    exact Subgroup.zpowers_le.mpr (Subgroup.subset_closure rfl) (Subgroup.mem_subgroupOf.mp hmem)
  rw [eq_top_iff, ← hQ]
  refine sup_le (hsub_le.trans (sup_le ?_ (htors_le.trans ?_))) (htors_le.trans ?_)
  · exact Subgroup.closure_mono (by simp)
  · exact Subgroup.closure_mono (by simp)
  · exact Subgroup.closure_mono (by simp)

private lemma not_isSquare_zeta8_eps2_prod :
    ¬ IsSquare zeta8 ∧ ¬ IsSquare eps2 ∧ ¬ IsSquare (zeta8 * eps2) := by
  let q := TauCeti.elementaryTwoQuotientMk (G := (𝓞 cyclotomicEightField)ˣ)
  let f : Fin 4 → TauCeti.ElementaryTwoQuotient (𝓞 cyclotomicEightField)ˣ :=
    ![q 1, q zeta8, q eps2, q (zeta8 * eps2)]
  have htwo : ∀ v : TauCeti.ElementaryTwoQuotient (𝓞 cyclotomicEightField)ˣ, v + v = 0 := by
    intro v; obtain ⟨w, rfl⟩ := TauCeti.elementaryTwoQuotientMk_surjective v
    rw [← TauCeti.elementaryTwoQuotientMk_mul, ← pow_two,
      TauCeti.elementaryTwoQuotientMk_eq_zero_iff]
    exact ⟨w, pow_two w⟩
  have hneg : ∀ v : TauCeti.ElementaryTwoQuotient (𝓞 cyclotomicEightField)ˣ, -v = v :=
    fun v ↦ neg_eq_of_add_eq_zero_right (htwo v)
  let H4 : Subgroup (𝓞 cyclotomicEightField)ˣ :=
    { carrier := {y | q y = q 1 ∨ q y = q zeta8 ∨ q y = q eps2 ∨ q y = q (zeta8 * eps2)}
      one_mem' := Or.inl rfl
      mul_mem' := fun {a b} ha hb ↦ by
        change q (a * b) = q 1 ∨ q (a * b) = q zeta8 ∨ q (a * b) = q eps2 ∨
          q (a * b) = q (zeta8 * eps2)
        have hqmul : ∀ x y, q (x * y) = q x + q y := TauCeti.elementaryTwoQuotientMk_mul
        have hqone : q 1 = 0 := TauCeti.elementaryTwoQuotientMk_one
        rw [hqmul]
        rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
          rw [ha, hb]
        · left; rw [hqone, add_zero]
        · right; left; rw [hqone, zero_add]
        · right; right; left; rw [hqone, zero_add]
        · right; right; right; rw [hqone, zero_add]
        · right; left; rw [hqone, add_zero]
        · left; rw [hqone]; exact htwo _
        · right; right; right; rw [hqmul]
        · right; right; left; rw [hqmul, ← add_assoc, htwo, zero_add]
        · right; right; left; rw [hqone, add_zero]
        · right; right; right; rw [hqmul, add_comm]
        · left; rw [hqone]; exact htwo _
        · right; left; rw [hqmul, add_left_comm, htwo, add_zero]
        · right; right; right; rw [hqone, add_zero]
        · right; right; left; rw [hqmul, add_right_comm, htwo, zero_add]
        · right; left; rw [hqmul, add_assoc, htwo, add_zero]
        · left; rw [hqone, hqmul, add_add_add_comm, htwo, htwo, zero_add]
      inv_mem' := fun {a} ha ↦ by
        change q a⁻¹ = q 1 ∨ q a⁻¹ = q zeta8 ∨ q a⁻¹ = q eps2 ∨ q a⁻¹ = q (zeta8 * eps2)
        rw [show q a⁻¹ = -q a from TauCeti.elementaryTwoQuotientMk_inv a, hneg]; exact ha }
  have hH4_top : H4 = ⊤ := by
    rw [eq_top_iff, ← units_cyclotomicEightField_eq_closure, Subgroup.closure_le]
    rintro z (rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨u, rfl⟩ := TauCeti.elementaryTwoQuotientMk_surjective x
    have hin : u ∈ H4 := hH4_top.symm ▸ Subgroup.mem_top u
    rcases hin with h | h | h | h
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
    · exact ⟨2, h.symm⟩
    · exact ⟨3, h.symm⟩
  have hcard : Nat.card (TauCeti.ElementaryTwoQuotient (𝓞 cyclotomicEightField)ˣ) = 4 := by
    rw [TauCeti.card_elementaryTwoQuotient_eq_index_square]
    exact index_square_cyclotomicEightField_units
  have _ : Finite (TauCeti.ElementaryTwoQuotient (𝓞 cyclotomicEightField)ˣ) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  let _ : Fintype (TauCeti.ElementaryTwoQuotient (𝓞 cyclotomicEightField)ˣ) :=
    Fintype.ofFinite (TauCeti.ElementaryTwoQuotient (𝓞 cyclotomicEightField)ˣ)
  have hcard_eq : Fintype.card (Fin 4) =
      Fintype.card (TauCeti.ElementaryTwoQuotient (𝓞 cyclotomicEightField)ˣ) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard]
  have hinj := (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard_eq⟩ |>.injective
  have h1 : f 1 ≠ f 0 := fun h ↦ absurd (hinj h) (by decide)
  have h2 : f 2 ≠ f 0 := fun h ↦ absurd (hinj h) (by decide)
  have h3 : f 3 ≠ f 0 := fun h ↦ absurd (hinj h) (by decide)
  simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    q, TauCeti.elementaryTwoQuotientMk_one, ne_eq, TauCeti.elementaryTwoQuotientMk_eq_zero_iff]
    at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- $\zeta_8$ is not a square in $\mathcal{O}_K^\times$. -/
theorem zeta8_notMem_square : zeta8 ∉ Subgroup.square (𝓞 cyclotomicEightField)ˣ := by
  rw [Subgroup.mem_square]; exact not_isSquare_zeta8_eps2_prod.1

/-- $\varepsilon_2$ is not a square in $\mathcal{O}_K^\times$. -/
theorem eps2_notMem_square : eps2 ∉ Subgroup.square (𝓞 cyclotomicEightField)ˣ := by
  rw [Subgroup.mem_square]; exact not_isSquare_zeta8_eps2_prod.2.1

/-- $\zeta_8 \varepsilon_2$ is not a square in $\mathcal{O}_K^\times$. -/
theorem zeta8_mul_eps2_notMem_square :
    zeta8 * eps2 ∉ Subgroup.square (𝓞 cyclotomicEightField)ˣ := by
  rw [Subgroup.mem_square]; exact not_isSquare_zeta8_eps2_prod.2.2

/-- $e_d \in \{0, 1, 2\}$ for odd squarefree $d$ with $\lvert d \rvert > 1$. -/
theorem unitNormIndex_mem_finset {d : ℤ} (hodd : Odd d) (hsf : Squarefree d)
    (hgt : 1 < d.natAbs) : unitNormIndex d ∈ ({0, 1, 2} : Finset ℕ) := by
  have hle := unitNormIndex_le_two hodd hsf hgt
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- $e_d = 0$ if and only if both $\zeta_8$ and $\varepsilon_2$ lie in $E_K \cap
N_{L_d/K}(L_d^\times)$. -/
theorem unitNormIndex_eq_zero_iff {d : ℤ} (hodd : Odd d) (hsf : Squarefree d)
    (hgt : 1 < d.natAbs) :
    unitNormIndex d = 0 ↔ zeta8 ∈ unitNormSubgroup d ∧ eps2 ∈ unitNormSubgroup d := by
  have hpow := two_pow_unitNormIndex_eq_index hodd hsf hgt
  have h0_iff : unitNormIndex d = 0 ↔ (unitNormSubgroup d).index = 1 := by
    constructor
    · intro h; rw [h, pow_zero] at hpow; exact hpow.symm
    · intro h; rw [h] at hpow
      have hle := unitNormIndex_le_two hodd hsf hgt
      generalize unitNormIndex d = k at hle hpow
      interval_cases k <;> simp_all
  rw [h0_iff, Subgroup.index_eq_one, eq_top_iff, ← units_cyclotomicEightField_eq_closure,
    Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  rfl

/-- $e_d = 2$ if and only if none of $\zeta_8$, $\varepsilon_2$, $\zeta_8 \varepsilon_2$ lies
in $E_K \cap N_{L_d/K}(L_d^\times)$. -/
theorem unitNormIndex_eq_two_iff {d : ℤ} (hodd : Odd d) (hsf : Squarefree d)
    (hgt : 1 < d.natAbs) :
    unitNormIndex d = 2 ↔
      zeta8 ∉ unitNormSubgroup d ∧ eps2 ∉ unitNormSubgroup d ∧
        zeta8 * eps2 ∉ unitNormSubgroup d := by
  have hpow := two_pow_unitNormIndex_eq_index hodd hsf hgt
  have hle := unitNormIndex_le_two hodd hsf hgt
  constructor
  · intro h2
    have hidx4 : (unitNormSubgroup d).index = 4 := by
      rw [h2] at hpow; norm_num at hpow; exact hpow.symm
    have hsq_le := square_le_unitNormSubgroup
      (finrank_triquadraticField_over_cyclotomicEightField hodd hsf hgt)
    have hrel := Subgroup.relIndex_mul_index hsq_le
    rw [index_square_cyclotomicEightField_units, hidx4] at hrel
    have hrel1 : (Subgroup.square (𝓞 cyclotomicEightField)ˣ).relIndex (unitNormSubgroup d) = 1 :=
      by nlinarith
    have heq : unitNormSubgroup d = Subgroup.square (𝓞 cyclotomicEightField)ˣ :=
      le_antisymm (Subgroup.relIndex_eq_one.mp hrel1) hsq_le
    rw [heq]
    exact ⟨zeta8_notMem_square, eps2_notMem_square, zeta8_mul_eps2_notMem_square⟩
  · rintro ⟨hz, he, hze⟩
    have h0 : unitNormIndex d ≠ 0 := fun h ↦ hz ((unitNormIndex_eq_zero_iff hodd hsf hgt).mp h).1
    have h1 : unitNormIndex d ≠ 1 := fun h1 ↦ by
      have hidx2 : (unitNormSubgroup d).index = 2 := by
        rw [h1, pow_one] at hpow; exact hpow.symm
      have hmul := (Subgroup.mul_mem_iff_of_index_two hidx2 (a := zeta8) (b := eps2)).mpr
        (by simp [hz, he])
      exact hze hmul
    omega

/-- $e_d = 1$ if and only if exactly one of $\zeta_8$, $\varepsilon_2$, $\zeta_8 \varepsilon_2$
lies in $E_K \cap N_{L_d/K}(L_d^\times)$. -/
theorem unitNormIndex_eq_one_iff {d : ℤ} (hodd : Odd d) (hsf : Squarefree d)
    (hgt : 1 < d.natAbs) :
    unitNormIndex d = 1 ↔
      (zeta8 ∈ unitNormSubgroup d ∧ eps2 ∉ unitNormSubgroup d) ∨
      (zeta8 ∉ unitNormSubgroup d ∧ eps2 ∈ unitNormSubgroup d) ∨
      (zeta8 ∉ unitNormSubgroup d ∧ eps2 ∉ unitNormSubgroup d ∧
        zeta8 * eps2 ∈ unitNormSubgroup d) := by
  have hle := unitNormIndex_le_two hodd hsf hgt
  have h0 := unitNormIndex_eq_zero_iff hodd hsf hgt
  have h2 := unitNormIndex_eq_two_iff hodd hsf hgt
  constructor
  · intro h1
    have hne0 : ¬ unitNormIndex d = 0 := by omega
    have hne2 : ¬ unitNormIndex d = 2 := by omega
    rw [h0] at hne0; rw [h2] at hne2
    tauto
  · intro hcase
    have hne0 : ¬ unitNormIndex d = 0 := by
      rw [h0]; rcases hcase with h | h | h <;> tauto
    have hne2 : ¬ unitNormIndex d = 2 := by
      rw [h2]; rcases hcase with h | h | h <;> tauto
    omega

/-! ### 3. Structural characterizations of $\mathrm{Cl}_2(F)$ by $2$-rank and $2$-class number -/

private lemma subsingleton_of_isPGroup_two_of_twoRank_eq_zero {G : Type*} [CommGroup G] [Finite G]
    (hP : IsPGroup 2 G) (h0 : TauCeti.twoRank G = 0) : Subsingleton G := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype G := Fintype.ofFinite G
  by_contra hns
  rw [not_subsingleton_iff_nontrivial] at hns
  obtain ⟨n, hn, hcard⟩ := hP.nontrivial_iff_card.mp hns
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card (G := G) 2
    (by rw [← Nat.card_eq_fintype_card, hcard]; exact dvd_pow_self 2 hn.ne')
  have hcard_etq : 2 ≤ Nat.card (TauCeti.ElementaryTwoQuotient G) := by
    rw [TauCeti.card_elementaryTwoQuotient_eq_card_twoTorsion]
    have hg1 : g ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hg; omega
    have hg2 : g ^ 2 = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
    have hinj : Function.Injective (fun b : Bool ↦
        if b then (⟨1, one_pow 2⟩ : {x : G // x ^ 2 = 1}) else ⟨g, hg2⟩) := by
      intro a b hab; cases a <;> cases b <;> simp_all
    simpa using Nat.card_le_card_of_injective _ hinj
  rw [TauCeti.card_elementaryTwoQuotient_eq_two_pow_twoRank, h0] at hcard_etq
  norm_num at hcard_etq

/-- $\mathrm{Cl}_2(F)$ is trivial if and only if $\mathrm{rank}_2 \mathrm{Cl}(F) = 0$. -/
theorem subsingleton_twoClassGroup_iff (F : Type*) [Field F] [NumberField F] :
    Subsingleton (twoClassGroup F) ↔ ClassGroup.twoRank (𝓞 F) = 0 := by
  rw [← twoRank_twoClassGroup]
  refine ⟨fun _ ↦ TauCeti.twoRank_of_odd_card _ (by rw [Nat.card_unique]; exact odd_one),
    subsingleton_of_isPGroup_two_of_twoRank_eq_zero (isPGroup_twoClassGroup F)⟩

/-- $\mathrm{Cl}_2(F)$ is cyclic nontrivial if and only if
$\mathrm{rank}_2 \mathrm{Cl}(F) = 1$. -/
theorem isCyclic_and_nontrivial_twoClassGroup_iff (F : Type*) [Field F] [NumberField F] :
    (IsCyclic (twoClassGroup F) ∧ Nontrivial (twoClassGroup F)) ↔
      ClassGroup.twoRank (𝓞 F) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← twoRank_twoClassGroup]
  constructor
  · rintro ⟨hcyc, hnt⟩
    obtain ⟨g, hg⟩ : ∃ g : twoClassGroup F, orderOf g = Nat.card (twoClassGroup F) :=
      IsCyclic.exists_ofOrder_eq_natCard
    obtain ⟨n, hn, hcard⟩ := (isPGroup_twoClassGroup F).nontrivial_iff_card.mp hnt
    have h2tor : Nat.card {x : twoClassGroup F // x ^ 2 = 1} = 2 := by
      classical
      have htop : Subgroup.zpowers g = ⊤ := Subgroup.eq_top_of_card_eq _ (by
        rw [Nat.card_zpowers, hg])
      let x₀ : twoClassGroup F := g ^ (2 ^ (n - 1))
      have hx₀_sq : x₀ ^ 2 = 1 := by
        rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hn, ← hcard, ← hg, pow_orderOf_eq_one]
      have hx₀_ne : x₀ ≠ 1 := fun h1 ↦ by
        have hdvd := orderOf_dvd_iff_pow_eq_one.mpr h1
        rw [hg, hcard, Nat.pow_dvd_pow_iff_le_right one_lt_two] at hdvd; omega
      let eBool : Bool ≃ {x : twoClassGroup F // x ^ 2 = 1} :=
        { toFun := fun b ↦ if b then ⟨1, one_pow 2⟩ else ⟨x₀, hx₀_sq⟩
          invFun := fun y ↦ decide (y.1 = 1)
          left_inv := fun b ↦ by cases b <;> simp [hx₀_ne]
          right_inv := fun ⟨y, hy⟩ ↦ by
            obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (htop.symm ▸ Subgroup.mem_top y)
            have hk : (g ^ k) ^ (2 : ℤ) = 1 := by simpa using hy
            rw [← zpow_mul] at hk
            have hdvd : (2 ^ n : ℤ) ∣ k * 2 := by
              have hd := orderOf_dvd_iff_zpow_eq_one.mpr hk
              rwa [hg, hcard, Nat.cast_pow, Nat.cast_ofNat] at hd
            have hdvd' : (2 ^ (n - 1) : ℤ) ∣ k := by
              have hpow : (2 ^ n : ℤ) = 2 ^ (n - 1) * 2 := by
                conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
              rw [hpow] at hdvd
              exact Int.dvd_of_mul_dvd_mul_right (by norm_num) hdvd
            obtain ⟨m, rfl⟩ := hdvd'
            have hgz : g ^ ((2 ^ (n - 1) : ℤ) * m) = x₀ ^ m := by
              rw [zpow_mul, show g ^ (2 ^ (n - 1) : ℤ) = x₀ by norm_cast]
            apply Subtype.ext
            dsimp only
            rcases Int.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
            · have h1 : g ^ ((2 ^ (n - 1) : ℤ) * (r + r)) = 1 := by
                rw [hgz, ← two_mul, zpow_mul,
                  show x₀ ^ (2 : ℤ) = 1 by exact_mod_cast hx₀_sq, one_zpow]
              simp [h1]
            · have h1 : g ^ ((2 ^ (n - 1) : ℤ) * (2 * r + 1)) = x₀ := by
                rw [hgz, zpow_add, zpow_one, zpow_mul,
                  show x₀ ^ (2 : ℤ) = 1 by exact_mod_cast hx₀_sq, one_zpow, one_mul]
              simp [h1, hx₀_ne] }
      exact (Nat.card_congr eBool.symm).trans (by simp)
    have hcard_etq : Nat.card (TauCeti.ElementaryTwoQuotient (twoClassGroup F)) = 2 ^ 1 := by
      rw [TauCeti.card_elementaryTwoQuotient_eq_card_twoTorsion, h2tor, pow_one]
    exact TauCeti.twoRank_eq_of_card_elementaryTwoQuotient_eq_two_pow _ hcard_etq
  · intro hrk1
    have hnt : Nontrivial (twoClassGroup F) := by
      by_contra hns
      rw [not_nontrivial_iff_subsingleton, subsingleton_twoClassGroup_iff,
        ← twoRank_twoClassGroup] at hns
      omega
    refine ⟨?_, hnt⟩
    let _ : Fintype (twoClassGroup F) := Fintype.ofFinite (twoClassGroup F)
    obtain ⟨g, -, hg_max⟩ := Finset.exists_max_image (Finset.univ : Finset (twoClassGroup F))
      orderOf ⟨1, Finset.mem_univ 1⟩
    obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp (isPGroup_twoClassGroup F)) g
    have hk_pos : 0 < k := by
      by_contra hk0
      have hk_eq : k = 0 := by omega
      rw [hk_eq, pow_zero] at hk
      obtain ⟨a, b, hab⟩ := hnt
      have ha : a = 1 := orderOf_eq_one_iff.mp (Nat.le_antisymm
        (hk ▸ hg_max a (Finset.mem_univ a)) (orderOf_pos a))
      have hb : b = 1 := orderOf_eq_one_iff.mp (Nat.le_antisymm
        (hk ▸ hg_max b (Finset.mem_univ b)) (orderOf_pos b))
      exact hab (ha.trans hb.symm)
    have hexp : ∀ x : twoClassGroup F, x ^ (2 ^ k) = 1 := fun x ↦ by
      obtain ⟨m, hm⟩ := (IsPGroup.iff_orderOf.mp (isPGroup_twoClassGroup F)) x
      have hmk : m ≤ k := (Nat.pow_le_pow_iff_right one_lt_two).mp
        (hm ▸ hk ▸ hg_max x (Finset.mem_univ x))
      rw [show k = m + (k - m) by omega, pow_add, pow_mul, ← hm, pow_orderOf_eq_one, one_pow]
    have hg_not_sq : g ∉ Subgroup.square (twoClassGroup F) := by
      rintro ⟨z, hz⟩
      have hpow1 : g ^ (2 ^ (k - 1)) = 1 := by
        rw [hz, ← pow_two, ← pow_mul, ← pow_succ', Nat.sub_add_cancel hk_pos, hexp z]
      have hdvd := orderOf_dvd_iff_pow_eq_one.mpr hpow1
      rw [hk, Nat.pow_dvd_pow_iff_le_right one_lt_two] at hdvd; omega
    let π := QuotientGroup.mk' (Subgroup.zpowers g)
    have hsurj : Function.Surjective π := QuotientGroup.mk'_surjective _
    have hle := TauCeti.twoRank_le_twoRank_of_surjective π hsurj
    have hne_rk : TauCeti.twoRank (twoClassGroup F ⧸ Subgroup.zpowers g) ≠
        TauCeti.twoRank (twoClassGroup F) := by
      rw [ne_eq, MonoidHom.twoRank_eq_twoRank_iff_ker_le_square π hsurj, QuotientGroup.ker_mk']
      exact fun h ↦ hg_not_sq (h (Subgroup.mem_zpowers g))
    have hrk0 : TauCeti.twoRank (twoClassGroup F ⧸ Subgroup.zpowers g) = 0 := by omega
    have : Subsingleton (twoClassGroup F ⧸ Subgroup.zpowers g) :=
      subsingleton_of_isPGroup_two_of_twoRank_eq_zero
        ((isPGroup_twoClassGroup F).to_quotient _) hrk0
    refine isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, eq_top_iff.mpr fun x _ ↦ ?_⟩
    exact (QuotientGroup.eq_one_iff x).mp (Subsingleton.elim (π x) 1)

private lemma nonempty_elementaryTwoMulEquiv_iff {G : Type*} [CommGroup G] [Finite G] {r : ℕ} :
    Nonempty (G ≃* Multiplicative (Fin r → ZMod 2)) ↔
      TauCeti.twoRank G = r ∧ Nat.card G = 2 ^ r := by
  constructor
  · rintro ⟨e⟩
    have hcard : Nat.card G = 2 ^ r := by
      rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]; simp
    have hsq : ∀ g : G, g ^ 2 = 1 := fun g ↦ e.injective <| by
      rw [map_pow, map_one]
      apply Multiplicative.toAdd.injective
      ext i
      change (2 : ℕ) • Multiplicative.toAdd (e g) i = 0
      rw [← Nat.cast_smul_eq_nsmul (ZMod 2), ZMod.natCast_self, zero_smul]
    have hetq : Nat.card (TauCeti.ElementaryTwoQuotient G) = 2 ^ r := by
      rw [TauCeti.card_elementaryTwoQuotient_eq_card_twoTorsion, ← hcard]
      exact Nat.card_congr
        { toFun := Subtype.val
          invFun := fun g ↦ ⟨g, hsq g⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    exact ⟨TauCeti.twoRank_eq_of_card_elementaryTwoQuotient_eq_two_pow _ hetq, hcard⟩
  · rintro ⟨hrk, hcard⟩
    have hetq_card : Nat.card (TauCeti.ElementaryTwoQuotient G) = Nat.card G := by
      rw [TauCeti.card_elementaryTwoQuotient_eq_two_pow_twoRank, hrk, hcard]
    let _ : Fintype (Additive G) := Fintype.ofFinite (Additive G)
    let _ : Fintype (TauCeti.ElementaryTwoQuotient G) := Fintype.ofFinite _
    let mkAdd : Additive G →+ TauCeti.ElementaryTwoQuotient G :=
      { toFun := fun x ↦ TauCeti.elementaryTwoQuotientMk (Additive.toMul x)
        map_zero' := TauCeti.elementaryTwoQuotientMk_one
        map_add' := fun a b ↦ TauCeti.elementaryTwoQuotientMk_mul _ _ }
    have hsurj_add : Function.Surjective mkAdd := fun x ↦ by
      obtain ⟨g, rfl⟩ := TauCeti.elementaryTwoQuotientMk_surjective x
      exact ⟨Additive.ofMul g, rfl⟩
    have hbij : Function.Bijective mkAdd :=
      (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj_add, by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hetq_card]
        exact Nat.card_congr Additive.ofMul⟩
    let b := Module.Basis.ofVectorSpace (ZMod 2) (TauCeti.ElementaryTwoQuotient G)
    have hfin : Module.finrank (ZMod 2) (TauCeti.ElementaryTwoQuotient G) = r := by
      rwa [← TauCeti.twoRank_def]
    let _ : Fintype (Module.Basis.ofVectorSpaceIndex (ZMod 2) (TauCeti.ElementaryTwoQuotient G)) :=
      Fintype.ofFinite _
    let eIdx : (Module.Basis.ofVectorSpaceIndex (ZMod 2) (TauCeti.ElementaryTwoQuotient G)) ≃
        Fin r :=
      Fintype.equivOfCardEq (by
        rw [← Module.finrank_eq_card_basis b, hfin, Fintype.card_fin])
    let eAdd : Additive G ≃+ (Fin r → ZMod 2) :=
      (AddEquiv.ofBijective mkAdd hbij).trans <|
        b.equivFun.toAddEquiv.trans (AddEquiv.arrowCongr eIdx (AddEquiv.refl (ZMod 2)))
    exact ⟨{
      toFun := fun g ↦ Multiplicative.ofAdd (eAdd (Additive.ofMul g))
      invFun := fun v ↦ Additive.toMul (eAdd.symm (Multiplicative.toAdd v))
      left_inv := fun g ↦ by simp
      right_inv := fun v ↦ by simp
      map_mul' := fun a b ↦ by simp [ofMul_mul, map_add, ofAdd_add] }⟩

/-- $\mathrm{Cl}_2(F)$ is of type $(2, 2)$ (i.e. isomorphic to $(\mathbb{Z}/2\mathbb{Z})^2$) if and
only if $\mathrm{rank}_2 \mathrm{Cl}(F) = 2$ and $h_2(F) = 4$. -/
theorem nonempty_twoClassGroup_mulEquiv_zmod2_prod_iff (F : Type*) [Field F] [NumberField F] :
    Nonempty (twoClassGroup F ≃* Multiplicative (ZMod 2 × ZMod 2)) ↔
      ClassGroup.twoRank (𝓞 F) = 2 ∧ twoClassNumber F = 4 := by
  have eProd : Multiplicative (Fin 2 → ZMod 2) ≃* Multiplicative (ZMod 2 × ZMod 2) :=
    { toFun := fun f ↦ Multiplicative.ofAdd (Multiplicative.toAdd f 0, Multiplicative.toAdd f 1)
      invFun := fun p ↦ Multiplicative.ofAdd ![p.toAdd.1, p.toAdd.2]
      left_inv := fun f ↦ Multiplicative.toAdd.injective (by ext i; fin_cases i <;> rfl)
      right_inv := fun p ↦ Multiplicative.toAdd.injective (by cases p using Multiplicative.rec; rfl)
      map_mul' := fun _ _ ↦ rfl }
  have hiff : Nonempty (twoClassGroup F ≃* Multiplicative (ZMod 2 × ZMod 2)) ↔
      Nonempty (twoClassGroup F ≃* Multiplicative (Fin 2 → ZMod 2)) :=
    ⟨fun ⟨e⟩ ↦ ⟨e.trans eProd.symm⟩, fun ⟨e⟩ ↦ ⟨e.trans eProd⟩⟩
  rw [hiff, nonempty_elementaryTwoMulEquiv_iff, twoRank_twoClassGroup, card_twoClassGroup]
  norm_num

/-- $\mathrm{Cl}_2(F)$ is of type $(2, 2, 2)$ (i.e. isomorphic to $(\mathbb{Z}/2\mathbb{Z})^3$) if
and only if $\mathrm{rank}_2 \mathrm{Cl}(F) = 3$ and $h_2(F) = 8$. -/
theorem nonempty_twoClassGroup_mulEquiv_zmod2_prod3_iff (F : Type*) [Field F] [NumberField F] :
    Nonempty (twoClassGroup F ≃* Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) ↔
      ClassGroup.twoRank (𝓞 F) = 3 ∧ twoClassNumber F = 8 := by
  have eProd : Multiplicative (Fin 3 → ZMod 2) ≃* Multiplicative (ZMod 2 × ZMod 2 × ZMod 2) :=
    { toFun := fun f ↦ Multiplicative.ofAdd
        (Multiplicative.toAdd f 0, Multiplicative.toAdd f 1, Multiplicative.toAdd f 2)
      invFun := fun p ↦ Multiplicative.ofAdd ![p.toAdd.1, p.toAdd.2.1, p.toAdd.2.2]
      left_inv := fun f ↦ Multiplicative.toAdd.injective (by ext i; fin_cases i <;> rfl)
      right_inv := fun p ↦ Multiplicative.toAdd.injective (by cases p using Multiplicative.rec; rfl)
      map_mul' := fun _ _ ↦ rfl }
  have hiff : Nonempty (twoClassGroup F ≃* Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) ↔
      Nonempty (twoClassGroup F ≃* Multiplicative (Fin 3 → ZMod 2)) :=
    ⟨fun ⟨e⟩ ↦ ⟨e.trans eProd.symm⟩, fun ⟨e⟩ ↦ ⟨e.trans eProd⟩⟩
  rw [hiff, nonempty_elementaryTwoMulEquiv_iff, twoRank_twoClassGroup, card_twoClassGroup]
  norm_num

end Papers.arxiv_1905_01225
