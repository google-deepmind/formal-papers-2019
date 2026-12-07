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
public import Papers.arxiv_1905_01225.BiquadraticUnits
public import Papers.arxiv_1905_01225.Defs
public import Papers.arxiv_1905_01225.QuadraticFundUnit
public import Papers.arxiv_1905_01225.RelativeKurodaQi

import PaperLib.NumberTheory.Multiquadratic.KurodaFormula.RealExamples
import Papers.arxiv_1905_01225.ClassNumberFormulas
import TauCeti.Algebra.Squarefree
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.NumberTheory.NumberField.Units.Dirichlet
import TauCeti.NumberTheory.NumberField.Units.Torsion
import TauCeti.RingTheory.RootsOfUnity.FourthAndSixth

/-!
# Triquadratic Unit Indices and Fundamental Systems of Units (Lemmas 5.11–5.12)

Formalizes Lemmas 5.11 and 5.12 of Azizi–Chems-Eddin–Zekhnini (`arXiv:1905.01225v4`,
Section 5.3), under standard Lean axioms:
- Lemma 5.11: for primes $p \equiv 5 \pmod 8$ and
  $q \equiv 7 \pmod 8$,
  $\{\varepsilon_2, \varepsilon_{pq}, \sqrt{\varepsilon_{pq}\varepsilon_{2pq}}\}$
  is a fundamental system of units of $L_{pq}^+ = \mathbb{Q}(\sqrt{2}, \sqrt{pq})$ and
  $L_{pq} = \mathbb{Q}(\zeta_8, \sqrt{pq})$, $E_{L_{pq}} = \langle \zeta_8, \varepsilon_2,
  \varepsilon_{pq}, \sqrt{\varepsilon_{pq}\varepsilon_{2pq}} \rangle$, $Q_{L_{pq}} = 1$, and
  $q(L_{pq}) = 4$.
- Lemma 5.12: the same conclusions for primes
  $q_1 \equiv 3 \pmod 8$ and $q_2 \equiv 7 \pmod 8$.

## Main declarations

- `Papers.arxiv_1905_01225.indexRealUnits_triquadraticField_of_mod_eight_five_seven`,
  `Papers.arxiv_1905_01225.indexRealUnits_triquadraticField_of_mod_eight_three_seven`.
- `Papers.arxiv_1905_01225.fullUnitIndex_triquadraticField_of_mod_eight_five_seven`,
  `Papers.arxiv_1905_01225.fullUnitIndex_triquadraticField_of_mod_eight_three_seven`.
- `Papers.arxiv_1905_01225.units_triquadraticField_of_mod_eight_five_seven`,
  `Papers.arxiv_1905_01225.units_triquadraticField_of_mod_eight_three_seven`.

## Source correspondence

- `main.tex` (`arXiv:1905.01225v4`):
  - Section 5.3, Lemma 5.11 (, lines 793–815).
  - Section 5.3, Lemma 5.12 (, lines 816–825).
-/

public section

namespace Papers.arxiv_1905_01225

open IntermediateField Module NumberField NumberField.InfinitePlace NumberField.Units
open scoped NumberField

private lemma indexRealUnits_triquadraticField_unified {p₁ p₂ : ℕ} (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) (hp₁8 : p₁ % 8 = 5 ∨ p₁ % 8 = 3) (hp₂8 : p₂ % 8 = 7) :
    IsCMField.indexRealUnits (triquadraticField ((p₁ : ℤ) * p₂)) = 1 := by
  obtain ⟨_, hodd, hsf, _, _, _, _⟩ := quadraticSubfield_pair_props hp₁ hp₂ hp₁8 hp₂8
  let d : ℤ := (p₁ : ℤ) * p₂; let L := triquadraticField d; let Lp := biquadraticSqrtTwo d
  let K := cyclotomicEightField
  obtain ⟨εd, hεd_gen, hεd_gt⟩ := exists_fundUnit_gt_one (m := d) (by omega) hsf
  obtain ⟨_, s₁, hs₁_cases, hsq_s₁⟩ :=
    fundUnit_norm_and_square_class_of_mod_eight hp₁ hp₂ hp₁8 hp₂8 (m := d) (by omega) hsf
      (dvd_mul_right _ _) (dvd_mul_left _ _) ⟨2, by ring⟩ hεd_gen hεd_gt
  have hKL : K ≤ L := cyclotomicEightField_le_triquadraticField d
  let ζL : (𝓞 L)ˣ := inclusionUnitHom hKL zeta8
  let eps2L : (𝓞 L)ˣ := inclusionUnitHom hKL eps2
  have hζ_tor : ζL ∈ NumberField.Units.torsion L := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨8, by norm_num,
      (isPrimitiveRoot_zeta8.map_of_injective (inclusionUnitHom_injective hKL)).pow_eq_one⟩
  by_contra hne1
  obtain ⟨u₀, hu₀⟩ := (IsCMField.indexRealUnits_eq_two_iff L).mp
    ((IsCMField.indexRealUnits_eq_one_or_two L).resolve_left hne1)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
    (hu₀.symm ▸ Subgroup.mem_top (⟨ζL, hζ_tor⟩ : NumberField.Units.torsion L))
  let u : (𝓞 L)ˣ := u₀ ^ k
  have hζ_eq : u * (IsCMField.unitsComplexConj L u)⁻¹ = ζL := by
    have hmul_inv : IsCMField.unitsMulComplexConjInv L u = ⟨ζL, hζ_tor⟩ := by rw [map_zpow, hk]
    exact (IsCMField.unitsMulComplexConjInv_apply L u).symm.trans (congrArg Subtype.val hmul_inv)
  let z : L := (ζL : L)
  have hconj_z : IsCMField.complexConj L z = z⁻¹ := IsCMField.complexConj_torsion L ⟨ζL, hζ_tor⟩
  have hconj_uL : IsCMField.complexConj L (u : L) = (u : L) * z⁻¹ := by
    have h1 : (u : L) = z * IsCMField.complexConj L (u : L) := by
      simpa [NumberField.Units.coe_mul, z] using
        congrArg (fun x : (𝓞 L)ˣ ↦ (x : L)) (eq_mul_of_mul_inv_eq hζ_eq)
    exact (eq_mul_inv_iff_mul_eq₀ (NumberField.Units.coe_ne_zero ζL)).mpr (by rw [mul_comm, ← h1])
  have h1z_ne : 1 + z ≠ 0 := fun h0 ↦ by
    have hz4 : z ^ 4 = -1 := by
      simpa [z] using congrArg (fun x : (𝓞 L)ˣ ↦ (x : L)) (show ζL ^ 4 = -1 by
        dsimp only [ζL]; rw [← map_pow, zeta8_pow_four, inclusionUnitHom_neg_one])
    rw [eq_neg_of_add_eq_zero_right h0] at hz4; norm_num at hz4
  let c : L := (u : L) / (1 + z)
  have hc_conj : IsCMField.complexConj L c = c := by
    dsimp only [c]; rw [map_div₀, map_add, map_one, hconj_z, hconj_uL]
    have hz0 : z ≠ 0 := NumberField.Units.coe_ne_zero ζL
    have hz1_ne : z + 1 ≠ 0 := by rwa [add_comm]
    field_simp; ring
  have _ : IsTotallyReal Lp := isTotallyReal_biquadraticSqrtTwo (by omega)
  have hfinLp := (biquadraticSqrtTwo_props hodd hsf (by omega)).2.1
  let hLpL := biquadraticSqrtTwo_le_triquadraticField d
  let _ : Algebra Lp L := (IntermediateField.inclusion hLpL).toAlgebra
  let _ : IsScalarTower ℚ Lp L := IsScalarTower.of_algHom (IntermediateField.inclusion hLpL)
  have _ : Algebra.IsQuadraticExtension Lp L := ⟨finrank_eq_two_of_finrank_mul
    (by rw [hfinLp, finrank_triquadraticField hodd hsf (by omega)])⟩
  let c₀ : Lp := (NumberField.CMExtension.equivMaximalRealSubfield Lp L).symm
    ⟨c, (IsCMField.complexConj_eq_self_iff L c).mp hc_conj⟩
  have hc₀_eq : IntermediateField.inclusion hLpL c₀ = c :=
    NumberField.CMExtension.algebraMap_equivMaximalRealSubfield_symm_apply Lp L _
  let r2L : L := ⟨((Real.sqrt 2 : ℝ) : ℂ), IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let r2Lp : Lp := ⟨((Real.sqrt 2 : ℝ) : ℂ), IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  have hz_add_sq : (1 + z) ^ 2 = z * r2L * (eps2L : L) := L.val.injective <| by
    have hK_eq := congrArg (fun x : 𝓞 K ↦ ((x : K) : ℂ)) zeta8_add_one_sq
    simp only [map_pow, map_add, map_one, map_mul, IntermediateField.coe_pow,
      IntermediateField.coe_add, IntermediateField.coe_one, IntermediateField.coe_mul] at hK_eq
    change (1 + ((zeta8 : K) : ℂ)) ^ 2 = ((zeta8 : K) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) *
      ((eps2 : K) : ℂ)
    rw [show ((Real.sqrt 2 : ℝ) : ℂ) = ((sqrt2Int : K) : ℂ) by simp]
    simpa only [add_comm] using hK_eq
  let w : (𝓞 L)ˣ := u * IsCMField.unitsComplexConj L u * eps2L⁻¹
  have hw_eq : (w : L) = c ^ 2 * r2L := by
    have hmul : (w : L) = (u : L) * ((u : L) * z⁻¹) * (eps2L : L)⁻¹ := by
      have h1 : (w : L) = (u : L) * (IsCMField.unitsComplexConj L u : L) *
          ((eps2L⁻¹ : (𝓞 L)ˣ) : L) := by simp [w]
      rw [h1, show (IsCMField.unitsComplexConj L u : L) = (u : L) * z⁻¹ from hconj_uL,
        coe_units_inv_eq]
    have heps0 : (eps2L : L) ≠ 0 := NumberField.Units.coe_ne_zero eps2L
    have hz0 : z ≠ 0 := NumberField.Units.coe_ne_zero ζL
    have hc_mul : c * (1 + z) = (u : L) := div_mul_cancel₀ _ h1z_ne
    rw [hmul, ← hc_mul]
    calc c * (1 + z) * (c * (1 + z) * z⁻¹) * (eps2L : L)⁻¹ =
          c ^ 2 * (1 + z) ^ 2 * z⁻¹ * (eps2L : L)⁻¹ := by ring
      _ = c ^ 2 * (z * r2L * (eps2L : L)) * z⁻¹ * (eps2L : L)⁻¹ := by rw [hz_add_sq]
      _ = c ^ 2 * r2L := by field_simp
  have hx0_C : algebraMap Lp ℂ (c₀ ^ 2 * r2Lp) = algebraMap L ℂ (w : L) := congrArg L.val (by
    change IntermediateField.inclusion hLpL (c₀ ^ 2 * r2Lp) = (w : L)
    rw [map_mul, map_pow, hc₀_eq, show IntermediateField.inclusion hLpL r2Lp = r2L from rfl, hw_eq])
  have hx0_int : IsIntegral ℤ (c₀ ^ 2 * r2Lp) :=
    (isIntegral_algebraMap_iff (R := ℤ) (A := Lp) (B := ℂ)).mp
      (hx0_C ▸ (isIntegral_algebraMap_iff (R := ℤ) (A := L) (B := ℂ)).mpr (w : 𝓞 L).2)
  have hx0_inv_int : IsIntegral ℤ ((c₀ ^ 2 * r2Lp)⁻¹) :=
    (isIntegral_algebraMap_iff (R := ℤ) (A := Lp) (B := ℂ)).mp <| by
      have hinvC : algebraMap Lp ℂ ((c₀ ^ 2 * r2Lp)⁻¹) = algebraMap L ℂ ((w⁻¹ : (𝓞 L)ˣ) : L) := by
        change (((c₀ ^ 2 * r2Lp)⁻¹ : Lp) : ℂ) = (((w⁻¹ : (𝓞 L)ˣ) : L) : ℂ)
        rw [IntermediateField.coe_inv, show ((c₀ ^ 2 * r2Lp : Lp) : ℂ) = ((w : L) : ℂ) from hx0_C,
          ← IntermediateField.coe_inv, coe_units_inv_eq]
      exact hinvC ▸
        (isIntegral_algebraMap_iff (R := ℤ) (A := L) (B := ℂ)).mpr ((w⁻¹ : (𝓞 L)ˣ) : 𝓞 L).2
  have hx0_ne : c₀ ^ 2 * r2Lp ≠ 0 := fun h0 ↦
    NumberField.Units.coe_ne_zero w <| L.val.injective <| by simpa [h0] using hx0_C.symm
  obtain ⟨uFd, c₁, hc₁_ne0, huFd_eq⟩ :=
    norm_biquadraticSqrtTwo_sq_mul_sqrt2 (by omega) hodd hsf c₀ hx0_int hx0_inv_int hx0_ne
  exact not_exists_unit_eq_neg_two_mul_sq_of_mod_eight hp₁ hp₂ hp₁8 hp₂8 hεd_gen hεd_gt
    hs₁_cases hsq_s₁ uFd c₁ hc₁_ne0 huFd_eq

private lemma subfieldUnitSubgroup_triquadraticField_eq {d : ℤ} (hd3 : 3 < d) (hodd : Odd d)
    (hsf : Squarefree d) {ε₂ : (𝓞 (quadraticSubfield 2))ˣ}
    {εd : (𝓞 (quadraticSubfield d))ˣ} {ε2d : (𝓞 (quadraticSubfield (2 * d)))ˣ}
    (hε₂_gen : Subgroup.closure {ε₂} ⊔ NumberField.Units.torsion (quadraticSubfield 2) = ⊤)
    (hεd_gen : Subgroup.closure {εd} ⊔ NumberField.Units.torsion (quadraticSubfield d) = ⊤)
    (hε2d_gen :
      Subgroup.closure {ε2d} ⊔ NumberField.Units.torsion (quadraticSubfield (2 * d)) = ⊤) :
    let L := triquadraticField d
    let hLpL := biquadraticSqrtTwo_le_triquadraticField d
    let u₂L :=
      inclusionUnitHom hLpL (inclusionUnitHom (quadraticSubfield_two_le_biquadraticSqrtTwo d) ε₂)
    let udL :=
      inclusionUnitHom hLpL (inclusionUnitHom (quadraticSubfield_self_le_biquadraticSqrtTwo d) εd)
    let u2dL := inclusionUnitHom hLpL
      (inclusionUnitHom (quadraticSubfield_two_mul_le_biquadraticSqrtTwo d) ε2d)
    let ζL := inclusionUnitHom (cyclotomicEightField_le_triquadraticField d) zeta8
    TauCeti.Multiquadratic.subfieldUnitSubgroup L = Subgroup.closure {ζL ^ 2, u₂L, udL, u2dL} := by
  classical
  dsimp only; let Lp := biquadraticSqrtTwo d; let L := triquadraticField d
  let hLpL := biquadraticSqrtTwo_le_triquadraticField d
  let hKL := cyclotomicEightField_le_triquadraticField d
  let u₂L :=
    inclusionUnitHom hLpL (inclusionUnitHom (quadraticSubfield_two_le_biquadraticSqrtTwo d) ε₂)
  let udL :=
    inclusionUnitHom hLpL (inclusionUnitHom (quadraticSubfield_self_le_biquadraticSqrtTwo d) εd)
  let u2dL := inclusionUnitHom hLpL
    (inclusionUnitHom (quadraticSubfield_two_mul_le_biquadraticSqrtTwo d) ε2d)
  let ζL := inclusionUnitHom hKL zeta8
  have hζ_tor := torsion_triquadraticField_eq_closure hd3 hodd hsf
  have hζ_prim : IsPrimitiveRoot ζL 8 :=
    isPrimitiveRoot_zeta8.map_of_injective (inclusionUnitHom_injective hKL)
  have hm1_in : (-1 : (𝓞 L)ˣ) ∈ Subgroup.closure ({ζL ^ 2} : Set (𝓞 L)ˣ) := by
    rw [← show ζL ^ 4 = -1 by
      dsimp only [ζL]; rw [← map_pow, zeta8_pow_four, inclusionUnitHom_neg_one],
      show ζL ^ 4 = (ζL ^ 2) ^ 2 by rw [← pow_mul]]
    exact Subgroup.pow_mem _ (Subgroup.subset_closure rfl) 2
  have hm1_eq :
      (inclusionUnitHom (quadraticSubfield_le_triquadratic (triquadRad_mem d 0))).range =
        Subgroup.closure {ζL ^ 2} := by
    have hm1_eq0 : triquadRad d 0 = -1 := by simp [triquadRad_apply]
    let Fm1 := quadraticSubfield (triquadRad d 0)
    let hm1L := quadraticSubfield_le_triquadratic (triquadRad_mem d 0)
    obtain ⟨hfm1, hd_eq⟩ := quadraticSubfield_finrank_and_discr
      (triquadRad_sf_ne_one hodd hsf (by omega) 0).1
      (triquadRad_sf_ne_one hodd hsf (by omega) 0).2
    have hdiscr_Fm1 : NumberField.discr Fm1 = -4 := by
      rw [hd_eq, hm1_eq0, TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one
        (by decide)]; norm_num
    have : IsTotallyComplex Fm1 :=
      (TauCeti.Multiquadratic.discr_neg_iff_isTotallyComplex_of_finrank_eq_two hfm1).mp
        (by rw [hdiscr_Fm1]; norm_num)
    have hi_mem : Complex.I ∈ Fm1 := by
      rw [show Fm1 = quadraticSubfield (-1) by dsimp only [Fm1]; rw [hm1_eq0]]
      exact (by rw [csqrtInt_of_neg (by decide)]; simp : csqrtInt (-1) = Complex.I) ▸
        IntermediateField.subset_adjoin ℚ _ (by simp)
    let iUnit : (𝓞 Fm1)ˣ := Units.mkOfMulEqOne
      ⟨⟨Complex.I, hi_mem⟩, IsIntegral.of_pow (n := 2) (by norm_num)
        (by convert isIntegral_one.neg; ext; simp)⟩
      ⟨⟨-Complex.I, neg_mem hi_mem⟩, IsIntegral.of_pow (n := 2) (by norm_num)
        (by convert isIntegral_one.neg; ext; simp)⟩
      (RingOfIntegers.ext (Subtype.ext (by
        change Complex.I * (-Complex.I) = 1; rw [mul_neg, ← sq, Complex.I_sq, neg_neg])))
    have hiUnit_map : inclusionUnitHom hm1L iUnit = ζL ^ 2 :=
      NumberField.Units.coe_injective L <| Subtype.ext <| by
        change ((iUnit : Fm1) : ℂ) = (((ζL ^ 2 : (𝓞 L)ˣ) : L) : ℂ)
        rw [NumberField.Units.coe_pow, IntermediateField.coe_pow]
        change Complex.I = ((zeta8 : cyclotomicEightField) : ℂ) ^ 2
        rw [coe_zeta8, div_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num),
          show (1 + Complex.I) ^ 2 = 2 * Complex.I by ring_nf; rw [Complex.I_sq]; ring]; norm_num
    refine le_antisymm ?_
      ((Subgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr ⟨iUnit, hiUnit_map⟩))
    rintro x ⟨w, rfl⟩
    have hx4 : (inclusionUnitHom hm1L w) ^ 4 = 1 := by
      have hw4 : w ^ 4 = 1 := by
        have htor4 : torsionOrder Fm1 = 4 := by
          rw [TauCeti.NumberField.Units.torsionOrder_eq_of_finrank_eq_two hfm1, hdiscr_Fm1]
          norm_num
        exact htor4 ▸ NumberField.Units.pow_torsionOrder_eq_one Fm1
          ((TauCeti.NumberField.Units.torsion_eq_top_of_rank_eq_zero
            (NumberField.Units.rank_eq_zero_of_isTotallyComplex_of_finrank_eq_two Fm1
              hfm1)).symm ▸ Subgroup.mem_top w)
      rw [← map_pow, hw4, map_one]
    have hx_tor : inclusionUnitHom hm1L w ∈ NumberField.Units.torsion L :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by norm_num, hx4⟩
    rw [hζ_tor, Subgroup.mem_closure_singleton] at hx_tor
    obtain ⟨k, hk⟩ := hx_tor
    have hζ4k : ζL ^ (4 * k : ℤ) = 1 := by
      rw [show (4 * k : ℤ) = k * ((4 : ℕ) : ℤ) by ring, zpow_mul, zpow_natCast, hk, hx4]
    obtain ⟨t, ht⟩ := (hζ_prim.zpow_eq_one_iff_dvd (4 * k)).mp hζ4k
    have hk_even : k = 2 * t := by omega
    rw [← hk, hk_even, zpow_mul, ← zpow_natCast, show ((2 : ℕ) : ℤ) = 2 by rfl]
    exact Subgroup.zpow_mem _ (Subgroup.subset_closure rfl) t
  have hneg_sub : ∀ (i : Fin 7), triquadRad d i < -1 →
      (inclusionUnitHom (quadraticSubfield_le_triquadratic (triquadRad_mem d i))).range ≤
        Subgroup.closure {ζL ^ 2} := fun i hlt ↦ by
    obtain ⟨hi_sf, hi_ne1⟩ := triquadRad_sf_ne_one hodd hsf (by omega) i
    have hi_ne3 : triquadRad d i ≠ -3 := by
      fin_cases i <;> simp [triquadRad_apply] at hlt ⊢ <;> omega
    obtain ⟨hfin_i, hdiscr_i⟩ := quadraticSubfield_finrank_and_discr hi_sf hi_ne1
    have hdiscr_neg : NumberField.discr (quadraticSubfield (triquadRad d i)) < 0 := by
      rw [hdiscr_i]; by_cases hm4 : triquadRad d i % 4 = 1
      · rw [TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_eq_one hm4]; omega
      · rw [TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one hm4]; omega
    have : IsTotallyComplex (quadraticSubfield (triquadRad d i)) :=
      (TauCeti.Multiquadratic.discr_neg_iff_isTotallyComplex_of_finrank_eq_two hfin_i).mp
        hdiscr_neg
    have hne4 : NumberField.discr (quadraticSubfield (triquadRad d i)) ≠ -4 := fun h4 ↦ by
      rw [hdiscr_i, show (-4 : ℤ) = 4 * -1 by norm_num,
        ← TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one (d := -1) (by omega)]
        at h4
      have := fundamentalDiscriminant_injective h4; omega
    have hne3 : NumberField.discr (quadraticSubfield (triquadRad d i)) ≠ -3 := fun h3 ↦ by
      rw [hdiscr_i, ← TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_eq_one
        (d := -3) (by omega)] at h3
      exact hi_ne3 (fundamentalDiscriminant_injective h3)
    rintro x ⟨w, rfl⟩
    rcases TauCeti.NumberField.Units.eq_one_or_neg_one_of_isTotallyComplex hfin_i hne4 hne3 w
      with rfl | rfl
    · rw [map_one]; exact one_mem _
    · rw [inclusionUnitHom_neg_one]; exact hm1_in
  have hpos_sub : ∀ {i : Fin 7} {m : ℤ} (hm0 : 0 ≤ m) (him : triquadRad d i = m)
      (hmL : quadraticSubfield m ≤ Lp) {ε : (𝓞 (quadraticSubfield m))ˣ}
      (_hgenm : Subgroup.closure {ε} ⊔ NumberField.Units.torsion (quadraticSubfield m) = ⊤),
      (inclusionUnitHom (quadraticSubfield_le_triquadratic (triquadRad_mem d i))).range =
        Subgroup.closure {-1, inclusionUnitHom hLpL (inclusionUnitHom hmL ε)} := by
    intro i m hm0 him hmL ε hgenm
    have hrange_eq :
        (inclusionUnitHom (quadraticSubfield_le_triquadratic (triquadRad_mem d i))).range =
          (inclusionUnitHom (hmL.trans hLpL)).range := by
      have hmL' : quadraticSubfield m ≤ L := hmL.trans hLpL
      have h_eq : quadraticSubfield (triquadRad d i) = quadraticSubfield m := by rw [him]
      ext x; constructor <;> rintro ⟨v, rfl⟩
      · refine ⟨Units.map (RingOfIntegers.mapRingEquiv
            (IntermediateField.equivOfEq h_eq).toRingEquiv).toMonoidHom v,
          NumberField.Units.coe_injective L (Subtype.ext rfl)⟩
      · refine ⟨Units.map (RingOfIntegers.mapRingEquiv
            (IntermediateField.equivOfEq h_eq).symm.toRingEquiv).toMonoidHom v,
          NumberField.Units.coe_injective L (Subtype.ext rfl)⟩
    rw [hrange_eq, range_inclusionUnitHom_quadratic_eq hm0 (hmL.trans hLpL) hgenm,
      ← inclusionUnitHom_comp hmL hLpL ε]
  have hm1_to_full : (-1 : (𝓞 L)ˣ) ∈ Subgroup.closure {ζL ^ 2, u₂L, udL, u2dL} :=
    Subgroup.closure_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hm1_in
  have hζ2_sub : Subgroup.closure {ζL ^ 2} ≤ Subgroup.closure {ζL ^ 2, u₂L, udL, u2dL} :=
    Subgroup.closure_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  rw [TauCeti.Multiquadratic.subfieldUnitSubgroup_def,
    (quadraticSubfields_triquadratic_eq_image hodd hsf (by omega)).2]
  refine le_antisymm (iSup₂_le fun F hF ↦ ?_) ((Subgroup.closure_le _).mpr ?_)
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hF
    rw [range_subfieldUnitHom_liftRatIF]; fin_cases i
    · rw [hm1_eq]; exact hζ2_sub
    · rw [hpos_sub (by decide) (by simp [triquadRad_apply])
        (quadraticSubfield_two_le_biquadraticSqrtTwo d) hε₂_gen, Subgroup.closure_le]
      rintro x (rfl | rfl)
      exacts [hm1_to_full, Subgroup.subset_closure (by simp)]
    · exact (hneg_sub 2 (by simp [triquadRad_apply])).trans hζ2_sub
    · rw [hpos_sub (by omega) (by simp [triquadRad_apply])
        (quadraticSubfield_self_le_biquadraticSqrtTwo d) hεd_gen, Subgroup.closure_le]
      rintro x (rfl | rfl)
      exacts [hm1_to_full, Subgroup.subset_closure (by simp)]
    · exact (hneg_sub 4 (by simp [triquadRad_apply]; omega)).trans hζ2_sub
    · rw [hpos_sub (by omega) (by simp [triquadRad_apply])
        (quadraticSubfield_two_mul_le_biquadraticSqrtTwo d) hε2d_gen, Subgroup.closure_le]
      rintro x (rfl | rfl)
      exacts [hm1_to_full, Subgroup.subset_closure (by simp)]
    · exact (hneg_sub 6 (by simp [triquadRad_apply]; omega)).trans hζ2_sub
  · have hmem_i : ∀ (i : Fin 7) {x : (𝓞 L)ˣ},
        x ∈ (inclusionUnitHom (quadraticSubfield_le_triquadratic (triquadRad_mem d i))).range →
        x ∈ ⨆ F ∈ Finset.univ.image (fun j : Fin 7 ↦
          liftRatIF (quadraticSubfield_le_triquadratic (triquadRad_mem d j))),
          (TauCeti.Multiquadratic.subfieldUnitHom F).range := fun i {x} hx ↦
      Subgroup.mem_iSup_of_mem (liftRatIF (quadraticSubfield_le_triquadratic (triquadRad_mem d i)))
        (Subgroup.mem_iSup_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          (by rwa [range_subfieldUnitHom_liftRatIF]))
    rintro x (rfl | rfl | rfl | rfl)
    · refine hmem_i 0 ?_; rw [hm1_eq]; exact Subgroup.subset_closure rfl
    · refine hmem_i 1 ?_; rw [hpos_sub (by decide) (by simp [triquadRad_apply])
        (quadraticSubfield_two_le_biquadraticSqrtTwo d) hε₂_gen]
      exact Subgroup.subset_closure (by simp)
    · refine hmem_i 3 ?_; rw [hpos_sub (by omega) (by simp [triquadRad_apply])
        (quadraticSubfield_self_le_biquadraticSqrtTwo d) hεd_gen]
      exact Subgroup.subset_closure (by simp)
    · refine hmem_i 5 ?_; rw [hpos_sub (by omega) (by simp [triquadRad_apply])
        (quadraticSubfield_two_mul_le_biquadraticSqrtTwo d) hε2d_gen]
      exact Subgroup.subset_closure (by simp)

private def TriquadUnitSystemSpec (d : ℤ) : Prop :=
  let Lp := biquadraticSqrtTwo d
  let L := triquadraticField d
  let F₂ := quadraticSubfield 2
  let Fd := quadraticSubfield d
  let F2d := quadraticSubfield (2 * d)
  ∃ (ε₂ : (𝓞 F₂)ˣ) (εd : (𝓞 Fd)ˣ) (ε2d : (𝓞 F2d)ˣ) (η : (𝓞 Lp)ˣ),
    ((ε₂ : F₂) : ℂ) = 1 + ((Real.sqrt 2 : ℝ) : ℂ) ∧
    Subgroup.closure {ε₂} ⊔ NumberField.Units.torsion F₂ = ⊤ ∧
    1 < ((εd : Fd) : ℂ).re ∧
    Subgroup.closure {εd} ⊔ NumberField.Units.torsion Fd = ⊤ ∧
    1 < ((ε2d : F2d) : ℂ).re ∧
    Subgroup.closure {ε2d} ⊔ NumberField.Units.torsion F2d = ⊤ ∧
    η ^ 2 = inclusionUnitHom (quadraticSubfield_self_le_biquadraticSqrtTwo d) εd *
      inclusionUnitHom (quadraticSubfield_two_mul_le_biquadraticSqrtTwo d) ε2d ∧
    1 < ((η : Lp) : ℂ).re ∧
    let u₂ := inclusionUnitHom (quadraticSubfield_two_le_biquadraticSqrtTwo d) ε₂
    let ud := inclusionUnitHom (quadraticSubfield_self_le_biquadraticSqrtTwo d) εd
    let ηL := inclusionUnitHom (biquadraticSqrtTwo_le_triquadraticField d) η
    let u₂L := inclusionUnitHom (biquadraticSqrtTwo_le_triquadraticField d) u₂
    let udL := inclusionUnitHom (biquadraticSqrtTwo_le_triquadraticField d) ud
    let ζL := inclusionUnitHom (cyclotomicEightField_le_triquadraticField d) zeta8
    u₂L = inclusionUnitHom (cyclotomicEightField_le_triquadraticField d) eps2 ∧
    (Subgroup.closure {u₂, ud, η} ⊔ NumberField.Units.torsion Lp = ⊤ ∧
      ∀ (ζ : NumberField.Units.torsion Lp) (a b c : ℤ),
        (ζ : (𝓞 Lp)ˣ) * u₂ ^ a * ud ^ b * η ^ c = 1 → a = 0 ∧ b = 0 ∧ c = 0) ∧
    (Subgroup.closure {ζL, u₂L, udL, ηL} = ⊤ ∧
      Subgroup.closure {u₂L, udL, ηL} ⊔ NumberField.Units.torsion L = ⊤ ∧
      ∀ (ζ : NumberField.Units.torsion L) (a b c : ℤ),
        (ζ : (𝓞 L)ˣ) * u₂L ^ a * udL ^ b * ηL ^ c = 1 → a = 0 ∧ b = 0 ∧ c = 0) ∧
    TauCeti.Multiquadratic.fullUnitIndex Lp = 2 ∧
    IsCMField.indexRealUnits L = 1 ∧
    TauCeti.Multiquadratic.fullUnitIndex L = 4

private lemma units_and_fullUnitIndex_triquadraticField_unified {p₁ p₂ : ℕ} (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) (hp₁8 : p₁ % 8 = 5 ∨ p₁ % 8 = 3) (hp₂8 : p₂ % 8 = 7) :
    TriquadUnitSystemSpec ((p₁ : ℤ) * p₂) := by
  classical
  obtain ⟨_, hodd, hsf, _, _, _, _⟩ := quadraticSubfield_pair_props hp₁ hp₂ hp₁8 hp₂8
  let d : ℤ := (p₁ : ℤ) * p₂; let Lp := biquadraticSqrtTwo d; let L := triquadraticField d
  let hLpL := biquadraticSqrtTwo_le_triquadraticField d
  let hKL := cyclotomicEightField_le_triquadraticField d
  obtain ⟨ε₂, εd, ε2d, η, hε₂C, hε₂_gen, hεd_gt, hεd_gen, hε2d_gt, hε2d_gen, hη_sq, hη_gt,
    hindep_eta, hgen_Lp, hfull_Lp⟩ := biquadraticSqrtTwo_eta_core hp₁ hp₂ hp₁8 hp₂8
  let u₂ := inclusionUnitHom (quadraticSubfield_two_le_biquadraticSqrtTwo d) ε₂
  let ud := inclusionUnitHom (quadraticSubfield_self_le_biquadraticSqrtTwo d) εd
  let u2d := inclusionUnitHom (quadraticSubfield_two_mul_le_biquadraticSqrtTwo d) ε2d
  let ηL := inclusionUnitHom hLpL η; let u₂L := inclusionUnitHom hLpL u₂
  let udL := inclusionUnitHom hLpL ud; let u2dL := inclusionUnitHom hLpL u2d
  let ζL := inclusionUnitHom hKL zeta8
  have hu₂L_eps2 : u₂L = inclusionUnitHom hKL eps2 :=
    NumberField.Units.coe_injective L <| Subtype.ext <| by
      change ((u₂ : Lp) : ℂ) = ((eps2 : cyclotomicEightField) : ℂ)
      rw [show ((u₂ : Lp) : ℂ) = ((ε₂ : quadraticSubfield 2) : ℂ) from rfl, hε₂C, coe_eps2]
  have hQ_L := indexRealUnits_triquadraticField_unified hp₁ hp₂ hp₁8 hp₂8
  have hζ_tor_L := torsion_triquadraticField_eq_closure (by omega) hodd hsf
  have hζ_prim : IsPrimitiveRoot ζL 8 :=
    isPrimitiveRoot_zeta8.map_of_injective (inclusionUnitHom_injective hKL)
  have hζ4 : ζL ^ 4 = -1 := by
    dsimp only [ζL]; rw [← map_pow, zeta8_pow_four, inclusionUnitHom_neg_one]
  have hsub_L := subfieldUnitSubgroup_triquadraticField_eq (by omega) hodd hsf
    hε₂_gen hεd_gen hε2d_gen
  have hfinLp := (biquadraticSqrtTwo_props hodd hsf (by omega)).2.1
  have _ : IsTotallyReal Lp := isTotallyReal_biquadraticSqrtTwo (by omega)
  have hL_split : ∀ u : (𝓞 L)ˣ, ∃ k a b c : ℤ, u = ζL ^ k * u₂L ^ a * udL ^ b * ηL ^ c := by
    intro u
    have hu_top : u ∈ IsCMField.realUnits L ⊔ NumberField.Units.torsion L := by
      rw [IsCMField.indexRealUnits, Subgroup.index_eq_one] at hQ_L; rw [hQ_L]
      exact Subgroup.mem_top u
    obtain ⟨r, hr, ζ, hζ, rfl⟩ := Subgroup.mem_sup.mp hu_top
    obtain ⟨w, rfl⟩ := exists_preimage_realUnits hLpL
      (by rw [hfinLp, finrank_triquadraticField hodd hsf (by omega)]) hr
    rw [hζ_tor_L, Subgroup.mem_closure_singleton] at hζ; obtain ⟨k₁, rfl⟩ := hζ
    obtain ⟨w₁, hw₁, ζ₀, hζ₀, rfl⟩ := Subgroup.mem_sup.mp (hgen_Lp ▸ Subgroup.mem_top w)
    obtain ⟨a, b, c, rfl⟩ := mem_closure_three_repr hw₁
    have hζ₀_pow : ∃ s : ℤ, inclusionUnitHom hLpL ζ₀ = ζL ^ (4 * s) := by
      rcases isTotallyReal_torsion_cases hζ₀ with rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by rw [inclusionUnitHom_neg_one, show (4 * 1 : ℤ) = ((4 : ℕ) : ℤ) by rfl,
          zpow_natCast, hζ4]⟩
    obtain ⟨s, hs⟩ := hζ₀_pow; refine ⟨4 * s + k₁, a, b, c, ?_⟩
    rw [map_mul, map_mul, map_mul, map_zpow, map_zpow, map_zpow, hs]
    apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_zpow, add_zsmul]; abel
  have hgen_L1 : Subgroup.closure {ζL, u₂L, udL, ηL} = ⊤ := by
    rw [eq_top_iff]; intro u _; obtain ⟨k, a, b, c, rfl⟩ := hL_split u
    have hz : ∀ {x : (𝓞 L)ˣ} (_hx : x ∈ ({ζL, u₂L, udL, ηL} : Set (𝓞 L)ˣ)) (n : ℤ),
        x ^ n ∈ Subgroup.closure ({ζL, u₂L, udL, ηL} : Set (𝓞 L)ˣ) := fun hx n ↦
      Subgroup.zpow_mem _ (Subgroup.subset_closure hx) n
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (hz (by simp) k) (hz (by simp) a)) (hz (by simp) b)) (hz (by simp) c)
  have hgen_L2 : Subgroup.closure {u₂L, udL, ηL} ⊔ NumberField.Units.torsion L = ⊤ := by
    rw [eq_top_iff, ← hgen_L1, Subgroup.closure_le]
    rintro x (rfl | rfl | rfl | rfl)
    · exact Subgroup.mem_sup_right (hζ_tor_L ▸ Subgroup.subset_closure rfl)
    · exact Subgroup.mem_sup_left (Subgroup.subset_closure (by simp))
    · exact Subgroup.mem_sup_left (Subgroup.subset_closure (by simp))
    · exact Subgroup.mem_sup_left (Subgroup.subset_closure (by simp))
  have hηL_sq : ηL ^ 2 = udL * u2dL := by
    dsimp only [ηL, udL, u2dL]; rw [← map_pow, hη_sq, map_mul]
  have hη2_mem : ηL ^ 2 ∈ Subgroup.closure ({ζL ^ 2, u₂L, udL, u2dL} : Set (𝓞 L)ˣ) := by
    rw [hηL_sq]; exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
      (Subgroup.subset_closure (by simp))
  have hcoset_cover : ∀ u : (𝓞 L)ˣ, ∃ r₁ r₂ : Bool,
      u * (ζL ^ r₁.toNat * ηL ^ r₂.toNat)⁻¹ ∈ TauCeti.Multiquadratic.subfieldUnitSubgroup L := by
    intro u; obtain ⟨k, a, b, c, rfl⟩ := hL_split u
    have hdiv2 : ∀ n : ℤ, ∃ q : ℤ, ∃ r : Bool, n = 2 * q + r.toNat := fun n ↦ by
      by_cases h : n % 2 = 1
      · exact ⟨n / 2, true, by simp; omega⟩
      · have := Int.emod_two_eq_zero_or_one n; exact ⟨n / 2, false, by simp; omega⟩
    obtain ⟨k', r₁, hk⟩ := hdiv2 k; obtain ⟨c', r₂, hc⟩ := hdiv2 c
    refine ⟨r₁, r₂, ?_⟩; rw [hsub_L]
    have hmem : ∀ {x : (𝓞 L)ˣ} (_hx : x ∈ ({ζL ^ 2, u₂L, udL, u2dL} : Set (𝓞 L)ˣ)) (n : ℤ),
        x ^ n ∈ Subgroup.closure ({ζL ^ 2, u₂L, udL, u2dL} : Set (𝓞 L)ˣ) := fun hx n ↦
      Subgroup.zpow_mem _ (Subgroup.subset_closure hx) n
    have hfac : (ζL ^ k * u₂L ^ a * udL ^ b * ηL ^ c) *
        (ζL ^ r₁.toNat * ηL ^ r₂.toNat)⁻¹ = (ζL ^ 2) ^ k' * u₂L ^ a * udL ^ b * (ηL ^ 2) ^ c' := by
      rw [← zpow_natCast ζL r₁.toNat, ← zpow_natCast ηL r₂.toNat]
      conv_lhs => rw [hk, hc]
      rw [show ζL ^ 2 = ζL ^ (2 : ℤ) from (zpow_ofNat ζL 2).symm,
        show ηL ^ 2 = ηL ^ (2 : ℤ) from (zpow_ofNat ηL 2).symm, ← zpow_mul, ← zpow_mul]
      apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv, ofMul_zpow, add_zsmul]; abel
    rw [hfac]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (hmem (by simp) k') (hmem (by simp) a)) (hmem (by simp) b)) (Subgroup.zpow_mem _ hη2_mem c')
  have hcoset_uniq : ∀ r₁ r₂ : Bool,
      ζL ^ r₁.toNat * ηL ^ r₂.toNat ∈ TauCeti.Multiquadratic.subfieldUnitSubgroup L →
      r₁ = false ∧ r₂ = false := by
    intro r₁ r₂ hmem; rw [hsub_L] at hmem; obtain ⟨k, a, b, c, hrepr⟩ := mem_closure_four_repr hmem
    have h8 := congrArg (· ^ (8 : ℕ)) hrepr; have hζ8 : ζL ^ 8 = 1 := hζ_prim.pow_eq_one
    have hLHS : (ζL ^ r₁.toNat * ηL ^ r₂.toNat) ^ 8 = ηL ^ (8 * (r₂.toNat : ℤ)) := by
      have h1 : (ζL ^ r₁.toNat * ηL ^ r₂.toNat) ^ 8 = ηL ^ (8 * r₂.toNat) := by
        rw [mul_pow, ← pow_mul, mul_comm r₁.toNat 8, pow_mul, hζ8, one_pow, one_mul,
          ← pow_mul, mul_comm r₂.toNat 8]
      rw [h1, ← zpow_natCast, Nat.cast_mul]; rfl
    have hζ2_8 : ((ζL ^ 2) ^ k) ^ (8 : ℕ) = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm k, zpow_mul, zpow_natCast, ← pow_mul,
        mul_comm 2 8, pow_mul, hζ8, one_pow, one_zpow]
    rw [hLHS, prod4_torsion_pow_nat _ u₂L udL u2dL a b c 8 hζ2_8, Nat.cast_ofNat,
      commGroup_sq_subst hηL_sq (8 * a) (8 * b) (8 * c),
      show (2 : ℤ) * (8 * c) = 16 * c by ring] at h8
    have hpull : inclusionUnitHom hLpL (u₂ ^ (8 * a) * ud ^ (8 * b - 8 * c) *
        η ^ (16 * c - 8 * (r₂.toNat : ℤ))) = 1 := by
      rw [map_mul, map_mul, map_zpow, map_zpow, map_zpow]
      change u₂L ^ (8 * a) * udL ^ (8 * b - 8 * c) * ηL ^ (16 * c - 8 * (r₂.toNat : ℤ)) = 1
      rw [zpow_sub ηL (16 * c) (8 * (r₂.toNat : ℤ)), ← mul_assoc, ← h8, mul_inv_cancel]
    have hLp_rel : (1 : (𝓞 Lp)ˣ) * u₂ ^ (8 * a) * ud ^ (8 * b - 8 * c) *
        η ^ (16 * c - 8 * (r₂.toNat : ℤ)) = 1 := by
      rw [one_mul]; exact inclusionUnitHom_injective hLpL (hpull.trans (map_one _).symm)
    obtain ⟨ha0, hbc0, hc0⟩ :=
      hindep_eta ⟨1, one_mem _⟩ (8 * a) (8 * b - 8 * c) (16 * c - 8 * (r₂.toNat : ℤ)) hLp_rel
    have hr₂_f : r₂ = false := by cases r₂ with | false => rfl | true => simp at hc0; omega
    have ha_f : a = 0 := by omega
    have hc_f : c = 0 := by rw [hr₂_f] at hc0; simp at hc0; omega
    have hb_f : b = 0 := by omega
    subst hr₂_f; subst ha_f; subst hb_f; subst hc_f
    simp only [Bool.toNat_false, pow_zero, mul_one, zpow_zero] at hrepr
    have hζ_diff : ζL ^ ((r₁.toNat : ℤ) - 2 * k) = 1 := by
      have hk2 : (inclusionUnitHom hKL zeta8 ^ 2) ^ k = ζL ^ (2 * k) := by
        change (ζL ^ 2) ^ k = ζL ^ (2 * k); rw [← zpow_natCast ζL 2, ← zpow_mul]; rfl
      rw [zpow_sub, zpow_natCast, hrepr, hk2, mul_inv_cancel]
    obtain ⟨t, ht⟩ := (hζ_prim.zpow_eq_one_iff_dvd _).mp hζ_diff
    have hr₁_f : r₁ = false := by cases r₁ with | false => rfl | true => simp at ht; omega
    exact ⟨hr₁_f, rfl⟩
  have hfull_L : TauCeti.Multiquadratic.fullUnitIndex L = 4 := by
    rw [TauCeti.Multiquadratic.fullUnitIndex_def]
    exact index_eq_four_of_coset_cover
      (hsub_L ▸ Subgroup.subset_closure (Set.mem_insert (ζL ^ 2) _))
      (hsub_L ▸ hη2_mem) hcoset_uniq hcoset_cover
  have hindep_L : ∀ (ζ : NumberField.Units.torsion L) (a b c : ℤ),
      (ζ : (𝓞 L)ˣ) * u₂L ^ a * udL ^ b * ηL ^ c = 1 → a = 0 ∧ b = 0 ∧ c = 0 := by
    intro ζ a b c hrel
    have hζ8 : (ζ : (𝓞 L)ˣ) ^ 8 = 1 :=
      (torsionOrder_triquadraticField_eq_eight (by omega) hodd hsf) ▸
        NumberField.Units.pow_torsionOrder_eq_one L ζ.2
    have h8 : u₂L ^ (8 * a) * udL ^ (8 * b) * ηL ^ (8 * c) = 1 := by
      have h := congrArg (· ^ (8 : ℕ)) hrel
      rw [prod4_torsion_pow_nat _ u₂L udL ηL a b c 8 hζ8, one_pow] at h; simpa using h
    have hpull : inclusionUnitHom hLpL (u₂ ^ (8 * a) * ud ^ (8 * b) * η ^ (8 * c)) = 1 := by
      simpa only [map_mul, map_zpow] using h8
    have hLp_rel : (1 : (𝓞 Lp)ˣ) * u₂ ^ (8 * a) * ud ^ (8 * b) * η ^ (8 * c) = 1 := by
      rw [one_mul]; exact inclusionUnitHom_injective hLpL (hpull.trans (map_one _).symm)
    obtain ⟨ha0, hb0, hc0⟩ := hindep_eta ⟨1, one_mem _⟩ (8 * a) (8 * b) (8 * c) hLp_rel
    exact ⟨by omega, by omega, by omega⟩
  exact ⟨ε₂, εd, ε2d, η, hε₂C, hε₂_gen, hεd_gt, hεd_gen, hε2d_gt, hε2d_gen, hη_sq, hη_gt,
    hu₂L_eps2, ⟨hgen_Lp, hindep_eta⟩, ⟨hgen_L1, hgen_L2, hindep_L⟩, hfull_Lp, hQ_L, hfull_L⟩

/-! ### Lemmas 5.11 and 5.12 -/

/-- For primes $p \equiv 5 \pmod 8$ and $q \equiv 7 \pmod 8$, $Q_{L_{pq}} = 1$. -/
theorem indexRealUnits_triquadraticField_of_mod_eight_five_seven {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hp8 : p % 8 = 5) (hq8 : q % 8 = 7) :
    IsCMField.indexRealUnits (triquadraticField ((p : ℤ) * q)) = 1 :=
  indexRealUnits_triquadraticField_unified hp hq (.inl hp8) hq8

/-- For primes $q_1 \equiv 3 \pmod 8$ and $q_2 \equiv 7 \pmod 8$, $Q_{L_{q_1 q_2}} = 1$. -/
theorem indexRealUnits_triquadraticField_of_mod_eight_three_seven {q₁ q₂ : ℕ} (hq₁ : q₁.Prime)
    (hq₂ : q₂.Prime) (hq₁8 : q₁ % 8 = 3) (hq₂8 : q₂ % 8 = 7) :
    IsCMField.indexRealUnits (triquadraticField ((q₁ : ℤ) * q₂)) = 1 :=
  indexRealUnits_triquadraticField_unified hq₁ hq₂ (.inr hq₁8) hq₂8

/-- For primes $p \equiv 5 \pmod 8$ and $q \equiv 7 \pmod 8$, $q(L_{pq}) = 4$. -/
theorem fullUnitIndex_triquadraticField_of_mod_eight_five_seven {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hp8 : p % 8 = 5) (hq8 : q % 8 = 7) :
    TauCeti.Multiquadratic.fullUnitIndex (triquadraticField ((p : ℤ) * q)) = 4 :=
  (units_and_fullUnitIndex_triquadraticField_unified hp hq (.inl hp8)
    hq8).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- For primes $q_1 \equiv 3 \pmod 8$ and $q_2 \equiv 7 \pmod 8$, $q(L_{q_1 q_2}) = 4$. -/
theorem fullUnitIndex_triquadraticField_of_mod_eight_three_seven {q₁ q₂ : ℕ} (hq₁ : q₁.Prime)
    (hq₂ : q₂.Prime) (hq₁8 : q₁ % 8 = 3) (hq₂8 : q₂ % 8 = 7) :
    TauCeti.Multiquadratic.fullUnitIndex (triquadraticField ((q₁ : ℤ) * q₂)) = 4 :=
  (units_and_fullUnitIndex_triquadraticField_unified hq₁ hq₂ (.inr hq₁8)
    hq₂8).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- **Lemma 5.11**: for primes $p \equiv 5 \pmod 8$ and
$q \equiv 7 \pmod 8$,
$\{\varepsilon_2, \varepsilon_{pq}, \sqrt{\varepsilon_{pq}\varepsilon_{2pq}}\}$
is a fundamental system of units of both $L_{pq}^+ = \mathbb{Q}(\sqrt{2}, \sqrt{pq})$ and
$L_{pq} = \mathbb{Q}(\zeta_8, \sqrt{pq})$,
$E_{L_{pq}} = \langle \zeta_8, \varepsilon_2, \varepsilon_{pq},
\sqrt{\varepsilon_{pq}\varepsilon_{2pq}} \rangle$, $Q_{L_{pq}} = 1$, and $q(L_{pq}) = 4$. -/
theorem units_triquadraticField_of_mod_eight_five_seven {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp8 : p % 8 = 5) (hq8 : q % 8 = 7) :
    let d : ℤ := (p : ℤ) * q
    let Lp := biquadraticSqrtTwo d
    let L := triquadraticField d
    let F₂ := quadraticSubfield 2
    let Fd := quadraticSubfield d
    let F2d := quadraticSubfield (2 * d)
    ∃ (ε₂ : (𝓞 F₂)ˣ) (εd : (𝓞 Fd)ˣ) (ε2d : (𝓞 F2d)ˣ) (η : (𝓞 Lp)ˣ),
      ((ε₂ : F₂) : ℂ) = 1 + ((Real.sqrt 2 : ℝ) : ℂ) ∧
      Subgroup.closure {ε₂} ⊔ NumberField.Units.torsion F₂ = ⊤ ∧
      1 < ((εd : Fd) : ℂ).re ∧
      Subgroup.closure {εd} ⊔ NumberField.Units.torsion Fd = ⊤ ∧
      1 < ((ε2d : F2d) : ℂ).re ∧
      Subgroup.closure {ε2d} ⊔ NumberField.Units.torsion F2d = ⊤ ∧
      η ^ 2 = inclusionUnitHom (quadraticSubfield_self_le_biquadraticSqrtTwo d) εd *
        inclusionUnitHom (quadraticSubfield_two_mul_le_biquadraticSqrtTwo d) ε2d ∧
      1 < ((η : Lp) : ℂ).re ∧
      let u₂ := inclusionUnitHom (quadraticSubfield_two_le_biquadraticSqrtTwo d) ε₂
      let ud := inclusionUnitHom (quadraticSubfield_self_le_biquadraticSqrtTwo d) εd
      let ηL := inclusionUnitHom (biquadraticSqrtTwo_le_triquadraticField d) η
      let u₂L := inclusionUnitHom (biquadraticSqrtTwo_le_triquadraticField d) u₂
      let udL := inclusionUnitHom (biquadraticSqrtTwo_le_triquadraticField d) ud
      let ζL := inclusionUnitHom (cyclotomicEightField_le_triquadraticField d) zeta8
      u₂L = inclusionUnitHom (cyclotomicEightField_le_triquadraticField d) eps2 ∧
      (Subgroup.closure {u₂, ud, η} ⊔ NumberField.Units.torsion Lp = ⊤ ∧
        ∀ (ζ : NumberField.Units.torsion Lp) (a b c : ℤ),
          (ζ : (𝓞 Lp)ˣ) * u₂ ^ a * ud ^ b * η ^ c = 1 → a = 0 ∧ b = 0 ∧ c = 0) ∧
      (Subgroup.closure {ζL, u₂L, udL, ηL} = ⊤ ∧
        Subgroup.closure {u₂L, udL, ηL} ⊔ NumberField.Units.torsion L = ⊤ ∧
        ∀ (ζ : NumberField.Units.torsion L) (a b c : ℤ),
          (ζ : (𝓞 L)ˣ) * u₂L ^ a * udL ^ b * ηL ^ c = 1 → a = 0 ∧ b = 0 ∧ c = 0) ∧
      TauCeti.Multiquadratic.fullUnitIndex Lp = 2 ∧
      IsCMField.indexRealUnits L = 1 ∧
      TauCeti.Multiquadratic.fullUnitIndex L = 4 :=
  units_and_fullUnitIndex_triquadraticField_unified hp hq (.inl hp8) hq8

/-- **Lemma 5.12**: for primes $q_1 \equiv 3 \pmod 8$ and
$q_2 \equiv 7 \pmod 8$, $\{\varepsilon_2, \varepsilon_{q_1 q_2},
\sqrt{\varepsilon_{q_1 q_2}\varepsilon_{2q_1 q_2}}\}$ is a fundamental system of units of both
$L_{q_1 q_2}^+ = \mathbb{Q}(\sqrt{2}, \sqrt{q_1 q_2})$ and
$L_{q_1 q_2} = \mathbb{Q}(\zeta_8, \sqrt{q_1 q_2})$,
$E_{L_{q_1 q_2}} = \langle \zeta_8, \varepsilon_2, \varepsilon_{q_1 q_2},
\sqrt{\varepsilon_{q_1 q_2}\varepsilon_{2q_1 q_2}} \rangle$, $Q_{L_{q_1 q_2}} = 1$,
and $q(L_{q_1 q_2}) = 4$. -/
theorem units_triquadraticField_of_mod_eight_three_seven {q₁ q₂ : ℕ} (hq₁ : q₁.Prime)
    (hq₂ : q₂.Prime) (hq₁8 : q₁ % 8 = 3) (hq₂8 : q₂ % 8 = 7) :
    let d : ℤ := (q₁ : ℤ) * q₂
    let Lp := biquadraticSqrtTwo d
    let L := triquadraticField d
    let F₂ := quadraticSubfield 2
    let Fd := quadraticSubfield d
    let F2d := quadraticSubfield (2 * d)
    ∃ (ε₂ : (𝓞 F₂)ˣ) (εd : (𝓞 Fd)ˣ) (ε2d : (𝓞 F2d)ˣ) (η : (𝓞 Lp)ˣ),
      ((ε₂ : F₂) : ℂ) = 1 + ((Real.sqrt 2 : ℝ) : ℂ) ∧
      Subgroup.closure {ε₂} ⊔ NumberField.Units.torsion F₂ = ⊤ ∧
      1 < ((εd : Fd) : ℂ).re ∧
      Subgroup.closure {εd} ⊔ NumberField.Units.torsion Fd = ⊤ ∧
      1 < ((ε2d : F2d) : ℂ).re ∧
      Subgroup.closure {ε2d} ⊔ NumberField.Units.torsion F2d = ⊤ ∧
      η ^ 2 = inclusionUnitHom (quadraticSubfield_self_le_biquadraticSqrtTwo d) εd *
        inclusionUnitHom (quadraticSubfield_two_mul_le_biquadraticSqrtTwo d) ε2d ∧
      1 < ((η : Lp) : ℂ).re ∧
      let u₂ := inclusionUnitHom (quadraticSubfield_two_le_biquadraticSqrtTwo d) ε₂
      let ud := inclusionUnitHom (quadraticSubfield_self_le_biquadraticSqrtTwo d) εd
      let ηL := inclusionUnitHom (biquadraticSqrtTwo_le_triquadraticField d) η
      let u₂L := inclusionUnitHom (biquadraticSqrtTwo_le_triquadraticField d) u₂
      let udL := inclusionUnitHom (biquadraticSqrtTwo_le_triquadraticField d) ud
      let ζL := inclusionUnitHom (cyclotomicEightField_le_triquadraticField d) zeta8
      u₂L = inclusionUnitHom (cyclotomicEightField_le_triquadraticField d) eps2 ∧
      (Subgroup.closure {u₂, ud, η} ⊔ NumberField.Units.torsion Lp = ⊤ ∧
        ∀ (ζ : NumberField.Units.torsion Lp) (a b c : ℤ),
          (ζ : (𝓞 Lp)ˣ) * u₂ ^ a * ud ^ b * η ^ c = 1 → a = 0 ∧ b = 0 ∧ c = 0) ∧
      (Subgroup.closure {ζL, u₂L, udL, ηL} = ⊤ ∧
        Subgroup.closure {u₂L, udL, ηL} ⊔ NumberField.Units.torsion L = ⊤ ∧
        ∀ (ζ : NumberField.Units.torsion L) (a b c : ℤ),
          (ζ : (𝓞 L)ˣ) * u₂L ^ a * udL ^ b * ηL ^ c = 1 → a = 0 ∧ b = 0 ∧ c = 0) ∧
      TauCeti.Multiquadratic.fullUnitIndex Lp = 2 ∧
      IsCMField.indexRealUnits L = 1 ∧
      TauCeti.Multiquadratic.fullUnitIndex L = 4 :=
  units_and_fullUnitIndex_triquadraticField_unified hq₁ hq₂ (.inr hq₁8) hq₂8

end Papers.arxiv_1905_01225
