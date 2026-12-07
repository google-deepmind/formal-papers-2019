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
public import Papers.arxiv_1905_01225.Defs

import PaperLib.NumberTheory.Multiquadratic.KurodaFormula.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.NumberTheory.NumberField.Units.Torsion
import TauCeti.RingTheory.RootsOfUnity.FourthAndSixth

/-!
# Wada's Multiquadratic Class Number Formulas (Proposition 5.2)

Formalizes Proposition 5.2 of Azizi–Chems-Eddin–Zekhnini (`arXiv:1905.01225v4`), expressing the
class number $h(M)$ and its $2$-part $h_2(M)$ for totally real and imaginary multiquadratic number
fields $M / \mathbb{Q}$ in terms of `TauCeti.Multiquadratic.fullUnitIndex M` and the quadratic
subfields of $M$, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1905_01225.wada_classNumber_of_isTotallyReal`,
  `Papers.arxiv_1905_01225.wada_classNumber_of_isTotallyComplex`: Proposition 5.2.
- `Papers.arxiv_1905_01225.fullUnitIndex_eq_two_pow_padicValNat`: `fullUnitIndex M` is a power
  of $2$ for multiquadratic $M$.
- `Papers.arxiv_1905_01225.wada_twoClassNumber_of_isTotallyReal`,
  `Papers.arxiv_1905_01225.wada_twoClassNumber_of_isTotallyComplex`: $2$-part specialization of
  Proposition 5.2.
- `Papers.arxiv_1905_01225.two_pow_padicValNat_mul`,
  `Papers.arxiv_1905_01225.two_pow_padicValNat_two_pow`: $2$-part arithmetic helpers.

## Source correspondence

- `main.tex` (`arXiv:1905.01225v4`, Section 5, Proposition 5.2,
  , lines 557–564).
-/

public section

namespace Papers.arxiv_1905_01225

open IntermediateField Module NumberField NumberField.InfinitePlace NumberField.Units
open scoped NumberField

/-- **Wada's class number formula for totally real multiquadratic fields:**
for a totally real Galois multiquadratic number field $M / \mathbb{Q}$ of degree $2^n$ ($n \ge 1$),
$2^{n(2^{n-1} - 1)} h(M) = [E_M : \prod_{F \in \mathcal{Q}(M)} E_F]
\prod_{F \in \mathcal{Q}(M)} h(F)$. -/
theorem wada_classNumber_of_isTotallyReal {M : Type*} [Field M] [NumberField M]
    [IsGalois ℚ M] [IsTotallyReal M] (hexp : Monoid.exponent (M ≃ₐ[ℚ] M) ∣ 2)
    {n : ℕ} (hn : 1 ≤ n) (hdeg : Module.finrank ℚ M = 2 ^ n) :
    2 ^ (n * (2 ^ (n - 1) - 1)) * NumberField.classNumber M =
      TauCeti.Multiquadratic.fullUnitIndex M *
        ∏ F ∈ TauCeti.Multiquadratic.quadraticSubfields ℚ M, NumberField.classNumber F := by
  have h2le : 2 ≤ Module.finrank ℚ M :=
    hdeg ▸ le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hn)
  rw [TauCeti.Multiquadratic.fullUnitIndex_eq_unitIndex_of_isTotallyReal hexp h2le]
  exact TauCeti.Multiquadratic.kuroda_classNumber_of_isTotallyReal hexp hn hdeg

private lemma eq_adjoin_of_finrank_eq_two_of_sq_eq {M : Type*} [Field M] [NumberField M]
    {F : IntermediateField ℚ M} (hF : Module.finrank ℚ F = 2) {x : M} {y : F} {r : ℚ}
    (hx : x ^ 2 = algebraMap ℚ M r) (hy : (y : M) ^ 2 = algebraMap ℚ M r)
    (hr : ¬ IsSquare r) : F = ℚ⟮x⟯ := by
  have hxF : x ∈ F := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans hy.symm) with rfl | rfl
    exacts [y.2, neg_mem y.2]
  exact (IntermediateField.eq_of_le_of_finrank_eq (IntermediateField.adjoin_simple_le_iff.mpr hxF)
    (hF ▸ TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hx hr)).symm

private lemma discr_adjoin_neg_sq {M : Type*} [Field M] [NumberField M] {m : ℤ} (hsf : Squarefree m)
    {x : M} (hx : x ^ 2 = (m : M)) (hm : m < 0) :
    Module.finrank ℚ ℚ⟮x⟯ = 2 ∧
      NumberField.discr ℚ⟮x⟯ = TauCeti.Multiquadratic.fundamentalDiscriminant m := by
  have hxQ : x ^ 2 = algebraMap ℚ M (m : ℚ) := by simpa using hx
  have hnsq : ¬ IsSquare (m : ℚ) := not_isSquare_of_neg (by exact_mod_cast hm)
  exact ⟨TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hxQ hnsq,
    (@NumberField.discr_eq_discr_of_algEquiv _ _ _ _ _ _ AlgEquiv.refl).trans
      (TauCeti.Multiquadratic.discr_adjoin_sq_eq hsf hxQ hnsq)⟩

/-- Specification characterizing quadratic subfields of discriminant $d_0 < 0$ in a Galois
multiquadratic field $M$. -/
abbrev DiscrNegSqSpec (M : Type*) [Field M] [NumberField M] [IsGalois ℚ M]
    (m d₀ : ℤ) (w₀ : ℕ) : Prop :=
  (∀ x : M, x ^ 2 = (m : M) →
    ℚ⟮x⟯ ∈ TauCeti.Multiquadratic.quadraticSubfields ℚ M ∧ NumberField.discr ℚ⟮x⟯ = d₀ ∧
      torsionOrder ℚ⟮x⟯ = w₀ ∧
      ∀ F ∈ TauCeti.Multiquadratic.quadraticSubfields ℚ M, NumberField.discr F = d₀ → F = ℚ⟮x⟯) ∧
  (∀ F ∈ TauCeti.Multiquadratic.quadraticSubfields ℚ M,
    NumberField.discr F = d₀ → ∃ x : M, x ^ 2 = (m : M))

private lemma discr_neg_sq_char_aux {M : Type*} [Field M] [NumberField M] [IsGalois ℚ M]
    {m d₀ : ℤ} {w₀ : ℕ} (hsf : Squarefree m) (hm : m < 0)
    (hfd : TauCeti.Multiquadratic.fundamentalDiscriminant m = d₀)
    (hw : (if d₀ = -4 then 4 else if d₀ = -3 then 6 else 2) = w₀)
    (hex : ∀ F : IntermediateField ℚ M, Module.finrank ℚ F = 2 → NumberField.discr F = d₀ →
      ∃ y : F, (y : M) ^ 2 = (m : M)) : DiscrNegSqSpec M m d₀ w₀ := by
  refine ⟨fun x hx ↦ ?_, fun F hF hd ↦ ?_⟩
  · obtain ⟨hfin, hd0⟩ := discr_adjoin_neg_sq hsf hx hm
    have hdiscr : NumberField.discr ℚ⟮x⟯ = d₀ := hd0.trans hfd
    have htw : torsionOrder ℚ⟮x⟯ = w₀ := by
      rw [TauCeti.NumberField.Units.torsionOrder_eq_of_finrank_eq_two hfin, hdiscr, hw]
    refine ⟨(TauCeti.Multiquadratic.mem_quadraticSubfields_iff _).mpr hfin, hdiscr, htw,
      fun F hFm hd ↦ ?_⟩
    have hF := (TauCeti.Multiquadratic.mem_quadraticSubfields_iff F).mp hFm
    obtain ⟨y, hy⟩ := hex F hF hd
    exact eq_adjoin_of_finrank_eq_two_of_sq_eq (r := (m : ℚ)) hF (by simpa using hx)
      (by simpa using hy) (not_isSquare_of_neg (by exact_mod_cast hm))
  · obtain ⟨y, hy⟩ := hex F ((TauCeti.Multiquadratic.mem_quadraticSubfields_iff F).mp hF) hd
    exact ⟨(y : M), hy⟩

private lemma discr_eq_neg_four_char {M : Type*} [Field M] [NumberField M] [IsGalois ℚ M] :
    DiscrNegSqSpec M (-1) (-4) 4 := by
  simpa using discr_neg_sq_char_aux (M := M) (m := -1) (d₀ := -4) (w₀ := 4) squarefree_one.neg
    (by omega) (TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one (by omega)) rfl
    fun F hF hd ↦ by
      obtain ⟨ζ, hζ⟩ := TauCeti.NumberField.Units.exists_isPrimitiveRoot_torsionOrder (K := F)
      rw [TauCeti.NumberField.Units.torsionOrder_eq_of_finrank_eq_two hF, hd] at hζ
      have hy := (hζ.pow (by norm_num) (a := 2) (b := 2) (by norm_num)).eq_neg_one_of_two_right
      exact ⟨(ζ : F), by simpa using congrArg F.val hy⟩

/-- Characterization of quadratic subfields of discriminant $-3$ inside a Galois number field $M$.
-/
theorem discr_eq_neg_three_char {M : Type*} [Field M] [NumberField M] [IsGalois ℚ M] :
    DiscrNegSqSpec M (-3) (-3) 6 := by
  simpa using discr_neg_sq_char_aux (M := M) (m := -3) (d₀ := -3) (w₀ := 6)
    Int.prime_three.squarefree.neg (by omega)
    (TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_eq_one (by omega)) rfl
    fun F hF hd ↦ by
      obtain ⟨ζ, hζ⟩ := TauCeti.NumberField.Units.exists_isPrimitiveRoot_torsionOrder (K := F)
      rw [TauCeti.NumberField.Units.torsionOrder_eq_of_finrank_eq_two hF, hd] at hζ
      have hcyc := TauCeti.isPrimitiveRoot_six_iff.mp (by simpa using hζ)
      have hy : (2 * (ζ : F) - 1) ^ 2 = -3 := by linear_combination 4 * hcyc
      exact ⟨2 * (ζ : F) - 1, by
        simpa [← map_pow] using (congrArg F.val.toRingHom hy).trans (by norm_num; rfl)⟩

private lemma prod_torsionOrder_filter_discr_neg {M : Type*} [Field M] [NumberField M]
    [IsGalois ℚ M] [IsTotallyComplex M] (hexp : Monoid.exponent (M ≃ₐ[ℚ] M) ∣ 2)
    {n : ℕ} (hn : 1 ≤ n) (hdeg : Module.finrank ℚ M = 2 ^ n) :
    (∏ F ∈ (TauCeti.Multiquadratic.quadraticSubfields ℚ M).filter
        (fun F : IntermediateField ℚ M ↦ NumberField.discr F < 0), torsionOrder F) =
      2 ^ (2 ^ (n - 1)) *
        (@ite ℕ (∃ x : M, x ^ 2 = (-1 : ℤ)) (Classical.propDecidable _) 2 1) *
        (@ite ℕ (∃ x : M, x ^ 2 = (-3 : ℤ)) (Classical.propDecidable _) 3 1) := by
  classical
  set S_neg := (TauCeti.Multiquadratic.quadraticSubfields ℚ M).filter
    (fun F : IntermediateField ℚ M ↦ NumberField.discr F < 0)
  have h2pow : 2 ^ n = 2 * 2 ^ (n - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have hcard : S_neg.card = 2 ^ (n - 1) := by
    have h := TauCeti.Multiquadratic.two_mul_card_filter_discr_neg_eq_finrank hexp
    change 2 * S_neg.card = Module.finrank ℚ M at h; omega
  have hterm : ∀ F ∈ S_neg, torsionOrder F = 2 * (if NumberField.discr F = -4 then 2 else 1) *
      (if NumberField.discr F = -3 then 3 else 1) := fun F hF ↦ by
    rw [TauCeti.NumberField.Units.torsionOrder_eq_of_finrank_eq_two
      ((TauCeti.Multiquadratic.mem_quadraticSubfields_iff F).mp (Finset.mem_filter.mp hF).1)]
    split_ifs <;> omega
  have hfac : ∀ {m d₀ : ℤ} {c w₀ : ℕ}, d₀ < 0 → DiscrNegSqSpec M m d₀ w₀ →
      (∏ F ∈ S_neg, if NumberField.discr F = d₀ then c else 1) =
        if ∃ x : M, x ^ 2 = (m : M) then c else 1 := fun {m d₀ c w₀} hd0 hc ↦ by
    by_cases h : ∃ x : M, x ^ 2 = (m : M)
    · obtain ⟨x, hx⟩ := h; obtain ⟨hmem, hd, _, hunq⟩ := hc.1 x hx
      rw [ite_eq_left ⟨x, hx⟩, Finset.prod_eq_single ℚ⟮x⟯
        (fun F hFS hne ↦ ite_eq_right fun hdF ↦ hne (hunq F (Finset.mem_filter.mp hFS).1 hdF))
        (fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨hmem, hd.trans_lt hd0⟩) hnot), ite_eq_left hd]
    · rw [ite_eq_right h]
      exact Finset.prod_eq_one fun F hFS ↦ ite_eq_right fun hd ↦
        h (hc.2 F (Finset.mem_filter.mp hFS).1 hd)
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, hcard, hfac (by omega) discr_eq_neg_four_char,
    hfac (by omega) discr_eq_neg_three_char]

private lemma card_subfieldUnitSubgroup_inf_torsion {M : Type*} [Field M] [NumberField M]
    [IsGalois ℚ M] [IsTotallyComplex M] (hexp : Monoid.exponent (M ≃ₐ[ℚ] M) ∣ 2) :
    Nat.card ↥(TauCeti.Multiquadratic.subfieldUnitSubgroup M ⊓ NumberField.Units.torsion M) =
      2 * (@ite ℕ (∃ x : M, x ^ 2 = (-1 : ℤ)) (Classical.propDecidable _) 2 1) *
        (@ite ℕ (∃ x : M, x ^ 2 = (-3 : ℤ)) (Classical.propDecidable _) 3 1) := by
  generalize hc1 : (@ite ℕ (∃ x : M, x ^ 2 = (-1 : ℤ)) (Classical.propDecidable _) 2 1) = c1
  generalize hc3 : (@ite ℕ (∃ x : M, x ^ 2 = (-3 : ℤ)) (Classical.propDecidable _) 3 1) = c3
  have hc1_cases : c1 = 1 ∨ c1 = 2 := by subst hc1; split_ifs <;> omega
  have hc3_cases : c3 = 1 ∨ c3 = 3 := by subst hc3; split_ifs <;> omega
  set m : ℕ := 2 * c1 * c3
  have hm_pos : 0 < m := by
    rcases hc1_cases with rfl | rfl <;> rcases hc3_cases with rfl | rfl <;> norm_num [m]
  have hm_even : Even m := ⟨c1 * c3, by ring⟩
  let φ : M →+* ℂ := Classical.choice (inferInstance : Nonempty (M →+* ℂ))
  let coeC : (𝓞 M)ˣ →* ℂˣ := Units.map (φ.comp (algebraMap (𝓞 M) M)).toMonoidHom
  let P : Subgroup (𝓞 M)ˣ :=
    { carrier := {u | ∃ r : ℝ, 0 < r ∧ (coeC (u ^ m) : ℂ) = (r : ℂ)}
      one_mem' := ⟨1, one_pos, by simp only [one_pow, map_one, Units.val_one, Complex.ofReal_one]⟩
      mul_mem' := fun ⟨ra, hra, ha⟩ ⟨rb, hrb, hb⟩ ↦ ⟨ra * rb, mul_pos hra hrb, by
        rw [mul_pow, map_mul, Units.val_mul, ha, hb, Complex.ofReal_mul]⟩
      inv_mem' := fun ⟨ra, hra, ha⟩ ↦ ⟨ra⁻¹, inv_pos.mpr hra, by
        rw [inv_pow, map_inv, Units.val_inv_eq_inv_val, ha, Complex.ofReal_inv]⟩ }
  have hsub_le_P : TauCeti.Multiquadratic.subfieldUnitSubgroup M ≤ P := by
    rw [TauCeti.Multiquadratic.subfieldUnitSubgroup_def]
    refine iSup₂_le fun F hF ↦ ?_
    have hF_deg := (TauCeti.Multiquadratic.mem_quadraticSubfields_iff F).mp hF
    rintro _ ⟨v, rfl⟩
    by_cases hpos : 0 < NumberField.discr F
    · have : IsTotallyReal F :=
        (TauCeti.Multiquadratic.discr_pos_iff_isTotallyReal_of_finrank_eq_two hF_deg).mp hpos
      let ψ : F →+* ℂ := φ.comp F.val.toRingHom
      have hreal := InfinitePlace.isReal_mk_iff.mp (IsTotallyReal.isReal (InfinitePlace.mk ψ))
      have him0 : (ψ (v : F)).im = 0 := Complex.conj_eq_iff_im.mp
        (congrFun (congrArg DFunLike.coe (ComplexEmbedding.isReal_iff.mp hreal)) (v : F))
      have hv_re : ψ (v : F) = ((ψ (v : F)).re : ℂ) :=
        (Complex.re_add_im _).symm.trans (by simp [him0])
      have hv_ne : ψ (v : F) ≠ 0 := (map_ne_zero_iff ψ ψ.injective).mpr
        (Units.ne_zero (Units.map (algebraMap (𝓞 F) F).toMonoidHom v))
      have hre_ne : (ψ (v : F)).re ≠ 0 := fun h0 ↦ hv_ne (by rw [hv_re, h0, Complex.ofReal_zero])
      obtain ⟨k, hk⟩ := hm_even
      refine ⟨((ψ (v : F)).re) ^ m, by
        rw [hk, ← two_mul, pow_mul]; exact pow_pos (sq_pos_of_ne_zero hre_ne) k, ?_⟩
      change φ (((TauCeti.Multiquadratic.subfieldUnitHom F v ^ m : (𝓞 M)ˣ) : M)) = _
      rw [NumberField.Units.coe_pow, TauCeti.Multiquadratic.coe_subfieldUnitHom, map_pow]
      exact (Complex.ofReal_pow _ m).symm ▸ congrArg (· ^ m) hv_re
    · have hneg : NumberField.discr F < 0 := by have := NumberField.discr_ne_zero F; omega
      have : IsTotallyComplex F :=
        (TauCeti.Multiquadratic.discr_neg_iff_isTotallyComplex_of_finrank_eq_two hF_deg).mp hneg
      have hv_tor : v ∈ NumberField.Units.torsion F := by
        rw [TauCeti.NumberField.Units.torsion_eq_top_of_isTotallyComplex hF_deg]; trivial
      have hdvd_m : torsionOrder F ∣ m := by
        rw [TauCeti.NumberField.Units.torsionOrder_eq_of_finrank_eq_two hF_deg]
        split_ifs with h4 h3
        · exact ⟨c3, by rw [show m = 2 * c1 * c3 from rfl, ← hc1,
            ite_eq_left (by simpa using discr_eq_neg_four_char.2 F hF h4)]⟩
        · exact ⟨c1, by rw [show m = 2 * c1 * c3 from rfl, ← hc3,
            ite_eq_left (by simpa using discr_eq_neg_three_char.2 F hF h3)]; ring⟩
        · exact dvd_mul_of_dvd_left (dvd_mul_right 2 c1) c3
      obtain ⟨q, hq⟩ := hdvd_m
      have hvm : v ^ m = 1 := by rw [hq, pow_mul, pow_torsionOrder_eq_one F hv_tor, one_pow]
      exact ⟨1, one_pos, by
        rw [← map_pow, hvm, map_one, map_one, Units.val_one, Complex.ofReal_one]⟩
  set W := TauCeti.Multiquadratic.subfieldUnitSubgroup M ⊓ NumberField.Units.torsion M
  have hcoeC_inj : Function.Injective coeC := fun a b hab ↦
    NumberField.Units.coe_injective M <| φ.injective <| congrArg Units.val hab
  have hexp_W : ∀ w : W, (w.1 : (𝓞 M)ˣ) ^ m = 1 := fun ⟨u, hu_sub, hu_tor⟩ ↦ by
    obtain ⟨r, hr_pos, hr_eq⟩ := hsub_le_P hu_sub
    obtain ⟨k, hk_pos, hk1⟩ := isOfFinOrder_iff_pow_eq_one.mp hu_tor
    have hrk : r ^ k = 1 := Complex.ofReal_injective <| by
      rw [Complex.ofReal_pow, ← hr_eq, ← Units.val_pow_eq_pow_val, ← map_pow, ← pow_mul,
        mul_comm, pow_mul, hk1, one_pow, map_one, Units.val_one, Complex.ofReal_one]
    rw [(pow_eq_one_iff_of_nonneg hr_pos.le hk_pos.ne').mp hrk, Complex.ofReal_one] at hr_eq
    exact hcoeC_inj (Units.ext (hr_eq.trans (by rw [map_one, Units.val_one])))
  have hle_m : Nat.card W ≤ m := by
    have : NeZero m := ⟨hm_pos.ne'⟩
    let toRoots : W → rootsOfUnity m ℂ := fun w ↦
      ⟨coeC w.1, (mem_rootsOfUnity m _).mpr (by rw [← map_pow, hexp_W w, map_one])⟩
    exact (Complex.isPrimitiveRoot_exp m hm_pos.ne').card_rootsOfUnity ▸
      Nat.card_le_card_of_injective toRoots fun a b hab ↦
        Subtype.ext (hcoeC_inj (Subtype.ext_iff.mp hab))
  have hsub_inj : ∀ {F : IntermediateField ℚ M},
      F ∈ TauCeti.Multiquadratic.quadraticSubfields ℚ M → torsionOrder F ∣ Nat.card W :=
    fun {F} hF ↦ by
      let f : NumberField.Units.torsion F →* W :=
        { toFun := fun u ↦ ⟨TauCeti.Multiquadratic.subfieldUnitHom F u.1,
            TauCeti.Multiquadratic.subfieldUnitHom_mem_subfieldUnitSubgroup hF u.1,
            MonoidHom.isOfFinOrder _ u.2⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _) }
      exact Subgroup.card_dvd_of_injective f fun _ _ hab ↦
        Subtype.ext (TauCeti.Multiquadratic.subfieldUnitHom_injective F (congrArg Subtype.val hab))
  have hdvd_2c1 : 2 * c1 ∣ Nat.card W := by
    by_cases h1 : ∃ x : M, x ^ 2 = (-1 : ℤ)
    · obtain ⟨x, hx⟩ := h1
      obtain ⟨hmem, _, hw4, -⟩ := discr_eq_neg_four_char.1 x (by simpa using hx)
      rw [← hc1, ite_eq_left ⟨x, hx⟩]; simpa [hw4] using hsub_inj hmem
    · rw [← hc1, ite_eq_right h1, mul_one]
      obtain ⟨F₀, hF₀, _⟩ :=
        (TauCeti.Multiquadratic.isTotallyComplex_iff_exists_discr_neg hexp).mp inferInstance
      exact dvd_trans (even_iff_two_dvd.mp (even_torsionOrder F₀)) (hsub_inj hF₀)
  have hdvd_c3 : c3 ∣ Nat.card W := by
    by_cases h3 : ∃ x : M, x ^ 2 = (-3 : ℤ)
    · obtain ⟨x, hx⟩ := h3
      obtain ⟨hmem, _, hw6, -⟩ := discr_eq_neg_three_char.1 x (by simpa using hx)
      rw [← hc3, ite_eq_left ⟨x, hx⟩]
      exact dvd_trans (by norm_num : 3 ∣ 6) (hw6 ▸ hsub_inj hmem)
    · rw [← hc3, ite_eq_right h3]; exact one_dvd _
  have hcop : Nat.Coprime (2 * c1) c3 := by
    rcases hc1_cases with rfl | rfl <;> rcases hc3_cases with rfl | rfl <;> decide
  have _ : Finite W := Finite.of_injective
    (fun w : W ↦ (⟨w.1, w.2.2⟩ : NumberField.Units.torsion M))
    (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : NumberField.Units.torsion M → _) h))
  exact Nat.le_antisymm hle_m
    (Nat.le_of_dvd Nat.card_pos (hcop.mul_dvd_of_dvd_of_dvd hdvd_2c1 hdvd_c3))

/-- **Wada's class number formula for imaginary multiquadratic fields:**
for a totally complex Galois multiquadratic number field $M / \mathbb{Q}$ of degree $2^n$
($n \ge 1$), $2^{(n - 1)(2^{n - 2} - 1) + 2^{n - 1} - 1} h(M) =
[E_M : \prod_{F \in \mathcal{Q}(M)} E_F] \prod_{F \in \mathcal{Q}(M)} h(F)$. -/
theorem wada_classNumber_of_isTotallyComplex {M : Type*} [Field M] [NumberField M]
    [IsGalois ℚ M] [IsTotallyComplex M] (hexp : Monoid.exponent (M ≃ₐ[ℚ] M) ∣ 2)
    {n : ℕ} (hn : 1 ≤ n) (hdeg : Module.finrank ℚ M = 2 ^ n) :
    2 ^ ((n - 1) * (2 ^ (n - 2) - 1) + 2 ^ (n - 1) - 1) * NumberField.classNumber M =
      TauCeti.Multiquadratic.fullUnitIndex M *
        ∏ F ∈ TauCeti.Multiquadratic.quadraticSubfields ℚ M, NumberField.classNumber F := by
  classical
  have hkuroda := TauCeti.Multiquadratic.kuroda_classNumber_of_isTotallyComplex hexp hn hdeg
  rw [prod_torsionOrder_filter_discr_neg hexp hn hdeg] at hkuroda
  set W := TauCeti.Multiquadratic.subfieldUnitSubgroup M ⊓ NumberField.Units.torsion M
  have hcardW := card_subfieldUnitSubgroup_inf_torsion (M := M) hexp
  have hW_pos : 0 < Nat.card W := by rw [hcardW]; split_ifs <;> omega
  have hpow : 2 ^ (2 ^ (n - 1)) = 2 ^ (2 ^ (n - 1) - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))]
  rw [show 2 ^ (2 ^ (n - 1)) * (if ∃ x : M, x ^ 2 = (-1 : ℤ) then 2 else 1) *
      (if ∃ x : M, x ^ 2 = (-3 : ℤ) then 3 else 1) = 2 ^ (2 ^ (n - 1) - 1) * Nat.card W by
    rw [hcardW, hpow]; ring] at hkuroda
  have hfull_mul : TauCeti.Multiquadratic.fullUnitIndex M * Nat.card W =
      TauCeti.Multiquadratic.unitIndex M * torsionOrder M := by
    have hrel := Subgroup.relIndex_mul_card W (NumberField.Units.torsion M)
    rw [inf_of_le_left inf_le_right] at hrel
    rw [TauCeti.Multiquadratic.fullUnitIndex_eq_unitIndex_mul_relIndex M, mul_assoc, hrel]; rfl
  have hexp_add : (n - 1) * (2 ^ (n - 2) - 1) + (2 ^ (n - 1) - 1) =
      (n - 1) * (2 ^ (n - 2) - 1) + 2 ^ (n - 1) - 1 := by
    have := Nat.one_le_pow (n - 1) 2 (by omega); omega
  refine Nat.eq_of_mul_eq_mul_right hW_pos ?_
  calc
    2 ^ ((n - 1) * (2 ^ (n - 2) - 1) + 2 ^ (n - 1) - 1) * NumberField.classNumber M * Nat.card W
        = 2 ^ ((n - 1) * (2 ^ (n - 2) - 1)) * (2 ^ (2 ^ (n - 1) - 1) * Nat.card W) *
            NumberField.classNumber M := by rw [← hexp_add, pow_add]; ring
    _ = torsionOrder M * TauCeti.Multiquadratic.unitIndex M *
          ∏ F ∈ TauCeti.Multiquadratic.quadraticSubfields ℚ M, NumberField.classNumber F := hkuroda
    _ = TauCeti.Multiquadratic.fullUnitIndex M *
          (∏ F ∈ TauCeti.Multiquadratic.quadraticSubfields ℚ M, NumberField.classNumber F) *
          Nat.card W := by rw [mul_comm (torsionOrder M), ← hfull_mul]; ring

/-- Multiplicativity of $2^{\nu_2(\cdot)}$ on nonzero naturals. -/
theorem two_pow_padicValNat_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    2 ^ padicValNat 2 (a * b) = 2 ^ padicValNat 2 a * 2 ^ padicValNat 2 b := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.padicValNat_def, Nat.multiplicity_mul ha hb, pow_add,
    ← Nat.padicValNat_def, ← Nat.padicValNat_def]

/-- Exact evaluation $2^{\nu_2(2^v)} = 2^v$. -/
theorem two_pow_padicValNat_two_pow (v : ℕ) : 2 ^ padicValNat 2 (2 ^ v) = 2 ^ v := by
  rw [Nat.padicValNat_def, multiplicity_pow_self two_ne_zero Nat.prime_two.not_isUnit]

/-- In any Galois multiquadratic number field $M / \mathbb{Q}$ of degree $2^n$ ($n \ge 1$), the
full subfield unit index `fullUnitIndex M` is a power of $2$. -/
theorem fullUnitIndex_eq_two_pow_padicValNat {M : Type*} [Field M] [NumberField M]
    [IsGalois ℚ M] (hexp : Monoid.exponent (M ≃ₐ[ℚ] M) ∣ 2) {n : ℕ} (hn : 1 ≤ n)
    (hdeg : Module.finrank ℚ M = 2 ^ n) :
    2 ^ padicValNat 2 (TauCeti.Multiquadratic.fullUnitIndex M) =
      TauCeti.Multiquadratic.fullUnitIndex M := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Q := (𝓞 M)ˣ ⧸ TauCeti.Multiquadratic.subfieldUnitSubgroup M
  have hcardQ : Nat.card Q = TauCeti.Multiquadratic.fullUnitIndex M :=
    (Subgroup.index_eq_card _).symm
  have _ : Finite Q :=
    Nat.finite_of_card_ne_zero (hcardQ.symm ▸ (TauCeti.Multiquadratic.fullUnitIndex_pos hexp).ne')
  have hP : IsPGroup 2 Q := isPGroup_iff_pow_pow_eq_one.mpr fun q ↦ by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective _ q
    refine ⟨n - 1, ?_⟩
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact TauCeti.Multiquadratic.pow_mem_subfieldUnitSubgroup hexp hn hdeg u
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP
  rw [hcardQ] at hk; rw [hk]; exact two_pow_padicValNat_two_pow k

private lemma two_pow_padicValNat_wada_aux {M : Type*} [Field M] [NumberField M] [IsGalois ℚ M]
    (hexp : Monoid.exponent (M ≃ₐ[ℚ] M) ∣ 2) {n v : ℕ} (hn : 1 ≤ n)
    (hdeg : Module.finrank ℚ M = 2 ^ n)
    (hw : 2 ^ v * NumberField.classNumber M =
      TauCeti.Multiquadratic.fullUnitIndex M *
        ∏ F ∈ TauCeti.Multiquadratic.quadraticSubfields ℚ M, NumberField.classNumber F) :
    2 ^ v * twoClassNumber M =
      TauCeti.Multiquadratic.fullUnitIndex M *
        ∏ F ∈ TauCeti.Multiquadratic.quadraticSubfields ℚ M, twoClassNumber F := by
  classical
  have hprod : 2 ^ padicValNat 2
      (∏ F ∈ TauCeti.Multiquadratic.quadraticSubfields ℚ M, NumberField.classNumber F) =
      ∏ F ∈ TauCeti.Multiquadratic.quadraticSubfields ℚ M, twoClassNumber F := by
    induction (TauCeti.Multiquadratic.quadraticSubfields ℚ M) using Finset.induction_on with
    | empty => simp [Nat.padicValNat_def]
    | @insert b t hb ih =>
      have ht := (Finset.prod_pos (s := t) fun a _ ↦ classNumber_pos a).ne'
      rw [Finset.prod_insert hb, Finset.prod_insert hb,
        two_pow_padicValNat_mul (classNumber_pos b).ne' ht, ← twoClassNumber_def, ih]
  have hQ_ne := (TauCeti.Multiquadratic.fullUnitIndex_pos hexp).ne'
  have hP_ne := (Finset.prod_pos (s := TauCeti.Multiquadratic.quadraticSubfields ℚ M)
    fun F _ ↦ classNumber_pos F).ne'
  have h1 := congrArg (fun x ↦ 2 ^ padicValNat 2 x) hw
  rwa [two_pow_padicValNat_mul (by positivity) (classNumber_pos M).ne',
    two_pow_padicValNat_two_pow, ← twoClassNumber_def, two_pow_padicValNat_mul hQ_ne hP_ne,
    fullUnitIndex_eq_two_pow_padicValNat hexp hn hdeg, hprod] at h1

/-- **$2$-part of Wada's class number formula for totally real multiquadratic fields:**
$2^{n(2^{n-1} - 1)} h_2(M) = [E_M : \prod_{F \in \mathcal{Q}(M)} E_F]
\prod_{F \in \mathcal{Q}(M)} h_2(F)$. -/
theorem wada_twoClassNumber_of_isTotallyReal {M : Type*} [Field M] [NumberField M]
    [IsGalois ℚ M] [IsTotallyReal M] (hexp : Monoid.exponent (M ≃ₐ[ℚ] M) ∣ 2)
    {n : ℕ} (hn : 1 ≤ n) (hdeg : Module.finrank ℚ M = 2 ^ n) :
    2 ^ (n * (2 ^ (n - 1) - 1)) * twoClassNumber M =
      TauCeti.Multiquadratic.fullUnitIndex M *
        ∏ F ∈ TauCeti.Multiquadratic.quadraticSubfields ℚ M, twoClassNumber F :=
  two_pow_padicValNat_wada_aux hexp hn hdeg (wada_classNumber_of_isTotallyReal hexp hn hdeg)

/-- **$2$-part of Wada's class number formula for imaginary multiquadratic fields:**
$2^{(n - 1)(2^{n - 2} - 1) + 2^{n - 1} - 1} h_2(M) = [E_M : \prod_{F \in \mathcal{Q}(M)} E_F]
\prod_{F \in \mathcal{Q}(M)} h_2(F)$. -/
theorem wada_twoClassNumber_of_isTotallyComplex {M : Type*} [Field M] [NumberField M]
    [IsGalois ℚ M] [IsTotallyComplex M] (hexp : Monoid.exponent (M ≃ₐ[ℚ] M) ∣ 2)
    {n : ℕ} (hn : 1 ≤ n) (hdeg : Module.finrank ℚ M = 2 ^ n) :
    2 ^ ((n - 1) * (2 ^ (n - 2) - 1) + 2 ^ (n - 1) - 1) * twoClassNumber M =
      TauCeti.Multiquadratic.fullUnitIndex M *
        ∏ F ∈ TauCeti.Multiquadratic.quadraticSubfields ℚ M, twoClassNumber F :=
  two_pow_padicValNat_wada_aux hexp hn hdeg (wada_classNumber_of_isTotallyComplex hexp hn hdeg)

end Papers.arxiv_1905_01225
