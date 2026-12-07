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

import PaperLib.NumberTheory.Multiquadratic.KurodaFormula.RealExamples
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.IntegralDomain
import Papers.arxiv_1905_01225.UnitGroup
import TauCeti.NumberTheory.Multiquadratic.Quadratic.GenusCharacter.PrincipalGenus
import TauCeti.NumberTheory.Multiquadratic.Quadratic.TwoRank
import TauCeti.NumberTheory.NumberField.ClassNumber.SmallDiscriminant
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.Norm
import TauCeti.NumberTheory.NumberField.Quadratic.Splitting
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt2.Ramification

/-!
# Classical $2$-Class Number Formulas of Brown (1972) and Scholz (1935) for $p \equiv 1 \pmod 8$

Formalizes the two classical $2$-class number theorems for imaginary quadratic fields associated to
a rational prime $p \equiv 1 \pmod 8$, cited in the proof of Proposition 5.8 of
Azizi–Chems-Eddin–Zekhnini (`arXiv:1905.01225v4`, Section 5.3):

1. **Brown (1972, Theorems 1–2):** $4 \mid h_2(\mathbb{Q}(\sqrt{-p}))$, and
   $h_2(\mathbb{Q}(\sqrt{-p})) = 4 \iff \left(\frac{2}{p}\right)_4 \ne \left(\frac{p}{2}\right)_4$
   (with $8 \mid h_2(\mathbb{Q}(\sqrt{-p}))$ when equality holds).
2. **Scholz (1935):** $4 \mid h_2(\mathbb{Q}(\sqrt{-2p}))$, and
   $h_2(\mathbb{Q}(\sqrt{-2p})) = 4 \iff \left(\frac{2}{p}\right)_4 = -1$
   (with $8 \mid h_2(\mathbb{Q}(\sqrt{-2p}))$ when $\left(\frac{2}{p}\right)_4 = 1$).

The proofs construct norm representations $p = 2e^2 - c^2$ and $p = e^2 - 2f^2$ from the principal
ideal ring $\mathcal{O}_{\mathbb{Q}(\sqrt{2})} = \mathbb{Z}[\sqrt{2}]$, factor the principal ideals
$(c + \sqrt{-p}) = \mathfrak{p}_2 \mathfrak{a}^2$ and
$(2f + \sqrt{-2p}) = \mathfrak{p}_2 \mathfrak{b}^2$ to exhibit ideal classes of order $4$ with odd
norm $e$, apply the principal genus theorem on the cyclic $2$-class group, and evaluate
$\left(\frac{e}{p}\right)$ via Euler's criterion and Jacobi quadratic reciprocity.

## Main declarations

- `Papers.arxiv_1905_01225.exists_two_mul_sq_sub_sq_eq_prime`,
  `Papers.arxiv_1905_01225.exists_sq_sub_two_mul_sq_eq_prime`:
  representations $p = 2e^2 - c^2$ and $p = e^2 - 2f^2$ for primes $p \equiv 1 \pmod 8$.
- `Papers.arxiv_1905_01225.twoRank_neg_prime_mod_eight_eq_one`,
  `Papers.arxiv_1905_01225.four_dvd_twoClassNumber_neg_prime_mod_eight_eq_one`,
  `Papers.arxiv_1905_01225.twoClassNumber_neg_prime_mod_eight_eq_one_eq_four_iff`,
  `Papers.arxiv_1905_01225.eight_dvd_twoClassNumber_neg_prime_mod_eight_eq_one_iff`,
  `Papers.arxiv_1905_01225.eight_dvd_twoClassNumber_neg_prime_mod_eight_eq_one_of_eq`:
  Brown's $2$-rank and $2$-class number criteria for $\mathbb{Q}(\sqrt{-p})$.
- `Papers.arxiv_1905_01225.twoRank_neg_two_mul_prime_mod_eight_eq_one`,
  `Papers.arxiv_1905_01225.four_dvd_twoClassNumber_neg_two_mul_prime_mod_eight_eq_one`,
  `Papers.arxiv_1905_01225.twoClassNumber_neg_two_mul_prime_mod_eight_eq_one_eq_four_iff`,
  `Papers.arxiv_1905_01225.eight_dvd_twoClassNumber_neg_two_mul_prime_mod_eight_eq_one_iff`,
  `Papers.arxiv_1905_01225.eight_dvd_twoClassNumber_neg_two_mul_prime_mod_eight_eq_one_of_eq_one`:
  Scholz's $2$-rank and $2$-class number criteria for $\mathbb{Q}(\sqrt{-2p})$.

## Source correspondence

- `main.tex` (`arXiv:1905.01225v4`, Section 5.3, proof of
  Proposition 5.8, lines 708–722):
  - Brown (`\cite[Theorems 1, 2]{ezrabrown}`, lines 708–712):
    `four_dvd_twoClassNumber_neg_prime_mod_eight_eq_one`,
    `twoClassNumber_neg_prime_mod_eight_eq_one_eq_four_iff`,
    `eight_dvd_twoClassNumber_neg_prime_mod_eight_eq_one_iff`,
    `eight_dvd_twoClassNumber_neg_prime_mod_eight_eq_one_of_eq`.
  - Scholz (`\cite{Scholz1935}`, line 721):
    `four_dvd_twoClassNumber_neg_two_mul_prime_mod_eight_eq_one`,
    `twoClassNumber_neg_two_mul_prime_mod_eight_eq_one_eq_four_iff`,
    `eight_dvd_twoClassNumber_neg_two_mul_prime_mod_eight_eq_one_iff`,
    `eight_dvd_twoClassNumber_neg_two_mul_prime_mod_eight_eq_one_of_eq_one`.
-/

public section

namespace Papers.arxiv_1905_01225

open IntermediateField Module NumberField NumberField.InfinitePlace Polynomial
open TauCeti.Multiquadratic
open scoped NumberField nonZeroDivisors

/-! ### 1. Quadratic subfield setup, narrow-to-wide equivalence, and cyclic $2$-class groups -/

private lemma prime_ge_seventeen_of_mod_eight_eq_one {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1) :
    17 ≤ p := by
  by_contra hlt
  have hcases : p = 1 ∨ p = 9 := by have := hp.two_le; omega
  rcases hcases with rfl | rfl
  · exact hp.ne_one rfl
  · exact absurd hp (by decide)

private lemma odd_sq_emod_eight {n : ℕ} (hn : Odd n) : ((n : ℤ) ^ 2) % 8 = 1 := by
  obtain ⟨k, rfl⟩ := hn
  have hk2 : ((k : ℤ) * ((k : ℤ) + 1)) % 2 = 0 := by
    rcases Int.even_or_odd (k : ℤ) with ⟨r, hr⟩ | ⟨r, hr⟩ <;> rw [hr] <;> ring_nf <;> omega
  push_cast
  rw [show (2 * (k : ℤ) + 1) ^ 2 = 4 * ((k : ℤ) * ((k : ℤ) + 1)) + 1 by ring]
  omega

private lemma quadraticSubfield_setup {m : ℤ} (hsf : Squarefree m) (hm1 : m ≠ 1) :
    Module.finrank ℚ (quadraticSubfield m) = 2 ∧
      ∃ θ : 𝓞 (quadraticSubfield m),
        minpoly ℤ θ = X ^ 2 - C m ∧
          Algebra.adjoin ℚ {(θ : quadraticSubfield m)} = ⊤ := by
  have hnsq : ¬ IsSquare ((m : ℤ) : ℚ) :=
    not_isSquare_intCast_of_squarefree_of_ne_one hsf hm1
  let r : quadraticSubfield m :=
    ⟨csqrtInt m, IntermediateField.mem_adjoin_simple_self ℚ (csqrtInt m)⟩
  have hr_int : r ^ 2 = algebraMap ℤ (quadraticSubfield m) m :=
    Subtype.ext (by simp [r, csqrtInt_sq])
  have hr_rat : r ^ 2 = algebraMap ℚ (quadraticSubfield m) (m : ℚ) := by
    rw [hr_int, IsScalarTower.algebraMap_apply ℤ ℚ (quadraticSubfield m)]; simp
  have htop : IntermediateField.adjoin ℚ ({r} : Set (quadraticSubfield m)) = ⊤ := by
    apply IntermediateField.map_injective (quadraticSubfield m).val
    have hmap : (⊤ : IntermediateField ℚ (quadraticSubfield m)).map (quadraticSubfield m).val =
        quadraticSubfield m := by
      ext z; simp [IntermediateField.mem_map]
    rw [IntermediateField.adjoin_map, Set.image_singleton, hmap]; rfl
  have hfin : Module.finrank ℚ (quadraticSubfield m) = 2 := by
    rw [← IntermediateField.finrank_top', ← htop]
    exact TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hr_rat hnsq
  exact ⟨hfin, NumberField.integralSqrt hr_int, NumberField.minpoly_integralSqrt hr_int hnsq,
    TauCeti.Multiquadratic.adjoin_integralSqrt_eq_top hfin hr_int hnsq⟩

private lemma isTotallyComplex_quadraticSubfield_of_neg {m : ℤ} (hm : m < 0) :
    IsTotallyComplex (quadraticSubfield m) :=
  NumberField.isTotallyComplex_of_sq_ratCast_of_neg
    (x := (⟨csqrtInt m, IntermediateField.mem_adjoin_simple_self ℚ (csqrtInt m)⟩ :
      quadraticSubfield m))
    (r := (m : ℚ)) (Subtype.ext (by simp [csqrtInt_sq])) (by exact_mod_cast hm)

private lemma isSquare_mk0_iff_narrow_of_isTotallyComplex {F : Type*} [Field F] [NumberField F]
    [IsTotallyComplex F] (I : (Ideal (𝓞 F))⁰) :
    IsSquare (ClassGroup.mk0 I) ↔ IsSquare (NarrowClassGroup.mk0 I) := by
  have hker : MonoidHom.ker (NarrowClassGroup.toClassGroup (K := F)) = ⊥ := by
    rw [NarrowClassGroup.toClassGroup_ker, eq_bot_iff]
    rintro _ ⟨x, rfl⟩
    exact NarrowClassGroup.mkPrincipal_eq_one_of_isTotallyPositive
      (NumberField.isTotallyPositive_iff.mpr fun w hw ↦
        (NumberField.not_isReal_of_isTotallyComplex w hw).elim)
  let e : NarrowClassGroup F ≃* ClassGroup (𝓞 F) :=
    MulEquiv.ofBijective (NarrowClassGroup.toClassGroup (K := F))
      ⟨(MonoidHom.ker_eq_bot_iff _).mp hker, NarrowClassGroup.toClassGroup_surjective⟩
  have hmap : e (NarrowClassGroup.mk0 I) = ClassGroup.mk0 I :=
    NarrowClassGroup.toClassGroup_mk0 I
  rw [← hmap]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨e.symm c, e.injective (by rw [map_mul, e.apply_symm_apply, hc])⟩,
    fun ⟨a, ha⟩ ↦ ⟨e a, by rw [ha, map_mul]⟩⟩

private lemma isSquare_narrow_iff_char_at_second {F : Type*} [Field F] [NumberField F]
    {θ : 𝓞 F} {d P₀ Q₀ : ℤ} (hne : P₀ ≠ Q₀)
    (hs : ∀ P ∈ ({P₀, Q₀} : Finset ℤ), IsPrimeDiscriminant P)
    (heven : ∀ P ∈ ({P₀, Q₀} : Finset ℤ), ∀ P' ∈ ({P₀, Q₀} : Finset ℤ),
      IsEvenPrimeDiscriminant P → IsEvenPrimeDiscriminant P' → P = P')
    (hprod : ∏ P ∈ ({P₀, Q₀} : Finset ℤ), P = fundamentalDiscriminant d)
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : F)} = ⊤)
    (hsf : Squarefree d) (A : NarrowClassGroup F) :
    IsSquare A ↔
      genusCharFunNarrowClassGroupHom hs heven hprod hmin hgen hsf
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self Q₀)))
        A = 1 := by
  have hP₀ : P₀ ∈ ({P₀, Q₀} : Finset ℤ) := Finset.mem_insert_self P₀ {Q₀}
  have hQ₀ : Q₀ ∈ ({P₀, Q₀} : Finset ℤ) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self Q₀)
  rw [isSquare_iff_forall_genusCharFunNarrowClassGroupHom_eq_one hs heven hprod hmin hgen hsf A]
  refine ⟨fun h ↦ h Q₀ hQ₀, fun hQ1 P hP ↦ ?_⟩
  rcases Finset.mem_insert.mp hP with hPP₀ | hPQ
  · subst P
    set Φ := genusCharFunElementaryTwoQuotientFamilyLinearMap hs heven hprod hmin hgen hsf
    have hsum := (mem_range_genusCharFunElementaryTwoQuotientFamilyLinearMap_iff hs heven hprod
      hmin hgen hsf _).mp ⟨TauCeti.elementaryTwoQuotientMk A, rfl⟩
    have hne_sub : (⟨P₀, hP₀⟩ : ↥({P₀, Q₀} : Finset ℤ)) ≠ ⟨Q₀, hQ₀⟩ :=
      fun h ↦ hne (congrArg Subtype.val h)
    have hatt : ({P₀, Q₀} : Finset ℤ).attach = {⟨P₀, hP₀⟩, ⟨Q₀, hQ₀⟩} := by
      ext ⟨z, hz⟩
      simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
        true_iff]
      exact (Finset.mem_insert.mp hz).imp id Finset.mem_singleton.mp
    rw [Finset.univ_eq_attach, hatt, Finset.sum_pair hne_sub,
      genusCharFunElementaryTwoQuotientFamilyLinearMap_apply,
      genusCharFunElementaryTwoQuotientFamilyLinearMap_apply,
      genusCharFunElementaryTwoQuotientLinearMap_mk,
      genusCharFunElementaryTwoQuotientLinearMap_mk, hQ1, ofMul_one, add_zero] at hsum
    exact ofMul_eq_zero.mp hsum
  · have := Finset.mem_singleton.mp hPQ
    subst P
    exact hQ1

private lemma eight_dvd_and_eq_four_iff_of_twoRank_eq_one_of_sq_ne_one {F : Type*} [Field F]
    [NumberField F] (hrk : ClassGroup.twoRank (𝓞 F) = 1)
    {c₀ : ClassGroup (𝓞 F)} (hsq_ne : c₀ ^ 2 ≠ 1) (hpow4 : c₀ ^ 4 = 1) :
    4 ∣ twoClassNumber F ∧
      (8 ∣ twoClassNumber F ↔ IsSquare c₀) ∧
      (twoClassNumber F = 4 ↔ ¬ IsSquare c₀) := by
  let g₀ : twoClassGroup F := ⟨c₀, (mem_twoClassGroup_iff F c₀).mpr ⟨2, by simpa using hpow4⟩⟩
  have hg₀_sq_ne : g₀ ^ 2 ≠ 1 := fun h ↦ hsq_ne (congrArg Subtype.val h)
  have hg₀_pow4 : g₀ ^ 4 = 1 := Subtype.ext (by simpa using hpow4)
  have hord_g₀ : orderOf g₀ = 4 := by
    refine orderOf_eq_of_pow_and_pow_div_prime hg₀_pow4 fun p hp hdvd ↦ ?_
    have hp2 : p = 2 := (Nat.dvd_prime Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using hdvd)) |>.resolve_left hp.ne_one
    subst hp2; simpa using hg₀_sq_ne
  have h4_dvd : 4 ∣ twoClassNumber F := by
    rw [← card_twoClassGroup, ← hord_g₀]
    exact orderOf_dvd_natCard g₀
  have hcyc : IsCyclic (twoClassGroup F) :=
    ((isCyclic_and_nontrivial_twoClassGroup_iff F).mpr hrk).1
  have h8_iff : 8 ∣ twoClassNumber F ↔ IsSquare c₀ := by
    rw [← card_twoClassGroup]
    constructor
    · intro h8
      obtain ⟨γ, hγ⟩ : ∃ γ : twoClassGroup F, orderOf γ = Nat.card (twoClassGroup F) :=
        IsCyclic.exists_ofOrder_eq_natCard
      have htop : Subgroup.zpowers γ = ⊤ :=
        Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hγ])
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (htop.symm ▸ Subgroup.mem_top g₀)
      have hdvd : (Nat.card (twoClassGroup F) : ℤ) ∣ n * 4 := by
        rw [← hγ]
        exact orderOf_dvd_iff_zpow_eq_one.mpr
          (by rw [zpow_mul, hn, show g₀ ^ (4 : ℤ) = 1 by exact_mod_cast hg₀_pow4])
      obtain ⟨m, hm⟩ : (8 : ℤ) ∣ Nat.card (twoClassGroup F) := by exact_mod_cast h8
      obtain ⟨t, ht⟩ := hdvd
      obtain ⟨k, rfl⟩ : (2 : ℤ) ∣ n := ⟨m * t, by rw [hm, mul_assoc] at ht; omega⟩
      refine ⟨((γ ^ k : twoClassGroup F) : ClassGroup (𝓞 F)), ?_⟩
      have hg_eq : g₀ = γ ^ k * γ ^ k := by rw [← hn, two_mul, zpow_add]
      exact congrArg Subtype.val hg_eq
    · rintro ⟨z, rfl⟩
      have hz8 : z ^ 8 = 1 := by
        rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, sq]
        exact hpow4
      let z₂ : twoClassGroup F := ⟨z, (mem_twoClassGroup_iff F z).mpr ⟨3, by simpa using hz8⟩⟩
      have hz₂_pow4_ne : z₂ ^ 4 ≠ 1 := fun h ↦ hsq_ne <| by
        rw [← sq, ← pow_mul]
        exact congrArg Subtype.val h
      have hz₂_pow8 : z₂ ^ 8 = 1 := Subtype.ext (by simpa using hz8)
      have hord_z₂ : orderOf z₂ = 8 := by
        refine orderOf_eq_of_pow_and_pow_div_prime hz₂_pow8 fun p hp hdvd ↦ ?_
        have hp2 : p = 2 := (Nat.dvd_prime Nat.prime_two).mp
          (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 by simpa using hdvd)) |>.resolve_left hp.ne_one
        subst hp2; simpa using hz₂_pow4_ne
      rw [← hord_z₂]
      exact orderOf_dvd_natCard z₂
  have h4_eq_iff : twoClassNumber F = 4 ↔ ¬ IsSquare c₀ := by
    rw [← h8_iff, twoClassNumber_def]
    set v := padicValNat 2 (NumberField.classNumber F)
    have hv2 : 2 ≤ v := (Nat.pow_dvd_pow_iff_le_right one_lt_two).mp
      (by simpa [twoClassNumber_def] using h4_dvd : 2 ^ 2 ∣ 2 ^ v)
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.pow_dvd_pow_iff_le_right one_lt_two]
    refine ⟨fun heq ↦ ?_, fun hlt ↦ ?_⟩
    · have := Nat.pow_right_injective (by norm_num) (heq.trans (show 4 = 2 ^ 2 by norm_num))
      omega
    · rw [show v = 2 by omega]; norm_num
  exact ⟨h4_dvd, h8_iff, h4_eq_iff⟩

/-! ### 2. Norm representations $p = 2e^2 - c^2$ and $p = e^2 - 2f^2$ via $\mathbb{Z}[\sqrt{2}]$ -/

private lemma exists_sq_sub_two_mul_sq_eq_pos_and_neg_prime {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 1) :
    (∃ A B : ℤ, A ^ 2 - 2 * B ^ 2 = -(p : ℤ)) ∧
      (∃ A B : ℤ, A ^ 2 - 2 * B ^ 2 = (p : ℤ)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨hfin, θ, hmin, hgen⟩ := quadraticSubfield_setup Int.prime_two.squarefree (by decide)
  have hdiscr : NumberField.discr (quadraticSubfield 2) = 8 :=
    TauCeti.NumberField.Sqrt2.discr_eq_eight (by simpa using hmin) hgen
  have hpir : IsPrincipalIdealRing (𝓞 (quadraticSubfield 2)) :=
    TauCeti.NumberField.isPrincipalIdealRing_of_finrank_eq_two_of_natAbs_discr_le_nine hfin
      (by rw [hdiscr]; decide)
  have hleg2 : legendreSym p 2 = 1 := by
    rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight]; split_ifs <;> omega
  obtain ⟨𝔭, -, -, hnorm_𝔭⟩ :=
    NumberField.exists_isPrime_and_absNorm_eq_of_legendreSym_eq_one hmin hgen hp2 hleg2
  obtain ⟨z, hz_span⟩ := @IsPrincipalIdealRing.principal _ _ hpir 𝔭
  have hnorm_z : (Algebra.norm ℤ z).natAbs = p := by
    rw [← Ideal.absNorm_span_singleton]
    exact (congrArg Ideal.absNorm hz_span).symm.trans hnorm_𝔭
  let ε : 𝓞 (quadraticSubfield 2) := 1 + θ
  have hnorm_ε : Algebra.norm ℤ ε = -1 := by
    have h := TauCeti.NumberField.norm_int_add_mul_gen hmin hgen 1 1
    simpa [ε] using h
  have hrepr (w : 𝓞 (quadraticSubfield 2)) : ∃ A B : ℤ, A ^ 2 - 2 * B ^ 2 = Algebra.norm ℤ w :=
    NumberField.exists_sq_sub_mul_sq_eq_norm_of_mod_four_ne_one hmin hgen
      Int.prime_two.squarefree (by decide) w
  rcases Int.natAbs_eq (Algebra.norm ℤ z) with hpos | hneg
  · rw [hnorm_z] at hpos
    obtain ⟨A₁, B₁, h₁⟩ := hrepr (z * ε)
    obtain ⟨A₂, B₂, h₂⟩ := hrepr z
    exact ⟨⟨A₁, B₁, by rw [h₁, map_mul, hpos, hnorm_ε]; ring⟩, ⟨A₂, B₂, by rw [h₂, hpos]⟩⟩
  · rw [hnorm_z] at hneg
    obtain ⟨A₁, B₁, h₁⟩ := hrepr z
    obtain ⟨A₂, B₂, h₂⟩ := hrepr (z * ε)
    exact ⟨⟨A₁, B₁, by rw [h₁, hneg]⟩, ⟨A₂, B₂, by rw [h₂, map_mul, hneg, hnorm_ε]; ring⟩⟩

/-- Every prime $p \equiv 1 \pmod 8$ has a representation $p = 2e^2 - c^2$ with positive odd
coprime integers $c, e$. -/
theorem exists_two_mul_sq_sub_sq_eq_prime {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1) :
    ∃ c e : ℕ, 0 < c ∧ 0 < e ∧ Odd c ∧ Odd e ∧ Nat.Coprime c e ∧
      (p : ℤ) = 2 * (e : ℤ) ^ 2 - (c : ℤ) ^ 2 := by
  obtain ⟨⟨A, B, hAB⟩, -⟩ := exists_sq_sub_two_mul_sq_eq_pos_and_neg_prime hp hp8
  have hc_sq : (A.natAbs : ℤ) ^ 2 = A ^ 2 := Int.natAbs_sq A
  have he_sq : (B.natAbs : ℤ) ^ 2 = B ^ 2 := Int.natAbs_sq B
  generalize A.natAbs = c at hc_sq
  generalize B.natAbs = e at he_sq
  have hp_eq : (p : ℤ) = 2 * (e : ℤ) ^ 2 - (c : ℤ) ^ 2 := by linarith
  have hc_odd : Odd c := by
    by_contra hc_ev
    obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hc_ev
    have hp_ev : (2 : ℤ) ∣ (p : ℤ) :=
      ⟨(e : ℤ) ^ 2 - 2 * (k : ℤ) ^ 2, by rw [hp_eq, hk]; push_cast; ring⟩
    have : 2 ∣ p := Int.natCast_dvd_natCast.mp hp_ev
    omega
  have he_pos : 0 < e := by
    by_contra he0
    have he_z : e = 0 := by omega
    have hp_pos : (0 : ℤ) < p := Nat.cast_pos.mpr hp.pos
    rw [he_z] at hp_eq
    nlinarith
  have he_odd : Odd e := by
    by_contra he_ev
    obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp he_ev
    have hc8 := odd_sq_emod_eight hc_odd
    have hp1 : (p : ℤ) % 8 = 1 := by exact_mod_cast hp8
    have he8 : (2 * (e : ℤ) ^ 2) % 8 = 0 := by
      rw [hk]; push_cast; rw [show 2 * ((k : ℤ) + k) ^ 2 = 8 * (k : ℤ) ^ 2 by ring]; omega
    have hmod : (p : ℤ) % 8 = ((2 * (e : ℤ) ^ 2) - (c : ℤ) ^ 2) % 8 := by rw [hp_eq]
    rw [Int.sub_emod, he8, hc8] at hmod
    omega
  have hcop : Nat.Coprime c e := by
    set g := Nat.gcd c e
    have hgc : (g : ℤ) ∣ (c : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left c e)
    have hge : (g : ℤ) ∣ (e : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right c e)
    have hg_sq : (g : ℤ) ^ 2 ∣ (p : ℤ) := by
      rw [hp_eq]
      exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hge 2) 2) (pow_dvd_pow_of_dvd hgc 2)
    have hgp : g ^ 2 ∣ p := Int.natCast_dvd_natCast.mp (by simpa using hg_sq)
    exact Nat.isUnit_iff.mp (hp.squarefree g (by simpa [sq] using hgp))
  exact ⟨c, e, hc_odd.pos, he_pos, hc_odd, he_odd, hcop, hp_eq⟩

/-- Every prime $p \equiv 1 \pmod 8$ has a representation $p = e^2 - 2f^2$ with $e > 0$ odd,
$f > 0$ even, and $\gcd(e, f) = 1$. -/
theorem exists_sq_sub_two_mul_sq_eq_prime {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1) :
    ∃ e f : ℕ, 0 < e ∧ 0 < f ∧ Odd e ∧ Even f ∧ Nat.Coprime e f ∧
      (p : ℤ) = (e : ℤ) ^ 2 - 2 * (f : ℤ) ^ 2 := by
  obtain ⟨-, ⟨A, B, hAB⟩⟩ := exists_sq_sub_two_mul_sq_eq_pos_and_neg_prime hp hp8
  have he_sq : (A.natAbs : ℤ) ^ 2 = A ^ 2 := Int.natAbs_sq A
  have hf_sq : (B.natAbs : ℤ) ^ 2 = B ^ 2 := Int.natAbs_sq B
  generalize A.natAbs = e at he_sq
  generalize B.natAbs = f at hf_sq
  have hp_eq : (p : ℤ) = (e : ℤ) ^ 2 - 2 * (f : ℤ) ^ 2 := by linarith
  have he_odd : Odd e := by
    by_contra he_ev
    obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp he_ev
    have hp_ev : (2 : ℤ) ∣ (p : ℤ) :=
      ⟨2 * (k : ℤ) ^ 2 - (f : ℤ) ^ 2, by rw [hp_eq, hk]; push_cast; ring⟩
    have : 2 ∣ p := Int.natCast_dvd_natCast.mp hp_ev
    omega
  have hf_pos : 0 < f := by
    by_contra hf0
    have hf_z : f = 0 := by omega
    rw [hf_z] at hp_eq
    have hp_sq : p = e ^ 2 := by exact_mod_cast (by simpa using hp_eq : (p : ℤ) = (e : ℤ) ^ 2)
    exact hp.not_isSquare ⟨e, by rw [hp_sq, sq]⟩
  have hf_even : Even f := by
    by_contra hf_odd
    have he8 := odd_sq_emod_eight he_odd
    have hf8 := odd_sq_emod_eight (Nat.not_even_iff_odd.mp hf_odd)
    have hp1 : (p : ℤ) % 8 = 1 := by exact_mod_cast hp8
    have hmod : (p : ℤ) % 8 = ((e : ℤ) ^ 2 - 2 * (f : ℤ) ^ 2) % 8 := by rw [hp_eq]
    rw [Int.sub_emod, Int.mul_emod, he8, hf8] at hmod
    omega
  have hcop : Nat.Coprime e f := by
    set g := Nat.gcd e f
    have hge : (g : ℤ) ∣ (e : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left e f)
    have hgf : (g : ℤ) ∣ (f : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right e f)
    have hg_sq : (g : ℤ) ^ 2 ∣ (p : ℤ) := by
      rw [hp_eq]
      exact dvd_sub (pow_dvd_pow_of_dvd hge 2) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hgf 2) 2)
    have hgp : g ^ 2 ∣ p := Int.natCast_dvd_natCast.mp (by simpa using hg_sq)
    exact Nat.isUnit_iff.mp (hp.squarefree g (by simpa [sq] using hgp))
  exact ⟨e, f, he_odd.pos, hf_pos, he_odd, hf_even, hcop, hp_eq⟩

/-! ### 3. Order-$4$ ideal class from $(a + \sqrt{d}) = \mathfrak{p}_2 \mathfrak{a}^2$ -/

private lemma exists_ideal_absNorm_eq_and_order_four {F : Type*} [Field F] [NumberField F]
    {θ : 𝓞 F} {d a : ℤ} {e : ℕ}
    (hfin : Module.finrank ℚ F = 2)
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : F)} = ⊤)
    (hsf : Squarefree d) (hd_lt : d < -2) (hd4 : d % 4 ≠ 1)
    (he_odd : Odd e) (hcop : IsCoprime a (e : ℤ))
    (heq : a ^ 2 - d = 2 * (e : ℤ) ^ 2) :
    ∃ 𝔞 : (Ideal (𝓞 F))⁰,
      Ideal.absNorm (𝔞 : Ideal (𝓞 F)) = e ∧
        (ClassGroup.mk0 𝔞) ^ 2 ≠ 1 ∧
        (ClassGroup.mk0 𝔞) ^ 4 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have he_pos : 0 < e := he_odd.pos
  have h2_ram : 2 ∈ NumberField.ramifiedPrimes F := by
    rw [TauCeti.Multiquadratic.mem_ramifiedPrimes_iff_dvd_fundamentalDiscriminant
      hmin hgen hsf Nat.prime_two,
      TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one hd4]
    exact ⟨2 * d, by ring⟩
  obtain ⟨⟨𝔭₂, h𝔭₂_prime, h𝔭₂_over⟩⟩ :=
    (inferInstance : Nonempty ((Ideal.span {((2 : ℕ) : ℤ)} : Ideal ℤ).primesOver (𝓞 F)))
  have hspan2 : Ideal.span {(2 : 𝓞 F)} = 𝔭₂ ^ 2 := by
    have h := @NumberField.map_span_eq_sq_of_mem_ramifiedPrimes F _ _ 2 hfin h2_ram 𝔭₂
      h𝔭₂_prime h𝔭₂_over
    simpa [Ideal.map_span] using h
  have hnorm_𝔭₂ : Ideal.absNorm 𝔭₂ = 2 :=
    @NumberField.absNorm_eq_of_mem_ramifiedPrimes F _ _ 2 hfin h2_ram 𝔭₂ h𝔭₂_prime h𝔭₂_over
  have h𝔭₂_ne_bot : 𝔭₂ ≠ ⊥ := fun h ↦ by rw [h, Ideal.absNorm_bot] at hnorm_𝔭₂; omega
  let σ : 𝓞 F ≃+* 𝓞 F := NumberField.ringOfIntegersQuadraticConj hmin hgen
  have hσ_𝔭₂ : Ideal.map σ 𝔭₂ = 𝔭₂ :=
    @NumberField.map_eq_self_of_mem_ramifiedPrimes F _ _ 2 hfin h2_ram 𝔭₂ h𝔭₂_prime h𝔭₂_over σ
  let α : 𝓞 F := (a : 𝓞 F) + θ
  have hσ_α : σ α = (a : 𝓞 F) - θ := by
    simp only [α, σ, map_add, map_intCast, NumberField.ringOfIntegersQuadraticConj_gen,
      sub_eq_add_neg]
  have hθ_sq : θ ^ 2 = (d : 𝓞 F) := by
    have haev := minpoly.aeval ℤ θ
    rw [hmin] at haev
    simp only [map_sub, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, zsmul_one]
      at haev
    exact sub_eq_zero.mp haev
  have hmul_α : α * σ α = (2 : 𝓞 F) * (e : 𝓞 F) ^ 2 := by
    have h1 : α * σ α = ((a ^ 2 - d : ℤ) : 𝓞 F) := by
      rw [hσ_α]
      calc ((a : 𝓞 F) + θ) * ((a : 𝓞 F) - θ) = (a : 𝓞 F) ^ 2 - θ ^ 2 := by ring
        _ = (a : 𝓞 F) ^ 2 - (d : 𝓞 F) := by rw [hθ_sq]
        _ = ((a ^ 2 - d : ℤ) : 𝓞 F) := by push_cast; rfl
    rw [h1, heq]; push_cast; rfl
  let I : Ideal (𝓞 F) := Ideal.span {α}
  let J : Ideal (𝓞 F) := Ideal.map σ I
  have hJ_span : J = Ideal.span {σ α} := by simp [J, I, Ideal.map_span]
  have hIJ : I * J = 𝔭₂ ^ 2 * (Ideal.span {(e : 𝓞 F)}) ^ 2 := by
    rw [hJ_span, Ideal.span_singleton_mul_span_singleton, hmul_α,
      ← Ideal.span_singleton_mul_span_singleton, hspan2, sq (e : 𝓞 F),
      ← Ideal.span_singleton_mul_span_singleton, ← sq]
  have h𝔭₂_dvd_I : 𝔭₂ ∣ I := by
    have hle : I * J ≤ 𝔭₂ :=
      Ideal.dvd_iff_le.mp (by rw [hIJ, sq 𝔭₂, mul_assoc]; exact dvd_mul_right _ _)
    rcases h𝔭₂_prime.mul_le.mp hle with hI | hJ
    · exact Ideal.dvd_iff_le.mpr hI
    · obtain ⟨B, hB⟩ := Ideal.dvd_iff_le.mpr hJ
      have hJJ : Ideal.map σ J = I := by
        rw [hJ_span, Ideal.map_span, Set.image_singleton,
          NumberField.ringOfIntegersQuadraticConj_involutive hmin hgen α]
      exact ⟨Ideal.map σ B, by rw [← hJJ, hB, Ideal.map_mul, hσ_𝔭₂]⟩
  obtain ⟨A₀, hA₀⟩ := h𝔭₂_dvd_I
  have hJ_eq : J = 𝔭₂ * Ideal.map σ A₀ := by
    rw [show J = Ideal.map σ I from rfl, hA₀, Ideal.map_mul, hσ_𝔭₂]
  have hmul_A₀ : A₀ * Ideal.map σ A₀ = (Ideal.span {(e : 𝓞 F)}) ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 h𝔭₂_ne_bot)
    calc 𝔭₂ ^ 2 * (A₀ * Ideal.map σ A₀) = (𝔭₂ * A₀) * (𝔭₂ * Ideal.map σ A₀) := by ring
      _ = I * J := by rw [← hA₀, ← hJ_eq]
      _ = 𝔭₂ ^ 2 * (Ideal.span {(e : 𝓞 F)}) ^ 2 := hIJ
  have hcop_A₀ : IsCoprime A₀ (Ideal.map σ A₀) := by
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hne_top
    obtain ⟨𝔮, h𝔮_max, hle_𝔮⟩ := Ideal.exists_le_maximal (A₀ ⊔ Ideal.map σ A₀) hne_top
    have hA₀_le : A₀ ≤ 𝔮 := le_sup_left.trans hle_𝔮
    have hσA₀_le : Ideal.map σ A₀ ≤ 𝔮 := le_sup_right.trans hle_𝔮
    have hα_mem : α ∈ 𝔮 := hA₀_le <| by
      have hsub : I ≤ A₀ := by rw [hA₀, mul_comm]; exact Ideal.mul_le_left
      exact hsub (Ideal.subset_span rfl)
    have hσα_mem : σ α ∈ 𝔮 := hσA₀_le <| by
      have hsub : J ≤ Ideal.map σ A₀ := by rw [hJ_eq, mul_comm]; exact Ideal.mul_le_left
      exact hsub (hJ_span ▸ Ideal.subset_span rfl)
    have h2a_mem : ((2 * a : ℤ) : 𝓞 F) ∈ 𝔮 := by
      have hsum : α + σ α = ((2 * a : ℤ) : 𝓞 F) := by
        rw [hσ_α]; change (a : 𝓞 F) + θ + ((a : 𝓞 F) - θ) = _; push_cast; ring
      rw [← hsum]; exact 𝔮.add_mem hα_mem hσα_mem
    have he2_mem : (e : 𝓞 F) ^ 2 ∈ 𝔮 := by
      have hsub : (Ideal.span {(e : 𝓞 F)}) ^ 2 ≤ 𝔮 := by
        rw [← hmul_A₀]; exact Ideal.mul_le_left.trans hA₀_le
      rw [Ideal.span_singleton_pow] at hsub
      exact hsub (Ideal.subset_span rfl)
    have he_mem : ((e : ℤ) : 𝓞 F) ∈ 𝔮 := by
      simpa using h𝔮_max.isPrime.mem_of_pow_mem 2 he2_mem
    have hcop_2 : IsCoprime (2 : ℤ) (e : ℤ) := by
      obtain ⟨k, rfl⟩ := he_odd; exact ⟨-(k : ℤ), 1, by push_cast; ring⟩
    obtain ⟨u, v, huv⟩ := hcop_2.mul_left hcop
    have huv' : (u : 𝓞 F) * ((2 * a : ℤ) : 𝓞 F) + (v : 𝓞 F) * ((e : ℤ) : 𝓞 F) = 1 := by
      exact_mod_cast huv
    exact h𝔮_max.ne_top ((Ideal.eq_top_iff_one 𝔮).mpr
      (huv' ▸ 𝔮.add_mem (𝔮.mul_mem_left _ h2a_mem) (𝔮.mul_mem_left _ he_mem)))
  obtain ⟨𝔞, rfl⟩ := exists_eq_pow_of_mul_eq_pow_of_coprime hcop_A₀ hmul_A₀
  have hnorm_I : Ideal.absNorm I = 2 * e ^ 2 := by
    rw [Ideal.absNorm_span_singleton]
    have h1 := TauCeti.NumberField.norm_int_add_mul_gen hmin hgen 1 a
    simp only [Int.cast_one, one_mul] at h1
    have hn : Algebra.norm ℤ α = 2 * (e : ℤ) ^ 2 := by
      rw [show (a : 𝓞 F) + θ = α from rfl] at h1; linarith
    rw [hn, Int.natAbs_mul, Int.natAbs_pow]; rfl
  have hnorm_𝔞 : Ideal.absNorm 𝔞 = e := by
    have h1 : Ideal.absNorm I = Ideal.absNorm 𝔭₂ * (Ideal.absNorm 𝔞) ^ 2 := by
      rw [hA₀, map_mul, map_pow]
    rw [hnorm_I, hnorm_𝔭₂] at h1
    exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) (by omega : (Ideal.absNorm 𝔞) ^ 2 = e ^ 2)
  have h𝔞_ne_bot : 𝔞 ≠ ⊥ := fun h ↦ by rw [h, Ideal.absNorm_bot] at hnorm_𝔞; omega
  have hI_ne_bot : I ≠ ⊥ := fun h ↦ by
    rw [h, Ideal.absNorm_bot] at hnorm_I
    have : 0 < 2 * e ^ 2 := by positivity
    omega
  let 𝔞₀ : (Ideal (𝓞 F))⁰ := ⟨𝔞, mem_nonZeroDivisors_of_ne_zero h𝔞_ne_bot⟩
  let 𝔭₂₀ : (Ideal (𝓞 F))⁰ := ⟨𝔭₂, mem_nonZeroDivisors_of_ne_zero h𝔭₂_ne_bot⟩
  let I₀ : (Ideal (𝓞 F))⁰ := ⟨I, mem_nonZeroDivisors_of_ne_zero hI_ne_bot⟩
  let S₂ : (Ideal (𝓞 F))⁰ := ⟨Ideal.span {(2 : 𝓞 F)},
    mem_nonZeroDivisors_of_ne_zero (by rw [hspan2]; exact pow_ne_zero 2 h𝔭₂_ne_bot)⟩
  have hI₀_eq : I₀ = 𝔭₂₀ * (𝔞₀ * 𝔞₀) := Subtype.ext (by change I = 𝔭₂ * (𝔞 * 𝔞); rw [← sq, hA₀])
  have hS₂_eq : 𝔭₂₀ * 𝔭₂₀ = S₂ := Subtype.ext (by change 𝔭₂ * 𝔭₂ = _; rw [← sq, ← hspan2])
  have hmk_I₀ : ClassGroup.mk0 I₀ = 1 := (ClassGroup.mk0_eq_one_iff I₀.2).mpr ⟨α, rfl⟩
  have hmk_𝔭₂_sq : (ClassGroup.mk0 𝔭₂₀) ^ 2 = 1 := by
    rw [sq, ← map_mul, hS₂_eq]
    exact (ClassGroup.mk0_eq_one_iff S₂.2).mpr ⟨(2 : 𝓞 F), rfl⟩
  have hmk_𝔞_sq : (ClassGroup.mk0 𝔞₀) ^ 2 = ClassGroup.mk0 𝔭₂₀ := by
    rw [hI₀_eq, map_mul, map_mul, ← sq] at hmk_I₀
    calc (ClassGroup.mk0 𝔞₀) ^ 2 = (ClassGroup.mk0 𝔭₂₀) ^ 2 * (ClassGroup.mk0 𝔞₀) ^ 2 := by
          rw [hmk_𝔭₂_sq, one_mul]
      _ = ClassGroup.mk0 𝔭₂₀ * (ClassGroup.mk0 𝔭₂₀ * (ClassGroup.mk0 𝔞₀) ^ 2) := by
          rw [sq (ClassGroup.mk0 𝔭₂₀), mul_assoc]
      _ = ClassGroup.mk0 𝔭₂₀ := by rw [hmk_I₀, mul_one]
  have hmk_𝔭₂_ne_one : ClassGroup.mk0 𝔭₂₀ ≠ 1 := by
    intro h1
    obtain ⟨z, hz⟩ := (ClassGroup.mk0_eq_one_iff 𝔭₂₀.2).mp h1
    have hz_norm : (Algebra.norm ℤ z).natAbs = 2 := by
      rw [← Ideal.absNorm_span_singleton]
      exact (congrArg Ideal.absNorm hz).symm.trans hnorm_𝔭₂
    obtain ⟨A, B, hAB⟩ :=
      NumberField.exists_sq_sub_mul_sq_eq_norm_of_mod_four_ne_one hmin hgen hsf hd4 z
    have hnonneg : 0 ≤ Algebra.norm ℤ z := by rw [← hAB]; nlinarith
    have hz_eq2 : Algebra.norm ℤ z = 2 := by
      have := Int.ofNat_natAbs_of_nonneg hnonneg; rw [hz_norm] at this; exact this.symm
    rw [hz_eq2] at hAB
    rcases eq_or_ne B 0 with rfl | hB
    · have hA2 : A ^ 2 = 2 := by linarith
      have : -1 ≤ A := by nlinarith
      have : A ≤ 1 := by nlinarith
      interval_cases A <;> norm_num at hA2
    · nlinarith [sq_pos_of_ne_zero hB]
  refine ⟨𝔞₀, hnorm_𝔞, ?_, ?_⟩
  · rw [hmk_𝔞_sq]; exact hmk_𝔭₂_ne_one
  · rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hmk_𝔞_sq, hmk_𝔭₂_sq]

/-! ### 4. Biquadratic residue and Jacobi reciprocity identities -/

private lemma legendreSym_eq_biquadResidueTwo_mul {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 1)
    {x y : ℤ} (hdvd : (p : ℤ) ∣ x ^ 2 - 2 * y ^ 2) (hy : ¬ (p : ℤ) ∣ y) :
    legendreSym p x = biquadResidueTwo p * legendreSym p y := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 < p := by have := hp.two_le; omega
  have h2ne : (2 : ZMod p) ≠ 0 := fun h0 ↦ by
    have hd := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
    omega
  have hy_zmod : (y : ZMod p) ≠ 0 := fun h0 ↦
    hy ((ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp h0)
  have hsq_zmod : (x : ZMod p) ^ 2 = 2 * (y : ZMod p) ^ 2 := by
    have h0 : ((x ^ 2 - 2 * y ^ 2 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    push_cast at h0; exact sub_eq_zero.mp h0
  have hx_zmod : (x : ZMod p) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hsq_zmod
    exact mul_ne_zero h2ne (pow_ne_zero 2 hy_zmod) hsq_zmod.symm
  have hpow := congrArg (fun z : ZMod p ↦ z ^ ((p - 1) / 4)) hsq_zmod
  rw [← pow_mul, mul_pow, ← pow_mul, show 2 * ((p - 1) / 4) = p / 2 by omega,
    ← legendreSym.eq_pow, ← legendreSym.eq_pow, ← biquadResidueTwo_cast_zmod hp hp8,
    ← Int.cast_mul] at hpow
  have hlhs : legendreSym p x = 1 ∨ legendreSym p x = -1 :=
    legendreSym.eq_one_or_neg_one p hx_zmod
  have hrhs : biquadResidueTwo p * legendreSym p y = 1 ∨
      biquadResidueTwo p * legendreSym p y = -1 := by
    rcases biquadResidueTwo_eq_one_or_neg_one p with hb | hb <;>
      rcases legendreSym.eq_one_or_neg_one p hy_zmod with hly | hly <;>
      rw [hb, hly] <;> norm_num
  have hne_zmod : (1 : ZMod p) ≠ (-1 : ZMod p) := fun h ↦
    h2ne (by linear_combination h)
  rcases hlhs with hl | hl <;> rcases hrhs with hr | hr <;> rw [hl, hr] at hpow ⊢
  · exact absurd (by simpa using hpow) hne_zmod
  · exact absurd (by simpa using hpow.symm) hne_zmod

private lemma legendreSym_eq_biquadResidue_prod_of_two_mul_sq_sub_sq {p c e : ℕ}
    [Fact p.Prime] (hp8 : p % 8 = 1) (hc_odd : Odd c) (he_odd : Odd e)
    (hcop : Nat.Coprime c e) (hp_eq : (p : ℤ) = 2 * (e : ℤ) ^ 2 - (c : ℤ) ^ 2) :
    legendreSym p (e : ℤ) = biquadResidueTwo p * biquadResidueAtTwo p := by
  have hp : p.Prime := Fact.out
  have hpe_ndvd : ¬ (p : ℤ) ∣ (e : ℤ) := fun hdvd ↦ by
    have hpc2 : (p : ℤ) ∣ (c : ℤ) ^ 2 := by
      rw [show (c : ℤ) ^ 2 = 2 * (e : ℤ) ^ 2 - (p : ℤ) by linarith]
      exact dvd_sub (dvd_mul_of_dvd_right (dvd_pow hdvd two_ne_zero) 2) dvd_rfl
    have hpc : p ∣ c := hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp (by simpa using hpc2))
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpc (Int.natCast_dvd_natCast.mp hdvd))
  have hrel := legendreSym_eq_biquadResidueTwo_mul hp8 (⟨-1, by linarith⟩ :
    (p : ℤ) ∣ (c : ℤ) ^ 2 - 2 * (e : ℤ) ^ 2) hpe_ndvd
  have hleg_c : legendreSym p (c : ℤ) = biquadResidueAtTwo p := by
    rw [jacobiSym.legendreSym.to_jacobiSym,
      jacobiSym.quadratic_reciprocity_one_mod_four' hc_odd (by omega : p % 4 = 1)]
    have hmod_c : (p : ℤ) % (c : ℤ) = (2 * (e : ℤ) ^ 2) % (c : ℤ) := by
      rw [hp_eq, show 2 * (e : ℤ) ^ 2 - (c : ℤ) ^ 2 =
        2 * (e : ℤ) ^ 2 + (-1 * (c : ℤ)) * (c : ℤ) by ring, Int.add_mul_emod_self_right]
    have hgcd_ec : Int.gcd (e : ℤ) c = 1 := by rw [Int.gcd_natCast_natCast]; exact hcop.symm
    rw [jacobiSym.mod_left' hmod_c, jacobiSym.mul_left, jacobiSym.sq_one' hgcd_ec, mul_one,
      jacobiSym.at_two hc_odd, ZMod.χ₈_nat_eq_if_mod_eight]
    have he16 : (2 * (e : ℤ) ^ 2) % 16 = 2 := by
      have he8 := odd_sq_emod_eight he_odd; omega
    have hc2_mod : ((c % 16 : ℕ) ^ 2) % 16 =
        Int.toNat (((2 * (e : ℤ) ^ 2 - (p : ℤ)) % 16)) := by
      have h1 : ((c : ℤ) ^ 2) % 16 = (2 * (e : ℤ) ^ 2 - (p : ℤ)) % 16 := by
        rw [show (c : ℤ) ^ 2 = 2 * (e : ℤ) ^ 2 - (p : ℤ) by linarith]
      have h2 : ((c : ℤ) ^ 2) % 16 = (((c % 16) ^ 2 % 16 : ℕ) : ℤ) := by
        push_cast; rw [pow_two, pow_two, Int.mul_emod]
      exact congrArg Int.toNat (h2.symm.trans h1)
    have hc16 : c % 16 = 1 ∨ c % 16 = 3 ∨ c % 16 = 5 ∨ c % 16 = 7 ∨
        c % 16 = 9 ∨ c % 16 = 11 ∨ c % 16 = 13 ∨ c % 16 = 15 := by
      obtain ⟨m, rfl⟩ := hc_odd; omega
    rcases (by omega : p % 16 = 1 ∨ p % 16 = 9) with hp1 | hp9
    · have hb1 := (biquadResidueAtTwo_eq_one_iff_mod_sixteen hp8).mpr hp1
      have hsub16 : (2 * (e : ℤ) ^ 2 - (p : ℤ)) % 16 = 1 := by
        have hp1' : (p : ℤ) % 16 = 1 := by exact_mod_cast hp1
        rw [Int.sub_emod, he16, hp1']; norm_num
      rw [hsub16] at hc2_mod
      have hc8 : c % 8 = 1 ∨ c % 8 = 7 := by
        rcases hc16 with h | h | h | h | h | h | h | h <;> rw [h] at hc2_mod <;>
          norm_num at hc2_mod <;> omega
      rw [hb1]; split_ifs <;> omega
    · have hbm1 := (biquadResidueAtTwo_eq_neg_one_iff_mod_sixteen hp8).mpr hp9
      have hsub16 : (2 * (e : ℤ) ^ 2 - (p : ℤ)) % 16 = 9 := by
        have hp9' : (p : ℤ) % 16 = 9 := by exact_mod_cast hp9
        rw [Int.sub_emod, he16, hp9']; norm_num
      rw [hsub16] at hc2_mod
      have hc8 : c % 8 = 3 ∨ c % 8 = 5 := by
        rcases hc16 with h | h | h | h | h | h | h | h <;> rw [h] at hc2_mod <;>
          norm_num at hc2_mod <;> omega
      rw [hbm1]; split_ifs <;> omega
  rw [hleg_c] at hrel
  have hb_sq : biquadResidueTwo p ^ 2 = 1 := by
    rcases biquadResidueTwo_eq_one_or_neg_one p with h | h <;> rw [h] <;> norm_num
  calc legendreSym p (e : ℤ) = biquadResidueTwo p ^ 2 * legendreSym p (e : ℤ) := by
        rw [hb_sq, one_mul]
    _ = biquadResidueTwo p * (biquadResidueTwo p * legendreSym p (e : ℤ)) := by ring
    _ = biquadResidueTwo p * biquadResidueAtTwo p := by rw [← hrel]

private lemma legendreSym_eq_biquadResidueTwo_of_sq_sub_two_mul_sq {p e f : ℕ}
    [Fact p.Prime] (hp8 : p % 8 = 1) (hf_pos : 0 < f)
    (hcop : Nat.Coprime e f) (hp_eq : (p : ℤ) = (e : ℤ) ^ 2 - 2 * (f : ℤ) ^ 2) :
    legendreSym p (e : ℤ) = biquadResidueTwo p := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hpf_ndvd : ¬ (p : ℤ) ∣ (f : ℤ) := fun hdvd ↦ by
    have hpe2 : (p : ℤ) ∣ (e : ℤ) ^ 2 := by
      rw [show (e : ℤ) ^ 2 = (p : ℤ) + 2 * (f : ℤ) ^ 2 by linarith]
      exact dvd_add dvd_rfl (dvd_mul_of_dvd_right (dvd_pow hdvd two_ne_zero) 2)
    have hpe : p ∣ e := hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp (by simpa using hpe2))
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpe (Int.natCast_dvd_natCast.mp hdvd))
  have hrel := legendreSym_eq_biquadResidueTwo_mul hp8 (⟨1, by linarith⟩ :
    (p : ℤ) ∣ (e : ℤ) ^ 2 - 2 * (f : ℤ) ^ 2) hpf_ndvd
  obtain ⟨k, f₀, hf₀_odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hf_pos.ne'
  have hleg_f : legendreSym p ((2 ^ k * f₀ : ℕ) : ℤ) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym]
    push_cast
    rw [jacobiSym.mul_left, jacobiSym.pow_left, ← jacobiSym.legendreSym.to_jacobiSym p 2,
      legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight,
      jacobiSym.quadratic_reciprocity_one_mod_four' hf₀_odd (by omega : p % 4 = 1)]
    have hmod_f₀ : (p : ℤ) % (f₀ : ℤ) = ((e : ℤ) ^ 2) % (f₀ : ℤ) := by
      rw [hp_eq]; push_cast
      rw [show (e : ℤ) ^ 2 - 2 * (2 ^ k * (f₀ : ℤ)) ^ 2 =
        (e : ℤ) ^ 2 + (-(2 * (2 ^ k : ℤ) ^ 2 * (f₀ : ℤ))) * (f₀ : ℤ) by ring,
        Int.add_mul_emod_self_right]
    have hcop_ef₀ : Int.gcd (e : ℤ) f₀ = 1 := by
      rw [Int.gcd_natCast_natCast]; exact hcop.coprime_dvd_right (dvd_mul_left f₀ (2 ^ k))
    rw [jacobiSym.mod_left' hmod_f₀, jacobiSym.sq_one' hcop_ef₀, mul_one]
    split_ifs <;> first | omega | exact one_pow k
  rw [hleg_f, mul_one] at hrel
  exact hrel

/-! ### 5. Brown's theorem on $h_2(-p)$ and Scholz's theorem on $h_2(-2p)$ -/

private lemma twoRank_and_twoClassNumber_of_even_and_prime_discriminant {p e : ℕ}
    [Fact p.Prime] (hp8 : p % 8 = 1) {d P₀ a : ℤ}
    (hsf : Squarefree d) (hd_lt : d < -2) (hd4 : d % 4 ≠ 1)
    (hP₀ : IsEvenPrimeDiscriminant P₀) (hprod_val : P₀ * (p : ℤ) = 4 * d)
    (he_odd : Odd e) (hcop_ae : IsCoprime a (e : ℤ)) (hcop_ep : Nat.Coprime e p)
    (heq : a ^ 2 - d = 2 * (e : ℤ) ^ 2) :
    ClassGroup.twoRank (𝓞 (quadraticSubfield d)) = 1 ∧
      4 ∣ twoClassNumber (quadraticSubfield d) ∧
      (8 ∣ twoClassNumber (quadraticSubfield d) ↔ legendreSym p (e : ℤ) = 1) ∧
      (twoClassNumber (quadraticSubfield d) = 4 ↔ legendreSym p (e : ℤ) ≠ 1) := by
  have hp : p.Prime := Fact.out
  have hp17 := prime_ge_seventeen_of_mod_eight_eq_one hp hp8
  have hodd_p : Odd p := Nat.odd_iff.mpr (by omega)
  have hp_oddDisc : oddPrimeDiscriminant p = (p : ℤ) :=
    oddPrimeDiscriminant_of_mod_four_eq_one (by omega)
  have hP₀_ne_p : P₀ ≠ (p : ℤ) := by
    rcases isEvenPrimeDiscriminant_iff.mp hP₀ with rfl | rfl | rfl <;> omega
  have hs : ∀ P ∈ ({P₀, (p : ℤ)} : Finset ℤ), IsPrimeDiscriminant P := by
    intro P hP
    rcases Finset.mem_insert.mp hP with rfl | hPp
    · exact hP₀.isPrimeDiscriminant
    · rw [Finset.mem_singleton.mp hPp, ← hp_oddDisc]
      exact isPrimeDiscriminant_oddPrimeDiscriminant hp hodd_p
  have heven : ∀ P ∈ ({P₀, (p : ℤ)} : Finset ℤ), ∀ P' ∈ ({P₀, (p : ℤ)} : Finset ℤ),
      IsEvenPrimeDiscriminant P → IsEvenPrimeDiscriminant P' → P = P' := by
    intro P hP P' hP' hPe hP'e
    have hnot_p : ¬ IsEvenPrimeDiscriminant (p : ℤ) := by
      rw [isEvenPrimeDiscriminant_iff]; omega
    rcases Finset.mem_insert.mp hP with rfl | hPp
    · rcases Finset.mem_insert.mp hP' with rfl | hP'p
      · rfl
      · exact absurd (Finset.mem_singleton.mp hP'p ▸ hP'e) hnot_p
    · exact absurd (Finset.mem_singleton.mp hPp ▸ hPe) hnot_p
  have hprod : ∏ P ∈ ({P₀, (p : ℤ)} : Finset ℤ), P = fundamentalDiscriminant d := by
    rw [Finset.prod_pair hP₀_ne_p, fundamentalDiscriminant_of_mod_four_ne_one hd4, hprod_val]
  let _ : IsTotallyComplex (quadraticSubfield d) :=
    isTotallyComplex_quadraticSubfield_of_neg (by omega)
  obtain ⟨hfin, θ, hmin, hgen⟩ := quadraticSubfield_setup hsf (by omega)
  have hrk : ClassGroup.twoRank (𝓞 (quadraticSubfield d)) = 1 := by
    rw [TauCeti.Multiquadratic.twoRank_eq_ncard_ramifiedPrimes_sub_one hmin hgen hsf (by omega),
      TauCeti.Multiquadratic.ncard_ramifiedPrimes_eq_card hmin hgen hsf hs hprod,
      Finset.card_pair hP₀_ne_p]
  obtain ⟨𝔞, hnorm_𝔞, hsq_ne, hpow4⟩ :=
    exists_ideal_absNorm_eq_and_order_four hfin hmin hgen hsf hd_lt hd4 he_odd hcop_ae heq
  obtain ⟨h4_dvd, h8_sq, h4_sq⟩ :=
    eight_dvd_and_eq_four_iff_of_twoRank_eq_one_of_sq_ne_one hrk hsq_ne hpow4
  have hcop_norm_p :
      IsCoprime (Ideal.absNorm (𝔞 : Ideal (𝓞 (quadraticSubfield d))) : ℤ) (p : ℤ) := by
    rw [hnorm_𝔞, Int.isCoprime_iff_nat_coprime]; exact hcop_ep
  have hchar_val : primeDiscriminantCharFun (p : ℤ) (e : ℤ) = legendreSym p (e : ℤ) := by
    rw [← hp_oddDisc, primeDiscriminantCharFun_oddPrimeDiscriminant hodd_p,
      ← jacobiSym.legendreSym.to_jacobiSym]
  have hsq_iff : IsSquare (ClassGroup.mk0 𝔞) ↔ legendreSym p (e : ℤ) = 1 := by
    rw [isSquare_mk0_iff_narrow_of_isTotallyComplex,
      isSquare_narrow_iff_char_at_second hP₀_ne_p hs heven hprod hmin hgen hsf]
    have heval := genusCharFunNarrowClassGroupHom_mk0_eq_primeDiscriminantCharFun_absNorm
      hs heven hprod hmin hgen hsf 𝔞.1 𝔞.2 (p : ℤ)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hcop_norm_p
    rw [hnorm_𝔞, hchar_val] at heval
    rw [← Units.val_eq_one, heval]
  rw [hsq_iff] at h8_sq h4_sq
  exact ⟨hrk, h4_dvd, h8_sq, h4_sq⟩

private lemma brown_package {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1) :
    ClassGroup.twoRank (𝓞 (quadraticSubfield (-(p : ℤ)))) = 1 ∧
      4 ∣ twoClassNumber (quadraticSubfield (-(p : ℤ))) ∧
      (8 ∣ twoClassNumber (quadraticSubfield (-(p : ℤ))) ↔
        biquadResidueTwo p = biquadResidueAtTwo p) ∧
      (twoClassNumber (quadraticSubfield (-(p : ℤ))) = 4 ↔
        biquadResidueTwo p ≠ biquadResidueAtTwo p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp17 := prime_ge_seventeen_of_mod_eight_eq_one hp hp8
  have hsf : Squarefree (-(p : ℤ)) :=
    (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).squarefree
  obtain ⟨c, e, -, -, hc_odd, he_odd, hcop_ce, hp_eq⟩ := exists_two_mul_sq_sub_sq_eq_prime hp hp8
  have hcop_ep : Nat.Coprime e p := by
    rw [Nat.coprime_comm]
    refine hp.coprime_iff_not_dvd.mpr fun hpe ↦ ?_
    have hpe' : (p : ℤ) ∣ (e : ℤ) := Int.natCast_dvd_natCast.mpr hpe
    have hpc2 : (p : ℤ) ∣ (c : ℤ) ^ 2 := by
      rw [show (c : ℤ) ^ 2 = 2 * (e : ℤ) ^ 2 - (p : ℤ) by linarith]
      exact dvd_sub (dvd_mul_of_dvd_right (dvd_pow hpe' two_ne_zero) 2) dvd_rfl
    have hpc : p ∣ c := hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp (by simpa using hpc2))
    exact hp.not_dvd_one (hcop_ce ▸ Nat.dvd_gcd hpc hpe)
  obtain ⟨hrk, h4_dvd, h8_iff, h4_iff⟩ :=
    twoRank_and_twoClassNumber_of_even_and_prime_discriminant hp8 hsf (by omega)
      (by omega : (-(p : ℤ)) % 4 ≠ 1) isEvenPrimeDiscriminant_neg_four (by ring) he_odd
      (Int.isCoprime_iff_nat_coprime.mpr hcop_ce) hcop_ep (a := (c : ℤ)) (by linarith)
  rw [legendreSym_eq_biquadResidue_prod_of_two_mul_sq_sub_sq hp8 hc_odd he_odd hcop_ce hp_eq]
    at h8_iff h4_iff
  have hprod_eq_one : biquadResidueTwo p * biquadResidueAtTwo p = 1 ↔
      biquadResidueTwo p = biquadResidueAtTwo p := by
    rcases biquadResidueTwo_eq_one_or_neg_one p with hb1 | hb1 <;>
      rcases biquadResidueAtTwo_eq_one_or_neg_one p with hb2 | hb2 <;>
      rw [hb1, hb2] <;> norm_num
  rw [hprod_eq_one] at h8_iff
  rw [ne_eq, hprod_eq_one] at h4_iff
  exact ⟨hrk, h4_dvd, h8_iff, h4_iff⟩

/-- For a prime $p \equiv 1 \pmod 8$, $\mathrm{rank}_2 \mathrm{Cl}(\mathbb{Q}(\sqrt{-p})) = 1$. -/
theorem twoRank_neg_prime_mod_eight_eq_one {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1) :
    ClassGroup.twoRank (𝓞 (quadraticSubfield (-(p : ℤ)))) = 1 :=
  (brown_package hp hp8).1

/-- **Brown (1972) — Divisibility by $4$:** for a prime $p \equiv 1 \pmod 8$,
$4 \mid h_2(\mathbb{Q}(\sqrt{-p}))$. -/
theorem four_dvd_twoClassNumber_neg_prime_mod_eight_eq_one {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 1) :
    4 ∣ twoClassNumber (quadraticSubfield (-(p : ℤ))) :=
  (brown_package hp hp8).2.1

/-- **Brown (1972, Theorems 1–2, `\cite{ezrabrown}`, `main.tex` lines 708–712):** for a prime
$p \equiv 1 \pmod 8$, $h_2(\mathbb{Q}(\sqrt{-p})) = 4$ if and only if
$\left(\frac{2}{p}\right)_4 \ne \left(\frac{p}{2}\right)_4$. -/
theorem twoClassNumber_neg_prime_mod_eight_eq_one_eq_four_iff {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 1) :
    twoClassNumber (quadraticSubfield (-(p : ℤ))) = 4 ↔
      biquadResidueTwo p ≠ biquadResidueAtTwo p :=
  (brown_package hp hp8).2.2.2

/-- **Brown (1972) — Divisibility by $8$ equivalence:** for a prime $p \equiv 1 \pmod 8$,
$8 \mid h_2(\mathbb{Q}(\sqrt{-p}))$ if and only if
$\left(\frac{2}{p}\right)_4 = \left(\frac{p}{2}\right)_4$. -/
theorem eight_dvd_twoClassNumber_neg_prime_mod_eight_eq_one_iff {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 1) :
    8 ∣ twoClassNumber (quadraticSubfield (-(p : ℤ))) ↔
      biquadResidueTwo p = biquadResidueAtTwo p :=
  (brown_package hp hp8).2.2.1

/-- **Brown (1972) — Divisibility by $8$:** for a prime $p \equiv 1 \pmod 8$, if
$\left(\frac{2}{p}\right)_4 = \left(\frac{p}{2}\right)_4$, then
$8 \mid h_2(\mathbb{Q}(\sqrt{-p}))$. -/
theorem eight_dvd_twoClassNumber_neg_prime_mod_eight_eq_one_of_eq {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 1) :
    biquadResidueTwo p = biquadResidueAtTwo p →
      8 ∣ twoClassNumber (quadraticSubfield (-(p : ℤ))) :=
  (brown_package hp hp8).2.2.1.mpr

private lemma scholz_package {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1) :
    ClassGroup.twoRank (𝓞 (quadraticSubfield (-(2 * (p : ℤ))))) = 1 ∧
      4 ∣ twoClassNumber (quadraticSubfield (-(2 * (p : ℤ)))) ∧
      (8 ∣ twoClassNumber (quadraticSubfield (-(2 * (p : ℤ)))) ↔ biquadResidueTwo p = 1) ∧
      (twoClassNumber (quadraticSubfield (-(2 * (p : ℤ)))) = 4 ↔ biquadResidueTwo p = -1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp17 := prime_ge_seventeen_of_mod_eight_eq_one hp hp8
  have hodd_p : Odd p := Nat.odd_iff.mpr (by omega)
  have hcop_2p : IsCoprime (2 : ℤ) (p : ℤ) := by
    obtain ⟨k, rfl⟩ := hodd_p; exact ⟨-(k : ℤ), 1, by push_cast; ring⟩
  have hsf_p : Squarefree (p : ℤ) :=
    (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).squarefree
  have hsf : Squarefree (-(2 * (p : ℤ))) :=
    (squarefree_mul_iff.mpr ⟨hcop_2p.isRelPrime, Int.prime_two.squarefree, hsf_p⟩).neg
  obtain ⟨e, f, -, hf_pos, he_odd, -, hcop_ef, hp_eq⟩ := exists_sq_sub_two_mul_sq_eq_prime hp hp8
  have hcop_2e : IsCoprime (2 : ℤ) (e : ℤ) := by
    obtain ⟨k, rfl⟩ := he_odd; exact ⟨-(k : ℤ), 1, by push_cast; ring⟩
  have hcop_ep : Nat.Coprime e p := by
    rw [Nat.coprime_comm]
    refine hp.coprime_iff_not_dvd.mpr fun hpe ↦ ?_
    have hpe' : (p : ℤ) ∣ (e : ℤ) := Int.natCast_dvd_natCast.mpr hpe
    have hpf2 : (p : ℤ) ∣ 2 * (f : ℤ) ^ 2 := by
      rw [show 2 * (f : ℤ) ^ 2 = (e : ℤ) ^ 2 - (p : ℤ) by linarith]
      exact dvd_sub (dvd_pow hpe' two_ne_zero) dvd_rfl
    have hpf2_nat : p ∣ 2 * f ^ 2 := Int.natCast_dvd_natCast.mp (by simpa using hpf2)
    have hpf_sq : p ∣ f ^ 2 := (hp.dvd_mul.mp hpf2_nat).resolve_left
      (fun h ↦ absurd (Nat.le_of_dvd (by norm_num) h) (by omega))
    exact hp.not_dvd_one (hcop_ef ▸ Nat.dvd_gcd hpe (hp.dvd_of_dvd_pow hpf_sq))
  obtain ⟨hrk, h4_dvd, h8_iff, h4_iff⟩ :=
    twoRank_and_twoClassNumber_of_even_and_prime_discriminant hp8 hsf (by omega)
      (by omega : (-(2 * (p : ℤ))) % 4 ≠ 1) isEvenPrimeDiscriminant_neg_eight (by ring) he_odd
      (hcop_2e.mul_left (Int.isCoprime_iff_nat_coprime.mpr hcop_ef.symm)) hcop_ep
      (a := 2 * (f : ℤ)) (by linarith)
  rw [legendreSym_eq_biquadResidueTwo_of_sq_sub_two_mul_sq hp8 hf_pos hcop_ef hp_eq]
    at h8_iff h4_iff
  have hnot1 : biquadResidueTwo p ≠ 1 ↔ biquadResidueTwo p = -1 := by
    rcases biquadResidueTwo_eq_one_or_neg_one p with h | h <;> rw [h] <;> simp
  rw [hnot1] at h4_iff
  exact ⟨hrk, h4_dvd, h8_iff, h4_iff⟩

/-- For a prime $p \equiv 1 \pmod 8$, $\mathrm{rank}_2 \mathrm{Cl}(\mathbb{Q}(\sqrt{-2p})) = 1$. -/
theorem twoRank_neg_two_mul_prime_mod_eight_eq_one {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1) :
    ClassGroup.twoRank (𝓞 (quadraticSubfield (-(2 * (p : ℤ))))) = 1 :=
  (scholz_package hp hp8).1

/-- **Scholz (1935) — Divisibility by $4$:** for a prime $p \equiv 1 \pmod 8$,
$4 \mid h_2(\mathbb{Q}(\sqrt{-2p}))$. -/
theorem four_dvd_twoClassNumber_neg_two_mul_prime_mod_eight_eq_one {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 1) :
    4 ∣ twoClassNumber (quadraticSubfield (-(2 * (p : ℤ)))) :=
  (scholz_package hp hp8).2.1

/-- **Scholz (1935, `\cite{Scholz1935}`, `main.tex` line 721):** for a prime $p \equiv 1 \pmod 8$,
$h_2(\mathbb{Q}(\sqrt{-2p})) = 4$ if and only if $\left(\frac{2}{p}\right)_4 = -1$. -/
theorem twoClassNumber_neg_two_mul_prime_mod_eight_eq_one_eq_four_iff {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 1) :
    twoClassNumber (quadraticSubfield (-(2 * (p : ℤ)))) = 4 ↔
      biquadResidueTwo p = -1 :=
  (scholz_package hp hp8).2.2.2

/-- **Scholz (1935) — Divisibility by $8$ equivalence:** for a prime $p \equiv 1 \pmod 8$,
$8 \mid h_2(\mathbb{Q}(\sqrt{-2p}))$ if and only if $\left(\frac{2}{p}\right)_4 = 1$. -/
theorem eight_dvd_twoClassNumber_neg_two_mul_prime_mod_eight_eq_one_iff {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 1) :
    8 ∣ twoClassNumber (quadraticSubfield (-(2 * (p : ℤ)))) ↔
      biquadResidueTwo p = 1 :=
  (scholz_package hp hp8).2.2.1

/-- **Scholz (1935) — Divisibility by $8$:** for a prime $p \equiv 1 \pmod 8$, if
$\left(\frac{2}{p}\right)_4 = 1$, then $8 \mid h_2(\mathbb{Q}(\sqrt{-2p}))$. -/
theorem eight_dvd_twoClassNumber_neg_two_mul_prime_mod_eight_eq_one_of_eq_one {p : ℕ}
    (hp : p.Prime) (hp8 : p % 8 = 1) :
    biquadResidueTwo p = 1 →
      8 ∣ twoClassNumber (quadraticSubfield (-(2 * (p : ℤ)))) :=
  (scholz_package hp hp8).2.2.1.mpr

end Papers.arxiv_1905_01225
