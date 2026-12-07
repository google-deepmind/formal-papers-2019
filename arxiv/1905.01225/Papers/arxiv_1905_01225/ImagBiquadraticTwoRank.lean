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
import PaperLib.NumberTheory.NumberField.RootDiscriminant
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Papers.arxiv_1905_01225.Ambiguous
import Papers.arxiv_1905_01225.NormResidue
import Papers.arxiv_1905_01225.RelativeChevalley
import TauCeti.Algebra.Group.ElementaryTwoQuotient.Basic
import TauCeti.Algebra.Squarefree
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant
import TauCeti.NumberTheory.NumberField.ClassNumber.SmallDiscriminant
import TauCeti.NumberTheory.NumberField.Discriminant.Relative
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.IntegralSqrt
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.NumberField.Quadratic.Splitting
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import TauCeti.RingTheory.Norm.Quadratic

/-!
# McCall–Parry–Ranalli $2$-Rank Formula for $\mathbb{Q}(\sqrt{d}, i)$ (Lemma 5.3)

Formalizes Lemma 5.3 of Azizi–Chems-Eddin–Zekhnini (`arXiv:1905.01225v4`),
determining $\mathrm{rank}_2 \mathrm{Cl}(\mathbb{Q}(\sqrt{d}, i))$ for squarefree integers
$d \notin \{0, 1, -1\}$ in terms of the odd prime divisors of $d$.

## Main declarations

- `Papers.arxiv_1905_01225.twoRank_imagBiquadraticI`: Lemma 5.3.

## Source correspondence

- `main.tex` (`arXiv:1905.01225v4`, Section 5, Lemma 5.3,
  , lines 567–578).
-/

public section

namespace Papers.arxiv_1905_01225

open IntermediateField IsDedekindDomain Module NumberField NumberField.InfinitePlace
  NumberField.Units Polynomial
open scoped NumberField

/-! ### 4. Lemma 5.3 — McCall–Parry–Ranalli $2$-rank formula for $\mathbb{Q}(\sqrt{d}, i)$ -/

private lemma imagBiquadraticI_eq_natAbs (d : ℤ) :
    imagBiquadraticI d = imagBiquadraticI (d.natAbs : ℤ) := by
  rcases le_or_gt 0 d with hd | hd
  · rw [Int.natAbs_of_nonneg hd]
  · apply le_antisymm <;> rw [IntermediateField.adjoin_le_iff] <;> rintro z (rfl | rfl)
    · have hi : Complex.I ∈ imagBiquadraticI (d.natAbs : ℤ) :=
        IntermediateField.subset_adjoin ℚ _ (by simp)
      have hm : csqrtInt (d.natAbs : ℤ) ∈ imagBiquadraticI (d.natAbs : ℤ) :=
        IntermediateField.subset_adjoin ℚ _ (by simp)
      have heq : csqrtInt d = Complex.I * csqrtInt (d.natAbs : ℤ) := by
        rw [csqrtInt_of_neg hd, csqrtInt_of_nonneg (Int.natCast_nonneg _), Int.natAbs_natCast]
      rw [heq]; exact mul_mem hi hm
    · exact IntermediateField.subset_adjoin ℚ _ (by simp)
    · have hi : Complex.I ∈ imagBiquadraticI d :=
        IntermediateField.subset_adjoin ℚ _ (by simp)
      have hm : csqrtInt d ∈ imagBiquadraticI d :=
        IntermediateField.subset_adjoin ℚ _ (by simp)
      have heq : csqrtInt (d.natAbs : ℤ) = -(Complex.I * csqrtInt d) := by
        rw [csqrtInt_of_neg hd, csqrtInt_of_nonneg (Int.natCast_nonneg _), Int.natAbs_natCast]
        ring_nf; simp [Complex.I_sq]
      rw [heq]; exact neg_mem (mul_mem hi hm)
    · exact IntermediateField.subset_adjoin ℚ _ (by simp)

private lemma csqrtInt_neg_one : csqrtInt (-1) = Complex.I := by
  rw [csqrtInt_of_neg (by decide), show (-1 : ℤ).natAbs = 1 from rfl]; simp

private lemma qi_setup :
    let F := quadraticSubfield (-1)
    Module.finrank ℚ F = 2 ∧ NumberField.discr F = -4 ∧ IsGalois ℚ F ∧
      IsTotallyComplex F ∧ IsPrincipalIdealRing (𝓞 F) ∧
      2 ∈ NumberField.ramifiedPrimes F ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 → p ∉ NumberField.ramifiedPrimes F) ∧
      ∃ θ : 𝓞 F, minpoly ℤ θ = X ^ 2 - C (-1) ∧ Algebra.adjoin ℚ {(θ : F)} = ⊤ ∧
        ((θ : F) : ℂ) = Complex.I := by
  intro F
  obtain ⟨hF2, hF_discr, hF_gal⟩ := quadraticSubfield_props squarefree_one.neg (by decide)
  rw [TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one (by omega)] at hF_discr
  have hi_mem : Complex.I ∈ F := by
    rw [← csqrtInt_neg_one]; exact IntermediateField.subset_adjoin ℚ _ (by simp)
  have hF_comp : IsTotallyComplex F :=
    NumberField.isTotallyComplex_of_sq_ratCast_of_neg
      (x := (⟨Complex.I, hi_mem⟩ : F)) (r := -1)
      (Subtype.ext (by simp [Complex.I_sq])) (by norm_num)
  have hF_pid : IsPrincipalIdealRing (𝓞 F) :=
    TauCeti.NumberField.isPrincipalIdealRing_of_finrank_eq_two_of_natAbs_discr_le_nine
      hF2 (by rw [hF_discr]; decide)
  have h2F : 2 ∈ NumberField.ramifiedPrimes F :=
    (NumberField.mem_ramifiedPrimes_iff_dvd_discr Nat.prime_two).mpr (by rw [hF_discr]; decide)
  have hodd_F : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∉ NumberField.ramifiedPrimes F := fun p hp hp2 h ↦ by
    rw [NumberField.mem_ramifiedPrimes_iff_dvd_discr hp, hF_discr] at h
    have hdvd : p ∣ 2 ^ 2 := by
      have h0 := Int.dvd_natAbs.mpr h
      rw [← Int.natCast_dvd_natCast]
      simpa using h0
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd with ⟨k, hk2, hk⟩
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · simp only [pow_zero] at hk; exact hp.ne_one hk
    · simp only [pow_one] at hk; exact hp2 hk
    · rw [hk] at hp; exact absurd hp (by decide)
  let iF_K : F := ⟨Complex.I, hi_mem⟩
  have hiF_sq : iF_K ^ 2 = algebraMap ℤ F (-1) := Subtype.ext (by simp [iF_K, Complex.I_sq])
  have hiF_nsq : ¬ IsSquare ((-1 : ℤ) : ℚ) := not_isSquare_of_neg (by norm_num)
  let θ : 𝓞 F := NumberField.integralSqrt hiF_sq
  have hmin : minpoly ℤ θ = X ^ 2 - C (-1) := NumberField.minpoly_integralSqrt hiF_sq hiF_nsq
  have hgen : Algebra.adjoin ℚ {(θ : F)} = ⊤ :=
    TauCeti.Multiquadratic.adjoin_integralSqrt_eq_top hF2 hiF_sq hiF_nsq
  have hθC : ((θ : F) : ℂ) = Complex.I := by
    simp [θ, iF_K, NumberField.algebraMap_integralSqrt]
  exact ⟨hF2, hF_discr, hF_gal, hF_comp, hF_pid, h2F, hodd_F, θ, hmin, hgen, hθC⟩

/-- **Lemma 5.3 (, McCall–Parry–Ranalli):** for a squarefree integer
$d \notin \{0, 1, -1\}$, let $S$ be the set of odd primes dividing $d$ and
$S_0 = \{p \in S : p \equiv 1 \pmod 4\}$, with cardinalities $s = \lvert S \rvert$ and
$s_0 = \lvert S_0 \rvert$. Then $\mathrm{rank}_2 \mathrm{Cl}(\mathbb{Q}(\sqrt{d}, i))$ equals
$s + s_0$ if $2 \mid d$ and $\forall p \in S_0, p \equiv 1 \pmod 8$; $s + s_0 - 1$ if either
$2 \mid d$ with some $p \in S_0$ satisfying $p \equiv 5 \pmod 8$, or $2 \nmid d$ with
$\forall p \in S_0, p \equiv 1 \pmod 8$; and $s + s_0 - 2$ if $2 \nmid d$ with some
$p \in S_0$ satisfying $p \equiv 5 \pmod 8$. -/
theorem twoRank_imagBiquadraticI {d : ℤ} (hsf : Squarefree d)
    (hd : d ≠ 0 ∧ d ≠ 1 ∧ d ≠ -1) :
    let S := d.natAbs.primeFactors.filter (· ≠ 2)
    let S₀ := S.filter (fun p ↦ p % 4 = 1)
    let s := S.card
    let s₀ := S₀.card
    (Even d → (∀ p ∈ S₀, p % 8 = 1) →
      ClassGroup.twoRank (𝓞 (imagBiquadraticI d)) = s + s₀) ∧
    (((Even d ∧ ∃ p ∈ S₀, p % 8 = 5) ∨ (Odd d ∧ ∀ p ∈ S₀, p % 8 = 1)) →
      ClassGroup.twoRank (𝓞 (imagBiquadraticI d)) = s + s₀ - 1) ∧
    (Odd d → (∃ p ∈ S₀, p % 8 = 5) →
      ClassGroup.twoRank (𝓞 (imagBiquadraticI d)) = s + s₀ - 2) := by
  classical
  intro S S₀ s s₀
  rw [imagBiquadraticI_eq_natAbs d]
  set m : ℤ := (d.natAbs : ℤ)
  have hm_pos : 0 < m := by omega
  have hm_gt : 1 < m.natAbs := by
    have hna : m.natAbs = d.natAbs := Int.natAbs_natCast d.natAbs
    rw [hna]; omega
  have hm_ne1 : m ≠ 1 := by omega
  have hm_sf : Squarefree m := by
    change Squarefree (d.natAbs : ℤ)
    rw [← Int.squarefree_natAbs, Int.natAbs_natCast]
    exact Int.squarefree_natAbs.mpr hsf
  have hnegm_sf : Squarefree (-m) := hm_sf.neg
  have hnegm_ne1 : -m ≠ 1 := by omega
  let F := quadraticSubfield (-1)
  let E := imagBiquadraticI m
  obtain ⟨hF2, hF_discr, hF_gal, hF_comp, hF_pid, h2F, hodd_F, θF, hminF, hgenF, hθFC⟩ := qi_setup
  have hFE : F ≤ E := by
    rw [IntermediateField.adjoin_le_iff]; rintro z rfl
    rw [csqrtInt_neg_one]; exact IntermediateField.subset_adjoin ℚ _ (by simp)
  let _ : Algebra F E := (IntermediateField.inclusion hFE).toAlgebra
  let _ : IsScalarTower ℚ F E := IsScalarTower.of_algHom (IntermediateField.inclusion hFE)
  have hE_eq : E = IntermediateField.adjoin ℚ ({Complex.I, csqrtInt m} : Set ℂ) := by
    change IntermediateField.adjoin ℚ ({csqrtInt m, Complex.I} : Set ℂ) = _
    congr 1; ext z; simp [or_comm]
  have hI_sq' : (Complex.I : ℂ) ^ 2 = ((-1 : ℤ) : ℂ) := by simp [Complex.I_sq]
  obtain ⟨hE4, hE_gal⟩ := biquadratic_adjoin_props (m := -1) (d := m) hI_sq'
    squarefree_one.neg (by decide) hm_sf hm_ne1 (by simpa using hnegm_sf) (by simpa using hnegm_ne1)
  rw [← hE_eq] at hE4 hE_gal
  have _ : IsGalois F E := IsGalois.tower_top_of_isGalois ℚ F E
  have hEF2 : Module.finrank F E = 2 := by
    have hmul := Module.finrank_mul_finrank ℚ F E; rw [hF2, hE4] at hmul; omega
  have hE_comp : IsTotallyComplex E :=
    NumberField.isTotallyComplex_of_sq_ratCast_of_neg
      (x := (⟨Complex.I, IntermediateField.subset_adjoin ℚ _ (by simp)⟩ : E))
      (r := -1) (Subtype.ext (by simp [Complex.I_sq])) (by norm_num)
  have hinf0 : {v : InfinitePlace F | ¬ v.IsUnramifiedIn E}.ncard = 0 := by
    have hunr := NumberField.IsTotallyComplex.isUnramifiedAtInfinitePlaces (k := F) (K := E)
    have hemp : {v : InfinitePlace F | ¬ v.IsUnramifiedIn E} = ∅ := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      intro w _; exact hunr.isUnramified w
    rw [hemp, Set.ncard_empty]
  have hdiscr_E : NumberField.discr E =
      (-4) * TauCeti.Multiquadratic.fundamentalDiscriminant m *
        TauCeti.Multiquadratic.fundamentalDiscriminant (-m) := by
    rw [discr_biquadratic_adjoin hI_sq' (csqrtInt_sq m) squarefree_one.neg (by decide)
        hm_sf hm_ne1 (by simpa using hnegm_sf) (by simpa using hnegm_ne1) hE_eq,
      TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one (by omega),
      show (-1 : ℤ) * m = -m by ring]
    ring
  have hdiscr_val : (Even d ∧ NumberField.discr E = 64 * m ^ 2) ∨
      (Odd d ∧ NumberField.discr E = 16 * m ^ 2) := by
    rcases Int.even_or_odd d with hev | hodd
    · left
      have hm_ev : Even m := by
        obtain ⟨k, rfl⟩ := hev
        refine ⟨k.natAbs, ?_⟩
        change ((k + k).natAbs : ℤ) = (k.natAbs : ℤ) + (k.natAbs : ℤ)
        rw [show k + k = 2 * k by ring, Int.natAbs_mul]; norm_num; ring
      have hm4 : m % 4 ≠ 1 := by obtain ⟨k, hk⟩ := hm_ev; omega
      have hnegm4 : (-m) % 4 ≠ 1 := by obtain ⟨k, hk⟩ := hm_ev; omega
      refine ⟨hev, ?_⟩
      rw [hdiscr_E, TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one hm4,
        TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one hnegm4]
      ring
    · right
      have hm_odd : Odd m := by
        obtain ⟨k, hk⟩ := Int.natAbs_odd.mpr hodd
        exact ⟨k, by change (d.natAbs : ℤ) = _; omega⟩
      refine ⟨hodd, ?_⟩
      rcases (by obtain ⟨k, hk⟩ := hm_odd; omega : m % 4 = 1 ∨ m % 4 = 3) with h1 | h3
      · rw [hdiscr_E, TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_eq_one h1,
          TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one (by omega)]
        ring
      · rw [hdiscr_E, TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one (by omega),
          TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_eq_one (by omega)]
        ring
  have hrel_even_iff : 2 ∣ Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 E)) ↔ Even d := by
    have hpow := NumberField.natAbs_discr_eq_pow_mul_absNorm_relDiscr F E
    rw [hEF2, hF_discr, show (-4 : ℤ).natAbs ^ 2 = 16 by decide] at hpow
    rcases hdiscr_val with ⟨hev, hE64⟩ | ⟨hodd, hE16⟩
    · have h16 : Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 E)) = 4 * m.natAbs ^ 2 := by
        have hnat : (64 * m ^ 2).natAbs = 16 * (4 * m.natAbs ^ 2) := by
          rw [Int.natAbs_mul, Int.natAbs_pow]; norm_num; ring
        rw [hE64, hnat] at hpow
        omega
      rw [h16]; exact ⟨fun _ ↦ hev, fun _ ↦ ⟨2 * m.natAbs ^ 2, by ring⟩⟩
    · have h16 : Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 E)) = m.natAbs ^ 2 := by
        have hnat : (16 * m ^ 2).natAbs = 16 * m.natAbs ^ 2 := by
          rw [Int.natAbs_mul, Int.natAbs_pow]; norm_num
        rw [hE16, hnat] at hpow
        omega
      rw [h16]
      have hm_odd_nat : Odd m.natAbs := by
        change Odd (d.natAbs : ℤ).natAbs
        rw [Int.natAbs_natCast]
        exact Int.natAbs_odd.mpr hodd
      have hndvd2 : ¬ 2 ∣ m.natAbs ^ 2 := fun h2 ↦
        (Nat.not_even_iff_odd.mpr hm_odd_nat)
          (even_iff_two_dvd.mpr (Nat.prime_two.dvd_of_dvd_pow h2))
      have hnot_ev : ¬ Even d := Int.not_even_iff_odd.mpr hodd
      tauto
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hS_ne2 : ∀ p ∈ S, p ≠ 2 := fun p hp ↦ (Finset.mem_filter.mp hp).2
  have hE_odd : ∀ p : ℕ, p.Prime → p ≠ 2 → (p ∈ NumberField.ramifiedPrimes E ↔ p ∈ S) := by
    intro p hp hp2
    rw [NumberField.mem_ramifiedPrimes_iff_dvd_discr hp]
    have hdvd16 : (p : ℤ) ∣ NumberField.discr E ↔ p ∣ m.natAbs := by
      have hcop2 : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
      rcases hdiscr_val with ⟨_, hE64⟩ | ⟨_, hE16⟩
      · rw [hE64, ← Int.dvd_natAbs, Int.natAbs_mul, Int.natAbs_pow, Int.natCast_dvd_natCast,
          show (64 : ℤ).natAbs = 2 ^ 6 by decide, (hcop2.pow_right 6).dvd_mul_left]
        exact ⟨fun h ↦ hp.dvd_of_dvd_pow h, fun h ↦ dvd_pow h (by norm_num)⟩
      · rw [hE16, ← Int.dvd_natAbs, Int.natAbs_mul, Int.natAbs_pow, Int.natCast_dvd_natCast,
          show (16 : ℤ).natAbs = 2 ^ 4 by decide, (hcop2.pow_right 4).dvd_mul_left]
        exact ⟨fun h ↦ hp.dvd_of_dvd_pow h, fun h ↦ dvd_pow h (by norm_num)⟩
    have hm_na : m.natAbs = d.natAbs := Int.natAbs_natCast d.natAbs
    rw [hdvd16, hm_na, Finset.mem_filter, Nat.mem_primeFactors]
    exact ⟨fun h ↦ ⟨⟨hp, h, by omega⟩, hp2⟩, fun h ↦ h.1.2.1⟩
  have ht_fin : (TauCeti.NumberField.ramifiedSupport F E).card =
      s + s₀ + (if Even d then 1 else 0) := by
    rw [card_ramifiedSupport_of_ramifiedPrimes_two hF2 h2F hodd_F hS_prime hS_ne2 hE_odd]
    have h2ite : (if 2 ∣ Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 E)) then 1 else 0) =
        if Even d then 1 else 0 := by
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hrel_even_iff.mp h1) h2
      · exact absurd (hrel_even_iff.mpr h2) h1
      · rfl
    have hsum : ∑ p ∈ S, (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 F)).ncard =
        ∑ p ∈ S, (1 + if p % 4 = 1 then 1 else 0) := by
      refine Finset.sum_congr rfl fun p hpS ↦ ?_
      have hp : p.Prime := hS_prime p hpS
      have hp2 : p ≠ 2 := hS_ne2 p hpS
      have : Fact p.Prime := ⟨hp⟩
      have hcop : ¬ (p : ℤ) ∣ (-1 : ℤ) := fun hdvd ↦ by
        have hd1 : (p : ℤ) ∣ 1 := by simpa using hdvd
        have hle := Int.le_of_dvd one_pos hd1
        have hp2_le := hp.two_le
        omega
      have h12 := NumberField.ncard_primesOver_eq_one_or_eq_two hF2 p
      have hiff := NumberField.ncard_primesOver_quadratic_iff hminF hgenF hp2 hcop
      rw [hF2, legendreSym.at_neg_one hp2, ZMod.χ₄_nat_eq_if_mod_four] at hiff
      have hodd_p : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr hp2
      by_cases h4 : p % 4 = 1
      · have hnc : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 F)).ncard = 2 := by
          change ((Ideal.span {(p : ℤ)}).primesOver (𝓞 (quadraticSubfield (-1)))).ncard = 2
          rw [hiff]
          simp [hodd_p, h4]
        change ((Ideal.span {(p : ℤ)}).primesOver (𝓞 F)).ncard = _
        rw [hnc, ite_eq_left h4]
      · have h3 : p % 4 = 3 := by omega
        have hnc : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 F)).ncard ≠ 2 := by
          change ((Ideal.span {(p : ℤ)}).primesOver (𝓞 (quadraticSubfield (-1)))).ncard ≠ 2
          rw [ne_eq, hiff]
          simp [hodd_p, h3]
        change ((Ideal.span {(p : ℤ)}).primesOver (𝓞 F)).ncard = _
        have hnc1 : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 F)).ncard = 1 := by
          change ((Ideal.span {(p : ℤ)}).primesOver (𝓞 (quadraticSubfield (-1)))).ncard = 1
          omega
        rw [hnc1, ite_eq_right h4, add_zero]
    rw [h2ite, hsum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      ← Finset.sum_filter (p := fun p ↦ p % 4 = 1), Finset.sum_const, smul_eq_mul, mul_one]
    change (if Even d then 1 else 0) + (s + s₀) = s + s₀ + if Even d then 1 else 0
    omega
  let uI : (𝓞 F)ˣ := Units.mkOfMulEqOne θF (-θF) (by
    rw [mul_neg, ← pow_two, NumberField.gen_sq hminF]; simp)
  have huI_val : (uI : 𝓞 F) = θF := rfl
  have huI_sq : uI ^ 2 = -1 := Units.ext (by
    change (θF : 𝓞 F) ^ 2 = -1; rw [NumberField.gen_sq hminF]; simp)
  have hcard4 : Nat.card (𝓞 F)ˣ = 4 := by
    have hcu := TauCeti.NumberField.Units.card_units_of_isTotallyComplex_of_discr hF2
    rw [hF_discr, ite_eq_left rfl] at hcu
    exact hcu
  have _ : Finite (𝓞 F)ˣ := Nat.finite_of_card_ne_zero (by rw [hcard4]; decide)
  have hsq_idx : (Subgroup.square (𝓞 F)ˣ).index = 2 := by
    rw [← TauCeti.card_elementaryTwoQuotient_eq_index_square,
      TauCeti.card_elementaryTwoQuotient_eq_card_twoTorsion]
    let e2 : {g : (𝓞 F)ˣ // g ^ 2 = 1} ≃ Bool :=
      { toFun := fun g ↦ decide (g.1 = 1)
        invFun := fun b ↦ if b then ⟨1, one_pow 2⟩ else ⟨-1, by simp⟩
        left_inv := fun ⟨g, hg⟩ ↦ by
          have hgO : (g : 𝓞 F) ^ 2 = 1 := by
            have h := congrArg (fun x : (𝓞 F)ˣ ↦ (x : 𝓞 F)) hg; simpa [pow_two] using h
          rcases sq_eq_one_iff.mp hgO with h1 | hm1
          · simp [show g = 1 from Units.ext h1]
          · simp [show g = -1 from Units.ext hm1]
        right_inv := fun b ↦ by
          cases b
          · have hne : (-1 : (𝓞 F)ˣ) ≠ 1 := fun h ↦ by
              have h0 := congrArg (fun x : (𝓞 F)ˣ ↦ ((x : F) : ℂ)) h; norm_num at h0
            simp [hne]
          · simp }
    exact (Nat.card_congr e2).trans (by simp)
  have huI_top : Subgroup.zpowers uI = ⊤ := by
    have huI_ne1 : uI ≠ 1 := fun h ↦ by
      have h0 := congrArg (fun x : (𝓞 F)ˣ ↦ ((x : F) : ℂ)) h
      change ((θF : F) : ℂ) = 1 at h0
      rw [hθFC] at h0
      exact absurd (congrArg Complex.im h0) (by norm_num)
    have huI_sq_ne1 : uI ^ 2 ≠ 1 := by
      rw [huI_sq]; intro h
      have h0 := congrArg (fun x : (𝓞 F)ˣ ↦ ((x : F) : ℂ)) h; norm_num at h0
    have hord : orderOf uI = 4 := by
      have hdvd : orderOf uI ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr (by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, huI_sq]; norm_num)
      have hle4 := Nat.le_of_dvd (by norm_num) hdvd
      have hpos := orderOf_pos uI
      interval_cases h : orderOf uI
      · exact absurd (orderOf_eq_one_iff.mp h) huI_ne1
      · exact absurd (h ▸ pow_orderOf_eq_one uI) huI_sq_ne1
      · norm_num [h] at hdvd
      · rfl
    exact Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord, hcard4])
  have hidx_iff :
      (relUnitNormSubgroup F E).index = if uI ∈ relUnitNormSubgroup F E then 1 else 2 := by
    have hle := square_le_relUnitNormSubgroup hEF2
    have hdvd : (relUnitNormSubgroup F E).index ∣ 2 := by
      rw [← hsq_idx]; exact Subgroup.index_dvd_of_le hle
    have hle2 := Nat.le_of_dvd (by norm_num) hdvd
    have hpos : 0 < (relUnitNormSubgroup F E).index :=
      Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at hdvd; norm_num at hdvd
    split_ifs with huI_in
    · rw [Subgroup.index_eq_one, eq_top_iff, ← huI_top, Subgroup.zpowers_le]; exact huI_in
    · have hne1 : (relUnitNormSubgroup F E).index ≠ 1 := fun h1 ↦ by
        rw [Subgroup.index_eq_one] at h1
        exact huI_in (h1.symm ▸ Subgroup.mem_top uI)
      omega
  have hnorm_iff : uI ∈ relUnitNormSubgroup F E ↔
      ∀ v ∈ TauCeti.NumberField.ramifiedSupport F E,
        quadNormResidue v (ringOfIntegersUnit uI) (intUnit F m hm_sf.ne_zero) = 1 := by
    let θE : E := ⟨csqrtInt m, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
    have hθE_sq : θE ^ 2 = algebraMap ℤ E m := Subtype.ext (by simp [θE, csqrtInt_sq])
    have hgenE : IntermediateField.adjoin F {θE} = ⊤ :=
      quadratic_adjoin_top_of_biquad hFE hE_eq
        (by rw [← csqrtInt_neg_one]; exact IntermediateField.subset_adjoin ℚ _ (by simp))
    have hI : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F))
          ((ringOfIntegersUnit uI : Fˣ) : F) ∈
        Set.range (PaperLib.FractionalIdeal.relNorm (𝓞 F) F (S := 𝓞 E) (L := E)) :=
      ⟨1, by rw [map_one, coe_ringOfIntegersUnit, RingOfIntegers.coe_eq_algebraMap,
        ← FractionalIdeal.coeIdeal_span_singleton, Ideal.span_singleton_eq_top.mpr uI.isUnit,
        FractionalIdeal.coeIdeal_top]⟩
    rw [mem_relUnitNormSubgroup_iff]
    simpa only [coe_ringOfIntegersUnit, ← RingOfIntegers.coe_eq_algebraMap] using
      exists_norm_eq_iff_forall_ramified_quadNormResidue_eq_one hm_pos hm_sf hθE_sq hgenE
        (ringOfIntegersUnit uI) hI
  have hodd_sym : ∀ {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpm : (p : ℤ) ∣ m)
      {v : HeightOneSpectrum (𝓞 F)} (hpv : (p : 𝓞 F) ∈ v.asIdeal),
      quadNormResidue v (ringOfIntegersUnit uI) (intUnit F m hm_sf.ne_zero) = 1 ↔
        (p % 4 = 3 ∨ p % 8 = 1) := by
    intro p hp hp2 hpm v hpv
    rw [quadNormResidue_unit_d_eq_prime_gen hm_pos hm_sf uI hp hp2 (hodd_F p hp hp2) hpm hpv,
      quadNormResidue_unit_prime_eq_one_iff_isSquare_gen hp hp2 (hodd_F p hp hp2) hpv uI]
    have : Fact p.Prime := ⟨hp⟩
    let _ : Field (𝓞 F ⧸ v.asIdeal) := @Ideal.Quotient.field _ _ v.asIdeal v.isMaximal
    have := charP_quotient_gen hp hpv
    have hrchar : ringChar (𝓞 F ⧸ v.asIdeal) ≠ 2 := by
      rw [ringChar.eq (𝓞 F ⧸ v.asIdeal) p]; exact hp2
    have hcop : ¬ (p : ℤ) ∣ (-1 : ℤ) := fun hdvd ↦ by
      have hd1 : (p : ℤ) ∣ 1 := by simpa using hdvd
      have hle := Int.le_of_dvd one_pos hd1
      have hp2_le := hp.two_le
      omega
    have hcard := natCard_quotient_of_quadratic_odd_prime hF2 hminF hgenF hp hp2 hcop
      (hodd_F p hp hp2) hpv
    have hfin : Finite (𝓞 F ⧸ v.asIdeal) := Nat.finite_of_card_ne_zero (by
      rw [hcard]; exact pow_ne_zero _ hp.ne_zero)
    let _ : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
    have hsq_iff := FiniteField.isSquare_iff hrchar
      (uI.isUnit.map (Ideal.Quotient.mk v.asIdeal)).ne_zero
    rw [Fintype.card_eq_nat_card, hcard] at hsq_iff
    have hbar_sq : (Ideal.Quotient.mk v.asIdeal (uI : 𝓞 F)) ^ 2 = -1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, huI_sq, Units.val_neg, Units.val_one,
        map_neg, map_one]
    have hodd_p : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr hp2
    rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_eq_if_mod_four] at hsq_iff
    rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h4 | h4
    · have hleg1 : (if p % 2 = 0 then (0 : ℤ) else if p % 4 = 1 then 1 else -1) = 1 := by
        simp [hodd_p, h4]
      simp only [hleg1, ↓reduceIte, pow_one] at hsq_iff
      rw [hsq_iff, show p / 2 = 2 * ((p - 1) / 4) by omega, pow_mul, hbar_sq]
      rcases (by omega : p % 8 = 1 ∨ p % 8 = 5) with h8 | h8
      · have hev : Even ((p - 1) / 4) := ⟨(p - 1) / 8, by omega⟩
        rw [Even.neg_one_pow hev]; simp [h8]
      · have hodd_q : Odd ((p - 1) / 4) := ⟨(p - 5) / 8, by omega⟩
        rw [Odd.neg_one_pow hodd_q]
        have hne1 : (-1 : 𝓞 F ⧸ v.asIdeal) ≠ 1 := neg_one_ne_one_quotient_gen hp hp2 hpv
        simp [hne1, h8, h4]
    · have hleg : ¬ (if p % 2 = 0 then (0 : ℤ) else if p % 4 = 1 then 1 else -1) = 1 := by
        simp [hodd_p, h4]
      simp only [hleg, ↓reduceIte] at hsq_iff
      rw [hsq_iff]
      have hdiv4 : p ^ 2 / 2 = 2 * ((p ^ 2 - 1) / 4) := by
        obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by omega⟩
        rw [hk, show (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 by ring]; omega
      have hev : Even ((p ^ 2 - 1) / 4) := by
        obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by omega⟩
        have hkk : Even (k * (k + 1)) := by
          rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
          · exact ⟨r * (2 * r + 1), by ring⟩
          · exact ⟨(2 * r + 1) * (r + 1), by ring⟩
        obtain ⟨c, hc⟩ := hkk
        rw [hk, show (2 * k + 1) ^ 2 - 1 = 4 * (k * (k + 1)) by
          rw [show (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 by ring]; omega, hc]
        exact ⟨c, by omega⟩
      rw [hdiv4, pow_mul, hbar_sq, Even.neg_one_pow hev]
      simp [h4]
  have huI_norm_iff : uI ∈ relUnitNormSubgroup F E ↔ ∀ p ∈ S₀, p % 8 = 1 := by
    constructor
    · intro hin p hpS0
      have hpS : p ∈ S := (Finset.mem_filter.mp hpS0).1
      have hp4 : p % 4 = 1 := (Finset.mem_filter.mp hpS0).2
      have hp : p.Prime := hS_prime p hpS
      have hp2 : p ≠ 2 := hS_ne2 p hpS
      obtain ⟨P, hP_prime, hP_ne, hP_over⟩ :=
        NumberField.exists_prime_ne_zero_liesOver (K := F) p hp
      let v : HeightOneSpectrum (𝓞 F) := ⟨P, hP_prime, hP_ne⟩
      have hpv : (p : 𝓞 F) ∈ v.asIdeal := by
        have hm : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.mem_span_singleton_self _
        rw [hP_over.over] at hm; simpa using hm
      have hv_ram : v ∈ TauCeti.NumberField.ramifiedSupport F E :=
        (odd_mem_ramifiedSupport_iff_mem_ramifiedPrimes hp (hodd_F p hp hp2) hP_over).mpr
          ((hE_odd p hp hp2).mpr hpS)
      have hpm : (p : ℤ) ∣ m :=
        Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpS).1)
      have h1 := (hodd_sym hp hp2 hpm hpv).mp (hnorm_iff.mp hin v hv_ram)
      omega
    · intro hall1
      rw [hnorm_iff]
      have hodd_ok : ∀ v : HeightOneSpectrum (𝓞 F),
          (2 : 𝓞 F) ∉ v.asIdeal →
          quadNormResidue v (ringOfIntegersUnit uI) (intUnit F m hm_sf.ne_zero) = 1 := by
        intro v hv2
        have _ : v.asIdeal.IsPrime := v.isPrime; have _ : NeZero v.asIdeal := ⟨v.ne_bot⟩
        let p : ℕ := Ideal.absNorm (v.asIdeal.under ℤ)
        have hp : p.Prime := Nat.absNorm_under_prime v.asIdeal
        have hover : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
          Int.liesOver_span_absNorm v.asIdeal
        have hpv : (p : 𝓞 F) ∈ v.asIdeal := by
          have hm : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.mem_span_singleton_self _
          rw [hover.over] at hm; simpa using hm
        have hp2 : p ≠ 2 := fun hp_eq ↦ by
          rw [hp_eq] at hpv; exact hv2 (by simpa using hpv)
        by_cases hpm : (p : ℤ) ∣ m
        · have hpd : p ∣ d.natAbs := by
            have hpm' : p ∣ m.natAbs := Int.natCast_dvd.mp hpm
            rwa [Int.natAbs_natCast] at hpm'
          have hpS : p ∈ S := Finset.mem_filter.mpr
            ⟨Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩, hp2⟩
          have hodd_p : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr hp2
          rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h4 | h4
          · exact (hodd_sym hp hp2 hpm hpv).mpr
              (.inr (hall1 p (Finset.mem_filter.mpr ⟨hpS, h4⟩)))
          · exact (hodd_sym hp hp2 hpm hpv).mpr (.inl h4)
        · obtain ⟨-, -, hval2⟩ := odd_prime_ramification_facts hp hp2 (hodd_F p hp hp2) hpv
          have hm_notMem : (m : 𝓞 F) ∉ v.asIdeal := fun hmem ↦
            hpm (by rw [← Ideal.mem_span_singleton, hover.over, Ideal.mem_under]; simpa using hmem)
          have hval_m : v.valuation F (intUnit F m hm_sf.ne_zero : F) = 1 := by
            simpa only [coe_intUnit, map_intCast] using
              (v.valuation_eq_one_iff_notMem (K := F)).mpr hm_notMem
          have hval_u : v.valuation F (ringOfIntegersUnit uI : F) = 1 := by
            have hu_notMem : (uI : 𝓞 F) ∉ v.asIdeal := fun hmem ↦
              v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem v.asIdeal hmem uI.isUnit)
            simpa only [coe_ringOfIntegersUnit, ← RingOfIntegers.coe_eq_algebraMap] using
              (v.valuation_eq_one_iff_notMem (K := F)).mpr hu_notMem
          exact quadNormResidue_eq_one_of_valuation_two_eq_one hval2 hval_u hval_m
      intro v hv_ram
      by_cases hv2 : (2 : 𝓞 F) ∈ v.asIdeal
      · have hprod := finprod_quadNormResidue_eq_one_of_isTotallyComplex (k := F)
          (ringOfIntegersUnit uI) (intUnit F m hm_sf.ne_zero)
        have hsingle : (∏ᶠ w : HeightOneSpectrum (𝓞 F),
            quadNormResidue w (ringOfIntegersUnit uI) (intUnit F m hm_sf.ne_zero)) =
            quadNormResidue v (ringOfIntegersUnit uI) (intUnit F m hm_sf.ne_zero) := by
          refine finprod_eq_single _ v fun w hw_ne ↦ hodd_ok w fun hw2 ↦ hw_ne ?_
          have hw_over : w.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) :=
            (Ideal.liesOver_span_iff w.isPrime.ne_top Int.prime_two).mpr (by simpa using hw2)
          have hv_over : v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) :=
            (Ideal.liesOver_span_iff v.isPrime.ne_top Int.prime_two).mpr (by simpa using hv2)
          have _ : v.asIdeal.IsPrime := v.isPrime
          have hsing := NumberField.primesOver_eq_singleton_of_mem_ramifiedPrimes hF2 h2F v.asIdeal
          have hw_in : w.asIdeal ∈ (Ideal.span {(2 : ℤ)}).primesOver (𝓞 F) := ⟨w.isPrime, hw_over⟩
          change w.asIdeal ∈ (Ideal.span {((2 : ℕ) : ℤ)}).primesOver (𝓞 F) at hw_in
          rw [hsing, Set.mem_singleton_iff] at hw_in
          exact HeightOneSpectrum.ext hw_in
        rwa [hsingle] at hprod
      · exact hodd_ok v hv2
  have hchevalley := two_pow_twoRank_mul_index_eq_two_pow hEF2
  rw [ht_fin, hinf0, add_zero, hidx_iff, huI_norm_iff] at hchevalley
  have hs0_le : s₀ ≤ s := Finset.card_le_card (Finset.filter_subset _ _)
  refine ⟨fun hev hall1 ↦ ?_, fun hmid ↦ ?_, fun hodd hex5 ↦ ?_⟩
  · rw [ite_eq_left hev, ite_eq_left hall1, mul_one,
      show s + s₀ + 1 - 1 = s + s₀ by omega] at hchevalley
    exact Nat.pow_right_injective (by norm_num) hchevalley
  · rcases hmid with ⟨hev, p, hpS0, hp8⟩ | ⟨hodd, hall1⟩
    · have hnot1 : ¬ ∀ q ∈ S₀, q % 8 = 1 := fun h ↦ by have := h p hpS0; omega
      have hs0_pos : 1 ≤ s₀ := Finset.card_pos.mpr ⟨p, hpS0⟩
      rw [ite_eq_left hev, ite_eq_right hnot1,
        show s + s₀ + 1 - 1 = s + s₀ by omega] at hchevalley
      have hchevalley' : 2 ^ (ClassGroup.twoRank (𝓞 E) + 1) = 2 ^ (s + s₀) := by
        rw [pow_add, pow_one]; exact hchevalley
      have heq := Nat.pow_right_injective (by norm_num) hchevalley'
      have h1le : 1 ≤ s + s₀ := by omega
      change ClassGroup.twoRank (𝓞 E) = s + s₀ - 1
      omega
    · have hnot_ev : ¬ Even d := Int.not_even_iff_odd.mpr hodd
      have hs_pos : 1 ≤ s := by
        by_contra hlt
        have hS_emp : S = ∅ := Finset.card_eq_zero.mp (by omega)
        have hpf_emp : m.natAbs.primeFactors = ∅ := by
          ext q; constructor
          · intro hq
            have hq_na : q ∈ d.natAbs.primeFactors := by
              rwa [Int.natAbs_natCast] at hq
            have hq2 : q ≠ 2 := by
              rintro rfl
              have h2d : (2 : ℤ) ∣ d :=
                Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hq_na)
              exact hnot_ev (even_iff_two_dvd.mpr h2d)
            have hmem : q ∈ S := Finset.mem_filter.mpr ⟨hq_na, hq2⟩
            rw [hS_emp] at hmem; simp at hmem
          · simp
        rw [Nat.primeFactors_eq_empty] at hpf_emp; omega
      rw [ite_eq_right hnot_ev, add_zero, ite_eq_left hall1, mul_one] at hchevalley
      exact Nat.pow_right_injective (by norm_num) hchevalley
  · have hnot_ev : ¬ Even d := Int.not_even_iff_odd.mpr hodd
    obtain ⟨p, hpS0, hp8⟩ := hex5
    have hnot1 : ¬ ∀ q ∈ S₀, q % 8 = 1 := fun h ↦ by have := h p hpS0; omega
    have hs0_pos : 1 ≤ s₀ := Finset.card_pos.mpr ⟨p, hpS0⟩
    have h2le : 2 ≤ s + s₀ := by omega
    rw [ite_eq_right hnot_ev, add_zero, ite_eq_right hnot1] at hchevalley
    have hchevalley' : 2 ^ (ClassGroup.twoRank (𝓞 E) + 1) = 2 ^ (s + s₀ - 1) := by
      rw [pow_add, pow_one]; exact hchevalley
    have heq := Nat.pow_right_injective (by norm_num) hchevalley'
    change ClassGroup.twoRank (𝓞 E) = s + s₀ - 2
    omega


end Papers.arxiv_1905_01225
