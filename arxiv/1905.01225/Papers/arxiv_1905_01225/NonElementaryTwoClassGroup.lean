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

import Papers.arxiv_1905_01225.BrownScholz
import Papers.arxiv_1905_01225.ImagBiquadraticTwoRank
import Papers.arxiv_1905_01225.QuadraticTwoPart
import Papers.arxiv_1905_01225.RealSqrtTwoBiquadraticTwoRank
import Papers.arxiv_1905_01225.RelativeKurodaQi
import Papers.arxiv_1905_01225.TwoRankClassification
import Papers.arxiv_1905_01225.UnitGroup
import TauCeti.RingTheory.ClassGroup.ElementaryTwoQuotient

/-!
# Section 5.3 Non-Elementary Cases (Propositions 5.8, 5.9, and 5.10)

Formalizes Propositions 5.8, 5.9, and 5.10 of Azizi–Chems-Eddin–Zekhnini
(`arXiv:1905.01225v4`, Section 5.3), under standard Lean axioms:

- Proposition 5.8: for prime
  $p \equiv 1 \pmod 8$, $h_2(L_p) = h_2(-2p)$ iff
  $\left(\frac{2}{p}\right)_4 \ne \left(\frac{p}{2}\right)_4$, and
  $\mathrm{Cl}_2(L_p) = (2, 2)$ iff $p \equiv 1 \pmod{16}$ and
  $\left(\frac{2}{p}\right)_4 \ne \left(\frac{p}{2}\right)_4$.
- Proposition 5.9: for distinct primes $p_1 \ne p_2$ with
  $p_1 \equiv p_2 \equiv 5 \pmod 8$, $8 \mid h_2(L_{p_1 p_2})$ and
  $\mathrm{Cl}_2(L_{p_1 p_2}) \ne (2, 2)$.
- Proposition 5.10: for distinct primes $q_1 \ne q_2$ with
  $q_1 \equiv q_2 \equiv 3 \pmod 8$, $8 \mid h_2(L_{q_1 q_2})$ and
  $\mathrm{Cl}_2(L_{q_1 q_2}) \ne (2, 2)$.

## Main declarations

- `Papers.arxiv_1905_01225.twoClassNumber_triquadraticField_prime_mod_eight_eq_one_eq_iff`
- `Papers.arxiv_1905_01225.nonempty_twoClassGroup_mulEquiv_zmod2_prod_prime_mod_eight_eq_one_iff`
- `Papers.arxiv_1905_01225.eight_dvd_twoClassNumber_and_not_zmod2_prod_of_mod_eight_eq_five`
- `Papers.arxiv_1905_01225.eight_dvd_twoClassNumber_and_not_zmod2_prod_of_mod_eight_eq_three`

## Source correspondence

- `main.tex` (`arXiv:1905.01225v4`):
  - Section 5.3, Proposition 5.8 (, lines 629–724).
  - Section 5.3, Proposition 5.9 (, lines 733–769).
  - Section 5.3, Proposition 5.10 (, lines 771–784).
-/

public section

namespace Papers.arxiv_1905_01225

open NumberField

private lemma two_pow_twoRank_dvd_twoClassNumber (F : Type*) [Field F] [NumberField F] :
    2 ^ ClassGroup.twoRank (𝓞 F) ∣ twoClassNumber F := by
  have h2 := ClassGroup.two_pow_twoRank_dvd_card (R := 𝓞 F)
  rw [← Fintype.card_eq_nat_card, ← NumberField.classNumber] at h2
  have hv : ClassGroup.twoRank (𝓞 F) ≤ padicValNat 2 (NumberField.classNumber F) := by
    rw [Nat.padicValNat_def]
    exact (Nat.pow_dvd_iff_le_multiplicity (by norm_num)
      (NumberField.classNumber_pos F).ne').mp (by simpa using h2)
  rw [twoClassNumber_def]
  exact Nat.pow_dvd_pow 2 hv

private lemma prime_mod_eight_eq_one_props {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1) :
    17 ≤ p ∧ Odd (p : ℤ) ∧ Squarefree (p : ℤ) ∧ (p : ℤ) % 4 = 1 := by
  have hp17 : 17 ≤ p := by
    by_contra hlt
    have hcases : p = 1 ∨ p = 9 := by have := hp.two_le; omega
    rcases hcases with rfl | rfl
    · exact hp.ne_one rfl
    · exact absurd hp (by decide)
  exact ⟨hp17, Int.odd_iff.mpr (by omega), (Nat.prime_iff_prime_int.mp hp).squarefree,
    by omega⟩

/-- **Proposition 5.8 (class number identity, ):** for a prime
$p \equiv 1 \pmod 8$, $h_2(L_p) = h_2(-2p)$ if and only if
$\left(\frac{2}{p}\right)_4 \ne \left(\frac{p}{2}\right)_4$. -/
theorem twoClassNumber_triquadraticField_prime_mod_eight_eq_one_eq_iff {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 1) :
    twoClassNumber (triquadraticField (p : ℤ)) =
        twoClassNumber (quadraticSubfield (-(2 * (p : ℤ)))) ↔
      biquadResidueTwo p ≠ biquadResidueAtTwo p := by
  obtain ⟨hp17, hodd, hsf, hp4⟩ := prime_mod_eight_eq_one_props hp hp8
  have hformula := four_mul_twoClassNumber_triquadraticField (by omega : 3 < (p : ℤ)) hodd hsf
  rw [indexRealUnits_triquadraticField_eq_one_of_mod_four_eq_one (by omega) hodd hsf hp4,
    one_mul] at hformula
  constructor
  · intro heq hsame
    obtain ⟨k, hk⟩ := eight_dvd_twoClassNumber_neg_prime_mod_eight_eq_one_of_eq hp hp8 hsame
    have hBp_pos := twoClassNumber_pos (biquadraticSqrtTwo (p : ℤ))
    have h2p_pos := twoClassNumber_pos (quadraticSubfield (-(2 * (p : ℤ))))
    have hp_pos := twoClassNumber_pos (quadraticSubfield (-(p : ℤ)))
    have hk_pos : 1 ≤ k := by omega
    rw [hk, heq] at hformula
    have hle1 : 8 * k ≤ twoClassNumber (biquadraticSqrtTwo (p : ℤ)) * (8 * k) :=
      Nat.le_mul_of_pos_left _ hBp_pos
    have hle2 : 8 ≤ twoClassNumber (biquadraticSqrtTwo (p : ℤ)) * (8 * k) := by nlinarith
    have hle3 : 8 * twoClassNumber (quadraticSubfield (-(2 * (p : ℤ)))) ≤
        4 * twoClassNumber (quadraticSubfield (-(2 * (p : ℤ)))) := by
      rw [hformula]
      exact Nat.mul_le_mul_right _ hle2
    omega
  · intro hne
    have hBp1 := odd_classNumber_biquadraticSqrtTwo_of_biquadResidue_ne hp hp8 hne
    have hp4_val := (twoClassNumber_neg_prime_mod_eight_eq_one_eq_four_iff hp hp8).mpr hne
    rw [hBp1, hp4_val] at hformula
    omega

/-- **Proposition 5.8 (, `main.tex` lines
629–724):** for a prime $p \equiv 1 \pmod 8$, $\mathrm{Cl}_2(L_p) \cong (2, 2)$ if and only if
$p \equiv 1 \pmod{16}$ and $\left(\frac{2}{p}\right)_4 \ne \left(\frac{p}{2}\right)_4$. -/
theorem nonempty_twoClassGroup_mulEquiv_zmod2_prod_prime_mod_eight_eq_one_iff {p : ℕ}
    (hp : p.Prime) (hp8 : p % 8 = 1) :
    Nonempty (twoClassGroup (triquadraticField (p : ℤ)) ≃*
        Multiplicative (ZMod 2 × ZMod 2)) ↔
      p % 16 = 1 ∧ biquadResidueTwo p ≠ biquadResidueAtTwo p := by
  obtain ⟨hp17, hodd, hsf, hp4⟩ := prime_mod_eight_eq_one_props hp hp8
  rw [nonempty_twoClassGroup_mulEquiv_zmod2_prod_iff]
  constructor
  · rintro ⟨_, hh4⟩
    have hne : biquadResidueTwo p ≠ biquadResidueAtTwo p := by
      intro hsame
      have hformula := four_mul_twoClassNumber_triquadraticField (by omega : 3 < (p : ℤ)) hodd hsf
      rw [indexRealUnits_triquadraticField_eq_one_of_mod_four_eq_one (by omega) hodd hsf hp4,
        one_mul] at hformula
      obtain ⟨a, ha⟩ := eight_dvd_twoClassNumber_neg_prime_mod_eight_eq_one_of_eq hp hp8 hsame
      obtain ⟨b, hb⟩ := four_dvd_twoClassNumber_neg_two_mul_prime_mod_eight_eq_one hp hp8
      rw [ha, hb, hh4] at hformula
      have h16 : 4 * 4 = 32 * (twoClassNumber (biquadraticSqrtTwo (p : ℤ)) * a * b) := by
        rw [hformula]; ring
      omega
    have h2p4 : twoClassNumber (quadraticSubfield (-(2 * (p : ℤ)))) = 4 := by
      rw [← (twoClassNumber_triquadraticField_prime_mod_eight_eq_one_eq_iff hp hp8).mpr hne, hh4]
    have hb2 : biquadResidueTwo p = -1 :=
      (twoClassNumber_neg_two_mul_prime_mod_eight_eq_one_eq_four_iff hp hp8).mp h2p4
    have hbat : biquadResidueAtTwo p = 1 := by
      rcases biquadResidueAtTwo_eq_one_or_neg_one p with h | h
      · exact h
      · exact absurd (hb2.trans h.symm) hne
    exact ⟨(biquadResidueAtTwo_eq_one_iff_mod_sixteen hp8).mp hbat, hne⟩
  · rintro ⟨hp16, hne⟩
    have hbat : biquadResidueAtTwo p = 1 :=
      (biquadResidueAtTwo_eq_one_iff_mod_sixteen hp8).mpr hp16
    have hb2 : biquadResidueTwo p = -1 := by
      rcases biquadResidueTwo_eq_one_or_neg_one p with h | h
      · exact absurd (h.trans hbat.symm) hne
      · exact h
    have h2p4 : twoClassNumber (quadraticSubfield (-(2 * (p : ℤ)))) = 4 :=
      (twoClassNumber_neg_two_mul_prime_mod_eight_eq_one_eq_four_iff hp hp8).mpr hb2
    have hL4 : twoClassNumber (triquadraticField (p : ℤ)) = 4 := by
      rw [(twoClassNumber_triquadraticField_prime_mod_eight_eq_one_eq_iff hp hp8).mpr hne, h2p4]
    have hrk : ClassGroup.twoRank (𝓞 (triquadraticField (p : ℤ))) = 2 := by
      rw [← twoRankTriquadratic_def]
      exact (twoRankTriquadratic_eq_two_iff (by omega : 2 < (p : ℤ)) hodd hsf).mpr
        (.inr (.inr (.inr (.inr
          ⟨by simpa using hp, by simpa using hp8, .inr (by simpa using hne)⟩))))
    exact ⟨hrk, hL4⟩

/-- **Proposition 5.9 (, `main.tex` lines 733–769):** for distinct primes
$p_1 \ne p_2$ with $p_1 \equiv p_2 \equiv 5 \pmod 8$, $8 \mid h_2(L_{p_1 p_2})$ and
$\mathrm{Cl}_2(L_{p_1 p_2}) \not\cong (2, 2)$. -/
theorem eight_dvd_twoClassNumber_and_not_zmod2_prod_of_mod_eight_eq_five {p₁ p₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) (hp₁8 : p₁ % 8 = 5) (hp₂8 : p₂ % 8 = 5) :
    let d : ℤ := (p₁ : ℤ) * p₂
    8 ∣ twoClassNumber (triquadraticField d) ∧
      ¬ Nonempty (twoClassGroup (triquadraticField d) ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  intro d
  obtain ⟨hd2, hodd, hsf, -, hpf⟩ :=
    odd_prime_pair_props_of_ne hp₁ hp₂ hne (by omega) (by omega)
  have hcop : IsCoprime (2 : ℤ) d := by obtain ⟨k, hk⟩ := hodd; exact ⟨-k, 1, by linarith⟩
  have hsf_2d : Squarefree (2 * d) :=
    squarefree_mul_iff.mpr ⟨hcop.isRelPrime, Int.prime_two.squarefree, hsf⟩
  have hS_d : d.natAbs.primeFactors.filter (· ≠ 2) = {p₁, p₂} := by
    rw [hpf]
    ext r
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, by rcases h with rfl | rfl <;> omega⟩⟩
  have hS_2d : (2 * d).natAbs.primeFactors.filter (· ≠ 2) = {p₁, p₂} := by
    rw [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 by decide,
      Nat.primeFactors_mul (by norm_num) (by omega), Nat.prime_two.primeFactors, hpf]
    ext r
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    exact ⟨fun ⟨h, hr2⟩ ↦ by rcases h with rfl | rfl | rfl <;> tauto,
      fun h ↦ ⟨.inr h, by rcases h with rfl | rfl <;> omega⟩⟩
  have hS0_pair : ({p₁, p₂} : Finset ℕ).filter (fun p ↦ p % 4 = 1) = {p₁, p₂} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, by rcases h with rfl | rfl <;> omega⟩⟩
  have h2d_rank : ClassGroup.twoRank (𝓞 (imagBiquadraticI (2 * d))) = 3 := by
    have htr := (twoRank_imagBiquadraticI hsf_2d ⟨by omega, by omega, by omega⟩).2.1
    rw [hS_2d, hS0_pair, Finset.card_pair hne] at htr
    exact htr (.inl ⟨⟨d, by ring⟩, p₁, by simp, hp₁8⟩)
  have hd_rank : ClassGroup.twoRank (𝓞 (imagBiquadraticI d)) = 2 := by
    have htr := (twoRank_imagBiquadraticI hsf ⟨by omega, by omega, by omega⟩).2.2
    rw [hS_d, hS0_pair, Finset.card_pair hne] at htr
    exact htr hodd ⟨p₁, by simp, hp₁8⟩
  have h8_2d : 8 ∣ twoClassNumber (imagBiquadraticI (2 * d)) := by
    have hdvd := two_pow_twoRank_dvd_twoClassNumber (imagBiquadraticI (2 * d))
    rwa [h2d_rank] at hdvd
  have h4_d : 4 ∣ twoClassNumber (imagBiquadraticI d) := by
    have hdvd := two_pow_twoRank_dvd_twoClassNumber (imagBiquadraticI d)
    rwa [hd_rank] at hdvd
  have hkur := four_mul_twoClassNumber_triquadraticField_eq_qi_kuroda hodd hsf (by omega)
  have h8 : 8 ∣ twoClassNumber (triquadraticField d) := by
    have h32 : 4 * 8 ∣ 4 * twoClassNumber (triquadraticField d) := by
      rw [hkur, mul_assoc]
      exact dvd_mul_of_dvd_right (mul_dvd_mul h8_2d h4_d) _
    exact Nat.dvd_of_mul_dvd_mul_left (by omega) h32
  refine ⟨h8, fun hnon ↦ ?_⟩
  have hh4 := ((nonempty_twoClassGroup_mulEquiv_zmod2_prod_iff (triquadraticField d)).mp hnon).2
  rw [hh4] at h8
  omega

/-- **Proposition 5.10 (, `main.tex` lines 771–784):** for distinct primes
$q_1 \ne q_2$ with $q_1 \equiv q_2 \equiv 3 \pmod 8$, $8 \mid h_2(L_{q_1 q_2})$ and
$\mathrm{Cl}_2(L_{q_1 q_2}) \not\cong (2, 2)$. -/
theorem eight_dvd_twoClassNumber_and_not_zmod2_prod_of_mod_eight_eq_three {q₁ q₂ : ℕ}
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hne : q₁ ≠ q₂) (hq₁8 : q₁ % 8 = 3)
    (hq₂8 : q₂ % 8 = 3) :
    let d : ℤ := (q₁ : ℤ) * q₂
    8 ∣ twoClassNumber (triquadraticField d) ∧
      ¬ Nonempty (twoClassGroup (triquadraticField d) ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  intro d
  obtain ⟨hd2, hodd, hsf, -, -⟩ :=
    odd_prime_pair_props_of_ne hq₁ hq₂ hne (by omega) (by omega)
  have hd3 : 3 < d := by
    dsimp only [d]; nlinarith [show (3 : ℤ) ≤ q₁ by omega, show (3 : ℤ) ≤ q₂ by omega]
  have hformula := four_mul_twoClassNumber_triquadraticField hd3 hodd hsf
  have h4 := four_dvd_twoClassNumber_neg_mul_of_mod_eight_eq_three hq₁ hq₂ hne hq₁8 hq₂8
  have h8_2d := eight_dvd_twoClassNumber_neg_two_mul_of_mod_eight_eq_three hq₁ hq₂ hne hq₁8 hq₂8
  have h8 : 8 ∣ twoClassNumber (triquadraticField d) := by
    have h32 : 4 * 8 ∣ 4 * twoClassNumber (triquadraticField d) := by
      rw [hformula, show -(2 * d) = -(2 * (q₁ : ℤ) * q₂) by ring, mul_assoc]
      exact dvd_mul_of_dvd_right (mul_dvd_mul h4 h8_2d) _
    exact Nat.dvd_of_mul_dvd_mul_left (by omega) h32
  refine ⟨h8, fun hnon ↦ ?_⟩
  have hh4 := ((nonempty_twoClassGroup_mulEquiv_zmod2_prod_iff (triquadraticField d)).mp hnon).2
  rw [hh4] at h8
  omega

end Papers.arxiv_1905_01225
