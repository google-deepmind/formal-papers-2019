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
public import TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Basic

import Mathlib.Data.Nat.Prime.Basic
import Papers.arxiv_1905_01225.Ambiguous
import Papers.arxiv_1905_01225.Discriminant
import Papers.arxiv_1905_01225.NormResidue
import Papers.arxiv_1905_01225.RelativeChevalley
import Papers.arxiv_1905_01225.UnitGroup
import TauCeti.NumberTheory.NumberField.PrimeIdeal

/-!
# General Mixed-Coset Triquadratic $2$-Rank Formulas (Section 4.2)

Formalizes Section 4.2 (the $2$-rank of $\mathrm{Cl}(L_d)$ for composite odd squarefree $d > 2$
whose prime divisors span multiple residue classes modulo $8$, together with all six numerical
evaluations of Examples 4.13) of Azizi–Chems-Eddin–Zekhnini (`arXiv:1905.01225v4`).

## Main declarations

- `Papers.arxiv_1905_01225.zeta8_mem_unitNormSubgroup_iff`,
  `Papers.arxiv_1905_01225.eps2_mem_unitNormSubgroup_iff`,
  `Papers.arxiv_1905_01225.zeta8_mul_eps2_mem_unitNormSubgroup_iff`:
  prime-by-prime norm criteria for $\zeta_8$, $\varepsilon_2$, and $\zeta_8 \varepsilon_2$.
- `Papers.arxiv_1905_01225.twoRankTriquadratic_of_exists_five_and_three_mod_eight`,
  `Papers.arxiv_1905_01225.twoRankTriquadratic_of_exists_three_mod_eight`,
  `Papers.arxiv_1905_01225.twoRankTriquadratic_of_exists_five_mod_eight`,
  `Papers.arxiv_1905_01225.unitNormIndex_eq_of_forall_one_or_seven_mod_eight`,
  `Papers.arxiv_1905_01225.twoRankTriquadratic_of_forall_one_or_seven_mod_eight`:
  general $2$-rank formulas for $L_d$ across mixed modulo-$8$ prime-divisor patterns.
- `Papers.arxiv_1905_01225.twoRankTriquadratic_seven_mul_three_mul_113`,
  `Papers.arxiv_1905_01225.twoRankTriquadratic_seven_mul_three_mul_17`,
  `Papers.arxiv_1905_01225.twoRankTriquadratic_seven_mul_five_mul_17`,
  `Papers.arxiv_1905_01225.twoRankTriquadratic_seven_mul_five_mul_113`,
  `Papers.arxiv_1905_01225.twoRankTriquadratic_seven_mul_17`,
  `Papers.arxiv_1905_01225.twoRankTriquadratic_seven_mul_113`:
  explicit $2$-rank evaluations.

## Source correspondence

- `main.tex` (`arXiv:1905.01225v4`):
  - Section 4.2, Theorem 4.12 (, lines 494–535).
  - Section 4.2, Examples 4.13 (lines 539–545).
-/

public section

namespace Papers.arxiv_1905_01225

open IsDedekindDomain Module NumberField

/-! ### 1. Section 4.2 — Unit-norm criteria and general mixed-coset $2$-rank formulas -/

private lemma exists_heightOneSpectrum_cyclotomicEightField_over_prime {p : ℕ} (hp : p.Prime) :
    ∃ v : HeightOneSpectrum (𝓞 cyclotomicEightField),
      (p : 𝓞 cyclotomicEightField) ∈ v.asIdeal := by
  obtain ⟨P, hP_prime, hP_ne, hP_over⟩ :=
    NumberField.exists_prime_ne_zero_liesOver (K := cyclotomicEightField) p hp
  refine ⟨⟨P, hP_prime, hP_ne⟩, ?_⟩
  have hmem : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.mem_span_singleton_self _
  rw [hP_over.over] at hmem
  simpa using hmem

private lemma mem_unitNormSubgroup_iff_forall_primeFactors {d : ℤ} (hd : 2 < d) (hodd : Odd d)
    (hsf : Squarefree d) (u : (𝓞 cyclotomicEightField)ˣ) :
    u ∈ unitNormSubgroup d ↔
      ∀ p ∈ d.natAbs.primeFactors,
        ∀ (hp : p.Prime) (v : HeightOneSpectrum (𝓞 cyclotomicEightField)),
          (p : 𝓞 cyclotomicEightField) ∈ v.asIdeal →
            quadNormResidue v (ringOfIntegersUnit u)
              (natUnit cyclotomicEightField p hp.ne_zero) = 1 := by
  have hd_pos : 0 < d := by omega
  have hgt : 1 < d.natAbs := by omega
  rw [mem_unitNormSubgroup_iff_forall_ramifiedSupport hd_pos hsf]
  constructor
  · intro h p hp_mem hp v hpv
    have hpd : (p : ℤ) ∣ d := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp_mem)
    have hdv : (d : 𝓞 cyclotomicEightField) ∈ v.asIdeal := by
      obtain ⟨m, rfl⟩ := hpd
      rw [Int.cast_mul, Int.cast_natCast]
      exact v.asIdeal.mul_mem_right _ hpv
    have hv_ram : v ∈ TauCeti.NumberField.ramifiedSupport cyclotomicEightField
        (triquadraticField d) :=
      (mem_ramifiedSupport_triquadraticField_iff hodd hsf hgt v).mpr hdv
    rw [← quadNormResidue_unit_d_eq_prime hd_pos hodd hsf u hdv hp hpv]
    exact h v hv_ram
  · intro h v hv_ram
    have hdv := (mem_ramifiedSupport_triquadraticField_iff hodd hsf hgt v).mp hv_ram
    have _ : v.asIdeal.IsPrime := v.isPrime
    have _ : NeZero v.asIdeal := ⟨v.ne_bot⟩
    let p : ℕ := Ideal.absNorm (v.asIdeal.under ℤ)
    have hp : p.Prime := Nat.absNorm_under_prime v.asIdeal
    have hover : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := Int.liesOver_span_absNorm v.asIdeal
    have hpv : (p : 𝓞 cyclotomicEightField) ∈ v.asIdeal := by
      have hm : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.mem_span_singleton_self _
      rw [hover.over] at hm; simpa using hm
    have hpd : (p : ℤ) ∣ d := (Int.cast_mem_ideal_iff (I := v.asIdeal)).mp hdv
    have hp_mem : p ∈ d.natAbs.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp hpd, by omega⟩
    rw [quadNormResidue_unit_d_eq_prime hd_pos hodd hsf u hdv hp hpv]
    exact h p hp_mem hp v hpv

private lemma mod_eight_mem_of_mem_primeFactors_odd {d : ℤ} (hodd : Odd d) {p : ℕ}
    (hp_mem : p ∈ d.natAbs.primeFactors) :
    p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h2d : (2 : ℤ) ∣ d := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp_mem)
    obtain ⟨k, rfl⟩ := hodd; omega
  have hodd_p : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr hp2
  omega

/-- For an odd squarefree integer $d > 2$, $\zeta_8$ is a relative norm from $L_d / K$ if and only
if every prime divisor $p$ of $\lvert d \rvert$ satisfies either $p \equiv 1 \pmod 8$ with
$\left(\frac{p}{2}\right)_4 = 1$ or $p \equiv 7 \pmod 8$. -/
theorem zeta8_mem_unitNormSubgroup_iff {d : ℤ} (hd : 2 < d) (hodd : Odd d)
    (hsf : Squarefree d) :
    zeta8 ∈ unitNormSubgroup d ↔
      ∀ p ∈ d.natAbs.primeFactors,
        (p % 8 = 1 ∧ biquadResidueAtTwo p = 1) ∨ p % 8 = 7 := by
  rw [mem_unitNormSubgroup_iff_forall_primeFactors hd hodd hsf]
  refine forall₂_congr fun p hp_mem ↦ ?_
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  obtain ⟨v₀, hv₀⟩ := exists_heightOneSpectrum_cyclotomicEightField_over_prime hp
  rcases mod_eight_mem_of_mem_primeFactors_odd hodd hp_mem with h1 | h3 | h5 | h7
  · constructor
    · intro h
      have hv1 := h hp v₀ hv₀
      rw [Units.ext_iff, Units.val_one,
        coe_quadNormResidue_zeta8_prime_eq_biquadResidueAtTwo hp h1 hv₀] at hv1
      exact .inl ⟨h1, hv1⟩
    · rintro (⟨_, hb1⟩ | h7') hp' v hv
      · rw [Units.ext_iff, Units.val_one,
          coe_quadNormResidue_zeta8_prime_eq_biquadResidueAtTwo hp' h1 hv, hb1]
      · omega
  · refine ⟨fun h ↦ ?_, fun h ↦ by omega⟩
    have hv := h hp v₀ hv₀
    rw [quadNormResidue_zeta8_prime_of_mod_eight_eq_three hp h3 hv₀] at hv
    exact absurd hv (by decide)
  · refine ⟨fun h ↦ ?_, fun h ↦ by omega⟩
    have hv := h hp v₀ hv₀
    rw [quadNormResidue_zeta8_prime_of_mod_eight_eq_five hp h5 hv₀] at hv
    exact absurd hv (by decide)
  · exact ⟨fun _ ↦ .inr h7, fun _ hp' v hv ↦
      quadNormResidue_zeta8_prime_of_mod_eight_eq_seven hp' h7 hv⟩

/-- For an odd squarefree integer $d > 2$, $\varepsilon_2$ is a relative norm from $L_d / K$ if and
only if every prime divisor $p$ of $\lvert d \rvert$ satisfies $p \equiv 1 \pmod 8$ with
$\left(\frac{2}{p}\right)_4 = \left(\frac{p}{2}\right)_4$, $p \equiv 5 \pmod 8$, or
$p \equiv 7 \pmod 8$. -/
theorem eps2_mem_unitNormSubgroup_iff {d : ℤ} (hd : 2 < d) (hodd : Odd d)
    (hsf : Squarefree d) :
    eps2 ∈ unitNormSubgroup d ↔
      ∀ p ∈ d.natAbs.primeFactors,
        (p % 8 = 1 ∧ biquadResidueTwo p = biquadResidueAtTwo p) ∨ p % 8 = 5 ∨ p % 8 = 7 := by
  rw [mem_unitNormSubgroup_iff_forall_primeFactors hd hodd hsf]
  refine forall₂_congr fun p hp_mem ↦ ?_
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  obtain ⟨v₀, hv₀⟩ := exists_heightOneSpectrum_cyclotomicEightField_over_prime hp
  rcases mod_eight_mem_of_mem_primeFactors_odd hodd hp_mem with h1 | h3 | h5 | h7
  · constructor
    · intro h
      exact .inl ⟨h1, (quadNormResidue_eps2_prime_eq_one_iff_of_mod_eight_eq_one hp h1 hv₀).mp
        (h hp v₀ hv₀)⟩
    · rintro (⟨_, heq⟩ | h5' | h7') hp' v hv
      · exact (quadNormResidue_eps2_prime_eq_one_iff_of_mod_eight_eq_one hp' h1 hv).mpr heq
      · omega
      · omega
  · refine ⟨fun h ↦ ?_, fun h ↦ by omega⟩
    have hv := h hp v₀ hv₀
    rw [quadNormResidue_eps2_prime_of_mod_eight_eq_three hp h3 hv₀] at hv
    exact absurd hv (by decide)
  · exact ⟨fun _ ↦ .inr (.inl h5), fun _ hp' v hv ↦
      quadNormResidue_eps2_prime_of_mod_eight_eq_five hp' h5 hv⟩
  · exact ⟨fun _ ↦ .inr (.inr h7), fun _ hp' v hv ↦
      quadNormResidue_eps2_prime_of_mod_eight_eq_seven hp' h7 hv⟩

/-- For an odd squarefree integer $d > 2$, $\zeta_8 \varepsilon_2$ is a relative norm from $L_d / K$
if and only if every prime divisor $p$ of $\lvert d \rvert$ satisfies $p \equiv 1 \pmod 8$ with
$\left(\frac{2}{p}\right)_4 = 1$, $p \equiv 3 \pmod 8$, or $p \equiv 7 \pmod 8$. -/
theorem zeta8_mul_eps2_mem_unitNormSubgroup_iff {d : ℤ} (hd : 2 < d) (hodd : Odd d)
    (hsf : Squarefree d) :
    zeta8 * eps2 ∈ unitNormSubgroup d ↔
      ∀ p ∈ d.natAbs.primeFactors,
        (p % 8 = 1 ∧ biquadResidueTwo p = 1) ∨ p % 8 = 3 ∨ p % 8 = 7 := by
  rw [mem_unitNormSubgroup_iff_forall_primeFactors hd hodd hsf]
  refine forall₂_congr fun p hp_mem ↦ ?_
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  obtain ⟨v₀, hv₀⟩ := exists_heightOneSpectrum_cyclotomicEightField_over_prime hp
  have hmul_sym (hp' : p.Prime) (v : HeightOneSpectrum (𝓞 cyclotomicEightField)) :
      quadNormResidue v (ringOfIntegersUnit (zeta8 * eps2))
          (natUnit cyclotomicEightField p hp'.ne_zero) =
        quadNormResidue v (ringOfIntegersUnit zeta8)
            (natUnit cyclotomicEightField p hp'.ne_zero) *
          quadNormResidue v (ringOfIntegersUnit eps2)
            (natUnit cyclotomicEightField p hp'.ne_zero) := by
    rw [map_mul, quadNormResidue_mul_left]
  rcases mod_eight_mem_of_mem_primeFactors_odd hodd hp_mem with h1 | h3 | h5 | h7
  · have hb2_sq : biquadResidueAtTwo p * biquadResidueAtTwo p = 1 := by
      rcases biquadResidueAtTwo_eq_one_or_neg_one p with h | h <;> simp [h]
    constructor
    · intro h
      have hv1 := h hp v₀ hv₀
      rw [hmul_sym hp v₀, Units.ext_iff, Units.val_mul, Units.val_one,
        coe_quadNormResidue_zeta8_prime_eq_biquadResidueAtTwo hp h1 hv₀,
        coe_quadNormResidue_eps2_prime_of_mod_eight_eq_one hp h1 hv₀] at hv1
      have hbiq : biquadResidueTwo p = 1 := by linear_combination hv1 - biquadResidueTwo p * hb2_sq
      exact .inl ⟨h1, hbiq⟩
    · rintro (⟨_, hb1⟩ | h3' | h7') hp' v hv
      · rw [hmul_sym hp' v, Units.ext_iff, Units.val_mul, Units.val_one,
          coe_quadNormResidue_zeta8_prime_eq_biquadResidueAtTwo hp' h1 hv,
          coe_quadNormResidue_eps2_prime_of_mod_eight_eq_one hp' h1 hv, hb1, one_mul, hb2_sq]
      · omega
      · omega
  · refine ⟨fun _ ↦ .inr (.inl h3), fun _ hp' v hv ↦ ?_⟩
    rw [hmul_sym hp' v, quadNormResidue_zeta8_prime_of_mod_eight_eq_three hp' h3 hv,
      quadNormResidue_eps2_prime_of_mod_eight_eq_three hp' h3 hv]; decide
  · refine ⟨fun h ↦ ?_, fun h ↦ by omega⟩
    have hv := h hp v₀ hv₀
    rw [hmul_sym hp v₀, quadNormResidue_zeta8_prime_of_mod_eight_eq_five hp h5 hv₀,
      quadNormResidue_eps2_prime_of_mod_eight_eq_five hp h5 hv₀] at hv
    exact absurd hv (by decide)
  · refine ⟨fun _ ↦ .inr (.inr h7), fun _ hp' v hv ↦ ?_⟩
    rw [hmul_sym hp' v, quadNormResidue_zeta8_prime_of_mod_eight_eq_seven hp' h7 hv,
      quadNormResidue_eps2_prime_of_mod_eight_eq_seven hp' h7 hv, mul_one]

private lemma four_le_card_ramifiedSupport_of_not_prime {d : ℤ} (hd : 2 < d) (hodd : Odd d)
    (hsf : Squarefree d) (hcomp : ¬ d.natAbs.Prime) :
    4 ≤ (TauCeti.NumberField.ramifiedSupport cyclotomicEightField (triquadraticField d)).card := by
  have hgt : 1 < d.natAbs := by omega
  have hsf_nat : Squarefree d.natAbs := Int.squarefree_natAbs.mpr hsf
  have hr2 : 2 ≤ d.natAbs.primeFactors.card := by
    by_contra hlt
    rcases (by omega : d.natAbs.primeFactors.card = 0 ∨ d.natAbs.primeFactors.card = 1) with h0 | h1
    · rw [Finset.card_eq_zero, Nat.primeFactors_eq_empty] at h0; omega
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
      have hprod := Nat.prod_primeFactors_of_squarefree hsf_nat
      rw [hp, Finset.prod_singleton] at hprod
      exact hcomp (hprod ▸ Nat.prime_of_mem_primeFactors (by rw [hp]; simp))
  rw [card_ramifiedSupport_triquadraticField hodd hsf hgt]
  omega

/-- If an odd squarefree integer $d > 2$ has prime divisors $p_1 \equiv 5 \pmod 8$ and
$p_2 \equiv 3 \pmod 8$, then $r_2(d) = t_d - 3$. -/
theorem twoRankTriquadratic_of_exists_five_and_three_mod_eight {d : ℤ} (hd : 2 < d)
    (hodd : Odd d) (hsf : Squarefree d)
    (h53 : ∃ p₁ ∈ d.natAbs.primeFactors, ∃ p₂ ∈ d.natAbs.primeFactors,
      p₁ % 8 = 5 ∧ p₂ % 8 = 3) :
    twoRankTriquadratic d =
      (TauCeti.NumberField.ramifiedSupport cyclotomicEightField
        (triquadraticField d)).card - 3 := by
  have hgt : 1 < d.natAbs := by omega
  obtain ⟨p₁, hp₁, p₂, hp₂, hp₁8, hp₂8⟩ := h53
  have hz : zeta8 ∉ unitNormSubgroup d := by
    rw [zeta8_mem_unitNormSubgroup_iff hd hodd hsf]
    intro h; have := h p₂ hp₂; omega
  have he : eps2 ∉ unitNormSubgroup d := by
    rw [eps2_mem_unitNormSubgroup_iff hd hodd hsf]
    intro h; have := h p₂ hp₂; omega
  have hze : zeta8 * eps2 ∉ unitNormSubgroup d := by
    rw [zeta8_mul_eps2_mem_unitNormSubgroup_iff hd hodd hsf]
    intro h; have := h p₁ hp₁; omega
  have he2 : unitNormIndex d = 2 := (unitNormIndex_eq_two_iff hodd hsf hgt).mpr ⟨hz, he, hze⟩
  rw [twoRankTriquadratic_eq hodd hsf hgt, he2]
  omega

/-- If an odd composite squarefree integer $d > 2$ is divisible by a prime congruent to
$3 \pmod 8$ and by no prime congruent to $5 \pmod 8$, then $r_2(d) \in \{t_d - 2, t_d - 3\}$,
with $r_2(d) = t_d - 3$ if and only if some prime divisor $p \equiv 1 \pmod 8$ of $d$ satisfies
$\left(\frac{2}{p}\right)_4 = -1$. -/
theorem twoRankTriquadratic_of_exists_three_mod_eight {d : ℤ} (hd : 2 < d) (hodd : Odd d)
    (hsf : Squarefree d) (hcomp : ¬ d.natAbs.Prime)
    (hq : ∃ q ∈ d.natAbs.primeFactors, q % 8 = 3)
    (hno5 : ∀ p ∈ d.natAbs.primeFactors, p % 8 ≠ 5) :
    (twoRankTriquadratic d =
        (TauCeti.NumberField.ramifiedSupport cyclotomicEightField
          (triquadraticField d)).card - 2 ∨
      twoRankTriquadratic d =
        (TauCeti.NumberField.ramifiedSupport cyclotomicEightField
          (triquadraticField d)).card - 3) ∧
      (twoRankTriquadratic d =
          (TauCeti.NumberField.ramifiedSupport cyclotomicEightField
            (triquadraticField d)).card - 3 ↔
        ∃ p ∈ d.natAbs.primeFactors, p % 8 = 1 ∧ biquadResidueTwo p = -1) := by
  have hgt : 1 < d.natAbs := by omega
  have ht4 := four_le_card_ramifiedSupport_of_not_prime hd hodd hsf hcomp
  obtain ⟨q, hq_mem, hq8⟩ := hq
  have hz : zeta8 ∉ unitNormSubgroup d := by
    rw [zeta8_mem_unitNormSubgroup_iff hd hodd hsf]
    intro h; have := h q hq_mem; omega
  have he : eps2 ∉ unitNormSubgroup d := by
    rw [eps2_mem_unitNormSubgroup_iff hd hodd hsf]
    intro h; have := h q hq_mem; omega
  have he_ne0 : unitNormIndex d ≠ 0 := fun h0 ↦
    hz ((unitNormIndex_eq_zero_iff hodd hsf hgt).mp h0).1
  have he_le2 := unitNormIndex_le_two hodd hsf hgt
  have hrk := twoRankTriquadratic_eq hodd hsf hgt
  refine ⟨by omega, ?_⟩
  have hiff_e2 : twoRankTriquadratic d =
      (TauCeti.NumberField.ramifiedSupport cyclotomicEightField (triquadraticField d)).card - 3 ↔
      unitNormIndex d = 2 := by omega
  rw [hiff_e2, unitNormIndex_eq_two_iff hodd hsf hgt]
  simp only [hz, he, not_false_eq_true, true_and]
  rw [zeta8_mul_eps2_mem_unitNormSubgroup_iff hd hodd hsf]
  push Not
  refine exists_congr fun p ↦ and_congr_right fun hp_mem ↦ ?_
  have hmod := mod_eight_mem_of_mem_primeFactors_odd hodd hp_mem
  have hn5 := hno5 p hp_mem
  rcases biquadResidueTwo_eq_one_or_neg_one p with hb | hb <;> omega

/-- If an odd composite squarefree integer $d > 2$ is divisible by a prime congruent to
$5 \pmod 8$ and by no prime congruent to $3 \pmod 8$, then $r_2(d) \in \{t_d - 2, t_d - 3\}$,
with $r_2(d) = t_d - 3$ if and only if some prime divisor $p \equiv 1 \pmod 8$ of $d$ satisfies
$\left(\frac{2}{p}\right)_4 \ne \left(\frac{p}{2}\right)_4$. -/
theorem twoRankTriquadratic_of_exists_five_mod_eight {d : ℤ} (hd : 2 < d) (hodd : Odd d)
    (hsf : Squarefree d) (hcomp : ¬ d.natAbs.Prime)
    (hq : ∃ q ∈ d.natAbs.primeFactors, q % 8 = 5)
    (hno3 : ∀ p ∈ d.natAbs.primeFactors, p % 8 ≠ 3) :
    (twoRankTriquadratic d =
        (TauCeti.NumberField.ramifiedSupport cyclotomicEightField
          (triquadraticField d)).card - 2 ∨
      twoRankTriquadratic d =
        (TauCeti.NumberField.ramifiedSupport cyclotomicEightField
          (triquadraticField d)).card - 3) ∧
      (twoRankTriquadratic d =
          (TauCeti.NumberField.ramifiedSupport cyclotomicEightField
            (triquadraticField d)).card - 3 ↔
        ∃ p ∈ d.natAbs.primeFactors, p % 8 = 1 ∧ biquadResidueTwo p ≠ biquadResidueAtTwo p) := by
  have hgt : 1 < d.natAbs := by omega
  have ht4 := four_le_card_ramifiedSupport_of_not_prime hd hodd hsf hcomp
  obtain ⟨q, hq_mem, hq8⟩ := hq
  have hz : zeta8 ∉ unitNormSubgroup d := by
    rw [zeta8_mem_unitNormSubgroup_iff hd hodd hsf]
    intro h; have := h q hq_mem; omega
  have hze : zeta8 * eps2 ∉ unitNormSubgroup d := by
    rw [zeta8_mul_eps2_mem_unitNormSubgroup_iff hd hodd hsf]
    intro h; have := h q hq_mem; omega
  have he_ne0 : unitNormIndex d ≠ 0 := fun h0 ↦
    hz ((unitNormIndex_eq_zero_iff hodd hsf hgt).mp h0).1
  have he_le2 := unitNormIndex_le_two hodd hsf hgt
  have hrk := twoRankTriquadratic_eq hodd hsf hgt
  refine ⟨by omega, ?_⟩
  have hiff_e2 : twoRankTriquadratic d =
      (TauCeti.NumberField.ramifiedSupport cyclotomicEightField (triquadraticField d)).card - 3 ↔
      unitNormIndex d = 2 := by omega
  rw [hiff_e2, unitNormIndex_eq_two_iff hodd hsf hgt]
  simp only [hz, hze, not_false_eq_true, true_and, and_true]
  rw [eps2_mem_unitNormSubgroup_iff hd hodd hsf]
  push Not
  refine exists_congr fun p ↦ and_congr_right fun hp_mem ↦ ?_
  have hmod := mod_eight_mem_of_mem_primeFactors_odd hodd hp_mem
  have hn3 := hno3 p hp_mem
  constructor
  · rintro ⟨hnot1, hne5, hne7⟩
    have hp1 : p % 8 = 1 := by omega
    exact ⟨hp1, hnot1 hp1⟩
  · rintro ⟨hp1, hne⟩
    exact ⟨fun _ ↦ hne, by omega, by omega⟩

private lemma unitNormIndex_one : unitNormIndex 1 = 0 := by
  have htop : unitNormSubgroup 1 = ⊤ := by
    rw [eq_top_iff]
    intro u _
    rw [mem_unitNormSubgroup_iff]
    have hle : triquadraticField 1 ≤ cyclotomicEightField := by
      rw [IntermediateField.adjoin_le_iff]
      rintro z (rfl | rfl | hz)
      · exact IntermediateField.subset_adjoin ℚ _ (by simp)
      · exact IntermediateField.subset_adjoin ℚ _ (by simp)
      · rw [Set.mem_singleton_iff] at hz
        subst hz
        rw [show csqrtInt 1 = 1 by simp [csqrtInt_def]]
        exact one_mem _
    have heq : cyclotomicEightField = triquadraticField 1 :=
      le_antisymm (cyclotomicEightField_le_triquadraticField 1) hle
    have hfin1 : Module.finrank cyclotomicEightField (triquadraticField 1) = 1 := by
      have hmul := Module.finrank_mul_finrank ℚ cyclotomicEightField (triquadraticField 1)
      have hfin_eq :
          Module.finrank ℚ (triquadraticField 1) = Module.finrank ℚ cyclotomicEightField :=
        LinearEquiv.finrank_eq (IntermediateField.equivOfEq heq.symm).toLinearEquiv
      rw [hfin_eq, finrank_cyclotomicEightField] at hmul
      omega
    refine ⟨algebraMap cyclotomicEightField (triquadraticField 1) (u : cyclotomicEightField), ?_⟩
    rw [Algebra.norm_algebraMap, hfin1, pow_one]
  rw [unitNormIndex_def, htop, Subgroup.index_top]
  decide

/-- If every prime divisor of an odd squarefree integer $d > 2$ is congruent to $\pm 1 \pmod 8$,
then $e_d = e_{d_1}$, where $d_1$ is the product of the prime divisors of $d$ congruent to
$1 \pmod 8$. -/
theorem unitNormIndex_eq_of_forall_one_or_seven_mod_eight {d : ℤ} (hd : 2 < d) (hodd : Odd d)
    (hsf : Squarefree d) (h17 : ∀ p ∈ d.natAbs.primeFactors, p % 8 = 1 ∨ p % 8 = 7) :
    unitNormIndex d = unitNormIndex (∏ p ∈ d.natAbs.primeFactors.filter (· % 8 = 1), (p : ℤ)) := by
  have hgt : 1 < d.natAbs := by omega
  set P₁ := d.natAbs.primeFactors.filter (· % 8 = 1)
  rcases P₁.eq_empty_or_nonempty with hP₁_empty | hP₁_ne
  · rw [hP₁_empty, Finset.prod_empty, unitNormIndex_one]
    have hall7 : ∀ p ∈ d.natAbs.primeFactors, p % 8 = 7 := fun p hp ↦ by
      rcases h17 p hp with h1 | h7
      · exfalso
        have : p ∈ P₁ := Finset.mem_filter.mpr ⟨hp, h1⟩
        rw [hP₁_empty] at this; simp at this
      · exact h7
    rw [unitNormIndex_eq_zero_iff hodd hsf hgt,
      zeta8_mem_unitNormSubgroup_iff hd hodd hsf,
      eps2_mem_unitNormSubgroup_iff hd hodd hsf]
    exact ⟨fun p hp ↦ .inr (hall7 p hp), fun p hp ↦ .inr (.inr (hall7 p hp))⟩
  · obtain ⟨hd₁, hodd₁, hsf₁, hpf₁⟩ := prod_primes_props hP₁_ne
      (fun p hp ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
      (fun p hp ↦ by have := (Finset.mem_filter.mp hp).2; omega)
    set d₁ : ℤ := ∏ p ∈ P₁, (p : ℤ)
    have hgt₁ : 1 < d₁.natAbs := by omega
    have hz_iff : zeta8 ∈ unitNormSubgroup d ↔ zeta8 ∈ unitNormSubgroup d₁ := by
      rw [zeta8_mem_unitNormSubgroup_iff hd hodd hsf,
        zeta8_mem_unitNormSubgroup_iff hd₁ hodd₁ hsf₁, hpf₁]
      constructor
      · intro h p hp
        rcases h p (Finset.mem_filter.mp hp).1 with h1 | h7
        · exact .inl h1
        · have := (Finset.mem_filter.mp hp).2; omega
      · intro h p hp
        rcases h17 p hp with h1 | h7
        · exact h p (Finset.mem_filter.mpr ⟨hp, h1⟩)
        · exact .inr h7
    have he_iff : eps2 ∈ unitNormSubgroup d ↔ eps2 ∈ unitNormSubgroup d₁ := by
      rw [eps2_mem_unitNormSubgroup_iff hd hodd hsf,
        eps2_mem_unitNormSubgroup_iff hd₁ hodd₁ hsf₁, hpf₁]
      constructor
      · intro h p hp
        rcases h p (Finset.mem_filter.mp hp).1 with h1 | h5 | h7
        · exact .inl h1
        · have := (Finset.mem_filter.mp hp).2; omega
        · have := (Finset.mem_filter.mp hp).2; omega
      · intro h p hp
        rcases h17 p hp with h1 | h7
        · exact h p (Finset.mem_filter.mpr ⟨hp, h1⟩)
        · exact .inr (.inr h7)
    have hze_iff : zeta8 * eps2 ∈ unitNormSubgroup d ↔ zeta8 * eps2 ∈ unitNormSubgroup d₁ := by
      rw [zeta8_mul_eps2_mem_unitNormSubgroup_iff hd hodd hsf,
        zeta8_mul_eps2_mem_unitNormSubgroup_iff hd₁ hodd₁ hsf₁, hpf₁]
      constructor
      · intro h p hp
        rcases h p (Finset.mem_filter.mp hp).1 with h1 | h3 | h7
        · exact .inl h1
        · have := (Finset.mem_filter.mp hp).2; omega
        · have := (Finset.mem_filter.mp hp).2; omega
      · intro h p hp
        rcases h17 p hp with h1 | h7
        · exact h p (Finset.mem_filter.mpr ⟨hp, h1⟩)
        · exact .inr (.inr h7)
    have h0 : unitNormIndex d = 0 ↔ unitNormIndex d₁ = 0 := by
      rw [unitNormIndex_eq_zero_iff hodd hsf hgt, unitNormIndex_eq_zero_iff hodd₁ hsf₁ hgt₁,
        hz_iff, he_iff]
    have h2 : unitNormIndex d = 2 ↔ unitNormIndex d₁ = 2 := by
      rw [unitNormIndex_eq_two_iff hodd hsf hgt, unitNormIndex_eq_two_iff hodd₁ hsf₁ hgt₁,
        hz_iff, he_iff, hze_iff]
    have hle := unitNormIndex_le_two hodd hsf hgt
    have hle₁ := unitNormIndex_le_two hodd₁ hsf₁ hgt₁
    omega

/-- If every prime divisor of an odd squarefree integer $d > 2$ is congruent to $\pm 1 \pmod 8$,
then $r_2(d) = t_d - 1 - e_{d_1}$, where $d_1$ is the product of the prime divisors of $d$
congruent to $1 \pmod 8$. -/
theorem twoRankTriquadratic_of_forall_one_or_seven_mod_eight {d : ℤ} (hd : 2 < d) (hodd : Odd d)
    (hsf : Squarefree d) (h17 : ∀ p ∈ d.natAbs.primeFactors, p % 8 = 1 ∨ p % 8 = 7) :
    twoRankTriquadratic d =
      (TauCeti.NumberField.ramifiedSupport cyclotomicEightField (triquadraticField d)).card - 1 -
        unitNormIndex (∏ p ∈ d.natAbs.primeFactors.filter (· % 8 = 1), (p : ℤ)) := by
  have hgt : 1 < d.natAbs := by omega
  rw [twoRankTriquadratic_eq hodd hsf hgt,
    unitNormIndex_eq_of_forall_one_or_seven_mod_eight hd hodd hsf h17]

/-! ### 2. Examples 4.13 — Numerical $2$-rank evaluations -/

private lemma biquadResidueTwo_17 : biquadResidueTwo 17 = -1 := by
  have hp : Nat.Prime 17 := by decide
  have hc := biquadResidueTwo_cast_zmod hp (by decide)
  have hpow : (2 : ZMod 17) ^ ((17 - 1) / 4) = -1 := by decide
  rcases biquadResidueTwo_eq_one_or_neg_one 17 with h | h
  · rw [h, hpow] at hc; exact absurd hc (by decide)
  · exact h

private lemma biquadResidueAtTwo_17 : biquadResidueAtTwo 17 = 1 :=
  (biquadResidueAtTwo_eq_one_iff_mod_sixteen (by decide)).mpr (by decide)

private lemma biquadResidueTwo_113 : biquadResidueTwo 113 = 1 := by
  have hp : Nat.Prime 113 := by decide
  have hc := biquadResidueTwo_cast_zmod hp (by decide)
  have hpow : (2 : ZMod 113) ^ ((113 - 1) / 4) = 1 := by decide
  rcases biquadResidueTwo_eq_one_or_neg_one 113 with h | h
  · exact h
  · rw [h, hpow] at hc; exact absurd hc (by decide)

private lemma biquadResidueAtTwo_113 : biquadResidueAtTwo 113 = 1 :=
  (biquadResidueAtTwo_eq_one_iff_mod_sixteen (by decide)).mpr (by decide)

private lemma odd_prime_pair_props {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b)
    (ha2 : a ≠ 2) (hb2 : b ≠ 2) :
    2 < (a : ℤ) * b ∧ Odd ((a : ℤ) * b) ∧ Squarefree ((a : ℤ) * b) ∧
      ¬ ((a : ℤ) * b).natAbs.Prime ∧ ((a : ℤ) * b).natAbs.primeFactors = {a, b} := by
  have hS : ({a, b} : Finset ℕ).Nonempty := by simp
  have hpS : ∀ p ∈ ({a, b} : Finset ℕ), p.Prime := by
    rintro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
  have hoS : ∀ p ∈ ({a, b} : Finset ℕ), p ≠ 2 := by
    rintro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
  obtain ⟨hd, hodd, hsf, hpf⟩ := prod_primes_props hS hpS hoS
  rw [Finset.prod_pair hab] at hd hodd hsf hpf
  have hcomp : ¬ ((a : ℤ) * b).natAbs.Prime := fun hpr ↦ by
    have hcard := congrArg Finset.card hpf
    rw [hpr.primeFactors, Finset.card_singleton, Finset.card_pair hab] at hcard
    omega
  exact ⟨hd, hodd, hsf, hcomp, hpf⟩

private lemma odd_prime_triple_props {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha2 : a ≠ 2) (hb2 : b ≠ 2) (hc2 : c ≠ 2) :
    2 < (a : ℤ) * b * c ∧ Odd ((a : ℤ) * b * c) ∧ Squarefree ((a : ℤ) * b * c) ∧
      ¬ ((a : ℤ) * b * c).natAbs.Prime ∧
      ((a : ℤ) * b * c).natAbs.primeFactors = {a, b, c} := by
  have hS : ({a, b, c} : Finset ℕ).Nonempty := by simp
  have hpS : ∀ p ∈ ({a, b, c} : Finset ℕ), p.Prime := by
    rintro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have hoS : ∀ p ∈ ({a, b, c} : Finset ℕ), p ≠ 2 := by
    rintro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  obtain ⟨hd, hodd, hsf, hpf⟩ := prod_primes_props hS hpS hoS
  have hprod : (∏ p ∈ ({a, b, c} : Finset ℕ), (p : ℤ)) = (a : ℤ) * b * c := by
    rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc, mul_assoc]
  rw [hprod] at hd hodd hsf hpf
  have hcomp : ¬ ((a : ℤ) * b * c).natAbs.Prime := fun hpr ↦ by
    have hcard := congrArg Finset.card hpf
    rw [hpr.primeFactors, Finset.card_singleton,
      Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc] at hcard
    omega
  exact ⟨hd, hodd, hsf, hcomp, hpf⟩

/-- The $2$-class group of $L_{7 \cdot 3 \cdot 113} = \mathbb{Q}(i, \sqrt{2},
\sqrt{7 \cdot 3 \cdot 113})$ has $2$-rank $6$. -/
theorem twoRankTriquadratic_seven_mul_three_mul_113 :
    twoRankTriquadratic (7 * 3 * 113) = 6 := by
  obtain ⟨hd, hodd, hsf, hcomp, hpf⟩ := odd_prime_triple_props (a := 7) (b := 3) (c := 113)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  change twoRankTriquadratic ((7 : ℕ) * (3 : ℕ) * (113 : ℕ) : ℤ) = 6
  have ht : (TauCeti.NumberField.ramifiedSupport cyclotomicEightField
      (triquadraticField (((7 : ℕ) : ℤ) * (3 : ℕ) * (113 : ℕ)))).card = 8 := by
    rw [card_ramifiedSupport_triquadraticField hodd hsf (by omega), hpf]; decide
  obtain ⟨hdisj, hiff⟩ := twoRankTriquadratic_of_exists_three_mod_eight hd hodd hsf hcomp
    ⟨3, by rw [hpf]; simp, by decide⟩ (by rw [hpf]; decide)
  rw [ht] at hdisj hiff
  have hnot : ¬ ∃ p ∈ (((7 : ℕ) : ℤ) * (3 : ℕ) * (113 : ℕ)).natAbs.primeFactors,
      p % 8 = 1 ∧ biquadResidueTwo p = -1 := by
    rw [hpf]
    rintro ⟨p, hp, hp8, hb⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · omega
    · omega
    · rw [biquadResidueTwo_113] at hb; omega
  have hne5 : twoRankTriquadratic (((7 : ℕ) : ℤ) * (3 : ℕ) * (113 : ℕ)) ≠ 8 - 3 :=
    mt hiff.mp hnot
  omega

/-- The $2$-class group of $L_{7 \cdot 3 \cdot 17} = \mathbb{Q}(i, \sqrt{2},
\sqrt{7 \cdot 3 \cdot 17})$ has $2$-rank $5$. -/
theorem twoRankTriquadratic_seven_mul_three_mul_17 :
    twoRankTriquadratic (7 * 3 * 17) = 5 := by
  obtain ⟨hd, hodd, hsf, hcomp, hpf⟩ := odd_prime_triple_props (a := 7) (b := 3) (c := 17)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  change twoRankTriquadratic (((7 : ℕ) : ℤ) * (3 : ℕ) * (17 : ℕ)) = 5
  have ht : (TauCeti.NumberField.ramifiedSupport cyclotomicEightField
      (triquadraticField (((7 : ℕ) : ℤ) * (3 : ℕ) * (17 : ℕ)))).card = 8 := by
    rw [card_ramifiedSupport_triquadraticField hodd hsf (by omega), hpf]; decide
  obtain ⟨_, hiff⟩ := twoRankTriquadratic_of_exists_three_mod_eight hd hodd hsf hcomp
    ⟨3, by rw [hpf]; simp, by decide⟩ (by rw [hpf]; decide)
  rw [ht] at hiff
  exact hiff.mpr ⟨17, by rw [hpf]; simp, by decide, biquadResidueTwo_17⟩

/-- The $2$-class group of $L_{7 \cdot 5 \cdot 17} = \mathbb{Q}(i, \sqrt{2},
\sqrt{7 \cdot 5 \cdot 17})$ has $2$-rank $5$. -/
theorem twoRankTriquadratic_seven_mul_five_mul_17 :
    twoRankTriquadratic (7 * 5 * 17) = 5 := by
  obtain ⟨hd, hodd, hsf, hcomp, hpf⟩ := odd_prime_triple_props (a := 7) (b := 5) (c := 17)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  change twoRankTriquadratic (((7 : ℕ) : ℤ) * (5 : ℕ) * (17 : ℕ)) = 5
  have ht : (TauCeti.NumberField.ramifiedSupport cyclotomicEightField
      (triquadraticField (((7 : ℕ) : ℤ) * (5 : ℕ) * (17 : ℕ)))).card = 8 := by
    rw [card_ramifiedSupport_triquadraticField hodd hsf (by omega), hpf]; decide
  obtain ⟨_, hiff⟩ := twoRankTriquadratic_of_exists_five_mod_eight hd hodd hsf hcomp
    ⟨5, by rw [hpf]; simp, by decide⟩ (by rw [hpf]; decide)
  rw [ht] at hiff
  refine hiff.mpr ⟨17, by rw [hpf]; simp, by decide, ?_⟩
  rw [biquadResidueTwo_17, biquadResidueAtTwo_17]; decide

/-- The $2$-class group of $L_{7 \cdot 5 \cdot 113} = \mathbb{Q}(i, \sqrt{2},
\sqrt{7 \cdot 5 \cdot 113})$ has $2$-rank $6$. -/
theorem twoRankTriquadratic_seven_mul_five_mul_113 :
    twoRankTriquadratic (7 * 5 * 113) = 6 := by
  obtain ⟨hd, hodd, hsf, hcomp, hpf⟩ := odd_prime_triple_props (a := 7) (b := 5) (c := 113)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  change twoRankTriquadratic (((7 : ℕ) : ℤ) * (5 : ℕ) * (113 : ℕ)) = 6
  have ht : (TauCeti.NumberField.ramifiedSupport cyclotomicEightField
      (triquadraticField (((7 : ℕ) : ℤ) * (5 : ℕ) * (113 : ℕ)))).card = 8 := by
    rw [card_ramifiedSupport_triquadraticField hodd hsf (by omega), hpf]; decide
  obtain ⟨hdisj, hiff⟩ := twoRankTriquadratic_of_exists_five_mod_eight hd hodd hsf hcomp
    ⟨5, by rw [hpf]; simp, by decide⟩ (by rw [hpf]; decide)
  rw [ht] at hdisj hiff
  have hnot : ¬ ∃ p ∈ (((7 : ℕ) : ℤ) * (5 : ℕ) * (113 : ℕ)).natAbs.primeFactors,
      p % 8 = 1 ∧ biquadResidueTwo p ≠ biquadResidueAtTwo p := by
    rw [hpf]
    rintro ⟨p, hp, hp8, hne⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · omega
    · omega
    · exact hne (biquadResidueTwo_113.trans biquadResidueAtTwo_113.symm)
  have hne5 : twoRankTriquadratic (((7 : ℕ) : ℤ) * (5 : ℕ) * (113 : ℕ)) ≠ 8 - 3 :=
    mt hiff.mp hnot
  omega

/-- The $2$-class group of $L_{7 \cdot 17} = \mathbb{Q}(i, \sqrt{2}, \sqrt{7 \cdot 17})$ has
$2$-rank $4$. -/
theorem twoRankTriquadratic_seven_mul_17 :
    twoRankTriquadratic (7 * 17) = 4 := by
  obtain ⟨hd, hodd, hsf, _, hpf⟩ := odd_prime_pair_props (a := 7) (b := 17)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  change twoRankTriquadratic (((7 : ℕ) : ℤ) * (17 : ℕ)) = 4
  have ht : (TauCeti.NumberField.ramifiedSupport cyclotomicEightField
      (triquadraticField (((7 : ℕ) : ℤ) * (17 : ℕ)))).card = 6 := by
    rw [card_ramifiedSupport_triquadraticField hodd hsf (by omega), hpf]; decide
  have hprod17 :
      (∏ p ∈ (((7 : ℕ) : ℤ) * (17 : ℕ)).natAbs.primeFactors.filter (· % 8 = 1), (p : ℤ)) =
        17 := by
    rw [hpf, show ({7, 17} : Finset ℕ).filter (· % 8 = 1) = {17} by decide]; simp
  have hp17 : Nat.Prime 17 := by decide
  have hodd17 : Odd (17 : ℤ) := by decide
  have hsf17 : Squarefree (17 : ℤ) := (Nat.prime_iff_prime_int.mp hp17).squarefree
  have hz17 : zeta8 ∈ unitNormSubgroup 17 := by
    rw [zeta8_mem_unitNormSubgroup_iff (by decide) hodd17 hsf17]
    intro p hp; rw [show (17 : ℤ).natAbs = 17 from rfl, hp17.primeFactors] at hp
    rw [Finset.mem_singleton.mp hp]
    exact .inl ⟨by decide, biquadResidueAtTwo_17⟩
  have he17 : eps2 ∉ unitNormSubgroup 17 := by
    rw [eps2_mem_unitNormSubgroup_iff (by decide) hodd17 hsf17]
    intro h
    have h1 := h 17 (by rw [show (17 : ℤ).natAbs = 17 from rfl, hp17.primeFactors]; simp)
    rw [biquadResidueTwo_17, biquadResidueAtTwo_17] at h1
    omega
  have he_eq : unitNormIndex 17 = 1 :=
    (unitNormIndex_eq_one_iff hodd17 hsf17 (by decide)).mpr (.inl ⟨hz17, he17⟩)
  rw [twoRankTriquadratic_of_forall_one_or_seven_mod_eight hd hodd hsf (by rw [hpf]; decide),
    ht, hprod17, he_eq]

/-- The $2$-class group of $L_{7 \cdot 113} = \mathbb{Q}(i, \sqrt{2}, \sqrt{7 \cdot 113})$ has
$2$-rank $5$. -/
theorem twoRankTriquadratic_seven_mul_113 :
    twoRankTriquadratic (7 * 113) = 5 := by
  obtain ⟨hd, hodd, hsf, _, hpf⟩ := odd_prime_pair_props (a := 7) (b := 113)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  change twoRankTriquadratic (((7 : ℕ) : ℤ) * (113 : ℕ)) = 5
  have ht : (TauCeti.NumberField.ramifiedSupport cyclotomicEightField
      (triquadraticField (((7 : ℕ) : ℤ) * (113 : ℕ)))).card = 6 := by
    rw [card_ramifiedSupport_triquadraticField hodd hsf (by omega), hpf]; decide
  have hprod113 :
      (∏ p ∈ (((7 : ℕ) : ℤ) * (113 : ℕ)).natAbs.primeFactors.filter (· % 8 = 1), (p : ℤ)) =
        113 := by
    rw [hpf, show ({7, 113} : Finset ℕ).filter (· % 8 = 1) = {113} by decide]; simp
  have hp113 : Nat.Prime 113 := by decide
  have hodd113 : Odd (113 : ℤ) := by decide
  have hsf113 : Squarefree (113 : ℤ) := (Nat.prime_iff_prime_int.mp hp113).squarefree
  have he_eq : unitNormIndex 113 = 0 := by
    rw [unitNormIndex_eq_zero_iff hodd113 hsf113 (by decide),
      zeta8_mem_unitNormSubgroup_iff (by decide) hodd113 hsf113,
      eps2_mem_unitNormSubgroup_iff (by decide) hodd113 hsf113]
    refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · rw [show (113 : ℤ).natAbs = 113 from rfl, hp113.primeFactors] at hp
      rw [Finset.mem_singleton.mp hp]; exact .inl ⟨by decide, biquadResidueAtTwo_113⟩
    · rw [show (113 : ℤ).natAbs = 113 from rfl, hp113.primeFactors] at hp
      rw [Finset.mem_singleton.mp hp]
      exact .inl ⟨by decide, biquadResidueTwo_113.trans biquadResidueAtTwo_113.symm⟩
  rw [twoRankTriquadratic_of_forall_one_or_seven_mod_eight hd hodd hsf (by rw [hpf]; decide),
    ht, hprod113, he_eq]


end Papers.arxiv_1905_01225
