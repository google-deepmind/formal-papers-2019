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
public import Papers.arxiv_1905_01225.QuadraticFundUnit

import PaperLib.NumberTheory.Multiquadratic.KurodaFormula.Basic
import PaperLib.NumberTheory.Multiquadratic.KurodaFormula.RealExamples
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.RamificationInertia.Ramification
import Papers.arxiv_1905_01225.Ambiguous
import Papers.arxiv_1905_01225.ClassNumberFormulas
import Papers.arxiv_1905_01225.Discriminant
import Papers.arxiv_1905_01225.MixedCosetTwoRank
import Papers.arxiv_1905_01225.RealSqrtTwoBiquadraticTwoRank
import Papers.arxiv_1905_01225.RelativeChevalley
import Papers.arxiv_1905_01225.RelativeKurodaQi
import Papers.arxiv_1905_01225.TwoRankSameCoset
import Papers.arxiv_1905_01225.UnitGroup
import Papers.arxiv_1905_01225.WadaFormula
import TauCeti.Algebra.Squarefree
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant
import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
import TauCeti.NumberTheory.NumberField.IntegralSqrt
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import TauCeti.NumberTheory.NumberField.Units.Torsion
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt2.Units
import TauCeti.RingTheory.Norm.Quadratic
import TauCeti.RingTheory.RootsOfUnity.FourthAndSixth

/-!
# Classification of $2$-Rank $\le 2$ and CM Unit Indices for $L_d$

Formalizes Sections 5.1–5.2 and the CM Hasse unit index identities used in Section 5.3 of
Azizi–Chems-Eddin–Zekhnini (`arXiv:1905.01225v4`), under standard Lean axioms:

1. Exact characterizations of $r_2(d) = 0$ ($\mathrm{Cl}_2(L_d)$ trivial, Theorem 5.4),
   $r_2(d) = 1$ ($\mathrm{Cl}_2(L_d)$ cyclic nontrivial, Theorem 5.5), and $r_2(d) = 2$
   (Theorem 5.6) for odd squarefree $d > 2$.
2. The CM Hasse unit indices $Q_{\mathbb{Q}(\sqrt{2}, \sqrt{-d})} = 1$ and
   $q(\mathbb{Q}(\sqrt{2}, \sqrt{-d})) = 1$ for odd squarefree $d > 3$, together with
   $Q_{L_d} = 1$ when $d \equiv 1 \pmod 4$, yielding the universal $2$-part class number identity
   $4 h_2(L_d) = Q_{L_d} h_2(L_d^+) h_2(-d) h_2(-2d)$.

## Main declarations

- `Papers.arxiv_1905_01225.twoRankTriquadratic_eq_zero_iff`,
  `Papers.arxiv_1905_01225.subsingleton_twoClassGroup_triquadraticField_iff`: Theorem 5.4.
- `Papers.arxiv_1905_01225.twoRankTriquadratic_eq_one_iff`,
  `Papers.arxiv_1905_01225.isCyclic_nontrivial_twoClassGroup_triquadraticField_iff`:
  Theorem 5.5.
- `Papers.arxiv_1905_01225.twoRankTriquadratic_eq_two_iff`: Theorem 5.6.
- `Papers.arxiv_1905_01225.indexRealUnits_biquadraticSqrtTwo_neg_eq_one`,
  `Papers.arxiv_1905_01225.fullUnitIndex_biquadraticSqrtTwo_neg_eq_one`,
  `Papers.arxiv_1905_01225.indexRealUnits_triquadraticField_eq_one_of_mod_four_eq_one`,
  `Papers.arxiv_1905_01225.two_mul_twoClassNumber_triquadraticField_eq_mul_biquadratic`,
  `Papers.arxiv_1905_01225.four_mul_twoClassNumber_triquadraticField`.

## Source correspondence

- `main.tex` (`arXiv:1905.01225v4`):
  - Section 5.1, Theorems 5.4–5.5 (lines 581–592).
  - Section 5.2, Theorem 5.6 (, lines 597–608).
  - Section 5.3, $Q_{K'} = 1$, $Q_{L_p} = 1$ ($p \equiv 1 \pmod 8$), and
    $4 h_2(L_d) = Q_{L_d} h_2(L_d^+) h_2(-d) h_2(-2d)$ (lines 688–706, 974–975).
-/

public section

namespace Papers.arxiv_1905_01225

open IntermediateField IsDedekindDomain Module NumberField NumberField.InfinitePlace
  NumberField.Units Polynomial
open scoped NumberField

/-! ### 1. Sections 5.1–5.2 — Classification of $2$-rank $\le 2$ -/

/-- Basic positivity, oddness, squarefreeness, compositeness, and prime-factor properties for a
product of two distinct odd primes. -/
theorem odd_prime_pair_props_of_ne {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b)
    (ha2 : a ≠ 2) (hb2 : b ≠ 2) :
    2 < (a : ℤ) * b ∧ Odd ((a : ℤ) * b) ∧ Squarefree ((a : ℤ) * b) ∧
      ¬ ((a : ℤ) * b).natAbs.Prime ∧ ((a : ℤ) * b).natAbs.primeFactors = {a, b} := by
  have hS : ({a, b} : Finset ℕ).Nonempty := by simp
  have hpS : ∀ p ∈ ({a, b} : Finset ℕ), p.Prime := by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
  have hoS : ∀ p ∈ ({a, b} : Finset ℕ), p ≠ 2 := by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
  obtain ⟨hd, hodd, hsf, hpf⟩ := prod_primes_props hS hpS hoS
  rw [Finset.prod_pair hab] at hd hodd hsf hpf
  have hcomp : ¬ ((a : ℤ) * b).natAbs.Prime := fun hpr ↦ by
    have hcard := congrArg Finset.card hpf
    rw [hpr.primeFactors, Finset.card_singleton, Finset.card_pair hab] at hcard
    omega
  exact ⟨hd, hodd, hsf, hcomp, hpf⟩

private lemma twoRankTriquadratic_eq_three_of_mod_eight_seven_seven {a b : ℕ} (ha : a.Prime)
    (hb : b.Prime) (hab : a ≠ b) (ha8 : a % 8 = 7) (hb8 : b % 8 = 7) :
    twoRankTriquadratic ((a : ℤ) * b) = 3 := by
  obtain ⟨hd', hodd', hsf', -, hpf⟩ :=
    odd_prime_pair_props_of_ne ha hb hab (by omega) (by omega)
  have h3 := twoRankTriquadratic_of_forall_primeFactors_mod_eight_eq_seven hd' hodd' hsf'
    (fun r hr ↦ by
      rw [hpf, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> assumption)
  rwa [hpf, Finset.card_pair hab] at h3

private lemma card_ramifiedSupport_pair_ne_one {d : ℤ} {a b : ℕ} (hodd : Odd d) (hsf : Squarefree d)
    (hgt : 1 < d.natAbs) (hab : a ≠ b) (hpf : d.natAbs.primeFactors = {a, b})
    (ha1 : a % 8 ≠ 1) (hb1 : b % 8 ≠ 1) :
    (TauCeti.NumberField.ramifiedSupport cyclotomicEightField (triquadraticField d)).card = 4 := by
  have hfilt : (d.natAbs.primeFactors.filter (· % 8 = 1)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff, hpf]
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> assumption
  rw [card_ramifiedSupport_triquadraticField hodd hsf hgt, hfilt, hpf, Finset.card_pair hab]

private lemma twoRankTriquadratic_eq_one_of_mod_eight_three_five {q p : ℕ} (hq : q.Prime)
    (hp : p.Prime) (hq8 : q % 8 = 3) (hp8 : p % 8 = 5) :
    twoRankTriquadratic ((q : ℤ) * p) = 1 := by
  have hne : q ≠ p := by omega
  obtain ⟨hd, hodd, hsf, _, hpf⟩ :=
    odd_prime_pair_props_of_ne hq hp hne (by omega) (by omega)
  have ht := card_ramifiedSupport_pair_ne_one hodd hsf (by omega) hne hpf (by omega) (by omega)
  rw [twoRankTriquadratic_of_exists_five_and_three_mod_eight hd hodd hsf
    ⟨p, by rw [hpf]; simp, q, by rw [hpf]; simp, hp8, hq8⟩, ht]

private lemma twoRankTriquadratic_eq_two_of_mod_eight_three_three {q₁ q₂ : ℕ} (hq₁ : q₁.Prime)
    (hq₂ : q₂.Prime) (hne : q₁ ≠ q₂) (hq₁8 : q₁ % 8 = 3) (hq₂8 : q₂ % 8 = 3) :
    twoRankTriquadratic ((q₁ : ℤ) * q₂) = 2 := by
  obtain ⟨hd, hodd, hsf, _, hpf⟩ :=
    odd_prime_pair_props_of_ne hq₁ hq₂ hne (by omega) (by omega)
  rw [twoRankTriquadratic_of_forall_primeFactors_mod_eight_eq_three hd hodd hsf (fun r hr ↦ by
      rw [hpf, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> assumption),
    hpf, Finset.card_pair hne]

private lemma twoRankTriquadratic_eq_two_of_mod_eight_five_five {p₁ p₂ : ℕ} (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) (hp₁8 : p₁ % 8 = 5) (hp₂8 : p₂ % 8 = 5) :
    twoRankTriquadratic ((p₁ : ℤ) * p₂) = 2 := by
  obtain ⟨hd, hodd, hsf, _, hpf⟩ :=
    odd_prime_pair_props_of_ne hp₁ hp₂ hne (by omega) (by omega)
  rw [twoRankTriquadratic_of_forall_primeFactors_mod_eight_eq_five hd hodd hsf (fun r hr ↦ by
      rw [hpf, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> assumption),
    hpf, Finset.card_pair hne]

private lemma twoRankTriquadratic_eq_two_of_mod_eight_three_seven {q₁ q₂ : ℕ} (hq₁ : q₁.Prime)
    (hq₂ : q₂.Prime) (hq₁8 : q₁ % 8 = 3) (hq₂8 : q₂ % 8 = 7) :
    twoRankTriquadratic ((q₁ : ℤ) * q₂) = 2 := by
  have hne : q₁ ≠ q₂ := by omega
  obtain ⟨hd, hodd, hsf, hcomp, hpf⟩ :=
    odd_prime_pair_props_of_ne hq₁ hq₂ hne (by omega) (by omega)
  have ht := card_ramifiedSupport_pair_ne_one hodd hsf (by omega) hne hpf (by omega) (by omega)
  obtain ⟨hdisj, hiff⟩ := twoRankTriquadratic_of_exists_three_mod_eight hd hodd hsf hcomp
    ⟨q₁, by rw [hpf]; simp, hq₁8⟩ (fun r hr ↦ by
      rw [hpf, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> omega)
  rw [ht] at hdisj hiff
  have hno1 : ¬ ∃ p ∈ ((q₁ : ℤ) * q₂).natAbs.primeFactors,
      p % 8 = 1 ∧ biquadResidueTwo p = -1 := by
    rw [hpf]
    rintro ⟨p, hp, hp1, -⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> omega
  have hne1 : twoRankTriquadratic ((q₁ : ℤ) * q₂) ≠ 4 - 3 := mt hiff.mp hno1
  omega

private lemma twoRankTriquadratic_eq_two_of_mod_eight_five_seven {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hp8 : p % 8 = 5) (hq8 : q % 8 = 7) :
    twoRankTriquadratic ((p : ℤ) * q) = 2 := by
  have hne : p ≠ q := by omega
  obtain ⟨hd, hodd, hsf, hcomp, hpf⟩ :=
    odd_prime_pair_props_of_ne hp hq hne (by omega) (by omega)
  have ht := card_ramifiedSupport_pair_ne_one hodd hsf (by omega) hne hpf (by omega) (by omega)
  obtain ⟨hdisj, hiff⟩ := twoRankTriquadratic_of_exists_five_mod_eight hd hodd hsf hcomp
    ⟨p, by rw [hpf]; simp, hp8⟩ (fun r hr ↦ by
      rw [hpf, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> omega)
  rw [ht] at hdisj hiff
  have hno1 : ¬ ∃ r ∈ ((p : ℤ) * q).natAbs.primeFactors,
      r % 8 = 1 ∧ biquadResidueTwo r ≠ biquadResidueAtTwo r := by
    rw [hpf]
    rintro ⟨r, hr, hr1, -⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> omega
  have hne1 : twoRankTriquadratic ((p : ℤ) * q) ≠ 4 - 3 := mt hiff.mp hno1
  omega

private lemma prime_mod_eight_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
  have hodd := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr hp2
  omega

private lemma mem_primeFactors_odd {d : ℤ} (hodd : Odd d) (p : ℕ)
    (hp : p ∈ d.natAbs.primeFactors) : p.Prime ∧ p ≠ 2 := by
  refine ⟨Nat.prime_of_mem_primeFactors hp, fun h2 ↦ ?_⟩
  subst h2
  have h2d : (2 : ℤ) ∣ d := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨k, rfl⟩ := hodd
  omega

private lemma twoRankTriquadratic_le_two_structure {d : ℤ} (hd2 : 2 < d) (hodd : Odd d)
    (hsf : Squarefree d) (hle : twoRankTriquadratic d ≤ 2) :
    (d.natAbs.Prime ∧ d = (d.natAbs : ℤ)) ∨
      (∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧ a % 8 ≠ 1 ∧ b % 8 ≠ 1 ∧
        a ≠ 2 ∧ b ≠ 2 ∧ d = (a : ℤ) * b) := by
  have hgt : 1 < d.natAbs := by omega
  have hsf_nat : Squarefree d.natAbs := Int.squarefree_natAbs.mpr hsf
  have hrk := twoRankTriquadratic_eq hodd hsf hgt
  have ht := card_ramifiedSupport_triquadraticField hodd hsf hgt
  have he := unitNormIndex_le_two hodd hsf hgt
  have hr_pos : 1 ≤ d.natAbs.primeFactors.card := by
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (n := d.natAbs) (by omega)
    exact Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩⟩
  have hqr_le : (d.natAbs.primeFactors.filter (· % 8 = 1)).card +
      d.natAbs.primeFactors.card ≤ 2 := by omega
  have hr_le : d.natAbs.primeFactors.card ≤ 2 := by omega
  rcases (by omega : d.natAbs.primeFactors.card = 1 ∨ d.natAbs.primeFactors.card = 2) with
    hr1 | hr2
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hr1
    have hprod := Nat.prod_primeFactors_of_squarefree hsf_nat
    rw [hp, Finset.prod_singleton] at hprod
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hp]; simp)
    exact .inl ⟨hprod ▸ hp_prime, by omega⟩
  · have hq0 : (d.natAbs.primeFactors.filter (· % 8 = 1)).card = 0 := by omega
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hq0
    obtain ⟨a, b, hab, hpf⟩ := Finset.card_eq_two.mp hr2
    have hprod := Nat.prod_primeFactors_of_squarefree hsf_nat
    rw [hpf, Finset.prod_pair hab] at hprod
    obtain ⟨ha, ha2⟩ := mem_primeFactors_odd hodd a (by rw [hpf]; simp)
    obtain ⟨hb, hb2⟩ := mem_primeFactors_odd hodd b (by rw [hpf]; simp)
    refine .inr ⟨a, b, ha, hb, hab, hq0 (x := a) (by rw [hpf]; simp),
      hq0 (x := b) (by rw [hpf]; simp), ha2, hb2, ?_⟩
    have : (d.natAbs : ℤ) = (a : ℤ) * b := by exact_mod_cast hprod.symm
    omega

/-- **Theorem 5.4 ($2$-rank $0$ form):** for an odd squarefree integer $d > 2$, $r_2(d) = 0$ if
and only if $d$ is a prime congruent to $3$ or $5 \pmod 8$. -/
theorem twoRankTriquadratic_eq_zero_iff {d : ℤ} (hd2 : 2 < d) (hodd : Odd d)
    (hsf : Squarefree d) :
    twoRankTriquadratic d = 0 ↔
      d.natAbs.Prime ∧ (d.natAbs % 8 = 3 ∨ d.natAbs % 8 = 5) := by
  constructor
  · intro h0
    rcases twoRankTriquadratic_le_two_structure hd2 hodd hsf (by omega) with
      ⟨hp, hd_eq⟩ | ⟨a, b, ha, hb, hab, ha1, hb1, ha2, hb2, rfl⟩
    · have hp2 : d.natAbs ≠ 2 := fun h ↦ by omega
      rcases prime_mod_eight_cases hp hp2 with h1 | h3 | h5 | h7
      · exfalso
        have h23 := twoRankTriquadratic_prime_of_mod_eight_eq_one hp h1
        have h01 := unitNormIndex_prime_mod_eight_eq_one_eq_zero_or_one hp h1
        rw [← hd_eq] at h23 h01; omega
      · exact ⟨hp, .inl h3⟩
      · exact ⟨hp, .inr h5⟩
      · exfalso
        have h1 := twoRankTriquadratic_prime_of_mod_eight_eq_seven hp h7
        rw [← hd_eq] at h1; omega
    · exfalso
      rcases prime_mod_eight_cases ha ha2 with h | ha3 | ha5 | ha7 <;>
        rcases prime_mod_eight_cases hb hb2 with h' | hb3 | hb5 | hb7
      all_goals try exact absurd ‹_› ha1
      all_goals try exact absurd ‹_› hb1
      · have := twoRankTriquadratic_eq_two_of_mod_eight_three_three ha hb hab ha3 hb3; omega
      · have := twoRankTriquadratic_eq_one_of_mod_eight_three_five ha hb ha3 hb5; omega
      · have := twoRankTriquadratic_eq_two_of_mod_eight_three_seven ha hb ha3 hb7; omega
      · have := twoRankTriquadratic_eq_one_of_mod_eight_three_five hb ha hb3 ha5
        rw [mul_comm] at this; omega
      · have := twoRankTriquadratic_eq_two_of_mod_eight_five_five ha hb hab ha5 hb5; omega
      · have := twoRankTriquadratic_eq_two_of_mod_eight_five_seven ha hb ha5 hb7; omega
      · have := twoRankTriquadratic_eq_two_of_mod_eight_three_seven hb ha hb3 ha7
        rw [mul_comm] at this; omega
      · have := twoRankTriquadratic_eq_two_of_mod_eight_five_seven hb ha hb5 ha7
        rw [mul_comm] at this; omega
      · have := twoRankTriquadratic_eq_three_of_mod_eight_seven_seven ha hb hab ha7 hb7; omega
  · rintro ⟨hp, h35⟩
    rw [show d = (d.natAbs : ℤ) by omega]
    exact twoRankTriquadratic_prime_of_mod_eight_eq_three_or_five hp h35

/-- **Theorem 5.4 (`main.tex` Section 5.1):** for an odd squarefree integer $d > 2$, the $2$-class
group $\mathrm{Cl}_2(L_d)$ is trivial if and only if $d$ is a prime congruent to $3$ or
$5 \pmod 8$. -/
theorem subsingleton_twoClassGroup_triquadraticField_iff {d : ℤ} (hd2 : 2 < d) (hodd : Odd d)
    (hsf : Squarefree d) :
    Subsingleton (twoClassGroup (triquadraticField d)) ↔
      d.natAbs.Prime ∧ (d.natAbs % 8 = 3 ∨ d.natAbs % 8 = 5) := by
  rw [subsingleton_twoClassGroup_iff, ← twoRankTriquadratic_def]
  exact twoRankTriquadratic_eq_zero_iff hd2 hodd hsf

/-- **Theorem 5.5 ($2$-rank $1$ form):** for an odd squarefree integer $d > 2$, $r_2(d) = 1$ if
and only if either $d$ is a prime congruent to $7 \pmod 8$ or $d = qp$ with primes
$q \equiv 3 \pmod 8$ and $p \equiv 5 \pmod 8$. -/
theorem twoRankTriquadratic_eq_one_iff {d : ℤ} (hd2 : 2 < d) (hodd : Odd d)
    (hsf : Squarefree d) :
    twoRankTriquadratic d = 1 ↔
      (d.natAbs.Prime ∧ d.natAbs % 8 = 7) ∨
      (∃ q p : ℕ, q.Prime ∧ p.Prime ∧ q % 8 = 3 ∧ p % 8 = 5 ∧ d = q * p) := by
  constructor
  · intro h1
    rcases twoRankTriquadratic_le_two_structure hd2 hodd hsf (by omega) with
      ⟨hp, hd_eq⟩ | ⟨a, b, ha, hb, hab, ha1, hb1, ha2, hb2, rfl⟩
    · have hp2 : d.natAbs ≠ 2 := fun h ↦ by omega
      rcases prime_mod_eight_cases hp hp2 with hp1 | hp3 | hp5 | hp7
      · exfalso
        have h23 := twoRankTriquadratic_prime_of_mod_eight_eq_one hp hp1
        have h01 := unitNormIndex_prime_mod_eight_eq_one_eq_zero_or_one hp hp1
        rw [← hd_eq] at h23 h01; omega
      · exfalso
        have h0 := twoRankTriquadratic_prime_of_mod_eight_eq_three_or_five hp (.inl hp3)
        rw [← hd_eq] at h0; omega
      · exfalso
        have h0 := twoRankTriquadratic_prime_of_mod_eight_eq_three_or_five hp (.inr hp5)
        rw [← hd_eq] at h0; omega
      · exact .inl ⟨hp, hp7⟩
    · rcases prime_mod_eight_cases ha ha2 with h | ha3 | ha5 | ha7 <;>
        rcases prime_mod_eight_cases hb hb2 with h' | hb3 | hb5 | hb7
      all_goals try exact absurd ‹_› ha1
      all_goals try exact absurd ‹_› hb1
      · exfalso
        have := twoRankTriquadratic_eq_two_of_mod_eight_three_three ha hb hab ha3 hb3; omega
      · exact .inr ⟨a, b, ha, hb, ha3, hb5, rfl⟩
      · exfalso
        have := twoRankTriquadratic_eq_two_of_mod_eight_three_seven ha hb ha3 hb7; omega
      · exact .inr ⟨b, a, hb, ha, hb3, ha5, mul_comm _ _⟩
      · exfalso
        have := twoRankTriquadratic_eq_two_of_mod_eight_five_five ha hb hab ha5 hb5; omega
      · exfalso
        have := twoRankTriquadratic_eq_two_of_mod_eight_five_seven ha hb ha5 hb7; omega
      · exfalso
        have := twoRankTriquadratic_eq_two_of_mod_eight_three_seven hb ha hb3 ha7
        rw [mul_comm] at this; omega
      · exfalso
        have := twoRankTriquadratic_eq_two_of_mod_eight_five_seven hb ha hb5 ha7
        rw [mul_comm] at this; omega
      · exfalso
        have := twoRankTriquadratic_eq_three_of_mod_eight_seven_seven ha hb hab ha7 hb7; omega
  · rintro (⟨hp, hp7⟩ | ⟨q, p, hq, hp, hq3, hp5, rfl⟩)
    · rw [show d = (d.natAbs : ℤ) by omega]
      exact twoRankTriquadratic_prime_of_mod_eight_eq_seven hp hp7
    · exact twoRankTriquadratic_eq_one_of_mod_eight_three_five hq hp hq3 hp5

/-- **Theorem 5.5 (`main.tex` Section 5.1):** for an odd squarefree integer $d > 2$, the $2$-class
group $\mathrm{Cl}_2(L_d)$ is cyclic nontrivial if and only if either $d$ is a prime congruent to
$7 \pmod 8$ or $d = qp$ with primes $q \equiv 3 \pmod 8$ and $p \equiv 5 \pmod 8$. -/
theorem isCyclic_nontrivial_twoClassGroup_triquadraticField_iff {d : ℤ} (hd2 : 2 < d)
    (hodd : Odd d) (hsf : Squarefree d) :
    (IsCyclic (twoClassGroup (triquadraticField d)) ∧
        Nontrivial (twoClassGroup (triquadraticField d))) ↔
      (d.natAbs.Prime ∧ d.natAbs % 8 = 7) ∨
      (∃ q p : ℕ, q.Prime ∧ p.Prime ∧ q % 8 = 3 ∧ p % 8 = 5 ∧ d = q * p) := by
  rw [isCyclic_and_nontrivial_twoClassGroup_iff, ← twoRankTriquadratic_def]
  exact twoRankTriquadratic_eq_one_iff hd2 hodd hsf

/-- **Theorem 5.6 (, `main.tex` Section 5.2):** for an odd squarefree
integer $d > 2$, $r_2(d) = 2$ if and only if $d$ has one of the five prime factorizations:
(1) $q_1 q_2$ with $q_1 \ne q_2$, $q_1 \equiv q_2 \equiv 3 \pmod 8$,
(2) $p_1 p_2$ with $p_1 \ne p_2$, $p_1 \equiv p_2 \equiv 5 \pmod 8$,
(3) $q_1 q_2$ with $q_1 \equiv 3 \pmod 8$, $q_2 \equiv 7 \pmod 8$,
(4) $pq$ with $p \equiv 5 \pmod 8$, $q \equiv 7 \pmod 8$, or
(5) prime $p \equiv 1 \pmod 8$ with $p \equiv 9 \pmod{16}$ or
$\left(\frac{2}{p}\right)_4 \ne \left(\frac{p}{2}\right)_4$. -/
theorem twoRankTriquadratic_eq_two_iff {d : ℤ} (hd2 : 2 < d) (hodd : Odd d)
    (hsf : Squarefree d) :
    twoRankTriquadratic d = 2 ↔
      (∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ ≠ q₂ ∧
        q₁ % 8 = 3 ∧ q₂ % 8 = 3 ∧ d = q₁ * q₂) ∨
      (∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧
        p₁ % 8 = 5 ∧ p₂ % 8 = 5 ∧ d = p₁ * p₂) ∨
      (∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ % 8 = 3 ∧ q₂ % 8 = 7 ∧ d = q₁ * q₂) ∨
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 8 = 5 ∧ q % 8 = 7 ∧ d = p * q) ∨
      (d.natAbs.Prime ∧ d.natAbs % 8 = 1 ∧
        (d.natAbs % 16 = 9 ∨ biquadResidueTwo d.natAbs ≠ biquadResidueAtTwo d.natAbs)) := by
  constructor
  · intro h2
    rcases twoRankTriquadratic_le_two_structure hd2 hodd hsf (by omega) with
      ⟨hp, hd_eq⟩ | ⟨a, b, ha, hb, hab, ha1, hb1, ha2, hb2, rfl⟩
    · have hp2 : d.natAbs ≠ 2 := fun h ↦ by omega
      rcases prime_mod_eight_cases hp hp2 with hp1 | hp3 | hp5 | hp7
      · refine .inr (.inr (.inr (.inr ⟨hp, hp1, ?_⟩)))
        rw [← twoRankTriquadratic_prime_mod_eight_eq_one_eq_two_iff hp hp1, ← hd_eq]
        exact h2
      · exfalso
        have h0 := twoRankTriquadratic_prime_of_mod_eight_eq_three_or_five hp (.inl hp3)
        rw [← hd_eq] at h0; omega
      · exfalso
        have h0 := twoRankTriquadratic_prime_of_mod_eight_eq_three_or_five hp (.inr hp5)
        rw [← hd_eq] at h0; omega
      · exfalso
        have h1 := twoRankTriquadratic_prime_of_mod_eight_eq_seven hp hp7
        rw [← hd_eq] at h1; omega
    · rcases prime_mod_eight_cases ha ha2 with h | ha3 | ha5 | ha7 <;>
        rcases prime_mod_eight_cases hb hb2 with h' | hb3 | hb5 | hb7
      all_goals try exact absurd ‹_› ha1
      all_goals try exact absurd ‹_› hb1
      · exact .inl ⟨a, b, ha, hb, hab, ha3, hb3, rfl⟩
      · exfalso
        have := twoRankTriquadratic_eq_one_of_mod_eight_three_five ha hb ha3 hb5; omega
      · exact .inr (.inr (.inl ⟨a, b, ha, hb, ha3, hb7, rfl⟩))
      · exfalso
        have := twoRankTriquadratic_eq_one_of_mod_eight_three_five hb ha hb3 ha5
        rw [mul_comm] at this; omega
      · exact .inr (.inl ⟨a, b, ha, hb, hab, ha5, hb5, rfl⟩)
      · exact .inr (.inr (.inr (.inl ⟨a, b, ha, hb, ha5, hb7, rfl⟩)))
      · exact .inr (.inr (.inl ⟨b, a, hb, ha, hb3, ha7, mul_comm _ _⟩))
      · exact .inr (.inr (.inr (.inl ⟨b, a, hb, ha, hb5, ha7, mul_comm _ _⟩)))
      · exfalso
        have := twoRankTriquadratic_eq_three_of_mod_eight_seven_seven ha hb hab ha7 hb7; omega
  · rintro (⟨q₁, q₂, hq₁, hq₂, hne, hq₁3, hq₂3, rfl⟩ |
        ⟨p₁, p₂, hp₁, hp₂, hne, hp₁5, hp₂5, rfl⟩ |
        ⟨q₁, q₂, hq₁, hq₂, hq₁3, hq₂7, rfl⟩ |
        ⟨p, q, hp, hq, hp5, hq7, rfl⟩ |
        ⟨hp, hp1, hcond⟩)
    · exact twoRankTriquadratic_eq_two_of_mod_eight_three_three hq₁ hq₂ hne hq₁3 hq₂3
    · exact twoRankTriquadratic_eq_two_of_mod_eight_five_five hp₁ hp₂ hne hp₁5 hp₂5
    · exact twoRankTriquadratic_eq_two_of_mod_eight_three_seven hq₁ hq₂ hq₁3 hq₂7
    · exact twoRankTriquadratic_eq_two_of_mod_eight_five_seven hp hq hp5 hq7
    · rw [show d = (d.natAbs : ℤ) by omega]
      exact (twoRankTriquadratic_prime_mod_eight_eq_one_eq_two_iff hp hp1).mpr hcond

/-! ### 2. Unit indices $Q_{K'} = 1$, $Q_{L_d} = 1$ ($d \equiv 1 \pmod 4$), and $4 h_2(L_d)$ -/

private lemma sq_ne_neg_three_triquadraticField_aux {d : ℤ} (hd5 : 5 ≤ d) (hodd : Odd d)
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
  have hmem := triquadRad_mem d i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h <;> rw [h] at hm <;> omega

private lemma biquadraticSqrtTwo_neg_torsionOrder {d : ℤ} (hd3 : 3 < d) (hodd : Odd d)
    (hsf : Squarefree d) :
    biquadraticSqrtTwo (-d) ≤ triquadraticField d ∧
      Module.finrank ℚ (biquadraticSqrtTwo (-d)) = 4 ∧
      IsGalois ℚ (biquadraticSqrtTwo (-d)) ∧
      IsTotallyComplex (biquadraticSqrtTwo (-d)) ∧
      Complex.I ∉ biquadraticSqrtTwo (-d) ∧
      torsionOrder (biquadraticSqrtTwo (-d)) = 2 := by
  have hd5 : 5 ≤ d := by obtain ⟨k, rfl⟩ := hodd; omega
  have hgt : 1 < d.natAbs := by omega
  have hcop : IsCoprime (2 : ℤ) d := by obtain ⟨k, rfl⟩ := hodd; exact ⟨-k, 1, by ring⟩
  have hsf_2d := squarefree_mul_iff.mpr ⟨hcop.isRelPrime, Int.prime_two.squarefree, hsf⟩
  have hBm_le : biquadraticSqrtTwo (-d) ≤ triquadraticField d := by
    rw [← triquadraticField_neg d]
    exact adjoin_le_iff.mpr (by rintro z (rfl | rfl) <;> exact subset_adjoin ℚ _ (by simp))
  have hfinBm : Module.finrank ℚ (biquadraticSqrtTwo (-d)) = 4 :=
    finrank_adjoin_pair_eq_four (by rw [← Complex.ofReal_pow]; norm_num) (csqrtInt_sq (-d))
      Int.prime_two.squarefree (by decide) hsf.neg (by omega)
      (by simpa [mul_neg] using hsf_2d.neg) (by omega)
  have hInot : Complex.I ∉ biquadraticSqrtTwo (-d) := fun hiBm ↦ by
    have htopL : triquadraticField d ≤ biquadraticSqrtTwo (-d) := by
      rw [← triquadraticField_neg d]; refine adjoin_le_iff.mpr ?_
      rintro z (rfl | rfl | rfl)
      exacts [hiBm, subset_adjoin ℚ _ (by simp), subset_adjoin ℚ _ (by simp)]
    have h8 := finrank_triquadraticField hodd hsf hgt
    rw [← le_antisymm hBm_le htopL, hfinBm] at h8
    omega
  obtain ⟨hgB, hexpB⟩ := adjoin_pair_galois_exp (x := ((Real.sqrt 2 : ℝ) : ℂ))
    (y := csqrtInt (-d)) (a := 2) (b := ((-d : ℤ) : ℚ))
    (by simp [← Complex.ofReal_pow]) (by simp [csqrtInt_sq])
  have _ : IsGalois ℚ (biquadraticSqrtTwo (-d)) := hgB
  have hcompB : IsTotallyComplex (biquadraticSqrtTwo (-d)) :=
    NumberField.isTotallyComplex_of_sq_ratCast_of_neg
      (x := (⟨csqrtInt (-d), subset_adjoin ℚ _ (by simp)⟩ : biquadraticSqrtTwo (-d)))
      (r := (-d : ℚ)) (Subtype.ext (by simp [csqrtInt_sq])) (by exact_mod_cast (by omega : -d < 0))
  have hno1B : ∀ x : biquadraticSqrtTwo (-d), x ^ 2 ≠ -1 := fun x hx ↦ hInot <| by
    have hxC : (x : ℂ) ^ 2 = Complex.I ^ 2 := by
      simpa [Complex.I_sq] using congrArg (biquadraticSqrtTwo (-d)).val hx
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxC with h | h
    exacts [h ▸ x.2, neg_eq_iff_eq_neg.mp h.symm ▸ neg_mem x.2]
  have hwB : torsionOrder (biquadraticSqrtTwo (-d)) = 2 :=
    (TauCeti.Multiquadratic.torsionOrder_eq_two_iff_forall_sq_ne hexpB).mpr
      ⟨hno1B, fun x hx ↦ sq_ne_neg_three_triquadraticField_aux hd5 hodd hsf ⟨(x : ℂ), hBm_le x.2⟩
        (Subtype.ext (congrArg (Subtype.val : biquadraticSqrtTwo (-d) → ℂ) hx))⟩
  exact ⟨hBm_le, hfinBm, hgB, hcompB, hInot, hwB⟩

private lemma sqrt2_unit_isSquare_of_pos_embeddings (v : (𝓞 (quadraticSubfield 2))ˣ)
    {σ : quadraticSubfield 2 ≃ₐ[ℚ] quadraticSubfield 2} (hσ : σ ≠ 1)
    (hpos1 : 0 < ((v : quadraticSubfield 2) : ℂ).re)
    (hpos2 : 0 < (σ (v : quadraticSubfield 2) : ℂ).re) :
    ∃ s : (𝓞 (quadraticSubfield 2))ˣ, v = s ^ 2 := by
  let F₂ := quadraticSubfield 2
  have hc2 : csqrtInt 2 = ((Real.sqrt 2 : ℝ) : ℂ) := by
    rw [csqrtInt_of_nonneg (by decide)]; rfl
  obtain ⟨hF2, -, hF_gal⟩ := quadraticSubfield_props Int.prime_two.squarefree (by decide)
  have hF_real : IsTotallyReal F₂ := NumberField.IsTotallyReal.of_zero_lt_discr
    (by rw [(quadraticSubfield_finrank_and_discr Int.prime_two.squarefree (by decide)).2,
      TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one (by omega)]; norm_num)
    (by rw [hF2]; norm_num)
  let r2F : F₂ := ⟨((Real.sqrt 2 : ℝ) : ℂ), by rw [← hc2]; exact subset_adjoin ℚ _ (by simp)⟩
  have hr2_sq : r2F ^ 2 = algebraMap ℤ F₂ 2 := Subtype.ext (by
    change (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = ((2 : ℤ) : ℂ)
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num)
  have hr2_nsq : ¬ IsSquare ((2 : ℤ) : ℚ) :=
    not_isSquare_intCast_of_squarefree_of_ne_one Int.prime_two.squarefree (by decide)
  let θ : 𝓞 F₂ := NumberField.integralSqrt hr2_sq
  have hmin : minpoly ℤ θ = X ^ 2 - 2 := by
    simpa using NumberField.minpoly_integralSqrt hr2_sq hr2_nsq
  have hgen : Algebra.adjoin ℚ {(θ : F₂)} = ⊤ :=
    TauCeti.Multiquadratic.adjoin_integralSqrt_eq_top hF2 hr2_sq hr2_nsq
  have hθC : ((θ : F₂) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by
    simp [θ, r2F, NumberField.algebraMap_integralSqrt]
  let eps2F : (𝓞 F₂)ˣ := Units.mkOfMulEqOne (1 + θ) (θ - 1)
    (TauCeti.NumberField.Sqrt2.one_add_mul_sub_one_eq_one hmin)
  have htop := TauCeti.NumberField.Sqrt2.closure_sup_torsion_eq_top hmin hgen (u := eps2F) rfl
  have hv_mem : v ∈ Subgroup.closure {eps2F} ⊔ NumberField.Units.torsion F₂ :=
    htop.symm ▸ Subgroup.mem_top v
  obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup.mp hv_mem
  obtain ⟨k, rfl⟩ := Subgroup.mem_closure_singleton.mp ha
  have hb_sq : b ^ 2 = 1 := by
    have hcard := TauCeti.Multiquadratic.torsionOrder_eq_two_of_isTotallyReal F₂
    rw [NumberField.Units.torsionOrder] at hcard
    have hord := Subgroup.orderOf_dvd_natCard (s := NumberField.Units.torsion F₂) hb
    rw [hcard] at hord
    obtain ⟨m, hm⟩ := hord
    rw [show (2 : ℕ) = orderOf b * m from hm, pow_mul, pow_orderOf_eq_one, one_pow]
  have hb_cases : b = 1 ∨ b = -1 := by
    have hbO : (b : 𝓞 F₂) ^ 2 = 1 := by
      have h := congrArg (fun x : (𝓞 F₂)ˣ ↦ (x : 𝓞 F₂)) hb_sq; simpa [pow_two] using h
    rcases sq_eq_one_iff.mp hbO with h | h
    exacts [.inl (Units.ext h), .inr (Units.ext h)]
  have hF2_real : ∀ x : F₂, (x : ℂ).im = 0 := fun x ↦ by
    have hr := ComplexEmbedding.isReal_iff.mp
      (IsTotallyReal.complexEmbedding_isReal F₂.val.toRingHom)
    exact (Complex.im_eq_zero_iff_isSelfAdjoint (x : ℂ)).mpr (RingHom.congr_fun hr x)
  have hre_mul : ∀ x y : F₂, ((x * y : F₂) : ℂ).re = (x : ℂ).re * (y : ℂ).re := fun x y ↦ by
    simp [Complex.mul_re, hF2_real x, hF2_real y]
  have hre_zpow : ∀ (φ : F₂ →+* F₂) (x : (𝓞 F₂)ˣ) (n : ℤ),
      (φ ((x ^ n : (𝓞 F₂)ˣ) : F₂) : ℂ).re = (φ (x : F₂) : ℂ).re ^ n := fun φ x n ↦ by
    let hhom : (𝓞 F₂)ˣ →* ℝˣ :=
      { toFun := fun u ↦ Units.mk0 (φ (u : F₂) : ℂ).re (fun h0 ↦ by
          have hC0 : (φ (u : F₂) : ℂ) = 0 := Complex.ext h0 (hF2_real (φ (u : F₂)))
          have hφ0 : φ (u : F₂) = 0 := Subtype.ext hC0
          exact NumberField.Units.coe_ne_zero u (φ.injective (hφ0.trans (map_zero φ).symm)))
        map_one' := Units.ext (by simp)
        map_mul' := fun u w ↦ Units.ext (by
          change (φ ((u * w : (𝓞 F₂)ˣ) : F₂) : ℂ).re = _
          have hm : φ ((u * w : (𝓞 F₂)ˣ) : F₂) = φ (u : F₂) * φ (w : F₂) := by
            rw [NumberField.Units.coe_mul, map_mul]
          rw [hm, hre_mul]; rfl) }
    exact (congrArg Units.val (map_zpow hhom x n)).trans (Units.val_zpow_eq_zpow_val (hhom x) n)
  have hσ_r2 : σ r2F = -r2F := by
    have _ : Algebra.IsQuadraticExtension ℚ F₂ := ⟨hF2⟩
    have hsq : (σ r2F) ^ 2 = r2F ^ 2 := by
      rw [← map_pow, hr2_sq, IsScalarTower.algebraMap_apply ℤ ℚ F₂, σ.commutes]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | hneg
    · exfalso
      obtain ⟨q, hq⟩ :=
        (Algebra.IsQuadraticExtension.mem_range_algebraMap_iff_apply_eq_self ℚ F₂ hσ).mpr heq
      have hq_C : ((q : ℚ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) :=
        congrArg (fun z : F₂ ↦ (z : ℂ)) hq
      have hq2_C : ((q ^ 2 : ℚ) : ℂ) = ((2 : ℚ) : ℂ) := by
        push_cast; rw [hq_C, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hq2 : q ^ 2 = 2 := Rat.cast_injective hq2_C
      exact hr2_nsq ⟨q, by simpa [pow_two] using hq2.symm⟩
    · exact hneg
  have heps_coe : (eps2F : F₂) = 1 + r2F := Subtype.ext (by
    change (((1 + θ : 𝓞 F₂) : F₂) : ℂ) = (1 : ℂ) + ((Real.sqrt 2 : ℝ) : ℂ)
    rw [NumberField.RingOfIntegers.coe_eq_algebraMap, map_add, map_one,
      IntermediateField.coe_add, IntermediateField.coe_one, ← hθC])
  have heps_re : ((eps2F : F₂) : ℂ).re = 1 + Real.sqrt 2 := by
    rw [heps_coe]; simp [r2F]
  have hσ_eps_re : (σ (eps2F : F₂) : ℂ).re = 1 - Real.sqrt 2 := by
    rw [heps_coe, map_add, map_one, hσ_r2]; simp [r2F]; ring
  have hprod_eps : ((eps2F : F₂) : ℂ).re * (σ (eps2F : F₂) : ℂ).re = -1 := by
    rw [heps_re, hσ_eps_re]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination -hs2
  have hb_re : ((b : F₂) : ℂ).re = (σ (b : F₂) : ℂ).re := by
    rcases hb_cases with rfl | rfl <;> simp
  have h1mul : ((eps2F ^ k * b : (𝓞 F₂)ˣ) : F₂) =
      ((eps2F ^ k : (𝓞 F₂)ˣ) : F₂) * (b : F₂) := NumberField.Units.coe_mul _ _
  have h2mul : σ ((eps2F ^ k * b : (𝓞 F₂)ˣ) : F₂) =
      σ ((eps2F ^ k : (𝓞 F₂)ˣ) : F₂) * σ (b : F₂) := by rw [h1mul, map_mul]
  rw [h1mul, hre_mul, ← RingHom.id_apply (α := F₂) ((eps2F ^ k : (𝓞 F₂)ˣ) : F₂),
    hre_zpow (RingHom.id F₂)] at hpos1
  rw [h2mul, hre_mul, show (σ ((eps2F ^ k : (𝓞 F₂)ˣ) : F₂) : ℂ).re =
      (σ (eps2F : F₂) : ℂ).re ^ k from hre_zpow σ.toRingHom eps2F k] at hpos2
  change 0 < ((eps2F : F₂) : ℂ).re ^ k * ((b : F₂) : ℂ).re at hpos1
  change 0 < (σ (eps2F : F₂) : ℂ).re ^ k * (σ (b : F₂) : ℂ).re at hpos2
  have hpos_prod : 0 < (((eps2F : F₂) : ℂ).re * (σ (eps2F : F₂) : ℂ).re) ^ k *
      (((b : F₂) : ℂ).re * (σ (b : F₂) : ℂ).re) := by
    have hm : (((eps2F : F₂) : ℂ).re * (σ (eps2F : F₂) : ℂ).re) ^ k *
        (((b : F₂) : ℂ).re * (σ (b : F₂) : ℂ).re) =
        (((eps2F : F₂) : ℂ).re ^ k * ((b : F₂) : ℂ).re) *
          ((σ (eps2F : F₂) : ℂ).re ^ k * (σ (b : F₂) : ℂ).re) := by
      rw [mul_zpow]; ring
    rw [hm]; exact mul_pos hpos1 hpos2
  rw [hprod_eps, ← hb_re, ← sq] at hpos_prod
  have hbk_sq : ((b : F₂) : ℂ).re ^ 2 = 1 := by rcases hb_cases with rfl | rfl <;> norm_num
  rw [hbk_sq, mul_one] at hpos_prod
  have hk_even : Even k := by
    rcases Int.even_or_odd k with hev | ⟨m, rfl⟩
    · exact hev
    · exfalso
      have hm1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
        rw [zpow_add₀ (by norm_num), zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num,
          one_zpow, one_mul, zpow_one]
      linarith
  obtain ⟨m, rfl⟩ := hk_even
  have heps_pos : 0 < ((eps2F : F₂) : ℂ).re ^ (m + m) :=
    zpow_pos (by rw [heps_re]; positivity) _
  have hb_pos : 0 < ((b : F₂) : ℂ).re := by
    by_contra hle
    have hmul_le : ((eps2F : F₂) : ℂ).re ^ (m + m) * ((b : F₂) : ℂ).re ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos heps_pos.le (not_lt.mp hle)
    linarith
  have hb1 : b = 1 := by
    rcases hb_cases with rfl | rfl
    · rfl
    · simp at hb_pos
      norm_num at hb_pos
  refine ⟨eps2F ^ m, ?_⟩
  rw [hb1, mul_one, show m + m = m * 2 by ring, zpow_mul]
  rfl

/-- For every odd squarefree integer $d > 3$, the CM Hasse unit index
$Q_{\mathbb{Q}(\sqrt{2}, \sqrt{-d})}$ equals $1$. -/
theorem indexRealUnits_biquadraticSqrtTwo_neg_eq_one {d : ℤ} (hd3 : 3 < d) (hodd : Odd d)
    (hsf : Squarefree d) :
    IsCMField.indexRealUnits (biquadraticSqrtTwo (-d)) = 1 := by
  let K' := biquadraticSqrtTwo (-d)
  obtain ⟨_, hK4, hgB, hcompB, hInot, hwB⟩ := biquadraticSqrtTwo_neg_torsionOrder hd3 hodd hsf
  have _ : IsGalois ℚ K' := hgB
  have _ : IsTotallyComplex K' := hcompB
  have _ : IsCMField K' := isCMField_biquadraticSqrtTwo_of_neg (by omega)
  by_contra hne1
  have hidx2 : IsCMField.indexRealUnits K' = 2 :=
    (IsCMField.indexRealUnits_eq_one_or_two K').resolve_left hne1
  obtain ⟨u, hu_top⟩ := (IsCMField.indexRealUnits_eq_two_iff K').mp hidx2
  set ζ := IsCMField.unitsMulComplexConjInv K' u
  have hζ_ne1 : ζ ≠ 1 := fun h1 ↦ by
    rw [h1, Subgroup.zpowers_one_eq_bot] at hu_top
    have hm1_tor : IsOfFinOrder (-1 : (𝓞 K')ˣ) :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, by simp⟩
    have hmem : (⟨-1, hm1_tor⟩ : NumberField.Units.torsion K') ∈
        (⊥ : Subgroup (NumberField.Units.torsion K')) :=
      hu_top.symm ▸ Subgroup.mem_top _
    rw [Subgroup.mem_bot, Subtype.ext_iff, Subgroup.coe_one] at hmem
    have hC := congrArg (fun x : (𝓞 K')ˣ ↦ ((x : K') : ℂ)) hmem
    norm_num at hC
  have hζ_sq : (ζ : (𝓞 K')ˣ) ^ 2 = 1 := by
    have hpow := NumberField.Units.pow_torsionOrder_eq_one K' ζ.2
    rw [hwB] at hpow
    exact hpow
  have hζ_eq : (ζ : (𝓞 K')ˣ) = -1 := by
    have hO : ((ζ : (𝓞 K')ˣ) : 𝓞 K') ^ 2 = 1 := by
      have h := congrArg (fun x : (𝓞 K')ˣ ↦ (x : 𝓞 K')) hζ_sq; simpa [pow_two] using h
    rcases sq_eq_one_iff.mp hO with h1 | hm1
    · exact absurd (Subtype.ext (Units.ext h1)) hζ_ne1
    · exact Units.ext hm1
  have hconj_u : IsCMField.unitsComplexConj K' u = -u := by
    have h := IsCMField.unitsMulComplexConjInv_apply K' u
    change (ζ : (𝓞 K')ˣ) = u * (IsCMField.unitsComplexConj K' u)⁻¹ at h
    rw [hζ_eq] at h
    have h1 := congrArg (· * IsCMField.unitsComplexConj K' u) h
    simp only [inv_mul_cancel_right, neg_mul, one_mul] at h1
    rw [← neg_neg (IsCMField.unitsComplexConj K' u), h1]
  let v : (𝓞 K')ˣ := u * IsCMField.unitsComplexConj K' u
  have hv_sq : v = -(u ^ 2) := by
    change u * IsCMField.unitsComplexConj K' u = -(u ^ 2)
    rw [hconj_u, mul_neg, sq]
  have hv_real : v ∈ IsCMField.realUnits K' := by
    rw [← IsCMField.unitsComplexConj_eq_self_iff]
    change IsCMField.unitsComplexConj K' (u * IsCMField.unitsComplexConj K' u) = _
    rw [map_mul]
    have hinv : IsCMField.unitsComplexConj K' (IsCMField.unitsComplexConj K' u) = u :=
      Units.ext (NumberField.RingOfIntegers.ext (IsCMField.complexConj_apply_apply K' _))
    rw [hinv, mul_comm]
  obtain ⟨v₀, hv₀⟩ := (IsCMField.mem_realUnits_iff K' v).mp hv_real
  let F₂ := quadraticSubfield 2
  have hc2 : csqrtInt 2 = ((Real.sqrt 2 : ℝ) : ℂ) := by
    rw [csqrtInt_of_nonneg (by decide)]; rfl
  have hFE : F₂ ≤ K' := adjoin_le_iff.mpr fun z hz ↦ by
    rw [Set.mem_singleton_iff] at hz; subst hz; rw [hc2]; exact subset_adjoin ℚ _ (by simp)
  let _ : Algebra F₂ K' := (IntermediateField.inclusion hFE).toAlgebra
  let _ : IsScalarTower ℚ F₂ K' := IsScalarTower.of_algHom (IntermediateField.inclusion hFE)
  have _ : IsGalois ℚ F₂ := (quadraticSubfield_props Int.prime_two.squarefree (by decide)).2.2
  have hF2 : Module.finrank ℚ F₂ = 2 :=
    (quadraticSubfield_finrank_and_discr Int.prime_two.squarefree (by decide)).1
  have hF_real : IsTotallyReal F₂ := NumberField.IsTotallyReal.of_zero_lt_discr
    (by rw [(quadraticSubfield_finrank_and_discr Int.prime_two.squarefree (by decide)).2,
      TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one (by omega)]; norm_num)
    (by rw [hF2]; norm_num)
  have hKF2 : Module.finrank F₂ K' = 2 := by
    have hm := Module.finrank_mul_finrank ℚ F₂ K'; rw [hF2, hK4] at hm; omega
  have _ : Algebra.IsQuadraticExtension F₂ K' := ⟨hKF2⟩
  let eF : F₂ ≃+* NumberField.maximalRealSubfield K' :=
    NumberField.CMExtension.equivMaximalRealSubfield F₂ K'
  let vF : (𝓞 F₂)ˣ := Units.map (NumberField.RingOfIntegers.mapRingEquiv eF.symm).toMonoidHom v₀
  have hvF_eq : algebraMap F₂ K' (vF : F₂) = (v : K') := by
    have h1 : (vF : F₂) = eF.symm (v₀ : NumberField.maximalRealSubfield K') := rfl
    rw [h1, NumberField.CMExtension.algebraMap_equivMaximalRealSubfield_symm_apply]
    exact congrArg (fun x : 𝓞 K' ↦ (x : K')) hv₀
  have hpos_emb : ∀ ψ : K' →+* ℂ, 0 < (ψ (v : K')).re := fun ψ ↦ by
    have hv_prod : (v : K') = (u : K') * IsCMField.complexConj K' (u : K') := by
      change ((u * IsCMField.unitsComplexConj K' u : (𝓞 K')ˣ) : K') = _
      rw [NumberField.Units.coe_mul]; rfl
    rw [hv_prod, map_mul, IsCMField.complexEmbedding_complexConj, Complex.mul_conj]
    have hu0 : ψ (u : K') ≠ 0 := (map_ne_zero_iff ψ ψ.injective).mpr
      (Units.ne_zero (Units.map (algebraMap (𝓞 K') K').toMonoidHom u))
    simp [Complex.normSq_pos.mpr hu0]
  have hpos1 : 0 < ((vF : F₂) : ℂ).re := by
    have hψ := hpos_emb K'.val.toRingHom
    have hcoe : K'.val.toRingHom (v : K') = ((vF : F₂) : ℂ) := by
      rw [← hvF_eq]; rfl
    rwa [hcoe] at hψ
  have _ : Algebra.IsQuadraticExtension ℚ F₂ := ⟨hF2⟩
  obtain ⟨σ, hσ⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one ℚ F₂
  have hpos2 : 0 < (σ (vF : F₂) : ℂ).re := by
    let ψ : K' →+* ℂ := K'.val.toRingHom.comp (σ.liftNormal K').toRingHom
    have hψ := hpos_emb ψ
    have hcoe : ψ (v : K') = (σ (vF : F₂) : ℂ) := by
      rw [← hvF_eq]
      change K'.val ((σ.liftNormal K') (algebraMap F₂ K' (vF : F₂))) = _
      rw [AlgEquiv.liftNormal_commutes]; rfl
    rwa [hcoe] at hψ
  obtain ⟨s₀, hs₀⟩ := sqrt2_unit_isSquare_of_pos_embeddings vF hσ hpos1 hpos2
  let s : (𝓞 K')ˣ :=
    Units.map (RingOfIntegers.mapRingHom (algebraMap F₂ K')).toMonoidHom s₀
  have hs_sq : (s : K') ^ 2 = -((u : K') ^ 2) := by
    have hs₀_sq : algebraMap F₂ K' ((s₀ : F₂) ^ 2) = algebraMap F₂ K' (vF : F₂) := by
      rw [← NumberField.Units.coe_pow, ← hs₀]
    have hs_coe : (s : K') = algebraMap F₂ K' (s₀ : F₂) := by
      rw [← NumberField.Units.coe_coe, Units.coe_map]
      change (RingOfIntegers.mapRingHom (algebraMap F₂ K') (s₀ : 𝓞 F₂) : K') = _
      rw [RingOfIntegers.mapRingHom_apply, NumberField.RingOfIntegers.coe_eq_algebraMap]
    have hs_lhs : (s : K') ^ 2 = algebraMap F₂ K' ((s₀ : F₂) ^ 2) := by
      rw [hs_coe, map_pow]
    have hv_rhs : (v : K') = -((u : K') ^ 2) := by
      rw [hv_sq, neg_eq_neg_one_mul, NumberField.Units.coe_mul,
        NumberField.Units.coe_neg_one, NumberField.Units.coe_pow, neg_one_mul]
    rw [hs_lhs, hs₀_sq, hvF_eq, hv_rhs]
  have hi_sq : ((u : K') / (s : K')) ^ 2 = -1 := by
    have hs0 : (s : K') ≠ 0 := NumberField.Units.coe_ne_zero s
    field_simp
    linear_combination hs_sq
  have hIC : (((u : K') / (s : K') : K') : ℂ) ^ 2 = Complex.I ^ 2 := by
    have h1 := congrArg K'.val hi_sq
    simpa [Complex.I_sq] using h1
  exact hInot <| by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hIC with h | h
    · exact h ▸ ((u : K') / (s : K')).2
    · exact neg_eq_iff_eq_neg.mp h.symm ▸ neg_mem ((u : K') / (s : K')).2

private lemma twoClassNumber_eq_of_ringEquiv {K₁ K₂ : Type*} [Field K₁] [NumberField K₁]
    [Field K₂] [NumberField K₂] (f : K₁ ≃+* K₂) :
    twoClassNumber K₁ = twoClassNumber K₂ := by
  rw [twoClassNumber_def, twoClassNumber_def, f.classNumber_eq]

private lemma isTotallyReal_biquadraticSqrtTwo_nonneg {d : ℤ} (hd : 0 ≤ d) :
    IsTotallyReal (biquadraticSqrtTwo d) := by
  set B := biquadraticSqrtTwo d
  have _ : IsGalois ℚ B :=
    (adjoin_pair_galois_exp (x := ((Real.sqrt 2 : ℝ) : ℂ)) (y := csqrtInt d)
      (a := 2) (b := d) (by simp [← Complex.ofReal_pow]) (by simp [csqrtInt_sq])).1
  let R : IntermediateField ℚ ℂ :=
    (RingHom.eqLocusField (starRingEnd ℂ) (RingHom.id ℂ)).toIntermediateField fun q ↦ by simp
  have hle : B ≤ R := IntermediateField.adjoin_le_iff.mpr fun z hz ↦ by
    rcases hz with rfl | rfl
    · exact Complex.conj_ofReal _
    · rw [csqrtInt_of_nonneg hd]; exact Complex.conj_ofReal _
  refine ⟨fun w ↦ ?_⟩
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff]
  obtain ⟨ν, hν⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ)
    B.val.toRingHom w.embedding (by ext; simp)
  rw [← hν]; ext x; exact hle (ν.symm x).2

/-- For every odd squarefree integer $d > 3$, the full subfield unit index
$q(\mathbb{Q}(\sqrt{2}, \sqrt{-d}))$ equals $1$. -/
theorem fullUnitIndex_biquadraticSqrtTwo_neg_eq_one {d : ℤ} (hd3 : 3 < d) (hodd : Odd d)
    (hsf : Squarefree d) :
    TauCeti.Multiquadratic.fullUnitIndex (biquadraticSqrtTwo (-d)) = 1 := by
  let K' := biquadraticSqrtTwo (-d)
  obtain ⟨_, hK4, _, hcompB, _, hwB⟩ := biquadraticSqrtTwo_neg_torsionOrder hd3 hodd hsf
  have _ : IsTotallyComplex K' := hcompB
  have _ : IsCMField K' := isCMField_biquadraticSqrtTwo_of_neg (by omega)
  have hidx1 := indexRealUnits_biquadraticSqrtTwo_neg_eq_one hd3 hodd hsf
  rw [IsCMField.indexRealUnits, Subgroup.index_eq_one] at hidx1
  let F₂ := quadraticSubfield 2
  have hc2 : csqrtInt 2 = ((Real.sqrt 2 : ℝ) : ℂ) := by
    rw [csqrtInt_of_nonneg (by decide)]; rfl
  have hFE : F₂ ≤ K' := adjoin_le_iff.mpr fun z hz ↦ by
    rw [Set.mem_singleton_iff] at hz; subst hz; rw [hc2]; exact subset_adjoin ℚ _ (by simp)
  let _ : Algebra F₂ K' := (IntermediateField.inclusion hFE).toAlgebra
  let _ : IsScalarTower ℚ F₂ K' := IsScalarTower.of_algHom (IntermediateField.inclusion hFE)
  have _ : IsGalois ℚ F₂ := (quadraticSubfield_props Int.prime_two.squarefree (by decide)).2.2
  have hF2 : Module.finrank ℚ F₂ = 2 :=
    (quadraticSubfield_finrank_and_discr Int.prime_two.squarefree (by decide)).1
  have hF_real : IsTotallyReal F₂ := NumberField.IsTotallyReal.of_zero_lt_discr
    (by rw [(quadraticSubfield_finrank_and_discr Int.prime_two.squarefree (by decide)).2,
      TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one (by omega)]; norm_num)
    (by rw [hF2]; norm_num)
  have hKF2 : Module.finrank F₂ K' = 2 := by
    have hm := Module.finrank_mul_finrank ℚ F₂ K'; rw [hF2, hK4] at hm; omega
  have _ : Algebra.IsQuadraticExtension F₂ K' := ⟨hKF2⟩
  let F_K' : IntermediateField ℚ K' := liftRatIF hFE
  have hFK'_mem : F_K' ∈ TauCeti.Multiquadratic.quadraticSubfields ℚ K' :=
    (TauCeti.Multiquadratic.mem_quadraticSubfields_iff _).mpr
      ((liftRatIFEquiv hFE).toLinearEquiv.finrank_eq.trans hF2)
  let eF : F₂ ≃+* NumberField.maximalRealSubfield K' :=
    NumberField.CMExtension.equivMaximalRealSubfield F₂ K'
  let eL : NumberField.maximalRealSubfield K' ≃+* F_K' :=
    eF.symm.trans (liftRatIFEquiv hFE).symm.toRingEquiv
  have hreal_le : IsCMField.realUnits K' ≤ TauCeti.Multiquadratic.subfieldUnitSubgroup K' := by
    intro u hu
    obtain ⟨v₀, hv₀⟩ := (IsCMField.mem_realUnits_iff K' u).mp hu
    let vL : (𝓞 F_K')ˣ := Units.map (RingOfIntegers.mapRingEquiv eL).toMonoidHom v₀
    have heq : TauCeti.Multiquadratic.subfieldUnitHom F_K' vL = u := by
      apply NumberField.Units.coe_injective K'
      change ((TauCeti.Multiquadratic.subfieldUnitHom F_K' vL : (𝓞 K')ˣ) : K') = (u : K')
      rw [TauCeti.Multiquadratic.coe_subfieldUnitHom]
      have hvL_coe : (F_K'.val (vL : F_K') : K') =
          algebraMap F₂ K' (eF.symm (v₀ : NumberField.maximalRealSubfield K')) := rfl
      rw [hvL_coe, NumberField.CMExtension.algebraMap_equivMaximalRealSubfield_symm_apply]
      exact congrArg (fun x : 𝓞 K' ↦ (x : K')) hv₀
    exact heq ▸ TauCeti.Multiquadratic.subfieldUnitHom_mem_subfieldUnitSubgroup hFK'_mem vL
  have htor_le : NumberField.Units.torsion K' ≤ TauCeti.Multiquadratic.subfieldUnitSubgroup K' := by
    intro ζ hζ
    have hζ_sq : ζ ^ 2 = 1 := hwB ▸ NumberField.Units.pow_torsionOrder_eq_one K' hζ
    have hO : (ζ : 𝓞 K') ^ 2 = 1 := by
      have h := congrArg (fun x : (𝓞 K')ˣ ↦ (x : 𝓞 K')) hζ_sq; simpa [pow_two] using h
    rcases sq_eq_one_iff.mp hO with h1 | hm1
    · have hζ1 : ζ = 1 := Units.ext h1; rw [hζ1]; exact one_mem _
    · have hm1_eq : (-1 : (𝓞 K')ˣ) = TauCeti.Multiquadratic.subfieldUnitHom F_K' (-1) := by
        apply NumberField.Units.coe_injective K'
        change ((-1 : (𝓞 K')ˣ) : K') =
          ((TauCeti.Multiquadratic.subfieldUnitHom F_K' (-1) : (𝓞 K')ˣ) : K')
        rw [TauCeti.Multiquadratic.coe_subfieldUnitHom, NumberField.Units.coe_neg_one]
        have hF_coe : ((-1 : (𝓞 F_K')ˣ) : F_K') = -1 := NumberField.Units.coe_neg_one
        rw [hF_coe, map_neg, map_one]
      have hζm1 : ζ = -1 := Units.ext hm1; rw [hζm1, hm1_eq]
      exact TauCeti.Multiquadratic.subfieldUnitHom_mem_subfieldUnitSubgroup hFK'_mem (-1)
  rw [TauCeti.Multiquadratic.fullUnitIndex_def, Subgroup.index_eq_one, eq_top_iff, ← hidx1]
  exact sup_le hreal_le htor_le

private lemma not_unit_neg_two_mul_sq_of_notMem_ramifiedPrimes {F : Type*} [Field F] [NumberField F]
    (h2_unram : 2 ∉ NumberField.ramifiedPrimes F) (cN : F) (uF : (𝓞 F)ˣ)
    (huF_eq : (uF : F) = -2 * cN ^ 2) : False := by
  obtain ⟨P, hP_prime, hP_ne, hP_over⟩ :=
    NumberField.exists_prime_ne_zero_liesOver (K := F) 2 Nat.prime_two
  let v : HeightOneSpectrum (𝓞 F) := ⟨P, hP_prime, hP_ne⟩
  have hunr : Algebra.IsUnramifiedIn (𝓞 F) (Ideal.span {(2 : ℤ)}) := by
    rw [NumberField.mem_ramifiedPrimes_iff] at h2_unram; tauto
  have he1 : v.asIdeal.ramificationIdx ℤ = 1 :=
    Algebra.IsUnramifiedIn.ramificationIdx_eq_one hunr hP_over
  have hmult : multiplicity v.asIdeal (Ideal.span {(2 : 𝓞 F)}) = 1 := by
    have hmap : (Ideal.span {(2 : ℤ)}).map (algebraMap ℤ (𝓞 F)) = Ideal.span {(2 : 𝓞 F)} := by
      rw [Ideal.map_span]; simp
    have hne : (Ideal.span {(2 : ℤ)}).map (algebraMap ℤ (𝓞 F)) ≠ ⊥ := by
      rw [hmap, ne_eq, Ideal.span_singleton_eq_bot]; norm_num
    have hrm := Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity
      (q := v.asIdeal) (p := Ideal.span {(2 : ℤ)}) hne
    rw [he1, hmap] at hrm
    exact hrm.symm
  have hval2 : v.valuation F 2 = WithZero.exp (-1 : ℤ) := by
    rw [← map_ofNat (algebraMap (𝓞 F) F) 2, v.valuation_of_algebraMap,
      v.intValuation_eq_exp_neg_multiplicity (by norm_num), hmult]; rfl
  have hval_uF : v.valuation F (uF : F) = 1 := by
    have hu_notMem : (uF : 𝓞 F) ∉ v.asIdeal := fun hmem ↦
      v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem v.asIdeal hmem uF.isUnit)
    simpa [← NumberField.RingOfIntegers.coe_eq_algebraMap] using
      (v.valuation_eq_one_iff_notMem (K := F)).mpr hu_notMem
  have hnc_ne : cN ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero, mul_zero] at huF_eq
    exact NumberField.Units.coe_ne_zero uF huF_eq
  obtain ⟨m, hm⟩ : ∃ m : ℤ, v.valuation F cN = WithZero.exp m :=
    ⟨WithZero.log (v.valuation F cN),
      (WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hnc_ne)).symm⟩
  have hval_lhs := congrArg (v.valuation F) huF_eq
  rw [hval_uF, show (-2 : F) * cN ^ 2 = -(2 * cN ^ 2) by ring, Valuation.map_neg, map_mul,
    map_pow, hval2, hm, ← WithZero.exp_zero, sq, ← WithZero.exp_add, ← WithZero.exp_add]
    at hval_lhs
  have h0_eq := WithZero.exp_injective hval_lhs
  omega

private lemma norm_sqrt2_biquadraticSqrtTwo_of_mod_four_eq_one {d : ℤ} (hd3 : 3 < d)
    (hodd : Odd d) (hsf : Squarefree d) (hd4 : d % 4 = 1)
    [Algebra (quadraticSubfield d) (biquadraticSqrtTwo d)]
    [IsScalarTower ℚ (quadraticSubfield d) (biquadraticSqrtTwo d)]
    (ha : ∀ y : quadraticSubfield d,
      ((algebraMap (quadraticSubfield d) (biquadraticSqrtTwo d) y :
        biquadraticSqrtTwo d) : ℂ) = (y : ℂ)) :
    let r2B : biquadraticSqrtTwo d := ⟨((Real.sqrt 2 : ℝ) : ℂ), subset_adjoin ℚ _ (by simp)⟩
    Algebra.norm (quadraticSubfield d) r2B = -2 := by
  intro r2B
  let F := quadraticSubfield d
  let B := biquadraticSqrtTwo d
  have hcop : IsCoprime (2 : ℤ) d := by obtain ⟨k, rfl⟩ := hodd; exact ⟨-k, 1, by ring⟩
  have hsf_2d := squarefree_mul_iff.mpr ⟨hcop.isRelPrime, Int.prime_two.squarefree, hsf⟩
  have hfinB : Module.finrank ℚ B = 4 :=
    finrank_adjoin_pair_eq_four (by rw [← Complex.ofReal_pow]; norm_num) (csqrtInt_sq d)
      Int.prime_two.squarefree (by decide) hsf (by omega) hsf_2d (by omega)
  obtain ⟨hfinF, hdiscrF⟩ := quadraticSubfield_finrank_and_discr hsf (by omega)
  have hFB_fin : Module.finrank F B = 2 := by
    have hm := Module.finrank_mul_finrank ℚ F B; rw [hfinF, hfinB] at hm; omega
  have _ : Algebra.IsQuadraticExtension F B := ⟨hFB_fin⟩
  obtain ⟨τ, hτ⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one F B
  have hr2B_sq : r2B ^ 2 = algebraMap F B 2 := by
    rw [map_ofNat]
    exact Subtype.ext (by
      change (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num)
  have hτ_sq : (τ r2B) ^ 2 = r2B ^ 2 := by rw [← map_pow, hr2B_sq, τ.commutes]
  have hτ_r2 : τ r2B = -r2B := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hτ_sq with heq | hneg
    · exfalso
      obtain ⟨y, hy⟩ :=
        (Algebra.IsQuadraticExtension.mem_range_algebraMap_iff_apply_eq_self F B hτ).mpr heq
      have hyC : (y : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) :=
        (ha y).symm.trans (congrArg (fun x : B ↦ (x : ℂ)) hy)
      have hF2_le : quadraticSubfield 2 ≤ F := adjoin_le_iff.mpr fun t ht ↦ by
        rw [Set.mem_singleton_iff] at ht; subst ht
        rw [csqrtInt_of_nonneg (by decide)]; exact hyC ▸ y.2
      have hF2_eq := IntermediateField.eq_of_le_of_finrank_eq hF2_le
        ((quadraticSubfield_finrank_and_discr Int.prime_two.squarefree (by decide)).1.trans
          hfinF.symm)
      have hd_eq := NumberField.discr_eq_discr_of_algEquiv (quadraticSubfield 2)
        (IntermediateField.equivOfEq hF2_eq)
      rw [(quadraticSubfield_finrank_and_discr Int.prime_two.squarefree (by decide)).2,
        TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one (by omega), hdiscrF,
        TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_eq_one hd4] at hd_eq
      obtain ⟨m, rfl⟩ := hodd; omega
    · exact hneg
  apply (algebraMap F B).injective
  rw [Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul F B hτ r2B, hτ_r2, mul_neg, ← sq,
    hr2B_sq, map_neg, map_ofNat]

private lemma absurd_unit_biquadraticSqrtTwo_of_mod_four_eq_one {d : ℤ} (hd3 : 3 < d)
    (hodd : Odd d) (hsf : Squarefree d) (hd4 : d % 4 = 1) (c₀ : biquadraticSqrtTwo d)
    (hx0_int : IsIntegral ℤ
      (c₀ ^ 2 * (⟨((Real.sqrt 2 : ℝ) : ℂ), subset_adjoin ℚ _ (by simp)⟩ : biquadraticSqrtTwo d)))
    (hx0_inv_int : IsIntegral ℤ
      ((c₀ ^ 2 * (⟨((Real.sqrt 2 : ℝ) : ℂ), subset_adjoin ℚ _ (by simp)⟩ :
        biquadraticSqrtTwo d))⁻¹))
    (hx0_ne :
      c₀ ^ 2 * (⟨((Real.sqrt 2 : ℝ) : ℂ), subset_adjoin ℚ _ (by simp)⟩ :
        biquadraticSqrtTwo d) ≠ 0) : False := by
  let B := biquadraticSqrtTwo d
  let F := quadraticSubfield d
  let r2B : B := ⟨((Real.sqrt 2 : ℝ) : ℂ), subset_adjoin ℚ _ (by simp)⟩
  have hFB : F ≤ B := adjoin_le_iff.mpr fun y hy ↦ by
    rw [Set.mem_singleton_iff] at hy; subst hy; exact subset_adjoin ℚ _ (by simp)
  let _ : Algebra F B := (IntermediateField.inclusion hFB).toAlgebra
  let _ : IsScalarTower ℚ F B := IsScalarTower.of_algHom (IntermediateField.inclusion hFB)
  let _ : IsScalarTower ℤ F B := IsScalarTower.of_algebraMap_eq fun n ↦ by
    rw [IsScalarTower.algebraMap_apply ℤ ℚ F, IsScalarTower.algebraMap_apply ℤ ℚ B,
      ← IsScalarTower.algebraMap_apply ℚ F B]
  obtain ⟨_, hdiscrF⟩ := quadraticSubfield_finrank_and_discr hsf (by omega)
  have hn_int : IsIntegral ℤ (Algebra.norm F (c₀ ^ 2 * r2B)) :=
    Algebra.isIntegral_norm F hx0_int
  have hn_inv_int : IsIntegral ℤ (Algebra.norm F ((c₀ ^ 2 * r2B)⁻¹)) :=
    Algebra.isIntegral_norm F hx0_inv_int
  have hn_mul_inv :
      Algebra.norm F (c₀ ^ 2 * r2B) * Algebra.norm F ((c₀ ^ 2 * r2B)⁻¹) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx0_ne, map_one]
  let uF : (𝓞 F)ˣ := Units.mkOfMulEqOne ⟨_, hn_int⟩ ⟨_, hn_inv_int⟩
    (NumberField.RingOfIntegers.ext hn_mul_inv)
  have hr2B_norm : Algebra.norm F r2B = -2 :=
    norm_sqrt2_biquadraticSqrtTwo_of_mod_four_eq_one hd3 hodd hsf hd4 fun _ ↦ rfl
  have huF_eq : (uF : F) = -2 * (Algebra.norm F c₀) ^ 2 := by
    have hu_coe : (uF : F) = Algebra.norm F (c₀ ^ 2 * r2B) := rfl
    rw [hu_coe, map_mul, map_pow, hr2B_norm]; ring
  have h2_unram : 2 ∉ NumberField.ramifiedPrimes F := by
    rw [NumberField.mem_ramifiedPrimes_iff_dvd_discr Nat.prime_two, hdiscrF,
      TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_eq_one hd4]
    obtain ⟨m, rfl⟩ := hodd; omega
  exact not_unit_neg_two_mul_sq_of_notMem_ramifiedPrimes h2_unram (Algebra.norm F c₀) uF huF_eq

/-- For an odd squarefree integer $d > 3$ with $d \equiv 1 \pmod 4$, the CM Hasse unit index
$Q_{L_d}$ equals $1$. -/
theorem indexRealUnits_triquadraticField_eq_one_of_mod_four_eq_one {d : ℤ} (hd3 : 3 < d)
    (hodd : Odd d) (hsf : Squarefree d) (hd4 : d % 4 = 1) :
    IsCMField.indexRealUnits (triquadraticField d) = 1 := by
  have hgt : 1 < d.natAbs := by omega
  let L := triquadraticField d
  let K := cyclotomicEightField
  have hKL : K ≤ L := cyclotomicEightField_le_triquadraticField d
  let ζL : (𝓞 L)ˣ := inclusionUnitHom hKL zeta8
  let eps2L : (𝓞 L)ˣ := inclusionUnitHom hKL eps2
  have hζ_prim : IsPrimitiveRoot ζL 8 := by
    rw [← IsPrimitiveRoot.coe_units_iff,
      ← IsPrimitiveRoot.map_iff_of_injective NumberField.RingOfIntegers.coe_injective,
      ← IsPrimitiveRoot.map_iff_of_injective L.val.injective]
    have hcoe : ((ζL : L) : ℂ) = ((zeta8 : K) : ℂ) := coe_inclusionUnitHom hKL zeta8
    change IsPrimitiveRoot ((ζL : L) : ℂ) 8
    rw [hcoe]
    have hzK := isPrimitiveRoot_zeta8
    rw [← IsPrimitiveRoot.coe_units_iff,
      ← IsPrimitiveRoot.map_iff_of_injective NumberField.RingOfIntegers.coe_injective,
      ← IsPrimitiveRoot.map_iff_of_injective K.val.injective] at hzK
    exact hzK
  have hζ_tor : ζL ∈ NumberField.Units.torsion L :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨8, by norm_num, hζ_prim.pow_eq_one⟩
  by_contra hne1
  have hidx2 : IsCMField.indexRealUnits L = 2 :=
    (IsCMField.indexRealUnits_eq_one_or_two L).resolve_left hne1
  obtain ⟨u₀, hu₀⟩ := (IsCMField.indexRealUnits_eq_two_iff L).mp hidx2
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
    (hu₀.symm ▸ Subgroup.mem_top (⟨ζL, hζ_tor⟩ : NumberField.Units.torsion L))
  let u : (𝓞 L)ˣ := u₀ ^ k
  have hmul_inv : IsCMField.unitsMulComplexConjInv L u = ⟨ζL, hζ_tor⟩ := by
    rw [map_zpow, hk]
  have hζ_eq : u * (IsCMField.unitsComplexConj L u)⁻¹ = ζL :=
    (IsCMField.unitsMulComplexConjInv_apply L u).symm.trans (congrArg Subtype.val hmul_inv)
  let z : L := (ζL : L)
  have hconj_z : IsCMField.complexConj L z = z⁻¹ :=
    IsCMField.complexConj_torsion L ⟨ζL, hζ_tor⟩
  have hconj_uL : IsCMField.complexConj L (u : L) = (u : L) * z⁻¹ := by
    have h1 : (u : L) = z * IsCMField.complexConj L (u : L) := by
      have h2 := congrArg (fun x : (𝓞 L)ˣ ↦ (x : L)) (eq_mul_of_mul_inv_eq hζ_eq)
      simpa [NumberField.Units.coe_mul, z] using h2
    have hz0 : z ≠ 0 := NumberField.Units.coe_ne_zero ζL
    calc IsCMField.complexConj L (u : L)
        = z⁻¹ * (z * IsCMField.complexConj L (u : L)) := by field_simp
      _ = z⁻¹ * (u : L) := by rw [← h1]
      _ = (u : L) * z⁻¹ := mul_comm _ _
  have hz4 : z ^ 4 = -1 := by
    have hζ4 : ζL ^ 4 = -1 := by
      dsimp only [ζL]; rw [← map_pow, zeta8_pow_four]
      exact Units.ext (by
        change RingOfIntegers.mapRingHom (IntermediateField.inclusion hKL).toRingHom (-1) = -1
        rw [map_neg, map_one])
    have h4 := congrArg (fun x : (𝓞 L)ˣ ↦ (x : L)) hζ4
    simpa [z] using h4
  have h1z_ne : 1 + z ≠ 0 := fun h0 ↦ by
    have hz_m1 : z = -1 := eq_neg_of_add_eq_zero_right h0
    rw [hz_m1] at hz4; norm_num at hz4
  have h1zi_ne : 1 + z⁻¹ ≠ 0 := fun h0 ↦ by
    have hzi_m1 : z⁻¹ = -1 := eq_neg_of_add_eq_zero_right h0
    have hz_m1 : z = -1 := by rw [← inv_inv z, hzi_m1]; norm_num
    rw [hz_m1] at hz4; norm_num at hz4
  let c : L := (u : L) / (1 + z)
  have hc_conj : IsCMField.complexConj L c = c := by
    dsimp only [c]
    rw [map_div₀, map_add, map_one, hconj_z, hconj_uL]
    have hz0 : z ≠ 0 := NumberField.Units.coe_ne_zero ζL
    have hz1_ne : z + 1 ≠ 0 := by rwa [add_comm]
    field_simp; ring
  have hc_max : c ∈ NumberField.maximalRealSubfield L :=
    (IsCMField.complexConj_eq_self_iff L c).mp hc_conj
  let B := biquadraticSqrtTwo d
  have hBL : B ≤ L := adjoin_le_iff.mpr
    (by rintro y (rfl | rfl) <;> exact subset_adjoin ℚ _ (by simp))
  let _ : Algebra B L := (IntermediateField.inclusion hBL).toAlgebra
  let _ : IsScalarTower ℚ B L := IsScalarTower.of_algHom (IntermediateField.inclusion hBL)
  have hcop : IsCoprime (2 : ℤ) d := by obtain ⟨k, rfl⟩ := hodd; exact ⟨-k, 1, by ring⟩
  have hsf_2d := squarefree_mul_iff.mpr ⟨hcop.isRelPrime, Int.prime_two.squarefree, hsf⟩
  have hfinB : Module.finrank ℚ B = 4 :=
    finrank_adjoin_pair_eq_four (by rw [← Complex.ofReal_pow]; norm_num) (csqrtInt_sq d)
      Int.prime_two.squarefree (by decide) hsf (by omega) hsf_2d (by omega)
  have hBL_fin : Module.finrank B L = 2 := by
    have hm := Module.finrank_mul_finrank ℚ B L
    rw [hfinB, finrank_triquadraticField hodd hsf hgt] at hm; omega
  have _ : Algebra.IsQuadraticExtension B L := ⟨hBL_fin⟩
  have _ : IsTotallyReal B := isTotallyReal_biquadraticSqrtTwo_nonneg (by omega)
  let c₀ : B := (NumberField.CMExtension.equivMaximalRealSubfield B L).symm ⟨c, hc_max⟩
  have hc₀_eq : algebraMap B L c₀ = c :=
    NumberField.CMExtension.algebraMap_equivMaximalRealSubfield_symm_apply B L ⟨c, hc_max⟩
  let r2L : L := ⟨((Real.sqrt 2 : ℝ) : ℂ), subset_adjoin ℚ _ (by simp)⟩
  let r2B : B := ⟨((Real.sqrt 2 : ℝ) : ℂ), subset_adjoin ℚ _ (by simp)⟩
  have hr2_map : algebraMap B L r2B = r2L := rfl
  have hz_add_sq : (1 + z) ^ 2 = z * r2L * (eps2L : L) := by
    apply L.val.injective
    have hzC : (z : ℂ) = ((zeta8 : K) : ℂ) := coe_inclusionUnitHom hKL zeta8
    have heC : ((eps2L : L) : ℂ) = ((eps2 : K) : ℂ) := coe_inclusionUnitHom hKL eps2
    have hrC : (r2L : ℂ) = ((sqrt2Int : K) : ℂ) := by simp [r2L]
    have hK_eq := congrArg (fun x : 𝓞 K ↦ ((x : K) : ℂ)) zeta8_add_one_sq
    simp only [map_pow, map_add, map_one, map_mul, IntermediateField.coe_pow,
      IntermediateField.coe_add, IntermediateField.coe_one, IntermediateField.coe_mul] at hK_eq
    change (1 + (z : ℂ)) ^ 2 = (z : ℂ) * (r2L : ℂ) * ((eps2L : L) : ℂ)
    rw [hzC, heC, hrC]
    simpa only [add_comm] using hK_eq
  let w : (𝓞 L)ˣ := u * IsCMField.unitsComplexConj L u * eps2L⁻¹
  have hw_eq : (w : L) = c ^ 2 * r2L := by
    have h1 : (w : L) = ((u : L) * ((u : L) * z⁻¹)) * (eps2L : L)⁻¹ := by
      have hmul : (w : L) = (u : L) * (IsCMField.unitsComplexConj L u : L) *
          ((eps2L⁻¹ : (𝓞 L)ˣ) : L) := by
        simp [w]
      have hconj_coe : (IsCMField.unitsComplexConj L u : L) = (u : L) * z⁻¹ := by
        rw [← hconj_uL]; rfl
      have heps_inv : ((eps2L⁻¹ : (𝓞 L)ˣ) : L) = (eps2L : L)⁻¹ := by
        apply eq_inv_of_mul_eq_one_right
        rw [← NumberField.Units.coe_mul, mul_inv_cancel, NumberField.Units.coe_one]
      rw [hmul, hconj_coe, heps_inv]
    have hc_u : (u : L) = c * (1 + z) := (div_mul_cancel₀ _ h1z_ne).symm
    have heps0 : (eps2L : L) ≠ 0 := NumberField.Units.coe_ne_zero eps2L
    rw [h1, hc_u]
    calc (c * (1 + z) * (c * (1 + z) * z⁻¹)) * (eps2L : L)⁻¹
        = c ^ 2 * ((1 + z) ^ 2) * z⁻¹ * (eps2L : L)⁻¹ := by ring
      _ = c ^ 2 * (z * r2L * (eps2L : L)) * z⁻¹ * (eps2L : L)⁻¹ := by rw [hz_add_sq]
      _ = c ^ 2 * r2L := by
          have hz0 : z ≠ 0 := NumberField.Units.coe_ne_zero ζL
          field_simp
  have hw_map : algebraMap B L (c₀ ^ 2 * r2B) = (w : L) := by
    rw [map_mul, map_pow, hc₀_eq, hr2_map, hw_eq]
  have hx0_C : algebraMap B ℂ (c₀ ^ 2 * r2B) = algebraMap L ℂ (w : L) :=
    congrArg L.val hw_map
  have hx0_int : IsIntegral ℤ (c₀ ^ 2 * r2B) :=
    (isIntegral_algebraMap_iff (R := ℤ) (A := B) (B := ℂ)).mp
      (hx0_C ▸ (isIntegral_algebraMap_iff (R := ℤ) (A := L) (B := ℂ)).mpr (w : 𝓞 L).2)
  have hx0_inv_int : IsIntegral ℤ ((c₀ ^ 2 * r2B)⁻¹) :=
    (isIntegral_algebraMap_iff (R := ℤ) (A := B) (B := ℂ)).mp (by
      have hinvC : algebraMap B ℂ ((c₀ ^ 2 * r2B)⁻¹) =
          algebraMap L ℂ ((w⁻¹ : (𝓞 L)ˣ) : L) := by
        change (((c₀ ^ 2 * r2B)⁻¹ : B) : ℂ) = (((w⁻¹ : (𝓞 L)ˣ) : L) : ℂ)
        rw [IntermediateField.coe_inv]
        have hx0_C' : ((c₀ ^ 2 * r2B : B) : ℂ) = ((w : L) : ℂ) := hx0_C
        rw [hx0_C']
        have hw_inv : (w : L)⁻¹ = ((w⁻¹ : (𝓞 L)ˣ) : L) := by
          symm; apply eq_inv_of_mul_eq_one_right
          rw [← NumberField.Units.coe_mul, mul_inv_cancel, NumberField.Units.coe_one]
        rw [← IntermediateField.coe_inv, hw_inv]
      rw [hinvC]
      exact (isIntegral_algebraMap_iff (R := ℤ) (A := L) (B := ℂ)).mpr (w⁻¹ : (𝓞 L)ˣ).1.2)
  have hx0_ne : c₀ ^ 2 * r2B ≠ 0 := fun h0 ↦ by
    have hL0 := congrArg (algebraMap B L) h0
    rw [hw_map, map_zero] at hL0
    exact NumberField.Units.coe_ne_zero w hL0
  exact absurd_unit_biquadraticSqrtTwo_of_mod_four_eq_one hd3 hodd hsf hd4 c₀
    hx0_int hx0_inv_int hx0_ne

/-- For an odd squarefree integer $d > 3$,
$2 h_2(L_d) = Q_{L_d} h_2(\mathbb{Q}(\sqrt{2}, \sqrt{d})) h_2(\mathbb{Q}(\sqrt{2}, \sqrt{-d}))$.
-/
theorem two_mul_twoClassNumber_triquadraticField_eq_mul_biquadratic {d : ℤ} (hd3 : 3 < d)
    (hodd : Odd d) (hsf : Squarefree d) :
    2 * twoClassNumber (triquadraticField d) =
      IsCMField.indexRealUnits (triquadraticField d) *
        twoClassNumber (biquadraticSqrtTwo d) *
        twoClassNumber (biquadraticSqrtTwo (-d)) := by
  have h := twoClassNumber_triquadraticField_via_cm_kuroda (by omega) hodd hsf
  rwa [indexRealUnits_biquadraticSqrtTwo_neg_eq_one hd3 hodd hsf, mul_one] at h

/-- Universal $2$-part class number formula for $L_d$: for every odd squarefree $d > 3$,
$4 h_2(L_d) = Q_{L_d} h_2(L_d^+) h_2(-d) h_2(-2d)$. -/
theorem four_mul_twoClassNumber_triquadraticField {d : ℤ} (hd3 : 3 < d) (hodd : Odd d)
    (hsf : Squarefree d) :
    4 * twoClassNumber (triquadraticField d) =
      IsCMField.indexRealUnits (triquadraticField d) *
        twoClassNumber (biquadraticSqrtTwo d) *
        twoClassNumber (quadraticSubfield (-d)) *
        twoClassNumber (quadraticSubfield (-(2 * d))) := by
  classical
  let K' := biquadraticSqrtTwo (-d)
  obtain ⟨_, hK4, hgB, hcompB, _, _⟩ := biquadraticSqrtTwo_neg_torsionOrder hd3 hodd hsf
  have _ : IsGalois ℚ K' := hgB
  have _ : IsTotallyComplex K' := hcompB
  have hexp : Monoid.exponent (K' ≃ₐ[ℚ] K') ∣ 2 :=
    (adjoin_pair_galois_exp (x := ((Real.sqrt 2 : ℝ) : ℂ)) (y := csqrtInt (-d))
      (a := 2) (b := (-d : ℚ)) (by simp [← Complex.ofReal_pow]) (by simp [csqrtInt_sq])).2
  have hw := wada_twoClassNumber_of_isTotallyComplex hexp (n := 2) (by omega) hK4
  rw [show 2 ^ ((2 - 1) * (2 ^ (2 - 2) - 1) + 2 ^ (2 - 1) - 1) = 2 by norm_num,
    fullUnitIndex_biquadraticSqrtTwo_neg_eq_one hd3 hodd hsf, one_mul] at hw
  have hcop : IsCoprime (2 : ℤ) d := by obtain ⟨k, rfl⟩ := hodd; exact ⟨-k, 1, by ring⟩
  have hsf_2d := squarefree_mul_iff.mpr ⟨hcop.isRelPrime, Int.prime_two.squarefree, hsf⟩
  have h2_le : quadraticSubfield 2 ≤ K' := adjoin_le_iff.mpr fun z hz ↦ by
    rw [Set.mem_singleton_iff] at hz; subst hz
    rw [csqrtInt_of_nonneg (by decide)]; exact subset_adjoin ℚ _ (by simp)
  have hnd_le : quadraticSubfield (-d) ≤ K' := adjoin_le_iff.mpr fun z hz ↦ by
    rw [Set.mem_singleton_iff] at hz; subst hz; exact subset_adjoin ℚ _ (by simp)
  have hn2d_le : quadraticSubfield (-(2 * d)) ≤ K' := adjoin_le_iff.mpr fun z hz ↦ by
    rw [Set.mem_singleton_iff] at hz; subst hz
    have hc2d : csqrtInt (-(2 * d)) =
        Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt d.natAbs : ℝ) : ℂ) := by
      rw [csqrtInt_of_neg (d := -(2 * d)) (by omega), Int.natAbs_neg, Int.natAbs_mul,
        show (2 : ℤ).natAbs = 2 by decide]
      push_cast; rw [Real.sqrt_mul (by norm_num)]; push_cast; ring
    have hcnd : csqrtInt (-d) = Complex.I * ((Real.sqrt d.natAbs : ℝ) : ℂ) := by
      rw [csqrtInt_of_neg (d := -d) (by omega), Int.natAbs_neg]
    rw [hc2d, show Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt d.natAbs : ℝ) : ℂ) =
      ((Real.sqrt 2 : ℝ) : ℂ) * csqrtInt (-d) by rw [hcnd]; ring]
    exact mul_mem (subset_adjoin ℚ _ (by simp)) (subset_adjoin ℚ _ (by simp))
  let F0 := liftRatIF h2_le
  let F1 := liftRatIF hnd_le
  let F2 := liftRatIF hn2d_le
  obtain ⟨h0_fin, h0_discr⟩ := quadraticSubfield_finrank_and_discr Int.prime_two.squarefree
    (by decide)
  obtain ⟨h1_fin, h1_discr⟩ := quadraticSubfield_finrank_and_discr hsf.neg (by omega)
  obtain ⟨h2_fin, h2_discr⟩ := quadraticSubfield_finrank_and_discr
    (by simpa [mul_neg] using hsf_2d.neg) (by omega)
  have hF0_fin : Module.finrank ℚ F0 = 2 :=
    (liftRatIFEquiv h2_le).toLinearEquiv.finrank_eq.trans h0_fin
  have hF1_fin : Module.finrank ℚ F1 = 2 :=
    (liftRatIFEquiv hnd_le).toLinearEquiv.finrank_eq.trans h1_fin
  have hF2_fin : Module.finrank ℚ F2 = 2 :=
    (liftRatIFEquiv hn2d_le).toLinearEquiv.finrank_eq.trans h2_fin
  have hF0_d : NumberField.discr F0 = TauCeti.Multiquadratic.fundamentalDiscriminant 2 :=
    (NumberField.discr_eq_discr_of_algEquiv F0 (liftRatIFEquiv h2_le)).trans h0_discr
  have hF1_d : NumberField.discr F1 = TauCeti.Multiquadratic.fundamentalDiscriminant (-d) :=
    (NumberField.discr_eq_discr_of_algEquiv F1 (liftRatIFEquiv hnd_le)).trans h1_discr
  have hF2_d : NumberField.discr F2 = TauCeti.Multiquadratic.fundamentalDiscriminant (-(2 * d)) :=
    (NumberField.discr_eq_discr_of_algEquiv F2 (liftRatIFEquiv hn2d_le)).trans h2_discr
  have h01 : F0 ≠ F1 := fun h ↦ by
    have hd := NumberField.discr_eq_discr_of_algEquiv F0 (IntermediateField.equivOfEq h)
    rw [hF0_d, hF1_d] at hd; have := fundamentalDiscriminant_injective hd; omega
  have h02 : F0 ≠ F2 := fun h ↦ by
    have hd := NumberField.discr_eq_discr_of_algEquiv F0 (IntermediateField.equivOfEq h)
    rw [hF0_d, hF2_d] at hd; have := fundamentalDiscriminant_injective hd; omega
  have h12 : F1 ≠ F2 := fun h ↦ by
    have hd := NumberField.discr_eq_discr_of_algEquiv F1 (IntermediateField.equivOfEq h)
    rw [hF1_d, hF2_d] at hd; have := fundamentalDiscriminant_injective hd; omega
  have himg : ({F0, F1, F2} : Finset (IntermediateField ℚ K')) =
      TauCeti.Multiquadratic.quadraticSubfields ℚ K' := by
    refine Finset.eq_of_subset_of_card_le (fun F hF ↦ ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hF
      rcases hF with rfl | rfl | rfl
      · exact (TauCeti.Multiquadratic.mem_quadraticSubfields_iff _).mpr hF0_fin
      · exact (TauCeti.Multiquadratic.mem_quadraticSubfields_iff _).mpr hF1_fin
      · exact (TauCeti.Multiquadratic.mem_quadraticSubfields_iff _).mpr hF2_fin
    · rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton,
        TauCeti.Multiquadratic.card_quadraticSubfields hexp, hK4]
  rw [← himg, Finset.prod_insert (by simp [h01, h02]), Finset.prod_insert (by simp [h12]),
    Finset.prod_singleton,
    twoClassNumber_eq_of_ringEquiv (liftRatIFEquiv h2_le).toRingEquiv,
    twoClassNumber_eq_of_ringEquiv (liftRatIFEquiv hnd_le).toRingEquiv,
    twoClassNumber_eq_of_ringEquiv (liftRatIFEquiv hn2d_le).toRingEquiv,
    show twoClassNumber (quadraticSubfield 2) = 1 by
      rw [twoClassNumber_def, (classNumber_quadraticSubfield_small (m := 2) (by simp)).2,
        ← pow_zero 2, two_pow_padicValNat_two_pow 0, pow_zero],
    one_mul] at hw
  have h2L := two_mul_twoClassNumber_triquadraticField_eq_mul_biquadratic hd3 hodd hsf
  calc 4 * twoClassNumber (triquadraticField d)
      = 2 * (2 * twoClassNumber (triquadraticField d)) := by ring
    _ = IsCMField.indexRealUnits (triquadraticField d) * twoClassNumber (biquadraticSqrtTwo d) *
          (2 * twoClassNumber K') := by rw [h2L]; ring
    _ = IsCMField.indexRealUnits (triquadraticField d) * twoClassNumber (biquadraticSqrtTwo d) *
          twoClassNumber (quadraticSubfield (-d)) *
          twoClassNumber (quadraticSubfield (-(2 * d))) := by rw [hw]; ring

end Papers.arxiv_1905_01225
