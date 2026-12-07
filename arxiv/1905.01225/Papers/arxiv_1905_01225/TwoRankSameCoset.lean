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

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Papers.arxiv_1905_01225.Defs

import Mathlib.RingTheory.Ideal.Int
import Papers.arxiv_1905_01225.Ambiguous
import Papers.arxiv_1905_01225.Discriminant
import Papers.arxiv_1905_01225.NormResidue
import Papers.arxiv_1905_01225.UnitGroup
import TauCeti.NumberTheory.NumberField.PrimeIdeal

/-!
# $2$-Rank of $\mathrm{Cl}(L_d)$ When All Prime Divisors Lie in One Coset Modulo $8$

Formalizes Section 4.1 (`Case 1: The prime divisors of d are in the same coset of Z/8Z`) of
Azizi–Chems-Eddin–Zekhnini (`arXiv:1905.01225v4`), computing the unit-norm index $e_d$ and the
$2$-rank $r_2(d)$ of the ideal class group of $L_d = \mathbb{Q}(\zeta_8, \sqrt{d})$ whenever all
prime factors of $d$ lie in the same congruence class modulo $8$, together with the concrete
numerical evaluations closing Section 4.1 under standard Lean axioms.

## Main declarations

- Theorem 4.4 ($p \not\equiv 1 \pmod 8$):
  `Papers.arxiv_1905_01225.unitNormIndex_prime_of_mod_eight_eq_three_or_five`,
  `Papers.arxiv_1905_01225.twoRankTriquadratic_prime_of_mod_eight_eq_three_or_five`,
  `Papers.arxiv_1905_01225.subsingleton_twoClassGroup_prime_of_mod_eight_eq_three_or_five`,
  `Papers.arxiv_1905_01225.twoClassGroup_and_twoRank_prime_of_mod_eight_eq_three_or_five`,
  `Papers.arxiv_1905_01225.unitNormIndex_prime_of_mod_eight_eq_seven`,
  `Papers.arxiv_1905_01225.twoRankTriquadratic_prime_of_mod_eight_eq_seven`,
  `Papers.arxiv_1905_01225.isCyclic_and_nontrivial_twoClassGroup_prime_of_mod_eight_eq_seven`,
  `Papers.arxiv_1905_01225.twoClassGroup_and_twoRank_prime_of_mod_eight_eq_seven`,
  `Papers.arxiv_1905_01225.twoClassGroup_and_twoRank_prime_of_mod_eight_ne_one`.
- Theorem 4.5 ($p \mid d$ in one class $3, 5, 7 \pmod 8$):
  `Papers.arxiv_1905_01225.mem_unitNormSubgroup_iff_forall_primeFactors`,
  `Papers.arxiv_1905_01225.unitNormIndex_of_forall_primeFactors_mod_eight_eq_three`,
  `Papers.arxiv_1905_01225.twoRankTriquadratic_of_forall_primeFactors_mod_eight_eq_three`,
  `Papers.arxiv_1905_01225.unitNormIndex_of_forall_primeFactors_mod_eight_eq_five`,
  `Papers.arxiv_1905_01225.twoRankTriquadratic_of_forall_primeFactors_mod_eight_eq_five`,
  `Papers.arxiv_1905_01225.unitNormIndex_of_forall_primeFactors_mod_eight_eq_seven`,
  `Papers.arxiv_1905_01225.twoRankTriquadratic_of_forall_primeFactors_mod_eight_eq_seven`.
- Lemma 4.6 ($p \equiv 1 \pmod 8$):
  `Papers.arxiv_1905_01225.zeta8_mem_unitNormSubgroup_prime_iff`,
  `Papers.arxiv_1905_01225.eps2_mem_unitNormSubgroup_prime_iff`,
  `Papers.arxiv_1905_01225.unitNormIndex_prime_mod_eight_eq_one_eq_zero_or_one`,
  `Papers.arxiv_1905_01225.unitNormIndex_prime_mod_eight_eq_one_eq_zero_iff`,
  `Papers.arxiv_1905_01225.unitNormIndex_prime_mod_eight_eq_one_eq_one_iff`.
- Lemma 4.8 (coset equality $\overline{\zeta_8} \ne \overline{\varepsilon_2}$):
  `Papers.arxiv_1905_01225.quotient_zeta8_eq_eps2_iff`,
  `Papers.arxiv_1905_01225.quotient_zeta8_ne_eps2_iff`,
  `Papers.arxiv_1905_01225.exists_primeFactors_notMem_unitNormSubgroup_iff`,
  `Papers.arxiv_1905_01225.exists_primeFactors_notMem_unitNormSubgroup_iff_quotient_ne`.
- Lemma 4.9 and Theorem 4.10 ($p \mid d \implies p \equiv 1 \pmod 8$):
  `Papers.arxiv_1905_01225.unitNormIndex_composite_mod_eight_eq_one_eq_zero_iff`,
  `Papers.arxiv_1905_01225.unitNormIndex_composite_mod_eight_eq_one_eq_one_iff`,
  `Papers.arxiv_1905_01225.unitNormIndex_composite_mod_eight_eq_one_eq_two_iff`,
  `Papers.arxiv_1905_01225.twoRankTriquadratic_of_forall_primeFactors_mod_eight_eq_one`,
  `Papers.arxiv_1905_01225.twoRankTriquadratic_prime_of_mod_eight_eq_one`,
  `Papers.arxiv_1905_01225.twoRankTriquadratic_prime_mod_eight_eq_one_eq_two_iff`,
  `Papers.arxiv_1905_01225.twoRankTriquadratic_prime_mod_eight_eq_one_eq_three_iff`.
- Examples 4.11:
  `Papers.arxiv_1905_01225.twoRankTriquadratic_73_mul_89_mul_97`,
  `Papers.arxiv_1905_01225.twoRankTriquadratic_73_mul_89_mul_113`,
  `Papers.arxiv_1905_01225.twoRankTriquadratic_73_mul_113`,
  `Papers.arxiv_1905_01225.twoRankTriquadratic_353_mul_257_mul_113`,
  `Papers.arxiv_1905_01225.twoRankTriquadratic_257_mul_113`.

## Source correspondence

- `main.tex` (Section 4.1, lines 328–488, `arXiv:1905.01225v4`):
  - Theorem 4.4 (, lines 328–340), Theorem 4.5 (,
    lines 344–359, generalized beyond composite $d$), Lemma 4.6 (,
    lines 363–391), Lemma 4.8 (, lines 408–438),
    Lemma 4.9 (, lines 441–463), Theorem 4.10
    (, lines 466–470), and Examples 4.11 (lines 480–487).
-/

public section

namespace Papers.arxiv_1905_01225

open IsDedekindDomain Module NumberField
open scoped NumberField

/-! ### 1. Prime-factor decomposition of `unitNormSubgroup` and prime ideals over odd primes -/

private lemma exists_heightOneSpectrum_prime_mem {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ v : HeightOneSpectrum (𝓞 cyclotomicEightField),
      (p : 𝓞 cyclotomicEightField) ∈ v.asIdeal := by
  have hcard := ncard_primesOver_cyclotomicEightField hp hp2
  obtain ⟨P, hP_prime, hP_over⟩ :=
    Set.nonempty_of_ncard_ne_zero (by rw [hcard]; split_ifs <;> omega)
  have hP_ne_bot : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot
    (p := Ideal.span {(p : ℤ)}) (by simpa [Ideal.span_singleton_eq_bot] using hp.ne_zero) P
  refine ⟨⟨P, hP_prime, hP_ne_bot⟩, ?_⟩
  have hmem_span : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.mem_span_singleton_self _
  rw [hP_over.over] at hmem_span
  simpa using hmem_span

private lemma odd_squarefree_int_of_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Odd (p : ℤ) ∧ Squarefree (p : ℤ) ∧ 1 < (p : ℤ).natAbs := by
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
  exact ⟨⟨k, by omega⟩, (Nat.prime_iff_prime_int.mp hp).squarefree, by simpa using hp.one_lt⟩

/-- For an odd integer $d > 1$ that is squarefree, a unit $u \in \mathcal{O}_K^\times$ lies in
$E_K \cap N_{L_d/K}(L_d^\times)$ if and only if $u \in E_K \cap N_{L_p/K}(L_p^\times)$ for every
prime factor $p$ of $\lvert d \rvert$. -/
theorem mem_unitNormSubgroup_iff_forall_primeFactors {d : ℤ} (hd : 1 < d) (hodd : Odd d)
    (hsf : Squarefree d) (u : (𝓞 cyclotomicEightField)ˣ) :
    u ∈ unitNormSubgroup d ↔
      ∀ p ∈ d.natAbs.primeFactors, u ∈ unitNormSubgroup p := by
  have hd_pos : 0 < d := by omega
  have hgt : 1 < d.natAbs := by omega
  rw [mem_unitNormSubgroup_iff_forall_ramifiedSupport hd_pos hsf]
  constructor
  · intro hram p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : (p : ℤ) ∣ d := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp_mem)
    have hp2 : p ≠ 2 := fun h2 ↦ by
      subst h2
      have := Int.odd_iff.mp hodd
      omega
    rw [mem_unitNormSubgroup_prime_iff hp hp2]
    intro v hpv
    obtain ⟨k, hk⟩ := hp_dvd
    have hdv : (d : 𝓞 cyclotomicEightField) ∈ v.asIdeal := by
      rw [hk, Int.cast_mul, Int.cast_natCast]
      exact v.asIdeal.mul_mem_right _ hpv
    have hv_ram : v ∈ TauCeti.NumberField.ramifiedSupport cyclotomicEightField
        (triquadraticField d) :=
      (mem_ramifiedSupport_triquadraticField_iff hodd hsf hgt v).mpr hdv
    rw [← quadNormResidue_unit_d_eq_prime hd_pos hodd hsf u hdv hp hpv]
    exact hram v hv_ram
  · intro hall v hv_ram
    have hdv : (d : 𝓞 cyclotomicEightField) ∈ v.asIdeal :=
      (mem_ramifiedSupport_triquadraticField_iff hodd hsf hgt v).mp hv_ram
    have _ : v.asIdeal.IsPrime := v.isPrime
    have _ : NeZero v.asIdeal := ⟨v.ne_bot⟩
    let p : ℕ := Ideal.absNorm (v.asIdeal.under ℤ)
    have hp : p.Prime := Nat.absNorm_under_prime v.asIdeal
    have hover : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := Int.liesOver_span_absNorm v.asIdeal
    have hpd : (p : ℤ) ∣ d := (Int.cast_mem_ideal_iff (I := v.asIdeal)).mp hdv
    have hp_mem : p ∈ d.natAbs.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp hpd, by omega⟩
    have hp2 : p ≠ 2 := fun h2 ↦ by
      have h2d : (2 : ℤ) ∣ d := by simpa [h2] using hpd
      have := Int.odd_iff.mp hodd
      omega
    have hpv : (p : 𝓞 cyclotomicEightField) ∈ v.asIdeal := by
      have hmem_span : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.mem_span_singleton_self _
      rw [hover.over] at hmem_span
      simpa using hmem_span
    rw [quadNormResidue_unit_d_eq_prime hd_pos hodd hsf u hdv hp hpv]
    exact (mem_unitNormSubgroup_prime_iff hp hp2 u).mp (hall p hp_mem) v hpv

/-! ### 2. Odd primes $p \not\equiv 1 \pmod 8$ and composite integers in a single class mod $8$ -/

private lemma zeta8_notMem_and_eps2_notMem_and_mul_mem_of_mod_eight_eq_three {p : ℕ}
    (hp : p.Prime) (hp3 : p % 8 = 3) :
    zeta8 ∉ unitNormSubgroup p ∧ eps2 ∉ unitNormSubgroup p ∧
      zeta8 * eps2 ∈ unitNormSubgroup p := by
  have hp2 : p ≠ 2 := by omega
  obtain ⟨v₀, hv₀⟩ := exists_heightOneSpectrum_prime_mem hp hp2
  refine ⟨fun hz ↦ ?_, fun he ↦ ?_, ?_⟩
  · have h1 := (mem_unitNormSubgroup_prime_iff hp hp2 zeta8).mp hz v₀ hv₀
    rw [quadNormResidue_zeta8_prime_of_mod_eight_eq_three hp hp3 hv₀] at h1
    exact absurd h1 (by decide)
  · have h1 := (mem_unitNormSubgroup_prime_iff hp hp2 eps2).mp he v₀ hv₀
    rw [quadNormResidue_eps2_prime_of_mod_eight_eq_three hp hp3 hv₀] at h1
    exact absurd h1 (by decide)
  · rw [mem_unitNormSubgroup_prime_iff hp hp2]
    intro v hpv
    rw [map_mul, quadNormResidue_mul_left,
      quadNormResidue_zeta8_prime_of_mod_eight_eq_three hp hp3 hpv,
      quadNormResidue_eps2_prime_of_mod_eight_eq_three hp hp3 hpv]
    decide

private lemma zeta8_notMem_and_eps2_mem_of_mod_eight_eq_five {p : ℕ}
    (hp : p.Prime) (hp5 : p % 8 = 5) :
    zeta8 ∉ unitNormSubgroup p ∧ eps2 ∈ unitNormSubgroup p := by
  have hp2 : p ≠ 2 := by omega
  obtain ⟨v₀, hv₀⟩ := exists_heightOneSpectrum_prime_mem hp hp2
  refine ⟨fun hz ↦ ?_, ?_⟩
  · have h1 := (mem_unitNormSubgroup_prime_iff hp hp2 zeta8).mp hz v₀ hv₀
    rw [quadNormResidue_zeta8_prime_of_mod_eight_eq_five hp hp5 hv₀] at h1
    exact absurd h1 (by decide)
  · rw [mem_unitNormSubgroup_prime_iff hp hp2]
    intro v hpv
    exact quadNormResidue_eps2_prime_of_mod_eight_eq_five hp hp5 hpv

private lemma zeta8_mem_and_eps2_mem_of_mod_eight_eq_seven {p : ℕ}
    (hp : p.Prime) (hp7 : p % 8 = 7) :
    zeta8 ∈ unitNormSubgroup p ∧ eps2 ∈ unitNormSubgroup p := by
  have hp2 : p ≠ 2 := by omega
  refine ⟨?_, ?_⟩ <;> rw [mem_unitNormSubgroup_prime_iff hp hp2] <;> intro v hpv
  · exact quadNormResidue_zeta8_prime_of_mod_eight_eq_seven hp hp7 hpv
  · exact quadNormResidue_eps2_prime_of_mod_eight_eq_seven hp hp7 hpv

private lemma card_ramifiedSupport_prime_of_mod_eight_ne_one {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hp1 : p % 8 ≠ 1) :
    (TauCeti.NumberField.ramifiedSupport cyclotomicEightField (triquadraticField p)).card = 2 := by
  obtain ⟨hodd, hsf, hgt⟩ := odd_squarefree_int_of_odd_prime hp hp2
  rw [card_ramifiedSupport_triquadraticField hodd hsf hgt, Int.natAbs_natCast, hp.primeFactors,
    Finset.filter_singleton, ite_eq_right_iff.mpr (fun h ↦ absurd h hp1)]
  simp

/-- For a prime $p$ with $p \equiv 3 \pmod 8$ or $p \equiv 5 \pmod 8$, the unit-norm index
$e_p$ equals $1$. -/
theorem unitNormIndex_prime_of_mod_eight_eq_three_or_five {p : ℕ} (hp : p.Prime)
    (hp35 : p % 8 = 3 ∨ p % 8 = 5) : unitNormIndex p = 1 := by
  have hp2 : p ≠ 2 := by omega
  obtain ⟨hodd, hsf, hgt⟩ := odd_squarefree_int_of_odd_prime hp hp2
  rw [unitNormIndex_eq_one_iff hodd hsf hgt]
  rcases hp35 with hp3 | hp5
  · exact .inr (.inr (zeta8_notMem_and_eps2_notMem_and_mul_mem_of_mod_eight_eq_three hp hp3))
  · exact .inr (.inl (zeta8_notMem_and_eps2_mem_of_mod_eight_eq_five hp hp5))

/-- For a prime $p$ with $p \equiv 3 \pmod 8$ or $p \equiv 5 \pmod 8$, the $2$-rank $r_2(p)$ of
$\mathrm{Cl}(L_p)$ equals $0$. -/
theorem twoRankTriquadratic_prime_of_mod_eight_eq_three_or_five {p : ℕ} (hp : p.Prime)
    (hp35 : p % 8 = 3 ∨ p % 8 = 5) : twoRankTriquadratic p = 0 := by
  have hp2 : p ≠ 2 := by omega
  obtain ⟨hodd, hsf, hgt⟩ := odd_squarefree_int_of_odd_prime hp hp2
  rw [twoRankTriquadratic_eq hodd hsf hgt,
    card_ramifiedSupport_prime_of_mod_eight_ne_one hp hp2 (by omega),
    unitNormIndex_prime_of_mod_eight_eq_three_or_five hp hp35]

/-- For a prime $p$ with $p \equiv 3 \pmod 8$ or $p \equiv 5 \pmod 8$, the $2$-class group
$\mathrm{Cl}_2(L_p)$ is trivial. -/
theorem subsingleton_twoClassGroup_prime_of_mod_eight_eq_three_or_five {p : ℕ} (hp : p.Prime)
    (hp35 : p % 8 = 3 ∨ p % 8 = 5) : Subsingleton (twoClassGroup (triquadraticField p)) := by
  rw [subsingleton_twoClassGroup_iff, ← twoRankTriquadratic_def]
  exact twoRankTriquadratic_prime_of_mod_eight_eq_three_or_five hp hp35

/-- For a prime $p$ with $p \equiv 3 \pmod 8$ or $p \equiv 5 \pmod 8$, the $2$-class group of
$L_p$ is trivial and $r_2(p) = 0$. -/
theorem twoClassGroup_and_twoRank_prime_of_mod_eight_eq_three_or_five {p : ℕ} (hp : p.Prime)
    (hp35 : p % 8 = 3 ∨ p % 8 = 5) :
    Subsingleton (twoClassGroup (triquadraticField p)) ∧ twoRankTriquadratic p = 0 :=
  ⟨subsingleton_twoClassGroup_prime_of_mod_eight_eq_three_or_five hp hp35,
    twoRankTriquadratic_prime_of_mod_eight_eq_three_or_five hp hp35⟩

/-- For a prime $p \equiv 7 \pmod 8$, the unit-norm index $e_p$ equals $0$. -/
theorem unitNormIndex_prime_of_mod_eight_eq_seven {p : ℕ} (hp : p.Prime) (hp7 : p % 8 = 7) :
    unitNormIndex p = 0 := by
  obtain ⟨hodd, hsf, hgt⟩ := odd_squarefree_int_of_odd_prime hp (by omega)
  rw [unitNormIndex_eq_zero_iff hodd hsf hgt]
  exact zeta8_mem_and_eps2_mem_of_mod_eight_eq_seven hp hp7

/-- For a prime $p \equiv 7 \pmod 8$, the $2$-rank $r_2(p)$ of $\mathrm{Cl}(L_p)$ equals $1$. -/
theorem twoRankTriquadratic_prime_of_mod_eight_eq_seven {p : ℕ} (hp : p.Prime)
    (hp7 : p % 8 = 7) : twoRankTriquadratic p = 1 := by
  have hp2 : p ≠ 2 := by omega
  obtain ⟨hodd, hsf, hgt⟩ := odd_squarefree_int_of_odd_prime hp hp2
  rw [twoRankTriquadratic_eq hodd hsf hgt,
    card_ramifiedSupport_prime_of_mod_eight_ne_one hp hp2 (by omega),
    unitNormIndex_prime_of_mod_eight_eq_seven hp hp7]

/-- For a prime $p \equiv 7 \pmod 8$, the $2$-class group $\mathrm{Cl}_2(L_p)$ is cyclic and
nontrivial. -/
theorem isCyclic_and_nontrivial_twoClassGroup_prime_of_mod_eight_eq_seven {p : ℕ} (hp : p.Prime)
    (hp7 : p % 8 = 7) :
    IsCyclic (twoClassGroup (triquadraticField p)) ∧
      Nontrivial (twoClassGroup (triquadraticField p)) := by
  rw [isCyclic_and_nontrivial_twoClassGroup_iff, ← twoRankTriquadratic_def]
  exact twoRankTriquadratic_prime_of_mod_eight_eq_seven hp hp7

/-- For a prime $p \equiv 7 \pmod 8$, the $2$-class group of $L_p$ is cyclic nontrivial and
$r_2(p) = 1$. -/
theorem twoClassGroup_and_twoRank_prime_of_mod_eight_eq_seven {p : ℕ} (hp : p.Prime)
    (hp7 : p % 8 = 7) :
    (IsCyclic (twoClassGroup (triquadraticField p)) ∧
        Nontrivial (twoClassGroup (triquadraticField p))) ∧
      twoRankTriquadratic p = 1 :=
  ⟨isCyclic_and_nontrivial_twoClassGroup_prime_of_mod_eight_eq_seven hp hp7,
    twoRankTriquadratic_prime_of_mod_eight_eq_seven hp hp7⟩

/-- Classification of $\mathrm{Cl}_2(L_p)$ and $r_2(p)$ for every odd prime $p > 2$ satisfying
$p \not\equiv 1 \pmod 8$: either $p \equiv 3, 5 \pmod 8$ with $\mathrm{Cl}_2(L_p)$ trivial and
$r_2(p) = 0$, or $p \equiv 7 \pmod 8$ with $\mathrm{Cl}_2(L_p)$ cyclic nontrivial and
$r_2(p) = 1$. -/
theorem twoClassGroup_and_twoRank_prime_of_mod_eight_ne_one {p : ℕ} (hp : p.Prime)
    (hp2 : 2 < p) (hp1 : p % 8 ≠ 1) :
    ((p % 8 = 3 ∨ p % 8 = 5) ∧ Subsingleton (twoClassGroup (triquadraticField p)) ∧
        twoRankTriquadratic p = 0) ∨
      (p % 8 = 7 ∧ (IsCyclic (twoClassGroup (triquadraticField p)) ∧
          Nontrivial (twoClassGroup (triquadraticField p))) ∧
        twoRankTriquadratic p = 1) := by
  have hodd : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr (by omega)
  rcases (by omega : (p % 8 = 3 ∨ p % 8 = 5) ∨ p % 8 = 7) with hp35 | hp7
  · exact .inl ⟨hp35, twoClassGroup_and_twoRank_prime_of_mod_eight_eq_three_or_five hp hp35⟩
  · exact .inr ⟨hp7, twoClassGroup_and_twoRank_prime_of_mod_eight_eq_seven hp hp7⟩

private lemma exists_mem_primeFactors_of_two_lt {d : ℤ} (hd2 : 2 < d) :
    ∃ p, p ∈ d.natAbs.primeFactors := by
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (n := d.natAbs) (by omega)
  exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩⟩

private lemma card_ramifiedSupport_of_forall_primeFactors_mod_eight_ne_one {d : ℤ}
    (hd2 : 2 < d) (hodd : Odd d) (hsf : Squarefree d)
    (hne1 : ∀ p ∈ d.natAbs.primeFactors, p % 8 ≠ 1) :
    (TauCeti.NumberField.ramifiedSupport cyclotomicEightField (triquadraticField d)).card =
      2 * d.natAbs.primeFactors.card := by
  rw [card_ramifiedSupport_triquadraticField hodd hsf (by omega)]
  have hfilter : d.natAbs.primeFactors.filter (· % 8 = 1) = ∅ :=
    Finset.filter_eq_empty_iff.mpr hne1
  rw [hfilter, Finset.card_empty, zero_add]

/-- If $d > 2$ is an odd squarefree integer all of whose prime divisors satisfy
$p \equiv 3 \pmod 8$, then $e_d = 1$. -/
theorem unitNormIndex_of_forall_primeFactors_mod_eight_eq_three {d : ℤ} (hd2 : 2 < d)
    (hodd : Odd d) (hsf : Squarefree d) (h3 : ∀ p ∈ d.natAbs.primeFactors, p % 8 = 3) :
    unitNormIndex d = 1 := by
  obtain ⟨p₀, hp₀⟩ := exists_mem_primeFactors_of_two_lt hd2
  have hp₀_prime : p₀.Prime := Nat.prime_of_mem_primeFactors hp₀
  have hp₀_props :=
    zeta8_notMem_and_eps2_notMem_and_mul_mem_of_mod_eight_eq_three hp₀_prime (h3 p₀ hp₀)
  rw [unitNormIndex_eq_one_iff hodd hsf (by omega)]
  refine .inr (.inr ⟨?_, ?_, ?_⟩)
  · rw [mem_unitNormSubgroup_iff_forall_primeFactors (by omega) hodd hsf]
    exact fun hall ↦ hp₀_props.1 (hall p₀ hp₀)
  · rw [mem_unitNormSubgroup_iff_forall_primeFactors (by omega) hodd hsf]
    exact fun hall ↦ hp₀_props.2.1 (hall p₀ hp₀)
  · rw [mem_unitNormSubgroup_iff_forall_primeFactors (by omega) hodd hsf]
    intro p hp
    exact (zeta8_notMem_and_eps2_notMem_and_mul_mem_of_mod_eight_eq_three
      (Nat.prime_of_mem_primeFactors hp) (h3 p hp)).2.2

/-- If $d > 2$ is an odd squarefree integer all of whose prime divisors satisfy
$p \equiv 3 \pmod 8$, then $r_2(d) = 2r - 2$, where $r$ is the number of distinct prime divisors
of $d$. -/
theorem twoRankTriquadratic_of_forall_primeFactors_mod_eight_eq_three {d : ℤ} (hd2 : 2 < d)
    (hodd : Odd d) (hsf : Squarefree d) (h3 : ∀ p ∈ d.natAbs.primeFactors, p % 8 = 3) :
    twoRankTriquadratic d = 2 * d.natAbs.primeFactors.card - 2 := by
  rw [twoRankTriquadratic_eq hodd hsf (by omega),
    card_ramifiedSupport_of_forall_primeFactors_mod_eight_ne_one hd2 hodd hsf
      (fun p hp ↦ by have := h3 p hp; omega),
    unitNormIndex_of_forall_primeFactors_mod_eight_eq_three hd2 hodd hsf h3]
  omega

/-- If $d > 2$ is an odd squarefree integer all of whose prime divisors satisfy
$p \equiv 5 \pmod 8$, then $e_d = 1$. -/
theorem unitNormIndex_of_forall_primeFactors_mod_eight_eq_five {d : ℤ} (hd2 : 2 < d)
    (hodd : Odd d) (hsf : Squarefree d) (h5 : ∀ p ∈ d.natAbs.primeFactors, p % 8 = 5) :
    unitNormIndex d = 1 := by
  obtain ⟨p₀, hp₀⟩ := exists_mem_primeFactors_of_two_lt hd2
  have hp₀_props := zeta8_notMem_and_eps2_mem_of_mod_eight_eq_five
    (Nat.prime_of_mem_primeFactors hp₀) (h5 p₀ hp₀)
  rw [unitNormIndex_eq_one_iff hodd hsf (by omega)]
  refine .inr (.inl ⟨?_, ?_⟩)
  · rw [mem_unitNormSubgroup_iff_forall_primeFactors (by omega) hodd hsf]
    exact fun hall ↦ hp₀_props.1 (hall p₀ hp₀)
  · rw [mem_unitNormSubgroup_iff_forall_primeFactors (by omega) hodd hsf]
    intro p hp
    exact (zeta8_notMem_and_eps2_mem_of_mod_eight_eq_five
      (Nat.prime_of_mem_primeFactors hp) (h5 p hp)).2

/-- If $d > 2$ is an odd squarefree integer all of whose prime divisors satisfy
$p \equiv 5 \pmod 8$, then $r_2(d) = 2r - 2$, where $r$ is the number of distinct prime divisors
of $d$. -/
theorem twoRankTriquadratic_of_forall_primeFactors_mod_eight_eq_five {d : ℤ} (hd2 : 2 < d)
    (hodd : Odd d) (hsf : Squarefree d) (h5 : ∀ p ∈ d.natAbs.primeFactors, p % 8 = 5) :
    twoRankTriquadratic d = 2 * d.natAbs.primeFactors.card - 2 := by
  rw [twoRankTriquadratic_eq hodd hsf (by omega),
    card_ramifiedSupport_of_forall_primeFactors_mod_eight_ne_one hd2 hodd hsf
      (fun p hp ↦ by have := h5 p hp; omega),
    unitNormIndex_of_forall_primeFactors_mod_eight_eq_five hd2 hodd hsf h5]
  omega

/-- If $d > 2$ is an odd squarefree integer all of whose prime divisors satisfy
$p \equiv 7 \pmod 8$, then $e_d = 0$. -/
theorem unitNormIndex_of_forall_primeFactors_mod_eight_eq_seven {d : ℤ} (hd2 : 2 < d)
    (hodd : Odd d) (hsf : Squarefree d) (h7 : ∀ p ∈ d.natAbs.primeFactors, p % 8 = 7) :
    unitNormIndex d = 0 := by
  rw [unitNormIndex_eq_zero_iff hodd hsf (by omega),
    mem_unitNormSubgroup_iff_forall_primeFactors (by omega) hodd hsf,
    mem_unitNormSubgroup_iff_forall_primeFactors (by omega) hodd hsf]
  exact ⟨fun p hp ↦ (zeta8_mem_and_eps2_mem_of_mod_eight_eq_seven
      (Nat.prime_of_mem_primeFactors hp) (h7 p hp)).1,
    fun p hp ↦ (zeta8_mem_and_eps2_mem_of_mod_eight_eq_seven
      (Nat.prime_of_mem_primeFactors hp) (h7 p hp)).2⟩

/-- If $d > 2$ is an odd squarefree integer all of whose prime divisors satisfy
$p \equiv 7 \pmod 8$, then $r_2(d) = 2r - 1$, where $r$ is the number of distinct prime divisors
of $d$. -/
theorem twoRankTriquadratic_of_forall_primeFactors_mod_eight_eq_seven {d : ℤ} (hd2 : 2 < d)
    (hodd : Odd d) (hsf : Squarefree d) (h7 : ∀ p ∈ d.natAbs.primeFactors, p % 8 = 7) :
    twoRankTriquadratic d = 2 * d.natAbs.primeFactors.card - 1 := by
  rw [twoRankTriquadratic_eq hodd hsf (by omega),
    card_ramifiedSupport_of_forall_primeFactors_mod_eight_ne_one hd2 hodd hsf
      (fun p hp ↦ by have := h7 p hp; omega),
    unitNormIndex_of_forall_primeFactors_mod_eight_eq_seven hd2 hodd hsf h7, Nat.sub_zero]

/-! ### 3. Primes $p \equiv 1 \pmod 8$ and coset structure of $E_K / (E_K \cap N(L_d))$ -/

/-- For a prime $p \equiv 1 \pmod 8$, $\zeta_8 \in E_K \cap N_{L_p/K}(L_p^\times)$ if and only if
$p \equiv 1 \pmod{16}$. -/
theorem zeta8_mem_unitNormSubgroup_prime_iff {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1) :
    zeta8 ∈ unitNormSubgroup p ↔ p % 16 = 1 := by
  have hp2 : p ≠ 2 := by omega
  obtain ⟨v₀, hv₀⟩ := exists_heightOneSpectrum_prime_mem hp hp2
  rw [mem_unitNormSubgroup_prime_iff hp hp2]
  exact ⟨fun h ↦
      (quadNormResidue_zeta8_prime_eq_one_iff_of_mod_eight_eq_one hp hp8 hv₀).mp (h v₀ hv₀),
    fun h16 v hv ↦
      (quadNormResidue_zeta8_prime_eq_one_iff_of_mod_eight_eq_one hp hp8 hv).mpr h16⟩

/-- For a prime $p \equiv 1 \pmod 8$, $\varepsilon_2 \in E_K \cap N_{L_p/K}(L_p^\times)$ if and
only if $\left(\frac{2}{p}\right)_4 = \left(\frac{p}{2}\right)_4$. -/
theorem eps2_mem_unitNormSubgroup_prime_iff {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1) :
    eps2 ∈ unitNormSubgroup p ↔ biquadResidueTwo p = biquadResidueAtTwo p := by
  have hp2 : p ≠ 2 := by omega
  obtain ⟨v₀, hv₀⟩ := exists_heightOneSpectrum_prime_mem hp hp2
  rw [mem_unitNormSubgroup_prime_iff hp hp2]
  exact ⟨fun h ↦
      (quadNormResidue_eps2_prime_eq_one_iff_of_mod_eight_eq_one hp hp8 hv₀).mp (h v₀ hv₀),
    fun hb v hv ↦
      (quadNormResidue_eps2_prime_eq_one_iff_of_mod_eight_eq_one hp hp8 hv).mpr hb⟩

private lemma zeta8_notMem_unitNormSubgroup_prime_iff {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1) :
    zeta8 ∉ unitNormSubgroup p ↔ p % 16 = 9 := by
  rw [zeta8_mem_unitNormSubgroup_prime_iff hp hp8]
  omega

private lemma zeta8_mul_eps2_mem_unitNormSubgroup_prime_iff {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 1) :
    zeta8 * eps2 ∈ unitNormSubgroup p ↔
      (zeta8 ∈ unitNormSubgroup p ↔ eps2 ∈ unitNormSubgroup p) := by
  have hp2 : p ≠ 2 := by omega
  obtain ⟨v₀, hv₀⟩ := exists_heightOneSpectrum_prime_mem hp hp2
  rw [zeta8_mem_unitNormSubgroup_prime_iff hp hp8, eps2_mem_unitNormSubgroup_prime_iff hp hp8,
    mem_unitNormSubgroup_prime_iff hp hp2]
  have hmul_iff : ∀ {v : HeightOneSpectrum (𝓞 cyclotomicEightField)},
      (p : 𝓞 cyclotomicEightField) ∈ v.asIdeal →
        (quadNormResidue v (ringOfIntegersUnit (zeta8 * eps2))
            (natUnit cyclotomicEightField p hp.ne_zero) = 1 ↔
          (p % 16 = 1 ↔ biquadResidueTwo p = biquadResidueAtTwo p)) := by
    intro v hv
    rw [map_mul, quadNormResidue_mul_left,
      ← quadNormResidue_zeta8_prime_eq_one_iff_of_mod_eight_eq_one hp hp8 hv,
      ← quadNormResidue_eps2_prime_eq_one_iff_of_mod_eight_eq_one hp hp8 hv]
    rcases Int.units_eq_one_or (quadNormResidue v (ringOfIntegersUnit zeta8)
        (natUnit cyclotomicEightField p hp.ne_zero)) with hz | hz <;>
      rcases Int.units_eq_one_or (quadNormResidue v (ringOfIntegersUnit eps2)
        (natUnit cyclotomicEightField p hp.ne_zero)) with he | he <;>
      rw [hz, he] <;> decide
  exact ⟨fun h ↦ (hmul_iff hv₀).mp (h v₀ hv₀), fun h v hv ↦ (hmul_iff hv).mpr h⟩

/-- For a prime $p \equiv 1 \pmod 8$, the unit-norm index $e_p$ equals $0$ or $1$. -/
theorem unitNormIndex_prime_mod_eight_eq_one_eq_zero_or_one {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 1) : unitNormIndex p = 0 ∨ unitNormIndex p = 1 := by
  obtain ⟨hodd, hsf, hgt⟩ := odd_squarefree_int_of_odd_prime hp (by omega)
  have hle := unitNormIndex_le_two hodd hsf hgt
  have hne2 : unitNormIndex p ≠ 2 := by
    rw [ne_eq, unitNormIndex_eq_two_iff hodd hsf hgt,
      zeta8_mul_eps2_mem_unitNormSubgroup_prime_iff hp hp8]
    tauto
  omega

/-- For a prime $p \equiv 1 \pmod 8$, $e_p = 0$ if and only if $p \equiv 1 \pmod{16}$ and
$\left(\frac{2}{p}\right)_4 = \left(\frac{p}{2}\right)_4$. -/
theorem unitNormIndex_prime_mod_eight_eq_one_eq_zero_iff {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 1) :
    unitNormIndex p = 0 ↔ p % 16 = 1 ∧ biquadResidueTwo p = biquadResidueAtTwo p := by
  obtain ⟨hodd, hsf, hgt⟩ := odd_squarefree_int_of_odd_prime hp (by omega)
  rw [unitNormIndex_eq_zero_iff hodd hsf hgt,
    zeta8_mem_unitNormSubgroup_prime_iff hp hp8,
    eps2_mem_unitNormSubgroup_prime_iff hp hp8]

/-- For a prime $p \equiv 1 \pmod 8$, $e_p = 1$ if and only if $p \equiv 9 \pmod{16}$ or
$\left(\frac{2}{p}\right)_4 \ne \left(\frac{p}{2}\right)_4$. -/
theorem unitNormIndex_prime_mod_eight_eq_one_eq_one_iff {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 1) :
    unitNormIndex p = 1 ↔ p % 16 = 9 ∨ biquadResidueTwo p ≠ biquadResidueAtTwo p := by
  have h01 := unitNormIndex_prime_mod_eight_eq_one_eq_zero_or_one hp hp8
  have h0 := unitNormIndex_prime_mod_eight_eq_one_eq_zero_iff hp hp8
  have hmod16 : p % 16 = 1 ∨ p % 16 = 9 := by omega
  rcases h01 with h | h <;> rw [h] at h0 ⊢
  · simp only [zero_ne_one, true_iff, false_iff] at h0 ⊢
    push Not
    exact ⟨by omega, h0.2⟩
  · simp only [one_ne_zero, false_iff, true_iff] at h0 ⊢
    by_contra! hnot
    exact h0 ⟨by omega, hnot.2⟩

/-- For odd squarefree $d$ with $\lvert d \rvert > 1$, the cosets of $\zeta_8$ and $\varepsilon_2$
in $E_K / (E_K \cap N_{L_d/K}(L_d^\times))$ coincide if and only if
$\zeta_8 \varepsilon_2 \in E_K \cap N_{L_d/K}(L_d^\times)$. -/
theorem quotient_zeta8_eq_eps2_iff {d : ℤ} (hodd : Odd d) (hsf : Squarefree d)
    (hgt : 1 < d.natAbs) :
    (QuotientGroup.mk zeta8 : (𝓞 cyclotomicEightField)ˣ ⧸ unitNormSubgroup d) =
        QuotientGroup.mk eps2 ↔
      zeta8 * eps2 ∈ unitNormSubgroup d := by
  rw [QuotientGroup.eq]
  have hsq : zeta8 ^ 2 ∈ unitNormSubgroup d :=
    square_le_unitNormSubgroup
      (finrank_triquadraticField_over_cyclotomicEightField hodd hsf hgt)
      ⟨zeta8, pow_two zeta8⟩
  have hid : zeta8 ^ 2 * (zeta8⁻¹ * eps2) = zeta8 * eps2 := by group
  rw [← Subgroup.mul_mem_cancel_left (unitNormSubgroup d) hsq, hid]

/-- For odd squarefree $d$ with $\lvert d \rvert > 1$, the cosets of $\zeta_8$ and $\varepsilon_2$
in $E_K / (E_K \cap N_{L_d/K}(L_d^\times))$ are distinct if and only if
$\zeta_8 \varepsilon_2 \notin E_K \cap N_{L_d/K}(L_d^\times)$. -/
theorem quotient_zeta8_ne_eps2_iff {d : ℤ} (hodd : Odd d) (hsf : Squarefree d)
    (hgt : 1 < d.natAbs) :
    (QuotientGroup.mk zeta8 : (𝓞 cyclotomicEightField)ˣ ⧸ unitNormSubgroup d) ≠
        QuotientGroup.mk eps2 ↔
      zeta8 * eps2 ∉ unitNormSubgroup d :=
  (quotient_zeta8_eq_eps2_iff hodd hsf hgt).not

/-- For an odd squarefree integer $d > 2$ whose prime divisors all satisfy $p \equiv 1 \pmod 8$,
there exist distinct prime divisors $p_1 \ne p_2$ of $d$ with
$\zeta_8 \notin N_{L_{p_1}/K}(L_{p_1}^\times)$,
$\varepsilon_2 \notin N_{L_{p_2}/K}(L_{p_2}^\times)$, and
$\zeta_8 \in N_{L_{p_2}/K}(L_{p_2}^\times)$ or
$\varepsilon_2 \in N_{L_{p_1}/K}(L_{p_1}^\times)$ if and only if none of $\zeta_8$,
$\varepsilon_2$, $\zeta_8 \varepsilon_2$ lies in $E_K \cap N_{L_d/K}(L_d^\times)$. -/
theorem exists_primeFactors_notMem_unitNormSubgroup_iff {d : ℤ} (hd2 : 2 < d) (hodd : Odd d)
    (hsf : Squarefree d) (hall : ∀ p ∈ d.natAbs.primeFactors, p % 8 = 1) :
    (∃ p₁ ∈ d.natAbs.primeFactors, ∃ p₂ ∈ d.natAbs.primeFactors, p₁ ≠ p₂ ∧
        zeta8 ∉ unitNormSubgroup p₁ ∧ eps2 ∉ unitNormSubgroup p₂ ∧
        (zeta8 ∈ unitNormSubgroup p₂ ∨ eps2 ∈ unitNormSubgroup p₁)) ↔
      (zeta8 ∉ unitNormSubgroup d ∧ eps2 ∉ unitNormSubgroup d ∧
        zeta8 * eps2 ∉ unitNormSubgroup d) := by
  rw [mem_unitNormSubgroup_iff_forall_primeFactors (by omega) hodd hsf zeta8,
    mem_unitNormSubgroup_iff_forall_primeFactors (by omega) hodd hsf eps2,
    mem_unitNormSubgroup_iff_forall_primeFactors (by omega) hodd hsf (zeta8 * eps2)]
  push Not
  constructor
  · rintro ⟨p₁, hp₁, p₂, hp₂, -, hz₁, he₂, hdisj⟩
    refine ⟨⟨p₁, hp₁, hz₁⟩, ⟨p₂, hp₂, he₂⟩, ?_⟩
    rcases hdisj with hz₂ | he₁
    · refine ⟨p₂, hp₂, fun hmul₂ ↦ ?_⟩
      have hiff := (zeta8_mul_eps2_mem_unitNormSubgroup_prime_iff
        (Nat.prime_of_mem_primeFactors hp₂) (hall p₂ hp₂)).mp hmul₂
      exact he₂ (hiff.mp hz₂)
    · refine ⟨p₁, hp₁, fun hmul₁ ↦ ?_⟩
      have hiff := (zeta8_mul_eps2_mem_unitNormSubgroup_prime_iff
        (Nat.prime_of_mem_primeFactors hp₁) (hall p₁ hp₁)).mp hmul₁
      exact hz₁ (hiff.mpr he₁)
  · rintro ⟨⟨p₁, hp₁, hz₁⟩, ⟨p₂, hp₂, he₂⟩, ⟨q, hq, hmul_q⟩⟩
    rw [zeta8_mul_eps2_mem_unitNormSubgroup_prime_iff
      (Nat.prime_of_mem_primeFactors hq) (hall q hq)] at hmul_q
    by_cases hzq : zeta8 ∈ unitNormSubgroup q
    · have heq : eps2 ∉ unitNormSubgroup q := fun heq ↦ hmul_q ⟨fun _ ↦ heq, fun _ ↦ hzq⟩
      refine ⟨p₁, hp₁, q, hq, ?_, hz₁, heq, .inl hzq⟩
      rintro rfl
      exact hz₁ hzq
    · have heq : eps2 ∈ unitNormSubgroup q := by
        by_contra hnot
        exact hmul_q ⟨fun h ↦ absurd h hzq, fun h ↦ absurd h hnot⟩
      refine ⟨q, hq, p₂, hp₂, ?_, hzq, he₂, .inr heq⟩
      rintro rfl
      exact he₂ heq

/-- Quotient-coset formulation of `exists_primeFactors_notMem_unitNormSubgroup_iff`: for an odd
squarefree integer $d > 2$ whose prime divisors all satisfy $p \equiv 1 \pmod 8$, the prime-pair
obstruction holds if and only if $\zeta_8$ and $\varepsilon_2$ are not norms from $L_d$ and
$\overline{\zeta_8} \ne \overline{\varepsilon_2}$ in $E_K / (E_K \cap N_{L_d/K}(L_d^\times))$. -/
theorem exists_primeFactors_notMem_unitNormSubgroup_iff_quotient_ne {d : ℤ} (hd2 : 2 < d)
    (hodd : Odd d) (hsf : Squarefree d) (hall : ∀ p ∈ d.natAbs.primeFactors, p % 8 = 1) :
    (∃ p₁ ∈ d.natAbs.primeFactors, ∃ p₂ ∈ d.natAbs.primeFactors, p₁ ≠ p₂ ∧
        zeta8 ∉ unitNormSubgroup p₁ ∧ eps2 ∉ unitNormSubgroup p₂ ∧
        (zeta8 ∈ unitNormSubgroup p₂ ∨ eps2 ∈ unitNormSubgroup p₁)) ↔
      (zeta8 ∉ unitNormSubgroup d ∧ eps2 ∉ unitNormSubgroup d ∧
        (QuotientGroup.mk zeta8 :
          (𝓞 cyclotomicEightField)ˣ ⧸ unitNormSubgroup d) ≠ QuotientGroup.mk eps2) := by
  rw [quotient_zeta8_ne_eps2_iff hodd hsf (by omega)]
  exact exists_primeFactors_notMem_unitNormSubgroup_iff hd2 hodd hsf hall

/-! ### 4. Classification of $e_d \in \{0, 1, 2\}$ and $r_2(d)$ for prime factors $\equiv 1 \pmod 8$
-/

/-- For an odd squarefree integer $d > 2$ all of whose prime divisors satisfy $p \equiv 1 \pmod 8$,
$e_d = 0$ if and only if every prime divisor $p$ of $d$ satisfies $p \equiv 1 \pmod{16}$ and
$\left(\frac{2}{p}\right)_4 = \left(\frac{p}{2}\right)_4$. -/
theorem unitNormIndex_composite_mod_eight_eq_one_eq_zero_iff {d : ℤ} (hd2 : 2 < d)
    (hodd : Odd d) (hsf : Squarefree d) (hall : ∀ p ∈ d.natAbs.primeFactors, p % 8 = 1) :
    unitNormIndex d = 0 ↔
      ∀ p ∈ d.natAbs.primeFactors, p % 16 = 1 ∧ biquadResidueTwo p = biquadResidueAtTwo p := by
  rw [unitNormIndex_eq_zero_iff hodd hsf (by omega),
    mem_unitNormSubgroup_iff_forall_primeFactors (by omega) hodd hsf zeta8,
    mem_unitNormSubgroup_iff_forall_primeFactors (by omega) hodd hsf eps2]
  constructor
  · rintro ⟨hz, he⟩ p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    exact ⟨(zeta8_mem_unitNormSubgroup_prime_iff hp_prime (hall p hp)).mp (hz p hp),
      (eps2_mem_unitNormSubgroup_prime_iff hp_prime (hall p hp)).mp (he p hp)⟩
  · intro h
    refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · exact (zeta8_mem_unitNormSubgroup_prime_iff
        (Nat.prime_of_mem_primeFactors hp) (hall p hp)).mpr (h p hp).1
    · exact (eps2_mem_unitNormSubgroup_prime_iff
        (Nat.prime_of_mem_primeFactors hp) (hall p hp)).mpr (h p hp).2

/-- For an odd squarefree integer $d > 2$ all of whose prime divisors satisfy $p \equiv 1 \pmod 8$,
$e_d = 1$ if and only if one of the three biquadratic/congruence conditions holds across the prime
divisors of $d$. -/
theorem unitNormIndex_composite_mod_eight_eq_one_eq_one_iff {d : ℤ} (hd2 : 2 < d)
    (hodd : Odd d) (hsf : Squarefree d) (hall : ∀ p ∈ d.natAbs.primeFactors, p % 8 = 1) :
    unitNormIndex d = 1 ↔
      ((∀ p ∈ d.natAbs.primeFactors, p % 16 = 1) ∧
          (∃ q ∈ d.natAbs.primeFactors, biquadResidueTwo q ≠ biquadResidueAtTwo q)) ∨
        ((∃ p ∈ d.natAbs.primeFactors, p % 16 = 9) ∧
          (∀ q ∈ d.natAbs.primeFactors, biquadResidueTwo q = biquadResidueAtTwo q)) ∨
        ((∃ p ∈ d.natAbs.primeFactors, ∃ q ∈ d.natAbs.primeFactors,
            p % 16 = 9 ∧ biquadResidueTwo q ≠ biquadResidueAtTwo q) ∧
          (∀ p ∈ d.natAbs.primeFactors, ∀ q ∈ d.natAbs.primeFactors,
            p % 16 = 9 ∧ biquadResidueTwo q ≠ biquadResidueAtTwo q →
              biquadResidueTwo p ≠ biquadResidueAtTwo p ∧ q % 16 = 9)) := by
  set P := d.natAbs.primeFactors
  have hz_all : zeta8 ∈ unitNormSubgroup d ↔ ∀ p ∈ P, p % 16 = 1 := by
    rw [mem_unitNormSubgroup_iff_forall_primeFactors (by omega) hodd hsf]
    exact forall₂_congr fun p hp ↦
      zeta8_mem_unitNormSubgroup_prime_iff (Nat.prime_of_mem_primeFactors hp) (hall p hp)
  have hz_not : zeta8 ∉ unitNormSubgroup d ↔ ∃ p ∈ P, p % 16 = 9 := by
    rw [mem_unitNormSubgroup_iff_forall_primeFactors (by omega) hodd hsf]
    push Not
    exact exists_congr fun p ↦ and_congr_right fun hp ↦
      zeta8_notMem_unitNormSubgroup_prime_iff (Nat.prime_of_mem_primeFactors hp) (hall p hp)
  have he_all : eps2 ∈ unitNormSubgroup d ↔
      ∀ q ∈ P, biquadResidueTwo q = biquadResidueAtTwo q := by
    rw [mem_unitNormSubgroup_iff_forall_primeFactors (by omega) hodd hsf]
    exact forall₂_congr fun q hq ↦
      eps2_mem_unitNormSubgroup_prime_iff (Nat.prime_of_mem_primeFactors hq) (hall q hq)
  have he_not : eps2 ∉ unitNormSubgroup d ↔
      ∃ q ∈ P, biquadResidueTwo q ≠ biquadResidueAtTwo q := by
    rw [he_all]
    push Not
    rfl
  have hze_all : zeta8 * eps2 ∈ unitNormSubgroup d ↔
      ∀ r ∈ P, (r % 16 = 1 ↔ biquadResidueTwo r = biquadResidueAtTwo r) := by
    rw [mem_unitNormSubgroup_iff_forall_primeFactors (by omega) hodd hsf]
    refine forall₂_congr fun r hr ↦ ?_
    have hr_prime := Nat.prime_of_mem_primeFactors hr
    rw [zeta8_mul_eps2_mem_unitNormSubgroup_prime_iff hr_prime (hall r hr),
      zeta8_mem_unitNormSubgroup_prime_iff hr_prime (hall r hr),
      eps2_mem_unitNormSubgroup_prime_iff hr_prime (hall r hr)]
  rw [unitNormIndex_eq_one_iff hodd hsf (by omega)]
  refine or_congr ⟨fun ⟨h1, h2⟩ ↦ ⟨hz_all.mp h1, he_not.mp h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨hz_all.mpr h1, he_not.mpr h2⟩⟩
    (or_congr ⟨fun ⟨h1, h2⟩ ↦ ⟨hz_not.mp h1, he_all.mp h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨hz_not.mpr h1, he_all.mpr h2⟩⟩ ?_)
  rw [hz_not, he_not, hze_all]
  constructor
  · rintro ⟨⟨p₀, hp₀, hp₀9⟩, ⟨q₀, hq₀, hq₀_ne⟩, hiff⟩
    refine ⟨⟨p₀, hp₀, q₀, hq₀, hp₀9, hq₀_ne⟩, fun p hp q hq ⟨hp9, hq_ne⟩ ↦ ⟨?_, ?_⟩⟩
    · exact fun hp_eq ↦ absurd ((hiff p hp).mpr hp_eq) (by omega)
    · have hq_mod : q % 16 = 1 ∨ q % 16 = 9 := by have := hall q hq; omega
      exact hq_mod.resolve_left fun hq1 ↦ hq_ne ((hiff q hq).mp hq1)
  · rintro ⟨⟨p₀, hp₀, q₀, hq₀, hp₀9, hq₀_ne⟩, hsymm⟩
    refine ⟨⟨p₀, hp₀, hp₀9⟩, ⟨q₀, hq₀, hq₀_ne⟩, fun r hr ↦ ⟨fun hr1 ↦ ?_, fun hr_eq ↦ ?_⟩⟩
    · by_contra hr_ne
      have h9 := (hsymm p₀ hp₀ r hr ⟨hp₀9, hr_ne⟩).2
      omega
    · have hr_mod : r % 16 = 1 ∨ r % 16 = 9 := by have := hall r hr; omega
      exact hr_mod.resolve_right fun hr9 ↦ (hsymm r hr q₀ hq₀ ⟨hr9, hq₀_ne⟩).1 hr_eq

/-- For an odd squarefree integer $d > 2$ all of whose prime divisors satisfy $p \equiv 1 \pmod 8$,
$e_d = 2$ if and only if there exist distinct prime divisors $p \ne q$ of $d$ with
$p \equiv 9 \pmod{16}$, $\left(\frac{2}{q}\right)_4 \ne \left(\frac{q}{2}\right)_4$, and
$\left(\frac{2}{p}\right)_4 = \left(\frac{p}{2}\right)_4$ or $q \equiv 1 \pmod{16}$. -/
theorem unitNormIndex_composite_mod_eight_eq_one_eq_two_iff {d : ℤ} (hd2 : 2 < d)
    (hodd : Odd d) (hsf : Squarefree d) (hall : ∀ p ∈ d.natAbs.primeFactors, p % 8 = 1) :
    unitNormIndex d = 2 ↔
      ∃ p ∈ d.natAbs.primeFactors, ∃ q ∈ d.natAbs.primeFactors, p ≠ q ∧ p % 16 = 9 ∧
        biquadResidueTwo q ≠ biquadResidueAtTwo q ∧
        (biquadResidueTwo p = biquadResidueAtTwo p ∨ q % 16 = 1) := by
  rw [unitNormIndex_eq_two_iff hodd hsf (by omega),
    ← exists_primeFactors_notMem_unitNormSubgroup_iff hd2 hodd hsf hall]
  refine exists_congr fun p ↦ and_congr_right fun hp ↦
    exists_congr fun q ↦ and_congr_right fun hq ↦ and_congr_right fun _ ↦ ?_
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hq_prime := Nat.prime_of_mem_primeFactors hq
  rw [zeta8_notMem_unitNormSubgroup_prime_iff hp_prime (hall p hp),
    ne_eq, ← eps2_mem_unitNormSubgroup_prime_iff hq_prime (hall q hq),
    zeta8_mem_unitNormSubgroup_prime_iff hq_prime (hall q hq),
    eps2_mem_unitNormSubgroup_prime_iff hp_prime (hall p hp), or_comm]

/-- For an odd squarefree integer $d > 2$ all of whose prime divisors satisfy $p \equiv 1 \pmod 8$,
$r_2(d) = 4r - 1 - e_d$, where $r$ is the number of distinct prime divisors of $d$. -/
theorem twoRankTriquadratic_of_forall_primeFactors_mod_eight_eq_one {d : ℤ} (hd2 : 2 < d)
    (hodd : Odd d) (hsf : Squarefree d) (hall : ∀ p ∈ d.natAbs.primeFactors, p % 8 = 1) :
    twoRankTriquadratic d = 4 * d.natAbs.primeFactors.card - 1 - unitNormIndex d := by
  rw [twoRankTriquadratic_eq hodd hsf (by omega),
    card_ramifiedSupport_triquadraticField hodd hsf (by omega),
    Finset.filter_eq_self.mpr hall]
  ring_nf

/-- For a prime $p \equiv 1 \pmod 8$, $r_2(p) = 3 - e_p$. -/
theorem twoRankTriquadratic_prime_of_mod_eight_eq_one {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 1) : twoRankTriquadratic p = 3 - unitNormIndex p := by
  have hp2 : 2 < (p : ℤ) := by have := hp.two_le; omega
  obtain ⟨hodd, hsf, -⟩ := odd_squarefree_int_of_odd_prime hp (by omega)
  rw [twoRankTriquadratic_of_forall_primeFactors_mod_eight_eq_one hp2 hodd hsf
      (by rw [Int.natAbs_natCast, hp.primeFactors]; simpa using hp8),
    Int.natAbs_natCast, hp.primeFactors, Finset.card_singleton]

/-- For a prime $p \equiv 1 \pmod 8$, $r_2(p) = 2$ if and only if $p \equiv 9 \pmod{16}$ or
$\left(\frac{2}{p}\right)_4 \ne \left(\frac{p}{2}\right)_4$. -/
theorem twoRankTriquadratic_prime_mod_eight_eq_one_eq_two_iff {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 1) :
    twoRankTriquadratic p = 2 ↔ p % 16 = 9 ∨ biquadResidueTwo p ≠ biquadResidueAtTwo p := by
  rw [twoRankTriquadratic_prime_of_mod_eight_eq_one hp hp8,
    ← unitNormIndex_prime_mod_eight_eq_one_eq_one_iff hp hp8]
  have h01 := unitNormIndex_prime_mod_eight_eq_one_eq_zero_or_one hp hp8
  omega

/-- For a prime $p \equiv 1 \pmod 8$, $r_2(p) = 3$ if and only if $p \equiv 1 \pmod{16}$ and
$\left(\frac{2}{p}\right)_4 = \left(\frac{p}{2}\right)_4$. -/
theorem twoRankTriquadratic_prime_mod_eight_eq_one_eq_three_iff {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 1) :
    twoRankTriquadratic p = 3 ↔ p % 16 = 1 ∧ biquadResidueTwo p = biquadResidueAtTwo p := by
  rw [twoRankTriquadratic_prime_of_mod_eight_eq_one hp hp8,
    ← unitNormIndex_prime_mod_eight_eq_one_eq_zero_iff hp hp8]
  have h01 := unitNormIndex_prime_mod_eight_eq_one_eq_zero_or_one hp hp8
  omega

/-! ### 5. Concrete numerical evaluations of $r_2(d)$ for prime factors $\equiv 1 \pmod 8$ -/

private lemma biquadResidueTwo_eq_of_zmod_pow {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1) {s : ℤ}
    (hs : s = 1 ∨ s = -1) (hpow : (2 : ZMod p) ^ ((p - 1) / 4) = (s : ZMod p)) :
    biquadResidueTwo p = s := by
  have h2ne : (2 : ZMod p) ≠ 0 := fun h0 ↦ by
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hp2 : p ≠ 2 := by omega
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.ne_one)
  have hcast : (biquadResidueTwo p : ZMod p) = (s : ZMod p) := by
    rw [biquadResidueTwo_cast_zmod hp hp8, hpow]
  rcases biquadResidueTwo_eq_one_or_neg_one p with hb | hb <;> rcases hs with rfl | rfl
  · exact hb
  · exfalso; rw [hb] at hcast
    apply h2ne; rw [← one_add_one_eq_two]
    nth_rw 2 [show (1 : ZMod p) = ((-1 : ℤ) : ZMod p) by simpa using hcast]
    simp
  · exfalso; rw [hb] at hcast
    apply h2ne; rw [← one_add_one_eq_two]
    nth_rw 2 [show (1 : ZMod p) = ((-1 : ℤ) : ZMod p) by simpa using hcast.symm]
    simp
  · exact hb

private lemma biquad_pair_eq {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1) {s t : ℤ}
    (hs : s = 1 ∨ s = -1) (hpow : (2 : ZMod p) ^ ((p - 1) / 4) = (s : ZMod p))
    (ht : (-1 : ℤ) ^ ((p - 1) / 8) = t) :
    biquadResidueTwo p = s ∧ biquadResidueAtTwo p = t :=
  ⟨biquadResidueTwo_eq_of_zmod_pow hp hp8 hs hpow, by rw [biquadResidueAtTwo_def, ht]⟩

private lemma prime_of_prime_def {p : ℕ} (hp1 : 1 < p)
    (hdiv : ∀ m : ℕ, 2 ≤ m → m * m ≤ p → p % m ≠ 0) : p.Prime := by
  rw [Nat.prime_def_lt']
  refine ⟨hp1, fun m hm1 hmlt hdvd ↦ ?_⟩
  by_cases hmle : m * m ≤ p
  · exact hdiv m hm1 hmle (Nat.mod_eq_zero_of_dvd hdvd)
  · obtain ⟨k, hk⟩ := hdvd
    have hk_ge2 : 2 ≤ k := by
      by_contra hk1
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp at hk <;> omega
    have hmk : m * k = p := hk.symm
    have hkk : k * k ≤ p := by
      by_contra hlt
      have hmgt : m * k > p := by nlinarith
      omega
    exact hdiv k hk_ge2 hkk (Nat.mod_eq_zero_of_dvd ⟨m, by rw [hk, mul_comm]⟩)

private lemma prime_257 : Nat.Prime 257 := by
  refine prime_of_prime_def (by norm_num) fun m hm1 hm2 h0 ↦ ?_
  have h16 : m ≤ 16 := by nlinarith
  interval_cases m <;> norm_num at h0

private lemma prime_353 : Nat.Prime 353 := by
  refine prime_of_prime_def (by norm_num) fun m hm1 hm2 h0 ↦ ?_
  have h18 : m ≤ 18 := by nlinarith
  interval_cases m <;> norm_num at h0

private lemma zmod_eq_of_dvd_sub {p : ℕ} {a b : ℤ} (h : (p : ℤ) ∣ b - a) :
    (a : ZMod p) = (b : ZMod p) :=
  (ZMod.intCast_eq_intCast_iff_dvd_sub a b p).mpr h

private lemma biquad_73 : biquadResidueTwo 73 = 1 ∧ biquadResidueAtTwo 73 = -1 :=
  biquad_pair_eq (by decide) (by norm_num) (.inl rfl) (by decide) (by norm_num)

private lemma biquad_89 : biquadResidueTwo 89 = 1 ∧ biquadResidueAtTwo 89 = -1 :=
  biquad_pair_eq (by decide) (by norm_num) (.inl rfl) (by decide) (by norm_num)

private lemma biquad_97 : biquadResidueTwo 97 = -1 ∧ biquadResidueAtTwo 97 = 1 :=
  biquad_pair_eq (by decide) (by norm_num) (.inr rfl) (by decide) (by norm_num)

private lemma biquad_113 : biquadResidueTwo 113 = 1 ∧ biquadResidueAtTwo 113 = 1 :=
  biquad_pair_eq (by decide) (by norm_num) (.inl rfl) (by decide) (by norm_num)

private lemma biquad_257 : biquadResidueTwo 257 = 1 ∧ biquadResidueAtTwo 257 = 1 :=
  biquad_pair_eq prime_257 (by norm_num) (.inl rfl) (by
    rw [show (257 - 1) / 4 = 8 * 8 by norm_num, pow_mul]
    have h28 : (2 : ZMod 257) ^ 8 = ((-1 : ℤ) : ZMod 257) := by
      have hz := zmod_eq_of_dvd_sub (p := 257) (a := (2 : ℤ) ^ 8) (b := -1) (by norm_num)
      push_cast at hz
      exact hz
    rw [h28]; norm_num) (by norm_num)

private lemma biquad_353 : biquadResidueTwo 353 = 1 ∧ biquadResidueAtTwo 353 = 1 :=
  biquad_pair_eq prime_353 (by norm_num) (.inl rfl) (by
    rw [show (353 - 1) / 4 = 11 * 8 by norm_num, pow_mul]
    have h11 : (2 : ZMod 353) ^ 11 = ((-70 : ℤ) : ZMod 353) := by
      have hz := zmod_eq_of_dvd_sub (p := 353) (a := (2 : ℤ) ^ 11) (b := -70) (by norm_num)
      push_cast at hz
      exact hz
    have hsq1 : ((-70 : ZMod 353) ^ 2) = ((-42 : ℤ) : ZMod 353) := by
      have hz := zmod_eq_of_dvd_sub (p := 353) (a := (-70 : ℤ) ^ 2) (b := -42) (by norm_num)
      push_cast at hz
      exact hz
    have hsq2 : ((-42 : ZMod 353) ^ 2) = ((-1 : ℤ) : ZMod 353) := by
      have hz := zmod_eq_of_dvd_sub (p := 353) (a := (-42 : ℤ) ^ 2) (b := -1) (by norm_num)
      push_cast at hz
      exact hz
    rw [h11, show ((-70 : ℤ) : ZMod 353) ^ 8 = (((-70 : ZMod 353) ^ 2) ^ 2) ^ 2 by ring,
      hsq1, show ((-42 : ℤ) : ZMod 353) = (-42 : ZMod 353) by norm_num, hsq2]; norm_num)
    (by norm_num)

private lemma pair_facts {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp8 : p % 8 = 1)
    (hq8 : q % 8 = 1) (hpq : p ≠ q) :
    2 < (p : ℤ) * q ∧ Odd ((p : ℤ) * q) ∧ Squarefree ((p : ℤ) * q) ∧
      ((p : ℤ) * q).natAbs.primeFactors = {p, q} ∧
      ∀ x ∈ ((p : ℤ) * q).natAbs.primeFactors, x % 8 = 1 := by
  have hp2 : 2 < p := by have := hp.two_le; omega
  have hq2 : 2 < q := by have := hq.two_le; omega
  have hsf_nat : Squarefree (p * q) :=
    Nat.squarefree_mul_iff.mpr ⟨(Nat.coprime_primes hp hq).mpr hpq, hp.squarefree, hq.squarefree⟩
  have hsf_int : Squarefree ((p : ℤ) * q) := by
    rw [← Int.squarefree_natAbs, ← Nat.cast_mul, Int.natAbs_natCast]
    exact hsf_nat
  have hodd : Odd ((p : ℤ) * q) := by
    rw [Int.odd_iff, Int.mul_emod, show (p : ℤ) % 2 = 1 by omega, show (q : ℤ) % 2 = 1 by omega]
    decide
  have hpf : ((p : ℤ) * q).natAbs.primeFactors = {p, q} := by
    rw [← Nat.cast_mul, Int.natAbs_natCast, Nat.primeFactors_mul hp.ne_zero hq.ne_zero,
      hp.primeFactors, hq.primeFactors]
    ext x; simp
  refine ⟨by nlinarith, hodd, hsf_int, hpf, ?_⟩
  intro x hx
  rw [hpf, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> assumption

private lemma triple_facts {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp8 : p % 8 = 1) (hq8 : q % 8 = 1) (hr8 : r % 8 = 1)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    2 < (p : ℤ) * q * r ∧ Odd ((p : ℤ) * q * r) ∧ Squarefree ((p : ℤ) * q * r) ∧
      ((p : ℤ) * q * r).natAbs.primeFactors = {p, q, r} ∧
      ∀ x ∈ ((p : ℤ) * q * r).natAbs.primeFactors, x % 8 = 1 := by
  obtain ⟨hd2_pq, hodd_pq, hsf_pq_int, hpf_pq, _⟩ := pair_facts hp hq hp8 hq8 hpq
  have hsf_pq : Squarefree (p * q) := by
    have h := Int.squarefree_natAbs.mpr hsf_pq_int
    rwa [← Nat.cast_mul, Int.natAbs_natCast] at h
  have hcop : (p * q).Coprime r :=
    Nat.Coprime.mul_left ((Nat.coprime_primes hp hr).mpr hpr) ((Nat.coprime_primes hq hr).mpr hqr)
  have hsf_pqr : Squarefree (p * q * r) := Nat.squarefree_mul_iff.mpr ⟨hcop, hsf_pq, hr.squarefree⟩
  have hsf_int : Squarefree ((p : ℤ) * q * r) := by
    rw [← Int.squarefree_natAbs, ← Nat.cast_mul, ← Nat.cast_mul, Int.natAbs_natCast]
    exact hsf_pqr
  have hodd : Odd ((p : ℤ) * q * r) := by
    rw [Int.odd_iff, Int.mul_emod, Int.odd_iff.mp hodd_pq, show (r : ℤ) % 2 = 1 by omega]
    decide
  have hpf_pq_nat : (p * q).primeFactors = {p, q} := by
    have h := hpf_pq
    rwa [← Nat.cast_mul, Int.natAbs_natCast] at h
  have hpf : ((p : ℤ) * q * r).natAbs.primeFactors = {p, q, r} := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, Int.natAbs_natCast,
      Nat.primeFactors_mul (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero,
      hpf_pq_nat, hr.primeFactors]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hr2 : (2 : ℤ) < r := by have := hr.two_le; omega
  refine ⟨by nlinarith, hodd, hsf_int, hpf, ?_⟩
  intro x hx
  rw [hpf, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

/-- For $d = 73 \cdot 89 \cdot 97$, the $2$-rank of $\mathrm{Cl}(L_d)$ equals $9$. -/
theorem twoRankTriquadratic_73_mul_89_mul_97 : twoRankTriquadratic (73 * 89 * 97) = 9 := by
  obtain ⟨hd2, hodd, hsf, hpf, hall⟩ := triple_facts (p := 73) (q := 89) (r := 97)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  change 2 < (73 * 89 * 97 : ℤ) at hd2
  change Odd (73 * 89 * 97 : ℤ) at hodd
  change Squarefree (73 * 89 * 97 : ℤ) at hsf
  change (73 * 89 * 97 : ℤ).natAbs.primeFactors = {73, 89, 97} at hpf
  change ∀ x ∈ (73 * 89 * 97 : ℤ).natAbs.primeFactors, x % 8 = 1 at hall
  have he2 : unitNormIndex (73 * 89 * 97) = 2 := by
    rw [unitNormIndex_composite_mod_eight_eq_one_eq_two_iff hd2 hodd hsf hall, hpf]
    exact ⟨73, by simp, 97, by simp, by norm_num, by norm_num,
      by rw [biquad_97.1, biquad_97.2]; norm_num, .inr (by norm_num)⟩
  rw [twoRankTriquadratic_of_forall_primeFactors_mod_eight_eq_one hd2 hodd hsf hall, hpf, he2]
  norm_num

/-- For $d = 73 \cdot 89 \cdot 113$, the $2$-rank of $\mathrm{Cl}(L_d)$ equals $10$. -/
theorem twoRankTriquadratic_73_mul_89_mul_113 : twoRankTriquadratic (73 * 89 * 113) = 10 := by
  obtain ⟨hd2, hodd, hsf, hpf, hall⟩ := triple_facts (p := 73) (q := 89) (r := 113)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  change 2 < (73 * 89 * 113 : ℤ) at hd2
  change Odd (73 * 89 * 113 : ℤ) at hodd
  change Squarefree (73 * 89 * 113 : ℤ) at hsf
  change (73 * 89 * 113 : ℤ).natAbs.primeFactors = {73, 89, 113} at hpf
  change ∀ x ∈ (73 * 89 * 113 : ℤ).natAbs.primeFactors, x % 8 = 1 at hall
  have he1 : unitNormIndex (73 * 89 * 113) = 1 := by
    rw [unitNormIndex_composite_mod_eight_eq_one_eq_one_iff hd2 hodd hsf hall, hpf]
    refine .inr (.inr ⟨⟨73, by simp, 73, by simp, by norm_num,
      by rw [biquad_73.1, biquad_73.2]; norm_num⟩, ?_⟩)
    rintro p hp q hq ⟨hp9, hq_ne⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    refine ⟨?_, ?_⟩
    · rcases hp with rfl | rfl | rfl
      · rw [biquad_73.1, biquad_73.2]; norm_num
      · rw [biquad_89.1, biquad_89.2]; norm_num
      · norm_num at hp9
    · rcases hq with rfl | rfl | rfl
      · norm_num
      · norm_num
      · exfalso; apply hq_ne; rw [biquad_113.1, biquad_113.2]
  rw [twoRankTriquadratic_of_forall_primeFactors_mod_eight_eq_one hd2 hodd hsf hall, hpf, he1]
  norm_num

/-- For $d = 73 \cdot 113$, the $2$-rank of $\mathrm{Cl}(L_d)$ equals $6$. -/
theorem twoRankTriquadratic_73_mul_113 : twoRankTriquadratic (73 * 113) = 6 := by
  obtain ⟨hd2, hodd, hsf, hpf, hall⟩ := pair_facts (p := 73) (q := 113)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  change 2 < (73 * 113 : ℤ) at hd2
  change Odd (73 * 113 : ℤ) at hodd
  change Squarefree (73 * 113 : ℤ) at hsf
  change (73 * 113 : ℤ).natAbs.primeFactors = {73, 113} at hpf
  change ∀ x ∈ (73 * 113 : ℤ).natAbs.primeFactors, x % 8 = 1 at hall
  have he1 : unitNormIndex (73 * 113) = 1 := by
    rw [unitNormIndex_composite_mod_eight_eq_one_eq_one_iff hd2 hodd hsf hall, hpf]
    refine .inr (.inr ⟨⟨73, by simp, 73, by simp, by norm_num,
      by rw [biquad_73.1, biquad_73.2]; norm_num⟩, ?_⟩)
    rintro p hp q hq ⟨hp9, hq_ne⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    refine ⟨?_, ?_⟩
    · rcases hp with rfl | rfl
      · rw [biquad_73.1, biquad_73.2]; norm_num
      · norm_num at hp9
    · rcases hq with rfl | rfl
      · norm_num
      · exfalso; apply hq_ne; rw [biquad_113.1, biquad_113.2]
  rw [twoRankTriquadratic_of_forall_primeFactors_mod_eight_eq_one hd2 hodd hsf hall, hpf, he1]
  norm_num

/-- For $d = 353 \cdot 257 \cdot 113$, the $2$-rank of $\mathrm{Cl}(L_d)$ equals $11$. -/
theorem twoRankTriquadratic_353_mul_257_mul_113 : twoRankTriquadratic (353 * 257 * 113) = 11 := by
  obtain ⟨hd2, hodd, hsf, hpf, hall⟩ := triple_facts (p := 353) (q := 257) (r := 113)
    prime_353 prime_257 (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  change 2 < (353 * 257 * 113 : ℤ) at hd2
  change Odd (353 * 257 * 113 : ℤ) at hodd
  change Squarefree (353 * 257 * 113 : ℤ) at hsf
  change (353 * 257 * 113 : ℤ).natAbs.primeFactors = {353, 257, 113} at hpf
  change ∀ x ∈ (353 * 257 * 113 : ℤ).natAbs.primeFactors, x % 8 = 1 at hall
  have he0 : unitNormIndex (353 * 257 * 113) = 0 := by
    rw [unitNormIndex_composite_mod_eight_eq_one_eq_zero_iff hd2 hodd hsf hall, hpf]
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by norm_num, by rw [biquad_353.1, biquad_353.2]⟩
    · exact ⟨by norm_num, by rw [biquad_257.1, biquad_257.2]⟩
    · exact ⟨by norm_num, by rw [biquad_113.1, biquad_113.2]⟩
  rw [twoRankTriquadratic_of_forall_primeFactors_mod_eight_eq_one hd2 hodd hsf hall, hpf, he0]
  norm_num

/-- For $d = 257 \cdot 113$, the $2$-rank of $\mathrm{Cl}(L_d)$ equals $7$. -/
theorem twoRankTriquadratic_257_mul_113 : twoRankTriquadratic (257 * 113) = 7 := by
  obtain ⟨hd2, hodd, hsf, hpf, hall⟩ := pair_facts (p := 257) (q := 113)
    prime_257 (by decide) (by norm_num) (by norm_num) (by norm_num)
  change 2 < (257 * 113 : ℤ) at hd2
  change Odd (257 * 113 : ℤ) at hodd
  change Squarefree (257 * 113 : ℤ) at hsf
  change (257 * 113 : ℤ).natAbs.primeFactors = {257, 113} at hpf
  change ∀ x ∈ (257 * 113 : ℤ).natAbs.primeFactors, x % 8 = 1 at hall
  have he0 : unitNormIndex (257 * 113) = 0 := by
    rw [unitNormIndex_composite_mod_eight_eq_one_eq_zero_iff hd2 hodd hsf hall, hpf]
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨by norm_num, by rw [biquad_257.1, biquad_257.2]⟩
    · exact ⟨by norm_num, by rw [biquad_113.1, biquad_113.2]⟩
  rw [twoRankTriquadratic_of_forall_primeFactors_mod_eight_eq_one hd2 hodd hsf hall, hpf, he0]
  norm_num

end Papers.arxiv_1905_01225
