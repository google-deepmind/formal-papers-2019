module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sean Bibby, Pieter Vyncke, Joshua Zelinsky, "On the third largest prime divisor of an odd perfect
number", arXiv:1908.09420 (v3), https://arxiv.org/abs/1908.09420. Original paper copyright (c)
2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.AbundancyEulerProduct

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_1908_09420.Defs
import Papers.arxiv_1908_09420.SigmaPairs
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Basic

/-!
# Bounds on the Product of the Two Largest Prime Factors (`arXiv:1908.09420`, Section 4)

Formalization of Section 4 (*Towards an improvement of bounds on $bc$*) from Sean Bibby, Pieter
Vyncke, and Joshua Zelinsky, *On the third largest prime divisor of an odd perfect number*
(`arXiv:1908.09420v3`, `main.tex`). All results except `exists_exact_divisor_for_b_sq` are
proved under standard Lean axioms; `exists_exact_divisor_for_b_sq` additionally uses
`Nat.ten_le_card_primeFactors_of_odd_perfect` (which depends on
`Nat.nielsenOddPerfectPrimeFactorBound`).

## Main declarations

- `Papers.arxiv_1908_09420.bc_le_of_sq_exact_sq_exact`
- `Papers.arxiv_1908_09420.bc_le_of_one_exact_sq_exact`
- `Papers.arxiv_1908_09420.bc_le_of_fourth_pow_dvd`
- `Papers.arxiv_1908_09420.bc_lt_of_not_dvd_sigma`
- `Papers.arxiv_1908_09420.bc_lt_four_mul_rpow_four_ninths_or_structure`
- `Papers.arxiv_1908_09420.exists_exact_divisor_for_b_sq`
- `Papers.arxiv_1908_09420.bc_lt_four_mul_rpow_five_twelfths_or_not_coprime`

## Source correspondence

- `main.tex`, Section 4 (lines 641–738): Propositions 27–30, Theorem 31 ($bc < 4 N^{4/9}$ or
  $b^2 \parallel N$, $c \parallel N$, and $c \mid \sigma_1(b^2) \lor b \mid \sigma_1(c)$), and
  Propositions 32–33 on the component divisor $m$ with $b^2 \mid \sigma_1(m)$.

## Formalization notes

- In Proposition 32, Item 3 (`main.tex` line 716; proof line 725), the printed typo `$(N/m) = 1$`
  is formalized as the intended exact-divisor condition `TauCeti.Nat.IsExactDivisor m n`
  (i.e., $(m, N/m) = 1$). See `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1908_09420

open Finset Nat TauCeti.Nat
open scoped ArithmeticFunction.sigma TauCeti.ExactDivisor

section LocalHelpers

private lemma sigma_one_ne_zero {m : ℕ} (hm : m ≠ 0) : σ 1 m ≠ 0 :=
  (ArithmeticFunction.sigma_pos 1 m hm).ne'

private lemma prime_lt_sigma_one {p : ℕ} (hp : p.Prime) : p < σ 1 p := by
  rw [sigma_one_prime_eq hp]; omega

private lemma prime_sq_lt_sigma_one_sq {p : ℕ} (hp : p.Prime) : p ^ 2 < σ 1 (p ^ 2) := by
  rw [sigma_one_prime_sq_eq hp]; have := hp.two_le; omega

private lemma sigma_one_prime_pow_four_eq {p : ℕ} (hp : p.Prime) :
    σ 1 (p ^ 4) = p ^ 4 + p ^ 3 + p ^ 2 + p + 1 := by
  have h3 : σ 1 (p ^ 3) = p ^ 3 + p ^ 2 + p + 1 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, ArithmeticFunction.sigma_prime_pow_succ hp 2,
      sigma_one_prime_sq_eq hp]; ring
  rw [show (4 : ℕ) = 3 + 1 from rfl, ArithmeticFunction.sigma_prime_pow_succ hp 3, h3]; ring

private lemma prime_pow_four_lt_sigma_one_pow_four {p : ℕ} (hp : p.Prime) :
    p ^ 4 < σ 1 (p ^ 4) := by
  rw [sigma_one_prime_pow_four_eq hp]; have := hp.two_le; omega

private lemma two_dvd_add_one_of_odd {x : ℕ} (h : Odd x) : 2 ∣ x + 1 := by
  rcases h with ⟨k, rfl⟩; exact ⟨k + 1, by ring⟩

private lemma coprime_two_of_odd {x : ℕ} (h : Odd x) : (2 : ℕ).Coprime x :=
  prime_two.coprime_iff_not_dvd.mpr fun h2 ↦ by
    rcases h2 with ⟨k, rfl⟩; rcases h with ⟨m, hm⟩; omega

private lemma not_dvd_sigma_one_prime_self {p : ℕ} (hp : p.Prime) : ¬ p ∣ σ 1 p := by
  rw [sigma_one_prime_eq hp]
  intro hd
  exact hp.not_dvd_one ((Nat.dvd_add_right dvd_rfl).mp hd)

private lemma not_dvd_sigma_one_prime_sq_self {p : ℕ} (hp : p.Prime) : ¬ p ∣ σ 1 (p ^ 2) := by
  rw [sigma_one_prime_sq_eq hp]
  intro hd
  have h1 : p ∣ p ^ 2 + p := dvd_add (dvd_pow_self p (by decide)) dvd_rfl
  exact hp.not_dvd_one ((Nat.dvd_add_right h1).mp hd)

private lemma not_dvd_sigma_one_prime_pow_four_self {p : ℕ} (hp : p.Prime) :
    ¬ p ∣ σ 1 (p ^ 4) := by
  rw [sigma_one_prime_pow_four_eq hp]
  intro hd
  have h1 : p ∣ p ^ 4 + p ^ 3 + p ^ 2 + p :=
    dvd_add (dvd_add (dvd_add (dvd_pow_self p (by decide)) (dvd_pow_self p (by decide)))
      (dvd_pow_self p (by decide))) dvd_rfl
  exact hp.not_dvd_one ((Nat.dvd_add_right h1).mp hd)

private lemma factorization_le_one_of_not_sq_dvd {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0)
    (h : ¬ p ^ 2 ∣ m) : m.factorization p ≤ 1 := by
  by_contra! hge
  exact h ((hp.pow_dvd_iff_le_factorization hm).mpr hge)

private lemma factorization_eq_of_isExactDivisor_prime_pow {p s n : ℕ} (hp : p.Prime)
    (hs : 1 ≤ s) (hn : n ≠ 0) (h : IsExactDivisor (p ^ s) n) : n.factorization p = s :=
  (isExactDivisor_prime_pow_iff_factorization_eq hp (by omega) hn).mp h

private lemma factorization_eq_one_of_isExactDivisor_prime {p n : ℕ} (hp : p.Prime)
    (hn : n ≠ 0) (h : IsExactDivisor p n) : n.factorization p = 1 :=
  factorization_eq_of_isExactDivisor_prime_pow hp le_rfl hn (by simpa using h)

private lemma odd_perfect_prime_exponent_cases {n p : ℕ} (hp : n.Perfect) (ho : Odd n)
    (hmem : p ∈ n.primeFactors) :
    IsExactDivisor p n ∨ IsExactDivisor (p ^ 2) n ∨ p ^ 4 ∣ n := by
  obtain ⟨q, e, hq_pr, _, _, he4, hqe_ex, hrest⟩ := odd_perfect_euler_factorization hp ho
  have hn0 : n ≠ 0 := hp.2.ne'
  have hpr : p.Prime := prime_of_mem_primeFactors hmem
  by_cases hpq : p = q
  · subst hpq
    have hfac : n.factorization p = e :=
      factorization_eq_of_isExactDivisor_prime_pow hq_pr (by omega) hn0 hqe_ex
    by_cases he1 : e = 1
    · left; simpa [he1] using hqe_ex
    · right; right
      exact (hq_pr.pow_dvd_iff_le_factorization hn0).mpr (by omega)
  · obtain ⟨⟨k, hk⟩, hge2⟩ := hrest p hmem hpq
    by_cases hk1 : k = 1
    · right; left
      exact (isExactDivisor_prime_pow_iff_factorization_eq hpr (by decide) hn0).mpr (by omega)
    · right; right
      exact (hpr.pow_dvd_iff_le_factorization hn0).mpr (by omega)

private lemma not_both_exact_prime {n p q : ℕ} (hp : n.Perfect) (ho : Odd n)
    (hpr : p.Prime) (hqr : q.Prime) (hne : p ≠ q)
    (hexp : IsExactDivisor p n) (hexq : IsExactDivisor q n) : False := by
  obtain ⟨r, _, _, _, _, _, _, hrest⟩ := odd_perfect_euler_factorization hp ho
  have hn0 : n ≠ 0 := hp.2.ne'
  have hp_mem : p ∈ n.primeFactors := mem_primeFactors.mpr ⟨hpr, hexp.dvd, hn0⟩
  have hq_mem : q ∈ n.primeFactors := mem_primeFactors.mpr ⟨hqr, hexq.dvd, hn0⟩
  have hfp : n.factorization p = 1 := factorization_eq_one_of_isExactDivisor_prime hpr hn0 hexp
  have hfq : n.factorization q = 1 := factorization_eq_one_of_isExactDivisor_prime hqr hn0 hexq
  by_cases hpr_eq : p = r
  · have hqr_ne : q ≠ r := fun h ↦ hne (hpr_eq.trans h.symm)
    have := (hrest q hq_mem hqr_ne).2; omega
  · have := (hrest p hp_mem hpr_eq).2; omega

private lemma mul_pow_two_mul_sigma_dvd_two_mul {n D p₁ p₂ e₁ e₂ : ℕ} (hp : n.Perfect)
    (hD : IsExactDivisor D n) (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂)
    (h₁ : e₁ + (σ 1 D).factorization p₁ ≤ n.factorization p₁)
    (h₂ : e₂ + (σ 1 D).factorization p₂ ≤ n.factorization p₂) :
    p₁ ^ e₁ * p₂ ^ e₂ * σ 1 D ∣ 2 * n := by
  classical
  let e : ℕ → ℕ := fun p ↦ if p = p₁ then e₁ else e₂
  have hprod : (∏ p ∈ ({p₁, p₂} : Finset ℕ), p ^ e p) = p₁ ^ e₁ * p₂ ^ e₂ := by
    rw [Finset.prod_pair hne]; simp [e, hne.symm]
  rw [← hprod]
  refine prod_pow_mul_sigma_one_dvd_two_mul hp hD ?_ e ?_
  · intro p hm; simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl <;> assumption
  · intro p hm; simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl
    · simpa [e] using h₁
    · simpa [e, hne.symm] using h₂

private lemma exists_mem_dvd_of_prime_dvd_prod {q : ℕ} (hq : q.Prime) {s : Finset ℕ} {f : ℕ → ℕ}
    (hd : q ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, q ∣ f i := by
  induction s using Finset.cons_induction with
  | empty => exact absurd (by simpa using hd) hq.not_dvd_one
  | cons x t _ ih =>
    rw [prod_cons] at hd
    rcases hq.dvd_mul.mp hd with hx | ht
    · exact ⟨x, mem_cons_self x t, hx⟩
    · obtain ⟨i, hi, hqi⟩ := ih ht; exact ⟨i, mem_cons_of_mem hi, hqi⟩

private lemma cast_lt_two_mul_three_rpow_one_third_mul_rpow_five_twelfths {b c n : ℕ}
    (h : (b * c) ^ 12 < 2 ^ 12 * 3 ^ 4 * n ^ 5) :
    (b * c : ℝ) < 2 * (3 : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((5 : ℝ) / 12) := by
  have hpow : (2 * (3 : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((5 : ℝ) / 12)) ^ 12 =
      ((2 ^ 12 * 3 ^ 4 * n ^ 5 : ℕ) : ℝ) := by
    rw [mul_pow, mul_pow,
      ← Real.rpow_natCast ((3 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      show ((1 : ℝ) / 3) * (12 : ℕ) = (4 : ℕ) by norm_num, Real.rpow_natCast,
      ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg n),
      show ((5 : ℝ) / 12) * (12 : ℕ) = (5 : ℕ) by norm_num, Real.rpow_natCast]
    push_cast; ring
  have hlt : ((b * c : ℕ) : ℝ) < 2 * (3 : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((5 : ℝ) / 12) := by
    refine lt_of_pow_lt_pow_left₀ 12 (by positivity) ?_
    rw [hpow]; exact_mod_cast h
  simpa [Nat.cast_mul] using hlt

private lemma bc_lt_four_rpow_five_twelfths_of_b4_c2 {b c n : ℕ}
    (hbc : b ^ 4 * c ^ 2 < 4 * n) (hc3 : c ^ 3 < 3 * n) :
    (b * c : ℝ) < 4 * (n : ℝ) ^ ((5 : ℝ) / 12) := by
  have h12 : (b * c) ^ 12 < 4 ^ 12 * n ^ 5 := by
    have h1 : (b * c) ^ 12 = (b ^ 4 * c ^ 2) ^ 3 * (c ^ 3) ^ 2 := by ring
    have h2 : (b ^ 4 * c ^ 2) ^ 3 < (4 * n) ^ 3 := Nat.pow_lt_pow_left hbc (by decide)
    have h3 : (c ^ 3) ^ 2 < (3 * n) ^ 2 := Nat.pow_lt_pow_left hc3 (by decide)
    have h4 : (b ^ 4 * c ^ 2) ^ 3 * (c ^ 3) ^ 2 < (4 * n) ^ 3 * (3 * n) ^ 2 :=
      Nat.mul_lt_mul'' h2 h3
    have h5 : (4 * n) ^ 3 * (3 * n) ^ 2 = 576 * n ^ 5 := by ring
    have h6 : 576 * n ^ 5 ≤ 4 ^ 12 * n ^ 5 := Nat.mul_le_mul_right (n ^ 5) (by decide)
    omega
  simpa [Nat.cast_mul] using cast_lt_mul_rpow_one (X := b * c) (C := 4) (N := n) (p := 5) (q := 12)
    (by decide) h12

private lemma lt_four_rpow_four_ninths_of_lt_five_twelfths {x : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (h : x < 4 * (n : ℝ) ^ ((5 : ℝ) / 12)) :
    x < 4 * (n : ℝ) ^ ((4 : ℝ) / 9) := by
  have hrpow : (n : ℝ) ^ ((5 : ℝ) / 12) ≤ (n : ℝ) ^ ((4 : ℝ) / 9) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
  linarith

private lemma two_mul_three_rpow_one_third_lt_four : 2 * (3 : ℝ) ^ ((1 : ℝ) / 3) < 4 := by
  have hpow : (2 * (3 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 24 := by
    rw [mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
  rw [hpow]; norm_num

private lemma top_two_primes_setup {n : ℕ} (hp : n.Perfect) (ho : Odd n) :
    let b := n.secondGreatestPrimeFactor
    let c := n.greatestPrimeFactor
    b ∈ n.primeFactors ∧ c ∈ n.primeFactors ∧ b.Prime ∧ c.Prime ∧
      Odd b ∧ Odd c ∧ 0 < b ∧ 0 < c ∧ b < c ∧ b.Coprime c ∧ n ≠ 0 := by
  obtain ⟨_, h2, h3, _, hb, hc, _, h5, h6, _, _, hbc, _, _, h10⟩ :=
    top_three_primes_of_odd_perfect hp ho
  exact ⟨h2, h3, hb, hc, h5, h6, hb.pos, hc.pos, hbc, h10, hp.2.ne'⟩

private lemma bc_lt_of_sq_exact_sq_exact {n : ℕ} (hp : n.Perfect) (ho : Odd n)
    (hb : IsExactDivisor (n.secondGreatestPrimeFactor ^ 2) n)
    (hc : IsExactDivisor (n.greatestPrimeFactor ^ 2) n) :
    (n.secondGreatestPrimeFactor * n.greatestPrimeFactor : ℝ) <
      2 * (3 : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((5 : ℝ) / 12) := by
  obtain ⟨_, _, hb_pr, hc_pr, _, _, hb_pos, hc_pos, hbc, hcop_bc, hn0⟩ :=
    top_two_primes_setup hp ho
  set b := n.secondGreatestPrimeFactor; set c := n.greatestPrimeFactor
  have hfb : n.factorization b = 2 :=
    factorization_eq_of_isExactDivisor_prime_pow hb_pr (by decide) hn0 hb
  have hfc : n.factorization c = 2 :=
    factorization_eq_of_isExactDivisor_prime_pow hc_pr (by decide) hn0 hc
  have hnb_sb : ¬ b ∣ σ 1 (b ^ 2) := not_dvd_sigma_one_prime_sq_self hb_pr
  have hnc_sc : ¬ c ∣ σ 1 (c ^ 2) := not_dvd_sigma_one_prime_sq_self hc_pr
  have hsb0 : σ 1 (b ^ 2) ≠ 0 := sigma_one_ne_zero (by positivity)
  have hsc0 : σ 1 (c ^ 2) ≠ 0 := sigma_one_ne_zero (by positivity)
  have hlt_b2 : b ^ 2 < σ 1 (b ^ 2) := prime_sq_lt_sigma_one_sq hb_pr
  have hlt_c2 : c ^ 2 < σ 1 (c ^ 2) := prime_sq_lt_sigma_one_sq hc_pr
  have hc3 : c ^ 3 < 3 * n := hp.greatestPrimeFactor_cube_lt_three_mul ho
  apply cast_lt_two_mul_three_rpow_one_third_mul_rpow_five_twelfths
  by_cases hc_sb : c ∣ σ 1 (b ^ 2)
  · have hnc2_sb : ¬ c ^ 2 ∣ σ 1 (b ^ 2) := fun hd ↦ by
      rw [sigma_one_prime_sq_eq hb_pr] at hd
      have := three_mul_sq_le_sq_add_add_one_of_sq_dvd hc_pr hd
      nlinarith
    have hnb2_sc : ¬ b ^ 2 ∣ σ 1 (c ^ 2) := fun hd ↦ by
      rw [sigma_one_prime_sq_eq hc_pr] at hd
      rw [sigma_one_prime_sq_eq hb_pr] at hc_sb
      exact not_sq_dvd_sigma_two_two hb_pr hc_pr hd hc_sb
    have hcop_b2_c2 : (b ^ 2).Coprime (c ^ 2) := hcop_bc.pow 2 2
    have hDbc : IsExactDivisor (b ^ 2 * c ^ 2) n := hb.mul hc hcop_b2_c2
    have hsig_bc : σ 1 (b ^ 2 * c ^ 2) = σ 1 (b ^ 2) * σ 1 (c ^ 2) := hcop_b2_c2.sigma_one_mul
    have hdvd := mul_pow_two_mul_sigma_dvd_two_mul (D := b ^ 2 * c ^ 2)
      (e₁ := 1) (e₂ := 1) hp hDbc hb_pr hc_pr hbc.ne
      (by rw [hsig_bc, factorization_mul hsb0 hsc0, Finsupp.add_apply,
            factorization_eq_zero_of_not_dvd hnb_sb]
          have := factorization_le_one_of_not_sq_dvd hb_pr hsc0 hnb2_sc; omega)
      (by rw [hsig_bc, factorization_mul hsb0 hsc0, Finsupp.add_apply,
            factorization_eq_zero_of_not_dvd hnc_sc]
          have := factorization_le_one_of_not_sq_dvd hc_pr hsb0 hnc2_sb; omega)
    have hle := Nat.le_of_dvd (by omega) hdvd
    rw [pow_one, pow_one, hsig_bc] at hle
    have hcube : (b * c) ^ 3 < 2 * n := by
      have h1 : (b * c) ^ 3 = b * c * (b ^ 2 * c ^ 2) := by ring
      have h2 : b * c * (b ^ 2 * c ^ 2) < b * c * (σ 1 (b ^ 2) * σ 1 (c ^ 2)) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul'' hlt_b2 hlt_c2) (by positivity)
      omega
    have h12 : (b * c) ^ 12 < (2 * n) ^ 4 := by
      rw [show (b * c) ^ 12 = ((b * c) ^ 3) ^ 4 by ring]
      exact Nat.pow_lt_pow_left hcube (by decide)
    have hn1 : 1 ≤ n := hp.2
    have hn45 : n ^ 4 ≤ n ^ 5 := Nat.pow_le_pow_right hn1 (by decide)
    have hmul : (2 * n) ^ 4 = 16 * n ^ 4 := by ring
    have hbound : 16 * n ^ 4 ≤ 2 ^ 12 * 3 ^ 4 * n ^ 5 :=
      Nat.mul_le_mul (by decide) hn45
    omega
  · have hdvd := mul_pow_two_mul_sigma_dvd_two_mul (D := b ^ 2)
      (e₁ := 2) (e₂ := 2) hp hb hb_pr hc_pr hbc.ne
      (by rw [factorization_eq_zero_of_not_dvd hnb_sb]; omega)
      (by rw [factorization_eq_zero_of_not_dvd hc_sb]; omega)
    have hle := Nat.le_of_dvd (by omega) hdvd
    have hb4c2 : b ^ 4 * c ^ 2 < 2 * n := by
      have h1 : b ^ 4 * c ^ 2 = b ^ 2 * c ^ 2 * b ^ 2 := by ring
      have h2 : b ^ 2 * c ^ 2 * b ^ 2 < b ^ 2 * c ^ 2 * σ 1 (b ^ 2) :=
        Nat.mul_lt_mul_of_pos_left hlt_b2 (by positivity)
      omega
    have h1 : (b * c) ^ 12 = (b ^ 4 * c ^ 2) ^ 3 * (c ^ 3) ^ 2 := by ring
    have h2 : (b ^ 4 * c ^ 2) ^ 3 * (c ^ 3) ^ 2 < (2 * n) ^ 3 * (3 * n) ^ 2 :=
      Nat.mul_lt_mul'' (Nat.pow_lt_pow_left hb4c2 (by decide)) (Nat.pow_lt_pow_left hc3 (by decide))
    have h3 : (2 * n) ^ 3 * (3 * n) ^ 2 = 72 * n ^ 5 := by ring
    have h4 : 72 * n ^ 5 ≤ 2 ^ 12 * 3 ^ 4 * n ^ 5 := Nat.mul_le_mul_right (n ^ 5) (by decide)
    omega

private lemma bc_pow_five_lt_of_one_exact_sq_exact {n : ℕ} (hp : n.Perfect) (ho : Odd n)
    (hb : IsExactDivisor n.secondGreatestPrimeFactor n)
    (hc : IsExactDivisor (n.greatestPrimeFactor ^ 2) n) :
    (n.secondGreatestPrimeFactor * n.greatestPrimeFactor) ^ 5 < (2 * n) ^ 2 := by
  obtain ⟨_, _, hb_pr, hc_pr, hb_odd, hc_odd, hb_pos, hc_pos, hbc, hcop_bc, hn0⟩ :=
    top_two_primes_setup hp ho
  set b := n.secondGreatestPrimeFactor; set c := n.greatestPrimeFactor
  have hnc_sb : ¬ c ∣ σ 1 b := not_dvd_sigma_one_of_lt hb_pr hb_odd hc_pr hc_odd hbc
  have hnc_sc : ¬ c ∣ σ 1 (c ^ 2) := not_dvd_sigma_one_prime_sq_self hc_pr
  have hcop_b_c2 : b.Coprime (c ^ 2) := hcop_bc.pow_right 2
  set M := b * c ^ 2
  have hM_ex : IsExactDivisor M n := hb.mul hc hcop_b_c2
  set K := n / M
  have hMK : M * K = n := Nat.mul_div_cancel' hM_ex.dvd
  have hK0 : K ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hMK; exact hn0 hMK.symm
  have hsig_n : σ 1 M * σ 1 K = 2 * n := by
    rw [← hM_ex.coprime.sigma_one_mul, hMK, hp.sigma_one_eq_two_mul]
  have hcop_c_sigM : c.Coprime (σ 1 M) := by
    rw [hcop_b_c2.sigma_one_mul]
    exact (hc_pr.coprime_iff_not_dvd.mpr hnc_sb).mul_right (hc_pr.coprime_iff_not_dvd.mpr hnc_sc)
  have hc2_dvd_2n : c ^ 2 ∣ σ 1 M * σ 1 K := by
    rw [hsig_n]; exact dvd_mul_of_dvd_right hc.dvd 2
  have hc2_dvd_sigK : c ^ 2 ∣ σ 1 K := (hcop_c_sigM.pow_left 2).dvd_of_dvd_mul_left hc2_dvd_2n
  have hM1 : 1 < M := by
    have hb2 : 2 ≤ b := hb_pr.two_le
    have hc2 : 2 ≤ c := hc_pr.two_le
    have h8 : 2 * 2 ^ 2 ≤ M := Nat.mul_le_mul hb2 (Nat.pow_le_pow_left hc2 2)
    omega
  have hK_lt : K < n := by
    have : 1 * K < M * K := Nat.mul_lt_mul_of_pos_right hM1 (Nat.pos_of_ne_zero hK0)
    omega
  have hK_dvd : K ∣ n := ⟨M, by rw [mul_comm, hMK]⟩
  have hK_def : σ 1 K < 2 * K :=
    deficient_iff_sigma_one_lt_two_mul.mp
      (hp.deficient_of_mem_properDivisors (mem_properDivisors.mpr ⟨hK_dvd, hK_lt⟩))
  have hc2_lt_2K : c ^ 2 < 2 * K :=
    lt_of_le_of_lt (Nat.le_of_dvd (ArithmeticFunction.sigma_pos 1 K hK0) hc2_dvd_sigK) hK_def
  have hbc4 : b * c ^ 4 < 2 * n := calc
    b * c ^ 4 = M * c ^ 2 := by dsimp [M]; ring
    _ < M * (2 * K) := Nat.mul_lt_mul_of_pos_left hc2_lt_2K (by omega)
    _ = 2 * (M * K) := by ring
    _ = 2 * n := by rw [hMK]
  have hbc5 : (b * c) ^ 5 < (b * c ^ 4) ^ 2 := by
    have hb3_lt : b ^ 3 < c ^ 3 := Nat.pow_lt_pow_left hbc (by decide)
    calc (b * c) ^ 5 = b ^ 2 * c ^ 5 * b ^ 3 := by ring
      _ < b ^ 2 * c ^ 5 * c ^ 3 := Nat.mul_lt_mul_of_pos_left hb3_lt (by positivity)
      _ = (b * c ^ 4) ^ 2 := by ring
  exact hbc5.trans (Nat.pow_lt_pow_left hbc4 (by decide))

private lemma bc_lt_of_fourth_pow_dvd {n : ℕ} (hp : n.Perfect) (ho : Odd n)
    (h4 : n.secondGreatestPrimeFactor ^ 4 ∣ n ∨ n.greatestPrimeFactor ^ 4 ∣ n) :
    (n.secondGreatestPrimeFactor * n.greatestPrimeFactor : ℝ) < 4 * (n : ℝ) ^ ((4 : ℝ) / 9) := by
  obtain ⟨hb_mem, hc_mem, hb_pr, hc_pr, hb_odd, hc_odd, hb_pos, hc_pos, hbc, hcop_bc, hn0⟩ :=
    top_two_primes_setup hp ho
  set b := n.secondGreatestPrimeFactor; set c := n.greatestPrimeFactor
  have hn1 : 1 ≤ n := hp.2
  have hc3 : c ^ 3 < 3 * n := hp.greatestPrimeFactor_cube_lt_three_mul ho
  have hfrom_cube : (b * c) ^ 3 < 2 * n → (b * c : ℝ) < 4 * (n : ℝ) ^ ((4 : ℝ) / 9) := by
    intro hcube
    have h9 : (b * c) ^ 9 < 4 ^ 9 * n ^ 4 := by
      have h1 : (b * c) ^ 9 = ((b * c) ^ 3) ^ 3 := by ring
      have h2 : ((b * c) ^ 3) ^ 3 < (2 * n) ^ 3 := Nat.pow_lt_pow_left hcube (by decide)
      have h3 : (2 * n) ^ 3 = 8 * n ^ 3 := by ring
      have hn34 : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right hn1 (by decide)
      have h4' : 8 * n ^ 3 ≤ 4 ^ 9 * n ^ 4 := Nat.mul_le_mul (by decide) hn34
      omega
    simpa [Nat.cast_mul] using cast_lt_mul_rpow_one (X := b * c) (C := 4) (N := n) (p := 4) (q := 9)
      (by decide) h9
  have hfrom_b6c : b ^ 6 * c < 2 * n → (b * c : ℝ) < 4 * (n : ℝ) ^ ((4 : ℝ) / 9) := by
    intro hb6c
    have h18 : (b * c) ^ 18 < 4 ^ 18 * n ^ 8 := by
      have h1 : (b * c) ^ 18 = (b ^ 6 * c) ^ 3 * (c ^ 3) ^ 5 := by ring
      have h2 : (b ^ 6 * c) ^ 3 * (c ^ 3) ^ 5 < (2 * n) ^ 3 * (3 * n) ^ 5 :=
        Nat.mul_lt_mul'' (Nat.pow_lt_pow_left hb6c (by decide))
          (Nat.pow_lt_pow_left hc3 (by decide))
      have h3 : (2 * n) ^ 3 * (3 * n) ^ 5 = 1944 * n ^ 8 := by ring
      have h4' : 1944 * n ^ 8 ≤ 4 ^ 18 * n ^ 8 := Nat.mul_le_mul_right (n ^ 8) (by decide)
      omega
    have hcast := cast_lt_mul_rpow_one (X := b * c) (C := 4) (N := n) (p := 8) (q := 18)
      (by decide) h18
    push_cast at hcast
    rw [show (8 : ℝ) / 18 = (4 : ℝ) / 9 by norm_num] at hcast
    exact hcast
  rcases h4 with hb4 | hc4
  · by_cases hc2 : c ^ 2 ∣ n
    · have hb4c2 : b ^ 4 * c ^ 2 ≤ n :=
        Nat.le_of_dvd hp.2 ((hcop_bc.pow 4 2).mul_dvd_of_dvd_of_dvd hb4 hc2)
      exact lt_four_rpow_four_ninths_of_lt_five_twelfths hn1
        (bc_lt_four_rpow_five_twelfths_of_b4_c2 (by omega) hc3)
    · have hc_ex : IsExactDivisor c n :=
        (isExactDivisor_prime_iff_dvd_and_not_sq_dvd hc_pr).mpr
          ⟨dvd_of_mem_primeFactors hc_mem, hc2⟩
      have hfc : n.factorization c = 1 :=
        factorization_eq_one_of_isExactDivisor_prime hc_pr hn0 hc_ex
      have hfb_ge4 : 4 ≤ n.factorization b := (hb_pr.pow_dvd_iff_le_factorization hn0).mp hb4
      obtain ⟨q, _, _, _, _, _, _, hrest⟩ := odd_perfect_euler_factorization hp ho
      have hq_eq_c : c = q := by
        by_contra hne; have := (hrest c hc_mem hne).2; omega
      have hfb_even : Even (n.factorization b) := (hrest b hb_mem (by omega)).1
      by_cases hb6 : 6 ≤ n.factorization b
      · have hb6_dvd : b ^ 6 ∣ n := (hb_pr.pow_dvd_iff_le_factorization hn0).mpr hb6
        have hb6c_le : b ^ 6 * c ≤ n :=
          Nat.le_of_dvd hp.2 ((hcop_bc.pow_left 6).mul_dvd_of_dvd_of_dvd hb6_dvd hc_ex.dvd)
        exact hfrom_b6c (by omega)
      · have hfb4 : n.factorization b = 4 := by rcases hfb_even with ⟨k, hk⟩; omega
        have hb4_ex : IsExactDivisor (b ^ 4) n :=
          (isExactDivisor_prime_pow_iff_factorization_eq hb_pr (by decide) hn0).mpr hfb4
        have hnc_sc : ¬ c ∣ σ 1 c := not_dvd_sigma_one_prime_self hc_pr
        have hsc0 : σ 1 c ≠ 0 := sigma_one_ne_zero hc_pr.ne_zero
        have hlt_c : c < σ 1 c := prime_lt_sigma_one hc_pr
        by_cases hb_sc : b ∣ σ 1 c
        · by_cases hc_sb4 : c ∣ σ 1 (b ^ 4)
          · have hnb2_sc : ¬ b ^ 2 ∣ σ 1 c := by
              rw [sigma_one_prime_eq hc_pr]
              exact not_sq_dvd_add_one_of_dvd_sigma_pow_four hb_pr hc_pr hb_odd hc_odd hc_sb4
            have hdvd := mul_pow_two_mul_sigma_dvd_two_mul (D := c)
              (e₁ := 3) (e₂ := 1) hp hc_ex hb_pr hc_pr hbc.ne
              (by have := factorization_le_one_of_not_sq_dvd hb_pr hsc0 hnb2_sc; omega)
              (by rw [factorization_eq_zero_of_not_dvd hnc_sc]; omega)
            have hle := Nat.le_of_dvd (by omega) hdvd
            rw [pow_one] at hle
            have hb3c2 : b ^ 3 * c ^ 2 < 2 * n := by
              have h1 : b ^ 3 * c ^ 2 = b ^ 3 * c * c := by ring
              have h2 : b ^ 3 * c * c < b ^ 3 * c * σ 1 c :=
                Nat.mul_lt_mul_of_pos_left hlt_c (by positivity)
              omega
            have h9 : (b * c) ^ 9 < 4 ^ 9 * n ^ 4 := by
              have h1 : (b * c) ^ 9 = (b ^ 3 * c ^ 2) ^ 3 * c ^ 3 := by ring
              have h2 : (b ^ 3 * c ^ 2) ^ 3 * c ^ 3 < (2 * n) ^ 3 * (3 * n) :=
                Nat.mul_lt_mul'' (Nat.pow_lt_pow_left hb3c2 (by decide)) hc3
              have h3 : (2 * n) ^ 3 * (3 * n) = 24 * n ^ 4 := by ring
              have h4' : 24 * n ^ 4 ≤ 4 ^ 9 * n ^ 4 := Nat.mul_le_mul_right (n ^ 4) (by decide)
              omega
            simpa [Nat.cast_mul] using cast_lt_mul_rpow_one (X := b * c) (C := 4) (N := n)
              (p := 4) (q := 9) (by decide) h9
          · have hnb_sb4 : ¬ b ∣ σ 1 (b ^ 4) := not_dvd_sigma_one_prime_pow_four_self hb_pr
            have hdvd := mul_pow_two_mul_sigma_dvd_two_mul (D := b ^ 4)
              (e₁ := 4) (e₂ := 1) hp hb4_ex hb_pr hc_pr hbc.ne
              (by rw [factorization_eq_zero_of_not_dvd hnb_sb4]; omega)
              (by rw [factorization_eq_zero_of_not_dvd hc_sb4]; omega)
            have hle := Nat.le_of_dvd (by omega) hdvd
            rw [pow_one] at hle
            have hb6c : b ^ 6 * c < 2 * n := by
              have h1 : b ^ 6 * c < b ^ 4 * c * b ^ 4 := by
                have hb2 : 1 < b ^ 2 := by have := hb_pr.two_le; nlinarith
                calc b ^ 6 * c = b ^ 6 * c * 1 := by ring
                  _ < b ^ 6 * c * b ^ 2 := Nat.mul_lt_mul_of_pos_left hb2 (by positivity)
                  _ = b ^ 4 * c * b ^ 4 := by ring
              have h2 : b ^ 4 * c * b ^ 4 < b ^ 4 * c * σ 1 (b ^ 4) :=
                Nat.mul_lt_mul_of_pos_left (prime_pow_four_lt_sigma_one_pow_four hb_pr)
                  (by positivity)
              omega
            exact hfrom_b6c hb6c
        · have hdvd := mul_pow_two_mul_sigma_dvd_two_mul (D := c)
            (e₁ := 4) (e₂ := 1) hp hc_ex hb_pr hc_pr hbc.ne
            (by rw [factorization_eq_zero_of_not_dvd hb_sc]; omega)
            (by rw [factorization_eq_zero_of_not_dvd hnc_sc]; omega)
          have hle := Nat.le_of_dvd (by omega) hdvd
          rw [pow_one] at hle
          have hb4c2 : b ^ 4 * c ^ 2 < 2 * n := by
            have h1 : b ^ 4 * c ^ 2 = b ^ 4 * c * c := by ring
            have h2 : b ^ 4 * c * c < b ^ 4 * c * σ 1 c :=
              Nat.mul_lt_mul_of_pos_left hlt_c (by positivity)
            omega
          exact lt_four_rpow_four_ninths_of_lt_five_twelfths hn1
            (bc_lt_four_rpow_five_twelfths_of_b4_c2 (by omega) hc3)
  · by_cases hb2 : b ^ 2 ∣ n
    · have hb2c4 : b ^ 2 * c ^ 4 ≤ n :=
        Nat.le_of_dvd hp.2 ((hcop_bc.pow 2 4).mul_dvd_of_dvd_of_dvd hb2 hc4)
      have hcube : (b * c) ^ 3 < 2 * n := by
        have h1 : (b * c) ^ 3 < b ^ 2 * c ^ 4 := by
          calc (b * c) ^ 3 = b ^ 2 * c ^ 3 * b := by ring
            _ < b ^ 2 * c ^ 3 * c := Nat.mul_lt_mul_of_pos_left hbc (by positivity)
            _ = b ^ 2 * c ^ 4 := by ring
        omega
      exact hfrom_cube hcube
    · have hb_ex : IsExactDivisor b n :=
        (isExactDivisor_prime_iff_dvd_and_not_sq_dvd hb_pr).mpr
          ⟨dvd_of_mem_primeFactors hb_mem, hb2⟩
      have hfb : n.factorization b = 1 :=
        factorization_eq_one_of_isExactDivisor_prime hb_pr hn0 hb_ex
      have hfc_ge4 : 4 ≤ n.factorization c := (hc_pr.pow_dvd_iff_le_factorization hn0).mp hc4
      have hnb_sb : ¬ b ∣ σ 1 b := not_dvd_sigma_one_prime_self hb_pr
      have hnc_sb : ¬ c ∣ σ 1 b := not_dvd_sigma_one_of_lt hb_pr hb_odd hc_pr hc_odd hbc
      have hdvd := mul_pow_two_mul_sigma_dvd_two_mul (D := b)
        (e₁ := 1) (e₂ := 4) hp hb_ex hb_pr hc_pr hbc.ne
        (by rw [factorization_eq_zero_of_not_dvd hnb_sb]; omega)
        (by rw [factorization_eq_zero_of_not_dvd hnc_sb]; omega)
      have hle := Nat.le_of_dvd (by omega) hdvd
      rw [pow_one] at hle
      have hcube : (b * c) ^ 3 < 2 * n := by
        have h1 : (b * c) ^ 3 < b * c ^ 4 * b := by
          calc (b * c) ^ 3 = b ^ 2 * c ^ 3 * b := by ring
            _ < b ^ 2 * c ^ 3 * c := Nat.mul_lt_mul_of_pos_left hbc (by positivity)
            _ = b * c ^ 4 * b := by ring
        have h2 : b * c ^ 4 * b < b * c ^ 4 * σ 1 b :=
          Nat.mul_lt_mul_of_pos_left (prime_lt_sigma_one hb_pr) (by positivity)
        omega
      exact hfrom_cube hcube

end LocalHelpers

section BcBounds

/-- If $b^2 \parallel n$ and $c^2 \parallel n$ where $b < c$ are the two largest prime factors
of an odd perfect number $n$, then $b c \le 2 \cdot 3^{1/3} n^{5/12}$. -/
theorem bc_le_of_sq_exact_sq_exact {n : ℕ} (hp : n.Perfect) (ho : Odd n)
    (hb : IsExactDivisor (n.secondGreatestPrimeFactor ^ 2) n)
    (hc : IsExactDivisor (n.greatestPrimeFactor ^ 2) n) :
    (n.secondGreatestPrimeFactor * n.greatestPrimeFactor : ℝ) ≤
      2 * (3 : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((5 : ℝ) / 12) :=
  (bc_lt_of_sq_exact_sq_exact hp ho hb hc).le

/-- If $b \parallel n$ and $c^2 \parallel n$, then $b c \le (2n)^{2/5}$. -/
theorem bc_le_of_one_exact_sq_exact {n : ℕ} (hp : n.Perfect) (ho : Odd n)
    (hb : IsExactDivisor n.secondGreatestPrimeFactor n)
    (hc : IsExactDivisor (n.greatestPrimeFactor ^ 2) n) :
    (n.secondGreatestPrimeFactor * n.greatestPrimeFactor : ℝ) ≤ (2 * (n : ℝ)) ^ ((2 : ℝ) / 5) := by
  have h5 := bc_pow_five_lt_of_one_exact_sq_exact hp ho hb hc
  have hlt := cast_lt_rpow_one (X := n.secondGreatestPrimeFactor * n.greatestPrimeFactor)
    (N := 2 * n) (p := 2) (q := 5) (by decide) h5
  have hlt' : (n.secondGreatestPrimeFactor * n.greatestPrimeFactor : ℝ) <
      (2 * (n : ℝ)) ^ ((2 : ℝ) / 5) := by simpa [Nat.cast_mul] using hlt
  exact hlt'.le

/-- If $b^4 \mid n$ or $c^4 \mid n$, then $b c \le 4 n^{4/9}$. -/
theorem bc_le_of_fourth_pow_dvd {n : ℕ} (hp : n.Perfect) (ho : Odd n)
    (h4 : n.secondGreatestPrimeFactor ^ 4 ∣ n ∨ n.greatestPrimeFactor ^ 4 ∣ n) :
    (n.secondGreatestPrimeFactor * n.greatestPrimeFactor : ℝ) ≤ 4 * (n : ℝ) ^ ((4 : ℝ) / 9) :=
  (bc_lt_of_fourth_pow_dvd hp ho h4).le

/-- If $c \nmid \sigma_1(b^2)$ and $b \nmid \sigma_1(c)$, then $b c < 4 n^{5/12}$. -/
theorem bc_lt_of_not_dvd_sigma {n : ℕ} (hp : n.Perfect) (ho : Odd n)
    (hcb : ¬ n.greatestPrimeFactor ∣ σ 1 (n.secondGreatestPrimeFactor ^ 2))
    (hbc_nd : ¬ n.secondGreatestPrimeFactor ∣ σ 1 n.greatestPrimeFactor) :
    (n.secondGreatestPrimeFactor * n.greatestPrimeFactor : ℝ) < 4 * (n : ℝ) ^ ((5 : ℝ) / 12) := by
  obtain ⟨hb_mem, hc_mem, hb_pr, hc_pr, hb_odd, hc_odd, hb_pos, hc_pos, hbc, hcop_bc, hn0⟩ :=
    top_two_primes_setup hp ho
  set b := n.secondGreatestPrimeFactor; set c := n.greatestPrimeFactor
  have hn1 : 1 ≤ n := hp.2
  have hc3 : c ^ 3 < 3 * n := hp.greatestPrimeFactor_cube_lt_three_mul ho
  have hfrom_cube : (b * c) ^ 3 < 2 * n → (b * c : ℝ) < 4 * (n : ℝ) ^ ((5 : ℝ) / 12) := by
    intro hcube
    have h12 : (b * c) ^ 12 < 4 ^ 12 * n ^ 5 := by
      have h1 : (b * c) ^ 12 = ((b * c) ^ 3) ^ 4 := by ring
      have h2 : ((b * c) ^ 3) ^ 4 < (2 * n) ^ 4 := Nat.pow_lt_pow_left hcube (by decide)
      have h3 : (2 * n) ^ 4 = 16 * n ^ 4 := by ring
      have hn45 : n ^ 4 ≤ n ^ 5 := Nat.pow_le_pow_right hn1 (by decide)
      have h4' : 16 * n ^ 4 ≤ 4 ^ 12 * n ^ 5 := Nat.mul_le_mul (by decide) hn45
      omega
    simpa [Nat.cast_mul] using cast_lt_mul_rpow_one (X := b * c) (C := 4) (N := n)
      (p := 5) (q := 12) (by decide) h12
  rcases odd_perfect_prime_exponent_cases hp ho hc_mem with hc1 | hc2 | hc4
  · rcases odd_perfect_prime_exponent_cases hp ho hb_mem with hb1 | hb2 | hb4
    · exact absurd hb1 fun hb1 ↦ not_both_exact_prime hp ho hb_pr hc_pr hbc.ne hb1 hc1
    · have hfb : n.factorization b = 2 :=
        factorization_eq_of_isExactDivisor_prime_pow hb_pr (by decide) hn0 hb2
      have hfc : n.factorization c = 1 := factorization_eq_one_of_isExactDivisor_prime hc_pr hn0 hc1
      have hnb_sb : ¬ b ∣ σ 1 (b ^ 2) := not_dvd_sigma_one_prime_sq_self hb_pr
      have hnc_sc : ¬ c ∣ σ 1 c := not_dvd_sigma_one_prime_self hc_pr
      have hsb0 : σ 1 (b ^ 2) ≠ 0 := sigma_one_ne_zero (by positivity)
      have hsc0 : σ 1 c ≠ 0 := sigma_one_ne_zero hc_pr.ne_zero
      have hcop_b2_c : (b ^ 2).Coprime c := hcop_bc.pow_left 2
      have hDbc : IsExactDivisor (b ^ 2 * c) n := hb2.mul hc1 hcop_b2_c
      have hsig_bc : σ 1 (b ^ 2 * c) = σ 1 (b ^ 2) * σ 1 c := hcop_b2_c.sigma_one_mul
      have hdvd := mul_pow_two_mul_sigma_dvd_two_mul (D := b ^ 2 * c)
        (e₁ := 2) (e₂ := 1) hp hDbc hb_pr hc_pr hbc.ne
        (by rw [hsig_bc, factorization_mul hsb0 hsc0, Finsupp.add_apply,
              factorization_eq_zero_of_not_dvd hnb_sb,
              factorization_eq_zero_of_not_dvd hbc_nd]; omega)
        (by rw [hsig_bc, factorization_mul hsb0 hsc0, Finsupp.add_apply,
              factorization_eq_zero_of_not_dvd hcb,
              factorization_eq_zero_of_not_dvd hnc_sc]; omega)
      have hle := Nat.le_of_dvd (by omega) hdvd
      rw [pow_one, hsig_bc] at hle
      have hb4c2 : b ^ 4 * c ^ 2 < 2 * n := by
        have h1 : b ^ 4 * c ^ 2 = b ^ 2 * c * (b ^ 2 * c) := by ring
        have h2 : b ^ 2 * c * (b ^ 2 * c) < b ^ 2 * c * (σ 1 (b ^ 2) * σ 1 c) :=
          Nat.mul_lt_mul_of_pos_left
            (Nat.mul_lt_mul'' (prime_sq_lt_sigma_one_sq hb_pr) (prime_lt_sigma_one hc_pr))
            (by positivity)
        omega
      exact bc_lt_four_rpow_five_twelfths_of_b4_c2 (by omega) hc3
    · have hfb4 : 4 ≤ n.factorization b := (hb_pr.pow_dvd_iff_le_factorization hn0).mp hb4
      have hfc : n.factorization c = 1 := factorization_eq_one_of_isExactDivisor_prime hc_pr hn0 hc1
      have hnc_sc : ¬ c ∣ σ 1 c := not_dvd_sigma_one_prime_self hc_pr
      have hdvd := mul_pow_two_mul_sigma_dvd_two_mul (D := c)
        (e₁ := 4) (e₂ := 1) hp hc1 hb_pr hc_pr hbc.ne
        (by rw [factorization_eq_zero_of_not_dvd hbc_nd]; omega)
        (by rw [factorization_eq_zero_of_not_dvd hnc_sc]; omega)
      have hle := Nat.le_of_dvd (by omega) hdvd
      rw [pow_one] at hle
      have hb4c2 : b ^ 4 * c ^ 2 < 2 * n := by
        have h1 : b ^ 4 * c ^ 2 = b ^ 4 * c * c := by ring
        have h2 : b ^ 4 * c * c < b ^ 4 * c * σ 1 c :=
          Nat.mul_lt_mul_of_pos_left (prime_lt_sigma_one hc_pr) (by positivity)
        omega
      exact bc_lt_four_rpow_five_twelfths_of_b4_c2 (by omega) hc3
  · rcases odd_perfect_prime_exponent_cases hp ho hb_mem with hb1 | hb2 | hb4
    · have h5 := bc_pow_five_lt_of_one_exact_sq_exact hp ho hb1 hc2
      have h60 : (b * c) ^ 60 < 4 ^ 60 * n ^ 25 := by
        have h1 : (b * c) ^ 60 = ((b * c) ^ 5) ^ 12 := by ring
        have h2 : ((b * c) ^ 5) ^ 12 < ((2 * n) ^ 2) ^ 12 := Nat.pow_lt_pow_left h5 (by decide)
        have h3 : ((2 * n) ^ 2) ^ 12 = 4 ^ 12 * n ^ 24 := by ring
        have hn24 : n ^ 24 ≤ n ^ 25 := Nat.pow_le_pow_right hn1 (by decide)
        have h4' : 4 ^ 12 * n ^ 24 ≤ 4 ^ 60 * n ^ 25 := Nat.mul_le_mul (by decide) hn24
        omega
      have hcast := cast_lt_mul_rpow_one (X := b * c) (C := 4) (N := n) (p := 25) (q := 60)
        (by decide) h60
      push_cast at hcast
      rw [show (25 : ℝ) / 60 = (5 : ℝ) / 12 by norm_num] at hcast
      exact hcast
    · have hlt := bc_lt_of_sq_exact_sq_exact hp ho hb2 hc2
      have hc_lt := two_mul_three_rpow_one_third_lt_four
      have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ ((5 : ℝ) / 12) := by positivity
      have : 2 * (3 : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((5 : ℝ) / 12) <
          4 * (n : ℝ) ^ ((5 : ℝ) / 12) := mul_lt_mul_of_pos_right hc_lt hrpow_pos
      linarith
    · have hb4c2 : b ^ 4 * c ^ 2 ≤ n :=
        Nat.le_of_dvd hp.2 ((hcop_bc.pow 4 2).mul_dvd_of_dvd_of_dvd hb4 hc2.dvd)
      exact bc_lt_four_rpow_five_twelfths_of_b4_c2 (by omega) hc3
  · by_cases hb2 : b ^ 2 ∣ n
    · have hb2c4 : b ^ 2 * c ^ 4 ≤ n :=
        Nat.le_of_dvd hp.2 ((hcop_bc.pow 2 4).mul_dvd_of_dvd_of_dvd hb2 hc4)
      have hcube : (b * c) ^ 3 < 2 * n := by
        have h1 : (b * c) ^ 3 < b ^ 2 * c ^ 4 := by
          calc (b * c) ^ 3 = b ^ 2 * c ^ 3 * b := by ring
            _ < b ^ 2 * c ^ 3 * c := Nat.mul_lt_mul_of_pos_left hbc (by positivity)
            _ = b ^ 2 * c ^ 4 := by ring
        omega
      exact hfrom_cube hcube
    · have hb_ex : IsExactDivisor b n :=
        (isExactDivisor_prime_iff_dvd_and_not_sq_dvd hb_pr).mpr
          ⟨dvd_of_mem_primeFactors hb_mem, hb2⟩
      have hfb : n.factorization b = 1 :=
        factorization_eq_one_of_isExactDivisor_prime hb_pr hn0 hb_ex
      have hfc_ge4 : 4 ≤ n.factorization c := (hc_pr.pow_dvd_iff_le_factorization hn0).mp hc4
      have hnb_sb : ¬ b ∣ σ 1 b := not_dvd_sigma_one_prime_self hb_pr
      have hnc_sb : ¬ c ∣ σ 1 b := not_dvd_sigma_one_of_lt hb_pr hb_odd hc_pr hc_odd hbc
      have hdvd := mul_pow_two_mul_sigma_dvd_two_mul (D := b)
        (e₁ := 1) (e₂ := 4) hp hb_ex hb_pr hc_pr hbc.ne
        (by rw [factorization_eq_zero_of_not_dvd hnb_sb]; omega)
        (by rw [factorization_eq_zero_of_not_dvd hnc_sb]; omega)
      have hle := Nat.le_of_dvd (by omega) hdvd
      rw [pow_one] at hle
      have hcube : (b * c) ^ 3 < 2 * n := by
        have h1 : (b * c) ^ 3 < b * c ^ 4 * b := by
          calc (b * c) ^ 3 = b ^ 2 * c ^ 3 * b := by ring
            _ < b ^ 2 * c ^ 3 * c := Nat.mul_lt_mul_of_pos_left hbc (by positivity)
            _ = b * c ^ 4 * b := by ring
        have h2 : b * c ^ 4 * b < b * c ^ 4 * σ 1 b :=
          Nat.mul_lt_mul_of_pos_left (prime_lt_sigma_one hb_pr) (by positivity)
        omega
      exact hfrom_cube hcube

/-- Main dichotomy for the product $b c$ of the two largest prime factors of an odd perfect number
$n$: either $b c < 4 n^{4/9}$, or $b^2 \parallel n$, $c \parallel n$, and at least one of
$c \mid \sigma_1(b^2)$ or $b \mid \sigma_1(c)$ holds. -/
theorem bc_lt_four_mul_rpow_four_ninths_or_structure {n : ℕ} (hp : n.Perfect) (ho : Odd n) :
    (n.secondGreatestPrimeFactor * n.greatestPrimeFactor : ℝ) < 4 * (n : ℝ) ^ ((4 : ℝ) / 9) ∨
      (IsExactDivisor (n.secondGreatestPrimeFactor ^ 2) n ∧
        IsExactDivisor n.greatestPrimeFactor n ∧
        (n.greatestPrimeFactor ∣ σ 1 (n.secondGreatestPrimeFactor ^ 2) ∨
          n.secondGreatestPrimeFactor ∣ σ 1 n.greatestPrimeFactor)) := by
  obtain ⟨_, hb_mem, hc_mem, _, hb_pr, hc_pr, _, _, _, _, _, hbc, _, _, _⟩ :=
    top_three_primes_of_odd_perfect hp ho
  set b := n.secondGreatestPrimeFactor
  set c := n.greatestPrimeFactor
  have hn1 : 1 ≤ n := hp.2
  rcases odd_perfect_prime_exponent_cases hp ho hb_mem with hb1 | hb2 | hb4
  · rcases odd_perfect_prime_exponent_cases hp ho hc_mem with hc1 | hc2 | hc4
    · exact absurd hc1 fun hc1 ↦ not_both_exact_prime hp ho hb_pr hc_pr hbc.ne hb1 hc1
    · left
      have h5 := bc_pow_five_lt_of_one_exact_sq_exact hp ho hb1 hc2
      have h45 : (b * c) ^ 45 < 4 ^ 45 * n ^ 20 := by
        have h1 : (b * c) ^ 45 = ((b * c) ^ 5) ^ 9 := by ring
        have h2 : ((b * c) ^ 5) ^ 9 < ((2 * n) ^ 2) ^ 9 := Nat.pow_lt_pow_left h5 (by decide)
        have h3 : ((2 * n) ^ 2) ^ 9 = 4 ^ 9 * n ^ 18 := by ring
        have hn18 : n ^ 18 ≤ n ^ 20 := Nat.pow_le_pow_right hn1 (by decide)
        have h4' : 4 ^ 9 * n ^ 18 ≤ 4 ^ 45 * n ^ 20 := Nat.mul_le_mul (by decide) hn18
        omega
      have hcast := cast_lt_mul_rpow_one (X := b * c) (C := 4) (N := n) (p := 20) (q := 45)
        (by decide) h45
      push_cast at hcast
      rw [show (20 : ℝ) / 45 = (4 : ℝ) / 9 by norm_num] at hcast
      exact hcast
    · exact Or.inl (bc_lt_of_fourth_pow_dvd hp ho (Or.inr hc4))
  · rcases odd_perfect_prime_exponent_cases hp ho hc_mem with hc1 | hc2 | hc4
    · by_cases hdiv : c ∣ σ 1 (b ^ 2) ∨ b ∣ σ 1 c
      · exact Or.inr ⟨hb2, hc1, hdiv⟩
      · left
        push Not at hdiv
        exact lt_four_rpow_four_ninths_of_lt_five_twelfths hn1
          (bc_lt_of_not_dvd_sigma hp ho hdiv.1 hdiv.2)
    · left
      have hlt := bc_lt_of_sq_exact_sq_exact hp ho hb2 hc2
      have hc_lt := two_mul_three_rpow_one_third_lt_four
      have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ ((5 : ℝ) / 12) := by positivity
      have h512 : (b * c : ℝ) < 4 * (n : ℝ) ^ ((5 : ℝ) / 12) := by
        have := mul_lt_mul_of_pos_right hc_lt hrpow_pos; linarith
      exact lt_four_rpow_four_ninths_of_lt_five_twelfths hn1 h512
    · exact Or.inl (bc_lt_of_fourth_pow_dvd hp ho (Or.inr hc4))
  · exact Or.inl (bc_lt_of_fourth_pow_dvd hp ho (Or.inl hb4))

/-- In the configuration $b^2 \parallel n$, $c \parallel n$, $b \nmid \sigma_1(c)$, and
$c \mid \sigma_1(b^2)$, there exists an exact divisor $m \parallel n$ with at most two distinct
prime factors, coprime to $b c$, such that $b^2 \mid \sigma_1(m)$ and
$m \nmid \sigma_1(c) \sigma_1(b^2)$. -/
theorem exists_exact_divisor_for_b_sq {n : ℕ} (hp : n.Perfect) (ho : Odd n)
    (hb : IsExactDivisor (n.secondGreatestPrimeFactor ^ 2) n)
    (hc : IsExactDivisor n.greatestPrimeFactor n)
    (hnb : ¬ n.secondGreatestPrimeFactor ∣ σ 1 n.greatestPrimeFactor)
    (hcb : n.greatestPrimeFactor ∣ σ 1 (n.secondGreatestPrimeFactor ^ 2)) :
    ∃ m : ℕ, m ∣ n ∧ m.primeFactors.card ≤ 2 ∧ IsExactDivisor m n ∧
      (n.secondGreatestPrimeFactor * n.greatestPrimeFactor).Coprime m ∧
      n.secondGreatestPrimeFactor ^ 2 ∣ σ 1 m ∧
      ¬ m ∣ σ 1 n.greatestPrimeFactor * σ 1 (n.secondGreatestPrimeFactor ^ 2) := by
  obtain ⟨_, _, hb_pr, hc_pr, _, hc_odd, hb_pos, hc_pos, _, hcop_bc, hn0⟩ :=
    top_two_primes_setup hp ho
  set b := n.secondGreatestPrimeFactor; set c := n.greatestPrimeFactor
  have hnb_sb : ¬ b ∣ σ 1 (b ^ 2) := not_dvd_sigma_one_prime_sq_self hb_pr
  have hcop_b2_c : (b ^ 2).Coprime c := hcop_bc.pow_left 2
  set M := b ^ 2 * c
  have hM_ex : IsExactDivisor M n := hb.mul hc hcop_b2_c
  set K := n / M
  have hMK : M * K = n := Nat.mul_div_cancel' hM_ex.dvd
  have hM0 : M ≠ 0 := by positivity
  have hK0 : K ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hMK; exact hn0 hMK.symm
  have hsig_n : σ 1 M * σ 1 K = 2 * n := by
    rw [← hM_ex.coprime.sigma_one_mul, hMK, hp.sigma_one_eq_two_mul]
  have hcop_b_sigM : b.Coprime (σ 1 M) := by
    rw [hcop_b2_c.sigma_one_mul]
    exact (hb_pr.coprime_iff_not_dvd.mpr hnb_sb).mul_right (hb_pr.coprime_iff_not_dvd.mpr hnb)
  have hb2_dvd_sigK : b ^ 2 ∣ σ 1 K := by
    refine (hcop_b_sigM.pow_left 2).dvd_of_dvd_mul_left ?_
    rw [hsig_n]; exact dvd_mul_of_dvd_right hb.dvd 2
  have hcop_bc_K : (b * c).Coprime K := by
    have h1 := Nat.coprime_mul_iff_left.mp hM_ex.coprime
    exact Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_pow_left_iff (by decide) _ _).mp h1.1, h1.2⟩
  have hfac_n_eq : ∀ q ∈ K.primeFactors, n.factorization q = K.factorization q := by
    intro q hq
    have hq_pr : q.Prime := prime_of_mem_primeFactors hq
    have hcop_Mq : M.Coprime q :=
      Nat.Coprime.coprime_dvd_right (dvd_of_mem_primeFactors hq) hM_ex.coprime
    have hfqM : M.factorization q = 0 :=
      factorization_eq_zero_of_not_dvd fun hqM ↦
        hq_pr.not_dvd_one (hcop_Mq ▸ Nat.dvd_gcd hqM dvd_rfl)
    rw [← hMK, factorization_mul hM0 hK0, Finsupp.add_apply, hfqM, zero_add]
  have hex_m : ∃ m : ℕ, m.primeFactors.card ≤ 2 ∧ IsExactDivisor m n ∧
      (b * c).Coprime m ∧ b ^ 2 ∣ σ 1 m := by
    rw [sigma_one_eq_prod_primeFactors hK0] at hb2_dvd_sigK
    by_cases hsingle : ∃ q ∈ K.primeFactors, b ^ 2 ∣ σ 1 (q ^ K.factorization q)
    · obtain ⟨q, hq_mem, hq_dvd⟩ := hsingle
      have hq_pr : q.Prime := prime_of_mem_primeFactors hq_mem
      have he1 : 1 ≤ K.factorization q :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (support_factorization K ▸ hq_mem))
      refine ⟨q ^ K.factorization q, ?_, ?_, ?_, hq_dvd⟩
      · rw [primeFactors_prime_pow (by omega) hq_pr]; simp
      · exact (isExactDivisor_prime_pow_iff_factorization_eq hq_pr (by omega) hn0).mpr
          (hfac_n_eq q hq_mem)
      · exact Nat.Coprime.coprime_dvd_right (ordProj_dvd K q) hcop_bc_K
    · push Not at hsingle
      have hb_dvd_prod : b ∣ ∏ q ∈ K.primeFactors, σ 1 (q ^ K.factorization q) :=
        dvd_trans (dvd_pow_self b (by decide)) hb2_dvd_sigK
      obtain ⟨q₁, hq₁_mem, hq₁_dvd⟩ := exists_mem_dvd_of_prime_dvd_prod hb_pr hb_dvd_prod
      have hq₁_pr : q₁.Prime := prime_of_mem_primeFactors hq₁_mem
      have he₁ : 1 ≤ K.factorization q₁ :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (support_factorization K ▸ hq₁_mem))
      have hprod_split : (∏ q ∈ K.primeFactors, σ 1 (q ^ K.factorization q)) =
          σ 1 (q₁ ^ K.factorization q₁) *
            ∏ q ∈ K.primeFactors.erase q₁, σ 1 (q ^ K.factorization q) :=
        (Finset.mul_prod_erase K.primeFactors _ hq₁_mem).symm
      have hrest_ne0 : (∏ q ∈ K.primeFactors.erase q₁, σ 1 (q ^ K.factorization q)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun q hq ↦
          sigma_one_ne_zero (pow_ne_zero _
            (prime_of_mem_primeFactors (mem_of_mem_erase hq)).ne_zero)
      rw [hprod_split] at hb2_dvd_sigK
      have hb_dvd_rest : b ∣ ∏ q ∈ K.primeFactors.erase q₁, σ 1 (q ^ K.factorization q) := by
        simpa using pow_sub_dvd_of_dvd_mul_of_not_pow_succ_dvd (e := 2) (r := 1) hb_pr
          hb2_dvd_sigK (hsingle q₁ hq₁_mem) hrest_ne0
      obtain ⟨q₂, hq₂_er, hq₂_dvd⟩ := exists_mem_dvd_of_prime_dvd_prod hb_pr hb_dvd_rest
      have hq₂_mem : q₂ ∈ K.primeFactors := mem_of_mem_erase hq₂_er
      have hq₂_ne : q₂ ≠ q₁ := ne_of_mem_erase hq₂_er
      have hq₂_pr : q₂.Prime := prime_of_mem_primeFactors hq₂_mem
      have he₂ : 1 ≤ K.factorization q₂ :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (support_factorization K ▸ hq₂_mem))
      have hcop_q12 : (q₁ ^ K.factorization q₁).Coprime (q₂ ^ K.factorization q₂) :=
        (hq₁_pr.coprime_iff_not_dvd.mpr fun hd ↦
          hq₂_ne ((prime_dvd_prime_iff_eq hq₁_pr hq₂_pr).mp hd).symm).pow _ _
      have hex₁ : IsExactDivisor (q₁ ^ K.factorization q₁) n :=
        (isExactDivisor_prime_pow_iff_factorization_eq hq₁_pr (by omega) hn0).mpr
          (hfac_n_eq q₁ hq₁_mem)
      have hex₂ : IsExactDivisor (q₂ ^ K.factorization q₂) n :=
        (isExactDivisor_prime_pow_iff_factorization_eq hq₂_pr (by omega) hn0).mpr
          (hfac_n_eq q₂ hq₂_mem)
      refine ⟨q₁ ^ K.factorization q₁ * q₂ ^ K.factorization q₂, ?_, hex₁.mul hex₂ hcop_q12,
        ?_, ?_⟩
      · rw [primeFactors_mul (pow_ne_zero _ hq₁_pr.ne_zero) (pow_ne_zero _ hq₂_pr.ne_zero),
          primeFactors_prime_pow (by omega) hq₁_pr, primeFactors_prime_pow (by omega) hq₂_pr]
        exact (Finset.card_union_le _ _).trans (by simp)
      · exact (Nat.Coprime.coprime_dvd_right (ordProj_dvd K q₁) hcop_bc_K).mul_right
          (Nat.Coprime.coprime_dvd_right (ordProj_dvd K q₂) hcop_bc_K)
      · rw [hcop_q12.sigma_one_mul, sq]
        exact mul_dvd_mul hq₁_dvd hq₂_dvd
  obtain ⟨m, hm_card, hm_ex, hm_cop, hm_sig⟩ := hex_m
  refine ⟨m, hm_ex.dvd, hm_card, hm_ex, hm_cop, hm_sig, ?_⟩
  intro hm_dvd_sig
  have hm0 : m ≠ 0 := ne_zero_of_dvd_ne_zero hn0 hm_ex.dvd
  have hm_odd : Odd m := ho.of_dvd_nat hm_ex.dvd
  have hcop_b_m : b.Coprime m := (Nat.coprime_mul_iff_left.mp hm_cop).1
  have hcop_c_m : c.Coprime m := (Nat.coprime_mul_iff_left.mp hm_cop).2
  have hcop_M_m : M.Coprime m :=
    Nat.coprime_mul_iff_left.mpr ⟨hcop_b_m.pow_left 2, hcop_c_m⟩
  set L := M * m
  have hL_dvd : L ∣ n := hcop_M_m.mul_dvd_of_dvd_of_dvd hM_ex.dvd hm_ex.dvd
  have hsig_L : σ 1 L = σ 1 M * σ 1 m := hcop_M_m.sigma_one_mul
  have hsig_M : σ 1 M = σ 1 (b ^ 2) * σ 1 c := hcop_b2_c.sigma_one_mul
  have h2_sc : 2 ∣ σ 1 c := by
    rw [sigma_one_prime_eq hc_pr]; exact two_dvd_add_one_of_odd hc_odd
  have h2cm_dvd : 2 * c * m ∣ σ 1 c * σ 1 (b ^ 2) := by
    have hcop_2_c : (2 : ℕ).Coprime c := coprime_two_of_odd hc_odd
    have hcop_2c_m : (2 * c).Coprime m :=
      Nat.coprime_mul_iff_left.mpr ⟨coprime_two_of_odd hm_odd, hcop_c_m⟩
    exact hcop_2c_m.mul_dvd_of_dvd_of_dvd
      (hcop_2_c.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_left h2_sc _)
        (dvd_mul_of_dvd_right hcb _))
      hm_dvd_sig
  have h2L_dvd : 2 * L ∣ σ 1 L := by
    rw [hsig_L, hsig_M, mul_comm (σ 1 (b ^ 2)) (σ 1 c)]
    have heq : 2 * L = 2 * c * m * b ^ 2 := by dsimp [L, M]; ring
    rw [heq]
    exact mul_dvd_mul h2cm_dvd hm_sig
  have h2L_le : 2 * L ≤ σ 1 L :=
    Nat.le_of_dvd (ArithmeticFunction.sigma_pos 1 L (mul_ne_zero hM0 hm0)) h2L_dvd
  have hM_pf : M.primeFactors = {b, c} := by
    dsimp [M]
    rw [primeFactors_mul (by positivity) hc_pr.ne_zero,
      primeFactors_prime_pow (by decide) hb_pr, hc_pr.primeFactors]
    ext x; simp only [mem_union, mem_singleton, mem_insert]
  have hL_card : L.primeFactors.card ≤ 4 := by
    dsimp [L]
    rw [primeFactors_mul hM0 hm0, hM_pf]
    have hbc_card : ({b, c} : Finset ℕ).card ≤ 2 :=
      (card_insert_le _ _).trans (by simp)
    exact (Finset.card_union_le _ _).trans (by omega)
  have h10 := ten_le_card_primeFactors_of_odd_perfect ho hp
  have hL_lt : L < n :=
    lt_of_le_of_ne (Nat.le_of_dvd hp.2 hL_dvd) (fun hEq ↦ by rw [hEq] at hL_card; omega)
  have hdef := deficient_iff_sigma_one_lt_two_mul.mp
    (hp.deficient_of_mem_properDivisors (mem_properDivisors.mpr ⟨hL_dvd, hL_lt⟩))
  omega

/-- If $b^2 \parallel n$, $c \parallel n$, $b \nmid \sigma_1(c)$, and $m \parallel n$ satisfies
$\gcd(b c, m) = 1$ and $b^2 \mid \sigma_1(m)$, then either $b c < 4 n^{5/12}$ or
$\gcd(m, \sigma_1(c)) > 1$. -/
theorem bc_lt_four_mul_rpow_five_twelfths_or_not_coprime {n m : ℕ} (hp : n.Perfect) (ho : Odd n)
    (hb : IsExactDivisor (n.secondGreatestPrimeFactor ^ 2) n)
    (hc : IsExactDivisor n.greatestPrimeFactor n)
    (hnb : ¬ n.secondGreatestPrimeFactor ∣ σ 1 n.greatestPrimeFactor)
    (hm_ex : IsExactDivisor m n)
    (hm_cop : (n.secondGreatestPrimeFactor * n.greatestPrimeFactor).Coprime m)
    (hm_sig : n.secondGreatestPrimeFactor ^ 2 ∣ σ 1 m) :
    (n.secondGreatestPrimeFactor * n.greatestPrimeFactor : ℝ) < 4 * (n : ℝ) ^ ((5 : ℝ) / 12) ∨
      1 < Nat.gcd m (σ 1 n.greatestPrimeFactor) := by
  obtain ⟨_, _, hb_pr, hc_pr, _, _, hb_pos, hc_pos, _, hcop_bc, hn0⟩ :=
    top_two_primes_setup hp ho
  set b := n.secondGreatestPrimeFactor; set c := n.greatestPrimeFactor
  have hm0 : m ≠ 0 := ne_zero_of_dvd_ne_zero hn0 hm_ex.dvd
  have hsc_pos : 0 < σ 1 c := ArithmeticFunction.sigma_pos 1 c hc_pr.ne_zero
  by_cases hg1 : Nat.gcd m (σ 1 c) = 1
  · left
    have hcop_m_sc : m.Coprime (σ 1 c) := hg1
    have hcop_b_m : b.Coprime m := (Nat.coprime_mul_iff_left.mp hm_cop).1
    have hcop_c_m : c.Coprime m := (Nat.coprime_mul_iff_left.mp hm_cop).2
    have hcop_b2_c : (b ^ 2).Coprime c := hcop_bc.pow_left 2
    have hcop_m_b2c : m.Coprime (b ^ 2 * c) :=
      Nat.coprime_mul_iff_right.mpr ⟨hcop_b_m.symm.pow_right 2, hcop_c_m.symm⟩
    have hmb2c_dvd : m * (b ^ 2 * c) ∣ n :=
      hcop_m_b2c.mul_dvd_of_dvd_of_dvd hm_ex.dvd (hcop_b2_c.mul_dvd_of_dvd_of_dvd hb.dvd hc.dvd)
    have hsc_dvd : σ 1 c ∣ 2 * n := by
      rw [← hp.sigma_one_eq_two_mul]
      exact ⟨σ 1 (n / c), by rw [← hc.coprime.sigma_one_mul, Nat.mul_div_cancel' hc.dvd]⟩
    have hcop_b_sc : b.Coprime (σ 1 c) := hb_pr.coprime_iff_not_dvd.mpr hnb
    have hcop_c_sc : c.Coprime (σ 1 c) :=
      hc_pr.coprime_iff_not_dvd.mpr (not_dvd_sigma_one_prime_self hc_pr)
    have hcop_all : (m * (b ^ 2 * c)).Coprime (σ 1 c) :=
      Nat.coprime_mul_iff_left.mpr ⟨hcop_m_sc,
        Nat.coprime_mul_iff_left.mpr ⟨hcop_b_sc.pow_left 2, hcop_c_sc⟩⟩
    have hprod_dvd : m * (b ^ 2 * c) * σ 1 c ∣ 2 * n :=
      hcop_all.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_right hmb2c_dvd 2) hsc_dvd
    have hprod_le : m * (b ^ 2 * c) * σ 1 c ≤ 2 * n := Nat.le_of_dvd (by omega) hprod_dvd
    have hm_lt : m < n := by
      refine lt_of_le_of_ne (Nat.le_of_dvd hp.2 hm_ex.dvd) fun hEq ↦ ?_
      exact hb_pr.not_dvd_one (hcop_b_m ▸ Nat.dvd_gcd dvd_rfl (hEq ▸ dvd_trans
        (dvd_pow_self b (by decide)) hb.dvd))
    have hm_def : σ 1 m < 2 * m :=
      deficient_iff_sigma_one_lt_two_mul.mp
        (hp.deficient_of_mem_properDivisors (mem_properDivisors.mpr ⟨hm_ex.dvd, hm_lt⟩))
    have hb2_lt_2m : b ^ 2 < 2 * m :=
      lt_of_le_of_lt (Nat.le_of_dvd (ArithmeticFunction.sigma_pos 1 m hm0) hm_sig) hm_def
    have hc_lt_sc : c < σ 1 c := prime_lt_sigma_one hc_pr
    have hb4c2 : b ^ 4 * c ^ 2 < 4 * n := calc
      b ^ 4 * c ^ 2 = b ^ 2 * (b ^ 2 * c * c) := by ring
      _ < (2 * m) * (b ^ 2 * c * σ 1 c) :=
        Nat.mul_lt_mul'' hb2_lt_2m (Nat.mul_lt_mul_of_pos_left hc_lt_sc (by positivity))
      _ = 2 * (m * (b ^ 2 * c) * σ 1 c) := by ring
      _ ≤ 2 * (2 * n) := Nat.mul_le_mul_left 2 hprod_le
      _ = 4 * n := by ring
    exact bc_lt_four_rpow_five_twelfths_of_b4_c2 hb4c2 (hp.greatestPrimeFactor_cube_lt_three_mul ho)
  · right
    have hg_pos : 0 < Nat.gcd m (σ 1 c) := Nat.gcd_pos_of_pos_right m hsc_pos
    omega

end BcBounds

end Papers.arxiv_1908_09420
