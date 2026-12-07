module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sean Bibby, Pieter Vyncke, Joshua Zelinsky, "On the third largest prime divisor of an odd perfect
number", arXiv:1908.09420 (v3), https://arxiv.org/abs/1908.09420. Original paper copyright (c)
2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.NielsenOddPerfect
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.OddPrimeFactor
public import Mathlib.Algebra.Squarefree.Basic

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Basic

/-!
# Foundational Definitions and Arithmetic Helpers (`arXiv:1908.09420`)

Core definitions, canonical prime-factor orderings, exact-divisor component bridges,
$m$-type deficient-divisor bounds, and rational-exponent real power conversion lemmas for
Sean Bibby, Pieter Vyncke, and Joshua Zelinsky, *On the third largest prime divisor of an odd
perfect number* (`arXiv:1908.09420v3`, `main.tex`).

## Main declarations

- **Euler factorization (Lemma 1)**: `Papers.arxiv_1908_09420.odd_perfect_euler_factorization`.
- **Ordered prime factors**: `Papers.arxiv_1908_09420.thirdGreatestPrimeFactor`,
  `Papers.arxiv_1908_09420.nthGreatestPrimeFactor`,
  `Papers.arxiv_1908_09420.top_three_primes_of_odd_perfect`.
- **$\sigma_{m,n}$ pairs, quasisolutions, and $t_n$**: `Papers.arxiv_1908_09420.IsSigmaPair`,
  `Papers.arxiv_1908_09420.IsQuasisolution`, `Papers.arxiv_1908_09420.quasisolutionSeq`,
  `Papers.arxiv_1908_09420.SquarefreeSigmaTwoTwoConjecture`.
- **Exact-divisor components & $m$-type argument**:
  `Papers.arxiv_1908_09420.sigma_one_prime_eq`,
  `Papers.arxiv_1908_09420.sigma_one_prime_sq_eq`,
  `Papers.arxiv_1908_09420.isExactDivisor_prime_pow_iff_dvd_and_not_dvd_succ`,
  `Papers.arxiv_1908_09420.isExactDivisor_prime_iff_dvd_and_not_sq_dvd`,
  `Papers.arxiv_1908_09420.sigma_one_two_components_mul_eq`,
  `Papers.arxiv_1908_09420.sigma_one_three_components_mul_eq`,
  `Papers.arxiv_1908_09420.exists_component_dvd_sigma_of_exact_properDivisor`,
  `Papers.arxiv_1908_09420.two_mul_mul_lt_three_mul_of_exact_properDivisor`,
  `Papers.arxiv_1908_09420.mul_lt_two_mul_of_exact_properDivisor`,
  `Papers.arxiv_1908_09420.not_dvd_sigma_one_of_lt`,
  `Papers.arxiv_1908_09420.not_mul_dvd_sigma_one_sq_of_lt_of_le`.
- **Real fractional-power converters**: `Papers.arxiv_1908_09420.cast_lt_rpow_one`,
  `Papers.arxiv_1908_09420.cast_lt_mul_rpow_one`, `Papers.arxiv_1908_09420.cast_lt_rpow_two`,
  `Papers.arxiv_1908_09420.cast_lt_rpow_three`, `Papers.arxiv_1908_09420.cast_le_rpow_three`,
  `Papers.arxiv_1908_09420.cast_le_mul_rpow_one`, `Papers.arxiv_1908_09420.cast_le_rpow_two`.
- **Concrete non-vacuity witnesses**:
  `Papers.arxiv_1908_09420.isSigmaPair_two_two_three_thirteen`,
  `Papers.arxiv_1908_09420.isSigmaPair_two_two_thirteen_sixtyOne`,
  `Papers.arxiv_1908_09420.exists_odd_gt_hundred_exact_sq_sq_one`.

## Source correspondence

- `main.tex`, Introduction (lines 58, 71–75, 99, 111–130, 192–194, 237–243): Lemma 1 (Euler
  factorization), notation $a = p_{k-2}, b = p_{k-1}, c = p_k$, $p^s \parallel n$, $\sigma_{m,n}$
  pairs, quasisolutions, sequence $t_n$, Conjecture 9, and small-prime non-divisibility arguments
  (lines 239 and 241).
-/

public section

namespace Papers.arxiv_1908_09420

open Finset Nat TauCeti.Nat
open scoped ArithmeticFunction.sigma TauCeti.ExactDivisor

section OrderedPrimeFactors

/-- The third-largest prime factor of a natural number $n$, returning $0$ when $\omega(n) < 3$. -/
noncomputable def thirdGreatestPrimeFactor (n : ℕ) : ℕ :=
  let s := (n.primeFactors.erase n.greatestPrimeFactor).erase n.secondGreatestPrimeFactor
  if h : s.Nonempty then s.max' h else 0

/-- Unfolding definition of `thirdGreatestPrimeFactor`. -/
theorem thirdGreatestPrimeFactor_def (n : ℕ) :
    thirdGreatestPrimeFactor n =
      let s := (n.primeFactors.erase n.greatestPrimeFactor).erase n.secondGreatestPrimeFactor
      if h : s.Nonempty then s.max' h else 0 := by rfl

/-- `thirdGreatestPrimeFactor 0 = 0`. -/
@[simp] theorem thirdGreatestPrimeFactor_zero : thirdGreatestPrimeFactor 0 = 0 := by
  simp [thirdGreatestPrimeFactor]

/-- `thirdGreatestPrimeFactor 1 = 0`. -/
@[simp] theorem thirdGreatestPrimeFactor_one : thirdGreatestPrimeFactor 1 = 0 := by
  simp [thirdGreatestPrimeFactor]

private lemma erase_two_primeFactors_nonempty {n : ℕ} (h : 3 ≤ n.primeFactors.card) :
    ((n.primeFactors.erase n.greatestPrimeFactor).erase n.secondGreatestPrimeFactor).Nonempty := by
  have hn2 : 2 ≤ n := by by_contra! hlt; interval_cases n <;> simp at h
  have h1 : n.greatestPrimeFactor ∈ n.primeFactors := greatestPrimeFactor_mem_primeFactors hn2
  have h2 : n.secondGreatestPrimeFactor ∈ n.primeFactors.erase n.greatestPrimeFactor :=
    Finset.mem_erase.mpr ⟨(secondGreatestPrimeFactor_lt_greatestPrimeFactor (by omega)).ne,
      secondGreatestPrimeFactor_mem_primeFactors (by omega)⟩
  have hc1 := Finset.card_erase_of_mem h1
  have hc2 := Finset.card_erase_of_mem h2
  exact Finset.card_pos.mp (by omega)

/-- When $\omega(n) \ge 3$, `thirdGreatestPrimeFactor n` belongs to `n.primeFactors`. -/
theorem thirdGreatestPrimeFactor_mem_primeFactors {n : ℕ} (h : 3 ≤ n.primeFactors.card) :
    thirdGreatestPrimeFactor n ∈ n.primeFactors := by
  have hne := erase_two_primeFactors_nonempty h
  rw [thirdGreatestPrimeFactor, dite_eq_left hne]
  exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.max'_mem _ hne))

/-- When $\omega(n) \ge 3$, `thirdGreatestPrimeFactor n` is prime. -/
theorem thirdGreatestPrimeFactor_prime {n : ℕ} (h : 3 ≤ n.primeFactors.card) :
    (thirdGreatestPrimeFactor n).Prime :=
  prime_of_mem_primeFactors (thirdGreatestPrimeFactor_mem_primeFactors h)

/-- When $\omega(n) \ge 3$, `thirdGreatestPrimeFactor n` divides $n$. -/
theorem thirdGreatestPrimeFactor_dvd {n : ℕ} (h : 3 ≤ n.primeFactors.card) :
    thirdGreatestPrimeFactor n ∣ n :=
  dvd_of_mem_primeFactors (thirdGreatestPrimeFactor_mem_primeFactors h)

/-- When $\omega(n) \ge 3$, `thirdGreatestPrimeFactor n < n.secondGreatestPrimeFactor`. -/
theorem thirdGreatestPrimeFactor_lt_secondGreatestPrimeFactor {n : ℕ}
    (h : 3 ≤ n.primeFactors.card) :
    thirdGreatestPrimeFactor n < n.secondGreatestPrimeFactor := by
  have hne := erase_two_primeFactors_nonempty h
  have hmem : thirdGreatestPrimeFactor n ∈
      (n.primeFactors.erase n.greatestPrimeFactor).erase n.secondGreatestPrimeFactor := by
    rw [thirdGreatestPrimeFactor, dite_eq_left hne]; exact Finset.max'_mem _ hne
  exact lt_of_le_of_ne
    (le_secondGreatestPrimeFactor_of_mem_primeFactors_of_lt
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem))
      (lt_of_le_of_ne
        (le_greatestPrimeFactor_of_mem_primeFactors
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem)))
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hmem))))
    (Finset.ne_of_mem_erase hmem)

/-- Every prime factor strictly smaller than `n.secondGreatestPrimeFactor` is at most
`thirdGreatestPrimeFactor n`. -/
theorem le_thirdGreatestPrimeFactor_of_mem_primeFactors_of_lt {n p : ℕ}
    (hp : p ∈ n.primeFactors) (hlt : p < n.secondGreatestPrimeFactor) :
    p ≤ thirdGreatestPrimeFactor n := by
  have hcard2 : 2 ≤ n.primeFactors.card := by
    by_contra! hlt2
    have hsec : n.secondGreatestPrimeFactor = 0 := by
      rw [Nat.secondGreatestPrimeFactor_def, dite_eq_right]
      intro hne
      obtain ⟨x, hx⟩ := hne
      have hx_mem : x ∈ n.primeFactors := Finset.mem_of_mem_erase hx
      have hgt_mem : n.greatestPrimeFactor ∈ n.primeFactors :=
        greatestPrimeFactor_mem_primeFactors (by
          by_contra! hn1; interval_cases n <;> simp at hx_mem)
      have hcard_ge : 2 ≤ n.primeFactors.card :=
        Finset.one_lt_card.mpr ⟨x, hx_mem, n.greatestPrimeFactor, hgt_mem,
          Finset.ne_of_mem_erase hx⟩
      omega
    omega
  have hlt_top : p < n.greatestPrimeFactor :=
    hlt.trans (secondGreatestPrimeFactor_lt_greatestPrimeFactor hcard2)
  have hmem : p ∈ (n.primeFactors.erase n.greatestPrimeFactor).erase n.secondGreatestPrimeFactor :=
    Finset.mem_erase.mpr ⟨hlt.ne, Finset.mem_erase.mpr ⟨hlt_top.ne, hp⟩⟩
  have hne : ((n.primeFactors.erase n.greatestPrimeFactor).erase
      n.secondGreatestPrimeFactor).Nonempty := ⟨p, hmem⟩
  rw [thirdGreatestPrimeFactor, dite_eq_left hne]
  exact Finset.le_max' _ p hmem

private lemma exists_orderEmbOfFin_eq {n k p : ℕ} (hk : n.primeFactors.card = k)
    (hp : p ∈ n.primeFactors) : ∃ j : Fin k, n.primeFactors.orderEmbOfFin hk j = p := by
  have : p ∈ Set.range (n.primeFactors.orderEmbOfFin hk) := by
    rw [Finset.range_orderEmbOfFin]; exact hp
  exact this

/-- The third-from-last element (`i.1 + 3 = k`) of `n.primeFactors.orderEmbOfFin` equals
`thirdGreatestPrimeFactor n`. -/
theorem orderEmbOfFin_primeFactors_of_add_three_eq {n k : ℕ} (hk : n.primeFactors.card = k)
    (i : Fin k) (hi : i.1 + 3 = k) :
    n.primeFactors.orderEmbOfFin hk i = thirdGreatestPrimeFactor n := by
  have hcard3 : 3 ≤ n.primeFactors.card := by omega
  let i_sec : Fin k := ⟨i.1 + 1, by omega⟩
  have hsec_eq : n.primeFactors.orderEmbOfFin hk i_sec = n.secondGreatestPrimeFactor :=
    orderEmbOfFin_primeFactors_of_add_two_eq hk i_sec (by simp [i_sec]; omega)
  have hlt_sec : n.primeFactors.orderEmbOfFin hk i < n.secondGreatestPrimeFactor :=
    hsec_eq ▸ (n.primeFactors.orderEmbOfFin hk).strictMono
      (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
  have hle1 := le_thirdGreatestPrimeFactor_of_mem_primeFactors_of_lt
    (Finset.orderEmbOfFin_mem n.primeFactors hk i) hlt_sec
  obtain ⟨j, hj⟩ :=
    exists_orderEmbOfFin_eq hk (thirdGreatestPrimeFactor_mem_primeFactors hcard3)
  have hj_lt : j < i_sec := by
    by_contra! hge
    have h1 := (n.primeFactors.orderEmbOfFin hk).monotone hge
    rw [hsec_eq, hj] at h1
    exact (thirdGreatestPrimeFactor_lt_secondGreatestPrimeFactor hcard3).not_ge h1
  have hji : j ≤ i := Fin.le_def.mpr (by have : j.1 < i.1 + 1 := hj_lt; omega)
  exact le_antisymm hle1 (hj ▸ (n.primeFactors.orderEmbOfFin hk).monotone hji)

/-- The $(i+1)$-st largest prime factor $p_{k-i}$ of $n$ for $0 \le i < \omega(n)$, returning
$0$ when $\omega(n) \le i$. -/
noncomputable def nthGreatestPrimeFactor (n i : ℕ) : ℕ :=
  if hi : i < n.primeFactors.card then
    n.primeFactors.orderEmbOfFin rfl ⟨n.primeFactors.card - 1 - i, by omega⟩
  else 0

/-- Unfolding definition of `nthGreatestPrimeFactor`. -/
theorem nthGreatestPrimeFactor_def (n i : ℕ) :
    nthGreatestPrimeFactor n i =
      if hi : i < n.primeFactors.card then
        n.primeFactors.orderEmbOfFin rfl ⟨n.primeFactors.card - 1 - i, by omega⟩
      else 0 := by rfl

/-- Evaluation of `nthGreatestPrimeFactor` inside the valid index range
`i < n.primeFactors.card`. -/
theorem nthGreatestPrimeFactor_of_lt {n i : ℕ} (hi : i < n.primeFactors.card) :
    nthGreatestPrimeFactor n i =
      n.primeFactors.orderEmbOfFin rfl ⟨n.primeFactors.card - 1 - i, by omega⟩ := by
  rw [nthGreatestPrimeFactor, dite_eq_left hi]

/-- Out-of-range `nthGreatestPrimeFactor` defaults to `0`. -/
theorem nthGreatestPrimeFactor_of_ge {n i : ℕ} (hi : n.primeFactors.card ≤ i) :
    nthGreatestPrimeFactor n i = 0 := by
  rw [nthGreatestPrimeFactor, dite_eq_right (not_lt.mpr hi)]

/-- At $i = 0$, `nthGreatestPrimeFactor n 0` equals `n.greatestPrimeFactor`. -/
theorem nthGreatestPrimeFactor_zero {n : ℕ} (h : 1 ≤ n.primeFactors.card) :
    nthGreatestPrimeFactor n 0 = n.greatestPrimeFactor := by
  rw [nthGreatestPrimeFactor_of_lt (by omega)]
  exact orderEmbOfFin_primeFactors_of_add_one_eq rfl _ (by dsimp; omega)

/-- At $i = 1$, `nthGreatestPrimeFactor n 1` equals `n.secondGreatestPrimeFactor`. -/
theorem nthGreatestPrimeFactor_one {n : ℕ} (h : 2 ≤ n.primeFactors.card) :
    nthGreatestPrimeFactor n 1 = n.secondGreatestPrimeFactor := by
  rw [nthGreatestPrimeFactor_of_lt (by omega)]
  exact orderEmbOfFin_primeFactors_of_add_two_eq rfl _ (by dsimp; omega)

/-- At $i = 2$, `nthGreatestPrimeFactor n 2` equals `thirdGreatestPrimeFactor n`. -/
theorem nthGreatestPrimeFactor_two {n : ℕ} (h : 3 ≤ n.primeFactors.card) :
    nthGreatestPrimeFactor n 2 = thirdGreatestPrimeFactor n := by
  rw [nthGreatestPrimeFactor_of_lt (by omega)]
  exact orderEmbOfFin_primeFactors_of_add_three_eq rfl _ (by dsimp; omega)

/-- At $i = \omega(n) - 1$, `nthGreatestPrimeFactor` equals `n.minFac`. -/
theorem nthGreatestPrimeFactor_card_sub_one {n : ℕ} (h : 1 ≤ n.primeFactors.card) :
    nthGreatestPrimeFactor n (n.primeFactors.card - 1) = n.minFac := by
  rw [nthGreatestPrimeFactor_of_lt (by omega)]
  have hidx : (⟨n.primeFactors.card - 1 - (n.primeFactors.card - 1), by omega⟩ :
      Fin n.primeFactors.card) = ⟨0, h⟩ := by ext; simp
  rw [hidx]
  exact orderEmbOfFin_primeFactors_zero rfl h

/-- For $i < \omega(n)$, `nthGreatestPrimeFactor n i` belongs to `n.primeFactors`. -/
theorem nthGreatestPrimeFactor_mem_primeFactors {n i : ℕ} (hi : i < n.primeFactors.card) :
    nthGreatestPrimeFactor n i ∈ n.primeFactors := by
  rw [nthGreatestPrimeFactor_of_lt hi]
  exact Finset.orderEmbOfFin_mem n.primeFactors rfl _

/-- For $i < \omega(n)$, `nthGreatestPrimeFactor n i` is prime. -/
theorem nthGreatestPrimeFactor_prime {n i : ℕ} (hi : i < n.primeFactors.card) :
    (nthGreatestPrimeFactor n i).Prime :=
  prime_of_mem_primeFactors (nthGreatestPrimeFactor_mem_primeFactors hi)

/-- Strict antitonicity: if $i < j < \omega(n)$, then
`nthGreatestPrimeFactor n j < nthGreatestPrimeFactor n i`. -/
theorem nthGreatestPrimeFactor_strictAnti {n i j : ℕ} (hij : i < j)
    (hj : j < n.primeFactors.card) :
    nthGreatestPrimeFactor n j < nthGreatestPrimeFactor n i := by
  rw [nthGreatestPrimeFactor_of_lt (hij.trans hj), nthGreatestPrimeFactor_of_lt hj]
  exact (n.primeFactors.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))

/-- Bundled structural properties of the top three prime factors
$a = p_{k-2} < b = p_{k-1} < c = p_k$ of an odd perfect number $n$. -/
theorem top_three_primes_of_odd_perfect {n : ℕ} (hp : n.Perfect) (ho : Odd n) :
    let a := thirdGreatestPrimeFactor n
    let b := n.secondGreatestPrimeFactor
    let c := n.greatestPrimeFactor
    a ∈ n.primeFactors ∧ b ∈ n.primeFactors ∧ c ∈ n.primeFactors ∧
      a.Prime ∧ b.Prime ∧ c.Prime ∧
      Odd a ∧ Odd b ∧ Odd c ∧
      3 ≤ a ∧ a < b ∧ b < c ∧
      a.Coprime b ∧ a.Coprime c ∧ b.Coprime c := by
  have h3 := three_le_card_primeFactors_of_odd_of_two_le_abundancyIndex ho
    hp.abundancyIndex_eq_two.ge
  set a := thirdGreatestPrimeFactor n
  set b := n.secondGreatestPrimeFactor
  set c := n.greatestPrimeFactor
  have ha_mem : a ∈ n.primeFactors := thirdGreatestPrimeFactor_mem_primeFactors h3
  have hb_mem : b ∈ n.primeFactors := secondGreatestPrimeFactor_mem_primeFactors (by omega)
  have hc_mem : c ∈ n.primeFactors :=
    greatestPrimeFactor_mem_primeFactors hp.primitiveNonDeficient.two_le
  have ha_pr : a.Prime := prime_of_mem_primeFactors ha_mem
  have hb_pr : b.Prime := prime_of_mem_primeFactors hb_mem
  have hc_pr : c.Prime := prime_of_mem_primeFactors hc_mem
  obtain ⟨ha_odd, ha3⟩ := odd_and_three_le_of_odd_of_mem_primeFactors ho ha_mem
  have hb_odd : Odd b := (odd_and_three_le_of_odd_of_mem_primeFactors ho hb_mem).1
  have hc_odd : Odd c := (odd_and_three_le_of_odd_of_mem_primeFactors ho hc_mem).1
  have hab : a < b := thirdGreatestPrimeFactor_lt_secondGreatestPrimeFactor h3
  have hbc : b < c := secondGreatestPrimeFactor_lt_greatestPrimeFactor (by omega)
  have hcop_ab : a.Coprime b := ha_pr.coprime_iff_not_dvd.mpr fun hd ↦ by
    have := (prime_dvd_prime_iff_eq ha_pr hb_pr).mp hd; omega
  have hcop_ac : a.Coprime c := ha_pr.coprime_iff_not_dvd.mpr fun hd ↦ by
    have := (prime_dvd_prime_iff_eq ha_pr hc_pr).mp hd; omega
  have hcop_bc : b.Coprime c := hb_pr.coprime_iff_not_dvd.mpr fun hd ↦ by
    have := (prime_dvd_prime_iff_eq hb_pr hc_pr).mp hd; omega
  exact ⟨ha_mem, hb_mem, hc_mem, ha_pr, hb_pr, hc_pr, ha_odd, hb_odd, hc_odd,
    ha3, hab, hbc, hcop_ab, hcop_ac, hcop_bc⟩

end OrderedPrimeFactors

section SigmaPairsAndQuasisolutions

/-- A $\sigma_{m,n}$ pair is a pair of primes $(p, q)$ satisfying $q \mid \sigma_1(p^m)$ and
$p \mid \sigma_1(q^n)$. -/
def IsSigmaPair (m n p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ q ∣ σ 1 (p ^ m) ∧ p ∣ σ 1 (q ^ n)

/-- Unfolding characterization of `IsSigmaPair`. -/
@[simp, grind =]
theorem isSigmaPair_iff (m n p q : ℕ) :
    IsSigmaPair m n p q ↔ p.Prime ∧ q.Prime ∧ q ∣ σ 1 (p ^ m) ∧ p ∣ σ 1 (q ^ n) := Iff.rfl

/-- Symmetry of $\sigma_{m,n}$ pairs: $(p, q)$ is a $\sigma_{m,n}$ pair iff $(q, p)$ is a
$\sigma_{n,m}$ pair. -/
theorem IsSigmaPair.symm {m n p q : ℕ} (h : IsSigmaPair m n p q) : IsSigmaPair n m q p :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- Helper evaluating $\sigma_1(p) = p + 1$ for prime $p$. -/
theorem sigma_one_prime_eq {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  simpa using ArithmeticFunction.sigma_prime_pow_succ (j := 1) hp 0

/-- Helper evaluating $\sigma_1(p^2) = p^2 + p + 1$ for prime $p$. -/
theorem sigma_one_prime_sq_eq {p : ℕ} (hp : p.Prime) : σ 1 (p ^ 2) = p ^ 2 + p + 1 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, ArithmeticFunction.sigma_prime_pow_succ hp 1,
    pow_one, sigma_one_prime_eq hp]
  ring

/-- Characterization of $\sigma_{2,2}$ pairs: primes $p, q$ with $q \mid p^2 + p + 1$ and
$p \mid q^2 + q + 1$. -/
theorem isSigmaPair_two_two_iff (p q : ℕ) :
    IsSigmaPair 2 2 p q ↔ p.Prime ∧ q.Prime ∧ q ∣ p ^ 2 + p + 1 ∧ p ∣ q ^ 2 + q + 1 := by
  rw [isSigmaPair_iff]
  constructor
  · rintro ⟨hp, hq, h1, h2⟩
    rw [sigma_one_prime_sq_eq hp] at h1
    rw [sigma_one_prime_sq_eq hq] at h2
    exact ⟨hp, hq, h1, h2⟩
  · rintro ⟨hp, hq, h1, h2⟩
    rw [sigma_one_prime_sq_eq hp, sigma_one_prime_sq_eq hq]
    exact ⟨hp, hq, h1, h2⟩

/-- A quasisolution is a pair of positive integers $(p, q)$ with $p \mid q^2 + q + 1$ and
$q \mid p^2 + p + 1$. -/
def IsQuasisolution (p q : ℕ) : Prop :=
  0 < p ∧ 0 < q ∧ p ∣ q ^ 2 + q + 1 ∧ q ∣ p ^ 2 + p + 1

/-- Unfolding characterization of `IsQuasisolution`. -/
@[simp, grind =]
theorem isQuasisolution_iff (p q : ℕ) :
    IsQuasisolution p q ↔ 0 < p ∧ 0 < q ∧ p ∣ q ^ 2 + q + 1 ∧ q ∣ p ^ 2 + p + 1 := Iff.rfl

/-- Symmetry of quasisolutions. -/
theorem IsQuasisolution.symm {p q : ℕ} (h : IsQuasisolution p q) : IsQuasisolution q p :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- Every $\sigma_{2,2}$ pair is a quasisolution. -/
theorem IsSigmaPair.isQuasisolution {p q : ℕ} (h : IsSigmaPair 2 2 p q) :
    IsQuasisolution p q := by
  rw [isSigmaPair_two_two_iff] at h
  exact ⟨h.1.pos, h.2.1.pos, h.2.2.2, h.2.2.1⟩

/-- The quasisolution sequence $t_n$ ($n \ge 1$) defined by $t_1 = t_2 = 1$ and
$t_{n+2} = (t_{n+1}^2 + t_{n+1} + 1) / t_n = 5 t_{n+1} - t_n - 1$, with $t_0 = 0$. -/
def quasisolutionSeq : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | n + 3 => 5 * quasisolutionSeq (n + 2) - quasisolutionSeq (n + 1) - 1

/-- `quasisolutionSeq 0 = 0`. -/
@[simp] theorem quasisolutionSeq_zero : quasisolutionSeq 0 = 0 := by rfl

/-- `quasisolutionSeq 1 = 1`. -/
@[simp] theorem quasisolutionSeq_one : quasisolutionSeq 1 = 1 := by rfl

/-- `quasisolutionSeq 2 = 1`. -/
@[simp] theorem quasisolutionSeq_two : quasisolutionSeq 2 = 1 := by rfl

/-- `quasisolutionSeq 3 = 3`. -/
@[simp] theorem quasisolutionSeq_three : quasisolutionSeq 3 = 3 := by rfl

/-- `quasisolutionSeq 4 = 13`. -/
@[simp] theorem quasisolutionSeq_four : quasisolutionSeq 4 = 13 := by rfl

/-- `quasisolutionSeq 5 = 61`. -/
@[simp] theorem quasisolutionSeq_five : quasisolutionSeq 5 = 61 := by rfl

private lemma quasisolutionSeq_pos_and_monotone (n : ℕ) (hn : 1 ≤ n) :
    0 < quasisolutionSeq n ∧ quasisolutionSeq n ≤ quasisolutionSeq (n + 1) := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · decide
    · obtain ⟨hpos, hle⟩ := ih (by omega)
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hpos' : 0 < quasisolutionSeq (m + 1) := hpos
      have hle' : quasisolutionSeq (m + 1) ≤ quasisolutionSeq (m + 2) := hle
      have hrec : quasisolutionSeq (m + 3) =
          5 * quasisolutionSeq (m + 2) - quasisolutionSeq (m + 1) - 1 := rfl
      rw [show m + 1 + 1 + 1 = m + 3 from rfl, show m + 1 + 1 = m + 2 from rfl]
      refine ⟨by omega, by omega⟩

/-- Every term $t_n$ ($n \ge 1$) is strictly positive. -/
theorem quasisolutionSeq_pos {n : ℕ} (hn : 1 ≤ n) : 0 < quasisolutionSeq n :=
  (quasisolutionSeq_pos_and_monotone n hn).1

/-- Linear recurrence $t_{n+2} + t_n + 1 = 5 t_{n+1}$ for all $n \ge 1$. -/
theorem quasisolutionSeq_linear_rec {n : ℕ} (hn : 1 ≤ n) :
    quasisolutionSeq (n + 2) + quasisolutionSeq n + 1 = 5 * quasisolutionSeq (n + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨hpos, hle⟩ := quasisolutionSeq_pos_and_monotone (k + 1) (by omega)
  have hpos' : 0 < quasisolutionSeq (k + 1) := hpos
  have hle' : quasisolutionSeq (k + 1) ≤ quasisolutionSeq (k + 2) := hle
  have hrec : quasisolutionSeq (k + 3) =
      5 * quasisolutionSeq (k + 2) - quasisolutionSeq (k + 1) - 1 := rfl
  rw [show k + 1 + 2 = k + 3 from rfl, show k + 1 + 1 = k + 2 from rfl]
  omega

/-- Quadratic Cassini-type identity $t_n t_{n+2} = t_{n+1}^2 + t_{n+1} + 1$ for all $n \ge 1$. -/
theorem quasisolutionSeq_mul_eq {n : ℕ} (hn : 1 ≤ n) :
    quasisolutionSeq n * quasisolutionSeq (n + 2) =
      quasisolutionSeq (n + 1) ^ 2 + quasisolutionSeq (n + 1) + 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · decide
    · have ih' := ih (by omega)
      have hlin := quasisolutionSeq_linear_rec (n := k + 1) (by omega)
      have hlin_prev := quasisolutionSeq_linear_rec (n := k) (by omega)
      nlinarith

/-- Divisibility $t_n \mid t_{n+1}^2 + t_{n+1} + 1$ for all $n \ge 1$. -/
theorem quasisolutionSeq_dvd {n : ℕ} (hn : 1 ≤ n) :
    quasisolutionSeq n ∣ quasisolutionSeq (n + 1) ^ 2 + quasisolutionSeq (n + 1) + 1 :=
  ⟨quasisolutionSeq (n + 2), (quasisolutionSeq_mul_eq hn).symm⟩

/-- Exact division recurrence $t_{n+2} = (t_{n+1}^2 + t_{n+1} + 1) / t_n$ for all $n \ge 1$. -/
theorem quasisolutionSeq_succ_succ {n : ℕ} (hn : 1 ≤ n) :
    quasisolutionSeq (n + 2) =
      (quasisolutionSeq (n + 1) ^ 2 + quasisolutionSeq (n + 1) + 1) / quasisolutionSeq n := by
  rw [← quasisolutionSeq_mul_eq hn, Nat.mul_div_cancel_left _ (quasisolutionSeq_pos hn)]

/-- Every consecutive pair $(t_n, t_{n+1})$ ($n \ge 1$) is a quasisolution. -/
theorem quasisolutionSeq_isQuasisolution {n : ℕ} (hn : 1 ≤ n) :
    IsQuasisolution (quasisolutionSeq n) (quasisolutionSeq (n + 1)) := by
  refine ⟨quasisolutionSeq_pos hn, quasisolutionSeq_pos (by omega),
    quasisolutionSeq_dvd hn, ⟨5 * quasisolutionSeq n - quasisolutionSeq (n + 1) - 1, ?_⟩⟩
  have hmul := quasisolutionSeq_mul_eq hn
  have hlin := quasisolutionSeq_linear_rec hn
  have hpos1 := quasisolutionSeq_pos (n := n + 1) (by omega)
  have hsum : quasisolutionSeq n ^ 2 + quasisolutionSeq n + 1 +
      quasisolutionSeq (n + 1) ^ 2 + quasisolutionSeq (n + 1) =
      5 * quasisolutionSeq n * quasisolutionSeq (n + 1) := by nlinarith
  have hle : quasisolutionSeq (n + 1) + 1 ≤ 5 * quasisolutionSeq n := by nlinarith
  rw [Nat.sub_sub]
  zify [hle] at hsum ⊢
  linear_combination hsum

/-- Open conjecture (`arXiv:1908.09420v3`, Conjecture 9, `main.tex` lines 192–194):
if $(p, q)$ is a $\sigma_{2,2}$ pair, then $p^2 + p + 1$ and $q^2 + q + 1$ are both squarefree. -/
def SquarefreeSigmaTwoTwoConjecture : Prop :=
  ∀ p q : ℕ, IsSigmaPair 2 2 p q → Squarefree (p ^ 2 + p + 1) ∧ Squarefree (q ^ 2 + q + 1)

/-- Definition unfolding lemma for `SquarefreeSigmaTwoTwoConjecture`. -/
theorem squarefreeSigmaTwoTwoConjecture_def :
    SquarefreeSigmaTwoTwoConjecture =
      ∀ p q : ℕ, IsSigmaPair 2 2 p q → Squarefree (p ^ 2 + p + 1) ∧ Squarefree (q ^ 2 + q + 1) := by
  rfl

/-- Unfolding equivalence for `SquarefreeSigmaTwoTwoConjecture`. -/
@[simp, grind =]
theorem squarefreeSigmaTwoTwoConjecture_iff :
    SquarefreeSigmaTwoTwoConjecture ↔
      ∀ p q : ℕ, IsSigmaPair 2 2 p q → Squarefree (p ^ 2 + p + 1) ∧ Squarefree (q ^ 2 + q + 1) :=
  Iff.rfl

end SigmaPairsAndQuasisolutions

section ExactDivisorsAndComponents

/-- For a prime $p$ and $s \ge 1$, `TauCeti.Nat.IsExactDivisor (p ^ s) n` ($p^s \parallel n$) is
equivalent to $p^s \mid n \land \neg (p^{s+1} \mid n)$. -/
theorem isExactDivisor_prime_pow_iff_dvd_and_not_dvd_succ {p s n : ℕ} (hp : p.Prime)
    (hs : 1 ≤ s) :
    IsExactDivisor (p ^ s) n ↔ p ^ s ∣ n ∧ ¬ p ^ (s + 1) ∣ n := by
  rw [TauCeti.Nat.isExactDivisor_iff]
  refine and_congr_right fun hdvd ↦ ?_
  rw [Nat.coprime_pow_left_iff hs, hp.coprime_iff_not_dvd]
  refine not_congr ⟨fun hdiv ↦ ?_, fun hsucc ↦ ?_⟩
  · obtain ⟨k, hk⟩ := hdiv
    exact ⟨k, by rw [pow_succ, mul_assoc, ← hk, Nat.mul_div_cancel' hdvd]⟩
  · obtain ⟨k, hk⟩ := hsucc
    refine ⟨k, (Nat.mul_right_inj (pow_ne_zero s hp.ne_zero)).mp ?_⟩
    rw [Nat.mul_div_cancel' hdvd, hk, pow_succ, mul_assoc]

/-- For a prime $p$, `IsExactDivisor p n` ($p \parallel n$) is equivalent to
$p \mid n \land \neg (p^2 \mid n)$. -/
theorem isExactDivisor_prime_iff_dvd_and_not_sq_dvd {p n : ℕ} (hp : p.Prime) :
    IsExactDivisor p n ↔ p ∣ n ∧ ¬ p ^ 2 ∣ n := by
  simpa using isExactDivisor_prime_pow_iff_dvd_and_not_dvd_succ hp le_rfl

/-- For an odd prime $p$, $\sigma_1(p^2) = p^2 + p + 1$ is odd. -/
theorem odd_sigma_one_prime_sq {p : ℕ} (hp : p.Prime) (ho : Odd p) : Odd (σ 1 (p ^ 2)) :=
  odd_sigma_one_prime_pow_of_even hp ho (by decide)

/-- If $x < y$ are odd primes, then $y \nmid \sigma_1(x)$ (`main.tex` line 239). -/
theorem not_dvd_sigma_one_of_lt {x y : ℕ} (hx : x.Prime) (hxo : Odd x)
    (hy : y.Prime) (hyo : Odd y) (hlt : x < y) : ¬ y ∣ σ 1 x := by
  rw [sigma_one_prime_eq hx]
  intro hdvd
  obtain ⟨k, hk⟩ := hdvd
  have hk_pos : 1 ≤ k := by
    by_contra! h0; rw [Nat.le_zero.mp (by omega : k ≤ 0), mul_zero] at hk; omega
  have hy_ge : x + 2 ≤ y := by rcases hxo with ⟨a, rfl⟩; rcases hyo with ⟨b, rfl⟩; omega
  rcases eq_or_lt_of_le hk_pos with rfl | hk2
  · omega
  · have : 2 * (x + 2) ≤ k * y := Nat.mul_le_mul hk2 hy_ge
    nlinarith

/-- If $x < y \le z$ are odd primes, then $y z \nmid \sigma_1(x^2)$ (`main.tex` line 241). -/
theorem not_mul_dvd_sigma_one_sq_of_lt_of_le {x y z : ℕ} (hx : x.Prime) (hxo : Odd x)
    (hy : y.Prime) (hyo : Odd y) (hlt : x < y) (hle : y ≤ z) :
    ¬ y * z ∣ σ 1 (x ^ 2) := by
  rw [sigma_one_prime_sq_eq hx]
  intro hdvd
  have hy_ge : x + 2 ≤ y := by rcases hxo with ⟨a, rfl⟩; rcases hyo with ⟨b, rfl⟩; omega
  have hz_ge : x + 2 ≤ z := hy_ge.trans hle
  have hle_prod := Nat.le_of_dvd (by positivity) hdvd
  nlinarith

/-- If $q$ is prime and $q^2 \mid p^2 + p + 1$, then $3 q^2 \le p^2 + p + 1$
(in particular $q < p$). -/
theorem three_mul_sq_le_sq_add_add_one_of_sq_dvd {p q : ℕ} (hq : q.Prime)
    (hdvd : q ^ 2 ∣ p ^ 2 + p + 1) : 3 * q ^ 2 ≤ p ^ 2 + p + 1 := by
  obtain ⟨k, hk⟩ := hdvd
  have hk_odd : Odd k := by
    have hsum : Odd (p ^ 2 + p + 1) := by
      rcases Nat.even_or_odd p with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨2 * m ^ 2 + m, by subst hm; ring⟩
      · exact ⟨2 * m ^ 2 + 3 * m + 1, by subst hm; ring⟩
    rw [hk] at hsum; exact hsum.of_dvd_nat (dvd_mul_left k (q ^ 2))
  have hk_ne_one : k ≠ 1 := by
    rintro rfl
    rw [mul_one] at hk
    have hq2 : 2 ≤ q := hq.two_le
    have hlt1 : p < q := by nlinarith
    have hsq : (p + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hlt1 2
    nlinarith
  have hk3 : 3 ≤ k := by rcases hk_odd with ⟨m, rfl⟩; omega
  calc 3 * q ^ 2 ≤ k * q ^ 2 := Nat.mul_le_mul_right (q ^ 2) hk3
    _ = q ^ 2 * k := mul_comm _ _
    _ = p ^ 2 + p + 1 := hk.symm

/-- Two-component exact factorization of $2 N = \sigma_1(N)$: if $N$ is odd perfect and $b, c$
are distinct primes with $b^{e_b} \parallel N$ and $c^{e_c} \parallel N$ ($e_b, e_c \ge 1$), then
writing $M = N / (b^{e_b} c^{e_c})$ we have $N = b^{e_b} c^{e_c} M$, $\gcd(b c, M) = 1$, and
$\sigma_1(b^{e_b}) \sigma_1(c^{e_c}) \sigma_1(M) = 2 N$. -/
theorem sigma_one_two_components_mul_eq {n b c eb ec : ℕ} (hp : n.Perfect)
    (hb : b.Prime) (hc : c.Prime) (hbc : b ≠ c)
    (heb_pos : 1 ≤ eb) (hec_pos : 1 ≤ ec)
    (heb : IsExactDivisor (b ^ eb) n) (hec : IsExactDivisor (c ^ ec) n) :
    ∃ M : ℕ, n = b ^ eb * c ^ ec * M ∧ (b * c).Coprime M ∧
      σ 1 (b ^ eb) * σ 1 (c ^ ec) * σ 1 M = 2 * n := by
  have hcop_bc : (b ^ eb).Coprime (c ^ ec) :=
    (hb.coprime_iff_not_dvd.mpr fun hd ↦ hbc ((prime_dvd_prime_iff_eq hb hc).mp hd)).pow eb ec
  have hex_bc : IsExactDivisor (b ^ eb * c ^ ec) n := heb.mul hec hcop_bc
  refine ⟨n / (b ^ eb * c ^ ec), (Nat.mul_div_cancel' hex_bc.dvd).symm, ?_, ?_⟩
  · have hcopM := Nat.coprime_mul_iff_left.mp hex_bc.coprime
    exact Nat.coprime_mul_iff_left.mpr
      ⟨(Nat.coprime_pow_left_iff heb_pos _ _).mp hcopM.1,
       (Nat.coprime_pow_left_iff hec_pos _ _).mp hcopM.2⟩
  · have hcopM := hex_bc.coprime
    calc σ 1 (b ^ eb) * σ 1 (c ^ ec) * σ 1 (n / (b ^ eb * c ^ ec))
        = σ 1 (b ^ eb * c ^ ec) * σ 1 (n / (b ^ eb * c ^ ec)) := by rw [hcop_bc.sigma_one_mul]
      _ = σ 1 (b ^ eb * c ^ ec * (n / (b ^ eb * c ^ ec))) := hcopM.sigma_one_mul.symm
      _ = σ 1 n := by rw [Nat.mul_div_cancel' hex_bc.dvd]
      _ = 2 * n := hp.sigma_one_eq_two_mul

/-- Three-component exact factorization of $2 N = \sigma_1(N)$: if $N$ is odd perfect and
$a, b, c$ are pairwise distinct primes with $a^{e_a} \parallel N$, $b^{e_b} \parallel N$,
$c^{e_c} \parallel N$ ($e_a, e_b, e_c \ge 1$), then there exists $M$ with
$N = a^{e_a} b^{e_b} c^{e_c} M$, $\gcd(a b c, M) = 1$, and
$\sigma_1(a^{e_a}) \sigma_1(b^{e_b}) \sigma_1(c^{e_c}) \sigma_1(M) = 2 N$. -/
theorem sigma_one_three_components_mul_eq {n a b c ea eb ec : ℕ} (hp : n.Perfect)
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hea_pos : 1 ≤ ea) (heb_pos : 1 ≤ eb) (hec_pos : 1 ≤ ec)
    (hea : IsExactDivisor (a ^ ea) n) (heb : IsExactDivisor (b ^ eb) n)
    (hec : IsExactDivisor (c ^ ec) n) :
    ∃ M : ℕ, n = a ^ ea * b ^ eb * c ^ ec * M ∧ (a * b * c).Coprime M ∧
      σ 1 (a ^ ea) * σ 1 (b ^ eb) * σ 1 (c ^ ec) * σ 1 M = 2 * n := by
  have hcop_ab : (a ^ ea).Coprime (b ^ eb) :=
    (ha.coprime_iff_not_dvd.mpr fun hd ↦ hab ((prime_dvd_prime_iff_eq ha hb).mp hd)).pow ea eb
  have hcop_ac : (a ^ ea).Coprime (c ^ ec) :=
    (ha.coprime_iff_not_dvd.mpr fun hd ↦ hac ((prime_dvd_prime_iff_eq ha hc).mp hd)).pow ea ec
  have hcop_bc : (b ^ eb).Coprime (c ^ ec) :=
    (hb.coprime_iff_not_dvd.mpr fun hd ↦ hbc ((prime_dvd_prime_iff_eq hb hc).mp hd)).pow eb ec
  have hcop_ab_c : (a ^ ea * b ^ eb).Coprime (c ^ ec) :=
    Nat.coprime_mul_iff_left.mpr ⟨hcop_ac, hcop_bc⟩
  have hex_abc : IsExactDivisor (a ^ ea * b ^ eb * c ^ ec) n :=
    (hea.mul heb hcop_ab).mul hec hcop_ab_c
  refine ⟨n / (a ^ ea * b ^ eb * c ^ ec), (Nat.mul_div_cancel' hex_abc.dvd).symm, ?_, ?_⟩
  · have hcopM := hex_abc.coprime
    rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left] at hcopM
    exact Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr
      ⟨(Nat.coprime_pow_left_iff hea_pos _ _).mp hcopM.1.1,
       (Nat.coprime_pow_left_iff heb_pos _ _).mp hcopM.1.2⟩,
      (Nat.coprime_pow_left_iff hec_pos _ _).mp hcopM.2⟩
  · have hcopM := hex_abc.coprime
    calc σ 1 (a ^ ea) * σ 1 (b ^ eb) * σ 1 (c ^ ec) * σ 1 (n / (a ^ ea * b ^ eb * c ^ ec))
        = σ 1 (a ^ ea * b ^ eb) * σ 1 (c ^ ec) * σ 1 (n / (a ^ ea * b ^ eb * c ^ ec)) := by
            rw [hcop_ab.sigma_one_mul]
      _ = σ 1 (a ^ ea * b ^ eb * c ^ ec) * σ 1 (n / (a ^ ea * b ^ eb * c ^ ec)) := by
            rw [hcop_ab_c.sigma_one_mul]
      _ = σ 1 (a ^ ea * b ^ eb * c ^ ec * (n / (a ^ ea * b ^ eb * c ^ ec))) :=
            hcopM.sigma_one_mul.symm
      _ = σ 1 n := by rw [Nat.mul_div_cancel' hex_abc.dvd]
      _ = 2 * n := hp.sigma_one_eq_two_mul

/-- If $p$ is prime, $p^e \mid A \cdot B$, and $\neg (p^{r+1} \mid A)$ with $B \ne 0$, then
$p^{e - r} \mid B$. -/
theorem pow_sub_dvd_of_dvd_mul_of_not_pow_succ_dvd {p e r A B : ℕ} (hp : p.Prime)
    (hdvd : p ^ e ∣ A * B) (hnot : ¬ p ^ (r + 1) ∣ A) (hB : B ≠ 0) :
    p ^ (e - r) ∣ B := by
  rcases eq_or_ne A 0 with rfl | hA
  · exfalso; exact hnot (dvd_zero _)
  · have hfacA : A.factorization p ≤ r := by
      by_contra! hgt
      exact hnot (hp.pow_dvd_iff_le_factorization hA |>.mpr hgt)
    have hfacAB : e ≤ (A * B).factorization p := (hp.pow_dvd_iff_le_factorization
      (mul_ne_zero hA hB)).mp hdvd
    rw [factorization_mul hA hB, Finsupp.add_apply] at hfacAB
    exact hp.pow_dvd_iff_le_factorization hB |>.mpr (by omega)

/-- For any odd prime $q$ and $j \in \mathbb{N}$, $2 \sigma_1(q^j) < 3 q^j$. -/
theorem two_mul_sigma_one_prime_pow_lt_three_mul {q : ℕ} (hq : q.Prime) (hqo : Odd q) (j : ℕ) :
    2 * σ 1 (q ^ j) < 3 * q ^ j := by
  have hq3 : 3 ≤ q := by
    have : q ≠ 2 := fun h2 ↦ absurd (h2 ▸ hqo) (by decide)
    have := hq.two_le; omega
  have hgeom := mul_pred_sigma_one_prime_pow hq j
  have hq_succ : 1 ≤ q ^ (j + 1) := one_le_pow₀ hq.one_lt.le
  have hsub : 2 * ((q - 1) * σ 1 (q ^ j)) < 3 * ((q - 1) * q ^ j) := by
    rw [hgeom]
    have hpow : q ^ (j + 1) = q * q ^ j := pow_succ' q j
    have h1 : 2 * (q ^ (j + 1) - 1) < 2 * q * q ^ j := by
      have hsub1 : 2 * (q ^ (j + 1) - 1) + 2 = 2 * q ^ (j + 1) := by omega
      rw [hpow, ← mul_assoc] at hsub1
      omega
    have h2 : 2 * q * q ^ j ≤ 3 * (q - 1) * q ^ j :=
      Nat.mul_le_mul_right (q ^ j) (by omega)
    have h3 : 3 * (q - 1) * q ^ j = 3 * ((q - 1) * q ^ j) := by ring
    omega
  exact Nat.lt_of_mul_lt_mul_left (a := q - 1) (by linarith)

private lemma exists_mem_dvd_of_prime_dvd_prod {q : ℕ} (hq : q.Prime) {s : Finset ℕ} {f : ℕ → ℕ}
    (hd : q ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, q ∣ f i := by
  induction s using Finset.cons_induction with
  | empty => exact absurd (by simpa using hd) hq.not_dvd_one
  | cons a t _ ih =>
    rw [prod_cons] at hd
    rcases hq.dvd_mul.mp hd with ha | ht
    · exact ⟨a, mem_cons_self a t, ha⟩
    · obtain ⟨i, hi, hqi⟩ := ih ht; exact ⟨i, mem_cons_of_mem hi, hqi⟩

/-- The $m$-type argument (`main.tex` line 91): if $n$ is an odd perfect number and $M$ is a
proper exact divisor of $n$ with $1 < M$, then there exist a prime
$q \notin M.\mathrm{primeFactors}$ and $j \ge 1$ such that $q^j \parallel n$ and
$p \mid \sigma_1(q^j)$ for some $p \in M.\mathrm{primeFactors}$. -/
theorem exists_component_dvd_sigma_of_exact_properDivisor {n M : ℕ} (hp : n.Perfect) (ho : Odd n)
    (hM_gt : 1 < M) (hM_lt : M < n) (hM_ex : IsExactDivisor M n) :
    ∃ p ∈ M.primeFactors, ∃ q j : ℕ, q.Prime ∧ 1 ≤ j ∧ q ∉ M.primeFactors ∧
      IsExactDivisor (q ^ j) n ∧ p ∣ σ 1 (q ^ j) := by
  have hn0 : n ≠ 0 := hp.2.ne'
  have hM0 : M ≠ 0 := by omega
  have hdef : M.Deficient := hp.deficient_of_mem_properDivisors
    (mem_properDivisors.mpr ⟨hM_ex.dvd, hM_lt⟩)
  have hsig_lt : σ 1 M < 2 * M := deficient_iff_sigma_one_lt_two_mul.mp hdef
  have hM_lt_sig : M < σ 1 M := by
    rw [ArithmeticFunction.sigma_one_apply]
    have hsub : ({1, M} : Finset ℕ) ⊆ M.divisors := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact one_mem_divisors.mpr hM0
      · exact mem_divisors.mpr ⟨dvd_rfl, hM0⟩
    have hsum : ∑ x ∈ ({1, M} : Finset ℕ), x = 1 + M := by
      rw [Finset.sum_pair (by omega)]
    have hle : ∑ x ∈ ({1, M} : Finset ℕ), x ≤ ∑ x ∈ M.divisors, x :=
      Finset.sum_le_sum_of_subset (f := id) hsub
    omega
  have hnot_dvd : ¬ M ∣ σ 1 M := by
    rintro ⟨k, hk⟩
    have hk1 : M * 1 < M * k := by simpa [hk] using hM_lt_sig
    have hk2 : M * k < M * 2 := by rw [hk, mul_comm 2 M] at hsig_lt; exact hsig_lt
    have hk_gt : 1 < k := Nat.lt_of_mul_lt_mul_left hk1
    have hk_lt : k < 2 := Nat.lt_of_mul_lt_mul_left hk2
    omega
  have hex_p : ∃ p : ℕ, (σ 1 M).factorization p < M.factorization p := by
    by_contra! hall
    exact hnot_dvd ((Nat.factorization_le_iff_dvd hM0 (by omega)).mp hall)
  obtain ⟨p, hp_fac⟩ := hex_p
  have hp_mem : p ∈ M.primeFactors := by
    rw [← support_factorization, Finsupp.mem_support_iff]; omega
  have hp_pr : p.Prime := prime_of_mem_primeFactors hp_mem
  have hp_odd : Odd p := (ho.of_dvd_nat hM_ex.dvd).of_dvd_nat (dvd_of_mem_primeFactors hp_mem)
  have hp_ne_two : p ≠ 2 := fun h2 ↦ absurd (h2 ▸ hp_odd) (by decide)
  have hfac_M_n : M.factorization p = n.factorization p := by
    rcases ((TauCeti.Nat.isExactDivisor_iff_factorization hn0).mp hM_ex).2 p with h0 | heq
    · have : 0 < M.factorization p := by omega
      omega
    · exact heq
  set K := n / M
  have hMK : M * K = n := Nat.mul_div_cancel' hM_ex.dvd
  have hK0 : K ≠ 0 := by intro hK; rw [hK, mul_zero] at hMK; exact hn0 hMK.symm
  have hsig_prod : σ 1 n = σ 1 M * σ 1 K := by
    rw [← hMK, hM_ex.coprime.sigma_one_mul]
  have hsig_K0 : σ 1 K ≠ 0 := (ArithmeticFunction.sigma_pos 1 K hK0).ne'
  have hfac_2n : (σ 1 n).factorization p = n.factorization p := by
    rw [hp.sigma_one_eq_two_mul, factorization_mul (by decide : 2 ≠ 0) hn0,
      Finsupp.add_apply, prime_two.factorization, Finsupp.single_eq_of_ne hp_ne_two, zero_add]
  rw [hsig_prod, factorization_mul (by omega) hsig_K0, Finsupp.add_apply] at hfac_2n
  have hp_dvd_sigK : p ∣ σ 1 K := by
    rw [hp_pr.dvd_iff_one_le_factorization hsig_K0]; omega
  rw [sigma_one_eq_prod_primeFactors hK0] at hp_dvd_sigK
  obtain ⟨q, hq_mem, hq_dvd⟩ := exists_mem_dvd_of_prime_dvd_prod hp_pr hp_dvd_sigK
  have hq_pr : q.Prime := prime_of_mem_primeFactors hq_mem
  have hq_not_M : q ∉ M.primeFactors := fun hqM ↦
    hq_pr.not_dvd_one (hM_ex.coprime ▸
      Nat.dvd_gcd (dvd_of_mem_primeFactors hqM) (dvd_of_mem_primeFactors hq_mem))
  have hfac_M_q : M.factorization q = 0 :=
    factorization_eq_zero_of_not_dvd (fun hd ↦ hq_not_M (mem_primeFactors.mpr ⟨hq_pr, hd, hM0⟩))
  have hfac_n_q : n.factorization q = K.factorization q := by
    rw [← hMK, factorization_mul hM0 hK0, Finsupp.add_apply, hfac_M_q, zero_add]
  have hj_pos : 1 ≤ K.factorization q :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (support_factorization K ▸ hq_mem))
  refine ⟨p, hp_mem, q, K.factorization q, hq_pr, hj_pos, hq_not_M, ?_, hq_dvd⟩
  exact (isExactDivisor_prime_pow_iff_factorization_eq hq_pr (by omega) hn0).mpr hfac_n_q

/-- Quantitative $m$-type inequality with constant $3 / 2$: if $n$ is odd perfect and $M > 1$ is
a proper exact divisor of $n$ whose prime factors are all $\ge p_0$, then $2 p_0 M < 3 n$. -/
theorem two_mul_mul_lt_three_mul_of_exact_properDivisor {n M p₀ : ℕ} (hp : n.Perfect) (ho : Odd n)
    (hM_gt : 1 < M) (hM_lt : M < n) (hM_ex : IsExactDivisor M n)
    (hmin : ∀ p ∈ M.primeFactors, p₀ ≤ p) : 2 * (p₀ * M) < 3 * n := by
  obtain ⟨p, hp_mem, q, j, hq_pr, _, hq_not_M, hqj_ex, hp_dvd⟩ :=
    exists_component_dvd_sigma_of_exact_properDivisor hp ho hM_gt hM_lt hM_ex
  have hq_odd : Odd q := ho.of_dvd_nat (dvd_trans (dvd_pow_self q (by omega)) hqj_ex.dvd)
  have hp_le_sig : p ≤ σ 1 (q ^ j) :=
    Nat.le_of_dvd (ArithmeticFunction.sigma_pos 1 (q ^ j) (pow_ne_zero j hq_pr.ne_zero)) hp_dvd
  have hsig_lt : 2 * σ 1 (q ^ j) < 3 * q ^ j :=
    two_mul_sigma_one_prime_pow_lt_three_mul hq_pr hq_odd j
  have hcop_Mq : M.Coprime (q ^ j) :=
    (hq_pr.coprime_iff_not_dvd.mpr fun hd ↦ hq_not_M
      (mem_primeFactors.mpr ⟨hq_pr, hd, by omega⟩)).symm.pow_right j
  have hMq_le : M * q ^ j ≤ n :=
    Nat.le_of_dvd hp.2 (hcop_Mq.mul_dvd_of_dvd_of_dvd hM_ex.dvd hqj_ex.dvd)
  have hp₀_le : p₀ ≤ p := hmin p hp_mem
  have hM_pos : 0 < M := by omega
  calc 2 * (p₀ * M) ≤ 2 * (p * M) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right M hp₀_le)
    _ = (2 * p) * M := by ring
    _ ≤ (2 * σ 1 (q ^ j)) * M := Nat.mul_le_mul_right M (Nat.mul_le_mul_left 2 hp_le_sig)
    _ < (3 * q ^ j) * M := Nat.mul_lt_mul_of_pos_right hsig_lt hM_pos
    _ = 3 * (M * q ^ j) := by ring
    _ ≤ 3 * n := Nat.mul_le_mul_left 3 hMq_le

/-- Quantitative $m$-type inequality with constant $2$: if $n$ is odd perfect and $M > 1$ is
a proper exact divisor of $n$ whose prime factors are all $\ge p_0$, then $p_0 M < 2 n$. -/
theorem mul_lt_two_mul_of_exact_properDivisor {n M p₀ : ℕ} (hp : n.Perfect) (ho : Odd n)
    (hM_gt : 1 < M) (hM_lt : M < n) (hM_ex : IsExactDivisor M n)
    (hmin : ∀ p ∈ M.primeFactors, p₀ ≤ p) : p₀ * M < 2 * n := by
  have h := two_mul_mul_lt_three_mul_of_exact_properDivisor hp ho hM_gt hM_lt hM_ex hmin
  omega

end ExactDivisorsAndComponents

section RpowConverters

/-- Converts an exact natural-number power inequality $X^q < N^p$ ($q > 0$) into
$(X : \mathbb{R}) < (N : \mathbb{R})^{p / q}$. -/
theorem cast_lt_rpow_one {X N p q : ℕ} (hq : 0 < q) (h : X ^ q < N ^ p) :
    (X : ℝ) < (N : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hrhs_pow : ((N : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q = ((N ^ p : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N), div_mul_cancel₀ _ hq0,
      Real.rpow_natCast, Nat.cast_pow]
  refine lt_of_pow_lt_pow_left₀ q (by positivity) ?_
  rw [hrhs_pow]
  exact_mod_cast h

/-- Converts an exact natural-number power inequality $X^q < C^q N^p$ ($q > 0$) into
$(X : \mathbb{R}) < C \cdot (N : \mathbb{R})^{p / q}$. -/
theorem cast_lt_mul_rpow_one {X C N p q : ℕ} (hq : 0 < q) (h : X ^ q < C ^ q * N ^ p) :
    (X : ℝ) < (C : ℝ) * (N : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hrhs_pow : ((C : ℝ) * (N : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q =
      ((C ^ q * N ^ p : ℕ) : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg N),
      div_mul_cancel₀ _ hq0, Real.rpow_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  refine lt_of_pow_lt_pow_left₀ q (by positivity) ?_
  rw [hrhs_pow]
  exact_mod_cast h

/-- Converts an exact natural-number power inequality $X^q \le C^q N^p$ ($q > 0$) into
$(X : \mathbb{R}) \le C \cdot (N : \mathbb{R})^{p / q}$. -/
theorem cast_le_mul_rpow_one {X C N p q : ℕ} (hq : 0 < q) (h : X ^ q ≤ C ^ q * N ^ p) :
    (X : ℝ) ≤ (C : ℝ) * (N : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hrhs_pow : ((C : ℝ) * (N : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q =
      ((C ^ q * N ^ p : ℕ) : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg N),
      div_mul_cancel₀ _ hq0, Real.rpow_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  refine le_of_pow_le_pow_left₀ hq.ne' (by positivity) ?_
  rw [hrhs_pow]
  exact_mod_cast h

/-- Converts an exact natural-number power inequality $X^q < C^a N^p$ ($q > 0$) into
$(X : \mathbb{R}) < (C : \mathbb{R})^{a / q} \cdot (N : \mathbb{R})^{p / q}$. -/
theorem cast_lt_rpow_two {X C a N p q : ℕ} (hq : 0 < q) (h : X ^ q < C ^ a * N ^ p) :
    (X : ℝ) < (C : ℝ) ^ ((a : ℝ) / (q : ℝ)) * (N : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hrhs_pow : ((C : ℝ) ^ ((a : ℝ) / (q : ℝ)) * (N : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q =
      ((C ^ a * N ^ p : ℕ) : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast ((C : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg C),
      div_mul_cancel₀ _ hq0, Real.rpow_natCast, ← Real.rpow_natCast ((N : ℝ) ^ _),
      ← Real.rpow_mul (Nat.cast_nonneg N), div_mul_cancel₀ _ hq0, Real.rpow_natCast,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  refine lt_of_pow_lt_pow_left₀ q (by positivity) ?_
  rw [hrhs_pow]
  exact_mod_cast h

/-- Converts an exact natural-number power inequality $X^q \le C^a N^p$ ($q > 0$) into
$(X : \mathbb{R}) \le (C : \mathbb{R})^{a / q} \cdot (N : \mathbb{R})^{p / q}$. -/
theorem cast_le_rpow_two {X C a N p q : ℕ} (hq : 0 < q) (h : X ^ q ≤ C ^ a * N ^ p) :
    (X : ℝ) ≤ (C : ℝ) ^ ((a : ℝ) / (q : ℝ)) * (N : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hrhs_pow : ((C : ℝ) ^ ((a : ℝ) / (q : ℝ)) * (N : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q =
      ((C ^ a * N ^ p : ℕ) : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast ((C : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg C),
      div_mul_cancel₀ _ hq0, Real.rpow_natCast, ← Real.rpow_natCast ((N : ℝ) ^ _),
      ← Real.rpow_mul (Nat.cast_nonneg N), div_mul_cancel₀ _ hq0, Real.rpow_natCast,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  refine le_of_pow_le_pow_left₀ hq.ne' (by positivity) ?_
  rw [hrhs_pow]
  exact_mod_cast h

/-- Converts an exact natural-number power inequality $X^q < C_1^{a_1} C_2^{a_2} N^p$ ($q > 0$) into
$(X : \mathbb{R}) < C_1^{a_1 / q} C_2^{a_2 / q} (N : \mathbb{R})^{p / q}$. -/
theorem cast_lt_rpow_three {X C₁ a₁ C₂ a₂ N p q : ℕ} (hq : 0 < q)
    (h : X ^ q < C₁ ^ a₁ * C₂ ^ a₂ * N ^ p) :
    (X : ℝ) < (C₁ : ℝ) ^ ((a₁ : ℝ) / (q : ℝ)) * (C₂ : ℝ) ^ ((a₂ : ℝ) / (q : ℝ)) *
      (N : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hrhs_pow : ((C₁ : ℝ) ^ ((a₁ : ℝ) / (q : ℝ)) * (C₂ : ℝ) ^ ((a₂ : ℝ) / (q : ℝ)) *
      (N : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q = ((C₁ ^ a₁ * C₂ ^ a₂ * N ^ p : ℕ) : ℝ) := by
    rw [mul_pow, mul_pow,
      ← Real.rpow_natCast ((C₁ : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg C₁),
      div_mul_cancel₀ _ hq0, Real.rpow_natCast,
      ← Real.rpow_natCast ((C₂ : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg C₂),
      div_mul_cancel₀ _ hq0, Real.rpow_natCast,
      ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg N),
      div_mul_cancel₀ _ hq0, Real.rpow_natCast,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow]
  refine lt_of_pow_lt_pow_left₀ q (by positivity) ?_
  rw [hrhs_pow]
  exact_mod_cast h

/-- Converts an exact natural-number power inequality $X^q \le C_1^{a_1} C_2^{a_2} N^p$ ($q > 0$)
into $(X : \mathbb{R}) \le C_1^{a_1 / q} C_2^{a_2 / q} (N : \mathbb{R})^{p / q}$. -/
theorem cast_le_rpow_three {X C₁ a₁ C₂ a₂ N p q : ℕ} (hq : 0 < q)
    (h : X ^ q ≤ C₁ ^ a₁ * C₂ ^ a₂ * N ^ p) :
    (X : ℝ) ≤ (C₁ : ℝ) ^ ((a₁ : ℝ) / (q : ℝ)) * (C₂ : ℝ) ^ ((a₂ : ℝ) / (q : ℝ)) *
      (N : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hrhs_pow : ((C₁ : ℝ) ^ ((a₁ : ℝ) / (q : ℝ)) * (C₂ : ℝ) ^ ((a₂ : ℝ) / (q : ℝ)) *
      (N : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q = ((C₁ ^ a₁ * C₂ ^ a₂ * N ^ p : ℕ) : ℝ) := by
    rw [mul_pow, mul_pow,
      ← Real.rpow_natCast ((C₁ : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg C₁),
      div_mul_cancel₀ _ hq0, Real.rpow_natCast,
      ← Real.rpow_natCast ((C₂ : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg C₂),
      div_mul_cancel₀ _ hq0, Real.rpow_natCast,
      ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg N),
      div_mul_cancel₀ _ hq0, Real.rpow_natCast,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow]
  refine le_of_pow_le_pow_left₀ hq.ne' (by positivity) ?_
  rw [hrhs_pow]
  exact_mod_cast h

end RpowConverters

section ConcreteWitnesses

/-- Concrete $\sigma_{2,2}$ pair witness: $(3, 13)$ (`main.tex` line 111). -/
theorem isSigmaPair_two_two_three_thirteen : IsSigmaPair 2 2 3 13 := by
  rw [isSigmaPair_two_two_iff]
  exact ⟨by decide, by decide, ⟨1, by norm_num⟩, ⟨61, by norm_num⟩⟩

/-- Concrete $\sigma_{2,2}$ pair witness: $(13, 61)$ (`main.tex` line 111). -/
theorem isSigmaPair_two_two_thirteen_sixtyOne : IsSigmaPair 2 2 13 61 := by
  rw [isSigmaPair_two_two_iff]
  exact ⟨by decide, by decide, ⟨3, by norm_num⟩, ⟨291, by norm_num⟩⟩

/-- Concrete non-vacuity witness showing that the component configuration
$a^2 \parallel N$, $b^2 \parallel N$, $c \parallel N$ with $a > 100$ on an odd integer $N$
is inhabited ($N_0 = 3^2 \cdot 5^2 \cdot 7^2 \cdot 101^2 \cdot 103^2 \cdot 107$, with
$a = 101, b = 103, c = 107$). -/
theorem exists_odd_gt_hundred_exact_sq_sq_one :
    ∃ N : ℕ, Odd N ∧
      100 < thirdGreatestPrimeFactor N ∧
      IsExactDivisor (thirdGreatestPrimeFactor N ^ 2) N ∧
      IsExactDivisor (N.secondGreatestPrimeFactor ^ 2) N ∧
      IsExactDivisor N.greatestPrimeFactor N := by
  let N₀ : ℕ := 3 ^ 2 * 5 ^ 2 * 7 ^ 2 * 101 ^ 2 * 103 ^ 2 * 107
  have h101 : Nat.Prime 101 := by decide
  have h103 : Nat.Prime 103 := by decide
  have h107 : Nat.Prime 107 := by decide
  have hpf : N₀.primeFactors = {3, 5, 7, 101, 103, 107} := by
    have h1 : (3 ^ 2 * 5 ^ 2 * 7 ^ 2 * 101 ^ 2 * 103 ^ 2 : ℕ).Coprime 107 := by decide
    have h2 : (3 ^ 2 * 5 ^ 2 * 7 ^ 2 * 101 ^ 2 : ℕ).Coprime (103 ^ 2) := by decide
    have h3 : (3 ^ 2 * 5 ^ 2 * 7 ^ 2 : ℕ).Coprime (101 ^ 2) := by decide
    have h4 : (3 ^ 2 * 5 ^ 2 : ℕ).Coprime (7 ^ 2) := by decide
    have h5 : (3 ^ 2 : ℕ).Coprime (5 ^ 2) := by decide
    dsimp only [N₀]
    rw [primeFactors_mul (by norm_num) (by norm_num),
      primeFactors_mul (by norm_num) (by norm_num),
      primeFactors_mul (by norm_num) (by norm_num),
      primeFactors_mul (by norm_num) (by norm_num),
      primeFactors_mul (by norm_num) (by norm_num),
      primeFactors_prime_pow (by decide) prime_three,
      primeFactors_prime_pow (by decide) prime_five,
      primeFactors_prime_pow (by decide) prime_seven,
      primeFactors_prime_pow (by decide) h101,
      primeFactors_prime_pow (by decide) h103,
      h107.primeFactors]
    ext x; simp only [mem_union, mem_singleton, mem_insert]; tauto
  have hc_eq : N₀.greatestPrimeFactor = 107 := by
    rw [greatestPrimeFactor_eq_iff (by norm_num [N₀]), hpf]
    refine ⟨by simp, fun q hq ↦ ?_⟩
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hb_eq : N₀.secondGreatestPrimeFactor = 103 := by
    apply le_antisymm
    · have hmem := secondGreatestPrimeFactor_mem_primeFactors (by rw [hpf]; decide)
      have hlt := secondGreatestPrimeFactor_lt_greatestPrimeFactor (by rw [hpf]; decide)
      rw [hc_eq] at hlt
      rw [hpf] at hmem
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with h | h | h | h | h | h <;> omega
    · apply le_secondGreatestPrimeFactor_of_mem_primeFactors_of_lt
      · rw [hpf]; simp
      · rw [hc_eq]; decide
  have ha_eq : thirdGreatestPrimeFactor N₀ = 101 := by
    apply le_antisymm
    · have hmem := thirdGreatestPrimeFactor_mem_primeFactors (by rw [hpf]; decide)
      have hlt := thirdGreatestPrimeFactor_lt_secondGreatestPrimeFactor (by rw [hpf]; decide)
      rw [hb_eq] at hlt
      rw [hpf] at hmem
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with h | h | h | h | h | h <;> omega
    · apply le_thirdGreatestPrimeFactor_of_mem_primeFactors_of_lt
      · rw [hpf]; simp
      · rw [hb_eq]; decide
  refine ⟨N₀, ⟨(N₀ - 1) / 2, by norm_num [N₀]⟩, by omega, ?_, ?_, ?_⟩
  · rw [ha_eq, isExactDivisor_prime_pow_iff_dvd_and_not_dvd_succ h101 (by decide)]
    exact ⟨⟨3 ^ 2 * 5 ^ 2 * 7 ^ 2 * 103 ^ 2 * 107, by dsimp [N₀]⟩, by decide⟩
  · rw [hb_eq, isExactDivisor_prime_pow_iff_dvd_and_not_dvd_succ h103 (by decide)]
    exact ⟨⟨3 ^ 2 * 5 ^ 2 * 7 ^ 2 * 101 ^ 2 * 107, by dsimp [N₀]⟩, by decide⟩
  · rw [hc_eq, isExactDivisor_prime_iff_dvd_and_not_sq_dvd h107]
    exact ⟨⟨3 ^ 2 * 5 ^ 2 * 7 ^ 2 * 101 ^ 2 * 103 ^ 2, by dsimp [N₀]⟩, by decide⟩

/-- For an odd perfect number $n$, every prime $p \in n.\mathrm{primeFactors}$ has either even
exponent $2 \mid n.\mathrm{factorization}\, p$ (hence $2 \le n.\mathrm{factorization}\, p$) or is
the unique Euler special prime with $p \equiv n.\mathrm{factorization}\, p \equiv 1 \pmod 4$.
In particular, at most one prime factor of $n$ has odd exponent in $n$. -/
theorem odd_perfect_euler_factorization {n : ℕ} (hp : n.Perfect) (ho : Odd n) :
    ∃ q e : ℕ, q.Prime ∧ q ∈ n.primeFactors ∧ q % 4 = 1 ∧ e % 4 = 1 ∧
      IsExactDivisor (q ^ e) n ∧
      (∀ p ∈ n.primeFactors, p ≠ q → Even (n.factorization p) ∧ 2 ≤ n.factorization p) := by
  obtain ⟨q, e, m, hq, hq4, he4, he1, hcop, hn⟩ := hp.exists_eq_prime_pow_mul_sq_of_odd ho
  have hn0 : n ≠ 0 := hp.2.ne'
  have hm0 : m ≠ 0 := ne_zero_of_prime_of_coprime hq hcop
  have hfac_n : ∀ p, n.factorization p = (q ^ e).factorization p + (m ^ 2).factorization p := by
    intro p
    rw [hn, factorization_mul (pow_ne_zero e hq.ne_zero) (pow_ne_zero 2 hm0), Finsupp.add_apply]
  have hfac_q : n.factorization q = e := by
    rw [hfac_n q, hq.factorization_pow, Finsupp.single_eq_same, factorization_pow,
      Finsupp.smul_apply, smul_eq_mul,
      factorization_eq_zero_of_not_dvd (hq.coprime_iff_not_dvd.mp hcop), mul_zero, add_zero]
  have hq_mem : q ∈ n.primeFactors := by
    rw [← support_factorization, Finsupp.mem_support_iff]; omega
  refine ⟨q, e, hq, hq_mem, hq4, he4,
    (isExactDivisor_prime_pow_iff_factorization_eq hq (by omega) hn0).mpr hfac_q, ?_⟩
  intro p hp_mem hpq
  have hp_pos : 1 ≤ n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (support_factorization n ▸ hp_mem))
  have hfac_p : n.factorization p = 2 * m.factorization p := by
    rw [hfac_n p, hq.factorization_pow, Finsupp.single_eq_of_ne hpq, zero_add,
      factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  exact ⟨⟨m.factorization p, by omega⟩, by omega⟩

/-- General prime-power divisibility bound for products of prime powers with $\sigma_1(D)$:
if $n$ is odd perfect, $D \parallel n$, $S$ is a finite set of primes, and
$e : \mathbb{N} \to \mathbb{N}$ satisfies
$e(p) + (\sigma_1(D)).\mathrm{factorization}\, p \le n.\mathrm{factorization}\, p$ for
every $p \in S$, then $(\prod_{p \in S} p^{e(p)}) \cdot \sigma_1(D) \mid 2 n$. -/
theorem prod_pow_mul_sigma_one_dvd_two_mul {n D : ℕ} (hp : n.Perfect)
    (hD : IsExactDivisor D n) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (e : ℕ → ℕ)
    (he : ∀ p ∈ S, e p + (σ 1 D).factorization p ≤ n.factorization p) :
    (∏ p ∈ S, p ^ e p) * σ 1 D ∣ 2 * n := by
  have hn0 : n ≠ 0 := hp.2.ne'
  have hD0 : D ≠ 0 := hD.ne_zero
  have hsigD_pos : 0 < σ 1 D := ArithmeticFunction.sigma_pos 1 D hD0
  have hsigD_dvd : σ 1 D ∣ 2 * n := by
    rw [← hp.sigma_one_eq_two_mul]
    have hK := Nat.mul_div_cancel' hD.dvd
    refine ⟨σ 1 (n / D), ?_⟩
    rw [← hD.coprime.sigma_one_mul, hK]
  have hP0 : (∏ p ∈ S, p ^ e p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hpS ↦ pow_ne_zero (e p) (hS p hpS).ne_zero
  rw [← Nat.factorization_le_iff_dvd (mul_ne_zero hP0 hsigD_pos.ne') (by omega)]
  intro p
  rw [factorization_mul hP0 hsigD_pos.ne', Finsupp.add_apply]
  have hfac_prod : (∏ q ∈ S, q ^ e q).factorization p = if p ∈ S then e p else 0 := by
    rw [factorization_prod (fun q hq ↦ pow_ne_zero (e q) (hS q hq).ne_zero), Finset.sum_apply']
    have hterm : ∀ q ∈ S, (q ^ e q).factorization p = if q = p then e q else 0 := by
      intro q hq
      rw [(hS q hq).factorization_pow, Finsupp.single_apply]
    rw [Finset.sum_congr rfl hterm]
    by_cases hpS : p ∈ S
    · simp [hpS]
    · simp only [hpS, ↓reduceIte]
      exact Finset.sum_eq_zero fun q hq ↦ ite_eq_right (fun hqp ↦ absurd (hqp ▸ hq) hpS)
  rw [hfac_prod]
  have hsig_le : (σ 1 D).factorization p ≤ (2 * n).factorization p :=
    (Nat.factorization_le_iff_dvd hsigD_pos.ne' (by omega)).mpr hsigD_dvd p
  have hn_le : n.factorization p ≤ (2 * n).factorization p :=
    (Nat.factorization_le_iff_dvd hn0 (by omega)).mpr (dvd_mul_left n 2) p
  split_ifs with hpS
  · exact (he p hpS).trans hn_le
  · simpa using hsig_le

/-- Odd version of `prod_pow_mul_sigma_one_dvd_two_mul`: when $\sigma_1(D)$ is odd and
all $p \in S$ are odd, the product $(\prod_{p \in S} p^{e(p)}) \cdot \sigma_1(D)$ divides $n$. -/
theorem prod_pow_mul_sigma_one_dvd {n D : ℕ} (hp : n.Perfect)
    (hD : IsExactDivisor D n) (hodd : Odd (σ 1 D)) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hS_odd : ∀ p ∈ S, Odd p) (e : ℕ → ℕ)
    (he : ∀ p ∈ S, e p + (σ 1 D).factorization p ≤ n.factorization p) :
    (∏ p ∈ S, p ^ e p) * σ 1 D ∣ n := by
  have hdvd2 := prod_pow_mul_sigma_one_dvd_two_mul hp hD hS e he
  have hprod_odd : Odd (∏ p ∈ S, p ^ e p) :=
    odd_finset_prod fun p hpS ↦ (hS_odd p hpS).pow
  have hcop2 : Nat.Coprime ((∏ p ∈ S, p ^ e p) * σ 1 D) 2 :=
    (Nat.odd_iff.mp (hprod_odd.mul hodd)) |> fun hmod ↦ by
      rw [Nat.coprime_comm, prime_two.coprime_iff_not_dvd]
      omega
  exact hcop2.dvd_of_dvd_mul_left hdvd2

end ConcreteWitnesses

end Papers.arxiv_1908_09420
