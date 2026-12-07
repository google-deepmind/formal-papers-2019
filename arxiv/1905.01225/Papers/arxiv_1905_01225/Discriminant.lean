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
public import TauCeti.RingTheory.DedekindDomain.Discriminant.Basic

import PaperLib.NumberTheory.Multiquadratic.CompositumDiscriminant
import PaperLib.NumberTheory.Multiquadratic.KurodaFormula.RealExamples
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.RingTheory.DedekindDomain.LinearDisjoint
import Mathlib.RingTheory.Ideal.Int
import TauCeti.Algebra.Squarefree
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant
import TauCeti.NumberTheory.NumberField.Cyclotomic.Splitting
import TauCeti.NumberTheory.NumberField.IntegralSqrt
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.NumberField.Quadratic.RingOfIntegers
import TauCeti.RingTheory.DedekindDomain.Different.Monogenic

/-!
# Section 2 Discriminants, Ring of Integers, and Ramified Primes of $L_d$

Formalizes Proposition 2.1, Corollary 2.2, and Theorem 2.3 of Azizi–Chems-Eddin–Zekhnini
(`arXiv:1905.01225v4`):

1. Relative discriminant $\delta_{L_d/K} = (d) \mathcal{O}_K$ (`Proposition 2.1`).
2. Absolute discriminant $\delta_{L_d} = 2^{16} d^4$, rational ramified primes of $L_d$, and
   integral basis $\mathcal{O}_{L_d} = \mathbb{Z}[\zeta_8, \frac{1 + \sqrt{\pm d}}{2}]$ when
   $\pm d \equiv 1 \pmod 4$ (`Corollary 2.2`).
3. Exact count $t_d = 2(q + r)$ of prime ideals of $\mathcal{O}_K$ ramified in $L_d$
   (`Theorem 2.3`).

## Main declarations

- `Papers.arxiv_1905_01225.discr_triquadraticField`,
  `Papers.arxiv_1905_01225.ramifiedPrimes_triquadraticField`:
  $\mathrm{discr}(L_d) = 2^{16} d^4$ and rational ramified primes of $L_d$.
- `Papers.arxiv_1905_01225.halfSqrtTriquadratic`,
  `Papers.arxiv_1905_01225.halfNegSqrtTriquadratic`,
  `Papers.arxiv_1905_01225.ringOfIntegers_triquadraticField_eq_adjoin_of_mod_four_eq_one`,
  `Papers.arxiv_1905_01225.ringOfIntegers_triquadraticField_eq_adjoin_of_mod_four_eq_three`,
  `Papers.arxiv_1905_01225.relDiscr_triquadraticField`:
  $\mathcal{O}_{L_d} = \mathbb{Z}[\zeta_8, \frac{1 + \sqrt{\pm d}}{2}]$ and
  $\delta_{L_d/K} = (d) \mathcal{O}_K$.
- `Papers.arxiv_1905_01225.ncard_primesOver_cyclotomicEightField`,
  `Papers.arxiv_1905_01225.mem_ramifiedSupport_triquadraticField_iff`,
  `Papers.arxiv_1905_01225.card_ramifiedSupport_triquadraticField`:
  prime splitting count in $K$ and $t_d = 2(q + r)$.

## Source correspondence

- `main.tex` (`arXiv:1905.01225v4`, Section 2, lines 171–209):
  - : `relDiscr_triquadraticField`.
  - Corollary 2.2 (lines 182–194): `discr_triquadraticField`, `ramifiedPrimes_triquadraticField`,
    `ringOfIntegers_triquadraticField_eq_adjoin_of_mod_four_eq_one`,
    `ringOfIntegers_triquadraticField_eq_adjoin_of_mod_four_eq_three`.
  - : `ncard_primesOver_cyclotomicEightField`,
    `card_ramifiedSupport_triquadraticField`.
-/

public section

namespace Papers.arxiv_1905_01225

open IntermediateField Module NumberField NumberField.Units Polynomial
open scoped NumberField

/-! ### 1. Absolute discriminant and rational ramified primes of $L_d$ -/

private lemma univ_nonempty_fin_three :
    (Finset.univ : Finset {S : Finset (Fin 3) // S.Nonempty}) =
      {⟨{0}, Finset.singleton_nonempty 0⟩, ⟨{1}, Finset.singleton_nonempty 1⟩, ⟨{0, 1}, by simp⟩,
       ⟨{2}, Finset.singleton_nonempty 2⟩, ⟨{0, 2}, by simp⟩, ⟨{1, 2}, by simp⟩,
       ⟨{0, 1, 2}, by simp⟩} := by
  ext ⟨S, hS⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
    by_cases h2 : (2 : Fin 3) ∈ S
  · right; right; right; right; right; right
    apply Subtype.ext; ext i; fin_cases i <;> simp [h0, h1, h2]
  · right; right; left; apply Subtype.ext; ext i; fin_cases i <;> simp [h0, h1, h2]
  · right; right; right; right; left; apply Subtype.ext; ext i; fin_cases i <;> simp [h0, h1, h2]
  · left; apply Subtype.ext; ext i; fin_cases i <;> simp [h0, h1, h2]
  · right; right; right; right; right; left
    apply Subtype.ext; ext i; fin_cases i <;> simp [h0, h1, h2]
  · right; left; apply Subtype.ext; ext i; fin_cases i <;> simp [h0, h1, h2]
  · right; right; right; left; apply Subtype.ext; ext i; fin_cases i <;> simp [h0, h1, h2]
  · exfalso; obtain ⟨i, hi⟩ := hS; fin_cases i <;> contradiction

private lemma set_range_triquadratic_discr (d : ℤ) :
    Set.range (![Complex.I, ((Real.sqrt 2 : ℝ) : ℂ), csqrtInt d] : Fin 3 → ℂ) =
      ({Complex.I, ((Real.sqrt 2 : ℝ) : ℂ), csqrtInt d} : Set ℂ) := by
  ext z
  simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private lemma not_isSquare_prod_triquadratic_rat {d : ℤ} (hodd : Odd d) (hsf : Squarefree d)
    (hgt : 1 < d.natAbs) :
    ∀ S : Finset (Fin 3), S.Nonempty →
      ¬ IsSquare (∏ i ∈ S, (((![-1, 2, d] : Fin 3 → ℤ) i : ℤ) : ℚ)) := by
  have hcop : IsCoprime (2 : ℤ) d := by obtain ⟨k, rfl⟩ := hodd; exact ⟨-k, 1, by ring⟩
  have hsf_2d : Squarefree (2 * d) :=
    squarefree_mul_iff.mpr ⟨hcop.isRelPrime, Int.prime_two.squarefree, hsf⟩
  have hsf_neg2d : Squarefree (-2 * d) := by simpa [neg_mul] using hsf_2d.neg
  have hne1 : d ≠ 1 := fun h ↦ by subst h; simp at hgt
  intro S hS; rw [← Int.cast_prod]
  by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
    by_cases h2 : (2 : Fin 3) ∈ S
  · rw [show S = {0, 1, 2} by ext i; fin_cases i <;> simp [h0, h1, h2]]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Fin.isValue,
      zero_ne_one, Fin.reduceEq, or_self, not_false_eq_true, Finset.prod_singleton,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [show (-1 : ℤ) * (2 * d) = -2 * d by ring]
    exact not_isSquare_intCast_of_squarefree_of_ne_one hsf_neg2d (by omega)
  · rw [show S = {0, 1} by ext i; fin_cases i <;> simp [h0, h1, h2]]; simp
  · rw [show S = {0, 2} by ext i; fin_cases i <;> simp [h0, h1, h2]]
    simp only [Finset.prod_insert, Finset.mem_singleton, Fin.isValue, Fin.reduceEq,
      not_false_eq_true, Finset.prod_singleton, Matrix.cons_val_zero, Matrix.cons_val, neg_mul,
      one_mul]
    exact not_isSquare_intCast_of_squarefree_of_ne_one hsf.neg (by omega)
  · rw [show S = {0} by ext i; fin_cases i <;> simp [h0, h1, h2]]; simp
  · rw [show S = {1, 2} by ext i; fin_cases i <;> simp [h0, h1, h2]]
    simp only [Finset.prod_insert, Finset.mem_singleton, Fin.isValue, Fin.reduceEq,
      not_false_eq_true, Finset.prod_singleton, Matrix.cons_val_one, Matrix.cons_val]
    exact not_isSquare_intCast_of_squarefree_of_ne_one hsf_2d (by omega)
  · rw [show S = {1} by ext i; fin_cases i <;> simp [h0, h1, h2]]
    simp only [Finset.prod_singleton, Fin.isValue, Matrix.cons_val_one]
    simpa using not_isSquare_intCast_of_squarefree_of_ne_one Int.prime_two.squarefree (by decide)
  · rw [show S = {2} by ext i; fin_cases i <;> simp [h0, h1, h2]]
    simp only [Finset.prod_singleton, Fin.isValue, Matrix.cons_val]
    exact not_isSquare_intCast_of_squarefree_of_ne_one hsf hne1
  · exfalso; obtain ⟨i, hi⟩ := hS; fin_cases i <;> contradiction

/-- **Corollary 2.2(1) — Absolute discriminant of $L_d$:** for odd squarefree $d$ with
$\lvert d \rvert > 1$, $\mathrm{discr}(L_d) = 2^{16} d^4$. -/
theorem discr_triquadraticField {d : ℤ} (hodd : Odd d) (hsf : Squarefree d)
    (hgt : 1 < d.natAbs) : NumberField.discr (triquadraticField d) = 2 ^ 16 * d ^ 4 := by
  classical
  let root : Fin 3 → ℂ := ![Complex.I, ((Real.sqrt 2 : ℝ) : ℂ), csqrtInt d]
  let rad : Fin 3 → ℚ := fun i ↦ (((![-1, 2, d] : Fin 3 → ℤ) i : ℤ) : ℚ)
  have hroot : ∀ i, root i ^ 2 = algebraMap ℚ ℂ (rad i) := fun i ↦ by
    fin_cases i
    · simp [root, rad, Complex.I_sq]
    · simp [root, rad, ← Complex.ofReal_pow]
    · simp [root, rad, csqrtInt_sq]
  have hindep := not_isSquare_prod_triquadratic_rat hodd hsf hgt
  have hrange := set_range_triquadratic_discr d
  let nfM : NumberField (IntermediateField.adjoin ℚ (Set.range root)) :=
    { to_finiteDimensional := TauCeti.Multiquadratic.finiteDimensional_adjoin_range hroot }
  have hmain := TauCeti.Multiquadratic.discr_adjoin_range_eq_prod_nonempty_finset hroot hindep
  change @NumberField.discr (IntermediateField.adjoin ℚ (Set.range root)) _ nfM = _ at hmain
  have hcongr_top := @NumberField.discr_eq_discr_of_algEquiv (triquadraticField d) _
    (instNumberFieldTriquadraticField d) _ _ nfM
    (IntermediateField.equivOfEq (congrArg (IntermediateField.adjoin ℚ) hrange.symm))
  rw [hcongr_top, hmain]
  let g (S : {S : Finset (Fin 3) // S.Nonempty}) : ℤ :=
    @NumberField.discr ℚ⟮∏ i ∈ S.1, root i⟯ _
      (TauCeti.Multiquadratic.numberField_adjoin_of_sq_eq
        (TauCeti.Multiquadratic.prod_root_sq hroot S.1))
  change ∏ S ∈ Finset.univ, g S = 2 ^ 16 * d ^ 4
  rw [univ_nonempty_fin_three,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton]
  have heval (S : Finset (Fin 3)) (m : ℤ) (hm_sf : Squarefree m) (hm_nsq : ¬ IsSquare ((m : ℤ) : ℚ))
      (hprod_eq : (∏ i ∈ S, rad i) = ((m : ℤ) : ℚ)) :
      @NumberField.discr ℚ⟮∏ i ∈ S, root i⟯ _
        (TauCeti.Multiquadratic.numberField_adjoin_of_sq_eq
          (TauCeti.Multiquadratic.prod_root_sq hroot S)) =
        TauCeti.Multiquadratic.fundamentalDiscriminant m := by
    have hsq : (∏ i ∈ S, root i) ^ 2 = algebraMap ℚ ℂ ((m : ℤ) : ℚ) := by
      rw [TauCeti.Multiquadratic.prod_root_sq hroot S, hprod_eq]
    exact (congrArg (@NumberField.discr _ _) (Subsingleton.elim _ _)).trans
      (TauCeti.Multiquadratic.discr_adjoin_sq_eq hm_sf hsq hm_nsq)
  have hcop : IsCoprime (2 : ℤ) d := by obtain ⟨k, rfl⟩ := hodd; exact ⟨-k, 1, by ring⟩
  have hsf_2d : Squarefree (2 * d) :=
    squarefree_mul_iff.mpr ⟨hcop.isRelPrime, Int.prime_two.squarefree, hsf⟩
  have hsf_neg2d : Squarefree (-2 * d) := by simpa [neg_mul] using hsf_2d.neg
  have hne1 : d ≠ 1 := fun h ↦ by subst h; simp at hgt
  have d0 : g ⟨{0}, Finset.singleton_nonempty 0⟩ = -4 := by
    simpa [TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one (d := -1) (by omega)]
      using heval {0} (-1) squarefree_one.neg (not_isSquare_of_neg (by norm_num)) (by simp [rad])
  have d1 : g ⟨{1}, Finset.singleton_nonempty 1⟩ = 8 := by
    simpa [TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one (d := 2) (by omega)]
      using heval {1} 2 Int.prime_two.squarefree
        (not_isSquare_intCast_of_squarefree_of_ne_one Int.prime_two.squarefree (by decide))
        (by simp [rad])
  have d01 : g ⟨{0, 1}, by simp⟩ = -8 := by
    simpa [TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one (d := -2) (by omega)]
      using heval {0, 1} (-2) Int.prime_two.squarefree.neg (not_isSquare_of_neg (by norm_num))
        (by simp [rad, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)])
  have d2 : g ⟨{2}, Finset.singleton_nonempty 2⟩ =
      TauCeti.Multiquadratic.fundamentalDiscriminant d :=
    heval {2} d hsf (not_isSquare_intCast_of_squarefree_of_ne_one hsf hne1) (by simp [rad])
  have d02 : g ⟨{0, 2}, by simp⟩ = TauCeti.Multiquadratic.fundamentalDiscriminant (-d) :=
    heval {0, 2} (-d) hsf.neg (not_isSquare_intCast_of_squarefree_of_ne_one hsf.neg (by omega))
      (by simp [rad, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2)])
  have d12 : g ⟨{1, 2}, by simp⟩ = TauCeti.Multiquadratic.fundamentalDiscriminant (2 * d) :=
    heval {1, 2} (2 * d) hsf_2d
      (not_isSquare_intCast_of_squarefree_of_ne_one hsf_2d (by omega))
      (by simp [rad, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)])
  have d012 : g ⟨{0, 1, 2}, by simp⟩ = TauCeti.Multiquadratic.fundamentalDiscriminant (-2 * d) :=
    heval {0, 1, 2} (-2 * d) hsf_neg2d
      (not_isSquare_intCast_of_squarefree_of_ne_one hsf_neg2d (by omega))
      (by simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Fin.isValue,
            zero_ne_one, Fin.reduceEq, or_self, not_false_eq_true, Finset.prod_singleton, rad,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring)
  rw [d0, d1, d01, d2, d02, d12, d012]
  have hmod : d % 4 = 1 ∨ d % 4 = 3 := by obtain ⟨k, rfl⟩ := hodd; omega
  rw [TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one
        (by omega : (2 * d) % 4 ≠ 1),
      TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one
        (by omega : (-2 * d) % 4 ≠ 1)]
  rcases hmod with h1 | h3
  · rw [TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_eq_one h1,
      TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one (by omega : (-d) % 4 ≠ 1)]
    ring
  · rw [TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one (by omega : d % 4 ≠ 1),
      TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_eq_one (by omega : (-d) % 4 = 1)]
    ring

/-- **Corollary 2.2(1) — Rational primes ramified in $L_d$:** for odd squarefree $d$ with
$\lvert d \rvert > 1$, the ramified primes of $L_d$ over $\mathbb{Q}$ are $2$ and the prime
divisors of $d$. -/
theorem ramifiedPrimes_triquadraticField {d : ℤ} (hodd : Odd d) (hsf : Squarefree d)
    (hgt : 1 < d.natAbs) :
    NumberField.ramifiedPrimes (triquadraticField d) =
      {2} ∪ {p : ℕ | p.Prime ∧ p ∣ d.natAbs} := by
  ext p
  by_cases hp : p.Prime
  · rw [NumberField.mem_ramifiedPrimes_iff_dvd_discr hp, discr_triquadraticField hodd hsf hgt,
      Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    have hdvd_iff : (p : ℤ) ∣ 2 ^ 16 * d ^ 4 ↔ p ∣ 2 ^ 16 * d.natAbs ^ 4 := by
      rw [← Int.dvd_natAbs, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow,
        show (2 : ℤ).natAbs = 2 from rfl, Int.natCast_dvd_natCast]
    rw [hdvd_iff, hp.dvd_mul]
    exact ⟨fun h ↦ h.elim
      (fun h2 ↦ .inl ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h2) |>.resolve_left
        hp.ne_one))
      (fun hd ↦ .inr ⟨hp, hp.dvd_of_dvd_pow hd⟩),
      fun h ↦ h.elim (fun h2 ↦ h2.symm ▸ .inl (dvd_pow_self 2 (n := 16) (by norm_num)))
        (fun ⟨_, hd⟩ ↦ .inr (dvd_pow hd (by norm_num)))⟩
  · simp only [NumberField.mem_ramifiedPrimes_iff, hp, false_and, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_ofPred_eq, or_false, false_iff]
    rintro rfl; exact hp Nat.prime_two

/-! ### 2. Ring of integers $\mathcal{O}_{L_d}$ and relative discriminant $\delta_{L_d/K}$ -/

private lemma csqrtInt_mem_triquadratic {d e : ℤ} (he : e = d ∨ e = -d) :
    csqrtInt e ∈ triquadraticField d := by
  rcases he with rfl | rfl
  · exact IntermediateField.subset_adjoin ℚ _ (by simp)
  · rw [← triquadraticField_neg d]; exact IntermediateField.subset_adjoin ℚ _ (by simp)

/-- The algebraic integer $\frac{1 + \sqrt{d}}{2} \in \mathcal{O}_{L_d}$ when $d \equiv 1
\pmod 4$. -/
noncomputable def halfSqrtTriquadratic (d : ℤ) (hd4 : d % 4 = 1) : 𝓞 (triquadraticField d) :=
  ⟨(1 + ⟨csqrtInt d, csqrtInt_mem_triquadratic (.inl rfl)⟩) / 2,
    TauCeti.isIntegral_one_add_div_two_of_sq_eq (K := triquadraticField d)
      (x := ⟨csqrtInt d, csqrtInt_mem_triquadratic (.inl rfl)⟩)
      (d := d) (Subtype.ext (by simp [csqrtInt_sq])) hd4⟩

/-- Coercing `halfSqrtTriquadratic d hd4` to $\mathbb{C}$ gives $\frac{1 + \sqrt{d}}{2}$. -/
@[simp] theorem coe_halfSqrtTriquadratic (d : ℤ) (hd4 : d % 4 = 1) :
    ((halfSqrtTriquadratic d hd4 : triquadraticField d) : ℂ) = (1 + csqrtInt d) / 2 := by
  rw [halfSqrtTriquadratic]; rfl

/-- The algebraic integer $\frac{1 + \sqrt{-d}}{2} \in \mathcal{O}_{L_d}$ when $d \equiv 3
\pmod 4$. -/
noncomputable def halfNegSqrtTriquadratic (d : ℤ) (hd4 : d % 4 = 3) :
    𝓞 (triquadraticField d) :=
  ⟨(1 + ⟨csqrtInt (-d), csqrtInt_mem_triquadratic (.inr rfl)⟩) / 2,
    TauCeti.isIntegral_one_add_div_two_of_sq_eq (K := triquadraticField d)
      (x := ⟨csqrtInt (-d), csqrtInt_mem_triquadratic (.inr rfl)⟩)
      (d := -d) (Subtype.ext (by change csqrtInt (-d) ^ 2 = ((-d : ℤ) : ℂ); rw [csqrtInt_sq]))
      (by omega)⟩

/-- Coercing `halfNegSqrtTriquadratic d hd4` to $\mathbb{C}$ gives
$\frac{1 + \sqrt{-d}}{2}$. -/
@[simp] theorem coe_halfNegSqrtTriquadratic (d : ℤ) (hd4 : d % 4 = 3) :
    ((halfNegSqrtTriquadratic d hd4 : triquadraticField d) : ℂ) = (1 + csqrtInt (-d)) / 2 := by
  rw [halfNegSqrtTriquadratic]; rfl

private lemma ringOfIntegers_and_relDiscr_of_half_gen {d e : ℤ} (hodd : Odd d)
    (hsf : Squarefree d) (hgt : 1 < d.natAbs) (he : e = d ∨ e = -d) (he4 : e % 4 = 1)
    (ω : 𝓞 (triquadraticField d))
    (hω : ((ω : triquadraticField d) : ℂ) = (1 + csqrtInt e) / 2) :
    Algebra.adjoin ℤ
      {algebraMap (𝓞 cyclotomicEightField) (𝓞 (triquadraticField d)) zeta8, ω} = ⊤ ∧
    TauCeti.relDiscr (𝓞 cyclotomicEightField) (𝓞 (triquadraticField d)) =
      Ideal.span {(d : 𝓞 cyclotomicEightField)} := by
  let L := triquadraticField d
  have he_sf : Squarefree e := by rcases he with rfl | rfl; exacts [hsf, hsf.neg]
  have he_odd : Odd e := by rcases he with rfl | rfl; exacts [hodd, hodd.neg]
  have he_gt : 1 < e.natAbs := by rcases he with rfl | rfl; exacts [hgt, by simpa using hgt]
  have he_ne1 : e ≠ 1 := fun h ↦ by subst h; simp at he_gt
  have he_nsq : ¬ IsSquare ((e : ℤ) : ℚ) :=
    not_isSquare_intCast_of_squarefree_of_ne_one he_sf he_ne1
  let K_sub : IntermediateField ℚ L :=
    (IsScalarTower.toAlgHom ℚ cyclotomicEightField L).fieldRange
  let eK : cyclotomicEightField ≃ₐ[ℚ] K_sub :=
    (IsScalarTower.toAlgHom ℚ cyclotomicEightField L).equivFieldRange
  have hK_gal : IsGalois ℚ K_sub := AlgEquiv.transfer_galois eK |>.mp inferInstance
  let _ : IsCyclotomicExtension {8} ℚ K_sub :=
    IsCyclotomicExtension.equiv {8} ℚ cyclotomicEightField eK
  have hK_discr : NumberField.discr K_sub = 256 :=
    (NumberField.discr_eq_discr_of_algEquiv K_sub eK.symm).trans discr_cyclotomicEightField
  let sqeL : L := ⟨csqrtInt e, csqrtInt_mem_triquadratic he⟩
  have hsqeL : sqeL ^ 2 = algebraMap ℤ L e := Subtype.ext (by simp [sqeL, csqrtInt_sq])
  let F_sub : IntermediateField ℚ L := IntermediateField.adjoin ℚ {sqeL}
  have hsqeL_Q : sqeL ^ 2 = algebraMap ℚ L (e : ℚ) := by
    rw [hsqeL, IsScalarTower.algebraMap_apply ℤ ℚ L]; simp
  have hF_fin : Module.finrank ℚ F_sub = 2 :=
    TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hsqeL_Q he_nsq
  have hF_discr : NumberField.discr F_sub = e := by
    have hd := TauCeti.Multiquadratic.discr_adjoin_singleton_eq_fundamentalDiscriminant
      he_sf hsqeL he_nsq
    dsimp only at hd
    rw [TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_eq_one he4] at hd
    exact (congrArg (@NumberField.discr F_sub _) (Subsingleton.elim _ _)).trans hd
  have hcop_discr : IsCoprime (NumberField.discr K_sub) (NumberField.discr F_sub) := by
    rw [hK_discr, hF_discr, Int.isCoprime_iff_nat_coprime]
    have he_odd_nat : Odd e.natAbs := by
      rw [Nat.odd_iff]
      obtain ⟨k, rfl⟩ := he_odd
      omega
    exact (Nat.coprime_two_left.mpr he_odd_nat).pow_left 8
  have hdisj : K_sub.LinearDisjoint F_sub :=
    NumberField.linearDisjoint_of_isGalois_isCoprime_discr L K_sub F_sub hcop_discr
  have hcop_diff := NumberField.isCoprime_differentIdeal_of_isCoprime_discr L hcop_discr
  have hsup : K_sub ⊔ F_sub = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hL_eq : IntermediateField.adjoin ℚ
        ({(⟨Complex.I, IntermediateField.subset_adjoin ℚ _ (by simp)⟩ : L),
          ⟨((Real.sqrt 2 : ℝ) : ℂ), IntermediateField.subset_adjoin ℚ _ (by simp)⟩,
          ⟨csqrtInt d, IntermediateField.subset_adjoin ℚ _ (by simp)⟩} : Set L) = ⊤ := by
      apply IntermediateField.map_injective L.val
      have hmap : (⊤ : IntermediateField ℚ L).map L.val = L := by
        ext z; simp [IntermediateField.mem_map]
      rw [IntermediateField.adjoin_map, hmap]
      congr 1; ext z; simp
    have hx_mem : x ∈ IntermediateField.adjoin ℚ
        ({(⟨Complex.I, IntermediateField.subset_adjoin ℚ _ (by simp)⟩ : L),
          ⟨((Real.sqrt 2 : ℝ) : ℂ), IntermediateField.subset_adjoin ℚ _ (by simp)⟩,
          ⟨csqrtInt d, IntermediateField.subset_adjoin ℚ _ (by simp)⟩} : Set L) :=
      hL_eq.symm ▸ IntermediateField.mem_top
    refine (IntermediateField.adjoin_le_iff.mpr ?_) hx_mem
    rintro y (rfl | rfl | rfl)
    · exact (le_sup_left : K_sub ≤ K_sub ⊔ F_sub) ⟨⟨Complex.I,
        IntermediateField.subset_adjoin ℚ _ (by simp)⟩, rfl⟩
    · exact (le_sup_left : K_sub ≤ K_sub ⊔ F_sub) ⟨⟨((Real.sqrt 2 : ℝ) : ℂ),
        IntermediateField.subset_adjoin ℚ _ (by simp)⟩, rfl⟩
    · rcases he with rfl | rfl
      · exact (le_sup_right : F_sub ≤ K_sub ⊔ F_sub)
          (IntermediateField.mem_adjoin_simple_self ℚ sqeL)
      · let iL : L := ⟨Complex.I, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
        have hiK : iL ∈ K_sub ⊔ F_sub := (le_sup_left : K_sub ≤ K_sub ⊔ F_sub)
          ⟨⟨Complex.I, IntermediateField.subset_adjoin ℚ _ (by simp)⟩, rfl⟩
        have hsqe : sqeL ∈ K_sub ⊔ F_sub :=
          (le_sup_right : F_sub ≤ K_sub ⊔ F_sub)
            (IntermediateField.mem_adjoin_simple_self ℚ sqeL)
        by_cases hd0 : 0 ≤ d
        · have hcd : (⟨csqrtInt d, IntermediateField.subset_adjoin ℚ _ (by simp)⟩ : L) =
              -(iL * sqeL) := Subtype.ext (by
            change csqrtInt d = -(Complex.I * csqrtInt (-d))
            rw [csqrtInt_neg_of_nonneg hd0]; ring_nf; simp [Complex.I_sq])
          rw [hcd]; exact neg_mem (mul_mem hiK hsqe)
        · have hcd : (⟨csqrtInt d, IntermediateField.subset_adjoin ℚ _ (by simp)⟩ : L) =
              iL * sqeL := Subtype.ext (by
            change csqrtInt d = Complex.I * csqrtInt (-d)
            rw [csqrtInt_neg_of_neg (not_le.mp hd0)]; ring_nf; simp [Complex.I_sq])
          rw [hcd]; exact mul_mem hiK hsqe
  have hsup_alg : K_sub.toSubalgebra ⊔ F_sub.toSubalgebra = ⊤ := by
    simpa [IntermediateField.sup_toSubalgebra_of_isAlgebraic_right] using
      congrArg IntermediateField.toSubalgebra hsup
  let zeta8_Ksub : 𝓞 K_sub := NumberField.RingOfIntegers.mapRingEquiv eK.toRingEquiv zeta8
  have hzeta8_Ksub_prim : IsPrimitiveRoot (zeta8_Ksub : K_sub) 8 := by
    have h1 : IsPrimitiveRoot (zeta8 : cyclotomicEightField) 8 :=
      IsPrimitiveRoot.coe_units_iff.mpr isPrimitiveRoot_zeta8 |>.map_of_injective
        NumberField.RingOfIntegers.coe_injective
    simpa [zeta8_Ksub] using h1.map_of_injective eK.injective
  have hadj_Ksub : Algebra.adjoin ℤ {zeta8_Ksub} = (⊤ : Subalgebra ℤ (𝓞 K_sub)) := by
    have h1 :=
      IsCyclotomicExtension.Rat.adjoin_singleton_eq_top (n := 8) (K := K_sub) hzeta8_Ksub_prim
    rwa [IsPrimitiveRoot.toInteger_coe] at h1
  let sqeF : F_sub := ⟨sqeL, IntermediateField.mem_adjoin_simple_self ℚ sqeL⟩
  have hsqeF : sqeF ^ 2 = algebraMap ℤ F_sub e := Subtype.ext (by
    change sqeL ^ 2 = (algebraMap ℤ L e : L); exact hsqeL)
  let θF : 𝓞 F_sub := NumberField.integralSqrt hsqeF
  have hminF : minpoly ℤ θF = X ^ 2 - C e := NumberField.minpoly_integralSqrt hsqeF he_nsq
  have hgenF : Algebra.adjoin ℚ {(θF : F_sub)} = ⊤ :=
    TauCeti.Multiquadratic.adjoin_integralSqrt_eq_top hF_fin hsqeF he_nsq
  let ωF : 𝓞 F_sub := NumberField.halfGen hminF he4
  have hadj_Fsub : Algebra.adjoin ℤ {ωF} = (⊤ : Subalgebra ℤ (𝓞 F_sub)) :=
    NumberField.adjoin_halfGen_eq_top_of_mod_four_eq_one hminF hgenF he_sf he4
  have hadj_union :=
    IsDedekindDomain.adjoin_union_eq_top_of_isCoprime_differentialIdeal ℤ (𝓞 L) (𝓞 K_sub)
      (𝓞 F_sub) hdisj hsup_alg hcop_diff hadj_Ksub hadj_Fsub
  have hmap_zeta8 : algebraMap (𝓞 K_sub) (𝓞 L) zeta8_Ksub =
      algebraMap (𝓞 cyclotomicEightField) (𝓞 L) zeta8 := by
    apply NumberField.RingOfIntegers.ext; apply Subtype.ext; rfl
  have hmap_ω : algebraMap (𝓞 F_sub) (𝓞 L) ωF = ω := by
    apply NumberField.RingOfIntegers.ext; apply Subtype.ext
    have hωFC : ((ωF : F_sub) : ℂ) = (1 + csqrtInt e) / 2 := by
      have h1 : (ωF : F_sub) = (1 + (θF : F_sub)) / 2 := NumberField.coe_halfGen hminF he4
      let φFL : F_sub →+* ℂ := L.val.toRingHom.comp F_sub.val.toRingHom
      have h2 : φFL (ωF : F_sub) = (1 + φFL (θF : F_sub)) / 2 := by
        simpa [map_div₀, map_add, map_one, map_ofNat] using congrArg φFL h1
      have hθC : φFL (θF : F_sub) = csqrtInt e := by
        change (((θF : F_sub) : L) : ℂ) = csqrtInt e
        rw [NumberField.RingOfIntegers.coe_eq_algebraMap, NumberField.algebraMap_integralSqrt]
      rwa [hθC] at h2
    exact hωFC.trans hω.symm
  rw [Set.image_singleton, Set.image_singleton, Set.singleton_union, hmap_zeta8, hmap_ω]
    at hadj_union
  refine ⟨hadj_union, ?_⟩
  have hadj_OK : Algebra.adjoin (𝓞 cyclotomicEightField) {ω} =
      (⊤ : Subalgebra (𝓞 cyclotomicEightField) (𝓞 L)) := by
    rw [eq_top_iff]; intro x _
    have hx : x ∈ Algebra.adjoin ℤ
        {algebraMap (𝓞 cyclotomicEightField) (𝓞 L) zeta8, ω} :=
      hadj_union.symm ▸ Algebra.mem_top
    refine Algebra.adjoin_induction ?_ ?_ (fun a b _ _ ha hb ↦ add_mem ha hb)
      (fun a b _ _ ha hb ↦ mul_mem ha hb) hx
    · rintro y (rfl | rfl)
      · exact Subalgebra.algebraMap_mem _ (zeta8 : 𝓞 cyclotomicEightField)
      · exact Algebra.subset_adjoin rfl
    · intro r
      have htower : algebraMap ℤ (𝓞 L) r =
          algebraMap (𝓞 cyclotomicEightField) (𝓞 L)
            (algebraMap ℤ (𝓞 cyclotomicEightField) r) :=
        IsScalarTower.algebraMap_apply ℤ (𝓞 cyclotomicEightField) (𝓞 L) r
      rw [htower]; exact Subalgebra.algebraMap_mem _ _
  have hfin_KL : Module.finrank cyclotomicEightField L = 2 :=
    finrank_triquadraticField_over_cyclotomicEightField hodd hsf hgt
  have hω_notMem : (ω : L) ∉ Set.range (algebraMap cyclotomicEightField L) := by
    rintro ⟨z, hz⟩
    have hsq_mem : sqeL ∈ K_sub := by
      have hsq_eq : sqeL = 2 * (ω : L) - 1 := Subtype.ext (by
        change csqrtInt e = 2 * ((ω : L) : ℂ) - 1; rw [hω]; ring)
      rw [hsq_eq, ← hz]
      refine sub_mem (mul_mem (ofNat_mem _ 2) ⟨z, rfl⟩) (one_mem _)
    have hF_le : F_sub ≤ K_sub := IntermediateField.adjoin_simple_le_iff.mpr hsq_mem
    have hbot : F_sub = ⊥ := by rw [← hdisj.inf_eq_bot, inf_comm, inf_of_le_left hF_le]
    rw [hbot, IntermediateField.finrank_bot] at hF_fin; omega
  let c : ℤ := (1 - e) / 4
  have hc4 : 4 * c = 1 - e := by omega
  have hmin_K : minpoly cyclotomicEightField (ω : L) =
      X ^ 2 - X + C (c : cyclotomicEightField) := by
    have haeval : aeval (ω : L) (X ^ 2 - X + C (c : cyclotomicEightField)) = 0 := by
      rw [map_add, map_sub, map_pow, aeval_X, aeval_C]
      apply Subtype.ext
      have hcC : ((algebraMap cyclotomicEightField L (c : cyclotomicEightField)) : ℂ) = (c : ℂ) :=
        by simp
      change ((ω : L) : ℂ) ^ 2 - ((ω : L) : ℂ) +
        ((algebraMap cyclotomicEightField L (c : cyclotomicEightField)) : ℂ) = 0
      rw [hcC, hω]
      have hsq : csqrtInt e ^ 2 = (e : ℂ) := csqrtInt_sq e
      have hcC4 : (4 : ℂ) * (c : ℂ) = 1 - (e : ℂ) := by exact_mod_cast hc4
      linear_combination (1 / 4 : ℂ) * hsq + (1 / 4 : ℂ) * hcC4
    have hmonic : (X ^ 2 - X + C (c : cyclotomicEightField)).Monic := by monicity!
    have hdeg2 : (X ^ 2 - X + C (c : cyclotomicEightField)).natDegree = 2 := by compute_degree!
    have hint : IsIntegral cyclotomicEightField (ω : L) := (ω.isIntegral_coe).tower_top
    have h2le : 2 ≤ (minpoly cyclotomicEightField (ω : L)).natDegree :=
      (minpoly.two_le_natDegree_iff hint).mpr hω_notMem
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmonic
      (minpoly.dvd cyclotomicEightField (ω : L) haeval) (by rw [hdeg2]; exact h2le)).symm
  have hmin_OK : minpoly (𝓞 cyclotomicEightField) ω =
      X ^ 2 - X + C (c : 𝓞 cyclotomicEightField) := by
    have hfrac := minpoly.isIntegrallyClosed_eq_field_fractions
      cyclotomicEightField L (IsIntegralClosure.isIntegral (𝓞 cyclotomicEightField) L ω)
    apply Polynomial.map_injective (algebraMap (𝓞 cyclotomicEightField) cyclotomicEightField)
      NumberField.RingOfIntegers.coe_injective
    rw [← hfrac]
    change minpoly cyclotomicEightField (ω : L) = _
    rw [hmin_K]; simp [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow]
  have hdiff := TauCeti.differentIdeal_eq_span_aeval_derivative_minpoly
    (𝓞 cyclotomicEightField) cyclotomicEightField L (𝓞 L) ω hadj_OK
  rw [hmin_OK] at hdiff
  have hder : aeval ω (derivative (X ^ 2 - X + C (c : 𝓞 cyclotomicEightField))) = 2 * ω - 1 := by
    rw [derivative_add, derivative_sub, derivative_C, add_zero, derivative_X,
      show (X : (𝓞 cyclotomicEightField)[X]) ^ 2 = X * X by rw [sq], derivative_mul, derivative_X]
    simp only [map_sub, map_add, map_mul, aeval_X, aeval_one]; ring
  rw [hder] at hdiff
  rw [TauCeti.relDiscr_def, hdiff, Ideal.relNorm_singleton]
  let α : 𝓞 L := 2 * ω - 1
  have hαC : ((α : L) : ℂ) = csqrtInt e := by
    change (((2 * ω - 1 : 𝓞 L) : L) : ℂ) = csqrtInt e
    have hmap : (((2 * ω - 1 : 𝓞 L) : L) : ℂ) = 2 * ((ω : L) : ℂ) - 1 := by
      rw [NumberField.RingOfIntegers.coe_eq_algebraMap, map_sub, map_mul, map_one, map_ofNat]; rfl
    rw [hmap, hω]; ring
  have hα_notMem : (α : L) ∉ Set.range (algebraMap cyclotomicEightField L) := by
    rintro ⟨z, hz⟩
    apply hω_notMem
    refine ⟨(z + 1) / 2, ?_⟩
    apply Subtype.ext
    have hz' : cyclotomicEightField.val.toRingHom z = ((α : L) : ℂ) := congrArg Subtype.val hz
    change cyclotomicEightField.val.toRingHom ((z + 1) / 2) = ((ω : L) : ℂ)
    rw [map_div₀, map_add, map_one, map_ofNat, hω, hz', hαC]; ring
  have hα_sq : (α : L) ^ 2 = algebraMap cyclotomicEightField L (e : cyclotomicEightField) := by
    apply Subtype.ext; change ((α : L) : ℂ) ^ 2 = (e : ℂ); rw [hαC, csqrtInt_sq]
  have hadj_α : Algebra.adjoin cyclotomicEightField {(α : L)} = ⊤ := by
    rw [← IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
      (fun y _ ↦ Algebra.IsAlgebraic.isAlgebraic y)]
    refine IntermediateField.eq_of_le_of_finrank_eq le_top ?_
    rw [IntermediateField.finrank_top', hfin_KL]
    refine TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hα_sq ?_
    rintro ⟨z, hz⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hα_sq, hz, map_mul, sq] :
        (α : L) ^ 2 = (algebraMap cyclotomicEightField L z) ^ 2) with h | h
    · exact hα_notMem ⟨z, h.symm⟩
    · exact hα_notMem ⟨-z, by rw [map_neg, ← h]⟩
  have hint_α : IsIntegral cyclotomicEightField (α : L) := (α.isIntegral_coe).tower_top
  let pb := PowerBasis.ofAdjoinEqTop' hint_α hadj_α
  have hpb_norm := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
  have hmin_α : minpoly cyclotomicEightField (α : L) = X ^ 2 - C (e : cyclotomicEightField) := by
    have haev : aeval (α : L) (X ^ 2 - C (e : cyclotomicEightField)) = 0 := by
      rw [map_sub, map_pow, aeval_X, aeval_C, hα_sq, sub_self]
    have h2le : 2 ≤ (minpoly cyclotomicEightField (α : L)).natDegree :=
      (minpoly.two_le_natDegree_iff hint_α).mpr hα_notMem
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint_α)
      (Polynomial.monic_X_pow_sub_C _ two_ne_zero)
      (minpoly.dvd cyclotomicEightField (α : L) haev)
      (by rw [Polynomial.natDegree_X_pow_sub_C]; exact h2le)).symm
  have hpb_dim : pb.dim = 2 := by rw [← pb.finrank, hfin_KL]
  rw [PowerBasis.ofAdjoinEqTop'_gen, hpb_dim, hmin_α] at hpb_norm
  have hnorm_α : Algebra.norm cyclotomicEightField (α : L) = -(e : cyclotomicEightField) := by
    simpa using hpb_norm
  have hintNorm : Algebra.intNorm (𝓞 cyclotomicEightField) (𝓞 L) α =
      -(e : 𝓞 cyclotomicEightField) := by
    apply NumberField.RingOfIntegers.coe_injective
    rw [Algebra.algebraMap_intNorm (L := L)]
    change Algebra.norm cyclotomicEightField (α : L) = _
    rw [hnorm_α, map_neg, map_intCast]
  rw [hintNorm]
  rcases he with rfl | rfl
  · exact Ideal.span_singleton_neg (e : 𝓞 cyclotomicEightField)
  · simp

/-- **Corollary 2.2(2) — Ring of integers of $L_d$ for $d \equiv 1 \pmod 4$:**
$\mathcal{O}_{L_d} = \mathbb{Z}[\zeta_8, \frac{1 + \sqrt{d}}{2}]$. -/
theorem ringOfIntegers_triquadraticField_eq_adjoin_of_mod_four_eq_one {d : ℤ}
    (hodd : Odd d) (hsf : Squarefree d) (hgt : 1 < d.natAbs) (hd4 : d % 4 = 1) :
    Algebra.adjoin ℤ
      {algebraMap (𝓞 cyclotomicEightField) (𝓞 (triquadraticField d)) zeta8,
        halfSqrtTriquadratic d hd4} = ⊤ :=
  (ringOfIntegers_and_relDiscr_of_half_gen hodd hsf hgt (.inl rfl) hd4
    (halfSqrtTriquadratic d hd4) (coe_halfSqrtTriquadratic d hd4)).1

/-- **Corollary 2.2(2) — Ring of integers of $L_d$ for $d \equiv 3 \pmod 4$:**
$\mathcal{O}_{L_d} = \mathbb{Z}[\zeta_8, \frac{1 + \sqrt{-d}}{2}]$. -/
theorem ringOfIntegers_triquadraticField_eq_adjoin_of_mod_four_eq_three {d : ℤ}
    (hodd : Odd d) (hsf : Squarefree d) (hgt : 1 < d.natAbs) (hd4 : d % 4 = 3) :
    Algebra.adjoin ℤ
      {algebraMap (𝓞 cyclotomicEightField) (𝓞 (triquadraticField d)) zeta8,
        halfNegSqrtTriquadratic d hd4} = ⊤ :=
  (ringOfIntegers_and_relDiscr_of_half_gen hodd hsf hgt (.inr rfl) (by omega)
    (halfNegSqrtTriquadratic d hd4) (coe_halfNegSqrtTriquadratic d hd4)).1

/-- **Proposition 2.1:** for odd squarefree $d$ with
$\lvert d \rvert > 1$, $\delta_{L_d/K} = (d)\mathcal{O}_K$. -/
theorem relDiscr_triquadraticField {d : ℤ} (hodd : Odd d) (hsf : Squarefree d)
    (hgt : 1 < d.natAbs) :
    TauCeti.relDiscr (𝓞 cyclotomicEightField) (𝓞 (triquadraticField d)) =
      Ideal.span {(d : 𝓞 cyclotomicEightField)} := by
  have hmod : d % 4 = 1 ∨ d % 4 = 3 := by obtain ⟨k, rfl⟩ := hodd; omega
  rcases hmod with h1 | h3
  · exact (ringOfIntegers_and_relDiscr_of_half_gen hodd hsf hgt (.inl rfl) h1
      (halfSqrtTriquadratic d h1) (coe_halfSqrtTriquadratic d h1)).2
  · exact (ringOfIntegers_and_relDiscr_of_half_gen hodd hsf hgt (.inr rfl) (by omega)
      (halfNegSqrtTriquadratic d h3) (coe_halfNegSqrtTriquadratic d h3)).2

/-! ### 3. Number of primes of $\mathcal{O}_K$ ramified in $L_d$ ($t_d = 2(q + r)$) -/

private lemma orderOf_zmod8_of_sq_eq_one {z : ZMod 8} (hz1 : z ≠ 1) (hsq : z ^ 2 = 1) :
    orderOf z = 2 := orderOf_eq_prime hsq hz1

/-- For an odd prime $p$, the number of prime ideals of $\mathcal{O}_K$ lying over $p$ is $4$ if
$p \equiv 1 \pmod 8$ and $2$ otherwise. -/
theorem ncard_primesOver_cyclotomicEightField {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 cyclotomicEightField)).ncard =
      if p % 8 = 1 then 4 else 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hndvd : ¬ p ∣ 8 := fun h ↦ hp2 ((Nat.dvd_prime Nat.prime_two).mp
    (hp.dvd_of_dvd_pow (by simpa using h : p ∣ 2 ^ 3)) |>.resolve_left hp.ne_one)
  have hmul := TauCeti.NumberField.ncard_primesOver_mul_orderOf_eq_totient
    (K := cyclotomicEightField) (m := 8) p hndvd
  rw [show Nat.totient 8 = 4 by decide, ← ZMod.natCast_mod p 8] at hmul
  have hodd : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr hp2
  have hmod8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases hmod8 with h | h | h | h <;> rw [h] at hmul ⊢
  · simpa only [Nat.cast_one, orderOf_one, mul_one, ↓reduceIte] using hmul
  · rw [orderOf_zmod8_of_sq_eq_one (by decide) (by decide)] at hmul
    simp only [OfNat.ofNat_ne_one, ↓reduceIte]; omega
  · rw [orderOf_zmod8_of_sq_eq_one (by decide) (by decide)] at hmul
    simp only [OfNat.ofNat_ne_one, ↓reduceIte]; omega
  · rw [orderOf_zmod8_of_sq_eq_one (by decide) (by decide)] at hmul
    simp only [OfNat.ofNat_ne_one, ↓reduceIte]; omega

/-- A height-one prime $v$ of $\mathcal{O}_K$ belongs to `ramifiedSupport K L_d` iff $d \in v$. -/
theorem mem_ramifiedSupport_triquadraticField_iff {d : ℤ} (hodd : Odd d) (hsf : Squarefree d)
    (hgt : 1 < d.natAbs) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 cyclotomicEightField)) :
    v ∈ TauCeti.NumberField.ramifiedSupport cyclotomicEightField (triquadraticField d) ↔
      (d : 𝓞 cyclotomicEightField) ∈ v.asIdeal := by
  rw [TauCeti.NumberField.mem_ramifiedSupport, relDiscr_triquadraticField hodd hsf hgt,
    Ideal.dvd_span_singleton]

/-- **Theorem 2.3:** for odd squarefree $d$ with
$\lvert d \rvert > 1$, the number of primes of $\mathcal{O}_K$ ramified in $L_d$ is $2(q + r)$,
where $r$ is the number of prime divisors of $d$ and $q$ is the number of prime divisors of $d$
congruent to $1 \pmod 8$. -/
theorem card_ramifiedSupport_triquadraticField {d : ℤ} (hodd : Odd d) (hsf : Squarefree d)
    (hgt : 1 < d.natAbs) :
    (TauCeti.NumberField.ramifiedSupport cyclotomicEightField (triquadraticField d)).card =
      2 * ((d.natAbs.primeFactors.filter (· % 8 = 1)).card + d.natAbs.primeFactors.card) := by
  classical
  set T : Finset ℕ := d.natAbs.primeFactors
  have hT : ∀ p ∈ T, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  set S : Finset (Ideal (𝓞 cyclotomicEightField)) :=
    T.biUnion (fun p ↦ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)})
      (𝓞 cyclotomicEightField))
  have himg : (TauCeti.NumberField.ramifiedSupport cyclotomicEightField
      (triquadraticField d)).image IsDedekindDomain.HeightOneSpectrum.asIdeal = S := by
    ext P; rw [Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [mem_ramifiedSupport_triquadraticField_iff hodd hsf hgt v] at hv
      have _ : v.asIdeal.IsPrime := v.isPrime; have _ : NeZero v.asIdeal := ⟨v.ne_bot⟩
      let p : ℕ := Ideal.absNorm (v.asIdeal.under ℤ)
      have hp : p.Prime := Nat.absNorm_under_prime v.asIdeal
      have hover : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := Int.liesOver_span_absNorm v.asIdeal
      have hpd : (p : ℤ) ∣ d := (Int.cast_mem_ideal_iff (I := v.asIdeal)).mp hv
      have hpT : p ∈ T := Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp hpd, by omega⟩
      exact (TauCeti.NumberField.mem_biUnion_primesOverFinset_iff hT).mpr ⟨p, hpT, v.isPrime, hover⟩
    · intro hP
      obtain ⟨p, hpT, hP_prime, hP_over⟩ :=
        (TauCeti.NumberField.mem_biUnion_primesOverFinset_iff hT).mp hP
      have hp : p.Prime := hT p hpT
      have hP_ne_bot : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot (p := Ideal.span {(p : ℤ)})
        (by simpa [Ideal.span_singleton_eq_bot] using hp.ne_zero) P
      refine ⟨⟨P, hP_prime, hP_ne_bot⟩, ?_, rfl⟩
      rw [mem_ramifiedSupport_triquadraticField_iff hodd hsf hgt]
      obtain ⟨k, rfl⟩ := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hpT)
      have hp_mem : (p : 𝓞 cyclotomicEightField) ∈ P := by
        have hmem_span : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.mem_span_singleton_self _
        rw [hP_over.over] at hmem_span; simpa using hmem_span
      rw [Int.cast_mul, Int.cast_natCast]; exact P.mul_mem_right _ hp_mem
  have hcard_eq :
      (TauCeti.NumberField.ramifiedSupport cyclotomicEightField (triquadraticField d)).card =
        S.card := by
    rw [← Finset.card_image_of_injOn
      (fun _ _ _ _ h ↦ IsDedekindDomain.HeightOneSpectrum.ext h), himg]
  rw [hcard_eq, TauCeti.NumberField.card_biUnion_primesOverFinset hT]
  have hterm : ∀ p ∈ T,
      (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 cyclotomicEightField)).ncard =
        2 + if p % 8 = 1 then 2 else 0 := fun p hpT ↦ by
    have hp2 : p ≠ 2 := fun h ↦ by
      subst h
      have h2d : (2 : ℤ) ∣ d := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hpT)
      have := Int.odd_iff.mp hodd; omega
    rw [ncard_primesOver_cyclotomicEightField (hT p hpT) hp2]; split_ifs <;> omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    mul_comm T.card 2, ← Finset.sum_filter (p := fun p ↦ p % 8 = 1), Finset.sum_const,
    smul_eq_mul, mul_comm _ 2, ← mul_add, add_comm T.card _]

end Papers.arxiv_1905_01225
