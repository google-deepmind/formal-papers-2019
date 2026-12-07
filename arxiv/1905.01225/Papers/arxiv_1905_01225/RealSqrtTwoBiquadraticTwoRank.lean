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
import PaperLib.NumberTheory.RamificationInertia.PrimeSplitting
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Papers.arxiv_1905_01225.Ambiguous
import Papers.arxiv_1905_01225.Discriminant
import Papers.arxiv_1905_01225.NormResidue
import Papers.arxiv_1905_01225.RelativeChevalley
import Papers.arxiv_1905_01225.UnitGroup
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
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt2.Units
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Biquadratic $2$-Class Numbers and $2$-Ranks Over $\mathbb{Q}(\sqrt{2})$

Formalizes Kučera's odd class number theorem for $L_p^+ = \mathbb{Q}(\sqrt{2}, \sqrt{p})$
($p \equiv 1 \pmod 8$, $(2/p)_4 \ne (p/2)_4$) and McCall–Parry–Ranalli Proposition 2 for
$\mathbb{Q}(\sqrt{2}, \sqrt{-pq})$ and $\mathbb{Q}(\sqrt{2}, \sqrt{-q_1 q_2})$ used in
Section 5 of Azizi–Chems-Eddin–Zekhnini (`arXiv:1905.01225v4`).

## Main declarations

- `Papers.arxiv_1905_01225.odd_classNumber_biquadraticSqrtTwo_of_biquadResidue_ne`:
  Kučera's $h_2(\mathbb{Q}(\sqrt{2}, \sqrt{p})) = 1$ theorem.
- `Papers.arxiv_1905_01225.twoRank_biquadraticSqrtTwo_neg_mul_of_mod_eight_five_seven`,
  `Papers.arxiv_1905_01225.twoRank_biquadraticSqrtTwo_neg_mul_of_mod_eight_three_seven`:
  McCall–Parry–Ranalli Proposition 2 $2$-ranks for $\mathbb{Q}(\sqrt{2}, \sqrt{-pq})$ and
  $\mathbb{Q}(\sqrt{2}, \sqrt{-q_1 q_2})$.

## Source correspondence

- `main.tex` (`arXiv:1905.01225v4`):
  - Section 5.3, proof of Proposition 5.8 (`\cite[Theorem 2]{kuvcera1995parity}`, lines 715–717).
  - Section 5.4, proofs of Theorems 5.16–5.17 (`\cite[Proposition 2]{mccall1995imaginary}`,
    lines 976, 996).
-/

public section

namespace Papers.arxiv_1905_01225

open IntermediateField IsDedekindDomain Module NumberField NumberField.InfinitePlace
  NumberField.Units Polynomial
open scoped NumberField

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


/-! ### 5. Kučera (1995) and McCall–Parry–Ranalli Proposition 2 over $\mathbb{Q}(\sqrt{2})$ -/

private lemma csqrtInt_two : csqrtInt 2 = ((Real.sqrt 2 : ℝ) : ℂ) := by
  rw [csqrtInt_of_nonneg (by decide)]; rfl

private lemma sqrt2_setup :
    let F₂ := quadraticSubfield 2
    Module.finrank ℚ F₂ = 2 ∧ NumberField.discr F₂ = 8 ∧ IsGalois ℚ F₂ ∧
      IsTotallyReal F₂ ∧ IsPrincipalIdealRing (𝓞 F₂) ∧
      2 ∈ NumberField.ramifiedPrimes F₂ ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 → p ∉ NumberField.ramifiedPrimes F₂) ∧
      ∃ θ : 𝓞 F₂, minpoly ℤ θ = X ^ 2 - C 2 ∧ Algebra.adjoin ℚ {(θ : F₂)} = ⊤ ∧
        ((θ : F₂) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by
  intro F₂
  obtain ⟨hF2, hF_discr, hF_gal⟩ := quadraticSubfield_props Int.prime_two.squarefree (by decide)
  rw [TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one (by omega)] at hF_discr
  have hF_real : IsTotallyReal F₂ :=
    NumberField.IsTotallyReal.of_zero_lt_discr (by rw [hF_discr]; norm_num) (by rw [hF2]; norm_num)
  have hF_pid : IsPrincipalIdealRing (𝓞 F₂) :=
    TauCeti.NumberField.isPrincipalIdealRing_of_finrank_eq_two_of_natAbs_discr_le_nine
      hF2 (by rw [hF_discr]; decide)
  have h2F : 2 ∈ NumberField.ramifiedPrimes F₂ :=
    (NumberField.mem_ramifiedPrimes_iff_dvd_discr Nat.prime_two).mpr (by rw [hF_discr]; decide)
  have hodd_F : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∉ NumberField.ramifiedPrimes F₂ := fun p hp hp2 h ↦ by
    rw [NumberField.mem_ramifiedPrimes_iff_dvd_discr hp, hF_discr] at h
    have hdvd : p ∣ 2 ^ 3 := by
      have h0 := Int.dvd_natAbs.mpr h
      rw [← Int.natCast_dvd_natCast]
      simpa using h0
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd with ⟨k, hk3, hk⟩
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl
    · simp only [pow_zero] at hk; exact hp.ne_one hk
    · simp only [pow_one] at hk; exact hp2 hk
    · rw [hk] at hp; exact absurd hp (by decide)
    · rw [hk] at hp; exact absurd hp (by decide)
  let r2_K : F₂ := ⟨((Real.sqrt 2 : ℝ) : ℂ), by
    rw [← csqrtInt_two]; exact IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  have hr2_sq : r2_K ^ 2 = algebraMap ℤ F₂ 2 := Subtype.ext (by
    change (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = ((2 : ℤ) : ℂ)
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num)
  have hr2_nsq : ¬ IsSquare ((2 : ℤ) : ℚ) :=
    not_isSquare_intCast_of_squarefree_of_ne_one Int.prime_two.squarefree (by decide)
  let θ : 𝓞 F₂ := NumberField.integralSqrt hr2_sq
  have hmin : minpoly ℤ θ = X ^ 2 - C 2 := NumberField.minpoly_integralSqrt hr2_sq hr2_nsq
  have hgen : Algebra.adjoin ℚ {(θ : F₂)} = ⊤ :=
    TauCeti.Multiquadratic.adjoin_integralSqrt_eq_top hF2 hr2_sq hr2_nsq
  have hθC : ((θ : F₂) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by
    simp [θ, r2_K, NumberField.algebraMap_integralSqrt]
  exact ⟨hF2, hF_discr, hF_gal, hF_real, hF_pid, h2F, hodd_F, θ, hmin, hgen, hθC⟩

private lemma sqrt2_units_square_cosets :
    let F₂ := quadraticSubfield 2
    ∀ u : (𝓞 F₂)ˣ, ∃ s : (𝓞 F₂)ˣ, ∃ θ : 𝓞 F₂, ∃ eps2F₂ : (𝓞 F₂)ˣ,
      minpoly ℤ θ = X ^ 2 - C 2 ∧ (eps2F₂ : 𝓞 F₂) = 1 + θ ∧
        ((θ : F₂) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) ∧
        (u = s ^ 2 * 1 ∨ u = s ^ 2 * (-1) ∨ u = s ^ 2 * eps2F₂ ∨ u = s ^ 2 * (-eps2F₂)) := by
  intro F₂ u
  obtain ⟨hF2, -, -, hF_real, -, -, -, θF, hminF, hgenF, hθFC⟩ := sqrt2_setup
  let eps2F₂ : (𝓞 F₂)ˣ := Units.mkOfMulEqOne (1 + θF) (θF - 1)
    (TauCeti.NumberField.Sqrt2.one_add_mul_sub_one_eq_one hminF)
  have htors : NumberField.Units.torsion F₂ ≤ Subgroup.closure {(-1 : (𝓞 F₂)ˣ)} := by
    intro g hg
    have hg_sq : g ^ 2 = 1 := by
      have hcard := TauCeti.Multiquadratic.torsionOrder_eq_two_of_isTotallyReal F₂
      rw [NumberField.Units.torsionOrder] at hcard
      have hord := Subgroup.orderOf_dvd_natCard (s := NumberField.Units.torsion F₂) hg
      rw [hcard] at hord
      obtain ⟨k, hk⟩ := hord
      rw [show (2 : ℕ) = orderOf g * k from hk, pow_mul, pow_orderOf_eq_one, one_pow]
    have hgO : (g : 𝓞 F₂) ^ 2 = 1 := by
      have h := congrArg (fun x : (𝓞 F₂)ˣ ↦ (x : 𝓞 F₂)) hg_sq; simpa [pow_two] using h
    rcases sq_eq_one_iff.mp hgO with h1 | hm1
    · rw [show g = 1 from Units.ext h1]; exact one_mem _
    · rw [show g = -1 from Units.ext hm1]; exact Subgroup.subset_closure rfl
  have htop : Subgroup.closure ({-1, eps2F₂} : Set (𝓞 F₂)ˣ) = ⊤ := by
    rw [eq_top_iff, ← TauCeti.NumberField.Sqrt2.closure_sup_torsion_eq_top hminF hgenF
      (u := eps2F₂) rfl]
    exact sup_le (Subgroup.closure_mono (by simp))
      (htors.trans (Subgroup.closure_mono (by simp)))
  have hsq_mul : ∀ a b : (𝓞 F₂)ˣ, (a * b) ^ 2 = a ^ 2 * b ^ 2 := fun a b ↦ mul_pow a b 2
  let H : Subgroup (𝓞 F₂)ˣ :=
    { carrier := {y | ∃ s : (𝓞 F₂)ˣ,
        y = s ^ 2 * 1 ∨ y = s ^ 2 * (-1) ∨ y = s ^ 2 * eps2F₂ ∨ y = s ^ 2 * (-eps2F₂)}
      one_mem' := ⟨1, .inl (by simp)⟩
      mul_mem' := by
        rintro a b ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
        rcases hs₁ with rfl | rfl | rfl | rfl <;> rcases hs₂ with rfl | rfl | rfl | rfl
        · exact ⟨s₁ * s₂, .inl (by rw [mul_one, mul_one, mul_one, mul_pow])⟩
        · exact ⟨s₁ * s₂, .inr (.inl (by rw [mul_one, mul_pow, mul_assoc]))⟩
        · exact ⟨s₁ * s₂, .inr (.inr (.inl (by rw [mul_one, mul_pow, mul_assoc])))⟩
        · exact ⟨s₁ * s₂, .inr (.inr (.inr (by rw [mul_one, mul_pow, mul_assoc])))⟩
        · refine ⟨s₁ * s₂, .inr (.inl ?_)⟩
          rw [mul_one, mul_pow]; ac_rfl
        · refine ⟨s₁ * s₂, .inl ?_⟩
          rw [mul_one, mul_pow, mul_mul_mul_comm, show (-1 : (𝓞 F₂)ˣ) * (-1) = 1 by simp, mul_one]
        · refine ⟨s₁ * s₂, .inr (.inr (.inr ?_))⟩
          rw [mul_pow, mul_mul_mul_comm, show (-1 : (𝓞 F₂)ˣ) * eps2F₂ = -eps2F₂ by simp]
        · refine ⟨s₁ * s₂, .inr (.inr (.inl ?_))⟩
          rw [mul_pow, mul_mul_mul_comm, show (-1 : (𝓞 F₂)ˣ) * (-eps2F₂) = eps2F₂ by simp]
        · refine ⟨s₁ * s₂, .inr (.inr (.inl ?_))⟩
          rw [mul_one, mul_pow]; ac_rfl
        · refine ⟨s₁ * s₂, .inr (.inr (.inr ?_))⟩
          rw [mul_pow, mul_mul_mul_comm, show eps2F₂ * (-1) = -eps2F₂ by simp]
        · refine ⟨s₁ * s₂ * eps2F₂, .inl ?_⟩
          rw [mul_one, mul_pow, mul_pow, mul_mul_mul_comm, ← pow_two]
        · refine ⟨s₁ * s₂ * eps2F₂, .inr (.inl ?_)⟩
          rw [mul_pow, mul_pow, mul_mul_mul_comm, mul_neg, ← pow_two, neg_eq_neg_one_mul]
          ac_rfl
        · refine ⟨s₁ * s₂, .inr (.inr (.inr ?_))⟩
          rw [mul_one, mul_pow]; ac_rfl
        · refine ⟨s₁ * s₂, .inr (.inr (.inl ?_))⟩
          rw [mul_pow, mul_mul_mul_comm, show (-eps2F₂) * (-1) = eps2F₂ by simp]
        · refine ⟨s₁ * s₂ * eps2F₂, .inr (.inl ?_)⟩
          rw [mul_pow, mul_pow, mul_mul_mul_comm, neg_mul, ← pow_two, neg_eq_neg_one_mul]
          ac_rfl
        · refine ⟨s₁ * s₂ * eps2F₂, .inl ?_⟩
          rw [mul_one, mul_pow, mul_pow, mul_mul_mul_comm, neg_mul_neg, ← pow_two]
      inv_mem' := by
        rintro a ⟨s, hs⟩
        rcases hs with rfl | rfl | rfl | rfl
        · exact ⟨s⁻¹, .inl (by simp [inv_pow])⟩
        · exact ⟨s⁻¹, .inr (.inl (by
            rw [mul_inv, inv_pow, show (-1 : (𝓞 F₂)ˣ)⁻¹ = -1 by simp, mul_comm]))⟩
        · refine ⟨s⁻¹ * eps2F₂⁻¹, .inr (.inr (.inl ?_))⟩
          rw [mul_inv, mul_pow, ← inv_pow, mul_assoc (s⁻¹ ^ 2), pow_two (eps2F₂⁻¹),
            mul_assoc (eps2F₂⁻¹), inv_mul_cancel, mul_one]
        · refine ⟨s⁻¹ * eps2F₂⁻¹, .inr (.inr (.inr ?_))⟩
          rw [mul_inv, mul_pow, ← inv_pow,
            show (-eps2F₂ : (𝓞 F₂)ˣ)⁻¹ = -(eps2F₂⁻¹) by simp,
            mul_neg, mul_neg, mul_assoc (s⁻¹ ^ 2), pow_two (eps2F₂⁻¹),
            mul_assoc (eps2F₂⁻¹), inv_mul_cancel, mul_one] }
  have hH_top : H = ⊤ := by
    rw [eq_top_iff, ← htop, Subgroup.closure_le]
    rintro y (rfl | rfl)
    · exact ⟨1, .inr (.inl (by simp))⟩
    · exact ⟨1, .inr (.inr (.inl (by simp)))⟩
  obtain ⟨s, hs⟩ := hH_top.symm ▸ Subgroup.mem_top u
  exact ⟨s, θF, eps2F₂, hminF, rfl, hθFC, hs⟩

private lemma isTotallyReal_biquadraticSqrtTwo {m : ℤ} (hm : 0 ≤ m) :
    IsTotallyReal (biquadraticSqrtTwo m) := by
  let E := biquadraticSqrtTwo m
  refine ⟨fun w ↦ ?_⟩
  rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
  let r2E : E := ⟨((Real.sqrt 2 : ℝ) : ℂ), IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let rmE : E := ⟨csqrtInt m, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  have hE_top : IntermediateField.adjoin ℚ ({r2E, rmE} : Set E) = ⊤ := by
    apply IntermediateField.map_injective E.val
    have hmap : (⊤ : IntermediateField ℚ E).map E.val = E := by
      ext z; simp [IntermediateField.mem_map]
    rw [IntermediateField.adjoin_map, hmap]; congr 1; ext z; simp [r2E, rmE]
  let L₀ : IntermediateField ℚ E :=
    { carrier := {x : E | starRingEnd ℂ (w.embedding x) = w.embedding x}
      zero_mem' := by simp
      one_mem' := by simp
      add_mem' := fun {x y} hx hy ↦ by
        change starRingEnd ℂ (w.embedding (x + y)) = _
        have hx' : starRingEnd ℂ (w.embedding x) = w.embedding x := hx
        have hy' : starRingEnd ℂ (w.embedding y) = w.embedding y := hy
        rw [map_add, map_add, hx', hy']
      mul_mem' := fun {x y} hx hy ↦ by
        change starRingEnd ℂ (w.embedding (x * y)) = _
        have hx' : starRingEnd ℂ (w.embedding x) = w.embedding x := hx
        have hy' : starRingEnd ℂ (w.embedding y) = w.embedding y := hy
        rw [map_mul, map_mul, hx', hy']
      inv_mem' := fun {x} hx ↦ by
        change starRingEnd ℂ (w.embedding x⁻¹) = _
        have hx' : starRingEnd ℂ (w.embedding x) = w.embedding x := hx
        rw [map_inv₀, map_inv₀, hx']
      algebraMap_mem' := fun q ↦ by simp }
  have hr2_sq : (w.embedding r2E) ^ 2 = ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 := by
    have hr2_e : r2E ^ 2 = (2 : E) := Subtype.ext (by
      change (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = ((2 : ℕ) : ℂ)
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num)
    rw [← map_pow, hr2_e, map_ofNat, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hrm_sq : (w.embedding rmE) ^ 2 = (csqrtInt m) ^ 2 := by
    have hrm_e : rmE ^ 2 = (m : E) := Subtype.ext (by
      change csqrtInt m ^ 2 = ((m : ℤ) : ℂ); simp [csqrtInt_sq])
    rw [← map_pow, hrm_e, map_intCast, csqrtInt_sq m]
  have hr2_mem : r2E ∈ L₀ := by
    change starRingEnd ℂ (w.embedding r2E) = w.embedding r2E
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr2_sq with h | h <;> simp [h]
  have hrm_mem : rmE ∈ L₀ := by
    change starRingEnd ℂ (w.embedding rmE) = w.embedding rmE
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hrm_sq with h | h <;>
      simp [h, csqrtInt_of_nonneg hm]
  have htop_le : (⊤ : IntermediateField ℚ E) ≤ L₀ := by
    rw [← hE_top, IntermediateField.adjoin_le_iff]
    rintro y (rfl | rfl) <;> assumption
  ext x
  exact htop_le IntermediateField.mem_top

/-- **Kučera (1995, `\cite[Theorem 2]{kuvcera1995parity}`):** for a prime $p \equiv 1 \pmod 8$
with $\left(\frac{2}{p}\right)_4 \ne \left(\frac{p}{2}\right)_4$, the real biquadratic field
$L_p^+ = \mathbb{Q}(\sqrt{2}, \sqrt{p})$ has odd class number ($h_2(L_p^+) = 1$). -/
theorem odd_classNumber_biquadraticSqrtTwo_of_biquadResidue_ne {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 1) (hne : biquadResidueTwo p ≠ biquadResidueAtTwo p) :
    twoClassNumber (biquadraticSqrtTwo p) = 1 := by
  classical
  have hp2 : p ≠ 2 := by omega
  have hp_sf : Squarefree (p : ℤ) := (Nat.prime_iff_prime_int.mp hp).squarefree
  have hp_ne1 : (p : ℤ) ≠ 1 := by exact_mod_cast hp.ne_one
  have hcop2p : IsCoprime (2 : ℤ) (p : ℤ) := Int.isCoprime_iff_nat_coprime.mpr
    ((Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm)
  have h2p_sf : Squarefree (2 * (p : ℤ)) :=
    squarefree_mul_iff.mpr ⟨hcop2p.isRelPrime, Int.prime_two.squarefree, hp_sf⟩
  have h2p_ne1 : 2 * (p : ℤ) ≠ 1 := by omega
  let F₂ := quadraticSubfield 2
  let E := biquadraticSqrtTwo p
  obtain ⟨hF2, hF_discr, hF_gal, hF_real, hF_pid, h2F, hodd_F, θF, hminF, hgenF, hθFC⟩ :=
    sqrt2_setup
  have hFE : F₂ ≤ E := by
    rw [IntermediateField.adjoin_le_iff]; rintro z rfl
    rw [csqrtInt_two]; exact IntermediateField.subset_adjoin ℚ _ (by simp)
  let _ : Algebra F₂ E := (IntermediateField.inclusion hFE).toAlgebra
  let _ : IsScalarTower ℚ F₂ E := IsScalarTower.of_algHom (IntermediateField.inclusion hFE)
  have hr2_sq : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = ((2 : ℤ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  obtain ⟨hE4, hE_gal⟩ := biquadratic_adjoin_props (m := 2) (d := p) hr2_sq
    Int.prime_two.squarefree (by decide) hp_sf hp_ne1 h2p_sf h2p_ne1
  change Module.finrank ℚ E = 4 at hE4
  change IsGalois ℚ E at hE_gal
  have _ : IsGalois ℚ E := hE_gal
  have _ : IsGalois F₂ E := IsGalois.tower_top_of_isGalois ℚ F₂ E
  have hEF2 : Module.finrank F₂ E = 2 := by
    have hmul := Module.finrank_mul_finrank ℚ F₂ E; rw [hF2, hE4] at hmul; omega
  have _ : IsTotallyReal E := isTotallyReal_biquadraticSqrtTwo (by omega)
  have hinf0 : {v : InfinitePlace F₂ | ¬ v.IsUnramifiedIn E}.ncard = 0 := by
    have hunr := NumberField.IsTotallyReal.isUnramifiedAtInfinitePlaces (k := F₂) (K := E)
    have hemp : {v : InfinitePlace F₂ | ¬ v.IsUnramifiedIn E} = ∅ := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      intro w _; exact hunr.isUnramified w
    rw [hemp, Set.ncard_empty]
  have hdiscr_E : NumberField.discr E = 64 * (p : ℤ) ^ 2 := by
    rw [discr_biquadratic_adjoin hr2_sq (csqrtInt_sq p) Int.prime_two.squarefree (by decide)
        hp_sf hp_ne1 h2p_sf h2p_ne1 rfl,
      TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one (by omega),
      TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_eq_one (by omega),
      TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one (by omega)]
    ring
  have hrel_absNorm : Ideal.absNorm (TauCeti.relDiscr (𝓞 F₂) (𝓞 E)) = p ^ 2 := by
    have hpow := NumberField.natAbs_discr_eq_pow_mul_absNorm_relDiscr F₂ E
    have hnat64 : (64 * (p : ℤ) ^ 2).natAbs = 64 * p ^ 2 := by
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]; norm_num
    rw [hEF2, hF_discr, hdiscr_E, show (8 : ℤ).natAbs ^ 2 = 64 by decide, hnat64] at hpow
    omega
  have hE_odd : ∀ q : ℕ, q.Prime → q ≠ 2 →
      (q ∈ NumberField.ramifiedPrimes E ↔ q ∈ ({p} : Finset ℕ)) := by
    intro q hq hq2
    rw [NumberField.mem_ramifiedPrimes_iff_dvd_discr hq, hdiscr_E, ← Int.dvd_natAbs,
      Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natCast_dvd_natCast,
      show (64 : ℤ).natAbs = 2 ^ 6 by decide,
      ((Nat.coprime_primes hq Nat.prime_two).mpr hq2 |>.pow_right 6).dvd_mul_left,
      Finset.mem_singleton]
    exact ⟨fun h ↦ (Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow h) |>.resolve_left hq.ne_one,
      fun h ↦ h ▸ dvd_pow_self p (by decide : 2 ≠ 0)⟩
  have ht_fin : (TauCeti.NumberField.ramifiedSupport F₂ E).card = 2 := by
    rw [card_ramifiedSupport_of_ramifiedPrimes_two hF2 h2F hodd_F
      (fun q hq ↦ by rw [Finset.mem_singleton.mp hq]; exact hp)
      (fun q hq ↦ by rw [Finset.mem_singleton.mp hq]; exact hp2) hE_odd,
      hrel_absNorm]
    have hndvd2 : ¬ 2 ∣ p ^ 2 := fun h2 ↦
      hp2 (((Nat.dvd_prime hp).mp (Nat.prime_two.dvd_of_dvd_pow h2)).resolve_left
        Nat.prime_two.ne_one |>.symm)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hndvd2), zero_add, Finset.sum_singleton]
    have _ : Fact p.Prime := ⟨hp⟩
    have hcop : ¬ (p : ℤ) ∣ (2 : ℤ) := fun hdvd ↦ by
      have := Int.natCast_dvd_natCast.mp hdvd
      exact hp2 (((Nat.dvd_prime Nat.prime_two).mp this).resolve_left hp.ne_one)
    have hiff := NumberField.ncard_primesOver_quadratic_iff hminF hgenF hp2 hcop
    rw [hF2, legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight] at hiff
    have hodd_p : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr hp2
    exact hiff.mpr (by simp [hodd_p, hp8])
  have hF2K : F₂ ≤ cyclotomicEightField := by
    rw [IntermediateField.adjoin_le_iff]; rintro z rfl
    rw [csqrtInt_two]; exact IntermediateField.subset_adjoin ℚ _ (by simp)
  let _ : Algebra F₂ cyclotomicEightField := (IntermediateField.inclusion hF2K).toAlgebra
  let _ : IsScalarTower ℚ F₂ cyclotomicEightField :=
    IsScalarTower.of_algHom (IntermediateField.inclusion hF2K)
  obtain ⟨P_K, hPK_prime, hPK_ne, hPK_over⟩ :=
    NumberField.exists_prime_ne_zero_liesOver (K := cyclotomicEightField) p hp
  let v_K : HeightOneSpectrum (𝓞 cyclotomicEightField) := ⟨P_K, hPK_prime, hPK_ne⟩
  have hpv_K : (p : 𝓞 cyclotomicEightField) ∈ v_K.asIdeal := by
    have hm : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.mem_span_singleton_self _
    rw [hPK_over.over] at hm; simpa using hm
  let v : HeightOneSpectrum (𝓞 F₂) := v_K.under (𝓞 F₂)
  have hv_as : v.asIdeal = v_K.asIdeal.under (𝓞 F₂) := rfl
  have hpv : (p : 𝓞 F₂) ∈ v.asIdeal := by
    change algebraMap (𝓞 F₂) (𝓞 cyclotomicEightField) (p : 𝓞 F₂) ∈ v_K.asIdeal
    simpa using hpv_K
  let _ : Field (𝓞 F₂ ⧸ v.asIdeal) := @Ideal.Quotient.field _ _ v.asIdeal v.isMaximal
  let _ : Field (𝓞 cyclotomicEightField ⧸ v_K.asIdeal) :=
    @Ideal.Quotient.field _ _ v_K.asIdeal v_K.isMaximal
  have hcard_F2 : Nat.card (𝓞 F₂ ⧸ v.asIdeal) = p := by
    have hcop : ¬ (p : ℤ) ∣ (2 : ℤ) := fun hdvd ↦ by
      have := Int.natCast_dvd_natCast.mp hdvd
      exact hp2 (((Nat.dvd_prime Nat.prime_two).mp this).resolve_left hp.ne_one)
    have h1 := natCard_quotient_of_quadratic_odd_prime hF2 hminF hgenF hp hp2 hcop
      (hodd_F p hp hp2) hpv
    have _ : Fact p.Prime := ⟨hp⟩
    rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight] at h1
    have hodd_p : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr hp2
    change Nat.card (𝓞 (quadraticSubfield 2) ⧸ v.asIdeal) = p
    simpa [hodd_p, hp8] using h1
  have hcard_K : Nat.card (𝓞 cyclotomicEightField ⧸ v_K.asIdeal) = p := by
    have _ : Fact p.Prime := ⟨hp⟩
    have _ : v_K.asIdeal.IsPrime := v_K.isPrime
    have _ : v_K.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hPK_over
    have _ : (Ideal.span {(p : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (Nat.prime_iff_prime_int.mp hp).ne_zero).mpr
        (Nat.prime_iff_prime_int.mp hp)
    have hcop_K : (NumberField.discr cyclotomicEightField).natAbs.Coprime p := by
      rw [discr_cyclotomicEightField, show (256 : ℤ).natAbs = 2 ^ 8 by decide]
      exact ((Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm).pow_left 8
    have hunr_K : Algebra.IsUnramifiedIn (𝓞 cyclotomicEightField) (Ideal.span {(p : ℤ)}) :=
      (NumberField.coprime_natAbs_discr_iff_isUnramifiedIn hp).mp hcop_K
    have he1_K : v_K.asIdeal.ramificationIdx ℤ = 1 :=
      (Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mp hunr_K) v_K.asIdeal hPK_over
    have hprod := Ideal.ramificationIdxIn_mul_inertiaDegIn_mul_ncard_primesOver
      ℤ ℚ cyclotomicEightField (𝓞 cyclotomicEightField) (Ideal.span {(p : ℤ)})
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx_of_isGalois ℤ ℚ cyclotomicEightField
          (𝓞 cyclotomicEightField) (Ideal.span {(p : ℤ)}) v_K.asIdeal,
        Ideal.inertiaDegIn_eq_inertiaDeg_of_isGalois ℤ ℚ cyclotomicEightField
          (𝓞 cyclotomicEightField) (Ideal.span {(p : ℤ)}) v_K.asIdeal,
        he1_K, one_mul, ncard_primesOver_cyclotomicEightField hp hp2,
        finrank_cyclotomicEightField] at hprod
    have hf_K : v_K.asIdeal.inertiaDeg ℤ = 1 := by simp only [hp8, ↓reduceIte] at hprod; omega
    have habs := (Ideal.absNorm_pow_inertiaDeg (Ideal.span {(p : ℤ)}) v_K.asIdeal).symm
    have hp_abs : (Ideal.span {(p : ℤ)}).absNorm = p := by simp
    rwa [hp_abs, hf_K, pow_one, Ideal.absNorm_eq_natCard] at habs
  let φ : 𝓞 F₂ ⧸ v.asIdeal →+* 𝓞 cyclotomicEightField ⧸ v_K.asIdeal :=
    Ideal.Quotient.lift v.asIdeal
      ((Ideal.Quotient.mk v_K.asIdeal).comp (algebraMap (𝓞 F₂) (𝓞 cyclotomicEightField)))
      (fun a ha ↦ (Ideal.Quotient.eq_zero_iff_mem).mpr ha)
  have _ : Finite (𝓞 F₂ ⧸ v.asIdeal) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_F2]; exact hp.ne_zero)
  have _ : Finite (𝓞 cyclotomicEightField ⧸ v_K.asIdeal) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_K]; exact hp.ne_zero)
  let _ : Fintype (𝓞 F₂ ⧸ v.asIdeal) := Fintype.ofFinite _
  let _ : Fintype (𝓞 cyclotomicEightField ⧸ v_K.asIdeal) := Fintype.ofFinite _
  let eRes : (𝓞 F₂ ⧸ v.asIdeal) ≃+* (𝓞 cyclotomicEightField ⧸ v_K.asIdeal) :=
    RingEquiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨φ.injective, by rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, hcard_F2, hcard_K]⟩)
  let eps2F₂ : (𝓞 F₂)ˣ := Units.mkOfMulEqOne (1 + θF) (θF - 1)
    (TauCeti.NumberField.Sqrt2.one_add_mul_sub_one_eq_one hminF)
  have hmap_eps2 : algebraMap (𝓞 F₂) (𝓞 cyclotomicEightField) (eps2F₂ : 𝓞 F₂) =
      (eps2 : 𝓞 cyclotomicEightField) := by
    apply NumberField.RingOfIntegers.coe_injective; apply Subtype.ext
    change (((eps2F₂ : 𝓞 F₂) : F₂) : ℂ) = ((eps2 : cyclotomicEightField) : ℂ)
    rw [coe_eps2]; change 1 + ((θF : F₂) : ℂ) = _; rw [hθFC]
  have hsq_transport : IsSquare (Ideal.Quotient.mk v.asIdeal (eps2F₂ : 𝓞 F₂)) ↔
      IsSquare (Ideal.Quotient.mk v_K.asIdeal (eps2 : 𝓞 cyclotomicEightField)) := by
    have he_eps2 : eRes (Ideal.Quotient.mk v.asIdeal (eps2F₂ : 𝓞 F₂)) =
        Ideal.Quotient.mk v_K.asIdeal (eps2 : 𝓞 cyclotomicEightField) := by
      change φ (Ideal.Quotient.mk v.asIdeal (eps2F₂ : 𝓞 F₂)) = _
      rw [Ideal.Quotient.lift_mk, RingHom.comp_apply, hmap_eps2]
    rw [← he_eps2]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨eRes c, by rw [← map_mul, ← hc]⟩,
      fun ⟨c, hc⟩ ↦ ⟨eRes.symm c, eRes.injective (by rw [map_mul, eRes.apply_symm_apply, hc])⟩⟩
  have hsym_ne1 :
      quadNormResidue v (ringOfIntegersUnit eps2F₂) (natUnit F₂ p hp.ne_zero) ≠ 1 := by
    have hq_eq : quadNormResidue v (ringOfIntegersUnit eps2F₂) (natUnit F₂ p hp.ne_zero) = 1 ↔
        IsSquare (Ideal.Quotient.mk v.asIdeal (eps2F₂ : 𝓞 F₂)) :=
      quadNormResidue_unit_prime_eq_one_iff_isSquare_gen hp hp2 (hodd_F p hp hp2) hpv eps2F₂
    rw [ne_eq, hq_eq, hsq_transport,
      ← quadNormResidue_unit_prime_eq_one_iff_isSquare hp hp2 hpv_K eps2,
      quadNormResidue_eps2_prime_eq_one_iff_of_mod_eight_eq_one hp hp8 hpv_K]
    exact hne
  have heps_notMem : eps2F₂ ∉ relUnitNormSubgroup F₂ E := by
    rw [mem_relUnitNormSubgroup_iff]
    rintro ⟨x, hx⟩
    have hx0 : x ≠ 0 := by
      rintro rfl; rw [Algebra.norm_zero] at hx
      exact (Units.map (algebraMap (𝓞 F₂) F₂).toMonoidHom eps2F₂).ne_zero hx.symm
    have hu : TauCeti.Algebra.normUnits F₂ (Units.mk0 x hx0) = ringOfIntegersUnit eps2F₂ :=
      Units.ext (by simpa using hx)
    have hprod := prod_primesOver_quadNormResidue_eq_norm v (Units.mk0 x hx0)
      (natUnit F₂ p hp.ne_zero)
    rw [hu] at hprod
    have h1 : (∏ᶠ B : {B : HeightOneSpectrum (𝓞 E) // B.asIdeal.LiesOver v.asIdeal},
        quadNormResidue B.1 (Units.mk0 x hx0)
          (Units.map (algebraMap F₂ E).toMonoidHom (natUnit F₂ p hp.ne_zero))) = 1 := by
      refine finprod_eq_one_of_forall_eq_one fun B ↦ ?_
      let θE : E := ⟨csqrtInt p, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
      have hθE0 : θE ≠ 0 := fun h0 ↦ hp.ne_zero <| by
        have hC := congrArg (fun z : E ↦ (z : ℂ)) h0
        change csqrtInt p = 0 at hC
        rw [csqrtInt_eq_zero_iff] at hC
        exact Int.natCast_eq_zero.mp hC
      have hθE_sq : (θE : E) ^ 2 = (p : E) := Subtype.ext (by simp [θE, csqrtInt_sq])
      rw [quadNormResidue_def]
      refine TauCeti.hilbertSymbol_eq_one_of_isSquare_right _
        ⟨B.1.unitAtFinitePlace (Units.mk0 θE hθE0), ?_⟩
      rw [← map_mul]
      congr 1
      exact Units.ext (by simp [Units.coe_map, coe_natUnit, ← sq, hθE_sq])
    rw [h1] at hprod
    exact hsym_ne1 hprod.symm
  have hidx_gt1 : 1 < (relUnitNormSubgroup F₂ E).index := by
    have hle := square_le_relUnitNormSubgroup hEF2
    have hpos : 0 < (relUnitNormSubgroup F₂ E).index := by
      have hfin_idx : Subgroup.FiniteIndex (Subgroup.square (𝓞 F₂)ˣ) := by
        rw [Subgroup.finiteIndex_iff,
          ← TauCeti.card_elementaryTwoQuotient_eq_index_square]
        have : Finite (TauCeti.ElementaryTwoQuotient (𝓞 F₂)ˣ) := by
          let q := TauCeti.elementaryTwoQuotientMk (G := (𝓞 F₂)ˣ)
          have hsurj : Function.Surjective fun ab : Bool × Bool ↦
              (if ab.1 then q (-1) else 0) + (if ab.2 then q eps2F₂ else 0) := by
            intro x
            obtain ⟨u, rfl⟩ := TauCeti.elementaryTwoQuotientMk_surjective x
            obtain ⟨s, θ', eps', hmin', heps', hθ'C, hs⟩ := sqrt2_units_square_cosets u
            have hθ'eq : θ' = θF := NumberField.RingOfIntegers.coe_injective
              (Subtype.ext (hθ'C.trans hθFC.symm))
            have heps_eq : eps' = eps2F₂ := Units.ext (by rw [heps', hθ'eq]; rfl)
            rw [heps_eq] at hs
            have hsq0 : q (s ^ 2) = 0 :=
              (TauCeti.elementaryTwoQuotientMk_eq_zero_iff (s ^ 2)).mpr ⟨s, pow_two s⟩
            rcases hs with rfl | rfl | rfl | rfl
            · refine ⟨(false, false), ?_⟩
              rw [mul_one]
              change (if false = true then q (-1) else 0) +
                (if false = true then q eps2F₂ else 0) = q (s ^ 2)
              simp [hsq0]
            · refine ⟨(true, false), ?_⟩
              change (if true = true then q (-1) else 0) +
                (if false = true then q eps2F₂ else 0) = q (s ^ 2 * -1)
              simp only [↓reduceIte, Bool.false_eq_true, add_zero]
              change TauCeti.elementaryTwoQuotientMk (-1) =
                TauCeti.elementaryTwoQuotientMk (s ^ 2 * -1)
              rw [TauCeti.elementaryTwoQuotientMk_mul]
              change q (-1) = q (s ^ 2) + q (-1)
              rw [hsq0, zero_add]
            · refine ⟨(false, true), ?_⟩
              change (if false = true then q (-1) else 0) +
                (if true = true then q eps2F₂ else 0) = q (s ^ 2 * eps2F₂)
              simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
              change TauCeti.elementaryTwoQuotientMk eps2F₂ =
                TauCeti.elementaryTwoQuotientMk (s ^ 2 * eps2F₂)
              rw [TauCeti.elementaryTwoQuotientMk_mul]
              change q eps2F₂ = q (s ^ 2) + q eps2F₂
              rw [hsq0, zero_add]
            · refine ⟨(true, true), ?_⟩
              change (if true = true then q (-1) else 0) +
                (if true = true then q eps2F₂ else 0) = q (s ^ 2 * -eps2F₂)
              simp only [↓reduceIte]
              have hmul : s ^ 2 * -eps2F₂ = s ^ 2 * ((-1 : (𝓞 F₂)ˣ) * eps2F₂) := by
                rw [neg_one_mul]
              rw [hmul]
              change TauCeti.elementaryTwoQuotientMk (-1) + TauCeti.elementaryTwoQuotientMk eps2F₂ =
                TauCeti.elementaryTwoQuotientMk (s ^ 2 * ((-1 : (𝓞 F₂)ˣ) * eps2F₂))
              rw [TauCeti.elementaryTwoQuotientMk_mul, TauCeti.elementaryTwoQuotientMk_mul]
              change q (-1) + q eps2F₂ = q (s ^ 2) + (q (-1) + q eps2F₂)
              rw [hsq0, zero_add]
          exact Finite.of_surjective _ hsurj
        exact Nat.card_pos.ne'
      have _ := Subgroup.finiteIndex_of_le (H := Subgroup.square (𝓞 F₂)ˣ) hle
      exact Subgroup.index_pos
    have hne1 : (relUnitNormSubgroup F₂ E).index ≠ 1 := fun h1 ↦
      heps_notMem ((Subgroup.index_eq_one.mp h1).symm ▸ Subgroup.mem_top eps2F₂)
    omega
  have hchevalley := two_pow_twoRank_mul_index_eq_two_pow hEF2
  rw [ht_fin, hinf0, add_zero] at hchevalley
  have hpow1 : 2 ^ ClassGroup.twoRank (𝓞 E) = 1 := by
    have hge2 : 2 ≤ (relUnitNormSubgroup F₂ E).index := hidx_gt1
    have hpos_rk : 1 ≤ 2 ^ ClassGroup.twoRank (𝓞 E) := Nat.one_le_pow _ 2 (by norm_num)
    have hmul_eq : 2 ^ ClassGroup.twoRank (𝓞 E) * (relUnitNormSubgroup F₂ E).index = 2 := by
      simpa using hchevalley
    nlinarith
  have hrk0 : ClassGroup.twoRank (𝓞 E) = 0 := by
    rw [← pow_zero 2] at hpow1
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) hpow1
  have hsub : Subsingleton (twoClassGroup E) := (subsingleton_twoClassGroup_iff E).mpr hrk0
  rw [← card_twoClassGroup E, Nat.card_unique]

private lemma biquadraticSqrtTwo_neg_relUnitNorm_and_inf {d : ℤ} (hd_pos : 0 < d) (hodd : Odd d)
    (hsf : Squarefree d) :
    let F₂ := quadraticSubfield 2
    let K' := biquadraticSqrtTwo (-d)
    ∃ (hFE : F₂ ≤ K'),
      let _ : Algebra F₂ K' := (IntermediateField.inclusion hFE).toAlgebra
      let _ : IsScalarTower ℚ F₂ K' := IsScalarTower.of_algHom (IntermediateField.inclusion hFE)
      Module.finrank ℚ K' = 4 ∧ IsGalois ℚ K' ∧ Module.finrank F₂ K' = 2 ∧
        {v : InfinitePlace F₂ | ¬ v.IsUnramifiedIn K'}.ncard = 2 ∧
        (relUnitNormSubgroup F₂ K').index = 4 := by
  intro F₂ K'
  obtain ⟨hF2, hF_discr, hF_gal, hF_real, hF_pid, h2F, hodd_F, θF, hminF, hgenF, hθFC⟩ :=
    sqrt2_setup
  have hFE : F₂ ≤ K' := by
    rw [IntermediateField.adjoin_le_iff]; rintro z rfl
    rw [csqrtInt_two]; exact IntermediateField.subset_adjoin ℚ _ (by simp)
  refine ⟨hFE, ?_⟩
  let _ : Algebra F₂ K' := (IntermediateField.inclusion hFE).toAlgebra
  let _ : IsScalarTower ℚ F₂ K' := IsScalarTower.of_algHom (IntermediateField.inclusion hFE)
  have hr2_sq : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = ((2 : ℤ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hnd_sf : Squarefree (-d) := hsf.neg
  have hnd_ne1 : -d ≠ 1 := by omega
  have hcop2d : IsCoprime (2 : ℤ) d := by obtain ⟨k, rfl⟩ := hodd; exact ⟨-k, 1, by ring⟩
  have h2d_sf : Squarefree (2 * d) :=
    squarefree_mul_iff.mpr ⟨hcop2d.isRelPrime, Int.prime_two.squarefree, hsf⟩
  have h2nd_sf : Squarefree (2 * (-d)) := by
    simpa [mul_neg] using h2d_sf.neg
  have h2nd_ne1 : 2 * (-d) ≠ 1 := by omega
  obtain ⟨hK4, hK_gal⟩ := biquadratic_adjoin_props (m := 2) (d := -d) hr2_sq
    Int.prime_two.squarefree (by decide) hnd_sf hnd_ne1 h2nd_sf h2nd_ne1
  change Module.finrank ℚ K' = 4 at hK4
  change IsGalois ℚ K' at hK_gal
  have _ : IsGalois ℚ K' := hK_gal
  have _ : IsGalois F₂ K' := IsGalois.tower_top_of_isGalois ℚ F₂ K'
  have hKF2 : Module.finrank F₂ K' = 2 := by
    have hmul := Module.finrank_mul_finrank ℚ F₂ K'; rw [hF2, hK4] at hmul; omega
  have hK_comp : IsTotallyComplex K' :=
    NumberField.isTotallyComplex_of_sq_ratCast_of_neg
      (x := (⟨csqrtInt (-d), IntermediateField.subset_adjoin ℚ _ (by simp)⟩ : K'))
      (r := (-d : ℚ)) (Subtype.ext (by simp [csqrtInt_sq])) (by exact_mod_cast (by omega : -d < 0))
  have hinf2 : {v : InfinitePlace F₂ | ¬ v.IsUnramifiedIn K'}.ncard = 2 := by
    have hcardF : Fintype.card (InfinitePlace F₂) = 2 := by
      rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
        IsTotallyReal.nrComplexPlaces_eq_zero, add_zero, ← IsTotallyReal.finrank, hF2]
    have hcardK : Fintype.card (InfinitePlace K') = 2 := by
      have hfinK := IsTotallyComplex.finrank K'
      rw [hK4] at hfinK
      rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
        IsTotallyComplex.nrRealPlaces_eq_zero, zero_add]
      omega
    rw [card_ramified_infinitePlaces_eq hKF2, hcardF, hcardK]
  have hF2_real_im : ∀ x : F₂, (x : ℂ).im = 0 := fun x ↦ by
    have hr := IsTotallyReal.complexEmbedding_isReal (K := F₂) F₂.val.toRingHom
    have hconj := (ComplexEmbedding.isReal_iff.mp hr)
    have hxeq := RingHom.congr_fun hconj x
    have hstar : starRingEnd ℂ (x : ℂ) = (x : ℂ) := hxeq
    exact (Complex.im_eq_zero_iff_isSelfAdjoint (x : ℂ)).mpr hstar
  let reHom : F₂ →+* ℝ :=
    { toFun := fun x ↦ (x : ℂ).re
      map_one' := by simp
      map_mul' := fun x y ↦ by
        simp [Complex.mul_re, hF2_real_im x, hF2_real_im y]
      map_zero' := by simp
      map_add' := fun x y ↦ by simp }
  have hre_coe : ∀ x : F₂, ((reHom x : ℝ) : ℂ) = (x : ℂ) := fun x ↦ by
    change (((x : ℂ).re : ℝ) : ℂ) = (x : ℂ)
    exact Complex.ext rfl (by simp [hF2_real_im x])
  have _ : Algebra.IsQuadraticExtension ℚ F₂ := ⟨hF2⟩
  have _ : Algebra.IsQuadraticExtension F₂ K' := ⟨hKF2⟩
  obtain ⟨σ, hσ⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one ℚ F₂
  obtain ⟨τ, hτ⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one F₂ K'
  have hσ_sub_neg : σ (⟨((Real.sqrt 2 : ℝ) : ℂ),
      by rw [← csqrtInt_two]; exact IntermediateField.subset_adjoin ℚ _ (by simp)⟩ : F₂) =
      -(⟨((Real.sqrt 2 : ℝ) : ℂ),
        by rw [← csqrtInt_two]; exact IntermediateField.subset_adjoin ℚ _ (by simp)⟩ : F₂) := by
    let r2F : F₂ := ⟨((Real.sqrt 2 : ℝ) : ℂ),
      by rw [← csqrtInt_two]; exact IntermediateField.subset_adjoin ℚ _ (by simp)⟩
    have hr2_sq' : r2F ^ 2 = algebraMap ℚ F₂ 2 := Subtype.ext (by
      change (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num)
    have hσ_sq : (σ r2F) ^ 2 = r2F ^ 2 := by rw [← map_pow, hr2_sq', AlgEquiv.commutes]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hσ_sq with heq | hneg
    · exfalso
      have hin := (Algebra.IsQuadraticExtension.mem_range_algebraMap_iff_apply_eq_self ℚ F₂ hσ).mpr
        heq
      obtain ⟨q, hq⟩ := hin
      have hq' : (q : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := congrArg (fun z : F₂ ↦ (z : ℂ)) hq
      have hq2 : (q : ℚ) ^ 2 = 2 := by
        exact_mod_cast (by rw [hq', ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num :
          ((q : ℂ) ^ 2 = 2))
      exact (not_isSquare_intCast_of_squarefree_of_ne_one Int.prime_two.squarefree (by decide))
        ⟨q, by rw [← sq]; exact hq2.symm⟩
    · exact hneg
  let θK' : K' := ⟨csqrtInt (-d), IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  have hθK'_sq : θK' ^ 2 = algebraMap F₂ K' (algebraMap ℚ F₂ (-d : ℚ)) := Subtype.ext (by
    change csqrtInt (-d) ^ 2 = ((-d : ℤ) : ℂ)
    simp [csqrtInt_sq])
  have hθK'_neg : τ θK' = -θK' := by
    have hτ_sq : (τ θK') ^ 2 = θK' ^ 2 := by
      rw [← map_pow, hθK'_sq, τ.commutes]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hτ_sq with heq | hneg
    · exfalso
      obtain ⟨y, hy⟩ :=
        (Algebra.IsQuadraticExtension.mem_range_algebraMap_iff_apply_eq_self F₂ K' hτ).mpr heq
      have hy_im : (algebraMap F₂ K' y : ℂ).im = 0 := hF2_real_im y
      have hθ_im : (θK' : ℂ).im = Real.sqrt (-d).natAbs := by
        change (csqrtInt (-d)).im = _
        rw [csqrtInt_of_neg (by omega)]; simp
      have h0 : Real.sqrt (-d).natAbs = 0 := by
        have := congrArg Complex.im (congrArg (fun z : K' ↦ (z : ℂ)) hy)
        rw [hy_im, hθ_im] at this; exact this.symm
      have hpos_r : 0 < (-d).natAbs := Int.natAbs_pos.mpr (by omega)
      have hpos_sq : 0 < Real.sqrt (-d).natAbs := Real.sqrt_pos.mpr (by exact_mod_cast hpos_r)
      exact hpos_sq.ne' h0
    · exact hneg
  have hτ_conj : ∀ z : K', ((τ z : K') : ℂ) = starRingEnd ℂ (z : ℂ) := by
    have hgenK' : IntermediateField.adjoin F₂ {θK'} = ⊤ :=
      quadratic_adjoin_top_of_biquad hFE rfl
        (by rw [← csqrtInt_two]; exact IntermediateField.subset_adjoin ℚ _ (by simp))
    let A : IntermediateField F₂ K' :=
      { carrier := {z : K' | ((τ z : K') : ℂ) = starRingEnd ℂ (z : ℂ)}
        zero_mem' := by simp
        one_mem' := by simp
        add_mem' := fun {a b} ha hb ↦ by
          change ((τ (a + b) : K') : ℂ) = starRingEnd ℂ ((a + b : K') : ℂ)
          have ha' : ((τ a : K') : ℂ) = starRingEnd ℂ (a : ℂ) := ha
          have hb' : ((τ b : K') : ℂ) = starRingEnd ℂ (b : ℂ) := hb
          simp only [map_add, IntermediateField.coe_add, ha', hb']
        mul_mem' := fun {a b} ha hb ↦ by
          change ((τ (a * b) : K') : ℂ) = starRingEnd ℂ ((a * b : K') : ℂ)
          have ha' : ((τ a : K') : ℂ) = starRingEnd ℂ (a : ℂ) := ha
          have hb' : ((τ b : K') : ℂ) = starRingEnd ℂ (b : ℂ) := hb
          simp only [map_mul, IntermediateField.coe_mul, ha', hb']
        inv_mem' := fun {a} ha ↦ by
          change ((τ a⁻¹ : K') : ℂ) = starRingEnd ℂ ((a⁻¹ : K') : ℂ)
          have ha' : ((τ a : K') : ℂ) = starRingEnd ℂ (a : ℂ) := ha
          simp only [map_inv₀, IntermediateField.coe_inv, ha']
        algebraMap_mem' := fun a ↦ by
          change ((τ (algebraMap F₂ K' a) : K') : ℂ) =
            starRingEnd ℂ ((algebraMap F₂ K' a : K') : ℂ)
          rw [τ.commutes]
          change (a : ℂ) = starRingEnd ℂ (a : ℂ)
          exact ((Complex.im_eq_zero_iff_isSelfAdjoint (a : ℂ)).mp (hF2_real_im a)).symm }
    have hθ_mem : θK' ∈ A := by
      change ((τ θK' : K') : ℂ) = starRingEnd ℂ (θK' : ℂ)
      rw [hθK'_neg]
      change -(csqrtInt (-d)) = starRingEnd ℂ (csqrtInt (-d))
      rw [csqrtInt_of_neg (by omega), map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    have htop_le : (⊤ : IntermediateField F₂ K') ≤ A := by
      rw [← hgenK', IntermediateField.adjoin_le_iff]
      rintro y rfl; exact hθ_mem
    intro z
    exact htop_le IntermediateField.mem_top
  have hnorm_pos : ∀ z : K', z ≠ 0 → 0 < reHom (Algebra.norm F₂ z) := by
    intro z hz0
    have hmul := Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul F₂ K' hτ z
    have hC := congrArg (fun w : K' ↦ (w : ℂ)) hmul
    change (Algebra.norm F₂ z : ℂ) = (z : ℂ) * ((τ z : K') : ℂ) at hC
    rw [hτ_conj z, Complex.mul_conj, ← hre_coe] at hC
    have hre_eq : reHom (Algebra.norm F₂ z) = Complex.normSq (z : ℂ) :=
      Complex.ofReal_injective hC
    rw [hre_eq, Complex.normSq_pos]
    exact fun h0 ↦ hz0 (Subtype.ext h0)
  obtain ⟨σ', hσ'⟩ := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := F₂) (E := K') σ
  have hσ_norm : ∀ z : K', σ (Algebra.norm F₂ z) = Algebra.norm F₂ (σ' z) := fun z ↦ by
    apply (algebraMap F₂ K').injective
    have hσ_app : ∀ a : F₂, algebraMap F₂ K' (σ a) = σ' (algebraMap F₂ K' a) := fun a ↦ by
      rw [← hσ']
      change algebraMap F₂ K' (σ'.restrictNormal F₂ a) = σ' (algebraMap F₂ K' a)
      exact AlgEquiv.restrictNormal_commutes σ' F₂ a
    have hσ_symm_app : ∀ a : F₂, algebraMap F₂ K' (σ.symm a) = σ'.symm (algebraMap F₂ K' a) :=
      fun a ↦ by
        apply σ'.injective
        rw [σ'.apply_symm_apply, ← hσ_app, σ.apply_symm_apply]
    let τ' : K' ≃ₐ[F₂] K' :=
      { toRingEquiv := σ'.symm.toRingEquiv.trans (τ.toRingEquiv.trans σ'.toRingEquiv)
        commutes' := fun a ↦ by
          change σ' (τ (σ'.symm (algebraMap F₂ K' a))) = algebraMap F₂ K' a
          rw [← hσ_symm_app a, τ.commutes, ← hσ_app, σ.apply_symm_apply] }
    have hτ'ne : τ' ≠ 1 := fun h1 ↦ by
      apply hτ; ext x
      have hx := AlgEquiv.congr_fun h1 (σ' x)
      change σ' (τ (σ'.symm (σ' x))) = σ' x at hx
      rw [σ'.symm_apply_apply] at hx
      change ((τ x : K') : ℂ) = (((1 : K' ≃ₐ[F₂] K') x : K') : ℂ)
      rw [AlgEquiv.one_apply, σ'.injective hx]
    have hτ'_eq : τ' = τ :=
      (Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq F₂ K' hτ τ').resolve_left hτ'ne
    have hcomm : σ' (τ z) = τ (σ' z) := by
      have hx := AlgEquiv.congr_fun hτ'_eq (σ' z)
      simpa [τ'] using hx
    rw [hσ_app, Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul F₂ K' hτ z,
      Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul F₂ K' hτ (σ' z), map_mul, hcomm]
  let signFn (x : ℝ) : ℤˣ := if 0 < x then 1 else -1
  have hsign_mul : ∀ x y : ℝ, x ≠ 0 → y ≠ 0 →
      signFn (x * y) = signFn x * signFn y := fun x y hx hy ↦ by
    dsimp only [signFn]
    by_cases hx0 : 0 < x <;> by_cases hy0 : 0 < y
    · have hm : 0 < x * y := mul_pos hx0 hy0
      simp only [hx0, hy0, hm, ↓reduceIte, mul_one]
    · have hylt : y < 0 := lt_of_le_of_ne (not_lt.mp hy0) hy
      have hm : ¬ 0 < x * y := not_lt_of_gt (mul_neg_of_pos_of_neg hx0 hylt)
      simp only [hx0, hy0, hm, ↓reduceIte, mul_neg, mul_one]
    · have hxlt : x < 0 := lt_of_le_of_ne (not_lt.mp hx0) hx
      have hm : ¬ 0 < x * y := not_lt_of_gt (mul_neg_of_neg_of_pos hxlt hy0)
      simp only [hx0, hy0, hm, ↓reduceIte]; decide
    · have hxlt : x < 0 := lt_of_le_of_ne (not_lt.mp hx0) hx
      have hylt : y < 0 := lt_of_le_of_ne (not_lt.mp hy0) hy
      have hm : 0 < x * y := mul_pos_of_neg_of_neg hxlt hylt
      simp only [hx0, hy0, hm, ↓reduceIte, mul_neg, neg_neg, mul_one]
  have hre_ne0 : ∀ x : F₂, x ≠ 0 → reHom x ≠ 0 := fun x hx h0 ↦
    hx (Subtype.ext (by rw [← hre_coe x, h0]; rfl))
  have hunit_ne0 : ∀ u : (𝓞 F₂)ˣ, ((u : 𝓞 F₂) : F₂) ≠ 0 := fun u hx ↦
    u.ne_zero (NumberField.RingOfIntegers.coe_injective hx)
  let signHom : (𝓞 F₂)ˣ →* ℤˣ × ℤˣ :=
    { toFun := fun u ↦ (signFn (reHom ((u : 𝓞 F₂) : F₂)), signFn (reHom (σ ((u : 𝓞 F₂) : F₂))))
      map_one' := by simp [signFn]
      map_mul' := fun a b ↦ by
        have ha1 : reHom ((a : 𝓞 F₂) : F₂) ≠ 0 := hre_ne0 _ (hunit_ne0 a)
        have hb1 : reHom ((b : 𝓞 F₂) : F₂) ≠ 0 := hre_ne0 _ (hunit_ne0 b)
        have ha2 : reHom (σ ((a : 𝓞 F₂) : F₂)) ≠ 0 :=
          hre_ne0 _ (fun h ↦ hunit_ne0 a (σ.injective (h.trans (map_zero σ).symm)))
        have hb2 : reHom (σ ((b : 𝓞 F₂) : F₂)) ≠ 0 :=
          hre_ne0 _ (fun h ↦ hunit_ne0 b (σ.injective (h.trans (map_zero σ).symm)))
        have hmulF : (((a * b : (𝓞 F₂)ˣ) : 𝓞 F₂) : F₂) = ((a : 𝓞 F₂) : F₂) * ((b : 𝓞 F₂) : F₂) := by
          change algebraMap (𝓞 F₂) F₂ ((a : 𝓞 F₂) * (b : 𝓞 F₂)) =
            algebraMap (𝓞 F₂) F₂ (a : 𝓞 F₂) * algebraMap (𝓞 F₂) F₂ (b : 𝓞 F₂)
          exact map_mul _ _ _
        apply Prod.ext
        · change signFn (reHom (((a * b : (𝓞 F₂)ˣ) : 𝓞 F₂) : F₂)) = _
          rw [hmulF, map_mul]
          exact hsign_mul _ _ ha1 hb1
        · change signFn (reHom (σ (((a * b : (𝓞 F₂)ˣ) : 𝓞 F₂) : F₂))) = _
          rw [hmulF, map_mul, map_mul]
          exact hsign_mul _ _ ha2 hb2 }
  let eps2F₂ : (𝓞 F₂)ˣ := Units.mkOfMulEqOne (1 + θF) (θF - 1)
    (TauCeti.NumberField.Sqrt2.one_add_mul_sub_one_eq_one hminF)
  have heps_eqF : ((eps2F₂ : 𝓞 F₂) : F₂) = 1 + ((θF : 𝓞 F₂) : F₂) := by
    change algebraMap (𝓞 F₂) F₂ (1 + θF) = _
    rw [map_add, map_one, NumberField.RingOfIntegers.coe_eq_algebraMap]
  have heps_re : reHom ((eps2F₂ : 𝓞 F₂) : F₂) = 1 + Real.sqrt 2 := by
    apply Complex.ofReal_injective
    rw [hre_coe, heps_eqF, IntermediateField.coe_add, IntermediateField.coe_one, hθFC]
    push_cast; rfl
  have hσ_eps_re : reHom (σ ((eps2F₂ : 𝓞 F₂) : F₂)) = 1 - Real.sqrt 2 := by
    apply Complex.ofReal_injective
    rw [hre_coe]
    have hθF_eq : ((θF : 𝓞 F₂) : F₂) = ⟨((Real.sqrt 2 : ℝ) : ℂ),
        by rw [← csqrtInt_two]; exact IntermediateField.subset_adjoin ℚ _ (by simp)⟩ :=
      Subtype.ext hθFC
    rw [heps_eqF, map_add, map_one, hθF_eq, hσ_sub_neg]
    push_cast; ring
  have hsign_neg1 : signHom (-1) = (-1, -1) := by
    apply Prod.ext <;> simp [signHom, signFn]
  have hsign_eps : signHom eps2F₂ = (1, -1) := by
    have h1 : 0 < 1 + Real.sqrt 2 := by linarith [Real.one_lt_sqrt_two]
    have h2 : ¬ 0 < 1 - Real.sqrt 2 := by linarith [Real.one_lt_sqrt_two]
    apply Prod.ext
    · change signFn (reHom ((eps2F₂ : 𝓞 F₂) : F₂)) = 1
      rw [heps_re]; simp [signFn, h1]
    · change signFn (reHom (σ ((eps2F₂ : 𝓞 F₂) : F₂))) = -1
      rw [hσ_eps_re]; simp [signFn, h2]
  have hsign_neps : signHom (-eps2F₂) = (-1, 1) := by
    rw [show (-eps2F₂ : (𝓞 F₂)ˣ) = (-1) * eps2F₂ by rw [neg_one_mul],
      map_mul, hsign_neg1, hsign_eps]
    decide
  have hker_eq : relUnitNormSubgroup F₂ K' = signHom.ker := by
    apply le_antisymm
    · intro u hu
      obtain ⟨z, hz⟩ := (mem_relUnitNormSubgroup_iff u).mp hu
      have hz0 : z ≠ 0 := by
        rintro rfl; rw [Algebra.norm_zero] at hz
        exact hunit_ne0 u hz.symm
      rw [← NumberField.RingOfIntegers.coe_eq_algebraMap] at hz
      have hpos1 : 0 < reHom ((u : 𝓞 F₂) : F₂) := by
        rw [← hz]; exact hnorm_pos z hz0
      have hpos2 : 0 < reHom (σ ((u : 𝓞 F₂) : F₂)) := by
        rw [← hz, hσ_norm z]
        exact hnorm_pos (σ' z) (fun h0 ↦ hz0 (σ'.injective (h0.trans (map_zero σ').symm)))
      rw [MonoidHom.mem_ker]
      apply Prod.ext
      · change signFn (reHom ((u : 𝓞 F₂) : F₂)) = 1; simp [signFn, hpos1]
      · change signFn (reHom (σ ((u : 𝓞 F₂) : F₂))) = 1; simp [signFn, hpos2]
    · intro u hu
      rw [MonoidHom.mem_ker] at hu
      obtain ⟨s, θ', eps', _, heps', hθ'C, hs⟩ := sqrt2_units_square_cosets u
      have hθ'eq : θ' = θF := NumberField.RingOfIntegers.coe_injective
        (Subtype.ext (hθ'C.trans hθFC.symm))
      have heps_eq : eps' = eps2F₂ := Units.ext (by rw [heps', hθ'eq]; rfl)
      rw [heps_eq] at hs
      have hsq_in : s ^ 2 ∈ signHom.ker := by
        rw [MonoidHom.mem_ker, map_pow]
        rcases Int.units_eq_one_or (signHom s).1 with h1 | h1 <;>
          rcases Int.units_eq_one_or (signHom s).2 with h2 | h2 <;>
          ext <;> simp [h1, h2]
      rcases hs with rfl | rfl | rfl | rfl
      · rw [mul_one]; exact square_le_relUnitNormSubgroup hKF2 ⟨s, pow_two s⟩
      · exfalso
        have hc := ((Subgroup.mul_mem_cancel_left signHom.ker hsq_in).mp hu)
        rw [MonoidHom.mem_ker, hsign_neg1] at hc
        exact absurd (congrArg Prod.fst hc) (by decide)
      · exfalso
        have hc := ((Subgroup.mul_mem_cancel_left signHom.ker hsq_in).mp hu)
        rw [MonoidHom.mem_ker, hsign_eps] at hc
        exact absurd (congrArg Prod.snd hc) (by decide)
      · exfalso
        have hc := ((Subgroup.mul_mem_cancel_left signHom.ker hsq_in).mp hu)
        rw [MonoidHom.mem_ker, hsign_neps] at hc
        exact absurd (congrArg Prod.fst hc) (by decide)
  have hrange_eq : signHom.range = ⊤ := by
    rw [eq_top_iff]; rintro ⟨a, b⟩ _
    rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or b with rfl | rfl
    · exact ⟨1, map_one signHom⟩
    · exact ⟨eps2F₂, hsign_eps⟩
    · exact ⟨-eps2F₂, hsign_neps⟩
    · exact ⟨-1, hsign_neg1⟩
  have hidx4 : (relUnitNormSubgroup F₂ K').index = 4 := by
    rw [hker_eq, Subgroup.index_ker, hrange_eq, Subgroup.card_top, Nat.card_prod]
    simp
  exact ⟨hK4, hK_gal, hKF2, hinf2, hidx4⟩

private lemma twoRank_biquadraticSqrtTwo_neg_odd {d : ℤ} (hd_pos : 0 < d) (hodd : Odd d)
    (hsf : Squarefree d) (hd1 : d ≠ 1) :
    ClassGroup.twoRank (𝓞 (biquadraticSqrtTwo (-d))) =
      (if (-d) % 4 = 1 then 0 else 1) +
        (∑ p ∈ d.natAbs.primeFactors,
          (if p % 8 = 1 ∨ p % 8 = 7 then 2 else 1)) - 1 := by
  classical
  let F₂ := quadraticSubfield 2
  let K' := biquadraticSqrtTwo (-d)
  obtain ⟨hF2, hF_discr, hF_gal, hF_real, hF_pid, h2F, hodd_F, θF, hminF, hgenF, hθFC⟩ :=
    sqrt2_setup
  obtain ⟨hFE, hK4, hK_gal, hKF2, hinf2, hidx4⟩ :=
    biquadraticSqrtTwo_neg_relUnitNorm_and_inf hd_pos hodd hsf
  let _ : Algebra F₂ K' := (IntermediateField.inclusion hFE).toAlgebra
  let _ : IsScalarTower ℚ F₂ K' := IsScalarTower.of_algHom (IntermediateField.inclusion hFE)
  have _ : IsGalois ℚ K' := hK_gal
  have _ : IsGalois F₂ K' := IsGalois.tower_top_of_isGalois ℚ F₂ K'
  have hr2_sq : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = ((2 : ℤ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hnd_sf : Squarefree (-d) := hsf.neg
  have hnd_ne1 : -d ≠ 1 := by omega
  have hcop2d : IsCoprime (2 : ℤ) d := by obtain ⟨k, rfl⟩ := hodd; exact ⟨-k, 1, by ring⟩
  have h2d_sf : Squarefree (2 * d) :=
    squarefree_mul_iff.mpr ⟨hcop2d.isRelPrime, Int.prime_two.squarefree, hsf⟩
  have h2nd_sf : Squarefree (2 * (-d)) := by simpa [mul_neg] using h2d_sf.neg
  have h2nd_ne1 : 2 * (-d) ≠ 1 := by omega
  have hdiscr_K' : NumberField.discr K' =
      8 * TauCeti.Multiquadratic.fundamentalDiscriminant (-d) *
        TauCeti.Multiquadratic.fundamentalDiscriminant (2 * (-d)) := by
    rw [discr_biquadratic_adjoin hr2_sq (csqrtInt_sq (-d)) Int.prime_two.squarefree (by decide)
        hnd_sf hnd_ne1 h2nd_sf h2nd_ne1 rfl,
      TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one (by omega)]
    ring
  have h2nd_mod : (2 * (-d)) % 4 ≠ 1 := by obtain ⟨k, rfl⟩ := hodd; omega
  have hdiscr_val :
      ((-d) % 4 = 1 ∧ NumberField.discr K' = 64 * d ^ 2) ∨
      ((-d) % 4 ≠ 1 ∧ NumberField.discr K' = 256 * d ^ 2) := by
    rw [TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one h2nd_mod] at hdiscr_K'
    rcases (by obtain ⟨k, rfl⟩ := hodd; omega : (-d) % 4 = 1 ∨ (-d) % 4 = 3) with h1 | h3
    · refine .inl ⟨h1, ?_⟩
      rw [hdiscr_K', TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_eq_one h1]; ring
    · refine .inr ⟨by omega, ?_⟩
      rw [hdiscr_K', TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one (by omega)]
      ring
  have hrel_2_iff : 2 ∣ Ideal.absNorm (TauCeti.relDiscr (𝓞 F₂) (𝓞 K')) ↔ (-d) % 4 ≠ 1 := by
    have hpow := NumberField.natAbs_discr_eq_pow_mul_absNorm_relDiscr F₂ K'
    rw [hKF2, hF_discr, show (8 : ℤ).natAbs ^ 2 = 64 by decide] at hpow
    rcases hdiscr_val with ⟨h1, hK64⟩ | ⟨hne1, hK256⟩
    · have hnorm : Ideal.absNorm (TauCeti.relDiscr (𝓞 F₂) (𝓞 K')) = d.natAbs ^ 2 := by
        have hnat : (64 * d ^ 2).natAbs = 64 * d.natAbs ^ 2 := by
          rw [Int.natAbs_mul, Int.natAbs_pow]; norm_num
        rw [hK64, hnat] at hpow
        omega
      rw [hnorm]
      have hd_odd_nat : Odd d.natAbs := Int.natAbs_odd.mpr hodd
      have hndvd2 : ¬ 2 ∣ d.natAbs ^ 2 := fun h2 ↦
        (Nat.not_even_iff_odd.mpr hd_odd_nat)
          (even_iff_two_dvd.mpr (Nat.prime_two.dvd_of_dvd_pow h2))
      exact ⟨fun h ↦ absurd h hndvd2, fun h ↦ absurd h1 h⟩
    · have hnorm : Ideal.absNorm (TauCeti.relDiscr (𝓞 F₂) (𝓞 K')) = 4 * d.natAbs ^ 2 := by
        have hnat : (256 * d ^ 2).natAbs = 64 * (4 * d.natAbs ^ 2) := by
          rw [Int.natAbs_mul, Int.natAbs_pow]; norm_num; ring
        rw [hK256, hnat] at hpow
        omega
      rw [hnorm]
      exact ⟨fun _ ↦ hne1, fun _ ↦ ⟨2 * d.natAbs ^ 2, by ring⟩⟩
  set T : Finset ℕ := d.natAbs.primeFactors
  have hT_prime : ∀ p ∈ T, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  have hT_ne2 : ∀ p ∈ T, p ≠ 2 := by
    rintro p hp rfl
    have h2d : (2 : ℤ) ∣ d := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
    obtain ⟨k, rfl⟩ := hodd; omega
  have hK'_odd : ∀ p : ℕ, p.Prime → p ≠ 2 →
      (p ∈ NumberField.ramifiedPrimes K' ↔ p ∈ T) := by
    intro p hp hp2
    rw [NumberField.mem_ramifiedPrimes_iff_dvd_discr hp]
    have hcop2 : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
    have hdvd : (p : ℤ) ∣ NumberField.discr K' ↔ p ∣ d.natAbs := by
      rcases hdiscr_val with ⟨_, hK64⟩ | ⟨_, hK256⟩
      · rw [hK64, ← Int.dvd_natAbs, Int.natAbs_mul, Int.natAbs_pow, Int.natCast_dvd_natCast,
          show (64 : ℤ).natAbs = 2 ^ 6 by decide, (hcop2.pow_right 6).dvd_mul_left]
        exact ⟨fun h ↦ hp.dvd_of_dvd_pow h, fun h ↦ dvd_pow h (by norm_num)⟩
      · rw [hK256, ← Int.dvd_natAbs, Int.natAbs_mul, Int.natAbs_pow, Int.natCast_dvd_natCast,
          show (256 : ℤ).natAbs = 2 ^ 8 by decide, (hcop2.pow_right 8).dvd_mul_left]
        exact ⟨fun h ↦ hp.dvd_of_dvd_pow h, fun h ↦ dvd_pow h (by norm_num)⟩
    rw [hdvd, Nat.mem_primeFactors]
    exact ⟨fun h ↦ ⟨hp, h, by omega⟩, fun h ↦ h.2.1⟩
  have ht_fin : (TauCeti.NumberField.ramifiedSupport F₂ K').card =
      (if (-d) % 4 = 1 then 0 else 1) +
        ∑ p ∈ T, (if p % 8 = 1 ∨ p % 8 = 7 then 2 else 1) := by
    rw [card_ramifiedSupport_of_ramifiedPrimes_two hF2 h2F hodd_F hT_prime hT_ne2 hK'_odd]
    congr 1
    · split_ifs with h1 h2 h2
      · exact (hrel_2_iff.mp h1) h2
      · rfl
      · rfl
      · exact absurd (hrel_2_iff.mpr h2) h1
    · refine Finset.sum_congr rfl fun p hpT ↦ ?_
      have hp : p.Prime := hT_prime p hpT
      have hp2 : p ≠ 2 := hT_ne2 p hpT
      have : Fact p.Prime := ⟨hp⟩
      have hcop : ¬ (p : ℤ) ∣ (2 : ℤ) := fun hdvd ↦ by
        have := Int.natCast_dvd_natCast.mp hdvd
        exact hp2 (((Nat.dvd_prime Nat.prime_two).mp this).resolve_left hp.ne_one)
      have h12 := NumberField.ncard_primesOver_eq_one_or_eq_two hF2 p
      have hiff := NumberField.ncard_primesOver_quadratic_iff hminF hgenF hp2 hcop
      rw [hF2, legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight] at hiff
      have hodd_p : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr hp2
      by_cases h17 : p % 8 = 1 ∨ p % 8 = 7
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h17)]
        exact hiff.mpr (by simp [hodd_p, h17])
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h17)]
        have hne2 : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 F₂)).ncard ≠ 2 :=
          mt hiff.mp (by simp [hodd_p, h17])
        omega
  have hchevalley := two_pow_twoRank_mul_index_eq_two_pow hKF2
  rw [ht_fin, hinf2, hidx4, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add] at hchevalley
  have heq := Nat.pow_right_injective (by norm_num : 2 ≤ 2) hchevalley
  omega

/-- **McCall–Parry–Ranalli Proposition 2(1) (`\cite[Proposition 2]{mccall1995imaginary}`):**
for primes $p \equiv 5 \pmod 8$ and $q \equiv 7 \pmod 8$, the imaginary biquadratic field
$\mathbb{Q}(\sqrt{2}, \sqrt{-pq})$ has $2$-rank $2$. -/
theorem twoRank_biquadraticSqrtTwo_neg_mul_of_mod_eight_five_seven {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp8 : p % 8 = 5) (hq8 : q % 8 = 7) :
    ClassGroup.twoRank (𝓞 (biquadraticSqrtTwo (-((p : ℤ) * q)))) = 2 := by
  have hp2 : p ≠ 2 := by omega
  have hq2 : q ≠ 2 := by omega
  have hpq : p ≠ q := by omega
  obtain ⟨_, hodd, hsf, _, hpf⟩ := odd_prime_pair_props hp hq hpq hp2 hq2
  rw [twoRank_biquadraticSqrtTwo_neg_odd (by omega) hodd hsf (by omega)]
  have hmod : (-((p : ℤ) * q)) % 4 = 1 := by
    have hp4 : p % 4 = 1 := by omega
    have hq4 : q % 4 = 3 := by omega
    have hm : (p * q) % 4 = 3 := by
      rw [Nat.mul_mod, hp4, hq4]
    have hmz : ((p : ℤ) * q) % 4 = 3 := by exact_mod_cast hm
    omega
  rw [ite_eq_left_of_eq_true _ _ (eq_true hmod), zero_add]
  change (∑ r ∈ (((p : ℕ) : ℤ) * (q : ℕ)).natAbs.primeFactors,
    if r % 8 = 1 ∨ r % 8 = 7 then 2 else 1) - 1 = 2
  rw [hpf, Finset.sum_pair hpq]
  have hp17 : ¬ (p % 8 = 1 ∨ p % 8 = 7) := by omega
  have hq17 : q % 8 = 1 ∨ q % 8 = 7 := .inr hq8
  rw [ite_eq_right_of_eq_false _ _ (eq_false hp17), ite_eq_left_of_eq_true _ _ (eq_true hq17)]
  decide

/-- **McCall–Parry–Ranalli Proposition 2(2) (`\cite[Proposition 2]{mccall1995imaginary}`):**
for primes $q_1 \equiv 3 \pmod 8$ and $q_2 \equiv 7 \pmod 8$, the imaginary biquadratic field
$\mathbb{Q}(\sqrt{2}, \sqrt{-q_1 q_2})$ has $2$-rank $3$. -/
theorem twoRank_biquadraticSqrtTwo_neg_mul_of_mod_eight_three_seven {q₁ q₂ : ℕ}
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hq₁8 : q₁ % 8 = 3) (hq₂8 : q₂ % 8 = 7) :
    ClassGroup.twoRank (𝓞 (biquadraticSqrtTwo (-((q₁ : ℤ) * q₂)))) = 3 := by
  have hq₁2 : q₁ ≠ 2 := by omega
  have hq₂2 : q₂ ≠ 2 := by omega
  have hq₁₂ : q₁ ≠ q₂ := by omega
  obtain ⟨_, hodd, hsf, _, hpf⟩ := odd_prime_pair_props hq₁ hq₂ hq₁₂ hq₁2 hq₂2
  rw [twoRank_biquadraticSqrtTwo_neg_odd (by omega) hodd hsf (by omega)]
  have hmod : (-((q₁ : ℤ) * q₂)) % 4 ≠ 1 := by
    have hq₁4 : q₁ % 4 = 3 := by omega
    have hq₂4 : q₂ % 4 = 3 := by omega
    have hm : (q₁ * q₂) % 4 = 1 := by
      rw [Nat.mul_mod, hq₁4, hq₂4]
    have hmz : ((q₁ : ℤ) * q₂) % 4 = 1 := by exact_mod_cast hm
    omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false hmod)]
  change 1 + (∑ r ∈ (((q₁ : ℕ) : ℤ) * (q₂ : ℕ)).natAbs.primeFactors,
    if r % 8 = 1 ∨ r % 8 = 7 then 2 else 1) - 1 = 3
  rw [hpf, Finset.sum_pair hq₁₂]
  have hq₁17 : ¬ (q₁ % 8 = 1 ∨ q₁ % 8 = 7) := by omega
  have hq₂17 : q₂ % 8 = 1 ∨ q₂ % 8 = 7 := .inr hq₂8
  rw [ite_eq_right_of_eq_false _ _ (eq_false hq₁17), ite_eq_left_of_eq_true _ _ (eq_true hq₂17)]
  decide

end Papers.arxiv_1905_01225
