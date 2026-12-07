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

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Papers.arxiv_1905_01225.Ambiguous
public import Papers.arxiv_1905_01225.Defs
public import Papers.arxiv_1905_01225.NormResidue
public import TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Basic

import PaperLib.NumberTheory.Multiquadratic.CompositumDiscriminant
import PaperLib.NumberTheory.Multiquadratic.KurodaFormula.RealExamples
import PaperLib.NumberTheory.NumberField.RootDiscriminant
import PaperLib.NumberTheory.RamificationInertia.PrimeSplitting
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import TauCeti.Algebra.Squarefree
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Ramification
import TauCeti.NumberTheory.NumberField.Discriminant.Relative
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.NumberField.Quadratic.RingOfIntegers
import TauCeti.NumberTheory.NumberField.Quadratic.Splitting
import TauCeti.NumberTheory.NumberField.Quadratic.TotalRamification
import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.RingTheory.DedekindDomain.Discriminant.Separable
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Relative Chevalley Infrastructure for Quadratic Extensions of Quadratic Fields

Shared helper theorems for ramified finite/infinite support, residue fields, relative norm-residue
symbols, and discriminants over quadratic base fields $\mathbb{Q}(i)$ and $\mathbb{Q}(\sqrt{2})$.

## Main declarations

- `Papers.arxiv_1905_01225.quadraticSubfield_props`, `biquadratic_adjoin_props`,
  `discr_biquadratic_adjoin`, `card_ramified_infinitePlaces_eq`.
- `Papers.arxiv_1905_01225.ramifiedSupport_two_mem_iff_two_dvd_absNorm_relDiscr`,
  `odd_mem_ramifiedSupport_iff_mem_ramifiedPrimes`,
  `card_ramifiedSupport_of_ramifiedPrimes_two`.
- `Papers.arxiv_1905_01225.quadNormResidue_unit_prime_eq_one_iff_isSquare_gen`,
  `quadNormResidue_unit_d_eq_prime_gen`, `square_le_relUnitNormSubgroup`.

## Source correspondence

- Infrastructure supporting Section 5 Lemma 5.3 and Sections 5.3–5.4
  relative Chevalley $2$-rank evaluations over $\mathbb{Q}(i)$ and $\mathbb{Q}(\sqrt{2})$ in
  `main.tex` (`arXiv:1905.01225v4`).
-/

public section

namespace Papers.arxiv_1905_01225

open IntermediateField IsDedekindDomain Module NumberField NumberField.InfinitePlace
  NumberField.Units Polynomial
open scoped NumberField

/-- Positivity, oddness, squarefreeness, and prime factors of a product of odd primes. -/
theorem prod_primes_props {S : Finset ℕ} (hS : S.Nonempty) (hprime : ∀ p ∈ S, p.Prime)
    (hodd_p : ∀ p ∈ S, p ≠ 2) :
    2 < (∏ p ∈ S, (p : ℤ)) ∧ Odd (∏ p ∈ S, (p : ℤ)) ∧ Squarefree (∏ p ∈ S, (p : ℤ)) ∧
      (∏ p ∈ S, (p : ℤ)).natAbs.primeFactors = S := by
  classical
  induction S using Finset.cons_induction with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | cons a T haT ih =>
    have ha : a.Prime := hprime a (Finset.mem_cons_self a T)
    have ha2 : a ≠ 2 := hodd_p a (Finset.mem_cons_self a T)
    have ha_gt2 : 2 < (a : ℤ) := by have := ha.two_le; omega
    have ha_odd : Odd (a : ℤ) := by
      obtain ⟨k, hk⟩ := ha.odd_of_ne_two ha2
      exact ⟨k, by omega⟩
    have ha_sf : Squarefree (a : ℤ) := (Nat.prime_iff_prime_int.mp ha).squarefree
    rw [Finset.prod_cons]
    rcases T.eq_empty_or_nonempty with rfl | hT_ne
    · simp only [Finset.prod_empty, mul_one, Int.natAbs_natCast, ha.primeFactors]
      exact ⟨ha_gt2, ha_odd, ha_sf, rfl⟩
    · obtain ⟨hgtT, hoddT, hsfT, hpfT⟩ :=
        ih hT_ne (fun p hp ↦ hprime p (Finset.mem_cons_of_mem hp))
          (fun p hp ↦ hodd_p p (Finset.mem_cons_of_mem hp))
      set P : ℤ := ∏ p ∈ T, (p : ℤ)
      have hcop_nat : a.Coprime P.natAbs := by
        rw [Nat.Prime.coprime_iff_not_dvd ha]
        intro hdvd
        have hmem : a ∈ P.natAbs.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨ha, hdvd, by omega⟩
        rw [hpfT] at hmem
        exact haT hmem
      have hcop_int : IsCoprime (a : ℤ) P := Int.isCoprime_iff_nat_coprime.mpr hcop_nat
      have hmul_sf : Squarefree ((a : ℤ) * P) :=
        squarefree_mul_iff.mpr ⟨hcop_int.isRelPrime, ha_sf, hsfT⟩
      have hpf : ((a : ℤ) * P).natAbs.primeFactors = Finset.cons a T haT := by
        rw [Int.natAbs_mul, Int.natAbs_natCast,
          Nat.primeFactors_mul ha.ne_zero (by omega), ha.primeFactors, hpfT]
        ext x; simp
      exact ⟨by nlinarith, ha_odd.mul hoddT, hmul_sf, hpf⟩


/-! ### 3. Relative Chevalley infrastructure for quadratic base fields -/

/-- Degree, discriminant, and Galois property of a quadratic subfield. -/
theorem quadraticSubfield_props {m : ℤ} (hsf : Squarefree m) (hm1 : m ≠ 1) :
    Module.finrank ℚ (quadraticSubfield m) = 2 ∧
      NumberField.discr (quadraticSubfield m) =
        TauCeti.Multiquadratic.fundamentalDiscriminant m ∧
      IsGalois ℚ (quadraticSubfield m) := by
  have hsq : csqrtInt m ^ 2 = algebraMap ℚ ℂ (m : ℚ) := by simp [csqrtInt_sq]
  have hnsq := not_isSquare_intCast_of_squarefree_of_ne_one hsf hm1
  have hfin := TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hsq hnsq
  have hdiscr := (@NumberField.discr_eq_discr_of_algEquiv _ _ _ _ _ _ AlgEquiv.refl).trans
    (TauCeti.Multiquadratic.discr_adjoin_sq_eq hsf hsq hnsq)
  have hgal : IsGalois ℚ (quadraticSubfield m) := by
    have hg := TauCeti.Multiquadratic.isGalois (root := ![csqrtInt m]) (d := ![(m : ℚ)])
      (fun i ↦ by fin_cases i; exact hsq)
    rwa [show Set.range (![csqrtInt m] : Fin 1 → ℂ) = {csqrtInt m} by ext; simp] at hg
  exact ⟨hfin, hdiscr, hgal⟩

/-- Degree $4$ and Galois property for a biquadratic adjoin over $\mathbb{Q}$. -/
theorem biquadratic_adjoin_props {m : ℤ} {a : ℂ} (ha_sq : a ^ 2 = ((m : ℤ) : ℂ))
    {d : ℤ} (hm_sf : Squarefree m) (hm1 : m ≠ 1) (hd_sf : Squarefree d) (hd1 : d ≠ 1)
    (hmd_sf : Squarefree (m * d)) (hmd1 : m * d ≠ 1) :
    let E := IntermediateField.adjoin ℚ ({a, csqrtInt d} : Set ℂ)
    Module.finrank ℚ E = 4 ∧ IsGalois ℚ E := by
  intro E
  have hrange : Set.range (![a, csqrtInt d] : Fin 2 → ℂ) = {a, csqrtInt d} := by
    ext z; simp [or_comm]
  have hroot : ∀ i : Fin 2,
      (![a, csqrtInt d] : Fin 2 → ℂ) i ^ 2 = algebraMap ℚ ℂ (((![m, d] : Fin 2 → ℤ) i : ℚ)) :=
    fun i ↦ by fin_cases i <;> simp [ha_sq, csqrtInt_sq]
  have hfin := TauCeti.Multiquadratic.finrank_adjoin_range (root := ![a, csqrtInt d]) hroot
    fun S hS ↦ by
      by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
      · rw [show S = {0, 1} by ext i; fin_cases i <;> simp [h0, h1], Finset.prod_pair (by decide)]
        simpa [Int.cast_mul] using not_isSquare_intCast_of_squarefree_of_ne_one hmd_sf hmd1
      · rw [show S = {0} by ext i; fin_cases i <;> simp [h0, h1], Finset.prod_singleton]
        exact not_isSquare_intCast_of_squarefree_of_ne_one hm_sf hm1
      · rw [show S = {1} by ext i; fin_cases i <;> simp [h0, h1], Finset.prod_singleton]
        exact not_isSquare_intCast_of_squarefree_of_ne_one hd_sf hd1
      · obtain ⟨i, hi⟩ := hS; fin_cases i <;> contradiction
  have hgal : IsGalois ℚ E := by
    have hg := TauCeti.Multiquadratic.isGalois hroot
    rwa [hrange] at hg
  rw [hrange, Nat.card_eq_fintype_card, Fintype.card_fin] at hfin
  exact ⟨hfin, hgal⟩

/-- Ring of integers over a PID base number field is flat. -/
theorem flat_ringOfIntegers_of_pid (F E : Type*) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsPrincipalIdealRing (𝓞 F)] :
    Module.Flat (𝓞 F) (𝓞 E) := by
  have : Module.Finite (𝓞 F) (𝓞 E) := IsIntegralClosure.finite (𝓞 F) F E (𝓞 E)
  have : Module.IsTorsionFree (𝓞 F) (𝓞 E) := IsIntegralClosure.isTorsionFree (𝓞 F) E
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := 𝓞 F) (M := 𝓞 E)
  have : Module.Free (𝓞 F) (𝓞 E) := Module.free_of_finite_type_torsion_free
    (s := (Subtype.val : s → 𝓞 E)) (by simpa [Subtype.range_coe_subtype] using hs)
  exact inferInstance

/-- Ramification of the unique prime above $2$ via the relative discriminant norm. -/
theorem ramifiedSupport_two_mem_iff_two_dvd_absNorm_relDiscr {F E : Type*}
    [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (hF2 : Module.finrank ℚ F = 2) (h2F : 2 ∈ NumberField.ramifiedPrimes F)
    (v₂ : HeightOneSpectrum (𝓞 F)) (hv₂ : v₂.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})) :
    v₂ ∈ TauCeti.NumberField.ramifiedSupport F E ↔
      2 ∣ Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 E)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · intro hv
    rw [TauCeti.NumberField.mem_ramifiedSupport, Ideal.dvd_iff_le] at hv
    have hdvd := Ideal.absNorm_dvd_absNorm_of_le hv
    rwa [NumberField.absNorm_eq_of_mem_ramifiedPrimes hF2 h2F v₂.asIdeal] at hdvd
  · intro hdvd
    let D := TauCeti.relDiscr (𝓞 F) (𝓞 E)
    have hD0 : D ≠ 0 := TauCeti.relDiscr_ne_bot
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hD0
    rw [Ideal.isUnit_iff.mp u.isUnit, Ideal.mul_top] at hu
    change 2 ∣ Ideal.absNorm D at hdvd
    rw [← hu, map_multiset_prod] at hdvd
    obtain ⟨P, hP_mem, h2n⟩ := (Nat.prime_iff.mp Nat.prime_two).exists_mem_multiset_map_dvd hdvd
    have hP_irr : Irreducible P :=
      UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP_mem
    have hP_prime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hP_irr
    have _ : P.IsPrime := Ideal.isPrime_of_prime hP_prime
    have _ : NeZero P := ⟨hP_prime.ne_zero⟩
    let q : ℕ := Ideal.absNorm (P.under ℤ)
    have hq : q.Prime := Nat.absNorm_under_prime P
    have hover : P.LiesOver (Ideal.span {(q : ℤ)}) := Int.liesOver_span_absNorm P
    have habs := (Ideal.absNorm_pow_inertiaDeg (Ideal.span {(q : ℤ)}) P).symm
    have hq_abs : (Ideal.span {(q : ℤ)}).absNorm = q := by simp
    rw [hq_abs] at habs
    rw [habs] at h2n
    have hq2 : q = 2 :=
      ((Nat.dvd_prime hq).mp (Nat.prime_two.dvd_of_dvd_pow h2n)).resolve_left
        Nat.prime_two.ne_one |>.symm
    have hsing := NumberField.primesOver_eq_singleton_of_mem_ramifiedPrimes hF2 h2F v₂.asIdeal
    have hP_in : P ∈ (Ideal.span {(2 : ℤ)}).primesOver (𝓞 F) :=
      ⟨‹_›, by simpa [hq2] using hover⟩
    change P ∈ (Ideal.span {((2 : ℕ) : ℤ)}).primesOver (𝓞 F) at hP_in
    rw [hsing, Set.mem_singleton_iff] at hP_in
    rw [TauCeti.NumberField.mem_ramifiedSupport]
    change v₂.asIdeal ∣ D
    rw [← hu, ← hP_in]
    exact Multiset.dvd_prod hP_mem

/-- Ramification in $E/F$ over an unramified odd prime matches rational ramification in $E$. -/
theorem odd_mem_ramifiedSupport_iff_mem_ramifiedPrimes {F E : Type*}
    [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [IsGalois ℚ E] [IsPrincipalIdealRing (𝓞 F)]
    {p : ℕ} (hp : p.Prime) (hp_unram : p ∉ NumberField.ramifiedPrimes F)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})) :
    v ∈ TauCeti.NumberField.ramifiedSupport F E ↔ p ∈ NumberField.ramifiedPrimes E := by
  have _ : IsScalarTower ℤ (𝓞 F) (𝓞 E) := inferInstance
  have _ : Module.Flat (𝓞 F) (𝓞 E) := flat_ringOfIntegers_of_pid F E
  have _ : v.asIdeal.IsPrime := v.isPrime
  have hp_span_ne : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hp.ne_zero
  have hunram_F : Algebra.IsUnramifiedIn (𝓞 F) (Ideal.span {(p : ℤ)}) := by
    rw [NumberField.mem_ramifiedPrimes_iff] at hp_unram; tauto
  have hv_e : v.asIdeal.ramificationIdx ℤ = 1 :=
    (Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mp hunram_F) v.asIdeal hv
  constructor
  · intro hv_ram
    obtain ⟨P, hP⟩ := TauCeti.NumberField.mem_ramifiedSupport_iff_exists.mp hv_ram
    have _ : P.1.IsPrime := P.2.1
    have _ : P.1.LiesOver v.asIdeal := P.2.2
    have _ : P.1.LiesOver (Ideal.span {(p : ℤ)}) :=
      Ideal.LiesOver.trans P.1 v.asIdeal (Ideal.span {(p : ℤ)})
    have htow := Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 F) (T := 𝓞 E)
      (q := v.asIdeal) (r := P.1)
    rw [hv_e, one_mul] at htow
    rw [NumberField.mem_ramifiedPrimes_iff]
    refine ⟨hp, fun hunram_E ↦ ?_⟩
    have h1 := (Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mp hunram_E) P.1 ‹_›
    omega
  · intro hp_ram
    rw [NumberField.mem_ramifiedPrimes_iff] at hp_ram
    have hnot_unram := hp_ram.2
    rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one] at hnot_unram
    push Not at hnot_unram
    obtain ⟨Q, hQ_prime, hQ_over, hQ_ne1⟩ := hnot_unram
    have hQ_pos : 0 < Q.ramificationIdx ℤ :=
      Ideal.ramificationIdx_pos_of_isDedekindDomain' (p := Ideal.span {(p : ℤ)}) (q := Q)
        hp_span_ne
    obtain ⟨w, hw⟩ := HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 E) v
    have _ : w.asIdeal.IsPrime := w.isPrime
    have _ : w.asIdeal.LiesOver v.asIdeal := hw ▸ inferInstance
    have _ : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
      Ideal.LiesOver.trans w.asIdeal v.asIdeal (Ideal.span {(p : ℤ)})
    have he_eq := Ideal.ramificationIdx_eq_of_isGalois ℤ ℚ E (𝓞 E)
      (Ideal.span {(p : ℤ)}) w.asIdeal Q
    have htow := Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 F) (T := 𝓞 E)
      (q := v.asIdeal) (r := w.asIdeal)
    rw [hv_e, one_mul] at htow
    exact TauCeti.NumberField.mem_ramifiedSupport_iff_exists.mpr
      ⟨⟨w.asIdeal, w.isPrime, ‹_›⟩, by change 1 < w.asIdeal.ramificationIdx (𝓞 F); omega⟩

/-- Cardinality of the finite ramified support of $E/F$ when only $2$ ramifies in $F$. -/
theorem card_ramifiedSupport_of_ramifiedPrimes_two {F E : Type*}
    [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [IsGalois ℚ E] [IsPrincipalIdealRing (𝓞 F)]
    (hF2 : Module.finrank ℚ F = 2) (h2F : 2 ∈ NumberField.ramifiedPrimes F)
    (hodd_F : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∉ NumberField.ramifiedPrimes F)
    {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) (hT2 : ∀ p ∈ T, p ≠ 2)
    (hE_odd : ∀ p : ℕ, p.Prime → p ≠ 2 → (p ∈ NumberField.ramifiedPrimes E ↔ p ∈ T)) :
    (TauCeti.NumberField.ramifiedSupport F E).card =
      (if 2 ∣ Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 E)) then 1 else 0) +
        ∑ p ∈ T, (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 F)).ncard := by
  classical
  obtain ⟨P₂, hP₂_prime, hP₂_ne, hP₂_over⟩ :=
    NumberField.exists_prime_ne_zero_liesOver (K := F) 2 Nat.prime_two
  let v₂ : HeightOneSpectrum (𝓞 F) := ⟨P₂, hP₂_prime, hP₂_ne⟩
  set S_odd : Finset (Ideal (𝓞 F)) :=
    T.biUnion (fun p ↦ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 F))
  let D := TauCeti.relDiscr (𝓞 F) (𝓞 E)
  set S_full : Finset (Ideal (𝓞 F)) :=
    if 2 ∣ Ideal.absNorm D then insert P₂ S_odd else S_odd
  have himg :
      (TauCeti.NumberField.ramifiedSupport F E).image HeightOneSpectrum.asIdeal = S_full := by
    ext P; rw [Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have _ : v.asIdeal.IsPrime := v.isPrime
      have _ : NeZero v.asIdeal := ⟨v.ne_bot⟩
      let p : ℕ := Ideal.absNorm (v.asIdeal.under ℤ)
      have hp : p.Prime := Nat.absNorm_under_prime v.asIdeal
      have hover : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := Int.liesOver_span_absNorm v.asIdeal
      by_cases hp2 : p = 2
      · have hover2 : v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) := by simpa [hp2] using hover
        have hsing := NumberField.primesOver_eq_singleton_of_mem_ramifiedPrimes hF2 h2F P₂
        have hv_in : v.asIdeal ∈ (Ideal.span {(2 : ℤ)}).primesOver (𝓞 F) := ⟨‹_›, hover2⟩
        change v.asIdeal ∈ (Ideal.span {((2 : ℕ) : ℤ)}).primesOver (𝓞 F) at hv_in
        rw [hsing, Set.mem_singleton_iff] at hv_in
        have hv_eq : v = v₂ := HeightOneSpectrum.ext hv_in
        rw [hv_eq] at hv
        have h2dvd := (ramifiedSupport_two_mem_iff_two_dvd_absNorm_relDiscr hF2 h2F v₂ hP₂_over).mp
          hv
        simp only [S_full, D, h2dvd, ↓reduceIte, Finset.mem_insert, hv_in, true_or]
      · have hp_ram := (odd_mem_ramifiedSupport_iff_mem_ramifiedPrimes hp (hodd_F p hp hp2)
          hover).mp hv
        have hpT : p ∈ T := (hE_odd p hp hp2).mp hp_ram
        have hmem : v.asIdeal ∈ S_odd :=
          (TauCeti.NumberField.mem_biUnion_primesOverFinset_iff hT).mpr ⟨p, hpT, v.isPrime, hover⟩
        dsimp only [S_full]; split_ifs
        · exact Finset.mem_insert_of_mem hmem
        · exact hmem
    · intro hP
      have hP_case : (2 ∣ Ideal.absNorm D ∧ P = P₂) ∨ P ∈ S_odd := by
        dsimp only [S_full] at hP
        split_ifs at hP with h2d
        · rcases Finset.mem_insert.mp hP with rfl | hmem
          · exact .inl ⟨h2d, rfl⟩
          · exact .inr hmem
        · exact .inr hP
      rcases hP_case with ⟨h2d, rfl⟩ | hmem
      · refine ⟨v₂, ?_, rfl⟩
        exact (ramifiedSupport_two_mem_iff_two_dvd_absNorm_relDiscr hF2 h2F v₂ hP₂_over).mpr h2d
      · obtain ⟨p, hpT, hP_prime, hP_over⟩ :=
          (TauCeti.NumberField.mem_biUnion_primesOverFinset_iff hT).mp hmem
        have hp : p.Prime := hT p hpT
        have hp2 : p ≠ 2 := hT2 p hpT
        have hP_ne_bot : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot (p := Ideal.span {(p : ℤ)})
          (by simpa [Ideal.span_singleton_eq_bot] using hp.ne_zero) P
        let v : HeightOneSpectrum (𝓞 F) := ⟨P, hP_prime, hP_ne_bot⟩
        refine ⟨v, ?_, rfl⟩
        exact (odd_mem_ramifiedSupport_iff_mem_ramifiedPrimes hp (hodd_F p hp hp2) hP_over).mpr
          ((hE_odd p hp hp2).mpr hpT)
  have hP₂_notMem : P₂ ∉ S_odd := fun hmem ↦ by
    obtain ⟨p, hpT, _, hP_over⟩ :=
      (TauCeti.NumberField.mem_biUnion_primesOverFinset_iff hT).mp hmem
    have h2mem : (2 : ℤ) ∈ Ideal.span {(p : ℤ)} := by
      have h2m : (2 : ℤ) ∈ Ideal.span {((2 : ℕ) : ℤ)} := by simp
      rw [hP₂_over.over] at h2m
      rw [hP_over.over]; exact h2m
    have hpdvd2 : p ∣ 2 := Int.natCast_dvd_natCast.mp (Ideal.mem_span_singleton.mp h2mem)
    exact hT2 p hpT (((Nat.dvd_prime Nat.prime_two).mp hpdvd2).resolve_left (hT p hpT).ne_one)
  have hcard_eq : (TauCeti.NumberField.ramifiedSupport F E).card = S_full.card := by
    rw [← Finset.card_image_of_injOn (fun _ _ _ _ h ↦ HeightOneSpectrum.ext h), himg]
  rw [hcard_eq]
  dsimp only [S_full]
  split_ifs
  · rw [Finset.card_insert_of_notMem hP₂_notMem,
      TauCeti.NumberField.card_biUnion_primesOverFinset hT]
    omega
  · rw [TauCeti.NumberField.card_biUnion_primesOverFinset hT, zero_add]

/-- Unramified odd prime valuation and lies-over facts. -/
theorem odd_prime_ramification_facts {k : Type*} [Field k] [NumberField k] {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp_unram : p ∉ NumberField.ramifiedPrimes k)
    {v : HeightOneSpectrum (𝓞 k)} (hpv : (p : 𝓞 k) ∈ v.asIdeal) :
    v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) ∧ v.asIdeal.ramificationIdx ℤ = 1 ∧
      v.valuation k 2 = 1 := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hover : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff v.isPrime.ne_top hp_int).mpr (by simpa using hpv)
  have hunr : Algebra.IsUnramifiedIn (𝓞 k) (Ideal.span {(p : ℤ)}) := by
    rw [NumberField.mem_ramifiedPrimes_iff] at hp_unram; tauto
  have he1 : v.asIdeal.ramificationIdx ℤ = 1 :=
    (Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mp hunr) v.asIdeal hover
  have h2_notMem : (2 : 𝓞 k) ∉ v.asIdeal := fun hmem ↦ by
    have h2p : (2 : ℤ) ∈ Ideal.span {(p : ℤ)} := by rw [hover.over, Ideal.mem_under]; simpa
    have hpdvd2 : p ∣ 2 := Int.natCast_dvd_natCast.mp (Ideal.mem_span_singleton.mp h2p)
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hpdvd2 |>.resolve_left hp.ne_one)
  refine ⟨hover, he1, ?_⟩
  simpa only [map_ofNat] using (v.valuation_eq_one_iff_notMem (K := k)).mpr h2_notMem

/-- Norm residue symbol of a unit and an odd prime reduces to residue-field squareness. -/
theorem quadNormResidue_unit_prime_eq_one_iff_isSquare_gen {k : Type*} [Field k]
    [NumberField k] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp_unram : p ∉ NumberField.ramifiedPrimes k) {v : HeightOneSpectrum (𝓞 k)}
    (hpv : (p : 𝓞 k) ∈ v.asIdeal) (u : (𝓞 k)ˣ) :
    quadNormResidue v (ringOfIntegersUnit u) (natUnit k p hp.ne_zero) = 1 ↔
      IsSquare (Ideal.Quotient.mk v.asIdeal (u : 𝓞 k)) := by
  obtain ⟨hover, he1, hval2⟩ := odd_prime_ramification_facts hp hp2 hp_unram hpv
  have hp_span_ne_bot : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hp.ne_zero
  have hmap_span : Ideal.map (algebraMap ℤ (𝓞 k)) (Ideal.span {(p : ℤ)}) =
      Ideal.span {(p : 𝓞 k)} := by rw [Ideal.map_span]; simp
  have hpO_ne : (p : 𝓞 k) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hJ_ne : (Ideal.span {(p : 𝓞 k)} : Ideal (𝓞 k)) ≠ ⊥ :=
    mt Ideal.span_singleton_eq_bot.mp hpO_ne
  have hcount1 : 1 ≤ (Associates.mk v.asIdeal).count
      (Associates.mk (Ideal.span {(p : 𝓞 k)})).factors := by
    rwa [v.le_count_associates_iff_le_pow hJ_ne 1, pow_one, Ideal.span_singleton_le_iff_mem]
  have hcount_lt2 : ¬ 2 ≤ (Associates.mk v.asIdeal).count
      (Associates.mk (Ideal.span {(p : 𝓞 k)})).factors := by
    rw [v.le_count_associates_iff_le_pow hJ_ne 2, ← hmap_span, ← Ideal.ramificationIdx'_ne_one_iff
      (by rw [hmap_span, Ideal.span_singleton_le_iff_mem]; exact hpv),
      Ideal.ramificationIdx'_eq_ramificationIdx _ v.asIdeal hp_span_ne_bot, he1]
    decide
  have hval_p : v.valuation k (p : k) = WithZero.exp (-1 : ℤ) := by
    rw [← map_natCast (algebraMap (𝓞 k) k) p, v.valuation_of_algebraMap,
      v.intValuation_if_neg hpO_ne, show (Associates.mk v.asIdeal).count _ = 1 by omega,
      Nat.cast_one]
  let R := v.adicCompletionIntegers k
  let Kv := v.adicCompletion k; let ι : R →* Kv := algebraMap R Kv
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπ : algebraMap R Kv ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R Kv)).mpr hϖ.ne_zero
  let π : Kvˣ := Units.mk0 (algebraMap R Kv ϖ) hπ
  have hϖ_lt1 : Valued.v (ϖ : Kv) < 1 := lt_of_le_of_ne ϖ.2 fun h1 ↦
    hϖ.not_isUnit
      ((HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one
        (K := k) (v := v)).mpr h1)
  have hϖ_ne0 : Valued.v (ϖ : Kv) ≠ 0 := (Valuation.ne_zero_iff _).mpr hπ
  have hlog_ϖ : WithZero.log (Valued.v (ϖ : Kv)) ≤ -1 := by
    by_contra hge
    refine not_lt_of_ge (a := (1 : WithZero (Multiplicative ℤ))) ?_ hϖ_lt1
    rw [← WithZero.exp_log hϖ_ne0, ← WithZero.exp_zero]; exact WithZero.exp_le_exp.mpr (by omega)
  obtain ⟨e, u', hp_smul⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible
    hϖ (v.unitAtFinitePlace (natUnit k p hp.ne_zero)).ne_zero
  have hp_eq : v.unitAtFinitePlace (natUnit k p hp.ne_zero) = Units.map ι u' * π ^ e :=
    Units.ext (by dsimp only [Kv, ι, π]; simpa [Units.smul_def, Algebra.smul_def] using hp_smul)
  have hu'_val1 : Valued.v (Units.map ι u' : Kv) = 1 :=
    (HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one
      (K := k) (v := v)).mp u'.isUnit
  have hval_eq : WithZero.exp (-1 : ℤ) = Valued.v (ϖ : Kv) ^ e := by
    have h := congrArg (fun x : Kvˣ ↦ Valued.v (x : Kv)) hp_eq
    rwa [v.valued_unitAtFinitePlace, coe_natUnit, hval_p, Units.val_mul, map_mul, hu'_val1,
      one_mul, Units.val_zpow_eq_zpow_val, map_zpow₀] at h
  have hlog_eq : (-1 : ℤ) = e * WithZero.log (Valued.v (ϖ : Kv)) := by
    rw [← WithZero.exp_log hϖ_ne0, ← WithZero.exp_zsmul, zsmul_eq_mul] at hval_eq
    exact WithZero.exp_injective hval_eq
  have hdvr : TauCeti.dvrAddVal R (v.unitAtFinitePlace (natUnit k p hp.ne_zero)) = 1 := by
    rw [TauCeti.dvrAddVal_eq_of_irreducible R hϖ hπ u' e hp_eq, show e = 1 by nlinarith]
  have hval_u : v.valuation k (ringOfIntegersUnit u : k) = 1 := by
    have hu_notMem : (u : 𝓞 k) ∉ v.asIdeal := fun hmem ↦
      v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem v.asIdeal hmem u.isUnit)
    simpa only [coe_ringOfIntegersUnit, ← RingOfIntegers.coe_eq_algebraMap] using
      (v.valuation_eq_one_iff_notMem (K := k)).mpr hu_notMem
  rw [quadNormResidue_comm, quadNormResidue_of_valuation_two_eq_one hval2 hval_u, hdvr, zpow_one]
  have hu0 : algebraMap (𝓞 k) k (u : 𝓞 k) ≠ 0 := by
    rw [← RingOfIntegers.coe_eq_algebraMap]
    exact fun h ↦ u.ne_zero (NumberField.RingOfIntegers.coe_injective h)
  have hu_notMem : (u : 𝓞 k) ∉ v.asIdeal := fun hmem ↦
    v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem v.asIdeal hmem u.isUnit)
  rw [show ringOfIntegersUnit u = Units.mk0 _ hu0 from Units.ext (by simp)]
  exact quadResidueSymbol_eq_one_iff_isSquare_quotient hval2 hu_notMem hu0

/-- Norm residue symbol against a squarefree integer $m$ equals that against $p \mid m$. -/
theorem quadNormResidue_unit_d_eq_prime_gen {k : Type*} [Field k] [NumberField k]
    {m : ℤ} (hm_pos : 0 < m) (hsf : Squarefree m) (α : (𝓞 k)ˣ)
    {v : HeightOneSpectrum (𝓞 k)} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp_unram : p ∉ NumberField.ramifiedPrimes k) (hpm : (p : ℤ) ∣ m)
    (hpv : (p : 𝓞 k) ∈ v.asIdeal) :
    quadNormResidue v (ringOfIntegersUnit α) (intUnit k m hsf.ne_zero) =
      quadNormResidue v (ringOfIntegersUnit α) (natUnit k p hp.ne_zero) := by
  obtain ⟨hover, -, hval2⟩ := odd_prime_ramification_facts hp hp2 hp_unram hpv
  obtain ⟨r, hr_eq⟩ := hpm
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr_eq; omega
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hr_notMem : (r : 𝓞 k) ∉ v.asIdeal := fun hmem ↦ by
    have hpr : (p : ℤ) ∣ r := by
      rw [← Ideal.mem_span_singleton, hover.over, Ideal.mem_under]; simpa using hmem
    exact hp_int.not_isUnit (hsf (p : ℤ) (hr_eq ▸ mul_dvd_mul_left (p : ℤ) hpr))
  have hval_r : v.valuation k (intUnit k r hr0 : k) = 1 := by
    simpa only [coe_intUnit, map_intCast] using
      (v.valuation_eq_one_iff_notMem (K := k)).mpr hr_notMem
  have hval_α : v.valuation k (ringOfIntegersUnit α : k) = 1 := by
    have hα_notMem : (α : 𝓞 k) ∉ v.asIdeal := fun hmem ↦
      v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem v.asIdeal hmem α.isUnit)
    simpa only [coe_ringOfIntegersUnit, ← RingOfIntegers.coe_eq_algebraMap] using
      (v.valuation_eq_one_iff_notMem (K := k)).mpr hα_notMem
  have hm_mul : intUnit k m hsf.ne_zero =
      natUnit k p hp.ne_zero * intUnit k r hr0 := by ext; simp [hr_eq]
  rw [hm_mul, quadNormResidue_mul_right,
    quadNormResidue_eq_one_of_valuation_two_eq_one hval2 hval_α hval_r, mul_one]

/-- Squares of base units belong to the relative unit-norm subgroup of a quadratic extension. -/
theorem square_le_relUnitNormSubgroup {k L : Type*} [Field k] [Field L] [Algebra k L]
    [FiniteDimensional k L] (hdeg : Module.finrank k L = 2) :
    Subgroup.square (𝓞 k)ˣ ≤ relUnitNormSubgroup k L := by
  intro u hu; obtain ⟨v, rfl⟩ := Subgroup.mem_square.mp hu
  rw [mem_relUnitNormSubgroup_iff]
  refine ⟨algebraMap k L (v : k), ?_⟩
  rw [Algebra.norm_algebraMap, hdeg, ← pow_two]; rfl

/-- Residue field of a prime above $p$ has characteristic $p$. -/
theorem charP_quotient_gen {k : Type*} [Field k] [NumberField k] {p : ℕ} (hp : p.Prime)
    {v : HeightOneSpectrum (𝓞 k)} (hpv : (p : 𝓞 k) ∈ v.asIdeal) :
    CharP (𝓞 k ⧸ v.asIdeal) p := by
  let _ : Field (𝓞 k ⧸ v.asIdeal) := @Ideal.Quotient.field _ _ v.asIdeal v.isMaximal
  exact (CharP.charP_iff_prime_eq_zero hp).mpr
    (by rwa [← map_natCast (Ideal.Quotient.mk v.asIdeal) p, Ideal.Quotient.eq_zero_iff_mem])

/-- In odd characteristic, $-1 \ne 1$ in the residue field. -/
theorem neg_one_ne_one_quotient_gen {k : Type*} [Field k] [NumberField k] {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) {v : HeightOneSpectrum (𝓞 k)} (hpv : (p : 𝓞 k) ∈ v.asIdeal) :
    (-1 : 𝓞 k ⧸ v.asIdeal) ≠ 1 := by
  have := charP_quotient_gen hp hpv
  intro h
  have h20 : ((2 : ℕ) : 𝓞 k ⧸ v.asIdeal) = 0 := by
    rw [Nat.cast_ofNat, ← one_add_one_eq_two]; nth_rw 1 [← h]; ring
  exact hp2 ((Nat.dvd_prime Nat.prime_two).mp
    ((CharP.cast_eq_zero_iff (𝓞 k ⧸ v.asIdeal) p 2).mp h20) |>.resolve_left hp.ne_one)

/-- Cardinality of the residue field of a quadratic number field at an unramified odd prime. -/
theorem natCard_quotient_of_quadratic_odd_prime {F : Type*} [Field F] [NumberField F]
    [IsGalois ℚ F] (hF2 : Module.finrank ℚ F = 2) {θ : 𝓞 F} {d : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : F)} = ⊤)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hcop : ¬ (p : ℤ) ∣ d)
    (hp_unram : p ∉ NumberField.ramifiedPrimes F)
    {v : HeightOneSpectrum (𝓞 F)} (hpv : (p : 𝓞 F) ∈ v.asIdeal) :
    Nat.card (𝓞 F ⧸ v.asIdeal) =
      p ^ (if @legendreSym p ⟨hp⟩ d = 1 then 1 else 2) := by
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨hover, he1, -⟩ := odd_prime_ramification_facts hp hp2 hp_unram hpv
  have _ : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (Nat.prime_iff_prime_int.mp hp).ne_zero).mpr
      (Nat.prime_iff_prime_int.mp hp)
  have hprod := Ideal.ramificationIdxIn_mul_inertiaDegIn_mul_ncard_primesOver
    ℤ ℚ F (𝓞 F) (Ideal.span {(p : ℤ)})
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx_of_isGalois ℤ ℚ F (𝓞 F)
        (Ideal.span {(p : ℤ)}) v.asIdeal,
      Ideal.inertiaDegIn_eq_inertiaDeg_of_isGalois ℤ ℚ F (𝓞 F)
        (Ideal.span {(p : ℤ)}) v.asIdeal,
      he1, one_mul, hF2] at hprod
  have hncard := NumberField.ncard_primesOver_quadratic_iff hmin hgen hp2 hcop
  rw [hF2] at hncard
  have h12 := NumberField.ncard_primesOver_eq_one_or_eq_two hF2 p
  have hf : v.asIdeal.inertiaDeg ℤ = if legendreSym p d = 1 then 1 else 2 := by
    by_cases hleg : legendreSym p d = 1
    · have hc2 : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 F)).ncard = 2 := hncard.mpr hleg
      rw [hc2] at hprod; simp [hleg]; omega
    · have hcne2 : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 F)).ncard ≠ 2 := mt hncard.mp hleg
      have hc1 : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 F)).ncard = 1 := by omega
      rw [hc1] at hprod; simp [hleg]; omega
  have habs := (Ideal.absNorm_pow_inertiaDeg (Ideal.span {(p : ℤ)}) v.asIdeal).symm
  have hp_abs : (Ideal.span {(p : ℤ)}).absNorm = p := by simp
  rwa [hp_abs, hf, Ideal.absNorm_eq_natCard] at habs

/-- A biquadratic adjoin over $\mathbb{Q}$ is simple over one quadratic intermediate field. -/
theorem quadratic_adjoin_top_of_biquad {a b : ℂ}
    {F E : IntermediateField ℚ ℂ} (hFE : F ≤ E)
    (hE : E = IntermediateField.adjoin ℚ ({a, b} : Set ℂ)) (haF : a ∈ F) :
    let _ : Algebra F E := (IntermediateField.inclusion hFE).toAlgebra
    IntermediateField.adjoin F {(⟨b, hE ▸ IntermediateField.subset_adjoin ℚ _ (by simp)⟩ : E)} =
      ⊤ := by
  intro _
  rw [eq_top_iff]
  intro x _
  let θ : E := ⟨b, hE ▸ IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let A := IntermediateField.adjoin F {θ}
  have hE_eq : IntermediateField.adjoin ℚ
      ({(⟨a, hE ▸ IntermediateField.subset_adjoin ℚ _ (by simp)⟩ : E), θ} : Set E) = ⊤ := by
    apply IntermediateField.map_injective E.val
    have hmap : (⊤ : IntermediateField ℚ E).map E.val = E := by
      ext z; simp [IntermediateField.mem_map]
    rw [IntermediateField.adjoin_map, hmap]
    conv_rhs => rw [hE]
    congr 1; ext z; simp [θ]
  have hle : (⊤ : IntermediateField ℚ E) ≤ A.restrictScalars ℚ := by
    rw [← hE_eq, IntermediateField.adjoin_le_iff]
    rintro y (rfl | rfl)
    · exact A.algebraMap_mem (⟨a, haF⟩ : F)
    · exact IntermediateField.mem_adjoin_simple_self F θ
  exact hle IntermediateField.mem_top

/-- Discriminant formula for a biquadratic adjoin over $\mathbb{Q}$. -/
theorem discr_biquadratic_adjoin {m d : ℤ} {a b : ℂ}
    (ha : a ^ 2 = ((m : ℤ) : ℂ)) (hb : b ^ 2 = ((d : ℤ) : ℂ))
    (hm_sf : Squarefree m) (hm1 : m ≠ 1) (hd_sf : Squarefree d) (hd1 : d ≠ 1)
    (hmd_sf : Squarefree (m * d)) (hmd1 : m * d ≠ 1)
    {E : IntermediateField ℚ ℂ} [NumberField E]
    (hE : E = IntermediateField.adjoin ℚ ({a, b} : Set ℂ)) :
    NumberField.discr E =
      TauCeti.Multiquadratic.fundamentalDiscriminant m *
        TauCeti.Multiquadratic.fundamentalDiscriminant d *
        TauCeti.Multiquadratic.fundamentalDiscriminant (m * d) := by
  have ha' : a ^ 2 = algebraMap ℚ ℂ (m : ℚ) := by simp [ha]
  have hb' : b ^ 2 = algebraMap ℚ ℂ (d : ℚ) := by simp [hb]
  have hna : ¬ IsSquare ((m : ℤ) : ℚ) :=
    not_isSquare_intCast_of_squarefree_of_ne_one hm_sf hm1
  have hnb : ¬ IsSquare ((d : ℤ) : ℚ) :=
    not_isSquare_intCast_of_squarefree_of_ne_one hd_sf hd1
  have hnab : ¬ IsSquare ((m : ℚ) * (d : ℚ)) := by
    rw [← Int.cast_mul]
    exact not_isSquare_intCast_of_squarefree_of_ne_one hmd_sf hmd1
  have hxy : (a * b) ^ 2 = algebraMap ℚ ℂ ((m * d : ℤ) : ℚ) := by
    rw [mul_pow, ha', hb', ← map_mul]; push_cast; ring
  have hd1' := TauCeti.Multiquadratic.discr_adjoin_sq_eq hm_sf ha' hna
  have hd2' := TauCeti.Multiquadratic.discr_adjoin_sq_eq hd_sf hb' hnb
  have hd3' : @NumberField.discr ℚ⟮a * b⟯ _
      (TauCeti.Multiquadratic.numberField_adjoin_of_sq_eq
        (r := (m : ℚ) * (d : ℚ)) (by rw [mul_pow, ha', hb', ← map_mul])) =
      TauCeti.Multiquadratic.fundamentalDiscriminant (m * d) :=
    (congrArg (@NumberField.discr _ _) (Subsingleton.elim _ _)).trans
      (TauCeti.Multiquadratic.discr_adjoin_sq_eq hmd_sf hxy (by simpa [Int.cast_mul] using hnab))
  let nfA : NumberField (IntermediateField.adjoin ℚ ({a, b} : Set ℂ)) :=
    { to_finiteDimensional := by
        have hset : ({a, b} : Set ℂ) = Set.range (![a, b] : Fin 2 → ℂ) := by
          ext z
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
            Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
          tauto
        rw [hset]
        exact TauCeti.Multiquadratic.finiteDimensional_adjoin_range
          (d := ![(m : ℚ), (d : ℚ)]) (fun i ↦ by fin_cases i <;> simp [ha, hb]) }
  have hbiq := TauCeti.Multiquadratic.discr_biquadratic_eq_mul ha' hb' hna hnb hnab
  have hcongr := @NumberField.discr_eq_discr_of_algEquiv E _ _ _ _ nfA
    (IntermediateField.equivOfEq hE)
  have hsub : @NumberField.discr ℚ⟮a, b⟯ _ nfA = _ :=
    (congrArg (@NumberField.discr _ _) (Subsingleton.elim _ _)).trans hbiq
  rw [hcongr, hsub, hd1', hd2', hd3']

/-- Number of ramified infinite places in a quadratic extension of number fields. -/
theorem card_ramified_infinitePlaces_eq {k L : Type*} [Field k] [NumberField k]
    [Field L] [NumberField L] [Algebra k L] [IsGalois k L] (hdeg : Module.finrank k L = 2) :
    {v : InfinitePlace k | ¬ v.IsUnramifiedIn L}.ncard =
      2 * Fintype.card (InfinitePlace k) - Fintype.card (InfinitePlace L) := by
  classical
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  have hcardL : Fintype.card (InfinitePlace L) =
      (Finset.univ.filter fun w : InfinitePlace k ↦ w.IsUnramifiedIn L).card * Module.finrank k L +
        (Finset.univ.filter fun w : InfinitePlace k ↦ w.IsUnramifiedIn L)ᶜ.card *
          (Module.finrank k L / 2) := by
    convert InfinitePlace.card_eq_card_isUnramifiedIn k L
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (InfinitePlace k))) (fun v ↦ v.IsUnramifiedIn L)
  rw [Finset.card_univ] at hpart
  have hcompl : (Finset.univ.filter fun w : InfinitePlace k ↦ w.IsUnramifiedIn L)ᶜ =
      Finset.univ.filter (fun v : InfinitePlace k ↦ ¬ v.IsUnramifiedIn L) := by ext v; simp
  rw [hdeg, hcompl] at hcardL; omega

end Papers.arxiv_1905_01225
