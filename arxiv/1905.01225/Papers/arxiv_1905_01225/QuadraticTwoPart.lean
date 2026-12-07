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

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Papers.arxiv_1905_01225.Defs
public import TauCeti.NumberTheory.Multiquadratic.Quadratic.GenusCharacter.PrincipalGenus
public import TauCeti.NumberTheory.Multiquadratic.Quadratic.TwoRank
public import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Basic

import PaperLib.NumberTheory.Multiquadratic.KurodaFormula.RealExamples
import Mathlib.GroupTheory.Sylow
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import TauCeti.Algebra.Squarefree
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.NumberTheory.Multiquadratic.Quadratic.GenusCharacter.OrdinaryTwoRank
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.IntegralSqrt
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.TotallyComplex
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.NarrowClassGroup
import TauCeti.NumberTheory.NumberField.Quadratic.RamifiedPrimesClassGroup
import TauCeti.NumberTheory.NumberField.Quadratic.RingOfIntegers

/-!
# Quadratic $2$-Class Number Formulas of Conner–Hurrelbrink and Kaplan

Formalizes reusable `NarrowClassGroup` / `PrincipalGenus` $2$-part helpers and all
Conner–Hurrelbrink (1988) and Kaplan (1976) quadratic $2$-class number formulas cited in
Sections 5.3–5.4 of Azizi–Chems-Eddin–Zekhnini (`arXiv:1905.01225v4`):

1. Narrow-to-wide $2$-part relations, Helper A (exact $2$-part from independent $2$-torsion genus
   vectors), and Helper B ($2^{r+1}$ divisibility from a nontrivial square $2$-torsion class).
2. $q_1 \equiv q_2 \equiv 3 \pmod 8$ ($q_1 \ne q_2$): $4 \mid h_2(-q_1 q_2)$ and
   $8 \mid h_2(-2 q_1 q_2)$.
3. $p \equiv 5 \pmod 8$, $q \equiv 7 \pmod 8$: $h_2(pq) = h_2(2pq) = 2$; $h_2(-pq) = 2$,
   $h_2(-2pq) = 4$ for $(p/q) = -1$; and $4 \mid h_2(-pq)$, $8 \mid h_2(-2pq)$ for $(p/q) = 1$.
4. $q_1 \equiv 3 \pmod 8$, $q_2 \equiv 7 \pmod 8$: $h_2(q_1 q_2) = 1$, $h_2(2 q_1 q_2) = 2$;
   $h_2(-q_1 q_2) = h_2(-2 q_1 q_2) = 4$ for $(q_1/q_2) = -1$; and $8 \mid h_2(-q_1 q_2)$,
   $8 \mid h_2(-2 q_1 q_2)$ for $(q_1/q_2) = 1$.

## Main declarations

- Narrow-to-wide:
  `Papers.arxiv_1905_01225.twoClassNumber_eq_two_pow_padicValNat_card_narrowClassGroup`,
  `Papers.arxiv_1905_01225.card_narrowClassGroup_eq_two_mul_classNumber_of_norm_ne_neg_one`,
  `Papers.arxiv_1905_01225.two_mul_twoClassNumber_eq_narrowTwoPart_of_dvd_mod_four_eq_three`.
- Helpers A & B:
  `Papers.arxiv_1905_01225.two_pow_padicValNat_card_eq_two_pow_of_linearIndependent`,
  `Papers.arxiv_1905_01225.two_pow_padicValNat_card_narrowClassGroup_eq_of_linearIndependent`,
  `Papers.arxiv_1905_01225.two_pow_add_one_dvd_two_pow_padicValNat_card`,
  `Papers.arxiv_1905_01225.two_pow_twoRank_add_one_dvd_twoClassNumber_of_genusChar_eq_one`.
- Case $(3, 3) \bmod 8$:
  `Papers.arxiv_1905_01225.four_dvd_twoClassNumber_neg_mul_of_mod_eight_eq_three`,
  `Papers.arxiv_1905_01225.eight_dvd_twoClassNumber_neg_two_mul_of_mod_eight_eq_three`.
- Case $(5, 7) \bmod 8$: `Papers.arxiv_1905_01225.twoClassNumber_mul_of_mod_eight_eq_five_seven`,
  `Papers.arxiv_1905_01225.twoClassNumber_two_mul_of_mod_eight_eq_five_seven`,
  `Papers.arxiv_1905_01225.twoClassNumber_neg_mul_of_mod_eight_eq_five_seven`,
  `Papers.arxiv_1905_01225.four_dvd_twoClassNumber_neg_mul_of_mod_eight_eq_five_seven`,
  `Papers.arxiv_1905_01225.twoClassNumber_neg_two_mul_of_mod_eight_eq_five_seven`,
  `Papers.arxiv_1905_01225.eight_dvd_twoClassNumber_neg_two_mul_of_mod_eight_eq_five_seven`.
- Case $(3, 7) \bmod 8$: `Papers.arxiv_1905_01225.twoClassNumber_mul_of_mod_eight_eq_three_seven`,
  `Papers.arxiv_1905_01225.twoClassNumber_two_mul_of_mod_eight_eq_three_seven`,
  `Papers.arxiv_1905_01225.twoClassNumber_neg_mul_of_mod_eight_eq_three_seven`,
  `Papers.arxiv_1905_01225.eight_dvd_twoClassNumber_neg_mul_of_mod_eight_eq_three_seven`,
  `Papers.arxiv_1905_01225.twoClassNumber_neg_two_mul_of_mod_eight_eq_three_seven`,
  `Papers.arxiv_1905_01225.eight_dvd_twoClassNumber_neg_two_mul_of_mod_eight_eq_three_seven`.

## Source correspondence

- `main.tex` (Sections 5.3–5.4, `arXiv:1905.01225v4`):
  Proposition 5.10 (, lines 771–784), Proposition 5.13 (,
  lines 834–877), Proposition 5.14 (, lines 888–895), Theorem 5.16
  (, lines 958–977), Theorem 5.17 (lines 989–997), citing
  `\cite[Corollaries 18.4, 19.6, 19.7]{connor88}` and
  `\cite[Proposition B_{10}', p. 353]{kaplan76}`.
-/

public section

namespace Papers.arxiv_1905_01225

open IntermediateField Module NumberField Polynomial TauCeti.Multiquadratic
open scoped NumberField nonZeroDivisors

/-! ### 1. Reusable `NarrowClassGroup`, `PrincipalGenus`, and `TwoRank` helpers -/

/-- For a totally complex number field $F$, $h_2(F)$ equals the $2$-part of
$\lvert \mathrm{Cl}^+(F) \rvert$. -/
theorem twoClassNumber_eq_two_pow_padicValNat_card_narrowClassGroup (F : Type*) [Field F]
    [NumberField F] [IsTotallyComplex F] :
    twoClassNumber F = 2 ^ padicValNat 2 (Nat.card (NumberField.NarrowClassGroup F)) := by
  rw [twoClassNumber_def, NumberField.classNumber, Fintype.card_eq_nat_card,
    Nat.card_congr (NumberField.NarrowClassGroup.toClassGroupEquiv (K := F)).toEquiv]

/-- For a real quadratic field $F = \mathbb{Q}(\sqrt{m})$ ($m > 0$ squarefree) with no unit of
norm $-1$, $\lvert \mathrm{Cl}^+(F) \rvert = 2 h(F)$. -/
theorem card_narrowClassGroup_eq_two_mul_classNumber_of_norm_ne_neg_one {F : Type*} [Field F]
    [NumberField F] {θ : 𝓞 F} {m : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C m)
    (hgen : Algebra.adjoin ℚ {(θ : F)} = ⊤) (hm : 0 < m)
    (hu : ∀ u : (𝓞 F)ˣ, Algebra.norm ℚ ((u : 𝓞 F) : F) ≠ -1) :
    Nat.card (NumberField.NarrowClassGroup F) = 2 * NumberField.classNumber F := by
  rw [TauCeti.NumberField.NarrowClassGroup.card_eq_two_mul_card_classGroup_of_forall_norm_ne_neg_one
    hmin hgen hm hu, NumberField.classNumber, Fintype.card_eq_nat_card]

/-- For a real quadratic field $F = \mathbb{Q}(\sqrt{m})$ ($m > 0$ squarefree) whose radicand has
a factor $q \equiv 3 \pmod 4$, the $2$-part of $\lvert \mathrm{Cl}^+(F) \rvert$ is $2 h_2(F)$. -/
theorem two_mul_twoClassNumber_eq_narrowTwoPart_of_dvd_mod_four_eq_three {F : Type*} [Field F]
    [NumberField F] {θ : 𝓞 F} {m : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C m)
    (hgen : Algebra.adjoin ℚ {(θ : F)} = ⊤) (hsf : Squarefree m) (hm : 0 < m) {q : ℕ}
    (hq4 : q % 4 = 3) (hqm : (q : ℤ) ∣ m) :
    2 * twoClassNumber F = 2 ^ padicValNat 2 (Nat.card (NumberField.NarrowClassGroup F)) := by
  have hcard : Nat.card (NumberField.NarrowClassGroup F) = 2 * NumberField.classNumber F :=
    card_narrowClassGroup_eq_two_mul_classNumber_of_norm_ne_neg_one hmin hgen hm
      fun u ↦ TauCeti.NumberField.norm_ne_neg_one_of_mod_four_eq_three_of_dvd hmin hgen hsf
        hq4 hqm (u : 𝓞 F)
  have hne : NumberField.classNumber F ≠ 0 := (NumberField.classNumber_pos F).ne'
  rw [hcard, twoClassNumber_def, Nat.padicValNat_def, Nat.padicValNat_def,
    multiplicity_base_mul one_lt_two hne, pow_add, pow_one, mul_comm]

private lemma mem_sylow_two_iff {G : Type*} [CommGroup G] (P : Sylow 2 G) (g : G) :
    g ∈ (P : Subgroup G) ↔ ∃ n : ℕ, g ^ (2 ^ n) = 1 := by
  let Q : Subgroup G :=
    { carrier := {x : G | ∃ n : ℕ, x ^ (2 ^ n) = 1}
      one_mem' := ⟨0, by simp⟩
      mul_mem' := fun {a b} ⟨m, hm⟩ ⟨n, hn⟩ ↦ ⟨m + n, by
        rw [mul_pow, pow_add, pow_mul, hm, one_pow, one_mul, pow_mul', hn, one_pow]⟩
      inv_mem' := fun ⟨n, hn⟩ ↦ ⟨n, by rw [inv_pow, hn, inv_one]⟩ }
  have hQ : IsPGroup 2 Q := by
    rw [isPGroup_iff_pow_pow_eq_one]; rintro ⟨x, n, hn⟩; exact ⟨n, Subtype.ext (by simpa using hn)⟩
  have hP_eq : (P : Subgroup G) = Q := le_antisymm
    (fun x hx ↦ let ⟨n, hn⟩ := isPGroup_iff_pow_pow_eq_one.mp P.isPGroup ⟨x, hx⟩
      ⟨n, congrArg Subtype.val hn⟩)
    (hQ.le_sylow_of_normal P)
  rw [hP_eq]; rfl

private lemma elemTwoQuot_ite {G : Type*} [CommGroup G] (a : ZMod 2) (x : G) :
    TauCeti.elementaryTwoQuotientMk (if a = 0 then (1 : G) else x) =
      a • TauCeti.elementaryTwoQuotientMk x := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have ha1 : a = 1 := by revert a ha; decide
    simp [ha1]

/-- **Helper A (group form):** if a finite commutative group $G$ of $2$-rank $r$ contains $r$
elements of order dividing $2$ whose images in $G / G^2$ are $\mathbb{F}_2$-linearly independent,
then $G$ has no element of order $4$ and the $2$-part of $\lvert G \rvert$ equals $2^r$. -/
theorem two_pow_padicValNat_card_eq_two_pow_of_linearIndependent {G : Type*} [CommGroup G]
    [Finite G] {r : ℕ} (hr : TauCeti.twoRank G = r) (c : Fin r → G) (hc2 : ∀ i, c i ^ 2 = 1)
    (hind : LinearIndependent (ZMod 2) (fun i ↦ TauCeti.elementaryTwoQuotientMk (c i))) :
    (∀ b : G, b ^ 4 = 1 → b ^ 2 = 1) ∧ 2 ^ padicValNat 2 (Nat.card G) = 2 ^ r := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype G := Fintype.ofFinite G
  let P : Sylow 2 G := default
  let v : Fin r → TauCeti.ElementaryTwoQuotient G := fun i ↦ TauCeti.elementaryTwoQuotientMk (c i)
  let f : (Fin r → ZMod 2) → {g : G // g ^ 2 = 1} := fun ε ↦
    ⟨∏ i : Fin r, if ε i = 0 then 1 else c i, by
      rw [← Finset.prod_pow]
      exact Finset.prod_eq_one fun i _ ↦ by split_ifs <;> simp [hc2 i]⟩
  have hmk_f : ∀ ε : Fin r → ZMod 2,
      TauCeti.elementaryTwoQuotientMk (f ε).1 = ∑ i : Fin r, ε i • v i := fun ε ↦ by
    dsimp only [f, v]; rw [TauCeti.elementaryTwoQuotientMk_prod]
    exact Finset.sum_congr rfl fun i _ ↦ elemTwoQuot_ite (ε i) (c i)
  have hf_inj : Function.Injective f := by
    intro ε δ h
    have hmk : ∑ i : Fin r, ε i • v i = ∑ i : Fin r, δ i • v i := by
      rw [← hmk_f ε, ← hmk_f δ, congrArg Subtype.val h]
    have hdiff : ∑ i : Fin r, (ε i - δ i) • v i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, hmk, sub_self]
    have hz := (Fintype.linearIndependent_iff.mp hind) (fun i ↦ ε i - δ i) hdiff
    ext i; exact sub_eq_zero.mp (hz i)
  have hcard_two : Nat.card {g : G // g ^ 2 = 1} = 2 ^ r := by
    rw [← TauCeti.card_elementaryTwoQuotient_eq_card_twoTorsion,
      TauCeti.card_elementaryTwoQuotient_eq_two_pow_twoRank, hr]
  have hf_bij : Function.Bijective f := by
    let _ : Fintype {g : G // g ^ 2 = 1} := Fintype.ofFinite _
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_two,
      Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card 2]
  have hno_sq : ∀ g : G, g ^ 2 = 1 → IsSquare g → g = 1 := by
    intro g hg2 hgsq
    obtain ⟨ε, hε⟩ := hf_bij.2 ⟨g, hg2⟩
    have hsum : ∑ i : Fin r, ε i • v i = 0 := by
      rw [← hmk_f ε, congrArg Subtype.val hε]
      exact (TauCeti.elementaryTwoQuotientMk_eq_zero_iff g).mpr hgsq
    have hε0 := (Fintype.linearIndependent_iff.mp hind) ε hsum
    have hg1 : g = (f ε).1 := congrArg Subtype.val hε.symm
    rw [hg1]; change (∏ i : Fin r, if ε i = 0 then 1 else c i) = 1
    exact Finset.prod_eq_one fun i _ ↦ by simp [hε0 i]
  have h_no4 : ∀ b : G, b ^ 4 = 1 → b ^ 2 = 1 := fun b hb4 ↦
    hno_sq (b ^ 2) (by rw [← pow_mul]; exact hb4) ⟨b, sq b⟩
  have hP_two : ∀ g ∈ (P : Subgroup G), g ^ 2 = 1 := by
    intro g hgP
    obtain ⟨n, hn⟩ := (mem_sylow_two_iff P g).mp hgP
    induction n generalizing g with
    | zero => simp only [pow_zero, pow_one] at hn; rw [hn, one_pow]
    | succ k ih =>
      rcases k with _ | m
      · simpa using hn
      · have hstep : (g ^ (2 ^ m)) ^ 4 = 1 := by
          rw [← pow_mul, show 2 ^ m * 4 = 2 ^ (m + 2) by ring]; exact hn
        exact ih g hgP (by
          rw [show 2 ^ (m + 1) = 2 ^ m * 2 by ring, pow_mul]; exact h_no4 (g ^ (2 ^ m)) hstep)
  have hP_card : Nat.card (P : Subgroup G) = 2 ^ r := by
    rw [← hcard_two]
    refine Nat.card_congr
      { toFun := fun ⟨g, hg⟩ ↦ ⟨g, hP_two g hg⟩
        invFun := fun ⟨g, hg⟩ ↦ ⟨g, (mem_sylow_two_iff P g).mpr ⟨1, by simpa using hg⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [P.card_eq_multiplicity, Nat.factorization_def _ Nat.prime_two, ← Nat.padicValNat_def]
    at hP_card
  exact ⟨h_no4, hP_card⟩

/-- **Helper A (narrow genus-character form):** if $\mathrm{rank}_2 \mathrm{Cl}^+(F) = r$ and $r$
narrow $2$-torsion classes have $\mathbb{F}_2$-linearly independent genus-character vectors, then
the $2$-part of $\lvert \mathrm{Cl}^+(F) \rvert$ equals $2^r$. -/
theorem two_pow_padicValNat_card_narrowClassGroup_eq_of_linearIndependent {F : Type*} [Field F]
    [NumberField F] {θ : 𝓞 F} {d : ℤ} {s : Finset ℤ}
    (hs : ∀ P ∈ s, IsPrimeDiscriminant P)
    (heven : ∀ P ∈ s, ∀ P' ∈ s,
      IsEvenPrimeDiscriminant P → IsEvenPrimeDiscriminant P' → P = P')
    (hprod : ∏ P ∈ s, P = fundamentalDiscriminant d)
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : F)} = ⊤)
    (hsf : Squarefree d) {r : ℕ} (hr : NumberField.NarrowClassGroup.twoRank F = r)
    (c : Fin r → NumberField.NarrowClassGroup F) (hc2 : ∀ i, c i ^ 2 = 1)
    (hind : LinearIndependent (ZMod 2)
      (fun i ↦ genusCharFunElementaryTwoQuotientFamilyLinearMap hs heven hprod hmin hgen hsf
        (TauCeti.elementaryTwoQuotientMk (c i)))) :
    2 ^ padicValNat 2 (Nat.card (NumberField.NarrowClassGroup F)) = 2 ^ r := by
  have hind_src : LinearIndependent (ZMod 2)
      (fun i ↦ TauCeti.elementaryTwoQuotientMk (c i)) := by
    set Φ := genusCharFunElementaryTwoQuotientFamilyLinearMap hs heven hprod hmin hgen hsf
    rw [Fintype.linearIndependent_iff] at hind ⊢
    intro g hg
    apply hind g
    calc ∑ i, g i • Φ (TauCeti.elementaryTwoQuotientMk (c i))
        = ∑ i, Φ (g i • TauCeti.elementaryTwoQuotientMk (c i)) :=
          Finset.sum_congr rfl fun i _ ↦ (Φ.map_smul (g i) _).symm
      _ = Φ (∑ i, g i • TauCeti.elementaryTwoQuotientMk (c i)) := (map_sum Φ _ _).symm
      _ = 0 := by rw [hg, map_zero]
  rw [NumberField.NarrowClassGroup.twoRank_def, ← TauCeti.twoRank_def] at hr
  exact (two_pow_padicValNat_card_eq_two_pow_of_linearIndependent hr c hc2 hind_src).2

/-- **Helper B (group form):** if a finite commutative group $G$ of $2$-rank $r$ has a nontrivial
$2$-torsion square $c = b^2$, then $2^{r+1}$ divides the $2$-part of $\lvert G \rvert$. -/
theorem two_pow_add_one_dvd_two_pow_padicValNat_card {G : Type*} [CommGroup G] [Finite G]
    {r : ℕ} (hr : TauCeti.twoRank G = r) {c : G} (hc2 : c ^ 2 = 1) (hc1 : c ≠ 1)
    (hsq : IsSquare c) :
    2 ^ (r + 1) ∣ 2 ^ padicValNat 2 (Nat.card G) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype G := Fintype.ofFinite G
  let P : Sylow 2 G := default
  obtain ⟨b, rfl⟩ := hsq
  have hb4 : b ^ (2 ^ 2) = 1 :=
    calc b ^ (2 ^ 2) = (b * b) ^ 2 := by rw [show (2 ^ 2 : ℕ) = 2 * 2 by norm_num, pow_mul, sq b]
      _ = 1 := hc2
  have hbP : b ∈ (P : Subgroup G) := (mem_sylow_two_iff P b).mpr ⟨2, hb4⟩
  have hne : ∀ g : G, g ^ 2 = 1 → g ≠ b := fun g hg2 hgb ↦ by
    apply hc1; rw [← pow_two, ← hgb, hg2]
  let ι : Option {g : G // g ^ 2 = 1} → (P : Subgroup G) := fun o ↦ match o with
    | none => ⟨b, hbP⟩
    | some ⟨g, hg⟩ => ⟨g, (mem_sylow_two_iff P g).mpr ⟨1, by simpa using hg⟩⟩
  have hι_inj : Function.Injective ι := by
    rintro (_ | ⟨g₁, hg₁⟩) (_ | ⟨g₂, hg₂⟩) h
    · rfl
    · exact absurd (congrArg (fun x : (P : Subgroup G) ↦ (x : G)) h).symm (hne g₂ hg₂)
    · exact absurd (congrArg (fun x : (P : Subgroup G) ↦ (x : G)) h) (hne g₁ hg₁)
    · congr 1; exact Subtype.ext (congrArg (fun x : (P : Subgroup G) ↦ (x : G)) h)
  have hcard_lt : 2 ^ r < 2 ^ padicValNat 2 (Nat.card G) := by
    have h1 := Nat.card_le_card_of_injective ι hι_inj
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card,
      ← TauCeti.card_elementaryTwoQuotient_eq_card_twoTorsion,
      TauCeti.card_elementaryTwoQuotient_eq_two_pow_twoRank, hr, P.card_eq_multiplicity,
      Nat.factorization_def _ Nat.prime_two, ← Nat.padicValNat_def] at h1
    omega
  exact Nat.pow_dvd_pow 2 ((Nat.pow_lt_pow_iff_right one_lt_two).mp hcard_lt)

/-- **Helper B (imaginary quadratic principal-genus form):** if a totally complex quadratic field
$F$ of $2$-rank $r$ has a nontrivial $2$-torsion class on which every genus character equals $1$,
then $2^{r+1} \mid h_2(F)$. -/
theorem two_pow_twoRank_add_one_dvd_twoClassNumber_of_genusChar_eq_one {F : Type*} [Field F]
    [NumberField F] [IsTotallyComplex F] {θ : 𝓞 F} {d : ℤ} {s : Finset ℤ}
    (hs : ∀ P ∈ s, IsPrimeDiscriminant P)
    (heven : ∀ P ∈ s, ∀ P' ∈ s,
      IsEvenPrimeDiscriminant P → IsEvenPrimeDiscriminant P' → P = P')
    (hprod : ∏ P ∈ s, P = fundamentalDiscriminant d)
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : F)} = ⊤)
    (hsf : Squarefree d) {r : ℕ} (hr : ClassGroup.twoRank (𝓞 F) = r)
    {c : NumberField.NarrowClassGroup F} (hc2 : c ^ 2 = 1) (hc1 : c ≠ 1)
    (hchar : ∀ P (hP : P ∈ s), genusCharFunNarrowClassGroupHom hs heven hprod hmin hgen hsf
      (Finset.singleton_subset_iff.mpr hP) c = 1) :
    2 ^ (r + 1) ∣ twoClassNumber F := by
  have hsq : IsSquare c :=
    (isSquare_iff_forall_genusCharFunNarrowClassGroupHom_eq_one hs heven hprod hmin hgen hsf
      c).mpr hchar
  rw [twoClassNumber_eq_two_pow_padicValNat_card_narrowClassGroup F]
  have hr_narrow : TauCeti.twoRank (NumberField.NarrowClassGroup F) = r := by
    rw [TauCeti.twoRank_def, ← NumberField.NarrowClassGroup.twoRank_def,
      NumberField.NarrowClassGroup.twoRank_eq_classGroupTwoRank]
    exact hr
  exact two_pow_add_one_dvd_two_pow_padicValNat_card hr_narrow hc2 hc1 hsq

private lemma quadraticSubfield_setup {m : ℤ} (hsf : Squarefree m) (hm1 : m ≠ 1) :
    Module.finrank ℚ (quadraticSubfield m) = 2 ∧
      ∃ θ : 𝓞 (quadraticSubfield m),
        minpoly ℤ θ = X ^ 2 - C m ∧ Algebra.adjoin ℚ {(θ : quadraticSubfield m)} = ⊤ := by
  have hnsq : ¬ IsSquare ((m : ℤ) : ℚ) := not_isSquare_intCast_of_squarefree_of_ne_one hsf hm1
  let r : quadraticSubfield m :=
    ⟨csqrtInt m, IntermediateField.mem_adjoin_simple_self ℚ (csqrtInt m)⟩
  have hr_int : r ^ 2 = algebraMap ℤ (quadraticSubfield m) m :=
    Subtype.ext (by simp [r, csqrtInt_sq])
  have hr_rat : r ^ 2 = algebraMap ℚ (quadraticSubfield m) (m : ℚ) := by
    rw [hr_int, IsScalarTower.algebraMap_apply ℤ ℚ (quadraticSubfield m)]; simp
  have htop : IntermediateField.adjoin ℚ ({r} : Set (quadraticSubfield m)) = ⊤ := by
    apply IntermediateField.map_injective (quadraticSubfield m).val
    have hmap : (⊤ : IntermediateField ℚ (quadraticSubfield m)).map (quadraticSubfield m).val =
        quadraticSubfield m := by
      ext z; simp [IntermediateField.mem_map]
    rw [IntermediateField.adjoin_map, Set.image_singleton, hmap]; rfl
  have hfin : Module.finrank ℚ (quadraticSubfield m) = 2 := by
    rw [← IntermediateField.finrank_top', ← htop]
    exact TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hr_rat hnsq
  exact ⟨hfin, NumberField.integralSqrt hr_int, NumberField.minpoly_integralSqrt hr_int hnsq,
    TauCeti.Multiquadratic.adjoin_integralSqrt_eq_top hfin hr_int hnsq⟩

private lemma isTotallyComplex_quadraticSubfield_of_neg {m : ℤ} (hm : m < 0) :
    IsTotallyComplex (quadraticSubfield m) :=
  NumberField.isTotallyComplex_of_sq_ratCast_of_neg
    (x := (⟨csqrtInt m, IntermediateField.mem_adjoin_simple_self ℚ (csqrtInt m)⟩ :
      quadraticSubfield m))
    (r := (m : ℚ)) (Subtype.ext (by simp [csqrtInt_sq])) (by exact_mod_cast hm)

private lemma exists_ramified_prime_ideal {F : Type*} [Field F] [NumberField F] {θ : 𝓞 F} {d : ℤ}
    (hfin : Module.finrank ℚ F = 2) (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : F)} = ⊤) (hsf : Squarefree d) {p : ℕ} (hp : p.Prime)
    (hpd : (p : ℤ) ∣ fundamentalDiscriminant d) :
    ∃ 𝔭 : (Ideal (𝓞 F))⁰, Ideal.absNorm (𝔭 : Ideal (𝓞 F)) = p ∧
      NumberField.NarrowClassGroup.mk0 𝔭 ^ 2 = 1 ∧ ClassGroup.mk0 𝔭 ^ 2 = 1 := by
  have hram : p ∈ NumberField.ramifiedPrimes F :=
    (mem_ramifiedPrimes_iff_dvd_fundamentalDiscriminant hmin hgen hsf hp).mpr hpd
  obtain ⟨𝔭, h𝔭_prime, h𝔭_ne0, h𝔭_over⟩ :=
    NumberField.exists_prime_ne_zero_liesOver (K := F) p hp
  let _ := h𝔭_prime; let _ := h𝔭_over
  exact ⟨⟨𝔭, mem_nonZeroDivisors_of_ne_zero h𝔭_ne0⟩,
    NumberField.absNorm_eq_of_mem_ramifiedPrimes hfin hram 𝔭,
    NumberField.NarrowClassGroup.mk0_sq_eq_one_of_mem_ramifiedPrimes hfin hram 𝔭,
    NumberField.classGroupMk0_sq_eq_one_of_mem_ramifiedPrimes hfin hram 𝔭⟩

private lemma absNorm_eq_norm_of_classGroupMk0_eq_one {F : Type*} [Field F] [NumberField F]
    {I : (Ideal (𝓞 F))⁰} {α : 𝓞 F} (hα : (I : Ideal (𝓞 F)) = Ideal.span {α})
    (hpos : 0 ≤ Algebra.norm ℤ α) :
    Algebra.norm ℤ α = (Ideal.absNorm (I : Ideal (𝓞 F)) : ℤ) := by
  have hna : (Algebra.norm ℤ α).natAbs = Ideal.absNorm (I : Ideal (𝓞 F)) := by
    rw [← Ideal.absNorm_span_singleton]; exact congrArg Ideal.absNorm hα.symm
  rw [← Int.natAbs_of_nonneg hpos, hna]

private lemma classGroupMk0_ne_one_of_norm_lt {F : Type*} [Field F] [NumberField F] {θ : 𝓞 F}
    {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : F)} = ⊤)
    (hsf : Squarefree d) (hd : d < 0) (hd4 : d % 4 ≠ 1) {I : (Ideal (𝓞 F))⁰}
    (hnsq : ¬ IsSquare (Ideal.absNorm (I : Ideal (𝓞 F))))
    (hlt : (Ideal.absNorm (I : Ideal (𝓞 F)) : ℤ) < -d) :
    ClassGroup.mk0 I ≠ 1 := by
  intro h1
  obtain ⟨α, hα⟩ := (ClassGroup.mk0_eq_one_iff I.2).mp h1
  obtain ⟨A, B, hAB⟩ :=
    NumberField.exists_sq_sub_mul_sq_eq_norm_of_mod_four_ne_one hmin hgen hsf hd4 α
  have hpos : 0 ≤ Algebra.norm ℤ α := by rw [← hAB]; nlinarith
  rw [absNorm_eq_norm_of_classGroupMk0_eq_one hα hpos] at hAB
  rcases eq_or_ne B 0 with rfl | hB
  · apply hnsq; refine ⟨A.natAbs, ?_⟩
    exact_mod_cast (by
      rw [← sq, Int.natAbs_sq]; nlinarith : (Ideal.absNorm I.1 : ℤ) = (A.natAbs : ℤ) * A.natAbs)
  · have hB2 : 1 ≤ B ^ 2 := by rcases (by omega : B ≤ -1 ∨ 1 ≤ B) with h | h <;> nlinarith
    have hdB : -d ≤ -d * B ^ 2 := le_mul_of_one_le_right (by omega) hB2
    nlinarith [sq_nonneg A]

private lemma classGroupMk0_ne_one_of_four_mul_norm_lt {F : Type*} [Field F] [NumberField F]
    {θ : 𝓞 F} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : F)} = ⊤)
    (hsf : Squarefree d) (hd : d < 0) {I : (Ideal (𝓞 F))⁰}
    (hnsq : ¬ IsSquare (Ideal.absNorm (I : Ideal (𝓞 F))))
    (hlt : 4 * (Ideal.absNorm (I : Ideal (𝓞 F)) : ℤ) < -d) :
    ClassGroup.mk0 I ≠ 1 := by
  intro h1
  obtain ⟨α, hα⟩ := (ClassGroup.mk0_eq_one_iff I.2).mp h1
  obtain ⟨A, B, hAB⟩ := NumberField.exists_sq_sub_mul_sq_eq_four_mul_norm hmin hgen hsf α
  have hpos : 0 ≤ Algebra.norm ℤ α := by
    have : 0 ≤ 4 * Algebra.norm ℤ α := by rw [← hAB]; nlinarith
    omega
  rw [absNorm_eq_norm_of_classGroupMk0_eq_one hα hpos] at hAB
  rcases eq_or_ne B 0 with rfl | hB
  · have hA2 : A ^ 2 = 4 * (Ideal.absNorm (I : Ideal (𝓞 F)) : ℤ) := by linarith
    have h2A : (2 : ℤ) ∣ A :=
      Int.prime_two.dvd_of_dvd_pow ⟨2 * (Ideal.absNorm (I : Ideal (𝓞 F)) : ℤ), by
        rw [hA2]; ring⟩
    obtain ⟨k, rfl⟩ := h2A
    apply hnsq; refine ⟨k.natAbs, ?_⟩
    exact_mod_cast (by
      rw [← sq, Int.natAbs_sq]
      nlinarith : (Ideal.absNorm I.1 : ℤ) = (k.natAbs : ℤ) * k.natAbs)
  · have hB2 : 1 ≤ B ^ 2 := by rcases (by omega : B ≤ -1 ∨ 1 ≤ B) with h | h <;> nlinarith
    have hdB : -d ≤ -d * B ^ 2 := le_mul_of_one_le_right (by omega) hB2
    nlinarith [sq_nonneg A]

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma linearIndependent_comp_vecOne {α M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (f : α → M) {a : α} (ha : f a ≠ 0) :
    LinearIndependent (ZMod 2) (fun i : Fin 1 ↦ f (![a] i)) := by
  have heq : (fun i : Fin 1 ↦ f (![a] i)) = ![f a] := by ext i; fin_cases i; rfl
  rw [heq, Fintype.linearIndependent_iff]
  intro g hg i; fin_cases i
  have hg0 : g 0 • f a = 0 := by simpa using hg
  rcases zmod_two_eq_zero_or_one (g 0) with h0 | h0
  · exact h0
  · rw [h0, one_smul] at hg0; exact absurd hg0 ha

private lemma linearIndependent_comp_vecTwo {α M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (f : α → M) {a₀ a₁ : α} (h0 : f a₀ ≠ 0) (h1 : f a₁ ≠ 0) (hne : f a₀ ≠ f a₁) :
    LinearIndependent (ZMod 2) (fun i : Fin 2 ↦ f (![a₀, a₁] i)) := by
  have heq : (fun i : Fin 2 ↦ f (![a₀, a₁] i)) = ![f a₀, f a₁] := by
    ext i; fin_cases i <;> rfl
  rw [heq, Fintype.linearIndependent_iff]
  intro g hg i
  have hg' : g 0 • f a₀ + g 1 • f a₁ = 0 := by simpa using hg
  rcases zmod_two_eq_zero_or_one (g 0) with ha | ha <;>
    rcases zmod_two_eq_zero_or_one (g 1) with hb | hb <;> rw [ha, hb] at hg'
  · fin_cases i <;> assumption
  · simp only [zero_smul, zero_add, one_smul] at hg'; exact absurd hg' h1
  · simp only [one_smul, zero_smul, add_zero] at hg'; exact absurd hg' h0
  · simp only [one_smul] at hg'
    have h2 : (2 : ℕ) • f a₁ = 0 := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod 2) 2 (f a₁), ZMod.natCast_self, zero_smul]
    have htwo : f a₁ + f a₁ = 0 := by rwa [← two_nsmul]
    exact absurd (add_right_cancel (by rw [hg', htwo] : f a₀ + f a₁ = f a₁ + f a₁)) hne

private lemma not_isSquare_two_mul_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ IsSquare (2 * p) := by
  rintro ⟨k, hk⟩
  obtain ⟨m, rfl⟩ := Nat.prime_two.dvd_of_dvd_pow ⟨p, by rw [sq]; exact hk.symm⟩
  exact hp2 ((Nat.dvd_prime hp).mp ⟨m ^ 2, by linarith⟩ |>.resolve_left (by omega) |>.symm)

/-! ### 2. Genus-character and triple-discriminant automation helpers -/

private lemma prod_genusChar_eq_one {F : Type*} [Field F] [NumberField F] {θ : 𝓞 F} {d : ℤ}
    {s : Finset ℤ} (hs : ∀ P ∈ s, IsPrimeDiscriminant P)
    (heven : ∀ P ∈ s, ∀ P' ∈ s,
      IsEvenPrimeDiscriminant P → IsEvenPrimeDiscriminant P' → P = P')
    (hprod : ∏ P ∈ s, P = fundamentalDiscriminant d)
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : F)} = ⊤)
    (hsf : Squarefree d) (A : NumberField.NarrowClassGroup F) :
    ∏ P : ↥s, genusCharFunNarrowClassGroupHom hs heven hprod hmin hgen hsf
      (Finset.singleton_subset_iff.mpr P.2) A = 1 := by
  have hmem := (mem_range_genusCharFunElementaryTwoQuotientFamilyLinearMap_iff hs heven hprod hmin
    hgen hsf _).mp ⟨TauCeti.elementaryTwoQuotientMk A, rfl⟩
  apply Additive.ofMul.injective
  rw [ofMul_prod, ofMul_one]
  refine (Finset.sum_congr rfl fun P _ ↦ ?_).trans hmem
  rw [genusCharFunElementaryTwoQuotientFamilyLinearMap_apply,
    genusCharFunElementaryTwoQuotientLinearMap_mk]

private lemma genusChar_pair_eq {F : Type*} [Field F] [NumberField F] {θ : 𝓞 F} {d P₀ P₁ : ℤ}
    (h01 : P₀ ≠ P₁)
    (hs : ∀ P ∈ ({P₀, P₁} : Finset ℤ), IsPrimeDiscriminant P)
    (heven : ∀ P ∈ ({P₀, P₁} : Finset ℤ), ∀ P' ∈ ({P₀, P₁} : Finset ℤ),
      IsEvenPrimeDiscriminant P → IsEvenPrimeDiscriminant P' → P = P')
    (hprod : ∏ P ∈ ({P₀, P₁} : Finset ℤ), P = fundamentalDiscriminant d)
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : F)} = ⊤)
    (hsf : Squarefree d) (A : NumberField.NarrowClassGroup F) :
    genusCharFunNarrowClassGroupHom hs heven hprod hmin hgen hsf
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self P₀ {P₁})) A =
      genusCharFunNarrowClassGroupHom hs heven hprod hmin hgen hsf
        (Finset.singleton_subset_iff.mpr
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self P₁))) A := by
  have hP₀ : P₀ ∈ ({P₀, P₁} : Finset ℤ) := Finset.mem_insert_self P₀ {P₁}
  have hP₁ : P₁ ∈ ({P₀, P₁} : Finset ℤ) := Finset.mem_insert_of_mem (Finset.mem_singleton_self P₁)
  have hsum := prod_genusChar_eq_one hs heven hprod hmin hgen hsf A
  have hatt : ({P₀, P₁} : Finset ℤ).attach = {⟨P₀, hP₀⟩, ⟨P₁, hP₁⟩} := by
    ext ⟨z, hz⟩; simp [eq_comm]
  have hne : (⟨P₀, hP₀⟩ : ↥({P₀, P₁} : Finset ℤ)) ≠ ⟨P₁, hP₁⟩ :=
    fun h ↦ h01 (congrArg Subtype.val h)
  rw [Finset.univ_eq_attach, hatt, Finset.prod_pair hne] at hsum
  rcases Int.units_eq_one_or (genusCharFunNarrowClassGroupHom hs heven hprod hmin hgen hsf
      (Finset.singleton_subset_iff.mpr hP₀) A) with h0 | h0 <;>
    rcases Int.units_eq_one_or (genusCharFunNarrowClassGroupHom hs heven hprod hmin hgen hsf
      (Finset.singleton_subset_iff.mpr hP₁) A) with h1 | h1 <;>
    simp_all

private lemma genusChar_triple_prod {F : Type*} [Field F] [NumberField F] {θ : 𝓞 F}
    {d P₀ P₁ P₂ : ℤ} (h01 : P₀ ≠ P₁) (h02 : P₀ ≠ P₂) (h12 : P₁ ≠ P₂)
    (hs : ∀ P ∈ ({P₀, P₁, P₂} : Finset ℤ), IsPrimeDiscriminant P)
    (heven : ∀ P ∈ ({P₀, P₁, P₂} : Finset ℤ), ∀ P' ∈ ({P₀, P₁, P₂} : Finset ℤ),
      IsEvenPrimeDiscriminant P → IsEvenPrimeDiscriminant P' → P = P')
    (hprod : ∏ P ∈ ({P₀, P₁, P₂} : Finset ℤ), P = fundamentalDiscriminant d)
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : F)} = ⊤)
    (hsf : Squarefree d) (A : NumberField.NarrowClassGroup F) :
    genusCharFunNarrowClassGroupHom hs heven hprod hmin hgen hsf
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self P₀ {P₁, P₂})) A *
      genusCharFunNarrowClassGroupHom hs heven hprod hmin hgen hsf
        (Finset.singleton_subset_iff.mpr
          (Finset.mem_insert_of_mem (Finset.mem_insert_self P₁ {P₂}))) A *
      genusCharFunNarrowClassGroupHom hs heven hprod hmin hgen hsf
        (Finset.singleton_subset_iff.mpr
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self P₂))))
        A = 1 := by
  have hP₀ : P₀ ∈ ({P₀, P₁, P₂} : Finset ℤ) := Finset.mem_insert_self P₀ {P₁, P₂}
  have hP₁ : P₁ ∈ ({P₀, P₁, P₂} : Finset ℤ) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self P₁ {P₂})
  have hP₂ : P₂ ∈ ({P₀, P₁, P₂} : Finset ℤ) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self P₂))
  have hsum := prod_genusChar_eq_one hs heven hprod hmin hgen hsf A
  have hatt : ({P₀, P₁, P₂} : Finset ℤ).attach = {⟨P₀, hP₀⟩, ⟨P₁, hP₁⟩, ⟨P₂, hP₂⟩} := by
    ext ⟨z, hz⟩; simp [eq_comm]
  have hn0 : (⟨P₀, hP₀⟩ : ↥({P₀, P₁, P₂} : Finset ℤ)) ∉ ({⟨P₁, hP₁⟩, ⟨P₂, hP₂⟩} : Finset _) := by
    simp [h01, h02]
  have hn12 : (⟨P₁, hP₁⟩ : ↥({P₀, P₁, P₂} : Finset ℤ)) ≠ ⟨P₂, hP₂⟩ :=
    fun h ↦ h12 (congrArg Subtype.val h)
  rw [Finset.univ_eq_attach, hatt, Finset.prod_insert hn0, Finset.prod_pair hn12] at hsum
  simpa [mul_assoc] using hsum

private lemma units_third_eq_of_prod {a b c : ℤˣ} (h : a * b * c = 1) :
    (b = -1 → c = 1 → a = -1) ∧ (a = -1 → c = 1 → b = -1) := by
  rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or b with rfl | rfl <;>
    rcases Int.units_eq_one_or c with rfl | rfl <;> simp_all

private lemma family_ne_zero_at {F : Type*} [Field F] [NumberField F] {θ : 𝓞 F} {d : ℤ}
    {s : Finset ℤ} (hs : ∀ P ∈ s, IsPrimeDiscriminant P)
    (heven : ∀ P ∈ s, ∀ P' ∈ s,
      IsEvenPrimeDiscriminant P → IsEvenPrimeDiscriminant P' → P = P')
    (hprod : ∏ P ∈ s, P = fundamentalDiscriminant d)
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : F)} = ⊤)
    (hsf : Squarefree d) {P : ℤ} (hP : P ∈ s) {A : NumberField.NarrowClassGroup F}
    (hneg : genusCharFunNarrowClassGroupHom hs heven hprod hmin hgen hsf
      (Finset.singleton_subset_iff.mpr hP) A = -1) :
    genusCharFunElementaryTwoQuotientFamilyLinearMap hs heven hprod hmin hgen hsf
      (TauCeti.elementaryTwoQuotientMk A) ≠ 0 := by
  intro h0
  have hval := congrFun h0 ⟨P, hP⟩
  rw [genusCharFunElementaryTwoQuotientFamilyLinearMap_apply,
    genusCharFunElementaryTwoQuotientLinearMap_mk, hneg] at hval
  exact absurd (Additive.ofMul.injective (hval.trans ofMul_one.symm)) (by decide)

private lemma family_ne_at {F : Type*} [Field F] [NumberField F] {θ : 𝓞 F} {d : ℤ}
    {s : Finset ℤ} (hs : ∀ P ∈ s, IsPrimeDiscriminant P)
    (heven : ∀ P ∈ s, ∀ P' ∈ s,
      IsEvenPrimeDiscriminant P → IsEvenPrimeDiscriminant P' → P = P')
    (hprod : ∏ P ∈ s, P = fundamentalDiscriminant d)
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : F)} = ⊤)
    (hsf : Squarefree d) {P : ℤ} (hP : P ∈ s) {A B : NumberField.NarrowClassGroup F}
    (hne : genusCharFunNarrowClassGroupHom hs heven hprod hmin hgen hsf
        (Finset.singleton_subset_iff.mpr hP) A ≠
      genusCharFunNarrowClassGroupHom hs heven hprod hmin hgen hsf
        (Finset.singleton_subset_iff.mpr hP) B) :
    genusCharFunElementaryTwoQuotientFamilyLinearMap hs heven hprod hmin hgen hsf
        (TauCeti.elementaryTwoQuotientMk A) ≠
      genusCharFunElementaryTwoQuotientFamilyLinearMap hs heven hprod hmin hgen hsf
        (TauCeti.elementaryTwoQuotientMk B) := by
  intro h0
  have hval := congrFun h0 ⟨P, hP⟩
  rw [genusCharFunElementaryTwoQuotientFamilyLinearMap_apply,
    genusCharFunElementaryTwoQuotientLinearMap_mk,
    genusCharFunElementaryTwoQuotientFamilyLinearMap_apply,
    genusCharFunElementaryTwoQuotientLinearMap_mk] at hval
  exact hne (Additive.ofMul.injective hval)

private lemma genusChar_mk0_eq {F : Type*} [Field F] [NumberField F] {θ : 𝓞 F} {d : ℤ}
    {s : Finset ℤ} (hs : ∀ P ∈ s, IsPrimeDiscriminant P)
    (heven : ∀ P ∈ s, ∀ P' ∈ s,
      IsEvenPrimeDiscriminant P → IsEvenPrimeDiscriminant P' → P = P')
    (hprod : ∏ P ∈ s, P = fundamentalDiscriminant d)
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : F)} = ⊤)
    (hsf : Squarefree d) (I : (Ideal (𝓞 F))⁰) {P : ℤ} (hP : P ∈ s)
    (hcop : IsCoprime (Ideal.absNorm I.1 : ℤ) P) (u : ℤˣ)
    (hval : primeDiscriminantCharFun P (Ideal.absNorm I.1 : ℤ) = (u : ℤ)) :
    genusCharFunNarrowClassGroupHom hs heven hprod hmin hgen hsf
      (Finset.singleton_subset_iff.mpr hP) (NumberField.NarrowClassGroup.mk0 I) = u := by
  apply Units.ext
  rw [genusCharFunNarrowClassGroupHom_mk0_eq_primeDiscriminantCharFun_absNorm hs heven hprod hmin
    hgen hsf I.1 I.2 P hP hcop, hval]

private lemma squarefree_pair_int {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b) :
    Squarefree ((a : ℤ) * b) := by
  rw [← Int.squarefree_natAbs, ← Nat.cast_mul, Int.natAbs_natCast]
  exact Nat.squarefree_mul_iff.mpr
    ⟨(Nat.coprime_primes ha hb).mpr hab, ha.squarefree, hb.squarefree⟩

private lemma squarefree_two_mul_pair_int {a b : ℕ} (ha : a.Prime) (hb : b.Prime)
    (ha2 : a ≠ 2) (hb2 : b ≠ 2) (hab : a ≠ b) :
    Squarefree (2 * (a : ℤ) * b) := by
  have hsf_ab : Squarefree (a * b) :=
    Nat.squarefree_mul_iff.mpr ⟨(Nat.coprime_primes ha hb).mpr hab, ha.squarefree, hb.squarefree⟩
  have hcop : Nat.Coprime 2 (a * b) :=
    Nat.Coprime.mul_right ((Nat.coprime_primes Nat.prime_two ha).mpr ha2.symm)
      ((Nat.coprime_primes Nat.prime_two hb).mpr hb2.symm)
  rw [← Int.squarefree_natAbs, mul_assoc, ← Nat.cast_mul,
    show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← Nat.cast_mul, Int.natAbs_natCast]
  exact Nat.squarefree_mul_iff.mpr ⟨hcop, Nat.prime_two.squarefree, hsf_ab⟩

private lemma isCoprime_nat_oddPrimeDisc {a q : ℕ} (ha : a.Prime) (hq : q.Prime) (hne : a ≠ q) :
    IsCoprime (a : ℤ) (oddPrimeDiscriminant q) := by
  rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, oddPrimeDiscriminant_natAbs]
  exact (Nat.coprime_primes ha hq).mpr hne

private lemma isCoprime_nat_evenDisc {a : ℕ} (ha : a.Prime) (ha2 : a ≠ 2) {E : ℤ}
    (hE : IsEvenPrimeDiscriminant E) : IsCoprime (a : ℤ) E := by
  refine (isCoprime_evenPrimeDiscriminant_iff_not_two_dvd hE).mpr fun ⟨k, hk⟩ ↦ ?_
  have h2a := (Nat.dvd_prime ha).mp (Int.natCast_dvd_natCast.mp
    (show ((2 : ℕ) : ℤ) ∣ (a : ℤ) from ⟨k, hk⟩))
  omega

private lemma heven_pair {P₀ P₁ : ℤ}
    (hnot : ¬ IsEvenPrimeDiscriminant P₀ ∨ ¬ IsEvenPrimeDiscriminant P₁) :
    ∀ P ∈ ({P₀, P₁} : Finset ℤ), ∀ P' ∈ ({P₀, P₁} : Finset ℤ),
      IsEvenPrimeDiscriminant P → IsEvenPrimeDiscriminant P' → P = P' := by
  intro P hP P' hP' hPe hP'e
  simp only [Finset.mem_insert, Finset.mem_singleton] at hP hP'
  rcases hP with rfl | rfl <;> rcases hP' with rfl | rfl <;>
    rcases hnot with h | h <;> first | rfl | exact absurd ‹_› h

private lemma heven_triple_with_even (E : ℤ) {P₁ P₂ : ℤ} (h1 : ¬ IsEvenPrimeDiscriminant P₁)
    (h2 : ¬ IsEvenPrimeDiscriminant P₂) :
    ∀ P ∈ ({E, P₁, P₂} : Finset ℤ), ∀ P' ∈ ({E, P₁, P₂} : Finset ℤ),
      IsEvenPrimeDiscriminant P → IsEvenPrimeDiscriminant P' → P = P' := by
  intro P hP P' hP' hPe hP'e
  simp only [Finset.mem_insert, Finset.mem_singleton] at hP hP'
  rcases hP with rfl | rfl | rfl <;> rcases hP' with rfl | rfl | rfl <;>
    first | rfl | exact absurd ‹_› h1 | exact absurd ‹_› h2

private lemma primeDiscriminantCharFun_two_of_mod_eight {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    primeDiscriminantCharFun (oddPrimeDiscriminant p) 2 =
      if p % 8 = 1 ∨ p % 8 = 7 then 1 else -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hp_mod : p % 2 = 1 := Nat.odd_iff.mp hodd
  rw [primeDiscriminantCharFun_oddPrimeDiscriminant hodd, ← jacobiSym.legendreSym.to_jacobiSym,
    legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight]
  split_ifs <;> omega

private lemma charFun_two_of_mod_eight_eq_three {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3) :
    primeDiscriminantCharFun (oddPrimeDiscriminant p) 2 = -1 := by
  rw [primeDiscriminantCharFun_two_of_mod_eight hp (by omega), ite_eq_right_iff]; omega

private lemma charFun_two_of_mod_eight_eq_five {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 5) :
    primeDiscriminantCharFun (oddPrimeDiscriminant p) 2 = -1 := by
  rw [primeDiscriminantCharFun_two_of_mod_eight hp (by omega), ite_eq_right_iff]; omega

private lemma charFun_two_of_mod_eight_eq_seven {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 7) :
    primeDiscriminantCharFun (oddPrimeDiscriminant p) 2 = 1 := by
  rw [primeDiscriminantCharFun_two_of_mod_eight hp (by omega), ite_eq_left_iff]; omega

private lemma primeDiscriminantCharFun_odd_at_odd {p q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) :
    primeDiscriminantCharFun (oddPrimeDiscriminant q) (p : ℤ) = legendreSym q (p : ℤ) := by
  have hq_odd : Odd q := (Fact.out : q.Prime).odd_of_ne_two hq2
  rw [primeDiscriminantCharFun_oddPrimeDiscriminant hq_odd, ← jacobiSym.legendreSym.to_jacobiSym]

private lemma charFun_neg_four_of_mod_four_eq_three {p : ℕ} (hp4 : p % 4 = 3) :
    primeDiscriminantCharFun (-4) (p : ℤ) = -1 := by
  rw [primeDiscriminantCharFun_neg_four, ZMod.χ₄_int_eq_if_mod_four]
  have : (p : ℤ) % 4 = 3 := by exact_mod_cast hp4
  split_ifs <;> omega

private lemma charFun_eight_of_mod_eight_eq_five {p : ℕ} (hp8 : p % 8 = 5) :
    primeDiscriminantCharFun 8 (p : ℤ) = -1 := by
  rw [primeDiscriminantCharFun_eight, ZMod.χ₈_int_eq_if_mod_eight]
  have : (p : ℤ) % 8 = 5 := by exact_mod_cast hp8
  split_ifs <;> omega

private lemma charFun_neg_eight_of_mod_eight_eq_three {p : ℕ} (hp8 : p % 8 = 3) :
    primeDiscriminantCharFun (-8) (p : ℤ) = 1 := by
  rw [primeDiscriminantCharFun_neg_eight, ZMod.χ₈'_int_eq_if_mod_eight]
  have : (p : ℤ) % 8 = 3 := by exact_mod_cast hp8
  split_ifs <;> omega

private lemma zmod_natCast_ne_zero_of_prime_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) : ((p : ℤ) : ZMod q) ≠ 0 := by
  intro h0
  have hdvd := (Nat.dvd_prime hp).mp
    (Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd p q).mp h0))
  have := hq.ne_one; omega

private lemma discr_neg_mul_three_three {q₁ q₂ : ℕ} (hq₁ : q₁ % 4 = 3) (hq₂ : q₂ % 4 = 3) :
    (-((q₁ : ℤ) * q₂)) % 4 ≠ 1 ∧
      (-4 : ℤ) * oddPrimeDiscriminant q₁ * oddPrimeDiscriminant q₂ =
        fundamentalDiscriminant (-((q₁ : ℤ) * q₂)) ∧
      (2 : ℤ) ∣ fundamentalDiscriminant (-((q₁ : ℤ) * q₂)) ∧
      (q₁ : ℤ) ∣ fundamentalDiscriminant (-((q₁ : ℤ) * q₂)) := by
  have hab : ((q₁ : ℤ) * q₂) % 4 = 1 := by
    rw [Int.mul_emod, show (q₁ : ℤ) % 4 = 3 by omega, show (q₂ : ℤ) % 4 = 3 by omega]; decide
  have hd4 : (-((q₁ : ℤ) * q₂)) % 4 ≠ 1 := by omega
  refine ⟨hd4, ?_, ?_, ?_⟩
  · rw [oddPrimeDiscriminant_of_mod_four_eq_three hq₁,
      oddPrimeDiscriminant_of_mod_four_eq_three hq₂,
      fundamentalDiscriminant_of_mod_four_ne_one hd4]; ring
  · rw [fundamentalDiscriminant_of_mod_four_ne_one hd4]; exact ⟨-(2 * q₁ * q₂), by ring⟩
  · rw [fundamentalDiscriminant_of_mod_four_ne_one hd4]; exact ⟨-(4 * q₂), by ring⟩

private lemma discr_two_mul_core {a b : ℕ} (ha2 : a % 2 = 1) (hb2 : b % 2 = 1) {d E : ℤ}
    (hd : d = 2 * (a : ℤ) * b ∨ d = -(2 * (a : ℤ) * b))
    (hE : E * oddPrimeDiscriminant a * oddPrimeDiscriminant b = 4 * d) :
    d % 4 ≠ 1 ∧ E * oddPrimeDiscriminant a * oddPrimeDiscriminant b = fundamentalDiscriminant d ∧
      (2 : ℤ) ∣ fundamentalDiscriminant d ∧ (a : ℤ) ∣ fundamentalDiscriminant d := by
  have hab : ((a : ℤ) * b) % 2 = 1 := by
    rw [Int.mul_emod, show (a : ℤ) % 2 = 1 by omega, show (b : ℤ) % 2 = 1 by omega]; decide
  have hd4 : d % 4 ≠ 1 := by
    rcases hd with rfl | rfl <;> (rw [show 2 * (a : ℤ) * b = 2 * ((a : ℤ) * b) by ring]; omega)
  refine ⟨hd4, ?_, ?_, ?_⟩
  · rw [fundamentalDiscriminant_of_mod_four_ne_one hd4]; exact hE
  · rw [fundamentalDiscriminant_of_mod_four_ne_one hd4]
    rcases hd with rfl | rfl
    · exact ⟨4 * a * b, by ring⟩
    · exact ⟨-(4 * a * b), by ring⟩
  · rw [fundamentalDiscriminant_of_mod_four_ne_one hd4]
    rcases hd with rfl | rfl
    · exact ⟨8 * b, by ring⟩
    · exact ⟨-(8 * b), by ring⟩

private lemma discr_pos_two_mul_three_three {q₁ q₂ : ℕ} (hq₁ : q₁ % 4 = 3) (hq₂ : q₂ % 4 = 3) :
    (8 : ℤ) * oddPrimeDiscriminant q₁ * oddPrimeDiscriminant q₂ =
        fundamentalDiscriminant (2 * (q₁ : ℤ) * q₂) ∧
      (2 : ℤ) ∣ fundamentalDiscriminant (2 * (q₁ : ℤ) * q₂) := by
  have h := discr_two_mul_core (E := 8) (by omega : q₁ % 2 = 1) (by omega : q₂ % 2 = 1)
    (.inl rfl) (by rw [oddPrimeDiscriminant_of_mod_four_eq_three hq₁,
      oddPrimeDiscriminant_of_mod_four_eq_three hq₂]; ring)
  exact ⟨h.2.1, h.2.2.1⟩

private lemma discr_neg_two_mul_three_three {q₁ q₂ : ℕ} (hq₁ : q₁ % 4 = 3) (hq₂ : q₂ % 4 = 3) :
    (-(2 * (q₁ : ℤ) * q₂)) % 4 ≠ 1 ∧
      (-8 : ℤ) * oddPrimeDiscriminant q₁ * oddPrimeDiscriminant q₂ =
        fundamentalDiscriminant (-(2 * (q₁ : ℤ) * q₂)) ∧
      (2 : ℤ) ∣ fundamentalDiscriminant (-(2 * (q₁ : ℤ) * q₂)) ∧
      (q₁ : ℤ) ∣ fundamentalDiscriminant (-(2 * (q₁ : ℤ) * q₂)) :=
  discr_two_mul_core (by omega : q₁ % 2 = 1) (by omega : q₂ % 2 = 1) (.inr rfl) (by
    rw [oddPrimeDiscriminant_of_mod_four_eq_three hq₁,
      oddPrimeDiscriminant_of_mod_four_eq_three hq₂]; ring)

private lemma discr_pos_two_mul_one_three {p q : ℕ} (hp : p % 4 = 1) (hq : q % 4 = 3) :
    (-8 : ℤ) * oddPrimeDiscriminant p * oddPrimeDiscriminant q =
        fundamentalDiscriminant (2 * (p : ℤ) * q) ∧
      (2 : ℤ) ∣ fundamentalDiscriminant (2 * (p : ℤ) * q) := by
  have h := discr_two_mul_core (E := -8) (by omega : p % 2 = 1) (by omega : q % 2 = 1)
    (.inl rfl) (by rw [oddPrimeDiscriminant_of_mod_four_eq_one hp,
      oddPrimeDiscriminant_of_mod_four_eq_three hq]; ring)
  exact ⟨h.2.1, h.2.2.1⟩

private lemma discr_neg_two_mul_one_three {p q : ℕ} (hp : p % 4 = 1) (hq : q % 4 = 3) :
    (-(2 * (p : ℤ) * q)) % 4 ≠ 1 ∧
      (8 : ℤ) * oddPrimeDiscriminant p * oddPrimeDiscriminant q =
        fundamentalDiscriminant (-(2 * (p : ℤ) * q)) ∧
      (2 : ℤ) ∣ fundamentalDiscriminant (-(2 * (p : ℤ) * q)) ∧
      (p : ℤ) ∣ fundamentalDiscriminant (-(2 * (p : ℤ) * q)) :=
  discr_two_mul_core (by omega : p % 2 = 1) (by omega : q % 2 = 1) (.inr rfl) (by
    rw [oddPrimeDiscriminant_of_mod_four_eq_one hp,
      oddPrimeDiscriminant_of_mod_four_eq_three hq]; ring)

private lemma triple_setup {d E : ℤ} {p₁ p₂ : ℕ} (hd1 : d ≠ 1) (hsf : Squarefree d)
    (hE : IsEvenPrimeDiscriminant E) (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₁2 : p₁ ≠ 2) (hp₂2 : p₂ ≠ 2) (hne : p₁ ≠ p₂)
    (hprod_val : E * oddPrimeDiscriminant p₁ * oddPrimeDiscriminant p₂ =
      fundamentalDiscriminant d) :
    ∃ θ : 𝓞 (quadraticSubfield d),
      Module.finrank ℚ (quadraticSubfield d) = 2 ∧
      minpoly ℤ θ = X ^ 2 - C d ∧
      Algebra.adjoin ℚ {(θ : quadraticSubfield d)} = ⊤ ∧
      (∀ P ∈ ({E, oddPrimeDiscriminant p₁, oddPrimeDiscriminant p₂} : Finset ℤ),
        IsPrimeDiscriminant P) ∧
      (∀ P ∈ ({E, oddPrimeDiscriminant p₁, oddPrimeDiscriminant p₂} : Finset ℤ),
        ∀ P' ∈ ({E, oddPrimeDiscriminant p₁, oddPrimeDiscriminant p₂} : Finset ℤ),
        IsEvenPrimeDiscriminant P → IsEvenPrimeDiscriminant P' → P = P') ∧
      ∏ P ∈ ({E, oddPrimeDiscriminant p₁, oddPrimeDiscriminant p₂} : Finset ℤ), P =
        fundamentalDiscriminant d ∧
      oddPrimeDiscriminant p₁ ≠ oddPrimeDiscriminant p₂ ∧
      E ≠ oddPrimeDiscriminant p₁ ∧ E ≠ oddPrimeDiscriminant p₂ ∧
      NumberField.NarrowClassGroup.twoRank (quadraticSubfield d) = 2 ∧
      (d < 0 → ClassGroup.twoRank (𝓞 (quadraticSubfield d)) = 2) := by
  have hodd1 : Odd p₁ := hp₁.odd_of_ne_two hp₁2
  have hodd2 : Odd p₂ := hp₂.odd_of_ne_two hp₂2
  have hnot1 : ¬ IsEvenPrimeDiscriminant (oddPrimeDiscriminant p₁) :=
    not_isEvenPrimeDiscriminant_oddPrimeDiscriminant hodd1
  have hnot2 : ¬ IsEvenPrimeDiscriminant (oddPrimeDiscriminant p₂) :=
    not_isEvenPrimeDiscriminant_oddPrimeDiscriminant hodd2
  have h12 : oddPrimeDiscriminant p₁ ≠ oddPrimeDiscriminant p₂ := fun h ↦ hne <| by
    simpa [oddPrimeDiscriminant_natAbs] using congrArg Int.natAbs h
  have h01 : E ≠ oddPrimeDiscriminant p₁ := fun h ↦ hnot1 (h ▸ hE)
  have h02 : E ≠ oddPrimeDiscriminant p₂ := fun h ↦ hnot2 (h ▸ hE)
  obtain ⟨hfin, θ, hmin, hgen⟩ := quadraticSubfield_setup hsf hd1
  let s : Finset ℤ := {E, oddPrimeDiscriminant p₁, oddPrimeDiscriminant p₂}
  have hs : ∀ P ∈ s, IsPrimeDiscriminant P := by
    intro P hP; simp only [s, Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl | rfl
    · exact hE.isPrimeDiscriminant
    · exact isPrimeDiscriminant_oddPrimeDiscriminant hp₁ hodd1
    · exact isPrimeDiscriminant_oddPrimeDiscriminant hp₂ hodd2
  have heven := heven_triple_with_even E hnot1 hnot2
  have hprod : ∏ P ∈ s, P = fundamentalDiscriminant d := by
    rw [Finset.prod_insert (by simp [h01, h02]), Finset.prod_pair h12, ← mul_assoc, hprod_val]
  have hcard : (NumberField.ramifiedPrimes (quadraticSubfield d)).ncard = 3 := by
    rw [ncard_ramifiedPrimes_eq_card hmin hgen hsf hs hprod,
      Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
  refine ⟨θ, hfin, hmin, hgen, hs, heven, hprod, h12, h01, h02, ?_, fun hd ↦ ?_⟩
  · rw [narrowTwoRank_eq_ncard_ramifiedPrimes_sub_one hmin hgen hsf, hcard]
  · rw [twoRank_eq_ncard_ramifiedPrimes_sub_one hmin hgen hsf hd, hcard]

private lemma real_twoClassNumber_eq_two_of_triple {m E : ℤ} {p₁ p₂ : ℕ} (hm : 1 < m)
    (hsf : Squarefree m) (hE : IsEvenPrimeDiscriminant E) (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₁2 : p₁ ≠ 2) (hp₂2 : p₂ ≠ 2) (hne : p₁ ≠ p₂)
    (hprod_val : E * oddPrimeDiscriminant p₁ * oddPrimeDiscriminant p₂ =
      fundamentalDiscriminant m)
    (hP₂_neg : oddPrimeDiscriminant p₂ < 0) {q : ℕ} (hq4 : q % 4 = 3) (hqm : (q : ℤ) ∣ m)
    (h2_ram : (2 : ℤ) ∣ fundamentalDiscriminant m)
    (hchi1 : primeDiscriminantCharFun (oddPrimeDiscriminant p₁) 2 = -1)
    (hchi2 : primeDiscriminantCharFun (oddPrimeDiscriminant p₂) 2 = 1) :
    twoClassNumber (quadraticSubfield m) = 2 := by
  obtain ⟨θ, hfin, hmin, hgen, hs, heven, hprod, _, _, _, hrk, _⟩ :=
    triple_setup (by omega) hsf hE hp₁ hp₂ hp₁2 hp₂2 hne hprod_val
  obtain ⟨𝔭₂, hnorm2, hnarrow2, _⟩ :=
    exists_ramified_prime_ideal hfin hmin hgen hsf Nat.prime_two h2_ram
  have hP₁ : oddPrimeDiscriminant p₁ ∈
      ({E, oddPrimeDiscriminant p₁, oddPrimeDiscriminant p₂} : Finset ℤ) := by simp
  have hP₂ : oddPrimeDiscriminant p₂ ∈
      ({E, oddPrimeDiscriminant p₁, oddPrimeDiscriminant p₂} : Finset ℤ) := by simp
  let c₀ : NumberField.NarrowClassGroup (quadraticSubfield m) :=
    NumberField.NarrowClassGroup.mkPrincipal (Units.mk0 (θ : _) (coe_gen_ne_zero hmin))
  let c₁ : NumberField.NarrowClassGroup (quadraticSubfield m) :=
    NumberField.NarrowClassGroup.mk0 𝔭₂
  have hc₀_sq : c₀ ^ 2 = 1 := NumberField.NarrowClassGroup.mkPrincipal_sq _
  have hc₀_P₂ : genusCharFunNarrowClassGroupHom hs heven hprod hmin hgen hsf
      (Finset.singleton_subset_iff.mpr hP₂) c₀ = -1 := by
    apply Units.ext
    rw [genusCharFunNarrowClassGroupHom_mkPrincipal_gen hs heven hprod hmin hgen hsf
      (by omega) hP₂, Int.sign_eq_neg_one_of_neg hP₂_neg]
    rfl
  have hc₁_P₁ : genusCharFunNarrowClassGroupHom hs heven hprod hmin hgen hsf
      (Finset.singleton_subset_iff.mpr hP₁) c₁ = -1 :=
    genusChar_mk0_eq hs heven hprod hmin hgen hsf 𝔭₂ hP₁
      (hnorm2 ▸ isCoprime_nat_oddPrimeDisc Nat.prime_two hp₁ hp₁2.symm) (-1)
      (by simpa [hnorm2] using hchi1)
  have hc₁_P₂ : genusCharFunNarrowClassGroupHom hs heven hprod hmin hgen hsf
      (Finset.singleton_subset_iff.mpr hP₂) c₁ = 1 :=
    genusChar_mk0_eq hs heven hprod hmin hgen hsf 𝔭₂ hP₂
      (hnorm2 ▸ isCoprime_nat_oddPrimeDisc Nat.prime_two hp₂ hp₂2.symm) 1
      (by simpa [hnorm2] using hchi2)
  let φ : NumberField.NarrowClassGroup (quadraticSubfield m) → _ := fun c ↦
    genusCharFunElementaryTwoQuotientFamilyLinearMap hs heven hprod hmin hgen hsf
      (TauCeti.elementaryTwoQuotientMk c)
  have hind : LinearIndependent (ZMod 2) (fun i : Fin 2 ↦ φ (![c₀, c₁] i)) :=
    linearIndependent_comp_vecTwo φ
      (family_ne_zero_at hs heven hprod hmin hgen hsf hP₂ hc₀_P₂)
      (family_ne_zero_at hs heven hprod hmin hgen hsf hP₁ hc₁_P₁)
      (family_ne_at hs heven hprod hmin hgen hsf hP₂ (by rw [hc₀_P₂, hc₁_P₂]; decide))
  have hpow := two_pow_padicValNat_card_narrowClassGroup_eq_of_linearIndependent
    hs heven hprod hmin hgen hsf hrk ![c₀, c₁] (fun i ↦ by
      fin_cases i
      · exact hc₀_sq
      · exact hnarrow2) hind
  have h2mul := two_mul_twoClassNumber_eq_narrowTwoPart_of_dvd_mod_four_eq_three
    hmin hgen hsf (by omega) hq4 hqm
  omega

private lemma imag_twoClassNumber_eq_four_of_triple {d E : ℤ} {p₁ p₂ : ℕ} (hd : d < 0)
    (hsf : Squarefree d) (hE : IsEvenPrimeDiscriminant E) (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₁2 : p₁ ≠ 2) (hp₂2 : p₂ ≠ 2) (hne : p₁ ≠ p₂)
    (hprod_val : E * oddPrimeDiscriminant p₁ * oddPrimeDiscriminant p₂ =
      fundamentalDiscriminant d)
    (hram2 : (2 : ℤ) ∣ fundamentalDiscriminant d) (hram1 : (p₁ : ℤ) ∣ fundamentalDiscriminant d)
    (h2P₁ : primeDiscriminantCharFun (oddPrimeDiscriminant p₁) 2 = -1)
    (h2P₂ : primeDiscriminantCharFun (oddPrimeDiscriminant p₂) 2 = 1)
    (hp₁P₂ : primeDiscriminantCharFun (oddPrimeDiscriminant p₂) (p₁ : ℤ) = -1) :
    twoClassNumber (quadraticSubfield d) = 4 := by
  let _ : IsTotallyComplex (quadraticSubfield d) := isTotallyComplex_quadraticSubfield_of_neg hd
  obtain ⟨θ, hfin, hmin, hgen, hs, heven, hprod, _, _, _, hrk, _⟩ :=
    triple_setup (by omega) hsf hE hp₁ hp₂ hp₁2 hp₂2 hne hprod_val
  obtain ⟨𝔭₂, hn2, hsq2, _⟩ := exists_ramified_prime_ideal hfin hmin hgen hsf Nat.prime_two hram2
  obtain ⟨𝔭₁, hn1, hsq1, _⟩ := exists_ramified_prime_ideal hfin hmin hgen hsf hp₁ hram1
  have hP₁ : oddPrimeDiscriminant p₁ ∈
      ({E, oddPrimeDiscriminant p₁, oddPrimeDiscriminant p₂} : Finset ℤ) := by simp
  have hP₂ : oddPrimeDiscriminant p₂ ∈
      ({E, oddPrimeDiscriminant p₁, oddPrimeDiscriminant p₂} : Finset ℤ) := by simp
  have h2_P₁ : genusCharFunNarrowClassGroupHom hs heven hprod hmin hgen hsf
      (Finset.singleton_subset_iff.mpr hP₁) (NumberField.NarrowClassGroup.mk0 𝔭₂) = -1 :=
    genusChar_mk0_eq hs heven hprod hmin hgen hsf 𝔭₂ hP₁
      (hn2 ▸ isCoprime_nat_oddPrimeDisc Nat.prime_two hp₁ hp₁2.symm) (-1)
      (by simpa [hn2] using h2P₁)
  have h2_P₂ : genusCharFunNarrowClassGroupHom hs heven hprod hmin hgen hsf
      (Finset.singleton_subset_iff.mpr hP₂) (NumberField.NarrowClassGroup.mk0 𝔭₂) = 1 :=
    genusChar_mk0_eq hs heven hprod hmin hgen hsf 𝔭₂ hP₂
      (hn2 ▸ isCoprime_nat_oddPrimeDisc Nat.prime_two hp₂ hp₂2.symm) 1
      (by simpa [hn2] using h2P₂)
  have hp₁_P₂ : genusCharFunNarrowClassGroupHom hs heven hprod hmin hgen hsf
      (Finset.singleton_subset_iff.mpr hP₂) (NumberField.NarrowClassGroup.mk0 𝔭₁) = -1 :=
    genusChar_mk0_eq hs heven hprod hmin hgen hsf 𝔭₁ hP₂
      (hn1 ▸ isCoprime_nat_oddPrimeDisc hp₁ hp₂ hne) (-1) (by simpa [hn1] using hp₁P₂)
  let φ : NumberField.NarrowClassGroup (quadraticSubfield d) → _ := fun c ↦
    genusCharFunElementaryTwoQuotientFamilyLinearMap hs heven hprod hmin hgen hsf
      (TauCeti.elementaryTwoQuotientMk c)
  have hind : LinearIndependent (ZMod 2)
      (fun i : Fin 2 ↦ φ (![NumberField.NarrowClassGroup.mk0 𝔭₂,
        NumberField.NarrowClassGroup.mk0 𝔭₁] i)) :=
    linearIndependent_comp_vecTwo φ
      (family_ne_zero_at hs heven hprod hmin hgen hsf hP₁ h2_P₁)
      (family_ne_zero_at hs heven hprod hmin hgen hsf hP₂ hp₁_P₂)
      (family_ne_at hs heven hprod hmin hgen hsf hP₂ (by rw [h2_P₂, hp₁_P₂]; decide))
  have hpow := two_pow_padicValNat_card_narrowClassGroup_eq_of_linearIndependent
    hs heven hprod hmin hgen hsf hrk
    ![NumberField.NarrowClassGroup.mk0 𝔭₂, NumberField.NarrowClassGroup.mk0 𝔭₁]
    (fun i ↦ by fin_cases i <;> assumption) hind
  rw [twoClassNumber_eq_two_pow_padicValNat_card_narrowClassGroup, hpow]; norm_num

private lemma imag_eight_dvd_of_triple_single {d E : ℤ} {p₁ p₂ : ℕ} (hd : d < 0)
    (hd4 : d % 4 ≠ 1) (hsf : Squarefree d) (hE : IsEvenPrimeDiscriminant E) (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) (hp₁2 : p₁ ≠ 2) (hp₂2 : p₂ ≠ 2) (hne : p₁ ≠ p₂)
    (hprod_val : E * oddPrimeDiscriminant p₁ * oddPrimeDiscriminant p₂ =
      fundamentalDiscriminant d)
    (hram : (p₁ : ℤ) ∣ fundamentalDiscriminant d) (hlt : (p₁ : ℤ) < -d)
    (hE_val : primeDiscriminantCharFun E (p₁ : ℤ) = 1)
    (hP₂_val : primeDiscriminantCharFun (oddPrimeDiscriminant p₂) (p₁ : ℤ) = 1) :
    8 ∣ twoClassNumber (quadraticSubfield d) := by
  let _ : IsTotallyComplex (quadraticSubfield d) := isTotallyComplex_quadraticSubfield_of_neg hd
  obtain ⟨θ, hfin, hmin, hgen, hs, heven, hprod, h12, h01, h02, _, hrk⟩ :=
    triple_setup (by omega) hsf hE hp₁ hp₂ hp₁2 hp₂2 hne hprod_val
  obtain ⟨𝔭, hn, hsq, _⟩ := exists_ramified_prime_ideal hfin hmin hgen hsf hp₁ hram
  have hE_mem : E ∈ ({E, oddPrimeDiscriminant p₁, oddPrimeDiscriminant p₂} : Finset ℤ) := by simp
  have hP₂_mem : oddPrimeDiscriminant p₂ ∈
      ({E, oddPrimeDiscriminant p₁, oddPrimeDiscriminant p₂} : Finset ℤ) := by simp
  have hne1 : NumberField.NarrowClassGroup.mk0 𝔭 ≠ 1 := fun h ↦
    classGroupMk0_ne_one_of_norm_lt hmin hgen hsf hd hd4 (hn ▸ hp₁.not_isSquare) (hn ▸ hlt)
      (by rw [← NumberField.NarrowClassGroup.toClassGroup_mk0, h, map_one])
  refine two_pow_twoRank_add_one_dvd_twoClassNumber_of_genusChar_eq_one
    hs heven hprod hmin hgen hsf (hrk hd) hsq hne1 ?_
  have hc_E : genusCharFunNarrowClassGroupHom hs heven hprod hmin hgen hsf
      (Finset.singleton_subset_iff.mpr hE_mem) (NumberField.NarrowClassGroup.mk0 𝔭) = 1 :=
    genusChar_mk0_eq hs heven hprod hmin hgen hsf 𝔭 hE_mem
      (hn ▸ isCoprime_nat_evenDisc hp₁ hp₁2 hE) 1 (by simpa [hn] using hE_val)
  have hc_P₂ : genusCharFunNarrowClassGroupHom hs heven hprod hmin hgen hsf
      (Finset.singleton_subset_iff.mpr hP₂_mem) (NumberField.NarrowClassGroup.mk0 𝔭) = 1 :=
    genusChar_mk0_eq hs heven hprod hmin hgen hsf 𝔭 hP₂_mem
      (hn ▸ isCoprime_nat_oddPrimeDisc hp₁ hp₂ hne) 1 (by simpa [hn] using hP₂_val)
  have htrip := genusChar_triple_prod h01 h02 h12 hs heven hprod hmin hgen hsf
    (NumberField.NarrowClassGroup.mk0 𝔭)
  have hc_P₁ : genusCharFunNarrowClassGroupHom hs heven hprod hmin hgen hsf
      (Finset.singleton_subset_iff.mpr
        (Finset.mem_insert_of_mem (Finset.mem_insert_self (oddPrimeDiscriminant p₁) _)))
      (NumberField.NarrowClassGroup.mk0 𝔭) = 1 := by
    rw [hc_E, hc_P₂, one_mul, mul_one] at htrip; exact htrip
  intro P hP; simp only [Finset.mem_insert, Finset.mem_singleton] at hP
  rcases hP with rfl | rfl | rfl <;> first | exact hc_E | exact hc_P₁ | exact hc_P₂

private lemma imag_eight_dvd_of_triple_two_mul {d E : ℤ} {p₁ p₂ : ℕ} (hd : d < 0)
    (hd4 : d % 4 ≠ 1) (hsf : Squarefree d) (hE : IsEvenPrimeDiscriminant E) (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) (hp₁2 : p₁ ≠ 2) (hp₂2 : p₂ ≠ 2) (hne : p₁ ≠ p₂)
    (hprod_val : E * oddPrimeDiscriminant p₁ * oddPrimeDiscriminant p₂ =
      fundamentalDiscriminant d)
    (hram2 : (2 : ℤ) ∣ fundamentalDiscriminant d) (hram1 : (p₁ : ℤ) ∣ fundamentalDiscriminant d)
    (hlt : 2 * (p₁ : ℤ) < -d)
    (h2P₁ : primeDiscriminantCharFun (oddPrimeDiscriminant p₁) 2 = -1)
    (h2P₂ : primeDiscriminantCharFun (oddPrimeDiscriminant p₂) 2 = 1)
    (hpE : primeDiscriminantCharFun E (p₁ : ℤ) = -1)
    (hpP₂ : primeDiscriminantCharFun (oddPrimeDiscriminant p₂) (p₁ : ℤ) = 1) :
    8 ∣ twoClassNumber (quadraticSubfield d) := by
  let _ : IsTotallyComplex (quadraticSubfield d) := isTotallyComplex_quadraticSubfield_of_neg hd
  obtain ⟨θ, hfin, hmin, hgen, hs, heven, hprod, h12, h01, h02, _, hrk⟩ :=
    triple_setup (by omega) hsf hE hp₁ hp₂ hp₁2 hp₂2 hne hprod_val
  obtain ⟨𝔭₂, hn2, hsq2, _⟩ := exists_ramified_prime_ideal hfin hmin hgen hsf Nat.prime_two hram2
  obtain ⟨𝔭, hnp, hsqp, _⟩ := exists_ramified_prime_ideal hfin hmin hgen hsf hp₁ hram1
  have hE_mem : E ∈ ({E, oddPrimeDiscriminant p₁, oddPrimeDiscriminant p₂} : Finset ℤ) := by simp
  have hP₁_mem : oddPrimeDiscriminant p₁ ∈
      ({E, oddPrimeDiscriminant p₁, oddPrimeDiscriminant p₂} : Finset ℤ) := by simp
  have hP₂_mem : oddPrimeDiscriminant p₂ ∈
      ({E, oddPrimeDiscriminant p₁, oddPrimeDiscriminant p₂} : Finset ℤ) := by simp
  have h2_P₁ : genusCharFunNarrowClassGroupHom hs heven hprod hmin hgen hsf
      (Finset.singleton_subset_iff.mpr hP₁_mem) (NumberField.NarrowClassGroup.mk0 𝔭₂) = -1 :=
    genusChar_mk0_eq hs heven hprod hmin hgen hsf 𝔭₂ hP₁_mem
      (hn2 ▸ isCoprime_nat_oddPrimeDisc Nat.prime_two hp₁ hp₁2.symm) (-1)
      (by simpa [hn2] using h2P₁)
  have h2_P₂ : genusCharFunNarrowClassGroupHom hs heven hprod hmin hgen hsf
      (Finset.singleton_subset_iff.mpr hP₂_mem) (NumberField.NarrowClassGroup.mk0 𝔭₂) = 1 :=
    genusChar_mk0_eq hs heven hprod hmin hgen hsf 𝔭₂ hP₂_mem
      (hn2 ▸ isCoprime_nat_oddPrimeDisc Nat.prime_two hp₂ hp₂2.symm) 1
      (by simpa [hn2] using h2P₂)
  have h2_E : genusCharFunNarrowClassGroupHom hs heven hprod hmin hgen hsf
      (Finset.singleton_subset_iff.mpr hE_mem) (NumberField.NarrowClassGroup.mk0 𝔭₂) = -1 :=
    (units_third_eq_of_prod (genusChar_triple_prod h01 h02 h12 hs heven hprod hmin hgen hsf
      (NumberField.NarrowClassGroup.mk0 𝔭₂))).1 h2_P₁ h2_P₂
  have hp_E : genusCharFunNarrowClassGroupHom hs heven hprod hmin hgen hsf
      (Finset.singleton_subset_iff.mpr hE_mem) (NumberField.NarrowClassGroup.mk0 𝔭) = -1 :=
    genusChar_mk0_eq hs heven hprod hmin hgen hsf 𝔭 hE_mem
      (hnp ▸ isCoprime_nat_evenDisc hp₁ hp₁2 hE) (-1) (by simpa [hnp] using hpE)
  have hp_P₂ : genusCharFunNarrowClassGroupHom hs heven hprod hmin hgen hsf
      (Finset.singleton_subset_iff.mpr hP₂_mem) (NumberField.NarrowClassGroup.mk0 𝔭) = 1 :=
    genusChar_mk0_eq hs heven hprod hmin hgen hsf 𝔭 hP₂_mem
      (hnp ▸ isCoprime_nat_oddPrimeDisc hp₁ hp₂ hne) 1 (by simpa [hnp] using hpP₂)
  have hp_P₁ : genusCharFunNarrowClassGroupHom hs heven hprod hmin hgen hsf
      (Finset.singleton_subset_iff.mpr hP₁_mem) (NumberField.NarrowClassGroup.mk0 𝔭) = -1 :=
    (units_third_eq_of_prod (genusChar_triple_prod h01 h02 h12 hs heven hprod hmin hgen hsf
      (NumberField.NarrowClassGroup.mk0 𝔭))).2 hp_E hp_P₂
  have hnorm_prod : Ideal.absNorm (𝔭₂ * 𝔭).1 = 2 * p₁ := by
    change Ideal.absNorm (𝔭₂.1 * 𝔭.1) = 2 * p₁; rw [map_mul, hn2, hnp]
  have hsq_prod : NumberField.NarrowClassGroup.mk0 (𝔭₂ * 𝔭) ^ 2 = 1 := by
    rw [map_mul, mul_pow, hsq2, hsqp, one_mul]
  have hne1 : NumberField.NarrowClassGroup.mk0 (𝔭₂ * 𝔭) ≠ 1 := fun h ↦
    classGroupMk0_ne_one_of_norm_lt hmin hgen hsf hd hd4
      (hnorm_prod ▸ not_isSquare_two_mul_prime hp₁ hp₁2) (by rw [hnorm_prod]; push_cast; exact hlt)
      (by rw [← NumberField.NarrowClassGroup.toClassGroup_mk0, h, map_one])
  refine two_pow_twoRank_add_one_dvd_twoClassNumber_of_genusChar_eq_one
    hs heven hprod hmin hgen hsf (hrk hd) hsq_prod hne1 ?_
  intro P hP; simp only [Finset.mem_insert, Finset.mem_singleton] at hP
  rcases hP with rfl | rfl | rfl
  · rw [map_mul, map_mul, h2_E, hp_E]; rfl
  · rw [map_mul, map_mul, h2_P₁, hp_P₁]; rfl
  · rw [map_mul, map_mul, h2_P₂, hp_P₂]; rfl

private lemma int_two_le_prime {p : ℕ} (hp : p.Prime) : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le

/-! ### 3. Primes $q_1 \ne q_2$ with $q_1 \equiv q_2 \equiv 3 \pmod 8$ (`main.tex` Prop 5.10) -/

/-- **Conner–Hurrelbrink / Kaplan ($q_1 \equiv q_2 \equiv 3 \pmod 8$):** for distinct primes
$q_1 \ne q_2$ congruent to $3 \pmod 8$, $4 \mid h_2(\mathbb{Q}(\sqrt{-q_1 q_2}))$. -/
theorem four_dvd_twoClassNumber_neg_mul_of_mod_eight_eq_three {q₁ q₂ : ℕ}
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hne : q₁ ≠ q₂) (hq₁8 : q₁ % 8 = 3) (hq₂8 : q₂ % 8 = 3) :
    4 ∣ twoClassNumber (quadraticSubfield (-((q₁ : ℤ) * q₂))) := by
  let d : ℤ := -((q₁ : ℤ) * q₂)
  have hsf : Squarefree d := (squarefree_pair_int hq₁ hq₂ hne).neg
  have hd : d < 0 := by nlinarith [int_two_le_prime hq₁, int_two_le_prime hq₂]
  obtain ⟨_, hprod_val, _, _⟩ := discr_neg_mul_three_three (by omega : q₁ % 4 = 3)
    (by omega : q₂ % 4 = 3)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hrk⟩ := triple_setup (by linarith) hsf
    isEvenPrimeDiscriminant_neg_four hq₁ hq₂ (by omega) (by omega) hne hprod_val
  have h2dvd := ClassGroup.two_pow_twoRank_dvd_card (R := 𝓞 (quadraticSubfield d))
  rw [hrk hd, ← Fintype.card_eq_nat_card, ← NumberField.classNumber] at h2dvd
  have hv2 : 2 ≤ padicValNat 2 (NumberField.classNumber (quadraticSubfield d)) := by
    rw [Nat.padicValNat_def]
    exact (Nat.pow_dvd_iff_le_multiplicity (by norm_num)
      (NumberField.classNumber_pos _).ne').mp (by simpa using h2dvd)
  rw [twoClassNumber_def]; exact Nat.pow_dvd_pow 2 hv2

private lemma eight_dvd_neg_two_mul_three_three_aux {q₁ q₂ : ℕ} (hq₁ : q₁.Prime) [Fact q₂.Prime]
    (hne : q₁ ≠ q₂) (hq₁8 : q₁ % 8 = 3) (hq₂8 : q₂ % 8 = 3) (hleg : legendreSym q₂ q₁ = 1) :
    8 ∣ twoClassNumber (quadraticSubfield (-(2 * (q₁ : ℤ) * q₂))) := by
  have hq₂ : q₂.Prime := Fact.out
  have hsf := (squarefree_two_mul_pair_int hq₁ hq₂ (by omega) (by omega) hne).neg
  obtain ⟨hd4, hprod_val, _, hram⟩ :=
    discr_neg_two_mul_three_three (by omega : q₁ % 4 = 3) (by omega : q₂ % 4 = 3)
  exact imag_eight_dvd_of_triple_single
    (by nlinarith [int_two_le_prime hq₁, int_two_le_prime hq₂]) hd4 hsf
    isEvenPrimeDiscriminant_neg_eight hq₁ hq₂ (by omega) (by omega) hne hprod_val hram
    (by nlinarith [int_two_le_prime hq₁, int_two_le_prime hq₂])
    (charFun_neg_eight_of_mod_eight_eq_three hq₁8)
    (by rw [primeDiscriminantCharFun_odd_at_odd (by omega), hleg])

/-- **Conner–Hurrelbrink / Kaplan ($q_1 \equiv q_2 \equiv 3 \pmod 8$):** for distinct primes
$q_1 \ne q_2$ congruent to $3 \pmod 8$, $8 \mid h_2(\mathbb{Q}(\sqrt{-2 q_1 q_2}))$. -/
theorem eight_dvd_twoClassNumber_neg_two_mul_of_mod_eight_eq_three {q₁ q₂ : ℕ}
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hne : q₁ ≠ q₂) (hq₁8 : q₁ % 8 = 3) (hq₂8 : q₂ % 8 = 3) :
    8 ∣ twoClassNumber (quadraticSubfield (-(2 * (q₁ : ℤ) * q₂))) := by
  have : Fact q₁.Prime := ⟨hq₁⟩; have : Fact q₂.Prime := ⟨hq₂⟩
  have hqr := legendreSym.quadratic_reciprocity_three_mod_four
    (by omega : q₁ % 4 = 3) (by omega : q₂ % 4 = 3)
  rcases legendreSym.eq_one_or_neg_one q₂ (zmod_natCast_ne_zero_of_prime_ne hq₁ hq₂ hne) with
    hleg | hleg
  · exact eight_dvd_neg_two_mul_three_three_aux hq₁ hne hq₁8 hq₂8 hleg
  · rw [hqr] at hleg
    rw [show -(2 * (q₁ : ℤ) * q₂) = -(2 * (q₂ : ℤ) * q₁) by ring]
    exact eight_dvd_neg_two_mul_three_three_aux hq₂ hne.symm hq₂8 hq₁8 (by linarith)

/-! ### 4. Primes $p \equiv 5 \pmod 8$ and $q \equiv 7 \pmod 8$ (`main.tex` Prop 5.13, Thm 5.16) -/

/-- **Conner–Hurrelbrink (`\cite[Corollary 19.7]{connor88}`):** for primes $p \equiv 5 \pmod 8$ and
$q \equiv 7 \pmod 8$, $h_2(\mathbb{Q}(\sqrt{pq})) = 2$. -/
theorem twoClassNumber_mul_of_mod_eight_eq_five_seven {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp8 : p % 8 = 5) (hq7 : q % 8 = 7) :
    twoClassNumber (quadraticSubfield ((p : ℤ) * q)) = 2 := by
  have hsf : Squarefree ((p : ℤ) * q) := squarefree_pair_int hp hq (by omega)
  have hd4 : ((p : ℤ) * q) % 4 ≠ 1 := by
    rw [Int.mul_emod, show (p : ℤ) % 4 = 1 by omega, show (q : ℤ) % 4 = 3 by omega]; decide
  have hprod_val : (-4 : ℤ) * oddPrimeDiscriminant p * oddPrimeDiscriminant q =
      fundamentalDiscriminant ((p : ℤ) * q) := by
    rw [oddPrimeDiscriminant_of_mod_four_eq_one (by omega : p % 4 = 1),
      oddPrimeDiscriminant_of_mod_four_eq_three (by omega : q % 4 = 3),
      fundamentalDiscriminant_of_mod_four_ne_one hd4]; ring
  have h2_ram : (2 : ℤ) ∣ fundamentalDiscriminant ((p : ℤ) * q) := by
    rw [fundamentalDiscriminant_of_mod_four_ne_one hd4]; exact ⟨2 * (p * q), by ring⟩
  exact real_twoClassNumber_eq_two_of_triple
    (by nlinarith [int_two_le_prime hp, int_two_le_prime hq])
    hsf isEvenPrimeDiscriminant_neg_four hp hq (by omega) (by omega) (by omega) hprod_val
    ((oddPrimeDiscriminant_neg_iff (hq.odd_of_ne_two (by omega))).mpr (by omega))
    (q := q) (by omega) ⟨(p : ℤ), by ring⟩ h2_ram
    (charFun_two_of_mod_eight_eq_five hp hp8) (charFun_two_of_mod_eight_eq_seven hq hq7)

/-- **Conner–Hurrelbrink (`\cite[Corollary 19.7]{connor88}`):** for primes $p \equiv 5 \pmod 8$ and
$q \equiv 7 \pmod 8$, $h_2(\mathbb{Q}(\sqrt{2pq})) = 2$. -/
theorem twoClassNumber_two_mul_of_mod_eight_eq_five_seven {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp8 : p % 8 = 5) (hq7 : q % 8 = 7) :
    twoClassNumber (quadraticSubfield (2 * (p : ℤ) * q)) = 2 := by
  have hsf := squarefree_two_mul_pair_int hp hq (by omega) (by omega) (by omega)
  obtain ⟨hprod_val, h2_ram⟩ :=
    discr_pos_two_mul_one_three (by omega : p % 4 = 1) (by omega : q % 4 = 3)
  exact real_twoClassNumber_eq_two_of_triple
    (by nlinarith [int_two_le_prime hp, int_two_le_prime hq]) hsf
    isEvenPrimeDiscriminant_neg_eight hp hq (by omega) (by omega) (by omega) hprod_val
    ((oddPrimeDiscriminant_neg_iff (hq.odd_of_ne_two (by omega))).mpr (by omega))
    (q := q) (by omega) ⟨2 * (p : ℤ), by ring⟩ h2_ram
    (charFun_two_of_mod_eight_eq_five hp hp8) (charFun_two_of_mod_eight_eq_seven hq hq7)

private lemma neg_mul_five_seven_char {p q : ℕ} (hp : p.Prime) [Fact q.Prime]
    (hp8 : p % 8 = 5) (hq7 : q % 8 = 7) :
    ∃ (θ : 𝓞 (quadraticSubfield (-((p : ℤ) * q))))
      (hmin : minpoly ℤ θ = X ^ 2 - C (-((p : ℤ) * q)))
      (hgen : Algebra.adjoin ℚ {(θ : quadraticSubfield (-((p : ℤ) * q)))} = ⊤)
      (hsf : Squarefree (-((p : ℤ) * q)))
      (hs : ∀ P ∈ ({(p : ℤ), -(q : ℤ)} : Finset ℤ), IsPrimeDiscriminant P)
      (heven : ∀ P ∈ ({(p : ℤ), -(q : ℤ)} : Finset ℤ),
        ∀ P' ∈ ({(p : ℤ), -(q : ℤ)} : Finset ℤ),
        IsEvenPrimeDiscriminant P → IsEvenPrimeDiscriminant P' → P = P')
      (hprod : ∏ P ∈ ({(p : ℤ), -(q : ℤ)} : Finset ℤ), P =
        fundamentalDiscriminant (-((p : ℤ) * q)))
      (𝔭 : (Ideal (𝓞 (quadraticSubfield (-((p : ℤ) * q)))))⁰),
      Ideal.absNorm 𝔭.1 = p ∧ NumberField.NarrowClassGroup.mk0 𝔭 ^ 2 = 1 ∧
      ((genusCharFunNarrowClassGroupHom hs heven hprod hmin hgen hsf
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        (NumberField.NarrowClassGroup.mk0 𝔭) : ℤˣ) : ℤ) = legendreSym q p := by
  have hq : q.Prime := Fact.out
  have hpq_ne : p ≠ q := by omega
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have hsf : Squarefree (-((p : ℤ) * q)) := (squarefree_pair_int hp hq hpq_ne).neg
  obtain ⟨hfin, θ, hmin, hgen⟩ := quadraticSubfield_setup hsf
    (by nlinarith [int_two_le_prime hp, int_two_le_prime hq])
  have hd1 := oddPrimeDiscriminant_of_mod_four_eq_one (by omega : p % 4 = 1)
  have hd2 := oddPrimeDiscriminant_of_mod_four_eq_three (by omega : q % 4 = 3)
  have hs : ∀ P ∈ ({(p : ℤ), -(q : ℤ)} : Finset ℤ), IsPrimeDiscriminant P := by
    intro P hP; simp only [Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl
    · exact hd1 ▸ isPrimeDiscriminant_oddPrimeDiscriminant hp hp_odd
    · exact hd2 ▸ isPrimeDiscriminant_oddPrimeDiscriminant hq hq_odd
  have heven := heven_pair (P₀ := (p : ℤ)) (P₁ := -(q : ℤ))
    (.inl (hd1 ▸ not_isEvenPrimeDiscriminant_oddPrimeDiscriminant hp_odd))
  have hd4 : (-((p : ℤ) * q)) % 4 = 1 := by
    have : ((p : ℤ) * q) % 4 = 3 := by
      rw [Int.mul_emod, show (p : ℤ) % 4 = 1 by omega, show (q : ℤ) % 4 = 3 by omega]; decide
    omega
  have hprod : ∏ P ∈ ({(p : ℤ), -(q : ℤ)} : Finset ℤ), P =
      fundamentalDiscriminant (-((p : ℤ) * q)) := by
    rw [Finset.prod_pair (by omega : (p : ℤ) ≠ -(q : ℤ)),
      fundamentalDiscriminant_of_mod_four_eq_one hd4]; ring
  have hp_ram : (p : ℤ) ∣ fundamentalDiscriminant (-((p : ℤ) * q)) := by
    rw [fundamentalDiscriminant_of_mod_four_eq_one hd4]; exact ⟨-(q : ℤ), by ring⟩
  obtain ⟨𝔭, hnorm, hnarrow, _⟩ := exists_ramified_prime_ideal hfin hmin hgen hsf hp hp_ram
  have hq_mem : -(q : ℤ) ∈ ({(p : ℤ), -(q : ℤ)} : Finset ℤ) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  refine ⟨θ, hmin, hgen, hsf, hs, heven, hprod, 𝔭, hnorm, hnarrow, ?_⟩
  rw [genusCharFunNarrowClassGroupHom_mk0_eq_primeDiscriminantCharFun_absNorm hs heven hprod hmin
    hgen hsf 𝔭.1 𝔭.2 (-(q : ℤ)) hq_mem
    (by rw [hnorm, ← hd2]; exact isCoprime_nat_oddPrimeDisc hp hq hpq_ne), hnorm, ← hd2,
    primeDiscriminantCharFun_odd_at_odd (by omega)]

/-- **Conner–Hurrelbrink (`\cite[Corollary 19.6]{connor88}`):** for primes $p \equiv 5 \pmod 8$ and
$q \equiv 7 \pmod 8$ with $\left(\frac{p}{q}\right) = -1$, $h_2(\mathbb{Q}(\sqrt{-pq})) = 2$. -/
theorem twoClassNumber_neg_mul_of_mod_eight_eq_five_seven {p q : ℕ} (hp : p.Prime) [Fact q.Prime]
    (hp8 : p % 8 = 5) (hq7 : q % 8 = 7) (hleg : legendreSym q p = -1) :
    twoClassNumber (quadraticSubfield (-((p : ℤ) * q))) = 2 := by
  have hq : q.Prime := Fact.out
  let _ : IsTotallyComplex (quadraticSubfield (-((p : ℤ) * q))) :=
    isTotallyComplex_quadraticSubfield_of_neg
      (by nlinarith [int_two_le_prime hp, int_two_le_prime hq])
  obtain ⟨θ, hmin, hgen, hsf, hs, heven, hprod, 𝔭, _, hnarrow, hchar⟩ :=
    neg_mul_five_seven_char hp hp8 hq7
  have hchar' : genusCharFunNarrowClassGroupHom hs heven hprod hmin hgen hsf
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      (NumberField.NarrowClassGroup.mk0 𝔭) = -1 := Units.ext (hchar.trans hleg)
  have hrk : NumberField.NarrowClassGroup.twoRank (quadraticSubfield (-((p : ℤ) * q))) = 1 := by
    rw [narrowTwoRank_eq_ncard_ramifiedPrimes_sub_one hmin hgen hsf,
      ncard_ramifiedPrimes_eq_card hmin hgen hsf hs hprod,
      Finset.card_pair (by omega : (p : ℤ) ≠ -(q : ℤ))]
  have hv := family_ne_zero_at hs heven hprod hmin hgen hsf
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self (-(q : ℤ)))) hchar'
  have hind := linearIndependent_comp_vecOne (fun c : NumberField.NarrowClassGroup _ ↦
    genusCharFunElementaryTwoQuotientFamilyLinearMap hs heven hprod hmin hgen hsf
      (TauCeti.elementaryTwoQuotientMk c)) hv
  have hpow := two_pow_padicValNat_card_narrowClassGroup_eq_of_linearIndependent
    hs heven hprod hmin hgen hsf hrk ![NumberField.NarrowClassGroup.mk0 𝔭]
    (fun i ↦ by fin_cases i; exact hnarrow) hind
  rw [twoClassNumber_eq_two_pow_padicValNat_card_narrowClassGroup, hpow, pow_one]

/-- **Conner–Hurrelbrink (`\cite[Corollaries 18.4, 19.6]{connor88}`):** for primes
$p \equiv 5 \pmod 8$ and $q \equiv 7 \pmod 8$ with $\left(\frac{p}{q}\right) = 1$,
$4 \mid h_2(\mathbb{Q}(\sqrt{-pq}))$. -/
theorem four_dvd_twoClassNumber_neg_mul_of_mod_eight_eq_five_seven {p q : ℕ} (hp : p.Prime)
    [Fact q.Prime] (hp8 : p % 8 = 5) (hq7 : q % 8 = 7) (hleg : legendreSym q p = 1) :
    4 ∣ twoClassNumber (quadraticSubfield (-((p : ℤ) * q))) := by
  have hq : q.Prime := Fact.out
  have hneg : -((p : ℤ) * q) < 0 := by nlinarith [int_two_le_prime hp, int_two_le_prime hq]
  let _ : IsTotallyComplex (quadraticSubfield (-((p : ℤ) * q))) :=
    isTotallyComplex_quadraticSubfield_of_neg hneg
  obtain ⟨θ, hmin, hgen, hsf, hs, heven, hprod, 𝔭, hnorm, hnarrow, hchar⟩ :=
    neg_mul_five_seven_char hp hp8 hq7
  have hchar' : genusCharFunNarrowClassGroupHom hs heven hprod hmin hgen hsf
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      (NumberField.NarrowClassGroup.mk0 𝔭) = 1 := Units.ext (hchar.trans hleg)
  have hrk : ClassGroup.twoRank (𝓞 (quadraticSubfield (-((p : ℤ) * q)))) = 1 := by
    rw [twoRank_eq_ncard_ramifiedPrimes_sub_one hmin hgen hsf hneg,
      ncard_ramifiedPrimes_eq_card hmin hgen hsf hs hprod,
      Finset.card_pair (by omega : (p : ℤ) ≠ -(q : ℤ))]
  have hne1 : NumberField.NarrowClassGroup.mk0 𝔭 ≠ 1 := fun h ↦
    classGroupMk0_ne_one_of_four_mul_norm_lt hmin hgen hsf hneg (hnorm ▸ hp.not_isSquare)
      (by rw [hnorm]; nlinarith [int_two_le_prime hp, (by omega : (7 : ℤ) ≤ q)])
      (by rw [← NumberField.NarrowClassGroup.toClassGroup_mk0, h, map_one])
  refine two_pow_twoRank_add_one_dvd_twoClassNumber_of_genusChar_eq_one
    hs heven hprod hmin hgen hsf hrk hnarrow hne1 ?_
  intro P hP
  rcases Finset.mem_insert.mp hP with rfl | hPq
  · rw [genusChar_pair_eq (by omega : (p : ℤ) ≠ -(q : ℤ)) hs heven hprod hmin hgen hsf
      (NumberField.NarrowClassGroup.mk0 𝔭)]
    exact hchar'
  · rcases Finset.mem_singleton.mp hPq with rfl; exact hchar'

/-- **Kaplan (`\cite[p. 353]{kaplan76}`):** for primes $p \equiv 5 \pmod 8$ and $q \equiv 7 \pmod 8$
with $\left(\frac{p}{q}\right) = -1$, $h_2(\mathbb{Q}(\sqrt{-2pq})) = 4$. -/
theorem twoClassNumber_neg_two_mul_of_mod_eight_eq_five_seven {p q : ℕ} (hp : p.Prime)
    [Fact q.Prime] (hp8 : p % 8 = 5) (hq7 : q % 8 = 7) (hleg : legendreSym q p = -1) :
    twoClassNumber (quadraticSubfield (-(2 * (p : ℤ) * q))) = 4 := by
  have hq : q.Prime := Fact.out
  have hsf := (squarefree_two_mul_pair_int hp hq (by omega) (by omega) (by omega)).neg
  obtain ⟨_, hprod_val, hram2, hram1⟩ :=
    discr_neg_two_mul_one_three (by omega : p % 4 = 1) (by omega : q % 4 = 3)
  exact imag_twoClassNumber_eq_four_of_triple
    (by nlinarith [show (5 : ℤ) ≤ p by omega, show (7 : ℤ) ≤ q by omega])
    hsf isEvenPrimeDiscriminant_eight hp hq (by omega) (by omega) (by omega) hprod_val hram2 hram1
    (charFun_two_of_mod_eight_eq_five hp hp8) (charFun_two_of_mod_eight_eq_seven hq hq7)
    (by rw [primeDiscriminantCharFun_odd_at_odd (by omega), hleg])

/-- **Kaplan (`\cite[Proposition B_{10}', p. 353]{kaplan76}`):** for primes $p \equiv 5 \pmod 8$
and $q \equiv 7 \pmod 8$ with $\left(\frac{p}{q}\right) = 1$,
$8 \mid h_2(\mathbb{Q}(\sqrt{-2pq}))$. -/
theorem eight_dvd_twoClassNumber_neg_two_mul_of_mod_eight_eq_five_seven {p q : ℕ} (hp : p.Prime)
    [Fact q.Prime] (hp8 : p % 8 = 5) (hq7 : q % 8 = 7) (hleg : legendreSym q p = 1) :
    8 ∣ twoClassNumber (quadraticSubfield (-(2 * (p : ℤ) * q))) := by
  have hq : q.Prime := Fact.out
  have hsf := (squarefree_two_mul_pair_int hp hq (by omega) (by omega) (by omega)).neg
  obtain ⟨hd4, hprod_val, hram2, hram1⟩ :=
    discr_neg_two_mul_one_three (by omega : p % 4 = 1) (by omega : q % 4 = 3)
  exact imag_eight_dvd_of_triple_two_mul
    (by nlinarith [int_two_le_prime hp, int_two_le_prime hq]) hd4 hsf
    isEvenPrimeDiscriminant_eight hp hq (by omega) (by omega) (by omega) hprod_val hram2 hram1
    (by nlinarith [int_two_le_prime hp, int_two_le_prime hq])
    (charFun_two_of_mod_eight_eq_five hp hp8) (charFun_two_of_mod_eight_eq_seven hq hq7)
    (charFun_eight_of_mod_eight_eq_five hp8)
    (by rw [primeDiscriminantCharFun_odd_at_odd (by omega), hleg])

/-! ### 5. Primes $q_1 \equiv 3$, $q_2 \equiv 7 \pmod 8$ (`main.tex` Prop 5.14, Thm 5.17) -/

/-- **Conner–Hurrelbrink (`\cite[Corollary 19.7]{connor88}`):** for primes $q_1 \equiv 3 \pmod 8$
and $q_2 \equiv 7 \pmod 8$, $h_2(\mathbb{Q}(\sqrt{q_1 q_2})) = 1$. -/
theorem twoClassNumber_mul_of_mod_eight_eq_three_seven {q₁ q₂ : ℕ} (hq₁ : q₁.Prime)
    (hq₂ : q₂.Prime) (hq₁8 : q₁ % 8 = 3) (hq₂7 : q₂ % 8 = 7) :
    twoClassNumber (quadraticSubfield ((q₁ : ℤ) * q₂)) = 1 := by
  have hne : q₁ ≠ q₂ := by omega
  have hq₁_odd : Odd q₁ := hq₁.odd_of_ne_two (by omega)
  have hq₂_odd : Odd q₂ := hq₂.odd_of_ne_two (by omega)
  have hsf : Squarefree ((q₁ : ℤ) * q₂) := squarefree_pair_int hq₁ hq₂ hne
  have hpos : 0 < (q₁ : ℤ) * q₂ := by nlinarith [int_two_le_prime hq₁, int_two_le_prime hq₂]
  obtain ⟨_, θ, hmin, hgen⟩ := quadraticSubfield_setup hsf
    (by nlinarith [int_two_le_prime hq₁, int_two_le_prime hq₂])
  have hd1 := oddPrimeDiscriminant_of_mod_four_eq_three (by omega : q₁ % 4 = 3)
  have hd2 := oddPrimeDiscriminant_of_mod_four_eq_three (by omega : q₂ % 4 = 3)
  let s : Finset ℤ := {-(q₁ : ℤ), -(q₂ : ℤ)}
  have hs : ∀ P ∈ s, IsPrimeDiscriminant P := by
    intro P hP; simp only [s, Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl
    · exact hd1 ▸ isPrimeDiscriminant_oddPrimeDiscriminant hq₁ hq₁_odd
    · exact hd2 ▸ isPrimeDiscriminant_oddPrimeDiscriminant hq₂ hq₂_odd
  have heven := heven_pair (P₀ := -(q₁ : ℤ)) (P₁ := -(q₂ : ℤ))
    (.inl (hd1 ▸ not_isEvenPrimeDiscriminant_oddPrimeDiscriminant hq₁_odd))
  have hd4 : ((q₁ : ℤ) * q₂) % 4 = 1 := by
    rw [Int.mul_emod, show (q₁ : ℤ) % 4 = 3 by omega, show (q₂ : ℤ) % 4 = 3 by omega]; decide
  have hprod : ∏ P ∈ s, P = fundamentalDiscriminant ((q₁ : ℤ) * q₂) := by
    rw [Finset.prod_pair (by omega : -(q₁ : ℤ) ≠ -(q₂ : ℤ)),
      fundamentalDiscriminant_of_mod_four_eq_one hd4]; ring
  have hrk : NumberField.NarrowClassGroup.twoRank (quadraticSubfield ((q₁ : ℤ) * q₂)) = 1 := by
    rw [narrowTwoRank_eq_ncard_ramifiedPrimes_sub_one hmin hgen hsf,
      ncard_ramifiedPrimes_eq_card hmin hgen hsf hs hprod,
      Finset.card_pair (by omega : -(q₁ : ℤ) ≠ -(q₂ : ℤ))]
  let c₀ : NumberField.NarrowClassGroup (quadraticSubfield ((q₁ : ℤ) * q₂)) :=
    NumberField.NarrowClassGroup.mkPrincipal (Units.mk0 (θ : _) (coe_gen_ne_zero hmin))
  have hc₀_sq : c₀ ^ 2 = 1 := NumberField.NarrowClassGroup.mkPrincipal_sq _
  have hc₀_neg : genusCharFunNarrowClassGroupHom hs heven hprod hmin hgen hsf
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self (-(q₁ : ℤ)) {-(q₂ : ℤ)}))
      c₀ = -1 := by
    apply Units.ext
    rw [genusCharFunNarrowClassGroupHom_mkPrincipal_gen hs heven hprod hmin hgen hsf hpos
      (Finset.mem_insert_self (-(q₁ : ℤ)) {-(q₂ : ℤ)}), Int.sign_eq_neg_one_of_neg (by omega)]
    rfl
  have hv := family_ne_zero_at hs heven hprod hmin hgen hsf
    (Finset.mem_insert_self (-(q₁ : ℤ)) {-(q₂ : ℤ)}) hc₀_neg
  have hind := linearIndependent_comp_vecOne (fun c : NumberField.NarrowClassGroup _ ↦
    genusCharFunElementaryTwoQuotientFamilyLinearMap hs heven hprod hmin hgen hsf
      (TauCeti.elementaryTwoQuotientMk c)) hv
  have hpow := two_pow_padicValNat_card_narrowClassGroup_eq_of_linearIndependent
    hs heven hprod hmin hgen hsf hrk ![c₀] (fun i ↦ by fin_cases i; exact hc₀_sq) hind
  have h2mul := two_mul_twoClassNumber_eq_narrowTwoPart_of_dvd_mod_four_eq_three
    hmin hgen hsf hpos (q := q₁) (by omega) ⟨(q₂ : ℤ), by ring⟩
  omega

/-- **Conner–Hurrelbrink (`\cite[Corollary 19.7]{connor88}`):** for primes $q_1 \equiv 3 \pmod 8$
and $q_2 \equiv 7 \pmod 8$, $h_2(\mathbb{Q}(\sqrt{2 q_1 q_2})) = 2$. -/
theorem twoClassNumber_two_mul_of_mod_eight_eq_three_seven {q₁ q₂ : ℕ} (hq₁ : q₁.Prime)
    (hq₂ : q₂.Prime) (hq₁8 : q₁ % 8 = 3) (hq₂7 : q₂ % 8 = 7) :
    twoClassNumber (quadraticSubfield (2 * (q₁ : ℤ) * q₂)) = 2 := by
  have hsf := squarefree_two_mul_pair_int hq₁ hq₂ (by omega) (by omega) (by omega)
  obtain ⟨hprod_val, h2_ram⟩ :=
    discr_pos_two_mul_three_three (by omega : q₁ % 4 = 3) (by omega : q₂ % 4 = 3)
  exact real_twoClassNumber_eq_two_of_triple
    (by nlinarith [show (3 : ℤ) ≤ q₁ by omega, show (7 : ℤ) ≤ q₂ by omega])
    hsf isEvenPrimeDiscriminant_eight hq₁ hq₂ (by omega) (by omega) (by omega) hprod_val
    ((oddPrimeDiscriminant_neg_iff (hq₂.odd_of_ne_two (by omega))).mpr (by omega))
    (q := q₂) (by omega) ⟨2 * (q₁ : ℤ), by ring⟩ h2_ram
    (charFun_two_of_mod_eight_eq_three hq₁ hq₁8) (charFun_two_of_mod_eight_eq_seven hq₂ hq₂7)

/-- **Conner–Hurrelbrink / Kaplan ($q_1 \equiv 3 \pmod 8$, $q_2 \equiv 7 \pmod 8$):** when
$\left(\frac{q_1}{q_2}\right) = -1$, $h_2(\mathbb{Q}(\sqrt{-q_1 q_2})) = 4$. -/
theorem twoClassNumber_neg_mul_of_mod_eight_eq_three_seven {q₁ q₂ : ℕ} (hq₁ : q₁.Prime)
    [Fact q₂.Prime] (hq₁8 : q₁ % 8 = 3) (hq₂7 : q₂ % 8 = 7) (hleg : legendreSym q₂ q₁ = -1) :
    twoClassNumber (quadraticSubfield (-((q₁ : ℤ) * q₂))) = 4 := by
  have hq₂ : q₂.Prime := Fact.out
  have hsf := (squarefree_pair_int hq₁ hq₂ (by omega)).neg
  obtain ⟨_, hprod_val, hram2, hram1⟩ :=
    discr_neg_mul_three_three (by omega : q₁ % 4 = 3) (by omega : q₂ % 4 = 3)
  exact imag_twoClassNumber_eq_four_of_triple
    (by nlinarith [show (3 : ℤ) ≤ q₁ by omega, show (7 : ℤ) ≤ q₂ by omega])
    hsf isEvenPrimeDiscriminant_neg_four hq₁ hq₂ (by omega) (by omega) (by omega)
    hprod_val hram2 hram1
    (charFun_two_of_mod_eight_eq_three hq₁ hq₁8) (charFun_two_of_mod_eight_eq_seven hq₂ hq₂7)
    (by rw [primeDiscriminantCharFun_odd_at_odd (by omega), hleg])

/-- **Conner–Hurrelbrink / Kaplan ($q_1 \equiv 3 \pmod 8$, $q_2 \equiv 7 \pmod 8$):** when
$\left(\frac{q_1}{q_2}\right) = 1$, $8 \mid h_2(\mathbb{Q}(\sqrt{-q_1 q_2}))$. -/
theorem eight_dvd_twoClassNumber_neg_mul_of_mod_eight_eq_three_seven {q₁ q₂ : ℕ} (hq₁ : q₁.Prime)
    [Fact q₂.Prime] (hq₁8 : q₁ % 8 = 3) (hq₂7 : q₂ % 8 = 7) (hleg : legendreSym q₂ q₁ = 1) :
    8 ∣ twoClassNumber (quadraticSubfield (-((q₁ : ℤ) * q₂))) := by
  have hq₂ : q₂.Prime := Fact.out
  have hsf := (squarefree_pair_int hq₁ hq₂ (by omega)).neg
  obtain ⟨hd4, hprod_val, hram2, hram1⟩ :=
    discr_neg_mul_three_three (by omega : q₁ % 4 = 3) (by omega : q₂ % 4 = 3)
  exact imag_eight_dvd_of_triple_two_mul
    (by nlinarith [int_two_le_prime hq₁, int_two_le_prime hq₂]) hd4 hsf
    isEvenPrimeDiscriminant_neg_four hq₁ hq₂ (by omega) (by omega) (by omega) hprod_val hram2
    hram1 (by nlinarith [int_two_le_prime hq₁, (by omega : (7 : ℤ) ≤ q₂)])
    (charFun_two_of_mod_eight_eq_three hq₁ hq₁8) (charFun_two_of_mod_eight_eq_seven hq₂ hq₂7)
    (charFun_neg_four_of_mod_four_eq_three (by omega : q₁ % 4 = 3))
    (by rw [primeDiscriminantCharFun_odd_at_odd (by omega), hleg])

/-- **Conner–Hurrelbrink / Kaplan ($q_1 \equiv 3 \pmod 8$, $q_2 \equiv 7 \pmod 8$):** when
$\left(\frac{q_1}{q_2}\right) = -1$, $h_2(\mathbb{Q}(\sqrt{-2 q_1 q_2})) = 4$. -/
theorem twoClassNumber_neg_two_mul_of_mod_eight_eq_three_seven {q₁ q₂ : ℕ} (hq₁ : q₁.Prime)
    [Fact q₂.Prime] (hq₁8 : q₁ % 8 = 3) (hq₂7 : q₂ % 8 = 7) (hleg : legendreSym q₂ q₁ = -1) :
    twoClassNumber (quadraticSubfield (-(2 * (q₁ : ℤ) * q₂))) = 4 := by
  have hq₂ : q₂.Prime := Fact.out
  have hsf := (squarefree_two_mul_pair_int hq₁ hq₂ (by omega) (by omega) (by omega)).neg
  obtain ⟨_, hprod_val, hram2, hram1⟩ :=
    discr_neg_two_mul_three_three (by omega : q₁ % 4 = 3) (by omega : q₂ % 4 = 3)
  exact imag_twoClassNumber_eq_four_of_triple
    (by nlinarith [show (3 : ℤ) ≤ q₁ by omega, show (7 : ℤ) ≤ q₂ by omega])
    hsf isEvenPrimeDiscriminant_neg_eight hq₁ hq₂ (by omega) (by omega) (by omega)
    hprod_val hram2 hram1
    (charFun_two_of_mod_eight_eq_three hq₁ hq₁8) (charFun_two_of_mod_eight_eq_seven hq₂ hq₂7)
    (by rw [primeDiscriminantCharFun_odd_at_odd (by omega), hleg])

/-- **Conner–Hurrelbrink / Kaplan ($q_1 \equiv 3 \pmod 8$, $q_2 \equiv 7 \pmod 8$):** when
$\left(\frac{q_1}{q_2}\right) = 1$, $8 \mid h_2(\mathbb{Q}(\sqrt{-2 q_1 q_2}))$. -/
theorem eight_dvd_twoClassNumber_neg_two_mul_of_mod_eight_eq_three_seven {q₁ q₂ : ℕ}
    (hq₁ : q₁.Prime) [Fact q₂.Prime] (hq₁8 : q₁ % 8 = 3) (hq₂7 : q₂ % 8 = 7)
    (hleg : legendreSym q₂ q₁ = 1) :
    8 ∣ twoClassNumber (quadraticSubfield (-(2 * (q₁ : ℤ) * q₂))) := by
  have hq₂ : q₂.Prime := Fact.out
  have hsf := (squarefree_two_mul_pair_int hq₁ hq₂ (by omega) (by omega) (by omega)).neg
  obtain ⟨hd4, hprod_val, _, hram⟩ :=
    discr_neg_two_mul_three_three (by omega : q₁ % 4 = 3) (by omega : q₂ % 4 = 3)
  exact imag_eight_dvd_of_triple_single
    (by nlinarith [int_two_le_prime hq₁, int_two_le_prime hq₂]) hd4 hsf
    isEvenPrimeDiscriminant_neg_eight hq₁ hq₂ (by omega) (by omega) (by omega) hprod_val hram
    (by nlinarith [int_two_le_prime hq₁, int_two_le_prime hq₂])
    (charFun_neg_eight_of_mod_eight_eq_three hq₁8)
    (by rw [primeDiscriminantCharFun_odd_at_odd (by omega), hleg])

end Papers.arxiv_1905_01225
