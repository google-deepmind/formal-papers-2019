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

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Papers.arxiv_1905_01225.Defs

import PaperLib.NumberTheory.Multiquadratic.KurodaFormula.Basic
import PaperLib.NumberTheory.Multiquadratic.KurodaFormula.RealExamples
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Papers.arxiv_1905_01225.BiquadraticUnits
import Papers.arxiv_1905_01225.ClassNumberFormulas
import Papers.arxiv_1905_01225.NonElementaryTwoClassGroup
import Papers.arxiv_1905_01225.QuadraticFundUnit
import Papers.arxiv_1905_01225.QuadraticTwoPart
import Papers.arxiv_1905_01225.RealSqrtTwoBiquadraticTwoRank
import Papers.arxiv_1905_01225.TriquadraticUnits
import Papers.arxiv_1905_01225.TwoRankClassification
import Papers.arxiv_1905_01225.UnitGroup
import Papers.arxiv_1905_01225.WadaFormula
import TauCeti.Algebra.Squarefree
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant
import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv

/-!
# Classification of $L_d$ with $\mathrm{Cl}_2(L_d) = (2, 2)$ and Biquadratic $2$-Class Numbers

Formalizes the remaining theorems of Sections 5.3 and 5.4 of Azizi–Chems-Eddin–Zekhnini
(`arXiv:1905.01225v4`), under standard Lean axioms:

- Propositions 5.13–5.14:
  exact criteria for $\mathrm{Cl}_2(L_d) \cong (2, 2)$ versus $16 \mid h_2(L_d)$ for $d = pq$
  ($p \equiv 5, q \equiv 7 \pmod 8$) and $d = q_1 q_2$ ($q_1 \equiv 3, q_2 \equiv 7 \pmod 8$).
- Theorem 5.7 (Section 5.3 Main Theorem): complete characterization of odd squarefree $d > 2$ with
  $\mathrm{Cl}_2(L_d) \cong (2, 2)$.
- Examples 5.15: worked illustrations $d \in \{17, 21, 35, 19 \cdot 23, 19 \cdot 31\}$.
- Section 5.4 Theorems 5.16–5.17: comparison of $h_2(L_d)$ with
  $h_2(\mathbb{Q}(\sqrt{2}, \sqrt{-d}))$ and $(2, 2)$ / $(2, 2, 2)$ characterizations of
  $\mathrm{Cl}_2(\mathbb{Q}(\sqrt{2}, \sqrt{-d}))$.

## Main declarations

- `Papers.arxiv_1905_01225.nonempty_twoClassGroup_mulEquiv_zmod2_prod_of_mod_eight_five_seven`,
  `Papers.arxiv_1905_01225.sixteen_dvd_twoClassNumber_triquadratic_of_mod_eight_five_seven`:
  Proposition 5.13.
- `Papers.arxiv_1905_01225.nonempty_twoClassGroup_mulEquiv_zmod2_prod_of_mod_eight_three_seven`,
  `Papers.arxiv_1905_01225.sixteen_dvd_twoClassNumber_triquadratic_of_mod_eight_three_seven`:
  Proposition 5.14.
- `Papers.arxiv_1905_01225.nonempty_twoClassGroup_mulEquiv_zmod2_prod_triquadraticField_iff`:
  Theorem 5.7 (Section 5.3 Main Theorem).
- `Papers.arxiv_1905_01225.nonempty_twoClassGroup_mulEquiv_zmod2_prod_17`,
  `Papers.arxiv_1905_01225.nonempty_twoClassGroup_mulEquiv_zmod2_prod_21`,
  `Papers.arxiv_1905_01225.nonempty_twoClassGroup_mulEquiv_zmod2_prod_35`,
  `Papers.arxiv_1905_01225.nonempty_twoClassGroup_mulEquiv_zmod2_prod_19_mul_23`,
  `Papers.arxiv_1905_01225.sixteen_dvd_twoClassNumber_triquadratic_19_mul_31`: Examples 5.15.
- `Papers.arxiv_1905_01225.twoClassNumber_triquadraticField_eq_biquadraticSqrtTwo_neg_5_7`,
  `Papers.arxiv_1905_01225.nonempty_twoClassGroup_biquadraticSqrtTwo_neg_5_7_iff`:
  Theorem 5.16.
- `Papers.arxiv_1905_01225.two_mul_twoClassNumber_triquadraticField_eq_biquadraticSqrtTwo_3_7`,
  `Papers.arxiv_1905_01225.nonempty_twoClassGroup_biquadraticSqrtTwo_neg_3_7_iff`:
  Theorem 5.17.

## Source correspondence

- `main.tex` (`arXiv:1905.01225v4`):
  - Section 5.3, Theorem 5.7 (Main Theorem, lines 611–620).
  - Section 5.3, Proposition 5.13 (, lines 834–877).
  - Section 5.3, Proposition 5.14 (, lines 888–895).
  - Section 5.3, Examples 5.15 (lines 900–906).
  - Section 5.4, Theorem 5.16 (, lines 958–977).
  - Section 5.4, Theorem 5.17 (lines 989–997).
-/

public section

namespace Papers.arxiv_1905_01225

open IntermediateField Module NumberField

private lemma twoClassNumber_eq_of_ringEquiv {K₁ K₂ : Type*} [Field K₁] [NumberField K₁]
    [Field K₂] [NumberField K₂] (f : K₁ ≃+* K₂) :
    twoClassNumber K₁ = twoClassNumber K₂ := by
  rw [twoClassNumber_def, twoClassNumber_def, f.classNumber_eq]

private lemma twoClassNumber_quadraticSubfield_small {m : ℤ}
    (hm : m ∈ ([-1, 2, -2] : List ℤ)) : twoClassNumber (quadraticSubfield m) = 1 := by
  rw [twoClassNumber_def, (classNumber_quadraticSubfield_small hm).2, ← pow_zero 2,
    two_pow_padicValNat_two_pow 0, pow_zero]

private lemma wada_twoClassNumber_biquadraticSqrtTwo {d : ℤ} (hd2 : 2 < d) (hodd : Odd d)
    (hsf : Squarefree d) :
    4 * twoClassNumber (biquadraticSqrtTwo d) =
      TauCeti.Multiquadratic.fullUnitIndex (biquadraticSqrtTwo d) *
        twoClassNumber (quadraticSubfield d) * twoClassNumber (quadraticSubfield (2 * d)) := by
  classical
  let Lp := biquadraticSqrtTwo d
  let _ : IsTotallyReal Lp := isTotallyReal_biquadraticSqrtTwo (by omega)
  obtain ⟨hsf_2d, hfinL, hexpL, _⟩ := biquadraticSqrtTwo_props hodd hsf (by omega)
  let h2B := quadraticSubfield_two_le_biquadraticSqrtTwo d
  let hdB := quadraticSubfield_self_le_biquadraticSqrtTwo d
  let h2dB := quadraticSubfield_two_mul_le_biquadraticSqrtTwo d
  have hd2_ne : (2 : ℤ) ≠ d := by obtain ⟨k, rfl⟩ := hodd; omega
  have hmem_qs : ∀ {m : ℤ} (hm1 : m ≠ 1) (hsfm : Squarefree m) (hmL : quadraticSubfield m ≤ Lp),
      liftRatIF hmL ∈ TauCeti.Multiquadratic.quadraticSubfields ℚ Lp := fun hm1 hsfm hmL ↦
    (TauCeti.Multiquadratic.mem_quadraticSubfields_iff _).mpr <|
      (liftRatIFEquiv hmL).toLinearEquiv.finrank_eq.trans
        (quadraticSubfield_finrank_and_discr hsfm hm1).1
  have hqs_eq : TauCeti.Multiquadratic.quadraticSubfields ℚ Lp =
      {liftRatIF h2B, liftRatIF hdB, liftRatIF h2dB} := (Finset.eq_of_subset_of_card_le
    (fun F hF ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hF
      rcases hF with rfl | rfl | rfl
      exacts [hmem_qs (by decide) Int.prime_two.squarefree h2B,
        hmem_qs (by omega) hsf hdB, hmem_qs (by omega) hsf_2d h2dB])
    (by
      rw [TauCeti.Multiquadratic.card_quadraticSubfields hexpL, hfinL,
        Finset.card_insert_of_notMem (by
          simp [liftRatIF_ne_of_ne (by decide) Int.prime_two.squarefree h2B (by omega) hsf hdB
            hd2_ne, liftRatIF_ne_of_ne (by decide) Int.prime_two.squarefree h2B (by omega) hsf_2d
            h2dB (by omega)]),
        Finset.card_insert_of_notMem (by
          simp [liftRatIF_ne_of_ne (by omega) hsf hdB (by omega) hsf_2d h2dB (by omega)]),
        Finset.card_singleton])).symm
  have hw := wada_twoClassNumber_of_isTotallyReal hexpL (n := 2) (by omega) hfinL
  rw [show 2 ^ (2 * (2 ^ (2 - 1) - 1)) = 4 by norm_num, hqs_eq,
    Finset.prod_insert (by
      simp [liftRatIF_ne_of_ne (by decide) Int.prime_two.squarefree h2B (by omega) hsf hdB hd2_ne,
        liftRatIF_ne_of_ne (by decide) Int.prime_two.squarefree h2B (by omega) hsf_2d h2dB
          (by omega)]),
    Finset.prod_insert (by
      simp [liftRatIF_ne_of_ne (by omega) hsf hdB (by omega) hsf_2d h2dB (by omega)]),
    Finset.prod_singleton,
    twoClassNumber_eq_of_ringEquiv (liftRatIFEquiv h2B).toRingEquiv,
    twoClassNumber_eq_of_ringEquiv (liftRatIFEquiv hdB).toRingEquiv,
    twoClassNumber_eq_of_ringEquiv (liftRatIFEquiv h2dB).toRingEquiv,
    twoClassNumber_quadraticSubfield_small (m := 2) (by simp), one_mul] at hw
  linarith

private lemma wada_twoClassNumber_triquadraticField {d : ℤ} (hd2 : 2 < d) (hodd : Odd d)
    (hsf : Squarefree d) :
    32 * twoClassNumber (triquadraticField d) =
      TauCeti.Multiquadratic.fullUnitIndex (triquadraticField d) *
        twoClassNumber (quadraticSubfield d) *
        twoClassNumber (quadraticSubfield (-d)) *
        twoClassNumber (quadraticSubfield (2 * d)) *
        twoClassNumber (quadraticSubfield (-(2 * d))) := by
  classical
  have hgt : 1 < d.natAbs := by omega
  have hw := wada_twoClassNumber_of_isTotallyComplex
    (aut_exponent_dvd_two_triquadraticField d) (n := 3) (by omega)
    (finrank_triquadraticField hodd hsf hgt)
  obtain ⟨hinj, himg⟩ := quadraticSubfields_triquadratic_eq_image hodd hsf hgt
  rw [show 2 ^ ((3 - 1) * (2 ^ (3 - 2) - 1) + 2 ^ (3 - 1) - 1) = 32 by norm_num,
    himg, Finset.prod_image (s := Finset.univ) hinj.injOn,
    Finset.prod_congr rfl (fun i _ ↦
      twoClassNumber_eq_of_ringEquiv
        (liftRatIFEquiv (quadraticSubfield_le_triquadratic (triquadRad_mem d i))).toRingEquiv),
    prod_triquadRad (fun m ↦ twoClassNumber (quadraticSubfield m)) d,
    twoClassNumber_quadraticSubfield_small (m := -1) (by simp),
    twoClassNumber_quadraticSubfield_small (m := 2) (by simp),
    twoClassNumber_quadraticSubfield_small (m := -2) (by simp),
    show (-2 * d : ℤ) = -(2 * d) by ring] at hw
  rw [hw]; ring

private lemma zmod_natCast_ne_zero_of_prime_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) : ((p : ℤ) : ZMod q) ≠ 0 := by
  intro h0
  have hdvd := (Nat.dvd_prime hp).mp
    (Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd p q).mp h0))
  have := hq.ne_one; omega

private lemma five_seven_twoClassNumber_rel {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp8 : p % 8 = 5) (hq7 : q % 8 = 7) :
    2 * twoClassNumber (triquadraticField ((p : ℤ) * q)) =
      twoClassNumber (quadraticSubfield (-((p : ℤ) * q))) *
        twoClassNumber (quadraticSubfield (-(2 * (p : ℤ) * q))) := by
  obtain ⟨hd20, hodd, hsf, -, -, -, -⟩ :=
    quadraticSubfield_pair_props hp hq (.inl hp8) hq7
  have hw := wada_twoClassNumber_triquadraticField (by omega : 2 < (p : ℤ) * q) hodd hsf
  rw [fullUnitIndex_triquadraticField_of_mod_eight_five_seven hp hq hp8 hq7,
    twoClassNumber_mul_of_mod_eight_eq_five_seven hp hq hp8 hq7,
    show 2 * ((p : ℤ) * q) = 2 * (p : ℤ) * q by ring,
    twoClassNumber_two_mul_of_mod_eight_eq_five_seven hp hq hp8 hq7] at hw
  exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 16) (by
    calc 16 * (2 * twoClassNumber (triquadraticField ((p : ℤ) * q)))
        = 32 * twoClassNumber (triquadraticField ((p : ℤ) * q)) := by ring
      _ = _ := hw
      _ = _ := by ring)

private lemma three_seven_twoClassNumber_rel {q₁ q₂ : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hq₁8 : q₁ % 8 = 3) (hq₂7 : q₂ % 8 = 7) :
    4 * twoClassNumber (triquadraticField ((q₁ : ℤ) * q₂)) =
      twoClassNumber (quadraticSubfield (-((q₁ : ℤ) * q₂))) *
        twoClassNumber (quadraticSubfield (-(2 * (q₁ : ℤ) * q₂))) := by
  obtain ⟨hd20, hodd, hsf, -, -, -, -⟩ :=
    quadraticSubfield_pair_props hq₁ hq₂ (.inr hq₁8) hq₂7
  have hw := wada_twoClassNumber_triquadraticField (by omega : 2 < (q₁ : ℤ) * q₂) hodd hsf
  rw [fullUnitIndex_triquadraticField_of_mod_eight_three_seven hq₁ hq₂ hq₁8 hq₂7,
    twoClassNumber_mul_of_mod_eight_eq_three_seven hq₁ hq₂ hq₁8 hq₂7,
    show 2 * ((q₁ : ℤ) * q₂) = 2 * (q₁ : ℤ) * q₂ by ring,
    twoClassNumber_two_mul_of_mod_eight_eq_three_seven hq₁ hq₂ hq₁8 hq₂7] at hw
  exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 8) (by
    calc 8 * (4 * twoClassNumber (triquadraticField ((q₁ : ℤ) * q₂)))
        = 32 * twoClassNumber (triquadraticField ((q₁ : ℤ) * q₂)) := by ring
      _ = _ := hw
      _ = _ := by ring)

/-! ### 1. Propositions 5.13 and 5.14 -/

/-- **Proposition 5.13 (divisibility part, , `main.tex` lines
834–877):** for primes $p \equiv 5 \pmod 8$ and $q \equiv 7 \pmod 8$ with
$\left(\frac{p}{q}\right) = 1$, $16 \mid h_2(L_{pq})$. -/
theorem sixteen_dvd_twoClassNumber_triquadratic_of_mod_eight_five_seven {p q : ℕ} (hp : p.Prime)
    [Fact q.Prime] (hp8 : p % 8 = 5) (hq7 : q % 8 = 7) (hleg : legendreSym q p = 1) :
    16 ∣ twoClassNumber (triquadraticField ((p : ℤ) * q)) := by
  have hq : q.Prime := Fact.out
  have hrel := five_seven_twoClassNumber_rel hp hq hp8 hq7
  have h4 := four_dvd_twoClassNumber_neg_mul_of_mod_eight_eq_five_seven hp hp8 hq7 hleg
  have h8 := eight_dvd_twoClassNumber_neg_two_mul_of_mod_eight_eq_five_seven hp hp8 hq7 hleg
  have h32 : 2 * 16 ∣ 2 * twoClassNumber (triquadraticField ((p : ℤ) * q)) := by
    rw [hrel]
    exact dvd_trans (by norm_num : 2 * 16 ∣ 4 * 8) (mul_dvd_mul h4 h8)
  exact Nat.dvd_of_mul_dvd_mul_left (by omega) h32

/-- **Proposition 5.13 (, `main.tex` lines 834–877):** for primes
$p \equiv 5 \pmod 8$ and $q \equiv 7 \pmod 8$, $\mathrm{Cl}_2(L_{pq}) \cong (2, 2)$ if and only
if $\left(\frac{p}{q}\right) = -1$. -/
theorem nonempty_twoClassGroup_mulEquiv_zmod2_prod_of_mod_eight_five_seven {p q : ℕ} (hp : p.Prime)
    [Fact q.Prime] (hp8 : p % 8 = 5) (hq7 : q % 8 = 7) :
    Nonempty (twoClassGroup (triquadraticField ((p : ℤ) * q)) ≃*
        Multiplicative (ZMod 2 × ZMod 2)) ↔
      legendreSym q p = -1 := by
  have hq : q.Prime := Fact.out
  obtain ⟨hd20, hodd, hsf, -, -, -, hpq⟩ :=
    quadraticSubfield_pair_props hp hq (.inl hp8) hq7
  rw [nonempty_twoClassGroup_mulEquiv_zmod2_prod_iff]
  constructor
  · rintro ⟨_, hh4⟩
    rcases legendreSym.eq_one_or_neg_one q (zmod_natCast_ne_zero_of_prime_ne hp hq hpq) with
      hleg | hleg
    · exfalso
      have h16 := sixteen_dvd_twoClassNumber_triquadratic_of_mod_eight_five_seven hp hp8 hq7 hleg
      rw [hh4] at h16
      omega
    · exact hleg
  · intro hleg
    have hrk : ClassGroup.twoRank (𝓞 (triquadraticField ((p : ℤ) * q))) = 2 := by
      rw [← twoRankTriquadratic_def]
      exact (twoRankTriquadratic_eq_two_iff (by omega : 2 < (p : ℤ) * q) hodd hsf).mpr
        (.inr (.inr (.inr (.inl ⟨p, q, hp, hq, hp8, hq7, rfl⟩))))
    have hrel := five_seven_twoClassNumber_rel hp hq hp8 hq7
    rw [twoClassNumber_neg_mul_of_mod_eight_eq_five_seven hp hp8 hq7 hleg,
      twoClassNumber_neg_two_mul_of_mod_eight_eq_five_seven hp hp8 hq7 hleg] at hrel
    exact ⟨hrk, by omega⟩

/-- **Proposition 5.14 (divisibility part, , `main.tex` lines
888–895):** for primes $q_1 \equiv 3 \pmod 8$ and $q_2 \equiv 7 \pmod 8$ with
$\left(\frac{q_1}{q_2}\right) = 1$, $16 \mid h_2(L_{q_1 q_2})$. -/
theorem sixteen_dvd_twoClassNumber_triquadratic_of_mod_eight_three_seven {q₁ q₂ : ℕ}
    (hq₁ : q₁.Prime) [Fact q₂.Prime] (hq₁8 : q₁ % 8 = 3) (hq₂7 : q₂ % 8 = 7)
    (hleg : legendreSym q₂ q₁ = 1) :
    16 ∣ twoClassNumber (triquadraticField ((q₁ : ℤ) * q₂)) := by
  have hq₂ : q₂.Prime := Fact.out
  have hrel := three_seven_twoClassNumber_rel hq₁ hq₂ hq₁8 hq₂7
  have h8 := eight_dvd_twoClassNumber_neg_mul_of_mod_eight_eq_three_seven hq₁ hq₁8 hq₂7 hleg
  have h8' :=
    eight_dvd_twoClassNumber_neg_two_mul_of_mod_eight_eq_three_seven hq₁ hq₁8 hq₂7 hleg
  have h64 : 4 * 16 ∣ 4 * twoClassNumber (triquadraticField ((q₁ : ℤ) * q₂)) := by
    rw [hrel]
    exact dvd_trans (by norm_num : 4 * 16 ∣ 8 * 8) (mul_dvd_mul h8 h8')
  exact Nat.dvd_of_mul_dvd_mul_left (by omega) h64

/-- **Proposition 5.14 (, `main.tex` lines 888–895):** for primes
$q_1 \equiv 3 \pmod 8$ and $q_2 \equiv 7 \pmod 8$, $\mathrm{Cl}_2(L_{q_1 q_2}) \cong (2, 2)$ if
and only if $\left(\frac{q_1}{q_2}\right) = -1$. -/
theorem nonempty_twoClassGroup_mulEquiv_zmod2_prod_of_mod_eight_three_seven {q₁ q₂ : ℕ}
    (hq₁ : q₁.Prime) [Fact q₂.Prime] (hq₁8 : q₁ % 8 = 3) (hq₂7 : q₂ % 8 = 7) :
    Nonempty (twoClassGroup (triquadraticField ((q₁ : ℤ) * q₂)) ≃*
        Multiplicative (ZMod 2 × ZMod 2)) ↔
      legendreSym q₂ q₁ = -1 := by
  have hq₂ : q₂.Prime := Fact.out
  obtain ⟨hd20, hodd, hsf, -, -, -, hq₁₂⟩ :=
    quadraticSubfield_pair_props hq₁ hq₂ (.inr hq₁8) hq₂7
  rw [nonempty_twoClassGroup_mulEquiv_zmod2_prod_iff]
  constructor
  · rintro ⟨_, hh4⟩
    rcases legendreSym.eq_one_or_neg_one q₂ (zmod_natCast_ne_zero_of_prime_ne hq₁ hq₂ hq₁₂) with
      hleg | hleg
    · exfalso
      have h16 :=
        sixteen_dvd_twoClassNumber_triquadratic_of_mod_eight_three_seven hq₁ hq₁8 hq₂7 hleg
      rw [hh4] at h16
      omega
    · exact hleg
  · intro hleg
    have hrk : ClassGroup.twoRank (𝓞 (triquadraticField ((q₁ : ℤ) * q₂))) = 2 := by
      rw [← twoRankTriquadratic_def]
      exact (twoRankTriquadratic_eq_two_iff (by omega : 2 < (q₁ : ℤ) * q₂) hodd hsf).mpr
        (.inr (.inr (.inl ⟨q₁, q₂, hq₁, hq₂, hq₁8, hq₂7, rfl⟩)))
    have hrel := three_seven_twoClassNumber_rel hq₁ hq₂ hq₁8 hq₂7
    rw [twoClassNumber_neg_mul_of_mod_eight_eq_three_seven hq₁ hq₁8 hq₂7 hleg,
      twoClassNumber_neg_two_mul_of_mod_eight_eq_three_seven hq₁ hq₁8 hq₂7 hleg] at hrel
    exact ⟨hrk, by omega⟩

/-! ### 2. Theorem 5.7 (Section 5.3 Main Theorem) and Examples 5.15 -/

/-- **Theorem 5.7 (Section 5.3 Main Theorem, `main.tex` lines 611–620):** for an odd squarefree
integer $d > 2$, $\mathrm{Cl}_2(L_d) \cong (2, 2)$ if and only if $d$ has one of the three forms:
1. $d = p$ prime with $p \equiv 1 \pmod{16}$ and
   $\left(\frac{2}{p}\right)_4 \ne \left(\frac{p}{2}\right)_4$;
2. $d = pq$ with primes $p \equiv 5 \pmod 8$, $q \equiv 7 \pmod 8$, and
   $\left(\frac{p}{q}\right) = -1$;
3. $d = q_1 q_2$ with primes $q_1 \equiv 3 \pmod 8$, $q_2 \equiv 7 \pmod 8$, and
   $\left(\frac{q_1}{q_2}\right) = -1$. -/
theorem nonempty_twoClassGroup_mulEquiv_zmod2_prod_triquadraticField_iff {d : ℤ} (hd2 : 2 < d)
    (hodd : Odd d) (hsf : Squarefree d) :
    Nonempty (twoClassGroup (triquadraticField d) ≃* Multiplicative (ZMod 2 × ZMod 2)) ↔
      (∃ p : ℕ, p.Prime ∧ d = p ∧ p % 16 = 1 ∧
        biquadResidueTwo p ≠ biquadResidueAtTwo p) ∨
      (∃ p q : ℕ, ∃ (_ : p.Prime) (hq : q.Prime),
        p % 8 = 5 ∧ q % 8 = 7 ∧ d = p * q ∧
          let _ : Fact q.Prime := ⟨hq⟩
          legendreSym q p = -1) ∨
      (∃ q₁ q₂ : ℕ, ∃ (_ : q₁.Prime) (hq₂ : q₂.Prime),
        q₁ % 8 = 3 ∧ q₂ % 8 = 7 ∧ d = q₁ * q₂ ∧
          let _ : Fact q₂.Prime := ⟨hq₂⟩
          legendreSym q₂ q₁ = -1) := by
  constructor
  · intro hnon
    have hrk : twoRankTriquadratic d = 2 := by
      rw [twoRankTriquadratic_def]
      exact ((nonempty_twoClassGroup_mulEquiv_zmod2_prod_iff _).mp hnon).1
    rcases (twoRankTriquadratic_eq_two_iff hd2 hodd hsf).mp hrk with
      ⟨q₁, q₂, hq₁, hq₂, hne, hq₁3, hq₂3, rfl⟩ |
      ⟨p₁, p₂, hp₁, hp₂, hne, hp₁5, hp₂5, rfl⟩ |
      ⟨q₁, q₂, hq₁, hq₂, hq₁3, hq₂7, rfl⟩ |
      ⟨p, q, hp, hq, hp5, hq7, rfl⟩ |
      ⟨hp, hp1, _⟩
    · exact absurd hnon
        (eight_dvd_twoClassNumber_and_not_zmod2_prod_of_mod_eight_eq_three hq₁ hq₂ hne hq₁3
          hq₂3).2
    · exact absurd hnon
        (eight_dvd_twoClassNumber_and_not_zmod2_prod_of_mod_eight_eq_five hp₁ hp₂ hne hp₁5 hp₂5).2
    · have : Fact q₂.Prime := ⟨hq₂⟩
      exact .inr (.inr ⟨q₁, q₂, hq₁, hq₂, hq₁3, hq₂7, rfl,
        (nonempty_twoClassGroup_mulEquiv_zmod2_prod_of_mod_eight_three_seven hq₁ hq₁3
          hq₂7).mp hnon⟩)
    · have : Fact q.Prime := ⟨hq⟩
      exact .inr (.inl ⟨p, q, hp, hq, hp5, hq7, rfl,
        (nonempty_twoClassGroup_mulEquiv_zmod2_prod_of_mod_eight_five_seven hp hp5 hq7).mp hnon⟩)
    · rw [show d = (d.natAbs : ℤ) by omega] at hnon
      obtain ⟨hp16, hne⟩ :=
        (nonempty_twoClassGroup_mulEquiv_zmod2_prod_prime_mod_eight_eq_one_iff hp hp1).mp hnon
      exact .inl ⟨d.natAbs, hp, by omega, hp16, hne⟩
  · rintro (⟨p, hp, rfl, hp16, hne⟩ | ⟨p, q, hp, hq, hp5, hq7, rfl, hleg⟩ |
        ⟨q₁, q₂, hq₁, hq₂, hq₁3, hq₂7, rfl, hleg⟩)
    · exact (nonempty_twoClassGroup_mulEquiv_zmod2_prod_prime_mod_eight_eq_one_iff hp
        (by omega)).mpr ⟨hp16, hne⟩
    · have : Fact q.Prime := ⟨hq⟩
      exact (nonempty_twoClassGroup_mulEquiv_zmod2_prod_of_mod_eight_five_seven hp hp5 hq7).mpr hleg
    · have : Fact q₂.Prime := ⟨hq₂⟩
      exact (nonempty_twoClassGroup_mulEquiv_zmod2_prod_of_mod_eight_three_seven hq₁ hq₁3
        hq₂7).mpr hleg

/-- **Examples 5.15(1):** $\left(\frac{2}{17}\right)_4 = -\left(\frac{17}{2}\right)_4 = -1$ and
$\mathrm{Cl}_2(\mathbb{Q}(\sqrt{17}, \sqrt{2}, i)) \cong (2, 2)$. -/
theorem nonempty_twoClassGroup_mulEquiv_zmod2_prod_17 :
    biquadResidueTwo 17 = -1 ∧ biquadResidueAtTwo 17 = 1 ∧
      Nonempty (twoClassGroup (triquadraticField 17) ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  have hb2 : biquadResidueTwo 17 = -1 :=
    (biquadResidueTwo_eq_neg_one_iff 17).mpr (by rintro ⟨x, hx⟩; revert x hx; decide)
  have hbat : biquadResidueAtTwo 17 = 1 := by rw [biquadResidueAtTwo_def]; norm_num
  have hcl :=
    (nonempty_twoClassGroup_mulEquiv_zmod2_prod_prime_mod_eight_eq_one_iff (p := 17) (by decide)
      (by norm_num)).mpr ⟨by norm_num, by rw [hb2, hbat]; norm_num⟩
  exact ⟨hb2, hbat, by simpa using hcl⟩

/-- **Examples 5.15(2a):** $\mathrm{Cl}_2(\mathbb{Q}(\sqrt{21}, \sqrt{2}, i)) \cong (2, 2)$. -/
theorem nonempty_twoClassGroup_mulEquiv_zmod2_prod_21 :
    Nonempty (twoClassGroup (triquadraticField 21) ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hleg : legendreSym 7 3 = -1 :=
    (legendreSym.eq_neg_one_iff' 7 (a := 3)).mpr (by rintro ⟨x, hx⟩; revert x hx; decide +revert)
  simpa using
    (nonempty_twoClassGroup_mulEquiv_zmod2_prod_of_mod_eight_three_seven (q₁ := 3) (q₂ := 7)
      (by decide) (by norm_num) (by norm_num)).mpr hleg

/-- **Examples 5.15(2b):** $\mathrm{Cl}_2(\mathbb{Q}(\sqrt{35}, \sqrt{2}, i)) \cong (2, 2)$. -/
theorem nonempty_twoClassGroup_mulEquiv_zmod2_prod_35 :
    Nonempty (twoClassGroup (triquadraticField 35) ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hleg : legendreSym 7 5 = -1 :=
    (legendreSym.eq_neg_one_iff' 7 (a := 5)).mpr (by rintro ⟨x, hx⟩; revert x hx; decide +revert)
  simpa using
    (nonempty_twoClassGroup_mulEquiv_zmod2_prod_of_mod_eight_five_seven (p := 5) (q := 7)
      (by decide) (by norm_num) (by norm_num)).mpr hleg

/-- **Examples 5.15(3a):** $\mathrm{Cl}_2(\mathbb{Q}(\sqrt{19 \cdot 23}, \sqrt{2}, i)) \cong
(2, 2)$. -/
theorem nonempty_twoClassGroup_mulEquiv_zmod2_prod_19_mul_23 :
    Nonempty (twoClassGroup (triquadraticField (19 * 23)) ≃*
      Multiplicative (ZMod 2 × ZMod 2)) := by
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  have hleg : legendreSym 23 19 = -1 :=
    (legendreSym.eq_neg_one_iff' 23 (a := 19)).mpr (by rintro ⟨x, hx⟩; revert x hx; decide +revert)
  simpa using
    (nonempty_twoClassGroup_mulEquiv_zmod2_prod_of_mod_eight_three_seven (q₁ := 19) (q₂ := 23)
      (by decide) (by norm_num) (by norm_num)).mpr hleg

/-- **Examples 5.15(3b):** $16 \mid h_2(\mathbb{Q}(\sqrt{19 \cdot 31}, \sqrt{2}, i))$ and
$\mathrm{Cl}_2(\mathbb{Q}(\sqrt{19 \cdot 31}, \sqrt{2}, i)) \not\cong (2, 2)$. -/
theorem sixteen_dvd_twoClassNumber_triquadratic_19_mul_31 :
    16 ∣ twoClassNumber (triquadraticField (19 * 31)) ∧
      ¬ Nonempty (twoClassGroup (triquadraticField (19 * 31)) ≃*
        Multiplicative (ZMod 2 × ZMod 2)) := by
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  have hleg : legendreSym 31 19 = 1 :=
    (legendreSym.eq_one_iff 31 (by decide +revert)).mpr ⟨9, by decide +revert⟩
  have h16 :=
    sixteen_dvd_twoClassNumber_triquadratic_of_mod_eight_three_seven (q₁ := 19) (q₂ := 31)
      (by decide) (by norm_num) (by norm_num) hleg
  refine ⟨by simpa using h16, fun hnon ↦ ?_⟩
  have heq :=
    (nonempty_twoClassGroup_mulEquiv_zmod2_prod_of_mod_eight_three_seven (q₁ := 19) (q₂ := 31)
      (by decide) (by norm_num) (by norm_num)).mp (by simpa using hnon)
  exact absurd (hleg.symm.trans (by simpa using heq)) (by norm_num)

/-! ### 3. Section 5.4 Theorems 5.16 and 5.17 -/

/-- **Theorem 5.16 (class number equality, , `main.tex` lines 958–977):** for
primes $p \equiv 5 \pmod 8$ and $q \equiv 7 \pmod 8$,
$h_2(L_{pq}) = h_2(\mathbb{Q}(\sqrt{2}, \sqrt{-pq}))$. -/
theorem twoClassNumber_triquadraticField_eq_biquadraticSqrtTwo_neg_5_7 {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hp8 : p % 8 = 5) (hq7 : q % 8 = 7) :
    twoClassNumber (triquadraticField ((p : ℤ) * q)) =
      twoClassNumber (biquadraticSqrtTwo (-((p : ℤ) * q))) := by
  obtain ⟨hd20, hodd, hsf, -, -, -, -⟩ :=
    quadraticSubfield_pair_props hp hq (.inl hp8) hq7
  have hw_pos := wada_twoClassNumber_biquadraticSqrtTwo (by omega : 2 < (p : ℤ) * q) hodd hsf
  rw [fullUnitIndex_biquadraticSqrtTwo_of_mod_eight_five_seven hp hq hp8 hq7,
    twoClassNumber_mul_of_mod_eight_eq_five_seven hp hq hp8 hq7,
    show 2 * ((p : ℤ) * q) = 2 * (p : ℤ) * q by ring,
    twoClassNumber_two_mul_of_mod_eight_eq_five_seven hp hq hp8 hq7] at hw_pos
  have hBp2 : twoClassNumber (biquadraticSqrtTwo ((p : ℤ) * q)) = 2 := by omega
  have h2L := two_mul_twoClassNumber_triquadraticField_eq_mul_biquadratic (by omega) hodd hsf
  rw [indexRealUnits_triquadraticField_of_mod_eight_five_seven hp hq hp8 hq7, hBp2] at h2L
  omega

/-- **Theorem 5.16 (, `main.tex` lines 958–977):** for primes
$p \equiv 5 \pmod 8$ and $q \equiv 7 \pmod 8$,
$\mathrm{Cl}_2(\mathbb{Q}(\sqrt{2}, \sqrt{-pq})) \cong (2, 2)$ if and only if
$\left(\frac{p}{q}\right) = -1$. -/
theorem nonempty_twoClassGroup_biquadraticSqrtTwo_neg_5_7_iff {p q : ℕ} (hp : p.Prime)
    [Fact q.Prime] (hp8 : p % 8 = 5) (hq7 : q % 8 = 7) :
    Nonempty (twoClassGroup (biquadraticSqrtTwo (-((p : ℤ) * q))) ≃*
        Multiplicative (ZMod 2 × ZMod 2)) ↔
      legendreSym q p = -1 := by
  have hq : q.Prime := Fact.out
  rw [nonempty_twoClassGroup_mulEquiv_zmod2_prod_iff,
    twoRank_biquadraticSqrtTwo_neg_mul_of_mod_eight_five_seven hp hq hp8 hq7,
    ← twoClassNumber_triquadraticField_eq_biquadraticSqrtTwo_neg_5_7 hp hq hp8 hq7]
  obtain ⟨_, _, _, -, -, -, hpq⟩ := quadraticSubfield_pair_props hp hq (.inl hp8) hq7
  constructor
  · rintro ⟨_, hh4⟩
    rcases legendreSym.eq_one_or_neg_one q (zmod_natCast_ne_zero_of_prime_ne hp hq hpq) with
      hleg | hleg
    · exfalso
      have h16 := sixteen_dvd_twoClassNumber_triquadratic_of_mod_eight_five_seven hp hp8 hq7 hleg
      rw [hh4] at h16
      omega
    · exact hleg
  · intro hleg
    have hcl :=
      (nonempty_twoClassGroup_mulEquiv_zmod2_prod_of_mod_eight_five_seven hp hp8 hq7).mpr hleg
    exact ⟨rfl, ((nonempty_twoClassGroup_mulEquiv_zmod2_prod_iff _).mp hcl).2⟩

/-- **Theorem 5.17 (class number relation, `main.tex` lines 989–997):** for primes
$q_1 \equiv 3 \pmod 8$ and $q_2 \equiv 7 \pmod 8$,
$2 h_2(L_{q_1 q_2}) = h_2(\mathbb{Q}(\sqrt{2}, \sqrt{-q_1 q_2}))$. -/
theorem two_mul_twoClassNumber_triquadraticField_eq_biquadraticSqrtTwo_3_7 {q₁ q₂ : ℕ}
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hq₁8 : q₁ % 8 = 3) (hq₂7 : q₂ % 8 = 7) :
    2 * twoClassNumber (triquadraticField ((q₁ : ℤ) * q₂)) =
      twoClassNumber (biquadraticSqrtTwo (-((q₁ : ℤ) * q₂))) := by
  obtain ⟨hd20, hodd, hsf, -, -, -, -⟩ :=
    quadraticSubfield_pair_props hq₁ hq₂ (.inr hq₁8) hq₂7
  have hw_pos := wada_twoClassNumber_biquadraticSqrtTwo (by omega : 2 < (q₁ : ℤ) * q₂) hodd hsf
  rw [fullUnitIndex_biquadraticSqrtTwo_of_mod_eight_three_seven hq₁ hq₂ hq₁8 hq₂7,
    twoClassNumber_mul_of_mod_eight_eq_three_seven hq₁ hq₂ hq₁8 hq₂7,
    show 2 * ((q₁ : ℤ) * q₂) = 2 * (q₁ : ℤ) * q₂ by ring,
    twoClassNumber_two_mul_of_mod_eight_eq_three_seven hq₁ hq₂ hq₁8 hq₂7] at hw_pos
  have hBp1 : twoClassNumber (biquadraticSqrtTwo ((q₁ : ℤ) * q₂)) = 1 := by omega
  have h2L := two_mul_twoClassNumber_triquadraticField_eq_mul_biquadratic (by omega) hodd hsf
  rw [indexRealUnits_triquadraticField_of_mod_eight_three_seven hq₁ hq₂ hq₁8 hq₂7, hBp1,
    one_mul, one_mul] at h2L
  exact h2L

/-- **Theorem 5.17 (`main.tex` lines 989–997):** for primes $q_1 \equiv 3 \pmod 8$ and
$q_2 \equiv 7 \pmod 8$, $\mathrm{Cl}_2(\mathbb{Q}(\sqrt{2}, \sqrt{-q_1 q_2})) \cong (2, 2, 2)$
if and only if $\left(\frac{q_1}{q_2}\right) = -1$. -/
theorem nonempty_twoClassGroup_biquadraticSqrtTwo_neg_3_7_iff {q₁ q₂ : ℕ} (hq₁ : q₁.Prime)
    [Fact q₂.Prime] (hq₁8 : q₁ % 8 = 3) (hq₂7 : q₂ % 8 = 7) :
    Nonempty (twoClassGroup (biquadraticSqrtTwo (-((q₁ : ℤ) * q₂))) ≃*
        Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) ↔
      legendreSym q₂ q₁ = -1 := by
  have hq₂ : q₂.Prime := Fact.out
  rw [nonempty_twoClassGroup_mulEquiv_zmod2_prod3_iff,
    twoRank_biquadraticSqrtTwo_neg_mul_of_mod_eight_three_seven hq₁ hq₂ hq₁8 hq₂7,
    ← two_mul_twoClassNumber_triquadraticField_eq_biquadraticSqrtTwo_3_7 hq₁ hq₂ hq₁8 hq₂7]
  obtain ⟨_, _, _, -, -, -, hq₁₂⟩ := quadraticSubfield_pair_props hq₁ hq₂ (.inr hq₁8) hq₂7
  constructor
  · rintro ⟨_, hh8⟩
    rcases legendreSym.eq_one_or_neg_one q₂ (zmod_natCast_ne_zero_of_prime_ne hq₁ hq₂ hq₁₂) with
      hleg | hleg
    · exfalso
      have h16 :=
        sixteen_dvd_twoClassNumber_triquadratic_of_mod_eight_three_seven hq₁ hq₁8 hq₂7 hleg
      have hh4 : twoClassNumber (triquadraticField ((q₁ : ℤ) * q₂)) = 4 := by omega
      rw [hh4] at h16
      omega
    · exact hleg
  · intro hleg
    have hcl :=
      (nonempty_twoClassGroup_mulEquiv_zmod2_prod_of_mod_eight_three_seven hq₁ hq₁8 hq₂7).mpr hleg
    have hh4 := ((nonempty_twoClassGroup_mulEquiv_zmod2_prod_iff _).mp hcl).2
    exact ⟨rfl, by omega⟩

end Papers.arxiv_1905_01225
