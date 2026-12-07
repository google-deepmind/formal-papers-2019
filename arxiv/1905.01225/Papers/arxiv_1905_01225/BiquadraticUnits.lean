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
public import Papers.arxiv_1905_01225.Defs
public import Papers.arxiv_1905_01225.QuadraticFundUnit
public import Papers.arxiv_1905_01225.RelativeKurodaQi

import Papers.arxiv_1905_01225.ClassNumberFormulas
import Papers.arxiv_1905_01225.RelativeChevalley
import TauCeti.Algebra.Squarefree
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Real Biquadratic Unit Index $q(\mathbb{Q}(\sqrt{2}, \sqrt{d})) = 2$

Formalizes the unit system of the totally real biquadratic subfields
$L_d^+ = \mathbb{Q}(\sqrt{2}, \sqrt{d})$ for $d = pq$ ($p \equiv 5, q \equiv 7 \pmod 8$) and
$d = q_1 q_2$ ($q_1 \equiv 3, q_2 \equiv 7 \pmod 8$), together with norm-compatibility
obstructions in $\mathbb{Q}(\sqrt{d})$, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1905_01225.quadraticSubfield_pair_props`,
  `Papers.arxiv_1905_01225.liftRatIF_ne_of_ne`,
  `Papers.arxiv_1905_01225.mem_closure_four_repr`,
  `Papers.arxiv_1905_01225.mem_closure_three_repr`.
- `Papers.arxiv_1905_01225.biquadraticSqrtTwo_eta_core`.
- `Papers.arxiv_1905_01225.fullUnitIndex_biquadraticSqrtTwo_of_mod_eight_five_seven`,
  `Papers.arxiv_1905_01225.fullUnitIndex_biquadraticSqrtTwo_of_mod_eight_three_seven`.
- `Papers.arxiv_1905_01225.norm_biquadraticSqrtTwo_sq_mul_sqrt2`,
  `Papers.arxiv_1905_01225.not_exists_unit_eq_neg_two_mul_sq_of_mod_eight`.

## Source correspondence

- `main.tex` (`arXiv:1905.01225v4`):
  - Section 5.3, real biquadratic unit-index core for Lemmas 5.11–5.12
    (, , lines 793–825)
    and $q(L_d^+) = 2$ (line 973).
-/

public section

namespace Papers.arxiv_1905_01225

open IntermediateField Module NumberField NumberField.InfinitePlace NumberField.Units
open scoped NumberField

/-- Parity, positivity, squarefreeness, and distinctness for a pair `(p₁, p₂)` with
`p₁ % 8 = 5 ∨ p₁ % 8 = 3` and `p₂ % 8 = 7`. -/
theorem quadraticSubfield_pair_props {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₁8 : p₁ % 8 = 5 ∨ p₁ % 8 = 3) (hp₂8 : p₂ % 8 = 7) :
    let d : ℤ := (p₁ : ℤ) * p₂
    20 < d ∧ Odd d ∧ Squarefree d ∧ Squarefree (2 * d) ∧ p₁ ≠ 2 ∧ p₂ ≠ 2 ∧ p₁ ≠ p₂ := by
  have hp₁2 : p₁ ≠ 2 := by rcases hp₁8 with h | h <;> omega
  have hp₂2 : p₂ ≠ 2 := by omega
  have hp₁₂ : p₁ ≠ p₂ := by rcases hp₁8 with h | h <;> omega
  have hp₁3 : 3 ≤ p₁ := by rcases hp₁8 with h | h <;> omega
  have hp₂7 : 7 ≤ p₂ := by omega
  obtain ⟨_, hodd, hsf, _⟩ := prod_primes_props (by simp : ({p₁, p₂} : Finset ℕ).Nonempty)
    (fun p hp ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> assumption)
    (fun p hp ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> assumption)
  rw [Finset.prod_pair hp₁₂] at hodd hsf
  have hcop : IsCoprime (2 : ℤ) ((p₁ : ℤ) * p₂) := by
    obtain ⟨k, hk⟩ := hodd; exact ⟨-k, 1, by linarith⟩
  exact ⟨by nlinarith, hodd, hsf,
    squarefree_mul_iff.mpr ⟨hcop.isRelPrime, Int.prime_two.squarefree, hsf⟩,
    hp₁2, hp₂2, hp₁₂⟩

/-- Distinct squarefree radicands produce distinct lifted quadratic intermediate fields inside `M`.
-/
theorem liftRatIF_ne_of_ne {M : IntermediateField ℚ ℂ} {a b : ℤ} (ha1 : a ≠ 1)
    (hsfa : Squarefree a) (haM : quadraticSubfield a ≤ M) (hb1 : b ≠ 1) (hsfb : Squarefree b)
    (hbM : quadraticSubfield b ≤ M) (hab : a ≠ b) : liftRatIF haM ≠ liftRatIF hbM := fun heq ↦ by
  have : NumberField (liftRatIF haM) :=
    { to_finiteDimensional := (liftRatIFEquiv haM).symm.toLinearEquiv.finiteDimensional }
  have : NumberField (liftRatIF hbM) :=
    { to_finiteDimensional := (liftRatIFEquiv hbM).symm.toLinearEquiv.finiteDimensional }
  have hd1 :=
    NumberField.discr_eq_discr_of_algEquiv (liftRatIF haM) (IntermediateField.equivOfEq heq)
  rw [NumberField.discr_eq_discr_of_algEquiv _ (liftRatIFEquiv haM),
    NumberField.discr_eq_discr_of_algEquiv _ (liftRatIFEquiv hbM),
    (quadraticSubfield_finrank_and_discr hsfa ha1).2,
    (quadraticSubfield_finrank_and_discr hsfb hb1).2] at hd1
  exact hab (fundamentalDiscriminant_injective hd1)

private lemma exists_aut_biquadraticSqrtTwo_flip {d a b : ℤ} (hodd : Odd d) (hsf : Squarefree d)
    (hd1 : 1 < d.natAbs) (ha1 : a ≠ 1) (hsfa : Squarefree a)
    (haL : quadraticSubfield a ≤ biquadraticSqrtTwo d) (hb1 : b ≠ 1) (hsfb : Squarefree b)
    (hbL : quadraticSubfield b ≤ biquadraticSqrtTwo d) (hab : a ≠ b) :
    ∃ τ : biquadraticSqrtTwo d ≃ₐ[liftRatIF haL] biquadraticSqrtTwo d, τ ≠ 1 ∧
      τ ⟨csqrtInt b, hbL (subset_adjoin ℚ _ (by simp))⟩ =
        -⟨csqrtInt b, hbL (subset_adjoin ℚ _ (by simp))⟩ := by
  let Lp := biquadraticSqrtTwo d; have hfinL := (biquadraticSqrtTwo_props hodd hsf hd1).2.1
  have hfin_a : Module.finrank ℚ (liftRatIF haL) = 2 :=
    (liftRatIFEquiv haL).toLinearEquiv.finrank_eq.trans
      (quadraticSubfield_finrank_and_discr hsfa ha1).1
  have hLa : Module.finrank (liftRatIF haL) Lp = 2 := by
    have hm := Module.finrank_mul_finrank ℚ (liftRatIF haL) Lp; rw [hfin_a, hfinL] at hm; omega
  obtain ⟨τ, hτ_ne, hτ_flip⟩ := exists_aut_fixing_intermediateField (liftRatIF haL) hLa
  let rbL : Lp := ⟨csqrtInt b, hbL (subset_adjoin ℚ _ (by simp))⟩
  have hrb_sq : rbL ^ 2 = algebraMap (liftRatIF haL) Lp (algebraMap ℚ (liftRatIF haL) (b : ℚ)) :=
    Subtype.ext <| by change csqrtInt b ^ 2 = ((b : ℚ) : ℂ); rw [csqrtInt_sq]; simp
  have hrb_notin : rbL ∉ Set.range (algebraMap (liftRatIF haL) Lp) := fun ⟨z, hz⟩ ↦ by
    have hba : quadraticSubfield b ≤ quadraticSubfield a := adjoin_le_iff.mpr <| by
      rintro _ rfl; rw [show csqrtInt b = (z : ℂ) from (congrArg Subtype.val hz).symm]; exact z.2
    have hba_eq := eq_of_le_of_finrank_eq hba <| by
      rw [(quadraticSubfield_finrank_and_discr hsfb hb1).1,
        (quadraticSubfield_finrank_and_discr hsfa ha1).1]
    exact liftRatIF_ne_of_ne ha1 hsfa haL hb1 hsfb hbL hab <| IntermediateField.ext fun x ↦ by
      change (x : ℂ) ∈ quadraticSubfield a ↔ (x : ℂ) ∈ quadraticSubfield b; rw [hba_eq]
  exact ⟨τ, hτ_ne, hτ_flip rbL ⟨algebraMap ℚ (liftRatIF haL) (b : ℚ), hrb_sq.symm⟩ hrb_notin⟩

private lemma aut_inclusionUnitHom_eq_norm_mul_inv {d m : ℤ} (hm : 1 < m) (hsf_m : Squarefree m)
    (hmL : quadraticSubfield m ≤ biquadraticSqrtTwo d)
    (σ : biquadraticSqrtTwo d ≃ₐ[ℚ] biquadraticSqrtTwo d)
    (hσ_gen : σ ⟨csqrtInt m, hmL (subset_adjoin ℚ _ (by simp))⟩ =
      -⟨csqrtInt m, hmL (subset_adjoin ℚ _ (by simp))⟩)
    (w : (𝓞 (quadraticSubfield m))ˣ) (N : ℚ) (hN : Algebra.norm ℚ (w : quadraticSubfield m) = N) :
    σ ((inclusionUnitHom hmL w : (𝓞 (biquadraticSqrtTwo d))ˣ) : biquadraticSqrtTwo d) =
      algebraMap ℚ (biquadraticSqrtTwo d) N *
        (((inclusionUnitHom hmL w)⁻¹ : (𝓞 (biquadraticSqrtTwo d))ˣ) : biquadraticSqrtTwo d) := by
  let Lp := biquadraticSqrtTwo d; let Fm := quadraticSubfield m
  obtain ⟨θ, _, _, hfin_m, hθC_m, _, _, hcoords_m⟩ := quadraticSubfield_coords hm hsf_m
  have : Algebra.IsQuadraticExtension ℚ Fm := ⟨hfin_m⟩
  obtain ⟨τm, hτm_ne⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one ℚ Fm
  have hτm_θ : τm (θ : Fm) = -(θ : Fm) := by
    have hθsq : (θ : Fm) ^ 2 = algebraMap ℚ Fm (m : ℚ) := Subtype.ext <| by
      change ((θ : Fm) : ℂ) ^ 2 = ((m : ℚ) : ℂ); rw [hθC_m, csqrtInt_sq]; simp
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp
      (by rw [← map_pow, hθsq, τm.commutes])).resolve_left fun heq ↦ hτm_ne <| by
      ext z; obtain ⟨a, b, rfl⟩ := hcoords_m z; simp [map_add, map_mul, heq]
  have hinc_θ : inclusion hmL (θ : Fm) = ⟨csqrtInt m, hmL (subset_adjoin ℚ _ (by simp))⟩ :=
    Subtype.ext hθC_m
  have hσ_inc : ∀ z : Fm, σ (inclusion hmL z) = inclusion hmL (τm z) := fun z ↦ by
    obtain ⟨a, b, rfl⟩ := hcoords_m z
    rw [map_add, map_mul, (inclusion hmL).commutes, (inclusion hmL).commutes, hinc_θ, map_add,
      map_mul, σ.commutes, σ.commutes, hσ_gen, map_add, map_mul, τm.commutes, τm.commutes, hτm_θ,
      map_add, map_mul, (inclusion hmL).commutes, (inclusion hmL).commutes, map_neg, hinc_θ]
  have hσ_w : (inclusionUnitHom hmL w : Lp) * σ ((inclusionUnitHom hmL w : (𝓞 Lp)ˣ) : Lp) =
      algebraMap ℚ Lp N := by
    change inclusion hmL (w : Fm) * σ (inclusion hmL (w : Fm)) = _
    rw [hσ_inc (w : Fm), ← map_mul,
      ← Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul ℚ Fm hτm_ne (w : Fm), hN]; simp
  have hinv_L : (inclusionUnitHom hmL w : Lp) * (((inclusionUnitHom hmL w)⁻¹ : (𝓞 Lp)ˣ) : Lp) =
      1 := by rw [← NumberField.Units.coe_mul, mul_inv_cancel, NumberField.Units.coe_one]
  apply mul_left_cancel₀ (NumberField.Units.coe_ne_zero (inclusionUnitHom hmL w))
  rw [hσ_w, mul_left_comm, hinv_L, mul_one]

private lemma biquadraticSqrtTwo_aut_flip_and_indep {d : ℤ} (hd : 1 < d) (hodd : Odd d)
    (hsf : Squarefree d) {ε₂ : (𝓞 (quadraticSubfield 2))ˣ}
    {εd : (𝓞 (quadraticSubfield d))ˣ} {ε2d : (𝓞 (quadraticSubfield (2 * d)))ˣ}
    (hε₂C : ((ε₂ : quadraticSubfield 2) : ℂ) = 1 + ((Real.sqrt 2 : ℝ) : ℂ))
    (hε₂_norm : Algebra.norm ℚ (ε₂ : quadraticSubfield 2) = -1)
    (hεd_gt : 1 < ((εd : quadraticSubfield d) : ℂ).re)
    (hεd_norm : Algebra.norm ℚ (εd : quadraticSubfield d) = 1)
    (hε2d_gt : 1 < ((ε2d : quadraticSubfield (2 * d)) : ℂ).re)
    (hε2d_norm : Algebra.norm ℚ (ε2d : quadraticSubfield (2 * d)) = 1) :
    let Lp := biquadraticSqrtTwo d
    let u₂ := inclusionUnitHom (quadraticSubfield_two_le_biquadraticSqrtTwo d) ε₂
    let ud := inclusionUnitHom (quadraticSubfield_self_le_biquadraticSqrtTwo d) εd
    let u2d := inclusionUnitHom (quadraticSubfield_two_mul_le_biquadraticSqrtTwo d) ε2d
    ∃ τd : Lp ≃ₐ[liftRatIF (quadraticSubfield_self_le_biquadraticSqrtTwo d)] Lp,
      (τd (u₂ : Lp) = -((u₂⁻¹ : (𝓞 Lp)ˣ) : Lp) ∧ τd (ud : Lp) = (ud : Lp)) ∧
      (∀ (ζ : NumberField.Units.torsion Lp) (a b c : ℤ),
        (ζ : (𝓞 Lp)ˣ) * u₂ ^ a * ud ^ b * u2d ^ c = 1 → a = 0 ∧ b = 0 ∧ c = 0) := by
  let Lp := biquadraticSqrtTwo d; let h2Bp := quadraticSubfield_two_le_biquadraticSqrtTwo d
  let hdBp := quadraticSubfield_self_le_biquadraticSqrtTwo d
  let h2dBp := quadraticSubfield_two_mul_le_biquadraticSqrtTwo d
  let u₂ := inclusionUnitHom h2Bp ε₂; let ud := inclusionUnitHom hdBp εd
  let u2d := inclusionUnitHom h2dBp ε2d
  obtain ⟨hsf_2d, _, _, _⟩ := biquadraticSqrtTwo_props hodd hsf (by omega)
  have hd2 : (2 : ℤ) ≠ d := by obtain ⟨k, rfl⟩ := hodd; omega
  obtain ⟨τ₂, _, hτ₂_rd⟩ := exists_aut_biquadraticSqrtTwo_flip hodd hsf (by omega)
    (by decide) Int.prime_two.squarefree h2Bp (by omega) hsf hdBp hd2
  obtain ⟨τd, _, hτd_r2⟩ := exists_aut_biquadraticSqrtTwo_flip hodd hsf (by omega)
    (by omega) hsf hdBp (by decide) Int.prime_two.squarefree h2Bp hd2.symm
  have hr2d_eq : (⟨csqrtInt (2 * d), h2dBp (subset_adjoin ℚ _ (by simp))⟩ : Lp) =
      ⟨csqrtInt 2, h2Bp (subset_adjoin ℚ _ (by simp))⟩ *
        ⟨csqrtInt d, hdBp (subset_adjoin ℚ _ (by simp))⟩ := Subtype.ext <| by
    change csqrtInt (2 * d) = csqrtInt 2 * csqrtInt d
    rw [csqrtInt_two_mul, show csqrtInt 2 = ((Real.sqrt 2 : ℝ) : ℂ) by
      rw [csqrtInt_of_nonneg (by omega)]; norm_num]
  have hfix : ∀ {m : ℤ} (hmL : quadraticSubfield m ≤ Lp) (σ : Lp ≃ₐ[liftRatIF hmL] Lp),
      σ ⟨csqrtInt m, hmL (subset_adjoin ℚ _ (by simp))⟩ =
        ⟨csqrtInt m, hmL (subset_adjoin ℚ _ (by simp))⟩ := fun hmL σ ↦
    σ.commutes ⟨⟨csqrtInt _, hmL (subset_adjoin ℚ _ (by simp))⟩, subset_adjoin ℚ _ (by simp)⟩
  have hτ₂_u₂ : τ₂ (u₂ : Lp) = (u₂ : Lp) := τ₂.commutes ⟨(u₂ : Lp), (ε₂ : quadraticSubfield 2).2⟩
  have hτd_ud : τd (ud : Lp) = (ud : Lp) := τd.commutes ⟨(ud : Lp), (εd : quadraticSubfield d).2⟩
  have hτ₂_ud := aut_inclusionUnitHom_eq_norm_mul_inv (by omega) hsf hdBp (τ₂.restrictScalars ℚ)
    hτ₂_rd εd 1 hεd_norm
  have hτ₂_u2d := aut_inclusionUnitHom_eq_norm_mul_inv (by omega) hsf_2d h2dBp
    (τ₂.restrictScalars ℚ) (by
      rw [hr2d_eq, map_mul]
      change τ₂ ⟨csqrtInt 2, _⟩ * τ₂ ⟨csqrtInt d, _⟩ = _
      rw [hfix h2Bp τ₂, hτ₂_rd, mul_neg]) ε2d 1 hε2d_norm
  have hτd_u₂ := aut_inclusionUnitHom_eq_norm_mul_inv (by decide) Int.prime_two.squarefree h2Bp
    (τd.restrictScalars ℚ) hτd_r2 ε₂ (-1) hε₂_norm
  have hτd_u2d := aut_inclusionUnitHom_eq_norm_mul_inv (by omega) hsf_2d h2dBp
    (τd.restrictScalars ℚ) (by
      rw [hr2d_eq, map_mul]
      change τd ⟨csqrtInt 2, _⟩ * τd ⟨csqrtInt d, _⟩ = _
      rw [hτd_r2, hfix hdBp τd, neg_mul]) ε2d 1 hε2d_norm
  refine ⟨τd, ⟨by simpa [u₂] using hτd_u₂, hτd_ud⟩, fun ζ a b c hrel ↦ ?_⟩
  have : IsTotallyReal Lp := isTotallyReal_biquadraticSqrtTwo (by omega)
  have hζ_sq : (ζ : (𝓞 Lp)ˣ) ^ 2 = 1 := by
    rcases isTotallyReal_torsion_cases ζ.2 with h | h <;> simp [h]
  have hrelL : (u₂ : Lp) ^ (2 * a) * (ud : Lp) ^ (2 * b) * (u2d : Lp) ^ (2 * c) = 1 := by
    have h' := congrArg (· ^ (2 : ℕ)) hrel
    rw [prod4_torsion_pow_nat _ u₂ ud u2d a b c 2 hζ_sq, one_pow] at h'
    simpa only [Nat.cast_ofNat, NumberField.Units.coe_mul, NumberField.Units.coe_zpow,
      NumberField.Units.coe_one] using congrArg (fun x : (𝓞 Lp)ˣ ↦ (x : Lp)) h'
  let φ := realAdjoinReHom (hreal_biq (by omega : 0 ≤ d))
  have hprod_one : ∀ (u : (𝓞 Lp)ˣ) (n : ℤ), 1 < ((u : Lp) : ℂ).re → (u : Lp) ^ n = 1 → n = 0 :=
    fun u n hu_gt hn ↦
      (zpow_right_strictMono₀ (by simpa [φ] using hu_gt : 1 < φ (u : Lp))).injective <| by
        have h := congrArg φ hn; rwa [map_zpow₀, map_one, ← zpow_zero (φ (u : Lp))] at h
  have hu₂_gt : 1 < ((u₂ : Lp) : ℂ).re := by
    rw [show ((u₂ : Lp) : ℂ) = 1 + ((Real.sqrt 2 : ℝ) : ℂ) from hε₂C,
      Complex.add_re, Complex.one_re, Complex.ofReal_re]; linarith [Real.one_lt_sqrt_two]
  have hpow4 : ∀ (τ : Lp ≃ₐ[ℚ] Lp) (x y z : (𝓞 Lp)ˣ) (p q r : ℤ),
      τ (x : Lp) = (x : Lp) → τ (y : Lp) = ((y⁻¹ : (𝓞 Lp)ˣ) : Lp) →
      τ (z : Lp) = ((z⁻¹ : (𝓞 Lp)ˣ) : Lp) →
      (x : Lp) ^ p * (y : Lp) ^ q * (z : Lp) ^ r = 1 → (x : Lp) ^ (2 * p) = 1 := by
    intro τ x y z p q r hx hy hz hxyz
    have hσ := congrArg τ hxyz
    rw [map_one, map_mul, map_mul, map_zpow₀, map_zpow₀, map_zpow₀, hx, hy, hz,
      coe_units_inv_eq, coe_units_inv_eq, inv_zpow, inv_zpow] at hσ
    have h1 : (x : Lp) ^ p * (y : Lp) ^ q * (z : Lp) ^ r *
        ((x : Lp) ^ p * ((y : Lp) ^ q)⁻¹ * ((z : Lp) ^ r)⁻¹) = 1 := by rw [hxyz, hσ, one_mul]
    rw [show (2 * p : ℤ) = p * ((2 : ℕ) : ℤ) by ring, zpow_mul, zpow_natCast]
    field_simp [zpow_ne_zero q (NumberField.Units.coe_ne_zero y),
      zpow_ne_zero r (NumberField.Units.coe_ne_zero z)] at h1; exact h1
  have ha0 : a = 0 := by
    have ha4 := hpow4 (τ₂.restrictScalars ℚ) u₂ ud u2d (2 * a) (2 * b) (2 * c)
      hτ₂_u₂ (by simpa [ud] using hτ₂_ud) (by simpa [u2d] using hτ₂_u2d) hrelL
    have := hprod_one u₂ (4 * a) hu₂_gt (by rwa [show (4 * a : ℤ) = 2 * (2 * a) by ring]); omega
  have hb0 : b = 0 := by
    rw [ha0, mul_zero, zpow_zero, one_mul] at hrelL
    have hb4 := hpow4 (τd.restrictScalars ℚ) ud 1 u2d (2 * b) 0 (2 * c)
      hτd_ud (by simp) (by simpa [u2d] using hτd_u2d) (by simpa using hrelL)
    have := hprod_one ud (4 * b) (by simpa [ud] using hεd_gt)
      (by rwa [show (4 * b : ℤ) = 2 * (2 * b) by ring]); omega
  have hc0 : c = 0 := by
    simp only [ha0, hb0, mul_zero, zpow_zero, one_mul] at hrelL
    have := hprod_one u2d (2 * c) (by simpa [u2d] using hε2d_gt) hrelL; omega
  exact ⟨ha0, hb0, hc0⟩

private lemma isSquare_mul_of_isSquare_mul {K : Type*} [Field K] {a b x : K}
    (ha : a ≠ 0) (h1 : IsSquare (a * x)) (h2 : IsSquare (a * b)) : IsSquare (b * x) := by
  obtain ⟨w, hw⟩ := h1; obtain ⟨r, hr⟩ := h2
  refine ⟨w * r / a, ?_⟩; field_simp [ha]
  calc b * x * a ^ 2 = (a * x) * (a * b) := by ring
    _ = (w * w) * (r * r) := by rw [← hw, ← hr]
    _ = w ^ 2 * r ^ 2 := by ring

/-- Representation of elements of a $4$-generator commutative subgroup closure as integer powers.
-/
theorem mem_closure_four_repr {G : Type*} [CommGroup G] {g₀ g₁ g₂ g₃ x : G}
    (hx : x ∈ Subgroup.closure ({g₀, g₁, g₂, g₃} : Set G)) :
    ∃ a₀ a₁ a₂ a₃ : ℤ, x = g₀ ^ a₀ * g₁ ^ a₁ * g₂ ^ a₂ * g₃ ^ a₃ := by
  induction hx using Subgroup.closure_induction with
  | mem y hy => rcases hy with rfl | rfl | rfl | rfl
                exacts [⟨1, 0, 0, 0, by simp⟩, ⟨0, 1, 0, 0, by simp⟩,
                  ⟨0, 0, 1, 0, by simp⟩, ⟨0, 0, 0, 1, by simp⟩]
  | one => exact ⟨0, 0, 0, 0, by simp⟩
  | mul _ _ _ _ ih1 ih2 =>
    obtain ⟨a₀, a₁, a₂, a₃, rfl⟩ := ih1; obtain ⟨b₀, b₁, b₂, b₃, rfl⟩ := ih2
    exact ⟨a₀ + b₀, a₁ + b₁, a₂ + b₂, a₃ + b₃, by simp only [zpow_add]; ac_rfl⟩
  | inv _ _ ih =>
    obtain ⟨a₀, a₁, a₂, a₃, rfl⟩ := ih
    exact ⟨-a₀, -a₁, -a₂, -a₃, by simp only [mul_inv_rev, zpow_neg]; ac_rfl⟩

/-- Representation of elements of a $3$-generator commutative subgroup closure as integer powers.
-/
theorem mem_closure_three_repr {G : Type*} [CommGroup G] {g₀ g₁ g₂ x : G}
    (hx : x ∈ Subgroup.closure ({g₀, g₁, g₂} : Set G)) :
    ∃ a₀ a₁ a₂ : ℤ, x = g₀ ^ a₀ * g₁ ^ a₁ * g₂ ^ a₂ := by
  have hx4 : x ∈ Subgroup.closure ({g₀, g₁, g₂, (1 : G)} : Set G) := Subgroup.closure_mono
    (by intro y hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢; tauto) hx
  obtain ⟨a₀, a₁, a₂, _, h⟩ := mem_closure_four_repr hx4; exact ⟨a₀, a₁, a₂, by simpa using h⟩

private lemma biquadraticSqrtTwo_not_isSquare_prime {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₁2 : p₁ ≠ 2) (hp₂2 : p₂ ≠ 2) (hodd : Odd ((p₁ : ℤ) * p₂))
    (hsf : Squarefree ((p₁ : ℤ) * p₂)) (hd : 1 < (p₁ : ℤ) * p₂) :
    ¬ IsSquare ((p₁ : ℤ) : biquadraticSqrtTwo ((p₁ : ℤ) * p₂)) := by
  let d : ℤ := (p₁ : ℤ) * p₂; let Lp := biquadraticSqrtTwo d; let F₂ := quadraticSubfield 2
  let h2Bp := quadraticSubfield_two_le_biquadraticSqrtTwo d
  let hdBp := quadraticSubfield_self_le_biquadraticSqrtTwo d; let F₂p := liftRatIF h2Bp
  have hfinL := (biquadraticSqrtTwo_props hodd hsf (by omega)).2.1
  have hfin2 := (liftRatIFEquiv h2Bp).toLinearEquiv.finrank_eq.trans
    (quadraticSubfield_finrank_and_discr Int.prime_two.squarefree (by decide)).1
  have : Algebra.IsQuadraticExtension F₂p Lp := ⟨by
    have hm := Module.finrank_mul_finrank ℚ F₂p Lp; rw [hfin2, hfinL] at hm; omega⟩
  have hd2 : (2 : ℤ) ≠ d := by obtain ⟨k, hk⟩ := hodd; omega
  obtain ⟨τ₂, hτ₂_ne, hτ₂_rd⟩ := exists_aut_biquadraticSqrtTwo_flip hodd hsf (by omega)
    (by decide) Int.prime_two.squarefree h2Bp (by omega) hsf hdBp hd2
  let rdL : Lp := ⟨csqrtInt d, hdBp (subset_adjoin ℚ _ (by simp))⟩
  have hrd_sq : rdL ^ 2 = ((d : ℤ) : Lp) := Subtype.ext <| by
    change csqrtInt d ^ 2 = (d : ℂ); rw [csqrtInt_sq]
  rintro ⟨z, hz⟩; have hz_sq : z ^ 2 = ((p₁ : ℤ) : Lp) := by rw [pow_two, hz]
  by_cases hzF : z ∈ Set.range (algebraMap F₂p Lp)
  · obtain ⟨w, hw⟩ := hzF; let w₂ : F₂ := liftRatIFEquiv h2Bp w
    have hw₂ : w₂ ^ 2 = ((p₁ : ℤ) : F₂) := F₂.val.injective <| by
      change (w₂ : ℂ) ^ 2 = ((p₁ : ℤ) : ℂ)
      rw [show (w₂ : ℂ) = (z : ℂ) from congrArg Lp.val hw]; simpa using congrArg Lp.val hz_sq
    rcases isSquare_intCast_in_quadraticSubfield_imp (by decide) Int.prime_two.squarefree
      (Int.squarefree_natCast.mpr hp₁.squarefree) ⟨w₂, by rw [← pow_two]; exact hw₂.symm⟩
      with h1 | h2
    exacts [hp₁.ne_one (by exact_mod_cast h1), hp₁2 (by exact_mod_cast h2)]
  · have hτ₂_z : τ₂ z = -z := (sq_eq_sq_iff_eq_or_eq_neg.mp
      (by rw [← map_pow, hz_sq]; simp)).resolve_left fun heq ↦
      hzF ((Algebra.IsQuadraticExtension.mem_range_algebraMap_iff_apply_eq_self F₂p Lp
        hτ₂_ne).mpr heq)
    obtain ⟨w, hw⟩ := (Algebra.IsQuadraticExtension.mem_range_algebraMap_iff_apply_eq_self F₂p Lp
      hτ₂_ne).mpr (by rw [map_div₀, hτ₂_z, hτ₂_rd, neg_div_neg_eq] : τ₂ (z / rdL) = z / rdL)
    let w₂ : F₂ := liftRatIFEquiv h2Bp w
    have hw₂ : ((p₂ : ℤ) * w₂) ^ 2 = ((p₂ : ℤ) : F₂) := F₂.val.injective <| by
      have hp₁C : ((p₁ : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hp₁.ne_zero
      change (((p₂ : ℤ) : ℂ) * (w₂ : ℂ)) ^ 2 = ((p₂ : ℤ) : ℂ)
      rw [show (w₂ : ℂ) = (z / rdL : Lp) from congrArg Lp.val hw, IntermediateField.coe_div,
        mul_pow, div_pow, show (z : ℂ) ^ 2 = ((p₁ : ℤ) : ℂ) by simpa using congrArg Lp.val hz_sq,
        show (rdL : ℂ) ^ 2 = ((p₁ : ℤ) : ℂ) * ((p₂ : ℤ) : ℂ) by
          simpa [d] using congrArg Lp.val hrd_sq]
      field_simp
    rcases isSquare_intCast_in_quadraticSubfield_imp (by decide) Int.prime_two.squarefree
      (Int.squarefree_natCast.mpr hp₂.squarefree)
      ⟨(p₂ : ℤ) * w₂, by rw [← pow_two]; exact hw₂.symm⟩ with h1 | h2
    exacts [hp₂.ne_one (by exact_mod_cast h1), hp₂2 (by exact_mod_cast h2)]

private lemma subfieldUnitSubgroup_biquadraticSqrtTwo_eq {d : ℤ} (hd : 1 < d) (hodd : Odd d)
    (hsf : Squarefree d) {ε₂ : (𝓞 (quadraticSubfield 2))ˣ}
    {εd : (𝓞 (quadraticSubfield d))ˣ} {ε2d : (𝓞 (quadraticSubfield (2 * d)))ˣ}
    (hε₂_gen : Subgroup.closure {ε₂} ⊔ NumberField.Units.torsion (quadraticSubfield 2) = ⊤)
    (hεd_gen : Subgroup.closure {εd} ⊔ NumberField.Units.torsion (quadraticSubfield d) = ⊤)
    (hε2d_gen :
      Subgroup.closure {ε2d} ⊔ NumberField.Units.torsion (quadraticSubfield (2 * d)) = ⊤) :
    let Lp := biquadraticSqrtTwo d
    let u₂ := inclusionUnitHom (quadraticSubfield_two_le_biquadraticSqrtTwo d) ε₂
    let ud := inclusionUnitHom (quadraticSubfield_self_le_biquadraticSqrtTwo d) εd
    let u2d := inclusionUnitHom (quadraticSubfield_two_mul_le_biquadraticSqrtTwo d) ε2d
    TauCeti.Multiquadratic.subfieldUnitSubgroup Lp = Subgroup.closure {-1, u₂, ud, u2d} := by
  classical
  dsimp only; let Lp := biquadraticSqrtTwo d
  let h2Bp := quadraticSubfield_two_le_biquadraticSqrtTwo d
  let hdBp := quadraticSubfield_self_le_biquadraticSqrtTwo d
  let h2dBp := quadraticSubfield_two_mul_le_biquadraticSqrtTwo d
  obtain ⟨hsf_2d, hfinL, hexpL, _⟩ := biquadraticSqrtTwo_props hodd hsf (by omega)
  have hd2 : (2 : ℤ) ≠ d := by obtain ⟨k, rfl⟩ := hodd; omega
  have hmem_qs : ∀ {m : ℤ} (hm1 : m ≠ 1) (hsfm : Squarefree m) (hmL : quadraticSubfield m ≤ Lp),
      liftRatIF hmL ∈ TauCeti.Multiquadratic.quadraticSubfields ℚ Lp := fun hm1 hsfm hmL ↦
    (TauCeti.Multiquadratic.mem_quadraticSubfields_iff _).mpr <|
      (liftRatIFEquiv hmL).toLinearEquiv.finrank_eq.trans
        (quadraticSubfield_finrank_and_discr hsfm hm1).1
  have hqs_eq : TauCeti.Multiquadratic.quadraticSubfields ℚ Lp =
      {liftRatIF h2Bp, liftRatIF hdBp, liftRatIF h2dBp} := (Finset.eq_of_subset_of_card_le
    (fun F hF ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hF; rcases hF with rfl | rfl | rfl
      exacts [hmem_qs (by decide) Int.prime_two.squarefree h2Bp,
        hmem_qs (by omega) hsf hdBp, hmem_qs (by omega) hsf_2d h2dBp])
    (by
      rw [TauCeti.Multiquadratic.card_quadraticSubfields hexpL, hfinL,
        Finset.card_insert_of_notMem (by
          simp [liftRatIF_ne_of_ne (by decide) Int.prime_two.squarefree h2Bp (by omega) hsf hdBp
            hd2, liftRatIF_ne_of_ne (by decide) Int.prime_two.squarefree h2Bp (by omega) hsf_2d
            h2dBp (by omega)]),
        Finset.card_insert_of_notMem (by simp [liftRatIF_ne_of_ne (by omega) hsf hdBp (by omega)
          hsf_2d h2dBp (by omega)]), Finset.card_singleton])).symm
  rw [TauCeti.Multiquadratic.subfieldUnitSubgroup_def, hqs_eq]
  refine le_antisymm (iSup₂_le fun F hF ↦ ?_) ((Subgroup.closure_le _).mpr ?_)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hF; rcases hF with rfl | rfl | rfl
    · rw [range_subfieldUnitHom_liftRatIF, range_inclusionUnitHom_quadratic_eq (by decide) h2Bp
        hε₂_gen]; exact Subgroup.closure_mono (by rintro y (rfl | rfl) <;> simp)
    · rw [range_subfieldUnitHom_liftRatIF, range_inclusionUnitHom_quadratic_eq (by omega) hdBp
        hεd_gen]; exact Subgroup.closure_mono (by rintro y (rfl | rfl) <;> simp)
    · rw [range_subfieldUnitHom_liftRatIF, range_inclusionUnitHom_quadratic_eq (by omega) h2dBp
        hε2d_gen]; exact Subgroup.closure_mono (by rintro y (rfl | rfl) <;> simp)
  · have hmem : ∀ {F} (hF : F ∈ ({liftRatIF h2Bp, liftRatIF hdBp, liftRatIF h2dBp} :
        Finset (IntermediateField ℚ Lp))),
        (TauCeti.Multiquadratic.subfieldUnitHom F).range ≤
          ⨆ G ∈ ({liftRatIF h2Bp, liftRatIF hdBp, liftRatIF h2dBp} :
            Finset (IntermediateField ℚ Lp)), (TauCeti.Multiquadratic.subfieldUnitHom G).range :=
      fun hF ↦ le_iSup₂ (f := fun G _ ↦ (TauCeti.Multiquadratic.subfieldUnitHom G).range) _ hF
    rintro x (rfl | rfl | rfl | rfl)
    · exact (hmem (by simp)) (range_subfieldUnitHom_liftRatIF h2Bp ▸
        range_inclusionUnitHom_quadratic_eq (by decide) h2Bp hε₂_gen ▸
          Subgroup.subset_closure (by simp))
    · exact (hmem (by simp)) (range_subfieldUnitHom_liftRatIF h2Bp ▸
        range_inclusionUnitHom_quadratic_eq (by decide) h2Bp hε₂_gen ▸
          Subgroup.subset_closure (by simp))
    · exact (hmem (by simp)) (range_subfieldUnitHom_liftRatIF hdBp ▸
        range_inclusionUnitHom_quadratic_eq (by omega) hdBp hεd_gen ▸
          Subgroup.subset_closure (by simp))
    · exact (hmem (by simp)) (range_subfieldUnitHom_liftRatIF h2dBp ▸
        range_inclusionUnitHom_quadratic_eq (by omega) h2dBp hε2d_gen ▸
          Subgroup.subset_closure (by simp))

/-- Complete fundamental unit system and full unit index $q(L_d^+) = 2$ for
$L_d^+ = \mathbb{Q}(\sqrt{2}, \sqrt{p_1 p_2})$ when $p_1 \equiv 3 \text{ or } 5 \pmod 8$ and
$p_2 \equiv 7 \pmod 8$. -/
theorem biquadraticSqrtTwo_eta_core {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₁8 : p₁ % 8 = 5 ∨ p₁ % 8 = 3) (hp₂8 : p₂ % 8 = 7) :
    let d : ℤ := (p₁ : ℤ) * p₂
    let Lp := biquadraticSqrtTwo d
    let F₂ := quadraticSubfield 2
    let Fd := quadraticSubfield d
    let F2d := quadraticSubfield (2 * d)
    let h2Bp := quadraticSubfield_two_le_biquadraticSqrtTwo d
    let hdBp := quadraticSubfield_self_le_biquadraticSqrtTwo d
    let h2dBp := quadraticSubfield_two_mul_le_biquadraticSqrtTwo d
    ∃ (ε₂ : (𝓞 F₂)ˣ) (εd : (𝓞 Fd)ˣ) (ε2d : (𝓞 F2d)ˣ) (η : (𝓞 Lp)ˣ),
      ((ε₂ : F₂) : ℂ) = 1 + ((Real.sqrt 2 : ℝ) : ℂ) ∧
      Subgroup.closure {ε₂} ⊔ NumberField.Units.torsion F₂ = ⊤ ∧
      1 < ((εd : Fd) : ℂ).re ∧ Subgroup.closure {εd} ⊔ NumberField.Units.torsion Fd = ⊤ ∧
      1 < ((ε2d : F2d) : ℂ).re ∧ Subgroup.closure {ε2d} ⊔ NumberField.Units.torsion F2d = ⊤ ∧
      η ^ 2 = inclusionUnitHom hdBp εd * inclusionUnitHom h2dBp ε2d ∧
      1 < ((η : Lp) : ℂ).re ∧
      (∀ (ζ : NumberField.Units.torsion Lp) (a b c : ℤ),
        (ζ : (𝓞 Lp)ˣ) * (inclusionUnitHom h2Bp ε₂) ^ a * (inclusionUnitHom hdBp εd) ^ b *
          η ^ c = 1 → a = 0 ∧ b = 0 ∧ c = 0) ∧
      Subgroup.closure {inclusionUnitHom h2Bp ε₂, inclusionUnitHom hdBp εd, η} ⊔
        NumberField.Units.torsion Lp = ⊤ ∧
      TauCeti.Multiquadratic.fullUnitIndex Lp = 2 := by
  classical
  obtain ⟨_, hodd, hsf, hsf_2d, hp₁2, hp₂2, _⟩ := quadraticSubfield_pair_props hp₁ hp₂ hp₁8 hp₂8
  let d : ℤ := (p₁ : ℤ) * p₂; let Lp := biquadraticSqrtTwo d
  let h2Bp := quadraticSubfield_two_le_biquadraticSqrtTwo d
  let hdBp := quadraticSubfield_self_le_biquadraticSqrtTwo d
  let h2dBp := quadraticSubfield_two_mul_le_biquadraticSqrtTwo d
  obtain ⟨ε₂, hε₂C, hε₂_gen, hε₂_norm⟩ := sqrt2_fundUnit_eq
  obtain ⟨εd, hεd_gen, hεd_gt⟩ := exists_fundUnit_gt_one (m := d) (by omega) hsf
  obtain ⟨ε2d, hε2d_gen, hε2d_gt⟩ := exists_fundUnit_gt_one (m := 2 * d) (by omega) hsf_2d
  obtain ⟨hεd_norm, s_d, hs_d_cases, hsq_d⟩ :=
    fundUnit_norm_and_square_class_of_mod_eight hp₁ hp₂ hp₁8 hp₂8 (m := d) (by omega) hsf
      (dvd_mul_right _ _) (dvd_mul_left _ _) ⟨2, by ring⟩ hεd_gen hεd_gt
  obtain ⟨hε2d_norm, s_2d, hs_2d_cases, hsq_2d⟩ :=
    fundUnit_norm_and_square_class_of_mod_eight hp₁ hp₂ hp₁8 hp₂8 (m := 2 * d) (by omega) hsf_2d
      ⟨2 * p₂, by ring⟩ ⟨2 * p₁, by ring⟩ ⟨1, by ring⟩ hε2d_gen hε2d_gt
  let u₂ := inclusionUnitHom h2Bp ε₂; let ud := inclusionUnitHom hdBp εd
  let u2d := inclusionUnitHom h2dBp ε2d
  obtain ⟨τd, ⟨hτd_u₂, hτd_ud⟩, hindep⟩ := biquadraticSqrtTwo_aut_flip_and_indep (by omega) hodd
    hsf hε₂C hε₂_norm hεd_gt hεd_norm hε2d_gt hε2d_norm
  let r2L : Lp := ⟨((Real.sqrt 2 : ℝ) : ℂ), subset_adjoin ℚ _ (by simp)⟩
  let rdL : Lp := ⟨csqrtInt d, subset_adjoin ℚ _ (by simp)⟩
  have hr2_sq : r2L * r2L = (2 : Lp) := Subtype.ext (by
    change ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = (2 : ℂ)
    rw [← sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num)
  have hrd_sq : rdL * rdL = (d : Lp) := Subtype.ext (by
    change csqrtInt d * csqrtInt d = (d : ℂ); rw [← sq, csqrtInt_sq])
  have hp₁_ne0 : ((p₁ : ℤ) : Lp) ≠ 0 := by exact_mod_cast hp₁.ne_zero
  have hp₁_sq_map : ∀ {m : ℤ} (hm : quadraticSubfield m ≤ Lp) (ε : (𝓞 (quadraticSubfield m))ˣ)
      (s : ℤ) (_hs : s = p₁ ∨ s = p₂ ∨ s = 2 * p₁ ∨ s = 2 * p₂),
      IsSquare ((s : quadraticSubfield m) * (ε : quadraticSubfield m)) →
      IsSquare (((p₁ : ℤ) : Lp) * ((inclusionUnitHom hm ε : (𝓞 Lp)ˣ) : Lp)) := by
    intro m hm ε s hs hsq
    have hs_L : IsSquare ((s : Lp) * ((inclusionUnitHom hm ε : (𝓞 Lp)ˣ) : Lp)) := by
      obtain ⟨w, hw⟩ := hsq; refine ⟨inclusion hm w, ?_⟩
      rw [← map_mul, ← hw, map_mul, map_intCast]; rfl
    rcases hs with rfl | rfl | rfl | rfl
    · exact hs_L
    · exact isSquare_mul_of_isSquare_mul (by exact_mod_cast hp₂.ne_zero) hs_L
        ⟨rdL, by simpa [d, mul_comm] using hrd_sq.symm⟩
    · exact isSquare_mul_of_isSquare_mul (by exact_mod_cast (show 2 * p₁ ≠ 0 by omega)) hs_L
        ⟨r2L * ((p₁ : ℤ) : Lp), by rw [show ((2 * p₁ : ℤ) : Lp) * ((p₁ : ℤ) : Lp) =
          (r2L * r2L) * ((p₁ : ℤ) : Lp) * ((p₁ : ℤ) : Lp) by rw [hr2_sq]; push_cast; ring]; ring⟩
    · exact isSquare_mul_of_isSquare_mul (by exact_mod_cast (show 2 * p₂ ≠ 0 by omega)) hs_L
        ⟨r2L * rdL, by rw [show ((2 * p₂ : ℤ) : Lp) * ((p₁ : ℤ) : Lp) =
          (r2L * r2L) * (rdL * rdL) by rw [hr2_sq, hrd_sq]; simp only [d]; push_cast; ring]; ring⟩
  have hsq_p1_ud := hp₁_sq_map hdBp εd s_d hs_d_cases hsq_d
  have hsq_p1_u2d := hp₁_sq_map h2dBp ε2d s_2d hs_2d_cases hsq_2d
  obtain ⟨η₀, hη₀⟩ := (isSquare_coe_iff_isSquare (ud * u2d)).mp (by
    rw [NumberField.Units.coe_mul]
    exact isSquare_mul_of_isSquare_mul hp₁_ne0 hsq_p1_u2d (by simpa [mul_comm] using hsq_p1_ud))
  let φ := realAdjoinReHom (hreal_biq (by omega : 0 ≤ d))
  have hη₀_ne0 : φ (η₀ : Lp) ≠ 0 := fun h0 ↦ NumberField.Units.coe_ne_zero η₀
    (realAdjoinReHom_injective (hreal_biq (by omega)) (h0.trans (map_zero _).symm))
  let η : (𝓞 Lp)ˣ := if 0 < φ (η₀ : Lp) then η₀ else -η₀
  have hη_sq : η ^ 2 = ud * u2d := by dsimp only [η]; split_ifs <;> simp [pow_two, hη₀]
  have hη_gt : 1 < φ (η : Lp) := by
    have hpos : 0 < φ (η : Lp) := by
      dsimp only [η]; split_ifs with h
      · exact h
      · rw [show ((-η₀ : (𝓞 Lp)ˣ) : Lp) = -(η₀ : Lp) by simp, map_neg]
        exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hη₀_ne0)
    have hre_sq : φ (η : Lp) ^ 2 = φ (ud : Lp) * φ (u2d : Lp) := by
      simpa [map_pow, map_mul] using congrArg (fun x : (𝓞 Lp)ˣ ↦ φ (x : Lp)) hη_sq
    nlinarith [show 1 < φ (ud : Lp) by simpa [φ, ud] using hεd_gt,
      show 1 < φ (u2d : Lp) by simpa [φ, u2d] using hε2d_gt]
  have hp₁_not_sq : ¬ IsSquare ((p₁ : ℤ) : Lp) :=
    biquadraticSqrtTwo_not_isSquare_prime hp₁ hp₂ hp₁2 hp₂2 hodd hsf (by omega)
  have hud_not_sq : ¬ IsSquare ud := fun ⟨s, hs⟩ ↦ hp₁_not_sq <| by
    simpa using isSquare_mul_of_isSquare_mul (a := (ud : Lp)) (b := ((p₁ : ℤ) : Lp)) (x := 1)
      (NumberField.Units.coe_ne_zero ud) ⟨(s : Lp), by rw [mul_one, hs]; simp⟩
      (by simpa [mul_comm] using hsq_p1_ud)
  have hreal_not_sq_neg_one : ∀ x : Lp, x ^ 2 ≠ -1 := fun x hx ↦ by
    have hre := congrArg φ hx; rw [map_pow, map_neg, map_one] at hre; nlinarith [sq_nonneg (φ x)]
  have hmul_u₂ : (u₂ : Lp) * (((u₂⁻¹ : (𝓞 Lp)ˣ) : Lp)) = 1 := by
    rw [← NumberField.Units.coe_mul, mul_inv_cancel, NumberField.Units.coe_one]
  have hu₂_not_sq : ¬ IsSquare u₂ := fun ⟨s, hs⟩ ↦
    hreal_not_sq_neg_one ((s : Lp) * τd (s : Lp)) <| by
      have hsL : (s : Lp) ^ 2 = (u₂ : Lp) := by rw [← NumberField.Units.coe_pow, pow_two, ← hs]
      rw [mul_pow, hsL, ← map_pow τd, hsL, hτd_u₂, mul_neg, hmul_u₂]
  have hu2d_not_sq : ¬ IsSquare (u₂ * ud) := fun ⟨s, hs⟩ ↦
    hreal_not_sq_neg_one ((s : Lp) * τd (s : Lp) / (ud : Lp)) <| by
      have hsL : (s : Lp) ^ 2 = (u₂ : Lp) * (ud : Lp) := by
        rw [← NumberField.Units.coe_pow, pow_two, ← hs, NumberField.Units.coe_mul]
      have hud0 : (ud : Lp) ≠ 0 := NumberField.Units.coe_ne_zero ud
      rw [div_pow, mul_pow, hsL, ← map_pow τd, hsL, map_mul, hτd_u₂, hτd_ud]
      calc ((u₂ : Lp) * (ud : Lp) * (-((u₂⁻¹ : (𝓞 Lp)ˣ) : Lp) * (ud : Lp))) / (ud : Lp) ^ 2
          = ((u₂ : Lp) * -((u₂⁻¹ : (𝓞 Lp)ˣ) : Lp)) * (ud : Lp) ^ 2 / (ud : Lp) ^ 2 := by ring
        _ = -1 := by rw [mul_neg, hmul_u₂]; field_simp [hud0]
  have hsub_eq :=
    subfieldUnitSubgroup_biquadraticSqrtTwo_eq (by omega) hodd hsf hε₂_gen hεd_gen hε2d_gen
  have hre_zpow_pos : ∀ (w : (𝓞 Lp)ˣ) (k : ℤ), 0 < φ (w : Lp) →
      0 < φ (((w ^ k : (𝓞 Lp)ˣ) : Lp)) := fun w k hw ↦ by
    rw [NumberField.Units.coe_zpow, map_zpow₀]; exact zpow_pos hw k
  have hsplit : ∀ u : (𝓞 Lp)ˣ,
      ∃ (σ : (𝓞 Lp)ˣ) (a b c : ℤ), (σ = 1 ∨ σ = -1) ∧ u = σ * u₂ ^ a * ud ^ b * η ^ c := by
    intro u; obtain ⟨_, hfinL, hexpL, _⟩ := biquadraticSqrtTwo_props hodd hsf (by omega)
    have hu2 : u ^ 2 ∈ Subgroup.closure {-1, u₂, ud, u2d} := by
      rw [← hsub_eq]
      simpa using TauCeti.Multiquadratic.pow_mem_subfieldUnitSubgroup hexpL (n := 2) (by decide)
        hfinL u
    obtain ⟨δ, a, b, c, hrepr⟩ := mem_closure_four_repr hu2
    have hpos : ((-1 : (𝓞 Lp)ˣ) ^ δ) = 1 := by
      have hu2_pos : 0 < φ ((u ^ 2 : (𝓞 Lp)ˣ) : Lp) := by
        rw [NumberField.Units.coe_pow, map_pow]
        exact sq_pos_of_ne_zero fun h0 ↦ NumberField.Units.coe_ne_zero u
          (realAdjoinReHom_injective (hreal_biq (by omega)) (h0.trans (map_zero _).symm))
      rcases Int.even_or_odd δ with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [← two_mul, zpow_mul]; simp
      · exfalso
        have hu₂_p : 0 < φ (u₂ : Lp) := by
          rw [realAdjoinReHom_apply]
          rw [show ((u₂ : Lp) : ℂ) = 1 + ((Real.sqrt 2 : ℝ) : ℂ) from hε₂C,
            Complex.add_re, Complex.one_re, Complex.ofReal_re]; linarith [Real.one_lt_sqrt_two]
        have hprod_pos : 0 < φ ((u₂ ^ a * ud ^ b * u2d ^ c : (𝓞 Lp)ˣ) : Lp) := by
          rw [NumberField.Units.coe_mul, NumberField.Units.coe_mul, map_mul, map_mul]
          exact mul_pos (mul_pos (hre_zpow_pos u₂ a hu₂_p)
            (hre_zpow_pos ud b (by
              have h1 : 1 < φ (ud : Lp) := by simpa [φ, ud] using hεd_gt
              linarith)))
            (hre_zpow_pos u2d c (by
              have h1 : 1 < φ (u2d : Lp) := by simpa [φ, u2d] using hε2d_gt
              linarith))
        have heq : (-1 : (𝓞 Lp)ˣ) ^ (2 * k + 1) * u₂ ^ a * ud ^ b * u2d ^ c =
            (-1) * (u₂ ^ a * ud ^ b * u2d ^ c) := by rw [zpow_add, zpow_mul]; simp [mul_assoc]
        rw [hrepr, heq, NumberField.Units.coe_mul, NumberField.Units.coe_neg_one, neg_one_mul,
          map_neg] at hu2_pos; linarith
    rw [hpos, one_mul, commGroup_sq_subst hη_sq a b c] at hrepr
    let a' := a / 2; let r₁ := a % 2; let b' := (b - c) / 2; let r₂ := (b - c) % 2
    let v : (𝓞 Lp)ˣ := u * (u₂ ^ a' * ud ^ b' * η ^ c)⁻¹
    have hv_sq : v ^ 2 = u₂ ^ r₁ * ud ^ r₂ := by
      dsimp only [v]
      have ha : a = 2 * a' + r₁ := by omega
      have hb : b - c = 2 * b' + r₂ := by omega
      have hLHS : (u * (u₂ ^ a' * ud ^ b' * η ^ c)⁻¹) ^ 2 =
          u ^ 2 * (u₂ ^ (2 * a') * ud ^ (2 * b') * η ^ (2 * c))⁻¹ := by
        have hsq2 : ∀ g : (𝓞 Lp)ˣ, ∀ n : ℤ, (g ^ n) ^ (2 : ℕ) = g ^ (2 * n) := fun g n ↦ by
          rw [← zpow_natCast, ← zpow_mul, mul_comm]; rfl
        rw [mul_pow, inv_pow, mul_pow, mul_pow, hsq2, hsq2, hsq2]
      rw [hLHS, hrepr, ha, hb]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv, ofMul_zpow, add_zsmul]; abel
    have hr_zero : r₁ = 0 ∧ r₂ = 0 := by
      rcases Int.emod_two_eq_zero_or_one a with h1 | h1 <;>
        rcases Int.emod_two_eq_zero_or_one (b - c) with h2 | h2
      · exact ⟨h1, h2⟩
      · exact absurd ⟨v, by simpa [r₁, r₂, h1, h2, pow_two] using hv_sq.symm⟩ hud_not_sq
      · exact absurd ⟨v, by simpa [r₁, r₂, h1, h2, pow_two] using hv_sq.symm⟩ hu₂_not_sq
      · exact absurd ⟨v, by simpa [r₁, r₂, h1, h2, pow_two] using hv_sq.symm⟩ hu2d_not_sq
    rw [hr_zero.1, hr_zero.2, zpow_zero, zpow_zero, mul_one] at hv_sq
    have hvO : (v : 𝓞 Lp) ^ 2 = 1 := by
      simpa [pow_two] using congrArg (fun x : (𝓞 Lp)ˣ ↦ (x : 𝓞 Lp)) hv_sq
    have hv_cases : v = 1 ∨ v = -1 := by
      rcases sq_eq_one_iff.mp hvO with h1 | hm1 <;> [left; right] <;> exact Units.ext ‹_›
    exact ⟨v, a', b', c, hv_cases, by dsimp only [v]; group⟩
  have hgen_L : Subgroup.closure {u₂, ud, η} ⊔ NumberField.Units.torsion Lp = ⊤ ∧
      (∀ u : (𝓞 Lp)ˣ, u ∈ TauCeti.Multiquadratic.subfieldUnitSubgroup Lp ∨
        u * η⁻¹ ∈ TauCeti.Multiquadratic.subfieldUnitSubgroup Lp) := by
    have hpow_sub : ∀ {x : (𝓞 Lp)ˣ}, x ∈ ({-1, u₂, ud, u2d} : Set (𝓞 Lp)ˣ) → ∀ k : ℤ,
        x ^ k ∈ Subgroup.closure ({-1, u₂, ud, u2d} : Set (𝓞 Lp)ˣ) := fun hx k ↦
      Subgroup.zpow_mem _ (Subgroup.subset_closure hx) k
    have hη2_sub : η ^ (2 : ℤ) ∈ Subgroup.closure ({-1, u₂, ud, u2d} : Set (𝓞 Lp)ˣ) := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, hη_sq]
      exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp))
    refine ⟨eq_top_iff.mpr fun u _ ↦ ?_, fun u ↦ ?_⟩
    · obtain ⟨σ, a, b, c, hσ, rfl⟩ := hsplit u
      have hσ_mem : σ ∈ NumberField.Units.torsion Lp :=
        isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, by rcases hσ with rfl | rfl <;> simp⟩
      have hmem1 : u₂ ^ a * ud ^ b * η ^ c ∈ Subgroup.closure {u₂, ud, η} :=
        Subgroup.mul_mem _ (Subgroup.mul_mem _
          (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) _)
          (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) _))
          (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) _)
      rw [show σ * u₂ ^ a * ud ^ b * η ^ c = σ * (u₂ ^ a * ud ^ b * η ^ c) by group]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_right hσ_mem) (Subgroup.mem_sup_left hmem1)
    · obtain ⟨σ, a, b, c, hσ, rfl⟩ := hsplit u
      have hσ_sub : σ ∈ Subgroup.closure ({-1, u₂, ud, u2d} : Set (𝓞 Lp)ˣ) := by
        rcases hσ with rfl | rfl <;> [exact one_mem _; exact Subgroup.subset_closure (by simp)]
      rcases Int.even_or_odd c with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · left; rw [hsub_eq, ← two_mul, zpow_mul]
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hσ_sub
          (hpow_sub (by simp) a)) (hpow_sub (by simp) b)) (Subgroup.zpow_mem _ hη2_sub k)
      · right; rw [hsub_eq, zpow_add, zpow_one, mul_assoc (σ * u₂ ^ a * ud ^ b),
          mul_inv_cancel_right, zpow_mul]
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hσ_sub
          (hpow_sub (by simp) a)) (hpow_sub (by simp) b)) (Subgroup.zpow_mem _ hη2_sub k)
  have hη_notMem : η ∉ TauCeti.Multiquadratic.subfieldUnitSubgroup Lp := fun hmem ↦ by
    obtain ⟨δ, a, b, c, hη_repr⟩ := mem_closure_four_repr (hsub_eq ▸ hmem)
    have hm1_sq : ((-1 : (𝓞 Lp)ˣ) ^ δ) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; simp
    have hsq_eq : ud * u2d = u₂ ^ (2 * a) * ud ^ (2 * b) * u2d ^ (2 * c) := by
      have h1 := congrArg (· ^ (2 : ℕ)) hη_repr
      rw [hη_sq, prod4_torsion_pow_nat _ u₂ ud u2d a b c 2 hm1_sq] at h1
      simpa [Nat.cast_ofNat] using h1
    have hrel1 : (1 : (𝓞 Lp)ˣ) * u₂ ^ (2 * a) * ud ^ (2 * b - 1) * u2d ^ (2 * c - 1) = 1 := by
      rw [one_mul, zpow_sub_one, zpow_sub_one]
      calc u₂ ^ (2 * a) * (ud ^ (2 * b) * ud⁻¹) * (u2d ^ (2 * c) * u2d⁻¹) =
            (u₂ ^ (2 * a) * ud ^ (2 * b) * u2d ^ (2 * c)) * (ud⁻¹ * u2d⁻¹) := by ac_rfl
        _ = (ud * u2d) * (ud * u2d)⁻¹ := by rw [← hsq_eq, mul_inv_rev, mul_comm u2d⁻¹]
        _ = 1 := mul_inv_cancel _
    have h2b := (hindep ⟨1, one_mem _⟩ (2 * a) (2 * b - 1) (2 * c - 1) hrel1).2.1; omega
  have hq_idx : TauCeti.Multiquadratic.fullUnitIndex Lp = 2 := by
    rw [TauCeti.Multiquadratic.fullUnitIndex_def]
    exact index_eq_two_of_coset_cover hη_notMem hgen_L.2
  have hindep_eta : ∀ (ζ : NumberField.Units.torsion Lp) (a b c : ℤ),
      (ζ : (𝓞 Lp)ˣ) * u₂ ^ a * ud ^ b * η ^ c = 1 → a = 0 ∧ b = 0 ∧ c = 0 := by
    intro ζ a b c hrel
    have : IsTotallyReal Lp := isTotallyReal_biquadraticSqrtTwo (by omega)
    have hζ_sq : (ζ : (𝓞 Lp)ˣ) ^ 2 = 1 := by
      rcases isTotallyReal_torsion_cases ζ.2 with h | h <;> simp [h]
    have hc2 : (η ^ c) ^ 2 = ud ^ c * u2d ^ c := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hη_sq, mul_zpow]
    have hsq := congrArg (· ^ (2 : ℕ)) hrel
    simp only [mul_pow, hζ_sq, one_mul, one_pow, hc2] at hsq
    rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul, mul_comm a, mul_comm b] at hsq
    have hrel2 : (1 : (𝓞 Lp)ˣ) * u₂ ^ (2 * a) * ud ^ (2 * b + c) * u2d ^ c = 1 := by
      rw [one_mul, zpow_add]
      calc u₂ ^ (2 * a) * (ud ^ (2 * b) * ud ^ c) * u2d ^ c =
            u₂ ^ (2 * a) * ud ^ (2 * b) * (ud ^ c * u2d ^ c) := by ac_rfl
        _ = 1 := hsq
    obtain ⟨ha0, hbc0, hc0⟩ := hindep ⟨1, one_mem _⟩ (2 * a) (2 * b + c) c hrel2
    exact ⟨by omega, by omega, hc0⟩
  exact ⟨ε₂, εd, ε2d, η, hε₂C, hε₂_gen, hεd_gt, hεd_gen, hε2d_gt, hε2d_gen, hη_sq,
    by simpa [φ] using hη_gt, hindep_eta, hgen_L.1, hq_idx⟩

/-- For primes $p \equiv 5 \pmod 8$ and $q \equiv 7 \pmod 8$,
$q(\mathbb{Q}(\sqrt{2}, \sqrt{pq})) = 2$. -/
theorem fullUnitIndex_biquadraticSqrtTwo_of_mod_eight_five_seven {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hp8 : p % 8 = 5) (hq8 : q % 8 = 7) :
    TauCeti.Multiquadratic.fullUnitIndex (biquadraticSqrtTwo ((p : ℤ) * q)) = 2 :=
  (biquadraticSqrtTwo_eta_core hp hq (.inl hp8)
    hq8).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2

/-- For primes $q_1 \equiv 3 \pmod 8$ and $q_2 \equiv 7 \pmod 8$,
$q(\mathbb{Q}(\sqrt{2}, \sqrt{q_1 q_2})) = 2$. -/
theorem fullUnitIndex_biquadraticSqrtTwo_of_mod_eight_three_seven {q₁ q₂ : ℕ} (hq₁ : q₁.Prime)
    (hq₂ : q₂.Prime) (hq₁8 : q₁ % 8 = 3) (hq₂8 : q₂ % 8 = 7) :
    TauCeti.Multiquadratic.fullUnitIndex (biquadraticSqrtTwo ((q₁ : ℤ) * q₂)) = 2 :=
  (biquadraticSqrtTwo_eta_core hq₁ hq₂ (.inr hq₁8)
    hq₂8).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2

/-- Norm descent from `biquadraticSqrtTwo d` down to `quadraticSubfield d`: if
$c_0^2 \sqrt{2} \in \mathcal{O}_{L_d^+}^\times$, taking relative norm down to $\mathbb{Q}(\sqrt{d})$
yields $u \in \mathcal{O}_{\mathbb{Q}(\sqrt{d})}^\times$ with $u = -2 c_1^2$. -/
theorem norm_biquadraticSqrtTwo_sq_mul_sqrt2 {d : ℤ} (hd : 1 < d) (hodd : Odd d)
    (hsf : Squarefree d) (c₀ : biquadraticSqrtTwo d)
    (hx0_int : IsIntegral ℤ (c₀ ^ 2 *
      (⟨((Real.sqrt 2 : ℝ) : ℂ), IntermediateField.subset_adjoin ℚ _ (by simp)⟩ :
        biquadraticSqrtTwo d)))
    (hx0_inv_int : IsIntegral ℤ (c₀ ^ 2 *
      (⟨((Real.sqrt 2 : ℝ) : ℂ), IntermediateField.subset_adjoin ℚ _ (by simp)⟩ :
        biquadraticSqrtTwo d))⁻¹)
    (hx0_ne : c₀ ^ 2 *
      (⟨((Real.sqrt 2 : ℝ) : ℂ), IntermediateField.subset_adjoin ℚ _ (by simp)⟩ :
        biquadraticSqrtTwo d) ≠ 0) :
    ∃ (uFd : (𝓞 (quadraticSubfield d))ˣ) (c₁ : quadraticSubfield d),
      c₁ ≠ 0 ∧ (uFd : quadraticSubfield d) = -2 * c₁ ^ 2 := by
  let Lp := biquadraticSqrtTwo d; let Fd := quadraticSubfield d
  let hdBp := quadraticSubfield_self_le_biquadraticSqrtTwo d
  let h2Bp := quadraticSubfield_two_le_biquadraticSqrtTwo d; let Fdp := liftRatIF hdBp
  let r2Lp : Lp := ⟨((Real.sqrt 2 : ℝ) : ℂ), IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  have hd2 : (d : ℤ) ≠ 2 := by obtain ⟨k, hk⟩ := hodd; omega
  obtain ⟨τd, hτd_ne, hτd_r2_raw⟩ := exists_aut_biquadraticSqrtTwo_flip hodd hsf (by omega)
    (by omega) hsf hdBp (by decide) Int.prime_two.squarefree h2Bp hd2
  have hτd_r2 : τd r2Lp = -r2Lp := by
    have hr2_eq : (⟨csqrtInt 2, h2Bp (IntermediateField.subset_adjoin ℚ _ (by simp))⟩ : Lp) =
        r2Lp := Subtype.ext (by
      change csqrtInt 2 = ((Real.sqrt 2 : ℝ) : ℂ); rw [csqrtInt_of_nonneg (by decide)]; norm_num)
    simpa only [hr2_eq] using hτd_r2_raw
  let _ : IsScalarTower ℤ Fdp Lp := IsScalarTower.of_algebraMap_eq fun n ↦ by
    rw [IsScalarTower.algebraMap_apply ℤ ℚ Fdp, IsScalarTower.algebraMap_apply ℤ ℚ Lp,
      ← IsScalarTower.algebraMap_apply ℚ Fdp Lp]
  have hFdp_Lp : Module.finrank Fdp Lp = 2 := finrank_eq_two_of_finrank_mul <| by
    rw [(liftRatIFEquiv hdBp).toLinearEquiv.finrank_eq.trans
      (quadraticSubfield_finrank_and_discr hsf (by omega)).1,
      (biquadraticSqrtTwo_props hodd hsf (by omega)).2.1]
  have _ : Algebra.IsQuadraticExtension Fdp Lp := ⟨hFdp_Lp⟩
  have hr2Lp_sq : r2Lp ^ 2 = algebraMap Fdp Lp 2 := Subtype.ext (by
    change (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num)
  have hr2Lp_norm : Algebra.norm Fdp r2Lp = -2 := (algebraMap Fdp Lp).injective (by
    rw [Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul Fdp Lp hτd_ne r2Lp, hτd_r2, mul_neg,
      ← sq, hr2Lp_sq, map_neg, map_ofNat])
  let uFdp : (𝓞 Fdp)ˣ := Units.mkOfMulEqOne ⟨_, Algebra.isIntegral_norm Fdp hx0_int⟩
    ⟨_, Algebra.isIntegral_norm Fdp hx0_inv_int⟩ (RingOfIntegers.ext (by
      change Algebra.norm Fdp (c₀ ^ 2 * r2Lp) * Algebra.norm Fdp ((c₀ ^ 2 * r2Lp)⁻¹) = 1
      rw [← map_mul, mul_inv_cancel₀ hx0_ne, map_one]))
  let uFd : (𝓞 Fd)ˣ :=
    Units.map (RingOfIntegers.mapRingEquiv (liftRatIFEquiv hdBp).toRingEquiv).toMonoidHom uFdp
  refine ⟨uFd, liftRatIFEquiv hdBp (Algebra.norm Fdp c₀), fun h0 ↦ hx0_ne ?_, ?_⟩
  · have hn0 : Algebra.norm Fdp c₀ = 0 :=
      (liftRatIFEquiv hdBp).injective (h0.trans (map_zero _).symm)
    have hc0 : c₀ = 0 := by
      by_contra hc_ne
      have h0' : algebraMap Fdp Lp (Algebra.norm Fdp c₀) = 0 := by rw [hn0, map_zero]
      rw [Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul Fdp Lp hτd_ne c₀,
        mul_eq_zero] at h0'
      rcases h0' with h | h; exacts [hc_ne h, hc_ne (τd.injective (h.trans (map_zero _).symm))]
    rw [hc0, zero_pow two_ne_zero, zero_mul]
  · have huFd_eq : (uFd : Fd) = liftRatIFEquiv hdBp (uFdp : Fdp) := by
      change ((Units.map (RingOfIntegers.mapRingEquiv
        (liftRatIFEquiv hdBp).toRingEquiv).toMonoidHom uFdp : 𝓞 Fd) : Fd) = _
      exact RingOfIntegers.mapRingEquiv_apply (liftRatIFEquiv hdBp).toRingEquiv (uFdp : 𝓞 Fdp)
    have h1 := congrArg (liftRatIFEquiv hdBp)
      (show (uFdp : Fdp) = -2 * (Algebra.norm Fdp c₀) ^ 2 by
        change Algebra.norm Fdp (c₀ ^ 2 * r2Lp) = _
        rw [map_mul, map_pow, hr2Lp_norm]; ring)
    rw [huFd_eq]; simpa [map_mul, map_neg, map_ofNat, map_pow] using h1

/-- No unit of $\mathbb{Q}(\sqrt{p_1 p_2})$ has the form $-2 c_1^2$ when $p_1 \equiv 3, 5 \pmod 8$
and $p_2 \equiv 7 \pmod 8$. -/
theorem not_exists_unit_eq_neg_two_mul_sq_of_mod_eight {p₁ p₂ : ℕ} (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) (hp₁8 : p₁ % 8 = 5 ∨ p₁ % 8 = 3) (hp₂8 : p₂ % 8 = 7)
    {εd : (𝓞 (quadraticSubfield ((p₁ : ℤ) * p₂)))ˣ}
    (hεd_gen : Subgroup.closure {εd} ⊔
      NumberField.Units.torsion (quadraticSubfield ((p₁ : ℤ) * p₂)) = ⊤)
    (hεd_gt : 1 < ((εd : quadraticSubfield ((p₁ : ℤ) * p₂)) : ℂ).re)
    {s₁ : ℤ} (hs₁_cases : s₁ = p₁ ∨ s₁ = p₂ ∨ s₁ = 2 * p₁ ∨ s₁ = 2 * p₂)
    (hsq_s₁ : IsSquare ((s₁ : quadraticSubfield ((p₁ : ℤ) * p₂)) *
      (εd : quadraticSubfield ((p₁ : ℤ) * p₂))))
    (uFd : (𝓞 (quadraticSubfield ((p₁ : ℤ) * p₂)))ˣ)
    (c₁ : quadraticSubfield ((p₁ : ℤ) * p₂)) (hc₁_ne0 : c₁ ≠ 0)
    (huFd_eq : (uFd : quadraticSubfield ((p₁ : ℤ) * p₂)) = -2 * c₁ ^ 2) : False := by
  obtain ⟨_, _, hsf, _, hp₁2, hp₂2, _⟩ := quadraticSubfield_pair_props hp₁ hp₂ hp₁8 hp₂8
  let d : ℤ := (p₁ : ℤ) * p₂; let Fd := quadraticSubfield d
  let φ := realAdjoinReHom (hreal_quad (by omega : 0 ≤ d))
  have hc₁_re : φ c₁ ≠ 0 := realAdjoinReHom_ne_zero (hreal_quad (by omega)) hc₁_ne0
  have huFd_neg : φ (uFd : Fd) < 0 := by
    rw [huFd_eq, map_mul, map_neg, map_ofNat, map_pow]; nlinarith [sq_pos_of_ne_zero hc₁_re]
  have : IsTotallyReal Fd := isTotallyReal_quadraticSubfield (by omega)
  obtain ⟨a, ha, ζ, hζ, huFd_mem⟩ := Subgroup.mem_sup.mp (hεd_gen.symm ▸ Subgroup.mem_top uFd)
  obtain ⟨t, rfl⟩ := Subgroup.mem_closure_singleton.mp ha
  have hpos_pow : 0 < φ (((εd ^ t : (𝓞 Fd)ˣ) : Fd)) := by
    rw [NumberField.Units.coe_zpow, map_zpow₀]
    exact zpow_pos (by simpa [φ] using lt_trans zero_lt_one hεd_gt) t
  have hζ_m1 : ζ = -1 := by
    rcases isTotallyReal_torsion_cases hζ with rfl | rfl
    · exfalso; have hφ := congrArg (fun x : (𝓞 Fd)ˣ ↦ φ (x : Fd)) huFd_mem
      rw [mul_one] at hφ; linarith
    · rfl
  have hpos_eq : ((εd : Fd) ^ t) = 2 * c₁ ^ 2 := by
    have h1 := congrArg (fun x : (𝓞 Fd)ˣ ↦ (x : Fd)) huFd_mem
    rw [hζ_m1, mul_neg_one, neg_eq_neg_one_mul, NumberField.Units.coe_mul,
      NumberField.Units.coe_neg_one, neg_one_mul, NumberField.Units.coe_zpow] at h1
    rw [huFd_eq, neg_mul] at h1; exact neg_inj.mp h1
  rcases Int.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2_sq : IsSquare ((2 : ℤ) : Fd) := by
      refine ⟨(εd : Fd) ^ k / c₁, ?_⟩
      have h2k : (εd : Fd) ^ (k + k) = ((εd : Fd) ^ k) ^ 2 := by
        rw [← two_mul, show (2 : ℤ) * k = k * ((2 : ℕ) : ℤ) by ring, zpow_mul, zpow_natCast]
      field_simp [hc₁_ne0]; push_cast; rw [← hpos_eq, h2k]
    rcases isSquare_intCast_in_quadraticSubfield_imp (by omega) hsf Int.prime_two.squarefree h2_sq
      with h1 | h2 <;> omega
  · have h2ε_sq : IsSquare ((2 : Fd) * (εd : Fd)) := by
      refine ⟨(εd : Fd) ^ (k + 1) / c₁, ?_⟩
      have hpow : (εd : Fd) ^ (2 * k + 1) * (εd : Fd) = ((εd : Fd) ^ (k + 1)) ^ 2 := by
        rw [← zpow_add_one₀ (NumberField.Units.coe_ne_zero εd),
          show (2 * k + 1 + 1 : ℤ) = (k + 1) * ((2 : ℕ) : ℤ) by ring, zpow_mul, zpow_natCast]
      field_simp [hc₁_ne0]
      calc 2 * (εd : Fd) * c₁ ^ 2 = (2 * c₁ ^ 2) * (εd : Fd) := by ring
        _ = (εd : Fd) ^ (2 * k + 1) * (εd : Fd) := by rw [← hpos_eq]
        _ = ((εd : Fd) ^ (k + 1)) ^ 2 := hpow
    have hprod_sq : IsSquare (((2 * s₁ : ℤ) : Fd)) := by
      have h2s := isSquare_mul_of_isSquare_mul (NumberField.Units.coe_ne_zero εd)
        (by rw [mul_comm (εd : Fd)]; exact hsq_s₁) (by rw [mul_comm (εd : Fd)]; exact h2ε_sq)
      rwa [show (2 : Fd) * (s₁ : Fd) = ((2 * s₁ : ℤ) : Fd) by push_cast; rfl] at h2s
    have hsf_p : ∀ {p : ℕ}, p.Prime → Squarefree (p : ℤ) := fun hp ↦
      (Nat.prime_iff_prime_int.mp hp).squarefree
    have hsf_2p : ∀ {p : ℕ}, p.Prime → p ≠ 2 → Squarefree (2 * (p : ℤ)) := fun {p} hp hp2 ↦
      Int.squarefree_natCast.mpr (squarefree_mul_iff.mpr ⟨Nat.coprime_iff_isRelPrime.mp
        (Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2)), Nat.prime_two.squarefree, hp.squarefree⟩)
    have hdiv2 : ∀ {p : ℕ}, IsSquare (((2 * (2 * p) : ℤ) : Fd)) → IsSquare ((p : ℤ) : Fd) := by
      rintro p ⟨w, hw⟩; refine ⟨w / 2, ?_⟩
      calc ((p : ℤ) : Fd) = ((2 * (2 * p) : ℤ) : Fd) / 4 := by push_cast; ring
        _ = (w * w) / 4 := by rw [hw]
        _ = (w / 2) * (w / 2) := by ring
    have hp₁_gt2 : 3 ≤ p₁ := by rcases hp₁8 with h | h <;> omega
    have hp₂_gt6 : 7 ≤ p₂ := by omega
    rcases hs₁_cases with rfl | rfl | rfl | rfl
    · rcases isSquare_intCast_in_quadraticSubfield_imp (by omega) hsf (hsf_2p hp₁ hp₁2) hprod_sq
        with h1 | h2 <;> nlinarith [show d = (p₁ : ℤ) * p₂ from rfl]
    · rcases isSquare_intCast_in_quadraticSubfield_imp (by omega) hsf (hsf_2p hp₂ hp₂2) hprod_sq
        with h1 | h2 <;> nlinarith [show d = (p₁ : ℤ) * p₂ from rfl]
    · rcases isSquare_intCast_in_quadraticSubfield_imp (by omega) hsf (hsf_p hp₁) (hdiv2 hprod_sq)
        with h1 | h2 <;> nlinarith [show d = (p₁ : ℤ) * p₂ from rfl]
    · rcases isSquare_intCast_in_quadraticSubfield_imp (by omega) hsf (hsf_p hp₂) (hdiv2 hprod_sq)
        with h1 | h2 <;> nlinarith [show d = (p₁ : ℤ) * p₂ from rfl]

end Papers.arxiv_1905_01225
