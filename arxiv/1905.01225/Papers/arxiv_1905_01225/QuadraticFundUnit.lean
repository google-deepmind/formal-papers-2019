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
public import Papers.arxiv_1905_01225.RelativeKurodaQi

import PaperLib.NumberTheory.Multiquadratic.KurodaFormula.Basic
import PaperLib.NumberTheory.Multiquadratic.KurodaFormula.RealExamples
import PaperLib.NumberTheory.Multiquadratic.Signature
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Papers.arxiv_1905_01225.ClassNumberFormulas
import TauCeti.Algebra.Squarefree
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
import TauCeti.NumberTheory.NumberField.IntegralSqrt
import TauCeti.NumberTheory.NumberField.Quadratic.Radicand
import TauCeti.NumberTheory.NumberField.Quadratic.RingOfIntegers
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.NumberTheory.NumberField.Units.Dirichlet
import TauCeti.NumberTheory.NumberField.Units.Torsion
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt2.Units
import TauCeti.RingTheory.Norm.Quadratic
import TauCeti.RingTheory.RootsOfUnity.FourthAndSixth

/-!
# Quadratic Fundamental Units and Multiquadratic Subfield Inclusions

Formalizes the foundational subfield inclusions, unit-torsion identifications, coset-index
combinatorics, and real quadratic fundamental unit square-class characterizations needed for
Lemmas 5.11–5.12 of Azizi–Chems-Eddin–Zekhnini (`arXiv:1905.01225v4`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1905_01225.instIsGaloisBiquadraticSqrtTwo`,
  `Papers.arxiv_1905_01225.isTotallyReal_biquadraticSqrtTwo`,
  `Papers.arxiv_1905_01225.isTotallyReal_quadraticSubfield`,
  `Papers.arxiv_1905_01225.quadraticSubfield_two_le_biquadraticSqrtTwo`,
  `Papers.arxiv_1905_01225.quadraticSubfield_self_le_biquadraticSqrtTwo`,
  `Papers.arxiv_1905_01225.quadraticSubfield_two_mul_le_biquadraticSqrtTwo`,
  `Papers.arxiv_1905_01225.biquadraticSqrtTwo_le_triquadraticField`.
- `Papers.arxiv_1905_01225.biquadraticSqrtTwo_props`,
  `Papers.arxiv_1905_01225.torsionOrder_triquadraticField_eq_eight`,
  `Papers.arxiv_1905_01225.torsion_triquadraticField_eq_closure`.
- `Papers.arxiv_1905_01225.sqrt2_fundUnit_eq`,
  `Papers.arxiv_1905_01225.exists_fundUnit_gt_one`,
  `Papers.arxiv_1905_01225.fundUnit_norm_and_square_class_of_mod_eight`,
  `Papers.arxiv_1905_01225.isTotallyReal_torsion_cases`,
  `Papers.arxiv_1905_01225.finrank_eq_two_of_finrank_mul`.

## Source correspondence

- `main.tex` (`arXiv:1905.01225v4`):
  - Section 5.3, square-class unit computation in the proof of Lemma 5.11
    (, lines 800–814) and Lemma 5.12 (lines 823–825).
-/

public section

namespace Papers.arxiv_1905_01225

open IntermediateField Module NumberField NumberField.InfinitePlace NumberField.Units Polynomial
open scoped NumberField

/-! ### 1. Galois, totally real, inclusions, and torsion helpers -/

/-- $\mathbb{Q}(\sqrt{2}, \sqrt{m})$ is Galois over $\mathbb{Q}$ for every $m \in \mathbb{Z}$. -/
scoped instance instIsGaloisBiquadraticSqrtTwo (m : ℤ) : IsGalois ℚ (biquadraticSqrtTwo m) :=
  (adjoin_pair_galois_exp (x := ((Real.sqrt 2 : ℝ) : ℂ)) (y := csqrtInt m)
    (a := 2) (b := m) (by simp [← Complex.ofReal_pow]) (by simp [csqrtInt_sq])).1

private lemma adjoin_subset_real_im_zero {S : Set ℂ} (hS : ∀ z ∈ S, starRingEnd ℂ z = z)
    (x : IntermediateField.adjoin ℚ S) :
    starRingEnd ℂ (x : ℂ) = (x : ℂ) ∧ ((x : ℂ).re : ℂ) = (x : ℂ) := by
  let R : IntermediateField ℚ ℂ :=
    (RingHom.eqLocusField (starRingEnd ℂ) (RingHom.id ℂ)).toIntermediateField fun _ ↦ by simp
  have hc : starRingEnd ℂ (x : ℂ) = (x : ℂ) := (adjoin_le_iff.mpr hS : _ ≤ R) x.2
  exact ⟨hc, Complex.ext rfl (by simp [Complex.conj_eq_iff_im.mp hc])⟩

/-- Real part ring homomorphism on `IntermediateField.adjoin ℚ S` when `S ⊆ ℝ`. -/
noncomputable def realAdjoinReHom {S : Set ℂ} (hS : ∀ z ∈ S, starRingEnd ℂ z = z) :
    IntermediateField.adjoin ℚ S →+* ℝ where
  toFun x := (x : ℂ).re
  map_one' := by simp
  map_mul' x y := (congrArg Complex.re (show ((x * y : IntermediateField.adjoin ℚ S) : ℂ) =
    (((x : ℂ).re * (y : ℂ).re : ℝ) : ℂ) by
      rw [IntermediateField.coe_mul, Complex.ofReal_mul,
        (adjoin_subset_real_im_zero hS x).2, (adjoin_subset_real_im_zero hS y).2])).trans
    (Complex.ofReal_re _)
  map_zero' := by simp
  map_add' _ _ := by simp

/-- Evaluation of `realAdjoinReHom` as the real part. -/
@[simp] theorem realAdjoinReHom_apply {S : Set ℂ} (hS : ∀ z ∈ S, starRingEnd ℂ z = z)
    (x : IntermediateField.adjoin ℚ S) : realAdjoinReHom hS x = (x : ℂ).re := by
  rw [realAdjoinReHom]; rfl

/-- Injectivity of `realAdjoinReHom`. -/
theorem realAdjoinReHom_injective {S : Set ℂ} (hS : ∀ z ∈ S, starRingEnd ℂ z = z) :
    Function.Injective (realAdjoinReHom hS) := fun a b hab ↦
  (IntermediateField.adjoin ℚ S).val.injective <| by
    change (a : ℂ) = (b : ℂ); change (a : ℂ).re = (b : ℂ).re at hab
    rw [← (adjoin_subset_real_im_zero hS a).2, ← (adjoin_subset_real_im_zero hS b).2, hab]

/-- Nonvanishing of `realAdjoinReHom` on nonzero elements. -/
theorem realAdjoinReHom_ne_zero {S : Set ℂ} (hS : ∀ z ∈ S, starRingEnd ℂ z = z)
    {x : IntermediateField.adjoin ℚ S} (hx : x ≠ 0) : realAdjoinReHom hS x ≠ 0 :=
  fun h0 ↦ hx (realAdjoinReHom_injective hS (h0.trans (map_zero _).symm))

/-- Real-generator conjugation predicate for `quadraticSubfield m` ($m \ge 0$). -/
theorem hreal_quad {m : ℤ} (hm : 0 ≤ m) :
    ∀ z ∈ ({csqrtInt m} : Set ℂ), starRingEnd ℂ z = z := by
  rintro z rfl; rw [csqrtInt_of_nonneg hm]; exact Complex.conj_ofReal _

/-- Real-generator conjugation predicate for `biquadraticSqrtTwo m` ($m \ge 0$). -/
theorem hreal_biq {m : ℤ} (hm : 0 ≤ m) :
    ∀ z ∈ ({((Real.sqrt 2 : ℝ) : ℂ), csqrtInt m} : Set ℂ), starRingEnd ℂ z = z := by
  rintro z (rfl | rfl); exacts [Complex.conj_ofReal _, hreal_quad hm _ rfl]

private lemma isTotallyReal_of_adjoin_real {S : Set ℂ}
    [IsGalois ℚ (IntermediateField.adjoin ℚ S)] (hS : ∀ z ∈ S, starRingEnd ℂ z = z) :
    IsTotallyReal (IntermediateField.adjoin ℚ S) := by
  set F := IntermediateField.adjoin ℚ S; refine ⟨fun w ↦ ?_⟩
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff]
  obtain ⟨ν, hν⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ)
    F.val.toRingHom w.embedding (by ext; simp)
  rw [← hν]; ext x; exact (adjoin_subset_real_im_zero hS (ν.symm x)).1

/-- $\mathbb{Q}(\sqrt{2}, \sqrt{m})$ is totally real for every $m \ge 0$. -/
theorem isTotallyReal_biquadraticSqrtTwo {m : ℤ} (hm : 0 ≤ m) :
    IsTotallyReal (biquadraticSqrtTwo m) := isTotallyReal_of_adjoin_real (hreal_biq hm)

/-- $\mathbb{Q}(\sqrt{m})$ is totally real for every $m \ge 0$. -/
theorem isTotallyReal_quadraticSubfield {m : ℤ} (hm : 0 ≤ m) :
    IsTotallyReal (quadraticSubfield m) := by
  have : IsGalois ℚ (quadraticSubfield m) := by
    have hg := TauCeti.Multiquadratic.isGalois (root := ![csqrtInt m]) (d := ![(m : ℚ)])
      (fun i ↦ by fin_cases i; simp [csqrtInt_sq])
    rwa [show Set.range (![csqrtInt m] : Fin 1 → ℂ) = {csqrtInt m} by ext; simp] at hg
  exact isTotallyReal_of_adjoin_real (hreal_quad hm)

/-- $\mathbb{Q}(\sqrt{2}) \le \mathbb{Q}(\sqrt{2}, \sqrt{m})$ for every $m \in \mathbb{Z}$. -/
theorem quadraticSubfield_two_le_biquadraticSqrtTwo (m : ℤ) :
    quadraticSubfield 2 ≤ biquadraticSqrtTwo m := adjoin_le_iff.mpr fun _ h ↦ by
  rcases h with rfl; rw [csqrtInt_of_nonneg (by decide)]; norm_num
  exact subset_adjoin ℚ _ (by simp)

/-- $\mathbb{Q}(\sqrt{m}) \le \mathbb{Q}(\sqrt{2}, \sqrt{m})$ for every $m \in \mathbb{Z}$. -/
theorem quadraticSubfield_self_le_biquadraticSqrtTwo (m : ℤ) :
    quadraticSubfield m ≤ biquadraticSqrtTwo m := adjoin_le_iff.mpr fun _ h ↦ by
  rcases h with rfl; exact subset_adjoin ℚ _ (by simp)

/-- $\mathbb{Q}(\sqrt{2m}) \le \mathbb{Q}(\sqrt{2}, \sqrt{m})$ for every $m \in \mathbb{Z}$. -/
theorem quadraticSubfield_two_mul_le_biquadraticSqrtTwo (m : ℤ) :
    quadraticSubfield (2 * m) ≤ biquadraticSqrtTwo m := adjoin_le_iff.mpr fun _ h ↦ by
  rcases h with rfl; rw [csqrtInt_two_mul]
  exact mul_mem (subset_adjoin ℚ _ (by simp)) (subset_adjoin ℚ _ (by simp))

/-- $\mathbb{Q}(\sqrt{2}, \sqrt{d}) \le L_d$ for every $d \in \mathbb{Z}$. -/
theorem biquadraticSqrtTwo_le_triquadraticField (d : ℤ) :
    biquadraticSqrtTwo d ≤ triquadraticField d := adjoin_le_iff.mpr fun _ h ↦ by
  rcases h with rfl | rfl <;> exact subset_adjoin ℚ _ (by simp)

/-- Injectivity of `inclusionUnitHom`. -/
theorem inclusionUnitHom_injective {K L : Type*} [Field K] [Field L] [Algebra K L]
    {E M : IntermediateField K L} (h : E ≤ M) : Function.Injective (inclusionUnitHom h) :=
  fun _ _ huv ↦ NumberField.Units.coe_injective E <| (IntermediateField.inclusion h).injective <|
    Subtype.ext <| congrArg (fun w : (𝓞 M)ˣ ↦ ((w : M) : L)) huv

/-- Composition of `inclusionUnitHom` along nested intermediate fields. -/
theorem inclusionUnitHom_comp {F M N : IntermediateField ℚ ℂ} (hFM : F ≤ M) (hMN : M ≤ N)
    (u : (𝓞 F)ˣ) :
    inclusionUnitHom hMN (inclusionUnitHom hFM u) = inclusionUnitHom (hFM.trans hMN) u :=
  NumberField.Units.coe_injective N (Subtype.ext rfl)

/-- `inclusionUnitHom` sends `-1` to `-1`. -/
theorem inclusionUnitHom_neg_one {K L : Type*} [Field K] [Field L] [Algebra K L]
    {E M : IntermediateField K L} (h : E ≤ M) : inclusionUnitHom h (-1) = -1 :=
  Units.ext (RingOfIntegers.ext rfl)

/-- Field coercion of an inverse unit equals the inverse of the field coercion. -/
theorem coe_units_inv_eq {K : Type*} [Field K] (u : (𝓞 K)ˣ) :
    (((u⁻¹ : (𝓞 K)ˣ) : K)) = (u : K)⁻¹ := eq_inv_of_mul_eq_one_right
  (by rw [← NumberField.Units.coe_mul, mul_inv_cancel, NumberField.Units.coe_one])

/-- Range of `subfieldUnitHom (liftRatIF h)` equals the range of `inclusionUnitHom h`. -/
theorem range_subfieldUnitHom_liftRatIF {F M : IntermediateField ℚ ℂ} (h : F ≤ M) :
    (TauCeti.Multiquadratic.subfieldUnitHom (liftRatIF h)).range =
      (inclusionUnitHom h).range := by
  let e := (liftRatIFEquiv h).toRingEquiv; ext x; constructor <;> rintro ⟨v, rfl⟩
  · exact ⟨Units.map (RingOfIntegers.mapRingEquiv e).toMonoidHom v,
      NumberField.Units.coe_injective M (Subtype.ext rfl)⟩
  · exact ⟨Units.map (RingOfIntegers.mapRingEquiv e.symm).toMonoidHom v,
      NumberField.Units.coe_injective M (Subtype.ext rfl)⟩

/-- A unit in `(𝓞 K)ˣ` is a square iff its image in `K` is a square. -/
theorem isSquare_coe_iff_isSquare {K : Type*} [Field K] (u : (𝓞 K)ˣ) :
    IsSquare (u : K) ↔ IsSquare u := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨v, hv⟩ ↦ ⟨(v : K), by rw [hv]; simp⟩⟩
  let xO : 𝓞 K := ⟨x, IsIntegral.of_pow (n := 2) (by norm_num)
    (by rw [pow_two, ← hx]; exact (u : 𝓞 K).2)⟩
  have hxO : xO ^ 2 = (u : 𝓞 K) := RingOfIntegers.ext (by change x ^ 2 = _; rw [pow_two, ← hx])
  exact ⟨Units.mkOfMulEqOne xO (xO * ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K))
    (by rw [← mul_assoc, ← pow_two, hxO]; exact Units.mul_inv u),
    Units.ext (by change (u : 𝓞 K) = xO * xO; rw [← pow_two, hxO])⟩

private lemma torsionOrder_eq_of_ringEquiv {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    (f : K₁ ≃+* K₂) : torsionOrder K₁ = torsionOrder K₂ := by
  let eu : (𝓞 K₁)ˣ ≃* (𝓞 K₂)ˣ := Units.mapEquiv (RingOfIntegers.mapRingEquiv f)
  exact Nat.card_congr ⟨fun u ↦ ⟨eu u.1, MonoidHom.isOfFinOrder eu.toMonoidHom u.2⟩,
    fun v ↦ ⟨eu.symm v.1, MonoidHom.isOfFinOrder eu.symm.toMonoidHom v.2⟩,
    fun u ↦ Subtype.ext (eu.symm_apply_apply u.1), fun v ↦ Subtype.ext (eu.apply_symm_apply v.1)⟩

/-- In a totally real number field, every torsion unit is `1` or `-1`. -/
theorem isTotallyReal_torsion_cases {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]
    {ζ : (𝓞 K)ˣ} (hζ : ζ ∈ NumberField.Units.torsion K) : ζ = 1 ∨ ζ = -1 :=
  TauCeti.NumberField.Units.torsion_eq_one_or_neg_one_of_torsionOrder_eq_two
    (TauCeti.Multiquadratic.torsionOrder_eq_two_of_isTotallyReal K) ⟨ζ, hζ⟩

/-- Range of `inclusionUnitHom` from a real quadratic subfield generated mod torsion by `ε`. -/
theorem range_inclusionUnitHom_quadratic_eq {m : ℤ} {M : IntermediateField ℚ ℂ}
    (hm : 0 ≤ m) (hmM : quadraticSubfield m ≤ M) {ε : (𝓞 (quadraticSubfield m))ˣ}
    (hgen : Subgroup.closure {ε} ⊔ NumberField.Units.torsion (quadraticSubfield m) = ⊤) :
    (inclusionUnitHom hmM).range = Subgroup.closure {-1, inclusionUnitHom hmM ε} := by
  have : IsTotallyReal (quadraticSubfield m) := isTotallyReal_quadraticSubfield hm
  have htor : NumberField.Units.torsion (quadraticSubfield m) = Subgroup.closure {-1} := by
    refine le_antisymm (fun g hg ↦ ?_) ((Subgroup.closure_le _).mpr
      (Set.singleton_subset_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, by simp⟩)))
    rcases isTotallyReal_torsion_cases hg with rfl | rfl
    exacts [one_mem _, Subgroup.subset_closure rfl]
  have htop : (⊤ : Subgroup (𝓞 (quadraticSubfield m))ˣ) = Subgroup.closure {-1, ε} := by
    rw [← hgen, htor, sup_comm, ← Subgroup.closure_union, Set.singleton_union]
  rw [← Subgroup.map_top (inclusionUnitHom hmM), htop, MonoidHom.map_closure,
    Set.image_insert_eq, Set.image_singleton, inclusionUnitHom_neg_one]

/-- If `[E : ℚ] = 2 * [F : ℚ]`, then `[E : F] = 2`. -/
theorem finrank_eq_two_of_finrank_mul {F E : Type*} [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] (hfin : Module.finrank ℚ E = 2 * Module.finrank ℚ F)
    [IsScalarTower ℚ F E] : Module.finrank F E = 2 :=
  Nat.mul_left_cancel Module.finrank_pos
    ((Module.finrank_mul_finrank ℚ F E).trans (hfin.trans (mul_comm 2 _)))

/-- Preimage of real units of a CM field `E` inside its maximal totally real subfield `F ≤ E`. -/
theorem exists_preimage_realUnits {F E : IntermediateField ℚ ℂ} [NumberField F]
    [NumberField E] [IsCMField E] [IsTotallyReal F] (hFE : F ≤ E)
    (hfin : Module.finrank ℚ E = 2 * Module.finrank ℚ F)
    {u : (𝓞 E)ˣ} (hu : u ∈ IsCMField.realUnits E) :
    ∃ w : (𝓞 F)ˣ, inclusionUnitHom hFE w = u := by
  let _ : Algebra F E := (IntermediateField.inclusion hFE).toAlgebra
  let _ : IsScalarTower ℚ F E := IsScalarTower.of_algHom (IntermediateField.inclusion hFE)
  have _ : Algebra.IsQuadraticExtension F E := ⟨finrank_eq_two_of_finrank_mul hfin⟩
  obtain ⟨v₀, hv₀⟩ := (IsCMField.mem_realUnits_iff E u).mp hu
  refine ⟨Units.map (RingOfIntegers.mapRingEquiv
    (NumberField.CMExtension.equivMaximalRealSubfield F E).symm).toMonoidHom v₀,
    NumberField.Units.coe_injective E ?_⟩
  change algebraMap F E ((NumberField.CMExtension.equivMaximalRealSubfield F E).symm
    (v₀ : NumberField.maximalRealSubfield E)) = (u : E)
  rw [NumberField.CMExtension.algebraMap_equivMaximalRealSubfield_symm_apply]
  exact congrArg (fun x : 𝓞 E ↦ (x : E)) hv₀

/-- Power simplification `(ζ * x ^ a * y ^ b * z ^ c) ^ n` when `ζ ^ n = 1`. -/
theorem prod4_torsion_pow_nat {G : Type*} [CommGroup G] (ζ x y z : G) (a b c : ℤ)
    (n : ℕ) (hζ : ζ ^ n = 1) :
    (ζ * x ^ a * y ^ b * z ^ c) ^ n =
      x ^ ((n : ℤ) * a) * y ^ ((n : ℤ) * b) * z ^ ((n : ℤ) * c) := by
  rw [mul_assoc ζ, mul_assoc ζ, mul_pow, hζ, one_mul, ← zpow_natCast _ n, mul_zpow, mul_zpow,
    ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_comm a, mul_comm b, mul_comm c]

/-- Exponent substitution `u₂ ^ a * ud ^ b * u2d ^ c = u₂ ^ a * ud ^ (b - c) * η ^ (2 * c)` when
`η ^ 2 = ud * u2d`. -/
theorem commGroup_sq_subst {G : Type*} [CommGroup G] {u₂ ud u2d η : G}
    (hη : η ^ 2 = ud * u2d) (a b c : ℤ) :
    u₂ ^ a * ud ^ b * u2d ^ c = u₂ ^ a * ud ^ (b - c) * η ^ (2 * c) := by
  rw [eq_inv_mul_of_mul_eq hη.symm, mul_zpow, inv_zpow, ← zpow_natCast η 2, ← zpow_mul,
    show ((2 : ℕ) : ℤ) = 2 from rfl]
  apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv, ofMul_zpow, sub_zsmul]; abel

/-- Subgroup index equals `2` from a two-coset cover. -/
theorem index_eq_two_of_coset_cover {G : Type*} [CommGroup G] {H : Subgroup G} {η : G}
    (hnot : η ∉ H) (hcov : ∀ u : G, u ∈ H ∨ u * η⁻¹ ∈ H) : H.index = 2 := by
  rw [Subgroup.index_eq_card]
  let g : Bool → G ⧸ H := fun b ↦ QuotientGroup.mk (if b then η else 1)
  have hg_bij : Function.Bijective g := ⟨fun a b hab ↦ by
    have hmem := QuotientGroup.eq.mp hab
    cases a <;> cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, inv_one, one_mul, mul_one,
      inv_mul_cancel] at hmem ⊢
    exacts [absurd hmem hnot, absurd (by simpa using inv_mem hmem) hnot], fun q ↦ by
    induction q using QuotientGroup.induction_on with | _ u =>
    rcases hcov u with hu | hu
    exacts [⟨false, QuotientGroup.eq.mpr (by simpa using hu)⟩,
      ⟨true, QuotientGroup.eq.mpr (by simpa [mul_comm] using hu)⟩]⟩
  rw [← Nat.card_congr (Equiv.ofBijective g hg_bij), Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Subgroup index equals `4` from a four-coset cover. -/
theorem index_eq_four_of_coset_cover {G : Type*} [CommGroup G] {H : Subgroup G} {g₁ g₂ : G}
    (hg₁ : g₁ ^ 2 ∈ H) (hg₂ : g₂ ^ 2 ∈ H)
    (huniq : ∀ r₁ r₂ : Bool, g₁ ^ r₁.toNat * g₂ ^ r₂.toNat ∈ H → r₁ = false ∧ r₂ = false)
    (hcov : ∀ u : G, ∃ r₁ r₂ : Bool, u * (g₁ ^ r₁.toNat * g₂ ^ r₂.toNat)⁻¹ ∈ H) :
    H.index = 4 := by
  rw [Subgroup.index_eq_card]
  let g : Bool × Bool → G ⧸ H := fun ⟨r₁, r₂⟩ ↦ QuotientGroup.mk (g₁ ^ r₁.toNat * g₂ ^ r₂.toNat)
  have hxor : ∀ (x : G) (_ : x ^ 2 ∈ H) (u v : Bool),
      x ^ (Bool.xor u v).toNat * (x ^ u.toNat * (x ^ v.toNat)⁻¹)⁻¹ ∈ H := fun x hx2 u v ↦ by
    cases u <;> cases v <;> simp [H.one_mem]
    simpa [← pow_two] using hx2
  have hg_bij : Function.Bijective g := ⟨by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ hab
    have hprod := H.mul_mem (H.mul_mem (hxor g₁ hg₁ a₁ b₁) (hxor g₂ hg₂ a₂ b₂))
      (QuotientGroup.eq.mp hab.symm)
    have hcancel : ∀ x₁ y₁ z₁ x₂ y₂ z₂ : G,
        (z₁ * (x₁ * y₁⁻¹)⁻¹) * (z₂ * (x₂ * y₂⁻¹)⁻¹) * ((y₁ * y₂)⁻¹ * (x₁ * x₂)) =
          z₁ * z₂ := fun x₁ y₁ z₁ x₂ y₂ z₂ ↦ by
      apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv]; abel
    rw [hcancel] at hprod
    obtain ⟨h1, h2⟩ := huniq (Bool.xor a₁ b₁) (Bool.xor a₂ b₂) hprod
    exact Prod.ext (by cases a₁ <;> cases b₁ <;> first | rfl | (exfalso; revert h1; decide))
      (by cases a₂ <;> cases b₂ <;> first | rfl | (exfalso; revert h2; decide)), fun q ↦ by
    induction q using QuotientGroup.induction_on with | _ u =>
    obtain ⟨r₁, r₂, hr⟩ := hcov u
    exact ⟨⟨r₁, r₂⟩, QuotientGroup.eq.mpr (by rw [mul_comm]; exact hr)⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective g hg_bij), Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_bool]

/-- Basic degree, Galois exponent, and `i ∉ biquadraticSqrtTwo m` properties. -/
theorem biquadraticSqrtTwo_props {m : ℤ} (hodd : Odd m) (hsf : Squarefree m)
    (hgt : 1 < m.natAbs) :
    Squarefree (2 * m) ∧ Module.finrank ℚ (biquadraticSqrtTwo m) = 4 ∧
      Monoid.exponent (biquadraticSqrtTwo m ≃ₐ[ℚ] biquadraticSqrtTwo m) ∣ 2 ∧
      Complex.I ∉ biquadraticSqrtTwo m := by
  have hcop : IsCoprime (2 : ℤ) m := by obtain ⟨k, rfl⟩ := hodd; exact ⟨-k, 1, by ring⟩
  have hsf_2m : Squarefree (2 * m) :=
    squarefree_mul_iff.mpr ⟨hcop.isRelPrime, Int.prime_two.squarefree, hsf⟩
  have hfin : Module.finrank ℚ (biquadraticSqrtTwo m) = 4 :=
    finrank_adjoin_pair_eq_four (by rw [← Complex.ofReal_pow]; norm_num) (csqrtInt_sq m)
      Int.prime_two.squarefree (by decide) hsf (by omega) hsf_2m (by omega)
  have hexp := (adjoin_pair_galois_exp (x := ((Real.sqrt 2 : ℝ) : ℂ)) (y := csqrtInt m)
    (a := 2) (b := m) (by simp [← Complex.ofReal_pow]) (by simp [csqrtInt_sq])).2
  refine ⟨hsf_2m, hfin, hexp, fun hi ↦ ?_⟩
  have htop : triquadraticField m ≤ biquadraticSqrtTwo m := adjoin_le_iff.mpr
    (by rintro z (rfl | rfl | rfl); exacts [hi, subset_adjoin ℚ _ (by simp),
      subset_adjoin ℚ _ (by simp)])
  have h8 := finrank_triquadraticField hodd hsf hgt
  rw [← le_antisymm (biquadraticSqrtTwo_le_triquadraticField m) htop, hfin] at h8; omega

private lemma sq_ne_neg_three_triquadraticField {d : ℤ} (hd3 : 3 < d) (hodd : Odd d)
    (hsf : Squarefree d) (x : triquadraticField d) : x ^ 2 ≠ -3 := fun hx ↦ by
  classical
  have hd5 : 5 ≤ d := by obtain ⟨k, rfl⟩ := hodd; omega
  obtain ⟨hmemx, hdx, -⟩ := discr_eq_neg_three_char.1 x (hx.trans (by norm_num))
  rw [(quadraticSubfields_triquadratic_eq_image hodd hsf (by omega)).2] at hmemx
  obtain ⟨i, -, hF_eq⟩ := Finset.mem_image.mp hmemx
  obtain ⟨hsfi, hnei⟩ := triquadRad_sf_ne_one hodd hsf (by omega) i
  have hdx' := (NumberField.discr_eq_discr_of_algEquiv _
    (IntermediateField.equivOfEq hF_eq)).trans hdx
  rw [NumberField.discr_eq_discr_of_algEquiv _ (liftRatIFEquiv _),
    (quadraticSubfield_finrank_and_discr hsfi hnei).2,
    ← TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_eq_one (d := -3)
      (by omega)] at hdx'
  have hm := fundamentalDiscriminant_injective hdx'
  fin_cases i <;> simp [triquadRad_apply] at hm <;> omega

/-- For odd squarefree $d > 3$, $\omega_{L_d} = 8$. -/
theorem torsionOrder_triquadraticField_eq_eight {d : ℤ} (hd3 : 3 < d) (hodd : Odd d)
    (hsf : Squarefree d) : torsionOrder (triquadraticField d) = 8 := by
  have h8dvd : 8 ∣ torsionOrder (triquadraticField d) := by
    have hdvd := TauCeti.Multiquadratic.torsionOrder_dvd_of_intermediateField
      (liftRatIF (cyclotomicEightField_le_triquadraticField d))
    rwa [torsionOrder_eq_of_ringEquiv
      (liftRatIFEquiv (cyclotomicEightField_le_triquadraticField d)).toRingEquiv,
      torsionOrder_cyclotomicEightField] at hdvd
  have hnot6 : ¬ 6 ∣ torsionOrder (triquadraticField d) := fun ⟨k, hk⟩ ↦ by
    obtain ⟨ζ, hζ⟩ := TauCeti.NumberField.Units.exists_isPrimitiveRoot_torsionOrder
      (K := triquadraticField d)
    have hcyc := TauCeti.isPrimitiveRoot_six_iff.mp
      (hζ.pow (torsionOrder_pos _) (a := k) (b := 6) (by rw [hk, mul_comm]))
    exact sq_ne_neg_three_triquadraticField hd3 hodd hsf (2 * ζ ^ k - 1)
      (by linear_combination 4 * hcyc)
  have hmemL := TauCeti.Multiquadratic.torsionOrder_mem_finset
    (aut_exponent_dvd_two_triquadraticField d)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmemL
  rcases hmemL with h | h | h | h | h | h <;> omega

/-- For odd squarefree $d > 3$, the roots of unity in $L_d$ are generated by $\zeta_8$. -/
theorem torsion_triquadraticField_eq_closure {d : ℤ} (hd3 : 3 < d) (hodd : Odd d)
    (hsf : Squarefree d) :
    NumberField.Units.torsion (triquadraticField d) =
      Subgroup.closure
        {inclusionUnitHom (cyclotomicEightField_le_triquadraticField d) zeta8} := by
  let hKL := cyclotomicEightField_le_triquadraticField d; let ζL := inclusionUnitHom hKL zeta8
  have hle : Subgroup.zpowers ζL ≤ NumberField.Units.torsion (triquadraticField d) :=
    Subgroup.zpowers_le.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨8, by norm_num, by
      rw [← map_pow (inclusionUnitHom hKL), isPrimitiveRoot_zeta8.pow_eq_one, map_one]⟩)
  have hprim : IsPrimitiveRoot ζL 8 :=
    isPrimitiveRoot_zeta8.map_of_injective (inclusionUnitHom_injective hKL)
  have htop : (Subgroup.zpowers ζL).subgroupOf (NumberField.Units.torsion (triquadraticField d)) =
      ⊤ := Subgroup.eq_top_of_card_eq _ (by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv, Nat.card_zpowers,
      ← hprim.eq_orderOf]
    exact (torsionOrder_triquadraticField_eq_eight hd3 hodd hsf).symm)
  rw [← Subgroup.zpowers_eq_closure]
  exact le_antisymm (fun x hx ↦ Subgroup.mem_subgroupOf.mp (htop.symm ▸ Subgroup.mem_top
    (⟨x, hx⟩ : NumberField.Units.torsion (triquadraticField d)))) hle

/-- Automorphism of a quadratic extension `E/F` negating any square root not in `F`. -/
theorem exists_aut_fixing_intermediateField {E : Type*} [Field E] [NumberField E]
    (F : IntermediateField ℚ E) (hEF : Module.finrank F E = 2) :
    ∃ σ : E ≃ₐ[F] E, σ ≠ 1 ∧ ∀ x : E,
      x ^ 2 ∈ Set.range (algebraMap F E) → x ∉ Set.range (algebraMap F E) → σ x = -x := by
  have : Algebra.IsQuadraticExtension F E := ⟨hEF⟩
  obtain ⟨σ, hσ⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one F E
  refine ⟨σ, hσ, fun x ⟨c, hc⟩ hxF ↦ (sq_eq_sq_iff_eq_or_eq_neg.mp
    (by rw [← map_pow, ← hc, σ.commutes])).resolve_left fun heq ↦
    hxF ((Algebra.IsQuadraticExtension.mem_range_algebraMap_iff_apply_eq_self F E hσ).mpr heq)⟩

/-! ### 2. Real quadratic fundamental units and square-class analysis -/

/-- Integral generator, degree, minimal polynomial, and coordinate basis of `quadraticSubfield m`
for $m > 1$ squarefree. -/
theorem quadraticSubfield_coords {m : ℤ} (hm : 1 < m) (hsf : Squarefree m) :
    ∃ θ : 𝓞 (quadraticSubfield m), minpoly ℤ θ = X ^ 2 - C m ∧
      Algebra.adjoin ℚ {(θ : quadraticSubfield m)} = ⊤ ∧
      Module.finrank ℚ (quadraticSubfield m) = 2 ∧
      ((θ : quadraticSubfield m) : ℂ) = csqrtInt m ∧
      (θ : quadraticSubfield m) ^ 2 = algebraMap ℚ (quadraticSubfield m) (m : ℚ) ∧
      (θ : quadraticSubfield m) ∉ Set.range (algebraMap ℚ (quadraticSubfield m)) ∧
      (∀ z : quadraticSubfield m, ∃ a b : ℚ, z = algebraMap ℚ (quadraticSubfield m) a +
        algebraMap ℚ (quadraticSubfield m) b * (θ : quadraticSubfield m)) := by
  let F := quadraticSubfield m; let rF : F := ⟨csqrtInt m, subset_adjoin ℚ _ (by simp)⟩
  have hrF_sq : rF ^ 2 = algebraMap ℤ F m := Subtype.ext (by simp [rF, csqrtInt_sq])
  have hnsq := not_isSquare_intCast_of_squarefree_of_ne_one hsf (by omega)
  let θ : 𝓞 F := NumberField.integralSqrt hrF_sq
  have hfin : Module.finrank ℚ F = 2 := (quadraticSubfield_finrank_and_discr hsf (by omega)).1
  have hθC : ((θ : F) : ℂ) = csqrtInt m := by simp [θ, rF, NumberField.algebraMap_integralSqrt]
  have hθ_sq : (θ : F) ^ 2 = algebraMap ℚ F (m : ℚ) := Subtype.ext <| by
    change ((θ : F) : ℂ) ^ 2 = ((m : ℚ) : ℂ); rw [hθC, csqrtInt_sq]; simp
  have hθ_notin : (θ : F) ∉ Set.range (algebraMap ℚ F) := fun ⟨q, hq⟩ ↦
    hnsq ⟨q, (algebraMap ℚ F).injective (by rw [map_mul, ← sq, hq, hθ_sq])⟩
  have : Algebra.IsQuadraticExtension ℚ F := ⟨hfin⟩
  refine ⟨θ, NumberField.minpoly_integralSqrt hrF_sq hnsq,
    TauCeti.Multiquadratic.adjoin_integralSqrt_eq_top hfin hrF_sq hnsq, hfin, hθC, hθ_sq,
    hθ_notin, fun z ↦ ?_⟩
  obtain ⟨b, a, rfl⟩ :=
    Algebra.IsQuadraticExtension.exists_eq_algebraMap_add_algebraMap_mul ℚ F hθ_notin z
  exact ⟨a, b, rfl⟩

/-- A squarefree integer `c` that becomes a square in `quadraticSubfield m` equals `1` or `m`. -/
theorem isSquare_intCast_in_quadraticSubfield_imp {m c : ℤ} (hm : 1 < m)
    (hsf : Squarefree m) (hc_sf : Squarefree c) (hsq : IsSquare ((c : ℤ) : quadraticSubfield m)) :
    c = 1 ∨ c = m := by
  obtain ⟨θ, hmin, _, hfin, _, _, _, _⟩ := quadraticSubfield_coords hm hsf; obtain ⟨z, hz⟩ := hsq
  by_cases hc1 : c = 1
  · exact .inl hc1
  · exact .inr (NumberField.eq_of_sq_eq_intCast_of_squarefree hfin hmin hsf
      (by rw [pow_two, ← hz]) hc_sf hc1)

/-- The fundamental unit $\varepsilon_2 = 1 + \sqrt{2}$ of $\mathbb{Q}(\sqrt{2})$ has norm $-1$
and generates $\mathcal{O}_{\mathbb{Q}(\sqrt{2})}^\times$ modulo torsion. -/
theorem sqrt2_fundUnit_eq :
    let F₂ := quadraticSubfield 2
    ∃ ε₂ : (𝓞 F₂)ˣ, ((ε₂ : F₂) : ℂ) = 1 + ((Real.sqrt 2 : ℝ) : ℂ) ∧
      Subgroup.closure {ε₂} ⊔ NumberField.Units.torsion F₂ = ⊤ ∧
      Algebra.norm ℚ (ε₂ : F₂) = -1 := by
  let F₂ := quadraticSubfield 2
  obtain ⟨θ, hmin, hgen, hfin, hθC, hθ_sq, hθ_notin, _⟩ :=
    quadraticSubfield_coords (by omega) Int.prime_two.squarefree
  have hmin' : minpoly ℤ θ = X ^ 2 - 2 := by simpa using hmin
  let ε₂ : (𝓞 F₂)ˣ := Units.mkOfMulEqOne (1 + θ) (θ - 1)
    (TauCeti.NumberField.Sqrt2.one_add_mul_sub_one_eq_one hmin')
  have hεC : ((ε₂ : F₂) : ℂ) = 1 + ((Real.sqrt 2 : ℝ) : ℂ) := by
    change 1 + ((θ : F₂) : ℂ) = _; rw [hθC, csqrtInt_of_nonneg (by omega)]; norm_num
  have : Algebra.IsQuadraticExtension ℚ F₂ := ⟨hfin⟩
  have hnorm : Algebra.norm ℚ (ε₂ : F₂) = -1 := by
    rw [show (ε₂ : F₂) = algebraMap ℚ F₂ 1 + algebraMap ℚ F₂ 1 * (θ : F₂) by
      change ((1 + θ : 𝓞 F₂) : F₂) = _; simp; rfl,
      Algebra.IsQuadraticExtension.norm_algebraMap_add_algebraMap_mul_of_sq_eq hθ_notin hθ_sq]
    norm_num
  exact ⟨ε₂, hεC, TauCeti.NumberField.Sqrt2.closure_sup_torsion_eq_top hmin' hgen (u := ε₂) rfl,
    hnorm⟩

/-- Existence of a fundamental unit $\varepsilon > 1$ in `quadraticSubfield m` ($m > 1$). -/
theorem exists_fundUnit_gt_one {m : ℤ} (hm : 1 < m) (hsf : Squarefree m) :
    ∃ ε : (𝓞 (quadraticSubfield m))ˣ,
      Subgroup.closure {ε} ⊔ NumberField.Units.torsion (quadraticSubfield m) = ⊤ ∧
      1 < ((ε : quadraticSubfield m) : ℂ).re := by
  let F := quadraticSubfield m; have : IsTotallyReal F := isTotallyReal_quadraticSubfield (by omega)
  have hfin : Module.finrank ℚ F = 2 := (quadraticSubfield_finrank_and_discr hsf (by omega)).1
  obtain ⟨v₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hrk : NumberField.Units.rank F = 1 :=
    rank_eq_one_of_finrank_eq_two_of_isReal hfin (IsTotallyReal.isReal v₀)
  obtain ⟨g, hg⟩ := NumberField.Units.exists_closure_sup_torsion_eq_top_of_rank_eq_one hrk
  have hgen_sign_inv : ∀ (u s : (𝓞 F)ˣ) (e : ℤ),
      Subgroup.closure {u} ⊔ NumberField.Units.torsion F = ⊤ → (s = 1 ∨ s = -1) →
      (e = 1 ∨ e = -1) → Subgroup.closure {s * u ^ e} ⊔ NumberField.Units.torsion F = ⊤ := by
    intro u s e hu hs he
    have hs_tor : s ∈ NumberField.Units.torsion F :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, by rcases hs with rfl | rfl <;> simp⟩
    have hpow : ∀ {S : Subgroup (𝓞 F)ˣ} {w : (𝓞 F)ˣ}, w ∈ S ⊔ NumberField.Units.torsion F →
        s * w ^ e ∈ S ⊔ NumberField.Units.torsion F := fun hw ↦
      Subgroup.mul_mem _ (Subgroup.mem_sup_right hs_tor) (Subgroup.zpow_mem _ hw e)
    rw [← hu]
    refine le_antisymm (sup_le ((Subgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr
      (hpow (Subgroup.mem_sup_left (Subgroup.subset_closure rfl))))) le_sup_right)
      (sup_le ((Subgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr ?_)) le_sup_right)
    have h1 : s * (s * u ^ e) ^ e = u := by
      rcases hs with rfl | rfl <;> rcases he with rfl | rfl <;> simp
    have hw : s * (s * u ^ e) ^ e ∈ Subgroup.closure {s * u ^ e} ⊔ NumberField.Units.torsion F :=
      hpow (Subgroup.mem_sup_left (Subgroup.subset_closure rfl))
    rwa [h1] at hw
  let φ := realAdjoinReHom (hreal_quad (by omega : 0 ≤ m))
  have hφ_ne0 : φ (g : F) ≠ 0 := realAdjoinReHom_ne_zero (hreal_quad (by omega))
    (NumberField.Units.coe_ne_zero g)
  let s : (𝓞 F)ˣ := if 0 < φ (g : F) then 1 else -1; let g₀ : (𝓞 F)ˣ := s * g ^ (1 : ℤ)
  have hg₀_gen := hgen_sign_inv g s 1 hg (by dsimp only [s]; split_ifs <;> simp) (.inl rfl)
  change Subgroup.closure {g₀} ⊔ NumberField.Units.torsion F = ⊤ at hg₀_gen
  have hg₀_pos : 0 < φ (g₀ : F) := by
    dsimp only [g₀, s]; split_ifs with h
    · simpa using h
    · rw [zpow_one, NumberField.Units.coe_mul, NumberField.Units.coe_neg_one, neg_one_mul, map_neg]
      exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hφ_ne0)
  have hg₀_ne1 : φ (g₀ : F) ≠ 1 := fun h1 ↦
    NumberField.Units.fundSystem_notMem_torsion (K := F) ⟨0, hrk ▸ zero_lt_one⟩ <| by
      have hg1 : g₀ = 1 := NumberField.Units.coe_injective F
        (realAdjoinReHom_injective (hreal_quad (by omega)) (h1.trans (map_one φ).symm))
      rw [hg1, Subgroup.closure_singleton_one, bot_sup_eq] at hg₀_gen
      exact hg₀_gen.symm ▸ Subgroup.mem_top _
  rcases lt_or_gt_of_ne hg₀_ne1 with hlt | hgt
  · refine ⟨1 * g₀ ^ (-1 : ℤ), hgen_sign_inv g₀ 1 (-1) hg₀_gen (.inl rfl) (.inr rfl), ?_⟩
    change 1 < φ (((1 * g₀ ^ (-1 : ℤ) : (𝓞 F)ˣ) : F))
    rw [one_mul, zpow_neg_one, coe_units_inv_eq, map_inv₀]
    exact one_lt_inv_iff₀.mpr ⟨hg₀_pos, hlt⟩
  · exact ⟨g₀, hg₀_gen, hgt⟩

private lemma not_isSquare_fundUnit {m : ℤ} (hm : 1 < m) {ε : (𝓞 (quadraticSubfield m))ˣ}
    (hgen : Subgroup.closure {ε} ⊔ NumberField.Units.torsion (quadraticSubfield m) = ⊤)
    (hgt1 : 1 < ((ε : quadraticSubfield m) : ℂ).re) : ¬ IsSquare ε := by
  rintro ⟨s, hs⟩; let F := quadraticSubfield m
  have : IsTotallyReal F := isTotallyReal_quadraticSubfield (by omega)
  obtain ⟨a, ha, ζ, hζ, rfl⟩ := Subgroup.mem_sup.mp (hgen.symm ▸ Subgroup.mem_top s)
  obtain ⟨k, rfl⟩ := Subgroup.mem_closure_singleton.mp ha
  have hζ_sq : ζ ^ 2 = 1 := by rcases isTotallyReal_torsion_cases hζ with rfl | rfl <;> simp
  have hε_eq : ε = ε ^ (2 * k) := by
    conv_lhs => rw [hs, ← pow_two]
    rw [mul_pow, hζ_sq, mul_one, ← zpow_natCast, ← zpow_mul, mul_comm]; rfl
  let φ := realAdjoinReHom (hreal_quad (by omega : 0 ≤ m))
  have hre : φ (ε : F) ^ (1 : ℤ) = φ (ε : F) ^ (2 * k) := by
    rw [zpow_one]; conv_lhs => rw [hε_eq]; rw [NumberField.Units.coe_zpow, map_zpow₀]
  have h2k : (1 : ℤ) = 2 * k := (zpow_right_strictMono₀ hgt1).injective hre; omega

private lemma fundUnit_trace_factorization {m : ℤ} (hm : 1 < m) (hsf : Squarefree m)
    {ε : (𝓞 (quadraticSubfield m))ˣ} (hgt1 : 1 < ((ε : quadraticSubfield m) : ℂ).re)
    (hnorm_one : Algebra.norm ℚ (ε : quadraticSubfield m) = 1) :
    ∃ T B : ℤ, 2 < T ∧ B ≠ 0 ∧ (T + 2) * (T - 2) = m * B ^ 2 ∧
      ((ε : quadraticSubfield m) + 1) ^ 2 =
        ((T + 2 : ℤ) : quadraticSubfield m) * (ε : quadraticSubfield m) ∧
      ((ε : quadraticSubfield m) - 1) ^ 2 =
        ((T - 2 : ℤ) : quadraticSubfield m) * (ε : quadraticSubfield m) := by
  let F := quadraticSubfield m
  obtain ⟨θ, _, _, hfin, _, hθ_sq, hθ_notin, hcoords⟩ := quadraticSubfield_coords hm hsf
  have : Algebra.IsQuadraticExtension ℚ F := ⟨hfin⟩
  have hch := Algebra.IsQuadraticExtension.sq_eq_trace_smul_sub_norm ℚ (ε : F)
  rw [hnorm_one, Algebra.smul_def, map_one] at hch
  have hinv : (ε : F) * (((ε⁻¹ : (𝓞 F)ˣ) : F)) = 1 := by
    rw [← NumberField.Units.coe_mul, mul_inv_cancel, NumberField.Units.coe_one]
  have htr_eq : algebraMap ℚ F (Algebra.trace ℚ F (ε : F)) =
      (ε : F) + (((ε⁻¹ : (𝓞 F)ˣ) : F)) := mul_left_cancel₀ (NumberField.Units.coe_ne_zero ε) (by
    calc (ε : F) * algebraMap ℚ F (Algebra.trace ℚ F (ε : F)) = (ε : F) ^ 2 + 1 := by
          linear_combination -hch
      _ = (ε : F) * ((ε : F) + (((ε⁻¹ : (𝓞 F)ˣ) : F))) := by rw [mul_add, ← sq, hinv])
  obtain ⟨T, hT⟩ := IsIntegrallyClosed.isIntegral_iff.mp <|
    (isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := F)).mp <| by
      rw [htr_eq]; exact ((ε : 𝓞 F) + ((ε⁻¹ : (𝓞 F)ˣ) : 𝓞 F)).2
  change ((T : ℤ) : ℚ) = Algebra.trace ℚ F (ε : F) at hT
  have hε_sq : (ε : F) ^ 2 = algebraMap ℚ F (T : ℚ) * (ε : F) - 1 := by rw [hT]; exact hch
  have hT_gt2 : 2 < T := by
    let φ := realAdjoinReHom (hreal_quad (by omega : 0 ≤ m)); have htr_re := congrArg φ htr_eq
    rw [show algebraMap ℚ F (Algebra.trace ℚ F (ε : F)) = ((T : ℤ) : F) by rw [← hT]; simp,
      map_intCast, map_add, coe_units_inv_eq, map_inv₀] at htr_re
    have hr : 1 < φ (ε : F) := hgt1
    have hmul : (T : ℝ) * φ (ε : F) = φ (ε : F) ^ 2 + 1 := by
      rw [htr_re, add_mul, inv_mul_cancel₀ (by linarith), sq]
    exact_mod_cast (by nlinarith [sq_pos_of_ne_zero (by linarith : φ (ε : F) - 1 ≠ 0)] :
      (2 : ℝ) < (T : ℝ))
  let y : F := 2 * (ε : F) - algebraMap ℚ F (T : ℚ)
  have hy_tr : Algebra.trace ℚ F y = 0 := by
    rw [show y = (2 : ℚ) • (ε : F) - algebraMap ℚ F (T : ℚ) by simp [y, Algebra.smul_def],
      map_sub, map_smul, smul_eq_mul, ← hT, Algebra.trace_algebraMap, hfin]; norm_num
  obtain ⟨a, b, hy_eq⟩ := hcoords y
  have ha0 : a = 0 := by
    have h1 := congrArg (Algebra.trace ℚ F) hy_eq
    rw [hy_tr, Algebra.IsQuadraticExtension.trace_algebraMap_add_algebraMap_mul,
      Algebra.IsQuadraticExtension.trace_eq_zero_of_sq_eq hθ_notin hθ_sq, mul_zero, zero_add] at h1
    linarith
  have hbm_rat : b ^ 2 * (m : ℚ) = ((T ^ 2 - 4 : ℤ) : ℚ) := (algebraMap ℚ F).injective <| by
    have h1 : y ^ 2 = algebraMap ℚ F ((T ^ 2 - 4 : ℤ) : ℚ) := by
      have : y ^ 2 = 4 * ((ε : F) ^ 2 - algebraMap ℚ F (T : ℚ) * (ε : F)) +
          (algebraMap ℚ F (T : ℚ)) ^ 2 := by dsimp only [y]; ring
      rw [this, hε_sq]; simp only [Int.cast_sub, Int.cast_pow, Int.cast_ofNat, map_sub, map_pow,
        map_ofNat]; ring
    exact (by rw [hy_eq, ha0, map_zero, zero_add, mul_pow, ← map_pow, hθ_sq, ← map_mul] :
      y ^ 2 = algebraMap ℚ F (b ^ 2 * (m : ℚ))).symm.trans h1
  have hb_int : (b.den : ℕ) = 1 := by
    have hnum_eq : b.num ^ 2 * m = (T ^ 2 - 4) * (b.den : ℤ) ^ 2 := by
      have hq : ((b.num ^ 2 * m : ℤ) : ℚ) = (((T ^ 2 - 4) * (b.den : ℤ) ^ 2 : ℤ) : ℚ) := by
        rw [← Rat.num_div_den b] at hbm_rat
        have hne : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_ne_zero
        push_cast at hbm_rat ⊢; field_simp [hne] at hbm_rat; linear_combination hbm_rat
      exact_mod_cast hq
    have hdvd1 : b.den ^ 2 ∣ b.num.natAbs ^ 2 * m.natAbs := ⟨(T ^ 2 - 4).natAbs, by
      simpa [Int.natAbs_mul, Int.natAbs_pow, mul_comm] using congrArg Int.natAbs hnum_eq⟩
    exact Nat.isUnit_iff.mp ((Int.squarefree_natAbs.mpr hsf) b.den
      (by simpa [sq] using ((b.reduced.symm.pow_left 2).pow_right 2).dvd_of_dvd_mul_left hdvd1))
  let B : ℤ := b.num
  have hB_eq : b = (B : ℚ) := by
    have hbr := Rat.num_div_den b; rw [hb_int, Nat.cast_one, div_one] at hbr; exact hbr.symm
  have hTB : (T + 2) * (T - 2) = m * B ^ 2 := by
    have hq : (((T + 2) * (T - 2) : ℤ) : ℚ) = ((m * B ^ 2 : ℤ) : ℚ) := by
      rw [hB_eq] at hbm_rat; push_cast at hbm_rat ⊢; linear_combination -hbm_rat
    exact_mod_cast hq
  have hT_F : ((T : ℤ) : F) = algebraMap ℚ F (T : ℚ) := by simp
  refine ⟨T, B, hT_gt2, fun h0 ↦ by rw [h0] at hTB; nlinarith, hTB, ?_, ?_⟩ <;>
    [rw [add_sq, hε_sq]; rw [sub_sq, hε_sq]] <;> · push_cast; rw [← hT_F]; ring

private lemma legendreSym_two_or_neg_two_contra {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hquad : (∃ u : ZMod p, u ^ 2 = 2) ∧ (p % 8 = 5 ∨ p % 8 = 3) ∨
      (∃ u : ZMod p, u ^ 2 = -2) ∧ p % 8 = 7) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr hp2
  have hleg2 := legendreSym.at_two hp2; rw [ZMod.χ₈_nat_eq_if_mod_eight] at hleg2
  rcases hquad with ⟨⟨u, hu⟩, hp8⟩ | ⟨⟨u, hu⟩, hp8⟩
  · have hneg1 : legendreSym p (2 : ℕ) = -1 := by rcases hp8 with h | h <;> simp [hleg2, hodd, h]
    exact (legendreSym.eq_neg_one_iff' (p := p) (a := 2)).mp hneg1 ⟨u, by simpa [sq] using hu.symm⟩
  · have hlegm1 := legendreSym.at_neg_one hp2; rw [ZMod.χ₄_nat_eq_if_mod_four] at hlegm1
    have hp4 : p % 4 = 3 := by omega
    have hneg1 : legendreSym p (-2 : ℤ) = -1 := by
      rw [show (-2 : ℤ) = (-1) * 2 by ring, legendreSym.mul, hlegm1]
      simp [hleg2, hodd, hp4, hp8]
    exact (legendreSym.eq_neg_one_iff (p := p) (a := -2)).mp hneg1
      ⟨u, by simpa [sq] using hu.symm⟩

private lemma zmod_sq_eq_of_two_mul_sq_sub_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {A B u c : ℤ} (hB : (p : ℤ) ∣ B) (hdiff : A - B = 2 * c) (hA : A = 2 * u ^ 2) :
    (u : ZMod p) ^ 2 = (c : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := fun h0 ↦ hp2 (((Nat.dvd_prime Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp h0)).resolve_left hp.ne_one)
  have hBz : (B : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hB
  have hAz : (A : ZMod p) = (2 * c : ℤ) := by
    have h := congrArg (Int.cast (R := ZMod p)) hdiff
    push_cast at h ⊢; rw [hBz, sub_zero] at h; exact h
  rw [hA] at hAz; push_cast at hAz; exact mul_left_cancel₀ h2ne (by linear_combination hAz)

/-- For $m \mid 2 p_1 p_2$ divisible by $p_1 p_2$ with $p_1 \equiv 3 \text{ or } 5 \pmod 8$ and
$p_2 \equiv 7 \pmod 8$, the fundamental unit $\varepsilon_m > 1$ has norm $1$ and satisfies
$s_1 \varepsilon_m \in \mathbb{Q}(\sqrt{m})^{\times 2}$ for some
$s_1 \in \{p_1, p_2, 2 p_1, 2 p_2\}$. -/
theorem fundUnit_norm_and_square_class_of_mod_eight {p₁ p₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₁8 : p₁ % 8 = 5 ∨ p₁ % 8 = 3) (hp₂8 : p₂ % 8 = 7)
    {m : ℤ} (hm : 1 < m) (hsf : Squarefree m) (hp₁m : (p₁ : ℤ) ∣ m) (hp₂m : (p₂ : ℤ) ∣ m)
    (hm_dvd : m ∣ 2 * (p₁ : ℤ) * p₂) {ε : (𝓞 (quadraticSubfield m))ˣ}
    (hgen : Subgroup.closure {ε} ⊔ NumberField.Units.torsion (quadraticSubfield m) = ⊤)
    (hgt1 : 1 < ((ε : quadraticSubfield m) : ℂ).re) :
    Algebra.norm ℚ (ε : quadraticSubfield m) = 1 ∧
      ∃ s₁ : ℤ, (s₁ = p₁ ∨ s₁ = p₂ ∨ s₁ = 2 * p₁ ∨ s₁ = 2 * p₂) ∧
        IsSquare ((s₁ : quadraticSubfield m) * (ε : quadraticSubfield m)) := by
  let F := quadraticSubfield m
  obtain ⟨_, hmin, hgenQ, _, _, _, _, _⟩ := quadraticSubfield_coords hm hsf
  have hnorm_one : Algebra.norm ℚ (ε : F) = 1 :=
    (abs_eq (by norm_num : (0 : ℚ) ≤ 1) |>.mp (NumberField.Units.norm F ε)).resolve_right
      (TauCeti.NumberField.norm_ne_neg_one_of_mod_four_eq_three_of_dvd hmin hgenQ hsf
        (p := p₂) (by omega) hp₂m (ε : 𝓞 F))
  refine ⟨hnorm_one, ?_⟩
  obtain ⟨T, B, _, _, hTB, hε_add, hε_sub⟩ := fundUnit_trace_factorization hm hsf hgt1 hnorm_one
  obtain ⟨s₁, u₁, hs₁_sf, hu₁0, hu₁⟩ := Int.exists_squarefree_mul_sq (n := T + 2) (by omega)
  obtain ⟨s₂, u₂, hs₂_sf, hu₂0, hu₂⟩ := Int.exists_squarefree_mul_sq (n := T - 2) (by omega)
  have hs₁_pos : 0 < s₁ := by have := sq_pos_of_ne_zero hu₁0; nlinarith
  have hs₂_pos : 0 < s₂ := by have := sq_pos_of_ne_zero hu₂0; nlinarith
  let S₁ := s₁.natAbs; let S₂ := s₂.natAbs; let M := m.natAbs
  have hS₁_sf := Int.squarefree_natAbs.mpr hs₁_sf; have hS₂_sf := Int.squarefree_natAbs.mpr hs₂_sf
  have hM_sf := Int.squarefree_natAbs.mpr hsf
  have hS₁_pos : 0 < S₁ := Int.natAbs_pos.mpr hs₁_pos.ne'
  have hS₂_pos : 0 < S₂ := Int.natAbs_pos.mpr hs₂_pos.ne'
  have hM_pos : 0 < M := Int.natAbs_pos.mpr (by omega)
  have hp₁2 : p₁ ≠ 2 := by rcases hp₁8 with h | h <;> omega
  have hp₂2 : p₂ ≠ 2 := by omega
  have hMP : M ∣ 2 * (p₁ * p₂) := Int.natCast_dvd_natCast.mp <| by
    have hm' : (M : ℤ) = m := Int.natAbs_of_nonneg (by omega)
    rw [hm']; push_cast; rwa [mul_assoc] at hm_dvd
  have hnat_prod : S₁ * S₂ * (u₁.natAbs * u₂.natAbs) ^ 2 = M * B.natAbs ^ 2 := by
    have h1 : (s₁ * s₂) * (u₁ * u₂) ^ 2 = m * B ^ 2 := by rw [← hTB, hu₁, hu₂]; ring
    simpa [Int.natAbs_mul, Int.natAbs_pow, mul_assoc] using congrArg Int.natAbs h1
  have hnot_both : ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ (q ∣ S₁ ∧ q ∣ S₂) := fun q hq hq2 ⟨hd1, hd2⟩ ↦ by
    have hq4 : (q : ℤ) ∣ 4 := (show (T + 2) - (T - 2) = 4 by ring) ▸
      dvd_sub (hu₁ ▸ dvd_mul_of_dvd_left (Int.natCast_dvd.mpr hd1) _)
        (hu₂ ▸ dvd_mul_of_dvd_left (Int.natCast_dvd.mpr hd2) _)
    exact hq2 (((Nat.dvd_prime Nat.prime_two).mp (hq.dvd_of_dvd_pow (n := 2)
      (by simpa using Int.natCast_dvd_natCast.mp hq4))).resolve_left hq.ne_one)
  have hfac_mod : ∀ q : ℕ, q.Prime →
      (S₁.factorization q + S₂.factorization q) % 2 = M.factorization q % 2 := fun q _ ↦ by
    have hfac := congrArg (fun n : ℕ ↦ n.factorization q) hnat_prod
    rw [Nat.factorization_mul (mul_ne_zero hS₁_pos.ne' hS₂_pos.ne') (by positivity),
      Nat.factorization_mul hS₁_pos.ne' hS₂_pos.ne',
      Nat.factorization_mul hM_pos.ne' (by positivity), Nat.factorization_pow,
      Nat.factorization_pow] at hfac
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      at hfac; omega
  have hfac_eq : ∀ {n : ℕ}, Squarefree n → 0 < n → ∀ {q : ℕ}, q.Prime →
      n.factorization q = if q ∣ n then 1 else 0 := fun {n} hnsf hn {q} hq ↦ by
    by_cases hd : q ∣ n
    · have := hq.dvd_iff_one_le_factorization hn.ne' |>.mp hd
      have hlt : n.factorization q < 2 := by
        by_contra hge; exact hq.not_isUnit (hnsf q (by simpa [sq] using
          (Nat.pow_dvd_pow q (by omega : 2 ≤ n.factorization q)).trans (Nat.ordProj_dvd n q)))
      simp [hd]; omega
    · simp [hd, Nat.factorization_eq_zero_of_not_dvd hd]
  have hdvd_2P : ∀ {A B' : ℕ}, Squarefree A → 0 < A → Squarefree B' → 0 < B' →
      (∀ q : ℕ, q.Prime → (A.factorization q + B'.factorization q) % 2 = M.factorization q % 2) →
      (∀ q : ℕ, q.Prime → q ≠ 2 → ¬ (q ∣ A ∧ q ∣ B')) → A ∣ 2 * (p₁ * p₂) := by
    intro A B' hAsf hApos hBsf hBpos hfm hnb
    have h2P0 : 2 * (p₁ * p₂) ≠ 0 := mul_ne_zero two_ne_zero (mul_ne_zero hp₁.ne_zero hp₂.ne_zero)
    rw [← Nat.factorization_le_iff_dvd hApos.ne' h2P0]; intro q; by_cases hq : q.Prime
    · rw [hfac_eq hAsf hApos hq]; by_cases hqA : q ∣ A
      · simp only [hqA, ↓reduceIte]; apply hq.dvd_iff_one_le_factorization h2P0 |>.mp
        by_cases hq2 : q = 2
        · subst hq2; exact dvd_mul_right 2 _
        · have hm1 := hfm q hq
          rw [hfac_eq hAsf hApos hq, hfac_eq hBsf hBpos hq, hfac_eq hM_sf hM_pos hq] at hm1
          have hqB : ¬ q ∣ B' := fun h ↦ hnb q hq hq2 ⟨hqA, h⟩
          have hqM : q ∣ M := by
            by_contra hqM
            change ¬ q ∣ m.natAbs at hqM
            simp [hqA, hqB, hqM] at hm1
          exact hqM.trans hMP
      · simp [hqA]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
  have hS₂_dvd := hdvd_2P hS₂_sf hS₂_pos hS₁_sf hS₁_pos
    (fun q hq ↦ by rw [add_comm]; exact hfac_mod q hq)
    (fun q hq hq2 ⟨h1, h2⟩ ↦ hnot_both q hq hq2 ⟨h2, h1⟩)
  have hp_xor : ∀ {q : ℕ}, q.Prime → (q : ℤ) ∣ m → (q ∣ S₁ ↔ ¬ q ∣ S₂) := fun {q} hq hqm ↦ by
    have hm1 := hfac_mod q hq
    rw [hfac_eq hS₁_sf hS₁_pos hq, hfac_eq hS₂_sf hS₂_pos hq, hfac_eq hM_sf hM_pos hq] at hm1
    have hqM : q ∣ m.natAbs := Int.natCast_dvd.mp hqm
    dsimp only [S₁, S₂, M] at *; by_cases h1 : q ∣ s₁.natAbs <;> by_cases h2 : q ∣ s₂.natAbs <;>
      simp [h1, h2, hqM] at hm1 ⊢
  have hne_one : ∀ {s u : ℤ}, u ≠ 0 → (T + 2 = s * u ^ 2 ∨ T - 2 = s * u ^ 2) → s ≠ 1 := by
    rintro s u hu0 hTu rfl; have huF0 : (u : F) ≠ 0 := by exact_mod_cast hu0
    refine not_isSquare_fundUnit hm hgen hgt1 ((isSquare_coe_iff_isSquare ε).mp ?_)
    rcases hTu with hT1 | hT2 <;> [refine ⟨((ε : F) + 1) / (u : F), ?_⟩;
      refine ⟨((ε : F) - 1) / (u : F), ?_⟩]
    · have h1 : ((ε : F) + 1) ^ 2 = (u : F) ^ 2 * (ε : F) := by
        rw [hε_add, show ((T + 2 : ℤ) : F) = (u : F) ^ 2 by exact_mod_cast (by linarith)]
      field_simp [huF0]; linear_combination -h1
    · have h1 : ((ε : F) - 1) ^ 2 = (u : F) ^ 2 * (ε : F) := by
        rw [hε_sub, show ((T - 2 : ℤ) : F) = (u : F) ^ 2 by exact_mod_cast (by linarith)]
      field_simp [huF0]; linear_combination -h1
  have hx1 := hp_xor hp₁ hp₁m; have hx2 := hp_xor hp₂ hp₂m
  have hS₂_ne_small : S₂ ≠ 1 ∧ S₂ ≠ 2 := ⟨fun h ↦ hne_one hu₂0 (.inr hu₂) (by omega), fun h ↦ by
    have hp₂S1 : (p₂ : ℤ) ∣ T + 2 := hu₁ ▸ dvd_mul_of_dvd_left (Int.natCast_dvd.mpr
      (hx2.mpr (h ▸ fun h' ↦ hp₂2 ((Nat.dvd_prime Nat.prime_two).mp h' |>.resolve_left
        hp₂.ne_one)))) _
    exact legendreSym_two_or_neg_two_contra hp₂ hp₂2 (.inr ⟨⟨_, by
      simpa using zmod_sq_eq_of_two_mul_sq_sub_dvd hp₂ hp₂2 hp₂S1
        (by ring : (T - 2) - (T + 2) = 2 * (-2)) ((show s₂ = 2 by omega) ▸ hu₂)⟩, hp₂8⟩)⟩
  have hS₁_cases : S₁ = p₁ ∨ S₁ = p₂ ∨ S₁ = 2 * p₁ ∨ S₁ = 2 * p₂ := by
    have hnot_prod : ¬ (p₁ ∣ S₁ ∧ p₂ ∣ S₁) := fun ⟨hd1, hd2⟩ ↦ by
      have hn1 := hp₁.coprime_iff_not_dvd.mpr (hx1.mp hd1)
      have hn2 := hp₂.coprime_iff_not_dvd.mpr (hx2.mp hd2)
      have hS₂_2 : S₂ ∣ 2 := hn2.symm.dvd_of_dvd_mul_right (hn1.symm.dvd_of_dvd_mul_right
        (by convert hS₂_dvd using 1; ring))
      rcases (Nat.dvd_prime Nat.prime_two).mp hS₂_2 with h | h <;>
        [exact hS₂_ne_small.1 h; exact hS₂_ne_small.2 h]
    obtain ⟨a, b, ha, hb, hSab⟩ := Nat.dvd_mul.mp (hdvd_2P hS₁_sf hS₁_pos hS₂_sf hS₂_pos hfac_mod
      hnot_both)
    obtain ⟨c, d', hc, hd', rfl⟩ := Nat.dvd_mul.mp hb
    rcases (Nat.dvd_prime Nat.prime_two).mp ha with rfl | rfl <;>
      rcases (Nat.dvd_prime hp₁).mp hc with rfl | rfl <;>
      rcases (Nat.dvd_prime hp₂).mp hd' with rfl | rfl <;>
      (try simp only [one_mul, mul_one] at hSab)
    · exact absurd (by omega) (hne_one hu₁0 (.inl hu₁))
    · exact .inr (.inl hSab.symm)
    · exact .inl hSab.symm
    · exact absurd ⟨⟨d', hSab.symm⟩, ⟨c, hSab.symm.trans (mul_comm _ _)⟩⟩ hnot_prod
    · have hp₁S2 : (p₁ : ℤ) ∣ T - 2 := hu₂ ▸ dvd_mul_of_dvd_left (Int.natCast_dvd.mpr
        (by by_contra hnd; exact hp₁2 ((Nat.dvd_prime Nat.prime_two).mp
          (hSab ▸ hx1.mpr hnd) |>.resolve_left hp₁.ne_one))) _
      exact False.elim (legendreSym_two_or_neg_two_contra hp₁ hp₁2 (.inl ⟨⟨_, by
        simpa using zmod_sq_eq_of_two_mul_sq_sub_dvd hp₁ hp₁2 hp₁S2
          (by ring : (T + 2) - (T - 2) = 2 * 2) ((show s₁ = 2 by omega) ▸ hu₁)⟩, hp₁8⟩))
    · exact .inr (.inr (.inr hSab.symm))
    · exact .inr (.inr (.inl hSab.symm))
    · exact absurd ⟨⟨2 * d', by change s₁.natAbs = _; rw [← hSab]; ring⟩,
        ⟨2 * c, by change s₁.natAbs = _; rw [← hSab]; ring⟩⟩ hnot_prod
  refine ⟨s₁, ?_, ?_⟩
  · have hs₁_eq : s₁ = (S₁ : ℤ) := (Int.natAbs_of_nonneg hs₁_pos.le).symm
    rcases hS₁_cases with h | h | h | h <;> rw [hs₁_eq, h] <;> simp [mul_comm]
  · have h1 : ((ε : F) + 1) ^ 2 = ((u₁ : F) ^ 2) * ((s₁ : F) * (ε : F)) := by
      rw [hε_add, show ((T + 2 : ℤ) : F) = (s₁ : F) * (u₁ : F) ^ 2 by exact_mod_cast hu₁]; ring
    have huF0 : (u₁ : F) ≠ 0 := by exact_mod_cast hu₁0
    refine ⟨((ε : F) + 1) / (u₁ : F), ?_⟩; field_simp [huF0]; linear_combination -h1

end Papers.arxiv_1905_01225
