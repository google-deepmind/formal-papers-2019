module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hakop Hakopian, Harutyun Kloyan, "On the
   dimension of spaces of algebraic curves passing through $n$-independent nodes",
   arXiv:1903.10874 (v4), https://arxiv.org/abs/1903.10874. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Interpolation.PlaneInterpolation.Defs
public import PaperLib.NumericalAnalysis.Interpolation.PlaneInterpolation.MaximalCurves
public import Papers.arxiv_1903_10874.CurveUniqueness
public import Papers.arxiv_1903_10874.MainTheorem

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.Algebra.MvPolynomial.Units

/-!
# Application to the Gasca–Maeztu Conjecture (`4`-Node Lines)

Formalization of Corollary 4.1 (Section 4) and supporting algebraic, UFD, uniqueness, and
`2`-poised/`GC_2` reduction lemmas for lines passing through `4` nodes of an `n`-poised set from
Hakopian and Kloyan, *On the dimension of spaces of algebraic curves passing through
$n$-independent nodes* (`arXiv:1903.10874v4`), together with an explicit `10`-node `GC_3`
non-vacuity witness in `ℝ^2` whose `4`-node line is used by a `GC_2` subset of `6` nodes.

## Main declarations

* `Papers.arxiv_1903_10874.usesLine_not_eval_eq_zero`
* `Papers.arxiv_1903_10874.isLine_mul_isUnit`
* `Papers.arxiv_1903_10874.exists_two_lines_of_dvd_prod_lines`
* `Papers.arxiv_1903_10874.three_le_of_isPoised_of_card_on_line_eq_four`
* `Papers.arxiv_1903_10874.exists_four_vanishing_sub_one_of_four_usesLine`
* `Papers.arxiv_1903_10874.exists_six_usesLine_of_isMaximalCurve`
* `Papers.arxiv_1903_10874.false_of_seventh_usesLine_three`
* `Papers.arxiv_1903_10874.false_of_seventh_usesLine_of_two_maximal`
* `Papers.arxiv_1903_10874.isPoised_two_and_isGCSet_of_isMaximalCurve`
* `Papers.arxiv_1903_10874.card_usesLine_eq_six_of_card_on_line_eq_four_three`
* `Papers.arxiv_1903_10874.card_usesLine_eq_six_of_card_on_line_eq_four`
* `Papers.arxiv_1903_10874.isPoised_two_and_isGCSet_of_card_usesLine_eq_six`
* `Papers.arxiv_1903_10874.fiveLinesNodes`
* `Papers.arxiv_1903_10874.fiveLinesWitness_isGCSet`

## Source correspondence

* `main.tex` (`arXiv:1903.10874v4`), Section 4, Corollary 4.1.
-/

public section

namespace Papers.arxiv_1903_10874

open PaperLib.PlaneInterpolation Module

section BasicHelpers

/-- Any node `B` of an `n`-poised set `X` that uses a line `l` cannot lie on `l`. -/
theorem usesLine_not_eval_eq_zero {K : Type*} [Field K] {n : ℕ} {X : Finset (Fin 2 → K)}
    {B : Fin 2 → K} {l : MvPolynomial (Fin 2) K} (hused : UsesLine K n X B l) :
    MvPolynomial.eval B l ≠ 0 := fun h0 ↦ by
  obtain ⟨_, p, hp, q, hq⟩ := (usesLine_def K n X B l).mp hused
  have h1 := ((isFundamentalPoly_def K n X B p).mp hp).2.2.1
  rw [hq, map_mul, h0, zero_mul] at h1; exact zero_ne_one h1

/-- Multiplying a line by a unit in `K[x, y]` yields a line. -/
theorem isLine_mul_isUnit {K : Type*} [Field K] {l u : MvPolynomial (Fin 2) K}
    (hl : IsLine K l) (hu : IsUnit u) : IsLine K (u * l) := by
  have hl_ne := hl.ne_zero; rw [isLine_def] at hl ⊢
  rw [MvPolynomial.totalDegree_mul_of_isDomain hu.ne_zero hl_ne,
    (MvPolynomial.isUnit_iff_totalDegree_eq_zero hu.ne_zero).mp hu, zero_add, hl]

private lemma exists_subset_associated_prod_of_dvd_prod_lines {K : Type*} [Field K] {ι : Type*}
    (s : Finset ι) {f : ι → MvPolynomial (Fin 2) K} (hf : ∀ i ∈ s, IsLine K (f i))
    {q : MvPolynomial (Fin 2) K} (hdvd : q ∣ ∏ i ∈ s, f i) :
    ∃ t ⊆ s, Associated q (∏ i ∈ t, f i) := by
  classical
  induction s using Finset.induction_on generalizing q with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact ⟨∅, Finset.Subset.rfl, associated_one_iff_isUnit.mpr (isUnit_of_dvd_one hdvd)⟩
  | @insert a s has ih =>
    rw [Finset.prod_insert has] at hdvd
    have ha_line := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ i ∈ s, IsLine K (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    by_cases hfa : f a ∣ q
    · obtain ⟨q', rfl⟩ := hfa
      obtain ⟨t, hts, hass⟩ := ih hf_s ((mul_dvd_mul_iff_left ha_line.ne_zero).mp hdvd)
      refine ⟨insert a t, Finset.insert_subset_insert a hts, ?_⟩
      rw [Finset.prod_insert (fun h ↦ has (hts h))]; exact hass.mul_left (f a)
    · have hrel : IsRelPrime q (f a) := fun d hdq ⟨e, he⟩ ↦
        ((isLine_irreducible ha_line).isUnit_or_isUnit he).elim id fun ⟨u, hu⟩ ↦ by
          have hfad : f a ∣ d := ⟨(u⁻¹ : (MvPolynomial (Fin 2) K)ˣ), by
            rw [he, ← hu, mul_assoc, Units.mul_inv, mul_one]⟩
          exact False.elim (hfa (hfad.trans hdq))
      obtain ⟨t, hts, hass⟩ := ih hf_s (hrel.dvd_of_dvd_mul_left hdvd)
      exact ⟨t, hts.trans (Finset.subset_insert a s), hass⟩

private lemma totalDegree_prod_lines {K : Type*} [Field K] {ι : Type*} (s : Finset ι)
    {f : ι → MvPolynomial (Fin 2) K} (hf : ∀ i ∈ s, IsLine K (f i)) :
    (∏ i ∈ s, f i).totalDegree = s.card ∧ ∏ i ∈ s, f i ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    obtain ⟨hdeg, hne⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have ha := hf a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has,
      MvPolynomial.totalDegree_mul_of_isDomain ha.ne_zero hne, (isLine_def K (f a)).mp ha, hdeg]
    exact ⟨add_comm 1 s.card, mul_ne_zero ha.ne_zero hne⟩

/-- Any polynomial `q` of total degree `2` dividing a product of lines `∏ i, f i` factors as a
product of `2` lines. -/
theorem exists_two_lines_of_dvd_prod_lines {K : Type*} [Field K] {n : ℕ}
    {f : Fin n → MvPolynomial (Fin 2) K} (hf : ∀ i, IsLine K (f i))
    {q : MvPolynomial (Fin 2) K} (hq_deg : q.totalDegree = 2)
    (hdvd : q ∣ ∏ i : Fin n, f i) :
    ∃ g : Fin 2 → MvPolynomial (Fin 2) K, (∀ j, IsLine K (g j)) ∧ q = ∏ j : Fin 2, g j := by
  obtain ⟨t, -, u, hu⟩ :=
    exists_subset_associated_prod_of_dvd_prod_lines Finset.univ (fun i _ ↦ hf i) hdvd
  obtain ⟨ht_deg, _⟩ := totalDegree_prod_lines t (fun i _ ↦ hf i)
  have hq_ne : q ≠ 0 := by rintro rfl; simp at hq_deg
  have hu_ne : (u : MvPolynomial (Fin 2) K) ≠ 0 := u.isUnit.ne_zero
  have hmul := MvPolynomial.totalDegree_mul_of_isDomain hq_ne hu_ne
  rw [hu, ht_deg, hq_deg, (MvPolynomial.isUnit_iff_totalDegree_eq_zero hu_ne).mp u.isUnit,
    add_zero] at hmul
  let e : Fin 2 ≃ t := (Fintype.equivFinOfCardEq ((Fintype.card_coe t).trans hmul)).symm
  let g : Fin 2 → MvPolynomial (Fin 2) K :=
    fun j ↦ if j = 0 then (u⁻¹ : (MvPolynomial (Fin 2) K)ˣ) * f (e j).1 else f (e j).1
  refine ⟨g, fun j ↦ ?_, ?_⟩
  · by_cases hj : j = 0
    · simp only [g, hj, ↓reduceIte]; exact isLine_mul_isUnit (hf (e 0).1) u⁻¹.isUnit
    · simp only [g, hj, ↓reduceIte]; exact hf (e j).1
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hprod_t : ∏ i ∈ t, f i = f (e 0).1 * f (e 1).1 := by
      rw [← Finset.prod_coe_sort t f, ← Equiv.prod_comp e (fun i : t ↦ f i.1), Fin.prod_univ_two]
    have hq_eq : q = (∏ i ∈ t, f i) * (u⁻¹ : (MvPolynomial (Fin 2) K)ˣ) := by
      rw [← hu, mul_assoc, Units.mul_inv, mul_one]
    rw [Fin.prod_univ_two, hq_eq, hprod_t]; dsimp only [g]; simp only [↓reduceIte, h10]; ring

end BasicHelpers

section SectionFourLemmas

private lemma curveNodeBound_sub_three_add_two {n : ℕ} (hn : 3 ≤ n) :
    curveNodeBound n (n - 3) + 2 = planePolyDim n - 8 := by
  have h3 : planePolyDim 3 = 10 := by decide
  have hle : 10 ≤ planePolyDim n := h3 ▸ planePolyDim_strictMono.monotone hn
  rw [curveNodeBound_def, show n - (n - 3) = 3 by omega, h3]; omega

private lemma curveNodeBound_sub_three {n : ℕ} (hn : 3 ≤ n) :
    curveNodeBound n (n - 3) = planePolyDim n - 10 := by
  have h3 : planePolyDim 3 = 10 := by decide
  rw [curveNodeBound_def, show n - (n - 3) = 3 by omega, h3]

private lemma curveNodeBound_sub_four_add_two {n : ℕ} (hn : 4 ≤ n) :
    curveNodeBound n (n - 4) + 2 = planePolyDim n - 13 := by
  have h4 : planePolyDim 4 = 15 := by decide
  have hle : 15 ≤ planePolyDim n := h4 ▸ planePolyDim_strictMono.monotone hn
  rw [curveNodeBound_def, show n - (n - 4) = 4 by omega, h4]; omega

/-- If an `n`-poised set `X` has `4` nodes lying on a line `l`, then `3 ≤ n`. -/
theorem three_le_of_isPoised_of_card_on_line_eq_four {K : Type*} [Field K] [DecidableEq K] {n : ℕ}
    {X : Finset (Fin 2 → K)} (hX : IsPoised K n X) {l : MvPolynomial (Fin 2) K}
    (hl : IsLine K l)
    (hl_card : (X.filter fun A ↦ MvPolynomial.eval A l = 0).card = 4) : 3 ≤ n := by
  by_contra hn
  rcases eq_or_ne n 0 with rfl | hn0
  · have hle := Finset.card_le_card (Finset.filter_subset (fun A ↦ MvPolynomial.eval A l = 0) X)
    rw [hX.card_eq, planePolyDim_zero, hl_card] at hle; omega
  · have h1n := Nat.pos_of_ne_zero hn0
    have hle := card_subset_curve_le h1n hl.ne_zero hl
      (hX.isIndependent.subset (Finset.filter_subset _ _)) fun A hA ↦ (Finset.mem_filter.mp hA).2
    rw [curveNodeBound_one h1n, hl_card] at hle; omega

private lemma card_sdiff_on_line_usesLine {K : Type*} [Field K] [DecidableEq K] {n : ℕ}
    {X : Finset (Fin 2 → K)} (hX : IsPoised K n X) (hn : 3 ≤ n) {l : MvPolynomial (Fin 2) K}
    (hl_card : (X.filter fun A ↦ MvPolynomial.eval A l = 0).card = 4)
    {B : Finset (Fin 2 → K)} (hBX : B ⊆ X) (hB_card : B.card = 4)
    (hB_used : ∀ b ∈ B, UsesLine K n X b l) :
    (X \ ((X.filter fun A ↦ MvPolynomial.eval A l = 0) ∪ B)).card =
      curveNodeBound n (n - 3) + 2 := by
  have hdisj : Disjoint (X.filter fun A ↦ MvPolynomial.eval A l = 0) B :=
    Finset.disjoint_left.mpr fun a haA haB ↦
      usesLine_not_eval_eq_zero (hB_used a haB) (Finset.mem_filter.mp haA).2
  rw [Finset.card_sdiff_of_subset (Finset.union_subset (Finset.filter_subset _ _) hBX),
    hX.card_eq, Finset.card_union_of_disjoint hdisj, hl_card, hB_card,
    curveNodeBound_sub_three_add_two hn]

private lemma fundamentalPoly_eq_mul_line {K : Type*} [Field K] [DecidableEq K] {n : ℕ}
    {X : Finset (Fin 2 → K)} (hX : IsPoised K n X) {l : MvPolynomial (Fin 2) K}
    (hl : IsLine K l) (hl_card : (X.filter fun A ↦ MvPolynomial.eval A l = 0).card = 4)
    {μ : MvPolynomial (Fin 2) K} (hμ : IsMaximalCurve K n (n - 3) X μ)
    {A : Fin 2 → K} (hAX : A ∈ X) (hAμ : MvPolynomial.eval A μ ≠ 0)
    (hAl : MvPolynomial.eval A l ≠ 0)
    (hAμ_on : ∀ a ∈ X, MvPolynomial.eval a l = 0 → MvPolynomial.eval a μ ≠ 0) :
    ∃ q : MvPolynomial (Fin 2) K, fundamentalPoly n X A = μ * l * q := by
  rcases (isMaximalCurve_def K n (n - 3) X μ).mp hμ with ⟨hsub_le, _, _, hμ_ne, hμ_deg, _⟩
  obtain ⟨r, hr⟩ := ((hX.isMaximalCurve_iff_forall_dvd hsub_le hμ_ne hμ_deg).mp hμ) A hAX hAμ
  have hr_ne : r ≠ 0 := fun h ↦ by
    have h1 := (hX.fundamentalPoly_spec hAX).2.2.1
    rw [hr, h, mul_zero, map_zero] at h1; exact zero_ne_one h1
  have hr_deg : r.totalDegree ≤ 3 := by
    have hfp_deg := (MvPolynomial.mem_restrictTotalDegree (Fin 2) n _).mp
      (hX.fundamentalPoly_spec hAX).2.1
    have hmul := MvPolynomial.totalDegree_mul_of_isDomain hμ_ne hr_ne
    rw [← hr, hμ_deg] at hmul; omega
  have hrA : ∀ a ∈ (X.filter fun A ↦ MvPolynomial.eval A l = 0), MvPolynomial.eval a r = 0 :=
    fun a ha ↦ by
      obtain ⟨haX, hal⟩ := Finset.mem_filter.mp ha
      have hfp0 := (hX.fundamentalPoly_spec hAX).2.2.2 a haX (fun h ↦ hAl (h ▸ hal))
      rw [hr, map_mul, mul_eq_zero] at hfp0; exact hfp0.resolve_left (hAμ_on a haX hal)
  obtain ⟨q, hq⟩ := dvd_of_eval_eq_zero_on_line hl hr_deg (by omega)
    (fun a ha ↦ (Finset.mem_filter.mp ha).2) hrA
  exact ⟨q, by rw [hr, hq, mul_assoc]⟩

/-- Given `4` nodes `B ⊆ X` using `l`, `X' = X \ (A_set ∪ B)` has cardinality `d(n, n - 3) + 2`
and `4 ≤ finrank K (vanishingSubspace K (n - 1) X')`. -/
theorem exists_four_vanishing_sub_one_of_four_usesLine {K : Type*} [Field K] [DecidableEq K]
    {n : ℕ} {X : Finset (Fin 2 → K)} (hX : IsPoised K n X) (hn : 3 ≤ n)
    {l : MvPolynomial (Fin 2) K} (hl : IsLine K l)
    (hl_card : (X.filter fun A ↦ MvPolynomial.eval A l = 0).card = 4)
    {B : Finset (Fin 2 → K)} (hBX : B ⊆ X) (hB_card : B.card = 4)
    (hB_used : ∀ b ∈ B, UsesLine K n X b l) :
    let X' := X \ ((X.filter fun A ↦ MvPolynomial.eval A l = 0) ∪ B)
    X'.card = curveNodeBound n (n - 3) + 2 ∧
      4 ≤ finrank K (vanishingSubspace K (n - 1) X') := by
  intro X'
  refine ⟨card_sdiff_on_line_usesLine hX hn hl_card hBX hB_card hB_used, ?_⟩
  choose q hq using fun b : B ↦ ((hX.usesLine_iff).mp (hB_used b.1 b.2)).2.2
  have hq_deg : ∀ b : B, q b ∈ MvPolynomial.restrictTotalDegree (Fin 2) K (n - 1) := fun b ↦ by
    rw [MvPolynomial.mem_restrictTotalDegree]
    have hspec := hX.fundamentalPoly_spec (hBX b.2)
    have hfp_deg := (MvPolynomial.mem_restrictTotalDegree (Fin 2) n _).mp hspec.2.1
    have hq0 : q b ≠ 0 := fun h0 ↦ by
      have h1 := hspec.2.2.1; rw [hq b, h0, mul_zero, map_zero] at h1; exact zero_ne_one h1
    have hmul := MvPolynomial.totalDegree_mul_of_isDomain hl.ne_zero hq0
    rw [← hq b, (isLine_def K l).mp hl] at hmul; omega
  let v : B → vanishingSubspace K (n - 1) X' := fun b ↦
    ⟨⟨q b, hq_deg b⟩, (mem_vanishingSubspace_iff K).mpr fun x hx ↦ by
      obtain ⟨hxX, hx_not⟩ := Finset.mem_sdiff.mp hx
      have hfp0 := (hX.fundamentalPoly_spec (hBX b.2)).2.2.2 x hxX
        (fun h ↦ hx_not (Finset.mem_union_right _ (h ▸ b.2)))
      rw [hq b, map_mul, mul_eq_zero] at hfp0
      exact hfp0.resolve_left fun h0 ↦
        hx_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxX, h0⟩))⟩
  have hq_ind : LinearIndependent K (fun b : B ↦ q b) :=
    linearIndependent_iff'.mpr fun s c hsum b hbs ↦ by
      have hsum_poly : ∑ a ∈ s, c a • fundamentalPoly n X a.1 = 0 := by
        calc ∑ a ∈ s, c a • fundamentalPoly n X a.1
            = ∑ a ∈ s, l * (c a • q a) := Finset.sum_congr rfl fun a _ ↦ by
              rw [hq a, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]; ring
          _ = l * ∑ a ∈ s, c a • q a := by rw [← Finset.mul_sum]
          _ = 0 := by rw [hsum, mul_zero]
      have hev := congrArg (MvPolynomial.eval b.1) hsum_poly
      rw [map_sum, map_zero, Finset.sum_eq_single b] at hev
      · have h1 := (hX.fundamentalPoly_spec (hBX b.2)).2.2.1
        simpa [MvPolynomial.smul_eq_C_mul, h1] using hev
      · intro a _ hab
        have h0 := (hX.fundamentalPoly_spec (hBX a.2)).2.2.2 b.1 (hBX b.2)
          (fun h ↦ hab (Subtype.ext h.symm))
        simp [MvPolynomial.smul_eq_C_mul, h0]
      · exact fun hb ↦ absurd hbs hb
  let incl : vanishingSubspace K (n - 1) X' →ₗ[K] MvPolynomial (Fin 2) K :=
    (MvPolynomial.restrictTotalDegree (Fin 2) K (n - 1)).subtype.comp
      (vanishingSubspace K (n - 1) X').subtype
  have hle := (LinearIndependent.of_comp incl (show LinearIndependent K (incl ∘ v) from hq_ind))
    |>.fintype_card_le_finrank
  rwa [Fintype.card_coe, hB_card] at hle

/-- Passing from a maximal curve `μ` on `X' = X \ (A_set ∪ B)` to `IsMaximalCurve K n (n - 3) X μ`
and showing two additional nodes `C₁, C₂ ∈ X'` use `l`, giving `6` nodes `S` using `l` with
`X.filter (eval · μ = 0) = X \ (A_set ∪ S)`. -/
theorem exists_six_usesLine_of_isMaximalCurve {K : Type*} [Field K] [DecidableEq K] {n : ℕ}
    {X : Finset (Fin 2 → K)} (hX : IsPoised K n X) (hn : 3 ≤ n)
    {l : MvPolynomial (Fin 2) K} (hl : IsLine K l)
    (hl_card : (X.filter fun A ↦ MvPolynomial.eval A l = 0).card = 4)
    {B : Finset (Fin 2 → K)} (hBX : B ⊆ X) (hB_card : B.card = 4)
    (hB_used : ∀ b ∈ B, UsesLine K n X b l) {μ : MvPolynomial (Fin 2) K}
    (hμ : IsMaximalCurve K n (n - 3)
      (X \ ((X.filter fun A ↦ MvPolynomial.eval A l = 0) ∪ B)) μ) :
    IsMaximalCurve K n (n - 3) X μ ∧
      ∃ S ⊆ X, B ⊆ S ∧ S.card = 6 ∧ (∀ s ∈ S, UsesLine K n X s l) ∧
        ∀ x ∈ X, MvPolynomial.eval x μ ≠ 0 ↔
          x ∈ (X.filter fun A ↦ MvPolynomial.eval A l = 0) ∪ S := by
  let Aset := X.filter fun A ↦ MvPolynomial.eval A l = 0
  let X' := X \ (Aset ∪ B)
  have hX'_card := card_sdiff_on_line_usesLine hX hn hl_card hBX hB_card hB_used
  rcases (isMaximalCurve_def K n (n - 3) X' μ).mp hμ with ⟨hsub_le, _, _, hμ_ne, hμ_deg, hμ_nat⟩
  let Y' := X'.filter fun x ↦ MvPolynomial.eval x μ = 0
  let Y := X.filter fun x ↦ MvPolynomial.eval x μ = 0
  have hY'_card : Y'.card = curveNodeBound n (n - 3) := by
    rw [← natCard_subtype_eq_card_filter X' (fun x ↦ MvPolynomial.eval x μ = 0)]; exact hμ_nat
  have hY'_eq_Y : Y' = Y := Finset.eq_of_subset_of_card_le
    (Finset.filter_subset_filter _ Finset.sdiff_subset) (hY'_card ▸
      card_subset_curve_le hsub_le hμ_ne hμ_deg (hX.isIndependent.subset (Finset.filter_subset _ _))
        fun x hx ↦ (Finset.mem_filter.mp hx).2)
  have hY_card : Y.card = curveNodeBound n (n - 3) := hY'_eq_Y ▸ hY'_card
  have hμX : IsMaximalCurve K n (n - 3) X μ := (isMaximalCurve_def K n (n - 3) X μ).mpr
    ⟨hsub_le, hX.isIndependent, hY_card ▸ Finset.card_le_card (Finset.filter_subset _ _),
      hμ_ne, hμ_deg, by
      rw [natCard_subtype_eq_card_filter X (fun x ↦ MvPolynomial.eval x μ = 0)]; exact hY_card⟩
  let C := X'.filter fun x ↦ MvPolynomial.eval x μ ≠ 0
  have hC_card : C.card = 2 := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := X')
      (p := fun x ↦ MvPolynomial.eval x μ = 0)
    change Y'.card + C.card = X'.card at hsplit; rw [hY'_card, hX'_card] at hsplit; omega
  have hAμ_on : ∀ a ∈ X, MvPolynomial.eval a l = 0 → MvPolynomial.eval a μ ≠ 0 := by
    intro a haX hal h0
    have haY' : a ∈ Y' := hY'_eq_Y ▸ Finset.mem_filter.mpr ⟨haX, h0⟩
    exact (Finset.mem_sdiff.mp (Finset.filter_subset _ _ haY')).2
      (Finset.mem_union_left B (Finset.mem_filter.mpr ⟨haX, hal⟩))
  have hC_used : ∀ c ∈ C, UsesLine K n X c l := fun c hc ↦ by
    obtain ⟨hcX', hcμ⟩ := Finset.mem_filter.mp hc
    have hcX := (Finset.mem_sdiff.mp hcX').1
    have hcl : MvPolynomial.eval c l ≠ 0 := fun h0 ↦
      (Finset.mem_sdiff.mp hcX').2 (Finset.mem_union_left B (Finset.mem_filter.mpr ⟨hcX, h0⟩))
    obtain ⟨q, hq⟩ := fundamentalPoly_eq_mul_line hX hl hl_card hμX hcX hcμ hcl hAμ_on
    exact (hX.usesLine_iff).mpr ⟨hcX, hl, ⟨μ * q, by rw [hq]; ring⟩⟩
  have hBC_disj : Disjoint B C := Finset.disjoint_left.mpr fun _ hbB hbC ↦
    (Finset.mem_sdiff.mp (Finset.filter_subset _ _ hbC)).2 (Finset.mem_union_right _ hbB)
  refine ⟨hμX, B ∪ C,
    Finset.union_subset hBX ((Finset.filter_subset _ _).trans Finset.sdiff_subset),
    Finset.subset_union_left, by rw [Finset.card_union_of_disjoint hBC_disj, hB_card, hC_card],
    fun s hs ↦ (Finset.mem_union.mp hs).elim (hB_used s) (hC_used s), fun x hx ↦ ⟨fun hxμ ↦ ?_,
    fun hxAS hxμ0 ↦ ?_⟩⟩
  · by_cases hxAB : x ∈ Aset ∪ B
    · exact (Finset.mem_union.mp hxAB).elim (Finset.mem_union_left _)
        (fun h ↦ Finset.mem_union_right _ (Finset.mem_union_left _ h))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hx, hxAB⟩, hxμ⟩))
  · have hxY' : x ∈ Y' := hY'_eq_Y ▸ Finset.mem_filter.mpr ⟨hx, hxμ0⟩
    have hx_not := (Finset.mem_sdiff.mp (Finset.filter_subset _ _ hxY')).2
    rcases Finset.mem_union.mp hxAS with hxA | hxS
    · exact hx_not (Finset.mem_union_left _ hxA)
    · exact (Finset.mem_union.mp hxS).elim (fun hxB ↦ hx_not (Finset.mem_union_right _ hxB))
        (fun hxC ↦ (Finset.mem_filter.mp hxC).2 hxμ0)

/-- At `n = 3`, a `0`-maximal curve `μ` on `X` vanishes nowhere on `X`, so no `D ∈ X \ S` can
use `l`. -/
theorem false_of_seventh_usesLine_three {K : Type*} [Field K] [DecidableEq K]
    {X : Finset (Fin 2 → K)} {l : MvPolynomial (Fin 2) K} {S : Finset (Fin 2 → K)}
    {μ : MvPolynomial (Fin 2) K} (hμ : IsMaximalCurve K 3 0 X μ)
    (hμ_iff : ∀ x ∈ X, MvPolynomial.eval x μ ≠ 0 ↔
      x ∈ (X.filter fun A ↦ MvPolynomial.eval A l = 0) ∪ S)
    {D : Fin 2 → K} (hDX : D ∈ X) (hDS : D ∉ S) (hD_used : UsesLine K 3 X D l) : False := by
  have hDμ : MvPolynomial.eval D μ = 0 := by_contra fun hne ↦
    (Finset.mem_union.mp ((hμ_iff D hDX).mp hne)).elim
      (fun hA ↦ usesLine_not_eval_eq_zero hD_used (Finset.mem_filter.mp hA).2) hDS
  have hY_card : (X.filter fun x ↦ MvPolynomial.eval x μ = 0).card = 0 := by
    rw [← natCard_subtype_eq_card_filter X (fun x ↦ MvPolynomial.eval x μ = 0)]
    simpa using ((isMaximalCurve_def K 3 0 X μ).mp hμ).2.2.2.2.2
  have hDY : D ∈ X.filter fun x ↦ MvPolynomial.eval x μ = 0 := Finset.mem_filter.mpr ⟨hDX, hDμ⟩
  rw [Finset.card_eq_zero.mp hY_card] at hDY; exact Finset.notMem_empty D hDY

/-- For `4 ≤ n`, comparing maximal curves `μ` and `μ'` for `S` and `insert D B₀` (`B₀ ⊆ S`,
`B₀.card = 3`) via uniqueness through `d(n, n - 4) + 2` nodes rules out a seventh node `D`. -/
theorem false_of_seventh_usesLine_of_two_maximal {K : Type*} [Field K] [DecidableEq K]
    {n : ℕ} (hn4 : 4 ≤ n) {X : Finset (Fin 2 → K)} (hX : IsPoised K n X)
    {l : MvPolynomial (Fin 2) K} (hl : IsLine K l)
    (hl_card : (X.filter fun A ↦ MvPolynomial.eval A l = 0).card = 4)
    {S : Finset (Fin 2 → K)} (hSX : S ⊆ X) (hS_used : ∀ s ∈ S, UsesLine K n X s l)
    {μ : MvPolynomial (Fin 2) K} (hμ : IsMaximalCurve K n (n - 3) X μ)
    (hμ_iff : ∀ x ∈ X, MvPolynomial.eval x μ ≠ 0 ↔
      x ∈ (X.filter fun A ↦ MvPolynomial.eval A l = 0) ∪ S)
    {D : Fin 2 → K} (hDX : D ∈ X) (hDS : D ∉ S) (hD_used : UsesLine K n X D l)
    {B₀ : Finset (Fin 2 → K)} (hB₀S : B₀ ⊆ S) (hB₀_card : B₀.card = 3)
    {μ' : MvPolynomial (Fin 2) K}
    (hμ' : IsMaximalCurve K n (n - 3)
      (X \ ((X.filter fun A ↦ MvPolynomial.eval A l = 0) ∪ insert D B₀)) μ') : False := by
  let Aset := X.filter fun A ↦ MvPolynomial.eval A l = 0
  have hDμ : MvPolynomial.eval D μ = 0 := by_contra fun hne ↦
    (Finset.mem_union.mp ((hμ_iff D hDX).mp hne)).elim
      (fun h ↦ usesLine_not_eval_eq_zero hD_used (Finset.mem_filter.mp h).2) hDS
  let B' := insert D B₀
  have hB'X : B' ⊆ X := Finset.insert_subset_iff.mpr ⟨hDX, hB₀S.trans hSX⟩
  have hB'_card : B'.card = 4 := by
    rw [Finset.card_insert_of_notMem (fun h ↦ hDS (hB₀S h)), hB₀_card]
  have hB'_used : ∀ b ∈ B', UsesLine K n X b l := fun b hb ↦
    (Finset.mem_insert.mp hb).elim (fun e ↦ e ▸ hD_used) (fun hb₀ ↦ hS_used b (hB₀S hb₀))
  obtain ⟨hμ'X, S', _, hB'S', hS'_card, _, hμ'_iff⟩ :=
    exists_six_usesLine_of_isMaximalCurve hX (by omega) hl hl_card hB'X hB'_card hB'_used hμ'
  let Y := X.filter fun x ↦ MvPolynomial.eval x μ = 0
  let Y' := X.filter fun x ↦ MvPolynomial.eval x μ' = 0
  have hY_card : Y.card = planePolyDim n - 10 := by
    rw [← natCard_subtype_eq_card_filter X (fun x ↦ MvPolynomial.eval x μ = 0),
      ((isMaximalCurve_def K n (n - 3) X μ).mp hμ).2.2.2.2.2, curveNodeBound_sub_three (by omega)]
  have hsub_YY' : Y \ Y' ⊆ S' \ B₀ := fun x hx ↦ by
    obtain ⟨hxY, hx_not_Y'⟩ := Finset.mem_sdiff.mp hx
    have hxX := (Finset.mem_filter.mp hxY).1
    have hx_not_AS : x ∉ Aset ∪ S := fun h ↦ (hμ_iff x hxX).mpr h (Finset.mem_filter.mp hxY).2
    have hxμ' : MvPolynomial.eval x μ' ≠ 0 := fun h0 ↦ hx_not_Y' (Finset.mem_filter.mpr ⟨hxX, h0⟩)
    exact Finset.mem_sdiff.mpr ⟨((Finset.mem_union.mp ((hμ'_iff x hxX).mp hxμ')).resolve_left
      fun hxA ↦ hx_not_AS (Finset.mem_union_left S hxA)),
      fun hxB ↦ hx_not_AS (Finset.mem_union_right Aset (hB₀S hxB))⟩
  have hdiff_le : (Y \ Y').card ≤ 3 := (Finset.card_le_card hsub_YY').trans (by
    rw [Finset.card_sdiff_of_subset ((Finset.subset_insert D B₀).trans hB'S'),
      hS'_card, hB₀_card])
  have hYY'_ge : curveNodeBound n (n - 4) + 2 ≤ (Y ∩ Y').card := by
    have hcard_split := Finset.card_inter_add_card_sdiff Y Y'
    rw [hY_card] at hcard_split; rw [curveNodeBound_sub_four_add_two hn4]; omega
  obtain ⟨Z₀, hZ₀_sub, hZ₀_card⟩ := Finset.exists_subset_card_eq hYY'_ge
  rcases (isMaximalCurve_def K n (n - 3) X μ).mp hμ with ⟨_, _, _, hμ_ne, hμ_deg, _⟩
  rcases (isMaximalCurve_def K n (n - 3) X μ').mp hμ'X with ⟨_, _, _, hμ'_ne, hμ'_deg, _⟩
  obtain ⟨c, _, hc⟩ := unique_curve_of_card_eq_curveNodeBound_add_two (k := n - 3) (by omega)
    (hX.isIndependent.subset
      (hZ₀_sub.trans (Finset.inter_subset_left.trans (Finset.filter_subset _ _))))
    (by rwa [show n - 3 - 1 = n - 4 by omega]) hμ_ne hμ_deg.le
    (fun z hz ↦ (Finset.mem_filter.mp (Finset.mem_inter.mp (hZ₀_sub hz)).1).2)
    hμ'_ne hμ'_deg.le (fun z hz ↦ (Finset.mem_filter.mp (Finset.mem_inter.mp (hZ₀_sub hz)).2).2)
  exact ((hμ'_iff D hDX).mpr (Finset.mem_union_right _
    (hB'S' (Finset.mem_insert_self D B₀)))) (by rw [hc, map_mul, hDμ, mul_zero])

/-- **Moreover / Furthermore**: if `S = X.filter (UsesLine · l)` has `6` nodes and `μ` is a
maximal curve of degree `n - 3` avoiding `A_set ∪ S`, then `S` is `2`-poised and `GC_n` descends
to `GC_2`. -/
theorem isPoised_two_and_isGCSet_of_isMaximalCurve {K : Type*} [Field K] [DecidableEq K] {n : ℕ}
    {X : Finset (Fin 2 → K)} (hX : IsPoised K n X) (hn : 3 ≤ n)
    {l : MvPolynomial (Fin 2) K} (hl : IsLine K l)
    (hl_card : (X.filter fun A ↦ MvPolynomial.eval A l = 0).card = 4)
    {S : Finset (Fin 2 → K)} (hSX : S ⊆ X) (hS_card : S.card = 6)
    (hS_used : ∀ s ∈ S, UsesLine K n X s l) {μ : MvPolynomial (Fin 2) K}
    (hμ : IsMaximalCurve K n (n - 3) X μ)
    (hμ_iff : ∀ x ∈ X, MvPolynomial.eval x μ ≠ 0 ↔
      x ∈ (X.filter fun A ↦ MvPolynomial.eval A l = 0) ∪ S) :
    IsPoised K 2 S ∧ (IsGCSet K n X → IsGCSet K 2 S) := by
  rcases (isMaximalCurve_def K n (n - 3) X μ).mp hμ with ⟨_, _, _, hμ_ne, hμ_deg, _⟩
  have hq_ex : ∀ A : S, ∃ q : MvPolynomial (Fin 2) K,
      fundamentalPoly n X A.1 = μ * l * q ∧ q ≠ 0 ∧ q.totalDegree ≤ 2 ∧
        MvPolynomial.eval A.1 q ≠ 0 ∧
        IsFundamentalPoly K 2 S A.1 (MvPolynomial.C (MvPolynomial.eval A.1 q)⁻¹ * q) := by
    intro A; have hAX := hSX A.2
    obtain ⟨q, hfp_eq⟩ := fundamentalPoly_eq_mul_line hX hl hl_card hμ hAX
      ((hμ_iff A.1 hAX).mpr (Finset.mem_union_right _ A.2))
      (usesLine_not_eval_eq_zero (hS_used A.1 A.2)) fun a haX hal ↦
        (hμ_iff a haX).mpr (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haX, hal⟩))
    have hq_ne : q ≠ 0 := fun h ↦ by
      have h1 := (hX.fundamentalPoly_spec hAX).2.2.1
      rw [hfp_eq, h, mul_zero, map_zero] at h1; exact zero_ne_one h1
    have hq_deg : q.totalDegree ≤ 2 := by
      have hfp_deg := (MvPolynomial.mem_restrictTotalDegree (Fin 2) n _).mp
        (hX.fundamentalPoly_spec hAX).2.1
      have hmul₁ := MvPolynomial.totalDegree_mul_of_isDomain (mul_ne_zero hμ_ne hl.ne_zero) hq_ne
      have hmul₂ := MvPolynomial.totalDegree_mul_of_isDomain hμ_ne hl.ne_zero
      rw [← hfp_eq, hmul₂, hμ_deg, (isLine_def K l).mp hl] at hmul₁; omega
    have hqA_ne : MvPolynomial.eval A.1 q ≠ 0 := fun h0 ↦ by
      have h1 := (hX.fundamentalPoly_spec hAX).2.2.1
      rw [hfp_eq, map_mul, h0, mul_zero] at h1; exact zero_ne_one h1
    refine ⟨q, hfp_eq, hq_ne, hq_deg, hqA_ne, A.2, ?_, by simp [inv_mul_cancel₀ hqA_ne], ?_⟩
    · rw [MvPolynomial.mem_restrictTotalDegree, ← MvPolynomial.smul_eq_C_mul]
      exact (MvPolynomial.totalDegree_smul_le _ _).trans hq_deg
    · intro B hBS hBA; have hBX := hSX hBS
      have hfp0 := (hX.fundamentalPoly_spec hAX).2.2.2 B hBX hBA
      rw [hfp_eq, map_mul, map_mul, mul_eq_zero, mul_eq_zero] at hfp0
      simp [hfp0.resolve_left (fun h ↦ h.elim ((hμ_iff B hBX).mpr (Finset.mem_union_right _ hBS))
        (usesLine_not_eval_eq_zero (hS_used B hBS)))]
  have hS_poised : IsPoised K 2 S := isPoised_iff_isIndependent_and_card.mpr
    ⟨fun A hA ↦ let ⟨_, _, _, _, _, hfp⟩ := hq_ex ⟨A, hA⟩; ⟨_, hfp⟩, by rw [hS_card]; decide⟩
  refine ⟨hS_poised, fun hgc ↦ isGCSet_iff_fundamentalPoly.mpr ⟨hS_poised, fun A hA ↦ ?_⟩⟩
  obtain ⟨q, hfp_eq, hq_ne, _, hqA_ne, hfp2⟩ := hq_ex ⟨A, hA⟩
  obtain ⟨f, hf_line, hf_prod⟩ := (isGCSet_iff_fundamentalPoly.mp hgc).2 A (hSX hA)
  obtain ⟨hprod_deg, _⟩ := totalDegree_prod_lines Finset.univ (fun i _ ↦ hf_line i)
  have hq_deg : q.totalDegree = 2 := by
    have hmul₁ := MvPolynomial.totalDegree_mul_of_isDomain (mul_ne_zero hμ_ne hl.ne_zero) hq_ne
    have hmul₂ := MvPolynomial.totalDegree_mul_of_isDomain hμ_ne hl.ne_zero
    rw [← hfp_eq, hf_prod, show (∏ i : Fin n, f i).totalDegree = n by simpa using hprod_deg,
      hmul₂, hμ_deg, (isLine_def K l).mp hl] at hmul₁; omega
  let c : K := (MvPolynomial.eval A q)⁻¹; have hc_ne := inv_ne_zero hqA_ne
  have hp2_eq : fundamentalPoly 2 S A = MvPolynomial.C c * q :=
    (hS_poised.eq_fundamentalPoly hA hfp2).symm
  have hp2_deg : (fundamentalPoly 2 S A).totalDegree = 2 := by
    rw [hp2_eq, MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.C_ne_zero.mpr hc_ne) hq_ne,
      MvPolynomial.totalDegree_C, zero_add, hq_deg]
  have hp2_dvd : fundamentalPoly 2 S A ∣ ∏ i : Fin n, f i := by
    rw [← hf_prod, hfp_eq, hp2_eq]; refine ⟨MvPolynomial.C c⁻¹ * (μ * l), ?_⟩
    calc μ * l * q
        = (MvPolynomial.C c⁻¹ * MvPolynomial.C c) * (μ * l * q) := by
          rw [← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul]
      _ = (MvPolynomial.C c * q) * (MvPolynomial.C c⁻¹ * (μ * l)) := by ring
  exact exists_two_lines_of_dvd_prod_lines hf_line hp2_deg hp2_dvd

/-- Corollary 4.1 specialized to `n = 3` (proved without `MainTheorem`, using `μ = 1`). -/
theorem card_usesLine_eq_six_of_card_on_line_eq_four_three {K : Type*} [Field K] [DecidableEq K]
    {X : Finset (Fin 2 → K)} (hX : IsPoised K 3 X) {l : MvPolynomial (Fin 2) K} (hl : IsLine K l)
    (hl_card : (X.filter fun A ↦ MvPolynomial.eval A l = 0).card = 4)
    (hused : 4 ≤ Nat.card {B : X // UsesLine K 3 X B.1 l}) :
    Nat.card {B : X // UsesLine K 3 X B.1 l} = 6 ∧
      ∃ S : Finset (Fin 2 → K), (∀ B, B ∈ S ↔ B ∈ X ∧ UsesLine K 3 X B l) ∧
        IsPoised K 2 S ∧ (IsGCSet K 3 X → IsGCSet K 2 S) := by
  classical
  let S := X.filter fun B ↦ UsesLine K 3 X B l
  have hused' : 4 ≤ S.card := by
    rwa [← natCard_subtype_eq_card_filter X (fun B ↦ UsesLine K 3 X B l)]
  obtain ⟨B, hBS, hB_card⟩ := Finset.exists_subset_card_eq hused'
  have hBX := hBS.trans (Finset.filter_subset _ _)
  have hB_used : ∀ b ∈ B, UsesLine K 3 X b l := fun b hb ↦ (Finset.mem_filter.mp (hBS hb)).2
  let X' := X \ ((X.filter fun A ↦ MvPolynomial.eval A l = 0) ∪ B)
  have hμ : IsMaximalCurve K 3 0 X' 1 := (isMaximalCurve_def K 3 0 X' 1).mpr
    ⟨Nat.zero_le 3, hX.isIndependent.subset Finset.sdiff_subset, by simp, one_ne_zero,
      MvPolynomial.totalDegree_one, by
      rw [natCard_subtype_eq_card_filter X'
        (fun x ↦ MvPolynomial.eval x (1 : MvPolynomial _ K) = 0)]; simp⟩
  obtain ⟨hμX, S', hS'X, _, hS'_card, hS'_used, hμ_iff⟩ :=
    exists_six_usesLine_of_isMaximalCurve hX le_rfl hl hl_card hBX hB_card hB_used hμ
  have hSS' : S = S' := Finset.Subset.antisymm
    (fun D hD ↦ by_contra fun hDS' ↦ false_of_seventh_usesLine_three hμX hμ_iff
      (Finset.filter_subset _ _ hD) hDS' (Finset.mem_filter.mp hD).2)
    (fun s hs ↦ Finset.mem_filter.mpr ⟨hS'X hs, hS'_used s hs⟩)
  refine ⟨?_, S', fun D ↦ by rw [← hSS']; simp [S],
    isPoised_two_and_isGCSet_of_isMaximalCurve hX le_rfl hl hl_card hS'X hS'_card hS'_used hμX
      hμ_iff⟩
  rw [natCard_subtype_eq_card_filter X (fun B ↦ UsesLine K 3 X B l)]
  change S.card = 6; rw [hSS', hS'_card]

private lemma exists_isMaximalCurve_of_four_usesLine {K : Type*} [Field K] [DecidableEq K]
    {n : ℕ} (hn4 : 4 ≤ n) {X : Finset (Fin 2 → K)} (hX : IsPoised K n X)
    {l : MvPolynomial (Fin 2) K} (hl : IsLine K l)
    (hl_card : (X.filter fun A ↦ MvPolynomial.eval A l = 0).card = 4)
    {B : Finset (Fin 2 → K)} (hBX : B ⊆ X) (hB_card : B.card = 4)
    (hB_used : ∀ b ∈ B, UsesLine K n X b l) :
    ∃ μ : MvPolynomial (Fin 2) K, IsMaximalCurve K n (n - 3)
      (X \ ((X.filter fun A ↦ MvPolynomial.eval A l = 0) ∪ B)) μ := by
  let X' := X \ ((X.filter fun A ↦ MvPolynomial.eval A l = 0) ∪ B)
  obtain ⟨_, h4_le⟩ :=
    exists_four_vanishing_sub_one_of_four_usesLine hX (by omega) hl hl_card hBX hB_card hB_used
  have hX'_ind := hX.isIndependent.subset (Finset.sdiff_subset : X' ⊆ X)
  have hcard' : X'.card = curveNodeBound n ((n - 1) - 2) + 2 := by
    rwa [show n - 1 - 2 = n - 3 by omega]
  have hle4 := finrank_vanishingSubspace_le_four_of_card_eq (k := n - 1) (by omega) (by omega)
    hX'_ind hcard'
  obtain ⟨μ, hμ⟩ := (finrank_vanishingSubspace_eq_four_iff_exists_isMaximalCurve (k := n - 1)
    (by omega) (by omega) hX'_ind hcard').mp (le_antisymm hle4 h4_le)
  rw [show n - 1 - 2 = n - 3 by omega] at hμ; exact ⟨μ, hμ⟩

/-- **Corollary 4.1** (`main.tex`, Section 4): if an `n`-poised set `X` has
`4` nodes on a line `l` and at least `4` nodes of `X` use `l`, then `l` is used by `6` nodes of
`X`, those `6` nodes form a `2`-poised set, and if `X` is a `GC_n` set they form a `GC_2` set. -/
theorem card_usesLine_eq_six_of_card_on_line_eq_four {K : Type*} [Field K] [DecidableEq K]
    {n : ℕ} {X : Finset (Fin 2 → K)} (hX : IsPoised K n X) {l : MvPolynomial (Fin 2) K}
    (hl : IsLine K l)
    (hl_card : (X.filter fun A ↦ MvPolynomial.eval A l = 0).card = 4)
    (hused : 4 ≤ Nat.card {B : X // UsesLine K n X B.1 l}) :
    Nat.card {B : X // UsesLine K n X B.1 l} = 6 ∧
      ∃ S : Finset (Fin 2 → K), (∀ B, B ∈ S ↔ B ∈ X ∧ UsesLine K n X B l) ∧
        IsPoised K 2 S ∧ (IsGCSet K n X → IsGCSet K 2 S) := by
  have hn3 : 3 ≤ n := three_le_of_isPoised_of_card_on_line_eq_four hX hl hl_card
  rcases eq_or_ne n 3 with rfl | hn3'
  · exact card_usesLine_eq_six_of_card_on_line_eq_four_three hX hl hl_card hused
  have hn4 : 4 ≤ n := by omega
  classical
  let S := X.filter fun B ↦ UsesLine K n X B l
  have hused' : 4 ≤ S.card := by
    rwa [← natCard_subtype_eq_card_filter X (fun B ↦ UsesLine K n X B l)]
  obtain ⟨B, hBS, hB_card⟩ := Finset.exists_subset_card_eq hused'
  have hBX := hBS.trans (Finset.filter_subset _ _)
  have hB_used : ∀ b ∈ B, UsesLine K n X b l := fun b hb ↦ (Finset.mem_filter.mp (hBS hb)).2
  obtain ⟨μ, hμ⟩ := exists_isMaximalCurve_of_four_usesLine hn4 hX hl hl_card hBX hB_card hB_used
  obtain ⟨hμX, S', hS'X, _, hS'_card, hS'_used, hμ_iff⟩ :=
    exists_six_usesLine_of_isMaximalCurve hX hn3 hl hl_card hBX hB_card hB_used hμ
  have hSS' : S = S' := Finset.Subset.antisymm
    (fun D hD ↦ by_contra fun hDS' ↦ by
      obtain ⟨B₀, hB₀S', hB₀_card⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ S'.card)
      have hB'X := Finset.insert_subset_iff.mpr ⟨Finset.filter_subset _ _ hD, hB₀S'.trans hS'X⟩
      have hB'_card : (insert D B₀).card = 4 := by
        rw [Finset.card_insert_of_notMem (fun h ↦ hDS' (hB₀S' h)), hB₀_card]
      have hB'_used : ∀ b ∈ insert D B₀, UsesLine K n X b l := fun b hb ↦
        (Finset.mem_insert.mp hb).elim (fun e ↦ e ▸ (Finset.mem_filter.mp hD).2)
          (fun h ↦ hS'_used b (hB₀S' h))
      obtain ⟨μ', hμ'⟩ :=
        exists_isMaximalCurve_of_four_usesLine hn4 hX hl hl_card hB'X hB'_card hB'_used
      exact false_of_seventh_usesLine_of_two_maximal hn4 hX hl hl_card hS'X hS'_used hμX hμ_iff
        (Finset.filter_subset _ _ hD) hDS' (Finset.mem_filter.mp hD).2 hB₀S' hB₀_card hμ')
    (fun s hs ↦ Finset.mem_filter.mpr ⟨hS'X hs, hS'_used s hs⟩)
  refine ⟨?_, S', fun D ↦ by rw [← hSS']; simp [S],
    isPoised_two_and_isGCSet_of_isMaximalCurve hX hn3 hl hl_card hS'X hS'_card hS'_used hμX
      hμ_iff⟩
  rw [natCard_subtype_eq_card_filter X (fun B ↦ UsesLine K n X B l)]
  change S.card = 6; rw [hSS', hS'_card]

/-- **Corollary 4.1 (Moreover / Furthermore)**: if `l` passes through `4` nodes of an
`n`-poised set `X` and is used by `6` nodes of `X`, then those `6` nodes form a `2`-poised set,
and if `X` is a `GC_n` set then they form a `GC_2` set. -/
theorem isPoised_two_and_isGCSet_of_card_usesLine_eq_six {K : Type*} [Field K] [DecidableEq K]
    {n : ℕ} {X : Finset (Fin 2 → K)} (hX : IsPoised K n X) {l : MvPolynomial (Fin 2) K}
    (hl : IsLine K l)
    (hl_card : (X.filter fun A ↦ MvPolynomial.eval A l = 0).card = 4)
    (hused6 : Nat.card {B : X // UsesLine K n X B.1 l} = 6) :
    ∃ S : Finset (Fin 2 → K), (∀ B, B ∈ S ↔ B ∈ X ∧ UsesLine K n X B l) ∧
      IsPoised K 2 S ∧ (IsGCSet K n X → IsGCSet K 2 S) :=
  (card_usesLine_eq_six_of_card_on_line_eq_four hX hl hl_card (by omega)).2

end SectionFourLemmas

section WitnessGC3

private noncomputable def wLin (a b c : ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 - MvPolynomial.C c

private noncomputable def wLine (i : Fin 5) : MvPolynomial (Fin 2) ℝ :=
  match i with
  | 0 => MvPolynomial.X 1
  | 1 => MvPolynomial.X 0
  | 2 => wLin 1 1 1
  | 3 => wLin 2 1 4
  | 4 => wLin 1 3 6

private noncomputable def wPt (i j : Fin 5) : Fin 2 → ℝ :=
  match i, j with
  | 0, 1 => ![0, 0]
  | 0, 2 => ![1, 0]
  | 0, 3 => ![2, 0]
  | 0, 4 => ![6, 0]
  | 1, 2 => ![0, 1]
  | 1, 3 => ![0, 4]
  | 1, 4 => ![0, 2]
  | 2, 3 => ![3, -2]
  | 2, 4 => ![-3 / 2, 5 / 2]
  | 3, 4 => ![6 / 5, 8 / 5]
  | _, _ => ![0, 0]

private abbrev WPair := {p : Fin 5 × Fin 5 // p.1 < p.2}

private lemma totalDegree_linear_form {a b c : ℝ} (ha : a ≠ 0) : IsLine ℝ (wLin a b c) := by
  rw [isLine_def]
  have h00 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h ↦ by
    have := DFunLike.congr_fun h 0; simp at this
  refine le_antisymm ((MvPolynomial.totalDegree_sub _ _).trans (max_le
    ((MvPolynomial.totalDegree_add _ _).trans (max_le
      ((MvPolynomial.totalDegree_mul _ _).trans (by simp))
      ((MvPolynomial.totalDegree_mul _ _).trans (by simp)))) (by simp))) ?_
  have hsupp : Finsupp.single (0 : Fin 2) 1 ∈ (wLin a b c).support := by
    rw [wLin, MvPolynomial.mem_support_iff]; simpa [h00] using ha
  simpa using MvPolynomial.le_totalDegree hsupp

private lemma wLine_isLine (i : Fin 5) : IsLine ℝ (wLine i) := by
  fin_cases i
  · exact MvPolynomial.totalDegree_X 1
  · exact MvPolynomial.totalDegree_X 0
  · exact totalDegree_linear_form one_ne_zero
  · exact totalDegree_linear_form (by norm_num)
  · exact totalDegree_linear_form one_ne_zero

private lemma eval_wLine_eq_zero_iff (p : WPair) (k : Fin 5) :
    MvPolynomial.eval (wPt p.1.1 p.1.2) (wLine k) = 0 ↔ k = p.1.1 ∨ k = p.1.2 := by
  rcases p with ⟨⟨i, j⟩, hij⟩
  fin_cases i <;> fin_cases j <;> simp at hij <;> fin_cases k <;>
    simp [wPt, wLine, wLin] <;> norm_num

private lemma wPt_injective : Function.Injective (fun p : WPair ↦ wPt p.1.1 p.1.2) := by
  intro p q hpq
  have hp1 := (eval_wLine_eq_zero_iff p p.1.1).mpr (Or.inl rfl)
  have hp2 := (eval_wLine_eq_zero_iff p p.1.2).mpr (Or.inr rfl)
  rw [show wPt p.1.1 p.1.2 = wPt q.1.1 q.1.2 from hpq] at hp1 hp2
  have h1 := (eval_wLine_eq_zero_iff q p.1.1).mp hp1
  have h2 := (eval_wLine_eq_zero_iff q p.1.2).mp hp2
  have hp_lt := p.2; have hq_lt := q.2; exact Subtype.ext (Prod.ext (by omega) (by omega))

private lemma exists_mem_filter_ne_pair (p r : WPair) (hrp : r ≠ p) :
    ∃ k ∈ (Finset.univ.filter fun k : Fin 5 ↦ k ≠ p.1.1 ∧ k ≠ p.1.2),
      k = r.1.1 ∨ k = r.1.2 := by
  by_contra hnone
  have hnone' : ∀ k ∈ Finset.univ.filter fun k : Fin 5 ↦ k ≠ p.1.1 ∧ k ≠ p.1.2,
      ¬(k = r.1.1 ∨ k = r.1.2) := fun k hk h ↦ hnone ⟨k, hk, h⟩
  have hr1 : r.1.1 = p.1.1 ∨ r.1.1 = p.1.2 := by_contra fun h ↦
    hnone' r.1.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by tauto⟩) (Or.inl rfl)
  have hr2 : r.1.2 = p.1.1 ∨ r.1.2 = p.1.2 := by_contra fun h ↦
    hnone' r.1.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by tauto⟩) (Or.inr rfl)
  have hp_lt := p.2; have hr_lt := r.2; exact hrp (Subtype.ext (Prod.ext (by omega) (by omega)))

private lemma wFilter_card_three (i j : Fin 5) (hij : i < j) :
    (Finset.univ.filter fun k : Fin 5 ↦ k ≠ i ∧ k ≠ j).card = 3 := by
  fin_cases i <;> fin_cases j <;> simp at hij <;> decide

private noncomputable def wPtEmb : WPair ↪ Fin 2 → ℝ :=
  ⟨fun p ↦ wPt p.1.1 p.1.2, wPt_injective⟩

private lemma wPtEmb_apply (p : WPair) : wPtEmb p = wPt p.1.1 p.1.2 := rfl

/-- The `10` pairwise intersection nodes of `5` general lines in `ℝ^2`, forming a `GC_3` set. -/
noncomputable def fiveLinesNodes : Finset (Fin 2 → ℝ) :=
  Finset.univ.map wPtEmb

private lemma wFundPoly_spec (p : WPair) :
    let s : Finset (Fin 5) := Finset.univ.filter fun k ↦ k ≠ p.1.1 ∧ k ≠ p.1.2
    let q : MvPolynomial (Fin 2) ℝ := ∏ k ∈ s, wLine k
    let c : ℝ := (MvPolynomial.eval (wPt p.1.1 p.1.2) q)⁻¹
    IsFundamentalPoly ℝ 3 fiveLinesNodes (wPt p.1.1 p.1.2) (MvPolynomial.C c * q) ∧
      (∃ fac : Fin 3 → MvPolynomial (Fin 2) ℝ,
        (∀ j, IsLine ℝ (fac j)) ∧ MvPolynomial.C c * q = ∏ j : Fin 3, fac j) ∧
      (p.1.1 ≠ 0 → MvPolynomial.X 1 ∣ MvPolynomial.C c * q) := by
  let s : Finset (Fin 5) := Finset.univ.filter fun k ↦ k ≠ p.1.1 ∧ k ≠ p.1.2
  let q : MvPolynomial (Fin 2) ℝ := ∏ k ∈ s, wLine k
  let c : ℝ := (MvPolynomial.eval (wPt p.1.1 p.1.2) q)⁻¹
  have hs_card : s.card = 3 := wFilter_card_three p.1.1 p.1.2 p.2
  have hqA : MvPolynomial.eval (wPt p.1.1 p.1.2) q ≠ 0 := by
    rw [map_prod, Finset.prod_ne_zero_iff]
    intro k hk h0; have hk' := (Finset.mem_filter.mp hk).2
    rcases (eval_wLine_eq_zero_iff p k).mp h0 with rfl | rfl <;> simp at hk'
  have hq_deg : q.totalDegree ≤ 3 :=
    (totalDegree_prod_lines s (fun k _ ↦ wLine_isLine k)).1.le.trans (by omega)
  refine ⟨⟨Finset.mem_map.mpr ⟨p, Finset.mem_univ _, wPtEmb_apply p⟩, ?_,
      by rw [map_mul, MvPolynomial.eval_C, inv_mul_cancel₀ hqA], fun B hB hBA ↦ ?_⟩, ?_,
    fun hp0 ↦ ?_⟩
  · rw [MvPolynomial.mem_restrictTotalDegree, ← MvPolynomial.smul_eq_C_mul]
    exact (MvPolynomial.totalDegree_smul_le _ _).trans hq_deg
  · obtain ⟨r, -, hr⟩ := Finset.mem_map.mp hB; rw [wPtEmb_apply] at hr; subst hr
    obtain ⟨k, hk_s, hk_eq⟩ := exists_mem_filter_ne_pair p r
      (fun h ↦ hBA (congrArg (fun x : WPair ↦ wPt x.1.1 x.1.2) h))
    have hev0 : MvPolynomial.eval (wPt r.1.1 r.1.2) q = 0 :=
      (map_prod _ _ _).trans (Finset.prod_eq_zero hk_s ((eval_wLine_eq_zero_iff r k).mpr hk_eq))
    rw [map_mul, hev0, mul_zero]
  · let e : Fin 3 ≃ s := (Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans hs_card)).symm
    let fac : Fin 3 → MvPolynomial (Fin 2) ℝ :=
      fun j ↦ if j = 0 then MvPolynomial.C c * wLine (e j).1 else wLine (e j).1
    refine ⟨fac, fun j ↦ ?_, ?_⟩
    · by_cases hj : j = 0
      · simp only [fac, hj, ↓reduceIte]
        exact isLine_mul_isUnit (wLine_isLine (e 0).1)
          ((isUnit_iff_ne_zero.mpr (inv_ne_zero hqA)).map MvPolynomial.C)
      · simp only [fac, hj, ↓reduceIte]; exact wLine_isLine (e j).1
    · have h10 : (1 : Fin 3) ≠ 0 := by decide
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      have hprod_s : q = wLine (e 0).1 * wLine (e 1).1 * wLine (e 2).1 := by
        dsimp only [q]
        rw [← Finset.prod_coe_sort s wLine, ← Equiv.prod_comp e (fun k : s ↦ wLine k.1),
          Fin.prod_univ_three, mul_assoc]
      rw [Fin.prod_univ_three]; dsimp only [fac]; simp only [↓reduceIte, h10, h20]
      change MvPolynomial.C c * q = _
      rw [hprod_s]; ring
  · have hp_lt := p.2
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (s := s) wLine
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (0 : Fin 5), hp0.symm, by omega⟩)) _

/-- Non-vacuity witness for Section 4: the `10` pairwise intersections of `5` general lines in
`ℝ^2` form a `3`-poised `GC_3` set whose line `X 1` passes through `4` nodes and is used by `6`
nodes, which form a `2`-poised `GC_2` set. -/
theorem fiveLinesWitness_isGCSet :
    IsGCSet ℝ 3 fiveLinesNodes ∧
      Nat.card {A : fiveLinesNodes // MvPolynomial.eval A.1 (MvPolynomial.X 1) = 0} = 4 ∧
      Nat.card {B : fiveLinesNodes // UsesLine ℝ 3 fiveLinesNodes B.1 (MvPolynomial.X 1)} = 6 ∧
      ∃ S : Finset (Fin 2 → ℝ),
        (∀ B, B ∈ S ↔ B ∈ fiveLinesNodes ∧ UsesLine ℝ 3 fiveLinesNodes B (MvPolynomial.X 1)) ∧
        S.card = 6 ∧ IsPoised ℝ 2 S ∧ IsGCSet ℝ 2 S := by
  classical
  have hind : IsIndependent ℝ 3 fiveLinesNodes := fun A hA ↦ by
    obtain ⟨p, -, hp⟩ := Finset.mem_map.mp hA
    rw [wPtEmb_apply] at hp; subst hp; exact ⟨_, (wFundPoly_spec p).1⟩
  have hpoised : IsPoised ℝ 3 fiveLinesNodes := isPoised_iff_isIndependent_and_card.mpr
    ⟨hind, by rw [fiveLinesNodes, Finset.card_map]; decide⟩
  have hgc : IsGCSet ℝ 3 fiveLinesNodes := isGCSet_iff_fundamentalPoly.mpr
    ⟨hpoised, fun A hA ↦ by
      obtain ⟨p, -, hp⟩ := Finset.mem_map.mp hA; rw [wPtEmb_apply] at hp; subst hp
      rw [← hpoised.eq_fundamentalPoly hA (wFundPoly_spec p).1]; exact (wFundPoly_spec p).2.1⟩
  have hl0 : wLine 0 = MvPolynomial.X 1 := rfl
  have hl_line : IsLine ℝ (MvPolynomial.X 1) := hl0 ▸ wLine_isLine 0
  have hon_card :
      (fiveLinesNodes.filter fun A ↦ MvPolynomial.eval A (MvPolynomial.X 1) = 0).card = 4 := by
    have heq : (fiveLinesNodes.filter fun A ↦ MvPolynomial.eval A (MvPolynomial.X 1) = 0) =
        (Finset.univ.filter fun p : WPair ↦ p.1.1 = 0).image (fun p ↦ wPt p.1.1 p.1.2) := by
      ext A
      rw [fiveLinesNodes, Finset.mem_filter, Finset.mem_map, Finset.mem_image]
      simp only [Finset.mem_univ, true_and, wPtEmb_apply, Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨p, rfl⟩, hA⟩
        have := (eval_wLine_eq_zero_iff p 0).mp (hl0 ▸ hA); have hp_lt := p.2
        exact ⟨p, by omega, rfl⟩
      · rintro ⟨p, hp0, rfl⟩
        exact ⟨⟨p, rfl⟩, hl0 ▸ (eval_wLine_eq_zero_iff p 0).mpr (Or.inl hp0.symm)⟩
    rw [heq, Finset.card_image_of_injective _ wPt_injective]; decide
  have hus_ge : 4 ≤ Nat.card
      {B : fiveLinesNodes // UsesLine ℝ 3 fiveLinesNodes B.1 (MvPolynomial.X 1)} := by
    rw [natCard_subtype_eq_card_filter fiveLinesNodes
      (fun B ↦ UsesLine ℝ 3 fiveLinesNodes B (MvPolynomial.X 1))]
    have hsub : (Finset.univ.filter fun p : WPair ↦ p.1.1 ≠ 0).image (fun p ↦ wPt p.1.1 p.1.2) ⊆
        fiveLinesNodes.filter fun B ↦ UsesLine ℝ 3 fiveLinesNodes B (MvPolynomial.X 1) := by
      intro B hB; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hB
      have hp_mem : wPt p.1.1 p.1.2 ∈ fiveLinesNodes :=
        Finset.mem_map.mpr ⟨p, Finset.mem_univ _, wPtEmb_apply p⟩
      refine Finset.mem_filter.mpr ⟨hp_mem, (hpoised.usesLine_iff).mpr ⟨hp_mem, hl_line, ?_⟩⟩
      rw [← hpoised.eq_fundamentalPoly hp_mem (wFundPoly_spec p).1]
      exact (wFundPoly_spec p).2.2 (Finset.mem_filter.mp hp).2
    have h6 : ((Finset.univ.filter fun p : WPair ↦ p.1.1 ≠ 0).image
        (fun p ↦ wPt p.1.1 p.1.2)).card = 6 := by
      rw [Finset.card_image_of_injective _ wPt_injective]; decide
    exact (by omega : 4 ≤ 6).trans (h6 ▸ Finset.card_le_card hsub)
  obtain ⟨hus6, S, hS_iff, hS_poised, hS_gc⟩ :=
    card_usesLine_eq_six_of_card_on_line_eq_four_three hpoised hl_line hon_card hus_ge
  exact ⟨hgc, by
      rw [natCard_subtype_eq_card_filter fiveLinesNodes
        (fun A ↦ MvPolynomial.eval A (MvPolynomial.X 1) = 0), hon_card],
    hus6, S, hS_iff, by rw [hS_poised.card_eq]; decide, hS_poised, hS_gc hgc⟩

end WitnessGC3

end Papers.arxiv_1903_10874
