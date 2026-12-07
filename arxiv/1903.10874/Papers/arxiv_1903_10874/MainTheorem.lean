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
public import PaperLib.NumericalAnalysis.Interpolation.PlaneInterpolation.ScalarExtension
public import Papers.arxiv_1903_10874.CurveUniqueness
public import Papers.arxiv_1903_10874.LinePairing
public import Papers.arxiv_1903_10874.MetricPerturbation

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.Algebra.MvPolynomial.Units

/-!
# Dimension Bound and Maximal-Curve Characterization for `d(n, k - 2) + 2` Nodes

Formalization of the main theorem (Theorem 3.3), its auxiliary reduction lemma (Lemma 3.5), the
dimension upper bound `dim P_{k, X} ≤ 4`, and a concrete seven-node non-vacuity witness over `ℝ`
(`n = 4, k = 3`) from Section 3 of Hakopian and Kloyan, *On the dimension of spaces of algebraic
curves passing through $n$-independent nodes* (`arXiv:1903.10874v4`). All proofs run under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_1903_10874.exists_isMaximalCurve_of_exists_curve_sub_one`: if `X` is an
  `n`-independent set of `d(n, k - 2) + 2` nodes (`2 ≤ k`, `k + 1 ≤ n`) with
  `4 ≤ finrank K (vanishingSubspace K k X)` lying on a nonzero curve of degree `≤ k - 1`, then
  `X` admits a maximal curve of degree `k - 2` (Lemma 3.5).
* `Papers.arxiv_1903_10874.finrank_vanishingSubspace_le_four_of_card_eq`: dimension upper bound
  `finrank K (vanishingSubspace K k X) ≤ 4` for `d(n, k - 2) + 2` `n`-independent nodes.
* `Papers.arxiv_1903_10874.finrank_vanishingSubspace_eq_four_iff_exists_isMaximalCurve`:
  equality `finrank K (vanishingSubspace K k X) = 4` holds if and only if `X` admits a maximal
  curve of degree `k - 2` (Theorem 3.3).
* `Papers.arxiv_1903_10874.exists_four_curves_iff_exists_isMaximalCurve`: four linearly
  independent curves of degree `≤ k` pass through `X` if and only if `X` admits a maximal curve
  of degree `k - 2` (Theorem 3.3).
* `Papers.arxiv_1903_10874.example_sevenNodes_mainTheorem`: non-vacuity witness for
  `n = 4, k = 3` over `ℝ` on `{(0,0), (1,0), (2,0), (3,0), (4,0), (0,1), (1,1)}`.

## Source correspondence

* `main.tex` (`arXiv:1903.10874v4`), Section 3:
  - Lemma 3.5 (lines 330–383): `exists_isMaximalCurve_of_exists_curve_sub_one`.
  - Theorem 3.3 and Abstract (lines 97–100, 298–500):
    `finrank_vanishingSubspace_le_four_of_card_eq`,
    `finrank_vanishingSubspace_eq_four_iff_exists_isMaximalCurve`,
    `exists_four_curves_iff_exists_isMaximalCurve`.
-/

public section

namespace Papers.arxiv_1903_10874

open PaperLib.PlaneInterpolation Module

/-! ### 1. Algebraic, Polynomial, and Two-Node Helpers -/

private lemma totalDegree_prod_lines_le {K : Type*} [Field K] {ι : Type*} (s : Finset ι)
    {l : ι → MvPolynomial (Fin 2) K} (hl : ∀ i ∈ s, IsLine K (l i)) :
    (∏ i ∈ s, l i).totalDegree ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has]
    have ha_deg : (l a).totalDegree = 1 :=
      (isLine_def K (l a)).mp (hl a (Finset.mem_insert_self a s))
    have hs_le := ih (fun i hi ↦ hl i (Finset.mem_insert_of_mem hi))
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)

private lemma exists_C_mul_of_dvd_of_totalDegree_le {K : Type*} [Field K]
    {p q : MvPolynomial (Fin 2) K} (hp_ne : p ≠ 0) (hdvd : p ∣ q)
    (hdeg : q.totalDegree ≤ p.totalDegree) : ∃ c : K, q = MvPolynomial.C c * p := by
  obtain ⟨r, hr⟩ := hdvd
  rcases eq_or_ne r 0 with rfl | hr_ne
  · exact ⟨0, by simpa using hr⟩
  · have hmul := MvPolynomial.totalDegree_mul_of_isDomain hp_ne hr_ne
    rw [← hr] at hmul
    let c : K := r.coeff 0
    have hrC : r = MvPolynomial.C c :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega)
    exact ⟨c, by rw [hr, hrC, mul_comm]⟩

private lemma totalDegree_eq_and_squarefree_of_card_gt {K : Type*} [Field K] {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) {X : Finset (Fin 2 → K)} (hX : IsIndependent K n X)
    (hcard : curveNodeBound n (k - 1) < X.card) {p : MvPolynomial (Fin 2) K}
    (hp_ne : p ≠ 0) (hp_deg : p.totalDegree ≤ k)
    (hpX : ∀ A ∈ X, MvPolynomial.eval A p = 0) :
    p.totalDegree = k ∧ Squarefree p := by
  have hdeg : p.totalDegree = k := by
    by_contra hne
    have := card_subset_curve_le_of_totalDegree_le (n := n) (k := k - 1) (by omega)
      hp_ne (by omega) hX hpX
    omega
  refine ⟨hdeg, fun f hf_sq ↦ ?_⟩
  by_contra hf_nu
  have hf_ne : f ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hf_sq
    exact hp_ne (zero_dvd_iff.mp hf_sq)
  have hf_pos : 0 < f.totalDegree := by
    by_contra h0
    exact hf_nu ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hf_ne).mpr (by omega))
  obtain ⟨g, hg⟩ := hf_sq
  have hqg : p = f * (f * g) := by rw [hg, mul_assoc]
  have hq_ne : f * g ≠ 0 := (mul_ne_zero_iff.mp (hqg ▸ hp_ne)).2
  have hq_deg : (f * g).totalDegree ≤ k - 1 := by
    have hmul := MvPolynomial.totalDegree_mul_of_isDomain hf_ne hq_ne
    rw [← hqg, hdeg] at hmul
    omega
  have := card_subset_curve_le_of_totalDegree_le (n := n) (k := k - 1) (by omega)
    hq_ne hq_deg hX fun A hA ↦ by
      have hpA : MvPolynomial.eval A (f * (f * g)) = 0 := by rw [← hqg]; exact hpX A hA
      simp only [map_mul, mul_eq_zero] at hpA ⊢
      tauto
  omega

private lemma card_of_isMaximalCurve_on {K : Type*} [Field K] {n k : ℕ}
    {Y : Finset (Fin 2 → K)} {σ : MvPolynomial (Fin 2) K}
    (hY_max : IsMaximalCurve K n k Y σ) (hσY : ∀ P ∈ Y, MvPolynomial.eval P σ = 0) :
    IsIndependent K n Y ∧ Y.card = curveNodeBound n k := by
  classical
  rcases (isMaximalCurve_def K n k Y σ).mp hY_max with ⟨_, hY_ind, _, _, _, hY_natCard⟩
  rw [natCard_subtype_eq_card_filter Y (fun P ↦ MvPolynomial.eval P σ = 0),
    Finset.filter_true_of_mem hσY] at hY_natCard
  exact ⟨hY_ind, hY_natCard⟩

private lemma dvd_of_dvd_mul_line {K : Type*} [Field K] {q p l : MvPolynomial (Fin 2) K}
    (hl : IsLine K l) (hndvd : ¬ l ∣ q) (hdvd : q ∣ p * l) : q ∣ p := by
  obtain ⟨s, hs⟩ := hdvd
  have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp (isLine_irreducible hl)
  obtain ⟨t, ht⟩ := (hprime.dvd_or_dvd ⟨p, by rw [← hs, mul_comm]⟩).resolve_left hndvd
  exact ⟨t, mul_right_cancel₀ hl.ne_zero (by rw [hs, ht]; ring)⟩

private lemma uniqueIrreducibleFactor_dvd {K : Type*} [Field K]
    {σ u₁ u₂ : MvPolynomial (Fin 2) K} {A : Fin 2 → K}
    (hA : HasUniqueIrreducibleFactor K σ A)
    (hu₁ : Irreducible u₁) (hd₁ : u₁ ∣ σ) (he₁ : MvPolynomial.eval A u₁ = 0)
    (hu₂ : Irreducible u₂) (hd₂ : u₂ ∣ σ) (he₂ : MvPolynomial.eval A u₂ = 0) : u₁ ∣ u₂ := by
  obtain ⟨w, -, -, -, huniq⟩ := hA
  exact ((huniq u₁ hu₁ hd₁ he₁).trans (huniq u₂ hu₂ hd₂ he₂).symm).dvd

private lemma exists_poly_deg_one_eval_one_zero {K : Type*} [Field K] {A B : Fin 2 → K}
    (hAB : A ≠ B) :
    ∃ l : MvPolynomial (Fin 2) K,
      l.totalDegree ≤ 1 ∧ MvPolynomial.eval A l = 1 ∧ MvPolynomial.eval B l = 0 := by
  have hcoord : A 0 ≠ B 0 ∨ A 1 ≠ B 1 := by
    by_contra h
    push Not at h
    apply hAB
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  have hmk : ∀ i : Fin 2, A i ≠ B i →
      ∃ l : MvPolynomial (Fin 2) K,
        l.totalDegree ≤ 1 ∧ MvPolynomial.eval A l = 1 ∧ MvPolynomial.eval B l = 0 := by
    intro i hi
    let c : K := (A i - B i)⁻¹
    let l : MvPolynomial (Fin 2) K := MvPolynomial.C c * (MvPolynomial.X i - MvPolynomial.C (B i))
    have hX_le : (MvPolynomial.X i : MvPolynomial (Fin 2) K).totalDegree ≤ 1 := by
      rw [MvPolynomial.X]
      exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
    have hsub_le :
        (MvPolynomial.X i - MvPolynomial.C (B i) : MvPolynomial (Fin 2) K).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_sub _ _).trans (max_le hX_le (by simp))
    refine ⟨l, (MvPolynomial.totalDegree_mul _ _).trans (by simp [hsub_le]), ?_, ?_⟩
    · simp only [l, c, map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr hi)
    · simp [l]
  rcases hcoord with h0 | h1
  · exact hmk 0 h0
  · exact hmk 1 h1

private lemma isIndependent_two_pair {K : Type*} [Field K] [DecidableEq K] {A B : Fin 2 → K}
    (hAB : A ≠ B) : IsIndependent K 2 {A, B} := by
  intro P hP
  simp only [Finset.mem_insert, Finset.mem_singleton] at hP
  rcases hP with hPA | hPB
  · subst P
    obtain ⟨l, hl_deg, hlA, hlB⟩ := exists_poly_deg_one_eval_one_zero hAB
    refine ⟨l, Finset.mem_insert_self A {B},
      (MvPolynomial.mem_restrictTotalDegree (Fin 2) 2 l).mpr (by omega), hlA, ?_⟩
    intro Q hQ hQA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with hQA' | hQB
    · exact absurd hQA' hQA
    · rw [hQB]; exact hlB
  · subst P
    obtain ⟨l, hl_deg, hlB, hlA⟩ := exists_poly_deg_one_eval_one_zero hAB.symm
    refine ⟨l, Finset.mem_insert_of_mem (Finset.mem_singleton_self B),
      (MvPolynomial.mem_restrictTotalDegree (Fin 2) 2 l).mpr (by omega), hlB, ?_⟩
    intro Q hQ hQB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with hQA | hQB'
    · rw [hQA]; exact hlA
    · exact absurd hQB' hQB

private lemma finrank_vanishingSubspace_two_pair {K : Type*} [Field K] [DecidableEq K]
    {A B : Fin 2 → K} (hAB : A ≠ B) :
    finrank K (vanishingSubspace K 2 {A, B}) = 4 := by
  rw [(isIndependent_two_pair hAB).finrank_vanishingSubspace, Finset.card_pair hAB]
  decide

private lemma exists_finset_card_eval_line_eq_zero {L : Type*} [Field L] [IsAlgClosed L]
    {l : MvPolynomial (Fin 2) L} (hl : IsLine L l) (m : ℕ) :
    ∃ S : Finset (Fin 2 → L), S.card = m ∧ ∀ P ∈ S, MvPolynomial.eval P l = 0 := by
  have hl_irr : Irreducible l := isLine_irreducible hl
  have hl_deg : l.totalDegree = 1 := (isLine_def L l).mp hl
  have hndvd_pair : ∀ P : Fin 2 → L,
      ¬ (l ∣ MvPolynomial.X 0 - MvPolynomial.C (P 0) ∧
         l ∣ MvPolynomial.X 1 - MvPolynomial.C (P 1)) := by
    rintro P ⟨h0, h1⟩
    have hx0_ne : (MvPolynomial.X 0 - MvPolynomial.C (P 0) : MvPolynomial (Fin 2) L) ≠ 0 := by
      intro h
      have := congrArg (MvPolynomial.eval ![P 0 + 1, P 1]) h
      simp at this
    have hx0_deg :
        (MvPolynomial.X 0 - MvPolynomial.C (P 0) : MvPolynomial (Fin 2) L).totalDegree ≤
          l.totalDegree := by
      rw [hl_deg]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
      rw [MvPolynomial.X]
      exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
    obtain ⟨c, hc⟩ := exists_C_mul_of_dvd_of_totalDegree_le hl.ne_zero h0 hx0_deg
    have hc0 : c ≠ 0 := by rintro rfl; rw [map_zero, zero_mul] at hc; exact hx0_ne hc
    obtain ⟨r, hr⟩ := h1
    have hr' : MvPolynomial.X 1 - MvPolynomial.C (P 1) =
        (MvPolynomial.X 0 - MvPolynomial.C (P 0)) * (MvPolynomial.C c⁻¹ * r) := by
      rw [hr, hc, mul_comm (MvPolynomial.C c) l, mul_assoc, ← mul_assoc (MvPolynomial.C c),
        ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
    have hev := congrArg (MvPolynomial.eval ![P 0, P 1 + 1]) hr'
    simp at hev
  classical
  induction m with
  | zero => exact ⟨∅, rfl, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | succ m ih =>
    obtain ⟨S, hS_card, hSl⟩ := ih
    let g (P : Fin 2 → L) : MvPolynomial (Fin 2) L :=
      if l ∣ MvPolynomial.X 0 - MvPolynomial.C (P 0) then
        MvPolynomial.X 1 - MvPolynomial.C (P 1)
      else MvPolynomial.X 0 - MvPolynomial.C (P 0)
    have hg_ndvd : ∀ f ∈ S.image g, ¬ l ∣ f := by
      intro f hf
      obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hf
      dsimp only [g]
      split_ifs with h
      · exact fun h1 ↦ hndvd_pair P ⟨h, h1⟩
      · exact h
    obtain ⟨A, hAl, hAg⟩ := exists_eval_eq_zero_forall_ne_zero_of_irreducible hl_irr _ hg_ndvd
    have hAS : A ∉ S := by
      intro hmem
      have hne := hAg (g A) (Finset.mem_image_of_mem g hmem)
      dsimp only [g] at hne
      split_ifs at hne <;> simp at hne
    exact ⟨insert A S, by rw [Finset.card_insert_of_notMem hAS, hS_card], fun P hP ↦
      (Finset.mem_insert.mp hP).elim (fun e ↦ e ▸ hAl) (hSl P)⟩

/-! ### 2. Converse Dimension Calculation and Lemma 3.5 -/

private lemma finrank_vanishingSubspace_eq_four_of_exists_isMaximalCurve {K : Type*} [Field K]
    {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n) {X : Finset (Fin 2 → K)}
    (hX : IsIndependent K n X) (hcard : X.card = curveNodeBound n (k - 2) + 2)
    (hmax : ∃ μ : MvPolynomial (Fin 2) K, IsMaximalCurve K n (k - 2) X μ) :
    finrank K (vanishingSubspace K k X) = 4 := by
  classical
  obtain ⟨μ, hμ⟩ := hmax
  rcases (isMaximalCurve_def K n (k - 2) X μ).mp hμ with ⟨_, _, _, hμ_ne, hμ_deg, hμ_natCard⟩
  let Y := X.filter (fun P ↦ MvPolynomial.eval P μ = 0)
  have hY_card : Y.card = curveNodeBound n (k - 2) := by
    rw [← natCard_subtype_eq_card_filter X (fun P ↦ MvPolynomial.eval P μ = 0)]
    exact hμ_natCard
  have hZ_card : (X \ Y).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hcard, hY_card]
    omega
  obtain ⟨A, B, hAB, hZ_eq⟩ := Finset.card_eq_two.mp hZ_card
  have hX_or : ∀ P ∈ X, P = A ∨ P = B ∨ MvPolynomial.eval P μ = 0 := fun P hPX ↦ by
    by_cases hPμ : MvPolynomial.eval P μ = 0
    · exact Or.inr (Or.inr hPμ)
    · have hPZ : P ∈ X \ Y := Finset.mem_sdiff.mpr ⟨hPX, fun h ↦ hPμ (Finset.mem_filter.mp h).2⟩
      rw [hZ_eq, Finset.mem_insert, Finset.mem_singleton] at hPZ
      exact hPZ.elim Or.inl (Or.inr ∘ Or.inl)
  have hμY : ∀ P ∈ Y, MvPolynomial.eval P μ = 0 := fun P hP ↦ (Finset.mem_filter.mp hP).2
  have hdvd_all : ∀ p ∈ vanishingSubspace K k X, μ ∣ p.1 := by
    intro p hp
    have hp_deg : p.1.totalDegree ≤ n :=
      ((MvPolynomial.mem_restrictTotalDegree (Fin 2) k p.1).mp p.2).trans (by omega)
    have hpY : ∀ P ∈ Y, MvPolynomial.eval P p.1 = 0 := fun P hPY ↦
      (mem_vanishingSubspace_iff K).mp hp P (Finset.filter_subset _ _ hPY)
    exact (isIndependent_curve_iff_forall_dvd (by omega) hμ_ne hμ_deg hY_card hμY).mp
      (hX.subset (Finset.filter_subset _ _)) p.1 hp_deg hpY
  let φ : vanishingSubspace K 2 {A, B} →ₗ[K] vanishingSubspace K k X :=
    { toFun := fun r ↦
        ⟨⟨μ * r.1.1, (MvPolynomial.mem_restrictTotalDegree (Fin 2) k _).mpr <|
            (MvPolynomial.totalDegree_mul _ _).trans <| by
              have := (MvPolynomial.mem_restrictTotalDegree (Fin 2) 2 r.1.1).mp r.1.2
              omega⟩,
          (mem_vanishingSubspace_iff K).mpr fun P hPX ↦ by
            simp only [map_mul, mul_eq_zero]
            rcases hX_or P hPX with hPA | hPB | hPμ
            · rw [hPA]
              exact Or.inr ((mem_vanishingSubspace_iff K).mp r.2 A
                (Finset.mem_insert_self A {B}))
            · rw [hPB]
              exact Or.inr ((mem_vanishingSubspace_iff K).mp r.2 B
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self B)))
            · exact Or.inl hPμ⟩
      map_add' := fun r s ↦ Subtype.ext (Subtype.ext (mul_add μ r.1.1 s.1.1))
      map_smul' := fun c r ↦ Subtype.ext (Subtype.ext (by
        change μ * (c • r.1.1) = c • (μ * r.1.1)
        simp [MvPolynomial.smul_eq_C_mul]
        ring)) }
  have hφ_inj : Function.Injective φ := fun r s h ↦ Subtype.ext (Subtype.ext
    (mul_left_cancel₀ hμ_ne (congrArg (fun z : vanishingSubspace K k X ↦ z.1.1) h)))
  have hφ_surj : Function.Surjective φ := by
    intro p
    obtain ⟨r, hr⟩ := hdvd_all p.1 p.2
    have hr_deg : r.totalDegree ≤ 2 := by
      rcases eq_or_ne r 0 with rfl | hr0
      · simp
      · have hdeg := MvPolynomial.totalDegree_mul_of_isDomain hμ_ne hr0
        have hp_deg := (MvPolynomial.mem_restrictTotalDegree (Fin 2) k p.1.1).mp p.1.2
        rw [← hr, hμ_deg] at hdeg
        omega
    have hr_van : ∀ P ∈ ({A, B} : Finset (Fin 2 → K)), MvPolynomial.eval P r = 0 := by
      intro P hP
      have hPZ : P ∈ X \ Y := by rw [hZ_eq]; exact hP
      obtain ⟨hPX, hPY⟩ := Finset.mem_sdiff.mp hPZ
      have hPμ : MvPolynomial.eval P μ ≠ 0 := fun h0 ↦
        hPY (Finset.mem_filter.mpr ⟨hPX, h0⟩)
      have hpP : MvPolynomial.eval P p.1.1 = 0 := (mem_vanishingSubspace_iff K).mp p.2 P hPX
      rw [hr, map_mul, mul_eq_zero] at hpP
      exact hpP.resolve_left hPμ
    refine ⟨⟨⟨r, (MvPolynomial.mem_restrictTotalDegree (Fin 2) 2 r).mpr hr_deg⟩,
      (mem_vanishingSubspace_iff K).mpr hr_van⟩, ?_⟩
    ext1; ext1
    exact hr.symm
  rw [← LinearEquiv.finrank_eq (LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩),
    finrank_vanishingSubspace_two_pair hAB]

private lemma lineThrough_dvd_of_four_curves {L : Type*} [Field L] [Infinite L] [DecidableEq L]
    {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n) {X A : Finset (Fin 2 → L)}
    (hcard : X.card = curveNodeBound n (k - 2) + 2)
    (hfour : 4 ≤ finrank L (vanishingSubspace L k X))
    (hdisj : Disjoint X A) (hA_card : A.card = n - k + 1)
    (hXA_ind : IsIndependent L n (X ∪ A)) {q : MvPolynomial (Fin 2) L}
    (hq_ne : q ≠ 0) (hq_deg : q.totalDegree = k - 1)
    (hqX : ∀ x ∈ X, MvPolynomial.eval x q = 0)
    (hqA : ∀ a ∈ A, MvPolynomial.eval a q = 0)
    {a b : Fin 2 → L} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    lineThrough a b ∣ q := by
  let l := lineThrough a b
  have hl : IsLine L l := isLine_lineThrough hab
  let R := (A.erase a).erase b
  have hR_card : R.card = n - k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
      Finset.card_erase_of_mem ha, hA_card]
    omega
  choose la hla_line hla_eval hla_ndvd using
    fun z : Fin 2 → L ↦ exists_line_through_not_dvd z hq_ne
  have hXA_card : (X ∪ A).card = curveNodeBound n (k - 1) := by
    have hstep := curveNodeBound_succ_sub (n := n) (k := k - 2) (by omega)
    rw [show k - 2 + 1 = k - 1 by omega] at hstep
    have hmono := (curveNodeBound_strictMonoOn n).monotoneOn
      (by simp; omega : k - 2 ∈ Set.Iic n) (by simp; omega : k - 1 ∈ Set.Iic n) (by omega)
    rw [Finset.card_union_of_disjoint hdisj, hcard, hA_card]
    omega
  have hdvd_all : ∀ p ∈ vanishingSubspace L k X, q ∣ p.1 * l := by
    intro p hp
    have hp_deg := (MvPolynomial.mem_restrictTotalDegree (Fin 2) k p.1).mp p.2
    have hF_deg : ((p.1 * l) * ∏ z ∈ R, la z).totalDegree ≤ n := by
      have hl_deg : l.totalDegree = 1 := (isLine_def L l).mp hl
      have h1 := (MvPolynomial.totalDegree_mul p.1 l).trans (by omega : _ ≤ k + 1)
      have h2 := totalDegree_prod_lines_le R (fun z _ ↦ hla_line z)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    have hFXA : ∀ x ∈ X ∪ A, MvPolynomial.eval x ((p.1 * l) * ∏ z ∈ R, la z) = 0 := by
      intro x hx
      simp only [map_mul, map_prod]
      rcases Finset.mem_union.mp hx with hxX | hxA
      · rw [(mem_vanishingSubspace_iff L).mp hp x hxX, zero_mul, zero_mul]
      · by_cases hxa : x = a
        · subst hxa; rw [eval_lineThrough_left, mul_zero, zero_mul]
        · by_cases hxb : x = b
          · subst hxb; rw [eval_lineThrough_right, mul_zero, zero_mul]
          · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hxA⟩⟩)
              (hla_eval x), mul_zero]
    exact dvd_of_dvd_mul_prod_lines R (fun z _ ↦ hla_line z) (fun z _ ↦ hla_ndvd z)
      ((isIndependent_curve_iff_forall_dvd (by omega) hq_ne hq_deg hXA_card
        (fun x hx ↦ (Finset.mem_union.mp hx).elim (hqX x) (hqA x))).mp hXA_ind _ hF_deg hFXA)
  by_contra hl_ndvd
  let ψ : MvPolynomial.restrictTotalDegree (Fin 2) L 1 →ₗ[L] vanishingSubspace L k X :=
    { toFun := fun t ↦
        ⟨⟨q * t.1, (MvPolynomial.mem_restrictTotalDegree (Fin 2) k _).mpr <|
            (MvPolynomial.totalDegree_mul _ _).trans <| by
              have := (MvPolynomial.mem_restrictTotalDegree (Fin 2) 1 t.1).mp t.2
              omega⟩,
          (mem_vanishingSubspace_iff L).mpr fun x hxX ↦ by
            rw [map_mul, hqX x hxX, zero_mul]⟩
      map_add' := fun r s ↦ Subtype.ext (Subtype.ext (mul_add q r.1 s.1))
      map_smul' := fun c r ↦ Subtype.ext (Subtype.ext (by
        change q * (c • r.1) = c • (q * r.1)
        simp [MvPolynomial.smul_eq_C_mul]
        ring)) }
  have hψ_surj : Function.Surjective ψ := by
    intro p
    obtain ⟨t, ht⟩ := dvd_of_dvd_mul_line hl hl_ndvd (hdvd_all p.1 p.2)
    have ht_deg : t.totalDegree ≤ 1 := by
      rcases eq_or_ne t 0 with rfl | ht0
      · simp
      · have hdeg := MvPolynomial.totalDegree_mul_of_isDomain hq_ne ht0
        have hp_deg := (MvPolynomial.mem_restrictTotalDegree (Fin 2) k p.1.1).mp p.1.2
        rw [← ht, hq_deg] at hdeg
        omega
    refine ⟨⟨t, (MvPolynomial.mem_restrictTotalDegree (Fin 2) 1 t).mpr ht_deg⟩, ?_⟩
    ext1; ext1
    exact ht.symm
  have hdim_le : finrank L (vanishingSubspace L k X) ≤
      finrank L (MvPolynomial.restrictTotalDegree (Fin 2) L 1) :=
    LinearMap.finrank_le_finrank_of_surjective hψ_surj
  rw [finrank_restrictTotalDegree_fin_two L 1] at hdim_le
  have hdim1 : planePolyDim 1 = 3 := by decide
  omega

private lemma exists_isMaximalCurve_of_exists_curve_sub_one_algClosed {L : Type*} [Field L]
    [IsAlgClosed L] {n k : ℕ} (hk3 : 3 ≤ k) (hkn : k + 1 ≤ n) {X : Finset (Fin 2 → L)}
    (hX : IsIndependent L n X) (hcard : X.card = curveNodeBound n (k - 2) + 2)
    (hfour : 4 ≤ finrank L (vanishingSubspace L k X)) {q : MvPolynomial (Fin 2) L}
    (hq_ne : q ≠ 0) (hq_deg_le : q.totalDegree ≤ k - 1)
    (hqX : ∀ A ∈ X, MvPolynomial.eval A q = 0) :
    ∃ μ : MvPolynomial (Fin 2) L, IsMaximalCurve L n (k - 2) X μ := by
  classical
  have hstep : curveNodeBound n (k - 1) = curveNodeBound n (k - 2) + (n - k + 3) := by
    have h1 := curveNodeBound_succ_sub (n := n) (k := k - 2) (by omega)
    rw [show k - 2 + 1 = k - 1 by omega] at h1
    have hmono := (curveNodeBound_strictMonoOn n).monotoneOn
      (by simp; omega : k - 2 ∈ Set.Iic n) (by simp; omega : k - 1 ∈ Set.Iic n) (by omega)
    omega
  obtain ⟨hq_deg, hq_sq⟩ := totalDegree_eq_and_squarefree_of_card_gt (n := n) (k := k - 1)
    (by omega) (by omega) hX (by rw [show k - 1 - 1 = k - 2 by omega]; omega) hq_ne hq_deg_le hqX
  obtain ⟨Y, hXY, hqY, hY_max⟩ :=
    exists_isMaximalCurve_superset (by omega : k - 1 ≤ n) hq_sq hq_deg hX hqX
  obtain ⟨hY_ind, hY_card⟩ := card_of_isMaximalCurve_on hY_max hqY
  have hY_eq : X ∪ (Y \ X) = Y := Finset.union_sdiff_of_subset hXY
  obtain ⟨A', hdisj, hA'_card_eq, hXA'_ind, hqA', hA'_uniq⟩ :=
    exists_replace_subset_unique_irreducible_factor Finset.disjoint_sdiff (hY_eq.symm ▸ hY_ind)
      (by omega) (hY_eq.symm ▸ hqY)
  have hA'_card : A'.card = n - k + 1 := by
    rw [hA'_card_eq, Finset.card_sdiff_of_subset hXY, hY_card, hcard]
    omega
  obtain ⟨A₀, hA₀, A₁, hA₁, hA₀A₁⟩ := Finset.one_lt_card.mp (by omega : 1 < A'.card)
  let l₀₁ := lineThrough A₀ A₁
  have hl₀₁ : IsLine L l₀₁ := isLine_lineThrough hA₀A₁
  obtain ⟨q₂, hq_eq⟩ : l₀₁ ∣ q := lineThrough_dvd_of_four_curves (by omega) hkn hcard hfour
    hdisj hA'_card hXA'_ind hq_ne hq_deg hqX hqA' hA₀ hA₁ hA₀A₁
  have hq₂_ne : q₂ ≠ 0 := (mul_ne_zero_iff.mp (hq_eq ▸ hq_ne)).2
  have hq₂_deg : q₂.totalDegree = k - 2 := by
    have hmul := MvPolynomial.totalDegree_mul_of_isDomain hl₀₁.ne_zero hq₂_ne
    have hl_deg : l₀₁.totalDegree = 1 := (isLine_def L l₀₁).mp hl₀₁
    rw [← hq_eq, hq_deg, hl_deg] at hmul
    omega
  have hl₀₁_ndvd_q₂ : ¬ l₀₁ ∣ q₂ := fun ⟨c, hc⟩ ↦
    (isLine_irreducible hl₀₁).not_isUnit (hq_sq l₀₁ ⟨c, by rw [hq_eq, hc, mul_assoc]⟩)
  have hA'_l₀₁ : ∀ a ∈ A', MvPolynomial.eval a l₀₁ = 0 := fun a ha ↦ by
    by_contra ha_ne
    have hA₀a : A₀ ≠ a := by rintro rfl; exact ha_ne (eval_lineThrough_left A₀ A₁)
    obtain ⟨u, hu⟩ := uniqueIrreducibleFactor_dvd (hA'_uniq A₀ hA₀)
      (isLine_irreducible (isLine_lineThrough hA₀a))
      (lineThrough_dvd_of_four_curves (by omega) hkn hcard hfour hdisj hA'_card hXA'_ind
        hq_ne hq_deg hqX hqA' hA₀ ha hA₀a)
      (eval_lineThrough_left A₀ a) (isLine_irreducible hl₀₁) ⟨q₂, hq_eq⟩
      (eval_lineThrough_left A₀ A₁)
    exact ha_ne (by rw [hu, map_mul, eval_lineThrough_right, zero_mul])
  let X_on := X.filter (fun P ↦ MvPolynomial.eval P q₂ = 0)
  let X_off := X.filter (fun P ↦ ¬ MvPolynomial.eval P q₂ = 0)
  have hsum_card : X_on.card + X_off.card = curveNodeBound n (k - 2) + 2 := by
    rw [Finset.card_filter_add_card_filter_not, hcard]
  have hX_on_le : X_on.card ≤ curveNodeBound n (k - 2) := card_subset_curve_le (by omega) hq₂_ne
    hq₂_deg (hX.subset (Finset.filter_subset _ _)) (fun P hP ↦ (Finset.mem_filter.mp hP).2)
  have hX_off_l₀₁ : ∀ x ∈ X_off, MvPolynomial.eval x l₀₁ = 0 := fun x hx ↦ by
    obtain ⟨hxX, hxq₂⟩ := Finset.mem_filter.mp hx
    exact (mul_eq_zero.mp (by rw [← map_mul, ← hq_eq, hqX x hxX])).resolve_right hxq₂
  by_cases hX_off2 : X_off.card = 2
  · refine ⟨q₂, (isMaximalCurve_def L n (k - 2) X q₂).mpr
      ⟨by omega, hX, by omega, hq₂_ne, hq₂_deg, ?_⟩⟩
    rw [natCard_subtype_eq_card_filter X (fun P ↦ MvPolynomial.eval P q₂ = 0)]
    change X_on.card = curveNodeBound n (k - 2)
    omega
  · exfalso
    have hX_off3 : 3 ≤ X_off.card := by omega
    obtain ⟨p, hp⟩ := hXA'_ind A₀ (Finset.mem_union_right X hA₀)
    have hq₂_ndvd_p : ¬ q₂ ∣ p := by
      rintro ⟨r, hr⟩
      have hr_ne : r ≠ 0 := by rintro rfl; simpa [hr] using hp.2.2.1
      have hr_deg : r.totalDegree ≤ n - k + 2 := by
        have hp_deg := (MvPolynomial.mem_restrictTotalDegree (Fin 2) n p).mp hp.2.1
        have hmul := MvPolynomial.totalDegree_mul_of_isDomain hq₂_ne hr_ne
        rw [← hr, hq₂_deg] at hmul
        omega
      have hdisjT : Disjoint X_off (A'.erase A₀) :=
        hdisj.mono (Finset.filter_subset _ _) (Finset.erase_subset A₀ A')
      have hT_card : (n - k + 2) + 1 ≤ (X_off ∪ A'.erase A₀).card := by
        rw [Finset.card_union_of_disjoint hdisjT, Finset.card_erase_of_mem hA₀, hA'_card]
        omega
      have hTr : ∀ x ∈ X_off ∪ A'.erase A₀, MvPolynomial.eval x r = 0 := fun x hx ↦ by
        rcases Finset.mem_union.mp hx with hxX | hxA
        · obtain ⟨hxX', hxq₂⟩ := Finset.mem_filter.mp hxX
          have hpx := hp.2.2.2 x (Finset.mem_union_left A' hxX')
            (fun h ↦ Finset.disjoint_left.mp hdisj hxX' (h ▸ hA₀))
          rw [hr, map_mul, mul_eq_zero] at hpx
          exact hpx.resolve_left hxq₂
        · have hxA_mem := Finset.mem_of_mem_erase hxA
          have hpx := hp.2.2.2 x (Finset.mem_union_right X hxA_mem) (Finset.mem_erase.mp hxA).1
          rw [hr, map_mul, mul_eq_zero] at hpx
          exact hpx.resolve_left (HasUniqueIrreducibleFactor.eval_ne_zero_of_mul_squarefree
            (hq_eq ▸ hq_sq) hl₀₁ (hq_eq ▸ hA'_uniq x hxA_mem) (hA'_l₀₁ x hxA_mem))
      obtain ⟨s, hs⟩ := dvd_of_eval_eq_zero_on_line hl₀₁ hr_deg hT_card
        (fun x hx ↦ (Finset.mem_union.mp hx).elim (hX_off_l₀₁ x)
          (fun hxA ↦ hA'_l₀₁ x (Finset.mem_of_mem_erase hxA))) hTr
      simpa [hr, hs, l₀₁, eval_lineThrough_left] using hp.2.2.1
    obtain ⟨A₀', hA₀'_not, hXA''_ind, hq₂A₀', hl₀₁A₀', _, _⟩ :=
      exists_replace_on_factor_unique_irreducible_factor hXA'_ind hp hq_sq hq_eq
        (by omega : 1 ≤ q₂.totalDegree) hq₂_ndvd_p
    rw [Finset.erase_union_distrib,
      Finset.erase_eq_of_notMem (Finset.disjoint_right.mp hdisj hA₀)] at hA₀'_not hXA''_ind
    let A'' := insert A₀' (A'.erase A₀)
    have hA''_card : A''.card = n - k + 1 := by
      rw [Finset.card_insert_of_notMem (fun h ↦ hA₀'_not (Finset.mem_union_right _ h)),
        Finset.card_erase_of_mem hA₀, hA'_card]
      omega
    have hqA'' : ∀ P ∈ A'', MvPolynomial.eval P q = 0 := fun P hP ↦
      (Finset.mem_insert.mp hP).elim
        (fun e ↦ by rw [e, hq_eq, map_mul, hq₂A₀', mul_zero])
        (fun hPA ↦ hqA' P (Finset.mem_of_mem_erase hPA))
    have hA₀'A₁ : A₀' ≠ A₁ := fun h ↦ hl₀₁A₀' (h ▸ eval_lineThrough_right A₀ A₁)
    have hl'_dvd := lineThrough_dvd_of_four_curves (by omega) hkn hcard hfour
      (Finset.disjoint_insert_right.mpr
        ⟨fun h ↦ hA₀'_not (Finset.mem_union_left _ h),
          hdisj.mono_right (Finset.erase_subset A₀ A')⟩)
      hA''_card (by rwa [Finset.union_insert]) hq_ne hq_deg hqX hqA''
      (Finset.mem_insert_self A₀' _)
      (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hA₀A₁.symm, hA₁⟩)) hA₀'A₁
    obtain ⟨v, hv⟩ := uniqueIrreducibleFactor_dvd (hA'_uniq A₁ hA₁)
      (isLine_irreducible (isLine_lineThrough hA₀'A₁)) hl'_dvd (eval_lineThrough_right A₀' A₁)
      (isLine_irreducible hl₀₁) ⟨q₂, hq_eq⟩ (eval_lineThrough_right A₀ A₁)
    exact hl₀₁A₀' (by rw [hv, map_mul, eval_lineThrough_left, zero_mul])

/-- **Auxiliary curve reduction** (Lemma 3.5): if `X` is an `n`-independent set of
`d(n, k - 2) + 2` nodes (`2 ≤ k`, `k + 1 ≤ n`) with `4 ≤ finrank K (vanishingSubspace K k X)`
lying on a nonzero curve `q` of degree `≤ k - 1`, then `X` admits a maximal curve of degree
`k - 2`. -/
theorem exists_isMaximalCurve_of_exists_curve_sub_one {K : Type*} [Field K]
    {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n)
    {X : Finset (Fin 2 → K)} (hX : IsIndependent K n X)
    (hcard : X.card = curveNodeBound n (k - 2) + 2)
    (hfour : 4 ≤ finrank K (vanishingSubspace K k X))
    {q : MvPolynomial (Fin 2) K} (hq_ne : q ≠ 0) (hq_deg : q.totalDegree ≤ k - 1)
    (hqX : ∀ A ∈ X, MvPolynomial.eval A q = 0) :
    ∃ μ : MvPolynomial (Fin 2) K, IsMaximalCurve K n (k - 2) X μ := by
  classical
  rcases eq_or_ne k 2 with rfl | hk2'
  · refine ⟨1, (isMaximalCurve_def K n 0 X 1).mpr
      ⟨Nat.zero_le n, hX, by simp, one_ne_zero, MvPolynomial.totalDegree_one, ?_⟩⟩
    rw [natCard_subtype_eq_card_filter X (fun P ↦ MvPolynomial.eval P (1 : MvPolynomial _ K) = 0)]
    simp
  · let L := AlgebraicClosure K
    let XL := X.image (embedPoint K L)
    let qL := MvPolynomial.map (algebraMap K L) q
    have hqL_ne : qL ≠ 0 := fun h ↦ hq_ne
      (MvPolynomial.map_injective (algebraMap K L) (algebraMap K L).injective
        (by simpa [qL] using h))
    have hqL_deg : qL.totalDegree ≤ k - 1 :=
      (Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans hq_deg
    have hqL_XL : ∀ B ∈ XL, MvPolynomial.eval B qL = 0 := by
      intro B hB
      obtain ⟨A, hAX, rfl⟩ := Finset.mem_image.mp hB
      rw [eval_map_embedPoint, hqX A hAX, map_zero]
    have hfourL : 4 ≤ finrank L (vanishingSubspace L k XL) := by
      rw [finrank_vanishingSubspace_embedPoint]
      exact hfour
    obtain ⟨μL, hμL⟩ := exists_isMaximalCurve_of_exists_curve_sub_one_algClosed (L := L)
      (by omega) hkn (isIndependent_embedPoint_iff.mpr hX)
      (by rw [Finset.card_image_of_injective X (embedPoint_injective (L := L)), hcard])
      hfourL hqL_ne hqL_deg hqL_XL
    exact exists_isMaximalCurve_descent hμL

/-! ### 3. Main Theorem and Dimension Bound -/

private lemma eval_eq_zero_iff_of_associated {K : Type*} [Field K]
    {u v : MvPolynomial (Fin 2) K} (h : Associated u v) (P : Fin 2 → K) :
    MvPolynomial.eval P u = 0 ↔ MvPolynomial.eval P v = 0 := by
  refine ⟨fun hu ↦ ?_, fun hv ↦ ?_⟩
  · obtain ⟨c, hc⟩ := h.dvd; rw [hc, map_mul, hu, zero_mul]
  · obtain ⟨c, hc⟩ := h.symm.dvd; rw [hc, map_mul, hv, zero_mul]

private lemma filter_line_disjoint_of_not_associated {L : Type*} [Field L] [DecidableEq L]
    {σ l₁ l₂ : MvPolynomial (Fin 2) L} {A : Finset (Fin 2 → L)}
    (hA_uniq : ∀ P ∈ A, HasUniqueIrreducibleFactor L σ P)
    (hl₁ : IsLine L l₁) (hl₁_dvd : l₁ ∣ σ)
    (hl₂ : IsLine L l₂) (hl₂_dvd : l₂ ∣ σ) (hnass : ¬ Associated l₁ l₂) :
    Disjoint (A.filter fun P ↦ MvPolynomial.eval P l₁ = 0)
      (A.filter fun P ↦ MvPolynomial.eval P l₂ = 0) := by
  rw [Finset.disjoint_left]
  intro P hP₁ hP₂
  obtain ⟨hPA, he₁⟩ := Finset.mem_filter.mp hP₁
  obtain ⟨_, he₂⟩ := Finset.mem_filter.mp hP₂
  exact hnass (associated_of_dvd_dvd
    (uniqueIrreducibleFactor_dvd (hA_uniq P hPA)
      (isLine_irreducible hl₁) hl₁_dvd he₁ (isLine_irreducible hl₂) hl₂_dvd he₂)
    (uniqueIrreducibleFactor_dvd (hA_uniq P hPA)
      (isLine_irreducible hl₂) hl₂_dvd he₂ (isLine_irreducible hl₁) hl₁_dvd he₁))

private lemma reduce_line_excess {L : Type*} [Field L] [IsAlgClosed L] [DecidableEq L]
    {n k : ℕ} (hk3 : 3 ≤ k) (hkn : k + 1 ≤ n) {X X' : Finset (Fin 2 → L)}
    (hXX' : X ⊆ X') {σ l q : MvPolynomial (Fin 2) L} (hσ_sq : Squarefree σ)
    (hσ_eq : σ = l * q) (hl : IsLine L l) (hq_deg : q.totalDegree = k - 1)
    (hσX : ∀ x ∈ X, MvPolynomial.eval x σ = 0)
    {x₀ : Fin 2 → L} (hx₀X : x₀ ∈ X) (hx₀q : MvPolynomial.eval x₀ q ≠ 0) :
    ∀ d : ℕ, ∀ A : Finset (Fin 2 → L),
      Disjoint X' A → A.card = 2 * (n - k) → IsIndependent L n (X' ∪ A) →
      (∀ P ∈ A, MvPolynomial.eval P σ = 0) →
      (∀ P ∈ A, HasUniqueIrreducibleFactor L σ P) →
      (A.filter fun P ↦ MvPolynomial.eval P l = 0).card = n - k + 1 + d →
      ∃ A' : Finset (Fin 2 → L),
        Disjoint X' A' ∧ A'.card = 2 * (n - k) ∧ IsIndependent L n (X' ∪ A') ∧
        (∀ P ∈ A', MvPolynomial.eval P σ = 0) ∧
        (∀ P ∈ A', HasUniqueIrreducibleFactor L σ P) ∧
        (A'.filter fun P ↦ MvPolynomial.eval P l = 0).card = n - k + 1 := by
  have hx₀l : MvPolynomial.eval x₀ l = 0 :=
    (mul_eq_zero.mp (by rw [← map_mul, ← hσ_eq]; exact hσX x₀ hx₀X)).resolve_right hx₀q
  have hq_ne : q ≠ 0 := (mul_ne_zero_iff.mp (hσ_eq ▸ hσ_sq.ne_zero)).2
  intro d
  induction d with
  | zero =>
    intro A hdisj hcard hXA hσA huniq hd
    exact ⟨A, hdisj, hcard, hXA, hσA, huniq, by omega⟩
  | succ d ih =>
    intro A hdisj hcard hXA hσA huniq hd
    let F := A.filter fun P ↦ MvPolynomial.eval P l = 0
    have hF_eq : F.card = n - k + 1 + (d + 1) := hd
    obtain ⟨a, haF⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
    obtain ⟨haA, hal⟩ := Finset.mem_filter.mp haF
    obtain ⟨p, hp⟩ := hXA a (Finset.mem_union_right X' haA)
    have hq_ndvd_p : ¬ q ∣ p := by
      rintro ⟨r, hr⟩
      have hr_ne : r ≠ 0 := by rintro rfl; simpa [hr] using hp.2.2.1
      have hr_deg : r.totalDegree ≤ n - k + 1 := by
        have hp_deg := (MvPolynomial.mem_restrictTotalDegree (Fin 2) n p).mp hp.2.1
        have hmul := MvPolynomial.totalDegree_mul_of_isDomain hq_ne hr_ne
        rw [← hr, hq_deg] at hmul
        omega
      let T := insert x₀ (F.erase a)
      have hx₀_not : x₀ ∉ F.erase a := fun h ↦
        Finset.disjoint_left.mp hdisj (hXX' hx₀X)
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
      have hT_card : (n - k + 1) + 1 ≤ T.card := by
        rw [Finset.card_insert_of_notMem hx₀_not, Finset.card_erase_of_mem haF]
        omega
      have hTr : ∀ x ∈ T, MvPolynomial.eval x r = 0 := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with hxx₀ | hxF
        · rw [hxx₀]
          have hx₀_ne_a : x₀ ≠ a := fun h ↦
            Finset.disjoint_left.mp hdisj (hXX' hx₀X) (h ▸ haA)
          have hpx := hp.2.2.2 x₀ (Finset.mem_union_left A (hXX' hx₀X)) hx₀_ne_a
          rw [hr, map_mul, mul_eq_zero] at hpx
          exact hpx.resolve_left hx₀q
        · have hxA := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxF)).1
          have hxl := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxF)).2
          have hpx := hp.2.2.2 x (Finset.mem_union_right X' hxA) (Finset.mem_erase.mp hxF).1
          rw [hr, map_mul, mul_eq_zero] at hpx
          exact hpx.resolve_left (HasUniqueIrreducibleFactor.eval_ne_zero_of_mul_squarefree
            (hσ_eq ▸ hσ_sq) hl (hσ_eq ▸ huniq x hxA) hxl)
      have hTl : ∀ x ∈ T, MvPolynomial.eval x l = 0 := fun x hx ↦
        (Finset.mem_insert.mp hx).elim (fun e ↦ e ▸ hx₀l)
          (fun hxF ↦ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxF)).2)
      obtain ⟨s, hs⟩ := dvd_of_eval_eq_zero_on_line hl hr_deg hT_card hTl hTr
      simpa [hr, hs, hal] using hp.2.2.1
    obtain ⟨a', ha'_not, hXA'_ind, _, hla', hσa', w, hw_irr, hw_dvd, hwa', hw_uniq⟩ :=
      exists_replace_on_factor_unique_irreducible_factor hXA hp hσ_sq hσ_eq
        (by omega : 1 ≤ q.totalDegree) hq_ndvd_p
    rw [Finset.erase_union_distrib,
      Finset.erase_eq_of_notMem (Finset.disjoint_right.mp hdisj haA)] at ha'_not hXA'_ind
    let A₁ := insert a' (A.erase a)
    have ha'_not_A : a' ∉ A.erase a := fun h ↦ ha'_not (Finset.mem_union_right _ h)
    have hdisj₁ : Disjoint X' A₁ := Finset.disjoint_insert_right.mpr
      ⟨fun h ↦ ha'_not (Finset.mem_union_left _ h), hdisj.mono_right (Finset.erase_subset a A)⟩
    have hcard₁ : A₁.card = 2 * (n - k) := by
      rw [Finset.card_insert_of_notMem ha'_not_A, Finset.card_erase_of_mem haA, hcard]
      omega
    have hσA₁ : ∀ P ∈ A₁, MvPolynomial.eval P σ = 0 := fun P hP ↦
      (Finset.mem_insert.mp hP).elim (fun e ↦ e ▸ hσa')
        (fun hPA ↦ hσA P (Finset.mem_of_mem_erase hPA))
    have huniq₁ : ∀ P ∈ A₁, HasUniqueIrreducibleFactor L σ P := fun P hP ↦
      (Finset.mem_insert.mp hP).elim (fun e ↦ e ▸ ⟨w, hw_irr, hw_dvd, hwa', hw_uniq⟩)
        (fun hPA ↦ huniq P (Finset.mem_of_mem_erase hPA))
    have hfilt₁ : A₁.filter (fun P ↦ MvPolynomial.eval P l = 0) = F.erase a := by
      ext P
      simp only [A₁, F, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hPa, hPA⟩, hPl⟩
        · exact absurd hPl hla'
        · exact ⟨hPa, hPA, hPl⟩
      · rintro ⟨hPa, hPA, hPl⟩
        exact ⟨Or.inr ⟨hPa, hPA⟩, hPl⟩
    have hd₁ : (A₁.filter fun P ↦ MvPolynomial.eval P l = 0).card = n - k + 1 + d := by
      rw [hfilt₁, Finset.card_erase_of_mem haF, hF_eq]
      omega
    exact ih A₁ hdisj₁ hcard₁ (by rwa [Finset.union_insert]) hσA₁ huniq₁ hd₁

private lemma exists_nonfactor_pairing_of_bounded {L : Type*} [Field L] [DecidableEq L]
    {n k : ℕ} (hkn : k + 1 ≤ n) {σ : MvPolynomial (Fin 2) L} (hσ_ne : σ ≠ 0)
    {A : Finset (Fin 2 → L)} (hA_card : A.card = 2 * (n - k))
    (hA_uniq : ∀ P ∈ A, HasUniqueIrreducibleFactor L σ P)
    (hA_le : ∀ l : MvPolynomial (Fin 2) L, IsLine L l → l ∣ σ →
      (A.filter fun P ↦ MvPolynomial.eval P l = 0).card ≤ n - k + 1) :
    ∃ a₀ ∈ A, ∃ a₁ ∈ A, a₀ ≠ a₁ ∧
      ∃ f : Fin (n - k - 1) × Fin 2 → (Fin 2 → L), Function.Injective f ∧
        Finset.univ.image f = (A.erase a₀).erase a₁ ∧
        ∀ i : Fin (n - k - 1), ¬ lineThrough (f (i, 0)) (f (i, 1)) ∣ σ := by
  let m := n - k - 1
  have hm_eq : n - k = m + 1 := by omega
  have hA_m : A.card = 2 * m + 2 := by omega
  have hsub_erase1 : ∀ {a₀ a₁ : Fin 2 → L} {l₁ l : MvPolynomial (Fin 2) L},
      Associated l l₁ →
      ((A.erase a₀).erase a₁).filter (fun P ↦ MvPolynomial.eval P l = 0) ⊆
        (A.filter fun P ↦ MvPolynomial.eval P l₁ = 0).erase a₀ := by
    intro a₀ a₁ l₁ l hass P hP
    obtain ⟨hPS, hPl⟩ := Finset.mem_filter.mp hP
    have hPS' := (Finset.mem_erase.mp hPS).2
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hPS').1, Finset.mem_filter.mpr
      ⟨(Finset.mem_erase.mp hPS').2, (eval_eq_zero_iff_of_associated hass P).mp hPl⟩⟩
  have hle_S_of_A : ∀ {a₀ a₁ : Fin 2 → L} {l : MvPolynomial (Fin 2) L} {t : ℕ},
      (A.filter fun P ↦ MvPolynomial.eval P l = 0).card ≤ t →
      (((A.erase a₀).erase a₁).filter fun P ↦ MvPolynomial.eval P l = 0).card ≤ t := by
    intro a₀ a₁ l t ht
    exact (Finset.card_le_card (Finset.filter_subset_filter
      (fun P ↦ MvPolynomial.eval P l = 0)
      ((Finset.erase_subset a₁ (A.erase a₀)).trans (Finset.erase_subset a₀ A)))).trans ht
  have hsel : ∃ a₀ ∈ A, ∃ a₁ ∈ A, a₀ ≠ a₁ ∧
      ∀ l : MvPolynomial (Fin 2) L, IsLine L l → l ∣ σ →
        (((A.erase a₀).erase a₁).filter fun P ↦ MvPolynomial.eval P l = 0).card ≤ m := by
    by_cases h1 : ∃ l₁ : MvPolynomial (Fin 2) L, IsLine L l₁ ∧ l₁ ∣ σ ∧
        m + 1 ≤ (A.filter fun P ↦ MvPolynomial.eval P l₁ = 0).card
    · obtain ⟨l₁, hl₁, hl₁_dvd, hl₁_ge⟩ := h1
      let F₁ := A.filter fun P ↦ MvPolynomial.eval P l₁ = 0
      have hF₁_ge : m + 1 ≤ F₁.card := hl₁_ge
      have hF₁_le : F₁.card ≤ m + 2 := by simpa [F₁, hm_eq] using hA_le l₁ hl₁ hl₁_dvd
      by_cases hF₁_eq : F₁.card = m + 2
      · obtain ⟨a₀, ha₀F, a₁, ha₁F, ha₀₁⟩ := Finset.one_lt_card.mp (by omega : 1 < F₁.card)
        refine ⟨a₀, (Finset.mem_filter.mp ha₀F).1, a₁, (Finset.mem_filter.mp ha₁F).1, ha₀₁,
          fun l hl hl_dvd ↦ ?_⟩
        by_cases hass : Associated l l₁
        · have hsub : ((A.erase a₀).erase a₁).filter (fun P ↦ MvPolynomial.eval P l = 0) ⊆
              (F₁.erase a₀).erase a₁ := by
            intro P hP
            have hP' := hsub_erase1 (a₀ := a₀) (a₁ := a₁) hass hP
            have hPa₁ : P ≠ a₁ := (Finset.mem_erase.mp (Finset.mem_filter.mp hP).1).1
            exact Finset.mem_erase.mpr ⟨hPa₁, hP'⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha₀₁.symm, ha₁F⟩),
            Finset.card_erase_of_mem ha₀F] at hle
          omega
        · have hdisj := filter_line_disjoint_of_not_associated hA_uniq hl hl_dvd hl₁ hl₁_dvd hass
          have hle₁ := Finset.card_le_card (Finset.subset_sdiff.mpr
            ⟨Finset.filter_subset _ _, hdisj⟩)
          rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at hle₁
          exact hle_S_of_A (by change (A.filter _).card ≤ A.card - F₁.card at hle₁; omega)
      · have hF₁_card : F₁.card = m + 1 := by omega
        by_cases h2 : ∃ l₂ : MvPolynomial (Fin 2) L, IsLine L l₂ ∧ l₂ ∣ σ ∧
            ¬ Associated l₂ l₁ ∧ m + 1 ≤ (A.filter fun P ↦ MvPolynomial.eval P l₂ = 0).card
        · obtain ⟨l₂, hl₂, hl₂_dvd, hl₂_nass, hl₂_ge⟩ := h2
          let F₂ := A.filter fun P ↦ MvPolynomial.eval P l₂ = 0
          have hF₂_ge : m + 1 ≤ F₂.card := hl₂_ge
          have hdisj₁₂ : Disjoint F₂ F₁ :=
            filter_line_disjoint_of_not_associated hA_uniq hl₂ hl₂_dvd hl₁ hl₁_dvd hl₂_nass
          have hsum_le : F₂.card + F₁.card ≤ A.card := by
            rw [← Finset.card_union_of_disjoint hdisj₁₂]
            exact Finset.card_le_card (Finset.union_subset
              (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          obtain ⟨a₀, ha₀F₁⟩ := Finset.card_pos.mp (by omega : 0 < F₁.card)
          obtain ⟨a₁, ha₁F₂⟩ := Finset.card_pos.mp (by omega : 0 < F₂.card)
          have ha₀₁ : a₀ ≠ a₁ := fun h ↦ Finset.disjoint_right.mp hdisj₁₂ ha₀F₁ (h ▸ ha₁F₂)
          refine ⟨a₀, (Finset.mem_filter.mp ha₀F₁).1, a₁, (Finset.mem_filter.mp ha₁F₂).1, ha₀₁,
            fun l hl hl_dvd ↦ ?_⟩
          by_cases hass₁ : Associated l l₁
          · have hle := Finset.card_le_card (hsub_erase1 (a₀ := a₀) (a₁ := a₁) hass₁)
            rw [Finset.card_erase_of_mem ha₀F₁] at hle
            omega
          · by_cases hass₂ : Associated l l₂
            · have hsub : ((A.erase a₀).erase a₁).filter (fun P ↦ MvPolynomial.eval P l = 0) ⊆
                  F₂.erase a₁ := by
                intro P hP
                obtain ⟨hPS, hPl⟩ := Finset.mem_filter.mp hP
                have hPa₁ := (Finset.mem_erase.mp hPS).1
                have hPA := (Finset.mem_erase.mp (Finset.mem_erase.mp hPS).2).2
                exact Finset.mem_erase.mpr ⟨hPa₁, Finset.mem_filter.mpr
                  ⟨hPA, (eval_eq_zero_iff_of_associated hass₂ P).mp hPl⟩⟩
              have hle := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem ha₁F₂] at hle
              omega
            · have hd₁ := filter_line_disjoint_of_not_associated
                hA_uniq hl hl_dvd hl₁ hl₁_dvd hass₁
              have hd₂ := filter_line_disjoint_of_not_associated
                hA_uniq hl hl_dvd hl₂ hl₂_dvd hass₂
              have hd₁₂ : Disjoint (A.filter fun P ↦ MvPolynomial.eval P l = 0) (F₂ ∪ F₁) :=
                Finset.disjoint_union_right.mpr ⟨hd₂, hd₁⟩
              have hle_all : (A.filter fun P ↦ MvPolynomial.eval P l = 0).card +
                  (F₂.card + F₁.card) ≤ A.card := by
                rw [← Finset.card_union_of_disjoint hdisj₁₂, ← Finset.card_union_of_disjoint hd₁₂]
                exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
                  (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)))
              exact hle_S_of_A (by omega)
        · obtain ⟨a₀, ha₀F₁⟩ := Finset.card_pos.mp (by omega : 0 < F₁.card)
          have ha₀A : a₀ ∈ A := (Finset.mem_filter.mp ha₀F₁).1
          obtain ⟨a₁, ha₁⟩ := Finset.card_pos.mp
            (by rw [Finset.card_erase_of_mem ha₀A]; omega : 0 < (A.erase a₀).card)
          refine ⟨a₀, ha₀A, a₁, (Finset.mem_erase.mp ha₁).2, (Finset.mem_erase.mp ha₁).1.symm,
            fun l hl hl_dvd ↦ ?_⟩
          by_cases hass₁ : Associated l l₁
          · have hle := Finset.card_le_card (hsub_erase1 (a₀ := a₀) (a₁ := a₁) hass₁)
            rw [Finset.card_erase_of_mem ha₀F₁] at hle
            omega
          · push Not at h2
            exact hle_S_of_A (Nat.le_of_lt_succ (h2 l hl hl_dvd hass₁))
    · push Not at h1
      obtain ⟨a₀, ha₀, a₁, ha₁, ha₀₁⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
      refine ⟨a₀, ha₀, a₁, ha₁, ha₀₁, fun l hl hl_dvd ↦ ?_⟩
      exact hle_S_of_A (Nat.le_of_lt_succ (h1 l hl hl_dvd))
  obtain ⟨a₀, ha₀, a₁, ha₁, ha₀₁, hbound⟩ := hsel
  let S := (A.erase a₀).erase a₁
  have hS_card : S.card = 2 * m := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha₀₁.symm, ha₁⟩),
      Finset.card_erase_of_mem ha₀]
    omega
  obtain ⟨f, hf_inj, hf_img, hf_ndvd⟩ := exists_nonfactor_line_pairing hσ_ne hS_card
    (fun P hPS ↦ hA_uniq P (Finset.erase_subset a₀ A (Finset.erase_subset a₁ _ hPS))) hbound
  exact ⟨a₀, ha₀, a₁, ha₁, ha₀₁, f, hf_inj, hf_img, hf_ndvd⟩

private lemma exists_line_dvd_of_nonfactor_pairing {L : Type*} [Field L] [IsAlgClosed L]
    [DecidableEq L] {n k : ℕ} (hk3 : 3 ≤ k) (hkn : k + 1 ≤ n)
    {X X' A : Finset (Fin 2 → L)} (hX : IsIndependent L n X)
    (hcard : X.card = curveNodeBound n (k - 2) + 2)
    (hfour : 4 ≤ finrank L (vanishingSubspace L k X))
    {v₀ : Fin 4 → MvPolynomial.restrictTotalDegree (Fin 2) L k}
    (hv₀_ind : LinearIndependent L v₀) (hv₀_van : ∀ i, v₀ i ∈ vanishingSubspace L k X)
    {B₁ B₂ B₃ : Fin 2 → L} {l₀ : MvPolynomial (Fin 2) L} (hl₀ : IsLine L l₀)
    (hl₀B₁ : MvPolynomial.eval B₁ l₀ = 0) (hl₀B₂ : MvPolynomial.eval B₂ l₀ = 0)
    (hl₀B₃ : MvPolynomial.eval B₃ l₀ = 0)
    (hl₀X : ∀ P ∈ X, MvPolynomial.eval P l₀ ≠ 0)
    (hX'_eq : X' = insert B₃ (insert B₂ (insert B₁ X)))
    (hX'_card : X'.card = curveNodeBound n (k - 2) + 5)
    {σ : MvPolynomial (Fin 2) L} (hσ_ne : σ ≠ 0) (hσ_deg : σ.totalDegree = k)
    (hσX' : ∀ P ∈ X', MvPolynomial.eval P σ = 0)
    (hdisjA : Disjoint X' A) (hA_card : A.card = 2 * (n - k))
    (hXA_ind : IsIndependent L n (X' ∪ A)) (hσA : ∀ P ∈ A, MvPolynomial.eval P σ = 0)
    (hA_uniq : ∀ P ∈ A, HasUniqueIrreducibleFactor L σ P)
    (hA_le : ∀ l : MvPolynomial (Fin 2) L, IsLine L l → l ∣ σ →
      (A.filter fun P ↦ MvPolynomial.eval P l = 0).card ≤ n - k + 1) :
    ∃ μ : MvPolynomial (Fin 2) L, IsMaximalCurve L n (k - 2) X μ := by
  have hdiff := curveNodeBound_sub_two_add (n := n) (k := k) (by omega) (by omega)
  obtain ⟨a₀, ha₀, a₁, ha₁, _, f, hf_inj, hf_img, hf_ndvd⟩ :=
    exists_nonfactor_pairing_of_bounded hkn hσ_ne hA_card hA_uniq hA_le
  obtain ⟨w₁, hw₁_ind, _, hw₁_van⟩ :=
    exists_linearIndependent_vanishing_insert hv₀_ind hv₀_van a₀
  obtain ⟨w₂, hw₂_ind, _, hw₂_van⟩ :=
    exists_linearIndependent_vanishing_insert hw₁_ind hw₁_van a₁
  have hex_σ₀ : ∃ j : Fin 2, ∀ c : L, (w₂ j).1 ≠ MvPolynomial.C c * σ := by
    by_contra h_all
    push Not at h_all
    obtain ⟨c₀, hc₀⟩ := h_all 0
    obtain ⟨c₁, hc₁⟩ := h_all 1
    have hc₀_ne : c₀ ≠ 0 := by
      rintro rfl
      exact hw₂_ind.ne_zero 0 (Subtype.ext (by simpa using hc₀))
    have hlin : c₁ • w₂ 0 + (-c₀) • w₂ 1 = 0 := by
      ext1
      change c₁ • (w₂ 0).1 + (-c₀) • (w₂ 1).1 = 0
      simp only [MvPolynomial.smul_eq_C_mul, hc₀, hc₁, map_neg]
      ring
    have hcomb := Fintype.linearIndependent_iff.mp hw₂_ind ![c₁, -c₀]
      (by rw [Fin.sum_univ_two]; exact hlin) 1
    simp [hc₀_ne] at hcomb
  obtain ⟨j, hσ₀_nprop⟩ := hex_σ₀
  let σ₀ : MvPolynomial (Fin 2) L := (w₂ j).1
  have hσ₀_deg : σ₀.totalDegree ≤ k :=
    (MvPolynomial.mem_restrictTotalDegree (Fin 2) k σ₀).mp (w₂ j).2
  have hσ₀_van := (mem_vanishingSubspace_iff L).mp (hw₂_van j)
  let ℓ (i : Fin (n - k - 1)) : MvPolynomial (Fin 2) L := lineThrough (f (i, 0)) (f (i, 1))
  have hℓ_line : ∀ i, IsLine L (ℓ i) := fun i ↦
    isLine_lineThrough fun h ↦
      (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd (hf_inj h))
  have hP_deg : ((σ₀ * l₀) * ∏ i : Fin (n - k - 1), ℓ i).totalDegree ≤ n := by
    have hl₀_deg : l₀.totalDegree = 1 := (isLine_def L l₀).mp hl₀
    have h1 := (MvPolynomial.totalDegree_mul σ₀ l₀).trans (by omega : _ ≤ k + 1)
    have h2 := totalDegree_prod_lines_le (Finset.univ : Finset (Fin (n - k - 1)))
      (fun i _ ↦ hℓ_line i)
    rw [Finset.card_univ, Fintype.card_fin] at h2
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  have hP_van : ∀ P ∈ X' ∪ A,
      MvPolynomial.eval P ((σ₀ * l₀) * ∏ i : Fin (n - k - 1), ℓ i) = 0 := by
    intro P hP
    simp only [map_mul, map_prod]
    rcases Finset.mem_union.mp hP with hPX' | hPA
    · rw [hX'_eq] at hPX'
      simp only [Finset.mem_insert] at hPX'
      rcases hPX' with rfl | rfl | rfl | hPX
      · rw [hl₀B₃, mul_zero, zero_mul]
      · rw [hl₀B₂, mul_zero, zero_mul]
      · rw [hl₀B₁, mul_zero, zero_mul]
      · rw [hσ₀_van P (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hPX)),
          zero_mul, zero_mul]
    · by_cases hPa₀ : P = a₀
      · rw [hPa₀, hσ₀_van a₀ (Finset.mem_insert_of_mem (Finset.mem_insert_self a₀ X)),
          zero_mul, zero_mul]
      · by_cases hPa₁ : P = a₁
        · rw [hPa₁, hσ₀_van a₁ (Finset.mem_insert_self a₁ _), zero_mul, zero_mul]
        · have hPS : P ∈ (A.erase a₀).erase a₁ :=
            Finset.mem_erase.mpr ⟨hPa₁, Finset.mem_erase.mpr ⟨hPa₀, hPA⟩⟩
          rw [← hf_img] at hPS
          obtain ⟨⟨i, r⟩, -, rfl⟩ := Finset.mem_image.mp hPS
          have hℓ0 : MvPolynomial.eval (f (i, r)) (ℓ i) = 0 := by
            fin_cases r
            · exact eval_lineThrough_left _ _
            · exact eval_lineThrough_right _ _
          rw [Finset.prod_eq_zero (Finset.mem_univ i) hℓ0, mul_zero]
  have hXA_card : (X' ∪ A).card = curveNodeBound n k := by
    rw [Finset.card_union_of_disjoint hdisjA, hX'_card, hA_card]
    omega
  have hdvd_all := dvd_of_dvd_mul_prod_lines (Finset.univ : Finset (Fin (n - k - 1)))
    (fun i _ ↦ hℓ_line i) (fun i _ ↦ hf_ndvd i)
    ((isIndependent_curve_iff_forall_dvd (by omega : k ≤ n) hσ_ne hσ_deg hXA_card
      (fun P hP ↦ (Finset.mem_union.mp hP).elim (hσX' P) (hσA P))).mp
      hXA_ind _ hP_deg hP_van)
  have hl₀_dvd : l₀ ∣ σ := by
    by_contra hl₀_ndvd
    obtain ⟨c, hc⟩ := exists_C_mul_of_dvd_of_totalDegree_le hσ_ne
      (dvd_of_dvd_mul_line hl₀ hl₀_ndvd hdvd_all) (by omega)
    exact hσ₀_nprop c hc
  obtain ⟨r, hr⟩ := hl₀_dvd
  have hr_ne : r ≠ 0 := (mul_ne_zero_iff.mp (hr ▸ hσ_ne)).2
  have hr_deg : r.totalDegree ≤ k - 1 := by
    have hmul := MvPolynomial.totalDegree_mul_of_isDomain hl₀.ne_zero hr_ne
    have hl₀_deg : l₀.totalDegree = 1 := (isLine_def L l₀).mp hl₀
    rw [← hr, hσ_deg, hl₀_deg] at hmul
    omega
  have hrX : ∀ P ∈ X, MvPolynomial.eval P r = 0 := fun P hP ↦ by
    have hmul : MvPolynomial.eval P (l₀ * r) = 0 := by
      rw [← hr]
      exact hσX' P (hX'_eq ▸
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hP)))
    rw [map_mul, mul_eq_zero] at hmul
    exact hmul.resolve_left (hl₀X P hP)
  exact exists_isMaximalCurve_of_exists_curve_sub_one_algClosed (by omega) hkn hX hcard
    hfour hr_ne hr_deg hrX

private lemma exists_isMaximalCurve_of_squarefree_sigma {L : Type*} [Field L] [IsAlgClosed L]
    [DecidableEq L] {n k : ℕ} (hk3 : 3 ≤ k) (hkn : k + 1 ≤ n)
    {X X' : Finset (Fin 2 → L)} (hX : IsIndependent L n X)
    (hcard : X.card = curveNodeBound n (k - 2) + 2)
    (hfour : 4 ≤ finrank L (vanishingSubspace L k X))
    {v₀ : Fin 4 → MvPolynomial.restrictTotalDegree (Fin 2) L k}
    (hv₀_ind : LinearIndependent L v₀) (hv₀_van : ∀ i, v₀ i ∈ vanishingSubspace L k X)
    {B₁ B₂ B₃ : Fin 2 → L} {l₀ : MvPolynomial (Fin 2) L} (hl₀ : IsLine L l₀)
    (hl₀B₁ : MvPolynomial.eval B₁ l₀ = 0) (hl₀B₂ : MvPolynomial.eval B₂ l₀ = 0)
    (hl₀B₃ : MvPolynomial.eval B₃ l₀ = 0)
    (hl₀X : ∀ P ∈ X, MvPolynomial.eval P l₀ ≠ 0)
    (hX'_eq : X' = insert B₃ (insert B₂ (insert B₁ X)))
    (hX'_ind : IsIndependent L n X')
    (hX'_card : X'.card = curveNodeBound n (k - 2) + 5)
    {σ : MvPolynomial (Fin 2) L} (hσ_ne : σ ≠ 0) (hσ_deg : σ.totalDegree = k)
    (hσ_sq : Squarefree σ) (hσX' : ∀ P ∈ X', MvPolynomial.eval P σ = 0) :
    ∃ μ : MvPolynomial (Fin 2) L, IsMaximalCurve L n (k - 2) X μ := by
  have hdiff := curveNodeBound_sub_two_add (n := n) (k := k) (by omega) (by omega)
  have hXX' : X ⊆ X' := hX'_eq ▸ (Finset.subset_insert B₁ X).trans
    ((Finset.subset_insert B₂ _).trans (Finset.subset_insert B₃ _))
  have hσX : ∀ P ∈ X, MvPolynomial.eval P σ = 0 := fun P hP ↦ hσX' P (hXX' hP)
  obtain ⟨X'', hX'X'', hσX'', hX''_max⟩ :=
    exists_isMaximalCurve_superset (by omega : k ≤ n) hσ_sq hσ_deg hX'_ind hσX'
  obtain ⟨hX''_ind, hX''_card⟩ := card_of_isMaximalCurve_on hX''_max hσX''
  have hX''_eq : X' ∪ (X'' \ X') = X'' := Finset.union_sdiff_of_subset hX'X''
  obtain ⟨A₀, hdisj₀, hA₀_card_eq, hXA₀_ind, hσA₀, hA₀_uniq⟩ :=
    exists_replace_subset_unique_irreducible_factor Finset.disjoint_sdiff
      (hX''_eq.symm ▸ hX''_ind) (by omega) (hX''_eq.symm ▸ hσX'')
  have hA₀_card : A₀.card = 2 * (n - k) := by
    rw [hA₀_card_eq, Finset.card_sdiff_of_subset hX'X'', hX''_card, hX'_card]
    omega
  by_cases hbad : ∃ l : MvPolynomial (Fin 2) L, IsLine L l ∧ l ∣ σ ∧
      n - k + 2 ≤ (A₀.filter fun P ↦ MvPolynomial.eval P l = 0).card
  · obtain ⟨l, hl, ⟨q, hσ_eq⟩, hbig⟩ := hbad
    have hq_ne : q ≠ 0 := (mul_ne_zero_iff.mp (hσ_eq ▸ hσ_ne)).2
    have hq_deg : q.totalDegree = k - 1 := by
      have hmul := MvPolynomial.totalDegree_mul_of_isDomain hl.ne_zero hq_ne
      have hl_deg : l.totalDegree = 1 := (isLine_def L l).mp hl
      rw [← hσ_eq, hσ_deg, hl_deg] at hmul
      omega
    by_cases hqX : ∀ P ∈ X, MvPolynomial.eval P q = 0
    · exact exists_isMaximalCurve_of_exists_curve_sub_one_algClosed (by omega) hkn hX hcard
        hfour hq_ne hq_deg.le hqX
    · push Not at hqX
      obtain ⟨x₀, hx₀X, hx₀q⟩ := hqX
      obtain ⟨A, hdisjA, hA_card, hXA_ind, hσA, hA_uniq, hAl_card⟩ :=
        reduce_line_excess hk3 hkn hXX' hσ_sq hσ_eq hl hq_deg hσX hx₀X hx₀q
          ((A₀.filter fun P ↦ MvPolynomial.eval P l = 0).card - (n - k + 1)) A₀
          hdisj₀ hA₀_card hXA₀_ind hσA₀ hA₀_uniq (by omega)
      refine exists_line_dvd_of_nonfactor_pairing hk3 hkn hX hcard hfour hv₀_ind hv₀_van
        hl₀ hl₀B₁ hl₀B₂ hl₀B₃ hl₀X hX'_eq hX'_card hσ_ne hσ_deg hσX'
        hdisjA hA_card hXA_ind hσA hA_uniq fun l' hl' hl'_dvd ↦ ?_
      by_cases hass : Associated l' l
      · have hfilt : A.filter (fun P ↦ MvPolynomial.eval P l' = 0) =
            A.filter (fun P ↦ MvPolynomial.eval P l = 0) :=
          Finset.filter_congr fun P _ ↦ eval_eq_zero_iff_of_associated hass P
        rw [hfilt, hAl_card]
      · have hdisjF := filter_line_disjoint_of_not_associated
          hA_uniq hl' hl'_dvd hl ⟨q, hσ_eq⟩ hass
        have hle := Finset.card_le_card (Finset.subset_sdiff.mpr
          ⟨Finset.filter_subset _ _, hdisjF⟩)
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hA_card, hAl_card] at hle
        omega
  · push Not at hbad
    exact exists_line_dvd_of_nonfactor_pairing hk3 hkn hX hcard hfour hv₀_ind hv₀_van
      hl₀ hl₀B₁ hl₀B₂ hl₀B₃ hl₀X hX'_eq hX'_card hσ_ne hσ_deg hσX'
      hdisj₀ hA₀_card hXA₀_ind hσA₀ hA₀_uniq fun l hl hdvd ↦ Nat.le_of_lt_succ (hbad l hl hdvd)

private lemma exists_isMaximalCurve_of_four_le_finrank_algClosed {L : Type*} [Field L]
    [IsAlgClosed L] {n k : ℕ} (hk3 : 3 ≤ k) (hkn : k + 1 ≤ n) {X : Finset (Fin 2 → L)}
    (hX : IsIndependent L n X) (hcard : X.card = curveNodeBound n (k - 2) + 2)
    (hfour : 4 ≤ finrank L (vanishingSubspace L k X)) :
    ∃ μ : MvPolynomial (Fin 2) L, IsMaximalCurve L n (k - 2) X μ := by
  classical
  obtain ⟨v₀, hv₀_ind, hv₀_van⟩ : ∃ v₀ : Fin 4 → MvPolynomial.restrictTotalDegree (Fin 2) L k,
      LinearIndependent L v₀ ∧ ∀ i, v₀ i ∈ vanishingSubspace L k X := by
    let _ : Module.Free L ↥(vanishingSubspace L k X) :=
      Module.Free.of_divisionRing L ↥(vanishingSubspace L k X)
    let b := Module.finBasis L (vanishingSubspace L k X)
    let e : Fin 4 → Fin (finrank L (vanishingSubspace L k X)) := fun i ↦ ⟨i.1, by omega⟩
    have hbe : LinearIndependent L (fun i ↦ b (e i)) :=
      b.linearIndependent.comp e fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
    exact ⟨fun i ↦ (b (e i)).1,
      hbe.map' (vanishingSubspace L k X).subtype (Submodule.ker_subtype _),
      fun i ↦ (b (e i)).2⟩
  have hdiff := curveNodeBound_sub_two_add (n := n) (k := k) (by omega) (by omega)
  have hle_dim := curveNodeBound_le_planePolyDim n k
  obtain ⟨B₁, B₂, l₀, hl₀, hB₁X, hB₂X₁, hX₂_ind, hl₀B₁, hl₀B₂, hl₀X⟩ :=
    exists_insert_two_avoiding_lines hX (by omega : X.card + 2 ≤ planePolyDim n)
  obtain ⟨v₁, hv₁_ind, _, hv₁_van⟩ := exists_linearIndependent_vanishing_insert hv₀_ind hv₀_van B₁
  obtain ⟨v₂, hv₂_ind, _, hv₂_van⟩ := exists_linearIndependent_vanishing_insert hv₁_ind hv₁_van B₂
  by_cases hB₃_ex : ∃ B₃ : Fin 2 → L, MvPolynomial.eval B₃ l₀ = 0 ∧
      B₃ ∉ insert B₂ (insert B₁ X) ∧ IsIndependent L n (insert B₃ (insert B₂ (insert B₁ X)))
  · obtain ⟨B₃, hl₀B₃, hB₃X₂, hX'_ind⟩ := hB₃_ex
    obtain ⟨X', hX'_eq⟩ : ∃ X' : Finset (Fin 2 → L), X' = insert B₃ (insert B₂ (insert B₁ X)) :=
      ⟨_, rfl⟩
    rw [← hX'_eq] at hX'_ind
    have hXX' : X ⊆ X' := hX'_eq ▸ (Finset.subset_insert B₁ X).trans
      ((Finset.subset_insert B₂ _).trans (Finset.subset_insert B₃ _))
    have hX'_card : X'.card = curveNodeBound n (k - 2) + 5 := by
      rw [hX'_eq, Finset.card_insert_of_notMem hB₃X₂, Finset.card_insert_of_notMem hB₂X₁,
        Finset.card_insert_of_notMem hB₁X, hcard]
    obtain ⟨v₃, hv₃_ind, _, hv₃_van⟩ :=
      exists_linearIndependent_vanishing_insert hv₂_ind hv₂_van B₃
    obtain ⟨σ, hσ_ne, hσ_deg_le, hσX'⟩ : ∃ σ : MvPolynomial (Fin 2) L,
        σ ≠ 0 ∧ σ.totalDegree ≤ k ∧ ∀ P ∈ X', MvPolynomial.eval P σ = 0 :=
      ⟨(v₃ 0).1, fun h ↦ hv₃_ind.ne_zero 0 (Subtype.ext h),
        (MvPolynomial.mem_restrictTotalDegree (Fin 2) k (v₃ 0).1).mp (v₃ 0).2,
        hX'_eq ▸ (mem_vanishingSubspace_iff L).mp (hv₃_van 0)⟩
    have hσX : ∀ P ∈ X, MvPolynomial.eval P σ = 0 := fun P hP ↦ hσX' P (hXX' hP)
    by_cases hσ_deg_lt : σ.totalDegree ≤ k - 1
    · exact exists_isMaximalCurve_of_exists_curve_sub_one_algClosed (by omega) hkn hX hcard
        hfour hσ_ne hσ_deg_lt hσX
    · have hσ_deg : σ.totalDegree = k := by omega
      by_cases hσ_sq : Squarefree σ
      · exact exists_isMaximalCurve_of_squarefree_sigma hk3 hkn hX hcard hfour hv₀_ind hv₀_van
          hl₀ hl₀B₁ hl₀B₂ hl₀B₃ hl₀X hX'_eq hX'_ind hX'_card hσ_ne hσ_deg hσ_sq hσX'
      · simp only [Squarefree, not_forall] at hσ_sq
        obtain ⟨f, ⟨g, hg⟩, hf_nu⟩ := hσ_sq
        have hfg : σ = f * (f * g) := by rw [hg, mul_assoc]
        have hf_ne : f ≠ 0 := by rintro rfl; rw [zero_mul] at hfg; exact hσ_ne hfg
        have hq_ne : f * g ≠ 0 := (mul_ne_zero_iff.mp (hfg ▸ hσ_ne)).2
        have hf_pos : 0 < f.totalDegree := by
          by_contra h0
          exact hf_nu ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hf_ne).mpr (by omega))
        have hq_deg : (f * g).totalDegree ≤ k - 1 := by
          have hmul := MvPolynomial.totalDegree_mul_of_isDomain hf_ne hq_ne
          rw [← hfg, hσ_deg] at hmul
          omega
        have hqX : ∀ P ∈ X, MvPolynomial.eval P (f * g) = 0 := fun P hP ↦ by
          have h := hσX P hP
          rw [hfg, map_mul, map_mul, mul_eq_zero, mul_eq_zero] at h
          rcases h with hf0 | hf0 | hg0
          · simp [hf0]
          · simp [hf0]
          · simp [hg0]
        exact exists_isMaximalCurve_of_exists_curve_sub_one_algClosed (by omega) hkn hX hcard
          hfour hq_ne hq_deg hqX
  · push Not at hB₃_ex
    let p : MvPolynomial (Fin 2) L := (v₂ 0).1
    have hp_ne : p ≠ 0 := fun h ↦ hv₂_ind.ne_zero 0 (Subtype.ext h)
    have hp_deg : p.totalDegree ≤ k :=
      (MvPolynomial.mem_restrictTotalDegree (Fin 2) k p).mp (v₂ 0).2
    have hp_van := (mem_vanishingSubspace_iff L).mp (hv₂_van 0)
    have hp_l₀ : ∀ B : Fin 2 → L, MvPolynomial.eval B l₀ = 0 → MvPolynomial.eval B p = 0 := by
      intro B hBl₀
      by_contra hBp
      have hB_not : B ∉ insert B₂ (insert B₁ X) := fun hmem ↦ hBp (hp_van B hmem)
      have hp_mem_n : p ∈ MvPolynomial.restrictTotalDegree (Fin 2) L n :=
        (MvPolynomial.mem_restrictTotalDegree (Fin 2) n p).mpr (hp_deg.trans (by omega))
      exact hB₃_ex B hBl₀ hB_not
        (isIndependent_insert_of_vanish hX₂_ind hp_mem_n hp_van hBp).2
    obtain ⟨S, hS_card, hSl₀⟩ := exists_finset_card_eval_line_eq_zero hl₀ (k + 1)
    obtain ⟨q, hq⟩ := dvd_of_eval_eq_zero_on_line hl₀ hp_deg (by omega) hSl₀
      (fun B hB ↦ hp_l₀ B (hSl₀ B hB))
    have hq_ne : q ≠ 0 := (mul_ne_zero_iff.mp (hq ▸ hp_ne)).2
    have hq_deg : q.totalDegree ≤ k - 1 := by
      have hmul := MvPolynomial.totalDegree_mul_of_isDomain hl₀.ne_zero hq_ne
      have hl₀_deg : l₀.totalDegree = 1 := (isLine_def L l₀).mp hl₀
      rw [← hq, hl₀_deg] at hmul
      omega
    have hqX : ∀ P ∈ X, MvPolynomial.eval P q = 0 := fun P hP ↦
      (mul_eq_zero.mp (by
        rw [← map_mul, ← hq]
        exact hp_van P (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hP)))).resolve_left
        (hl₀X P hP)
    exact exists_isMaximalCurve_of_exists_curve_sub_one_algClosed (by omega) hkn hX hcard
      hfour hq_ne hq_deg hqX

private lemma exists_isMaximalCurve_of_four_le_finrank {K : Type*} [Field K]
    {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n) {X : Finset (Fin 2 → K)}
    (hX : IsIndependent K n X) (hcard : X.card = curveNodeBound n (k - 2) + 2)
    (hfour : 4 ≤ finrank K (vanishingSubspace K k X)) :
    ∃ μ : MvPolynomial (Fin 2) K, IsMaximalCurve K n (k - 2) X μ := by
  classical
  rcases eq_or_ne k 2 with rfl | hk2'
  · refine ⟨1, (isMaximalCurve_def K n 0 X 1).mpr
      ⟨Nat.zero_le n, hX, by simp, one_ne_zero, MvPolynomial.totalDegree_one, ?_⟩⟩
    rw [natCard_subtype_eq_card_filter X (fun P ↦ MvPolynomial.eval P (1 : MvPolynomial _ K) = 0)]
    simp
  · let L := AlgebraicClosure K
    let XL := X.image (embedPoint K L)
    have hfourL : 4 ≤ finrank L (vanishingSubspace L k XL) := by
      rw [finrank_vanishingSubspace_embedPoint]
      exact hfour
    obtain ⟨μL, hμL⟩ := exists_isMaximalCurve_of_four_le_finrank_algClosed (L := L)
      (by omega) hkn (isIndependent_embedPoint_iff.mpr hX)
      (by rw [Finset.card_image_of_injective X (embedPoint_injective (L := L)), hcard])
      hfourL
    exact exists_isMaximalCurve_descent hμL

/-- **Dimension bound** (Abstract & Section 3): if `X` is an `n`-independent set of
`d(n, k - 2) + 2` nodes with `2 ≤ k` and `k + 1 ≤ n`, then the space of degree-`≤ k` curves
passing through `X` has dimension at most `4`. -/
theorem finrank_vanishingSubspace_le_four_of_card_eq {K : Type*} [Field K] {n k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n) {X : Finset (Fin 2 → K)} (hX : IsIndependent K n X)
    (hcard : X.card = curveNodeBound n (k - 2) + 2) :
    finrank K (vanishingSubspace K k X) ≤ 4 := by
  by_contra hgt
  have hmax := exists_isMaximalCurve_of_four_le_finrank hk2 hkn hX hcard (by omega)
  have heq := finrank_vanishingSubspace_eq_four_of_exists_isMaximalCurve hk2 hkn hX hcard hmax
  omega

/-- **Main theorem** (Theorem 3.3): for an `n`-independent set `X` of
`d(n, k - 2) + 2` nodes with `2 ≤ k` and `k + 1 ≤ n`, the degree-`≤ k` vanishing subspace has
dimension `4` if and only if `X` admits a maximal curve of degree `k - 2`. -/
theorem finrank_vanishingSubspace_eq_four_iff_exists_isMaximalCurve {K : Type*} [Field K]
    {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n) {X : Finset (Fin 2 → K)}
    (hX : IsIndependent K n X) (hcard : X.card = curveNodeBound n (k - 2) + 2) :
    finrank K (vanishingSubspace K k X) = 4 ↔
      ∃ μ : MvPolynomial (Fin 2) K, IsMaximalCurve K n (k - 2) X μ :=
  ⟨fun hdim ↦ exists_isMaximalCurve_of_four_le_finrank hk2 hkn hX hcard hdim.ge,
   fun hmax ↦ finrank_vanishingSubspace_eq_four_of_exists_isMaximalCurve hk2 hkn hX hcard hmax⟩

/-- **Main theorem (four-curve form)** (Theorem 3.3): for an `n`-independent set `X`
of `d(n, k - 2) + 2` nodes with `2 ≤ k` and `k + 1 ≤ n`, four linearly independent curves of
degree `≤ k` pass through `X` if and only if `X` admits a maximal curve of degree `k - 2`. -/
theorem exists_four_curves_iff_exists_isMaximalCurve {K : Type*} [Field K] {n k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n) {X : Finset (Fin 2 → K)} (hX : IsIndependent K n X)
    (hcard : X.card = curveNodeBound n (k - 2) + 2) :
    (∃ p : Fin 4 → MvPolynomial (Fin 2) K, LinearIndependent K p ∧
        (∀ i, (p i).totalDegree ≤ k) ∧ ∀ i, ∀ A ∈ X, MvPolynomial.eval A (p i) = 0) ↔
      ∃ μ : MvPolynomial (Fin 2) K, IsMaximalCurve K n (k - 2) X μ := by
  rw [← finrank_vanishingSubspace_eq_four_iff_exists_isMaximalCurve hk2 hkn hX hcard]
  constructor
  · rintro ⟨p, hp_ind, hp_deg, hp_van⟩
    let v : Fin 4 → vanishingSubspace K k X := fun i ↦
      ⟨⟨p i, (MvPolynomial.mem_restrictTotalDegree (Fin 2) k (p i)).mpr (hp_deg i)⟩,
        (mem_vanishingSubspace_iff K).mpr (hp_van i)⟩
    let ι : vanishingSubspace K k X →ₗ[K] MvPolynomial (Fin 2) K :=
      (MvPolynomial.restrictTotalDegree (Fin 2) K k).subtype.comp
        (vanishingSubspace K k X).subtype
    have hv_ind : LinearIndependent K v := LinearIndependent.of_comp ι hp_ind
    have h4_le : 4 ≤ finrank K (vanishingSubspace K k X) := by
      simpa using hv_ind.fintype_card_le_finrank
    have hle4 := finrank_vanishingSubspace_le_four_of_card_eq hk2 hkn hX hcard
    omega
  · intro hdim
    let _ : Module.Free K ↥(vanishingSubspace K k X) :=
      Module.Free.of_divisionRing K ↥(vanishingSubspace K k X)
    let b := Module.finBasis K (vanishingSubspace K k X)
    let ι : vanishingSubspace K k X →ₗ[K] MvPolynomial (Fin 2) K :=
      (MvPolynomial.restrictTotalDegree (Fin 2) K k).subtype.comp
        (vanishingSubspace K k X).subtype
    have hι_ker : LinearMap.ker ι = ⊥ :=
      LinearMap.ker_eq_bot.mpr fun x y h ↦ Subtype.ext (Subtype.ext h)
    let e : Fin 4 → Fin (finrank K (vanishingSubspace K k X)) := fun i ↦ ⟨i.1, by omega⟩
    have hbe : LinearIndependent K (fun i ↦ b (e i)) :=
      b.linearIndependent.comp e fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
    have hb_ind := hbe.map' ι hι_ker
    refine ⟨fun i ↦ (b (e i)).1.1, hb_ind,
      fun i ↦ (MvPolynomial.mem_restrictTotalDegree (Fin 2) k (b (e i)).1.1).mp (b (e i)).1.2,
      fun i ↦ (mem_vanishingSubspace_iff K).mp (b (e i)).2⟩

/-! ### 4. Non-Vacuity Witness (`n = 4, k = 3` over `ℝ`) -/

private def sevenPt : Fin 7 → Fin 2 → ℝ
  | 0 => ![0, 0]
  | 1 => ![1, 0]
  | 2 => ![2, 0]
  | 3 => ![3, 0]
  | 4 => ![4, 0]
  | 5 => ![0, 1]
  | 6 => ![1, 1]

private noncomputable def sevenRawPoly : Fin 7 → MvPolynomial (Fin 2) ℝ
  | 0 => (MvPolynomial.X 0 + MvPolynomial.C 2 * MvPolynomial.X 1 - MvPolynomial.C 2) *
      (MvPolynomial.X 0 + MvPolynomial.C 2 * MvPolynomial.X 1 - MvPolynomial.C 3) *
      (MvPolynomial.X 0 - MvPolynomial.C 1) * (MvPolynomial.X 0 - MvPolynomial.C 4)
  | 1 => (MvPolynomial.X 0 + MvPolynomial.C 2 * MvPolynomial.X 1 - MvPolynomial.C 2) *
      (MvPolynomial.X 0 + MvPolynomial.C 2 * MvPolynomial.X 1 - MvPolynomial.C 3) *
      MvPolynomial.X 0 * (MvPolynomial.X 0 - MvPolynomial.C 4)
  | 2 => MvPolynomial.X 0 * (MvPolynomial.X 0 - MvPolynomial.C 1) *
      (MvPolynomial.X 0 - MvPolynomial.C 3) * (MvPolynomial.X 0 - MvPolynomial.C 4)
  | 3 => MvPolynomial.X 0 * (MvPolynomial.X 0 - MvPolynomial.C 1) *
      (MvPolynomial.X 0 - MvPolynomial.C 2) * (MvPolynomial.X 0 - MvPolynomial.C 4)
  | 4 => MvPolynomial.X 0 * (MvPolynomial.X 0 - MvPolynomial.C 1) *
      (MvPolynomial.X 0 - MvPolynomial.C 2) * (MvPolynomial.X 0 - MvPolynomial.C 3)
  | 5 => MvPolynomial.X 1 * (MvPolynomial.C 1 - MvPolynomial.X 0)
  | 6 => MvPolynomial.X 1 * MvPolynomial.X 0

private lemma sevenRawPoly_totalDegree_le (i : Fin 7) :
    (sevenRawPoly i).totalDegree ≤ 4 := by
  have hx : ∀ j : Fin 2, (MvPolynomial.X j : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := fun j ↦ by
    rw [MvPolynomial.X]
    exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
  have hsubC : ∀ (j : Fin 2) (c : ℝ),
      (MvPolynomial.X j - MvPolynomial.C c : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
    fun j c ↦ (MvPolynomial.totalDegree_sub _ _).trans (max_le (hx j) (by simp))
  have hCsub : (MvPolynomial.C 1 - MvPolynomial.X (0 : Fin 2) :
      MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (hx 0))
  have hlin : ∀ c : ℝ,
      (MvPolynomial.X 0 + MvPolynomial.C 2 * MvPolynomial.X 1 - MvPolynomial.C c :
        MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := fun c ↦ by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hx 0) ((MvPolynomial.totalDegree_mul _ _).trans (by simp)))
  have hmul4 : ∀ a b c d : MvPolynomial (Fin 2) ℝ,
      a.totalDegree ≤ 1 → b.totalDegree ≤ 1 → c.totalDegree ≤ 1 → d.totalDegree ≤ 1 →
      (a * b * c * d).totalDegree ≤ 4 := fun a b c d ha hb hc hd ↦ by
    have h1 := (MvPolynomial.totalDegree_mul a b).trans (by omega : _ ≤ 2)
    have h2 := (MvPolynomial.totalDegree_mul (a * b) c).trans (by omega : _ ≤ 3)
    exact (MvPolynomial.totalDegree_mul _ d).trans (by omega)
  fin_cases i
  · exact hmul4 _ _ _ _ (hlin 2) (hlin 3) (hsubC 0 1) (hsubC 0 4)
  · exact hmul4 _ _ _ _ (hlin 2) (hlin 3) (hx 0) (hsubC 0 4)
  · exact hmul4 _ _ _ _ (hx 0) (hsubC 0 1) (hsubC 0 3) (hsubC 0 4)
  · exact hmul4 _ _ _ _ (hx 0) (hsubC 0 1) (hsubC 0 2) (hsubC 0 4)
  · exact hmul4 _ _ _ _ (hx 0) (hsubC 0 1) (hsubC 0 2) (hsubC 0 3)
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by have := hx 1; omega)
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by have := hx 0; have := hx 1; omega)

/-- **Non-vacuity witness** (`n = 4, k = 3` over `ℝ`): the seven-node configuration
`{(0,0), (1,0), (2,0), (3,0), (4,0), (0,1), (1,1)}` is `4`-independent of cardinality
`d(4, 3 - 2) + 2 = 7`, admits the maximal line `X 1` (`y = 0`) of degree `1`, and has
degree-`≤ 3` vanishing subspace of dimension `4`. -/
theorem example_sevenNodes_mainTheorem :
    let X : Finset (Fin 2 → ℝ) :=
      {![0, 0], ![1, 0], ![2, 0], ![3, 0], ![4, 0], ![0, 1], ![1, 1]}
    IsIndependent ℝ 4 X ∧ X.card = curveNodeBound 4 (3 - 2) + 2 ∧
      IsMaximalCurve ℝ 4 1 X (MvPolynomial.X 1) ∧
      finrank ℝ (vanishingSubspace ℝ 3 X) = 4 := by
  intro X
  have hpt_inj : Function.Injective sevenPt := by
    intro a b h
    fin_cases a <;> fin_cases b <;>
      first | rfl |
        (have h0 := congrFun h 0; dsimp [sevenPt] at h0; linarith) |
        (have h1 := congrFun h 1; dsimp [sevenPt] at h1; linarith)
  have hX_eq : X = Finset.univ.image sevenPt := by
    ext P
    simp only [X, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨6, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [sevenPt]
  have hX_card : X.card = curveNodeBound 4 (3 - 2) + 2 := by
    rw [hX_eq, Finset.card_image_of_injective _ hpt_inj, Finset.card_univ, Fintype.card_fin]
    decide
  have hX_ind : IsIndependent ℝ 4 X := by
    intro A hA
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (hX_eq ▸ hA)
    let c : ℝ := (MvPolynomial.eval (sevenPt i) (sevenRawPoly i))⁻¹
    have hdiag : MvPolynomial.eval (sevenPt i) (sevenRawPoly i) ≠ 0 := by
      fin_cases i <;> simp [sevenRawPoly, sevenPt] <;> norm_num
    refine ⟨MvPolynomial.C c * sevenRawPoly i, hA,
      (MvPolynomial.mem_restrictTotalDegree (Fin 2) 4 _).mpr
        ((MvPolynomial.totalDegree_mul _ _).trans (by simpa using sevenRawPoly_totalDegree_le i)),
      ?_, ?_⟩
    · simp only [map_mul, MvPolynomial.eval_C, c]
      exact inv_mul_cancel₀ hdiag
    · intro B hB hBA
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (hX_eq ▸ hB)
      have hji : j ≠ i := fun h ↦ hBA (congrArg sevenPt h)
      have hoff : MvPolynomial.eval (sevenPt j) (sevenRawPoly i) = 0 := by
        fin_cases i <;> fin_cases j <;>
          solve | exact absurd rfl hji | simp [sevenRawPoly, sevenPt] |
            (simp [sevenRawPoly, sevenPt]; norm_num)
      simp [hoff]
  have hmax : IsMaximalCurve ℝ 4 1 X (MvPolynomial.X 1) := by
    refine (isMaximalCurve_def ℝ 4 1 X (MvPolynomial.X 1)).mpr
      ⟨by decide, hX_ind, by rw [hX_card]; decide, MvPolynomial.X_ne_zero 1,
        MvPolynomial.totalDegree_X 1, ?_⟩
    rw [natCard_subtype_eq_card_filter X (fun A ↦ MvPolynomial.eval A (MvPolynomial.X 1) = 0)]
    have hfilt : X.filter (fun A ↦ MvPolynomial.eval A (MvPolynomial.X 1) = 0) =
        ({0, 1, 2, 3, 4} : Finset (Fin 7)).image sevenPt := by
      ext P
      simp only [Finset.mem_filter, hX_eq, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, MvPolynomial.eval_X]
      constructor
      · rintro ⟨⟨i, rfl⟩, hi⟩
        refine ⟨i, ?_, rfl⟩
        fin_cases i <;> simp_all [sevenPt]
      · rintro ⟨i, hi, rfl⟩
        refine ⟨⟨i, rfl⟩, ?_⟩
        rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [sevenPt]
    rw [hfilt, Finset.card_image_of_injective _ hpt_inj]
    decide
  have hdim : finrank ℝ (vanishingSubspace ℝ 3 X) = 4 :=
    (finrank_vanishingSubspace_eq_four_iff_exists_isMaximalCurve
      (by decide) (by decide) hX_ind hX_card).mpr ⟨MvPolynomial.X 1, hmax⟩
  exact ⟨hX_ind, hX_card, hmax, hdim⟩

end Papers.arxiv_1903_10874
