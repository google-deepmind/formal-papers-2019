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
public import Papers.arxiv_1903_10874.MetricPerturbation

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.Algebra.MvPolynomial.Units

/-!
# Curve Uniqueness and Two-Curve Characterization for `n`-Independent Nodes

Formalization of the curve-uniqueness, linear-independence drop, and two-curve maximal
characterization results from Sections 2 and 3 of Hakopian and Kloyan, *On the dimension of spaces
of algebraic curves passing through $n$-independent nodes* (`arXiv:1903.10874v4`), together with
line irreducibility and avoidance, unique-component node replacement, and maximal-curve descent
over arbitrary fields. All proofs run under standard Lean axioms.

## Main declarations

* Line & UFD helpers: `isLine_irreducible`, `exists_line_through_not_dvd`,
  `dvd_of_dvd_mul_prod_lines`.
* Unique irreducible factor & replacement: `HasUniqueIrreducibleFactor`,
  `hasUniqueIrreducibleFactor_def`, `HasUniqueIrreducibleFactor.eval_ne_zero_of_mul_squarefree`,
  `exists_replace_subset_unique_irreducible_factor`.
* Descent & hyperplane drop: `exists_isMaximalCurve_descent`,
  `exists_linearIndependent_vanishing_insert`.
* Curve uniqueness & two-curve characterization: `finrank_vanishingSubspace_le_one_of_card_eq`,
  `unique_curve_of_card_eq_curveNodeBound_add_two`,
  `finrank_vanishingSubspace_le_two_of_card_eq`,
  `finrank_vanishingSubspace_eq_two_iff_exists_isMaximalCurve`,
  `exists_two_curves_iff_exists_isMaximalCurve`.

## Source correspondence

* `main.tex` (`arXiv:1903.10874v4`):
  - Lemma 2.11 (Section 2): `exists_linearIndependent_vanishing_insert`.
  - Theorem 3.1 (Section 3, citing [HT], Thm. 1):
    `finrank_vanishingSubspace_le_one_of_card_eq`,
    `unique_curve_of_card_eq_curveNodeBound_add_two`.
  - Theorem 3.2 (Section 3, citing [HakTor], Thm. 4.2):
    `finrank_vanishingSubspace_le_two_of_card_eq`,
    `finrank_vanishingSubspace_eq_two_iff_exists_isMaximalCurve`,
    `exists_two_curves_iff_exists_isMaximalCurve`.
-/

public section

namespace Papers.arxiv_1903_10874

open PaperLib.PlaneInterpolation Module

/-! ### 1. Line Irreducibility, Line Avoidance, and UFD Helpers -/

/-- Every bivariate line (`l.totalDegree = 1`) over a field `K` is irreducible in `K[x, y]`. -/
theorem isLine_irreducible {K : Type*} [Field K] {l : MvPolynomial (Fin 2) K}
    (hl : IsLine K l) : Irreducible l := by
  have hl_deg : l.totalDegree = 1 := (isLine_def K l).mp hl
  have hl_ne : l ≠ 0 := hl.ne_zero
  refine ⟨fun hu ↦ by have := (MvPolynomial.isUnit_iff_totalDegree_eq_zero hl_ne).mp hu; omega,
    fun a b hab ↦ ?_⟩
  have ha : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hl_ne)
  have hb : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hl_ne)
  have hdeg := MvPolynomial.totalDegree_mul_of_isDomain ha hb
  rw [← hab, hl_deg] at hdeg
  rcases (by omega : a.totalDegree = 0 ∨ b.totalDegree = 0) with ha0 | hb0
  · exact Or.inl ((MvPolynomial.isUnit_iff_totalDegree_eq_zero ha).mpr ha0)
  · exact Or.inr ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hb).mpr hb0)

/-- Over an infinite field `K`, for any point `A ∈ K^2` and nonzero bivariate polynomial `σ`, there
is a line through `A` that does not divide `σ`. -/
theorem exists_line_through_not_dvd {K : Type*} [Field K] [Infinite K] (A : Fin 2 → K)
    {σ : MvPolynomial (Fin 2) K} (hσ : σ ≠ 0) :
    ∃ l : MvPolynomial (Fin 2) K, IsLine K l ∧ MvPolynomial.eval A l = 0 ∧ ¬ l ∣ σ := by
  classical
  let Q (t : K) : Fin 2 → K := ![A 0 + 1, A 1 + t]
  let l (t : K) : MvPolynomial (Fin 2) K := lineThrough A (Q t)
  have hl_line (t : K) : IsLine K (l t) :=
    isLine_lineThrough fun h ↦ by have := congrFun h 0; simp [Q] at this
  have hl_not_assoc {t₁ t₂ : K} : Associated (l t₁) (l t₂) → t₁ = t₂ := fun ⟨u, hu⟩ ↦ by
    let c : K := (u : MvPolynomial (Fin 2) K).coeff 0
    have hc : (u : MvPolynomial (Fin 2) K) = MvPolynomial.C c :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
        ((MvPolynomial.isUnit_iff_totalDegree_eq_zero u.ne_zero).mp u.isUnit)
    have hev1 := congrArg (MvPolynomial.eval ![A 0, A 1 + 1]) hu
    have hev2 := congrArg (MvPolynomial.eval ![A 0 + 1, A 1]) hu
    simp only [l, Q, map_mul, hc, MvPolynomial.eval_C, eval_lineThrough, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_sub_cancel_left, sub_self, mul_zero, zero_sub, mul_one] at hev1 hev2
    have hc1 : c = 1 := neg_inj.mp (by simpa using hev1)
    simpa [hc1] using hev2
  by_contra hall; push Not at hall
  choose f hf_mem hf_ass using fun t : K ↦
    UniqueFactorizationMonoid.exists_mem_factors_of_dvd hσ
      (isLine_irreducible (hl_line t)) (hall (l t) (hl_line t) (eval_lineThrough_left A (Q t)))
  have _ : Finite K := Finite.of_injective
    (fun t : K ↦ (⟨f t, Multiset.mem_toFinset.mpr (hf_mem t)⟩ :
      (UniqueFactorizationMonoid.factors σ).toFinset))
    fun t₁ t₂ h ↦ by
      have hfeq : f t₁ = f t₂ := congrArg Subtype.val h
      exact hl_not_assoc ((hf_ass t₁).trans (hfeq ▸ (hf_ass t₂).symm))
  exact not_finite K

/-- If `σ` divides `r * ∏ i ∈ s, l i` where each `l i` is a line not dividing `σ`, then `σ ∣ r`. -/
theorem dvd_of_dvd_mul_prod_lines {K : Type*} [Field K] {ι : Type*} (s : Finset ι)
    {σ r : MvPolynomial (Fin 2) K} {l : ι → MvPolynomial (Fin 2) K}
    (hl : ∀ i ∈ s, IsLine K (l i)) (hndvd : ∀ i ∈ s, ¬ l i ∣ σ)
    (hdvd : σ ∣ r * ∏ i ∈ s, l i) : σ ∣ r := by
  classical
  induction s using Finset.induction_on generalizing r with
  | empty => simpa using hdvd
  | @insert a s has ih =>
    rw [Finset.prod_insert has, ← mul_assoc] at hdvd
    obtain ⟨q, hq⟩ := ih (fun i hi ↦ hl i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hndvd i (Finset.mem_insert_of_mem hi)) hdvd
    have hla := hl a (Finset.mem_insert_self a s)
    have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp (isLine_irreducible hla)
    obtain ⟨q', rfl⟩ := (hprime.dvd_or_dvd ⟨r, by rw [← hq, mul_comm]⟩).resolve_left
      (hndvd a (Finset.mem_insert_self a s))
    exact ⟨q', mul_right_cancel₀ hla.ne_zero (by rw [hq]; ring)⟩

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
  · have hmul := MvPolynomial.totalDegree_mul_of_isDomain hp_ne hr_ne; rw [← hr] at hmul
    let c : K := r.coeff 0
    have hrC : r = MvPolynomial.C c := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega)
    exact ⟨c, by rw [hr, hrC, mul_comm]⟩

private lemma exists_factor_not_dvd_of_squarefree {R : Type*} [CommMonoidWithZero R]
    [UniqueFactorizationMonoid R] {q p : R} (hq_sq : Squarefree q) (hq_ne : q ≠ 0)
    (hndvd : ¬ q ∣ p) : ∃ w ∈ UniqueFactorizationMonoid.factors q, ¬ w ∣ p := by
  by_contra hall; push Not at hall
  have hprod_dvd : ∀ m : Multiset R, Squarefree m.prod → (∀ w ∈ m, w ∣ p) → m.prod ∣ p := by
    intro m; induction m using Multiset.induction_on with
    | empty => intro _ _; simp
    | cons a s ih =>
      intro hsq hdvd; rw [Multiset.prod_cons] at hsq ⊢
      exact (IsRelPrime.of_squarefree_mul hsq).mul_dvd (hdvd a (Multiset.mem_cons_self a s))
        (ih hsq.of_mul_right fun w hw ↦ hdvd w (Multiset.mem_cons_of_mem hw))
  exact hndvd ((UniqueFactorizationMonoid.factors_prod hq_ne).dvd'.trans
    (hprod_dvd _ ((UniqueFactorizationMonoid.factors_prod hq_ne).squarefree_iff.mpr hq_sq) hall))

private lemma curveNodeBound_eq_prev_add {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    curveNodeBound n k = curveNodeBound n (k - 1) + (n - k + 2) := by
  have hstep := curveNodeBound_succ_sub (n := n) (k := k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega] at hstep
  have hmono := (curveNodeBound_strictMonoOn n).monotoneOn
    (by simp; omega : k - 1 ∈ Set.Iic n) (by simp; omega : k ∈ Set.Iic n) (by omega)
  omega

private lemma totalDegree_eq_and_squarefree_of_card_gt {K : Type*} [Field K] {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) {X : Finset (Fin 2 → K)} (hX : IsIndependent K n X)
    (hcard : curveNodeBound n (k - 1) < X.card) {p : MvPolynomial (Fin 2) K}
    (hp_ne : p ≠ 0) (hp_deg : p.totalDegree ≤ k) (hpX : ∀ A ∈ X, MvPolynomial.eval A p = 0) :
    p.totalDegree = k ∧ Squarefree p := by
  have hdeg : p.totalDegree = k := by
    by_contra hne
    have := card_subset_curve_le_of_totalDegree_le (n := n) (k := k - 1) (by omega)
      hp_ne (by omega) hX hpX
    omega
  refine ⟨hdeg, fun f hf_sq ↦ ?_⟩
  by_contra hf_nu
  have hf_ne : f ≠ 0 := by rintro rfl; rw [zero_mul] at hf_sq; exact hp_ne (zero_dvd_iff.mp hf_sq)
  have hf_pos : 0 < f.totalDegree := by
    by_contra h0; exact hf_nu ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hf_ne).mpr (by omega))
  obtain ⟨g, hg⟩ := hf_sq
  have hqg : p = f * (f * g) := by rw [hg, mul_assoc]
  have hq_ne : f * g ≠ 0 := right_ne_zero_of_mul (by rwa [← hqg])
  have hq_deg : (f * g).totalDegree ≤ k - 1 := by
    have hmul := MvPolynomial.totalDegree_mul_of_isDomain hf_ne hq_ne
    rw [← hqg, hdeg] at hmul; omega
  have := card_subset_curve_le_of_totalDegree_le (n := n) (k := k - 1) (by omega) hq_ne hq_deg hX
    fun A hA ↦ by
      have hpA : MvPolynomial.eval A (f * (f * g)) = 0 := by rw [← hqg]; exact hpX A hA
      simp only [map_mul, mul_eq_zero] at hpA ⊢; tauto
  omega

private lemma ne_C_mul_of_finBasis {K : Type*} [Field K] {k d : ℕ} {X : Finset (Fin 2 → K)}
    (b : Module.Basis (Fin d) K (vanishingSubspace K k X))
    {i j : Fin d} (hij : i ≠ j) (c : K) :
    (b j : MvPolynomial.restrictTotalDegree (Fin 2) K k).1 ≠
      MvPolynomial.C c * (b i : MvPolynomial.restrictTotalDegree (Fin 2) K k).1 := fun heq ↦ by
  have hsub : b j = c • b i := Subtype.ext (Subtype.ext (by simpa [MvPolynomial.smul_eq_C_mul]))
  have hrep := congrArg (fun x ↦ b.repr x j) hsub; simp [hij] at hrep

private lemma card_of_isMaximalCurve_on {K : Type*} [Field K] {n k : ℕ}
    {Y : Finset (Fin 2 → K)} {σ : MvPolynomial (Fin 2) K}
    (hY_max : IsMaximalCurve K n k Y σ) (hσY : ∀ P ∈ Y, MvPolynomial.eval P σ = 0) :
    IsIndependent K n Y ∧ Y.card = curveNodeBound n k := by
  classical
  rcases (isMaximalCurve_def K n k Y σ).mp hY_max with ⟨_, hY_ind, _, _, _, hY_natCard⟩
  rw [natCard_subtype_eq_card_filter Y (fun P ↦ MvPolynomial.eval P σ = 0),
    Finset.filter_true_of_mem hσY] at hY_natCard
  exact ⟨hY_ind, hY_natCard⟩

/-! ### 2. Unique Irreducible Factor and Subset Replacement -/

/-- Predicate asserting that the node `A` lies on an irreducible factor `w` of `σ` that is unique
up to associates among all irreducible factors of `σ` vanishing at `A`. -/
@[expose]
def HasUniqueIrreducibleFactor (K : Type*) [Field K] (σ : MvPolynomial (Fin 2) K)
    (A : Fin 2 → K) : Prop :=
  ∃ w : MvPolynomial (Fin 2) K, Irreducible w ∧ w ∣ σ ∧ MvPolynomial.eval A w = 0 ∧
    ∀ u : MvPolynomial (Fin 2) K, Irreducible u → u ∣ σ →
      MvPolynomial.eval A u = 0 → Associated u w

/-- Definitional characterization of `HasUniqueIrreducibleFactor`. -/
theorem hasUniqueIrreducibleFactor_def (K : Type*) [Field K] (σ : MvPolynomial (Fin 2) K)
    (A : Fin 2 → K) :
    HasUniqueIrreducibleFactor K σ A ↔
      ∃ w : MvPolynomial (Fin 2) K, Irreducible w ∧ w ∣ σ ∧ MvPolynomial.eval A w = 0 ∧
        ∀ u : MvPolynomial (Fin 2) K, Irreducible u → u ∣ σ →
          MvPolynomial.eval A u = 0 → Associated u w := Iff.rfl

private lemma HasUniqueIrreducibleFactor.dvd_of_irreducible {K : Type*} [Field K]
    {σ u₁ u₂ : MvPolynomial (Fin 2) K} {A : Fin 2 → K} (hA : HasUniqueIrreducibleFactor K σ A)
    (hu₁ : Irreducible u₁) (hd₁ : u₁ ∣ σ) (he₁ : MvPolynomial.eval A u₁ = 0)
    (hu₂ : Irreducible u₂) (hd₂ : u₂ ∣ σ) (he₂ : MvPolynomial.eval A u₂ = 0) : u₁ ∣ u₂ := by
  obtain ⟨w, -, -, -, huniq⟩ := hA
  exact ((huniq u₁ hu₁ hd₁ he₁).trans (huniq u₂ hu₂ hd₂ he₂).symm).dvd

/-- If `l * q` is squarefree with `l` a line vanishing at `A` and `A` lies on a unique irreducible
factor of `l * q`, then `q` does not vanish at `A`. -/
theorem HasUniqueIrreducibleFactor.eval_ne_zero_of_mul_squarefree {K : Type*} [Field K]
    {l q : MvPolynomial (Fin 2) K} (hsq : Squarefree (l * q)) (hl : IsLine K l)
    {A : Fin 2 → K} (hA : HasUniqueIrreducibleFactor K (l * q) A)
    (hlA : MvPolynomial.eval A l = 0) : MvPolynomial.eval A q ≠ 0 := by
  intro hqA
  let F := UniqueFactorizationMonoid.factors q
  have hF_eval : MvPolynomial.eval A F.prod = 0 := by
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod (right_ne_zero_of_mul hsq.ne_zero)
    have hmul : MvPolynomial.eval A F.prod * MvPolynomial.eval A (u : MvPolynomial (Fin 2) K) = 0 :=
      by rw [← map_mul, hu, hqA]
    exact (mul_eq_zero.mp hmul).resolve_right (u.isUnit.map (MvPolynomial.eval A)).ne_zero
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hF_eval
  obtain ⟨u, hu_mem, huA⟩ := hF_eval
  have hu_dvd_q := UniqueFactorizationMonoid.dvd_of_mem_factors hu_mem
  obtain ⟨c, hc⟩ := (hA.dvd_of_irreducible (isLine_irreducible hl) (dvd_mul_right l q) hlA
    (UniqueFactorizationMonoid.irreducible_of_factor u hu_mem)
    (dvd_mul_of_dvd_right hu_dvd_q l) huA).trans hu_dvd_q
  exact (isLine_irreducible hl).not_isUnit (hsq l ⟨c, by rw [hc, mul_assoc]⟩)

/-- Over an algebraically closed field `K`, given disjoint `X` and `A` with `X ∪ A` `n`-independent
and lying on a curve `σ` of positive degree, `A` can be replaced by a disjoint set `A'` of the same
cardinality keeping `X ∪ A'` `n`-independent and on `σ`, such that every node of `A'` lies on a
unique irreducible factor of `σ`. -/
theorem exists_replace_subset_unique_irreducible_factor {K : Type*} [Field K] [IsAlgClosed K]
    [DecidableEq K] {n : ℕ} {X A : Finset (Fin 2 → K)} (hdisj : Disjoint X A)
    (hXA : IsIndependent K n (X ∪ A)) {σ : MvPolynomial (Fin 2) K}
    (hσ_deg : 1 ≤ σ.totalDegree) (hσ : ∀ P ∈ X ∪ A, MvPolynomial.eval P σ = 0) :
    ∃ A' : Finset (Fin 2 → K), Disjoint X A' ∧ A'.card = A.card ∧
      IsIndependent K n (X ∪ A') ∧ (∀ P ∈ A', MvPolynomial.eval P σ = 0) ∧
      (∀ P ∈ A', HasUniqueIrreducibleFactor K σ P) := by
  induction A using Finset.induction_on generalizing X with
  | empty => exact ⟨∅, Finset.disjoint_empty_right X, rfl, hXA,
      fun _ h ↦ absurd h (Finset.notMem_empty _), fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | @insert a s has ih =>
    have ha_mem : a ∈ X ∪ insert a s := Finset.mem_union_right X (Finset.mem_insert_self a s)
    obtain ⟨a', ha'_not, hXA', hσa', w, hw_irr, hw_dvd, hwa', huniq⟩ :=
      exists_replace_unique_irreducible_factor hXA ha_mem hσ_deg (hσ a ha_mem)
    rw [Finset.erase_union_distrib,
      Finset.erase_eq_of_notMem (Finset.disjoint_right.mp hdisj (Finset.mem_insert_self a s)),
      Finset.erase_insert has] at ha'_not hXA'
    obtain ⟨s', hs'_disj, hs'_card, hs'_ind, hs'_σ, hs'_uniq⟩ := ih
      (Finset.disjoint_insert_left.mpr
        ⟨fun h ↦ ha'_not (Finset.mem_union_right X h), hdisj.mono_right (Finset.subset_insert a s)⟩)
      (by rwa [Finset.insert_union]) fun P hP ↦ by
        simp only [Finset.mem_union, Finset.mem_insert] at hP
        exact hP.elim
          (fun h ↦ h.elim (fun e ↦ e ▸ hσa') (fun hX ↦ hσ P (Finset.mem_union_left _ hX)))
          (fun hs ↦ hσ P (Finset.mem_union_right _ (Finset.mem_insert_of_mem hs)))
    have ha'_nots' : a' ∉ s' := Finset.disjoint_left.mp hs'_disj (Finset.mem_insert_self a' X)
    refine ⟨insert a' s', Finset.disjoint_insert_right.mpr
        ⟨fun h ↦ ha'_not (Finset.mem_union_left s h),
          hs'_disj.mono_left (Finset.subset_insert a' X)⟩,
      by rw [Finset.card_insert_of_notMem ha'_nots', Finset.card_insert_of_notMem has, hs'_card],
      by rwa [Finset.union_insert, ← Finset.insert_union],
      fun P hP ↦ (Finset.mem_insert.mp hP).elim (fun e ↦ e ▸ hσa') (hs'_σ P),
      fun P hP ↦ (Finset.mem_insert.mp hP).elim
        (fun e ↦ e ▸ ⟨w, hw_irr, hw_dvd, hwa', huniq⟩) (hs'_uniq P)⟩

/-! ### 3. Maximal-Curve Descent Across Field Extensions -/

/-- If the embedded node set `X.image (embedPoint K L)` admits a maximal curve of degree `d` over
a field extension `L / K`, then `X` already admits a maximal curve of degree `d` over `K`. -/
theorem exists_isMaximalCurve_descent {K L : Type*} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] {n d : ℕ} {X : Finset (Fin 2 → K)} {μL : MvPolynomial (Fin 2) L}
    (hμL : IsMaximalCurve L n d (X.image (embedPoint K L)) μL) :
    ∃ μ : MvPolynomial (Fin 2) K, IsMaximalCurve K n d X μ := by
  classical
  rcases (isMaximalCurve_def L n d _ μL).mp hμL with
    ⟨hdn, hXL_ind, hXL_card, hμL_ne, hμL_deg, hμL_natCard⟩
  have hX_card : curveNodeBound n d ≤ X.card := by
    rwa [Finset.card_image_of_injective X (embedPoint_injective (L := L))] at hXL_card
  let Y := X.filter (fun A ↦ MvPolynomial.eval (embedPoint K L A) μL = 0)
  have hY_img : Y.image (embedPoint K L) =
      (X.image (embedPoint K L)).filter (fun B ↦ MvPolynomial.eval B μL = 0) := by
    ext B; simp only [Y, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨A, ⟨hAX, hAμ⟩, e⟩ ↦ ⟨⟨A, hAX, e⟩, e ▸ hAμ⟩,
      fun ⟨⟨A, hAX, e⟩, hBμ⟩ ↦ ⟨A, ⟨hAX, e.symm ▸ hBμ⟩, e⟩⟩
  have hYL_card : (Y.image (embedPoint K L)).card = curveNodeBound n d := by
    rw [hY_img, ← natCard_subtype_eq_card_filter]; exact hμL_natCard
  have hμL_YL : ∀ B ∈ Y.image (embedPoint K L), MvPolynomial.eval B μL = 0 := by
    rw [hY_img]; intro B hB; exact (Finset.mem_filter.mp hB).2
  let μL_sub : MvPolynomial.restrictTotalDegree (Fin 2) L d :=
    ⟨μL, (MvPolynomial.mem_restrictTotalDegree (Fin 2) d μL).mpr hμL_deg.le⟩
  have hμL_mem : μL_sub ∈ vanishingSubspace L d (Y.image (embedPoint K L)) :=
    (mem_vanishingSubspace_iff L).mpr hμL_YL
  have hμL_sub_ne : μL_sub ≠ 0 := fun h ↦ hμL_ne (congrArg Subtype.val h)
  have hdim_one : finrank L (vanishingSubspace L d (Y.image (embedPoint K L))) = 1 := by
    rw [finrank_eq_one_iff']
    refine ⟨⟨μL_sub, hμL_mem⟩, fun h ↦ hμL_sub_ne (congrArg Subtype.val h), fun w ↦ ?_⟩
    have hw_deg := (MvPolynomial.mem_restrictTotalDegree (Fin 2) d w.1.1).mp w.1.2
    have hdvd := (isIndependent_curve_iff_forall_dvd hdn hμL_ne hμL_deg hYL_card hμL_YL).mp
      (hXL_ind.subset (by rw [hY_img]; exact Finset.filter_subset _ _))
      w.1.1 (hw_deg.trans hdn) ((mem_vanishingSubspace_iff L).mp w.2)
    obtain ⟨c, hc⟩ := exists_C_mul_of_dvd_of_totalDegree_le hμL_ne hdvd (by omega)
    exact ⟨c, Subtype.ext (Subtype.ext (by simpa [MvPolynomial.smul_eq_C_mul] using hc.symm))⟩
  obtain ⟨μK, _, c, hc_ne, hmap_eq⟩ :=
    exists_mem_vanishingSubspace_mul_eq_of_finrank_eq_one hdim_one hμL_mem hμL_sub_ne
  have hμK_ne : μK.1 ≠ 0 := fun h0 ↦
    mul_ne_zero (MvPolynomial.C_ne_zero.mpr hc_ne) hμL_ne (by rw [← hmap_eq, h0, map_zero])
  have hμK_deg : μK.1.totalDegree = d := by
    have hle := (MvPolynomial.mem_restrictTotalDegree (Fin 2) d μK.1).mp μK.2
    have hmap_deg : (MvPolynomial.map (algebraMap K L) μK.1).totalDegree = d := by
      rw [hmap_eq, MvPolynomial.totalDegree_mul_of_isDomain
        (MvPolynomial.C_ne_zero.mpr hc_ne) hμL_ne, MvPolynomial.totalDegree_C, zero_add, hμL_deg]
    have hge : d ≤ μK.1.totalDegree :=
      hmap_deg.symm.trans_le (Finset.sup_mono (MvPolynomial.support_map_subset _ _))
    omega
  refine ⟨μK.1, (isMaximalCurve_def K n d X μK.1).mpr
    ⟨hdn, isIndependent_embedPoint_iff.mp hXL_ind, hX_card, hμK_ne, hμK_deg, ?_⟩⟩
  rw [natCard_subtype_eq_card_filter X (fun A ↦ MvPolynomial.eval A μK.1 = 0)]
  have hfilt : X.filter (fun A ↦ MvPolynomial.eval A μK.1 = 0) = Y := by
    ext A; simp only [Y, Finset.mem_filter]
    refine and_congr_right fun _ ↦ ⟨fun h0 ↦ (mul_eq_zero.mp (by
        have h1 : MvPolynomial.eval (embedPoint K L A) (MvPolynomial.C c * μL) = 0 := by
          rw [← hmap_eq, eval_map_embedPoint, h0, map_zero]
        simpa using h1)).resolve_left hc_ne,
      fun h0 ↦ FaithfulSMul.algebraMap_injective K L (by
        rw [map_zero, ← eval_map_embedPoint, hmap_eq, map_mul, h0, mul_zero])⟩
  rw [hfilt, ← Finset.card_image_of_injective Y (embedPoint_injective (L := L)), hYL_card]

/-! ### 4. Linearly Independent Curves Through an Additional Node -/

/-- Given `m` linearly independent polynomials of degree `≤ k` vanishing on `X` and an additional
node `A`, there exist `m - 1` linearly independent polynomials in their linear span that vanish on
`insert A X`. -/
theorem exists_linearIndependent_vanishing_insert {K : Type*} [Field K] [DecidableEq K]
    {k m : ℕ} {X : Finset (Fin 2 → K)}
    {v : Fin m → MvPolynomial.restrictTotalDegree (Fin 2) K k}
    (hv_ind : LinearIndependent K v) (hv_van : ∀ i, v i ∈ vanishingSubspace K k X)
    (A : Fin 2 → K) :
    ∃ w : Fin (m - 1) → MvPolynomial.restrictTotalDegree (Fin 2) K k,
      LinearIndependent K w ∧ (∀ j, w j ∈ Submodule.span K (Set.range v)) ∧
        (∀ j, w j ∈ vanishingSubspace K k (insert A X)) := by
  let V := Submodule.span K (Set.range v)
  let W := V ⊓ vanishingSubspace K k (insert A X)
  have hW_dim : m - 1 ≤ finrank K W := by
    have hV_dim : finrank K V = m := by rw [finrank_span_eq_card hv_ind, Fintype.card_fin]
    rw [← hV_dim]
    exact finrank_vanishingSubspace_insert_ge
      (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hv_van i)) A
  let b := Module.finBasis K W
  let f : Fin (m - 1) → Fin (finrank K W) := fun j ↦ ⟨j.1, by omega⟩
  refine ⟨fun j ↦ (b (f j) : MvPolynomial.restrictTotalDegree (Fin 2) K k),
    (b.linearIndependent.comp f fun _ _ h ↦ Fin.ext (Fin.mk.inj h)).map'
      W.subtype (Submodule.ker_subtype W),
    fun j ↦ (b (f j)).2.1, fun j ↦ (b (f j)).2.2⟩

/-! ### 5. Uniqueness of Curves Through `d(n, k - 1) + 2` Nodes -/

private lemma finrank_vanishingSubspace_le_one_of_isAlgClosed {L : Type*} [Field L] [IsAlgClosed L]
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {Y : Finset (Fin 2 → L)} (hY : IsIndependent L n Y)
    (hcard : Y.card = curveNodeBound n (k - 1) + 2) :
    finrank L (vanishingSubspace L k Y) ≤ 1 := by
  classical
  by_contra hgt
  let b := Module.finBasis L (vanishingSubspace L k Y)
  let σ (i) : MvPolynomial (Fin 2) L := (b i : MvPolynomial.restrictTotalDegree (Fin 2) L k).1
  let i₀ : Fin (finrank L (vanishingSubspace L k Y)) := ⟨0, by omega⟩
  let i₁ : Fin (finrank L (vanishingSubspace L k Y)) := ⟨1, by omega⟩
  have hσ₀_ne : σ i₀ ≠ 0 := fun h ↦ b.ne_zero i₀ (Subtype.ext (Subtype.ext h))
  have hσ_van : ∀ i, ∀ P ∈ Y, MvPolynomial.eval P (σ i) = 0 :=
    fun i ↦ (mem_vanishingSubspace_iff L).mp (b i).2
  have hσ_deg_le : ∀ i, (σ i).totalDegree ≤ k :=
    fun i ↦ (MvPolynomial.mem_restrictTotalDegree (Fin 2) k (σ i)).mp (b i).1.2
  obtain ⟨hσ₀_deg, hσ₀_sq⟩ := totalDegree_eq_and_squarefree_of_card_gt hk1 hkn hY (by omega)
    hσ₀_ne (hσ_deg_le i₀) (hσ_van i₀)
  obtain ⟨Z, hYZ, hσ₀Z, hZ_max⟩ :=
    exists_isMaximalCurve_superset hkn hσ₀_sq hσ₀_deg hY (hσ_van i₀)
  obtain ⟨hZ_ind, hZ_card⟩ := card_of_isMaximalCurve_on hZ_max hσ₀Z
  have hA_card : (Z \ Y).card = n - k := by
    have := curveNodeBound_eq_prev_add hk1 hkn
    rw [Finset.card_sdiff_of_subset hYZ, hZ_card, hcard]; omega
  choose l hl_line hl_eval hl_ndvd using fun a : Fin 2 → L ↦ exists_line_through_not_dvd a hσ₀_ne
  have hP_deg : (σ i₁ * ∏ a ∈ Z \ Y, l a).totalDegree ≤ n :=
    (MvPolynomial.totalDegree_mul _ _).trans (by
      have := hσ_deg_le i₁; have := totalDegree_prod_lines_le (Z \ Y) (fun a _ ↦ hl_line a); omega)
  have hPZ : ∀ z ∈ Z, MvPolynomial.eval z (σ i₁ * ∏ a ∈ Z \ Y, l a) = 0 := fun z hz ↦ by
    simp only [map_mul, map_prod]
    by_cases hzY : z ∈ Y
    · rw [hσ_van i₁ z hzY, zero_mul]
    · rw [Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hz, hzY⟩) (hl_eval z), mul_zero]
  have hdvd_σ₁ := dvd_of_dvd_mul_prod_lines (Z \ Y) (fun a _ ↦ hl_line a) (fun a _ ↦ hl_ndvd a)
    ((isIndependent_curve_iff_forall_dvd hkn hσ₀_ne hσ₀_deg hZ_card hσ₀Z).mp hZ_ind _ hP_deg hPZ)
  obtain ⟨c, hc⟩ := exists_C_mul_of_dvd_of_totalDegree_le hσ₀_ne hdvd_σ₁
    (by have := hσ_deg_le i₁; omega)
  exact ne_C_mul_of_finBasis b (by simp [i₀, i₁]) c hc

/-- If `X` is an `n`-independent node set of cardinality `d(n, k - 1) + 2` with `k ≤ n`, then the
space of degree-`≤ k` curves vanishing on `X` has dimension at most `1`. -/
theorem finrank_vanishingSubspace_le_one_of_card_eq {K : Type*} [Field K] {n k : ℕ}
    (hk : k ≤ n) {X : Finset (Fin 2 → K)} (hX : IsIndependent K n X)
    (hcard : X.card = curveNodeBound n (k - 1) + 2) :
    finrank K (vanishingSubspace K k X) ≤ 1 := by
  classical
  rcases eq_or_ne k 0 with rfl | hk0
  · obtain ⟨A, hA⟩ := Finset.card_pos.mp (by rw [hcard]; omega : 0 < X.card)
    have hbot : vanishingSubspace K 0 X = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro p hp
      let c : K := p.1.coeff 0
      have hpC : p.1 = MvPolynomial.C c := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
        (Nat.eq_zero_of_le_zero ((MvPolynomial.mem_restrictTotalDegree (Fin 2) 0 p.1).mp p.2))
      have hc0 : c = 0 := by simpa [hpC] using (mem_vanishingSubspace_iff K).mp hp A hA
      exact Subtype.ext (by simp [hpC, hc0])
    rw [hbot, finrank_bot]; exact Nat.zero_le 1
  · let L := AlgebraicClosure K
    rw [← finrank_vanishingSubspace_embedPoint (L := L)]
    exact finrank_vanishingSubspace_le_one_of_isAlgClosed (by omega) hk
      (isIndependent_embedPoint_iff.mpr hX)
      (by rw [Finset.card_image_of_injective X (embedPoint_injective (L := L)), hcard])

/-- Any two nonzero curves of degree at most `k ≤ n` passing through `d(n, k - 1) + 2`
`n`-independent nodes coincide up to a nonzero scalar factor. -/
theorem unique_curve_of_card_eq_curveNodeBound_add_two {K : Type*} [Field K] {n k : ℕ}
    (hk : k ≤ n) {X : Finset (Fin 2 → K)} (hX : IsIndependent K n X)
    (hcard : X.card = curveNodeBound n (k - 1) + 2)
    {p₁ p₂ : MvPolynomial (Fin 2) K}
    (hp₁_ne : p₁ ≠ 0) (hp₁_deg : p₁.totalDegree ≤ k)
    (hp₁_van : ∀ A ∈ X, MvPolynomial.eval A p₁ = 0)
    (hp₂_ne : p₂ ≠ 0) (hp₂_deg : p₂.totalDegree ≤ k)
    (hp₂_van : ∀ A ∈ X, MvPolynomial.eval A p₂ = 0) :
    ∃ c : K, c ≠ 0 ∧ p₂ = MvPolynomial.C c * p₁ := by
  let mkV (p : MvPolynomial (Fin 2) K) (hd : p.totalDegree ≤ k)
      (hv : ∀ A ∈ X, MvPolynomial.eval A p = 0) : vanishingSubspace K k X :=
    ⟨⟨p, (MvPolynomial.mem_restrictTotalDegree (Fin 2) k p).mpr hd⟩,
      (mem_vanishingSubspace_iff K).mpr hv⟩
  let v₁ := mkV p₁ hp₁_deg hp₁_van; let v₂ := mkV p₂ hp₂_deg hp₂_van
  have hv₁_ne : v₁ ≠ 0 := fun h ↦ hp₁_ne (congrArg (fun z ↦ z.1.1) h)
  have hle := finrank_vanishingSubspace_le_one_of_card_eq hk hX hcard
  have hne0 : finrank K (vanishingSubspace K k X) ≠ 0 := fun h0 ↦
    hv₁_ne (Subtype.ext ((Submodule.mem_bot K).mp ((Submodule.finrank_eq_zero.mp h0) ▸ v₁.2)))
  obtain ⟨u, _, hu_span⟩ := (finrank_eq_one_iff' (K := K)
    (V := vanishingSubspace K k X)).mp (by omega)
  obtain ⟨a, ha⟩ := hu_span v₁; obtain ⟨b, hb⟩ := hu_span v₂
  have ha_ne : a ≠ 0 := by rintro rfl; rw [zero_smul] at ha; exact hv₁_ne ha.symm
  have hpoly : p₂ = MvPolynomial.C (b * a⁻¹) * p₁ := by
    have hrel : (b * a⁻¹) • v₁ = v₂ := by
      rw [← hb, ← ha, smul_smul, mul_assoc, inv_mul_cancel₀ ha_ne, mul_one]
    simpa [v₁, v₂, mkV, MvPolynomial.smul_eq_C_mul] using
      (congrArg (fun z : vanishingSubspace K k X ↦ z.1.1) hrel).symm
  exact ⟨b * a⁻¹, fun hc ↦ hp₂_ne (by rw [hpoly, hc, map_zero, zero_mul]), hpoly⟩

/-! ### 6. Dimension Bound and Maximal-Curve Characterization for `d(n, k - 1) + 1` Nodes -/

/-- If `X` is an `n`-independent node set of cardinality `d(n, k - 1) + 1` with `1 ≤ k` and
`k + 1 ≤ n`, then the space of degree-`≤ k` curves vanishing on `X` has dimension at most `2`. -/
theorem finrank_vanishingSubspace_le_two_of_card_eq {K : Type*} [Field K] {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n) {X : Finset (Fin 2 → K)} (hX : IsIndependent K n X)
    (hcard : X.card = curveNodeBound n (k - 1) + 1) :
    finrank K (vanishingSubspace K k X) ≤ 2 := by
  classical
  let L := AlgebraicClosure K
  rw [← finrank_vanishingSubspace_embedPoint (L := L)]
  let Y := X.image (embedPoint K L); change finrank L (vanishingSubspace L k Y) ≤ 2
  have hY : IsIndependent L n Y := isIndependent_embedPoint_iff.mpr hX
  have hY_card : Y.card = curveNodeBound n (k - 1) + 1 := by
    rw [Finset.card_image_of_injective X (embedPoint_injective (L := L)), hcard]
  have hne_bot : vanishingSubspace L n Y ≠ ⊥ := fun hbot ↦ by
    have hdim1 : planePolyDim 1 = 3 := by decide
    have := planePolyDim_strictMono.monotone (by omega : 1 ≤ n - (k - 1))
    have := planePolyDim_strictMono.monotone (Nat.sub_le n (k - 1))
    have hpos : 0 < finrank L (vanishingSubspace L n Y) := by
      rw [hY.finrank_vanishingSubspace, hY_card, curveNodeBound_def]; omega
    rw [hbot, finrank_bot] at hpos; exact Nat.lt_irrefl 0 hpos
  obtain ⟨p, hp_mem, hp_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  obtain ⟨B, hBp⟩ : ∃ B : Fin 2 → L, MvPolynomial.eval B p.1 ≠ 0 := by
    by_contra hall; push Not at hall
    exact hp_ne (Subtype.ext (MvPolynomial.funext fun B ↦ by simp [hall B]))
  obtain ⟨hBY, hBY_ind⟩ := isIndependent_insert_of_vanish hY p.2
    ((mem_vanishingSubspace_iff L).mp hp_mem) hBp
  have := finrank_vanishingSubspace_le_one_of_card_eq (k := k) (by omega) hBY_ind
    (by rw [Finset.card_insert_of_notMem hBY, hY_card])
  have := finrank_vanishingSubspace_insert_ge (le_refl (vanishingSubspace L k Y)) B
  have : finrank L ↥(vanishingSubspace L k Y ⊓ vanishingSubspace L k (insert B Y)) ≤
      finrank L (vanishingSubspace L k (insert B Y)) := Submodule.finrank_mono inf_le_right
  omega

private lemma lineThrough_dvd_of_two_curves {L : Type*} [Field L] [Infinite L] [DecidableEq L]
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n) {X S : Finset (Fin 2 → L)}
    (hcard : X.card = curveNodeBound n (k - 1) + 1) (hdisjS : Disjoint X S)
    (hS_card : S.card = n - k + 1) (hXS_ind : IsIndependent L n (X ∪ S))
    {σ σ₂ : MvPolynomial (Fin 2) L} (hσ_ne : σ ≠ 0) (hσ_deg : σ.totalDegree = k)
    (hσ₂_deg : σ₂.totalDegree ≤ k) (hσX : ∀ x ∈ X, MvPolynomial.eval x σ = 0)
    (hσS : ∀ x ∈ S, MvPolynomial.eval x σ = 0) (hσ₂X : ∀ x ∈ X, MvPolynomial.eval x σ₂ = 0)
    (hnot_mul : ∀ c : L, σ₂ ≠ MvPolynomial.C c * σ)
    {P Q : Fin 2 → L} (hPS : P ∈ S) (hQS : Q ∈ S) (hPQ : P ≠ Q) :
    lineThrough P Q ∣ σ := by
  let l := lineThrough P Q
  have hl : IsLine L l := isLine_lineThrough hPQ
  let R := (S.erase P).erase Q
  have hR_card : R.card = n - k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hPQ.symm, hQS⟩),
      Finset.card_erase_of_mem hPS, hS_card]; omega
  choose la hla_line hla_eval hla_ndvd using
    fun a : Fin 2 → L ↦ exists_line_through_not_dvd a hσ_ne
  have hF_deg : ((σ₂ * l) * ∏ a ∈ R, la a).totalDegree ≤ n := by
    have hl_deg : l.totalDegree = 1 := (isLine_def L l).mp hl
    have h1 := (MvPolynomial.totalDegree_mul σ₂ l).trans (by omega : _ ≤ k + 1)
    have h2 := totalDegree_prod_lines_le R (fun a _ ↦ hla_line a)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  have hFXS : ∀ x ∈ X ∪ S, MvPolynomial.eval x ((σ₂ * l) * ∏ a ∈ R, la a) = 0 := fun x hx ↦ by
    simp only [map_mul, map_prod]
    rcases Finset.mem_union.mp hx with hxX | hxS
    · rw [hσ₂X x hxX, zero_mul, zero_mul]
    · by_cases hxP : x = P
      · subst hxP; rw [eval_lineThrough_left, mul_zero, zero_mul]
      · by_cases hxQ : x = Q
        · subst hxQ; rw [eval_lineThrough_right, mul_zero, zero_mul]
        · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hxQ, Finset.mem_erase.mpr ⟨hxP, hxS⟩⟩)
            (hla_eval x), mul_zero]
  have hXS_card : (X ∪ S).card = curveNodeBound n k := by
    have := curveNodeBound_eq_prev_add hk1 (by omega : k ≤ n)
    rw [Finset.card_union_of_disjoint hdisjS, hcard, hS_card]; omega
  have hdvd_mul := dvd_of_dvd_mul_prod_lines R (fun a _ ↦ hla_line a) (fun a _ ↦ hla_ndvd a)
    ((isIndependent_curve_iff_forall_dvd (by omega) hσ_ne hσ_deg hXS_card
      (fun x hx ↦ (Finset.mem_union.mp hx).elim (hσX x) (hσS x))).mp hXS_ind _ hF_deg hFXS)
  by_contra hl_ndvd
  have hdvd_σ₂ := dvd_of_dvd_mul_prod_lines ({()} : Finset Unit) (l := fun _ ↦ l)
    (fun _ _ ↦ hl) (fun _ _ ↦ hl_ndvd) (by simpa using hdvd_mul)
  obtain ⟨c, hc⟩ := exists_C_mul_of_dvd_of_totalDegree_le hσ_ne hdvd_σ₂ (by omega)
  exact hnot_mul c hc

private lemma exists_isMaximalCurve_of_finrank_eq_two_algClosed {L : Type*} [Field L]
    [IsAlgClosed L] {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n) {X : Finset (Fin 2 → L)}
    (hX : IsIndependent L n X) (hcard : X.card = curveNodeBound n (k - 1) + 1)
    (hdim : finrank L (vanishingSubspace L k X) = 2) :
    ∃ μ : MvPolynomial (Fin 2) L, IsMaximalCurve L n (k - 1) X μ := by
  classical
  let b := Module.finBasis L (vanishingSubspace L k X)
  let σ : MvPolynomial (Fin 2) L := (b ⟨0, by omega⟩ : MvPolynomial.restrictTotalDegree _ L k).1
  let σ₂ : MvPolynomial (Fin 2) L := (b ⟨1, by omega⟩ : MvPolynomial.restrictTotalDegree _ L k).1
  have hσ_ne : σ ≠ 0 := fun h ↦ b.ne_zero ⟨0, by omega⟩ (Subtype.ext (Subtype.ext h))
  have hσX := (mem_vanishingSubspace_iff L).mp (b ⟨0, by omega⟩).2
  have hσ₂X := (mem_vanishingSubspace_iff L).mp (b ⟨1, by omega⟩).2
  have hσ₂_deg := (MvPolynomial.mem_restrictTotalDegree (Fin 2) k σ₂).mp (b ⟨1, by omega⟩).1.2
  have hnot_mul : ∀ c : L, σ₂ ≠ MvPolynomial.C c * σ :=
    ne_C_mul_of_finBasis b (by simp : (⟨0, by omega⟩ : Fin _) ≠ ⟨1, by omega⟩)
  obtain ⟨hσ_deg, hσ_sq⟩ := totalDegree_eq_and_squarefree_of_card_gt (by omega) (by omega)
    hX (by omega) hσ_ne
    ((MvPolynomial.mem_restrictTotalDegree (Fin 2) k σ).mp (b ⟨0, by omega⟩).1.2) hσX
  obtain ⟨Y, hXY, hσY, hY_max⟩ := exists_isMaximalCurve_superset (by omega) hσ_sq hσ_deg hX hσX
  obtain ⟨hY_ind, hY_card⟩ := card_of_isMaximalCurve_on hY_max hσY
  have hY_eq : X ∪ (Y \ X) = Y := Finset.union_sdiff_of_subset hXY
  obtain ⟨A, hdisj, hA_card_eq, hXA_ind, hσA, hA_uniq⟩ :=
    exists_replace_subset_unique_irreducible_factor Finset.disjoint_sdiff (hY_eq.symm ▸ hY_ind)
      (by omega) (hY_eq.symm ▸ hσY)
  have hA_card : A.card = n - k + 1 := by
    have := curveNodeBound_eq_prev_add (n := n) (k := k) (by omega) (by omega)
    rw [hA_card_eq, Finset.card_sdiff_of_subset hXY, hY_card, hcard]; omega
  obtain ⟨A₀, hA₀, A₁, hA₁, hA₀A₁⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  let l₀₁ := lineThrough A₀ A₁; have hl₀₁ : IsLine L l₀₁ := isLine_lineThrough hA₀A₁
  obtain ⟨q, hσ_eq⟩ : l₀₁ ∣ σ := lineThrough_dvd_of_two_curves (by omega) hkn hcard hdisj hA_card
    hXA_ind hσ_ne hσ_deg hσ₂_deg hσX hσA hσ₂X hnot_mul hA₀ hA₁ hA₀A₁
  have hq_ne : q ≠ 0 := right_ne_zero_of_mul (hσ_eq ▸ hσ_ne)
  have hq_deg : q.totalDegree = k - 1 := by
    have hmul := MvPolynomial.totalDegree_mul_of_isDomain hl₀₁.ne_zero hq_ne
    have hl_deg : l₀₁.totalDegree = 1 := (isLine_def L l₀₁).mp hl₀₁
    rw [← hσ_eq, hσ_deg, hl_deg] at hmul; omega
  have hq_sq : Squarefree q := (hσ_eq ▸ hσ_sq).of_mul_right
  have hl₀₁_ndvd_q : ¬ l₀₁ ∣ q := fun ⟨c, hc⟩ ↦
    (isLine_irreducible hl₀₁).not_isUnit (hσ_sq l₀₁ ⟨c, by rw [hσ_eq, hc, mul_assoc]⟩)
  have hAl₀₁ : ∀ a ∈ A, MvPolynomial.eval a l₀₁ = 0 := fun a ha ↦ by
    by_contra ha_ne
    have hA₀a : A₀ ≠ a := by rintro rfl; exact ha_ne (eval_lineThrough_left A₀ A₁)
    obtain ⟨u, hu⟩ := (hA_uniq A₀ hA₀).dvd_of_irreducible
      (isLine_irreducible (isLine_lineThrough hA₀a))
      (lineThrough_dvd_of_two_curves (by omega) hkn hcard hdisj hA_card hXA_ind hσ_ne hσ_deg
        hσ₂_deg hσX hσA hσ₂X hnot_mul hA₀ ha hA₀a)
      (eval_lineThrough_left A₀ a) (isLine_irreducible hl₀₁) ⟨q, hσ_eq⟩
      (eval_lineThrough_left A₀ A₁)
    exact ha_ne (by rw [hu, map_mul, eval_lineThrough_right, zero_mul])
  let Xq := X.filter (fun P ↦ MvPolynomial.eval P q = 0)
  let Z := X.filter (fun P ↦ ¬ MvPolynomial.eval P q = 0)
  have hsum_card : Xq.card + Z.card = curveNodeBound n (k - 1) + 1 := by
    rw [Finset.card_filter_add_card_filter_not, hcard]
  have hXq_le : Xq.card ≤ curveNodeBound n (k - 1) := card_subset_curve_le (by omega) hq_ne hq_deg
    (hX.subset (Finset.filter_subset _ _)) (fun P hP ↦ (Finset.mem_filter.mp hP).2)
  have hZl₀₁ : ∀ x ∈ Z, MvPolynomial.eval x l₀₁ = 0 := fun x hx ↦ by
    obtain ⟨hxX, hxq⟩ := Finset.mem_filter.mp hx
    exact (mul_eq_zero.mp (by rw [← map_mul, ← hσ_eq, hσX x hxX])).resolve_right hxq
  by_cases hZ1 : Z.card = 1
  · refine ⟨q, (isMaximalCurve_def L n (k - 1) X q).mpr ⟨by omega, hX, by omega, hq_ne, hq_deg, ?_⟩⟩
    rw [natCard_subtype_eq_card_filter X (fun P ↦ MvPolynomial.eval P q = 0)]
    change Xq.card = curveNodeBound n (k - 1); omega
  · exfalso; have hZ2 : 2 ≤ Z.card := by omega
    obtain ⟨p, hp⟩ := hXA_ind A₀ (Finset.mem_union_right X hA₀)
    have hq_ndvd_p : ¬ q ∣ p := by
      rintro ⟨r, hr⟩
      have hr_ne : r ≠ 0 := by rintro rfl; simpa [hr] using hp.2.2.1
      have hr_deg : r.totalDegree ≤ n - k + 1 := by
        have hp_deg := (MvPolynomial.mem_restrictTotalDegree (Fin 2) n p).mp hp.2.1
        have hmul := MvPolynomial.totalDegree_mul_of_isDomain hq_ne hr_ne
        rw [← hr, hq_deg] at hmul; omega
      have hdisjT : Disjoint Z (A.erase A₀) :=
        hdisj.mono (Finset.filter_subset _ _) (Finset.erase_subset A₀ A)
      have hT_card : (n - k + 1) + 1 ≤ (Z ∪ A.erase A₀).card := by
        rw [Finset.card_union_of_disjoint hdisjT, Finset.card_erase_of_mem hA₀, hA_card]; omega
      have hTr : ∀ x ∈ Z ∪ A.erase A₀, MvPolynomial.eval x r = 0 := fun x hx ↦ by
        rcases Finset.mem_union.mp hx with hxZ | hxA
        · obtain ⟨hxX, hxq⟩ := Finset.mem_filter.mp hxZ
          have hpx := hp.2.2.2 x (Finset.mem_union_left A hxX)
            (fun h ↦ Finset.disjoint_left.mp hdisj hxX (h ▸ hA₀))
          rw [hr, map_mul, mul_eq_zero] at hpx; exact hpx.resolve_left hxq
        · have hxA' := Finset.mem_of_mem_erase hxA
          have hpx := hp.2.2.2 x (Finset.mem_union_right X hxA') (Finset.mem_erase.mp hxA).1
          rw [hr, map_mul, mul_eq_zero] at hpx
          exact hpx.resolve_left (HasUniqueIrreducibleFactor.eval_ne_zero_of_mul_squarefree
            (hσ_eq ▸ hσ_sq) hl₀₁ (hσ_eq ▸ hA_uniq x hxA') (hAl₀₁ x hxA'))
      obtain ⟨s, hs⟩ := dvd_of_eval_eq_zero_on_line hl₀₁ hr_deg hT_card
        (fun x hx ↦ (Finset.mem_union.mp hx).elim (hZl₀₁ x)
          (fun hxA ↦ hAl₀₁ x (Finset.mem_of_mem_erase hxA))) hTr
      simpa [hr, hs, l₀₁, eval_lineThrough_left] using hp.2.2.1
    obtain ⟨w, hw_mem, hw_ndvd_p⟩ := exists_factor_not_dvd_of_squarefree hq_sq hq_ne hq_ndvd_p
    have hw_irr := UniqueFactorizationMonoid.irreducible_of_factor w hw_mem
    have hw_dvd_q := UniqueFactorizationMonoid.dvd_of_mem_factors hw_mem
    have hw_ndvd_l₀₁ : ¬ w ∣ l₀₁ := fun hdvd ↦ hl₀₁_ndvd_q
      (((UniqueFactorizationMonoid.irreducible_iff_prime.mp hw_irr).associated_of_dvd
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp (isLine_irreducible hl₀₁))
        hdvd).symm.dvd.trans hw_dvd_q)
    obtain ⟨A₀', hwA₀', hGA₀'⟩ := exists_eval_eq_zero_forall_ne_zero_of_irreducible hw_irr
      ({p, l₀₁} : Finset (MvPolynomial (Fin 2) L)) (fun g hg ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hg
        exact hg.elim (fun e ↦ e ▸ hw_ndvd_p) (fun e ↦ e ▸ hw_ndvd_l₀₁))
    have hlA₀' : MvPolynomial.eval A₀' l₀₁ ≠ 0 :=
      hGA₀' l₀₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self l₀₁))
    obtain ⟨hA₀'_not, hXA'_ind⟩ := isIndependent_replace_of_eval_ne_zero hXA_ind hp
      (hGA₀' p (Finset.mem_insert_self p _))
    rw [Finset.erase_union_distrib,
      Finset.erase_eq_of_notMem (Finset.disjoint_right.mp hdisj hA₀)] at hA₀'_not hXA'_ind
    have hA'_card : (insert A₀' (A.erase A₀)).card = n - k + 1 := by
      rw [Finset.card_insert_of_notMem (fun h ↦ hA₀'_not (Finset.mem_union_right _ h)),
        Finset.card_erase_of_mem hA₀, hA_card]; omega
    have hσA' : ∀ P ∈ insert A₀' (A.erase A₀), MvPolynomial.eval P σ = 0 := fun P hP ↦
      (Finset.mem_insert.mp hP).elim
        (fun e ↦ by obtain ⟨c, hc⟩ := dvd_mul_of_dvd_right hw_dvd_q l₀₁
                    rw [e, hσ_eq, hc, map_mul, hwA₀', zero_mul])
        (fun hPA ↦ hσA P (Finset.mem_of_mem_erase hPA))
    have hA₀'A₁ : A₀' ≠ A₁ := fun h ↦ hlA₀' (h ▸ eval_lineThrough_right A₀ A₁)
    have hl'_dvd := lineThrough_dvd_of_two_curves (by omega) hkn hcard
      (Finset.disjoint_insert_right.mpr
        ⟨fun h ↦ hA₀'_not (Finset.mem_union_left _ h), hdisj.mono_right (Finset.erase_subset A₀ A)⟩)
      hA'_card (by rwa [Finset.union_insert]) hσ_ne hσ_deg hσ₂_deg hσX hσA' hσ₂X hnot_mul
      (Finset.mem_insert_self A₀' _)
      (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hA₀A₁.symm, hA₁⟩)) hA₀'A₁
    obtain ⟨v, hv⟩ := (hA_uniq A₁ hA₁).dvd_of_irreducible
      (isLine_irreducible (isLine_lineThrough hA₀'A₁)) hl'_dvd (eval_lineThrough_right A₀' A₁)
      (isLine_irreducible hl₀₁) ⟨q, hσ_eq⟩ (eval_lineThrough_right A₀ A₁)
    exact hlA₀' (by rw [hv, map_mul, eval_lineThrough_left, zero_mul])

/-- For an `n`-independent node set `X` of cardinality `d(n, k - 1) + 1` with `1 ≤ k` and
`k + 1 ≤ n`, the degree-`≤ k` vanishing subspace has dimension `2` if and only if `X` admits a
maximal curve of degree `k - 1`. -/
theorem finrank_vanishingSubspace_eq_two_iff_exists_isMaximalCurve {K : Type*} [Field K]
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n) {X : Finset (Fin 2 → K)}
    (hX : IsIndependent K n X) (hcard : X.card = curveNodeBound n (k - 1) + 1) :
    finrank K (vanishingSubspace K k X) = 2 ↔
      ∃ μ : MvPolynomial (Fin 2) K, IsMaximalCurve K n (k - 1) X μ := by
  classical
  constructor
  · intro hdim
    rcases eq_or_ne k 1 with rfl | hk1'
    · refine ⟨1, (isMaximalCurve_def K n 0 X 1).mpr
        ⟨Nat.zero_le n, hX, by simp, one_ne_zero, MvPolynomial.totalDegree_one, ?_⟩⟩
      rw [natCard_subtype_eq_card_filter X (fun P ↦ MvPolynomial.eval P (1 : MvPolynomial _ K) = 0)]
      simp
    · let L := AlgebraicClosure K
      obtain ⟨μL, hμL⟩ := exists_isMaximalCurve_of_finrank_eq_two_algClosed (L := L) (by omega) hkn
        (isIndependent_embedPoint_iff.mpr hX)
        (by rw [Finset.card_image_of_injective X (embedPoint_injective (L := L)), hcard])
        (by rw [finrank_vanishingSubspace_embedPoint, hdim])
      exact exists_isMaximalCurve_descent hμL
  · rintro ⟨μ, hμ⟩
    rcases (isMaximalCurve_def K n (k - 1) X μ).mp hμ with ⟨_, _, _, hμ_ne, hμ_deg, hμ_natCard⟩
    let Y := X.filter (fun P ↦ MvPolynomial.eval P μ = 0)
    have hY_card : Y.card = curveNodeBound n (k - 1) := by
      rw [← natCard_subtype_eq_card_filter X (fun P ↦ MvPolynomial.eval P μ = 0)]; exact hμ_natCard
    obtain ⟨A, hZ_eq⟩ := Finset.card_eq_one.mp (by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hcard, hY_card]; omega :
      (X \ Y).card = 1)
    have hX_or : ∀ P ∈ X, P = A ∨ MvPolynomial.eval P μ = 0 := fun P hPX ↦ by
      by_cases hPμ : MvPolynomial.eval P μ = 0
      · exact Or.inr hPμ
      · left; exact Finset.mem_singleton.mp (hZ_eq ▸ Finset.mem_sdiff.mpr
          ⟨hPX, fun h ↦ hPμ (Finset.mem_filter.mp h).2⟩)
    let φ : vanishingSubspace K 1 {A} →ₗ[K] vanishingSubspace K k X :=
      { toFun := fun r ↦
          ⟨⟨μ * r.1.1, (MvPolynomial.mem_restrictTotalDegree (Fin 2) k _).mpr <|
              (MvPolynomial.totalDegree_mul _ _).trans <| by
                have := (MvPolynomial.mem_restrictTotalDegree (Fin 2) 1 r.1.1).mp r.1.2; omega⟩,
            (mem_vanishingSubspace_iff K).mpr fun P hPX ↦ by
              simp only [map_mul, mul_eq_zero]
              rcases hX_or P hPX with rfl | hPμ
              · exact Or.inr ((mem_vanishingSubspace_iff K).mp r.2 P (Finset.mem_singleton_self P))
              · exact Or.inl hPμ⟩
        map_add' := fun r s ↦ Subtype.ext (Subtype.ext (mul_add μ r.1.1 s.1.1))
        map_smul' := fun c r ↦ Subtype.ext (Subtype.ext (by
          change μ * (c • r.1.1) = c • (μ * r.1.1); simp [MvPolynomial.smul_eq_C_mul]; ring)) }
    have hφ_inj : Function.Injective φ := fun r s h ↦ Subtype.ext (Subtype.ext
      (mul_left_cancel₀ hμ_ne (congrArg (fun z : vanishingSubspace K k X ↦ z.1.1) h)))
    have hA_ind : IsIndependent K 1 ({A} : Finset (Fin 2 → K)) := fun B hB ↦ by
      rcases Finset.mem_singleton.mp hB with rfl
      exact ⟨1, hB, (MvPolynomial.mem_restrictTotalDegree (Fin 2) 1 1).mpr (by simp),
        by simp, fun C hC hCB ↦ absurd (Finset.mem_singleton.mp hC) hCB⟩
    have hdimA : finrank K (vanishingSubspace K 1 {A}) = 2 := by
      rw [hA_ind.finrank_vanishingSubspace, Finset.card_singleton]; decide
    have := LinearMap.finrank_le_finrank_of_injective hφ_inj
    have := finrank_vanishingSubspace_le_two_of_card_eq hk1 hkn hX hcard
    omega

/-- For an `n`-independent node set `X` of cardinality `d(n, k - 1) + 1` with `1 ≤ k` and
`k + 1 ≤ n`, two non-proportional curves of exact degree `k` pass through `X` if and only if `X`
admits a maximal curve of degree `k - 1`. -/
theorem exists_two_curves_iff_exists_isMaximalCurve {K : Type*} [Field K] {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n) {X : Finset (Fin 2 → K)} (hX : IsIndependent K n X)
    (hcard : X.card = curveNodeBound n (k - 1) + 1) :
    (∃ p₁ p₂ : MvPolynomial (Fin 2) K,
      p₁ ≠ 0 ∧ p₂ ≠ 0 ∧ p₁.totalDegree = k ∧ p₂.totalDegree = k ∧
      (∀ A ∈ X, MvPolynomial.eval A p₁ = 0) ∧ (∀ A ∈ X, MvPolynomial.eval A p₂ = 0) ∧
      ∀ c : K, p₂ ≠ MvPolynomial.C c * p₁) ↔
      ∃ μ : MvPolynomial (Fin 2) K, IsMaximalCurve K n (k - 1) X μ := by
  rw [← finrank_vanishingSubspace_eq_two_iff_exists_isMaximalCurve hk1 hkn hX hcard]
  constructor
  · rintro ⟨p₁, p₂, hp₁_ne, _, hp₁_deg, hp₂_deg, hp₁_van, hp₂_van, hnot_mul⟩
    let mkV (p : MvPolynomial (Fin 2) K) (hd : p.totalDegree ≤ k)
        (hv : ∀ A ∈ X, MvPolynomial.eval A p = 0) : vanishingSubspace K k X :=
      ⟨⟨p, (MvPolynomial.mem_restrictTotalDegree (Fin 2) k p).mpr hd⟩,
        (mem_vanishingSubspace_iff K).mpr hv⟩
    have hv_ind : LinearIndependent K ![mkV p₂ hp₂_deg.le hp₂_van, mkV p₁ hp₁_deg.le hp₁_van] :=
      linearIndependent_fin2.mpr ⟨fun h ↦ hp₁_ne (congrArg (fun z ↦ z.1.1) h), fun c h ↦ hnot_mul c
        (by simpa [mkV, MvPolynomial.smul_eq_C_mul] using
          (congrArg (fun z : vanishingSubspace K k X ↦ z.1.1) h).symm)⟩
    have : 2 ≤ finrank K (vanishingSubspace K k X) := by simpa using hv_ind.fintype_card_le_finrank
    have := finrank_vanishingSubspace_le_two_of_card_eq hk1 hkn hX hcard
    omega
  · intro hdim
    let b := Module.finBasis K (vanishingSubspace K k X)
    let p (i) : MvPolynomial (Fin 2) K := (b i : MvPolynomial.restrictTotalDegree (Fin 2) K k).1
    have hp_ne : ∀ i, p i ≠ 0 := fun i h ↦ b.ne_zero i (Subtype.ext (Subtype.ext h))
    have hp_van : ∀ i, ∀ A ∈ X, MvPolynomial.eval A (p i) = 0 :=
      fun i ↦ (mem_vanishingSubspace_iff K).mp (b i).2
    have hp_deg : ∀ i, (p i).totalDegree = k := fun i ↦
      (totalDegree_eq_and_squarefree_of_card_gt hk1 (by omega) hX (by omega) (hp_ne i)
        ((MvPolynomial.mem_restrictTotalDegree (Fin 2) k (p i)).mp (b i).1.2) (hp_van i)).1
    exact ⟨p ⟨0, by omega⟩, p ⟨1, by omega⟩, hp_ne _, hp_ne _, hp_deg _, hp_deg _, hp_van _,
      hp_van _, ne_C_mul_of_finBasis b (by simp)⟩

end Papers.arxiv_1903_10874
