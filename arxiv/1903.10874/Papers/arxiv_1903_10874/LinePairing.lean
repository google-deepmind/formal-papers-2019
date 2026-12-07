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
public import Papers.arxiv_1903_10874.MetricPerturbation

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.Algebra.MvPolynomial.Units

/-!
# Node Replacement and Cross-Line Pairing for `n`-Independent Sets

Formalization of the node-replacement lemma (Lemma 3.4) and combinatorial cross-line pairing lemma
(Lemma 3.6) from Section 3 of Hakopian and Kloyan, *On the dimension of spaces of algebraic curves
passing through $n$-independent nodes* (`arXiv:1903.10874v4`), together with the combined
factor-replacement and non-factor secant-pairing forms used in the proof of the main theorem. All
proofs run under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1903_10874.node_replacement`: replacing a node `A ∈ X` by `A'` whenever an
  `n`-fundamental polynomial of `A` does not vanish at `A'` (Lemma 3.4).
* `Papers.arxiv_1903_10874.node_replacement_single_component`: moving a node on a positive-degree
  curve `σ` onto a unique irreducible factor of `σ` while preserving `n`-independence
  (Lemma 3.4(i)).
* `Papers.arxiv_1903_10874.node_replacement_onto_curve`: moving a node onto a squarefree curve `q`
  that does not divide a chosen `n`-fundamental polynomial (Lemma 3.4(ii)).
* `Papers.arxiv_1903_10874.exists_not_dvd_forall_eval_zero_of_not_squarefree`: counterexample
  witnessing the necessity of `Squarefree q` in Lemma 3.4(ii).
* `Papers.arxiv_1903_10874.exists_replace_on_factor_unique_irreducible_factor`: combined node
  replacement onto a factor `q` of a squarefree curve `σ = l * q`, avoiding `l` and landing on a
  unique irreducible component of `σ`.
* `Papers.arxiv_1903_10874.exists_cross_color_pairing_iff`: combinatorial characterization of
  when a `2m`-element colored set admits a pairing into `m` bichromatic pairs.
* `Papers.arxiv_1903_10874.exists_line_pairing_iff`: pairing `2m` nodes distributed without
  intersections across a finite family of lines so that no pair lies on a common line (Lemma 3.6).
* `Papers.arxiv_1903_10874.exists_nonfactor_line_pairing`: pairing `2m` single-component nodes on
  a curve `σ` so that no pair's joining line divides `σ`.

## Source correspondence

* `main.tex` (`arXiv:1903.10874v4`), Section 3: Lemma 3.4 (main statement and parts (i), (ii)) and
  Lemma 3.6.
-/

public section

namespace Papers.arxiv_1903_10874

open PaperLib.PlaneInterpolation

section NodeReplacement

private lemma multiset_prod_dvd_of_squarefree {R : Type*} [CommMonoidWithZero R]
    [DecompositionMonoid R] {m : Multiset R} {p : R}
    (hsq : Squarefree m.prod) (hdvd : ∀ w ∈ m, w ∣ p) : m.prod ∣ p := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons] at hsq ⊢
    exact (IsRelPrime.of_squarefree_mul hsq).mul_dvd
      (hdvd a (Multiset.mem_cons_self a s))
      (ih hsq.of_mul_right fun w hw ↦ hdvd w (Multiset.mem_cons_of_mem hw))

private lemma exists_factor_not_dvd_of_squarefree {R : Type*} [CommMonoidWithZero R]
    [UniqueFactorizationMonoid R] {q p : R} (hq_sq : Squarefree q) (hq_ne : q ≠ 0)
    (hndvd : ¬ q ∣ p) :
    ∃ w ∈ UniqueFactorizationMonoid.factors q, ¬ w ∣ p := by
  by_contra h_all
  push Not at h_all
  have hprod_sq : Squarefree (UniqueFactorizationMonoid.factors q).prod :=
    (UniqueFactorizationMonoid.factors_prod hq_ne).squarefree_iff.mpr hq_sq
  exact hndvd ((UniqueFactorizationMonoid.factors_prod hq_ne).dvd'.trans
    (multiset_prod_dvd_of_squarefree hprod_sq h_all))

private lemma isLine_irreducible {K : Type*} [Field K] {l : MvPolynomial (Fin 2) K}
    (hl : IsLine K l) : Irreducible l := by
  have hl_ne : l ≠ 0 := hl.ne_zero
  have hl_deg : l.totalDegree = 1 := (isLine_def K l).mp hl
  refine ⟨?_, fun a b hab ↦ ?_⟩
  · intro hu
    have h0 := (MvPolynomial.isUnit_iff_totalDegree_eq_zero hl_ne).mp hu
    omega
  · have ha_ne : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hl_ne)
    have hb_ne : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hl_ne)
    have hdeg := MvPolynomial.totalDegree_mul_of_isDomain ha_ne hb_ne
    rw [← hab, hl_deg] at hdeg
    have hcases : a.totalDegree = 0 ∨ b.totalDegree = 0 := by omega
    rcases hcases with ha0 | hb0
    · exact Or.inl ((MvPolynomial.isUnit_iff_totalDegree_eq_zero ha_ne).mpr ha0)
    · exact Or.inr ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hb_ne).mpr hb0)

private lemma isLine_of_associated {K : Type*} [Field K] {l g : MvPolynomial (Fin 2) K}
    (hl : IsLine K l) (hlg : Associated l g) : IsLine K g := by
  obtain ⟨u, rfl⟩ := hlg
  have hl_ne : l ≠ 0 := hl.ne_zero
  have hu_ne : (u : MvPolynomial (Fin 2) K) ≠ 0 := u.isUnit.ne_zero
  have hu_deg : (u : MvPolynomial (Fin 2) K).totalDegree = 0 :=
    (MvPolynomial.isUnit_iff_totalDegree_eq_zero hu_ne).mp u.isUnit
  have hmul := MvPolynomial.totalDegree_mul_of_isDomain hl_ne hu_ne
  rw [isLine_def, hmul, (isLine_def K l).mp hl, hu_deg]

/-- **Node replacement**: if `X` is `n`-independent and `p` is an `n`-fundamental polynomial for
`A ∈ X` with `p(A') ≠ 0`, then `A' ∉ X.erase A` and `insert A' (X.erase A)` is `n`-independent. -/
theorem node_replacement {K : Type*} [Field K] [DecidableEq K] {n : ℕ}
    {X : Finset (Fin 2 → K)} (hX : IsIndependent K n X) {A A' : Fin 2 → K}
    {p : MvPolynomial (Fin 2) K} (hp : IsFundamentalPoly K n X A p)
    (hpA' : MvPolynomial.eval A' p ≠ 0) :
    A' ∉ X.erase A ∧ IsIndependent K n (insert A' (X.erase A)) :=
  isIndependent_replace_of_eval_ne_zero hX hp hpA'

/-- **Single-component node replacement**: over an algebraically closed field `K`, a node `A ∈ X`
lying on a positive-degree curve `σ` can be replaced by a node `A'` on `{σ = 0}` belonging to a
unique irreducible factor of `σ` (up to associates) while preserving `n`-independence. -/
theorem node_replacement_single_component {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
    {n : ℕ} {X : Finset (Fin 2 → K)} (hX : IsIndependent K n X) {A : Fin 2 → K} (hA : A ∈ X)
    {σ : MvPolynomial (Fin 2) K} (hσ_deg : 1 ≤ σ.totalDegree)
    (hσA : MvPolynomial.eval A σ = 0) :
    ∃ A' : Fin 2 → K, A' ∉ X.erase A ∧ IsIndependent K n (insert A' (X.erase A)) ∧
      MvPolynomial.eval A' σ = 0 ∧
      ∃ w : MvPolynomial (Fin 2) K, Irreducible w ∧ w ∣ σ ∧ MvPolynomial.eval A' w = 0 ∧
        ∀ u : MvPolynomial (Fin 2) K, Irreducible u → u ∣ σ →
          MvPolynomial.eval A' u = 0 → Associated u w :=
  exists_replace_unique_irreducible_factor hX hA hσ_deg hσA

/-- **Curve-targeted node replacement** (Lemma 3.4(ii)): over an algebraically closed field `K`,
if a squarefree curve `q` of positive degree does not divide an `n`-fundamental polynomial `p` of
`A ∈ X`, then `A` can be replaced by a node `A'` on `{q = 0}` while preserving `n`-independence. -/
theorem node_replacement_onto_curve {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
    {n : ℕ} {X : Finset (Fin 2 → K)} (hX : IsIndependent K n X) {A : Fin 2 → K}
    {p : MvPolynomial (Fin 2) K} (hp : IsFundamentalPoly K n X A p)
    {q : MvPolynomial (Fin 2) K} (hq_sq : Squarefree q) (hq_deg : 1 ≤ q.totalDegree)
    (hq_ndvd : ¬ q ∣ p) :
    ∃ A' : Fin 2 → K, A' ∉ X.erase A ∧ IsIndependent K n (insert A' (X.erase A)) ∧
      MvPolynomial.eval A' q = 0 :=
  exists_replace_on_curve hX hp hq_sq hq_deg hq_ndvd

/-- Counterexample witnessing why `Squarefree q` is required in Lemma 3.4(ii)
(`node_replacement_onto_curve`): over any field `K` (in particular `[IsAlgClosed K]` such as `ℂ`),
`q = X 1 ^ 2` does not divide `p = X 1`, yet every affine zero of `q` is also a zero of `p`. -/
theorem exists_not_dvd_forall_eval_zero_of_not_squarefree (K : Type*) [Field K] :
    ∃ q p : MvPolynomial (Fin 2) K,
      1 ≤ q.totalDegree ∧ ¬ q ∣ p ∧
        ∀ A' : Fin 2 → K, MvPolynomial.eval A' q = 0 → MvPolynomial.eval A' p = 0 := by
  refine ⟨MvPolynomial.X 1 ^ 2, MvPolynomial.X 1, ?_, ?_, fun A' hq ↦ ?_⟩
  · have hne : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ≠ 0 :=
      MvPolynomial.X_ne_zero 1
    rw [sq, MvPolynomial.totalDegree_mul_of_isDomain hne hne, MvPolynomial.totalDegree_X]
    decide
  · rintro ⟨r, hr⟩
    have hX1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ≠ 0 :=
      MvPolynomial.X_ne_zero 1
    have hr_ne : r ≠ 0 := by rintro rfl; simp at hr
    have hdeg := MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero 2 hX1) hr_ne
    rw [← hr, sq, MvPolynomial.totalDegree_mul_of_isDomain hX1 hX1, MvPolynomial.totalDegree_X]
      at hdeg
    omega
  · simpa [sq] using hq

/-- **Factor-targeted single-component node replacement**: over an algebraically closed field `K`,
given a squarefree curve `σ = l * q` where `q` has positive degree and does not divide an
`n`-fundamental polynomial `p` of `A ∈ X`, the node `A` can be replaced by a node `A'` on `{q = 0}`
avoiding `{l = 0}` and lying on a unique irreducible factor of `σ`, while preserving
`n`-independence. -/
theorem exists_replace_on_factor_unique_irreducible_factor {K : Type*} [Field K] [IsAlgClosed K]
    [DecidableEq K] {n : ℕ} {X : Finset (Fin 2 → K)} (hX : IsIndependent K n X)
    {A : Fin 2 → K} {p : MvPolynomial (Fin 2) K} (hp : IsFundamentalPoly K n X A p)
    {σ l q : MvPolynomial (Fin 2) K} (hσ_sq : Squarefree σ) (hσ_eq : σ = l * q)
    (hq_deg : 1 ≤ q.totalDegree) (hq_ndvd : ¬ q ∣ p) :
    ∃ A' : Fin 2 → K, A' ∉ X.erase A ∧ IsIndependent K n (insert A' (X.erase A)) ∧
      MvPolynomial.eval A' q = 0 ∧ MvPolynomial.eval A' l ≠ 0 ∧ MvPolynomial.eval A' σ = 0 ∧
      ∃ w : MvPolynomial (Fin 2) K, Irreducible w ∧ w ∣ σ ∧ MvPolynomial.eval A' w = 0 ∧
        ∀ u : MvPolynomial (Fin 2) K, Irreducible u → u ∣ σ →
          MvPolynomial.eval A' u = 0 → Associated u w := by
  classical
  have hσ_ne : σ ≠ 0 := hσ_sq.ne_zero
  have hq_ne : q ≠ 0 := by
    rintro rfl
    simp at hq_deg
  have hq_sq : Squarefree q := (hσ_eq ▸ hσ_sq).of_mul_right
  obtain ⟨w, hw_mem, hw_ndvd_p⟩ := exists_factor_not_dvd_of_squarefree hq_sq hq_ne hq_ndvd
  have hw_irr : Irreducible w := UniqueFactorizationMonoid.irreducible_of_factor w hw_mem
  have hw_dvd_q : w ∣ q := UniqueFactorizationMonoid.dvd_of_mem_factors hw_mem
  have hw_dvd_σ : w ∣ σ := hσ_eq ▸ dvd_mul_of_dvd_right hw_dvd_q l
  have hw_ndvd_l : ¬ w ∣ l := by
    intro hwl
    have hww : w * w ∣ σ := hσ_eq ▸ mul_dvd_mul hwl hw_dvd_q
    exact hw_irr.not_isUnit (hσ_sq w hww)
  let F := UniqueFactorizationMonoid.factors σ
  let G : Finset (MvPolynomial (Fin 2) K) :=
    insert p (insert l (F.toFinset.filter fun g ↦ ¬ Associated g w))
  have hG : ∀ g ∈ G, ¬ w ∣ g := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg1
    · exact hw_ndvd_p
    · rcases Finset.mem_insert.mp hg1 with rfl | hgF
      · exact hw_ndvd_l
      · obtain ⟨hg_mem, hg_nass⟩ := Finset.mem_filter.mp hgF
        have hg_irr : Irreducible g :=
          UniqueFactorizationMonoid.irreducible_of_factor g (Multiset.mem_toFinset.mp hg_mem)
        intro hdvd
        apply hg_nass
        have hass : Associated w g :=
          (UniqueFactorizationMonoid.irreducible_iff_prime.mp hw_irr).associated_of_dvd
            (UniqueFactorizationMonoid.irreducible_iff_prime.mp hg_irr) hdvd
        exact hass.symm
  obtain ⟨A', hwA', hGA'⟩ := exists_eval_eq_zero_forall_ne_zero_of_irreducible hw_irr G hG
  have hpA' : MvPolynomial.eval A' p ≠ 0 := hGA' p (Finset.mem_insert_self p _)
  have hlA' : MvPolynomial.eval A' l ≠ 0 :=
    hGA' l (Finset.mem_insert_of_mem (Finset.mem_insert_self l _))
  obtain ⟨hA'_not, hX'⟩ := isIndependent_replace_of_eval_ne_zero hX hp hpA'
  have hqA' : MvPolynomial.eval A' q = 0 := by
    obtain ⟨c, hc⟩ := hw_dvd_q
    rw [hc, map_mul, hwA', zero_mul]
  have hσA' : MvPolynomial.eval A' σ = 0 := by
    rw [hσ_eq, map_mul, hqA', mul_zero]
  refine ⟨A', hA'_not, hX', hqA', hlA', hσA', w, hw_irr, hw_dvd_σ, hwA', ?_⟩
  intro u hu_irr hu_dvd huA'
  obtain ⟨g, hg_mem, hug⟩ :=
    UniqueFactorizationMonoid.exists_mem_factors_of_dvd hσ_ne hu_irr hu_dvd
  have hgA' : MvPolynomial.eval A' g = 0 := by
    obtain ⟨c, hc⟩ := hug.dvd
    rw [hc, map_mul, huA', zero_mul]
  have hgw : Associated g w := by
    by_contra hg_nass
    have hgG : g ∈ G := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hg_mem, hg_nass⟩))
    exact hGA' g hgG hgA'
  exact hug.trans hgw

end NodeReplacement

section LinePairing

/-- **Cross-color pairing characterization**: a `2m`-element finite set `S` colored by `c : α → ι`
can be partitioned into `m` pairs of distinct-colored elements if and only if every color class in
`S` has cardinality at most `m`. -/
theorem exists_cross_color_pairing_iff {α ι : Type*} [DecidableEq α] [DecidableEq ι] {m : ℕ}
    {S : Finset α} (hcard : S.card = 2 * m) (c : α → ι) :
    (∃ f : Fin m × Fin 2 → α, Function.Injective f ∧ Finset.univ.image f = S ∧
      ∀ i : Fin m, c (f (i, 0)) ≠ c (f (i, 1))) ↔
    ∀ t : ι, (S.filter fun a ↦ c a = t).card ≤ m := by
  constructor
  · rintro ⟨f, hf_inj, hf_img, hf_ne⟩ t
    let P : Finset (Fin m × Fin 2) := Finset.univ.filter fun p ↦ c (f p) = t
    have hP_img : P.image f = S.filter fun a ↦ c a = t := by
      ext a
      simp only [P, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨hf_img ▸ Finset.mem_image_of_mem f (Finset.mem_univ p), hp⟩
      · rintro ⟨haS, hat⟩
        rw [← hf_img] at haS
        obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp haS
        exact ⟨p, hat, rfl⟩
    have hfst_inj : Set.InjOn Prod.fst (P : Set (Fin m × Fin 2)) := by
      rintro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ hfst
      have hi : i₁ = i₂ := hfst
      subst hi
      have hc₁ : c (f (i₁, j₁)) = t := (Finset.mem_filter.mp hp₁).2
      have hc₂ : c (f (i₁, j₂)) = t := (Finset.mem_filter.mp hp₂).2
      fin_cases j₁ <;> fin_cases j₂
      · rfl
      · exact absurd (hc₁.trans hc₂.symm) (hf_ne i₁)
      · exact absurd (hc₂.trans hc₁.symm) (hf_ne i₁)
      · rfl
    calc (S.filter fun a ↦ c a = t).card
        = (P.image f).card := by rw [hP_img]
      _ = P.card := Finset.card_image_of_injective P hf_inj
      _ = (P.image Prod.fst).card := (Finset.card_image_of_injOn hfst_inj).symm
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = m := Finset.card_fin m
  · induction m generalizing S with
    | zero =>
      intro _
      have hS_empty : S = ∅ := Finset.card_eq_zero.mp (by omega)
      refine ⟨fun p ↦ Fin.elim0 p.1, fun p ↦ Fin.elim0 p.1, ?_, fun i ↦ Fin.elim0 i⟩
      rw [hS_empty]
      ext a
      simp
    | succ m ih =>
      intro hbound
      let cnt : ι → ℕ := fun t ↦ (S.filter fun a ↦ c a = t).card
      let T : Finset ι := S.image c
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hT_ne : T.Nonempty := hS_ne.image c
      obtain ⟨t₁, ht₁_T, ht₁_max⟩ := T.exists_max_image cnt hT_ne
      have hT2_ne : (T.erase t₁).Nonempty := by
        have hnot_sub : ¬ S ⊆ S.filter fun a ↦ c a = t₁ := by
          intro hsub
          have hle := Finset.card_le_card hsub
          have hb := hbound t₁
          omega
        obtain ⟨b₀, hb₀S, hb₀_not⟩ := Finset.not_subset.mp hnot_sub
        have hcb₀_ne : c b₀ ≠ t₁ := fun h ↦ hb₀_not (Finset.mem_filter.mpr ⟨hb₀S, h⟩)
        exact ⟨c b₀, Finset.mem_erase.mpr ⟨hcb₀_ne, Finset.mem_image_of_mem c hb₀S⟩⟩
      obtain ⟨t₂, ht₂_erase, ht₂_max⟩ := (T.erase t₁).exists_max_image cnt hT2_ne
      have ht₂_ne : t₂ ≠ t₁ := (Finset.mem_erase.mp ht₂_erase).1
      have ht₂_T : t₂ ∈ T := (Finset.mem_erase.mp ht₂_erase).2
      obtain ⟨a, haS, hca⟩ := Finset.mem_image.mp ht₁_T
      obtain ⟨b, hbS, hcb⟩ := Finset.mem_image.mp ht₂_T
      have hab : a ≠ b := by
        rintro rfl
        exact ht₂_ne (hcb.symm.trans hca)
      let S' : Finset α := (S.erase a).erase b
      have hb_mem' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbS⟩
      have hS'_card : S'.card = 2 * m := by
        rw [Finset.card_erase_of_mem hb_mem', Finset.card_erase_of_mem haS]
        omega
      have hS'_sub : S' ⊆ S := (Finset.erase_subset b (S.erase a)).trans (Finset.erase_subset a S)
      have hbound' : ∀ t : ι, (S'.filter fun x ↦ c x = t).card ≤ m := by
        intro t
        by_cases ht1 : t = t₁
        · subst t
          have hsub : S'.filter (fun x ↦ c x = t₁) ⊆ (S.filter fun x ↦ c x = t₁).erase a := by
            intro x hx
            obtain ⟨hxS', hcx⟩ := Finset.mem_filter.mp hx
            have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hxS').2).1
            exact Finset.mem_erase.mpr ⟨hxa, Finset.mem_filter.mpr ⟨hS'_sub hxS', hcx⟩⟩
          have ha_filt : a ∈ S.filter fun x ↦ c x = t₁ := Finset.mem_filter.mpr ⟨haS, hca⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem ha_filt] at hle
          have hb1 := hbound t₁
          omega
        · by_cases ht2 : t = t₂
          · subst t
            have hsub : S'.filter (fun x ↦ c x = t₂) ⊆ (S.filter fun x ↦ c x = t₂).erase b := by
              intro x hx
              obtain ⟨hxS', hcx⟩ := Finset.mem_filter.mp hx
              have hxb : x ≠ b := (Finset.mem_erase.mp hxS').1
              exact Finset.mem_erase.mpr ⟨hxb, Finset.mem_filter.mpr ⟨hS'_sub hxS', hcx⟩⟩
            have hb_filt : b ∈ S.filter fun x ↦ c x = t₂ := Finset.mem_filter.mpr ⟨hbS, hcb⟩
            have hle := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hb_filt] at hle
            have hb2 := hbound t₂
            omega
          · refine (Finset.card_le_card (Finset.filter_subset_filter _ hS'_sub)).trans ?_
            by_contra hgt
            have hcnt_t : m + 1 ≤ cnt t := by
              dsimp only [cnt]
              omega
            have ht_ne : (S.filter fun x ↦ c x = t).Nonempty := Finset.card_pos.mp (by omega)
            obtain ⟨x₀, hx₀⟩ := ht_ne
            obtain ⟨hx₀S, hcx₀⟩ := Finset.mem_filter.mp hx₀
            have ht_erase : t ∈ T.erase t₁ :=
              Finset.mem_erase.mpr ⟨ht1, hcx₀ ▸ Finset.mem_image_of_mem c hx₀S⟩
            have hcnt_t2 : m + 1 ≤ cnt t₂ := hcnt_t.trans (ht₂_max t ht_erase)
            have hcnt_t1 : m + 1 ≤ cnt t₁ := hcnt_t2.trans (ht₁_max t₂ ht₂_T)
            let F₁ := S.filter fun x ↦ c x = t₁
            let F₂ := S.filter fun x ↦ c x = t₂
            let F₃ := S.filter fun x ↦ c x = t
            have hdisj12 : Disjoint F₁ F₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
              ht₂_ne (h2.symm.trans h1)
            have hdisj123 : Disjoint (F₁ ∪ F₂) F₃ := by
              rw [Finset.disjoint_left]
              intro x hx12 hx3
              have hcx3 : c x = t := (Finset.mem_filter.mp hx3).2
              rcases Finset.mem_union.mp hx12 with hx1 | hx2
              · exact ht1 (hcx3.symm.trans (Finset.mem_filter.mp hx1).2)
              · exact ht2 (hcx3.symm.trans (Finset.mem_filter.mp hx2).2)
            have hunion_sub : F₁ ∪ F₂ ∪ F₃ ⊆ S :=
              Finset.union_subset
                (Finset.union_subset (Finset.filter_subset _ S) (Finset.filter_subset _ S))
                (Finset.filter_subset _ S)
            have hsum_le : F₁.card + F₂.card + F₃.card ≤ S.card := by
              rw [← Finset.card_union_of_disjoint hdisj12,
                ← Finset.card_union_of_disjoint hdisj123]
              exact Finset.card_le_card hunion_sub
            change F₁.card ≥ m + 1 at hcnt_t1
            change F₂.card ≥ m + 1 at hcnt_t2
            change F₃.card ≥ m + 1 at hcnt_t
            omega
      obtain ⟨f', hf'_inj, hf'_img, hf'_ne⟩ := ih hS'_card hbound'
      have hf'_mem : ∀ i j, f' (i, j) ∈ S' := fun i j ↦
        hf'_img ▸ Finset.mem_image_of_mem f' (Finset.mem_univ (i, j))
      have hf'_ne_a : ∀ i j, f' (i, j) ≠ a := fun i j ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp (hf'_mem i j)).2).1
      have hf'_ne_b : ∀ i j, f' (i, j) ≠ b := fun i j ↦
        (Finset.mem_erase.mp (hf'_mem i j)).1
      let f : Fin (m + 1) × Fin 2 → α := fun p ↦
        Fin.lastCases (if p.2 = 0 then a else b) (fun i ↦ f' (i, p.2)) p.1
      have hf_last0 : f (Fin.last m, 0) = a := by simp [f]
      have hf_last1 : f (Fin.last m, 1) = b := by simp [f]
      have hf_cast : ∀ (i : Fin m) (j : Fin 2), f (i.castSucc, j) = f' (i, j) := by
        intro i j
        simp [f]
      refine ⟨f, ?_, ?_, ?_⟩
      · rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
        induction i₁ using Fin.lastCases with
        | last =>
          induction i₂ using Fin.lastCases with
          | last =>
            fin_cases j₁ <;> fin_cases j₂
            · rfl
            · exact absurd (by simpa [f] using heq) hab
            · exact absurd (by simpa [f] using heq.symm) hab
            · rfl
          | cast i₂ =>
            rw [hf_cast] at heq
            fin_cases j₁
            · exact absurd (by simpa [f] using heq.symm) (hf'_ne_a i₂ j₂)
            · exact absurd (by simpa [f] using heq.symm) (hf'_ne_b i₂ j₂)
        | cast i₁ =>
          rw [hf_cast] at heq
          induction i₂ using Fin.lastCases with
          | last =>
            fin_cases j₂
            · exact absurd (by simpa [f] using heq) (hf'_ne_a i₁ j₁)
            · exact absurd (by simpa [f] using heq) (hf'_ne_b i₁ j₁)
          | cast i₂ =>
            rw [hf_cast] at heq
            rcases Prod.mk.inj (hf'_inj heq) with ⟨rfl, rfl⟩
            rfl
      · ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨i, j⟩, rfl⟩
          induction i using Fin.lastCases with
          | last =>
            fin_cases j
            · simpa [hf_last0] using haS
            · simpa [hf_last1] using hbS
          | cast i =>
            rw [hf_cast]
            exact hS'_sub (hf'_mem i j)
        · intro hxS
          by_cases hxa : x = a
          · subst hxa
            exact ⟨(Fin.last m, 0), hf_last0⟩
          · by_cases hxb : x = b
            · subst hxb
              exact ⟨(Fin.last m, 1), hf_last1⟩
            · have hxS' : x ∈ S' :=
                Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hxS⟩⟩
              rw [← hf'_img] at hxS'
              obtain ⟨⟨i, j⟩, -, rfl⟩ := Finset.mem_image.mp hxS'
              exact ⟨(i.castSucc, j), hf_cast i j⟩
      · refine Fin.lastCases ?_ fun i ↦ ?_
        · rw [hf_last0, hf_last1, hca, hcb]
          exact ht₂_ne.symm
        · rw [hf_cast, hf_cast]
          exact hf'_ne i

/-- **Cross-line pairing characterization**: given a finite set of lines `L` and `2m` nodes `S`
covered by `L` such that no node lies on two distinct lines of `L`, `S` can be partitioned into
`m` pairs with no pair lying on a common line from `L` if and only if every line in `L` contains
at most `m` nodes of `S`. -/
theorem exists_line_pairing_iff {K : Type*} [Field K] [DecidableEq K] {m : ℕ}
    (L : Finset (MvPolynomial (Fin 2) K)) (hL : ∀ l ∈ L, IsLine K l)
    {S : Finset (Fin 2 → K)} (hcard : S.card = 2 * m)
    (hcover : ∀ A ∈ S, ∃ l ∈ L, MvPolynomial.eval A l = 0)
    (huniq : ∀ A ∈ S, ∀ l₁ ∈ L, ∀ l₂ ∈ L,
      MvPolynomial.eval A l₁ = 0 → MvPolynomial.eval A l₂ = 0 → l₁ = l₂) :
    (∃ f : Fin m × Fin 2 → (Fin 2 → K), Function.Injective f ∧ Finset.univ.image f = S ∧
      ∀ i : Fin m, ∀ l ∈ L,
        ¬ (MvPolynomial.eval (f (i, 0)) l = 0 ∧ MvPolynomial.eval (f (i, 1)) l = 0)) ↔
    ∀ l ∈ L, (S.filter fun A ↦ MvPolynomial.eval A l = 0).card ≤ m := by
  classical
  let c : (Fin 2 → K) → MvPolynomial (Fin 2) K := fun A ↦
    if h : ∃ l ∈ L, MvPolynomial.eval A l = 0 then Classical.choose h else 0
  have hc_spec : ∀ A ∈ S, c A ∈ L ∧ MvPolynomial.eval A (c A) = 0 := by
    intro A hA
    dsimp only [c]
    split_ifs with h
    · exact Classical.choose_spec h
    · exact absurd (hcover A hA) h
  have hc_eq_imp : ∀ A : Fin 2 → K, ∀ l ∈ L, c A = l → MvPolynomial.eval A l = 0 := by
    intro A l hl hcl
    dsimp only [c] at hcl
    split_ifs at hcl with h
    · exact hcl ▸ (Classical.choose_spec h).2
    · exact absurd hcl.symm (hL l hl).ne_zero
  have hc_eq_iff : ∀ A ∈ S, ∀ l ∈ L, c A = l ↔ MvPolynomial.eval A l = 0 := by
    intro A hA l hl
    refine ⟨hc_eq_imp A l hl, fun hlA ↦ ?_⟩
    exact huniq A hA (c A) (hc_spec A hA).1 l hl (hc_spec A hA).2 hlA
  have hlhs :
      (∃ f : Fin m × Fin 2 → (Fin 2 → K), Function.Injective f ∧ Finset.univ.image f = S ∧
        ∀ i : Fin m, ∀ l ∈ L,
          ¬ (MvPolynomial.eval (f (i, 0)) l = 0 ∧ MvPolynomial.eval (f (i, 1)) l = 0)) ↔
      (∃ f : Fin m × Fin 2 → (Fin 2 → K), Function.Injective f ∧ Finset.univ.image f = S ∧
        ∀ i : Fin m, c (f (i, 0)) ≠ c (f (i, 1))) := by
    refine exists_congr fun f ↦ and_congr_right fun _ ↦ and_congr_right fun hf_img ↦
      forall_congr' fun i ↦ ?_
    have h0S : f (i, 0) ∈ S := hf_img ▸ Finset.mem_image_of_mem f (Finset.mem_univ (i, 0))
    have h1S : f (i, 1) ∈ S := hf_img ▸ Finset.mem_image_of_mem f (Finset.mem_univ (i, 1))
    constructor
    · intro hno heq
      have hspec0 := hc_spec (f (i, 0)) h0S
      have hspec1 := hc_spec (f (i, 1)) h1S
      exact hno (c (f (i, 0))) hspec0.1 ⟨hspec0.2, heq ▸ hspec1.2⟩
    · rintro hne l hl ⟨hl0, hl1⟩
      exact hne (((hc_eq_iff _ h0S l hl).mpr hl0).trans ((hc_eq_iff _ h1S l hl).mpr hl1).symm)
  have hrhs :
      (∀ t : MvPolynomial (Fin 2) K, (S.filter fun A ↦ c A = t).card ≤ m) ↔
      ∀ l ∈ L, (S.filter fun A ↦ MvPolynomial.eval A l = 0).card ≤ m := by
    constructor
    · intro h l hl
      have hfilt : S.filter (fun A ↦ MvPolynomial.eval A l = 0) =
          S.filter (fun A ↦ c A = l) :=
        Finset.filter_congr fun A hA ↦ (hc_eq_iff A hA l hl).symm
      rw [hfilt]
      exact h l
    · intro h t
      by_cases ht : t ∈ L
      · have hfilt : S.filter (fun A ↦ c A = t) =
            S.filter (fun A ↦ MvPolynomial.eval A t = 0) :=
          Finset.filter_congr fun A hA ↦ hc_eq_iff A hA t ht
        rw [hfilt]
        exact h t ht
      · have hempty : S.filter (fun A ↦ c A = t) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro A hA hct
          exact ht (hct ▸ (hc_spec A hA).1)
        rw [hempty, Finset.card_empty]
        exact Nat.zero_le m
  exact hlhs.trans ((exists_cross_color_pairing_iff hcard c).trans hrhs)

/-- **Non-factor secant pairing**: if `S` consists of `2m` nodes each lying on a unique irreducible
factor of a nonzero curve `σ`, and every line dividing `σ` contains at most `m` nodes of `S`, then
`S` can be partitioned into `m` pairs such that the line joining each pair does not divide `σ`. -/
theorem exists_nonfactor_line_pairing {K : Type*} [Field K] [DecidableEq K] {m : ℕ}
    {σ : MvPolynomial (Fin 2) K} (hσ_ne : σ ≠ 0) {S : Finset (Fin 2 → K)}
    (hcard : S.card = 2 * m)
    (huniq : ∀ A ∈ S, ∃ w : MvPolynomial (Fin 2) K, Irreducible w ∧ w ∣ σ ∧
      MvPolynomial.eval A w = 0 ∧
      ∀ u : MvPolynomial (Fin 2) K, Irreducible u → u ∣ σ →
        MvPolynomial.eval A u = 0 → Associated u w)
    (hbound : ∀ l : MvPolynomial (Fin 2) K, IsLine K l → l ∣ σ →
      (S.filter fun A ↦ MvPolynomial.eval A l = 0).card ≤ m) :
    ∃ f : Fin m × Fin 2 → (Fin 2 → K), Function.Injective f ∧ Finset.univ.image f = S ∧
      ∀ i : Fin m, ¬ lineThrough (f (i, 0)) (f (i, 1)) ∣ σ := by
  classical
  rcases eq_or_ne m 0 with rfl | hm
  · have hS_empty : S = ∅ := Finset.card_eq_zero.mp (by omega)
    refine ⟨fun p ↦ Fin.elim0 p.1, fun p ↦ Fin.elim0 p.1, ?_, fun i ↦ Fin.elim0 i⟩
    rw [hS_empty]
    ext a
    simp
  · let c : (Fin 2 → K) → Associates (MvPolynomial (Fin 2) K) ⊕ (Fin 2 → K) := fun A ↦
      if h : ∃ g ∈ UniqueFactorizationMonoid.factors σ,
          IsLine K g ∧ MvPolynomial.eval A g = 0 then
        Sum.inl (Associates.mk (Classical.choose h))
      else
        Sum.inr A
    have hcolor_bound : ∀ t, (S.filter fun A ↦ c A = t).card ≤ m := by
      intro t
      cases t with
      | inl x =>
        let F := S.filter fun A ↦ c A = Sum.inl x
        rcases F.eq_empty_or_nonempty with hempty | ⟨A₀, hA₀F⟩
        · change F.card ≤ m
          rw [hempty, Finset.card_empty]
          exact Nat.zero_le m
        · have hcA₀ : c A₀ = Sum.inl x := (Finset.mem_filter.mp hA₀F).2
          have hex₀ : ∃ g ∈ UniqueFactorizationMonoid.factors σ,
              IsLine K g ∧ MvPolynomial.eval A₀ g = 0 := by
            dsimp only [c] at hcA₀
            split_ifs at hcA₀ with h
            exact h
          let l₀ := Classical.choose hex₀
          have hl₀_spec := Classical.choose_spec hex₀
          have hl₀_dvd : l₀ ∣ σ := UniqueFactorizationMonoid.dvd_of_mem_factors hl₀_spec.1
          have hx_eq : Associates.mk l₀ = x := by
            dsimp only [c] at hcA₀
            split_ifs at hcA₀
            exact Sum.inl.inj hcA₀
          have hsub : F ⊆ S.filter fun A ↦ MvPolynomial.eval A l₀ = 0 := by
            intro A hAF
            obtain ⟨hAS, hcA⟩ := Finset.mem_filter.mp hAF
            refine Finset.mem_filter.mpr ⟨hAS, ?_⟩
            dsimp only [c] at hcA
            split_ifs at hcA with hA_ex
            have hspec := Classical.choose_spec hA_ex
            have hmk : Associates.mk (Classical.choose hA_ex) = Associates.mk l₀ :=
              (Sum.inl.inj hcA).trans hx_eq.symm
            have hass : Associated (Classical.choose hA_ex) l₀ :=
              Associates.mk_eq_mk_iff_associated.mp hmk
            obtain ⟨u, hu⟩ := hass.dvd
            rw [hu, map_mul, hspec.2.2, zero_mul]
          exact (Finset.card_le_card hsub).trans (hbound l₀ hl₀_spec.2.1 hl₀_dvd)
      | inr P =>
        have hsub : S.filter (fun A ↦ c A = Sum.inr P) ⊆ {P} := by
          intro A hAF
          have hcA : c A = Sum.inr P := (Finset.mem_filter.mp hAF).2
          dsimp only [c] at hcA
          split_ifs at hcA
          exact Finset.mem_singleton.mpr (Sum.inr.inj hcA)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_singleton] at hle
        omega
    obtain ⟨f, hf_inj, hf_img, hf_ne⟩ := (exists_cross_color_pairing_iff hcard c).mpr hcolor_bound
    have hc_of_line : ∀ A ∈ S, ∀ l : MvPolynomial (Fin 2) K,
        IsLine K l → l ∣ σ → MvPolynomial.eval A l = 0 →
        c A = Sum.inl (Associates.mk l) := by
      intro A hAS l hl_line hl_dvd hlA
      obtain ⟨g, hg_mem, hlg⟩ :=
        UniqueFactorizationMonoid.exists_mem_factors_of_dvd hσ_ne (isLine_irreducible hl_line)
          hl_dvd
      have hg_eval : MvPolynomial.eval A g = 0 := by
        obtain ⟨u, hu⟩ := hlg.dvd
        rw [hu, map_mul, hlA, zero_mul]
      have hex : ∃ g' ∈ UniqueFactorizationMonoid.factors σ,
          IsLine K g' ∧ MvPolynomial.eval A g' = 0 :=
        ⟨g, hg_mem, isLine_of_associated hl_line hlg, hg_eval⟩
      dsimp only [c]
      split_ifs
      have hspec := Classical.choose_spec hex
      obtain ⟨w, -, -, -, hw_uniq⟩ := huniq A hAS
      have hass1 : Associated (Classical.choose hex) w :=
        hw_uniq _ (UniqueFactorizationMonoid.irreducible_of_factor _ hspec.1)
          (UniqueFactorizationMonoid.dvd_of_mem_factors hspec.1) hspec.2.2
      have hass2 : Associated l w :=
        hw_uniq l (isLine_irreducible hl_line) hl_dvd hlA
      exact congrArg Sum.inl (Associates.mk_eq_mk_iff_associated.mpr (hass1.trans hass2.symm))
    refine ⟨f, hf_inj, hf_img, fun i hl_dvd ↦ ?_⟩
    have hAB : f (i, 0) ≠ f (i, 1) := fun h ↦
      (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd (hf_inj h))
    have hl_line : IsLine K (lineThrough (f (i, 0)) (f (i, 1))) := isLine_lineThrough hAB
    have h0S : f (i, 0) ∈ S := hf_img ▸ Finset.mem_image_of_mem f (Finset.mem_univ (i, 0))
    have h1S : f (i, 1) ∈ S := hf_img ▸ Finset.mem_image_of_mem f (Finset.mem_univ (i, 1))
    have hc0 : c (f (i, 0)) = Sum.inl (Associates.mk (lineThrough (f (i, 0)) (f (i, 1)))) :=
      hc_of_line _ h0S _ hl_line hl_dvd (eval_lineThrough_left _ _)
    have hc1 : c (f (i, 1)) = Sum.inl (Associates.mk (lineThrough (f (i, 0)) (f (i, 1)))) :=
      hc_of_line _ h1S _ hl_line hl_dvd (eval_lineThrough_right _ _)
    exact hf_ne i (hc0.trans hc1.symm)

end LinePairing

end Papers.arxiv_1903_10874
