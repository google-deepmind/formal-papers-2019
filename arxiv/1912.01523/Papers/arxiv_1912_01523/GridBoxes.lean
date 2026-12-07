module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Shmerkin, Han Yu, "On sets containing
   a unit distance in every direction", arXiv:1912.01523, https://arxiv.org/abs/1912.01523v3.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1912_01523.Defs

/-!
# Axis-Parallel $\delta$-Grid Boxes and Covering/Packing Comparisons

This module provides half-open axis-parallel $\delta$-grid boxes in $\mathbb{R}^n$, their
centers, occupied box collections, and quantitative comparisons between occupied $\delta$-grid box
counts and metric covering/packing numbers for Pablo Shmerkin and Han Yu, *On sets containing a
unit distance in every direction* (`arXiv:1912.01523`, Discrete Analysis 2021:5, DOI
`10.19086/da.22058`).

## Main declarations

- `Papers.arxiv_1912_01523.gridBox`, `Papers.arxiv_1912_01523.gridCenter`,
  `Papers.arxiv_1912_01523.occupiedGridBoxes`: axis-parallel $\delta$-grid boxes, box centers,
  and occupied lattice indices with API lemmas `mem_gridBox_iff`, `gridCenter_mem_gridBox`,
  `pairwiseDisjoint_gridBox`, `mem_gridBox_unique`, `iUnion_gridBox`, `dist_le_of_mem_gridBox`,
  and `dist_gridCenter_le`.
- `Papers.arxiv_1912_01523.occupiedGridBoxes_nonempty_iff`,
  `Papers.arxiv_1912_01523.occupiedGridBoxes_finite_of_isBounded`,
  `Papers.arxiv_1912_01523.occupiedGridBoxes_encard_le_mul_externalCoveringNumber`,
  `Papers.arxiv_1912_01523.occupiedGridBoxes_ncard_le_mul_externalCoveringNumber`,
  `Papers.arxiv_1912_01523.occupiedGridBoxes_ncard_le_mul_coveringNumber`,
  `Papers.arxiv_1912_01523.coveringNumber_le_occupiedGridBoxes_ncard`,
  `Papers.arxiv_1912_01523.packingNumber_le_occupiedGridBoxes_ncard`: finiteness and two-sided
  comparisons between occupied $\delta$-grid box counts and metric covering/packing numbers.

## Source correspondence

- Section 2 and Section 3 (`\mathcal{C}_\delta`): grid-box discretization
  $\# \mathcal{C}_\delta \sim N_\delta(A_\delta) \le N_\delta(A)$.

## Formalization Notes

None.
-/

@[expose] public section

open Bornology Set
open scoped ENNReal Function NNReal Pointwise Topology

namespace Papers.arxiv_1912_01523

section GridBoxes

/-- The half-open axis-parallel $\delta$-grid box indexed by $k : \mathrm{Fin}\, n \to \mathbb{Z}$
in $\mathbb{R}^n$. -/
def gridBox (n : ℕ) (δ : ℝ) (k : Fin n → ℤ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, (k i : ℝ) * δ ≤ x.ofLp i ∧ x.ofLp i < ((k i : ℝ) + 1) * δ}

/-- Definitional unfolding of `gridBox`. -/
theorem gridBox_def (n : ℕ) (δ : ℝ) (k : Fin n → ℤ) :
    gridBox n δ k =
      {x | ∀ i : Fin n, (k i : ℝ) * δ ≤ x.ofLp i ∧ x.ofLp i < ((k i : ℝ) + 1) * δ} :=
  rfl

/-- Membership characterization for `gridBox`. -/
@[simp, grind =]
theorem mem_gridBox_iff {n : ℕ} {δ : ℝ} {k : Fin n → ℤ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ gridBox n δ k ↔ ∀ i : Fin n, (k i : ℝ) * δ ≤ x.ofLp i ∧ x.ofLp i < ((k i : ℝ) + 1) * δ :=
  Iff.rfl

/-- The center of the axis-parallel $\delta$-grid box indexed by $k : \mathrm{Fin}\, n \to
\mathbb{Z}$ in $\mathbb{R}^n$. -/
noncomputable def gridCenter (n : ℕ) (δ : ℝ) (k : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ ((k i : ℝ) + 1 / 2) * δ

/-- Definitional unfolding of `gridCenter`. -/
theorem gridCenter_def (n : ℕ) (δ : ℝ) (k : Fin n → ℤ) :
    gridCenter n δ k = WithLp.toLp 2 fun i ↦ ((k i : ℝ) + 1 / 2) * δ :=
  rfl

/-- Coordinate formula for `gridCenter`. -/
@[simp, grind =]
theorem gridCenter_apply (n : ℕ) (δ : ℝ) (k : Fin n → ℤ) (i : Fin n) :
    (gridCenter n δ k).ofLp i = ((k i : ℝ) + 1 / 2) * δ :=
  rfl

/-- For $\delta > 0$, the center `gridCenter n δ k` lies in `gridBox n δ k`. -/
theorem gridCenter_mem_gridBox {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (k : Fin n → ℤ) :
    gridCenter n δ k ∈ gridBox n δ k := fun _ ↦ by
  rw [gridCenter_apply]
  exact ⟨by nlinarith, by nlinarith⟩

/-- For $\delta > 0$, distinct integer lattice indices correspond to disjoint $\delta$-grid
boxes. -/
theorem pairwiseDisjoint_gridBox {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    Pairwise (Disjoint on gridBox n δ) := by
  intro k₁ k₂ hne
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  have hex : ∃ i : Fin n, k₁ i ≠ k₂ i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨i, hi⟩ := hex
  have h1 := hx₁ i
  have h2 := hx₂ i
  rcases Int.lt_or_gt_of_ne hi with hlt | hgt
  · have hk : (k₁ i : ℝ) + 1 ≤ (k₂ i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    nlinarith
  · have hk : (k₂ i : ℝ) + 1 ≤ (k₁ i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    nlinarith

/-- For $\delta > 0$, each point belongs to at most one $\delta$-grid box. -/
theorem mem_gridBox_unique {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {k₁ k₂ : Fin n → ℤ}
    {x : EuclideanSpace ℝ (Fin n)} (hx₁ : x ∈ gridBox n δ k₁) (hx₂ : x ∈ gridBox n δ k₂) :
    k₁ = k₂ := by
  by_contra hne
  exact (pairwiseDisjoint_gridBox hδ hne).notMem_of_mem_left hx₁ hx₂

/-- For $\delta > 0$, the axis-parallel $\delta$-grid boxes cover all of $\mathbb{R}^n$. -/
theorem iUnion_gridBox {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    (⋃ k : Fin n → ℤ, gridBox n δ k) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr ?_
  refine ⟨fun i ↦ ⌊x.ofLp i / δ⌋, fun i ↦ ?_⟩
  have hle : (⌊x.ofLp i / δ⌋ : ℝ) ≤ x.ofLp i / δ := Int.floor_le (x.ofLp i / δ)
  have hlt : x.ofLp i / δ < (⌊x.ofLp i / δ⌋ : ℝ) + 1 := Int.lt_floor_add_one (x.ofLp i / δ)
  exact ⟨(le_div_iff₀ hδ).mp hle, (div_lt_iff₀ hδ).mp hlt⟩

/-- Any two points in the same $\delta$-grid box lie at distance at most $\sqrt{n} \delta$. -/
theorem dist_le_of_mem_gridBox {n : ℕ} {δ : ℝ} {k : Fin n → ℤ}
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ gridBox n δ k) (hy : y ∈ gridBox n δ k) :
    dist x y ≤ Real.sqrt n * δ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [EuclideanSpace.dist_eq]
  · have hδ_pos : 0 < δ := by
      have h0 := hx ⟨0, hn⟩
      nlinarith
    rw [EuclideanSpace.dist_eq]
    have hsum : ∑ i : Fin n, dist (x i) (y i) ^ 2 ≤ (n : ℝ) * δ ^ 2 := by
      have hterm : ∀ i : Fin n, dist (x i) (y i) ^ 2 ≤ δ ^ 2 := fun i ↦ by
        have hxi := hx i
        have hyi := hy i
        rw [Real.dist_eq, sq_abs]
        exact sq_le_sq' (by linarith) (by linarith)
      calc
        ∑ i : Fin n, dist (x i) (y i) ^ 2 ≤ ∑ _i : Fin n, δ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (n : ℝ) * δ ^ 2 := by simp
    calc
      √(∑ i : Fin n, dist (x i) (y i) ^ 2) ≤ √((n : ℝ) * δ ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt n * δ := by
          rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hδ_pos.le]

/-- Every point in a $\delta$-grid box lies at distance at most $\sqrt{n} (\delta / 2)$ from the
box center. -/
theorem dist_gridCenter_le {n : ℕ} {δ : ℝ} {k : Fin n → ℤ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ gridBox n δ k) :
    dist x (gridCenter n δ k) ≤ Real.sqrt n * (δ / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [EuclideanSpace.dist_eq]
  · have hδ_pos : 0 < δ := by
      have h0 := hx ⟨0, hn⟩
      nlinarith
    rw [EuclideanSpace.dist_eq]
    have hsum : ∑ i : Fin n, dist (x i) (gridCenter n δ k i) ^ 2 ≤ (n : ℝ) * (δ / 2) ^ 2 := by
      have hterm : ∀ i : Fin n, dist (x i) (gridCenter n δ k i) ^ 2 ≤ (δ / 2) ^ 2 := fun i ↦ by
        have hxi := hx i
        change dist (x.ofLp i) ((gridCenter n δ k).ofLp i) ^ 2 ≤ (δ / 2) ^ 2
        rw [gridCenter_apply, Real.dist_eq, sq_abs]
        exact sq_le_sq' (by linarith) (by linarith)
      calc
        ∑ i : Fin n, dist (x i) (gridCenter n δ k i) ^ 2 ≤ ∑ _i : Fin n, (δ / 2) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (n : ℝ) * (δ / 2) ^ 2 := by simp
    calc
      √(∑ i : Fin n, dist (x i) (gridCenter n δ k i) ^ 2) ≤ √((n : ℝ) * (δ / 2) ^ 2) :=
        Real.sqrt_le_sqrt hsum
      _ = Real.sqrt n * (δ / 2) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (half_pos hδ_pos).le]

/-- The set of integer grid indices whose $\delta$-grid boxes intersect $S$. -/
def occupiedGridBoxes (n : ℕ) (δ : ℝ) (S : Set (EuclideanSpace ℝ (Fin n))) : Set (Fin n → ℤ) :=
  {k | (S ∩ gridBox n δ k).Nonempty}

/-- Definitional unfolding of `occupiedGridBoxes`. -/
theorem occupiedGridBoxes_def (n : ℕ) (δ : ℝ) (S : Set (EuclideanSpace ℝ (Fin n))) :
    occupiedGridBoxes n δ S = {k | (S ∩ gridBox n δ k).Nonempty} :=
  rfl

/-- Membership characterization for `occupiedGridBoxes`. -/
@[simp, grind =]
theorem mem_occupiedGridBoxes_iff {n : ℕ} {δ : ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {k : Fin n → ℤ} :
    k ∈ occupiedGridBoxes n δ S ↔ (S ∩ gridBox n δ k).Nonempty :=
  Iff.rfl

/-- Subset monotonicity for `occupiedGridBoxes`. -/
@[gcongr]
theorem occupiedGridBoxes_mono {n : ℕ} {δ : ℝ} {S T : Set (EuclideanSpace ℝ (Fin n))}
    (hST : S ⊆ T) :
    occupiedGridBoxes n δ S ⊆ occupiedGridBoxes n δ T :=
  fun _ ⟨x, hxS, hxk⟩ ↦ ⟨x, hST hxS, hxk⟩

/-- The empty set occupies no $\delta$-grid boxes. -/
@[simp]
theorem occupiedGridBoxes_empty (n : ℕ) (δ : ℝ) :
    occupiedGridBoxes n δ (∅ : Set (EuclideanSpace ℝ (Fin n))) = ∅ := by
  ext k
  simp

/-- For $\delta > 0$, `occupiedGridBoxes n δ S` is nonempty if and only if $S$ is nonempty. -/
theorem occupiedGridBoxes_nonempty_iff {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {S : Set (EuclideanSpace ℝ (Fin n))} :
    (occupiedGridBoxes n δ S).Nonempty ↔ S.Nonempty := by
  refine ⟨fun ⟨_, x, hxS, _⟩ ↦ ⟨x, hxS⟩, fun ⟨x, hxS⟩ ↦ ?_⟩
  have hx_univ : x ∈ ⋃ k : Fin n → ℤ, gridBox n δ k := by
    rw [iUnion_gridBox hδ]
    trivial
  obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx_univ
  exact ⟨k, x, hxS, hxk⟩

/-- Any bounded subset $S \subseteq \mathbb{R}^n$ intersects only finitely many $\delta$-grid
boxes for $\delta > 0$. -/
theorem occupiedGridBoxes_finite_of_isBounded {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : Bornology.IsBounded S) :
    (occupiedGridBoxes n δ S).Finite := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall 0
  let R' : ℝ := max R 0
  let B : Set ℤ := Set.Icc ⌈(-R' / δ) - 1⌉ ⌊R' / δ⌋
  have hfin : (Set.pi Set.univ fun _ : Fin n ↦ B).Finite :=
    Set.Finite.pi fun _ ↦ Set.finite_Icc _ _
  refine hfin.subset fun k ⟨x, hxS, hxk⟩ i _ ↦ ?_
  have hx_norm : ‖x‖ ≤ R' := by
    have hxR : dist x 0 ≤ R := Metric.mem_closedBall.mp (hR hxS)
    rw [dist_zero_right] at hxR
    exact hxR.trans (le_max_left R 0)
  have hcoord : |x.ofLp i| ≤ R' :=
    (PiLp.norm_apply_le x i).trans hx_norm
  have hxi := hxk i
  obtain ⟨hlow, hhigh⟩ := abs_le.mp hcoord
  refine ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩
  · have : -R' / δ - 1 < (k i : ℝ) := by
      have := (div_lt_iff₀ hδ).mpr (hlow.trans_lt hxi.2)
      linarith
    exact this.le
  · exact (le_div_iff₀ hδ).mpr (hxi.1.trans hhigh)

private lemma encard_closedBall_gridBoxes_le {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (c : EuclideanSpace ℝ (Fin n)) :
    {k : Fin n → ℤ | (Metric.closedBall c (δ / 2) ∩ gridBox n δ k).Nonempty}.encard ≤ 3 ^ n := by
  let m : Fin n → ℤ := fun i ↦ ⌊c.ofLp i / δ⌋
  have hsub : {k : Fin n → ℤ | (Metric.closedBall c (δ / 2) ∩ gridBox n δ k).Nonempty} ⊆
      Set.pi Set.univ fun i ↦ Set.Icc (m i - 1) (m i + 1) := by
    rintro k ⟨x, hxc, hxk⟩ i _
    have hm_le : (m i : ℝ) * δ ≤ c.ofLp i :=
      (le_div_iff₀ hδ).mp (Int.floor_le (c.ofLp i / δ))
    have hm_lt : c.ofLp i < ((m i : ℝ) + 1) * δ :=
      (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (c.ofLp i / δ))
    have hdist_i : |x.ofLp i - c.ofLp i| ≤ δ / 2 := by
      have h1 : ‖x - c‖ ≤ δ / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hxc
      exact (PiLp.norm_apply_le (x - c) i).trans h1
    have habs := abs_le.mp hdist_i
    have hxi := hxk i
    have h1 : (m i : ℝ) - 3 / 2 < (k i : ℝ) := by
      have hmul : ((m i : ℝ) - 1 / 2) * δ < ((k i : ℝ) + 1) * δ := by linarith
      have hdiv := (mul_lt_mul_iff_left₀ hδ).mp hmul
      linarith
    have h2 : (k i : ℝ) < (m i : ℝ) + 3 / 2 := by
      have hmul : (k i : ℝ) * δ < ((m i : ℝ) + 3 / 2) * δ := by linarith
      exact (mul_lt_mul_iff_left₀ hδ).mp hmul
    have hk_lo : m i - 1 ≤ k i := by
      have hlt_int : m i - 2 < k i := by
        exact_mod_cast (by push_cast; linarith : ((m i - 2 : ℤ) : ℝ) < (k i : ℝ))
      omega
    have hk_hi : k i ≤ m i + 1 := by
      have hlt_int : k i < m i + 2 := by
        exact_mod_cast (by push_cast; linarith : (k i : ℝ) < ((m i + 2 : ℤ) : ℝ))
      omega
    exact ⟨hk_lo, hk_hi⟩
  have hcard : (Set.pi Set.univ fun i ↦ Set.Icc (m i - 1) (m i + 1)).encard = 3 ^ n := by
    rw [Set.encard_pi_eq_prod_encard]
    have heach : ∀ i : Fin n, (Set.Icc (m i - 1) (m i + 1)).encard = 3 := fun i ↦ by
      have hset : Set.Icc (m i - 1) (m i + 1) = {m i - 1, m i, m i + 1} := by
        ext z
        simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
        omega
      have hn1 : m i - 1 ∉ ({m i, m i + 1} : Set ℤ) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        omega
      have hn2 : m i ∉ ({m i + 1} : Set ℤ) := by
        simp only [Set.mem_singleton_iff]
        omega
      rw [hset, Set.encard_insert_of_notMem hn1, Set.encard_insert_of_notMem hn2,
        Set.encard_singleton]
      norm_num
    simp_rw [heach, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (Set.encard_le_encard hsub).trans_eq hcard

private lemma encard_biUnion_finset_le {α β : Type*} (F : Finset β) (f : β → Set α) :
    (⋃ b ∈ F, f b).encard ≤ ∑ b ∈ F, (f b).encard := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert b F hb ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hb]
    exact (Set.encard_union_le _ _).trans (add_le_add le_rfl ih)

/-- Extended cardinality bound: for $S \subseteq A$ and $\delta > 0$, the number of $\delta$-grid
boxes occupied by $S$ is at most $3^n \cdot N^{\mathrm{ext}}_{\delta/2}(A)$. -/
theorem occupiedGridBoxes_encard_le_mul_externalCoveringNumber {n : ℕ} {δ : ℝ}
    {S A : Set (EuclideanSpace ℝ (Fin n))} (hδ : 0 < δ) (hSA : S ⊆ A) :
    (occupiedGridBoxes n δ S).encard ≤
      3 ^ n * Metric.externalCoveringNumber (Real.toNNReal (δ / 2)) A := by
  by_cases htop : Metric.externalCoveringNumber (Real.toNNReal (δ / 2)) A = ⊤
  · have h1 : (1 : ℕ∞) ≤ 3 ^ n := one_le_pow₀ (by norm_num : (1 : ℕ∞) ≤ 3)
    rw [htop]
    exact le_top.trans ((one_mul (⊤ : ℕ∞)).symm.trans_le (mul_le_mul_of_nonneg_right h1 zero_le))
  · simp only [Metric.externalCoveringNumber, iInf_eq_top, Set.encard_eq_top_iff,
      not_forall, not_infinite] at htop
    obtain ⟨D, hD_cov, hD_fin⟩ := htop
    have hD_exists : ∃ E : Set (EuclideanSpace ℝ (Fin n)),
        E.Finite ∧ Metric.IsCover (Real.toNNReal (δ / 2)) A E ∧
          E.encard = Metric.externalCoveringNumber (Real.toNNReal (δ / 2)) A := by
      have : Nonempty {E : Set (EuclideanSpace ℝ (Fin n)) //
          Metric.IsCover (Real.toNNReal (δ / 2)) A E} := ⟨⟨D, hD_cov⟩⟩
      obtain ⟨E, hE⟩ := ENat.exists_eq_iInf
        (fun E : {E : Set (EuclideanSpace ℝ (Fin n)) //
          Metric.IsCover (Real.toNNReal (δ / 2)) A E} ↦ (E.1).encard)
      have hE_fin : (E.1).Finite := by
        refine Set.encard_lt_top_iff.mp ?_
        simp only [hE, iInf_lt_top, Set.encard_lt_top_iff, Subtype.exists, exists_prop]
        exact ⟨D, hD_cov, hD_fin⟩
      refine ⟨E.1, hE_fin, E.2, ?_⟩
      rw [hE]
      simp_rw [iInf_subtype]
      rfl
    obtain ⟨E, hE_fin, hE_cov, hE_card⟩ := hD_exists
    have hsub : occupiedGridBoxes n δ S ⊆
        ⋃ c ∈ hE_fin.toFinset,
          {k : Fin n → ℤ | (Metric.closedBall c (δ / 2) ∩ gridBox n δ k).Nonempty} := by
      rintro k ⟨x, hxS, hxk⟩
      rw [Metric.isCover_iff_subset_iUnion_closedBall] at hE_cov
      rcases mem_iUnion₂.mp (hE_cov (hSA hxS)) with ⟨c, hcE, hxc⟩
      rw [Real.coe_toNNReal _ (half_pos hδ).le] at hxc
      exact mem_iUnion₂.mpr ⟨c, hE_fin.mem_toFinset.mpr hcE, ⟨x, hxc, hxk⟩⟩
    calc
      (occupiedGridBoxes n δ S).encard
        ≤ (⋃ c ∈ hE_fin.toFinset,
            {k : Fin n → ℤ | (Metric.closedBall c (δ / 2) ∩ gridBox n δ k).Nonempty}).encard :=
          Set.encard_le_encard hsub
      _ ≤ ∑ c ∈ hE_fin.toFinset,
            {k : Fin n → ℤ | (Metric.closedBall c (δ / 2) ∩ gridBox n δ k).Nonempty}.encard :=
          encard_biUnion_finset_le _ _
      _ ≤ ∑ _c ∈ hE_fin.toFinset, (3 : ℕ∞) ^ n :=
          Finset.sum_le_sum fun c _ ↦ encard_closedBall_gridBoxes_le hδ c
      _ = (hE_fin.toFinset.card : ℕ∞) * (3 : ℕ∞) ^ n := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = 3 ^ n * Metric.externalCoveringNumber (Real.toNNReal (δ / 2)) A := by
          rw [mul_comm, ← hE_card, hE_fin.encard_eq_coe_toFinset_card]

/-- For $S \subseteq A$ and $\delta > 0$, the cardinality of the $\delta$-grid boxes occupied by
$S$ is at most $3^n \cdot N^{\mathrm{ext}}_{\delta/2}(A)$. -/
theorem occupiedGridBoxes_ncard_le_mul_externalCoveringNumber {n : ℕ} {δ : ℝ}
    {S A : Set (EuclideanSpace ℝ (Fin n))} (hδ : 0 < δ) (hSA : S ⊆ A) :
    ((occupiedGridBoxes n δ S).ncard : ℕ∞) ≤
      3 ^ n * Metric.externalCoveringNumber (Real.toNNReal (δ / 2)) A :=
  (Set.ncard_le_encard _).trans (occupiedGridBoxes_encard_le_mul_externalCoveringNumber hδ hSA)

/-- For $S \subseteq A$ and $\delta > 0$, the cardinality of the $\delta$-grid boxes occupied by
$S$ is at most $3^n \cdot N_{\delta/2}(A)$. -/
theorem occupiedGridBoxes_ncard_le_mul_coveringNumber {n : ℕ} {δ : ℝ}
    {S A : Set (EuclideanSpace ℝ (Fin n))} (hδ : 0 < δ) (hSA : S ⊆ A) :
    ((occupiedGridBoxes n δ S).ncard : ℕ∞) ≤
      3 ^ n * Metric.coveringNumber (Real.toNNReal (δ / 2)) A :=
  (occupiedGridBoxes_ncard_le_mul_externalCoveringNumber hδ hSA).trans
    (mul_le_mul_of_nonneg_left
      (Metric.externalCoveringNumber_le_coveringNumber (Real.toNNReal (δ / 2)) A) zero_le)

/-- For a bounded set $S \subseteq \mathbb{R}^n$ and $\delta > 0$, the internal
$(\sqrt{n}\delta)$-covering number of $S$ is bounded above by the number of $\delta$-grid boxes
occupied by $S$. -/
theorem coveringNumber_le_occupiedGridBoxes_ncard {n : ℕ} {δ : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hδ : 0 < δ) (hS : Bornology.IsBounded S) :
    Metric.coveringNumber (Real.toNNReal (Real.sqrt n * δ)) S ≤
      (occupiedGridBoxes n δ S).ncard := by
  classical
  have hfin : (occupiedGridBoxes n δ S).Finite := occupiedGridBoxes_finite_of_isBounded hδ hS
  choose rep hrep_mem hrep_box using fun k : occupiedGridBoxes n δ S ↦
    (k.2 : (S ∩ gridBox n δ k.1).Nonempty)
  let D : Set (EuclideanSpace ℝ (Fin n)) := Set.range rep
  have hDS : D ⊆ S := Set.range_subset_iff.mpr hrep_mem
  have hD_cov : Metric.IsCover (Real.toNNReal (Real.sqrt n * δ)) S D := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    intro x hxS
    have hx_univ : x ∈ ⋃ k : Fin n → ℤ, gridBox n δ k := by
      rw [iUnion_gridBox hδ]
      trivial
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx_univ
    have hk_occ : k ∈ occupiedGridBoxes n δ S := ⟨x, hxS, hxk⟩
    refine mem_iUnion₂.mpr ⟨rep ⟨k, hk_occ⟩, Set.mem_range_self _, ?_⟩
    rw [Metric.mem_closedBall, Real.coe_toNNReal _ (mul_nonneg (Real.sqrt_nonneg n) hδ.le)]
    exact dist_le_of_mem_gridBox hxk (hrep_box ⟨k, hk_occ⟩)
  have hD_enc : D.encard ≤ (occupiedGridBoxes n δ S).encard := by
    have hD_eq : D = rep '' Set.univ := Set.image_univ.symm
    have hcard_univ : (Set.univ : Set (occupiedGridBoxes n δ S)).encard =
        (occupiedGridBoxes n δ S).encard := by
      have hval : (Subtype.val : occupiedGridBoxes n δ S → Fin n → ℤ) '' Set.univ =
          occupiedGridBoxes n δ S := Set.image_univ.trans Subtype.range_val
      exact (Subtype.val_injective.injOn.encard_image).symm.trans (congrArg Set.encard hval)
    rw [hD_eq]
    exact (Set.encard_image_le rep Set.univ).trans_eq hcard_univ
  exact (hD_cov.coveringNumber_le_encard hDS).trans (hD_enc.trans_eq hfin.cast_ncard_eq.symm)

/-- For a bounded set $S \subseteq \mathbb{R}^n$, $\delta > 0$, and $r > \sqrt{n}\delta$, the
$r$-packing number of $S$ is bounded above by the number of $\delta$-grid boxes occupied by $S$. -/
theorem packingNumber_le_occupiedGridBoxes_ncard {n : ℕ} {δ r : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hδ : 0 < δ) (hS : Bornology.IsBounded S)
    (hr : Real.sqrt n * δ < r) :
    Metric.packingNumber (Real.toNNReal r) S ≤ (occupiedGridBoxes n δ S).ncard := by
  have hfin : (occupiedGridBoxes n δ S).Finite := occupiedGridBoxes_finite_of_isBounded hδ hS
  rw [Metric.packingNumber]
  refine iSup₂_le fun D hDS ↦ iSup_le fun hD_sep ↦ ?_
  have hr_pos : 0 < r := (mul_nonneg (Real.sqrt_nonneg n) hδ.le).trans_lt hr
  have hx_box : ∀ x ∈ S, ∃ k ∈ occupiedGridBoxes n δ S, x ∈ gridBox n δ k := by
    intro x hxS
    have hx_univ : x ∈ ⋃ k : Fin n → ℤ, gridBox n δ k := by
      rw [iUnion_gridBox hδ]
      trivial
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx_univ
    exact ⟨k, ⟨x, hxS, hxk⟩, hxk⟩
  choose idx hidx_occ hidx_box using fun x : D ↦ hx_box x.1 (hDS x.2)
  have hidx_inj : Function.Injective idx := by
    intro x y hxy
    by_contra hne
    have hsep := hD_sep x.2 y.2 (fun heq ↦ hne (Subtype.ext heq))
    have hdist_le : dist x.1 y.1 ≤ Real.sqrt n * δ :=
      dist_le_of_mem_gridBox (hidx_box x) (hxy ▸ hidx_box y)
    have hed_le : edist x.1 y.1 ≤ (Real.toNNReal r : ℝ≥0∞) := by
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal r hr_pos.le]
      exact ENNReal.ofReal_le_ofReal (hdist_le.trans hr.le)
    exact (lt_of_lt_of_le hsep hed_le).false
  let idx' : D → occupiedGridBoxes n δ S := fun x ↦ ⟨idx x, hidx_occ x⟩
  have hidx'_inj : Function.Injective idx' := fun x y h ↦
    hidx_inj (congrArg Subtype.val h)
  have hcard : D.encard ≤ (occupiedGridBoxes n δ S).encard :=
    Function.Embedding.encard_le ⟨idx', hidx'_inj⟩
  exact hcard.trans_eq hfin.cast_ncard_eq.symm

end GridBoxes

end Papers.arxiv_1912_01523

end
