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

public import Papers.arxiv_1912_01523.GridBoxes

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Compact Dipole Kakeya Sets with Small Lower Box Dimension and Zero Hausdorff Dimension

This module formalizes Sections 4.1–4.2 and the general-dimension upper-bound construction of Pablo
Shmerkin and Han Yu, *On sets containing a unit distance in every direction* (`arXiv:1912.01523`,
Discrete Analysis 2021:5, DOI `10.19086/da.22058`), constructing compact dipole Kakeya sets
`lowerBoxConstruction n` ($n \ge 2$) with
$\underline{\dim}_{\mathrm{B}}(\mathrm{lowerBoxConstruction}\, n) \le n(n - 1) / (2n - 1)$ and
$\dim_{\mathrm{H}}(\mathrm{lowerBoxConstruction}\, n) = 0$.

## Main declarations

- `Papers.arxiv_1912_01523.lowerBoxScale`, `Papers.arxiv_1912_01523.capPartitionPoints`,
  `Papers.arxiv_1912_01523.transferredCap`, `Papers.arxiv_1912_01523.lowerBoxCaps`,
  `Papers.arxiv_1912_01523.lowerBoxPoints`, `Papers.arxiv_1912_01523.lowerBoxConstruction`.
- `Papers.arxiv_1912_01523.isCompact_lowerBoxConstruction`,
  `Papers.arxiv_1912_01523.isDipoleKakeyaSet_lowerBoxConstruction`,
  `Papers.arxiv_1912_01523.lowerBoxDim_lowerBoxConstruction_le`,
  `Papers.arxiv_1912_01523.lowerBoxDim_planarLowerBoxConstruction_le`,
  `Papers.arxiv_1912_01523.dimH_lowerBoxConstruction_eq_zero`.

## Source correspondence

- Section 1 (, part 3), Section 4.1, and
  Section 4.2.

## Formalization Notes

None.
-/

public section

open Bornology Filter MeasureTheory Set
open scoped ENNReal Function NNReal Pointwise Topology

namespace Papers.arxiv_1912_01523

private abbrev ESpace (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### 1. Super-Exponential Scale Sequence -/

/-- Super-exponentially decaying scale sequence $\delta_k = 2^{-2^{k^2}}$. -/
noncomputable def lowerBoxScale (k : ℕ) : ℝ := (2 : ℝ) ^ (-(2 ^ (k ^ 2) : ℝ))

/-- Definitional unfolding of `lowerBoxScale`. -/
theorem lowerBoxScale_def (k : ℕ) : lowerBoxScale k = (2 : ℝ) ^ (-(2 ^ (k ^ 2) : ℝ)) := by
  unfold lowerBoxScale; rfl

private lemma lowerBoxScale_eq_inv_pow (k : ℕ) : lowerBoxScale k = ((2 : ℝ) ^ (2 ^ (k ^ 2)))⁻¹ := by
  rw [lowerBoxScale_def, Real.rpow_neg zero_le_two,
    show (2 ^ (k ^ 2) : ℝ) = ((2 ^ (k ^ 2) : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]

/-- Every scale $\delta_k = 2^{-2^{k^2}}$ is strictly positive. -/
theorem lowerBoxScale_pos (k : ℕ) : 0 < lowerBoxScale k := by
  rw [lowerBoxScale_eq_inv_pow]; positivity

/-- Every scale $\delta_k = 2^{-2^{k^2}}$ satisfies $\delta_k \le 1 / 2$. -/
theorem lowerBoxScale_le_one_half (k : ℕ) : lowerBoxScale k ≤ 1 / 2 := by
  rw [lowerBoxScale_eq_inv_pow, one_div]
  exact inv_anti₀ zero_lt_two
    (by simpa using pow_le_pow_right₀ one_le_two (Nat.one_le_pow (k ^ 2) 2 (by omega)))

private lemma two_mul_add_two_le_two_pow : ∀ k : ℕ, 2 * k + 2 ≤ 2 ^ (2 * k + 1)
  | 0 => by norm_num
  | m + 1 => by
    have : 2 ^ (2 * (m + 1) + 1) = 4 * 2 ^ (2 * m + 1) := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add]; ring
    have := two_mul_add_two_le_two_pow m; omega

/-- Super-exponential decay step: $\delta_{k + 1} \le \delta_k^{2k + 1}$ for all
$k \in \mathbb{N}$. -/
theorem lowerBoxScale_succ_le_pow (k : ℕ) :
    lowerBoxScale (k + 1) ≤ lowerBoxScale k ^ (2 * k + 1) := by
  have heq : lowerBoxScale (k + 1) = lowerBoxScale k ^ (2 ^ (2 * k + 1)) := by
    rw [lowerBoxScale_eq_inv_pow (k + 1), lowerBoxScale_eq_inv_pow k, inv_pow, ← pow_mul,
      show (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) by ring, pow_add]
  exact heq ▸ pow_le_pow_of_le_one (lowerBoxScale_pos k).le
    ((lowerBoxScale_le_one_half k).trans (by norm_num))
    ((by omega : 2 * k + 1 ≤ 2 * k + 2).trans (two_mul_add_two_le_two_pow k))

private lemma lowerBoxScale_succ_le_half : ∀ k : ℕ, lowerBoxScale (k + 1) ≤ lowerBoxScale k / 2
  | 0 => by norm_num [lowerBoxScale_eq_inv_pow]
  | m + 1 => by
    have hpow := (lowerBoxScale_succ_le_pow (m + 1)).trans (pow_le_pow_of_le_one
      (lowerBoxScale_pos _).le ((lowerBoxScale_le_one_half _).trans (by norm_num))
      (by omega : 2 ≤ 2 * (m + 1) + 1))
    nlinarith [lowerBoxScale_pos (m + 1), lowerBoxScale_le_one_half (m + 1)]

private lemma tendsto_lowerBoxScale_zero : Tendsto lowerBoxScale atTop (𝓝 0) := by
  refine squeeze_zero (fun k ↦ (lowerBoxScale_pos k).le) (fun k ↦ ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  induction k with
  | zero => exact (lowerBoxScale_le_one_half 0).trans (by norm_num)
  | succ m ih => exact (lowerBoxScale_succ_le_half m).trans (by rw [pow_succ]; linarith)

/-! ### 2. Spherical-Cap Partition, Point-Reflected Transfer, and Inductive Stages -/

/-- Finite maximal $\delta$-separated subset $\mathcal{P}(E, \delta)$ of
$E \subseteq \mathbb{R}^n$. -/
noncomputable def capPartitionPoints (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ) :
    Finset (EuclideanSpace ℝ (Fin n)) := by
  classical
  exact if h : (Metric.maximalSeparatedSet (Real.toNNReal δ) E).Finite then h.toFinset else ∅

private lemma packingNumber_ne_top_of_isBounded {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {S : Set (ESpace n)} (hS : Bornology.IsBounded S) :
    Metric.packingNumber (Real.toNNReal δ) S ≠ ⊤ := by
  have hden : 0 < 2 * (Real.sqrt n + 1) := by positivity
  have hlt : Real.sqrt n * (δ / (2 * (Real.sqrt n + 1))) < δ := by
    rw [mul_div_assoc', div_lt_iff₀ hden]; nlinarith [Real.sqrt_nonneg n]
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _)
    (packingNumber_le_occupiedGridBoxes_ncard (div_pos hδ hden) hS hlt)

private lemma coe_capPartitionPoints_of_isBounded {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {E : Set (ESpace n)} (hE : Bornology.IsBounded E) :
    (capPartitionPoints n E δ : Set (ESpace n)) =
      Metric.maximalSeparatedSet (Real.toNNReal δ) E := by
  classical
  have hpack := packingNumber_ne_top_of_isBounded hδ hE
  have hfin := Set.encard_ne_top_iff.mp ((Metric.encard_maximalSeparatedSet hpack).trans_ne hpack)
  unfold capPartitionPoints; split_ifs with h; · exact Set.Finite.coe_toFinset h
  exact (h hfin).elim

private lemma capPartitionPoints_subset (n : ℕ) (E : Set (ESpace n)) (δ : ℝ) :
    (capPartitionPoints n E δ : Set (ESpace n)) ⊆ E := by
  classical
  unfold capPartitionPoints; split_ifs with h
  · rw [Set.Finite.coe_toFinset]; exact Metric.maximalSeparatedSet_subset
  · simp

private lemma exists_mem_capPartitionPoints_dist_le {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {E : Set (ESpace n)} (hE : Bornology.IsBounded E) {y : ESpace n} (hy : y ∈ E) :
    ∃ p ∈ capPartitionPoints n E δ, dist y p ≤ δ := by
  have hcov := Metric.isCover_maximalSeparatedSet (packingNumber_ne_top_of_isBounded hδ hE)
  rw [← coe_capPartitionPoints_of_isBounded hδ hE,
    Metric.isCover_iff_subset_iUnion_closedBall] at hcov
  rcases Set.mem_iUnion₂.mp (hcov hy) with ⟨p, hp, hyp⟩
  exact ⟨p, Finset.mem_coe.mp hp,
    by simpa [Metric.mem_closedBall, Real.coe_toNNReal _ hδ.le] using hyp⟩

private lemma card_capPartitionPoints_annulus_le {n : ℕ} (hn : 1 ≤ n) (c : ESpace n)
    (E : Set (ESpace n)) (hE : Bornology.IsBounded E) {ε : ℝ} (R₁ R₂ : ℝ) (hε : 0 < ε)
    (hR₁ : 0 ≤ R₁) (hR₁₂ : R₁ ≤ R₂)
    (hsub : ∀ x ∈ E, Metric.ball x (ε / 2) ⊆ Metric.ball c R₂ \ Metric.ball c R₁) :
    ((capPartitionPoints n E ε).card : ℝ) * (ε / 2) ^ n ≤ R₂ ^ n - R₁ ^ n := by
  borelize (ESpace n)
  have : Nontrivial (ESpace n) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hn)
  let F := capPartitionPoints n E ε
  have hsep : Metric.IsSeparated (Real.toNNReal ε) (F : Set (ESpace n)) :=
    coe_capPartitionPoints_of_isBounded hε hE ▸ Metric.isSeparated_maximalSeparatedSet
  have hdisj : (F : Set (ESpace n)).PairwiseDisjoint (fun x ↦ Metric.ball x (ε / 2)) :=
    fun x hx y hy hne ↦ Set.disjoint_left.mpr fun z hzx hzy ↦ by
      have hdist : dist x y < ε :=
        by linarith [Metric.mem_ball.mp hzx, Metric.mem_ball.mp hzy, dist_triangle_left x y z]
      refine (lt_of_lt_of_le (hsep hx hy hne) ?_).false
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal ε hε.le]
      exact ENNReal.ofReal_le_ofReal hdist.le
  let μ := (Module.Basis.ofVectorSpace ℝ (ESpace n)).addHaar
  let ω : ℝ≥0∞ := μ (Metric.ball 0 1)
  have hω_pos : 0 < ω := Metric.measure_ball_pos μ 0 zero_lt_one
  have hω_top : ω ≠ ⊤ := measure_ball_lt_top.ne
  have hball : ∀ (z : ESpace n) {r : ℝ}, 0 ≤ r →
      μ (Metric.ball z r) = ENNReal.ofReal (r ^ n) * ω := fun z r hr ↦ by
    simpa [μ, ω, finrank_euclideanSpace_fin] using Measure.addHaar_ball (μ := μ) z hr
  have hmeas : (∑ x ∈ F, μ (Metric.ball x (ε / 2))) ≤ μ (Metric.ball c R₂ \ Metric.ball c R₁) := by
    rw [← measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball]
    exact measure_mono (Set.iUnion₂_subset fun x hx ↦ hsub x (capPartitionPoints_subset n E ε hx))
  simp_rw [hball _ (half_pos hε).le] at hmeas
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), measure_sdiff (Metric.ball_subset_ball hR₁₂)
    measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne, hball c (hR₁.trans hR₁₂),
    hball c hR₁, ← ENNReal.sub_mul (fun _ _ ↦ hω_top),
    ← ENNReal.ofReal_sub _ (pow_nonneg hR₁ n)] at hmeas
  exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr (pow_le_pow_left₀ hR₁ hR₁₂ n))).mp
    ((ENNReal.mul_le_mul_iff_left hω_pos.ne' hω_top).mp hmeas)

private lemma nat_le_two_pow_of_mul_scale_pow_le {C A n m : ℕ}
    (h : (C : ℝ) * lowerBoxScale m ^ (n - 1) ≤ (2 : ℝ) ^ A) :
    C ≤ 2 ^ (A + (n - 1) * 2 ^ (m ^ 2)) := by
  let P : ℝ := (2 : ℝ) ^ ((n - 1) * 2 ^ (m ^ 2))
  have hP : 0 < P := by positivity
  have hinv : lowerBoxScale m ^ (n - 1) = P⁻¹ := by
    dsimp [P]; rw [lowerBoxScale_eq_inv_pow, inv_pow, ← pow_mul, mul_comm]
  have hm := mul_le_mul_of_nonneg_right (hinv ▸ h) hP.le
  rw [mul_assoc, inv_mul_cancel₀ hP.ne', mul_one, ← pow_add] at hm; exact_mod_cast hm

private lemma card_capPartitionPoints_scale_le {n : ℕ} (hn : 1 ≤ n) {c : ESpace n}
    {E : Set (ESpace n)} (hE : E ⊆ Metric.sphere c 1) (m : ℕ) :
    (capPartitionPoints n E (lowerBoxScale m)).card ≤ 2 ^ (3 * n + (n - 1) * 2 ^ (m ^ 2)) := by
  let δ := lowerBoxScale m
  have hδ0 : 0 < δ := lowerBoxScale_pos m
  have hδ2 : δ ≤ 1 / 2 := lowerBoxScale_le_one_half m
  let ρ : ℝ := δ / 2
  have hρ : 0 < ρ := half_pos hδ0
  have hR₁ : 0 ≤ 1 - ρ := by dsimp [ρ]; linarith
  have hR₂ : 1 + ρ ≤ 2 := by dsimp [ρ]; linarith
  have hvol := card_capPartitionPoints_annulus_le hn c E (Metric.isBounded_sphere.subset hE)
    (1 - ρ) (1 + ρ) hδ0 hR₁ (by linarith) fun x hx z hz ↦ by
      have hxc : dist x c = 1 := Metric.mem_sphere.mp (hE hx)
      have hzx : dist z x < ρ := Metric.mem_ball.mp hz
      exact ⟨Metric.mem_ball.mpr (by linarith [dist_triangle z x c]),
        fun hlt ↦ by linarith [Metric.mem_ball.mp hlt, dist_triangle_left x c z]⟩
  have hsum : ∑ i ∈ Finset.range n, (1 + ρ) ^ i * (1 - ρ) ^ (n - 1 - i) ≤ (2 : ℝ) ^ (2 * n) := calc
    ∑ i ∈ Finset.range n, (1 + ρ) ^ i * (1 - ρ) ^ (n - 1 - i)
        ≤ ∑ _i ∈ Finset.range n, (2 : ℝ) ^ n := Finset.sum_le_sum fun i hi ↦ by
          have h1 := (pow_le_pow_left₀ (by linarith) hR₂ i).trans
            (pow_le_pow_right₀ one_le_two (Finset.mem_range.mp hi).le)
          exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hR₁ (by linarith))
            (by positivity)).trans (by rwa [mul_one])
    _ = (n : ℝ) * (2 : ℝ) ^ n := by simp
    _ ≤ (2 : ℝ) ^ (2 * n) := by
        rw [two_mul, pow_add]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_two_pow_self.le) (by positivity)
  have hdiff : (1 + ρ) ^ n - (1 - ρ) ^ n ≤ (2 : ℝ) ^ (2 * n) * δ := by
    rw [← geom_sum₂_mul (1 + ρ) (1 - ρ) n, show (1 + ρ) - (1 - ρ) = δ by dsimp [ρ]; ring]
    exact mul_le_mul_of_nonneg_right hsum hδ0.le
  have hδn : δ ^ n = δ ^ (n - 1) * δ := by cases n with | zero => omega | succ k => simp [pow_succ]
  have hpow : ((capPartitionPoints n E δ).card : ℝ) * ρ ^ n =
      ((capPartitionPoints n E δ).card : ℝ) * δ ^ (n - 1) * δ / (2 : ℝ) ^ n := by
    dsimp [ρ]; rw [div_pow, hδn]; ring
  have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mp (hpow ▸ hvol.trans hdiff)
  exact nat_le_two_pow_of_mul_scale_pow_le (le_of_mul_le_mul_right
    (h1.trans_eq (by rw [mul_right_comm, ← pow_add, show 2 * n + n = 3 * n by omega])) hδ0)

/-- Point-reflected transferred cap
$E_p = \{p + c - y : y \in E \cap \overline{B}(p, 2\delta)\}$. -/
noncomputable def transferredCap (n : ℕ) (c p : EuclideanSpace ℝ (Fin n))
    (E : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  (fun y ↦ p + c - y) '' (E ∩ Metric.closedBall p (2 * δ))

/-- Definitional unfolding of `transferredCap`. -/
theorem transferredCap_def (n : ℕ) (c p : EuclideanSpace ℝ (Fin n))
    (E : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ) :
    transferredCap n c p E δ = (fun y ↦ p + c - y) '' (E ∩ Metric.closedBall p (2 * δ)) := by
  unfold transferredCap; rfl

/-- Inductive family $A_k$ of centered spherical caps `(c, E)` at stage $k \in \mathbb{N}$. -/
noncomputable def lowerBoxCaps (n : ℕ) :
    ℕ → Finset (EuclideanSpace ℝ (Fin n) × Set (EuclideanSpace ℝ (Fin n)))
  | 0 => {(0, Metric.sphere 0 1)}
  | k + 1 => by
      classical
      exact (lowerBoxCaps n k).biUnion fun cE ↦
        (capPartitionPoints n cE.2 (lowerBoxScale (k + 1))).image fun p ↦
          (p, transferredCap n cE.1 p cE.2 (lowerBoxScale (k + 1)))

@[simp]
private lemma lowerBoxCaps_zero (n : ℕ) : lowerBoxCaps n 0 = {(0, Metric.sphere 0 1)} := by
  unfold lowerBoxCaps; rfl

private lemma mem_lowerBoxCaps_succ {n k : ℕ} {x : ESpace n × Set (ESpace n)} :
    x ∈ lowerBoxCaps n (k + 1) ↔ ∃ cE ∈ lowerBoxCaps n k,
      ∃ p ∈ capPartitionPoints n cE.2 (lowerBoxScale (k + 1)),
        x = (p, transferredCap n cE.1 p cE.2 (lowerBoxScale (k + 1))) := by
  classical
  conv_lhs => unfold lowerBoxCaps
  simp only [Finset.mem_biUnion, Finset.mem_image, eq_comm]

/-- Finite point set $P_k \subseteq \mathbb{R}^n$ at stage $k \in \mathbb{N}$. -/
noncomputable def lowerBoxPoints (n k : ℕ) : Finset (EuclideanSpace ℝ (Fin n)) :=
  match k with
  | 0 => {0}
  | m + 1 => by
      classical
      exact (lowerBoxCaps n m).biUnion fun cE ↦ capPartitionPoints n cE.2 (lowerBoxScale (m + 1))

/-- At stage $k = 0$, $P_0 = \{0\}$. -/
@[simp]
theorem lowerBoxPoints_zero (n : ℕ) : lowerBoxPoints n 0 = {0} := by unfold lowerBoxPoints; rfl

/-- Membership in $P_{k + 1}$ unfolds to `capPartitionPoints` over `(c, E) ∈ A_k`. -/
theorem mem_lowerBoxPoints_succ {n k : ℕ} {p : EuclideanSpace ℝ (Fin n)} :
    p ∈ lowerBoxPoints n (k + 1) ↔
      ∃ cE ∈ lowerBoxCaps n k, p ∈ capPartitionPoints n cE.2 (lowerBoxScale (k + 1)) := by
  classical
  conv_lhs => unfold lowerBoxPoints
  simp only [Finset.mem_biUnion]

/-- Compact dipole Kakeya set $\overline{\bigcup_{k \in \mathbb{N}} P_k} \subseteq \mathbb{R}^n$. -/
noncomputable def lowerBoxConstruction (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  _root_.closure (⋃ k : ℕ, (lowerBoxPoints n k : Set (EuclideanSpace ℝ (Fin n))))

/-- Definitional unfolding of `lowerBoxConstruction`. -/
theorem lowerBoxConstruction_def (n : ℕ) :
    lowerBoxConstruction n =
      _root_.closure (⋃ k : ℕ, (lowerBoxPoints n k : Set (EuclideanSpace ℝ (Fin n)))) := by
  unfold lowerBoxConstruction; rfl

/-! ### 3. Compactness, Dipole Kakeya Property, and Lower Box Dimension Bound -/

private lemma lowerBoxCaps_center_mem_and_subset_sphere (n k : ℕ) :
    ∀ cE ∈ lowerBoxCaps n k, cE.1 ∈ lowerBoxPoints n k ∧ cE.2 ⊆ Metric.sphere cE.1 1 := by
  induction k with
  | zero => intro cE hcE; rw [lowerBoxCaps_zero, Finset.mem_singleton] at hcE; subst hcE; simp
  | succ m ih =>
    intro cE hcE; obtain ⟨parent, hparent, p, hp, rfl⟩ := mem_lowerBoxCaps_succ.mp hcE
    refine ⟨mem_lowerBoxPoints_succ.mpr ⟨parent, hparent, hp⟩, ?_⟩
    rintro _ ⟨y, ⟨hyE, _⟩, rfl⟩
    have hyc : ‖y - parent.1‖ = 1 :=
      by simpa [Metric.mem_sphere, dist_eq_norm] using (ih parent hparent).2 hyE
    rw [Metric.mem_sphere, dist_eq_norm, show p + parent.1 - y - p = -(y - parent.1) by abel,
      norm_neg, hyc]

private lemma exists_mem_lowerBoxPoints_dist_le_two_mul_scale {n k : ℕ} {q : ESpace n}
    (hq : q ∈ lowerBoxPoints n (k + 2)) :
    ∃ c ∈ lowerBoxPoints n k, dist q c ≤ 2 * lowerBoxScale (k + 1) := by
  obtain ⟨cE', hcE', hq_part⟩ := mem_lowerBoxPoints_succ.mp hq
  obtain ⟨cE, hcE, p, _, rfl⟩ := mem_lowerBoxCaps_succ.mp hcE'
  rcases capPartitionPoints_subset n _ _ hq_part with ⟨y, ⟨_, hyp⟩, rfl⟩
  refine ⟨cE.1, (lowerBoxCaps_center_mem_and_subset_sphere n k cE hcE).1, ?_⟩
  rw [dist_eq_norm, show p + cE.1 - y - cE.1 = -(y - p) by abel, norm_neg, ← dist_eq_norm]
  exact Metric.mem_closedBall.mp hyp

private lemma exists_mem_lowerBoxPoints_dist_le_three_mul {n m : ℕ} :
    ∀ (t : ℕ) {x : ESpace n}, x ∈ lowerBoxPoints n (m + 2 * t) →
      ∃ c ∈ lowerBoxPoints n m,
        dist x c ≤ 3 * lowerBoxScale (m + 1) - 3 * lowerBoxScale (m + 2 * t + 1)
  | 0, x, hx => ⟨x, hx, by simp⟩
  | t + 1, x, hx => by
    rw [show m + 2 * (t + 1) = (m + 2 * t) + 2 by omega] at hx
    obtain ⟨y, hy, hxy⟩ := exists_mem_lowerBoxPoints_dist_le_two_mul_scale hx
    obtain ⟨c, hc, hyc⟩ := exists_mem_lowerBoxPoints_dist_le_three_mul t hy
    refine ⟨c, hc, ?_⟩; rw [show m + 2 * (t + 1) + 1 = ((m + 2 * t + 1) + 1) + 1 by omega]
    linarith [dist_triangle x y c, lowerBoxScale_pos (m + 2 * t + 1),
      lowerBoxScale_succ_le_half (m + 2 * t + 1), lowerBoxScale_succ_le_half (m + 2 * t + 1 + 1)]

private lemma mem_stage_balls_of_mem_points {n : ℕ} (k : ℕ) {j : ℕ} {z : ESpace n}
    (hz : z ∈ lowerBoxPoints n j) :
    (∃ x ∈ (Finset.range (k + 1)).biUnion (lowerBoxPoints n),
      dist z x ≤ 3 * lowerBoxScale (k + 1)) ∨
    (∃ y ∈ lowerBoxPoints n (k + 1), dist z y ≤ 3 * lowerBoxScale (k + 2)) := by
  classical
  by_cases hj : j < k
  · exact Or.inl ⟨z, Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega), hz⟩,
      by simpa using (mul_pos zero_lt_three (lowerBoxScale_pos (k + 1))).le⟩
  · rcases Nat.even_or_odd' (j - k) with ⟨t, ht | ht⟩
    · rw [show j = k + 2 * t by omega] at hz
      obtain ⟨c, hc, hzc⟩ := exists_mem_lowerBoxPoints_dist_le_three_mul t hz
      exact Or.inl ⟨c, Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega), hc⟩,
        by linarith [lowerBoxScale_pos (k + 2 * t + 1)]⟩
    · rw [show j = (k + 1) + 2 * t by omega] at hz
      obtain ⟨y, hy, hzy⟩ := exists_mem_lowerBoxPoints_dist_le_three_mul t hz
      exact Or.inr ⟨y, hy, by linarith [lowerBoxScale_pos (k + 1 + 2 * t + 1)]⟩

private lemma card_lowerBoxCaps_and_points_le {n : ℕ} (hn : 1 ≤ n) :
    ∀ m : ℕ, (lowerBoxCaps n m).card ≤ 2 ^ (5 * n * 2 ^ (m ^ 2)) ∧
      (lowerBoxPoints n m).card ≤ 2 ^ (5 * n * 2 ^ (m ^ 2))
  | 0 => by simpa using Nat.one_le_pow (5 * n) 2 (by omega)
  | k + 1 => by
    classical
    have ih := (card_lowerBoxCaps_and_points_le hn k).1
    have hpart : ∀ cE ∈ lowerBoxCaps n k,
        (capPartitionPoints n cE.2 (lowerBoxScale (k + 1))).card ≤
          2 ^ (3 * n + (n - 1) * 2 ^ ((k + 1) ^ 2)) := fun cE hcE ↦
      card_capPartitionPoints_scale_le hn
        (lowerBoxCaps_center_mem_and_subset_sphere n k cE hcE).2 (k + 1)
    let E_k := 2 ^ (k ^ 2); let E_next := 2 ^ ((k + 1) ^ 2)
    have h2pow : 2 * E_k ≤ E_next := by
      dsimp [E_k, E_next]; rw [show (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) by ring, pow_add, mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) 2)
    have hexp_le : 5 * n * E_k + (3 * n + (n - 1) * E_next) ≤ 5 * n * E_next := by
      have h1 : 1 ≤ E_k := Nat.one_le_pow _ 2 (by omega)
      have hsplit : (4 * n + 1) * E_next + (n - 1) * E_next = 5 * n * E_next := by
        rw [← Nat.add_mul, show 4 * n + 1 + (n - 1) = 5 * n by omega]
      nlinarith
    have hmul_le : (lowerBoxCaps n k).card * 2 ^ (3 * n + (n - 1) * E_next) ≤
        2 ^ (5 * n * E_next) := (Nat.mul_le_mul_right _ ih).trans
      ((Nat.pow_add 2 _ _).symm.trans_le (Nat.pow_le_pow_right (by omega) hexp_le))
    exact ⟨(Finset.card_biUnion_le_card_mul _ _ _ fun cE hcE ↦
        Finset.card_image_le.trans (hpart cE hcE)).trans hmul_le,
      (Finset.card_biUnion_le_card_mul _ _ _ hpart).trans hmul_le⟩

private lemma card_biUnion_range_lowerBoxPoints_le {n k : ℕ} (hn : 1 ≤ n) :
    ((Finset.range k).biUnion (lowerBoxPoints n)).card ≤ k * 2 ^ (5 * n * 2 ^ ((k - 1) ^ 2)) := by
  simpa using Finset.card_biUnion_le_card_mul (Finset.range k) (lowerBoxPoints n)
    (2 ^ (5 * n * 2 ^ ((k - 1) ^ 2))) fun j hj ↦
      (card_lowerBoxCaps_and_points_le hn j).2.trans (Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
          (Nat.pow_le_pow_left (by rw [Finset.mem_range] at hj; omega) 2))))

private lemma exists_cap_sub_eq_unit {n : ℕ} :
    ∀ (k : ℕ) {u : ESpace n}, u ∈ Metric.sphere (0 : ESpace n) 1 →
      ∃ cE ∈ lowerBoxCaps n k, ∃ y ∈ cE.2, y - cE.1 = u
  | 0, u, hu => ⟨(0, Metric.sphere 0 1), by simp, u, hu, sub_zero u⟩
  | m + 1, u, hu => by
    obtain ⟨cE, hcE, y, hy, hyc⟩ := exists_cap_sub_eq_unit m
      (by simpa [Metric.mem_sphere, dist_zero_right] using hu : -u ∈ Metric.sphere (0 : ESpace n) 1)
    obtain ⟨p, hp, hyp⟩ := exists_mem_capPartitionPoints_dist_le (lowerBoxScale_pos (m + 1))
      (Metric.isBounded_sphere.subset (lowerBoxCaps_center_mem_and_subset_sphere n m cE hcE).2) hy
    refine ⟨(p, transferredCap n cE.1 p cE.2 (lowerBoxScale (m + 1))),
      mem_lowerBoxCaps_succ.mpr ⟨cE, hcE, p, hp, rfl⟩, p + cE.1 - y,
      ⟨y, ⟨hy, Metric.mem_closedBall.mpr (by linarith [lowerBoxScale_pos (m + 1)])⟩, rfl⟩, ?_⟩
    rw [show p + cE.1 - y - p = -(y - cE.1) by abel, hyc, neg_neg]

private lemma le_two_pow_sub_one_sq {k : ℕ} (hk : 2 ≤ k) : k ≤ 2 ^ ((k - 1) ^ 2) := by
  have hlt : k ≤ 2 ^ (k - 1) := by have := @Nat.lt_two_pow_self (k - 1); omega
  exact hlt.trans (Nat.pow_le_pow_right (by omega) (Nat.le_self_pow (by omega) _))

private lemma add_mul_prev_le_mul_curr {j : ℕ} (hj : 2 ≤ j) {A B η : ℝ} (hA : 0 ≤ A) (hη : 0 ≤ η)
    (hAB : A + B ≤ 2 * η * (j : ℝ)) :
    A + B * (2 ^ ((j - 1) ^ 2) : ℕ) ≤ η * (2 ^ (j ^ 2) : ℕ) := by
  let E_prev : ℕ := 2 ^ ((j - 1) ^ 2); let E_curr : ℕ := 2 ^ (j ^ 2)
  have hpow : 2 * j ≤ 2 ^ (2 * j - 1) := by
    have h := two_mul_add_two_le_two_pow (j - 1)
    rwa [show 2 * (j - 1) + 2 = 2 * j by omega, show 2 * (j - 1) + 1 = 2 * j - 1 by omega] at h
  have heq : E_curr = 2 ^ (2 * j - 1) * E_prev := by
    dsimp [E_curr, E_prev]; rw [← pow_add]; congr 1
    conv_lhs => rw [(Nat.sub_add_cancel (by omega : 1 ≤ j)).symm]
    ring_nf; omega
  have hE1 : (1 : ℝ) ≤ (E_prev : ℝ) := by exact_mod_cast Nat.one_le_pow _ 2 (by omega)
  have hE2 : 2 * (j : ℝ) * (E_prev : ℝ) ≤ (E_curr : ℝ) :=
    by exact_mod_cast (heq ▸ Nat.mul_le_mul_right E_prev hpow : 2 * j * E_prev ≤ E_curr)
  have hmul := mul_le_mul_of_nonneg_right hAB (by positivity : (0 : ℝ) ≤ E_prev)
  change A + B * (E_prev : ℝ) ≤ η * (E_curr : ℝ); nlinarith

private lemma coveringNumber_two_mul_le_rpow {n N : ℕ} {S : Set (ESpace n)}
    {D : Finset (ESpace n)} {r : ℝ} (E : ℝ) {s : ℝ≥0} (hr : 0 < r)
    (hcov : ∀ z ∈ S, ∃ q ∈ D, dist z q ≤ r) (hcard : D.card ≤ 2 ^ N)
    (hexp : (N : ℝ) ≤ E) (hinv : (2 * r)⁻¹ ^ (s : ℝ) = (2 : ℝ) ^ E) :
    (Metric.coveringNumber (Real.toNNReal (2 * r)) S : ℝ≥0∞) ≤
      ↑((1 : ℝ≥0) * (Real.toNNReal (2 * r))⁻¹ ^ (s : ℝ)) := by
  have hisCov : Metric.IsCover (Real.toNNReal r) S (D : Set (ESpace n)) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]; intro z hz; obtain ⟨q, hq, hzq⟩ := hcov z hz
    exact Set.mem_iUnion₂.mpr ⟨q, Finset.mem_coe.mpr hq,
      Metric.mem_closedBall.mpr (by rwa [Real.coe_toNNReal r hr.le])⟩
  have h2r : Real.toNNReal (2 * r) = 2 * Real.toNNReal r := by
    ext; simp [Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * r), Real.coe_toNNReal _ hr.le]
  have hcov_nat : Metric.coveringNumber (Real.toNNReal (2 * r)) S ≤ D.card := calc
    Metric.coveringNumber (Real.toNNReal (2 * r)) S
        ≤ Metric.externalCoveringNumber (Real.toNNReal r) S :=
          h2r ▸ Metric.coveringNumber_two_mul_le_externalCoveringNumber _ _
    _ ≤ (D : Set (ESpace n)).encard := hisCov.externalCoveringNumber_le_encard
    _ = D.card := Set.encard_coe_eq_coe_finsetCard D
  have hbound : (D.card : ℝ≥0) ≤ 1 * (Real.toNNReal (2 * r))⁻¹ ^ (s : ℝ) := by
    rw [one_mul, ← NNReal.coe_le_coe, NNReal.coe_rpow, NNReal.coe_inv,
      Real.coe_toNNReal _ (by positivity), hinv]
    exact ((Nat.cast_le (α := ℝ)).mpr hcard).trans (by
      push_cast; rw [← Real.rpow_natCast (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
  have hcov_enn : (Metric.coveringNumber (Real.toNNReal (2 * r)) S : ℝ≥0∞) ≤ (D.card : ℝ≥0∞) :=
    by simpa using ENat.toENNReal_mono hcov_nat
  exact hcov_enn.trans (by simpa using ENNReal.coe_le_coe.mpr hbound)

private lemma card_grid_closedBall_le {n k : ℕ} (hn : 2 ≤ n) (c : ESpace n) :
    let r : ℝ := lowerBoxScale k ^ ((2 * (n : ℝ) - 1) / (n : ℝ))
    (capPartitionPoints n (Metric.closedBall c (2 * lowerBoxScale k)) (r / 2)).card ≤
      2 ^ (4 * n + (n - 1) * 2 ^ (k ^ 2)) := by
  intro r
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_two : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hδ : 0 < lowerBoxScale k := lowerBoxScale_pos k
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hδ _
  have hr_le : r ≤ lowerBoxScale k := by
    have hexp : 1 ≤ (2 * (n : ℝ) - 1) / (n : ℝ) := (one_le_div hn_pos).mpr (by linarith)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hδ
      ((lowerBoxScale_le_one_half k).trans (by norm_num)) hexp
  let B := Metric.closedBall c (2 * lowerBoxScale k)
  have hvol := (card_capPartitionPoints_annulus_le hn1 c B Metric.isBounded_closedBall
    0 (2 * lowerBoxScale k + r / 2 / 2) (half_pos hr_pos) le_rfl (by positivity) fun x hx z hz ↦ by
      have hxc := Metric.mem_closedBall.mp hx; have hzx := Metric.mem_ball.mp hz
      exact ⟨Metric.mem_ball.mpr (by linarith [dist_triangle z x c]), by simp⟩).trans
    (sub_le_self _ (pow_nonneg le_rfl n))
  have hr_pow : r ^ n = lowerBoxScale k ^ (n - 1) * lowerBoxScale k ^ n := by
    dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le, div_mul_cancel₀ _ hn_pos.ne',
      ← show ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; rfl,
      Real.rpow_natCast, show 2 * n - 1 = (n - 1) + n by omega, pow_add]
  have hq : ((capPartitionPoints n B (r / 2)).card : ℝ) * (r / 2 / 2) ^ n =
      ((capPartitionPoints n B (r / 2)).card : ℝ) *
        lowerBoxScale k ^ (n - 1) * lowerBoxScale k ^ n / 4 ^ n := by
    rw [div_div, show (2 : ℝ) * 2 = 4 by norm_num, div_pow, hr_pow]; ring
  have hrad : (2 * lowerBoxScale k + r / 2 / 2) ^ n ≤ (4 : ℝ) ^ n * lowerBoxScale k ^ n := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) n
  have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ n)).mp (hq ▸ hvol.trans hrad)
  rw [mul_right_comm ((4 : ℝ) ^ n), ← mul_pow 4 4,
    show (4 : ℝ) * 4 = (2 : ℝ) ^ 4 by norm_num, ← pow_mul] at h1
  exact nat_le_two_pow_of_mul_scale_pow_le (le_of_mul_le_mul_right h1 (pow_pos hδ n))

private theorem lowerBoxConstruction_core {n : ℕ} (hn : 2 ≤ n) :
    IsCompact (lowerBoxConstruction n) ∧ IsDipoleKakeyaSet n (lowerBoxConstruction n) ∧
      Metric.lowerBoxDim (lowerBoxConstruction n) ≤
        ((n * (n - 1) : ℕ) : ℝ≥0∞) / ((2 * n - 1 : ℕ) : ℝ≥0∞) := by
  classical
  let P : Set (ESpace n) := ⋃ j : ℕ, (lowerBoxPoints n j : Set (ESpace n))
  have hP_bdd : Bornology.IsBounded P := by
    refine (((((Finset.range 1).biUnion (lowerBoxPoints n)).finite_toSet.isCompact_biUnion
      fun x _ ↦ ProperSpace.isCompact_closedBall x (3 * lowerBoxScale 1)).union
      ((lowerBoxPoints n 1).finite_toSet.isCompact_biUnion
        fun y _ ↦ ProperSpace.isCompact_closedBall y (3 * lowerBoxScale 2))).isBounded).subset
      (Set.iUnion_subset fun j z hz ↦ ?_)
    rcases mem_stage_balls_of_mem_points 0 (Finset.mem_coe.mp hz) with ⟨x, hx, hzx⟩ | ⟨y, hy, hzy⟩
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨x, hx, Metric.mem_closedBall.mpr hzx⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨y, hy, Metric.mem_closedBall.mpr hzy⟩)
  have hcomp : IsCompact (lowerBoxConstruction n) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hP_bdd.closure
  have hdk : IsDipoleKakeyaSet n (lowerBoxConstruction n) := by
    refine isDipoleKakeyaSet_closure_of_sphere_subset_closure_sub hP_bdd fun u hu ↦
      Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := eventually_atTop.mp (tendsto_lowerBoxScale_zero.eventually (gt_mem_nhds hε))
    obtain ⟨cE, hcE, y, hy, hyc⟩ := exists_cap_sub_eq_unit k hu
    obtain ⟨p, hp, hyp⟩ := exists_mem_capPartitionPoints_dist_le (lowerBoxScale_pos (k + 1))
      (Metric.isBounded_sphere.subset (lowerBoxCaps_center_mem_and_subset_sphere n k cE hcE).2) hy
    refine ⟨p - cE.1, Set.mem_sub.mpr ⟨p, Set.mem_iUnion.mpr ⟨k + 1,
      mem_lowerBoxPoints_succ.mpr ⟨cE, hcE, hp⟩⟩, cE.1,
      Set.mem_iUnion.mpr ⟨k, (lowerBoxCaps_center_mem_and_subset_sphere n k cE hcE).1⟩, rfl⟩, ?_⟩
    rw [← hyc, dist_eq_norm, show y - cE.1 - (p - cE.1) = y - p by abel, ← dist_eq_norm]
    exact hyp.trans_lt (hk (k + 1) (Nat.le_succ k))
  refine ⟨hcomp, hdk, ?_⟩
  rw [lowerBoxConstruction_def, Metric.lowerBoxDim_closure]
  let α : ℝ≥0 := ((n * (n - 1) : ℕ) : ℝ≥0) / ((2 * n - 1 : ℕ) : ℝ≥0)
  rw [← show (α : ℝ≥0∞) = ((n * (n - 1) : ℕ) : ℝ≥0∞) / ((2 * n - 1 : ℕ) : ℝ≥0∞) by
    rw [ENNReal.coe_div (by exact_mod_cast (show 2 * n - 1 ≠ 0 by omega)),
      ENNReal.coe_natCast, ENNReal.coe_natCast]]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let s : ℝ≥0 := α + ε
  suffices hs : Metric.HasLowerBoxScaling 1 s P by
    simpa [s, ENNReal.coe_add] using Metric.lowerBoxDim_le_of_hasLowerBoxScaling hs
  refine ⟨hP_bdd, fun δ₀ hδ₀ ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_two : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have hα_real : (α : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / (2 * (n : ℝ) - 1) := by
    change (((n * (n - 1) : ℕ) : ℝ≥0) : ℝ) / (((2 * n - 1 : ℕ) : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_natCast, NNReal.coe_natCast, Nat.cast_mul, Nat.cast_sub hn1,
      Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; rfl
  let η : ℝ := (ε : ℝ) * ((2 * (n : ℝ) - 1) / (n : ℝ))
  have hη_pos : 0 < η := mul_pos (NNReal.coe_pos.mpr hε) (div_pos h2n1_pos hn_pos)
  have hs_mul : (s : ℝ) * ((2 * (n : ℝ) - 1) / (n : ℝ)) = ((n : ℝ) - 1) + η := by
    rw [NNReal.coe_add α ε, add_mul, hα_real, div_mul_div_cancel₀ h2n1_pos.ne',
      mul_div_cancel_left₀ _ hn_pos.ne']
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (((s : ℝ) + 3 + 9 * (n : ℝ)) / (2 * η))
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp
    ((by simpa using tendsto_lowerBoxScale_zero.const_mul 2 :
      Tendsto (fun k ↦ 2 * lowerBoxScale k) atTop (𝓝 0)).eventually
        (gt_mem_nhds (NNReal.coe_pos.mpr hδ₀)))
  let k : ℕ := max (max K₁ K₂) 4; have hk4 : 4 ≤ k := le_max_right _ 4
  have hδ : 0 < lowerBoxScale k := lowerBoxScale_pos k
  have hδ_half : lowerBoxScale k ≤ 1 / 2 := lowerBoxScale_le_one_half k
  let r : ℝ := lowerBoxScale k ^ ((2 * (n : ℝ) - 1) / (n : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hδ _
  have hexp1 : 1 ≤ (2 * (n : ℝ) - 1) / (n : ℝ) := (one_le_div hn_pos).mpr (by linarith)
  have hexp2 : (2 * (n : ℝ) - 1) / (n : ℝ) ≤ 2 := (div_le_iff₀ hn_pos).mpr (by linarith)
  have hr_le : r ≤ lowerBoxScale k := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hδ (hδ_half.trans (by norm_num)) hexp1
  have hδ2_le : lowerBoxScale k ^ 2 ≤ r := by
    simpa only [Real.rpow_ofNat] using
      Real.rpow_le_rpow_of_exponent_ge hδ (hδ_half.trans (by norm_num)) hexp2
  have h3δ_le : 3 * lowerBoxScale (k + 1) ≤ r / 2 := by
    have h8 := (lowerBoxScale_succ_le_pow k).trans
      (pow_le_pow_of_le_one hδ.le (hδ_half.trans (by norm_num)) (by omega : 8 ≤ 2 * k + 1))
    have h6 : lowerBoxScale k ^ 6 ≤ 1 / 64 :=
      (pow_le_pow_left₀ hδ.le hδ_half 6).trans_eq (by norm_num)
    have hprod := mul_le_mul h6 hδ2_le (by positivity) (by positivity)
    linarith [show lowerBoxScale k ^ 8 = lowerBoxScale k ^ 6 * lowerBoxScale k ^ 2 by ring]
  refine ⟨Real.toNNReal (2 * r), Real.toNNReal_pos.mpr (by positivity), ?_, ?_⟩
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hr_le zero_le_two).trans
      (hK₂ k ((le_max_right K₁ K₂).trans (le_max_left _ 4))).le
  let P_prev := lowerBoxPoints n (k - 1)
  let G : ESpace n → Finset (ESpace n) := fun c ↦
    capPartitionPoints n (Metric.closedBall c (2 * lowerBoxScale k)) (r / 2)
  let D := ((Finset.range (k + 1)).biUnion (lowerBoxPoints n)) ∪ (P_prev.biUnion G)
  let E_prev : ℕ := 2 ^ ((k - 1) ^ 2); let E_curr : ℕ := 2 ^ (k ^ 2)
  let M : ℕ := 2 ^ (4 * n + 5 * n * E_prev + (n - 1) * E_curr)
  have hk_card : (lowerBoxPoints n k).card ≤ M := by
    have hpts : (lowerBoxPoints n ((k - 1) + 1)).card ≤
        2 ^ (5 * n * E_prev + 3 * n + (n - 1) * 2 ^ ((k - 1 + 1) ^ 2)) :=
      (Finset.card_biUnion_le_card_mul _ _ _ fun cE hcE ↦ card_capPartitionPoints_scale_le hn1
        (lowerBoxCaps_center_mem_and_subset_sphere n (k - 1) cE hcE).2 _).trans
          ((Nat.mul_le_mul_right _ (card_lowerBoxCaps_and_points_le hn1 (k - 1)).1).trans_eq
            (by rw [← pow_add, ← add_assoc]))
    rw [show k - 1 + 1 = k by omega] at hpts
    exact hpts.trans (Nat.pow_le_pow_right (by omega) (by dsimp only [M, E_prev, E_curr]; omega))
  have hlt_card : ((Finset.range k).biUnion (lowerBoxPoints n)).card ≤ k * M :=
    (card_biUnion_range_lowerBoxPoints_le hn1).trans
      (Nat.mul_le_mul_left k (Nat.pow_le_pow_right (by omega)
        (by dsimp only [M, E_prev, E_curr]; omega)))
  have hG_union : (P_prev.biUnion G).card ≤ M :=
    (Finset.card_biUnion_le_card_mul P_prev G _ fun c _ ↦ card_grid_closedBall_le hn c).trans
      ((Nat.mul_le_mul_right _ (card_lowerBoxCaps_and_points_le hn1 (k - 1)).2).trans_eq
        (by dsimp only [M, E_prev, E_curr]; rw [← pow_add]; congr 1; omega))
  have hD_card : D.card ≤ 2 ^ (k + 2 + 4 * n + 5 * n * E_prev + (n - 1) * E_curr) := by
    have hsum : D.card ≤ ((lowerBoxPoints n k).card +
        ((Finset.range k).biUnion (lowerBoxPoints n)).card) + M := by
      refine (Finset.card_union_le _ _).trans (add_le_add ?_ hG_union)
      rw [Finset.range_add_one, Finset.biUnion_insert]; exact Finset.card_union_le _ _
    exact hsum.trans ((add_le_add (add_le_add hk_card hlt_card) le_rfl).trans
      ((show (M + k * M) + M ≤ 2 ^ (k + 2) * M by
          rw [show (M + k * M) + M = (k + 2) * M by ring]
          exact Nat.mul_le_mul_right M Nat.lt_two_pow_self.le).trans_eq
        (by dsimp only [M]; rw [← pow_add]; congr 1; omega)))
  refine coveringNumber_two_mul_le_rpow (-(s : ℝ) + ((n : ℝ) - 1 + η) * (E_curr : ℝ)) hr_pos
    (fun z ⟨_, ⟨j, rfl⟩, hz⟩ ↦ ?_) hD_card ?_ ?_
  · rcases mem_stage_balls_of_mem_points k (Finset.mem_coe.mp hz) with
      ⟨x, hx, hzx⟩ | ⟨y, hy, hzy⟩
    · exact ⟨x, Finset.mem_union_left _ hx, by linarith⟩
    · have hy' : y ∈ lowerBoxPoints n ((k - 1) + 2) := by rwa [show k - 1 + 2 = k + 1 by omega]
      obtain ⟨c, hc, hyc⟩ := exists_mem_lowerBoxPoints_dist_le_two_mul_scale hy'
      rw [show k - 1 + 1 = k by omega] at hyc
      obtain ⟨g, hg, hyg⟩ := exists_mem_capPartitionPoints_dist_le (half_pos hr_pos)
        Metric.isBounded_closedBall (Metric.mem_closedBall.mpr hyc)
      exact ⟨g, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, hc, hg⟩), by
        linarith [dist_triangle z y g, lowerBoxScale_succ_le_half (k + 1),
          lowerBoxScale_pos (k + 1)]⟩
  · have hk_le_E : (k : ℝ) ≤ (E_prev : ℝ) := by exact_mod_cast le_two_pow_sub_one_sq (by omega)
    have hK₁_lt : ((s : ℝ) + 2 + 4 * (n : ℝ)) + (5 * (n : ℝ) + 1) ≤ 2 * η * (k : ℝ) := by
      have hkK₁ : (K₁ : ℝ) ≤ (k : ℝ) :=
        by exact_mod_cast (le_max_left K₁ K₂).trans (le_max_left _ 4)
      nlinarith [(div_lt_iff₀ (by positivity : 0 < 2 * η)).mp hK₁]
    have hdom := add_mul_prev_le_mul_curr (by omega : 2 ≤ k) (by positivity) hη_pos.le hK₁_lt
    push_cast; rw [Nat.cast_sub hn1]; push_cast
    dsimp only [E_prev, E_curr] at hk_le_E ⊢; linarith
  · have hr_eq : r = (2 : ℝ) ^ (-(((2 * (n : ℝ) - 1) / (n : ℝ)) * (E_curr : ℝ))) := by
      dsimp [r, E_curr]; rw [lowerBoxScale_def, ← Real.rpow_mul zero_le_two]
      congr 1; push_cast; ring
    have hinv_r : r⁻¹ ^ (s : ℝ) = (2 : ℝ) ^ (((n : ℝ) - 1 + η) * (E_curr : ℝ)) := by
      rw [hr_eq, ← Real.rpow_neg zero_le_two, ← Real.rpow_mul zero_le_two]
      congr 1; rw [← hs_mul]; ring
    rw [mul_inv, Real.mul_rpow (by positivity) (by positivity), hinv_r,
      ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]
    congr 1; ring

/-- For $n \ge 2$, the set `lowerBoxConstruction n` is compact. -/
theorem isCompact_lowerBoxConstruction {n : ℕ} (hn : 2 ≤ n) : IsCompact (lowerBoxConstruction n) :=
  (lowerBoxConstruction_core hn).1

/-- For $n \ge 2$, `lowerBoxConstruction n` is a dipole Kakeya set ($A \in \mathcal{DK}_n$). -/
theorem isDipoleKakeyaSet_lowerBoxConstruction {n : ℕ} (hn : 2 ≤ n) :
    IsDipoleKakeyaSet n (lowerBoxConstruction n) := (lowerBoxConstruction_core hn).2.1

/-- For $n \ge 2$, $\underline{\dim}_{\mathrm{B}}(\mathrm{lowerBoxConstruction}\, n) \le
n(n - 1) / (2n - 1)$. -/
theorem lowerBoxDim_lowerBoxConstruction_le {n : ℕ} (hn : 2 ≤ n) :
    Metric.lowerBoxDim (lowerBoxConstruction n) ≤
      ((n * (n - 1) : ℕ) : ℝ≥0∞) / ((2 * n - 1 : ℕ) : ℝ≥0∞) := (lowerBoxConstruction_core hn).2.2

/-- In the plane $\mathbb{R}^2$, $\underline{\dim}_{\mathrm{B}}(\mathrm{lowerBoxConstruction}\, 2)
\le 2 / 3$. -/
theorem lowerBoxDim_planarLowerBoxConstruction_le :
    Metric.lowerBoxDim (lowerBoxConstruction 2) ≤ (2 / 3 : ℝ≥0∞) := by
  simpa using lowerBoxDim_lowerBoxConstruction_le (le_rfl : 2 ≤ 2)

/-! ### 4. Vanishing Hausdorff Dimension (Section 4.2) -/

/-- For $n \ge 2$, $\dim_{\mathrm{H}}(\mathrm{lowerBoxConstruction}\, n) = 0$. -/
theorem dimH_lowerBoxConstruction_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    dimH (lowerBoxConstruction n) = 0 := by
  classical
  have hn1 : 1 ≤ n := by omega
  let U : ℕ → Set (ESpace n) := fun b ↦
    ⋃ q : ℕ, (lowerBoxPoints n (b + 2 * q) : Set (ESpace n))
  have hU_bdd : ∀ b : ℕ, Bornology.IsBounded (U b) := fun b ↦
    (isCompact_lowerBoxConstruction hn).isBounded.subset
      ((Set.iUnion_subset fun q ↦ Set.subset_iUnion
        (fun k ↦ (lowerBoxPoints n k : Set (EuclideanSpace ℝ (Fin n)))) (b + 2 * q)).trans
        subset_closure)
  have hU_dim : ∀ b : ℕ, Metric.lowerBoxDim (U b) ≤ 0 := fun b ↦ by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    refine Metric.lowerBoxDim_le_of_hasLowerBoxScaling (C := 1) ⟨hU_bdd b, fun δ₀ hδ₀ ↦ ?_⟩
    have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
    obtain ⟨K₁, hK₁⟩ := exists_nat_gt ((3 * (ε : ℝ) + (5 * (n : ℝ) + 1)) / (2 * (ε : ℝ)))
    obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp
      ((by simpa using tendsto_lowerBoxScale_zero.const_mul 8 :
        Tendsto (fun k ↦ 8 * lowerBoxScale k) atTop (𝓝 0)).eventually
          (gt_mem_nhds (NNReal.coe_pos.mpr hδ₀)))
    let q : ℕ := max (max K₁ K₂) 1; let k : ℕ := b + 2 * q
    have hk2 : 2 ≤ k + 1 := by dsimp [k, q]; omega
    let r : ℝ := 4 * lowerBoxScale (k + 1)
    have hr_pos : 0 < r := mul_pos (by norm_num) (lowerBoxScale_pos (k + 1))
    refine ⟨Real.toNNReal (2 * r), Real.toNNReal_pos.mpr (by positivity), ?_, ?_⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity),
        show 2 * r = 8 * lowerBoxScale (k + 1) by dsimp [r]; ring]
      exact (hK₂ (k + 1) (by
        have : K₂ ≤ q := (le_max_right K₁ K₂).trans (le_max_left _ 1)
        dsimp [k]; omega)).le
    let D := (Finset.range (k + 1)).biUnion (lowerBoxPoints n)
    have hD_card : D.card ≤ 2 ^ ((5 * n + 1) * 2 ^ (k ^ 2)) :=
      (card_biUnion_range_lowerBoxPoints_le hn1).trans
        ((Nat.mul_le_mul_right _ ((le_two_pow_sub_one_sq hk2).trans
          Nat.lt_two_pow_self.le)).trans_eq
            (by rw [Nat.add_sub_cancel, ← pow_add]; congr 1; ring))
    refine coveringNumber_two_mul_le_rpow (-3 * (ε : ℝ) + (ε : ℝ) * (2 ^ ((k + 1) ^ 2) : ℕ))
      hr_pos (fun z ⟨_, ⟨m, rfl⟩, hz_coe⟩ ↦ ?_) hD_card ?_ ?_
    · have hz : z ∈ lowerBoxPoints n (b + 2 * m) := Finset.mem_coe.mp hz_coe
      by_cases hmq : m ≤ q
      · exact ⟨z, Finset.mem_biUnion.mpr
          ⟨b + 2 * m, Finset.mem_range.mpr (by dsimp [k]; omega), hz⟩, by simp [hr_pos.le]⟩
      · rw [show b + 2 * m = k + 2 * (m - q) by dsimp [k]; omega] at hz
        obtain ⟨c, hc, hzc⟩ := exists_mem_lowerBoxPoints_dist_le_three_mul (m - q) hz
        exact ⟨c, Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega), hc⟩, by
          linarith [lowerBoxScale_pos (k + 1), lowerBoxScale_pos (k + 2 * (m - q) + 1)]⟩
    · have hK₁_lt : 3 * (ε : ℝ) + (5 * (n : ℝ) + 1) ≤ 2 * (ε : ℝ) * ((k + 1 : ℕ) : ℝ) := by
        have hqK₁ : (K₁ : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
          have : K₁ ≤ q := (le_max_left K₁ K₂).trans (le_max_left _ 1)
          exact_mod_cast (by dsimp [k]; omega : K₁ ≤ k + 1)
        nlinarith [(div_lt_iff₀ (by positivity : 0 < 2 * (ε : ℝ))).mp hK₁]
      have hdom := add_mul_prev_le_mul_curr hk2 (by positivity) hε_pos.le hK₁_lt
      rw [Nat.add_sub_cancel] at hdom; push_cast at hdom ⊢; linarith
    · rw [show 2 * r = (2 : ℝ) ^ (3 : ℝ) * lowerBoxScale (k + 1) by dsimp [r]; norm_num; ring,
        lowerBoxScale_def, ← Real.rpow_add zero_lt_two, ← Real.rpow_neg zero_le_two,
        ← Real.rpow_mul zero_le_two]
      congr 1; push_cast; ring
  have hU_union : (⋃ j : ℕ, (lowerBoxPoints n j : Set (ESpace n))) = U 0 ∪ U 1 := by
    ext z; simp only [U, mem_iUnion, mem_union]
    refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨q, hq⟩ ↦ ⟨0 + 2 * q, hq⟩)
      fun ⟨q, hq⟩ ↦ ⟨1 + 2 * q, hq⟩⟩
    rcases Nat.even_or_odd' j with ⟨q, rfl | rfl⟩
    · exact Or.inl ⟨q, by simpa [zero_add] using hj⟩
    · exact Or.inr ⟨q, by simpa [add_comm 1 (2 * q)] using hj⟩
  rw [lowerBoxConstruction_def, hU_union, closure_union, dimH_union]
  exact le_antisymm (max_le
    ((Metric.dimH_le_lowerBoxDim _).trans (by rw [Metric.lowerBoxDim_closure]; exact hU_dim 0))
    ((Metric.dimH_le_lowerBoxDim _).trans (by rw [Metric.lowerBoxDim_closure]; exact hU_dim 1)))
    zero_le

end Papers.arxiv_1912_01523

end
