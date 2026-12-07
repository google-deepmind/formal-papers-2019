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
public import PaperLib.Analysis.TwoEndsFurstenberg.TubeGeometry

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Assouad Dimension Lower Bound for Planar Dipole Kakeya Sets

This module formalizes the Assouad dimension lower bound $\dim_{\mathrm{A}}(A) \ge 2 / 3$ for
planar dipole Kakeya sets $A \in \mathcal{DK}_2$ from Pablo Shmerkin and Han Yu, *On sets
containing a unit distance in every direction* (`arXiv:1912.01523`, Discrete Analysis 2021:5,
DOI `10.19086/da.22058`), together with reusable maximal $\delta$-separated set constructions on
bounded subsets of $\mathbb{R}^n$ and unit circle arcs and quantitative two-annuli intersection
localization in $\mathbb{R}^2$, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1912_01523.circlePoint`, `Papers.arxiv_1912_01523.unitCircleArc`:
  angular parameterization of $S^1 \subseteq \mathbb{R}^2$ and closed circular arcs, with
  `exists_maximal_separated_finset`, `exists_maximal_separated_arc`, and
  `exists_maximal_separated_sphere`.
- `Papers.arxiv_1912_01523.two_annuli_inter_covered_by_two_balls`,
  `Papers.arxiv_1912_01523.two_annuli_inter_covered_by_two_balls_of_dist_le`:
  covering the intersection of two unit annuli of width $r$ in $\mathbb{R}^2$ by two closed balls
  of radius $5 r / d + \sqrt{12 r}$, refined to $5 r / d + 20 r$ when $d \le 19 / 10$.
- `Papers.arxiv_1912_01523.gridBoxRel`, `Papers.arxiv_1912_01523.incidenceTriples`,
  `Papers.arxiv_1912_01523.card_incidenceTriples_ge_of_separated`,
  `Papers.arxiv_1912_01523.card_incidenceTriples_le_of_isAssouadHomogeneous`,
  `Papers.arxiv_1912_01523.assouadDim_ge_two_thirds`:
  $\delta$-grid dipole adjacency, incidence triples $\mathcal{I}$, Cauchy--Schwarz lower bound,
  dyadic shell upper bound under Assouad homogeneity, and the main bound
  $(2 / 3 : \mathbb{R}_{\ge 0\infty}) \le \dim_{\mathrm{A}}(A)$ for $A \in \mathcal{DK}_2$.

## Source correspondence

- Section 3 (`\mathcal{C}_\delta`, `E_\delta`): `exists_maximal_separated_finset`,
  `exists_maximal_separated_arc`, `exists_maximal_separated_sphere`,
  `two_annuli_inter_covered_by_two_balls`, `two_annuli_inter_covered_by_two_balls_of_dist_le`.
- Section 3.3 (`Assouad dimension`, , ),  (second bound):
  `gridBoxRel`, `incidenceTriples`, `card_incidenceTriples_ge_of_separated`,
  `card_incidenceTriples_le_of_isAssouadHomogeneous`, `assouadDim_ge_two_thirds`.

## Formalization Notes

None.
-/

public section

open Bornology MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_1912_01523

/-! ### 1. Unit Circle Arcs and Maximal $\delta$-Separated Finite Sets -/

section MaximalSeparated

/-- The unit vector $(\cos \theta, \sin \theta) \in \mathbb{R}^2$ at angle $\theta \in \mathbb{R}$.
-/
noncomputable def circlePoint (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

/-- Definitional unfolding of `circlePoint`. -/
theorem circlePoint_def (θ : ℝ) : circlePoint θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by
  unfold circlePoint; rfl

/-- First coordinate of `circlePoint θ`. -/
@[simp, grind =]
theorem circlePoint_apply_zero (θ : ℝ) : (circlePoint θ).ofLp 0 = Real.cos θ := by
  unfold circlePoint; rfl

/-- Second coordinate of `circlePoint θ`. -/
@[simp, grind =]
theorem circlePoint_apply_one (θ : ℝ) : (circlePoint θ).ofLp 1 = Real.sin θ := by
  unfold circlePoint; rfl

/-- Every `circlePoint θ` has Euclidean norm $1$. -/
@[simp]
theorem norm_circlePoint (θ : ℝ) : ‖circlePoint θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  change √(‖(circlePoint θ).ofLp 0‖ ^ 2 + ‖(circlePoint θ).ofLp 1‖ ^ 2) = 1
  simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]

/-- Every `circlePoint θ` lies on the unit circle $S(0, 1) \subseteq \mathbb{R}^2$. -/
theorem circlePoint_mem_sphere (θ : ℝ) :
    circlePoint θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  simp

/-- Exact chord-length identity $\|u(\theta) - u(\varphi)\| = 2 |\sin((\theta - \varphi) / 2)|$. -/
theorem dist_circlePoint_eq (θ φ : ℝ) :
    dist (circlePoint θ) (circlePoint φ) = 2 * |Real.sin ((θ - φ) / 2)| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  change √(dist ((circlePoint θ).ofLp 0) ((circlePoint φ).ofLp 0) ^ 2 +
    dist ((circlePoint θ).ofLp 1) ((circlePoint φ).ofLp 1) ^ 2) = 2 * |Real.sin ((θ - φ) / 2)|
  simp only [circlePoint_apply_zero, circlePoint_apply_one, Real.dist_eq, sq_abs]
  have htrig : (Real.cos θ - Real.cos φ) ^ 2 + (Real.sin θ - Real.sin φ) ^ 2 =
      (2 * |Real.sin ((θ - φ) / 2)|) ^ 2 := by
    rw [mul_pow, sq_abs]
    linarith [Real.cos_sq_add_sin_sq θ, Real.cos_sq_add_sin_sq φ, Real.cos_sub θ φ,
      show Real.cos (θ - φ) = Real.cos (2 * ((θ - φ) / 2)) from congrArg Real.cos (by ring),
      Real.cos_two_mul' ((θ - φ) / 2), Real.cos_sq_add_sin_sq ((θ - φ) / 2)]
  rw [htrig, Real.sqrt_sq (by positivity)]

/-- The parameterization `circlePoint` is $1$-Lipschitz:
$\mathrm{dist}(u(\theta), u(\varphi)) \le |\theta - \varphi|$. -/
theorem dist_circlePoint_le (θ φ : ℝ) : dist (circlePoint θ) (circlePoint φ) ≤ |θ - φ| := by
  rw [dist_circlePoint_eq]
  have hsin := Real.abs_sin_le_abs (x := (θ - φ) / 2)
  rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at hsin
  linarith

/-- The closed circular arc $\{u(\theta) : \theta \in [\theta_0, \theta_0 + L]\} \subseteq S^1$. -/
noncomputable def unitCircleArc (θ₀ L : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  circlePoint '' Set.Icc θ₀ (θ₀ + L)

/-- Membership characterization for `unitCircleArc`. -/
@[simp, grind =]
theorem mem_unitCircleArc_iff {θ₀ L : ℝ} {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ unitCircleArc θ₀ L ↔ ∃ θ ∈ Set.Icc θ₀ (θ₀ + L), circlePoint θ = v := by
  unfold unitCircleArc; exact Iff.rfl

/-- Definitional unfolding of `unitCircleArc`. -/
theorem unitCircleArc_def (θ₀ L : ℝ) :
    unitCircleArc θ₀ L = circlePoint '' Set.Icc θ₀ (θ₀ + L) := by
  unfold unitCircleArc; rfl

/-- Every closed circular arc `unitCircleArc θ₀ L` is contained in the unit circle $S(0, 1)$. -/
theorem unitCircleArc_subset_sphere (θ₀ L : ℝ) :
    unitCircleArc θ₀ L ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rintro _ ⟨θ, -, rfl⟩; exact circlePoint_mem_sphere θ

/-- Any two points on `unitCircleArc θ₀ L` lie at Euclidean distance at most $L$. -/
theorem dist_le_of_mem_unitCircleArc {θ₀ L : ℝ} {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ unitCircleArc θ₀ L) (hv : v ∈ unitCircleArc θ₀ L) : dist u v ≤ L := by
  rcases hu with ⟨θ₁, hθ₁, rfl⟩; rcases hv with ⟨θ₂, hθ₂, rfl⟩
  exact (dist_circlePoint_le θ₁ θ₂).trans
    (abs_le.mpr ⟨by linarith [hθ₁.1, hθ₂.2], by linarith [hθ₁.2, hθ₂.1]⟩)

/-- The full-angle arc `unitCircleArc 0 (2 * Real.pi)` equals the unit circle $S(0, 1)$. -/
theorem unitCircleArc_zero_two_pi :
    unitCircleArc 0 (2 * Real.pi) = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  refine Subset.antisymm (unitCircleArc_subset_sphere 0 (2 * Real.pi)) fun v hv ↦ ?_
  have hsq : v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 = 1 := by
    have h1 := congrArg (· ^ 2) (by simpa [Metric.mem_sphere] using hv : ‖v‖ = 1)
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two] at h1
    change √(‖v.ofLp 0‖ ^ 2 + ‖v.ofLp 1‖ ^ 2) ^ 2 = 1 ^ 2 at h1
    rw [Real.sq_sqrt (by positivity)] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  let α : ℝ := Real.arccos (v.ofLp 0)
  have hα0 : 0 ≤ α := Real.arccos_nonneg _
  have hαpi : α ≤ Real.pi := Real.arccos_le_pi _
  have hcos : Real.cos α = v.ofLp 0 :=
    Real.cos_arccos (by nlinarith [sq_nonneg (v.ofLp 1)]) (by nlinarith [sq_nonneg (v.ofLp 1)])
  have hsin : Real.sin α = |v.ofLp 1| := by
    rw [Real.sin_arccos, show 1 - v.ofLp 0 ^ 2 = v.ofLp 1 ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases hy : 0 ≤ v.ofLp 1
  · refine ⟨α, ⟨hα0, by linarith⟩, ?_⟩
    ext i; fin_cases i <;> dsimp
    · rw [circlePoint_apply_zero, hcos]
    · rw [circlePoint_apply_one, hsin, abs_of_nonneg hy]
  · push Not at hy
    refine ⟨2 * Real.pi - α, ⟨by linarith, by linarith⟩, ?_⟩
    ext i; fin_cases i <;> dsimp
    · rw [circlePoint_apply_zero, sub_eq_neg_add, Real.cos_add_two_pi, Real.cos_neg, hcos]
    · rw [circlePoint_apply_one, sub_eq_neg_add, Real.sin_add_two_pi, Real.sin_neg, hsin,
        abs_of_neg hy, neg_neg]

/-- For any bounded subset $S \subseteq \mathbb{R}^n$ and $\delta > 0$, there exists a finite
maximal $\delta$-separated subset $E_\delta \subseteq S$ such that every $s \in S$ lies within
distance $\delta$ of some $e \in E_\delta$. -/
theorem exists_maximal_separated_finset {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : Bornology.IsBounded S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ E : Finset (EuclideanSpace ℝ (Fin n)),
      (E : Set (EuclideanSpace ℝ (Fin n))) ⊆ S ∧
        Metric.IsSeparated (Real.toNNReal δ) (E : Set (EuclideanSpace ℝ (Fin n))) ∧
        ((E : Set (EuclideanSpace ℝ (Fin n))).Pairwise fun x y ↦ δ ≤ dist x y) ∧
        ∀ s ∈ S, ∃ e ∈ E, dist s e ≤ δ := by
  let ε : ℝ≥0 := Real.toNNReal δ
  have hpack_lt : Metric.packingNumber ε S < ⊤ := by
    let δ' : ℝ := δ / (2 * ((n : ℝ) + 1))
    have hδ' : 0 < δ' := div_pos hδ (by positivity)
    have hsqrt : Real.sqrt n ≤ (n : ℝ) + 1 := by
      have hsq : Real.sqrt n ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg n)]; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      nlinarith [Real.sqrt_nonneg n]
    have hlt : Real.sqrt n * δ' < δ :=
      (mul_le_mul_of_nonneg_right hsqrt hδ'.le).trans_lt
        ((show ((n : ℝ) + 1) * δ' = δ / 2 by dsimp [δ']; field_simp).trans_lt
          (half_lt_self hδ))
    exact (packingNumber_le_occupiedGridBoxes_ncard hδ' hS hlt).trans_lt (ENat.natCast_lt_top _)
  have hpack_ne : Metric.packingNumber ε S ≠ ⊤ := hpack_lt.ne
  let C : Set (EuclideanSpace ℝ (Fin n)) := Metric.maximalSeparatedSet ε S
  have hC_fin : C.Finite := by
    rw [← Set.encard_lt_top_iff, Metric.encard_maximalSeparatedSet hpack_ne]; exact hpack_lt
  have hEC : (hC_fin.toFinset : Set (EuclideanSpace ℝ (Fin n))) = C := hC_fin.coe_toFinset
  have hsep : Metric.IsSeparated ε C := Metric.isSeparated_maximalSeparatedSet
  have hpair : C.Pairwise fun x y ↦ δ ≤ dist x y := fun x hx y hy hne ↦ by
    have hlt : (ε : ℝ≥0∞) < edist x y := hsep hx hy hne
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal δ hδ.le] at hlt
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hδ.le).mp hlt).le
  have hcov := Metric.isCover_iff_subset_iUnion_closedBall.mp
    (Metric.isCover_maximalSeparatedSet hpack_ne)
  refine ⟨hC_fin.toFinset, ?_, ?_, ?_, fun s hs ↦ ?_⟩
  · rw [hEC]; exact Metric.maximalSeparatedSet_subset
  · rw [hEC]; exact hsep
  · rw [hEC]; exact hpair
  · rcases mem_iUnion₂.mp (hcov hs) with ⟨e, heC, hse⟩
    rw [Metric.mem_closedBall, Real.coe_toNNReal δ hδ.le] at hse
    exact ⟨e, hC_fin.mem_toFinset.mpr heC, hse⟩

private lemma le_pi_div_two_mul_of_sin_half_le (w δ : ℝ) (hw₀ : 0 ≤ w) (hw : w ≤ Real.pi)
    (hsin : |Real.sin (w / 2)| ≤ δ / 2) : w ≤ Real.pi / 2 * δ := by
  have hj := Real.mul_le_sin (by positivity : 0 ≤ w / 2) (by linarith : w / 2 ≤ Real.pi / 2)
  have hle : w / Real.pi ≤ δ / 2 :=
    (show w / Real.pi = 2 / Real.pi * (w / 2) by ring).trans_le
      (hj.trans ((le_abs_self _).trans hsin))
  linarith [(div_le_iff₀ Real.pi_pos).mp hle]

private lemma volume_arc_ball_preimage_le {θ₀ L φ δ : ℝ} (hL : L ≤ 2 * Real.pi)
    (hφ : φ ∈ Set.Icc θ₀ (θ₀ + L)) (hδ₀ : 0 < δ) (hδ₂ : δ < 2) :
    volume {θ ∈ Set.Icc θ₀ (θ₀ + L) | dist (circlePoint θ) (circlePoint φ) ≤ δ} ≤
      ENNReal.ofReal (Real.pi * δ) := by
  let r : ℝ := Real.pi / 2 * δ
  have hr_pos : 0 < r := by positivity
  have hr_pi : r < Real.pi := by dsimp [r]; nlinarith [Real.pi_pos]
  let I₁ : Set ℝ := Set.Icc θ₀ (φ - 2 * Real.pi + r)
  let I₀ : Set ℝ := Set.Icc (max θ₀ (φ - r)) (min (θ₀ + 2 * Real.pi) (φ + r))
  let I₂ : Set ℝ := Set.Icc (φ + 2 * Real.pi - r) (θ₀ + 2 * Real.pi)
  have hφ_2pi : φ ≤ θ₀ + 2 * Real.pi := by linarith [hφ.2]
  have hsub : {θ ∈ Set.Icc θ₀ (θ₀ + L) | dist (circlePoint θ) (circlePoint φ) ≤ δ} ⊆
      I₁ ∪ I₀ ∪ I₂ := by
    rintro θ ⟨⟨hθ_lo, hθ_hi⟩, hdist⟩
    have hθ_2pi : θ ≤ θ₀ + 2 * Real.pi := by linarith [hθ_hi]
    rw [dist_circlePoint_eq] at hdist
    have hsin : |Real.sin ((θ - φ) / 2)| ≤ δ / 2 := by linarith
    by_cases hx_mid : |θ - φ| ≤ Real.pi
    · have hsin_abs : |Real.sin (|θ - φ| / 2)| ≤ δ / 2 := by
        rcases le_or_gt 0 (θ - φ) with h0 | h0
        · rwa [abs_of_nonneg h0]
        · rwa [abs_of_neg h0, neg_div, Real.sin_neg, abs_neg]
      have habs := abs_le.mp (le_pi_div_two_mul_of_sin_half_le |θ - φ| δ
        (abs_nonneg _) hx_mid hsin_abs)
      exact Or.inl (Or.inr ⟨max_le hθ_lo (by dsimp [r]; linarith),
        le_min hθ_2pi (by dsimp [r]; linarith)⟩)
    · rcases lt_abs.mp (lt_of_not_ge hx_mid) with hx_gt | hx_lt
      · have hy := le_pi_div_two_mul_of_sin_half_le (2 * Real.pi - (θ - φ)) δ
          (by linarith [hφ.1]) (by linarith) (by
            rwa [show (2 * Real.pi - (θ - φ)) / 2 = Real.pi - (θ - φ) / 2 by ring,
              Real.sin_pi_sub])
        exact Or.inr ⟨by dsimp [r]; linarith, hθ_2pi⟩
      · have hy := le_pi_div_two_mul_of_sin_half_le (2 * Real.pi + (θ - φ)) δ
          (by linarith [hφ.1]) (by linarith) (by
            rwa [show (2 * Real.pi + (θ - φ)) / 2 = (θ - φ) / 2 + Real.pi by ring,
              Real.sin_add_pi, abs_neg])
        exact Or.inl (Or.inl ⟨hθ_lo, by dsimp [r]; linarith⟩)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add (measure_union_le _ _) le_rfl).trans ?_))
  simp only [I₁, I₀, I₂, Real.volume_Icc]
  have h2r : 2 * r = Real.pi * δ := by dsimp [r]; ring
  by_cases hleft : φ - r < θ₀
  · rw [ENNReal.ofReal_of_nonpos (by linarith : φ - 2 * Real.pi + r - θ₀ ≤ 0), zero_add,
      max_eq_left hleft.le, min_eq_right (by linarith : φ + r ≤ θ₀ + 2 * Real.pi),
      ← ENNReal.ofReal_add (by linarith [hφ.1]) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · push Not at hleft
    by_cases hright : θ₀ + 2 * Real.pi < φ + r
    · rw [ENNReal.ofReal_of_nonpos (by linarith : θ₀ + 2 * Real.pi - (φ + 2 * Real.pi - r) ≤ 0),
        add_zero, max_eq_right hleft, min_eq_left hright.le,
        ← ENNReal.ofReal_add (by linarith) (by linarith)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · push Not at hright
      rw [ENNReal.ofReal_of_nonpos (by linarith : φ - 2 * Real.pi + r - θ₀ ≤ 0), zero_add,
        ENNReal.ofReal_of_nonpos (by linarith : θ₀ + 2 * Real.pi - (φ + 2 * Real.pi - r) ≤ 0),
        add_zero, max_eq_right hleft, min_eq_right hright]
      exact ENNReal.ofReal_le_ofReal (by linarith)

/-- For $\theta_0 \in \mathbb{R}$, $0 \le L \le 2\pi$, and $\delta > 0$, there exists a finite
maximal $\delta$-separated subset $E_\delta \subseteq \mathrm{unitCircleArc}(\theta_0, L)
\subseteq S^1$ of cardinality at least $L / (4\delta)$. -/
theorem exists_maximal_separated_arc (θ₀ L : ℝ) {δ : ℝ}
    (hL₀ : 0 ≤ L) (hL : L ≤ 2 * Real.pi) (hδ₀ : 0 < δ) :
    ∃ E : Finset (EuclideanSpace ℝ (Fin 2)),
      (E : Set (EuclideanSpace ℝ (Fin 2))) ⊆ unitCircleArc θ₀ L ∧
        (E : Set (EuclideanSpace ℝ (Fin 2))) ⊆
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
        Metric.IsSeparated (Real.toNNReal δ) (E : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ((E : Set (EuclideanSpace ℝ (Fin 2))).Pairwise fun x y ↦ δ ≤ dist x y) ∧
        (∀ s ∈ unitCircleArc θ₀ L, ∃ e ∈ E, dist s e ≤ δ) ∧
        L / (4 * δ) ≤ (E.card : ℝ) := by
  obtain ⟨E, hE_sub, hE_sep, hE_pair, hE_cov⟩ := exists_maximal_separated_finset
    (Metric.isBounded_sphere.subset (unitCircleArc_subset_sphere θ₀ L)) hδ₀
  refine ⟨E, hE_sub, hE_sub.trans (unitCircleArc_subset_sphere θ₀ L), hE_sep, hE_pair, hE_cov, ?_⟩
  by_cases hδ2 : 2 ≤ δ
  · obtain ⟨e, he, -⟩ := hE_cov (circlePoint θ₀) ⟨θ₀, ⟨le_rfl, le_add_of_nonneg_right hL₀⟩, rfl⟩
    have h1 : (1 : ℝ) ≤ E.card := by exact_mod_cast Finset.one_le_card.mpr ⟨e, he⟩
    exact ((div_le_one (by positivity)).mpr (by linarith [Real.pi_le_four])).trans h1
  · push Not at hδ2
    choose φ hφ_mem hφ_eq using fun e : E ↦ hE_sub e.2
    let J : Set ℝ := Set.Icc θ₀ (θ₀ + L)
    have hJ_cov : J ⊆ ⋃ e : E, {θ ∈ J | dist (circlePoint θ) (circlePoint (φ e)) ≤ δ} :=
      fun θ hθ ↦ by
        obtain ⟨e, heE, hdist⟩ := hE_cov (circlePoint θ) ⟨θ, hθ, rfl⟩
        exact mem_iUnion.mpr ⟨⟨e, heE⟩, ⟨hθ, by simpa [hφ_eq ⟨e, heE⟩] using hdist⟩⟩
    have hvol_le : ENNReal.ofReal L ≤ ENNReal.ofReal ((E.card : ℝ) * (Real.pi * δ)) := calc
      ENNReal.ofReal L = volume J := by simp [J, Real.volume_Icc]
      _ ≤ ∑ e : E, volume {θ ∈ J | dist (circlePoint θ) (circlePoint (φ e)) ≤ δ} :=
        (measure_mono hJ_cov).trans (measure_iUnion_fintype_le volume _)
      _ ≤ ∑ _e : E, ENNReal.ofReal (Real.pi * δ) :=
        Finset.sum_le_sum fun e _ ↦ volume_arc_ball_preimage_le hL (hφ_mem e) hδ₀ hδ2
      _ = ENNReal.ofReal ((E.card : ℝ) * (Real.pi * δ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have h4 : L ≤ (E.card : ℝ) * (4 * δ) :=
      ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol_le).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right Real.pi_le_four hδ₀.le)
          (Nat.cast_nonneg _))
    exact (div_le_iff₀ (by positivity)).mpr h4

/-- For $\delta > 0$, there exists a finite maximal $\delta$-separated subset
$E_\delta \subseteq S^1$ of cardinality at least $1 / (2\delta)$. -/
theorem exists_maximal_separated_sphere {δ : ℝ} (hδ₀ : 0 < δ) :
    ∃ E : Finset (EuclideanSpace ℝ (Fin 2)),
      (E : Set (EuclideanSpace ℝ (Fin 2))) ⊆
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
        Metric.IsSeparated (Real.toNNReal δ) (E : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ((E : Set (EuclideanSpace ℝ (Fin 2))).Pairwise fun x y ↦ δ ≤ dist x y) ∧
        (∀ s ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ∃ e ∈ E, dist s e ≤ δ) ∧
        1 / (2 * δ) ≤ (E.card : ℝ) := by
  have hpi := Real.pi_gt_three
  obtain ⟨E, _, hE_sph, hE_sep, hE_pair, hE_cov, hE_card⟩ :=
    exists_maximal_separated_arc 0 (2 * Real.pi) (by positivity) le_rfl hδ₀
  rw [unitCircleArc_zero_two_pi] at hE_cov
  refine ⟨E, hE_sph, hE_sep, hE_pair, hE_cov, (?_ : 1 / (2 * δ) ≤ (2 * Real.pi) / (4 * δ)).trans
    hE_card⟩
  rw [show (1 : ℝ) / (2 * δ) = 2 / (4 * δ) by ring]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end MaximalSeparated

/-! ### 2. Planar Two-Annuli Intersection Localization -/

section TwoAnnuli

private noncomputable def perp2 (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(u.ofLp 1), u.ofLp 0]

private lemma norm_perp2_eq (u : EuclideanSpace ℝ (Fin 2)) : ‖perp2 u‖ = ‖u‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  change √(‖-(u.ofLp 1)‖ ^ 2 + ‖u.ofLp 0‖ ^ 2) = √(‖u.ofLp 0‖ ^ 2 + ‖u.ofLp 1‖ ^ 2)
  rw [norm_neg, add_comm]

private lemma inner_self_perp2 (u : EuclideanSpace ℝ (Fin 2)) : ⟪u, perp2 u⟫_ℝ = 0 := by
  simp only [perp2, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  change -(u.ofLp 1) * u.ofLp 0 + u.ofLp 0 * u.ofLp 1 = 0; ring

private lemma decomp_orthonormal_fin2 {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (w : EuclideanSpace ℝ (Fin 2)) :
    w = ⟪w, u⟫_ℝ • u + ⟪w, perp2 u⟫_ℝ • perp2 u := by
  have hu_sq : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1 := by
    have h1 := congrArg (· ^ 2) hu
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two] at h1
    change √(‖u.ofLp 0‖ ^ 2 + ‖u.ofLp 1‖ ^ 2) ^ 2 = 1 ^ 2 at h1
    rw [Real.sq_sqrt (by positivity)] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  ext i
  have h1 : ⟪w, u⟫_ℝ = w.ofLp 0 * u.ofLp 0 + w.ofLp 1 * u.ofLp 1 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]; ring
  have h2 : ⟪w, perp2 u⟫_ℝ = -(w.ofLp 0 * u.ofLp 1) + w.ofLp 1 * u.ofLp 0 := by
    simp only [perp2, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    change -(u.ofLp 1) * w.ofLp 0 + u.ofLp 0 * w.ofLp 1 = _; ring
  fin_cases i
  · change w.ofLp 0 = ⟪w, u⟫_ℝ * u.ofLp 0 + ⟪w, perp2 u⟫_ℝ * -(u.ofLp 1)
    rw [h1, h2]; linear_combination -w.ofLp 0 * hu_sq
  · change w.ofLp 1 = ⟪w, u⟫_ℝ * u.ofLp 1 + ⟪w, perp2 u⟫_ℝ * u.ofLp 0
    rw [h1, h2]; linear_combination -w.ofLp 1 * hu_sq

private lemma norm_sq_lincomb_perp2 {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (a b : ℝ) :
    ‖a • u + b • perp2 u‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have hv : ‖perp2 u‖ = 1 := (norm_perp2_eq u).trans hu
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs, sq_abs, hu, hv, real_inner_smul_left, real_inner_smul_right, inner_self_perp2]
  ring

private lemma two_annuli_core {p₁ p₂ : EuclideanSpace ℝ (Fin 2)} (hd : 0 < ‖p₂ - p₁‖)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr : r ≤ 1 / 4) :
    ∃ q₁ q₂ : EuclideanSpace ℝ (Fin 2),
      ∀ z : EuclideanSpace ℝ (Fin 2), |‖z - p₁‖ - 1| ≤ r → |‖z - p₂‖ - 1| ≤ r →
        ∃ α β : ℝ,
          |α| ≤ 2 * r / ‖p₂ - p₁‖ ∧
            |β ^ 2 - max 0 (1 - ‖p₂ - p₁‖ ^ 2 / 4)| ≤ 9 / 4 * r + α ^ 2 ∧
            min (dist z q₁) (dist z q₂) ^ 2 ≤
              α ^ 2 + (|β| - Real.sqrt (max 0 (1 - ‖p₂ - p₁‖ ^ 2 / 4))) ^ 2 ∧
            dist z q₁ ≤ 9 / 4 := by
  let d : ℝ := ‖p₂ - p₁‖
  let m : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (p₁ + p₂)
  let u : EuclideanSpace ℝ (Fin 2) := d⁻¹ • (p₂ - p₁)
  let H : ℝ := max 0 (1 - d ^ 2 / 4)
  let h : ℝ := Real.sqrt H
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), inv_mul_cancel₀ hd.ne']
  have hdu : (d / 2 : ℝ) • u = (1 / 2 : ℝ) • (p₂ - p₁) := by
    dsimp only [u]; rw [smul_smul]; congr 1; field_simp [d, hd.ne']
  refine ⟨m + h • perp2 u, m - h • perp2 u, fun z hz₁ hz₂ ↦ ?_⟩
  let α : ℝ := ⟪z - m, u⟫_ℝ
  let β : ℝ := ⟪z - m, perp2 u⟫_ℝ
  have hzm : z - m = α • u + β • perp2 u := decomp_orthonormal_fin2 hu (z - m)
  have hn1 : ‖z - p₁‖ ^ 2 = α ^ 2 + β ^ 2 + α * d + d ^ 2 / 4 := by
    have heq : z - p₁ = (α + d / 2) • u + β • perp2 u := by
      rw [show z - p₁ = (z - m) + (d / 2 : ℝ) • u by rw [hdu]; dsimp [m]; module, hzm, add_smul]
      abel
    rw [heq, norm_sq_lincomb_perp2 hu]; ring
  have hn2 : ‖z - p₂‖ ^ 2 = α ^ 2 + β ^ 2 - α * d + d ^ 2 / 4 := by
    have heq : z - p₂ = (α - d / 2) • u + β • perp2 u := by
      rw [show z - p₂ = (z - m) - (d / 2 : ℝ) • u by rw [hdu]; dsimp [m]; module, hzm, sub_smul]
      abel
    rw [heq, norm_sq_lincomb_perp2 hu]; ring
  have hzm_sq : ‖z - m‖ ^ 2 = α ^ 2 + β ^ 2 := by rw [hzm, norm_sq_lincomb_perp2 hu]
  have hq_pos : dist z (m + h • perp2 u) ^ 2 = α ^ 2 + (β - h) ^ 2 := by
    rw [dist_eq_norm, show z - (m + h • perp2 u) = α • u + (β - h) • perp2 u by
      rw [show z - (m + h • perp2 u) = (z - m) - h • perp2 u by abel, hzm, sub_smul]; abel,
      norm_sq_lincomb_perp2 hu]
  have hq_neg : dist z (m - h • perp2 u) ^ 2 = α ^ 2 + (β + h) ^ 2 := by
    rw [dist_eq_norm, show z - (m - h • perp2 u) = α • u + (β + h) • perp2 u by
      rw [show z - (m - h • perp2 u) = (z - m) + h • perp2 u by abel, hzm, add_smul]; abel,
      norm_sq_lincomb_perp2 hu]
  have hnh : ‖h • perp2 u‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), norm_perp2_eq, hu, mul_one]
    exact (Real.sqrt_le_sqrt (max_le zero_le_one (by nlinarith only [sq_nonneg d]))).trans_eq
      Real.sqrt_one
  have hdq1_le : dist z (m + h • perp2 u) ≤ ‖z - m‖ + 1 := by
    rw [dist_eq_norm, sub_add_eq_sub_sub]; linarith [norm_sub_le (z - m) (h • perp2 u)]
  have hn1_lo : (1 - r) ^ 2 ≤ ‖z - p₁‖ ^ 2 := by
    have h1 := (abs_le.mp hz₁).1; nlinarith only [h1, hr]
  have hn1_hi : ‖z - p₁‖ ^ 2 ≤ (1 + r) ^ 2 := by
    have h1 := (abs_le.mp hz₁).2; have h0 := norm_nonneg (z - p₁); nlinarith only [h1, h0]
  have hn2_lo : (1 - r) ^ 2 ≤ ‖z - p₂‖ ^ 2 := by
    have h1 := (abs_le.mp hz₂).1; nlinarith only [h1, hr]
  have hn2_hi : ‖z - p₂‖ ^ 2 ≤ (1 + r) ^ 2 := by
    have h1 := (abs_le.mp hz₂).2; have h0 := norm_nonneg (z - p₂); nlinarith only [h1, h0]
  refine ⟨α, β, ?_, ?_, ?_, ?_⟩
  · change |α| ≤ 2 * r / d
    rw [le_div_iff₀ hd, ← abs_of_pos hd, ← abs_mul]
    exact abs_le.mpr ⟨by linarith only [hn1, hn2, hn1_lo, hn2_hi],
      by linarith only [hn1, hn2, hn1_hi, hn2_lo]⟩
  · change |β ^ 2 - H| ≤ 9 / 4 * r + α ^ 2
    refine abs_le.mpr ⟨?_, ?_⟩
    · rcases le_or_gt (1 - d ^ 2 / 4) 0 with hneg | hpos
      · have hH0 : H = 0 := max_eq_left hneg
        rw [hH0]; nlinarith only [hr₀, sq_nonneg β, sq_nonneg α]
      · have hH1 : H = 1 - d ^ 2 / 4 := max_eq_right hpos.le
        rw [hH1]; nlinarith only [hn1, hn2, hn1_lo, hn2_lo, hr₀, hr]
    · have hmax : 1 - d ^ 2 / 4 ≤ H := le_max_right _ _
      nlinarith only [hn1, hn2, hn1_hi, hn2_hi, hmax, hr₀, hr, sq_nonneg α]
  · change min (dist z (m + h • perp2 u)) (dist z (m - h • perp2 u)) ^ 2 ≤ α ^ 2 + (|β| - h) ^ 2
    have hd10 : 0 ≤ dist z (m + h • perp2 u) := dist_nonneg
    have hd20 : 0 ≤ dist z (m - h • perp2 u) := dist_nonneg
    have h0 : 0 ≤ min (dist z (m + h • perp2 u)) (dist z (m - h • perp2 u)) := le_min hd10 hd20
    rcases le_or_gt 0 β with hβ0 | hβ0
    · have hm := min_le_left (dist z (m + h • perp2 u)) (dist z (m - h • perp2 u))
      exact (by nlinarith only [hm, h0] : _ ^ 2 ≤ dist z (m + h • perp2 u) ^ 2).trans_eq
        (by rw [hq_pos, abs_of_nonneg hβ0])
    · have hm := min_le_right (dist z (m + h • perp2 u)) (dist z (m - h • perp2 u))
      exact (by nlinarith only [hm, h0] : _ ^ 2 ≤ dist z (m - h • perp2 u) ^ 2).trans_eq
        (by rw [hq_neg, abs_of_neg hβ0]; ring)
  · have hnm_sq : ‖z - m‖ ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
      have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
      nlinarith only [hzm_sq, hn1, hn2, hn1_hi, hn2_hi, hr₀, hr, hd2]
    have hnm0 : 0 ≤ ‖z - m‖ := norm_nonneg _
    have hnm_le : ‖z - m‖ ≤ 5 / 4 := by nlinarith only [hnm_sq, hnm0]
    linarith only [hdq1_le, hnm_le]

/-- **Planar two-annuli intersection localization.** For $p_1, p_2 \in \mathbb{R}^2$ with
$d = \|p_2 - p_1\| > 0$ and $0 \le r \le 1 / 4$, there exist two centers
$q_1, q_2 \in \mathbb{R}^2$ such that every $z \in \mathbb{R}^2$ satisfying
$|\|z - p_1\| - 1| \le r$ and $|\|z - p_2\| - 1| \le r$ lies in the union of the two closed balls
around $q_1, q_2$ of radius $5 r / d + \sqrt{12 r}$. -/
theorem two_annuli_inter_covered_by_two_balls
    {p₁ p₂ : EuclideanSpace ℝ (Fin 2)} (hd : 0 < ‖p₂ - p₁‖) {r : ℝ} (hr₀ : 0 ≤ r)
    (hr : r ≤ 1 / 4) :
    ∃ q₁ q₂ : EuclideanSpace ℝ (Fin 2),
      ∀ z : EuclideanSpace ℝ (Fin 2),
        |‖z - p₁‖ - 1| ≤ r → |‖z - p₂‖ - 1| ≤ r →
          z ∈ Metric.closedBall q₁ (5 * r / ‖p₂ - p₁‖ + Real.sqrt (12 * r)) ∪
            Metric.closedBall q₂ (5 * r / ‖p₂ - p₁‖ + Real.sqrt (12 * r)) := by
  obtain ⟨q₁, q₂, hcore⟩ := two_annuli_core hd hr₀ hr
  refine ⟨q₁, q₂, fun z hz₁ hz₂ ↦ ?_⟩
  obtain ⟨α, β, hα_abs, hβ_diff, hmin_sq, -⟩ := hcore z hz₁ hz₂
  set d : ℝ := ‖p₂ - p₁‖
  set H : ℝ := max 0 (1 - d ^ 2 / 4)
  set h : ℝ := Real.sqrt H
  set R : ℝ := 5 * r / d + Real.sqrt (12 * r)
  have hh_sq : h ^ 2 = H := Real.sq_sqrt (le_max_left _ _)
  have hh0 : 0 ≤ h := Real.sqrt_nonneg _
  have hb0 : 0 ≤ |β| := abs_nonneg β
  have hβh_sq : (|β| - h) ^ 2 ≤ |β ^ 2 - H| := by
    rcases le_or_gt h |β| with hle | hgt
    · exact (by nlinarith only [hh0, hb0, hle] : (|β| - h) ^ 2 ≤ (|β| - h) * (|β| + h)).trans
        ((by rw [← sq_abs β, ← hh_sq]; ring : (|β| - h) * (|β| + h) = β ^ 2 - H).trans_le
          (le_abs_self _))
    · exact (by nlinarith only [hh0, hb0, hgt] : (|β| - h) ^ 2 ≤ (h - |β|) * (|β| + h)).trans
        ((by rw [← sq_abs β, ← hh_sq]; ring : (h - |β|) * (|β| + h) = -(β ^ 2 - H)).trans_le
          (neg_le_abs _))
  have hα_sq : α ^ 2 ≤ 4 * (r / d) ^ 2 := by
    have h0 : 0 ≤ 2 * r / d := div_nonneg (mul_nonneg zero_le_two hr₀) hd.le
    have ha0 : 0 ≤ |α| := abs_nonneg α
    have hsq : |α| ^ 2 ≤ (2 * r / d) ^ 2 := by nlinarith only [hα_abs, h0, ha0]
    calc α ^ 2 = |α| ^ 2 := (sq_abs α).symm
      _ ≤ (2 * r / d) ^ 2 := hsq
      _ = 4 * (r / d) ^ 2 := by ring
  have hR_sq : min (dist z q₁) (dist z q₂) ^ 2 ≤ R ^ 2 := by
    have hexp : R ^ 2 = 25 * (r / d) ^ 2 + 10 * (r / d) * Real.sqrt (12 * r) + 12 * r := by
      dsimp only [R]; linear_combination Real.sq_sqrt (by positivity : 0 ≤ 12 * r)
    have hmid : 0 ≤ 10 * (r / d) * Real.sqrt (12 * r) := by positivity
    have hrd2 : 0 ≤ (r / d) ^ 2 := sq_nonneg (r / d)
    linarith only [hmin_sq, hβh_sq, hβ_diff, hα_sq, hexp, hmid, hrd2, hr₀]
  have hmin_le : min (dist z q₁) (dist z q₂) ≤ R := by
    have hR0 : 0 ≤ R := by positivity
    have hm0 : 0 ≤ min (dist z q₁) (dist z q₂) := le_min dist_nonneg dist_nonneg
    nlinarith only [hR_sq, hR0, hm0]
  exact min_le_iff.mp hmin_le

private lemma abs_abs_sub_le_div {β h B c : ℝ} (hc : 0 < c) (hh : c ≤ h)
    (hdiff : |β ^ 2 - h ^ 2| ≤ B) : |(|β| - h)| ≤ B / c := by
  rw [le_div_iff₀ hc]
  calc |(|β| - h)| * c
      ≤ |(|β| - h)| * (|β| + h) :=
        mul_le_mul_of_nonneg_left (by linarith [abs_nonneg β]) (abs_nonneg _)
    _ = |β ^ 2 - h ^ 2| := by
        rw [← abs_of_pos (by linarith [abs_nonneg β] : 0 < |β| + h), ← abs_mul]
        congr 1; rw [← sq_abs β]; ring
    _ ≤ B := hdiff

/-- **Transverse planar two-annuli intersection localization.** When $0 < \|p_2 - p_1\| \le 19 / 10$
(avoiding outer tangency near distance $2$) and $0 \le r \le 1 / 4$, the two-annuli intersection is
covered by two closed balls of linear radius $5 r / \|p_2 - p_1\| + 20 r$. -/
theorem two_annuli_inter_covered_by_two_balls_of_dist_le
    {p₁ p₂ : EuclideanSpace ℝ (Fin 2)} (hd₀ : 0 < ‖p₂ - p₁‖) (hd : ‖p₂ - p₁‖ ≤ 19 / 10)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr : r ≤ 1 / 4) :
    ∃ q₁ q₂ : EuclideanSpace ℝ (Fin 2),
      ∀ z : EuclideanSpace ℝ (Fin 2),
        |‖z - p₁‖ - 1| ≤ r → |‖z - p₂‖ - 1| ≤ r →
          z ∈ Metric.closedBall q₁ (5 * r / ‖p₂ - p₁‖ + 20 * r) ∪
            Metric.closedBall q₂ (5 * r / ‖p₂ - p₁‖ + 20 * r) := by
  obtain ⟨q₁, q₂, hcore⟩ := two_annuli_core hd₀ hr₀ hr
  refine ⟨q₁, q₂, fun z hz₁ hz₂ ↦ ?_⟩
  obtain ⟨α, β, hα_abs, hβ_diff, hmin_sq, hq_nine_four⟩ := hcore z hz₁ hz₂
  set d : ℝ := ‖p₂ - p₁‖
  set H : ℝ := max 0 (1 - d ^ 2 / 4)
  set h : ℝ := Real.sqrt H
  set R : ℝ := 5 * r / d + 20 * r
  have hh0 : 0 ≤ h := Real.sqrt_nonneg _
  have hh_sq : h ^ 2 = 1 - d ^ 2 / 4 := by
    have hpos : 0 ≤ 1 - d ^ 2 / 4 := by nlinarith only [hd₀, hd]
    dsimp only [h, H]; rw [max_eq_right hpos, Real.sq_sqrt hpos]
  have hH_eq : H = h ^ 2 := by
    have hpos : 0 ≤ 1 - d ^ 2 / 4 := by nlinarith only [hd₀, hd]
    dsimp only [H]; rw [max_eq_right hpos, hh_sq]
  rw [hH_eq] at hβ_diff
  have hmin_sum : min (dist z q₁) (dist z q₂) ≤ |α| + |(|β| - h)| := by
    have hp : 0 ≤ |α| * |(|β| - h)| := mul_nonneg (abs_nonneg α) (abs_nonneg _)
    have hs1 := sq_abs α
    have hs2 := sq_abs (|β| - h)
    have hsum_sq : α ^ 2 + (|β| - h) ^ 2 ≤ (|α| + |(|β| - h)|) ^ 2 := by
      nlinarith only [hp, hs1, hs2]
    have hm0 : 0 ≤ min (dist z q₁) (dist z q₂) := le_min dist_nonneg dist_nonneg
    have hrhs0 : 0 ≤ |α| + |(|β| - h)| := by positivity
    have hle2 := hmin_sq.trans hsum_sq
    nlinarith only [hle2, hm0, hrhs0]
  by_cases hd1 : d ≤ 1
  · by_cases hrd : 9 / 20 ≤ r / d
    · exact Or.inl (hq_nine_four.trans
        (by dsimp only [R]; linarith [show 5 * (r / d) = 5 * r / d by ring]))
    · push Not at hrd
      have hh_lo : 17 / 20 ≤ h := by
        have hsq : (17 / 20 : ℝ) ^ 2 ≤ h ^ 2 := by nlinarith only [hh_sq, hd₀, hd1]
        nlinarith only [hsq, hh0]
      have hβh := abs_abs_sub_le_div (by norm_num) hh_lo hβ_diff
      have hα_lt : |α| ≤ 9 / 10 := by linarith [show 2 * r / d = 2 * (r / d) by ring]
      have hα_quad : |α| + 20 / 17 * α ^ 2 ≤ 5 / 2 * |α| := by
        rw [← sq_abs α]; have ha0 := abs_nonneg α; nlinarith only [hα_lt, ha0]
      have htot : |α| + |(|β| - h)| ≤ R := by
        dsimp only [R]
        linarith [mul_le_mul_of_nonneg_left hα_abs (by norm_num : (0 : ℝ) ≤ 5 / 2),
          show 5 / 2 * (2 * r / d) = 5 * r / d by ring]
      exact min_le_iff.mp (hmin_sum.trans htot)
  · push Not at hd1
    have hh_lo : 3 / 10 ≤ h := by
      have hsq : (3 / 10 : ℝ) ^ 2 ≤ h ^ 2 := by nlinarith only [hh_sq, hd₀, hd]
      nlinarith only [hsq, hh0]
    have hβh := abs_abs_sub_le_div (by norm_num) hh_lo hβ_diff
    have hα_le_2r : |α| ≤ 2 * r :=
      hα_abs.trans ((div_le_div_of_nonneg_left (by positivity) zero_lt_one hd1.le).trans_eq
        (div_one _))
    have hα_sq_r : α ^ 2 ≤ r := by
      have hs := sq_abs α; have ha0 := abs_nonneg α
      nlinarith only [hs, ha0, hα_le_2r, hr₀, hr]
    have h2_le_5 : 2 * r / d ≤ 5 * r / d := div_le_div_of_nonneg_right (by linarith) hd₀.le
    exact min_le_iff.mp (hmin_sum.trans (by dsimp only [R]; linarith))

end TwoAnnuli

/-! ### 3. Assouad Dimension Lower Bound $\dim_{\mathrm{A}}(A) \ge 2 / 3$ -/

section AssouadLowerBound

/-- Directed dipole adjacency $k_1 \sim k_2$ between $\delta$-grid boxes in $\mathbb{R}^2$: there
exist $x_1 \in S \cap \mathrm{gridBox}(2, \delta, k_1)$ and
$x_2 \in S \cap \mathrm{gridBox}(2, \delta, k_2)$ with $x_2 - x_1 \in E$. -/
def gridBoxRel (δ : ℝ) (S E : Set (EuclideanSpace ℝ (Fin 2))) (k₁ k₂ : Fin 2 → ℤ) : Prop :=
  ∃ x₁ ∈ S ∩ gridBox 2 δ k₁, ∃ x₂ ∈ S ∩ gridBox 2 δ k₂, x₂ - x₁ ∈ E

/-- Logical characterization of `gridBoxRel`. -/
@[simp, grind =]
theorem gridBoxRel_iff {δ : ℝ} {S E : Set (EuclideanSpace ℝ (Fin 2))} {k₁ k₂ : Fin 2 → ℤ} :
    gridBoxRel δ S E k₁ k₂ ↔
      ∃ x₁ ∈ S ∩ gridBox 2 δ k₁, ∃ x₂ ∈ S ∩ gridBox 2 δ k₂, x₂ - x₁ ∈ E := Iff.rfl

/-- Definitional unfolding of `gridBoxRel`. -/
theorem gridBoxRel_def (δ : ℝ) (S E : Set (EuclideanSpace ℝ (Fin 2))) (k₁ k₂ : Fin 2 → ℤ) :
    gridBoxRel δ S E k₁ k₂ =
      (∃ x₁ ∈ S ∩ gridBox 2 δ k₁, ∃ x₂ ∈ S ∩ gridBox 2 δ k₂, x₂ - x₁ ∈ E) :=
  propext gridBoxRel_iff

/-- The set $\mathcal{I} = \{(k_0, k_1, k_2) \in \mathcal{C}_\delta^3 :
k_0 \sim k_1 \land k_0 \sim k_2\}$ of dipole incidence triples on a finite grid-box collection. -/
noncomputable def incidenceTriples (δ : ℝ) (S E : Set (EuclideanSpace ℝ (Fin 2)))
    (Cδ : Finset (Fin 2 → ℤ)) : Finset ((Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ)) := by
  classical
  exact (Cδ ×ˢ Cδ ×ˢ Cδ).filter fun t ↦
    gridBoxRel δ S E t.1 t.2.1 ∧ gridBoxRel δ S E t.1 t.2.2

/-- Membership characterization for `incidenceTriples`. -/
@[simp, grind =]
theorem mem_incidenceTriples_iff {δ : ℝ} {S E : Set (EuclideanSpace ℝ (Fin 2))}
    {Cδ : Finset (Fin 2 → ℤ)} {t : (Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ)} :
    t ∈ incidenceTriples δ S E Cδ ↔
      t.1 ∈ Cδ ∧ t.2.1 ∈ Cδ ∧ t.2.2 ∈ Cδ ∧
        gridBoxRel δ S E t.1 t.2.1 ∧ gridBoxRel δ S E t.1 t.2.2 := by
  classical simp only [incidenceTriples, Finset.mem_filter, Finset.mem_product]; tauto

private lemma sqrt_two_le_three_halves : Real.sqrt 2 ≤ 3 / 2 := by
  have hsq : Real.sqrt 2 ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by rw [Real.sq_sqrt zero_le_two]; norm_num
  nlinarith [Real.sqrt_nonneg 2]

/-- **Cauchy--Schwarz incidence lower bound.** For $\delta \in (0, 1 / 100]$, a $\delta$-separated
direction subset $E_\delta \subseteq S^1$ realized by dipoles in $S$, and $\mathcal{C}_\delta$
containing `occupiedGridBoxes 2 δ S`, the incidence triple count satisfies
$((\# E_\delta / 9)^2) / \# \mathcal{C}_\delta \le \# \mathcal{I}$. -/
theorem card_incidenceTriples_ge_of_separated {δ : ℝ} (hδ₀ : 0 < δ) (hδ : δ ≤ 1 / 100)
    {S : Set (EuclideanSpace ℝ (Fin 2))} {E : Finset (EuclideanSpace ℝ (Fin 2))}
    (hE_sph : (E : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hE_sep : ((E : Set (EuclideanSpace ℝ (Fin 2))).Pairwise fun u v ↦ δ ≤ dist u v))
    (hreal : ∀ e ∈ E, ∃ x₁ ∈ S, ∃ x₂ ∈ S, x₂ - x₁ = e)
    {Cδ : Finset (Fin 2 → ℤ)} (hCδ_ne : Cδ.Nonempty)
    (hocc : occupiedGridBoxes 2 δ S ⊆ (Cδ : Set (Fin 2 → ℤ))) :
    ((E.card : ℝ) / 9) ^ 2 / (Cδ.card : ℝ) ≤
      ((incidenceTriples δ S (E : Set (EuclideanSpace ℝ (Fin 2))) Cδ).card : ℝ) := by
  classical
  let N : (Fin 2 → ℤ) → Finset (Fin 2 → ℤ) := fun k₀ ↦
    Cδ.filter fun k₁ ↦ gridBoxRel δ S (E : Set (EuclideanSpace ℝ (Fin 2))) k₀ k₁
  let Efiber : (Fin 2 → ℤ) × (Fin 2 → ℤ) → Finset (EuclideanSpace ℝ (Fin 2)) := fun p ↦
    E.filter fun e ↦ ∃ x₁ ∈ S ∩ gridBox 2 δ p.1, ∃ x₂ ∈ S ∩ gridBox 2 δ p.2, x₂ - x₁ = e
  let pairs : Finset ((Fin 2 → ℤ) × (Fin 2 → ℤ)) := Cδ.biUnion fun k₀ ↦
    (N k₀).image fun k₁ ↦ (k₀, k₁)
  have hE_cov : E ⊆ pairs.biUnion Efiber := fun e heE ↦ by
    obtain ⟨x₁, hx₁S, x₂, hx₂S, hsub⟩ := hreal e heE
    obtain ⟨k₁, hxk₁⟩ := mem_iUnion.mp ((iUnion_gridBox hδ₀).symm ▸ mem_univ x₁)
    obtain ⟨k₂, hxk₂⟩ := mem_iUnion.mp ((iUnion_gridBox hδ₀).symm ▸ mem_univ x₂)
    exact Finset.mem_biUnion.mpr ⟨(k₁, k₂), Finset.mem_biUnion.mpr ⟨k₁, hocc ⟨x₁, hx₁S, hxk₁⟩,
      Finset.mem_image.mpr ⟨k₂, Finset.mem_filter.mpr ⟨hocc ⟨x₂, hx₂S, hxk₂⟩,
        ⟨x₁, ⟨hx₁S, hxk₁⟩, x₂, ⟨hx₂S, hxk₂⟩, hsub ▸ heE⟩⟩, rfl⟩⟩,
      Finset.mem_filter.mpr ⟨heE, x₁, ⟨hx₁S, hxk₁⟩, x₂, ⟨hx₂S, hxk₂⟩, hsub⟩⟩
  have hfiber_le : ∀ p, (Efiber p).card ≤ 9 := fun p ↦ by
    rcases (Efiber p).eq_empty_or_nonempty with hemp | ⟨u, hu⟩
    · simp [hemp]
    · obtain ⟨huE, y₁, ⟨_, hy₁k⟩, y₂, ⟨_, hy₂k⟩, hyu⟩ := Finset.mem_filter.mp hu
      have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hE_sph huE
      let r : ℝ := 2 * Real.sqrt 2 * δ
      have hr_half : r ≤ 1 / 2 := by dsimp [r]; nlinarith [sqrt_two_le_three_halves]
      have hsub_cap : (Efiber p : Set (EuclideanSpace ℝ (Fin 2))) ⊆
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ Metric.closedBall u r := fun v hv ↦ by
        obtain ⟨hvE, x₁, ⟨_, hx₁k⟩, x₂, ⟨_, hx₂k⟩, hxv⟩ :=
          Finset.mem_filter.mp (Finset.mem_coe.mp hv)
        refine ⟨hE_sph hvE, ?_⟩
        rw [Metric.mem_closedBall, dist_eq_norm, ← hxv, ← hyu,
          show (x₂ - x₁) - (y₂ - y₁) = (x₂ - y₂) - (x₁ - y₁) by abel]
        have hd1 : ‖x₁ - y₁‖ ≤ Real.sqrt 2 * δ := by
          simpa [dist_eq_norm] using dist_le_of_mem_gridBox hx₁k hy₁k
        have hd2 : ‖x₂ - y₂‖ ≤ Real.sqrt 2 * δ := by
          simpa [dist_eq_norm] using dist_le_of_mem_gridBox hx₂k hy₂k
        dsimp [r]; linarith [norm_sub_le (x₂ - y₂) (x₁ - y₁)]
      have hpack := Metric.card_le_of_pairwise_le_dist_sphere_inter_closedBall hu_norm
        (by positivity) hr_half hδ₀ hsub_cap
        (hE_sep.mono (Finset.coe_subset.mpr (Finset.filter_subset _ E)))
      rw [finrank_euclideanSpace_fin] at hpack
      have hval : (1 + 2 * Real.sqrt 2 * r / δ) ^ (2 - 1) = 9 := by
        dsimp [r]; field_simp [hδ₀.ne']; rw [Real.sq_sqrt zero_le_two]; ring
      exact_mod_cast hval ▸ hpack
  have hpairs_eq : pairs.card = ∑ k₀ ∈ Cδ, (N k₀).card := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun _ _ ↦
        Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
    · intro a _ b _ hab
      refine Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦ hab ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hp₂
      exact (Prod.mk.inj h2).1.symm
  have hE_le : E.card ≤ 9 * ∑ k₀ ∈ Cδ, (N k₀).card := by
    rw [← hpairs_eq]
    exact (Finset.card_le_card hE_cov).trans (Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum fun p _ ↦ hfiber_le p).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul, mul_comm])))
  have hI_eq : (incidenceTriples δ S (E : Set (EuclideanSpace ℝ (Fin 2))) Cδ).card =
      ∑ k₀ ∈ Cδ, (N k₀).card ^ 2 := by
    have hbij : incidenceTriples δ S (E : Set (EuclideanSpace ℝ (Fin 2))) Cδ =
        Cδ.biUnion fun k₀ ↦ ((N k₀ ×ˢ N k₀).image fun q ↦ (k₀, q.1, q.2)) := by
      ext ⟨k₀, k₁, k₂⟩
      simp only [mem_incidenceTriples_iff, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_product, N, Finset.mem_filter, Prod.exists, Prod.mk.injEq]
      exact ⟨fun ⟨hk₀, hk₁, hk₂, hr₁, hr₂⟩ ↦
          ⟨k₀, hk₀, k₁, k₂, ⟨⟨hk₁, hr₁⟩, ⟨hk₂, hr₂⟩⟩, rfl, rfl, rfl⟩,
        fun ⟨_, hk₀, _, _, ⟨⟨ha, hra⟩, ⟨hb, hrb⟩⟩, rfl, rfl, rfl⟩ ↦ ⟨hk₀, ha, hb, hra, hrb⟩⟩
    rw [hbij, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.card_image_of_injective, Finset.card_product, sq]
      exact fun _ _ h ↦ Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1 (Prod.mk.inj (Prod.mk.inj h).2).2
    · intro a _ b _ hab
      refine Finset.disjoint_left.mpr fun _ ht₁ ht₂ ↦ hab ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ht₁
      obtain ⟨_, _, h2⟩ := Finset.mem_image.mp ht₂
      exact (Prod.mk.inj h2).1.symm
  have hCδ_pos : (0 : ℝ) < Cδ.card := by exact_mod_cast hCδ_ne.card_pos
  rw [div_le_iff₀ hCδ_pos, mul_comm, hI_eq]
  push_cast
  have hcs : (∑ x ∈ Cδ, ((N x).card : ℝ)) ^ 2 ≤
      (Cδ.card : ℝ) * ∑ x ∈ Cδ, ((N x).card : ℝ) ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Cδ (fun _ ↦ (1 : ℝ)) (fun k₀ ↦ ((N k₀).card : ℝ))
  have hsum_ge : (E.card : ℝ) / 9 ≤ ∑ x ∈ Cδ, ((N x).card : ℝ) := by
    have hnat : (E.card : ℝ) ≤ 9 * ∑ x ∈ Cδ, ((N x).card : ℝ) := by exact_mod_cast hE_le
    linarith
  exact (by nlinarith [div_nonneg (Nat.cast_nonneg E.card) (by norm_num : (0 : ℝ) ≤ 9)] :
    ((E.card : ℝ) / 9) ^ 2 ≤ (∑ x ∈ Cδ, ((N x).card : ℝ)) ^ 2).trans hcs

private lemma finset_gridBoxes_ball_le {A T : Set (EuclideanSpace ℝ (Fin 2))} {M t : ℝ≥0}
    (hAssouad : Metric.IsAssouadHomogeneous M t A) {δ R : ℝ} (hδ₀ : 0 < δ) (hR : δ / 2 ≤ R)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ A) (hT : T ⊆ A ∩ Metric.closedBall x₀ R)
    {F : Finset (Fin 2 → ℤ)} (hF : (F : Set (Fin 2 → ℤ)) ⊆ occupiedGridBoxes 2 δ T) :
    (F.card : ℝ) ≤ 9 * (M : ℝ) * (2 * R / δ) ^ (t : ℝ) := by
  have hT_bdd : Bornology.IsBounded T :=
    (Metric.isBounded_closedBall.subset inter_subset_right).subset hT
  have hcard_nc : (F.card : ℝ) ≤ ((occupiedGridBoxes 2 δ T).ncard : ℝ) := by
    exact_mod_cast Set.ncard_coe_finset F ▸
      Set.ncard_le_ncard hF (occupiedGridBoxes_finite_of_isBounded hδ₀ hT_bdd)
  let r₀ : ℝ≥0 := Real.toNNReal (δ / 2)
  let R₀ : ℝ≥0 := Real.toNNReal R
  have hR₀_nonneg : 0 ≤ R := (half_pos hδ₀).le.trans hR
  have hball_eq : A ∩ Metric.closedBall x₀ R = A ∩ Metric.closedBall x₀ R₀ := by
    rw [Real.coe_toNNReal R hR₀_nonneg]
  have h1 : ((occupiedGridBoxes 2 δ T).ncard : ℝ≥0∞) ≤
      (9 : ℝ≥0) * (Metric.externalCoveringNumber r₀ (A ∩ Metric.closedBall x₀ R₀) : ℝ≥0∞) := by
    have hnc := ENat.toENNReal_mono
      (occupiedGridBoxes_ncard_le_mul_externalCoveringNumber hδ₀ (hball_eq ▸ hT))
    rw [ENat.toENNReal_mul] at hnc
    exact hnc.trans_eq (by norm_num [r₀])
  have h2 := hAssouad hx₀ (Real.toNNReal_pos.mpr (half_pos hδ₀)) (Real.toNNReal_mono hR)
  have hchain : ((occupiedGridBoxes 2 δ T).ncard : ℝ≥0∞) ≤
      ↑((9 : ℝ≥0) * (M * (R₀ / r₀) ^ (t : ℝ))) :=
    h1.trans ((mul_le_mul_of_nonneg_left h2 zero_le).trans_eq (by push_cast; rfl))
  rw [← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hchain
  have hratio : ((R₀ / r₀ : ℝ≥0) : ℝ) = 2 * R / δ := by
    rw [NNReal.coe_div, Real.coe_toNNReal R hR₀_nonneg, Real.coe_toNNReal _ (half_pos hδ₀).le]; ring
  exact hcard_nc.trans (by simpa [NNReal.coe_mul, NNReal.coe_rpow, hratio, mul_assoc] using hchain)

private lemma dist_gridCenter_shell_bounds {δ θ₀ : ℝ} (hδ₀ : 0 < δ) (hδ : δ ≤ 1 / 100)
    {S E : Set (EuclideanSpace ℝ (Fin 2))} (hE_arc : E ⊆ unitCircleArc θ₀ (Real.pi / 10))
    {k₀ k₁ k₂ : Fin 2 → ℤ} (hne : k₁ ≠ k₂) (hr₁ : gridBoxRel δ S E k₀ k₁)
    (hr₂ : gridBoxRel δ S E k₀ k₂) :
    δ ≤ dist (gridCenter 2 δ k₁) (gridCenter 2 δ k₂) ∧
      dist (gridCenter 2 δ k₁) (gridCenter 2 δ k₂) ≤ 19 / 10 := by
  refine ⟨?_, ?_⟩
  · have hex : ∃ i : Fin 2, k₁ i ≠ k₂ i := by
      by_contra h; push Not at h; exact hne (funext h)
    obtain ⟨i, hi⟩ := hex
    have h1 : (1 : ℝ) ≤ |(k₁ i : ℝ) - (k₂ i : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi)
    have hcoord : |((k₁ i : ℝ) - (k₂ i : ℝ)) * δ| ≤
        dist (gridCenter 2 δ k₁) (gridCenter 2 δ k₂) := by
      have heq : (gridCenter 2 δ k₁ - gridCenter 2 δ k₂).ofLp i =
          ((k₁ i : ℝ) - (k₂ i : ℝ)) * δ := by
        change (gridCenter 2 δ k₁).ofLp i - (gridCenter 2 δ k₂).ofLp i = _
        simp only [gridCenter_apply]; ring
      rw [← heq, dist_eq_norm]
      exact PiLp.norm_apply_le (gridCenter 2 δ k₁ - gridCenter 2 δ k₂) i
    rw [abs_mul, abs_of_pos hδ₀] at hcoord
    nlinarith
  · obtain ⟨x₁, ⟨_, hx₁k⟩, y₁, ⟨_, hy₁k⟩, he₁⟩ := hr₁
    obtain ⟨x₂, ⟨_, hx₂k⟩, y₂, ⟨_, hy₂k⟩, he₂⟩ := hr₂
    have hc1 : dist (gridCenter 2 δ k₁) y₁ ≤ Real.sqrt 2 * (δ / 2) := by
      rw [dist_comm]; simpa using dist_gridCenter_le hy₁k
    have hc2 : dist y₂ (gridCenter 2 δ k₂) ≤ Real.sqrt 2 * (δ / 2) := by
      simpa using dist_gridCenter_le hy₂k
    have hx12 : dist x₁ x₂ ≤ Real.sqrt 2 * δ := by simpa using dist_le_of_mem_gridBox hx₁k hx₂k
    have he12 : dist (y₁ - x₁) (y₂ - x₂) ≤ Real.pi / 10 :=
      dist_le_of_mem_unitCircleArc (hE_arc he₁) (hE_arc he₂)
    have hy12 : dist y₁ y₂ ≤ Real.sqrt 2 * δ + Real.pi / 10 := by
      rw [dist_eq_norm, show y₁ - y₂ = (x₁ - x₂) + ((y₁ - x₁) - (y₂ - x₂)) by abel]
      rw [dist_eq_norm] at hx12 he12
      linarith [norm_add_le (x₁ - x₂) ((y₁ - x₁) - (y₂ - x₂))]
    have ht1 := dist_triangle (gridCenter 2 δ k₁) y₁ (gridCenter 2 δ k₂)
    have ht2 := dist_triangle y₁ y₂ (gridCenter 2 δ k₂)
    nlinarith [sqrt_two_le_three_halves, Real.pi_le_four]

private lemma card_c0fiber_le {A S E : Set (EuclideanSpace ℝ (Fin 2))} {M₀ t : ℝ≥0}
    (hAssouadM : Metric.IsAssouadHomogeneous M₀ t A) {δ θ₀ : ℝ}
    (hδ₀ : 0 < δ) (hδ : δ ≤ 1 / 100) (hSA : S ⊆ A)
    (hE_arc : E ⊆ unitCircleArc θ₀ (Real.pi / 10))
    {Cδ : Finset (Fin 2 → ℤ)} (hCδ : (Cδ : Set (Fin 2 → ℤ)) ⊆ occupiedGridBoxes 2 δ S)
    (j : ℕ) {p : (Fin 2 → ℤ) × (Fin 2 → ℤ)}
    (hlo : (2 : ℝ) ^ j * δ ≤ dist (gridCenter 2 δ p.1) (gridCenter 2 δ p.2))
    (hd_lt_19 : dist (gridCenter 2 δ p.1) (gridCenter 2 δ p.2) ≤ 19 / 10)
    {F : Finset (Fin 2 → ℤ)}
    (hF : ∀ k₀ ∈ F, k₀ ∈ Cδ ∧ gridBoxRel δ S E k₀ p.1 ∧ gridBoxRel δ S E k₀ p.2) :
    (F.card : ℝ) ≤
      18 * (M₀ : ℝ) * (540 : ℝ) ^ (t : ℝ) * (((2 : ℝ) ^ j) ^ (t : ℝ))⁻¹ * δ ^ (-(t : ℝ)) := by
  classical
  let c₁ := gridCenter 2 δ p.1
  let c₂ := gridCenter 2 δ p.2
  have hd_pos : 0 < ‖c₂ - c₁‖ := by
    rw [← dist_eq_norm, dist_comm]; exact (mul_pos (by positivity) hδ₀).trans_le hlo
  have hd_19 : ‖c₂ - c₁‖ ≤ 19 / 10 := by rwa [← dist_eq_norm, dist_comm]
  obtain ⟨q₁, q₂, hcov2⟩ := two_annuli_inter_covered_by_two_balls_of_dist_le hd_pos hd_19
    (r := 3 * δ) (by positivity) (by linarith)
  let R₀ : ℝ := 135 * ((2 : ℝ) ^ j)⁻¹
  have h2j_lt : (2 : ℝ) ^ j * δ ≤ 2 := hlo.trans (hd_lt_19.trans (by norm_num))
  have hδ_le_inv : δ ≤ 2 * ((2 : ℝ) ^ j)⁻¹ :=
    ((le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)).mpr (by linarith)).trans_eq
      (div_eq_mul_inv _ _)
  have hrad_le : 5 * (3 * δ) / ‖c₂ - c₁‖ + 20 * (3 * δ) ≤ R₀ := by
    have h1 : 5 * (3 * δ) / ‖c₂ - c₁‖ ≤ 15 * ((2 : ℝ) ^ j)⁻¹ := by
      rw [← dist_eq_norm, dist_comm]
      have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 15 * δ) (by positivity) hlo
      have h2ne : (2 : ℝ) ^ j ≠ 0 := by positivity
      exact (show 5 * (3 * δ) / dist c₁ c₂ = 15 * δ / dist c₁ c₂ by ring).trans_le
        (hdiv.trans_eq (by field_simp [hδ₀.ne', h2ne]))
    dsimp [R₀]; linarith
  let K₁ := F.filter fun k₀ ↦ ((S ∩ Metric.closedBall q₁ R₀) ∩ gridBox 2 δ k₀).Nonempty
  let K₂ := F.filter fun k₀ ↦ ((S ∩ Metric.closedBall q₂ R₀) ∩ gridBox 2 δ k₀).Nonempty
  have hK_cov : F ⊆ K₁ ∪ K₂ := fun k₀ hk₀ ↦ by
    obtain ⟨hk₀C, hr₁, hr₂⟩ := hF k₀ hk₀
    obtain ⟨z, hzS, hzk₀⟩ := hCδ hk₀C
    have hann : ∀ {k}, gridBoxRel δ S E k₀ k → |‖z - gridCenter 2 δ k‖ - 1| ≤ 3 * δ :=
      fun {k} ⟨x, ⟨_, hxk₀⟩, y, ⟨_, hyk⟩, hxy⟩ ↦ by
        have hnorm1 : ‖x - y‖ = 1 := by
          rw [← norm_neg, neg_sub]
          simpa [Metric.mem_sphere] using
            unitCircleArc_subset_sphere θ₀ (Real.pi / 10) (hE_arc hxy)
        have hzx : ‖z - x‖ ≤ Real.sqrt 2 * δ := by
          simpa [dist_eq_norm] using dist_le_of_mem_gridBox hzk₀ hxk₀
        have hyc : ‖y - gridCenter 2 δ k‖ ≤ Real.sqrt 2 * (δ / 2) := by
          simpa [dist_eq_norm] using dist_gridCenter_le hyk
        calc |‖z - gridCenter 2 δ k‖ - 1| = |‖z - gridCenter 2 δ k‖ - ‖x - y‖| := by rw [hnorm1]
          _ ≤ ‖(z - x) + (y - gridCenter 2 δ k)‖ := by
              simpa [show (z - gridCenter 2 δ k) - (x - y) = (z - x) + (y - gridCenter 2 δ k) by
                abel] using abs_norm_sub_norm_le (z - gridCenter 2 δ k) (x - y)
          _ ≤ 3 * δ := (norm_add_le _ _).trans (by nlinarith [sqrt_two_le_three_halves])
    rcases hcov2 z (hann hr₁) (hann hr₂) with hb₁ | hb₂
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk₀,
        ⟨z, ⟨hzS, Metric.closedBall_subset_closedBall hrad_le hb₁⟩, hzk₀⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk₀,
        ⟨z, ⟨hzS, Metric.closedBall_subset_closedBall hrad_le hb₂⟩, hzk₀⟩⟩)
  have hhalf : ∀ q, (((F.filter fun k₀ ↦
      ((S ∩ Metric.closedBall q R₀) ∩ gridBox 2 δ k₀).Nonempty).card : ℝ)) ≤
      9 * (M₀ : ℝ) * (540 : ℝ) ^ (t : ℝ) * (((2 : ℝ) ^ j) ^ (t : ℝ))⁻¹ * δ ^ (-(t : ℝ)) :=
    fun q ↦ by
      set Kq := F.filter fun k₀ ↦ ((S ∩ Metric.closedBall q R₀) ∩ gridBox 2 δ k₀).Nonempty
      rcases Kq.eq_empty_or_nonempty with hemp | ⟨k_star, hk_star⟩
      · rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
      · obtain ⟨_, z₀, ⟨hz₀S, hz₀q⟩, _⟩ := Finset.mem_filter.mp hk_star
        have hKq_occ : (Kq : Set (Fin 2 → ℤ)) ⊆
            occupiedGridBoxes 2 δ (A ∩ Metric.closedBall z₀ (2 * R₀)) := fun k₀ hk₀ ↦ by
          obtain ⟨_, z, ⟨hzS, hzq⟩, hzk₀⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hk₀)
          refine ⟨z, ⟨hSA hzS, ?_⟩, hzk₀⟩
          rw [Metric.mem_closedBall] at hzq hz₀q ⊢
          rw [dist_comm z₀ q] at hz₀q; linarith [dist_triangle z q z₀]
        have hb := finset_gridBoxes_ball_le hAssouadM hδ₀ (R := 2 * R₀) (by dsimp [R₀]; linarith)
          (hSA hz₀S) Subset.rfl hKq_occ
        have hpow : (2 * (2 * R₀) / δ) ^ (t : ℝ) =
            (540 : ℝ) ^ (t : ℝ) * (((2 : ℝ) ^ j) ^ (t : ℝ))⁻¹ * δ ^ (-(t : ℝ)) := by
          dsimp [R₀]
          rw [show 2 * (2 * (135 * ((2 : ℝ) ^ j)⁻¹)) / δ = 540 * ((2 : ℝ) ^ j)⁻¹ * δ⁻¹ by ring,
            Real.mul_rpow (by positivity) (inv_nonneg.mpr hδ₀.le),
            Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow (by positivity),
            Real.inv_rpow hδ₀.le, Real.rpow_neg hδ₀.le]
        exact hb.trans_eq (by rw [hpow]; ring)
  have hcard_u : (F.card : ℝ) ≤ (K₁.card : ℝ) + (K₂.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hK_cov).trans (Finset.card_union_le K₁ K₂)
  linarith [hhalf q₁, hhalf q₂]

private lemma card_gridCenter_shell_le {A S : Set (EuclideanSpace ℝ (Fin 2))} {M₀ t : ℝ≥0}
    (hAssouadM : Metric.IsAssouadHomogeneous M₀ t A) {δ : ℝ} (hδ₀ : 0 < δ) (hSA : S ⊆ A)
    {Cδ : Finset (Fin 2 → ℤ)} (hCδ : (Cδ : Set (Fin 2 → ℤ)) ⊆ occupiedGridBoxes 2 δ S)
    (j : ℕ) {P : Finset ((Fin 2 → ℤ) × (Fin 2 → ℤ))}
    (hP : ∀ p ∈ P, p.1 ∈ Cδ ∧ p.2 ∈ Cδ ∧
      dist (gridCenter 2 δ p.1) (gridCenter 2 δ p.2) ≤ (2 : ℝ) ^ (j + 1) * δ) :
    (P.card : ℝ) ≤ 9 * (M₀ : ℝ) * (8 : ℝ) ^ (t : ℝ) * ((2 : ℝ) ^ j) ^ (t : ℝ) * (Cδ.card : ℝ) := by
  classical
  let row : (Fin 2 → ℤ) → Finset (Fin 2 → ℤ) := fun k₁ ↦
    Cδ.filter fun k₂ ↦ dist (gridCenter 2 δ k₁) (gridCenter 2 δ k₂) ≤ (2 : ℝ) ^ (j + 1) * δ
  have hsp_sub : P ⊆ Cδ.biUnion fun k₁ ↦ (row k₁).image fun k₂ ↦ (k₁, k₂) := fun ⟨k₁, k₂⟩ hp ↦ by
    obtain ⟨hk₁, hk₂, hle⟩ := hP (k₁, k₂) hp
    exact Finset.mem_biUnion.mpr ⟨k₁, hk₁,
      Finset.mem_image.mpr ⟨k₂, Finset.mem_filter.mpr ⟨hk₂, hle⟩, rfl⟩⟩
  have hrow_le : ∀ k₁ ∈ Cδ, ((row k₁).card : ℝ) ≤
      9 * (M₀ : ℝ) * (8 : ℝ) ^ (t : ℝ) * ((2 : ℝ) ^ j) ^ (t : ℝ) := fun k₁ hk₁ ↦ by
    obtain ⟨p₁, hp₁S, hp₁k⟩ := hCδ hk₁
    let R₁ : ℝ := 4 * (2 : ℝ) ^ j * δ
    have hrow_occ : (row k₁ : Set (Fin 2 → ℤ)) ⊆
        occupiedGridBoxes 2 δ (A ∩ Metric.closedBall p₁ R₁) := fun k₂ hk₂ ↦ by
      obtain ⟨hk₂C, hdist⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hk₂)
      obtain ⟨y, hyS, hyk⟩ := hCδ hk₂C
      refine ⟨y, ⟨hSA hyS, ?_⟩, hyk⟩
      rw [Metric.mem_closedBall]
      have hd1 : dist y (gridCenter 2 δ k₂) ≤ Real.sqrt 2 * (δ / 2) := by
        simpa using dist_gridCenter_le hyk
      have hd2 : dist (gridCenter 2 δ k₁) p₁ ≤ Real.sqrt 2 * (δ / 2) := by
        rw [dist_comm]; simpa using dist_gridCenter_le hp₁k
      have ht1 := dist_triangle y (gridCenter 2 δ k₂) p₁
      have ht2 := dist_triangle (gridCenter 2 δ k₂) (gridCenter 2 δ k₁) p₁
      rw [dist_comm (gridCenter 2 δ k₂) (gridCenter 2 δ k₁)] at ht2
      have h1j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ one_le_two
      dsimp [R₁]; rw [pow_succ] at hdist
      nlinarith [sqrt_two_le_three_halves]
    have hb := finset_gridBoxes_ball_le hAssouadM hδ₀ (R := R₁)
      (by have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ one_le_two; dsimp [R₁]; nlinarith)
      (hSA hp₁S) Subset.rfl hrow_occ
    have hpow : (2 * R₁ / δ) ^ (t : ℝ) = (8 : ℝ) ^ (t : ℝ) * ((2 : ℝ) ^ j) ^ (t : ℝ) := by
      dsimp [R₁]
      rw [show 2 * (4 * (2 : ℝ) ^ j * δ) / δ = 8 * (2 : ℝ) ^ j by
        rw [show 2 * (4 * (2 : ℝ) ^ j * δ) = (8 * (2 : ℝ) ^ j) * δ by ring,
          mul_div_cancel_right₀ _ hδ₀.ne'],
        Real.mul_rpow (by norm_num) (by positivity)]
    exact hb.trans_eq (by rw [hpow]; ring)
  have hnat : P.card ≤ ∑ k₁ ∈ Cδ, (row k₁).card :=
    (Finset.card_le_card hsp_sub).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le))
  exact ((Nat.cast_le.mpr hnat).trans_eq (Nat.cast_sum _ _)).trans
    ((Finset.sum_le_sum hrow_le).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]))

private lemma nat_log_two_div_add_one_le {δ : ℝ} (hδ₀ : 0 < δ) (hδ : δ ≤ 1 / 100) :
    1 ≤ Real.log (1 / δ) ∧ ((Nat.log 2 ⌊2 / δ⌋₊ + 1 : ℕ) : ℝ) ≤ 4 * Real.log (1 / δ) := by
  have h100_le : (100 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ₀]; linarith
  have hlog_ge_one : 1 ≤ Real.log (1 / δ) :=
    (Real.log_exp 1).symm.trans_le
      (Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans (by linarith)))
  refine ⟨hlog_ge_one, ?_⟩
  set L₀ : ℕ := Nat.log 2 ⌊2 / δ⌋₊
  have hlog2_gt_half : (2 : ℝ)⁻¹ < Real.log 2 := by
    have hlog := Real.log_lt_log (Real.exp_pos 1)
      (Real.exp_one_lt_three.trans (by norm_num : (3 : ℝ) < 2 ^ 2))
    rw [Real.log_exp, Real.log_pow] at hlog; push_cast at hlog; linarith
  have hfl_pos : 1 ≤ ⌊2 / δ⌋₊ :=
    Nat.floor_pos.mpr (by linarith [show 2 / δ = 2 * (1 / δ) by ring])
  have hpow_le : ((2 ^ L₀ : ℕ) : ℝ) ≤ 2 / δ :=
    (by exact_mod_cast Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.mp hfl_pos) :
      ((2 ^ L₀ : ℕ) : ℝ) ≤ (⌊2 / δ⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
  have hlog_pow : (L₀ : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log (1 / δ) := by
    have h1 := Real.log_le_log (by positivity) hpow_le
    rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, show 2 / δ = 2 * (1 / δ) by ring,
      Real.log_mul two_ne_zero (by positivity)] at h1
  have hlog4 : 2 * Real.log 2 ≤ Real.log (1 / δ) := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 2)
      ((by norm_num : ((2 : ℝ) ^ 2) ≤ 100).trans h100_le)
    rw [Real.log_pow] at h1; simpa using h1
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hdiv := (le_div_iff₀ hlog2_pos).mpr (by push_cast; linarith :
    ((L₀ + 1 : ℕ) : ℝ) * Real.log 2 ≤ 2 * Real.log (1 / δ))
  have hinv : (Real.log 2)⁻¹ ≤ 2 := (inv_le_comm₀ hlog2_pos zero_lt_two).mpr hlog2_gt_half.le
  exact hdiv.trans ((div_eq_mul_inv _ _).trans_le
    ((mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq (by ring)))

/-- **Dyadic shell incidence upper bound.** Under $(C, t)$-Assouad homogeneity of $A \subseteq
\mathbb{R}^2$, for any $\delta \in (0, 1 / 100]$, subset $S \subseteq A$, direction set
$E \subseteq \mathrm{unitCircleArc}(\theta_0, \pi / 10)$, and finite occupied grid-box subset
$\mathcal{C}_\delta \subseteq \mathrm{occupiedGridBoxes}(2, \delta, S)$, the incidence count
satisfies $\# \mathcal{I} \le C_t \, \delta^{-t} \log(1 / \delta) \, \# \mathcal{C}_\delta$. -/
theorem card_incidenceTriples_le_of_isAssouadHomogeneous
    {A S E : Set (EuclideanSpace ℝ (Fin 2))} {C t : ℝ≥0}
    (hAssouad : Metric.IsAssouadHomogeneous C t A) {δ θ₀ : ℝ}
    (hδ₀ : 0 < δ) (hδ : δ ≤ 1 / 100) (hSA : S ⊆ A)
    (hE_arc : E ⊆ unitCircleArc θ₀ (Real.pi / 10))
    {Cδ : Finset (Fin 2 → ℤ)} (hCδ : (Cδ : Set (Fin 2 → ℤ)) ⊆ occupiedGridBoxes 2 δ S) :
    let M : ℝ := (max C 1 : ℝ≥0)
    ((incidenceTriples δ S E Cδ).card : ℝ) ≤
      (9 * M * (4 : ℝ) ^ (t : ℝ) + 648 * M ^ 2 * (4320 : ℝ) ^ (t : ℝ)) *
        δ ^ (-(t : ℝ)) * Real.log (1 / δ) * (Cδ.card : ℝ) := by
  classical
  intro M
  let M₀ : ℝ≥0 := max C 1
  have hAssouadM : Metric.IsAssouadHomogeneous M₀ t A := hAssouad.mono_const (le_max_left C 1)
  set I := incidenceTriples δ S E Cδ
  let Idiag := I.filter fun q ↦ q.2.1 = q.2.2
  let Ioff := I.filter fun q ↦ q.2.1 ≠ q.2.2
  have hI_split : I.card = Idiag.card + Ioff.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hdiag_le : (Idiag.card : ℝ) ≤
      9 * M * (4 : ℝ) ^ (t : ℝ) * δ ^ (-(t : ℝ)) * (Cδ.card : ℝ) := by
    let N : (Fin 2 → ℤ) → Finset (Fin 2 → ℤ) := fun k₀ ↦ Cδ.filter fun k₁ ↦ gridBoxRel δ S E k₀ k₁
    have hsub : Idiag ⊆ Cδ.biUnion fun k₀ ↦ (N k₀).image fun k₁ ↦ (k₀, k₁, k₁) := by
      rintro ⟨k₀, k₁, k₂⟩ hq
      obtain ⟨hmem, hk12⟩ := Finset.mem_filter.mp hq
      dsimp at hk12; subst hk12
      obtain ⟨hk₀, hk₁, _, hr₁, _⟩ := mem_incidenceTriples_iff.mp hmem
      exact Finset.mem_biUnion.mpr ⟨k₀, hk₀,
        Finset.mem_image.mpr ⟨k₁, Finset.mem_filter.mpr ⟨hk₁, hr₁⟩, rfl⟩⟩
    have hN_le : ∀ k₀ ∈ Cδ, ((N k₀).card : ℝ) ≤ 9 * M * (4 : ℝ) ^ (t : ℝ) * δ ^ (-(t : ℝ)) := by
      intro k₀ hk₀
      obtain ⟨p₀, hp₀S, hp₀k⟩ := hCδ hk₀
      have hN_occ : (N k₀ : Set (Fin 2 → ℤ)) ⊆
          occupiedGridBoxes 2 δ (A ∩ Metric.closedBall p₀ 2) := fun k₁ hk₁ ↦ by
        obtain ⟨_, x₁, ⟨_, hx₁k⟩, x₂, ⟨hx₂S, hx₂k⟩, hsub'⟩ :=
          Finset.mem_filter.mp (Finset.mem_coe.mp hk₁)
        refine ⟨x₂, ⟨hSA hx₂S, ?_⟩, hx₂k⟩
        rw [Metric.mem_closedBall]
        have hd1 : dist x₁ p₀ ≤ Real.sqrt 2 * δ := by simpa using dist_le_of_mem_gridBox hx₁k hp₀k
        have hd2 : dist x₂ x₁ = 1 := by
          simpa [Metric.mem_sphere, dist_eq_norm] using
            unitCircleArc_subset_sphere θ₀ (Real.pi / 10) (hE_arc hsub')
        nlinarith [dist_triangle x₂ x₁ p₀, sqrt_two_le_three_halves]
      have hb := finset_gridBoxes_ball_le hAssouadM hδ₀ (R := 2) (by linarith) (hSA hp₀S)
        Subset.rfl hN_occ
      have hpow : (2 * (2 : ℝ) / δ) ^ (t : ℝ) = (4 : ℝ) ^ (t : ℝ) * δ ^ (-(t : ℝ)) := by
        rw [show 2 * (2 : ℝ) / δ = 4 * δ⁻¹ by ring,
          Real.mul_rpow (by norm_num) (inv_nonneg.mpr hδ₀.le), Real.inv_rpow hδ₀.le,
          Real.rpow_neg hδ₀.le]
      exact hb.trans_eq (by rw [hpow]; dsimp [M, M₀]; ring)
    have hnat : Idiag.card ≤ ∑ k₀ ∈ Cδ, (N k₀).card :=
      (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le))
    exact ((Nat.cast_le.mpr hnat).trans_eq (Nat.cast_sum _ _)).trans
      ((Finset.sum_le_sum hN_le).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]))
  let L₀ : ℕ := Nat.log 2 ⌊2 / δ⌋₊
  let shellPairs : ℕ → Finset ((Fin 2 → ℤ) × (Fin 2 → ℤ)) := fun j ↦
    (Cδ ×ˢ Cδ).filter fun p ↦
      (2 : ℝ) ^ j * δ ≤ dist (gridCenter 2 δ p.1) (gridCenter 2 δ p.2) ∧
        dist (gridCenter 2 δ p.1) (gridCenter 2 δ p.2) < (2 : ℝ) ^ (j + 1) * δ ∧
        dist (gridCenter 2 δ p.1) (gridCenter 2 δ p.2) ≤ 19 / 10
  let C0fiber : (Fin 2 → ℤ) × (Fin 2 → ℤ) → Finset (Fin 2 → ℤ) := fun p ↦
    Cδ.filter fun k₀ ↦ gridBoxRel δ S E k₀ p.1 ∧ gridBoxRel δ S E k₀ p.2
  have hoff_sub : Ioff ⊆ (Finset.range (L₀ + 1)).biUnion fun j ↦
      (shellPairs j).biUnion fun p ↦ (C0fiber p).image fun k₀ ↦ (k₀, p.1, p.2) := by
    rintro ⟨k₀, k₁, k₂⟩ hq
    obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hq
    obtain ⟨hk₀, hk₁, hk₂, hr₁, hr₂⟩ := mem_incidenceTriples_iff.mp hmem
    obtain ⟨hd_ge_δ, hd_lt_19⟩ := dist_gridCenter_shell_bounds hδ₀ hδ hE_arc hne hr₁ hr₂
    set d : ℝ := dist (gridCenter 2 δ k₁) (gridCenter 2 δ k₂)
    let n : ℕ := ⌊d / δ⌋₊
    have hn_pos : 1 ≤ n := Nat.floor_pos.mpr ((one_le_div hδ₀).mpr hd_ge_δ)
    let j : ℕ := Nat.log 2 n
    have hj_le : j ≤ L₀ := Nat.log_mono_right <| Nat.floor_mono <|
      div_le_div_of_nonneg_right (by linarith) hδ₀.le
    have hlo : (2 : ℝ) ^ j * δ ≤ d := by
      have h1 : (2 : ℝ) ^ j ≤ (n : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.mp hn_pos)
      exact (le_div_iff₀ hδ₀).mp (h1.trans (Nat.floor_le (by positivity)))
    have hhi : d < (2 : ℝ) ^ (j + 1) * δ := by
      have h2 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ (j + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self Nat.one_lt_two n
      exact (div_lt_iff₀ hδ₀).mp ((Nat.lt_floor_add_one (d / δ)).trans_le h2)
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le),
      Finset.mem_biUnion.mpr ⟨(k₁, k₂),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hk₁, hk₂⟩, hlo, hhi, hd_lt_19⟩,
        Finset.mem_image.mpr ⟨k₀, Finset.mem_filter.mpr ⟨hk₀, hr₁, hr₂⟩, rfl⟩⟩⟩
  have hshell_total : ∀ j : ℕ,
      (((shellPairs j).biUnion fun p ↦ (C0fiber p).image fun k₀ ↦ (k₀, p.1, p.2)).card : ℝ) ≤
        162 * M ^ 2 * (4320 : ℝ) ^ (t : ℝ) * δ ^ (-(t : ℝ)) * (Cδ.card : ℝ) := fun j ↦ by
    have hnat : ((shellPairs j).biUnion fun p ↦
        (C0fiber p).image fun k₀ ↦ (k₀, p.1, p.2)).card ≤ ∑ p ∈ shellPairs j, (C0fiber p).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)
    have h4320 : (8 : ℝ) ^ (t : ℝ) * (540 : ℝ) ^ (t : ℝ) = (4320 : ℝ) ^ (t : ℝ) := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have h2j_ne : ((2 : ℝ) ^ j) ^ (t : ℝ) ≠ 0 := by positivity
    have hsp_j : ((shellPairs j).card : ℝ) ≤
        9 * M * (8 : ℝ) ^ (t : ℝ) * ((2 : ℝ) ^ j) ^ (t : ℝ) * (Cδ.card : ℝ) :=
      card_gridCenter_shell_le hAssouadM hδ₀ hSA hCδ j fun p hp ↦ by
        obtain ⟨hprod, _, hhi, _⟩ := Finset.mem_filter.mp hp
        exact ⟨(Finset.mem_product.mp hprod).1, (Finset.mem_product.mp hprod).2, hhi.le⟩
    have hC0_j : ∀ p ∈ shellPairs j, ((C0fiber p).card : ℝ) ≤
        18 * M * (540 : ℝ) ^ (t : ℝ) * (((2 : ℝ) ^ j) ^ (t : ℝ))⁻¹ * δ ^ (-(t : ℝ)) :=
      fun p hp ↦ by
        obtain ⟨_, hlo, _, hd_lt_19⟩ := Finset.mem_filter.mp hp
        exact card_c0fiber_le hAssouadM hδ₀ hδ hSA hE_arc hCδ j hlo hd_lt_19 fun _ hk ↦
          let ⟨h1, h2⟩ := Finset.mem_filter.mp hk; ⟨h1, h2⟩
    calc (((shellPairs j).biUnion fun p ↦ (C0fiber p).image fun k₀ ↦ (k₀, p.1, p.2)).card : ℝ)
        ≤ ∑ p ∈ shellPairs j, ((C0fiber p).card : ℝ) := by exact_mod_cast hnat
      _ ≤ ((shellPairs j).card : ℝ) *
            (18 * M * (540 : ℝ) ^ (t : ℝ) * (((2 : ℝ) ^ j) ^ (t : ℝ))⁻¹ * δ ^ (-(t : ℝ))) :=
          (Finset.sum_le_sum hC0_j).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ (9 * M * (8 : ℝ) ^ (t : ℝ) * ((2 : ℝ) ^ j) ^ (t : ℝ) * (Cδ.card : ℝ)) *
            (18 * M * (540 : ℝ) ^ (t : ℝ) * (((2 : ℝ) ^ j) ^ (t : ℝ))⁻¹ * δ ^ (-(t : ℝ))) :=
          mul_le_mul_of_nonneg_right hsp_j (by positivity)
      _ = 162 * M ^ 2 * (4320 : ℝ) ^ (t : ℝ) * δ ^ (-(t : ℝ)) * (Cδ.card : ℝ) := by
          calc _ = 162 * M ^ 2 * ((8 : ℝ) ^ (t : ℝ) * (540 : ℝ) ^ (t : ℝ)) *
                (((2 : ℝ) ^ j) ^ (t : ℝ) * (((2 : ℝ) ^ j) ^ (t : ℝ))⁻¹) *
                δ ^ (-(t : ℝ)) * (Cδ.card : ℝ) := by ring
            _ = _ := by rw [h4320, mul_inv_cancel₀ h2j_ne, mul_one]
  obtain ⟨hlog_ge_one, hL0_le⟩ := nat_log_two_div_add_one_le hδ₀ hδ
  have hoff_le : (Ioff.card : ℝ) ≤
      648 * M ^ 2 * (4320 : ℝ) ^ (t : ℝ) * δ ^ (-(t : ℝ)) * Real.log (1 / δ) * (Cδ.card : ℝ) := by
    have hnat : Ioff.card ≤ ∑ j ∈ Finset.range (L₀ + 1),
        ((shellPairs j).biUnion fun p ↦ (C0fiber p).image fun k₀ ↦ (k₀, p.1, p.2)).card :=
      (Finset.card_le_card hoff_sub).trans Finset.card_biUnion_le
    calc (Ioff.card : ℝ)
        ≤ ((L₀ + 1 : ℕ) : ℝ) *
            (162 * M ^ 2 * (4320 : ℝ) ^ (t : ℝ) * δ ^ (-(t : ℝ)) * (Cδ.card : ℝ)) :=
          ((Nat.cast_le.mpr hnat).trans_eq (Nat.cast_sum _ _)).trans
            ((Finset.sum_le_sum fun j _ ↦ hshell_total j).trans_eq
              (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
      _ ≤ (4 * Real.log (1 / δ)) *
            (162 * M ^ 2 * (4320 : ℝ) ^ (t : ℝ) * δ ^ (-(t : ℝ)) * (Cδ.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hL0_le (by positivity)
      _ = _ := by ring
  have hdiag_log : (Idiag.card : ℝ) ≤
      9 * M * (4 : ℝ) ^ (t : ℝ) * δ ^ (-(t : ℝ)) * Real.log (1 / δ) * (Cδ.card : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hlog_ge_one
      (by positivity : 0 ≤ 9 * M * (4 : ℝ) ^ (t : ℝ) * δ ^ (-(t : ℝ)) * (Cδ.card : ℝ))]
  have htot : (I.card : ℝ) = (Idiag.card : ℝ) + (Ioff.card : ℝ) := by exact_mod_cast hI_split
  linarith

/-- **Assouad dimension lower bound for planar dipole Kakeya sets.** Every planar dipole Kakeya set
$A \in \mathcal{DK}_2$ satisfies $2 / 3 \le \dim_{\mathrm{A}}(A)$. -/
theorem assouadDim_ge_two_thirds {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsDipoleKakeyaSet 2 A) :
    (2 / 3 : ℝ≥0∞) ≤ Metric.assouadDim A := by
  classical
  rw [Metric.assouadDim_def]
  refine le_iInf₂ fun t ⟨C, hAssouad⟩ ↦ ?_
  suffices ht_ge : (2 / 3 : ℝ) ≤ (t : ℝ) by
    have hnn : (2 / 3 : ℝ≥0) ≤ t := by exact_mod_cast ht_ge
    simpa using ENNReal.coe_le_coe.mpr hnn
  by_contra! ht_lt
  obtain ⟨e₀, he₀⟩ := nonempty_sphere_one (by decide : 1 ≤ 2)
  obtain ⟨x₀, hx₀A, _, _, _⟩ := hA.exists_pair_sub_eq he₀
  obtain ⟨R_glob, hR_lt, hA_ball⟩ := hA.isBounded.subset_closedBall_lt 1 x₀
  have hR_one : 1 ≤ R_glob := hR_lt.le
  let M₀ : ℝ≥0 := max C 1
  let M : ℝ := (M₀ : ℝ)
  have hM_pos : 0 < M := by dsimp [M, M₀]; exact_mod_cast zero_lt_one.trans_le (le_max_right C 1)
  have hAssouadM : Metric.IsAssouadHomogeneous M₀ t A := hAssouad.mono_const (le_max_left C 1)
  let K₁ : ℝ := 9 * M * (4 : ℝ) ^ (t : ℝ) + 648 * M ^ 2 * (4320 : ℝ) ^ (t : ℝ)
  let K₂ : ℝ := 9 * M * (2 * R_glob) ^ (t : ℝ)
  let K : ℝ := max (K₁ * K₂ ^ 2) 1
  have hK_pos : 0 < K := zero_lt_one.trans_le (le_max_right _ _)
  let c₁ : ℝ := (Real.pi / 360) ^ 2
  have hc₁_pos : 0 < c₁ := by positivity
  have hscale_ineq : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 100 →
      c₁ ≤ K * δ ^ (2 - 3 * (t : ℝ)) * Real.log (1 / δ) := fun δ hδ₀ hδ ↦ by
    have hpi3 := Real.pi_gt_three
    obtain ⟨E, hE_arc, hE_sph, _, hE_pair, _, hE_card⟩ :=
      exists_maximal_separated_arc 0 (Real.pi / 10) (by positivity) (by linarith) hδ₀
    choose fx hfx fy hfy hsub using fun e : E ↦ hA.exists_pair_sub_eq (hE_sph e.2)
    let Aδ : Finset (EuclideanSpace ℝ (Fin 2)) := E.attach.image fx ∪ E.attach.image fy
    have hAδ_sub : (Aδ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ A := fun z hz ↦ by
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hz) with h1 | h2
      · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp h1; exact hfx e
      · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp h2; exact hfy e
    have hreal : ∀ e ∈ E, ∃ x₁ ∈ (Aδ : Set (EuclideanSpace ℝ (Fin 2))),
        ∃ x₂ ∈ (Aδ : Set (EuclideanSpace ℝ (Fin 2))), x₂ - x₁ = e := fun e he ↦
      ⟨fx ⟨e, he⟩, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ _)),
        fy ⟨e, he⟩, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ _)),
        hsub ⟨e, he⟩⟩
    have hocc_fin := occupiedGridBoxes_finite_of_isBounded hδ₀ (hA.isBounded.subset hAδ_sub)
    let Cδ : Finset (Fin 2 → ℤ) := hocc_fin.toFinset
    have hCδ_coe : (Cδ : Set (Fin 2 → ℤ)) = occupiedGridBoxes 2 δ (Aδ : Set _) :=
      hocc_fin.coe_toFinset
    have hE_pos : (0 : ℝ) < E.card :=
      (div_pos (by positivity : (0 : ℝ) < Real.pi / 10) (by positivity)).trans_le hE_card
    obtain ⟨e₁, he₁⟩ : E.Nonempty := Finset.card_pos.mp (by exact_mod_cast hE_pos)
    obtain ⟨x₁, hx₁, _, _, _⟩ := hreal e₁ he₁
    have hCδ_ne : Cδ.Nonempty := by
      obtain ⟨k, hk⟩ := (occupiedGridBoxes_nonempty_iff hδ₀).mpr ⟨x₁, hx₁⟩
      exact ⟨k, hocc_fin.mem_toFinset.mpr hk⟩
    have hCδ_pos : (0 : ℝ) < Cδ.card := by exact_mod_cast hCδ_ne.card_pos
    have hlow := card_incidenceTriples_ge_of_separated hδ₀ hδ hE_sph hE_pair hreal
      hCδ_ne hCδ_coe.symm.subset
    have hup := card_incidenceTriples_le_of_isAssouadHomogeneous hAssouad hδ₀ hδ hAδ_sub
      hE_arc hCδ_coe.subset
    have hCδ_global : (Cδ.card : ℝ) ≤ K₂ * δ ^ (-(t : ℝ)) := by
      have hb := finset_gridBoxes_ball_le hAssouadM hδ₀ (R := R_glob) (by linarith) hx₀A
        (subset_inter Subset.rfl hA_ball) (hCδ_coe.subset.trans (occupiedGridBoxes_mono hAδ_sub))
      have hpow : (2 * R_glob / δ) ^ (t : ℝ) = (2 * R_glob) ^ (t : ℝ) * δ ^ (-(t : ℝ)) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hδ₀.le),
          Real.inv_rpow hδ₀.le, Real.rpow_neg hδ₀.le]
      exact hb.trans_eq (by rw [hpow]; dsimp [K₂, M]; ring)
    have hc1_le : c₁ * δ ^ (-2 : ℝ) ≤ ((E.card : ℝ) / 9) ^ 2 := by
      have hE9 : Real.pi / 360 * δ⁻¹ ≤ (E.card : ℝ) / 9 := by
        linarith [show (Real.pi / 10) / (4 * δ) / 9 = Real.pi / 360 * δ⁻¹ by ring]
      have hd2 : δ⁻¹ ^ 2 = δ ^ (-2 : ℝ) := by
        rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hδ₀.le]; norm_num
      exact (by dsimp [c₁]; rw [mul_pow, hd2] :
        c₁ * δ ^ (-2 : ℝ) = (Real.pi / 360 * δ⁻¹) ^ 2).trans_le
        (by nlinarith [(by positivity : 0 ≤ Real.pi / 360 * δ⁻¹)])
    have hlog_nonneg : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [one_le_div hδ₀]; linarith)
    have hprod1 : c₁ * δ ^ (-2 : ℝ) ≤
        K₁ * δ ^ (-(t : ℝ)) * Real.log (1 / δ) * (Cδ.card : ℝ) ^ 2 := by
      have h1 := (div_le_iff₀ hCδ_pos).mp
        ((div_le_div_of_nonneg_right hc1_le hCδ_pos.le).trans hlow)
      have h2 := mul_le_mul_of_nonneg_right hup hCδ_pos.le
      linarith [show K₁ * δ ^ (-(t : ℝ)) * Real.log (1 / δ) * (Cδ.card : ℝ) * (Cδ.card : ℝ) =
        K₁ * δ ^ (-(t : ℝ)) * Real.log (1 / δ) * (Cδ.card : ℝ) ^ 2 by ring]
    have hCδ_sq : (Cδ.card : ℝ) ^ 2 ≤ K₂ ^ 2 * (δ ^ (-(t : ℝ))) ^ 2 :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hCδ_global 2).trans_eq (mul_pow _ _ _)
    have hrpow3 : δ ^ (-(t : ℝ)) * (δ ^ (-(t : ℝ))) ^ 2 = δ ^ (-3 * (t : ℝ)) := by
      rw [← Real.rpow_natCast (δ ^ _), ← Real.rpow_mul hδ₀.le, ← Real.rpow_add hδ₀]
      congr 1; push_cast; ring
    have hprod2 : c₁ * δ ^ (-2 : ℝ) ≤ K * δ ^ (-3 * (t : ℝ)) * Real.log (1 / δ) :=
      (hprod1.trans (mul_le_mul_of_nonneg_left hCδ_sq (by positivity))).trans
        ((by rw [← hrpow3]; ring :
          K₁ * δ ^ (-(t : ℝ)) * Real.log (1 / δ) * (K₂ ^ 2 * (δ ^ (-(t : ℝ))) ^ 2) =
            (K₁ * K₂ ^ 2) * δ ^ (-3 * (t : ℝ)) * Real.log (1 / δ)).trans_le
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hlog_nonneg))
    have hmul := mul_le_mul_of_nonneg_right hprod2 (sq_nonneg δ)
    have hlhs : c₁ * δ ^ (-2 : ℝ) * δ ^ 2 = c₁ := by
      rw [mul_assoc, ← Real.rpow_natCast δ 2, ← Real.rpow_add hδ₀]; norm_num
    have hrhs : K * δ ^ (-3 * (t : ℝ)) * Real.log (1 / δ) * δ ^ 2 =
        K * δ ^ (2 - 3 * (t : ℝ)) * Real.log (1 / δ) := by
      have h23 : δ ^ (-3 * (t : ℝ)) * δ ^ 2 = δ ^ (2 - 3 * (t : ℝ)) := by
        rw [← Real.rpow_natCast δ 2, ← Real.rpow_add hδ₀]; congr 1; push_cast; ring
      calc K * δ ^ (-3 * (t : ℝ)) * Real.log (1 / δ) * δ ^ 2
          = K * (δ ^ (-3 * (t : ℝ)) * δ ^ 2) * Real.log (1 / δ) := by ring
        _ = _ := by rw [h23]
    rwa [hlhs, hrhs] at hmul
  set η : ℝ := 2 - 3 * (t : ℝ)
  have hη : 0 < η := by dsimp [η]; linarith
  let a : ℝ := η * c₁ / (4 * K)
  have ha_pos : 0 < a := by positivity
  let δ₀ : ℝ := min (1 / 100) (a ^ (2 / η))
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (Real.rpow_pos_of_pos ha_pos _)
  have hspec := hscale_ineq δ₀ hδ₀_pos (min_le_left _ _)
  have hprod_bound : δ₀ ^ η * Real.log (1 / δ₀) ≤ 2 / η * δ₀ ^ (η / 2) := by
    have hlog := Real.log_le_rpow_div (by positivity : 0 ≤ 1 / δ₀) (half_pos hη)
    have h1 : (1 / δ₀) ^ (η / 2) = δ₀ ^ (-(η / 2)) := by
      rw [one_div, Real.inv_rpow hδ₀_pos.le, Real.rpow_neg hδ₀_pos.le]
    exact (mul_le_mul_of_nonneg_left hlog (by positivity)).trans_eq
      (by rw [h1, div_div_eq_mul_div, show δ₀ ^ η * (δ₀ ^ (-(η / 2)) * 2 / η) =
        2 / η * (δ₀ ^ η * δ₀ ^ (-(η / 2))) by ring, ← Real.rpow_add hδ₀_pos,
        show η + -(η / 2) = η / 2 by ring])
  have hδ_eta2 : δ₀ ^ (η / 2) ≤ a :=
    (Real.rpow_le_rpow hδ₀_pos.le (min_le_right _ _) (half_pos hη).le).trans_eq
      (by rw [← Real.rpow_mul ha_pos.le,
        show 2 / η * (η / 2) = 1 by field_simp [hη.ne'], Real.rpow_one])
  have hfinal : c₁ ≤ c₁ / 2 := calc
    c₁ ≤ K * (δ₀ ^ η * Real.log (1 / δ₀)) := by simpa [mul_assoc] using hspec
    _ ≤ K * (2 / η * a) := mul_le_mul_of_nonneg_left
        (hprod_bound.trans (mul_le_mul_of_nonneg_left hδ_eta2 (by positivity))) hK_pos.le
    _ = c₁ / 2 := by dsimp [a]; field_simp [hη.ne', hK_pos.ne']; ring
  linarith

end AssouadLowerBound

end Papers.arxiv_1912_01523

end
