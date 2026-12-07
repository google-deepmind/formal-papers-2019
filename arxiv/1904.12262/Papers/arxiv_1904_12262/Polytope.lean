module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Lev, Máté Matolcsi, "The Fuglede
   conjecture for convex domains is true in all dimensions", arXiv:1904.12262 (v4),
   https://arxiv.org/abs/1904.12262, DOI: https://doi.org/10.4310/acta.2022.v228.n2.a3. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Polytope.NormalCone
public import Papers.arxiv_1904_12262.WeakTiling

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Convex Bodies Weakly Tiling Their Complements Are Polytopes

Formalization of Section 4 of Nir Lev and Máté Matolcsi, *The Fuglede conjecture for convex
domains is true in all dimensions* (`arXiv:1904.12262v4`), under standard Lean axioms.

We formalize exterior unit normal vectors, regular boundary points, inscribed-ball density of
regular boundary points, supporting halfspace intersection over boundary points, infinite sequences
of distinct regular exterior unit normals on non-polytopal convex bodies, neighborhood separation
from the positive-measure difference set, unit mass lower bounds and pairwise disjointness of
translated opposite supporting faces under weak tiling measures, and the weak-tiling Minkowski
polytopality theorem.

## Main declarations

- `Papers.arxiv_1904_12262.IsExteriorUnitNormal`,
  `Papers.arxiv_1904_12262.exists_isExteriorUnitNormal_of_mem_frontier`
- `Papers.arxiv_1904_12262.IsRegularBoundaryPoint`,
  `Papers.arxiv_1904_12262.exteriorUnitNormal`,
  `Papers.arxiv_1904_12262.dense_regularBoundaryPoints`,
  `Papers.arxiv_1904_12262.eq_iInter_supportHalfspace_frontier`,
  `Papers.arxiv_1904_12262.isRegularBoundaryPoint_closedBall_zero_one`
- `Papers.arxiv_1904_12262.exists_seq_regularBoundaryPoint_injective_normal_of_not_isPolytope`
- `Papers.arxiv_1904_12262.exists_nhds_disjoint_vadd_of_notMem_nhds_supportFaceSet`
- `Papers.arxiv_1904_12262.one_le_measure_vadd_neg_supportFaceSet_of_isWeakTilingMeasure`
- `Papers.arxiv_1904_12262.disjoint_vadd_neg_supportFaceSet_of_ne`
- `Papers.arxiv_1904_12262.isPolytope_of_admitsWeakTiling_compl`

## Source correspondence

Compiled `main.tex` (`arXiv:1904.12262v4`), Section 4 (lines
1281–1616):
- Section 4.1 (lines 1309–1356, 1375–1377, 1402–1406): `IsExteriorUnitNormal`,
  `IsRegularBoundaryPoint`, `exteriorUnitNormal`, `exists_isExteriorUnitNormal_of_mem_frontier`,
  `dense_regularBoundaryPoints`, `eq_iInter_supportHalfspace_frontier`.
- Lemma 4.2 (lines 1363–1424):
  `exists_seq_regularBoundaryPoint_injective_normal_of_not_isPolytope`.
- Lemma 4.3 (lines 1430–1473):
  `exists_nhds_disjoint_vadd_of_notMem_nhds_supportFaceSet`.
- Lemma 4.4 (lines 1479–1528):
  `one_le_measure_vadd_neg_supportFaceSet_of_isWeakTilingMeasure`.
- Lemma 4.5 (lines 1534–1580):
  `disjoint_vadd_neg_supportFaceSet_of_ne`.
- Theorem 4.1 (lines 1296–1301, 1586–1615):
  `isPolytope_of_admitsWeakTiling_compl`.
-/

public section
noncomputable section

namespace Papers.arxiv_1904_12262

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Pointwise RealInnerProductSpace Topology

/-! ### 1. Exterior unit normals, regular boundary points, and inscribed-ball density -/

section RegularBoundaryPoints
variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)

/-- A vector `ξ ∈ ℝ^d` is an *exterior unit normal* of `K` at `x` if `x` lies on the topological
boundary of `K`, `‖ξ‖ = 1`, and `x` belongs to the supporting face `Convex.supportFaceSet K ξ`. -/
def IsExteriorUnitNormal (K : Set (EuclideanSpace ℝ (Fin d)))
    (x ξ : EuclideanSpace ℝ (Fin d)) : Prop :=
  x ∈ frontier K ∧ ‖ξ‖ = 1 ∧ x ∈ Convex.supportFaceSet K ξ

theorem isExteriorUnitNormal_def (K : Set (EuclideanSpace ℝ (Fin d)))
    (x ξ : EuclideanSpace ℝ (Fin d)) :
    IsExteriorUnitNormal K x ξ = (x ∈ frontier K ∧ ‖ξ‖ = 1 ∧ x ∈ Convex.supportFaceSet K ξ) := by
  unfold IsExteriorUnitNormal; rfl

@[simp, grind =] theorem isExteriorUnitNormal_iff {K : Set (EuclideanSpace ℝ (Fin d))}
    {x ξ : EuclideanSpace ℝ (Fin d)} :
    IsExteriorUnitNormal K x ξ ↔ x ∈ frontier K ∧ ‖ξ‖ = 1 ∧ x ∈ Convex.supportFaceSet K ξ :=
  Iff.rfl

/-- Boundary membership extracted from `IsExteriorUnitNormal`. -/
theorem IsExteriorUnitNormal.mem_frontier {K : Set (EuclideanSpace ℝ (Fin d))}
    {x ξ : EuclideanSpace ℝ (Fin d)} (h : IsExteriorUnitNormal K x ξ) : x ∈ frontier K := h.1

/-- Unit-norm property extracted from `IsExteriorUnitNormal`. -/
theorem IsExteriorUnitNormal.norm_eq_one {K : Set (EuclideanSpace ℝ (Fin d))}
    {x ξ : EuclideanSpace ℝ (Fin d)} (h : IsExteriorUnitNormal K x ξ) : ‖ξ‖ = 1 := h.2.1

/-- Supporting-face membership extracted from `IsExteriorUnitNormal`. -/
theorem IsExteriorUnitNormal.mem_supportFaceSet {K : Set (EuclideanSpace ℝ (Fin d))}
    {x ξ : EuclideanSpace ℝ (Fin d)} (h : IsExteriorUnitNormal K x ξ) :
    x ∈ Convex.supportFaceSet K ξ := h.2.2

/-- Membership in `K` extracted from `IsExteriorUnitNormal`. -/
theorem IsExteriorUnitNormal.mem_self {K : Set (EuclideanSpace ℝ (Fin d))}
    {x ξ : EuclideanSpace ℝ (Fin d)} (h : IsExteriorUnitNormal K x ξ) : x ∈ K :=
  (Convex.mem_supportFaceSet_iff.mp h.2.2).1

/-- Supporting halfspace inequality `⟪y, ξ⟫ ≤ ⟪x, ξ⟫` for `y ∈ K` under `IsExteriorUnitNormal`. -/
theorem IsExteriorUnitNormal.inner_le {K : Set (EuclideanSpace ℝ (Fin d))}
    {x ξ : EuclideanSpace ℝ (Fin d)} (h : IsExteriorUnitNormal K x ξ)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ K) : ⟪y, ξ⟫ ≤ ⟪x, ξ⟫ :=
  (Convex.mem_supportFaceSet_iff.mp h.2.2).2 y hy

/-- A point `x` is a *regular boundary point* of `K` if `x ∈ frontier K` and `K` admits a unique
exterior unit normal vector at `x`. -/
def IsRegularBoundaryPoint (K : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  x ∈ frontier K ∧ ∃! ξ : EuclideanSpace ℝ (Fin d), IsExteriorUnitNormal K x ξ

theorem isRegularBoundaryPoint_def (K : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    IsRegularBoundaryPoint K x =
      (x ∈ frontier K ∧ ∃! ξ : EuclideanSpace ℝ (Fin d), IsExteriorUnitNormal K x ξ) := by
  unfold IsRegularBoundaryPoint; rfl

@[simp, grind =] theorem isRegularBoundaryPoint_iff {K : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} :
    IsRegularBoundaryPoint K x ↔
      x ∈ frontier K ∧ ∃! ξ : EuclideanSpace ℝ (Fin d), IsExteriorUnitNormal K x ξ := Iff.rfl

/-- Boundary membership extracted from `IsRegularBoundaryPoint`. -/
theorem IsRegularBoundaryPoint.mem_frontier {K : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (h : IsRegularBoundaryPoint K x) : x ∈ frontier K := h.1

/-- Uniqueness of exterior unit normals at a regular boundary point. -/
theorem IsRegularBoundaryPoint.eq_of_isExteriorUnitNormal {K : Set (EuclideanSpace ℝ (Fin d))}
    {x ξ₁ ξ₂ : EuclideanSpace ℝ (Fin d)} (hx : IsRegularBoundaryPoint K x)
    (h₁ : IsExteriorUnitNormal K x ξ₁) (h₂ : IsExteriorUnitNormal K x ξ₂) : ξ₁ = ξ₂ :=
  hx.2.unique h₁ h₂

/-- The unique exterior unit normal vector of `K` at a regular boundary point `x` (returning `0`
when `x` is not a regular boundary point of `K`). -/
def exteriorUnitNormal (K : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : IsRegularBoundaryPoint K x then (isRegularBoundaryPoint_iff.mp h).2.choose else 0

theorem exteriorUnitNormal_def (K : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    exteriorUnitNormal K x = by
      classical
      exact if h : IsRegularBoundaryPoint K x then
        (isRegularBoundaryPoint_iff.mp h).2.choose else 0 := by
  unfold exteriorUnitNormal; rfl

/-- At a regular boundary point `x` of `K`, `exteriorUnitNormal K x` is an exterior unit normal. -/
theorem isExteriorUnitNormal_exteriorUnitNormal {K : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : IsRegularBoundaryPoint K x) :
    IsExteriorUnitNormal K x (exteriorUnitNormal K x) := by
  classical
  rw [exteriorUnitNormal_def, dite_eq_left_of_eq_true (eq_true hx)]
  exact (isRegularBoundaryPoint_iff.mp hx).2.choose_spec.1

/-- Any exterior unit normal at a regular boundary point `x` equals `exteriorUnitNormal K x`. -/
theorem eq_exteriorUnitNormal_of_isExteriorUnitNormal {K : Set (EuclideanSpace ℝ (Fin d))}
    {x ξ : EuclideanSpace ℝ (Fin d)} (hx : IsRegularBoundaryPoint K x)
    (hξ : IsExteriorUnitNormal K x ξ) : ξ = exteriorUnitNormal K x :=
  hx.eq_of_isExteriorUnitNormal hξ (isExteriorUnitNormal_exteriorUnitNormal hx)

private lemma unit_riesz_of_strongDual {f : StrongDual ℝ Euc} (hf : f ≠ 0) :
    ∃ ξ : Euc, ‖ξ‖ = 1 ∧ ∃ r : ℝ, 0 < r ∧ ∀ z : Euc, ⟪z, ξ⟫ = r * f z := by
  let v : Euc := (InnerProductSpace.toDual ℝ Euc).symm f
  have hv_ne : v ≠ 0 := fun hv0 ↦ hf <| by
    simpa [v, hv0] using ((InnerProductSpace.toDual ℝ Euc).apply_symm_apply f).symm
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  refine ⟨‖v‖⁻¹ • v, ?_, ‖v‖⁻¹, inv_pos.mpr hv_pos, fun z ↦ ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  · rw [real_inner_smul_right, real_inner_comm, InnerProductSpace.toDual_symm_apply]

/-- Every boundary point of a closed convex set `K ⊆ ℝ^d` with nonempty interior admits at least
one exterior unit normal vector. -/
theorem exists_isExteriorUnitNormal_of_mem_frontier
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_conv : Convex ℝ K) (hK_closed : IsClosed K)
    (hK_int : (interior K).Nonempty) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier K) :
    ∃ ξ : EuclideanSpace ℝ (Fin d), IsExteriorUnitNormal K x ξ := by
  have hxK : x ∈ K := hK_closed.closure_eq ▸ hx.1
  obtain ⟨f, hf_ne, hf_le⟩ := geometric_hahn_banach_of_nonempty_interior_point hK_conv hx.2 hK_int
  obtain ⟨ξ, hξ_norm, r, hr_pos, hξ_eq⟩ := unit_riesz_of_strongDual hf_ne
  refine ⟨ξ, hx, hξ_norm, Convex.mem_supportFaceSet_iff.mpr ⟨hxK, fun y hy ↦ ?_⟩⟩
  rw [hξ_eq y, hξ_eq x]; exact mul_le_mul_of_nonneg_left (hf_le y hy) hr_pos.le

private lemma inner_lt_of_mem_interior_of_isExteriorUnitNormal
    {K : Set Euc} {p y ξ : Euc} (hp : p ∈ interior K) (hξ : IsExteriorUnitNormal K y ξ) :
    ⟪p, ξ⟫ < ⟪y, ξ⟫ := by
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  have hmem : p + (r / 2) • ξ ∈ K := hball <| by
    rw [Metric.mem_ball, dist_self_add_left, norm_smul, hξ.norm_eq_one, mul_one,
      Real.norm_of_nonneg (half_pos hr_pos).le]
    exact half_lt_self hr_pos
  have hle := hξ.inner_le hmem
  have hξ_sq : ⟪ξ, ξ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hξ.norm_eq_one, one_pow]
  rw [inner_add_left, real_inner_smul_left, hξ_sq, mul_one] at hle; linarith

/-- For any nonzero vector `ξ`, the supporting face `Convex.supportFaceSet K ξ` is contained in
`frontier K`. -/
theorem supportFaceSet_subset_frontier (K : Set (EuclideanSpace ℝ (Fin d)))
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ≠ 0) :
    Convex.supportFaceSet K ξ ⊆ frontier K := by
  intro x hx
  rcases Convex.mem_supportFaceSet_iff.mp hx with ⟨hxK, hmax⟩
  refine ⟨subset_closure hxK, fun hx_int ↦ ?_⟩
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_int)
  have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let s : ℝ := r / (2 * ‖ξ‖)
  have hs_pos : 0 < s := div_pos hr_pos (mul_pos zero_lt_two hnorm_pos)
  have hmem : x + s • ξ ∈ K := hball <| by
    rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hs_pos.le]
    have : s * ‖ξ‖ = r / 2 := by
      dsimp [s]; rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hnorm_pos.ne']
    linarith
  have hle := hmax (x + s • ξ) hmem
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hle
  linarith [mul_pos hs_pos (sq_pos_of_pos hnorm_pos)]

/-- Inscribed-ball density of regular boundary points: for any compact convex set `K ⊆ ℝ^d` with
nonempty interior, the regular boundary points of `K` are dense in `frontier K`. -/
theorem dense_regularBoundaryPoints {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_conv : Convex ℝ K) (hK_cpt : IsCompact K) (hK_int : (interior K).Nonempty) :
    frontier K ⊆ closure {x | IsRegularBoundaryPoint K x} := by
  intro y hy; rw [Metric.mem_closure_iff]; intro ε hε
  have ⟨a, ha_int⟩ := hK_int
  have hyK : y ∈ K := hK_cpt.isClosed.closure_eq ▸ hy.1
  let t : ℝ := min (1 / 2) (ε / (4 * (‖a - y‖ + 1)))
  have ht_pos : 0 < t :=
    lt_min (by norm_num) (div_pos hε (mul_pos (by norm_num) (by positivity)))
  have ht_lt_one : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let c : Euc := y + t • (a - y)
  have hc_int : c ∈ interior K :=
    hK_conv.add_smul_sub_mem_interior hyK ha_int ⟨ht_pos, ht_lt_one.le⟩
  have hdist_cy : dist c y < ε / 2 := by
    rw [dist_eq_norm, add_sub_cancel_left y (t • (a - y)), norm_smul,
      Real.norm_of_nonneg ht_pos.le]
    have htle : t ≤ ε / (4 * (‖a - y‖ + 1)) := min_le_right _ _
    have h1 : t * ‖a - y‖ ≤ ε / (4 * (‖a - y‖ + 1)) * (‖a - y‖ + 1) :=
      (mul_le_mul_of_nonneg_right htle (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have h2 : ε / (4 * (‖a - y‖ + 1)) * (‖a - y‖ + 1) = ε / 4 := by
      have hne : ‖a - y‖ + 1 ≠ 0 := by positivity
      field_simp
    linarith
  have hyF : y ∈ closure (Kᶜ) := by rw [closure_compl]; exact hy.2
  have hc_notF : c ∉ closure (Kᶜ) := by rw [closure_compl, Set.mem_compl_iff, not_not]; exact hc_int
  obtain ⟨x, hxF, hinf_eq⟩ := isClosed_closure.exists_infDist_eq_dist ⟨y, hyF⟩ c
  let r : ℝ := dist c x
  have hr_pos : 0 < r := by
    change 0 < dist c x; rw [← hinf_eq]
    exact (isClosed_closure.notMem_iff_infDist_pos ⟨y, hyF⟩).mp hc_notF
  have hr_lt : r < ε / 2 := by
    change dist c x < ε / 2; rw [← hinf_eq]
    exact (Metric.infDist_le_dist_of_mem hyF).trans_lt hdist_cy
  have hball_sub : Metric.ball c r ⊆ K := fun z hz ↦ by
    by_contra hzK
    have hle : r ≤ dist c z :=
      hinf_eq.symm.trans_le (Metric.infDist_le_dist_of_mem (subset_closure hzK))
    rw [Metric.mem_ball, dist_comm] at hz; linarith
  have hcball_sub : Metric.closedBall c r ⊆ K :=
    closure_ball c hr_pos.ne' ▸ closure_minimal hball_sub hK_cpt.isClosed
  have hxK : x ∈ K := hcball_sub (by rw [Metric.mem_closedBall, dist_comm])
  have hx_fr : x ∈ frontier K := ⟨subset_closure hxK, by rwa [closure_compl] at hxF⟩
  obtain ⟨ξ₀, hξ₀⟩ :=
    exists_isExteriorUnitNormal_of_mem_frontier hK_conv hK_cpt.isClosed hK_int hx_fr
  have huniq : ∀ ξ : Euc, IsExteriorUnitNormal K x ξ → ξ = r⁻¹ • (x - c) := fun ξ hξ ↦ by
    have hmem_K : c + r • ξ ∈ K := hcball_sub <| by
      rw [Metric.mem_closedBall, dist_self_add_left, norm_smul, hξ.norm_eq_one, mul_one,
        Real.norm_of_nonneg hr_pos.le]
    have hle := hξ.inner_le hmem_K
    have hξ_sq : ⟪ξ, ξ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hξ.norm_eq_one, one_pow]
    rw [inner_add_left, real_inner_smul_left, hξ_sq, mul_one] at hle
    have hr_le : r ≤ ⟪x - c, ξ⟫ := by rw [inner_sub_left]; linarith
    have hxc_norm : ‖x - c‖ = r := by rw [← dist_eq_norm, dist_comm]
    have heq : ⟪x - c, ξ⟫ = ‖x - c‖ * ‖ξ‖ := le_antisymm (real_inner_le_norm (x - c) ξ)
      (by rw [hxc_norm, hξ.norm_eq_one, mul_one]; exact hr_le)
    have hcol := inner_eq_norm_mul_iff_real.mp heq
    rw [hξ.norm_eq_one, one_smul, hxc_norm] at hcol
    rw [hcol, inv_smul_smul₀ hr_pos.ne']
  refine ⟨x, ⟨hx_fr, ξ₀, hξ₀, fun ξ hξ ↦ (huniq ξ hξ).trans (huniq ξ₀ hξ₀).symm⟩, ?_⟩
  rw [dist_comm y x]
  calc dist x y ≤ dist x c + dist c y := dist_triangle x c y
    _ = r + dist c y := by rw [dist_comm x c]
    _ < ε / 2 + ε / 2 := add_lt_add hr_lt hdist_cy
    _ = ε := add_halves ε

/-- Intersection of boundary supporting halfspaces: if `K ⊆ ℝ^d` is a compact set with nonempty
interior and `ξ y` is an exterior unit normal vector to `K` at each `y ∈ frontier K`, then `K`
equals the intersection of the closed halfspaces `{z | ⟪z, ξ y⟫ ≤ ⟪y, ξ y⟫}` over all
`y ∈ frontier K`. -/
theorem eq_iInter_supportHalfspace_frontier {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_cpt : IsCompact K) (hK_int : (interior K).Nonempty)
    (ξ : frontier K → EuclideanSpace ℝ (Fin d))
    (hξ : ∀ y : frontier K, IsExteriorUnitNormal K y.1 (ξ y)) :
    K = ⋂ y : frontier K, {z : EuclideanSpace ℝ (Fin d) | ⟪z, ξ y⟫ ≤ ⟪y.1, ξ y⟫} := by
  ext z; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  refine ⟨fun hz y ↦ (hξ y).inner_le hz, fun hz ↦ ?_⟩
  by_contra hzK
  obtain ⟨p, hp_int⟩ := hK_int
  let seg : ℝ → Euc := fun t ↦ (1 - t) • p + t • z
  have hseg_cont : Continuous seg := by dsimp [seg]; fun_prop
  let S : Set ℝ := Set.Icc 0 1 ∩ seg ⁻¹' K
  have hS_closed : IsClosed S := isClosed_Icc.inter (hK_cpt.isClosed.preimage hseg_cont)
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by
    dsimp [seg]; simpa using interior_subset hp_int⟩
  have hS_bdd : BddAbove S := ⟨1, fun t ht ↦ ht.1.2⟩
  let s : ℝ := sSup S
  have hs_mem : s ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hS_bdd
  have hs_nonneg : 0 ≤ s := hs_mem.1.1
  have hs_lt_one : s < 1 := lt_of_le_of_ne hs_mem.1.2 fun hs1 ↦ hzK <| by
    have h1 : (1 - s) • p + s • z ∈ K := hs_mem.2
    rwa [hs1, sub_self, zero_smul, zero_add, one_smul] at h1
  let y₀ : Euc := seg s
  have hy₀_not_int : y₀ ∉ interior K := fun hy₀_int ↦ by
    have hnhds : seg ⁻¹' interior K ∈ 𝓝 s :=
      hseg_cont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hy₀_int)
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    let t : ℝ := min 1 (s + δ / 2)
    have hst : s < t := lt_min hs_lt_one (by linarith)
    have ht_int : seg t ∈ interior K := hball <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hst)]
      linarith [min_le_right 1 (s + δ / 2)]
    have ht_mem : t ∈ S :=
      ⟨⟨hs_nonneg.trans hst.le, min_le_left _ _⟩, Set.mem_preimage.mpr (interior_subset ht_int)⟩
    exact hst.not_ge (le_csSup hS_bdd ht_mem)
  have hs_pos : 0 < s := lt_of_le_of_ne hs_nonneg fun hs0 ↦ hy₀_not_int <| by
    dsimp [y₀, seg]; rw [← hs0, sub_zero, one_smul, zero_smul, add_zero]; exact hp_int
  let y : frontier K := ⟨y₀, subset_closure hs_mem.2, hy₀_not_int⟩
  have hp_lt : ⟪p, ξ y⟫ < ⟪y₀, ξ y⟫ :=
    inner_lt_of_mem_interior_of_isExteriorUnitNormal hp_int (hξ y)
  have hy₀_inner : ⟪y₀, ξ y⟫ = (1 - s) * ⟪p, ξ y⟫ + s * ⟪z, ξ y⟫ := by
    dsimp [y₀, seg]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  linarith [mul_lt_mul_of_pos_left hp_lt (sub_pos.mpr hs_lt_one),
    mul_le_mul_of_nonneg_left (hz y) hs_pos.le,
    show (1 - s) * ⟪y₀, ξ y⟫ + s * ⟪y₀, ξ y⟫ = ⟪y₀, ξ y⟫ by ring]

/-- Every unit vector `x ∈ ℝ^d` (`‖x‖ = 1`) is a regular boundary point of the closed Euclidean
unit ball `Metric.closedBall 0 1`, with unique exterior unit normal `x`. -/
theorem isRegularBoundaryPoint_closedBall_zero_one
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = 1) :
    IsRegularBoundaryPoint (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) x ∧
      IsExteriorUnitNormal (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) x x := by
  have hnt : Nontrivial Euc := ⟨⟨x, 0, norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)⟩⟩
  have hx_fr : x ∈ frontier (Metric.closedBall (0 : Euc) 1) := by
    rw [frontier_closedBall (0 : Euc) one_ne_zero, Metric.mem_sphere, dist_zero_right]; exact hx
  have hx_ext : IsExteriorUnitNormal (Metric.closedBall (0 : Euc) 1) x x := by
    refine ⟨hx_fr, hx, Convex.mem_supportFaceSet_iff.mpr ⟨by simp [hx], fun y hy ↦ ?_⟩⟩
    have hy1 : ‖y‖ ≤ 1 := by simpa using hy
    calc ⟪y, x⟫ ≤ ‖y‖ * ‖x‖ := real_inner_le_norm y x
      _ ≤ 1 * 1 := by rw [hx]; linarith
      _ = ⟪x, x⟫ := by rw [real_inner_self_eq_norm_sq, hx, one_pow, mul_one]
  refine ⟨⟨hx_fr, x, hx_ext, fun ξ hξ ↦ ?_⟩, hx_ext⟩
  have hξ_mem : ξ ∈ Metric.closedBall (0 : Euc) 1 := by simp [hξ.norm_eq_one]
  have h1 : 1 ≤ ⟪x, ξ⟫ := by
    have h := hξ.inner_le hξ_mem
    rwa [real_inner_self_eq_norm_sq, hξ.norm_eq_one, one_pow] at h
  have heq : ⟪x, ξ⟫ = ‖x‖ * ‖ξ‖ := le_antisymm (real_inner_le_norm x ξ)
    (by rw [hx, hξ.norm_eq_one, mul_one]; exact h1)
  have hcol := inner_eq_norm_mul_iff_real.mp heq
  rw [hx, hξ.norm_eq_one, one_smul, one_smul] at hcol; exact hcol.symm

end RegularBoundaryPoints

/-! ### 2. Infinite sequence of distinct regular normals on non-polytopes (Lemma 4.2) -/

section NonPolytopeSequence
variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)

private lemma exists_regularBoundaryPoint_notMem_finset_of_not_isPolytope
    {K : Set Euc} (hK_conv : Convex ℝ K) (hK_cpt : IsCompact K) (hK_int : (interior K).Nonempty)
    (hnot : ¬ Convex.IsPolytope K) (S : Finset (Euc × Euc))
    (hS : ∀ q ∈ S, IsExteriorUnitNormal K q.1 q.2) :
    ∃ x ξ : Euc, IsRegularBoundaryPoint K x ∧ IsExteriorUnitNormal K x ξ ∧
      ∀ q ∈ S, ξ ≠ q.2 := by
  classical
  let F : Set Euc := ⋃ q ∈ S, Convex.supportFaceSet K q.2
  have hF_closed : IsClosed F :=
    S.finite_toSet.isClosed_biUnion fun q _ ↦ (Convex.isCompact_supportFaceSet hK_cpt q.2).isClosed
  have hnot_sub : ¬ frontier K ⊆ F := fun hsub ↦ hnot <| by
    have hex : ∀ y : frontier K, ∃ q : S, y.1 ∈ Convex.supportFaceSet K q.1.2 := fun y ↦ by
      obtain ⟨q, hqS, hyq⟩ := Set.mem_iUnion₂.mp (hsub y.2); exact ⟨⟨q, hqS⟩, hyq⟩
    choose qy hqy using hex
    have hnorm_y : ∀ y : frontier K, IsExteriorUnitNormal K y.1 (qy y).1.2 := fun y ↦
      ⟨y.2, (hS (qy y).1 (qy y).2).norm_eq_one, hqy y⟩
    have heq_inner : ∀ y : frontier K, ⟪y.1, (qy y).1.2⟫ = ⟪(qy y).1.1, (qy y).1.2⟫ := fun y ↦
      le_antisymm ((hS (qy y).1 (qy y).2).inner_le (Convex.mem_supportFaceSet_iff.mp (hqy y)).1)
        ((Convex.mem_supportFaceSet_iff.mp (hqy y)).2 _ (hS (qy y).1 (qy y).2).mem_self)
    have hK_fr := eq_iInter_supportHalfspace_frontier hK_cpt hK_int (fun y ↦ (qy y).1.2) hnorm_y
    let e := S.equivFin
    let l : Fin S.card → StrongDual ℝ Euc := fun i ↦ innerSL ℝ (e.symm i).1.2
    let c : Fin S.card → ℝ := fun i ↦ ⟪(e.symm i).1.1, (e.symm i).1.2⟫
    have hK_eq : K = ⋂ i : Fin S.card, (l i).supportingHalfspace (c i) := by
      ext z
      simp only [Set.mem_iInter, ContinuousLinearMap.mem_supportingHalfspace_iff, l, c,
        innerSL_apply_apply, real_inner_comm]
      refine ⟨fun hz i ↦ (hS (e.symm i).1 (e.symm i).2).inner_le hz, fun hz ↦ ?_⟩
      rw [hK_fr]; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      intro y; rw [heq_inner y]; simpa using hz (e (qy y))
    have hpolyh : Convex.IsCompactPolyhedron K :=
      Convex.isCompactPolyhedron_iff_exists_halfspace.mpr
        ⟨hK_int.mono interior_subset, hK_cpt, S.card, l, c, hK_eq⟩
    exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hpolyh).2
  obtain ⟨y₀, hy₀_fr, hy₀_notF⟩ := Set.not_subset.mp hnot_sub
  obtain ⟨x, hxFc, hx_reg⟩ :=
    mem_closure_iff.mp (dense_regularBoundaryPoints hK_conv hK_cpt hK_int hy₀_fr)
      Fᶜ hF_closed.isOpen_compl hy₀_notF
  refine ⟨x, exteriorUnitNormal K x, hx_reg, isExteriorUnitNormal_exteriorUnitNormal hx_reg,
    fun q hqS hξ_eq ↦ hxFc (Set.mem_iUnion₂.mpr ⟨q, hqS, ?_⟩)⟩
  rw [← hξ_eq]; exact (isExteriorUnitNormal_exteriorUnitNormal hx_reg).mem_supportFaceSet

/-- If a compact convex set `K ⊆ ℝ^d` with nonempty interior is not a convex polytope, then there
exists an infinite sequence `xs` of regular boundary points of `K` whose exterior unit normal
vectors `ξs` are pairwise distinct. -/
theorem exists_seq_regularBoundaryPoint_injective_normal_of_not_isPolytope
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_conv : Convex ℝ K) (hK_cpt : IsCompact K)
    (hK_int : (interior K).Nonempty) (hnot : ¬ Convex.IsPolytope K) :
    ∃ xs ξs : ℕ → EuclideanSpace ℝ (Fin d),
      (∀ n, IsRegularBoundaryPoint K (xs n) ∧ IsExteriorUnitNormal K (xs n) (ξs n)) ∧
        Function.Injective ξs := by
  classical
  let nextPair : Finset (Euc × Euc) → Euc × Euc := fun S ↦
    if hS : ∀ q ∈ S, IsExteriorUnitNormal K q.1 q.2 then
      let ex := exists_regularBoundaryPoint_notMem_finset_of_not_isPolytope
        hK_conv hK_cpt hK_int hnot S hS
      (ex.choose, ex.choose_spec.choose)
    else (0, 0)
  let hist : ℕ → Finset (Euc × Euc) := fun n ↦ Nat.rec ∅ (fun _ S ↦ insert (nextPair S) S) n
  have hhist_valid : ∀ n, ∀ q ∈ hist n,
      IsRegularBoundaryPoint K q.1 ∧ IsExteriorUnitNormal K q.1 q.2 := by
    intro n; induction n with
    | zero => intro _ hq; simp [hist] at hq
    | succ n ih =>
      have hS : ∀ q ∈ hist n, IsExteriorUnitNormal K q.1 q.2 := fun q hq ↦ (ih q hq).2
      have hnext : IsRegularBoundaryPoint K (nextPair (hist n)).1 ∧
          IsExteriorUnitNormal K (nextPair (hist n)).1 (nextPair (hist n)).2 := by
        dsimp only [nextPair]; rw [dite_eq_left_of_eq_true (eq_true hS)]
        have hspec := (exists_regularBoundaryPoint_notMem_finset_of_not_isPolytope
          hK_conv hK_cpt hK_int hnot (hist n) hS).choose_spec.choose_spec
        exact ⟨hspec.1, hspec.2.1⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact hnext
      · exact ih q hq'
  have hnext_notMem : ∀ n, ∀ q ∈ hist n, (nextPair (hist n)).2 ≠ q.2 := fun n ↦ by
    have hS : ∀ q ∈ hist n, IsExteriorUnitNormal K q.1 q.2 := fun q hq ↦ (hhist_valid n q hq).2
    dsimp only [nextPair]; rw [dite_eq_left_of_eq_true (eq_true hS)]
    exact (exists_regularBoundaryPoint_notMem_finset_of_not_isPolytope
      hK_conv hK_cpt hK_int hnot (hist n) hS).choose_spec.choose_spec.2.2
  have hmem_hist_of_lt : ∀ {m n : ℕ}, m < n → nextPair (hist m) ∈ hist n := by
    intro m n hlt; induction hlt with
    | refl => exact Finset.mem_insert_self _ _
    | step _ ih => exact Finset.mem_insert_of_mem ih
  refine ⟨fun n ↦ (nextPair (hist n)).1, fun n ↦ (nextPair (hist n)).2,
    fun n ↦ hhist_valid (n + 1) (nextPair (hist n)) (Finset.mem_insert_self _ _),
    fun m n heq ↦ ?_⟩
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact absurd heq.symm (hnext_notMem n _ (hmem_hist_of_lt hlt))
  · rfl
  · exact absurd heq (hnext_notMem m _ (hmem_hist_of_lt hgt))

end NonPolytopeSequence

/-! ### 3. Neighborhood separation, weak-tiling mass bound, and disjointness -/

section WeakTilingPolytope
variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)

/-- If `K ⊆ ℝ^d` is a compact convex set with nonempty interior, `x` is a regular boundary point of
`K` with exterior unit normal `ξ`, and `U` is an open neighborhood of
`x +ᵥ (-Convex.supportFaceSet K (-ξ))`, then `x` admits an open neighborhood `V` such that no
translate `t +ᵥ K` with `t ∈ (posDiffSet K)ᶜ` meets `V` unless `t ∈ U`. -/
theorem exists_nhds_disjoint_vadd_of_notMem_nhds_supportFaceSet
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_conv : Convex ℝ K) (hK_cpt : IsCompact K)
    (hK_int : (interior K).Nonempty) {x ξ : EuclideanSpace ℝ (Fin d)}
    (hx : IsRegularBoundaryPoint K x) (hξ : IsExteriorUnitNormal K x ξ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_open : IsOpen U)
    (hU_sub : x +ᵥ (-Convex.supportFaceSet K (-ξ)) ⊆ U) :
    ∃ V : Set (EuclideanSpace ℝ (Fin d)), IsOpen V ∧ x ∈ V ∧
      ∀ t ∈ (posDiffSet K)ᶜ, ((t +ᵥ K) ∩ V).Nonempty → t ∈ U := by
  by_contra hcontra; push Not at hcontra
  have hex : ∀ n : ℕ, ∃ t k : Euc,
      t ∈ (posDiffSet K)ᶜ ∧ t ∈ Uᶜ ∧ k ∈ K ∧ dist (t + k) x < (n + 1 : ℝ)⁻¹ := fun n ↦ by
    have hpos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
    obtain ⟨t, ht_pos, ⟨z, ⟨k, hkK, rfl⟩, hz_ball⟩, ht_notU⟩ :=
      hcontra (Metric.ball x (n + 1 : ℝ)⁻¹) Metric.isOpen_ball (Metric.mem_ball_self hpos)
    exact ⟨t, k, ht_pos, ht_notU, hkK, Metric.mem_ball.mp hz_ball⟩
  choose ts ks hts_pos hts_U hks_K hdist using hex
  have hxk_tendsto : Tendsto (fun n ↦ ts n + ks n) atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hdist n).le)
      (by simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  obtain ⟨k₀, hk₀K, φ, hφ_mono, hk_sub⟩ := hK_cpt.tendsto_subseq hks_K
  let t : Euc := x - k₀
  have ht_sub : Tendsto (fun n ↦ ts (φ n)) atTop (𝓝 t) := by
    simpa [t, add_sub_cancel_right] using (hxk_tendsto.comp hφ_mono.tendsto_atTop).sub hk_sub
  have hpos_closed : IsClosed (posDiffSet K)ᶜ :=
    (isOpen_posDiffSet hK_cpt.isClosed.measurableSet hK_cpt.isBounded.measure_lt_top).isClosed_compl
  have ht_pos : t ∈ (posDiffSet K)ᶜ :=
    hpos_closed.mem_of_tendsto ht_sub (Filter.Eventually.of_forall fun n ↦ hts_pos (φ n))
  have ht_notU : t ∈ Uᶜ :=
    hU_open.isClosed_compl.mem_of_tendsto ht_sub (Filter.Eventually.of_forall fun n ↦ hts_U (φ n))
  have hdisj_int : Disjoint (interior K) (interior (t +ᵥ K)) := by
    rw [Set.disjoint_iff_inter_eq_empty]; by_contra hne
    have hvol_pos : 0 < volume (interior K ∩ interior (t +ᵥ K)) :=
      (isOpen_interior.inter isOpen_interior).measure_pos volume (Set.nonempty_iff_ne_empty.mpr hne)
    exact ht_pos (mem_posDiffSet_iff.mpr
      (hvol_pos.trans_le (measure_mono (Set.inter_subset_inter interior_subset interior_subset))))
  have htK_int_ne : (interior (t +ᵥ K)).Nonempty := by
    obtain ⟨p, hp⟩ := hK_int
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
    refine ⟨t + p, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r, hr, fun z hz ↦ ?_⟩)⟩
    refine ⟨z - t, hb ?_, add_sub_cancel t z⟩
    rwa [Metric.mem_ball, dist_eq_norm, show (z - t) - p = z - (t + p) by abel, ← dist_eq_norm]
  obtain ⟨f, u, hf_ne, hfK, hf_int⟩ := geometric_hahn_banach_of_nonempty_interior
    hK_conv (hK_conv.vadd t).interior hdisj_int hK_int htK_int_ne
  have hftK : ∀ b ∈ t +ᵥ K, u ≤ f b := fun b hb ↦ by
    have hcl := (hK_conv.vadd t).closure_interior_eq_closure_of_nonempty_interior htK_int_ne
    have hsub : interior (t +ᵥ K) ⊆ {z : Euc | u ≤ f z} := fun z hz ↦ hf_int z hz
    exact closure_minimal hsub (isClosed_le continuous_const f.continuous)
      (hcl.symm ▸ subset_closure hb)
  obtain ⟨η, hη_norm, r, hr_pos, hη_eq⟩ := unit_riesz_of_strongDual hf_ne
  have hx_tK : x ∈ t +ᵥ K := ⟨k₀, hk₀K, sub_add_cancel x k₀⟩
  have hx_eq_ru : ⟪x, η⟫ = r * u := le_antisymm
    (by rw [hη_eq x]; exact mul_le_mul_of_nonneg_left (hfK x hξ.mem_self) hr_pos.le)
    (by rw [hη_eq x]; exact mul_le_mul_of_nonneg_left (hftK x hx_tK) hr_pos.le)
  have hη_ext : IsExteriorUnitNormal K x η :=
    ⟨hx.mem_frontier, hη_norm, Convex.mem_supportFaceSet_iff.mpr ⟨hξ.mem_self, fun a ha ↦ by
      rw [hx_eq_ru, hη_eq a]; exact mul_le_mul_of_nonneg_left (hfK a ha) hr_pos.le⟩⟩
  have hη_eq_ξ : η = ξ := hx.eq_of_isExteriorUnitNormal hη_ext hξ
  have hk₀_supp : x - t ∈ Convex.supportFaceSet K (-ξ) := by
    refine Convex.mem_supportFaceSet_iff.mpr ⟨(sub_sub_cancel x k₀) ▸ hk₀K, fun z hz ↦ ?_⟩
    have hle : ⟪x, ξ⟫ ≤ ⟪t + z, ξ⟫ := by
      rw [← hη_eq_ξ, hx_eq_ru, hη_eq (t + z)]
      exact mul_le_mul_of_nonneg_left (hftK (t + z) ⟨z, hz, rfl⟩) hr_pos.le
    rw [inner_neg_right, inner_neg_right, inner_sub_left]; rw [inner_add_left] at hle; linarith
  exact ht_notU (hU_sub
    ⟨-(x - t), Set.neg_mem_neg.mpr hk₀_supp, by dsimp only; rw [vadd_eq_add]; abel⟩)

/-- For any compact convex set `K ⊆ ℝ^d` with nonempty interior and any weak tiling measure `μ` of
`Kᶜ` by translates of `K`, at every regular boundary point `x` of `K` with exterior unit normal `ξ`
one has `1 ≤ μ (x +ᵥ (-Convex.supportFaceSet K (-ξ)))`. -/
theorem one_le_measure_vadd_neg_supportFaceSet_of_isWeakTilingMeasure
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_conv : Convex ℝ K) (hK_cpt : IsCompact K)
    (hK_int : (interior K).Nonempty) {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsWeakTilingMeasure K Kᶜ μ) {x ξ : EuclideanSpace ℝ (Fin d)}
    (hx : IsRegularBoundaryPoint K x) (hξ : IsExteriorUnitNormal K x ξ) :
    (1 : ℝ≥0∞) ≤ μ (x +ᵥ (-Convex.supportFaceSet K (-ξ))) := by
  let _ : IsLocallyFiniteMeasure μ := hμ.isLocallyFiniteMeasure
  by_contra hlt
  replace hlt : μ (x +ᵥ (-Convex.supportFaceSet K (-ξ))) < 1 := not_le.mp hlt
  obtain ⟨U, hU_sub, hU_open, hμU_lt⟩ :=
    Set.exists_isOpen_lt_of_lt (x +ᵥ (-Convex.supportFaceSet K (-ξ))) 1 hlt
  obtain ⟨V, hV_open, hxV, hV_disj⟩ :=
    exists_nhds_disjoint_vadd_of_notMem_nhds_supportFaceSet
      hK_conv hK_cpt hK_int hx hξ hU_open hU_sub
  let μ₁ : Measure Euc := μ.restrict U
  let μ₂ : Measure Euc := μ.restrict Uᶜ
  have hμ_decomp : μ₁ + μ₂ = μ := Measure.restrict_add_restrict_compl hU_open.measurableSet
  have hμ₁_fin : IsFiniteMeasure μ₁ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hμU_lt.trans ENNReal.one_lt_top⟩
  have hK_meas : MeasurableSet K := hK_cpt.isClosed.measurableSet
  have hK_bdd : Bornology.IsBounded K := hK_cpt.isBounded
  have hsupp : Measure.support μ ⊆ (posDiffSet K)ᶜ :=
    support_subset_compl_posDiffSet_of_isWeakTilingMeasure hK_meas hK_bdd hμ
  have hμ_posDiff_zero : μ (posDiffSet K) = 0 :=
    measure_mono_null (Set.subset_compl_comm.mp hsupp) (Measure.measure_compl_support (μ := μ))
  have hμ₂_bad_zero : μ₂ (posDiffSet K ∪ U) = 0 := by
    refine nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans ?_)
    have h1 : μ₂ (posDiffSet K) = 0 :=
      measure_mono_null Set.Subset.rfl
        (nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans hμ_posDiff_zero.le))
    have h2 : μ₂ U = 0 := by
      rw [Measure.restrict_apply hU_open.measurableSet, Set.inter_compl_self, measure_empty]
    simp [h1, h2]
  have hconv_μ₂_zero : ∀ z ∈ V, indicatorConv K μ₂ z = 0 := fun z hzV ↦ by
    rw [indicatorConv_apply]; refine integral_eq_zero_of_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr hμ₂_bad_zero] with t ht
    rw [Set.mem_compl_iff, Set.mem_union, not_or] at ht
    exact Set.indicator_of_notMem
      (fun hzt ↦ ht.2 (hV_disj t ht.1 ⟨z, ⟨z - t, hzt, add_sub_cancel t z⟩, hzV⟩)) _
  have hμU_real_lt : μ₁.real Set.univ < 1 := by
    rw [Measure.real_def, Measure.restrict_apply_univ]
    exact (ENNReal.toReal_lt_toReal (hμU_lt.trans ENNReal.one_lt_top).ne ENNReal.one_ne_top).mpr
      hμU_lt |>.trans_eq ENNReal.toReal_one
  have hconv_lt_one : ∀ z ∈ V, indicatorConv K μ z < 1 := fun z hzV ↦ by
    rw [← hμ_decomp, indicatorConv_add_measure hK_meas hK_bdd μ₁ μ₂ z, hconv_μ₂_zero z hzV,
      add_zero]
    exact (indicatorConv_le_measureReal_univ K μ₁ z).trans_lt hμU_real_lt
  have hW_ne : (V ∩ Kᶜ).Nonempty := by
    have hx_cl : x ∈ closure (Kᶜ) := by rw [closure_compl]; exact hx.mem_frontier.2
    exact mem_closure_iff.mp hx_cl V hV_open hxV
  have hW_pos : 0 < volume (V ∩ Kᶜ) :=
    (hV_open.inter hK_cpt.isClosed.isOpen_compl).measure_pos volume hW_ne
  have hW_null : volume (V ∩ Kᶜ) = 0 := by
    refine measure_mono_null (fun z ⟨hzV, hzKc⟩ ↦ ?_) (ae_iff.mp hμ.ae_eq)
    simp only [Set.mem_ofPred_eq, Set.indicator_of_mem hzKc]
    exact (hconv_lt_one z hzV).ne
  exact hW_pos.ne' hW_null

/-- If `x` is a boundary point of a set `K ⊆ ℝ^d` with exterior unit normal `ξ`, and `x'` is a
regular boundary point of `K` with exterior unit normal `ξ' ≠ ξ`, then the translated opposite
supporting faces `x +ᵥ (-Convex.supportFaceSet K (-ξ))` and
`x' +ᵥ (-Convex.supportFaceSet K (-ξ'))` are disjoint. -/
theorem disjoint_vadd_neg_supportFaceSet_of_ne
    {K : Set (EuclideanSpace ℝ (Fin d))} {x ξ x' ξ' : EuclideanSpace ℝ (Fin d)}
    (hξ : IsExteriorUnitNormal K x ξ) (hx' : IsRegularBoundaryPoint K x')
    (hξ' : IsExteriorUnitNormal K x' ξ') (hne : ξ ≠ ξ') :
    Disjoint (x +ᵥ (-Convex.supportFaceSet K (-ξ)))
      (x' +ᵥ (-Convex.supportFaceSet K (-ξ'))) := by
  rw [Set.disjoint_left]
  rintro t ⟨w, hw_neg, rfl⟩ ⟨w', hw'_neg, ht_eq⟩
  let y : Euc := -w; let y' : Euc := -w'
  rcases Convex.mem_supportFaceSet_iff.mp (Set.mem_neg.mp hw_neg) with ⟨_, hy_max⟩
  rcases Convex.mem_supportFaceSet_iff.mp (Set.mem_neg.mp hw'_neg) with ⟨hy'K, _⟩
  have hx'_lt : ⟪x', ξ⟫ < ⟪x, ξ⟫ := lt_of_le_of_ne (hξ.inner_le hξ'.mem_self) fun heq ↦ hne <| by
    have hξ_at_x' : IsExteriorUnitNormal K x' ξ :=
      ⟨hξ'.mem_frontier, hξ.norm_eq_one,
        Convex.mem_supportFaceSet_iff.mpr ⟨hξ'.mem_self, fun z hz ↦ heq ▸ hξ.inner_le hz⟩⟩
    exact hx'.eq_of_isExteriorUnitNormal hξ_at_x' hξ'
  have hy_le_y' : ⟪y, ξ⟫ ≤ ⟪y', ξ⟫ := by
    have h := hy_max y' hy'K; rw [inner_neg_right, inner_neg_right] at h; linarith
  have hdiff : x - y = x' - y' := by
    dsimp [y, y']; simpa [vadd_eq_add, sub_eq_add_neg] using ht_eq.symm
  have hinner_diff : ⟪x, ξ⟫ - ⟪y, ξ⟫ = ⟪x', ξ⟫ - ⟪y', ξ⟫ := by
    rw [← inner_sub_left, ← inner_sub_left, hdiff]
  linarith

/-- Weak-tiling Minkowski polytopality theorem: if `K ⊆ ℝ^d` is a compact convex set with nonempty
interior whose complement `Kᶜ` admits a weak tiling by translates of `K`, then `K` is a convex
polytope. -/
theorem isPolytope_of_admitsWeakTiling_compl
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_conv : Convex ℝ K) (hK_cpt : IsCompact K)
    (hK_int : (interior K).Nonempty) (hw : AdmitsWeakTiling K Kᶜ) :
    Convex.IsPolytope K := by
  obtain ⟨μ, hμ⟩ := admitsWeakTiling_iff.mp hw
  let _ : IsLocallyFiniteMeasure μ := hμ.isLocallyFiniteMeasure
  by_contra hnot
  obtain ⟨xs, ξs, hseq, hinj⟩ :=
    exists_seq_regularBoundaryPoint_injective_normal_of_not_isPolytope
      hK_conv hK_cpt hK_int hnot
  let S : ℕ → Set Euc := fun n ↦ xs n +ᵥ (-Convex.supportFaceSet K (-ξs n))
  have hS_meas : ∀ n, MeasurableSet (S n) := fun n ↦
    ((Convex.isCompact_supportFaceSet hK_cpt (-ξs n)).isClosed.measurableSet.neg).const_vadd (xs n)
  have hS_one_le : ∀ n, (1 : ℝ≥0∞) ≤ μ (S n) := fun n ↦
    one_le_measure_vadd_neg_supportFaceSet_of_isWeakTilingMeasure
      hK_conv hK_cpt hK_int hμ (hseq n).1 (hseq n).2
  have hS_disj : Pairwise (fun m n ↦ Disjoint (S m) (S n)) := fun m n hmn ↦
    disjoint_vadd_neg_supportFaceSet_of_ne (hseq m).2 (hseq n).1 (hseq n).2 (hinj.ne hmn)
  have hS_sub : (⋃ n, S n) ⊆ K - K := by
    refine Set.iUnion_subset fun n z hz ↦ ?_
    rcases hz with ⟨w, hw_neg, hw_eq⟩
    have hy_supp : -w ∈ Convex.supportFaceSet K (-ξs n) := Set.mem_neg.mp hw_neg
    rw [← hw_eq]; dsimp only; rw [vadd_eq_add, ← sub_neg_eq_add]
    exact Set.sub_mem_sub (hseq n).2.mem_self (Convex.mem_supportFaceSet_iff.mp hy_supp).1
  have hKK_fin : μ (K - K) < ⊤ := (hK_cpt.isBounded.sub hK_cpt.isBounded).measure_lt_top
  have hKK_top : μ (K - K) = ⊤ := top_unique <| by
    calc (⊤ : ℝ≥0∞) = ∑' _n : ℕ, (1 : ℝ≥0∞) :=
            (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
      _ ≤ ∑' n : ℕ, μ (S n) := tsum_le_tsum hS_one_le
      _ = μ (⋃ n, S n) := (measure_iUnion hS_disj hS_meas).symm
      _ ≤ μ (K - K) := measure_mono hS_sub
  exact hKK_fin.ne hKK_top

end WeakTilingPolytope

end Papers.arxiv_1904_12262
