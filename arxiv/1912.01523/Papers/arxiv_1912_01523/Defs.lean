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

public import PaperLib.Analysis.TwoEndsFurstenberg.FurstenbergSet
public import PaperLib.Topology.MetricSpace.AssouadDimension
public import PaperLib.Topology.MetricSpace.LowerBoxDimension

/-!
# Dipole Kakeya Sets, Dimension Preliminaries, and Open Problem

This module establishes the foundational definitions, dimension comparison lemmas, and open
problem statement for the formalization of Pablo Shmerkin and Han Yu, *On sets containing a unit
distance in every direction* (`arXiv:1912.01523`, Discrete Analysis 2021:5, DOI
`10.19086/da.22058`), covering Sections 1 and 2.

## Main declarations

1. **Dipole Kakeya sets ($\mathcal{DK}_n$)**:
   - `Papers.arxiv_1912_01523.IsDipoleKakeyaSet`: bounded sets $A \subseteq \mathbb{R}^n$ with
     $S^{n-1} \subseteq A - A$, with API lemmas `isDipoleKakeyaSet_def`, `isDipoleKakeyaSet_iff`,
     `IsDipoleKakeyaSet.isBounded`, `IsDipoleKakeyaSet.sphere_subset_sub`,
     `IsDipoleKakeyaSet.exists_pair_sub_eq`, `IsDipoleKakeyaSet.closure`,
     `IsDipoleKakeyaSet.mono`, and
     `isDipoleKakeyaSet_closure_of_sphere_subset_closure_sub`.
   - `Papers.arxiv_1912_01523.isCompact_closedBall_one`,
     `Papers.arxiv_1912_01523.isDipoleKakeyaSet_closedBall_one`,
     `Papers.arxiv_1912_01523.exists_isDipoleKakeyaSet_nonempty_sphere`,
     `Papers.arxiv_1912_01523.not_isDipoleKakeyaSet_singleton`,
     `Papers.arxiv_1912_01523.not_isDipoleKakeyaSet_univ`: compactness, non-vacuity, and
     sharpness witnesses.
2. **Open problem**:
   - `Papers.arxiv_1912_01523.Problem12`, `Papers.arxiv_1912_01523.problem12_def`,
     `Papers.arxiv_1912_01523.problem12_iff`,
     `Papers.arxiv_1912_01523.iInf_upperBoxDim_eq_iInf_isDipoleKakeyaSet`,
     `Papers.arxiv_1912_01523.iInf_lowerBoxDim_eq_iInf_isDipoleKakeyaSet`: open problem on the
     infimal upper ($3/4$) and lower ($2/3$) box dimensions over sets in $\mathbb{R}^2$ whose
     difference set contains $S^1$.
3. **Dimension comparisons, finite stability, and the $(n - 1) / 2$ lower bound**:
   - `Papers.arxiv_1912_01523.coveringNumber_union_le`,
     `Papers.arxiv_1912_01523.upperBoxDim_union`,
     `Papers.arxiv_1912_01523.upperBoxDim_union_three`: finite stability of `Metric.upperBoxDim`.
   - `Papers.arxiv_1912_01523.lowerBoxDim_image_le_of_lipschitzWith`,
     `Papers.arxiv_1912_01523.lowerBoxDim_prod_self_le`,
     `Papers.arxiv_1912_01523.lowerBoxDim_prod_self`: Lipschitz monotonicity and product identity
     $\underline{\dim}_{\mathrm{B}}(A \times A) = 2 \underline{\dim}_{\mathrm{B}}(A)$.
   - `Papers.arxiv_1912_01523.IsDipoleKakeyaSet.half_finrank_sub_one_le_lowerBoxDim`: trivial
     lower bound $(n - 1) / 2 \le \underline{\dim}_{\mathrm{B}}(A)$ for $n \ge 1$ and
     $A \in \mathcal{DK}_n$.
   - `Papers.arxiv_1912_01523.dimension_hierarchy_of_isBounded`: the hierarchy
     $\dim_{\mathrm{H}}(A) \le \underline{\dim}_{\mathrm{B}}(A) \le \overline{\dim}_{\mathrm{B}}(A)
     \le \dim_{\mathrm{A}}(A)$ for bounded sets.

## Source correspondence

- Section 1 (`Introduction`): `IsDipoleKakeyaSet`,
  `IsDipoleKakeyaSet.half_finrank_sub_one_le_lowerBoxDim`, and  (`Problem12`).
- Section 2: `dimension_hierarchy_of_isBounded` and `upperBoxDim_union`.

## Formalization Notes

None.
-/

@[expose] public section

open Bornology Set
open scoped ENNReal Function NNReal Pointwise Topology

namespace Papers.arxiv_1912_01523

/-! ### 1. Dipole Kakeya Sets and Open Problem -/

section DipoleKakeyaSets

/-- A subset $A \subseteq \mathbb{R}^n$ is a *dipole Kakeya set* ($A \in \mathcal{DK}_n$) if
$A$ is bounded and every point on the unit sphere $S(0, 1) \subseteq \mathbb{R}^n$ is realized as a
difference $y - x$ with $x, y \in A$. -/
def IsDipoleKakeyaSet (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  Bornology.IsBounded A ∧ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ A - A

/-- Definitional unfolding of `IsDipoleKakeyaSet`. -/
theorem isDipoleKakeyaSet_def (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    IsDipoleKakeyaSet n A =
      (Bornology.IsBounded A ∧ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ A - A) :=
  rfl

/-- Logical characterization of `IsDipoleKakeyaSet`. -/
@[simp, grind =]
theorem isDipoleKakeyaSet_iff {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))} :
    IsDipoleKakeyaSet n A ↔
      Bornology.IsBounded A ∧ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ A - A :=
  Iff.rfl

/-- Every dipole Kakeya set is bounded. -/
theorem IsDipoleKakeyaSet.isBounded {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsDipoleKakeyaSet n A) : Bornology.IsBounded A :=
  hA.1

/-- The difference set $A - A$ of a dipole Kakeya set contains the unit sphere $S(0, 1)$. -/
theorem IsDipoleKakeyaSet.sphere_subset_sub {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsDipoleKakeyaSet n A) : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ A - A :=
  hA.2

/-- Every unit vector $e \in S(0, 1)$ is realized as $y - x$ for some $x, y \in A$ whenever $A$ is
a dipole Kakeya set. -/
theorem IsDipoleKakeyaSet.exists_pair_sub_eq {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsDipoleKakeyaSet n A) {e : EuclideanSpace ℝ (Fin n)}
    (he : e ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∃ x ∈ A, ∃ y ∈ A, y - x = e := by
  obtain ⟨y, hy, x, hx, hxy⟩ := Set.mem_sub.mp (hA.2 he)
  exact ⟨x, hx, y, hy, hxy⟩

/-- The topological closure of a dipole Kakeya set is again a dipole Kakeya set. -/
theorem IsDipoleKakeyaSet.closure {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsDipoleKakeyaSet n A) : IsDipoleKakeyaSet n (_root_.closure A) :=
  ⟨hA.1.closure, hA.2.trans (Set.sub_subset_sub subset_closure subset_closure)⟩

/-- Any bounded superset of a dipole Kakeya set is a dipole Kakeya set. -/
theorem IsDipoleKakeyaSet.mono {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsDipoleKakeyaSet n A) (hAB : A ⊆ B) (hB : Bornology.IsBounded B) :
    IsDipoleKakeyaSet n B :=
  ⟨hB, hA.2.trans (Set.sub_subset_sub hAB hAB)⟩

/-- If $A \subseteq \mathbb{R}^n$ is bounded and $\overline{A - A}$ contains the unit sphere
$S(0, 1)$, then $\overline{A}$ is a dipole Kakeya set. -/
theorem isDipoleKakeyaSet_closure_of_sphere_subset_closure_sub {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : Bornology.IsBounded A)
    (hsub : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ _root_.closure (A - A)) :
    IsDipoleKakeyaSet n (_root_.closure A) := by
  refine ⟨hA.closure, hsub.trans ?_⟩
  obtain ⟨R, hR⟩ := hA.subset_closedBall 0
  have hcl_compact : IsCompact (_root_.closure A) :=
    (ProperSpace.isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).of_isClosed_subset
      isClosed_closure (closure_minimal hR Metric.isClosed_closedBall)
  have hsub_eq : _root_.closure A - _root_.closure A =
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ p.1 - p.2) ''
        (_root_.closure A ×ˢ _root_.closure A) := by
    ext z
    simp [Set.mem_sub]
  have hsub_closed : IsClosed (_root_.closure A - _root_.closure A) := by
    rw [hsub_eq]
    exact ((hcl_compact.prod hcl_compact).image continuous_sub).isClosed
  exact closure_minimal (Set.sub_subset_sub subset_closure subset_closure) hsub_closed

/-- In $\mathbb{R}^n$ with $n \ge 1$, the unit sphere $S(0, 1)$ is nonempty. -/
theorem nonempty_sphere_one {n : ℕ} (hn : 1 ≤ n) :
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty := by
  refine ⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), ?_⟩
  rw [Metric.mem_sphere, dist_zero_right]
  exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 ⟨0, hn⟩

/-- The closed unit ball in $\mathbb{R}^n$ is compact. -/
theorem isCompact_closedBall_one (n : ℕ) :
    IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  ProperSpace.isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1

/-- The closed unit ball in $\mathbb{R}^n$ is a dipole Kakeya set. -/
theorem isDipoleKakeyaSet_closedBall_one {n : ℕ} :
    IsDipoleKakeyaSet n (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  refine ⟨Metric.isBounded_closedBall, fun e he ↦ Set.mem_sub.mpr ?_⟩
  refine ⟨e, ?_, 0, ?_, sub_zero e⟩
  · exact Metric.sphere_subset_closedBall he
  · exact Metric.mem_closedBall_self zero_le_one

/-- For $n \ge 1$, there exists a dipole Kakeya set in $\mathbb{R}^n$ with nonempty unit sphere. -/
theorem exists_isDipoleKakeyaSet_nonempty_sphere {n : ℕ} (hn : 1 ≤ n) :
    ∃ A : Set (EuclideanSpace ℝ (Fin n)),
      IsDipoleKakeyaSet n A ∧ (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty :=
  ⟨Metric.closedBall 0 1, isDipoleKakeyaSet_closedBall_one, nonempty_sphere_one hn⟩

/-- For $n \ge 1$, no singleton $\{x\} \subseteq \mathbb{R}^n$ is a dipole Kakeya set. -/
theorem not_isDipoleKakeyaSet_singleton {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    ¬ IsDipoleKakeyaSet n {x} := by
  intro h
  obtain ⟨e, he⟩ := nonempty_sphere_one hn
  obtain ⟨a, ha, b, hb, hab⟩ := h.exists_pair_sub_eq he
  rw [Set.mem_singleton_iff] at ha hb
  have he0 : e = 0 := by
    rw [← hab, ha, hb, sub_self]
  rw [Metric.mem_sphere, he0, dist_self] at he
  exact one_ne_zero he.symm

/-- For $n \ge 1$, the whole space $\mathbb{R}^n$ is not a dipole Kakeya set because it is
unbounded. -/
theorem not_isDipoleKakeyaSet_univ {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsDipoleKakeyaSet n (Set.univ : Set (EuclideanSpace ℝ (Fin n))) := by
  intro h
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ)
      (by rw [finrank_euclideanSpace_fin]; exact Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  exact NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin n)) h.isBounded

/-- The infimum of `Metric.upperBoxDim` over all planar sets $A \subseteq \mathbb{R}^2$ with
$S^1 \subseteq A - A$ coincides with the infimum over bounded sets $A \in \mathcal{DK}_2$. -/
theorem iInf_upperBoxDim_eq_iInf_isDipoleKakeyaSet :
    (⨅ (A : Set (EuclideanSpace ℝ (Fin 2)))
        (_ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ A - A), Metric.upperBoxDim A) =
      ⨅ (A : Set (EuclideanSpace ℝ (Fin 2))) (_ : IsDipoleKakeyaSet 2 A), Metric.upperBoxDim A := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun A hA ↦ ?_
    exact iInf₂_le A hA.2
  · refine le_iInf₂ fun A hA ↦ ?_
    by_cases hbdd : Bornology.IsBounded A
    · exact iInf₂_le A ⟨hbdd, hA⟩
    · rw [Metric.upperBoxDim_eq_top_of_not_isBounded hbdd]
      exact le_top

/-- The infimum of `Metric.lowerBoxDim` over all planar sets $A \subseteq \mathbb{R}^2$ with
$S^1 \subseteq A - A$ coincides with the infimum over bounded sets $A \in \mathcal{DK}_2$. -/
theorem iInf_lowerBoxDim_eq_iInf_isDipoleKakeyaSet :
    (⨅ (A : Set (EuclideanSpace ℝ (Fin 2)))
        (_ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ A - A), Metric.lowerBoxDim A) =
      ⨅ (A : Set (EuclideanSpace ℝ (Fin 2))) (_ : IsDipoleKakeyaSet 2 A), Metric.lowerBoxDim A := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun A hA ↦ ?_
    exact iInf₂_le A hA.2
  · refine le_iInf₂ fun A hA ↦ ?_
    by_cases hbdd : Bornology.IsBounded A
    · exact iInf₂_le A ⟨hbdd, hA⟩
    · rw [Metric.lowerBoxDim_eq_top_of_not_isBounded hbdd]
      exact le_top

/-- Open problem on planar dipole Kakeya sets: whether the infimal upper box dimension over sets
$A \subseteq \mathbb{R}^2$ with $S^1 \subseteq A - A$ is $3/4$ and the infimal lower box dimension
is $2/3$. -/
def Problem12 : Prop :=
  (⨅ (A : Set (EuclideanSpace ℝ (Fin 2)))
      (_ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ A - A), Metric.upperBoxDim A) =
      (3 / 4 : ℝ≥0∞) ∧
    (⨅ (A : Set (EuclideanSpace ℝ (Fin 2)))
        (_ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ A - A), Metric.lowerBoxDim A) =
      (2 / 3 : ℝ≥0∞)

/-- Definitional unfolding of `Problem12`. -/
theorem problem12_def :
    Problem12 =
      ((⨅ (A : Set (EuclideanSpace ℝ (Fin 2)))
          (_ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ A - A), Metric.upperBoxDim A) =
          (3 / 4 : ℝ≥0∞) ∧
        (⨅ (A : Set (EuclideanSpace ℝ (Fin 2)))
            (_ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ A - A), Metric.lowerBoxDim A) =
          (2 / 3 : ℝ≥0∞)) :=
  rfl

/-- Logical characterization of `Problem12`. -/
@[grind =]
theorem problem12_iff :
    Problem12 ↔
      (⨅ (A : Set (EuclideanSpace ℝ (Fin 2)))
          (_ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ A - A), Metric.upperBoxDim A) =
          (3 / 4 : ℝ≥0∞) ∧
        (⨅ (A : Set (EuclideanSpace ℝ (Fin 2)))
            (_ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ A - A), Metric.lowerBoxDim A) =
          (2 / 3 : ℝ≥0∞) :=
  Iff.rfl

end DipoleKakeyaSets

/-! ### 2. Dimension Hierarchy, Finite Stability, and Trivial `(n - 1) / 2` Bound -/

section DimensionPreliminaries

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

private lemma isCover_union {ε : ℝ≥0} {A B C₁ C₂ : Set X}
    (h₁ : Metric.IsCover ε A C₁) (h₂ : Metric.IsCover ε B C₂) :
    Metric.IsCover ε (A ∪ B) (C₁ ∪ C₂) := by
  rintro x (hxA | hxB)
  · obtain ⟨y, hy, hxy⟩ := h₁ hxA
    exact ⟨y, Or.inl hy, hxy⟩
  · obtain ⟨y, hy, hxy⟩ := h₂ hxB
    exact ⟨y, Or.inr hy, hxy⟩

/-- Subadditivity of internal covering numbers under finite unions. -/
theorem coveringNumber_union_le (ε : ℝ≥0) (A B : Set X) :
    Metric.coveringNumber ε (A ∪ B) ≤ Metric.coveringNumber ε A + Metric.coveringNumber ε B := by
  by_cases hA : Metric.coveringNumber ε A = ⊤
  · simp [hA]
  by_cases hB : Metric.coveringNumber ε B = ⊤
  · simp [hB]
  obtain ⟨C₁, hC₁A, _, hC₁, hc₁⟩ := Metric.exists_set_encard_eq_coveringNumber hA
  obtain ⟨C₂, hC₂B, _, hC₂, hc₂⟩ := Metric.exists_set_encard_eq_coveringNumber hB
  exact ((isCover_union hC₁ hC₂).coveringNumber_le_encard
    (union_subset_union hC₁A hC₂B)).trans
    ((encard_union_le C₁ C₂).trans_eq (by rw [hc₁, hc₂]))

/-- Finite stability of upper box-counting dimension under binary unions:
$\overline{\dim}_{\mathrm{B}}(A \cup B) =
\max(\overline{\dim}_{\mathrm{B}}(A), \overline{\dim}_{\mathrm{B}}(B))$. -/
theorem upperBoxDim_union (A B : Set X) :
    Metric.upperBoxDim (A ∪ B) = max (Metric.upperBoxDim A) (Metric.upperBoxDim B) := by
  refine le_antisymm ?_
    (max_le (Metric.upperBoxDim_mono subset_union_left)
      (Metric.upperBoxDim_mono subset_union_right))
  by_contra! hlt
  obtain ⟨s₁, hs₁, C₁, h₁⟩ :=
    Metric.exists_hasBoxScaling_of_upperBoxDim_lt (lt_of_le_of_lt (le_max_left _ _) hlt)
  obtain ⟨s₂, hs₂, C₂, h₂⟩ :=
    Metric.exists_hasBoxScaling_of_upperBoxDim_lt (lt_of_le_of_lt (le_max_right _ _) hlt)
  let s : ℝ≥0 := max s₁ s₂
  have hm : ∀ {C₀ s₀ : ℝ≥0} {S : Set X} {ε : ℝ≥0}, 0 < ε → ε ≤ 1 → s₀ ≤ s →
      Metric.HasBoxScaling C₀ s₀ S →
      (Metric.coveringNumber ε S : ℝ≥0∞) ≤ ↑(C₀ * ε⁻¹ ^ (s : ℝ)) :=
    fun hε0 hε1 hs0 hS ↦ (hS.2 hε0 hε1).trans (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_left
      (NNReal.rpow_le_rpow_of_exponent_le ((one_le_inv₀ hε0).mpr hε1) hs0) zero_le))
  have hsc : Metric.HasBoxScaling (C₁ + C₂) s (A ∪ B) :=
    ⟨h₁.1.union h₂.1, fun ε hε0 hε1 ↦
      ((ENat.toENNReal_mono (coveringNumber_union_le ε A B)).trans_eq
        (ENat.toENNReal_add _ _)).trans
        ((add_le_add (hm hε0 hε1 (le_max_left _ _) h₁)
          (hm hε0 hε1 (le_max_right _ _) h₂)).trans_eq
            (by rw [← ENNReal.coe_add]; congr 1; ring))⟩
  exact absurd ((Metric.upperBoxDim_le_of_hasBoxScaling hsc).trans_lt
    (by simpa [s] using max_lt hs₁ hs₂)) (lt_irrefl _)

/-- Finite stability of upper box-counting dimension under ternary unions:
$\overline{\dim}_{\mathrm{B}}(A \cup B \cup C) =
\max(\max(\overline{\dim}_{\mathrm{B}}(A), \overline{\dim}_{\mathrm{B}}(B)),
\overline{\dim}_{\mathrm{B}}(C))$. -/
theorem upperBoxDim_union_three (A B C : Set X) :
    Metric.upperBoxDim (A ∪ B ∪ C) =
      max (max (Metric.upperBoxDim A) (Metric.upperBoxDim B)) (Metric.upperBoxDim C) := by
  rw [upperBoxDim_union, upperBoxDim_union]

/-- Monotonicity of lower box-counting dimension under globally Lipschitz maps. -/
theorem lowerBoxDim_image_le_of_lipschitzWith {Y : Type*} [PseudoMetricSpace Y]
    {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f) (S : Set X) :
    Metric.lowerBoxDim (f '' S) ≤ Metric.lowerBoxDim S := by
  refine le_iInf₂ fun s ⟨C, hC⟩ ↦ ?_
  by_cases hK : K = 0
  · subst hK
    refine Metric.lowerBoxDim_le_of_hasLowerBoxScaling (C := 1) (s := 0)
      ⟨hf.isBounded_image hC.1, fun δ hδ ↦ ⟨δ, hδ, le_rfl, ?_⟩⟩ |>.trans zero_le
    have hed0 : Metric.ediam (f '' S) ≤ 0 := by
      refine Metric.ediam_le ?_
      rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩
      have := hf.edist_le_mul x y
      simpa using this
    have hcov := Metric.coveringNumber_le_one_of_ediam_le (ε := δ) (hed0.trans zero_le)
    simpa using ENat.toENNReal_mono hcov
  · have hK_pos : 0 < K := pos_iff_ne_zero.mpr hK
    refine Metric.lowerBoxDim_le_of_hasLowerBoxScaling (C := K ^ (s : ℝ) * C) (s := s)
      ⟨hf.isBounded_image hC.1, fun δ hδ ↦ ?_⟩
    obtain ⟨ε', hε'0, hε'δ, hcov'⟩ := hC.2 (div_pos hδ hK_pos)
    refine ⟨K * ε', mul_pos hK_pos hε'0,
      (mul_le_mul_of_nonneg_left hε'δ zero_le).trans_eq (mul_div_cancel₀ δ hK), ?_⟩
    have himg : Metric.coveringNumber (K * ε') (f '' S) ≤ Metric.coveringNumber ε' S :=
      Metric.coveringNumber_image_le_of_lipschitzOnWith (hf.lipschitzOnWith (s := S))
    have hscale : C * ε'⁻¹ ^ (s : ℝ) = (K ^ (s : ℝ) * C) * (K * ε')⁻¹ ^ (s : ℝ) := by
      rw [mul_inv, NNReal.mul_rpow, NNReal.inv_rpow, NNReal.inv_rpow]
      calc
        C * (ε' ^ (s : ℝ))⁻¹ = 1 * (C * (ε' ^ (s : ℝ))⁻¹) := (one_mul _).symm
        _ = (K ^ (s : ℝ) * (K ^ (s : ℝ))⁻¹) * (C * (ε' ^ (s : ℝ))⁻¹) := by
          rw [mul_inv_cancel₀ (NNReal.rpow_pos hK_pos).ne']
        _ = (K ^ (s : ℝ) * C) * ((K ^ (s : ℝ))⁻¹ * (ε' ^ (s : ℝ))⁻¹) := by ring
    exact (ENat.toENNReal_mono himg).trans
      (hcov'.trans_eq (congrArg ENNReal.ofNNReal hscale))

private lemma coveringNumber_prod_self_le (ε : ℝ≥0) (A : Set X) :
    Metric.coveringNumber ε (A ×ˢ A) ≤ Metric.coveringNumber ε A * Metric.coveringNumber ε A := by
  rcases A.eq_empty_or_nonempty with rfl | hA_ne
  · simp
  by_cases hA_top : Metric.coveringNumber ε A = ⊤
  · simp [hA_top]
  obtain ⟨D, hDA, _, hD_cov, hD_card⟩ := Metric.exists_set_encard_eq_coveringNumber hA_top
  have hcov : Metric.IsCover ε (A ×ˢ A) (D ×ˢ D) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall] at hD_cov ⊢
    rintro ⟨x, y⟩ ⟨hxA, hyA⟩
    rcases mem_iUnion₂.mp (hD_cov hxA) with ⟨a, haD, hxa⟩
    rcases mem_iUnion₂.mp (hD_cov hyA) with ⟨b, hbD, hyb⟩
    exact mem_iUnion₂.mpr ⟨(a, b), mk_mem_prod haD hbD, by
      rw [Metric.mem_closedBall, Prod.dist_eq]
      exact max_le (Metric.mem_closedBall.mp hxa) (Metric.mem_closedBall.mp hyb)⟩
  calc Metric.coveringNumber ε (A ×ˢ A)
    _ ≤ (D ×ˢ D).encard := hcov.coveringNumber_le_encard (prod_mono hDA hDA)
    _ = D.encard * D.encard := encard_prod
    _ = Metric.coveringNumber ε A * Metric.coveringNumber ε A := by rw [hD_card]

/-- Self-product upper bound for lower box-counting dimension:
$\underline{\dim}_{\mathrm{B}}(A \times A) \le 2 \underline{\dim}_{\mathrm{B}}(A)$. -/
theorem lowerBoxDim_prod_self_le (A : Set X) :
    Metric.lowerBoxDim (A ×ˢ A) ≤ 2 * Metric.lowerBoxDim A := by
  rw [Metric.lowerBoxDim_def A, ENNReal.mul_iInf_of_ne (by norm_num) (by norm_num)]
  refine le_iInf fun s ↦ ?_
  by_cases hs : ∃ C : ℝ≥0, Metric.HasLowerBoxScaling C s A
  · rw [iInf_pos hs, two_mul, ← ENNReal.coe_add]
    rcases hs with ⟨C, hC⟩
    refine Metric.lowerBoxDim_le_of_hasLowerBoxScaling (C := C * C) (s := s + s)
      ⟨hC.1.prod hC.1, fun δ hδ ↦ ?_⟩
    obtain ⟨ε, hε0, hεδ, hcov⟩ := hC.2 hδ
    refine ⟨ε, hε0, hεδ, ?_⟩
    have hcov_prod : (Metric.coveringNumber ε (A ×ˢ A) : ℝ≥0∞) ≤
        (Metric.coveringNumber ε A : ℝ≥0∞) * (Metric.coveringNumber ε A : ℝ≥0∞) := by
      simpa only [ENat.toENNReal_mul] using
        ENat.toENNReal_mono (coveringNumber_prod_self_le ε A)
    have hmul := mul_le_mul' hcov hcov
    have hscale : (C * ε⁻¹ ^ (s : ℝ)) * (C * ε⁻¹ ^ (s : ℝ)) =
        (C * C) * ε⁻¹ ^ ((s + s : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_add, NNReal.rpow_add (inv_pos.mpr hε0).ne']
      ring
    exact hcov_prod.trans (hmul.trans_eq (by rw [← ENNReal.coe_mul, hscale]))
  · rw [iInf_neg hs, ENNReal.mul_top (by norm_num)]
    exact le_top

private lemma sq_coveringNumber_two_mul_le_coveringNumber_prod {ε : ℝ≥0} {A : Set X}
    (hfin : Metric.coveringNumber ε (A ×ˢ A) ≠ ⊤) :
    (Metric.coveringNumber (2 * ε) A : ℝ≥0∞) ^ 2 ≤ (Metric.coveringNumber ε (A ×ˢ A) : ℝ≥0∞) := by
  have hpack_le : Metric.packingNumber (2 * ε) (A ×ˢ A) ≤ Metric.coveringNumber ε (A ×ˢ A) :=
    (Metric.packingNumber_two_mul_le_externalCoveringNumber ε (A ×ˢ A)).trans
      (Metric.externalCoveringNumber_le_coveringNumber ε (A ×ˢ A))
  have hpack_fin : Metric.packingNumber (2 * ε) (A ×ˢ A) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin hpack_le
  have hsep_prod : ∀ {D : Set X}, D ⊆ A → Metric.IsSeparated ((2 * ε : ℝ≥0) : ℝ≥0∞) D →
      D.encard * D.encard ≤ Metric.packingNumber (2 * ε) (A ×ˢ A) := by
    intro D hDA hD_sep
    have hDD_sep : Metric.IsSeparated ((2 * ε : ℝ≥0) : ℝ≥0∞) (D ×ˢ D) := by
      rintro ⟨x₁, y₁⟩ ⟨hx₁, hy₁⟩ ⟨x₂, y₂⟩ ⟨hx₂, hy₂⟩ hne
      rw [Prod.edist_eq]
      by_cases hx : x₁ = x₂
      · have hy : y₁ ≠ y₂ := fun h ↦ hne (Prod.ext hx h)
        exact (hD_sep hy₁ hy₂ hy).trans_le (le_max_right _ _)
      · exact (hD_sep hx₁ hx₂ hx).trans_le (le_max_left _ _)
    simpa only [encard_prod] using
      hDD_sep.encard_le_packingNumber (prod_mono hDA hDA)
  have hpack_sq : Metric.packingNumber (2 * ε) A * Metric.packingNumber (2 * ε) A ≤
      Metric.packingNumber (2 * ε) (A ×ˢ A) := by
    by_cases htop : Metric.packingNumber (2 * ε) A = ⊤
    · exfalso
      lift Metric.packingNumber (2 * ε) (A ×ˢ A) to ℕ using hpack_fin with m hm
      have hlt : ((m + 1 : ℕ) : ℕ∞) < Metric.packingNumber (2 * ε) A := by
        rw [htop]
        exact ENat.natCast_lt_top (m + 1)
      simp only [Metric.packingNumber, lt_iSup_iff, exists_prop] at hlt
      obtain ⟨D, hDA, hD_sep, hD_gt⟩ := hlt
      have hm_le : ((m + 1 : ℕ) : ℕ∞) * ((m + 1 : ℕ) : ℕ∞) ≤ D.encard * D.encard :=
        mul_le_mul' hD_gt.le hD_gt.le
      have hcontr := hm_le.trans (hsep_prod hDA (by simpa using hD_sep))
      rw [← Nat.cast_mul, Nat.cast_le] at hcontr
      nlinarith
    · obtain ⟨D, hDA, _, hD_sep, hD_card⟩ := Metric.exists_set_encard_eq_packingNumber htop
      rw [← hD_card]
      exact hsep_prod hDA hD_sep
  have hcov_sq : Metric.coveringNumber (2 * ε) A * Metric.coveringNumber (2 * ε) A ≤
      Metric.coveringNumber ε (A ×ˢ A) := by
    have hcp := Metric.coveringNumber_le_packingNumber (2 * ε) A
    exact (mul_le_mul' hcp hcp).trans (hpack_sq.trans hpack_le)
  rw [sq, ← ENat.toENNReal_mul]
  exact ENat.toENNReal_mono hcov_sq

/-- Self-product identity for lower box-counting dimension:
$\underline{\dim}_{\mathrm{B}}(A \times A) = 2 \underline{\dim}_{\mathrm{B}}(A)$. -/
theorem lowerBoxDim_prod_self (A : Set X) :
    Metric.lowerBoxDim (A ×ˢ A) = 2 * Metric.lowerBoxDim A := by
  refine le_antisymm (lowerBoxDim_prod_self_le A) ?_
  rcases A.eq_empty_or_nonempty with rfl | hA_ne
  · simp
  refine le_iInf₂ fun s ⟨C, hC⟩ ↦ ?_
  have hA_bdd : Bornology.IsBounded A := by
    have hfst : Prod.fst '' (A ×ˢ A) = A := fst_image_prod A hA_ne
    rw [← hfst]
    exact (LipschitzWith.prod_fst (α := X) (β := X)).isBounded_image hC.1
  let C' : ℝ≥0 := C ^ (1 / 2 : ℝ) * (2 : ℝ≥0) ^ ((s : ℝ) / 2)
  have hlower : Metric.HasLowerBoxScaling C' (s / 2) A := by
    refine ⟨hA_bdd, fun δ hδ ↦ ?_⟩
    obtain ⟨ε, hε0, hεδ, hcov⟩ := hC.2 (half_pos hδ)
    refine ⟨2 * ε, mul_pos two_pos hε0, ?_, ?_⟩
    · calc
        2 * ε ≤ 2 * (δ / 2) := mul_le_mul_of_nonneg_left hεδ zero_le
        _ = δ := mul_div_cancel₀ δ two_ne_zero
    have hfin : Metric.coveringNumber ε (A ×ˢ A) ≠ ⊤ := fun htop ↦
      (lt_of_le_of_lt (htop ▸ hcov) ENNReal.coe_lt_top).false
    have hsq := (sq_coveringNumber_two_mul_le_coveringNumber_prod hfin).trans hcov
    have hrpow := ENNReal.rpow_le_rpow hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hlhs : ((Metric.coveringNumber (2 * ε) A : ℝ≥0∞) ^ 2) ^ (1 / 2 : ℝ) =
        (Metric.coveringNumber (2 * ε) A : ℝ≥0∞) := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    have hrhs : (↑(C * ε⁻¹ ^ (s : ℝ)) : ℝ≥0∞) ^ (1 / 2 : ℝ) =
        ↑(C' * (2 * ε)⁻¹ ^ ((s / 2 : ℝ≥0) : ℝ)) := by
      rw [← ENNReal.coe_rpow_of_nonneg _ (by norm_num : (0 : ℝ) ≤ 1 / 2), ENNReal.coe_inj]
      rw [NNReal.mul_rpow, ← NNReal.rpow_mul]
      have hpow_eq : ε⁻¹ ^ ((s : ℝ) * (1 / 2)) =
          (2 : ℝ≥0) ^ ((s : ℝ) / 2) * (2 * ε)⁻¹ ^ ((s / 2 : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_div, NNReal.coe_ofNat, mul_one_div, mul_inv, NNReal.mul_rpow,
          NNReal.inv_rpow, ← mul_assoc, ← NNReal.mul_rpow, mul_inv_cancel₀ two_ne_zero,
          NNReal.one_rpow, one_mul]
      rw [hpow_eq]
      dsimp [C']
      ring
    exact hlhs ▸ hrpow.trans_eq hrhs
  have hle_half : Metric.lowerBoxDim A ≤ ↑(s / 2) :=
    Metric.lowerBoxDim_le_of_hasLowerBoxScaling hlower
  have hmul_le : 2 * Metric.lowerBoxDim A ≤ 2 * (↑(s / 2) : ℝ≥0∞) :=
    mul_le_mul_of_nonneg_left hle_half zero_le
  have h2_eq : (2 : ℝ≥0∞) * (↑(s / 2) : ℝ≥0∞) = s := by
    rw [← ENNReal.coe_ofNat, ← ENNReal.coe_mul, mul_div_cancel₀ _ two_ne_zero]
  exact hmul_le.trans_eq h2_eq

end PseudoMetric

/-- Every bounded subset $A \subseteq X$ of a metric space satisfies the dimension hierarchy
$\dim_{\mathrm{H}}(A) \le \underline{\dim}_{\mathrm{B}}(A) \le
\overline{\dim}_{\mathrm{B}}(A) \le \dim_{\mathrm{A}}(A)$. -/
theorem dimension_hierarchy_of_isBounded {X : Type*} [MetricSpace X] {A : Set X}
    (hA : Bornology.IsBounded A) :
    dimH A ≤ Metric.lowerBoxDim A ∧
      Metric.lowerBoxDim A ≤ Metric.upperBoxDim A ∧
      Metric.upperBoxDim A ≤ Metric.assouadDim A :=
  ⟨Metric.dimH_le_lowerBoxDim A, Metric.lowerBoxDim_le_upperBoxDim A,
    hA.upperBoxDim_le_assouadDim⟩

/-- Trivial box-dimension lower bound for dipole Kakeya sets: for $n \ge 1$ and every
$A \in \mathcal{DK}_n$, $(n - 1) / 2 \le \underline{\dim}_{\mathrm{B}}(A)$. -/
theorem IsDipoleKakeyaSet.half_finrank_sub_one_le_lowerBoxDim {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : IsDipoleKakeyaSet n A) (hn : 1 ≤ n) :
    ((n - 1 : ℕ) : ℝ≥0∞) / 2 ≤ Metric.lowerBoxDim A := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ)
      (by rw [finrank_euclideanSpace_fin]; exact Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  let diff : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ p.1 - p.2
  have hlip : LipschitzWith 2 diff := by
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    rw [NNReal.coe_ofNat, dist_eq_norm, Prod.dist_eq]
    have htri : ‖(p.1 - p.2) - (q.1 - q.2)‖ ≤ ‖p.1 - q.1‖ + ‖p.2 - q.2‖ := by
      rw [show (p.1 - p.2) - (q.1 - q.2) = (p.1 - q.1) - (p.2 - q.2) by abel]
      exact norm_sub_le _ _
    rw [← dist_eq_norm p.1 q.1, ← dist_eq_norm p.2 q.2] at htri
    linarith [le_max_left (dist p.1 q.1) (dist p.2 q.2),
      le_max_right (dist p.1 q.1) (dist p.2 q.2)]
  have himg_sub : diff '' (A ×ˢ A) = A - A := by
    ext z
    simp [diff, Set.mem_sub]
  have hchain : ((n - 1 : ℕ) : ℝ≥0∞) ≤ 2 * Metric.lowerBoxDim A := calc
    ((n - 1 : ℕ) : ℝ≥0∞)
      = (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1 : ℕ) := by
          rw [finrank_euclideanSpace_fin]
    _ = dimH (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
        (MeasureTheory.dimH_sphere_eq (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one).symm
    _ ≤ Metric.lowerBoxDim (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
        Metric.dimH_le_lowerBoxDim _
    _ ≤ Metric.lowerBoxDim (A - A) := Metric.lowerBoxDim_mono hA.sphere_subset_sub
    _ = Metric.lowerBoxDim (diff '' (A ×ˢ A)) := by rw [himg_sub]
    _ ≤ Metric.lowerBoxDim (A ×ˢ A) := lowerBoxDim_image_le_of_lipschitzWith hlip (A ×ˢ A)
    _ ≤ 2 * Metric.lowerBoxDim A := lowerBoxDim_prod_self_le A
  exact ENNReal.div_le_of_le_mul (by rwa [mul_comm])

end DimensionPreliminaries

end Papers.arxiv_1912_01523

end
