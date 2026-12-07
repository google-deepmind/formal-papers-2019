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

public import Papers.arxiv_1912_01523.BadDirectionGraph
public import Papers.arxiv_1912_01523.LowerBoxConstruction
public import Papers.arxiv_1912_01523.UpperBoxDimension

/-!
# Main Theorem and Dimension Profiles for Dipole Kakeya Sets

This module synthesizes the main results of Pablo Shmerkin and Han Yu, *On sets containing a unit
distance in every direction* (`arXiv:1912.01523`, `arXiv:1912.01523v3`, Discrete Analysis 2021:5,
DOI `10.19086/da.22058`), combining the planar lower bounds
$\underline{\dim}_{\mathrm{B}}(A) \ge 4 / 7$ and $\dim_{\mathrm{A}}(A) \ge 2 / 3$ for all
$A \in \mathcal{DK}_2$, the general-dimension compact constructions with
$\underline{\dim}_{\mathrm{B}}(A) \le n(n - 1) / (2n - 1)$ and $\dim_{\mathrm{H}}(A) = 0$ for
$n \ge 2$, the planar compact construction with exact box dimension $3 / 4$, unconditional
two-sided bounds on the infima in the open problem (`Problem12`), closure invariance, and concrete
non-vacuity profiles, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1912_01523.planar_dipoleKakeya_dimension_bounds`: for every planar dipole Kakeya
  set $A \in \mathcal{DK}_2$, $\underline{\dim}_{\mathrm{B}}(A) \ge 4 / 7$ and
  $\dim_{\mathrm{A}}(A) \ge 2 / 3$.
- `Papers.arxiv_1912_01523.exists_compact_dipoleKakeya_lowerBoxDim_le`,
  `Papers.arxiv_1912_01523.exists_compact_dipoleKakeya_lowerBoxDim_le_and_dimH_zero`: for every
  $n \ge 2$, existence of a compact dipole Kakeya set $A \in \mathcal{DK}_n$ with
  $\underline{\dim}_{\mathrm{B}}(A) \le n(n - 1) / (2n - 1)$ and $\dim_{\mathrm{H}}(A) = 0$.
- `Papers.arxiv_1912_01523.main_theorem`: combined statement of the main theorem.
- `Papers.arxiv_1912_01523.exists_compact_planar_dipoleKakeya_boxDim_eq_three_fourths`,
  `Papers.arxiv_1912_01523.iInf_planar_lowerBoxDim_mem_Icc`,
  `Papers.arxiv_1912_01523.iInf_planar_upperBoxDim_mem_Icc`: compact planar construction of exact
  box dimension $3 / 4$ and unconditional enclosures $[4 / 7, 2 / 3]$ and $[4 / 7, 3 / 4]$ for the
  infimal planar lower and upper box dimensions in .
- `Papers.arxiv_1912_01523.closure_invariance_dimensions`,
  `Papers.arxiv_1912_01523.planarLowerBoxConstruction_dimension_profile`,
  `Papers.arxiv_1912_01523.upperBoxDipoleSet_dimension_profile`: closure invariance and joint
  non-vacuity profiles on the paper's fractal dipole Kakeya constructions.

## Source correspondence

- Section 1 ( and remark on zero Hausdorff dimension):
  `planar_dipoleKakeya_dimension_bounds`, `exists_compact_dipoleKakeya_lowerBoxDim_le`,
  `exists_compact_dipoleKakeya_lowerBoxDim_le_and_dimH_zero`, `main_theorem`.
- Section 1 and Section 4.3:
  `exists_compact_planar_dipoleKakeya_boxDim_eq_three_fourths`,
  `iInf_planar_lowerBoxDim_mem_Icc`, `iInf_planar_upperBoxDim_mem_Icc`,
  `upperBoxDipoleSet_dimension_profile`.
- Section 2 (, closure invariance): `closure_invariance_dimensions`.
- Section 4.1–4.2:
  `planarLowerBoxConstruction_dimension_profile`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_1912_01523

/-! ### 1. Main Theorem Statements -/

/-- Every planar dipole Kakeya set $A \in \mathcal{DK}_2$ has lower box-counting dimension at least
$4 / 7$ and Assouad dimension at least $2 / 3$. -/
theorem planar_dipoleKakeya_dimension_bounds {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsDipoleKakeyaSet 2 A) :
    (4 / 7 : ℝ≥0∞) ≤ Metric.lowerBoxDim A ∧ (2 / 3 : ℝ≥0∞) ≤ Metric.assouadDim A :=
  ⟨lowerBoxDim_ge_four_sevenths hA, assouadDim_ge_two_thirds hA⟩

/-- For every dimension $n \ge 2$, there exists a compact dipole Kakeya set $A \in \mathcal{DK}_n$
whose lower box-counting dimension is at most $n(n - 1) / (2n - 1)$. -/
theorem exists_compact_dipoleKakeya_lowerBoxDim_le {n : ℕ} (hn : 2 ≤ n) :
    ∃ A : Set (EuclideanSpace ℝ (Fin n)),
      IsCompact A ∧ IsDipoleKakeyaSet n A ∧
        Metric.lowerBoxDim A ≤ ((n * (n - 1) : ℕ) : ℝ≥0∞) / ((2 * n - 1 : ℕ) : ℝ≥0∞) :=
  ⟨lowerBoxConstruction n, isCompact_lowerBoxConstruction hn,
    isDipoleKakeyaSet_lowerBoxConstruction hn, lowerBoxDim_lowerBoxConstruction_le hn⟩

/-- For every dimension $n \ge 2$, there exists a compact dipole Kakeya set $A \in \mathcal{DK}_n$
satisfying both $\underline{\dim}_{\mathrm{B}}(A) \le n(n - 1) / (2n - 1)$ and
$\dim_{\mathrm{H}}(A) = 0$. -/
theorem exists_compact_dipoleKakeya_lowerBoxDim_le_and_dimH_zero {n : ℕ} (hn : 2 ≤ n) :
    ∃ A : Set (EuclideanSpace ℝ (Fin n)),
      IsCompact A ∧ IsDipoleKakeyaSet n A ∧
        Metric.lowerBoxDim A ≤ ((n * (n - 1) : ℕ) : ℝ≥0∞) / ((2 * n - 1 : ℕ) : ℝ≥0∞) ∧
        dimH A = 0 :=
  ⟨lowerBoxConstruction n, isCompact_lowerBoxConstruction hn,
    isDipoleKakeyaSet_lowerBoxConstruction hn, lowerBoxDim_lowerBoxConstruction_le hn,
    dimH_lowerBoxConstruction_eq_zero hn⟩

/-- Combined statement of the main theorem of Shmerkin and Yu: planar dipole Kakeya sets satisfy
$\underline{\dim}_{\mathrm{B}}(A) \ge 4 / 7$ and $\dim_{\mathrm{A}}(A) \ge 2 / 3$, while for every
$n \ge 2$ there exist compact dipole Kakeya sets in $\mathbb{R}^n$ with
$\underline{\dim}_{\mathrm{B}}(A) \le n(n - 1) / (2n - 1)$. -/
theorem main_theorem :
    (∀ A : Set (EuclideanSpace ℝ (Fin 2)), IsDipoleKakeyaSet 2 A →
      (4 / 7 : ℝ≥0∞) ≤ Metric.lowerBoxDim A ∧ (2 / 3 : ℝ≥0∞) ≤ Metric.assouadDim A) ∧
    (∀ n : ℕ, 2 ≤ n → ∃ A : Set (EuclideanSpace ℝ (Fin n)),
      IsCompact A ∧ IsDipoleKakeyaSet n A ∧
        Metric.lowerBoxDim A ≤ ((n * (n - 1) : ℕ) : ℝ≥0∞) / ((2 * n - 1 : ℕ) : ℝ≥0∞)) :=
  ⟨fun _ hA ↦ planar_dipoleKakeya_dimension_bounds hA,
    fun _ hn ↦ exists_compact_dipoleKakeya_lowerBoxDim_le hn⟩

/-! ### 2. Exact $3 / 4$ Planar Construction and Bounds Toward the Open Problem -/

/-- Existence of a compact planar dipole Kakeya set $K \in \mathcal{DK}_2$ whose upper and lower
box-counting dimensions both equal $3 / 4$. -/
theorem exists_compact_planar_dipoleKakeya_boxDim_eq_three_fourths :
    ∃ K : Set (EuclideanSpace ℝ (Fin 2)),
      IsCompact K ∧ IsDipoleKakeyaSet 2 K ∧
        Metric.upperBoxDim K = (3 / 4 : ℝ≥0∞) ∧ Metric.lowerBoxDim K = (3 / 4 : ℝ≥0∞) :=
  ⟨upperBoxDipoleSet, isCompact_upperBoxDipoleSet, isDipoleKakeyaSet_upperBoxDipoleSet,
    upperBoxDim_upperBoxDipoleSet, lowerBoxDim_upperBoxDipoleSet⟩

/-- Unconditional enclosure for the infimal planar lower box dimension over sets containing a unit
distance in every direction:
$4 / 7 \le \inf\{\underline{\dim}_{\mathrm{B}}(A) : S^1 \subseteq A - A\} \le 2 / 3$. -/
theorem iInf_planar_lowerBoxDim_mem_Icc :
    (4 / 7 : ℝ≥0∞) ≤
        (⨅ (A : Set (EuclideanSpace ℝ (Fin 2)))
          (_ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ A - A),
          Metric.lowerBoxDim A) ∧
      (⨅ (A : Set (EuclideanSpace ℝ (Fin 2)))
          (_ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ A - A),
          Metric.lowerBoxDim A) ≤ (2 / 3 : ℝ≥0∞) := by
  rw [iInf_lowerBoxDim_eq_iInf_isDipoleKakeyaSet]
  refine ⟨le_iInf₂ fun A hA ↦ lowerBoxDim_ge_four_sevenths hA, ?_⟩
  exact (iInf₂_le (lowerBoxConstruction 2)
    (isDipoleKakeyaSet_lowerBoxConstruction le_rfl)).trans
    lowerBoxDim_planarLowerBoxConstruction_le

/-- Unconditional enclosure for the infimal planar upper box dimension over sets containing a unit
distance in every direction:
$4 / 7 \le \inf\{\overline{\dim}_{\mathrm{B}}(A) : S^1 \subseteq A - A\} \le 3 / 4$. -/
theorem iInf_planar_upperBoxDim_mem_Icc :
    (4 / 7 : ℝ≥0∞) ≤
        (⨅ (A : Set (EuclideanSpace ℝ (Fin 2)))
          (_ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ A - A),
          Metric.upperBoxDim A) ∧
      (⨅ (A : Set (EuclideanSpace ℝ (Fin 2)))
          (_ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ A - A),
          Metric.upperBoxDim A) ≤ (3 / 4 : ℝ≥0∞) := by
  rw [iInf_upperBoxDim_eq_iInf_isDipoleKakeyaSet]
  refine ⟨le_iInf₂ fun A hA ↦
    (lowerBoxDim_ge_four_sevenths hA).trans (Metric.lowerBoxDim_le_upperBoxDim A), ?_⟩
  exact (iInf₂_le upperBoxDipoleSet isDipoleKakeyaSet_upperBoxDipoleSet).trans_eq
    upperBoxDim_upperBoxDipoleSet

/-! ### 3. Closure Invariance and Joint Non-Vacuity Profiles -/

/-- Lower box dimension, upper box dimension, and Assouad dimension are invariant under taking
topological closures in any metric space. -/
theorem closure_invariance_dimensions {X : Type*} [MetricSpace X] (A : Set X) :
    Metric.lowerBoxDim (_root_.closure A) = Metric.lowerBoxDim A ∧
      Metric.upperBoxDim (_root_.closure A) = Metric.upperBoxDim A ∧
      Metric.assouadDim (_root_.closure A) = Metric.assouadDim A :=
  ⟨Metric.lowerBoxDim_closure A, Metric.upperBoxDim_closure A, Metric.assouadDim_closure A⟩

/-- Joint dimension profile on the non-degenerate planar fractal construction
`lowerBoxConstruction 2`: it is compact and in $\mathcal{DK}_2$, has $\dim_{\mathrm{H}} = 0$,
satisfies $4 / 7 \le \underline{\dim}_{\mathrm{B}} \le 2 / 3 \le \dim_{\mathrm{A}}$, and strictly
separates Hausdorff dimension from lower box dimension. -/
theorem planarLowerBoxConstruction_dimension_profile :
    IsCompact (lowerBoxConstruction 2) ∧
      IsDipoleKakeyaSet 2 (lowerBoxConstruction 2) ∧
      dimH (lowerBoxConstruction 2) = 0 ∧
      (4 / 7 : ℝ≥0∞) ≤ Metric.lowerBoxDim (lowerBoxConstruction 2) ∧
      Metric.lowerBoxDim (lowerBoxConstruction 2) ≤ (2 / 3 : ℝ≥0∞) ∧
      (2 / 3 : ℝ≥0∞) ≤ Metric.assouadDim (lowerBoxConstruction 2) ∧
      dimH (lowerBoxConstruction 2) < Metric.lowerBoxDim (lowerBoxConstruction 2) := by
  have hcomp := isCompact_lowerBoxConstruction (le_rfl : 2 ≤ 2)
  have hdk := isDipoleKakeyaSet_lowerBoxConstruction (le_rfl : 2 ≤ 2)
  have hdimH := dimH_lowerBoxConstruction_eq_zero (le_rfl : 2 ≤ 2)
  have hl_ge := lowerBoxDim_ge_four_sevenths hdk
  have hl_le := lowerBoxDim_planarLowerBoxConstruction_le
  have ha_ge := assouadDim_ge_two_thirds hdk
  refine ⟨hcomp, hdk, hdimH, hl_ge, hl_le, ha_ge, ?_⟩
  rw [hdimH]
  exact (by norm_num : (0 : ℝ≥0∞) < 4 / 7).trans_le hl_ge

/-- Joint dimension profile on the planar rotated-arc construction `upperBoxDipoleSet`: it is
compact and in $\mathcal{DK}_2$, has exact lower and upper box dimensions equal to $3 / 4$, and has
Assouad dimension at least $3 / 4$. -/
theorem upperBoxDipoleSet_dimension_profile :
    IsCompact upperBoxDipoleSet ∧
      IsDipoleKakeyaSet 2 upperBoxDipoleSet ∧
      Metric.lowerBoxDim upperBoxDipoleSet = (3 / 4 : ℝ≥0∞) ∧
      Metric.upperBoxDim upperBoxDipoleSet = (3 / 4 : ℝ≥0∞) ∧
      (3 / 4 : ℝ≥0∞) ≤ Metric.assouadDim upperBoxDipoleSet := by
  refine ⟨isCompact_upperBoxDipoleSet, isDipoleKakeyaSet_upperBoxDipoleSet,
    lowerBoxDim_upperBoxDipoleSet, upperBoxDim_upperBoxDipoleSet, ?_⟩
  rw [← upperBoxDim_upperBoxDipoleSet]
  exact isCompact_upperBoxDipoleSet.isBounded.upperBoxDim_le_assouadDim

end Papers.arxiv_1912_01523

end
