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

public import Papers.arxiv_1912_01523.AssouadBound

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Planar Dipole Kakeya Construction with Exact Box Dimension $3 / 4$

This module formalizes the planar arc-splitting construction from Section 4.3 of Pablo Shmerkin and
Han Yu, *On sets containing a unit distance in every direction* (`arXiv:1912.01523`, Discrete
Analysis 2021:5, DOI `10.19086/da.22058`), constructing the compact planar dipole Kakeya set
`upperBoxDipoleSet` ($K \in \mathcal{DK}_2$) via quaternary rotated quarter-arc splitting and
opposite-arc duality, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1912_01523.UnitArc`, `Papers.arxiv_1912_01523.UnitArc.midpoint`,
  `Papers.arxiv_1912_01523.UnitArc.quarterPoint1`,
  `Papers.arxiv_1912_01523.UnitArc.quarterPoint2`, `Papers.arxiv_1912_01523.UnitArc.child`,
  `Papers.arxiv_1912_01523.UnitArc.descendant`, `Papers.arxiv_1912_01523.arcTreePoints`,
  `Papers.arxiv_1912_01523.arcLimitSet`: parameterized unit-circle arcs, four-way rotated
  quarter-arc splitting, quaternary descendant tree, and compact limit set $F(E)$.
- `Papers.arxiv_1912_01523.UnitArc.dual1`, `Papers.arxiv_1912_01523.UnitArc.dual2`,
  `Papers.arxiv_1912_01523.initArc0`, `Papers.arxiv_1912_01523.initArc1`,
  `Papers.arxiv_1912_01523.initArc2`, `Papers.arxiv_1912_01523.upperBoxBaseSet`,
  `Papers.arxiv_1912_01523.rotPiHalf`, `Papers.arxiv_1912_01523.upperBoxDipoleSet`:
  opposite-arc duality, initial opposite-arc configuration $(E_0, E_1, E_2)$, quarter-turn rotation,
  and planar dipole Kakeya set $K = F \cup R_{\pi / 2}(F)$.
- `Papers.arxiv_1912_01523.isCompact_arcLimitSet`,
  `Papers.arxiv_1912_01523.isCompact_upperBoxDipoleSet`,
  `Papers.arxiv_1912_01523.isDipoleKakeyaSet_upperBoxDipoleSet`: compactness and planar dipole
  Kakeya property $S^1 \subseteq K - K$.

## Source correspondence

- Section 4, Section 4.3 (`A construction with upper box dimension equal to 3/4`,
  ), and Section 1.

## Formalization Notes

None.
-/

public section

open Bornology Filter Set
open scoped ENNReal InnerProductSpace NNReal Pointwise Topology

namespace Papers.arxiv_1912_01523

private abbrev ESpace2 := EuclideanSpace ℝ (Fin 2)

/-! ### 1. Unit Circular Arcs and the Four-Way Splitting Tree -/

section UnitArcTree

/-- A parameterized arc
$\{c + (\cos \varphi, \sin \varphi) : \varphi \in [\alpha, \alpha + \theta]\}$
of a unit circle in $\mathbb{R}^2$ with circle center `center`, initial angle `startAngle`, and
angular length `arcLen`. -/
@[ext]
structure UnitArc where
  /-- Center of the unit circle containing the arc. -/
  center : EuclideanSpace ℝ (Fin 2)
  /-- Starting angle of the arc in radians. -/
  startAngle : ℝ
  /-- Angular length of the arc in radians. -/
  arcLen : ℝ

/-- Midpoint $c + u(\alpha + \theta / 2)$ of a unit-circle arc $E$. -/
noncomputable def UnitArc.midpoint (E : UnitArc) : EuclideanSpace ℝ (Fin 2) :=
  E.center + circlePoint (E.startAngle + E.arcLen / 2)

/-- Definitional unfolding of `UnitArc.midpoint`. -/
theorem UnitArc.midpoint_def (E : UnitArc) :
    E.midpoint = E.center + circlePoint (E.startAngle + E.arcLen / 2) := by
  unfold UnitArc.midpoint; rfl

/-- First quarter-division point $x_1 = c + u(\alpha + \theta / 4)$ of a unit-circle arc $E$. -/
noncomputable def UnitArc.quarterPoint1 (E : UnitArc) : EuclideanSpace ℝ (Fin 2) :=
  E.center + circlePoint (E.startAngle + E.arcLen / 4)

/-- Definitional unfolding of `UnitArc.quarterPoint1`. -/
theorem UnitArc.quarterPoint1_def (E : UnitArc) :
    E.quarterPoint1 = E.center + circlePoint (E.startAngle + E.arcLen / 4) := by
  unfold UnitArc.quarterPoint1; rfl

/-- Third quarter-division point $x_2 = c + u(\alpha + 3 \theta / 4)$ of a unit-circle arc $E$. -/
noncomputable def UnitArc.quarterPoint2 (E : UnitArc) : EuclideanSpace ℝ (Fin 2) :=
  E.center + circlePoint (E.startAngle + 3 * E.arcLen / 4)

/-- Definitional unfolding of `UnitArc.quarterPoint2`. -/
theorem UnitArc.quarterPoint2_def (E : UnitArc) :
    E.quarterPoint2 = E.center + circlePoint (E.startAngle + 3 * E.arcLen / 4) := by
  unfold UnitArc.quarterPoint2; rfl

/-- The four rotated quarter-length child arcs $\mathcal{A}(E) = \{E'_1, E''_1, E'_2, E''_2\}$
obtained by rotating the two $\theta / 4$ sub-arcs centered at `E.quarterPoint1` and
`E.quarterPoint2` around their midpoints by angles $\pm \theta / 8$. -/
noncomputable def UnitArc.child (E : UnitArc) : Fin 4 → UnitArc
  | ⟨0, _⟩ =>
      ⟨E.quarterPoint1 - circlePoint (E.startAngle + E.arcLen / 8), E.startAngle, E.arcLen / 4⟩
  | ⟨1, _⟩ =>
      ⟨E.quarterPoint1 - circlePoint (E.startAngle + 3 * E.arcLen / 8),
        E.startAngle + E.arcLen / 4, E.arcLen / 4⟩
  | ⟨2, _⟩ =>
      ⟨E.quarterPoint2 - circlePoint (E.startAngle + 5 * E.arcLen / 8),
        E.startAngle + E.arcLen / 2, E.arcLen / 4⟩
  | ⟨3, _⟩ =>
      ⟨E.quarterPoint2 - circlePoint (E.startAngle + 7 * E.arcLen / 8),
        E.startAngle + 3 * E.arcLen / 4, E.arcLen / 4⟩

theorem UnitArc.child_zero (E : UnitArc) :
    E.child 0 =
      ⟨E.quarterPoint1 - circlePoint (E.startAngle + E.arcLen / 8),
        E.startAngle, E.arcLen / 4⟩ := by
  unfold UnitArc.child; rfl

theorem UnitArc.child_one (E : UnitArc) :
    E.child 1 =
      ⟨E.quarterPoint1 - circlePoint (E.startAngle + 3 * E.arcLen / 8),
        E.startAngle + E.arcLen / 4, E.arcLen / 4⟩ := by
  unfold UnitArc.child; rfl

theorem UnitArc.child_two (E : UnitArc) :
    E.child 2 =
      ⟨E.quarterPoint2 - circlePoint (E.startAngle + 5 * E.arcLen / 8),
        E.startAngle + E.arcLen / 2, E.arcLen / 4⟩ := by
  unfold UnitArc.child; rfl

theorem UnitArc.child_three (E : UnitArc) :
    E.child 3 =
      ⟨E.quarterPoint2 - circlePoint (E.startAngle + 7 * E.arcLen / 8),
        E.startAngle + 3 * E.arcLen / 4, E.arcLen / 4⟩ := by
  unfold UnitArc.child; rfl

@[simp]
theorem UnitArc.child_arcLen (E : UnitArc) (i : Fin 4) : (E.child i).arcLen = E.arcLen / 4 := by
  fin_cases i <;> rfl

theorem UnitArc.child_startAngle (E : UnitArc) (i : Fin 4) :
    (E.child i).startAngle = E.startAngle + (i.val : ℝ) * (E.arcLen / 4) := by
  fin_cases i <;> dsimp [child] <;> ring

@[simp]
theorem UnitArc.child_zero_midpoint (E : UnitArc) : (E.child 0).midpoint = E.quarterPoint1 := by
  rw [midpoint_def, child_zero]
  dsimp only
  rw [show E.startAngle + E.arcLen / 4 / 2 = E.startAngle + E.arcLen / 8 by ring]
  abel

@[simp]
theorem UnitArc.child_one_midpoint (E : UnitArc) : (E.child 1).midpoint = E.quarterPoint1 := by
  rw [midpoint_def, child_one]
  dsimp only
  rw [show E.startAngle + E.arcLen / 4 + E.arcLen / 4 / 2 =
    E.startAngle + 3 * E.arcLen / 8 by ring]
  abel

@[simp]
theorem UnitArc.child_two_midpoint (E : UnitArc) : (E.child 2).midpoint = E.quarterPoint2 := by
  rw [midpoint_def, child_two]
  dsimp only
  rw [show E.startAngle + E.arcLen / 2 + E.arcLen / 4 / 2 =
    E.startAngle + 5 * E.arcLen / 8 by ring]
  abel

@[simp]
theorem UnitArc.child_three_midpoint (E : UnitArc) : (E.child 3).midpoint = E.quarterPoint2 := by
  rw [midpoint_def, child_three]
  dsimp only
  rw [show E.startAngle + 3 * E.arcLen / 4 + E.arcLen / 4 / 2 =
    E.startAngle + 7 * E.arcLen / 8 by ring]
  abel

/-- Tree-indexed level-$k$ descendant arc along quaternary path $\sigma : \mathrm{Fin}\, k \to
\mathrm{Fin}\, 4$. -/
noncomputable def UnitArc.descendant (E : UnitArc) : ∀ k : ℕ, (Fin k → Fin 4) → UnitArc
  | 0, _ => E
  | k + 1, σ => (E.child (σ 0)).descendant k (Fin.tail σ)

@[simp]
theorem UnitArc.descendant_zero (E : UnitArc) (σ : Fin 0 → Fin 4) :
    E.descendant 0 σ = E := by
  unfold UnitArc.descendant; rfl

@[simp]
theorem UnitArc.descendant_succ (E : UnitArc) (k : ℕ) (σ : Fin (k + 1) → Fin 4) :
    E.descendant (k + 1) σ = (E.child (σ 0)).descendant k (Fin.tail σ) := by
  conv_lhs => unfold UnitArc.descendant

/-- Last-step recursion formula for `UnitArc.descendant`. -/
theorem UnitArc.descendant_succ_last (E : UnitArc) :
    ∀ (k : ℕ) (σ : Fin (k + 1) → Fin 4),
      E.descendant (k + 1) σ = (E.descendant k (Fin.init σ)).child (σ (Fin.last k))
  | 0, σ => by simp
  | k + 1, σ => by
    rw [descendant_succ, descendant_succ_last (E.child (σ 0)) k (Fin.tail σ), descendant_succ]
    have hinit : Fin.init (Fin.tail σ) = Fin.tail (Fin.init σ) := by
      ext i
      rfl
    rw [hinit]
    rfl

/-- Exact angular length $E.\mathrm{arcLen} / 4^k$ of any level-$k$ descendant arc. -/
@[simp]
theorem UnitArc.descendant_arcLen (E : UnitArc) :
    ∀ (k : ℕ) (σ : Fin k → Fin 4), (E.descendant k σ).arcLen = E.arcLen / (4 : ℝ) ^ k
  | 0, _ => by simp
  | k + 1, σ => by
    rw [descendant_succ, descendant_arcLen _ k, child_arcLen, div_div, ← pow_succ']

/-- For $0 \le E.\mathrm{arcLen}$, every descendant arc has angular interval contained in
$[E.\mathrm{startAngle}, E.\mathrm{startAngle} + E.\mathrm{arcLen}]$. -/
theorem UnitArc.descendant_startAngle_bounds {E : UnitArc} (hE : 0 ≤ E.arcLen) :
    ∀ (k : ℕ) (σ : Fin k → Fin 4),
      E.startAngle ≤ (E.descendant k σ).startAngle ∧
        (E.descendant k σ).startAngle + (E.descendant k σ).arcLen ≤ E.startAngle + E.arcLen
  | 0, _ => ⟨le_rfl, le_rfl⟩
  | k + 1, σ => by
    rw [descendant_succ]
    have hchild_nonneg : 0 ≤ (E.child (σ 0)).arcLen := by
      rw [child_arcLen]; positivity
    have ih := descendant_startAngle_bounds hchild_nonneg k (Fin.tail σ)
    have hc : ∀ i : Fin 4, E.startAngle ≤ (E.child i).startAngle ∧
        (E.child i).startAngle + (E.child i).arcLen ≤ E.startAngle + E.arcLen := by
      intro i
      rw [child_startAngle, child_arcLen]
      fin_cases i <;> dsimp only [Fin.val_zero, Fin.val_one, Fin.isValue]
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
      · push_cast; exact ⟨by linarith, by linarith⟩
      · push_cast; exact ⟨by linarith, by linarith⟩
    exact ⟨(hc (σ 0)).1.trans ih.1, ih.2.trans (hc (σ 0)).2⟩

/-- Countable set of all quarter-division points
$\bigcup_{k, \sigma} \mathcal{P}(E.\mathrm{descendant}\, k\, \sigma)$ generated along the
quaternary splitting tree of $E$. -/
noncomputable def arcTreePoints (E : UnitArc) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ (k : ℕ) (σ : Fin k → Fin 4),
    {(E.descendant k σ).quarterPoint1, (E.descendant k σ).quarterPoint2}

/-- Definitional unfolding of `arcTreePoints`. -/
theorem arcTreePoints_def (E : UnitArc) :
    arcTreePoints E =
      ⋃ (k : ℕ) (σ : Fin k → Fin 4),
        {(E.descendant k σ).quarterPoint1, (E.descendant k σ).quarterPoint2} := by
  unfold arcTreePoints; rfl

/-- Compact limit set $F(E) = \overline{\mathrm{arcTreePoints}(E)}$ associated to a unit-circle arc
$E$. -/
noncomputable def arcLimitSet (E : UnitArc) : Set (EuclideanSpace ℝ (Fin 2)) :=
  _root_.closure (arcTreePoints E)

/-- Definitional unfolding of `arcLimitSet`. -/
theorem arcLimitSet_def (E : UnitArc) : arcLimitSet E = _root_.closure (arcTreePoints E) := by
  unfold arcLimitSet; rfl

private lemma quarterPoint1_mem_arcTreePoints (E : UnitArc) :
    E.quarterPoint1 ∈ arcTreePoints E := by
  rw [arcTreePoints_def]
  exact Set.mem_iUnion₂.mpr ⟨0, Fin.elim0, by simp⟩

private lemma quarterPoint2_mem_arcTreePoints (E : UnitArc) :
    E.quarterPoint2 ∈ arcTreePoints E := by
  rw [arcTreePoints_def]
  exact Set.mem_iUnion₂.mpr ⟨0, Fin.elim0, by simp⟩

private lemma arcTreePoints_child_subset (E : UnitArc) (i : Fin 4) :
    arcTreePoints (E.child i) ⊆ arcTreePoints E := by
  rw [arcTreePoints_def, arcTreePoints_def]
  rintro x hx
  rcases Set.mem_iUnion₂.mp hx with ⟨k, τ, hxτ⟩
  refine Set.mem_iUnion₂.mpr ⟨k + 1, Fin.cons i τ, ?_⟩
  simpa [UnitArc.descendant_succ] using hxτ

private lemma arcTreePoints_descendant_subset (E : UnitArc) :
    ∀ (k : ℕ) (σ : Fin k → Fin 4), arcTreePoints (E.descendant k σ) ⊆ arcTreePoints E
  | 0, _ => Subset.rfl
  | k + 1, σ =>
    (arcTreePoints_descendant_subset (E.child (σ 0)) k (Fin.tail σ)).trans
      (arcTreePoints_child_subset E (σ 0))

private lemma child_midpoint_mem_pair (B : UnitArc) (i : Fin 4) :
    (B.child i).midpoint ∈ ({B.quarterPoint1, B.quarterPoint2} : Set ESpace2) := by
  fin_cases i <;> simp

private lemma descendant_succ_midpoint_mem_arcTreePoints (E : UnitArc) (k : ℕ)
    (σ : Fin (k + 1) → Fin 4) :
    (E.descendant (k + 1) σ).midpoint ∈ arcTreePoints E := by
  rw [UnitArc.descendant_succ_last, arcTreePoints_def]
  exact Set.mem_iUnion₂.mpr ⟨k, Fin.init σ, child_midpoint_mem_pair _ _⟩

end UnitArcTree

/-! ### 2. Opposite-Arc Duality, Compactness, and Planar Dipole Kakeya Property -/

section OppositeArcDuality

private lemma circlePoint_add_pi (φ : ℝ) : circlePoint (φ + Real.pi) = -circlePoint φ := by
  ext i
  fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]

/-- First opposite ("dual") half-angle arc centered at `E.quarterPoint1` with starting angle
`E.startAngle + π` and angular length `E.arcLen / 2`. -/
noncomputable def UnitArc.dual1 (E : UnitArc) : UnitArc :=
  ⟨E.quarterPoint1, E.startAngle + Real.pi, E.arcLen / 2⟩

/-- Definitional unfolding of `UnitArc.dual1`. -/
theorem UnitArc.dual1_def (E : UnitArc) :
    E.dual1 = ⟨E.quarterPoint1, E.startAngle + Real.pi, E.arcLen / 2⟩ := by
  unfold UnitArc.dual1; rfl

/-- Second opposite ("dual") half-angle arc centered at `E.quarterPoint2` with starting angle
`E.startAngle + π + E.arcLen / 2` and angular length `E.arcLen / 2`. -/
noncomputable def UnitArc.dual2 (E : UnitArc) : UnitArc :=
  ⟨E.quarterPoint2, E.startAngle + Real.pi + E.arcLen / 2, E.arcLen / 2⟩

/-- Definitional unfolding of `UnitArc.dual2`. -/
theorem UnitArc.dual2_def (E : UnitArc) :
    E.dual2 = ⟨E.quarterPoint2, E.startAngle + Real.pi + E.arcLen / 2, E.arcLen / 2⟩ := by
  unfold UnitArc.dual2; rfl

@[simp]
theorem UnitArc.dual1_quarterPoint1 (E : UnitArc) : E.dual1.quarterPoint1 = (E.child 0).center := by
  rw [quarterPoint1_def, dual1_def, child_zero]
  dsimp only
  rw [show E.startAngle + Real.pi + E.arcLen / 2 / 4 =
    (E.startAngle + E.arcLen / 8) + Real.pi by ring, circlePoint_add_pi, sub_eq_add_neg]

@[simp]
theorem UnitArc.dual1_quarterPoint2 (E : UnitArc) : E.dual1.quarterPoint2 = (E.child 1).center := by
  rw [quarterPoint2_def, dual1_def, child_one]
  dsimp only
  rw [show E.startAngle + Real.pi + 3 * (E.arcLen / 2) / 4 =
    (E.startAngle + 3 * E.arcLen / 8) + Real.pi by ring, circlePoint_add_pi, sub_eq_add_neg]

@[simp]
theorem UnitArc.dual2_quarterPoint1 (E : UnitArc) : E.dual2.quarterPoint1 = (E.child 2).center := by
  rw [quarterPoint1_def, dual2_def, child_two]
  dsimp only
  rw [show E.startAngle + Real.pi + E.arcLen / 2 + E.arcLen / 2 / 4 =
    (E.startAngle + 5 * E.arcLen / 8) + Real.pi by ring, circlePoint_add_pi, sub_eq_add_neg]

@[simp]
theorem UnitArc.dual2_quarterPoint2 (E : UnitArc) : E.dual2.quarterPoint2 = (E.child 3).center := by
  rw [quarterPoint2_def, dual2_def, child_three]
  dsimp only
  rw [show E.startAngle + Real.pi + E.arcLen / 2 + 3 * (E.arcLen / 2) / 4 =
    (E.startAngle + 7 * E.arcLen / 8) + Real.pi by ring, circlePoint_add_pi, sub_eq_add_neg]

@[simp]
theorem UnitArc.dual1_child_zero (E : UnitArc) : E.dual1.child 0 = (E.child 0).dual1 := by
  ext1
  · rw [child_zero, dual1_quarterPoint1, dual1_def, dual1_def]
    dsimp only
    rw [quarterPoint1_def, child_startAngle, child_arcLen]
    dsimp only [Fin.val_zero]
    rw [show E.startAngle + Real.pi + E.arcLen / 2 / 8 =
        (E.startAngle + (0 : ℕ) * (E.arcLen / 4) + E.arcLen / 4 / 4) + Real.pi by push_cast; ring,
      circlePoint_add_pi, sub_neg_eq_add]
  · simp only [child_zero, dual1_def]
  · simp only [child_zero, dual1_def]; ring

@[simp]
theorem UnitArc.dual1_child_one (E : UnitArc) : E.dual1.child 1 = (E.child 0).dual2 := by
  ext1
  · rw [child_one, dual1_quarterPoint1, dual1_def, dual2_def]
    dsimp only
    rw [quarterPoint2_def, child_startAngle, child_arcLen]
    dsimp only [Fin.val_zero]
    rw [show E.startAngle + Real.pi + 3 * (E.arcLen / 2) / 8 =
        (E.startAngle + (0 : ℕ) * (E.arcLen / 4) + 3 * (E.arcLen / 4) / 4) + Real.pi by
        push_cast; ring,
      circlePoint_add_pi, sub_neg_eq_add]
  · simp only [child_one, child_zero, dual1_def, dual2_def]; ring
  · simp only [child_one, child_zero, dual1_def, dual2_def]; ring

@[simp]
theorem UnitArc.dual1_child_two (E : UnitArc) : E.dual1.child 2 = (E.child 1).dual1 := by
  ext1
  · rw [child_two, dual1_quarterPoint2, dual1_def, dual1_def]
    dsimp only
    rw [quarterPoint1_def, child_startAngle, child_arcLen]
    dsimp only [Fin.val_one]
    rw [show E.startAngle + Real.pi + 5 * (E.arcLen / 2) / 8 =
        (E.startAngle + (1 : ℕ) * (E.arcLen / 4) + E.arcLen / 4 / 4) + Real.pi by push_cast; ring,
      circlePoint_add_pi, sub_neg_eq_add]
  · simp only [child_two, child_one, dual1_def]; ring
  · simp only [child_two, child_one, dual1_def]; ring

@[simp]
theorem UnitArc.dual1_child_three (E : UnitArc) : E.dual1.child 3 = (E.child 1).dual2 := by
  ext1
  · rw [child_three, dual1_quarterPoint2, dual1_def, dual2_def]
    dsimp only
    rw [quarterPoint2_def, child_startAngle, child_arcLen]
    dsimp only [Fin.val_one]
    rw [show E.startAngle + Real.pi + 7 * (E.arcLen / 2) / 8 =
        (E.startAngle + (1 : ℕ) * (E.arcLen / 4) + 3 * (E.arcLen / 4) / 4) + Real.pi by
        push_cast; ring,
      circlePoint_add_pi, sub_neg_eq_add]
  · simp only [child_three, child_one, dual1_def, dual2_def]; ring
  · simp only [child_three, child_one, dual1_def, dual2_def]; ring

@[simp]
theorem UnitArc.dual2_child_zero (E : UnitArc) : E.dual2.child 0 = (E.child 2).dual1 := by
  ext1
  · rw [child_zero, dual2_quarterPoint1, dual2_def, dual1_def]
    dsimp only
    rw [quarterPoint1_def, child_startAngle, child_arcLen]
    rw [show E.startAngle + Real.pi + E.arcLen / 2 + E.arcLen / 2 / 8 =
        (E.startAngle + ((2 : Fin 4).val : ℝ) * (E.arcLen / 4) + E.arcLen / 4 / 4) + Real.pi by
        norm_num; ring,
      circlePoint_add_pi, sub_neg_eq_add]
  · simp only [child_zero, child_two, dual2_def, dual1_def]; ring
  · simp only [child_zero, child_two, dual2_def, dual1_def]; ring

@[simp]
theorem UnitArc.dual2_child_one (E : UnitArc) : E.dual2.child 1 = (E.child 2).dual2 := by
  ext1
  · rw [child_one, dual2_quarterPoint1, dual2_def, dual2_def]
    dsimp only
    rw [quarterPoint2_def, child_startAngle, child_arcLen]
    rw [show E.startAngle + Real.pi + E.arcLen / 2 + 3 * (E.arcLen / 2) / 8 =
        (E.startAngle + ((2 : Fin 4).val : ℝ) * (E.arcLen / 4) + 3 * (E.arcLen / 4) / 4) +
          Real.pi by norm_num; ring,
      circlePoint_add_pi, sub_neg_eq_add]
  · simp only [child_one, child_two, dual2_def]; ring
  · simp only [child_one, child_two, dual2_def]; ring

@[simp]
theorem UnitArc.dual2_child_two (E : UnitArc) : E.dual2.child 2 = (E.child 3).dual1 := by
  ext1
  · rw [child_two, dual2_quarterPoint2, dual2_def, dual1_def]
    dsimp only
    rw [quarterPoint1_def, child_startAngle, child_arcLen]
    rw [show E.startAngle + Real.pi + E.arcLen / 2 + 5 * (E.arcLen / 2) / 8 =
        (E.startAngle + ((3 : Fin 4).val : ℝ) * (E.arcLen / 4) + E.arcLen / 4 / 4) + Real.pi by
        norm_num; ring,
      circlePoint_add_pi, sub_neg_eq_add]
  · simp only [child_two, child_three, dual2_def, dual1_def]; ring
  · simp only [child_two, child_three, dual2_def, dual1_def]; ring

@[simp]
theorem UnitArc.dual2_child_three (E : UnitArc) : E.dual2.child 3 = (E.child 3).dual2 := by
  ext1
  · rw [child_three, dual2_quarterPoint2, dual2_def, dual2_def]
    dsimp only
    rw [quarterPoint2_def, child_startAngle, child_arcLen]
    rw [show E.startAngle + Real.pi + E.arcLen / 2 + 7 * (E.arcLen / 2) / 8 =
        (E.startAngle + ((3 : Fin 4).val : ℝ) * (E.arcLen / 4) + 3 * (E.arcLen / 4) / 4) +
          Real.pi by norm_num; ring,
      circlePoint_add_pi, sub_neg_eq_add]
  · simp only [child_three, dual2_def]; ring
  · simp only [child_three, dual2_def]; ring

private lemma child_center_mem_dual (E : UnitArc) (i : Fin 4) :
    (E.child i).center ∈ arcTreePoints E.dual1 ∪ arcTreePoints E.dual2 := by
  fin_cases i
  · exact Or.inl (E.dual1_quarterPoint1 ▸ quarterPoint1_mem_arcTreePoints E.dual1)
  · exact Or.inl (E.dual1_quarterPoint2 ▸ quarterPoint2_mem_arcTreePoints E.dual1)
  · exact Or.inr (E.dual2_quarterPoint1 ▸ quarterPoint1_mem_arcTreePoints E.dual2)
  · exact Or.inr (E.dual2_quarterPoint2 ▸ quarterPoint2_mem_arcTreePoints E.dual2)

private lemma dual_arcTreePoints_child_subset (E : UnitArc) (i : Fin 4) :
    arcTreePoints (E.child i).dual1 ∪ arcTreePoints (E.child i).dual2 ⊆
      arcTreePoints E.dual1 ∪ arcTreePoints E.dual2 := by
  fin_cases i
  · change arcTreePoints (E.child 0).dual1 ∪ arcTreePoints (E.child 0).dual2 ⊆ _
    rw [← E.dual1_child_zero, ← E.dual1_child_one]
    exact union_subset ((arcTreePoints_child_subset E.dual1 0).trans subset_union_left)
      ((arcTreePoints_child_subset E.dual1 1).trans subset_union_left)
  · change arcTreePoints (E.child 1).dual1 ∪ arcTreePoints (E.child 1).dual2 ⊆ _
    rw [← E.dual1_child_two, ← E.dual1_child_three]
    exact union_subset ((arcTreePoints_child_subset E.dual1 2).trans subset_union_left)
      ((arcTreePoints_child_subset E.dual1 3).trans subset_union_left)
  · change arcTreePoints (E.child 2).dual1 ∪ arcTreePoints (E.child 2).dual2 ⊆ _
    rw [← E.dual2_child_zero, ← E.dual2_child_one]
    exact union_subset ((arcTreePoints_child_subset E.dual2 0).trans subset_union_right)
      ((arcTreePoints_child_subset E.dual2 1).trans subset_union_right)
  · change arcTreePoints (E.child 3).dual1 ∪ arcTreePoints (E.child 3).dual2 ⊆ _
    rw [← E.dual2_child_two, ← E.dual2_child_three]
    exact union_subset ((arcTreePoints_child_subset E.dual2 2).trans subset_union_right)
      ((arcTreePoints_child_subset E.dual2 3).trans subset_union_right)

/-- Every positive-depth descendant arc of $E$ has its circle center inside the tree points of the
two opposite half-angle arcs `E.dual1` and `E.dual2`. -/
theorem UnitArc.descendant_succ_center_mem_dual (E : UnitArc) :
    ∀ (k : ℕ) (σ : Fin (k + 1) → Fin 4),
      (E.descendant (k + 1) σ).center ∈ arcTreePoints E.dual1 ∪ arcTreePoints E.dual2
  | 0, σ => by
    rw [descendant_succ, descendant_zero]
    exact child_center_mem_dual E (σ 0)
  | k + 1, σ => by
    rw [descendant_succ]
    exact dual_arcTreePoints_child_subset E (σ 0)
      (descendant_succ_center_mem_dual (E.child (σ 0)) k (Fin.tail σ))

/-- Primary initial $\pi / 2$-arc $E_0 = \langle 0, 0, \pi / 2 \rangle$. -/
noncomputable def initArc0 : UnitArc := ⟨0, 0, Real.pi / 2⟩

/-- Definitional unfolding of `initArc0`. -/
theorem initArc0_def : initArc0 = ⟨0, 0, Real.pi / 2⟩ := by
  unfold initArc0; rfl

/-- First opposite initial $\pi / 4$-arc $E_1 = E_0.\mathrm{dual1}$. -/
noncomputable def initArc1 : UnitArc := initArc0.dual1

/-- Definitional unfolding of `initArc1`. -/
theorem initArc1_def : initArc1 = initArc0.dual1 := by
  unfold initArc1; rfl

/-- Second opposite initial $\pi / 4$-arc $E_2 = E_0.\mathrm{dual2}$. -/
noncomputable def initArc2 : UnitArc := initArc0.dual2

/-- Definitional unfolding of `initArc2`. -/
theorem initArc2_def : initArc2 = initArc0.dual2 := by
  unfold initArc2; rfl

/-- Base compact set $F = F(E_0) \cup F(E_1) \cup F(E_2)$ covering the first and third quadrants of
unit directions in $F - F$. -/
noncomputable def upperBoxBaseSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  arcLimitSet initArc0 ∪ arcLimitSet initArc1 ∪ arcLimitSet initArc2

/-- Definitional unfolding of `upperBoxBaseSet`. -/
theorem upperBoxBaseSet_def :
    upperBoxBaseSet = arcLimitSet initArc0 ∪ arcLimitSet initArc1 ∪ arcLimitSet initArc2 := by
  unfold upperBoxBaseSet; rfl

/-- Counterclockwise rotation $(x_0, x_1) \mapsto (-x_1, x_0)$ by $\pi / 2$ in $\mathbb{R}^2$. -/
noncomputable def rotPiHalf (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(x.ofLp 1), x.ofLp 0]

/-- Definitional unfolding of `rotPiHalf`. -/
theorem rotPiHalf_def (x : EuclideanSpace ℝ (Fin 2)) :
    rotPiHalf x = WithLp.toLp 2 ![-(x.ofLp 1), x.ofLp 0] := by
  unfold rotPiHalf; rfl

@[simp]
theorem rotPiHalf_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    (rotPiHalf x).ofLp 0 = -(x.ofLp 1) := by
  unfold rotPiHalf; rfl

@[simp]
theorem rotPiHalf_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    (rotPiHalf x).ofLp 1 = x.ofLp 0 := by
  unfold rotPiHalf; rfl

/-- The planar dipole Kakeya set $K = F \cup R_{\pi / 2}(F)$ with exact box dimension $3 / 4$. -/
noncomputable def upperBoxDipoleSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  upperBoxBaseSet ∪ rotPiHalf '' upperBoxBaseSet

/-- Definitional unfolding of `upperBoxDipoleSet`. -/
theorem upperBoxDipoleSet_def :
    upperBoxDipoleSet = upperBoxBaseSet ∪ rotPiHalf '' upperBoxBaseSet := by
  unfold upperBoxDipoleSet; rfl

private lemma rotPiHalf_sub (x y : ESpace2) : rotPiHalf (x - y) = rotPiHalf x - rotPiHalf y := by
  ext i
  fin_cases i
  · simp [rotPiHalf]; ring
  · simp [rotPiHalf]

private lemma rotPiHalf_circlePoint (θ : ℝ) :
    rotPiHalf (circlePoint θ) = circlePoint (θ + Real.pi / 2) := by
  ext i
  fin_cases i <;> simp [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

/-- Quarter-turn rotation `rotPiHalf` is an Euclidean isometry. -/
theorem isometry_rotPiHalf : Isometry rotPiHalf := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  change √(dist ((rotPiHalf x).ofLp 0) ((rotPiHalf y).ofLp 0) ^ 2 +
      dist ((rotPiHalf x).ofLp 1) ((rotPiHalf y).ofLp 1) ^ 2) =
    √(dist (x.ofLp 0) (y.ofLp 0) ^ 2 + dist (x.ofLp 1) (y.ofLp 1) ^ 2)
  congr 1
  simp only [rotPiHalf_apply_zero, rotPiHalf_apply_one, Real.dist_eq, sq_abs]
  ring

private lemma dist_child_center_le (E : UnitArc) (hE : 0 ≤ E.arcLen) (i : Fin 4) :
    dist (E.child i).center E.center ≤ E.arcLen / 8 := by
  fin_cases i
  · change dist (E.child 0).center E.center ≤ E.arcLen / 8
    rw [UnitArc.child_zero, UnitArc.quarterPoint1_def]
    dsimp only
    rw [dist_eq_norm, show E.center + circlePoint (E.startAngle + E.arcLen / 4) -
      circlePoint (E.startAngle + E.arcLen / 8) - E.center =
      circlePoint (E.startAngle + E.arcLen / 4) -
        circlePoint (E.startAngle + E.arcLen / 8) by abel, ← dist_eq_norm]
    exact (dist_circlePoint_le _ _).trans_eq (by
      rw [show (E.startAngle + E.arcLen / 4) - (E.startAngle + E.arcLen / 8) =
        E.arcLen / 8 by ring, abs_of_nonneg (by positivity)])
  · change dist (E.child 1).center E.center ≤ E.arcLen / 8
    rw [UnitArc.child_one, UnitArc.quarterPoint1_def]
    dsimp only
    rw [dist_eq_norm, show E.center + circlePoint (E.startAngle + E.arcLen / 4) -
      circlePoint (E.startAngle + 3 * E.arcLen / 8) - E.center =
      circlePoint (E.startAngle + E.arcLen / 4) -
        circlePoint (E.startAngle + 3 * E.arcLen / 8) by abel, ← dist_eq_norm]
    exact (dist_circlePoint_le _ _).trans_eq (by
      rw [show (E.startAngle + E.arcLen / 4) - (E.startAngle + 3 * E.arcLen / 8) =
        -(E.arcLen / 8) by ring, abs_neg, abs_of_nonneg (by positivity)])
  · change dist (E.child 2).center E.center ≤ E.arcLen / 8
    rw [UnitArc.child_two, UnitArc.quarterPoint2_def]
    dsimp only
    rw [dist_eq_norm, show E.center + circlePoint (E.startAngle + 3 * E.arcLen / 4) -
      circlePoint (E.startAngle + 5 * E.arcLen / 8) - E.center =
      circlePoint (E.startAngle + 3 * E.arcLen / 4) -
        circlePoint (E.startAngle + 5 * E.arcLen / 8) by abel, ← dist_eq_norm]
    exact (dist_circlePoint_le _ _).trans_eq (by
      rw [show (E.startAngle + 3 * E.arcLen / 4) - (E.startAngle + 5 * E.arcLen / 8) =
        E.arcLen / 8 by ring, abs_of_nonneg (by positivity)])
  · change dist (E.child 3).center E.center ≤ E.arcLen / 8
    rw [UnitArc.child_three, UnitArc.quarterPoint2_def]
    dsimp only
    rw [dist_eq_norm, show E.center + circlePoint (E.startAngle + 3 * E.arcLen / 4) -
      circlePoint (E.startAngle + 7 * E.arcLen / 8) - E.center =
      circlePoint (E.startAngle + 3 * E.arcLen / 4) -
        circlePoint (E.startAngle + 7 * E.arcLen / 8) by abel, ← dist_eq_norm]
    exact (dist_circlePoint_le _ _).trans_eq (by
      rw [show (E.startAngle + 3 * E.arcLen / 4) - (E.startAngle + 7 * E.arcLen / 8) =
        -(E.arcLen / 8) by ring, abs_neg, abs_of_nonneg (by positivity)])

private lemma dist_descendant_center_le :
    ∀ {E : UnitArc}, 0 ≤ E.arcLen → ∀ (k : ℕ) (σ : Fin k → Fin 4),
      dist (E.descendant k σ).center E.center ≤ E.arcLen / 6
  | _, hE, 0, _ => by simp only [UnitArc.descendant_zero, dist_self]; positivity
  | E, hE, k + 1, σ => by
    rw [UnitArc.descendant_succ]
    have hc : 0 ≤ (E.child (σ 0)).arcLen := by rw [UnitArc.child_arcLen]; positivity
    have h1 := dist_descendant_center_le hc k (Fin.tail σ)
    rw [UnitArc.child_arcLen] at h1
    have h2 := dist_child_center_le E hE (σ 0)
    linarith [dist_triangle ((E.child (σ 0)).descendant k (Fin.tail σ)).center
      (E.child (σ 0)).center E.center]

private lemma arcTreePoints_subset_closedBall {E : UnitArc} (hE : 0 ≤ E.arcLen) :
    arcTreePoints E ⊆ Metric.closedBall E.center (E.arcLen / 6 + 1) := by
  rw [arcTreePoints_def]
  rintro x hx
  rcases Set.mem_iUnion₂.mp hx with ⟨k, σ, hxσ⟩
  rw [Metric.mem_closedBall]
  have hc := dist_descendant_center_le hE k σ
  rcases hxσ with rfl | rfl
  · have hq : dist (E.descendant k σ).quarterPoint1 (E.descendant k σ).center = 1 := by
      rw [UnitArc.quarterPoint1_def, dist_eq_norm, add_sub_cancel_left, norm_circlePoint]
    linarith [dist_triangle (E.descendant k σ).quarterPoint1 (E.descendant k σ).center E.center]
  · have hq : dist (E.descendant k σ).quarterPoint2 (E.descendant k σ).center = 1 := by
      rw [UnitArc.quarterPoint2_def, dist_eq_norm, add_sub_cancel_left, norm_circlePoint]
    linarith [dist_triangle (E.descendant k σ).quarterPoint2 (E.descendant k σ).center E.center]

/-- For every arc $E$ with $0 \le E.\mathrm{arcLen}$, the limit set
$F(E) = \mathrm{arcLimitSet}\, E$ is compact. -/
theorem isCompact_arcLimitSet (E : UnitArc) (hE : 0 ≤ E.arcLen) : IsCompact (arcLimitSet E) := by
  rw [arcLimitSet_def]
  exact (ProperSpace.isCompact_closedBall E.center (E.arcLen / 6 + 1)).of_isClosed_subset
    isClosed_closure (closure_minimal (arcTreePoints_subset_closedBall hE)
      Metric.isClosed_closedBall)

private lemma isCompact_upperBoxBaseSet : IsCompact upperBoxBaseSet := by
  rw [upperBoxBaseSet_def]
  exact ((isCompact_arcLimitSet initArc0 (by rw [initArc0_def]; positivity)).union
    (isCompact_arcLimitSet initArc1
      (by rw [initArc1_def, UnitArc.dual1_def, initArc0_def]; positivity))).union
    (isCompact_arcLimitSet initArc2
      (by rw [initArc2_def, UnitArc.dual2_def, initArc0_def]; positivity))

/-- The planar set `upperBoxDipoleSet` is compact. -/
theorem isCompact_upperBoxDipoleSet : IsCompact upperBoxDipoleSet := by
  rw [upperBoxDipoleSet_def]
  exact isCompact_upperBoxBaseSet.union
    (isCompact_upperBoxBaseSet.image isometry_rotPiHalf.continuous)

private lemma exists_descendant_mem_angle {E : UnitArc} (hE : 0 ≤ E.arcLen) :
    ∀ (k : ℕ) {θ : ℝ}, θ ∈ Set.Icc E.startAngle (E.startAngle + E.arcLen) →
      ∃ σ : Fin k → Fin 4,
        θ ∈ Set.Icc (E.descendant k σ).startAngle
          ((E.descendant k σ).startAngle + (E.descendant k σ).arcLen)
  | 0, _, hθ => ⟨Fin.elim0, hθ⟩
  | k + 1, θ, hθ => by
    have hstep : ∃ i : Fin 4,
        θ ∈ Set.Icc (E.child i).startAngle ((E.child i).startAngle + (E.child i).arcLen) := by
      by_cases h1 : θ ≤ E.startAngle + E.arcLen / 4
      · exact ⟨0, by simp only [Set.mem_Icc, UnitArc.child_zero]; exact ⟨hθ.1, h1⟩⟩
      · by_cases h2 : θ ≤ E.startAngle + E.arcLen / 2
        · exact ⟨1, by simp only [Set.mem_Icc, UnitArc.child_one]; constructor <;> linarith⟩
        · by_cases h3 : θ ≤ E.startAngle + 3 * E.arcLen / 4
          · exact ⟨2, by simp only [Set.mem_Icc, UnitArc.child_two]; constructor <;> linarith⟩
          · exact ⟨3, by
              simp only [Set.mem_Icc, UnitArc.child_three]; constructor <;> linarith [hθ.2]⟩
    obtain ⟨i, hi⟩ := hstep
    have hi_len : 0 ≤ (E.child i).arcLen := by rw [UnitArc.child_arcLen]; positivity
    obtain ⟨τ, hτ⟩ := exists_descendant_mem_angle hi_len k hi
    exact ⟨Fin.cons i τ, by simpa [UnitArc.descendant_succ] using hτ⟩

private lemma circlePoint_and_neg_mem_upperBoxBaseSet_sub {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 (Real.pi / 2)) :
    circlePoint θ ∈ upperBoxBaseSet - upperBoxBaseSet ∧
      -circlePoint θ ∈ upperBoxBaseSet - upperBoxBaseSet := by
  have hclosed : IsClosed (upperBoxBaseSet - upperBoxBaseSet) := by
    have heq : upperBoxBaseSet - upperBoxBaseSet =
        (fun p : ESpace2 × ESpace2 ↦ p.1 - p.2) '' (upperBoxBaseSet ×ˢ upperBoxBaseSet) := by
      ext z; simp [Set.mem_sub]
    rw [heq]
    exact ((isCompact_upperBoxBaseSet.prod isCompact_upperBoxBaseSet).image continuous_sub).isClosed
  have htend : Tendsto (fun m : ℕ ↦ (Real.pi / 2) * (1 / 4 : ℝ) ^ (m + 1)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num)).comp (tendsto_add_atTop_nat 1)).const_mul (Real.pi / 2)
  have happrox : ∀ ε > 0, ∃ φ : ℝ,
      circlePoint φ ∈ upperBoxBaseSet - upperBoxBaseSet ∧
      -circlePoint φ ∈ upperBoxBaseSet - upperBoxBaseSet ∧ |φ - θ| < ε := fun ε hε ↦ by
    obtain ⟨m, hm⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
    obtain ⟨σ, hσ⟩ := exists_descendant_mem_angle (E := initArc0)
      (by rw [initArc0_def]; positivity) (m + 1) (by simpa [initArc0_def] using hθ)
    let A := initArc0.descendant (m + 1) σ
    have hA_len : A.arcLen = (Real.pi / 2) * (1 / 4 : ℝ) ^ (m + 1) := by
      rw [UnitArc.descendant_arcLen, initArc0_def, one_div, inv_pow, div_eq_mul_inv]
    have hA_nonneg : 0 ≤ A.arcLen := by rw [hA_len]; positivity
    have hcenter_mem : A.center ∈ upperBoxBaseSet := by
      rw [upperBoxBaseSet_def, arcLimitSet_def, arcLimitSet_def, initArc1_def, initArc2_def]
      rcases initArc0.descendant_succ_center_mem_dual m σ with h1 | h2
      · exact Or.inl (Or.inr (subset_closure h1))
      · exact Or.inr (subset_closure h2)
    have hq1_mem : A.quarterPoint1 ∈ upperBoxBaseSet := by
      rw [upperBoxBaseSet_def, arcLimitSet_def, arcTreePoints_def]
      exact Or.inl (Or.inl (subset_closure (Set.mem_iUnion₂.mpr ⟨m + 1, σ, by simp [A]⟩)))
    let φ := A.startAngle + A.arcLen / 4
    have hpos_mem : circlePoint φ ∈ upperBoxBaseSet - upperBoxBaseSet := by
      refine Set.mem_sub.mpr ⟨A.quarterPoint1, hq1_mem, A.center, hcenter_mem, ?_⟩
      simp [φ, UnitArc.quarterPoint1_def]
    have hneg_mem : -circlePoint φ ∈ upperBoxBaseSet - upperBoxBaseSet := by
      refine Set.mem_sub.mpr ⟨A.center, hcenter_mem, A.quarterPoint1, hq1_mem, ?_⟩
      simp [φ, UnitArc.quarterPoint1_def]
    have hφ_le : |φ - θ| ≤ A.arcLen := by
      dsimp only [φ]
      exact abs_le.mpr ⟨by linarith [hσ.2, hA_nonneg], by linarith [hσ.1, hA_nonneg]⟩
    exact ⟨φ, hpos_mem, hneg_mem, hφ_le.trans_lt (hA_len ▸ hm m le_rfl)⟩
  rw [← hclosed.closure_eq, Metric.mem_closure_iff, Metric.mem_closure_iff]
  refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · obtain ⟨φ, h1, _, hφ⟩ := happrox ε hε
    exact ⟨circlePoint φ, h1, (dist_circlePoint_le θ φ).trans_lt (by rwa [abs_sub_comm])⟩
  · obtain ⟨φ, _, h2, hφ⟩ := happrox ε hε
    refine ⟨-circlePoint φ, h2, ?_⟩
    rw [dist_neg_neg]
    exact (dist_circlePoint_le θ φ).trans_lt (by rwa [abs_sub_comm])

/-- The set `upperBoxDipoleSet` is a planar dipole Kakeya set ($K \in \mathcal{DK}_2$). -/
theorem isDipoleKakeyaSet_upperBoxDipoleSet : IsDipoleKakeyaSet 2 upperBoxDipoleSet := by
  refine ⟨isCompact_upperBoxDipoleSet.isBounded, fun v hv ↦ ?_⟩
  rw [← unitCircleArc_zero_two_pi, mem_unitCircleArc_iff] at hv
  rcases hv with ⟨φ, hφ, rfl⟩
  have hsub_base : upperBoxBaseSet - upperBoxBaseSet ⊆ upperBoxDipoleSet - upperBoxDipoleSet := by
    rw [upperBoxDipoleSet_def]
    exact Set.sub_subset_sub subset_union_left subset_union_left
  have hrot_mem : ∀ {w : ESpace2}, w ∈ upperBoxBaseSet - upperBoxBaseSet →
      rotPiHalf w ∈ upperBoxDipoleSet - upperBoxDipoleSet := by
    intro w hw
    rw [upperBoxDipoleSet_def]
    obtain ⟨y, hy, x, hx, rfl⟩ := Set.mem_sub.mp hw
    exact Set.mem_sub.mpr ⟨rotPiHalf y, subset_union_right (mem_image_of_mem _ hy),
      rotPiHalf x, subset_union_right (mem_image_of_mem _ hx), (rotPiHalf_sub y x).symm⟩
  by_cases h1 : φ ≤ Real.pi / 2
  · exact hsub_base (circlePoint_and_neg_mem_upperBoxBaseSet_sub ⟨hφ.1, h1⟩).1
  · by_cases h2 : φ ≤ Real.pi
    · have hθ : φ - Real.pi / 2 ∈ Set.Icc 0 (Real.pi / 2) := ⟨by linarith, by linarith⟩
      have hw := hrot_mem (circlePoint_and_neg_mem_upperBoxBaseSet_sub hθ).1
      rwa [rotPiHalf_circlePoint, sub_add_cancel] at hw
    · by_cases h3 : φ ≤ 3 * Real.pi / 2
      · have hθ : φ - Real.pi ∈ Set.Icc 0 (Real.pi / 2) := ⟨by linarith, by linarith⟩
        have hw := hsub_base (circlePoint_and_neg_mem_upperBoxBaseSet_sub hθ).2
        rwa [← circlePoint_add_pi, sub_add_cancel] at hw
      · have hθ : φ - 3 * Real.pi / 2 ∈ Set.Icc 0 (Real.pi / 2) :=
          ⟨by linarith, by linarith [hφ.2]⟩
        have hw := hrot_mem (circlePoint_and_neg_mem_upperBoxBaseSet_sub hθ).2
        rwa [← circlePoint_add_pi, rotPiHalf_circlePoint,
          show φ - 3 * Real.pi / 2 + Real.pi + Real.pi / 2 = φ by ring] at hw

end OppositeArcDuality

end Papers.arxiv_1912_01523

end
