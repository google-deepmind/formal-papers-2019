module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asahi Takaoka, "Linear-semiorders and their
   incomparability graphs", arXiv:1907.07845 (v2), https://arxiv.org/abs/1907.07845v2. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1907_07845.Characterization
public import Papers.arxiv_1907_07845.GallaiReversal

import Mathlib.Tactic.Linarith

/-!
# Comparability Invariance of Linear-Semiorders (`arXiv:1907.07845v2`, Section 5)

Formalization of Section 5 (`sec:compa`, Part 2) of Asahi Takaoka, *"Linear-semiorders and their
incomparability graphs"* (`arXiv:1907.07845v2`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
- Unit-injective triangle representations: `TriangleRepr.IsUnitInjective`,
  `isLinearSemiorder_of_isUnitInjective`.
- Non-isolated core (, Lemma 23): `nonIsolatedSet`,
  `IsAutonomous.isAutonomous_nonIsolatedSet`, `reverseAutonomous_nonIsolatedSet`.
- Trapezoid box & crossing (–, Lemmas 24–26): `trapezoidL1`–
  `trapezoidR2`, `insideTrapezoid`, `trapezoidBoxSet`, `lt_or_gt_p_of_not_mem_trapezoidBoxSet`,
  `not_mem_trapezoidBoxSet_crosses`, `not_mem_trapezoidBoxSet_trichotomy`,
  `isAutonomous_trapezoidBoxSet`.
- Flipping & separation (–, Lemmas 27–30): `flipTriangleRepr`,
  `flipTriangleRepr_toOrder`, `incomparable_sdiff_nonIsolatedSet`,
  `isAutonomous_sdiff_reverseAutonomous`, `reverseAutonomous_reverseAutonomous_sdiff`,
  `nonIsolatedSet_iter_ssubset`.
- Comparability invariance (, Lemma 22;
  , Theorem 19): `isLinearSemiorder_reverseAutonomous`,
  `isLinearSemiorder_iff_of_comparabilityGraph_eq`. Source discrepancies: None.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_1907_07845

/-! ### 1. Unit-Injective Triangle Representations -/

section UnitInjectiveTriangleRepr
variable {V : Type*}

namespace TriangleRepr

/-- A triangle representation `T` is unit-injective if `T.p` is injective and `T.base` is unit. -/
def IsUnitInjective (T : TriangleRepr V) : Prop := Injective T.p ∧ T.base.IsUnit
lemma isUnitInjective_def (T : TriangleRepr V) :
    T.IsUnitInjective = (Injective T.p ∧ T.base.IsUnit) := rfl
@[grind =] theorem isUnitInjective_iff {T : TriangleRepr V} :
    T.IsUnitInjective ↔ Injective T.p ∧ T.base.IsUnit := .rfl
theorem IsUnitInjective.injective {T : TriangleRepr V} (h : T.IsUnitInjective) :
    Injective T.p := h.1
theorem IsUnitInjective.isUnit {T : TriangleRepr V} (h : T.IsUnitInjective) :
    T.base.IsUnit := h.2
theorem IsWellFormed.isUnitInjective {T : TriangleRepr V} (h : T.IsWellFormed) :
    T.IsUnitInjective := ⟨(isWellFormed_iff.mp h).1, (isWellFormed_iff.mp h).2.1⟩

end TriangleRepr

/-- Any digraph represented by a unit-injective triangle representation is a linear-semiorder. -/
theorem isLinearSemiorder_of_isUnitInjective {P : Digraph V} {T : TriangleRepr V}
    (hT : T.IsUnitInjective) (hP : T.toOrder = P) : IsLinearSemiorder P := by
  let L : Digraph V := ⟨fun u v ↦ T.p u < T.p v⟩
  have hL : IsStrictLinearOrder L := by
    rw [isStrictLinearOrder_iff, isStrictPartialOrder_iff]
    refine ⟨⟨fun v hv ↦ lt_irrefl (T.p v) hv, fun _ _ _ huv hvw ↦ huv.trans hvw⟩,
      fun _ _ hne ↦ lt_or_gt_of_ne (hT.injective.ne hne)⟩
  have hS : IsSemiorder T.base.toOrder := isSemiorder_iff.mpr
    ⟨T.base, hT.isUnit, IntervalRepr.isReprOf_iff.mpr fun _ _ ↦ .rfl⟩
  have hLS : L ⊓ T.base.toOrder = P := by
    rw [← hP]; ext u v
    simp only [Digraph.inf_adj, IntervalRepr.toOrder_adj, TriangleRepr.toOrder_adj, L]
  exact isLinearSemiorder_iff.mpr ⟨L, T.base.toOrder, hL, hS, hLS⟩

end UnitInjectiveTriangleRepr

/-! ### 2. Non-Isolated Autonomous Core (`lemma:2`, Lemma 23) -/

section NonIsolatedSet
variable {V : Type*} {P : Digraph V} {A : Set V}

/-- The non-isolated subset $A^*$ of `A` in `P`: elements `a ∈ A` comparable to some `a' ∈ A`. -/
def nonIsolatedSet (P : Digraph V) (A : Set V) : Set V :=
  {a ∈ A | ∃ a' ∈ A, AreComparable P a a'}
lemma nonIsolatedSet_def (P : Digraph V) (A : Set V) :
    nonIsolatedSet P A = {a ∈ A | ∃ a' ∈ A, AreComparable P a a'} := rfl
@[simp, grind =] theorem mem_nonIsolatedSet_iff {a : V} :
    a ∈ nonIsolatedSet P A ↔ a ∈ A ∧ ∃ a' ∈ A, AreComparable P a a' := .rfl
theorem nonIsolatedSet_subset (P : Digraph V) (A : Set V) : nonIsolatedSet P A ⊆ A :=
  fun _ ha ↦ ha.1

theorem exists_areComparable_in_nonIsolatedSet {a : V} (ha : a ∈ nonIsolatedSet P A) :
    ∃ a' ∈ nonIsolatedSet P A, AreComparable P a a' := by
  obtain ⟨haA, a', ha'A, hcmp⟩ := mem_nonIsolatedSet_iff.mp ha
  exact ⟨a', mem_nonIsolatedSet_iff.mpr ⟨ha'A, a, haA, hcmp.symm⟩, hcmp⟩

theorem not_areComparable_of_mem_sdiff_nonIsolatedSet {a b : V} (ha : a ∈ A)
    (hna : a ∉ nonIsolatedSet P A) (hb : b ∈ A) : ¬ AreComparable P a b := fun hcmp ↦
  hna (mem_nonIsolatedSet_iff.mpr ⟨ha, b, hb, hcmp⟩)

/-- **Lemma 23 (`lemma:2`, Part 1)**: if `A` is autonomous in `P` and `nonIsolatedSet P A` is
nonempty, then `nonIsolatedSet P A` is autonomous in `P`. -/
theorem IsAutonomous.isAutonomous_nonIsolatedSet (hA : IsAutonomous P A)
    (hne : (nonIsolatedSet P A).Nonempty) : IsAutonomous P (nonIsolatedSet P A) := by
  refine isAutonomous_iff.mpr ⟨hne, fun v hv a₁ a₂ ha₁ ha₂ ↦ ?_⟩
  by_cases hvA : v ∈ A
  · have hno : ∀ a ∈ nonIsolatedSet P A, ¬ P.Adj v a ∧ ¬ P.Adj a v := fun a ha ↦ by
      have hnc := not_areComparable_of_mem_sdiff_nonIsolatedSet hvA hv
        (nonIsolatedSet_subset P A ha)
      rwa [areComparable_iff, not_or] at hnc
    exact ⟨iff_of_false (hno a₁ ha₁).1 (hno a₂ ha₂).1,
      iff_of_false (hno a₁ ha₁).2 (hno a₂ ha₂).2⟩
  · have ha₁A := nonIsolatedSet_subset P A ha₁; have ha₂A := nonIsolatedSet_subset P A ha₂
    exact ⟨hA.adj_left_iff hvA ha₁A ha₂A, hA.adj_right_iff hvA ha₁A ha₂A⟩

/-- **Lemma 23 (`lemma:2`, Part 2)**: reversing `nonIsolatedSet P A` yields the same digraph as
reversing `A`. -/
theorem reverseAutonomous_nonIsolatedSet (P : Digraph V) (A : Set V) :
    reverseAutonomous P (nonIsolatedSet P A) = reverseAutonomous P A := by
  ext u v; rw [reverseAutonomous_adj, reverseAutonomous_adj]
  by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
  · by_cases hu : u ∈ nonIsolatedSet P A <;> by_cases hv : v ∈ nonIsolatedSet P A
    · simp [hu, hv, huA, hvA]
    all_goals
      have hnc : ¬ AreComparable P u v := by
        first | exact not_areComparable_of_mem_sdiff_nonIsolatedSet huA hu hvA
              | exact fun h ↦ not_areComparable_of_mem_sdiff_nonIsolatedSet hvA hv huA h.symm
      rw [areComparable_iff, not_or] at hnc; simp [hu, hv, huA, hvA, hnc.1, hnc.2]
  all_goals
    have hnotA : ¬ (u ∈ A ∧ v ∈ A) := by tauto
    have hnot : ¬ (u ∈ nonIsolatedSet P A ∧ v ∈ nonIsolatedSet P A) := fun h ↦
      hnotA ⟨nonIsolatedSet_subset P A h.1, nonIsolatedSet_subset P A h.2⟩
    simp only [← and_assoc, hnotA, hnot, false_and, not_false_eq_true, true_and, false_or]

/-- If `nonIsolatedSet P A` is empty, then reversing `A` leaves `P` unchanged. -/
theorem reverseAutonomous_eq_self_of_nonIsolatedSet_eq_empty (h : nonIsolatedSet P A = ∅) :
    reverseAutonomous P A = P := by
  rw [← reverseAutonomous_nonIsolatedSet, h]; ext u v; simp [reverseAutonomous_adj]

end NonIsolatedSet

/-! ### 3. Trapezoid Bounds and Box Set $B$ -/

section Trapezoid
variable {V : Type*} [Finite V]

private noncomputable def setMin (f : V → ℝ) (S : Set V) : ℝ := by
  classical
  exact if h : S.Nonempty then Finset.min' ((Set.toFinite S).toFinset.image f)
    (Finset.image_nonempty.mpr ((Set.Finite.toFinset_nonempty (Set.toFinite S)).mpr h)) else 0
private noncomputable def setMax (f : V → ℝ) (S : Set V) : ℝ := by
  classical
  exact if h : S.Nonempty then Finset.max' ((Set.toFinite S).toFinset.image f)
    (Finset.image_nonempty.mpr ((Set.Finite.toFinset_nonempty (Set.toFinite S)).mpr h)) else 0

private lemma setMin_le {f : V → ℝ} {S : Set V} {v : V} (hv : v ∈ S) : setMin f S ≤ f v := by
  classical dsimp only [setMin]; split_ifs with h
  · exact Finset.min'_le _ _ (Finset.mem_image_of_mem f ((Set.Finite.mem_toFinset _).mpr hv))
  · exact absurd ⟨v, hv⟩ h
private lemma exists_mem_setMin_eq (f : V → ℝ) {S : Set V} (hS : S.Nonempty) :
    ∃ a ∈ S, f a = setMin f S := by
  classical dsimp only [setMin]; split_ifs
  obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp (Finset.min'_mem ((Set.toFinite S).toFinset.image f)
    (Finset.image_nonempty.mpr ((Set.Finite.toFinset_nonempty (Set.toFinite S)).mpr hS)))
  exact ⟨a, (Set.Finite.mem_toFinset _).mp ha, heq⟩
private lemma le_setMin_iff (f : V → ℝ) {S : Set V} (hS : S.Nonempty) {c : ℝ} :
    c ≤ setMin f S ↔ ∀ a ∈ S, c ≤ f a :=
  ⟨fun hc _ ha ↦ hc.trans (setMin_le ha),
    fun hall ↦ let ⟨a, ha, heq⟩ := exists_mem_setMin_eq f hS; heq ▸ hall a ha⟩
private lemma setMin_eq_of_subset {f : V → ℝ} {S B : Set V} (hS : S.Nonempty) (hSB : S ⊆ B)
    (hB : ∀ v ∈ B, setMin f S ≤ f v) : setMin f B = setMin f S := by
  refine le_antisymm ?_ ((le_setMin_iff f (hS.mono hSB)).mpr hB)
  obtain ⟨_, ha, h⟩ := exists_mem_setMin_eq f hS; exact h ▸ setMin_le (hSB ha)

private lemma le_setMax {f : V → ℝ} {S : Set V} {v : V} (hv : v ∈ S) : f v ≤ setMax f S := by
  classical dsimp only [setMax]; split_ifs with h
  · exact Finset.le_max' _ _ (Finset.mem_image_of_mem f ((Set.Finite.mem_toFinset _).mpr hv))
  · exact absurd ⟨v, hv⟩ h
private lemma exists_mem_setMax_eq (f : V → ℝ) {S : Set V} (hS : S.Nonempty) :
    ∃ a ∈ S, f a = setMax f S := by
  classical dsimp only [setMax]; split_ifs
  obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp (Finset.max'_mem ((Set.toFinite S).toFinset.image f)
    (Finset.image_nonempty.mpr ((Set.Finite.toFinset_nonempty (Set.toFinite S)).mpr hS)))
  exact ⟨a, (Set.Finite.mem_toFinset _).mp ha, heq⟩
private lemma setMax_le_iff (f : V → ℝ) {S : Set V} (hS : S.Nonempty) {c : ℝ} :
    setMax f S ≤ c ↔ ∀ a ∈ S, f a ≤ c :=
  ⟨fun hc _ ha ↦ (le_setMax ha).trans hc,
    fun hall ↦ let ⟨a, ha, heq⟩ := exists_mem_setMax_eq f hS; heq ▸ hall a ha⟩
private lemma setMax_eq_of_subset {f : V → ℝ} {S B : Set V} (hS : S.Nonempty) (hSB : S ⊆ B)
    (hB : ∀ v ∈ B, f v ≤ setMax f S) : setMax f B = setMax f S := by
  refine le_antisymm ((setMax_le_iff f (hS.mono hSB)).mpr hB) ?_
  obtain ⟨_, ha, h⟩ := exists_mem_setMax_eq f hS; exact h ▸ le_setMax (hSB ha)

/-- Upper-left corner $l_1 = \min_{v \in S} p(v)$ of $C(S)$ on $L_1$ (`0` if `S = ∅`). -/
noncomputable def trapezoidL1 (T : TriangleRepr V) (S : Set V) : ℝ := by
  classical
  exact if h : S.Nonempty then Finset.min' ((Set.toFinite S).toFinset.image T.p)
    (Finset.image_nonempty.mpr ((Set.Finite.toFinset_nonempty (Set.toFinite S)).mpr h)) else 0

/-- Upper-right corner $r_1 = \max_{v \in S} p(v)$ of $C(S)$ on $L_1$ (`0` if `S = ∅`). -/
noncomputable def trapezoidR1 (T : TriangleRepr V) (S : Set V) : ℝ := by
  classical
  exact if h : S.Nonempty then Finset.max' ((Set.toFinite S).toFinset.image T.p)
    (Finset.image_nonempty.mpr ((Set.Finite.toFinset_nonempty (Set.toFinite S)).mpr h)) else 0

/-- Lower-left corner $l_2 = \min_{v \in S} l(v)$ of $C(S)$ on $L_2$ (`0` if `S = ∅`). -/
noncomputable def trapezoidL2 (T : TriangleRepr V) (S : Set V) : ℝ := by
  classical
  exact if h : S.Nonempty then Finset.min' ((Set.toFinite S).toFinset.image T.base.l)
    (Finset.image_nonempty.mpr ((Set.Finite.toFinset_nonempty (Set.toFinite S)).mpr h)) else 0

/-- Lower-right corner $r_2 = \max_{v \in S} r(v)$ of $C(S)$ on $L_2$ (`0` if `S = ∅`). -/
noncomputable def trapezoidR2 (T : TriangleRepr V) (S : Set V) : ℝ := by
  classical
  exact if h : S.Nonempty then Finset.max' ((Set.toFinite S).toFinset.image T.base.r)
    (Finset.image_nonempty.mpr ((Set.Finite.toFinset_nonempty (Set.toFinite S)).mpr h)) else 0

theorem trapezoidL1_le (T : TriangleRepr V) {S : Set V} {v : V} (hv : v ∈ S) :
    trapezoidL1 T S ≤ T.p v := by dsimp only [trapezoidL1]; exact setMin_le hv
theorem exists_mem_trapezoidL1_eq (T : TriangleRepr V) {S : Set V} (hS : S.Nonempty) :
    ∃ a ∈ S, T.p a = trapezoidL1 T S := by
  dsimp only [trapezoidL1]; exact exists_mem_setMin_eq T.p hS
theorem le_trapezoidR1 (T : TriangleRepr V) {S : Set V} {v : V} (hv : v ∈ S) :
    T.p v ≤ trapezoidR1 T S := by dsimp only [trapezoidR1]; exact le_setMax hv
theorem exists_mem_trapezoidR1_eq (T : TriangleRepr V) {S : Set V} (hS : S.Nonempty) :
    ∃ a ∈ S, T.p a = trapezoidR1 T S := by
  dsimp only [trapezoidR1]; exact exists_mem_setMax_eq T.p hS
theorem trapezoidL2_le (T : TriangleRepr V) {S : Set V} {v : V} (hv : v ∈ S) :
    trapezoidL2 T S ≤ T.base.l v := by dsimp only [trapezoidL2]; exact setMin_le hv
theorem exists_mem_trapezoidL2_eq (T : TriangleRepr V) {S : Set V} (hS : S.Nonempty) :
    ∃ a ∈ S, T.base.l a = trapezoidL2 T S := by
  dsimp only [trapezoidL2]; exact exists_mem_setMin_eq T.base.l hS
theorem le_trapezoidR2 (T : TriangleRepr V) {S : Set V} {v : V} (hv : v ∈ S) :
    T.base.r v ≤ trapezoidR2 T S := by dsimp only [trapezoidR2]; exact le_setMax hv
theorem exists_mem_trapezoidR2_eq (T : TriangleRepr V) {S : Set V} (hS : S.Nonempty) :
    ∃ a ∈ S, T.base.r a = trapezoidR2 T S := by
  dsimp only [trapezoidR2]; exact exists_mem_setMax_eq T.base.r hS
theorem le_trapezoidL1_iff (T : TriangleRepr V) {S : Set V} (hS : S.Nonempty) {c : ℝ} :
    c ≤ trapezoidL1 T S ↔ ∀ a ∈ S, c ≤ T.p a := by
  dsimp only [trapezoidL1]; exact le_setMin_iff T.p hS
theorem trapezoidR1_le_iff (T : TriangleRepr V) {S : Set V} (hS : S.Nonempty) {c : ℝ} :
    trapezoidR1 T S ≤ c ↔ ∀ a ∈ S, T.p a ≤ c := by
  dsimp only [trapezoidR1]; exact setMax_le_iff T.p hS

/-- A vertex `v` lies inside $C(S)$ if `T.p v ∈ [l₁, r₁]` and `T.base.l v, T.base.r v ∈ [l₂, r₂]`.
-/
def insideTrapezoid (T : TriangleRepr V) (S : Set V) (v : V) : Prop :=
  T.p v ∈ Set.Icc (trapezoidL1 T S) (trapezoidR1 T S) ∧
    T.base.l v ∈ Set.Icc (trapezoidL2 T S) (trapezoidR2 T S) ∧
    T.base.r v ∈ Set.Icc (trapezoidL2 T S) (trapezoidR2 T S)
lemma insideTrapezoid_def (T : TriangleRepr V) (S : Set V) (v : V) :
    insideTrapezoid T S v = (T.p v ∈ Set.Icc (trapezoidL1 T S) (trapezoidR1 T S) ∧
      T.base.l v ∈ Set.Icc (trapezoidL2 T S) (trapezoidR2 T S) ∧
      T.base.r v ∈ Set.Icc (trapezoidL2 T S) (trapezoidR2 T S)) := rfl
@[simp, grind =] theorem insideTrapezoid_iff (T : TriangleRepr V) (S : Set V) (v : V) :
    insideTrapezoid T S v ↔ T.p v ∈ Set.Icc (trapezoidL1 T S) (trapezoidR1 T S) ∧
      T.base.l v ∈ Set.Icc (trapezoidL2 T S) (trapezoidR2 T S) ∧
      T.base.r v ∈ Set.Icc (trapezoidL2 T S) (trapezoidR2 T S) := .rfl
theorem insideTrapezoid_iff_bounds (T : TriangleRepr V) (S : Set V) (v : V) :
    insideTrapezoid T S v ↔ (trapezoidL1 T S ≤ T.p v ∧ T.p v ≤ trapezoidR1 T S) ∧
      trapezoidL2 T S ≤ T.base.l v ∧ T.base.r v ≤ trapezoidR2 T S := by
  rw [insideTrapezoid_iff, Set.mem_Icc, Set.mem_Icc, Set.mem_Icc]; have hle := T.base.le v
  exact ⟨fun h ↦ ⟨h.1, h.2.1.1, h.2.2.2⟩,
    fun h ↦ ⟨h.1, ⟨h.2.1, hle.trans h.2.2⟩, ⟨h.2.1.trans hle, h.2.2⟩⟩⟩

/-- The trapezoid box set $B = \{v \in V \mid T(v) \subseteq C(S)\}$. -/
def trapezoidBoxSet (T : TriangleRepr V) (S : Set V) : Set V := {v : V | insideTrapezoid T S v}
lemma trapezoidBoxSet_def (T : TriangleRepr V) (S : Set V) :
    trapezoidBoxSet T S = {v : V | insideTrapezoid T S v} := rfl
@[simp, grind =] theorem mem_trapezoidBoxSet_iff (T : TriangleRepr V) (S : Set V) (v : V) :
    v ∈ trapezoidBoxSet T S ↔ insideTrapezoid T S v := .rfl
theorem subset_trapezoidBoxSet (T : TriangleRepr V) (S : Set V) : S ⊆ trapezoidBoxSet T S :=
  fun _ hv ↦ (mem_trapezoidBoxSet_iff T S _).mpr <| (insideTrapezoid_iff_bounds T S _).mpr
    ⟨⟨trapezoidL1_le T hv, le_trapezoidR1 T hv⟩, trapezoidL2_le T hv, le_trapezoidR2 T hv⟩

theorem trapezoidL1_trapezoidBoxSet (T : TriangleRepr V) {S : Set V} (hS : S.Nonempty) :
    trapezoidL1 T (trapezoidBoxSet T S) = trapezoidL1 T S := by
  dsimp only [trapezoidL1]; exact setMin_eq_of_subset hS (subset_trapezoidBoxSet T S)
    fun v hv ↦ ((insideTrapezoid_iff_bounds T S v).mp hv).1.1
theorem trapezoidR1_trapezoidBoxSet (T : TriangleRepr V) {S : Set V} (hS : S.Nonempty) :
    trapezoidR1 T (trapezoidBoxSet T S) = trapezoidR1 T S := by
  dsimp only [trapezoidR1]; exact setMax_eq_of_subset hS (subset_trapezoidBoxSet T S)
    fun v hv ↦ ((insideTrapezoid_iff_bounds T S v).mp hv).1.2
theorem trapezoidL2_trapezoidBoxSet (T : TriangleRepr V) {S : Set V} (hS : S.Nonempty) :
    trapezoidL2 T (trapezoidBoxSet T S) = trapezoidL2 T S := by
  dsimp only [trapezoidL2]; exact setMin_eq_of_subset hS (subset_trapezoidBoxSet T S)
    fun v hv ↦ ((insideTrapezoid_iff_bounds T S v).mp hv).2.1
theorem trapezoidR2_trapezoidBoxSet (T : TriangleRepr V) {S : Set V} (hS : S.Nonempty) :
    trapezoidR2 T (trapezoidBoxSet T S) = trapezoidR2 T S := by
  dsimp only [trapezoidR2]; exact setMax_eq_of_subset hS (subset_trapezoidBoxSet T S)
    fun v hv ↦ ((insideTrapezoid_iff_bounds T S v).mp hv).2.2

end Trapezoid

/-! ### 4. Crossing Lemmas and Autonomy of $B$ (`lemma:3`–`lemma:5`, Lemmas 24–26) -/

section CrossingAndBoxAutonomy
variable {V : Type*} [Finite V] {P : Digraph V} {A : Set V} {T : TriangleRepr V}

/-- For every `v ∉ B`, `T.p v` lies strictly outside `[trapezoidL1 T A*, trapezoidR1 T A*]`. -/
theorem lt_or_gt_p_of_not_mem_trapezoidBoxSet (hT : T.IsUnitInjective) (hP : T.toOrder = P)
    (hA : IsAutonomous P A) (hAne : (nonIsolatedSet P A).Nonempty) {v : V}
    (hvB : v ∉ trapezoidBoxSet T (nonIsolatedSet P A)) :
    T.p v < trapezoidL1 T (nonIsolatedSet P A) ∨
      trapezoidR1 T (nonIsolatedSet P A) < T.p v := by
  let S := nonIsolatedSet P A; have hS := hA.isAutonomous_nonIsolatedSet hAne
  have hPadj : ∀ x y : V, P.Adj x y ↔ T.p x < T.p y ∧ T.base.r x < T.base.l y := fun x y ↦
    hP ▸ TriangleRepr.toOrder_adj T x y
  have hunit : ∀ x : V, T.base.r x = T.base.l x + 1 := IntervalRepr.isUnit_iff.mp hT.isUnit
  by_cases hlt : T.p v < trapezoidL1 T S; · exact .inl hlt
  by_cases hgt : trapezoidR1 T S < T.p v; · exact .inr hgt
  exfalso; have hp_lo := not_lt.mp hlt; have hp_hi := not_lt.mp hgt
  rw [mem_trapezoidBoxSet_iff, insideTrapezoid_iff_bounds] at hvB
  rcases by_contra fun hnot ↦
      hvB ⟨⟨hp_lo, hp_hi⟩, not_or.mp hnot |>.imp not_lt.mp not_lt.mp⟩ with
      (hl_lt : T.base.l v < trapezoidL2 T S) | (hr_gt : trapezoidR2 T S < T.base.r v)
  · have hvS : v ∉ S := fun hvS ↦ not_lt.mpr (trapezoidL2_le T hvS) hl_lt
    obtain ⟨b₁, hb₁S, hb₁eq⟩ := exists_mem_trapezoidR1_eq T hAne
    have hnb₁ : ¬ P.Adj v b₁ := by
      by_cases hlr : trapezoidL2 T S ≤ T.base.r v
      · obtain ⟨a₂, ha₂S, ha₂eq⟩ := exists_mem_trapezoidL2_eq T hAne
        exact mt (hS.adj_left_iff hvS ha₂S hb₁S).mpr fun h ↦ by linarith [((hPadj v a₂).mp h).2]
      · obtain ⟨a₁, ha₁S, ha₁eq⟩ := exists_mem_trapezoidL1_eq T hAne
        exact mt (hS.adj_left_iff hvS ha₁S hb₁S).mpr fun h ↦ by linarith [((hPadj v a₁).mp h).1]
    obtain ⟨a', ha'S, hcmp⟩ := exists_areComparable_in_nonIsolatedSet hb₁S
    have ha'b₁ : P.Adj a' b₁ := (areComparable_iff.mp hcmp).elim (fun h ↦ False.elim (by
      linarith [((hPadj b₁ a').mp h).1, le_trapezoidR1 T ha'S])) id
    have hp_ge : T.p b₁ ≤ T.p v := by_contra fun hlt' ↦ hnb₁ ((hPadj v b₁).mpr ⟨not_le.mp hlt',
      by linarith [((hPadj a' b₁).mp ha'b₁).2, trapezoidL2_le T ha'S, hunit v, hunit a']⟩)
    exact hvS (hT.injective (show T.p v = T.p b₁ by linarith) ▸ hb₁S)
  · have hvS : v ∉ S := fun hvS ↦ not_lt.mpr (le_trapezoidR2 T hvS) hr_gt
    obtain ⟨a₁, ha₁S, ha₁eq⟩ := exists_mem_trapezoidL1_eq T hAne
    have hna₁ : ¬ P.Adj a₁ v := by
      by_cases hlr : T.base.l v ≤ trapezoidR2 T S
      · obtain ⟨b₂, hb₂S, hb₂eq⟩ := exists_mem_trapezoidR2_eq T hAne
        exact mt (hS.adj_right_iff hvS hb₂S ha₁S).mpr fun h ↦ by linarith [((hPadj b₂ v).mp h).2]
      · obtain ⟨b₁, hb₁S, hb₁eq⟩ := exists_mem_trapezoidR1_eq T hAne
        exact mt (hS.adj_right_iff hvS hb₁S ha₁S).mpr fun h ↦ by linarith [((hPadj b₁ v).mp h).1]
    obtain ⟨a', ha'S, hcmp⟩ := exists_areComparable_in_nonIsolatedSet ha₁S
    have ha₁a' : P.Adj a₁ a' := (areComparable_iff.mp hcmp).elim id (fun h ↦ False.elim (by
      linarith [((hPadj a' a₁).mp h).1, trapezoidL1_le T ha'S]))
    have hp_le : T.p v ≤ T.p a₁ := by_contra fun hlt' ↦ hna₁ ((hPadj a₁ v).mpr ⟨not_le.mp hlt',
      by linarith [((hPadj a₁ a').mp ha₁a').2, le_trapezoidR2 T ha'S, hunit v, hunit a']⟩)
    exact hvS (hT.injective (show T.p v = T.p a₁ by linarith) ▸ ha₁S)

/-- **Lemma 24 (`lemma:3`)**: if `v ∉ B` does not lie strictly left or right of $C(A^*)$, then `v`
crosses every triangle contained in $C(A^*)$. -/
theorem not_mem_trapezoidBoxSet_crosses (hT : T.IsUnitInjective) (hP : T.toOrder = P)
    (hA : IsAutonomous P A) (hAne : (nonIsolatedSet P A).Nonempty) {v : V}
    (hvB : v ∉ trapezoidBoxSet T (nonIsolatedSet P A))
    (hnl : ¬ (T.p v < trapezoidL1 T (nonIsolatedSet P A) ∧
      T.base.r v < trapezoidL2 T (nonIsolatedSet P A)))
    (hnr : ¬ (trapezoidR1 T (nonIsolatedSet P A) < T.p v ∧
      trapezoidR2 T (nonIsolatedSet P A) < T.base.l v)) :
    ∀ ⦃p₀ l₀ r₀ : ℝ⦄,
      p₀ ∈ Set.Icc (trapezoidL1 T (nonIsolatedSet P A)) (trapezoidR1 T (nonIsolatedSet P A)) →
      trapezoidL2 T (nonIsolatedSet P A) ≤ l₀ →
      r₀ ≤ trapezoidR2 T (nonIsolatedSet P A) → r₀ = l₀ + 1 →
      ¬ (T.p v < p₀ ∧ T.base.r v < l₀) ∧ ¬ (p₀ < T.p v ∧ r₀ < T.base.l v) := by
  let S := nonIsolatedSet P A; have hS := hA.isAutonomous_nonIsolatedSet hAne
  have hPadj : ∀ x y : V, P.Adj x y ↔ T.p x < T.p y ∧ T.base.r x < T.base.l y := fun x y ↦
    hP ▸ TriangleRepr.toOrder_adj T x y
  have hunit : ∀ x : V, T.base.r x = T.base.l x + 1 := IntervalRepr.isUnit_iff.mp hT.isUnit
  obtain ⟨a₂, ha₂S, ha₂eq⟩ := exists_mem_trapezoidL2_eq T hAne
  obtain ⟨b₂, hb₂S, hb₂eq⟩ := exists_mem_trapezoidR2_eq T hAne
  rcases lt_or_gt_p_of_not_mem_trapezoidBoxSet hT hP hA hAne hvB with hlt | hgt
  · have hrv : trapezoidL2 T S ≤ T.base.r v := by_contra fun h' ↦ hnl ⟨hlt, not_le.mp h'⟩
    have hvS : v ∉ S := fun h ↦ not_lt.mpr (trapezoidL1_le T h) hlt
    have hnb₂ := mt (hS.adj_left_iff hvS ha₂S hb₂S).mpr
      fun h ↦ not_lt.mpr (ha₂eq ▸ hrv) ((hPadj v a₂).mp h).2
    have hlb₂ : T.base.l b₂ ≤ T.base.r v := by_contra fun h' ↦
      hnb₂ ((hPadj v b₂).mpr ⟨hlt.trans_le (trapezoidL1_le T hb₂S), not_le.mp h'⟩)
    intro p₀ l₀ r₀ hp₀ hl₀ hr₀ hlen
    exact ⟨fun ⟨hpv, hrv'⟩ ↦ by linarith [hunit b₂], fun ⟨hp0, hlv'⟩ ↦ by linarith [hp₀.1]⟩
  · have hlv : T.base.l v ≤ trapezoidR2 T S := by_contra fun h' ↦ hnr ⟨hgt, not_le.mp h'⟩
    have hvS : v ∉ S := fun h ↦ not_lt.mpr (le_trapezoidR1 T h) hgt
    have hna₂ := mt (hS.adj_right_iff hvS hb₂S ha₂S).mpr
      fun h ↦ not_lt.mpr (hb₂eq ▸ hlv) ((hPadj b₂ v).mp h).2
    have hra₂ : T.base.l v ≤ T.base.r a₂ := by_contra fun h' ↦
      hna₂ ((hPadj a₂ v).mpr ⟨(le_trapezoidR1 T ha₂S).trans_lt hgt, not_le.mp h'⟩)
    intro p₀ l₀ r₀ hp₀ hl₀ hr₀ hlen
    exact ⟨fun ⟨hpv, hrv'⟩ ↦ by linarith [hp₀.2], fun ⟨hp0, hlv'⟩ ↦ by linarith [hunit a₂]⟩

/-- **Lemma 25 (`lemma:4`)**: every element `v ∉ B` lies strictly left of $C(A^*)$, strictly right
of $C(A^*)$, or crosses every triangle contained in $C(A^*)$. -/
theorem not_mem_trapezoidBoxSet_trichotomy (hT : T.IsUnitInjective) (hP : T.toOrder = P)
    (hA : IsAutonomous P A) (hAne : (nonIsolatedSet P A).Nonempty) {v : V}
    (hvB : v ∉ trapezoidBoxSet T (nonIsolatedSet P A)) :
    (T.p v < trapezoidL1 T (nonIsolatedSet P A) ∧
      T.base.r v < trapezoidL2 T (nonIsolatedSet P A)) ∨
    (trapezoidR1 T (nonIsolatedSet P A) < T.p v ∧
      trapezoidR2 T (nonIsolatedSet P A) < T.base.l v) ∨
    (∀ ⦃p₀ l₀ r₀ : ℝ⦄,
      p₀ ∈ Set.Icc (trapezoidL1 T (nonIsolatedSet P A)) (trapezoidR1 T (nonIsolatedSet P A)) →
      trapezoidL2 T (nonIsolatedSet P A) ≤ l₀ →
      r₀ ≤ trapezoidR2 T (nonIsolatedSet P A) → r₀ = l₀ + 1 →
      ¬ (T.p v < p₀ ∧ T.base.r v < l₀) ∧ ¬ (p₀ < T.p v ∧ r₀ < T.base.l v)) := by
  by_cases hnl : T.p v < trapezoidL1 T (nonIsolatedSet P A) ∧
      T.base.r v < trapezoidL2 T (nonIsolatedSet P A)
  · exact .inl hnl
  by_cases hnr : trapezoidR1 T (nonIsolatedSet P A) < T.p v ∧
      trapezoidR2 T (nonIsolatedSet P A) < T.base.l v
  · exact .inr (.inl hnr)
  exact .inr (.inr (not_mem_trapezoidBoxSet_crosses hT hP hA hAne hvB hnl hnr))

/-- **Lemma 26 (`lemma:5`)**: `B = trapezoidBoxSet T (nonIsolatedSet P A)` is autonomous in `P`. -/
theorem isAutonomous_trapezoidBoxSet (hT : T.IsUnitInjective) (hP : T.toOrder = P)
    (hA : IsAutonomous P A) (hAne : (nonIsolatedSet P A).Nonempty) :
    IsAutonomous P (trapezoidBoxSet T (nonIsolatedSet P A)) := by
  let S := nonIsolatedSet P A; let B := trapezoidBoxSet T S
  have hPadj : ∀ x y : V, P.Adj x y ↔ T.p x < T.p y ∧ T.base.r x < T.base.l y := fun x y ↦
    hP ▸ TriangleRepr.toOrder_adj T x y
  have hunit : ∀ x : V, T.base.r x = T.base.l x + 1 := IntervalRepr.isUnit_iff.mp hT.isUnit
  refine isAutonomous_iff.mpr ⟨hAne.mono (subset_trapezoidBoxSet T S), fun v hv b₁ b₂ hb₁ hb₂ ↦ ?_⟩
  have hb_bds : ∀ b ∈ B, (trapezoidL1 T S ≤ T.p b ∧ T.p b ≤ trapezoidR1 T S) ∧
      trapezoidL2 T S ≤ T.base.l b ∧ T.base.r b ≤ trapezoidR2 T S := fun b hb ↦
    (insideTrapezoid_iff_bounds T S b).mp ((mem_trapezoidBoxSet_iff T S b).mp hb)
  rcases not_mem_trapezoidBoxSet_trichotomy hT hP hA hAne hv with hL | hR | hX
  · have hl : ∀ b ∈ B, P.Adj v b ∧ ¬ P.Adj b v := fun b hb ↦ by
      have := hb_bds b hb; exact ⟨(hPadj v b).mpr ⟨hL.1.trans_le this.1.1, hL.2.trans_le this.2.1⟩,
        fun h ↦ by linarith [((hPadj b v).mp h).1, hL.1, this.1.1]⟩
    exact ⟨iff_of_true (hl _ hb₁).1 (hl _ hb₂).1, iff_of_false (hl _ hb₁).2 (hl _ hb₂).2⟩
  · have hr : ∀ b ∈ B, ¬ P.Adj v b ∧ P.Adj b v := fun b hb ↦ by
      have := hb_bds b hb; exact ⟨fun h ↦ by linarith [((hPadj v b).mp h).1, hR.1, this.1.2],
        (hPadj b v).mpr ⟨this.1.2.trans_lt hR.1, this.2.2.trans_lt hR.2⟩⟩
    exact ⟨iff_of_false (hr _ hb₁).1 (hr _ hb₂).1, iff_of_true (hr _ hb₁).2 (hr _ hb₂).2⟩
  · have hx : ∀ b ∈ B, ¬ P.Adj v b ∧ ¬ P.Adj b v := fun b hb ↦ by
      have := hb_bds b hb; have hcr := hX this.1 this.2.1 this.2.2 (hunit b)
      exact ⟨fun h ↦ hcr.1 ((hPadj v b).mp h), fun h ↦ hcr.2 ((hPadj b v).mp h)⟩
    exact ⟨iff_of_false (hx _ hb₁).1 (hx _ hb₂).1, iff_of_false (hx _ hb₁).2 (hx _ hb₂).2⟩

end CrossingAndBoxAutonomy

/-! ### 5. Trapezoid Flipping and Separation (`lemma:6`–`lemma:9`, Lemmas 27–30) -/

section FlippingAndSeparation
variable {V : Type*} [Finite V]

/-- Reflect the triangles of `B` relative to `C(B)` about `(l₁ + r₁)/2` on $L_1$ and
`(l₂ + r₂)/2` on $L_2$, leaving all triangles outside `B` unchanged. -/
noncomputable def flipTriangleRepr (T : TriangleRepr V) (B : Set V) : TriangleRepr V where
  p v := by classical exact if v ∈ B then trapezoidL1 T B + trapezoidR1 T B - T.p v else T.p v
  base :=
    { l := fun v ↦ by
        classical
        exact if v ∈ B then trapezoidL2 T B + trapezoidR2 T B - T.base.r v else T.base.l v
      r := fun v ↦ by
        classical
        exact if v ∈ B then trapezoidL2 T B + trapezoidR2 T B - T.base.l v else T.base.r v
      le := fun v ↦ by classical split_ifs <;> linarith [T.base.le v] }

@[simp] theorem flipTriangleRepr_p_of_mem (T : TriangleRepr V) {B : Set V} {v : V} (hv : v ∈ B) :
    (flipTriangleRepr T B).p v = trapezoidL1 T B + trapezoidR1 T B - T.p v := by
  classical dsimp only [flipTriangleRepr]; split_ifs; rfl
@[simp] theorem flipTriangleRepr_p_of_notMem (T : TriangleRepr V) {B : Set V} {v : V} (hv : v ∉ B) :
    (flipTriangleRepr T B).p v = T.p v := by classical dsimp only [flipTriangleRepr]; split_ifs; rfl
@[simp] theorem flipTriangleRepr_l_of_mem (T : TriangleRepr V) {B : Set V} {v : V} (hv : v ∈ B) :
    (flipTriangleRepr T B).base.l v = trapezoidL2 T B + trapezoidR2 T B - T.base.r v := by
  classical dsimp only [flipTriangleRepr]; split_ifs; rfl
@[simp] theorem flipTriangleRepr_l_of_notMem (T : TriangleRepr V) {B : Set V} {v : V}
    (hv : v ∉ B) : (flipTriangleRepr T B).base.l v = T.base.l v := by
  classical dsimp only [flipTriangleRepr]; split_ifs; rfl
@[simp] theorem flipTriangleRepr_r_of_mem (T : TriangleRepr V) {B : Set V} {v : V} (hv : v ∈ B) :
    (flipTriangleRepr T B).base.r v = trapezoidL2 T B + trapezoidR2 T B - T.base.l v := by
  classical dsimp only [flipTriangleRepr]; split_ifs; rfl
@[simp] theorem flipTriangleRepr_r_of_notMem (T : TriangleRepr V) {B : Set V} {v : V}
    (hv : v ∉ B) : (flipTriangleRepr T B).base.r v = T.base.r v := by
  classical dsimp only [flipTriangleRepr]; split_ifs; rfl

/-- Flipping any subset `B` preserves the unit-length property of the base intervals. -/
theorem isUnit_flipTriangleRepr_base {T : TriangleRepr V} (hunit : T.base.IsUnit) (B : Set V) :
    (flipTriangleRepr T B).base.IsUnit := IntervalRepr.isUnit_iff.mpr fun v ↦ by
  have hvu := IntervalRepr.isUnit_iff.mp hunit v; by_cases hv : v ∈ B <;> simp [hv] <;> linarith

variable {P : Digraph V} {A : Set V} {T : TriangleRepr V}

/-- Flipping `B = trapezoidBoxSet T (nonIsolatedSet P A)` preserves `IsUnitInjective`. -/
theorem isUnitInjective_flipTriangleRepr (hT : T.IsUnitInjective) (hP : T.toOrder = P)
    (hA : IsAutonomous P A) (hAne : (nonIsolatedSet P A).Nonempty) :
    (flipTriangleRepr T (trapezoidBoxSet T (nonIsolatedSet P A))).IsUnitInjective := by
  let S := nonIsolatedSet P A; let B := trapezoidBoxSet T S
  have hl₁ := trapezoidL1_trapezoidBoxSet T hAne; have hr₁ := trapezoidR1_trapezoidBoxSet T hAne
  refine TriangleRepr.isUnitInjective_iff.mpr
    ⟨fun u v heq ↦ ?_, isUnit_flipTriangleRepr_base hT.isUnit B⟩
  by_cases hu : u ∈ B <;> by_cases hv : v ∈ B
  · rw [flipTriangleRepr_p_of_mem T hu, flipTriangleRepr_p_of_mem T hv] at heq
    exact hT.injective (by linarith)
  · rw [flipTriangleRepr_p_of_mem T hu, flipTriangleRepr_p_of_notMem T hv, hl₁, hr₁] at heq
    have hub := ((insideTrapezoid_iff_bounds T S u).mp ((mem_trapezoidBoxSet_iff T S u).mp hu)).1
    rcases lt_or_gt_p_of_not_mem_trapezoidBoxSet hT hP hA hAne hv with hlt | hgt <;> linarith
  · rw [flipTriangleRepr_p_of_notMem T hu, flipTriangleRepr_p_of_mem T hv, hl₁, hr₁] at heq
    have hvb := ((insideTrapezoid_iff_bounds T S v).mp ((mem_trapezoidBoxSet_iff T S v).mp hv)).1
    rcases lt_or_gt_p_of_not_mem_trapezoidBoxSet hT hP hA hAne hu with hlt | hgt <;> linarith
  · rw [flipTriangleRepr_p_of_notMem T hu, flipTriangleRepr_p_of_notMem T hv] at heq
    exact hT.injective heq

/-- **Lemma 27 (`lemma:6`, Part 1)**: `flipTriangleRepr T B` represents `reverseAutonomous P B`. -/
theorem flipTriangleRepr_toOrder (hT : T.IsUnitInjective) (hP : T.toOrder = P)
    (hA : IsAutonomous P A) (hAne : (nonIsolatedSet P A).Nonempty) :
    (flipTriangleRepr T (trapezoidBoxSet T (nonIsolatedSet P A))).toOrder =
      reverseAutonomous P (trapezoidBoxSet T (nonIsolatedSet P A)) := by
  let S := nonIsolatedSet P A; let B := trapezoidBoxSet T S; let T' := flipTriangleRepr T B
  change T'.toOrder = reverseAutonomous P B
  have hl₁ := trapezoidL1_trapezoidBoxSet T hAne; have hr₁ := trapezoidR1_trapezoidBoxSet T hAne
  have hl₂ := trapezoidL2_trapezoidBoxSet T hAne; have hr₂ := trapezoidR2_trapezoidBoxSet T hAne
  have hunit : ∀ x : V, T.base.r x = T.base.l x + 1 := IntervalRepr.isUnit_iff.mp hT.isUnit
  have hPadj : ∀ x y : V, P.Adj x y ↔ T.p x < T.p y ∧ T.base.r x < T.base.l y := fun x y ↦
    hP ▸ TriangleRepr.toOrder_adj T x y
  have hb_in : ∀ b ∈ B, (trapezoidL1 T S ≤ T.p b ∧ T.p b ≤ trapezoidR1 T S) ∧
      trapezoidL2 T S ≤ T.base.l b ∧ T.base.r b ≤ trapezoidR2 T S ∧
      (trapezoidL1 T S ≤ T'.p b ∧ T'.p b ≤ trapezoidR1 T S) ∧ trapezoidL2 T S ≤ T'.base.l b ∧
      T'.base.r b ≤ trapezoidR2 T S ∧ T'.base.r b = T'.base.l b + 1 := fun b hb ↦ by
    have hbd := (insideTrapezoid_iff_bounds T S b).mp ((mem_trapezoidBoxSet_iff T S b).mp hb)
    have hp := (flipTriangleRepr_p_of_mem T hb).trans (by rw [hl₁, hr₁])
    have hl := (flipTriangleRepr_l_of_mem T hb).trans (by rw [hl₂, hr₂])
    have hr := (flipTriangleRepr_r_of_mem T hb).trans (by rw [hl₂, hr₂]); have hbu := hunit b
    exact ⟨hbd.1, hbd.2.1, hbd.2.2, ⟨by linarith, by linarith⟩, by linarith, by linarith,
      by linarith⟩
  ext u v; rw [TriangleRepr.toOrder_adj, reverseAutonomous_adj]
  by_cases hu : u ∈ B <;> by_cases hv : v ∈ B
  · simp only [hu, hv, and_self, not_true_eq_false, false_and, or_false, true_and, hPadj]
    rw [flipTriangleRepr_p_of_mem T hu, flipTriangleRepr_p_of_mem T hv,
      flipTriangleRepr_r_of_mem T hu, flipTriangleRepr_l_of_mem T hv]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  · simp only [hu, hv, and_false, not_false_eq_true, false_and, true_and, false_or, hPadj]
    rw [flipTriangleRepr_p_of_notMem T hv, flipTriangleRepr_l_of_notMem T hv]
    obtain ⟨hu1, hu2, hu3, hu1', hu2', hu3', huu'⟩ := hb_in u hu
    rcases not_mem_trapezoidBoxSet_trichotomy hT hP hA hAne hv with hL | hR | hX
    · exact iff_of_false (fun h ↦ by linarith [h.1, hL.1, hu1'.1])
        (fun h ↦ by linarith [h.1, hL.1, hu1.1])
    · exact iff_of_true ⟨hu1'.2.trans_lt hR.1, hu3'.trans_lt hR.2⟩
        ⟨hu1.2.trans_lt hR.1, hu3.trans_lt hR.2⟩
    · exact iff_of_false (fun h ↦ (hX hu1' hu2' hu3' huu').2 h)
        (fun h ↦ (hX hu1 hu2 hu3 (hunit u)).2 h)
  · simp only [hu, hv, false_and, not_false_eq_true, true_and, false_or, hPadj]
    rw [flipTriangleRepr_p_of_notMem T hu, flipTriangleRepr_r_of_notMem T hu]
    obtain ⟨hv1, hv2, hv3, hv1', hv2', hv3', hvu'⟩ := hb_in v hv
    rcases not_mem_trapezoidBoxSet_trichotomy hT hP hA hAne hu with hL | hR | hX
    · exact iff_of_true ⟨hL.1.trans_le hv1'.1, hL.2.trans_le hv2'⟩
        ⟨hL.1.trans_le hv1.1, hL.2.trans_le hv2⟩
    · exact iff_of_false (fun h ↦ by linarith [h.1, hR.1, hv1'.2])
        (fun h ↦ by linarith [h.1, hR.1, hv1.2])
    · exact iff_of_false (fun h ↦ (hX hv1' hv2' hv3' hvu').1 h)
        (fun h ↦ (hX hv1 hv2 hv3 (hunit v)).1 h)
  · simp only [hu, hv, and_self, not_false_eq_true, false_and, true_and, false_or, hPadj]
    rw [flipTriangleRepr_p_of_notMem T hu, flipTriangleRepr_p_of_notMem T hv,
      flipTriangleRepr_r_of_notMem T hu, flipTriangleRepr_l_of_notMem T hv]

/-- **Lemma 27 (`lemma:6`, Part 2)**: reversing `B = trapezoidBoxSet T (nonIsolatedSet P A)` in
`P` yields a linear-semiorder. -/
theorem isLinearSemiorder_reverseAutonomous_trapezoidBoxSet (hT : T.IsUnitInjective)
    (hP : T.toOrder = P) (hA : IsAutonomous P A) (hAne : (nonIsolatedSet P A).Nonempty) :
    IsLinearSemiorder (reverseAutonomous P (trapezoidBoxSet T (nonIsolatedSet P A))) :=
  isLinearSemiorder_of_isUnitInjective (isUnitInjective_flipTriangleRepr hT hP hA hAne)
    (flipTriangleRepr_toOrder hT hP hA hAne)

/-- **Lemma 28 (`lemma:7`)**: every element of `B \ nonIsolatedSet P A` is incomparable in `P` to
every element of `nonIsolatedSet P A`. -/
theorem incomparable_sdiff_nonIsolatedSet (hP : T.toOrder = P) (hA : IsAutonomous P A)
    (hAne : (nonIsolatedSet P A).Nonempty) {a a' : V}
    (ha : a ∈ trapezoidBoxSet T (nonIsolatedSet P A) \ nonIsolatedSet P A)
    (ha' : a' ∈ nonIsolatedSet P A) : AreIncomparable P a a' := by
  let S := nonIsolatedSet P A; have hS := hA.isAutonomous_nonIsolatedSet hAne
  have hPadj : ∀ x y : V, P.Adj x y ↔ T.p x < T.p y ∧ T.base.r x < T.base.l y := fun x y ↦
    hP ▸ TriangleRepr.toOrder_adj T x y
  have hab := ((insideTrapezoid_iff_bounds T S a).mp ((mem_trapezoidBoxSet_iff T S a).mp ha.1)).1
  refine areIncomparable_iff.mpr ⟨fun heq ↦ ha.2 (heq ▸ ha'), fun hadj ↦ ?_, fun hadj ↦ ?_⟩
  · obtain ⟨a₁, ha₁S, ha₁eq⟩ := exists_mem_trapezoidL1_eq T hAne
    linarith [((hPadj a a₁).mp ((hS.adj_left_iff ha.2 ha' ha₁S).mp hadj)).1]
  · obtain ⟨b₁, hb₁S, hb₁eq⟩ := exists_mem_trapezoidR1_eq T hAne
    linarith [((hPadj b₁ a).mp ((hS.adj_right_iff ha.2 ha' hb₁S).mp hadj)).1]

/-- **Lemma 29 (`lemma:8`, Part 1)**: if `A₁ = B \ A*` is nonempty, then `A₁` is autonomous in
`reverseAutonomous P B`. -/
theorem isAutonomous_sdiff_reverseAutonomous (hT : T.IsUnitInjective) (hP : T.toOrder = P)
    (hA : IsAutonomous P A) (hAne : (nonIsolatedSet P A).Nonempty)
    (hA₁ne : (trapezoidBoxSet T (nonIsolatedSet P A) \ nonIsolatedSet P A).Nonempty) :
    IsAutonomous (reverseAutonomous P (trapezoidBoxSet T (nonIsolatedSet P A)))
      (trapezoidBoxSet T (nonIsolatedSet P A) \ nonIsolatedSet P A) := by
  let S := nonIsolatedSet P A; let B := trapezoidBoxSet T S
  have hB₁ := (isAutonomous_trapezoidBoxSet hT hP hA hAne).isAutonomous_reverseAutonomous
  refine isAutonomous_iff.mpr ⟨hA₁ne, fun v hv a₁ a₂ ha₁ ha₂ ↦ ?_⟩
  by_cases hvB : v ∈ B
  · have hvS : v ∈ S := by_contra fun h ↦ hv ⟨hvB, h⟩
    have hinc : ∀ a ∈ B \ S, ¬ (reverseAutonomous P B).Adj v a ∧
        ¬ (reverseAutonomous P B).Adj a v := fun a ha ↦ by
      have h := areIncomparable_iff.mp (incomparable_sdiff_nonIsolatedSet hP hA hAne ha hvS)
      simp [reverseAutonomous_adj, hvB, ha.1, h.2.1, h.2.2]
    exact ⟨iff_of_false (hinc a₁ ha₁).1 (hinc a₂ ha₂).1,
      iff_of_false (hinc a₁ ha₁).2 (hinc a₂ ha₂).2⟩
  · exact ⟨hB₁.adj_left_iff hvB ha₁.1 ha₂.1, hB₁.adj_right_iff hvB ha₁.1 ha₂.1⟩

/-- **Lemma 29 (`lemma:8`, Part 2)**: reversing `A₁ = B \ A*` in `reverseAutonomous P B` yields
`reverseAutonomous P A`. -/
theorem reverseAutonomous_reverseAutonomous_sdiff (hP : T.toOrder = P)
    (hA : IsAutonomous P A) (hAne : (nonIsolatedSet P A).Nonempty) :
    reverseAutonomous (reverseAutonomous P (trapezoidBoxSet T (nonIsolatedSet P A)))
      (trapezoidBoxSet T (nonIsolatedSet P A) \ nonIsolatedSet P A) = reverseAutonomous P A := by
  rw [← reverseAutonomous_nonIsolatedSet P A]
  let S := nonIsolatedSet P A; let B := trapezoidBoxSet T S
  change reverseAutonomous (reverseAutonomous P B) (B \ S) = reverseAutonomous P S
  have hSB : S ⊆ B := subset_trapezoidBoxSet T S
  ext u v; simp only [reverseAutonomous_adj]
  by_cases huB : u ∈ B <;> by_cases hvB : v ∈ B
  · by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
    · simp [huB, hvB, huS, hvS]
    · have h := areIncomparable_iff.mp (incomparable_sdiff_nonIsolatedSet hP hA hAne ⟨hvB, hvS⟩ huS)
      simp [huB, hvB, huS, hvS, h.2.1, h.2.2]
    · have h := areIncomparable_iff.mp (incomparable_sdiff_nonIsolatedSet hP hA hAne ⟨huB, huS⟩ hvS)
      simp [huB, hvB, huS, hvS, h.2.1, h.2.2]
    · simp [huB, hvB, huS, hvS]
  all_goals
    have hnotB : ¬ (u ∈ B ∧ v ∈ B) := by tauto
    have hnotS : ¬ (u ∈ S ∧ v ∈ S) := fun h ↦ hnotB ⟨hSB h.1, hSB h.2⟩
    have hnotA₁ : ¬ (u ∈ B \ S ∧ v ∈ B \ S) := fun h ↦ hnotB ⟨h.1.1, h.2.1⟩
    simp only [← and_assoc, hnotB, hnotS, hnotA₁, false_and, not_false_eq_true, true_and, false_or]

/-- **Lemma 30 (`lemma:9`)**: repeating the trapezoid-box and non-isolated-core construction once
yields a strict subset `A₂* ⊂ A*`. -/
theorem nonIsolatedSet_iter_ssubset (hT : T.IsUnitInjective) (hP : T.toOrder = P)
    (hA : IsAutonomous P A) (hAne : (nonIsolatedSet P A).Nonempty)
    (hA₁sne : (nonIsolatedSet (reverseAutonomous P (trapezoidBoxSet T (nonIsolatedSet P A)))
      (trapezoidBoxSet T (nonIsolatedSet P A) \ nonIsolatedSet P A)).Nonempty) :
    let A_s := nonIsolatedSet P A; let B := trapezoidBoxSet T A_s
    let P₁ := reverseAutonomous P B; let T' := flipTriangleRepr T B
    let A₁s := nonIsolatedSet P₁ (B \ A_s); let B₁ := trapezoidBoxSet T' A₁s
    nonIsolatedSet (reverseAutonomous P₁ B₁) (B₁ \ A₁s) ⊂ A_s := by
  let A_s := nonIsolatedSet P A; let B := trapezoidBoxSet T A_s; let P₁ := reverseAutonomous P B
  let T' := flipTriangleRepr T B; let A₁s := nonIsolatedSet P₁ (B \ A_s)
  let B₁ := trapezoidBoxSet T' A₁s; let P₂ := reverseAutonomous P₁ B₁
  have hT' := isUnitInjective_flipTriangleRepr hT hP hA hAne
  have hl₁B := trapezoidL1_trapezoidBoxSet T hAne; have hr₁B := trapezoidR1_trapezoidBoxSet T hAne
  have hB₁_sub : B₁ ⊆ B := fun v hvB₁ ↦ by
    have hmem_T' : ∀ a ∈ A₁s, trapezoidL1 T A_s ≤ T'.p a ∧ T'.p a ≤ trapezoidR1 T A_s :=
      fun a ha ↦ by
        have haB := (nonIsolatedSet_subset P₁ (B \ A_s) ha).1
        have hbd := ((insideTrapezoid_iff_bounds T A_s a).mp
          ((mem_trapezoidBoxSet_iff T A_s a).mp haB)).1
        rw [flipTriangleRepr_p_of_mem T haB, hl₁B, hr₁B]; exact ⟨by linarith, by linarith⟩
    have hL₁' := (le_trapezoidL1_iff T' hA₁sne).mpr fun a ha ↦ (hmem_T' a ha).1
    have hR₁' := (trapezoidR1_le_iff T' hA₁sne).mpr fun a ha ↦ (hmem_T' a ha).2
    have hv_bds := ((insideTrapezoid_iff_bounds T' A₁s v).mp
      ((mem_trapezoidBoxSet_iff T' A₁s v).mp hvB₁)).1
    by_contra hvB; have hTp := flipTriangleRepr_p_of_notMem T hvB
    rcases lt_or_gt_p_of_not_mem_trapezoidBoxSet hT hP hA hAne hvB with hlt | hgt <;> linarith
  obtain ⟨a₀, ha₀S, ha₀eq⟩ := exists_mem_trapezoidL1_eq T hAne
  have ha₀_not_B₁ : a₀ ∉ B₁ := fun ha₀B₁ ↦ by
    have hT'a₀ : T'.p a₀ = trapezoidR1 T A_s := by
      rw [flipTriangleRepr_p_of_mem T (subset_trapezoidBoxSet T A_s ha₀S), hl₁B, hr₁B, ha₀eq]
      linarith
    have ha₀_le := ((insideTrapezoid_iff_bounds T' A₁s a₀).mp
      ((mem_trapezoidBoxSet_iff T' A₁s a₀).mp ha₀B₁)).1.2
    obtain ⟨b, hbA₁s, hbeq⟩ := exists_mem_trapezoidR1_eq T' hA₁sne
    have hbB := (nonIsolatedSet_subset P₁ (B \ A_s) hbA₁s).1
    have hb_bd := ((insideTrapezoid_iff_bounds T A_s b).mp
      ((mem_trapezoidBoxSet_iff T A_s b).mp hbB)).1
    have hT'b : T'.p b ≤ trapezoidR1 T A_s := by
      rw [flipTriangleRepr_p_of_mem T hbB, hl₁B, hr₁B]; linarith
    exact (nonIsolatedSet_subset P₁ (B \ A_s) hbA₁s).2
      (hT'.injective (show T'.p b = T'.p a₀ by linarith) ▸ ha₀S)
  have hsub : nonIsolatedSet P₂ (B₁ \ A₁s) ⊆ A_s := fun x hx ↦ by
    obtain ⟨hxA₂, y, hyA₂, hcmp₂⟩ := mem_nonIsolatedSet_iff.mp hx
    have hxB := hB₁_sub hxA₂.1; have hyB := hB₁_sub hyA₂.1
    have hcmp₁ : AreComparable P₁ x y := by
      rw [areComparable_iff] at hcmp₂ ⊢
      simpa only [P₂, reverseAutonomous_adj, hxA₂.1, hyA₂.1, and_self, true_and,
        not_true_eq_false, false_and, or_false] using hcmp₂.symm
    by_contra hxS; have hxA₁ : x ∈ B \ A_s := ⟨hxB, hxS⟩
    have hyS : y ∉ A_s := fun hyS ↦ by
      have hinc := areIncomparable_iff.mp (incomparable_sdiff_nonIsolatedSet hP hA hAne hxA₁ hyS)
      rw [areComparable_iff] at hcmp₁
      simp [P₁, reverseAutonomous_adj, hxB, hyB, hinc.2.1, hinc.2.2] at hcmp₁
    exact hxA₂.2 (mem_nonIsolatedSet_iff.mpr ⟨hxA₁, y, ⟨hyB, hyS⟩, hcmp₁⟩)
  exact ⟨hsub, fun hsup ↦ ha₀_not_B₁ (nonIsolatedSet_subset P₂ (B₁ \ A₁s) (hsup ha₀S)).1⟩

end FlippingAndSeparation

/-! ### 6. Comparability Invariance (`lemma:comparability invariant`, `comparability invariant`) -/

section ComparabilityInvariance
variable {V : Type*}

private lemma isLinearSemiorder_reverseAutonomous_aux [Finite V] :
    ∀ k : ℕ, ∀ {P : Digraph V} {A : Set V}, A.ncard = k → IsLinearSemiorder P →
      IsAutonomous P A → IsLinearSemiorder (reverseAutonomous P A) := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro P A hk hlin hA
    obtain ⟨T, hTwf, hTP⟩ := isLinearSemiorder_iff_exists_triangleRepr.mp hlin
    have hT := hTwf.isUnitInjective
    by_cases hAne : (nonIsolatedSet P A).Nonempty
    · let A_s := nonIsolatedSet P A; let B := trapezoidBoxSet T A_s
      let P₁ := reverseAutonomous P B; let T' := flipTriangleRepr T B
      have hT' := isUnitInjective_flipTriangleRepr hT hTP hA hAne
      have hT'P₁ := flipTriangleRepr_toOrder hT hTP hA hAne
      have hP₁ := isLinearSemiorder_of_isUnitInjective hT' hT'P₁
      by_cases hA₁ne : (B \ A_s).Nonempty
      · have hA₁ := isAutonomous_sdiff_reverseAutonomous hT hTP hA hAne hA₁ne
        have hrev₁ := reverseAutonomous_reverseAutonomous_sdiff hTP hA hAne
        change reverseAutonomous P₁ (B \ A_s) = reverseAutonomous P A at hrev₁
        by_cases hA₁sne : (nonIsolatedSet P₁ (B \ A_s)).Nonempty
        · let A₁s := nonIsolatedSet P₁ (B \ A_s); let B₁ := trapezoidBoxSet T' A₁s
          let P₂ := reverseAutonomous P₁ B₁
          have hP₂ := isLinearSemiorder_reverseAutonomous_trapezoidBoxSet hT' hT'P₁ hA₁ hA₁sne
          by_cases hA₂ne : (B₁ \ A₁s).Nonempty
          · have hA₂ := isAutonomous_sdiff_reverseAutonomous hT' hT'P₁ hA₁ hA₁sne hA₂ne
            have hrev₂ := (reverseAutonomous_reverseAutonomous_sdiff hT'P₁ hA₁ hA₁sne).trans hrev₁
            change reverseAutonomous P₂ (B₁ \ A₁s) = reverseAutonomous P A at hrev₂
            by_cases hA₂sne : (nonIsolatedSet P₂ (B₁ \ A₁s)).Nonempty
            · have hssub := nonIsolatedSet_iter_ssubset hT hTP hA hAne hA₁sne
              change nonIsolatedSet P₂ (B₁ \ A₁s) ⊂ nonIsolatedSet P A at hssub
              have hlt : (nonIsolatedSet P₂ (B₁ \ A₁s)).ncard < k :=
                (Set.ncard_lt_ncard hssub (Set.toFinite _)).trans_le
                  ((Set.ncard_le_ncard (nonIsolatedSet_subset P A) (Set.toFinite _)).trans_eq hk)
              have hres := ih _ hlt rfl hP₂ (hA₂.isAutonomous_nonIsolatedSet hA₂sne)
              rwa [reverseAutonomous_nonIsolatedSet, hrev₂] at hres
            · rw [← hrev₂, reverseAutonomous_eq_self_of_nonIsolatedSet_eq_empty
                (Set.not_nonempty_iff_eq_empty.mp hA₂sne)]; exact hP₂
          · have hBeq : B₁ = A₁s := Set.Subset.antisymm
              (Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp hA₂ne))
              (subset_trapezoidBoxSet T' A₁s)
            rw [← hrev₁, ← reverseAutonomous_nonIsolatedSet P₁ (B \ A_s)]
            exact (show nonIsolatedSet P₁ (B \ A_s) = B₁ from hBeq.symm) ▸ hP₂
        · rw [← hrev₁, reverseAutonomous_eq_self_of_nonIsolatedSet_eq_empty
            (Set.not_nonempty_iff_eq_empty.mp hA₁sne)]; exact hP₁
      · have hBeq : B = A_s := Set.Subset.antisymm
          (Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp hA₁ne))
          (subset_trapezoidBoxSet T A_s)
        rw [← reverseAutonomous_nonIsolatedSet P A]
        exact (show nonIsolatedSet P A = B from hBeq.symm) ▸ hP₁
    · rw [reverseAutonomous_eq_self_of_nonIsolatedSet_eq_empty
        (Set.not_nonempty_iff_eq_empty.mp hAne)]; exact hlin

/-- **Lemma 22 (`lemma:comparability invariant`)**: reversing an autonomous set `A` of a finite
linear-semiorder `P` yields a linear-semiorder `reverseAutonomous P A`. -/
theorem isLinearSemiorder_reverseAutonomous [Finite V] {P : Digraph V} {A : Set V}
    (hlin : IsLinearSemiorder P) (hA : IsAutonomous P A) :
    IsLinearSemiorder (reverseAutonomous P A) :=
  isLinearSemiorder_reverseAutonomous_aux A.ncard rfl hlin hA

/-- Reversal reachability preserves being a finite linear-semiorder. -/
theorem ReversalReachable.isLinearSemiorder [Finite V] {P P' : Digraph V}
    (hreach : ReversalReachable P P') (hlin : IsLinearSemiorder P) :
    IsLinearSemiorder P' := by
  rw [reversalReachable_iff] at hreach
  induction hreach with
  | refl => exact hlin
  | @tail _ _ _ hstep ih =>
    rcases hstep with ⟨A, hA, rfl⟩; exact isLinearSemiorder_reverseAutonomous ih hA

/-- **Theorem 19 (`comparability invariant`)**: being a linear-semiorder is a comparability
invariant on finite strict partial orders. -/
theorem isLinearSemiorder_iff_of_comparabilityGraph_eq [Finite V] {P P' : Digraph V}
    (hP : IsStrictPartialOrder P) (hP' : IsStrictPartialOrder P')
    (hcomp : comparabilityGraph P = comparabilityGraph P') :
    IsLinearSemiorder P ↔ IsLinearSemiorder P' := by
  have hreach := (comparabilityGraph_eq_iff_reversalReachable hP hP').mp hcomp
  exact ⟨fun h ↦ hreach.isLinearSemiorder h, fun h ↦ hreach.symm.isLinearSemiorder h⟩

/-- Nontrivial witness for Theorem 19 and Lemma 22: `chevronOrder.reverse` is a linear-semiorder
on `Fin 6` that is not a semiorder and differs from `chevronOrder`. -/
theorem exists_comparability_equivalent_linearSemiorder_not_isSemiorder :
    ∃ P P' : Digraph (Fin 6), P ≠ P' ∧ IsStrictPartialOrder P ∧ IsStrictPartialOrder P' ∧
      comparabilityGraph P = comparabilityGraph P' ∧
      IsLinearSemiorder P ∧ IsLinearSemiorder P' ∧ ¬ IsSemiorder P' := by
  refine ⟨chevronOrder, chevronOrder.reverse, ?_,
    isLinearSemiorder_chevronOrder.isStrictPartialOrder,
    isLinearSemiorder_chevronOrder.isStrictPartialOrder.reverse,
    (comparabilityGraph_reverse chevronOrder).symm, isLinearSemiorder_chevronOrder, ?_, ?_⟩
  · intro heq; have h01 : chevronOrder.Adj 0 1 := by simp
    have h10 : chevronOrder.Adj 1 0 := heq ▸ h01; simp at h10
  · rw [← reverseAutonomous_univ]
    exact isLinearSemiorder_reverseAutonomous isLinearSemiorder_chevronOrder
      (isAutonomous_univ chevronOrder)
  · intro hsemi
    have h22 : IsTwoPlusTwo chevronOrder.reverse 3 1 5 4 := by
      rw [isTwoPlusTwo_iff, areComparable_iff, areComparable_iff]; simp [chevronOrder_adj]
    exact hsemi.not_isTwoPlusTwo 3 1 5 4 h22

end ComparabilityInvariance

end Papers.arxiv_1907_07845
