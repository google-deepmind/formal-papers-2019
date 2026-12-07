module

public import Papers.arxiv_1903_04287.OrderThreeOutliers
public import Papers.arxiv_1903_04287.OrderThreeProjectiveLine

import Mathlib.Tactic.LinearCombination

/-!
# Submodule Containment, Subset Exclusivity, and Parallelism in `²T₃(q)`

This module formalizes the submodule-containment criterion between outlier-avoiding non-free
cyclic submodules and unimodular free cyclic submodules of `²T₃(q)`, the bijection and
exclusivity bridge between the `(q + 1)(q² + q)` affine and projective-line subsets, the
disjoint-containment characterization within a fixed subset, and the worked containment
example on the first subset family from Section 4 (lines 938–1034) of Edyta Bartnicka and Metod
Saniga, *Affine and Projective Planes Linked with Projective Lines over Certain Rings of Lower
Triangular Matrices* (`arXiv:1903.04287v2`), under standard Lean axioms.

## Main declarations
* **Canonical and general submodule containment**:
  `orderThreeCanonicalAffine_le_iff`, `existsUnique_isOrderThreeCanonicalAffinePair_of_lowerRight2`,
  `isOrderThreeOutlierAvoidingNonFree_cyclicSubmodule_iff`,
  `existsUnique_isOrderThreeCanonicalAffinePair`,
  `not_forall_orderThreeOutlierAvoiding_le_iff_zmodTwo`,
  `orderThreeOutlierAvoiding_le_canonical_iff_exists_unit`,
  `orderThreeOutlierAvoiding_le_canonical_iff_exists_unit_of_avoiding`.
* **Subset index equivalence and exclusivity bridge**: `orderThreeSubsetIndexEquiv`,
  `exists_mem_orderThreeProjLineSubsetFamily_and_exclusive`,
  `exists_mem_orderThreeProjLineSubsetFamily_of_isFreeCyclicSubmodule`.
* **Disjoint containment in a fixed subset**:
  `not_exists_orderThreeCanonicalAffine_le_and_le_iff`,
  `not_exists_orderThreeOutlierAvoiding_le_and_le_iff`.
* **First-subset containment classification**:
  `isOrderThreeOutlierAvoidingNonFree_and_le_firstSubset1_inl_iff`,
  `isOrderThreeOutlierAvoidingNonFree_and_le_firstSubset1_inr_iff`.

## Source correspondence
* `arXiv:1903.04287`:  (938–979),
  (981–1005),  (1007–1034).

## Formalization Notes
*  (lines 939–955): The statement writes `(P, R)` with arbitrary entries
  `(0, p₂₁, p₂₂, p₃₁, p₃₂, p₃₃)` and `(0, r₂₁, r₂₂, r₃₁, r₃₂, r₃₃)` generating an
  outlier-avoiding non-free cyclic submodule without explicitly restricting `(P, R)` to the
  normalized lower-right `2 × 2` blocks of . Over `𝔽₂`, `P = mkLower3 0 0 1 0 1 1`,
  `R = 0`, `X = 1`, `Y = 0` satisfy `T_3(2)(P, R) ≤ T_3(2)(X, Y)` with `(X, Y)` canonical, yet
  `x₃₂ = 0 ≠ 1 = p₃₂` (`not_forall_orderThreeOutlierAvoiding_le_iff_zmodTwo`). Repaired on
  normalized pairs (`orderThreeCanonicalAffine_le_iff`) and unnormalized pairs
  (`orderThreeOutlierAvoiding_le_canonical_iff_exists_unit`).
-/
public section
namespace Papers.arxiv_1903_04287
open Matrix
local notation "OrderThreeSub " F =>
  Submodule (OrderThreeRing F) (OrderThreeRing F × OrderThreeRing F)
local notation "OrderThreeProj " F => LowerTriangularProjectiveLine 3 F

/-! ### 1. Canonical and unnormalized containment characterizations -/
section ContainmentProposition
variable {F : Type*} [Field F]
/-- **Canonical containment characterization.** Over any field `F`, if `(P, R)` satisfies
`IsOrderThreeCanonicalAffinePair P R` and `(X, Y)` satisfies
`IsOrderThreeCanonicalUnimodularPair X Y`, then `cyclicSubmodule P R ≤ cyclicSubmodule X Y` holds
if and only if their lower-right `2 × 2` blocks agree and the linear column-`1` incidence equations
are satisfied. -/
theorem orderThreeCanonicalAffine_le_iff {P R X Y : OrderThreeRing F}
    (hPR : IsOrderThreeCanonicalAffinePair P R) (hXY : IsOrderThreeCanonicalUnimodularPair X Y) :
    cyclicSubmodule P R ≤ cyclicSubmodule X Y ↔
      (X.1 1 1 = P.1 1 1 ∧ X.1 2 1 = P.1 2 1 ∧ X.1 2 2 = P.1 2 2 ∧
        Y.1 1 1 = R.1 1 1 ∧ Y.1 2 1 = R.1 2 1 ∧ Y.1 2 2 = R.1 2 2) ∧
      (Y.1 0 0 = 1 ∧ Y.1 1 0 = 0 ∧ Y.1 2 0 = 0 →
        X.1 1 0 = P.1 1 0 - R.1 1 0 * X.1 0 0 ∧ X.1 2 0 = P.1 2 0 - R.1 2 0 * X.1 0 0) ∧
      (X.1 0 0 = 1 ∧ X.1 1 0 = 0 ∧ X.1 2 0 = 0 →
        Y.1 1 0 = R.1 1 0 - P.1 1 0 * Y.1 0 0 ∧ Y.1 2 0 = R.1 2 0 - P.1 2 0 * Y.1 0 0) :=
  orderThreeCanonical_le_iff hXY (isOrderThreeCanonicalAffinePair_iff.mp hPR)
private lemma canonicalUnimodularPair_unimodular {X Y : OrderThreeRing F}
    (hXY : IsOrderThreeCanonicalUnimodularPair X Y) : IsUnimodularPair X Y := by
  rcases isOrderThreeCanonicalUnimodularPair_iff.mp hXY with
      ⟨_, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl⟩ |
      ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, rfl, rfl⟩ |
      ⟨_, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl⟩ <;>
    (rw [isUnimodularPair_iff]; intro i; fin_cases i <;> simp [← mkLower3_one])
private lemma canonicalUnimodularPair_col0_split {X Y : OrderThreeRing F}
    (hXY : IsOrderThreeCanonicalUnimodularPair X Y) :
    (Y.1 1 1 = 0 ∧ ((X.1 0 0 = 1 ∧ X.1 1 0 = 0 ∧ X.1 2 0 = 0) ∨
      (X.1 0 0 = 0 ∧ Y.1 0 0 = 1 ∧ Y.1 1 0 = 0 ∧ Y.1 2 0 = 0))) ∨
    (Y.1 1 1 = 1 ∧ ((Y.1 0 0 = 1 ∧ Y.1 1 0 = 0 ∧ Y.1 2 0 = 0) ∨
      (Y.1 0 0 = 0 ∧ X.1 0 0 = 1 ∧ X.1 1 0 = 0 ∧ X.1 2 0 = 0))) := by
  rcases isOrderThreeCanonicalUnimodularPair_iff.mp hXY with
      ⟨_, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl⟩ |
      ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, rfl, rfl⟩ |
      ⟨_, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl⟩ <;> simp [← mkLower3_one]
private lemma canonicalUnimodularPair_col0_or {X Y : OrderThreeRing F}
    (hXY : IsOrderThreeCanonicalUnimodularPair X Y) :
    (X.1 0 0 = 1 ∧ X.1 1 0 = 0 ∧ X.1 2 0 = 0) ∨ (Y.1 0 0 = 1 ∧ Y.1 1 0 = 0 ∧ Y.1 2 0 = 0) := by
  rcases canonicalUnimodularPair_col0_split hXY with ⟨-, h | ⟨-, h⟩⟩ | ⟨-, h | ⟨-, h⟩⟩ <;>
    first | exact Or.inl h | exact Or.inr h
private lemma isOrderThreeCanonicalAffinePair_of_lowerRight2_eq {P R X Y : OrderThreeRing F}
    (hP0 : P.1 0 0 = 0) (hR0 : R.1 0 0 = 0) (hXY : IsOrderThreeCanonicalUnimodularPair X Y)
    (hPX : lowerRight2RingHom F P = lowerRight2RingHom F X)
    (hRY : lowerRight2RingHom F R = lowerRight2RingHom F Y) :
    IsOrderThreeCanonicalAffinePair P R := by
  rw [lowerRight2RingHom_def, lowerRight2RingHom_def, mkLower2_inj] at hPX hRY
  have hP : P = mkLower3 0 (P.1 1 0) (X.1 1 1) (P.1 2 0) (X.1 2 1) (X.1 2 2) := by
    conv_lhs => rw [eq_mkLower3 P, hP0, hPX.1, hPX.2.1, hPX.2.2]
  have hR : R = mkLower3 0 (R.1 1 0) (Y.1 1 1) (R.1 2 0) (Y.1 2 1) (Y.1 2 2) := by
    conv_lhs => rw [eq_mkLower3 R, hR0, hRY.1, hRY.2.1, hRY.2.2]
  rw [isOrderThreeCanonicalAffinePair_iff]
  rcases isOrderThreeCanonicalUnimodularPair_iff.mp hXY with
      ⟨_, _, _, y₃₂, y₃₃, rfl, rfl⟩ | ⟨_, _, y₃₂, y₃₃, rfl, rfl⟩ |
      ⟨_, _, _, y₃₂, rfl, rfl⟩ | ⟨_, _, y₃₂, rfl, rfl⟩ |
      ⟨k, _, _, _, x₃₂, x₃₃, rfl, rfl⟩ | ⟨k, x₃₂, x₃₃, _, _, rfl, rfl⟩ |
      ⟨k, _, _, _, x₃₂, rfl, rfl⟩ | ⟨k, x₃₂, _, _, rfl, rfl⟩
  · exact Or.inl ⟨_, _, _, _, y₃₂, y₃₃, by simpa [← mkLower3_one] using hP, by simpa using hR⟩
  · exact Or.inl ⟨_, _, _, _, y₃₂, y₃₃, by simpa using hP, by simpa using hR⟩
  · exact Or.inr (Or.inl ⟨_, _, _, _, y₃₂, by simpa using hP, by simpa using hR⟩)
  · exact Or.inr (Or.inl ⟨_, _, _, _, y₃₂, by simpa using hP, by simpa using hR⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨k, _, _, x₃₂, x₃₃, _, _,
      by simpa using hP, by simpa [← mkLower3_one] using hR⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨k, _, _, x₃₂, x₃₃, _, _, by simpa using hP, by simpa using hR⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨k, _, _, x₃₂, _, _, by simpa using hP, by simpa using hR⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨k, _, _, x₃₂, _, _, by simpa using hP, by simpa using hR⟩))
private lemma canonicalAffinePair_zero_and_unimodular {P R : OrderThreeRing F}
    (hPR : IsOrderThreeCanonicalAffinePair P R) :
    P.1 0 0 = 0 ∧ R.1 0 0 = 0 ∧
      IsUnimodularPair (lowerRight2RingHom F P) (lowerRight2RingHom F R) := by
  rcases isOrderThreeCanonicalAffinePair_iff.mp hPR with
      ⟨_, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, rfl, rfl⟩ |
      ⟨_, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, rfl, rfl⟩ <;>
    refine ⟨rfl, rfl, ?_⟩ <;>
    (rw [lowerRight2RingHom_mkLower3, lowerRight2RingHom_mkLower3, isUnimodularPair_iff,
      Fin.forall_fin_two]; simp)
private lemma eq_embedLowerRight2_mul_of_cyclicSubmodule_eq {P R P' R' : OrderThreeRing F}
    (hP'0 : P'.1 0 0 = 0) (hR'0 : R'.1 0 0 = 0)
    (hunim' : IsUnimodularPair (lowerRight2RingHom F P') (lowerRight2RingHom F R'))
    (heq : cyclicSubmodule P R = cyclicSubmodule P' R') :
    ∃ u : (TernionRing F)ˣ, P = embedLowerRight2 u.1 * P' ∧ R = embedLowerRight2 u.1 * R' := by
  obtain ⟨A, hAP', hAR'⟩ := cyclicSubmodule_le_iff.mp heq.le
  obtain ⟨B, hBP, hBR⟩ := cyclicSubmodule_le_iff.mp heq.symm.le
  have h2eq : cyclicSubmodule (lowerRight2RingHom F P) (lowerRight2RingHom F R) =
      cyclicSubmodule (lowerRight2RingHom F P') (lowerRight2RingHom F R') :=
    le_antisymm (cyclicSubmodule_le_iff.mpr ⟨lowerRight2RingHom F A,
      by rw [← map_mul, hAP'], by rw [← map_mul, hAR']⟩)
      (cyclicSubmodule_le_iff.mpr ⟨lowerRight2RingHom F B,
        by rw [← map_mul, hBP], by rw [← map_mul, hBR]⟩)
  obtain ⟨u, huP, huR⟩ := (cyclicSubmodule_eq_iff_of_isUnimodularPair hunim').mp h2eq
  have huA : lowerRight2RingHom F A = u.1 :=
    sub_eq_zero.mp (hunim'.eq_zero_of_mul_eq_zero
      (by rw [sub_mul, ← map_mul, hAP', huP, sub_self])
      (by rw [sub_mul, ← map_mul, hAR', huR, sub_self]))
  have hmul {Q : OrderThreeRing F} (hQ0 : Q.1 0 0 = 0) : A * Q = embedLowerRight2 u.1 * Q := by
    have hu00 : A.1 1 1 = u.1.1 0 0 := congrFun (congrFun (congrArg Subtype.val huA) 0) 0
    have hu10 : A.1 2 1 = u.1.1 1 0 := congrFun (congrFun (congrArg Subtype.val huA) 1) 0
    have hu11 : A.1 2 2 = u.1.1 1 1 := congrFun (congrFun (congrArg Subtype.val huA) 1) 1
    conv_lhs => rw [eq_mkLower3 A, eq_mkLower3 Q, hQ0]
    conv_rhs => rw [eq_mkLower2 u.1, embedLowerRight2_mkLower2, eq_mkLower3 Q, hQ0]
    simp [hu00, hu10, hu11]
  exact ⟨u, hAP'.symm.trans (hmul hP'0), hAR'.symm.trans (hmul hR'0)⟩
/-- **Unique canonical affine representative from lower-right unimodularity.** Over any field `F`,
every pair `(P, R)` with `P.1 0 0 = 0`, `R.1 0 0 = 0`, and
`IsUnimodularPair (lowerRight2RingHom F P) (lowerRight2RingHom F R)` generates the same cyclic
submodule as a unique canonical affine pair `(P', R')`. -/
theorem existsUnique_isOrderThreeCanonicalAffinePair_of_lowerRight2 {P R : OrderThreeRing F}
    (hP0 : P.1 0 0 = 0) (hR0 : R.1 0 0 = 0)
    (hunim : IsUnimodularPair (lowerRight2RingHom F P) (lowerRight2RingHom F R)) :
    ∃! PR : OrderThreeRing F × OrderThreeRing F,
      IsOrderThreeCanonicalAffinePair PR.1 PR.2 ∧
        cyclicSubmodule P R = cyclicSubmodule PR.1 PR.2 := by
  let P₁ : OrderThreeRing F := embedLowerRight2 (lowerRight2RingHom F P)
  let R₁ : OrderThreeRing F := embedLowerRight2 (lowerRight2RingHom F R)
  have hPR₁ : IsUnimodularPair P₁ R₁ := by
    rw [isUnimodularPair_iff]; intro i; fin_cases i
    · exact Or.inl (by simp [P₁, embedLowerRight2_def])
    · simpa [P₁, R₁, embedLowerRight2_def] using hunim 0
    · simpa [P₁, R₁, embedLowerRight2_def] using hunim 1
  obtain ⟨⟨X₀, Y₀⟩, ⟨hcan₀, hQ₀⟩, -⟩ :=
    existsUnique_orderThreeCanonicalUnimodularPair (LowerTriangularProjectiveLine.mkPoint hPR₁)
  rw [LowerTriangularProjectiveLine.coe_mkPoint] at hQ₀
  obtain ⟨U, hUX, hUY⟩ := (cyclicSubmodule_eq_iff_of_isUnimodularPair hPR₁).mp hQ₀.symm
  let v : (TernionRing F)ˣ := Units.map (lowerRight2RingHom F).toMonoidHom U
  have hvX : lowerRight2RingHom F X₀ = v.1 * lowerRight2RingHom F P := by
    simpa [P₁, v] using congrArg (lowerRight2RingHom F) hUX
  have hvY : lowerRight2RingHom F Y₀ = v.1 * lowerRight2RingHom F R := by
    simpa [R₁, v] using congrArg (lowerRight2RingHom F) hUY
  let P' : OrderThreeRing F := (embedLowerRight2Unit v).1 * P
  let R' : OrderThreeRing F := (embedLowerRight2Unit v).1 * R
  have h0 {Q : OrderThreeRing F} (hQ0 : Q.1 0 0 = 0) :
      ((embedLowerRight2Unit v).1 * Q).1 0 0 = 0 := by
    have h : (embedLowerRight2Unit v).1 * Q = embedLowerRight2 v.1 *
        mkLower3 0 (Q.1 1 0) (Q.1 1 1) (Q.1 2 0) (Q.1 2 1) (Q.1 2 2) := by
      change embedLowerRight2 v.1 * Q = _; conv_lhs => rw [eq_mkLower3 Q, hQ0]
    rw [h, embedLowerRight2_mul_mkLower3_zero]; rfl
  have hcan' : IsOrderThreeCanonicalAffinePair P' R' :=
    isOrderThreeCanonicalAffinePair_of_lowerRight2_eq (h0 hP0) (h0 hR0) hcan₀
      (by simp [P', hvX]) (by simp [R', hvY])
  have hcyc' : cyclicSubmodule P R = cyclicSubmodule P' R' :=
    (cyclicSubmodule_unit_mul (embedLowerRight2Unit v) P R).symm
  refine ⟨(P', R'), ⟨hcan', hcyc'⟩, fun ⟨P'', R''⟩ ⟨hcan'', hcyc''⟩ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := (cyclicSubmodule_eq_iff_of_isOrderThreeCanonicalAffinePair hcan'' hcan').mp
    (hcyc''.symm.trans hcyc')
  exact Prod.ext h1 h2

/-- Generator-level characterization of `IsOrderThreeOutlierAvoidingNonFree (cyclicSubmodule P R)`
over a finite field `F`: any generating pair `(P, R)` of an outlier-avoiding non-free cyclic
submodule has vanishing `(0, 0)` entries and unimodular lower-right `2 × 2` blocks. -/
theorem isOrderThreeOutlierAvoidingNonFree_cyclicSubmodule_iff [Finite F]
    {P R : OrderThreeRing F} :
    IsOrderThreeOutlierAvoidingNonFree (cyclicSubmodule P R) ↔
      P.1 0 0 = 0 ∧ R.1 0 0 = 0 ∧
        IsUnimodularPair (lowerRight2RingHom F P) (lowerRight2RingHom F R) := by
  refine ⟨fun hM ↦ ?_, fun ⟨hP0, hR0, hunim⟩ ↦
    isOrderThreeOutlierAvoidingNonFree_iff_lowerRight2.mpr ⟨P, R, hP0, hR0, hunim, rfl⟩⟩
  obtain ⟨P', R', hP'0, hR'0, hunim', heq⟩ :=
    isOrderThreeOutlierAvoidingNonFree_iff_lowerRight2.mp hM
  obtain ⟨u, huP, huR⟩ := eq_embedLowerRight2_mul_of_cyclicSubmodule_eq hP'0 hR'0 hunim' heq
  have hP0 : P.1 0 0 = 0 := by
    rw [huP]; conv_lhs => rw [eq_mkLower3 P', hP'0, embedLowerRight2_def]; simp
  have hR0 : R.1 0 0 = 0 := by
    rw [huR]; conv_lhs => rw [eq_mkLower3 R', hR'0, embedLowerRight2_def]; simp
  have hPu : lowerRight2RingHom F P = u.1 * lowerRight2RingHom F P' := by
    rw [huP, map_mul, lowerRight2RingHom_embedLowerRight2]
  have hRu : lowerRight2RingHom F R = u.1 * lowerRight2RingHom F R' := by
    rw [huR, map_mul, lowerRight2RingHom_embedLowerRight2]
  exact ⟨hP0, hR0, by rwa [hPu, hRu, IsUnimodularPair.unit_mul_iff]⟩

/-- **Unique canonical affine representative.** Over a finite field `F`, every submodule `M`
satisfying `IsOrderThreeOutlierAvoidingNonFree M` admits a unique pair `(P, R)` satisfying
`IsOrderThreeCanonicalAffinePair P R` and `M = cyclicSubmodule P R`. -/
theorem existsUnique_isOrderThreeCanonicalAffinePair [Finite F] {M : OrderThreeSub F}
    (hM : IsOrderThreeOutlierAvoidingNonFree M) :
    ∃! PR : OrderThreeRing F × OrderThreeRing F,
      IsOrderThreeCanonicalAffinePair PR.1 PR.2 ∧ M = cyclicSubmodule PR.1 PR.2 := by
  obtain ⟨P, R, hP0, hR0, hunim, rfl⟩ := isOrderThreeOutlierAvoidingNonFree_iff_lowerRight2.mp hM
  exact existsUnique_isOrderThreeCanonicalAffinePair_of_lowerRight2 hP0 hR0 hunim

private lemma mul_mkLower3_other_eq {C Q Z : OrderThreeRing F} {u : TernionRing F}
    (hQ0 : Q.1 0 0 = 0) (huZ : lowerRight2RingHom F Q = u * lowerRight2RingHom F Z)
    (hc1 : C.1 1 0 * Z.1 0 0 + u.1 0 0 * Z.1 1 0 = Q.1 1 0)
    (hc2 : C.1 2 0 * Z.1 0 0 + u.1 1 0 * Z.1 1 0 + u.1 1 1 * Z.1 2 0 = Q.1 2 0) :
    mkLower3 0 (C.1 1 0) (u.1 0 0) (C.1 2 0) (u.1 1 0) (u.1 1 1) * Z = Q := by
  rw [lowerRight2RingHom_def, eq_mkLower2 u, lowerRight2RingHom_def, mkLower2_mul,
    mkLower2_inj] at huZ
  conv_lhs => rw [eq_mkLower3 Z]
  conv_rhs => rw [eq_mkLower3 Q]
  rw [mkLower3_mul, mkLower3_inj]
  exact ⟨by simp [hQ0], hc1, huZ.1.symm, hc2, huZ.2.1.symm, huZ.2.2.symm⟩

/-- **General unnormalized containment characterization.** Over any field `F`, for any
`P, R, X, Y : OrderThreeRing F` with `P.1 0 0 = 0`, `R.1 0 0 = 0`,
`IsUnimodularPair (lowerRight2RingHom F P) (lowerRight2RingHom F R)`, and
`IsOrderThreeCanonicalUnimodularPair X Y`, `cyclicSubmodule P R ≤ cyclicSubmodule X Y` holds iff
there exists `u : (TernionRing F)ˣ` relating the lower-right `2 × 2` blocks and column-`1`
entries of `(P, R)` and `(X, Y)`. -/
theorem orderThreeOutlierAvoiding_le_canonical_iff_exists_unit {P R X Y : OrderThreeRing F}
    (hP0 : P.1 0 0 = 0) (hR0 : R.1 0 0 = 0)
    (hbot : IsUnimodularPair (lowerRight2RingHom F P) (lowerRight2RingHom F R))
    (hXY : IsOrderThreeCanonicalUnimodularPair X Y) :
    cyclicSubmodule P R ≤ cyclicSubmodule X Y ↔
      ∃ u : (TernionRing F)ˣ,
        lowerRight2RingHom F P = u.1 * lowerRight2RingHom F X ∧
        lowerRight2RingHom F R = u.1 * lowerRight2RingHom F Y ∧
        (Y.1 0 0 = 1 ∧ Y.1 1 0 = 0 ∧ Y.1 2 0 = 0 →
          u.1.1 0 0 * X.1 1 0 = P.1 1 0 - R.1 1 0 * X.1 0 0 ∧
          u.1.1 1 0 * X.1 1 0 + u.1.1 1 1 * X.1 2 0 = P.1 2 0 - R.1 2 0 * X.1 0 0) ∧
        (X.1 0 0 = 1 ∧ X.1 1 0 = 0 ∧ X.1 2 0 = 0 →
          u.1.1 0 0 * Y.1 1 0 = R.1 1 0 - P.1 1 0 * Y.1 0 0 ∧
          u.1.1 1 0 * Y.1 1 0 + u.1.1 1 1 * Y.1 2 0 = R.1 2 0 - P.1 2 0 * Y.1 0 0) := by
  constructor
  · intro hle
    obtain ⟨⟨P', R'⟩, ⟨hcan', heq⟩, -⟩ :=
      existsUnique_isOrderThreeCanonicalAffinePair_of_lowerRight2 hP0 hR0 hbot
    dsimp only at hcan' heq
    obtain ⟨hP'0, hR'0, hunim'⟩ := canonicalAffinePair_zero_and_unimodular hcan'
    obtain ⟨u, huP, huR⟩ := eq_embedLowerRight2_mul_of_cyclicSubmodule_eq hP'0 hR'0 hunim' heq
    obtain ⟨⟨hb1, hb2, hb3, hb4, hb5, hb6⟩, hcondY, hcondX⟩ :=
      (orderThreeCanonicalAffine_le_iff hcan' hXY).mp (heq ▸ hle)
    have hcol {Q Q' : OrderThreeRing F} (hq : Q = embedLowerRight2 u.1 * Q') (hq'0 : Q'.1 0 0 = 0) :
        Q.1 1 0 = u.1.1 0 0 * Q'.1 1 0 ∧
          Q.1 2 0 = u.1.1 1 0 * Q'.1 1 0 + u.1.1 1 1 * Q'.1 2 0 := by
      have h : Q = embedLowerRight2 u.1 *
          mkLower3 0 (Q'.1 1 0) (Q'.1 1 1) (Q'.1 2 0) (Q'.1 2 1) (Q'.1 2 2) := by
        rw [hq]; conv_lhs => rw [eq_mkLower3 Q', hq'0]
      rw [h, embedLowerRight2_mul_mkLower3_zero]; exact ⟨rfl, rfl⟩
    obtain ⟨hp1, hp2⟩ := hcol huP hP'0; obtain ⟨hr1, hr2⟩ := hcol huR hR'0
    have hXP' : lowerRight2RingHom F X = lowerRight2RingHom F P' := by
      rw [lowerRight2RingHom_def, lowerRight2RingHom_def, mkLower2_inj]; exact ⟨hb1, hb2, hb3⟩
    have hYR' : lowerRight2RingHom F Y = lowerRight2RingHom F R' := by
      rw [lowerRight2RingHom_def, lowerRight2RingHom_def, mkLower2_inj]; exact ⟨hb4, hb5, hb6⟩
    refine ⟨u, by rw [huP, map_mul, lowerRight2RingHom_embedLowerRight2, hXP'],
      by rw [huR, map_mul, lowerRight2RingHom_embedLowerRight2, hYR'], fun hY ↦ ?_, fun hX ↦ ?_⟩
    · obtain ⟨hx1, hx2⟩ := hcondY hY
      exact ⟨by linear_combination u.1.1 0 0 * hx1 - hp1 + X.1 0 0 * hr1,
        by linear_combination u.1.1 1 0 * hx1 + u.1.1 1 1 * hx2 - hp2 + X.1 0 0 * hr2⟩
    · obtain ⟨hy1, hy2⟩ := hcondX hX
      exact ⟨by linear_combination u.1.1 0 0 * hy1 - hr1 + Y.1 0 0 * hp1,
        by linear_combination u.1.1 1 0 * hy1 + u.1.1 1 1 * hy2 - hr2 + Y.1 0 0 * hp2⟩
  · rintro ⟨u, huP, huR, hcondY, hcondX⟩
    rw [cyclicSubmodule_le_iff]
    rcases canonicalUnimodularPair_col0_or hXY with hX | hY
    · obtain ⟨hy1, hy2⟩ := hcondX hX
      exact ⟨_, mul_mkLower3_other_eq (C := P) hP0 huP
        (by linear_combination P.1 1 0 * hX.1 + u.1.1 0 0 * hX.2.1)
        (by linear_combination P.1 2 0 * hX.1 + u.1.1 1 0 * hX.2.1 + u.1.1 1 1 * hX.2.2),
        mul_mkLower3_other_eq hR0 huR (by linear_combination hy1) (by linear_combination hy2)⟩
    · obtain ⟨hx1, hx2⟩ := hcondY hY
      exact ⟨_, mul_mkLower3_other_eq hP0 huP (by linear_combination hx1)
        (by linear_combination hx2),
        mul_mkLower3_other_eq (C := R) hR0 huR
          (by linear_combination R.1 1 0 * hY.1 + u.1.1 0 0 * hY.2.1)
          (by linear_combination R.1 2 0 * hY.1 + u.1.1 1 0 * hY.2.1 + u.1.1 1 1 * hY.2.2)⟩

/-- Finite-field wrapper of `orderThreeOutlierAvoiding_le_canonical_iff_exists_unit` accepting
`IsOrderThreeOutlierAvoidingNonFree (cyclicSubmodule P R)` directly. -/
theorem orderThreeOutlierAvoiding_le_canonical_iff_exists_unit_of_avoiding [Finite F]
    {P R X Y : OrderThreeRing F}
    (hPR : IsOrderThreeOutlierAvoidingNonFree (cyclicSubmodule P R))
    (hXY : IsOrderThreeCanonicalUnimodularPair X Y) :
    cyclicSubmodule P R ≤ cyclicSubmodule X Y ↔
      ∃ u : (TernionRing F)ˣ,
        lowerRight2RingHom F P = u.1 * lowerRight2RingHom F X ∧
        lowerRight2RingHom F R = u.1 * lowerRight2RingHom F Y ∧
        (Y.1 0 0 = 1 ∧ Y.1 1 0 = 0 ∧ Y.1 2 0 = 0 →
          u.1.1 0 0 * X.1 1 0 = P.1 1 0 - R.1 1 0 * X.1 0 0 ∧
          u.1.1 1 0 * X.1 1 0 + u.1.1 1 1 * X.1 2 0 = P.1 2 0 - R.1 2 0 * X.1 0 0) ∧
        (X.1 0 0 = 1 ∧ X.1 1 0 = 0 ∧ X.1 2 0 = 0 →
          u.1.1 0 0 * Y.1 1 0 = R.1 1 0 - P.1 1 0 * Y.1 0 0 ∧
          u.1.1 1 0 * Y.1 1 0 + u.1.1 1 1 * Y.1 2 0 = R.1 2 0 - P.1 2 0 * Y.1 0 0) := by
  obtain ⟨hP0, hR0, hbot⟩ := isOrderThreeOutlierAvoidingNonFree_cyclicSubmodule_iff.mp hPR
  exact orderThreeOutlierAvoiding_le_canonical_iff_exists_unit hP0 hR0 hbot hXY
end ContainmentProposition

/-- **Counterexample over `𝔽₂` to unnormalized containment equations.** Over `ZMod 2`,
`P = mkLower3 0 0 1 0 1 1`, `R = 0`, `X = 1`, `Y = 0` satisfy `P.1 0 0 = 0`, `R.1 0 0 = 0`,
`IsOrderThreeOutlierAvoidingNonFree (cyclicSubmodule P R)`,
`IsOrderThreeCanonicalUnimodularPair X Y`, and `cyclicSubmodule P R ≤ cyclicSubmodule X Y`, yet
`X.1 2 1 = 0 ≠ 1 = P.1 2 1`. -/
theorem not_forall_orderThreeOutlierAvoiding_le_iff_zmodTwo :
    ¬ (∀ (P R X Y : OrderThreeRing (ZMod 2)),
        P.1 0 0 = 0 → R.1 0 0 = 0 →
        IsOrderThreeOutlierAvoidingNonFree (cyclicSubmodule P R) →
        IsOrderThreeCanonicalUnimodularPair X Y →
        (cyclicSubmodule P R ≤ cyclicSubmodule X Y ↔
          (X.1 1 1 = P.1 1 1 ∧ X.1 2 1 = P.1 2 1 ∧ X.1 2 2 = P.1 2 2 ∧
            Y.1 1 1 = R.1 1 1 ∧ Y.1 2 1 = R.1 2 1 ∧ Y.1 2 2 = R.1 2 2) ∧
          (Y.1 0 0 = 1 ∧ Y.1 1 0 = 0 ∧ Y.1 2 0 = 0 →
            X.1 1 0 = P.1 1 0 - R.1 1 0 * X.1 0 0 ∧ X.1 2 0 = P.1 2 0 - R.1 2 0 * X.1 0 0) ∧
          (X.1 0 0 = 1 ∧ X.1 1 0 = 0 ∧ X.1 2 0 = 0 →
            Y.1 1 0 = R.1 1 0 - P.1 1 0 * Y.1 0 0 ∧ Y.1 2 0 = R.1 2 0 - P.1 2 0 * Y.1 0 0))) := by
  intro hall
  let P : OrderThreeRing (ZMod 2) := mkLower3 0 0 1 0 1 1
  have hPR : IsOrderThreeOutlierAvoidingNonFree (cyclicSubmodule P 0) :=
    isOrderThreeOutlierAvoidingNonFree_cyclicSubmodule_iff.mpr
      ⟨rfl, rfl, by rw [isUnimodularPair_iff, Fin.forall_fin_two]; simp [P]⟩
  have hXY : IsOrderThreeCanonicalUnimodularPair (1 : OrderThreeRing (ZMod 2)) 0 :=
    isOrderThreeCanonicalUnimodularPair_iff.mpr (Or.inl ⟨0, 0, 0, 0, 0, rfl, mkLower3_zero.symm⟩)
  have hle : cyclicSubmodule P 0 ≤ cyclicSubmodule 1 0 :=
    cyclicSubmodule_le_iff.mpr ⟨P, mul_one P, mul_zero P⟩
  have hbad : (1 : OrderThreeRing (ZMod 2)).1 2 1 = P.1 2 1 :=
    (((hall P 0 1 0 rfl rfl hPR hXY).mp hle).1).2.1
  simp [P, ← mkLower3_one] at hbad

/-! ### 2. Subset index bijection and exclusivity bridge -/
section SubsetExclusivity
/-- Natural index equivalence matching `orderThreeAffineSubset s` to
`orderThreeProjLineSubsetFamily (orderThreeSubsetIndexEquiv F s)`. -/
@[expose] def orderThreeSubsetIndexEquiv (F : Type*) :
    (Unit ⊕ F) × ((F × F) ⊕ F) ≃ ((F × F) ⊕ F) ⊕ ((F × F × F) ⊕ (F × F)) where
  toFun
    | (Sum.inl (), Sum.inl (r₃₂, r₃₃)) => Sum.inl (Sum.inl (r₃₂, r₃₃))
    | (Sum.inl (), Sum.inr r₃₂) => Sum.inl (Sum.inr r₃₂)
    | (Sum.inr k, Sum.inl (p₃₂, p₃₃)) => Sum.inr (Sum.inl (k, p₃₂, p₃₃))
    | (Sum.inr k, Sum.inr p₃₂) => Sum.inr (Sum.inr (k, p₃₂))
  invFun
    | Sum.inl (Sum.inl (r₃₂, r₃₃)) => (Sum.inl (), Sum.inl (r₃₂, r₃₃))
    | Sum.inl (Sum.inr r₃₂) => (Sum.inl (), Sum.inr r₃₂)
    | Sum.inr (Sum.inl (k, p₃₂, p₃₃)) => (Sum.inr k, Sum.inl (p₃₂, p₃₃))
    | Sum.inr (Sum.inr (k, p₃₂)) => (Sum.inr k, Sum.inr p₃₂)
  left_inv := by rintro ⟨⟨⟩ | k, ⟨a, b⟩ | a⟩ <;> rfl
  right_inv := by rintro ((⟨a, b⟩ | a) | (⟨k, a, b⟩ | ⟨k, a⟩)) <;> rfl
/-- Evaluation of `orderThreeSubsetIndexEquiv` on `(Sum.inl (), Sum.inl (r₃₂, r₃₃))`. -/
@[simp, grind =] theorem orderThreeSubsetIndexEquiv_inl_inl {F : Type*} (r₃₂ r₃₃ : F) :
    orderThreeSubsetIndexEquiv F (Sum.inl (), Sum.inl (r₃₂, r₃₃)) =
      Sum.inl (Sum.inl (r₃₂, r₃₃)) := rfl
/-- Evaluation of `orderThreeSubsetIndexEquiv` on `(Sum.inl (), Sum.inr r₃₂)`. -/
@[simp, grind =] theorem orderThreeSubsetIndexEquiv_inl_inr {F : Type*} (r₃₂ : F) :
    orderThreeSubsetIndexEquiv F (Sum.inl (), Sum.inr r₃₂) = Sum.inl (Sum.inr r₃₂) := rfl
/-- Evaluation of `orderThreeSubsetIndexEquiv` on `(Sum.inr k, Sum.inl (p₃₂, p₃₃))`. -/
@[simp, grind =] theorem orderThreeSubsetIndexEquiv_inr_inl {F : Type*} (k p₃₂ p₃₃ : F) :
    orderThreeSubsetIndexEquiv F (Sum.inr k, Sum.inl (p₃₂, p₃₃)) =
      Sum.inr (Sum.inl (k, p₃₂, p₃₃)) := rfl
/-- Evaluation of `orderThreeSubsetIndexEquiv` on `(Sum.inr k, Sum.inr p₃₂)`. -/
@[simp, grind =] theorem orderThreeSubsetIndexEquiv_inr_inr {F : Type*} (k p₃₂ : F) :
    orderThreeSubsetIndexEquiv F (Sum.inr k, Sum.inr p₃₂) = Sum.inr (Sum.inr (k, p₃₂)) := rfl
/-- Evaluation of `(orderThreeSubsetIndexEquiv F).symm` on `Sum.inl (Sum.inl (r₃₂, r₃₃))`. -/
@[simp, grind =] theorem orderThreeSubsetIndexEquiv_symm_inl_inl {F : Type*} (r₃₂ r₃₃ : F) :
    (orderThreeSubsetIndexEquiv F).symm (Sum.inl (Sum.inl (r₃₂, r₃₃))) =
      (Sum.inl (), Sum.inl (r₃₂, r₃₃)) := rfl
/-- Evaluation of `(orderThreeSubsetIndexEquiv F).symm` on `Sum.inl (Sum.inr r₃₂)`. -/
@[simp, grind =] theorem orderThreeSubsetIndexEquiv_symm_inl_inr {F : Type*} (r₃₂ : F) :
    (orderThreeSubsetIndexEquiv F).symm (Sum.inl (Sum.inr r₃₂)) = (Sum.inl (), Sum.inr r₃₂) := rfl
/-- Evaluation of `(orderThreeSubsetIndexEquiv F).symm` on `Sum.inr (Sum.inl (k, p₃₂, p₃₃))`. -/
@[simp, grind =] theorem orderThreeSubsetIndexEquiv_symm_inr_inl {F : Type*} (k p₃₂ p₃₃ : F) :
    (orderThreeSubsetIndexEquiv F).symm (Sum.inr (Sum.inl (k, p₃₂, p₃₃))) =
      (Sum.inr k, Sum.inl (p₃₂, p₃₃)) := rfl
/-- Evaluation of `(orderThreeSubsetIndexEquiv F).symm` on `Sum.inr (Sum.inr (k, p₃₂))`. -/
@[simp, grind =] theorem orderThreeSubsetIndexEquiv_symm_inr_inr {F : Type*} (k p₃₂ : F) :
    (orderThreeSubsetIndexEquiv F).symm (Sum.inr (Sum.inr (k, p₃₂))) =
      (Sum.inr k, Sum.inr p₃₂) := rfl

variable {F : Type*} [Field F]
/-- **Subset existence and exclusivity bridge.** Every `M ∈ orderThreeAffineSubset s` is contained
in at least one projective-line point in
`orderThreeProjLineSubsetFamily (orderThreeSubsetIndexEquiv F s)`, and every projective-line point
`Q` containing `M` belongs to that exact subset. -/
theorem exists_mem_orderThreeProjLineSubsetFamily_and_exclusive
    {s : (Unit ⊕ F) × ((F × F) ⊕ F)} {M : OrderThreeSub F} (hM : M ∈ orderThreeAffineSubset s) :
    (∃ Q ∈ orderThreeProjLineSubsetFamily (orderThreeSubsetIndexEquiv F s), M ≤ Q.1) ∧
      ∀ Q : OrderThreeProj F, M ≤ Q.1 →
        Q ∈ orderThreeProjLineSubsetFamily (orderThreeSubsetIndexEquiv F s) := by
  constructor
  · rcases s with ⟨⟨⟩ | k, ⟨a, b⟩ | a⟩ <;> obtain ⟨p₂₁, p₃₁, r₂₁, r₃₁, rfl⟩ := hM
    · refine ⟨(orderThreeProjLineFirstSubset1Equiv a b (Sum.inl (0, r₂₁, r₃₁))).1,
        (orderThreeProjLineFirstSubset1Equiv a b (Sum.inl (0, r₂₁, r₃₁))).2, ?_⟩
      rw [coe_orderThreeProjLineFirstSubset1Equiv_inl, orderThreeFirstSubset1_le_inl_iff]
      exact ⟨by ring, by ring⟩
    · refine ⟨(orderThreeProjLineFirstSubset2Equiv a (Sum.inl (0, r₂₁, r₃₁))).1,
        (orderThreeProjLineFirstSubset2Equiv a (Sum.inl (0, r₂₁, r₃₁))).2, ?_⟩
      rw [coe_orderThreeProjLineFirstSubset2Equiv_inl, orderThreeCanonicalAffine_le_iff
        (isOrderThreeCanonicalAffinePair_iff.mpr
          (Or.inr (Or.inl ⟨p₂₁, p₃₁, r₂₁, r₃₁, a, rfl, rfl⟩)))
        (isOrderThreeCanonicalUnimodularPair_iff.mpr
          (Or.inr (Or.inr (Or.inl ⟨0, r₂₁, r₃₁, a, rfl, rfl⟩))))]; simp
    · refine ⟨(orderThreeProjLineParamSubset1Equiv k a b (Sum.inl (0, p₂₁, p₃₁))).1,
        (orderThreeProjLineParamSubset1Equiv k a b (Sum.inl (0, p₂₁, p₃₁))).2, ?_⟩
      rw [coe_orderThreeProjLineParamSubset1Equiv_inl, orderThreeCanonicalAffine_le_iff
        (isOrderThreeCanonicalAffinePair_iff.mpr
          (Or.inr (Or.inr (Or.inl ⟨k, p₂₁, p₃₁, a, b, r₂₁, r₃₁, rfl, rfl⟩))))
        (isOrderThreeCanonicalUnimodularPair_iff.mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, 0, p₂₁, p₃₁, a, b, rfl, rfl⟩))))))];
      simp [← mkLower3_one]
    · refine ⟨(orderThreeProjLineParamSubset2Equiv k a (Sum.inl (0, p₂₁, p₃₁))).1,
        (orderThreeProjLineParamSubset2Equiv k a (Sum.inl (0, p₂₁, p₃₁))).2, ?_⟩
      rw [coe_orderThreeProjLineParamSubset2Equiv_inl, orderThreeCanonicalAffine_le_iff
        (isOrderThreeCanonicalAffinePair_iff.mpr
          (Or.inr (Or.inr (Or.inr ⟨k, p₂₁, p₃₁, a, r₂₁, r₃₁, rfl, rfl⟩))))
        (isOrderThreeCanonicalUnimodularPair_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inl ⟨k, 0, p₂₁, p₃₁, a, rfl, rfl⟩))))))))]; simp
  · intro Q hle
    obtain ⟨⟨X, Y⟩, ⟨hXY, hQXY⟩, -⟩ := existsUnique_orderThreeCanonicalUnimodularPair Q
    dsimp only at hXY hQXY
    have hXY_unim : IsUnimodularPair X Y := canonicalUnimodularPair_unimodular hXY
    rw [show Q = LowerTriangularProjectiveLine.mkPoint hXY_unim from
      LowerTriangularProjectiveLine.ext hQXY]
    rcases s with ⟨⟨⟩ | k, ⟨a, b⟩ | a⟩ <;> obtain ⟨p₂₁, p₃₁, r₂₁, r₃₁, rfl⟩ := hM
    · obtain ⟨⟨_, _, hx22, hy11, hy21, hy22⟩, -, -⟩ := (orderThreeCanonicalAffine_le_iff
        (isOrderThreeCanonicalAffinePair_iff.mpr (Or.inl ⟨p₂₁, p₃₁, r₂₁, r₃₁, a, b, rfl, rfl⟩))
        hXY).mp (hQXY ▸ hle)
      rw [orderThreeSubsetIndexEquiv_inl_inl, orderThreeProjLineSubsetFamily_inl_inl,
        mkPoint_mem_orderThreeProjLineFirstSubset1_iff]; simp [hx22, hy11, hy21, hy22]
    · obtain ⟨⟨_, _, hx22, hy11, hy21, hy22⟩, -, -⟩ := (orderThreeCanonicalAffine_le_iff
        (isOrderThreeCanonicalAffinePair_iff.mpr
          (Or.inr (Or.inl ⟨p₂₁, p₃₁, r₂₁, r₃₁, a, rfl, rfl⟩))) hXY).mp (hQXY ▸ hle)
      rw [orderThreeSubsetIndexEquiv_inl_inr, orderThreeProjLineSubsetFamily_inl_inr,
        mkPoint_mem_orderThreeProjLineFirstSubset2_iff]; simp [hx22, hy11, hy21, hy22]
    · obtain ⟨⟨hx11, hx21, hx22, hy11, hy21, hy22⟩, -, -⟩ := (orderThreeCanonicalAffine_le_iff
        (isOrderThreeCanonicalAffinePair_iff.mpr
          (Or.inr (Or.inr (Or.inl ⟨k, p₂₁, p₃₁, a, b, r₂₁, r₃₁, rfl, rfl⟩))))
        hXY).mp (hQXY ▸ hle)
      rw [orderThreeSubsetIndexEquiv_inr_inl, orderThreeProjLineSubsetFamily_inr_inl,
        mkPoint_mem_orderThreeProjLineParamSubset1_iff]; simp [hx11, hx21, hx22, hy11, hy21, hy22]
    · obtain ⟨⟨hx11, hx21, hx22, hy11, hy21, hy22⟩, -, -⟩ := (orderThreeCanonicalAffine_le_iff
        (isOrderThreeCanonicalAffinePair_iff.mpr
          (Or.inr (Or.inr (Or.inr ⟨k, p₂₁, p₃₁, a, r₂₁, r₃₁, rfl, rfl⟩))))
        hXY).mp (hQXY ▸ hle)
      rw [orderThreeSubsetIndexEquiv_inr_inr, orderThreeProjLineSubsetFamily_inr_inr,
        mkPoint_mem_orderThreeProjLineParamSubset2_iff]; simp [hx11, hx21, hx22, hy11, hy21, hy22]

/-- Over a finite field `F`, any free cyclic submodule `L` containing `M ∈ orderThreeAffineSubset s`
comes from a point `Q ∈ orderThreeProjLineSubsetFamily (orderThreeSubsetIndexEquiv F s)` with
`L = Q.1`. -/
theorem exists_mem_orderThreeProjLineSubsetFamily_of_isFreeCyclicSubmodule [Finite F]
    {s : (Unit ⊕ F) × ((F × F) ⊕ F)} {M L : OrderThreeSub F}
    (hM : M ∈ orderThreeAffineSubset s) (hfree : IsFreeCyclicSubmodule L) (hle : M ≤ L) :
    ∃ Q ∈ orderThreeProjLineSubsetFamily (orderThreeSubsetIndexEquiv F s), L = Q.1 := by
  have hcan : ∃ P R, IsOrderThreeCanonicalAffinePair P R ∧ M = cyclicSubmodule P R := by
    rcases s with ⟨⟨⟩ | k, ⟨a, b⟩ | a⟩ <;> obtain ⟨p₂₁, p₃₁, r₂₁, r₃₁, rfl⟩ := hM
    · exact ⟨_, _, isOrderThreeCanonicalAffinePair_iff.mpr
        (Or.inl ⟨p₂₁, p₃₁, r₂₁, r₃₁, a, b, rfl, rfl⟩), rfl⟩
    · exact ⟨_, _, isOrderThreeCanonicalAffinePair_iff.mpr
        (Or.inr (Or.inl ⟨p₂₁, p₃₁, r₂₁, r₃₁, a, rfl, rfl⟩)), rfl⟩
    · exact ⟨_, _, isOrderThreeCanonicalAffinePair_iff.mpr
        (Or.inr (Or.inr (Or.inl ⟨k, p₂₁, p₃₁, a, b, r₂₁, r₃₁, rfl, rfl⟩))), rfl⟩
    · exact ⟨_, _, isOrderThreeCanonicalAffinePair_iff.mpr
        (Or.inr (Or.inr (Or.inr ⟨k, p₂₁, p₃₁, a, r₂₁, r₃₁, rfl, rfl⟩))), rfl⟩
  obtain ⟨P, R, hPR, hMPR⟩ := hcan
  have hM_avoid : IsOrderThreeOutlierAvoidingNonFree M := hMPR ▸
    isOrderThreeOutlierAvoidingNonFree_cyclicSubmodule_iff.mpr
      (canonicalAffinePair_zero_and_unimodular hPR)
  obtain ⟨⟨X, Y, rfl⟩, -, -⟩ := isFreeCyclicSubmodule_iff.mp hfree
  have hXY : IsUnimodularPair X Y := by
    by_contra hnot
    exact (isOrderThreeOutlierAvoidingNonFree_iff.mp hM_avoid).2.2
      (cyclicSubmodule X Y) hfree ⟨X, Y, hnot, rfl⟩ hle
  exact ⟨LowerTriangularProjectiveLine.mkPoint hXY,
    (exists_mem_orderThreeProjLineSubsetFamily_and_exclusive hM).2
      (LowerTriangularProjectiveLine.mkPoint hXY) hle, rfl⟩
end SubsetExclusivity

/-! ### 3. Disjoint containment characterization in a fixed subset -/
section ParallelSubset
variable {F : Type*} [Field F]
private lemma exists_canonicalAffine_le_and_le_iff {X Y X' Y' : OrderThreeRing F}
    (hXY : IsOrderThreeCanonicalUnimodularPair X Y)
    (hX'Y' : IsOrderThreeCanonicalUnimodularPair X' Y')
    (hXbot : lowerRight2RingHom F X' = lowerRight2RingHom F X)
    (hYbot : lowerRight2RingHom F Y' = lowerRight2RingHom F Y) :
    (∃ P R : OrderThreeRing F, IsOrderThreeCanonicalAffinePair P R ∧
        cyclicSubmodule P R ≤ cyclicSubmodule X Y ∧
        cyclicSubmodule P R ≤ cyclicSubmodule X' Y') ↔
      ∃ p₂₁ p₃₁ r₂₁ r₃₁ : F,
        (Y.1 0 0 = 1 ∧ Y.1 1 0 = 0 ∧ Y.1 2 0 = 0 →
          X.1 1 0 = p₂₁ - r₂₁ * X.1 0 0 ∧ X.1 2 0 = p₃₁ - r₃₁ * X.1 0 0) ∧
        (X.1 0 0 = 1 ∧ X.1 1 0 = 0 ∧ X.1 2 0 = 0 →
          Y.1 1 0 = r₂₁ - p₂₁ * Y.1 0 0 ∧ Y.1 2 0 = r₃₁ - p₃₁ * Y.1 0 0) ∧
        (Y'.1 0 0 = 1 ∧ Y'.1 1 0 = 0 ∧ Y'.1 2 0 = 0 →
          X'.1 1 0 = p₂₁ - r₂₁ * X'.1 0 0 ∧ X'.1 2 0 = p₃₁ - r₃₁ * X'.1 0 0) ∧
        (X'.1 0 0 = 1 ∧ X'.1 1 0 = 0 ∧ X'.1 2 0 = 0 →
          Y'.1 1 0 = r₂₁ - p₂₁ * Y'.1 0 0 ∧ Y'.1 2 0 = r₃₁ - p₃₁ * Y'.1 0 0) := by
  constructor
  · rintro ⟨P, R, hPR, hle, hle'⟩
    obtain ⟨-, hY, hX⟩ := (orderThreeCanonicalAffine_le_iff hPR hXY).mp hle
    obtain ⟨-, hY', hX'⟩ := (orderThreeCanonicalAffine_le_iff hPR hX'Y').mp hle'
    exact ⟨P.1 1 0, P.1 2 0, R.1 1 0, R.1 2 0, hY, hX, hY', hX'⟩
  · rintro ⟨p₂₁, p₃₁, r₂₁, r₃₁, hY, hX, hY', hX'⟩
    let P : OrderThreeRing F := mkLower3 0 p₂₁ (X.1 1 1) p₃₁ (X.1 2 1) (X.1 2 2)
    let R : OrderThreeRing F := mkLower3 0 r₂₁ (Y.1 1 1) r₃₁ (Y.1 2 1) (Y.1 2 2)
    have hPR : IsOrderThreeCanonicalAffinePair P R :=
      isOrderThreeCanonicalAffinePair_of_lowerRight2_eq rfl rfl hXY rfl rfl
    rw [lowerRight2RingHom_def, lowerRight2RingHom_def, mkLower2_inj] at hXbot hYbot
    refine ⟨P, R, hPR, (orderThreeCanonicalAffine_le_iff hPR hXY).mpr ⟨by simp [P, R], hY, hX⟩,
      (orderThreeCanonicalAffine_le_iff hPR hX'Y').mpr
        ⟨⟨hXbot.1, hXbot.2.1, hXbot.2.2, hYbot.1, hYbot.2.1, hYbot.2.2⟩, hY', hX'⟩⟩

private lemma not_exists_col0_sys_iff {x₀ x₁ x₂ y₀ y₁ y₂ x'₀ x'₁ x'₂ y'₀ y'₁ y'₂ : F}
    (h₁ : (x₀ = 1 ∧ x₁ = 0 ∧ x₂ = 0) ∨ (x₀ = 0 ∧ y₀ = 1 ∧ y₁ = 0 ∧ y₂ = 0))
    (h₂ : (x'₀ = 1 ∧ x'₁ = 0 ∧ x'₂ = 0) ∨ (x'₀ = 0 ∧ y'₀ = 1 ∧ y'₁ = 0 ∧ y'₂ = 0)) :
    (¬ ∃ p₂₁ p₃₁ r₂₁ r₃₁ : F,
        (y₀ = 1 ∧ y₁ = 0 ∧ y₂ = 0 → x₁ = p₂₁ - r₂₁ * x₀ ∧ x₂ = p₃₁ - r₃₁ * x₀) ∧
        (x₀ = 1 ∧ x₁ = 0 ∧ x₂ = 0 → y₁ = r₂₁ - p₂₁ * y₀ ∧ y₂ = r₃₁ - p₃₁ * y₀) ∧
        (y'₀ = 1 ∧ y'₁ = 0 ∧ y'₂ = 0 → x'₁ = p₂₁ - r₂₁ * x'₀ ∧ x'₂ = p₃₁ - r₃₁ * x'₀) ∧
        (x'₀ = 1 ∧ x'₁ = 0 ∧ x'₂ = 0 → y'₁ = r₂₁ - p₂₁ * y'₀ ∧ y'₂ = r₃₁ - p₃₁ * y'₀)) ↔
      ((x₀ = 1 ∧ x₁ = 0 ∧ x₂ = 0) ∧ (x'₀ = 1 ∧ x'₁ = 0 ∧ x'₂ = 0) ∧
          y'₀ = y₀ ∧ (y'₁ ≠ y₁ ∨ y'₂ ≠ y₂)) ∨
      ((y₀ = 1 ∧ y₁ = 0 ∧ y₂ = 0) ∧ (y'₀ = 1 ∧ y'₁ = 0 ∧ y'₂ = 0) ∧
          x'₀ = x₀ ∧ (x'₁ ≠ x₁ ∨ x'₂ ≠ x₂)) := by
  refine ⟨fun hne ↦ ?_, ?_⟩
  · by_contra hnot; apply hne
    rcases h₁ with hx | ⟨rfl, hy⟩ <;> rcases h₂ with hx' | ⟨rfl, hy'⟩
    · by_cases hy0 : y'₀ = y₀
      · have heq : y'₁ = y₁ ∧ y'₂ = y₂ := by
          by_contra hbad; exact hnot (Or.inl ⟨hx, hx', hy0, by tauto⟩)
        refine ⟨0, 0, y₁, y₂, ?_, fun _ ↦ ⟨by ring, by ring⟩, ?_,
          fun _ ↦ ⟨by rw [heq.1]; ring, by rw [heq.2]; ring⟩⟩
        · rintro ⟨-, rfl, rfl⟩; exact ⟨by rw [hx.2.1]; ring, by rw [hx.2.2]; ring⟩
        · rintro ⟨-, hy'1, hy'2⟩; rw [heq.1] at hy'1; rw [heq.2] at hy'2
          rw [hy'1, hy'2]; exact ⟨by rw [hx'.2.1]; ring, by rw [hx'.2.2]; ring⟩
      · have hsub : y₀ - y'₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hy0)
        let p₂₁ := (y'₁ - y₁) * (y₀ - y'₀)⁻¹; let p₃₁ := (y'₂ - y₂) * (y₀ - y'₀)⁻¹
        have hp₂₁ : p₂₁ * (y₀ - y'₀) = y'₁ - y₁ := inv_mul_cancel_right₀ hsub (y'₁ - y₁)
        have hp₃₁ : p₃₁ * (y₀ - y'₀) = y'₂ - y₂ := inv_mul_cancel_right₀ hsub (y'₂ - y₂)
        refine ⟨p₂₁, p₃₁, p₂₁ * y₀ + y₁, p₃₁ * y₀ + y₂, ?_, fun _ ↦ ⟨by ring, by ring⟩, ?_,
          fun _ ↦ ⟨by linear_combination -hp₂₁, by linear_combination -hp₃₁⟩⟩
        · rintro ⟨rfl, rfl, rfl⟩; rw [hx.1, hx.2.1, hx.2.2]; exact ⟨by ring, by ring⟩
        · rintro ⟨rfl, hy'1, hy'2⟩; rw [hx'.1, hx'.2.1, hx'.2.2]
          exact ⟨by linear_combination hp₂₁ + hy'1, by linear_combination hp₃₁ + hy'2⟩
    · refine ⟨x'₁, x'₂, x'₁ * y₀ + y₁, x'₂ * y₀ + y₂, ?_, fun _ ↦ ⟨by ring, by ring⟩,
        fun _ ↦ ⟨by ring, by ring⟩, fun h ↦ absurd h.1 zero_ne_one⟩
      rintro ⟨rfl, rfl, rfl⟩; rw [hx.1, hx.2.1, hx.2.2]; exact ⟨by ring, by ring⟩
    · refine ⟨x₁, x₂, x₁ * y'₀ + y'₁, x₂ * y'₀ + y'₂, fun _ ↦ ⟨by ring, by ring⟩,
        fun h ↦ absurd h.1 zero_ne_one, ?_, fun _ ↦ ⟨by ring, by ring⟩⟩
      rintro ⟨rfl, rfl, rfl⟩; rw [hx'.1, hx'.2.1, hx'.2.2]; exact ⟨by ring, by ring⟩
    · have heq : x'₁ = x₁ ∧ x'₂ = x₂ := by
        by_contra hbad; exact hnot (Or.inr ⟨hy, hy', rfl, by tauto⟩)
      exact ⟨x₁, x₂, 0, 0, fun _ ↦ ⟨by ring, by ring⟩, fun h ↦ absurd h.1 zero_ne_one,
        fun _ ↦ ⟨by rw [heq.1]; ring, by rw [heq.2]; ring⟩, fun h ↦ absurd h.1 zero_ne_one⟩
  · rintro (⟨hx, hx', hy0, hne_y⟩ | ⟨hy, hy', hx0, hne_x⟩) ⟨p₂₁, p₃₁, r₂₁, r₃₁, hY, hX, hY', hX'⟩
    · obtain ⟨e₁, e₂⟩ := hX hx; obtain ⟨e'₁, e'₂⟩ := hX' hx'; rw [hy0] at e'₁ e'₂
      exact hne_y.elim (fun h ↦ h (e'₁.trans e₁.symm)) (fun h ↦ h (e'₂.trans e₂.symm))
    · obtain ⟨e₁, e₂⟩ := hY hy; obtain ⟨e'₁, e'₂⟩ := hY' hy'; rw [hx0] at e'₁ e'₂
      exact hne_x.elim (fun h ↦ h (e'₁.trans e₁.symm)) (fun h ↦ h (e'₂.trans e₂.symm))

private lemma eq_mkLower3_col0_branch_iff {A A' B B' : OrderThreeRing F}
    (hAbot : lowerRight2RingHom F A' = lowerRight2RingHom F A)
    (hBbot : lowerRight2RingHom F B' = lowerRight2RingHom F B) :
    ((A.1 0 0 = 1 ∧ A.1 1 0 = 0 ∧ A.1 2 0 = 0) ∧
        (A'.1 0 0 = 1 ∧ A'.1 1 0 = 0 ∧ A'.1 2 0 = 0) ∧
        B'.1 0 0 = B.1 0 0 ∧ (B'.1 1 0 ≠ B.1 1 0 ∨ B'.1 2 0 ≠ B.1 2 0)) ↔
      (A = mkLower3 1 0 (A.1 1 1) 0 (A.1 2 1) (A.1 2 2) ∧ A' = A ∧
        B' = mkLower3 (B.1 0 0) (B'.1 1 0) (B.1 1 1) (B'.1 2 0) (B.1 2 1) (B.1 2 2) ∧
        (B'.1 1 0 ≠ B.1 1 0 ∨ B'.1 2 0 ≠ B.1 2 0)) := by
  rw [lowerRight2RingHom_def, lowerRight2RingHom_def, mkLower2_inj] at hAbot hBbot
  constructor
  · rintro ⟨⟨ha0, ha1, ha2⟩, ⟨ha'0, ha'1, ha'2⟩, hb0, hne⟩
    have hAeq : A = mkLower3 1 0 (A.1 1 1) 0 (A.1 2 1) (A.1 2 2) := by
      conv_lhs => rw [eq_mkLower3 A, ha0, ha1, ha2]
    refine ⟨hAeq, ?_, ?_, hne⟩
    · rw [hAeq]; conv_lhs => rw [eq_mkLower3 A', ha'0, ha'1, ha'2, hAbot.1, hAbot.2.1, hAbot.2.2]
    · conv_lhs => rw [eq_mkLower3 B', hb0, hBbot.1, hBbot.2.1, hBbot.2.2]
  · rintro ⟨hAeq, hA'eq, hB'eq, hne⟩
    have ha : A.1 0 0 = 1 ∧ A.1 1 0 = 0 ∧ A.1 2 0 = 0 :=
      ⟨by rw [hAeq]; rfl, by rw [hAeq]; rfl, by rw [hAeq]; rfl⟩
    exact ⟨ha, by rwa [hA'eq], by rw [hB'eq]; rfl, hne⟩

/-- **Canonical disjoint-containment criterion in a fixed subset.** Over any field `F`, two
canonical unimodular pairs `(X, Y)` and `(X', Y')` sharing the same lower-right `2 × 2` blocks
contain no common canonical affine submodule if and only if they share a normalized unit-column
component and the other component shares its `(1, 1)` entry while differing in `(2, 1)` or
`(3, 1)`. -/
theorem not_exists_orderThreeCanonicalAffine_le_and_le_iff {X Y X' Y' : OrderThreeRing F}
    (hXY : IsOrderThreeCanonicalUnimodularPair X Y)
    (hX'Y' : IsOrderThreeCanonicalUnimodularPair X' Y')
    (hXbot : lowerRight2RingHom F X' = lowerRight2RingHom F X)
    (hYbot : lowerRight2RingHom F Y' = lowerRight2RingHom F Y) :
    (¬ ∃ P R : OrderThreeRing F, IsOrderThreeCanonicalAffinePair P R ∧
        cyclicSubmodule P R ≤ cyclicSubmodule X Y ∧
        cyclicSubmodule P R ≤ cyclicSubmodule X' Y') ↔
      (X = mkLower3 1 0 (X.1 1 1) 0 (X.1 2 1) (X.1 2 2) ∧ X' = X ∧
        Y' = mkLower3 (Y.1 0 0) (Y'.1 1 0) (Y.1 1 1) (Y'.1 2 0) (Y.1 2 1) (Y.1 2 2) ∧
        (Y'.1 1 0 ≠ Y.1 1 0 ∨ Y'.1 2 0 ≠ Y.1 2 0)) ∨
      (Y = mkLower3 1 0 (Y.1 1 1) 0 (Y.1 2 1) (Y.1 2 2) ∧ Y' = Y ∧
        X' = mkLower3 (X.1 0 0) (X'.1 1 0) (X.1 1 1) (X'.1 2 0) (X.1 2 1) (X.1 2 2) ∧
        (X'.1 1 0 ≠ X.1 1 0 ∨ X'.1 2 0 ≠ X.1 2 0)) := by
  rw [exists_canonicalAffine_le_and_le_iff hXY hX'Y' hXbot hYbot,
    ← eq_mkLower3_col0_branch_iff hXbot hYbot, ← eq_mkLower3_col0_branch_iff hYbot hXbot]
  have hY11_eq : Y'.1 1 1 = Y.1 1 1 := congrFun (congrFun (congrArg Subtype.val hYbot) 0) 0
  rcases canonicalUnimodularPair_col0_split hXY with ⟨hy0, h1⟩ | ⟨hy1, h1⟩ <;>
    rcases canonicalUnimodularPair_col0_split hX'Y' with ⟨hy'0, h2⟩ | ⟨hy'1, h2⟩
  · exact not_exists_col0_sys_iff h1 h2
  · exact absurd (hy'1.symm.trans (hY11_eq.trans hy0)) one_ne_zero
  · exact absurd (hy1.symm.trans (hY11_eq.symm.trans hy'0)) one_ne_zero
  · have hswap := not_exists_col0_sys_iff h1 h2
    refine ⟨fun hne ↦ (hswap.mp ?_).symm, fun h ↦ ?_⟩
    · rintro ⟨r₂₁, r₃₁, p₂₁, p₃₁, c1, c2, c3, c4⟩
      exact hne ⟨p₂₁, p₃₁, r₂₁, r₃₁, c2, c1, c4, c3⟩
    · have hne' := hswap.mpr h.symm
      rintro ⟨p₂₁, p₃₁, r₂₁, r₃₁, c1, c2, c3, c4⟩
      exact hne' ⟨r₂₁, r₃₁, p₂₁, p₃₁, c2, c1, c4, c3⟩

/-- **Disjoint-containment criterion for outlier-avoiding non-free submodules in a fixed subset.**
Over a finite field `F`, two canonical unimodular pairs `(X, Y)` and `(X', Y')` in the same point
subset of `ℙ(T_3(F))` have no outlier-avoiding non-free cyclic submodule `M` in common if and only
if they share a normalized unit-column component and the other component shares its `(1, 1)` entry
while differing in `(2, 1)` or `(3, 1)`. -/
theorem not_exists_orderThreeOutlierAvoiding_le_and_le_iff [Finite F]
    {X Y X' Y' : OrderThreeRing F}
    (hXY : IsOrderThreeCanonicalUnimodularPair X Y)
    (hX'Y' : IsOrderThreeCanonicalUnimodularPair X' Y')
    (hXbot : lowerRight2RingHom F X' = lowerRight2RingHom F X)
    (hYbot : lowerRight2RingHom F Y' = lowerRight2RingHom F Y) :
    (¬ ∃ M : OrderThreeSub F, IsOrderThreeOutlierAvoidingNonFree M ∧
        M ≤ cyclicSubmodule X Y ∧ M ≤ cyclicSubmodule X' Y') ↔
      (X = mkLower3 1 0 (X.1 1 1) 0 (X.1 2 1) (X.1 2 2) ∧ X' = X ∧
        Y' = mkLower3 (Y.1 0 0) (Y'.1 1 0) (Y.1 1 1) (Y'.1 2 0) (Y.1 2 1) (Y.1 2 2) ∧
        (Y'.1 1 0 ≠ Y.1 1 0 ∨ Y'.1 2 0 ≠ Y.1 2 0)) ∨
      (Y = mkLower3 1 0 (Y.1 1 1) 0 (Y.1 2 1) (Y.1 2 2) ∧ Y' = Y ∧
        X' = mkLower3 (X.1 0 0) (X'.1 1 0) (X.1 1 1) (X'.1 2 0) (X.1 2 1) (X.1 2 2) ∧
        (X'.1 1 0 ≠ X.1 1 0 ∨ X'.1 2 0 ≠ X.1 2 0)) := by
  rw [← not_exists_orderThreeCanonicalAffine_le_and_le_iff hXY hX'Y' hXbot hYbot]
  refine not_congr ⟨fun ⟨M, hM, hle, hle'⟩ ↦ ?_, fun ⟨P, R, hPR, hle, hle'⟩ ↦ ?_⟩
  · obtain ⟨⟨P, R⟩, ⟨hPR, rfl⟩, -⟩ := existsUnique_isOrderThreeCanonicalAffinePair hM
    exact ⟨P, R, hPR, hle, hle'⟩
  · exact ⟨cyclicSubmodule P R, isOrderThreeOutlierAvoidingNonFree_cyclicSubmodule_iff.mpr
      (canonicalAffinePair_zero_and_unimodular hPR), hle, hle'⟩
end ParallelSubset

/-! ### 4. Complete classification of outlier-avoiding submodules in the first subset -/
section FirstSubsetExample
variable {F : Type*} [Field F] [Finite F]
/-- Over a finite field `F`, the outlier-avoiding non-free cyclic submodules contained in
`cyclicSubmodule 1 (mkLower3 y₁₁ y₂₁ 0 y₃₁ y₃₂ y₃₃)` are precisely
`cyclicSubmodule (mkLower3 0 p₂₁ 1 p₃₁ 0 1)
  (mkLower3 0 (p₂₁ * y₁₁ + y₂₁) 0 (p₃₁ * y₁₁ + y₃₁) y₃₂ y₃₃)` for `p₂₁, p₃₁ : F`. -/
theorem isOrderThreeOutlierAvoidingNonFree_and_le_firstSubset1_inl_iff
    {y₁₁ y₂₁ y₃₁ y₃₂ y₃₃ : F} {M : OrderThreeSub F} :
    IsOrderThreeOutlierAvoidingNonFree M ∧
        M ≤ cyclicSubmodule 1 (mkLower3 y₁₁ y₂₁ 0 y₃₁ y₃₂ y₃₃) ↔
      ∃ p₂₁ p₃₁ : F, M = cyclicSubmodule (mkLower3 0 p₂₁ 1 p₃₁ 0 1)
        (mkLower3 0 (p₂₁ * y₁₁ + y₂₁) 0 (p₃₁ * y₁₁ + y₃₁) y₃₂ y₃₃) := by
  have hXY : IsOrderThreeCanonicalUnimodularPair (1 : OrderThreeRing F)
      (mkLower3 y₁₁ y₂₁ 0 y₃₁ y₃₂ y₃₃) :=
    isOrderThreeCanonicalUnimodularPair_iff.mpr (Or.inl ⟨y₁₁, y₂₁, y₃₁, y₃₂, y₃₃, rfl, rfl⟩)
  constructor
  · rintro ⟨hM, hle⟩
    obtain ⟨⟨P, R⟩, ⟨hPR, rfl⟩, -⟩ := existsUnique_isOrderThreeCanonicalAffinePair hM
    dsimp only at hPR hle ⊢
    obtain ⟨hP0, hR0, -⟩ := canonicalAffinePair_zero_and_unimodular hPR
    obtain ⟨⟨hb1, hb2, hb3, hb4, hb5, hb6⟩, -, hXcol⟩ :=
      (orderThreeCanonicalAffine_le_iff hPR hXY).mp hle
    obtain ⟨hr₂₁, hr₃₁⟩ := hXcol (by simp [← mkLower3_one])
    simp only [← mkLower3_one, mkLower3_apply_11, mkLower3_apply_21, mkLower3_apply_22,
      mkLower3_apply_00, mkLower3_apply_10, mkLower3_apply_20] at hb1 hb2 hb3 hb4 hb5 hb6 hr₂₁ hr₃₁
    refine ⟨P.1 1 0, P.1 2 0, ?_⟩; congr 1
    · conv_lhs => rw [eq_mkLower3 P, hP0, ← hb1, ← hb2, ← hb3]
    · conv_lhs => rw [eq_mkLower3 R, hR0, ← hb4, ← hb5, ← hb6]
      rw [mkLower3_inj]
      exact ⟨rfl, by linear_combination -hr₂₁, rfl, by linear_combination -hr₃₁, rfl, rfl⟩
  · rintro ⟨p₂₁, p₃₁, rfl⟩
    have hPR : IsOrderThreeCanonicalAffinePair (mkLower3 0 p₂₁ 1 p₃₁ 0 1)
        (mkLower3 0 (p₂₁ * y₁₁ + y₂₁) 0 (p₃₁ * y₁₁ + y₃₁) y₃₂ y₃₃) :=
      isOrderThreeCanonicalAffinePair_iff.mpr (Or.inl ⟨_, _, _, _, y₃₂, y₃₃, rfl, rfl⟩)
    exact ⟨isOrderThreeOutlierAvoidingNonFree_cyclicSubmodule_iff.mpr
        (canonicalAffinePair_zero_and_unimodular hPR),
      (orderThreeFirstSubset1_le_inl_iff p₂₁ p₃₁ _ _ y₁₁ y₂₁ y₃₁ y₃₂ y₃₃).mpr ⟨rfl, rfl⟩⟩

/-- Over a finite field `F`, the outlier-avoiding non-free cyclic submodules contained in
`cyclicSubmodule (mkLower3 0 x₂₁ 1 x₃₁ 0 1) (mkLower3 1 0 0 0 y₃₂ y₃₃)` are precisely
`cyclicSubmodule (mkLower3 0 x₂₁ 1 x₃₁ 0 1) (mkLower3 0 r₂₁ 0 r₃₁ y₃₂ y₃₃)` for `r₂₁, r₃₁ : F`. -/
theorem isOrderThreeOutlierAvoidingNonFree_and_le_firstSubset1_inr_iff
    {x₂₁ x₃₁ y₃₂ y₃₃ : F} {M : OrderThreeSub F} :
    IsOrderThreeOutlierAvoidingNonFree M ∧
        M ≤ cyclicSubmodule (mkLower3 0 x₂₁ 1 x₃₁ 0 1) (mkLower3 1 0 0 0 y₃₂ y₃₃) ↔
      ∃ r₂₁ r₃₁ : F, M = cyclicSubmodule (mkLower3 0 x₂₁ 1 x₃₁ 0 1)
        (mkLower3 0 r₂₁ 0 r₃₁ y₃₂ y₃₃) := by
  have hXY : IsOrderThreeCanonicalUnimodularPair
      (mkLower3 0 x₂₁ 1 x₃₁ 0 1) (mkLower3 1 0 0 0 y₃₂ y₃₃) :=
    isOrderThreeCanonicalUnimodularPair_iff.mpr (Or.inr (Or.inl ⟨x₂₁, x₃₁, y₃₂, y₃₃, rfl, rfl⟩))
  constructor
  · rintro ⟨hM, hle⟩
    obtain ⟨⟨P, R⟩, ⟨hPR, rfl⟩, -⟩ := existsUnique_isOrderThreeCanonicalAffinePair hM
    dsimp only at hPR hle ⊢
    obtain ⟨hP0, hR0, -⟩ := canonicalAffinePair_zero_and_unimodular hPR
    obtain ⟨⟨hb1, hb2, hb3, hb4, hb5, hb6⟩, hYcol, -⟩ :=
      (orderThreeCanonicalAffine_le_iff hPR hXY).mp hle
    obtain ⟨hp₂₁, hp₃₁⟩ := hYcol ⟨rfl, rfl, rfl⟩
    simp only [mkLower3_apply_11, mkLower3_apply_21, mkLower3_apply_22, mkLower3_apply_00,
      mkLower3_apply_10, mkLower3_apply_20, mul_zero, sub_zero] at hb1 hb2 hb3 hb4 hb5 hb6 hp₂₁ hp₃₁
    refine ⟨R.1 1 0, R.1 2 0, ?_⟩; congr 1
    · conv_lhs => rw [eq_mkLower3 P, hP0, ← hp₂₁, ← hb1, ← hp₃₁, ← hb2, ← hb3]
    · conv_lhs => rw [eq_mkLower3 R, hR0, ← hb4, ← hb5, ← hb6]
  · rintro ⟨r₂₁, r₃₁, rfl⟩
    have hPR : IsOrderThreeCanonicalAffinePair (mkLower3 0 x₂₁ 1 x₃₁ 0 1)
        (mkLower3 0 r₂₁ 0 r₃₁ y₃₂ y₃₃) :=
      isOrderThreeCanonicalAffinePair_iff.mpr (Or.inl ⟨_, _, _, _, y₃₂, y₃₃, rfl, rfl⟩)
    exact ⟨isOrderThreeOutlierAvoidingNonFree_cyclicSubmodule_iff.mpr
        (canonicalAffinePair_zero_and_unimodular hPR),
      (orderThreeFirstSubset1_le_inr_iff x₂₁ x₃₁ r₂₁ r₃₁ x₂₁ x₃₁ y₃₂ y₃₃).mpr ⟨rfl, rfl⟩⟩
end FirstSubsetExample
end Papers.arxiv_1903_04287
