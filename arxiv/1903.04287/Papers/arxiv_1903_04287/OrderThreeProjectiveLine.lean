module

public import Papers.arxiv_1903_04287.TernionSubmodules

import Mathlib.Tactic.LinearCombination

/-!
# Projective Line over Three-by-Three Lower-Triangular Matrices

This module formalizes the projective-line partition, same-set / same-subset characterizations,
and canonical submodule-containment equations over `3 × 3` lower-triangular matrices from
Section 4 of Edyta Bartnicka and Metod Saniga, *Affine and Projective Planes Linked with
Projective Lines over Certain Rings of Lower Triangular Matrices* (`arXiv:1903.04287v2`), under
standard Lean axioms.

## Main declarations

* **Canonical `(q + 1)(q² + q)` subset partition of `ℙ(T_3(q))`**:
  `orderThreeProjLineFirstSubset1`, `orderThreeProjLineFirstSubset2`,
  `orderThreeProjLineParamSubset1`, `orderThreeProjLineParamSubset2`,
  `orderThreeProjLineFirstSet`, `orderThreeProjLineParamSet`,
  `IsOrderThreeCanonicalUnimodularPair`,
  `mkPoint_mem_orderThreeProjLineFirstSubset1_iff`,
  `mkPoint_mem_orderThreeProjLineFirstSubset2_iff`,
  `mkPoint_mem_orderThreeProjLineParamSubset1_iff`,
  `mkPoint_mem_orderThreeProjLineParamSubset2_iff`,
  `mkPoint_mem_orderThreeProjLineFirstSet_iff`,
  `mkPoint_mem_orderThreeProjLineParamSet_iff`,
  `orderThreeProjLineFirstSubset1Equiv`, `orderThreeProjLineFirstSubset2Equiv`,
  `orderThreeProjLineParamSubset1Equiv`, `orderThreeProjLineParamSubset2Equiv`,
  `card_orderThreeProjLineFirstSubset1`, `card_orderThreeProjLineFirstSubset2`,
  `card_orderThreeProjLineParamSubset1`, `card_orderThreeProjLineParamSubset2`,
  `orderThreeProjLineSubsetFamily`,
  `pairwise_disjoint_orderThreeProjLineSubsetFamily`,
  `disjoint_orderThreeProjLineFirstSet_orderThreeProjLineParamSet`,
  `pairwise_disjoint_orderThreeProjLineParamSet`,
  `iUnion_orderThreeProjLineSet_eq_univ`,
  `existsUnique_orderThreeCanonicalUnimodularPair`,
  `card_orderThreeProjLine`.
* **Same-set and same-subset relations and errata repairs**:
  `OrderThreeSamePointSet`, `OrderThreeSamePointSubset`,
  `not_forall_orderThreeSamePointSet_iff_diag_eq_zmodThree`,
  `orderThreeSamePointSet_mkPoint_iff_of_canonical`,
  `orderThreeSamePointSet_mkPoint_iff_exists_unit`,
  `not_forall_orderThreeSamePointSubset_iff_entries_eq_zmodTwo`,
  `orderThreeSamePointSubset_mkPoint_iff_of_canonical`,
  `orderThreeSamePointSubset_mkPoint_iff_of_canonical_of_diag_eq`,
  `orderThreeSamePointSubset_mkPoint_iff_exists_unit`.
* **Canonical containment equations**:
  `orderThreeCanonical_le_iff`,
  `mul_orderThreeFirstSubset1_inl_eq_iff`,
  `mul_orderThreeFirstSubset1_inr_eq_iff`,
  `orderThreeFirstSubset1_le_inl_iff`,
  `orderThreeFirstSubset1_le_inr_iff`.

## Source correspondence

* `arXiv:1903.04287`:
  *  (lines 872–922): canonical `(q + 1)(q² + q)` subset partition and
    `(q + 1) ^ 3 * q ^ 3` cardinality of `ℙ(T_3(q))`.
  *  (lines 924–936): same-set and same-subset generator criteria.
  *  algebraic containment core (lines 938–979):
    `orderThreeCanonical_le_iff`.
  *  (lines 1007–1034): explicit left-multiplier and containment equations on
    `orderThreeProjLineFirstSubset1`.

## Formalization Notes

*  (lines 924–930, first sentence): Unnormalized generators of the same
  point in `ℙ(T_3(q))` can scale `(x₂₂, y₂₂)` by any `u ∈ Fˣ` via `diag(1, u, 1)`. Over `𝔽₃`,
  `(I, 0)` and `(diag(1, 2, 1), 0)` generate the same point in the first set yet `w₂₂ = 2 ≠ 1 = x₂₂`
  (`not_forall_orderThreeSamePointSet_iff_diag_eq_zmodThree`). Repaired both for canonical
  pairs (`orderThreeSamePointSet_mkPoint_iff_of_canonical`) and for general unimodular pairs
  (`orderThreeSamePointSet_mkPoint_iff_exists_unit`).
*  (lines 931–936, second sentence): Even over `𝔽₂` (where `Fˣ = {1}`)
  and with `w₂₂ = x₂₂, z₂₂ = y₂₂`, left multiplication by `I + E₃₂ ∈ (T_3(𝔽₂))ˣ` maps `(I, 0)` to
  `(I + E₃₂, 0)`, preserving the generated point while changing `w₃₂ = 1 ≠ 0 = x₃₂`
  (`not_forall_orderThreeSamePointSubset_iff_entries_eq_zmodTwo`). Repaired both for
  canonical pairs (`orderThreeSamePointSubset_mkPoint_iff_of_canonical`,
  `orderThreeSamePointSubset_mkPoint_iff_of_canonical_of_diag_eq`) and for general
  unimodular pairs via `(TernionRing F)ˣ` proportionality of the lower-right `2 × 2` blocks
  (`orderThreeSamePointSubset_mkPoint_iff_exists_unit`).
-/

public section

namespace Papers.arxiv_1903_04287
open Matrix

local notation:max "OrderThreeMat " F:arg => lowerTriangularSubring (Fin 3) F
local notation:max "OrderThreeProj " F:arg => LowerTriangularProjectiveLine 3 F

/-! ### 1. Canonical point sets, subsets, and representative predicate on `ℙ(T_3(F))` -/

section RingDefs

variable {F : Type*} [Ring F]

/-- The `(y₃₂, y₃₃)`-parameterized `q²`-family of canonical subsets in the first point set of
`ℙ(T_3(F))`. -/
@[expose] def orderThreeProjLineFirstSubset1 (y₃₂ y₃₃ : F) : Set (OrderThreeProj F) :=
  {P | (∃ y₁₁ y₂₁ y₃₁ : F, P.1 = cyclicSubmodule 1 (mkLower3 y₁₁ y₂₁ 0 y₃₁ y₃₂ y₃₃)) ∨
    ∃ x₂₁ x₃₁ : F, P.1 = cyclicSubmodule (mkLower3 0 x₂₁ 1 x₃₁ 0 1) (mkLower3 1 0 0 0 y₃₂ y₃₃)}
theorem orderThreeProjLineFirstSubset1_def (y₃₂ y₃₃ : F) :
    orderThreeProjLineFirstSubset1 y₃₂ y₃₃ =
      {P | (∃ y₁₁ y₂₁ y₃₁ : F, P.1 = cyclicSubmodule 1 (mkLower3 y₁₁ y₂₁ 0 y₃₁ y₃₂ y₃₃)) ∨
        ∃ x₂₁ x₃₁ : F,
          P.1 = cyclicSubmodule (mkLower3 0 x₂₁ 1 x₃₁ 0 1) (mkLower3 1 0 0 0 y₃₂ y₃₃)} := rfl
@[simp, grind =] theorem mem_orderThreeProjLineFirstSubset1_iff {y₃₂ y₃₃ : F}
    {P : OrderThreeProj F} :
    P ∈ orderThreeProjLineFirstSubset1 y₃₂ y₃₃ ↔
      (∃ y₁₁ y₂₁ y₃₁ : F, P.1 = cyclicSubmodule 1 (mkLower3 y₁₁ y₂₁ 0 y₃₁ y₃₂ y₃₃)) ∨
        ∃ x₂₁ x₃₁ : F,
          P.1 = cyclicSubmodule (mkLower3 0 x₂₁ 1 x₃₁ 0 1) (mkLower3 1 0 0 0 y₃₂ y₃₃) := Iff.rfl

/-- The `y₃₂`-parameterized `q`-family of canonical subsets in the first point set of
`ℙ(T_3(F))`. -/
@[expose] def orderThreeProjLineFirstSubset2 (y₃₂ : F) : Set (OrderThreeProj F) :=
  {P | (∃ y₁₁ y₂₁ y₃₁ : F,
      P.1 = cyclicSubmodule (mkLower3 1 0 1 0 0 0) (mkLower3 y₁₁ y₂₁ 0 y₃₁ y₃₂ 1)) ∨
    ∃ x₂₁ x₃₁ : F, P.1 = cyclicSubmodule (mkLower3 0 x₂₁ 1 x₃₁ 0 0) (mkLower3 1 0 0 0 y₃₂ 1)}
theorem orderThreeProjLineFirstSubset2_def (y₃₂ : F) :
    orderThreeProjLineFirstSubset2 y₃₂ =
      {P | (∃ y₁₁ y₂₁ y₃₁ : F,
          P.1 = cyclicSubmodule (mkLower3 1 0 1 0 0 0) (mkLower3 y₁₁ y₂₁ 0 y₃₁ y₃₂ 1)) ∨
        ∃ x₂₁ x₃₁ : F,
          P.1 = cyclicSubmodule (mkLower3 0 x₂₁ 1 x₃₁ 0 0) (mkLower3 1 0 0 0 y₃₂ 1)} := rfl
@[simp, grind =] theorem mem_orderThreeProjLineFirstSubset2_iff {y₃₂ : F}
    {P : OrderThreeProj F} :
    P ∈ orderThreeProjLineFirstSubset2 y₃₂ ↔
      (∃ y₁₁ y₂₁ y₃₁ : F,
        P.1 = cyclicSubmodule (mkLower3 1 0 1 0 0 0) (mkLower3 y₁₁ y₂₁ 0 y₃₁ y₃₂ 1)) ∨
      ∃ x₂₁ x₃₁ : F,
        P.1 = cyclicSubmodule (mkLower3 0 x₂₁ 1 x₃₁ 0 0) (mkLower3 1 0 0 0 y₃₂ 1) := Iff.rfl

/-- The `(x₃₂, x₃₃)`-parameterized `q²`-family of canonical subsets in the `k`-point set of
`ℙ(T_3(F))`. -/
@[expose] def orderThreeProjLineParamSubset1 (k x₃₂ x₃₃ : F) : Set (OrderThreeProj F) :=
  {P | (∃ x₁₁ x₂₁ x₃₁ : F, P.1 = cyclicSubmodule (mkLower3 x₁₁ x₂₁ k x₃₁ x₃₂ x₃₃) 1) ∨
    ∃ y₂₁ y₃₁ : F, P.1 = cyclicSubmodule (mkLower3 1 0 k 0 x₃₂ x₃₃) (mkLower3 0 y₂₁ 1 y₃₁ 0 1)}
theorem orderThreeProjLineParamSubset1_def (k x₃₂ x₃₃ : F) :
    orderThreeProjLineParamSubset1 k x₃₂ x₃₃ =
      {P | (∃ x₁₁ x₂₁ x₃₁ : F, P.1 = cyclicSubmodule (mkLower3 x₁₁ x₂₁ k x₃₁ x₃₂ x₃₃) 1) ∨
        ∃ y₂₁ y₃₁ : F,
          P.1 = cyclicSubmodule (mkLower3 1 0 k 0 x₃₂ x₃₃) (mkLower3 0 y₂₁ 1 y₃₁ 0 1)} := rfl
@[simp, grind =] theorem mem_orderThreeProjLineParamSubset1_iff {k x₃₂ x₃₃ : F}
    {P : OrderThreeProj F} :
    P ∈ orderThreeProjLineParamSubset1 k x₃₂ x₃₃ ↔
      (∃ x₁₁ x₂₁ x₃₁ : F, P.1 = cyclicSubmodule (mkLower3 x₁₁ x₂₁ k x₃₁ x₃₂ x₃₃) 1) ∨
        ∃ y₂₁ y₃₁ : F,
          P.1 = cyclicSubmodule (mkLower3 1 0 k 0 x₃₂ x₃₃) (mkLower3 0 y₂₁ 1 y₃₁ 0 1) := Iff.rfl

/-- The `x₃₂`-parameterized `q`-family of canonical subsets in the `k`-point set of
`ℙ(T_3(F))`. -/
@[expose] def orderThreeProjLineParamSubset2 (k x₃₂ : F) : Set (OrderThreeProj F) :=
  {P | (∃ x₁₁ x₂₁ x₃₁ : F,
      P.1 = cyclicSubmodule (mkLower3 x₁₁ x₂₁ k x₃₁ x₃₂ 1) (mkLower3 1 0 1 0 0 0)) ∨
    ∃ y₂₁ y₃₁ : F, P.1 = cyclicSubmodule (mkLower3 1 0 k 0 x₃₂ 1) (mkLower3 0 y₂₁ 1 y₃₁ 0 0)}
theorem orderThreeProjLineParamSubset2_def (k x₃₂ : F) :
    orderThreeProjLineParamSubset2 k x₃₂ =
      {P | (∃ x₁₁ x₂₁ x₃₁ : F,
          P.1 = cyclicSubmodule (mkLower3 x₁₁ x₂₁ k x₃₁ x₃₂ 1) (mkLower3 1 0 1 0 0 0)) ∨
        ∃ y₂₁ y₃₁ : F,
          P.1 = cyclicSubmodule (mkLower3 1 0 k 0 x₃₂ 1) (mkLower3 0 y₂₁ 1 y₃₁ 0 0)} := rfl
@[simp, grind =] theorem mem_orderThreeProjLineParamSubset2_iff {k x₃₂ : F}
    {P : OrderThreeProj F} :
    P ∈ orderThreeProjLineParamSubset2 k x₃₂ ↔
      (∃ x₁₁ x₂₁ x₃₁ : F,
        P.1 = cyclicSubmodule (mkLower3 x₁₁ x₂₁ k x₃₁ x₃₂ 1) (mkLower3 1 0 1 0 0 0)) ∨
      ∃ y₂₁ y₃₁ : F,
        P.1 = cyclicSubmodule (mkLower3 1 0 k 0 x₃₂ 1) (mkLower3 0 y₂₁ 1 y₃₁ 0 0) := Iff.rfl

variable (F) in
/-- The first canonical point set of `ℙ(T_3(F))`. -/
@[expose] def orderThreeProjLineFirstSet : Set (OrderThreeProj F) :=
  (⋃ y₃₂ : F, ⋃ y₃₃ : F, orderThreeProjLineFirstSubset1 y₃₂ y₃₃) ∪
    (⋃ y₃₂ : F, orderThreeProjLineFirstSubset2 y₃₂)
variable (F) in
theorem orderThreeProjLineFirstSet_def :
    orderThreeProjLineFirstSet F =
      (⋃ y₃₂ : F, ⋃ y₃₃ : F, orderThreeProjLineFirstSubset1 y₃₂ y₃₃) ∪
        (⋃ y₃₂ : F, orderThreeProjLineFirstSubset2 y₃₂) := rfl
@[simp, grind =] theorem mem_orderThreeProjLineFirstSet_iff {P : OrderThreeProj F} :
    P ∈ orderThreeProjLineFirstSet F ↔
      (∃ y₃₂ y₃₃ : F, P ∈ orderThreeProjLineFirstSubset1 y₃₂ y₃₃) ∨
        ∃ y₃₂ : F, P ∈ orderThreeProjLineFirstSubset2 y₃₂ := by
  simp [orderThreeProjLineFirstSet_def]

/-- The `k`-parameterized canonical point set of `ℙ(T_3(F))`. -/
@[expose] def orderThreeProjLineParamSet (k : F) : Set (OrderThreeProj F) :=
  (⋃ x₃₂ : F, ⋃ x₃₃ : F, orderThreeProjLineParamSubset1 k x₃₂ x₃₃) ∪
    (⋃ x₃₂ : F, orderThreeProjLineParamSubset2 k x₃₂)
theorem orderThreeProjLineParamSet_def (k : F) :
    orderThreeProjLineParamSet k =
      (⋃ x₃₂ : F, ⋃ x₃₃ : F, orderThreeProjLineParamSubset1 k x₃₂ x₃₃) ∪
        (⋃ x₃₂ : F, orderThreeProjLineParamSubset2 k x₃₂) := rfl
@[simp, grind =] theorem mem_orderThreeProjLineParamSet_iff {k : F} {P : OrderThreeProj F} :
    P ∈ orderThreeProjLineParamSet k ↔
      (∃ x₃₂ x₃₃ : F, P ∈ orderThreeProjLineParamSubset1 k x₃₂ x₃₃) ∨
        ∃ x₃₂ : F, P ∈ orderThreeProjLineParamSubset2 k x₃₂ := by
  simp [orderThreeProjLineParamSet_def]

/-- Canonical generating-pair predicate on `(X, Y)` in `T_3(F)`, consisting of the eight normalized
unimodular pair forms of the canonical point subsets. -/
@[expose] def IsOrderThreeCanonicalUnimodularPair (X Y : OrderThreeMat F) : Prop :=
  (∃ y₁₁ y₂₁ y₃₁ y₃₂ y₃₃ : F, X = 1 ∧ Y = mkLower3 y₁₁ y₂₁ 0 y₃₁ y₃₂ y₃₃) ∨
  (∃ x₂₁ x₃₁ y₃₂ y₃₃ : F, X = mkLower3 0 x₂₁ 1 x₃₁ 0 1 ∧ Y = mkLower3 1 0 0 0 y₃₂ y₃₃) ∨
  (∃ y₁₁ y₂₁ y₃₁ y₃₂ : F, X = mkLower3 1 0 1 0 0 0 ∧ Y = mkLower3 y₁₁ y₂₁ 0 y₃₁ y₃₂ 1) ∨
  (∃ x₂₁ x₃₁ y₃₂ : F, X = mkLower3 0 x₂₁ 1 x₃₁ 0 0 ∧ Y = mkLower3 1 0 0 0 y₃₂ 1) ∨
  (∃ k x₁₁ x₂₁ x₃₁ x₃₂ x₃₃ : F, X = mkLower3 x₁₁ x₂₁ k x₃₁ x₃₂ x₃₃ ∧ Y = 1) ∨
  (∃ k x₃₂ x₃₃ y₂₁ y₃₁ : F, X = mkLower3 1 0 k 0 x₃₂ x₃₃ ∧ Y = mkLower3 0 y₂₁ 1 y₃₁ 0 1) ∨
  (∃ k x₁₁ x₂₁ x₃₁ x₃₂ : F, X = mkLower3 x₁₁ x₂₁ k x₃₁ x₃₂ 1 ∧ Y = mkLower3 1 0 1 0 0 0) ∨
  (∃ k x₃₂ y₂₁ y₃₁ : F, X = mkLower3 1 0 k 0 x₃₂ 1 ∧ Y = mkLower3 0 y₂₁ 1 y₃₁ 0 0)
theorem isOrderThreeCanonicalUnimodularPair_def (X Y : OrderThreeMat F) :
    IsOrderThreeCanonicalUnimodularPair X Y =
      ((∃ y₁₁ y₂₁ y₃₁ y₃₂ y₃₃ : F, X = 1 ∧ Y = mkLower3 y₁₁ y₂₁ 0 y₃₁ y₃₂ y₃₃) ∨
      (∃ x₂₁ x₃₁ y₃₂ y₃₃ : F, X = mkLower3 0 x₂₁ 1 x₃₁ 0 1 ∧ Y = mkLower3 1 0 0 0 y₃₂ y₃₃) ∨
      (∃ y₁₁ y₂₁ y₃₁ y₃₂ : F, X = mkLower3 1 0 1 0 0 0 ∧ Y = mkLower3 y₁₁ y₂₁ 0 y₃₁ y₃₂ 1) ∨
      (∃ x₂₁ x₃₁ y₃₂ : F, X = mkLower3 0 x₂₁ 1 x₃₁ 0 0 ∧ Y = mkLower3 1 0 0 0 y₃₂ 1) ∨
      (∃ k x₁₁ x₂₁ x₃₁ x₃₂ x₃₃ : F, X = mkLower3 x₁₁ x₂₁ k x₃₁ x₃₂ x₃₃ ∧ Y = 1) ∨
      (∃ k x₃₂ x₃₃ y₂₁ y₃₁ : F, X = mkLower3 1 0 k 0 x₃₂ x₃₃ ∧ Y = mkLower3 0 y₂₁ 1 y₃₁ 0 1) ∨
      (∃ k x₁₁ x₂₁ x₃₁ x₃₂ : F, X = mkLower3 x₁₁ x₂₁ k x₃₁ x₃₂ 1 ∧ Y = mkLower3 1 0 1 0 0 0) ∨
      (∃ k x₃₂ y₂₁ y₃₁ : F, X = mkLower3 1 0 k 0 x₃₂ 1 ∧ Y = mkLower3 0 y₂₁ 1 y₃₁ 0 0)) := rfl
@[simp, grind =] theorem isOrderThreeCanonicalUnimodularPair_iff {X Y : OrderThreeMat F} :
    IsOrderThreeCanonicalUnimodularPair X Y ↔
      (∃ y₁₁ y₂₁ y₃₁ y₃₂ y₃₃ : F, X = 1 ∧ Y = mkLower3 y₁₁ y₂₁ 0 y₃₁ y₃₂ y₃₃) ∨
      (∃ x₂₁ x₃₁ y₃₂ y₃₃ : F, X = mkLower3 0 x₂₁ 1 x₃₁ 0 1 ∧ Y = mkLower3 1 0 0 0 y₃₂ y₃₃) ∨
      (∃ y₁₁ y₂₁ y₃₁ y₃₂ : F, X = mkLower3 1 0 1 0 0 0 ∧ Y = mkLower3 y₁₁ y₂₁ 0 y₃₁ y₃₂ 1) ∨
      (∃ x₂₁ x₃₁ y₃₂ : F, X = mkLower3 0 x₂₁ 1 x₃₁ 0 0 ∧ Y = mkLower3 1 0 0 0 y₃₂ 1) ∨
      (∃ k x₁₁ x₂₁ x₃₁ x₃₂ x₃₃ : F, X = mkLower3 x₁₁ x₂₁ k x₃₁ x₃₂ x₃₃ ∧ Y = 1) ∨
      (∃ k x₃₂ x₃₃ y₂₁ y₃₁ : F, X = mkLower3 1 0 k 0 x₃₂ x₃₃ ∧ Y = mkLower3 0 y₂₁ 1 y₃₁ 0 1) ∨
      (∃ k x₁₁ x₂₁ x₃₁ x₃₂ : F, X = mkLower3 x₁₁ x₂₁ k x₃₁ x₃₂ 1 ∧ Y = mkLower3 1 0 1 0 0 0) ∨
      (∃ k x₃₂ y₂₁ y₃₁ : F, X = mkLower3 1 0 k 0 x₃₂ 1 ∧ Y = mkLower3 0 y₂₁ 1 y₃₁ 0 0) := Iff.rfl

/-- Relation on `ℙ(T_3(F))` stating that two points belong to the same canonical point set. -/
@[expose] def OrderThreeSamePointSet (P Q : OrderThreeProj F) : Prop :=
  (P ∈ orderThreeProjLineFirstSet F ∧ Q ∈ orderThreeProjLineFirstSet F) ∨
    ∃ k : F, P ∈ orderThreeProjLineParamSet k ∧ Q ∈ orderThreeProjLineParamSet k
theorem orderThreeSamePointSet_def (P Q : OrderThreeProj F) :
    OrderThreeSamePointSet P Q =
      ((P ∈ orderThreeProjLineFirstSet F ∧ Q ∈ orderThreeProjLineFirstSet F) ∨
        ∃ k : F, P ∈ orderThreeProjLineParamSet k ∧ Q ∈ orderThreeProjLineParamSet k) := rfl
@[simp, grind =] theorem orderThreeSamePointSet_iff {P Q : OrderThreeProj F} :
    OrderThreeSamePointSet P Q ↔
      (P ∈ orderThreeProjLineFirstSet F ∧ Q ∈ orderThreeProjLineFirstSet F) ∨
        ∃ k : F, P ∈ orderThreeProjLineParamSet k ∧ Q ∈ orderThreeProjLineParamSet k := Iff.rfl

/-- Relation on `ℙ(T_3(F))` stating that two points belong to the same canonical point subset. -/
@[expose] def OrderThreeSamePointSubset (P Q : OrderThreeProj F) : Prop :=
  (∃ y₃₂ y₃₃ : F,
    P ∈ orderThreeProjLineFirstSubset1 y₃₂ y₃₃ ∧ Q ∈ orderThreeProjLineFirstSubset1 y₃₂ y₃₃) ∨
  (∃ y₃₂ : F, P ∈ orderThreeProjLineFirstSubset2 y₃₂ ∧ Q ∈ orderThreeProjLineFirstSubset2 y₃₂) ∨
  (∃ k x₃₂ x₃₃ : F,
    P ∈ orderThreeProjLineParamSubset1 k x₃₂ x₃₃ ∧ Q ∈ orderThreeProjLineParamSubset1 k x₃₂ x₃₃) ∨
  (∃ k x₃₂ : F, P ∈ orderThreeProjLineParamSubset2 k x₃₂ ∧ Q ∈ orderThreeProjLineParamSubset2 k x₃₂)
theorem orderThreeSamePointSubset_def (P Q : OrderThreeProj F) :
    OrderThreeSamePointSubset P Q =
      ((∃ y₃₂ y₃₃ : F,
        P ∈ orderThreeProjLineFirstSubset1 y₃₂ y₃₃ ∧ Q ∈ orderThreeProjLineFirstSubset1 y₃₂ y₃₃) ∨
      (∃ y₃₂ : F, P ∈ orderThreeProjLineFirstSubset2 y₃₂ ∧ Q ∈ orderThreeProjLineFirstSubset2 y₃₂) ∨
      (∃ k x₃₂ x₃₃ : F,
        P ∈ orderThreeProjLineParamSubset1 k x₃₂ x₃₃ ∧
          Q ∈ orderThreeProjLineParamSubset1 k x₃₂ x₃₃) ∨
      (∃ k x₃₂ : F,
        P ∈ orderThreeProjLineParamSubset2 k x₃₂ ∧ Q ∈ orderThreeProjLineParamSubset2 k x₃₂)) := rfl
@[simp, grind =] theorem orderThreeSamePointSubset_iff {P Q : OrderThreeProj F} :
    OrderThreeSamePointSubset P Q ↔
      (∃ y₃₂ y₃₃ : F,
        P ∈ orderThreeProjLineFirstSubset1 y₃₂ y₃₃ ∧ Q ∈ orderThreeProjLineFirstSubset1 y₃₂ y₃₃) ∨
      (∃ y₃₂ : F, P ∈ orderThreeProjLineFirstSubset2 y₃₂ ∧ Q ∈ orderThreeProjLineFirstSubset2 y₃₂) ∨
      (∃ k x₃₂ x₃₃ : F,
        P ∈ orderThreeProjLineParamSubset1 k x₃₂ x₃₃ ∧
          Q ∈ orderThreeProjLineParamSubset1 k x₃₂ x₃₃) ∨
      (∃ k x₃₂ : F,
        P ∈ orderThreeProjLineParamSubset2 k x₃₂ ∧ Q ∈ orderThreeProjLineParamSubset2 k x₃₂) :=
  Iff.rfl

/-- Unified index family enumerating all `(q + 1)(q² + q)` canonical subsets of `ℙ(T_3(F))`. -/
@[expose] def orderThreeProjLineSubsetFamily :
    ((F × F) ⊕ F) ⊕ ((F × F × F) ⊕ (F × F)) → Set (OrderThreeProj F)
  | Sum.inl (Sum.inl (y₃₂, y₃₃)) => orderThreeProjLineFirstSubset1 y₃₂ y₃₃
  | Sum.inl (Sum.inr y₃₂) => orderThreeProjLineFirstSubset2 y₃₂
  | Sum.inr (Sum.inl (k, x₃₂, x₃₃)) => orderThreeProjLineParamSubset1 k x₃₂ x₃₃
  | Sum.inr (Sum.inr (k, x₃₂)) => orderThreeProjLineParamSubset2 k x₃₂
@[simp, grind =] theorem orderThreeProjLineSubsetFamily_inl_inl (y₃₂ y₃₃ : F) :
    orderThreeProjLineSubsetFamily (Sum.inl (Sum.inl (y₃₂, y₃₃))) =
      orderThreeProjLineFirstSubset1 y₃₂ y₃₃ := rfl
@[simp, grind =] theorem orderThreeProjLineSubsetFamily_inl_inr (y₃₂ : F) :
    orderThreeProjLineSubsetFamily (Sum.inl (Sum.inr y₃₂)) =
      orderThreeProjLineFirstSubset2 y₃₂ := rfl
@[simp, grind =] theorem orderThreeProjLineSubsetFamily_inr_inl (k x₃₂ x₃₃ : F) :
    orderThreeProjLineSubsetFamily (Sum.inr (Sum.inl (k, x₃₂, x₃₃))) =
      orderThreeProjLineParamSubset1 k x₃₂ x₃₃ := rfl
@[simp, grind =] theorem orderThreeProjLineSubsetFamily_inr_inr (k x₃₂ : F) :
    orderThreeProjLineSubsetFamily (Sum.inr (Sum.inr (k, x₃₂))) =
      orderThreeProjLineParamSubset2 k x₃₂ := rfl

end RingDefs

/-! ### 2. Entry characterizations, equivalences, and subset partition over a field -/

section ProjLineField

section BotBlockHelpers

variable {R : Type*} [Ring R]

private def botBlock2RingHom : (OrderThreeMat R) →+* TernionRing R where
  toFun X := mkLower2 (X.1 1 1) (X.1 2 1) (X.1 2 2)
  map_one' := by rw [← mkLower3_one]; simp
  map_mul' X Y := by
    conv_lhs => rw [eq_mkLower3 X, eq_mkLower3 Y]
    simp
  map_zero' := by rw [← mkLower3_zero]; simp
  map_add' X Y := by
    conv_lhs => rw [eq_mkLower3 X, eq_mkLower3 Y]
    simp

@[simp] private lemma botBlock2RingHom_apply (X : OrderThreeMat R) :
    botBlock2RingHom X = mkLower2 (X.1 1 1) (X.1 2 1) (X.1 2 2) := rfl
private def liftBot2 (c₁ c₂ c₃ : R) (Z : TernionRing R) : OrderThreeMat R :=
  mkLower3 c₁ c₂ (Z.1 0 0) c₃ (Z.1 1 0) (Z.1 1 1)
@[simp] private lemma liftBot2_mkLower2 (c₁ c₂ c₃ a₁₁ a₂₁ a₂₂ : R) :
    liftBot2 c₁ c₂ c₃ (mkLower2 a₁₁ a₂₁ a₂₂) = mkLower3 c₁ c₂ a₁₁ c₃ a₂₁ a₂₂ := rfl
@[simp] private lemma liftBot2_one (c₁ c₂ c₃ : R) :
    liftBot2 c₁ c₂ c₃ 1 = mkLower3 c₁ c₂ 1 c₃ 0 1 := by rw [← mkLower2_one]; rfl
private lemma botBlock2_liftBot2 (c₁ c₂ c₃ : R) (Z : TernionRing R) :
    botBlock2RingHom (liftBot2 c₁ c₂ c₃ Z) = Z := by
  dsimp only [liftBot2]; rw [botBlock2RingHom_apply]; exact (eq_mkLower2 Z).symm
private lemma eq_liftBot2 (X : OrderThreeMat R) :
    X = liftBot2 (X.1 0 0) (X.1 1 0) (X.1 2 0) (botBlock2RingHom X) := eq_mkLower3 X
private lemma isUnimodularPair_mkLower3_iff {x₁₁ x₂₁ x₂₂ x₃₁ x₃₂ x₃₃ y₁₁ y₂₁ y₂₂ y₃₁ y₃₂ y₃₃ : R} :
    IsUnimodularPair (mkLower3 x₁₁ x₂₁ x₂₂ x₃₁ x₃₂ x₃₃) (mkLower3 y₁₁ y₂₁ y₂₂ y₃₁ y₃₂ y₃₃) ↔
      (x₁₁ ≠ 0 ∨ y₁₁ ≠ 0) ∧ (x₂₂ ≠ 0 ∨ y₂₂ ≠ 0) ∧ (x₃₃ ≠ 0 ∨ y₃₃ ≠ 0) := by
  rw [isUnimodularPair_iff]
  refine ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2⟩,
    fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> simpa⟩
private lemma isUnimodularPair_liftBot2 (c₁ c₂ c₃ d₁ d₂ d₃ : R) {X₀ Y₀ : TernionRing R}
    (htop : c₁ ≠ 0 ∨ d₁ ≠ 0) (hbot : IsUnimodularPair X₀ Y₀) :
    IsUnimodularPair (liftBot2 c₁ c₂ c₃ X₀) (liftBot2 d₁ d₂ d₃ Y₀) := by
  dsimp only [liftBot2]; rw [isUnimodularPair_mkLower3_iff]
  exact ⟨htop, by simpa using hbot 0, by simpa using hbot 1⟩

end BotBlockHelpers

variable {F : Type*} [Field F]

private lemma liftUnit_mul_liftBot2_col0 {u₁₁ : F} (hu₁₁ : u₁₁ ≠ 0) (u₂₁ u₃₁ : F)
    (v : (TernionRing F)ˣ) (Z : TernionRing F) :
    ∃ u : (OrderThreeMat F)ˣ, u.1.1 0 0 = u₁₁ ∧ botBlock2RingHom u.1 = v.1 ∧
      u.1 * liftBot2 1 0 0 Z = liftBot2 u₁₁ u₂₁ u₃₁ (v.1 * Z) := by
  have hv : IsUnit v.1 := v.isUnit
  rw [eq_mkLower2 v.1, isUnit_mkLower2_iff] at hv
  have hu : IsUnit (liftBot2 u₁₁ u₂₁ u₃₁ v.1) := by
    dsimp only [liftBot2]; rw [isUnit_mkLower3_iff]; exact ⟨hu₁₁.isUnit, hv.1, hv.2⟩
  refine ⟨hu.unit, ?_, ?_, ?_⟩
  · change (liftBot2 u₁₁ u₂₁ u₃₁ v.1).1 0 0 = u₁₁; simp [liftBot2]
  · change botBlock2RingHom (liftBot2 u₁₁ u₂₁ u₃₁ v.1) = v.1
    exact botBlock2_liftBot2 u₁₁ u₂₁ u₃₁ v.1
  · change liftBot2 u₁₁ u₂₁ u₃₁ v.1 * liftBot2 1 0 0 Z = liftBot2 u₁₁ u₂₁ u₃₁ (v.1 * Z)
    conv_lhs => rw [eq_mkLower2 v.1, eq_mkLower2 Z]
    conv_rhs => rw [eq_mkLower2 v.1, eq_mkLower2 Z]
    simp

private lemma firstFiber_iff {X Y : OrderThreeMat F} (hXY : IsUnimodularPair X Y)
    {X₀ Y₀ : TernionRing F} :
    ((∃ y₁₁ y₂₁ y₃₁ : F,
        cyclicSubmodule X Y = cyclicSubmodule (liftBot2 1 0 0 X₀) (liftBot2 y₁₁ y₂₁ y₃₁ Y₀)) ∨
      ∃ x₂₁ x₃₁ : F,
        cyclicSubmodule X Y = cyclicSubmodule (liftBot2 0 x₂₁ x₃₁ X₀) (liftBot2 1 0 0 Y₀)) ↔
      ∃ v : (TernionRing F)ˣ,
        botBlock2RingHom X = v.1 * X₀ ∧ botBlock2RingHom Y = v.1 * Y₀ := by
  constructor
  · rintro (⟨y₁₁, y₂₁, y₃₁, heq⟩ | ⟨x₂₁, x₃₁, heq⟩) <;>
      (obtain ⟨u, huX, huY⟩ := (cyclicSubmodule_eq_iff_of_isUnimodularPair hXY).mp heq.symm
       refine ⟨(Units.map botBlock2RingHom.toMonoidHom u)⁻¹, ?_, ?_⟩
       · have h1 := congrArg botBlock2RingHom huX; rw [map_mul, botBlock2_liftBot2] at h1
         exact (Units.eq_inv_mul_iff_mul_eq (Units.map botBlock2RingHom.toMonoidHom u)).mpr h1.symm
       · have h1 := congrArg botBlock2RingHom huY; rw [map_mul, botBlock2_liftBot2] at h1
         exact (Units.eq_inv_mul_iff_mul_eq (Units.map botBlock2RingHom.toMonoidHom u)).mpr h1.symm)
  · rintro ⟨v, hvX, hvY⟩
    by_cases hx00 : X.1 0 0 = 0
    · have hy00 : Y.1 0 0 ≠ 0 := (hXY 0).resolve_left (not_not.mpr hx00)
      obtain ⟨u, hu00, huv, huY₀⟩ := liftUnit_mul_liftBot2_col0 hy00 (Y.1 1 0) (Y.1 2 0) v Y₀
      have huY : u.1 * liftBot2 1 0 0 Y₀ = Y := by rw [huY₀, ← hvY]; exact (eq_liftBot2 Y).symm
      let X' := u⁻¹.1 * X
      have hX'00 : X'.1 0 0 = 0 := by
        have h1 : (u.1 * X').1 0 0 = X.1 0 0 := by simp [X']
        conv_lhs at h1 => rw [eq_mkLower3 u.1, eq_mkLower3 X']; simp
        exact (mul_eq_zero.mp (h1.trans hx00)).resolve_left (hu00 ▸ hy00)
      have hX'bot : botBlock2RingHom X' = X₀ := by
        have h1 : botBlock2RingHom (u.1 * X') = botBlock2RingHom X := by simp [X']
        rw [map_mul, huv, hvX] at h1; exact v.mul_right_inj.mp h1
      have hX'eq : X' = liftBot2 0 (X'.1 1 0) (X'.1 2 0) X₀ := by
        conv_lhs => rw [eq_liftBot2 X', hX'00, hX'bot]
      refine Or.inr ⟨X'.1 1 0, X'.1 2 0, ?_⟩; rw [← hX'eq, ← huY]
      simpa [X', ← mul_assoc] using (cyclicSubmodule_unit_mul u X' (liftBot2 1 0 0 Y₀))
    · obtain ⟨u, _, huv, huX₀⟩ := liftUnit_mul_liftBot2_col0 hx00 (X.1 1 0) (X.1 2 0) v X₀
      have huX : u.1 * liftBot2 1 0 0 X₀ = X := by rw [huX₀, ← hvX]; exact (eq_liftBot2 X).symm
      let Y' := u⁻¹.1 * Y
      have hY'bot : botBlock2RingHom Y' = Y₀ := by
        have h1 : botBlock2RingHom (u.1 * Y') = botBlock2RingHom Y := by simp [Y']
        rw [map_mul, huv, hvY] at h1; exact v.mul_right_inj.mp h1
      have hY'eq : Y' = liftBot2 (Y'.1 0 0) (Y'.1 1 0) (Y'.1 2 0) Y₀ := by
        conv_lhs => rw [eq_liftBot2 Y', hY'bot]
      refine Or.inl ⟨Y'.1 0 0, Y'.1 1 0, Y'.1 2 0, ?_⟩; rw [← hY'eq, ← huX]
      simpa [Y', ← mul_assoc] using (cyclicSubmodule_unit_mul u (liftBot2 1 0 0 X₀) Y')

private lemma cyclicSubmodule_swap_eq_iff {A B C D : OrderThreeMat F} :
    cyclicSubmodule A B = cyclicSubmodule C D ↔ cyclicSubmodule B A = cyclicSubmodule D C := by
  have hle {P Q X Y : OrderThreeMat F} (h : cyclicSubmodule P Q ≤ cyclicSubmodule X Y) :
      cyclicSubmodule Q P ≤ cyclicSubmodule Y X := by
    obtain ⟨U, h1, h2⟩ := cyclicSubmodule_le_iff.mp h; exact cyclicSubmodule_le_iff.mpr ⟨U, h2, h1⟩
  exact ⟨fun h ↦ le_antisymm (hle h.le) (hle h.symm.le),
    fun h ↦ le_antisymm (hle h.le) (hle h.symm.le)⟩

private lemma paramFiber_iff {X Y : OrderThreeMat F} (hXY : IsUnimodularPair X Y)
    {X₀ Y₀ : TernionRing F} :
    ((∃ x₁₁ x₂₁ x₃₁ : F,
        cyclicSubmodule X Y = cyclicSubmodule (liftBot2 x₁₁ x₂₁ x₃₁ X₀) (liftBot2 1 0 0 Y₀)) ∨
      ∃ y₂₁ y₃₁ : F,
        cyclicSubmodule X Y = cyclicSubmodule (liftBot2 1 0 0 X₀) (liftBot2 0 y₂₁ y₃₁ Y₀)) ↔
      ∃ v : (TernionRing F)ˣ,
        botBlock2RingHom X = v.1 * X₀ ∧ botBlock2RingHom Y = v.1 * Y₀ := by
  have hYX : IsUnimodularPair Y X := fun i ↦ (hXY i).symm
  simp_rw [cyclicSubmodule_swap_eq_iff (A := X) (B := Y)]
  rw [firstFiber_iff hYX]; exact exists_congr fun _ ↦ and_comm

private lemma stab_bot_first1 (y₃₂ y₃₃ : F) {v : (TernionRing F)ˣ}
    (hX : v.1 * 1 = 1) (_ : v.1 * mkLower2 0 y₃₂ y₃₃ = mkLower2 0 y₃₂ y₃₃) : v.1 = 1 := by
  simpa using hX
private lemma stab_bot_first2 (y₃₂ : F) {v : (TernionRing F)ˣ}
    (hX : v.1 * mkLower2 1 0 0 = mkLower2 1 0 0)
    (hY : v.1 * mkLower2 0 y₃₂ 1 = mkLower2 0 y₃₂ 1) : v.1 = 1 := by
  rw [eq_mkLower2 v.1] at hX hY ⊢; rw [mkLower2_mul, mkLower2_inj] at hX hY
  rw [← mkLower2_one, mkLower2_inj]
  exact ⟨by simpa using hX.1, by simpa using hX.2.1, by simpa using hY.2.2⟩
private lemma stab_bot_param1 (k x₃₂ x₃₃ : F) {v : (TernionRing F)ˣ}
    (_ : v.1 * mkLower2 k x₃₂ x₃₃ = mkLower2 k x₃₂ x₃₃) (hY : v.1 * 1 = 1) : v.1 = 1 := by
  simpa using hY
private lemma stab_bot_param2 (k x₃₂ : F) {v : (TernionRing F)ˣ}
    (hX : v.1 * mkLower2 k x₃₂ 1 = mkLower2 k x₃₂ 1)
    (hY : v.1 * mkLower2 1 0 0 = mkLower2 1 0 0) : v.1 = 1 := by
  rw [eq_mkLower2 v.1] at hX hY ⊢; rw [mkLower2_mul, mkLower2_inj] at hX hY
  rw [← mkLower2_one, mkLower2_inj]
  exact ⟨by simpa using hY.1, by simpa using hY.2.1, by simpa using hX.2.2⟩
private lemma eq_one_of_mul_liftBot2_col0 {U : OrderThreeMat F} {Z : TernionRing F}
    (hbot : botBlock2RingHom U = 1) (hcol : U * liftBot2 1 0 0 Z = liftBot2 1 0 0 Z) : U = 1 := by
  have hU : U = mkLower3 (U.1 0 0) (U.1 1 0) 1 (U.1 2 0) 0 1 := by
    have h := eq_liftBot2 U; rw [hbot, liftBot2_one] at h; exact h
  rw [hU] at hcol; dsimp only [liftBot2] at hcol; rw [mkLower3_mul, mkLower3_inj] at hcol
  rw [hU, ← mkLower3_one, mkLower3_inj]
  exact ⟨by simpa using hcol.1, by simpa using hcol.2.1, rfl,
    by simpa using hcol.2.2.2.1, rfl, rfl⟩
private lemma firstFiber_injective {X₀ Y₀ : TernionRing F} (hbot : IsUnimodularPair X₀ Y₀)
    (hstab : ∀ v : (TernionRing F)ˣ, v.1 * X₀ = X₀ → v.1 * Y₀ = Y₀ → v.1 = 1) :
    Function.Injective (Sum.elim
      (fun y : F × F × F ↦ cyclicSubmodule (liftBot2 1 0 0 X₀) (liftBot2 y.1 y.2.1 y.2.2 Y₀))
      (fun x : F × F ↦ cyclicSubmodule (liftBot2 0 x.1 x.2 X₀) (liftBot2 1 0 0 Y₀))) := by
  rintro (⟨y₁, y₂, y₃⟩ | ⟨x₂, x₃⟩) (⟨y₁', y₂', y₃'⟩ | ⟨x₂', x₃'⟩) heq
  · have hunim := isUnimodularPair_liftBot2 1 0 0 y₁' y₂' y₃' (Or.inl (one_ne_zero (α := F))) hbot
    obtain ⟨u, huX, huY⟩ := (cyclicSubmodule_eq_iff_of_isUnimodularPair hunim).mp heq
    have hv : botBlock2RingHom u.1 = 1 := hstab (Units.map botBlock2RingHom.toMonoidHom u)
      (by have h := (congrArg botBlock2RingHom huX).symm
          simp only [map_mul, botBlock2_liftBot2] at h; exact h)
      (by have h := (congrArg botBlock2RingHom huY).symm
          simp only [map_mul, botBlock2_liftBot2] at h; exact h)
    have hu1 : u.1 = 1 := eq_one_of_mul_liftBot2_col0 hv huX.symm
    rw [hu1, one_mul] at huY; dsimp only [liftBot2] at huY; rw [mkLower3_inj] at huY
    exact congrArg Sum.inl (Prod.ext huY.1 (Prod.ext huY.2.1 huY.2.2.2.1))
  · obtain ⟨_, huX, _⟩ := diag_proportional_of_cyclicSubmodule_eq heq 0
    exact False.elim (one_ne_zero (α := F) (by simpa [liftBot2] using huX.symm))
  · obtain ⟨_, huX, _⟩ := diag_proportional_of_cyclicSubmodule_eq heq.symm 0
    exact False.elim (one_ne_zero (α := F) (by simpa [liftBot2] using huX.symm))
  · have hunim := isUnimodularPair_liftBot2 0 x₂' x₃' 1 0 0 (Or.inr (one_ne_zero (α := F))) hbot
    obtain ⟨u, huX, huY⟩ := (cyclicSubmodule_eq_iff_of_isUnimodularPair hunim).mp heq
    have hv : botBlock2RingHom u.1 = 1 := hstab (Units.map botBlock2RingHom.toMonoidHom u)
      (by have h := (congrArg botBlock2RingHom huX).symm
          simp only [map_mul, botBlock2_liftBot2] at h; exact h)
      (by have h := (congrArg botBlock2RingHom huY).symm
          simp only [map_mul, botBlock2_liftBot2] at h; exact h)
    have hu1 : u.1 = 1 := eq_one_of_mul_liftBot2_col0 hv huY.symm
    rw [hu1, one_mul] at huX; dsimp only [liftBot2] at huX; rw [mkLower3_inj] at huX
    exact congrArg Sum.inr (Prod.ext huX.2.1 huX.2.2.2.1)
private lemma paramFiber_injective {X₀ Y₀ : TernionRing F} (hbot : IsUnimodularPair X₀ Y₀)
    (hstab : ∀ v : (TernionRing F)ˣ, v.1 * X₀ = X₀ → v.1 * Y₀ = Y₀ → v.1 = 1) :
    Function.Injective (Sum.elim
      (fun x : F × F × F ↦ cyclicSubmodule (liftBot2 x.1 x.2.1 x.2.2 X₀) (liftBot2 1 0 0 Y₀))
      (fun y : F × F ↦ cyclicSubmodule (liftBot2 1 0 0 X₀) (liftBot2 0 y.1 y.2 Y₀))) := by
  have hYX : IsUnimodularPair Y₀ X₀ := fun i ↦ (hbot i).symm
  have hstab' : ∀ v : (TernionRing F)ˣ, v.1 * Y₀ = Y₀ → v.1 * X₀ = X₀ → v.1 = 1 :=
    fun v hY hX ↦ hstab v hX hY
  rintro (x | y) (x' | y') heq <;>
    exact firstFiber_injective hYX hstab' (cyclicSubmodule_swap_eq_iff.mp heq)

/-- Entry characterization of membership in `orderThreeProjLineFirstSubset1 y₃₂ y₃₃`. -/
theorem mkPoint_mem_orderThreeProjLineFirstSubset1_iff {X Y : OrderThreeMat F}
    (hXY : IsUnimodularPair X Y) (y₃₂ y₃₃ : F) :
    LowerTriangularProjectiveLine.mkPoint hXY ∈ orderThreeProjLineFirstSubset1 y₃₂ y₃₃ ↔
      Y.1 1 1 = 0 ∧ X.1 2 2 ≠ 0 ∧ Y.1 2 1 = X.1 2 2 * y₃₂ ∧ Y.1 2 2 = X.1 2 2 * y₃₃ := by
  rw [mem_orderThreeProjLineFirstSubset1_iff, LowerTriangularProjectiveLine.coe_mkPoint]
  have hfib := firstFiber_iff hXY (X₀ := 1) (Y₀ := mkLower2 0 y₃₂ y₃₃)
  simp only [liftBot2_one, liftBot2_mkLower2, mkLower3_one (R := F)] at hfib
  rw [hfib]
  constructor
  · rintro ⟨v, hvX, hvY⟩
    rw [mul_one] at hvX
    have hv_unit := v.isUnit
    rw [← hvX, botBlock2RingHom_apply, isUnit_mkLower2_iff] at hv_unit
    rw [← hvX, botBlock2RingHom_apply, botBlock2RingHom_apply, mkLower2_mul, mkLower2_inj] at hvY
    exact ⟨by simpa using hvY.1, hv_unit.2.ne_zero, by simpa using hvY.2.1, hvY.2.2⟩
  · rintro ⟨hy11, hx22, hy21, hy22⟩
    have hx11 : X.1 1 1 ≠ 0 := (hXY 1).resolve_right (not_not.mpr hy11)
    have hv : IsUnit (botBlock2RingHom X) := by
      rw [botBlock2RingHom_apply, isUnit_mkLower2_iff]; exact ⟨hx11.isUnit, hx22.isUnit⟩
    refine ⟨hv.unit, (mul_one _).symm, ?_⟩
    change botBlock2RingHom Y = botBlock2RingHom X * mkLower2 0 y₃₂ y₃₃
    rw [botBlock2RingHom_apply, botBlock2RingHom_apply, mkLower2_mul, mkLower2_inj]
    exact ⟨by simp [hy11], by simp [hy21], hy22⟩

/-- Entry characterization of membership in `orderThreeProjLineFirstSubset2 y₃₂`. -/
theorem mkPoint_mem_orderThreeProjLineFirstSubset2_iff {X Y : OrderThreeMat F}
    (hXY : IsUnimodularPair X Y) (y₃₂ : F) :
    LowerTriangularProjectiveLine.mkPoint hXY ∈ orderThreeProjLineFirstSubset2 y₃₂ ↔
      Y.1 1 1 = 0 ∧ X.1 2 2 = 0 ∧ Y.1 2 1 = Y.1 2 2 * y₃₂ := by
  rw [mem_orderThreeProjLineFirstSubset2_iff, LowerTriangularProjectiveLine.coe_mkPoint]
  have hfib := firstFiber_iff hXY (X₀ := mkLower2 1 0 0) (Y₀ := mkLower2 0 y₃₂ 1)
  simp only [liftBot2_mkLower2] at hfib
  rw [hfib]
  constructor
  · rintro ⟨v, hvX, hvY⟩
    rw [eq_mkLower2 v.1, botBlock2RingHom_apply, mkLower2_mul, mkLower2_inj] at hvX hvY
    refine ⟨by simpa using hvY.1, by simpa using hvX.2.2, ?_⟩
    have hv11 : v.1.1 1 1 = Y.1 2 2 := by simpa using hvY.2.2.symm
    simpa [hv11] using hvY.2.1
  · rintro ⟨hy11, hx22, hy21⟩
    have hx11 : X.1 1 1 ≠ 0 := (hXY 1).resolve_right (not_not.mpr hy11)
    have hy22 : Y.1 2 2 ≠ 0 := (hXY 2).resolve_left (not_not.mpr hx22)
    have hv : IsUnit (mkLower2 (X.1 1 1) (X.1 2 1) (Y.1 2 2)) :=
      isUnit_mkLower2_iff.mpr ⟨hx11.isUnit, hy22.isUnit⟩
    refine ⟨hv.unit, ?_, ?_⟩
    · change botBlock2RingHom X = mkLower2 (X.1 1 1) (X.1 2 1) (Y.1 2 2) * mkLower2 1 0 0
      rw [botBlock2RingHom_apply, mkLower2_mul, mkLower2_inj]
      exact ⟨by ring, by ring, by simp [hx22]⟩
    · change botBlock2RingHom Y = mkLower2 (X.1 1 1) (X.1 2 1) (Y.1 2 2) * mkLower2 0 y₃₂ 1
      rw [botBlock2RingHom_apply, mkLower2_mul, mkLower2_inj]
      exact ⟨by simp [hy11], by simp [hy21], by ring⟩

/-- Entry characterization of membership in `orderThreeProjLineParamSubset1 k x₃₂ x₃₃`. -/
theorem mkPoint_mem_orderThreeProjLineParamSubset1_iff {X Y : OrderThreeMat F}
    (hXY : IsUnimodularPair X Y) (k x₃₂ x₃₃ : F) :
    LowerTriangularProjectiveLine.mkPoint hXY ∈ orderThreeProjLineParamSubset1 k x₃₂ x₃₃ ↔
      Y.1 1 1 ≠ 0 ∧ Y.1 2 2 ≠ 0 ∧ X.1 1 1 = Y.1 1 1 * k ∧
        X.1 2 1 = Y.1 2 1 * k + Y.1 2 2 * x₃₂ ∧ X.1 2 2 = Y.1 2 2 * x₃₃ := by
  rw [mem_orderThreeProjLineParamSubset1_iff, LowerTriangularProjectiveLine.coe_mkPoint]
  have hfib := paramFiber_iff hXY (X₀ := mkLower2 k x₃₂ x₃₃) (Y₀ := 1)
  simp only [liftBot2_one, liftBot2_mkLower2, mkLower3_one (R := F)] at hfib
  rw [hfib]
  constructor
  · rintro ⟨v, hvX, hvY⟩
    rw [mul_one] at hvY
    have hv_unit := v.isUnit
    rw [← hvY, botBlock2RingHom_apply, isUnit_mkLower2_iff] at hv_unit
    rw [← hvY, botBlock2RingHom_apply, botBlock2RingHom_apply, mkLower2_mul, mkLower2_inj] at hvX
    exact ⟨hv_unit.1.ne_zero, hv_unit.2.ne_zero, hvX.1, hvX.2.1, hvX.2.2⟩
  · rintro ⟨hy11, hy22, hx11, hx21, hx22⟩
    have hv : IsUnit (botBlock2RingHom Y) := by
      rw [botBlock2RingHom_apply, isUnit_mkLower2_iff]; exact ⟨hy11.isUnit, hy22.isUnit⟩
    refine ⟨hv.unit, ?_, (mul_one _).symm⟩
    change botBlock2RingHom X = botBlock2RingHom Y * mkLower2 k x₃₂ x₃₃
    rw [botBlock2RingHom_apply, botBlock2RingHom_apply, mkLower2_mul, mkLower2_inj]
    exact ⟨hx11, hx21, hx22⟩

/-- Entry characterization of membership in `orderThreeProjLineParamSubset2 k x₃₂`. -/
theorem mkPoint_mem_orderThreeProjLineParamSubset2_iff {X Y : OrderThreeMat F}
    (hXY : IsUnimodularPair X Y) (k x₃₂ : F) :
    LowerTriangularProjectiveLine.mkPoint hXY ∈ orderThreeProjLineParamSubset2 k x₃₂ ↔
      Y.1 1 1 ≠ 0 ∧ Y.1 2 2 = 0 ∧ X.1 1 1 = Y.1 1 1 * k ∧
        X.1 2 1 = Y.1 2 1 * k + X.1 2 2 * x₃₂ := by
  rw [mem_orderThreeProjLineParamSubset2_iff, LowerTriangularProjectiveLine.coe_mkPoint]
  have hfib := paramFiber_iff hXY (X₀ := mkLower2 k x₃₂ 1) (Y₀ := mkLower2 1 0 0)
  simp only [liftBot2_mkLower2] at hfib
  rw [hfib]
  constructor
  · rintro ⟨v, hvX, hvY⟩
    have hv_unit := v.isUnit
    rw [eq_mkLower2 v.1, isUnit_mkLower2_iff] at hv_unit
    rw [eq_mkLower2 v.1, botBlock2RingHom_apply, mkLower2_mul, mkLower2_inj] at hvX hvY
    have hv00 : v.1.1 0 0 = Y.1 1 1 := by simpa using hvY.1.symm
    have hv10 : v.1.1 1 0 = Y.1 2 1 := by simpa using hvY.2.1.symm
    have hv11 : v.1.1 1 1 = X.1 2 2 := by simpa using hvX.2.2.symm
    exact ⟨hv00 ▸ hv_unit.1.ne_zero, by simpa using hvY.2.2, by simpa [hv00] using hvX.1,
      by simpa [hv10, hv11] using hvX.2.1⟩
  · rintro ⟨hy11, hy22, hx11, hx21⟩
    have hx22 : X.1 2 2 ≠ 0 := (hXY 2).resolve_right (not_not.mpr hy22)
    have hv : IsUnit (mkLower2 (Y.1 1 1) (Y.1 2 1) (X.1 2 2)) :=
      isUnit_mkLower2_iff.mpr ⟨hy11.isUnit, hx22.isUnit⟩
    refine ⟨hv.unit, ?_, ?_⟩
    · change botBlock2RingHom X = mkLower2 (Y.1 1 1) (Y.1 2 1) (X.1 2 2) * mkLower2 k x₃₂ 1
      rw [botBlock2RingHom_apply, mkLower2_mul, mkLower2_inj]
      exact ⟨hx11, hx21, by ring⟩
    · change botBlock2RingHom Y = mkLower2 (Y.1 1 1) (Y.1 2 1) (X.1 2 2) * mkLower2 1 0 0
      rw [botBlock2RingHom_apply, mkLower2_mul, mkLower2_inj]
      exact ⟨by ring, by ring, by simp [hy22]⟩

/-- Entry characterization of membership in `orderThreeProjLineFirstSet F`. -/
theorem mkPoint_mem_orderThreeProjLineFirstSet_iff {X Y : OrderThreeMat F}
    (hXY : IsUnimodularPair X Y) :
    LowerTriangularProjectiveLine.mkPoint hXY ∈ orderThreeProjLineFirstSet F ↔ Y.1 1 1 = 0 := by
  rw [mem_orderThreeProjLineFirstSet_iff]
  simp only [mkPoint_mem_orderThreeProjLineFirstSubset1_iff,
    mkPoint_mem_orderThreeProjLineFirstSubset2_iff]
  refine ⟨?_, fun hy11 ↦ ?_⟩
  · rintro (⟨_, _, h, _, _, _⟩ | ⟨_, h, _, _⟩) <;> exact h
  · by_cases hx22 : X.1 2 2 = 0
    · have hy22 : Y.1 2 2 ≠ 0 := (hXY 2).resolve_left (not_not.mpr hx22)
      exact Or.inr ⟨(Y.1 2 2)⁻¹ * Y.1 2 1, hy11, hx22, (mul_inv_cancel_left₀ hy22 _).symm⟩
    · exact Or.inl ⟨(X.1 2 2)⁻¹ * Y.1 2 1, (X.1 2 2)⁻¹ * Y.1 2 2, hy11, hx22,
        (mul_inv_cancel_left₀ hx22 _).symm, (mul_inv_cancel_left₀ hx22 _).symm⟩

/-- Entry characterization of membership in `orderThreeProjLineParamSet k`. -/
theorem mkPoint_mem_orderThreeProjLineParamSet_iff {X Y : OrderThreeMat F}
    (hXY : IsUnimodularPair X Y) (k : F) :
    LowerTriangularProjectiveLine.mkPoint hXY ∈ orderThreeProjLineParamSet k ↔
      Y.1 1 1 ≠ 0 ∧ X.1 1 1 = Y.1 1 1 * k := by
  rw [mem_orderThreeProjLineParamSet_iff]
  simp only [mkPoint_mem_orderThreeProjLineParamSubset1_iff,
    mkPoint_mem_orderThreeProjLineParamSubset2_iff]
  refine ⟨?_, fun ⟨hy11, hxk⟩ ↦ ?_⟩
  · rintro (⟨_, _, hy11, _, hxk, _, _⟩ | ⟨_, hy11, _, hxk, _⟩) <;> exact ⟨hy11, hxk⟩
  · by_cases hy22 : Y.1 2 2 = 0
    · have hx22 : X.1 2 2 ≠ 0 := (hXY 2).resolve_right (not_not.mpr hy22)
      refine Or.inr ⟨(X.1 2 2)⁻¹ * (X.1 2 1 - Y.1 2 1 * k), hy11, hy22, hxk, ?_⟩
      rw [mul_inv_cancel_left₀ hx22]; ring
    · refine Or.inl ⟨(Y.1 2 2)⁻¹ * (X.1 2 1 - Y.1 2 1 * k), (Y.1 2 2)⁻¹ * X.1 2 2,
        hy11, hy22, hxk, ?_, (mul_inv_cancel_left₀ hy22 _).symm⟩
      rw [mul_inv_cancel_left₀ hy22]; ring

private lemma unimod_bot_first1 (y₃₂ y₃₃ : F) :
    IsUnimodularPair (1 : TernionRing F) (mkLower2 0 y₃₂ y₃₃) := by
  rw [isUnimodularPair_iff, Fin.forall_fin_two, ← mkLower2_one]
  exact ⟨Or.inl one_ne_zero, Or.inl one_ne_zero⟩

private lemma unimod_bot_first2 (y₃₂ : F) :
    IsUnimodularPair (mkLower2 (1 : F) 0 0) (mkLower2 0 y₃₂ 1) := by
  rw [isUnimodularPair_iff, Fin.forall_fin_two]; exact ⟨Or.inl one_ne_zero, Or.inr one_ne_zero⟩
private lemma unimod_bot_param1 (k x₃₂ x₃₃ : F) :
    IsUnimodularPair (mkLower2 k x₃₂ x₃₃) (1 : TernionRing F) := by
  rw [isUnimodularPair_iff, Fin.forall_fin_two, ← mkLower2_one]
  exact ⟨Or.inr one_ne_zero, Or.inr one_ne_zero⟩
private lemma unimod_bot_param2 (k x₃₂ : F) :
    IsUnimodularPair (mkLower2 k x₃₂ (1 : F)) (mkLower2 1 0 0) := by
  rw [isUnimodularPair_iff, Fin.forall_fin_two]; exact ⟨Or.inr one_ne_zero, Or.inl one_ne_zero⟩
private lemma unimod_first1_inl (y₁₁ y₂₁ y₃₁ y₃₂ y₃₃ : F) :
    IsUnimodularPair (1 : OrderThreeMat F) (mkLower3 y₁₁ y₂₁ 0 y₃₁ y₃₂ y₃₃) := by
  rw [← mkLower3_one, isUnimodularPair_mkLower3_iff]
  exact ⟨Or.inl one_ne_zero, Or.inl one_ne_zero, Or.inl one_ne_zero⟩
private lemma unimod_first1_inr (x₂₁ x₃₁ y₃₂ y₃₃ : F) :
    IsUnimodularPair (mkLower3 0 x₂₁ 1 x₃₁ 0 1) (mkLower3 1 0 0 0 y₃₂ y₃₃) :=
  isUnimodularPair_mkLower3_iff.mpr ⟨Or.inr one_ne_zero, Or.inl one_ne_zero, Or.inl one_ne_zero⟩
private lemma unimod_first2_inl (y₁₁ y₂₁ y₃₁ y₃₂ : F) :
    IsUnimodularPair (mkLower3 1 0 1 0 0 0) (mkLower3 y₁₁ y₂₁ 0 y₃₁ y₃₂ 1) :=
  isUnimodularPair_mkLower3_iff.mpr ⟨Or.inl one_ne_zero, Or.inl one_ne_zero, Or.inr one_ne_zero⟩
private lemma unimod_first2_inr (x₂₁ x₃₁ y₃₂ : F) :
    IsUnimodularPair (mkLower3 0 x₂₁ 1 x₃₁ 0 0) (mkLower3 1 0 0 0 y₃₂ 1) :=
  isUnimodularPair_mkLower3_iff.mpr ⟨Or.inr one_ne_zero, Or.inl one_ne_zero, Or.inr one_ne_zero⟩
private lemma unimod_param1_inl (k x₁₁ x₂₁ x₃₁ x₃₂ x₃₃ : F) :
    IsUnimodularPair (mkLower3 x₁₁ x₂₁ k x₃₁ x₃₂ x₃₃) (1 : OrderThreeMat F) := by
  rw [← mkLower3_one, isUnimodularPair_mkLower3_iff]
  exact ⟨Or.inr one_ne_zero, Or.inr one_ne_zero, Or.inr one_ne_zero⟩
private lemma unimod_param1_inr (k x₃₂ x₃₃ y₂₁ y₃₁ : F) :
    IsUnimodularPair (mkLower3 1 0 k 0 x₃₂ x₃₃) (mkLower3 0 y₂₁ 1 y₃₁ 0 1) :=
  isUnimodularPair_mkLower3_iff.mpr ⟨Or.inl one_ne_zero, Or.inr one_ne_zero, Or.inr one_ne_zero⟩
private lemma unimod_param2_inl (k x₁₁ x₂₁ x₃₁ x₃₂ : F) :
    IsUnimodularPair (mkLower3 x₁₁ x₂₁ k x₃₁ x₃₂ 1) (mkLower3 1 0 1 0 0 0) :=
  isUnimodularPair_mkLower3_iff.mpr ⟨Or.inr one_ne_zero, Or.inr one_ne_zero, Or.inl one_ne_zero⟩
private lemma unimod_param2_inr (k x₃₂ y₂₁ y₃₁ : F) :
    IsUnimodularPair (mkLower3 1 0 k 0 x₃₂ 1) (mkLower3 0 y₂₁ 1 y₃₁ 0 0) :=
  isUnimodularPair_mkLower3_iff.mpr ⟨Or.inl one_ne_zero, Or.inr one_ne_zero, Or.inl one_ne_zero⟩

/-- Explicit equivalence `(F × F × F) ⊕ (F × F) ≃ orderThreeProjLineFirstSubset1 y₃₂ y₃₃`. -/
noncomputable def orderThreeProjLineFirstSubset1Equiv (y₃₂ y₃₃ : F) :
    (F × F × F) ⊕ (F × F) ≃ orderThreeProjLineFirstSubset1 y₃₂ y₃₃ :=
  Equiv.ofBijective
    (Sum.elim
      (fun y ↦ ⟨LowerTriangularProjectiveLine.mkPoint
          (unimod_first1_inl y.1 y.2.1 y.2.2 y₃₂ y₃₃), Or.inl ⟨y.1, y.2.1, y.2.2, rfl⟩⟩)
      (fun x ↦ ⟨LowerTriangularProjectiveLine.mkPoint (unimod_first1_inr x.1 x.2 y₃₂ y₃₃),
        Or.inr ⟨x.1, x.2, rfl⟩⟩))
    ⟨fun a b h ↦ by
      have hval := congrArg (fun z ↦ z.1.1) h
      refine firstFiber_injective (X₀ := 1) (Y₀ := mkLower2 0 y₃₂ y₃₃)
        (unimod_bot_first1 y₃₂ y₃₃) (fun v hX hY ↦ stab_bot_first1 y₃₂ y₃₃ hX hY) ?_
      rcases a with y | x <;> rcases b with y' | x' <;>
        simpa only [Sum.elim_inl, Sum.elim_inr, liftBot2_one, liftBot2_mkLower2,
          mkLower3_one (R := F), LowerTriangularProjectiveLine.coe_mkPoint] using hval,
     fun ⟨_, hP⟩ ↦ hP.elim
      (fun ⟨y₁, y₂, y₃, e⟩ ↦ ⟨Sum.inl (y₁, y₂, y₃), Subtype.ext (Subtype.ext e.symm)⟩)
      fun ⟨x₂, x₃, e⟩ ↦ ⟨Sum.inr (x₂, x₃), Subtype.ext (Subtype.ext e.symm)⟩⟩

@[simp, grind =] theorem coe_orderThreeProjLineFirstSubset1Equiv_inl (y₃₂ y₃₃ : F)
    (y : F × F × F) :
    ((orderThreeProjLineFirstSubset1Equiv y₃₂ y₃₃ (Sum.inl y)).1).1 =
      cyclicSubmodule 1 (mkLower3 y.1 y.2.1 0 y.2.2 y₃₂ y₃₃) := by rfl

@[simp, grind =] theorem coe_orderThreeProjLineFirstSubset1Equiv_inr (y₃₂ y₃₃ : F) (x : F × F) :
    ((orderThreeProjLineFirstSubset1Equiv y₃₂ y₃₃ (Sum.inr x)).1).1 =
      cyclicSubmodule (mkLower3 0 x.1 1 x.2 0 1) (mkLower3 1 0 0 0 y₃₂ y₃₃) := by rfl

/-- Explicit equivalence `(F × F × F) ⊕ (F × F) ≃ orderThreeProjLineFirstSubset2 y₃₂`. -/
noncomputable def orderThreeProjLineFirstSubset2Equiv (y₃₂ : F) :
    (F × F × F) ⊕ (F × F) ≃ orderThreeProjLineFirstSubset2 y₃₂ :=
  Equiv.ofBijective
    (Sum.elim
      (fun y ↦ ⟨LowerTriangularProjectiveLine.mkPoint (unimod_first2_inl y.1 y.2.1 y.2.2 y₃₂),
        Or.inl ⟨y.1, y.2.1, y.2.2, rfl⟩⟩)
      (fun x ↦ ⟨LowerTriangularProjectiveLine.mkPoint (unimod_first2_inr x.1 x.2 y₃₂),
        Or.inr ⟨x.1, x.2, rfl⟩⟩))
    ⟨fun a b h ↦ firstFiber_injective (unimod_bot_first2 y₃₂)
      (fun v hX hY ↦ stab_bot_first2 y₃₂ hX hY) (by
        have hval := congrArg (fun z ↦ z.1.1) h
        rcases a with y | x <;> rcases b with y' | x' <;> exact hval),
     fun ⟨_, hP⟩ ↦ hP.elim
      (fun ⟨y₁, y₂, y₃, e⟩ ↦ ⟨Sum.inl (y₁, y₂, y₃), Subtype.ext (Subtype.ext e.symm)⟩)
      fun ⟨x₂, x₃, e⟩ ↦ ⟨Sum.inr (x₂, x₃), Subtype.ext (Subtype.ext e.symm)⟩⟩

@[simp, grind =] theorem coe_orderThreeProjLineFirstSubset2Equiv_inl (y₃₂ : F) (y : F × F × F) :
    ((orderThreeProjLineFirstSubset2Equiv y₃₂ (Sum.inl y)).1).1 =
      cyclicSubmodule (mkLower3 1 0 1 0 0 0) (mkLower3 y.1 y.2.1 0 y.2.2 y₃₂ 1) := by rfl

@[simp, grind =] theorem coe_orderThreeProjLineFirstSubset2Equiv_inr (y₃₂ : F) (x : F × F) :
    ((orderThreeProjLineFirstSubset2Equiv y₃₂ (Sum.inr x)).1).1 =
      cyclicSubmodule (mkLower3 0 x.1 1 x.2 0 0) (mkLower3 1 0 0 0 y₃₂ 1) := by rfl

/-- Explicit equivalence `(F × F × F) ⊕ (F × F) ≃ orderThreeProjLineParamSubset1 k x₃₂ x₃₃`. -/
noncomputable def orderThreeProjLineParamSubset1Equiv (k x₃₂ x₃₃ : F) :
    (F × F × F) ⊕ (F × F) ≃ orderThreeProjLineParamSubset1 k x₃₂ x₃₃ :=
  Equiv.ofBijective
    (Sum.elim
      (fun x ↦ ⟨LowerTriangularProjectiveLine.mkPoint
          (unimod_param1_inl k x.1 x.2.1 x.2.2 x₃₂ x₃₃), Or.inl ⟨x.1, x.2.1, x.2.2, rfl⟩⟩)
      (fun y ↦ ⟨LowerTriangularProjectiveLine.mkPoint (unimod_param1_inr k x₃₂ x₃₃ y.1 y.2),
        Or.inr ⟨y.1, y.2, rfl⟩⟩))
    ⟨fun a b h ↦ by
      have hval := congrArg (fun z ↦ z.1.1) h
      refine paramFiber_injective (X₀ := mkLower2 k x₃₂ x₃₃) (Y₀ := 1)
        (unimod_bot_param1 k x₃₂ x₃₃) (fun v hX hY ↦ stab_bot_param1 k x₃₂ x₃₃ hX hY) ?_
      rcases a with x | y <;> rcases b with x' | y' <;>
        simpa only [Sum.elim_inl, Sum.elim_inr, liftBot2_one, liftBot2_mkLower2,
          mkLower3_one (R := F), LowerTriangularProjectiveLine.coe_mkPoint] using hval,
     fun ⟨_, hP⟩ ↦ hP.elim
      (fun ⟨x₁, x₂, x₃, e⟩ ↦ ⟨Sum.inl (x₁, x₂, x₃), Subtype.ext (Subtype.ext e.symm)⟩)
      fun ⟨y₂, y₃, e⟩ ↦ ⟨Sum.inr (y₂, y₃), Subtype.ext (Subtype.ext e.symm)⟩⟩

@[simp, grind =] theorem coe_orderThreeProjLineParamSubset1Equiv_inl (k x₃₂ x₃₃ : F)
    (x : F × F × F) :
    ((orderThreeProjLineParamSubset1Equiv k x₃₂ x₃₃ (Sum.inl x)).1).1 =
      cyclicSubmodule (mkLower3 x.1 x.2.1 k x.2.2 x₃₂ x₃₃) 1 := by rfl

@[simp, grind =] theorem coe_orderThreeProjLineParamSubset1Equiv_inr (k x₃₂ x₃₃ : F) (y : F × F) :
    ((orderThreeProjLineParamSubset1Equiv k x₃₂ x₃₃ (Sum.inr y)).1).1 =
      cyclicSubmodule (mkLower3 1 0 k 0 x₃₂ x₃₃) (mkLower3 0 y.1 1 y.2 0 1) := by rfl

/-- Explicit equivalence `(F × F × F) ⊕ (F × F) ≃ orderThreeProjLineParamSubset2 k x₃₂`. -/
noncomputable def orderThreeProjLineParamSubset2Equiv (k x₃₂ : F) :
    (F × F × F) ⊕ (F × F) ≃ orderThreeProjLineParamSubset2 k x₃₂ :=
  Equiv.ofBijective
    (Sum.elim
      (fun x ↦ ⟨LowerTriangularProjectiveLine.mkPoint (unimod_param2_inl k x.1 x.2.1 x.2.2 x₃₂),
        Or.inl ⟨x.1, x.2.1, x.2.2, rfl⟩⟩)
      (fun y ↦ ⟨LowerTriangularProjectiveLine.mkPoint (unimod_param2_inr k x₃₂ y.1 y.2),
        Or.inr ⟨y.1, y.2, rfl⟩⟩))
    ⟨fun a b h ↦ paramFiber_injective (unimod_bot_param2 k x₃₂)
      (fun v hX hY ↦ stab_bot_param2 k x₃₂ hX hY) (by
        have hval := congrArg (fun z ↦ z.1.1) h
        rcases a with x | y <;> rcases b with y' | y' <;> exact hval),
     fun ⟨_, hP⟩ ↦ hP.elim
      (fun ⟨x₁, x₂, x₃, e⟩ ↦ ⟨Sum.inl (x₁, x₂, x₃), Subtype.ext (Subtype.ext e.symm)⟩)
      fun ⟨y₂, y₃, e⟩ ↦ ⟨Sum.inr (y₂, y₃), Subtype.ext (Subtype.ext e.symm)⟩⟩

@[simp, grind =] theorem coe_orderThreeProjLineParamSubset2Equiv_inl (k x₃₂ : F) (x : F × F × F) :
    ((orderThreeProjLineParamSubset2Equiv k x₃₂ (Sum.inl x)).1).1 =
      cyclicSubmodule (mkLower3 x.1 x.2.1 k x.2.2 x₃₂ 1) (mkLower3 1 0 1 0 0 0) := by rfl

@[simp, grind =] theorem coe_orderThreeProjLineParamSubset2Equiv_inr (k x₃₂ : F) (y : F × F) :
    ((orderThreeProjLineParamSubset2Equiv k x₃₂ (Sum.inr y)).1).1 =
      cyclicSubmodule (mkLower3 1 0 k 0 x₃₂ 1) (mkLower3 0 y.1 1 y.2 0 0) := by rfl

omit [Field F] in
private lemma card_sum_triple_pair [Finite F] :
    Nat.card ((F × F × F) ⊕ (F × F)) = Nat.card F ^ 2 * (Nat.card F + 1) := by
  rw [Nat.card_sum, Nat.card_prod, Nat.card_prod]; ring

/-- Over a finite field `F`, `orderThreeProjLineFirstSubset1 y₃₂ y₃₃` has cardinality
`Nat.card F ^ 2 * (Nat.card F + 1)`. -/
theorem card_orderThreeProjLineFirstSubset1 [Finite F] (y₃₂ y₃₃ : F) :
    Nat.card (orderThreeProjLineFirstSubset1 y₃₂ y₃₃) = Nat.card F ^ 2 * (Nat.card F + 1) := by
  rw [← Nat.card_congr (orderThreeProjLineFirstSubset1Equiv y₃₂ y₃₃), card_sum_triple_pair]

/-- Over a finite field `F`, `orderThreeProjLineFirstSubset2 y₃₂` has cardinality
`Nat.card F ^ 2 * (Nat.card F + 1)`. -/
theorem card_orderThreeProjLineFirstSubset2 [Finite F] (y₃₂ : F) :
    Nat.card (orderThreeProjLineFirstSubset2 y₃₂) = Nat.card F ^ 2 * (Nat.card F + 1) := by
  rw [← Nat.card_congr (orderThreeProjLineFirstSubset2Equiv y₃₂), card_sum_triple_pair]

/-- Over a finite field `F`, `orderThreeProjLineParamSubset1 k x₃₂ x₃₃` has cardinality
`Nat.card F ^ 2 * (Nat.card F + 1)`. -/
theorem card_orderThreeProjLineParamSubset1 [Finite F] (k x₃₂ x₃₃ : F) :
    Nat.card (orderThreeProjLineParamSubset1 k x₃₂ x₃₃) = Nat.card F ^ 2 * (Nat.card F + 1) := by
  rw [← Nat.card_congr (orderThreeProjLineParamSubset1Equiv k x₃₂ x₃₃), card_sum_triple_pair]

/-- Over a finite field `F`, `orderThreeProjLineParamSubset2 k x₃₂` has cardinality
`Nat.card F ^ 2 * (Nat.card F + 1)`. -/
theorem card_orderThreeProjLineParamSubset2 [Finite F] (k x₃₂ : F) :
    Nat.card (orderThreeProjLineParamSubset2 k x₃₂) = Nat.card F ^ 2 * (Nat.card F + 1) := by
  rw [← Nat.card_congr (orderThreeProjLineParamSubset2Equiv k x₃₂), card_sum_triple_pair]

private lemma eq_of_mem_subsetFamily {idx₁ idx₂ : ((F × F) ⊕ F) ⊕ ((F × F × F) ⊕ (F × F))}
    {P : OrderThreeProj F} (h₁ : P ∈ orderThreeProjLineSubsetFamily idx₁)
    (h₂ : P ∈ orderThreeProjLineSubsetFamily idx₂) : idx₁ = idx₂ := by
  obtain ⟨X, Y, hXY, rfl⟩ := P.exists_rep
  rcases idx₁ with (⟨y₃₂, y₃₃⟩ | y₃₂) | (⟨k, x₃₂, x₃₃⟩ | ⟨k, x₃₂⟩) <;>
    rcases idx₂ with (⟨y'₃₂, y'₃₃⟩ | y'₃₂) | (⟨k', x'₃₂, x'₃₃⟩ | ⟨k', x'₃₂⟩) <;>
    simp only [orderThreeProjLineSubsetFamily_inl_inl, orderThreeProjLineSubsetFamily_inl_inr,
      orderThreeProjLineSubsetFamily_inr_inl, orderThreeProjLineSubsetFamily_inr_inr,
      mkPoint_mem_orderThreeProjLineFirstSubset1_iff,
      mkPoint_mem_orderThreeProjLineFirstSubset2_iff,
      mkPoint_mem_orderThreeProjLineParamSubset1_iff,
      mkPoint_mem_orderThreeProjLineParamSubset2_iff] at h₁ h₂
  · exact congrArg (Sum.inl ∘ Sum.inl) (Prod.ext
      (mul_left_cancel₀ h₁.2.1 (h₁.2.2.1.symm.trans h₂.2.2.1))
      (mul_left_cancel₀ h₁.2.1 (h₁.2.2.2.symm.trans h₂.2.2.2)))
  · exact (h₁.2.1 h₂.2.1).elim
  · exact (h₂.1 h₁.1).elim
  · exact (h₂.1 h₁.1).elim
  · exact (h₂.2.1 h₁.2.1).elim
  · exact congrArg (Sum.inl ∘ Sum.inr) (mul_left_cancel₀
      ((hXY 2).resolve_left (not_not.mpr h₁.2.1)) (h₁.2.2.symm.trans h₂.2.2))
  · exact (h₂.1 h₁.1).elim
  · exact (h₂.1 h₁.1).elim
  · exact (h₁.1 h₂.1).elim
  · exact (h₁.1 h₂.1).elim
  · obtain rfl : k = k' := mul_left_cancel₀ h₁.1 (h₁.2.2.1.symm.trans h₂.2.2.1)
    simp [mul_left_cancel₀ h₁.2.1 (add_left_cancel (h₁.2.2.2.1.symm.trans h₂.2.2.2.1)),
      mul_left_cancel₀ h₁.2.1 (h₁.2.2.2.2.symm.trans h₂.2.2.2.2)]
  · exact (h₁.2.1 h₂.2.1).elim
  · exact (h₁.1 h₂.1).elim
  · exact (h₁.1 h₂.1).elim
  · exact (h₂.2.1 h₁.2.1).elim
  · obtain rfl : k = k' := mul_left_cancel₀ h₁.1 (h₁.2.2.1.symm.trans h₂.2.2.1)
    simp [mul_left_cancel₀ ((hXY 2).resolve_right (not_not.mpr h₁.2.1))
      (add_left_cancel (h₁.2.2.2.symm.trans h₂.2.2.2))]

/-- All `(q + 1)(q² + q)` canonical subsets of `ℙ(T_3(F))` are pairwise disjoint. -/
theorem pairwise_disjoint_orderThreeProjLineSubsetFamily :
    Pairwise (Function.onFun Disjoint (orderThreeProjLineSubsetFamily (F := F))) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (eq_of_mem_subsetFamily h₁ h₂)

/-- `orderThreeProjLineFirstSubset1` and `orderThreeProjLineFirstSubset2` are disjoint. -/
theorem disjoint_orderThreeProjLineFirstSubset1_firstSubset2 (y₃₂ y₃₃ y'₃₂ : F) :
    Disjoint (orderThreeProjLineFirstSubset1 y₃₂ y₃₃) (orderThreeProjLineFirstSubset2 y'₃₂) :=
  @pairwise_disjoint_orderThreeProjLineSubsetFamily F _
    (Sum.inl (Sum.inl (y₃₂, y₃₃))) (Sum.inl (Sum.inr y'₃₂)) (by simp)

/-- `orderThreeProjLineParamSubset1` and `orderThreeProjLineParamSubset2` are disjoint. -/
theorem disjoint_orderThreeProjLineParamSubset1_paramSubset2 (k x₃₂ x₃₃ k' x'₃₂ : F) :
    Disjoint (orderThreeProjLineParamSubset1 k x₃₂ x₃₃) (orderThreeProjLineParamSubset2 k' x'₃₂) :=
  @pairwise_disjoint_orderThreeProjLineSubsetFamily F _
    (Sum.inr (Sum.inl (k, x₃₂, x₃₃))) (Sum.inr (Sum.inr (k', x'₃₂))) (by simp)

/-- `orderThreeProjLineFirstSet F` and `orderThreeProjLineParamSet k` are disjoint. -/
theorem disjoint_orderThreeProjLineFirstSet_orderThreeProjLineParamSet (k : F) :
    Disjoint (orderThreeProjLineFirstSet F) (orderThreeProjLineParamSet k) := by
  rw [Set.disjoint_left]; intro P h1 hk; obtain ⟨X, Y, hXY, rfl⟩ := P.exists_rep
  rw [mkPoint_mem_orderThreeProjLineFirstSet_iff] at h1
  rw [mkPoint_mem_orderThreeProjLineParamSet_iff] at hk
  exact hk.1 h1

/-- The `k`-sets `orderThreeProjLineParamSet k` are pairwise disjoint across `k : F`. -/
theorem pairwise_disjoint_orderThreeProjLineParamSet :
    Pairwise (Function.onFun Disjoint (orderThreeProjLineParamSet (F := F))) := by
  intro k₁ k₂ hne; change Disjoint _ _; rw [Set.disjoint_left]; intro P hk1 hk2
  obtain ⟨X, Y, hXY, rfl⟩ := P.exists_rep
  rw [mkPoint_mem_orderThreeProjLineParamSet_iff] at hk1 hk2
  exact hne (mul_left_cancel₀ hk1.1 (hk1.2.symm.trans hk2.2))

variable (F) in
/-- `orderThreeProjLineFirstSet F` and `orderThreeProjLineParamSet k` cover
`ℙ(T_3(F))`. -/
theorem iUnion_orderThreeProjLineSet_eq_univ :
    orderThreeProjLineFirstSet F ∪ (⋃ k : F, orderThreeProjLineParamSet k) = Set.univ := by
  ext P; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨X, Y, hXY, rfl⟩ := P.exists_rep
  by_cases hy11 : Y.1 1 1 = 0
  · exact Or.inl ((mkPoint_mem_orderThreeProjLineFirstSet_iff hXY).mpr hy11)
  · exact Or.inr ⟨(Y.1 1 1)⁻¹ * X.1 1 1,
      (mkPoint_mem_orderThreeProjLineParamSet_iff hXY _).mpr
        ⟨hy11, (mul_inv_cancel_left₀ hy11 _).symm⟩⟩

variable (F) in
/-- The unified `(q + 1)(q² + q)` canonical subset family covers `ℙ(T_3(F))`. -/
theorem iUnion_orderThreeProjLineSubsetFamily_eq_univ :
    (⋃ idx, orderThreeProjLineSubsetFamily (F := F) idx) = Set.univ := by
  ext P; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  have hmem : P ∈ orderThreeProjLineFirstSet F ∪ ⋃ k : F, orderThreeProjLineParamSet k := by
    rw [iUnion_orderThreeProjLineSet_eq_univ]; trivial
  rcases hmem with h1 | hk
  · rcases mem_orderThreeProjLineFirstSet_iff.mp h1 with ⟨y₃₂, y₃₃, h⟩ | ⟨y₃₂, h⟩
    · exact ⟨Sum.inl (Sum.inl (y₃₂, y₃₃)), h⟩
    · exact ⟨Sum.inl (Sum.inr y₃₂), h⟩
  · obtain ⟨k, hk'⟩ := Set.mem_iUnion.mp hk
    rcases mem_orderThreeProjLineParamSet_iff.mp hk' with ⟨x₃₂, x₃₃, h⟩ | ⟨x₃₂, h⟩
    · exact ⟨Sum.inr (Sum.inl (k, x₃₂, x₃₃)), h⟩
    · exact ⟨Sum.inr (Sum.inr (k, x₃₂)), h⟩

private def canonicalPairOfParam :
    (((F × F) ⊕ F) ⊕ ((F × F × F) ⊕ (F × F))) × ((F × F × F) ⊕ (F × F)) →
      OrderThreeMat F × OrderThreeMat F
  | (Sum.inl (Sum.inl (y₃₂, y₃₃)), Sum.inl (y₁₁, y₂₁, y₃₁)) => (1, mkLower3 y₁₁ y₂₁ 0 y₃₁ y₃₂ y₃₃)
  | (Sum.inl (Sum.inl (y₃₂, y₃₃)), Sum.inr (x₂₁, x₃₁)) =>
      (mkLower3 0 x₂₁ 1 x₃₁ 0 1, mkLower3 1 0 0 0 y₃₂ y₃₃)
  | (Sum.inl (Sum.inr y₃₂), Sum.inl (y₁₁, y₂₁, y₃₁)) =>
      (mkLower3 1 0 1 0 0 0, mkLower3 y₁₁ y₂₁ 0 y₃₁ y₃₂ 1)
  | (Sum.inl (Sum.inr y₃₂), Sum.inr (x₂₁, x₃₁)) =>
      (mkLower3 0 x₂₁ 1 x₃₁ 0 0, mkLower3 1 0 0 0 y₃₂ 1)
  | (Sum.inr (Sum.inl (k, x₃₂, x₃₃)), Sum.inl (x₁₁, x₂₁, x₃₁)) =>
      (mkLower3 x₁₁ x₂₁ k x₃₁ x₃₂ x₃₃, 1)
  | (Sum.inr (Sum.inl (k, x₃₂, x₃₃)), Sum.inr (y₂₁, y₃₁)) =>
      (mkLower3 1 0 k 0 x₃₂ x₃₃, mkLower3 0 y₂₁ 1 y₃₁ 0 1)
  | (Sum.inr (Sum.inr (k, x₃₂)), Sum.inl (x₁₁, x₂₁, x₃₁)) =>
      (mkLower3 x₁₁ x₂₁ k x₃₁ x₃₂ 1, mkLower3 1 0 1 0 0 0)
  | (Sum.inr (Sum.inr (k, x₃₂)), Sum.inr (y₂₁, y₃₁)) =>
      (mkLower3 1 0 k 0 x₃₂ 1, mkLower3 0 y₂₁ 1 y₃₁ 0 0)
private noncomputable def pointOfParam :
    (((F × F) ⊕ F) ⊕ ((F × F × F) ⊕ (F × F))) × ((F × F × F) ⊕ (F × F)) → OrderThreeProj F
  | (Sum.inl (Sum.inl (y₃₂, y₃₃)), p) => (orderThreeProjLineFirstSubset1Equiv y₃₂ y₃₃ p).1
  | (Sum.inl (Sum.inr y₃₂), p) => (orderThreeProjLineFirstSubset2Equiv y₃₂ p).1
  | (Sum.inr (Sum.inl (k, x₃₂, x₃₃)), p) => (orderThreeProjLineParamSubset1Equiv k x₃₂ x₃₃ p).1
  | (Sum.inr (Sum.inr (k, x₃₂)), p) => (orderThreeProjLineParamSubset2Equiv k x₃₂ p).1
private lemma pointOfParam_mem (s : (((F × F) ⊕ F) ⊕ ((F × F × F) ⊕ (F × F))) ×
    ((F × F × F) ⊕ (F × F))) : pointOfParam s ∈ orderThreeProjLineSubsetFamily s.1 := by
  rcases s with ⟨(⟨y₃₂, y₃₃⟩ | y₃₂) | (⟨k, x₃₂, x₃₃⟩ | ⟨k, x₃₂⟩), p⟩
  · exact (orderThreeProjLineFirstSubset1Equiv y₃₂ y₃₃ p).2
  · exact (orderThreeProjLineFirstSubset2Equiv y₃₂ p).2
  · exact (orderThreeProjLineParamSubset1Equiv k x₃₂ x₃₃ p).2
  · exact (orderThreeProjLineParamSubset2Equiv k x₃₂ p).2
private lemma coe_pointOfParam (s : (((F × F) ⊕ F) ⊕ ((F × F × F) ⊕ (F × F))) ×
    ((F × F × F) ⊕ (F × F))) :
    (pointOfParam s).1 = cyclicSubmodule (canonicalPairOfParam s).1 (canonicalPairOfParam s).2 := by
  rcases s with ⟨(⟨y₃₂, y₃₃⟩ | y₃₂) | (⟨k, x₃₂, x₃₃⟩ | ⟨k, x₃₂⟩), ⟨a, b, c⟩ | ⟨a, b⟩⟩ <;> rfl
private lemma pointOfParam_injective : Function.Injective (pointOfParam (F := F)) := by
  intro s₁ s₂ heq
  have hidx : s₁.1 = s₂.1 :=
    eq_of_mem_subsetFamily (pointOfParam_mem s₁) (heq ▸ pointOfParam_mem s₂)
  rcases s₁ with ⟨idx, p₁⟩; rcases s₂ with ⟨_, p₂⟩; dsimp only at hidx; subst hidx
  rcases idx with (⟨y₃₂, y₃₃⟩ | y₃₂) | (⟨k, x₃₂, x₃₃⟩ | ⟨k, x₃₂⟩)
  · exact Prod.ext rfl ((orderThreeProjLineFirstSubset1Equiv y₃₂ y₃₃).injective (Subtype.ext heq))
  · exact Prod.ext rfl ((orderThreeProjLineFirstSubset2Equiv y₃₂).injective (Subtype.ext heq))
  · exact Prod.ext rfl ((orderThreeProjLineParamSubset1Equiv k x₃₂ x₃₃).injective (Subtype.ext heq))
  · exact Prod.ext rfl ((orderThreeProjLineParamSubset2Equiv k x₃₂).injective (Subtype.ext heq))
private lemma isCanonical_iff_exists_param {X Y : OrderThreeMat F} :
    IsOrderThreeCanonicalUnimodularPair X Y ↔ ∃ s, canonicalPairOfParam s = (X, Y) := by
  constructor
  · rintro (⟨y₁₁, y₂₁, y₃₁, y₃₂, y₃₃, rfl, rfl⟩ | ⟨x₂₁, x₃₁, y₃₂, y₃₃, rfl, rfl⟩ |
      ⟨y₁₁, y₂₁, y₃₁, y₃₂, rfl, rfl⟩ | ⟨x₂₁, x₃₁, y₃₂, rfl, rfl⟩ |
      ⟨k, x₁₁, x₂₁, x₃₁, x₃₂, x₃₃, rfl, rfl⟩ | ⟨k, x₃₂, x₃₃, y₂₁, y₃₁, rfl, rfl⟩ |
      ⟨k, x₁₁, x₂₁, x₃₁, x₃₂, rfl, rfl⟩ | ⟨k, x₃₂, y₂₁, y₃₁, rfl, rfl⟩)
    · exact ⟨(Sum.inl (Sum.inl (y₃₂, y₃₃)), Sum.inl (y₁₁, y₂₁, y₃₁)), rfl⟩
    · exact ⟨(Sum.inl (Sum.inl (y₃₂, y₃₃)), Sum.inr (x₂₁, x₃₁)), rfl⟩
    · exact ⟨(Sum.inl (Sum.inr y₃₂), Sum.inl (y₁₁, y₂₁, y₃₁)), rfl⟩
    · exact ⟨(Sum.inl (Sum.inr y₃₂), Sum.inr (x₂₁, x₃₁)), rfl⟩
    · exact ⟨(Sum.inr (Sum.inl (k, x₃₂, x₃₃)), Sum.inl (x₁₁, x₂₁, x₃₁)), rfl⟩
    · exact ⟨(Sum.inr (Sum.inl (k, x₃₂, x₃₃)), Sum.inr (y₂₁, y₃₁)), rfl⟩
    · exact ⟨(Sum.inr (Sum.inr (k, x₃₂)), Sum.inl (x₁₁, x₂₁, x₃₁)), rfl⟩
    · exact ⟨(Sum.inr (Sum.inr (k, x₃₂)), Sum.inr (y₂₁, y₃₁)), rfl⟩
  · rintro ⟨⟨(⟨y₃₂, y₃₃⟩ | y₃₂) | (⟨k, x₃₂, x₃₃⟩ | ⟨k, x₃₂⟩), ⟨a, b, c⟩ | ⟨a, b⟩⟩, h⟩ <;>
      (rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; simp [canonicalPairOfParam])

/-- Every point `P : LowerTriangularProjectiveLine 3 F` has a unique canonical generating pair
`(X, Y)` satisfying `IsOrderThreeCanonicalUnimodularPair X Y`. -/
theorem existsUnique_orderThreeCanonicalUnimodularPair (P : OrderThreeProj F) :
    ∃! p : OrderThreeMat F × OrderThreeMat F,
      IsOrderThreeCanonicalUnimodularPair p.1 p.2 ∧ P.1 = cyclicSubmodule p.1 p.2 := by
  have huniv : P ∈ ⋃ idx, orderThreeProjLineSubsetFamily (F := F) idx := by
    rw [iUnion_orderThreeProjLineSubsetFamily_eq_univ]; trivial
  obtain ⟨idx, hmem⟩ := Set.mem_iUnion.mp huniv
  have hex_param : ∃ p₀, pointOfParam (idx, p₀) = P := by
    rcases idx with (⟨y₃₂, y₃₃⟩ | y₃₂) | (⟨k, x₃₂, x₃₃⟩ | ⟨k, x₃₂⟩)
    · obtain ⟨p₀, hp₀⟩ := (orderThreeProjLineFirstSubset1Equiv y₃₂ y₃₃).surjective ⟨P, hmem⟩
      exact ⟨p₀, congrArg Subtype.val hp₀⟩
    · obtain ⟨p₀, hp₀⟩ := (orderThreeProjLineFirstSubset2Equiv y₃₂).surjective ⟨P, hmem⟩
      exact ⟨p₀, congrArg Subtype.val hp₀⟩
    · obtain ⟨p₀, hp₀⟩ := (orderThreeProjLineParamSubset1Equiv k x₃₂ x₃₃).surjective ⟨P, hmem⟩
      exact ⟨p₀, congrArg Subtype.val hp₀⟩
    · obtain ⟨p₀, hp₀⟩ := (orderThreeProjLineParamSubset2Equiv k x₃₂).surjective ⟨P, hmem⟩
      exact ⟨p₀, congrArg Subtype.val hp₀⟩
  obtain ⟨p₀, hp₀⟩ := hex_param
  refine ⟨canonicalPairOfParam (idx, p₀),
    ⟨isCanonical_iff_exists_param.mpr ⟨(idx, p₀), rfl⟩, ?_⟩, ?_⟩
  · rw [← coe_pointOfParam, hp₀]
  · rintro ⟨W, Z⟩ ⟨hcanWZ, hPWZ⟩
    obtain ⟨s, hs⟩ := isCanonical_iff_exists_param.mp hcanWZ
    have hPs : pointOfParam s = P := LowerTriangularProjectiveLine.ext
      (by rw [coe_pointOfParam, hs, hPWZ])
    have hseq : s = (idx, p₀) := pointOfParam_injective (hPs.trans hp₀.symm)
    rw [← hs, hseq]

variable (F) in
/-- Over a finite field `F`, `#ℙ(T_3(F)) = (Nat.card F + 1) ^ 3 * Nat.card F ^ 3`. -/
theorem card_orderThreeProjLine [Finite F] :
    Nat.card (LowerTriangularProjectiveLine 3 F) = (Nat.card F + 1) ^ 3 * Nat.card F ^ 3 := by
  rw [card_lowerTriangularProjectiveLine 3 F]; norm_num; ring

/-! ### 3. Same-set and same-subset generator characterizations and errata repairs -/

/-- **General unnormalized same-set criterion.** Over any field `F`, two unimodular pairs `(X, Y)`
and `(W, Z)` generate points in the same canonical point set of `ℙ(T_3(F))` iff their `(2, 2)`
entries are proportional by a unit `u : Fˣ`. -/
theorem orderThreeSamePointSet_mkPoint_iff_exists_unit
    {X Y W Z : OrderThreeMat F} (hXY : IsUnimodularPair X Y) (hWZ : IsUnimodularPair W Z) :
    OrderThreeSamePointSet (LowerTriangularProjectiveLine.mkPoint hXY)
      (LowerTriangularProjectiveLine.mkPoint hWZ) ↔
      ∃ u : Fˣ, W.1 1 1 = u * X.1 1 1 ∧ Z.1 1 1 = u * Y.1 1 1 := by
  rw [orderThreeSamePointSet_iff]
  simp only [mkPoint_mem_orderThreeProjLineFirstSet_iff,
    mkPoint_mem_orderThreeProjLineParamSet_iff]
  refine ⟨?_, fun ⟨u, hw, hz⟩ ↦ ?_⟩
  · rintro (⟨hy0, hz0⟩ | ⟨k, ⟨hy, hxk⟩, ⟨hz, hwk⟩⟩)
    · have hx : X.1 1 1 ≠ 0 := (hXY 1).resolve_right (not_not.mpr hy0)
      have hw : W.1 1 1 ≠ 0 := (hWZ 1).resolve_right (not_not.mpr hz0)
      exact ⟨Units.mk0 (W.1 1 1 * (X.1 1 1)⁻¹) (mul_ne_zero hw (inv_ne_zero hx)),
        (inv_mul_cancel_right₀ hx _).symm, by simp [hy0, hz0]⟩
    · refine ⟨Units.mk0 (Z.1 1 1 * (Y.1 1 1)⁻¹) (mul_ne_zero hz (inv_ne_zero hy)), ?_,
        (inv_mul_cancel_right₀ hy _).symm⟩
      rw [hwk, hxk]
      calc Z.1 1 1 * k = Z.1 1 1 * ((Y.1 1 1)⁻¹ * Y.1 1 1) * k := by rw [inv_mul_cancel₀ hy]; ring
        _ = Z.1 1 1 * (Y.1 1 1)⁻¹ * (Y.1 1 1 * k) := by ring
  · by_cases hy0 : Y.1 1 1 = 0
    · exact Or.inl ⟨hy0, by rw [hz, hy0, mul_zero]⟩
    · refine Or.inr ⟨(Y.1 1 1)⁻¹ * X.1 1 1, ⟨hy0, (mul_inv_cancel_left₀ hy0 _).symm⟩,
        ⟨hz ▸ mul_ne_zero u.ne_zero hy0, ?_⟩⟩
      rw [hw, hz]
      calc (u : F) * X.1 1 1 = u * ((Y.1 1 1 * (Y.1 1 1)⁻¹) * X.1 1 1) := by
            rw [mul_inv_cancel₀ hy0, one_mul]
        _ = u * Y.1 1 1 * ((Y.1 1 1)⁻¹ * X.1 1 1) := by ring

/-- **Canonical-representative same-set criterion.** Under
`IsOrderThreeCanonicalUnimodularPair`, two unimodular pairs `(X, Y)` and `(W, Z)` generate
points in the same canonical point set of `ℙ(T_3(F))` iff `W.1 1 1 = X.1 1 1` and
`Z.1 1 1 = Y.1 1 1`. -/
theorem orderThreeSamePointSet_mkPoint_iff_of_canonical
    {X Y W Z : OrderThreeMat F} (hXY : IsUnimodularPair X Y) (hWZ : IsUnimodularPair W Z)
    (hcanXY : IsOrderThreeCanonicalUnimodularPair X Y)
    (hcanWZ : IsOrderThreeCanonicalUnimodularPair W Z) :
    OrderThreeSamePointSet (LowerTriangularProjectiveLine.mkPoint hXY)
      (LowerTriangularProjectiveLine.mkPoint hWZ) ↔
      W.1 1 1 = X.1 1 1 ∧ Z.1 1 1 = Y.1 1 1 := by
  rw [orderThreeSamePointSet_mkPoint_iff_exists_unit hXY hWZ]
  refine ⟨fun ⟨u, hw, hz⟩ ↦ ?_, fun ⟨hw, hz⟩ ↦ ⟨1, by simp [hw], by simp [hz]⟩⟩
  have hnorm {A B : OrderThreeMat F} (hc : IsOrderThreeCanonicalUnimodularPair A B) :
      (A.1 1 1 = 1 ∧ B.1 1 1 = 0) ∨ B.1 1 1 = 1 := by
    obtain ⟨⟨(⟨_, _⟩ | _) | (⟨_, _, _⟩ | ⟨_, _⟩), ⟨_, _, _⟩ | ⟨_, _⟩⟩, h⟩ :=
      isCanonical_iff_exists_param.mp hc <;>
      (rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; simp [canonicalPairOfParam, ← mkLower3_one])
  rcases hnorm hcanXY with ⟨hx1, hy0⟩ | hy1 <;> rcases hnorm hcanWZ with ⟨hw1, hz0⟩ | hz1
  · exact ⟨hw1.trans hx1.symm, hz0.trans hy0.symm⟩
  · exact False.elim (one_ne_zero (hz1.symm.trans (by rw [hy0, mul_zero] at hz; exact hz)))
  · exact False.elim (u.ne_zero (by rw [hy1, mul_one, hz0] at hz; exact hz.symm))
  · have hu1 : (u : F) = 1 := by rw [hy1, mul_one, hz1] at hz; exact hz.symm
    rw [hu1, one_mul] at hw hz; exact ⟨hw, hz⟩

private def canonicalBotPair :
    ((F × F) ⊕ F) ⊕ ((F × F × F) ⊕ (F × F)) → TernionRing F × TernionRing F
  | Sum.inl (Sum.inl (y₃₂, y₃₃)) => (1, mkLower2 0 y₃₂ y₃₃)
  | Sum.inl (Sum.inr y₃₂) => (mkLower2 1 0 0, mkLower2 0 y₃₂ 1)
  | Sum.inr (Sum.inl (k, x₃₂, x₃₃)) => (mkLower2 k x₃₂ x₃₃, 1)
  | Sum.inr (Sum.inr (k, x₃₂)) => (mkLower2 k x₃₂ 1, mkLower2 1 0 0)

private lemma mkPoint_mem_subsetFamily_iff_botBlock2 {X Y : OrderThreeMat F}
    (hXY : IsUnimodularPair X Y) (idx : ((F × F) ⊕ F) ⊕ ((F × F × F) ⊕ (F × F))) :
    LowerTriangularProjectiveLine.mkPoint hXY ∈ orderThreeProjLineSubsetFamily idx ↔
      ∃ v : (TernionRing F)ˣ,
        botBlock2RingHom X = v.1 * (canonicalBotPair idx).1 ∧
          botBlock2RingHom Y = v.1 * (canonicalBotPair idx).2 := by
  rcases idx with (⟨y₃₂, y₃₃⟩ | y₃₂) | (⟨k, x₃₂, x₃₃⟩ | ⟨k, x₃₂⟩)
  · rw [orderThreeProjLineSubsetFamily_inl_inl, mem_orderThreeProjLineFirstSubset1_iff,
      LowerTriangularProjectiveLine.coe_mkPoint]
    have hfib := firstFiber_iff hXY (X₀ := 1) (Y₀ := mkLower2 0 y₃₂ y₃₃)
    simpa only [liftBot2_one, liftBot2_mkLower2, mkLower3_one (R := F), canonicalBotPair] using hfib
  · rw [orderThreeProjLineSubsetFamily_inl_inr, mem_orderThreeProjLineFirstSubset2_iff,
      LowerTriangularProjectiveLine.coe_mkPoint]
    simpa only [liftBot2_mkLower2, canonicalBotPair] using
      firstFiber_iff hXY (X₀ := mkLower2 1 0 0) (Y₀ := mkLower2 0 y₃₂ 1)
  · rw [orderThreeProjLineSubsetFamily_inr_inl, mem_orderThreeProjLineParamSubset1_iff,
      LowerTriangularProjectiveLine.coe_mkPoint]
    have hfib := paramFiber_iff hXY (X₀ := mkLower2 k x₃₂ x₃₃) (Y₀ := 1)
    simpa only [liftBot2_one, liftBot2_mkLower2, mkLower3_one (R := F), canonicalBotPair] using hfib
  · rw [orderThreeProjLineSubsetFamily_inr_inr, mem_orderThreeProjLineParamSubset2_iff,
      LowerTriangularProjectiveLine.coe_mkPoint]
    simpa only [liftBot2_mkLower2, canonicalBotPair] using
      paramFiber_iff hXY (X₀ := mkLower2 k x₃₂ 1) (Y₀ := mkLower2 1 0 0)

private lemma orderThreeSamePointSubset_iff_exists_subsetFamily {P Q : OrderThreeProj F} :
    OrderThreeSamePointSubset P Q ↔
      ∃ idx, P ∈ orderThreeProjLineSubsetFamily idx ∧ Q ∈ orderThreeProjLineSubsetFamily idx := by
  rw [orderThreeSamePointSubset_iff]
  constructor
  · rintro (⟨y₃₂, y₃₃, h⟩ | ⟨y₃₂, h⟩ | ⟨k, x₃₂, x₃₃, h⟩ | ⟨k, x₃₂, h⟩)
    · exact ⟨Sum.inl (Sum.inl (y₃₂, y₃₃)), h⟩
    · exact ⟨Sum.inl (Sum.inr y₃₂), h⟩
    · exact ⟨Sum.inr (Sum.inl (k, x₃₂, x₃₃)), h⟩
    · exact ⟨Sum.inr (Sum.inr (k, x₃₂)), h⟩
  · rintro ⟨(⟨y₃₂, y₃₃⟩ | y₃₂) | (⟨k, x₃₂, x₃₃⟩ | ⟨k, x₃₂⟩), h⟩
    · exact Or.inl ⟨y₃₂, y₃₃, h⟩
    · exact Or.inr (Or.inl ⟨y₃₂, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨k, x₃₂, x₃₃, h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨k, x₃₂, h⟩))

/-- **General unnormalized same-subset criterion.** Over any field `F`, two unimodular pairs
`(X, Y)` and `(W, Z)` generate points in the same canonical subset of `ℙ(T_3(F))` iff their
lower-right `2 × 2` blocks differ by left multiplication by a unit `u : (TernionRing F)ˣ`. -/
theorem orderThreeSamePointSubset_mkPoint_iff_exists_unit
    {X Y W Z : OrderThreeMat F} (hXY : IsUnimodularPair X Y) (hWZ : IsUnimodularPair W Z) :
    OrderThreeSamePointSubset (LowerTriangularProjectiveLine.mkPoint hXY)
      (LowerTriangularProjectiveLine.mkPoint hWZ) ↔
      ∃ u : (TernionRing F)ˣ,
        mkLower2 (W.1 1 1) (W.1 2 1) (W.1 2 2) = u.1 * mkLower2 (X.1 1 1) (X.1 2 1) (X.1 2 2) ∧
        mkLower2 (Z.1 1 1) (Z.1 2 1) (Z.1 2 2) = u.1 * mkLower2 (Y.1 1 1) (Y.1 2 1) (Y.1 2 2) := by
  rw [orderThreeSamePointSubset_iff_exists_subsetFamily]
  simp only [mkPoint_mem_subsetFamily_iff_botBlock2]
  constructor
  · rintro ⟨idx, ⟨v₁, hvX, hvY⟩, ⟨v₂, hvW, hvZ⟩⟩
    refine ⟨v₂ * v₁⁻¹, ?_, ?_⟩
    · change botBlock2RingHom W = v₂.1 * v₁⁻¹.1 * botBlock2RingHom X
      rw [hvW, hvX, mul_assoc, ← mul_assoc v₁⁻¹.1, v₁.inv_mul, one_mul]
    · change botBlock2RingHom Z = v₂.1 * v₁⁻¹.1 * botBlock2RingHom Y
      rw [hvZ, hvY, mul_assoc, ← mul_assoc v₁⁻¹.1, v₁.inv_mul, one_mul]
  · rintro ⟨u, huW, huZ⟩
    have huniv : LowerTriangularProjectiveLine.mkPoint hXY ∈
        ⋃ idx, orderThreeProjLineSubsetFamily (F := F) idx := by
      rw [iUnion_orderThreeProjLineSubsetFamily_eq_univ]; trivial
    obtain ⟨idx, hmem⟩ := Set.mem_iUnion.mp huniv
    obtain ⟨v, hvX, hvY⟩ := (mkPoint_mem_subsetFamily_iff_botBlock2 hXY idx).mp hmem
    refine ⟨idx, ⟨v, hvX, hvY⟩, ⟨u * v, ?_, ?_⟩⟩
    · rw [Units.val_mul, mul_assoc, ← hvX]; exact huW
    · rw [Units.val_mul, mul_assoc, ← hvY]; exact huZ

private lemma botBlock2_canonicalPairOfParam
    (s : (((F × F) ⊕ F) ⊕ ((F × F × F) ⊕ (F × F))) × ((F × F × F) ⊕ (F × F))) :
    (botBlock2RingHom (canonicalPairOfParam s).1, botBlock2RingHom (canonicalPairOfParam s).2) =
      canonicalBotPair s.1 := by
  rcases s with ⟨(⟨y₃₂, y₃₃⟩ | y₃₂) | (⟨k, x₃₂, x₃₃⟩ | ⟨k, x₃₂⟩), ⟨a, b, c⟩ | ⟨a, b⟩⟩ <;>
    simp [canonicalPairOfParam, canonicalBotPair, ← mkLower3_one, ← mkLower2_one]

/-- **Canonical-representative same-subset criterion.** Under
`IsOrderThreeCanonicalUnimodularPair`, two unimodular pairs `(X, Y)` and `(W, Z)` generate
points in the same canonical subset of `ℙ(T_3(F))` iff their lower-right `2 × 2` blocks coincide. -/
theorem orderThreeSamePointSubset_mkPoint_iff_of_canonical
    {X Y W Z : OrderThreeMat F} (hXY : IsUnimodularPair X Y) (hWZ : IsUnimodularPair W Z)
    (hcanXY : IsOrderThreeCanonicalUnimodularPair X Y)
    (hcanWZ : IsOrderThreeCanonicalUnimodularPair W Z) :
    OrderThreeSamePointSubset (LowerTriangularProjectiveLine.mkPoint hXY)
      (LowerTriangularProjectiveLine.mkPoint hWZ) ↔
      W.1 1 1 = X.1 1 1 ∧ Z.1 1 1 = Y.1 1 1 ∧
        W.1 2 1 = X.1 2 1 ∧ W.1 2 2 = X.1 2 2 ∧ Z.1 2 1 = Y.1 2 1 ∧ Z.1 2 2 = Y.1 2 2 := by
  constructor
  · intro hsame
    obtain ⟨idx₀, hmXY, hmWZ⟩ := orderThreeSamePointSubset_iff_exists_subsetFamily.mp hsame
    obtain ⟨s₁, hs₁⟩ := isCanonical_iff_exists_param.mp hcanXY
    obtain ⟨s₂, hs₂⟩ := isCanonical_iff_exists_param.mp hcanWZ
    have hp₁ : pointOfParam s₁ = LowerTriangularProjectiveLine.mkPoint hXY :=
      LowerTriangularProjectiveLine.ext (by rw [coe_pointOfParam, hs₁]; rfl)
    have hp₂ : pointOfParam s₂ = LowerTriangularProjectiveLine.mkPoint hWZ :=
      LowerTriangularProjectiveLine.ext (by rw [coe_pointOfParam, hs₂]; rfl)
    have hidx₁ : s₁.1 = idx₀ := eq_of_mem_subsetFamily (hp₁ ▸ pointOfParam_mem s₁) hmXY
    have hidx₂ : s₂.1 = idx₀ := eq_of_mem_subsetFamily (hp₂ ▸ pointOfParam_mem s₂) hmWZ
    have hbot₁ := botBlock2_canonicalPairOfParam s₁
    have hbot₂ := botBlock2_canonicalPairOfParam s₂
    rw [hs₁, hidx₁] at hbot₁; rw [hs₂, hidx₂] at hbot₂
    have hbot := hbot₂.trans hbot₁.symm
    rcases Prod.ext_iff.mp hbot with ⟨hbW, hbZ⟩
    dsimp only at hbW hbZ
    rw [botBlock2RingHom_apply, botBlock2RingHom_apply, mkLower2_inj] at hbW hbZ
    exact ⟨hbW.1, hbZ.1, hbW.2.1, hbW.2.2, hbZ.2.1, hbZ.2.2⟩
  · rintro ⟨hw11, hz11, hw21, hw22, hz21, hz22⟩
    exact (orderThreeSamePointSubset_mkPoint_iff_exists_unit hXY hWZ).mpr
      ⟨1, by simp [hw11, hw21, hw22], by simp [hz11, hz21, hz22]⟩

/-- **Canonical-representative same-subset criterion with matching `(2, 2)` entries.** Under
`IsOrderThreeCanonicalUnimodularPair` and `W.1 1 1 = X.1 1 1`, `Z.1 1 1 = Y.1 1 1`, two
unimodular pairs generate points in the same canonical subset iff their `(3, 2)` and `(3, 3)`
entries agree. -/
theorem orderThreeSamePointSubset_mkPoint_iff_of_canonical_of_diag_eq
    {X Y W Z : OrderThreeMat F} (hXY : IsUnimodularPair X Y) (hWZ : IsUnimodularPair W Z)
    (hcanXY : IsOrderThreeCanonicalUnimodularPair X Y)
    (hcanWZ : IsOrderThreeCanonicalUnimodularPair W Z)
    (hW11 : W.1 1 1 = X.1 1 1) (hZ11 : Z.1 1 1 = Y.1 1 1) :
    OrderThreeSamePointSubset (LowerTriangularProjectiveLine.mkPoint hXY)
      (LowerTriangularProjectiveLine.mkPoint hWZ) ↔
      W.1 2 1 = X.1 2 1 ∧ W.1 2 2 = X.1 2 2 ∧ Z.1 2 1 = Y.1 2 1 ∧ Z.1 2 2 = Y.1 2 2 := by
  rw [orderThreeSamePointSubset_mkPoint_iff_of_canonical hXY hWZ hcanXY hcanWZ]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hW11, hZ11, h⟩⟩

end ProjLineField

/-- **Counterexample to unnormalized same-set criterion over `𝔽₃`.** Over `ZMod 3`, `(1, 0)` and
`(mkLower3 1 0 2 0 0 1, 0)` generate the exact same point in `orderThreeProjLineFirstSet (ZMod 3)`,
yet `W.1 1 1 = 2 ≠ 1 = X.1 1 1`. -/
theorem not_forall_orderThreeSamePointSet_iff_diag_eq_zmodThree :
    ¬ (∀ (X Y W Z : OrderThreeMat (ZMod 3)) (hXY : IsUnimodularPair X Y)
        (hWZ : IsUnimodularPair W Z),
        OrderThreeSamePointSet (LowerTriangularProjectiveLine.mkPoint hXY)
          (LowerTriangularProjectiveLine.mkPoint hWZ) ↔
          W.1 1 1 = X.1 1 1 ∧ Z.1 1 1 = Y.1 1 1) := by
  intro hall
  have htwo : (2 : ZMod 3) ≠ 0 := by decide
  have hXY : IsUnimodularPair (1 : OrderThreeMat (ZMod 3)) 0 := by
    rw [← mkLower3_zero]; exact unimod_first1_inl 0 0 0 0 0
  have hWZ : IsUnimodularPair (mkLower3 (1 : ZMod 3) 0 2 0 0 1) 0 := by
    rw [← mkLower3_zero, isUnimodularPair_mkLower3_iff]
    exact ⟨Or.inl one_ne_zero, Or.inl htwo, Or.inl one_ne_zero⟩
  have hsame : OrderThreeSamePointSet (LowerTriangularProjectiveLine.mkPoint hXY)
      (LowerTriangularProjectiveLine.mkPoint hWZ) :=
    (orderThreeSamePointSet_mkPoint_iff_exists_unit hXY hWZ).mpr
      ⟨Units.mk0 2 htwo, by simp [← mkLower3_one], by simp [← mkLower3_zero]⟩
  have hbad : (2 : ZMod 3) = 1 := by
    simpa [← mkLower3_one] using ((hall _ _ _ _ hXY hWZ).mp hsame).1
  exact absurd hbad (by decide)

/-- **Counterexample to unnormalized same-subset criterion over `𝔽₂`.** Over `ZMod 2`, `(1, 0)` and
`(mkLower3 1 0 1 0 1 1, 0)` satisfy `W.1 1 1 = X.1 1 1` and `Z.1 1 1 = Y.1 1 1` and generate the
exact same point in `orderThreeProjLineFirstSubset1 0 0`, yet `W.1 2 1 = 1 ≠ 0 = X.1 2 1`. -/
theorem not_forall_orderThreeSamePointSubset_iff_entries_eq_zmodTwo :
    ¬ (∀ (X Y W Z : OrderThreeMat (ZMod 2)) (hXY : IsUnimodularPair X Y)
        (hWZ : IsUnimodularPair W Z),
        W.1 1 1 = X.1 1 1 → Z.1 1 1 = Y.1 1 1 →
          (OrderThreeSamePointSubset (LowerTriangularProjectiveLine.mkPoint hXY)
            (LowerTriangularProjectiveLine.mkPoint hWZ) ↔
            W.1 2 1 = X.1 2 1 ∧ W.1 2 2 = X.1 2 2 ∧ Z.1 2 1 = Y.1 2 1 ∧ Z.1 2 2 = Y.1 2 2)) := by
  intro hall
  have hXY : IsUnimodularPair (1 : OrderThreeMat (ZMod 2)) 0 := by
    rw [← mkLower3_zero]; exact unimod_first1_inl 0 0 0 0 0
  have hWZ : IsUnimodularPair (mkLower3 (1 : ZMod 2) 0 1 0 1 1) 0 := by
    rw [← mkLower3_zero, isUnimodularPair_mkLower3_iff]
    exact ⟨Or.inl one_ne_zero, Or.inl one_ne_zero, Or.inl one_ne_zero⟩
  have hu : IsUnit (mkLower2 (1 : ZMod 2) 1 1) :=
    isUnit_mkLower2_iff.mpr ⟨isUnit_one, isUnit_one⟩
  have hsame : OrderThreeSamePointSubset (LowerTriangularProjectiveLine.mkPoint hXY)
      (LowerTriangularProjectiveLine.mkPoint hWZ) :=
    (orderThreeSamePointSubset_mkPoint_iff_exists_unit hXY hWZ).mpr
      ⟨hu.unit, by change mkLower2 1 1 1 = mkLower2 1 1 1 * _; simp [← mkLower3_one],
        by change mkLower2 0 0 0 = mkLower2 1 1 1 * _; simp [← mkLower3_zero]⟩
  have hW11 : (mkLower3 (1 : ZMod 2) 0 1 0 1 1).1 1 1 = (1 : OrderThreeMat (ZMod 2)).1 1 1 := by
    simp [← mkLower3_one]
  have hbad : (1 : ZMod 2) = 0 := by
    simpa [← mkLower3_one] using ((hall _ _ _ _ hXY hWZ hW11 rfl).mp hsame).1
  exact absurd hbad (by decide)

/-! ### 4. Canonical containment characterization and first-subset incidence equations -/

section ContainmentField

variable {F : Type*} [Field F]

private lemma unimod_canonicalBotPair (idx : ((F × F) ⊕ F) ⊕ ((F × F × F) ⊕ (F × F))) :
    IsUnimodularPair (canonicalBotPair idx).1 (canonicalBotPair idx).2 := by
  rcases idx with (⟨y₃₂, y₃₃⟩ | y₃₂) | (⟨k, x₃₂, x₃₃⟩ | ⟨k, x₃₂⟩)
  · exact unimod_bot_first1 y₃₂ y₃₃
  · exact unimod_bot_first2 y₃₂
  · exact unimod_bot_param1 k x₃₂ x₃₃
  · exact unimod_bot_param2 k x₃₂

private lemma stab_canonicalBotPair (idx : ((F × F) ⊕ F) ⊕ ((F × F × F) ⊕ (F × F)))
    {v : (TernionRing F)ˣ} (hX : v.1 * (canonicalBotPair idx).1 = (canonicalBotPair idx).1)
    (hY : v.1 * (canonicalBotPair idx).2 = (canonicalBotPair idx).2) : v.1 = 1 := by
  rcases idx with (⟨y₃₂, y₃₃⟩ | y₃₂) | (⟨k, x₃₂, x₃₃⟩ | ⟨k, x₃₂⟩)
  · exact stab_bot_first1 y₃₂ y₃₃ hX hY
  · exact stab_bot_first2 y₃₂ hX hY
  · exact stab_bot_param1 k x₃₂ x₃₃ hX hY
  · exact stab_bot_param2 k x₃₂ hX hY

/-- **Canonical submodule containment characterization.** Over any field `F`, if `(X, Y)` satisfies
`IsOrderThreeCanonicalUnimodularPair X Y` and `(P, R)` belongs to one of the four normalized
lower-right pair families, then `cyclicSubmodule P R ≤ cyclicSubmodule X Y` holds iff their
lower-right `2 × 2` blocks agree and the linear column-`1` incidence equations hold. -/
theorem orderThreeCanonical_le_iff {P R X Y : OrderThreeMat F}
    (hXY : IsOrderThreeCanonicalUnimodularPair X Y)
    (hPR :
      (∃ p₂₁ p₃₁ r₂₁ r₃₁ r₃₂ r₃₃ : F,
        P = mkLower3 0 p₂₁ 1 p₃₁ 0 1 ∧ R = mkLower3 0 r₂₁ 0 r₃₁ r₃₂ r₃₃) ∨
      (∃ p₂₁ p₃₁ r₂₁ r₃₁ r₃₂ : F,
        P = mkLower3 0 p₂₁ 1 p₃₁ 0 0 ∧ R = mkLower3 0 r₂₁ 0 r₃₁ r₃₂ 1) ∨
      (∃ k p₂₁ p₃₁ p₃₂ p₃₃ r₂₁ r₃₁ : F,
        P = mkLower3 0 p₂₁ k p₃₁ p₃₂ p₃₃ ∧ R = mkLower3 0 r₂₁ 1 r₃₁ 0 1) ∨
      (∃ k p₂₁ p₃₁ p₃₂ r₂₁ r₃₁ : F,
        P = mkLower3 0 p₂₁ k p₃₁ p₃₂ 1 ∧ R = mkLower3 0 r₂₁ 1 r₃₁ 0 0)) :
    cyclicSubmodule P R ≤ cyclicSubmodule X Y ↔
      (X.1 1 1 = P.1 1 1 ∧ X.1 2 1 = P.1 2 1 ∧ X.1 2 2 = P.1 2 2 ∧
        Y.1 1 1 = R.1 1 1 ∧ Y.1 2 1 = R.1 2 1 ∧ Y.1 2 2 = R.1 2 2) ∧
      (Y.1 0 0 = 1 ∧ Y.1 1 0 = 0 ∧ Y.1 2 0 = 0 →
        X.1 1 0 = P.1 1 0 - R.1 1 0 * X.1 0 0 ∧ X.1 2 0 = P.1 2 0 - R.1 2 0 * X.1 0 0) ∧
      (X.1 0 0 = 1 ∧ X.1 1 0 = 0 ∧ X.1 2 0 = 0 →
        Y.1 1 0 = R.1 1 0 - P.1 1 0 * Y.1 0 0 ∧ Y.1 2 0 = R.1 2 0 - P.1 2 0 * Y.1 0 0) := by
  have hPR_idx : P.1 0 0 = 0 ∧ R.1 0 0 = 0 ∧
      ∃ idxPR, (botBlock2RingHom P, botBlock2RingHom R) = canonicalBotPair idxPR := by
    rcases hPR with ⟨_, _, _, _, r₃₂, r₃₃, rfl, rfl⟩ | ⟨_, _, _, _, r₃₂, rfl, rfl⟩ |
      ⟨k, _, _, p₃₂, p₃₃, _, _, rfl, rfl⟩ | ⟨k, _, _, p₃₂, _, _, rfl, rfl⟩
    · exact ⟨rfl, rfl, Sum.inl (Sum.inl (r₃₂, r₃₃)), by simp [canonicalBotPair, ← mkLower2_one]⟩
    · exact ⟨rfl, rfl, Sum.inl (Sum.inr r₃₂), by simp [canonicalBotPair]⟩
    · exact ⟨rfl, rfl, Sum.inr (Sum.inl (k, p₃₂, p₃₃)), by simp [canonicalBotPair, ← mkLower2_one]⟩
    · exact ⟨rfl, rfl, Sum.inr (Sum.inr (k, p₃₂)), by simp [canonicalBotPair]⟩
  obtain ⟨hP00, hR00, idxPR, hbotPR⟩ := hPR_idx
  obtain ⟨s, hs⟩ := isCanonical_iff_exists_param.mp hXY
  have hcolXY : (X.1 0 0 = 1 ∧ X.1 1 0 = 0 ∧ X.1 2 0 = 0) ∨
      (Y.1 0 0 = 1 ∧ Y.1 1 0 = 0 ∧ Y.1 2 0 = 0) := by
    rcases s with ⟨(⟨_, _⟩ | _) | (⟨_, _, _⟩ | ⟨_, _⟩), ⟨_, _, _⟩ | ⟨_, _⟩⟩ <;>
      (rcases Prod.ext_iff.mp hs with ⟨rfl, rfl⟩; simp [canonicalPairOfParam, ← mkLower3_one])
  rw [cyclicSubmodule_le_iff]
  constructor
  · rintro ⟨A, hAX, hAY⟩
    have hbAX := congrArg botBlock2RingHom hAX; rw [map_mul] at hbAX
    have hbAY := congrArg botBlock2RingHom hAY; rw [map_mul] at hbAY
    have hbotXY := botBlock2_canonicalPairOfParam s; rw [hs] at hbotXY
    rcases Prod.ext_iff.mp hbotXY with ⟨hbX, hbY⟩
    rcases Prod.ext_iff.mp hbotPR with ⟨hbP, hbR⟩
    dsimp only at hbX hbY hbP hbR
    rw [hbX, hbP] at hbAX; rw [hbY, hbR] at hbAY
    have hunimPR := unimod_canonicalBotPair idxPR
    have huA : IsUnit (botBlock2RingHom A) := by
      rw [eq_mkLower2 (botBlock2RingHom A), isUnit_mkLower2_iff]
      have h0 : (botBlock2RingHom A).1 0 0 ≠ 0 := fun h0 ↦ by
        rw [eq_mkLower2 (botBlock2RingHom A), eq_mkLower2 (canonicalBotPair s.1).1,
          eq_mkLower2 (canonicalBotPair idxPR).1, mkLower2_mul, mkLower2_inj] at hbAX
        rw [eq_mkLower2 (botBlock2RingHom A), eq_mkLower2 (canonicalBotPair s.1).2,
          eq_mkLower2 (canonicalBotPair idxPR).2, mkLower2_mul, mkLower2_inj] at hbAY
        exact (hunimPR 0).elim (fun h ↦ h (by rw [← hbAX.1, h0, zero_mul]))
          (fun h ↦ h (by rw [← hbAY.1, h0, zero_mul]))
      have h1 : (botBlock2RingHom A).1 1 1 ≠ 0 := fun h1 ↦ by
        rw [eq_mkLower2 (botBlock2RingHom A), eq_mkLower2 (canonicalBotPair s.1).1,
          eq_mkLower2 (canonicalBotPair idxPR).1, mkLower2_mul, mkLower2_inj] at hbAX
        rw [eq_mkLower2 (botBlock2RingHom A), eq_mkLower2 (canonicalBotPair s.1).2,
          eq_mkLower2 (canonicalBotPair idxPR).2, mkLower2_mul, mkLower2_inj] at hbAY
        exact (hunimPR 1).elim (fun h ↦ h (by rw [← hbAX.2.2, h1, zero_mul]))
          (fun h ↦ h (by rw [← hbAY.2.2, h1, zero_mul]))
      exact ⟨h0.isUnit, h1.isUnit⟩
    have hQ : LowerTriangularProjectiveLine.mkPoint
        (isUnimodularPair_liftBot2 1 0 0 1 0 0 (Or.inl one_ne_zero) hunimPR) ∈
        orderThreeProjLineSubsetFamily idxPR ∩ orderThreeProjLineSubsetFamily s.1 :=
      ⟨(mkPoint_mem_subsetFamily_iff_botBlock2 _ idxPR).mpr
        ⟨1, by rw [Units.val_one, one_mul]; exact botBlock2_liftBot2 1 0 0 _,
          by rw [Units.val_one, one_mul]; exact botBlock2_liftBot2 1 0 0 _⟩,
       (mkPoint_mem_subsetFamily_iff_botBlock2 _ s.1).mpr
        ⟨huA.unit, (botBlock2_liftBot2 1 0 0 _).trans hbAX.symm,
          (botBlock2_liftBot2 1 0 0 _).trans hbAY.symm⟩⟩
    have hidx : idxPR = s.1 := eq_of_mem_subsetFamily hQ.1 hQ.2
    subst hidx
    have hAbot1 : botBlock2RingHom A = 1 :=
      stab_canonicalBotPair s.1 (v := huA.unit) hbAX hbAY
    have hA00 : A.1 0 0 = 0 := by
      have hx00 : (A * X).1 0 0 = P.1 0 0 := by rw [hAX]
      have hy00 : (A * Y).1 0 0 = R.1 0 0 := by rw [hAY]
      conv_lhs at hx00 => rw [eq_mkLower3 A, eq_mkLower3 X]; simp
      conv_lhs at hy00 => rw [eq_mkLower3 A, eq_mkLower3 Y]; simp
      rcases hcolXY with ⟨h1, _, _⟩ | ⟨h1, _, _⟩
      · simpa [h1, hP00] using hx00
      · simpa [h1, hR00] using hy00
    have hAeq : A = mkLower3 0 (A.1 1 0) 1 (A.1 2 0) 0 1 := by
      have h := eq_liftBot2 A; rw [hA00, hAbot1, liftBot2_one] at h; exact h
    rw [hAeq] at hAX hAY
    conv_lhs at hAX => rw [eq_mkLower3 X]
    conv_rhs at hAX => rw [eq_mkLower3 P]
    conv_lhs at hAY => rw [eq_mkLower3 Y]
    conv_rhs at hAY => rw [eq_mkLower3 R]
    rw [mkLower3_mul, mkLower3_inj] at hAX hAY
    have hhbX : botBlock2RingHom X = botBlock2RingHom P := hbX.trans hbP.symm
    have hhbY : botBlock2RingHom Y = botBlock2RingHom R := hbY.trans hbR.symm
    rw [botBlock2RingHom_apply, botBlock2RingHom_apply, mkLower2_inj] at hhbX hhbY
    refine ⟨⟨hhbX.1, hhbX.2.1, hhbX.2.2, hhbY.1, hhbY.2.1, hhbY.2.2⟩,
      fun ⟨hy1, hy2, hy3⟩ ↦ ⟨by linear_combination hAX.2.1 - X.1 0 0 * (hAY.2.1 -
        A.1 1 0 * hy1 - hy2), by linear_combination hAX.2.2.2.1 - X.1 0 0 * (hAY.2.2.2.1 -
        A.1 2 0 * hy1 - hy3)⟩,
      fun ⟨hx1, hx2, hx3⟩ ↦ ⟨by linear_combination hAY.2.1 - Y.1 0 0 * (hAX.2.1 -
        A.1 1 0 * hx1 - hx2), by linear_combination hAY.2.2.2.1 - Y.1 0 0 * (hAX.2.2.2.1 -
        A.1 2 0 * hx1 - hx3)⟩⟩
  · rintro ⟨⟨hb1, hb2, hb3, hb4, hb5, hb6⟩, hcondY, hcondX⟩
    rcases hcolXY with hXcol | hYcol
    · obtain ⟨hy21, hy31⟩ := hcondX hXcol
      refine ⟨mkLower3 0 (P.1 1 0) 1 (P.1 2 0) 0 1, ?_, ?_⟩
      · conv_lhs => rw [eq_mkLower3 X]
        conv_rhs => rw [eq_mkLower3 P]
        rw [mkLower3_mul, mkLower3_inj]
        exact ⟨by simp [hP00], by linear_combination P.1 1 0 * hXcol.1 + hXcol.2.1,
          by simpa using hb1, by linear_combination P.1 2 0 * hXcol.1 + hXcol.2.2,
          by simpa using hb2, by simpa using hb3⟩
      · conv_lhs => rw [eq_mkLower3 Y]
        conv_rhs => rw [eq_mkLower3 R]
        rw [mkLower3_mul, mkLower3_inj]
        exact ⟨by simp [hR00], by linear_combination hy21, by simpa using hb4,
          by linear_combination hy31, by simpa using hb5, by simpa using hb6⟩
    · obtain ⟨hx21, hx31⟩ := hcondY hYcol
      refine ⟨mkLower3 0 (R.1 1 0) 1 (R.1 2 0) 0 1, ?_, ?_⟩
      · conv_lhs => rw [eq_mkLower3 X]
        conv_rhs => rw [eq_mkLower3 P]
        rw [mkLower3_mul, mkLower3_inj]
        exact ⟨by simp [hP00], by linear_combination hx21, by simpa using hb1,
          by linear_combination hx31, by simpa using hb2, by simpa using hb3⟩
      · conv_lhs => rw [eq_mkLower3 Y]
        conv_rhs => rw [eq_mkLower3 R]
        rw [mkLower3_mul, mkLower3_inj]
        exact ⟨by simp [hR00], by linear_combination R.1 1 0 * hYcol.1 + hYcol.2.1,
          by simpa using hb4, by linear_combination R.1 2 0 * hYcol.1 + hYcol.2.2,
          by simpa using hb5, by simpa using hb6⟩

/-- Explicit left-multiplier equations for the `Sum.inl` generators of
`orderThreeProjLineFirstSubset1 y₃₂ y₃₃`. -/
theorem mul_orderThreeFirstSubset1_inl_eq_iff (A : OrderThreeMat F)
    (p₂₁ p₃₁ r₂₁ r₃₁ y₁₁ y₂₁ y₃₁ y₃₂ y₃₃ : F) :
    A * 1 = mkLower3 0 p₂₁ 1 p₃₁ 0 1 ∧
      A * mkLower3 y₁₁ y₂₁ 0 y₃₁ y₃₂ y₃₃ = mkLower3 0 r₂₁ 0 r₃₁ y₃₂ y₃₃ ↔
      A.1 0 0 = 0 ∧ A.1 2 1 = 0 ∧ A.1 1 1 = 1 ∧ A.1 2 2 = 1 ∧
        A.1 1 0 = p₂₁ ∧ A.1 2 0 = p₃₁ ∧ r₂₁ = p₂₁ * y₁₁ + y₂₁ ∧ r₃₁ = p₃₁ * y₁₁ + y₃₁ := by
  rw [mul_one]
  constructor
  · rintro ⟨rfl, hAY⟩
    rw [mkLower3_mul, mkLower3_inj] at hAY
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by linear_combination -hAY.2.1,
      by linear_combination -hAY.2.2.2.1⟩
  · rintro ⟨ha00, ha21, ha11, ha22, ha10, ha20, hr21, hr31⟩
    have hA : A = mkLower3 0 p₂₁ 1 p₃₁ 0 1 := by
      rw [eq_mkLower3 A, ha00, ha10, ha11, ha20, ha21, ha22]
    refine ⟨hA, ?_⟩
    rw [hA, mkLower3_mul, mkLower3_inj]
    exact ⟨by ring, by linear_combination -hr21, by ring, by linear_combination -hr31,
      by ring, by ring⟩

/-- Explicit left-multiplier equations for the `Sum.inr` (vertical) generators of
`orderThreeProjLineFirstSubset1 y₃₂ y₃₃`. -/
theorem mul_orderThreeFirstSubset1_inr_eq_iff (A : OrderThreeMat F)
    (p₂₁ p₃₁ r₂₁ r₃₁ x₂₁ x₃₁ y₃₂ y₃₃ : F) :
    A * mkLower3 0 x₂₁ 1 x₃₁ 0 1 = mkLower3 0 p₂₁ 1 p₃₁ 0 1 ∧
      A * mkLower3 1 0 0 0 y₃₂ y₃₃ = mkLower3 0 r₂₁ 0 r₃₁ y₃₂ y₃₃ ↔
      A.1 0 0 = 0 ∧ A.1 2 1 = 0 ∧ A.1 1 1 = 1 ∧ A.1 2 2 = 1 ∧
        A.1 1 0 = r₂₁ ∧ A.1 2 0 = r₃₁ ∧ p₂₁ = x₂₁ ∧ p₃₁ = x₃₁ := by
  constructor
  · rintro ⟨hAX, hAY⟩
    rw [eq_mkLower3 A, mkLower3_mul, mkLower3_inj] at hAX hAY
    have ha00 : A.1 0 0 = 0 := by simpa using hAY.1
    have ha11 : A.1 1 1 = 1 := by simpa using hAX.2.2.1
    have ha22 : A.1 2 2 = 1 := by simpa using hAX.2.2.2.2.2
    have ha21 : A.1 2 1 = 0 := by linear_combination hAX.2.2.2.2.1
    exact ⟨ha00, ha21, ha11, ha22, by linear_combination hAY.2.1,
      by linear_combination hAY.2.2.2.1, by linear_combination -hAX.2.1 + x₂₁ * ha11,
      by linear_combination -hAX.2.2.2.1 + x₂₁ * ha21 + x₃₁ * ha22⟩
  · rintro ⟨ha00, ha21, ha11, ha22, ha10, ha20, rfl, rfl⟩
    have hA : A = mkLower3 0 r₂₁ 1 r₃₁ 0 1 := by
      rw [eq_mkLower3 A, ha00, ha10, ha11, ha20, ha21, ha22]
    rw [hA]; simp

/-- Submodule containment characterization for the `Sum.inl` branch of
`orderThreeProjLineFirstSubset1 y₃₂ y₃₃`. -/
theorem orderThreeFirstSubset1_le_inl_iff (p₂₁ p₃₁ r₂₁ r₃₁ y₁₁ y₂₁ y₃₁ y₃₂ y₃₃ : F) :
    cyclicSubmodule (mkLower3 0 p₂₁ 1 p₃₁ 0 1) (mkLower3 0 r₂₁ 0 r₃₁ y₃₂ y₃₃) ≤
      cyclicSubmodule 1 (mkLower3 y₁₁ y₂₁ 0 y₃₁ y₃₂ y₃₃) ↔
      r₂₁ = p₂₁ * y₁₁ + y₂₁ ∧ r₃₁ = p₃₁ * y₁₁ + y₃₁ := by
  rw [cyclicSubmodule_le_iff]
  simp_rw [mul_orderThreeFirstSubset1_inl_eq_iff]
  exact ⟨fun ⟨_, _, _, _, _, _, _, hr21, hr31⟩ ↦ ⟨hr21, hr31⟩,
    fun ⟨hr21, hr31⟩ ↦ ⟨mkLower3 0 p₂₁ 1 p₃₁ 0 1, rfl, rfl, rfl, rfl, rfl, rfl, hr21, hr31⟩⟩

/-- Submodule containment characterization for the `Sum.inr` (vertical) branch of
`orderThreeProjLineFirstSubset1 y₃₂ y₃₃`. -/
theorem orderThreeFirstSubset1_le_inr_iff (p₂₁ p₃₁ r₂₁ r₃₁ x₂₁ x₃₁ y₃₂ y₃₃ : F) :
    cyclicSubmodule (mkLower3 0 p₂₁ 1 p₃₁ 0 1) (mkLower3 0 r₂₁ 0 r₃₁ y₃₂ y₃₃) ≤
      cyclicSubmodule (mkLower3 0 x₂₁ 1 x₃₁ 0 1) (mkLower3 1 0 0 0 y₃₂ y₃₃) ↔
      p₂₁ = x₂₁ ∧ p₃₁ = x₃₁ := by
  rw [cyclicSubmodule_le_iff]
  simp_rw [mul_orderThreeFirstSubset1_inr_eq_iff]
  exact ⟨fun ⟨_, _, _, _, _, _, _, hp21, hp31⟩ ↦ ⟨hp21, hp31⟩,
    fun ⟨hp21, hp31⟩ ↦ ⟨mkLower3 0 r₂₁ 1 r₃₁ 0 1, rfl, rfl, rfl, rfl, rfl, rfl, hp21, hp31⟩⟩

end ContainmentField

end Papers.arxiv_1903_04287
