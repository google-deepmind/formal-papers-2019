module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alberto Del Pia, Dion Gijswijt, Jeff Linderoth,
and Haoran Zhu, "Integer packing sets form a well-quasi-ordering", arXiv:1911.12841 (v3),
https://arxiv.org/abs/1911.12841. Original paper copyright (c) 2019 Alberto Del Pia, Dion Gijswijt,
Jeff Linderoth, and Haoran Zhu, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md.
-/

public import Papers.arxiv_1911_12841.Defs

import Papers.arxiv_1911_12841.OrderPreliminaries

/-!
# Well-Quasi-Ordering and Block Decomposition of Integer Packing Sets

This module formalizes the main well-quasi-ordering theorem for integer packing sets and the
structural block-decomposition corollary from Sections 1 and 3 of Alberto Del Pia, Dion Gijswijt,
Jeff Linderoth, and Haoran Zhu, *Integer packing sets form a well-quasi-ordering*
(`arXiv:1911.12841v3`), under standard Lean axioms:

1. **Coordinate slices of integer packing sets**: last-coordinate slices
   `Papers.arxiv_1911_12841.packingSlice` reducing integer packing sets in $\mathbb{R}^{n+1}$ to
   antitone sequences of integer packing sets in $\mathbb{R}^n$ ordered componentwise by inclusion.
2. **Well-quasi-ordering of integer packing sets**: inductive proof that integer packing sets in
   $\mathbb{R}^n$ (and lower sets of $\mathbb{N}^n$) form a well-quasi-order under inclusion,
   together with finite-basis extraction for arbitrary indexed families of integer packing sets.
3. **Finite block decomposition**: counterexample showing that the literal positive-index block
   definition using $[m] = \{1, \dots, m\}$ omits $\{0\} \subseteq \mathbb{N}^1$, and proof of the
   sharp finite initial-segment block decomposition characterizing integer packing sets in
   $\mathbb{R}^n$.

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_1911_12841`:

- `packingSlice`, `packingSlice_def`, `mem_packingSlice_iff`,
  `IsIntegerPackingSet.packingSlice`, `IsIntegerPackingSet.antitone_packingSlice`,
  `IsIntegerPackingSet.subset_iff_forall_packingSlice_subset`: coordinate slices of integer packing
  sets in $\mathbb{R}^{n+1}$, their downward closure, antitonicity, and inclusion characterization.
- `instWellQuasiOrderedLEIntegerPackingSet`, `wellQuasiOrdered_integerPackingSet`,
  `partiallyWellOrderedOn_setOf_isIntegerPackingSet`, `instWellQuasiOrderedLELowerSetNat`,
  `exists_finset_integerPackingSet_basis`, `exists_nonempty_finset_integerPackingSet_basis`:
  well-quasi-ordering of integer packing sets and lower sets in $\mathbb{N}^n$, and finite inclusion
  bases for indexed families.
- `IsPositiveIndexBlock`, `isPositiveIndexBlock_def`, `isPositiveIndexBlock_iff`,
  `isIntegerPackingSet_singleton_zero`, `singleton_zero_not_sUnion_isPositiveIndexBlock`,
  `exists_isIntegerPackingSet_not_finset_biUnion_isPositiveIndexBlock`: literal positive-index
  blocks from `[m] = {1, ..., m}` and the one-dimensional counterexample `Q = {0}`.
- `IsPackingBlock`, `isPackingBlock_def`, `isPackingBlock_iff`,
  `IsPackingBlock.isIntegerPackingSet`, `isPackingBlock_of_isIntegerPackingSet_fin_one`,
  `IsIntegerPackingSet.exists_finset_isPackingBlock_biUnion_eq`,
  `isIntegerPackingSet_iff_exists_finset_isPackingBlock_biUnion_eq`: initial-segment packing blocks
  and the finite block-union characterization of integer packing sets.

## Source correspondence

- `IPS_WQO.tex` (`arXiv:1911.12841v3`), Section 1 and Section 3:
  - Slices of integer packing sets in $\mathbb{R}^{n+1}$ (lines 358–360): `packingSlice`,
    `packingSlice_def`, `mem_packingSlice_iff`, `IsIntegerPackingSet.packingSlice`,
    `IsIntegerPackingSet.antitone_packingSlice`,
    `IsIntegerPackingSet.subset_iff_forall_packingSlice_subset`.
  - Theorem 1 (lines 165–168 and proof lines 358–361):
    `instWellQuasiOrderedLEIntegerPackingSet`, `wellQuasiOrdered_integerPackingSet`,
    `partiallyWellOrderedOn_setOf_isIntegerPackingSet`, `instWellQuasiOrderedLELowerSetNat`,
    `exists_finset_integerPackingSet_basis`, `exists_nonempty_finset_integerPackingSet_basis`.
  - Corollary 1 (block decomposition, lines 366–373): `IsPositiveIndexBlock`,
    `isPositiveIndexBlock_def`, `isPositiveIndexBlock_iff`, `isIntegerPackingSet_singleton_zero`,
    `singleton_zero_not_sUnion_isPositiveIndexBlock`,
    `exists_isIntegerPackingSet_not_finset_biUnion_isPositiveIndexBlock`, `IsPackingBlock`,
    `isPackingBlock_def`, `isPackingBlock_iff`, `IsPackingBlock.isIntegerPackingSet`,
    `isPackingBlock_of_isIntegerPackingSet_fin_one`,
    `IsIntegerPackingSet.exists_finset_isPackingBlock_biUnion_eq`,
    `isIntegerPackingSet_iff_exists_finset_isPackingBlock_biUnion_eq`.

## Formalization notes

In `IPS_WQO.tex` (`arXiv:1911.12841v3`), line 366 defines an $n$-dimensional block as a product
$X_1 \times \cdots \times X_n$ in which each factor $X_j$ equals $\mathbb{N}$ or
$[n] = \{1, \dots, n\}$ (defined on line 162 without $0$). Under that literal definition
(`Papers.arxiv_1911_12841.IsPositiveIndexBlock`), every nonempty positive-index block in dimension
$1$ omits $0$ unless its factor is all of $\mathbb{N}$, so the singleton integer packing set
$Q = \{0\} \subseteq \mathbb{N}^1$ is not a union of positive-index blocks
(`Papers.arxiv_1911_12841.singleton_zero_not_sUnion_isPositiveIndexBlock`,
`Papers.arxiv_1911_12841.exists_isIntegerPackingSet_not_finset_biUnion_isPositiveIndexBlock`).
The proof on lines 370–372 instead uses initial segments $\{0, 1, \dots, i\}$ and $\emptyset$, i.e.,
factors of the form $\{k \in \mathbb{N} \mid k < m\}$ for $m \in \mathbb{N}$; this initial-segment
formulation is formalized as `Papers.arxiv_1911_12841.IsPackingBlock` and proved in
`Papers.arxiv_1911_12841.IsIntegerPackingSet.exists_finset_isPackingBlock_biUnion_eq`.
-/

@[expose] public section

namespace Papers.arxiv_1911_12841

/-! ### 1. Coordinate slices of integer packing sets -/

/-- The `i`-th last-coordinate slice `{x ∈ nonnegIntPoints n | Fin.snoc x (i : ℝ) ∈ S}` of a subset
`S` of `Fin (n + 1) → ℝ` at height `i : ℕ`. -/
def packingSlice {n : ℕ} (S : Set (Fin (n + 1) → ℝ)) (i : ℕ) : Set (Fin n → ℝ) :=
  {x ∈ nonnegIntPoints n | Fin.snoc x (i : ℝ) ∈ S}

/-- Definitional equality for `packingSlice`. -/
theorem packingSlice_def {n : ℕ} (S : Set (Fin (n + 1) → ℝ)) (i : ℕ) :
    packingSlice S i = {x ∈ nonnegIntPoints n | Fin.snoc x (i : ℝ) ∈ S} :=
  rfl

/-- Membership in `packingSlice S i` holds if and only if `x ∈ nonnegIntPoints n` and
`Fin.snoc x (i : ℝ) ∈ S`. -/
@[simp, grind =]
theorem mem_packingSlice_iff {n : ℕ} {S : Set (Fin (n + 1) → ℝ)} {i : ℕ} {x : Fin n → ℝ} :
    x ∈ packingSlice S i ↔ x ∈ nonnegIntPoints n ∧ Fin.snoc x (i : ℝ) ∈ S :=
  Iff.rfl

private lemma snoc_natCast_eq {n : ℕ} (z : Fin n → ℕ) (i : ℕ) :
    Fin.snoc (fun j : Fin n ↦ (z j : ℝ)) (i : ℝ) =
      fun j : Fin (n + 1) ↦ ((Fin.snoc (α := fun _ ↦ ℕ) z i j : ℕ) : ℝ) := by
  ext j
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · simp
  · simp

private lemma snoc_mem_nonnegIntPoints {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ nonnegIntPoints n) (i : ℕ) :
    Fin.snoc x (i : ℝ) ∈ nonnegIntPoints (n + 1) := by
  obtain ⟨z, rfl⟩ := mem_nonnegIntPoints_iff_exists_nat.mp hx
  rw [snoc_natCast_eq]
  exact natCast_mem_nonnegIntPoints (Fin.snoc z i)

/-- Every coordinate slice `packingSlice S i` of an integer packing set `S` in `Fin (n + 1) → ℝ`
is an integer packing set in `Fin n → ℝ`. -/
theorem IsIntegerPackingSet.packingSlice {n : ℕ} {S : Set (Fin (n + 1) → ℝ)}
    (hS : IsIntegerPackingSet S) (i : ℕ) :
    IsIntegerPackingSet (Papers.arxiv_1911_12841.packingSlice S i) := by
  refine isIntegerPackingSet_iff.mpr ⟨fun _ hx ↦ (mem_packingSlice_iff.mp hx).1, ?_⟩
  intro x y hx hy hle
  rw [mem_packingSlice_iff] at hx ⊢
  refine ⟨hy, hS.mem_of_le hx.2 (snoc_mem_nonnegIntPoints hy i) fun j ↦ ?_⟩
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · simp
  · simpa using hle k

/-- For any integer packing set `S` in `Fin (n + 1) → ℝ`, the sequence of slices
`i ↦ packingSlice S i` is antitone with respect to set inclusion. -/
theorem IsIntegerPackingSet.antitone_packingSlice {n : ℕ} {S : Set (Fin (n + 1) → ℝ)}
    (hS : IsIntegerPackingSet S) :
    Antitone (Papers.arxiv_1911_12841.packingSlice S) := by
  intro i j hij x hx
  rw [mem_packingSlice_iff] at hx ⊢
  refine ⟨hx.1, hS.mem_of_le hx.2 (snoc_mem_nonnegIntPoints hx.1 i) fun k ↦ ?_⟩
  refine Fin.lastCases ?_ (fun m ↦ ?_) k
  · simp [hij]
  · simp

/-- Two integer packing sets `S` and `T` in `Fin (n + 1) → ℝ` satisfy `S ⊆ T` if and only if
`packingSlice S i ⊆ packingSlice T i` holds for every `i : ℕ`. -/
theorem IsIntegerPackingSet.subset_iff_forall_packingSlice_subset {n : ℕ}
    {S T : Set (Fin (n + 1) → ℝ)} (hS : IsIntegerPackingSet S) (hT : IsIntegerPackingSet T) :
    S ⊆ T ↔
      ∀ i : ℕ, Papers.arxiv_1911_12841.packingSlice S i ⊆
        Papers.arxiv_1911_12841.packingSlice T i := by
  change (⟨S, hS⟩ : {Q // IsIntegerPackingSet Q}) ≤ ⟨T, hT⟩ ↔ _
  rw [← (lowerSetNatOrderIsoIntegerPackingSet (n + 1)).symm.le_iff_le]
  change ((lowerSetNatOrderIsoIntegerPackingSet (n + 1)).symm ⟨S, hS⟩ : Set (Fin (n + 1) → ℕ)) ⊆
      ((lowerSetNatOrderIsoIntegerPackingSet (n + 1)).symm ⟨T, hT⟩ : Set (Fin (n + 1) → ℕ)) ↔ _
  rw [lowerSetNatOrderIsoIntegerPackingSet_symm_apply,
    lowerSetNatOrderIsoIntegerPackingSet_symm_apply]
  constructor
  · intro hsub i x hx
    rw [mem_packingSlice_iff] at hx ⊢
    obtain ⟨z, rfl⟩ := mem_nonnegIntPoints_iff_exists_nat.mp hx.1
    refine ⟨hx.1, ?_⟩
    rw [snoc_natCast_eq] at hx ⊢
    exact hsub hx.2
  · intro hslice z hz
    let x : Fin n → ℝ := fun j ↦ (z j.castSucc : ℝ)
    let i : ℕ := z (Fin.last n)
    have hsnoc : Fin.snoc x (i : ℝ) = fun j ↦ (z j : ℝ) := by
      ext j
      refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · simp [i]
      · simp [x]
    have hzS : (fun j ↦ (z j : ℝ)) ∈ S := hz
    rw [← hsnoc] at hzS
    have hxS : x ∈ Papers.arxiv_1911_12841.packingSlice S i :=
      mem_packingSlice_iff.mpr ⟨natCast_mem_nonnegIntPoints _, hzS⟩
    have hxT : Fin.snoc x (i : ℝ) ∈ T := (mem_packingSlice_iff.mp (hslice i hxS)).2
    rw [hsnoc] at hxT
    exact hxT

/-! ### 2. Well-quasi-ordering of integer packing sets -/

private def packingSliceOrderEmbedding (n : ℕ) :
    {Q : Set (Fin (n + 1) → ℝ) // IsIntegerPackingSet Q} ↪o
      {f : ℕ → {Q : Set (Fin n → ℝ) // IsIntegerPackingSet Q} // Antitone f} :=
  OrderEmbedding.ofMapLEIff
    (fun Q ↦ ⟨fun i ↦ ⟨packingSlice Q.1 i, Q.2.packingSlice i⟩,
      fun _ _ hij ↦ Q.2.antitone_packingSlice hij⟩)
    fun {Q₁ Q₂} ↦ (Q₁.2.subset_iff_forall_packingSlice_subset Q₂.2).symm

private theorem wellQuasiOrderedLE_of_orderEmbedding {α β : Type*} [LE α] [LE β]
    [WellQuasiOrderedLE β] (e : α ↪o β) : WellQuasiOrderedLE α :=
  ⟨fun f ↦
    let ⟨m, n, hmn, hle⟩ := wellQuasiOrdered_le (e ∘ f)
    ⟨m, n, hmn, e.map_rel_iff.mp hle⟩⟩

/-- For every `n : ℕ`, the subtype `{Q : Set (Fin n → ℝ) // IsIntegerPackingSet Q}` of integer
packing sets in $\mathbb{R}^n$ is well-quasi-ordered by set inclusion. -/
instance instWellQuasiOrderedLEIntegerPackingSet (n : ℕ) :
    WellQuasiOrderedLE {Q : Set (Fin n → ℝ) // IsIntegerPackingSet Q} := by
  induction n with
  | zero =>
    have : WellQuasiOrderedLE {S : Set (Fin 0 → ℕ) // IsLowerSet S} :=
      Finite.to_wellQuasiOrderedLE
    exact wellQuasiOrderedLE_of_orderEmbedding
      (lowerSetNatOrderIsoIntegerPackingSet 0).symm.toOrderEmbedding
  | succ n ih =>
    have : WellQuasiOrderedLE
        {f : ℕ → {Q : Set (Fin n → ℝ) // IsIntegerPackingSet Q} // Antitone f} :=
      @instWellQuasiOrderedLEAntitone _ _ ih
    exact wellQuasiOrderedLE_of_orderEmbedding (packingSliceOrderEmbedding n)

/-- Integer packing sets in $\mathbb{R}^n$ form a well-quasi-order under set inclusion. -/
theorem wellQuasiOrdered_integerPackingSet (n : ℕ) :
    WellQuasiOrdered
      (fun Q₁ Q₂ : {Q : Set (Fin n → ℝ) // IsIntegerPackingSet Q} ↦
        (Q₁ : Set (Fin n → ℝ)) ⊆ Q₂) :=
  wellQuasiOrdered_le

/-- The set `{Q : Set (Fin n → ℝ) | IsIntegerPackingSet Q}` of integer packing sets in
$\mathbb{R}^n$ is partially well-ordered under `(· ⊆ ·)`. -/
theorem partiallyWellOrderedOn_setOf_isIntegerPackingSet (n : ℕ) :
    {Q : Set (Fin n → ℝ) | IsIntegerPackingSet Q}.PartiallyWellOrderedOn (· ⊆ ·) := by
  rw [Set.partiallyWellOrderedOn_iff_exists_lt]
  intro f hf
  exact wellQuasiOrdered_integerPackingSet n fun k ↦ ⟨f k, hf k⟩

/-- For every `n : ℕ`, the subtype `{S : Set (Fin n → ℕ) // IsLowerSet S}` of lower sets in
`Fin n → ℕ` is well-quasi-ordered by set inclusion. -/
instance instWellQuasiOrderedLELowerSetNat (n : ℕ) :
    WellQuasiOrderedLE {S : Set (Fin n → ℕ) // IsLowerSet S} :=
  wellQuasiOrderedLE_of_orderEmbedding (lowerSetNatOrderIsoIntegerPackingSet n).toOrderEmbedding

/-- Every indexed family `Q : ι → Set (Fin n → ℝ)` of integer packing sets admits a finite index
subset `B : Finset ι` such that each `Q i` contains `Q b` for some `b ∈ B`. -/
theorem exists_finset_integerPackingSet_basis {n : ℕ} {ι : Type*}
    (Q : ι → Set (Fin n → ℝ)) (hQ : ∀ i, IsIntegerPackingSet (Q i)) :
    ∃ B : Finset ι, ∀ i : ι, ∃ b ∈ B, Q b ⊆ Q i := by
  classical
  let q : ι → {S : Set (Fin n → ℝ) // IsIntegerPackingSet S} := fun i ↦ ⟨Q i, hQ i⟩
  have hfb : HasFiniteBasisProperty
      (· ≤ · : {S : Set (Fin n → ℝ) // IsIntegerPackingSet S} → _ → Prop) :=
    (wellQuasiOrderedLE_iff_hasFiniteBasisProperty _).mp inferInstance
  obtain ⟨B₀, hB₀_sub, hB₀_dom⟩ := hfb.exists_finset_subset (Set.range q)
  choose idx hidx using fun b : B₀ ↦ hB₀_sub b.2
  refine ⟨B₀.attach.image idx, fun i ↦ ?_⟩
  obtain ⟨b, hbB₀, hle⟩ := hB₀_dom (q i) ⟨i, rfl⟩
  let b' : B₀ := ⟨b, hbB₀⟩
  refine ⟨idx b', Finset.mem_image_of_mem idx (Finset.mem_attach B₀ b'), ?_⟩
  have heq : Q (idx b') = (b : Set (Fin n → ℝ)) := congrArg Subtype.val (hidx b')
  rw [heq]
  exact hle

/-- Every nonempty indexed family `Q : ι → Set (Fin n → ℝ)` of integer packing sets admits a
nonempty finite index subset `B : Finset ι` such that each `Q i` contains `Q b` for some
`b ∈ B`. -/
theorem exists_nonempty_finset_integerPackingSet_basis {n : ℕ} {ι : Type*} [Nonempty ι]
    (Q : ι → Set (Fin n → ℝ)) (hQ : ∀ i, IsIntegerPackingSet (Q i)) :
    ∃ B : Finset ι, B.Nonempty ∧ ∀ i : ι, ∃ b ∈ B, Q b ⊆ Q i := by
  obtain ⟨B, hB⟩ := exists_finset_integerPackingSet_basis Q hQ
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨b₀, hb₀, -⟩ := hB i₀
  exact ⟨B, ⟨b₀, hb₀⟩, hB⟩

/-! ### 3. Block decomposition of integer packing sets -/

/-- Literal positive-index block in $\mathbb{R}^n$: the coordinatewise real image of a product
$\prod_{j < n} X_j \subseteq \mathbb{N}^n$ in which each factor $X_j$ equals either $\mathbb{N}$ or
$\{1, \dots, m\} = \mathrm{Icc}\, 1\, m$ for some $m \in \mathbb{N}$. -/
def IsPositiveIndexBlock {n : ℕ} (B : Set (Fin n → ℝ)) : Prop :=
  ∃ X : Fin n → Set ℕ,
    (∀ j, X j = Set.univ ∨ ∃ m : ℕ, X j = Set.Icc 1 m) ∧
      B = (fun (z : Fin n → ℕ) (j : Fin n) ↦ (z j : ℝ)) '' Set.univ.pi X

/-- Definitional equality for `IsPositiveIndexBlock`. -/
theorem isPositiveIndexBlock_def {n : ℕ} (B : Set (Fin n → ℝ)) :
    IsPositiveIndexBlock B =
      ∃ X : Fin n → Set ℕ,
        (∀ j, X j = Set.univ ∨ ∃ m : ℕ, X j = Set.Icc 1 m) ∧
          B = (fun (z : Fin n → ℕ) (j : Fin n) ↦ (z j : ℝ)) '' Set.univ.pi X :=
  rfl

/-- Existential characterization of `IsPositiveIndexBlock`. -/
@[simp, grind =]
theorem isPositiveIndexBlock_iff {n : ℕ} {B : Set (Fin n → ℝ)} :
    IsPositiveIndexBlock B ↔
      ∃ X : Fin n → Set ℕ,
        (∀ j, X j = Set.univ ∨ ∃ m : ℕ, X j = Set.Icc 1 m) ∧
          B = (fun (z : Fin n → ℕ) (j : Fin n) ↦ (z j : ℝ)) '' Set.univ.pi X :=
  Iff.rfl

/-- The singleton `{0}` at the origin in `Fin n → ℝ` is an integer packing set. -/
theorem isIntegerPackingSet_singleton_zero (n : ℕ) :
    IsIntegerPackingSet {(0 : Fin n → ℝ)} := by
  refine isIntegerPackingSet_iff.mpr ⟨?_, ?_⟩
  · rintro _ rfl
    exact zero_mem_nonnegIntPoints n
  · rintro _ y rfl hy hle
    rw [Set.mem_singleton_iff]
    exact le_antisymm hle (mem_nonnegIntPoints_iff.mp hy).1

/-- In dimension `1`, the singleton integer packing set `{0}` cannot be written as the union of any
collection (finite or infinite) of literal positive-index blocks `IsPositiveIndexBlock`. -/
theorem singleton_zero_not_sUnion_isPositiveIndexBlock :
    ¬ ∃ ℬ : Set (Set (Fin 1 → ℝ)),
      (∀ B ∈ ℬ, IsPositiveIndexBlock B) ∧ ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) = ⋃₀ ℬ := by
  rintro ⟨ℬ, hℬ, hEq⟩
  have h0_mem : (0 : Fin 1 → ℝ) ∈ ⋃₀ ℬ := by
    rw [← hEq]
    exact Set.mem_singleton (0 : Fin 1 → ℝ)
  obtain ⟨B, hBℬ, h0B⟩ := Set.mem_sUnion.mp h0_mem
  obtain ⟨X, hX, rfl⟩ := isPositiveIndexBlock_iff.mp (hℬ B hBℬ)
  obtain ⟨z, hz, hz0⟩ := h0B
  have hz0_eq : z 0 = 0 := by
    have hreal : (z 0 : ℝ) = 0 := congrFun hz0 0
    exact_mod_cast hreal
  have h0_X0 : 0 ∈ X 0 := by
    have hz0_mem : z 0 ∈ X 0 := hz 0 (Set.mem_univ 0)
    rwa [hz0_eq] at hz0_mem
  have hX0_univ : X 0 = Set.univ := by
    rcases hX 0 with hU | ⟨m, hm⟩
    · exact hU
    · rw [hm] at h0_X0
      exact False.elim (Nat.not_succ_le_zero 0 h0_X0.1)
  have h1_mem_B : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈
      (fun (w : Fin 1 → ℕ) (j : Fin 1) ↦ (w j : ℝ)) '' Set.univ.pi X := by
    refine ⟨fun _ ↦ 1, fun j _ ↦ ?_, by ext; simp⟩
    rw [Fin.eq_zero j, hX0_univ]
    exact Set.mem_univ 1
  have h1_mem_union : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ ⋃₀ ℬ := Set.mem_sUnion.mpr ⟨_, hBℬ, h1_mem_B⟩
  rw [← hEq, Set.mem_singleton_iff] at h1_mem_union
  exact one_ne_zero (congrFun h1_mem_union 0)

/-- There exists an integer packing set `Q` in `Fin 1 → ℝ` realized as `P ∩ intPoints (Fin 1)` for
a packing polyhedron `P` that is not a finite union of literal positive-index blocks
`IsPositiveIndexBlock`. -/
theorem exists_isIntegerPackingSet_not_finset_biUnion_isPositiveIndexBlock :
    ∃ Q : Set (Fin 1 → ℝ),
      (∃ P : Set (Fin 1 → ℝ), IsPackingPolyhedron P ∧ Q = P ∩ intPoints (Fin 1)) ∧
        IsIntegerPackingSet Q ∧
        ¬ ∃ B : Finset (Set (Fin 1 → ℝ)),
          (∀ S ∈ B, IsPositiveIndexBlock S) ∧ Q = ⋃ S ∈ B, S := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let P : Set (Fin 1 → ℝ) := packingPolyhedronOf A 0
  refine ⟨{(0 : Fin 1 → ℝ)}, ⟨P, ?_, ?_⟩, isIntegerPackingSet_singleton_zero 1, ?_⟩
  · exact isPackingPolyhedron_packingPolyhedronOf (fun _ _ ↦ zero_le_one) le_rfl
  · ext x
    simp only [Set.mem_singleton_iff, Set.mem_inter_iff, P, mem_packingPolyhedronOf_iff]
    constructor
    · rintro rfl
      refine ⟨⟨?_, le_rfl⟩, zero_mem_intPoints⟩
      intro i
      simp [A, Matrix.mulVec, dotProduct]
    · rintro ⟨⟨hx_le, hx_nonneg⟩, -⟩
      ext j
      rw [Fin.eq_zero j]
      have h0 : x 0 ≤ 0 := by simpa [A, Matrix.mulVec, dotProduct] using hx_le 0
      exact le_antisymm h0 (hx_nonneg 0)
  · rintro ⟨B, hB, hEq⟩
    refine singleton_zero_not_sUnion_isPositiveIndexBlock ⟨(B : Set (Set (Fin 1 → ℝ))), ?_, ?_⟩
    · intro S hS
      exact hB S hS
    · simpa [Set.sUnion_eq_biUnion] using hEq

/-- An $n$-dimensional packing block in $\mathbb{R}^n$: the coordinatewise real image of a product
$\prod_{j < n} X_j \subseteq \mathbb{N}^n$ in which each factor $X_j$ equals either $\mathbb{N}$ or
an initial segment $\{k \in \mathbb{N} \mid k < m\} = \mathrm{Iio}\, m$ for some $m \in \mathbb{N}$.
-/
def IsPackingBlock {n : ℕ} (B : Set (Fin n → ℝ)) : Prop :=
  ∃ X : Fin n → Set ℕ,
    (∀ j, X j = Set.univ ∨ ∃ m : ℕ, X j = Set.Iio m) ∧
      B = (fun (z : Fin n → ℕ) (j : Fin n) ↦ (z j : ℝ)) '' Set.univ.pi X

/-- Definitional equality for `IsPackingBlock`. -/
theorem isPackingBlock_def {n : ℕ} (B : Set (Fin n → ℝ)) :
    IsPackingBlock B =
      ∃ X : Fin n → Set ℕ,
        (∀ j, X j = Set.univ ∨ ∃ m : ℕ, X j = Set.Iio m) ∧
          B = (fun (z : Fin n → ℕ) (j : Fin n) ↦ (z j : ℝ)) '' Set.univ.pi X :=
  rfl

/-- Existential characterization of `IsPackingBlock`. -/
@[simp, grind =]
theorem isPackingBlock_iff {n : ℕ} {B : Set (Fin n → ℝ)} :
    IsPackingBlock B ↔
      ∃ X : Fin n → Set ℕ,
        (∀ j, X j = Set.univ ∨ ∃ m : ℕ, X j = Set.Iio m) ∧
          B = (fun (z : Fin n → ℕ) (j : Fin n) ↦ (z j : ℝ)) '' Set.univ.pi X :=
  Iff.rfl

/-- Every $n$-dimensional packing block is an integer packing set. -/
theorem IsPackingBlock.isIntegerPackingSet {n : ℕ} {B : Set (Fin n → ℝ)}
    (hB : IsPackingBlock B) :
    IsIntegerPackingSet B := by
  obtain ⟨X, hX, rfl⟩ := isPackingBlock_iff.mp hB
  have hlower : IsLowerSet (Set.univ.pi X) := by
    intro z₁ z₂ hle hz₁ j _
    have hz₁j : z₁ j ∈ X j := hz₁ j (Set.mem_univ j)
    rcases hX j with hU | ⟨m, hm⟩
    · rw [hU]
      exact Set.mem_univ _
    · rw [hm] at hz₁j ⊢
      exact lt_of_le_of_lt (hle j) hz₁j
  exact (lowerSetNatOrderIsoIntegerPackingSet n ⟨Set.univ.pi X, hlower⟩).2

/-- Every integer packing set in `Fin 1 → ℝ` is a `1`-dimensional packing block. -/
theorem isPackingBlock_of_isIntegerPackingSet_fin_one {Q : Set (Fin 1 → ℝ)}
    (hQ : IsIntegerPackingSet Q) :
    IsPackingBlock Q := by
  let S : Set ℕ := {k : ℕ | (fun _ : Fin 1 ↦ (k : ℝ)) ∈ Q}
  by_cases hAll : ∀ k : ℕ, k ∈ S
  · refine isPackingBlock_iff.mpr ⟨fun _ ↦ Set.univ, fun _ ↦ Or.inl rfl, ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨z, rfl⟩ := mem_nonnegIntPoints_iff_exists_nat.mp (hQ.subset_nonnegIntPoints hx)
      exact ⟨z, fun _ _ ↦ Set.mem_univ _, rfl⟩
    · rintro ⟨z, -, rfl⟩
      change (fun j : Fin 1 ↦ (z j : ℝ)) ∈ Q
      have heq : (fun j : Fin 1 ↦ (z j : ℝ)) = fun _ : Fin 1 ↦ (z 0 : ℝ) := by
        ext j
        rw [Fin.eq_zero j]
      rw [heq]
      exact hAll (z 0)
  · classical
    push Not at hAll
    let m : ℕ := Nat.find hAll
    have hm_not : m ∉ S := Nat.find_spec hAll
    have hlt_mem {k : ℕ} (hk : k < m) : k ∈ S := of_not_not (Nat.find_min hAll hk)
    refine isPackingBlock_iff.mpr ⟨fun _ ↦ Set.Iio m, fun _ ↦ Or.inr ⟨m, rfl⟩, ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨z, rfl⟩ := mem_nonnegIntPoints_iff_exists_nat.mp (hQ.subset_nonnegIntPoints hx)
      have heq : (fun j : Fin 1 ↦ (z j : ℝ)) = fun _ : Fin 1 ↦ (z 0 : ℝ) := by
        ext j
        rw [Fin.eq_zero j]
      have hz0_S : z 0 ∈ S := by
        change (fun _ : Fin 1 ↦ (z 0 : ℝ)) ∈ Q
        rw [← heq]
        exact hx
      have hz0_lt : z 0 < m := by
        by_contra hge
        have hle : m ≤ z 0 := Nat.le_of_not_lt hge
        exact hm_not (hQ.mem_of_le hz0_S (natCast_mem_nonnegIntPoints fun _ ↦ m)
          fun _ ↦ Nat.cast_le.mpr hle)
      refine ⟨z, fun j _ ↦ ?_, rfl⟩
      rw [Fin.eq_zero j]
      exact hz0_lt
    · rintro ⟨z, hz, rfl⟩
      change (fun j : Fin 1 ↦ (z j : ℝ)) ∈ Q
      have heq : (fun j : Fin 1 ↦ (z j : ℝ)) = fun _ : Fin 1 ↦ (z 0 : ℝ) := by
        ext j
        rw [Fin.eq_zero j]
      rw [heq]
      exact hlt_mem (hz 0 (Set.mem_univ 0))

private def snocCylinder {n : ℕ} (S : Set (Fin n → ℝ)) (Y : Set ℕ) : Set (Fin (n + 1) → ℝ) :=
  {w : Fin (n + 1) → ℝ | ∃ x ∈ S, ∃ i ∈ Y, Fin.snoc x (i : ℝ) = w}

private lemma isPackingBlock_snocCylinder {n : ℕ} {S : Set (Fin n → ℝ)} {Y : Set ℕ}
    (hS : IsPackingBlock S) (hY : Y = Set.univ ∨ ∃ m : ℕ, Y = Set.Iio m) :
    IsPackingBlock (snocCylinder S Y) := by
  obtain ⟨X, hX, rfl⟩ := isPackingBlock_iff.mp hS
  refine isPackingBlock_iff.mpr ⟨Fin.snoc X Y, fun j ↦ ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simpa using hY
    · simpa using hX k
  · ext w
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, i, hi, rfl⟩
      refine ⟨Fin.snoc z i, fun j _ ↦ ?_, (snoc_natCast_eq z i).symm⟩
      refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · simpa using hi
      · simpa using hz k (Set.mem_univ k)
    · rintro ⟨z', hz', rfl⟩
      let z : Fin n → ℕ := fun k ↦ z' k.castSucc
      let i : ℕ := z' (Fin.last n)
      refine ⟨fun k ↦ (z k : ℝ), ⟨z, fun k _ ↦ ?_, rfl⟩, i, ?_, ?_⟩
      · simpa [z] using hz' k.castSucc (Set.mem_univ _)
      · simpa [i] using hz' (Fin.last n) (Set.mem_univ _)
      · rw [snoc_natCast_eq]
        ext j
        refine Fin.lastCases ?_ (fun k ↦ ?_) j
        · simp [i]
        · simp [z]

private lemma exists_finset_isPackingBlock_snocCylinder {n : ℕ} {S : Set (Fin n → ℝ)}
    {Y : Set ℕ} (B : Finset (Set (Fin n → ℝ))) (hB : ∀ T ∈ B, IsPackingBlock T)
    (hS_eq : S = ⋃ T ∈ B, T) (hY : Y = Set.univ ∨ ∃ m : ℕ, Y = Set.Iio m) :
    ∃ B' : Finset (Set (Fin (n + 1) → ℝ)),
      (∀ U ∈ B', IsPackingBlock U) ∧ snocCylinder S Y = ⋃ U ∈ B', U := by
  classical
  refine ⟨B.image fun T ↦ snocCylinder T Y, ?_, ?_⟩
  · intro U hU
    obtain ⟨T, hTB, rfl⟩ := Finset.mem_image.mp hU
    exact isPackingBlock_snocCylinder (hB T hTB) hY
  · ext w
    simp only [snocCylinder, hS_eq, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop,
      Finset.mem_image]
    constructor
    · rintro ⟨x, ⟨T, hTB, hxT⟩, i, hiY, rfl⟩
      exact ⟨_, ⟨T, hTB, rfl⟩, x, hxT, i, hiY, rfl⟩
    · rintro ⟨_, ⟨T, hTB, rfl⟩, x, hxT, i, hiY, rfl⟩
      exact ⟨x, ⟨T, hTB, hxT⟩, i, hiY, rfl⟩

/-- Every integer packing set in $\mathbb{R}^n$ is the union of finitely many $n$-dimensional
packing blocks. -/
theorem IsIntegerPackingSet.exists_finset_isPackingBlock_biUnion_eq {n : ℕ}
    {Q : Set (Fin n → ℝ)} (hQ : IsIntegerPackingSet Q) :
    ∃ B : Finset (Set (Fin n → ℝ)), (∀ S ∈ B, IsPackingBlock S) ∧ Q = ⋃ S ∈ B, S := by
  induction n with
  | zero =>
    by_cases hne : Q.Nonempty
    · have hQ_zero : Q = {(0 : Fin 0 → ℝ)} := by
        ext x
        rw [Subsingleton.elim x 0, Set.mem_singleton_iff]
        exact iff_of_true (hQ.zero_mem_of_nonempty hne) rfl
      refine ⟨{Q}, ?_, by simp⟩
      intro S hS
      rw [Finset.mem_singleton.mp hS, hQ_zero]
      refine isPackingBlock_iff.mpr ⟨Fin.elim0, fun j ↦ Fin.elim0 j, ?_⟩
      ext x
      rw [Subsingleton.elim x 0, Set.mem_singleton_iff]
      exact iff_of_true rfl ⟨0, fun j _ ↦ Fin.elim0 j, Subsingleton.elim _ _⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h), by simp [hne]⟩
  | succ n ih =>
    classical
    let seq : DecreasingSeq
        (· ≤ · : {S : Set (Fin n → ℝ) // IsIntegerPackingSet S} → _ → Prop) :=
      ⟨fun i ↦ ⟨Papers.arxiv_1911_12841.packingSlice Q i, hQ.packingSlice i⟩,
        isDecreasingSeq_le_iff_antitone.mpr hQ.antitone_packingSlice⟩
    obtain ⟨k, hk⟩ := exists_tail_quasiEquiv
      (r := (· ≤ · : {S : Set (Fin n → ℝ) // IsIntegerPackingSet S} → _ → Prop))
      wellQuasiOrdered_le seq
    have hstab {ℓ : ℕ} (hkℓ : k ≤ ℓ) :
        Papers.arxiv_1911_12841.packingSlice Q k =
          Papers.arxiv_1911_12841.packingSlice Q ℓ := by
      have heqv := quasiEquiv_iff.mp (hk hkℓ)
      exact Set.Subset.antisymm heqv.1 heqv.2
    obtain ⟨Bk, hBk_block, hBk_eq⟩ := ih (hQ.packingSlice k)
    obtain ⟨Bk', hBk'_block, hBk'_eq⟩ :=
      exists_finset_isPackingBlock_snocCylinder Bk hBk_block hBk_eq (Or.inl rfl)
    choose Bi hBi_block hBi_eq using fun i : ℕ ↦ ih (hQ.packingSlice i)
    choose Bi' hBi'_block hBi'_eq using fun i : ℕ ↦
      exists_finset_isPackingBlock_snocCylinder (Bi i) (hBi_block i) (hBi_eq i)
        (Or.inr ⟨i + 1, rfl⟩)
    refine ⟨Bk' ∪ (Finset.range k).biUnion Bi', ?_, ?_⟩
    · intro U hU
      rcases Finset.mem_union.mp hU with hUk | hUi
      · exact hBk'_block U hUk
      · obtain ⟨i, -, hUBi⟩ := Finset.mem_biUnion.mp hUi
        exact hBi'_block i U hUBi
    · have hdecomp : Q = snocCylinder (Papers.arxiv_1911_12841.packingSlice Q k) Set.univ ∪
          ⋃ i ∈ Finset.range k,
            snocCylinder (Papers.arxiv_1911_12841.packingSlice Q i) (Set.Iio (i + 1)) := by
        ext w
        simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_range, snocCylinder,
          Set.mem_ofPred_eq, Set.mem_univ, Set.mem_Iio, true_and]
        constructor
        · intro hw
          obtain ⟨z, rfl⟩ := mem_nonnegIntPoints_iff_exists_nat.mp (hQ.subset_nonnegIntPoints hw)
          let x : Fin n → ℝ := fun j ↦ (z j.castSucc : ℝ)
          let ℓ : ℕ := z (Fin.last n)
          have hsnoc : Fin.snoc x (ℓ : ℝ) = fun j ↦ (z j : ℝ) := by
            ext j
            refine Fin.lastCases ?_ (fun m ↦ ?_) j
            · simp [ℓ]
            · simp [x]
          have hx_slice : x ∈ Papers.arxiv_1911_12841.packingSlice Q ℓ :=
            mem_packingSlice_iff.mpr ⟨natCast_mem_nonnegIntPoints _, hsnoc.symm ▸ hw⟩
          rcases lt_or_ge ℓ k with hℓk | hkℓ
          · exact Or.inr ⟨ℓ, hℓk, x, hx_slice, ℓ, Nat.lt_succ_self ℓ, hsnoc⟩
          · exact Or.inl ⟨x, hstab hkℓ ▸ hx_slice, ℓ, hsnoc⟩
        · rintro (⟨x, hx_k, ℓ, rfl⟩ | ⟨i, -, x, hx_i, ℓ, hℓ_lt, rfl⟩)
          · rcases le_or_gt k ℓ with hkℓ | hℓk
            · exact (mem_packingSlice_iff.mp (hstab hkℓ ▸ hx_k)).2
            · exact (mem_packingSlice_iff.mp (hQ.antitone_packingSlice hℓk.le hx_k)).2
          · exact (mem_packingSlice_iff.mp
              (hQ.antitone_packingSlice (Nat.le_of_lt_succ hℓ_lt) hx_i)).2
      rw [hdecomp, hBk'_eq]
      ext w
      simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_union, Finset.mem_biUnion, exists_prop]
      constructor
      · rintro (⟨U, hUBk', hwU⟩ | ⟨i, hik, hw_cyl⟩)
        · exact ⟨U, Or.inl hUBk', hwU⟩
        · rw [hBi'_eq i] at hw_cyl
          obtain ⟨U, hUBi', hwU⟩ := Set.mem_iUnion₂.mp hw_cyl
          exact ⟨U, Or.inr ⟨i, hik, hUBi'⟩, hwU⟩
      · rintro ⟨U, hUBk' | ⟨i, hik, hUBi'⟩, hwU⟩
        · exact Or.inl ⟨U, hUBk', hwU⟩
        · refine Or.inr ⟨i, hik, ?_⟩
          rw [hBi'_eq i]
          exact Set.mem_iUnion₂.mpr ⟨U, hUBi', hwU⟩

/-- A subset `Q` of `Fin n → ℝ` is an integer packing set if and only if it is the union of
finitely many $n$-dimensional packing blocks. -/
theorem isIntegerPackingSet_iff_exists_finset_isPackingBlock_biUnion_eq {n : ℕ}
    {Q : Set (Fin n → ℝ)} :
    IsIntegerPackingSet Q ↔
      ∃ B : Finset (Set (Fin n → ℝ)), (∀ S ∈ B, IsPackingBlock S) ∧ Q = ⋃ S ∈ B, S := by
  refine ⟨IsIntegerPackingSet.exists_finset_isPackingBlock_biUnion_eq, ?_⟩
  rintro ⟨B, hB, rfl⟩
  refine isIntegerPackingSet_iff.mpr ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨S, hSB, hxS⟩ := Set.mem_iUnion₂.mp hx
    exact (hB S hSB).isIntegerPackingSet.subset_nonnegIntPoints hxS
  · intro x y hx hy hle
    obtain ⟨S, hSB, hxS⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨S, hSB, (hB S hSB).isIntegerPackingSet.mem_of_le hxS hy hle⟩

end Papers.arxiv_1911_12841
