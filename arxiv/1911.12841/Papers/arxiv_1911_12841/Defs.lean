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

public import PaperLib.Optimization.IntegerProgramming.Basic

/-!
# Integer Packing Sets, Packing Polyhedra, Downsets, and Aggregation Closures

This module formalizes the foundational definitions, polyhedral and order-theoretic interfaces,
separation counterexamples, and duality reduction from Section 1 of Del Pia, Gijswijt, Linderoth,
and Zhu, *Integer packing sets form a well-quasi-ordering* (`arXiv:1911.12841v3`):

- Nonnegative integer lattice points `Papers.arxiv_1911_12841.nonnegIntPoints`, integer packing
  sets `Papers.arxiv_1911_12841.IsIntegerPackingSet`, and the canonical inclusion order
  isomorphism `Papers.arxiv_1911_12841.lowerSetNatOrderIsoIntegerPackingSet` with lower sets of
  `Fin n → ℕ`.
- Nonnegative linear packing systems `Papers.arxiv_1911_12841.packingPolyhedronOf`, packing
  polyhedra `Papers.arxiv_1911_12841.IsPackingPolyhedron`, downsets
  `Papers.arxiv_1911_12841.IsNonnegDownset` of the nonnegative orthant, their closure properties,
  and explicit two-dimensional counterexamples showing that not every integer packing set arises by
  intersecting a packing polyhedron with $\mathbb{Z}^n$ and not every nonempty downset of
  $\mathbb{R}_+^n$ is a convex polyhedron.
- Extended-real directional support values `Papers.arxiv_1911_12841.supportSup`, the effective
  support domain `Papers.arxiv_1911_12841.supportDomain` ($\Lambda(D)$), the matrix and
  set-indexed $k$-aggregation closures `Papers.arxiv_1911_12841.matrixAggregationClosure` and
  `Papers.arxiv_1911_12841.packingAggregationClosure` ($\mathcal{A}_k(P)$), the downset
  $k$-aggregation closure `Papers.arxiv_1911_12841.tildeAggregationClosure`
  ($\tilde{\mathcal{A}}_k(D)$), and the infinite aggregation closure
  `Papers.arxiv_1911_12841.infAggregationClosure` ($\tilde{\mathcal{A}}_\infty(D)$).
- Equivalence of the downset and matrix $k$-aggregation closures on packing polyhedra via affine
  Farkas duality, together with representation independence of
  `Papers.arxiv_1911_12841.packingAggregationClosure`.

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_1911_12841`:

- `nonnegIntPoints`, `nonnegIntPoints_def`, `mem_nonnegIntPoints_iff`,
  `mem_nonnegIntPoints_iff_exists_nat`, `natCast_mem_nonnegIntPoints`, `zero_mem_nonnegIntPoints`:
  nonnegative integer lattice points $\mathbb{N}^n \subseteq \mathbb{R}^n$ and natural-number cast
  characterizations.
- `IsIntegerPackingSet`, `isIntegerPackingSet_def`, `isIntegerPackingSet_iff`,
  `isIntegerPackingSet_empty`, `isIntegerPackingSet_nonnegIntPoints`,
  `IsIntegerPackingSet.subset_nonnegIntPoints`, `IsIntegerPackingSet.subset_nonneg`,
  `IsIntegerPackingSet.mem_of_le`, `IsIntegerPackingSet.zero_mem_of_nonempty`,
  `IsIntegerPackingSet.inter`, `lowerSetNatOrderIsoIntegerPackingSet`,
  `lowerSetNatOrderIsoIntegerPackingSet_apply`,
  `lowerSetNatOrderIsoIntegerPackingSet_symm_apply`: integer packing sets and their canonical order
  isomorphism with lower sets in `Fin n → ℕ`.
- `packingPolyhedronOf`, `packingPolyhedronOf_def`, `mem_packingPolyhedronOf_iff`,
  `IsPackingPolyhedron`, `isPackingPolyhedron_def`, `isPackingPolyhedron_iff`,
  `isPackingPolyhedron_packingPolyhedronOf`, `IsPackingPolyhedron.zero_mem`,
  `IsPackingPolyhedron.nonempty`, `IsPackingPolyhedron.subset_nonneg`,
  `IsPackingPolyhedron.isConvexPolyhedron`, `IsPackingPolyhedron.convex`,
  `IsPackingPolyhedron.isClosed`, `isPackingPolyhedron_nonnegOrthant`,
  `IsPackingPolyhedron.inter`, `isPackingPolyhedron_biInter_of_nonempty`,
  `inter_intPoints_eq_inter_nonnegIntPoints_of_subset_nonneg`,
  `IsPackingPolyhedron.isIntegerPackingSet_inter_intPoints`,
  `exists_isIntegerPackingSet_not_inter_isPackingPolyhedron`: packing polyhedra, polyhedrality,
  finite intersections, lattice-point packing sets, and non-polyhedral integer packing set
  separation.
- `IsNonnegDownset`, `isNonnegDownset_def`, `isNonnegDownset_iff`, `IsNonnegDownset.subset_nonneg`,
  `IsNonnegDownset.mem_of_le`, `IsNonnegDownset.zero_mem_of_nonempty`,
  `IsPackingPolyhedron.isNonnegDownset`, `exists_isNonnegDownset_not_isConvexPolyhedron`: downsets
  of $\mathbb{R}_+^n$ and non-polyhedral downset separation.
- `supportSup`, `supportSup_def`, `supportSup_empty`, `supportDomain`, `supportDomain_def`,
  `mem_supportDomain_iff`, `zero_mem_supportDomain`,
  `forall_dotProduct_le_iff_mem_supportDomain_and_supportSup_le`,
  `mem_supportDomain_iff_bddAbove`, `supportSup_eq_coe_sSup`, `coe_le_supportSup_iff_le_sSup`:
  extended-real support functional, support domain $\Lambda(D)$, validity equivalence, and real
  `sSup` bridges on nonempty sets.
- `matrixAggregationClosure`, `matrixAggregationClosure_def`, `mem_matrixAggregationClosure_iff`,
  `packingAggregationClosure`, `packingAggregationClosure_def`, `tildeAggregationClosure`,
  `tildeAggregationClosure_def`, `mem_tildeAggregationClosure_iff`,
  `tildeAggregationClosure_eq_biInter_sSup_of_nonempty`, `infAggregationClosure`,
  `infAggregationClosure_def`, `infAggregationClosure_eq_convexHull_sSup_of_nonempty`: matrix,
  packing-polyhedron, downset, and infinite aggregation closures.
- `tildeAggregationClosure_packingPolyhedronOf_eq`,
  `tildeAggregationClosure_eq_packingAggregationClosure`,
  `packingAggregationClosure_eq_matrixAggregationClosure`: affine Farkas reduction identifying
  $\tilde{\mathcal{A}}_k(P)$ with $\mathcal{A}_k(P)$ and establishing matrix presentation invariance
  of $\mathcal{A}_k(P)$.

## Source correspondence

`IPS_WQO.tex` (`arXiv:1911.12841v3`), Section 1:

- Lines 162, 172 (integer packing sets in $\mathbb{R}^n$): `nonnegIntPoints`,
  `IsIntegerPackingSet`, `lowerSetNatOrderIsoIntegerPackingSet`,
  `IsPackingPolyhedron.isIntegerPackingSet_inter_intPoints`,
  `exists_isIntegerPackingSet_not_inter_isPackingPolyhedron`.
- Lines 171–172, 198–199 (packing polyhedra and downsets of $\mathbb{R}_+^n$):
  `packingPolyhedronOf`, `IsPackingPolyhedron`, `IsNonnegDownset`,
  `IsPackingPolyhedron.isNonnegDownset`, `exists_isNonnegDownset_not_isConvexPolyhedron`.
- Lines 183, 202–207, 258–260 ($\Lambda(D)$, $\mathcal{A}_k(P)$, $\tilde{\mathcal{A}}_k(D)$, and
  $\tilde{\mathcal{A}}_\infty(D)$): `supportSup`, `supportDomain`,
  `forall_dotProduct_le_iff_mem_supportDomain_and_supportSup_le`, `matrixAggregationClosure`,
  `packingAggregationClosure`, `tildeAggregationClosure`, `infAggregationClosure`.
- Observation 1 (lines 211–233):
  `tildeAggregationClosure_packingPolyhedronOf_eq`,
  `tildeAggregationClosure_eq_packingAggregationClosure`,
  `packingAggregationClosure_eq_matrixAggregationClosure`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_1911_12841

/-! ### 1. Nonnegative integer lattice points and integer packing sets -/

/-- The set $\mathbb{N}^n$ of nonnegative integer lattice points in $\mathbb{R}^n$. -/
def nonnegIntPoints (n : ℕ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | 0 ≤ x ∧ x ∈ intPoints (Fin n)}

/-- Definitional equality for `nonnegIntPoints`. -/
theorem nonnegIntPoints_def (n : ℕ) :
    nonnegIntPoints n = {x : Fin n → ℝ | 0 ≤ x ∧ x ∈ intPoints (Fin n)} :=
  rfl

/-- Membership in `nonnegIntPoints n` holds if and only if `0 ≤ x` and `x ∈ intPoints (Fin n)`. -/
@[simp, grind =]
theorem mem_nonnegIntPoints_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ nonnegIntPoints n ↔ 0 ≤ x ∧ x ∈ intPoints (Fin n) :=
  Iff.rfl

/-- A vector `x : Fin n → ℝ` belongs to `nonnegIntPoints n` if and only if it is the
coordinatewise real cast of a natural-number vector `z : Fin n → ℕ`. -/
theorem mem_nonnegIntPoints_iff_exists_nat {n : ℕ} {x : Fin n → ℝ} :
    x ∈ nonnegIntPoints n ↔ ∃ z : Fin n → ℕ, (fun i ↦ (z i : ℝ)) = x := by
  rw [mem_nonnegIntPoints_iff, mem_intPoints_iff]
  constructor
  · rintro ⟨hx0, hxZ⟩
    choose z hz using hxZ
    refine ⟨fun i ↦ (z i).toNat, funext fun i ↦ ?_⟩
    have hz_nonneg : 0 ≤ z i := by
      have hxi : (0 : ℝ) ≤ (z i : ℝ) := hz i ▸ hx0 i
      exact_mod_cast hxi
    calc
      (((z i).toNat : ℕ) : ℝ) = (((z i).toNat : ℤ) : ℝ) := by norm_cast
      _ = (z i : ℝ) := by rw [Int.toNat_of_nonneg hz_nonneg]
      _ = x i := hz i
  · rintro ⟨z, rfl⟩
    exact ⟨fun i ↦ Nat.cast_nonneg (z i), fun i ↦ ⟨z i, by norm_cast⟩⟩

/-- Every coordinatewise natural-number cast belongs to `nonnegIntPoints n`. -/
@[simp high]
theorem natCast_mem_nonnegIntPoints {n : ℕ} (z : Fin n → ℕ) :
    (fun i ↦ (z i : ℝ)) ∈ nonnegIntPoints n :=
  mem_nonnegIntPoints_iff_exists_nat.mpr ⟨z, rfl⟩

/-- The zero vector belongs to `nonnegIntPoints n`. -/
@[simp high]
theorem zero_mem_nonnegIntPoints (n : ℕ) : (0 : Fin n → ℝ) ∈ nonnegIntPoints n :=
  ⟨le_rfl, zero_mem_intPoints⟩

/-- An integer packing set in $\mathbb{R}^n$ is a subset `Q` of `nonnegIntPoints n` that is
downward closed within `nonnegIntPoints n` under the coordinatewise order. -/
def IsIntegerPackingSet {n : ℕ} (Q : Set (Fin n → ℝ)) : Prop :=
  Q ⊆ nonnegIntPoints n ∧
    ∀ ⦃x y : Fin n → ℝ⦄, x ∈ Q → y ∈ nonnegIntPoints n → y ≤ x → y ∈ Q

/-- Definitional equality for `IsIntegerPackingSet`. -/
theorem isIntegerPackingSet_def {n : ℕ} (Q : Set (Fin n → ℝ)) :
    IsIntegerPackingSet Q =
      (Q ⊆ nonnegIntPoints n ∧
        ∀ ⦃x y : Fin n → ℝ⦄, x ∈ Q → y ∈ nonnegIntPoints n → y ≤ x → y ∈ Q) :=
  rfl

/-- Characterization of `IsIntegerPackingSet Q` by containment in `nonnegIntPoints n` and downward
closure within `nonnegIntPoints n`. -/
@[simp, grind =]
theorem isIntegerPackingSet_iff {n : ℕ} {Q : Set (Fin n → ℝ)} :
    IsIntegerPackingSet Q ↔
      Q ⊆ nonnegIntPoints n ∧
        ∀ ⦃x y : Fin n → ℝ⦄, x ∈ Q → y ∈ nonnegIntPoints n → y ≤ x → y ∈ Q :=
  Iff.rfl

/-- The empty set in `Fin n → ℝ` is an integer packing set. -/
@[simp high]
theorem isIntegerPackingSet_empty (n : ℕ) : IsIntegerPackingSet (∅ : Set (Fin n → ℝ)) :=
  ⟨Set.empty_subset _, fun _ _ hx ↦ False.elim hx⟩

/-- The full nonnegative integer lattice `nonnegIntPoints n` is an integer packing set. -/
@[simp high]
theorem isIntegerPackingSet_nonnegIntPoints (n : ℕ) :
    IsIntegerPackingSet (nonnegIntPoints n) :=
  ⟨Set.Subset.rfl, fun _ _ _ hy _ ↦ hy⟩

/-- Every integer packing set is contained in `nonnegIntPoints n`. -/
theorem IsIntegerPackingSet.subset_nonnegIntPoints {n : ℕ} {Q : Set (Fin n → ℝ)}
    (hQ : IsIntegerPackingSet Q) :
    Q ⊆ nonnegIntPoints n :=
  hQ.1

/-- Every point of an integer packing set lies in the nonnegative orthant. -/
theorem IsIntegerPackingSet.subset_nonneg {n : ℕ} {Q : Set (Fin n → ℝ)}
    (hQ : IsIntegerPackingSet Q) :
    Q ⊆ {x : Fin n → ℝ | 0 ≤ x} :=
  fun _ hx ↦ (hQ.subset_nonnegIntPoints hx).1

/-- Downward closure of an integer packing set within `nonnegIntPoints n`. -/
theorem IsIntegerPackingSet.mem_of_le {n : ℕ} {Q : Set (Fin n → ℝ)}
    (hQ : IsIntegerPackingSet Q) {x y : Fin n → ℝ}
    (hx : x ∈ Q) (hy : y ∈ nonnegIntPoints n) (hle : y ≤ x) :
    y ∈ Q :=
  hQ.2 hx hy hle

/-- Every nonempty integer packing set contains the origin `0`. -/
theorem IsIntegerPackingSet.zero_mem_of_nonempty {n : ℕ} {Q : Set (Fin n → ℝ)}
    (hQ : IsIntegerPackingSet Q) (hne : Q.Nonempty) :
    (0 : Fin n → ℝ) ∈ Q := by
  obtain ⟨x, hx⟩ := hne
  exact hQ.mem_of_le hx (zero_mem_nonnegIntPoints n) (hQ.subset_nonneg hx)

/-- The intersection of two integer packing sets is an integer packing set. -/
theorem IsIntegerPackingSet.inter {n : ℕ} {Q₁ Q₂ : Set (Fin n → ℝ)}
    (hQ₁ : IsIntegerPackingSet Q₁) (hQ₂ : IsIntegerPackingSet Q₂) :
    IsIntegerPackingSet (Q₁ ∩ Q₂) :=
  ⟨Set.inter_subset_left.trans hQ₁.subset_nonnegIntPoints,
    fun _ _ hx hy hle ↦ ⟨hQ₁.mem_of_le hx.1 hy hle, hQ₂.mem_of_le hx.2 hy hle⟩⟩

/-- Canonical order isomorphism between lower sets of `Fin n → ℕ` and integer packing sets in
`Fin n → ℝ`, given by coordinatewise real image and preimage. -/
noncomputable def lowerSetNatOrderIsoIntegerPackingSet (n : ℕ) :
    {S : Set (Fin n → ℕ) // IsLowerSet S} ≃o {Q : Set (Fin n → ℝ) // IsIntegerPackingSet Q} where
  toFun S := ⟨(fun (z : Fin n → ℕ) (i : Fin n) ↦ (z i : ℝ)) '' S.1, by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨z, -, rfl⟩
      exact natCast_mem_nonnegIntPoints z
    · rintro _ y ⟨zx, hzx, rfl⟩ hy hle
      obtain ⟨zy, rfl⟩ := mem_nonnegIntPoints_iff_exists_nat.mp hy
      exact ⟨zy, S.2 (fun i ↦ Nat.cast_le.mp (hle i)) hzx, rfl⟩⟩
  invFun Q := ⟨(fun (z : Fin n → ℕ) (i : Fin n) ↦ (z i : ℝ)) ⁻¹' Q.1, fun _ _ hle hx ↦
    Q.2.mem_of_le hx (natCast_mem_nonnegIntPoints _) fun i ↦ Nat.cast_le.mpr (hle i)⟩
  left_inv S := Subtype.ext <| Set.preimage_image_eq S.1
    fun _ _ h ↦ funext fun i ↦ Nat.cast_injective (congrFun h i)
  right_inv Q := Subtype.ext <| Set.Subset.antisymm (Set.image_preimage_subset _ _) fun x hx ↦ by
    obtain ⟨z, rfl⟩ := mem_nonnegIntPoints_iff_exists_nat.mp (Q.2.subset_nonnegIntPoints hx)
    exact ⟨z, hx, rfl⟩
  map_rel_iff' := Set.image_subset_image_iff
    fun _ _ h ↦ funext fun i ↦ Nat.cast_injective (congrFun h i)

/-- Applying `lowerSetNatOrderIsoIntegerPackingSet n` embeds a lower set of `Fin n → ℕ` into
`Fin n → ℝ` by coordinatewise natural-number cast. -/
@[simp]
theorem lowerSetNatOrderIsoIntegerPackingSet_apply {n : ℕ}
    (S : {S : Set (Fin n → ℕ) // IsLowerSet S}) :
    (lowerSetNatOrderIsoIntegerPackingSet n S : Set (Fin n → ℝ)) =
      (fun (z : Fin n → ℕ) (i : Fin n) ↦ (z i : ℝ)) '' (S : Set (Fin n → ℕ)) :=
  rfl

/-- Applying `(lowerSetNatOrderIsoIntegerPackingSet n).symm` pulls an integer packing set in
`Fin n → ℝ` back along the coordinatewise natural-number cast. -/
@[simp]
theorem lowerSetNatOrderIsoIntegerPackingSet_symm_apply {n : ℕ}
    (Q : {Q : Set (Fin n → ℝ) // IsIntegerPackingSet Q}) :
    ((lowerSetNatOrderIsoIntegerPackingSet n).symm Q : Set (Fin n → ℕ)) =
      (fun (z : Fin n → ℕ) (i : Fin n) ↦ (z i : ℝ)) ⁻¹' (Q : Set (Fin n → ℝ)) :=
  rfl

/-! ### 2. Packing polyhedra and downsets of the nonnegative orthant -/

/-- The polyhedron $\{x \in \mathbb{R}^n \mid A x \le b,\; x \ge 0\}$ defined by a matrix
`A : Matrix (Fin m) (Fin n) ℝ`, right-hand side `b : Fin m → ℝ`, and coordinatewise
nonnegativity. -/
def packingPolyhedronOf {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | A *ᵥ x ≤ b ∧ 0 ≤ x}

/-- Definitional equality for `packingPolyhedronOf`. -/
theorem packingPolyhedronOf_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    packingPolyhedronOf A b = {x : Fin n → ℝ | A *ᵥ x ≤ b ∧ 0 ≤ x} :=
  rfl

/-- Membership in `packingPolyhedronOf A b` holds if and only if `A *ᵥ x ≤ b` and `0 ≤ x`. -/
@[simp, grind =]
theorem mem_packingPolyhedronOf_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : Fin n → ℝ} :
    x ∈ packingPolyhedronOf A b ↔ A *ᵥ x ≤ b ∧ 0 ≤ x :=
  Iff.rfl

/-- A subset `P` of `Fin n → ℝ` is a packing polyhedron if `P = packingPolyhedronOf A b` for some
entrywise nonnegative matrix `A : Matrix (Fin m) (Fin n) ℝ` and nonnegative vector
`b : Fin m → ℝ`. -/
def IsPackingPolyhedron {n : ℕ} (P : Set (Fin n → ℝ)) : Prop :=
  ∃ (m : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ),
    (∀ i j, 0 ≤ A i j) ∧ 0 ≤ b ∧ P = packingPolyhedronOf A b

/-- Definitional equality for `IsPackingPolyhedron`. -/
theorem isPackingPolyhedron_def {n : ℕ} (P : Set (Fin n → ℝ)) :
    IsPackingPolyhedron P =
      ∃ (m : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ),
        (∀ i j, 0 ≤ A i j) ∧ 0 ≤ b ∧ P = packingPolyhedronOf A b :=
  rfl

/-- Existential characterization of `IsPackingPolyhedron P` via nonnegative data `(A, b)`. -/
@[simp, grind =]
theorem isPackingPolyhedron_iff {n : ℕ} {P : Set (Fin n → ℝ)} :
    IsPackingPolyhedron P ↔
      ∃ (m : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ),
        (∀ i j, 0 ≤ A i j) ∧ 0 ≤ b ∧ P = packingPolyhedronOf A b :=
  Iff.rfl

/-- For entrywise nonnegative `A` and `b`, `packingPolyhedronOf A b` is a packing polyhedron. -/
theorem isPackingPolyhedron_packingPolyhedronOf {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hb : 0 ≤ b) :
    IsPackingPolyhedron (packingPolyhedronOf A b) :=
  ⟨m, A, b, hA, hb, rfl⟩

/-- Every packing polyhedron contains the origin `0`. -/
theorem IsPackingPolyhedron.zero_mem {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsPackingPolyhedron P) :
    (0 : Fin n → ℝ) ∈ P := by
  rcases hP with ⟨_, A, b, -, hb, rfl⟩
  exact ⟨by simpa only [Matrix.mulVec_zero] using hb, le_rfl⟩

/-- Every packing polyhedron is nonempty. -/
theorem IsPackingPolyhedron.nonempty {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsPackingPolyhedron P) :
    P.Nonempty :=
  ⟨0, hP.zero_mem⟩

/-- Every packing polyhedron is contained in the nonnegative orthant. -/
theorem IsPackingPolyhedron.subset_nonneg {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsPackingPolyhedron P) :
    P ⊆ {x : Fin n → ℝ | 0 ≤ x} := by
  rcases hP with ⟨_, _, _, -, -, rfl⟩
  exact fun _ hx ↦ hx.2

/-- Every packing polyhedron is a `TauCeti.IsConvexPolyhedron`. -/
theorem IsPackingPolyhedron.isConvexPolyhedron {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsPackingPolyhedron P) :
    TauCeti.IsConvexPolyhedron P := by
  rcases hP with ⟨m, A, b, -, -, rfl⟩
  let rowAff (i : Fin m) : (Fin n → ℝ) →ᴬ[ℝ] ℝ :=
    (∑ j : Fin n, A i j • ContinuousLinearMap.proj j).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (Fin n → ℝ) (b i)
  let nonnegAff (j : Fin n) : (Fin n → ℝ) →ᴬ[ℝ] ℝ :=
    -(ContinuousLinearMap.proj j).toContinuousAffineMap
  convert TauCeti.isConvexPolyhedron_setOf_forall (Sum.elim rowAff nonnegAff) using 1
  ext x
  simp [rowAff, nonnegAff, Sum.forall, Pi.le_def, Matrix.mulVec, dotProduct]

/-- Every packing polyhedron is convex over `ℝ`. -/
theorem IsPackingPolyhedron.convex {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsPackingPolyhedron P) :
    Convex ℝ P :=
  hP.isConvexPolyhedron.convex

/-- Every packing polyhedron is closed in the product topology on `Fin n → ℝ`. -/
theorem IsPackingPolyhedron.isClosed {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsPackingPolyhedron P) :
    IsClosed P :=
  hP.isConvexPolyhedron.isClosed

/-- The nonnegative orthant `{x : Fin n → ℝ | 0 ≤ x}` is a packing polyhedron. -/
theorem isPackingPolyhedron_nonnegOrthant (n : ℕ) :
    IsPackingPolyhedron {x : Fin n → ℝ | 0 ≤ x} :=
  ⟨0, 0, 0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by
    ext x
    simp [packingPolyhedronOf_def, Pi.le_def]⟩

/-- The intersection of two packing polyhedra is a packing polyhedron. -/
theorem IsPackingPolyhedron.inter {n : ℕ} {P Q : Set (Fin n → ℝ)}
    (hP : IsPackingPolyhedron P) (hQ : IsPackingPolyhedron Q) :
    IsPackingPolyhedron (P ∩ Q) := by
  rcases hP with ⟨m₁, A₁, b₁, hA₁, hb₁, rfl⟩
  rcases hQ with ⟨m₂, A₂, b₂, hA₂, hb₂, rfl⟩
  let A : Matrix (Fin (m₁ + m₂)) (Fin n) ℝ :=
    Matrix.of fun i j ↦ Fin.addCases (fun i₁ ↦ A₁ i₁ j) (fun i₂ ↦ A₂ i₂ j) i
  let b : Fin (m₁ + m₂) → ℝ := Fin.addCases b₁ b₂
  refine ⟨m₁ + m₂, A, b, ?_, ?_, ?_⟩
  · intro i j
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · simpa [A] using hA₁ i₁ j
    · simpa [A] using hA₂ i₂ j
  · intro i
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · simpa [b] using hb₁ i₁
    · simpa [b] using hb₂ i₂
  · ext x
    simp only [Set.mem_inter_iff, mem_packingPolyhedronOf_iff, Pi.le_def, Fin.forall_fin_add]
    have hleft (i₁ : Fin m₁) : (A *ᵥ x) (Fin.castAdd m₂ i₁) = (A₁ *ᵥ x) i₁ := by
      simp [A, Matrix.mulVec, dotProduct]
    have hright (i₂ : Fin m₂) : (A *ᵥ x) (Fin.natAdd m₁ i₂) = (A₂ *ᵥ x) i₂ := by
      simp [A, Matrix.mulVec, dotProduct]
    simp only [b, hleft, hright, Fin.addCases_left, Fin.addCases_right]
    tauto

/-- A nonempty finite intersection of packing polyhedra is a packing polyhedron. -/
theorem isPackingPolyhedron_biInter_of_nonempty {n : ℕ} {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {P : ι → Set (Fin n → ℝ)}
    (hP : ∀ i ∈ s, IsPackingPolyhedron (P i)) :
    IsPackingPolyhedron (⋂ i ∈ s, P i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hP a (Finset.mem_singleton_self a)
  | cons a t hat _ ih =>
    have hcons : (⋂ i ∈ Finset.cons a t hat, P i) = P a ∩ ⋂ i ∈ t, P i := by
      ext x
      simp
    rw [hcons]
    exact (hP a (Finset.mem_cons_self a t)).inter
      (ih fun i hi ↦ hP i (Finset.mem_cons_of_mem hi))

/-- For any subset `P` of the nonnegative orthant, intersecting `P` with `intPoints (Fin n)` agrees
with intersecting `P` with `nonnegIntPoints n`. -/
theorem inter_intPoints_eq_inter_nonnegIntPoints_of_subset_nonneg {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : P ⊆ {x | 0 ≤ x}) :
    P ∩ intPoints (Fin n) = P ∩ nonnegIntPoints n := by
  ext x
  exact ⟨fun ⟨hxP, hxZ⟩ ↦ ⟨hxP, hP hxP, hxZ⟩, fun ⟨hxP, _, hxZ⟩ ↦ ⟨hxP, hxZ⟩⟩

/-- A downset of the nonnegative orthant $\mathbb{R}_+^n$ is a subset `D` of
`{x : Fin n → ℝ | 0 ≤ x}` closed downward among nonnegative vectors. -/
def IsNonnegDownset {n : ℕ} (D : Set (Fin n → ℝ)) : Prop :=
  D ⊆ {x : Fin n → ℝ | 0 ≤ x} ∧
    ∀ ⦃x y : Fin n → ℝ⦄, x ∈ D → 0 ≤ y → y ≤ x → y ∈ D

/-- Definitional equality for `IsNonnegDownset`. -/
theorem isNonnegDownset_def {n : ℕ} (D : Set (Fin n → ℝ)) :
    IsNonnegDownset D =
      (D ⊆ {x : Fin n → ℝ | 0 ≤ x} ∧
        ∀ ⦃x y : Fin n → ℝ⦄, x ∈ D → 0 ≤ y → y ≤ x → y ∈ D) :=
  rfl

/-- Characterization of `IsNonnegDownset D` by containment in the nonnegative orthant and downward
closure on nonnegative vectors. -/
@[simp, grind =]
theorem isNonnegDownset_iff {n : ℕ} {D : Set (Fin n → ℝ)} :
    IsNonnegDownset D ↔
      D ⊆ {x : Fin n → ℝ | 0 ≤ x} ∧
        ∀ ⦃x y : Fin n → ℝ⦄, x ∈ D → 0 ≤ y → y ≤ x → y ∈ D :=
  Iff.rfl

/-- Every downset of $\mathbb{R}_+^n$ is contained in `{x : Fin n → ℝ | 0 ≤ x}`. -/
theorem IsNonnegDownset.subset_nonneg {n : ℕ} {D : Set (Fin n → ℝ)}
    (hD : IsNonnegDownset D) :
    D ⊆ {x : Fin n → ℝ | 0 ≤ x} :=
  hD.1

/-- Downward closure of a downset of $\mathbb{R}_+^n$ on nonnegative vectors. -/
theorem IsNonnegDownset.mem_of_le {n : ℕ} {D : Set (Fin n → ℝ)}
    (hD : IsNonnegDownset D) {x y : Fin n → ℝ}
    (hx : x ∈ D) (hy : 0 ≤ y) (hle : y ≤ x) :
    y ∈ D :=
  hD.2 hx hy hle

/-- Every nonempty downset of $\mathbb{R}_+^n$ contains the origin `0`. -/
theorem IsNonnegDownset.zero_mem_of_nonempty {n : ℕ} {D : Set (Fin n → ℝ)}
    (hD : IsNonnegDownset D) (hne : D.Nonempty) :
    (0 : Fin n → ℝ) ∈ D := by
  obtain ⟨x, hx⟩ := hne
  exact hD.mem_of_le hx le_rfl (hD.subset_nonneg hx)

/-- Every packing polyhedron in $\mathbb{R}^n$ is a downset of $\mathbb{R}_+^n$. -/
theorem IsPackingPolyhedron.isNonnegDownset {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsPackingPolyhedron P) :
    IsNonnegDownset P := by
  rcases hP with ⟨m, A, b, hA, -, rfl⟩
  refine ⟨fun _ hx ↦ hx.2, fun x y hx hy hle ↦ ⟨fun i ↦ ?_, hy⟩⟩
  calc
    (A *ᵥ y) i = ∑ j : Fin n, A i j * y j := rfl
    _ ≤ ∑ j : Fin n, A i j * x j :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hle j) (hA i j)
    _ ≤ b i := hx.1 i

/-- Intersecting any packing polyhedron with `intPoints (Fin n)` yields an integer packing set. -/
theorem IsPackingPolyhedron.isIntegerPackingSet_inter_intPoints {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsPackingPolyhedron P) :
    IsIntegerPackingSet (P ∩ intPoints (Fin n)) := by
  refine ⟨fun x ⟨hxP, hxZ⟩ ↦ ⟨hP.subset_nonneg hxP, hxZ⟩, ?_⟩
  rintro x y ⟨hxP, -⟩ ⟨hy0, hyZ⟩ hle
  exact ⟨hP.isNonnegDownset.mem_of_le hxP hy0 hle, hyZ⟩

/-- Not every integer packing set is of the form `P ∩ intPoints (Fin n)` for a packing polyhedron
`P`: in $\mathbb{R}^2$, the axis-supported set $\{(0,0),(1,0),(2,0),(0,1),(0,2)\}$ contains
$(2,0)$ and $(0,2)$ while omitting their integral midpoint $(1,1)$. -/
theorem exists_isIntegerPackingSet_not_inter_isPackingPolyhedron :
    ∃ Q : Set (Fin 2 → ℝ), IsIntegerPackingSet Q ∧
      ¬ ∃ P : Set (Fin 2 → ℝ), IsPackingPolyhedron P ∧ Q = P ∩ intPoints (Fin 2) := by
  let Q : Set (Fin 2 → ℝ) :=
    {x ∈ nonnegIntPoints 2 | (x 0 = 0 ∧ x 1 ≤ 2) ∨ (x 1 = 0 ∧ x 0 ≤ 2)}
  refine ⟨Q, ?_, ?_⟩
  · refine ⟨fun _ hx ↦ hx.1, fun x y ⟨hxN, hxy⟩ hyN hle ↦ ⟨hyN, ?_⟩⟩
    have hy0 : 0 ≤ y 0 := hyN.1 0
    have hy1 : 0 ≤ y 1 := hyN.1 1
    have hle0 : y 0 ≤ x 0 := hle 0
    have hle1 : y 1 ≤ x 1 := hle 1
    rcases hxy with ⟨hx0, hx1⟩ | ⟨hx1, hx0⟩
    · left
      exact ⟨le_antisymm (hx0 ▸ hle0) hy0, hle1.trans hx1⟩
    · right
      exact ⟨le_antisymm (hx1 ▸ hle1) hy1, hle0.trans hx0⟩
  · rintro ⟨P, hP, hQP⟩
    let u : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 0
    let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 2
    let w : Fin 2 → ℝ := fun _ ↦ 1
    have huQ : u ∈ Q := by
      refine ⟨?_, Or.inr ⟨by simp [u], by norm_num [u]⟩⟩
      simpa [u] using natCast_mem_nonnegIntPoints (fun i : Fin 2 ↦ if i = 0 then 2 else 0)
    have hvQ : v ∈ Q := by
      refine ⟨?_, Or.inl ⟨by simp [v], by norm_num [v]⟩⟩
      simpa [v] using natCast_mem_nonnegIntPoints (fun i : Fin 2 ↦ if i = 0 then 0 else 2)
    have huP : u ∈ P := (hQP ▸ huQ).1
    have hvP : v ∈ P := (hQP ▸ hvQ).1
    have hw_eq : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v = w := by
      ext i
      fin_cases i <;> norm_num [u, v, w]
    have hwP : w ∈ P := hw_eq ▸ hP.convex huP hvP (by norm_num) (by norm_num) (by norm_num)
    have hwZ : w ∈ intPoints (Fin 2) := by
      simpa [w] using intCast_mem_intPoints (fun _ : Fin 2 ↦ (1 : ℤ))
    have hwQ : w ∈ Q := hQP.symm ▸ ⟨hwP, hwZ⟩
    rcases hwQ.2 with ⟨h0, -⟩ | ⟨h1, -⟩
    · norm_num [w] at h0
    · norm_num [w] at h1

/-- Not every nonempty downset of $\mathbb{R}_+^n$ is a convex polyhedron: the half-open unit box
$[0, 1)^2$ is a nonempty downset of $\mathbb{R}_+^2$ that fails to be closed. -/
theorem exists_isNonnegDownset_not_isConvexPolyhedron :
    ∃ D : Set (Fin 2 → ℝ), D.Nonempty ∧ IsNonnegDownset D ∧ ¬ TauCeti.IsConvexPolyhedron D := by
  let D : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ico (0 : ℝ) 1
  refine ⟨D, ⟨0, fun _ _ ↦ ⟨le_rfl, zero_lt_one⟩⟩, ?_, ?_⟩
  · refine ⟨fun x hx i ↦ (hx i (Set.mem_univ i)).1, fun x y hx hy hle i _ ↦ ?_⟩
    exact ⟨hy i, lt_of_le_of_lt (hle i) (hx i (Set.mem_univ i)).2⟩
  · intro hpoly
    have hmem : (1 : Fin 2 → ℝ) ∈ closure D := by
      rw [closure_pi_set]
      intro j _
      rw [closure_Ico (zero_ne_one : (0 : ℝ) ≠ 1)]
      exact ⟨zero_le_one, le_rfl⟩
    rw [hpoly.isClosed.closure_eq] at hmem
    exact lt_irrefl (1 : ℝ) (hmem 0 (Set.mem_univ 0)).2

/-! ### 3. Support domain and finite/infinite aggregation closures -/

/-- The extended-real directional support value
$\sup \{f^\top d \mid d \in D\} \in [-\infty, \infty]$ of `D : Set (Fin n → ℝ)` along
`f : Fin n → ℝ`. -/
noncomputable def supportSup {n : ℕ} (D : Set (Fin n → ℝ)) (f : Fin n → ℝ) : EReal :=
  sSup ((fun d : Fin n → ℝ ↦ ((f ⬝ᵥ d : ℝ) : EReal)) '' D)

/-- Definitional equality for `supportSup`. -/
theorem supportSup_def {n : ℕ} (D : Set (Fin n → ℝ)) (f : Fin n → ℝ) :
    supportSup D f = sSup ((fun d : Fin n → ℝ ↦ ((f ⬝ᵥ d : ℝ) : EReal)) '' D) :=
  rfl

/-- Evaluating `supportSup` on the empty set yields `⊥`. -/
@[simp]
theorem supportSup_empty {n : ℕ} (f : Fin n → ℝ) :
    supportSup (∅ : Set (Fin n → ℝ)) f = ⊥ := by
  simp [supportSup_def]

/-- The support domain $\Lambda(D) = \{f \in \mathbb{R}^n \mid \sup_{d \in D} f^\top d < \infty\}$
consisting of linear functionals whose directional supremum on `D` is strictly less than `⊤`. -/
def supportDomain {n : ℕ} (D : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {f : Fin n → ℝ | supportSup D f < ⊤}

/-- Definitional equality for `supportDomain`. -/
theorem supportDomain_def {n : ℕ} (D : Set (Fin n → ℝ)) :
    supportDomain D = {f : Fin n → ℝ | supportSup D f < ⊤} :=
  rfl

/-- Membership in `supportDomain D` holds if and only if `supportSup D f < ⊤`. -/
@[simp, grind =]
theorem mem_supportDomain_iff {n : ℕ} {D : Set (Fin n → ℝ)} {f : Fin n → ℝ} :
    f ∈ supportDomain D ↔ supportSup D f < ⊤ :=
  Iff.rfl

/-- The zero functional belongs to `supportDomain D` for every subset `D` of `Fin n → ℝ`. -/
@[simp high]
theorem zero_mem_supportDomain {n : ℕ} (D : Set (Fin n → ℝ)) :
    (0 : Fin n → ℝ) ∈ supportDomain D := by
  rw [mem_supportDomain_iff, supportSup_def]
  refine lt_of_le_of_lt (sSup_le ?_) EReal.zero_lt_top
  rintro _ ⟨d, -, rfl⟩
  simp

/-- A linear inequality `f ⬝ᵥ x ≤ β` is valid on `D` if and only if `f ∈ supportDomain D` and
`supportSup D f ≤ (β : EReal)`. -/
theorem forall_dotProduct_le_iff_mem_supportDomain_and_supportSup_le {n : ℕ}
    {D : Set (Fin n → ℝ)} {f : Fin n → ℝ} {β : ℝ} :
    (∀ x ∈ D, f ⬝ᵥ x ≤ β) ↔ f ∈ supportDomain D ∧ supportSup D f ≤ (β : EReal) := by
  constructor
  · intro h
    have hle : supportSup D f ≤ (β : EReal) := by
      rw [supportSup_def]
      exact sSup_le <| Set.forall_mem_image.mpr fun x hx ↦ EReal.coe_le_coe_iff.mpr (h x hx)
    exact ⟨lt_of_le_of_lt hle (EReal.coe_lt_top β), hle⟩
  · rintro ⟨-, hle⟩ x hx
    rw [supportSup_def] at hle
    exact EReal.coe_le_coe_iff.mp
      ((le_sSup (Set.mem_image_of_mem (fun d : Fin n → ℝ ↦ ((f ⬝ᵥ d : ℝ) : EReal)) hx)).trans hle)

/-- When `D` is nonempty, `f` belongs to `supportDomain D` if and only if the real image
`(fun d ↦ f ⬝ᵥ d) '' D` is bounded above in `ℝ`. -/
theorem mem_supportDomain_iff_bddAbove {n : ℕ} {D : Set (Fin n → ℝ)} (hD : D.Nonempty)
    {f : Fin n → ℝ} :
    f ∈ supportDomain D ↔ BddAbove ((fun d : Fin n → ℝ ↦ f ⬝ᵥ d) '' D) := by
  constructor
  · intro hf
    obtain ⟨d₀, hd₀⟩ := hD
    have hbot : ⊥ < supportSup D f := by
      rw [supportSup_def]
      exact lt_of_lt_of_le (EReal.bot_lt_coe (f ⬝ᵥ d₀))
        (le_sSup (Set.mem_image_of_mem (fun d : Fin n → ℝ ↦ ((f ⬝ᵥ d : ℝ) : EReal)) hd₀))
    have htop : supportSup D f < ⊤ := hf
    lift supportSup D f to ℝ using ⟨htop.ne, hbot.ne'⟩ with β hβ
    refine ⟨β, Set.forall_mem_image.mpr fun x hx ↦ ?_⟩
    exact forall_dotProduct_le_iff_mem_supportDomain_and_supportSup_le.mpr
      ⟨hf, hβ ▸ le_rfl⟩ x hx
  · rintro ⟨β, hβ⟩
    exact (forall_dotProduct_le_iff_mem_supportDomain_and_supportSup_le.mp
      fun x hx ↦ hβ (Set.mem_image_of_mem _ hx)).1

/-- When `D` is nonempty and `f ∈ supportDomain D`, `supportSup D f` is the coercion to `EReal` of
the real supremum `sSup ((fun d ↦ f ⬝ᵥ d) '' D)`. -/
theorem supportSup_eq_coe_sSup {n : ℕ} {D : Set (Fin n → ℝ)} (hD : D.Nonempty)
    {f : Fin n → ℝ} (hf : f ∈ supportDomain D) :
    supportSup D f = ((sSup ((fun d : Fin n → ℝ ↦ f ⬝ᵥ d) '' D) : ℝ) : EReal) := by
  have hbdd : BddAbove ((fun d : Fin n → ℝ ↦ f ⬝ᵥ d) '' D) :=
    (mem_supportDomain_iff_bddAbove hD).mp hf
  refine le_antisymm ?_ ?_
  · rw [supportSup_def]
    exact sSup_le <| Set.forall_mem_image.mpr fun x hx ↦
      EReal.coe_le_coe_iff.mpr (le_csSup hbdd (Set.mem_image_of_mem _ hx))
  · obtain ⟨d₀, hd₀⟩ := hD
    have hbot : ⊥ < supportSup D f := by
      rw [supportSup_def]
      exact lt_of_lt_of_le (EReal.bot_lt_coe (f ⬝ᵥ d₀))
        (le_sSup (Set.mem_image_of_mem (fun d : Fin n → ℝ ↦ ((f ⬝ᵥ d : ℝ) : EReal)) hd₀))
    have htop : supportSup D f < ⊤ := hf
    lift supportSup D f to ℝ using ⟨htop.ne, hbot.ne'⟩ with β hβ
    rw [EReal.coe_le_coe_iff]
    refine csSup_le (Set.Nonempty.image _ ⟨d₀, hd₀⟩) (Set.forall_mem_image.mpr fun x hx ↦ ?_)
    exact forall_dotProduct_le_iff_mem_supportDomain_and_supportSup_le.mpr
      ⟨hf, hβ ▸ le_rfl⟩ x hx

/-- When `D` is nonempty and `f ∈ supportDomain D`, comparing a coerced real number `(r : EReal)`
against `supportSup D f` is equivalent to comparing `r` against the real supremum
`sSup ((fun d ↦ f ⬝ᵥ d) '' D)`. -/
theorem coe_le_supportSup_iff_le_sSup {n : ℕ} {D : Set (Fin n → ℝ)} (hD : D.Nonempty)
    {f : Fin n → ℝ} (hf : f ∈ supportDomain D) {r : ℝ} :
    (r : EReal) ≤ supportSup D f ↔ r ≤ sSup ((fun d : Fin n → ℝ ↦ f ⬝ᵥ d) '' D) := by
  rw [supportSup_eq_coe_sSup hD hf, EReal.coe_le_coe_iff]

/-- The matrix $k$-aggregation closure of a linear system $(A, b)$, defined by intersecting the
convex hulls of nonnegative integer solutions to $k$ nonnegative row aggregations
$(\lambda^j)^\top A x \le (\lambda^j)^\top b$. -/
def matrixAggregationClosure {m n : ℕ} (k : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) : Set (Fin n → ℝ) :=
  ⋂ (lam : Fin k → Fin m → ℝ) (_ : ∀ j, 0 ≤ lam j),
    convexHull ℝ {x ∈ nonnegIntPoints n | ∀ j : Fin k, (lam j ᵥ* A) ⬝ᵥ x ≤ lam j ⬝ᵥ b}

/-- Definitional equality for `matrixAggregationClosure`. -/
theorem matrixAggregationClosure_def {m n : ℕ} (k : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) :
    matrixAggregationClosure k A b =
      ⋂ (lam : Fin k → Fin m → ℝ) (_ : ∀ j, 0 ≤ lam j),
        convexHull ℝ {x ∈ nonnegIntPoints n | ∀ j : Fin k, (lam j ᵥ* A) ⬝ᵥ x ≤ lam j ⬝ᵥ b} :=
  rfl

/-- Membership characterization for `matrixAggregationClosure k A b`. -/
@[simp, grind =]
theorem mem_matrixAggregationClosure_iff {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {x : Fin n → ℝ} :
    x ∈ matrixAggregationClosure k A b ↔
      ∀ lam : Fin k → Fin m → ℝ, (∀ j, 0 ≤ lam j) →
        x ∈ convexHull ℝ
          {y ∈ nonnegIntPoints n | ∀ j : Fin k, (lam j ᵥ* A) ⬝ᵥ y ≤ lam j ⬝ᵥ b} := by
  simp [matrixAggregationClosure_def]

/-- The $k$-aggregation closure $\mathcal{A}_k(P)$ of a packing polyhedron `P`, defined from a
chosen nonnegative linear presentation of `P` when `IsPackingPolyhedron P` holds (and `∅`
otherwise). -/
noncomputable def packingAggregationClosure {n : ℕ} (k : ℕ) (P : Set (Fin n → ℝ)) :
    Set (Fin n → ℝ) := by
  classical
  exact if hP : IsPackingPolyhedron P then
    matrixAggregationClosure k hP.choose_spec.choose hP.choose_spec.choose_spec.choose
  else ∅

/-- Definitional equality for `packingAggregationClosure`. -/
theorem packingAggregationClosure_def {n : ℕ} (k : ℕ) (P : Set (Fin n → ℝ)) :
    packingAggregationClosure k P =
      @dite _ (IsPackingPolyhedron P) (Classical.propDecidable _)
        (fun hP ↦
          matrixAggregationClosure k hP.choose_spec.choose hP.choose_spec.choose_spec.choose)
        (fun _ ↦ ∅) :=
  rfl

/-- The downset $k$-aggregation closure $\tilde{\mathcal{A}}_k(D)$ of a subset `D` of
`Fin n → ℝ`, intersecting the convex hulls of nonnegative integer solutions to $k$-tuples of
support inequalities $f^j \cdot x \le \sup_{d \in D} f^j \cdot d$ with $f^j \in \Lambda(D)$. -/
def tildeAggregationClosure {n : ℕ} (k : ℕ) (D : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  ⋂ (f : Fin k → Fin n → ℝ) (_ : ∀ j, f j ∈ supportDomain D),
    convexHull ℝ
      {x ∈ nonnegIntPoints n | ∀ j : Fin k, ((f j ⬝ᵥ x : ℝ) : EReal) ≤ supportSup D (f j)}

/-- Definitional equality for `tildeAggregationClosure`. -/
theorem tildeAggregationClosure_def {n : ℕ} (k : ℕ) (D : Set (Fin n → ℝ)) :
    tildeAggregationClosure k D =
      ⋂ (f : Fin k → Fin n → ℝ) (_ : ∀ j, f j ∈ supportDomain D),
        convexHull ℝ
          {x ∈ nonnegIntPoints n | ∀ j : Fin k, ((f j ⬝ᵥ x : ℝ) : EReal) ≤ supportSup D (f j)} :=
  rfl

/-- Membership characterization for `tildeAggregationClosure k D`. -/
@[simp, grind =]
theorem mem_tildeAggregationClosure_iff {n k : ℕ} {D : Set (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ tildeAggregationClosure k D ↔
      ∀ f : Fin k → Fin n → ℝ, (∀ j, f j ∈ supportDomain D) →
        x ∈ convexHull ℝ
          {y ∈ nonnegIntPoints n | ∀ j : Fin k, ((f j ⬝ᵥ y : ℝ) : EReal) ≤ supportSup D (f j)} := by
  simp [tildeAggregationClosure_def]

/-- For a nonempty set `D`, `tildeAggregationClosure k D` can be written directly in terms of real
suprema `sSup ((fun d ↦ f j ⬝ᵥ d) '' D)`. -/
theorem tildeAggregationClosure_eq_biInter_sSup_of_nonempty {n : ℕ} (k : ℕ)
    {D : Set (Fin n → ℝ)} (hD : D.Nonempty) :
    tildeAggregationClosure k D =
      ⋂ (f : Fin k → Fin n → ℝ) (_ : ∀ j, f j ∈ supportDomain D),
        convexHull ℝ
          {x ∈ nonnegIntPoints n |
            ∀ j : Fin k, f j ⬝ᵥ x ≤ sSup ((fun d : Fin n → ℝ ↦ f j ⬝ᵥ d) '' D)} := by
  rw [tildeAggregationClosure_def]
  refine Set.iInter₂_congr fun f hf ↦ ?_
  congr 1
  ext x
  exact and_congr_right fun _ ↦ forall_congr' fun j ↦ coe_le_supportSup_iff_le_sSup hD (hf j)

/-- The infinite aggregation closure $\tilde{\mathcal{A}}_\infty(D)$ of a subset `D` of
`Fin n → ℝ`, defined as the convex hull of all nonnegative integer points satisfying every valid
linear inequality from `supportDomain D`. -/
def infAggregationClosure {n : ℕ} (D : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  convexHull ℝ
    {x ∈ nonnegIntPoints n | ∀ f ∈ supportDomain D, ((f ⬝ᵥ x : ℝ) : EReal) ≤ supportSup D f}

/-- Definitional equality for `infAggregationClosure`. -/
theorem infAggregationClosure_def {n : ℕ} (D : Set (Fin n → ℝ)) :
    infAggregationClosure D =
      convexHull ℝ
        {x ∈ nonnegIntPoints n |
          ∀ f ∈ supportDomain D, ((f ⬝ᵥ x : ℝ) : EReal) ≤ supportSup D f} :=
  rfl

/-- For a nonempty set `D`, `infAggregationClosure D` can be written directly in terms of real
suprema `sSup ((fun d ↦ f ⬝ᵥ d) '' D)`. -/
theorem infAggregationClosure_eq_convexHull_sSup_of_nonempty {n : ℕ} {D : Set (Fin n → ℝ)}
    (hD : D.Nonempty) :
    infAggregationClosure D =
      convexHull ℝ
        {x ∈ nonnegIntPoints n |
          ∀ f ∈ supportDomain D, f ⬝ᵥ x ≤ sSup ((fun d : Fin n → ℝ ↦ f ⬝ᵥ d) '' D)} := by
  rw [infAggregationClosure_def]
  congr 1
  ext x
  exact and_congr_right fun _ ↦ forall₂_congr fun f hf ↦ coe_le_supportSup_iff_le_sSup hD hf

/-! ### 4. Affine Farkas reduction on packing polyhedra -/

private lemma vecMul_mem_supportDomain_and_supportSup_le {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {lam : Fin m → ℝ} (hlam : 0 ≤ lam) :
    lam ᵥ* A ∈ supportDomain (packingPolyhedronOf A b) ∧
      supportSup (packingPolyhedronOf A b) (lam ᵥ* A) ≤ ((lam ⬝ᵥ b : ℝ) : EReal) := by
  refine forall_dotProduct_le_iff_mem_supportDomain_and_supportSup_le.mp fun d hd ↦ ?_
  rw [← Matrix.dotProduct_mulVec]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hd.1 i) (hlam i)

private lemma exists_nonneg_vecMul_dominating_of_mem_supportDomain {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hne : (packingPolyhedronOf A b).Nonempty) {f : Fin n → ℝ}
    (hf : f ∈ supportDomain (packingPolyhedronOf A b)) :
    ∃ lam : Fin m → ℝ, 0 ≤ lam ∧
      ∀ x : Fin n → ℝ, 0 ≤ x → (lam ᵥ* A) ⬝ᵥ x ≤ lam ⬝ᵥ b →
        ((f ⬝ᵥ x : ℝ) : EReal) ≤ supportSup (packingPolyhedronOf A b) f := by
  let P : Set (Fin n → ℝ) := packingPolyhedronOf A b
  let β : ℝ := sSup ((fun d : Fin n → ℝ ↦ f ⬝ᵥ d) '' P)
  have hsup : supportSup P f = (β : EReal) := supportSup_eq_coe_sSup hne hf
  have hvalid : ∀ x ∈ P, f ⬝ᵥ x ≤ β :=
    forall_dotProduct_le_iff_mem_supportDomain_and_supportSup_le.mpr ⟨hf, hsup.le⟩
  let M : Matrix (Fin m ⊕ Fin n) (Fin n) ℝ :=
    Matrix.of (Sum.elim A (-1 : Matrix (Fin n) (Fin n) ℝ))
  let c : Fin m ⊕ Fin n → ℝ := Sum.elim b 0
  have hM_iff (x : Fin n → ℝ) : M *ᵥ x ≤ c ↔ x ∈ P := by
    simp only [P, mem_packingPolyhedronOf_iff, Pi.le_def, Sum.forall]
    have hinl (i : Fin m) : (M *ᵥ x) (Sum.inl i) = (A *ᵥ x) i := rfl
    have hinr (j : Fin n) : (M *ᵥ x) (Sum.inr j) = -x j := by
      change ((-1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) j = -x j
      rw [Matrix.neg_mulVec, Matrix.one_mulVec]
      rfl
    simp [c, hinl, hinr]
  obtain ⟨x₀, hx₀⟩ := hne
  have hM_ne : ∃ x : Fin n → ℝ, M *ᵥ x ≤ c := ⟨x₀, (hM_iff x₀).mpr hx₀⟩
  have hM_valid : ∀ x : Fin n → ℝ, M *ᵥ x ≤ c → f ⬝ᵥ x ≤ β :=
    fun x hx ↦ hvalid x ((hM_iff x).mp hx)
  obtain ⟨u, hu, hMu, huc⟩ := (M.farkas_affine hM_ne f β).mp hM_valid
  let lam : Fin m → ℝ := fun i ↦ u (Sum.inl i)
  let gam : Fin n → ℝ := fun j ↦ u (Sum.inr j)
  have hlam : 0 ≤ lam := fun i ↦ hu (Sum.inl i)
  have hgam : 0 ≤ gam := fun j ↦ hu (Sum.inr j)
  have hf_eq : f = lam ᵥ* A - gam := by
    ext l
    have hl := congrFun hMu l
    have hMl_inl (i : Fin m) : M (Sum.inl i) l = A i l := rfl
    have hMl_inr (j : Fin n) : M (Sum.inr j) l = (-1 : Matrix (Fin n) (Fin n) ℝ) j l := rfl
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
      hMl_inl, hMl_inr] at hl
    have hsumA : (∑ i : Fin m, A i l * u (Sum.inl i)) = (lam ᵥ* A) l := by
      simp [lam, Matrix.vecMul, dotProduct, mul_comm]
    have hsumI :
        (∑ j : Fin n, (-1 : Matrix (Fin n) (Fin n) ℝ) j l * u (Sum.inr j)) = -gam l := by
      rw [Finset.sum_eq_single l]
      · simp [gam]
      · intro j _ hjl
        simp [Matrix.one_apply_ne hjl]
      · intro hl_mem
        exact False.elim (hl_mem (Finset.mem_univ l))
    change f l = (lam ᵥ* A) l - gam l
    linarith [hl, hsumA, hsumI]
  have hlb : lam ⬝ᵥ b ≤ β := by
    simpa [c, lam, dotProduct, Fintype.sum_sum_type] using huc
  refine ⟨lam, hlam, fun x hx0 hx_le ↦ ?_⟩
  rw [hsup, EReal.coe_le_coe_iff]
  have hgam_nonneg : 0 ≤ gam ⬝ᵥ x :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hgam j) (hx0 j)
  have hfx : f ⬝ᵥ x = (lam ᵥ* A) ⬝ᵥ x - gam ⬝ᵥ x := by
    rw [hf_eq, sub_dotProduct]
  linarith

/-- Whenever `packingPolyhedronOf A b` is nonempty, its downset $k$-aggregation closure coincides
with the matrix $k$-aggregation closure `matrixAggregationClosure k A b`. -/
theorem tildeAggregationClosure_packingPolyhedronOf_eq {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hne : (packingPolyhedronOf A b).Nonempty) :
    tildeAggregationClosure k (packingPolyhedronOf A b) = matrixAggregationClosure k A b := by
  ext z
  rw [mem_tildeAggregationClosure_iff, mem_matrixAggregationClosure_iff]
  constructor
  · intro hz lam hlam
    let f : Fin k → Fin n → ℝ := fun j ↦ lam j ᵥ* A
    have hvalid (j : Fin k) := vecMul_mem_supportDomain_and_supportSup_le (A := A) (b := b) (hlam j)
    refine Set.mem_of_subset_of_mem (convexHull_mono fun x hx ↦ ?_) (hz f fun j ↦ (hvalid j).1)
    exact ⟨hx.1, fun j ↦ EReal.coe_le_coe_iff.mp ((hx.2 j).trans (hvalid j).2)⟩
  · intro hz f hf
    choose lam hlam hdom using fun j : Fin k ↦
      exists_nonneg_vecMul_dominating_of_mem_supportDomain hne (hf j)
    refine Set.mem_of_subset_of_mem (convexHull_mono fun x hx ↦ ?_) (hz lam hlam)
    exact ⟨hx.1, fun j ↦ hdom j x hx.1.1 (hx.2 j)⟩

/-- For any packing polyhedron `P` and any `k ≥ 1`, the downset $k$-aggregation closure
`tildeAggregationClosure k P` equals `packingAggregationClosure k P`. -/
theorem tildeAggregationClosure_eq_packingAggregationClosure {n k : ℕ} (hk : 1 ≤ k)
    {P : Set (Fin n → ℝ)} (hP : IsPackingPolyhedron P) :
    tildeAggregationClosure k P = packingAggregationClosure k P := by
  cases k with
  | zero => exact absurd hk (Nat.not_succ_le_zero 0)
  | succ k =>
    let A := hP.choose_spec.choose
    let b := hP.choose_spec.choose_spec.choose
    have hP_eq : P = packingPolyhedronOf A b := hP.choose_spec.choose_spec.choose_spec.2.2
    have hne : (packingPolyhedronOf A b).Nonempty := hP_eq ▸ hP.nonempty
    rw [packingAggregationClosure_def, dite_eq_left_of_eq_true (eq_true hP)]
    conv_lhs => rw [hP_eq]
    exact tildeAggregationClosure_packingPolyhedronOf_eq hne

/-- For any entrywise nonnegative matrix `A` and nonnegative right-hand side `b`, the set-indexed
$k$-aggregation closure `packingAggregationClosure k (packingPolyhedronOf A b)` equals
`matrixAggregationClosure k A b`, independent of the chosen nonnegative matrix presentation. -/
theorem packingAggregationClosure_eq_matrixAggregationClosure {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hb : 0 ≤ b) :
    packingAggregationClosure k (packingPolyhedronOf A b) = matrixAggregationClosure k A b := by
  have hP : IsPackingPolyhedron (packingPolyhedronOf A b) :=
    isPackingPolyhedron_packingPolyhedronOf hA hb
  let A' := hP.choose_spec.choose
  let b' := hP.choose_spec.choose_spec.choose
  have hP_eq : packingPolyhedronOf A b = packingPolyhedronOf A' b' :=
    hP.choose_spec.choose_spec.choose_spec.2.2
  have hne : (packingPolyhedronOf A b).Nonempty := hP.nonempty
  have hne' : (packingPolyhedronOf A' b').Nonempty := hP_eq ▸ hne
  rw [packingAggregationClosure_def, dite_eq_left_of_eq_true (eq_true hP),
    ← tildeAggregationClosure_packingPolyhedronOf_eq hne', ← hP_eq,
    tildeAggregationClosure_packingPolyhedronOf_eq hne]

end Papers.arxiv_1911_12841
