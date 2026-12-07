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

import PaperLib.Optimization.IntegerProgramming.IntegerHull.Meyer

/-!
# Domination, Polyhedral Downsets, and Integer Hulls of Packing Polyhedra

This module formalizes the polyhedral structure lemmas from Section 4 of Alberto Del Pia, Dion
Gijswijt, Jeff Linderoth, and Haoran Zhu, *Integer packing sets form a well-quasi-ordering*
(`arXiv:1911.12841v3`), under standard Lean axioms:

- Coordinatewise positive-part projection `Papers.arxiv_1911_12841.posPartVec` ($a_+$) on
  $\mathbb{R}^n$ and validity of the positive-part inequality $a_+^\top x \le \beta$ whenever
  $a^\top x \le \beta$ is valid on a downset $D$ of $\mathbb{R}_+^n$
  (`Papers.arxiv_1911_12841.posPartVec_dotProduct_le_of_isNonnegDownset`).
- Equivalence between nonempty convex polyhedra that are downsets of $\mathbb{R}_+^n$ and packing
  polyhedra (`isNonnegDownset_iff_isPackingPolyhedron_of_isConvexPolyhedron`,
  `isConvexPolyhedron_and_isNonnegDownset_iff_isPackingPolyhedron`,
  `isPackingPolyhedron_iff_isConvexPolyhedron_and_isNonnegDownset_and_nonempty`), together with the
  empty-polyhedron boundary witness
  (`Papers.arxiv_1911_12841.exists_isConvexPolyhedron_isNonnegDownset_not_isPackingPolyhedron`).
- Finiteness of nonnegative integer dot-product values inside any open unit interval $(b, b + 1)$
  (`Papers.arxiv_1911_12841.finite_dotProduct_nonnegIntPoints_inter_Ioo`), simultaneous rational
  coefficient perturbation preserving nonnegative integer solutions of $a^\top x \le b$
  (`Papers.arxiv_1911_12841.exists_rat_le_and_ge_nonnegIntPoints_eq`), downward closure of the
  convex hull of any integer packing set
  (`Papers.arxiv_1911_12841.IsIntegerPackingSet.isNonnegDownset_convexHull`), and packing
  polyhedrality of the integer hull $P_I = \mathrm{conv}(P \cap \mathbb{Z}^n)$ of any packing
  polyhedron $P$ (`Papers.arxiv_1911_12841.IsPackingPolyhedron.integerHull`) via Meyer's theorem.

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_1911_12841`:

- `posPartVec`, `posPartVec_def`, `posPartVec_apply`, `posPartVec_nonneg`, `le_posPartVec`,
  `dotProduct_le_posPartVec_dotProduct_of_nonneg`: coordinatewise positive part
  $(a_+)_i = \max\{0, a_i\}$ and domination of $a^\top x$ by $a_+^\top x$ on $\mathbb{R}_+^n$.
- `posPartVec_dotProduct_le_of_isNonnegDownset`: validity of $a_+^\top x \le \beta$ on any downset
  $D$ of $\mathbb{R}_+^n$ on which $a^\top x \le \beta$ is valid.
- `isConvexPolyhedron_empty`, `isNonnegDownset_empty`, `not_isPackingPolyhedron_empty`,
  `exists_isConvexPolyhedron_isNonnegDownset_not_isPackingPolyhedron`: boundary properties of the
  empty polyhedron showing why `P.Nonempty` is needed when passing from polyhedral downsets of
  $\mathbb{R}_+^n$ to packing polyhedra.
- `isNonnegDownset_iff_isPackingPolyhedron_of_isConvexPolyhedron`,
  `isConvexPolyhedron_and_isNonnegDownset_iff_isPackingPolyhedron`,
  `isPackingPolyhedron_iff_isConvexPolyhedron_and_isNonnegDownset_and_nonempty`: characterizations
  of packing polyhedra as nonempty convex polyhedra that are downsets of $\mathbb{R}_+^n$.
- `finite_dotProduct_nonnegIntPoints_inter_Ioo`, `exists_rat_le_and_ge_nonnegIntPoints_eq`:
  finiteness of $\{a^\top x \mid x \in \mathbb{N}^n\} \cap (b, b + 1)$ for $a \ge 0$ and existence
  of nonnegative rational data $(c, d)$ with $c \le a$ and $b \le d$ cutting out the same points of
  $\mathbb{N}^n$.
- `IsIntegerPackingSet.isNonnegDownset_convexHull`, `IsPackingPolyhedron.integerHull`: downward
  closure of $\mathrm{conv}(Q)$ for integer packing sets $Q$, and closure of packing polyhedra under
  taking integer hulls.

## Source correspondence

`IPS_WQO.tex` (`arXiv:1911.12841v3`), Section 4 (lines 378–418):

- Positive-part vector $a_+$ and Lemma 6 (lines 381–388): `posPartVec`,
  `posPartVec_def`, `posPartVec_apply`, `posPartVec_nonneg`, `le_posPartVec`,
  `dotProduct_le_posPartVec_dotProduct_of_nonneg`, `posPartVec_dotProduct_le_of_isNonnegDownset`.
- Lemma 7 (lines 390–403): `isConvexPolyhedron_empty`, `isNonnegDownset_empty`,
  `not_isPackingPolyhedron_empty`,
  `exists_isConvexPolyhedron_isNonnegDownset_not_isPackingPolyhedron`,
  `isNonnegDownset_iff_isPackingPolyhedron_of_isConvexPolyhedron`,
  `isConvexPolyhedron_and_isNonnegDownset_iff_isPackingPolyhedron`,
  `isPackingPolyhedron_iff_isConvexPolyhedron_and_isNonnegDownset_and_nonempty`.
- Lemma 8 (lines 407–417): `finite_dotProduct_nonnegIntPoints_inter_Ioo`,
  `exists_rat_le_and_ge_nonnegIntPoints_eq`, `IsIntegerPackingSet.isNonnegDownset_convexHull`,
  `IsPackingPolyhedron.integerHull`.

## Formalization notes

In `IPS_WQO.tex` (`arXiv:1911.12841v3`), the forward (`⇒`) implication of Lemma 7 (lines 390–403)
invokes $0 \in P$ on line 402 to deduce $b_i \ge 0$ for every defining inequality
$(a_+^i)^\top x \le b_i$. This step requires `P.Nonempty`: the empty polyhedron
$\{x \in \mathbb{R}^n \mid x \ge 0,\; 0^\top x \le -1\} = \emptyset$ is vacuously a downset of
$\mathbb{R}_+^n$, whereas every packing polyhedron
$\{x \in \mathbb{R}^n \mid A x \le b,\; x \ge 0\}$ with $A \ge 0$ and $b \ge 0$ contains $0$ (as
recorded in
`Papers.arxiv_1911_12841.exists_isConvexPolyhedron_isNonnegDownset_not_isPackingPolyhedron`).
Adding `P.Nonempty` yields the exact equivalence in
`Papers.arxiv_1911_12841.isNonnegDownset_iff_isPackingPolyhedron_of_isConvexPolyhedron`; every
downstream application in the paper applies this characterization to sets already containing $0$.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_1911_12841

/-! ### 1. Coordinatewise positive part and valid-inequality domination -/

/-- The coordinatewise positive part $a_+ \in \mathbb{R}^n$ of a vector `a : Fin n → ℝ`, given by
`(posPartVec a) i = max 0 (a i)`. -/
def posPartVec {n : ℕ} (a : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ max 0 (a i)

/-- Definitional equality for `posPartVec`. -/
theorem posPartVec_def {n : ℕ} (a : Fin n → ℝ) :
    posPartVec a = fun i ↦ max 0 (a i) :=
  rfl

/-- Coordinate evaluation of `posPartVec`. -/
@[simp, grind =]
theorem posPartVec_apply {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    posPartVec a i = max 0 (a i) :=
  rfl

/-- Every coordinate of `posPartVec a` is nonnegative. -/
theorem posPartVec_nonneg {n : ℕ} (a : Fin n → ℝ) : 0 ≤ posPartVec a :=
  fun i ↦ le_max_left 0 (a i)

/-- Every vector `a : Fin n → ℝ` is coordinatewise bounded above by `posPartVec a`. -/
theorem le_posPartVec {n : ℕ} (a : Fin n → ℝ) : a ≤ posPartVec a :=
  fun i ↦ le_max_right 0 (a i)

/-- On the nonnegative orthant `0 ≤ x`, the dot product `a ⬝ᵥ x` is bounded above by
`posPartVec a ⬝ᵥ x`. -/
theorem dotProduct_le_posPartVec_dotProduct_of_nonneg {n : ℕ} (a : Fin n → ℝ) {x : Fin n → ℝ}
    (hx : 0 ≤ x) :
    a ⬝ᵥ x ≤ posPartVec a ⬝ᵥ x :=
  Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (le_posPartVec a i) (hx i)

/-- If `D` is a downset of $\mathbb{R}_+^n$ and the linear inequality `a ⬝ᵥ x ≤ β` is valid on `D`,
then the nonnegative-coefficient inequality `posPartVec a ⬝ᵥ x ≤ β` is also valid on `D`. -/
theorem posPartVec_dotProduct_le_of_isNonnegDownset {n : ℕ} {D : Set (Fin n → ℝ)}
    (hD : IsNonnegDownset D) {a : Fin n → ℝ} {β : ℝ} (hvalid : ∀ x ∈ D, a ⬝ᵥ x ≤ β) :
    ∀ x ∈ D, posPartVec a ⬝ᵥ x ≤ β := by
  intro x hx
  have hx0 : 0 ≤ x := hD.subset_nonneg hx
  let x' : Fin n → ℝ := fun i ↦ if 0 ≤ a i then x i else 0
  have hx'0 : 0 ≤ x' := fun i ↦ by
    by_cases ha : 0 ≤ a i
    · simpa [x', ha] using hx0 i
    · simp [x', ha]
  have hx'_le : x' ≤ x := fun i ↦ by
    by_cases ha : 0 ≤ a i
    · simp [x', ha]
    · simpa [x', ha] using hx0 i
  have hx'D : x' ∈ D := hD.mem_of_le hx hx'0 hx'_le
  have hdot : posPartVec a ⬝ᵥ x = a ⬝ᵥ x' := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases ha : 0 ≤ a i
    · simp [x', ha]
    · have ha_le : a i ≤ 0 := le_of_not_ge ha
      simp [x', ha, max_eq_left ha_le]
  rw [hdot]
  exact hvalid x' hx'D

/-! ### 2. Polyhedral downsets of the nonnegative orthant and packing polyhedra -/

/-- The empty subset of `Fin n → ℝ` is a convex polyhedron, cut out by the contradictory constant
affine inequality `1 ≤ 0`. -/
theorem isConvexPolyhedron_empty (n : ℕ) :
    TauCeti.IsConvexPolyhedron (∅ : Set (Fin n → ℝ)) := by
  convert TauCeti.isConvexPolyhedron_setOf_le (ContinuousAffineMap.const ℝ (Fin n → ℝ) 1) using 1
  ext x
  simp

/-- The empty subset of `Fin n → ℝ` is vacuously a downset of $\mathbb{R}_+^n$. -/
theorem isNonnegDownset_empty (n : ℕ) :
    IsNonnegDownset (∅ : Set (Fin n → ℝ)) :=
  isNonnegDownset_iff.mpr ⟨Set.empty_subset _, fun _ _ hx ↦ False.elim hx⟩

/-- The empty subset of `Fin n → ℝ` is not a packing polyhedron because every packing polyhedron
contains `0`. -/
theorem not_isPackingPolyhedron_empty (n : ℕ) :
    ¬ IsPackingPolyhedron (∅ : Set (Fin n → ℝ)) :=
  fun h ↦ h.zero_mem

/-- Without a nonemptiness hypothesis, a convex polyhedron in `Fin 2 → ℝ` can be a downset of
$\mathbb{R}_+^2$ while failing to be a packing polyhedron, as witnessed by `∅`. -/
theorem exists_isConvexPolyhedron_isNonnegDownset_not_isPackingPolyhedron :
    ∃ P : Set (Fin 2 → ℝ),
      TauCeti.IsConvexPolyhedron P ∧ IsNonnegDownset P ∧ ¬ IsPackingPolyhedron P :=
  ⟨∅, isConvexPolyhedron_empty 2, isNonnegDownset_empty 2, not_isPackingPolyhedron_empty 2⟩

/-- A nonempty convex polyhedron `P` in `Fin n → ℝ` is a downset of $\mathbb{R}_+^n$ if and only if
it is a packing polyhedron. -/
theorem isNonnegDownset_iff_isPackingPolyhedron_of_isConvexPolyhedron {n : ℕ}
    {P : Set (Fin n → ℝ)} (hP : TauCeti.IsConvexPolyhedron P) (hP_ne : P.Nonempty) :
    IsNonnegDownset P ↔ IsPackingPolyhedron P := by
  refine ⟨fun hD ↦ ?_, fun hpack ↦ hpack.isNonnegDownset⟩
  obtain ⟨m, g, hP_eq⟩ := TauCeti.isConvexPolyhedron_iff.mp hP
  let ℓ (i : Fin m) : (Fin n → ℝ) →ₗ[ℝ] ℝ := (g i).toAffineMap.linear
  let a : Fin m → Fin n → ℝ := fun i j ↦ ℓ i (Pi.single j 1)
  let b : Fin m → ℝ := fun i ↦ -g i 0
  have hg_eval (i : Fin m) (x : Fin n → ℝ) : g i x = a i ⬝ᵥ x - b i := by
    have hvsub : ℓ i x = g i x - g i 0 := by
      simpa [ℓ] using AffineMap.linear_apply_vsub (g i).toAffineMap x 0
    have hlin : ℓ i x = a i ⬝ᵥ x := by
      conv_lhs => rw [pi_eq_sum_univ' x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    dsimp only [b]
    linarith
  have hvalid (i : Fin m) : ∀ x ∈ P, a i ⬝ᵥ x ≤ b i := by
    intro x hx
    have hgx : g i x ≤ 0 := by
      rw [hP_eq] at hx
      exact hx i
    linarith [hg_eval i x]
  have hvalid_pos (i : Fin m) : ∀ x ∈ P, posPartVec (a i) ⬝ᵥ x ≤ b i :=
    posPartVec_dotProduct_le_of_isNonnegDownset hD (hvalid i)
  have h0_mem : (0 : Fin n → ℝ) ∈ P := hD.zero_mem_of_nonempty hP_ne
  have hb_nonneg : 0 ≤ b := fun i ↦ by
    simpa using hvalid_pos i 0 h0_mem
  let A : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ posPartVec (a i) j
  have hA_nonneg : ∀ i j, 0 ≤ A i j := fun i j ↦ posPartVec_nonneg (a i) j
  have hP_pack : P = packingPolyhedronOf A b := by
    ext x
    rw [mem_packingPolyhedronOf_iff]
    refine ⟨fun hx ↦ ⟨fun i ↦ ?_, hD.subset_nonneg hx⟩, fun ⟨hAx, hx0⟩ ↦ ?_⟩
    · change posPartVec (a i) ⬝ᵥ x ≤ b i
      exact hvalid_pos i x hx
    · rw [hP_eq]
      intro i
      have hdom : a i ⬝ᵥ x ≤ posPartVec (a i) ⬝ᵥ x :=
        dotProduct_le_posPartVec_dotProduct_of_nonneg (a i) hx0
      have hAi : posPartVec (a i) ⬝ᵥ x ≤ b i := hAx i
      linarith [hg_eval i x]
  exact hP_pack ▸ isPackingPolyhedron_packingPolyhedronOf hA_nonneg hb_nonneg

/-- For any nonempty subset `P` of `Fin n → ℝ`, being both a convex polyhedron and a downset of
$\mathbb{R}_+^n$ is equivalent to being a packing polyhedron. -/
theorem isConvexPolyhedron_and_isNonnegDownset_iff_isPackingPolyhedron {n : ℕ}
    {P : Set (Fin n → ℝ)} (hP_ne : P.Nonempty) :
    TauCeti.IsConvexPolyhedron P ∧ IsNonnegDownset P ↔ IsPackingPolyhedron P :=
  ⟨fun ⟨hP, hD⟩ ↦ (isNonnegDownset_iff_isPackingPolyhedron_of_isConvexPolyhedron hP hP_ne).mp hD,
    fun hP ↦ ⟨hP.isConvexPolyhedron, hP.isNonnegDownset⟩⟩

/-- Unconditional characterization of packing polyhedra: a subset `P` of `Fin n → ℝ` is a packing
polyhedron if and only if it is a nonempty convex polyhedron that is a downset of
$\mathbb{R}_+^n$. -/
theorem isPackingPolyhedron_iff_isConvexPolyhedron_and_isNonnegDownset_and_nonempty {n : ℕ}
    {P : Set (Fin n → ℝ)} :
    IsPackingPolyhedron P ↔ TauCeti.IsConvexPolyhedron P ∧ IsNonnegDownset P ∧ P.Nonempty :=
  ⟨fun hP ↦ ⟨hP.isConvexPolyhedron, hP.isNonnegDownset, hP.nonempty⟩,
    fun ⟨hP, hD, hP_ne⟩ ↦
      (isNonnegDownset_iff_isPackingPolyhedron_of_isConvexPolyhedron hP hP_ne).mp hD⟩

/-! ### 3. Rational perturbation and integer hulls of packing polyhedra -/

/-- For any nonnegative vector `a : Fin n → ℝ` and real bound `b : ℝ`, the set of dot-product
values `{a ⬝ᵥ x | x ∈ nonnegIntPoints n} ∩ (b, b + 1)` is finite. -/
theorem finite_dotProduct_nonnegIntPoints_inter_Ioo {n : ℕ} {a : Fin n → ℝ} (ha : 0 ≤ a)
    (b : ℝ) :
    (((fun x : Fin n → ℝ ↦ a ⬝ᵥ x) '' nonnegIntPoints n) ∩ Set.Ioo b (b + 1)).Finite := by
  classical
  let M : Fin n → ℕ := fun j ↦ if 0 < a j then ⌊(b + 1) / a j⌋₊ else 0
  let B : Finset (Fin n → ℕ) := Fintype.piFinset fun j : Fin n ↦ Finset.Iic (M j)
  refine ((B.finite_toSet).image fun z : Fin n → ℕ ↦ a ⬝ᵥ fun j ↦ (z j : ℝ)).subset ?_
  rintro v ⟨⟨x, hx, rfl⟩, hv⟩
  obtain ⟨z, rfl⟩ := mem_nonnegIntPoints_iff_exists_nat.mp hx
  let z' : Fin n → ℕ := fun j ↦ if 0 < a j then z j else 0
  have hz'_mem : z' ∈ B := by
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Iic]
    by_cases hj : 0 < a j
    · simp only [z', M, hj, ite_true]
      apply Nat.le_floor
      rw [le_div_iff₀' hj]
      have hsingle :
          a j * (z j : ℝ) ≤ ∑ k : Fin n, a k * (z k : ℝ) :=
        Finset.single_le_sum (fun k _ ↦ mul_nonneg (ha k) (Nat.cast_nonneg (z k)))
          (Finset.mem_univ j)
      exact hsingle.trans hv.2.le
    · simp [z', hj]
  have hdot_eq : (a ⬝ᵥ fun j ↦ (z' j : ℝ)) = a ⬝ᵥ fun j ↦ (z j : ℝ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : 0 < a j
    · simp [z', hj]
    · have haj : a j = 0 := le_antisymm (not_lt.mp hj) (ha j)
      simp [haj]
  exact ⟨z', Finset.mem_coe.mpr hz'_mem, hdot_eq⟩

/-- For any nonnegative vector `a : Fin n → ℝ` and nonnegative bound `b : ℝ`, there exist a
nonnegative rational vector `c : Fin n → ℚ` and a nonnegative rational scalar `d : ℚ` with
`c ≤ a` and `b ≤ d` cutting out the exact same points in `nonnegIntPoints n`. -/
theorem exists_rat_le_and_ge_nonnegIntPoints_eq {n : ℕ} {a : Fin n → ℝ} (ha : 0 ≤ a)
    {b : ℝ} (hb : 0 ≤ b) :
    ∃ (c : Fin n → ℚ) (d : ℚ),
      0 ≤ c ∧ (fun j ↦ (c j : ℝ)) ≤ a ∧ 0 ≤ d ∧ b ≤ (d : ℝ) ∧
        {x ∈ nonnegIntPoints n | a ⬝ᵥ x ≤ b} =
          {x ∈ nonnegIntPoints n | (fun j ↦ (c j : ℝ)) ⬝ᵥ x ≤ (d : ℝ)} := by
  let S : Set ℝ := ((fun x : Fin n → ℝ ↦ a ⬝ᵥ x) '' nonnegIntPoints n) ∩ Set.Ioo b (b + 1)
  have hS_fin : S.Finite := finite_dotProduct_nonnegIntPoints_inter_Ioo ha b
  have hgap_exists :
      ∃ γ : ℝ, 0 < γ ∧ ∀ x ∈ nonnegIntPoints n, b < a ⬝ᵥ x → b + γ ≤ a ⬝ᵥ x := by
    rcases S.eq_empty_or_nonempty with hS_emp | hS_ne
    · refine ⟨1, zero_lt_one, fun x hx hlt ↦ ?_⟩
      by_contra hlt1
      push Not at hlt1
      have hmem : a ⬝ᵥ x ∈ S := ⟨⟨x, hx, rfl⟩, ⟨hlt, hlt1⟩⟩
      rw [hS_emp] at hmem
      exact hmem
    · let F : Finset ℝ := hS_fin.toFinset
      have hF_ne : F.Nonempty := hS_fin.toFinset_nonempty.mpr hS_ne
      let m : ℝ := F.min' hF_ne
      have hm_mem : m ∈ S := hS_fin.mem_toFinset.mp (F.min'_mem hF_ne)
      refine ⟨m - b, sub_pos.mpr hm_mem.2.1, fun x hx hlt ↦ ?_⟩
      by_cases hlt1 : a ⬝ᵥ x < b + 1
      · have hxF : a ⬝ᵥ x ∈ F := hS_fin.mem_toFinset.mpr ⟨⟨x, hx, rfl⟩, ⟨hlt, hlt1⟩⟩
        have hm_le : m ≤ a ⬝ᵥ x := F.min'_le (a ⬝ᵥ x) hxF
        linarith
      · push Not at hlt1
        linarith [hm_mem.2.2]
  obtain ⟨γ, hγ_pos, hgap⟩ := hgap_exists
  obtain ⟨d, hbd, hd_lt⟩ := exists_rat_btwn (by linarith : b < b + γ / 2)
  have hd_nonneg : 0 ≤ d := Rat.cast_nonneg.mp (hb.trans hbd.le)
  have hbγ_pos : 0 < b + γ := add_pos_of_nonneg_of_pos hb hγ_pos
  have h4bγ_pos : 0 < 4 * (b + γ) := by positivity
  let ε : ℝ := γ / (4 * (b + γ))
  have hε_pos : 0 < ε := div_pos hγ_pos h4bγ_pos
  have hε_lt_one : ε < 1 := (div_lt_one h4bγ_pos).mpr (by linarith)
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε_lt_one
  have hε_mul : ε * (b + γ) = γ / 4 := by
    dsimp [ε]
    field_simp [hbγ_pos.ne']
  have hd_lt_scaled : (d : ℝ) < (1 - ε) * (b + γ) := by
    have hexpand : (1 - ε) * (b + γ) = b + γ - ε * (b + γ) := by ring
    linarith [hd_lt, hε_mul, hexpand]
  have hc_exists (j : Fin n) :
      ∃ q : ℚ, 0 ≤ q ∧ (1 - ε) * a j ≤ (q : ℝ) ∧ (q : ℝ) ≤ a j := by
    by_cases hj : 0 < a j
    · have hlt_aj : (1 - ε) * a j < a j := by
        have hpos : 0 < ε * a j := mul_pos hε_pos hj
        linarith
      obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn hlt_aj
      have hq0 : 0 ≤ q := Rat.cast_nonneg.mp ((mul_pos h1ε_pos hj).le.trans hq_lo.le)
      exact ⟨q, hq0, hq_lo.le, hq_hi.le⟩
    · have haj : a j = 0 := le_antisymm (not_lt.mp hj) (ha j)
      exact ⟨0, le_rfl, by simp [haj], by simp [haj]⟩
  choose c hc using hc_exists
  refine ⟨c, d, fun j ↦ (hc j).1, fun j ↦ (hc j).2.2, hd_nonneg, hbd.le, ?_⟩
  ext x
  simp only [Set.mem_sep_iff]
  refine and_congr_right fun hx ↦ ?_
  have hx0 : 0 ≤ x := (mem_nonnegIntPoints_iff.mp hx).1
  constructor
  · intro hax
    have hcx_le : (fun j ↦ (c j : ℝ)) ⬝ᵥ x ≤ a ⬝ᵥ x :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hc j).2.2 (hx0 j)
    exact (hcx_le.trans hax).trans hbd.le
  · intro hcx
    by_contra hgt
    push Not at hgt
    have hbγ_le : b + γ ≤ a ⬝ᵥ x := hgap x hx hgt
    have hscaled_le : (1 - ε) * (b + γ) ≤ (1 - ε) * (a ⬝ᵥ x) :=
      mul_le_mul_of_nonneg_left hbγ_le h1ε_pos.le
    have h1ε_dot_le : (1 - ε) * (a ⬝ᵥ x) ≤ (fun j ↦ (c j : ℝ)) ⬝ᵥ x := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hc j).2.1 (hx0 j)
    linarith

private lemma update_mul_mem_convexHull_of_isIntegerPackingSet {n : ℕ} {Q : Set (Fin n → ℝ)}
    (hQ : IsIntegerPackingSet Q) (j : Fin n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {x : Fin n → ℝ} (hx : x ∈ convexHull ℝ Q) :
    Function.update x j (t * x j) ∈ convexHull ℝ Q := by
  let T : (Fin n → ℝ) → (Fin n → ℝ) := fun w ↦ Function.update w j (t * w j)
  have hQ_sub : Q ⊆ {w : Fin n → ℝ | T w ∈ convexHull ℝ Q} := by
    intro z hz
    have hzN : z ∈ nonnegIntPoints n := hQ.subset_nonnegIntPoints hz
    have hz0 : 0 ≤ z := (mem_nonnegIntPoints_iff.mp hzN).1
    have hzZ : z ∈ intPoints (Fin n) := (mem_nonnegIntPoints_iff.mp hzN).2
    let z₀ : Fin n → ℝ := Function.update z j 0
    have hz₀_nonneg : 0 ≤ z₀ := fun k ↦ by
      by_cases hk : k = j
      · subst hk; simp [z₀]
      · simpa [z₀, hk] using hz0 k
    have hz₀_int : z₀ ∈ intPoints (Fin n) := by
      rw [mem_intPoints_iff]
      intro k
      by_cases hk : k = j
      · subst hk
        exact ⟨0, by simp [z₀]⟩
      · simpa [z₀, hk] using mem_intPoints_iff.mp hzZ k
    have hz₀_le : z₀ ≤ z := fun k ↦ by
      by_cases hk : k = j
      · subst hk; simpa [z₀] using hz0 k
      · simp [z₀, hk]
    have hz₀Q : z₀ ∈ Q :=
      hQ.mem_of_le hz (mem_nonnegIntPoints_iff.mpr ⟨hz₀_nonneg, hz₀_int⟩) hz₀_le
    have hcomb : (1 - t) • z₀ + t • z = T z := by
      ext k
      by_cases hk : k = j
      · subst hk
        simp [T, z₀]
      · simp [T, z₀, hk]
        ring
    change T z ∈ convexHull ℝ Q
    rw [← hcomb]
    exact (convex_convexHull ℝ Q) (subset_convexHull ℝ Q hz₀Q) (subset_convexHull ℝ Q hz)
      (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
  have hT_conv : Convex ℝ {w : Fin n → ℝ | T w ∈ convexHull ℝ Q} := by
    intro u hu v hv a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hu hv ⊢
    have hlin : T (a • u + b • v) = a • T u + b • T v := by
      ext k
      by_cases hk : k = j
      · subst hk
        simp [T]
        ring
      · simp [T, hk]
    rw [hlin]
    exact (convex_convexHull ℝ Q) hu hv ha hb hab
  exact convexHull_min hQ_sub hT_conv hx

private lemma update_mem_convexHull_of_isIntegerPackingSet {n : ℕ} {Q : Set (Fin n → ℝ)}
    (hQ : IsIntegerPackingSet Q) (j : Fin n) {w : Fin n → ℝ} (hw : w ∈ convexHull ℝ Q)
    {r : ℝ} (hr0 : 0 ≤ r) (hr_le : r ≤ w j) :
    Function.update w j r ∈ convexHull ℝ Q := by
  have hw0 : 0 ≤ w := convexHull_min hQ.subset_nonneg (convex_Ici 0) hw
  by_cases hwj : w j = 0
  · have hr_eq : r = 0 * w j := by linarith
    rw [hr_eq]
    exact update_mul_mem_convexHull_of_isIntegerPackingSet hQ j le_rfl zero_le_one hw
  · have hwj_pos : 0 < w j := lt_of_le_of_ne (hw0 j) (Ne.symm hwj)
    have hmul : (r / w j) * w j = r := div_mul_cancel₀ r hwj
    rw [← hmul]
    exact update_mul_mem_convexHull_of_isIntegerPackingSet hQ j (div_nonneg hr0 hwj_pos.le)
      ((div_le_one hwj_pos).mpr hr_le) hw

/-- The convex hull `convexHull ℝ Q` of any integer packing set `Q` in `Fin n → ℝ` is a downset of
$\mathbb{R}_+^n$. -/
theorem IsIntegerPackingSet.isNonnegDownset_convexHull {n : ℕ} {Q : Set (Fin n → ℝ)}
    (hQ : IsIntegerPackingSet Q) :
    IsNonnegDownset (convexHull ℝ Q) := by
  refine isNonnegDownset_iff.mpr ⟨convexHull_min hQ.subset_nonneg (convex_Ici 0), ?_⟩
  intro x y hx hy0 hle
  classical
  have hstep : ∀ s : Finset (Fin n),
      (fun k ↦ if k ∈ s then y k else x k) ∈ convexHull ℝ Q := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa using hx
    | @insert j s hj ih =>
      let w : Fin n → ℝ := fun k ↦ if k ∈ s then y k else x k
      have hupd :
          Function.update w j (y j) = fun k ↦ if k ∈ insert j s then y k else x k := by
        ext k
        by_cases hk : k = j
        · subst hk; simp
        · simp [w, hk]
      rw [← hupd]
      exact update_mem_convexHull_of_isIntegerPackingSet hQ j ih (hy0 j) (by simpa [hj] using hle j)
  simpa using hstep Finset.univ

/-- The integer hull `_root_.integerHull P` of any packing polyhedron `P` in `Fin n → ℝ` is again
a packing polyhedron. -/
theorem IsPackingPolyhedron.integerHull {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsPackingPolyhedron P) :
    IsPackingPolyhedron (_root_.integerHull P) := by
  obtain ⟨m, A, b, hA, hb, hP_eq⟩ := isPackingPolyhedron_iff.mp hP
  choose c d hcd using fun i : Fin m ↦
    exists_rat_le_and_ge_nonnegIntPoints_eq (fun j ↦ hA i j) (hb i)
  let M_rat : Matrix (Fin m ⊕ Fin n) (Fin n) ℚ :=
    Matrix.of fun k j ↦
      match k with
      | Sum.inl i => c i j
      | Sum.inr i => if i = j then -1 else 0
  let rhs_rat : Fin m ⊕ Fin n → ℚ := Sum.elim d 0
  let P' : Set (Fin n → ℝ) :=
    (M_rat.map (Rat.cast : ℚ → ℝ)).halfspacePolyhedron (fun k ↦ (rhs_rat k : ℝ))
  have hP'_rat : TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (Fin n)) P' :=
    isRationalPolyhedron_rat_halfspacePolyhedron M_rat rhs_rat
  have hP'_mem (x : Fin n → ℝ) :
      x ∈ P' ↔ (∀ i : Fin m, (fun j ↦ (c i j : ℝ)) ⬝ᵥ x ≤ (d i : ℝ)) ∧ 0 ≤ x := by
    rw [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Sum.forall]
    have hinl (i : Fin m) :
        ((M_rat.map (Rat.cast : ℚ → ℝ)) *ᵥ x) (Sum.inl i) = (fun j ↦ (c i j : ℝ)) ⬝ᵥ x := rfl
    have hinr (j : Fin n) :
        ((M_rat.map (Rat.cast : ℚ → ℝ)) *ᵥ x) (Sum.inr j) = -x j := by
      change (∑ l : Fin n, ((if j = l then (-1 : ℚ) else 0 : ℚ) : ℝ) * x l) = -x j
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj
        simp [Ne.symm hlj]
      · intro hj_mem
        exact False.elim (hj_mem (Finset.mem_univ j))
    simp [rhs_rat, hinl, hinr, Pi.le_def]
  have hP'_nonneg : P' ⊆ {x : Fin n → ℝ | 0 ≤ x} := fun x hx ↦ ((hP'_mem x).mp hx).2
  have hinter_eq : P ∩ intPoints (Fin n) = P' ∩ intPoints (Fin n) := by
    rw [inter_intPoints_eq_inter_nonnegIntPoints_of_subset_nonneg hP.subset_nonneg,
      inter_intPoints_eq_inter_nonnegIntPoints_of_subset_nonneg hP'_nonneg]
    ext x
    simp only [Set.mem_inter_iff]
    refine and_congr_left fun hxN ↦ ?_
    have hx0 : 0 ≤ x := (mem_nonnegIntPoints_iff.mp hxN).1
    rw [hP_eq, mem_packingPolyhedronOf_iff, hP'_mem, and_iff_left hx0, and_iff_left hx0, Pi.le_def]
    refine forall_congr' fun i ↦ ?_
    have hset_eq := Set.ext_iff.mp (hcd i).2.2.2.2 x
    simp only [Set.mem_sep_iff, Matrix.mulVec] at hset_eq ⊢
    exact ⟨fun hi ↦ (hset_eq.mp ⟨hxN, hi⟩).2, fun hi ↦ (hset_eq.mpr ⟨hxN, hi⟩).2⟩
  have h_inthull_eq : _root_.integerHull P = _root_.integerHull P' := by
    rw [integerHull_def, integerHull_def, hinter_eq]
  have h_inthull_conv : TauCeti.IsConvexPolyhedron (_root_.integerHull P) := by
    rw [h_inthull_eq]
    exact (isRationalPolyhedron_integerHull hP'_rat).isRationalNormalPolyhedron.isConvexPolyhedron
  have h_inthull_ne : (_root_.integerHull P).Nonempty :=
    integerHull_nonempty_iff.mpr ⟨0, hP.zero_mem, zero_mem_intPoints⟩
  have h_inthull_downset : IsNonnegDownset (_root_.integerHull P) := by
    rw [integerHull_def]
    exact hP.isIntegerPackingSet_inter_intPoints.isNonnegDownset_convexHull
  exact (isNonnegDownset_iff_isPackingPolyhedron_of_isConvexPolyhedron
    h_inthull_conv h_inthull_ne).mp h_inthull_downset

end Papers.arxiv_1911_12841
